"""Include the Chinese concordances and their Lean declarations in the offline reader."""
import csv
from html import escape
from importlib.util import module_from_spec, spec_from_file_location
import json
import re

from check_corpus import ROOT, require

CAT = ROOT.parent / "catalog"
NAMES = {"Daodejing": "《道德经》", "Analects": "《论语》", "SongMing": "宋明理学"}


def source_catalog():
    spec = spec_from_file_location("chinese_concordances", CAT / "chinese.py")
    source = module_from_spec(spec)
    spec.loader.exec_module(source)
    require(set(source.NAMES) == set(NAMES), "Check Chinese section names")
    return source


def overview(name):
    sections = (CAT / "CHINESE.md").read_text(encoding="utf8").split("\n## ")[1:]
    words, = [s.split("\n", 1)[1] for s in sections if s.split("\n", 1)[0] == NAMES[name]]
    for line in words.strip().split("\n\n"):
        if line.startswith("$$"):
            # This one display in the Zhu Xi reading needs no external math renderer.
            formula = line.strip("$\n ").replace(r"\forall ", "∀").replace(r"\exists ", "∃")
            formula = formula.replace(r"\qquad\quad", "　　　").replace(r"\,", " ")
            require("\\" not in formula, "Unrendered math in CHINESE.md")
            yield escape(formula)
            continue
        text = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", escape(line.replace("$n$", "n")))
        text = re.sub(r"\[([^\]]+)\]\(texts/([A-Za-z]+\.md#[a-z0-9-]+)\)",
                      lambda m: f'<button class="ref" data-key="../../catalog/texts/{m[2]}">{m[1]}</button>', text)
        text = re.sub(r"\[([^\]]+)\]\(\.\./corpus/notes/([A-Za-z]+)\.md\)",
                      lambda m: f'<button class="ref" data-cmd="doc:{m[2]}">{m[1]}</button>', text)
        require("](" not in text and "$" not in text, text)
        yield text


def add_chinese(articles, cards, index, ids, snippet, web):
    catalog = source_catalog()
    with (ROOT / "chapters/axioms.csv").open(encoding="utf-8-sig") as f:
        ax = {r["theorem"]: r["standard_axioms"] for r in csv.DictReader(f)}
    for name, intro in zip(catalog.NAMES, catalog.INTRO):
        rows = [json.loads(s) for s in (CAT / "chapters" / (name + ".jsonl")).read_text(encoding="utf8").splitlines()]
        which = "../../catalog/texts/" + name + ".md#"
        require(name not in index, name)
        index[name] = []
        blocks = []

        def add(tag, body):
            blocks.append(f'<{tag} data-line="{len(blocks)+1}">{body}</{tag}>')

        def button(key, label):
            return f'<button class="ref" data-key="{which}{key.lower()}">{label}</button>'

        add("h1", NAMES[name])
        add("p", escape(intro))
        for body in overview(name):
            add("p", body)
        keys = []
        for heading, group in catalog.sections(name, rows):
            add("h2", escape(heading))
            for r in group:
                key = r["id"]
                keys.append(key)
                ref = which + key.lower()
                require(ref not in cards and key not in ids, key)
                proof, = r["proofs"]
                path = ROOT.parent / proof["source"]
                require(path == ROOT / "chapters" / (name + ".lean"), proof["source"])
                add("p", button(key, escape(key + " · " + r["title"])) + "　" + escape(r["source_words"]))
                reading = dict(label=r["kind"], title=r["title"], work=r["work"], location=r["locator"],
                               source=r["source_url"], quote=r["source_words"], context=r["source_reading"],
                               claim=r["back_translation"], limit=r["scope_note"])
                if name == "Daodejing":
                    url, label = catalog.print_opening(catalog.chapter_number(r))
                    reading["scan"] = dict(url=url, label=label)
                cards[ref] = dict(id=key, title=proof["name"], author=name, group="分章对照", reading=reading,
                                  href=web + "catalog/texts/" + name + ".md#" + key.lower(),
                                  uses=r["uses"], related=[p["id"] for p in group if p["id"] != key],
                                  formula=r["formula"], symbols=r["symbols"], axioms=ax[proof["name"]],
                                  **snippet(path, proof["line"]))
                index[name].append(ref)
                ids[key] = ref
        require(sorted(keys) == [r["id"] for r in rows], name + " entries")
        for k in keys:
            for p in cards[ids[k]]["uses"]:
                cards[ids[p]].setdefault("later", []).append(k)
        articles.append(dict(author=name, name=NAMES[name], body="\n".join(blocks), concordance=True))
    for a in articles:
        if a.get("concordance"):
            for ref in re.findall(r'data-key="([^"]+)"', a["body"]):
                require(ref in cards, ref)
    count = sum(len(index[k]) for k in NAMES)
    require(count == 233, "Update the Chinese concordance totals")
    print(count, "Chinese chapter entries in the reader")
