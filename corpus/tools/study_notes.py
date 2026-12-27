"""Supply the reader with the critical essays and their cross-references."""
import base64
import csv
from collections import defaultdict
from html import escape, unescape
from pathlib import Path
import re

from commentary import commentary_chapters, HERE, ROOT, entries, notes, read_lines, tractatus, KINDS
from check_corpus import require

ESSAYS = {
    "Daodejing": {"DaodejingStudy": "DaodejingStudy"},
    "SongMing": {"SongMingStudy": "SongMingStudy"},
    "Weatherson": {"WeathersonStudy": "WeathersonStudy"},
    "Analects": {"AnalectsStudy": "AnalectsStudy"},
    "Marx": {"MarxStudy": "MarxStudy"},
    "Leibniz": {"Leibniz": "Leibniz"},
    "Hume": {"Hume": "Hume"},
    "Spinoza": {"Spinoza": "Spinoza"},
    "Descartes": {"Descartes": "Descartes"},
    "Aristotle": {"Aristotle": "Aristotle"},
    "Husserl": {"Husserl": "Husserl"},
    "Kant": {"KantStudy": "KantStudy", "Kant-editions": "KrV KpV KU"},
    "Hegel": {"HegelStudy": "HegelStudy", "Hegel-editions": "PhG Enz GPR WdL"},
    "Frege": {"FregeStudy": "FregeStudy", "Frege-editions": "Frege", "Replay": "Replay", "Magnitudes": "Magnitudes"},
    "Russell": {"RussellOrder": "RussellOrder", "Russell-editions": "Russell", "Cuts": "Ratios Dedekind",
                "Selections": "Selections", "Powers": "Exponents Decimals",
                "Continuity": "Cantor", "Instants": "Instants", "Limits": "Limits",
                "WellOrder": "Zermelo Hartogs", "Infinity": "", "Deduction": "Nicod Implication",
                "Functions": "Functions", "Points": "Points"},
    "Wittgenstein": {"WittgensteinStudy": "WittgensteinStudy", "Tractatus": "Tractatus"},
    "Carnap": {"CarnapExamples": "CarnapExamples", "ExtensionSigns": "ExtensionSigns", "Aufbau": "Aufbau"},
    "MacFarlane": {"MacFarlaneStudy": "MacFarlaneStudy", "Assess": "Assess"},
    "Brandom": {"BrandomStudy": "BrandomStudy", "Brandom": "Brandom"},
    "Velleman": {"VellemanStudy": "VellemanStudy", "Inquiry": "Inquiry"},
}
ALSO = {"Inquiry": ["Weatherson"]}
EXTRA = {m: (a, doc) for a, collection in ESSAYS.items() for doc, mods in collection.items() for m in mods.split()}


def block_form(author, title):
    return {"author": author, "title": title, "blocks": []}


def prepare(cards, index, snippet):
    data, all_notes, refs = entries(), notes(), {}
    with (ROOT / "proofs.csv").open(encoding="utf-8-sig") as f:
        inventory = {r["theorem"]: r for r in csv.DictReader(f)}
    by_name = {r["name"]: k for k, r in data.items()}
    for k, r in data.items():
        a = r["author"]
        _, file, n = r["proofs"][0]
        ref = f"../{file}#L{n}" if k.isdigit() else f"../../catalog/texts/{a}.md#{k.lower()}"
        require(ref in cards, ref)
        c = cards[ref]
        g = all_notes[k]
        c.update(id=k, reading=dict(label=KINDS[g["kind"]], title=g["title"], work=g["work"],
                                    location=g["location"], source=g["source"], quote=g["words"],
                                    context=g["context"], claim=g["claim"], limit=g["limit"]))
        refs[k] = ref
        if k.isdigit():
            dep = inventory[r["name"]]
            c.update(axioms=dep["standard_axioms"],
                     uses=[by_name[x] for x in dep["calls"].split(" | ") if x],
                     later=[by_name[x] for x in dep["called_by"].split(" | ") if x])
    for file in commentary_chapters():
        for r in read_lines(file):
            c = cards[refs[r["id"]]]
            c["uses"] = r.get("uses", [])
            for j in c["uses"]:
                cards[refs[j]].setdefault("later", []).append(r["id"])
    # Adjacent entries in the edited order can differ from the numeric order.
    order = defaultdict(list)
    related = defaultdict(list)
    for k, g in all_notes.items():
        related[g["book"], g["section"]].append(k)
        order[g["author"]].append(refs[k])
    for k, g in all_notes.items():
        c = cards[refs[k]]
        c["related"] = [j for j in related[g["book"], g["section"]] if k != j]
    for a, keys in order.items():
        used = set(keys)
        index[a] = [x for x in index[a] if x not in used] + keys
    for r in read_lines(HERE / "Replay.jsonl"):
        c = cards[refs[by_name[r["name"]]]]
        c["replay"] = dict(number=r["number"], note=r["note"], text=r["formula"], source=r["url"],
                           page=r["page"], trace=r["trace"], later=r["used_by"],
                           **snippet(HERE / "Replay.lean", r["new"]))
    for r in tractatus():
        for k in r["items"]:
            cards[refs[k]]["number"] = r["number"]
    assets = {p.name: "data:image/svg+xml;base64," + base64.b64encode(p.read_bytes()).decode()
              for p in HERE.glob("*.svg")}
    seen = {}
    with (HERE / "axioms.csv").open(encoding="utf8") as f:
        for row in csv.DictReader(f):
            seen.setdefault(row["file"], []).append((row["theorem"], row["standard_axioms"]))
    from companion import companion
    more = companion()
    short = defaultdict(list)
    sources = {}
    for file, rows in seen.items():
        p = HERE / file
        a, doc = EXTRA[p.stem]
        source = p.read_text(encoding="utf8").splitlines()
        decls = [(n, l.split()[1]) for n, l in enumerate(source, 1) if l.startswith(("theorem ", "lemma "))]
        require(len(decls) == len(rows), file)
        for (n, label), (name, deps) in zip(decls, rows):
            require(name.endswith("." + label), name)
            author = a
            if doc == "Inquiry" and ".Questions." in name:
                author = "Weatherson"
            key = f"../notes/{file}#L{n}"
            rec = cards.setdefault(key, {})
            rec.update(title=name, loc=f"{file} · {n}", author=author, supplement=doc, group="校读证明",
                       axioms=deps, **snippet(p, n))
            row = more[name]
            require(row["line"] == n and row["file"] == file, name + " supplementary anchor")
            rec.update(formula=row["formula"], back=row["back"], limit=row["limit"])
            if row["expanded"] != row["formula"]:
                rec["expanded"] = row["expanded"]
            if row["entry"]:
                rec["parent"] = row["entry"]
                cards[refs[row["entry"]]].setdefault("checks", []).append(key)
            if key not in index[author]:
                index[author].append(key)
            sources[file, n] = key
            for tok in {label, name, ".".join(name.split(".")[-2:])}:
                short[doc, tok].append(key)
    return refs, assets, short, sources


def supplementary(cards, index, snippet, web, link):
    refs, assets, short, sources = prepare(cards, index, snippet)
    replay = {c["replay"]["number"]: k for k, c in cards.items() if "replay" in c}
    files = {str((ROOT / c["path"]).resolve()) + "#L" + str(c["line"]): k for k, c in cards.items()}
    docs = {}
    for author, collection in ESSAYS.items():
        for doc in collection:
            path = HERE / (doc + ".md")
            rows = path.read_text(encoding="utf8").splitlines()
            d = block_form(author, rows[0].lstrip("# "))
            d["also"] = ALSO.get(doc, [])
            docs[doc] = d

            def target(label, url):
                label = escape(label.strip(chr(96)))
                url = url.strip("<>")
                if url.startswith(("http://", "https://")):
                    return f'<a href="{escape(url)}" target="_blank" rel="noopener noreferrer">{label}</a>'
                raw, _, anchor = url.partition("#")
                dest = (path if not raw else path.parent / raw).resolve()
                key, cmd = "", ""
                require(dest.is_relative_to(ROOT.parent) and dest.is_file(), str(path) + " " + url)
                if dest.parent == HERE and dest.suffix == ".md":
                    if dest.stem == "Replay-lines":
                        if anchor.startswith("n"):
                            key = replay[int(anchor[1:])]
                        else:
                            cmd = "replay"
                    elif dest.stem == "Tractatus-lines":
                        cmd = "tract"
                    else:
                        cmd = "doc:" + dest.stem + "/" + anchor
                elif dest.name == "Points.html":
                    cmd = "points"
                elif dest.parent == ROOT / "systems" and dest.suffix == ".md":
                    cmd = "nav:" + dest.stem
                elif dest.parent == ROOT.parent / "catalog" / "texts" and dest.suffix == ".md" and anchor:
                    key = "../../catalog/texts/" + dest.name + "#" + anchor
                    require(key in cards, str(path) + " " + url)
                elif dest.suffix == ".lean":
                    key = files.get(str(dest) + "#" + anchor)
                    if not key and not anchor:
                        snippet(dest, 1)
                        cmd = "file:" + dest.relative_to(ROOT).as_posix()
                if key:
                    return f'<button class="ref" data-proof="{escape(key)}">{label}</button>'
                if cmd:
                    return f'<button class="ref" data-cmd="{escape(cmd)}">{label}</button>'
                external = web + dest.relative_to(ROOT.parent).as_posix() + ("#" + anchor if anchor else "")
                return f'<a target="_blank" rel="noopener noreferrer" href="{escape(external)}">{label} ↗</a>'

            def code(text):
                tok = unescape(text[1:-1])
                matches = short[doc, tok]
                if len(matches) == 1:
                    return f'<button class="ref" data-proof="{escape(matches[0])}">{escape(tok)}</button>'
                return "<code>" + escape(tok) + "</code>"

            def rich(s):
                # Avoid interpreting quoted markup or mathematical punctuation as HTML.
                require(s.count("](") == len(link.findall(s)), s)
                parts = []
                pos = 0

                def plain(t):
                    return re.sub(chr(96) + "[^" + chr(96) + "]+" + chr(96),
                                  lambda m: code(m[0]), escape(t))
                for m in link.finditer(s):
                    parts.extend([plain(s[pos:m.start()]), target(m[1], m[2])])
                    pos = m.end()
                parts.append(plain(s[pos:]))
                return "".join(parts)

            i = 1
            while i < len(rows):
                row = rows[i]
                i += 1
                if not row:
                    continue
                where = i
                if row.startswith("!["):
                    alt, img = link.findall(row)[0]
                    tag = f'<img src="{assets[img]}" alt="{escape(alt)}">'
                elif row.startswith(("~~~", chr(96)*3)):
                    fence = row[:3]
                    block = []
                    while i < len(rows) and not rows[i].startswith(fence):
                        block.append(rows[i])
                        i += 1
                    require(i < len(rows), f"Fence in {path}")
                    i += 1
                    tag = "<pre>" + escape("\n".join(block)) + "</pre>"
                elif row.startswith("|"):
                    def cells(line, td):
                        return "<tr>" + "".join(f"<{td}>" + rich(v.strip()) + f"</{td}>"
                                               for v in line.strip("|").split("|")) + "</tr>"
                    tag = '<div class="matrix"><table><thead>' + cells(row, "th") + "</thead><tbody>"
                    require(re.fullmatch(r"[- :|]+", rows[i]), rows[i])
                    i += 1
                    while i < len(rows) and rows[i].startswith("|"):
                        tag += cells(rows[i], "td")
                        i += 1
                    tag += "</tbody></table></div>"
                elif row.startswith("#"):
                    tag = "<h3>" + rich(row.lstrip("# ")) + "</h3>"
                elif row.startswith("> "):
                    tag = "<blockquote>" + rich(row[2:]) + "</blockquote>"
                else:
                    tag = "<p>" + rich(row) + "</p>"
                anchor = re.sub(r"[^\w -]", "", row.lstrip("# ").lower()).replace(" ", "-") if row.startswith("#") else ""
                text = link.sub(lambda m: m[1], "\n".join(rows[where-1:i]))
                d["blocks"].append(dict(line=where, html=tag, text=text, anchor=anchor))
                for key in dict.fromkeys(re.findall('data-proof="([^"]+)"', tag)):
                    rec = cards[unescape(key)]
                    if rec.get("supplement"):
                        rec.setdefault("citations", []).append([doc, where])
    return dict(docs=docs, ids=refs, tract=tractatus(), replay=replay,
                points=(HERE / "Points.html").read_text(encoding="utf8"))
