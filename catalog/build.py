"""Build the reading index and a local SQLite database using the standard library."""
import argparse
import parallel
import chinese
import collate
import studies
import csv
import json
from pathlib import Path
import re
import sqlite3
import tempfile
from functools import lru_cache

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BOOK = ROOT / "corpus"
KANT = ROOT / "studies/kant/lean"


def rows(path):
    with path.open(encoding="utf-8-sig", newline="") as file:
        yield from csv.DictReader(file)


def records(path):
    with path.open(encoding="utf-8") as file:
        for line in file:
            if line.strip():
                yield json.loads(line)


@lru_cache(maxsize=None)
def lines(path):
    return (ROOT / path).read_text(encoding="utf-8-sig").splitlines()


def proof_link(path, n, name):
    if not re.fullmatch(r"[A-Za-z0-9_./-]+[.]lean", path) or not (ROOT / path).resolve().is_relative_to(ROOT):
        raise ValueError(path)
    token = name.rsplit(".", 1)[-1]
    if n < 1 or not re.search(r"\btheorem\s+(?:[\w'.]+\.)?" + re.escape(token) + r"(?=\s|$|:)", lines(path)[n-1]):
        raise ValueError(f"Check {path}:{n} for {name}")
    return f"[`{token}`](../{path}#L{n})"


def cell(text):
    return text.replace("|", "\\|").replace("\n", " ")


SCHEMA = """
PRAGMA foreign_keys = ON;
CREATE TABLE alignment (
  argument_id TEXT PRIMARY KEY REFERENCES argument,
  back_translation TEXT NOT NULL CHECK(length(trim(back_translation)) > 0),
  scope_note TEXT NOT NULL CHECK(length(trim(scope_note)) > 0)
);
CREATE TABLE source_reading (
  argument_id TEXT PRIMARY KEY REFERENCES argument, explanation TEXT NOT NULL
);
CREATE TABLE theorem (
  name TEXT PRIMARY KEY, source TEXT NOT NULL, line INTEGER NOT NULL,
  formula TEXT, lean_signature TEXT, structural_english TEXT, standard_axioms TEXT
);
CREATE TABLE reading (
  theorem_name TEXT REFERENCES theorem, work TEXT, edition TEXT, locator TEXT, english TEXT
);
CREATE TABLE dependency (
  caller TEXT REFERENCES theorem, callee TEXT REFERENCES theorem, PRIMARY KEY(caller,callee)
);
CREATE TABLE argument (
  id TEXT PRIMARY KEY, collection TEXT, work TEXT, locator TEXT, title TEXT, formula TEXT
);
CREATE TABLE proof (
  argument_id TEXT REFERENCES argument, name TEXT, source TEXT, line INTEGER, premises TEXT,
  PRIMARY KEY(argument_id,name)
);
CREATE TABLE passage (
  argument_id TEXT PRIMARY KEY REFERENCES argument, url TEXT, fragment TEXT, symbols TEXT, kind TEXT
);
CREATE TABLE chapter_use (
  result TEXT REFERENCES argument, premise TEXT REFERENCES argument, PRIMARY KEY(result,premise)
);
CREATE TABLE ethica (
  label TEXT PRIMARY KEY, latin TEXT, demonstration TEXT, formula TEXT,
  page INTEGER, latin_text TEXT NOT NULL, note TEXT
);
CREATE TABLE ethica_reference (
  label TEXT REFERENCES ethica, cited TEXT REFERENCES ethica, PRIMARY KEY(label,cited)
);
CREATE INDEX reading_work ON reading(work);
CREATE INDEX reading_name ON reading(theorem_name);
CREATE INDEX reverse_edges ON dependency(callee);
CREATE INDEX proof_name ON proof(name);
"""


def build(db):
    db.executescript(SCHEMA)
    inventories = {row["theorem"]: row for row in rows(BOOK / "proofs.csv")}
    selected = {}
    notes = json.loads((BOOK / "passages.json").read_text(encoding="utf8"))
    for item in records(BOOK / "data/theorems.jsonl"):
        name = item["name"]
        entry = inventories[name]
        item["formula"] = parallel.annotated(item)
        db.execute("INSERT INTO theorem VALUES (?,?,?,?,?,?,?)", (
            name, "corpus/" + item["file"], item["line"], item["formula"],
            item["lean_signature"], item["structural_english"], entry["standard_axioms"]))
        for r in item["readings"]:
            db.execute("INSERT INTO reading VALUES (?,?,?,?,?)",
                       (name, r["work"], r["edition"], r["locator"], r["english"]))
        if item["case"] is not None:
            selected[str(item["case"])] = item
    if not set(parallel.ANNOTATIONS).issubset(inventories):
        raise ValueError("A notation record has no corresponding theorem")
    if db.execute("SELECT count(*) FROM theorem").fetchone()[0] != len(inventories):
        raise ValueError("Theorem index and proof inventory have different sizes")
    for caller, item in inventories.items():
        for callee in item["calls"].split(" | "):
            if callee:
                db.execute("INSERT INTO dependency VALUES (?,?)", (caller, callee))
    md = ["# Index of reconstructions", "",
          "[十七位作者](../corpus/systems/README.md) · [逐条核读](../corpus/notes/README.md) · "
          "[离线阅读器](../corpus/systems/Reader.zip)", "",
          "[Back-translations and semantic review](../corpus/SEMANTICS.md)", "", "[Source readings and additional proofs](../corpus/READINGS.md)", "",
          "[Research articles and verification](../README.md) · [Database and editorial procedure](README.md)", "",
          "[Spinoza](texts/Spinoza.md) · [Descartes](texts/Descartes.md) · [Marx](texts/Marx.md) · [Aristotle](texts/Aristotle.md) · [Ethica I–V](ETHICA.md)", "",
          "[Chinese philosophy · 中國哲學](CHINESE.md) · [道德經](texts/Daodejing.md) · [論語](texts/Analects.md) · [宋明理學](texts/SongMing.md)", "",
          "[Argument map](STRUCTURE.md) · [C01–C56](texts/Corpus.md) · [Leibniz](texts/Leibniz.md) · [Hume](texts/Hume.md) · [Husserl](texts/Husserl.md) · [Kant study](../studies/kant/README.md)","",
          "The C numbers follow the [56 cases](../corpus/paper/Philosophical_Arguments_56.pdf). "
          "The Q numbers belong to the [study of Kant](../studies/kant/README.md). "
          "Select an argument title in the main corpus to compare its source, formula and Lean type. Each proof link opens the declaration. The C series uses the edited case index with the [edition notes](README.md#edition-notes).", ""]
    def add(key, collection, work, locator, title, formula, proofs):
        if not proofs or not all([key, work, locator, title, formula]):
            raise ValueError(f"Incomplete argument {key}")
        db.execute("INSERT INTO argument VALUES (?,?,?,?,?,?)", (key, collection, work, locator, title, formula))
        links = []
        for name, path, n, premises in proofs:
            links.append(proof_link(path, n, name))
            db.execute("INSERT INTO proof VALUES (?,?,?,?,?)", (key, name, path, n, premises))
        page = 'Corpus' if collection == 'corpus' else collection
        label = cell(title)
        if page in ('Corpus',) + parallel.AUTHORS + chinese.NAMES:
            label = f"[{label}](texts/{page}.md#{key.lower()})"
        md.append(f"| {key} | {label} | {cell(locator)} | " + " · ".join(links) + " |")
    def heading(title):
        md.extend(["", "## " + title, "", "| ID | Argument | Reference | Proof |", "| --- | --- | --- | --- |"])

    prev = None
    for row in rows(BOOK / "paper/cases.csv"):
        work = row["author"] + " · " + row["work"]
        if work != prev:
            heading(work)
            prev = work
        t = selected.pop(row["id"])
        if (row["theorem"], row["locator"], row["title"]) != (t["name"], t["case_locator"], t["case_title"]):
            raise ValueError(row)
        add("C" + row["id"].zfill(2), "corpus", work, notes["C" + row["id"].zfill(2)]["locator"], row["title"],
            t["formula"], [(t["name"], "corpus/" + t["file"], t["line"], None)])
    if selected:
        raise ValueError("Case index incomplete")

    order = {a:n for n,a in enumerate(parallel.AUTHORS + chinese.NAMES)}
    for file in sorted((HERE / "chapters").glob("*.jsonl"), key=lambda f:(order.get(f.stem,99),f.stem)):
        older = None
        entries = list(records(file))
        if file.stem in parallel.MAPPED:
            order_of_works = list(dict.fromkeys(r['work'] for r in entries))
            entries.sort(key=lambda r: order_of_works.index(r['work']))
        for r in entries:
            if r['work'] != older:
                heading(r['work'])
                older = r['work']
            if not re.fullmatch("[A-Z][A-Z0-9]+-[0-9]+", r["id"]):
                raise ValueError("Use a stable chapter ID, e.g. ABC-001")
            add(r["id"], file.stem, r["work"], r["locator"], r["title"], r["formula"],
                [(p["name"], p["source"], int(p["line"]), p["premises"]) for p in r["proofs"]])
            if r.get("source_url"):
                db.execute("INSERT INTO passage VALUES (?,?,?,?,?)", (r["id"], r["source_url"],
                    r["source_words"], r["symbols"], r["kind"]))

        # A proof may refer to a result in another work by the same author.
        for r in entries:
            for premise in r.get("uses", []):
                db.execute("INSERT INTO chapter_use VALUES (?,?)", (r["id"], premise))

    heading("Kant · Systematic Unity in Kant’s Three Critiques")
    src = "studies/kant/lean/Critiques.lean"
    locations = {"Critiques." + line.split()[1]: n for n, line in enumerate(lines(src), 1)
                 if line.startswith("theorem ")}
    routes = {}
    for row in rows(KANT / "ProofIndex.csv"):
        work, section, key, name, premises = row.values()
        routes.setdefault(key, []).append((work, (name, src, locations[name], premises)))
    for row in rows(KANT / "Formulas.csv"):
        key, section, zh, en, de, formula, name, signature, premises = row.values()
        choices = routes[key]
        add(key, "kant", "Kant · " + " / ".join(w for w, _ in choices),
            "§" + section + " · " + " / ".join(w for w, _ in choices),
            zh + " · " + en + " · " + de, formula, [p for _, p in choices])

    prefix = "https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#"
    for file in ("foundations", "propositions"):
        for r in records(BOOK / "ethics" / (file + ".jsonl")):
            db.execute("INSERT INTO ethica VALUES (?,?,?,?,?,?,?)", (r["id"], prefix+r["latin"],
                       prefix+r["demo"] if "demo" in r else None, r["formula"],
                       r["page"], r["latin_text"], r.get("note")))
            for ref in r.get("cites", []):
                db.execute("INSERT INTO ethica_reference VALUES (?,?)", (r["id"], ref))
    def align(key, source, note):
        db.execute("INSERT INTO source_reading VALUES (?,?)", (key, source))
        db.execute("INSERT INTO alignment VALUES (?,?,?)",
                   (key, note["back_translation"], note["scope_note"]))

    for key, note in notes.items():
        align(key, note["reading"], note)
    for chapter in (HERE / "chapters").glob("*.jsonl"):
        for r in records(chapter):
            align(r["id"], r["source_reading"], r)

    guide = KANT.parent / "correspondence"
    cards = json.loads((guide / "passages.json").read_text(encoding="utf8"))
    gloss = json.loads((guide / "back_translations.json").read_text(encoding="utf8"))
    for key, note in gloss.items():
        ids = ("Q07K", "Q07G") if key == "Q07" else (key,)
        readings = [c["id"] + " · " + c["zh"] for c in cards if c["id"] in ids]
        if len(readings) != len(ids):
            raise ValueError(key)
        align(key, "\n".join(readings), note)
    if db.execute("SELECT id FROM argument EXCEPT SELECT argument_id FROM alignment").fetchone():
        raise ValueError("Missing back-translation")
    studies.fill(db)
    db.commit()
    for table in ("theorem", "dependency", "reading", "argument", "proof", "alignment", "passage", "source_reading", "chapter_use", "ethica", "ethica_reference"):
        print(table, db.execute("SELECT count(*) FROM " + table).fetchone()[0])
    return "\n".join(md) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh INDEX.md and research.sqlite")
    args = parser.parse_args()
    parallel.build(args.write)
    collate.audit()
    chinese.build(args.write)
    target = HERE / "INDEX.md"
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        path = Path(tmp) / "research.sqlite"
        db = sqlite3.connect(path)
        try:
            text = build(db)
        finally:
            db.close()
        if args.write:
            target.write_text(text, encoding="utf-8")
            path.replace(HERE / "research.sqlite")
        elif target.read_text(encoding="utf-8") != text:
            raise SystemExit("Stale index. Run make database and review the changes.")


if __name__ == "__main__":
    main()
