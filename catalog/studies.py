"""Join the two Chinese reading series to the arguments and theorems by verified keys."""
import csv
import json
from pathlib import Path
import sys

BOOK = Path(__file__).resolve().parents[1] / "corpus"
sys.path.insert(0, str(BOOK / "tools"))

import chinese
from commentary import KINDS, entries, notes, read_lines, tractatus
from system_readings import AUTHORS, locations, references, study, lines

SCHEMA = """
CREATE TABLE commentary (
  id TEXT PRIMARY KEY, author TEXT NOT NULL, book TEXT NOT NULL, section INTEGER NOT NULL,
  work TEXT, title TEXT, url TEXT, locator TEXT, words TEXT, context TEXT, kind TEXT,
  claim TEXT, scope_note TEXT, address TEXT,
  theorem_name TEXT UNIQUE REFERENCES theorem(name),
  argument_id TEXT UNIQUE REFERENCES argument(id),
  CHECK(theorem_name IS NOT NULL OR argument_id IS NOT NULL)
);
CREATE INDEX by_book ON commentary(book,section);
CREATE TABLE essay_paragraph (
  author TEXT, line INTEGER, section TEXT, markdown TEXT NOT NULL,
  PRIMARY KEY(author,line)
);
CREATE TABLE essay_reference (
  author TEXT, line INTEGER, theorem_name TEXT REFERENCES theorem(name),
  FOREIGN KEY(author,line) REFERENCES essay_paragraph(author,line),
  PRIMARY KEY(author,line,theorem_name)
);
CREATE INDEX by_theorem ON essay_reference(theorem_name);
CREATE TABLE reconstruction (
  theorem_name TEXT PRIMARY KEY, author TEXT NOT NULL, line INTEGER NOT NULL,
  url TEXT, locator TEXT, words TEXT, gloss TEXT, context TEXT, formula TEXT NOT NULL,
  back_translation TEXT, scope_note TEXT, source TEXT, proof_line INTEGER, standard_axioms TEXT,
  FOREIGN KEY(author,line) REFERENCES essay_paragraph(author,line)
);
CREATE TABLE scope_test (
  theorem_name TEXT PRIMARY KEY REFERENCES reconstruction, change_note TEXT,
  altered_formula TEXT, refutation TEXT, proof TEXT UNIQUE, proof_line INTEGER, standard_axioms TEXT
);
CREATE TABLE tractatus (
  number TEXT PRIMARY KEY, position INTEGER UNIQUE, reading TEXT NOT NULL
);
CREATE TABLE tractatus_edition (
  number TEXT REFERENCES tractatus, edition TEXT, url TEXT, PRIMARY KEY(number,edition)
);
CREATE TABLE tractatus_entry (
  number TEXT REFERENCES tractatus, entry TEXT PRIMARY KEY REFERENCES commentary(id)
);
CREATE TABLE begriffsschrift (
  number INTEGER PRIMARY KEY, entry TEXT UNIQUE REFERENCES commentary(id),
  page INTEGER, url TEXT, formula TEXT, reading TEXT, trace TEXT, replay_line INTEGER
);
CREATE TABLE begriffsschrift_use (
  premise INTEGER REFERENCES begriffsschrift, result INTEGER REFERENCES begriffsschrift,
  PRIMARY KEY(premise,result)
);
CREATE TABLE supplementary_proof (
  name TEXT PRIMARY KEY, path TEXT, line INTEGER, standard_axioms TEXT, UNIQUE(path,line)
);
CREATE VIEW parallel_reading AS
 SELECT c.id, c.author, c.work, c.title, c.url, c.locator, c.words, c.context, c.kind, c.claim,
        c.scope_note, coalesce(t.formula, a.formula) AS formula, c.theorem_name, c.argument_id,
        c.address
 FROM commentary c LEFT JOIN theorem t ON t.name=c.theorem_name
 LEFT JOIN argument a ON a.id=c.argument_id;
"""


def axiom_rows(folder):
    with (BOOK / folder / "axioms.csv").open(encoding="utf8", newline="") as f:
        yield from csv.DictReader(f)


def links():
    """Index the C cases by their theorem and chapters by the stable argument ID."""
    result = {}
    for key, r in entries().items():
        if key.isdigit() and not r["case"]:
            continue
        name = f"C{r['case']:02}" if key.isdigit() else key
        g = notes()[key]
        if name in result:
            raise ValueError(name)
        result[name] = (g["address"], g["author"], r["proofs"][0][0], r["formula"])
    return result


def fill(db):
    db.executescript(SCHEMA)
    keys = {}
    for key, g in notes().items():
        r = entries()[key]
        name = r["name"] if key.isdigit() else None
        if name:
            keys[name] = key
        arg = (f"C{r['case']:02}" if r["case"] else None) if name else key
        db.execute("INSERT INTO commentary VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", (
            key, g["author"], g["book"], g["section"], g["work"], g["title"], g["source"],
            g["location"], g["words"], g["context"], KINDS[g["kind"]], g["claim"], g["limit"],
            "corpus/notes/" + g["address"], name, arg))
    # Each Chinese text has its own chapter page with the full proof in place.
    extra = {}
    for chapter in chinese.NAMES:
        source = BOOK.parent / "catalog/chapters" / (chapter + ".jsonl")
        for number, row in enumerate(read_lines(source), 1):
            key = row["id"]
            extra[key] = row
            author = row["work"].split(" · ")[0]
            db.execute("INSERT INTO commentary VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", (
                key, author, chapter, number, row["work"], row["title"], row["source_url"],
                row["locator"], row["source_words"], row["source_reading"], row["kind"],
                row["back_translation"], row["scope_note"],
                f"catalog/texts/{chapter}.md#{key.lower()}", None, key))
    for key, formula in db.execute("SELECT id, formula FROM parallel_reading"):
        record = extra[key] if key in extra else entries()[key]
        if formula != record["formula"]:
            raise ValueError("Mismatched formula " + key)
    if db.execute("SELECT name FROM theorem EXCEPT SELECT theorem_name FROM commentary").fetchone():
        raise ValueError("Missing Chinese base reading")
    if db.execute("SELECT id FROM argument WHERE collection <> 'kant' EXCEPT SELECT argument_id FROM commentary").fetchone():
        raise ValueError("Missing Chinese argument reading")
    for author in AUTHORS:
        title = ""
        for n, s in enumerate(lines(BOOK / "systems" / (author + ".md")), 1):
            if s.startswith("#"):
                title = s.lstrip("# ")
            if s:
                db.execute("INSERT INTO essay_paragraph VALUES (?,?,?,?)", (author, n, title, s))
    cited = {(a, n, t) for a, _, n, t, _, _ in references()}
    db.executemany("INSERT INTO essay_reference VALUES (?,?,?)", sorted(cited))
    readings, tests = study()
    loc = locations()
    ax = {r["theorem"]: r["standard_axioms"] for r in axiom_rows("systems")}
    for name, r in readings.items():
        db.execute("INSERT INTO reconstruction VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)", (
            name, r["author"], loc[name][1], r["source"], r["location"], r["words"], r["gloss"],
            r["context"], r["formula"], r["back"], r["limit"], "corpus/systems/" + r["file"],
            r["line"], ax[name]))
        if name in tests:
            t = tests[name]
            db.execute("INSERT INTO scope_test VALUES (?,?,?,?,?,?,?)", (
                name, t["note"], t["altered"], t["counter"], t["test"], t["line"], ax[t["test"]]))
    for pos, r in enumerate(tractatus(), 1):
        n = r["number"]
        db.execute("INSERT INTO tractatus VALUES (?,?,?)", (n, pos, r["claim"]))
        db.executemany("INSERT INTO tractatus_edition VALUES (?,?,?)",
                       [(n, text, url) for text, url in r["links"]])
        db.executemany("INSERT INTO tractatus_entry VALUES (?,?)", [(n,k) for k in r["items"]])
    uses = []
    for r in read_lines(BOOK / "notes/Replay.jsonl"):
        db.execute("INSERT INTO begriffsschrift VALUES (?,?,?,?,?,?,?,?)", (
            r["number"], keys[r["name"]], r["page"], r["url"], r["formula"], r["note"], r["trace"], r["new"]))
        uses.extend((r["number"], k) for k in r["used_by"])
    db.executemany("INSERT INTO begriffsschrift_use VALUES (?,?)", uses)
    from check_corpus import declarations
    inventory = {}
    for r in axiom_rows("notes"):
        src = BOOK / "notes" / r["file"]
        if src not in inventory:
            positions = [n for n,l in enumerate(lines(src),1) if l.startswith(("theorem ", "lemma "))]
            names = list(declarations(src))
            if len(names) != len(positions):
                raise ValueError(("Declaration count", src.name))
            inventory[src] = dict(zip(names, positions))
        n = inventory[src].pop(r["theorem"])
        if not r["theorem"].endswith("." + lines(src)[n-1].split()[1]):
            raise ValueError((src.name, r["theorem"]))
        db.execute("INSERT INTO supplementary_proof VALUES (?,?,?,?)",
                   (r["theorem"], "corpus/notes/" + r["file"], n, r["standard_axioms"]))
    if any(inventory.values()):
        raise ValueError("Incomplete supplementary proof inventory")
    if db.execute("PRAGMA foreign_key_check").fetchone() or db.execute("PRAGMA integrity_check").fetchone() != ("ok",):
        raise ValueError("Database integrity check failed")
    for table in ("commentary", "essay_paragraph", "essay_reference", "reconstruction", "scope_test",
                  "tractatus", "tractatus_entry", "begriffsschrift", "begriffsschrift_use", "supplementary_proof"):
        print(table, db.execute("SELECT count(*) FROM " + table).fetchone()[0])
