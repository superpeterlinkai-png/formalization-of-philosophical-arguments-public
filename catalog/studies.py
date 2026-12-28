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
  name TEXT PRIMARY KEY, path TEXT, line INTEGER, standard_axioms TEXT,
  formula TEXT NOT NULL, back_translation TEXT NOT NULL, scope_note TEXT NOT NULL,
  entry TEXT REFERENCES commentary, address TEXT NOT NULL UNIQUE,
  expanded TEXT NOT NULL, UNIQUE(path,line)
);
CREATE INDEX by_parent_proof ON supplementary_proof(entry);
CREATE TABLE lean_declaration (
  name TEXT PRIMARY KEY, kind TEXT NOT NULL, path TEXT NOT NULL, line INTEGER NOT NULL,
  UNIQUE(path,line)
);
CREATE TABLE lean_link (
  origin TEXT REFERENCES lean_declaration, target TEXT REFERENCES lean_declaration,
  kind TEXT NOT NULL CHECK(kind IN ('term','proof')),
  CHECK(origin != target), PRIMARY KEY(origin, target, kind)
) WITHOUT ROWID;
CREATE INDEX lean_incoming ON lean_link(target, kind);
CREATE TABLE variant_proof (
  name TEXT PRIMARY KEY REFERENCES lean_declaration, entry TEXT REFERENCES commentary,
  formula TEXT NOT NULL, expanded TEXT NOT NULL, back_translation TEXT NOT NULL,
  scope_note TEXT NOT NULL, address TEXT NOT NULL UNIQUE
);
CREATE TABLE revision (
  prior_target TEXT PRIMARY KEY, current_target TEXT UNIQUE NOT NULL,
  prior_name TEXT NOT NULL, current_name TEXT NOT NULL,
  prior_formula TEXT NOT NULL, current_formula TEXT NOT NULL, locator TEXT NOT NULL,
  UNIQUE(prior_target,current_target), CHECK (prior_formula != current_formula)
);
CREATE TABLE source_review (
  unit TEXT PRIMARY KEY, corpus_group TEXT NOT NULL,
  entry TEXT REFERENCES commentary, path TEXT NOT NULL, locator TEXT NOT NULL,
  edited_layers TEXT NOT NULL, note TEXT NOT NULL,
  before_digest TEXT NOT NULL, after_digest TEXT NOT NULL
);
CREATE TABLE source_verdict (
  unit TEXT REFERENCES source_review, reader TEXT CHECK(reader IN ('A','B','C')),
  source TEXT NOT NULL CHECK (source IN ('E','Q','D','U','N')),
  wording TEXT NOT NULL CHECK (wording IN ('E','Q','D','U','N')),
  lean TEXT NOT NULL CHECK (lean IN ('E','Q','D','U','N')),
  reason TEXT NOT NULL, proposal TEXT, PRIMARY KEY(unit,reader)
) WITHOUT ROWID;
CREATE VIEW source_agreement AS
 SELECT r.*, a.reader AS first_reader, b.reader AS second_reader,
        CASE WHEN a.source<>'N' AND b.source<>'N' THEN a.source=b.source END AS source_same, CASE WHEN a.wording<>'N' AND b.wording<>'N' THEN a.wording=b.wording END AS wording_same,
        CASE WHEN a.lean<>'N' AND b.lean<>'N' THEN a.lean=b.lean END AS lean_same,
        CASE WHEN a.source<>'N' AND b.source<>'N' THEN a.source='E' AND b.source='E' END AS source_both_e,
        CASE WHEN a.wording<>'N' AND b.wording<>'N' THEN a.wording='E' AND b.wording='E' END AS wording_both_e,
        CASE WHEN a.lean<>'N' AND b.lean<>'N' THEN a.lean='E' AND b.lean='E' END AS lean_both_e
 FROM source_review r JOIN source_verdict a USING(unit)
 JOIN source_verdict b USING(unit) WHERE a.reader < b.reader;
CREATE TABLE paired_review (
  version TEXT NOT NULL CHECK (version IN ('before','after','retained','chapter','reading','control','supplement','followup')),
  target TEXT NOT NULL,
  entry TEXT REFERENCES commentary, reconstruction TEXT REFERENCES reconstruction,
  shown_formula TEXT NOT NULL, shown_back TEXT NOT NULL, shown_symbols TEXT,
  definitions TEXT NOT NULL, source TEXT NOT NULL,
  supplement TEXT REFERENCES supplementary_proof, variant TEXT REFERENCES variant_proof,
  PRIMARY KEY(version,target),
  CHECK ((entry IS NOT NULL) + (reconstruction IS NOT NULL) + (supplement IS NOT NULL) + (variant IS NOT NULL) = 1),
  CHECK (target = coalesce(entry,reconstruction,supplement,variant) OR variant IS NOT NULL OR supplement IS NOT NULL),
  CHECK (version='followup' OR (version IN ('reading','control')) = (reconstruction IS NOT NULL)),
  CHECK (version='followup' OR (variant IS NULL AND (version='supplement') = (supplement IS NOT NULL)))
);
CREATE TRIGGER check_revised_target BEFORE INSERT ON paired_review
WHEN (NEW.variant IS NOT NULL OR NEW.supplement IS NOT NULL)
  AND NEW.target != coalesce(NEW.variant, NEW.supplement)
  AND NOT EXISTS (SELECT 1 FROM revision x WHERE x.prior_target=NEW.target
                  AND x.current_target=coalesce(NEW.variant, NEW.supplement) AND x.prior_formula=NEW.shown_formula)
BEGIN SELECT RAISE(ABORT,'No checked revision for historical proof'); END;
CREATE TABLE paired_verdict (
  version TEXT, target TEXT, pass INTEGER NOT NULL CHECK(pass IN (1,2)),
  number TEXT NOT NULL UNIQUE, verdict TEXT NOT NULL CHECK(verdict IN ('E','D','U')),
  reason TEXT NOT NULL,
  PRIMARY KEY(version,target,pass),
  FOREIGN KEY(version,target) REFERENCES paired_review(version,target)
);
CREATE VIEW paired_reading AS
 SELECT p.*, a.number AS first_number, a.verdict AS first_verdict, a.reason AS first_reason,
        b.number AS second_number, b.verdict AS second_verdict, b.reason AS second_reason,
        coalesce(c.claim,r.back_translation,s.back_translation,v.back_translation) AS current_back,
        coalesce(p.entry,p.reconstruction,p.supplement,p.variant) AS current_target,
        CASE WHEN p.version = 'control' THEN t.altered_formula
             ELSE coalesce(c.formula,r.formula,s.formula,v.formula) END AS current_formula
 FROM paired_review p JOIN paired_verdict a USING (version,target)
 JOIN paired_verdict b USING (version,target)
 LEFT JOIN parallel_reading c ON p.entry = c.id
 LEFT JOIN reconstruction r ON p.reconstruction = r.theorem_name
 LEFT JOIN scope_test t ON r.theorem_name = t.theorem_name
 LEFT JOIN supplementary_proof s ON p.supplement = s.name
 LEFT JOIN variant_proof v ON p.variant = v.name
 WHERE a.pass = 1 AND b.pass = 2;
CREATE VIEW paired_counts AS
 SELECT version, count(*) AS items, sum(first_verdict = second_verdict) AS same_verdict,
        sum(first_verdict='E' AND second_verdict='E') AS both_equivalent,
        sum(first_verdict='D' AND second_verdict='D') AS both_different,
        sum(first_verdict='U' AND second_verdict='U') AS both_uncertain
 FROM paired_reading GROUP BY version;
CREATE VIEW paired_latest AS
 SELECT p.* FROM paired_reading p
 WHERE p.version NOT IN ('before','control') AND
       (p.version='followup' OR NOT EXISTS
        (SELECT 1 FROM paired_review z WHERE z.version='followup' AND z.target=p.target));
CREATE VIEW paired_unchanged AS
 SELECT * FROM paired_latest
 WHERE current_formula = shown_formula AND current_back = shown_back;
CREATE TABLE review_trial (
  series TEXT NOT NULL, number TEXT NOT NULL, target TEXT NOT NULL,
  entry TEXT REFERENCES commentary, reconstruction TEXT REFERENCES reconstruction,
  kind TEXT NOT NULL CHECK (kind IN ('original','changed_formula','changed_back')),
  shown_formula TEXT NOT NULL, shown_back TEXT NOT NULL,
  verdict TEXT NOT NULL CHECK(verdict IN ('E','D','U')), reason TEXT NOT NULL,
  PRIMARY KEY(series,number),
  CHECK ((entry IS NULL) <> (reconstruction IS NULL))
);
CREATE INDEX by_target ON review_trial(series,target);
CREATE VIEW review_counts AS
 SELECT series, kind, count(*) AS presentations, count(DISTINCT target) AS items,
        sum(verdict='E') AS equivalent, sum(verdict='D') AS different, sum(verdict='U') AS unclear
 FROM review_trial GROUP BY series,kind;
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


def compiled_links(db):
    from terms import records, PROOFS
    ix = records()
    db.executemany("INSERT INTO lean_declaration VALUES (?,?,?,?)",
                   [(n, r["kind"], "corpus/" + r["path"], r["line"]) for n, r in ix.items()])
    edges = []
    for n, r in ix.items():
        for field, kind in (("terms", "term"), ("calls", "proof")):
            for target in r.get(field, []):
                is_proof = ix[target]["kind"] in PROOFS
                if is_proof != (kind == "proof") or is_proof and r["kind"] not in PROOFS:
                    raise ValueError(("Declaration kind", n, target))
                edges.append((n, target, kind))
    db.executemany("INSERT INTO lean_link VALUES (?,?,?)", edges)
    from variants import readings
    for n, q in readings().items():
        if (q["path"], q["line"]) != (ix[n]["path"], ix[n]["line"]):
            raise ValueError(("Essay or chapter test", n))
        db.execute("INSERT INTO variant_proof VALUES (?,?,?,?,?,?,?)",
                   (n, q.get("entry"), q["formula"], q["expanded"], q["back"], q["limit"], q["address"]))
    for n, p, i in db.execute("SELECT name, path, line FROM supplementary_proof"):
        if (p, i) != ("corpus/" + ix[n]["path"], ix[n]["line"]):
            raise ValueError(("Source location", n, p, i))


def source_records(db):
    from source_pairs import DATA, REV, jl, audit
    rows = jl(DATA)
    audit(rows)
    for row in rows:
        k = row["id"]
        db.execute("INSERT INTO source_review VALUES (?,?,?,?,?,?,?,?,?)", (
            k, row["group"], k if k.isdigit() else None, row["path"], row["reference"],
            json.dumps(row["edits"], ensure_ascii=False), row["note"], row["before"], row["after"]))
        for reader, (verdict, reason, proposal) in row["reviews"].items():
            db.execute("INSERT INTO source_verdict VALUES (?,?,?,?,?,?,?)", (
                k, reader, *verdict, reason, None if proposal == "-" else proposal))
    if db.execute("SELECT count(*) FROM source_agreement").fetchone() != (len(rows),):
        raise ValueError("Incomplete paired review for " + REV)


def paired_records(db):
    from repeated_review import paired
    from retained_review import retained
    series = paired()
    series["retained"] = retained(series)
    from companion_review import supplementary
    series["supplement"] = supplementary()
    from followup_review import followup
    series["followup"] = followup(series)
    from revisions import revisions, current_key
    for k, r in revisions().items():
        db.execute("INSERT INTO revision VALUES (?,?,?,?,?,?,?)",
                   (k, r["current"], r["prior_name"], r["name"], r["prior"], r["formula"], r["locator"]))
    variants = {k for k, in db.execute("SELECT name FROM variant_proof")}
    for version, items in series.items():
        for k, row in items.items():
            supplement = current_key(k) if k.startswith("Recheck.") else None
            reconstruction = k if k.startswith("Read.") else None
            variant = current_key(k) if current_key(k) in variants else None
            entry = k if not (supplement or reconstruction or variant) else None
            db.execute("INSERT INTO paired_review VALUES (?,?,?,?,?,?,?,?,?,?,?)", (
                version, k, entry, reconstruction, row["formula"], row["back"],
                row.get("symbols"), row["definitions"], row["source"], supplement, variant))
            for i, reply in enumerate(row["reviews"], 1):
                db.execute("INSERT INTO paired_verdict VALUES (?,?,?,?,?,?)", (
                    version, k, i, reply["number"], reply["verdict"], reply["reason"]))
    counts = dict(db.execute("SELECT version, items FROM paired_counts"))
    if counts != {"before": 250, "after": 250, "retained": 4487, "chapter": 157,
                  "reading": 548, "control": 35, "supplement": 1188, "followup": 609}:
        raise ValueError(counts)
    if db.execute("SELECT count(*), count(DISTINCT target) FROM paired_latest").fetchone() != (6692,6692):
        raise ValueError("Review targets")
    deltas = {k: (new,shown,form) for k,new,shown,form in db.execute(
        "SELECT target,current_target,shown_formula,current_formula FROM paired_latest"
        " WHERE current_formula IS NOT shown_formula")}
    if deltas != {k: (r["current"],r["prior"],r["formula"]) for k,r in revisions().items()}:
        raise ValueError(("Unrecorded formula change", sorted(deltas)[:25]))
    ctrl_changes = {k: (prior, current) for k, prior, current in db.execute(
        "SELECT target,shown_formula,current_formula FROM paired_reading"
        " WHERE version = 'control' AND current_formula IS NOT shown_formula")}
    if ctrl_changes != {k: (r["prior_test"],r["current_test"]) for k,r in revisions().items()
                        if "prior_test" in r}:
        raise ValueError(("Unrecorded change to a scope test", sorted(ctrl_changes)))
    for version, k, now in db.execute("SELECT version, target, current_back FROM paired_reading"):
        if series[version][k]["now"] != now:
            raise ValueError(("Current wording", version, k))


def review_records(db):
    """Retain exactly what was judged. An original can occur in both sessions."""
    def insert(series, number, target, which, formula, text, verdict, reason):
        themed = target.startswith("Read.")
        if themed:
            key = None
        elif series == "cases":
            key = case_ids[target]
        else:
            key = target
        db.execute("INSERT INTO review_trial VALUES (?,?,?,?,?,?,?,?,?,?)", (
            series, number, target, key, target if themed else None, which, formula, text, verdict, reason))

    case_ids = {f"C{r['case']:02}": key for key, r in entries().items() if r["case"]}
    folder = BOOK / "data"
    first = json.loads((folder / "back_translation_review.json").read_text(encoding="utf8"))
    labels = {"match": "E", "different": "D", "uncertain": "U"}
    for group, keys in first["order"].items():
        for j, k in enumerate(keys, 1):
            r = first["items"][k]
            verdict, reason = r["ratings"][group]
            edit = r["edit"]
            text, kind = r["baseline"], "original"
            if edit and edit["group"] == group:
                text = text.replace(edit["before"], edit["after"])
                kind = "changed_back"
            insert("cases", group + f"{j:02}", k, kind, r["formula"], text, labels[verdict], reason)

    from review_rounds import sample
    from reader_review import reader
    from numbered_review import numbered
    for name, rows in (("second", sample()), ("reader", reader()), ("numbered", numbered())):
        for r in rows:
            for i, t in enumerate(r["reviews"]):
                altered = t["number"][0] == r["switch"] if name == "second" else i == 1
                field = "changed" if name == "second" else "altered"
                insert(name, t["number"], r["id"], "changed_formula" if altered else "original",
                       r[field] if altered else r["formula"], r["back"], t["verdict"], t["reason"])
    # Series overlap. Counts refer to recorded presentations, never pooled estimates.
    expected = {"cases": (88, 24), "second": (136, 34), "reader": (548, 35), "numbered": (4737, 0)}
    for name, counts in expected.items():
        result = db.execute("SELECT sum(kind='original'), sum(kind <> 'original') "
                            "FROM review_trial WHERE series=?", (name,)).fetchone()
        if result != counts:
            raise ValueError((name, counts, result))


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
    from companion import sheets
    readings = {r['name']: (r, f'notes/companion/{stem}.md#s{i}')
                for _, _, stem, block in sheets() for i, r in enumerate(block, 1)}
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
        row, addr = readings.pop(r["theorem"])
        if (row["file"], row["line"]) != (r["file"], n):
            raise ValueError("Unexpected declaration " + r["theorem"])
        db.execute("INSERT INTO supplementary_proof VALUES (?,?,?,?,?,?,?,?,?,?)",
                   (r["theorem"], "corpus/notes/" + r["file"], n, r["standard_axioms"],
                    row["formula"], row["back"], row["limit"], row["entry"] or None, addr, row["expanded"]))
    if any(inventory.values()) or readings:
        raise ValueError("Incomplete supplementary proof inventory")
    compiled_links(db)
    review_records(db)
    paired_records(db)
    source_records(db)
    if db.execute("PRAGMA foreign_key_check").fetchone() or db.execute("PRAGMA integrity_check").fetchone() != ("ok",):
        raise ValueError("Database integrity check failed")
    for table in ("commentary", "essay_paragraph", "essay_reference", "reconstruction", "scope_test",
                  "tractatus", "tractatus_entry", "begriffsschrift", "begriffsschrift_use", "supplementary_proof", "review_trial",
                  "lean_declaration", "lean_link", "variant_proof", "paired_review", "paired_verdict",
                  "source_review", "source_verdict"):
        print(table, db.execute("SELECT count(*) FROM " + table).fetchone()[0])
