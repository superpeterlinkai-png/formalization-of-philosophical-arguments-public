#!/usr/bin/env python3
"""Search the base index, including Chinese commentary, or check references offline."""
import argparse
import csv
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "theorems.jsonl"


def records():
    with DATA.open(encoding="utf-8") as source:
        for line in source:
            yield json.loads(line)


def validate():
    sys.dont_write_bytecode = True
    # Reuse the corpus audit's namespace parser, without building Lean.
    from check_corpus import declarations, source_lines

    with (ROOT / "proofs.csv").open(encoding="utf-8-sig", newline="") as source:
        rows = list(csv.reader(source))[1:]
    inventory = {name: f"PhilosophyLean/{mod}.lean" for mod, name, *_ in rows}
    locations = {}
    for path in sorted((ROOT / "PhilosophyLean").glob("*.lean")):
        numbers = [i for i, s in enumerate(source_lines(path), 1) if re.match(r"^theorem\s", s)]
        names = list(declarations(path))
        if len(names) != len(numbers):
            raise ValueError(f"Unexpected declaration layout in {path.name}")
        for name, number in zip(names, numbers):
            if name in locations:
                raise ValueError(f"Duplicate Lean declaration {name}")
            locations[name] = (path.relative_to(ROOT).as_posix(), number)
    if len(rows) != 4391 or len(inventory) != 4391 or set(inventory) != set(locations):
        raise ValueError("Expected 4,391 unique theorem names shared by Lean and proofs.csv")
    seen, cases = set(), []
    for index, row in enumerate(records(), 1):
        name = row["name"]
        if name in seen or inventory.get(name) != row["file"] or (
            row["file"], row["line"]
        ) != locations.get(name):
            raise ValueError(f"Duplicate or mismatched reference at index line {index}: {name}")
        seen.add(name)
        if row["case"] is not None:
            cases.append(row["case"])
        if not all(row[k] for k in ("lean_signature", "formula", "structural_english", "readings")):
            raise ValueError(f"Missing theorem text for {name}")
        if not all(r["english"] and r["work"] and r["edition"] for r in row["readings"]):
            raise ValueError(f"Incomplete reading for {name}")
    if seen != set(inventory) or sorted(cases) != list(range(1, 57)):
        raise ValueError("Incomplete index or incorrect case numbering")
    with (ROOT / "paper/cases.csv").open(encoding="utf-8-sig", newline="") as handle:
        case_rows = list(csv.DictReader(handle))
    if [int(c["id"]) for c in case_rows] != list(range(1, 57)):
        raise ValueError("The supplementary crosswalk must contain ordered cases 1–56")
    for item in records():
        if item["case"]:
            c = case_rows[item["case"] - 1]
            if (c["theorem"], c["source"], int(c["line"]), c["title"], c["locator"]) != (
                 item["name"], item["file"], item["line"], item["case_title"], item["case_locator"]):
                raise ValueError(f"Supplementary crosswalk mismatch for {item['name']}")
    print("PASS. All 4,391 names and modules match proofs.csv and Lean. "
          "All declaration lines match. Cases 1–56 occur once each.")


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, (list, dict)):
        for item in value.values() if isinstance(value, dict) else value:
            yield from strings(item)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("query", nargs="?", help="case-insensitive substring of any text field")
    p.add_argument("--id", type=int, metavar="N", help="restrict to a base entry 1–4391")
    p.add_argument("--case", type=int, metavar="N", help="restrict to numbered case 1–56")
    p.add_argument("--limit", type=int, default=5, metavar="N", help="maximum hits (default 5, 0 for all)")
    p.add_argument("--jsonl", action="store_true", help="print complete matching records as JSON Lines")
    p.add_argument("--validate", action="store_true",
                   help="check all names, source locations and case numbers, then exit")
    args = p.parse_args()
    if args.validate:
        if args.query is not None or args.case is not None or args.id is not None or args.jsonl:
            p.error("use --validate without search arguments")
        return validate()
    if not args.query and args.case is None and args.id is None:
        p.error("supply a query, --id N, --case N or --validate")
    if args.id is not None and not 1 <= args.id <= 4391:
        p.error("the base entry must be in 1–4391")
    if args.limit < 0 or (args.case is not None and not 1 <= args.case <= 56):
        p.error("limit must be nonnegative and case must be in 1–56")
    query = (args.query or "").casefold()
    edits = json.loads((ROOT.parent / "catalog/annotations.json").read_text(encoding="utf8"))
    notes = json.loads((ROOT / "passages.json").read_text(encoding="utf8"))
    from commentary import KINDS, notes as all_notes
    readings = all_notes()
    hits = 0
    for n, row in enumerate(records(), 1):
        if args.id is not None and n != args.id:
            continue
        key = f"{n:04d}"
        g = readings[key]
        if g["name"] != row["name"]:
            raise ValueError(key)
        row["commentary"] = dict(g, label=KINDS[g["kind"]])
        if args.case is not None and row["case"] != args.case:
            continue
        if row["name"] in edits:
            change = edits[row["name"]]
            if row["formula"] != change["original"]:
                raise ValueError(row["name"])
            row["archived_formula"] = row["formula"]
            row["formula"] = change["formula"]
        if row["case"]:
            row["review"] = notes[f"C{row['case']:02d}"]
            if row["case_locator"] != row["review"]["locator"]:
                row["archived_case_locator"] = row["case_locator"]
                row["case_locator"] = row["review"]["locator"]
        if query and not any(query in s.casefold() for s in strings(row)):
            continue
        hits += 1
        if args.jsonl:
            print(json.dumps(row, ensure_ascii=False, separators=(",", ":")))
        else:
            label = f"  (case {row['case']})" if row["case"] else ""
            print(f"{row['name']}{label}\n{row['file']}:{row['line']}\n{row['formula']}")
            print(f"{key} · {g['work']} · {g['title']} · {KINDS[g['kind']]}")
            print(g["location"])
            if g["source"]:
                print(g["source"], g["words"])
            print(g["context"], g["claim"], g["limit"], "notes/" + g["address"], sep="\n")
            if row["case"]:
                print(f"{row['case_title']} · {row['case_locator']}")
                for field in ("edition_url", "reading", "back_translation", "scope_note"):
                    print(row["review"][field])
                print("Archived readings")
            for note in row["readings"]:
                print(f"{note['work']} · {note['locator'] or 'auxiliary result'}\n{note['english']}")
            print()
        if hits == args.limit:
            break
    if not hits:
        print("No matching theorem.", file=sys.stderr)
        return 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, TypeError, ValueError, csv.Error) as exc:
        raise SystemExit(f"Index error. {exc}") from None
