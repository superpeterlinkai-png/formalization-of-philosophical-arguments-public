#!/usr/bin/env python3
"""Audit the independent checks cited in the Chinese critical notes.
Replay.lean has its own kernel and diagram audit in replay.py.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from companion import verify_types, check_sheets
from check_corpus import ROOT, declarations, require
from system_readings import audit_module, table

DIR = ROOT / "notes"


def audited(path):
    names = list(declarations(path))
    require(names and all(n.startswith("Recheck.") for n in names), path.as_posix())
    printed = {}
    results = audit_module(path, "", len(names), printed=printed)
    return [(str(path.relative_to(DIR)), n, a) for n, a in results], printed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Save a new inventory after Lean verifies it")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    files = sorted(set(DIR.rglob("*.lean")) - {DIR / "Replay.lean"})
    with ThreadPoolExecutor(args.jobs) as pool:
        audited_files = list(pool.map(audited, files))
    rows = [r for block, _ in audited_files for r in block]
    printed = {n: f for _, types in audited_files for n, f in types.items()}
    require(len({r[1] for r in rows}) == len(rows), "Duplicate theorem name")
    data = table(("file", "theorem", "standard_axioms"), rows)
    target = DIR / "axioms.csv"
    if args.write:
        target.write_bytes(data)
    require(target.read_bytes() == data, "Read the changes and run check_notes.py --write")
    verify_types(printed, args.write)
    check_sheets(args.write)
    print(len(files), "modules,", len(rows), "proofs,", sum(not a for _, _, a in rows),
          "without reported axioms")


if __name__ == "__main__":
    main()
