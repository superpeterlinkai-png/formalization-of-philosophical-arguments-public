#!/usr/bin/env python3
"""Check the 37 paper theorems in Recoverability.lean against research.csv.

Requires Python 3.9+ and Lean 4.8.0. Run 'lake build' first to compile the
imported release modules. The paper module is elaborated from source on
each invocation. The release inventory in proofs.csv is checked separately.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
from check_corpus import REPORT, ROOT, declarations, require, run

EXPECTED = {
    "theorems": 37, "no_axioms": 9, "with_axioms": 28,
    "axiom_occurrences": {"Classical.choice": 22, "Quot.sound": 27, "propext": 24},
}
HEADER = ["module", "theorem", "standard_axioms"]


def audit(root):
    source = root / "Recoverability.lean"
    names = list(declarations(source))
    require(len(names) == len(set(names)) == EXPECTED["theorems"],
            "Unexpected theorem count or duplicate paper theorem declarations")
    require(all(name.startswith("PhilosophyLean.Repair.") for name in names),
            "Unexpected paper namespace")
    require((root / ".lake/build/lib/PhilosophyLean.olean").is_file(),
            "Run 'lake build' in the repository before checking the paper module.")
    version = run(root, "env", "lean", "--version").strip()
    require("version 4.8.0," in version, f"Expected Lean 4.8.0 but received {version}")

    # Keep the module name and source lines intact. Appending the queries lets
    # Lean inspect the exact declarations it just checked without a cached olean.
    queries = "".join(f"#print axioms {name}\n" for name in names)
    with tempfile.TemporaryDirectory(prefix="recoverability-") as tmp:
        test = Path(tmp) / source.name
        test.write_text(source.read_text(encoding="utf-8") + "\n" + queries, encoding="utf-8")
        output = run(root, "env", "lean", "-DwarningAsError=true", str(test))
    reports = REPORT.findall(output)
    axioms = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
              for name, deps in reports}
    require(len(reports) == len(names) and set(axioms) == set(names),
            "Lean did not report each paper theorem exactly once")
    counts = Counter(a for deps in axioms.values() for a in deps)
    require(not set(counts).difference(EXPECTED["axiom_occurrences"]),
            f"Unexpected axioms in the paper module: {counts}")

    with (root / "research.csv").open(encoding="utf-8-sig", newline="") as file:
        rows = list(csv.reader(file))
    require(rows and rows[0] == HEADER, "Invalid research.csv header")
    require(len(rows) == len(names) + 1, "Unexpected number of research.csv records")
    for number, (name, row) in enumerate(zip(names, rows[1:]), 2):
        expected = [source.stem, name, ", ".join(axioms[name])]
        require(row == expected, f"Mismatch in research.csv line {number}\n"
                f"recorded: {row}\ncomputed: {expected}")
    free = sum(not deps for deps in axioms.values())
    result = dict(theorems=len(names), no_axioms=free, with_axioms=len(names) - free,
                  axiom_occurrences=dict(counts))
    require(result == EXPECTED, f"Paper totals changed: {result}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit machine-readable counts on stdout")
    args = parser.parse_args()
    result = audit(ROOT)
    if args.json:
        print(json.dumps(result, sort_keys=True))
    else:
        print("PASS. Lean 4.8.0 and research.csv agree on every paper theorem.")
        print("{theorems} named theorems, {no_axioms} with no reported axioms, "
              "{with_axioms} with standard axioms.".format(**result))
        print("Overlapping counts  " + "    ".join(
            f"{a} {n}" for a, n in sorted(result["axiom_occurrences"].items())))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error) as exc:
        raise SystemExit(f"Paper audit failed. {exc}") from None
