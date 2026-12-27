"""Recompute the five rows of the verification table from the audited declarations."""
import argparse
import csv
from pathlib import Path
import re

from check_corpus import ROOT, require


def checked_table(markdown):
    for anchor, source in (
        ("Base corpus,", "proofs.csv"),
        ("Article module,", "research.csv"),
        ("[Chapters]", "chapters/axioms.csv"),
        ("[Companion proofs and readings]", "notes/axioms.csv"),
        ("[Essay proofs]", "systems/axioms.csv"),
    ):
        with (ROOT / source).open(encoding="utf8", newline="") as handle:
            records = list(csv.DictReader(handle))
        names = {r["theorem"] for r in records}
        require(names and len(names) == len(records) and "" not in names, source)
        free = sum(not r["standard_axioms"].strip() for r in records)
        total = len(records)
        start = r"^(\| " + re.escape(anchor) + r"[^|\n]*\| )"
        pattern = start + r"[\d,]+ \| [\d,]+ \| [\d,]+ \|$"
        text = f"{total:,} | {free:,} | {total - free:,} |"
        markdown, found = re.subn(pattern, lambda m: m[1] + text, markdown, flags=re.M)
        require(found == 1, source + " needs a single audit row")
        print(source, text)
    return markdown


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    path = ROOT / "README.md"
    expected = checked_table(path.read_text(encoding="utf8"))
    if cli.parse_args().write:
        path.write_text(expected, encoding="utf8")
    require(expected == path.read_text(encoding="utf8"), "Recompute the table with tools/audit_counts.py --write")
