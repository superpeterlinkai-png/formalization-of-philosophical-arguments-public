"""Definition links for the reader. Follow Lean's compiled terms at declaration boundaries.

The lookup deliberately stops at a named theorem. A source adjacent to a proof,
a shared subject or the same original passage does not create a proof edge.
"""
import argparse
import csv
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
from pathlib import Path
import re
import tempfile

from check_corpus import ROOT, declarations, require, run, source_lines


INVENTORY = ROOT / "data" / "terms.jsonl"
DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected|partial)\s+)*"
                  r"(abbrev|def|inductive|structure|class|theorem|lemma)\s+([\w.']+)")
PROOFS = {"theorem", "lemma"}


def files():
    more = [ROOT / "systems", ROOT / "systems/arguments", ROOT / "chapters",
            ROOT / "notes", ROOT / "notes/checks"]
    return sorted(p for folder in more for p in folder.glob("*.lean") if p.name != "Replay.lean")


def inventory(paths):
    out = {}
    for path in paths:
        stack = []
        names = []
        for i, line in enumerate(source_lines(path), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif re.match(r"(?:noncomputable )?section\b", line):
                stack.append("")
            elif re.match(r"end(\s|$)", line):
                stack.pop()
            elif m := DECL.match(line):
                name = ".".join(x for x in [*stack, m[2]] if x)
                require(name not in out, "Duplicate declaration " + name)
                out[name] = {"name": name, "kind": m[1], "path": path.relative_to(ROOT).as_posix(), "line": i}
                if m[1] in PROOFS:
                    names.append(name)
        require(names == list(declarations(path)), "Unmatched proof in " + str(path))
    return out


def compile_module(p):
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / p.name
        code = "import Lean\n" + p.read_text(encoding="utf8") + "\n"
        code += (ROOT / "tools/Terms.lean").read_text(encoding="utf8")
        copy.write_text(code, encoding="utf8")
        return run(ROOT, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(copy))


def collect(sources):
    graph = defaultdict(dict)
    for log in sources:
        for line in log.splitlines():
            if not line.startswith(("AUDIT\t", "PhilosophyLean.")):
                continue
            name, layer, used = line.removeprefix("AUDIT\t").split("\t")
            require(layer in ("type", "value") and layer not in graph[name], name + " " + layer)
            graph[name][layer] = set(used.split("|")) if used else set()
    return graph


def links(graph, index):
    proofs = {n for n, r in index.items() if r["kind"] in PROOFS}
    definitions = index.keys() - proofs

    @lru_cache(None)
    def head(n):
        # E.g. the fields and constructors of a structure link to its declaration.
        while n:
            if n in definitions:
                return n
            n = n.rpartition(".")[0]
        return ""

    def deps(n):
        return graph.get(n, {}).get("type", set()) | graph.get(n, {}).get("value", set())

    def nearest(items, omit, symbols):
        stack = list(items)
        seen = {omit}
        answer = set()
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            if x in proofs:
                if not symbols:
                    answer.add(x)
            elif symbols and (d := head(x)):
                if d != omit:
                    answer.add(d)
            else:
                stack.extend(deps(x))
        return sorted(answer)

    with (ROOT / "proofs.csv").open(encoding="utf-8-sig") as f:
        base = {r["theorem"]: sorted(filter(None, r["calls"].split(" | "))) for r in csv.DictReader(f)}
    for n, row in index.items():
        if n in proofs:
            if n not in base:
                require("type" in graph[n] and "value" in graph[n], "Not compiled " + n)
            row["terms"] = nearest(graph[n].get("type", ()), n, True)
            row["calls"] = nearest(deps(n), n, False)
            if n in base:
                require(row["calls"] == base[n], "Theorem edge mismatch " + n)
        else:
            row["terms"] = nearest(deps(n), n, True)
    require(len(base) == 4391 and base.keys() <= proofs, "Base edges")
    return index


def encode(records):
    return "".join(json.dumps(records[k], ensure_ascii=False, sort_keys=True) + "\n"
                   for k in sorted(records)).encode()


@lru_cache(None)
def records():
    return {r["name"]: r for r in map(json.loads, INVENTORY.read_text(encoding="utf8").splitlines())}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    paths = files()
    ix = inventory(sorted((ROOT / "PhilosophyLean").glob("*.lean")) + paths)
    base = run(ROOT, "env", "lean", "Dependencies.lean")
    with ThreadPoolExecutor(args.jobs) as pool:
        graph = collect([base, *pool.map(compile_module, paths)])
    rows = links(graph, ix)
    data = encode(rows)
    if args.write:
        INVENTORY.write_bytes(data)
    require(INVENTORY.read_bytes() == data, "Check the declaration graph against data/terms.jsonl")
    stats(rows)


def stats(rows):
    proofs = [r for r in rows.values() if r["kind"] in PROOFS]
    print(len(proofs), "proofs,", len(rows) - len(proofs), "definitions,",
          sum(bool(r["terms"]) for r in proofs), "statements with local definitions,",
          sum(len(r["calls"]) for r in proofs), "theorem references")


if __name__ == "__main__":
    main()


def connect(cards, snippet):
    """Link proofs by their file and declaration line, including additional proofs on one card."""
    ix = records()
    by_pos, refs = {}, {}
    for key, c in cards.items():
        for rec in (c, c.get("control"), *c.get("other", [])):
            if rec:
                by_pos[rec["path"], rec["line"]] = key, rec
    entries = {}
    for n, item in ix.items():
        path, line = item["path"], item["line"]
        if "calls" in item:
            refs[n] = by_pos[path, line]
        else:
            entries[n] = dict(terms=item["terms"], **snippet(ROOT / path, line))
    for n, item in ix.items():
        if n in entries:
            continue
        key, rec = refs[n]
        rec["terms"] = item["terms"]
        for term in rec["terms"]:
            entries[term].setdefault("statements", []).append([key, n])
        # The base and chapter inventories already link proofs in their own series.
        # Also record calls across different series and calls to additional lemmas.
        if not n.startswith(("PhilosophyLean.", "Roundtrip.")):
            for ref in item["calls"]:
                dest, _ = refs[ref]
                rec.setdefault("depends", []).append([dest, ref])
                cards[dest].setdefault("applied", []).append([key, n])
    require(len(refs) + len(entries) == len(ix), "Reader proof lookup")
    # Include definitions used by other local definitions, e.g. their auxiliary types.
    for name, rec in entries.items():
        for d in rec["terms"]:
            entries[d].setdefault("inDefs", []).append(name)
    return entries
