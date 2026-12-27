#!/usr/bin/env python3
"""Check the release corpus against Lean 4.8.0. Requires Python 3.9+ and Lake.

The default build uses a new temporary directory. Neither mode regenerates
the checked-in theorem inventory. The separate Recoverability.lean paper
module is deliberately outside the 17-module release inventory.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASE = ("lean-toolchain", "lakefile.lean", "lake-manifest.json", "PhilosophyLean.lean",
        "Audit.lean", "Dependencies.lean", "proofs.csv")
EXPECTED = {
    "modules": 17,
    "theorems": 4391,
    "no_axioms": 2645,
    "with_axioms": 1746,
    "edges": 5376,
    "axiom_occurrences": {
        "Classical.choice": 1185,
        "Quot.sound": 1380,
        "propext": 1712
    }
}
NAME = r"PhilosophyLean\.[\w'.]+"
REPORT = re.compile(
    rf"'({NAME})' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)


def require(test, message):
    if not test:
        raise ValueError(message)


def source_lines(path):
    """Remove nested comments and strings in this corpus, preserving line numbers."""
    depth = 0
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        parts = []
        i = 0
        while i < len(line):
            if depth:
                m = re.search(r"/-|-/", line[i:])
                if m is None:
                    break
                depth += 1 if m.group() == "/-" else -1
                i += m.end()
            elif line.startswith("--", i):
                break
            elif line.startswith("/-", i):
                depth = 1
                parts.append(" ")
                i += 2
            elif line[i] == '"':
                i += 1
                while i < len(line) and line[i] != '"':
                    i += 2 if line[i] == "\\" else 1
                i += 1
                parts.append(" ")
            else:
                parts.append(line[i])
                i += 1
        yield "".join(parts).strip()
    require(depth == 0, f"Unclosed block comment in {path.name}")


def declarations(path):
    """Read the explicit theorem declarations in the release's source layout.

    This inventory check uses the project's conventions for namespaces and
    sections. Lean itself elaborates the files and reports proof dependencies.
    """
    scope = []
    for number, line in enumerate(source_lines(path), 1):
        pos = f"{path.name}:{number}"
        if re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe)\b", line) or re.match(
            r"^(opaque|constant|extern)\s", line
        ):
            raise ValueError(f"{pos} contains an unsupported declaration or proof placeholder")
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif re.match(r"(?:noncomputable )?section\b", line):
            scope.append("")
        elif re.match(r"end(\s|$)", line):
            require(bool(scope), f"{pos} unmatched end")
            scope.pop()
        elif match := re.match(
            r"(?:@\[[^]]+\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s+([\w'.]+)", line
        ):
            yield ".".join(s for s in scope + [match[1]] if s)
        elif re.search(r"\b(theorem|lemma)\s", line):
            raise ValueError(f"{pos} unrecognized theorem declaration")
    require(not scope, f"Unclosed scopes in {path.name}: {scope}")


def run(root, *args):
    command = ["lake", *args]
    result = subprocess.run(command, cwd=root, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if result.returncode or re.search(r"\bsorryAx\b|declaration uses 'sorry'", result.stdout):
        raise ValueError(f"{' '.join(command)} failed\n{result.stdout[-4000:]}")
    return result.stdout


def audit(root):
    files = sorted((root / "PhilosophyLean").glob("*.lean"))
    imports = {f"import PhilosophyLean.{f.stem}" for f in files}
    require(set(filter(None, source_lines(root / "PhilosophyLean.lean"))) == imports,
            "Umbrella imports do not match the module list")
    pairs = [(n, p.stem) for p in files for n in declarations(p)]
    modules = dict(pairs)
    require(len(modules) == len(pairs) == EXPECTED["theorems"],
            "Unexpected theorem count or duplicate source declarations")
    names = set(modules)
    commands = ["import PhilosophyLean"] + [f"#print axioms {n}" for n, _ in pairs]
    require(list(filter(None, source_lines(root / "Audit.lean"))) == commands,
            "Audit.lean and the named source declarations disagree")
    version = run(root, "env", "lean", "--version").strip()
    require("version 4.8.0," in version, f"Expected Lean 4.8.0 but received {version}")
    print("Building the release modules and checking proof dependencies...", file=sys.stderr)
    run(root, "build", "PhilosophyLean")
    reports = REPORT.findall(run(root, "env", "lean", "Audit.lean"))
    axioms = {name: sorted(a.strip() for a in deps.split(",") if a.strip())
              for name, deps in reports}
    require(len(reports) == len(names) and set(axioms) == names,
            "Lean did not report each release theorem exactly once")
    counts = Counter(a for deps in axioms.values() for a in deps)
    require(not set(counts).difference(EXPECTED["axiom_occurrences"]),
            f"Unexpected axioms in the release corpus: {counts}")

    graph = defaultdict(lambda: {"type": set(), "value": set()})
    for line in run(root, "env", "lean", "Dependencies.lean").splitlines():
        if line.startswith("PhilosophyLean."):
            name, layer, items = line.split("\t")
            require(layer in ("type", "value"), f"Unknown dependency layer {layer}")
            graph[name][layer].update(items.split("|"))

    def dependencies(name):
        # Follow both the type and proof term through project helpers. On
        # each branch, stop at the first other named release theorem.
        stack = list(graph[name]["type"] | graph[name]["value"])
        visited = {name}
        found = set()
        while stack:
            item = stack.pop()
            if item in visited:
                continue
            visited.add(item)
            if item in names:
                found.add(item)
            elif item in graph:
                stack.extend(graph[item]["type"] | graph[item]["value"])
        return found

    outgoing = {name: dependencies(name) for name in names}
    incoming = defaultdict(set)
    for caller, callees in outgoing.items():
        for callee in callees:
            incoming[callee].add(caller)

    def join(values):
        return " | ".join(sorted(values))

    with (root / "proofs.csv").open(encoding="utf-8-sig", newline="") as file:
        rows = list(csv.reader(file))[1:]
    require(len(rows) == len(names), "Unexpected number of proofs.csv records")
    for number, ((name, module), row) in enumerate(zip(pairs, rows), 2):
        expected = [module, name, ", ".join(axioms[name]), join(outgoing[name]),
                    join(incoming[name]), join(graph[name]["type"]), join(graph[name]["value"])]
        require(len(row) == len(expected), f"Malformed proofs.csv line {number}")
        for column, (stored, actual) in enumerate(zip(row, expected), 1):
            require(stored == actual,
                    f"Mismatch in proofs.csv line {number}, column {column}, theorem {name}\n"
                    f"recorded: {stored[:300]}\ncomputed: {actual[:300]}")
    free = sum(not a for a in axioms.values())
    result = dict(modules=len(files), theorems=len(names), no_axioms=free,
                  with_axioms=len(names) - free, edges=sum(map(len, outgoing.values())),
                  axiom_occurrences=dict(counts))
    require(result == EXPECTED, f"Release totals changed: {result}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--in-place", action="store_true",
                        help="build in this repository, allowing Lake to reuse its local cache")
    parser.add_argument("--json", action="store_true", help="emit machine-readable counts on stdout")
    args = parser.parse_args()
    if args.in_place:
        result = audit(ROOT)
    else:
        with tempfile.TemporaryDirectory(prefix="philosophy-lean-") as tmp:
            root = Path(tmp)
            for name in BASE:
                shutil.copyfile(ROOT / name, root / name)
            shutil.copytree(ROOT / "PhilosophyLean", root / "PhilosophyLean")
            result = audit(root)
    if args.json:
        print(json.dumps(result, sort_keys=True))
    else:
        print("PASS. Lean 4.8.0 and proofs.csv agree on every release theorem.")
        print("{modules} source modules, {theorems:,} named theorems, {edges:,} directed edges."
              .format(**result))
        print("{no_axioms:,} with no reported axioms, {with_axioms:,} with standard axioms."
              .format(**result))
        print("Overlapping counts  " + "    ".join(
            f"{a} {n:,}" for a, n in sorted(result["axiom_occurrences"].items())))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error) as exc:
        raise SystemExit(f"Corpus audit failed. {exc}") from None
