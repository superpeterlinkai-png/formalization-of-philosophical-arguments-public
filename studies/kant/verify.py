"""Check a fresh Lean axiom audit and cross-references, with the Python standard library."""
from pathlib import Path
import csv
import re
from itertools import product

root = Path(__file__).resolve().parent
ld = root / "lean"

def check(ok, message):
    if not ok:
        raise SystemExit(message)

def rows(name):
    with (ld / name).open(encoding="utf-8-sig", newline="") as src:
        return list(csv.reader(src))[1:]

auditfile = ld / "audit.txt"
check(auditfile.exists(), "Run sh lean/check.sh first")
report = auditfile.read_text(encoding="utf-8")
registered = re.findall(r"^#print axioms (\S+)", (ld / "Audit.lean").read_text(encoding="utf-8"), re.M)
audited = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", report, re.M)
check(len(registered) == len(set(registered)) == 217 and registered == audited, "Unexpected audit entries")
check(report.splitlines() == (root / "verification/lean-4.8.0.txt").read_text(encoding="utf-8").splitlines(),
      "Axiom report differs from the reference build")
check("sorryAx" not in report, "Incomplete proof")
names = []
for f in ld.glob("*.lean"):
    names.extend(re.findall(r"^theorem\s+(\S+)", f.read_text(encoding="utf-8"), re.M))
check(sorted(names) == sorted(n.split(".")[-1] for n in audited), "Declaration/audit mismatch")
print("Lean audit matches: 217 declarations,", report.count("does not depend on any axioms"), "without axiom dependencies.")

targets = {"Q%02d" % i for i in range(1, 22)}
formulas = rows("Formulas.csv")
check(len(formulas) == len(targets) and {r[0] for r in formulas} == targets, "Formula identifiers")
check(all(r[6] in audited for r in formulas), "Unverified target")
proofs = rows("ProofIndex.csv")
check(len(proofs) == 23 and all(r[3] in audited for r in proofs), "Proof index mismatch")
check({r[2] for r in proofs} == targets | {"III. Analogie"}, "Proof identifiers")
for lang in ("en", "zh", "de"):
    source = (root / "paper" / lang / "main.tex").read_text(encoding="utf-8")
    table = re.findall(r"\\hypertarget\{q\d\d\}\{(Q\d\d)\}", source)
    check(len(table) == 21 and set(table) == targets, lang + " appendix mismatch")
    sections = source.split(r"\section{")
    for q, sec, *_ in formulas:
        check(r"\qid{" + q[1:] + "}" in sections[int(sec)], lang + " missing " + q)
    for path in ("prop:repr", "prop:loc", "prop:bare", "prop:sep", "prop:exp", "eq:positive"):
        check(source.count(r"\label{" + path + "}") == 1, lang + " " + path)
    check((root / "preprints" / ("kant-unity-" + lang + ".pdf")).is_file(), lang + " PDF unavailable")
print("All 21 targets are aligned across the three articles.")

cuts = rows("Cuts.csv")
check(len(cuts) == 8 and {tuple(map(int, r[:3])) for r in cuts} == set(product([0, 1], repeat=3)),
      "Cases not exhaustive")
for t, p, r, count, holds, fails in cuts:
    lost = set()
    if t == "0":
        lost.update({"Q03", "Q04", "Q19"})
    if p == "0":
        lost.update({"Q07", "Q08", "Q11", "Q12", "Q16", "Q21"})
    if r == "0":
        lost.update({"Q13", "Q16"})
    check(set(holds.split()) == targets - lost and int(count) == len(targets - lost), "Wrong positives")
    check(set(re.findall(r"Q\d\d", fails)) == lost, "Wrong negatives")
print("Eight cases match the pattern in KantTree.Cuts.exactPattern.")
