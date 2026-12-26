"""Check the Lean modules and the article in a fresh temporary directory.
Python >=3.9. No third-party packages or downloads. The optional --write-audit writes lean/audit.txt.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from zipfile import ZipFile
import runpy
from itertools import product, combinations_with_replacement
import os, re, shutil, csv, subprocess, sys

study = Path(__file__).resolve().parent
root = study / "lean"
guide = study / "correspondence"
modules = "KantActivity KantTree Cuts Alternatives Origin Critiques Article Legislation Reduct Bridge Parity".split()
def require(test, msg):
    if not test:
        raise SystemExit(msg)

def read(name):
    return (root / name).read_text(encoding="utf-8-sig")

def rows(name):
    with (root / name).open(encoding="utf-8-sig", newline="") as fp:
        return list(csv.reader(fp))[1:]

src = (study / "paper/en/main.tex").read_text(encoding="utf-8")
labels = re.findall(r"\\label\{([^}]+)\}", src)
require(len(set(labels)) == len(labels), "Duplicate LaTeX label")
require(set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", src)) <= set(labels), "Dangling reference")
ids = {"Q%02d" % i for i in range(1, 22)}
formulas = rows("Formulas.csv")
proofs = rows("ProofIndex.csv")
registered = re.findall(r"^#print axioms (\S+)",read("Audit.lean"),re.M)
require(len(registered) == len(set(registered)) == 261, "Audit coverage changed")
declared = []
for mod in modules:
    body = read(mod + ".lean")
    declared += re.findall(r"^theorem\s+(\S+)",body,re.M)
    require(not re.search(r"(?m)^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit)\b",body),mod)
require(Counter(declared) == Counter(x.split(".")[-1] for x in registered), "Bad declaration list")
require(len(formulas)==21 and {x[0] for x in formulas}==ids, "Formula IDs")
require(len(proofs)==23 and {x[2] for x in proofs}==ids|{"III. Analogie"}, "Proof index")
require(all(x[3] in registered for x in proofs), "Unknown proof")
sections = src.split(r"\section{")
typed = ["import Bridge","import Parity","open KantActivity KantActivity.Rebuild",
         "variable {D : Sorts} (m : Model D) (s : D.Subject)"]
for ident, section, zh, en, de, symbolic, theorem, tp, deps in formulas:
    require(theorem in registered and any(p[2]==ident and p[3]==theorem for p in proofs),ident)
    require(r"\qid{"+ident[1:]+"}" in sections[int(section)], ident+" section")
    require(src.count(r"\hypertarget{q"+ident[1:]+"}{"+ident+"}")==1, ident+" appendix")
    require(("def "+ident+" : Prop := "+tp) in read("KantActivity.lean").splitlines(),ident+" type")
    typed.append("example : "+ident+" m s = ("+tp+") := rfl")
cuts=rows("Cuts.csv")
require(len(cuts)==8 and {tuple(map(int,x[:3])) for x in cuts}==set(product(range(2),repeat=3)), "Cuts")
for t,p,r,n,yes,no in cuts:
    lost=set()
    if t=="0": lost.update("Q03 Q04 Q19".split())
    if p=="0": lost.update("Q07 Q08 Q11 Q12 Q16 Q21".split())
    if r=="0": lost.update("Q13 Q16".split())
    require(set(yes.split())==ids-lost and int(n)==len(ids-lost) and
            set(re.findall(r"Q\d\d",no))==lost, "Bad finite row")
print("All 21 typed targets, 23 proof entries and eight finite cases aligned.")

# Independent finite enumeration for the sharp lower bound in Proposition 10.
def pair_counts(xs):
    return tuple(tuple(sorted(x[:i]+x[i+1:] for x in xs)) for i in range(3))
states=list(product((0,1),repeat=3))
for n in range(1,5):
    seen={}
    for xs in combinations_with_replacement(states,n):
        seen.setdefault(pair_counts(xs),set()).add((1,1,1) in xs)
    conflicts=sum(len(s)>1 for s in seen.values())
    require(conflicts==int(n==4), "Unexpected pair-count signature")
    print(n,"states:", conflicts,"ambiguous pair-count signatures")

def run(args,cwd,env):
    p=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     encoding="utf-8",errors="replace")
    if p.returncode:
        sys.exit(p.stdout)
    return p.stdout

symbolic_examples = runpy.run_path(str(guide/"check_formulas.py"))["render"]()
runpy.run_path(str(guide/"build.py"))["check"]()
# The canonical zip remains a standalone distribution of the English edition.
with ZipFile(study / "preprints/kant-unity-en-source.zip") as z:
    names = ["main.tex"] + ["anc/" + name for name in
        [m+".lean" for m in modules + ["Audit"]] +
        ["Formulas.csv","ProofIndex.csv","Cuts.csv","lean-toolchain"]]
    require(sorted(z.namelist()) == sorted(names+["anc/check.py","anc/README.txt"]),
            "Archive contents changed")
    require(z.testzip() is None, "Archive CRC")
    for name in names:
        text = src if name == "main.tex" else read(Path(name).name)
        require(z.read(name).decode("utf-8-sig").replace("\r\n","\n") == text, name+" differs in archive")
for lang in ("en","de","zh"):
    paper = (study/"paper"/lang/"main.tex").read_text(encoding="utf-8")
    require((study/"preprints"/("kant-unity-"+lang+".pdf")).is_file(), lang+" PDF")
    require(sorted(re.findall(r"\\hypertarget\{q\d\d\}\{(Q\d\d)\}",paper)) == sorted(ids),
            lang+" appendix mismatch")
    sections = paper.split(r"\section{")
    for q,sec,*_ in formulas:
        require(r"\qid{"+q[1:]+"}" in sections[int(sec)],lang+" "+q)
    for tag in ("prop:repr","prop:loc","prop:bare","prop:sep","prop:exp","eq:positive"):
        require(paper.count(r"\label{"+tag+"}") == 1,lang+" "+tag)
print("The three editions share the target identifiers. English source matches its archive.")
extra = (guide/"TextTests.lean").read_text(encoding="utf8")
expected = re.findall(r"^#print axioms (\S+)", (guide/"TextAudit.lean").read_text(encoding="utf8"),re.M)
require(expected == ["TextTests."+n for n in re.findall(r"^theorem (\w+)",extra,re.M)]
        and len(expected) == 13, "Reading tests")
scope = (guide/"Scope.lean").read_text(encoding="utf8")
scope_names = re.findall(r"^#print axioms (\S+)", (guide/"ScopeAudit.lean").read_text(encoding="utf8"),re.M)
require(scope_names == ["KantScope."+n for n in re.findall(r"^theorem (\w+)",scope,re.M)]
        and len(scope_names) == 13, "Scope tests")
for file in ("TextTests.lean","Routes.lean","TextAudit.lean","Scope.lean","ScopeAudit.lean"):
    require(not re.search(r"(?m)^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit)\b",
            (guide/file).read_text(encoding="utf-8")),file)

def audit_entries(report):
    items = []
    for entry in re.split(r"\n(?=')",report.strip()):
        m=re.fullmatch(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])",entry.strip())
        require(m is not None,entry)
        name,raw=m.groups()
        axioms={x.strip() for x in raw.split(",")} if raw is not None else set()
        require(axioms <= {"Classical.choice","propext","Quot.sound"},entry)
        items.append((name,axioms))
    return items

def audit(module,reference,names):
    report=run(["lean","-DwarningAsError=true",module+".lean"],work,env)
    actual=audit_entries(report)
    require([n for n,_ in actual]==names,"Invalid axiom report")
    ref=(study/"verification"/reference).read_text(encoding="utf-8-sig")
    require(actual==audit_entries(ref),module+" differs from reference")
    if "--audit" in sys.argv:
        print(report)
    print(len(actual),module+" results checked.",sum(not a for n,a in actual),"without axiom dependencies.")
    return report

with TemporaryDirectory(prefix="kant-check-") as tmp:
    work=Path(tmp)
    for f in list(root.glob("*.lean"))+[root/"lean-toolchain"]:
        shutil.copyfile(f,work/f.name)
    env=dict(os.environ,LEAN_PATH=str(work))
    v=run(["lean","--version"],work,env)
    require("version 4.8.0," in v,"Lean 4.8.0 required. Got "+v)
    print(v.strip())
    for mod in modules:
        run(["lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean"],work,env)
    (work/"TargetCheck.lean").write_text("\n".join(typed)+"\n",encoding="utf-8")
    run(["lean","-DwarningAsError=true","TargetCheck.lean"],work,env)
    (work/"FormulaCheck.lean").write_text(symbolic_examples, encoding="utf-8")
    run(["lean","-DwarningAsError=true","FormulaCheck.lean"],work,env)
    print("Lean checked 21 symbolic formulas from column 6 against Q01–Q21.")
    article_report = audit("Audit","lean-4.8.0.txt",registered)
    for name in ("Routes","TextTests","TextAudit","Scope","ScopeAudit"):
        shutil.copyfile(guide/(name+".lean"),work/(name+".lean"))
    run(["lean","-DwarningAsError=true","Routes.lean"],work,env)
    print("All 23 argument rows checked as Lean derivations.")
    run(["lean","-DwarningAsError=true","-o","TextTests.olean","TextTests.lean"],work,env)
    audit("TextAudit","reading-tests.txt",expected)
    run(["lean","-DwarningAsError=true","-o","Scope.olean","Scope.lean"],work,env)
    audit("ScopeAudit","scope-tests.txt",scope_names)
    if "--write-audit" in sys.argv:
        (root/"audit.txt").write_bytes(article_report.encode("utf-8"))
