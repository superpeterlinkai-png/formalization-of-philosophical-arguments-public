"""Elaborate the printed formulae independently of the archived type strings.

Read the printed quantifiers, applications, connectives and binders as a
small notation for Lean. Only namespace resolution uses the inventory of
project constants. No proof search, rewriting or signature substitution.
"""
import csv
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOK = re.compile(r"""∧ᵦ|∨ᵦ|:=|\+\+|𝒰\[[a-z_0-9]+\]|π[₁₂]|notᵦ|[^\W\d][\w′']*(?:\.[\w′']+)*|[0-9]+|"Gold"|\S""")
SYMBOLS = {"∧ᵦ":"&&","∨ᵦ":"||","∸":"-","−":"-","·":"*","𝒰":"Type","𝔹":"Bool","ℕ":"Nat","ℤ":"Int",
           "𝟙":"Unit","⋆":"()","π₁":"Prod.fst","π₂":"Prod.snd","⊤":"True","⊥":"False",
           "⟶":"→","∷":"::","∅":"Empty","⊎":"⊕","notᵦ":"Bool.not","⊻":"⊻","Σ":"Sigma","mod":"%", "val":"Subtype.val","len":"List.length",
           "inl":"Sum.inl","inr":"Sum.inr","getD":"Option.getD","bit":"Nat.testBit",
           "Prf":"","cast":"Int.ofNat","Signed.S":"PhilosophyLean.Frege.Book.Signed.S"}
PAIRS = {"(":")", "[":"]", "⟨":"⟩", "{":"}"}

def group(tokens, start):
    stack=[PAIRS[tokens[start]]]
    for k in range(start+1,len(tokens)):
        t=tokens[k]
        if t in PAIRS:
            stack.append(PAIRS[t])
        elif t in PAIRS.values():
            if not stack or stack.pop()!=t:
                raise ValueError("Mismatched delimiters")
            if not stack:
                return tokens[start+1:k],k+1
    raise ValueError("Unclosed delimiter")

def split(tokens):
    parts, pos, start = [], 0, 0
    while pos < len(tokens):
        if tokens[pos] in PAIRS:
            _, pos = group(tokens,pos)
        else:
            if tokens[pos]==",":
                parts.append(tokens[start:pos])
                start=pos+1
            pos+=1
    return parts+[tokens[start:]]

def encode(ts):
    i, out = 0,[]
    while i<len(ts):
        t=ts[i]
        if t in ("∀","∃","λ","Π"):
            i+=1
            groups=[]
            while i<len(ts) and ts[i]=="(":
                args,i=group(ts,i)
                colon=args.index(":")
                ids=" ".join(k.replace("′",chr(39)) for k in args[:colon] if k!=",")
                groups.append("("+ids+" : "+encode(args[colon+1:])+")")
            if not groups or i>=len(ts) or ts[i]!=".":
                raise ValueError("Expected a typed binder")
            op={"λ":"fun","Π":"∀"}.get(t,t)
            out.append(op+" "+" ".join(groups)+(" =>" if t=="λ" else ","))
            i+=1
        elif t in PAIRS:
            body,i=group(ts,i)
            if t=="⟨":
                out.append("("+encode(body)+")")
            elif t=="{" and "|" in body:
                j=body.index("|")
                out.append("{"+encode(body[:j])+" // "+encode(body[j+1:])+"}")
            elif t=="[" and "≔" in body:
                k=body.index("≔")
                out.append("let "+encode(body[:k])+" := "+encode(body[k+1:])+";")
            else:
                token=t+encode(body)+PAIRS[t]
                if t=="(" and body and body[0]=="λ" and i<len(ts) and ts[i]=="(":
                    args,i=group(ts,i)
                    token="("+token+" "+" ".join("("+encode(p)+")" for p in split(args))+")"
                out.append(token)
        else:
            token=SYMBOLS.get(t,t).replace("′","'")
            if t.startswith("𝒰["):
                token="Type "+t[2:-1]
            if i+1<len(ts) and ts[i+1]=="[" and i+3<len(ts) and ts[i+3]==":=":
                args,i=group(ts,i+1)
                if not all(len(a)==3 and a[1]==":=" for a in split(args)):
                    raise ValueError("Unexpected named arguments")
                extra=" ".join("("+a[0]+" := "+encode(a[2:])+")" for a in split(args)  )
                token="("+token+" "+extra+")"
                i-=1
            if i+1<len(ts) and ts[i+1]=="(" and (t[0].isalpha() or t[0]=="_") and t not in ("else","then","if","mod"):
                args,i=group(ts,i+1)
                out.append("("+token+" "+" ".join("("+encode(p)+")" for p in split(args))+")")
            else:
                out.append(token)
                i+=1
    return " ".join(out)

def lower(src):
    if any(k in src for k in ("--","/-",";","#",chr(96),"\\","\n")) or re.search(r"\b(sorry|admit|sorryAx|unsafe|axiom|by)\b",src):
        raise ValueError("Unsupported formula")
    # In this notation, val is the finite index in Fin contexts. All
    # other uses denote the projection from a subtype.
    expr=encode(TOK.findall(src))
    if "Fin(" in src:
        expr=expr.replace("Subtype.val", "Fin.val")
    return expr

def cases():
    edits = json.loads((ROOT.parent/"catalog/annotations.json").read_text(encoding="utf8"))
    with (ROOT/"proofs.csv").open(encoding="utf-8-sig",newline="") as f:
        inventory={r["theorem"]:r["type_constants"] for r in csv.DictReader(f)}
    with (ROOT/"data/theorems.jsonl").open(encoding="utf8") as f:
        for r in map(json.loads,f):
            name=r["name"]
            change=edits.get(name)
            if change:
                if change["original"]!=r["formula"]:raise ValueError(name)
                r["formula"]=change["formula"]
            yield r,inventory[name]

def command(row,constants):
    spaces=sorted({x.rsplit(".",1)[0] for x in constants.split(" | ") if x})
    if any(not re.fullmatch(r"PhilosophyLean\.[\w'.]+",x) for x in spaces+[row["name"]]):
        raise ValueError(row["name"])
    expr=lower(row["formula"])
    for short, full in [("map","List.map"),("succ","Nat.succ")]:
        if not any(x.endswith("."+short) for x in constants.split(" | ")):
            expr=re.sub(r"(?<![.\w])"+short+r"\b",full,expr)
    for const in constants.split(" | "):
        if const.endswith(".Stream"):
            expr=re.sub(r"\bStream\b",const,expr)
    prefix="open "+" ".join(spaces)+" in " if spaces else ""
    return prefix+"example : "+expr+" := @"+row["name"]

HEADER="""import Lean
import PhilosophyLean
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
universe u v w
infixl:60 " ⊻ " => Bool.xor
"""

# Each edit should yield a well-typed proposition. The original theorem
# must no longer have the resulting type. Failure to parse is not a rejection.
CONTROLS = {
    1: ("∃(s : S) . ∀(r : R) . canOwn(s, r)", "∀(r : R) . ∃(s : S) . canOwn(s, r)"),
    5: ("¬(D ∧ P) ∧ ¬(D ∧ ¬P)", "¬(D ∧ P) ∨ ¬(D ∧ ¬P)"),
    13: ("acts(a, d) ⟶ sees(a, b, d)", "acts(a, d) ⟶ sees(b, a, d)"),
    19: ("absorbed < extra", "absorbed ≤ extra"),
    35: ("e(s) = e(t) ⟶ m(s) = m(t)", "m(s) = m(t) ⟶ e(s) = e(t)"),
    38: ("ContentPart(p, q)", "ContentPart(q, p)"),
    51: ("withAvatar(a) ⟶ bodilyAgency(a)", "bodilyAgency(a) ⟶ withAvatar(a)"),
    55: ("m = 0", "m = 1")
}

def negative_control(row, constants):
    old, new = CONTROLS[row["case"]]
    if row["formula"].count(old)!=1:
        raise ValueError("Stale control for "+row["name"])
    tag="testAltered"+str(row["case"])
    changed=dict(row,formula=row["formula"].replace(old,new))
    spec=command(changed, constants).rsplit(" := @",1)[0].replace("example :","def "+tag+" : Prop :=")
    return "\n".join([
        spec,
        "run_meta do",
        "  let actual := (← Lean.getConstInfo "+chr(96)*2+row['name']+").type",
        "  let altered := Lean.mkConst "+chr(96)*2+tag,
        "  unless !(← Lean.Meta.withTransparency .all (Lean.Meta.isDefEq actual altered)) do",
        '    throwError "Missed alteration of '+tag+'"'])

def check():
    items=list(cases())
    if len(items)!=4391 or len({r["name"] for r,_ in items})!=4391:
        raise ValueError("Base inventory changed")
    controls=[negative_control(r,c) for r,c in items if r.get("case") in CONTROLS]
    if len(controls)!=len(CONTROLS):
        raise ValueError("Incomplete control inventory")
    body=[command(r,c) for r,c in items]
    with tempfile.TemporaryDirectory() as tmp:
        filename=Path(tmp)/"Logic.lean"
        filename.write_text(HEADER+"\n".join(body+controls)+"\n",encoding="utf8")
        run=subprocess.run(["lake","env","lean","-DwarningAsError=true",str(filename)],
                           cwd=ROOT,text=True,capture_output=True,encoding="utf8")
    if run.returncode:
        for i in sorted({int(n) for n in re.findall(r"Logic.lean:(\d+):",run.stdout)}):
            j=i-HEADER.count("\n")-1
            if 0<=j<len(items):
                print(items[j][0]["name"],file=sys.stderr)
        raise SystemExit(run.stdout+run.stderr)
    print(f"{len(body):,} printed formulae checked against Lean. "
          f"{len(controls)} changes of scope, direction or condition detected.")

if __name__=="__main__":
    check()
