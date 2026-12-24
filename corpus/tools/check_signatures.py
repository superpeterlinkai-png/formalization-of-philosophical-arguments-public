"""Compare all archived Lean signatures to elaborated types, modulo whitespace.

Lean's printer can omit inferred binder types. Reading the constants directly
preserves this display convention without parsing pretty-printed text as Lean.
"""
import json, re, tempfile
from pathlib import Path
from check_corpus import ROOT, require, run

PRELUDE = """import Lean
import PhilosophyLean
open Lean Meta Elab Command
def reportSig (n : Name) : MetaM Unit := do
  let ci ← getConstInfo n
  let fmt ← ppExpr ci.type
  IO.println ("@@" ++ n.toString ++ " : " ++ fmt.pretty)
"""

def main():
    with (ROOT/"data/theorems.jsonl").open(encoding="utf8") as f:
        expected = {r["name"]: r["lean_signature"] for r in map(json.loads, f)}
    require(len(expected) == 4391, "Missing or duplicate names")
    names = list(expected)
    code = [PRELUDE]
    for i in range(0,len(names),50):
        chunk = names[i:i+50]
        require(all(re.fullmatch(r"PhilosophyLean\.[\w.']+", n) for n in chunk), "Unexpected name")
        code.append("run_cmd liftTermElabM do\n  for n in [" + ", ".join("`"+n for n in chunk) + "] do reportSig n")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"Types.lean"
        path.write_text("\n".join(code)+"\n",encoding="utf8")
        data = run(ROOT,"env","lean","-DwarningAsError=true",str(path))
    displayed = dict(re.findall(r"^@@(PhilosophyLean\.[\w.']+) : (.*?)(?=^@@|\Z)", data,re.M|re.S))
    require(displayed.keys()==expected.keys(),"Unexpected signature inventory")
    for name, sig in expected.items():
        require(sig.split()==displayed[name].split(),"Signature drift at "+name)
    print(f"All {len(names):,} displayed signatures match Lean's elaborated declarations.")

if __name__ == "__main__":
    main()
