"""Compare printed formulae with elaborated Lean types and check their axiom lists."""
from pathlib import Path
import csv, json, re, subprocess, sys, tempfile
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SERIES = {"Leibniz":"LBN","Hume":"HUM","Husserl":"HUS",
          "Spinoza":"SPN","Descartes":"DSC","Marx":"MRX","Aristotle":"ARI"}
COUNTS = {"Leibniz":23, "Hume":23, "Husserl":23,
          "Spinoza":134, "Descartes":44, "Marx":49, "Aristotle":50}

SERIES.update({"Daodejing":"DDJ", "Analects":"LYU", "SongMing":"SMR"})
COUNTS.update({"Daodejing":101, "Analects":76, "SongMing":56})

def lean_expr(formula):
    """Decode this edition's typed notation. No proof search or rewriting."""
    src = formula.translate(str.maketrans({"𝒰":"Type","ℕ":"Nat","𝔹":"Bool","⟶":"→","λ":"fun","↦":"=>"}))
    # Function application uses f(x,y). Grouped argument lists are nested.
    # Preserve the commas in pairs and binders outside function applications.
    if '\n' in src or any(c in src for c in ('--','/-',';','#',chr(96),'"','\\','sorry','admit',':=')):
        raise ValueError('Unexpected input in formula')
    def lower(s):
        out, pos = [], 0
        for m in re.finditer(r"([A-Za-z][A-Za-z0-9_']*)\(",s):
            if m.start() < pos: continue
            out.append(s[pos:m.start()])
            start = m.end()
            depth = 0
            args = []
            for j in range(start,len(s)):
                c=s[j]
                if depth == 0 and c in ',)':
                    args.append(lower(s[start:j].strip()))
                    start = j+1
                    if c==')': break
                if c=='(': depth+=1
                if c==')': depth-=1
            else: raise ValueError('Missing parenthesis in '+s)
            out.append('('+m[1]+' '+ ' '.join('('+a+')' for a in args)+')')
            pos=j+1
        return ''.join(out)+s[pos:]
    return lower(src)

def run(cmd):
    result = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True,encoding='utf-8')
    if result.returncode or 'warning:' in result.stdout:
        raise SystemExit(result.stdout+result.stderr)
    return result.stdout

def verify(author,rows):
    code=(HERE/f"{author}.lean").read_text(encoding='utf8')
    ns=f"Roundtrip.{author}"
    names=re.findall(r"^theorem\s+(\w+)",code,re.M)
    if len(names)!=len(set(names)) or re.search(r'\b(sorry|admit|sorryAx|unsafe|axiom)\b',code):
        raise ValueError('Review declarations in '+author)
    run(['lean','-DwarningAsError=true',f'{author}.lean'])
    checks=['import Lean',code,'open '+ns, 'open Lean Meta']
    for row in rows:
        symbol=row['proofs'][0]['name']
        if symbol not in [ns+'.'+n for n in names]: raise ValueError(symbol)
        label=row['id'].replace('-','')
        expr=lean_expr(row['formula'])
        checks.extend([
            'def spec'+label+' : Prop := '+expr,
            'example : spec'+label+' := @'+symbol,
            'run_meta do',
            '  let actual := (← getConstInfo \x60\x60'+symbol+').type',
            '  let expected := mkConst \x60\x60spec'+label,
            '  unless ← withTransparency .all (isDefEq actual expected) do',
            '    throwError "Type mismatch in '+row['id']+'"'])
    # Read dependencies from elaborated proof terms, independent of the page links.
    index = {r["proofs"][0]["name"]:r["id"] for r in rows}
    for name in index:
        checks.extend(["run_cmd do", "  let decl ← getConstInfo "+chr(96)*2+name,
            '  let names := (decl.value?.getD decl.type).getUsedConstants.toList.map toString',
            '  IO.println ("DIRECT '+name+' " ++ String.intercalate " " names)'])
    checks.extend('#print axioms '+ns+'.'+name for name in names)
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)/'Check.lean'
        p.write_text('\n'.join(checks)+'\n',encoding='utf8')
        log=run(['lean','-DwarningAsError=true',str(p)])
    actual = {}
    for line in log.splitlines():
        if line.startswith("DIRECT "):
            _, name, *refs = line.split()
            actual[index[name]] = {index[x] for x in refs if x in index}
    for row in rows:
        if actual.get(row["id"]) != set(row.get("uses", [])):
            raise ValueError("Proof references changed for "+row["id"]+" "+str(actual.get(row["id"])))
    found=re.findall(r"'(Roundtrip\.[\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",log)
    if [x for x,_ in found] != [ns+'.'+n for n in names]: raise ValueError(log)
    axs=[]
    for name,raw in found:
        axioms=sorted(x.strip() for x in raw.split(',') if x.strip())
        if set(axioms)-{'propext','Classical.choice','Quot.sound'}: raise ValueError(raw)
        axs.append([name,', '.join(axioms)])
    print(f'{author}   {len(rows)} formulae matched   {len(names)} named theorems')
    return axs

def main():
    version=run(['lean','--version'])
    if 'version 4.8.0,' not in version:
        sys.exit("Use the toolchain pinned by corpus/lean-toolchain")
    output=[['theorem','standard_axioms']]
    for author,prefix in SERIES.items():
        source=ROOT/'catalog/chapters'/f'{author}.jsonl'
        rows=[json.loads(line) for line in source.read_text(encoding='utf8').splitlines() if line]
        expected=[prefix+f'-{i:03d}' for i in range(1,COUNTS[author]+1)]
        if [row['id'] for row in rows]!=expected:
            sys.exit('Unexpected chapter order in '+source.name)
        code=(HERE/(author+'.lean')).read_text(encoding='utf8')
        names=[]
        for row in rows:
            if not all(row.get(k) for k in ('locator','source_url','source_words','source_reading','back_translation','scope_note','symbols','formula','kind')):
                sys.exit('Missing source metadata for '+row['id'])
            for proof in row['proofs']:
                names.append(proof['name'])
                name=proof['name'].split('.')[-1]
                declaration='\n'.join(code.splitlines()[proof['line']-1:]).split(':=',1)[0].strip()
                if (proof['source']!='corpus/chapters/'+author+'.lean' or
                    not declaration.startswith('theorem '+name) or
                    declaration[len('theorem '+name):].strip()!=proof['premises']):
                    sys.exit('Incorrect declaration for '+row['id'])
        result=verify(author,rows)
        if sorted(names)!=sorted(k for k,_ in result):
            sys.exit('Named proofs do not match the chapter inventory')
        output.extend(result)
    with (HERE/'axioms.csv').open(encoding='utf8',newline='') as f:
        if list(csv.reader(f))!=output:sys.exit('Axiom inventory changed')
    print(f'{len(output)-1} named results in {len(SERIES)} chapters, {sum(not ax for _,ax in output)} without reported axioms.')

if __name__=='__main__':
    main()
