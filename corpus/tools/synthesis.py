"""Compile the book-level arguments and follow the constants in their proof terms.

Run python3 -B tools/synthesis.py [--write] from corpus. Lean 4.8, stdlib Python.
The human text and the displayed formulas are edited in synthesis/*.md.
The checker binds them to typed declarations. It does not certify an interpretation.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import html
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import urljoin
from check_links import LINK, slug

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'synthesis'
URL = 'https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/synthesis/'
BOOKS = """Aristotle Descartes Spinoza Leibniz Hume Hegel Frege Husserl
Russell Wittgenstein Carnap Daodejing Analects SongMing Kant Marx""".split()
KANT = "KantActivity KantTree Cuts Alternatives Origin Critiques".split()
EXTRACT = """
import Lean
open Lean Meta Elab Command
def isProofConstant : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false
partial def referenced (todo : List Name) (seen : NameSet := {}) (acc : Array Json := #[]) :
    MetaM (Array Json) := do
  let env ← getEnv
  let n :: tail := todo | return acc
  if seen.contains n then return ← referenced tail seen acc
  let seen := seen.insert n
  let some idx := env.getModuleIdxFor? n | return ← referenced tail seen acc
  let modName := env.header.moduleNames[idx.toNat]!.toString
  if !(["synthesis.", "PhilosophyLean.", "systems.arguments.", "chapters.", "Kant", "Critiques"].any fun x =>
      modName.startsWith x) || env.isProjectionFn n then
    return ← referenced tail seen acc
  let ci ← getConstInfo n
  let mut extra := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => extra := extra ++ d.value.getUsedConstants
  | .inductInfo d =>
    for c in d.ctors do
      extra := extra ++ (← getConstInfo c).type.getUsedConstants
  | _ => return ← referenced tail seen acc
  let some rr ← findDeclarationRanges? n | return ← referenced tail seen acc
  let item := Json.mkObj [("name",toJson n.toString), ("file",toJson modName),
    ("first",toJson rr.range.pos.line),("last",toJson rr.range.endPos.line)]
  referenced (tail ++ extra.toList) seen (acc.push item)

def synDep (n : Name) : MetaM Unit := do
  let env ← getEnv
  let info ← getConstInfo n
  unless isProofConstant info do throwError "theorem expected: {n}"
  let ds := info.value?.get!.getUsedConstants.filter fun d => (env.find? d).any isProofConstant
  let typ ← ppExpr info.type
  let refs ← referenced info.type.getUsedConstants.toList
  let o := Json.mkObj [("defs",toJson refs), ("name", toJson n.toString), ("uses", toJson (ds.map toString)), ("type", toJson typ.pretty)]
  IO.println ("SYN " ++ o.compress)
"""
def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def execute(args, cwd, env):
    res = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if res.returncode or "uses 'sorry'" in res.stdout:
        raise RuntimeError(res.stdout[-5000:])
    return res.stdout

def compile_all(keys, jobs):
    if not (ROOT/'.lake/build/lib/PhilosophyLean.olean').exists():
        subprocess.run(['lake','build'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp,str(ROOT/'.lake/build/lib')]))
        def build(name):
            dest = lib / (name.replace('.', '/') + '.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            cwd = ROOT.parent / 'studies/kant/lean' if name in KANT else ROOT
            execute(['lean','-o',str(dest),name.replace('.', '/')+'.lean'],cwd,env)
        modules = ['synthesis.' + key for key in BOOKS]
        imports = {m for f in OUT.glob('*.lean')
                   for m in re.findall(r'(?m)^import ([\w.]+)',f.read_text())
                   if m.startswith(('chapters.','systems.'))}
        for name in KANT:
            build(name)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(build,sorted(imports)))
            list(pool.map(build,modules))
        script = lib / 'Inspect.lean'
        script.write_text(''.join('import '+m+'\n' for m in modules)+EXTRACT+
            ''.join('run_cmd liftTermElabM do synDep `'+n+'\n#print axioms '+n+'\n' for n in keys))
        result = execute(['lean',str(script)],ROOT,env)
    records = {}
    for line in result.splitlines():
        if line.startswith('SYN '):
            v = json.loads(line[4:])
            records[v['name']] = v
    for name in keys:
        ax = re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",result)
        require(name in records and ax, 'Missing Lean result '+name)
        axioms = sorted((ax.group(1) or '').replace(',',' ').split())
        require(set(axioms) <= {'Classical.choice','propext','Quot.sound'}, name+' axioms '+str(axioms))
        records[name]['axioms'] = axioms
    return records

STEP = re.compile(r'(?m)^### ([^\n]+)\n<!-- step:(\w+) --> *$')
NAV = re.compile(r'(?s)\n*<!-- generated -->.*?<!-- /generated -->')
FORM = re.compile(r'(?m)^`([^`\n]+)` *$')

def read_book(book):
    text = NAV.sub('',(OUT/(book+'.md')).read_text()).strip()
    name,topic = text.splitlines()[0][2:].split('　',1)
    code = (OUT/(book+'.lean')).read_text()
    starts = {x.group(1):code.count('\n',0,x.start())+1 for x in
              re.finditer(r'(?m)^theorem (\w+)',code)}
    steps = list(STEP.finditer(text))
    require(list(starts)==[m[2] for m in steps] and len(steps)>1, book+' missing or reordered steps')
    require(len({slug(m[1]) for m in steps})==len(steps),book+' repeated title')
    def intro(x):
        return x[1:].lstrip().split('\n',1)[1].strip() if x.startswith('## ') else x.strip()
    parts = []
    rows = []
    current = None
    for chunk in re.split(r'(?m)(?=^## )',text):
        headings = list(STEP.finditer(chunk))
        top = chunk[:headings[0].start()] if headings else chunk
        if top.startswith('# '):
            opening = top.split('\n',1)[1].strip()
            continue
        current = len(parts)
        parts.append(dict(title=chunk.splitlines()[0][3:], intro=intro(top)))
        for i,m in enumerate(headings):
            body = chunk[m.end():headings[i+1].start() if i+1<len(headings) else None].strip()
            key = 'Synthesis.'+book+'.'+m[2]
            formulas = FORM.findall(body)
            require(len(formulas)==1 and LINK.search(body), key+' needs a formula and a passage')
            if book not in {'Kant', 'Marx'}:
                require(any((ref['angle'] or ref['bare']).startswith('https://')
                            for ref in LINK.finditer(body)), key+' needs a source URL')
            rows.append(dict(title=m[1],key=key,step=m[2],line=starts[m[2]],section=current,
                             body=body,formula=formulas[0]))
    require(len(rows)==len(steps),book+' steps outside sections')
    return dict(book=book,author=name,title=topic,opening=opening,parts=parts,rows=rows,code=code,text=text)


def essay(book):
    if book in {'Daodejing','Analects','SongMing'}:
        return '../../catalog/texts/'+book+'.md'
    return '../systems/'+book+'.md'

def inline(text):
    def simple(s):
        return re.sub(r'`([^`]+)`', r'<code>\1</code>', html.escape(s))
    i = 0
    parts = []
    for m in LINK.finditer(text):
        href = urljoin(URL,m['angle'] or m['bare'])
        require(href.startswith(('https://','http://')),href)
        parts.extend([simple(text[i:m.start()]),
            '<a target="_blank" rel="noopener" href="'+html.escape(href)+'">'+simple(m['label'])+'</a>'])
        i = m.end()
    return ''.join(parts)+simple(text[i:])

def paragraphs(s):
    return ''.join('<p>'+inline(x)+'</p>' for x in s.strip().split('\n\n') if x.strip())

def marked(s):
    return '\n\n<!-- generated -->\n'+s+'\n<!-- /generated -->'

def link(row):
    return '['+row['title']+'](#'+slug(row['title'])+')'

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()



def collect_definitions(gui,info):
    """Use the source ranges of the definitions Lean found in the theorem type."""
    names = []
    for item in info['defs']:
        name = item['name']
        if name.endswith('.brecOn'):
            continue  # implementation detail of the preceding inductive declaration
        names.append(name)
        if name in gui['defs']:
            continue
        module = item['file']
        path = ROOT.parent/'studies/kant/lean' if module in KANT else ROOT
        path = path/(module.replace('.','/')+'.lean')
        lines = path.read_text().splitlines()
        i,j = item['first']-1,item['last']
        require(0 <= i < j <= len(lines), 'Check the Lean source range of '+name)
        if module=='KantActivity' and i>0 and lines[i-1].startswith('-- '):
            i -= 1
        gui['defs'][name] = dict(file=path.relative_to(ROOT.parent).as_posix(),line=i+1,code='\\n'.join(lines[i:j]))
    return names

def reading_path(book):
    """Resolve the guide's chapter links to local buttons in the offline reader."""
    name = book['book']
    if name in {'Kant', 'Marx'}:
        return ''
    lines = (OUT/'README.md').read_text().splitlines()
    cells = [s.split('|')[2].strip() for s in lines
             if s.startswith('| [') and f']({name}.md) |' in s]
    require(len(cells) == 1, 'One guide entry required for '+name)
    positions = {slug(r['title']): i for i, r in enumerate(book['rows'])}
    text = cells[0]
    start, parts, targets = 0, [], set()
    for m in LINK.finditer(text):
        path, _, fragment = (m['angle'] or m['bare']).partition('#')
        require(path == name+'.md' and fragment in positions, 'Invalid guide link '+m[0])
        targets.add(fragment)
        parts.append(html.escape(text[start:m.start()]))
        parts.append(f'<button data-go="{positions[fragment]}">'+html.escape(m['label'])+'</button>')
        start = m.end()
    require(len(targets) > 1, 'Missing guide links for '+name)
    return ''.join(parts)+html.escape(text[start:])



def generate(book, records):
    b = book['book']
    rows = book['rows']
    index = {r['key']:i for i,r in enumerate(rows)}
    depth = []
    for i,r in enumerate(rows):
        info = records[r['key']]
        local = [k for k in info['uses'] if k in records]
        require(all(k in index and index[k]<i for k in local),r['key']+' invalid proof order')
        r['uses'] = sorted(index[k] for k in local)
        depth.append(1+max((depth[j] for j in r['uses']),default=0))
    require(max(depth)>=3,b+' lacks a linked derivation')
    manual = '篇章与原文' if b in {'Analects','Daodejing','SongMing'} else '作者与著作'
    nav = '[作品论证总目](README.md)　·　['+manual+']('+essay(b)+')　·　[完整证明]('+b+'.lean)'
    graph = ['<details>','<summary>展开全篇推导图</summary>','','```mermaid','flowchart TD']
    for i,r in enumerate(rows):
        require('"' not in r['title'] and '<' not in r['title'],r['title'])
        graph.append('  s'+str(i)+'["'+r['title']+'"]')
    for i,r in enumerate(rows):
        for j in r['uses']:
            graph.append(f'  s{j} --> s{i}')
    graph.extend(['```','','箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。','','</details>'])
    document = book['text'].replace('\n',marked(nav)+'\n',1)
    document = document.replace('\n\n## ',marked('\n'.join(graph))+'\n\n## ',1)
    gui = {k:book[k] for k in ('book','author','title','code')}
    gui['defs'] = {}
    gui['context'] = urljoin(URL,essay(b))
    gui['opening'] = paragraphs(book['opening'])
    gui['readingPath'] = reading_path(book)
    # Open a substantial chain even when the essay closes with a short corollary.
    gui['initial'] = (max(range(len(rows)), key=lambda i: (depth[i], i))
                      if gui['readingPath'] else len(rows) - 1)
    gui['parts'] = [dict(title=p['title'],intro=paragraphs(p['intro'])) for p in book['parts']]
    gui['rows'] = []
    data = dict(book=b,author=book['author'],title=book['title'],steps=[],
                source_sha256=digest(book['text']),lean_sha256=digest(book['code']))
    tags = []
    for i,r in enumerate(rows):
        info = records[r['key']]
        later = [j for j,q in enumerate(rows) if i in q['uses']]
        lean = f"[Lean]({b}.lean#L{r['line']})"
        pointers = []
        if r['uses']:
            pointers.append('取用 '+'、'.join(link(rows[j]) for j in r['uses']))
        if later:
            pointers.append('用于 '+'、'.join(link(rows[j]) for j in later))
        tags.append(marked('　·　'.join(pointers+[lean])))
        left,right = FORM.split(r['body'])[::2]
        gui['rows'].append(dict(title=r['title'],step=r['step'],section=r['section'],
            anchor=slug(r['title']),
            line=r['line'],uses=r['uses'],later=later,formula=r['formula'],
            before=paragraphs(left),after=paragraphs(right),signature=info['type'],
            definitions=collect_definitions(gui,info)))
        data['steps'].append(dict(section=book['parts'][r['section']]['title'],title=r['title'],
            theorem=r['key'],line=r['line'],formula=r['formula'],type=info['type'],
            uses=[rows[j]['key'] for j in r['uses']],axioms=info['axioms'],
            definitions=gui['rows'][-1]['definitions']))
    tag = iter(tags)
    md = FORM.sub(lambda m:m[0]+next(tag),document)+'\n'
    require(next(tag,None) is None and NAV.sub('',md).strip()==book['text'],b+' markup drift')
    return md,gui,data

def render(books,records,write):
    files = {}
    ui, proofs = [], []
    for book in books:
        md,web,proof = generate(book,records)
        files[OUT/(book['book']+'.md')] = md
        ui.append(web)
        proofs.append(proof)
    files[ROOT/'data/derivations.json'] = json.dumps(proofs,ensure_ascii=False,indent=2)+'\n'
    template = (ROOT/'tools/synthesis_reader.html').read_text()
    require(template.count('/*BOOKS*/')==1,'one data slot required')
    files[OUT/'Reader.html'] = template.replace('/*BOOKS*/',json.dumps(
        ui,ensure_ascii=False,separators=(',',':')).replace('</','<\\/'))
    for path,content in files.items():
        if write:
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_text(content)
        require(path.read_text()==content,str(path)+' is stale. Run tools/synthesis.py --write')
    print(len(books),'books,',len(records),'Lean proofs,',
          sum(len(r['uses']) for x in proofs for r in x['steps']),'direct links')

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    cli.add_argument('--jobs',type=int,default=4)
    args = cli.parse_args()
    require({p.stem for p in OUT.glob('*.lean')}==set(BOOKS),'Lean inventory')
    require({p.stem for p in OUT.glob('*.md')}==set(BOOKS)|{'README'},'Markdown inventory')
    books = list(map(read_book,BOOKS))
    keys = [r['key'] for b in books for r in b['rows']]
    render(books,compile_all(keys,args.jobs),args.write)

if __name__ == '__main__':
    main()
