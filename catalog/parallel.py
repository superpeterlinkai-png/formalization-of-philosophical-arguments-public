"""Generate compact source / formal logic / Lean concordances for the main corpus."""
from pathlib import Path
import json, csv, re, textwrap
import studies
from functools import lru_cache
crosswalk = lru_cache(None)(studies.links)
HERE=Path(__file__).resolve().parent
CORPUS=HERE.parent/'corpus'
OUT=HERE/'texts'
READINGS=json.loads((CORPUS/'passages.json').read_text(encoding='utf8'))
FENCE=chr(96)*3
AUTHORS=('Leibniz','Hume','Husserl','Spinoza','Descartes','Marx','Aristotle')

MAPPED = ('Spinoza', 'Descartes', 'Marx', 'Aristotle')

ANNOTATIONS = json.loads((HERE / 'annotations.json').read_text(encoding='utf8'))

def annotated(row):
    change = ANNOTATIONS.get(row['name'])
    if change:
        if change['original'] != row['formula']:
            raise ValueError('Review notation for '+row['name'])
        return change['formula']
    return row['formula']

def signature(path,number):
    src=HERE.parent/path
    return '\n'.join(src.read_text(encoding='utf8').splitlines()[number-1:]).split(':=',1)[0].strip()

def intro(name,rows):
    parts=['# '+name,'','[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)','']
    if name in ('G. W. Leibniz','David Hume','Edmund Husserl'):
        parts+=['[Argument structure](../STRUCTURE.md) · [Proof dependencies](../STRUCTURE.md#proof-dependencies)','']
    if name in ('Benedictus de Spinoza', 'René Descartes', 'Karl Marx', 'Aristotle'):
        slug = {'Benedictus de Spinoza':'spinoza','René Descartes':'descartes',
                'Karl Marx':'marx','Aristotle':'aristotle'}[name]
        parts += [f'[Branches and proof paths](../STRUCTURE.md#{slug})','']
        if slug == 'spinoza':
            parts += ['[All numbered propositions and foundations](../ETHICA.md) · [Interpretive scope](../../corpus/ethics/README.md)','']
    parts+=[' · '.join('['+r['id']+'](#'+r['id'].lower()+')' for r in rows[i:i+8])+'\n' for i in range(0,len(rows),8)]
    return parts

def display(r,base=False,users=()):
    key=r['id']
    refs=r['proofs']
    first=refs[0]
    ref=r['locator'].replace('[','\\[').replace(']','\\]')
    url=r['source_url']
    link=f"[{ref}](<{url}>)"
    text=['## '+key,'','**'+r['title']+'**','',r['work']+' · '+link,'']
    page, author, theorem, statement = crosswalk()[key]
    if first['name'] != theorem or r['formula'] != statement:
        raise ValueError('Commentary and proof mismatch for '+key)
    text.extend([f'[逐条核读](../../corpus/notes/{page}) · [本章](../../corpus/systems/{author}.md)', ''])
    if key.startswith('SPN-'):
        target = re.match(r'[IV]+p[0-9]+', r['locator'])
        if target:
            loc = target[0]
            text.extend([f'[Proposition schema · {loc}](../ETHICA.md#{loc.lower()})',''])
    if base:
        note = READINGS[key]
        if note["theorem"] != first["name"]:
            raise ValueError(key)
        text.extend([note["reading"], "", f"[Further reading and proofs](../../corpus/READINGS.md#{key.lower()})", ""])
    if r.get('source_reading'):
        text.extend([r["source_reading"], ""])
    if r.get('source_words'):
        text.extend(['> '+r['source_words'],'','*'+r['kind']+'*','',r['symbols'],''])
    if r.get('uses'):
        text.extend(['Uses ' + ' · '.join('['+k+'](#'+k.lower()+')' for k in r['uses']),''])
    if users:
        text.extend(['Used by ' + ' · '.join('['+k+'](#'+k.lower()+')' for k in users),''])
    formula=textwrap.fill(r['formula'],width=84,break_long_words=False,break_on_hyphens=False)
    code=r['signature'] if base else signature(first['source'],first['line'])
    text+=['**Formal logic**','',FENCE+'text',formula,FENCE,'']
    reading = note if base else r
    text.extend(["**Back-translation**", "", reading["back_translation"], "",
                 "**Scope of the reconstruction**", "", reading["scope_note"], ""])
    for i,p in enumerate(refs):
        short=p['name'].split('.')[-1]
        head='Lean 4' if not i else 'Related proof'
        text+=['['+head+' · '+short+'](../../'+p['source']+'#L'+str(p['line'])+')','']
        if not i:text.extend([FENCE+'lean',code,FENCE,''])
    return text

def baseline():
    data=CORPUS/'data/theorems.jsonl'
    lookup={}
    for line in data.read_text(encoding='utf8').splitlines():
        row=json.loads(line)
        if row.get('case'):lookup[row['case']]=row
    papers=CORPUS/'paper'
    with (papers/'cases.csv').open(encoding='utf8',newline='') as handle:
        entries=list(csv.DictReader(handle))
    for row in entries:
        j=int(row['id'])
        item=lookup[j]
        work=row['author']+' · '+row['work']
        review=READINGS['C'+str(j).zfill(2)]
        yield dict(id='C'+str(j).zfill(2),work=work,title=row['title'],locator=review['locator'],
            formula=annotated(item),signature=item['lean_signature'],source_url=review['edition_url'],
            proofs=[dict(source='corpus/'+item['file'],line=item['line'],name=item['name'])])

def check_map(author, data):
    """Check editorial branch membership, diagram arrows and the expanded proof table."""
    section = (HERE/'STRUCTURE.md').read_text(encoding='utf8').split(
        '## '+author+'\n', 1)[1].split('\n## ', 1)[0]
    branches, diagram, table = section.split('~~~')
    rows = {r['id']: r for r in data}
    def keys(text):
        return re.findall(r'\[([A-Z]+-\d+)\]\(texts/'+author+r'\.md#[-a-z0-9]+\)', text)
    if sorted(keys(branches)) != sorted(rows):
        raise ValueError('Review branch membership in '+author)
    for line in diagram.splitlines():
        if '-->' in line:
            pair = re.findall(r'"([A-Z]+-\d+) · (\w+)"', line)
            if (len(pair) != 2 or pair[0][0] not in rows[pair[1][0]].get('uses', [])
                or any(rows[i]['proofs'][0]['name'].split('.')[-1] != n for i,n in pair)):
                raise ValueError('Review proof arrow '+line)
    expected = [[k]+r['uses'] for k,r in rows.items() if r.get('uses')]
    if [keys(t) for t in table.splitlines() if t.startswith('| [')] != expected:
        raise ValueError('Review proof table in '+author)
    for row in data:
        if row.get('uses'):
            proof = row['proofs'][0]
            ref = f"[{proof['name'].split('.')[-1]}](../{proof['source']}#L{proof['line']})"
            if ref not in table:
                raise ValueError('Review proof link for '+row['id'])

def build(write):
    if write: OUT.mkdir(exist_ok=True)
    for author in ('Corpus',)+AUTHORS:
        base=author=='Corpus'
        data=list(baseline()) if base else [json.loads(x) for x in
            (HERE/'chapters'/f'{author}.jsonl').read_text(encoding='utf8').splitlines() if x]
        title='Selected reconstructions · C01–C56' if base else data[0]['work'].split(' · ')[0]
        parts=intro(title,data)
        users = {}
        if author in MAPPED:
            check_map(author, data)
            for row in data:
                for key in row.get('uses', []):
                    users.setdefault(key, []).append(row['id'])
        for r in data:
            parts.extend(display(r,base,users.get(r['id'], ())))
        text='\n'.join(parts)
        path=OUT/(author+'.md')
        if write:path.write_text(text,encoding='utf8')
        elif path.read_text(encoding='utf8')!=text:
            raise SystemExit('Stale comparison page. Run make database and inspect '+str(path))
