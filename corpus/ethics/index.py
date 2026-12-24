"""Compile the 259 numbered proposition schemata. Python 3.10+ and Lean 4.8."""
from pathlib import Path
import json
import re
import argparse
import html
import subprocess
import tempfile
import os
import textwrap

HERE = Path(__file__).resolve().parent
CAT = HERE.parents[1] / 'catalog'
URL = 'https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#'
PARTS = dict(I=36, II=49, III=59, IV=73, V=42)
MODAL = {'Possible', 'Necessary', 'TrulyConceivable', 'EvenWithoutKnowingEternity'}
BINARY = ['↔', '→', '∨', '∧', '=', '≠']
LEX = re.compile(r'[a-zA-Z]+|[∀∃¬∧∨→↔=≠(),]')
BOOK = ['De Deo', 'De natura et origine mentis', 'De origine et natura affectuum',
        'De servitute humana', 'De potentia intellectus']

def read(path):
    return [json.loads(t) for t in path.read_text(encoding='utf8').splitlines()]

def latin_number(n):
    """Roman numerals in the register run from I through LXXIII."""
    ones = ('', 'I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'VIII', 'IX')
    tens = 'XL' if n % 50 >= 40 else 'X' * (n % 50 // 10)
    return 'L' * (n // 50) + tens + ones[n % 10]

def check_latin(path, rows, roots):
    """Check against a local copy of the ILIESI Ethica. No network access."""
    raw = path.read_text(encoding='utf8')
    raw = raw[raw.index('<a name="43"'):]
    raw = re.sub(r'<a name="(\w+)"></a>', r'@\1 ', raw)
    raw = re.sub(r'<br\s*/?>', ' ', raw)
    raw = html.unescape(re.sub(r'<[^>]*>', '', raw))
    # Omit angle-bracketed additions and layout marks. Preserve page
    # positions until each passage has been checked against its first page.
    raw = re.sub(r'<[^>]*>|~', ' ', raw)
    raw = re.sub(r' +([.,:;?!])', r'\1', ' '.join(raw.split()))
    positions = {m[1]: m.start() for m in re.finditer(r'@(\w+) ', raw)}
    parts = [m.start() for m in re.finditer(r'@par[0-9]+ Pars ', raw)]
    if len(parts) != len(PARTS):
        raise ValueError('Part headings changed')
    # The electronic text has three irregular numerals in the affects.
    printed = {'IIIad24':'XIV', 'IIIad27':'XVII', 'IIIad28':'VIII',
               'IIphys3':'I', 'IIphys4':'II', 'IIphys5':'III'}
    headings = {'IVa1':'Axioma.', 'IIIgd1':'Affectuum Generalis Definitio.',
                'IIind1':'Definitio.'}
    def clean(text):
        return ' '.join(re.sub(r'@\d+ \|\d+\|', ' ', text).split())
    for row in roots + rows:
        key = row['id']
        prefix, kind, n = re.fullmatch(r'([IV]+)([a-z]+)(\d+)', key).groups()
        start = positions[row['latin']]
        part = list(PARTS).index(prefix)
        stop = parts[part+1] if part+1 < len(parts) else len(raw)
        if not parts[part] <= start < stop:
            raise ValueError('Wrong part for '+key)
        number = printed.get(key, latin_number(int(n)))
        if kind == 'p':
            end = positions[row['demo']]
            if not start < end < stop or not raw.startswith('@'+row['demo']+' Demonstratio.', end):
                raise ValueError('Wrong demonstration for '+key)
            chunk = raw[start:end]
            heading = re.search(r'Propositio ([IVXLivxl]+)\. ', chunk)
            if not heading or heading[1].upper() != number:
                raise ValueError('Wrong proposition number for '+key)
            pos = start + heading.end()
            if clean(raw[pos:end]) != row['latin_text']:
                raise ValueError('Latin proposition differs at '+key)
        else:
            marker = headings.get(key, number+'.')
            # Several entries share one anchor. Match the printed label,
            # the statement and its page, including page-crossing entries.
            phrase = marker+' '+row['latin_text']
            section = raw[start:min(start+5000,stop)]
            if phrase not in clean(section):
                raise ValueError('Latin foundation differs at '+key)
            hit = re.search(r'\b'+re.escape(marker)+r' '+re.escape(row['latin_text'][:12]), section)
            if not hit:
                raise ValueError('Missing beginning of '+key)
            pos = start + hit.start()
        if int(re.findall(r'@(\d+) ', raw[:pos])[-1]) != row['page']:
            raise ValueError('Wrong page for '+key)
    print(f'Ethica   {len(rows)} Latin statements and demonstration links, {len(roots)} foundation passages matched')

def passage(row):
    text = row['latin_text'].replace('[', r'\[').replace(']', r'\]')
    return ['> '+text, ''] + ([row['note'], ''] if row.get('note') else [])

class Notation:
    """A single arity and syntactic category for each non-logical symbol."""
    def __init__(self):
        self.symbols = {}

    def lower(self, text):
        tokens = LEX.findall(text)
        if ''.join(tokens) != text.replace(' ', ''):
            raise ValueError(text)
        return self.parse(tokens, 'prop', set(), 'w')

    def parse(self, tokens, sort, bound, world):
        if not tokens:
            raise ValueError('Missing expression')
        first = tokens[0]
        def prop(ts):
            return self.parse(ts, 'prop', bound, world)
        def term(ts):
            return self.parse(ts, 'term', bound, world)
        if first in ('∀', '∃'):
            end = tokens.index(',')
            vs = tokens[1:end]
            if (sort != 'prop' or not vs or len(set(vs)) != len(vs)
                or any(not re.fullmatch('[a-z]', v) or v in bound or v in ('w','s') for v in vs)):
                raise ValueError(tokens)
            sub = self.parse(tokens[end+1:], 'prop', bound.union(vs), world)
            return '('+first+' '+' '.join(vs)+' : D, '+sub+')'
        depth, top = 0, {}
        for i, op in enumerate(tokens):
            if depth == 0:
                top.setdefault(op, i)
            depth += (op == '(') - (op == ')')
            if depth < 0:
                raise ValueError(tokens)
        if depth:
            raise ValueError(tokens)
        for op in BINARY:
            if op in top:
                if sort != 'prop':
                    raise ValueError(tokens)
                j = top[op]
                f = term if op in ('=', '≠') else prop
                return '('+f(tokens[:j])+' '+op+' '+f(tokens[j+1:])+')'
        if first == '¬' and sort == 'prop':
            return '(¬ '+prop(tokens[1:])+')'
        if first == '(' and tokens[-1] == ')':
            return self.parse(tokens[1:-1], sort, bound, world)
        if first in bound and len(tokens) == 1 and sort == 'term':
            return first
        if not re.fullmatch('[A-Z][A-Za-z]*', first):
            raise ValueError('Free variable or unexpected symbol '+str(tokens))
        if len(tokens) > 1 and (tokens[1] != '(' or tokens[-1] != ')'):
            raise ValueError(tokens)
        if first in MODAL:
            if sort != 'prop':
                raise ValueError(tokens)
            next_world = world+'1'
            sub = self.parse(tokens[2:-1], sort, bound, next_world)
            return '(s.'+first+' (fun '+next_world+' => '+sub+') '+world+')'
        args, start = [], 2
        if len(tokens) > 1:
            depth = 0
            for i, c in enumerate(tokens[2:], 2):
                if not depth and c in (',', ')'):
                    args.append(term(tokens[start:i]))
                    start = i+1
                depth += (c == '(') - (c == ')')
        kind = (sort, len(args))
        if self.symbols.setdefault(first, kind) != kind:
            raise ValueError((first, self.symbols[first], kind))
        if sort == 'prop':
            args.append(world)
        return '('+' '.join(['s.'+sort+str(kind[1])+' .'+first]+args)+')'

def compile_schemata(rows, roots):
    expected = [f'{p}p{i}' for p,n in PARTS.items() for i in range(1,n+1)]
    if [r['id'] for r in rows] != expected:
        raise ValueError('Incomplete proposition sequence')
    counts = {'Id':8, 'Ia':7, 'IId':7, 'IIa':5, 'IIpost':6, 'IIId':3, 'IIIpost':2,
              'IVd':8, 'IVa':1, 'Va':2, 'IIIad':48, 'IIIgd':1, 'IIphys':5, 'IIind':1, 'IIlem':7}
    if [r['id'] for r in roots] != [f'{g}{i}' for g,n in counts.items() for i in range(1,n+1)]:
        raise ValueError('Incomplete foundation sequence')
    known = set()
    syntax = Notation()
    code = []
    texts = set()
    for r in roots+rows:
        text = r.get('latin_text')
        if (not isinstance(r.get('page'), int) or not 45 <= r['page'] <= 308
            or not text or '\n' in text or text in texts or not text.endswith('.')):
            raise ValueError('Check Latin text and page at '+r['id'])
        texts.add(text)
        k = r['id']
        if k in expected:
            if (not set(r['cites']) <= known or len(set(r['cites'])) != len(r['cites'])
                or not re.fullmatch('dem[0-9]+', r['demo'])
                or not re.fullmatch('116' if k == 'IIp32' else 'sit[0-9]+', r['latin'])):
                raise ValueError(r)
        elif not re.fullmatch('[a-z]*[0-9]+', r['latin']):
            raise ValueError(r)
        known.add(k)
        body = syntax.lower(r['formula'])
        w = 'w' if re.search(r'\bw\b', body) else '_w'
        code += ['',f'-- {k} · Opera II, p. {r["page"]}', f'def {k} {{D W : Type}} (s : Language D W) ({w} : W) : Prop :=']
        code += textwrap.wrap(body, width=104, initial_indent='  ', subsequent_indent='    ',
                              break_long_words=False, break_on_hyphens=False)
    lines = ['/-! Generated from foundations.jsonl and propositions.jsonl by index.py.',
             'Each declaration defines a proposition relative to an interpretation.',
             'Proofs of selected conditional reconstructions are in ../chapters/Spinoza.lean.',
             '-/', 'namespace Ethica.Text', '']
    fields = []
    for kind, n in sorted(set(syntax.symbols.values())):
        group = kind+str(n)
        lines.append(f'inductive {group.capitalize()} where')
        for name, use in sorted(syntax.symbols.items()):
            if (kind, n) == use:
                lines.append('  | '+name)
        fields.append('  '+group+' : '+group.capitalize()+' → '+'D → '*n+('D' if kind=='term' else 'W → Prop'))
        lines.append('')
    lines += ['structure Language (D W : Type) where'] + fields
    for op in sorted(MODAL):
        lines.append('  '+op+' : (W → Prop) → W → Prop')
    return '\n'.join(lines+code+['','end Ethica.Text',''])

def comparisons(keys):
    """Associate the formal tests with passages without counting them as SPN proofs."""
    tests = {}
    for stem in ('Bridges', 'Models'):
        source = (HERE / (stem+'.lean')).read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|sorryAx|unsafe|axiom)\b', source):
            raise ValueError('Review '+stem)
        blocks = re.findall(r'^-- @(\w+) (target|consequence|countermodel) \| (.+)\n'
                            r'(?:-- .*\n)*theorem (\w+)', source, re.M)
        if [b[3] for b in blocks] != re.findall(r'^theorem (\w+)', source, re.M):
            raise ValueError('Every test must have one entry in '+stem)
        for k, kind, title, name in blocks:
            if k not in keys or (kind == 'countermodel') != (stem == 'Models'):
                raise ValueError((k, kind))
            line = source[:source.index('\ntheorem '+name)].count('\n') + 2
            ns = 'Ethica.Text.' + ('Tests.' if stem == 'Models' else '')
            tests.setdefault(k, []).append((kind, title, stem, line, ns+name))
    return tests

def check_comparisons(tmp, cmd, tests):
    # Inspect the conclusion after opening the telescope. A reference in
    # an assumption or a definitionally equal synonym cannot pass as a target.
    code = ['import Lean', 'import Bridges', 'import Models', 'open Lean Meta',
            'def negativeTarget (k : Name) (e : Expr) : Bool :=',
            '  let rec visit (t : Expr) (fuel : Nat) : Bool :=',
            '    if fuel = 0 then false else if t.isAppOfArity `Not 1 then t.appArg!.isAppOf k',
            '    else if t.isAppOfArity `And 2 then visit t.appArg! (fuel-1)',
            '    else false',
            '  visit e 64']
    names = []
    for k, group in tests.items():
        for kind, _, _, _, name in group:
            names.append(name)
            code += ['#print axioms '+name, 'run_meta do',
                     '  let d ← getConstInfo ``'+name,
                     '  forallTelescope d.type fun _ goal => do',
                     '    let k := ``Ethica.Text.'+k]
            condition = {'target':'goal.isAppOf k', 'countermodel':'negativeTarget k goal',
                         'consequence':'d.type.getUsedConstants.contains k && !(goal.isAppOf k)'}[kind]
            code += ['    unless '+condition+' do', '      throwError "Check '+kind+' '+name+'"']
    test = Path(tmp) / 'Inventory.lean'
    test.write_text('\n'.join(code)+'\n', encoding='utf8')
    env = dict(os.environ, LEAN_PATH=tmp)
    for stem in ('Bridges','Models'):
        subprocess.run(cmd+['-o',str(Path(tmp)/(stem+'.olean')),stem+'.lean'],cwd=HERE,check=True,env=env)
    result = subprocess.run(cmd+[str(test)],cwd=HERE,text=True,env=env,stdout=subprocess.PIPE)
    log = result.stdout
    entries = re.findall(r"'(Ethica\.Text\.[\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])", log)
    if result.returncode or [n for n,_ in entries] != names:
        raise ValueError(log)
    for n, raw in entries:
        if {a.strip() for a in raw.split(',') if a.strip()} - {'propext','Quot.sound','Classical.choice'}:
            raise ValueError((n,raw))
    print(f'Ethica   {len(names)} register tests checked')

def test_links(k, tests):
    return [f'**{kind.capitalize()}** · [{title}](../corpus/ethics/{stem}.lean#L{line})\n'
            for kind, title, stem, line, _ in tests.get(k, [])]

def concordance(rows, roots, lean, tests):
    lines = {s.split()[1]: i for i,s in enumerate(lean.splitlines(),1) if s.startswith('def ')}
    selected = {}
    for r in read(CAT / 'chapters/Spinoza.jsonl'):
        hit = re.match(r'([IV]+p[0-9]+)', r['locator'])
        if hit:
            selected.setdefault(hit[1], []).append(r['id'])
    nav = '[Foundations](#foundations) · '+' · '.join(f'[{p}](#part-{p.lower()})' for p in PARTS)
    result = ['# Spinoza · Ethica', '',
              '[Index](INDEX.md) · [Selected proofs](texts/Spinoza.md) · [Notation and scope](../corpus/ethics/README.md)',
              '', nav, '', 'The 259 propositions and 111 foundations below pair the Latin text with a proposed formula. Page numbers refer to Opera II. The Latin link opens the heading or the group containing it. Each numbered proposition also links to its demonstration. The SPN links open separate arguments about the passage. A citation can refer to a corollary or scholium under the cited number.','']
    result += ['## Tests of the displayed formulae', '',
               'A **target** concludes the displayed formula under the stated hypotheses. A **consequence** uses it to prove a further result. A **countermodel** makes the indicated conclusion false while preserving the premises shown in Lean. [Model scope](../corpus/ethics/README.md#tests-in-the-register)', '',
               ' · '.join(f'[{k}](#{k.lower()})' for k in lines if k in tests), '']
    result += ['## Foundations', '', nav, '',
               'Definitions, axioms and postulates, including the physical excursus after IIp13 and the definitions of the affects at the end of Part III. [Numbering](../corpus/ethics/README.md#numbering)', '']
    for r in roots:
        k = r['id']
        result += ['### '+k, '', f'[Latin · p. {r["page"]}]({URL}{r["latin"]}) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L{lines[k]})',
                   ''] + passage(r) + ['~~~text', textwrap.fill(r['formula'],88,break_long_words=False), '~~~', '']
        result += test_links(k, tests)
    for p, book in zip(PARTS,BOOK):
        result += [f'## Part {p}', '', '*'+book+'*', '', nav, '']
        part = [r for r in rows if r['id'].startswith(p+'p')]
        for i in range(0,len(part),10):
            result += [' · '.join('['+r['id']+'](#'+r['id'].lower()+')' for r in part[i:i+10]),'']
        for r in part:
            k = r['id']
            link = f'[Latin · p. {r["page"]}]({URL}{r["latin"]}) · [Demonstratio]({URL}{r["demo"]}) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L{lines[k]})'
            result += ['### '+k, '', link, ''] + passage(r)
            if r['cites']:
                result += ['Selected references  ' + ' · '.join(f'[{c}](#{c.lower()})' for c in r['cites']), '']
            if k in selected:
                result += ['Related tests  '+' · '.join(f'[{i}](texts/Spinoza.md#{i.lower()})' for i in selected[k]),'']
            result += ['~~~text', textwrap.fill(r['formula'],88,break_long_words=False), '~~~', '']
            result += test_links(k, tests)
    return '\n'.join(result)

def main(write, source=None):
    rows = read(HERE / 'propositions.jsonl')
    roots = read(HERE / 'foundations.jsonl')
    lean = compile_schemata(rows, roots)
    if source:
        check_latin(source, rows, roots)
    tests = comparisons({r['id'] for r in roots+rows})
    for dest, text in ((HERE/'Ethica.lean',lean), (CAT/'ETHICA.md',concordance(rows,roots,lean,tests))):
        if write:
            dest.write_text(text, encoding='utf8')
        elif text != dest.read_text(encoding='utf8'):
            raise SystemExit('Stale '+dest.name)
    with tempfile.TemporaryDirectory() as tmp:
        cmd = ['lean', '-DwarningAsError=true']
        subprocess.run(cmd+['-o', str(Path(tmp)/'Ethica.olean'), 'Ethica.lean'],cwd=HERE,check=True)
        check_comparisons(tmp, cmd, tests)
    print('Ethica   111 foundation and 259 proposition definitions checked, Parts I–V')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--source', type=Path, help='Local ILIESI ethica_xhtml.html for Latin comparison')
    args = parser.parse_args()
    main(args.write, args.source)
