#!/usr/bin/env python3
"""Compare two Lean derivations of the 1879 sequence with a separate transcription."""
from collections import Counter
import argparse
import json
from pathlib import Path
import re
import tempfile

from check_corpus import ROOT, require, run

NOTES = ROOT / 'notes'
SCAN = 'https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page='
OLD = 'PhilosophyLean.Frege.Book.Original133.'
NEW = 'FregeReplay.'
LINES = range(1, 134)
DEFS = {69, 76, 99, 115}
BASIC = {1: 'k', 2: 's', 8: 'exchange', 28: 'contra', 31: 'remove', 41: 'put',
         52: 'replace', 54: 'refl', 58: 'instanceOf'}
NODES = {'mp', 'g₀', 'g₁', 'g₂'} | set(BASIC.values())
ALLOW = {'Eq', 'Not'}
for stem, constructors in [(OLD, 'D.'), (NEW, 'Proof.')]:
    ALLOW.update(stem + constructors + n for n in NODES)
    ALLOW.update(stem + n for n in "CYHSWU")
ALLOW.update(NEW + n for n in """Language Language.Obj Language.Form Language.cond
    Language.neg Language.same Language.idem Language.objects Language.predicates
    Bind Bind.close Bind.obj Bind.property Compare Compare.obj Compare.content Compare.eq""".split())


def balanced_parts(s, sep):
    depth = p = 0
    for i, ch in enumerate(s):
        if ch == sep and not depth:
            yield s[p:i]
            p = i + 1
        depth += (ch in '([') - (ch in ')]')
        require(depth >= 0, s)
    require(not depth, f'unmatched parentheses {s}')
    yield s[p:]


def node(kind, *args):
    return '(' + ' '.join(['.' + kind, *map(str, args)]) + ')'


def caption(s, allowed, bound=None, depth=0):
    """Parse a top-to-bottom transcription twice in parallel.

    Write the modern reading in the same letters, also build an explicit
    fully expanded Lean syntax tree. Bindings use their nesting level (0 first).
    """
    env = bound if bound is not None else {}

    def parse(t):
        return caption(t, allowed, env, depth)

    def term(t):
        require(len(t) == 1 and t.islower(), f'term {t}')
        if t in env:
            return node('bound', env[t])
        require(t in allowed['obj'], f'out of scope {t} in {s}')
        return node('free', ord(t))

    def predicate(f):
        if f in env:
            return 'pred', env[f]
        require(f in allowed['prop'], f'unknown predicate {f} in {s}')
        return 'freePred', ord(f)

    require(len(s) > 0, 'missing expression')
    ident = list(balanced_parts(s, '#'))
    if len(ident) > 1:
        p, q = map(parse, ident)
        return f'({p[0]} ≡ {q[0]})', node('idem', p[1], q[1])
    top, *branches = balanced_parts(s, ':')
    if branches:
        t, tr = parse(top)
        for b in branches:
            x, y = parse(b)
            t, tr = f'({x} → {t})', node('cond', y, tr)
        return t, tr
    if s[0] == '(' and s[-1] == ')':
        return parse(s[1:-1])
    if s[0] == '~':
        x, y = parse(s[1:])
        return '¬' + x, node('neg', y)
    if s[0] == '@':
        require(s[2] == '(' and s[-1] == ')', s)
        b = s[1]
        require(b.isalpha() and b not in env, f'shadowing at {s}')
        v, y = caption(s[3:-1], allowed, {**env, b: depth}, depth+1)
        glyph = dict(zip('adeF', '𝔞𝔡𝔢𝔉')).get(b, b)
        return f'(∀{glyph} {v.replace(b, glyph)})', node('allPred' if b.isupper() else 'allObj', y)
    if re.fullmatch('[a-z]', s):
        require(s in allowed['atom'], f'unknown proposition {s}')
        return s, node('atom', ord(s))
    if len(s) == 3 and s[1] == '=':
        return s, node('same', term(s[0]), term(s[2]))
    if s[0] == 'R' and len(s) == 3:
        return f'f({s[1]},{s[2]})', node('rel', 0, term(s[1]), term(s[2]))
    if len(s) == 3 and s[0] in 'SW':
        # Expand the two abbreviations from the printed definitions 76, 99.
        k, x, y = s
        v = f'@Φ(Φ{y}:@ι(Φι:R{x}ι):HΦ)' if k == 'S' else f'{y}={x}:~S{x}{y}'
        t = node('follows' if k == 'S' else 'belongs', term(x), term(y)) if allowed.get('sign') else parse(v)[1]
        return f'{k}({x},{y})', t
    if s == 'U':
        if allowed.get('sign'):
            return 'U(f)', '(.functional)'
        return 'U(f)', parse('@ξ(@ζ(@η(η=ξ:Rζη):Rζξ))')[1]
    if s[0] == 'H':
        # Heredity with a free, bound or compound property.
        if s[1] == '[':
            require(s[-1] == ']' and s[3] == '|', s)
            t, body = s[2], s[4:-1]
            def app(x):
                return '(' + body.replace(t, x) + ')'
            name = f'λ{t}.' + caption(body, allowed, {**env, t: depth}, depth+1)[0]
        else:
            require(len(s) == 2, s)
            name = s[1]
            def app(x):
                return name + x
        if allowed.get('sign'):
            z = 'ϑ'
            child = caption(app(z), allowed, {**env, z: depth}, depth+1)
            return f'H({name})', node('heredity', child[1])
        j, k = chr(0x0430 + depth), chr(0x0431 + depth)
        return f'H({name})', parse(f'@{j}(@{k}({app(k)}:R{j}{k}):{app(j)})')[1]
    if len(s) == 2:
        return f'{s[0]}({s[1]})', node(*predicate(s[0]), term(s[1]))
    raise ValueError('unrecognized ' + s)


def reading(i, params, key, text):
    names = [x for x in params if x not in {'R', 'A'}]
    require(len(key) == len(names) == len(set(key)), f'letters {i} {names} {key}')
    allowed = {k: set() for k in ('obj', 'atom', 'prop')}
    args = ['(L := written)']
    if 'A' in params and i <= 68:
        args += ['(A := written.Obj)', '(E := .obj)' if i <= 57 else '(B := .obj)']
    if 'R' in params:
        args.append('(R := edge 0)')
    # Several of the older Lean declarations abstract over a whole subformula.
    # Select the actual printed instance before comparing trees.
    special = {32: {'a': 'a:~b', 'b': '~a'}, 45: {'a': 'a:~c'},
               67: {'a': '@a(fa)#b'}}
    if i in special:
        allowed['atom'].update({32: 'ab', 45: 'ac', 67: 'b'}[i])
        if i == 67:
            allowed['prop'].add('f')
    for j, letter in zip(names, key):
        if j in special.get(i, {}):
            require(letter in '?!', f'missing specialization {i}')
            value = 'fun _ => ' + caption(special[i][j], allowed)[1]
        elif j in 'abcdef':
            value = f'fun _ => .atom {ord(letter)}'
            allowed['atom'].add(letter)
        elif j in 'PQTD':
            value = f'fun t _ => .freePred {ord(letter)} t'
            allowed['prop'].add(letter)
        else:
            require(j in 'xyzmv', j)
            value = f'.free {ord(letter)}'
            allowed['obj'].add(letter)
        args.append(f'({j} := {value})')
    try:
        label, tree = caption(text, allowed)
    except (IndexError, ValueError) as err:
        raise ValueError(f'n{i} {text} {err}') from err
    short = caption(text, dict(allowed, sign=True))[1]
    exam = (f"def line{i} := n{i} {' '.join(args)}\n"
            f"def shape{i} : Formula := {short}\n"
            f"example : readTree line{i} =\n    {tree} := rfl")
    return label, exam, short, tree


def transcription():
    rows = {}
    for record in (NOTES / 'lines-1879.tsv').read_text(encoding='utf8').splitlines():
        if not record or record.startswith('#'):
            continue
        i, page, key, form, note = record.split('\t')
        i = int(i)
        require(i == len(rows)+1 and 26 <= int(page) <= 86, record)
        rows[i] = int(page), '' if key == '-' else key, form, note
    return rows


def compare_dependencies(traces):
    tokens = [item for line in (NOTES / "table-1879.tsv").read_text().splitlines()
              if not line.startswith("#") for item in line.split()]
    printed, ends = set(), set()
    for s in tokens:
        a, b = s.split(">")
        (ends if b == "-" else printed).add(int(a) if b == "-" else (int(a), int(b)))
    require(len(printed) == 239 and len(tokens) == 243 and ends == {59, 66, 98, 133}, "table")
    pairs = Counter()
    for i, trace in traces.items():
        if i in DEFS:
            require(trace == "n54", f"definition at {i}")
        elif i in BASIC:
            require(trace == BASIC[i], f"scheme at {i}")
        else:
            require(trace.startswith("mp("), trace)
            pairs.update((int(a), i) for a in re.findall(r'n(\d+)', trace))
    require(pairs.keys() == printed and sum(pairs.values()) == 241, pairs.keys() ^ printed)
    require(set(LINES) - {a for a, _ in printed} == ends, 'last uses')
    require({p for p, n in pairs.items() if n > 1} == {(5, 6), (12, 13)}, 'multiplicity')
    require(traces[102] == 'mp(mp(n101,n92),n96)', 'double detachment')
    require(sum(s.count('mp(') for s in traces.values()) == 121 and
            sum(len(re.findall('g[₀₁₂]', s)) for s in traces.values()) == 12, 'rule tally')
    return printed


def profile(output):
    params, traces, used = {}, {}, {}
    for line in output.splitlines():
        if line.startswith(("trace ", "params ", "used ")):
            what, idx, body = line.split(" ", 2)
            dest = {"trace": traces, "used": used, "params": params}[what]
            require(int(idx) not in dest, line)
            dest[int(idx)] = body if what == 'trace' else body[1:-1].split(', ')
    require(all(list(x) == list(LINES) for x in [params, traces, used]), "incomplete trace")
    for i in LINES:
        refs = set(re.findall(r'n\d+', traces[i]))
        require(all(int(n[1:]) < i for n in refs), traces[i])
        expected = {p+n for p in (OLD, NEW) for n in refs}
        require(set(used[i]) - ALLOW == expected, (i, set(used[i]) - ALLOW, expected))
    return params, traces, compare_dependencies(traces)


def kernel(program):
    with tempfile.TemporaryDirectory() as d:
        source = Path(d) / "ReplayTest.lean"
        source.write_text(program + "\n", encoding='utf8')
        result = run(ROOT, 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true', str(source))
    return result


# Actual test readings, not claims about any printed variant except as discussed in Replay.md.
DIFFERENT = {
    2: 'a:c:(c:b):(a:b:c)',                       # reverse c → b
    27: '~(a:a)',                                # opposite assertion
    42: '~~a:a',                                 # two negations with shorter scope
    52: 'fd:fc:d=c',                             # exchange sides of the identity
    55: 'c=d:c=d',                               # lose symmetry
    59: '@a(~fa:ga):~fb:gb',                     # universally deny flight
    69: 'HF#@d(@a(Fa:Rda):Fd)',                 # swap the two sides of a definition
    74: 'Fx:Rxy:HF:Fx',                         # p. 64 x
    75: 'HF:@a(@d(Fa:Rda:Fd))',                 # both hollows at the front
    76: '@F(Fy:HF:@a(Fa:Rxa))#Sxy',             # rearrange conditions
    83: 'gy:~hy:Sxy:hx:H[t|gt:ht]',             # drop internal negation
    99: '(x=z:~Sxz)#Wxz',                       # exchange sides of object equality
    102: 'Sxv:Rzv:Sxz',                         # remove inclusion of first term
    115: '@d(@e(@a(a=e:Rda):Rde))#U',           # quantify over inputs first
    133: 'Wmy:~Smy:Sxy:Sxm:U',                  # reverse one occurrence only
}



def certify_counts(params, traces):
    """Recheck both step counts by induction along the table, avoiding large proof-term expansion."""
    sub, counts = {}, {}
    for i, tr in traces.items():
        refs = [int(n) for n in re.findall(r'n(\d+)', tr)]
        sub[i] = {i}.union(*(sub[n] for n in refs))
        counts[i] = tuple(len(re.findall(k, tr)) + sum(counts[n][j] for n in refs)
                          for j, k in enumerate((r'mp\(', r'g[₀₁₂]')))
    require(set(LINES)-sub[133] == {10, 29, 30, 59, 61, 64, 65, 66, 84, 97, 98}, 'ancestry')
    require(counts[133] == (1171, 12), 'unshared steps')
    code = ['namespace FregeReplay.Pay', 'variable {L : Language} (sample : Probe L)']
    for i in LINES:
        decls, args = [], ['(L := L)']
        for x in params[i]:
            if x in "abcdef":
                ty = 'L.Form'
            elif x == 'A':
                if i > 68:
                    continue
                decls.extend(['{A : Type}', '(E : Compare L A)' if i < 58 else '(B : Bind L A)'])
                args.append('(E := E)' if i < 58 else '(B := B)')
                continue
            else:
                obj = 'A' if i <= 68 else 'L.Obj'
                ty = obj if x in 'xyzmv' else obj + ' → L.Form' if x in 'PQT' else 'L.Obj → L.Obj → L.Form'
            decls.append(f'({x} : {ty})')
            args.append(f'({x} := {x})')
        for k, (m, g) in enumerate(((1, 0), (0, 1))):
            name = ['detach', 'generalize'][k]
            eqn = f"weigh sample {m} {g} (n{i} {' '.join(args)}) = {counts[i][k]}"
            deps = sorted({int(j) for j in re.findall(r'n(\d+)', traces[i])})
            lemmas = [f'n{i}', 'costMP', 'cost0', 'cost1', 'cost2'] + [f'{name}{n}' for n in deps]
            tactic = 'rfl' if i in BASIC else 'simp only [' + ', '.join(lemmas) + '] <;> rfl'
            code.append(f"theorem {name}{i} {' '.join(decls)} :\n    {eqn} := by {tactic}")
    code.append('end FregeReplay.Pay')
    return '\n'.join(code)


def inspect():
    rows = transcription()
    require(list(rows) == list(LINES), "missing original formula")
    src = (NOTES / "Replay.lean").read_text(encoding='utf8')
    metacode = (ROOT / "tools/ReplayAudit.lean").read_text(encoding='utf8')
    program = 'import Lean\n' + src + '\n' + metacode.removeprefix('import Lean')
    axioms = [p+"n"+str(i) for p in (OLD, NEW) for i in LINES] + [NEW + "withMiddle", NEW + "tree133"]
    commands = ['run_cmd liftTermElabM do', '  for i in [1:134] do ReplayAudit.checkLine i']
    commands.extend('#print axioms '+n for n in axioms)
    diagnostics = [NEW+n for n in re.findall(r'^theorem (\w+)', src, re.M)]
    commands.extend('#print axioms '+n for n in diagnostics)
    output = kernel(program + '\n' + '\n'.join(commands))
    free = set(re.findall(r"'([\w.]+)' does not depend on any axioms", output))
    require(free.issuperset(axioms), f"axioms in lines: {set(axioms)-free}")
    audits = dict(re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]+)\]", output))
    require(set(diagnostics) | set(axioms) == set(audits) | free, "diagnostics")
    for name, axioms in audits.items():
        require(set(axioms.split(', ')) <= {'propext', 'Quot.sound', 'Classical.choice'}, name)
    params, traces, edges = profile(output)
    old = (ROOT / "PhilosophyLean/FregeRussellBooks.lean").read_text(encoding='utf8')
    def numbers(text, start):
        return {int(m[1]): i for i, line in enumerate(text.splitlines(), 1)
                if (m := re.match(start + r' n(\d+)\b', line))}
    code, legacy = numbers(src, 'def'), numbers(old, 'theorem')
    check = [certify_counts(params, traces), 'open FregeReplay', 'namespace Row', 'set_option maxRecDepth 4000']
    data = []
    for i, (page, key, text, note) in rows.items():
        label, sample, short, tree = reading(i, params[i], key, text)
        check.append(sample)
        if i in DIFFERENT:
            _, _, other, full = reading(i, params[i], key, DIFFERENT[i])
            check.append(f'example : shape{i} ≠ {other} := by decide')
            if i != 69:
                check.append(f'example : readTree line{i} ≠ {full} := by decide')
            else:
                check.append(f'example : readTree line{i} = {full} := rfl')
        bind = [x for x in params[i] if x not in {'R', 'A'}]
        data.append(dict(number=i, name=OLD+"n"+str(i), page=page, url=SCAN+str(page+11),
                         formula=label, note=note, substitutions=dict(zip(bind, key)), trace=traces[i],
                         used_by=sorted(b for a, b in edges if a == i), old=legacy[i], new=code[i]))
    check.extend(['end Row', 'run_cmd liftTermElabM do',
                  '  for i in [1:134] do ReplayAudit.checkSign i'])
    result = kernel(program + '\n' + '\n'.join(check))
    require([int(i) for i in re.findall(r'^sign (\d+)$', result, re.M)] == list(LINES), "signs")
    return data, {n: audits.get(n, '') for n in diagnostics}



def render(rows):
    sections = {1: "条件的次序", 28: "否定与分情形推论", 52: "内容同一、取实例和概括",
                69: "性质怎样沿关系传下去", 76: "跟随的定义和归纳", 89: "延长与传递",
                99: "把首项收入系列", 115: "单值与同一起点以后的两个成员"}
    text = ['# 1879 年本逐式读法', '', '[读图、校记和复核范围](Replay.md) · [弗雷格](../systems/Frege.md) · '
            '[横排转写](lines-1879.tsv) · [原书用表](table-1879.tsv)', '',
            ' · '.join(f'[{n} {v}](#n{n})' for n, v in sections.items()), '',
            '式号跟从初版。箭头先读条件，黑体花字表示局部约束。H 是遗传，S(x,y) 读作 y 跟随 x，'
            'W(x,y) 把 x 自身也收入，U 是单值。每式后列出在原书中倒查可见的后续用途。', '']
    for r in rows:
        i, page = r['number'], r['page']
        if i in sections:
            text.extend(['## ' + sections[i], ''])
        kind = '起点' if i in BASIC else '规定缩写' if i in DEFS else '推得'
        chain = re.sub(r'n(\d+)', r'[\1](#n\1)', r['trace'])
        uses = '、'.join(f'[{n}](#n{n})' for n in r['used_by']) or '书末用表中无后用'
        text.extend([f'### n{i}', '',
                     f'{kind} · [初版 {page} 页]({r["url"]}) · '
                     f'[原声明](../PhilosophyLean/FregeRussellBooks.lean#L{r["old"]}) · '
                     f'[保留构式](Replay.lean#L{r["new"]})', '',
                     '`'+r['formula']+'`', '', r['note'], '', f'重演 {chain}　｜　后用 {uses}', ''])
    return '\n'.join(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Rebuild the reading tables after kernel checks')
    args = ap.parse_args()
    rows, audits = inspect()
    selected = {r['name']: r['readings'][0]['locator'] for r in map(json.loads, (
        ROOT / 'data/theorems.jsonl').read_text(encoding='utf8').splitlines())
        if re.fullmatch(re.escape(OLD)+r'n\d+', r['name'])}
    require(len(selected) == 133, 'Original133 inventory')
    for r in rows:
        require(selected[r['name']].endswith(f"p. {r['page']}, ({r['number']})"), r['name'])
    for file, value in [('Replay-lines.md', render(rows)),
                        ('Replay.jsonl', ''.join(json.dumps(r, ensure_ascii=False)+'\n' for r in rows))]:
        path = NOTES / file
        if args.write:
            path.write_bytes(value.encode())
        require(path.read_bytes() == value.encode(), f"stale {file}, use --write")
    print('Frege 1879: two 133-line derivations without extra Lean axioms, 133 sign-preserving and expanded '
          'readings, 239 printed dependencies, 121 detachments, 12 generalizations, '
          f'{len(DIFFERENT)} tested changes of form. Unshared n133: 1171 detachments and 12 generalizations.')
    print('Separate interpretation and boundary checks:', audits)


if __name__ == '__main__':
    main()
