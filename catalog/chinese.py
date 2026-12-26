"""Generate the Chinese concordances from the chapter records and Lean proofs."""
from pathlib import Path
import csv
import json
import re
from textwrap import fill

HERE = Path(__file__).resolve().parent
NAMES = ("Daodejing", "Analects", "SongMing")
TITLES = ("道德經 · Daodejing", "論語 · Analects", "宋明理學 · Song and Ming thought")
INTRO = (
    "王弼本八十一章，每章选一处。经文与王弼的解释分别标明。章号和条目末三位相应。",
    "从〈学而〉到〈尧曰〉，每篇两条。〈子路〉正名章分两条，合计三十九章。章次依链接所指的电子本。",
    "周敦颐、张载、朱熹、王守仁的八组文本。每条中的量词和符号依本条解释，跨条引用见证明下的链接。"
)

def sections(name, entries):
    if name == 'Daodejing':
        for lo, hi in ((1,10),(11,20),(21,30),(31,37),(38,47),(48,57),(58,67),(68,77),(78,81)):
            yield f'第 {lo}–{hi} 章', entries[lo-1:hi]
    elif name == 'Analects':
        for n in range(0,40,2):
            pair = entries[n:n+2]
            titles = {re.search('〈(.+?)〉', x['locator'])[1] for x in pair}
            if len(titles) != 1:
                raise ValueError(pair[0]['id'])
            yield titles.pop(), pair
    else:
        for start, stop, title in [(1,2,'周敦颐 · 太极图说'),(3,8,'周敦颐 · 通书'),
                                   (9,13,'张载 · 正蒙'),(14,15,'张载 · 西铭'),
                                   (16,19,'朱熹 · 论语集注'),(20,25,'朱熹 · 大学章句'),
                                   (26,31,'王守仁 · 传习录'),(32,36,'王守仁 · 大学问')]:
            yield title, entries[start-1:stop]

def render(name, title, intro, audits):
    data = (HERE/'chapters'/(name+'.jsonl')).read_text(encoding='utf8')
    rows = [json.loads(s) for s in data.splitlines() if s]
    labels = {r['id']:r['title'] for r in rows}
    groups = list(sections(name, rows))
    if [r for _, group in groups for r in group] != rows:
        raise ValueError('Check coverage for '+name)
    src = 'corpus/chapters/'+name+'.lean'
    lines = (HERE.parent/src).read_text(encoding='utf8').splitlines()
    def link(key):
        return f"[{key}](#{key.lower()})"
    def detail(key):
        return f"[{key} · {labels[key]}](#{key.lower()})"
    out = ['# '+title, '', '[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · '
           '[版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · '
           f'[Lean 源码](../../{src})', '', intro, '', '## 目录', '', '| 章篇 | 条目 |', '| --- | --- |']
    users = {}
    for section, group in groups:
        fmt = detail if name == 'Analects' else link
        out.append('| '+section+' | '+' · '.join(fmt(r['id']) for r in group)+' |')
        for r in group:
            for key in r.get('uses',[]):
                users.setdefault(key,[]).append(r['id'])
    out += ['', '表中编号可跳至相应条目。下文各节可展开查看完整证明。', '']
    for i,r in enumerate(rows):
        p, = r['proofs']
        n = p['line']
        if p['source'] != src or not lines[n-1].startswith('theorem '+p['name'].split('.')[-1]):
            raise ValueError(r['id'])
        end = next(j for j in range(n,len(lines)) if lines[j].startswith(('-- ', 'end Roundtrip.')))
        while not lines[end-1].strip():
            end -= 1
        code = '\n'.join(lines[n-1:end])
        if ':=' not in code:
            raise ValueError(r['id'])
        out.extend(['## '+r['id'], '', '**'+r['title']+'**', '',
                    r['work']+' · ['+r['locator']+'](<'+r['source_url']+'>)', '',
                    '> '+r['source_words'], '', r['source_reading'], '',
                    '**形式逻辑**　'+r['kind'], '', r['symbols'], '', '~~~text',
                    fill(r['formula'], width=80,break_long_words=False,break_on_hyphens=False), '~~~', '',
                    '**回译**　'+r['back_translation'], '', '**范围与前提**　'+r['scope_note'], ''])
        for a,ks in [('调用',r.get('uses',[])),('用于',users.get(r['id'],[]))]:
            if ks:
                out += [a+'　'+' · '.join(map(detail,ks)), '']
        ax = audits[p['name']] or '无公理依赖'
        out += [f"[Lean 4 · {p['name'].split('.')[-1]}](../../{src}#L{n}-L{end})　{ax}",'',
                '<details>','<summary>查看完整证明</summary>', '', '~~~lean', code, '~~~', '',
                '</details>', '', '[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)', '']
    return '\n'.join(out)

def build(write):
    with (HERE.parent/'corpus/chapters/axioms.csv').open(encoding='utf8',newline='') as f:
        audit = {x['theorem']:x['standard_axioms'] for x in csv.DictReader(f)}
    for name,title,intro in zip(NAMES,TITLES,INTRO):
        view = render(name,title,intro,audit)
        page = HERE/'texts'/(name+'.md')
        if write:
            page.parent.mkdir(exist_ok=True)
            page.write_bytes(view.encode('utf8'))
        elif page.read_text(encoding='utf8') != view:
            raise SystemExit('Stale chapter page: '+name)

