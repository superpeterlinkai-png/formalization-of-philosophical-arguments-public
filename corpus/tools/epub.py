"""Make an offline EPUB 3 from the same Reader.zip the browser edition uses.

Optional target. Install lxml, then call python3 -B tools/epub.py PATH.epub
from corpus. A JPEG cover may be supplied via --cover. The ordinary Lean and
reader builds have no dependency on lxml or an external EPUB checker.
"""
from collections import Counter, defaultdict
from html import escape
from itertools import combinations
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo
import argparse
import base64
import hashlib
import json
import os
import re
import time
import uuid

from lxml import etree, html

TITLE = "哲学原典与形式重构"
XML = '<?xml version="1.0" encoding="UTF-8"?>\n'
XHTML = 'http://www.w3.org/1999/xhtml'
MIME = 'application/xhtml+xml'
EPUB = 'http://www.idpf.org/2007/ops'
STYLES = """
body {margin:0 4%; font-family:serif; line-height:1.8; overflow-wrap:anywhere}
h1, h2, h3, h4 {text-align:left; line-height:1.5; break-after:avoid; hyphens:none;
  font-weight:bold; margin:1.45em 0 .52em}
h1 {font-size:1.63em}
h2 {font-size:1.32em}
h3 {font-size:1.12em}
h4 {font-size:1em}
p {text-align:justify; margin:.7em 0; orphans:2; widows:2}
blockquote {margin:.85em .3em .85em 0; padding:.18em 0 .18em 1em;
 border-left:.14em solid #8daea6; text-align:left}
a {text-decoration:underline; color:#155c57; overflow-wrap:anywhere}
a.link, .tag {color:#924127}
a.numb {text-decoration:none; display:inline-block; padding:.08em .27em;
 max-width:96%; word-break:break-all}
nav ol {padding-left:1em; list-style-type:none}
nav li {margin:.4em 0; line-height:1.56; text-align:left}
nav a {text-decoration:none}
.sect {margin-top:2.4em; padding-top:.4em; border-top:1px solid #a8c7be}
.route, .eyebrow, .tag, .meta, .quiet, .legend {font-family:sans-serif;
   text-indent:0; text-align:left; line-height:1.64; font-size:.85em}
.route {margin:.72em 0 1.24em; padding-bottom:.45em; border-bottom:1px solid #a8c7be}
.eyebrow, .tag {margin:1.3em 0 .2em}
.tag {font-weight:bold}
.meta, .legend {margin:.4em 0}
p.verse {text-align:left}
h2.card {font-size:1.23em; margin:.2em 0 .5em}
.record {break-before:page; page-break-before:always}
.cardtitle {word-break:break-all}
proof, code, pre {font-family:monospace; font-size:.88em}
pre, .formula {white-space:pre-wrap; word-wrap:break-word; overflow-wrap:anywhere;
   word-break:break-all; text-align:left; line-height:1.59; margin:.78em 0}
.formula {border-left:2px solid #b07a55; padding:.24em 0 .24em .72em}
.proof {font-size:.79em; margin:.8em 0; padding:.55em}
.srcline {white-space:pre-wrap; word-break:break-all; font-family:monospace; font-size:.85em}
.srcline:target {border-left:.25em solid #ad672e}
.lineno {display:inline-block; min-width:3.3em; font-size:.79em; color:#796a5d}
.syntax {line-height:1.55}
table {border-collapse:collapse; width:100%; line-height:1.5; font-size:.84em; margin:1.3em auto}
th, td {padding:.45em .36em; vertical-align:top; text-align:left; border-bottom:1px solid #afbfbc;
   overflow-wrap:anywhere; word-break:break-word}
thead {border-top:2px solid #9ab9b1}
tr {break-inside:avoid}
img {display:block; max-width:100%; height:auto; margin:1em auto}
.front {padding-top:11%; margin:.9em}
.front h1 {font-size:2em; margin:.4em 0}
.front .line {border-top:.22em solid #a64932; width:4em; margin:2em 0}
.cover {padding:0; text-align:center}
.cover img {margin:0 auto; max-width:100%; max-height:96vh}
@media (prefers-color-scheme:dark) {
 a {color:#8bd7cf}
 a.link, .tag, .lineno {color:#efb692}
}
"""

def read_book(path):
    with ZipFile(path) as z:
        data = z.read("Reader.html").decode()
    start = data.index("const db=") + len("const db=")
    return json.JSONDecoder().raw_decode(data[start:])[0]


def href(url, label, kind=""):
    cls = f' class="{kind}"' if kind else ''
    return f'<a{cls} href="{escape(url)}">{escape(str(label))}</a>'


def paragraph(value, kind=""):
    if value is None or value == "":
        return ""
    attr = f' class="{kind}"' if kind else ""
    return f"<p{attr}>{escape(str(value))}</p>"


def groups(entries, size):
    for n in range(0, len(entries), size):
        yield entries[n:n + size]


def line_number(n):
    return f"L{n}"


def safe_id(key):
    return hashlib.sha256(key.encode()).hexdigest()[:16]


def link_text(title, url):
    if url:
        return href(url, title or "查所据原文")
    return escape(title or "")


def tabulate(head, rows):
    values = ''.join('<tr>' + ''.join('<td>'+escape(x)+'</td>' for x in row) + '</tr>'
                     for row in rows)
    return ('<table><thead><tr>' + ''.join('<th>'+escape(x)+'</th>' for x in head) +
            '</tr></thead><tbody>' + values + '</tbody></table>')


class Book:
    def __init__(self, db):
        self.db = db
        self.docs = db["docs"]
        self.cards = db["cards"]
        self.index = db["index"]
        self.people = {item["author"]: item["name"] for item in db["articles"]}
        self.files = {path: s.splitlines() for path, s in db["files"].items()}
        self.digital = {}       # resource name -> (bytes, mime, properties)
        self.spine = []
        self.outline = []
        self.headings = defaultdict(list)
        self.sections = {}
        self.by_file = {}
        self.by_number = {}
        self.origins = defaultdict(list)
        self.sheets = defaultdict(list)
        self.source_parts = defaultdict(list)
        self.numbered = {}
        self.bookmarks = {}
        self.toc = {}
        self.checks = Counter()
        self.anchors = {}
        self.edges = defaultdict(set)

    def add(self, path, raw, mime, properties=''):
        assert path not in self.digital, path
        data = raw if isinstance(raw, bytes) else raw.encode()
        self.digital[path] = (data, mime, properties)

    def page(self, path, label, body, properties=''):
        raw = (XML + f'<html xmlns="{XHTML}" xmlns:epub="{EPUB}" xml:lang="zh-Hans" lang="zh-Hans">'
               f'<head><title>{escape(label)}</title><link rel="stylesheet" type="text/css" href="style.css"/>'
               f'</head><body>{body}</body></html>')
        try:
            tree = etree.fromstring(raw.encode())
        except etree.XMLSyntaxError:
            print("Invalid XHTML", path)
            raise
        ids = tree.xpath('//@id')
        assert len(set(ids)) == len(ids), path
        self.anchors[path] = set(ids)
        for target in tree.xpath('//@href|//@src'):
            if target.startswith(("https://", "http://")):
                self.checks["external"] += 1
            else:
                self.edges[path].add(target)
                self.checks["offline"] += 1
        self.add(path, raw, MIME, properties)
        self.spine.append(path)

    def plan(self):
        for author in self.people:
            def heading(k):
                group = self.cards[k]['group'].split(" ")[0]
                if group in ("基础声明", "原文案例"):
                    return "基础库与原文案例"
                return group

            order = list(dict.fromkeys(heading(k) for k in self.index[author]))
            entries = sorted(self.index[author], key=lambda k: order.index(heading(k)))
            for i, part in enumerate(groups(entries, 24), 1):
                file = f'cards-{author}-{i:03}.xhtml'
                self.sheets[author].append((file, part))
                for k in part:
                    assert k not in self.sections, k
                    self.sections[k] = file + '#k' + safe_id(k)
        assert self.sections.keys() == self.cards.keys()
        for key, ref in self.db["ids"].items():
            self.numbered[key] = self.sections[ref]
        for d, doc in self.docs.items():
            self.toc[d] = {}
            for j, block in enumerate(doc["blocks"], 1):
                if block["anchor"]:
                    self.toc[d].setdefault(block["anchor"], "b"+str(j))
        for i, (file, lines) in enumerate(sorted(self.files.items()), 1):
            self.by_file[file] = f'code-{i:03}-1.xhtml'
            start = 1
            size = 0
            for n, line in enumerate(lines, 1):
                if size > 64500 or n-start >= 640:
                    self.source_parts[file].append((self.by_number[file, start], start, n))
                    start = n
                    size = 0
                size += len(escape(line).encode())
                self.by_number[file, n] = f'code-{i:03}-{1+len(self.source_parts[file])}.xhtml'
            self.source_parts[file].append((self.by_number[file, start], start, len(lines)+1))
        for i, rows in enumerate(groups(self.db["tract"], 45), 1):
            for row in rows:
                self.bookmarks[str(row['number'])] = f'tract-{i}.xhtml#t{row["anchor"]}'

    def origin(self, rec, title="完整文件"):
        k = (rec["path"], rec["line"])
        return href(self.by_number[k]+"#"+line_number(k[1]), title, "link")

    def excerpt(self, rec):
        lines = self.files[rec["path"]]
        start = rec["line"]-1
        n = start + 1
        while n < len(lines) and (not lines[n] or lines[n].startswith((' ', '\t'))):
            n += 1
        return '<pre class="proof">'+escape("\n".join(lines[start:n]).strip())+'</pre>'

    def reading_link(self, cmd):
        kind, _, ident = cmd.partition(":")
        if kind == "doc":
            d, _, part = ident.partition("/")
            return "note-"+d+".xhtml" + ("#"+self.toc[d][part] if part else "")
        if kind == "nav":
            return 'work-'+ident+'.xhtml'
        if kind == "file":
            return self.by_file[ident]
        return {"tract":"tract-1.xhtml", "replay":"replay.xhtml", "points":"points.xhtml"}[kind]

    def fragment(self, raw, owner, target):
        body = html.fragment_fromstring(raw, create_parent="div")
        for el in body.iterdescendants():
            attr = dict(el.attrib)
            el.attrib.clear()
            if el.tag == 'h3' and target.startswith('note-'):
                el.tag = 'h2'
            if el.tag == 'button':
                if el.tail and el.tail.startswith('　'):
                    el.tail = ' ' + el.tail[1:]
                k = attr.get("data-key") or attr.get("data-proof")
                if k:
                    path = self.sections[k]
                    if (owner, target) not in self.origins[k]:
                        self.origins[k].append((owner, target))
                    el.set('class', 'link')
                elif "data-cmd" in attr:
                    path = self.reading_link(attr["data-cmd"])
                else:
                    ident = attr.get("data-chapter") or attr["data-list"]
                    path = 'guide-'+ident+'.xhtml'
                el.tag = 'a'
                el.set('href', path)
            elif el.tag == 'a':
                url = attr["href"]
                if url.startswith("#"):
                    assert url[1:] in self.people
                    url = 'work-'+url[1:]+'.xhtml'
                el.set("href", url)
            elif el.tag == 'img':
                raw = base64.b64decode(attr['src'].split(',', 1)[1])
                name = 'figure-'+safe_id(attr["src"])+'.svg'
                if name not in self.digital:
                    self.add(name, raw, 'image/svg+xml')
                el.set('alt', attr.get('alt') or owner)
                el.set('src', name)
            elif el.tag in ('td', 'th'):
                for opt in ('rowspan', 'colspan'):
                    if opt in attr:
                        el.set(opt, attr[opt])
        return ''.join(etree.tostring(q, encoding='unicode') for q in body)


    def head_link(self, author, to_work=True):
        links = [href('contents.xhtml', '总目')]
        if to_work:
            links.append(href('work-'+author+'.xhtml', self.people[author]))
        links += [href('guide-'+author+'.xhtml', '命题索引')]
        return '<p class="route">'+'　·　'.join(links)+'</p>'

    def article_pages(self):
        for i, work in enumerate(self.db["articles"], 1):
            a = work["author"]
            title = work["name"]
            path = 'work-'+a+'.xhtml'
            linked = [(d, info) for d, info in self.docs.items()
                      if info['author'] == a or a in info.get("also", [])]
            links = [('note-'+d+'.xhtml', v['title']) for d, v in linked]
            if a == 'Frege':
                links.append(('replay.xhtml', '《概念文字》式 1 至 133'))
            if a == 'Russell':
                links.append(('points.xhtml', '《物的分析》的事件表'))
            if a == 'Wittgenstein':
                links.append(('tract-1.xhtml', '《逻辑哲学论》逐号释读'))
            links += [('guide-'+a+'.xhtml', '逐条核读与证明')]
            bar = self.head_link(a, False)
            body = [bar, paragraph(f"第 {i:02} 篇", "eyebrow")]
            raw = html.fragment_fromstring(work["body"], create_parent="div")
            for j, el in enumerate(raw):
                anchor = "b"+str(j+1)
                target = path+'#'+anchor
                if el.tag == "h2":
                    self.headings[path].append((el.text_content(), target, []))
                block = self.fragment(etree.tostring(el, encoding='unicode'), title, target)
                body.append(f'<div id="{anchor}">{block}</div>')
            body += ['<div class="sect"><h2>本篇校记与证明</h2>',
                     ''.join('<p>'+href(h, t)+'</p>' for h, t in links), '</div>']
            self.page(path, title, ''.join(body))
            self.outline.append((f'{i:02}　{title}', path, [(t,h,[]) for h,t in links]))
            for d, v in linked:
                if v['author'] != a:
                    continue
                curr = 'note-'+d+'.xhtml'
                essay = [self.head_link(a), '<h1>'+escape(v['title'])+'</h1>']
                for j, block in enumerate(v['blocks'], 1):
                    anchor = "b"+str(j)
                    if block['anchor']:
                        self.headings[curr].append((block['text'], curr+"#"+anchor, []))
                    part = self.fragment(block['html'], v["title"], curr+"#"+anchor)
                    essay.append(f'<div id="{anchor}">{part}</div>')
                self.page(curr, v["title"], ''.join(essay))

    def links(self, ids, title):
        if not ids:
            return ""
        return ('<p class="meta">'+title+'　' +
                ' '.join(href(self.numbered[k], k, 'numb') for k in ids)+'</p>')

    def pointers(self, card):
        items = []
        if card.get("terms"):
            items.append("式中定义　" + " · ".join(self.origin(
                self.db["glossary"][n], n.split(".")[-1]) for n in card["terms"]))
        for attr, header in (("depends", "证明用到"), ("applied", "其他用到本项的证明")):
            if card.get(attr):
                links = [href(self.sections[k], ".".join(n.split(".")[-2:])) for k, n in card[attr]]
                items.append(header + "　" + " · ".join(links))
        return "".join('<p class="meta">'+line+'</p>' for line in items)

    def view(self, key):
        c = self.cards[key]
        g = c.get("reading") or {}
        ident = c.get('id', '')
        nm = c["title"].split(".")[-1]
        short = g.get("title", nm)
        info = '　'.join(s for s in (ident, c["group"], g.get("label")) if s)
        body = [paragraph(info, "eyebrow"), '<h2 class="card cardtitle">'+escape(short)+'</h2>']
        sources = self.origins.get(key, [])
        if sources:
            ss = []
            for j, (owner, url) in enumerate(sources, 1):
                text = ('回到'+owner.split('　')[0]+'正文') if len(sources) == 1 else owner.split('　')[0]+f' · {j}'
                ss.append(href(url, text))
            body.append('<p class="meta">'+'　'.join(ss)+'</p>')
        if g:
            label = link_text(g["location"], g.get("source"))
            if g.get('scan'):
                label += '　'+href(g['scan']['url'], g['scan']['label'])
            body.append('<p class="meta">'+label+'</p>')
            if g.get("quote"):
                body.append('<blockquote>'+escape(g["quote"])+'</blockquote>')
            body.append(paragraph(g["context"]))
        elif c.get('loc'):
            body += ['<p class="meta">'+link_text(c['loc'], c.get('source'))+'</p>']
        if c.get("gloss"):
            body += ['<blockquote>'+escape(c["text"])+'</blockquote>', paragraph(c['gloss']),
                     paragraph(c['note'])]
        if c.get("formula"):
            if c.get('supplement'):
                if not any(url.startswith('note-') for _, url in sources):
                    d = c['supplement']
                    body.append('<p class="meta">'+href('note-'+d+'.xhtml', self.docs[d]['title'])+'</p>')
                if c.get('parent'):
                    body.append(self.links([c['parent']], '原条与原典位置'))
            title = 'Lean 读出的命题' if (c.get('supplement') or c.get('variant')) else '形式命题'
            body += [paragraph(title, 'tag'), paragraph(c['formula'], 'formula')]
            if (c.get('supplement') or c.get('variant')) and '⋯' in c['formula']:
                body.append(paragraph('⋯ 为 Lean 略写的证明项，详见声明。', 'legend'))
            if c.get('symbols'):
                body.append(paragraph(c['symbols'], 'legend'))
            back = g["claim"] if g else c['back']
            limit = g["limit"] if g else c['limit']
            body += [paragraph('中文回译', 'tag'), paragraph(back),
                     paragraph('适用范围', 'tag'), paragraph(limit)]
            self.checks['claims'] += 1
        if g and c.get("back"):
            title = c.get('item') or c.get('loc') or "English reading"
            body += ['<p class="meta">'+link_text(title, c.get('source'))+'</p>']
            if c.get('text'):
                body += ['<blockquote>'+escape(c['text'])+'</blockquote>']
            body += [paragraph(s, "verse") for s in (c.get("note"), c["back"], c.get("limit"))]
        if c.get("number"):
            n = str(c["number"])
            body.append('<p>'+href(self.bookmarks[n], '对照《逻辑哲学论》 '+n)+'</p>')
        if c.get("replay"):
            x = c['replay']
            links = [href(x['source'], f'1879 年本原页 {x["page"]}'), self.origin(x, "重演文件")]
            body += [paragraph('《概念文字》式 '+str(x['number']), 'tag'),
                     '<p class="meta">'+' · '.join(links)+'</p>', paragraph(x["text"], "formula"),
                     paragraph(x['note']), paragraph(x['trace'], 'legend')]
            if x["later"]:
                body += ['<p class="meta">后续使用　'+' '.join(
                    href(self.sections[self.db["replay"][str(i)]], str(i), "numb") for i in x["later"])+'</p>']
        body += [self.pointers(c), paragraph("Lean", "tag"), self.excerpt(c)]
        if c.get('axioms'):
            body += [paragraph('证明所用的标准公理　'+c["axioms"], "meta")]
        body += ['<p class="meta">'+self.origin(c, c['path']+'　'+str(c['line']))+
                 '　'+href(c['proof'], 'GitHub')+'</p>']
        for other in c.get("other", []):
            body += ['<p class="meta">'+self.origin(other, other['name'])+'</p>',
                     paragraph('附证回译', 'tag'), paragraph(other['back']),
                     paragraph('Lean 读出的命题', 'tag'), paragraph(other['formula'], 'formula'),
                     paragraph('适用范围', 'tag'), paragraph(other['limit']), self.pointers(other),
                     self.excerpt(other)]
            self.checks['subproofs'] += 1
        if c.get("control"):
            x = c['control']
            body += [paragraph("改动条件后的检验", "tag"), paragraph(x['note']),
                     paragraph(x['formula'], "formula"), paragraph(x['counter']),
                     '<p class="meta">'+self.origin(x, '核对反例')+'</p>', self.pointers(x)]
        if c.get('checks'):
            linked = [href(self.sections[k], self.cards[k]['title'].removeprefix('Recheck.')) for k in c['checks']]
            body.append('<p class="meta">相关校读证明　'+' · '.join(linked)+'</p>')
        body += [self.links(c.get('uses'), '直接引用'), self.links(c.get('later'), '用于'),
                 self.links(c.get('related'), '同段条目')]
        return ''.join(body)

    def sheets_and_indices(self):
        for author, parts in self.sheets.items():
            person = self.people[author]
            title = person+"　命题索引"
            body = ['<p class="route">'+href('contents.xhtml','总目')+'　·　'+
                    href("work-"+author+".xhtml", person)+'</p>', '<h1>'+escape(title)+'</h1>']
            last_group, last_title = "", ""
            for path, keys in parts:
                current = []
                for i, k in enumerate(keys):
                    c = self.cards[k]
                    g = c.get("reading")
                    group = c['group'].split(" ")[0]
                    if group in ("基础声明", "原文案例"):
                        group = "基础库与原文案例"
                    if group != last_group:
                        body.append('<h2>'+escape(group)+'</h2>')
                        last_group, last_title = group, ""
                    if g:
                        head = g['title']
                        if head != last_title:
                            body.append('<p class="meta">'+escape(head)+'</p>')
                            last_title = head
                        text = c['id']
                    else:
                        if c.get('supplement') and last_title != c['supplement']:
                            last_title = c['supplement']
                            body.append('<p class="meta">'+escape(self.docs[last_title]['title'])+'</p>')
                        text = c['title'].split('.')[-1]
                    body.append(href(self.sections[k], text, "numb")+' ')
                    cid = self.sections[k].split('#')[1]
                    cl = ' class="record"' if i else ""
                    current.append(f'<section{cl} id="{cid}">'+self.head_link(author)+
                                   self.view(k)+'</section>')
                first = self.cards[keys[0]]
                caption = first.get('id') or first['title'].split('.')[-1]
                self.page(path, person+'　'+caption, ''.join(current))
            self.page('guide-'+author+'.xhtml', title, ''.join(body))


    def logical_texts(self):
        body = [self.head_link("Frege"), '<h1>《概念文字》式 1 至 133</h1>',
                paragraph('各式列出德文初版原页、相应的现代转写、推演及后续引用。式中参数的选择可在随条附的重演文件中查到。')]
        for i in range(1, 134):
            k = self.db["replay"][str(i)]
            row = self.cards[k]["replay"]
            body += ['<p>'+href(self.sections[k], '式 '+str(i))+'　'+escape(row["note"])+'</p>']
        self.page('replay.xhtml', '《概念文字》式号表', ''.join(body))
        parts = list(groups(self.db["tract"], 45))
        places = '　'.join(href(f'tract-{i}.xhtml', rs[0]['number']+'–'+rs[-1]['number'])
                           for i,rs in enumerate(parts, 1))
        for i, rows in enumerate(parts, 1):
            body = [self.head_link("Wittgenstein"), '<h1>《逻辑哲学论》逐号释读</h1>',
                    '<p class="meta">'+places+'</p>']
            for x in rows:
                refs = '　'.join(href(url, label) for label, url in x["links"])
                body += [f'<h2 id="t{x["anchor"]}">{x["number"]}</h2>', paragraph(x['claim']),
                         '<p class="meta">'+refs+'</p>', self.links(x['items'], '相关命题')]
            self.page(f'tract-{i}.xhtml','《逻辑哲学论》 '+rows[0]['number']+' 起',''.join(body))

    def points(self):
        # Same example as notes/Points.html. Compute the five states anew.
        names = ["o", "a₁", "a₂", "a₃", "a₄", "a₅", "b₁", "b₂", "b₃", "b₄", "b₅"]
        universe = set(range(11))
        pts = [universe-{i,i+5} for i in range(1,6)]
        bad = [set(v) for v in combinations(universe,5) if not any(set(v)<=p for p in pts)]
        states = [set(range(5)), set(range(6)), pts[4], pts[4] | {5}, set()]
        table = tabulate(["事件","①","②","③","④","⑤"],
                         ([names[i]]+["●" if i in p else "" for p in pts] for i in range(11)))
        labels = ['选五件','再添 a₅','取第五列的九件','再添 a₅，共十件','空组']
        def show(s):
            return '、'.join(names[i] for i in sorted(s)) or '空集'
        body = [self.head_link("Russell"), '<h1>五个位置，十一件事件</h1>',
                '<p>罗素《物的分析》第二十八章的一个检验。'+href('note-Points.xhtml', '回看第 302 页的原文和重构')+'。</p>',
                paragraph('圆点表示一件事发生在相应的位置。每一列的九件事合成一个点。事件 o 遍及五处。每一对下标相同的 a、b 都只缺同一处。'),
                table,paragraph('R(F) 收进的事件 e 须能通过下面的检验。任取 F 中与 e 不同的四件事，连同 e 要有一个共同的位置。若找不到这样的四件事来试，这个条件自动满足。')]
        for name, group in zip(labels, states):
            r = {i for i in universe if not any(i in v and v-{i} <= group for v in bad)}
            included = [j for j,p in enumerate(pts,1) if group<=p]
            includes = [j for j,p in enumerate(pts,1) if p<=group]
            desc = 'F 里包含完整的第'+ '、'.join(map(str,includes))+'列。' if includes else 'F 里没有一列的九件事。'
            desc += '第'+ '、'.join(map(str,included))+'列收齐了 F。' if included else '没有一列收齐 F。'
            if len(group)==6:
                assert r <= group and not includes
                desc += '这里 R(F) 包含于 F，F 却没有包含一个完整的点。'
            body += ['<h2>'+name+'</h2>', paragraph('F　'+show(group),'meta'),
                     paragraph('R(F)　'+show(r),'meta'),paragraph(desc)]
        self.page("points.xhtml", "五个位置，十一件事件", ''.join(body))

    def sources(self):
        links = [f'<p>{href(p, f)}</p>' for f,p in self.by_file.items()]
        self.page("code.xhtml", "Lean 文件索引",
                  '<p>'+href('contents.xhtml','总目')+'</p><h1>Lean 文件索引</h1>'+''.join(links))
        for path, sheets in self.source_parts.items():
            lines = self.files[path]
            for i, (file, first, end) in enumerate(sheets):
                chain = [href('contents.xhtml','总目'),href('code.xhtml','文件索引')]
                if i > 0:
                    chain.append(href(sheets[i-1][0],'上一段'))
                if i + 1 < len(sheets):
                    chain.append(href(sheets[i+1][0],'下一段'))
                bar = '<p class="route">'+'　·　'.join(chain)+'</p>'
                body = [bar,'<h1 class="cardtitle">'+escape(path)+'</h1><div class="syntax">']
                for j in range(first, end):
                    text = escape(lines[j-1]) or '&#160;'
                    body.append(f'<div class="srcline" id="L{j}"><span class="lineno">{j}</span>{text}</div>')
                self.page(file,path+'　'+str(first),''.join(body)+'</div>'+bar)

    def contents(self, cover):
        def expand(items):
            inner = []
            for t, h, children in items:
                inner.append('<li>'+href(h, t)+(expand(children) if children else '')+'</li>')
            return '<ol>'+''.join(inner)+'</ol>'
        trail = [('读本说明', 'start.xhtml', [])]
        for a, (label, file, _) in zip(self.people, self.outline):
            children = self.headings[file].copy()
            if a in {'Daodejing', 'Analects', 'SongMing'}:
                note = 'note-'+a+'Study.xhtml'
                title = self.docs[a+'Study']['title'].split('　')[-1]
                children.append((title, note, self.headings[note]))
            trail.append((label, file, children))
        for a in self.people:
            sub = [(v['title'], 'note-'+d+'.xhtml', [])
                   for d, v in self.docs.items() if v['author'] == a
                   and a not in {'Daodejing', 'Analects', 'SongMing'}]
            sub.append(('逐条核读和证明','guide-'+a+'.xhtml',[]))
            trail.append((self.people[a]+'　校记与命题', sub[0][1], sub[1:]))
        trail += [('《概念文字》式号表','replay.xhtml',[]),
                  ('《逻辑哲学论》逐号释读','tract-1.xhtml',[]),
                  ('罗素的事件表','points.xhtml',[]), ('Lean 文件索引','code.xhtml',[])]
        body = '<nav epub:type="toc" id="toc"><h1>总目</h1>'+expand(trail)+'</nav>'
        self.page("contents.xhtml", "总目",body,"nav")
        if cover:
            self.add('cover.jpg',cover.read_bytes(),'image/jpeg','cover-image')
            self.page("cover.xhtml",TITLE,'<div class="cover"><img src="cover.jpg" alt="'+TITLE+'"/></div>')
        intro = ('<div class="front"><div class="line"></div><h1>'+TITLE+'</h1>'
                 '<p>哲学著述与论证二十篇</p><p class="eyebrow">'+href("contents.xhtml","查阅总目")+
                 '　·　'+href('work-Aristotle.xhtml','从第一篇读起')+'</p></div>'
                 '<h2>从一处例子读起</h2><p>《道德经》第十一章说车毂、陶器和门窗。车轮的辐要汇到毂里，器中的空处须能容物。'
                 '讲器物怎样供人使用，须指出哪一处得留空。'
                 +href(self.numbered['DDJ-011'],'第十一章的条目')+'附经文短引、章题所在页和一项重构。'
                 +href('note-DaodejingStudy.xhtml','王弼本专文')+'把这一章同第五、六、二十一章接起来读。</p>'
                 '<p>各篇正文可以直接连读，遇到一处论证也可以顺着链接进入命题或校记。条目里的书名、章次、页码通向所据文本。'
                 '从文字转到符号时另行指定的对象、取值和前提，在释读或适用范围里交代。'
                 '回译把公式读回中文。能从前提推出结论，仍须另查原段是否支持这样取前提。</p>'
                 '<p>命题索引依篇分列。四位数和分章号都可在书内查找。'
                 '正文、校记、形式命题、回译、反例和 Lean 文件可离线阅读。原典网站、影印页和 GitHub 链接需要联网。'
                 '电子书里的代码可回看原文件上下文，运行证明请用仓库所列的 Lean 工具链。</p>')
        self.page("start.xhtml", "读本说明",intro)
        ordered = (["cover.xhtml"] if cover else []) + ["start.xhtml","contents.xhtml"]
        for a in self.people:
            ordered += ['work-'+a+'.xhtml']
            if a in {'Daodejing','Analects','SongMing'}:
                ordered.append('note-'+a+'Study.xhtml')
        for a in self.people:
            ordered += ['note-'+k+'.xhtml' for k,v in self.docs.items()
                        if v['author']==a and 'note-'+k+'.xhtml' not in ordered]
            ordered += ['guide-'+a+'.xhtml'] + [file for file,_ in self.sheets[a]]
        included = set(ordered)
        ordered += [x for x in self.spine if x not in included]
        # The input index is organized by author. Source chunks remain at the end.
        nav_files = [x.split('#')[0] for x in etree.fromstring(
            self.digital['contents.xhtml'][0]).xpath('//*[local-name()="nav"]//@href')]
        assert sorted(nav_files, key=ordered.index) == nav_files
        assert len(ordered)==len(set(ordered))==len(self.spine)
        assert set(ordered)==set(self.spine)
        self.spine=ordered


    def validate(self):
        for path, targets in self.edges.items():
            for url in targets:
                dest, _, part = url.partition('#')
                assert dest in self.digital, (path, url)
                if part:
                    assert part in self.anchors[dest], (path, dest, part)
        reached = set()
        visit = ['contents.xhtml']
        while visit:
            k = visit.pop()
            if k in reached:
                continue
            reached.add(k)
            visit += [v.split("#")[0] for v in self.edges.get(k, ())]
        missing = set(self.spine)-reached-{'cover.xhtml'}
        assert not missing, sorted(missing)[:8]
        assert self.checks['subproofs'] == 4
        assert self.checks['claims'] == sum('formula' in c for c in self.cards.values())

    def package(self, dest):
        height = max(len(self.digital[k][0]) for k in self.spine)
        print(f"{len(self.digital)} resources, {height} bytes in largest section", dict(self.checks))
        ident = uuid.uuid5(uuid.NAMESPACE_URL,hashlib.sha256(
            b''.join(self.digital[k][0] for k in self.spine)).hexdigest())
        modified = time.strftime('%Y-%m-%dT%H:%M:%SZ',
                                time.gmtime(int(os.getenv('SOURCE_DATE_EPOCH', time.time()))))
        package = (XML+'<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="uid">'
                   '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">'
                   '<dc:title>'+TITLE+'</dc:title>'
                   '<dc:language>zh-Hans</dc:language>'
                   f'<dc:identifier id="uid">urn:uuid:{ident}</dc:identifier>'
                   '<dc:description>哲学著述与论证二十篇、逐条校记、原典出处、公式回译及 Lean 证明。</dc:description>'
                   f'<meta property="dcterms:modified">{modified}</meta>'
                   '</metadata><manifest>')
        names = {path:f'd{i}' for i,path in enumerate(self.digital)}
        for path, (_, mime, props) in self.digital.items():
            opt = f' properties="{props}"' if props else ''
            package += f'<item id="{names[path]}" href="{path}" media-type="{mime}"{opt}/>'
        package += '</manifest><spine>'
        package += ''.join(f'<itemref idref="{names[path]}"/>' for path in self.spine)
        package += '</spine></package>'
        container = (XML+'<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">'
                     '<rootfiles><rootfile full-path="book/package.opf" media-type="application/oebps-package+xml"/>'
                     '</rootfiles></container>')
        with ZipFile(dest, "w") as z:
            def put(k, data):
                entry = ZipInfo(k)
                entry.compress_type = ZIP_STORED if k == "mimetype" else ZIP_DEFLATED
                z.writestr(entry, data)
            put("mimetype", "application/epub+zip")
            put("META-INF/container.xml", container)
            put("book/package.opf", package)
            for path, item in self.digital.items():
                put('book/'+path, item[0])
        print(dest, dest.stat().st_size, "bytes")

    def build(self, dest, cover):
        self.add('style.css', STYLES, 'text/css')
        self.plan()
        self.article_pages()
        self.sheets_and_indices()
        self.logical_texts()
        self.points()
        self.sources()
        self.contents(cover)
        self.validate()
        self.package(dest)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--cover", type=Path)
    cli.add_argument("--input", type=Path,
                     default=Path(__file__).resolve().parents[1]/"systems"/"Reader.zip")
    args = cli.parse_args()
    if args.output.suffix.lower() != '.epub':
        cli.error("The output file must end in .epub")
    if args.cover and not args.cover.read_bytes().startswith(b"\xff\xd8\xff"):
        cli.error("Specify a JPEG cover")
    Book(read_book(args.input)).build(args.output, args.cover)


if __name__ == "__main__":
    main()
