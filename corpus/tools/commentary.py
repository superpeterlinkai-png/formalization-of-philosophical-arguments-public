"""Link the Chinese readings to the numbered entries, build their Markdown edition
and check the Tractatus and Begriffsschrift concordances. No network or Lean needed.

The JSONL files and the TSV of the Tractatus are edited sources. The record digest
guards against accidentally applying a review to a different printed proposition.
It gives no information about the adequacy of any philosophical interpretation.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import csv
import hashlib
import io
import json
import re
import sys
from urllib.parse import urlsplit

from check_corpus import ROOT, require
from logic_check import cases

HERE = ROOT / "notes"
CAT = ROOT.parent / "catalog"
BOOKS = {
    "01-KrV": ("Kant", "康德《纯粹理性批判》"),
    "02-KpV": ("Kant", "康德《实践理性批判》"),
    "03-KU": ("Kant", "康德《判断力批判》"),
    "04-PhG": ("Hegel", "黑格尔《精神现象学》"),
    "05-Enz": ("Hegel", "黑格尔《哲学科学全书》"),
    "06-GPR": ("Hegel", "黑格尔《法哲学原理》"),
    "07-WdL": ("Hegel", "黑格尔《逻辑学》"),
    "08-Frege": ("Frege", "弗雷格"),
    "09-Russell": ("Russell", "罗素"),
    "10-Wittgenstein": ("Wittgenstein", "维特根斯坦《逻辑哲学论》"),
    "11-Carnap": ("Carnap", "卡尔纳普"),
    "12-MacFarlane": ("MacFarlane", "麦克法兰"),
    "13-Brandom": ("Brandom", "布兰顿"),
    "14-Velleman": ("Velleman", "维勒曼"),
    "15-Weatherson": ("Weatherson", "韦瑟森"),
    "16-Aristotle": ("Aristotle", "亚里士多德"),
    "17-Descartes": ("Descartes", "笛卡尔"),
    "18-Spinoza": ("Spinoza", "斯宾诺莎"),
    "19-Leibniz": ("Leibniz", "莱布尼茨"),
    "20-Hume": ("Hume", "休谟"),
    "21-Husserl": ("Husserl", "胡塞尔"),
    "22-Marx": ("Marx", "马克思"),
}
KINDS = dict(析="概念与条件", 推="推论", 例="例证", 反="反例", 校="校读", 辅="辅助引理")
T21 = "https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content"
T22 = "https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf"
T33 = "https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf"
TG = "https://www.gutenberg.org/files/5740/5740-pdf.pdf"


def commentary_chapters():
    """The 4,737-entry commentary and its offline reader cover the books in BOOKS."""
    authors = {author for author, _ in BOOKS.values()}
    return sorted(p for p in (CAT / "chapters").glob("*.jsonl") if p.stem in authors)


def read_lines(path):
    with path.open(encoding="utf8") as f:
        yield from map(json.loads, f)


@lru_cache(None)
def entries():
    result = {}
    for j, (r, _) in enumerate(cases(), 1):
        author = r["readings"][0]["work"].split(" · ")[0]
        result[f"{j:04}"] = dict(name=r["name"], author=author, formula=r["formula"],
                                 case=r["case"], proofs=[(r["name"], r["file"], r["line"])])
    require(len(result) == 4391, "Base inventory")
    for path in commentary_chapters():
        for row in read_lines(path):
            key = row["id"]
            require(key not in result, key)
            ps = [(p["name"], p["source"].removeprefix("corpus/"), p["line"]) for p in row["proofs"]]
            result[key] = dict(name=",".join(p[0] for p in ps), author=path.stem, formula=row["formula"],
                               case=None, proofs=ps)
    require(len(result) == 4737, "Chapter inventory")
    return result


def seal(entry):
    return hashlib.sha256((entry["name"] + "\n" + entry["formula"]).encode()).hexdigest()


def address(book, key):
    return f"entries/{book}.md#{key.lower()}"


@lru_cache(None)
def groups():
    data = {}
    require({p.stem for p in (HERE / "readings").glob("*.jsonl")} == BOOKS.keys(), "Check books")
    for book in BOOKS:
        data[book] = list(read_lines(HERE / "readings" / (book + ".jsonl")))
    return data


@lru_cache(None)
def notes():
    idx = entries()
    result = {}
    for book, sections in groups().items():
        author, work = BOOKS[book]
        require(sections, book)
        for i, g in enumerate(sections, 1):
            require(set(g) == {"title", "source", "location", "words", "context", "items"}, book)
            require(all(g[k] for k in ["title", "location", "context", "items"]), str(g))
            src = g["source"]
            if src:
                u = urlsplit(src)
                require(u.scheme in {"http", "https"} and u.hostname and not re.search(r"[<>\s]", src), src)
            else:
                require(not g["words"] and all(r["kind"] == "辅" for r in g["items"]), g["title"])
            for item in g["items"]:
                k = item["id"]
                require(set(item) == {"id", "name", "record", "kind", "claim", "limit"}, str(item))
                require(k not in result and k in idx and item["kind"] in KINDS, k)
                require(item["claim"].strip() and item["limit"].strip(), k)
                r = idx[k]
                require(r["name"] == item["name"] and author == r["author"], k)
                require(item["record"] == seal(r), k + " changed. Recheck its formula and corresponding readings.")
                result[k] = dict(book=book, author=author, work=work, section=i, address=address(book, k),
                                 **{f: v for f, v in g.items() if f != "items"}, **item)
    require(result.keys() == idx.keys(), "Missing entries " + str(sorted(idx.keys() - result.keys())[:8]))
    return result


def facsimiles(r):
    a, b = int(r["1921"]), int(r["1922"])
    return [
        (f"1921 德 {a}", T21, a-184),
        (f"1922 德 {b}", T22, b+3), (f"1922 英 {b+1}", T22, b+4),
        (f"1933 德 {b}", T33, b+4), (f"1933 英 {b+1}", T33, b+5),
        ("重排德", TG, int(r["pdf_de"])), ("重排英", TG, int(r["pdf_en"])),
    ]


@lru_cache(None)
def tractatus():
    used, numbers, rows = set(), set(), []
    prev = (0, 0, 0, 0)
    with (HERE / "Tractatus.tsv").open(encoding="utf8", newline="") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            n = r["number"]
            require(re.fullmatch(r"[1-7](?:\.\d+)?", n) and n not in numbers and r["reading"], n)
            numbers.add(n)
            keys = r["proofs"].split(",") if r["proofs"] else []
            require(len(keys) == len(set(keys)) and used.isdisjoint(keys), n)
            used.update(keys)
            loc = tuple(int(r[x]) for x in ["1921", "1922", "pdf_de", "pdf_en"])
            require(all(a <= b for a, b in zip(prev, loc)) and loc[1] % 2 == 0, n)
            prev = loc
            links = [(label, f"{src}#page={page}") for label, src, page in facsimiles(r)]
            rows.append(dict(number=n, anchor=n.replace(".", ""), claim=r["reading"], links=links, items=keys))
    require(len(rows) == len({r["anchor"] for r in rows}) == 526 and
            [r["number"] for r in rows if "." not in r["number"]] == list("1234567") and
            used == {k for k, v in notes().items() if v["author"] == "Wittgenstein"}, "Tractatus coverage")
    return rows


def tract_page():
    parts = ["# 《逻辑哲学论》逐号释读", "", "[印本与用字](Tractatus.md) · [维特根斯坦](../systems/Wittgenstein.md) · "
             "[回译及模型的条件](entries/10-Wittgenstein.md) · [表格](Tractatus.tsv)", "",
             " · ".join(f"[{n}](#{n})" for n in range(1, 8)), "",
             "小数点和末位零照原标题号保留。中文各则是编者的释读，印本链接标起页。"
             "各号下的四位数可接读相应的逻辑重构。德英两面有时相异，须按印本分别查阅。", ""]
    for r in tractatus():
        links = [f"[{label}](<{url}>)" for label, url in r["links"]]
        parts.extend(["### " + r["number"], "", r["claim"], "", " · ".join(links), ""])
        if r["items"]:
            parts.extend(["重构　" + " · ".join(f"[{k}]({notes()[k]['address']})" for k in r["items"]), ""])
    return "\n".join(parts)


def crosswalk():
    names = {r["name"]: k for k, r in entries().items()}
    result = {}
    for r in read_lines(HERE / "Replay.jsonl"):
        n = r["number"]
        result[names[r["name"]]] = f"[初版式 {n}](../Replay-lines.md#n{n})"
    require(len(result) == 133, "Check 1879 formulae")
    for r in tractatus():
        for k in r["items"]:
            result[k] = f"[原书 {r['number']}](../Tractatus-lines.md#{r['anchor']})"
    return result


def md(s):
    """Treat the edited text as text, including math and comparison signs."""
    return re.sub(r"([\\*_`\[\]<>])", r"\\\1", s)


def book_pages():
    from companion import pointers
    checks = pointers()
    cross = crosswalk()
    for book, sections in groups().items():
        author, title = BOOKS[book]
        parts = [f"# {title}　逐条核读", "", f"[著述与体系](../../systems/{author}.md) · "
                 f"[总目](../README.md) · [数据](../readings/{book}.jsonl)", "",
                 "每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，"
                 "末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。"
                 "同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。", ""]
        for g in sections:
            src = f"[{md(g['location'])}](<{g['source']}>)" if g["source"] else md(g["location"])
            parts.extend(["## " + md(g["title"]), "", src, ""])
            if g["words"]:
                parts.extend(["> " + md(g["words"]), ""])
            parts.extend([md(g["context"]), ""])
            for item in g["items"]:
                key = item["id"]
                entry = entries()[key]
                case = entry["case"]
                links = [f"[`{name.split('.')[-1]}`](../../{path}#L{n})" for name, path, n in entry["proofs"]]
                if case:
                    links.append(f"[C{case:02}](../../READINGS.md#c{case:02})")
                if not key.isdigit():
                    links.append(f"[分章原文与回译](../../../catalog/texts/{author}.md#{key.lower()})")
                if key in cross:
                    links.append(cross[key])
                parts.extend(["### " + key, "", KINDS[item["kind"]] + "　" + " · ".join(links), "",
                              md(item["claim"]), "", "~~~text", entry["formula"], "~~~", "",
                              "**范围**　" + md(item["limit"]), ""])
                if key in checks:
                    parts.extend(["**相关校读证明**　" + " · ".join(checks[key]), ""])
        yield f"entries/{book}.md", "\n".join(parts)


def write_or_check(path, text, write):
    path = HERE / path
    if write:
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(text.encode())
    require(path.read_bytes() == text.encode(), f"Regenerate and review {path}")


def build(write=False):
    data = notes()
    out = io.StringIO(newline="")
    csvout = csv.writer(out, lineterminator="\n")
    keys = ("id", "book", "section", "title", "name", "kind", "location", "source", "address")
    csvout.writerow(keys)
    for k in sorted(data):
        csvout.writerow([data[k][key] for key in keys])
    write_or_check("index.csv", out.getvalue(), write)
    write_or_check("Tractatus-lines.md", tract_page(), write)
    for path, text in book_pages():
        write_or_check(path, text, write)
    require({p.stem for p in (HERE / "entries").glob("*.md")} == BOOKS.keys(), "Stale chapters")
    print(len(data), "entries,", sum(map(len, groups().values())), "groups,",
          len({v["author"] for v in data.values()}), "authors,", len(tractatus()), "Tractatus numbers")
    print(Counter(v["kind"] for v in data.values()))


if __name__ == "__main__":
    build("--write" in sys.argv)
