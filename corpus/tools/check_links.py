"""Check Markdown links against this checkout, without a network connection.

Run from corpus with python3 -B tools/check_links.py. An optional --report PATH
writes a Markdown list of repairs. Relative paths and the project's GitHub main
links are local. Historical commit links belong to a different edition.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from html import unescape
from pathlib import Path
import re
import unicodedata
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[2]
REPO = "/superpeterlinkai-png/formalization-of-philosophical-arguments-public/"
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
HEADING = re.compile(r"^ {0,3}#{1,6}(?:[ \t]+(.*)|$)")
CODE = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)")
# Inline Markdown links in the documents, including a bracket inside the
# label and balanced parentheses in paths. Angle brackets can enclose spaces.
LINK = re.compile(r"""(?<!\\)\[(?P<label>(?:\\.|[^\[\]\\]|\[[^\[\]]*\])*)\]\(\s*
                     (?:<(?P<angle>[^<>]*)>|(?P<bare>(?:\\.|[^\s()\\]|\([^()\s]*\))*))
                     (?:\s+(?:"[^"]*"|'[^']*'|\([^)]*\)))?\s*\)""", re.X)
LINE = re.compile(r"L(\d+)(?:-L?(\d+))?")
IDENT = r"[a-zA-Z_][\w']*"
DECL = re.compile(rf"^(?:(?:private|noncomputable|unsafe|protected)\s+)*"
                  rf"(?:theorem|lemma|def|abbrev|inductive|structure|class|namespace|opaque)\s+"
                  rf"((?:{IDENT}\.)*{IDENT})\b")
FIELD = re.compile(rf"^\s+({IDENT})\s*:")
ENTRY = re.compile(r"(?:[A-Z]{3}-\d{3}|C\d\d|\d{4})")


def slug(title):
    """Heading text, with visible inline labels and GitHub-style punctuation."""
    title = LINK.sub(r"\g<label>", title)
    title = unescape(re.sub(r"</?[a-zA-Z][^>]*>", "", title))
    title = re.sub(r"(?<!\w)_{1,2}([^\n]+?)_{1,2}(?!\w)", r"\1", title)
    return "".join(c for c in title.strip().lower()
                   if c in " -_" or unicodedata.category(c)[0] in "LMN").replace(" ", "-")


@lru_cache(None)
def lines(path):
    return path.read_text(encoding="utf-8-sig").splitlines()


def rows(path):
    fence = ""
    for n, row in enumerate(lines(path), 1):
        if fence:
            if re.fullmatch(r" {0,3}" + fence[0] + "{" + str(len(fence)) + r",}[ \t]*", row):
                fence = ""
            continue
        start = FENCE.match(row)
        if start:
            fence = start[1]
            continue
        yield n, row


@lru_cache(None)
def anchors(path):
    result = {}
    for n, row in rows(path):
        h = HEADING.match(row)
        if h:
            title = re.sub(r"[ \t]+#+[ \t]*$", "", h[1] or "").strip()
            base = key = slug(title)
            suffix = 0
            while key in result:
                suffix += 1
                key = f"{base}-{suffix}"
            result[key] = (title, n)
        for key in re.findall(r"""<a\b[^>]*\b(?:name|id)=["']([^"']+)["']""", row, re.I):
            result[key] = (key, n)
    return result


def links(row):
    # Mask code span punctuation, preserving offsets for [`declaration`](...).
    masked = CODE.sub(lambda m: "x" * len(m[0]), row)
    for match in LINK.finditer(masked):
        label = row[slice(*match.span("label"))]
        key = "angle" if match["angle"] is not None else "bare"
        url = row[slice(*match.span(key))]
        yield label, unescape(re.sub(r"\\([\\()])", r"\1", url))


@lru_cache(None)
def local(base, part):
    path = (base / part).resolve()
    if not path.is_relative_to(ROOT):
        raise ValueError("链接越出仓库目录")
    return path


def destination(source, url):
    u = urlsplit(url)
    base, part = source.parent, unquote(u.path)
    if u.scheme or u.netloc:
        if not part.startswith(REPO):
            return None
        if u.hostname == "github.com":
            match = re.fullmatch(r"(?:blob|tree|raw)/main/(.*)", part[len(REPO):])
        elif u.hostname == "raw.githubusercontent.com":
            match = re.fullmatch(r"(?:refs/heads/)?main/(.*)", part[len(REPO):])
        else:
            return None
        if not match:
            return None
        base, part = ROOT, match[1]
    elif part.startswith("/"):
        base, part = ROOT, part.lstrip("/")
    return (local(base, part) if part else source), unquote(u.fragment)


def lean_name(row):
    match = DECL.match(row) or FIELD.match(row)
    return match[1].split(".")[-1] if match else None


@lru_cache(None)
def declarations(path):
    index = defaultdict(list)
    for n, row in enumerate(lines(path), 1):
        name = lean_name(row)
        if name:
            index[name].append(n)
    return index


def expected_name(label, path):
    name = label.split(" · ")[-1].strip("` ").split(".")[-1]
    if re.fullmatch(IDENT, name) and name not in {path.stem, "Lean", "Proof", "proof"}:
        return name
    named = re.search(rf"§({IDENT})$|^({IDENT})、", label)
    if named:
        return named[1] or named[2]


def verify(path, fragment, label, heading, counts):
    if not fragment:
        return
    loc = LINE.fullmatch(fragment)
    if loc:
        counts["line"] += 1
        start = int(loc[1])
        end = int(loc[2] or loc[1])
        if not path.is_file() or not 1 <= start <= end <= len(lines(path)):
            return "行号越界或顺序有误"
        row = lines(path)[start-1]
        printed = re.fullmatch(r"(?:正文|Lean) 第? *(\d+) *行", label.replace("正文第", "正文 第"))
        if printed and int(printed[1]) != start:
            return "标明的行号与链接不同"
        if path.suffix == ".lean":
            counts["lean"] += 1
            name = heading if printed and label.startswith("Lean") else expected_name(label, path)
            if name:
                counts["named"] += 1
                name = name.split(".")[-1]
                if lean_name(row) != name:
                    found = declarations(path).get(name, [])
                    suggestion = "、".join(f"#L{n}" for n in found)
                    hint = "，可改至 " + suggestion if found else ""
                    return f"所指为 {lean_name(row) or '非声明行'}，应为 {name}{hint}"
        if not row.strip():
            return "首行为空"
        if path.suffix == ".lean" and not loc[2] and re.match(r"^\s+(?:·|exact |have )", row):
            return "落在证明中间，核查预期的声明或步骤"
    elif path.suffix == ".md":
        counts["heading"] += 1
        heads = anchors(path)
        if fragment not in heads:
            guess = slug(fragment)
            hint = f"，可改至 #{guess}" if guess in heads else ""
            return "题头或显式锚点不存在" + hint
        title, n = heads[fragment]
        # Even a valid slug can identify the wrong decimal or edition entry.
        printed = label.removeprefix("原书 ")
        numbered = path.name == "Tractatus-lines.md" and re.fullmatch(r"\d(?:\.\d+)?", printed)
        if (numbered or ENTRY.fullmatch(printed)) and title != printed:
            return f"标号与目标题头「{title}」不同（第 {n} 行）"
    elif path.suffix == ".lean":
        return "Lean 行号格式有误"


def inspect():
    counts = Counter()
    missing = defaultdict(list)
    issues = []
    for source in sorted(ROOT.rglob("*.md")):
        src = source.relative_to(ROOT)
        if any(part.startswith(".") for part in src.parts):
            continue
        counts["files"] += 1
        heading = ""
        for n, row in rows(source):
            if row.startswith("### "):
                heading = row[4:].strip()
            if "](" not in row:
                continue
            here = f"{src}:{n}"
            pair = {}
            for label, url in links(row):
                try:
                    dest = destination(source, url)
                except ValueError as error:
                    issues.append((here, label, url, str(error)))
                    continue
                if dest is None:
                    continue
                counts["links"] += 1
                path, fragment = dest
                target = path.relative_to(ROOT).as_posix()
                if not path.exists():
                    missing[target].append(here)
                    continue
                problem = verify(path, fragment, label, heading, counts)
                if problem:
                    issues.append((here, label, target + "#" + fragment, problem))
                elif src.parent.as_posix() == "corpus/systems/parallel" and LINE.fullmatch(fragment):
                    pair[path.suffix] = dest
            if ".md" in pair and ".lean" in pair:
                counts["pairs"] += 1
                article, line = pair[".md"]
                paragraph = lines(article)[int(line[1:])-1]
                if not any(destination(article, url) == pair[".lean"] for _, url in links(paragraph)):
                    issues.append((here, heading, f"{article.name}#{line}", "正文这一行未链接到本条 Lean 声明"))
    return counts, missing, issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    counts, missing, issues = inspect()
    errors = len(issues) + sum(map(len, missing.values()))
    summary = (f"{counts['files']} files, {counts['links']} local links, "
               f"{counts['heading']} heading anchors, {counts['line']} line anchors "
               f"({counts['lean']} Lean, {counts['named']} named), "
               f"{counts['pairs']} article/proof pairs, {errors} issues")
    result = ["# 库内链接复核", "", summary, "",
              "检查 Markdown 正文中相对链接和本项目 GitHub main 链接。历史版本及外站网址不在本次范围内。", ""]
    for path, sources in sorted(missing.items()):
        result += [f"## 文件缺失　`{path}`（{len(sources)} 处）", ""]
        result.extend(f"- `{source}`" for source in sources)
        result.append("")
    if issues:
        result.extend(["## 行号、标题及对应关系", ""])
        for here, label, target, problem in issues:
            result.append(f"- `{here}`　{label} → `{target}`　{problem}")
    print(summary)
    if args.report:
        args.report.write_text("\n".join(result) + "\n", encoding="utf-8")
    elif errors:
        print("\n".join(result[6:]))
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
