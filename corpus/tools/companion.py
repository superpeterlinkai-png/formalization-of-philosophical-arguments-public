"""Chinese readings of supplementary propositions, indexed by their full Lean names.

Read the 4-digit references with their source annotations. The separate file
covers the remaining notes. No code tries to infer prose from a Lean expression.
"""
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import csv
import json
import re

from check_corpus import ROOT, require, declarations
from commentary import read_lines, notes

DIR = ROOT / "notes"
TYPES = DIR / "types.jsonl"
OTHER = DIR / "supplements.jsonl"


def command(names):
    return ('\nset_option pp.funBinderTypes true\nset_option pp.piBinderTypes true\n' +
            ''.join(f"#check @{n}\n" for n in names) +
            '#eval IO.println "EXPLICIT FORMS"\nset_option pp.explicit true\n' +
            ''.join(f"#check @{n}\n" for n in names))


def signatures(names, log):
    normal, marker, full = log.partition("EXPLICIT FORMS")
    require(marker, "Missing expanded Lean output")
    forms, expanded = parse_types(names, normal), parse_types(names, full)
    return {n: dict(formula=forms[n], expanded=expanded[n]) for n in names}


def parse_types(names, log):
    # Separate the form of the proposition from the emitted name and its @ prefix.
    decls = re.split(r"^@?([\w.']+)\s*:\s*", log, flags=re.M)
    require(not decls[0].strip() and names == decls[1::2], "Supplementary Lean signatures " + names[0])
    return {name: " ".join(value.split()) for name, value in zip(names, decls[2::2])}


def verify_types(printed, write):
    raw = "".join(json.dumps(dict(name=n, **printed[n]), ensure_ascii=False) + "\n"
                  for n in sorted(printed)).encode()
    if write:
        TYPES.write_bytes(raw)
    require(TYPES.read_bytes() == raw, "Supplementary signatures changed")
    companion.cache_clear()
    require(companion().keys() == printed.keys(), "Missing or surplus supplementary readings")


def keyed(path, fields):
    result = {}
    for row in read_lines(path):
        k = row["name"]
        require(k not in result and set(row) == fields and
                all(isinstance(v, str) and v.strip() and "\n" not in v for v in row.values()),
                "Check " + path.name + " at " + k)
        result[k] = row
    return result


@lru_cache(None)
def companion():
    types = keyed(TYPES, {"name", "formula", "expanded"})
    separate = keyed(OTHER, {"name", "back", "limit"})
    result = {}
    numbered = notes()
    with (DIR / "axioms.csv").open(encoding="utf8") as f:
        inventory = list(csv.DictReader(f))
    grouped = defaultdict(list)
    for row in inventory:
        grouped[row["file"]].append(row)
    for filename, rows in grouped.items():
        path = DIR / filename
        source = path.read_text(encoding="utf8").splitlines()
        positions = [j for j, l in enumerate(source, 1) if l.startswith(("theorem ", "lemma "))]
        require(len(positions) == len(rows) and list(declarations(path)) == [r["theorem"] for r in rows],
                filename + " companion inventory")
        markers = {j for j, l in enumerate(source, 1) if l.startswith("-- @")}
        for n, row in zip(positions, rows):
            k = row["theorem"]
            require(k not in result and k.endswith("." + source[n-1].split()[1]), k)
            entry = ""
            if n - 1 in markers:
                markers.remove(n - 1)
                m = re.fullmatch(r"-- @(\d+) ([^|]+)\|([^|]+)", source[n-2])
                require(m and k not in separate, k + " in-source reading")
                entry = m[1].zfill(4)
                require(entry in numbered, k + " numbered reference")
                back, limit = m[2].strip(), m[3].strip()
            else:
                require(k in separate, "Write a reading for " + k)
                texts = separate.pop(k)
                back, limit = texts["back"], texts["limit"]
            require(k in types and back and limit, "Supplementary formula or text " + k)
            result[k] = dict(name=k, file=filename, line=n, formula=types[k]["formula"], expanded=types.pop(k)["expanded"],
                             entry=entry, back=back, limit=limit)
        require(not markers, "Misplaced annotation in " + filename)
    require(not types and not separate, "Extra readings or types in companion series")
    return result


def sheets():
    """Match declaration order to stable local anchors, without guessing a passage."""
    from study_notes import ESSAYS
    from commentary import md
    modules = defaultdict(list)
    for r in companion().values():
        modules[Path(r["file"]).stem].append(r)
    used = set()
    for collection in ESSAYS.values():
        for doc, stems in collection.items():
            title = (DIR / (doc + ".md")).read_text(encoding="utf8").splitlines()[0].lstrip("# ")
            for stem in stems.split():
                if stem == "Replay":
                    continue  # reconstructs the numbered items in its own table
                require(stem in modules and stem not in used, stem + " companion module")
                used.add(stem)
                yield doc, md(title), stem, modules[stem]
    require(used == modules.keys(), "Unmatched supplementary module")


def pointers():
    out = defaultdict(list)
    for _, _, stem, rows in sheets():
        for i, r in enumerate(rows, 1):
            if r["entry"]:
                label = r["name"].removeprefix("Recheck.")
                out[r["entry"]].append(f"[{label}](../companion/{stem}.md#s{i})")
    return out


def check_sheets(write=False):
    from commentary import md, write_or_check
    items = companion()
    linked = sum(bool(r["entry"]) for r in items.values())
    extra = len(items) - linked
    front = ["# 校读证明逐条读法", "",
             "[逐条核读与版本校记](README.md) · [Lean 输出](types.jsonl) · [公理依赖](axioms.csv)", "",
             "维勒曼写医生和护士时，先给出说手术室就送去手术室的情形。"
             "医生若改说化验室，护士也会照办，还须另有根据。"
             "[两种可能的反应](companion/VellemanStudy.md#s3)把已知的安排保持不变，"
             "只在化验室这一项给出两个答案。"
             "可回到[预告与传记的原段](VellemanStudy.md)查看作者的条件与校读所添的条件。", "",
             f"共 {len(items):,} 项。{linked:,} 项在 Lean 源文件中注明所补的原编号，"
             f"其余 {extra:,} 项由校记的论证引出。"
             "每页依声明顺序列出中文回译、适用条件和 Lean 读出的命题。"
             "同一原段可能需要多次计算、引理或反例，计数按证明声明。", "",
             "公式取自 Lean 4.8.0 的 `#check @定理名`。花括号标出可由 Lean 补出的参数。"
             "默认印法还会隐藏可以推知的实参。"
             "例如[测量比的两个关系](companion/Ratios.md#s13)，展开后可见它们都取自然数作载体。"
             "可在各式下方展开同一声明开启 `pp.explicit` 后的读数，"
             "其中还可见相等关系两边的类型和运算使用的实例。"
             "出现 ⋯ 时，Lean 略写了证明项，可再查声明。"
             "模型里的例子、试改和必要条件都依各篇交代的取法来读。", "",
             "| 校记与原典位置 | 回译、公式与 Lean 证明 | 条数 | 关联编号的条数 |",
             "| --- | --- | ---: | ---: |"]
    expected = set()
    for doc, title, stem, rows in sheets():
        path = f"companion/{stem}.md"
        expected.add(DIR / path)
        count = sum(bool(r["entry"]) for r in rows)
        front.append(f"| [{title}]({doc}.md) | [{stem}]({path}) | {len(rows)} | {count} |")
        page = ["# " + title + "　·　" + stem, "",
                f"[校记与原典位置](../{doc}.md) · [逐条读法总目](../COMPANION.md) · "
                f"[源文件](../{rows[0]['file']})", ""]
        for i, r in enumerate(rows, 1):
            k = r["entry"]
            addr = f"[Lean 声明与证明](../{r['file']}#L{r['line']})"
            if k:
                addr += f" · [原条 {k}](../{notes()[k]['address']})"
            page.extend([f"## S{i}", "", "`" + r["name"] + "`　" + addr, "",
                         md(r["back"]), "", "**范围**　" + md(r["limit"]), "",
                         "~~~text", r["formula"], "~~~", ""])
            if r["expanded"] != r["formula"]:
                page.extend(["<details><summary>显示 Lean 隐含的参数与实例</summary>", "",
                             "~~~text", r["expanded"], "~~~", "", "</details>", ""])
            if "⋯" in r["formula"]:
                page.extend(["⋯ 为 Lean 略写的证明项，展开见源文件。", ""])
        write_or_check(path, "\n".join(page), write)
    write_or_check("COMPANION.md", "\n".join(front)+"\n", write)
    require(expected == set((DIR / "companion").glob("*.md")), "Unexpected supplementary page")
    print(len(expected), "reading sheets,", linked, "with numbered sources,", extra, "with direct readings")
