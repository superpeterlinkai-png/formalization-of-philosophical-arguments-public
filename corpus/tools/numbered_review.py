"""Check and reconstruct the 25 fixed packets of numbered readings.

--packets DIR recreates the anonymous questions and definitions byte for byte.
--write rebuilds the concordance. Neither action changes a rating.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from check_corpus import ROOT, require
from revisions import check_reading
from commentary import BOOKS, entries, notes
from reader_review import archive, exercise, measures, original_review
from review_rounds import current, digest

NUMBERED_HASH = "32c94b8971d9d839dc493b32c8a4dcf4ca0b8191832a6d649214b0a85d5f740c"


def numbered(dest=None):
    data = archive("numbered", NUMBERED_HASH)
    require(set(data["packets"]) == {f"G{i:02}" for i in range(1, 26)}, "25 numbered packets")
    rows = exercise(data, True, dest)
    targets = entries()
    readings = notes()
    require(len(rows) == len(targets) == 4737, "Numbered propositions")
    require({r["id"] for r in rows} == targets.keys() == readings.keys(), "Missing numbered review")
    for row in rows:
        k = row["id"]
        require(len(row["reviews"]) == 1 and row["book"] == readings[k]["book"], k)
        require(row["source"] == targets[k]["proofs"][0][1], k)
        require(row["definitions"] == digest("glossary", row["source"])[:7], k)
        check_reading(k, row["formula"], targets[k]["formula"], targets[k]["name"])
    return rows


def report(rows):
    by_book = defaultdict(list)
    for row in rows:
        by_book[row["book"]].append(row)
    doc = ["# 4,737 条编号命题的公式与中文回译", "",
           "[逐条核读](notes/README.md) · [读本 548 项](READER_REVIEW.md) · [各轮说明](SEMANTICS.md) · "
           "[全部原评语、题目和定义摘录](data/numbered_review.json) · [重建题本](tools/numbered_review.py)", "",
           "原有 4,391 条和七章 346 条各呈现一次，分给 25 个同模型 AI 会话。各组内次序打乱。"
           "每题只给临时题号、符号式、中文回译及定义摘录的索引。会话可读对应的定义，"
           "看不到原段、段落解读、范围说明、证明过程或其他会话的评语。", "",
           "保留同义的意译。若量词、条件、指代、数值或推论方向的差别会改变判断，记有差异。"
           "仅凭所给材料无法决定的记存疑。本轮未混入刻意改写的题。"
           "同一模型在写作和评阅时可能沿用同一误读，尤其是定义本身已经体现某种解释时。", ""]
    doc += measures(rows)
    doc += ["", "## 逐书统计", "",
            "末列只计评阅后中文回译有变动的条目，包含顺读相邻条目时补明的前提。"
            "款目下的语境、范围注、原典定位或其他文字的变化另见正文。各项保留评阅时的判词。", "",
            "| 核读页 | 条目 | 一致 | 有差异 | 存疑 | 回译有改动 |",
            "| --- | ---: | ---: | ---: | ---: | ---: |"]
    changed = 0
    for book, (_, label) in BOOKS.items():
        part = by_book[book]
        result = Counter(r["reviews"][0]["verdict"] for r in part)
        revised = sum(r["back"] != current(r["id"])[1] for r in part)
        changed += revised
        doc.append(f"| [{label}](notes/entries/{book}.md) | {len(part)} | {result['E']} | "
                   f"{result['D']} | {result['U']} | {revised} |")
    doc += ["", f"与评阅当时相比，现有 {changed:,} 条回译改过。另见[命题修订](REVISIONS.md)，相关旧评语只适用于旧命题。", "",
            "## 有差异与存疑的各条", "",
            "例见 [2540](notes/entries/09-Russell.md#2540)。罗素把二和四移到无穷列末尾。"
            "书中从一开始计数，Lean 的下标从零开始。删去的两个下标是一和三。"
            "当时这层约定只在范围注里，现行回译直接给出下标。"
            "这种读法上的迟疑与漏写严格全序等数学条件可逐条区分。", "",
            "下列链接通往段落、范围与 Lean。原评语逐字保留，有些评语的判断须结合原段重看。"
            "命题与回译的评阅结果不能用来计算原典解释的准确率。", ""]
    for book, (_, label) in BOOKS.items():
        flagged = [r for r in by_book[book] if r["reviews"][0]["verdict"] != "E"]
        if not flagged:
            continue
        doc += [f"## {label}", ""]
        for row in sorted(flagged, key=lambda r: r["id"]):
            _, now, url, _, _ = current(row["id"])
            doc += original_review(row, now, url)
    return "\n".join(doc)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packets", type=Path)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    rows = numbered(args.packets)
    text = report(rows).encode()
    out = ROOT / "NUMBERED_REVIEW.md"
    if args.write:
        out.write_bytes(text)
    require(out.read_bytes() == text, "Rebuild NUMBERED_REVIEW.md after checking the readings")
    print("\n".join(measures(rows)))


if __name__ == "__main__":
    main()
