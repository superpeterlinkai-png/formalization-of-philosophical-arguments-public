"""Match pairs in C to exact supplementary Lean declarations and the current readings."""
import argparse
from collections import defaultdict
from pathlib import Path

from check_corpus import ROOT, require
from companion import sheets
from revisions import current_key, check_reading, revisions
from reader_review import archive
from repeated_review import reproduce, table, verdicts, detail

CHECKSUM = "a30eff721e0231b6137b7cc21e72cbd7d264b479636bd7e73d7e42c8373794ae"


def present():
    for doc, title, stem, proofs in sheets():
        for i, item in enumerate(proofs, 1):
            yield item["name"], (item["formula"], item["back"], f"notes/companion/{stem}.md#s{i}",
                                 title, "notes/" + item["file"])


def supplementary(dest=None):
    d = archive("companion", CHECKSUM)
    if dest:
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "READING.md").write_bytes(d["instructions"].encode())
    rows = reproduce("C", d["C"], dest)
    lookup = {r["id"]: r for r in rows}
    fresh = dict(present())
    require(len(lookup) == len(rows) == 1188 and {current_key(k) for k in lookup} <= fresh.keys(), "Supplementary series")
    for k, r in lookup.items():
        f, b, url, title, path = fresh[current_key(k)]
        require(r["source"] == path, k)
        check_reading(k, r["formula"], f, current_key(k))
        r.update(now=b, link=url, title=title, legend=None)
    return lookup


def report(rows):
    mixed = sum(len(set(verdicts(r))) > 1 for r in rows.values())
    changes = sum(r["back"] != r["now"] for r in rows.values())
    flags = sum(verdicts(r) != "EE" for r in rows.values())
    same = sum(verdicts(r) == "EE" for r in rows.values())
    old = sum(verdicts(r) != "EE" and r["back"] == r["now"] for r in rows.values())
    by_module = defaultdict(dict)
    for k, r in rows.items():
        by_module[Path(r["source"]).stem][k] = r
    lines = [
        "# 校读证明的两轮回译复核", "",
        "[校记及其证明](notes/COMPANION.md) · [完整题面和两份评语](data/companion_review.json) · "
        "[重建题本](tools/companion_review.py) · [编号命题另计](RETAINED_REVIEW.md)", "",
        "《法哲学原理》的[争执与裁决](notes/companion/GPR.md#s9)一条列出几个条件。未达协议而有裁决就须经战争，"
        "各桩都未达成协议，至少有一桩已有裁决。由此可以把有裁决和经战争落在同一桩上。"
        "原回译末句只说有一桩诉诸战争，丢掉了两项的联系。"
        "至于黑格尔说的国家之间的争执本身，还要回看[§334 的条件](notes/entries/06-GPR.md#1411)。", "",
        "首批 1,188 项各给两个分开的同模型会话，共 20 个会话，每个会话只读一组。"
        "题面给出回译、Lean 报告的命题类型和定义摘录索引，不附原书、证明过程和范围注。"
        "同一段文字有时引出多项辅助计算或条件检验。某些公式给出的内容很具体，"
        "只说它有何用处或指出该看书中哪一页，仍然可能漏掉公式的一部分。", "",
        f"最初的回译中，{same:,} 项（{same/len(rows):.1%}）两次均判与公式相符。"
        f"{flags} 项至少一次有差异或存疑，其中 {mixed} 项的两份判词不同。"
        f"目前有 {changes} 项的中文与当时不同，在曾有疑点的条目中有 {old} 项仍沿用旧句。"
        "下表按原来所评的句子计数，另列现行文字变动的项数。两次都评为有差异或都存疑也算同判。"
        "后增的证明未放进旧题本。", "",
        "| 所评材料 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 | 后来改过 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        f"| 全部 | {table(rows)} | {changes} |",
    ]
    for doc, title, stem, proofs in sheets():
        batch = by_module.get(stem)
        if batch:
            c = sum(r["now"] != r["back"] for r in batch.values())
            lines.append(f"| [{title}](notes/{doc}.md) · [{stem}](notes/companion/{stem}.md) | {table(batch)} | {c} |")
    lines.extend(["", "## 逐项判读", "",
                  "下列条目至少一次有差异、存疑，或后来曾改过。其余各条的两份理由在完整记录中。", ""])
    for stem, batch in sorted(by_module.items()):
        items = [item for item in batch.values() if verdicts(item) != "EE" or item["back"] != item["now"]]
        if items:
            lines.extend(["### " + stem, ""])
        for item in items:
            if item["id"] in revisions():
                lines.extend([f"原题 `{item['id']}` 的命题已更换。见[对照表](REVISIONS.md)。", ""])
            else:
                lines.extend(detail(item))
    return "\n".join(lines).rstrip() + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packets", type=Path)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    rows = supplementary(args.packets)
    data = report(rows).encode()
    path = ROOT / "COMPANION_REVIEW.md"
    if args.write:
        path.write_bytes(data)
    require(path.read_bytes() == data, "Rebuild COMPANION_REVIEW.md after updating a reading")
    print("supplement", table(rows))


if __name__ == "__main__":
    main()
