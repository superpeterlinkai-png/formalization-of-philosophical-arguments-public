"""Crosswalk between the archived exercises and the current Lean readings."""
from functools import lru_cache
from hashlib import sha256
import json

from check_corpus import ROOT, require


@lru_cache(None)
def revisions():
    raw = (ROOT / "data/revisions.jsonl").read_bytes()
    require(sha256(raw).hexdigest() == "577e2760a18f9421d38869563aa9b33bb7dd0132e68c94960ac549d0539a3ea2", "Revision crosswalk")
    rows = list(map(json.loads, raw.splitlines()))
    indexed = {row["target"]: row for row in rows}
    require(len({row["current"] for row in rows}) == len(indexed) == len(rows), "Revision identifiers")
    return indexed


def current_key(key):
    return revisions()[key]["current"] if key in revisions() else key


def check_reading(key, old, new, name, symbols=None, expanded=None):
    """Check both versions. An archived judgment applies only to the first."""
    row = revisions().get(key)
    if row is None:
        require(old == new, key + " formula")
        require(symbols == expanded, key + " explicit type")
        return
    require(old != new and (old, new, name) == (row["prior"], row["formula"], row["name"]),
            key + " revised statement")
    if row["chapter"] == "variant":
        require((symbols or old, expanded or new) == (row["old_explicit"], row["explicit"]),
                key + " revised explicit signature")


def report():
    import argparse
    from commentary import entries, notes
    from variants import readings
    from numbered_review import numbered
    from followup_review import earlier, followup
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    variants = readings()
    original = {r["id"]: r for r in numbered()}
    later = followup(earlier())
    doc = ["# 从原文重读命题与证明", "",
           "[黑格尔篇](systems/Hegel.md) · [《精神现象学》第四章](https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-173) · "
           "[维勒曼篇](systems/Velleman.md) · [2015 年增订第二版](https://doi.org/10.11647/OBP.0086) · "
           "[版本记录](data/revisions.jsonl) · [判读方法](SEMANTICS.md)", "",
           "## 黑格尔《精神现象学》第四章", "",
           "第 175 段用满足离不开所取消的对象，说明欲望和对象都会再生。第 190 段说明主人的享用经过服役者的加工。"
           "第 191 段把主人和服役者的行动逐项写明，两条附证据此重写。第 194 段说，意识为自己的整个存在而恐惧。"
           "动摇的是它里面原来固定的一切，第 196 段由此区分一般的赋形和局部的技能。第 197 段的「对我们」限定了"
           "形式和自为存在的同一在何处得以把握。下表沿用通行段号和 GW 第九卷的页码。", "",
           "## 维勒曼《道德相对主义的基础》", "",
           "维勒曼在第 1 页问，多种道德能否各在当地有效。第 2–3 页说明，风习可以有共同的道德题材，"
           "人们却未必能对一项具体选择形成意见。第 74 页暂许读者已经理解当地各种做法。"
           "批评若诉诸当事人当时能采取的其他做法，便在当地生活的脉络中展开。"
           "第 76 页承认实践上的分歧，接着辨认许可判断中「对我们」的所指。", "",
           "旧版把实践分歧定义成对两项行动的相反排序，另用调换标签的算例评判作者。"
           "这给原书增加了条件。本次重写相关命题，另按第 49、69、73、77–80 页重读举止的解读、"
           "行动的发明、指路与搭建住处。本书两条附证改写了论题。下表所列页码按原书，PDF 序号加 13。", "",
           "## 对照表", "",
           "旧题本与判词原样保留。下列新式都须按新的前提和结论单独阅读，旧式上的一致判断不能移用。"
           "附证的原位置用于追溯版本。", "",
           "| 位置 | 原书 | 现行命题和回译 | Lean |",
           "| --- | --- | --- | --- |"]
    for k, row in revisions().items():
        n = row["current"]
        if row["chapter"] == "numbered":
            prior = original[k]
            r = entries()[k]
            q = notes()[k]
            link = "notes/" + q["address"]
            title = k
            formula = r["formula"]
            name, path, line = r["proofs"][0][:3]
        else:
            prior = later[k]
            r = variants[n]
            link, formula, name, path, line = (r[x] for x in ("address", "formula", "name", "path", "line"))
            title = "正文附证"
        require(name == row["name"] and formula == row["formula"] and prior["formula"] == row["prior"], k)
        slug = name.rsplit(".", 1)[-1]
        doc.append(f"| {title} | {row['locator']} | [{row['title']}]({link}) | [`{slug}`]({path}#L{line}) |")
    data = ("\n".join(doc) + "\n").encode()
    target = ROOT / "REVISIONS.md"
    if args.write:
        target.write_bytes(data)
    require(target.read_bytes() == data, "Rebuild REVISIONS.md")
    print(len(revisions()), "changes checked against both editions")


if __name__ == "__main__":
    report()
