"""Check the second reading of changed translations against the earlier paired records.

Always distinguish a pairing of two judgments on one wording from the number
of different statements. A new wording stays unscored until it has a pair.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from check_corpus import ROOT, require
from companion import companion
from companion_review import supplementary, present
from reader_review import archive
from repeated_review import paired, reproduce, table, verdicts, detail
from retained_review import retained
from variants import readings
from revisions import revisions, current_key, check_reading

CHECKSUM = "f41fef75ca560d15f6e886f59a4f0cb1c94ac2bb27e2b666c6c455492ac9da2a"


def earlier():
    m = paired()
    m["retained"] = retained(m)
    m["supplement"] = supplementary()
    return m


def first_series(m):
    result = {k: q for v in ("after", "retained", "reading", "chapter", "supplement")
              for k, q in m[v].items()}
    require(len(result) == 6630, "Expected disjoint reading series")
    return result


def additional():
    for k, (formula, back, link, title, source) in present():
        yield k, (formula, back, link, source, companion()[k]["expanded"])
    for k, q in readings().items():
        yield k, (q["formula"], q["back"], q["address"], q["path"], q["expanded"])


def changed(r):
    return r["back"] != r["now"] or r.get("symbols") != r["legend"]


def refresh(q, first, extras):
    k = q["id"]
    if current_key(k) in extras:
        form, now, link, path, expanded = extras[current_key(k)]
        legend = expanded if expanded != form else None
        check_reading(k, q["formula"], form, current_key(k), q.get("symbols"), legend)
    else:
        r = first[k]
        form, now, link, path = r["formula"], r["now"], r["link"], r["source"]
        legend = r["legend"]
        require(q["formula"] == form, k)
    require(q["source"] == path, k)
    q.update(now=now, link=link, legend=legend)


def followup(series, dest=None):
    d = archive("followup", CHECKSUM)
    if dest:
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "READING.md").write_bytes(d["instructions"].encode())
    first = first_series(series)
    extras = dict(additional())
    rows = reproduce("Z", d["Z"], dest)
    scored = {r["id"]: r for r in rows}
    require(len(scored) == len(rows) == 609, "Follow-up series")
    for k, q in scored.items():
        refresh(q, first, extras)
        if k in first:
            old = first[k]
            require(q["formula"] == old["formula"] and
                    (q["back"] != old["back"] or q.get("symbols") != old.get("symbols")), k)
    counts = Counter(first[k]["version"] if k in first else "new" for k in scored)
    require(counts == dict(retained=201, after=1, reading=20, chapter=16, supplement=309, new=62), counts)
    return scored


def category(k, q):
    if k.startswith("Read."):
        return "著述与体系的逐项对读"
    if k.startswith("Recheck."):
        return "校读证明"
    if current_key(k) in readings():
        return "正文检验和分章附证"
    if q["version"] == "chapter":
        return "中国哲学三章"
    return "原有编号命题"


HEAD = ["| 所评材料 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |"]


def group_report(items, first):
    groups = defaultdict(dict)
    for k, q in items.items():
        groups[category(k, first.get(k, q))][k] = q
    return [*HEAD, f"| 合计 | {table(items)} |",
            *[f"| {label} | {table(rows)} |" for label, rows in sorted(groups.items())], ""]


def n_pairs(rows):
    return sum(verdicts(r) == "EE" for r in rows.values())


def report(series, fresh):
    first = first_series(series)
    older = {k: first[k] for k in fresh if k in first}
    later = {k: fresh[k] for k in older}
    full = dict(first, **fresh)
    flags = [q for q in full.values() if verdicts(q) != "EE"]
    revised = [q for q in full.values() if changed(q)]
    new = {k: q for k, q in fresh.items() if k not in first}
    reviewed = {current_key(k) for k in full}
    todo = {k: row for k, row in additional() if k not in reviewed}
    require(len(older) == 547 and len(new) == 62 and len(full) == 6692, "Series sizes")
    controls = series["control"]
    reject = sum(verdicts(q) == "DD" for q in controls.values())
    acquired = {k: q for k, q in later.items() if verdicts(q) == "EE" and verdicts(older[k]) != "EE"}
    lost = {k: q for k, q in later.items() if verdicts(q) != "EE" and verdicts(older[k]) == "EE"}
    both = n_pairs(full)
    old = n_pairs(older)
    newscore = n_pairs(later)
    lines = [
        "# 改过的句子重新读过以后", "",
        "[核对方法](SEMANTICS.md) · [编号命题](RETAINED_REVIEW.md) · [分章与逐项对读](REPEATED_REVIEW.md) · "
        "[校读证明](COMPANION_REVIEW.md) · [本轮题本与评语](data/followup_review.json) · "
        "[复算及重建题本](tools/followup_review.py)", "",
        "以下记录的是同一模型分两次读公式和中文的结果。两次都判相符，只说明评阅者同意那份回译。"
        "例如[维勒曼篇改写的命题](REVISIONS.md)曾有回译准确复述了公式，公式的条件却偏离了原书。"
        "这里保留旧题本上的判断。复核原书、公式和 Lean 须另查每项依据。", "",
        "## 同一条目只计一次", "",
        "表中每项取截至本轮最后一份有两次判读的题面。原有编号的 4,737 条，"
        "中国哲学三章的 157 条，十七篇的 548 条对读，校记中的 1,211 条证明，"
        "正文检验和莱布尼茨附证的 39 条，均按不同的命题编号或声明计数。"
        "一处材料可引出多项证明，不能用这个分母数原典段落。", "",
        f"合计 {len(full):,} 项，{both:,} 项两次都判中文和公式相符（{both/len(full):.2%}）。"
        f"有 {len(flags)} 项至少一次判有差异或存疑。之后另有 {len(revised)} 项的中文或符号说明发生过变化，"
        f"其中 {len(revisions())} 个位置已更换命题。{len(todo)} 项新增证明未收入这些题本。原来的判断只对应当时的题面。", "",
        *group_report(full, first),
        "## 哪些条目重新给了两份评语", "",
        "本轮共 609 项，各自交给两个分开的同模型会话，合用 12 个会话。题序、定义摘录、"
        "两个会话读到的句子和给出的理由都可以逐项核查。没有附上先前的判词、范围注、证明或原书。"
        "题面有变动的 547 项中，544 项改过回译，另 3 项只改了符号说明。"
        "这 547 项中有 298 项校读证明还并列给出 Lean 展开隐参后的同一命题。"
        "因题面所给的线索也会变动，前后差别不能全归于改写中文。", "",
        *HEAD, f"| 改前 | {table(older)} |", f"| 改后 | {table(later)} |",
        f"| 首次作成对判读 | {table(new)} |", f"| 本轮题本 | {table(fresh)} |", "",
        f"同样这 547 项，改前 {old} 项、改后 {newscore} 项两次都判相符。"
        f"其中 {len(acquired)} 项在改后才两次均判相符，{len(lost)} 项在改后有一次或两次未判相符。"
        "下面把每一项前后的两次判词并列计数。", "",
        "| 改前两次判词 | 改后均判一致 | 改后均判有差异 | 改后均存疑 | 改后异判 |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    def kind(q):
        v = verdicts(q)
        return v if v in ("EE", "DD", "UU") else "mixed"
    kinds = {"EE": "均判一致", "DD": "均判有差异", "UU": "均存疑", "mixed": "异判"}
    for code, caption in kinds.items():
        counts = Counter(kind(later[k]) for k, r in older.items() if kind(r) == code)
        lines.append("| " + caption + " | " + " | ".join(str(counts[s]) for s in kinds) + " |")
    lines += ["", "此外还保留对照题的独立结果。"
              f"把 35 道题的公式改成已有反例的式子，仍给原来的回译，{reject} 道两次均判有差异。"
              "这批改式未计入上表。一次评阅可以辨认出量词或否定的位置，也可能漏掉中文和公式共同省略的原典条件。"
              "两次判读使用同一模型和相同释义，原典上的解释应按所引版本和语境另行判断。", "",
              "## 仍有疑点或又改了文字的记录", "",
              "以下按题面保留两份理由。后续修改另列。", ""]
    listed = [q for k, q in sorted(full.items()) if verdicts(q) != "EE" or changed(q)]
    for q in listed:
        if q["id"] in revisions():
            continue
        lines.extend(detail(q))
    lines += ["## 更换命题的记录", "",
              "见[修订对照表](REVISIONS.md)。旧公式、旧回译与评语保存在原题本中。", ""]
    if not listed:
        lines.extend(["本轮结束时没有符合这一项的记录。", ""])
    if todo:
        lines.extend(["## 本轮题本之外的新增证明", ""])
        lines.extend(f"* [{k}]({row[2]})" for k, row in sorted(todo.items()))
    return "\n".join(lines).rstrip() + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packets", type=Path)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    series = earlier()
    fresh = followup(series, args.packets)
    data = report(series, fresh).encode()
    path = ROOT / "FOLLOWUP_REVIEW.md"
    if args.write:
        path.write_bytes(data)
    require(path.read_bytes() == data, "Rebuild FOLLOWUP_REVIEW.md after updating a reading")
    print("follow-up", table(fresh))
    print("last pairing by item", table({**first_series(series), **fresh}))


if __name__ == "__main__":
    main()
