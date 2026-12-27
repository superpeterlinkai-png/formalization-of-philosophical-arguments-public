"""Join R and N by the frozen IDs of the earlier numbered exercise."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path

from check_corpus import ROOT, require
from revisions import check_reading, revisions
from commentary import entries
from commentary import BOOKS, notes
from numbered_review import NUMBERED_HASH
from reader_review import archive
from repeated_review import paired, reproduce, table, verdicts, detail
from review_rounds import current

CHECKSUM = "c97877a6fb556f2f91b482d89b0394c423d5213d241673f8804222d5a2061a7f"


def retained(previous, dest=None):
    d = archive("retained", CHECKSUM)
    if dest:
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "READING.md").write_bytes(d["instructions"].encode())
    rows = reproduce("N", d["N"], dest)
    before = previous["before"]
    early = {r["id"]: r for r in archive("numbered", NUMBERED_HASH)["items"]}
    lookup = {r["id"]: r for r in rows}
    require(len(lookup) == len(rows) == 4487 and lookup.keys() == early.keys() - before.keys(), "N stratum")
    require(len(early) == 4737, "Numbered baseline")
    for k, r in {**lookup, **before}.items():
        old = early[k]
        f, b, url, _, p = current(k)
        require(old["formula"] == r["formula"] and r["back"] == old["back"], k)
        check_reading(k, r["formula"], f, entries()[k]["name"])
        require(old["source"] == r["source"] == p, k)
        r.update(now=b, link=url, legend=r.get("legend", r.get("symbols")),
                 early=old["reviews"][0]["verdict"])
    return lookup


def by_book(rows):
    result = defaultdict(dict)
    for k, item in rows.items():
        result[notes()[k]["book"]][k] = item
    require(result.keys() == BOOKS.keys(), "Reading volumes")
    return result


def report(previous, fresh):
    old = {**fresh, **previous["before"]}
    midway = {**fresh, **previous["after"]}
    current_differences = sum(r["back"] != r["now"] for r in old.values())
    in_n = sum(r["back"] != r["now"] for r in fresh.values())
    changes = [k for k,r in old.items() if verdicts(r) != "EE"]
    flags = [k for k,r in fresh.items() if verdicts(r) != "EE"]
    mixed_in_n = sum(len(set(verdicts(r))) > 1 for r in fresh.values())
    stable_in_n = sum(r["back"] == r["now"] for r in fresh.values())
    lines = [
        "# 全部编号命题的回译复核", "",
        "[各卷原段与证明](notes/README.md) · [初读](NUMBERED_REVIEW.md) · "
        "[先前单列的 250 项](REPEATED_REVIEW.md) · [其余题面与评语](data/retained_review.json) · "
        "[重建题本](tools/retained_review.py)", "",
        "第 [4139](notes/entries/15-Weatherson.md#4139) 条的两次判词都说，公式把蓝句为真取作已定，中文却说年份已定。"
        "回到[韦瑟森第二章](https://brian.weatherson.org/kahis/interests.html)，"
        "蓝句说的就是阿金库尔战役发生在 1415 年。程序用第二个布尔值记这句话的真假。"
        "离开颜色与句子的配属，单看定义摘录，确实读不出那个年份。"
        "修订把颜色、语句和年份写在一起，仍保留原判词供查。", "",
        "## 同一版本下的两次判读", "",
        "以编号命题初读时保存的 4,737 条回译为准，每条重新交给两个分开的同模型会话。"
        "其中 250 条已在 R 组按旧稿和修订稿分别评过，此处先取旧稿。"
        "N 组另用 60 个会话补齐其余 4,487 条，分成两轮各 30 组，每次只读自己的一组。"
        "题面有临时题号、中文、公式、定义摘录索引，分章条目还可有符号说明。"
        "原典、范围注、证明、其他判词和原编号均未给出。"
        "同一模型可能反复作同样的省略或误读。", "",
        "两次都判语义一致，表示两次都认为这句中文和给定公式相合。"
        "两次同判还计入两次都判有差异或两次都存疑。初读的判词不计入这两项。", "",
        "| 范围 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
        "| 原回译全体 | " + table(old) + " |",
        "| 其中早先已单列的原回译 | " + table(previous["before"]) + " |",
        "| 其中其余原回译 | " + table(fresh) + " |",
        "| 只替换 250 项后的版本 | " + table(midway) + " |", "",
        "末行用这 250 项修订稿各自的两次判词替换旧稿的两次判词。其余项目沿用同一组读数。"
        "两版本之间改变了表述，评阅该项的会话也换过。", "",
        f"原回译有 {len(changes):,} 条至少一次判为有差异或存疑。"
        f"合看后来历次核读，现行回译有 {current_differences:,} 条与初读时不同。"
        "上表保留当时所读的字句及其判断。判词不能跟随文字的修改自动转为一致。"
        "这两列比例都不能回答原文有多少内容已形式化，或对原文的解释有多少可信。", "",
        "## 初读与再读", "",
        "初读只评一次。下表逐项连接初读和原回译的两次再读。"
        "E 为一致，D 为有差异，U 为难以判断。两字母依题组所属的前后半轮排列。", "",
        "| 初读 | 项数 | EE | ED | EU | DE | DD | DU | UE | UD | UU |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for code in "EDU":
        ctr = Counter(verdicts(r) for r in old.values() if r["early"] == code)
        lines.append(f"| {code} | {sum(ctr.values())} | " + " | ".join(str(ctr[x+y]) for x in "EDU" for y in "EDU") + " |")
    lines += ["", "## 分卷查核", "",
              "下表只用最初的文字。末列另计后来改过回译的条目。", "",
              "| 核读页 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 | 后来改过 |",
              "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    grouped = by_book(old)
    for book, (_, label) in BOOKS.items():
        part = grouped[book]
        edited = sum(r["back"] != r["now"] for r in part.values())
        lines.append(f"| [{label}](notes/entries/{book}.md) | {table(part)} | {edited} |")
    lines += ["", "## N 组两份评语和后来修订", "",
              f"这部分有 {len(flags)} 项至少一处存疑或有差异，其中 {mixed_in_n} 项判词有别。"
              f"修订涉及 {in_n} 项，另 {stable_in_n:,} 项沿用原回译。"
              "以下逐项列出有不同判断、存疑、两次都判有差异或后来改过回译的项目。"
              "R 组旧稿、改稿的完整评语另存于[配对记录](data/repeated_review.json)。", ""]
    for book, (_, label) in BOOKS.items():
        subset = [r for r in grouped[book].values() if r["id"] in fresh and
                  (verdicts(r) != "EE" or r["back"] != r["now"])]
        if subset:
            lines.extend(["### " + label, ""])
            for item in sorted(subset, key=lambda r: r["id"]):
                if item["id"] in revisions():
                    lines += [f"**{item['id']}**　[原命题已更换](REVISIONS.md)。两份旧判词仍保存在题本中。", ""]
                else:
                    lines += detail(item)
    return "\n".join(lines).rstrip() + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packets", type=Path)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    previous = paired(args.packets)
    fresh = retained(previous, args.packets)
    data = report(previous, fresh).encode()
    path = ROOT / "RETAINED_REVIEW.md"
    if args.write:
        path.write_bytes(data)
    require(path.read_bytes() == data, "Check RETAINED_REVIEW.md against the paired archives")
    print("numbered", table({**fresh, **previous["before"]}))


if __name__ == "__main__":
    main()
