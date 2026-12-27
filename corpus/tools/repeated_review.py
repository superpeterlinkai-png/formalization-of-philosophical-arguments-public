"""Recover the actual paired questions, both verdicts and their relation to current text.

Run in corpus with --packets /tmp/paired to recreate the anonymous materials.
No scoring is performed here. --write regenerates the report, leaving the archive fixed.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re

from check_corpus import ROOT, require
from revisions import check_reading, revisions, check_control
from commentary import read_lines, entries
from numbered_review import NUMBERED_HASH
from reader_review import archive
from review_rounds import LABEL, current
from system_readings import study

CHECKSUM = "e89f2bac87e7517010cb44521fd7675bba011221437a10bd161ff17b241fa5c7"
SECTIONS = {
    "before": "编号命题原回译",
    "after": "同一批命题的修订稿",
    "chapter": "《老子》《论语》与宋明三章",
    "reading": "十七章的逐项对读",
    "control": "改动公式的检验题",
}


def stable(tag, i):
    return sha256(f"meaning-5\n{tag}\n{i}".encode()).hexdigest()


def key(r):
    return r["version"] + "/" + r["id"]


def chapters():
    for name in ("Analects", "Daodejing", "SongMing"):
        for row in read_lines(ROOT.parent / "catalog" / "chapters" / (name + ".jsonl")):
            yield row["id"], (row["formula"], row["back_translation"],
                              f"../catalog/texts/{name}.md#" + row["id"].lower(), row["work"],
                              row["proofs"][0]["source"].removeprefix("corpus/"))


def reproduce(series, block, dest=None):
    """Derive assignments independently of the numbers written on the answers."""
    forms = {key(r): r for r in block["items"]}
    kinds, width = {
        "R": ({"before", "after", "chapter"}, 6),
        "T": ({"reading", "control"}, 6),
        "N": ({"retained"}, 30),
        "C": ({"supplement"}, 10),
        "Z": ({"followup"}, 6),
    }[series]
    require(len(forms) == len(block["items"]), series)
    require({r["version"] for r in forms.values()} == kinds, series)
    who = defaultdict(list)
    for side in range(2):
        for version in sorted(kinds):
            base = {"after": "before", "control": "reading"}.get(version, version)
            keys = sorted([r["id"] for r in forms.values() if r["version"] == base],
                          key=lambda k: stable(series + str(side), k))
            shift = (2 + side) if version != base else 0
            for i, ident in enumerate(keys):
                part = 1 + width * side + (i + shift) % width
                candidate = version + "/" + ident
                if candidate in forms:
                    who[f"{series}{part:02}"].append(forms[candidate])
    require(len(who) == 2 * width and set(who) == block["packets"].keys(), series)
    codes = set()
    seen = set()
    for group, rows in sorted(who.items()):
        side = (int(group[-2:]) - 1) // width
        require(len({r["id"] for r in rows}) == len(rows), "Two forms together in " + group)
        rows.sort(key=lambda r: stable(group, key(r)))
        items = []
        if dest:
            (dest / group).mkdir(parents=True, exist_ok=True)
        for j, r in enumerate(rows, 1):
            num = f"{group}-{j:03}"
            require(len(r["reviews"]) == 2, num)
            reply = r["reviews"][side]
            require(reply["number"] == num and num not in seen, num)
            require(reply["verdict"] in LABEL and reply["reason"].strip(), num)
            require(set(reply) == {"number", "verdict", "reason"}, num)
            seen.add(num)
            gl = r["definitions"]
            codes.add(gl)
            require(gl == stable("definitions", r["source"])[:10], num)
            glossary = block["glossaries"][gl]
            q = {"number": num, **{k: r[k] for k in ("formula", "back", "definitions", "symbols") if k in r}}
            items.append(json.dumps(q, ensure_ascii=False) + "\n")
            if dest:
                (dest / group / (gl + ".txt")).write_bytes(glossary.encode())
        buf = "".join(items).encode()
        require(sha256(buf).hexdigest() == block["packets"][group], group)
        if dest:
            (dest / group / "questions.jsonl").write_bytes(buf)
    require(len(seen) == len(forms) * 2, series)
    require(codes == block["glossaries"].keys(), series)
    return list(forms.values())


def paired(dest=None):
    rec = archive("repeated", CHECKSUM)
    if dest:
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "READING.md").write_bytes(rec["instructions"].encode())
    rows = reproduce("R", rec["R"], dest) + reproduce("T", rec["T"], dest)
    by = {v: {r["id"]: r for r in rows if r["version"] == v} for v in SECTIONS}
    earlier = {r["id"]: r for r in archive("numbered", NUMBERED_HASH)["items"]}
    require(by["before"].keys() == by["after"].keys() and len(by["before"]) == 250, "Paired revisions")
    chinese = dict(chapters())
    # The paired exercise is a historical snapshot of the original 157 entries.
    reviewed = {f"{prefix}-{n:03d}" for prefix, last in (("DDJ",81),("LYU",40),("SMR",36))
                for n in range(1, last+1)}
    require(by["chapter"].keys() == reviewed and reviewed <= chinese.keys(), "Chinese texts")
    forms, changes = study()
    require(by["reading"].keys() == forms.keys() and len(forms) == 548, "Readings")
    require(by["control"].keys() == changes.keys() and len(changes) == 35, "Changes")
    for k, old in by["before"].items():
        new = by["after"][k]
        require(old["back"] == earlier[k]["back"] != new["back"], k)
        require(old.get("symbols") == new.get("symbols") and old["definitions"] == new["definitions"], k)
    symbols = {r["id"]:r.get("symbols") for p in (ROOT.parent / "catalog" / "chapters").glob("*.jsonl")
               for r in read_lines(p)}
    chapter_names = {r["id"]: r["proofs"][0]["name"]
                     for name in ("Analects", "Daodejing", "SongMing")
                     for r in read_lines(ROOT.parent / "catalog/chapters" / (name + ".jsonl"))}
    for r in rows:
        k = r["id"]
        f, b, url, _, path = chinese[k] if k in chinese else current(k)
        if r["version"] == "control":
            require(r["back"] == by["reading"][k]["back"], k)
            require(f != changes[k]["altered"], k)
            f = changes[k]["altered"]
        require(r["source"] == path, k)
        if r["version"] == "control":
            check_control(k, r["formula"], f)
        elif r["version"] == "chapter":
            check_reading(k, r["formula"], f, chapter_names[k])
        else:
            check_reading(k, r["formula"], f, k if k.startswith("Read.") else entries()[k]["name"])
        r["link"] = url
        r["now"] = b
        r["legend"] = symbols.get(k)
    return by


def verdicts(r):
    return "".join(reply["verdict"] for reply in r["reviews"])


def table(items):
    counts = Counter(verdicts(r) for r in items.values())
    both = counts["EE"]
    agree = sum(counts[s * 2] for s in "EDU")
    size = len(items)
    return f"{size} | {both}（{both/size:.1%}） | {counts['DD']} | {counts['UU']} | {size-agree} | {agree}/{size}（{agree/size:.1%}）"


def detail(r):
    k = r["id"]
    def md(s):
        return re.sub(r"([\[\]<>_*])", r"\\\1", s)
    out = [f"**[{k}]({r['link']})**", "", "~~~text", r["formula"], "~~~", "",
           "所读回译　" + md(r["back"]), ""]
    if r.get("symbols"):
        out += ["题面符号　" + md(r["symbols"]), ""]
    for s in r["reviews"]:
        out += [s["number"] + "　" + LABEL[s["verdict"]] + "　" + md(s["reason"]), ""]
    if k in revisions():
        row = revisions()[k]
        out += ["以上评语仅对原题。参看[改订所据的原文](REVISIONS.md)。现行命题为", "",
                "~~~text", row["formula"], "~~~", ""]
    if r["back"] != r["now"]:
        out += ["现行回译　" + md(r["now"]), ""]
    if r.get("symbols") != r["legend"] and r["legend"]:
        out += ["现行符号　" + md(r["legend"]), ""]
    return out


def report(by):
    out = [
        "# 同一公式与同一句回译的两次判读", "",
        "[最初的编号回译](NUMBERED_REVIEW.md) · [前次读本评阅](READER_REVIEW.md) · "
        "[判词、题面与说明](data/repeated_review.json) · [重建题本](tools/repeated_review.py)", "",
        "这次判读有两重意思。把中文回译同公式逐一比对时，考察的是它们说的条件、对象和结论能否相互还原。"
        "把两份评语放到一起时，考察的是两个会话重读同一对文字时，判断能否重复。"
        "例如两次都指出有差异，说明判断相同，这条回译的语义仍值得复核。", "",
        "24 个分开的同模型 AI 会话各读一组。每项在两组各出现一次。两次指分组次序，实际交卷时间可能不同。"
        "题面给公式、中文、定义摘录索引，分章命题另有符号释义。"
        "没有提供原段、解读、限制说明、证明正文、其他评分或本题在计划中的用途。"
        "一个会话没有同时见到一条的两个版本。题序由编号散列后确定，检查程序按原分组重建每份题本并核对摘要。", "",
        "公式和回译可以同样漏掉原文的限制。两次判读也会因模型和释义相同，重复同一种误读。"
        "要查解释能否成立，仍须沿各条链接回看段落、版本、旁例和所设的前提。", "",
        "## 同判与异判", "",
        "| 所读文字 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for v, part in by.items():
        out.append(f"| {SECTIONS[v]} | {table(part)} |")
    out += ["", "末列把前面三种同判相加。各行百分数的分母都是该行的项数。"
            "检验题把原回译与一处经 Lean 反例检验的改式放在一起。这里看两次都指出差异的有几项。", "",
            "两次判词的完整分布如下。横线左是第一次，右是第二次。E 表示语义一致，D 表示有实质差异，U 表示凭所给材料难以判定。", ""]
    pairs = ["".join(x) for x in product("EDU", repeat=2)]
    out += ["| 所读文字 | " + " | ".join("-".join(pair) for pair in pairs) + " |",
            "| --- | " + "---: | " * 8 + "---: |"]
    for v, part in by.items():
        c = Counter(verdicts(r) for r in part.values())
        out.append("| " + SECTIONS[v] + " | " + " | ".join(str(c[s]) for s in pairs) + " |")

    shifts = Counter((verdicts(by["before"][k]).count("E"), verdicts(r).count("E"))
                     for k, r in by["after"].items())
    gain = shifts[0, 2] + shifts[1, 2]
    loss = shifts[2, 0] + shifts[2, 1]
    out += ["", "## 同一条目的两种回译", "",
            "在前次评过的 4,737 项里，取其后改过回译的 250 项，包含当时标为有差异或存疑的条目。"
            "同一公式配修改前后的两种说法，每种说法各交两组。下表两边都用本轮的判词。"
            "这些条目经过选择，不能据此估算全书改动的效果。", "",
            "| 原稿获判一致的次数 | 修订稿 0 次 | 修订稿 1 次 | 修订稿 2 次 |",
            "| --- | ---: | ---: | ---: |"]
    for n in range(3):
        out.append(f"| {n} 次 | " + " | ".join(str(shifts[n, m]) for m in range(3)) + " |")
    out += ["", f"两种说法都两次获判一致的有 {shifts[2,2]} 项。"
            f"只有修订稿两次获判一致的有 {gain} 项，只有原稿达到这一点的有 {loss} 项。", "",
            "## 现行文字", "",
            "下列分项收录修订稿、中文三章和读本中至少有一次判为有差异或存疑的条目，也列出事后改过回译或符号释义的条目。"
            "改式检验题只列未能两次识别出差异的。原判词照录，若回译后来又有调整，在相应条目下并列。"
            "旧稿和其他条目的两次评语都保存在题本档案中。", ""]
    for v in ("after", "chapter", "reading", "control"):
        items = [r for r in by[v].values() if verdicts(r) != ("DD" if v == "control" else "EE")
                 or (v != "control" and (r["now"] != r["back"] or r["legend"] != r.get("symbols")))]
        changed = sum(r["now"] != r["back"] for r in by[v].values())
        legends = sum(r["legend"] != r.get("symbols") for r in by[v].values())
        note = f"在本组全部题目中，回译有 {changed} 项调整，符号释义有 {legends} 项调整。"
        if v == "control":
            note = "改式始终同当时的回译配对，保留原判。"
        out += [f"### {SECTIONS[v]}", "", f"列出 {len(items)} 项。" + note, ""]
        for r in sorted(items, key=lambda t: t["id"]):
            out += detail(r)
    return "\n".join(out).rstrip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packets", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    results = paired(args.packets)
    data = report(results).encode()
    path = ROOT / "REPEATED_REVIEW.md"
    if args.write:
        path.write_bytes(data)
    require(path.read_bytes() == data, "Check REPEATED_REVIEW.md against frozen verdicts")
    for v, items in results.items():
        print(v, table(items))


if __name__ == "__main__":
    main()
