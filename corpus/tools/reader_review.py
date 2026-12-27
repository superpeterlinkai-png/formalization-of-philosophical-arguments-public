"""Reconstruct the frozen reading exercise. No model call and no automatic grading.

Run from corpus. --packets DIR writes the questions only, with their original
definition extracts. --write updates the commentary on the frozen results.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re

from check_corpus import ROOT, require
from revisions import check_reading, revisions, check_control
from review_rounds import LABEL, current, digest
from system_readings import study

READER_HASH = "4265cb9ec6479aa7449ea289f3208d5774a3ac53ff7f3f35e830be58ff36ffe5"


def archive(name, checksum):
    blob = (ROOT / "data" / (name + "_review.json")).read_bytes()
    require(sha256(blob).hexdigest() == checksum, "Modified review archive: " + name)
    return json.loads(blob)


def exercise(data, numbered, dest):
    groups = defaultdict(list)
    seen = set()
    for row in data["items"]:
        reports = row["reviews"]
        require(len(reports) == 1 + bool(row.get("altered")), row["id"])
        for i, reply in enumerate(reports):
            n = reply["number"]
            pattern = r"G\d{2}-\d{3}" if numbered else r"[MNP]\d{3}"
            require(n not in seen and re.fullmatch(pattern, n), n)
            seen.add(n)
            group = n[:3] if numbered else n[0]
            require(i == 0 or n[0] != reports[0]["number"][0], n)
            require(reply["verdict"] in LABEL and reply["reason"].strip(), n)
            groups[group].append((n, row, i))
    require(set(groups) == set(data["packets"]), "Packet names")
    used = set()
    for group, trials in sorted(groups.items()):
        packet = []
        if dest:
            out = dest / group
            out.mkdir(parents=True, exist_ok=True)
        trials.sort(key=lambda t: digest(group, t[1]["id"]))
        for j, (n, row, i) in enumerate(trials, 1):
            expected = group + ("-" if numbered else "") + f"{j:03}"
            require(n == expected, "Unexpected presentation order " + n)
            key = row["definitions"]
            require(key in data["glossaries"] and re.fullmatch("[0-9a-f]{7,8}", key), key)
            question = dict(number=n, formula=row["altered" if i else "formula"],
                            back=row["back"], definitions=key)
            packet.append(json.dumps(question, ensure_ascii=False) + "\n")
            if dest and (group, key) not in used:
                (out / (key + ".txt")).write_bytes(data["glossaries"][key].encode())
            used.add((group, key))
        raw = "".join(packet).encode()
        require(sha256(raw).hexdigest() == data["packets"][group], "Cannot reproduce " + group)
        if dest:
            (out / "questions.jsonl").write_bytes(raw)
    require({k for _, k in used} == set(data["glossaries"]), "Unreferenced glossary")
    return data["items"]


def reader(dest=None):
    data = archive("reader", READER_HASH)
    forms, edits = study()
    rows = exercise(data, False, dest)
    require(len(forms) == len(rows) == 548 and {r["id"] for r in rows} == forms.keys(), "Readers")
    for j, row in enumerate(rows):
        k = row["id"]
        r = forms[k]
        require(r["author"] == row["author"], k)
        check_reading(k, row["formula"], r["formula"], k)
        require(r["file"] == row["source"] and digest("definition", r["file"])[:8] == row["definitions"], k)
        check_control(k, row["altered"], edits.get(k, {}).get("altered", ""))
        require(row["reviews"][0]["number"][0] == "MNP"[j % 3], k)
        if k in edits:
            require(row["reviews"][1]["number"][0] == "MNP"[(j + 1) % 3], k)
    require([r["id"] for r in rows] == sorted(forms, key=lambda k: digest("full1", k)), "Reader order")
    return rows


def measures(rows):
    counts = Counter(r["reviews"][0]["verdict"] for r in rows)
    ctrl = Counter(r["reviews"][1]["verdict"] for r in rows if len(r["reviews"]) == 2)
    n = len(rows)
    total = sum(ctrl.values())
    out = ["| 评阅时的材料 | 一致 | 有差异 | 存疑 | 题数 |", "| --- | ---: | ---: | ---: | ---: |",
           f"| 原式和当时的回译 | {counts['E']} | {counts['D']} | {counts['U']} | {n:,} |"]
    if total:
        out += [f"| 改式和同一句回译 | {ctrl['E']} | {ctrl['D']} | {ctrl['U']} | {total} |"]
    out += ["", f"原样呈现中，{counts['E']:,}/{n:,} 获判一致（{counts['E']/n:.1%}）。"
            "每对原式与回译只给一个会话评阅，故这一列不能用来计算评阅者之间的一致率。"]
    return out


def original_review(row, now, url):
    review = row["reviews"][0]
    k = row["id"]
    before = row["back"]
    current_form = []
    if k in revisions():
        current_form = ["[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为", "",
                        "~~~text", revisions()[k]["formula"], "~~~", ""]
    return [f"### {k}", "", f"[对读与证明]({url})", "", "~~~text", row["formula"], "~~~", "",
            "**评阅时的回译**　" + before, "",
            f"**{review['number']}　{LABEL[review['verdict']]}**　{review['reason']}", "",
            *current_form, "**现行回译**　" + now, ""]


def report(rows):
    doc = ["# 读本 548 组公式与回译的逐条评阅", "",
           "[核对说明](SEMANTICS.md) · [原始评阅和定义摘录](data/reader_review.json) · "
           "[重建题本](tools/reader_review.py) · [十七篇读本](systems/README.md)", "",
           "三次独立开启的同模型会话分别读 196、196、191 题。每次只能看到乱序题号、公式、中文回译，"
           "以及按文件查阅的定义摘录。摘录略去注释和证明。原段、解读、范围说明和其他会话的判断都未随题提供。"
           "允许保留题意的意译，检查对象、条件、量词、方向、数值以及实例的范围。", "",
           "548 条读本重构各出现一次。另有 35 条各自替换一处公式，保留同一句回译，给另一会话判断。"
           "这些改式的反例和证明可在各篇对读页查到。辨别出这批改动只说明该组检验的结果。"
           "同一模型可能在撰写和评阅时沿用相同的理解。", ""] + measures(rows) + [
           "", "## 评语和修订", "",
           "下列记录保留当时的字句与判词，修订后没有把原来的评分改成通过。"
           "例如书架一项在回译中保留双向条件，再把两本都在架上的摆法放回证明的说明。"
           "各条的证明、原文位置与解释范围可从条目链接进入。", ""]
    for r in sorted(rows, key=lambda row: row["id"]):
        if r["reviews"][0]["verdict"] != "E":
            _, now, link, _, _ = current(r["id"])
            doc += original_review(r, now, link)
    return "\n".join(doc)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packets", type=Path)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    rows = reader(args.packets)
    text = report(rows).encode()
    out = ROOT / "READER_REVIEW.md"
    if args.write:
        out.write_bytes(text)
    require(out.read_bytes() == text, "Rebuild READER_REVIEW.md after inspecting the current readings")
    print("\n".join(measures(rows)))


if __name__ == "__main__":
    main()
