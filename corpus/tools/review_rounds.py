"""Audit the saved Chinese reading exercises and render their current concordance.

python3 -B tools/review_rounds.py --packets /tmp/reproduce
Recreates the questions and accompanying definitions, without any ratings.
Synthetic controls are always presented separately from their original.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from check_corpus import ROOT, require
from revisions import check_reading, check_control, revisions
from commentary import entries, notes
from system_readings import study

SAMPLE = "second_review"
SAMPLE_HASH = "4586297b78c30502eb6f2cd780072ce97f38a2a15e37f6fef0451aea976e4c28"
LABEL = {"D": "有差异", "E": "一致", "U": "存疑"}


def digest(role, key):
    return sha256(("parallel-r2/" + role + "/" + key).encode()).hexdigest()


def definitions(src):
    """The glossaries are extracts for looking up symbols, not Lean modules."""
    text = re.sub(r"/-.*?-/", "", src.read_text(encoding="utf8"), flags=re.S)
    text = re.sub("(?m)--.*", "", text)
    parts = re.split(r"(?m)(?=^\S)", text)
    return "\n\n".join(p.strip() for p in parts if re.match(
        r"^(?:@\[.*?\]\s*)?(?:(?:noncomputable|partial|private|protected) )?"
        r"(?:def |inductive |structure |abbrev |notation |infix|namespace |variable |end |class |instance )", p))


def packet(group, trials, dest):
    questions = []
    for number, (r, edit) in sorted(trials.items()):
        form = r["changed"] if edit else r["formula"]
        item = dict(number=number, formula=form, back=r["back"], definitions=r["definitions"])
        questions.append(json.dumps(item, ensure_ascii=False) + "\n")
        if dest:
            (dest / (r["definitions"] + ".txt")).write_text(definitions(ROOT / r["source"]), encoding="utf8")
    data = "".join(questions).encode()
    if dest:
        (dest / "questions.jsonl").write_bytes(data)
    return sha256(data).hexdigest()


def originals(r):
    return [t for t in r["reviews"] if t["number"][0] != r["switch"]]


def current(k):
    if k.startswith("Read."):
        r = study()[0][k]
        return (r["formula"], r["back"], "systems/parallel/" + r["author"] + ".md#" + k.split(".")[-1].lower(),
                r["author"], "systems/" + r["file"])
    n = notes()[k]
    return entries()[k]["formula"], n["claim"], "notes/" + n["address"], n["author"], entries()[k]["proofs"][0][1]


def sample(dest=None):
    data = (ROOT / "data" / (SAMPLE + ".json")).read_bytes()
    require(sha256(data).hexdigest() == SAMPLE_HASH, "Archived record of second review changed")
    rows = json.loads(data)["items"]
    require(len(rows) == len({r["id"] for r in rows}) == 85, "Duplicate case")
    require(list(set(Counter(r["author"] for r in rows).values())) == [5], "Expected five per author")
    expected = {"A": "ea5143928fff75b514145641c6e1f9277b7efb6ba06b7ca52c6299a5e2c4fb37",
                "B": "71eb025af73b4aad186690ab5510c494f5c5d560f83cedfd20d68311be7b9e35"}
    for group in expected:
        order = sorted(rows, key=lambda r: digest(group, r["id"]))
        trials = {}
        for j, r in enumerate(order, 1):
            n = group + f"{j:02}"
            t = r["reviews"]["AB".index(group)]
            require(t["number"] == n and t["verdict"] in LABEL and t["reason"].strip(), n)
            form, _, _, author, file = current(r["id"])
            require((author, file) == (r["author"], r["source"]), n)
            k = r["id"]
            check_reading(k, r["formula"], form, k if k.startswith("Read.") else entries()[k]["name"])
            require(r["definitions"] == digest("glossary", file)[:7], n)
            if r["switch"]:
                require(r["switch"] in expected, n)
                check_control(k, r["changed"], study()[1][k]["altered"])
            else:
                require(not r["changed"] and len(originals(r)) == 2, n)
            trials[n] = r, r["switch"] == group
        if dest:
            (dest / group).mkdir(parents=True, exist_ok=True)
        require(packet(group, trials, dest / group if dest else None) == expected[group], group + " packet")
    return rows


def table(rows):
    normal, edits, shared = [], [], []
    for r in rows:
        normal += [t["verdict"] for t in originals(r)]
        edits += [t["verdict"] for t in r["reviews"] if t["number"][0] == r["switch"]]
        if not r["switch"]:
            shared.append("".join(t["verdict"] for t in r["reviews"]))
    require(len(normal) == 136 and len(edits) == 34 and len(shared) == 51, "Wrong denominators")
    measures = [
        ("逐条计算，所有原样评阅都判为一致", sum(all(t["verdict"] == "E" for t in originals(r)) for r in rows), len(rows)),
        ("逐次计算，原样呈现获判一致", normal.count("E"), len(normal)),
        ("两次都见原样，判词相同", sum(x[0] == x[1] for x in shared), len(shared)),
        ("刻意改式获判有差异", edits.count("D"), len(edits))]
    return ["| 修订前的记录 | 数量 | 比例 |", "| --- | ---: | ---: |"] + [
        f"| {title} | {n}/{total} | {n / total:.1%} |" for title, n, total in measures] + [
        "", f"两次都见原样的 {len(shared)} 条中，{shared.count('EE')} 条同判一致，"
            f"{shared.count('DD')} 条同判有差异。存疑共 {(normal + edits).count('U')} 次。"]


def report(rows):
    doc = ["# 十七篇回译抽查　原式、改式和逐项记录", "",
           "[回到核对说明](SEMANTICS.md) · [原始记录](data/second_review.json) · "
           "[复算与重建题本](tools/review_rounds.py)", "",
           "同一模型的两个新会话各看 85 题。输入只有公式、中文回译、乱序题号和可按需查阅的定义摘录。"
           "两边分目录工作，未提供原著、段落说明、证明、改动标识和另一边的评语。评阅时允许意译。"
           "漏掉或增加改变命题含义的条件、调换方向、变更对象和量词、将实例改成通则，都可判有差异。无法确定时可判存疑。", "",
           "每位作者抽五条。两条来自逐条核读，一条来自没有改式的读本命题，另两条来自预先有改式的读本命题。"
           "各组以内按条目标识与固定文字所得的 SHA-256 排序取前项。最后两条各改一边的公式，保留中文。"
           "因此每人有三条在两边都按原样出现，两条只获得一次原样判断。这是按作者和题型等额取样，不能据此估计全库比例。", "",
           *table(rows), "",
           "评语针对当时的文本。编号下列出各次题号和判词，若今天读到的文字已有改动，另列现行回译。"
           "判词相同也可能是两边都看漏一处限制。对原典语义的判断还要返回所引段落。", "",
           "## 原样阅读中有差异或存疑的条目", ""]
    for flagged in (True, False):
        if not flagged:
            doc += ["## 其余条目", ""]
        for r in rows:
            if flagged != any(t["verdict"] != "E" for t in originals(r)):
                continue
            k = r["id"]
            form, now, href, _, _ = current(k)
            doc += [f"### {k}", "", f"[对读与证明]({href})", "", "~~~text", r["formula"], "~~~", "",
                    "**当时的回译**　" + r["back"], ""]
            if r["switch"]:
                doc += ["**另一次呈现所用的改式**", "", "~~~text", r["changed"], "~~~", ""]
            for t in r["reviews"]:
                variant = "改式" if t["number"][0] == r["switch"] else "原样"
                doc += [f"**{t['number']}　{variant}　{LABEL[t['verdict']]}**　{t['reason']}", ""]
            if k in revisions():
                doc += ["[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为", "",
                        "~~~text", form, "~~~", ""]
            if now != r["back"]:
                doc += ["**现行回译**　" + now, ""]
    return "\n".join(doc)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packets", type=Path, help="Export the original blind question sets in A/ and B/")
    cli.add_argument("--write", action="store_true", help="Refresh the concordance, preserving the ratings")
    args = cli.parse_args()
    rows = sample(args.packets)
    text = report(rows).encode()
    out = ROOT / "SECOND_REVIEW.md"
    if args.write:
        out.write_bytes(text)
    require(out.read_bytes() == text, "Refresh SECOND_REVIEW.md after checking updated readings")
    print("\n".join(table(rows)))
    print(sum(current(r["id"])[1] != r["back"] for r in rows), "wording changes since the exercise")


if __name__ == "__main__":
    main()
