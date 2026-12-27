"""Read legacy checks in the essays and four additional proofs in the Leibniz chapter."""
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import argparse
import json
import re

from check_corpus import ROOT, require
from commentary import read_lines, md
from companion import keyed

BASE = ROOT / "systems"
TYPES = BASE / "variant-types.jsonl"
READINGS = BASE / "variants.jsonl"
FRONT = BASE / "VARIANTS.md"


def agenda():
    from system_readings import HERE, AUTHORS, TESTS, audit_module
    old = set()
    index = defaultdict(list)
    for name, zh in AUTHORS.items():
        for i, line in enumerate((HERE / (name + ".md")).read_text(encoding="utf8").splitlines(), 1):
            for m in re.finditer(r"\]\((\w+)\.lean#L(\d+)\)", line):
                if m[1] in TESTS:
                    index[m[1], int(m[2])].append(dict(author=name, title=zh, place=i))
    forms = {}
    for stem, count in TESTS.items():
        path = HERE / (stem + ".lean")
        ids = [n for n, s in enumerate(path.read_text(encoding="utf8").splitlines(), 1) if s.startswith("theorem ")]
        declaration = audit_module(path, "", count, printed=forms)
        for (name, _), n in zip(declaration, ids):
            loc = index.pop((stem, n))
            require(loc and len({r["author"] for r in loc}) == 1, name)
            require(name not in old, name)
            old.add(name)
            yield dict(name=name, path=path.relative_to(ROOT).as_posix(), line=n, article=loc, **forms[name])
    require(not index and len(old) == 35, "Review the legacy tests in the essays")
    by = {}
    for p in (ROOT.parent / "catalog" / "chapters").glob("*.jsonl"):
        for r in read_lines(p):
            for extra in r["proofs"][1:]:
                by[extra["name"]] = (extra, r["id"])
    from check_corpus import declarations
    path = ROOT / "chapters/Leibniz.lean"
    audit_module(path, "", len(list(declarations(path))), printed=forms)
    require(len(by) == 4, "Extra chapter proofs")
    for name in sorted(by):
        row, k = by[name]
        require(name in forms and row["source"] == "corpus/chapters/Leibniz.lean", name)
        yield dict(name=name,path="chapters/Leibniz.lean",line=row["line"],entry=k, **forms[name])


def record(write):
    output = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in agenda()).encode()
    if write:
        TYPES.write_bytes(output)
    require(TYPES.read_bytes() == output, "Update the checked variants and their positions")


@lru_cache(None)
def readings():
    texts = keyed(READINGS, {"name", "back", "limit"})
    found = {}
    for i, q in enumerate(read_lines(TYPES), 1):
        k = q["name"]
        require((k in texts and k not in found and q["formula"] and q["expanded"]
                 and (("article" in q) != ("entry" in q))), k)
        line = (ROOT / q["path"]).read_text(encoding="utf8").splitlines()[q["line"] - 1]
        require(line.startswith("theorem ") and k.endswith("." + line.split()[1]), k)
        found[k] = dict(q, **texts[k], address=f"systems/VARIANTS.md#v{i}")
    require(found.keys() == texts.keys() and len(found) == 39, "Check the 39 additional translations")
    return found


def attach(cards):
    pending = {(r["path"], r["line"]): r for r in readings().values()}
    require(len(pending) == len(readings()), "Repeated positions")
    def link(card, other):
        q = pending.pop((card["path"], card["line"]), None)
        if not q:
            require(not other, "Unregistered additional chapter proof")
            return
        require(("entry" in q) == other and (not other or q["name"] == card["name"]), q["name"])
        require("formula" not in card, "Overwriting a reading")
        if not other:
            card.update(group="正文检验", loc=q["name"])
        card.update(back=q["back"], limit=q["limit"], formula=q["formula"], variant=True)
        if q["expanded"] != q["formula"]:
            card["expanded"] = q["expanded"]
    for card in cards.values():
        link(card, False)
        for item in card.get("other", []):
            link(item, True)
    require(not pending, "Missing proof " + str(list(pending)))


def report():
    doc = ["# 正文中的检验和莱布尼茨分章附证", "",
           "[论述各篇](README.md) · [对读数据](alignments.json) · [Lean 命题类型](variant-types.jsonl) · "
           "[中文与范围](variants.jsonl)", "",
           "《判断力批判》§65 说到部分彼此产生。若把形成关系画出来，每一部分都参与形成别的部分，"
           "这张图还可以分成互不往来的两组。下面前两项分别写明连通的条件和两组各自相连的例子。"
           "它们所检验的只是这张图。康德在同一段还谈到整体的理念，见[正文](Kant.md)。", "",
           "以下 35 个检验随正文各段阅读，另 4 个附证随莱布尼茨分章的原编号阅读。"
           "展开可看 Lean 通常略去的类型、实例和参数。⋯ 表示略去的证明项。", ""]
    for i, (k, q) in enumerate(readings().items(), 1):
        if "article" in q:
            refs = [f"[{s['title']}正文第 {s['place']} 行]({s['author']}.md#L{s['place']})" for s in q["article"]]
        else:
            refs = [f"[莱布尼茨 {q['entry']}](../../catalog/texts/Leibniz.md#{q['entry'].lower()})"]
        refs.append(f"[Lean 声明与证明](../{q['path']}#L{q['line']})")
        doc.extend([f"## V{i}", "", "`" + k + "`　" + " · ".join(refs), "",
                    md(q["back"]), "", "**范围**　" + md(q["limit"]), "",
                    "~~~text", q["formula"], "~~~", ""])
        if q["expanded"] != q["formula"]:
            doc.extend(["<details><summary>显示 Lean 隐含的参数与实例</summary>", "",
                        "~~~text", q["expanded"], "~~~", "", "</details>", ""])
    return "\n".join(doc)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    record(args.write)
    data = report().encode()
    if args.write:
        FRONT.write_bytes(data)
    require(FRONT.read_bytes() == data, "Rebuild systems/VARIANTS.md")


if __name__ == "__main__":
    main()
