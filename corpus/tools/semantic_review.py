"""Recount the fixed reading experiment and check the current reading guide.

The archive preserves pre-correction ratings. This program never scores prose.
"""
import csv
import json
import re
import sys
from hashlib import sha256
import tempfile
from collections import Counter
from pathlib import Path

from check_corpus import ROOT, declarations, require, run
from logic_check import cases
from revisions import revisions, check_reading

def load(path):
    return json.loads((ROOT / path).read_text(encoding="utf8"))


def recount(notes, examples):
    study = load("data/back_translation_review.json")
    items = study["items"]
    require(len(items) == 56 and items.keys() == notes.keys() == examples.keys(), "Case inventory")
    for g in "AB":
        require(sorted(study["order"][g]) == sorted(items), "Presentation order " + g)
    numbered = {f"C{r['case']:02}": f"{i:04}" for i,(r,_) in enumerate(cases(),1) if r["case"]}
    require(numbered.keys() == items.keys(), "Case to numbered reading crosswalk")
    changes = revisions()
    raw = (ROOT / "data/case_wording.json").read_bytes()
    require(sha256(raw).hexdigest() == "4dd2a450443b1e97b9a804492c310c6a8e59892f05e483e175e74808f91d83a0", "Case wording crosswalk")
    wording = json.loads(raw)
    require(set(wording) <= set(items), "Unknown case in wording crosswalk")
    originals, controls, shared = [], [], []
    all_match, changed, counts = [], [], Counter()
    for key, item in items.items():
        initial, edit = item["baseline"], item["edit"]
        live = item.get("revision", {}).get("text", initial)
        number = numbered[key]
        check_reading(number, item["formula"], examples[key]["formula"], examples[key]["name"])
        if key in wording:
            pair = wording[key]
            require(number not in changes and pair["number"] == number and
                    pair["archived"] == live and pair["current"] == notes[key]["back_translation"] and
                    pair["archived"] != pair["current"] and pair["current"].strip(),
                    "Wording change with unchanged formula " + key)
        elif number in changes:
            record = changes[number]
            require((record["case_id"],record["prior_back"],record["case_back"]) ==
                    (key,live,notes[key]["back_translation"]), "Revised case " + key)
        else:
            require(notes[key]["back_translation"] == live and live.strip(), "Unrecorded revision " + key)
        if "revision" in item:
            require(item["revision"]["reason"].strip() and initial != live, key)
            changed.append(key)
        if edit:
            require(edit["group"] in ("A", "B") and initial.count(edit["before"]) == 1, key)
            require(initial.replace(edit["before"], edit["after"]) != initial, key)
            counts[edit["group"]] += 1
        labels = []
        for g in "AB":
            label, reason = item["ratings"][g]
            require(label in ("match", "different", "uncertain") and reason.strip(), key)
            if edit and g == edit["group"]:
                controls.append(label)
            else:
                originals.append(label)
                labels.append(label)
        all_match.append(all(x == "match" for x in labels))
        if not edit:
            shared.append(labels[0] == labels[1])
    require(counts == {"A": 12, "B": 12} and len(shared) == 32, "Trial design changed")
    stats = [
        ("Unaltered presentations rated equivalent", originals.count("match"), len(originals)),
        ("Cases with all available unaltered ratings equivalent", sum(all_match), len(all_match)),
        ("Deliberate edits identified", controls.count("different"), len(controls)),
        ("Identical ratings on shared unaltered pairs", sum(shared), len(shared)),
    ]
    rows = ["| Measure before revision | Count | Rate |", "| --- | ---: | ---: |"]
    for title, n, total in stats:
        rows.append(f"| {title} | {n}/{total} | {n/total:.1%} |")
    rows += ["", "Uncertain ratings " + str((originals+controls).count("uncertain")) +
             ". Revised after review " + ", ".join(changed) + "."]
    return "\n".join(rows)


def guide(notes, examples):
    links = {}
    for file in ("Passages.lean", "RevisitHegel.lean", "RevisitKant.lean", "RevisitLanguage.lean"):
        source = (ROOT / file).read_text(encoding="utf8").splitlines()
        for name in declarations(ROOT / file):
            short = name.split(".")[-1]
            n, = [i for i, line in enumerate(source, 1) if re.match(r"theorem " + short + r"\b", line)]
            links[name] = f"[{short}]({file}#L{n})"
    text = ["# Reading the 56 cases in context", "",
            "Each entry starts with the problem in the text. The Chinese rendering states the premises and conclusion of the formula. The following note marks what the reconstruction assumes or leaves open. The source links lead to the edition or its catalogue entry.", "",
            "The archived assessment of C02 concerned a numerical model. The [current reading](#c02) follows Kant’s statement of the principle of the Analogies in the two editions at AA IV 121–122 and III 159.", "",
            "The archived assessment of C08 concerned the restriction of a class of interpretations. The [current reading](#c08) examines Kant’s concession at AA V 4 n. that freedom involves no contradiction.", "",
            "The archived assessment of C09 concerned a model holding natural antecedents fixed. The [current reading](#c09) follows Kant’s account of freedom and natural mechanism in the same subject at AA V 6 n.", "",
            "The archived assessments of C10–C12 concerned models of assent, possible clarification and alternative assignments of grounds. The [current readings](#c10) follow the reformulation of the thesis and antithesis and the role of intuition in §§56–57, AA V 338–341.", "",
            "C16–C18 were first assessed as statements about functions. The [new reconstructions](HEGEL.md#哲学全书) follow the opening standpoint, the mediation of the premises in the three figures and the appearances in §§575–577.", "",
            "For C20–C21 the archived assessments concerned a transfer ceiling and assumed the same units for earnings and output. The [current readings](HEGEL.md#法哲学原理) follow §§245–246 on the consequences of each expedient and the search for consumers.", "",
            "For C25–C29 the archived assessments concerned a two-number example and calculations with neighbourhoods. The [current readings](REVISIONS.md) examine the boundaries of regions in §88, existence, immediate succession and comparison in the series of finite numbers.", "",
            "C35, C36, C38 and C39 retain their formulas. The [two Chinese readings of each](data/case_wording.json) distinguish the wording assessed earlier from the current text. C37 now follows the sequence from the groove to the symphony and back to a score in the 1922 printing of 4.0141. The archived assessment covers its previous formula.", "",
            "For C48–C50 the archived assessments concerned changes in the range of accessible histories. The [revised readings](REVISIONS.md) take up translation of an illustration, expression types in possible languages, and the status of triangularity in the absence of speakers.", "",
            "For C51–C53 the original assessment concerned an earlier set of sampling exercises. The [current readings](REVISIONS.md) use Velleman’s argument in chapter II.", "",
            "[How the translations were tested](SEMANTICS.md) · [Search all declarations](REVIEW.md)", ""]
    works = {}
    with (ROOT / "paper/cases.csv").open(encoding="utf-8-sig", newline="") as f:
        for r in csv.DictReader(f):
            number = int(r["id"])
            key = f"C{number:02}"
            item, note = examples[key], notes[key]
            work = r["author"] + " · " + r["work"]
            if work not in works:
                works[work] = note["edition_url"]
                text += ["## " + work, ""]
            require(note["edition_url"].startswith(("https://", "http://")) and note["edition_url"] == works[work], key)
            loc = note["locator"].replace("[", "\\[").replace("]", "\\]")
            require(note["scope_note"].strip() and item["name"] == note["theorem"] == r["theorem"], key)
            require(item["file"] == r["source"] and item["line"] == int(r["line"]), key)
            short = item["name"].split(".")[-1]
            proof = f"[Lean · {short}]({item['file']}#L{item['line']})"
            further = [links[name] for name in note["additional"]]
            if key in ("C01", "C24"):
                further.append("[Scope test](TranslationTests.lean#L" + ("16" if key == "C01" else "49") + ")")
            text += [f"### {key}", "", f"[{loc}](<{works[work]}>)", "", note["reading"], "",
                     "~~~text", item["formula"], "~~~", "", "**回译**　" + note["back_translation"], "",
                     "**范围**　" + note["scope_note"], "", " · ".join([proof]+further), ""]
    return "\n".join(text)


def check_scope():
    path = ROOT / "TranslationTests.lean"
    names = list(declarations(path))
    require(len(names) == 4, "Scope test count changed")
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / path.name
        src.write_text(path.read_text(encoding="utf8") + "\n" +
                       "".join(f"#print axioms {name}\n" for name in names), encoding="utf8")
        report = run(ROOT, "env", "lean", "-DwarningAsError=true", str(src))
    for name in names:
        require(f"'{name}' does not depend on any axioms" in report, report)


if __name__ == "__main__":
    notes = load("passages.json")
    original = {f"C{row['case']:02}": row for row, _ in cases() if row["case"]}
    summary = recount(notes, original)
    print(summary)
    require(summary in (ROOT / "SEMANTICS.md").read_text(encoding="utf8"), "Check the score table")
    target = ROOT / "READINGS.md"
    result = guide(notes, original)
    if sys.argv[1:] == ["--write"]:
        target.write_text(result, encoding="utf8")
    else:
        require(result == target.read_text(encoding="utf8"), "Run tools/semantic_review.py --write")
    check_scope()
    print("56 readings, 112 archived judgments and 4 Lean scope tests checked.")
