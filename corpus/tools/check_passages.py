"""Check the 56 cases against the current notes and Lean, then audit the supplements."""
import csv, json, re, tempfile
from pathlib import Path
from check_corpus import ROOT, declarations, require, run
from commentary import notes as current_readings
from logic_check import HEADER, cases as formulae, command


def verify_primary(cases, notes):
    # The historical ratings concern the printed formulas and back-translations.
    # Compare theorem identities and types here, never the wording of the two readings.
    readings = current_readings()
    checked, tests = set(), []
    for index, (row, constants) in enumerate(formulae(), 1):
        if not row["case"]:
            continue
        key = f"C{row['case']:02}"
        require(key in cases and key not in checked, "Unexpected or repeated case " + key)
        checked.add(key)
        record = readings[f"{index:04}"]
        case = cases[key]
        require(record["name"] == row["name"] == case["theorem"] == notes[key]["theorem"],
                f"{key} does not point to reading {index:04}")
        require(row["file"] == case["source"] and row["line"] == int(case["line"]),
                "Inconsistent source reference for " + key)
        lines = (ROOT / row["file"]).read_text(encoding="utf8").splitlines()
        n = row["line"]
        short = row["name"].split(".")[-1]
        require(0 < n <= len(lines) and re.match(r"\s*theorem\s+" + re.escape(short) + r"\b", lines[n-1]),
                f"{key}: stale Lean link {row['file']}#L{n}")
        tests.append(command(row, constants))
    require(checked == cases.keys(), "Missing case formulas: " + str(cases.keys() - checked))
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp) / "PrimaryPassages.lean"
        target.write_text(HEADER + "\n".join(tests) + "\n", encoding="utf8")
        run(ROOT, "env", "lean", "-DwarningAsError=true", str(target))


def verify():
    notes = json.loads((ROOT / "passages.json").read_text(encoding="utf8"))
    with (ROOT / "paper/cases.csv").open(encoding="utf-8-sig", newline="") as src:
        rows = list(csv.DictReader(src))
        cases = {f"C{int(r['id']):02}": r for r in rows}
    require(len(rows) == len(cases) == 56 and set(cases) == set(notes),
            "Passage notes do not match case identifiers")
    verify_primary(cases, notes)
    available = set()
    groups = {"Passages.lean": 12, "RevisitHegel.lean": 8,
              "RevisitKant.lean": 11, "RevisitLanguage.lean": 15}
    longer_readings = set()
    for file, total in groups.items():
        src = ROOT / file
        names = list(declarations(src))
        require(len(names) == total and len(set(names)) == len(names), file)
        if file in ("RevisitKant.lean", "RevisitLanguage.lean"):
            notes_file = file[7:-5].upper() + ".md"
            comment = (ROOT / notes_file).read_text(encoding="utf8")
            for name in names:
                require(name.split(".")[-1] in comment, "Missing discussion of " + name)
                longer_readings.add(name)
        with tempfile.TemporaryDirectory() as tmp:
            temp = Path(tmp) / file
            temp.write_text(src.read_text(encoding="utf8") + "\n" +
                            "".join(f"#print axioms {name}\n" for name in names), encoding="utf8")
            log = run(ROOT, "env", "lean", "-DwarningAsError=true", str(temp))
        results = re.findall(r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
        require([key for key, _ in results] == names, "Incomplete audit of " + file)
        for name, deps in results:
            require({a.strip() for a in deps.split(",") if a.strip()} <=
                    {"Classical.choice", "propext", "Quot.sound"}, name)
            available.add(name)
    linked = set()
    for key,r in notes.items():
        require(all(r[field].strip() for field in ("reading", "locator", "back_translation", "scope_note")), key)
        linked.update(r["additional"])
    linked.update(longer_readings)
    require(available == linked, "Unresolved or unlinked proof: " + str(available ^ linked))
    print(f"{len(cases)} cases linked to current readings and checked against Lean, "
          f"{len(available)} additional theorems checked.")

if __name__ == "__main__":
    verify()
