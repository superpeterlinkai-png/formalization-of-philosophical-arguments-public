"""Elaborate the additional passage readings, check dependencies and all case links."""
import csv, json, re, tempfile
from pathlib import Path
from check_corpus import ROOT, declarations, require, run

def verify():
    notes = json.loads((ROOT / "passages.json").read_text(encoding="utf8"))
    with (ROOT / "paper/cases.csv").open(encoding="utf-8-sig", newline="") as src:
        cases = {f"C{int(r['id']):02}": r for r in csv.DictReader(src)}
    require(set(cases) == set(notes), "Passage notes do not match case identifiers")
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
        require(r["theorem"] == cases[key]["theorem"] and r["reading"].strip(), key)
        linked.update(r["additional"])
    linked.update(longer_readings)
    require(available == linked, "Unresolved or unlinked proof: " + str(available ^ linked))
    print(f"{len(cases)} case readings, {len(available)} additional theorems checked.")

if __name__ == "__main__":
    verify()
