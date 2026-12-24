"""Index direct references in the new reading notes. No classification by keyword."""
import csv, io, json, re, sys
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
SHORT = {
    "Carnap": "REVIEW.md", "Contemporary": "REVIEW.md",
    "Hegel": "HEGEL.md", "HegelRight": "HEGEL.md", "HegelSyllogism": "HEGEL.md",
    "Kant": "KANT.md", "KantPracticalJudgment": "KANT.md",
    "FregeRussell": "LANGUAGE.md", "Wittgenstein": "LANGUAGE.md"
}
def build():
    links = {}
    for f in ("LANGUAGE.md","KANT.md","HEGEL.md"):
        for file, n in re.findall(r"\]\((PhilosophyLean/\w+\.lean)#L([0-9]+)",(ROOT/f).read_text(encoding="utf8")):
            links[file,int(n)] = f
    buf = io.StringIO(newline="")
    out = csv.writer(buf,lineterminator="\n")
    out.writerow(["theorem","declaration","work","archived_locator","reading_note"])
    seen = set()
    count = Counter()
    notes = json.loads((ROOT/"passages.json").read_text(encoding="utf8"))
    with (ROOT/"data/theorems.jsonl").open(encoding="utf8") as f:
        for r in map(json.loads,f):
            name, file, n = r["name"],r["file"],r["line"]
            if name in seen: raise ValueError(name)
            seen.add(name)
            note = links.get((file,n), SHORT.get(Path(file).stem,"open"))
            if r["case"]:
                key = f"C{int(r['case']):02d}"
                if notes[key]["theorem"] != name: raise ValueError(key)
                note = "READINGS.md#" + key.lower()
            count[note.split("#")[0]]+=1
            readings = r["readings"]
            out.writerow([name,f"{file}#L{n}"," / ".join(dict.fromkeys(x["work"] for x in readings)),
                          " / ".join(dict.fromkeys(x["locator"] or "[no separate locator]" for x in readings)),note])
    if len(seen)!=4391 or count["READINGS.md"]!=56: raise ValueError(count)
    print("Base declarations by direct reference in the reading notes:",dict(count))
    return buf.getvalue()

if __name__=="__main__":
    data = build()
    path = ROOT/"data/reading_index.csv"
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(data.encode("utf8"))
    elif path.read_bytes() != data.encode("utf8"):
        raise ValueError("Rebuild the reading index and check the references")
