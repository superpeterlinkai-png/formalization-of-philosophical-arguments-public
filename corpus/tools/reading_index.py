"""Index direct references in the new reading notes. No classification by keyword."""
import csv, io, json, re, sys
from pathlib import Path
from collections import Counter, defaultdict
from commentary import notes as commentary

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
    out.writerow(["theorem","declaration","work","archived_locator","reading_note",
                  "id","location","source","argument_in_context","essay_paragraphs","earlier_reading"])
    edited = commentary()
    mentions = defaultdict(list)
    with (ROOT/"systems/references.csv").open(encoding="utf8",newline="") as f:
        for row in csv.DictReader(f):
            mentions[row["theorem"]].append("systems/" + row["author"] + ".md?plain=1#L" +
                                            row["paragraph_line"])
    seen = set()
    count = Counter()
    notes = json.loads((ROOT/"passages.json").read_text(encoding="utf8"))
    with (ROOT/"data/theorems.jsonl").open(encoding="utf8") as f:
        for i,r in enumerate(map(json.loads,f),1):
            name, file, n = r["name"],r["file"],r["line"]
            if name in seen: raise ValueError(name)
            seen.add(name)
            key = f"{i:04}"
            g = edited[key]
            if g["name"] != name: raise ValueError(key)
            note = links.get((file,n), SHORT.get(Path(file).stem,""))
            if r["case"]:
                key = f"C{int(r['case']):02d}"
                if notes[key]["theorem"] != name: raise ValueError(key)
                note = "READINGS.md#" + key.lower()
            count[note.split("#")[0]]+=1
            readings = r["readings"]
            out.writerow([name,f"{file}#L{n}"," / ".join(dict.fromkeys(x["work"] for x in readings)),
                          " / ".join(dict.fromkeys(x.get("archived_locator", x["locator"]) or "[no separate locator]" for x in readings)),
                          "notes/"+g["address"],g["id"],g["location"],g["source"],"systems/"+g["author"]+".md",
                          " | ".join(mentions.get(name,[])),note])
    if len(seen)!=4391 or count["READINGS.md"]!=56: raise ValueError(count)
    if mentions.keys() - seen: raise ValueError("Unmatched essay citation")
    print(len(seen),"commentaries,",len(mentions),"distinct base declarations in the essays")
    return buf.getvalue()

if __name__=="__main__":
    data = build()
    path = ROOT/"data/reading_index.csv"
    if sys.argv[1:] == ["--write"]:
        path.write_bytes(data.encode("utf8"))
    elif path.read_bytes() != data.encode("utf8"):
        raise ValueError("Rebuild the reading index and check the references")
