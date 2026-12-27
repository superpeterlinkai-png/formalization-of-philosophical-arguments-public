"""Check quoted Chinese against the exact Wikisource revisions in the catalogue.

The normal build checks the local witness list and its references, without a
network request. With --html DIR the original HTML for each oldid, saved as
DIR/<oldid>.html, is needed. No source is downloaded or silently substituted.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import unicodedata
from urllib.parse import unquote

HERE = Path(__file__).resolve().parent
CHAPTERS = ("Daodejing", "Analects", "SongMing")
WITNESSES = HERE / "witnesses.json"


def normal(s):
    return "".join(unicodedata.normalize("NFC", s).split())


def digest(s):
    return sha256(normal(s).encode()).hexdigest()


class Passage(HTMLParser):
    """Keep scripture, commentary and an inline variant on different tracks."""

    def __init__(self, book, anchor):
        super().__init__()
        self.book = book
        self.anchor = anchor
        self.started = self.done = False
        self.container = 0
        self.in_text = False
        self.skip = []
        self.content = []
        self.boundaries = []

    def handle_starttag(self, tag, attrs):
        att = dict(attrs)
        classes = set(att.get("class", "").split())
        if not self.container:
            if tag == "div" and att.get("id") == "mw-content-text":
                self.container = 1
                if not self.anchor:
                    self.started = True
            return
        if tag == "div":
            self.container += 1
        if tag in {"style", "script"} or classes & {"mw-editsection", "variant-tooltip", "reference"}:
            self.skip.append(tag)
            return
        if self.skip:
            if tag == self.skip[-1]:
                self.skip.append(tag)
            return
        ident = att.get("id")
        if self.anchor and ident == self.anchor:
            if self.started:
                raise ValueError("Duplicate anchor " + ident)
            self.started = True
            return
        if not self.started or self.done:
            return
        if (self.book in {"Daodejing", "WangBi"} and tag in {"h1", "h2"}) or (
                self.book == "Analects" and tag == "div" and ident):
            self.done = True
        elif self.book == "WangBi":
            # Only the glosses in dd. Keep each note a separate unit.
            if tag == "dd":
                self.boundaries.append(len(normal("".join(self.content))))
                self.in_text = True
        elif tag == "p" or (self.book == "SongMing" and tag == "dd"):
            self.in_text = True
        elif tag == "dl" and self.book == "Daodejing":
            self.boundaries.append(len(normal("".join(self.content))))

    def handle_endtag(self, tag):
        if tag == "div" and self.container:
            self.container -= 1
            if not self.container and self.started:
                self.done = True
        if self.skip:
            if tag == self.skip[-1]:
                self.skip.pop()
        elif tag in {"p", "dd"}:
            self.in_text = False

    def handle_data(self, data):
        if self.container and self.started and not self.done and self.in_text and not self.skip:
            self.content.append(data)


@lru_cache(None)
def source(folder, revision):
    buf = (folder / (revision + ".html")).read_text(encoding="utf8")
    if not re.search(r'"wgRevisionId"\s*:\s*' + revision + r'\b', buf):
        raise ValueError("Please supply the specified revision " + revision)
    return buf


@lru_cache(None)
def extract(folder, book, revision, anchor):
    p = Passage(book, anchor)
    p.feed(source(folder, revision))
    p.close()
    if not p.started or not p.content:
        raise ValueError((book, revision, anchor))
    return normal("".join(p.content)), p.boundaries


def audit(folder=None, record=False):
    if record and not folder:
        raise ValueError("--record requires --html DIR")
    saved = {} if record else json.loads(WITNESSES.read_text(encoding="utf8"))
    checked = {}
    counts = Counter()
    for book in CHAPTERS:
        file = HERE / "chapters" / (book + ".jsonl")
        for raw in file.read_text(encoding="utf8").splitlines():
            row = json.loads(raw)
            k = row["id"]
            url, _, fragment = row["source_url"].partition("#")
            match = re.fullmatch(r"https://zh\.wikisource\.org/w/index\.php\?oldid=(\d+)", url)
            if not match or k in checked:
                raise ValueError(k)
            anchor, revision = unquote(fragment), match[1]
            record_for_row = dict(revision=revision, section=anchor, excerpt=digest(row["source_words"]))
            track = book
            if book == "Daodejing" and row["locator"].endswith(" · 王弼注"):
                track = "WangBi"
                record_for_row["track"] = track
            if not record and saved[k].get("track", book) != track:
                raise ValueError("Recheck text and gloss " + k)
            if not record and any(saved[k][a] != val for a, val in record_for_row.items()):
                raise ValueError("Recheck quote, anchor and revision " + k)
            if folder:
                text, boundaries = extract(folder, track, revision, anchor)
                words = normal(row["source_words"])
                if not words or text.count(words) != 1:
                    raise ValueError((k, row["source_words"], text[:45]))
                i = text.index(words)
                if track == "WangBi" and any(i < b < i + len(words) for b in boundaries):
                    raise ValueError("Quote crosses a commentary boundary " + k)
                record_for_row.update(context=digest(text), start=i, occurrences=text.count(words),
                                      notes=sum(i < pos < i + len(words) for pos in boundaries))
                if not record and record_for_row != saved[k]:
                    raise ValueError("Source context has changed " + k)
            counts[book] += 1
            checked[k] = record_for_row
    if counts != {"Daodejing": 101, "Analects": 76, "SongMing": 56}:
        raise ValueError(counts)
    if record:
        WITNESSES.write_text(json.dumps(checked, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    elif saved.keys() != checked.keys():
        raise ValueError("Unmatched Chinese entries")
    return checked


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--html", type=Path)
    cli.add_argument("--record", action="store_true")
    args = cli.parse_args()
    found = audit(args.html, args.record)
    print(len(found), "Chinese excerpts against", len({r["revision"] for r in found.values()}),
          "electronic revisions" if args.html else "saved revision identifiers and excerpt digests")
