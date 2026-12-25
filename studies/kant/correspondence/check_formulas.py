"""Translate column 6 of Formulas.csv. Run directly to inspect the Lean examples.

verify.py compiles the output with the study's KantActivity module.

    formula  := ('∀' var)+ '[' expr ']' | expr
    expr     := atom | expr ('∧' | '∨' | '→') expr
    atom     := '(' expr ')' | '∃' var atom | var '=' var
              | predicate [ '(' var (',' var)* ')' ]

Connectives are right associative, in descending precedence above. Only s is
free. Signatures below specify argument sorts via representative variable names.
"""
import csv
from pathlib import Path
import re


SORTS = {
    "s": "Subject", "y": "Subject", "x": "Content", "c": "Cat",
    "b": "Conditioned", "a": "Action", "v": "Situation", "l": "Inquiry",
    "t": "Taste", "o": "Organism", "e": "End", "z": "Form",
    "p": "Principle", "h": "Work",
}

# Surface predicate → Model field, surface argument signature. The parameter
# s precedes all explicit arguments. K(c,x) has field order category s x c.
PREDICATES = {
    "Know": ("cognition", "x"), "Think": ("thought", "x"),
    "E": ("expObj", "x"), "Time": ("temporal", "x"),
    "Out": ("outer", "x"), "Sp": ("spatial", "x"),
    "K": ("category", "cx"), "Ch": ("change", "x"),
    "Caus": ("causal", "x"), "Sub": ("substance", "x"),
    "ST": ("humanST", "z"), "Limit": ("noTransfer", "z"),
    "Need": ("neededForSynthesis", "p"), "Valid": ("validApriori", "p"),
    "Cond": ("conditioned", "b"), "EmpiricalSeries": ("empiricalSeries", "b"),
    "Next": ("continueSearch", "b"),
    "Free": ("freedom", ""), "Aut": ("autonomy", ""),
    "Test": ("universalTest", ""), "Fin": ("finiteEnds", ""),
    "Duty": ("promote", ""), "Imm": ("immortality", ""),
    "God": ("godPostulate", ""), "Divine": ("divineDuties", ""),
    "Other": ("rationalOther", "y"), "Respect": ("respectEnd", "y"),
    "Resist": ("resistWrong", "a"), "Right": ("rightful", "a"),
    "Priv": ("unavoidablePrivate", "v"), "Civil": ("enterCivil", "v"),
    "R": ("reflect", "l"), "Laws": ("particularLaws", "l"),
    "Z": ("presuppose", "l"), "Taste": ("pureTaste", "t"),
    "Correct": ("correctSubsumption", "t"), "Comm": ("communicate", ""),
    "Claim": ("claimAssent", "t"), "Art": ("fineArt", "h"),
    "Genius": ("genius", "h"), "Org": ("organized", "o"),
    "End": ("naturalEnd", "o"), "Final": ("finalAim", "e"),
    "Concerns": ("concernsRealization", "le"), "Pass": ("transition", "le"),
}
PRECEDENCE = {"→": 1, "∨": 2, "∧": 3}


class Parser:
    def __init__(self, text):
        # Every non-space character must be consumed, including unknown symbols.
        self.tokens = iter(re.findall(r"[A-Za-z]+|\S", text))
        self.current = next(self.tokens, None)
        self.bound = {"s"}

    def take(self, expected=None):
        token = self.current
        if token is None or (expected and token != expected):
            raise ValueError(f"expected {expected or 'a token'}, found {token!r}")
        self.current = next(self.tokens, None)
        return token

    def bind(self):
        var = self.take()
        if var not in SORTS or var in self.bound:
            raise ValueError(f"invalid binder {var!r}")
        self.bound.add(var)
        return var

    def argument(self, sort):
        var = self.take()
        if var not in self.bound or SORTS[var] != sort:
            raise ValueError(f"expected a bound {sort}, found {var!r}")
        return var

    def atom(self):
        name = self.take()
        if name == "(":
            body = self.expr()
            self.take(")")
            return body
        if name == "∃":
            var = self.bind()
            body = self.atom()
            self.bound.remove(var)
            return f"(∃ {var} : D.{SORTS[var]}, {body})"
        if name in self.bound:
            self.take("=")
            return f"({name} = {self.argument(SORTS[name])})"
        if name not in PREDICATES:
            raise ValueError(f"unknown atom {name!r}")
        field, signature = PREDICATES[name]
        args = []
        if signature:
            for i, var in enumerate(signature):
                self.take("," if i else "(")
                args.append(self.argument(SORTS[var]))
            self.take(")")
        if name == "K":
            args.reverse()
        return " ".join([f"m.{field}", "s", *args])

    def expr(self, minimum=1):
        left = self.atom()
        while PRECEDENCE.get(self.current, 0) >= minimum:
            op = self.take()
            right = self.expr(PRECEDENCE[op])
            left = f"({left} {op} {right})"
        return left

    def parse(self):
        variables = []
        while self.current == "∀":
            self.take()
            variables.append(self.bind())
        if variables:
            self.take("[")
        body = self.expr()
        if variables:
            self.take("]")
            for var in reversed(variables):
                body = f"(∀ {var} : D.{SORTS[var]}, {body})"
        if self.current is not None:
            raise ValueError(f"unexpected trailing token {self.current!r}")
        return body


# These two targets curry the antecedent. In Q16, lawReflection also packages
# the first two conjuncts. The parsed expressions retain the original grouping.
PROOFS = {
    "Q14": """⟨fun f t p c k => f t ⟨p, c, k⟩,
   fun f t h => f t h.1 h.2.1 h.2.2⟩""",
    "Q16": """⟨fun f l e r a c => f l e ⟨r.1, r.2, a, c⟩,
   fun f l e h => f l e ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2⟩""",
}


def render():
    path = Path(__file__).resolve().parents[1] / "lean" / "Formulas.csv"
    remaining = {f"Q{i:02d}" for i in range(1, 22)}
    lines = ["import KantActivity", "set_option autoImplicit false",
             "open KantActivity KantActivity.Rebuild",
             "variable {D : Sorts} (m : Model D) (s : D.Subject)", ""]
    with path.open(encoding="utf-8-sig", newline="") as src:
        rows = csv.reader(src, strict=True)
        header = next(rows, [])
        if len(header) < 6 or header[0] != "ID" or header[5] != "Formel / Formula / 公式":
            raise ValueError("unexpected Formulas.csv header")
        for row in rows:
            if len(row) != len(header) or row[0] not in remaining:
                raise ValueError(f"invalid or repeated formula on line {rows.line_num}")
            q = row[0]
            remaining.remove(q)
            try:
                term = Parser(row[5]).parse()
            except ValueError as exc:
                raise ValueError(f"Formulas.csv {q}: {exc}") from exc
            if q in PROOFS:
                lines.append(f"example : {term} ↔ {q} m s :=\n  {PROOFS[q]}")
            else:
                lines.append(f"example : {term} = {q} m s := rfl")
            lines.append("")
    if remaining:
        raise ValueError(f"missing formulas: {sorted(remaining)}")
    return "\n".join(lines)


if __name__ == "__main__":
    print(render(), end="")
