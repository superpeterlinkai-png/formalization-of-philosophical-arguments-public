# Texts, formulae and Lean 4

[Chinese philosophy · 中國哲學](../../catalog/CHINESE.md) · [道德經](../../catalog/texts/Daodejing.md) · [論語](../../catalog/texts/Analects.md) · [宋明理學](../../catalog/texts/SongMing.md)

The ten chapters include 346 entries with English back-translations and 233 with Chinese back-translations. The Chinese pages identify direct proof references as “调用” and reverse links as “用于”.

[Corpus index](../../catalog/INDEX.md) · [Editions](../../catalog/SOURCES.md) · [Leibniz](../../catalog/texts/Leibniz.md) · [Hume](../../catalog/texts/Hume.md) · [Husserl](../../catalog/texts/Husserl.md)

[Spinoza](../../catalog/texts/Spinoza.md) · [Descartes](../../catalog/texts/Descartes.md) · [Marx](../../catalog/texts/Marx.md) · [Aristotle](../../catalog/texts/Aristotle.md) · [Ethica I–V](../../catalog/ETHICA.md)

Each numbered entry gives the textual locus, a short search key or proposition number in the cited edition, a symbol key, a typed formula and the corresponding Lean declaration. The declaration links to its proof. Related proofs test alterations to the premises. The numbering belongs to this corpus. For the older C series, consult the notation of the [original selections](../paper/Philosophical_Arguments_56.pdf).

## Notation

| Formula | Lean 4 | Interpretation |
| --- | --- | --- |
| 𝒰, ℕ, 𝔹 | `Type`, `Nat`, `Bool` | A small type, the natural numbers, or the two Boolean values |
| P ∶ A → Prop | `P : A → Prop` | A predicate on A |
| R x y, t.field | `R x y`, `t.field` | Juxtaposition and record projection in SPN, DSC, MRX and ARI |
| R(x,y) | `R x y` | Application to two arguments |
| p ⟶ q ⟶ r | `p → q → r` | Implications associate to the right |
| λ x ↦ t | `fun x => t` | Function abstraction |
| Fin n | `Fin n` | Indices from zero through n − 1, as in the six dispositions in LYU-034 |
| Decidable(P) | `Decidable P` | A way to decide P or its negation |
| Option A | `Option A` | A value of the form `some a` or the separate case `none` |

Predicate variables can themselves be quantified. The case label indicates whether a result derives a consequence, constructs a model or tests another feature of the passage. A witness in a countermodel belongs to the reconstruction. The historical argument and the choice of premises remain matters of textual interpretation.

## Argument structure

The [map](../../catalog/STRUCTURE.md) groups passages by question. On the individual pages, “Uses” lists direct references to other principal declarations found in the elaborated proof. The checker compares those references with the chapter records. An omitted link can mean that a pair of passages shares a definition, an example or a question without any direct proof dependence.

## Reproduction

Use the [pinned Lean toolchain](../lean-toolchain) and Python 3.10 or later. From the repository root, run `make check`. To check just these chapters, run `python3 corpus/chapters/check.py`. To rebuild the public pages and local SQLite catalogue, run `make database`.

The [checker](check.py) parses the formula field in each [chapter record](../../catalog/chapters/), elaborates it as a proposition and assigns the named proof to that type. It also compares the elaborated type of the declaration with the formula by definitional equality. Bound names may differ. The catalogue independently checks each printed page against the records and source files.

The 579 comparisons cover one principal declaration per passage. Four further proofs bring the [axiom inventory](axioms.csv) to 583 named results. Each row records the output of `#print axioms`. An empty second field means that Lean reports no axioms. The checker permits only `propext`, `Quot.sound` and `Classical.choice` when dependencies occur.
