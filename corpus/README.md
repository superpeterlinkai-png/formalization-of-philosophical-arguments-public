# Philosophical arguments in Lean 4

[中國哲學 · 233 entries](../catalog/CHINESE.md) · [道德經](../catalog/texts/Daodejing.md) · [論語](../catalog/texts/Analects.md) · [宋明理學](../catalog/texts/SongMing.md)

[十七位哲学家的著作与论证](systems/README.md) · [4,737 条逐条核读](notes/README.md) · [校读证明逐条读法](notes/COMPANION.md) · [校读证明的复核](COMPANION_REVIEW.md) · [按条目合并的两轮判读](FOLLOWUP_REVIEW.md) · [正文检验与附证](systems/VARIANTS.md) · [离线读本](systems/Reader.zip) · [编号命题初读](NUMBERED_REVIEW.md) · [4,737 条回译复核](RETAINED_REVIEW.md) · [读本回译评阅](READER_REVIEW.md) · [同题两次判读](REPEATED_REVIEW.md)

## Reading the works

The [Chinese essays](systems/README.md) trace the roles of examples and arguments in seventeen bodies of writing. The [commentary](notes/README.md) places each of the 4,737 numbered claims in a passage or a mathematical construction. Its 2,603 groups share local context. The [parallel readings](systems/README.md) give a separate set of 548 tests from the essays. Each distinguishes the words at the cited place, the proposed reading, the symbolic claim, its back-translation and the limits of the model. The linked proof includes its assumptions. The [supplementary notes](notes/README.md#从原段到补充证明) examine further passages and the assumptions of their proofs. Unzip [Reader.zip](systems/Reader.zip) and open `Reader.html` to search the essays and all 4,970 numbered entries, including the [233 Chinese philosophy readings](../catalog/CHINESE.md).

Follow the [numbered propositions in the *Tractatus*](notes/Tractatus-lines.md) through the 1921, 1922 and 1933 editions, or compare [Hegel's account of orbital motion](systems/Hegel.md) with Newton's construction. The [editorial note](EDITORIAL.md) describes changes to both text and proof. [Semantic review](SEMANTICS.md) records the denominators and the wording used in each reading exercise.

[Back-translations and semantic review](SEMANTICS.md) · [Four tests of scope](TranslationTests.lean)

[Research article](paper/Recoverability.pdf) · [Fifty-six reconstructions](paper/Philosophical_Arguments_56.pdf) · [Paper proofs](Recoverability.lean) · [Case index](paper/cases.csv)

[Read each passage alongside its formal test](READINGS.md) · [Additional Lean proofs](Passages.lean) · [Hegel](HEGEL.md) · [Kant](KANT.md) · [Frege, Russell, Wittgenstein and Carnap](LANGUAGE.md)

Wittgenstein uses musical notation, a symphony and a groove to illustrate the internal similarity of different forms of representation. The article studies how a specified judgment determines the information required for its recovery. Hegel’s assignment of the roles of recognizing and being recognized in ¶185 motivates a separate mathematical model of ordered pairs. An independent mathematical example studies the effect of restricting a set of binary histories.

The article **What a Record Leaves Open** develops one argument. The companion **Philosophical Arguments in Three Forms** presents 56 reconstructions from 15 works. It records a separate philosophical reading, a logical formula, a derivation, and a link to the Lean type for each case. Both are anonymous English manuscripts. They have not been peer reviewed.

## Source texts, formal logic and Lean 4

[Spinoza](../catalog/texts/Spinoza.md) · [Descartes](../catalog/texts/Descartes.md) · [Marx](../catalog/texts/Marx.md) · [Aristotle](../catalog/texts/Aristotle.md) · [Ethica I–V](../catalog/ETHICA.md)

[Leibniz](../catalog/texts/Leibniz.md) · [Hume](../catalog/texts/Hume.md) · [Husserl](../catalog/texts/Husserl.md) · [C01–C56](../catalog/texts/Corpus.md)

The [ten chapters](chapters/README.md) extend the main corpus. Each comparison page links the passage to a typed formula and the precise Lean source line. The 579 chapter claims and four additional tests have a [separate audit](chapters/axioms.csv). The counts below describe the original edition and its paper.

## Read a proof

The 46 supplementary proofs are checked separately, with explanations in the passage notes. The signature check compares all 4,391 archived type displays to the declarations in the imported Lean environment. It cannot establish whether an interpretation fits a passage.

[Case 37](paper/Philosophical_Arguments_56.pdf) follows the rule that takes us from the groove to the symphony and from the symphony back to notation. Its theorem is [scoreFromTheSymphony](PhilosophyLean/LanguageConstruction.lean#L10141). [Cases 13–15](READINGS.md#c13) follow Hegel on what each sees the other doing, the acknowledgement the lord receives and the outcome of the struggle in ¶188. [Cases 51–53](READINGS.md#c51) trace Velleman’s account of acting with an avatar, acquiring traits and conceiving of oneself. The new results in [Recoverability.lean](Recoverability.lean) use the namespace `PhilosophyLean.Repair`.

| Part of the article | Lean identifiers |
| --- | --- |
| What a record determines | `usableRule`, `discAndScore`, `scoreFromTheSymphony` in [LanguageConstruction.lean](PhilosophyLean/LanguageConstruction.lean) |
| Propositions 1 and 2 | `repair_iff`, `least_supplement_iff`, `least_bit_iff` |
| Proposition 3 | `Recognition.actor_least_iff` |
| Proposition 4 | `Recognition.uniform_iff_pair`, `Recognition.uniform_iff_reversals` |
| Proposition 5 | `Onset.restricted_least_iff`, `Onset.stable_loss`, `Onset.stable_baseline_least` |
| Observation times | `Onset.unrestricted_iff`, `Onset.endpoints` |

The scope of every result depends on its definitions. For example, the recognition relation is fixed within a decoding problem. The onset target tests initial absence followed by presence in a binary sequence. The Lean proofs certify the conditional mathematical claims. Textual interpretation and the choice of examples remain open to criticism.

## Search without installing Lean

Use Python 3.9 or later with its standard library. From this directory run

```sh
python3 tools/find_theorem.py --case 5
python3 tools/find_theorem.py commonApperception
python3 tools/find_theorem.py 'mutual recognition' --jsonl --limit 0
python3 tools/find_theorem.py --validate
```

The [English index](data/theorems.jsonl) has one UTF-8 JSON object per original theorem. The search is case-insensitive and returns up to five results unless another limit is given. Zero removes the limit. Use `--jsonl` for the full record. The index preserves the original transcription locators in `readings` and `anchors`. For the selected 56 the field `case_locator` gives the edited reference used in the supplement. The [case crosswalk](paper/cases.csv) identifies the page or section of the primary work, the full theorem name and the Lean source line. An auxiliary result can lack an independent textual locus.

Search results apply the [notation supplement](../catalog/annotations.json). When a formula or case location changes, JSON output retains the earlier value as `archived_formula` or `archived_case_locator`. Selected cases include a `review` object with the edited source reference, reading, back-translation and scope note. Use this object for the current reading. The archive preserves the original English glosses, including the description of the empty example in C24.

The field `structural_english` follows the shape of the proposition. The interpretive readings assign meanings to the symbols. These are different activities. See [the editorial note](EDITORIAL.md) for how the text and its sources have been handled.

## Reproduce the verification

Use Lean 4.8.0 and Lake. The project pins the version in [lean-toolchain](lean-toolchain) and uses no external Lean packages. With that toolchain installed, the checks can run offline. From a fresh copy of the repository run

```sh
make verify
```

To run just the base and article checks individually, use

```sh
python3 tools/find_theorem.py --validate
python3 tools/check_corpus.py --in-place
python3 tools/check_research.py
```

The second command builds the base library. The third re-elaborates the separate paper file with warnings treated as errors. For a quick manual check of the paper alone after the imports are built, run `lake env lean Recoverability.lean`. To test the base inventory in a fresh temporary directory, omit `--in-place`. That mode leaves the current directory unbuilt, so run `lake build` before checking the paper in it.

| Scope | Named theorems | No reported axioms | Only standard axioms used |
| --- | ---: | ---: | ---: |
| Base corpus, 17 modules | 4,391 | 2,921 | 1,470 |
| Article module, including helper results | 37 | 9 | 28 |
| [Chapters](chapters/axioms.csv), including four related results | 583 | 449 | 134 |
| [Companion proofs and readings](notes/COMPANION.md) | 1,219 | 551 | 668 |
| [Essay proofs](systems/axioms.csv), including both tests for each of 35 alterations | 618 | 358 | 260 |

These rows report individual audits. The 56 cases belong to the base count. Run `make verify` to include the separate passage, back-translation, replay, commentary, essay and link checks. The [Makefile](Makefile) gives each command. The Kant study has its own audit. [proofs.csv](proofs.csv) lists the standard axioms and project dependencies for each base theorem. Its 4,676 directed edges run from a theorem to the next named theorems reached through definitions and proof terms. [research.csv](research.csv) lists the paper module’s axioms separately. The checks reject proof placeholders, added axioms and disagreement with the committed inventories. The allowed standard axioms are `propext`, `Quot.sound` and `Classical.choice`. An absence of reported axioms is relative to the Lean kernel.

## Typeset the papers

Use a current TeX Live installation with XeLaTeX, Latin Modern Roman, Latin Modern Math and DejaVu Sans Mono. The two main files share [layout.tex](paper/layout.tex). All bibliographies are included in the source.

```sh
make pdf
```

Alternatively, in the `paper` directory run XeLaTeX on [Recoverability.tex](paper/Recoverability.tex) and [Philosophical_Arguments_56.tex](paper/Philosophical_Arguments_56.tex) three times each to resolve links and the contents. In an online LaTeX editor select the desired main file and XeLaTeX. The prebuilt PDFs are included for reading without a TeX installation.

## Comparable projects

- Koutsoukou-Argyraki and Wapniarski pair a [Topoi article on Aristotle’s assertoric syllogistic](https://doi.org/10.1007/s11245-025-10184-6) with a public [Isabelle/HOL development](https://isa-afp.org/entries/Aristotles_Assertoric_Syllogistic.html).
- Fuenmayor and Benzmüller reconstruct [Lowe’s modal ontological argument](https://isa-afp.org/entries/Lowe_Ontological_Argument.html) and use formal checks in interpreting the argument.
- The independent [Gödel ontological argument repository](https://github.com/alozanoroble/godel-ontological-lean) combines Lean proofs and a LaTeX paper. Its repository is an example of project organization.

No third-party editions, fonts or Lean executables are bundled. No public license or author attribution has been assigned to this draft.
