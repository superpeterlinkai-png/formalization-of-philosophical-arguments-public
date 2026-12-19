# Formalizing Philosophical Texts
**English** · [繁體中文](README.zh-TW.md)

This growing research project reconstructs arguments from philosophical texts in formal logic and Lean. The cross-text corpus is the main project. The study of Kant’s three Critiques is a standalone research offshoot.

| | Project output | Start here |
| --- | --- | --- |
| **Main project** | **Philosophical argument corpus** | [Argument index](catalog/INDEX.md) · [Corpus](corpus/README.md) |
| **Standalone study** | **Systematic Unity in Kant’s Three Critiques** | [Study and proofs](studies/kant/README.md) |

## Main project: Philosophical argument corpus

[Spinoza](catalog/texts/Spinoza.md) · [Descartes](catalog/texts/Descartes.md) · [Marx](catalog/texts/Marx.md) · [Aristotle](catalog/texts/Aristotle.md) · [Ethica I–V](catalog/ETHICA.md)

[G. W. Leibniz](catalog/texts/Leibniz.md) · [David Hume](catalog/texts/Hume.md) · [Edmund Husserl](catalog/texts/Husserl.md) · [Earlier selections](catalog/texts/Corpus.md) · [Source editions](catalog/SOURCES.md)

The [argument index](catalog/INDEX.md) links 402 selections to textual references, formal statements and Lean 4. The [argument map](catalog/STRUCTURE.md) separates thematic groupings from direct proof dependencies. Seven chapters contribute 346 of these selections. Lean checks each displayed formula against its declaration type.

The [Ethics concordance](catalog/ETHICA.md) covers 259 numbered propositions and 111 foundational entries. These are definitions of claims to inspect alongside the Latin. The [134 Spinoza results](catalog/texts/Spinoza.md) test selected arguments, assumptions and countermodels. The [register tests](catalog/ETHICA.md#tests-of-the-displayed-formulae) distinguish proofs of the displayed formula under explicit assumptions, consequences and countermodels. These tests are counted separately.

The base edition covers 15 works in 17 Lean modules with 4,391 theorems. [*Philosophical Arguments in Three Forms*](corpus/paper/Philosophical_Arguments_56.pdf) presents 56 selected cases side by side as readings of the source texts, formal logic, and Lean proofs. The [argument index](catalog/INDEX.md) links each case to its source location and proof. **C01–C56** refer to the selected corpus cases; **Q01–Q21** refer to the propositions in the separate Kant study.

[Read the 56 cases](corpus/paper/Philosophical_Arguments_56.pdf) · [Browse Lean source](corpus/PhilosophyLean) · [Build and query the database](catalog/README.md) · [Add a chapter](catalog/chapters/README.md) · [Editorial note](corpus/EDITORIAL.md)

### What a Record Leaves Open

*Recoverability and the Interpretation of Philosophical Arguments*

[English manuscript](corpus/paper/Recoverability.pdf) · [LaTeX](corpus/paper/Recoverability.tex) · [Lean proofs](corpus/Recoverability.lean) · [Proof inventory](corpus/research.csv)

Wittgenstein’s example of the gramophone record in *Tractatus* 4.0141 raises a distinction between recovering a work and recovering a particular score. This paper asks which differences an observation must preserve to settle a given judgment. Two applications concern the direction of recognition in Hegel and the acquisition of a disposition in Velleman. The accompanying Lean module contains 37 declarations.

## Research offshoot: Kant’s Three Critiques

### Systematic Unity in Kant’s Three Critiques

*A Formal Test of a Common Principle of Activity*

| Edition | Preprint | LaTeX |
| --- | --- | --- |
| 繁體中文 | [康德三大批判中的系統統一](studies/kant/preprints/kant-unity-zh.pdf) | [原始碼](studies/kant/paper/zh/main.tex) |
| English | [Systematic Unity in Kant’s Three Critiques](studies/kant/preprints/kant-unity-en.pdf) | [Source](studies/kant/paper/en/main.tex) |
| Deutsch | [Systematische Einheit in Kants drei Kritiken](studies/kant/preprints/kant-unity-de.pdf) | [Quelltext](studies/kant/paper/de/main.tex) |

The study tests a proposal for deriving the synthetic unity of apperception, the autonomy of the will and the heautonomy of reflective judgment from one principle of activity. The proposal requires each new demand to be met while preserving those already satisfied. A [two-state countermodel](studies/kant/lean/Alternatives.lean) separates the truth of all twenty-one propositions from the existence of a state satisfying the demands together. The [one-state construction](studies/kant/lean/Article.lean) shows how little is required for a common state if the interpretation of activity is left open.

[Study and results](studies/kant/README.md) · [Trilingual list of propositions](studies/kant/lean/Formulas.csv) · [Proof index](studies/kant/lean/ProofIndex.csv) · [Axiom dependencies](studies/kant/verification/lean-4.8.0.txt)

## Verification

Use Lean 4.8.0 with Lake, Python 3.9 or later, Make and a POSIX shell. The checks run offline with the toolchain installed.

~~~sh
make check
~~~

Use `make kant` for the trilingual article and its 217 declarations, `make corpus` for the 17 base modules, the seven chapters, the Ethics concordance and the recoverability paper, and `make catalog` for the reading index. Run `make database` to regenerate the index and create a local SQLite database. The builds for the two studies remain independent.

## Statement on the use of AI

Recent advances in mathematics inspired this project. I’m using OpenAI’s 6.3 Astra to carry out the formalization, and I used the same model to review the results. I don’t think my own ability to spot mistakes in this work exceeds the model’s. Based on the checks so far, I think the work is ready to share. If you’re interested, I welcome you to check the proofs, challenge the interpretations, or suggest improvements.

The manuscripts are unsigned working papers. Lean checks what follows from the stated premises; the choice of premises and the readings of the source texts remain open to review.
