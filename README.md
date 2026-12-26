# Formalizing Philosophical Texts

**English** · [繁體中文](README.zh-TW.md)

## 中國哲學 · Chinese philosophy

**[中國哲學導讀](catalog/CHINESE.md)** · [原典版本與篇章定位](catalog/SOURCES.md#chinese-texts) · [論證索引](catalog/INDEX.md)

The 157 entries pair passages from the *Daodejing*, the *Analects* and Song and Ming writings with a logical formula and a Lean 4 proof. Each entry explains the reading in Chinese and states the assumptions behind the proof.

| 原典與作者 | 選錄範圍 | Lean 4 |
| --- | --- | --- |
| 老子 · [《道德經》](catalog/texts/Daodejing.md) | 王弼本 81 章，每章一例 | [Daodejing.lean](corpus/chapters/Daodejing.lean) |
| 孔子及弟子 · [《論語》](catalog/texts/Analects.md) | 20 篇，選取 39 章，分為 40 條 | [Analects.lean](corpus/chapters/Analects.lean) |
| [宋明理學](catalog/texts/SongMing.md) | 36 條 · [周敦頤](catalog/texts/SongMing.md#smr-001) · [張載](catalog/texts/SongMing.md#smr-009) · [朱熹](catalog/texts/SongMing.md#smr-016) · [王守仁（王陽明）](catalog/texts/SongMing.md#smr-026) | [SongMing.lean](corpus/chapters/SongMing.lean) |

**選讀**　[萬物生於有，有生於無](catalog/texts/Daodejing.md#ddj-040) · [孔子論正名](catalog/texts/Analects.md#lyu-025) · [朱熹論窮理與豁然貫通](catalog/texts/SongMing.md#smr-022) · [王陽明答徐愛論知孝](catalog/texts/SongMing.md#smr-027)

## Project overview

[十七位哲学家的著作与论证](corpus/systems/README.md) · [4,737 条逐条核读](corpus/notes/README.md) · [离线读本](corpus/systems/Reader.zip) · [4,737 条回译评阅](corpus/NUMBERED_REVIEW.md) · [读本回译评阅](corpus/READER_REVIEW.md) · [同题两次判读](corpus/REPEATED_REVIEW.md)

The [seventeen Chinese essays](corpus/systems/README.md) follow the arguments through particular works and stages in each author's writing. For [Frege](corpus/systems/Frege.md), open a numbered formula in the [1879 derivation](corpus/notes/Replay-lines.md) to see which earlier steps it uses. For [Marx](corpus/systems/Marx.md), follow a change in hours, pay or prices through the numerical examples. Each of the 548 [reconstructions](corpus/systems/README.md) links a passage, an interpretation, a formula, a Chinese back-translation and a checked Lean declaration. The [numbered commentary](corpus/notes/README.md) treats the 4,391 base theorems and the original 346 chapter entries individually. The [offline reader](corpus/systems/Reader.zip) also includes the 157 [Chinese philosophy entries](catalog/CHINESE.md). Unzip it and open `Reader.html` to search all 4,894 numbered entries, the essays, their parallel readings and the [supplementary proofs](corpus/notes/README.md#从原段到补充证明).

[Back-translations and semantic review](corpus/SEMANTICS.md) · [Four tests of scope](corpus/TranslationTests.lean)

[Review index · 4,391 declarations](corpus/REVIEW.md) · [Readings of the 56 source passages](corpus/READINGS.md) · [New proofs linked to the readings](corpus/Passages.lean) · [Hegel’s four works](corpus/HEGEL.md) · [Kant’s three Critiques](corpus/KANT.md) · [Language and logic](corpus/LANGUAGE.md) · [Kant passages and derivations](studies/kant/correspondence/Index.md)

The main project reconstructs arguments from philosophical texts in formal logic and Lean 4. Readers can compare a passage with the premises chosen for its reconstruction and check what follows from them.

## Start here

- **[Explore the main corpus](corpus/README.md)** or browse the [full argument index](catalog/INDEX.md) by author and work.
- **[Hume’s missing shade of blue (HUM-004)](catalog/texts/Hume.md#hum-004)**. Suppose you can imagine a shade you have never seen. In the [Lean proof](corpus/chapters/Hume.lean#L52-L61), that single case refutes the claim that every simple idea of colour copies a prior impression of that shade. Showing that it is the *only* exception takes an extra premise (`rest`).
- **[Verify the results](#verification)**. Run `make check` from the repository root or check each project separately.
- **[Systematic Unity in Kant’s Three Critiques](studies/kant/README.md)** is an independent study that grew out of the corpus. Read the revised English paper, the updated Chinese and German editions, and the Lean proofs.

## Main project: Philosophical argument corpus

[Spinoza](catalog/texts/Spinoza.md) · [Descartes](catalog/texts/Descartes.md) · [Marx](catalog/texts/Marx.md) · [Aristotle](catalog/texts/Aristotle.md) · [Ethica I–V](catalog/ETHICA.md)

[G. W. Leibniz](catalog/texts/Leibniz.md) · [David Hume](catalog/texts/Hume.md) · [Edmund Husserl](catalog/texts/Husserl.md) · [Earlier selections](catalog/texts/Corpus.md) · [Source editions](catalog/SOURCES.md)

The [argument index](catalog/INDEX.md) links 559 selections to textual references, formal statements and Lean 4. The [argument map](catalog/STRUCTURE.md) separates thematic groupings from direct proof dependencies. Ten chapters contribute 503 of these selections. Lean checks each displayed formula against its declaration type.

The [Ethics concordance](catalog/ETHICA.md) covers 259 numbered propositions and 111 foundational entries. These are definitions of claims to inspect alongside the Latin. The [134 Spinoza results](catalog/texts/Spinoza.md) test selected arguments, assumptions and countermodels. The [register tests](catalog/ETHICA.md#tests-of-the-displayed-formulae) distinguish proofs of the displayed formula under explicit assumptions, consequences and countermodels. These tests are counted separately.

The base edition covers 15 works in 17 Lean modules with 4,391 theorems. [*Philosophical Arguments in Three Forms*](corpus/paper/Philosophical_Arguments_56.pdf) presents 56 selected cases side by side as readings of the source texts, formal logic, and Lean proofs. The [argument index](catalog/INDEX.md) links each case to its source location and proof. **C01–C56** refer to the selected corpus cases; **Q01–Q21** refer to the propositions in the separate Kant study.

[Read the 56 cases](corpus/paper/Philosophical_Arguments_56.pdf) · [Browse Lean source](corpus/PhilosophyLean) · [Build and query the database](catalog/README.md) · [Add a chapter](catalog/chapters/README.md) · [Editorial note](corpus/EDITORIAL.md)

### What a Record Leaves Open

*Recoverability and the Interpretation of Philosophical Arguments*

[English manuscript](corpus/paper/Recoverability.pdf) · [LaTeX](corpus/paper/Recoverability.tex) · [Lean proofs](corpus/Recoverability.lean) · [Proof inventory](corpus/research.csv)

In *Tractatus* 4.0141 a rule relates musical notation to a gramophone recording. We ask which parts of a transcription the rule fixes, and what evidence would identify the score used on a particular occasion. This paper asks which differences an observation must preserve to settle a given judgment. Two applications concern the direction of recognition in Hegel and the acquisition of a disposition in Velleman. The accompanying Lean module contains 37 declarations.

## Research offshoot: Kant’s Three Critiques

### Systematic Unity in Kant’s Three Critiques

*A Lean 4 Reconstruction*

[Revised English preprint](studies/kant/preprints/kant-unity-en.pdf) · [LaTeX](studies/kant/paper/en/main.tex) · [Standalone source archive](studies/kant/preprints/kant-unity-en-source.zip)

What survives when two reconstructions establish the same twenty-one conclusions? Section 7 shows how a model can retain autonomy while losing both arguments from freedom to autonomy. The [source and proof index](studies/kant/correspondence/Index.md) links each claim to the German text, its logical form and the Lean derivation. The [reading guide](studies/kant/correspondence/README.md) tests alternative readings and identifies assumptions needed for particular inferences.

[Study and proofs](studies/kant/README.md) · [Chinese edition](studies/kant/preprints/kant-unity-zh.pdf) ([LaTeX](studies/kant/paper/zh/main.tex)) · [German edition](studies/kant/preprints/kant-unity-de.pdf) ([LaTeX](studies/kant/paper/de/main.tex))

## Verification

Use Lean 4.8.0 with Lake, Python 3.9 or later, Make and a POSIX shell. The checks run offline with the toolchain installed.

~~~sh
make check
~~~

Use `make kant` for the Kant paper’s 261 declarations, 23 argument checks, 13 text tests and 13 scope checks, `make corpus` for the 17 base modules, the ten chapters, the Ethics concordance and the recoverability paper, and `make catalog` for the reading index. Run `make database` to regenerate the index and create a local SQLite database. The builds for the two studies remain independent.

## Statement on the use of AI

Recent advances in mathematics inspired this project. I’m using OpenAI’s 6.3 Astra to carry out the formalization, and I used the same model to review the results. I don’t think my own ability to spot mistakes in this work exceeds the model’s. Based on the checks so far, I think the work is ready to share. If you’re interested, I welcome you to check the proofs, challenge the interpretations, or suggest improvements.

The manuscripts are unsigned working papers. Lean checks what follows from the stated premises; the choice of premises and the readings of the source texts remain open to review.

## Academic use and citation

I welcome scholarly reading, teaching and independent verification. When quoting or reusing material, cite the project or paper title, identify the passage, entry or theorem, and include the commit ID or a permalink to that version.

> *Formalizing Philosophical Texts*, HUM-004, [`oneMissingShade` at commit `47032a6`](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/47032a64fc00015e47fbc3b3857fc4973075cbed/corpus/chapters/Hume.lean#L33-L41).

This citation guidance is separate from any license. It grants no additional permission for commercial use or AI training. For third-party material, check the terms of the relevant [editions](catalog/SOURCES.md) and translations.
