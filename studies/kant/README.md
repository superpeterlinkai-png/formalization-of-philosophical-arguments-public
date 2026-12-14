# Systematic Unity in Kant’s Three Critiques

*A Formal Test of a Common Principle of Activity*

[English preprint](preprints/kant-unity-en.pdf) · [繁體中文預印本](preprints/kant-unity-zh.pdf) · [Deutscher Preprint](preprints/kant-unity-de.pdf)

This repository contains three versions of one paper and a Lean 4 development. The paper uses twenty-one propositions to compare two ways of reconstructing the three Critiques. One takes the distinctive grounds of the theoretical, practical and reflective arguments as premises. The other asks what can be obtained from a principle of extension together with explicit interpretations of the conditions to be preserved.

For given operations a common state may fail to exist even when all twenty-one propositions hold. If the interpretation of activity is freely selectable, every model of the direct premises admits a singleton expansion. These are claims about the formal reconstructions. The textual argument concerns which premises and which notion of unity are appropriate to Kant.

## Results and proofs

| Location | Result | Declaration |
| --- | --- | --- |
| §§2–5, (1) | Direct derivation | [Critiques.all21](lean/Critiques.lean) |
| §4 | Reference to a single substratum within an inquiry | [Critiques.sameSubstrate](lean/Critiques.lean) |
| Proposition 1 | Representation by operations | [KantTree.Origin.realization](lean/Origin.lean) |
| Proposition 2 | Equivalence for a fixed interpretation | [Article.localIffSharedPass](lean/Article.lean) |
| §5.3, (5) | Extension and interpreted conditions | [KantTree.Origin.fromOriginal](lean/Origin.lean) |
| Proposition 3 | Uninterpreted extension | [Article.extensionWithoutTargets](lean/Article.lean) |
| Proposition 4 | Two-state separation | [KantTree.Alternatives.genuineSeparation](lean/Alternatives.lean) |
| Proposition 5 | Singleton expansion | [Article.singletonExpansion](lean/Article.lean) |
| §6 | Eight finite cases | [KantTree.Cuts.exactPattern](lean/Cuts.lean) |

[Formulas.csv](lean/Formulas.csv) gives trilingual labels, formulas, typed targets and section numbers. [ProofIndex.csv](lean/ProofIndex.csv) includes both proofs of Q07 and the separate treatment of the Third Analogy. [Cuts.csv](lean/Cuts.csv) records truth values in a specific family of models. Its first three columns mark preservation in the theoretical, practical and reflective groups. The resulting counts do not measure necessity across all interpretations.

## Verification

Use [Lean 4.8.0](https://github.com/leanprover/lean4/releases/tag/v4.8.0) with a POSIX shell. The toolchain is pinned in [lean/lean-toolchain](lean/lean-toolchain). No Mathlib or runtime network access is required once the compiler is installed.

~~~sh
sh lean/check.sh
python3 verify.py
~~~

The first command compiles the seven proof modules and queries each theorem in [Audit.lean](lean/Audit.lean) for axiom dependencies. It regenerates lean/audit.txt. The second command uses the Python 3 standard library to check this audit against the declarations, the section references, the proposition IDs in all editions and the eight rows of the finite comparison. The reference audit is in [verification/lean-4.8.0.txt](verification/lean-4.8.0.txt). The 217 declarations include lemmas, alternative proofs and countermodels. The 21 propositions are the philosophical targets.

## Typesetting

Each main.tex is self-contained, with its bibliography included. Standard TeX Live packages suffice for the English text. The other editions use XeLaTeX, with German language support for the German edition and xeCJK plus Noto Serif CJK TC for the Chinese edition. Either XeLaTeX or Tectonic can build the latter two. Compile twice for cross-references with pdfLaTeX or XeLaTeX.

~~~sh
make en
make de
make zh
~~~

The output files are written to preprints/. The optional commands make de-tectonic and make zh-tectonic select Tectonic. The English source is [paper/en/main.tex](paper/en/main.tex). No bibliography processor, image conversion, shell escape or private style file is needed.

## Edition

Unsigned preprint, December 2026. The author field is defined once in each source. No affiliation, publication identifier or licensing decision is implied by this version. The paper and the formal reconstruction were prepared with generative AI assistance. The machine checks address derivability relative to the hypotheses. They do not adjudicate the interpretation of the primary texts.

## 中文

[中文原始碼](paper/zh/main.tex) 採用繁體中文。三版共用章節、公式、命題與證明編號，頁碼因語言而異。附錄 A 對照二十一項命題和 Lean 定理。文本的解釋前提見各節正文及 ProofIndex.csv。上列兩條驗證指令依次重新檢查形式證明和文件間的對應。

## Deutsch

[Deutsche LaTeX-Datei](paper/de/main.tex). Die Abschnitte, Formeln, Propositionen und Beweise der drei Fassungen sind gleich nummeriert. Die Seitenzählung folgt jeweils dem Text. Anhang A ordnet die einundzwanzig Sätze den Lean-Theoremen zu. Die Deutungsprämissen sind im Text und in ProofIndex.csv ausgewiesen. Die beiden Prüfkommandos kontrollieren die Beweise und die Zuordnung der Dateien.
