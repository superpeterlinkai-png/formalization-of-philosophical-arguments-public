# Systematic Unity in Kant’s Three Critiques

*A Lean 4 Reconstruction*

[Revised English preprint](preprints/kant-unity-en.pdf) · [LaTeX](paper/en/main.tex) · [Standalone sources with Lean](preprints/kant-unity-en-source.zip) · [原文、公式與證明](correspondence/Index.md) · [Reading guide](correspondence/README.md)

In the *Critique of Practical Reason* Kant explains why the analysis begins with principles. In the first *Critique* the analytic had proceeded from concepts to principles. The paper compares the grounds of the theoretical, practical and reflective arguments and tests a proposed common principle of activity. The proposal belongs to the paper.

The English revision compares the direct premises for twenty-one propositions with a model that allows a new requirement to be met while retaining those already met. Section 7 characterizes which interpretations admit this expansion. The practical case is decisive. The model retains autonomy while it can lose both routes to autonomy from freedom. Two restrictions on the meaning of legislative form close the gap together. They still leave open the order in which the grounds are established.

The [source index](correspondence/Index.md) follows 23 arguments through the passages and the premises used in each proof. For a short route, start with [judgment and the search for empirical laws](correspondence/Index.md#q13). Then read [the transition to freedom](correspondence/Index.md#q16). Kant writes of the effect that the concept of freedom is to have in the sensible world. The laws of nature must allow us to think the possibility of ends that ought to be realized there. In the [two-pair example](correspondence/Scope.lean), restricting a premise to the realization of the relevant end leaves the other inquiry open.

In [§65](correspondence/Index.md#q15), a wheel of a watch drives another wheel. It does not produce it. The [model of parts](correspondence/Scope.lean) tests reciprocal formation and the dependence of the parts on the whole separately. See also [§§20–22](correspondence/Index.md#q14) for the presupposition of a common sense and the condition on a particular judgment of taste.

## Reading Kant alongside the proofs

The [bilingual index](correspondence/Index.md) gives the German source locations, interpretation, formula, individual premises and proof for each argument. Read the inference to [freedom](correspondence/Index.md#q06), then compare the analyses in the [Critique of Practical Reason](correspondence/Index.md#q07k) and the [Groundwork](correspondence/Index.md#q07g). The text of §5 indicates why sufficiency and exclusivity need to be distinguished. The [supplement](correspondence/README.md) shows what becomes provable under each reading.

[Routes.lean](correspondence/Routes.lean) checks the premises listed in the 23 rows of the [proof index](lean/ProofIndex.csv), including two routes to Q07 and the Third Analogy outside Q01–Q21. [TextTests.lean](correspondence/TextTests.lean) supplies 13 additional results. These concern objective succession, freedom and self-legislation, dependence on desire, and the transition from nature to freedom. The examples and tests accompany the repository edition. The standalone archive reproduces the preprint with its own 261 named results.

## Results in the revised English paper

| Location | Result | Lean |
| --- | --- | --- |
| §§2–4, Appendix A | Direct derivation of the [21 targets](lean/Formulas.csv) | [Critiques.all21](lean/Critiques.lean) |
| Proposition 1 | Identity of reference and practical determination | [Bridge.restricted](lean/Bridge.lean) |
| Proposition 2 | Representation by operations | [KantTree.Origin.realization](lean/Origin.lean) |
| Proposition 3 | Separate and joint satisfaction for fixed operations | [Article.localIffSharedPass](lean/Article.lean) |
| §5.3 | Derivation under interpretive assumptions | [KantTree.Origin.fromOriginal](lean/Origin.lean) |
| Proposition 4 | Extension without interpretation | [Article.extensionWithoutTargets](lean/Article.lean) |
| Proposition 5 | Two-state separation | [KantTree.Alternatives.genuineSeparation](lean/Alternatives.lean) |
| Proposition 6 | Singleton expansion | [Article.singletonExpansion](lean/Article.lean) |
| Propositions 7–8 | Elimination of auxiliary predicates and strictness | [Reduct.guardedIff, expansionIff, directIff, strict](lean/Reduct.lean) |
| §7.2, corollary | Restrictions on the meaning of legislative form | [Bridge.linkedIff, toFormAlone, fromFormAlone](lean/Bridge.lean) |
| Proposition 9 | Variation in desire and actual agreement | [Bridge.recover, actualInsufficient](lean/Bridge.lean) |
| Proposition 10 | Pairwise isomorphisms and a common fixed point | [Parity.sameData, jointIff, extensionIff](lean/Parity.lean) |

The finite lower bound in Proposition 10 is proved in the paper. The script independently checks the counts for up to four states. The [eight earlier cases](lean/Cuts.csv) vary the underlying model together with the operations. In Proposition 10 the underlying interpretation remains fixed.

## Scope of the claims

[Q05](correspondence/Index.md#q05) concerns a regress among appearances. [Q08](correspondence/Index.md#q08) includes humanity in one's own person. In [Q14](correspondence/Index.md#q14) correct application to an individual case is a separate assumption. For Q13 the alternative proof [A5](lean/KantActivity.lean) uses the loss of a guiding thread in the absence of the presupposition. That negative formulation calls for classical reasoning in this proof and the four alternative proofs of Q16 that invoke it. The direct J1–J2 derivation does not use that step.

## Verification

Install [Lean 4.8.0](https://github.com/leanprover/lean4/releases/tag/v4.8.0) and Python 3.9 or newer. Run from this directory with the compiler on PATH or installed via elan.

~~~sh
python3 -B verify.py
~~~

The command builds in a fresh temporary directory without Mathlib. It checks the archive against the paper and proof sources, all three appendices, the generated index, the 23 Lean examples and all three axiom reports. Use `python3 -B verify.py --audit` to print the results. The [paper audit](verification/lean-4.8.0.txt) covers 261 named results including supporting lemmas. The [supplementary audit](verification/reading-tests.txt) covers 13 more. [Thirteen scope checks](verification/scope-tests.txt) examine the humanity formula, the search for order, correct subsumption, judgments of taste, organized beings and the transition. The checks are offline. The German readings and the interpretation of the premises require textual assessment.

The separate [source archive](preprints/kant-unity-en-source.zip) contains `main.tex` and `anc/`. After extraction run `python3 anc/check.py --audit`. Its original file layout is retained for independent compilation. The corresponding files here are in `paper/en/` and `lean/`.

## Editions and typesetting

The [Chinese](preprints/kant-unity-zh.pdf) and [German](preprints/kant-unity-de.pdf) preprints retain the shorter argument and numbering of the earlier edition. The formulas and corresponding passages have been revised across all three languages. They share the Q identifiers with the revision. Proposition numbers differ. The [earlier English text and proofs](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/tree/89e63c74cff8a2f6351a5f0ebb9caed0ac3f601b/studies/kant) are preserved in the history.

Each main.tex contains its bibliography. Run `make en` with pdfLaTeX. For [German](paper/de/main.tex) or [Chinese](paper/zh/main.tex), use `make de` or `make zh` with XeLaTeX, German language support or xeCJK and Noto Serif CJK TC as appropriate. The optional targets `de-tectonic` and `zh-tectonic` use Tectonic.

Unsigned preprint, December 2026. The paper describes the use of generative AI in the research and writing. The repository includes the formal assumptions and proof files for inspection.

## 中文

[英文修訂稿](preprints/kant-unity-en.pdf)第七節檢查從自由到自律的理由能否在重構中保留下來。[對讀說明](correspondence/README.md)從康德的德文措辭說起，逐步比較同一段文字的幾種讀法。[索引](correspondence/Index.md)列出二十一項命題、自律的另一條論證及第三類比。中、德文預印本沿用較短的論證與原命題編號，三語均已同步修訂公式和相應段落。請按 Q 編號對照。

## Deutsch

Die [deutsche Fassung](preprints/kant-unity-de.pdf) behält die kürzere Argumentation und Nummerierung der früheren Ausgabe bei. Die Formeln und die zugehörigen Textstellen wurden in allen drei Sprachen überarbeitet. Die überarbeitete englische Fassung behält die Kennzeichnungen Q01–Q21 bei. Die Nummerierung der Beweise hat sich geändert. Das [Register](correspondence/Index.md) verknüpft die Stellen der Akademie-Ausgabe mit den Prämissen und den zugehörigen Beweisen in Lean.
