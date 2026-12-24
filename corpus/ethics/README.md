# Spinoza · Ethica ordine geometrico demonstrata

[Latin concordance and formulae](../../catalog/ETHICA.md) · [Selected proofs](../../catalog/texts/Spinoza.md) · [Proof paths](../../catalog/STRUCTURE.md#spinoza)

## Two levels of reconstruction

The [proposition register](propositions.jsonl) follows the headings of all five parts. Each row gives a Latin proposition and its opening page, links to the demonstration, records selected references and proposes a formula. The [foundation register](foundations.jsonl) supplies definitions, axioms, postulates, the physical excursus and the definitions of the affects. The corresponding Lean declarations in [Ethica.lean](Ethica.lean) define propositions for an interpretation. Their successful elaboration checks syntax, binding, arity and typing. Their truth and joint satisfiability remain open.

The [proof chapter](../chapters/Spinoza.lean) develops particular arguments with local premises and countermodels. A link between the registers identifies the passage at issue. A local result can test one implication or an auxiliary assumption without proving the whole formula at that heading. Several results may concern a single passage. A scholium, corollary or demonstration is grouped under its parent proposition where an SPN entry begins with that number.

| Part | Numbered propositions | Distinct leading proposition numbers in the proof chapter | SPN entries |
| --- | ---: | ---: | ---: |
| I | 36 | 36 | 52 including two Appendix tests |
| II | 49 | 16 | 20 |
| III | 59 | 15 | 19 including one definition of affect |
| IV | 73 | 11 | 15 |
| V | 42 | 17 | 28 |
| Total | 259 | 95 | 134 |

## Tests in the register

[Bridges.lean](Bridges.lean) contains eight conditional proofs whose conclusions are entries in the register and five consequences of registered claims. [Models.lean](Models.lean) supplies five countermodels. The [concordance](../../catalog/ETHICA.md#tests-of-the-displayed-formulae) links each test at the relevant heading. These tests use the same symbols and definitions as the displayed formulae. They have no SPN numbers.

| Passage | What the proof has to supply | What the model varies |
| --- | --- | --- |
| [Ip14](../../catalog/ETHICA.md#ip14) | The first derivation assumes unrestricted coverage. The second takes existence from Ip11 at a reflexive point and treats the step from conceivability to existence separately. | In the model God has attributes 3, 4, … and another substance has attribute 2. The interpretation satisfies Id6, Ip5 and Ip11 as encoded. The explanation of Id6 gives absolute infinity a force the primitive predicate alone cannot convey. |
| [IIp7](../../catalog/ETHICA.md#iip7) | Ia4 gives one direction. Comparing pairs in a common domain requires a converse and a criterion for identifying two orders. | The causal pair (0,1) is preserved. An additional dependence at (1,2) distinguishes the two extensions. |
| [IIp32](../../catalog/ETHICA.md#iip32) | The demonstration invokes agreement of ideas with their objects, then concludes truth. The proof states the sufficiency of agreement for ideas considered in God. | Both ideas agree with their objects. Only one is true. The model preserves the implication in Ia6 and the identity of orders in IIp7. |
| [IVp14](../../catalog/ETHICA.md#ivp14) | Applying IVp1 requires specifying what positive content restraint by truth alone would remove. IVp7 supplies the stronger contrary affect. | The same affect is restrained in both interpretations. Changing its attribution to truth alone changes IVp14 while IVp1, IVp7 and IVp8 remain true. |
| [Vp21](../../catalog/ETHICA.md#vp21) and [Vp23](../../catalog/ETHICA.md#vp23) | The two propositions together distinguish an eternal remainder from a capacity to remember after the body ceases to endure. | Vp23 holds in both interpretations. Allowing recall after bodily cessation violates Vp21. |

Each interpretation addresses only its listed premises. The witnesses test the adequacy of a reconstruction. For instance the separate attribute in Ip14 identifies a limitation of the encoded definition. It supplies no objection to the stronger reading in the Latin demonstration.


## Numbering

| Siglum | Scope |
| --- | --- |
| p, d, a | Proposition, opening definition, opening axiom. IVa1 is the sole axiom of IV |
| IIphys1–5 | Two axioms before lemma 1, two after lemma 3, then the third axiom on contacting surfaces |
| IIind1, IIlem1–7 | Definition of an individual and seven lemmas following IIp13 |
| IIpost1–6, IIIpost1–2 | Postulates |
| IIIad1–48, IIIgd1 | Definitions of the affects in sequence and the general definition at the end of III |

The 904 selected references include references to subsidiary texts under their parent numbers and parallels in method. The register covers numbered proposition headings. It does not transcribe or exhaust the scholia, alternative demonstrations, introductions, appendices, or the explanations following definitions. Textual reference and proof use are separate database relations. For example the first is stored as Vp42 citing Vp36, the second as SPN-125 using SPN-124.

## Reading the notation

The roman prefix fixes the part. Symbols with initial capitals are English mnemonic names for predicates, terms and operators. Their arities are fixed across the two registers. Variables range over a common domain D of represented objects, including ideas, states, quantities and reified kinds. A kind such as Joy differs from the predicate IsJoy on tokens. Domain guards restrict particular claims. Names of operations and relations can leave substantial content unanalyzed, especially claims of degree, temporal persistence and explanation.

W indexes points of evaluation. Relations are evaluated at a point. Terms, including names for kinds, are rigid in this representation. Possible, Necessary, TrulyConceivable and EvenWithoutKnowingEternity each take a proposition indexed by W. No modal principles or interpretation of W as a plurality of real worlds are stipulated. The last operator is reserved for the counterfactual in Vp41. BecauseOf relates a result to its explanatory ground. Conjunction, disjunction, implication and equivalence appear here in decreasing order of binding strength. Quantifiers extend as far right as the surrounding parentheses permit.

## Witnesses and editorial choices

The Latin links point to the [ILIESI–CNR digital text](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html) of the Gebhardt edition, Opera II, Heidelberg, 1972, pp. 41–308. The English comparison is [R. H. M. Elwes, Ethics](https://www.gutenberg.org/files/3800/3800-h/3800-h.htm). The 370 rows give the opening page and a Latin passage alongside the formula. Proposition quotations run from the heading to the demonstration. Foundation quotations include the relevant definition, axiom, lemma or postulate and may end before an explanation, example or cross-reference. Layout and page markers, line breaks and angle-bracketed additions are omitted. Spelling follows the electronic text. A shared link may open at the start of a group or the preceding heading. The printed page and Latin words identify the individual item.

The [IIp32 heading](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#116) reads “Propositio xXXii.” on page 116, just before [its demonstration](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2395). That page anchor substitutes for a missing proposition anchor. The proof and model there examine an inference from agreement to truth. Ia6 in the register states the converse. The test leaves open whether Spinoza intends the axiom as a criterion in both directions.

For Ip19 and Ip21 the reference printed as II in the Latin transcription is read as 11 in context, following Elwes. The disputed axiom reference in IVp31 is left unassigned. The numbered key IIIad follows the order of the definitions where roman numerals in the transcription are irregular.

## Verification

Run `python3 corpus/ethics/index.py` with Lean 4.8.0 on PATH. It validates numbering, the vocabulary and the register of selected backward references, compares the generated files with the checked-in copies, compiles the definitions and checks the applications and countermodels. A Lean inspection checks the head constant of each target, the presence of the cited formula in a consequence and the negated conclusion of each countermodel. It also checks the reported axioms against the same allowlist as the numbered chapters. After an editorial change run `python3 corpus/ethics/index.py --write` and review both generated files.

To compare all 370 Latin passages with a local copy of the [source HTML](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html), run `python3 corpus/ethics/index.py --source path/to/ethica_xhtml.html`. This optional check compares each proposition up to its demonstration heading and locates each foundation quotation under its printed label. It also checks the part and page. The comparison concerns the text and its location. Evaluating the scope of each formula and every selected proof reference requires reading the passage.

At the repository root `make database` refreshes the local catalogue. `make check` also verifies the numbered SPN proofs and their declared dependencies.
