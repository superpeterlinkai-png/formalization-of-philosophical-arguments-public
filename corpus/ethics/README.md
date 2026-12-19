# Spinoza · Ethica ordine geometrico demonstrata

[Latin concordance and formulae](../../catalog/ETHICA.md) · [Selected proofs](../../catalog/texts/Spinoza.md) · [Proof paths](../../catalog/STRUCTURE.md#spinoza)

## Two levels of reconstruction

The [proposition register](propositions.jsonl) follows the headings of all five parts. Each row names a Latin heading and its demonstration, records selected references in the demonstration and proposes a formula. The [foundation register](foundations.jsonl) supplies definitions, axioms, postulates, the physical excursus and the definitions of the affects. The corresponding Lean declarations in [Ethica.lean](Ethica.lean) define propositions for an interpretation. Their successful elaboration checks syntax, binding, arity and typing. Their truth and joint satisfiability remain open.

The [proof chapter](../chapters/Spinoza.lean) develops particular arguments with local premises and countermodels. A link between the registers identifies the passage at issue. A local result can test one implication or an auxiliary assumption without proving the whole formula at that heading. Several results may concern a single passage. A scholium, corollary or demonstration is grouped under its parent proposition where an SPN entry begins with that number.

| Part | Numbered propositions | Distinct leading proposition numbers in the proof chapter | SPN entries |
| --- | ---: | ---: | ---: |
| I | 36 | 36 | 52 including two Appendix tests |
| II | 49 | 16 | 20 |
| III | 59 | 15 | 18 |
| IV | 73 | 11 | 14 |
| V | 42 | 17 | 22 |
| Total | 259 | 95 | 126 |

[Bridges.lean](Bridges.lean) runs seven comparisons using the same proposition definitions as the register. These unnumbered checks make extra conditions visible. For example, Id6 attributes infinitely many attributes to God. To use Ip5 for uniqueness in the first test we separately require an attribute common to each candidate substance and God, and a rule taking actuality to possibility. The last test combines Vp21 and Vp23 without attributing posthumous episodic memory to the eternal remainder.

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

The Latin links point to the [ILIESI–CNR digital text](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html) of the Gebhardt edition, Opera II, Heidelberg, 1972, pp. 41–308. The English comparison is [R. H. M. Elwes, Ethics](https://www.gutenberg.org/files/3800/3800-h/3800-h.htm). Page links may open at the start of a group of definitions. In IIp32 the separate proposition anchor is missing. The heading link opens page 116 and the demonstration has its own link. For Ip19 and Ip21 the reference printed as II in the Latin transcription is read as 11 in context, following Elwes. The disputed axiom reference in IVp31 is left unassigned. The numbered key IIIad follows the order of the definitions where roman numerals in the transcription are irregular.

## Verification

Run `python3 corpus/ethics/index.py` with Lean 4.8.0 on PATH. It validates numbering, the vocabulary and the register of selected backward references, compares the generated files with the checked-in copies, compiles the definitions and checks the seven applications. After an editorial change run `python3 corpus/ethics/index.py --write` and review both generated files. At the repository root `make database` refreshes the local catalogue. `make check` also verifies the numbered SPN proofs and their declared dependencies.
