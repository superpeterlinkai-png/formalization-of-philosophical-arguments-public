# Editorial note

## Scope of this edition

The English manuscript *What a Record Leaves Open* develops a comparison of three passages. The information preorder and the use of kernels are established mathematics. The proposed contribution is the separation of three choices in philosophical reconstruction. An interpreter can change the judgment, vary the readings that one record must support, or restrict the admissible cases. The paper shows how these choices affect the apparent need for additional evidence. No priority claim is made for the underlying order theory.

*Philosophical Arguments in Three Forms* retains the numbering of the earlier English collection of 56 worked examples. The continuous exposition replaces the earlier teaching layout. Reference numbers identify the corresponding formulas. All 56 elaborated theorem types appear in the register, with shortened names inside the types. The full names and the original source lines are given separately. For the exact definitions and proof terms consult the Lean modules.

The edition keeps the numbered crosswalk. [Statement revisions](REVISIONS.md) link earlier identifiers to the current declarations. Where a definition, premise or proof changed, the current [inventory](data/theorems.jsonl), [proof audit](proofs.csv) and [commentary](notes/README.md) travel together. Earlier versions remain available in Git. Printed papers describe the versions used there. The [passage notes](READINGS.md) and the [numbered readings](notes/README.md) record revised locators, qualifications and differences between editions. The [essays](systems/README.md) give the wider argument and identify further reconstructions. Quotations serve as short locators. Follow the cited edition to read the surrounding passage.

## Changes to the formal readings

- [Hegel 0826](notes/entries/04-PhG.md#0826) now quantifies over determinations that had been fixed in consciousness. The passage in §§194 and 196 of the *Phenomenology* speaks of fear for one’s whole being. [The revised proofs](REVISIONS.md) distinguish the work of service from the manifestation of the self in shaping an object.
- [Velleman 3994](notes/entries/14-Velleman.md#3994) now follows the account of a gaze on page 69. The [revised readings](REVISIONS.md) also distinguish practical disagreement, the content of permission claims and the guidance provided by an indexical utterance. The earlier ratings refer to the statements in the original packets.
- In the [account of retraction](notes/Assess.md), the conditions under which retraction disavows a commitment concern the assertion and retraction in question. The new hypotheses no longer require the effects of arbitrary assertions to be undone by arbitrary retractions.
- [Descartes 28–30](notes/entries/17-Descartes.md#dsc-028) distinguish the premise about possible separate existence from the reasons for attributing sensory ideas to an external producer. The corresponding [chapter](chapters/Descartes.lean) makes the latter conditions visible in its predicates.
- The [essay on Hegel](systems/Hegel.md) and the [Newton material](notes/Hegel-editions.md) distinguish a dependency in a geometrical proof from a variant in the printed presentation. The reading of the source and the reconstruction of the calculation are separately identified.
- [Kant's separate project](../studies/kant/correspondence/Index.md) supplies 23 routes to the claims under discussion. In Q15 the [additional tests](../studies/kant/correspondence/Scope.lean) vary the relations of the parts and the whole.

## Substantive editorial changes

- Cases 5 and 7 clarify the scope of negation and the assumed link between material legislation and a variable desire. Case 8 confines the epistemic claim to what the derivation establishes.
- Cases 10–11 spell out a conditional premise about disinterested pleasure.
- [Cases 16–18](READINGS.md#c16) follow the standpoint taken in §17 through to §574, the premise links in §189 and the references to the first two appearances in §577. The earlier assumption of three maps giving pointwise returns has been removed.
- [Cases 20–21](READINGS.md#c20) follow the consequences of the two expedients in §245 and the search described in §246.
- Case 25 avoids assuming strict decrease in the count of an arbitrary concept when an instance is removed.
- [Cases 48–50](READINGS.md#c48) examine possible languages and expression types in Brandom’s reading of Sellars. [Cases 51–53](READINGS.md#c51) follow Velleman’s account of agency with an avatar, the expectation he introduces by analogy and his description of the two selves.
- The references for Kant’s first critique use A/B pagination where the working edition previously relied on a transcription. References for Frege, Russell and Carnap identify printed locations and relevant digital editions.

## Status of the manuscripts

Generative AI was used in drafting text and proofs, comparing passages, organizing the data and preparing the LaTeX files. The machine checks apply to Lean declarations and inventory consistency. They cannot validate the interpretation of a passage, establish novelty or certify the translation of a theorem into ordinary English.

Before submission, a responsible author should review the critical passages in the editions to be cited, settle attribution and authorship, and adapt the files to the intended journal’s review policy. Funding, conflicts of interest and other personal declarations must reflect the actual circumstances. The current drafts do not assert any of these facts. Consider anonymous review requirements before releasing a public repository linked to an author. Licensing and release visibility remain undecided.
