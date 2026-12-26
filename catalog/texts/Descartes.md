# René Descartes

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Branches and proof paths](../STRUCTURE.md#descartes)

[DSC-001](#dsc-001) · [DSC-002](#dsc-002) · [DSC-003](#dsc-003) · [DSC-004](#dsc-004) · [DSC-005](#dsc-005) · [DSC-006](#dsc-006) · [DSC-007](#dsc-007) · [DSC-008](#dsc-008)

[DSC-009](#dsc-009) · [DSC-010](#dsc-010) · [DSC-011](#dsc-011) · [DSC-012](#dsc-012) · [DSC-013](#dsc-013) · [DSC-014](#dsc-014) · [DSC-015](#dsc-015) · [DSC-016](#dsc-016)

[DSC-017](#dsc-017) · [DSC-018](#dsc-018) · [DSC-019](#dsc-019) · [DSC-020](#dsc-020) · [DSC-021](#dsc-021) · [DSC-022](#dsc-022) · [DSC-023](#dsc-023) · [DSC-024](#dsc-024)

[DSC-025](#dsc-025) · [DSC-026](#dsc-026) · [DSC-027](#dsc-027) · [DSC-028](#dsc-028) · [DSC-029](#dsc-029) · [DSC-030](#dsc-030) · [DSC-031](#dsc-031) · [DSC-032](#dsc-032)

[DSC-033](#dsc-033) · [DSC-034](#dsc-034) · [DSC-035](#dsc-035) · [DSC-036](#dsc-036) · [DSC-037](#dsc-037) · [DSC-038](#dsc-038) · [DSC-039](#dsc-039) · [DSC-040](#dsc-040)

[DSC-041](#dsc-041) · [DSC-042](#dsc-042) · [DSC-043](#dsc-043) · [DSC-044](#dsc-044)

## DSC-001

**Solving the parts in order**

René Descartes · Discours de la méthode · [II, rules 2–3 (Cousin, 1824, I)](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie#:~:text=parcelles>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-001) · [本章](../../corpus/systems/Descartes.md)

Descartes proposes dividing a difficulty as far as its solution requires, then proceeding from simpler objects to more complex ones. He even allows an order to be imposed. The rank assigned here is a modelling choice. Induction works once each part can be solved from those ranked below it.

> parcelles

*Interpretive model*

Q problems · part selected subproblems · rank assigned order · solved solution obtained

Used by [DSC-002](#dsc-002)

**Formal logic**

```text
∀ (Q : 𝒰) (part solved : Q ⟶ Prop) (rank : Q ⟶ ℕ), (∀ q, part q ⟶ (∀ r, part r ⟶
rank r < rank q ⟶ solved r) ⟶ solved q) ⟶ ∀ (n : ℕ), ∀ q, part q ⟶ rank q ≤ n ⟶
solved q
```

**Back-translation**

Assign natural-number ranks to the selected problems. Suppose that whenever every lower-ranked selected problem is solved, the selected problem in question is solved too. For any rank, all selected problems at or below it are solved.

**Scope of the reconstruction**

The ranking represents the order from simpler problems to harder ones. At rank zero the premise already gives a solution to every selected problem of that rank.

[Lean 4 · orderedReview](../../corpus/chapters/Descartes.lean#L10)

```lean
theorem orderedReview {Q : Type} (part solved : Q → Prop) (rank : Q → Nat)
    (step : ∀ q, part q → (∀ r, part r → rank r < rank q → solved r) → solved q)
    (n : Nat) : ∀ q, part q → rank q ≤ n → solved q
```

## DSC-002

**Enumeration and coverage**

René Descartes · Discours de la méthode · [II, rules 2–4 (Cousin, 1824, I)](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie#:~:text=d%C3%A9nombrements>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-002) · [本章](../../corpus/systems/Descartes.md)

The last rule calls for enumerations and reviews ample enough to leave nothing out. A ranking could order only the questions already selected. The coverage premise adds each required question to that selection, letting the preceding argument reach every required part.

> dénombrements

*Conditional inference*

required parts needed · part parts listed · cover no required omission · rank assigned order

Uses [DSC-001](#dsc-001)

**Formal logic**

```text
∀ (Q : 𝒰) (part required solved : Q ⟶ Prop) (rank : Q ⟶ ℕ), (∀ q, required q ⟶ part
q) ⟶ (∀ q, part q ⟶ (∀ r, part r ⟶ rank r < rank q ⟶ solved r) ⟶ solved q) ⟶ ∀ q,
required q ⟶ solved q
```

**Back-translation**

If the list covers every required problem and solving lower-ranked listed problems suffices for each listed problem, every required problem is solved.

**Scope of the reconstruction**

The coverage premise encodes the success of enumeration. A method of checking for omissions is still needed.

[Lean 4 · completeReview](../../corpus/chapters/Descartes.lean#L25)

```lean
theorem completeReview {Q : Type} (part required solved : Q → Prop) (rank : Q → Nat)
    (cover : ∀ q, required q → part q)
    (step : ∀ q, part q → (∀ r, part r → rank r < rank q → solved r) → solved q) :
    ∀ q, required q → solved q
```

## DSC-003

**A reason for withholding assent**

René Descartes · Discours de la méthode · [II, rule 1 (Cousin, 1824, I) · Med. I, 1641 p. 8](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie#:~:text=d%E2%80%99%C3%A9viter%20soigneusement%20la%20pr%C3%A9cipitation%20et%20la%20pr%C3%A9vention>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-003) · [本章](../../corpus/systems/Descartes.md)

The first rule restricts acceptance to what is so clear and distinct that it affords no occasion for doubt. Applied to the opening procedure of Meditation I, a single surviving ground for doubt suffices for withholding assent.

> d’éviter soigneusement la précipitation et la prévention

*Conditional inference*

J candidate judgments · accept assent · evident sufficient evidence · doubt ground for doubt

Used by [DSC-004](#dsc-004) · [DSC-020](#dsc-020)

**Formal logic**

```text
∀ (J : 𝒰) (accept evident doubt : J ⟶ Prop), (∀ j, accept j ⟶ evident j) ⟶ (∀ j,
evident j ⟶ ¬ doubt j) ⟶ ∀ j, doubt j ⟶ ¬ accept j
```

**Back-translation**

If only evident judgments are accepted and evidence of that kind leaves no ground for doubt, any judgment open to doubt is unaccepted.

**Scope of the reconstruction**

Acceptance is governed by an ideal policy. A ground for doubt leaves truth undecided.

[Lean 4 · suspend](../../corpus/chapters/Descartes.lean#L33)

```lean
theorem suspend {J : Type} (accept evident doubt : J → Prop)
    (rule : ∀ j, accept j → evident j)
    (secure : ∀ j, evident j → ¬ doubt j) :
    ∀ j, doubt j → ¬ accept j
```

## DSC-004

**A suspended judgment can be true**

René Descartes · Meditationes de prima philosophia · [Meditatio I, 1641 p. 8 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=quam%20ab%20aperte%20falsis%20assensionem%20esse%20cohibendam>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-004) · [本章](../../corpus/systems/Descartes.md)

Descartes says he can set aside opinions without undertaking to prove each false. In a model with one accepted claim and one doubtful claim, both are true. This shows how the policy of suspension can operate while leaving the truth of the doubtful claim open.

> quam ab aperte falsis assensionem esse cohibendam

*Countermodel*

Bool two claims · right true content · accept accepted · evident evident · doubt open to doubt

Uses [DSC-003](#dsc-003)

**Formal logic**

```text
∃ accept evident doubt right : 𝔹 ⟶ Prop, (∀ j, accept j ⟶ evident j) ∧ (∀ j, evident
j ⟶ ¬ doubt j) ∧ (∀ j, right j) ∧ (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧
right j
```

**Back-translation**

In a model of two true claims, acceptance can require evidence and evidence can exclude doubt. At least one claim is accepted, and a claim open to doubt is withheld.

**Scope of the reconstruction**

Assigning truth to both is a consistency test. Descartes suspends his opinions without first determining their truth.

[Lean 4 · suspensionCompatibleWithTruth](../../corpus/chapters/Descartes.lean#L40)

```lean
theorem suspensionCompatibleWithTruth :
    ∃ accept evident doubt right : Bool → Prop,
    (∀ j, accept j → evident j) ∧ (∀ j, evident j → ¬ doubt j) ∧
    (∀ j, right j) ∧ (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧ right j
```

## DSC-005

**A dream and a waking episode with the same present appearances**

René Descartes · Meditationes de prima philosophia · [Meditatio I, 1641 p. 10 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=vigiliam%20a%20somno>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-005) · [本章](../../corpus/systems/Descartes.md)

Moving his head and stretching out his hand seem to the meditator convincing marks of waking until he recalls similar thoughts in sleep. The proof strengthens similarity to equality of the appearances available for a test. Its conclusion concerns tests restricted to those appearances.

> vigiliam a somno

*Test under an exact match of present appearances*

W occasions · S present appearances · seen sensory record · waking awake · test decision from the record

Used by [DSC-006](#dsc-006) · [DSC-032](#dsc-032) · [DSC-033](#dsc-033)

**Formal logic**

```text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶
(waking a) ⟶ (¬ waking b) ⟶ (¬ ∃ test : S ⟶ Prop, ∀ w, test (seen w) ↔ waking w)
```

**Back-translation**

If a waking and a sleeping occasion have identical appearances, no predicate of appearances classifies every occasion correctly as waking or otherwise.

**Scope of the reconstruction**

The observation record is fixed in advance. Exact identity of records strengthens the resemblance described in the meditation.

[Lean 4 · failedMark](../../corpus/chapters/Descartes.lean#L53)

```lean
theorem failedMark {W S : Type} (seen : W → S) (waking : W → Prop) (a b : W)
    (same : seen a = seen b) (awake : waking a) (dream : ¬ waking b) :
    ¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w
```

## DSC-006

**Two and three in waking and in sleep**

René Descartes · Meditationes de prima philosophia · [Meditatio I, 1641 p. 12 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=duo%20et%20tria%20simul%20juncta%20sunt%20quinque>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-006) · [本章](../../corpus/systems/Descartes.md)

Descartes still takes two and three to make five when dreaming. The calculation is held constant while the waking status of the two episodes differs. This captures a stage of the meditation before the ensuing doubt about the very capacity for calculation.

> duo et tria simul juncta sunt quinque

*Application*

a, b waking and dreaming occasions · seen present appearances · sum value of two plus three

Uses [DSC-005](#dsc-005)

**Formal logic**

```text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶
(waking a) ⟶ (¬ waking b) ⟶ ∀ (sum : W ⟶ ℕ), (∀ w, sum w = 2 + 3) ⟶ ((¬ ∃ test : S ⟶
Prop, ∀ w, test (seen w) ↔ waking w) ∧ sum a = 5 ∧ sum b = 5)
```

**Back-translation**

If a waking and a sleeping occasion have identical appearances and the sum at every occasion equals two plus three, no test of appearances identifies every waking occasion correctly while excluding every sleeping one. Both sums equal five.

**Scope of the reconstruction**

Correct arithmetic is fixed by a universal premise. The meditator subsequently puts the reliability of calculation in question.

[Lean 4 · dreamAndArithmetic](../../corpus/chapters/Descartes.lean#L61)

```lean
theorem dreamAndArithmetic {W S : Type} (seen : W → S) (waking : W → Prop) (a b : W)
    (same : seen a = seen b) (awake : waking a) (dream : ¬ waking b)
    (sum : W → Nat) (stable : ∀ w, sum w = 2 + 3) :
    (¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w) ∧
    sum a = 5 ∧ sum b = 5
```

## DSC-007

**A present act and its bearer**

René Descartes · Principia philosophiae · [I §7 · Med. II, 1641 p. 18](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Ego%20cogito%2C%20ergo%20sum%20est%20omnium%20prima>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-007) · [本章](../../corpus/systems/Descartes.md)

The Principles ties the existence of the thinker to the very time of thinking. An act must be attributable to me for the first-person conclusion to follow. The bearer premise rules out such attribution in my absence, making explicit how much the reconstruction assumes about an act being mine.

> Ego cogito, ergo sum est omnium prima

*Reconstruction*

A acts · T occasions · mine attributed to me · thought episode of thinking · present I exist at that time

Used by [DSC-008](#dsc-008) · [DSC-009](#dsc-009) · [DSC-012](#dsc-012)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present : T ⟶ Prop), (∀ t, ¬ present t ⟶
∀ a, thought a t ⟶ ¬ mine a t) ⟶ ∀ (t : T), (∃ a, mine a t ∧ thought a t) ⟶ present
t
```

**Back-translation**

If no thought can be mine at any time of my absence, then at every time when some thought is mine I exist.

**Scope of the reconstruction**

The bearer premise already rules out a thought of mine without me at that time. The proof makes this commitment visible.

[Lean 4 · thinkingNow](../../corpus/chapters/Descartes.lean#L71)

```lean
theorem thinkingNow {A T : Type} (mine thought : A → T → Prop) (present : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (t : T) (act : ∃ a, mine a t ∧ thought a t) : present t
```

## DSC-008

**The deceiver and the subject of doubt**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 p. 18 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=hoc%20pronuntiatum%3A%20ego%20sum%2C%20ego%20existo>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-008) · [本章](../../corpus/systems/Descartes.md)

Even an exceptionally powerful deceiver has someone to deceive. The meditation returns to the act of conceiving or uttering the claim to exist. Both deception and active doubt supply an occasion of thinking in the model. What kind of thing the thinker is remains to be examined.

> hoc pronuntiatum: ego sum, ego existo

*Conditional inference*

fooled being deceived · doubt active doubting · mine first-person act · present existence at the same time

Uses [DSC-007](#dsc-007)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present fooled doubt : T ⟶ Prop), (∀ t, ¬
present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, fooled t ⟶ ∃ a, mine a t ∧
thought a t) ⟶ (∀ t, doubt t ⟶ ∃ a, mine a t ∧ thought a t) ⟶ ∀ t, fooled t ∨ doubt
t ⟶ present t
```

**Back-translation**

If my absence excludes thoughts of mine, and deception and doubt each involve such a thought, I exist whenever I am deceived or doubt.

**Scope of the reconstruction**

The two sufficient occasions need not exhaust the acts of thought. The conclusion is indexed to their occurrence.

[Lean 4 · deceivedOrDoubting](../../corpus/chapters/Descartes.lean#L77)

```lean
theorem deceivedOrDoubting {A T : Type} (mine thought : A → T → Prop)
    (present fooled doubt : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (fraud : ∀ t, fooled t → ∃ a, mine a t ∧ thought a t)
    (query : ∀ t, doubt t → ∃ a, mine a t ∧ thought a t) :
    ∀ t, fooled t ∨ doubt t → present t
```

## DSC-009

**An attempted denial of the thinker**

René Descartes · Discours de la méthode · [IV, first principle (Cousin, 1824, I) · Med. II, 1641 p. 18](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Quatri%C3%A8me_partie#:~:text=moi%20qui%20le%20pensois%20fusse%20quelque%20chose>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-009) · [本章](../../corpus/systems/Descartes.md)

In trying to take everything as false, Descartes notices that he who thinks this must be something. The model applies that observation to the particular attempt to deny my own existence. It counts making that denial as an act of mine.

> moi qui le pensois fusse quelque chose

*Application*

deniesSelf thinking the denial of my existence · token its occurrence · present current existence

Uses [DSC-007](#dsc-007)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present deniesSelf : T ⟶ Prop), (∀ t, ¬
present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, deniesSelf t ⟶ ∃ a, mine a t ∧
thought a t) ⟶ ¬ ∃ t, deniesSelf t ∧ ¬ present t
```

**Back-translation**

If my absence excludes a thought of mine and denying my existence requires one, there is no time when I make that denial and fail to exist.

**Scope of the reconstruction**

The attempted denial is treated as a present act of mine. The test leaves persistence after the act open.

[Lean 4 · attemptedDenial](../../corpus/chapters/Descartes.lean#L86)

```lean
theorem attemptedDenial {A T : Type} (mine thought : A → T → Prop)
    (present deniesSelf : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (token : ∀ t, deniesSelf t → ∃ a, mine a t ∧ thought a t) :
    ¬ ∃ t, deniesSelf t ∧ ¬ present t
```

## DSC-010

**The time limit of the cogito**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 p. 21 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=desinerem>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-010) · [本章](../../corpus/systems/Descartes.md)

Descartes asks how long the certainty of his existence lasts and entertains the possibility of ceasing to exist if he ceased to think. The second occasion is a test of what follows from the first act alone. No prediction about the actual fate of a thinker follows.

> desinerem

*Countermodel*

Bool two times · false earlier · true later · thought I think · present I exist

**Formal logic**

```text
∃ thought present : 𝔹 ⟶ Prop, (∀ t, thought t ⟶ present t) ∧ thought false ∧ present
false ∧ ¬ present true
```

**Back-translation**

Two occasions can satisfy the rule that thought requires presence, with thought and existence on the first and no existence on the second.

**Scope of the reconstruction**

The ordered reading of the two labels is supplied in the example. The thinker’s absence on the second occasion illustrates a limit of the inference.

[Lean 4 · noPersistenceFromAct](../../corpus/chapters/Descartes.lean#L94)

```lean
theorem noPersistenceFromAct :
    ∃ thought present : Bool → Prop,
      (∀ t, thought t → present t) ∧ thought false ∧
      present false ∧ ¬ present true
```

## DSC-011

**The changing wax and the limits of imagination**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 pp. 26–28 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=odor%20expirat%2C%20color%20mutatur>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-011) · [本章](../../corpus/systems/Descartes.md)

As wax warms, its smell, colour, shape and other sensible features alter. Descartes still judges it the same wax. He goes on to consider the many changes it can undergo beyond those he can picture. The formal argument separates the observed change in one piece from the further premise that a possible configuration escapes the images considered.

> odor expirat, color mutatur

*Interpretive model*

T observations · X pieces · S configurations · possible configurations admitted for the wax · pictured configurations entertained in imagination

**Formal logic**

```text
∀ (T X S : 𝒰) (piece : T ⟶ X) (profile : T ⟶ S) (cold hot : T), piece cold = piece
hot ⟶ profile cold ≠ profile hot ⟶ ∀ (possible pictured : S ⟶ Prop), (∃ s, possible
s ∧ ¬ pictured s) ⟶ (∃ x y, piece x = piece y ∧ profile x ≠ profile y) ∧ ¬ (∀ s,
possible s ⟶ pictured s)
```

**Back-translation**

Given the same piece with different cold and hot profiles and some possible profile left unpictured, one piece has different profiles on two occasions and imagination fails to cover every possibility.

**Scope of the reconstruction**

An unpictured possibility is a second input. Change observed in the heated wax alone cannot supply it.

[Lean 4 · waxProfiles](../../corpus/chapters/Descartes.lean#L103)

```lean
theorem waxProfiles {T X S : Type} (piece : T → X) (profile : T → S)
    (cold hot : T) (same : piece cold = piece hot)
    (change : profile cold ≠ profile hot)
    (possible pictured : S → Prop) (beyond : ∃ s, possible s ∧ ¬ pictured s) :
    (∃ x y, piece x = piece y ∧ profile x ≠ profile y) ∧
    ¬ (∀ s, possible s → pictured s)
```

## DSC-012

**What survives an erroneous perception of wax**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 p. 30 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=si%20judico%20ceram%20esse>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-012) · [本章](../../corpus/systems/Descartes.md)

Even if what I seem to see were something other than wax, it would remain true that I think I see it. The proof applies the earlier argument about the subject of a present act to this apparent perception. The inference to the perceiver survives the error about the object.

> si judico ceram esse

*Application*

seems apparent perception · wax wax actually there · appearance thought accompanying the seeming

Uses [DSC-007](#dsc-007)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present seems wax : T ⟶ Prop), (∀ t, ¬
present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, seems t ⟶ ∃ a, mine a t ∧ thought
a t) ⟶ ∀ (t : T), (seems t) ⟶ (¬ wax t) ⟶ present t ∧ ¬ wax t
```

**Back-translation**

If every apparent perception counts as a thought of mine and absence excludes such a thought, then whenever wax seems present but is absent, I exist and the wax is absent.

**Scope of the reconstruction**

The case holds the error fixed. It tests what can be inferred about the perceiver without resolving the identity of the object.

[Lean 4 · seemingAndBeing](../../corpus/chapters/Descartes.lean#L112)

```lean
theorem seemingAndBeing {A T : Type} (mine thought : A → T → Prop)
    (present seems wax : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (appearance : ∀ t, seems t → ∃ a, mine a t ∧ thought a t)
    (t : T) (s : seems t) (noWax : ¬ wax t) :
    present t ∧ ¬ wax t
```

## DSC-013

**An unbidden idea from an internal source**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 p. 39 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=a%20voluntate%20mea%20non%20pendeant>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-013) · [本章](../../corpus/systems/Descartes.md)

Ideas arrive independently of my will. Descartes entertains the possibility of a faculty in me, still unknown, that produces them. The example gives this faculty the entire productive role. It tests how much involuntariness alone can tell us about origin at this stage of the inquiry.

> a voluntate mea non pendeant

*Countermodel*

false ego · true outside candidate · makes produces the idea · wills voluntary production

**Formal logic**

```text
∃ makes wills : 𝔹 ⟶ Prop, (∃ x, makes x) ∧ (∀ x, makes x ⟶ ¬ wills x) ∧ ¬ ∃ x, makes
x ∧ x ≠ false
```

**Back-translation**

In a model with two candidates, someone produces the idea, every producer does so involuntarily, and nobody other than the thinker produces it.

**Scope of the reconstruction**

The labels single out an internal source and one alternative. The example puts an unknown faculty among the possibilities at this stage.

[Lean 4 · involuntaryWithin](../../corpus/chapters/Descartes.lean#L121)

```lean
theorem involuntaryWithin :
    ∃ makes wills : Bool → Prop, (∃ x, makes x) ∧
      (∀ x, makes x → ¬ wills x) ∧ ¬ ∃ x, makes x ∧ x ≠ false
```

## DSC-014

**A represented perfection not possessed by the thinker**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 pp. 42–44 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=objectivam>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-014) · [本章](../../corpus/systems/Descartes.md)

An idea may owe its status as a mode of thought to the thinker. Descartes asks what accounts for its particular objective reality. The adequacy premise requires the original cause to possess what is represented, formally or eminently. One represented perfection lacking in me then excludes me as that cause.

> objectivam

*Conditional inference*

C candidate causes · P perfections · represents objective content · has formal or eminent possession · Adequate source covers content

Used by [DSC-015](#dsc-015)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ p, m.represents p ∧ ¬ m.has m.ego p)
⟶ ∀ c, m.original c ⟶ c ≠ m.ego
```

**Back-translation**

If every original source actually exists and possesses each represented perfection, and I lack some represented perfection, every such source differs from me.

**Scope of the reconstruction**

The conclusion is universal over candidate sources. Their existence requires a further premise.

[Lean 4 · beyondFinite](../../corpus/chapters/Descartes.lean#L147)

```lean
theorem beyondFinite {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (missing : ∃ p, m.represents p ∧ ¬ m.has m.ego p) :
    ∀ c, m.original c → c ≠ m.ego
```

## DSC-015

**A single adequate source of the idea of infinity**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 pp. 43–44, 48 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=substantia%20quae%20revera%20esset%20infinita>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-015) · [本章](../../corpus/systems/Descartes.md)

Descartes treats the idea of infinite substance as positive and asks how it could originate in a finite thinker. The model supposes an original cause of the whole idea and takes its content to include every perfection under consideration. That scope explains why one source must possess all of them together. Its uniqueness remains open.

> substantia quae revera esset infinita

*Conditional inference*

original source of the idea · actual existing cause · allP full representation · finite lack in the ego

Uses [DSC-014](#dsc-014)

Used by [DSC-017](#dsc-017)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p,
m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ ∃ c, m.original c ∧ m.actual c ∧ c ≠
m.ego ∧ ∀ p, m.has c p
```

**Back-translation**

Suppose the idea has an original source and each original source actually exists and possesses every perfection the idea represents. If the idea represents every perfection under consideration and I lack at least one, some actual original source other than me possesses them all.

**Scope of the reconstruction**

The one source is a bearer of the whole content. Uniqueness and the philosophical characterization of infinity remain open.

[Lean 4 · onePerfectSource](../../corpus/chapters/Descartes.lean#L155)

```lean
theorem onePerfectSource {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p) :
    ∃ c, m.original c ∧ m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has c p
```

## DSC-016

**Partial causes and the idea of unity**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 pp. 55–56 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=plures%20forte%20causas%20partiales>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-016) · [本章](../../corpus/systems/Descartes.md)

Descartes considers a division of labour among partial causes and then invokes the idea of the unity of the perfections. The two-source example illustrates the proposal he rejects. His reply requires that the source of the idea of their inseparability also give the ideas of the perfections united. With causal adequacy, this supplies a single bearer.

> plures forte causas partiales

*Objection and conditional reply*

c cause · p perfection · has formal or eminent possession · unity source of the idea of their unity · gives supplies the idea of a perfection

**Formal logic**

```text
(∃ has : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p) ∧ (∀ (C P : 𝒰)
(unity : C ⟶ Prop) (gives has : C ⟶ P ⟶ Prop), (∃ c, unity c) ⟶ (∀ c, unity c ⟶ ∀ p,
gives c p) ⟶ (∀ c p, gives c p ⟶ has c p) ⟶ ∃ c, unity c ∧ ∀ p, has c p)
```

**Back-translation**

Two causes may cover two perfections between them without either possessing both. In any domain, if a source of the idea of unity exists, each such source gives every relevant idea and giving implies possession, one source of unity possesses all the perfections.

**Scope of the reconstruction**

The reply depends on a source that gives the perfections together. Separate adequate causes alone supply only the distributed claim.

[Lean 4 · splitPerfections](../../corpus/chapters/Descartes.lean#L166)

```lean
theorem splitPerfections :
    (∃ has : Bool → Bool → Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p) ∧
    (∀ (C P : Type) (unity : C → Prop) (gives has : C → P → Prop),
      (∃ c, unity c) → (∀ c, unity c → ∀ p, gives c p) →
      (∀ c p, gives c p → has c p) → ∃ c, unity c ∧ ∀ p, has c p)
```

## DSC-017

**Deception would require a defect**

René Descartes · Principia philosophiae · [I §§18, 29 · Med. III, 1641 p. 58](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=summe%20uerax>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-017) · [本章](../../corpus/systems/Descartes.md)

In the Principles the capacity to deceive may suggest ingenuity, while the will to deceive would reveal a defect. The argument applies this latter condition to the actual source proposed in Meditation III. A source possessing every perfection in the model cannot have such a defect.

> summe uerax

*Conditional inference*

defect deception entails a missing perfection · Veracious an actual perfect nondeceiver · m causal model

Uses [DSC-015](#dsc-015)

Used by [DSC-020](#dsc-020) · [DSC-030](#dsc-030) · [DSC-040](#dsc-040)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p,
m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has c p) ⟶
Veracious m
```

**Back-translation**

Suppose at least one original source is given and every original source exists and possesses each represented perfection. If every perfection is represented, I lack one and every deceiver lacks one, there is an actual perfect nondeceiver.

**Scope of the reconstruction**

The conclusion requires a witness with all the listed perfections. It leaves the number of such witnesses open.

[Lean 4 · nonDeception](../../corpus/chapters/Descartes.lean#L179)

```lean
theorem nonDeception {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) : Veracious m
```

## DSC-018

**A guarantee for clear and distinct perception**

René Descartes · Principia philosophiae · [I §30 · Med. IV, 1641 p. 74](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=peruersam>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-018) · [本章](../../corpus/systems/Descartes.md)

Descartes considers what it would mean for the faculty given by God to take falsehood for truth in its clear and distinct exercise. The connecting premise attributes such a failure to deception by its perfect author. The preceding result excludes that possibility.

> peruersam

*Conditional inference*

Judgment signed contents · Illuminated clear and distinct · Guarantee truth of these contents · link attribution of any failure under clear and distinct perception

Used by [DSC-020](#dsc-020) · [DSC-026](#dsc-026) · [DSC-044](#dsc-044)

**Formal logic**

```text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Veracious m) ⟶ (∀ c, m.actual c ⟶
(∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶ m.deceives c) ⟶ Guarantee j
```

**Back-translation**

If there is an actual perfect nondeceiver, and any false clear and distinct perception would make every actual perfect being deceptive, all clear and distinct perceptions are true.

**Scope of the reconstruction**

Attributing a fault in this exercise of the faculty to its giver is an explicit premise.

[Lean 4 · clearRule](../../corpus/chapters/Descartes.lean#L203)

```lean
theorem clearRule {C P J : Type} (m : Origin C P) (j : Judgment J)
    (god : Veracious m)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c) :
    Guarantee j
```

## DSC-019

**Avoiding error by limiting assent**

René Descartes · Meditationes de prima philosophia · [Meditatio IV, 1641 pp. 70, 74 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=a%20judicio%20ferendo%20abstineam>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-019) · [本章](../../corpus/systems/Descartes.md)

A judgment ventured beyond clear and distinct perception can go wrong. Descartes recommends abstaining in that case. The proof combines that restraint with the truth of what is clearly and distinctly perceived and allows either affirmation or denial to count as assent.

> a judicio ferendo abstineam

*Conditional inference*

assent accepting a signed claim · right its truth · hold restraint where illumination fails

Used by [DSC-020](#dsc-020)

**Formal logic**

```text
∀ (J : 𝒰) (j : Judgment J), (Guarantee j) ⟶ (∀ x, ¬ Illuminated j x ⟶ ¬ j.assent x)
⟶ ¬ ∃ x, j.assent x ∧ ¬ j.right x
```

**Back-translation**

If clear and distinct contents are true and assent is withheld wherever either condition fails, no false content receives assent.

**Scope of the reconstruction**

Judgments may be affirmative or negative. Withholding assent is a response to a judgment and receives no truth value of its own here.

[Lean 4 · restraint](../../corpus/chapters/Descartes.lean#L212)

```lean
theorem restraint {J : Type} (j : Judgment J) (safe : Guarantee j)
    (hold : ∀ x, ¬ Illuminated j x → ¬ j.assent x) :
    ¬ ∃ x, j.assent x ∧ ¬ j.right x
```

## DSC-020

**From causal adequacy to the rule for judgment**

René Descartes · Meditationes de prima philosophia · [Meditatio IV, 1641 p. 74 · III, pp. 42–44, 48, 58 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=ferendis>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-020) · [本章](../../corpus/systems/Descartes.md)

At the close of Meditation IV, Descartes links the origin of clear perception to the discipline of judgment. The argument imports the causal premises of Meditation III, applies the condition on divine deception and then restricts assent. Each restriction is needed at a different step of this derivation.

> ferendis

*Reconstruction*

m origin of the idea · j judgments · defect imperfection in deceit · link creator responsibility · rule limit on assent

Uses [DSC-003](#dsc-003) · [DSC-017](#dsc-017) · [DSC-018](#dsc-018) · [DSC-019](#dsc-019)

**Formal logic**

```text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Adequate m) ⟶ (∃ c, m.original c)
⟶ (∀ p, m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has
c p) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶
m.deceives c) ⟶ (∀ x, j.assent x ⟶ Illuminated j x) ⟶ ¬ ∃ x, j.assent x ∧ ¬ j.right
x
```

**Back-translation**

Suppose the idea has at least one original source and every original source is actual and possesses every represented perfection. The idea represents all perfections, and I lack at least one. Anyone who deceives lacks some perfection. A false clear and distinct perception would implicate every actual perfect being in deceit. If I assent only to clear and distinct perceptions, I assent to no falsehood.

**Scope of the reconstruction**

This proof uses the argument of Meditation III to support the rule of IV. It does not establish that every listed premise is indispensable.

[Lean 4 · disciplinedAssent](../../corpus/chapters/Descartes.lean#L218)

```lean
theorem disciplinedAssent {C P J : Type} (m : Origin C P) (j : Judgment J)
    (adequacy : Adequate m) (source : ∃ c, m.original c)
    (allP : ∀ p, m.represents p) (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c)
    (rule : ∀ x, j.assent x → Illuminated j x) :
    ¬ ∃ x, j.assent x ∧ ¬ j.right x
```

## DSC-021

**True by chance despite an improper decision**

René Descartes · Meditationes de prima philosophia · [Meditatio IV, 1641 p. 70 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=non%20ideo%20culpa%20carebo>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-021) · [本章](../../corpus/systems/Descartes.md)

A person who decides without clear perception may happen upon the truth. The example gives every endorsed judgment a true content while letting one lack the required evidence. The quality of the decision is therefore a separate issue even when all the decisions turn out well.

> non ideo culpa carebo

*Countermodel*

Bool two judgments · Guarantee truth where illuminated · assent endorsement · right truth

**Formal logic**

```text
∃ j : Judgment 𝔹, Guarantee j ∧ (∀ x, j.assent x ⟶ j.right x) ∧ (∃ x, Illuminated j
x) ∧ ∃ x, j.assent x ∧ ¬ Illuminated j x
```

**Back-translation**

In a pair of judgments every clear and distinct content can be true and every endorsed content true, while one content is clear and distinct and another is endorsed without being both clear and distinct.

**Scope of the reconstruction**

The existence of a lucky true judgment shows why truth alone fails to vindicate the decision to judge.

[Lean 4 · luckyAssent](../../corpus/chapters/Descartes.lean#L231)

```lean
theorem luckyAssent :
    ∃ j : Judgment Bool, Guarantee j ∧ (∀ x, j.assent x → j.right x) ∧
      (∃ x, Illuminated j x) ∧ ∃ x, j.assent x ∧ ¬ Illuminated j x
```

## DSC-022

**A pain can be clear without being distinct**

René Descartes · Principia philosophiae · [I §§45–46](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=clarissima%20quidem%20in%20eo%20est%20ista%20perceptio%20doloris>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-022) · [本章](../../corpus/systems/Descartes.md)

The sufferer perceives pain vividly, yet commonly mixes that perception with an obscure judgment about what is in the painful part. Descartes uses this case to explain why clarity can occur without distinctness. His definition of distinct perception in §45 requires clarity and excludes obscure admixtures.

> clarissima quidem in eo est ista perceptio doloris

*Application*

pain perception of pain · attribution judgment about what is in the affected part · contains includes as a component of what is perceived · clear vivid disclosure · distinct free of obscure admixture

**Formal logic**

```text
∀ (J : 𝒰) (j : Judgment J) (contains : J ⟶ J ⟶ Prop), (∀ x, j.distinct x ⟶ j.clear
x) ⟶ (∀ x y, j.distinct x ⟶ contains x y ⟶ j.clear y) ⟶ ∀ (pain attribution : J),
j.clear pain ⟶ contains pain attribution ⟶ ¬ j.clear attribution ⟶ pain ≠
attribution ∧ ¬ j.distinct pain ∧ ¬ (∀ x, j.clear x ⟶ j.distinct x) ∧ (∀ x,
j.distinct x ⟶ j.clear x)
```

**Back-translation**

Suppose distinct perceptions are clear and contain only clear elements. If the perception of pain is clear but includes an obscure attribution, it differs from that attribution and lacks distinctness. Clarity can then occur without distinctness, while distinctness still requires clarity.

**Scope of the reconstruction**

The obscure judgment about the affected body is represented separately. Inclusion models the confusion described in §46. No general rule of assent is required.

[Lean 4 · painWithoutDistinction](../../corpus/chapters/Descartes.lean#L241)

```lean
theorem painWithoutDistinction {J : Type} (j : Judgment J)
    (contains : J → J → Prop)
    (clarity : ∀ x, j.distinct x → j.clear x)
    (separation : ∀ x y, j.distinct x → contains x y → j.clear y)
    (pain attribution : J) (vivid : j.clear pain)
    (mixed : contains pain attribution) (obscure : ¬ j.clear attribution) :
    pain ≠ attribution ∧ ¬ j.distinct pain ∧
    ¬ (∀ x, j.clear x → j.distinct x) ∧ (∀ x, j.distinct x → j.clear x)
```

## DSC-023

**Inseparability without actual instances**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 p. 80 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=montem%20cui%20desit%20vallis>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-023) · [本章](../../corpus/systems/Descartes.md)

Descartes grants the force of the mountain example. Thinking of a mountain brings a valley with it. Even if they occur together in every scenario considered, the actual scenario may contain neither. The test concerns the inference from this kind of inseparability to existence.

> montem cui desit vallis

*Countermodel*

Bool scenarios · peak mountain present · valley valley present · real actual scenario

**Formal logic**

```text
∃ peak valley real : 𝔹 ⟶ Prop, (∀ w, peak w ↔ valley w) ∧ (∃ w, peak w) ∧ (∃ w, real
w) ∧ ¬ ∃ w, real w ∧ peak w
```

**Back-translation**

There can be two scenarios, each containing a mountain exactly when it contains a valley, with at least one mountain scenario and at least one actual scenario. No actual scenario contains a mountain.

**Scope of the reconstruction**

The scenarios test a move from inseparability in thought to existence. Their designation as actual is supplied independently.

[Lean 4 · mountainAndValley](../../corpus/chapters/Descartes.lean#L255)

```lean
theorem mountainAndValley :
    ∃ peak valley real : Bool → Prop, (∀ w, peak w ↔ valley w) ∧
      (∃ w, peak w) ∧ (∃ w, real w) ∧ ¬ ∃ w, real w ∧ peak w
```

## DSC-024

**The force assigned to necessary existence**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 80–82 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=thesauro>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-024) · [本章](../../corpus/systems/Descartes.md)

When thinking of a supremely perfect being, Descartes takes himself to be committed to every perfection, including existence. The formalization assigns necessary existence a particular force in moving from an essential attribute to actual instantiation. The last premise makes this reading visible.

> thesauro

*Bridge test*

N natures · P attributes · g divine nature · e necessary existence · essential belongs to a nature · there instantiated

**Formal logic**

```text
∀ (N P : 𝒰) (g : N) (e : P) (perfection : P ⟶ Prop) (essential : N ⟶ P ⟶ Prop)
(there : N ⟶ Prop), (∀ p, perfection p ⟶ essential g p) ⟶ (perfection e) ⟶ (∀ n,
essential n e ⟶ there n) ⟶ essential g e ∧ there g
```

**Back-translation**

If every perfection is essential to the divine nature, necessary existence is a perfection and any nature with that essential attribute is instantiated, necessary existence is essential to the divine nature and that nature is instantiated.

**Scope of the reconstruction**

The last premise gives necessary existence its special force. Its philosophical justification is left visible.

[Lean 4 · necessaryExistence](../../corpus/chapters/Descartes.lean#L263)

```lean
theorem necessaryExistence {N P : Type} (g : N) (e : P) (perfection : P → Prop)
    (essential : N → P → Prop) (there : N → Prop)
    (supreme : ∀ p, perfection p → essential g p) (positive : perfection e)
    (force : ∀ n, essential n e → there n) : essential g e ∧ there g
```

## DSC-025

**Dropping the passage from essence to actuality**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 80–81 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=inseparabilem>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-025) · [本章](../../corpus/systems/Descartes.md)

Descartes argues that the necessity belonging to the thing determines thought. To test that claim, the model retains the attribution of all the listed properties to a nature while allowing only a different nature to be instantiated. It shows exactly what is left open on removing the last premise of DSC-024.

> inseparabilem

*Countermodel*

true divine candidate · false another nature · Unit the existence predicate as an attribute · there actual instantiation

**Formal logic**

```text
∃ essential : 𝔹 ⟶ Unit ⟶ Prop, ∃ there : 𝔹 ⟶ Prop, (∀ p, essential true p) ∧ (∃ n,
there n) ∧ ¬ there true
```

**Back-translation**

Among two natures and a single attribute, the designated nature can have every listed attribute essentially while some nature is instantiated and the designated one is uninstantiated.

**Scope of the reconstruction**

The test removes the premise connecting essential existence to actual instantiation. A different nature supplies the actual instance.

[Lean 4 · withoutExistentialForce](../../corpus/chapters/Descartes.lean#L270)

```lean
theorem withoutExistentialForce :
    ∃ essential : Bool → Unit → Prop, ∃ there : Bool → Prop,
      (∀ p, essential true p) ∧ (∃ n, there n) ∧ ¬ there true
```

## DSC-026

**Truth of a faithfully remembered demonstration**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 84–86 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=recorder%20me%20clare%20et%20distincte%20perspexisse>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-026) · [本章](../../corpus/systems/Descartes.md)

The meditator may cease to attend to the steps of a demonstration and still remember having seen them clearly. The reconstruction relates that memory to the earlier perception. Applying the guarantee to that earlier act presupposes fidelity about the character of the evidence.

> recorder me clare et distincte perspexisse

*Conditional inference*

recalls remembering prior evidence · accurate fidelity of recollection · Illuminated evidence at the original act · right truth

Uses [DSC-018](#dsc-018)

Used by [DSC-041](#dsc-041)

**Formal logic**

```text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Veracious m) ⟶ (∀ c, m.actual c ⟶
(∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶ m.deceives c) ⟶ ∀ (recalls :
J ⟶ Prop), (∀ x, recalls x ⟶ Illuminated j x) ⟶ ∀ x, recalls x ⟶ j.right x
```

**Back-translation**

Suppose an actual perfect nondeceiver exists and any false clear and distinct perception would make every actual perfect being deceptive. If every recalled judgment was originally perceived clearly and distinctly, every recalled judgment is true.

**Scope of the reconstruction**

The evidence is indexed to the original judgment. Fidelity of present recollection is stipulated.

[Lean 4 · rememberedProof](../../corpus/chapters/Descartes.lean#L276)

```lean
theorem rememberedProof {C P J : Type} (m : Origin C P) (j : Judgment J)
    (god : Veracious m)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c)
    (recalls : J → Prop) (accurate : ∀ x, recalls x → Illuminated j x) :
    ∀ x, recalls x → j.right x
```

## DSC-027

**Current recollection without the former evidence**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 84–86 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=memoria%20judicii%20ante%20facti>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-027) · [本章](../../corpus/systems/Descartes.md)

Descartes distinguishes recalling a past judgment from recalling having perceived its grounds clearly. In this test, one remembered judgment did have the relevant evidence and another was false. A guarantee restricted to clear and distinct perceptions is consistent with both memories.

> memoria judicii ante facti

*Countermodel*

recalls apparent memory · Illuminated earlier clear and distinct perception · right truth

**Formal logic**

```text
∃ j : Judgment 𝔹, ∃ recalls : 𝔹 ⟶ Prop, Guarantee j ∧ (∃ x, recalls x ∧ Illuminated
j x) ∧ (∃ x, recalls x ∧ ¬ j.right x)
```

**Back-translation**

In a pair of judgments every clear and distinct content can be true while one recollection concerns such a content and another recollection concerns a false content.

**Scope of the reconstruction**

Recall here reports a judgment, with no universal guarantee about recollection of its grounds.

[Lean 4 · ungroundedRecall](../../corpus/chapters/Descartes.lean#L285)

```lean
theorem ungroundedRecall :
    ∃ j : Judgment Bool, ∃ recalls : Bool → Prop, Guarantee j ∧
      (∃ x, recalls x ∧ Illuminated j x) ∧ (∃ x, recalls x ∧ ¬ j.right x)
```

## DSC-028

**Separate existence and real distinction**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 97–98 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=potest%20saltem%20a%20Deo%20seorsim%20poni>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-028) · [本章](../../corpus/systems/Descartes.md)

The meditator understands himself as thinking and unextended, and body as extended and unthinking. Divine power is taken to make separate realization possible wherever a clear and distinct separate conception is available. Either direction of separation precludes identity.

> potest saltem a Deo seorsim poni

*Conditional inference*

W possible arrangements · X candidates · conceiveApart clear separate conception · present exists in an arrangement

**Formal logic**

```text
∀ (X W : 𝒰) (conceiveApart : X ⟶ X ⟶ Prop) (present : W ⟶ X ⟶ Prop) (mind body : X),
(∀ x y, conceiveApart x y ⟶ ∃ w, present w x ∧ ¬ present w y) ⟶ (conceiveApart mind
body) ⟶ (conceiveApart body mind) ⟶ mind ≠ body ∧ (∃ w, present w mind ∧ ¬ present w
body) ∧ (∃ w, present w body ∧ ¬ present w mind)
```

**Back-translation**

Suppose that whenever one thing is clearly and distinctly conceived apart from another, some possible arrangement contains the first without the second. If mind and body can each be conceived in this way apart from the other, they differ. One arrangement contains mind without body and another contains body without mind.

**Scope of the reconstruction**

The first premise, named power in Lean, represents the appeal to divine power. The two arrangements must differ because they give opposite answers about which of mind and body is present.

[Lean 4 · separateSubstances](../../corpus/chapters/Descartes.lean#L294)

```lean
theorem separateSubstances {X W : Type} (conceiveApart : X → X → Prop)
    (present : W → X → Prop) (mind body : X)
    (power : ∀ x y, conceiveApart x y → ∃ w, present w x ∧ ¬ present w y)
    (thought : conceiveApart mind body) (extension : conceiveApart body mind) :
    mind ≠ body ∧ (∃ w, present w mind ∧ ¬ present w body) ∧
    (∃ w, present w body ∧ ¬ present w mind)
```

## DSC-029

**From sensory reception to another agent**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 99–100 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=me%20non%20cooperante>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-029) · [本章](../../corpus/systems/Descartes.md)

The use of a passive faculty for receiving ideas requires an active faculty producing them. The active faculty presupposes no act of understanding. The ideas arise without my cooperation, often even against my will. Excluding a source in the thinker requires an additional assumption about how such a source would work, particularly in view of the earlier possibility in DSC-013.

> me non cooperante

*Conditional inference*

makes produces the sensory idea · requiresIntellection production presupposes an act of understanding · cooperate I cooperate in producing the idea · receiving active source required

Used by [DSC-030](#dsc-030)

**Formal logic**

```text
∀ (X : 𝒰) (ego : X) (makes : X ⟶ Prop) (requiresIntellection cooperate : Prop), (∃
x, makes x) ⟶ (makes ego ⟶ requiresIntellection ∨ cooperate) ⟶ (¬
requiresIntellection ∧ ¬ cooperate) ⟶ ∃ x, makes x ∧ x ≠ ego
```

**Back-translation**

Suppose the sensory idea has a producer. If I produced it, its production would presuppose an act of understanding or involve my cooperation. Since it presupposes no act of understanding and I do not cooperate, some producer differs from me.

**Scope of the reconstruction**

The condition on my own production excludes the involuntary, unknown internal faculty entertained earlier. The condition needs an account of mental activity.

[Lean 4 · activeOther](../../corpus/chapters/Descartes.lean#L306)

```lean
theorem activeOther {X : Type} (ego : X) (makes : X → Prop)
    (requiresIntellection cooperate : Prop) (receiving : ∃ x, makes x)
    (mental : makes ego → requiresIntellection ∨ cooperate)
    (unbidden : ¬ requiresIntellection ∧ ¬ cooperate) :
    ∃ x, makes x ∧ x ≠ ego
```

## DSC-030

**The corporeal source of sensory ideas**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 99–100 · III, p. 58 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=magnam%20propensionem%20ad%20credendum>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-030) · [本章](../../corpus/systems/Descartes.md)

Descartes finds a strong inclination to ascribe sensory ideas to bodies and no faculty for detecting a wholesale substitution of another source. The reconstruction states precisely when allowing the inclination to mislead would count as divine deception. It concludes that some corporeal source exists while leaving the accuracy of particular sensations open.

> magnam propensionem ad credendum

*Conditional inference*

m causal model from III · makes produces ideas · inclined tendency to attribute them to bodies · corrector faculty to detect a substitute · risk deception condition · requiresIntellection production presupposes an act of understanding · cooperate I cooperate in producing the idea · bodily corporeal nature

Uses [DSC-017](#dsc-017) · [DSC-029](#dsc-029)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p,
m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has c p) ⟶
∀ (makes bodily : C ⟶ Prop) (requiresIntellection cooperate inclined corrector :
Prop), (∃ x, makes x) ⟶ (makes m.ego ⟶ requiresIntellection ∨ cooperate) ⟶ (¬
requiresIntellection ∧ ¬ cooperate) ⟶ (inclined) ⟶ (¬ corrector) ⟶ (∀ x, makes x ⟶
m.actual x) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ inclined ⟶ ¬ corrector ⟶ (∃ x,
makes x ∧ x ≠ m.ego) ⟶ (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) ⟶ m.deceives c) ⟶ ∃
x, makes x ∧ m.actual x ∧ bodily x ∧ x ≠ m.ego
```

**Back-translation**

Suppose the idea of the infinite represents every perfection and has an original source. Every such source is actual and possesses them all. I lack a perfection, as does any deceiver. Sensory ideas have a producer, and every producer is actual. If I produced them, their production would presuppose an act of understanding or involve my cooperation. Neither condition holds. I am inclined to ascribe them to bodies and lack a means of correction. In these circumstances, if having an external producer but no external bodily producer would implicate every actual perfect being in deceit, some actual bodily producer differs from me.

**Scope of the reconstruction**

The deception condition concerns the wholesale origin of sensory ideas and leaves the accuracy of particular qualities open. The perfect source of the idea of infinity and the producer of sensory ideas play distinct logical roles.

[Lean 4 · actualBodies](../../corpus/chapters/Descartes.lean#L317)

```lean
theorem actualBodies {C P : Type} (m : Origin C P)
    (adequacy : Adequate m) (source : ∃ c, m.original c)
    (allP : ∀ p, m.represents p) (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p)
    (makes bodily : C → Prop) (requiresIntellection cooperate inclined corrector : Prop)
    (receiving : ∃ x, makes x) (mental : makes m.ego → requiresIntellection ∨ cooperate)
    (unbidden : ¬ requiresIntellection ∧ ¬ cooperate) (bias : inclined) (blind : ¬ corrector)
    (origin : ∀ x, makes x → m.actual x)
    (risk : ∀ c, m.actual c → (∀ p, m.has c p) → inclined → ¬ corrector →
      (∃ x, makes x ∧ x ≠ m.ego) →
      (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) → m.deceives c) :
    ∃ x, makes x ∧ m.actual x ∧ bodily x ∧ x ≠ m.ego
```

## DSC-031

**Against the model of a detached pilot**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 p. 102 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=nauta%20adest%20navigio>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-031) · [本章](../../corpus/systems/Descartes.md)

A pilot observes damage to his ship. The meditator feels pain when injured. The proposed account of mere intellectual registration excludes that felt response, so the occurrence of pain with injury counts against it. Explaining the union of mind and body takes further work.

> nauta adest navigio

*Conditional inference*

injury bodily damage · pain felt pain · pilotOnly purely intellectual registration

**Formal logic**

```text
∀ (E : 𝒰) (injury pain : E ⟶ Prop) (pilotOnly : Prop), (pilotOnly ⟶ ∀ e, injury e ⟶
¬ pain e) ⟶ (∃ e, injury e ∧ pain e) ⟶ ¬ pilotOnly
```

**Back-translation**

If the detached-pilot account excludes pain whenever there is injury, an injury accompanied by pain rules out that account.

**Scope of the reconstruction**

The premise identifies the limitation of mere observation. A positive account of bodily union needs more.

[Lean 4 · moreThanPilot](../../corpus/chapters/Descartes.lean#L336)

```lean
theorem moreThanPilot {E : Type} (injury pain : E → Prop)
    (pilotOnly : Prop) (detached : pilotOnly → ∀ e, injury e → ¬ pain e)
    (felt : ∃ e, injury e ∧ pain e) : ¬ pilotOnly
```

## DSC-032

**The same pain with a different site of injury**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 111, 113–114 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=nervi%20a%20pede%20ad%20cerebrum>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-032) · [本章](../../corpus/systems/Descartes.md)

A disturbance farther along the nerve can produce the cerebral motion usually caused by injury to the foot. If the same motion elicits the same sensation, pain felt in the foot can accompany different sites of injury. The argument leaves the usual reliability of the sensation untouched.

> nervi a pede ad cerebrum

*Application*

W episodes · B cerebral motions · S sensations · foot injury to the foot · test diagnosis from sensation

Uses [DSC-005](#dsc-005)

**Formal logic**

```text
∀ (W B S : 𝒰) (brain : W ⟶ B) (sensation : B ⟶ S) (foot : W ⟶ Prop) (a b : W),
(brain a = brain b) ⟶ (foot a) ⟶ (¬ foot b) ⟶ (¬ ∃ test : S ⟶ Prop, ∀ w, test
(sensation (brain w)) ↔ foot w)
```

**Back-translation**

Whenever two episodes have the same brain motion and differ about foot injury, a sensation determined by that motion cannot by itself decide foot injury correctly in every episode.

**Scope of the reconstruction**

A common sensation function is assumed. Ordinary diagnostic success remains compatible with this failure in a pair.

[Lean 4 · misleadingPain](../../corpus/chapters/Descartes.lean#L342)

```lean
theorem misleadingPain {W B S : Type} (brain : W → B) (sensation : B → S)
    (foot : W → Prop) (a b : W) (same : brain a = brain b)
    (wound : foot a) (elsewhere : ¬ foot b) :
    ¬ ∃ test : S → Prop, ∀ w, test (sensation (brain w)) ↔ foot w
```

## DSC-033

**Memory extends the marks available for waking**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 114–116 · I, p. 10 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=cum%20tota%20reliqua%20vita%20connecto>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-033) · [本章](../../corpus/systems/Descartes.md)

At the end of Meditation VI, Descartes calls on memory to connect what he perceives with the rest of his life. Given his premise about dreams, this continuity distinguishes the episodes left alike by present appearance. Checking the truth of particular perceptions also brings the senses and intellect into play.

> cum tota reliqua vita connecto

*Interpretive model*

seen immediate appearance · joined integration with the rest of life · breaks dreams lack this connection

Uses [DSC-005](#dsc-005)

**Formal logic**

```text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking joined : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶
(joined a) ⟶ (¬ waking b) ⟶ (∀ w, ¬ waking w ⟶ ¬ joined w) ⟶ (waking a ∧ (¬ ∃ test :
S ⟶ Prop, ∀ w, test (seen w) ↔ waking w) ∧ joined a ∧ ¬ joined b)
```

**Back-translation**

Suppose two episodes have the same appearances. The first connects with the rest of life, the second is not a waking episode, and no episode outside waking life has this connection. Then the first is a waking episode, no test of appearances alone identifies every waking episode and excludes every other, and only the first of the pair has this connection.

**Scope of the reconstruction**

Continuity is a sufficient mark under the no-dream premise. The proof leaves waking episodes with incomplete memories open.

[Lean 4 · widerEvidence](../../corpus/chapters/Descartes.lean#L349)

```lean
theorem widerEvidence {W S : Type} (seen : W → S) (waking joined : W → Prop)
    (a b : W) (same : seen a = seen b) (continuous : joined a)
    (dream : ¬ waking b) (breaks : ∀ w, ¬ waking w → ¬ joined w) :
    waking a ∧ (¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w) ∧
    joined a ∧ ¬ joined b
```

## DSC-034

**No extended space devoid of all body**

René Descartes · Principia philosophiae · [II §§10–11, 16–17](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Repugnare%20ut%20detur>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-034) · [本章](../../corpus/systems/Descartes.md)

The Principles identifies the extension of internal place with that of body. The reconstruction expresses the dependence of extension on a corporeal bearer as a premise. The excluded vacuum is a region devoid of all substance, including matter too subtle to be perceived.

> Repugnare ut detur

*Conditional inference*

space internal place · extended spatial extension · body corporeal substance · fills bearer in that place

**Formal logic**

```text
∀ (R X : 𝒰) (space : R ⟶ Prop) (extended : R ⟶ Prop) (body : X ⟶ Prop) (fills : X ⟶
R ⟶ Prop), (∀ r, space r ⟶ extended r) ⟶ (∀ r, extended r ⟶ ∃ x, body x ∧ fills x r)
⟶ ¬ ∃ r, space r ∧ ¬ ∃ x, body x ∧ fills x r
```

**Back-translation**

If all space is extended and every extended region has a corporeal occupant, no region of space is empty of bodies.

**Scope of the reconstruction**

The dependence of extension on a bodily bearer is a premise. Imperceptible matter counts as a possible occupant.

[Lean 4 · noVacuum](../../corpus/chapters/Descartes.lean#L359)

```lean
theorem noVacuum {R X : Type} (space : R → Prop) (extended : R → Prop)
    (body : X → Prop) (fills : X → R → Prop)
    (identity : ∀ r, space r → extended r)
    (subject : ∀ r, extended r → ∃ x, body x ∧ fills x r) :
    ¬ ∃ r, space r ∧ ¬ ∃ x, body x ∧ fills x r
```

## DSC-035

**Persistence across unimpeded observations**

René Descartes · Principia philosophiae · [II §37](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=statu%20perseueret>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-035) · [本章](../../corpus/systems/Descartes.md)

Descartes takes a simple and undivided thing to persist in its state so far as it can. The reconstruction samples one body at successive times. Repeated application of the local persistence rule yields agreement with the initial state whenever every step from the initial observation to the one in question is free of outside intervention.

> statu perseueret

*Interpretive model*

S states · state sampled state of one simple body · impact external intervention · law one-step persistence

Used by [DSC-036](#dsc-036)

**Formal logic**

```text
∀ (S : 𝒰) (state : ℕ ⟶ S) (impact : ℕ ⟶ Prop), (∀ t, ¬ impact t ⟶ state (t+1) =
state t) ⟶ ∀ (n : ℕ), (∀ t, t < n ⟶ ¬ impact t) ⟶ state n = state 0
```

**Back-translation**

Suppose the sampled state is preserved over any step free of outside intervention. If all steps before a chosen observation are free of intervention, its state equals the initial state.

**Scope of the reconstruction**

Discrete sampling and the choice of state variables determine what counts as persistence.

[Lean 4 · inertia](../../corpus/chapters/Descartes.lean#L368)

```lean
theorem inertia {S : Type} (state : Nat → S) (impact : Nat → Prop)
    (law : ∀ t, ¬ impact t → state (t+1) = state t) (n : Nat)
    (quiet : ∀ t, t < n → ¬ impact t) : state n = state 0
```

## DSC-036

**A change of state points to an intervention**

René Descartes · Principia philosophiae · [II §§37–38](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=proiecta%20perseuerent%20aliquandiu%20in%20motu>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-036) · [本章](../../corpus/systems/Descartes.md)

A projectile continues after leaving the thrower’s hand and is gradually slowed by air or another fluid. Applied in reverse, the persistence argument locates some intervention between launch and an observed change. The inference alone cannot identify the intervening body.

> proiecta perseuerent aliquandiu in motu

*Application*

impact external intervention · state sampled state · n last observation · change difference from launch

Uses [DSC-035](#dsc-035)

**Formal logic**

```text
∀ (S : 𝒰) (state : ℕ ⟶ S) (impact : ℕ ⟶ Prop), (∀ t, ¬ impact t ⟶ state (t+1) =
state t) ⟶ ∀ (n : ℕ), (state n ≠ state 0) ⟶ ∃ t, t < n ∧ impact t
```

**Back-translation**

Suppose the sampled state stays the same over every step free of outside intervention. If a later observation differs from the initial state, some earlier step involved outside intervention.

**Scope of the reconstruction**

The intervention need not be identified or unique. Persistence between sampled times is beyond this model.

[Lean 4 · interruptedFlight](../../corpus/chapters/Descartes.lean#L377)

```lean
theorem interruptedFlight {S : Type} (state : Nat → S) (impact : Nat → Prop)
    (law : ∀ t, ¬ impact t → state (t+1) = state t) (n : Nat)
    (change : state n ≠ state 0) : ∃ t, t < n ∧ impact t
```

## DSC-037

**Independent grounds under a rule that presupposes the entire proof**

René Descartes · Principia philosophiae · [I §§13, 17–18, 29–30 · Med. III, 1641 pp. 34–35, 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=authorem%20originis>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-037) · [本章](../../corpus/systems/Descartes.md)

The Principles describes assurance during attention and the return of doubt when attention lapses. The formal test introduces a particular rule for borrowing support from a proof of divine veracity. Since that rule already requires finite support for every input, following its premise for the very input in question must eventually reach independent support. This result depends on the stipulated rule.

> authorem originis

*Interpretive model*

Ground inputs of nonDeception · free independent warrant · memory recalled input · Licensed finite derivation by direct warrant or the disputed rule

Used by [DSC-038](#dsc-038) · [DSC-039](#dsc-039) · [DSC-040](#dsc-040)

**Formal logic**

```text
∀ (free memory : Ground ⟶ Prop) (p : Ground), (Licensed free memory p ↔ free p)
```

**Back-translation**

For any distribution of independent grounds and memories, each input has a finite licensed derivation exactly when it has independent warrant.

**Scope of the reconstruction**

The recursive rule already calls for a derivation of every input, including the very input sought. The equivalence tests that rule.

[Lean 4 · independentInput](../../corpus/chapters/Descartes.lean#L406)

```lean
theorem independentInput (free memory : Ground → Prop) (p : Ground) :
    Licensed free memory p ↔ free p
```

## DSC-038

**The causal premise and the remaining grounds in two periods of attention**

René Descartes · Principia philosophiae · [I §13 · Med. III, 1641 p. 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=non%20potest%20semper%20ad%20illas%20attendere>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-038) · [本章](../../corpus/systems/Descartes.md)

Descartes reports difficulty recalling the reason why the idea of a more perfect being requires a more perfect cause. In a constructed schedule, attention first takes in causal adequacy and later the other four inputs. Every input gets attention once. Neither phase by itself supplies independent support for the entire list.

> non potest semper ad illas attendere

*Constructed schedule*

focus false causal adequacy alone · focus true remaining inputs · Licensed finite support

Uses [DSC-037](#dsc-037)

**Formal logic**

```text
(∀ p, ∃ t, focus t p) ∧ (∃ p, focus true p) ∧ ¬ ∃ t, ∀ p, Licensed (focus t) (focus
false) p
```

**Back-translation**

Consider attention to causal adequacy alone followed by attention to the other four inputs. Every input receives attention at some stage and at least one at the second stage. Neither stage licenses all five, even with the first stage available in memory.

**Scope of the reconstruction**

These five inputs and their distribution are chosen to illustrate what a lapse of attention can remove.

[Lean 4 · dividedAttention](../../corpus/chapters/Descartes.lean#L422)

```lean
theorem dividedAttention :
    (∀ p, ∃ t, focus t p) ∧ (∃ p, focus true p) ∧
    ¬ ∃ t, ∀ p, Licensed (focus t) (focus false) p
```

## DSC-039

**Retaining the causal premise in the two-stage example**

René Descartes · Principia philosophiae · [I §13 · Med. III, 1641 p. 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=ad%20praemissas%2C%20ex%20quibus%20ea%20deduxit>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-039) · [本章](../../corpus/systems/Descartes.md)

In the schedule of DSC-038 the only ground absent from the second phase is causal adequacy. Retaining that ground independently completes the list. The equivalence records the consequence of this allocation of attention. Descartes gives no such timetable.

> ad praemissas, ex quibus ea deduxit

*Consequence of the schedule in DSC-038*

kept retained on independent grounds · adequacy causal condition · focus two stages of attention

Uses [DSC-037](#dsc-037)

Used by [DSC-043](#dsc-043)

**Formal logic**

```text
∀ (kept : Ground ⟶ Prop), ((∀ p, Licensed (λ q ↦ focus true q ∨ (focus false q ∧
kept q)) (focus false) p) ↔ kept .adequacy)
```

**Back-translation**

For any choice of what is independently retained from attention to causal adequacy alone, the next stage, which attends to the four other inputs, licenses all five exactly when adequacy is independently retained.

**Scope of the reconstruction**

The other four are already attended to. Changing their distribution can change the retention requirement.

[Lean 4 · retentionThreshold](../../corpus/chapters/Descartes.lean#L436)

```lean
theorem retentionThreshold (kept : Ground → Prop) :
    (∀ p, Licensed (fun q => focus true q ∨ (focus false q ∧ kept q)) (focus false) p)
    ↔ kept .adequacy
```

## DSC-040

**From independently warranted inputs to a nondeceiver**

René Descartes · Principia philosophiae · [I §§17–18, 29 · Med. III, 1641 pp. 42–44, 48, 58 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Archetypus>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-040) · [本章](../../corpus/systems/Descartes.md)

Descartes uses the example of an intricate machine to ask what must be in the cause of an idea. The reconstruction combines this demand of adequacy with the other inputs to the argument for a perfect nondeceiver. It requires independent grounds to be sound before their availability can establish the conclusion.

> Archetypus

*Conditional inference*

Holds truth of a specified input · sound local truth of independent inputs · Veracious an actual perfect nondeceiver

Uses [DSC-017](#dsc-017) · [DSC-037](#dsc-037)

Used by [DSC-041](#dsc-041) · [DSC-042](#dsc-042) · [DSC-043](#dsc-043)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P) (free memory : Ground ⟶ Prop), (∀ p, Licensed free
memory p) ⟶ (∀ p, free p ⟶ Holds m p) ⟶ Veracious m
```

**Back-translation**

If every input is licensed and every independently warranted input is true in a given causal model, that model has an actual perfect nondeceiver.

**Scope of the reconstruction**

The conclusion inherits both the finite licensing rule and the soundness assumption for independent inputs.

[Lean 4 · groundedVeracity](../../corpus/chapters/Descartes.lean#L451)

```lean
theorem groundedVeracity {C P : Type} (m : Origin C P) (free memory : Ground → Prop)
    (proof : ∀ p, Licensed free memory p)
    (sound : ∀ p, free p → Holds m p) : Veracious m
```

## DSC-041

**Faithful recollection across the alternatives left open**

René Descartes · Principia philosophiae · [I §§13, 30 · Med. V, 1641 pp. 84–86 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=suspectae>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-041) · [本章](../../corpus/systems/Descartes.md)

Meditation V claims that a remembered clear demonstration can resist later doubt. Here each surviving alternative preserves both the soundness of the grounds and the accuracy of recollection about the earlier perception. This yields truth across the alternatives. The result depends on how those alternatives were selected.

> suspectae

*Conditional inference*

live alternatives left open · actual included case · j earlier judgment · link attribution to a perfect creator · accurate faithful recollection

Uses [DSC-026](#dsc-026) · [DSC-040](#dsc-040)

**Formal logic**

```text
∀ (W C P J : 𝒰) (live : W ⟶ Prop) (actual : W), (live actual) ⟶ ∀ (m : W ⟶ Origin C
P) (j : W ⟶ Judgment J) (free memory : Ground ⟶ Prop), (∀ p, Licensed free memory p)
⟶ (∀ w, live w ⟶ ∀ p, free p ⟶ Holds (m w) p) ⟶ (∀ w, live w ⟶ ∀ c, (m w).actual c ⟶
(∀ p, (m w).has c p) ⟶ ∀ x, Illuminated (j w) x ⟶ ¬ (j w).right x ⟶ (m w).deceives
c) ⟶ ∀ (recalls : J ⟶ Prop), (∀ w, live w ⟶ ∀ x, recalls x ⟶ Illuminated (j w) x) ⟶
∀ x, recalls x ⟶ (j actual).right x ∧ ¬ ∃ w, live w ∧ ¬ (j w).right x
```

**Back-translation**

Include the actual case among the live alternatives. Suppose every input is licensed and the independently warranted inputs hold in every live alternative. In each such alternative, a false clear and distinct perception would make every actual perfect being deceptive, and each recalled judgment was perceived clearly and distinctly. Every recalled judgment is true in the actual case and false in no live alternative.

**Scope of the reconstruction**

The same recalled contents and warranted inputs are held fixed. The result depends on which alternatives remain live.

[Lean 4 · laterWarrant](../../corpus/chapters/Descartes.lean#L460)

```lean
theorem laterWarrant {W C P J : Type} (live : W → Prop)
    (actual : W) (included : live actual) (m : W → Origin C P)
    (j : W → Judgment J) (free memory : Ground → Prop)
    (proof : ∀ p, Licensed free memory p)
    (sound : ∀ w, live w → ∀ p, free p → Holds (m w) p)
    (link : ∀ w, live w → ∀ c, (m w).actual c → (∀ p, (m w).has c p) →
      ∀ x, Illuminated (j w) x → ¬ (j w).right x → (m w).deceives c)
    (recalls : J → Prop) (accurate : ∀ w, live w → ∀ x, recalls x → Illuminated (j w) x) :
    ∀ x, recalls x → (j actual).right x ∧ ¬ ∃ w, live w ∧ ¬ (j w).right x
```

## DSC-042

**Two cases differing on causal adequacy alone among the inputs**

René Descartes · Principia philosophiae · [I §§17–18, 29 · Med. III, 1641 pp. 42–44 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=qualiscumque>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-042) · [本章](../../corpus/systems/Descartes.md)

The machine example distinguishes the idea of an artifice from its formal or eminent possession in the cause. Vary that possession for one represented perfection. In the resulting two models the other four grounds agree, and only one model supplies a perfect nondeceiver. This checks the role of adequacy within the selected list.

> qualiscumque

*Countermodel*

causalCase b the one perfection is always represented, its candidate source possesses it exactly when b holds · Holds truth of an input · Veracious actual perfect nondeceiver

Uses [DSC-040](#dsc-040)

Used by [DSC-043](#dsc-043) · [DSC-044](#dsc-044)

**Formal logic**

```text
∀ (b : 𝔹), ((∀ p, p ≠ Ground.adequacy ⟶ Holds (causalCase b) p) ∧ (Holds (causalCase
b) .adequacy ↔ b = true) ∧ (Veracious (causalCase b) ↔ b = true))
```

**Back-translation**

Both models have an original source, represent every perfection, leave me deficient in one and require deceivers to lack one. Causal adequacy holds exactly in the model where the source possesses the sole perfection. The existence of an actual perfect nondeceiver has the same condition.

**Scope of the reconstruction**

One represented perfection is enough for this variation. Its possession changes while representation remains fixed.

[Lean 4 · causalVariation](../../corpus/chapters/Descartes.lean#L488)

```lean
theorem causalVariation (b : Bool) :
    (∀ p, p ≠ Ground.adequacy → Holds (causalCase b) p) ∧
    (Holds (causalCase b) .adequacy ↔ b = true) ∧
    (Veracious (causalCase b) ↔ b = true)
```

## DSC-043

**When the interrupted proof excludes the adverse case**

René Descartes · Principia philosophiae · [I §§13, 17–18, 29 · Med. III, 1641 p. 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=demonstrationes%20componit>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-043) · [本章](../../corpus/systems/Descartes.md)

Combine the invented schedule with the pair of models just considered. The case lacking causal adequacy survives every remaining condition if the first phase supplies no independent support later. For this pair, retaining the missing ground exactly matches the exclusion of that case.

> demonstrationes componit

*Bridge test*

kept independent retention · focus stages of attention · causalCase two alternatives · Licensed finite support

Uses [DSC-039](#dsc-039) · [DSC-040](#dsc-040) · [DSC-042](#dsc-042)

**Formal logic**

```text
∀ (kept : Ground ⟶ Prop), ((∀ p, Licensed (λ q ↦ focus true q ∨ (focus false q ∧
kept q)) (focus false) p) ↔ (∀ b, (∀ p, focus true p ∨ (focus false p ∧ kept p) ⟶
Holds (causalCase b) p) ⟶ Veracious (causalCase b)))
```

**Back-translation**

For any retention policy, the two-stage schedule licenses all five inputs exactly when each of the two specified models satisfying the available inputs contains an actual perfect nondeceiver.

**Scope of the reconstruction**

For the reverse implication the model lacking causal adequacy shows why that input matters. In a different family this test requires a model satisfying the available inputs while lacking an actual perfect nondeceiver whenever adequacy is missing.

[Lean 4 · alternativesAfterInterruption](../../corpus/chapters/Descartes.lean#L516)

```lean
theorem alternativesAfterInterruption (kept : Ground → Prop) :
    (∀ p, Licensed (fun q => focus true q ∨ (focus false q ∧ kept q)) (focus false) p)
    ↔ (∀ b, (∀ p, focus true p ∨ (focus false p ∧ kept p) → Holds (causalCase b) p) →
        Veracious (causalCase b))
```

## DSC-044

**Spontaneous assent with the causal premise left open**

René Descartes · Principia philosophiae · [I §43 · §§17–18, 30 · Med. III, 1641 pp. 34–35 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=sponte%20assentiamur>)

[逐条核读](../../corpus/notes/entries/17-Descartes.md#dsc-044) · [本章](../../corpus/systems/Descartes.md)

Descartes describes spontaneous assent during clear perception and also explains its reliability by reference to divine veracity. This test grants the assent in both models while varying the truth of the causal adequacy premise. In the adverse model no perfect source exists, so the condition concerning such a source holds vacuously. The comparison tests assent considered on its own.

> sponte assentiamur

*Countermodel*

j judgments about the five inputs · assent acceptance · right truth · Guarantee reliability under clear and distinct perception

Uses [DSC-018](#dsc-018) · [DSC-042](#dsc-042)

**Formal logic**

```text
∃ j : 𝔹 ⟶ Judgment Ground, (∀ b p, Illuminated (j b) p ∧ (j b).assent p ∧ ((j
b).right p ↔ Holds (causalCase b) p)) ∧ (∀ b c, (causalCase b).actual c ⟶ (∀ p,
(causalCase b).has c p) ⟶ ∀ x, Illuminated (j b) x ⟶ ¬ (j b).right x ⟶ (causalCase
b).deceives c) ∧ Veracious (causalCase true) ∧ Guarantee (j true) ∧ ¬ Veracious
(causalCase false) ∧ ¬ (j false).right .adequacy
```

**Back-translation**

There are two judgment tables. In each, every input is marked clear and distinct, receives assent and is true exactly when it holds in the corresponding causal model. In each model, any false clear and distinct judgment would make every actual perfect being a deceiver. The affirmative model has an actual perfect nondeceiver and the guarantee. The other has no such nondeceiver and its judgment affirming adequacy is false.

**Scope of the reconstruction**

In the adverse model there is no actual perfect being to whom the deception condition could apply. The condition therefore holds vacuously even though the judgment affirming adequacy is false.

[Lean 4 · convictionWithoutWarrant](../../corpus/chapters/Descartes.lean#L538)

```lean
theorem convictionWithoutWarrant :
    ∃ j : Bool → Judgment Ground,
      (∀ b p, Illuminated (j b) p ∧ (j b).assent p ∧
        ((j b).right p ↔ Holds (causalCase b) p)) ∧
      (∀ b c, (causalCase b).actual c → (∀ p, (causalCase b).has c p) →
        ∀ x, Illuminated (j b) x → ¬ (j b).right x → (causalCase b).deceives c) ∧
      Veracious (causalCase true) ∧ Guarantee (j true) ∧
      ¬ Veracious (causalCase false) ∧ ¬ (j false).right .adequacy
```
