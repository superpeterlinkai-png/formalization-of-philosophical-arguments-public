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

[Lean 4 · orderedReview](../../corpus/chapters/Descartes.lean#L10)

```lean
theorem orderedReview {Q : Type} (part solved : Q → Prop) (rank : Q → Nat)
    (step : ∀ q, part q → (∀ r, part r → rank r < rank q → solved r) → solved q)
    (n : Nat) : ∀ q, part q → rank q ≤ n → solved q
```

## DSC-002

**Enumeration and coverage**

René Descartes · Discours de la méthode · [II, rules 2–4 (Cousin, 1824, I)](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie#:~:text=d%C3%A9nombrements>)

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

[Lean 4 · completeReview](../../corpus/chapters/Descartes.lean#L25)

```lean
theorem completeReview {Q : Type} (part required solved : Q → Prop) (rank : Q → Nat)
    (cover : ∀ q, required q → part q)
    (step : ∀ q, part q → (∀ r, part r → rank r < rank q → solved r) → solved q) :
    ∀ q, required q → solved q
```

## DSC-003

**A reason for withholding assent**

René Descartes · Discours de la méthode · [II, rule 1 (Cousin, 1824, I) · Med. I, 1641 p. 8](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie#:~:text=pr%C3%A9cipitation>)

> précipitation

*Conditional inference*

J candidate judgments · accept assent · evident sufficient evidence · doubt ground for doubt

Used by [DSC-004](#dsc-004) · [DSC-020](#dsc-020)

**Formal logic**

```text
∀ (J : 𝒰) (accept evident doubt : J ⟶ Prop), (∀ j, accept j ⟶ evident j) ⟶ (∀ j,
evident j ⟶ ¬ doubt j) ⟶ ∀ j, doubt j ⟶ ¬ accept j
```

[Lean 4 · suspend](../../corpus/chapters/Descartes.lean#L33)

```lean
theorem suspend {J : Type} (accept evident doubt : J → Prop)
    (rule : ∀ j, accept j → evident j)
    (secure : ∀ j, evident j → ¬ doubt j) :
    ∀ j, doubt j → ¬ accept j
```

## DSC-004

**A suspended judgment can be true**

René Descartes · Meditationes de prima philosophia · [Meditatio I, 1641 p. 8 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=indubitata>)

> indubitata

*Countermodel*

Bool two claims · right true content · accept accepted · evident evident · doubt open to doubt

Uses [DSC-003](#dsc-003)

**Formal logic**

```text
∃ accept evident doubt right : 𝔹 ⟶ Prop, (∀ j, accept j ⟶ evident j) ∧ (∀ j, evident
j ⟶ ¬ doubt j) ∧ (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧ right j
```

[Lean 4 · suspensionCompatibleWithTruth](../../corpus/chapters/Descartes.lean#L40)

```lean
theorem suspensionCompatibleWithTruth :
    ∃ accept evident doubt right : Bool → Prop,
    (∀ j, accept j → evident j) ∧ (∀ j, evident j → ¬ doubt j) ∧
    (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧ right j
```

## DSC-005

**No diagnostic from an identical appearance**

René Descartes · Meditationes de prima philosophia · [Meditatio I, 1641 p. 10 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=obstupescam>)

> obstupescam

*Interpretive model*

W occasions · S present appearances · seen sensory record · waking awake · test decision from the record

Used by [DSC-006](#dsc-006) · [DSC-032](#dsc-032) · [DSC-033](#dsc-033)

**Formal logic**

```text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶
(waking a) ⟶ (¬ waking b) ⟶ (¬ ∃ test : S ⟶ Prop, ∀ w, test (seen w) ↔ waking w)
```

[Lean 4 · failedMark](../../corpus/chapters/Descartes.lean#L53)

```lean
theorem failedMark {W S : Type} (seen : W → S) (waking : W → Prop) (a b : W)
    (same : seen a = seen b) (awake : waking a) (dream : ¬ waking b) :
    ¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w
```

## DSC-006

**What the dream comparison leaves intact**

René Descartes · Meditationes de prima philosophia · [Meditatio I, 1641 p. 12 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=vigilem>)

> vigilem

*Application*

a b waking and dreaming occasions · seen available marks · sum arithmetic value · answer response

Uses [DSC-005](#dsc-005)

**Formal logic**

```text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶
(waking a) ⟶ (¬ waking b) ⟶ ∀ (sum : W ⟶ ℕ), (∀ w, sum w = 2 + 3) ⟶ ((¬ ∃ test : S ⟶
Prop, ∀ w, test (seen w) ↔ waking w) ∧ (∃ answer : S ⟶ ℕ, ∀ w, answer (seen w) = sum
w ∧ sum w = 5))
```

[Lean 4 · dreamAndArithmetic](../../corpus/chapters/Descartes.lean#L61)

```lean
theorem dreamAndArithmetic {W S : Type} (seen : W → S) (waking : W → Prop) (a b : W)
    (same : seen a = seen b) (awake : waking a) (dream : ¬ waking b)
    (sum : W → Nat) (stable : ∀ w, sum w = 2 + 3) :
    (¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w) ∧
    (∃ answer : S → Nat, ∀ w, answer (seen w) = sum w ∧ sum w = 5)
```

## DSC-007

**A present act and its bearer**

René Descartes · Principia philosophiae · [I §7 · Med. II, 1641 p. 18](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Ego%20cogito>)

> Ego cogito

*Reconstruction*

A acts · T occasions · mine attributed to me · thought episode of thinking · present I exist at that time

Used by [DSC-008](#dsc-008) · [DSC-009](#dsc-009) · [DSC-012](#dsc-012)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present : T ⟶ Prop), (∀ t, ¬ present t ⟶
∀ a, thought a t ⟶ ¬ mine a t) ⟶ ∀ (t : T), (∃ a, mine a t ∧ thought a t) ⟶ present
t
```

[Lean 4 · thinkingNow](../../corpus/chapters/Descartes.lean#L71)

```lean
theorem thinkingNow {A T : Type} (mine thought : A → T → Prop) (present : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (t : T) (act : ∃ a, mine a t ∧ thought a t) : present t
```

## DSC-008

**The deceiver and the subject of doubt**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 p. 18 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=pronuntiatum>)

> pronuntiatum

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

René Descartes · Discours de la méthode · [IV, first principle (Cousin, 1824, I) · Med. II, 1641 p. 18](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Quatri%C3%A8me_partie#:~:text=pensois>)

> pensois

*Application*

deniesSelf thinking the denial of my existence · token its occurrence · present current existence

Uses [DSC-007](#dsc-007)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present deniesSelf : T ⟶ Prop), (∀ t, ¬
present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, deniesSelf t ⟶ ∃ a, mine a t ∧
thought a t) ⟶ ¬ ∃ t, deniesSelf t ∧ ¬ present t
```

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

> desinerem

*Countermodel*

Bool two times · false earlier · true later · thought I think · present I exist

**Formal logic**

```text
∃ thought present : 𝔹 ⟶ Prop, (∀ t, thought t ⟶ present t) ∧ thought false ∧ present
false ∧ ¬ present true
```

[Lean 4 · noPersistenceFromAct](../../corpus/chapters/Descartes.lean#L94)

```lean
theorem noPersistenceFromAct :
    ∃ thought present : Bool → Prop,
      (∀ t, thought t → present t) ∧ thought false ∧
      present false ∧ ¬ present true
```

## DSC-011

**A piece of wax and changing sensory profiles**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 p. 26 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=purgantur>)

> purgantur

*Interpretive model*

T observations · X objects · S qualitative profiles · piece object identified · fixed invariant profile

**Formal logic**

```text
∀ (T X S : 𝒰) (piece : T ⟶ X) (profile : T ⟶ S) (cold hot : T), (piece cold = piece
hot) ⟶ (profile cold ≠ profile hot) ⟶ ¬ ∃ fixed : X ⟶ S, ∀ t, fixed (piece t) =
profile t
```

[Lean 4 · waxProfiles](../../corpus/chapters/Descartes.lean#L101)

```lean
theorem waxProfiles {T X S : Type} (piece : T → X) (profile : T → S)
    (cold hot : T) (same : piece cold = piece hot)
    (change : profile cold ≠ profile hot) :
    ¬ ∃ fixed : X → S, ∀ t, fixed (piece t) = profile t
```

## DSC-012

**What survives an erroneous perception of wax**

René Descartes · Meditationes de prima philosophia · [Meditatio II, 1641 p. 30 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=tangam>)

> tangam

*Application*

seems apparent perception · wax wax actually there · appearance thought accompanying the seeming

Uses [DSC-007](#dsc-007)

**Formal logic**

```text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present seems wax : T ⟶ Prop), (∀ t, ¬
present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, seems t ⟶ ∃ a, mine a t ∧ thought
a t) ⟶ ∀ (t : T), (seems t) ⟶ (¬ wax t) ⟶ present t ∧ ¬ wax t
```

[Lean 4 · seemingAndBeing](../../corpus/chapters/Descartes.lean#L108)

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

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 p. 39 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=pendeant>)

> pendeant

*Countermodel*

false ego · true outside candidate · makes produces the idea · wills voluntary production

**Formal logic**

```text
∃ makes wills : 𝔹 ⟶ Prop, (∃ x, makes x) ∧ (∀ x, makes x ⟶ ¬ wills x) ∧ ¬ ∃ x, makes
x ∧ x ≠ false
```

[Lean 4 · involuntaryWithin](../../corpus/chapters/Descartes.lean#L117)

```lean
theorem involuntaryWithin :
    ∃ makes wills : Bool → Prop, (∃ x, makes x) ∧
      (∀ x, makes x → ¬ wills x) ∧ ¬ ∃ x, makes x ∧ x ≠ false
```

## DSC-014

**A represented perfection not possessed by the thinker**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 pp. 42–44 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=objectivam>)

> objectivam

*Conditional inference*

C candidate causes · P perfections · represents objective content · has formal or eminent possession · Adequate source covers content

Used by [DSC-015](#dsc-015)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ p, m.represents p ∧ ¬ m.has m.ego p)
⟶ ∀ c, m.original c ⟶ c ≠ m.ego
```

[Lean 4 · beyondFinite](../../corpus/chapters/Descartes.lean#L143)

```lean
theorem beyondFinite {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (missing : ∃ p, m.represents p ∧ ¬ m.has m.ego p) :
    ∀ c, m.original c → c ≠ m.ego
```

## DSC-015

**A single adequate source of the idea of infinity**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 pp. 43–44, 48 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=procederet>)

> procederet

*Conditional inference*

original source of the idea · actual existing cause · allP full representation · finite lack in the ego

Uses [DSC-014](#dsc-014)

Used by [DSC-017](#dsc-017)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p,
m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ ∃ c, m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has
c p
```

[Lean 4 · onePerfectSource](../../corpus/chapters/Descartes.lean#L151)

```lean
theorem onePerfectSource {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p) :
    ∃ c, m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has c p
```

## DSC-016

**Several partial causes need not give one perfect cause**

René Descartes · Meditationes de prima philosophia · [Meditatio III, 1641 pp. 55–56 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=partiales>)

> partiales

*Countermodel*

has possession · c candidate cause · p perfection · Bool two of each

**Formal logic**

```text
∃ has : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p
```

[Lean 4 · splitPerfections](../../corpus/chapters/Descartes.lean#L160)

```lean
theorem splitPerfections :
    ∃ has : Bool → Bool → Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p
```

## DSC-017

**Deception would require a defect**

René Descartes · Principia philosophiae · [I §§18, 29 · Med. III, 1641 p. 58](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=summe%20uerax>)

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

[Lean 4 · nonDeception](../../corpus/chapters/Descartes.lean#L166)

```lean
theorem nonDeception {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) : Veracious m
```

## DSC-018

**A guarantee for clear and distinct perception**

René Descartes · Principia philosophiae · [I §30 · Med. IV, 1641 p. 74](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=peruersam>)

> peruersam

*Conditional inference*

Judgment signed contents · Illuminated clear and distinct · Guarantee truth of these contents · link attribution of any failure under clear and distinct perception

Used by [DSC-020](#dsc-020) · [DSC-026](#dsc-026) · [DSC-044](#dsc-044)

**Formal logic**

```text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Veracious m) ⟶ (∀ c, m.actual c ⟶
(∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶ m.deceives c) ⟶ Guarantee j
```

[Lean 4 · clearRule](../../corpus/chapters/Descartes.lean#L190)

```lean
theorem clearRule {C P J : Type} (m : Origin C P) (j : Judgment J)
    (god : Veracious m)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c) :
    Guarantee j
```

## DSC-019

**Avoiding error by limiting assent**

René Descartes · Meditationes de prima philosophia · [Meditatio IV, 1641 pp. 70, 74 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=abstineam>)

> abstineam

*Conditional inference*

assent accepting a signed claim · right its truth · hold restraint where illumination fails

Used by [DSC-020](#dsc-020)

**Formal logic**

```text
∀ (J : 𝒰) (j : Judgment J), (Guarantee j) ⟶ (∀ x, ¬ Illuminated j x ⟶ ¬ j.assent x)
⟶ ¬ ∃ x, j.assent x ∧ ¬ j.right x
```

[Lean 4 · restraint](../../corpus/chapters/Descartes.lean#L199)

```lean
theorem restraint {J : Type} (j : Judgment J) (safe : Guarantee j)
    (hold : ∀ x, ¬ Illuminated j x → ¬ j.assent x) :
    ¬ ∃ x, j.assent x ∧ ¬ j.right x
```

## DSC-020

**From causal adequacy to the rule for judgment**

René Descartes · Meditationes de prima philosophia · [Meditatio IV, 1641 p. 74 · III, pp. 42–44, 48, 58 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=ferendis>)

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

[Lean 4 · disciplinedAssent](../../corpus/chapters/Descartes.lean#L205)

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

René Descartes · Meditationes de prima philosophia · [Meditatio IV, 1641 p. 70 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=carebo>)

> carebo

*Countermodel*

Bool two judgments · Guarantee truth where illuminated · assent endorsement · right truth

**Formal logic**

```text
∃ j : Judgment 𝔹, Guarantee j ∧ (∀ x, j.assent x ⟶ j.right x) ∧ (∃ x, Illuminated j
x) ∧ ∃ x, j.assent x ∧ ¬ Illuminated j x
```

[Lean 4 · luckyAssent](../../corpus/chapters/Descartes.lean#L218)

```lean
theorem luckyAssent :
    ∃ j : Judgment Bool, Guarantee j ∧ (∀ x, j.assent x → j.right x) ∧
      (∃ x, Illuminated j x) ∧ ∃ x, j.assent x ∧ ¬ Illuminated j x
```

## DSC-022

**A pain can be clear without being distinct**

René Descartes · Principia philosophiae · [I §§45–46](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Exemplo%20doloris>)

> Exemplo doloris

*Application*

pain perceptual judgment · clear vivid disclosure · distinct separated from an obscure attribution · rule restraint

**Formal logic**

```text
∀ (J : 𝒰) (j : Judgment J) (pain : J), (j.clear pain) ⟶ (¬ j.distinct pain) ⟶ (∀ x,
j.assent x ⟶ Illuminated j x) ⟶ (∃ x, j.clear x ∧ ¬ j.assent x) ∧ ¬ (∀ x, j.clear x
⟶ j.distinct x)
```

[Lean 4 · painWithoutDistinction](../../corpus/chapters/Descartes.lean#L225)

```lean
theorem painWithoutDistinction {J : Type} (j : Judgment J)
    (pain : J) (vivid : j.clear pain) (confusion : ¬ j.distinct pain)
    (rule : ∀ x, j.assent x → Illuminated j x) :
    (∃ x, j.clear x ∧ ¬ j.assent x) ∧ ¬ (∀ x, j.clear x → j.distinct x)
```

## DSC-023

**Inseparability without actual instances**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 p. 80 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=sophisma>)

> sophisma

*Countermodel*

Bool scenarios · peak mountain present · valley valley present · real actual scenario

**Formal logic**

```text
∃ peak valley real : 𝔹 ⟶ Prop, (∀ w, peak w ↔ valley w) ∧ (∃ w, peak w) ∧ (∃ w, real
w) ∧ ¬ ∃ w, real w ∧ peak w
```

[Lean 4 · mountainAndValley](../../corpus/chapters/Descartes.lean#L234)

```lean
theorem mountainAndValley :
    ∃ peak valley real : Bool → Prop, (∀ w, peak w ↔ valley w) ∧
      (∃ w, peak w) ∧ (∃ w, real w) ∧ ¬ ∃ w, real w ∧ peak w
```

## DSC-024

**The force assigned to necessary existence**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 80–82 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=thesauro>)

> thesauro

*Bridge test*

N natures · P attributes · g divine nature · e necessary existence · essential belongs to a nature · there instantiated

**Formal logic**

```text
∀ (N P : 𝒰) (g : N) (e : P) (perfection : P ⟶ Prop) (essential : N ⟶ P ⟶ Prop)
(there : N ⟶ Prop), (∀ p, perfection p ⟶ essential g p) ⟶ (perfection e) ⟶ (∀ n,
essential n e ⟶ there n) ⟶ essential g e ∧ there g
```

[Lean 4 · necessaryExistence](../../corpus/chapters/Descartes.lean#L242)

```lean
theorem necessaryExistence {N P : Type} (g : N) (e : P) (perfection : P → Prop)
    (essential : N → P → Prop) (there : N → Prop)
    (supreme : ∀ p, perfection p → essential g p) (positive : perfection e)
    (force : ∀ n, essential n e → there n) : essential g e ∧ there g
```

## DSC-025

**Dropping the passage from essence to actuality**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 80–81 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=inseparabilem>)

> inseparabilem

*Countermodel*

true divine candidate · false another nature · Unit the existence predicate as an attribute · there actual instantiation

**Formal logic**

```text
∃ essential : 𝔹 ⟶ Unit ⟶ Prop, ∃ there : 𝔹 ⟶ Prop, (∀ p, essential true p) ∧ (∃ n,
there n) ∧ ¬ there true
```

[Lean 4 · withoutExistentialForce](../../corpus/chapters/Descartes.lean#L249)

```lean
theorem withoutExistentialForce :
    ∃ essential : Bool → Unit → Prop, ∃ there : Bool → Prop,
      (∀ p, essential true p) ∧ (∃ n, there n) ∧ ¬ there true
```

## DSC-026

**Truth of a faithfully remembered demonstration**

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 84–86 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=collegi>)

> collegi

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

[Lean 4 · rememberedProof](../../corpus/chapters/Descartes.lean#L255)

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

René Descartes · Meditationes de prima philosophia · [Meditatio V, 1641 pp. 84–86 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=recurratque>)

> recurratque

*Countermodel*

recalls apparent memory · Illuminated earlier clear and distinct perception · right truth

**Formal logic**

```text
∃ j : Judgment 𝔹, ∃ recalls : 𝔹 ⟶ Prop, Guarantee j ∧ (∃ x, recalls x ∧ Illuminated
j x) ∧ (∃ x, recalls x ∧ ¬ j.right x)
```

[Lean 4 · ungroundedRecall](../../corpus/chapters/Descartes.lean#L264)

```lean
theorem ungroundedRecall :
    ∃ j : Judgment Bool, ∃ recalls : Bool → Prop, Guarantee j ∧
      (∃ x, recalls x ∧ Illuminated j x) ∧ (∃ x, recalls x ∧ ¬ j.right x)
```

## DSC-028

**Separate existence and real distinction**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 97–98 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> seorsim

*Conditional inference*

W possible arrangements · X candidates · conceiveApart clear separate conception · power separate realization · present exists in an arrangement

**Formal logic**

```text
∀ (X W : 𝒰) (conceiveApart : X ⟶ X ⟶ Prop) (present : W ⟶ X ⟶ Prop) (mind body : X),
(∀ x y, conceiveApart x y ⟶ ∃ w, present w x ∧ ¬ present w y) ⟶ (conceiveApart mind
body) ⟶ (conceiveApart body mind) ⟶ mind ≠ body ∧ (∃ w, present w mind ∧ ¬ present w
body) ∧ (∃ w, present w body ∧ ¬ present w mind)
```

[Lean 4 · separateSubstances](../../corpus/chapters/Descartes.lean#L273)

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

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 99–100 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=cooperante>)

> cooperante

*Conditional inference*

makes produces the sensory idea · aware prior intellection · joint cooperation · receiving active source required

Used by [DSC-030](#dsc-030)

**Formal logic**

```text
∀ (X : 𝒰) (ego : X) (makes : X ⟶ Prop) (aware joint : Prop), (∃ x, makes x) ⟶ (makes
ego ⟶ aware ∨ joint) ⟶ (¬ aware ∧ ¬ joint) ⟶ ∃ x, makes x ∧ x ≠ ego
```

[Lean 4 · activeOther](../../corpus/chapters/Descartes.lean#L285)

```lean
theorem activeOther {X : Type} (ego : X) (makes : X → Prop)
    (aware joint : Prop) (receiving : ∃ x, makes x)
    (mental : makes ego → aware ∨ joint)
    (unbidden : ¬ aware ∧ ¬ joint) :
    ∃ x, makes x ∧ x ≠ ego
```

## DSC-030

**The corporeal source of sensory ideas**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 99–100 · III, p. 58 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=propensionem>)

> propensionem

*Conditional inference*

m causal model from III · makes produces ideas · inclined tendency to attribute them to bodies · corrector faculty to detect a substitute · risk deception condition

Uses [DSC-017](#dsc-017) · [DSC-029](#dsc-029)

**Formal logic**

```text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p,
m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has c p) ⟶
∀ (makes bodily : C ⟶ Prop) (aware joint inclined corrector : Prop), (∃ x, makes x)
⟶ (makes m.ego ⟶ aware ∨ joint) ⟶ (¬ aware ∧ ¬ joint) ⟶ (inclined) ⟶ (¬ corrector) ⟶
(∀ x, makes x ⟶ m.actual x) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ inclined ⟶ ¬
corrector ⟶ (∃ x, makes x ∧ x ≠ m.ego) ⟶ (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) ⟶
m.deceives c) ⟶ ∃ x, m.actual x ∧ bodily x ∧ x ≠ m.ego
```

[Lean 4 · actualBodies](../../corpus/chapters/Descartes.lean#L296)

```lean
theorem actualBodies {C P : Type} (m : Origin C P)
    (adequacy : Adequate m) (source : ∃ c, m.original c)
    (allP : ∀ p, m.represents p) (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p)
    (makes bodily : C → Prop) (aware joint inclined corrector : Prop)
    (receiving : ∃ x, makes x) (mental : makes m.ego → aware ∨ joint)
    (unbidden : ¬ aware ∧ ¬ joint) (bias : inclined) (blind : ¬ corrector)
    (origin : ∀ x, makes x → m.actual x)
    (risk : ∀ c, m.actual c → (∀ p, m.has c p) → inclined → ¬ corrector →
      (∃ x, makes x ∧ x ≠ m.ego) →
      (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) → m.deceives c) :
    ∃ x, m.actual x ∧ bodily x ∧ x ≠ m.ego
```

## DSC-031

**Against the model of a detached pilot**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 p. 102 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=nauta>)

> nauta

*Conditional inference*

injury bodily damage · pain felt pain · pilotOnly purely intellectual registration

**Formal logic**

```text
∀ (E : 𝒰) (injury pain : E ⟶ Prop) (pilotOnly : Prop), (pilotOnly ⟶ ∀ e, injury e ⟶
¬ pain e) ⟶ (∃ e, injury e ∧ pain e) ⟶ ¬ pilotOnly
```

[Lean 4 · moreThanPilot](../../corpus/chapters/Descartes.lean#L315)

```lean
theorem moreThanPilot {E : Type} (injury pain : E → Prop)
    (pilotOnly : Prop) (detached : pilotOnly → ∀ e, injury e → ¬ pain e)
    (felt : ∃ e, injury e ∧ pain e) : ¬ pilotOnly
```

## DSC-032

**The same pain with a different site of injury**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 111, 113–114 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=porriguntur>)

> porriguntur

*Application*

W episodes · B cerebral motions · S sensations · foot injury to the foot · test diagnosis from sensation

Uses [DSC-005](#dsc-005)

**Formal logic**

```text
∀ (W B S : 𝒰) (brain : W ⟶ B) (sensation : B ⟶ S) (foot : W ⟶ Prop) (a b : W),
(brain a = brain b) ⟶ (foot a) ⟶ (¬ foot b) ⟶ (¬ ∃ test : S ⟶ Prop, ∀ w, test
(sensation (brain w)) ↔ foot w)
```

[Lean 4 · misleadingPain](../../corpus/chapters/Descartes.lean#L321)

```lean
theorem misleadingPain {W B S : Type} (brain : W → B) (sensation : B → S)
    (foot : W → Prop) (a b : W) (same : brain a = brain b)
    (wound : foot a) (elsewhere : ¬ foot b) :
    ¬ ∃ test : S → Prop, ∀ w, test (sensation (brain w)) ↔ foot w
```

## DSC-033

**Memory extends the marks available for waking**

René Descartes · Meditationes de prima philosophia · [Meditatio VI, 1641 pp. 114–116 · I, p. 10 (Buchenau, 1913)](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html#:~:text=interruptione>)

> interruptione

*Interpretive model*

seen immediate appearance · joined integration with the rest of life · breaks dreams lack this connection

Uses [DSC-005](#dsc-005)

**Formal logic**

```text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking joined : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶
(joined a) ⟶ (¬ waking b) ⟶ (∀ w, ¬ waking w ⟶ ¬ joined w) ⟶ (waking a ∧ (¬ ∃ test :
S ⟶ Prop, ∀ w, test (seen w) ↔ waking w) ∧ (∃ test : S ⟶ Prop ⟶ Prop, test (seen a)
(joined a) ∧ ¬ test (seen b) (joined b)))
```

[Lean 4 · widerEvidence](../../corpus/chapters/Descartes.lean#L328)

```lean
theorem widerEvidence {W S : Type} (seen : W → S) (waking joined : W → Prop)
    (a b : W) (same : seen a = seen b) (continuous : joined a)
    (dream : ¬ waking b) (breaks : ∀ w, ¬ waking w → ¬ joined w) :
    waking a ∧ (¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w) ∧
    (∃ test : S → Prop → Prop, test (seen a) (joined a) ∧ ¬ test (seen b) (joined b))
```

## DSC-034

**No extended space devoid of all body**

René Descartes · Principia philosophiae · [II §§10–11, 16–17](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Repugnare%20ut%20detur>)

> Repugnare ut detur

*Conditional inference*

space internal place · extended spatial extension · body corporeal substance · fills bearer in that place

**Formal logic**

```text
∀ (R X : 𝒰) (space : R ⟶ Prop) (extended : R ⟶ Prop) (body : X ⟶ Prop) (fills : X ⟶
R ⟶ Prop), (∀ r, space r ⟶ extended r) ⟶ (∀ r, extended r ⟶ ∃ x, body x ∧ fills x r)
⟶ ¬ ∃ r, space r ∧ ¬ ∃ x, body x ∧ fills x r
```

[Lean 4 · noVacuum](../../corpus/chapters/Descartes.lean#L338)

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

> statu perseueret

*Interpretive model*

S states · state sampled state of one simple body · impact external intervention · law one-step persistence

Used by [DSC-036](#dsc-036)

**Formal logic**

```text
∀ (S : 𝒰) (state : ℕ ⟶ S) (impact : ℕ ⟶ Prop), (∀ t, ¬ impact t ⟶ state (t+1) =
state t) ⟶ ∀ (n : ℕ), (∀ t, t < n ⟶ ¬ impact t) ⟶ state n = state 0
```

[Lean 4 · inertia](../../corpus/chapters/Descartes.lean#L347)

```lean
theorem inertia {S : Type} (state : Nat → S) (impact : Nat → Prop)
    (law : ∀ t, ¬ impact t → state (t+1) = state t) (n : Nat)
    (quiet : ∀ t, t < n → ¬ impact t) : state n = state 0
```

## DSC-036

**A change of state points to an intervention**

René Descartes · Principia philosophiae · [II §§37–38](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=proiecta>)

> proiecta

*Application*

impact external intervention · state sampled state · n last observation · change difference from launch

Uses [DSC-035](#dsc-035)

**Formal logic**

```text
∀ (S : 𝒰) (state : ℕ ⟶ S) (impact : ℕ ⟶ Prop), (∀ t, ¬ impact t ⟶ state (t+1) =
state t) ⟶ ∀ (n : ℕ), (state n ≠ state 0) ⟶ ∃ t, t < n ∧ impact t
```

[Lean 4 · interruptedFlight](../../corpus/chapters/Descartes.lean#L356)

```lean
theorem interruptedFlight {S : Type} (state : Nat → S) (impact : Nat → Prop)
    (law : ∀ t, ¬ impact t → state (t+1) = state t) (n : Nat)
    (change : state n ≠ state 0) : ∃ t, t < n ∧ impact t
```

## DSC-037

**Which inputs can support the first proof of divine veracity?**

René Descartes · Principia philosophiae · [I §§13, 17–18, 29–30 · Med. III, 1641 pp. 34–35, 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=authorem%20originis>)

> authorem originis

*Interpretive model*

Ground inputs of nonDeception · free independent warrant · memory recalled input · Licensed finite derivation by direct warrant or the disputed rule

Used by [DSC-038](#dsc-038) · [DSC-039](#dsc-039) · [DSC-040](#dsc-040)

**Formal logic**

```text
∀ (free memory : Ground ⟶ Prop) (p : Ground), (Licensed free memory p ↔ free p)
```

[Lean 4 · independentInput](../../corpus/chapters/Descartes.lean#L385)

```lean
theorem independentInput (free memory : Ground → Prop) (p : Ground) :
    Licensed free memory p ↔ free p
```

## DSC-038

**Attention to each premise at a different time**

René Descartes · Principia philosophiae · [I §13 · Med. III, 1641 p. 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=semper%20ad>)

> semper ad

*Countermodel*

focus false causal adequacy alone · focus true remaining inputs · Licensed finite support

Uses [DSC-037](#dsc-037)

**Formal logic**

```text
(∀ p, ∃ t, focus t p) ∧ (∃ p, focus true p) ∧ ¬ ∃ t, ∀ p, Licensed (focus t) (focus
false) p
```

[Lean 4 · dividedAttention](../../corpus/chapters/Descartes.lean#L401)

```lean
theorem dividedAttention :
    (∀ p, ∃ t, focus t p) ∧ (∃ p, focus true p) ∧
    ¬ ∃ t, ∀ p, Licensed (focus t) (focus false) p
```

## DSC-039

**The one independent retention needed in the second phase**

René Descartes · Principia philosophiae · [I §13 · Med. III, 1641 p. 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=praemissas>)

> praemissas

*Bridge test*

kept retained on independent grounds · adequacy causal condition · focus two stages of attention

Uses [DSC-037](#dsc-037)

Used by [DSC-043](#dsc-043)

**Formal logic**

```text
∀ (kept : Ground ⟶ Prop), ((∀ p, Licensed (λ q ↦ focus true q ∨ (focus false q ∧
kept q)) (focus false) p) ↔ kept .adequacy)
```

[Lean 4 · retentionThreshold](../../corpus/chapters/Descartes.lean#L415)

```lean
theorem retentionThreshold (kept : Ground → Prop) :
    (∀ p, Licensed (fun q => focus true q ∨ (focus false q ∧ kept q)) (focus false) p)
    ↔ kept .adequacy
```

## DSC-040

**From independently warranted inputs to a nondeceiver**

René Descartes · Principia philosophiae · [I §§17–18, 29 · Med. III, 1641 pp. 42–44, 48, 58 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=Archetypus>)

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

[Lean 4 · groundedVeracity](../../corpus/chapters/Descartes.lean#L430)

```lean
theorem groundedVeracity {C P : Type} (m : Origin C P) (free memory : Ground → Prop)
    (proof : ∀ p, Licensed free memory p)
    (sound : ∀ p, free p → Holds m p) : Veracious m
```

## DSC-041

**What rules out a contrary case after attention has shifted?**

René Descartes · Principia philosophiae · [I §§13, 30 · Med. V, 1641 pp. 84–86 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=suspectae>)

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

[Lean 4 · laterWarrant](../../corpus/chapters/Descartes.lean#L439)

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

> qualiscumque

*Countermodel*

causalCase b candidate source with one represented perfection iff b · Holds truth of an input · Veracious actual perfect nondeceiver

Uses [DSC-040](#dsc-040)

Used by [DSC-043](#dsc-043) · [DSC-044](#dsc-044)

**Formal logic**

```text
∀ (b : 𝔹), ((∀ p, p ≠ Ground.adequacy ⟶ Holds (causalCase b) p) ∧ (Holds (causalCase
b) .adequacy ↔ b = true) ∧ (Veracious (causalCase b) ↔ b = true))
```

[Lean 4 · causalVariation](../../corpus/chapters/Descartes.lean#L467)

```lean
theorem causalVariation (b : Bool) :
    (∀ p, p ≠ Ground.adequacy → Holds (causalCase b) p) ∧
    (Holds (causalCase b) .adequacy ↔ b = true) ∧
    (Veracious (causalCase b) ↔ b = true)
```

## DSC-043

**When the interrupted proof excludes the adverse case**

René Descartes · Principia philosophiae · [I §§13, 17–18, 29 · Med. III, 1641 p. 52 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=demonstrationes%20componit>)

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

[Lean 4 · alternativesAfterInterruption](../../corpus/chapters/Descartes.lean#L495)

```lean
theorem alternativesAfterInterruption (kept : Ground → Prop) :
    (∀ p, Licensed (fun q => focus true q ∨ (focus false q ∧ kept q)) (focus false) p)
    ↔ (∀ b, (∀ p, focus true p ∨ (focus false p ∧ kept p) → Holds (causalCase b) p) →
        Veracious (causalCase b))
```

## DSC-044

**Irresistible assent leaves the truth of an input unsettled**

René Descartes · Principia philosophiae · [I §43 · §§17–18, 30 · Med. III, 1641 pp. 34–35 (Buchenau, 1913)](<https://la.wikisource.org/wiki/Principia_philosophiae#:~:text=sponte%20assentiamur>)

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

[Lean 4 · convictionWithoutWarrant](../../corpus/chapters/Descartes.lean#L517)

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
