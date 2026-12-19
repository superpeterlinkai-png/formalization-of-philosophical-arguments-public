# Aristotle

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Branches and proof paths](../STRUCTURE.md#aristotle)

[ARI-001](#ari-001) · [ARI-002](#ari-002) · [ARI-003](#ari-003) · [ARI-004](#ari-004) · [ARI-005](#ari-005) · [ARI-006](#ari-006) · [ARI-007](#ari-007) · [ARI-008](#ari-008)

[ARI-009](#ari-009) · [ARI-010](#ari-010) · [ARI-011](#ari-011) · [ARI-012](#ari-012) · [ARI-013](#ari-013) · [ARI-014](#ari-014) · [ARI-015](#ari-015) · [ARI-016](#ari-016)

[ARI-017](#ari-017) · [ARI-018](#ari-018) · [ARI-019](#ari-019) · [ARI-020](#ari-020) · [ARI-021](#ari-021) · [ARI-022](#ari-022) · [ARI-023](#ari-023) · [ARI-024](#ari-024)

[ARI-025](#ari-025) · [ARI-026](#ari-026) · [ARI-027](#ari-027) · [ARI-028](#ari-028) · [ARI-029](#ari-029) · [ARI-030](#ari-030) · [ARI-031](#ari-031) · [ARI-032](#ari-032)

[ARI-033](#ari-033) · [ARI-034](#ari-034) · [ARI-035](#ari-035) · [ARI-036](#ari-036) · [ARI-037](#ari-037) · [ARI-038](#ari-038) · [ARI-039](#ari-039) · [ARI-040](#ari-040)

[ARI-041](#ari-041) · [ARI-042](#ari-042) · [ARI-043](#ari-043) · [ARI-044](#ari-044) · [ARI-045](#ari-045) · [ARI-046](#ari-046) · [ARI-047](#ari-047) · [ARI-048](#ari-048)

[ARI-049](#ari-049) · [ARI-050](#ari-050)

## ARI-001

**Four positions relative to subjects**

Aristotle · Κατηγορίαι · [2, 1a20–1b9](<https://aristotle.johnhboyer.com/Cat/book/1/>)

> grammar

*Interpretive model*

P said of · I present in · a, b truth values for having some subject of each kind

**Formal logic**

```text
∃ P I : (𝔹 × 𝔹) ⟶ (𝔹 × 𝔹) ⟶ Prop, (∀ x y, P x y ⟶ ¬ I x y) ∧ ∀ a b : 𝔹, ∃ x, ((∃ y,
P x y) ↔ a = true) ∧ ((∃ y, I x y) ↔ b = true)
```

[Lean 4 · fourPositions](../../corpus/chapters/Aristotle.lean#L15)

```lean
theorem fourPositions :
    ∃ P I : (Bool × Bool) → (Bool × Bool) → Prop,
      (∀ x y, P x y → ¬ I x y) ∧
      ∀ a b : Bool, ∃ x, ((∃ y, P x y) ↔ a = true) ∧ ((∃ y, I x y) ↔ b = true)
```

## ARI-002

**How a body can be called white**

Aristotle · Κατηγορίαι · [5, 2a11–14, 2a19–34](<https://aristotle.johnhboyer.com/Cat/book/1/>)

> colour

*Conditional inference*

P said of · I present in · D definition applicable · Primary neither said of nor present in any subject

**Formal logic**

```text
∀ (X : 𝒰) (P I D : X ⟶ X ⟶ Prop), (∀ a x, P a x ⟶ D a x) ⟶ (∀ a x, I a x ⟶ ¬ D a x)
⟶ ∀ (a x : X), (I a x) ⟶ ¬ P a x ∧ ¬ Primary P I a
```

[Lean 4 · definitionBarrier](../../corpus/chapters/Aristotle.lean#L27)

```lean
theorem definitionBarrier {X : Type} (P I D : X → X → Prop)
    (said : ∀ a x, P a x → D a x) (inhering : ∀ a x, I a x → ¬ D a x)
    (a x : X) (h : I a x) : ¬ P a x ∧ ¬ Primary P I a
```

## ARI-003

**Dependence on primary substances**

Aristotle · Κατηγορίαι · [5, 2a34–2b6](<https://aristotle.johnhboyer.com/Cat/book/1/>)

> primary substances

*Conditional inference*

E actual · P said of · I present in · Primary neither relation to any subject

**Formal logic**

```text
∀ (X : 𝒰) (P I : X ⟶ X ⟶ Prop) (E : X ⟶ Prop), (∀ a, E a ⟶ ¬ Primary P I a ⟶ ∃ x, E
x ∧ Primary P I x ∧ (P a x ∨ I a x)) ⟶ (¬ ∃ x, E x ∧ Primary P I x) ⟶ ¬ ∃ x, E x
```

[Lean 4 · dependence](../../corpus/chapters/Aristotle.lean#L33)

```lean
theorem dependence {X : Type} (P I : X → X → Prop) (E : X → Prop)
    (ground : ∀ a, E a → ¬ Primary P I a →
      ∃ x, E x ∧ Primary P I x ∧ (P a x ∨ I a x))
    (missing : ¬ ∃ x, E x ∧ Primary P I x) : ¬ ∃ x, E x
```

## ARI-004

**From genus through species to the individual**

Aristotle · Κατηγορίαι · [3, 1b10–15 and 5, 3a33–3b5](<https://aristotle.johnhboyer.com/Cat/book/1/>)

> animal

*Conditional inference*

g genus · s species · x individual · P said of · I present in · Primary individual subject

**Formal logic**

```text
∀ (X : 𝒰) (P I : X ⟶ X ⟶ Prop), (∀ a b c, P a b ⟶ P b c ⟶ P a c) ⟶ ∀ (g s x : X), (P
g s) ⟶ (P s x) ⟶ (Primary P I x) ⟶ P g x ∧ g ≠ x ∧ s ≠ x
```

[Lean 4 · genusAndSubject](../../corpus/chapters/Aristotle.lean#L41)

```lean
theorem genusAndSubject {X : Type} (P I : X → X → Prop)
    (chain : ∀ a b c, P a b → P b c → P a c)
    (g s x : X) (gs : P g s) (sx : P s x) (base : Primary P I x) :
    P g x ∧ g ≠ x ∧ s ≠ x
```

## ARI-005

**A shared predicate and a thing’s own substance**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Ζ.13, 1038b8–16](<https://aristotle.johnhboyer.com/Meta/book/7/>)

> peculiar

*Conditional inference*

B u y means u belongs to y · S u x means u is the substance peculiar to x · a, b distinct bearers

**Formal logic**

```text
∀ (X : 𝒰) (B S : X ⟶ X ⟶ Prop), (∀ u x, S u x ⟶ ∀ y, B u y ⟶ y = x) ⟶ ∀ (u a b : X),
(B u a) ⟶ (B u b) ⟶ (a ≠ b) ⟶ ¬ ∃ x, S u x
```

[Lean 4 · commonAndPeculiar](../../corpus/chapters/Aristotle.lean#L50)

```lean
theorem commonAndPeculiar {X : Type} (B S : X → X → Prop)
    (peculiar : ∀ u x, S u x → ∀ y, B u y → y = x)
    (u a b : X) (ua : B u a) (ub : B u b) (ab : a ≠ b) : ¬ ∃ x, S u x
```

## ARI-006

**Universal negative conversion**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a5–7, 14–17](<https://aristotle.johnhboyer.com/APr/book/1/>)

> στερητικὴ

*Direct inference*

Apart S P no S is P

Used by [ARI-014](#ari-014) · [ARI-015](#ari-015) · [ARI-016](#ari-016)

**Formal logic**

```text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Apart S P) ⟶ Apart P S
```

[Lean 4 · convertE](../../corpus/chapters/Aristotle.lean#L62)

```lean
theorem convertE {X : Type} {S P : X → Prop} (h : Apart S P) : Apart P S
```

## ARI-007

**Particular affirmative conversion**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a10–12, 20–22](<https://aristotle.johnhboyer.com/APr/book/1/>)

> καταφατικὴν

*Direct inference*

Meet S P some S is P

Used by [ARI-008](#ari-008) · [ARI-022](#ari-022) · [ARI-023](#ari-023) · [ARI-025](#ari-025)

**Formal logic**

```text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Meet S P) ⟶ Meet P S
```

[Lean 4 · convertI](../../corpus/chapters/Aristotle.lean#L65)

```lean
theorem convertI {X : Type} {S P : X → Prop} (h : Meet S P) : Meet P S
```

## ARI-008

**Limited conversion and existential import**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a7–9, 17–19](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἡδονήν

*Conditional inference*

Each S P every S is P · Meet P S some P is S · w subject witness

Uses [ARI-007](#ari-007)

Used by [ARI-019](#ari-019) · [ARI-020](#ari-020)

**Formal logic**

```text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Each S P) ⟶ (∃ x, S x) ⟶ Meet P S
```

[Lean 4 · convertA](../../corpus/chapters/Aristotle.lean#L69)

```lean
theorem convertA {X : Type} {S P : X → Prop} (h : Each S P) (w : ∃ x, S x) :
    Meet P S
```

## ARI-009

**The failure of particular negative conversion**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a12–13, 22–26](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ζῷον

*Countermodel*

S animal · P human · Miss S P some S is not P

**Formal logic**

```text
∃ S P : 𝔹 ⟶ Prop, (∃ x, P x) ∧ Miss S P ∧ ¬ Miss P S
```

[Lean 4 · noOConversion](../../corpus/chapters/Aristotle.lean#L74)

```lean
theorem noOConversion :
    ∃ S P : Bool → Prop, (∃ x, P x) ∧ Miss S P ∧ ¬ Miss P S
```

## ARI-010

**Barbara (AAA–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 25b32–40](<https://aristotle.johnhboyer.com/APr/book/1/>)

> κατηγορεῖσθαι

*Direct inference*

S minor · M middle · P major · Each S P every S is P

Used by [ARI-017](#ari-017) · [ARI-026](#ari-026) · [ARI-043](#ari-043) · [ARI-044](#ari-044) · [ARI-045](#ari-045) · [ARI-047](#ari-047)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Each S M) ⟶ Each S P
```

[Lean 4 · barbara](../../corpus/chapters/Aristotle.lean#L81)

```lean
theorem barbara {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Each S M) :
    Each S P
```

## ARI-011

**Celarent (EAE–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 25b40–26a2](<https://aristotle.johnhboyer.com/APr/book/1/>)

> μηδενὸς

*Direct inference*

S minor · M middle · P major · Each all · Apart none

Used by [ARI-014](#ari-014) · [ARI-015](#ari-015)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Each S M) ⟶ Apart S P
```

[Lean 4 · celarent](../../corpus/chapters/Aristotle.lean#L84)

```lean
theorem celarent {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Each S M) :
    Apart S P
```

## ARI-012

**Darii (AII–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 26a23–25](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ὑπαρχέτω

*Direct inference*

S minor · M middle · P major · Each all · Meet some

Used by [ARI-019](#ari-019) · [ARI-022](#ari-022) · [ARI-023](#ari-023)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Meet S M) ⟶ Meet S P
```

[Lean 4 · darii](../../corpus/chapters/Aristotle.lean#L87)

```lean
theorem darii {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Meet S M) :
    Meet S P
```

## ARI-013

**Ferio (EIO–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 26a25–28](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ὥρισται

*Direct inference*

S minor · M middle · P major · Apart none · Meet some · Miss some not

Used by [ARI-016](#ari-016) · [ARI-020](#ari-020) · [ARI-025](#ari-025)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Meet S M) ⟶ Miss S P
```

[Lean 4 · ferio](../../corpus/chapters/Aristotle.lean#L92)

```lean
theorem ferio {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Meet S M) :
    Miss S P
```

## ARI-014

**Cesare (EAE–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a5–8](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἀντιστρέφει

*Reduction*

S minor · M middle · P major · Each all · Apart none

Uses [ARI-006](#ari-006) · [ARI-011](#ari-011)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart P M) ⟶ (Each S M) ⟶ Apart S P
```

[Lean 4 · cesare](../../corpus/chapters/Aristotle.lean#L97)

```lean
theorem cesare {X : Type} {S M P : X → Prop} (major : Apart P M) (minor : Each S M) :
    Apart S P
```

## ARI-015

**Camestres (AEE–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a9–14](<https://aristotle.johnhboyer.com/APr/book/1/>)

> γεγένηται

*Reduction*

S minor · M middle · P major · Each all · Apart none

Uses [ARI-006](#ari-006) · [ARI-011](#ari-011)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each P M) ⟶ (Apart S M) ⟶ Apart S P
```

[Lean 4 · camestres](../../corpus/chapters/Aristotle.lean#L100)

```lean
theorem camestres {X : Type} {S M P : X → Prop} (major : Each P M) (minor : Apart S M) :
    Apart S P
```

## ARI-016

**Festino (EIO–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a32–36](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ὑπέκειτο

*Reduction*

S minor · M middle · P major · Apart none · Meet some · Miss some not

Uses [ARI-006](#ari-006) · [ARI-013](#ari-013)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart P M) ⟶ (Meet S M) ⟶ Miss S P
```

[Lean 4 · festino](../../corpus/chapters/Aristotle.lean#L103)

```lean
theorem festino {X : Type} {S M P : X → Prop} (major : Apart P M) (minor : Meet S M) :
    Miss S P
```

## ARI-017

**Baroco (AOO–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a36–27b3](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ὑπέκειτο

*Reduction*

S minor · M middle · P major · Each all · Miss some not

Uses [ARI-010](#ari-010)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each P M) ⟶ (Miss S M) ⟶ Miss S P
```

[Lean 4 · baroco](../../corpus/chapters/Aristotle.lean#L107)

```lean
theorem baroco {X : Type} {S M P : X → Prop} (major : Each P M) (minor : Miss S M) :
    Miss S P
```

## ARI-018

**A shared predicate leaves the extremes undecided**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a18–20](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἀριθμός

*Countermodel*

S minor · M common predicate · P, Q alternative majors · Each all · Apart none

**Formal logic**

```text
∃ S M P Q : 𝔹 ⟶ Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧ Each S M ∧ Each P M ∧ Each Q M ∧
Each S P ∧ Apart S Q
```

[Lean 4 · middleTooWide](../../corpus/chapters/Aristotle.lean#L117)

```lean
theorem middleTooWide :
    ∃ S M P Q : Bool → Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧
    Each S M ∧ Each P M ∧ Each Q M ∧ Each S P ∧ Apart S Q
```

## ARI-019

**Darapti (AAI–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28a17–26](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἐκθέσθαι

*Reduction*

S minor · M middle · P major · Each all · Meet some · w middle witness

Uses [ARI-008](#ari-008) · [ARI-012](#ari-012)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Each M S) ⟶ (∃ x, M x) ⟶ Meet S P
```

[Lean 4 · darapti](../../corpus/chapters/Aristotle.lean#L126)

```lean
theorem darapti {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Each M S)
    (w : ∃ x, M x) : Meet S P
```

## ARI-020

**Felapton (EAO–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28a26–30](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἀντιστραφείσης

*Reduction*

S minor · M middle · P major · Each all · Apart none · Miss some not · w middle witness

Uses [ARI-008](#ari-008) · [ARI-013](#ari-013)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Each M S) ⟶ (∃ x, M x) ⟶ Miss S P
```

[Lean 4 · felapton](../../corpus/chapters/Aristotle.lean#L129)

```lean
theorem felapton {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Each M S)
    (w : ∃ x, M x) : Miss S P
```

## ARI-021

**What an empty middle removes**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28a17–26](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἐκθέσθαι

*Countermodel*

S, P inhabited extremes · M empty middle · Each all · Meet some

**Formal logic**

```text
∃ S M P : 𝔹 ⟶ Prop, (∃ x, S x) ∧ (∃ x, P x) ∧ Each M S ∧ Each M P ∧ ¬ Meet S P ∧ ¬ ∃
x, M x
```

[Lean 4 · emptyMiddle](../../corpus/chapters/Aristotle.lean#L132)

```lean
theorem emptyMiddle :
    ∃ S M P : Bool → Prop, (∃ x, S x) ∧ (∃ x, P x) ∧
      Each M S ∧ Each M P ∧ ¬ Meet S P ∧ ¬ ∃ x, M x
```

## ARI-022

**Disamis (IAI–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b5–11](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἀντιστρέφει

*Reduction*

S minor · M middle · P major · Each all · Meet some

Uses [ARI-007](#ari-007) · [ARI-012](#ari-012)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Meet M P) ⟶ (Each M S) ⟶ Meet S P
```

[Lean 4 · disamis](../../corpus/chapters/Aristotle.lean#L142)

```lean
theorem disamis {X : Type} {S M P : X → Prop} (major : Meet M P) (minor : Each M S) :
    Meet S P
```

## ARI-023

**Datisi (AII–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b11–15](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἐκθέσει

*Reduction*

S minor · M middle · P major · Each all · Meet some

Uses [ARI-007](#ari-007) · [ARI-012](#ari-012)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Meet M S) ⟶ Meet S P
```

[Lean 4 · datisi](../../corpus/chapters/Aristotle.lean#L145)

```lean
theorem datisi {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Meet M S) :
    Meet S P
```

## ARI-024

**Bocardo (OAO–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b15–21](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἀπαγωγῆς

*Direct inference*

S minor · M middle · P major · Each all · Miss some not

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Miss M P) ⟶ (Each M S) ⟶ Miss S P
```

[Lean 4 · bocardo](../../corpus/chapters/Aristotle.lean#L148)

```lean
theorem bocardo {X : Type} {S M P : X → Prop} (major : Miss M P) (minor : Each M S) :
    Miss S P
```

## ARI-025

**Ferison (EIO–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b31–35](<https://aristotle.johnhboyer.com/APr/book/1/>)

> ἀντιστραφείσης

*Reduction*

S minor · M middle · P major · Apart none · Meet some · Miss some not

Uses [ARI-007](#ari-007) · [ARI-013](#ari-013)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Meet M S) ⟶ Miss S P
```

[Lean 4 · ferison](../../corpus/chapters/Aristotle.lean#L153)

```lean
theorem ferison {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Meet M S) :
    Miss S P
```

## ARI-026

**The inference from the planets’ steady light**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a30–36](<https://aristotle.johnhboyer.com/APo/book/1/>)

> planets

*Conditional inference*

Via s m a pairs planet-to-m with m-to-a · Each universal predication · m middle · a major

Uses [ARI-010](#ari-010)

Used by [ARI-027](#ari-027) · [ARI-028](#ari-028) · [ARI-048](#ari-048) · [ARI-049](#ari-049)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X) (m a : SkyTerm), (Via s m a) ⟶ Each s.planet (s.holds a)
```

[Lean 4 · syllogism](../../corpus/chapters/Aristotle.lean#L172)

```lean
theorem syllogism {X : Type} {s : Scene X} {m a : SkyTerm} (h : Via s m a) :
    Each s.planet (s.holds a)
```

## ARI-027

**Exchange of middle and major under conversion**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a36–78b4](<https://aristotle.johnhboyer.com/APo/book/1/>)

> proximity

*Conditional inference*

Converts steady and near coextensive · Each all · holds interprets a term · steady non-twinkling

Uses [ARI-026](#ari-026)

Used by [ARI-029](#ari-029) · [ARI-030](#ari-030)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady) ⟶
Each s.planet (s.holds SkyTerm.near)) ∧ (Each s.planet (s.holds SkyTerm.near) ⟶ Each
s.planet (s.holds SkyTerm.steady))
```

[Lean 4 · exchange](../../corpus/chapters/Aristotle.lean#L177)

```lean
theorem exchange {X : Type} {s : Scene X} (h : Converts s) :
    (Each s.planet (s.holds SkyTerm.steady) → Each s.planet (s.holds SkyTerm.near)) ∧
    (Each s.planet (s.holds SkyTerm.near) → Each s.planet (s.holds SkyTerm.steady))
```

## ARI-028

**A first inference without its converse**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a32–78b4](<https://aristotle.johnhboyer.com/APo/book/1/>)

> sense-perception

*Countermodel*

Via two first-figure premises · near proximity · steady non-twinkling · Each all

Uses [ARI-026](#ari-026)

**Formal logic**

```text
∃ s : Scene 𝔹, (∃ x, s.planet x) ∧ Via s SkyTerm.steady SkyTerm.near ∧ Each s.planet
(s.holds SkyTerm.near) ∧ ¬ Via s SkyTerm.near SkyTerm.steady
```

[Lean 4 · oneWayOnly](../../corpus/chapters/Aristotle.lean#L184)

```lean
theorem oneWayOnly :
    ∃ s : Scene Bool, (∃ x, s.planet x) ∧ Via s SkyTerm.steady SkyTerm.near ∧
      Each s.planet (s.holds SkyTerm.near) ∧ ¬ Via s SkyTerm.near SkyTerm.steady
```

## ARI-029

**Two rival directions over the same observations**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a22–39](<https://aristotle.johnhboyer.com/APo/book/1/>)

> reasoned fact

*Countermodel*

Converts coextension · Fits licensed asymmetric priority on this pair · Why valid inference with that priority · steady non-twinkling

Uses [ARI-027](#ari-027)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady)) ⟶ ∃
r t : Reason, Fits s r ∧ Fits s t ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r
SkyTerm.steady SkyTerm.near ∧ Why s t SkyTerm.steady SkyTerm.near ∧ ¬ Why s t
SkyTerm.near SkyTerm.steady
```

[Lean 4 · oppositeReadings](../../corpus/chapters/Aristotle.lean#L210)

```lean
theorem oppositeReadings {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) :
    ∃ r t : Reason, Fits s r ∧ Fits s t ∧
      Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near ∧
      Why s t SkyTerm.steady SkyTerm.near ∧ ¬ Why s t SkyTerm.near SkyTerm.steady
```

## ARI-030

**Why proximity explains the steadiness of the planets**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a36–78b4](<https://aristotle.johnhboyer.com/APo/book/1/>)

> twinkle

*Conditional inference*

Converts coextension · priority near explains steady · Via valid pair of premises · Why adds priority · Fits requires asymmetry

Uses [ARI-027](#ari-027)

Used by [ARI-050](#ari-050)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady)) ⟶ ∀
(r : Reason), (Fits s r) ⟶ (r SkyTerm.near SkyTerm.steady) ⟶ Via s SkyTerm.steady
SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady
SkyTerm.near
```

[Lean 4 · priorityTest](../../corpus/chapters/Aristotle.lean#L237)

```lean
theorem priorityTest {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) {r : Reason}
    (fit : Fits s r) (priority : r SkyTerm.near SkyTerm.steady) :
    Via s SkyTerm.steady SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near
```

## ARI-031

**Explanatory priority cannot be read off two extensions**

Aristotle · Ἀναλυτικὰ ὕστερα · [II.16, 98b16–24 and I.13, 78a30–78b4](<https://aristotle.johnhboyer.com/APo/book/2/>)

> interposition

*Interpretive model*

Converts coextension · Fits asymmetric priority in one direction · d a relation taking predicate extensions alone

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ ∀ (r : Reason), (Fits s r) ⟶ (¬ ∃ d : (X ⟶
Prop) ⟶ (X ⟶ Prop) ⟶ Prop, ∀ m a, r m a ↔ d (s.holds m) (s.holds a))
```

[Lean 4 · noExtensionalReason](../../corpus/chapters/Aristotle.lean#L246)

```lean
theorem noExtensionalReason {X : Type} {s : Scene X} (h : Converts s)
    {r : Reason} (fit : Fits s r) :
    ¬ ∃ d : (X → Prop) → (X → Prop) → Prop,
      ∀ m a, r m a ↔ d (s.holds m) (s.holds a)
```

## ARI-032

**Why reciprocal support fails within one order of priority**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.3, 72b18–34 and I.2, 71b29–72a5](<https://aristotle.johnhboyer.com/APo/book/1/>)

> prior

*Conditional inference*

earlier priority in a fixed respect · strict irreflexivity · compose transitivity

Used by [ARI-034](#ari-034)

**Formal logic**

```text
∀ (X : 𝒰) (earlier : X ⟶ X ⟶ Prop) (x y : X), (∀ a, ¬ earlier a a) ⟶ (∀ a b c,
earlier a b ⟶ earlier b c ⟶ earlier a c) ⟶ (earlier x y) ⟶ ¬ earlier y x
```

[Lean 4 · priorityInOneOrder](../../corpus/chapters/Aristotle.lean#L260)

```lean
theorem priorityInOneOrder {X : Type} (earlier : X → X → Prop) (x y : X)
    (strict : ∀ a, ¬ earlier a a)
    (compose : ∀ a b c, earlier a b → earlier b c → earlier a c)
    (forward : earlier x y) : ¬ earlier y x
```

## ARI-033

**Exercise and fitness as causes in different respects**

Aristotle · Φυσικὴ ἀκρόασις · [II.3, 194b23–195a11](<https://aristotle.johnhboyer.com/Phys/book/2/>)

> hard work

*Interpretive model*

C k x y means x causes y under role k · false exertion · true fitness · source origin of change · goal end · OneSense asymmetry per role

Used by [ARI-034](#ari-034)

**Formal logic**

```text
∃ C : Role ⟶ 𝔹 ⟶ 𝔹 ⟶ Prop, OneSense C ∧ C Role.source false true ∧ C Role.goal true
false
```

[Lean 4 · crossedCauses](../../corpus/chapters/Aristotle.lean#L277)

```lean
theorem crossedCauses :
    ∃ C : Role → Bool → Bool → Prop, OneSense C ∧
    C Role.source false true ∧ C Role.goal true false
```

## ARI-034

**What is lost when causal roles are erased**

Aristotle · Φυσικὴ ἀκρόασις · [II.3, 195a4–11](<https://aristotle.johnhboyer.com/Phys/book/2/>)

> reciprocally

*Countermodel*

C role-indexed causes · OneSense asymmetry within each role · e a single strict transitive order

Uses [ARI-032](#ari-032) · [ARI-033](#ari-033)

**Formal logic**

```text
∃ C : Role ⟶ 𝔹 ⟶ 𝔹 ⟶ Prop, OneSense C ∧ ¬ ∃ e : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ k x y, C k x y ⟶ e
x y) ∧ (∀ x, ¬ e x x) ∧ (∀ x y z, e x y ⟶ e y z ⟶ e x z)
```

[Lean 4 · eraseRoles](../../corpus/chapters/Aristotle.lean#L291)

```lean
theorem eraseRoles :
    ∃ C : Role → Bool → Bool → Prop, OneSense C ∧
    ¬ ∃ e : Bool → Bool → Prop, (∀ k x y, C k x y → e x y) ∧
      (∀ x, ¬ e x x) ∧ (∀ x y z, e x y → e y z → e x z)
```

## ARI-035

**The time and respect of incompatible predications**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Γ.3, 1005b19–22](<https://aristotle.johnhboyer.com/Meta/book/4/>)

> same respect

*Conditional inference*

A attribution and D denial for one fixed subject and predicate · T times · R respects · Qualified forbids overlap at identical indices

**Formal logic**

```text
∀ (T R : 𝒰) (A D : T ⟶ R ⟶ Prop), (Qualified A D) ⟶ ∀ (t u : T) (r s : R), (A t r) ⟶
(D u s) ⟶ ¬ (t = u ∧ r = s)
```

[Lean 4 · scopeOfOpposition](../../corpus/chapters/Aristotle.lean#L305)

```lean
theorem scopeOfOpposition {T R : Type} (A D : T → R → Prop) (q : Qualified A D)
    (t u : T) (r s : R) (yes : A t r) (no : D u s) : ¬ (t = u ∧ r = s)
```

## ARI-036

**Opposite attributions after a change of index**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Γ.3, 1005b19–22 and Categories 5, 4a10–21](<https://aristotle.johnhboyer.com/Meta/book/4/>)

> same time

*Countermodel*

A attribution · D denial · first Boolean time · second Boolean respect · Qualified no overlap at one pair

**Formal logic**

```text
∃ A D : 𝔹 ⟶ 𝔹 ⟶ Prop, Qualified A D ∧ A false false ∧ D true false ∧ D false true
```

[Lean 4 · changeOfIndex](../../corpus/chapters/Aristotle.lean#L310)

```lean
theorem changeOfIndex :
    ∃ A D : Bool → Bool → Prop, Qualified A D ∧ A false false ∧
      D true false ∧ D false true
```

## ARI-037

**An unexercised but retained craft**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Θ.3, 1046b29–1047a4](<https://aristotle.johnhboyer.com/Meta/book/9/>)

> builder

*Conditional inference*

craft ability to build · work actual building · later s t time t is later · lost loss over an interval · Each all

**Formal logic**

```text
∀ (T : 𝒰) (craft work : T ⟶ Prop) (later lost : T ⟶ T ⟶ Prop), (∀ s t, later s t ⟶
craft s ⟶ ¬ lost s t ⟶ craft t) ⟶ ∀ (s t : T), (later s t) ⟶ (craft s) ⟶ (¬ lost s
t) ⟶ (¬ work t) ⟶ craft t ∧ ¬ Each craft work
```

[Lean 4 · idleBuilder](../../corpus/chapters/Aristotle.lean#L319)

```lean
theorem idleBuilder {T : Type} (craft work : T → Prop) (later lost : T → T → Prop)
    (retain : ∀ s t, later s t → craft s → ¬ lost s t → craft t)
    (s t : T) (after : later s t) (trained : craft s) (unlost : ¬ lost s t) (pause : ¬ work t) :
    craft t ∧ ¬ Each craft work
```

## ARI-038

**Uninterrupted activity with alternating agents**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Λ.6, 1071b12–22, 1072a7–12](<https://aristotle.johnhboyer.com/Meta/book/12/>)

> constant cycle

*Countermodel*

active x t agent x acts at t · Bool two agents · Nat successive phases

**Formal logic**

```text
∃ active : 𝔹 ⟶ ℕ ⟶ Prop, (∀ t, ∃ x, active x t) ∧ ¬ (∃ x, ∀ t, active x t)
```

[Lean 4 · alternatingMovers](../../corpus/chapters/Aristotle.lean#L328)

```lean
theorem alternatingMovers :
    ∃ active : Bool → Nat → Prop,
      (∀ t, ∃ x, active x t) ∧ ¬ (∃ x, ∀ t, active x t)
```

## ARI-039

**A uniform principle and the possible interruption of its act**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Λ.6, 1071b12–22](<https://aristotle.johnhboyer.com/Meta/book/12/>)

> essence is potency

*Conditional inference*

T admissible circumstances · active x t x acts in t · potency x essence merely potential · interrupt possible non-activity

**Formal logic**

```text
∀ (X T : 𝒰) (active : X ⟶ T ⟶ Prop) (potency : X ⟶ Prop), (∃ x, ∀ t, active x t) ⟶
(∀ x, potency x ⟶ ∃ t, ¬ active x t) ⟶ ∃ x, (∀ t, active x t) ∧ ¬ potency x
```

[Lean 4 · uniformSource](../../corpus/chapters/Aristotle.lean#L338)

```lean
theorem uniformSource {X T : Type} (active : X → T → Prop) (potency : X → Prop)
    (constantSource : ∃ x, ∀ t, active x t)
    (interrupt : ∀ x, potency x → ∃ t, ¬ active x t) :
    ∃ x, (∀ t, active x t) ∧ ¬ potency x
```

## ARI-040

**Finite pursuits can terminate at different ends**

Aristotle · Ἠθικὰ Νικομάχεια · [I.1–2, 1094a6–22 and I.7, 1097a20–30](<https://aristotle.johnhboyer.com/EN/book/1/>)

> ἄπειρον

*Countermodel*

F x y x pursued for the sake of y · Terminal no further end · Reaches identity or F · two independent pairs

**Formal logic**

```text
∃ F : (𝔹 × 𝔹) ⟶ (𝔹 × 𝔹) ⟶ Prop, (∀ x y, F x y ⟶ Terminal F y) ∧ (∃ x y, F x y) ∧ (∀
x, ∃ y, Reaches F x y ∧ Terminal F y) ∧ ¬ ∃ y, ∀ x, Reaches F x y
```

[Lean 4 · distinctEnds](../../corpus/chapters/Aristotle.lean#L354)

```lean
theorem distinctEnds :
    ∃ F : (Bool × Bool) → (Bool × Bool) → Prop,
      (∀ x y, F x y → Terminal F y) ∧ (∃ x y, F x y) ∧
      (∀ x, ∃ y, Reaches F x y ∧ Terminal F y) ∧ ¬ ∃ y, ∀ x, Reaches F x y
```

## ARI-041

**Uniqueness under a common ordering of ends**

Aristotle · Ἠθικὰ Νικομάχεια · [I.2, 1094a18–22 and I.7, 1097a25–1097b6](<https://aristotle.johnhboyer.com/EN/book/1/>)

> τέλος

*Conditional inference*

itself chosen for itself · Terminal no further end · Reaches identity or pursuit for the sake of g

Used by [ARI-042](#ari-042)

**Formal logic**

```text
∀ (X : 𝒰) (F : X ⟶ X ⟶ Prop) (itself : X ⟶ Prop) (g : X), (itself g) ⟶ (Terminal F
g) ⟶ (∀ x, Reaches F x g) ⟶ (∀ x, (itself x ∧ Terminal F x) ↔ x = g)
```

[Lean 4 · ultimateEnd](../../corpus/chapters/Aristotle.lean#L374)

```lean
theorem ultimateEnd {X : Type} (F : X → X → Prop) (itself : X → Prop) (g : X)
    (own : itself g) (finality : Terminal F g) (ordered : ∀ x, Reaches F x g) :
    ∀ x, (itself x ∧ Terminal F x) ↔ x = g
```

## ARI-042

**What can be chosen both for itself and for happiness**

Aristotle · Ἠθικὰ Νικομάχεια · [I.7, 1097a30–1097b6](<https://aristotle.johnhboyer.com/EN/book/1/>)

> τιμὴν

*Conditional inference*

g happiness · h another intrinsically chosen good · F pursuit for the sake of · Terminal no further end

Uses [ARI-041](#ari-041)

**Formal logic**

```text
∀ (X : 𝒰) (F : X ⟶ X ⟶ Prop) (itself : X ⟶ Prop) (g h : X), (itself g) ⟶ (Terminal F
g) ⟶ (∀ x, Reaches F x g) ⟶ (itself h) ⟶ (h ≠ g) ⟶ F h g ∧ ¬ Terminal F h
```

[Lean 4 · subordinateGood](../../corpus/chapters/Aristotle.lean#L384)

```lean
theorem subordinateGood {X : Type} (F : X → X → Prop) (itself : X → Prop)
    (g h : X) (own : itself g) (finality : Terminal F g) (ordered : ∀ x, Reaches F x g)
    (intrinsic : itself h) (different : h ≠ g) : F h g ∧ ¬ Terminal F h
```

## ARI-043

**Removing bronze and isosceles from the subject of the angle theorem**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.4, 73b25–74a3 and I.5, 74a35–74b3](<https://aristotle.johnhboyer.com/APo/book/1/>)

> brazen

*Conditional inference*

B bronze isosceles triangles · I isosceles triangles · T triangles · F figures · P angle sum of two right angles · Miss counterexample · LimitAt universal here but not at the next level

Uses [ARI-010](#ari-010)

**Formal logic**

```text
∀ (X : 𝒰) (B I T F P : X ⟶ Prop), (Each B I) ⟶ (Each I T) ⟶ (Each T F) ⟶ (Each T P)
⟶ (Miss F P) ⟶ Each B P ∧ ¬ LimitAt B I P ∧ ¬ LimitAt I T P ∧ LimitAt T F P
```

[Lean 4 · removeQualifications](../../corpus/chapters/Aristotle.lean#L398)

```lean
theorem removeQualifications {X : Type} {B I T F P : X → Prop}
    (bronze : Each B I) (isosceles : Each I T) (figure : Each T F)
    (angleSum : Each T P) (square : Miss F P) :
    Each B P ∧ ¬ LimitAt B I P ∧ ¬ LimitAt I T P ∧ LimitAt T F P
```

## ARI-044

**What separate proofs for every species establish**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.5, 74a25–32](<https://aristotle.johnhboyer.com/APo/book/1/>)

> each kind

*Conditional inference*

T triangles · S k one species · P angle sum of two right angles · M j candidate middle · BySpecies each species admits a middle · Each universal predication

Uses [ARI-010](#ari-010)

Used by [ARI-046](#ari-046)

**Formal logic**

```text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃
k, S k x) ⟶ (BySpecies S M P) ⟶ Each T P
```

[Lean 4 · eachBySpecies](../../corpus/chapters/Aristotle.lean#L413)

```lean
theorem eachBySpecies {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (proofs : BySpecies S M P) :
    Each T P
```

## ARI-045

**When a single middle term ranges over the whole subject**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.5, 74a25–35 and II.17, 99a1–11](<https://aristotle.johnhboyer.com/APo/book/1/>)

> same or different

*Interpretive model*

S k species · T their union · M j a fixed middle · P attribute · Each universal predication

Uses [ARI-010](#ari-010)

Used by [ARI-046](#ari-046) · [ARI-047](#ari-047)

**Formal logic**

```text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃
k, S k x) ⟶ (∀ k, Each (S k) T) ⟶ ((∃ j, Each T (M j) ∧ Each (M j) P) ↔ (∃ j, (∀ k,
Each (S k) (M j)) ∧ Each (M j) P))
```

[Lean 4 · oneMiddleBySpecies](../../corpus/chapters/Aristotle.lean#L423)

```lean
theorem oneMiddleBySpecies {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (within : ∀ k, Each (S k) T) :
    (∃ j, Each T (M j) ∧ Each (M j) P) ↔
    (∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P)
```

## ARI-046

**Three species with no common middle in the given family**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.5, 74a25–32 and II.16, 98b25–31](<https://aristotle.johnhboyer.com/APo/book/1/>)

> scalene

*Countermodel*

Species three kinds of triangle · S species predicates · T their union · M three candidate middles · P angle sum property · BySpecies local proofs · Each universal predication

Uses [ARI-044](#ari-044) · [ARI-045](#ari-045)

**Formal logic**

```text
∃ (S M : Species ⟶ Species × 𝔹 ⟶ Prop) (T P : Species × 𝔹 ⟶ Prop), (∀ k, ∃ x, S k x)
∧ (∀ x, T x ↔ ∃ k, S k x) ∧ BySpecies S M P ∧ Each T P ∧ (∃ x, ¬ P x) ∧ ¬ ∃ j, Each
T (M j) ∧ Each (M j) P
```

[Lean 4 · separateMiddles](../../corpus/chapters/Aristotle.lean#L443)

```lean
theorem separateMiddles :
    ∃ (S M : Species → Species × Bool → Prop) (T P : Species × Bool → Prop),
      (∀ k, ∃ x, S k x) ∧ (∀ x, T x ↔ ∃ k, S k x) ∧
      BySpecies S M P ∧ Each T P ∧ (∃ x, ¬ P x) ∧
      ¬ ∃ j, Each T (M j) ∧ Each (M j) P
```

## ARI-047

**The middle and the attribute across the deciduous species**

Aristotle · Ἀναλυτικὰ ὕστερα · [II.17, 99a16–29 and II.16, 98b32–38](<https://aristotle.johnhboyer.com/APo/book/2/>)

> deciduous

*Conditional inference*

S k a species such as vine · T species taken together · M j proposed middle · P shedding leaves · Each all · Miss some outside · closure all bearers included

Uses [ARI-010](#ari-010) · [ARI-045](#ari-045)

**Formal logic**

```text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃
k, S k x) ⟶ (∀ k, Each (S k) T) ⟶ (∀ k, Miss T (S k)) ⟶ (Each P T) ⟶ (∃ j, (∀ k,
Each (S k) (M j)) ∧ Each (M j) P) ⟶ (∃ j, (∀ x, T x ↔ M j x) ∧ (∀ x, M j x ↔ P x) ∧
(∀ k, Miss (M j) (S k) ∧ Miss P (S k)))
```

[Lean 4 · commensurateMiddle](../../corpus/chapters/Aristotle.lean#L474)

```lean
theorem commensurateMiddle {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (within : ∀ k, Each (S k) T)
    (proper : ∀ k, Miss T (S k)) (closure : Each P T)
    (shared : ∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P) :
    ∃ j, (∀ x, T x ↔ M j x) ∧ (∀ x, M j x ↔ P x) ∧
      (∀ k, Miss (M j) (S k) ∧ Miss P (S k))
```

## ARI-048

**A fixed syllogism across admissible circumstances**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.6, 74b5–18 and I.2, 71b9–25](<https://aristotle.johnhboyer.com/APo/book/1/>)

> necessary premisses

*Interpretive model*

W admissible circumstances · s w interpretation · m middle · a major · StableVia both premises throughout · Each universal predication

Uses [ARI-026](#ari-026)

Used by [ARI-050](#ari-050)

**Formal logic**

```text
∀ (X W : 𝒰) (s : W ⟶ Scene X) (m a : SkyTerm), (StableVia s m a) ⟶ ∀ w, Each (s
w).planet ((s w).holds a)
```

[Lean 4 · stableConclusion](../../corpus/chapters/Aristotle.lean#L493)

```lean
theorem stableConclusion {X W : Type} {s : W → Scene X} {m a : SkyTerm}
    (h : StableVia s m a) : ∀ w, Each (s w).planet ((s w).holds a)
```

## ARI-049

**A necessary conclusion with a contingent link to the middle**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.6, 74b26–39 and I.13, 78a30–36](<https://aristotle.johnhboyer.com/APo/book/1/>)

> mediating link

*Countermodel*

Bool two circumstances and two objects · steady non-twinkling · near proximity · Via premises here · StableVia premises throughout · Each universal predication

Uses [ARI-026](#ari-026)

**Formal logic**

```text
∃ s : 𝔹 ⟶ Scene 𝔹, (∀ w, ∃ x, (s w).planet x) ∧ (∀ w, ∃ x, (s w).holds
SkyTerm.steady x) ∧ (∀ w, Each ((s w).holds SkyTerm.steady) ((s w).holds
SkyTerm.near)) ∧ (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧ Via (s true)
SkyTerm.steady SkyTerm.near ∧ ¬ StableVia s SkyTerm.steady SkyTerm.near
```

[Lean 4 · contingentMiddle](../../corpus/chapters/Aristotle.lean#L500)

```lean
theorem contingentMiddle :
    ∃ s : Bool → Scene Bool,
      (∀ w, ∃ x, (s w).planet x) ∧ (∀ w, ∃ x, (s w).holds SkyTerm.steady x) ∧
      (∀ w, Each ((s w).holds SkyTerm.steady) ((s w).holds SkyTerm.near)) ∧
      (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧
      Via (s true) SkyTerm.steady SkyTerm.near ∧ ¬ StableVia s SkyTerm.steady SkyTerm.near
```

## ARI-050

**Explanatory priority when both deductions remain valid**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a22–78b4 with I.6, 74b26–32 and II.2, 90a5–11](<https://aristotle.johnhboyer.com/APo/book/1/>)

> proximate cause

*Interpretive model*

W circumstances · Converts coextension · StableVia premises throughout · Fits asymmetric priority · Why deduction with causal priority · near proximity · steady non-twinkling

Uses [ARI-030](#ari-030) · [ARI-048](#ari-048)

**Formal logic**

```text
∀ (X W : 𝒰) (s : W ⟶ Scene X) (actual : W), (∀ w, Converts (s w)) ⟶ (∀ w, Each (s
w).planet ((s w).holds SkyTerm.steady)) ⟶ ∀ (r : Reason), (Fits (s actual) r) ⟶ (r
SkyTerm.near SkyTerm.steady) ⟶ StableVia s SkyTerm.steady SkyTerm.near ∧ StableVia s
SkyTerm.near SkyTerm.steady ∧ (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧
Why (s actual) r SkyTerm.near SkyTerm.steady ∧ ¬ Why (s actual) r SkyTerm.steady
SkyTerm.near
```

[Lean 4 · stablePriority](../../corpus/chapters/Aristotle.lean#L523)

```lean
theorem stablePriority {X W : Type} {s : W → Scene X} (actual : W)
    (conversion : ∀ w, Converts (s w))
    (obs : ∀ w, Each (s w).planet ((s w).holds SkyTerm.steady))
    {r : Reason} (fit : Fits (s actual) r) (priority : r SkyTerm.near SkyTerm.steady) :
    StableVia s SkyTerm.steady SkyTerm.near ∧ StableVia s SkyTerm.near SkyTerm.steady ∧
    (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧
    Why (s actual) r SkyTerm.near SkyTerm.steady ∧
    ¬ Why (s actual) r SkyTerm.steady SkyTerm.near
```
