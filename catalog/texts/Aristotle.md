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

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-001) · [本章](../../corpus/systems/Aristotle.md)

Aristotle says “man” of an individual man and locates a particular piece of grammatical knowledge in a soul. Knowledge itself is in a soul and is said of grammar. The individual man has neither relation to a further subject. The model records these examples separately so the two subjects of knowledge remain visible.

> ἐστι τῇ ψυχῇ, καθ’ ὑποκειμένου δὲ

*Interpretive model*

predicated said of a subject · inheres present in a subject · skill a particular piece of grammatical knowledge · individual this man · Primary neither relation to any subject

**Formal logic**

```text
(predicated Item.man Item.individual ∧ ¬ ∃ y, inheres Item.man y) ∧ (inheres
Item.skill Item.soul ∧ ¬ ∃ y, predicated Item.skill y) ∧ (predicated Item.knowledge
Item.grammar ∧ inheres Item.knowledge Item.soul) ∧ Primary predicated inheres
Item.individual
```

**Back-translation**

In this model, man is said of this man and inheres in nothing. A particular mastery of grammar inheres in the soul and is said of nothing. Knowledge is said of grammar and inheres in the soul. This man bears neither relation to any subject.

**Scope of the reconstruction**

The four examples exhibit combinations of two relations. The six items and the complete lists of links belong to this illustration.

[Lean 4 · fourPositions](../../corpus/chapters/Aristotle.lean#L33)

```lean
theorem fourPositions :
    (predicated Item.man Item.individual ∧ ¬ ∃ y, inheres Item.man y) ∧
    (inheres Item.skill Item.soul ∧ ¬ ∃ y, predicated Item.skill y) ∧
    (predicated Item.knowledge Item.grammar ∧ inheres Item.knowledge Item.soul) ∧
    Primary predicated inheres Item.individual
```

## ARI-002

**How a body can be called white**

Aristotle · Κατηγορίαι · [5, 2a11–14, 2a19–34](<https://aristotle.johnhboyer.com/Cat/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-002) · [本章](../../corpus/systems/Aristotle.md)

A body can be called white. Applying the definition of the colour white to the body would go further than that use of its name allows. The argument takes the naming of this body as given and uses the rule about definitions to exclude predication in the technical sense of being said of a subject.

> λευκὸν γὰρ σῶμα λέγεται

*Conditional inference*

P said of · I present in · D definition applicable · name designation applicable · Primary neither said of nor present in any subject

**Formal logic**

```text
∀ (X : 𝒰) (P I D name : X ⟶ X ⟶ Prop), (∀ a x, P a x ⟶ D a x) ⟶ (∀ a x, I a x ⟶ ¬ D
a x) ⟶ ∀ (a x : X), (I a x) ⟶ (name a x) ⟶ name a x ∧ ¬ D a x ∧ ¬ P a x ∧ ¬ Primary
P I a
```

**Back-translation**

Suppose being said of something transfers the definition and inherence precludes that transfer. Whenever an attribute inheres in a subject and lends it its name, the name applies, its definition does not, the attribute is not said of that subject and it fails the test for primary substance.

**Scope of the reconstruction**

The body’s receiving the name white is given separately. Inherence alone gives no general licence to transfer names.

[Lean 4 · definitionBarrier](../../corpus/chapters/Aristotle.lean#L43)

```lean
theorem definitionBarrier {X : Type} (P I D name : X → X → Prop)
    (said : ∀ a x, P a x → D a x) (inhering : ∀ a x, I a x → ¬ D a x)
    (a x : X) (h : I a x) (called : name a x) :
    name a x ∧ ¬ D a x ∧ ¬ P a x ∧ ¬ Primary P I a
```

## ARI-003

**Dependence on primary substances**

Aristotle · Κατηγορίαι · [5, 2a34–2b6](<https://aristotle.johnhboyer.com/Cat/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-003) · [本章](../../corpus/systems/Aristotle.md)

“Animal” is said of an individual through the species man, while colour is in an individual body. Aristotle generalizes from such cases to the dependence of other things on primary substances. The proof takes that generalization as a premise and follows out the supposition that there are no primary substances.

> τῶν πρώτων οὐσιῶν ἀδύνατον τῶν ἄλλων τι εἶναι

*Conditional inference*

E actual · P said of · I present in · Primary neither relation to any subject

**Formal logic**

```text
∀ (X : 𝒰) (P I : X ⟶ X ⟶ Prop) (E : X ⟶ Prop), (∀ a, E a ⟶ ¬ Primary P I a ⟶ ∃ x, E
x ∧ Primary P I x ∧ (P a x ∨ I a x)) ⟶ (¬ ∃ x, E x ∧ Primary P I x) ⟶ ¬ ∃ x, E x
```

**Back-translation**

Suppose every existing nonprimary item is said of, or present in, some existing primary item. If no primary item exists, nothing exists.

**Scope of the reconstruction**

The dependence of each other item on a primary substance carries the argument. The examples of animal and colour motivate this premise.

[Lean 4 · dependence](../../corpus/chapters/Aristotle.lean#L50)

```lean
theorem dependence {X : Type} (P I : X → X → Prop) (E : X → Prop)
    (ground : ∀ a, E a → ¬ Primary P I a →
      ∃ x, E x ∧ Primary P I x ∧ (P a x ∨ I a x))
    (missing : ¬ ∃ x, E x ∧ Primary P I x) : ¬ ∃ x, E x
```

## ARI-004

**From genus through species to the individual**

Aristotle · Κατηγορίαι · [3, 1b10–15 and 5, 3a33–3b5](<https://aristotle.johnhboyer.com/Cat/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-004) · [本章](../../corpus/systems/Aristotle.md)

If man is said of this man and animal of man, then animal is said of this man. Chapter 5 adds that a primary substance cannot itself be said of a subject. Applying that restriction to the individual distinguishes it from each term predicated of it.

> κατὰ τοῦ τινὸς ἀνθρώπου τὸ ζῷον κατηγορηθήσεται

*Conditional inference*

g genus · s species · x individual · P said of · I present in · Primary individual subject

**Formal logic**

```text
∀ (X : 𝒰) (P I : X ⟶ X ⟶ Prop), (∀ a b c, P a b ⟶ P b c ⟶ P a c) ⟶ ∀ (g s x : X), (P
g s) ⟶ (P s x) ⟶ (Primary P I x) ⟶ P g x ∧ g ≠ x ∧ s ≠ x
```

**Back-translation**

If being said of is transitive, a genus said of a species is said of any primary individual of which that species is said. Both genus and species differ from that individual.

**Scope of the reconstruction**

Transitivity concerns one technical relation. It says nothing about chaining instances of inherence.

[Lean 4 · genusAndSubject](../../corpus/chapters/Aristotle.lean#L58)

```lean
theorem genusAndSubject {X : Type} (P I : X → X → Prop)
    (chain : ∀ a b c, P a b → P b c → P a c)
    (g s x : X) (gs : P g s) (sx : P s x) (base : Primary P I x) :
    P g x ∧ g ≠ x ∧ s ≠ x
```

## ARI-005

**A shared predicate and a thing’s own substance**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Ζ.13, 1038b8–16](<https://aristotle.johnhboyer.com/Meta/book/7/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-005) · [本章](../../corpus/systems/Aristotle.md)

The first argument in Ζ.13 starts from what is peculiar to each thing. A universal can belong to several things. Here two distinct bearers are actually supplied. Making the shared predicate the peculiar substance of any one thing would identify both bearers with it. This tests one argument about substance in Ζ.

> τὸ δὲ καθόλου κοινόν

*Conditional inference*

B u y means u belongs to y · S u x means u is the substance peculiar to x · a, b distinct bearers

**Formal logic**

```text
∀ (X : 𝒰) (B S : X ⟶ X ⟶ Prop), (∀ u x, S u x ⟶ ∀ y, B u y ⟶ y = x) ⟶ ∀ (u a b : X),
(B u a) ⟶ (B u b) ⟶ (a ≠ b) ⟶ ¬ ∃ x, S u x
```

**Back-translation**

Suppose anything constituting the substance of a thing can belong only to that thing. Then anything belonging to two distinct bearers cannot be the substance of anything.

**Scope of the reconstruction**

Two actual bearers suffice here. A universal capable of having many bearers might have only one in the chosen domain.

[Lean 4 · commonAndPeculiar](../../corpus/chapters/Aristotle.lean#L67)

```lean
theorem commonAndPeculiar {X : Type} (B S : X → X → Prop)
    (peculiar : ∀ u x, S u x → ∀ y, B u y → y = x)
    (u a b : X) (ua : B u a) (ub : B u b) (ab : a ≠ b) : ¬ ∃ x, S u x
```

## ARI-006

**Universal negative conversion**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a5–7, 14–17](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-006) · [本章](../../corpus/systems/Aristotle.md)

If no pleasure is good, any good thing that was a pleasure would furnish a counterexample to that very premise. The proof takes an arbitrary bearer of the second term and rules out its falling under the first.

> οὐδ’ ἀγαθὸν οὐδὲν ἔσται ἡδονή

*Direct inference*

Apart S P no S is P

Used by [ARI-014](#ari-014) · [ARI-015](#ari-015) · [ARI-016](#ari-016)

**Formal logic**

```text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Apart S P) ⟶ Apart P S
```

**Back-translation**

For any two terms, if no S is P then no P is S.

**Scope of the reconstruction**

A common instance would violate the premise in either order. No example of either term need exist.

[Lean 4 · convertE](../../corpus/chapters/Aristotle.lean#L79)

```lean
theorem convertE {X : Type} {S P : X → Prop} (h : Apart S P) : Apart P S
```

## ARI-007

**Particular affirmative conversion**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a10–12, 20–22](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-007) · [本章](../../corpus/systems/Aristotle.md)

Some pleasure is good. Aristotle excludes the supposition that no good is a pleasure by converting the latter claim. With “some” read existentially, the proof can also use the very pleasure in question to exhibit a good that is a pleasure.

> εἰ γὰρ ἡδονή τις ἀγαθόν

*Direct inference*

Meet S P some S is P

Used by [ARI-008](#ari-008) · [ARI-022](#ari-022) · [ARI-023](#ari-023) · [ARI-025](#ari-025)

**Formal logic**

```text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Meet S P) ⟶ Meet P S
```

**Back-translation**

For any two terms, if some S is P then some P is S.

**Scope of the reconstruction**

The same object serves both descriptions. Reusing it shortens the indirect argument in I.2.

[Lean 4 · convertI](../../corpus/chapters/Aristotle.lean#L82)

```lean
theorem convertI {X : Type} {S P : X → Prop} (h : Meet S P) : Meet P S
```

## ARI-008

**Limited conversion and existential import**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a7–9, 17–19](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-008) · [本章](../../corpus/systems/Aristotle.md)

From every pleasure being good Aristotle infers that some good is a pleasure. His indirect argument would make the denial yield that no pleasure is good. In this formalization a universal statement can hold of an empty subject, so the proof supplies a pleasure explicitly.

> εἰ πᾶσα ἡδονὴ ἀγαθόν

*Conditional inference*

Each S P every S is P · Meet P S some P is S · w subject witness

Uses [ARI-007](#ari-007)

Used by [ARI-019](#ari-019) · [ARI-020](#ari-020)

**Formal logic**

```text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Each S P) ⟶ (∃ x, S x) ⟶ Meet P S
```

**Back-translation**

If every S is P and there is an S, then some P is S.

**Scope of the reconstruction**

Existence is a separate premise because universal predication in this model allows an empty subject.

[Lean 4 · convertA](../../corpus/chapters/Aristotle.lean#L86)

```lean
theorem convertA {X : Type} {S P : X → Prop} (h : Each S P) (w : ∃ x, S x) :
    Meet P S
```

## ARI-009

**The failure of particular negative conversion**

Aristotle · Ἀναλυτικὰ πρότερα · [I.2, 25a12–13, 22–26](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-009) · [本章](../../corpus/systems/Aristotle.md)

A nonhuman animal witnesses the particular negative. Reversing it would require a human outside the animals, although all humans are animals. The example represents two animals, one human, and checks both claims about them.

> ἄνθρωπος μὲν γὰρ οὐ παντὶ ζῴῳ

*Countermodel*

S animal · P human · Miss S P some S is not P

**Formal logic**

```text
∃ S P : 𝔹 ⟶ Prop, (∃ x, P x) ∧ Miss S P ∧ ¬ Miss P S
```

**Back-translation**

There are two predicates on a two-member domain such that some P exists, some S lacks P and no P lacks S.

**Scope of the reconstruction**

This is a counterexample to conversion. The two elements stand for a human animal and a nonhuman animal.

[Lean 4 · noOConversion](../../corpus/chapters/Aristotle.lean#L91)

```lean
theorem noOConversion :
    ∃ S P : Bool → Prop, (∃ x, P x) ∧ Miss S P ∧ ¬ Miss P S
```

## ARI-010

**Barbara (AAA–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 25b32–40](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-010) · [本章](../../corpus/systems/Aristotle.md)

Aristotle puts B between A and C. A belongs to every B and B to every C. Applying the second premise to an arbitrary C gives precisely the instance of B to which the first applies. The proof calls these terms P, M and S respectively.

> τὸ Β κατὰ παντὸς τοῦ Γ, ἀνάγκη τὸ Α

*Direct inference*

S minor · M middle · P major · Each S P every S is P · Greek terms Α = P, Β = M, Γ = S

Used by [ARI-017](#ari-017) · [ARI-026](#ari-026) · [ARI-043](#ari-043) · [ARI-044](#ari-044) · [ARI-045](#ari-045) · [ARI-047](#ari-047)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Each S M) ⟶ Each S P
```

**Back-translation**

For any terms, if every M is P and every S is M, then every S is P.

**Scope of the reconstruction**

The middle connects the predicates by inclusion. The model permits universal predication even with no instances of S.

[Lean 4 · barbara](../../corpus/chapters/Aristotle.lean#L98)

```lean
theorem barbara {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Each S M) :
    Each S P
```

## ARI-011

**Celarent (EAE–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 25b40–26a2](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-011) · [本章](../../corpus/systems/Aristotle.md)

The same inclusion of C in B brings any C under the exclusion of A from every B. To prove that no C is A, the argument needs the exclusion to cover the whole middle term.

> ὁμοίως δὲ καὶ εἰ τὸ μὲν Α κατὰ μηδενὸς

*Direct inference*

S minor · M middle · P major · Each all · Apart none · Greek terms Α = P, Β = M, Γ = S

Used by [ARI-014](#ari-014) · [ARI-015](#ari-015)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Each S M) ⟶ Apart S P
```

**Back-translation**

If no M is P and every S is M, no S is P.

**Scope of the reconstruction**

Exclusion is required for all of M. An exception to P somewhere in M would be too weak.

[Lean 4 · celarent](../../corpus/chapters/Aristotle.lean#L101)

```lean
theorem celarent {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Each S M) :
    Apart S P
```

## ARI-012

**Darii (AII–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 26a23–25](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-012) · [本章](../../corpus/systems/Aristotle.md)

Here the minor premise gives at least one C of which B is predicated. The universal premise concerning B gives A of this very instance, which is enough for a particular conclusion.

> τὸ μὲν Α παντὶ τῷ Β, τὸ δὲ Β τινὶ τῷ Γ

*Direct inference*

S minor · M middle · P major · Each all · Meet some · Greek terms Α = P, Β = M, Γ = S

Used by [ARI-019](#ari-019) · [ARI-022](#ari-022) · [ARI-023](#ari-023)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Meet S M) ⟶ Meet S P
```

**Back-translation**

If every M is P and some S is M, some S is P.

**Scope of the reconstruction**

The minor premise supplies the individual. The conclusion supplies no restriction on the rest of S.

[Lean 4 · darii](../../corpus/chapters/Aristotle.lean#L104)

```lean
theorem darii {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Meet S M) :
    Meet S P
```

## ARI-013

**Ferio (EIO–1)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.4, 26a25–28](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-013) · [本章](../../corpus/systems/Aristotle.md)

With A excluded from every B, the instance of C supplied by the minor premise has B and lacks A. The witness persists through the inference even though the conclusion now denies a predicate of it.

> τὸ δὲ Β τινὶ τῷ Γ, ἀνάγκη τὸ Α τινὶ τῷ Γ

*Direct inference*

S minor · M middle · P major · Apart none · Meet some · Miss some not · Greek terms Α = P, Β = M, Γ = S

Used by [ARI-016](#ari-016) · [ARI-020](#ari-020) · [ARI-025](#ari-025)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Meet S M) ⟶ Miss S P
```

**Back-translation**

If no M is P and some S is M, some S lacks P.

**Scope of the reconstruction**

The negative conclusion concerns the witness reached through the middle, with no claim about all S.

[Lean 4 · ferio](../../corpus/chapters/Aristotle.lean#L109)

```lean
theorem ferio {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Meet S M) :
    Miss S P
```

## ARI-014

**Cesare (EAE–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a5–8](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-014) · [本章](../../corpus/systems/Aristotle.md)

In the second figure the middle is predicated of the two extremes. When it is denied of every member of the major extreme, conversion also excludes the major from every middle. The resulting premises have the first figure form of ARI-011.

> τοῦ μὲν Ν μηδενός, τοῦ δὲ Ξ παντός

*Reduction*

S minor · M middle · P major · Each all · Apart none · Greek terms Μ = M, Ν = P, Ξ = S

Uses [ARI-006](#ari-006) · [ARI-011](#ari-011)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart P M) ⟶ (Each S M) ⟶ Apart S P
```

**Back-translation**

If no P is M and every S is M, no S is P.

**Scope of the reconstruction**

The first premise excludes overlap, so conversion preserves its force. A mere failure of universal inclusion would give less.

[Lean 4 · cesare](../../corpus/chapters/Aristotle.lean#L114)

```lean
theorem cesare {X : Type} {S M P : X → Prop} (major : Apart P M) (minor : Each S M) :
    Apart S P
```

## ARI-015

**Camestres (AEE–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a9–14](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-015) · [本章](../../corpus/systems/Aristotle.md)

This time the negative premise concerns the minor extreme. Converting it puts the minor in the predicate position. The first figure then excludes the minor from the major, and a second conversion gives the conclusion in the required order.

> εἰ τὸ Μ τῷ μὲν Ν παντὶ τῷ δὲ Ξ μηδενί

*Reduction*

S minor · M middle · P major · Each all · Apart none · Greek terms Μ = M, Ν = P, Ξ = S

Uses [ARI-006](#ari-006) · [ARI-011](#ari-011)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each P M) ⟶ (Apart S M) ⟶ Apart S P
```

**Back-translation**

If every P is M and no S is M, no S is P.

**Scope of the reconstruction**

Only the negative statements are converted in the reduction. A class included in M need not exhaust M.

[Lean 4 · camestres](../../corpus/chapters/Aristotle.lean#L117)

```lean
theorem camestres {X : Type} {S M P : X → Prop} (major : Each P M) (minor : Apart S M) :
    Apart S P
```

## ARI-016

**Festino (EIO–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a32–36](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-016) · [本章](../../corpus/systems/Aristotle.md)

The negative universal again converts to exclude the major from the middle. The minor premise places at least one instance of the minor under the middle. Using ARI-013, the proof takes that instance of the minor and shows that it lacks the major.

> εἰ γὰρ τὸ Μ τῷ μὲν Ν μηδενὶ τῷ δὲ Ξ τινὶ

*Reduction*

S minor · M middle · P major · Apart none · Meet some · Miss some not · Greek terms Μ = M, Ν = P, Ξ = S

Uses [ARI-006](#ari-006) · [ARI-013](#ari-013)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart P M) ⟶ (Meet S M) ⟶ Miss S P
```

**Back-translation**

If no P is M and some S is M, some S lacks P.

**Scope of the reconstruction**

There must be an instance of S inside M. The proof uses that instance after converting the universal negative.

[Lean 4 · festino](../../corpus/chapters/Aristotle.lean#L120)

```lean
theorem festino {X : Type} {S M P : X → Prop} (major : Apart P M) (minor : Meet S M) :
    Miss S P
```

## ARI-017

**Baroco (AOO–2)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a36–27b3](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-017) · [本章](../../corpus/systems/Aristotle.md)

Suppose the major belonged to every member of the minor term. Since the middle belongs to every major, it would then belong to every minor, contrary to the stated exception. The proof uses classical reasoning to pass from denying a particular exception to a universal premise.

> τῷ μὲν Ν παντὶ τὸ Μ, τῷ δὲ Ξ τινὶ μὴ ὑπάρχει

*Reduction*

S minor · M middle · P major · Each all · Miss some not · Greek terms Μ = M, Ν = P, Ξ = S

Uses [ARI-010](#ari-010)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each P M) ⟶ (Miss S M) ⟶ Miss S P
```

**Back-translation**

If every P is M and some S lacks M, some S lacks P.

**Scope of the reconstruction**

The chosen reductio uses classical reasoning. The displayed implication also admits a direct proof using the supplied exception.

[Lean 4 · baroco](../../corpus/chapters/Aristotle.lean#L124)

```lean
theorem baroco {X : Type} {S M P : X → Prop} (major : Each P M) (minor : Miss S M) :
    Miss S P
```

## ARI-018

**A shared predicate leaves the extremes undecided**

Aristotle · Ἀναλυτικὰ πρότερα · [I.5, 27a18–20](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-018) · [本章](../../corpus/systems/Aristotle.md)

Aristotle keeps substance and animal fixed and replaces man with number in his second triple. Both man and number have the common predicate substance in the example. Animal applies to all of the first and none of the second. An additional animal in the model keeps animal wider than man.

> οὐσία—ζῷον—ἀριθμός

*Countermodel*

M substance · P animal · S human · Q number · Each all · Apart none · Miss P S a nonhuman animal

**Formal logic**

```text
∃ S M P Q : Instance ⟶ Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧ Miss P S ∧ Each S M ∧ Each P
M ∧ Each Q M ∧ Each S P ∧ Apart Q P
```

**Back-translation**

In a three-item example, S and Q each occur and some P lies outside S. Every S, P and Q is M. All S are P and no Q is P.

**Scope of the reconstruction**

The changed term is the last one, man or number. The extra animal makes the inclusion of man in animal strict.

[Lean 4 · middleTooWide](../../corpus/chapters/Aristotle.lean#L141)

```lean
theorem middleTooWide :
    ∃ S M P Q : Instance → Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧ Miss P S ∧
    Each S M ∧ Each P M ∧ Each Q M ∧ Each S P ∧ Apart Q P
```

## ARI-019

**Darapti (AAI–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28a17–26](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-019) · [本章](../../corpus/systems/Aristotle.md)

Both extremes belong to the whole middle. Aristotle converts one affirmative and also describes picking out an instance of the middle, N, of which both hold. The formal reduction uses such a witness to license the particular conversion and then applies ARI-012.

> ὅταν καὶ τὸ Π καὶ τὸ Ρ παντὶ τῷ Σ ὑπάρχῃ

*Reduction*

S minor · M middle · P major · Each all · Meet some · w middle witness · Greek terms Π = P, Ρ = S, Σ = M

Uses [ARI-008](#ari-008) · [ARI-012](#ari-012)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Each M S) ⟶ (∃ x, M x) ⟶ Meet S P
```

**Back-translation**

If every M is P and every M is S, an existing M gives some S that is P.

**Scope of the reconstruction**

The witness makes explicit what picking out one member of the middle requires.

[Lean 4 · darapti](../../corpus/chapters/Aristotle.lean#L153)

```lean
theorem darapti {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Each M S)
    (w : ∃ x, M x) : Meet S P
```

## ARI-020

**Felapton (EAO–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28a26–30](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-020) · [本章](../../corpus/systems/Aristotle.md)

One extreme belongs to every middle, the other to none. With an instance of the middle supplied, conversion yields an instance of the minor that falls under the exclusion. The first figure then gives the particular negative conclusion.

> ἂν τὸ μὲν Ρ παντὶ τῷ Σ, τὸ δὲ Π μηδενὶ

*Reduction*

S minor · M middle · P major · Each all · Apart none · Miss some not · w middle witness · Greek terms Π = P, Ρ = S, Σ = M

Uses [ARI-008](#ari-008) · [ARI-013](#ari-013)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Each M S) ⟶ (∃ x, M x) ⟶ Miss S P
```

**Back-translation**

If no M is P, every M is S and some M exists, then some S lacks P.

**Scope of the reconstruction**

Existence of an S alone would leave open whether the S chosen is among the M.

[Lean 4 · felapton](../../corpus/chapters/Aristotle.lean#L156)

```lean
theorem felapton {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Each M S)
    (w : ∃ x, M x) : Miss S P
```

## ARI-021

**What an empty middle removes**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28a17–26](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-021) · [本章](../../corpus/systems/Aristotle.md)

The option of picking out N at 28a24 motivates a test of the witness requirement. Remove every bearer of the middle while giving the extremes disjoint, inhabited ranges. Both universal premises hold on the reading used here, and there is no instance in common for the conclusion.

> τούτῳ καὶ τὸ Π καὶ τὸ Ρ ὑπάρξει

*Countermodel*

S, P inhabited extremes · M empty middle · Each all · Meet some · Greek terms Π = P, Ρ = S, Σ = M

**Formal logic**

```text
∃ S M P : 𝔹 ⟶ Prop, (∃ x, S x) ∧ (∃ x, P x) ∧ Each M S ∧ Each M P ∧ ¬ Meet S P ∧ ¬ ∃
x, M x
```

**Back-translation**

On a two-element domain there are inhabited, disjoint S and P and an empty M. Every M is S and every M is P.

**Scope of the reconstruction**

Empty classes are admitted for this modern test of the witness premise in ARI-019.

[Lean 4 · emptyMiddle](../../corpus/chapters/Aristotle.lean#L159)

```lean
theorem emptyMiddle :
    ∃ S M P : Bool → Prop, (∃ x, S x) ∧ (∃ x, P x) ∧
      Each M S ∧ Each M P ∧ ¬ Meet S P ∧ ¬ ∃ x, M x
```

## ARI-022

**Disamis (IAI–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b5–11](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-022) · [本章](../../corpus/systems/Aristotle.md)

Aristotle converts the particular major so that some member of the major term falls under the middle. The universal minor now gives the minor of that instance. Converting the resulting particular affirmative restores the original order of the extremes.

> παντὶ τῷ Σ τὸ δὲ Π τινί

*Reduction*

S minor · M middle · P major · Each all · Meet some · Greek terms Π = P, Ρ = S, Σ = M

Uses [ARI-007](#ari-007) · [ARI-012](#ari-012)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Meet M P) ⟶ (Each M S) ⟶ Meet S P
```

**Back-translation**

If some M is P and every M is S, then some S is P.

**Scope of the reconstruction**

The local reduction exchanges the places of the terms twice. The particular premise already secures a witness.

[Lean 4 · disamis](../../corpus/chapters/Aristotle.lean#L169)

```lean
theorem disamis {X : Type} {S M P : X → Prop} (major : Meet M P) (minor : Each M S) :
    Meet S P
```

## ARI-023

**Datisi (AII–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b11–15](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-023) · [本章](../../corpus/systems/Aristotle.md)

When the major holds of every middle and the minor of some, the particular minor converts directly. This places an instance of the minor under the universal premise and yields the first figure inference without a further conversion of the conclusion.

> τὸ μὲν Ρ τινὶ τῷ Σ τὸ δὲ Π παντὶ ὑπάρχει

*Reduction*

S minor · M middle · P major · Each all · Meet some · Greek terms Π = P, Ρ = S, Σ = M

Uses [ARI-007](#ari-007) · [ARI-012](#ari-012)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Meet M S) ⟶ Meet S P
```

**Back-translation**

If every M is P and some M is S, then some S is P.

**Scope of the reconstruction**

The subject supplying the witness is M. The argument gives no universal relation of S to M.

[Lean 4 · datisi](../../corpus/chapters/Aristotle.lean#L172)

```lean
theorem datisi {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Meet M S) :
    Meet S P
```

## ARI-024

**Bocardo (OAO–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b15–21](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-024) · [本章](../../corpus/systems/Aristotle.md)

The passage first supposes the major true of every minor and then offers a direct proof by picking out an exception. The formal proof follows the second suggestion. The instance of the middle that lacks the major is a minor by the universal premise.

> ἐὰν ληφθῇ τι τῶν Σ ᾧ τὸ Π μὴ ὑπάρχει

*Direct inference*

S minor · M middle · P major · Each all · Miss some not · Greek terms Π = P, Ρ = S, Σ = M

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Miss M P) ⟶ (Each M S) ⟶ Miss S P
```

**Back-translation**

If some M lacks P and every M is S, then some S lacks P.

**Scope of the reconstruction**

The proof picks out the exception directly. Aristotle also gives a reduction by impossibility.

[Lean 4 · bocardo](../../corpus/chapters/Aristotle.lean#L175)

```lean
theorem bocardo {X : Type} {S M P : X → Prop} (major : Miss M P) (minor : Each M S) :
    Miss S P
```

## ARI-025

**Ferison (EIO–3)**

Aristotle · Ἀναλυτικὰ πρότερα · [I.6, 28b31–35](<https://aristotle.johnhboyer.com/APr/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-025) · [本章](../../corpus/systems/Aristotle.md)

The major is excluded from the entire middle and the minor belongs to some middle. Conversion of the particular affirmative gives a minor that falls within the exclusion. This is the reduction Aristotle indicates by exchanging the terms of the minor premise.

> εἰ γὰρ τὸ Π μηδενὶ τῷ Σ, τὸ δὲ Ρ

*Reduction*

S minor · M middle · P major · Apart none · Meet some · Miss some not · Greek terms Π = P, Ρ = S, Σ = M

Uses [ARI-007](#ari-007) · [ARI-013](#ari-013)

**Formal logic**

```text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Meet M S) ⟶ Miss S P
```

**Back-translation**

If no M is P and some M is S, then some S lacks P.

**Scope of the reconstruction**

Only the particular affirmative needs to be converted. The particular negative conclusion cannot be converted in the same way.

[Lean 4 · ferison](../../corpus/chapters/Aristotle.lean#L180)

```lean
theorem ferison {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Meet M S) :
    Miss S P
```

## ARI-026

**The inference from the planets’ steady light**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a30–36](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-026) · [本章](../../corpus/systems/Aristotle.md)

The planets do not twinkle. Aristotle allows induction or perception to supply the generalization that whatever does not twinkle is near. Applied to the planets, the two premises yield their proximity. The proof gives the first figure pattern with the middle and major left as parameters.

> ἐγγὺς οἱ πλάνητες διὰ τοῦ μὴ στίλβειν

*Conditional inference*

Via s m a pairs planet-to-m with m-to-a · Each universal predication · m middle · a major

Uses [ARI-010](#ari-010)

Used by [ARI-027](#ari-027) · [ARI-028](#ari-028) · [ARI-048](#ari-048) · [ARI-049](#ari-049)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X) (m a : SkyTerm), (Via s m a) ⟶ Each s.planet (s.holds a)
```

**Back-translation**

For any interpretation and any chosen middle and major, if every planet has the middle property and everything with it has the major property, every planet has the major property.

**Scope of the reconstruction**

Taking steady light as middle and nearness as major instantiates the rule. Perception and induction supply premises in the text.

[Lean 4 · syllogism](../../corpus/chapters/Aristotle.lean#L199)

```lean
theorem syllogism {X : Type} {s : Scene X} {m a : SkyTerm} (h : Via s m a) :
    Each s.planet (s.holds a)
```

## ARI-027

**Exchange of middle and major under conversion**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a36–78b4](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-027) · [本章](../../corpus/systems/Aristotle.md)

Aristotle next puts proximity in the middle position. The first argument has already yielded that the planets are near. The second also needs the generalization that what is near does not twinkle. Coextension supplies the two generalizations, and each argument still needs its own premise about the planets.

> τὸ ἐγγὺς εἶναι, τὸ Α τὸ μὴ στίλβειν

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

**Back-translation**

Where steady light and nearness have the same extension, all planets being steady entails that all are near, and all being near entails that all are steady.

**Scope of the reconstruction**

Coextension ranges over the entire domain. Agreement on planets alone would give less than the two general premises used here.

[Lean 4 · exchange](../../corpus/chapters/Aristotle.lean#L204)

```lean
theorem exchange {X : Type} {s : Scene X} (h : Converts s) :
    (Each s.planet (s.holds SkyTerm.steady) → Each s.planet (s.holds SkyTerm.near)) ∧
    (Each s.planet (s.holds SkyTerm.near) → Each s.planet (s.holds SkyTerm.steady))
```

## ARI-028

**A first inference without its converse**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a32–78b4](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-028) · [本章](../../corpus/systems/Aristotle.md)

To isolate the role of conversion, the example introduces a nearby object outside the planets that twinkles. All the premises of the first inference remain true, including the observation about the planets. The extra object defeats the universal premise needed for the return inference.

> τοῦτο δ’ εἰλήφθω δι’ ἐπαγωγῆς

*Countermodel*

Via two first-figure premises · near proximity · steady non-twinkling · Each all

Uses [ARI-026](#ari-026)

**Formal logic**

```text
∃ s : Scene 𝔹, (∃ x, s.planet x) ∧ Via s SkyTerm.steady SkyTerm.near ∧ Each s.planet
(s.holds SkyTerm.near) ∧ ¬ Via s SkyTerm.near SkyTerm.steady
```

**Back-translation**

In a two-object scene at least one planet exists. Every planet shines steadily, everything shining steadily is near, and every planet is near. The premises for using nearness as the middle to infer steady light do not both hold.

**Scope of the reconstruction**

A nearby twinkling object defeats the converse generalization. The example tests its omission from the first argument.

[Lean 4 · oneWayOnly](../../corpus/chapters/Aristotle.lean#L211)

```lean
theorem oneWayOnly :
    ∃ s : Scene Bool, (∃ x, s.planet x) ∧ Via s SkyTerm.steady SkyTerm.near ∧
      Each s.planet (s.holds SkyTerm.near) ∧ ¬ Via s SkyTerm.near SkyTerm.steady
```

## ARI-029

**What the observations leave open about causal priority**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a22–39](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-029) · [本章](../../corpus/systems/Aristotle.md)

Aristotle distinguishes how a fact is known from what accounts for it. We can ask which explanatory priorities follow from observation and conversion alone. In the reconstruction each direction passes the weak tests, and so does leaving the priority relation empty. Aristotle supplies a further judgment in favour of proximity.

> διὰ τὸ ἐγγὺς εἶναι οὐ στίλβουσιν

*Testing possible assignments of explanatory priority*

Converts coextension · Fits requires inclusion and asymmetry for each proposed link · Why adds a proposed link to the inference · steady non-twinkling · r, t proposed orderings · u no priority assigned

Uses [ARI-027](#ari-027)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady)) ⟶ ∃
r t u : Reason, Fits s r ∧ Fits s t ∧ Fits s u ∧ Why s r SkyTerm.near SkyTerm.steady
∧ ¬ Why s r SkyTerm.steady SkyTerm.near ∧ Why s t SkyTerm.steady SkyTerm.near ∧ ¬
Why s t SkyTerm.near SkyTerm.steady ∧ (∀ m a, ¬ u m a)
```

**Back-translation**

When nearness and steady light coincide in extension and every planet shines steadily, three asymmetric relations respecting inclusion are possible. One takes nearness to explain steady light and excludes the reverse explanation. One takes steady light to explain nearness and excludes the reverse. One assigns no explanatory priority at all.

**Scope of the reconstruction**

These choices show that the formal restrictions underdetermine priority. The passage assigns priority to proximity. No axiom requires every relation to choose a direction.

[Lean 4 · oppositeReadings](../../corpus/chapters/Aristotle.lean#L236)

```lean
theorem oppositeReadings {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) :
    ∃ r t u : Reason, Fits s r ∧ Fits s t ∧ Fits s u ∧
      Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near ∧
      Why s t SkyTerm.steady SkyTerm.near ∧ ¬ Why s t SkyTerm.near SkyTerm.steady ∧
      (∀ m a, ¬ u m a)
```

## ARI-030

**Proximity as the proposed cause of steady planetary light**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.13, 78a36–78b4](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-030) · [本章](../../corpus/systems/Aristotle.md)

Aristotle explicitly attributes the steady light to proximity. Entering that claim as the causal premise lets the second syllogism answer why the planets do not twinkle. The first still establishes their proximity, and asymmetry rules out using the same causal relation in reverse.

> στίλβειν ἐγγύς εἰσιν, ἀλλὰ διὰ τὸ ἐγγὺς εἶναι

*Conditional inference*

Converts coextension · priority near explains steady · Via valid pair of premises · Why adds priority · Fits requires inclusion and asymmetry

Uses [ARI-027](#ari-027)

Used by [ARI-050](#ari-050)

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady)) ⟶ ∀
(r : Reason), (Fits s r) ⟶ (r SkyTerm.near SkyTerm.steady) ⟶ Via s SkyTerm.steady
SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady
SkyTerm.near
```

**Back-translation**

Given coextension and steady planetary light, any asymmetric priority respecting inclusion that gives nearness priority over steadiness supports the inference to proximity and the explanation of steady light by proximity, excluding the reverse explanation.

**Scope of the reconstruction**

The direction of the cause enters as an additional premise drawn from Aristotle’s explicit judgment.

[Lean 4 · priorityTest](../../corpus/chapters/Aristotle.lean#L266)

```lean
theorem priorityTest {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) {r : Reason}
    (fit : Fits s r) (priority : r SkyTerm.near SkyTerm.steady) :
    Via s SkyTerm.steady SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near
```

## ARI-031

**Representing the priority of proximity by extensions alone**

Aristotle · Ἀναλυτικὰ ὕστερα · [II.16, 98b16–24 and I.13, 78a30–78b4](<https://aristotle.johnhboyer.com/APo/book/2/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-031) · [本章](../../corpus/systems/Aristotle.md)

In the eclipse example the earth’s interposition enters the definition of the eclipse. This supplies a reason for priority even when each can be inferred from the other. The proof transfers the question to the planetary case. A rule given only identical extensions receives the same inputs in either order and cannot express the stated priority of proximity.

> λόγῳ τῷ τοῦ ἐκλείπειν ἐνυπάρχει τὸ ἐν μέσῳ

*Interpretive model*

Converts coextension · Fits requires inclusion and asymmetry · r assigns priority to proximity · d relates predicate extensions

**Formal logic**

```text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ ∀ (r : Reason), (Fits s r) ⟶ (r SkyTerm.near
SkyTerm.steady) ⟶ (¬ ∃ d : (X ⟶ Prop) ⟶ (X ⟶ Prop) ⟶ Prop, ∀ m a, r m a ↔ d (s.holds
m) (s.holds a))
```

**Back-translation**

With coextensive properties and an asymmetric, inclusion-respecting priority of nearness over steadiness, no relation taking only predicate extensions as inputs represents that priority relation on all terms.

**Scope of the reconstruction**

The eclipse passage motivates the distinction between inference and definition. The extension test uses the planet terms and extensional equality.

[Lean 4 · noExtensionalReason](../../corpus/chapters/Aristotle.lean#L275)

```lean
theorem noExtensionalReason {X : Type} {s : Scene X} (h : Converts s)
    {r : Reason} (fit : Fits s r) (priority : r SkyTerm.near SkyTerm.steady) :
    ¬ ∃ d : (X → Prop) → (X → Prop) → Prop,
      ∀ m a, r m a ↔ d (s.holds m) (s.holds a)
```

## ARI-032

**Why reciprocal support fails within one order of priority**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.3, 72b18–34 and I.2, 71b29–72a5](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-032) · [本章](../../corpus/systems/Aristotle.md)

A circle of demonstrations would make a premise prior to itself. Aristotle asks whether what is better known to us and what is better known without qualification might come in different orders. The proof keeps a single order fixed and shows exactly where transitivity and irreflexivity exclude the return step.

> ἀδύνατον γάρ ἐστι τὰ αὐτὰ τῶν αὐτῶν ἅμα πρότερα

*Conditional inference*

earlier priority in a fixed respect · strict irreflexivity · compose transitivity

Used by [ARI-034](#ari-034)

**Formal logic**

```text
∀ (X : 𝒰) (earlier : X ⟶ X ⟶ Prop) (x y : X), (∀ a, ¬ earlier a a) ⟶ (∀ a b c,
earlier a b ⟶ earlier b c ⟶ earlier a c) ⟶ (earlier x y) ⟶ ¬ earlier y x
```

**Back-translation**

In any irreflexive, transitive order, if one item is earlier than another, the second cannot be earlier than the first.

**Scope of the reconstruction**

The order stays fixed throughout. Priority for us and priority without qualification need separate interpretation.

[Lean 4 · priorityInOneOrder](../../corpus/chapters/Aristotle.lean#L287)

```lean
theorem priorityInOneOrder {X : Type} (earlier : X → X → Prop) (x y : X)
    (strict : ∀ a, ¬ earlier a a)
    (compose : ∀ a b c, earlier a b → earlier b c → earlier a c)
    (forward : earlier x y) : ¬ earlier y x
```

## ARI-033

**Exercise and fitness as causes in different respects**

Aristotle · Φυσικὴ ἀκρόασις · [II.3, 194b23–195a11](<https://aristotle.johnhboyer.com/Phys/book/2/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-033) · [本章](../../corpus/systems/Aristotle.md)

Exercise produces fitness, while fitness is the end for which one exercises. Aristotle has just distinguished several senses of cause. The model assigns these two links to the source of change and the end. It imposes asymmetry within each role for this example.

> τὸ πονεῖν τῆς εὐεξίας

*Interpretive model*

C k x y means x causes y under role k · source origin of change · goal end · OneSense asymmetry per role

Used by [ARI-034](#ari-034)

**Formal logic**

```text
∃ C : Role ⟶ Example ⟶ Example ⟶ Prop, OneSense C ∧ C Role.source Example.exertion
Example.fitness ∧ C Role.goal Example.fitness Example.exertion
```

**Back-translation**

A role-indexed causal relation exists that is asymmetric within each role. Exertion produces fitness and fitness is the end of exertion.

**Scope of the reconstruction**

The example assigns the two links to distinct roles. Asymmetry within a role is a modelling restriction here.

[Lean 4 · crossedCauses](../../corpus/chapters/Aristotle.lean#L308)

```lean
theorem crossedCauses :
    ∃ C : Role → Example → Example → Prop, OneSense C ∧
    C Role.source Example.exertion Example.fitness ∧ C Role.goal Example.fitness Example.exertion
```

## ARI-034

**What is lost when causal roles are erased**

Aristotle · Φυσικὴ ἀκρόασις · [II.3, 195a4–11](<https://aristotle.johnhboyer.com/Phys/book/2/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-034) · [本章](../../corpus/systems/Aristotle.md)

The exercise example permits a further test. Place both causal links in one transitive relation and the path from exercise to fitness and back makes exercise prior to itself. This shows why retaining both links in a single strict order would fail.

> ἀλλήλων αἴτια, οἷον τὸ πονεῖν

*Countermodel*

C k x y means x causes y under role k · source origin of change · goal end · OneSense asymmetry per role · e a single strict transitive order

Uses [ARI-032](#ari-032) · [ARI-033](#ari-033)

**Formal logic**

```text
∃ C : Role ⟶ Example ⟶ Example ⟶ Prop, OneSense C ∧ C Role.source Example.exertion
Example.fitness ∧ C Role.goal Example.fitness Example.exertion ∧ ¬ ∃ e : Example ⟶
Example ⟶ Prop, (∀ k x y, C k x y ⟶ e x y) ∧ (∀ x, ¬ e x x) ∧ (∀ x y z, e x y ⟶ e y
z ⟶ e x z)
```

**Back-translation**

A role-wise asymmetric assignment makes exercise a source of fitness and fitness an end of exercise. No transitive, irreflexive relation contains all its links.

**Scope of the reconstruction**

The extra demand for one encompassing order creates the difficulty. The witness uses the exercise example.

[Lean 4 · eraseRoles](../../corpus/chapters/Aristotle.lean#L322)

```lean
theorem eraseRoles :
    ∃ C : Role → Example → Example → Prop, OneSense C ∧
    C Role.source Example.exertion Example.fitness ∧ C Role.goal Example.fitness Example.exertion ∧
    ¬ ∃ e : Example → Example → Prop, (∀ k x y, C k x y → e x y) ∧
      (∀ x, ¬ e x x) ∧ (∀ x y z, e x y → e y z → e x z)
```

## ARI-035

**The time and respect of incompatible predications**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Γ.3, 1005b19–22](<https://aristotle.johnhboyer.com/Meta/book/4/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-035) · [本章](../../corpus/systems/Aristotle.md)

The principle in Γ.3 specifies the same attribute of the same subject at the same time and in the same respect. Fixing the subject and attribute leaves time and respect to check. The formal argument assumes the qualified prohibition and derives a restriction on any recorded attribution and denial.

> ἀδύνατον τῷ αὐτῷ καὶ κατὰ τὸ αὐτό

*Conditional inference*

A attribution and D denial for one fixed subject and predicate · T times · R respects · Qualified forbids overlap at identical indices

**Formal logic**

```text
∀ (T R : 𝒰) (A D : T ⟶ R ⟶ Prop), (Qualified A D) ⟶ ∀ (t u : T) (r s : R), (A t r) ⟶
(D u s) ⟶ ¬ (t = u ∧ r = s)
```

**Back-translation**

If attribution and denial cannot coincide at one time and in one respect, any recorded attribution and denial of the fixed attribute to the fixed subject differ in at least one index.

**Scope of the reconstruction**

The prohibition at matching indices is a premise. The argument draws out its scope.

[Lean 4 · scopeOfOpposition](../../corpus/chapters/Aristotle.lean#L337)

```lean
theorem scopeOfOpposition {T R : Type} (A D : T → R → Prop) (q : Qualified A D)
    (t u : T) (r s : R) (yes : A t r) (no : D u s) : ¬ (t = u ∧ r = s)
```

## ARI-036

**Opposite attributions after a change of index**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Γ.3, 1005b19–22 and Categories 5, 4a10–21](<https://aristotle.johnhboyer.com/Meta/book/4/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-036) · [本章](../../corpus/systems/Aristotle.md)

Categories 5 describes one individual who is warm at one time and cold at another. This suggests how to read the time qualification in Γ.3. The example encodes the later state as a denial of warmth. A separate denial at the same time in another respect tests the other qualification.

> τὸ γὰρ αὐτὸ ἅμα ὑπάρχειν τε καὶ μὴ

*Countermodel*

A attribution · D denial · first Boolean time · second Boolean respect · Qualified no overlap at one pair

**Formal logic**

```text
∃ A D : 𝔹 ⟶ 𝔹 ⟶ Prop, Qualified A D ∧ A false false ∧ D true false ∧ D false true
```

**Back-translation**

A model with two times and two respects can affirm at the first time in the first respect and deny both at the second time in that respect and at the first time in the second respect. Affirmation and denial never coincide at a single pair of indices.

**Scope of the reconstruction**

Reading cold as a denial of warmth and adding a second respect are interpretive choices.

[Lean 4 · changeOfIndex](../../corpus/chapters/Aristotle.lean#L342)

```lean
theorem changeOfIndex :
    ∃ A D : Bool → Bool → Prop, Qualified A D ∧ A false false ∧
      D true false ∧ D false true
```

## ARI-037

**An unexercised but retained craft**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Θ.3, 1046b29–1047a4](<https://aristotle.johnhboyer.com/Meta/book/9/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-037) · [本章](../../corpus/systems/Aristotle.md)

On the view Aristotle ascribes to the Megarians, the builder ceases to be able to build whenever work stops. Aristotle asks how a learned craft could have been lost in the interval. Retaining the craft through a pause without loss supplies an occasion on which ability outlasts its exercise.

> οἰκοδομοῦντα οὐ δύνασθαι οἰκοδομεῖν

*Conditional inference*

craft ability to build · work actual building · later s t time t is later · lost loss over an interval · Each all

**Formal logic**

```text
∀ (T : 𝒰) (craft work : T ⟶ Prop) (later lost : T ⟶ T ⟶ Prop), (∀ s t, later s t ⟶
craft s ⟶ ¬ lost s t ⟶ craft t) ⟶ ∀ (s t : T), (later s t) ⟶ (craft s) ⟶ (¬ lost s
t) ⟶ (¬ work t) ⟶ craft t ∧ ¬ Each craft work
```

**Back-translation**

Assume that an ability to build persists between any two times unless it is lost. Someone who had it earlier, has suffered no loss and is idle later still has it at that later time. This supplies an instance of ability without exercise.

**Scope of the reconstruction**

Persistence needs a separate account of acquiring and losing a craft. The theorem takes the absence of loss as given.

[Lean 4 · idleBuilder](../../corpus/chapters/Aristotle.lean#L351)

```lean
theorem idleBuilder {T : Type} (craft work : T → Prop) (later lost : T → T → Prop)
    (retain : ∀ s t, later s t → craft s → ¬ lost s t → craft t)
    (s t : T) (after : later s t) (trained : craft s) (unlost : ¬ lost s t) (pause : ¬ work t) :
    craft t ∧ ¬ Each craft work
```

## ARI-038

**Uninterrupted activity with alternating agents**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Λ.6, 1071b12–22, 1072a7–12](<https://aristotle.johnhboyer.com/Meta/book/12/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-038) · [本章](../../corpus/systems/Aristotle.md)

Aristotle asks what can sustain a constant cycle and goes on to distinguish what acts uniformly from what acts in different ways. The example isolates the weaker claim that each successive phase has an active agent. Two agents taking turns satisfy it, leaving the source of the regularity unexplained.

> δεῖ τι ἀεὶ μένειν ὡσαύτως ἐνεργοῦν

*Countermodel to an exchange of quantifiers*

active x t agent x acts at t · Bool two agents · Nat successive phases

**Formal logic**

```text
∃ active : 𝔹 ⟶ ℕ ⟶ Prop, (∀ t, ∃ x, active x t) ∧ ¬ (∃ x, ∀ t, active x t)
```

**Back-translation**

Two agents can supply activity at every natural-numbered stage without any one agent being active at every stage.

**Scope of the reconstruction**

The alternating schedule tests the order of the quantifiers. It leaves the constancy and source of motion unexplained.

[Lean 4 · alternatingMovers](../../corpus/chapters/Aristotle.lean#L360)

```lean
theorem alternatingMovers :
    ∃ active : Bool → Nat → Prop,
      (∀ t, ∃ x, active x t) ∧ ¬ (∃ x, ∀ t, active x t)
```

## ARI-039

**A source active in every admitted circumstance**

Aristotle · Τὰ μετὰ τὰ φυσικά · [Λ.6, 1071b12–22](<https://aristotle.johnhboyer.com/Meta/book/12/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-039) · [本章](../../corpus/systems/Aristotle.md)

A principle whose essence is potency may fail to act. To bring that possibility into the argument, the model ranges over admitted circumstances and assumes one source active throughout them. This excludes an essence of mere potency under the stated interruption premise. The existence of such a source still requires an argument.

> ἐνδέχεται γὰρ τὸ δυνάμει ὂν μὴ εἶναι

*Conditional inference*

T admissible circumstances · active x t x acts in t · potency x essence merely potential · interrupt possible non-activity

**Formal logic**

```text
∀ (X T : 𝒰) (active : X ⟶ T ⟶ Prop) (potency : X ⟶ Prop), (∃ x, ∀ t, active x t) ⟶
(∀ x, potency x ⟶ ∃ t, ¬ active x t) ⟶ ∃ x, (∀ t, active x t) ∧ ¬ potency x
```

**Back-translation**

If some one source is active in every circumstance and each merely potential source is inactive somewhere, a source exists that is active throughout and whose essence is not mere potency.

**Scope of the reconstruction**

The single enduring source is assumed. Circumstances encode possible interruptions and need not be actual times.

[Lean 4 · uniformSource](../../corpus/chapters/Aristotle.lean#L370)

```lean
theorem uniformSource {X T : Type} (active : X → T → Prop) (potency : X → Prop)
    (constantSource : ∃ x, ∀ t, active x t)
    (interrupt : ∀ x, potency x → ∃ t, ¬ active x t) :
    ∃ x, (∀ t, active x t) ∧ ¬ potency x
```

## ARI-040

**Finite pursuits can terminate at different ends**

Aristotle · Ἠθικὰ Νικομάχεια · [I.1–2, 1094a6–22 and I.7, 1097a20–30](<https://aristotle.johnhboyer.com/EN/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-040) · [本章](../../corpus/systems/Aristotle.md)

Aristotle lists several arts and their ends, then considers what follows if other pursuits are ordered to one end desired for itself. His warning about endless pursuit raises a narrower question. Two short chains can each terminate while ending at different goods, so termination alone leaves the common end open.

> πρόεισι γὰρ οὕτω γ’ εἰς ἄπειρον

*Countermodel to inferring one end from termination alone*

F x y x pursued for the sake of y · Terminal no further end · Reaches identity or F · two independent pairs

**Formal logic**

```text
∃ F : (𝔹 × 𝔹) ⟶ (𝔹 × 𝔹) ⟶ Prop, (∀ x y, F x y ⟶ Terminal F y) ∧ (∃ x y, F x y) ∧ (∀
x, ∃ y, Reaches F x y ∧ Terminal F y) ∧ ¬ ∃ y, ∀ x, Reaches F x y
```

**Back-translation**

On four pursuits one can define a relation of pursuing one for the sake of another that has at least one instance and leads only to terminal ends. Each pursuit is itself terminal or directly serves a terminal end, yet no single item can be reached from every pursuit by identity or one such step.

**Scope of the reconstruction**

Reaching means identity or one step. The witness places two pairs side by side, so no treatment of an infinite regress is required.

[Lean 4 · distinctEnds](../../corpus/chapters/Aristotle.lean#L386)

```lean
theorem distinctEnds :
    ∃ F : (Bool × Bool) → (Bool × Bool) → Prop,
      (∀ x y, F x y → Terminal F y) ∧ (∃ x y, F x y) ∧
      (∀ x, ∃ y, Reaches F x y ∧ Terminal F y) ∧ ¬ ∃ y, ∀ x, Reaches F x y
```

## ARI-041

**Uniqueness under a common ordering of ends**

Aristotle · Ἠθικὰ Νικομάχεια · [I.2, 1094a18–22 and I.7, 1097a25–1097b6](<https://aristotle.johnhboyer.com/EN/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-041) · [本章](../../corpus/systems/Aristotle.md)

The conditional in I.2 directs the other pursuits to one good. I.7 describes the unconditionally final end as chosen for itself and never for another. Given both features of the proposed good, a distinct rival would have to be pursued for its sake and thus fail the second condition.

> ὃ δι’ αὑτὸ βουλόμεθα, τἆλλα δὲ διὰ τοῦτο

*Conditional inference*

itself chosen for itself · Terminal no further end · Reaches identity or pursuit for the sake of g

Used by [ARI-042](#ari-042)

**Formal logic**

```text
∀ (X : 𝒰) (F : X ⟶ X ⟶ Prop) (itself : X ⟶ Prop) (g : X), (itself g) ⟶ (Terminal F
g) ⟶ (∀ x, Reaches F x g) ⟶ (∀ x, (itself x ∧ Terminal F x) ↔ x = g)
```

**Back-translation**

If a good is chosen for itself, serves no further end and is reached by every pursuit, the things both chosen for themselves and terminal are exactly that good.

**Scope of the reconstruction**

Common direction to this good is already assumed. Finitude of each pursuit cannot supply it.

[Lean 4 · ultimateEnd](../../corpus/chapters/Aristotle.lean#L406)

```lean
theorem ultimateEnd {X : Type} (F : X → X → Prop) (itself : X → Prop) (g : X)
    (own : itself g) (finality : Terminal F g) (ordered : ∀ x, Reaches F x g) :
    ∀ x, (itself x ∧ Terminal F x) ↔ x = g
```

## ARI-042

**What can be chosen both for itself and for happiness**

Aristotle · Ἠθικὰ Νικομάχεια · [I.7, 1097a30–1097b6](<https://aristotle.johnhboyer.com/EN/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-042) · [本章](../../corpus/systems/Aristotle.md)

Aristotle says that we would choose honour, pleasure, understanding and virtue even if nothing further resulted. He also says we choose them for happiness. With happiness as the common end, the proof shows how a good chosen for itself can still be ordered to a further end.

> τιμὴν δὲ καὶ ἡδονὴν

*Conditional inference*

g happiness · h another intrinsically chosen good · F pursuit for the sake of · Terminal no further end

Uses [ARI-041](#ari-041)

**Formal logic**

```text
∀ (X : 𝒰) (F : X ⟶ X ⟶ Prop) (itself : X ⟶ Prop) (g h : X), (itself g) ⟶ (Terminal F
g) ⟶ (∀ x, Reaches F x g) ⟶ (itself h) ⟶ (h ≠ g) ⟶ F h g ∧ ¬ Terminal F h
```

**Back-translation**

Suppose a good is chosen for itself and serves no further end, and everything else is pursued directly for its sake. Then any other good chosen for itself is also pursued for the sake of the first and so serves a further end.

**Scope of the reconstruction**

The distinction of the goods and their intrinsic desirability are supplied. Identifying the common end with happiness requires the text.

[Lean 4 · subordinateGood](../../corpus/chapters/Aristotle.lean#L416)

```lean
theorem subordinateGood {X : Type} (F : X → X → Prop) (itself : X → Prop)
    (g h : X) (own : itself g) (finality : Terminal F g) (ordered : ∀ x, Reaches F x g)
    (intrinsic : itself h) (different : h ≠ g) : F h g ∧ ¬ Terminal F h
```

## ARI-043

**Removing bronze and isosceles from the subject of the angle theorem**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.4, 73b25–74a3 and I.5, 74a35–74b3](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-043) · [本章](../../corpus/systems/Aristotle.md)

Remove the bronze and then the equal sides of the isosceles triangle. The angle sum remains, yet a square shows that it fails for figures generally. The proof assumes the geometrical facts and locates the last level that passes this test of generality. Aristotle also requires the attribute to belong to its subject as such.

> τῷ ἰσοσκελεῖ χαλκῷ τριγώνῳ

*Conditional inference*

B bronze isosceles triangles · I isosceles triangles · T triangles · F figures · P angle sum of two right angles · Miss counterexample · LimitAt universal here but not at the next level

Uses [ARI-010](#ari-010)

**Formal logic**

```text
∀ (X : 𝒰) (B I T F P : X ⟶ Prop), (Each B I) ⟶ (Each I T) ⟶ (Each T F) ⟶ (Each T P)
⟶ (Miss F P) ⟶ Each B P ∧ ¬ LimitAt B I P ∧ ¬ LimitAt I T P ∧ LimitAt T F P
```

**Back-translation**

Assume bronze isosceles triangles are isosceles, isosceles triangles are triangles, and triangles are figures with the angle property. If a figure lacks the property, every bronze isosceles triangle has it and its upper limit along this chain occurs at triangle.

**Scope of the reconstruction**

The chain and the geometric facts are inputs. Passing this generality test leaves the explanation of the angle sum as such open.

[Lean 4 · removeQualifications](../../corpus/chapters/Aristotle.lean#L430)

```lean
theorem removeQualifications {X : Type} {B I T F P : X → Prop}
    (bronze : Each B I) (isosceles : Each I T) (figure : Each T F)
    (angleSum : Each T P) (square : Miss F P) :
    Each B P ∧ ¬ LimitAt B I P ∧ ¬ LimitAt I T P ∧ LimitAt T F P
```

## ARI-044

**What separate proofs for every species establish**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.5, 74a25–32](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-044) · [本章](../../corpus/systems/Aristotle.md)

Separate proofs for equilateral, scalene and isosceles triangles could cover every triangle. With that coverage assumed, each instance can be sent to a proof for its own species. This is the distributive sense of “all” that still leaves Aristotle asking whether the angle sum is known of triangle as such.

> καθ’ ἕκαστον τὸ τρίγωνον

*Conditional inference*

T triangles · S k one species · P angle sum of two right angles · M j candidate middle · BySpecies each species admits a middle · Each universal predication

Uses [ARI-010](#ari-010)

Used by [ARI-046](#ari-046)

**Formal logic**

```text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃
k, S k x) ⟶ (BySpecies S M P) ⟶ Each T P
```

**Back-translation**

If every triangle falls under some listed species, and each species has a middle covering it and implying the property, every triangle has that property.

**Scope of the reconstruction**

The middle may vary with the species. The result gives instance-by-instance coverage.

[Lean 4 · eachBySpecies](../../corpus/chapters/Aristotle.lean#L445)

```lean
theorem eachBySpecies {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (proofs : BySpecies S M P) :
    Each T P
```

## ARI-045

**When a single middle term ranges over the whole subject**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.5, 74a25–35 and II.17, 99a1–11](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-045) · [本章](../../corpus/systems/Aristotle.md)

In II.17 the alternation of proportionals has something common to lines and numbers even as these differ in kind. Here the question is narrower. Given an exhaustive division into species and a fixed candidate middle, a premise covering every species separately can be used across the whole genus, and conversely.

> ἀποδείξει ἢ μιᾷ ἢ ἑτέρᾳ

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

**Back-translation**

When the species together cover the subject and each lies within it, a middle covering that subject and implying the property exists exactly when some one middle covers every species and implies the property.

**Scope of the reconstruction**

The existential quantifier for a common middle precedes the species quantifier. The proof keeps the same witness through either direction.

[Lean 4 · oneMiddleBySpecies](../../corpus/chapters/Aristotle.lean#L455)

```lean
theorem oneMiddleBySpecies {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (within : ∀ k, Each (S k) T) :
    (∃ j, Each T (M j) ∧ Each (M j) P) ↔
    (∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P)
```

## ARI-046

**Three species with no common middle in the given family**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.5, 74a25–32 and II.16, 98b25–31](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-046) · [本章](../../corpus/systems/Aristotle.md)

Aristotle allows the proofs for the kinds of triangle to differ. In II.16 he also considers different causes of one attribute in different subjects. In this constructed family each candidate covers two kinds of triangle. Every kind has a proof, yet any proposed common middle misses the kind that indexes it. The restriction to these candidates matters.

> τὸ σκαληνὲς καὶ τὸ ἰσοσκελές

*Countermodel*

Species three kinds of triangle · S species predicates · T their union · M three candidate middles · P angle sum property · BySpecies local proofs · Each universal predication

Uses [ARI-044](#ari-044) · [ARI-045](#ari-045)

**Formal logic**

```text
∃ (S M : Species ⟶ Species × 𝔹 ⟶ Prop) (T P : Species × 𝔹 ⟶ Prop), (∀ k, ∃ x, S k x)
∧ (∀ x, T x ↔ ∃ k, S k x) ∧ BySpecies S M P ∧ Each T P ∧ (∃ x, ¬ P x) ∧ ¬ ∃ j, Each
T (M j) ∧ Each (M j) P
```

**Back-translation**

There is a six-object model with three inhabited species whose union is the subject. Each has a suitable middle, all subject instances have the property and some object lacks it, yet none of the three candidate middles works for the whole subject.

**Scope of the reconstruction**

The candidates were selected to miss different species. A wider choice of middles can change the conclusion.

[Lean 4 · separateMiddles](../../corpus/chapters/Aristotle.lean#L475)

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

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-047) · [本章](../../corpus/systems/Aristotle.md)

Shedding leaves extends beyond vine and beyond fig taken separately. The passage gathers all the species concerned and suggests coagulation of sap as a possible proximate middle. If the list exhausts the bearers and the same middle suffices throughout, the three ranges coincide. Showing that the middle defines the attribute would require more.

> ὅτι ὀπὸς πήγνυται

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

**Back-translation**

Suppose the species cover exactly the subject, each leaves some subject instance out, every property bearer lies within the subject, and one middle covers all species and implies the property. Then some middle, the subject and the property coincide in extension, and both middle and property extend beyond each species.

**Scope of the reconstruction**

Coextension depends on including all bearers. Identifying coagulation as the defining cause needs a further explanation.

[Lean 4 · commensurateMiddle](../../corpus/chapters/Aristotle.lean#L506)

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

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-048) · [本章](../../corpus/systems/Aristotle.md)

In I.6 Aristotle asks how the necessity of a conclusion depends on its premises. The model keeps one middle term and both premises in force across an admitted range of circumstances. It obtains the conclusion in each. The other demands on demonstration in I.2, including causal priority, remain separate.

> ἡ ἀποδεικτικὴ ἐπιστήμη ἐξ ἀναγκαίων ἀρχῶν

*Interpretive model*

W admissible circumstances · s w interpretation · m middle · a major · StableVia both premises throughout · Each universal predication

Uses [ARI-026](#ari-026)

Used by [ARI-050](#ari-050)

**Formal logic**

```text
∀ (X W : 𝒰) (s : W ⟶ Scene X) (m a : SkyTerm), (StableVia s m a) ⟶ ∀ w, Each (s
w).planet ((s w).holds a)
```

**Back-translation**

Fix a middle and a major property. Suppose that in every circumstance all planets have the middle property and everything with that property has the major property. In every circumstance all planets then have the major property.

**Scope of the reconstruction**

Necessity is represented by the selected range of circumstances. Causal priority does not enter this test.

[Lean 4 · stableConclusion](../../corpus/chapters/Aristotle.lean#L525)

```lean
theorem stableConclusion {X W : Type} {s : W → Scene X} {m a : SkyTerm}
    (h : StableVia s m a) : ∀ w, Each (s w).planet ((s w).holds a)
```

## ARI-049

**A conclusion that persists when a premise fails**

Aristotle · Ἀναλυτικὰ ὕστερα · [I.6, 74b26–39 and I.13, 78a30–36](<https://aristotle.johnhboyer.com/APo/book/1/>)

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-049) · [本章](../../corpus/systems/Aristotle.md)

Aristotle supposes a necessary connection of the extremes even though the link through the middle is contingent. Using the vocabulary of I.13, the example lets the steady light shift to a different object while the planet stays near. The premise about the planet’s light fails in one circumstance and the conclusion holds throughout.

> φθαρείη δ’ ἂν τὸ μέσον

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

**Back-translation**

There can be two circumstances over two objects, with planets and steady lights in each, all steady lights near and all planets near in both. Every planet shines steadily in the designated circumstance, but some planet fails to do so in the other.

**Scope of the reconstruction**

The counterexample varies which object shines steadily. Its two circumstances test the converse of the stability result.

[Lean 4 · contingentMiddle](../../corpus/chapters/Aristotle.lean#L532)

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

[逐条核读](../../corpus/notes/entries/16-Aristotle.md#ari-050) · [本章](../../corpus/systems/Aristotle.md)

II.2 connects the search for the middle with the search for a cause. In the planetary example both deductions can be made to hold across all the circumstances considered. The reason for selecting proximity as the explanatory middle still enters through Aristotle’s separate causal claim in I.13.

> ἔστι τοῦ διότι ὁ συλλογισμός

*Interpretive model*

W circumstances · Converts coextension · StableVia premises throughout · Fits asymmetric priority respecting inclusion in the designated scene · Why deduction with causal priority · near proximity · steady non-twinkling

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

**Back-translation**

Suppose steadiness and nearness are coextensive in every scene and every planet shines steadily in every scene. Both sets of syllogistic premises hold throughout, and all planets are near throughout. For any fitting relation giving nearness priority over steadiness in the actual scene, nearness explains steady light there and steady light does not explain nearness.

**Scope of the reconstruction**

The inference is stable across scenes. The causal premise is imposed only at the designated one.

[Lean 4 · stablePriority](../../corpus/chapters/Aristotle.lean#L555)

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
