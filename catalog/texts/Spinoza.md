# Benedictus de Spinoza

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Branches and proof paths](../STRUCTURE.md#spinoza)

[All numbered propositions and foundations](../ETHICA.md) · [Interpretive scope](../../corpus/ethics/README.md)

[SPN-001](#spn-001) · [SPN-002](#spn-002) · [SPN-003](#spn-003) · [SPN-004](#spn-004) · [SPN-005](#spn-005) · [SPN-006](#spn-006) · [SPN-007](#spn-007) · [SPN-008](#spn-008)

[SPN-009](#spn-009) · [SPN-010](#spn-010) · [SPN-011](#spn-011) · [SPN-012](#spn-012) · [SPN-013](#spn-013) · [SPN-014](#spn-014) · [SPN-015](#spn-015) · [SPN-016](#spn-016)

[SPN-017](#spn-017) · [SPN-018](#spn-018) · [SPN-019](#spn-019) · [SPN-020](#spn-020) · [SPN-021](#spn-021) · [SPN-022](#spn-022) · [SPN-023](#spn-023) · [SPN-024](#spn-024)

[SPN-025](#spn-025) · [SPN-026](#spn-026) · [SPN-027](#spn-027) · [SPN-028](#spn-028) · [SPN-029](#spn-029) · [SPN-030](#spn-030) · [SPN-031](#spn-031) · [SPN-032](#spn-032)

[SPN-033](#spn-033) · [SPN-034](#spn-034) · [SPN-035](#spn-035) · [SPN-036](#spn-036) · [SPN-037](#spn-037) · [SPN-038](#spn-038) · [SPN-039](#spn-039) · [SPN-040](#spn-040)

[SPN-041](#spn-041) · [SPN-042](#spn-042) · [SPN-043](#spn-043) · [SPN-044](#spn-044) · [SPN-045](#spn-045) · [SPN-046](#spn-046) · [SPN-047](#spn-047) · [SPN-048](#spn-048)

[SPN-049](#spn-049) · [SPN-050](#spn-050) · [SPN-051](#spn-051) · [SPN-052](#spn-052) · [SPN-053](#spn-053) · [SPN-054](#spn-054) · [SPN-055](#spn-055) · [SPN-056](#spn-056)

[SPN-057](#spn-057) · [SPN-058](#spn-058) · [SPN-059](#spn-059) · [SPN-060](#spn-060) · [SPN-061](#spn-061) · [SPN-062](#spn-062) · [SPN-063](#spn-063) · [SPN-064](#spn-064)

[SPN-065](#spn-065) · [SPN-066](#spn-066) · [SPN-067](#spn-067) · [SPN-068](#spn-068) · [SPN-069](#spn-069) · [SPN-070](#spn-070) · [SPN-071](#spn-071) · [SPN-072](#spn-072)

[SPN-073](#spn-073) · [SPN-074](#spn-074) · [SPN-075](#spn-075) · [SPN-076](#spn-076) · [SPN-077](#spn-077) · [SPN-078](#spn-078) · [SPN-079](#spn-079) · [SPN-080](#spn-080)

[SPN-081](#spn-081) · [SPN-082](#spn-082) · [SPN-083](#spn-083) · [SPN-084](#spn-084) · [SPN-085](#spn-085) · [SPN-086](#spn-086) · [SPN-087](#spn-087) · [SPN-088](#spn-088)

[SPN-089](#spn-089) · [SPN-090](#spn-090) · [SPN-091](#spn-091) · [SPN-092](#spn-092) · [SPN-093](#spn-093) · [SPN-094](#spn-094) · [SPN-095](#spn-095) · [SPN-096](#spn-096)

[SPN-097](#spn-097) · [SPN-098](#spn-098) · [SPN-099](#spn-099) · [SPN-100](#spn-100) · [SPN-101](#spn-101) · [SPN-102](#spn-102) · [SPN-103](#spn-103) · [SPN-104](#spn-104)

[SPN-105](#spn-105) · [SPN-106](#spn-106) · [SPN-107](#spn-107) · [SPN-108](#spn-108) · [SPN-109](#spn-109) · [SPN-110](#spn-110) · [SPN-111](#spn-111) · [SPN-112](#spn-112)

[SPN-113](#spn-113) · [SPN-114](#spn-114) · [SPN-115](#spn-115) · [SPN-116](#spn-116) · [SPN-117](#spn-117) · [SPN-118](#spn-118) · [SPN-119](#spn-119) · [SPN-120](#spn-120)

[SPN-121](#spn-121) · [SPN-122](#spn-122) · [SPN-123](#spn-123) · [SPN-124](#spn-124) · [SPN-125](#spn-125) · [SPN-126](#spn-126) · [SPN-127](#spn-127) · [SPN-128](#spn-128)

[SPN-129](#spn-129) · [SPN-130](#spn-130) · [SPN-131](#spn-131) · [SPN-132](#spn-132) · [SPN-133](#spn-133) · [SPN-134](#spn-134)

## SPN-001

**Priority as asymmetric conceptual dependence**

Benedictus de Spinoza · Ethica · [Ip1 · Id3, Id5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit60>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-001) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip1](../ETHICA.md#ip1)

Definitions 3 and 5 give the mode a bearer through which it is conceived. The proof reads priority in nature as this dependence together with the absence of the reverse dependence.

> Substantia prior est natura suis affectionibus.

*Interpretive model*

Mode modification · Sub substance · through conceptual dependence

Used by [SPN-044](#spn-044)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (x : X), (m.Mode x) ⟶ ∃ y, m.Sub y ∧ m.inOf x y ∧
m.through x y ∧ ¬ m.through y x
```

**Back-translation**

Every mode is in some substance through which it is conceived. That substance is never conceived through this mode.

**Scope of the reconstruction**

The definition of a mode already supplies a distinct substantial bearer. The asymmetry concerns conception and says nothing about which came earlier.

[Lean 4 · p1Priority](../../corpus/chapters/Spinoza.lean#L55)

```lean
theorem p1Priority {X A E : Type} {m : P1Lang X A E} {x : X} (mode : m.Mode x) :
    ∃ y, m.Sub y ∧ m.inOf x y ∧ m.through x y ∧ ¬ m.through y x
```

## SPN-002

**Disjoint attributes and shared ground**

Benedictus de Spinoza · Ethica · [Ip2 · Id3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit62>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-002) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip2](../ETHICA.md#ip2)

The demonstration appeals to the independent conception of each substance. The argument here needs a separate account of what counts as common, supplied by the scope premise.

> Duae substantiae, diversa attributa habentes, nihil inter se commune habent.

*Conditional inference*

common commonality · scope possible links · disjoint absence of shared attributes

Used by [SPN-007](#spn-007)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x,
common y x ⟶ (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y) ⟶ ∀ (y
x : X), (m.Sub y) ⟶ (m.Sub x) ⟶ (¬ ∃ a, m.attr y a ∧ m.attr x a) ⟶ ¬ common y x
```

**Back-translation**

Under the Part I assumptions, take any relation of commonality requiring a shared attribute or conceptual dependence in either direction. Two substances with no shared attribute lack this commonality.

**Scope of the reconstruction**

Which relations count as grounds of commonality is a condition on the interpretation of Ip2.

[Lean 4 · p1Apart](../../corpus/chapters/Spinoza.lean#L62)

```lean
theorem p1Apart {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (common : X → X → Prop)
    (scope : ∀ y x, common y x →
      (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y)
    {y x : X} (sy : m.Sub y) (sx : m.Sub x)
    (disjoint : ¬ ∃ a, m.attr y a ∧ m.attr x a) : ¬ common y x
```

## SPN-003

**No cause without a common ground**

Benedictus de Spinoza · Ethica · [Ip3 · Ia4–5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit67>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-003) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip3](../ETHICA.md#ip3)

Axiom 5 rules out understanding either thing through the other. Axiom 4 requires just such dependence for an effect on its cause.

> Quae res nihil commune inter se habent, earum una alterius causa esse non potest.

*Conditional inference*

common shared ground · through conceptual dependence · causes efficient dependence

Used by [SPN-007](#spn-007)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x, ¬
common y x ⟶ ¬ m.through x y) ⟶ ∀ (y x : X), (¬ common y x) ⟶ ¬ m.causes y x
```

**Back-translation**

Assume the Part I rules and that lacking common ground excludes conception of the second thing through the first. Whenever the pair lacks common ground, the first does not cause the second.

**Scope of the reconstruction**

The formula excludes a causal link for the given pair. The Latin claim about impossibility has no separate modal operator here.

[Lean 4 · p1NoCommon](../../corpus/chapters/Spinoza.lean#L79)

```lean
theorem p1NoCommon {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (common : X → X → Prop) (a5 : ∀ y x, ¬ common y x → ¬ m.through x y)
    {y x : X} (apart : ¬ common y x) : ¬ m.causes y x
```

## SPN-004

**The sources of individuation**

Benedictus de Spinoza · Ethica · [Ip4 · Ia1, Id3–5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit72>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-004) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip4](../ETHICA.md#ip4)

Ip4 asks what distinguishes things outside the intellect. Spinoza invokes substances, their attributes and their affections. The later move of setting affections aside enters only in the next step of Ip5.

> Duae, aut plures res distinctae, vel inter se distinguuntur ex diversitate attributorum substantiarum, vel ex diversitate earundem affectionum.

*Conditional inference*

actual existent · Sub substance · attr has an attribute · onlyModes distinguished only by affections · Diff disagreement over an attribute

Used by [SPN-005](#spn-005)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (x y : X), m.actual x ⟶ m.actual y ⟶ m.Sub x ⟶
m.Sub y ⟶ (m.actual x ⟶ m.actual y ⟶ m.Sub x ⟶ m.Sub y ⟶ (∀ a, m.attr x a ↔ m.attr y
a) ⟶ ¬ m.onlyModes x y ⟶ x = y) ⟶ x ≠ y ⟶ m.Diff x y ∨ m.onlyModes x y
```

**Back-translation**

For two actual substances, suppose agreement in every attribute together with absence of a merely modal distinction entails identity. If the substances are distinct, some attribute differs or the distinction is merely modal.

**Scope of the reconstruction**

Ip4 ranges over things. This test restricts the pair to substances. The identity criterion supplies the alternatives, leaving the dismissal of modal differences to Ip5.

[Lean 4 · p1Distinction](../../corpus/chapters/Spinoza.lean#L87)

```lean
theorem p1Distinction {X A E : Type} {m : P1Lang X A E} {x y : X}
    (ex : m.actual x) (ey : m.actual y) (sx : m.Sub x) (sy : m.Sub y)
    (exhaust : m.actual x → m.actual y → m.Sub x → m.Sub y →
      (∀ a, m.attr x a ↔ m.attr y a) → ¬ m.onlyModes x y → x = y)
    (ne : x ≠ y) : m.Diff x y ∨ m.onlyModes x y
```

## SPN-005

**What remains after modifications are set aside**

Benedictus de Spinoza · Ethica · [Ip5 dem. · Ip4, Ip1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem86>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-005) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip5](../ETHICA.md#ip5)

Proposition 5 sets affections aside because substance is prior to them. The proof represents the force of that step by discard, which excludes individuation solely by modifications.

> depositis ergo affectionibus, et in se considerata, hoc est (per Defin. 3. et Axiom. 6.) vere considerata, non poterit concipi ab alia distingui

*Conditional inference*

exhaust basis of distinction · discard exclusion of purely modal individuation · Diff unequal profiles

Uses [SPN-004](#spn-004)

Used by [SPN-006](#spn-006)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.actual x) ⟶ (m.actual
y) ⟶ (m.Sub x) ⟶ (m.Sub y) ⟶ (x ≠ y) ⟶ m.Diff x y
```

**Back-translation**

Under the Part I rules, every pair of distinct actual substances differs in at least one attribute.

**Scope of the reconstruction**

The rule called discard carries the argument for setting affections aside. The conclusion still permits overlap in other attributes.

[Lean 4 · p1Distinguish](../../corpus/chapters/Spinoza.lean#L99)

```lean
theorem p1Distinguish {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x y : X} (ex : m.actual x) (ey : m.actual y)
    (sx : m.Sub x) (sy : m.Sub y) (ne : x ≠ y) : m.Diff x y
```

## SPN-006

**A common attribute and identity of substance**

Benedictus de Spinoza · Ethica · [Ip5 · Id4, Ip4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-006) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip5](../ETHICA.md#ip5)

Different attribute profiles can overlap. To infer identity from a single shared attribute, Key makes each attribute determine an essence and profile transfers this identity to the remaining attributes.

> In rerum natura non possunt dari duae, aut plures substantiae ejusdem naturae, sive attributi.

*Conditional inference*

Key each attribute fixes an essence · profile equal essences share all attributes

Uses [SPN-005](#spn-005)

Used by [SPN-007](#spn-007) · [SPN-011](#spn-011) · [SPN-016](#spn-016) · [SPN-017](#spn-017)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x y : X) (a : A),
(m.actual x) ⟶ (m.actual y) ⟶ (m.Sub x) ⟶ (m.Sub y) ⟶ (m.attr x a) ⟶ (m.attr y a) ⟶
x = y
```

**Back-translation**

Given the Part I rules and an attribute key determining essence, any two actual substances possessing a common attribute coincide.

**Scope of the reconstruction**

An attribute must pick out the same essence whichever bearer has it. This interpretation of Id4 does much of the work.

[Lean 4 · p1Shared](../../corpus/chapters/Spinoza.lean#L104)

```lean
theorem p1Shared {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x y : X} {a : A}
    (ex : m.actual x) (ey : m.actual y) (sx : m.Sub x) (sy : m.Sub y)
    (hx : m.attr x a) (hy : m.attr y a) : x = y
```

## SPN-007

**Why one substance cannot produce another**

Benedictus de Spinoza · Ethica · [Ip6 · Ip2–3, Ip5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit96>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-007) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip6](../ETHICA.md#ip6)

The main proof passes from a shared attribute to identity and from lack of common ground to exclusion of production. It inherits the reading of common ground in the second proposition.

> Una substantia non potest produci ab alia substantia.

*Conditional inference*

scope exhaustive alternatives for commonality · a5 absence of conceptual overlap

Uses [SPN-002](#spn-002) · [SPN-003](#spn-003) · [SPN-006](#spn-006)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (common : X ⟶ X ⟶ Prop),
(∀ y x, ¬ common y x ⟶ ¬ m.through x y) ⟶ (∀ y x, common y x ⟶ (∃ a, m.attr y a ∧
m.attr x a) ∨ m.through y x ∨ m.through x y) ⟶ ∀ (y x : X), (m.actual y) ⟶ (m.actual
x) ⟶ (m.Sub y) ⟶ (m.Sub x) ⟶ (y ≠ x) ⟶ ¬ m.causes y x
```

**Back-translation**

Assume the Part I rules and attribute key. For each ordered pair, lack of common ground excludes conceiving the second through the first. Common ground requires a shared attribute or conceptual dependence in either direction. For any two distinct actual substances, the first cannot cause the second.

**Scope of the reconstruction**

The proof follows the route via Ip2, Ip3 and Ip5. The full premises also imply uniqueness of actual substance, so the distinct pair belongs to the reductio.

[Lean 4 · p1NoProduction](../../corpus/chapters/Spinoza.lean#L114)

```lean
theorem p1NoProduction {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (common : X → X → Prop) (a5 : ∀ y x, ¬ common y x → ¬ m.through x y)
    (scope : ∀ y x, common y x →
      (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y)
    {y x : X} (ey : m.actual y) (ex : m.actual x)
    (sy : m.Sub y) (sx : m.Sub x) (ne : y ≠ x) : ¬ m.causes y x
```

## SPN-008

**A shorter route excluding external production**

Benedictus de Spinoza · Ethica · [Ip6c, second proof · Ia4, Id3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#cor102>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-008) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip6](../ETHICA.md#ip6)

The alternative demonstration of the corollary asks how a substance caused from outside could be conceived through itself. This route uses conceptual dependence without a comparison of attributes.

> Nam si substantia ab alio posset produci, ejus cognitio a cognitione suae causae deberet pendere (per Axiom. 4.); adeoque (per Defin. 3.) non esset substantia.

*Conditional inference*

Sub conceived through itself alone · causes causal relation · a4 conceptual condition

Used by [SPN-009](#spn-009) · [SPN-015](#spn-015)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.Sub x) ⟶ (y ≠ x) ⟶
¬m.causes y x
```

**Back-translation**

Under the Part I rules, no thing distinct from a given substance causes it.

**Scope of the reconstruction**

This result extends to external causes of any kind. The inference depends on reading conception through itself as excluding constitutive dependence on another.

[Lean 4 · p1External](../../corpus/chapters/Spinoza.lean#L126)

```lean
theorem p1External {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x y : X} (sx : m.Sub x)
    (ne : y ≠ x) : ¬m.causes y x
```

## SPN-009

**Existence belongs to the nature of substance**

Benedictus de Spinoza · Ethica · [Ip7 · Ip6c, Id1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem114>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-009) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip7](../ETHICA.md#ip7)

The text passes from exclusion of an external producer to being a cause of oneself. The premise grounds makes explicit that a substance must have one of these explanations.

> Substantia non potest produci ab alio (per Coroll. Prop. praeced.) erit itaque causa sui

*Conditional inference*

grounds self-causation or external production · entailsBeing essence involves existence

Uses [SPN-008](#spn-008)

Used by [SPN-010](#spn-010) · [SPN-029](#spn-029) · [SPN-058](#spn-058)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ m.entailsBeing
x
```

**Back-translation**

Under the Part I rules, the essence of every substance involves existence.

**Scope of the reconstruction**

The alternatives of self-causation and an external cause are assumed exhaustive for substances. The exclusion of an external cause alone would leave an explanatory gap.

[Lean 4 · p1Being](../../corpus/chapters/Spinoza.lean#L130)

```lean
theorem p1Being {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x : X} (sx : m.Sub x) : m.entailsBeing x
```

## SPN-010

**A substance cannot be conceived as absent**

Benedictus de Spinoza · Ethica · [Ip7 and Ip11 dem. 1 · Ia7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem250>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-010) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip7](../ETHICA.md#ip7)

The opening proof of proposition 11 uses axiom 7 to move from conceivable absence to an essence that fails to involve existence. The formal result gives this argument for any substance under proposition 7.

> Si negas, concipe si fieri potest, Deum non existere. Ergo (per Axiom. 7.) ejus essentia non involvit existentiam.

*Derived lemma*

Necessary inconceivability of absence · a7 test for absence

Uses [SPN-009](#spn-009)

Used by [SPN-011](#spn-011) · [SPN-014](#spn-014) · [SPN-015](#spn-015) · [SPN-016](#spn-016) · [SPN-018](#spn-018) · [SPN-019](#spn-019) · [SPN-036](#spn-036)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ m.Necessary x
```

**Back-translation**

Under the Part I rules, the absence of any substance is inconceivable.

**Scope of the reconstruction**

Necessity is represented by inconceivability of absence. An inference to actuality would also use the realization rule.

[Lean 4 · p1Necessity](../../corpus/chapters/Spinoza.lean#L137)

```lean
theorem p1Necessity {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x : X} (sx : m.Sub x) : m.Necessary x
```

## SPN-011

**A limit would require a second substance**

Benedictus de Spinoza · Ethica · [Ip8 · Id2, Ip5, Ip7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit119>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-011) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip8](../ETHICA.md#ip8)

A limit requires something of the same kind. The model takes that to be another substance sharing an attribute and uses the rule that converts necessity into actuality.

> Omnis substantia est necessario infinita.

*Conditional inference*

finite limited in kind · limit same-kind substantial limiter · Key essence criterion

Uses [SPN-006](#spn-006) · [SPN-010](#spn-010)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (finite : X ⟶ Prop), (∀
x, m.Sub x ⟶ finite x ⟶ ∃ y a, m.Sub y ∧ y ≠ x ∧ m.attr y a ∧ m.attr x a) ⟶ ∀ (x :
X), (m.Sub x) ⟶ ¬ finite x
```

**Back-translation**

Given the Part I rules and the attribute key, suppose every finite substance has a distinct substance sharing an attribute with it. Then no substance is finite in this sense.

**Scope of the reconstruction**

The test uses a same-kind limiter and expresses infinity by exclusion of finitude. It leaves the positive account of absolute infinity open.

[Lean 4 · p1Unbounded](../../corpus/chapters/Spinoza.lean#L141)

```lean
theorem p1Unbounded {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (finite : X → Prop)
    (limit : ∀ x, m.Sub x → finite x → ∃ y a, m.Sub y ∧ y ≠ x ∧ m.attr y a ∧ m.attr x a)
    {x : X} (sx : m.Sub x) : ¬ finite x
```

## SPN-012

**Greater reality as strict inclusion**

Benedictus de Spinoza · Ethica · [Ip9 · Id4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit216>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-012) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip9](../ETHICA.md#ip9)

The text moves directly from more reality to more attributes by definition 4. Strict inclusion of expressed determinations supplies a particular ordering for that comparison.

> Quo plus realitatis, aut esse unaquaeque res habet, eo plura attributa ipsi competunt.

*Interpretive model*

reality expressed determinations · name attribute assigned to a determination · full representation

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (reality : X ⟶ E ⟶ Prop) (name : E ⟶ A), (∀ x e,
reality x e ↔ m.attr x (name e)) ⟶ (∀ x a, m.attr x a ⟶ ∃ e, name e = a) ⟶ ∀ (x y :
X), (∀ e, reality x e ⟶ reality y e) ⟶ (∃ e, reality y e ∧ ¬ reality x e) ⟶ (∀ a,
m.attr x a ⟶ m.attr y a) ∧ ∃ a, m.attr y a ∧ ¬ m.attr x a
```

**Back-translation**

Suppose a thing has each determination of reality exactly when it has the corresponding attribute, and every possessed attribute corresponds to some determination. If the second thing has all the first thing’s determinations and at least one additional determination, its attributes strictly include the first thing’s attributes.

**Scope of the reconstruction**

The order is strict inclusion. A comparison of the cardinalities of infinite sets would require a different argument.

[Lean 4 · p1Reality](../../corpus/chapters/Spinoza.lean#L151)

```lean
theorem p1Reality {X A E : Type} (m : P1Lang X A E) (reality : X → E → Prop)
    (name : E → A) (expresses : ∀ x e, reality x e ↔ m.attr x (name e))
    (full : ∀ x a, m.attr x a → ∃ e, name e = a)
    {x y : X} (extendBy : ∀ e, reality x e → reality y e)
    (extra : ∃ e, reality y e ∧ ¬ reality x e) :
    (∀ a, m.attr x a → m.attr y a) ∧ ∃ a, m.attr y a ∧ ¬ m.attr x a
```

## SPN-013

**Conceptual independence of an attribute**

Benedictus de Spinoza · Ethica · [Ip10 · Id3–4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit219>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-013) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip10](../ETHICA.md#ip10)

The proof proceeds from what constitutes the essence of substance to independent conception. The transfer premise says that if an attribute depends on another, its bearer must be conceived through something distinct from itself.

> Unumquodque unius substantiae attributum per se concipi debet.

*Interpretive model*

needs attribute dependence · transfer external consequence for the bearer

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (needs : A ⟶ A ⟶ Prop), (∀ y a b, m.attr y a ⟶
needs a b ⟶ b ≠ a ⟶ ∃ z, z ≠ y ∧ m.through y z) ⟶ ∀ (x : X) (a : A), (m.Sub x) ⟶
(m.attr x a) ⟶ ∀ b, needs a b ⟶ b = a
```

**Back-translation**

Suppose that whenever an attribute needs a different attribute, its bearer is conceived through some other thing. Each attribute of a substance can then need only itself.

**Scope of the reconstruction**

A separate premise connects dependence between attributes to the way a bearer is conceived. The conclusion places a restriction on needs without requiring self-dependence.

[Lean 4 · p1Attribute](../../corpus/chapters/Spinoza.lean#L165)

```lean
theorem p1Attribute {X A E : Type} {m : P1Lang X A E}
    (needs : A → A → Prop)
    (transfer : ∀ y a b, m.attr y a → needs a b → b ≠ a →
      ∃ z, z ≠ y ∧ m.through y z)
    {x : X} {a : A} (sx : m.Sub x) (ha : m.attr x a) :
    ∀ b, needs a b → b = a
```

## SPN-014

**The first demonstration of divine necessity**

Benedictus de Spinoza · Ethica · [Ip11 dem. 1 · Id6, Ip7, Ia7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit248>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-014) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip11](../ETHICA.md#ip11)

The first demonstration supposes God conceivable as absent. The classification of God as substance supplies the application of proposition 7. Actual existence uses an additional realization rule elsewhere.

> Deus, sive substantia constans infinitis attributis, quorum unumquodque aeternam, et infinitam essentiam exprimit, necessario existit.

*Conditional inference*

d6 God as substance · Necessary absence cannot be conceived

Uses [SPN-010](#spn-010)

Used by [SPN-016](#spn-016) · [SPN-017](#spn-017) · [SPN-022](#spn-022) · [SPN-027](#spn-027) · [SPN-048](#spn-048)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ m.Necessary m.god
```

**Back-translation**

Under the Part I rules, the absence of God cannot be conceived.

**Scope of the reconstruction**

The theorem uses God’s classification as a substance and the first demonstration of Ip11. The other demonstrations have different starting points.

[Lean 4 · p1God](../../corpus/chapters/Spinoza.lean#L177)

```lean
theorem p1God {X A E : Type} {m : P1Lang X A E} (h : P1Base m) : m.Necessary m.god
```

## SPN-015

**An attribute cannot license partition**

Benedictus de Spinoza · Ethica · [Ip12 · Ip6–7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit341>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-015) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip12](../ETHICA.md#ip12)

The first branch treats the parts as substances and the second considers the whole ceasing to be. The premise dilemma compresses the steps connecting retained nature with external production.

> Nullum substantiae attributum potest vere concipi, ex quo sequatur, substantiam posse dividi.

*Conditional inference*

entailsDivision partition implied by an attribute · dilemma production or possible loss

Uses [SPN-008](#spn-008) · [SPN-010](#spn-010)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ ∀
(entailsDivision : A ⟶ Prop), (∀ a, m.attr x a ⟶ entailsDivision a ⟶ (∃ y, m.Sub y ∧
x ≠ y ∧ m.causes x y) ∨ m.absentConceivable x) ⟶ ∀ a, m.attr x a ⟶ ¬ entailsDivision
a
```

**Back-translation**

Under the Part I rules, fix a substance. Suppose that if any of its attributes implies division, either the substance causes a distinct substance or its own absence is conceivable. None of its attributes implies division.

**Scope of the reconstruction**

The premise requires at least one of two consequences of division. The preceding propositions rule out each alternative separately.

[Lean 4 · p1Partition](../../corpus/chapters/Spinoza.lean#L181)

```lean
theorem p1Partition {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    {x : X} (sx : m.Sub x) (entailsDivision : A → Prop)
    (dilemma : ∀ a, m.attr x a → entailsDivision a →
        (∃ y, m.Sub y ∧ x ≠ y ∧ m.causes x y) ∨ m.absentConceivable x) :
    ∀ a, m.attr x a → ¬ entailsDivision a
```

## SPN-016

**The two horns of dividing infinite substance**

Benedictus de Spinoza · Ethica · [Ip13 · Ip5, Ip7, Ip11](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit358>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-016) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip13](../ETHICA.md#ip13)

Spinoza asks whether the parts would retain absolutely infinite nature. The proof encodes the consequences of each answer, including the assumption that loss of this nature would make divine absence conceivable.

> Substantia absolute infinita est indivisibilis.

*Conditional inference*

division proposed partition · casesOfDivision retention or loss of substantial nature

Uses [SPN-006](#spn-006) · [SPN-010](#spn-010) · [SPN-014](#spn-014)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (division : Prop),
(division ⟶ (∃ x y a, m.Sub x ∧ m.Sub y ∧ x ≠ y ∧ m.attr x a ∧ m.attr y a) ∨
m.absentConceivable m.god) ⟶ ¬ division
```

**Back-translation**

Under the Part I rules and attribute key, suppose a proposed division would yield two distinct substances sharing an attribute or make God’s absence conceivable. That division is impossible under these conditions.

**Scope of the reconstruction**

Division is a proposition supplied to the test. The way the parts would retain or lose infinite nature is compressed into the conditional.

[Lean 4 · p1Indivisible](../../corpus/chapters/Spinoza.lean#L193)

```lean
theorem p1Indivisible {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (division : Prop)
    (casesOfDivision : division → (∃ x y a, m.Sub x ∧ m.Sub y ∧ x ≠ y ∧ m.attr x a ∧ m.attr y a)
      ∨ m.absentConceivable m.god) : ¬ division
```

## SPN-017

**No second actual substance**

Benedictus de Spinoza · Ethica · [Ip14 dem., first step · Id6, Ip5, Ip11](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-017) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip14](../ETHICA.md#ip14)

A second substance would disclose an attribute which cannot be denied of God. The model supplies coverage of attributes and uses Key to move from overlap to identity.

> Praeter Deum nulla dari, neque concipi potest substantia.

*Conditional inference*

covers God has each substantial attribute · realize passage to actuality

Uses [SPN-006](#spn-006) · [SPN-014](#spn-014)

Used by [SPN-018](#spn-018) · [SPN-019](#spn-019) · [SPN-028](#spn-028) · [SPN-034](#spn-034) · [SPN-036](#spn-036) · [SPN-043](#spn-043) · [SPN-050](#spn-050)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x) ⟶
(m.Sub x) ⟶ x = m.god
```

**Back-translation**

Under the Part I rules and attribute key, every actual substance is identical with God.

**Scope of the reconstruction**

God’s possession of every attribute possessed by any substance enters through the coverage premise. This step starts with actuality.

[Lean 4 · p1Actual](../../corpus/chapters/Spinoza.lean#L203)

```lean
theorem p1Actual {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (ex : m.actual x) (sx : m.Sub x) : x = m.god
```

## SPN-018

**No second conceivable substance**

Benedictus de Spinoza · Ethica · [Ip14 dem., second step](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-018) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip14](../ETHICA.md#ip14)

The remaining question concerns a merely conceivable substance. Its necessary existence is converted to actuality before applying the preceding result.

> Nam si posset concipi, deberet necessario concipi, ut existens

*Conditional inference*

conceivable can be conceived · actual exists · Key cross-bearer interpretation

Uses [SPN-010](#spn-010) · [SPN-017](#spn-017)

Used by [SPN-019](#spn-019) · [SPN-046](#spn-046)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.Sub x) ⟶
(m.actual x ∨ m.conceivable x) ⟶ x = m.god
```

**Back-translation**

Under the Part I rules and attribute key, each actual or conceivable substance is identical with God.

**Scope of the reconstruction**

The realization rule is strong enough to give actuality for every substance. The displayed qualification tracks the two cases Spinoza addresses.

[Lean 4 · p1Unique](../../corpus/chapters/Spinoza.lean#L208)

```lean
theorem p1Unique {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (sx : m.Sub x) (given : m.actual x ∨ m.conceivable x) : x = m.god
```

## SPN-019

**One bearer for being and conception**

Benedictus de Spinoza · Ethica · [Ip15 dem. · Ia1, Id3, Id5, Ip14](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-019) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip15](../ETHICA.md#ip15)

The argument turns on everything being in itself or in another. The division premise classifies each case and definition 5 locates the mode in its substantial bearer.

> Quicquid est, in Deo est, et nihil sine Deo esse, neque concipi potest.

*Interpretive model*

division substance or mode · inOf inherence · through dependence in conception

Uses [SPN-010](#spn-010) · [SPN-017](#spn-017) · [SPN-018](#spn-018)

Used by [SPN-020](#spn-020) · [SPN-024](#spn-024) · [SPN-033](#spn-033) · [SPN-036](#spn-036) · [SPN-059](#spn-059)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x ∨
m.conceivable x) ⟶ m.inOf x m.god ∧ m.through x m.god
```

**Back-translation**

Under the Part I rules and attribute key, every actual or conceivable thing is both in God and conceived through God.

**Scope of the reconstruction**

Both relations hold for either input under the classification of every candidate as substance or mode. The conclusion is stronger than the two clauses displayed separately in Ip15.

[Lean 4 · p1Dependence](../../corpus/chapters/Spinoza.lean#L215)

```lean
theorem p1Dependence {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (given : m.actual x ∨ m.conceivable x) : m.inOf x m.god ∧ m.through x m.god
```

## SPN-020

**Being in God and conception through God**

Benedictus de Spinoza · Ethica · [Ip15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-020) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip15](../ETHICA.md#ip15)

The wording joins being in God with the impossibility of conception without God. The model projects these consequences separately from its stronger account of a single bearer.

> Quicquid est, in Deo est, et nihil sine Deo esse, neque concipi potest.

*Conditional inference*

actual existence · conceivable thinkability · inOf inherence · through conceptual dependence

Uses [SPN-019](#spn-019)

Used by [SPN-027](#spn-027) · [SPN-028](#spn-028) · [SPN-044](#spn-044) · [SPN-098](#spn-098) · [SPN-108](#spn-108)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (∀ x, m.actual x ⟶ m.inOf x
m.god) ∧ (∀ x, m.conceivable x ⟶ m.through x m.god)
```

**Back-translation**

Under the Part I rules and attribute key, everything actual is in God, and everything conceivable is conceived through God.

**Scope of the reconstruction**

The two implications have different antecedents. Being in God leaves room for a mode to be distinct from God.

[Lean 4 · p1Clauses](../../corpus/chapters/Spinoza.lean#L223)

```lean
theorem p1Clauses {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) :
    (∀ x, m.actual x → m.inOf x m.god) ∧
    (∀ x, m.conceivable x → m.through x m.god)
```

## SPN-021

**Two interpretations of the shared assumptions**

Benedictus de Spinoza · Ethica · [Ip5 · Ip11, Ip14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-021) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip5](../ETHICA.md#ip5)

The two samples vary the status of a candidate while retaining the listed premises. They test the assumptions used to read proposition 5. The text offers no enumeration of such models.

> In rerum natura non possunt dari duae, aut plures substantiae ejusdem naturae, sive attributi.

*Model witness*

p1Sample two Boolean candidates · two switches a mode into a second substance · P1Base background assumptions

Used by [SPN-022](#spn-022) · [SPN-023](#spn-023) · [SPN-024](#spn-024)

**Formal logic**

```text
∀ (two : 𝔹), P1Base (p1Sample two)
```

**Back-translation**

Each setting of the sample’s two-valued parameter satisfies every Part I base assumption.

**Scope of the reconstruction**

The parameter varies the role of the second candidate. Each model has two objects and an infinite range of attribute indices. Both satisfy the selected premises.

[Lean 4 · p1Variants](../../corpus/chapters/Spinoza.lean#L247)

```lean
theorem p1Variants (two : Bool) : P1Base (p1Sample two)
```

## SPN-022

**Different profiles can share an attribute**

Benedictus de Spinoza · Ethica · [Ip5 · Ip11, Ip14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-022) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip5](../ETHICA.md#ip5)

The sample gives two distinct substances overlapping on every positive index. It tests the missing passage from one common attribute to the same essence.

> In rerum natura non possunt dari duae, aut plures substantiae ejusdem naturae, sive attributi.

*Countermodel*

p1Sample true two substances · Key attribute-to-essence rule · 0 and 1 attribute indices

Uses [SPN-014](#spn-014) · [SPN-021](#spn-021)

**Formal logic**

```text
P1Base (p1Sample true) ∧ ¬(p1Sample true).Key ∧ (p1Sample true).Necessary (p1Sample
true).god ∧ (∃ x, (p1Sample true).Sub x ∧ (p1Sample true).actual x ∧ x ≠ (p1Sample
true).god ∧ (∃ a, (p1Sample true).attr x a ∧ (p1Sample true).attr (p1Sample
true).god a) ∧ ¬(p1Sample true).inOf x (p1Sample true).god)
```

**Back-translation**

In the two-substance sample the Part I base holds, the attribute key fails and God’s absence is inconceivable. An actual substance distinct from God shares an attribute with God yet is outside God.

**Scope of the reconstruction**

This example tests the contribution of the attribute key to Ip5, Ip14 and Ip15. A second substance is allowed only by the weaker reconstruction.

[Lean 4 · p1Overlap](../../corpus/chapters/Spinoza.lean#L283)

```lean
theorem p1Overlap :
    P1Base (p1Sample true) ∧ ¬(p1Sample true).Key ∧ (p1Sample true).Necessary (p1Sample true).god ∧
    (∃ x, (p1Sample true).Sub x ∧ (p1Sample true).actual x ∧ x ≠ (p1Sample true).god ∧
      (∃ a, (p1Sample true).attr x a ∧ (p1Sample true).attr (p1Sample true).god a) ∧ ¬(p1Sample true).inOf x (p1Sample true).god)
```

## SPN-023

**Changing the attribute lookup cannot repair the example**

Benedictus de Spinoza · Ethica · [Ip5 · Id4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-023) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip5](../ETHICA.md#ip5)

Attribute 1 belongs to two substances with different essences. Any function assigning an essence to that attribute must therefore give the wrong answer for at least one of its bearers.

> In rerum natura non possunt dari duae, aut plures substantiae ejusdem naturae, sive attributi.

*Countermodel*

f assignment of essences to attributes · p1Sample true overlapping profiles

Uses [SPN-021](#spn-021)

**Formal logic**

```text
¬∃ f : ℕ ⟶ 𝔹, ∀ x a, (p1Sample true).Sub x ⟶ (p1Sample true).attr x a ⟶ (p1Sample
true).essence x = f a
```

**Back-translation**

In that sample no function from natural-number attribute labels to the two essence labels returns the bearer’s essence for every attribute of every substance.

**Scope of the reconstruction**

The shared index 1 would have to return two different values. This tests all replacements for the attribute key within one example.

[Lean 4 · p1NoKey](../../corpus/chapters/Spinoza.lean#L294)

```lean
theorem p1NoKey :
    ¬∃ f : Nat → Bool, ∀ x a, (p1Sample true).Sub x → (p1Sample true).attr x a → (p1Sample true).essence x = f a
```

## SPN-024

**Inherence without identity**

Benedictus de Spinoza · Ethica · [Ip15 · Id5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-024) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip15](../ETHICA.md#ip15)

Definition 5 makes the mode conceivable through another. The sample preserves that dependence while allowing the mode and its bearer to be distinct.

> Quicquid est, in Deo est, et nihil sine Deo esse, neque concipi potest.

*Model witness*

p1Sample false a substance and a distinct mode · Key attribute criterion

Uses [SPN-019](#spn-019) · [SPN-021](#spn-021)

Used by [SPN-047](#spn-047)

**Formal logic**

```text
P1Base (p1Sample false) ∧ (p1Sample false).Key ∧ (∃ x, (p1Sample false).Mode x ∧ x ≠
(p1Sample false).god ∧ (p1Sample false).actual x ∧ (p1Sample false).inOf x (p1Sample
false).god ∧ (p1Sample false).through x (p1Sample false).god)
```

**Back-translation**

The other sample satisfies the Part I base and the attribute key. Some actual mode differs from God, is in God and is conceived through God.

**Scope of the reconstruction**

The test exhibits compatibility of dependence with distinction. It makes no claim about how many modes there are in nature.

[Lean 4 · p1DistinctMode](../../corpus/chapters/Spinoza.lean#L303)

```lean
theorem p1DistinctMode :
    P1Base (p1Sample false) ∧ (p1Sample false).Key ∧
    (∃ x, (p1Sample false).Mode x ∧ x ≠ (p1Sample false).god ∧ (p1Sample false).actual x ∧ (p1Sample false).inOf x (p1Sample false).god ∧ (p1Sample false).through x (p1Sample false).god)
```

## SPN-025

**From an intelligible property to an efficient cause**

Benedictus de Spinoza · Ethica · [Ip16, Ip16c1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-025) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip16](../ETHICA.md#ip16)

The proof compares the consequences of a definition with what follows from divine nature. Coverage of the whole intelligible field and the move to efficient causation enter separately.

> Ex necessitate divinae naturae, infinita infinitis modis (hoc est, omnia, quae sub intellectum infinitum cadere possunt) sequi debent.

*Conditional inference*

field range of infinite intellect · covers property basis · follows necessary consequence · efficient causal reading

Used by [SPN-027](#spn-027) · [SPN-028](#spn-028) · [SPN-035](#spn-035) · [SPN-037](#spn-037) · [SPN-044](#spn-044) · [SPN-048](#spn-048) · [SPN-050](#spn-050)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (x : X), (f.field x) ⟶ f.follows x ∧
m.causes m.god x
```

**Back-translation**

For any system with the stated rules of divine consequence, everything in the field of intellect follows from divine nature and has God as its cause.

**Scope of the reconstruction**

The field is covered by properties of divine attributes by assumption. The proof does not count the ways in which things follow.

[Lean 4 · p1Consequence](../../corpus/chapters/Spinoza.lean#L324)

```lean
theorem p1Consequence {X A E : Type} {m : P1Lang X A E} (f : P1Flow m)
    {x : X} (understood : f.field x) : f.follows x ∧ m.causes m.god x
```

## SPN-026

**Infinite output need not exhaust the range**

Benedictus de Spinoza · Ethica · [Ip16 dem.](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-026) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip16](../ETHICA.md#ip16)

The parenthesis in proposition 16 specifies everything falling under infinite intellect. The successor function shows why an infinite collection alone would leave that scope unsettled.

> infinita infinitis modis (hoc est, omnia, quae sub intellectum infinitum cadere possunt)

*Countermodel*

output enumeration of consequences · x missed candidate

**Formal logic**

```text
∃ output : ℕ ⟶ ℕ, (∀ i j, output i = output j ⟶ i = j) ∧ ∃ x, ∀ i, output i ≠ x
```

**Back-translation**

There is a function on natural numbers giving distinct outputs to distinct inputs and missing at least one number.

**Scope of the reconstruction**

The successor example tests the inference from infinitude to coverage. Ip16 specifies the whole field of infinite intellect separately.

[Lean 4 · p1Omission](../../corpus/chapters/Spinoza.lean#L331)

```lean
theorem p1Omission :
    ∃ output : Nat → Nat, (∀ i j, output i = output j → i = j) ∧
      ∃ x, ∀ i, output i ≠ x
```

## SPN-027

**Acting by nature without external constraint**

Benedictus de Spinoza · Ethica · [Ip17 · Ip11, Ip15–16, Id7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit563>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-027) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip17](../ETHICA.md#ip17)

The account of action from divine nature also excludes an external constraint. Here a constraint would require an actual thing outside God, which proposition 15 rules out.

> Deus ex solis suae naturae legibus, et a nemine coactus agit.

*Conditional inference*

forces constraining agent · outside externality premise · follows consequence of divine nature

Uses [SPN-014](#spn-014) · [SPN-020](#spn-020) · [SPN-025](#spn-025)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (f : P1Flow m) (forces :
X ⟶ Prop), (∀ x, forces x ⟶ m.actual x ∧ ¬ m.inOf x m.god) ⟶ m.Necessary m.god ∧ (∀
x, f.field x ⟶ f.follows x) ∧ ¬ ∃ x, forces x
```

**Back-translation**

Under the Part I rules, key and consequence assumptions, suppose anything constraining God is actual and outside God. God’s absence is inconceivable, everything in the field follows from divine nature, and nothing constrains God.

**Scope of the reconstruction**

Constraint here always comes from outside. The account of what it means to act from one’s own nature is supplied by the consequence rules.

[Lean 4 · p1NoConstraint](../../corpus/chapters/Spinoza.lean#L337)

```lean
theorem p1NoConstraint {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (forces : X → Prop)
    (outside : ∀ x, forces x → m.actual x ∧ ¬ m.inOf x m.god) :
    m.Necessary m.god ∧ (∀ x, f.field x → f.follows x) ∧ ¬ ∃ x, forces x
```

## SPN-028

**The immanence of divine causation**

Benedictus de Spinoza · Ethica · [Ip18 · Ip14–15, Ip16c1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit665>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-028) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip18](../ETHICA.md#ip18)

The text first locates the effects in God and then excludes any other substance. The theorem keeps these two grounds of immanence visible.

> Deus est omnium rerum causa immanens, non vero transiens.

*Conditional inference*

causes efficient causation · inOf inherence · Sub substance

Uses [SPN-017](#spn-017) · [SPN-020](#spn-020) · [SPN-025](#spn-025)

Used by [SPN-034](#spn-034) · [SPN-042](#spn-042)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ x, m.actual
x ⟶ m.causes m.god x ∧ m.inOf x m.god) ∧ ¬ ∃ y, m.actual y ∧ m.Sub y ∧ y ≠ m.god
```

**Back-translation**

Given the Part I rules, key and consequence assumptions, God causes every actual thing and each is in God. There is no actual substance other than God.

**Scope of the reconstruction**

These clauses specify the relation of cause and effect used to read immanence. They do not introduce a general theory of transitive causation.

[Lean 4 · p1Immanent](../../corpus/chapters/Spinoza.lean#L345)

```lean
theorem p1Immanent {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) :
    (∀ x, m.actual x → m.causes m.god x ∧ m.inOf x m.god) ∧
    ¬ ∃ y, m.actual y ∧ m.Sub y ∧ y ≠ m.god
```

## SPN-029

**Eternity of God and of each attribute**

Benedictus de Spinoza · Ethica · [Ip19 · Id4, Id8, Ip7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit676>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-029) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip19](../ETHICA.md#ip19)

Definition 8 treats eternity through what follows from the definition of a thing. A further premise transfers eternity from substance to its attributes.

> Deus, sive omnia Dei attributa sunt aeterna.

*Conditional inference*

eternal existence by definition · timeless eternity as expressed by an attribute

Uses [SPN-009](#spn-009)

Used by [SPN-030](#spn-030)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (eternal : X ⟶ Prop) (timeless : A
⟶ Prop), (∀ x, m.entailsBeing x ⟶ eternal x) ⟶ (∀ x a, m.Sub x ⟶ m.attr x a ⟶
eternal x ⟶ timeless a) ⟶ eternal m.god ∧ ∀ a, m.attr m.god a ⟶ timeless a
```

**Back-translation**

Under the Part I base, suppose involvement of existence in essence gives eternity, and the attributes of an eternal substance are timeless. Then God is eternal and each divine attribute is timeless.

**Scope of the reconstruction**

The second implication makes explicit the transfer to attributes. Eternity has no measure in units of time here.

[Lean 4 · p1Eternal](../../corpus/chapters/Spinoza.lean#L354)

```lean
theorem p1Eternal {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (eternal : X → Prop) (timeless : A → Prop)
    (d8 : ∀ x, m.entailsBeing x → eternal x)
    (d4 : ∀ x a, m.Sub x → m.attr x a → eternal x → timeless a) :
    eternal m.god ∧ ∀ a, m.attr m.god a → timeless a
```

## SPN-030

**Coincidence of the explanatory attributes**

Benedictus de Spinoza · Ethica · [Ip20 · Id8, Ip19](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit695>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-030) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip20](../ETHICA.md#ip20)

The same attributes express essence and existence. The comparison in Lean yields agreement on those attributes. Identity in the sense asserted in the proposition would require interpreting this agreement.

> Dei existentia, ejusque essentia unum et idem sunt.

*Interpretive model*

nature and being attributes explaining essence and existence · timeless eternal attribute

Uses [SPN-029](#spn-029)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (eternal : X ⟶ Prop) (timeless : A
⟶ Prop), (∀ x, m.entailsBeing x ⟶ eternal x) ⟶ (∀ x a, m.Sub x ⟶ m.attr x a ⟶
eternal x ⟶ timeless a) ⟶ ∀ (nature being : A ⟶ Prop), (∀ a, nature a ↔ m.attr m.god
a) ⟶ (∀ a, being a ↔ m.attr m.god a ∧ timeless a) ⟶ (∀ a, nature a ↔ being a)
```

**Back-translation**

Given the Part I base and the two transfers of eternity, suppose the attributes expressing divine nature are exactly God’s attributes and those expressing divine being exactly the timeless ones among them. Every attribute expresses divine nature if and only if it expresses divine being.

**Scope of the reconstruction**

Agreement on expressions by attributes is the precise extent of the identity test.

[Lean 4 · p1Identity](../../corpus/chapters/Spinoza.lean#L363)

```lean
theorem p1Identity {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (eternal : X → Prop) (timeless : A → Prop)
    (d8 : ∀ x, m.entailsBeing x → eternal x)
    (d4 : ∀ x a, m.Sub x → m.attr x a → eternal x → timeless a)
    (nature being : A → Prop)
    (natureDef : ∀ a, nature a ↔ m.attr m.god a)
    (beingDef : ∀ a, being a ↔ m.attr m.god a ∧ timeless a) :
    ∀ a, nature a ↔ being a
```

## SPN-031

**Why an immediate effect cannot have a bound**

Benedictus de Spinoza · Ethica · [Ip21 dem. · Id2](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit712>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-031) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip21](../ETHICA.md#ip21)

In the example of thought and the idea of God, a boundary would leave thought without that idea. Separate premises supply the corresponding tests for a limit in kind and a limit in duration.

> Omnia, quae ex absoluta natura alicujus attributi Dei sequuntur, semper, et infinita existere debuerunt, sive per idem attributum aeterna, et infinita sunt.

*Conditional inference*

source absolute nature of an attribute · result effect · bounded and ends limits in kind and duration

Used by [SPN-032](#spn-032)

**Formal logic**

```text
∀ (W : 𝒰) (source result : W ⟶ Prop) (bounded ends : Prop), (∀ w, source w ⟶ result
w) ⟶ (bounded ⟶ ∃ w, source w ∧ ¬ result w) ⟶ (ends ⟶ ∃ w, source w ∧ ¬ result w) ⟶
¬ bounded ∧ ¬ ends
```

**Back-translation**

Suppose the result holds wherever its source does. If either a bound in kind or an end in duration would leave some case with the source and without the result, neither limitation obtains.

**Scope of the reconstruction**

The two witness assumptions carry the textual argument about what a limit would leave out. Existence of the source itself is left open.

[Lean 4 · p1Immediate](../../corpus/chapters/Spinoza.lean#L378)

```lean
theorem p1Immediate {W : Type} (source result : W → Prop) (bounded ends : Prop)
    (follows : ∀ w, source w → result w)
    (limit : bounded → ∃ w, source w ∧ ¬ result w)
    (time : ends → ∃ w, source w ∧ ¬ result w) :
    ¬ bounded ∧ ¬ ends
```

## SPN-032

**Consequences through an infinite modification**

Benedictus de Spinoza · Ethica · [Ip22 · Ip21](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit758>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-032) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip22](../ETHICA.md#ip22)

Spinoza refers back to the preceding demonstration. Reusing that proof requires the infinite modification to remain present whenever the source is considered.

> Quicquid ex aliquo Dei attributo, quatenus modificatum est tali modificatione, quae et necessario, et infinita per idem existit, sequitur, debet quoque et necessario, et infinitum existere.

*Conditional inference*

modification necessarily present modifier · stable persistence of the modifier

Uses [SPN-031](#spn-031)

**Formal logic**

```text
∀ (W : 𝒰) (source modification result : W ⟶ Prop) (bounded ends : Prop), (∀ w,
source w ⟶ modification w) ⟶ (∀ w, source w ⟶ modification w ⟶ result w) ⟶ (bounded
⟶ ∃ w, source w ∧ ¬ result w) ⟶ (ends ⟶ ∃ w, source w ∧ ¬ result w) ⟶ ¬ bounded ∧ ¬
ends
```

**Back-translation**

Suppose every source case includes a modification and the source with that modification always yields the result. If either limitation would give a source case missing the result, the result has neither a bound in kind nor an end in duration.

**Scope of the reconstruction**

The modification has to accompany every source case. A single instance of mediation would be insufficient.

[Lean 4 · p1Mediated](../../corpus/chapters/Spinoza.lean#L389)

```lean
theorem p1Mediated {W : Type} (source modification result : W → Prop) (bounded ends : Prop)
    (stable : ∀ w, source w → modification w)
    (follows : ∀ w, source w → modification w → result w)
    (limit : bounded → ∃ w, source w ∧ ¬ result w)
    (time : ends → ∃ w, source w ∧ ¬ result w) :
    ¬ bounded ∧ ¬ ends
```

## SPN-033

**Two routes for a necessary infinite mode**

Benedictus de Spinoza · Ethica · [Ip23 · Ip15, Ip21–22](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit764>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-033) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip23](../ETHICA.md#ip23)

The proof works back to an attribute through which a mode is understood. The theorem keeps that attribute fixed and separates the choice of route from the premise about the intervening modification’s necessary infinite existence.

> Omnis modus, qui et necessario, et infinitus existit, necessario sequi debuit, vel ex absoluta natura alicujus attributi Dei, vel ex aliquo attributo modificato modificatione, quae et necessario, et infinita existit.

*Interpretive model*

unlimited necessary infinite existence · via considered under an attribute · immediate direct dependence · byMode mediation through a modification

Uses [SPN-019](#spn-019)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (unlimited : X ⟶ Prop)
(via immediate : X ⟶ A ⟶ Prop) (byMode : X ⟶ X ⟶ A ⟶ Prop), (∀ x, m.Mode x ⟶
m.through x m.god ⟶ unlimited x ⟶ ∃ a, m.attr m.god a ∧ via x a) ⟶ (∀ x a, via x a ⟶
immediate x a ∨ ∃ y, byMode x y a) ⟶ (∀ x y a, unlimited x ⟶ byMode x y a ⟶ m.Mode y
∧ unlimited y) ⟶ ∀ x, m.Mode x ⟶ m.actual x ⟶ unlimited x ⟶ ∃ a, m.attr m.god a ∧
(immediate x a ∨ ∃ y, byMode x y a ∧ m.Mode y ∧ unlimited y)
```

**Back-translation**

Assume the Part I rules and the attribute key. Suppose each infinite mode that exists necessarily and is conceived through God follows from a divine attribute. Every derivation through an attribute is immediate or mediated. If the effect is infinite and exists necessarily, any intermediary is itself an infinite mode that exists necessarily. Then each actual infinite mode that exists necessarily follows from a divine attribute either immediately or through an infinite mode that exists necessarily under that same attribute.

**Scope of the reconstruction**

The status of the intermediary is a separate premise. The theorem exposes the backward step from an infinite effect to its proposed source.

[Lean 4 · p1Origin](../../corpus/chapters/Spinoza.lean#L400)

```lean
theorem p1Origin {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (unlimited : X → Prop) (via immediate : X → A → Prop) (byMode : X → X → A → Prop)
    (viaAttr : ∀ x, m.Mode x → m.through x m.god → unlimited x →
      ∃ a, m.attr m.god a ∧ via x a)
    (routes : ∀ x a, via x a → immediate x a ∨ ∃ y, byMode x y a)
    (middle : ∀ x y a, unlimited x → byMode x y a → m.Mode y ∧ unlimited y)
    {x : X} (md : m.Mode x) (actual : m.actual x) (inf : unlimited x) :
    ∃ a, m.attr m.god a ∧ (immediate x a ∨ ∃ y, byMode x y a ∧ m.Mode y ∧ unlimited y)
```

## SPN-034

**Causal dependence without existence by essence**

Benedictus de Spinoza · Ethica · [Ip24 · Id1, Ip14, Ip18](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit784>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-034) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip24](../ETHICA.md#ip24)

Definition 1 would make what exists by its own essence a cause of itself. The model further requires any such cause to be a substance.

> Rerum a Deo productarum essentia non involvit existentiam.

*Conditional inference*

independent self-caused things are substances · entailsBeing intrinsic existence

Uses [SPN-017](#spn-017) · [SPN-028](#spn-028)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ y,
m.selfCause y ⟶ m.Sub y) ⟶ ∀ (x : X), (m.actual x) ⟶ (x ≠ m.god) ⟶ m.causes m.god x
∧ ¬ m.entailsBeing x
```

**Back-translation**

Given the Part I rules, key and consequence assumptions, suppose every cause of itself is a substance. Each actual thing other than God has God as cause and its essence does not involve existence.

**Scope of the reconstruction**

The result concerns actual things distinguished from God. Applying it to a particular product requires that distinction.

[Lean 4 · p1Produced](../../corpus/chapters/Spinoza.lean#L415)

```lean
theorem p1Produced {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (independent : ∀ y, m.selfCause y → m.Sub y)
    {x : X} (ex : m.actual x) (other : x ≠ m.god) :
    m.causes m.god x ∧ ¬ m.entailsBeing x
```

## SPN-035

**The cause of existence and of essence**

Benedictus de Spinoza · Ethica · [Ip25s · Ip16](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sch804>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-035) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip25](../ETHICA.md#ip25)

The scholium appeals to proposition 16. Treating the essence as an intelligible object lets the same causal rule apply to the existing thing and to its essence.

> Ex ea enim sequitur, quod ex data natura divina, tam rerum essentia, quam existentia debeat necessario concludi

*Conditional inference*

content essence represented in the intellect's domain · field range of intellect

Uses [SPN-025](#spn-025)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (content : X ⟶ X), (∀ x, m.actual x
⟶ f.field (content x)) ⟶ ∀ (x : X), (m.actual x) ⟶ m.causes m.god x ∧ m.causes m.god
(content x)
```

**Back-translation**

Under the consequence rules, suppose the content assigned to every actual thing belongs to the intelligible field. God causes each actual thing and also its assigned content.

**Scope of the reconstruction**

Reading the assigned content as essence allows the same causal relation to apply twice. Its relation to the essence parameter of Part I requires interpretation.

[Lean 4 · p1EssenceCause](../../corpus/chapters/Spinoza.lean#L424)

```lean
theorem p1EssenceCause {X A E : Type} {m : P1Lang X A E} (f : P1Flow m)
    (content : X → X) (within : ∀ x, m.actual x → f.field (content x))
    {x : X} (ex : m.actual x) :
    m.causes m.god x ∧ m.causes m.god (content x)
```

## SPN-036

**A particular mode expresses a divine attribute**

Benedictus de Spinoza · Ethica · [Ip25c · Id5, Ip15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#cor810>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-036) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip25](../ETHICA.md#ip25)

Particular things express attributes in determinate ways. The rule connecting inherence with expression is an input. Uniqueness of the substantial bearer identifies whose attribute it is.

> Res particulares nihil sunt, nisi Dei attributorum affectiones, sive modi, quibus Dei attributa certo, et determinato modo exprimuntur.

*Conditional inference*

express determinate expression · rule modes express a bearer's attribute

Uses [SPN-010](#spn-010) · [SPN-017](#spn-017) · [SPN-019](#spn-019)

Used by [SPN-043](#spn-043) · [SPN-050](#spn-050) · [SPN-053](#spn-053)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x) ⟶
(m.Mode x) ⟶ (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a)
⟶ ∃ a, m.attr m.god a ∧ m.express x a
```

**Back-translation**

Given the Part I rules and key, suppose every thing distinct from a substance in which it inheres expresses an attribute of that substance. Each actual mode expresses some attribute of God.

**Scope of the reconstruction**

The rule about expression is assumed for all such inhering things. The particular way an attribute is expressed remains unspecified.

[Lean 4 · p1Expression](../../corpus/chapters/Spinoza.lean#L431)

```lean
theorem p1Expression {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    {x : X} (actual : m.actual x) (mode : m.Mode x)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a) :
    ∃ a, m.attr m.god a ∧ m.express x a
```

## SPN-037

**A positive ground fixes an operation**

Benedictus de Spinoza · Ethica · [Ip26–27 · Ia3, Ip16, Ip25](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit814>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-037) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip26](../ETHICA.md#ip26)

The determining ground counts as something positive. The model keeps that ground in place across the cases compared and uses its efficacy to fix the operation.

> Res, quae ad aliquid operandum determinata est, a Deo necessario sic fuit determinata; et, quae a Deo non est determinata, non potest se ipsam ad operandum determinare.

*Interpretive model*

assigned determination · positive actual ground · persistence causes held fixed · does operation in a case

Uses [SPN-025](#spn-025)

Used by [SPN-038](#spn-038) · [SPN-042](#spn-042)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Flow m) ⟶ ∀ (u : P1Action m D W) (x : X) (d
: D), (u.assigned x d) ⟶ ∃ r, m.causes m.god r ∧ u.determines r x d ∧ ∀ w, u.does w
x d
```

**Back-translation**

Under the rules of consequence and action, each assigned operation has some ground caused by God that determines the agent to that operation. The agent performs it in every case considered.

**Scope of the reconstruction**

The same ground persists throughout the cases. The test begins with an assignment and leaves unassigned operations open.

[Lean 4 · p1Conditioned](../../corpus/chapters/Spinoza.lean#L449)

```lean
theorem p1Conditioned {X A E D W : Type} {m : P1Lang X A E}
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D) (given : u.assigned x d) :
    ∃ r, m.causes m.god r ∧ u.determines r x d ∧ ∀ w, u.does w x d
```

## SPN-038

**No unilateral release from determination**

Benedictus de Spinoza · Ethica · [Ip27 · Ia3, Ip26](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit826>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-038) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip27](../ETHICA.md#ip27)

If a thing could undo its determination, some case retaining the determining cause would lack the effect. The proof makes this reading of release explicit.

> Res, quae a Deo ad aliquid operandum determinata est, se ipsam indeterminatam reddere non potest.

*Conditional inference*

release self-cancellation · escape absence of the determining effect

Uses [SPN-037](#spn-037)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Flow m) ⟶ ∀ (u : P1Action m D W) (x : X) (d
: D), (u.assigned x d) ⟶ ∀ (release : Prop), (release ⟶ ∃ w, ¬ u.does w x d) ⟶ ¬
release
```

**Back-translation**

Under those consequence and action rules, once an operation is assigned, any release that would give a case in which it is omitted is impossible.

**Scope of the reconstruction**

Release must be detectable by an omitted operation among cases retaining its determining cause.

[Lean 4 · p1NoRelease](../../corpus/chapters/Spinoza.lean#L470)

```lean
theorem p1NoRelease {X A E D W : Type} {m : P1Lang X A E}
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D) (given : u.assigned x d)
    (release : Prop) (escape : release → ∃ w, ¬ u.does w x d) : ¬ release
```

## SPN-039

**A finite thing needs a finite antecedent**

Benedictus de Spinoza · Ethica · [Ip28 dem. · Ip21–22](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-039) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip28](../ETHICA.md#ip28)

The proof excludes the unqualified attribute and its necessary infinite modification as immediate sources of a finite thing. The list of available sources is carried by the model.

> Quodcunque singulare, sive quaevis res, quae finita est, et determinatam habet existentiam, non potest existere, nec ad operandum determinari, nisi ad existendum, et operandum determinetur ab alia causa, quae etiam finita est, et determinatam habet existentiam: et rursus haec causa non potest etiam existere, neque ad operandum determinari, nisi ab alia, quae etiam finita est, et determinatam habet existentiam, determinatur ad existendum, et operandum, et sic in infinitum.

*Conditional inference*

bare follows from an attribute’s absolute nature · mediated follows through a modification that exists necessarily and is infinite · prior determining cause

Used by [SPN-040](#spn-040) · [SPN-045](#spn-045)

**Formal logic**

```text
∀ (X : 𝒰) (o : P1Order X) (x : X), (o.finite x) ⟶ ∃ y, o.finite y ∧ y ≠ x ∧ o.prior
y x
```

**Back-translation**

Suppose each finite thing follows from the absolute nature of an attribute, follows through a modification that exists necessarily and is infinite, or has a distinct finite predecessor. If the first two sources yield only infinite effects and nothing finite is infinite, each finite thing has a distinct finite predecessor.

**Scope of the reconstruction**

The source classification already requires one of three routes. Ruling out the two routes to an infinite effect leaves the finite predecessor.

[Lean 4 · p1Predecessor](../../corpus/chapters/Spinoza.lean#L478)

```lean
theorem p1Predecessor {X : Type} (o : P1Order X) {x : X} (finite : o.finite x) :
    ∃ y, o.finite y ∧ y ≠ x ∧ o.prior y x
```

## SPN-040

**No prescribed finite depth ends the inquiry**

Benedictus de Spinoza · Ethica · [Ip28 dem., iteration](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-040) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip28](../ETHICA.md#ip28)

Repeating the appeal to another finite cause gives a chain at every prescribed finite depth. The proof only requires adjacent causes to differ.

> et rursus haec causa non potest etiam existere, neque ad operandum determinari, nisi ab alia, quae etiam finita est, et determinatam habet existentiam, determinatur ad existendum, et operandum, et sic in infinitum.

*Derived lemma*

depth n chain of n earlier determinations · finite determinate finite thing

Uses [SPN-039](#spn-039)

Used by [SPN-041](#spn-041)

**Formal logic**

```text
∀ (X : 𝒰) (o : P1Order X) (n : ℕ) (x : X), (o.finite x) ⟶ o.depth n x
```

**Back-translation**

Under the order rules, for each natural number and each finite thing there is a predecessor chain of that length with finite terms and unequal neighbours.

**Scope of the reconstruction**

Each length may have its own witness. The chain need not consist entirely of distinct things.

[Lean 4 · p1Regress](../../corpus/chapters/Spinoza.lean#L490)

```lean
theorem p1Regress {X : Type} (o : P1Order X) (n : Nat) (x : X)
    (finite : o.finite x) : o.depth n x
```

## SPN-041

**A two-cycle passes every finite depth test**

Benedictus de Spinoza · Ethica · [Ip28 dem., iteration](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-041) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip28](../ETHICA.md#ip28)

A cycle of two predecessors meets every test of finite depth. This checks how much the iteration captures of the phrase about continuing to infinity.

> et sic in infinitum.

*Countermodel*

p1Cycle two mutually determining nodes · depth chain length

Uses [SPN-040](#spn-040)

**Formal logic**

```text
(∀ n, p1Cycle.depth n true) ∧ p1Cycle.prior true false ∧ p1Cycle.prior false true
```

**Back-translation**

In the two-member cycle the designated member admits every finite predecessor depth, and each member precedes the other.

**Scope of the reconstruction**

This tests whether the finite-depth formula rules out repetition. The cycle is an editorial construction.

[Lean 4 · p1Recurrence](../../corpus/chapters/Spinoza.lean#L513)

```lean
theorem p1Recurrence :
    (∀ n, p1Cycle.depth n true) ∧ p1Cycle.prior true false ∧ p1Cycle.prior false true
```

## SPN-042

**Determination of existence and operation**

Benedictus de Spinoza · Ethica · [Ip29 · Ip15–16, Ip26–27](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit880>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-042) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip29](../ETHICA.md#ip29)

The model holds fixed the causes of both existence and operation. Its modal conclusion ranges over just those cases, and the operation is given at the start.

> In rerum natura nullum datur contingens, sed omnia ex necessitate divinae naturae determinata sunt ad certo modo existendum, et operandum.

*Interpretive model*

holds existence in a case · does operation · assigned given determination

Uses [SPN-028](#spn-028) · [SPN-037](#spn-037)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ ∀ (u :
P1Action m D W) (x : X) (d : D), (m.actual x) ⟶ (u.assigned x d) ⟶ m.inOf x m.god ∧
∀ w, u.holds w x ∧ u.does w x d
```

**Back-translation**

Under the Part I rules, key and assumptions on consequence and action, every actual thing with an assigned operation is in God and both exists and performs that operation in every case considered.

**Scope of the reconstruction**

The comparison holds determining causes fixed. An operation must already be assigned to the thing.

[Lean 4 · p1Determinate](../../corpus/chapters/Spinoza.lean#L518)

```lean
theorem p1Determinate {X A E D W : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D)
    (actual : m.actual x) (act : u.assigned x d) :
    m.inOf x m.god ∧ ∀ w, u.holds w x ∧ u.does w x d
```

## SPN-043

**What a true idea can have as its object**

Benedictus de Spinoza · Ethica · [Ip30 · Ia6, Ip14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit916>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-043) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip30](../ETHICA.md#ip30)

A true idea must agree with its object. The model classifies the object as God with an attribute or a mode expressing an attribute, a restricted reading of what intellect comprehends.

> Intellectus actu finitus, aut actu infinitus Dei attributa, Deique affectiones comprehendere debet, et nihil aliud.

*Interpretive model*

object ideate · trueIdea veridical intellection · a6 actuality of its object

Uses [SPN-017](#spn-017) · [SPN-036](#spn-036)

**Formal logic**

```text
∀ (X A E I : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (object : I ⟶ X)
(trueIdea : I ⟶ Prop), (∀ i, trueIdea i ⟶ m.actual (object i)) ⟶ (∀ y z, m.Sub z ⟶
m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a) ⟶ ∀ (i : I), (trueIdea i) ⟶
(object i = m.god ∧ ∃ a, m.attr m.god a) ∨ (m.Mode (object i) ∧ ∃ a, m.attr m.god a
∧ m.express (object i) a)
```

**Back-translation**

Under the Part I rules and key, suppose true ideas have actual objects and things inhering in a distinct substance express an attribute of it. Each true idea has as object either God with at least one attribute or a mode expressing a divine attribute.

**Scope of the reconstruction**

The formula classifies objects of true ideas. It takes actual reference as the relevant consequence of agreement with the object.

[Lean 4 · p1Intellect](../../corpus/chapters/Spinoza.lean#L527)

```lean
theorem p1Intellect {X A E I : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (object : I → X) (trueIdea : I → Prop)
    (a6 : ∀ i, trueIdea i → m.actual (object i))
    (expression : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a)
    {i : I} (hi : trueIdea i) :
    (object i = m.god ∧ ∃ a, m.attr m.god a) ∨
      (m.Mode (object i) ∧ ∃ a, m.attr m.god a ∧ m.express (object i) a)
```

## SPN-044

**Intellect in act as produced nature**

Benedictus de Spinoza · Ethica · [Ip31 · Ip29s, Id5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit928>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-044) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip31](../ETHICA.md#ip31)

The text treats actual understanding as a particular way of thinking. Starting from its status as a mode, the proof locates it among what follows from divine nature.

> Intellectus actu, sive is finitus sit, sive infinitus, ut et voluntas, cupiditas, amor etc. Naturam naturatam, non vero ad naturantem referri debent.

*Conditional inference*

intellect actual mode of thought · follows consequence · Sub substance

Uses [SPN-001](#spn-001) · [SPN-020](#spn-020) · [SPN-025](#spn-025)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (f : P1Flow m) (intellect
: X), (m.actual intellect) ⟶ (m.Mode intellect) ⟶ f.follows intellect ∧ m.inOf
intellect m.god ∧ ¬ m.Sub intellect
```

**Back-translation**

Given the Part I rules, key and consequence assumptions, any actual intellect classified as a mode follows from divine nature, is in God and is no substance.

**Scope of the reconstruction**

Classification as a mode does essential work before the inference to the order of produced nature.

[Lean 4 · p1NaturaNaturata](../../corpus/chapters/Spinoza.lean#L540)

```lean
theorem p1NaturaNaturata {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (intellect : X) (ex : m.actual intellect) (md : m.Mode intellect) :
    f.follows intellect ∧ m.inOf intellect m.god ∧ ¬ m.Sub intellect
```

## SPN-045

**A finite or infinite will requires a cause**

Benedictus de Spinoza · Ethica · [Ip32 · Id7, Ip23, Ip28](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit951>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-045) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip32](../ETHICA.md#ip32)

For a finite volition the proof can invoke another finite cause. The infinite case requires an independent premise about dependence through thought.

> Voluntas non potest vocari causa libera, sed tantum necessaria.

*Conditional inference*

free independent of other determinants · prior determines existence and operation · godThroughThought God considered under the attribute of thought

Uses [SPN-039](#spn-039)

**Formal logic**

```text
∀ (X : 𝒰) (o : P1Order X) (free : X ⟶ Prop), (∀ x, free x ⟶ ∀ y, o.prior y x ⟶ y =
x) ⟶ ∀ (will godThroughThought : X), (o.infinite will ⟶ godThroughThought ≠ will ∧
o.prior godThroughThought will) ⟶ (o.finite will ∨ o.infinite will) ⟶ (∃ y, y ≠ will
∧ o.prior y will) ∧ ¬ free will
```

**Back-translation**

Under the order rules, let freedom exclude any distinct determinant. Suppose that if this will is infinite, God under thought is distinct from the will and determines it. If the will is finite or infinite, it has a distinct determinant and is not free.

**Scope of the reconstruction**

The appeal to God under thought concerns this will in the infinite case. The proof places no comparable requirement on everything infinite.

[Lean 4 · p1Will](../../corpus/chapters/Spinoza.lean#L549)

```lean
theorem p1Will {X : Type} (o : P1Order X) (free : X → Prop)
    (independent : ∀ x, free x → ∀ y, o.prior y x → y = x)
    (will godThroughThought : X)
    (infiniteWill : o.infinite will → godThroughThought ≠ will ∧ o.prior godThroughThought will)
    (caseOf : o.finite will ∨ o.infinite will) :
    (∃ y, y ≠ will ∧ o.prior y will) ∧ ¬ free will
```

## SPN-046

**A unique order under a functional dependence**

Benedictus de Spinoza · Ethica · [Ip33 · Ip11, Ip14, Ip29](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-046) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip33](../ETHICA.md#ip33)

A different order would require a different divine nature. The function law encodes the contested step that one nature fixes one order.

> Res nullo alio modo, neque alio ordine a Deo produci potuerunt, quam productae sunt.

*Interpretive model*

law order fixed by a substance · admissible candidate ordering · source attribution

Uses [SPN-018](#spn-018)

**Formal logic**

```text
∀ (X A E O : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (law : X ⟶ O)
(admissible : O ⟶ Prop), (∀ o, admissible o ⟶ ∃ x, m.Sub x ∧ m.conceivable x ∧ law x
= o) ⟶ ∀ o, admissible o ⟶ o = law m.god
```

**Back-translation**

Under the Part I rules and key, assign one order to each candidate. If each admissible order is assigned to some conceivable substance, every admissible order equals the one assigned to God.

**Scope of the reconstruction**

One order per candidate enters through the choice of a function. The proof does not require that any order be admissible.

[Lean 4 · p1SingleOrder](../../corpus/chapters/Spinoza.lean#L567)

```lean
theorem p1SingleOrder {X A E O : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (law : X → O) (admissible : O → Prop)
    (source : ∀ o, admissible o → ∃ x, m.Sub x ∧ m.conceivable x ∧ law x = o) :
    ∀ o, admissible o → o = law m.god
```

## SPN-047

**A single source with two admissible outputs**

Benedictus de Spinoza · Ethica · [Ip33 dem., dependence test](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-047) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip33](../ETHICA.md#ip33)

Replacing the assignment by a relation allows a single substance to support two orders. The sample tests what uniqueness of substance alone contributes.

> Res nullo alio modo, neque alio ordine a Deo produci potuerunt, quam productae sunt.

*Countermodel*

R source-to-order relation · Boolean values two distinct orders

Uses [SPN-024](#spn-024)

**Formal logic**

```text
P1Base (p1Sample false) ∧ (p1Sample false).Key ∧ ∃ R : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ o, ∃ x,
(p1Sample false).Sub x ∧ R x o) ∧ R true false ∧ R true true ∧ false ≠ true
```

**Back-translation**

The one-substance sample satisfies the Part I rules and key. Some relation assigns each of two distinct orders to a substance and relates God to both orders.

**Scope of the reconstruction**

The relation drops the single-valuedness used in the previous test. The two order labels carry no physical content.

[Lean 4 · p1ManyOrders](../../corpus/chapters/Spinoza.lean#L576)

```lean
theorem p1ManyOrders :
    P1Base (p1Sample false) ∧ (p1Sample false).Key ∧
    ∃ R : Bool → Bool → Prop, (∀ o, ∃ x, (p1Sample false).Sub x ∧ R x o) ∧
      R true false ∧ R true true ∧ false ≠ true
```

## SPN-048

**Power and essence by their causal range**

Benedictus de Spinoza · Ethica · [Ip34 · Ip11, Ip16c1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1110>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-048) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip34](../ETHICA.md#ip34)

Spinoza invokes God as cause of himself and of all things. The theorem checks agreement between what is within divine power and what follows from divine essence.

> Dei potentia est ipsa ipsius essentia.

*Interpretive model*

power domain of efficacy · acts efficient production · scope range of intellect

Uses [SPN-014](#spn-014) · [SPN-025](#spn-025)

Used by [SPN-049](#spn-049)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (f : P1Flow m) (power : X ⟶ Prop),
(∀ x, power x ↔ m.causes m.god x) ⟶ (∀ x, m.causes m.god x ⟶ f.field x) ⟶ (power
m.god ∧ ∀ x, power x ↔ f.follows x)
```

**Back-translation**

Given the Part I base and consequence rules, suppose divine power covers exactly what God causes and each such effect lies in the intelligible field. Divine power covers God and applies to a thing exactly when it follows from divine nature.

**Scope of the reconstruction**

The comparison concerns the reach of divine power. It leaves open how agreement on effects expresses identity of power and essence.

[Lean 4 · p1PowerProfile](../../corpus/chapters/Spinoza.lean#L584)

```lean
theorem p1PowerProfile {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (f : P1Flow m) (power : X → Prop)
    (acts : ∀ x, power x ↔ m.causes m.god x)
    (scope : ∀ x, m.causes m.god x → f.field x) :
    power m.god ∧ ∀ x, power x ↔ f.follows x
```

## SPN-049

**What lies in divine power exists necessarily**

Benedictus de Spinoza · Ethica · [Ip35 · Ip34, Ip16](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1118>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-049) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip35](../ETHICA.md#ip35)

The identification of power with essence supplies necessary consequence. The model transfers this consequence to every case retaining the relevant causes.

> Quicquid concipimus in Dei potestate esse, id necessario est.

*Conditional inference*

power domain of efficacy · holds existence under fixed causes

Uses [SPN-048](#spn-048)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (u : P1Action m D W), (P1Base m)
⟶ ∀ (power : X ⟶ Prop), (∀ x, power x ↔ m.causes m.god x) ⟶ (∀ x, m.causes m.god x ⟶
f.field x) ⟶ ∀ (x : X), (power x) ⟶ ∀ w, u.holds w x
```

**Back-translation**

Given the base, consequence and action rules, suppose divine power covers exactly God’s effects and every effect lies in the field. Everything within divine power holds in every case considered.

**Scope of the reconstruction**

The persistence of divine effects throughout the case space gives the necessity used here.

[Lean 4 · p1Power](../../corpus/chapters/Spinoza.lean#L596)

```lean
theorem p1Power {X A E D W : Type} {m : P1Lang X A E} (f : P1Flow m)
    (u : P1Action m D W) (h : P1Base m) (power : X → Prop)
    (acts : ∀ x, power x ↔ m.causes m.god x) (scope : ∀ x, m.causes m.god x → f.field x)
    (x : X) (possible : power x) : ∀ w, u.holds w x
```

## SPN-050

**From determinate expression to some effect**

Benedictus de Spinoza · Ethica · [Ip36 · Ip16, Ip25c, Ip34](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1123>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-050) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Ip36](../ETHICA.md#ip36)

A determinate expression of divine power must yield some effect. The premise productive supplies that inference for a mode, while the substance case uses divine causality directly.

> Nihil existit, ex cujus natura aliquis effectus non sequatur.

*Conditional inference*

productive efficacy of attribute expression · causes causal consequence

Uses [SPN-017](#spn-017) · [SPN-025](#spn-025) · [SPN-036](#spn-036)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ y z, m.Sub
z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a) ⟶ (∀ x a, m.attr m.god a ⟶
m.express x a ⟶ ∃ y, m.causes x y) ⟶ ∀ (x : X), (m.actual x) ⟶ ∃ y, m.causes x y
```

**Back-translation**

Under the Part I rules, key and consequence assumptions, let distinct inhering things express an attribute of their substantial bearer, and let each expression of a divine attribute produce some effect. Every actual thing then causes something.

**Scope of the reconstruction**

Productivity of an expression is a premise. Neither a distinct effect nor a unique effect is required.

[Lean 4 · p1Effect](../../corpus/chapters/Spinoza.lean#L603)

```lean
theorem p1Effect {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m)
    (expression : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a)
    (productive : ∀ x a, m.attr m.god a → m.express x a → ∃ y, m.causes x y)
    {x : X} (ex : m.actual x) : ∃ y, m.causes x y
```

## SPN-051

**The objection from divine perfection**

Benedictus de Spinoza · Ethica · [I Appendix · Gebhardt II, 80](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#80>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-051) · [本章](../../corpus/systems/Spinoza.md)

To act for an end would involve wanting something one lacks. Whether every proposed end entails lack is precisely what the premise need requires.

> Nam, si Deus propter finem agit, aliquid necessario appetit, quo caret.

*Conditional inference*

aim end pursued · lack unrealized good · need pursuit implies lack

**Formal logic**

```text
∀ (G : 𝒰) (aim lack : G ⟶ Prop), (∀ g, aim g ⟶ lack g) ⟶ (¬ ∃ g, lack g) ⟶ ¬ ∃ g,
aim g
```

**Back-translation**

If each end pursued would involve a lack, and there is no lack of any candidate end, then no such end is pursued.

**Scope of the reconstruction**

The inference depends on the account of purposive action as seeking something missing.

[Lean 4 · p1End](../../corpus/chapters/Spinoza.lean#L614)

```lean
theorem p1End {G : Type} (aim lack : G → Prop)
    (need : ∀ g, aim g → lack g) (perfect : ¬ ∃ g, lack g) : ¬ ∃ g, aim g
```

## SPN-052

**The falling stone and an alleged intention**

Benedictus de Spinoza · Ethica · [I Appendix · Gebhardt II, 80–81](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#81>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-052) · [本章](../../corpus/systems/Spinoza.md)

Asked why the wind blew and the passer came, one can trace further causes. A pause in that inquiry supplies no intention. The test states when the same observations fail to distinguish rival accounts and leaves their admissibility to be argued.

> At instabunt, cur ventus illo tempore flavit? Cur homo illo eodemque tempore illac iter habebat?

*Conditional inference*

H histories · allowed admissible account · wind, passer, fall observed circumstances · purpose proposed interpretation · P possible interpretations

**Formal logic**

```text
∀ (H V P : 𝒰) (allowed : H ⟶ Prop) (wind passer fall : H ⟶ V) (purpose : H ⟶ P) (x y
: H), allowed x ⟶ allowed y ⟶ wind x = wind y ⟶ passer x = passer y ⟶ fall x = fall
y ⟶ purpose x ≠ purpose y ⟶ ¬ ∃ infer : V ⟶ V ⟶ V ⟶ P, ∀ h, allowed h ⟶ infer (wind
h) (passer h) (fall h) = purpose h
```

**Back-translation**

Suppose two admissible histories agree on the wind, the passer and the falling stone yet assign different purposes. No function of those three observations recovers the assigned purpose for every admissible history.

**Scope of the reconstruction**

The two admissible histories are stipulated. Spinoza’s chain of further causal questions supplies the occasion for this test.

[Lean 4 · p1Stone](../../corpus/chapters/Spinoza.lean#L622)

```lean
theorem p1Stone {H V P : Type} (allowed : H → Prop)
    (wind passer fall : H → V) (purpose : H → P)
    {x y : H} (hx : allowed x) (hy : allowed y)
    (w : wind x = wind y) (p : passer x = passer y) (f : fall x = fall y)
    (diverge : purpose x ≠ purpose y) :
    ¬ ∃ infer : V → V → V → P, ∀ h, allowed h → infer (wind h) (passer h) (fall h) = purpose h
```

## SPN-053

**A particular thought and its attribute**

Benedictus de Spinoza · Ethica · [IIp1, demonstration from Ip25c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20I.%20Thought%20is%20an%20attribute%20of%20God%2C%20or%20God>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-053) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp1](../ETHICA.md#iip1)

The proof begins with this or that thought as a mode. To identify the particular attribute expressed, the model restricts the mode as considered to one specified aspect.

> PROP. I. Thought is an attribute of God, or God is a thinking thing.

*Conditional inference*

x a mode under consideration · a its determinate attribute · key identity criterion for substances

Uses [SPN-036](#spn-036)

Used by [SPN-054](#spn-054)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X) (a : A),
(m.actual x) ⟶ (m.Mode x) ⟶ (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ b, m.attr z b ∧
m.express y b) ⟶ (∀ b, m.express x b ⟶ b = a) ⟶ m.attr m.god a
```

**Back-translation**

Under the Part I rules and key, suppose each thing inhering in a distinct substance expresses an attribute of it. If an actual mode can express only the specified attribute, God possesses that attribute.

**Scope of the reconstruction**

The proof identifies the attribute the mode expresses. Reading it as thought requires taking the given mode to be a thought.

[Lean 4 · p2Aspect](../../corpus/chapters/Spinoza.lean#L641)

```lean
theorem p2Aspect {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (x : X) (a : A) (ex : m.actual x) (md : m.Mode x)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ b, m.attr z b ∧ m.express y b)
    (fixed : ∀ b, m.express x b → b = a) : m.attr m.god a
```

## SPN-054

**Thought and extension of one bearer**

Benedictus de Spinoza · Ethica · [IIp2, with IIp1 and IId1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20II.%20Extension%20is%20an%20attribute%20of%20God%2C%20or%20God>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-054) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp2](../ETHICA.md#iip2)

Proposition 2 refers back to the same argument for thought. Applying it to a body as well places both attributes in one bearer. The proof supplies neither mode on its own.

> PROP. II. Extension is an attribute of God, or God is an extended thing.

*Conditional inference*

idea and body particular modes · thought and extension attributes · rule modal expression

Uses [SPN-053](#spn-053)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (idea body : X) (thought
extension : A), (∀ y z, m.Sub z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ b, m.attr z b ∧ m.express y
b) ⟶ (m.actual idea ∧ m.Mode idea ∧ ∀ b, m.express idea b ⟶ b = thought) ⟶ (m.actual
body ∧ m.Mode body ∧ ∀ b, m.express body b ⟶ b = extension) ⟶ m.attr m.god thought ∧
m.attr m.god extension
```

**Back-translation**

Under the Part I rules, key and expression rule, suppose an actual idea and body are modes whose expressions are confined respectively to thought and extension. God possesses both attributes.

**Scope of the reconstruction**

The premises give the witnesses. The conclusion does not require an exhaustive list of attributes or prove these two distinct.

[Lean 4 · p2Attributes](../../corpus/chapters/Spinoza.lean#L648)

```lean
theorem p2Attributes {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (idea body : X) (thought extension : A)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ b, m.attr z b ∧ m.express y b)
    (i : m.actual idea ∧ m.Mode idea ∧ ∀ b, m.express idea b → b = thought)
    (j : m.actual body ∧ m.Mode body ∧ ∀ b, m.express body b → b = extension) :
    m.attr m.god thought ∧ m.attr m.god extension
```

## SPN-055

**Causes considered under an attribute**

Benedictus de Spinoza · Ethica · [IIp6, demonstration with IIp5 and Ia4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20VI.%20The%20modes%20of%20any%20given%20attribute%20are%20caused>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-055) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp6](../ETHICA.md#iip6)

Each attribute is conceived through itself. The model uses this to restrict dependence to one attribute and relies on Ia4 to transfer that restriction to causes.

> PROP. VI. The modes of any given attribute are caused by God, in so far as he is considered through the attribute of which they are modes, and not in so far as he is considered through any other attribute.

*Conditional inference*

M modes under a description · tag attribute · needs conceptual dependence · cause determination

Used by [SPN-074](#spn-074)

**Formal logic**

```text
∀ (M A : 𝒰) (tag : M ⟶ A) (cause needs : M ⟶ M ⟶ Prop), (∀ x y, cause x y ⟶ needs y
x) ⟶ (∀ x y, needs y x ⟶ tag x = tag y) ⟶ ∀ x y, tag x ≠ tag y ⟶ ¬ cause x y
```

**Back-translation**

Suppose each effect depends conceptually on its cause and every conceptual dependence links modes under the same attribute. A mode under one attribute cannot cause a mode under a different attribute.

**Scope of the reconstruction**

The model assigns one tag per mode as considered. The restriction on dependence supplies the crucial link.

[Lean 4 · p2Within](../../corpus/chapters/Spinoza.lean#L659)

```lean
theorem p2Within {M A : Type} (tag : M → A) (cause needs : M → M → Prop)
    (dep : ∀ x y, cause x y → needs y x)
    (self : ∀ x y, needs y x → tag x = tag y) :
    ∀ x y, tag x ≠ tag y → ¬ cause x y
```

## SPN-056

**From causal order to the order of ideas**

Benedictus de Spinoza · Ethica · [IIp7, demonstration from Ia4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20VII.%20The%20order%20and%20connection%20of%20ideas%20is%20the>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-056) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp7](../ETHICA.md#iip7)

The idea of an effect depends on knowledge of its cause. This proves preservation of the causal direction under the map into ideas.

> PROP. VII. The order and connection of ideas is the same as the order and connection of things.

*Conditional inference*

idea corresponding idea · prior explanatory precedence · through dependence in conception

**Formal logic**

```text
∀ (X A E I : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (idea : X ⟶ I) (prior : I ⟶ I ⟶
Prop), (∀ x y, m.through y x ⟶ prior (idea x) (idea y)) ⟶ ∀ x y, m.causes x y ⟶
prior (idea x) (idea y)
```

**Back-translation**

Under the Part I rules, suppose conceptual dependence places the idea of what is needed before the idea of what depends on it. Every cause then has its idea prior to the idea of its effect.

**Scope of the reconstruction**

The map into ideas preserves the direction of causal links. Equality of the two orders also needs a converse.

[Lean 4 · p2Order](../../corpus/chapters/Spinoza.lean#L667)

```lean
theorem p2Order {X A E I : Type} {m : P1Lang X A E} (h : P1Base m)
    (idea : X → I) (prior : I → I → Prop)
    (read : ∀ x y, m.through y x → prior (idea x) (idea y)) :
    ∀ x y, m.causes x y → prior (idea x) (idea y)
```

## SPN-057

**A preserved order need not be reflected**

Benedictus de Spinoza · Ethica · [IIp7, demonstration and scholium](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20VII.%20The%20order%20and%20connection%20of%20ideas%20is%20the>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-057) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp7](../ETHICA.md#iip7)

The scholium treats a mode and its idea as one thing expressed in two ways. Merely preserving arrows leaves room for an extra connection among ideas, as this example over the natural numbers shows.

> PROP. VII. The order and connection of ideas is the same as the order and connection of things.

*Countermodel*

C order with one causal pair · D strict numerical order · numbers index candidates

**Formal logic**

```text
∃ C D : ℕ ⟶ ℕ ⟶ Prop, C 0 1 ∧ (∀ x y, C x y ⟶ D x y) ∧ D 0 2 ∧ ¬ C 0 2
```

**Back-translation**

Two relations on the natural numbers can both link 0 to 1, with every link of the first in the second, yet only the second links 0 to 2.

**Scope of the reconstruction**

The example uses the ordinary strict order as the larger relation. The extra link tests what mere preservation leaves open.

[Lean 4 · p2OrderGap](../../corpus/chapters/Spinoza.lean#L673)

```lean
theorem p2OrderGap :
    ∃ C D : Nat → Nat → Prop, C 0 1 ∧
      (∀ x y, C x y → D x y) ∧ D 0 2 ∧ ¬ C 0 2
```

## SPN-058

**Human existence and substantial being**

Benedictus de Spinoza · Ethica · [IIp10, via Ip7 and IIa1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=The%20being%20of%20substance%20does%20not%20appertain%20to%20the%20essence%20of%20man>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-058) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp10](../ETHICA.md#iip10)

Existence follows from substantial nature, whereas this human being need not exist. The proof tests whether the individual itself could be a substance.

> The being of substance does not appertain to the essence of man

*Conditional inference*

x a human candidate · Sub substantial being · entailsBeing existence implied by essence

Uses [SPN-009](#spn-009)

Used by [SPN-059](#spn-059)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (¬ m.entailsBeing x) ⟶ ¬
m.Sub x
```

**Back-translation**

Under the Part I rules, any individual whose essence does not involve existence fails to be a substance.

**Scope of the reconstruction**

The human case supplies the premise about essence. The conclusion concerns the individual, leaving the full constitution of human essence for further argument.

[Lean 4 · p2Human](../../corpus/chapters/Spinoza.lean#L682)

```lean
theorem p2Human {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (x : X)
    (human : ¬ m.entailsBeing x) : ¬ m.Sub x
```

## SPN-059

**A human individual as a dependent mode**

Benedictus de Spinoza · Ethica · [IIp10c, with Ip15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=Hence%20it%20follows%2C%20that%20the%20essence%20of%20man%20is%20constituted%20by%20certain%20modifications%20of%20the%20attributes%20of%20God.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-059) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp10](../ETHICA.md#iip10)

The corollary locates human essence in modifications of divine attributes. The model classifies an existing human as a mode and identifies its bearer.

> Hence it follows, that the essence of man is constituted by certain modifications of the attributes of God.

*Conditional inference*

division substance or mode · inOf inherence · through dependence in conception

Uses [SPN-019](#spn-019) · [SPN-058](#spn-058)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (¬
m.entailsBeing x) ⟶ (m.actual x) ⟶ m.Mode x ∧ m.inOf x m.god ∧ m.through x m.god
```

**Back-translation**

Under the Part I rules and key, any actual individual whose essence does not involve existence is a mode in God and is conceived through God.

**Scope of the reconstruction**

The existence of this human being is supplied. The theorem does not specify the modifications making up this particular human essence.

[Lean 4 · p2HumanMode](../../corpus/chapters/Spinoza.lean#L686)

```lean
theorem p2HumanMode {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (x : X) (human : ¬ m.entailsBeing x) (ex : m.actual x) :
    m.Mode x ∧ m.inOf x m.god ∧ m.through x m.god
```

## SPN-060

**The finite object of the constitutive idea**

Benedictus de Spinoza · Ethica · [IIp11, demonstration](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XI.%20The%20first%20element%2C%20which%20constitutes%20the%20actual%20being>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-060) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp11](../ETHICA.md#iip11)

The proof gives priority to an idea among modes of thinking and rules out an infinite object. The theorem starts with a constitutive object already supplied.

> PROP. XI. The first element, which constitutes the actual being of the human mind, is the idea of some particular thing actually existing.

*Conditional inference*

obj object of the idea constituting this mind · N necessary human existence · infinite infinite object

Used by [SPN-061](#spn-061)

**Formal logic**

```text
∀ (X : 𝒰) (obj actual infinite : X ⟶ Prop), (∃ x, obj x) ⟶ (∀ x, obj x ⟶ actual x) ⟶
∀ (N : Prop), (¬ N) ⟶ (∀ x, obj x ⟶ infinite x ⟶ N) ⟶ ∃ x, obj x ∧ actual x ∧ ¬
infinite x
```

**Back-translation**

Suppose at least one object of the idea constituting this mind exists and every such object is actual. Human existence is not necessary, but an infinite object of this kind would make it necessary. Some such object is actual and is not infinite.

**Scope of the reconstruction**

Existence of a constitutive object is an input. Its identification as this body belongs to IIp13.

[Lean 4 · p2Object](../../corpus/chapters/Spinoza.lean#L694)

```lean
theorem p2Object {X : Type} (obj actual infinite : X → Prop)
    (basis : ∃ x, obj x) (present : ∀ x, obj x → actual x)
    (N : Prop) (contingent : ¬ N)
    (limit : ∀ x, obj x → infinite x → N) :
    ∃ x, obj x ∧ actual x ∧ ¬ infinite x
```

## SPN-061

**How the constitutive object is identified as the body**

Benedictus de Spinoza · Ethica · [IIp13, with IIp11 and IIp12](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XIII.%20The%20object%20of%20the%20idea%20constituting%20the%20human>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-061) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp13](../ETHICA.md#iip13)

Our perceptions of bodily changes identify the body. Excluding any second object needs the additional claim that it would produce a change outside our perceptions.

> PROP. XIII. The object of the idea constituting the human mind is the body, in other words a certain mode of extension which actually exists, and nothing else.

*Conditional inference*

b this body · occurs modification · outside effect beyond the permitted field · perceived present to mind

Uses [SPN-060](#spn-060)

**Formal logic**

```text
∀ (X J : 𝒰) (obj actual infinite : X ⟶ Prop), (∃ x, obj x) ⟶ (∀ x, obj x ⟶ actual x)
⟶ ∀ (N : Prop), (¬ N) ⟶ (∀ x, obj x ⟶ infinite x ⟶ N) ⟶ ∀ (b : X) (occurs : X ⟶ J ⟶
Prop) (perceived : J ⟶ Prop), (∃ j, occurs b j ∧ perceived j) ⟶ (¬ obj b ⟶ ∀ j,
occurs b j ⟶ ¬ perceived j) ⟶ (∀ x, obj x ⟶ ∀ j, occurs x j ⟶ perceived j) ⟶ ∀
(outside : J ⟶ Prop), (∀ j, outside j ⟶ ¬ perceived j) ⟶ (∀ x, x ≠ b ⟶ obj x ⟶ ∃ j,
occurs x j ∧ outside j) ⟶ ((actual b ∧ ¬ infinite b) ∧ (∀ x, obj x ↔ x = b) ∧ ∀ j,
occurs b j ⟶ perceived j)
```

**Back-translation**

Suppose the idea constituting this mind has an object and every such object is actual. Human existence is not necessary, and an infinite object of this idea would make it necessary. A change in this body is perceived. If this body were no such object, none of its changes would be perceived. All changes in any such object are perceived. Changes outside the specified field go unperceived, and any further object of the idea would have a change outside that field. This body is the sole object, is actual and non-infinite, and all its changes are perceived.

**Scope of the reconstruction**

The argument assumes that each additional object would have a change outside the specified field and that no such change is perceived. It does not establish an inability to perceive that change.

[Lean 4 · p2Body](../../corpus/chapters/Spinoza.lean#L702)

```lean
theorem p2Body {X J : Type} (obj actual infinite : X → Prop)
    (basis : ∃ x, obj x) (present : ∀ x, obj x → actual x)
    (N : Prop) (contingent : ¬ N) (limit : ∀ x, obj x → infinite x → N)
    (b : X) (occurs : X → J → Prop) (perceived : J → Prop)
    (sense : ∃ j, occurs b j ∧ perceived j)
    (exclude : ¬ obj b → ∀ j, occurs b j → ¬ perceived j)
    (perceive : ∀ x, obj x → ∀ j, occurs x j → perceived j)
    (outside : J → Prop) (limitSense : ∀ j, outside j → ¬ perceived j)
    (other : ∀ x, x ≠ b → obj x → ∃ j, occurs x j ∧ outside j) :
    (actual b ∧ ¬ infinite b) ∧ (∀ x, obj x ↔ x = b) ∧ ∀ j, occurs b j → perceived j
```

## SPN-062

**Two natures involved in one affection**

Benedictus de Spinoza · Ethica · [IIp16, demonstration with Ia4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XVI.%20The%20idea%20of%20every%20mode%2C%20in%20which%20the>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-062) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp16](../ETHICA.md#iip16)

The affection follows jointly from the affected body and the affecting body. The proof carries each dependence into the content of the idea.

> PROP. XVI. The idea of every mode, in which the human body is affected by external bodies, must involve the nature of the human body, and also the nature of the external body.

*Conditional inference*

b affected body · x affecting body · j affection · involves involvement in its idea

Used by [SPN-088](#spn-088)

**Formal logic**

```text
∀ (X J : 𝒰) (b x : X) (j : J) (fromBody involves : J ⟶ X ⟶ Prop), (fromBody j b ∧
fromBody j x) ⟶ (∀ e y, fromBody e y ⟶ involves e y) ⟶ involves j b ∧ involves j x
```

**Back-translation**

If an affection comes from both bodies and the idea of each affection involves every body from which it arises, this idea involves both bodies.

**Scope of the reconstruction**

The theorem assumes joint production of the affection. It leaves the adequacy of what is known about each body open.

[Lean 4 · p2Joint](../../corpus/chapters/Spinoza.lean#L724)

```lean
theorem p2Joint {X J : Type} (b x : X) (j : J)
    (fromBody involves : J → X → Prop) (joint : fromBody j b ∧ fromBody j x)
    (a4 : ∀ e y, fromBody e y → involves e y) : involves j b ∧ involves j x
```

## SPN-063

**Recall through a reinstated bodily disposition**

Benedictus de Spinoza · Ethica · [IIp18, with IIp17c and IIp18s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XVIII.%20If%20the%20human%20body%20has%20once%20been%20affected>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-063) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp18](../ETHICA.md#iip18)

Spinoza describes the reinstatement of a bodily disposition formed in an earlier encounter. The restore rule represents the connection that enables a cue to revive the companion image.

> PROP. XVIII. If the human body has once been affected by two or more bodies at the same time, when the mind afterwards imagines any of them, it will straightway remember the others also.

*Interpretive model*

link earlier co-affection · cue present image · trace bodily disposition · recall represented again

Used by [SPN-086](#spn-086)

**Formal logic**

```text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y)
⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z,
trace z ⟶ recall z) ⟶ recall y
```

**Back-translation**

Given a link from one item to a second and a cue for the first, suppose cues restore traces, traces spread along links and traces give recall. The second item is recalled.

**Scope of the reconstruction**

The model begins with a link already formed. The bodily history responsible for it is outside the inference.

[Lean 4 · p2Memory](../../corpus/chapters/Spinoza.lean#L730)

```lean
theorem p2Memory {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z) : recall y
```

## SPN-064

**Perceiving the ideas of bodily affections**

Benedictus de Spinoza · Ethica · [IIp23, positive argument using IIp22](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XXIII.%20The%20mind%20does%20not%20know%20itself%2C%20except%20in>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-064) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp23](../ETHICA.md#iip23)

Through ideas of bodily affections the mind can perceive those ideas in turn. The model proves the positive route to self-knowledge. Its exclusivity would require the earlier negative argument.

> PROP. XXIII. The mind does not know itself, except in so far as it perceives the ideas of the modifications of the body.

*Conditional inference*

aff bodily modification · perceived its idea · reflected idea of that idea · self self-awareness

Used by [SPN-084](#spn-084)

**Formal logic**

```text
∀ (J : 𝒰) (aff perceived reflected : J ⟶ Prop) (self : Prop), (∃ j, aff j) ⟶ (∀ j,
aff j ⟶ perceived j) ⟶ (∀ j, perceived j ⟶ reflected j) ⟶ (∀ j, aff j ⟶ reflected j
⟶ self) ⟶ self ∧ ∃ j, aff j ∧ perceived j ∧ reflected j
```

**Back-translation**

Suppose there is a bodily affection, every affection is perceived, perception brings reflection and reflection on an affection suffices for self-knowledge. Self-knowledge follows, with an affection both perceived and reflected upon.

**Scope of the reconstruction**

This proves one sufficient route. Excluding other routes would require a necessity claim.

[Lean 4 · p2Reflexive](../../corpus/chapters/Spinoza.lean#L736)

```lean
theorem p2Reflexive {J : Type} (aff perceived reflected : J → Prop) (self : Prop)
    (felt : ∃ j, aff j) (sense : ∀ j, aff j → perceived j)
    (again : ∀ j, perceived j → reflected j)
    (access : ∀ j, aff j → reflected j → self) :
    self ∧ ∃ j, aff j ∧ perceived j ∧ reflected j
```

## SPN-065

**Adequacy and truth**

Benedictus de Spinoza · Ethica · [IIp34, with IIp11c and IIp32](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XXXIV.%20Every%20idea%2C%20which%20in%20us%20is%20absolute%20or>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-065) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp34](../ETHICA.md#iip34)

The qualification concerning God insofar as he constitutes this mind is compressed into the first implication. Truth then follows through the premise from IIp32.

> PROP. XXXIV. Every idea, which in us is absolute or adequate and perfect, is true.

*Conditional inference*

A adequate in this mind · G adequate in God insofar as constituting this mind · T true

Used by [SPN-069](#spn-069) · [SPN-070](#spn-070)

**Formal logic**

```text
∀ (A G T : Prop), (A ⟶ G) ⟶ (G ⟶ T) ⟶ A ⟶ T
```

**Back-translation**

If adequacy in this mind entails adequacy in God insofar as God constitutes this mind, and that qualified adequacy entails truth, adequacy in this mind entails truth.

**Scope of the reconstruction**

The qualification concerning this mind is interpreted in the middle proposition. Only the chaining of the two implications is checked.

[Lean 4 · p2True](../../corpus/chapters/Spinoza.lean#L746)

```lean
theorem p2True (A G T : Prop) (mind : A → G) (divine : G → T) : A → T
```

## SPN-066

**The apparent distance of the sun after correction**

Benedictus de Spinoza · Ethica · [IIp35s, with IIp17s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=when%20we%20look%20at%20the%20sun%2C%20we%20imagine%20that%20it%20is%20distant%20from%20us%20about%20two%20hundred%20feet>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-066) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp35](../ETHICA.md#iip35)

Learning the distance of the sun leaves the image of nearness in place. Two occasions record this persistence and a change in knowledge.

> when we look at the sun, we imagine that it is distant from us about two hundred feet

*Interpretive model*

image appearance of nearness · corrected true distance learned · false and true earlier and later

Used by [SPN-067](#spn-067)

**Formal logic**

```text
∀ (image corrected : 𝔹 ⟶ Prop), (∀ t, image t) ⟶ (¬ corrected false) ⟶ (corrected
true) ⟶ (image false ∧ ¬ corrected false) ∧ (image true ∧ corrected true)
```

**Back-translation**

If apparent nearness persists at both observations and correction is absent at the first but present at the second, the same appearance occurs first without and later with correction.

**Scope of the reconstruction**

The observations are inputs. The inference records their conjunction and gives no account of how knowledge corrects the error.

[Lean 4 · p2sun](../../corpus/chapters/Spinoza.lean#L750)

```lean
theorem p2sun (image corrected : Bool → Prop) (seeing : ∀ t, image t)
    (before : ¬ corrected false) (after : corrected true) :
    (image false ∧ ¬ corrected false) ∧ (image true ∧ corrected true)
```

## SPN-067

**No test of correction from apparent nearness alone**

Benedictus de Spinoza · Ethica · [IIp35s, solar example](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=For%20although%20we%20afterwards%20learn%2C%20that%20the%20sun%20is%20distant%20from%20us%20more%20than%20six%20hundred%20of%20the%20earth%27s%20diameters%2C%20we%20none%20the%20less%20shall%20fancy%20it%20to%20be%20near>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-067) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp35](../ETHICA.md#iip35)

A test confined to apparent nearness must agree before and after the correction. The example isolates why that appearance alone cannot decide whether the observer still errs.

> For although we afterwards learn, that the sun is distant from us more than six hundred of the earth's diameters, we none the less shall fancy it to be near

*Countermodel*

F proposed decision from a single appearance · corrected knowledge of true distance

Uses [SPN-066](#spn-066)

**Formal logic**

```text
∀ (image corrected : 𝔹 ⟶ Prop), (∀ t, image t) ⟶ (¬ corrected false) ⟶ (corrected
true) ⟶ (¬ ∃ F : Prop ⟶ Prop, ∀ t, F (image t) ↔ ¬ corrected t)
```

**Back-translation**

With the same appearance at both observations and correction only at the second, no function of the appearance proposition alone can report lack of correction correctly on both occasions.

**Scope of the reconstruction**

The function sees only whether the image occurs. It has no access to distance estimates or other knowledge.

[Lean 4 · p2ImageTest](../../corpus/chapters/Spinoza.lean#L755)

```lean
theorem p2ImageTest (image corrected : Bool → Prop) (seeing : ∀ t, image t)
    (before : ¬ corrected false) (after : corrected true) :
    ¬ ∃ F : Prop → Prop, ∀ t, F (image t) ↔ ¬ corrected t
```

## SPN-068

**Finite consequences of a common notion**

Benedictus de Spinoza · Ethica · [IIp40, with IIp38 and IIp40s1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XL.%20Whatsoever%20ideas%20in%20the%20mind%20follow%20from%20ideas>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-068) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp40](../ETHICA.md#iip40)

The starting idea concerns what is equally in part and whole. Induction propagates adequacy through a finite chain where each step has one adequate source.

> PROP. XL. Whatsoever ideas in the mind follow from ideas which are therein adequate, are also themselves adequate.

*Interpretive model*

equalPart equally in part and whole · R consequence within this mind · P2Path n successive steps

Used by [SPN-076](#spn-076)

**Formal logic**

```text
∀ (I : 𝒰) (common equalPart adequate : I ⟶ Prop) (R : I ⟶ I ⟶ Prop), (∀ i, common i
⟶ equalPart i ⟶ adequate i) ⟶ (∀ i j, R i j ⟶ adequate i ⟶ adequate j) ⟶ ∀ (i : I),
(common i) ⟶ (equalPart i) ⟶ ∀ (n : ℕ), ∀ j, P2Path R i n j ⟶ adequate j
```

**Back-translation**

Suppose ideas of what is common and equally present in part and whole are adequate, and each consequence step preserves adequacy. From such a starting idea every endpoint of every finite chain is adequate.

**Scope of the reconstruction**

Each step is licensed by one predecessor. Consequences requiring several jointly sufficient ideas would need another relation.

[Lean 4 · p2Common](../../corpus/chapters/Spinoza.lean#L769)

```lean
theorem p2Common {I : Type} (common equalPart adequate : I → Prop) (R : I → I → Prop)
    (root : ∀ i, common i → equalPart i → adequate i)
    (step : ∀ i j, R i j → adequate i → adequate j)
    (i : I) (c : common i) (eq : equalPart i) (n : Nat) :
    ∀ j, P2Path R i n j → adequate j
```

## SPN-069

**The three kinds of knowledge and the source of error**

Benedictus de Spinoza · Ethica · [IIp41, with IIp40s2 and IIp34](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XLI.%20Knowledge%20of%20the%20first%20kind%20is%20the%20only>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-069) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp41](../ETHICA.md#iip41)

The scholium distinguishes imagination, reason and intuition. The proof needs their coverage to locate error in the first kind, while adequacy suffices to secure truth for the other two.

> PROP. XLI. Knowledge of the first kind is the only source of falsity, knowledge of the second and third kinds is necessarily true.

*Conditional inference*

F first kind · S reason · U intuitive knowledge · A adequate · G adequate in God through this mind · T true

Uses [SPN-065](#spn-065)

**Formal logic**

```text
∀ (F S U A G T : Prop), (F ∨ S ∨ U) ⟶ (S ∨ U ⟶ A) ⟶ (A ⟶ G) ⟶ (G ⟶ T) ⟶ ((S ∨ U) ⟶
T) ∧ (¬ T ⟶ F)
```

**Back-translation**

Suppose every case falls under imagination, reason or intuition, the latter two give adequacy, and adequacy leads through God’s idea in this mind to truth. Reason and intuition yield truth, and any failure of truth lies in the first kind.

**Scope of the reconstruction**

The implication from error to imagination requires coverage. The first kind may still contain true ideas.

[Lean 4 · p2Higher](../../corpus/chapters/Spinoza.lean#L783)

```lean
theorem p2Higher (F S U A G T : Prop)
    (division : F ∨ S ∨ U) (higher : S ∨ U → A)
    (mind : A → G) (divine : G → T) : ((S ∨ U) → T) ∧ (¬ T → F)
```

## SPN-070

**Knowing that one knows**

Benedictus de Spinoza · Ethica · [IIp43, demonstration via IIp34](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XLIII.%20He%2C%20who%20has%20a%20true%20idea%2C%20simultaneously%20knows>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-070) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp43](../ETHICA.md#iip43)

Spinoza considers the idea of an idea. The proof starts from adequacy and separately assumes that reflection preserves adequacy through this mind.

> PROP. XLIII. He, who has a true idea, simultaneously knows that he has a true idea, and cannot doubt of the truth of the thing perceived.

*Conditional inference*

A adequate · G adequate in God through this mind · T true · again idea of an idea

Uses [SPN-065](#spn-065)

Used by [SPN-089](#spn-089)

**Formal logic**

```text
∀ (I : 𝒰) (A G T : I ⟶ Prop) (again : I ⟶ I), (∀ i, A i ⟶ G i) ⟶ (∀ i, G i ⟶ T i) ⟶
(∀ i, G i ⟶ A (again i)) ⟶ ∀ (i : I), (A i) ⟶ T i ∧ A (again i) ∧ T (again i)
```

**Back-translation**

Suppose adequacy passes to God’s idea through this mind, which yields truth and the adequacy of the idea of that idea. Each adequate idea is true, and its reflected idea is both adequate and true.

**Scope of the reconstruction**

The input is an adequate idea. The passage from simply having a true idea to this input requires an interpretation of truth in the mind.

[Lean 4 · p2Certainty](../../corpus/chapters/Spinoza.lean#L789)

```lean
theorem p2Certainty {I : Type} (A G T : I → Prop) (again : I → I)
    (mind : ∀ i, A i → G i) (divine : ∀ i, G i → T i)
    (reflect : ∀ i, G i → A (again i)) (i : I) (a : A i) :
    T i ∧ A (again i) ∧ T (again i)
```

## SPN-071

**The affirmation belonging to the essence of the idea**

Benedictus de Spinoza · Ethica · [IIp49, demonstration with IId2 and IIa3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=This%20affirmation%20involves%20the%20conception%20or%20idea%20of%20a%20triangle%2C%20that%20is%2C%20without%20the%20idea%20of%20a%20triangle%20it%20cannot%20be%20conceived.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-071) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp49](../ETHICA.md#iip49)

Spinoza first argues that this affirmation cannot be conceived without the idea of a triangle, then that it cannot exist without it. He gives both claims also in the converse direction and invokes IId2.

> This affirmation involves the conception or idea of a triangle, that is, without the idea of a triangle it cannot be conceived.

*Conditional reading of the definition*

a this affirmation · i the idea of a triangle · being x y means that x cannot exist without y · thought x y means that x cannot be conceived without y · essential x y means that x belongs to the essence of y

Used by [SPN-072](#spn-072)

**Formal logic**

```text
∀ (X : 𝒰) (being thought essential : X ⟶ X ⟶ Prop) (a i : X), (∀ x y, being x y ⟶
thought x y ⟶ being y x ⟶ thought y x ⟶ essential x y) ⟶ being a i ⟶ thought a i ⟶
being i a ⟶ thought i a ⟶ essential a i
```

**Back-translation**

If reciprocal dependence in being and in conception is sufficient for belonging to the essence, and this affirmation and this idea meet all four conditions, the affirmation belongs to the essence of the idea.

**Scope of the reconstruction**

This uses the second formulation of IId2 in one direction. Identity is a further step in IIp49.

[Lean 4 · p2EssenceOfIdea](../../corpus/chapters/Spinoza.lean#L798)

```lean
theorem p2EssenceOfIdea {X : Type} (being thought essential : X → X → Prop)
    (a i : X)
    (criterion : ∀ x y, being x y → thought x y → being y x → thought y x → essential x y)
    (ab : being a i) (atIdea : thought a i)
    (ib : being i a) (it : thought i a) :
    essential a i
```

## SPN-072

**This particular affirmation and its idea**

Benedictus de Spinoza · Ethica · [IIp49, end of the demonstration and corollary](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=Again%2C%20this%20idea%20of%20a%20triangle%20must%20involve%20this%20same%20affirmation%2C%20namely%2C%20that%20its%20three%20interior%20angles%20are%20equal%20to%20two%20right%20angles.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-072) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIp49](../ETHICA.md#iip49)

The demonstration continues from belonging to the essence to the claim that this affirmation is nothing apart from the idea. The corollary explicitly uses the identity of a particular volition and idea.

> Again, this idea of a triangle must involve this same affirmation, namely, that its three interior angles are equal to two right angles.

*Conditional reading of the identity step*

a the affirmation about the angles · i the idea of the triangle · being and thought dependence in existence and conception · essential belonging to the essence

Uses [SPN-071](#spn-071)

**Formal logic**

```text
∀ (X : 𝒰) (being thought essential : X ⟶ X ⟶ Prop) (a i : X), (∀ x y, being x y ⟶
thought x y ⟶ being y x ⟶ thought y x ⟶ essential x y) ⟶ being a i ⟶ thought a i ⟶
being i a ⟶ thought i a ⟶ (essential a i ⟶ a = i) ⟶ essential a i ∧ a = i
```

**Back-translation**

Under the four dependence conditions and the stated criterion of essence, add that if this affirmation belongs to the essence of this idea, the two are identical. Then the affirmation belongs to that essence and is identical with that idea.

**Scope of the reconstruction**

The last premise interprets the words nec aliud praeter ipsam est for this case. Spinoza goes on to justify generalization by saying he chose the volition arbitrarily.

[Lean 4 · p2ThisAffirmation](../../corpus/chapters/Spinoza.lean#L808)

```lean
theorem p2ThisAffirmation {X : Type} (being thought essential : X → X → Prop)
    (a i : X)
    (criterion : ∀ x y, being x y → thought x y → being y x → thought y x → essential x y)
    (ab : being a i) (atIdea : thought a i)
    (ib : being i a) (it : thought i a)
    (nothingFurther : essential a i → a = i) :
    essential a i ∧ a = i
```

## SPN-073

**What an idea produces through a mind**

Benedictus de Spinoza · Ethica · [IIIp1, with IIId1–2 and Ip36](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20I.%20Our%20mind%20is%20in%20certain%20cases%20active%2C%20and>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-073) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp1](../ETHICA.md#iiip1)

What follows from an adequate idea is explained through this mind alone. Other minds enter the account of a partial cause. The classification of effects and their production are explicit inputs.

> PROP. I. Our mind is in certain cases active, and in certain cases passive. In so far as it has adequate ideas it is necessarily active, and in so far as it has inadequate ideas, it is necessarily passive.

*Conditional inference*

A adequate idea · follows effect · whole mind as adequate cause · part mind as partial cause

Used by [SPN-076](#spn-076)

**Formal logic**

```text
∀ (I J : 𝒰) (A : I ⟶ Prop) (follows : I ⟶ J ⟶ Prop) (whole part : J ⟶ Prop), (∀ i, ∃
j, follows i j) ⟶ (∀ i j, follows i j ⟶ A i ⟶ whole j) ⟶ (∀ i j, follows i j ⟶ ¬ A i
⟶ part j) ⟶ ∀ i, ∃ j, follows i j ∧ (A i ⟶ whole j) ∧ (¬ A i ⟶ part j)
```

**Back-translation**

Suppose each idea has an effect and every effect of an adequate idea is wholly explained by the mind, while every effect of a non-adequate idea is explained in part. For each idea one effect witnesses both conditional claims.

**Scope of the reconstruction**

The causal classifications are already given for all effects. The inference selects a witness without requiring the two classifications to be exclusive.

[Lean 4 · p3Effects](../../corpus/chapters/Spinoza.lean#L820)

```lean
theorem p3Effects {I J : Type} (A : I → Prop) (follows : I → J → Prop)
    (whole part : J → Prop)
    (productive : ∀ i, ∃ j, follows i j)
    (enough : ∀ i j, follows i j → A i → whole j)
    (others : ∀ i j, follows i j → ¬ A i → part j) :
    ∀ i, ∃ j, follows i j ∧ (A i → whole j) ∧ (¬ A i → part j)
```

## SPN-074

**Neither body nor mind determines the other across attributes**

Benedictus de Spinoza · Ethica · [IIIp2, with IIp6](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20II.%20Body%20cannot%20determine%20mind%20to%20think%2C%20neither%20can>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-074) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp2](../ETHICA.md#iiip2)

The proof restricts the determination of thought to modes of thought and applies the corresponding restriction to motion and rest. The model considers each mode under its specified attribute.

> PROP. II. Body cannot determine mind to think, neither can mind determine body to motion or rest or any state different from these, if such there be.

*Conditional inference*

tag attribute considered · needs conceptual dependence · cause determination · thinking a mode of thought · bodilyChange a bodily determination including motion or rest

Uses [SPN-055](#spn-055)

**Formal logic**

```text
∀ (M A : 𝒰) (tag : M ⟶ A) (cause needs : M ⟶ M ⟶ Prop), (∀ x y, cause x y ⟶ needs y
x) ⟶ (∀ x y, needs y x ⟶ tag x = tag y) ⟶ ∀ (thinking bodilyChange : M), (tag
thinking ≠ tag bodilyChange) ⟶ ¬ cause thinking bodilyChange ∧ ¬ cause bodilyChange
thinking
```

**Back-translation**

Suppose an effect depends conceptually on each cause and such dependence requires the same attribute. If a thought and a bodily determination have different attributes, neither determines the other.

**Scope of the reconstruction**

The quantifiers include bodily motion and rest as instances of determination. The attribute assigned to each mode is held fixed throughout the comparison.

[Lean 4 · p3Distinct](../../corpus/chapters/Spinoza.lean#L830)

```lean
theorem p3Distinct {M A : Type} (tag : M → A) (cause needs : M → M → Prop)
    (dep : ∀ x y, cause x y → needs y x)
    (self : ∀ x y, needs y x → tag x = tag y)
    (thinking bodilyChange : M) (diff : tag thinking ≠ tag bodilyChange) :
    ¬ cause thinking bodilyChange ∧ ¬ cause bodilyChange thinking
```

## SPN-075

**Adequate and inadequate sources of a determination**

Benedictus de Spinoza · Ethica · [IIIp3, with IIIp1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=Whatsoever%20therefore%20follows%20from%20the%20nature%20of%20mind%2C%20and%20has%20mind%20for%20its%20proximate%20cause%2C%20through%20which%20it%20must%20be%20understood%2C%20must%20necessarily%20follow%20either%20from%20an%20adequate%20or%20from%20an%20inadequate%20idea.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-075) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp3](../ETHICA.md#iiip3)

The mind comprises many ideas. The demonstration classifies what follows when the mind is a proximate cause. The formal proof requires an idea of one of the two kinds only for an action or passion under consideration.

> Whatsoever therefore follows from the nature of mind, and has mind for its proximate cause, through which it must be understood, must necessarily follow either from an adequate or from an inadequate idea.

*Conditional inference*

A adequate source · I inadequate source · Act action · Pass passion · origin classification at a particular action or passion

Used by [SPN-096](#spn-096) · [SPN-105](#spn-105)

**Formal logic**

```text
∀ (A I Act Pass : Prop), (Act ∨ Pass ⟶ A ∨ I) ⟶ (Act ⟶ ¬ Pass) ⟶ (A ⟶ Act) ⟶ (I ⟶
Pass) ⟶ (Act ↔ A) ∧ (Pass ↔ I)
```

**Back-translation**

For a given determination, suppose each action or passion has an adequate or inadequate source, action excludes passion, and these sources yield action and passion respectively. Action then occurs exactly with an adequate source, and passion exactly with an inadequate source.

**Scope of the reconstruction**

The classification concerns the source of this determination. It leaves the same mind free to have other ideas of either kind.

[Lean 4 · p3source](../../corpus/chapters/Spinoza.lean#L840)

```lean
theorem p3source (A I Act Pass : Prop) (origin : Act ∨ Pass → A ∨ I)
    (types : Act → ¬ Pass) (doing : A → Act) (suffering : I → Pass) :
    (Act ↔ A) ∧ (Pass ↔ I)
```

## SPN-076

**From a common notion to an adequately caused effect**

Benedictus de Spinoza · Ethica · [IIIp1, application of IIp38 and IIp40](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20I.%20Our%20mind%20is%20in%20certain%20cases%20active%2C%20and>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-076) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp1](../ETHICA.md#iiip1)

This application combines adequate consequences of a common notion with the account of activity. Each step must remain explicable through the mind under consideration.

> PROP. I. Our mind is in certain cases active, and in certain cases passive. In so far as it has adequate ideas it is necessarily active, and in so far as it has inadequate ideas, it is necessarily passive.

*Derived application*

R local consequence · adequate adequate idea · follows production of an effect · whole adequate causation

Uses [SPN-068](#spn-068) · [SPN-073](#spn-073)

**Formal logic**

```text
∀ (I J : 𝒰) (common equalPart adequate : I ⟶ Prop) (R : I ⟶ I ⟶ Prop), (∀ i, common
i ⟶ equalPart i ⟶ adequate i) ⟶ (∀ i j, R i j ⟶ adequate i ⟶ adequate j) ⟶ ∀ (i :
I), (common i) ⟶ (equalPart i) ⟶ ∀ (n : ℕ) (j : I), (P2Path R i n j) ⟶ ∀ (follows :
I ⟶ J ⟶ Prop) (whole part : J ⟶ Prop), (∀ a, ∃ b, follows a b) ⟶ (∀ a b, follows a b
⟶ adequate a ⟶ whole b) ⟶ (∀ a b, follows a b ⟶ ¬ adequate a ⟶ part b) ⟶ ∃ b,
follows j b ∧ whole b
```

**Back-translation**

Suppose adequacy starts from what is common and equal in part and whole and passes along each step. If every idea has effects, wholly explained for adequate ideas and partly for the rest, every finite chain from such a start ends in an idea with some wholly explained effect.

**Scope of the reconstruction**

The proof uses the sufficient route from adequacy to activity. The assumption about effects of inadequate ideas is carried along from IIIp1.

[Lean 4 · p3CommonAction](../../corpus/chapters/Spinoza.lean#L848)

```lean
theorem p3CommonAction {I J : Type} (common equalPart adequate : I → Prop) (R : I → I → Prop)
    (root : ∀ i, common i → equalPart i → adequate i)
    (step : ∀ i j, R i j → adequate i → adequate j)
    (i : I) (c : common i) (eq : equalPart i) (n : Nat) (j : I) (path : P2Path R i n j)
    (follows : I → J → Prop) (whole part : J → Prop)
    (productive : ∀ a, ∃ b, follows a b)
    (enough : ∀ a b, follows a b → adequate a → whole b)
    (others : ∀ a b, follows a b → ¬ adequate a → part b) :
    ∃ b, follows j b ∧ whole b
```

## SPN-077

**An internal principle cannot destroy what it affirms**

Benedictus de Spinoza · Ethica · [IIIp4, demonstration](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20IV.%20Nothing%20can%20be%20destroyed%2C%20except%20by%20a%20cause>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-077) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp4](../ETHICA.md#iiip4)

The definition affirms the thing’s essence. An internal destroyer would negate that affirmation. Classifying every remaining cause as external requires saying what lies outside the thing.

> PROP. IV. Nothing can be destroyed, except by a cause external to itself.

*Conditional inference*

E affirmation of this essence · inside internal ground · kills destructive cause

Used by [SPN-078](#spn-078) · [SPN-082](#spn-082) · [SPN-083](#spn-083)

**Formal logic**

```text
∀ (C : 𝒰) (inside kills : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬
E) ⟶ ∀ c, kills c ⟶ ¬ inside c
```

**Back-translation**

Given affirmation of a thing’s essence, suppose any internal cause of its destruction would negate that affirmation. Every destructive cause then fails to be internal.

**Scope of the reconstruction**

To call the remaining causes external one must specify how the boundary of this thing is drawn.

[Lean 4 · p3External](../../corpus/chapters/Spinoza.lean#L863)

```lean
theorem p3External {C : Type} (inside kills : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E) :
    ∀ c, kills c → ¬ inside c
```

## SPN-078

**Destructive opposition and coexistence**

Benedictus de Spinoza · Ethica · [IIIp5, with IIIp4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20V.%20Things%20are%20naturally%20contrary%2C%20that%20is%2C%20cannot%20exist>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-078) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp5](../ETHICA.md#iiip5)

If what destroys a thing could coexist with it in one subject in the relevant respect, that subject would contain a destroyer. The premise share makes this move explicit.

> PROP. V. Things are naturally contrary, that is, cannot exist in the same object, in so far as one is capable of destroying the other.

*Conditional inference*

together capable of coexisting in one subject in this respect · inside internal · kills destructive

Uses [SPN-077](#spn-077)

Used by [SPN-079](#spn-079)

**Formal logic**

```text
∀ (C : 𝒰) (inside kills together : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶
kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ ∀ c, kills c ⟶ ¬ together c
```

**Back-translation**

Given the affirmation of essence and its incompatibility with an internal destroyer, assume what coexists in the subject is internal. No destroyer can coexist with the thing in that subject.

**Scope of the reconstruction**

The rule relating coexistence to internality gives the sense of sharing a subject used in the proof.

[Lean 4 · p3Contrary](../../corpus/chapters/Spinoza.lean#L868)

```lean
theorem p3Contrary {C : Type} (inside kills together : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) :
    ∀ c, kills c → ¬ together c
```

## SPN-079

**The positive step to striving**

Benedictus de Spinoza · Ethica · [IIIp6, with IIIp4–5 and Ip25c, Ip34](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20VI.%20Everything%2C%20in%20so%20far%20as%20it%20is%20in>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-079) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp6](../ETHICA.md#iiip6)

The proof invokes the determinate expression of divine power. Moving from incompatibility to active opposition still requires an account of how that power is exercised.

> PROP. VI. Everything, in so far as it is in itself, endeavours to persist in its own being.

*Interpretive model*

power determinate expression of power · kills threat to existence · resists opposition within its power

Uses [SPN-078](#spn-078)

Used by [SPN-081](#spn-081)

**Formal logic**

```text
∀ (C : 𝒰) (inside kills together resists : C ⟶ Prop) (E power : Prop), (E) ⟶ (∀ c,
inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ (power) ⟶ (∀ c, power ⟶
kills c ⟶ ¬ together c ⟶ resists c) ⟶ power ∧ ∀ c, kills c ⟶ resists c
```

**Back-translation**

Suppose essence is affirmed, internal destruction would cancel that affirmation and coexistence implies internality. Given power and a rule that power resists incompatible destroyers, the thing has power and resists every destroyer.

**Scope of the reconstruction**

Resistance requires the positive response rule. The incompatibility argument by itself only excludes coexistence.

[Lean 4 · p3Conatus](../../corpus/chapters/Spinoza.lean#L875)

```lean
theorem p3Conatus {C : Type} (inside kills together resists : C → Prop) (E power : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) (express : power)
    (bridge : ∀ c, power → kills c → ¬ together c → resists c) :
    power ∧ ∀ c, kills c → resists c
```

## SPN-080

**Incompatibility does not entail active resistance**

Benedictus de Spinoza · Ethica · [IIIp6, test of the positive step](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20VI.%20Everything%2C%20in%20so%20far%20as%20it%20is%20in>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-080) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp6](../ETHICA.md#iiip6)

The model permits a destructive condition incompatible with the subject while assigning no response to it. This tests the inference after removing the premise about active opposition.

> PROP. VI. Everything, in so far as it is in itself, endeavours to persist in its own being.

*Countermodel*

power attributed power · together coexistence · kills destructive · resists active opposition

**Formal logic**

```text
∃ power : Prop, ∃ inside kills together resists : 𝔹 ⟶ Prop, power ∧ (∀ c, kills c ⟶
¬ inside c) ∧ (∀ c, together c ⟶ inside c) ∧ (∀ c, kills c ⟶ ¬ together c) ∧ (∃ c,
together c) ∧ ∃ c, kills c ∧ ¬ resists c
```

**Back-translation**

In a model with two candidates, a thing can have power and coexist with at least one candidate. All candidates that can coexist with it are internal. No destroyer is internal or can coexist with it, yet at least one destroyer meets no resistance.

**Scope of the reconstruction**

The predicates permit power without a specified response. The example tests the inference to active striving with that connection removed.

[Lean 4 · p3ConatusGap](../../corpus/chapters/Spinoza.lean#L882)

```lean
theorem p3ConatusGap :
    ∃ power : Prop, ∃ inside kills together resists : Bool → Prop,
      power ∧ (∀ c, kills c → ¬ inside c) ∧ (∀ c, together c → inside c) ∧
      (∀ c, kills c → ¬ together c) ∧ (∃ c, together c) ∧
      ∃ c, kills c ∧ ¬ resists c
```

## SPN-081

**Striving and actual essence under an identity condition**

Benedictus de Spinoza · Ethica · [IIIp7, with IIIp6 and Ip29, Ip36](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20VII.%20The%20endeavour%2C%20wherewith%20everything%20endeavours%20to%20persist%20in>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-081) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp7](../ETHICA.md#iiip7)

The argument connects what a thing can do with what follows from its nature. To identify the powers themselves the model needs equality of consequences to fix identity.

> PROP. VII. The endeavour, wherewith everything endeavours to persist in its own being, is nothing else but the actual essence of the thing in question.

*Interpretive model*

gives profile of consequences · effort striving · essence actual essence · profile identification by effects

Uses [SPN-079](#spn-079)

Used by [SPN-084](#spn-084)

**Formal logic**

```text
∀ (P F C : 𝒰) (essence effort : P) (gives : P ⟶ F ⟶ Prop) (inside kills together
resists : C ⟶ Prop) (E power : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c,
together c ⟶ inside c) ⟶ (power) ⟶ (∀ c, power ⟶ kills c ⟶ ¬ together c ⟶ resists c)
⟶ (power ⟶ (∀ c, kills c ⟶ resists c) ⟶ ∀ f, gives essence f ⟶ gives effort f) ⟶ (∀
f, gives effort f ⟶ gives essence f) ⟶ (∀ u v, (∀ f, gives u f ↔ gives v f) ⟶ u = v)
⟶ effort = essence
```

**Back-translation**

Suppose the thing’s essence is affirmed, an internal destroyer would negate that affirmation, and anything coexisting with the thing in one subject is internal. The thing has power, and that power makes it resist every destroyer incompatible with it. Suppose that if the thing has power and resists every destroyer, all consequences of its essence follow from its striving. Every consequence of striving also follows from essence, and powers with the same consequences coincide. Striving therefore equals actual essence.

**Scope of the reconstruction**

Both the transfer of consequences and the criterion of identity are substantive premises in this reading of IIIp7.

[Lean 4 · p3Essence](../../corpus/chapters/Spinoza.lean#L892)

```lean
theorem p3Essence {P F C : Type} (essence effort : P) (gives : P → F → Prop)
    (inside kills together resists : C → Prop) (E power : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) (express : power)
    (bridge : ∀ c, power → kills c → ¬ together c → resists c)
    (fromEssence : power → (∀ c, kills c → resists c) → ∀ f, gives essence f → gives effort f)
    (bounded : ∀ f, gives effort f → gives essence f)
    (profile : ∀ u v, (∀ f, gives u f ↔ gives v f) → u = v) :
    effort = essence
```

## SPN-082

**No expiry fixed by the thing itself**

Benedictus de Spinoza · Ethica · [IIIp8, with IIIp4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20VIII.%20The%20endeavour%2C%20whereby%20a%20thing%20endeavours%20to%20persist>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-082) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp8](../ETHICA.md#iiip8)

An expiry determined by the thing’s own power would put the cause of destruction within it. The theorem tests only the exclusion of that deadline.

> PROP. VIII. The endeavour, whereby a thing endeavours to persist in its own being, involves no finite time, but an indefinite time.

*Conditional inference*

deadline intrinsic endpoint · expiry destruction from an internal cause · Nat candidate time labels

Uses [SPN-077](#spn-077)

Used by [SPN-083](#spn-083)

**Formal logic**

```text
∀ (C : 𝒰) (inside kills : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬
E) ⟶ ∀ (deadline : ℕ ⟶ Prop), (∀ t, deadline t ⟶ ∃ c, inside c ∧ kills c) ⟶ ¬ ∃ t,
deadline t
```

**Back-translation**

Given affirmation of essence and exclusion of an internal destroyer by that affirmation, suppose each internal deadline would require such a destroyer. No natural-number time is an internal deadline.

**Scope of the reconstruction**

The formula only excludes expiry fixed by the thing itself. Actual survival also depends on external causes.

[Lean 4 · p3Indefinite](../../corpus/chapters/Spinoza.lean#L905)

```lean
theorem p3Indefinite {C : Type} (inside kills : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (deadline : Nat → Prop)
    (expiry : ∀ t, deadline t → ∃ c, inside c ∧ kills c) :
    ¬ ∃ t, deadline t
```

## SPN-083

**Indefinite striving with a finite lifetime**

Benedictus de Spinoza · Ethica · [IIIp8, test of duration](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20VIII.%20The%20endeavour%2C%20whereby%20a%20thing%20endeavours%20to%20persist>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-083) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp8](../ETHICA.md#iiip8)

A life can end through an external cause even though striving fixes no terminal date. One time step suffices to separate those claims.

> PROP. VIII. The endeavour, whereby a thing endeavours to persist in its own being, involves no finite time, but an indefinite time.

*Countermodel*

alive existence at a time · deadline intrinsic endpoint · inside and kills types of cause

Uses [SPN-077](#spn-077) · [SPN-082](#spn-082)

**Formal logic**

```text
∃ alive deadline : ℕ ⟶ Prop, ∃ inside kills : 𝔹 ⟶ Prop, (¬ ∃ t, deadline t) ∧ (∀ c,
kills c ⟶ ¬ inside c) ∧ (∀ t, alive t ⟶ ¬ alive (t+1) ⟶ ∃ c, kills c ∧ ¬ inside c) ∧
alive 0 ∧ ¬ alive 1
```

**Back-translation**

There can be no internal deadline and no internal destroyer, with every transition out of life accompanied by an external destroyer, yet a thing alive at time zero is no longer alive at time one.

**Scope of the reconstruction**

An example over discrete time distinguishes indefinite striving from guaranteed survival at the next instant.

[Lean 4 · p3FiniteLife](../../corpus/chapters/Spinoza.lean#L914)

```lean
theorem p3FiniteLife :
    ∃ alive deadline : Nat → Prop, ∃ inside kills : Bool → Prop,
      (¬ ∃ t, deadline t) ∧ (∀ c, kills c → ¬ inside c) ∧
      (∀ t, alive t → ¬ alive (t+1) → ∃ c, kills c ∧ ¬ inside c) ∧ alive 0 ∧ ¬ alive 1
```

## SPN-084

**Awareness of one's striving**

Benedictus de Spinoza · Ethica · [IIIp9, via IIIp7 and IIp23](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20IX.%20The%20mind%2C%20both%20in%20so%20far%20as%20it>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-084) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp9](../ETHICA.md#iiip9)

The text includes both clear and confused ideas in the mind’s striving. This proof transfers awareness of essence to awareness of striving by the identity obtained earlier.

> PROP. IX. The mind, both in so far as it has clear and distinct ideas, and also in so far as it has confused ideas, endeavours to persist in its being for an indefinite period, and of this endeavour it is conscious.

*Conditional inference*

E affirmation of essence · inside internal to the thing · together can coexist in one subject · kills destroys the thing · resists the thing resists it · gives has a consequence · aware awareness of a power · reflected idea of an affection’s idea · effort striving · essence actual essence

Uses [SPN-064](#spn-064) · [SPN-081](#spn-081)

**Formal logic**

```text
∀ (P F J C : 𝒰) (essence effort : P) (gives : P ⟶ F ⟶ Prop) (inside kills together
resists : C ⟶ Prop) (E power : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬ E) ⟶ (∀ c,
together c ⟶ inside c) ⟶ (power) ⟶ (∀ c, power ⟶ kills c ⟶ ¬ together c ⟶ resists c)
⟶ (power ⟶ (∀ c, kills c ⟶ resists c) ⟶ ∀ f, gives essence f ⟶ gives effort f) ⟶ (∀
f, gives effort f ⟶ gives essence f) ⟶ (∀ u v, (∀ f, gives u f ↔ gives v f) ⟶ u = v)
⟶ ∀ (aware : P ⟶ Prop) (aff perceived reflected : J ⟶ Prop), (∃ j, aff j) ⟶ (∀ j,
aff j ⟶ perceived j) ⟶ (∀ j, perceived j ⟶ reflected j) ⟶ (∀ j, aff j ⟶ reflected j
⟶ aware essence) ⟶ aware effort
```

**Back-translation**

Suppose the thing’s essence is affirmed, internal destruction would negate that affirmation, and anything that can coexist with the thing in one subject is internal. The thing has power and so resists every destroyer incompatible with it. If it has power and resists every destroyer, whatever follows from its actual essence follows from its striving. The converse holds too. Powers with exactly the same consequences coincide. Suppose there is a bodily affection, all affections are perceived, every perception is reflected on, and reflection on any bodily affection gives the mind awareness of its actual essence. The mind is then aware of its striving.

**Scope of the reconstruction**

The transfer uses identity of the two powers. The cases of clear and confused ideas are left implicit.

[Lean 4 · p3Awareness](../../corpus/chapters/Spinoza.lean#L927)

```lean
theorem p3Awareness {P F J C : Type} (essence effort : P) (gives : P → F → Prop)
    (inside kills together resists : C → Prop) (E power : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) (express : power)
    (bridge : ∀ c, power → kills c → ¬ together c → resists c)
    (fromEssence : power → (∀ c, kills c → resists c) → ∀ f, gives essence f → gives effort f)
    (bounded : ∀ f, gives effort f → gives essence f)
    (profile : ∀ u v, (∀ f, gives u f ↔ gives v f) → u = v)
    (aware : P → Prop) (aff perceived reflected : J → Prop)
    (felt : ∃ j, aff j) (sense : ∀ j, aff j → perceived j)
    (again : ∀ j, perceived j → reflected j)
    (access : ∀ j, aff j → reflected j → aware essence) : aware effort
```

## SPN-085

**Directions of change in bodily and mental power**

Benedictus de Spinoza · Ethica · [IIIp11 and scholium, with IIp7](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20XI.%20Whatsoever%20increases%20or%20diminishes%2C%20helps%20or%20hinders%20the>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-085) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp11](../ETHICA.md#iiip11)

Whatever increases or diminishes our body’s power, Spinoza says, the idea of that very thing increases or diminishes the mind’s power of thinking. He invokes IIp7 or IIp14. The comparison must therefore retain the thing affecting us when moving to its idea.

> PROP. XI. Whatsoever increases or diminishes, helps or hinders the power of activity in our body, the idea thereof increases or diminishes, helps or hinders the power of thought in our mind.

*Interpretive model*

c affecting thing · idea c its idea · b bodily state · image b corresponding mental state · acts bodily effect · responds mental effect · gain and increase strict comparisons of power

**Formal logic**

```text
∀ (C I B M : 𝒰) (idea : C ⟶ I) (image : B ⟶ M) (acts : C ⟶ B ⟶ B) (responds : I ⟶ M
⟶ M) (gain : B ⟶ B ⟶ Prop) (increase : M ⟶ M ⟶ Prop), (∀ c b, image (acts c b) =
responds (idea c) (image b)) ⟶ (∀ x y, gain x y ⟶ increase (image x) (image y)) ⟶ (∀
z, ¬ increase z z) ⟶ ∀ (c : C) (b : B), (gain b (acts c b) ⟶ increase (image b)
(responds (idea c) (image b))) ∧ (gain (acts c b) b ⟶ increase (responds (idea c)
(image b)) (image b)) ∧ (responds (idea c) (image b) = image b ⟶ ¬ gain b (acts c b)
∧ ¬ gain (acts c b) b)
```

**Back-translation**

Suppose the mental counterpart of each bodily outcome is the response to the idea of its cause, and strict bodily gains transfer to irreflexive mental increases. For each thing and starting state, an increase or decrease in bodily power carries over in the same direction under the idea of that thing. An unchanged mental state excludes either strict bodily change.

**Scope of the reconstruction**

The correspondence of outcomes alone does not order their powers. The second premise supplies that ordering. The model treats helping and hindering only insofar as they appear in these comparisons.

[Lean 4 · p3Transition](../../corpus/chapters/Spinoza.lean#L946)

```lean
theorem p3Transition {C I B M : Type} (idea : C → I) (image : B → M)
    (acts : C → B → B) (responds : I → M → M)
    (gain : B → B → Prop) (increase : M → M → Prop)
    (parallel : ∀ c b, image (acts c b) = responds (idea c) (image b))
    (order : ∀ x y, gain x y → increase (image x) (image y))
    (strict : ∀ z, ¬ increase z z) (c : C) (b : B) :
    (gain b (acts c b) → increase (image b) (responds (idea c) (image b))) ∧
    (gain (acts c b) b → increase (responds (idea c) (image b)) (image b)) ∧
    (responds (idea c) (image b) = image b → ¬ gain b (acts c b) ∧ ¬ gain (acts c b) b)
```

## SPN-086

**Co-affection and the return of an affect**

Benedictus de Spinoza · Ethica · [IIIp14, with IIp18](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20XIV.%20If%20the%20mind%20has%20once%20been%20affected%20by>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-086) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp14](../ETHICA.md#iiip14)

Earlier co-affection supplies a link. Recalling the companion image revives the affect only under the added premise relating recall to renewed affect.

> PROP. XIV. If the mind has once been affected by two emotions at the same time, it will, whenever it is afterwards affected by one of these two, be also affected by the other.

*Conditional inference*

link earlier pairing · trace bodily disposition · recall representation · affect renewed affect

Uses [SPN-063](#spn-063)

Used by [SPN-087](#spn-087)

**Formal logic**

```text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y)
⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z,
trace z ⟶ recall z) ⟶ ∀ (affect : T ⟶ Prop), (∀ z, recall z ⟶ affect z) ⟶ affect y
```

**Back-translation**

Given a cue and an earlier link to another item, suppose cues leave traces, traces spread along links, traces give recall and recall revives affect. The affect associated with the second item recurs.

**Scope of the reconstruction**

Reviving an affect requires a premise in addition to the return of an image.

[Lean 4 · p3Association](../../corpus/chapters/Spinoza.lean#L968)

```lean
theorem p3Association {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z)
    (affect : T → Prop) (renew : ∀ z, recall z → affect z) : affect y
```

## SPN-087

**A neutral cue and an accidental affective cause**

Benedictus de Spinoza · Ethica · [IIIp15, with IIIp14](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20XV.%20Anything%20can%2C%20accidentally%2C%20be%20the%20cause%20of%20pleasure%2C>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-087) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp15](../ETHICA.md#iiip15)

The initial cue can leave power unchanged while recalling an associated affect that changes power. This captures the sense in which the occasion can be accidental.

> PROP. XV. Anything can, accidentally, be the cause of pleasure, pain, or desire.

*Conditional inference*

moves changes power through itself · x neutral cue · y associated affect

Uses [SPN-086](#spn-086)

**Formal logic**

```text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y)
⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z,
trace z ⟶ recall z) ⟶ ∀ (affect : T ⟶ Prop), (∀ z, recall z ⟶ affect z) ⟶ ∀ (moves :
T ⟶ Prop), (¬ moves x) ⟶ (moves y) ⟶ x ≠ y ∧ ¬ moves x ∧ ∃ z, affect z ∧ moves z
```

**Back-translation**

Under the same cue, link, trace, recall and renewal conditions, let the cue itself leave power unchanged while the linked item changes power. The items are distinct, the cue remains neutral and some renewed affect changes power.

**Scope of the reconstruction**

The linked item witnesses the existential conclusion. The theorem stops short of classifying every possible occasion as an accidental cause.

[Lean 4 · p3Accident](../../corpus/chapters/Spinoza.lean#L975)

```lean
theorem p3Accident {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z)
    (affect : T → Prop) (renew : ∀ z, recall z → affect z)
    (moves : T → Prop) (neutral : ¬ moves x) (charged : moves y) :
    x ≠ y ∧ ¬ moves x ∧ ∃ z, affect z ∧ moves z
```

## SPN-088

**Imitation of affects and prior neutrality**

Benedictus de Spinoza · Ethica · [IIIp27, with IIp16–17](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20XXVII.%20By%20the%20very%20fact%20that%20we%20conceive%20a>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-088) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp27](../ETHICA.md#iiip27)

We imagine someone like us, toward whom we previously felt nothing, undergoing a particular affect. Spinoza invokes the two bodies involved in the image to explain why we come to feel an affect like the one imagined.

> PROP. XXVII. By the very fact that we conceive a thing, which is like ourselves, and which we have not regarded with any emotion, to be affected with any emotion, we are ourselves affected with a like emotion (affectus).

*Interpretive model*

b ourselves · x a similar other · j image involving both bodies · prior earlier feeling toward the other · imagines affect pictured in the other · expresses affect expressed in us · felt experienced affect · resembles similarity of affects

Uses [SPN-062](#spn-062)

**Formal logic**

```text
∀ (X J F : 𝒰) (b x : X) (j : J) (fromBody involves : J ⟶ X ⟶ Prop), (fromBody j b ∧
fromBody j x) ⟶ (∀ e y, fromBody e y ⟶ involves e y) ⟶ ∀ (similar : X ⟶ X ⟶ Prop)
(prior : X ⟶ Prop), similar b x ⟶ ¬ prior x ⟶ ∀ (imagines : J ⟶ X ⟶ F ⟶ Prop) (felt
: X ⟶ F ⟶ Prop) (expresses : J ⟶ F ⟶ Prop) (resembles : F ⟶ F ⟶ Prop) (f : F),
imagines j x f ⟶ (∀ e a, involves e b ⟶ involves e x ⟶ similar b x ⟶ ¬ prior x ⟶
imagines e x a ⟶ ∃ g, expresses e g ∧ resembles g a) ⟶ (∀ g, expresses j g ⟶ felt b
g) ⟶ ∃ g, felt b g ∧ resembles g f
```

**Back-translation**

This image arises from our body and another body. Assume every image involves each body from which it arises. The other resembles us, we had no prior feeling toward that person, and this image depicts a particular affect in them. Suppose any image involving both bodies under these conditions expresses in us an affect resembling the one it depicts in the other. If we feel every affect this image expresses, some affect we feel resembles the one imagined.

**Scope of the reconstruction**

The bodily correspondence and the passage from expression to feeling are separate assumptions. The other’s affect need only be imagined. Resemblance leaves open whether the two affects are identical.

[Lean 4 · p3Imitation](../../corpus/chapters/Spinoza.lean#L988)

```lean
theorem p3Imitation {X J F : Type} (b x : X) (j : J)
    (fromBody involves : J → X → Prop) (joint : fromBody j b ∧ fromBody j x)
    (a4 : ∀ e y, fromBody e y → involves e y)
    (similar : X → X → Prop) (prior : X → Prop) (like : similar b x) (neutral : ¬ prior x)
    (imagines : J → X → F → Prop) (felt : X → F → Prop)
    (expresses : J → F → Prop) (resembles : F → F → Prop) (f : F)
    (pictured : imagines j x f)
    (echo : ∀ e a, involves e b → involves e x → similar b x → ¬ prior x →
      imagines e x a → ∃ g, expresses e g ∧ resembles g a)
    (affection : ∀ g, expresses j g → felt b g) :
    ∃ g, felt b g ∧ resembles g f
```

## SPN-089

**Joy in contemplating one's activity**

Benedictus de Spinoza · Ethica · [IIIp58, with IIIp53 and IIp43](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20LVIII.%20Besides%20pleasure%20and%20desire%2C%20which%20are%20passivities%20or>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-089) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp58](../ETHICA.md#iiip58)

Reflection on adequate understanding supplies an instance of active joy once rejoicing in that awareness is granted. The other part of the proposition concerns desire.

> PROP. LVIII. Besides pleasure and desire, which are passivities or passions, there are other emotions derived from pleasure and desire, which are attributable to us in so far as we are active.

*Conditional inference*

again reflexive idea · A adequate · G adequate through this mind · T true · active active consideration · joy transition to greater perfection

Uses [SPN-070](#spn-070)

**Formal logic**

```text
∀ (I : 𝒰) (A G T : I ⟶ Prop) (again : I ⟶ I), (∀ i, A i ⟶ G i) ⟶ (∀ i, G i ⟶ T i) ⟶
(∀ i, G i ⟶ A (again i)) ⟶ ∀ (i : I), (A i) ⟶ ∀ (active joy : I ⟶ Prop), (∀ j, A j ⟶
active j) ⟶ (∀ j, T (again j) ⟶ joy j) ⟶ ∃ j, active j ∧ joy j
```

**Back-translation**

Suppose adequacy leads through God’s idea in this mind to truth and to adequacy of the reflected idea. Given an adequate idea, if adequacy yields activity and truth of the reflected idea brings joy, there is an instance of active joy.

**Scope of the reconstruction**

The proof uses joy in recognizing one’s activity as a premise. The accompanying claim about desire is outside this instance.

[Lean 4 · p3ActiveJoy](../../corpus/chapters/Spinoza.lean#L1003)

```lean
theorem p3ActiveJoy {I : Type} (A G T : I → Prop) (again : I → I)
    (mind : ∀ i, A i → G i) (divine : ∀ i, G i → T i)
    (reflect : ∀ i, G i → A (again i)) (i : I) (a : A i)
    (active joy : I → Prop) (doing : ∀ j, A j → active j)
    (rejoice : ∀ j, T (again j) → joy j) :
    ∃ j, active j ∧ joy j
```

## SPN-090

**Which primary affects can be active**

Benedictus de Spinoza · Ethica · [IIIp59, with IIIp11s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20LIX.%20Among%20all%20the%20emotions%20attributable%20to%20the%20mind>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-090) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IIIp59](../ETHICA.md#iiip59)

The proof appeals to the earlier classification of affects. Sadness involves a decrease in power, which is excluded in the respect in which the mind acts.

> PROP. LIX. Among all the emotions attributable to the mind as active, there are none which cannot be referred to pleasure or desire.

*Conditional inference*

act active in this respect · joy transition to greater perfection · desire appetite with awareness · pain sadness · loss diminished thinking power

**Formal logic**

```text
∀ (F : 𝒰) (act joy desire pain loss : F ⟶ Prop), (∀ x, joy x ∨ desire x ∨ pain x) ⟶
(∀ x, pain x ⟶ loss x) ⟶ (∀ x, act x ⟶ ¬ loss x) ⟶ ∀ x, act x ⟶ joy x ∨ desire x
```

**Back-translation**

If every affect falls under joy, desire or sadness, sadness entails loss of power and activity excludes that loss, every active affect is joy or desire.

**Scope of the reconstruction**

The initial classification supplies the list. The conclusion permits joy and desire to apply together.

[Lean 4 · p3ActiveKinds](../../corpus/chapters/Spinoza.lean#L1011)

```lean
theorem p3ActiveKinds {F : Type} (act joy desire pain loss : F → Prop)
    (kinds : ∀ x, joy x ∨ desire x ∨ pain x)
    (diminish : ∀ x, pain x → loss x)
    (active : ∀ x, act x → ¬ loss x) :
    ∀ x, act x → joy x ∨ desire x
```

## SPN-091

**A stronger thing at each finite step**

Benedictus de Spinoza · Ethica · [IVp3, IVa1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20III.%20The%20force%20whereby%20a%20man%20persists%20in%20existing%20is%20limited%2C%20and>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-091) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp3](../ETHICA.md#ivp3)

The argument repeatedly introduces a more powerful external thing. Iteration gives paths of any finite length. The relation itself needs a reading as greater power to exclude cycles.

> PROP. III. The force whereby a man persists in existing is limited, and is infinitely surpassed by the power of external causes.

*Conditional inference*

R x y means y exceeds x in power · P4Chain a sequence of n successive comparisons

**Formal logic**

```text
∀ (X : 𝒰) (R : X ⟶ X ⟶ Prop), (∀ x, ∃ y, R x y) ⟶ ∀ (x : X) (n : ℕ), ∃ y, P4Chain R
x n y
```

**Back-translation**

If each thing has a successor in the given relation, every starting thing has a path of every prescribed finite length to some endpoint.

**Scope of the reconstruction**

Interpreting a step as an increase in power requires more than existence of a successor. Cyclic relations also pass this test.

[Lean 4 · p4outside](../../corpus/chapters/Spinoza.lean#L1031)

```lean
theorem p4outside {X : Type} (R : X → X → Prop) (next : ∀ x, ∃ y, R x y)
    (x : X) (n : Nat) : ∃ y, P4Chain R x n y
```

## SPN-092

**Bodily opposition and the force of a checking affect**

Benedictus de Spinoza · Ethica · [IVp7 and corollary, IIp12, IIIp5](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20VII.%20An%20emotion%20can%20only%20be%20controlled%20or%20destroyed%20by%20another%20emotion>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-092) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp7](../ETHICA.md#ivp7)

A check on an affect involves a stronger contrary bodily affection. The proof makes the passage back to opposition and strength among affects an explicit hypothesis.

> PROP. VII. An emotion can only be controlled or destroyed by another emotion contrary thereto, and with more power for controlling emotion.

*Conditional inference*

body bodily correlate · S and T bodily opposition and superiority · C checks · O and R corresponding affective relations

Used by [SPN-093](#spn-093)

**Formal logic**

```text
∀ (B F : 𝒰) (body : F ⟶ B) (affect : F ⟶ Prop) (S T : B ⟶ B ⟶ Prop) (C O R : F ⟶ F ⟶
Prop), (∀ i j, C i j ⟶ S (body i) (body j) ∧ T (body i) (body j)) ⟶ (∀ i j, C i j ⟶
affect i) ⟶ (∀ i j, S (body i) (body j) ⟶ O i j) ⟶ (∀ i j, T (body i) (body j) ⟶ R i
j) ⟶ ∀ i j, C i j ⟶ affect i ∧ O i j ∧ R i j
```

**Back-translation**

Suppose checking requires the checking item to be an affect and its bodily correlate to be both opposed and stronger. If bodily opposition and strength carry over to affects, every checking item is an opposed, stronger affect.

**Scope of the reconstruction**

These are necessary conditions on successful checks. How a particular stronger affect would remove another remains open.

[Lean 4 · p4check](../../corpus/chapters/Spinoza.lean#L1041)

```lean
theorem p4check {B F : Type} (body : F → B) (affect : F → Prop)
    (S T : B → B → Prop) (C O R : F → F → Prop)
    (trace : ∀ i j, C i j → S (body i) (body j) ∧ T (body i) (body j))
    (idea : ∀ i j, C i j → affect i)
    (opposite : ∀ i j, S (body i) (body j) → O i j)
    (power : ∀ i j, T (body i) (body j) → R i j) :
    ∀ i j, C i j → affect i ∧ O i j ∧ R i j
```

## SPN-093

**Truth considered apart from affective force**

Benedictus de Spinoza · Ethica · [IVp14, IVp7–8](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XIV.%20A%20true%20knowledge%20of%20good%20and%20evil%20cannot%20check%20any%20emotion>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-093) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp14](../ETHICA.md#ivp14)

The text distinguishes the presence of truth from the force of knowledge considered as an affect. The model expresses the first aspect by withholding affective efficacy from bare truth.

> PROP. XIV. A true knowledge of good and evil cannot check any emotion by virtue of being true, but only in so far as it is considered as an emotion.

*Conditional inference*

k cognition · f target affect · C checks · R stronger · truthAlone only the aspect of truth

Uses [SPN-092](#spn-092)

**Formal logic**

```text
∀ (B F : 𝒰) (body : F ⟶ B) (affect : F ⟶ Prop) (S T : B ⟶ B ⟶ Prop) (C O R : F ⟶ F ⟶
Prop), (∀ i j, C i j ⟶ S (body i) (body j) ∧ T (body i) (body j)) ⟶ (∀ i j, C i j ⟶
affect i) ⟶ (∀ i j, S (body i) (body j) ⟶ O i j) ⟶ (∀ i j, T (body i) (body j) ⟶ R i
j) ⟶ ∀ (truthAlone : F ⟶ Prop), (∀ i, truthAlone i ⟶ ¬ affect i) ⟶ ∀ (k f : F),
(truthAlone k ⟶ ¬ C k f) ∧ (¬ R k f ⟶ ¬ C k f)
```

**Back-translation**

Under these conditions on checking, suppose truth considered alone lacks affective status. For every cognition and target, bare truth cannot check the target, and absence of greater force also precludes checking.

**Scope of the reconstruction**

The predicate for bare truth deliberately excludes the causal force that the same knowledge may have as an affect.

[Lean 4 · p4truth](../../corpus/chapters/Spinoza.lean#L1052)

```lean
theorem p4truth {B F : Type} (body : F → B) (affect : F → Prop)
    (S T : B → B → Prop) (C O R : F → F → Prop)
    (trace : ∀ i j, C i j → S (body i) (body j) ∧ T (body i) (body j))
    (idea : ∀ i j, C i j → affect i)
    (opposite : ∀ i j, S (body i) (body j) → O i j)
    (power : ∀ i j, T (body i) (body j) → R i j)
    (truthAlone : F → Prop) (bare : ∀ i, truthAlone i → ¬ affect i) (k f : F) :
    (truthAlone k → ¬ C k f) ∧ (¬ R k f → ¬ C k f)
```

## SPN-094

**A rational desire can be overpowered**

Benedictus de Spinoza · Ethica · [IVp15, IVp3 and IVp7](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XV.%20Desire%20arising%20from%20the%20knowledge%20of%20good%20and%20bad%20can%20be>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-094) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp15](../ETHICA.md#ivp15)

A stronger opposing desire may arise from external causes. The proof assumes an upper bound on the force of the desire arising from knowledge and an opponent exceeding that bound. It also assumes that a stronger opposing desire checks the weaker one.

> PROP. XV. Desire arising from the knowledge of good and bad can be quenched or checked by many of the other desires arising from the emotions whereby we are assailed.

*Interpretive model*

d desire from knowledge · limit bound on its force · e competing desire · checks effective restraint

**Formal logic**

```text
∀ (F : 𝒰) (intensity : F ⟶ ℕ) (opposes checks : F ⟶ F ⟶ Prop) (limit : ℕ) (d : F),
(intensity d ≤ limit) ⟶ (∃ e, opposes e d ∧ limit < intensity e) ⟶ (∀ i j, opposes i
j ⟶ intensity j < intensity i ⟶ checks i j) ⟶ ∃ e, intensity d < intensity e ∧
checks e d
```

**Back-translation**

Let a desire’s intensity be bounded above, and suppose some opponent exceeds that bound. If every stronger opponent checks what it opposes, some more intense item checks this desire.

**Scope of the reconstruction**

The final implication makes superior opposing force sufficient. It needs an argument beyond the necessary condition of IVp7.

[Lean 4 · p4overcome](../../corpus/chapters/Spinoza.lean#L1064)

```lean
theorem p4overcome {F : Type} (intensity : F → Nat) (opposes checks : F → F → Prop)
    (limit : Nat) (d : F) (own : intensity d ≤ limit)
    (conflict : ∃ e, opposes e d ∧ limit < intensity e)
    (effective : ∀ i j, opposes i j → intensity j < intensity i → checks i j) :
    ∃ e, intensity d < intensity e ∧ checks e d
```

## SPN-095

**Testing the converse of the restraint condition**

Benedictus de Spinoza · Ethica · [IVp7, IVp15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20VII.%20An%20emotion%20can%20only%20be%20controlled%20or%20destroyed%20by%20another%20emotion>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-095) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp7](../ETHICA.md#ivp7)

The numerical example satisfies the necessary condition of opposition and superior force while allowing a stronger opponent that fails to check. It tests the converse needed in the preceding calculation.

> PROP. VII. An emotion can only be controlled or destroyed by another emotion contrary thereto, and with more power for controlling emotion.

*Countermodel*

O opposition · C checks · j < i greater force of i

**Formal logic**

```text
∃ O C : ℕ ⟶ ℕ ⟶ Prop, (∀ i j, C i j ⟶ O i j ∧ j < i) ∧ (∃ i j, C i j) ∧ (∃ i j, O i
j ∧ j < i ∧ ¬ C i j)
```

**Back-translation**

There are opposition and checking relations on numerical strengths such that every check involves a stronger opponent, some check succeeds, and some stronger opponent fails to check.

**Scope of the reconstruction**

This example tests the extra sufficiency premise in SPN-094. Numerical force is an illustrative ordering.

[Lean 4 · p4forceGap](../../corpus/chapters/Spinoza.lean#L1073)

```lean
theorem p4forceGap :
    ∃ O C : Nat → Nat → Prop, (∀ i j, C i j → O i j ∧ j < i) ∧
      (∃ i j, C i j) ∧ (∃ i j, O i j ∧ j < i ∧ ¬ C i j)
```

## SPN-096

**Virtue and an adequate determination**

Benedictus de Spinoza · Ethica · [IVp23, IVd8, IIIp1 and IIIp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXIII.%20Man%2C%20in%20so%20far%20as%20he%20is%20determined%20to%20a%20particular>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-096) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp23](../ETHICA.md#ivp23)

The question concerns acting from virtue in a specified respect. The model restricts its claim to that determination, where action is explained through an adequate idea.

> PROP. XXIII. Man, in so far as he is determined to a particular action because he has inadequate ideas, cannot be absolutely said to act in obedience to virtue; he can only be so described, in so far as he is determined for the action because he understands.

*Conditional inference*

m one determination considered in a single respect · d8 virtue as exercise of one's own power

Uses [SPN-075](#spn-075)

Used by [SPN-097](#spn-097) · [SPN-124](#spn-124)

**Formal logic**

```text
∀ (m : P4Motive), ((m.virtue ↔ m.adequate) ∧ (m.inadequate ⟶ ¬ m.virtue))
```

**Back-translation**

Consider a single determination. Suppose action or passion in this respect requires an adequate or inadequate source. An adequate source yields action, an inadequate one yields passion, and action excludes passion. If virtue consists in acting in this respect, the determination is virtuous exactly when its source is adequate. An inadequate source excludes virtue.

**Scope of the reconstruction**

The motive structure identifies virtue with acting in this respect. The claim concerns the given determination rather than every aspect of the person.

[Lean 4 · p4virtue](../../corpus/chapters/Spinoza.lean#L1096)

```lean
theorem p4virtue (m : P4Motive) :
    (m.virtue ↔ m.adequate) ∧ (m.inadequate → ¬ m.virtue)
```

## SPN-097

**Reason and the pursuit of one's true interest**

Benedictus de Spinoza · Ethica · [IVp24, IVp22c, IIIp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXIV.%20To%20act%20absolutely%20in%20obedience%20to%20virtue%20is%20in%20us%20the>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-097) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp24](../ETHICA.md#ivp24)

Acting through one’s own nature is related to understanding. The proof assumes the connection with pursuing one’s interest and uses it in the forward direction.

> PROP. XXIV. To act absolutely in obedience to virtue is in us the same thing as to act, to live, or to preserve one's being (these three terms are identical in meaning) in accordance with the dictates of reason on the basis of seeking what is useful to one's self.

*Conditional inference*

m determination · reason guidance by understanding · interest pursuit of one's own utility

Uses [SPN-096](#spn-096)

Used by [SPN-101](#spn-101) · [SPN-103](#spn-103)

**Formal logic**

```text
∀ (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue ⟶
interest) ⟶ (m.virtue ↔ reason ∧ interest)
```

**Back-translation**

Under the motive conditions, suppose acting by reason is equivalent to adequacy and virtue entails pursuing one’s interest. An action is virtuous exactly when the agent both acts by reason and pursues their own interest.

**Scope of the reconstruction**

The derivation from reason to virtue uses adequacy. Interest is required as an additional consequence in the other direction.

[Lean 4 · p4reason](../../corpus/chapters/Spinoza.lean#L1102)

```lean
theorem p4reason (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest) :
    m.virtue ↔ reason ∧ interest
```

## SPN-098

**Knowing God as the highest cognitive good**

Benedictus de Spinoza · Ethica · [IVp28, IVp26–27, Ip15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXVIII.%20The%20mind%27s%20highest%20good%20is%20the%20knowledge%20of%20God%2C%20and%20the>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-098) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp28](../ETHICA.md#ivp28)

The text identifies the greatest object of understanding. The rule moving from conceptual dependence to a ranking of cognitive goods is a substantive interpretation.

> PROP. XXVIII. The mind's highest good is the knowledge of God, and the mind's highest virtue is to know God.

*Conditional inference*

m first-part language · key attribute criterion · below compares cognitive value · rank carries dependence to value

Uses [SPN-020](#spn-020)

Used by [SPN-099](#spn-099) · [SPN-114](#spn-114)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (below : X ⟶ X ⟶ Prop),
(m.conceivable m.god) ⟶ (∀ x y, m.conceivable x ⟶ m.through x y ⟶ below x y) ⟶
m.conceivable m.god ∧ ∀ x, m.conceivable x ⟶ below x m.god
```

**Back-translation**

Under the Part I rules and attribute key, assume God is conceivable and every conceivable object ranks in cognitive value at or below whatever it is conceived through. Then God is conceivable and ranks at least as high as every conceivable object.

**Scope of the reconstruction**

The ranking rule bears the move from dependence to value. It does not imply uniqueness of a highest good.

[Lean 4 · p4highest](../../corpus/chapters/Spinoza.lean#L1110)

```lean
theorem p4highest {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (below : X → X → Prop) (knowable : m.conceivable m.god)
    (rank : ∀ x y, m.conceivable x → m.through x y → below x y) :
    m.conceivable m.god ∧ ∀ x, m.conceivable x → below x m.god
```

## SPN-099

**One highest good available to all**

Benedictus de Spinoza · Ethica · [IVp36, IVp28, IIp47](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXXVI.%20The%20highest%20good%20of%20those%20who%20follow%20virtue%20is%20common%20to>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-099) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp36](../ETHICA.md#ivp36)

The argument identifies the supreme good and then appeals to a capacity common to human minds. Shared access is a separate input, and degrees of enjoyment remain open.

> PROP. XXXVI. The highest good of those who follow virtue is common to all, and therefore all can equally rejoice therein.

*Conditional inference*

H persons · below cognitive ordering · canKnow accessibility to each person · common IIp47 premise

Uses [SPN-098](#spn-098)

**Formal logic**

```text
∀ (X A E H : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (below : X ⟶ X ⟶ Prop),
(m.conceivable m.god) ⟶ (∀ x y, m.conceivable x ⟶ m.through x y ⟶ below x y) ⟶ ∀
(canKnow : H ⟶ X ⟶ Prop), (∀ a, canKnow a m.god) ⟶ ∃ x, m.conceivable x ∧ (∀ y,
m.conceivable y ⟶ below y x) ∧ ∀ a, canKnow a x
```

**Back-translation**

Under the Part I rules and attribute key, suppose God is conceivable and everyone can know God. Whenever a conceivable object is conceived through something, it ranks at or below that thing. Then there is one conceivable object everyone can know, and every conceivable object, including that object itself, ranks at or below it.

**Scope of the reconstruction**

One object serves all persons. Common knowability is an input, and the conclusion measures no one’s enjoyment.

[Lean 4 · p4shared](../../corpus/chapters/Spinoza.lean#L1116)

```lean
theorem p4shared {X A E H : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (below : X → X → Prop) (knowable : m.conceivable m.god)
    (rank : ∀ x y, m.conceivable x → m.through x y → below x y)
    (canKnow : H → X → Prop) (common : ∀ a, canKnow a m.god) :
    ∃ x, m.conceivable x ∧ (∀ y, m.conceivable y → below y x) ∧ ∀ a, canKnow a x
```

## SPN-100

**The shared benefit of rational action**

Benedictus de Spinoza · Ethica · [IVp35, IVp19 and IVp31c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXXV.%20In%20so%20far%20only%20as%20men%20live%20in%20obedience%20to%20reason>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-100) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp35](../ETHICA.md#ivp35)

The proof asks how the good judged under reason benefits others. The model explicitly moves from a sound rational judgment to a good helpful to each person.

> PROP. XXXV. In so far only as men live in obedience to reason, do they always necessarily agree in nature.

*Conditional inference*

H persons · D deeds · judges deems good · humanGood good for human nature · helps useful to a person

**Formal logic**

```text
∀ (H D : 𝒰) (reason : H ⟶ Prop) (does : H ⟶ D ⟶ Prop) (judges : H ⟶ D ⟶ Prop)
(humanGood : D ⟶ Prop) (helps : D ⟶ H ⟶ Prop), (∀ a d, reason a ⟶ does a d ⟶ judges
a d) ⟶ (∀ a d, reason a ⟶ judges a d ⟶ humanGood d) ⟶ (∀ d, humanGood d ⟶ ∀ b, helps
d b) ⟶ ∀ a b d, reason a ⟶ does a d ⟶ helps d b
```

**Back-translation**

Assume rational agents judge their own deeds good, their judgments track human good and any human good benefits each person. Every deed of any rational agent then benefits every person.

**Scope of the reconstruction**

The final premise provides the universal distribution of benefit. The result applies only to deeds performed under the assumed guidance of reason.

[Lean 4 · p4agreement](../../corpus/chapters/Spinoza.lean#L1124)

```lean
theorem p4agreement {H D : Type} (reason : H → Prop) (does : H → D → Prop)
    (judges : H → D → Prop) (humanGood : D → Prop) (helps : D → H → Prop)
    (aim : ∀ a d, reason a → does a d → judges a d)
    (sound : ∀ a d, reason a → judges a d → humanGood d)
    (common : ∀ d, humanGood d → ∀ b, helps d b) :
    ∀ a b d, reason a → does a d → helps d b
```

## SPN-101

**Seeking understanding for others**

Benedictus de Spinoza · Ethica · [IVp37, IVp35c1 and IVp26](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXXVII.%20The%20good%20which%20every%20man%2C%20who%20follows%20after%20virtue%2C%20desires%20for>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-101) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp37](../ETHICA.md#ivp37)

Others who live by reason are useful to each person. The model needs a further practical step from recognizing that benefit to wishing that others understand.

> PROP. XXXVII. The good which every man, who follows after virtue, desires for himself he will also desire for other men, and so much the more, in proportion as he has a greater knowledge of God.

*Conditional inference*

H persons · useful benefit of another's rational life · seekReason and seekUnderstanding what one seeks for that person

Uses [SPN-097](#spn-097)

Used by [SPN-103](#spn-103) · [SPN-123](#spn-123)

**Formal logic**

```text
∀ (H : 𝒰) (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue
⟶ interest) ⟶ ∀ (useful seekReason seekUnderstanding : H ⟶ Prop), (∀ b, useful b) ⟶
(∀ b, reason ⟶ useful b ⟶ seekReason b) ⟶ (∀ b, seekReason b ⟶ seekUnderstanding b)
⟶ m.virtue ⟶ ∀ b, seekUnderstanding b
```

**Back-translation**

Under the motive conditions, suppose acting by reason is equivalent to having an adequate source and virtue entails pursuing one’s own interest. Suppose everyone’s living by reason benefits us. When guided by reason, we wish others to live by reason whenever their doing so benefits us. If wishing this for someone leads us to seek understanding for them, virtue leads us to seek understanding for everyone.

**Scope of the reconstruction**

The step from usefulness to what one seeks for another is assumed separately for each person.

[Lean 4 · p4others](../../corpus/chapters/Spinoza.lean#L1132)

```lean
theorem p4others {H : Type} (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest)
    (useful seekReason seekUnderstanding : H → Prop)
    (benefit : ∀ b, useful b) (pursuit : ∀ b, reason → useful b → seekReason b)
    (aim : ∀ b, seekReason b → seekUnderstanding b) :
    m.virtue → ∀ b, seekUnderstanding b
```

## SPN-102

**Common access without mutual concern**

Benedictus de Spinoza · Ethica · [IVp36–37](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXXVI.%20The%20highest%20good%20of%20those%20who%20follow%20virtue%20is%20common%20to>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-102) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp36](../ETHICA.md#ivp36)

Common access to a good is compatible in this example with everyone seeking it only for themselves. The example isolates the work done by the appeal to common usefulness.

> PROP. XXXVI. The highest good of those who follow virtue is common to all, and therefore all can equally rejoice therein.

*Countermodel*

canKnow a g agent a can know g · wantsFor a b agent a wants the good for b

**Formal logic**

```text
∃ canKnow wantsFor : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ a, canKnow a true) ∧ (∀ a, wantsFor a a) ∧ ¬
(∀ a b, wantsFor a b)
```

**Back-translation**

In a two-person example everyone can know one designated object and everyone seeks the good for themselves, while at least one person fails to seek it for someone.

**Scope of the reconstruction**

The model distinguishes universal access from universal concern. The proof’s particular witness restricts concern to oneself, a stronger feature than the conclusion requires.

[Lean 4 · p4shareGap](../../corpus/chapters/Spinoza.lean#L1142)

```lean
theorem p4shareGap :
    ∃ canKnow wantsFor : Bool → Bool → Prop,
      (∀ a, canKnow a true) ∧ (∀ a, wantsFor a a) ∧ ¬ (∀ a b, wantsFor a b)
```

## SPN-103

**Common law without fear as motive**

Benedictus de Spinoza · Ethica · [IVp73, IVp37s2 and IVp63](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20LXXIII.%20The%20man%2C%20who%20is%20guided%20by%20reason%2C%20is%20more%20free%20in>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-103) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp73](../ETHICA.md#ivp73)

The proof links rational pursuit of shared utility to willing common law. Fear is excluded as the motive in that respect. The comparative freedom of civic life needs a further argument.

> PROP. LXXIII. The man, who is guided by reason, is more free in a State, where he lives under a general system of law, than in solitude, where he is independent.

*Conditional inference*

commonLaw seeking life under common law · fear acting from fear · order institutional premise

Uses [SPN-097](#spn-097) · [SPN-101](#spn-101)

**Formal logic**

```text
∀ (H : 𝒰) (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue
⟶ interest) ⟶ ∀ (useful seekReason seekUnderstanding : H ⟶ Prop), (∀ b, useful b) ⟶
(∀ b, reason ⟶ useful b ⟶ seekReason b) ⟶ (∀ b, seekReason b ⟶ seekUnderstanding b)
⟶ ∀ (fear commonLaw : Prop), (fear ⟶ ¬ reason) ⟶ ((∀ b, seekUnderstanding b) ⟶
commonLaw) ⟶ m.virtue ⟶ commonLaw ∧ ¬ fear
```

**Back-translation**

Under the motive and usefulness assumptions leading the virtuous agent to seek everyone’s understanding, suppose fear excludes reason and seeking everyone’s understanding entails wanting common law. Virtue then brings a wish for common law and excludes fear as motive.

**Scope of the reconstruction**

The implication to a common legal order is an institutional premise. No measure of greater freedom occurs here.

[Lean 4 · p4citizen](../../corpus/chapters/Spinoza.lean#L1148)

```lean
theorem p4citizen {H : Type} (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest)
    (useful seekReason seekUnderstanding : H → Prop)
    (benefit : ∀ b, useful b) (pursuit : ∀ b, reason → useful b → seekReason b)
    (aim : ∀ b, seekReason b → seekUnderstanding b)
    (fear commonLaw : Prop) (fearful : fear → ¬ reason)
    (order : (∀ b, seekUnderstanding b) → commonLaw) :
    m.virtue → commonLaw ∧ ¬ fear
```

## SPN-104

**Civil freedom under an additional opportunity criterion**

Benedictus de Spinoza · Ethica · [IVp73](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20LXXIII.%20The%20man%2C%20who%20is%20guided%20by%20reason%2C%20is%20more%20free%20in>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-104) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp73](../ETHICA.md#ivp73)

Preserving every solitary opportunity and adding a cooperative one gives one sufficient interpretation of greater freedom. Spinoza’s proof does not supply a list of opportunities.

> PROP. LXXIII. The man, who is guided by reason, is more free in a State, where he lives under a general system of law, than in solitude, where he is independent.

*Interpretive model*

alone and civic activities within power in solitude and civil association · D activities

**Formal logic**

```text
∀ (D : 𝒰) (alone civic : D ⟶ Prop), (∀ d, alone d ⟶ civic d) ⟶ (∃ d, civic d ∧ ¬
alone d) ⟶ (∀ d, alone d ⟶ civic d) ∧ ¬ (∀ d, civic d ⟶ alone d)
```

**Back-translation**

If every solitary activity remains available in society and at least one civic activity is unavailable alone, all solitary activities are civic possibilities and the reverse inclusion fails.

**Scope of the reconstruction**

Counting opportunities by inclusion is one interpretation of freedom. Preservation of every solitary option is a strong additional requirement.

[Lean 4 · p4civilPower](../../corpus/chapters/Spinoza.lean#L1164)

```lean
theorem p4civilPower {D : Type} (alone civic : D → Prop)
    (preserve : ∀ d, alone d → civic d)
    (cooperate : ∃ d, civic d ∧ ¬ alone d) :
    (∀ d, alone d → civic d) ∧ ¬ (∀ d, civic d → alone d)
```

## SPN-105

**What clarity excludes in a given determination**

Benedictus de Spinoza · Ethica · [Vp3, IIp21s, IIIp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20III.%20An%20emotion%2C%20which%20is%20a%20passion%2C%20ceases%20to%20be%20a%20passion>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-105) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp3](../ETHICA.md#vp3)

Spinoza invokes the relation of an idea to the idea of that idea. The premise identify assigns adequacy to the same mental determination whose passivity is at issue.

> PROP. III. An emotion, which is a passion, ceases to be a passion, as soon as we form a clear and distinct idea thereof.

*Conditional inference*

m determination · clear clear and distinct idea of this affect · identify same mental aspect

Uses [SPN-075](#spn-075)

Used by [SPN-106](#spn-106)

**Formal logic**

```text
∀ (m : P4Motive) (clear : Prop), (clear ⟶ m.adequate) ⟶ clear ⟶ m.acting ∧ ¬
m.passive
```

**Back-translation**

For each determination under the motive conditions, if clarity gives adequacy, clarity yields action and excludes passion.

**Scope of the reconstruction**

The inference is local to the respect in which clear understanding is present. Recording the prior passion and the instant of change would require an additional time index.

[Lean 4 · p5clear](../../corpus/chapters/Spinoza.lean#L1172)

```lean
theorem p5clear (m : P4Motive) (clear : Prop) (identify : clear → m.adequate) :
    clear → m.acting ∧ ¬ m.passive
```

## SPN-106

**Some understanding of each affect**

Benedictus de Spinoza · Ethica · [Vp4c and scholium, Vp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=Hence%20it%20follows%20that%20there%20is%20no%20emotion%2C%20whereof%20we%20cannot%20form%20some%20clear%20and%20distinct%20conception.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-106) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp4](../ETHICA.md#vp4)

Spinoza first appeals to what is common in bodily affections. The corollary then asks what clear conception we can form of each affect. Applying Vp3 to that aspect keeps the conclusion within the same possible circumstance.

> Hence it follows that there is no emotion, whereof we cannot form some clear and distinct conception.

*Interpretive model*

f affect · d aspect · w circumstance · possible admissibility for that affect · clear understood clearly in that circumstance · m motive for the aspect there

Uses [SPN-105](#spn-105)

**Formal logic**

```text
∀ (F D W : 𝒰) (aspect : F ⟶ D ⟶ Prop) (possible : F ⟶ W ⟶ Prop) (m : D ⟶ W ⟶
P4Motive) (clear : D ⟶ W ⟶ Prop), (∀ f, ∃ d w, aspect f d ∧ possible f w ∧ clear d
w) ⟶ (∀ d w, clear d w ⟶ (m d w).adequate) ⟶ ∀ f, ∃ d w, aspect f d ∧ possible f w ∧
¬ (m d w).passive
```

**Back-translation**

Suppose that for each affect there is an admissible circumstance in which some aspect of that affect is clearly and distinctly understood. In each aspect and circumstance, such understanding entails adequacy, adequacy entails activity, and activity excludes passivity. Then for each affect some aspect is free of passivity in a circumstance admissible for that affect.

**Scope of the reconstruction**

The chosen aspect and circumstance may vary with the affect. This preserves the possibility of clear conception without assuming that everyone has already attained it.

[Lean 4 · p5aspects](../../corpus/chapters/Spinoza.lean#L1182)

```lean
theorem p5aspects {F D W : Type} (aspect : F → D → Prop) (possible : F → W → Prop)
    (m : D → W → P4Motive) (clear : D → W → Prop)
    (someClear : ∀ f, ∃ d w, aspect f d ∧ possible f w ∧ clear d w)
    (identify : ∀ d w, clear d w → (m d w).adequate) :
    ∀ f, ∃ d w, aspect f d ∧ possible f w ∧ ¬ (m d w).passive
```

## SPN-107

**Partial understanding and a residual passion**

Benedictus de Spinoza · Ethica · [Vp4s, Vp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20IV.%20There%20is%20no%20modification%20of%20the%20body%2C%20whereof%20we%20cannot%20form>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-107) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp4](../ETHICA.md#vp4)

A clear aspect can coexist with a remaining passion in another respect. This example checks the scope of the claim about some understanding of each affect.

> PROP. IV. There is no modification of the body, whereof we cannot form some clear and distinct conception.

*Countermodel*

f affect · d aspect · clear and passive indexed by both

**Formal logic**

```text
∃ clear passive : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ f, ∃ d, clear f d) ∧ (∀ f d, clear f d ⟶ ¬
passive f d) ∧ (∀ f, ∃ d, passive f d)
```

**Back-translation**

On two affects with two aspects there can be a clear aspect of each and no passivity in any clear aspect, while each affect also retains a passive aspect.

**Scope of the reconstruction**

The two indices keep clarity in one respect from ruling out remaining passivity in another.

[Lean 4 · p5partial](../../corpus/chapters/Spinoza.lean#L1191)

```lean
theorem p5partial :
    ∃ clear passive : Bool → Bool → Prop, (∀ f, ∃ d, clear f d) ∧
      (∀ f d, clear f d → ¬ passive f d) ∧ (∀ f, ∃ d, passive f d)
```

## SPN-108

**Referring images to the idea of God**

Benedictus de Spinoza · Ethica · [Vp14, Vp4 and Ip15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XIV.%20The%20mind%20can%20bring%20it%20about%2C%20that%20all%20bodily%20modifications%20or>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-108) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp14](../ETHICA.md#vp14)

Proposition 4 supplies an intelligible aspect of each affection. The model then needs a rule carrying dependence in conception into the ability to refer an image to God.

> PROP. XIV. The mind can bring it about, that all bodily modifications or images of things may be referred to the idea of God.

*Conditional inference*

image bodily image · access conceivability · canRefer possible cognitive reference · refer bridge from dependence

Uses [SPN-020](#spn-020)

Used by [SPN-109](#spn-109)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (image : X ⟶ Prop)
(canRefer : X ⟶ X ⟶ Prop), (∀ x, image x ⟶ m.conceivable x) ⟶ (∀ x y, image x ⟶
m.through x y ⟶ canRefer x y) ⟶ ∀ x, image x ⟶ canRefer x m.god
```

**Back-translation**

Given the Part I rules and key, suppose each image is conceivable and can be referred to whatever it is conceived through. Then every image can be referred to God.

**Scope of the reconstruction**

The ability to make the reference requires its own premise. Actual accompanying thought of God is left open.

[Lean 4 · p5towards](../../corpus/chapters/Spinoza.lean#L1197)

```lean
theorem p5towards {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (image : X → Prop) (canRefer : X → X → Prop)
    (access : ∀ x, image x → m.conceivable x)
    (refer : ∀ x y, image x → m.through x y → canRefer x y) :
    ∀ x, image x → canRefer x m.god
```

## SPN-109

**Self-understanding and love toward God**

Benedictus de Spinoza · Ethica · [Vp15, Vp14, IIIp53 and III Definitions of the Affects 6](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XV.%20He%20who%20clearly%20and%20distinctly%20understands%20himself%20and%20his%20emotions%20loves>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-109) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp15](../ETHICA.md#vp15)

Vp15 qualifies the understanding of oneself and one's affects as clear and distinct. Its proof invokes IIIp53 for the joy and Vp14 for the accompanying idea of God. Vp14 states what the mind can bring under the idea of God.

> PROP. XV. He who clearly and distinctly understands himself and his emotions loves God, and so much the more in proportion as he more understands himself and his emotions.

*Conditional inference*

self understanding oneself and one's affects clearly and distinctly · joy joy · cause accompanying idea of God as cause · occasion premise linking possible reference to that accompanying idea

Uses [SPN-108](#spn-108)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (image : X ⟶ Prop)
(canRefer : X ⟶ X ⟶ Prop), (∀ x, image x ⟶ m.conceivable x) ⟶ (∀ x y, image x ⟶
m.through x y ⟶ canRefer x y) ⟶ ∀ (self joy cause love : Prop), (self ⟶ joy) ⟶ (self
⟶ ∃ x, image x ∧ (canRefer x m.god ⟶ cause)) ⟶ (love ↔ joy ∧ cause) ⟶ self ⟶ love
```

**Back-translation**

Assume the Part I rules and the key condition on attributes. Each image can be conceived and can be related to whatever it is conceived through. Suppose that clearly and distinctly understanding oneself and one's affects brings joy and yields an image for which the possibility of relating it to God supplies the accompanying idea of God as cause. If love of God amounts to joy accompanied by this idea, then such understanding entails love of God.

**Scope of the reconstruction**

The premise about an occasion connects possible reference with actual awareness of the cause. Degrees of love are outside the formula.

[Lean 4 · p5self](../../corpus/chapters/Spinoza.lean#L1204)

```lean
theorem p5self {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (image : X → Prop) (canRefer : X → X → Prop)
    (access : ∀ x, image x → m.conceivable x)
    (refer : ∀ x y, image x → m.through x y → canRefer x y)
    (self joy cause love : Prop) (delight : self → joy)
    (occasion : self → ∃ x, image x ∧ (canRefer x m.god → cause))
    (loveDef : love ↔ joy ∧ cause) : self → love
```

## SPN-110

**No love or hatred requiring a transition**

Benedictus de Spinoza · Ethica · [Vp17c, Ip20c2 and III Definitions of the Affects 2–3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=Strictly%20speaking%2C%20God%20does%20not%20love%20or%20hate%20anyone.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-110) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp17](../ETHICA.md#vp17)

A transition to greater or lesser perfection is excluded for God. The corollary applies to love and hatred understood through such transitions.

> Strictly speaking, God does not love or hate anyone.

*Conditional inference*

rise and fall change in perfection · joy and pain transitional affects · ordinaryLove and ordinaryHate their corresponding attitudes

Used by [SPN-119](#spn-119)

**Formal logic**

```text
∀ (rise fall joy pain ordinaryLove ordinaryHate : Prop), (¬ (rise ∨ fall)) ⟶ (joy ⟶
rise) ⟶ (pain ⟶ fall) ⟶ (ordinaryLove ⟶ joy) ⟶ (ordinaryHate ⟶ pain) ⟶ ¬
ordinaryLove ∧ ¬ ordinaryHate
```

**Back-translation**

Suppose neither increase nor decrease in perfection occurs, joy requires increase and pain requires decrease. If ordinary love requires joy and ordinary hatred requires pain, neither attitude occurs.

**Scope of the reconstruction**

These implications exclude forms of love and hatred defined through change in perfection. Intellectual love has a different condition.

[Lean 4 · p5transition](../../corpus/chapters/Spinoza.lean#L1215)

```lean
theorem p5transition (rise fall joy pain ordinaryLove ordinaryHate : Prop)
    (fixed : ¬ (rise ∨ fall)) (joyDef : joy → rise) (painDef : pain → fall)
    (loving : ordinaryLove → joy) (hating : ordinaryHate → pain) :
    ¬ ordinaryLove ∧ ¬ ordinaryHate
```

## SPN-111

**Imagination and memory depend on bodily duration**

Benedictus de Spinoza · Ethica · [Vp21, IIp17s and IIp18s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXI.%20The%20mind%20can%20only%20imagine%20anything%2C%20or%20remember%20what%20is%20past>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-111) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp21](../ETHICA.md#vp21)

The mind conceives bodily affections as actual only while its own body endures. Spinoza uses this restriction for imagination, then for recollection through the connection of images.

> PROP. XXI. The mind can only imagine anything, or remember what is past, while the body endures.

*Conditional inference*

T times · images actual imagination · remembers expressed by recalls · body endurance at a time

Used by [SPN-113](#spn-113)

**Formal logic**

```text
∀ (T : 𝒰) (body images recalls : T ⟶ Prop), (∀ t, images t ⟶ body t) ⟶ (∀ t, recalls
t ⟶ images t) ⟶ ∀ t, ¬ body t ⟶ ¬ images t ∧ ¬ recalls t
```

**Back-translation**

Suppose imagination requires bodily duration and recollection requires imagination at the same time. At every time outside bodily duration there is neither imagination nor recollection.

**Scope of the reconstruction**

This temporal result addresses the two operations of Vp21. It leaves the eternal aspect of mind untouched.

[Lean 4 · p5memory](../../corpus/chapters/Spinoza.lean#L1222)

```lean
theorem p5memory {T : Type} (body images recalls : T → Prop)
    (present : ∀ t, images t → body t) (trace : ∀ t, recalls t → images t) :
    ∀ t, ¬ body t → ¬ images t ∧ ¬ recalls t
```

## SPN-112

**An eternal aspect of mind**

Benedictus de Spinoza · Ethica · [Vp23, Vp22 and IIp13](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXIII.%20The%20human%20mind%20cannot%20be%20absolutely%20destroyed%20with%20the%20body%2C%20but>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-112) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp23](../ETHICA.md#vp23)

In Vp22 an idea in God expresses the essence of this body under a form of eternity. The proof of Vp23 appeals to IIp13 to relate that idea to the essence of this mind. It then returns to the eternal necessity with which the idea is conceived through the essence of God.

> PROP. XXIII. The human mind cannot be absolutely destroyed with the body, but there remains of it something which is eternal.

*Conditional inference*

I ideas · expresses expresses bodily essence · necessary conceived through eternal necessity · inMind pertains to mental essence

Used by [SPN-113](#spn-113)

**Formal logic**

```text
∀ (I : 𝒰) (expresses inMind necessary eternal : I ⟶ Prop), (∃ i, expresses i ∧
necessary i) ⟶ (∀ i, expresses i ⟶ inMind i) ⟶ (∀ i, necessary i ⟶ eternal i) ⟶ ∃ i,
inMind i ∧ eternal i
```

**Back-translation**

Suppose some idea conceived with eternal necessity expresses the essence of this body. Every idea expressing that essence belongs to the essence of this mind, and every idea so conceived is eternal. Then at least one idea belonging to the essence of this mind is eternal.

**Scope of the reconstruction**

The two general implications are premises. Spinoza applies the reasoning to this particular idea. Duration measured by time enters separately in the proof.

[Lean 4 · p5remains](../../corpus/chapters/Spinoza.lean#L1227)

```lean
theorem p5remains {I : Type} (expresses inMind necessary eternal : I → Prop)
    (concept : ∃ i, expresses i ∧ necessary i)
    (belongs : ∀ i, expresses i → inMind i)
    (timeless : ∀ i, necessary i → eternal i) :
    ∃ i, inMind i ∧ eternal i
```

## SPN-113

**Eternity distinguished from persistence of memory**

Benedictus de Spinoza · Ethica · [Vp23s, Vp21 and Vp34s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=Yet%20it%20is%20not%20possible%20that%20we%20should%20remember%20that%20we%20existed%20before%20our%20body%2C%20for%20our%20body%20can%20bear%20no%20trace%20of%20such%20existence%2C%20neither%20can%20eternity%20be%20defined%20in%20terms%20of%20time%2C%20or%20have%20any%20relation%20to%20time.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-113) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp23](../ETHICA.md#vp23)

The scholium explains why recollection does not reach beyond bodily duration. Different domains for what is eternal and for times of recall keep the two claims independent.

> Yet it is not possible that we should remember that we existed before our body, for our body can bear no trace of such existence, neither can eternity be defined in terms of time, or have any relation to time.

*Conditional inference*

I ideas · T times · expresses expresses bodily essence · inMind pertains to the essence of this mind · necessary conceived with eternal necessity · eternal eternal aspect · body body endures at t · images imagination at t · recalls recollection at t

Uses [SPN-111](#spn-111) · [SPN-112](#spn-112)

**Formal logic**

```text
∀ (I T : 𝒰) (expresses inMind necessary eternal : I ⟶ Prop), (∃ i, expresses i ∧
necessary i) ⟶ (∀ i, expresses i ⟶ inMind i) ⟶ (∀ i, necessary i ⟶ eternal i) ⟶ ∀
(body images recalls : T ⟶ Prop), (∀ t, images t ⟶ body t) ⟶ (∀ t, recalls t ⟶
images t) ⟶ (∃ i, inMind i ∧ eternal i) ∧ (∀ t, ¬ body t ⟶ ¬ recalls t)
```

**Back-translation**

Suppose some idea conceived with eternal necessity expresses the essence of this body. Every idea expressing that essence belongs to the essence of this mind, and every idea so conceived is eternal. At each time, recollection requires imagination and imagination requires the body to endure then. At least one idea belonging to the essence of this mind is eternal, and there is no recollection at any time outside bodily duration.

**Scope of the reconstruction**

The existential claim concerns ideas. The universal claim concerns times and uses just the recollection clause of Vp21.

[Lean 4 · p5duration](../../corpus/chapters/Spinoza.lean#L1235)

```lean
theorem p5duration {I T : Type} (expresses inMind necessary eternal : I → Prop)
    (concept : ∃ i, expresses i ∧ necessary i)
    (belongs : ∀ i, expresses i → inMind i)
    (timeless : ∀ i, necessary i → eternal i)
    (body images recalls : T → Prop)
    (present : ∀ t, images t → body t) (trace : ∀ t, recalls t → images t) :
    (∃ i, inMind i ∧ eternal i) ∧ (∀ t, ¬ body t → ¬ recalls t)
```

## SPN-114

**Intuition and the highest object**

Benedictus de Spinoza · Ethica · [Vp25, Vp24, IVp28 and IIp40s2](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXV.%20The%20highest%20endeavour%20of%20the%20mind%2C%20and%20the%20highest%20virtue%20is>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-114) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp25](../ETHICA.md#vp25)

Intuitive knowledge proceeds from attributes to the essences of things. The model assumes that this exercise reaches God and applies the earlier ranking of objects of understanding.

> PROP. XXV. The highest endeavour of the mind, and the highest virtue is to understand things by the third kind of knowledge.

*Conditional inference*

p path from dependence to a ranking of cognitive ends · third intuitive knowledge · reached end attained

Uses [SPN-098](#spn-098)

Used by [SPN-115](#spn-115)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.reached m.god ∧ ∀ y,
m.conceivable y ⟶ p.below y m.god
```

**Back-translation**

Assume the Part I rules and the attribute key. Suppose God is conceivable and each conceivable object ranks in cognitive value at or below whatever it is conceived through. Assume that knowledge of the third kind reaches God. Whenever there is such knowledge, it reaches God and every conceivable object ranks at or below God.

**Scope of the reconstruction**

The path assumes that this knowledge reaches God. Its ranking of objects leaves open the comparison of different activities of mind.

[Lean 4 · p5third](../../corpus/chapters/Spinoza.lean#L1265)

```lean
theorem p5third {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.reached m.god ∧ ∀ y, m.conceivable y → p.below y m.god
```

## SPN-115

**Acquiescence in the exercise of understanding**

Benedictus de Spinoza · Ethica · [Vp27, Vp25 and III Definitions of the Affects 25](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXVII.%20From%20this%20third%20kind%20of%20knowledge%20arises%20the%20highest%20possible%20mental>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-115) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp27](../ETHICA.md#vp27)

The mind contemplates its own power in exercising its highest virtue. The proof gives the joy and awareness used in the account of contentment. It does not compare every degree of joy.

> PROP. XXVII. From this third kind of knowledge arises the highest possible mental acquiescence.

*Conditional inference*

p.peak pleasure at attaining a highest end · p.aware idea of one's own power

Uses [SPN-114](#spn-114)

Used by [SPN-117](#spn-117)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.joy ∧ p.aware
```

**Back-translation**

Assume the Part I rules and the attribute key. God is conceivable. Each conceivable object ranks at or below whatever it is conceived through. Knowledge of the third kind reaches God and brings awareness of one’s own power. Reaching an object that ranks at least as high as every conceivable object brings joy. Knowledge of the third kind therefore brings both joy and awareness of one’s power.

**Scope of the reconstruction**

Joy at attaining a highest object and awareness of one’s own power are premises. The comparison of degrees of contentment remains open.

[Lean 4 · p5joy](../../corpus/chapters/Spinoza.lean#L1269)

```lean
theorem p5joy {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.joy ∧ p.aware
```

## SPN-116

**Sources of the desire for intuitive knowledge**

Benedictus de Spinoza · Ethica · [Vp28, IIp40s2](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=must%20follow%20from%20adequate%20ideas%2C%20or%20ideas%20of%20the%20second%20and%20third%20kind%20of%20knowledge>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-116) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp28](../ETHICA.md#vp28)

The demonstration allows adequate ideas of either the second or the third kind. The formal proof keeps both and specifies when excluding an already intuitive source leaves the second kind.

> must follow from adequate ideas, or ideas of the second and third kind of knowledge

*Conditional inference*

I candidate origins · first, second, third kinds of knowledge · leads source of the desire for intuitive knowledge

**Formal logic**

```text
∀ (I : 𝒰) (first second third adequate leads : I ⟶ Prop), (∀ i, adequate i ⟶ second
i ∨ third i) ⟶ (∀ i, first i ⟶ ¬ adequate i) ⟶ (∀ i, leads i ⟶ adequate i) ⟶ ∀ i,
leads i ⟶ ¬ first i ∧ (second i ∨ third i) ∧ (¬ third i ⟶ second i)
```

**Back-translation**

Suppose adequate ideas belong to the second or third kind, the first kind excludes adequacy and every source of the desire for intuition is adequate. Any such source is outside the first kind and belongs to the second or third. Excluding the third leaves the second.

**Scope of the reconstruction**

The demonstration admits an intuitive source. Isolating the second kind for an initial desire needs an additional exclusion, and the proof does not make every rational idea generate desire.

[Lean 4 · p5origin](../../corpus/chapters/Spinoza.lean#L1278)

```lean
theorem p5origin {I : Type} (first second third adequate leads : I → Prop)
    (higher : ∀ i, adequate i → second i ∨ third i)
    (confused : ∀ i, first i → ¬ adequate i) (requires : ∀ i, leads i → adequate i) :
    ∀ i, leads i → ¬ first i ∧ (second i ∨ third i) ∧ (¬ third i → second i)
```

## SPN-117

**Delight accompanied by the idea of an eternal cause**

Benedictus de Spinoza · Ethica · [Vp32 and corollary, Vp27 and Vp30](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=From%20the%20third%20kind%20of%20knowledge%20necessarily%20arises%20the%20intellectual%20love%20of%20God.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-117) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp32](../ETHICA.md#vp32)

The move from self-awareness to the idea of God as eternal cause is supplied separately. The proof then applies the definition of intellectual love.

> From the third kind of knowledge necessarily arises the intellectual love of God.

*Conditional inference*

p.aware self-awareness · p.reflect reference to God as eternal cause · p.intellectual intellectual love

Uses [SPN-115](#spn-115)

Used by [SPN-118](#spn-118) · [SPN-120](#spn-120) · [SPN-124](#spn-124)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.intellectual ∧
p.eternalCause
```

**Back-translation**

Assume the Part I rules and the attribute key. God is conceivable. Each conceivable object ranks at or below whatever it is conceived through. Knowledge of the third kind reaches God and brings awareness of one’s own power. Reaching an object that ranks at least as high as every conceivable object brings joy. In knowledge of the third kind, awareness of one’s power brings the idea of God as eternal cause. Intellectual love means joy accompanied by that idea. Knowledge of the third kind then yields both intellectual love and the idea of God as eternal cause.

**Scope of the reconstruction**

The inference assumes that awareness under intuitive knowledge supplies this idea of the cause. The definition of love then applies to the resulting joy.

[Lean 4 · p5intellectual](../../corpus/chapters/Spinoza.lean#L1287)

```lean
theorem p5intellectual {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.intellectual ∧ p.eternalCause
```

## SPN-118

**Eternity along a necessary dependence**

Benedictus de Spinoza · Ethica · [Vp33, Vp31 and Ia3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXIII.%20The%20intellectual%20love%20of%20God%2C%20which%20arises%20from%20the%20third%20kind>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-118) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp33](../ETHICA.md#vp33)

The argument begins with the eternity of knowledge of the third kind. Extending eternity to the love arising from it requires the premise about necessary production.

> PROP. XXXIII. The intellectual love of God, which arises from the third kind of knowledge, is eternal.

*Conditional inference*

D bearers · knowing and loving exercises · followsFrom necessary production · eternal outside temporal duration

Uses [SPN-117](#spn-117)

**Formal logic**

```text
∀ (X A E D : 𝒰) (m : P1Lang X A E) (p : P5Path m) (eternal : D ⟶ Prop) (followsFrom
: D ⟶ D ⟶ Prop) (knowing loving : D), (eternal knowing) ⟶ (p.third ⟶ p.intellectual
⟶ followsFrom loving knowing) ⟶ (∀ f g, followsFrom f g ⟶ eternal g ⟶ eternal f) ⟶
p.third ⟶ p.intellectual ∧ eternal loving
```

**Back-translation**

Given that path, suppose the knowing is eternal, the loving follows from the knowing under third-kind knowledge and intellectual love, and eternity passes to what so follows. Third-kind knowledge then implies intellectual love and the eternity of this loving.

**Scope of the reconstruction**

The rule of transfer applies to the stipulated relation of necessary production. It assumes the eternity of the source.

[Lean 4 · p5ever](../../corpus/chapters/Spinoza.lean#L1296)

```lean
theorem p5ever {X A E D : Type} {m : P1Lang X A E} (p : P5Path m)
    (eternal : D → Prop) (followsFrom : D → D → Prop) (knowing loving : D)
    (source : eternal knowing)
    (genesis : p.third → p.intellectual → followsFrom loving knowing)
    (transfer : ∀ f g, followsFrom f g → eternal g → eternal f) :
    p.third → p.intellectual ∧ eternal loving
```

## SPN-119

**Divine self-love without an increase in perfection**

Benedictus de Spinoza · Ethica · [Vp35, Vp33s and Vp17c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXV.%20God%20loves%20himself%20with%20an%20infinite%20intellectual%20love.%20Proof.%E2%80%94God%20is%20absolutely>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-119) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp35](../ETHICA.md#vp35)

Divine self-love accompanies perfection with the idea of its cause. The proof separates this account from the transition required by ordinary affection. Its infinity is outside the formula.

> PROP. XXXV. God loves himself with an infinite intellectual love.

*Conditional inference*

full infinite perfection possessed · reflexive idea of self as cause · intellectual non-transitional love

Uses [SPN-110](#spn-110)

**Formal logic**

```text
∀ (rise fall joy pain affection hatred : Prop), (¬ (rise ∨ fall)) ⟶ (joy ⟶ rise) ⟶
(pain ⟶ fall) ⟶ (affection ⟶ joy) ⟶ (hatred ⟶ pain) ⟶ ∀ (full reflexive intellectual
: Prop), (full) ⟶ (reflexive) ⟶ (intellectual ↔ full ∧ reflexive) ⟶ intellectual ∧ ¬
affection ∧ ¬ hatred
```

**Back-translation**

Suppose perfection cannot rise or fall, joy and pain require the respective transitions, and ordinary love and hatred depend on these affects. Given full perfection, the idea of oneself as cause and their conjunction as the criterion of intellectual love, intellectual love holds and ordinary love and hatred are excluded.

**Scope of the reconstruction**

The model treats perfection and reflexive awareness as given. It has no separate measure of the infinity attributed to divine love.

[Lean 4 · p5selfLove](../../corpus/chapters/Spinoza.lean#L1306)

```lean
theorem p5selfLove (rise fall joy pain affection hatred : Prop)
    (fixed : ¬ (rise ∨ fall)) (joyDef : joy → rise) (painDef : pain → fall)
    (loving : affection → joy) (hating : hatred → pain)
    (full reflexive intellectual : Prop) (perfection : full)
    (cause : reflexive) (idea : intellectual ↔ full ∧ reflexive) :
    intellectual ∧ ¬ affection ∧ ¬ hatred
```

## SPN-120

**The mind's love as divine self-love under a restriction**

Benedictus de Spinoza · Ethica · [Vp36, Vp32c, Ip25c and IIp11c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXVI.%20The%20intellectual%20love%20of%20the%20mind%20towards%20God%20is%20that%20very>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-120) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp36](../ETHICA.md#vp36)

The qualification concerning God insofar as expressed through the human mind is represented by restriction. The model makes explicit how this yields a part of divine self-love.

> PROP. XXXVI. The intellectual love of the mind towards God is that very love of God whereby God loves himself, not in so far as he is infinite, but in so far as he can be explained through the essence of the human mind regarded under the form of eternity; in other words, the intellectual love of the mind towards God is part of the infinite love wherewith God loves himself.

*Conditional inference*

D acts of love · throughMind the same act explained through the human mind · partOf participation

Uses [SPN-117](#spn-117)

**Formal logic**

```text
∀ (X A E D : 𝒰) (m : P1Lang X A E) (p : P5Path m) (human whole : D) (throughMind : D
⟶ D) (partOf : D ⟶ D ⟶ Prop), (p.intellectual ⟶ p.eternalCause ⟶ human = throughMind
whole) ⟶ (∀ d, partOf (throughMind d) d) ⟶ p.third ⟶ human = throughMind whole ∧
partOf human whole
```

**Back-translation**

Under the path assumptions, suppose intellectual love with awareness of God as eternal cause identifies human love with divine love expressed through the mind. If every such expression is part of its whole, intuitive knowledge yields that identification and participation.

**Scope of the reconstruction**

The interpretation of the qualification concerning this mind enters through a restriction function. The part relation need not be proper.

[Lean 4 · p5part](../../corpus/chapters/Spinoza.lean#L1315)

```lean
theorem p5part {X A E D : Type} {m : P1Lang X A E} (p : P5Path m)
    (human whole : D) (throughMind : D → D) (partOf : D → D → Prop)
    (expression : p.intellectual → p.eternalCause → human = throughMind whole)
    (restriction : ∀ d, partOf (throughMind d) d) :
    p.third → human = throughMind whole ∧ partOf human whole
```

## SPN-121

**Restriction need not be identity with the whole**

Benedictus de Spinoza · Ethica · [Vp36](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXVI.%20The%20intellectual%20love%20of%20the%20mind%20towards%20God%20is%20that%20very>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-121) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp36](../ETHICA.md#vp36)

Restriction can yield a proper part. An example tests whether identity with a restricted expression alone identifies the human act with the unrestricted whole.

> PROP. XXXVI. The intellectual love of the mind towards God is that very love of God whereby God loves himself, not in so far as he is infinite, but in so far as he can be explained through the essence of the human mind regarded under the form of eternity; in other words, the intellectual love of the mind towards God is part of the infinite love wherewith God loves himself.

*Countermodel*

throughMind restriction · partOf participation · h restricted act · g unrestricted act

**Formal logic**

```text
∃ throughMind : 𝔹 ⟶ 𝔹, ∃ partOf : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ x, partOf (throughMind x) x) ∧ ∃
h g, h = throughMind g ∧ partOf h g ∧ h ≠ g
```

**Back-translation**

On a two-item domain there can be a restriction whose value is always part of the original, with some restricted act identical to that value and distinct from the whole of which it is part.

**Scope of the reconstruction**

The sample allows a proper part. It does not require every restriction to change its object.

[Lean 4 · p5wholeGap](../../corpus/chapters/Spinoza.lean#L1325)

```lean
theorem p5wholeGap :
    ∃ throughMind : Bool → Bool, ∃ partOf : Bool → Bool → Prop,
      (∀ x, partOf (throughMind x) x) ∧
      ∃ h g, h = throughMind g ∧ partOf h g ∧ h ≠ g
```

## SPN-122

**Understanding, vulnerability and fear of death**

Benedictus de Spinoza · Ethica · [Vp38, Vp37, Vp29 and Vp23](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXVIII.%20In%20proportion%20as%20the%20mind%20understands%20more%20things%20by%20the%20second>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-122) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp38](../ETHICA.md#vp38)

A larger share of the mind remains untouched by harmful affects. Passing from this comparison to fear of death uses a further ordering premise motivated by the scholium.

> PROP. XXXVIII. In proportion as the mind understands more things by the second and third kind of knowledge, it is less subject to those emotions which are evil, and stands in less fear of death.

*Interpretive model*

D states · knows second and third knowledge · persists eternal share · exposed vulnerability · afraid fear of death

**Formal logic**

```text
∀ (D : 𝒰) (knows persists exposed afraid : D ⟶ ℕ), (∀ a b, knows a < knows b ⟶
persists a < persists b) ⟶ (∀ a b, persists a < persists b ⟶ exposed b < exposed a)
⟶ (∀ a b, exposed b < exposed a ⟶ afraid b < afraid a) ⟶ ∀ a b, knows a < knows b ⟶
exposed b < exposed a ∧ afraid b < afraid a
```

**Back-translation**

If greater knowledge brings a larger enduring share, that share reduces exposure and lower exposure reduces fear, then every increase in knowledge yields lower exposure and less fear.

**Scope of the reconstruction**

These are strict comparisons of numerical ranks. The separate premise connecting vulnerability and fear does essential work.

[Lean 4 · p5exposure](../../corpus/chapters/Spinoza.lean#L1332)

```lean
theorem p5exposure {D : Type} (knows persists exposed afraid : D → Nat)
    (growth : ∀ a b, knows a < knows b → persists a < persists b)
    (shelter : ∀ a b, persists a < persists b → exposed b < exposed a)
    (fear : ∀ a b, exposed b < exposed a → afraid b < afraid a) :
    ∀ a b, knows a < knows b → exposed b < exposed a ∧ afraid b < afraid a
```

## SPN-123

**A practical conclusion without knowledge of eternity**

Benedictus de Spinoza · Ethica · [Vp41, IVp22c, IVp24 and IVp37](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLI.%20Even%20if%20we%20did%20not%20know%20that%20our%20mind%20is%20eternal>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-123) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp41](../ETHICA.md#vp41)

The proof in Part IV had established a practical consequence before the discussion of eternity. This test recovers concern for others’ understanding even when knowledge of eternity is withheld.

> PROP. XLI. Even if we did not know that our mind is eternal, we should still consider as of primary importance piety and religion, and generally all things which, in Part IV., we showed to be attributable to courage and high—mindedness.

*Conditional inference*

knowsEternity awareness of the doctrine · seekUnderstanding concern for the understanding of others

Uses [SPN-101](#spn-101)

**Formal logic**

```text
∀ (H : 𝒰) (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue
⟶ interest) ⟶ ∀ (useful seekReason seekUnderstanding : H ⟶ Prop), (∀ b, useful b) ⟶
(∀ b, reason ⟶ useful b ⟶ seekReason b) ⟶ (∀ b, seekReason b ⟶ seekUnderstanding b)
⟶ (m.virtue) ⟶ ∀ knowsEternity : Prop, ¬ knowsEternity ⟶ ∀ b, seekUnderstanding b
```

**Back-translation**

Assume the motive and usefulness conditions of the argument for seeking understanding for others, and suppose virtue holds. Even if knowledge of eternity is absent, the agent seeks understanding for everyone.

**Scope of the reconstruction**

The proof derives this practical consequence without using the premise about ignorance of eternity. The wider claims of Vp41 require further treatment.

[Lean 4 · p5priority](../../corpus/chapters/Spinoza.lean#L1342)

```lean
theorem p5priority {H : Type} (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest)
    (useful seekReason seekUnderstanding : H → Prop)
    (benefit : ∀ b, useful b) (pursuit : ∀ b, reason → useful b → seekReason b)
    (aim : ∀ b, seekReason b → seekUnderstanding b)
    (virt : m.virtue) : ∀ knowsEternity : Prop, ¬ knowsEternity → ∀ b, seekUnderstanding b
```

## SPN-124

**Blessedness as a virtuous activity**

Benedictus de Spinoza · Ethica · [Vp42, Vp36s, Vp32c, IIIp3 and IVd8](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=Blessedness%20consists%20in%20love%20towards%20God%20%28V.%20xxxvi%20and%20note%29%2C%20which%20love%20springs%20from%20the%20third%20kind%20of%20knowledge%20%28V.%20xxxii.%20Coroll.%29>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-124) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Blessedness is identified with intellectual love. The proof checks how that exercise counts as virtue through adequate activity. The converse for every virtuous act is outside its scope.

> Blessedness consists in love towards God (V. xxxvi and note), which love springs from the third kind of knowledge (V. xxxii. Coroll.)

*Conditional inference*

a motive of this very exercise · blessed blessedness · identity link to intellectual love · active adequate source

Uses [SPN-096](#spn-096) · [SPN-117](#spn-117)

Used by [SPN-125](#spn-125)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m) (a : P4Motive) (blessed : Prop),
(blessed ↔ p.intellectual) ⟶ (p.intellectual ⟶ p.third) ⟶ (p.third ⟶ a.adequate) ⟶
((blessed ↔ p.third) ∧ (blessed ⟶ a.virtue))
```

**Back-translation**

Given the path and motive conditions, suppose blessedness coincides with intellectual love, intellectual love entails third-kind knowledge and this knowledge gives adequacy. Blessedness then coincides with third-kind knowledge and entails virtue.

**Scope of the reconstruction**

The specific exercise is virtuous. Equality of blessedness with every possible exercise of virtue would require a converse.

[Lean 4 · p5blessed](../../corpus/chapters/Spinoza.lean#L1353)

```lean
theorem p5blessed {X A E : Type} {m : P1Lang X A E} (p : P5Path m) (a : P4Motive)
    (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate) :
    (blessed ↔ p.third) ∧ (blessed → a.virtue)
```

## SPN-125

**From blessedness to the power of restraint**

Benedictus de Spinoza · Ethica · [Vp42, Vp3c, Vp32 and Vp38](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=in%20proportion%20as%20the%20mind%20rejoices%20more%20in%20this%20divine%20love%20or%20blessedness%2C%20so%20does%20it%20the%20more%20understand%20%28V.%20xxxii.%29>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-125) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Enjoyment of blessedness leads through understanding to a capacity for restraint. The implication from understanding to that capacity is supplied as a premise and examined in the next comparisons.

> in proportion as the mind rejoices more in this divine love or blessedness, so does it the more understand (V. xxxii.)

*Conditional inference*

understands actual understanding · canRestrain capacity to moderate the appetites · capacity bridge from understanding

Uses [SPN-124](#spn-124)

Used by [SPN-128](#spn-128)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m) (a : P4Motive) (blessed : Prop),
(blessed ↔ p.intellectual) ⟶ (p.intellectual ⟶ p.third) ⟶ (p.third ⟶ a.adequate) ⟶ ∀
(understands canRestrain : Prop), (p.third ⟶ understands) ⟶ (understands ⟶
canRestrain) ⟶ blessed ⟶ a.virtue ∧ canRestrain
```

**Back-translation**

Under the same conditions on blessedness, intellectual love and adequacy, suppose third-kind knowledge gives understanding and understanding gives the capacity for restraint. Blessedness then entails both virtue and that capacity.

**Scope of the reconstruction**

The passage to restraint is a premise about ability. Whether restraint is exercised on an occasion remains open.

[Lean 4 · p5control](../../corpus/chapters/Spinoza.lean#L1361)

```lean
theorem p5control {X A E : Type} {m : P1Lang X A E} (p : P5Path m) (a : P4Motive)
    (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate)
    (understands canRestrain : Prop) (insight : p.third → understands)
    (capacity : understands → canRestrain) :
    blessed → a.virtue ∧ canRestrain
```

## SPN-126

**Enjoyment of intellectual love and command of the affects**

Benedictus de Spinoza · Ethica · [Vp42, second part of the demonstration, citing Vp32, Vp3c and Vp38](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=his%20power%20of%20controlling%20his%20lusts%20arises%20from%20this%20blessedness%20itself.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-126) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Spinoza compares degrees of enjoyment of this divine love. A greater understanding goes with greater power over the affects and less subjection to harmful affects.

> his power of controlling his lusts arises from this blessedness itself.

*Comparative inference*

enjoy greater enjoyment of intellectual love · understand greater understanding · command greater power over affects · sufferLess less subjection to harmful affects

Used by [SPN-133](#spn-133)

**Formal logic**

```text
∀ (S : 𝒰) (enjoy understand command sufferLess : S ⟶ S ⟶ Prop), (∀ x y, enjoy x y ⟶
understand x y) ⟶ (∀ x y, understand x y ⟶ command x y) ⟶ (∀ x y, understand x y ⟶
sufferLess x y) ⟶ ∀ x y, enjoy x y ⟶ understand x y ∧ command x y ∧ sufferLess x y
```

**Back-translation**

Suppose greater enjoyment of intellectual love implies greater understanding, and the latter implies both greater command of affects and less subjection to harmful affects. Wherever enjoyment is greater all three comparisons hold.

**Scope of the reconstruction**

The first comparison is explicit in Vp42. Vp32 describes delight in what we understand by the third kind of knowledge. Reversing a general implication about joy would not supply the comparison.

[Lean 4 · p5comparisons](../../corpus/chapters/Spinoza.lean#L1372)

```lean
theorem p5comparisons {S : Type}
    (enjoy understand command sufferLess : S → S → Prop)
    (insight : ∀ x y, enjoy x y → understand x y)
    (power : ∀ x y, understand x y → command x y)
    (less : ∀ x y, understand x y → sufferLess x y) :
    ∀ x y, enjoy x y → understand x y ∧ command x y ∧ sufferLess x y
```

## SPN-127

**Changes in the understanding of a particular affect**

Benedictus de Spinoza · Ethica · [Vp3c in the proof of Vp42](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=An%20emotion%20therefore%20becomes%20more%20under%20our%20control%2C%20and%20the%20mind%20is%20less%20passive%20in%20respect%20to%20it%2C%20in%20proportion%20as%20it%20is%20more%20known%20to%20us.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-127) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp3](../ETHICA.md#vp3)

The corollary to proposition 3 compares our knowledge of the particular affect. To locate the gain, this test imposes the stronger condition that understanding has improved nowhere outside the target class.

> An emotion therefore becomes more under our control, and the mind is less passive in respect to it, in proportion as it is more known to us.

*Interpretive model*

u v cases compared · f affect · target appetites at issue · know power suffer ordinal ranks of clarity, control and passivity

Used by [SPN-128](#spn-128)

**Formal logic**

```text
∀ (S F : 𝒰) (know power suffer : S ⟶ F ⟶ ℕ), (∀ x y f, know x f < know y f ⟶ power x
f < power y f ∧ suffer y f < suffer x f) ⟶ ∀ (target : F ⟶ Prop) (u v : S), (∀ f,
target f ∨ know v f ≤ know u f) ⟶ (∃ f, know u f < know v f) ⟶ ∃ f, target f ∧ power
u f < power v f ∧ suffer v f < suffer u f
```

**Back-translation**

Suppose that for every affect, understanding it better gives us more power over it and makes us less passive in relation to it. If understanding increases for at least one affect between two cases and for none outside the target class, we have more power over some target affect and are less passive in relation to that same affect.

**Scope of the reconstruction**

Confining every gain to the target class is a sufficient condition added to the local comparison in Vp3c.

[Lean 4 · p5localPower](../../corpus/chapters/Spinoza.lean#L1388)

```lean
theorem p5localPower {S F : Type} (know power suffer : S → F → Nat)
    (clarity : ∀ x y f, know x f < know y f →
      power x f < power y f ∧ suffer y f < suffer x f)
    (target : F → Prop) (u v : S)
    (elsewhere : ∀ f, target f ∨ know v f ≤ know u f)
    (gain : ∃ f, know u f < know v f) :
    ∃ f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f
```

## SPN-128

**Blessedness and a gain in power over a particular appetite**

Benedictus de Spinoza · Ethica · [Vp42, second step of the proof, Vp32 and Vp3c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=so%20much%20the%20more%20power%20has%20it%20over%20the%20emotions%2C%20and%20%28V.%20xxxviii.%29%20so%20much%20the%20less%20is%20it%20subject%20to%20those%20emotions%20which%20are%20evil>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-128) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Given that restriction on other gains, the comparison picks out a particular appetite over which power increases. The conclusion concerns capacity in this comparison.

> so much the more power has it over the emotions, and (V. xxxviii.) so much the less is it subject to those emotions which are evil

*Conditional inference*

p third-kind cognition and intellectual love · a determination · target libidines · u v comparison cases · know power suffer ranks of clarity, control and passivity

Uses [SPN-125](#spn-125) · [SPN-127](#spn-127)

**Formal logic**

```text
∀ (X A E S F : 𝒰) (m : P1Lang X A E) (p : P5Path m) (a : P4Motive) (blessed : Prop),
(blessed ↔ p.intellectual) ⟶ (p.intellectual ⟶ p.third) ⟶ (p.third ⟶ a.adequate) ⟶ ∀
(know power suffer : S ⟶ F ⟶ ℕ), (∀ x y f, know x f < know y f ⟶ power x f < power y
f ∧ suffer y f < suffer x f) ⟶ ∀ (target : F ⟶ Prop) (u v : S), (∀ f, target f ∨
know v f ≤ know u f) ⟶ (p.third ⟶ ∃ f, know u f < know v f) ⟶ blessed ⟶ a.virtue ∧ ∃
f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f
```

**Back-translation**

Under the path and motive conditions, suppose blessedness holds exactly when intellectual love does, intellectual love entails third-kind knowledge, and this knowledge yields adequacy. Across any two cases, greater understanding of an affect means greater power over it and less passivity in relation to it. In the chosen comparison, understanding improves nowhere outside the target class, and third-kind knowledge entails an improvement for some affect. Blessedness then entails virtue and, for one and the same target affect, increased power and decreased passivity.

**Scope of the reconstruction**

The conclusion locates a gain for at least one appetite. It leaves the exercise of restraint and other appetites open.

[Lean 4 · p5measured](../../corpus/chapters/Spinoza.lean#L1401)

```lean
theorem p5measured {X A E S F : Type} {m : P1Lang X A E} (p : P5Path m)
    (a : P4Motive) (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate)
    (know power suffer : S → F → Nat)
    (clarity : ∀ x y f, know x f < know y f →
      power x f < power y f ∧ suffer y f < suffer x f)
    (target : F → Prop) (u v : S)
    (elsewhere : ∀ f, target f ∨ know v f ≤ know u f)
    (gain : p.third → ∃ f, know u f < know v f) :
    blessed → a.virtue ∧ ∃ f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f
```

## SPN-129

**A gain in understanding outside the relevant class**

Benedictus de Spinoza · Ethica · [Vp42, Vp3c and Vp38](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=in%20proportion%20as%20the%20mind%20rejoices%20in%20this%20divine%20love%20or%20blessedness%2C%20so%20has%20it%20the%20power%20of%20controlling%20lusts.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-129) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

A gain in understanding can occur entirely outside the target class. The example checks which application of the local corollary to proposition 3 would then be unavailable.

> in proportion as the mind rejoices in this divine love or blessedness, so has it the power of controlling lusts.

*Countermodel*

first index comparison case · second index affect · target chosen class · know power suffer ranks of clarity, control and passivity

**Formal logic**

```text
∃ know power suffer : 𝔹 ⟶ 𝔹 ⟶ ℕ, ∃ target : 𝔹 ⟶ Prop, (∀ x y f, know x f < know y f
⟶ power x f < power y f ∧ suffer y f < suffer x f) ∧ (∀ f, know false f ≤ know true
f) ∧ (∃ f, know false f < know true f) ∧ (∃ f, target f) ∧ ¬ (∃ f, target f ∧ power
false f < power true f)
```

**Back-translation**

There is a model with two cases and two affects in which every gain in understanding an affect brings greater power over it and less passivity in relation to it. From the first case to the second, understanding increases for at least one affect and decreases for neither, yet no affect in a nonempty target class shows a gain in power.

**Scope of the reconstruction**

The gain occurs outside the chosen class. An unrestricted increase in knowledge fails to locate a particular target.

[Lean 4 · p5scopeGap](../../corpus/chapters/Spinoza.lean#L1414)

```lean
theorem p5scopeGap :
    ∃ know power suffer : Bool → Bool → Nat, ∃ target : Bool → Prop,
      (∀ x y f, know x f < know y f →
        power x f < power y f ∧ suffer y f < suffer x f) ∧
      (∀ f, know false f ≤ know true f) ∧
      (∃ f, know false f < know true f) ∧
      (∃ f, target f) ∧ ¬ (∃ f, target f ∧ power false f < power true f)
```

## SPN-130

**What a finite checking force can overcome**

Benedictus de Spinoza · Ethica · [IVp7, IVp3 and the scope of Vp42](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20VII.%20An%20emotion%20can%20only%20be%20controlled%20or%20destroyed%20by%20another%20emotion>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-130) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · IVp7](../ETHICA.md#ivp7)

Part IV supplies a necessary condition for checking an affect. The additional assumption of unbounded opposing forces places a limit on each finite level of control.

> PROP. VII. An emotion can only be controlled or destroyed by another emotion contrary thereto, and with more power for controlling emotion.

*Interpretive model*

s case · f opposing affect · power strength available to check f · force strength of f · checks successful restraint

Used by [SPN-131](#spn-131)

**Formal logic**

```text
∀ (S F : 𝒰) (power : S ⟶ ℕ) (force : F ⟶ ℕ) (checks : S ⟶ F ⟶ Prop), (∀ s f, checks
s f ⟶ force f < power s) ⟶ (∀ n, ∃ f, n ≤ force f) ⟶ (∀ s, ∃ f, ¬ checks s f) ∧ ¬ (∃
s, ∀ f, checks s f)
```

**Back-translation**

If a successful check requires power strictly exceeding the affect’s force, and for each numerical bound there is some affect at least that strong, each case leaves some affect unchecked. No one case checks them all.

**Scope of the reconstruction**

The unboundedness premise allows a different affect for each bound. It leaves room for different cases to check different affects.

[Lean 4 · p5finitePower](../../corpus/chapters/Spinoza.lean#L1433)

```lean
theorem p5finitePower {S F : Type} (power : S → Nat) (force : F → Nat)
    (checks : S → F → Prop)
    (necessary : ∀ s f, checks s f → force f < power s)
    (unbounded : ∀ n, ∃ f, n ≤ force f) :
    (∀ s, ∃ f, ¬ checks s f) ∧ ¬ (∃ s, ∀ f, checks s f)
```

## SPN-131

**A wider range of successful restraint without universal mastery**

Benedictus de Spinoza · Ethica · [Vp42 read with IVp7 and IVp15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-131) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Each increase in the example brings another successful check. Every affect can be checked at some level, yet a single level need never cover them all.

> PROP. XLII. Blessedness is not the reward of virtue, but virtue itself; neither do we rejoice therein, because we control our lusts, but, contrariwise, because we rejoice therein, we are able to control our lusts.

*Countermodel*

s available strength · f opposing strength · checks s f successful restraint in that comparison

Uses [SPN-130](#spn-130)

**Formal logic**

```text
∃ checks : ℕ ⟶ ℕ ⟶ Prop, (∀ s f, checks s f ⟶ f < s) ∧ (∀ s f, checks s f ⟶ checks
(s + 1) f) ∧ (∀ s, ∃ f, checks (s + 1) f ∧ ¬ checks s f) ∧ (∀ f, ∃ s, checks s f) ∧
¬ (∃ s, ∀ f, checks s f)
```

**Back-translation**

Some relation on numerical powers and forces requires superior power for a check, preserves every check on increasing power by one and adds a new check at every step. Every force is checked at some level and no level checks all forces.

**Scope of the reconstruction**

The level witnessing a successful check may depend on the force. This tests the order of the two quantifiers.

[Lean 4 · p5exerciseGap](../../corpus/chapters/Spinoza.lean#L1449)

```lean
theorem p5exerciseGap :
    ∃ checks : Nat → Nat → Prop,
      (∀ s f, checks s f → f < s) ∧
      (∀ s f, checks s f → checks (s + 1) f) ∧
      (∀ s, ∃ f, checks (s + 1) f ∧ ¬ checks s f) ∧
      (∀ f, ∃ s, checks s f) ∧ ¬ (∃ s, ∀ f, checks s f)
```

## SPN-132

**Expected secrecy, abstention and self-command**

Benedictus de Spinoza · Ethica · [III Definitions of the Affects 48, explanation, IIIp56s and Vp42](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=An%20ambitious%20man%20will%20restrain%20himself%20in%20nothing%2C%20so%20long%20as%20he%20thinks%20his%20indulgences%20are%20secret>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-132) · [本章](../../corpus/systems/Spinoza.md)

Spinoza varies whether an ambitious person expects secrecy. The model allows two subjects who abstain when they expect no secrecy to respond differently when they think they can act undetected. It links self-command to abstention under each expectation.

> An ambitious man will restrain himself in nothing, so long as he thinks his indulgences are secret

*Countermodel*

x subject · secret whether the subject expects secrecy · abstains observed conduct · governs self-command · judge classification from conduct when secrecy is not expected

**Formal logic**

```text
∃ abstains : 𝔹 ⟶ 𝔹 ⟶ 𝔹, ∃ governs : 𝔹 ⟶ Prop, (∀ x, governs x ⟶ ∀ secret, abstains x
secret = true) ∧ (∀ x, abstains x false = true) ∧ (∃ x, abstains x true = false) ∧ ¬
(∃ judge : 𝔹 ⟶ Prop, ∀ x, judge (abstains x false) ↔ governs x)
```

**Back-translation**

There is a two-person model in which self-command requires abstention whether or not secrecy is expected. Both abstain when they expect no secrecy. At least one fails to abstain when secrecy is expected. No rule using only the response when secrecy is not expected identifies self-command correctly for both.

**Scope of the reconstruction**

The example of ambition and expected secrecy occurs in the explanation following Definition 48 of the Affects. A link from self-command to behaviour in each circumstance is added to interpret it.

[Lean 4 · p5abstention](../../corpus/chapters/Spinoza.lean#L1463)

```lean
theorem p5abstention :
    ∃ abstains : Bool → Bool → Bool, ∃ governs : Bool → Prop,
      (∀ x, governs x → ∀ secret, abstains x secret = true) ∧
      (∀ x, abstains x false = true) ∧ (∃ x, abstains x true = false) ∧
      ¬ (∃ judge : Bool → Prop, ∀ x, judge (abstains x false) ↔ governs x)
```

## SPN-133

**From comparative power to a capacity for restraint**

Benedictus de Spinoza · Ethica · [Vp42, demonstration, atque adeo](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=the%20power%20of%20controlling%20lusts.>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-133) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Spinoza moves from power over the affects and diminished passivity to a capacity to restrain appetites. The proof records this application separately.

> the power of controlling lusts.

*Conditional inference*

enjoy understand command sufferLess as in SPN-126 · canRestrain ability to restrain the appetites in question

Uses [SPN-126](#spn-126)

**Formal logic**

```text
∀ (S : 𝒰) (enjoy understand command sufferLess : S ⟶ S ⟶ Prop) (canRestrain : S ⟶
Prop), (∀ x y, enjoy x y ⟶ understand x y) ⟶ (∀ x y, understand x y ⟶ command x y) ⟶
(∀ x y, understand x y ⟶ sufferLess x y) ⟶ (∀ x y, command x y ⟶ sufferLess x y ⟶
canRestrain x) ⟶ ∀ x y, enjoy x y ⟶ understand x y ∧ canRestrain x
```

**Back-translation**

Under the three comparisons in SPN-126, suppose greater command and diminished passivity suffice for restraint in the case under consideration. Greater enjoyment of this love then implies greater understanding and a capacity to restrain appetites.

**Scope of the reconstruction**

The application premise is an interpretation of the step to sufficiency. No actual exercise of restraint follows from a capacity alone.

[Lean 4 · p5powerOverAppetites](../../corpus/chapters/Spinoza.lean#L1477)

```lean
theorem p5powerOverAppetites {S : Type}
    (enjoy understand command sufferLess : S → S → Prop) (canRestrain : S → Prop)
    (insight : ∀ x y, enjoy x y → understand x y)
    (power : ∀ x y, understand x y → command x y)
    (less : ∀ x y, understand x y → sufferLess x y)
    (application : ∀ x y, command x y → sufferLess x y → canRestrain x) :
    ∀ x y, enjoy x y → understand x y ∧ canRestrain x
```

## SPN-134

**The act of restraint and enjoyment of blessedness**

Benedictus de Spinoza · Ethica · [Vp42, proposition and last sentence of the demonstration](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=human%20power%20in%20controlling%20the%20emotions%20consists%20solely%20in%20the%20understanding>)

[逐条核读](../../corpus/notes/entries/18-Spinoza.md#spn-134) · [本章](../../corpus/systems/Spinoza.md)

[Proposition schema · Vp42](../ETHICA.md#vp42)

Spinoza denies that we enjoy blessedness because we have restrained our appetites. He adds that our power to control affects consists solely in the understanding. This conditional reading separates an exercise from its capacity.

> human power in controlling the emotions consists solely in the understanding

*Interpretation of explanatory priority*

enjoyment enjoying blessedness · capacity power of restraint · act its particular exercise · explains the explanatory order tested here

**Formal logic**

```text
∀ (D : 𝒰) (explains : D ⟶ D ⟶ Prop) (enjoyment capacity act : D), explains enjoyment
capacity ⟶ explains capacity act ⟶ (∀ x y z, explains x y ⟶ explains y z ⟶ explains
x z) ⟶ ¬ explains enjoyment enjoyment ⟶ explains enjoyment act ∧ ¬ explains act
enjoyment
```

**Back-translation**

Suppose enjoyment explains the power, and the power explains this exercise. Given transitivity and no self-explanation of enjoyment, enjoyment explains this exercise and the exercise does not explain enjoyment.

**Scope of the reconstruction**

Linking this exercise to this power and imposing the two conditions on explanation are interpretive moves. This is not a definition of Spinoza’s causal order.

[Lean 4 · p5exerciseAndBlessedness](../../corpus/chapters/Spinoza.lean#L1490)

```lean
theorem p5exerciseAndBlessedness {D : Type} (explains : D → D → Prop)
    (enjoyment capacity act : D)
    (source : explains enjoyment capacity)
    (exercise : explains capacity act)
    (through : ∀ x y z, explains x y → explains y z → explains x z)
    (noCycle : ¬ explains enjoyment enjoyment) :
    explains enjoyment act ∧ ¬ explains act enjoyment
```
