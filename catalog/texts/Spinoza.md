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

[Proposition schema · Ip1](../ETHICA.md#ip1)

> I.

*Interpretive model*

Mode modification · Sub substance · through conceptual dependence

Used by [SPN-044](#spn-044)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (x : X), (m.Mode x) ⟶ ∃ y, m.Sub y ∧ m.inOf x y ∧
m.through x y ∧ ¬ m.through y x
```

[Lean 4 · p1Priority](../../corpus/chapters/Spinoza.lean#L55)

```lean
theorem p1Priority {X A E : Type} {m : P1Lang X A E} {x : X} (mode : m.Mode x) :
    ∃ y, m.Sub y ∧ m.inOf x y ∧ m.through x y ∧ ¬ m.through y x
```

## SPN-002

**Disjoint attributes and shared ground**

Benedictus de Spinoza · Ethica · [Ip2 · Id3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit62>)

[Proposition schema · Ip2](../ETHICA.md#ip2)

> II.

*Conditional inference*

common commonality · scope possible links · disjoint absence of shared attributes

Used by [SPN-007](#spn-007)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x,
common y x ⟶ (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y) ⟶ ∀ (y
x : X), (m.Sub y) ⟶ (m.Sub x) ⟶ (¬ ∃ a, m.attr y a ∧ m.attr x a) ⟶ ¬ common y x
```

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

[Proposition schema · Ip3](../ETHICA.md#ip3)

> III.

*Conditional inference*

common shared ground · through conceptual dependence · causes efficient dependence

Used by [SPN-007](#spn-007)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x, ¬
common y x ⟶ ¬ m.through x y) ⟶ ∀ (y x : X), (¬ common y x) ⟶ ¬ m.causes y x
```

[Lean 4 · p1NoCommon](../../corpus/chapters/Spinoza.lean#L79)

```lean
theorem p1NoCommon {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (common : X → X → Prop) (a5 : ∀ y x, ¬ common y x → ¬ m.through x y)
    {y x : X} (apart : ¬ common y x) : ¬ m.causes y x
```

## SPN-004

**The sources of individuation**

Benedictus de Spinoza · Ethica · [Ip4 · Ia1, Id3–5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit72>)

[Proposition schema · Ip4](../ETHICA.md#ip4)

> IV.

*Conditional inference*

exhaust equality test · Diff mismatch of attributes · onlyModes purely modal distinction

Used by [SPN-005](#spn-005)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.actual x) ⟶ (m.actual
y) ⟶ (m.Sub x) ⟶ (m.Sub y) ⟶ (x ≠ y) ⟶ m.Diff x y ∨ m.onlyModes x y
```

[Lean 4 · p1Distinction](../../corpus/chapters/Spinoza.lean#L85)

```lean
theorem p1Distinction {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    {x y : X} (ex : m.actual x) (ey : m.actual y) (sx : m.Sub x) (sy : m.Sub y) (ne : x ≠ y) :
    m.Diff x y ∨ m.onlyModes x y
```

## SPN-005

**What remains after modifications are set aside**

Benedictus de Spinoza · Ethica · [Ip4 · Ip5 dem., Ip1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit72>)

[Proposition schema · Ip4](../ETHICA.md#ip4)

> IV.

*Conditional inference*

exhaust basis of distinction · discard exclusion of purely modal individuation · Diff unequal profiles

Uses [SPN-004](#spn-004)

Used by [SPN-006](#spn-006)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.actual x) ⟶ (m.actual
y) ⟶ (m.Sub x) ⟶ (m.Sub y) ⟶ (x ≠ y) ⟶ m.Diff x y
```

[Lean 4 · p1Distinguish](../../corpus/chapters/Spinoza.lean#L95)

```lean
theorem p1Distinguish {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x y : X} (ex : m.actual x) (ey : m.actual y)
    (sx : m.Sub x) (sy : m.Sub y) (ne : x ≠ y) : m.Diff x y
```

## SPN-006

**A common attribute and identity of substance**

Benedictus de Spinoza · Ethica · [Ip5 · Id4, Ip4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[Proposition schema · Ip5](../ETHICA.md#ip5)

> V.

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

[Lean 4 · p1Shared](../../corpus/chapters/Spinoza.lean#L100)

```lean
theorem p1Shared {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x y : X} {a : A}
    (ex : m.actual x) (ey : m.actual y) (sx : m.Sub x) (sy : m.Sub y)
    (hx : m.attr x a) (hy : m.attr y a) : x = y
```

## SPN-007

**Why one substance cannot produce another**

Benedictus de Spinoza · Ethica · [Ip6 · Ip2–3, Ip5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit96>)

[Proposition schema · Ip6](../ETHICA.md#ip6)

> VI.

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

[Lean 4 · p1NoProduction](../../corpus/chapters/Spinoza.lean#L110)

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

Benedictus de Spinoza · Ethica · [Ip6c, second proof · Ia4, Id3](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit96>)

[Proposition schema · Ip6](../ETHICA.md#ip6)

> VI.

*Conditional inference*

Sub conceived through itself alone · causes causal relation · a4 conceptual condition

Used by [SPN-009](#spn-009) · [SPN-015](#spn-015)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x y : X), (m.Sub x) ⟶ (y ≠ x) ⟶
¬m.causes y x
```

[Lean 4 · p1External](../../corpus/chapters/Spinoza.lean#L122)

```lean
theorem p1External {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x y : X} (sx : m.Sub x)
    (ne : y ≠ x) : ¬m.causes y x
```

## SPN-009

**Existence belongs to the nature of substance**

Benedictus de Spinoza · Ethica · [Ip7 · Ip6c, Id1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit113>)

[Proposition schema · Ip7](../ETHICA.md#ip7)

> VII.

*Conditional inference*

grounds self-causation or external production · entailsBeing essence involves existence

Uses [SPN-008](#spn-008)

Used by [SPN-010](#spn-010) · [SPN-029](#spn-029) · [SPN-058](#spn-058)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ m.entailsBeing
x
```

[Lean 4 · p1Being](../../corpus/chapters/Spinoza.lean#L126)

```lean
theorem p1Being {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x : X} (sx : m.Sub x) : m.entailsBeing x
```

## SPN-010

**A substance cannot be conceived as absent**

Benedictus de Spinoza · Ethica · [Ip7 · Ia7, Ip11 dem. 1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit113>)

[Proposition schema · Ip7](../ETHICA.md#ip7)

> VII.

*Derived lemma*

Necessary inconceivability of absence · a7 test for absence

Uses [SPN-009](#spn-009)

Used by [SPN-011](#spn-011) · [SPN-014](#spn-014) · [SPN-015](#spn-015) · [SPN-016](#spn-016) · [SPN-018](#spn-018) · [SPN-019](#spn-019) · [SPN-036](#spn-036)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (m.Sub x) ⟶ m.Necessary x
```

[Lean 4 · p1Necessity](../../corpus/chapters/Spinoza.lean#L133)

```lean
theorem p1Necessity {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x : X} (sx : m.Sub x) : m.Necessary x
```

## SPN-011

**A limit would require a second substance**

Benedictus de Spinoza · Ethica · [Ip8 · Id2, Ip5, Ip7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit119>)

[Proposition schema · Ip8](../ETHICA.md#ip8)

> VIII.

*Conditional inference*

finite limited in kind · limit same-kind substantial limiter · Key essence criterion

Uses [SPN-006](#spn-006) · [SPN-010](#spn-010)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (finite : X ⟶ Prop), (∀
x, m.Sub x ⟶ finite x ⟶ ∃ y a, m.Sub y ∧ y ≠ x ∧ m.attr y a ∧ m.attr x a) ⟶ ∀ (x :
X), (m.Sub x) ⟶ ¬ finite x
```

[Lean 4 · p1Unbounded](../../corpus/chapters/Spinoza.lean#L137)

```lean
theorem p1Unbounded {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (finite : X → Prop)
    (limit : ∀ x, m.Sub x → finite x → ∃ y a, m.Sub y ∧ y ≠ x ∧ m.attr y a ∧ m.attr x a)
    {x : X} (sx : m.Sub x) : ¬ finite x
```

## SPN-012

**Greater reality as strict inclusion**

Benedictus de Spinoza · Ethica · [Ip9 · Id4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit216>)

[Proposition schema · Ip9](../ETHICA.md#ip9)

> IX.

*Interpretive model*

reality expressed determinations · name attribute assigned to a determination · full representation

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (reality : X ⟶ E ⟶ Prop) (name : E ⟶ A), (∀ x e,
reality x e ↔ m.attr x (name e)) ⟶ (∀ x a, m.attr x a ⟶ ∃ e, name e = a) ⟶ ∀ (x y :
X), (∀ e, reality x e ⟶ reality y e) ⟶ (∃ e, reality y e ∧ ¬ reality x e) ⟶ (∀ a,
m.attr x a ⟶ m.attr y a) ∧ ∃ a, m.attr y a ∧ ¬ m.attr x a
```

[Lean 4 · p1Reality](../../corpus/chapters/Spinoza.lean#L147)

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

[Proposition schema · Ip10](../ETHICA.md#ip10)

> X.

*Interpretive model*

needs attribute dependence · transfer external consequence for the bearer

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (needs : A ⟶ A ⟶ Prop), (∀ y a b, m.attr y a ⟶
needs a b ⟶ b ≠ a ⟶ ∃ z, z ≠ y ∧ m.through y z) ⟶ ∀ (x : X) (a : A), (m.Sub x) ⟶
(m.attr x a) ⟶ ∀ b, needs a b ⟶ b = a
```

[Lean 4 · p1Attribute](../../corpus/chapters/Spinoza.lean#L161)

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

[Proposition schema · Ip11](../ETHICA.md#ip11)

> XI.

*Conditional inference*

d6 God as substance · Necessary absence cannot be conceived

Uses [SPN-010](#spn-010)

Used by [SPN-016](#spn-016) · [SPN-017](#spn-017) · [SPN-022](#spn-022) · [SPN-027](#spn-027) · [SPN-048](#spn-048)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ m.Necessary m.god
```

[Lean 4 · p1God](../../corpus/chapters/Spinoza.lean#L173)

```lean
theorem p1God {X A E : Type} {m : P1Lang X A E} (h : P1Base m) : m.Necessary m.god
```

## SPN-015

**An attribute cannot license partition**

Benedictus de Spinoza · Ethica · [Ip12 · Ip6–7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit341>)

[Proposition schema · Ip12](../ETHICA.md#ip12)

> XII.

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

[Lean 4 · p1Partition](../../corpus/chapters/Spinoza.lean#L177)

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

[Proposition schema · Ip13](../ETHICA.md#ip13)

> XIII.

*Conditional inference*

division proposed partition · casesOfDivision retention or loss of substantial nature

Uses [SPN-006](#spn-006) · [SPN-010](#spn-010) · [SPN-014](#spn-014)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (division : Prop),
(division ⟶ (∃ x y a, m.Sub x ∧ m.Sub y ∧ x ≠ y ∧ m.attr x a ∧ m.attr y a) ∨
m.absentConceivable m.god) ⟶ ¬ division
```

[Lean 4 · p1Indivisible](../../corpus/chapters/Spinoza.lean#L189)

```lean
theorem p1Indivisible {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (division : Prop)
    (casesOfDivision : division → (∃ x y a, m.Sub x ∧ m.Sub y ∧ x ≠ y ∧ m.attr x a ∧ m.attr y a)
      ∨ m.absentConceivable m.god) : ¬ division
```

## SPN-017

**No second actual substance**

Benedictus de Spinoza · Ethica · [Ip14 dem., first step · Id6, Ip5, Ip11](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375>)

[Proposition schema · Ip14](../ETHICA.md#ip14)

> XIV.

*Conditional inference*

covers God has each substantial attribute · realize passage to actuality

Uses [SPN-006](#spn-006) · [SPN-014](#spn-014)

Used by [SPN-018](#spn-018) · [SPN-019](#spn-019) · [SPN-028](#spn-028) · [SPN-034](#spn-034) · [SPN-036](#spn-036) · [SPN-043](#spn-043) · [SPN-050](#spn-050)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x) ⟶
(m.Sub x) ⟶ x = m.god
```

[Lean 4 · p1Actual](../../corpus/chapters/Spinoza.lean#L199)

```lean
theorem p1Actual {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (ex : m.actual x) (sx : m.Sub x) : x = m.god
```

## SPN-018

**No second conceivable substance**

Benedictus de Spinoza · Ethica · [Ip14 dem., second step](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375>)

[Proposition schema · Ip14](../ETHICA.md#ip14)

> XIV.

*Conditional inference*

conceivable can be conceived · actual exists · Key cross-bearer interpretation

Uses [SPN-010](#spn-010) · [SPN-017](#spn-017)

Used by [SPN-019](#spn-019) · [SPN-046](#spn-046)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.Sub x) ⟶
(m.actual x ∨ m.conceivable x) ⟶ x = m.god
```

[Lean 4 · p1Unique](../../corpus/chapters/Spinoza.lean#L204)

```lean
theorem p1Unique {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (sx : m.Sub x) (given : m.actual x ∨ m.conceivable x) : x = m.god
```

## SPN-019

**One bearer for being and conception**

Benedictus de Spinoza · Ethica · [Ip15 dem. · Ia1, Id3, Id5, Ip14](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)

[Proposition schema · Ip15](../ETHICA.md#ip15)

> XV.

*Interpretive model*

division substance or mode · inOf inherence · through dependence in conception

Uses [SPN-010](#spn-010) · [SPN-017](#spn-017) · [SPN-018](#spn-018)

Used by [SPN-020](#spn-020) · [SPN-024](#spn-024) · [SPN-033](#spn-033) · [SPN-036](#spn-036) · [SPN-059](#spn-059)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (m.actual x ∨
m.conceivable x) ⟶ m.inOf x m.god ∧ m.through x m.god
```

[Lean 4 · p1Dependence](../../corpus/chapters/Spinoza.lean#L211)

```lean
theorem p1Dependence {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (given : m.actual x ∨ m.conceivable x) : m.inOf x m.god ∧ m.through x m.god
```

## SPN-020

**Being in God and conception through God**

Benedictus de Spinoza · Ethica · [Ip15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)

[Proposition schema · Ip15](../ETHICA.md#ip15)

> XV.

*Conditional inference*

actual existence · conceivable thinkability · inOf inherence · through conceptual dependence

Uses [SPN-019](#spn-019)

Used by [SPN-027](#spn-027) · [SPN-028](#spn-028) · [SPN-044](#spn-044) · [SPN-098](#spn-098) · [SPN-108](#spn-108)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (∀ x, m.actual x ⟶ m.inOf x
m.god) ∧ (∀ x, m.conceivable x ⟶ m.through x m.god)
```

[Lean 4 · p1Clauses](../../corpus/chapters/Spinoza.lean#L219)

```lean
theorem p1Clauses {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) :
    (∀ x, m.actual x → m.inOf x m.god) ∧
    (∀ x, m.conceivable x → m.through x m.god)
```

## SPN-021

**Two interpretations of the shared assumptions**

Benedictus de Spinoza · Ethica · [Ip5 · Ip11, Ip14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[Proposition schema · Ip5](../ETHICA.md#ip5)

> V.

*Model witness*

p1Sample two Boolean candidates · two switches a mode into a second substance · P1Base background assumptions

Used by [SPN-022](#spn-022) · [SPN-023](#spn-023) · [SPN-024](#spn-024)

**Formal logic**

```text
∀ (two : 𝔹), P1Base (p1Sample two)
```

[Lean 4 · p1Variants](../../corpus/chapters/Spinoza.lean#L243)

```lean
theorem p1Variants (two : Bool) : P1Base (p1Sample two)
```

## SPN-022

**Different profiles can share an attribute**

Benedictus de Spinoza · Ethica · [Ip5 · Ip11, Ip14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[Proposition schema · Ip5](../ETHICA.md#ip5)

> V.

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

[Lean 4 · p1Overlap](../../corpus/chapters/Spinoza.lean#L279)

```lean
theorem p1Overlap :
    P1Base (p1Sample true) ∧ ¬(p1Sample true).Key ∧ (p1Sample true).Necessary (p1Sample true).god ∧
    (∃ x, (p1Sample true).Sub x ∧ (p1Sample true).actual x ∧ x ≠ (p1Sample true).god ∧
      (∃ a, (p1Sample true).attr x a ∧ (p1Sample true).attr (p1Sample true).god a) ∧ ¬(p1Sample true).inOf x (p1Sample true).god)
```

## SPN-023

**Changing the attribute lookup cannot repair the example**

Benedictus de Spinoza · Ethica · [Ip5 · Id4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84>)

[Proposition schema · Ip5](../ETHICA.md#ip5)

> V.

*Countermodel*

f assignment of essences to attributes · p1Sample true overlapping profiles

Uses [SPN-021](#spn-021)

**Formal logic**

```text
¬∃ f : ℕ ⟶ 𝔹, ∀ x a, (p1Sample true).Sub x ⟶ (p1Sample true).attr x a ⟶ (p1Sample
true).essence x = f a
```

[Lean 4 · p1NoKey](../../corpus/chapters/Spinoza.lean#L290)

```lean
theorem p1NoKey :
    ¬∃ f : Nat → Bool, ∀ x a, (p1Sample true).Sub x → (p1Sample true).attr x a → (p1Sample true).essence x = f a
```

## SPN-024

**Inherence without identity**

Benedictus de Spinoza · Ethica · [Ip15 · Id5](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394>)

[Proposition schema · Ip15](../ETHICA.md#ip15)

> XV.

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

[Lean 4 · p1DistinctMode](../../corpus/chapters/Spinoza.lean#L299)

```lean
theorem p1DistinctMode :
    P1Base (p1Sample false) ∧ (p1Sample false).Key ∧
    (∃ x, (p1Sample false).Mode x ∧ x ≠ (p1Sample false).god ∧ (p1Sample false).actual x ∧ (p1Sample false).inOf x (p1Sample false).god ∧ (p1Sample false).through x (p1Sample false).god)
```

## SPN-025

**From an intelligible property to an efficient cause**

Benedictus de Spinoza · Ethica · [Ip16, Ip16c1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542>)

[Proposition schema · Ip16](../ETHICA.md#ip16)

> XVI.

*Conditional inference*

field range of infinite intellect · covers property basis · follows necessary consequence · efficient causal reading

Used by [SPN-027](#spn-027) · [SPN-028](#spn-028) · [SPN-035](#spn-035) · [SPN-037](#spn-037) · [SPN-044](#spn-044) · [SPN-048](#spn-048) · [SPN-050](#spn-050)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (x : X), (f.field x) ⟶ f.follows x ∧
m.causes m.god x
```

[Lean 4 · p1Consequence](../../corpus/chapters/Spinoza.lean#L320)

```lean
theorem p1Consequence {X A E : Type} {m : P1Lang X A E} (f : P1Flow m)
    {x : X} (understood : f.field x) : f.follows x ∧ m.causes m.god x
```

## SPN-026

**Infinite output need not exhaust the range**

Benedictus de Spinoza · Ethica · [Ip16 dem.](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542>)

[Proposition schema · Ip16](../ETHICA.md#ip16)

> XVI.

*Countermodel*

output enumeration of consequences · x missed candidate

**Formal logic**

```text
∃ output : ℕ ⟶ ℕ, (∀ i j, output i = output j ⟶ i = j) ∧ ∃ x, ∀ i, output i ≠ x
```

[Lean 4 · p1Omission](../../corpus/chapters/Spinoza.lean#L327)

```lean
theorem p1Omission :
    ∃ output : Nat → Nat, (∀ i j, output i = output j → i = j) ∧
      ∃ x, ∀ i, output i ≠ x
```

## SPN-027

**Acting by nature without external constraint**

Benedictus de Spinoza · Ethica · [Ip17 · Ip11, Ip15–16, Id7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit563>)

[Proposition schema · Ip17](../ETHICA.md#ip17)

> XVII.

*Conditional inference*

forces constraining agent · outside externality premise · follows consequence of divine nature

Uses [SPN-014](#spn-014) · [SPN-020](#spn-020) · [SPN-025](#spn-025)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (f : P1Flow m) (forces :
X ⟶ Prop), (∀ x, forces x ⟶ m.actual x ∧ ¬ m.inOf x m.god) ⟶ m.Necessary m.god ∧ (∀
x, f.field x ⟶ f.follows x) ∧ ¬ ∃ x, forces x
```

[Lean 4 · p1NoConstraint](../../corpus/chapters/Spinoza.lean#L333)

```lean
theorem p1NoConstraint {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (forces : X → Prop)
    (outside : ∀ x, forces x → m.actual x ∧ ¬ m.inOf x m.god) :
    m.Necessary m.god ∧ (∀ x, f.field x → f.follows x) ∧ ¬ ∃ x, forces x
```

## SPN-028

**The immanence of divine causation**

Benedictus de Spinoza · Ethica · [Ip18 · Ip14–15, Ip16c1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit665>)

[Proposition schema · Ip18](../ETHICA.md#ip18)

> XVIII.

*Conditional inference*

causes efficient causation · inOf inherence · Sub substance

Uses [SPN-017](#spn-017) · [SPN-020](#spn-020) · [SPN-025](#spn-025)

Used by [SPN-034](#spn-034) · [SPN-042](#spn-042)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ x, m.actual
x ⟶ m.causes m.god x ∧ m.inOf x m.god) ∧ ¬ ∃ y, m.actual y ∧ m.Sub y ∧ y ≠ m.god
```

[Lean 4 · p1Immanent](../../corpus/chapters/Spinoza.lean#L341)

```lean
theorem p1Immanent {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) :
    (∀ x, m.actual x → m.causes m.god x ∧ m.inOf x m.god) ∧
    ¬ ∃ y, m.actual y ∧ m.Sub y ∧ y ≠ m.god
```

## SPN-029

**Eternity of God and of each attribute**

Benedictus de Spinoza · Ethica · [Ip19 · Id4, Id8, Ip7](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit676>)

[Proposition schema · Ip19](../ETHICA.md#ip19)

> XIX.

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

[Lean 4 · p1Eternal](../../corpus/chapters/Spinoza.lean#L350)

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

[Proposition schema · Ip20](../ETHICA.md#ip20)

> XX.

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

[Lean 4 · p1Identity](../../corpus/chapters/Spinoza.lean#L359)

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

[Proposition schema · Ip21](../ETHICA.md#ip21)

> XXI.

*Conditional inference*

source absolute nature of an attribute · result effect · bounded and ends limits in kind and duration

Used by [SPN-032](#spn-032)

**Formal logic**

```text
∀ (W : 𝒰) (source result : W ⟶ Prop) (bounded ends : Prop), (∀ w, source w ⟶ result
w) ⟶ (bounded ⟶ ∃ w, source w ∧ ¬ result w) ⟶ (ends ⟶ ∃ w, source w ∧ ¬ result w) ⟶
¬ bounded ∧ ¬ ends
```

[Lean 4 · p1Immediate](../../corpus/chapters/Spinoza.lean#L374)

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

[Proposition schema · Ip22](../ETHICA.md#ip22)

> XXII.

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

[Lean 4 · p1Mediated](../../corpus/chapters/Spinoza.lean#L385)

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

[Proposition schema · Ip23](../ETHICA.md#ip23)

> XXIII.

*Interpretive model*

paths immediate, mediated or limited source · unlimited excludes the limited case

Uses [SPN-019](#spn-019)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (immediate mediated
limited : X ⟶ Prop), (∀ x, m.Mode x ⟶ m.through x m.god ⟶ immediate x ∨ mediated x ∨
limited x) ⟶ ∀ (x : X), (m.Mode x) ⟶ (m.actual x) ⟶ (¬ limited x) ⟶ immediate x ∨
mediated x
```

[Lean 4 · p1Origin](../../corpus/chapters/Spinoza.lean#L395)

```lean
theorem p1Origin {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (immediate mediated limited : X → Prop)
    (paths : ∀ x, m.Mode x → m.through x m.god → immediate x ∨ mediated x ∨ limited x)
    {x : X} (md : m.Mode x) (actual : m.actual x) (unlimited : ¬ limited x) :
    immediate x ∨ mediated x
```

## SPN-034

**Causal dependence without existence by essence**

Benedictus de Spinoza · Ethica · [Ip24 · Id1, Ip14, Ip18](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit784>)

[Proposition schema · Ip24](../ETHICA.md#ip24)

> XXIV.

*Conditional inference*

independent self-caused things are substances · entailsBeing intrinsic existence

Uses [SPN-017](#spn-017) · [SPN-028](#spn-028)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ y,
m.selfCause y ⟶ m.Sub y) ⟶ ∀ (x : X), (m.actual x) ⟶ (x ≠ m.god) ⟶ m.causes m.god x
∧ ¬ m.entailsBeing x
```

[Lean 4 · p1Produced](../../corpus/chapters/Spinoza.lean#L406)

```lean
theorem p1Produced {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (independent : ∀ y, m.selfCause y → m.Sub y)
    {x : X} (ex : m.actual x) (other : x ≠ m.god) :
    m.causes m.god x ∧ ¬ m.entailsBeing x
```

## SPN-035

**The cause of existence and of essence**

Benedictus de Spinoza · Ethica · [Ip25s · Ip16](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit798>)

[Proposition schema · Ip25](../ETHICA.md#ip25)

> XXV.

*Conditional inference*

content essence represented in the intellect's domain · field range of intellect

Uses [SPN-025](#spn-025)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (content : X ⟶ X), (∀ x, m.actual x
⟶ f.field (content x)) ⟶ ∀ (x : X), (m.actual x) ⟶ m.causes m.god x ∧ m.causes m.god
(content x)
```

[Lean 4 · p1EssenceCause](../../corpus/chapters/Spinoza.lean#L415)

```lean
theorem p1EssenceCause {X A E : Type} {m : P1Lang X A E} (f : P1Flow m)
    (content : X → X) (within : ∀ x, m.actual x → f.field (content x))
    {x : X} (ex : m.actual x) :
    m.causes m.god x ∧ m.causes m.god (content x)
```

## SPN-036

**A particular mode expresses a divine attribute**

Benedictus de Spinoza · Ethica · [Ip25c · Id5, Ip15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit798>)

[Proposition schema · Ip25](../ETHICA.md#ip25)

> XXV.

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

[Lean 4 · p1Expression](../../corpus/chapters/Spinoza.lean#L422)

```lean
theorem p1Expression {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    {x : X} (actual : m.actual x) (mode : m.Mode x)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a) :
    ∃ a, m.attr m.god a ∧ m.express x a
```

## SPN-037

**A positive ground fixes an operation**

Benedictus de Spinoza · Ethica · [Ip26–27 · Ia3, Ip16, Ip25](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit814>)

[Proposition schema · Ip26](../ETHICA.md#ip26)

> XXVI.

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

[Lean 4 · p1Conditioned](../../corpus/chapters/Spinoza.lean#L440)

```lean
theorem p1Conditioned {X A E D W : Type} {m : P1Lang X A E}
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D) (given : u.assigned x d) :
    ∃ r, m.causes m.god r ∧ u.determines r x d ∧ ∀ w, u.does w x d
```

## SPN-038

**No unilateral release from determination**

Benedictus de Spinoza · Ethica · [Ip27 · Ia3, Ip26](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit826>)

[Proposition schema · Ip27](../ETHICA.md#ip27)

> XXVII.

*Conditional inference*

release self-cancellation · escape absence of the determining effect

Uses [SPN-037](#spn-037)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Flow m) ⟶ ∀ (u : P1Action m D W) (x : X) (d
: D), (u.assigned x d) ⟶ ∀ (release : Prop), (release ⟶ ∃ w, ¬ u.does w x d) ⟶ ¬
release
```

[Lean 4 · p1NoRelease](../../corpus/chapters/Spinoza.lean#L461)

```lean
theorem p1NoRelease {X A E D W : Type} {m : P1Lang X A E}
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D) (given : u.assigned x d)
    (release : Prop) (escape : release → ∃ w, ¬ u.does w x d) : ¬ release
```

## SPN-039

**A finite thing needs a finite antecedent**

Benedictus de Spinoza · Ethica · [Ip28 dem. · Ip21–22](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

[Proposition schema · Ip28](../ETHICA.md#ip28)

> XXVIII.

*Conditional inference*

bare absolute attribute · mediated infinite modification · prior determining cause

Used by [SPN-040](#spn-040) · [SPN-045](#spn-045)

**Formal logic**

```text
∀ (X : 𝒰) (o : P1Order X) (x : X), (o.finite x) ⟶ ∃ y, o.finite y ∧ y ≠ x ∧ o.prior
y x
```

[Lean 4 · p1Predecessor](../../corpus/chapters/Spinoza.lean#L469)

```lean
theorem p1Predecessor {X : Type} (o : P1Order X) {x : X} (finite : o.finite x) :
    ∃ y, o.finite y ∧ y ≠ x ∧ o.prior y x
```

## SPN-040

**No prescribed finite depth ends the inquiry**

Benedictus de Spinoza · Ethica · [Ip28 dem., iteration](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

[Proposition schema · Ip28](../ETHICA.md#ip28)

> XXVIII.

*Derived lemma*

depth n chain of n earlier determinations · finite determinate finite thing

Uses [SPN-039](#spn-039)

Used by [SPN-041](#spn-041)

**Formal logic**

```text
∀ (X : 𝒰) (o : P1Order X) (n : ℕ) (x : X), (o.finite x) ⟶ o.depth n x
```

[Lean 4 · p1Regress](../../corpus/chapters/Spinoza.lean#L481)

```lean
theorem p1Regress {X : Type} (o : P1Order X) (n : Nat) (x : X)
    (finite : o.finite x) : o.depth n x
```

## SPN-041

**A two-cycle passes every finite depth test**

Benedictus de Spinoza · Ethica · [Ip28 dem., iteration](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831>)

[Proposition schema · Ip28](../ETHICA.md#ip28)

> XXVIII.

*Countermodel*

p1Cycle two mutually determining nodes · depth chain length

Uses [SPN-040](#spn-040)

**Formal logic**

```text
(∀ n, p1Cycle.depth n true) ∧ p1Cycle.prior true false ∧ p1Cycle.prior false true
```

[Lean 4 · p1Recurrence](../../corpus/chapters/Spinoza.lean#L504)

```lean
theorem p1Recurrence :
    (∀ n, p1Cycle.depth n true) ∧ p1Cycle.prior true false ∧ p1Cycle.prior false true
```

## SPN-042

**Determination of existence and operation**

Benedictus de Spinoza · Ethica · [Ip29 · Ip15–16, Ip26–27](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit880>)

[Proposition schema · Ip29](../ETHICA.md#ip29)

> XXIX.

*Interpretive model*

holds existence in a case · does operation · assigned given determination

Uses [SPN-028](#spn-028) · [SPN-037](#spn-037)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ ∀ (u :
P1Action m D W) (x : X) (d : D), (m.actual x) ⟶ (u.assigned x d) ⟶ m.inOf x m.god ∧
∀ w, u.holds w x ∧ u.does w x d
```

[Lean 4 · p1Determinate](../../corpus/chapters/Spinoza.lean#L509)

```lean
theorem p1Determinate {X A E D W : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D)
    (actual : m.actual x) (act : u.assigned x d) :
    m.inOf x m.god ∧ ∀ w, u.holds w x ∧ u.does w x d
```

## SPN-043

**What a true idea can have as its object**

Benedictus de Spinoza · Ethica · [Ip30 · Ia6, Ip14–15](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit916>)

[Proposition schema · Ip30](../ETHICA.md#ip30)

> XXX.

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

[Lean 4 · p1Intellect](../../corpus/chapters/Spinoza.lean#L518)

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

[Proposition schema · Ip31](../ETHICA.md#ip31)

> XXXI.

*Conditional inference*

intellect actual mode of thought · follows consequence · Sub substance

Uses [SPN-001](#spn-001) · [SPN-020](#spn-020) · [SPN-025](#spn-025)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (f : P1Flow m) (intellect
: X), (m.actual intellect) ⟶ (m.Mode intellect) ⟶ f.follows intellect ∧ m.inOf
intellect m.god ∧ ¬ m.Sub intellect
```

[Lean 4 · p1NaturaNaturata](../../corpus/chapters/Spinoza.lean#L531)

```lean
theorem p1NaturaNaturata {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (intellect : X) (ex : m.actual intellect) (md : m.Mode intellect) :
    f.follows intellect ∧ m.inOf intellect m.god ∧ ¬ m.Sub intellect
```

## SPN-045

**A finite or infinite will requires a cause**

Benedictus de Spinoza · Ethica · [Ip32 · Id7, Ip23, Ip28](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit951>)

[Proposition schema · Ip32](../ETHICA.md#ip32)

> XXXII.

*Conditional inference*

free independent of other determinants · prior causal determination · infiniteWill case of thought

Uses [SPN-039](#spn-039)

**Formal logic**

```text
∀ (X : 𝒰) (o : P1Order X) (free : X ⟶ Prop), (∀ x, free x ⟶ ∀ y, o.prior y x ⟶ y =
x) ⟶ (∀ x, o.infinite x ⟶ ∃ y, y ≠ x ∧ o.prior y x) ⟶ ∀ (will : X), (o.finite will ∨
o.infinite will) ⟶ ¬ free will
```

[Lean 4 · p1Will](../../corpus/chapters/Spinoza.lean#L540)

```lean
theorem p1Will {X : Type} (o : P1Order X) (free : X → Prop)
    (independent : ∀ x, free x → ∀ y, o.prior y x → y = x)
    (infiniteWill : ∀ x, o.infinite x → ∃ y, y ≠ x ∧ o.prior y x)
    (will : X) (caseOf : o.finite will ∨ o.infinite will) : ¬ free will
```

## SPN-046

**A unique order under a functional dependence**

Benedictus de Spinoza · Ethica · [Ip33 · Ip11, Ip14, Ip29](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984>)

[Proposition schema · Ip33](../ETHICA.md#ip33)

> XXXIII.

*Interpretive model*

law order fixed by a substance · admissible candidate ordering · source attribution

Uses [SPN-018](#spn-018)

**Formal logic**

```text
∀ (X A E O : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (law : X ⟶ O)
(admissible : O ⟶ Prop), (∀ o, admissible o ⟶ ∃ x, m.Sub x ∧ m.conceivable x ∧ law x
= o) ⟶ ∀ o, admissible o ⟶ o = law m.god
```

[Lean 4 · p1SingleOrder](../../corpus/chapters/Spinoza.lean#L553)

```lean
theorem p1SingleOrder {X A E O : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (law : X → O) (admissible : O → Prop)
    (source : ∀ o, admissible o → ∃ x, m.Sub x ∧ m.conceivable x ∧ law x = o) :
    ∀ o, admissible o → o = law m.god
```

## SPN-047

**A single source with two admissible outputs**

Benedictus de Spinoza · Ethica · [Ip33 dem., dependence test](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984>)

[Proposition schema · Ip33](../ETHICA.md#ip33)

> XXXIII.

*Countermodel*

R source-to-order relation · Boolean values two distinct orders

Uses [SPN-024](#spn-024)

**Formal logic**

```text
P1Base (p1Sample false) ∧ (p1Sample false).Key ∧ ∃ R : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ o, ∃ x,
(p1Sample false).Sub x ∧ R x o) ∧ R true false ∧ R true true ∧ false ≠ true
```

[Lean 4 · p1ManyOrders](../../corpus/chapters/Spinoza.lean#L562)

```lean
theorem p1ManyOrders :
    P1Base (p1Sample false) ∧ (p1Sample false).Key ∧
    ∃ R : Bool → Bool → Prop, (∀ o, ∃ x, (p1Sample false).Sub x ∧ R x o) ∧
      R true false ∧ R true true ∧ false ≠ true
```

## SPN-048

**Power and essence by their causal range**

Benedictus de Spinoza · Ethica · [Ip34 · Ip11, Ip16c1](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1110>)

[Proposition schema · Ip34](../ETHICA.md#ip34)

> XXXIV.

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

[Lean 4 · p1PowerProfile](../../corpus/chapters/Spinoza.lean#L570)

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

[Proposition schema · Ip35](../ETHICA.md#ip35)

> XXXV.

*Conditional inference*

power domain of efficacy · holds existence under fixed causes

Uses [SPN-048](#spn-048)

**Formal logic**

```text
∀ (X A E D W : 𝒰) (m : P1Lang X A E) (f : P1Flow m) (u : P1Action m D W), (P1Base m)
⟶ ∀ (power : X ⟶ Prop), (∀ x, power x ↔ m.causes m.god x) ⟶ (∀ x, m.causes m.god x ⟶
f.field x) ⟶ ∀ (x : X), (power x) ⟶ ∀ w, u.holds w x
```

[Lean 4 · p1Power](../../corpus/chapters/Spinoza.lean#L582)

```lean
theorem p1Power {X A E D W : Type} {m : P1Lang X A E} (f : P1Flow m)
    (u : P1Action m D W) (h : P1Base m) (power : X → Prop)
    (acts : ∀ x, power x ↔ m.causes m.god x) (scope : ∀ x, m.causes m.god x → f.field x)
    (x : X) (possible : power x) : ∀ w, u.holds w x
```

## SPN-050

**From determinate expression to some effect**

Benedictus de Spinoza · Ethica · [Ip36 · Ip16, Ip25c, Ip34](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1123>)

[Proposition schema · Ip36](../ETHICA.md#ip36)

> XXXVI.

*Conditional inference*

productive efficacy of attribute expression · causes causal consequence

Uses [SPN-017](#spn-017) · [SPN-025](#spn-025) · [SPN-036](#spn-036)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ (P1Flow m) ⟶ (∀ y z, m.Sub
z ⟶ m.inOf y z ⟶ y ≠ z ⟶ ∃ a, m.attr z a ∧ m.express y a) ⟶ (∀ x a, m.attr m.god a ⟶
m.express x a ⟶ ∃ y, m.causes x y) ⟶ ∀ (x : X), (m.actual x) ⟶ ∃ y, m.causes x y
```

[Lean 4 · p1Effect](../../corpus/chapters/Spinoza.lean#L589)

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

> 80

*Conditional inference*

aim end pursued · lack unrealized good · need pursuit implies lack

**Formal logic**

```text
∀ (G : 𝒰) (aim lack : G ⟶ Prop), (∀ g, aim g ⟶ lack g) ⟶ (¬ ∃ g, lack g) ⟶ ¬ ∃ g,
aim g
```

[Lean 4 · p1End](../../corpus/chapters/Spinoza.lean#L600)

```lean
theorem p1End {G : Type} (aim lack : G → Prop)
    (need : ∀ g, aim g → lack g) (perfect : ¬ ∃ g, lack g) : ¬ ∃ g, aim g
```

## SPN-052

**The falling stone and an alleged intention**

Benedictus de Spinoza · Ethica · [I Appendix · Gebhardt II, 80–81](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#81>)

> 81

*Countermodel*

wind, passer, fall observed circumstances · purpose assigned intention · infer proposed rule

**Formal logic**

```text
∀ (V : 𝒰) (wind passer fall : V), ¬ ∃ infer : V ⟶ V ⟶ V ⟶ 𝔹, ∀ purpose : 𝔹, infer
wind passer fall = purpose
```

[Lean 4 · p1Stone](../../corpus/chapters/Spinoza.lean#L606)

```lean
theorem p1Stone {V : Type} (wind passer fall : V) :
    ¬ ∃ infer : V → V → V → Bool, ∀ purpose : Bool, infer wind passer fall = purpose
```

## SPN-053

**A particular thought and its attribute**

Benedictus de Spinoza · Ethica · [IIp1, demonstration from Ip25c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20I.%20Thought%20is%20an%20attribute%20of%20God%2C%20or%20God>)

[Proposition schema · IIp1](../ETHICA.md#iip1)

> I.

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

[Lean 4 · p2Aspect](../../corpus/chapters/Spinoza.lean#L618)

```lean
theorem p2Aspect {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (x : X) (a : A) (ex : m.actual x) (md : m.Mode x)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ b, m.attr z b ∧ m.express y b)
    (fixed : ∀ b, m.express x b → b = a) : m.attr m.god a
```

## SPN-054

**Thought and extension of one bearer**

Benedictus de Spinoza · Ethica · [IIp2, with IIp1 and IId1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20II.%20Extension%20is%20an%20attribute%20of%20God%2C%20or%20God>)

[Proposition schema · IIp2](../ETHICA.md#iip2)

> II.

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

[Lean 4 · p2Attributes](../../corpus/chapters/Spinoza.lean#L625)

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

[Proposition schema · IIp6](../ETHICA.md#iip6)

> VI.

*Conditional inference*

M modes under a description · tag attribute · needs conceptual dependence · cause determination

Used by [SPN-074](#spn-074)

**Formal logic**

```text
∀ (M A : 𝒰) (tag : M ⟶ A) (cause needs : M ⟶ M ⟶ Prop), (∀ x y, cause x y ⟶ needs y
x) ⟶ (∀ x y, needs y x ⟶ tag x = tag y) ⟶ ∀ x y, tag x ≠ tag y ⟶ ¬ cause x y
```

[Lean 4 · p2Within](../../corpus/chapters/Spinoza.lean#L636)

```lean
theorem p2Within {M A : Type} (tag : M → A) (cause needs : M → M → Prop)
    (dep : ∀ x y, cause x y → needs y x)
    (self : ∀ x y, needs y x → tag x = tag y) :
    ∀ x y, tag x ≠ tag y → ¬ cause x y
```

## SPN-056

**From causal order to the order of ideas**

Benedictus de Spinoza · Ethica · [IIp7, demonstration from Ia4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20VII.%20The%20order%20and%20connection%20of%20ideas%20is%20the>)

[Proposition schema · IIp7](../ETHICA.md#iip7)

> VII.

*Conditional inference*

idea corresponding idea · prior explanatory precedence · through dependence in conception

**Formal logic**

```text
∀ (X A E I : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (idea : X ⟶ I) (prior : I ⟶ I ⟶
Prop), (∀ x y, m.through y x ⟶ prior (idea x) (idea y)) ⟶ ∀ x y, m.causes x y ⟶
prior (idea x) (idea y)
```

[Lean 4 · p2Order](../../corpus/chapters/Spinoza.lean#L643)

```lean
theorem p2Order {X A E I : Type} {m : P1Lang X A E} (h : P1Base m)
    (idea : X → I) (prior : I → I → Prop)
    (read : ∀ x y, m.through y x → prior (idea x) (idea y)) :
    ∀ x y, m.causes x y → prior (idea x) (idea y)
```

## SPN-057

**A preserved order need not be reflected**

Benedictus de Spinoza · Ethica · [IIp7, demonstration and scholium](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20VII.%20The%20order%20and%20connection%20of%20ideas%20is%20the>)

[Proposition schema · IIp7](../ETHICA.md#iip7)

> VII.

*Countermodel*

C order with one causal pair · D strict numerical order · numbers index candidates

**Formal logic**

```text
∃ C D : ℕ ⟶ ℕ ⟶ Prop, C 0 1 ∧ (∀ x y, C x y ⟶ D x y) ∧ D 0 2 ∧ ¬ C 0 2
```

[Lean 4 · p2OrderGap](../../corpus/chapters/Spinoza.lean#L649)

```lean
theorem p2OrderGap :
    ∃ C D : Nat → Nat → Prop, C 0 1 ∧
      (∀ x y, C x y → D x y) ∧ D 0 2 ∧ ¬ C 0 2
```

## SPN-058

**Human existence and substantial being**

Benedictus de Spinoza · Ethica · [IIp10, via Ip7 and IIa1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20X.%20The%20being%20of%20substance%20does%20not%20appertain%20to>)

[Proposition schema · IIp10](../ETHICA.md#iip10)

> X.

*Conditional inference*

x a human candidate · Sub substantial being · entailsBeing existence implied by essence

Uses [SPN-009](#spn-009)

Used by [SPN-059](#spn-059)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (x : X), (¬ m.entailsBeing x) ⟶ ¬
m.Sub x
```

[Lean 4 · p2Human](../../corpus/chapters/Spinoza.lean#L658)

```lean
theorem p2Human {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (x : X)
    (human : ¬ m.entailsBeing x) : ¬ m.Sub x
```

## SPN-059

**A human individual as a dependent mode**

Benedictus de Spinoza · Ethica · [IIp10c, with Ip15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20X.%20The%20being%20of%20substance%20does%20not%20appertain%20to>)

[Proposition schema · IIp10](../ETHICA.md#iip10)

> X.

*Conditional inference*

division substance or mode · inOf inherence · through dependence in conception

Uses [SPN-019](#spn-019) · [SPN-058](#spn-058)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (x : X), (¬
m.entailsBeing x) ⟶ (m.actual x) ⟶ m.Mode x ∧ m.inOf x m.god ∧ m.through x m.god
```

[Lean 4 · p2HumanMode](../../corpus/chapters/Spinoza.lean#L662)

```lean
theorem p2HumanMode {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (x : X) (human : ¬ m.entailsBeing x) (ex : m.actual x) :
    m.Mode x ∧ m.inOf x m.god ∧ m.through x m.god
```

## SPN-060

**The finite object of the constitutive idea**

Benedictus de Spinoza · Ethica · [IIp11, demonstration](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XI.%20The%20first%20element%2C%20which%20constitutes%20the%20actual%20being>)

[Proposition schema · IIp11](../ETHICA.md#iip11)

> XI.

*Conditional inference*

obj object of the idea constituting this mind · N necessary human existence · infinite infinite object

Used by [SPN-061](#spn-061)

**Formal logic**

```text
∀ (X : 𝒰) (obj actual infinite : X ⟶ Prop), (∃ x, obj x) ⟶ (∀ x, obj x ⟶ actual x) ⟶
∀ (N : Prop), (¬ N) ⟶ (∀ x, obj x ⟶ infinite x ⟶ N) ⟶ ∃ x, obj x ∧ actual x ∧ ¬
infinite x
```

[Lean 4 · p2Object](../../corpus/chapters/Spinoza.lean#L670)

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

[Proposition schema · IIp13](../ETHICA.md#iip13)

> XIII.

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

[Lean 4 · p2Body](../../corpus/chapters/Spinoza.lean#L678)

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

[Proposition schema · IIp16](../ETHICA.md#iip16)

> XVI.

*Conditional inference*

b affected body · x affecting body · j affection · involves involvement in its idea

Used by [SPN-088](#spn-088)

**Formal logic**

```text
∀ (X J : 𝒰) (b x : X) (j : J) (fromBody involves : J ⟶ X ⟶ Prop), (fromBody j b ∧
fromBody j x) ⟶ (∀ e y, fromBody e y ⟶ involves e y) ⟶ involves j b ∧ involves j x
```

[Lean 4 · p2Joint](../../corpus/chapters/Spinoza.lean#L700)

```lean
theorem p2Joint {X J : Type} (b x : X) (j : J)
    (fromBody involves : J → X → Prop) (joint : fromBody j b ∧ fromBody j x)
    (a4 : ∀ e y, fromBody e y → involves e y) : involves j b ∧ involves j x
```

## SPN-063

**Recall through a reinstated bodily disposition**

Benedictus de Spinoza · Ethica · [IIp18, with IIp17c and IIp18s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XVIII.%20If%20the%20human%20body%20has%20once%20been%20affected>)

[Proposition schema · IIp18](../ETHICA.md#iip18)

> XVIII.

*Interpretive model*

link earlier co-affection · cue present image · trace bodily disposition · recall represented again

Used by [SPN-086](#spn-086)

**Formal logic**

```text
∀ (T : 𝒰) (link : T ⟶ T ⟶ Prop) (cue trace recall : T ⟶ Prop) (x y : T), (link x y)
⟶ (cue x) ⟶ (∀ z, cue z ⟶ trace z) ⟶ (∀ u v, link u v ⟶ trace u ⟶ trace v) ⟶ (∀ z,
trace z ⟶ recall z) ⟶ recall y
```

[Lean 4 · p2Memory](../../corpus/chapters/Spinoza.lean#L706)

```lean
theorem p2Memory {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z) : recall y
```

## SPN-064

**Perceiving the ideas of bodily affections**

Benedictus de Spinoza · Ethica · [IIp23, positive argument using IIp22](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XXIII.%20The%20mind%20does%20not%20know%20itself%2C%20except%20in>)

[Proposition schema · IIp23](../ETHICA.md#iip23)

> XXIII.

*Conditional inference*

aff bodily modification · perceived its idea · reflected idea of that idea · self self-awareness

Used by [SPN-084](#spn-084)

**Formal logic**

```text
∀ (J : 𝒰) (aff perceived reflected : J ⟶ Prop) (self : Prop), (∃ j, aff j) ⟶ (∀ j,
aff j ⟶ perceived j) ⟶ (∀ j, perceived j ⟶ reflected j) ⟶ (∀ j, aff j ⟶ reflected j
⟶ self) ⟶ self ∧ ∃ j, aff j ∧ perceived j ∧ reflected j
```

[Lean 4 · p2Reflexive](../../corpus/chapters/Spinoza.lean#L712)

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

[Proposition schema · IIp34](../ETHICA.md#iip34)

> XXXIV.

*Conditional inference*

A adequate in this mind · G adequate in God insofar as constituting this mind · T true

Used by [SPN-069](#spn-069) · [SPN-070](#spn-070)

**Formal logic**

```text
∀ (A G T : Prop), (A ⟶ G) ⟶ (G ⟶ T) ⟶ A ⟶ T
```

[Lean 4 · p2True](../../corpus/chapters/Spinoza.lean#L722)

```lean
theorem p2True (A G T : Prop) (mind : A → G) (divine : G → T) : A → T
```

## SPN-066

**The apparent distance of the sun after correction**

Benedictus de Spinoza · Ethica · [IIp35s, with IIp17s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XXXV.%20Falsity%20consists%20in%20the%20privation%20of%20knowledge%2C%20which>)

[Proposition schema · IIp35](../ETHICA.md#iip35)

> XXXV.

*Interpretive model*

image appearance of nearness · corrected true distance learned · false and true earlier and later

Used by [SPN-067](#spn-067)

**Formal logic**

```text
∀ (image corrected : 𝔹 ⟶ Prop), (∀ t, image t) ⟶ (¬ corrected false) ⟶ (corrected
true) ⟶ (image false ∧ ¬ corrected false) ∧ (image true ∧ corrected true)
```

[Lean 4 · p2sun](../../corpus/chapters/Spinoza.lean#L726)

```lean
theorem p2sun (image corrected : Bool → Prop) (seeing : ∀ t, image t)
    (before : ¬ corrected false) (after : corrected true) :
    (image false ∧ ¬ corrected false) ∧ (image true ∧ corrected true)
```

## SPN-067

**No test of correction from apparent nearness alone**

Benedictus de Spinoza · Ethica · [IIp35s, solar example](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XXXV.%20Falsity%20consists%20in%20the%20privation%20of%20knowledge%2C%20which>)

[Proposition schema · IIp35](../ETHICA.md#iip35)

> XXXV.

*Countermodel*

F proposed decision from a single appearance · corrected knowledge of true distance

Uses [SPN-066](#spn-066)

**Formal logic**

```text
∀ (image corrected : 𝔹 ⟶ Prop), (∀ t, image t) ⟶ (¬ corrected false) ⟶ (corrected
true) ⟶ (¬ ∃ F : Prop ⟶ Prop, ∀ t, F (image t) ↔ ¬ corrected t)
```

[Lean 4 · p2ImageTest](../../corpus/chapters/Spinoza.lean#L731)

```lean
theorem p2ImageTest (image corrected : Bool → Prop) (seeing : ∀ t, image t)
    (before : ¬ corrected false) (after : corrected true) :
    ¬ ∃ F : Prop → Prop, ∀ t, F (image t) ↔ ¬ corrected t
```

## SPN-068

**Finite consequences of a common notion**

Benedictus de Spinoza · Ethica · [IIp40, with IIp38 and IIp40s1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XL.%20Whatsoever%20ideas%20in%20the%20mind%20follow%20from%20ideas>)

[Proposition schema · IIp40](../ETHICA.md#iip40)

> XL.

*Interpretive model*

equalPart equally in part and whole · R consequence within this mind · P2Path n successive steps

Used by [SPN-076](#spn-076)

**Formal logic**

```text
∀ (I : 𝒰) (common equalPart adequate : I ⟶ Prop) (R : I ⟶ I ⟶ Prop), (∀ i, common i
⟶ equalPart i ⟶ adequate i) ⟶ (∀ i j, R i j ⟶ adequate i ⟶ adequate j) ⟶ ∀ (i : I),
(common i) ⟶ (equalPart i) ⟶ ∀ (n : ℕ), ∀ j, P2Path R i n j ⟶ adequate j
```

[Lean 4 · p2Common](../../corpus/chapters/Spinoza.lean#L745)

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

[Proposition schema · IIp41](../ETHICA.md#iip41)

> XLI.

*Conditional inference*

F first kind · S reason · U intuitive knowledge · A adequate · G adequate in God through this mind · T true

Uses [SPN-065](#spn-065)

**Formal logic**

```text
∀ (F S U A G T : Prop), (F ∨ S ∨ U) ⟶ (S ∨ U ⟶ A) ⟶ (A ⟶ G) ⟶ (G ⟶ T) ⟶ ((S ∨ U) ⟶
T) ∧ (¬ T ⟶ F)
```

[Lean 4 · p2Higher](../../corpus/chapters/Spinoza.lean#L759)

```lean
theorem p2Higher (F S U A G T : Prop)
    (division : F ∨ S ∨ U) (higher : S ∨ U → A)
    (mind : A → G) (divine : G → T) : ((S ∨ U) → T) ∧ (¬ T → F)
```

## SPN-070

**Knowing that one knows**

Benedictus de Spinoza · Ethica · [IIp43, demonstration via IIp34](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XLIII.%20He%2C%20who%20has%20a%20true%20idea%2C%20simultaneously%20knows>)

[Proposition schema · IIp43](../ETHICA.md#iip43)

> XLIII.

*Conditional inference*

A adequate · G adequate in God through this mind · T true · again idea of an idea

Uses [SPN-065](#spn-065)

Used by [SPN-089](#spn-089)

**Formal logic**

```text
∀ (I : 𝒰) (A G T : I ⟶ Prop) (again : I ⟶ I), (∀ i, A i ⟶ G i) ⟶ (∀ i, G i ⟶ T i) ⟶
(∀ i, G i ⟶ A (again i)) ⟶ ∀ (i : I), (A i) ⟶ T i ∧ A (again i) ∧ T (again i)
```

[Lean 4 · p2Certainty](../../corpus/chapters/Spinoza.lean#L765)

```lean
theorem p2Certainty {I : Type} (A G T : I → Prop) (again : I → I)
    (mind : ∀ i, A i → G i) (divine : ∀ i, G i → T i)
    (reflect : ∀ i, G i → A (again i)) (i : I) (a : A i) :
    T i ∧ A (again i) ∧ T (again i)
```

## SPN-071

**Particular affirmations and ideas**

Benedictus de Spinoza · Ethica · [IIp49, demonstration with IId2](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XLIX.%20There%20is%20in%20the%20mind%20no%20volition%20or>)

[Proposition schema · IIp49](../ETHICA.md#iip49)

> XLIX.

*Conditional inference*

assent singular affirmation · needs cannot be or be conceived without · identify mutual dependence as identity

**Formal logic**

```text
∀ (X : 𝒰) (idea assent : X ⟶ Prop) (needs : X ⟶ X ⟶ Prop), (∀ x, assent x ⟶ ∃ y,
idea y ∧ needs x y ∧ needs y x) ⟶ (∀ x y, needs x y ⟶ needs y x ⟶ x = y) ⟶ ∀ x,
assent x ⟶ idea x
```

[Lean 4 · p2Volition](../../corpus/chapters/Spinoza.lean#L773)

```lean
theorem p2Volition {X : Type} (idea assent : X → Prop) (needs : X → X → Prop)
    (paired : ∀ x, assent x → ∃ y, idea y ∧ needs x y ∧ needs y x)
    (identify : ∀ x y, needs x y → needs y x → x = y) :
    ∀ x, assent x → idea x
```

## SPN-072

**Mutual dependence without identity**

Benedictus de Spinoza · Ethica · [IIp49, test of the identity step](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap02:~:text=PROP.%20XLIX.%20There%20is%20in%20the%20mind%20no%20volition%20or>)

[Proposition schema · IIp49](../ETHICA.md#iip49)

> XLIX.

*Countermodel*

idea and assent distinct singleton classes · needs reciprocal dependence between them

**Formal logic**

```text
∃ idea assent : 𝔹 ⟶ Prop, ∃ needs : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ x, assent x ⟶ ∃ y, idea y ∧
needs x y ∧ needs y x) ∧ ∃ x, assent x ∧ ¬ idea x
```

[Lean 4 · p2VolitionGap](../../corpus/chapters/Spinoza.lean#L781)

```lean
theorem p2VolitionGap :
    ∃ idea assent : Bool → Prop, ∃ needs : Bool → Bool → Prop,
      (∀ x, assent x → ∃ y, idea y ∧ needs x y ∧ needs y x) ∧
      ∃ x, assent x ∧ ¬ idea x
```

## SPN-073

**What an idea produces through a mind**

Benedictus de Spinoza · Ethica · [IIIp1, with IIId1–2 and Ip36](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20I.%20Our%20mind%20is%20in%20certain%20cases%20active%2C%20and>)

[Proposition schema · IIIp1](../ETHICA.md#iiip1)

> I.

*Conditional inference*

A adequate idea · follows effect · whole mind as adequate cause · part mind as partial cause

Used by [SPN-076](#spn-076)

**Formal logic**

```text
∀ (I J : 𝒰) (A : I ⟶ Prop) (follows : I ⟶ J ⟶ Prop) (whole part : J ⟶ Prop), (∀ i, ∃
j, follows i j) ⟶ (∀ i j, follows i j ⟶ A i ⟶ whole j) ⟶ (∀ i j, follows i j ⟶ ¬ A i
⟶ part j) ⟶ ∀ i, ∃ j, follows i j ∧ (A i ⟶ whole j) ∧ (¬ A i ⟶ part j)
```

[Lean 4 · p3Effects](../../corpus/chapters/Spinoza.lean#L793)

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

[Proposition schema · IIIp2](../ETHICA.md#iiip2)

> II.

*Conditional inference*

tag attribute of expression · cause determination · needs dependence in explanation

Uses [SPN-055](#spn-055)

**Formal logic**

```text
∀ (M A : 𝒰) (tag : M ⟶ A) (cause needs : M ⟶ M ⟶ Prop), (∀ x y, cause x y ⟶ needs y
x) ⟶ (∀ x y, needs y x ⟶ tag x = tag y) ⟶ ∀ (mind body : M), (tag mind ≠ tag body) ⟶
¬ cause mind body ∧ ¬ cause body mind
```

[Lean 4 · p3Distinct](../../corpus/chapters/Spinoza.lean#L803)

```lean
theorem p3Distinct {M A : Type} (tag : M → A) (cause needs : M → M → Prop)
    (dep : ∀ x y, cause x y → needs y x)
    (self : ∀ x y, needs y x → tag x = tag y)
    (mind body : M) (diff : tag mind ≠ tag body) :
    ¬ cause mind body ∧ ¬ cause body mind
```

## SPN-075

**Adequate and inadequate sources of a determination**

Benedictus de Spinoza · Ethica · [IIIp3, with IIIp1](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20III.%20The%20activities%20of%20the%20mind%20arise%20solely%20from>)

[Proposition schema · IIIp3](../ETHICA.md#iiip3)

> III.

*Conditional inference*

A adequate · I inadequate · Act active · Pass passive · split exhaustive alternatives in one respect

Used by [SPN-096](#spn-096) · [SPN-105](#spn-105)

**Formal logic**

```text
∀ (A I Act Pass : Prop), (A ∨ I) ⟶ (A ⟶ ¬ I) ⟶ (Act ⟶ ¬ Pass) ⟶ (A ⟶ Act) ⟶ (I ⟶
Pass) ⟶ ((Act ↔ A) ∧ (Pass ↔ I))
```

[Lean 4 · p3source](../../corpus/chapters/Spinoza.lean#L811)

```lean
theorem p3source (A I Act Pass : Prop) (split : A ∨ I) (excl : A → ¬ I)
    (types : Act → ¬ Pass) (doing : A → Act) (suffering : I → Pass) :
    (Act ↔ A) ∧ (Pass ↔ I)
```

## SPN-076

**From a common notion to an adequately caused effect**

Benedictus de Spinoza · Ethica · [IIIp1, application of IIp38 and IIp40](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20I.%20Our%20mind%20is%20in%20certain%20cases%20active%2C%20and>)

[Proposition schema · IIIp1](../ETHICA.md#iiip1)

> I.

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

[Lean 4 · p3CommonAction](../../corpus/chapters/Spinoza.lean#L821)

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

[Proposition schema · IIIp4](../ETHICA.md#iiip4)

> IV.

*Conditional inference*

E affirmation of this essence · inside internal ground · kills destructive cause

Used by [SPN-078](#spn-078) · [SPN-082](#spn-082) · [SPN-083](#spn-083)

**Formal logic**

```text
∀ (C : 𝒰) (inside kills : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶ kills c ⟶ ¬
E) ⟶ ∀ c, kills c ⟶ ¬ inside c
```

[Lean 4 · p3External](../../corpus/chapters/Spinoza.lean#L836)

```lean
theorem p3External {C : Type} (inside kills : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E) :
    ∀ c, kills c → ¬ inside c
```

## SPN-078

**Destructive opposition and coexistence**

Benedictus de Spinoza · Ethica · [IIIp5, with IIIp4](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20V.%20Things%20are%20naturally%20contrary%2C%20that%20is%2C%20cannot%20exist>)

[Proposition schema · IIIp5](../ETHICA.md#iiip5)

> V.

*Conditional inference*

together capable of coexisting in one subject in this respect · inside internal · kills destructive

Uses [SPN-077](#spn-077)

Used by [SPN-079](#spn-079)

**Formal logic**

```text
∀ (C : 𝒰) (inside kills together : C ⟶ Prop) (E : Prop), (E) ⟶ (∀ c, inside c ⟶
kills c ⟶ ¬ E) ⟶ (∀ c, together c ⟶ inside c) ⟶ ∀ c, kills c ⟶ ¬ together c
```

[Lean 4 · p3Contrary](../../corpus/chapters/Spinoza.lean#L841)

```lean
theorem p3Contrary {C : Type} (inside kills together : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) :
    ∀ c, kills c → ¬ together c
```

## SPN-079

**The positive step to striving**

Benedictus de Spinoza · Ethica · [IIIp6, with IIIp4–5 and Ip25c, Ip34](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20VI.%20Everything%2C%20in%20so%20far%20as%20it%20is%20in>)

[Proposition schema · IIIp6](../ETHICA.md#iiip6)

> VI.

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

[Lean 4 · p3Conatus](../../corpus/chapters/Spinoza.lean#L848)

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

[Proposition schema · IIIp6](../ETHICA.md#iiip6)

> VI.

*Countermodel*

power attributed power · together coexistence · kills destructive · resists active opposition

**Formal logic**

```text
∃ power : Prop, ∃ inside kills together resists : 𝔹 ⟶ Prop, power ∧ (∀ c, kills c ⟶
¬ inside c) ∧ (∀ c, together c ⟶ inside c) ∧ (∀ c, kills c ⟶ ¬ together c) ∧ (∃ c,
together c) ∧ ∃ c, kills c ∧ ¬ resists c
```

[Lean 4 · p3ConatusGap](../../corpus/chapters/Spinoza.lean#L855)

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

[Proposition schema · IIIp7](../ETHICA.md#iiip7)

> VII.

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

[Lean 4 · p3Essence](../../corpus/chapters/Spinoza.lean#L865)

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

[Proposition schema · IIIp8](../ETHICA.md#iiip8)

> VIII.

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

[Lean 4 · p3Indefinite](../../corpus/chapters/Spinoza.lean#L878)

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

[Proposition schema · IIIp8](../ETHICA.md#iiip8)

> VIII.

*Countermodel*

alive existence at a time · deadline intrinsic endpoint · inside and kills types of cause

Uses [SPN-077](#spn-077) · [SPN-082](#spn-082)

**Formal logic**

```text
∃ alive deadline : ℕ ⟶ Prop, ∃ inside kills : 𝔹 ⟶ Prop, (¬ ∃ t, deadline t) ∧ (∀ c,
kills c ⟶ ¬ inside c) ∧ (∀ t, alive t ⟶ ¬ alive (t+1) ⟶ ∃ c, kills c ∧ ¬ inside c) ∧
alive 0 ∧ ¬ alive 1
```

[Lean 4 · p3FiniteLife](../../corpus/chapters/Spinoza.lean#L887)

```lean
theorem p3FiniteLife :
    ∃ alive deadline : Nat → Prop, ∃ inside kills : Bool → Prop,
      (¬ ∃ t, deadline t) ∧ (∀ c, kills c → ¬ inside c) ∧
      (∀ t, alive t → ¬ alive (t+1) → ∃ c, kills c ∧ ¬ inside c) ∧ alive 0 ∧ ¬ alive 1
```

## SPN-084

**Awareness of one's striving**

Benedictus de Spinoza · Ethica · [IIIp9, via IIIp7 and IIp23](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20IX.%20The%20mind%2C%20both%20in%20so%20far%20as%20it>)

[Proposition schema · IIIp9](../ETHICA.md#iiip9)

> IX.

*Conditional inference*

aware awareness of a power · reflected idea of an affection's idea · effort striving · essence actual essence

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

[Lean 4 · p3Awareness](../../corpus/chapters/Spinoza.lean#L900)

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

[Proposition schema · IIIp11](../ETHICA.md#iiip11)

> XI.

*Interpretive model*

gain strict bodily increase · increase corresponding rise in thinking power · image mental expression

**Formal logic**

```text
∀ (B M : 𝒰) (image : B ⟶ M) (gain : B ⟶ B ⟶ Prop) (increase : M ⟶ M ⟶ Prop), (∀ x y,
gain x y ⟶ increase (image x) (image y)) ⟶ ∀ (x y : B), (gain x y ∨ gain y x) ⟶
increase (image x) (image y) ∨ increase (image y) (image x)
```

[Lean 4 · p3Transition](../../corpus/chapters/Spinoza.lean#L917)

```lean
theorem p3Transition {B M : Type} (image : B → M) (gain : B → B → Prop)
    (increase : M → M → Prop) (parallel : ∀ x y, gain x y → increase (image x) (image y))
    (x y : B) (change : gain x y ∨ gain y x) :
    increase (image x) (image y) ∨ increase (image y) (image x)
```

## SPN-086

**Co-affection and the return of an affect**

Benedictus de Spinoza · Ethica · [IIIp14, with IIp18](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20XIV.%20If%20the%20mind%20has%20once%20been%20affected%20by>)

[Proposition schema · IIIp14](../ETHICA.md#iiip14)

> XIV.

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

[Lean 4 · p3Association](../../corpus/chapters/Spinoza.lean#L923)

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

[Proposition schema · IIIp15](../ETHICA.md#iiip15)

> XV.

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

[Lean 4 · p3Accident](../../corpus/chapters/Spinoza.lean#L930)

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

[Proposition schema · IIIp27](../ETHICA.md#iiip27)

> XXVII.

*Interpretive model*

b our body · x similar other · prior prior feeling toward the other · imitate corresponding affect

Uses [SPN-062](#spn-062)

**Formal logic**

```text
∀ (X J : 𝒰) (b x : X) (j : J) (fromBody involves : J ⟶ X ⟶ Prop), (fromBody j b ∧
fromBody j x) ⟶ (∀ e y, fromBody e y ⟶ involves e y) ⟶ ∀ (similar : X ⟶ X ⟶ Prop)
(prior : X ⟶ Prop), (similar b x) ⟶ (¬ prior x) ⟶ ∀ (imitate : J ⟶ Prop), (∀ e,
involves e b ⟶ involves e x ⟶ similar b x ⟶ ¬ prior x ⟶ imitate e) ⟶ imitate j
```

[Lean 4 · p3Imitation](../../corpus/chapters/Spinoza.lean#L940)

```lean
theorem p3Imitation {X J : Type} (b x : X) (j : J)
    (fromBody involves : J → X → Prop) (joint : fromBody j b ∧ fromBody j x)
    (a4 : ∀ e y, fromBody e y → involves e y)
    (similar : X → X → Prop) (prior : X → Prop) (like : similar b x) (neutral : ¬ prior x)
    (imitate : J → Prop)
    (echo : ∀ e, involves e b → involves e x → similar b x → ¬ prior x → imitate e) :
    imitate j
```

## SPN-089

**Joy in contemplating one's activity**

Benedictus de Spinoza · Ethica · [IIIp58, with IIIp53 and IIp43](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=PROP.%20LVIII.%20Besides%20pleasure%20and%20desire%2C%20which%20are%20passivities%20or>)

[Proposition schema · IIIp58](../ETHICA.md#iiip58)

> LVIII.

*Conditional inference*

again reflexive idea · A adequate · G adequate through this mind · T true · active active consideration · joy transition to greater perfection

Uses [SPN-070](#spn-070)

**Formal logic**

```text
∀ (I : 𝒰) (A G T : I ⟶ Prop) (again : I ⟶ I), (∀ i, A i ⟶ G i) ⟶ (∀ i, G i ⟶ T i) ⟶
(∀ i, G i ⟶ A (again i)) ⟶ ∀ (i : I), (A i) ⟶ ∀ (active joy : I ⟶ Prop), (∀ j, A j ⟶
active j) ⟶ (∀ j, T (again j) ⟶ joy j) ⟶ ∃ j, active j ∧ joy j
```

[Lean 4 · p3ActiveJoy](../../corpus/chapters/Spinoza.lean#L950)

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

[Proposition schema · IIIp59](../ETHICA.md#iiip59)

> LIX.

*Conditional inference*

act active in this respect · joy transition to greater perfection · desire appetite with awareness · pain sadness · loss diminished thinking power

**Formal logic**

```text
∀ (F : 𝒰) (act joy desire pain loss : F ⟶ Prop), (∀ x, joy x ∨ desire x ∨ pain x) ⟶
(∀ x, pain x ⟶ loss x) ⟶ (∀ x, act x ⟶ ¬ loss x) ⟶ ∀ x, act x ⟶ joy x ∨ desire x
```

[Lean 4 · p3ActiveKinds](../../corpus/chapters/Spinoza.lean#L958)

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

[Proposition schema · IVp3](../ETHICA.md#ivp3)

> III.

*Conditional inference*

R x y means y exceeds x in power · P4Chain a sequence of n successive comparisons

**Formal logic**

```text
∀ (X : 𝒰) (R : X ⟶ X ⟶ Prop), (∀ x, ∃ y, R x y) ⟶ ∀ (x : X) (n : ℕ), ∃ y, P4Chain R
x n y
```

[Lean 4 · p4outside](../../corpus/chapters/Spinoza.lean#L978)

```lean
theorem p4outside {X : Type} (R : X → X → Prop) (next : ∀ x, ∃ y, R x y)
    (x : X) (n : Nat) : ∃ y, P4Chain R x n y
```

## SPN-092

**Bodily opposition and the force of a checking affect**

Benedictus de Spinoza · Ethica · [IVp7 and corollary, IIp12, IIIp5](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20VII.%20An%20emotion%20can%20only%20be%20controlled%20or%20destroyed%20by%20another%20emotion>)

[Proposition schema · IVp7](../ETHICA.md#ivp7)

> VII.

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

[Lean 4 · p4check](../../corpus/chapters/Spinoza.lean#L988)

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

[Proposition schema · IVp14](../ETHICA.md#ivp14)

> XIV.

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

[Lean 4 · p4truth](../../corpus/chapters/Spinoza.lean#L999)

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

[Proposition schema · IVp15](../ETHICA.md#ivp15)

> XV.

*Interpretive model*

d desire from knowledge · limit bound on its force · e competing desire · checks effective restraint

**Formal logic**

```text
∀ (F : 𝒰) (intensity : F ⟶ ℕ) (opposes checks : F ⟶ F ⟶ Prop) (limit : ℕ) (d : F),
(intensity d ≤ limit) ⟶ (∃ e, opposes e d ∧ limit < intensity e) ⟶ (∀ i j, opposes i
j ⟶ intensity j < intensity i ⟶ checks i j) ⟶ ∃ e, intensity d < intensity e ∧
checks e d
```

[Lean 4 · p4overcome](../../corpus/chapters/Spinoza.lean#L1011)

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

[Proposition schema · IVp7](../ETHICA.md#ivp7)

> VII.

*Countermodel*

O opposition · C checks · j < i greater force of i

**Formal logic**

```text
∃ O C : ℕ ⟶ ℕ ⟶ Prop, (∀ i j, C i j ⟶ O i j ∧ j < i) ∧ (∃ i j, C i j) ∧ (∃ i j, O i
j ∧ j < i ∧ ¬ C i j)
```

[Lean 4 · p4forceGap](../../corpus/chapters/Spinoza.lean#L1020)

```lean
theorem p4forceGap :
    ∃ O C : Nat → Nat → Prop, (∀ i j, C i j → O i j ∧ j < i) ∧
      (∃ i j, C i j) ∧ (∃ i j, O i j ∧ j < i ∧ ¬ C i j)
```

## SPN-096

**Virtue and an adequate determination**

Benedictus de Spinoza · Ethica · [IVp23, IVd8, IIIp1 and IIIp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXIII.%20Man%2C%20in%20so%20far%20as%20he%20is%20determined%20to%20a%20particular>)

[Proposition schema · IVp23](../ETHICA.md#ivp23)

> XXIII.

*Conditional inference*

m one determination considered in a single respect · d8 virtue as exercise of one's own power

Uses [SPN-075](#spn-075)

Used by [SPN-097](#spn-097) · [SPN-124](#spn-124)

**Formal logic**

```text
∀ (m : P4Motive), ((m.virtue ↔ m.adequate) ∧ (m.inadequate ⟶ ¬ m.virtue))
```

[Lean 4 · p4virtue](../../corpus/chapters/Spinoza.lean#L1043)

```lean
theorem p4virtue (m : P4Motive) :
    (m.virtue ↔ m.adequate) ∧ (m.inadequate → ¬ m.virtue)
```

## SPN-097

**Reason and the pursuit of one's true interest**

Benedictus de Spinoza · Ethica · [IVp24, IVp22c, IIIp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXIV.%20To%20act%20absolutely%20in%20obedience%20to%20virtue%20is%20in%20us%20the>)

[Proposition schema · IVp24](../ETHICA.md#ivp24)

> XXIV.

*Conditional inference*

m determination · reason guidance by understanding · interest pursuit of one's own utility

Uses [SPN-096](#spn-096)

Used by [SPN-101](#spn-101) · [SPN-103](#spn-103)

**Formal logic**

```text
∀ (m : P4Motive) (reason interest : Prop), (reason ↔ m.adequate) ⟶ (m.virtue ⟶
interest) ⟶ (m.virtue ↔ reason ∧ interest)
```

[Lean 4 · p4reason](../../corpus/chapters/Spinoza.lean#L1049)

```lean
theorem p4reason (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest) :
    m.virtue ↔ reason ∧ interest
```

## SPN-098

**Knowing God as the highest cognitive good**

Benedictus de Spinoza · Ethica · [IVp28, IVp26–27, Ip15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXVIII.%20The%20mind%27s%20highest%20good%20is%20the%20knowledge%20of%20God%2C%20and%20the>)

[Proposition schema · IVp28](../ETHICA.md#ivp28)

> XXVIII.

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

[Lean 4 · p4highest](../../corpus/chapters/Spinoza.lean#L1057)

```lean
theorem p4highest {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (below : X → X → Prop) (knowable : m.conceivable m.god)
    (rank : ∀ x y, m.conceivable x → m.through x y → below x y) :
    m.conceivable m.god ∧ ∀ x, m.conceivable x → below x m.god
```

## SPN-099

**One highest good available to all**

Benedictus de Spinoza · Ethica · [IVp36, IVp28, IIp47](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20XXXVI.%20The%20highest%20good%20of%20those%20who%20follow%20virtue%20is%20common%20to>)

[Proposition schema · IVp36](../ETHICA.md#ivp36)

> XXXVI.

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

[Lean 4 · p4shared](../../corpus/chapters/Spinoza.lean#L1063)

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

[Proposition schema · IVp35](../ETHICA.md#ivp35)

> XXXV.

*Conditional inference*

H persons · D deeds · judges deems good · humanGood good for human nature · helps useful to a person

**Formal logic**

```text
∀ (H D : 𝒰) (reason : H ⟶ Prop) (does : H ⟶ D ⟶ Prop) (judges : H ⟶ D ⟶ Prop)
(humanGood : D ⟶ Prop) (helps : D ⟶ H ⟶ Prop), (∀ a d, reason a ⟶ does a d ⟶ judges
a d) ⟶ (∀ a d, reason a ⟶ judges a d ⟶ humanGood d) ⟶ (∀ d, humanGood d ⟶ ∀ b, helps
d b) ⟶ ∀ a b d, reason a ⟶ does a d ⟶ helps d b
```

[Lean 4 · p4agreement](../../corpus/chapters/Spinoza.lean#L1071)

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

[Proposition schema · IVp37](../ETHICA.md#ivp37)

> XXXVII.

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

[Lean 4 · p4others](../../corpus/chapters/Spinoza.lean#L1079)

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

[Proposition schema · IVp36](../ETHICA.md#ivp36)

> XXXVI.

*Countermodel*

canKnow a g agent a can know g · wantsFor a b agent a wants the good for b

**Formal logic**

```text
∃ canKnow wantsFor : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ a, canKnow a true) ∧ (∀ a, wantsFor a a) ∧ ¬
(∀ a b, wantsFor a b)
```

[Lean 4 · p4shareGap](../../corpus/chapters/Spinoza.lean#L1089)

```lean
theorem p4shareGap :
    ∃ canKnow wantsFor : Bool → Bool → Prop,
      (∀ a, canKnow a true) ∧ (∀ a, wantsFor a a) ∧ ¬ (∀ a b, wantsFor a b)
```

## SPN-103

**Common law without fear as motive**

Benedictus de Spinoza · Ethica · [IVp73, IVp37s2 and IVp63](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap04:~:text=PROP.%20LXXIII.%20The%20man%2C%20who%20is%20guided%20by%20reason%2C%20is%20more%20free%20in>)

[Proposition schema · IVp73](../ETHICA.md#ivp73)

> LXXIII.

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

[Lean 4 · p4citizen](../../corpus/chapters/Spinoza.lean#L1095)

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

[Proposition schema · IVp73](../ETHICA.md#ivp73)

> LXXIII.

*Interpretive model*

alone and civic activities within power in solitude and civil association · D activities

**Formal logic**

```text
∀ (D : 𝒰) (alone civic : D ⟶ Prop), (∀ d, alone d ⟶ civic d) ⟶ (∃ d, civic d ∧ ¬
alone d) ⟶ (∀ d, alone d ⟶ civic d) ∧ ¬ (∀ d, civic d ⟶ alone d)
```

[Lean 4 · p4civilPower](../../corpus/chapters/Spinoza.lean#L1111)

```lean
theorem p4civilPower {D : Type} (alone civic : D → Prop)
    (preserve : ∀ d, alone d → civic d)
    (cooperate : ∃ d, civic d ∧ ¬ alone d) :
    (∀ d, alone d → civic d) ∧ ¬ (∀ d, civic d → alone d)
```

## SPN-105

**A clear idea and the cessation of passivity**

Benedictus de Spinoza · Ethica · [Vp3, IIp21s, IIIp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20III.%20An%20emotion%2C%20which%20is%20a%20passion%2C%20ceases%20to%20be%20a%20passion>)

[Proposition schema · Vp3](../ETHICA.md#vp3)

> III.

*Conditional inference*

m determination · clear clear and distinct idea of this affect · identify same mental aspect

Uses [SPN-075](#spn-075)

Used by [SPN-106](#spn-106)

**Formal logic**

```text
∀ (m : P4Motive) (clear : Prop), (clear ⟶ m.adequate) ⟶ clear ⟶ m.acting ∧ ¬
m.passive
```

[Lean 4 · p5clear](../../corpus/chapters/Spinoza.lean#L1119)

```lean
theorem p5clear (m : P4Motive) (clear : Prop) (identify : clear → m.adequate) :
    clear → m.acting ∧ ¬ m.passive
```

## SPN-106

**Some understanding of each affect**

Benedictus de Spinoza · Ethica · [Vp4c and scholium, Vp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20IV.%20There%20is%20no%20modification%20of%20the%20body%2C%20whereof%20we%20cannot%20form>)

[Proposition schema · Vp4](../ETHICA.md#vp4)

> IV.

*Interpretive model*

F affects · D aspects · clear understood clearly · m motive for an aspect

Uses [SPN-105](#spn-105)

**Formal logic**

```text
∀ (F D : 𝒰) (aspect : F ⟶ D ⟶ Prop) (m : D ⟶ P4Motive) (clear : D ⟶ Prop), (∀ f, ∃
d, aspect f d ∧ clear d) ⟶ (∀ d, clear d ⟶ (m d).adequate) ⟶ ∀ f, ∃ d, aspect f d ∧
¬ (m d).passive
```

[Lean 4 · p5aspects](../../corpus/chapters/Spinoza.lean#L1127)

```lean
theorem p5aspects {F D : Type} (aspect : F → D → Prop) (m : D → P4Motive)
    (clear : D → Prop) (someClear : ∀ f, ∃ d, aspect f d ∧ clear d)
    (identify : ∀ d, clear d → (m d).adequate) :
    ∀ f, ∃ d, aspect f d ∧ ¬ (m d).passive
```

## SPN-107

**Partial understanding and a residual passion**

Benedictus de Spinoza · Ethica · [Vp4s, Vp3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20IV.%20There%20is%20no%20modification%20of%20the%20body%2C%20whereof%20we%20cannot%20form>)

[Proposition schema · Vp4](../ETHICA.md#vp4)

> IV.

*Countermodel*

f affect · d aspect · clear and passive indexed by both

**Formal logic**

```text
∃ clear passive : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ f, ∃ d, clear f d) ∧ (∀ f d, clear f d ⟶ ¬
passive f d) ∧ (∀ f, ∃ d, passive f d)
```

[Lean 4 · p5partial](../../corpus/chapters/Spinoza.lean#L1135)

```lean
theorem p5partial :
    ∃ clear passive : Bool → Bool → Prop, (∀ f, ∃ d, clear f d) ∧
      (∀ f d, clear f d → ¬ passive f d) ∧ (∀ f, ∃ d, passive f d)
```

## SPN-108

**Referring images to the idea of God**

Benedictus de Spinoza · Ethica · [Vp14, Vp4 and Ip15](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XIV.%20The%20mind%20can%20bring%20it%20about%2C%20that%20all%20bodily%20modifications%20or>)

[Proposition schema · Vp14](../ETHICA.md#vp14)

> XIV.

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

[Lean 4 · p5towards](../../corpus/chapters/Spinoza.lean#L1141)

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

[Proposition schema · Vp15](../ETHICA.md#vp15)

> XV.

*Conditional inference*

self clear self-understanding · joy pleasure · cause accompanying idea of God as cause · occasion actual reference in this case

Uses [SPN-108](#spn-108)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ (m.Key) ⟶ ∀ (image : X ⟶ Prop)
(canRefer : X ⟶ X ⟶ Prop), (∀ x, image x ⟶ m.conceivable x) ⟶ (∀ x y, image x ⟶
m.through x y ⟶ canRefer x y) ⟶ ∀ (self joy cause love : Prop), (self ⟶ joy) ⟶ (self
⟶ ∃ x, image x ∧ (canRefer x m.god ⟶ cause)) ⟶ (love ↔ joy ∧ cause) ⟶ self ⟶ love
```

[Lean 4 · p5self](../../corpus/chapters/Spinoza.lean#L1148)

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

Benedictus de Spinoza · Ethica · [Vp17c, Ip20c2 and III Definitions of the Affects 2–3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XVII.%20God%20is%20without%20passions%2C%20neither%20is%20he%20affected%20by%20any%20emotion>)

[Proposition schema · Vp17](../ETHICA.md#vp17)

> XVII.

*Conditional inference*

rise and fall change in perfection · joy and pain transitional affects · ordinaryLove and ordinaryHate their corresponding attitudes

Used by [SPN-119](#spn-119)

**Formal logic**

```text
∀ (rise fall joy pain ordinaryLove ordinaryHate : Prop), (¬ (rise ∨ fall)) ⟶ (joy ⟶
rise) ⟶ (pain ⟶ fall) ⟶ (ordinaryLove ⟶ joy) ⟶ (ordinaryHate ⟶ pain) ⟶ ¬
ordinaryLove ∧ ¬ ordinaryHate
```

[Lean 4 · p5transition](../../corpus/chapters/Spinoza.lean#L1159)

```lean
theorem p5transition (rise fall joy pain ordinaryLove ordinaryHate : Prop)
    (fixed : ¬ (rise ∨ fall)) (joyDef : joy → rise) (painDef : pain → fall)
    (loving : ordinaryLove → joy) (hating : ordinaryHate → pain) :
    ¬ ordinaryLove ∧ ¬ ordinaryHate
```

## SPN-111

**Memory depends on bodily duration**

Benedictus de Spinoza · Ethica · [Vp21, IIp17s and IIp18s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXI.%20The%20mind%20can%20only%20imagine%20anything%2C%20or%20remember%20what%20is%20past>)

[Proposition schema · Vp21](../ETHICA.md#vp21)

> XXI.

*Conditional inference*

T times · images actual imagination · remembers expressed by recalls · body endurance at a time

Used by [SPN-113](#spn-113)

**Formal logic**

```text
∀ (T : 𝒰) (body images recalls : T ⟶ Prop), (∀ t, images t ⟶ body t) ⟶ (∀ t, recalls
t ⟶ images t) ⟶ ∀ t, ¬ body t ⟶ ¬ recalls t
```

[Lean 4 · p5memory](../../corpus/chapters/Spinoza.lean#L1165)

```lean
theorem p5memory {T : Type} (body images recalls : T → Prop)
    (present : ∀ t, images t → body t) (trace : ∀ t, recalls t → images t) :
    ∀ t, ¬ body t → ¬ recalls t
```

## SPN-112

**An eternal aspect of mind**

Benedictus de Spinoza · Ethica · [Vp23, Vp22 and IIp13](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXIII.%20The%20human%20mind%20cannot%20be%20absolutely%20destroyed%20with%20the%20body%2C%20but>)

[Proposition schema · Vp23](../ETHICA.md#vp23)

> XXIII.

*Conditional inference*

I ideas · expresses expresses bodily essence · necessary conceived through eternal necessity · inMind pertains to mental essence

Used by [SPN-113](#spn-113)

**Formal logic**

```text
∀ (I : 𝒰) (expresses inMind necessary eternal : I ⟶ Prop), (∃ i, expresses i ∧
necessary i) ⟶ (∀ i, expresses i ⟶ inMind i) ⟶ (∀ i, necessary i ⟶ eternal i) ⟶ ∃ i,
inMind i ∧ eternal i
```

[Lean 4 · p5remains](../../corpus/chapters/Spinoza.lean#L1170)

```lean
theorem p5remains {I : Type} (expresses inMind necessary eternal : I → Prop)
    (concept : ∃ i, expresses i ∧ necessary i)
    (belongs : ∀ i, expresses i → inMind i)
    (timeless : ∀ i, necessary i → eternal i) :
    ∃ i, inMind i ∧ eternal i
```

## SPN-113

**Eternity distinguished from persistence of memory**

Benedictus de Spinoza · Ethica · [Vp23s, Vp21 and Vp34s](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXIII.%20The%20human%20mind%20cannot%20be%20absolutely%20destroyed%20with%20the%20body%2C%20but>)

[Proposition schema · Vp23](../ETHICA.md#vp23)

> XXIII.

*Conditional inference*

I ideas · T times · eternal eternal aspect · recalls recollection at t

Uses [SPN-111](#spn-111) · [SPN-112](#spn-112)

**Formal logic**

```text
∀ (I T : 𝒰) (expresses inMind necessary eternal : I ⟶ Prop), (∃ i, expresses i ∧
necessary i) ⟶ (∀ i, expresses i ⟶ inMind i) ⟶ (∀ i, necessary i ⟶ eternal i) ⟶ ∀
(body images recalls : T ⟶ Prop), (∀ t, images t ⟶ body t) ⟶ (∀ t, recalls t ⟶
images t) ⟶ (∃ i, inMind i ∧ eternal i) ∧ (∀ t, ¬ body t ⟶ ¬ recalls t)
```

[Lean 4 · p5duration](../../corpus/chapters/Spinoza.lean#L1178)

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

[Proposition schema · Vp25](../ETHICA.md#vp25)

> XXV.

*Conditional inference*

p path from dependence to a ranking of cognitive ends · third intuitive knowledge · reached end attained

Uses [SPN-098](#spn-098)

Used by [SPN-115](#spn-115)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.reached m.god ∧ ∀ y,
m.conceivable y ⟶ p.below y m.god
```

[Lean 4 · p5third](../../corpus/chapters/Spinoza.lean#L1208)

```lean
theorem p5third {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.reached m.god ∧ ∀ y, m.conceivable y → p.below y m.god
```

## SPN-115

**Acquiescence in the exercise of understanding**

Benedictus de Spinoza · Ethica · [Vp27, Vp25 and III Definitions of the Affects 25](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXVII.%20From%20this%20third%20kind%20of%20knowledge%20arises%20the%20highest%20possible%20mental>)

[Proposition schema · Vp27](../ETHICA.md#vp27)

> XXVII.

*Conditional inference*

p.peak pleasure at attaining a highest end · p.aware idea of one's own power

Uses [SPN-114](#spn-114)

Used by [SPN-117](#spn-117)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.joy ∧ p.aware
```

[Lean 4 · p5joy](../../corpus/chapters/Spinoza.lean#L1212)

```lean
theorem p5joy {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.joy ∧ p.aware
```

## SPN-116

**The source of a first desire for intuitive knowledge**

Benedictus de Spinoza · Ethica · [Vp28, IIp40s2](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXVIII.%20The%20endeavour%20or%20desire%20to%20know%20things%20by%20the%20third%20kind>)

[Proposition schema · Vp28](../ETHICA.md#vp28)

> XXVIII.

*Conditional inference*

I candidate origins · first and second kinds of knowledge · leads first adequate source of the endeavour

**Formal logic**

```text
∀ (I : 𝒰) (first second adequate leads : I ⟶ Prop), (∀ i, leads i ⟶ first i ∨ second
i) ⟶ (∀ i, first i ⟶ ¬ adequate i) ⟶ (∀ i, leads i ⟶ adequate i) ⟶ ∀ i, leads i ⟶
second i ∧ ¬ first i
```

[Lean 4 · p5origin](../../corpus/chapters/Spinoza.lean#L1218)

```lean
theorem p5origin {I : Type} (first second adequate leads : I → Prop)
    (starting : ∀ i, leads i → first i ∨ second i)
    (confused : ∀ i, first i → ¬ adequate i) (requires : ∀ i, leads i → adequate i) :
    ∀ i, leads i → second i ∧ ¬ first i
```

## SPN-117

**Delight accompanied by the idea of an eternal cause**

Benedictus de Spinoza · Ethica · [Vp32 and corollary, Vp27 and Vp30](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXII.%20Whatsoever%20we%20understand%20by%20the%20third%20kind%20of%20knowledge%2C%20we%20take>)

[Proposition schema · Vp32](../ETHICA.md#vp32)

> XXXII.

*Conditional inference*

p.aware self-awareness · p.reflect reference to God as eternal cause · p.intellectual intellectual love

Uses [SPN-115](#spn-115)

Used by [SPN-118](#spn-118) · [SPN-120](#spn-120) · [SPN-124](#spn-124)

**Formal logic**

```text
∀ (X A E : 𝒰) (m : P1Lang X A E) (p : P5Path m), p.third ⟶ p.intellectual ∧
p.eternalCause
```

[Lean 4 · p5intellectual](../../corpus/chapters/Spinoza.lean#L1226)

```lean
theorem p5intellectual {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.intellectual ∧ p.eternalCause
```

## SPN-118

**Eternity along a necessary dependence**

Benedictus de Spinoza · Ethica · [Vp33, Vp31 and Ia3](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXIII.%20The%20intellectual%20love%20of%20God%2C%20which%20arises%20from%20the%20third%20kind>)

[Proposition schema · Vp33](../ETHICA.md#vp33)

> XXXIII.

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

[Lean 4 · p5ever](../../corpus/chapters/Spinoza.lean#L1235)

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

[Proposition schema · Vp35](../ETHICA.md#vp35)

> XXXV.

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

[Lean 4 · p5selfLove](../../corpus/chapters/Spinoza.lean#L1245)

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

[Proposition schema · Vp36](../ETHICA.md#vp36)

> XXXVI.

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

[Lean 4 · p5part](../../corpus/chapters/Spinoza.lean#L1254)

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

[Proposition schema · Vp36](../ETHICA.md#vp36)

> XXXVI.

*Countermodel*

throughMind restriction · partOf participation · h restricted act · g unrestricted act

**Formal logic**

```text
∃ throughMind : 𝔹 ⟶ 𝔹, ∃ partOf : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ x, partOf (throughMind x) x) ∧ ∃
h g, h = throughMind g ∧ partOf h g ∧ h ≠ g
```

[Lean 4 · p5wholeGap](../../corpus/chapters/Spinoza.lean#L1264)

```lean
theorem p5wholeGap :
    ∃ throughMind : Bool → Bool, ∃ partOf : Bool → Bool → Prop,
      (∀ x, partOf (throughMind x) x) ∧
      ∃ h g, h = throughMind g ∧ partOf h g ∧ h ≠ g
```

## SPN-122

**Understanding, vulnerability and fear of death**

Benedictus de Spinoza · Ethica · [Vp38, Vp37, Vp29 and Vp23](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XXXVIII.%20In%20proportion%20as%20the%20mind%20understands%20more%20things%20by%20the%20second>)

[Proposition schema · Vp38](../ETHICA.md#vp38)

> XXXVIII.

*Interpretive model*

D states · knows second and third knowledge · persists eternal share · exposed vulnerability · afraid fear of death

**Formal logic**

```text
∀ (D : 𝒰) (knows persists exposed afraid : D ⟶ ℕ), (∀ a b, knows a < knows b ⟶
persists a < persists b) ⟶ (∀ a b, persists a < persists b ⟶ exposed b < exposed a)
⟶ (∀ a b, exposed b < exposed a ⟶ afraid b < afraid a) ⟶ ∀ a b, knows a < knows b ⟶
exposed b < exposed a ∧ afraid b < afraid a
```

[Lean 4 · p5exposure](../../corpus/chapters/Spinoza.lean#L1271)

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

[Proposition schema · Vp41](../ETHICA.md#vp41)

> XLI.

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

[Lean 4 · p5priority](../../corpus/chapters/Spinoza.lean#L1281)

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

Benedictus de Spinoza · Ethica · [Vp42, Vp36s, Vp32c, IIIp3 and IVd8](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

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

[Lean 4 · p5blessed](../../corpus/chapters/Spinoza.lean#L1291)

```lean
theorem p5blessed {X A E : Type} {m : P1Lang X A E} (p : P5Path m) (a : P4Motive)
    (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate) :
    (blessed ↔ p.third) ∧ (blessed → a.virtue)
```

## SPN-125

**From blessedness to the power of restraint**

Benedictus de Spinoza · Ethica · [Vp42, Vp3c, Vp32 and Vp38](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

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

[Lean 4 · p5control](../../corpus/chapters/Spinoza.lean#L1299)

```lean
theorem p5control {X A E : Type} {m : P1Lang X A E} (p : P5Path m) (a : P4Motive)
    (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate)
    (understands canRestrain : Prop) (insight : p.third → understands)
    (capacity : understands → canRestrain) :
    blessed → a.virtue ∧ canRestrain
```

## SPN-126

**Why the order of explanation matters**

Benedictus de Spinoza · Ethica · [Vp42, second step of the proof](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

*Interpretive model*

D explanatory terms · grounds explanatory priority · joy delight in blessedness · restraint power to control appetite

Used by [SPN-133](#spn-133) · [SPN-134](#spn-134)

**Formal logic**

```text
∀ (D : 𝒰) (grounds : D ⟶ D ⟶ Prop), (∀ x y z, grounds x y ⟶ grounds y z ⟶ grounds x
z) ⟶ (∀ x, ¬ grounds x x) ⟶ ∀ (joy insight restraint : D), (grounds joy insight) ⟶
(grounds insight restraint) ⟶ grounds joy restraint ∧ ¬ grounds restraint joy
```

[Lean 4 · p5direction](../../corpus/chapters/Spinoza.lean#L1309)

```lean
theorem p5direction {D : Type} (grounds : D → D → Prop)
    (compose : ∀ x y z, grounds x y → grounds y z → grounds x z)
    (strict : ∀ x, ¬ grounds x x) (joy insight restraint : D)
    (understanding : grounds joy insight) (power : grounds insight restraint) :
    grounds joy restraint ∧ ¬ grounds restraint joy
```

## SPN-127

**Which affect comes under greater control?**

Benedictus de Spinoza · Ethica · [Vp3c in the proof of Vp42](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=An%20emotion%20therefore%20becomes%20more%20under%20our%20control%2C%20and%20the%20mind%20is%20less%20passive%20in%20respect%20to%20it>)

[Proposition schema · Vp3](../ETHICA.md#vp3)

> III.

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

[Lean 4 · p5localPower](../../corpus/chapters/Spinoza.lean#L1323)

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

Benedictus de Spinoza · Ethica · [Vp42, second step of the proof, Vp32 and Vp3c](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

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

[Lean 4 · p5measured](../../corpus/chapters/Spinoza.lean#L1336)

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

Benedictus de Spinoza · Ethica · [Vp42, Vp3c and Vp38](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

*Countermodel*

first index comparison case · second index affect · target chosen class · know power suffer ranks of clarity, control and passivity

**Formal logic**

```text
∃ know power suffer : 𝔹 ⟶ 𝔹 ⟶ ℕ, ∃ target : 𝔹 ⟶ Prop, (∀ x y f, know x f < know y f
⟶ power x f < power y f ∧ suffer y f < suffer x f) ∧ (∀ f, know false f ≤ know true
f) ∧ (∃ f, know false f < know true f) ∧ (∃ f, target f) ∧ ¬ (∃ f, target f ∧ power
false f < power true f)
```

[Lean 4 · p5scopeGap](../../corpus/chapters/Spinoza.lean#L1349)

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

[Proposition schema · IVp7](../ETHICA.md#ivp7)

> VII.

*Interpretive model*

s case · f opposing affect · power strength available to check f · force strength of f · checks successful restraint

Used by [SPN-131](#spn-131)

**Formal logic**

```text
∀ (S F : 𝒰) (power : S ⟶ ℕ) (force : F ⟶ ℕ) (checks : S ⟶ F ⟶ Prop), (∀ s f, checks
s f ⟶ force f < power s) ⟶ (∀ n, ∃ f, n ≤ force f) ⟶ (∀ s, ∃ f, ¬ checks s f) ∧ ¬ (∃
s, ∀ f, checks s f)
```

[Lean 4 · p5finitePower](../../corpus/chapters/Spinoza.lean#L1368)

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

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

*Countermodel*

s available strength · f opposing strength · checks s f successful restraint in that comparison

Uses [SPN-130](#spn-130)

**Formal logic**

```text
∃ checks : ℕ ⟶ ℕ ⟶ Prop, (∀ s f, checks s f ⟶ f < s) ∧ (∀ s f, checks s f ⟶ checks
(s + 1) f) ∧ (∀ s, ∃ f, checks (s + 1) f ∧ ¬ checks s f) ∧ (∀ f, ∃ s, checks s f) ∧
¬ (∃ s, ∀ f, checks s f)
```

[Lean 4 · p5exerciseGap](../../corpus/chapters/Spinoza.lean#L1384)

```lean
theorem p5exerciseGap :
    ∃ checks : Nat → Nat → Prop,
      (∀ s f, checks s f → f < s) ∧
      (∀ s f, checks s f → checks (s + 1) f) ∧
      (∀ s, ∃ f, checks (s + 1) f ∧ ¬ checks s f) ∧
      (∀ f, ∃ s, checks s f) ∧ ¬ (∃ s, ∀ f, checks s f)
```

## SPN-132

**Can public abstention identify self-command?**

Benedictus de Spinoza · Ethica · [III Definitions of the Affects 48, explanation, IIIp56s and Vp42](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap03:~:text=XLVIII.%20Lust%20is%20desire%20and%20love%20in%20the%20matter%20of%20sexual%20intercourse.>)

> XLVIII.

*Countermodel*

x subject · secret prospect of secrecy · abstains observed conduct · governs self-command · judge classification from public conduct

**Formal logic**

```text
∃ abstains : 𝔹 ⟶ 𝔹 ⟶ 𝔹, ∃ governs : 𝔹 ⟶ Prop, (∀ x, governs x ⟶ ∀ secret, abstains x
secret = true) ∧ (∀ x, abstains x false = true) ∧ (∃ x, abstains x true = false) ∧ ¬
(∃ judge : 𝔹 ⟶ Prop, ∀ x, judge (abstains x false) ↔ governs x)
```

[Lean 4 · p5abstention](../../corpus/chapters/Spinoza.lean#L1398)

```lean
theorem p5abstention :
    ∃ abstains : Bool → Bool → Bool, ∃ governs : Bool → Prop,
      (∀ x, governs x → ∀ secret, abstains x secret = true) ∧
      (∀ x, abstains x false = true) ∧ (∃ x, abstains x true = false) ∧
      ¬ (∃ judge : Bool → Prop, ∀ x, judge (abstains x false) ↔ governs x)
```

## SPN-133

**The exercise of a power and the order of explanation**

Benedictus de Spinoza · Ethica · [Vp42, proposition and conclusion of the proof](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

*Conditional inference*

grounds explanatory priority · joy enjoyment of blessedness · insight understanding · power capacity to restrain · act its exercise

Uses [SPN-126](#spn-126)

**Formal logic**

```text
∀ (D : 𝒰) (grounds : D ⟶ D ⟶ Prop), (∀ x y z, grounds x y ⟶ grounds y z ⟶ grounds x
z) ⟶ (∀ x, ¬ grounds x x) ⟶ ∀ (joy insight power act : D), (grounds joy insight) ⟶
(grounds insight power) ⟶ (grounds power act) ⟶ grounds joy power ∧ ¬ grounds power
joy ∧ ¬ grounds act joy
```

[Lean 4 · p5priorityOfJoy](../../corpus/chapters/Spinoza.lean#L1413)

```lean
theorem p5priorityOfJoy {D : Type} (grounds : D → D → Prop)
    (compose : ∀ x y z, grounds x y → grounds y z → grounds x z)
    (strict : ∀ x, ¬ grounds x x) (joy insight power act : D)
    (understanding : grounds joy insight) (source : grounds insight power)
    (exercise : grounds power act) :
    grounds joy power ∧ ¬ grounds power joy ∧ ¬ grounds act joy
```

## SPN-134

**Why the act must be related to the power in question**

Benedictus de Spinoza · Ethica · [Vp42, final inference of the proof](<https://www.gutenberg.org/files/3800/3800-h/3800-h.htm#chap05:~:text=PROP.%20XLII.%20Blessedness%20is%20not%20the%20reward%20of%20virtue%2C%20but%20virtue%20itself%3B%20neither>)

[Proposition schema · Vp42](../ETHICA.md#vp42)

> XLII.

*Countermodel*

grounds order of explanation · joy enjoyment of blessedness · insight understanding · power capacity · act a distinct act of restraint

Uses [SPN-126](#spn-126)

**Formal logic**

```text
∃ grounds : ℕ ⟶ ℕ ⟶ Prop, (∀ x y z, grounds x y ⟶ grounds y z ⟶ grounds x z) ∧ (∀ x,
¬ grounds x x) ∧ ∃ joy insight power act, grounds joy insight ∧ grounds insight
power ∧ grounds joy power ∧ ¬ grounds power joy ∧ grounds act joy ∧ ¬ grounds power
act
```

[Lean 4 · p5actGap](../../corpus/chapters/Spinoza.lean#L1423)

```lean
theorem p5actGap :
    ∃ grounds : Nat → Nat → Prop,
      (∀ x y z, grounds x y → grounds y z → grounds x z) ∧
      (∀ x, ¬ grounds x x) ∧
      ∃ joy insight power act, grounds joy insight ∧ grounds insight power ∧
        grounds joy power ∧ ¬ grounds power joy ∧ grounds act joy ∧ ¬ grounds power act
```
