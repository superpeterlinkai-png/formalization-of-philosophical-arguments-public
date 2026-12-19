# Karl Marx

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Branches and proof paths](../STRUCTURE.md#marx)

[MRX-001](#mrx-001) · [MRX-002](#mrx-002) · [MRX-003](#mrx-003) · [MRX-004](#mrx-004) · [MRX-005](#mrx-005) · [MRX-006](#mrx-006) · [MRX-007](#mrx-007) · [MRX-008](#mrx-008)

[MRX-009](#mrx-009) · [MRX-010](#mrx-010) · [MRX-011](#mrx-011) · [MRX-012](#mrx-012) · [MRX-013](#mrx-013) · [MRX-014](#mrx-014) · [MRX-015](#mrx-015) · [MRX-016](#mrx-016)

[MRX-017](#mrx-017) · [MRX-018](#mrx-018) · [MRX-019](#mrx-019) · [MRX-020](#mrx-020) · [MRX-021](#mrx-021) · [MRX-022](#mrx-022) · [MRX-023](#mrx-023) · [MRX-024](#mrx-024)

[MRX-025](#mrx-025) · [MRX-026](#mrx-026) · [MRX-027](#mrx-027) · [MRX-028](#mrx-028) · [MRX-029](#mrx-029) · [MRX-030](#mrx-030) · [MRX-031](#mrx-031) · [MRX-032](#mrx-032)

[MRX-033](#mrx-033) · [MRX-034](#mrx-034) · [MRX-035](#mrx-035) · [MRX-036](#mrx-036) · [MRX-037](#mrx-037) · [MRX-038](#mrx-038) · [MRX-039](#mrx-039) · [MRX-040](#mrx-040)

[MRX-041](#mrx-041) · [MRX-042](#mrx-042) · [MRX-043](#mrx-043) · [MRX-044](#mrx-044) · [MRX-045](#mrx-045) · [MRX-046](#mrx-046) · [MRX-047](#mrx-047) · [MRX-048](#mrx-048)

[MRX-049](#mrx-049)

## MRX-001

**Use, labour and the limits of each**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.1, p. 55](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Luft

*Conditional inference*

U use value · V value · L labour expended

**Formal logic**

```text
∀ (X : 𝒰) (U V L : X ⟶ Prop), (∀ x, V x ⟶ U x) ⟶ (∀ x, V x ⟶ L x) ⟶ (∃ x, U x ∧ ¬ L
x) ⟶ (∃ x, L x ∧ ¬ U x) ⟶ (∃ x, U x ∧ ¬ V x) ∧ (∃ x, L x ∧ ¬ V x)
```

[Lean 4 · use_boundary](../../corpus/chapters/Marx.lean#L9)

```lean
theorem use_boundary {X : Type} (U V L : X → Prop)
    (requiresUse : ∀ x, V x → U x) (requiresLabour : ∀ x, V x → L x)
    (air : ∃ x, U x ∧ ¬ L x) (waste : ∃ x, L x ∧ ¬ U x) :
    (∃ x, U x ∧ ¬ V x) ∧ (∃ x, L x ∧ ¬ V x)
```

## MRX-002

**A handloom hour after the technical change**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.1, pp. 53–54](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Handweber

*Conditional inference*

q initial output · a, b socially necessary time per unit before and after

Used by [MRX-029](#mrx-029) · [MRX-043](#mrx-043)

**Formal logic**

```text
∀ (q a b : ℕ), (0 < q) ⟶ (q * a = (q * 2) * b) ⟶ (0 < b) ⟶ a = 2 * b ∧ b < a
```

[Lean 4 · handloom](../../corpus/chapters/Marx.lean#L19)

```lean
theorem handloom {q a b : Nat} (output : 0 < q)
    (sameTime : q * a = (q * 2) * b) (positive : 0 < b) :
    a = 2 * b ∧ b < a
```

## MRX-003

**The two poles of one expression**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.A.1, pp. 63–64](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Pole

*Conditional inference*

Single T a b means a expresses its value in b · Relative source · Equivalent target

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (a b : G), (Single T a b) ⟶ Relative T a ∧ Equivalent T b ∧
(∀ x, Relative T x ⟶ ¬ Equivalent T x) ∧ Single (transposeTable T) b a
```

[Lean 4 · single_poles](../../corpus/chapters/Marx.lean#L41)

```lean
theorem single_poles {G : Type} {T : Table G} {a b : G} (h : Single T a b) :
    Relative T a ∧ Equivalent T b ∧
    (∀ x, Relative T x → ¬ Equivalent T x) ∧ Single (transposeTable T) b a
```

## MRX-004

**Reversing the whole expanded series**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.B.3–C.1, pp. 79–80](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Gleichungen

*Conditional inference*

Expanded one source for all others · General one common target · transposeTable reverses every arrow

Used by [MRX-009](#mrx-009)

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (e : G), (Expanded T e ↔ General (transposeTable T) e)
```

[Lean 4 · reverse_total](../../corpus/chapters/Marx.lean#L62)

```lean
theorem reverse_total {G : Type} (T : Table G) (e : G) :
    Expanded T e ↔ General (transposeTable T) e
```

## MRX-005

**Exclusion from the unified relative form**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.2, pp. 82–83](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Ausnahme

*Conditional inference*

General T e common equivalent · Relative source · Equivalent target

Used by [MRX-006](#mrx-006) · [MRX-010](#mrx-010) · [MRX-014](#mrx-014)

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (e : G), (General T e) ⟶ ((∀ x, Relative T x ↔ x ≠ e) ∧ (∀
x, Equivalent T x ↔ x = e))
```

[Lean 4 · excluded](../../corpus/chapters/Marx.lean#L81)

```lean
theorem excluded {G : Type} {T : Table G} {e : G} (h : General T e) :
    (∀ x, Relative T x ↔ x ≠ e) ∧ (∀ x, Equivalent T x ↔ x = e)
```

## MRX-006

**Uniqueness within a display**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.2–3, pp. 82–83](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> ausgeschlossen

*Conditional inference*

T one display · e, f proposed common equivalents

Uses [MRX-005](#mrx-005)

Used by [MRX-012](#mrx-012) · [MRX-013](#mrx-013)

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (e f : G), (General T e) ⟶ (General T f) ⟶ e = f
```

[Lean 4 · unique_role](../../corpus/chapters/Marx.lean#L96)

```lean
theorem unique_role {G : Type} {T : Table G} {e f : G} (he : General T e)
    (hf : General T f) : e = f
```

## MRX-007

**A new commodity enters the common form**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.1, pp. 80–81](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Warenart

*Conditional inference*

embed maps old kinds to a larger field · keep preserves arrows · z newcomer

**Formal logic**

```text
∀ (G : 𝒰) (L : 𝒰) (T : Table G) (U : Table L) (e : G) (f : L) (embed : G ⟶ L),
(General T e) ⟶ (General U f) ⟶ (∀ x y, T.shows x y ⟶ U.shows (embed x) (embed y)) ⟶
∀ (z : L), (∀ x, z ≠ embed x) ⟶ f = embed e ∧ U.shows z (embed e)
```

[Lean 4 · new_kind](../../corpus/chapters/Marx.lean#L104)

```lean
theorem new_kind {G : Type} {L : Type} {T : Table G} {U : Table L} {e : G} {f : L}
    (embed : G → L) (old : General T e) (larger : General U f)
    (keep : ∀ x y, T.shows x y → U.shows (embed x) (embed y))
    (z : L) (fresh : ∀ x, z ≠ embed x) :
    f = embed e ∧ U.shows z (embed e)
```

## MRX-008

**A possible display for each of four kinds**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.3, p. 83](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> zukommen

*Model construction*

Good linen, coat, gold, wheat · common e all others point to e

Used by [MRX-009](#mrx-009) · [MRX-011](#mrx-011) · [MRX-013](#mrx-013) · [MRX-014](#mrx-014) · [MRX-015](#mrx-015)

**Formal logic**

```text
∀ (e : Good), General (common e) e
```

[Lean 4 · common_is_general](../../corpus/chapters/Marx.lean#L125)

```lean
theorem common_is_general (e : Good) : General (common e) e
```

## MRX-009

**Unordered pairs cannot identify the form**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.B.3–C.1, pp. 79–80](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Gleichung

*Countermodel*

Pairing forgets the direction · General common target · Expanded common source

Uses [MRX-004](#mrx-004) · [MRX-008](#mrx-008)

**Formal logic**

```text
∃ T U : Table Good, (∀ x y, Pairing T x y ↔ Pairing U x y) ∧ General T Good.linen ∧
Expanded U Good.linen ∧ ¬ ∃ e, General U e
```

[Lean 4 · pairing_insufficient](../../corpus/chapters/Marx.lean#L133)

```lean
theorem pairing_insufficient :
    ∃ T U : Table Good, (∀ x y, Pairing T x y ↔ Pairing U x y) ∧
    General T Good.linen ∧ Expanded U Good.linen ∧ ¬ ∃ e, General U e
```

## MRX-010

**When proposals can coexist without revision**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 2, p. 101](<https://e-und-p.org/mlwerke.de/me/me23/me23_099.htm>)

> Warenbesitzer

*Interpretive model*

plans i proposed display · fav i nominated good · Joint one general display retaining all arrows

Uses [MRX-005](#mrx-005)

Used by [MRX-011](#mrx-011)

**Formal logic**

```text
∀ (G : 𝒰) (I : 𝒰) (plans : I ⟶ Table G) (fav : I ⟶ G), (∀ i, General (plans i) (fav
i)) ⟶ ∀ (base : I), (Joint plans ↔ ∀ i, fav i = fav base)
```

[Lean 4 · joint_iff](../../corpus/chapters/Marx.lean#L149)

```lean
theorem joint_iff {G : Type} {I : Type} (plans : I → Table G) (fav : I → G)
    (h : ∀ i, General (plans i) (fav i)) (base : I) :
    Joint plans ↔ ∀ i, fav i = fav base
```

## MRX-011

**Each owner nominates a different good**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 2, p. 101](<https://e-und-p.org/mlwerke.de/me/me23/me23_099.htm>)

> gesellschaftliche Tat

*Countermodel*

common i table centered on i · Joint simultaneous retention

Uses [MRX-008](#mrx-008) · [MRX-010](#mrx-010)

**Formal logic**

```text
(∀ i, General (common i) i) ∧ ¬ Joint common
```

[Lean 4 · own_goods_conflict](../../corpus/chapters/Marx.lean#L169)

```lean
theorem own_goods_conflict : (∀ i, General (common i) i) ∧ ¬ Joint common
```

## MRX-012

**Uniqueness after stabilization**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.3–D, pp. 83–84](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Gewohnheit

*Interpretive model*

H sequence of displays · Fixed eventually always the common equivalent

Uses [MRX-006](#mrx-006)

**Formal logic**

```text
∀ (G : 𝒰) (H : ℕ ⟶ Table G) (e f : G), (Fixed H e) ⟶ (Fixed H f) ⟶ e = f
```

[Lean 4 · fixed_unique](../../corpus/chapters/Marx.lean#L179)

```lean
theorem fixed_unique {G : Type} {H : Nat → Table G} {e f : G}
    (he : Fixed H e) (hf : Fixed H f) : e = f
```

## MRX-013

**A finite run with gold cannot establish permanence**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.D, p. 84](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Gold

*Countermodel*

P, Q histories · n final observed period · Fixed eventual permanence

Uses [MRX-006](#mrx-006) · [MRX-008](#mrx-008)

**Formal logic**

```text
∀ (n : ℕ), ∃ P Q : ℕ ⟶ Table Good, (∀ t, t ≤ n ⟶ P t = Q t) ∧ (∀ t, General (P t)
Good.gold) ∧ (∀ t, ∃ e, General (Q t) e) ∧ Fixed P Good.gold ∧ ¬ ∃ e, Fixed Q e
```

[Lean 4 · finite_window](../../corpus/chapters/Marx.lean#L188)

```lean
theorem finite_window (n : Nat) :
    ∃ P Q : Nat → Table Good, (∀ t, t ≤ n → P t = Q t) ∧
      (∀ t, General (P t) Good.gold) ∧ (∀ t, ∃ e, General (Q t) e) ∧
      Fixed P Good.gold ∧ ¬ ∃ e, Fixed Q e
```

## MRX-014

**An equivalent role is not a property of the body alone**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.4, pp. 86–87](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Fetischismus

*Interpretive model*

F classification by commodity kind alone · common e display centered on e

Uses [MRX-005](#mrx-005) · [MRX-008](#mrx-008)

**Formal logic**

```text
¬ ∃ F : Good ⟶ Prop, ∀ e x, Equivalent (common e) x ↔ F x
```

[Lean 4 · mediated_role](../../corpus/chapters/Marx.lean#L209)

```lean
theorem mediated_role :
    ¬ ∃ F : Good → Prop, ∀ e x, Equivalent (common e) x ↔ F x
```

## MRX-015

**One value equivalent and two wheat prices**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 3.1, pp. 116–117](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>)

> Weizen

*Model construction*

T gold display · Quote positive sterling price for wheat · 2 money equivalent of value

Uses [MRX-008](#mrx-008)

**Formal logic**

```text
∃ T, General T Good.gold ∧ (∃ p, Quote T p ∧ p < 2) ∧ (∃ p, Quote T p ∧ 2 < p)
```

[Lean 4 · wheat_prices](../../corpus/chapters/Marx.lean#L222)

```lean
theorem wheat_prices :
    ∃ T, General T Good.gold ∧ (∃ p, Quote T p ∧ p < 2) ∧
      (∃ p, Quote T p ∧ 2 < p)
```

## MRX-016

**A positive monetary increment**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.1, p. 165](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> Inkrement

*Definition*

a money advanced · b money returned · Increment strictly positive excess

Used by [MRX-018](#mrx-018) · [MRX-020](#mrx-020) · [MRX-032](#mrx-032) · [MRX-035](#mrx-035) · [MRX-036](#mrx-036)

**Formal logic**

```text
∀ (a b : ℕ), (Increment a b ↔ a < b)
```

[Lean 4 · increment_iff](../../corpus/chapters/Marx.lean#L232)

```lean
theorem increment_iff (a b : Nat) : Increment a b ↔ a < b
```

## MRX-017

**Conservation through successive redistributions**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.2, p. 177](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> Verteilung

*Interpretive model*

Transfers finite shifts between closed accounts · a, b initial · x, y final values

Used by [MRX-018](#mrx-018)

**Formal logic**

```text
∀ (a b x y : ℕ), (Transfers a b x y) ⟶ a + b = x + y
```

[Lean 4 · redistribution](../../corpus/chapters/Marx.lean#L245)

```lean
theorem redistribution {a b x y : Nat} (t : Transfers a b x y) :
    a + b = x + y
```

## MRX-018

**Private gain and aggregate value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.2, pp. 177–178](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> Gesamtwert

*Conditional inference*

Increment positive excess · Transfers redistributions in a closed pair

Uses [MRX-016](#mrx-016) · [MRX-017](#mrx-017)

Used by [MRX-021](#mrx-021)

**Formal logic**

```text
∀ (a b x y : ℕ), (Transfers a b x y) ⟶ (¬ Increment (a+b) (x+y) ∧ (Increment a x ↔ y
< b))
```

[Lean 4 · gain_and_loss](../../corpus/chapters/Marx.lean#L252)

```lean
theorem gain_and_loss {a b x y : Nat} (t : Transfers a b x y) :
    ¬ Increment (a+b) (x+y) ∧ (Increment a x ↔ y < b)
```

## MRX-019

**Transferred value and newly added value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 6, pp. 223–224, and ch. 7.1, pp. 226–228](<https://e-und-p.org/mlwerke.de/me/me23/me23_214.htm>)

> Kapitalteil

*Conditional inference*

d.c used-up means · d.r value added per hour · d.n necessary hours · d.s surplus hours · advance c + rn · product c + r(n+s)

Used by [MRX-020](#mrx-020) · [MRX-032](#mrx-032) · [MRX-044](#mrx-044) · [MRX-045](#mrx-045) · [MRX-047](#mrx-047)

**Formal logic**

```text
∀ (d : Day), product d = advance d + surplus d
```

[Lean 4 · product_split](../../corpus/chapters/Marx.lean#L274)

```lean
theorem product_split (d : Day) : product d = advance d + surplus d
```

## MRX-020

**The threshold of valorization**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 5.2, pp. 208–209](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>)

> Wertbildungsprozeß

*Conditional inference*

d.n hours replacing labour-power · hours full day · product and advance valued at par

Uses [MRX-016](#mrx-016) · [MRX-019](#mrx-019)

Used by [MRX-021](#mrx-021) · [MRX-024](#mrx-024) · [MRX-030](#mrx-030) · [MRX-034](#mrx-034)

**Formal logic**

```text
∀ (d : Day), (Increment (advance d) (product d) ↔ d.n < hours d)
```

[Lean 4 · valorization](../../corpus/chapters/Marx.lean#L278)

```lean
theorem valorization (d : Day) : Increment (advance d) (product d) ↔ d.n < hours d
```

## MRX-021

**Twenty pounds of yarn at the stipulated values**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 5.2, pp. 208–209](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>)

> Garn

*Model construction*

d one working day · money in half-shillings · Transfers pure redistribution

Uses [MRX-018](#mrx-018) · [MRX-020](#mrx-020)

**Formal logic**

```text
∃ d : Day, hours d = 12 ∧ wage d = 6 ∧ advance d = 54 ∧ product d = 60 ∧ Increment
(advance d) (product d) ∧ ¬ Transfers (advance d) 0 (product d) 0
```

[Lean 4 · yarn_case](../../corpus/chapters/Marx.lean#L288)

```lean
theorem yarn_case :
    ∃ d : Day, hours d = 12 ∧ wage d = 6 ∧ advance d = 54 ∧ product d = 60 ∧
      Increment (advance d) (product d) ∧
      ¬ Transfers (advance d) 0 (product d) 0
```

## MRX-022

**The ratio of surplus labour to necessary labour**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 7.1, pp. 231–232](<https://e-und-p.org/mlwerke.de/me/me23/me23_226.htm>)

> Surplusarbeitszeit

*Conditional inference*

wage value of labour-power · surplus added beyond it · d.n, d.s hours · ratios cross-multiplied

Used by [MRX-023](#mrx-023) · [MRX-031](#mrx-031) · [MRX-047](#mrx-047)

**Formal logic**

```text
∀ (d : Day), 0 < wage d ∧ surplus d * d.n = wage d * d.s
```

[Lean 4 · time_ratio](../../corpus/chapters/Marx.lean#L299)

```lean
theorem time_ratio (d : Day) :
    0 < wage d ∧ surplus d * d.n = wage d * d.s
```

## MRX-023

**The share of the day falls below the rate of surplus value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 16, pp. 553–554](<https://e-und-p.org/mlwerke.de/me/me23/me23_553.htm>)

> Formeln

*Conditional inference*

d.s surplus hours · hours total hours · surplus divided by wage gives the rate

Uses [MRX-022](#mrx-022)

**Formal logic**

```text
∀ (d : Day), (0 < d.s) ⟶ wage d * d.s < surplus d * hours d
```

[Lean 4 · share_below_rate](../../corpus/chapters/Marx.lean#L304)

```lean
theorem share_below_rate (d : Day) (s : 0 < d.s) :
    wage d * d.s < surplus d * hours d
```

## MRX-024

**Necessary labour leaves the length of the day open**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 8.1, pp. 245–246, 249](<https://e-und-p.org/mlwerke.de/me/me23/me23_245.htm>)

> Verlängrungslinie

*Countermodel*

a, b days with identical reproduction time · hours total duration

Uses [MRX-020](#mrx-020)

**Formal logic**

```text
∃ a b : Day, a.n = 6 ∧ b.n = 6 ∧ wage a = wage b ∧ hours a = 7 ∧ hours b = 12 ∧
Increment (advance a) (product a) ∧ Increment (advance b) (product b) ∧ surplus a <
surplus b
```

[Lean 4 · open_day](../../corpus/chapters/Marx.lean#L313)

```lean
theorem open_day :
    ∃ a b : Day, a.n = 6 ∧ b.n = 6 ∧ wage a = wage b ∧ hours a = 7 ∧
      hours b = 12 ∧ Increment (advance a) (product a) ∧
      Increment (advance b) (product b) ∧ surplus a < surplus b
```

## MRX-025

**A higher rate can coexist with a smaller mass**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 9, pp. 321–322](<https://e-und-p.org/mlwerke.de/me/me23/me23_321.htm>)

> Masse

*Countermodel*

a, b average workers at equal wages · 300 and 100 employment counts · surplus per worker

**Formal logic**

```text
∃ a b : Day, wage a = wage b ∧ surplus a < surplus b ∧ 100 * surplus b < 300 *
surplus a
```

[Lean 4 · mass_not_rate](../../corpus/chapters/Marx.lean#L323)

```lean
theorem mass_not_rate :
    ∃ a b : Day, wage a = wage b ∧ surplus a < surplus b ∧
      100 * surplus b < 300 * surplus a
```

## MRX-026

**Two margins of change at a common intensity**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 15, §I, pp. 543–544, and III–IV, pp. 547–552](<https://e-und-p.org/mlwerke.de/me/me23/me23_542.htm>)

> Intensität

*Interpretive model*

d.r hourly value added · d.n necessary time · hours length of day

Used by [MRX-027](#mrx-027) · [MRX-028](#mrx-028)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (surplus a < surplus b ↔ hours a + b.n < hours b + a.n)
```

[Lean 4 · increase_test](../../corpus/chapters/Marx.lean#L330)

```lean
theorem increase_test (a b : Day) (intensity : a.r = b.r) :
    surplus a < surplus b ↔ hours a + b.n < hours b + a.n
```

## MRX-027

**Extension with necessary hours held constant**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 14, pp. 532–533](<https://e-und-p.org/mlwerke.de/me/me23/me23_531.htm>)

> absoluten Mehrwerts

*Conditional inference*

same fixed necessary hours · intensity common hourly value added

Uses [MRX-026](#mrx-026)

Used by [MRX-031](#mrx-031)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (a.n = b.n) ⟶ (surplus a < surplus b ↔ hours a < hours
b)
```

[Lean 4 · absolute_route](../../corpus/chapters/Marx.lean#L341)

```lean
theorem absolute_route (a b : Day) (intensity : a.r = b.r) (same : a.n = b.n) :
    surplus a < surplus b ↔ hours a < hours b
```

## MRX-028

**Shortening necessary labour within the same day**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 331–334](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> notwendigen Arbeitszeit

*Conditional inference*

same fixed total hours · d.n hours needed to reproduce labour-power

Uses [MRX-026](#mrx-026)

Used by [MRX-029](#mrx-029) · [MRX-048](#mrx-048)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ (surplus a < surplus b ↔ b.n <
a.n)
```

[Lean 4 · relative_route](../../corpus/chapters/Marx.lean#L346)

```lean
theorem relative_route (a b : Day) (intensity : a.r = b.r)
    (same : hours a = hours b) :
    surplus a < surplus b ↔ b.n < a.n
```

## MRX-029

**Productivity in a subsistence industry**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 333–334, with ch. 1.1, pp. 53–54](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Lebensmittel

*Interpretive model*

q initial output · u, v time for one subsistence item · rest time for the remaining basket

Uses [MRX-002](#mrx-002) · [MRX-028](#mrx-028)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ∀ (q u v rest : ℕ), (0 < q) ⟶ (q
* u = (q * 2) * v) ⟶ (0 < v) ⟶ (a.n = rest + u) ⟶ (b.n = rest + v) ⟶ surplus a <
surplus b ∧ wage b < wage a
```

[Lean 4 · basket_channel](../../corpus/chapters/Marx.lean#L353)

```lean
theorem basket_channel (a b : Day) (intensity : a.r = b.r)
    (same : hours a = hours b) {q u v rest : Nat} (qpos : 0 < q)
    (technology : q * u = (q * 2) * v) (vpos : 0 < v)
    (old : a.n = rest + u) (now : b.n = rest + v) :
    surplus a < surplus b ∧ wage b < wage a
```

## MRX-030

**A full wage alongside an unpaid portion of the day**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 17, pp. 561–562](<https://e-und-p.org/mlwerke.de/me/me23/me23_557.htm>)

> Gesamtarbeitstags

*Interpretive model*

wage full value of labour-power · d.r × hours newly created value

Uses [MRX-020](#mrx-020)

**Formal logic**

```text
∀ (d : Day), (wage d < d.r * hours d ↔ Increment (advance d) (product d))
```

[Lean 4 · wage_appearance](../../corpus/chapters/Marx.lean#L367)

```lean
theorem wage_appearance (d : Day) :
    wage d < d.r * hours d ↔ Increment (advance d) (product d)
```

## MRX-031

**An unchanged daily wage and a falling hourly price**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 18, pp. 565–566](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>)

> Preis der Arbeitsstunde

*Conditional inference*

wage daily amount · hours daily duration · hourly quotients compared by cross multiplication

Uses [MRX-022](#mrx-022) · [MRX-027](#mrx-027)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (a.n = b.n) ⟶ (hours a < hours b) ⟶ wage a = wage b ∧
wage b * hours a < wage a * hours b ∧ surplus a < surplus b
```

[Lean 4 · time_wage](../../corpus/chapters/Marx.lean#L374)

```lean
theorem time_wage (a b : Day) (intensity : a.r = b.r) (same : a.n = b.n)
    (longer : hours a < hours b) :
    wage a = wage b ∧ wage b * hours a < wage a * hours b ∧
    surplus a < surplus b
```

## MRX-032

**Dividing realized surplus between revenue and capital**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 22.3, pp. 617–618](<https://e-und-p.org/mlwerke.de/me/me23/me23_605.htm>)

> Revenue

*Conditional inference*

Reinvest next capital plus spent revenue equals product value · advance replaced capital

Uses [MRX-016](#mrx-016) · [MRX-019](#mrx-019)

Used by [MRX-033](#mrx-033)

**Formal logic**

```text
∀ (d : Day) (spent next : ℕ), (Reinvest d spent next) ⟶ ((advance d = next ↔ spent =
surplus d) ∧ (Increment (advance d) next ↔ spent < surplus d))
```

[Lean 4 · division_of_surplus](../../corpus/chapters/Marx.lean#L387)

```lean
theorem division_of_surplus (d : Day) (spent next : Nat) (h : Reinvest d spent next) :
    (advance d = next ↔ spent = surplus d) ∧
    (Increment (advance d) next ↔ spent < surplus d)
```

## MRX-033

**A stationary stock and cumulative consumption**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 21, pp. 592–595](<https://e-und-p.org/mlwerke.de/me/me23/me23_589.htm>)

> verzehrt

*Conditional inference*

k capital by period · d.s surplus hours · t number of identical periods

Uses [MRX-032](#mrx-032)

**Formal logic**

```text
∀ (d : Day) (k : ℕ ⟶ ℕ), (k 0 = advance d) ⟶ (∀ t, k t = advance d ⟶ Reinvest d
(surplus d) (k (t+1))) ⟶ (0 < d.s) ⟶ (∀ t, k t = advance d) ∧ ∃ t, advance d ≤ t *
surplus d
```

[Lean 4 · simple_reproduction](../../corpus/chapters/Marx.lean#L395)

```lean
theorem simple_reproduction (d : Day) (k : Nat → Nat) (start : k 0 = advance d)
    (renew : ∀ t, k t = advance d → Reinvest d (surplus d) (k (t+1)))
    (s : 0 < d.s) :
    (∀ t, k t = advance d) ∧ ∃ t, advance d ≤ t * surplus d
```

## MRX-034

**Surplus labour and full reinvestment**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 22.1, pp. 605–607](<https://e-und-p.org/mlwerke.de/me/me23/me23_605.htm>)

> Spinnarbeiter

*Conditional inference*

next capital after full reinvestment · Reinvest assumes replacement and available material inputs

Uses [MRX-020](#mrx-020)

**Formal logic**

```text
∀ (d : Day) (next : ℕ), (Reinvest d 0 next) ⟶ (Increment (advance d) next ↔ d.n <
hours d)
```

[Lean 4 · expanded_reproduction](../../corpus/chapters/Marx.lean#L407)

```lean
theorem expanded_reproduction (d : Day) (next : Nat) (h : Reinvest d 0 next) :
    Increment (advance d) next ↔ d.n < hours d
```

## MRX-035

**Growth at an unchanged composition**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 23.1, pp. 640–641](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>)

> Zusammensetzung

*Conditional inference*

k, l total capital · v, w variable parts · ratio fixed variable share

Uses [MRX-016](#mrx-016)

**Formal logic**

```text
∀ (k l v w : ℕ), (0 < v) ⟶ (Increment k l) ⟶ (w * k = v * l) ⟶ v < w
```

[Lean 4 · unchanged_composition](../../corpus/chapters/Marx.lean#L415)

```lean
theorem unchanged_composition {k l v w : Nat} (positive : 0 < v)
    (growth : Increment k l) (ratio : w * k = v * l) : v < w
```

## MRX-036

**A falling variable share and a rising absolute amount**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 23.2, p. 652](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>)

> 3.600

*Model construction*

k, l totals in pounds · v, w variable capital · cross products compare shares

Uses [MRX-016](#mrx-016)

**Formal logic**

```text
∃ k l v w : ℕ, k = 6000 ∧ l = 18000 ∧ 2 * v = k ∧ 5 * w = l ∧ Increment k l ∧ v < w
∧ w * k < v * l
```

[Lean 4 · changing_composition](../../corpus/chapters/Marx.lean#L421)

```lean
theorem changing_composition :
    ∃ k l v w : Nat, k = 6000 ∧ l = 18000 ∧ 2 * v = k ∧ 5 * w = l ∧
      Increment k l ∧ v < w ∧ w * k < v * l
```

## MRX-037

**The two senses of freedom in the purchase of labour-power**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.3, pp. 182–184](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> Doppelsinn

*Conditional inference*

C capitalist purchase · L power to dispose of labour-power · A independent access to means of production

Used by [MRX-039](#mrx-039) · [MRX-040](#mrx-040)

**Formal logic**

```text
∀ (P : 𝒰) (L A : P ⟶ Prop) (C : Prop), (C ⟶ ∃ x, L x ∧ ¬ A x) ⟶ (∀ x, L x ⟶ A x) ⟶ ¬
C
```

[Lean 4 · double_freedom](../../corpus/chapters/Marx.lean#L431)

```lean
theorem double_freedom {P : Type} (L A : P → Prop) (C : Prop)
    (purchase : C → ∃ x, L x ∧ ¬ A x) (autonomy : ∀ x, L x → A x) :
    ¬ C
```

## MRX-038

**Renewing separation across successive periods**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 21, pp. 595–596, 603](<https://e-und-p.org/mlwerke.de/me/me23/me23_589.htm>)

> Scheidung

*Interpretive model*

L disposal of labour-power · A independent access · Available some free seller without means

Used by [MRX-039](#mrx-039)

**Formal logic**

```text
∀ (P : 𝒰) (L A : ℕ ⟶ P ⟶ Prop), (Available (L 0) (A 0)) ⟶ (∀ t x, L t x ⟶ ¬ A t x ⟶
∃ y, L (t+1) y ∧ ¬ A (t+1) y) ⟶ ∀ (t : ℕ), Available (L t) (A t)
```

[Lean 4 · reproduced_separation](../../corpus/chapters/Marx.lean#L439)

```lean
theorem reproduced_separation {P : Type} (L A : Nat → P → Prop)
    (initial : Available (L 0) (A 0))
    (renew : ∀ t x, L t x → ¬ A t x → ∃ y, L (t+1) y ∧ ¬ A (t+1) y)
    (t : Nat) : Available (L t) (A t)
```

## MRX-039

**The genesis and persistence of separation**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 24.1, pp. 741–743](<https://e-und-p.org/mlwerke.de/me/me23/me23_741.htm>)

> Scheidungsprozeß

*Interpretive model*

C capitalist purchase · L disposal of labour-power · A access to means · k observed onset or later stage

Uses [MRX-037](#mrx-037) · [MRX-038](#mrx-038)

**Formal logic**

```text
∀ (P : 𝒰) (L A : ℕ ⟶ P ⟶ Prop) (C : ℕ ⟶ Prop), (∀ t, C t ⟶ Available (L t) (A t)) ⟶
(∀ x, A 0 x) ⟶ (∀ t x, L t x ⟶ ¬ A t x ⟶ ∃ y, L (t+1) y ∧ ¬ A (t+1) y) ⟶ ∀ (k : ℕ),
(C k) ⟶ ¬ C 0 ∧ (∃ x, A 0 x ∧ ¬ A k x) ∧ (∀ n, Available (L (k+n)) (A (k+n)))
```

[Lean 4 · prior_expropriation](../../corpus/chapters/Marx.lean#L449)

```lean
theorem prior_expropriation {P : Type} (L A : Nat → P → Prop) (C : Nat → Prop)
    (purchase : ∀ t, C t → Available (L t) (A t))
    (initial : ∀ x, A 0 x)
    (renew : ∀ t x, L t x → ¬ A t x → ∃ y, L (t+1) y ∧ ¬ A (t+1) y)
    (k : Nat) (rise : C k) :
    ¬ C 0 ∧ (∃ x, A 0 x ∧ ¬ A k x) ∧
    (∀ n, Available (L (k+n)) (A (k+n)))
```

## MRX-040

**Peel and the missing social relation**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 25, pp. 793–794](<https://e-und-p.org/mlwerke.de/me/me23/me23_792.htm>)

> Peel

*Countermodel*

stock material endowment · L personal freedom · A independent access · Bool two arrangements

Uses [MRX-037](#mrx-037)

**Formal logic**

```text
∃ stock : 𝔹 ⟶ ℕ, ∃ L A : 𝔹 ⟶ Unit ⟶ Prop, stock true = stock false ∧ 0 < stock true
∧ (∀ t x, L t x) ∧ Available (L true) (A true) ∧ ¬ Available (L false) (A false)
```

[Lean 4 · peel](../../corpus/chapters/Marx.lean#L464)

```lean
theorem peel :
    ∃ stock : Bool → Nat, ∃ L A : Bool → Unit → Prop,
      stock true = stock false ∧ 0 < stock true ∧
      (∀ t x, L t x) ∧ Available (L true) (A true) ∧
      ¬ Available (L false) (A false)
```

## MRX-041

**A material limit on the timing of replacement**

Karl Marx · Zur Kritik der politischen Ökonomie · [Vorwort (1859), MEW 13, p. 9](<https://e-und-p.org/mlwerke.de/me/me13/me13_007.htm>)

> Existenzbedingungen

*Conditional inference*

I required material conditions · date i time ready · change transition to higher relations

**Formal logic**

```text
∀ (I : 𝒰) (date : I ⟶ ℕ) (change : ℕ ⟶ Prop), (∀ t, change t ⟶ Ready date t) ⟶ ∀ (i
: I) (t : ℕ), (t < date i) ⟶ ¬ change t
```

[Lean 4 · material_bound](../../corpus/chapters/Marx.lean#L477)

```lean
theorem material_bound {I : Type} (date : I → Nat) (change : Nat → Prop)
    (requiresReady : ∀ t, change t → Ready date t)
    (i : I) (t : Nat) (early : t < date i) : ¬ change t
```

## MRX-042

**Readiness alone supplies no deadline**

Karl Marx · Zur Kritik der politischen Ökonomie · [Vorwort (1859), MEW 13, p. 9](<https://e-und-p.org/mlwerke.de/me/me13/me13_007.htm>)

> Produktionsverhältnisse

*Countermodel*

Ready all prerequisites present · lag arbitrary observation horizon · change eventual transition

**Formal logic**

```text
∀ (lag : ℕ), ∃ date : Unit ⟶ ℕ, ∃ change : ℕ ⟶ Prop, Ready date 0 ∧ (∀ t, change t ⟶
Ready date t) ∧ (∃ t, change t) ∧ (∀ t, t ≤ lag ⟶ ¬ change t)
```

[Lean 4 · no_deadline](../../corpus/chapters/Marx.lean#L482)

```lean
theorem no_deadline (lag : Nat) :
    ∃ date : Unit → Nat, ∃ change : Nat → Prop, Ready date 0 ∧
      (∀ t, change t → Ready date t) ∧ (∃ t, change t) ∧
      (∀ t, t ≤ lag → ¬ change t)
```

## MRX-043

**Transferred value limits the fall in unit value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 335–336](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Produktionsmittel

*Conditional inference*

q old output · c transferred value per piece · u, v newly added value per piece at the ordinary valuation

Uses [MRX-002](#mrx-002)

Used by [MRX-046](#mrx-046)

**Formal logic**

```text
∀ (q c u v : ℕ), (0 < q) ⟶ (0 < c) ⟶ (q * u = (q * 2) * v) ⟶ (0 < v) ⟶ u = 2 * v ∧ c
+ v < c + u ∧ c + u < 2 * (c + v)
```

[Lean 4 · doubled_output](../../corpus/chapters/Marx.lean#L492)

```lean
theorem doubled_output {q c u v : Nat} (batch : 0 < q) (inputs : 0 < c)
    (labour : q * u = (q * 2) * v) (added : 0 < v) :
    u = 2 * v ∧ c + v < c + u ∧ c + u < 2 * (c + v)
```

## MRX-044

**The individual value and the realized margin**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 335–337](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Extramehrwert

*Conditional inference*

a average day · x innovator · q units sold · i individual unit value · p sale price · e excess per unit

Uses [MRX-019](#mrx-019)

Used by [MRX-046](#mrx-046)

**Formal logic**

```text
∀ (a x : Day) (q i p : ℕ), (0 < q) ⟶ (hours x = hours a) ⟶ (q * i = x.c + a.r *
hours x) ⟶ (q * p = product x) ⟶ (wage x = wage a) ⟶ ∀ (e : ℕ), (surplus x = surplus
a + q * e ↔ p = i + e)
```

[Lean 4 · extra_margin](../../corpus/chapters/Marx.lean#L501)

```lean
theorem extra_margin (a x : Day) {q i p : Nat} (batch : 0 < q)
    (same : hours x = hours a)
    (individual : q * i = x.c + a.r * hours x) (sale : q * p = product x)
    (pay : wage x = wage a) (e : Nat) :
    surplus x = surplus a + q * e ↔ p = i + e
```

## MRX-045

**Replacing the same wage in less time**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 336–337](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> potenzierte Arbeit

*Conditional inference*

a average day · x innovator · r monetary expression per time unit · n time replacing daily pay

Uses [MRX-019](#mrx-019)

Used by [MRX-046](#mrx-046)

**Formal logic**

```text
∀ (a x : Day), (hours x = hours a) ⟶ (wage x = wage a) ⟶ (surplus a < surplus x) ⟶
a.r < x.r ∧ x.n < a.n
```

[Lean 4 · exceptional_labour](../../corpus/chapters/Marx.lean#L520)

```lean
theorem exceptional_labour (a x : Day) (same : hours x = hours a)
    (pay : wage x = wage a) (gain : surplus a < surplus x) :
    a.r < x.r ∧ x.n < a.n
```

## MRX-046

**Twenty-four pieces sold at ten pence each**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 335–337](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> 10 d.

*Model construction*

v value added per piece at ordinary valuation · money in pence · time in half-hours · x.s surplus time

Uses [MRX-043](#mrx-043) · [MRX-044](#mrx-044) · [MRX-045](#mrx-045)

Used by [MRX-049](#mrx-049)

**Formal logic**

```text
∀ (a x : Day) (v : ℕ), (24 * v = 12 * 6) ⟶ (a.r = 3) ⟶ (hours a = 24) ⟶ (wage a =
60) ⟶ (hours x = hours a) ⟶ (wage x = wage a) ⟶ (x.c = 24 * 6) ⟶ (24 * 10 = product
x) ⟶ 6 + v < 10 ∧ 10 < 6 + 6 ∧ surplus x = surplus a + 24 ∧ a.r < x.r ∧ x.n < a.n ∧
x.n = 15 ∧ x.s = 9
```

[Lean 4 · ten_pence](../../corpus/chapters/Marx.lean#L536)

```lean
theorem ten_pence (a x : Day) {v : Nat} (added : 24 * v = 12 * 6)
    (ordinary : a.r = 3) (day : hours a = 24)
    (daily : wage a = 60) (same : hours x = hours a) (pay : wage x = wage a)
    (inputs : x.c = 24 * 6) (sale : 24 * 10 = product x) :
    6 + v < 10 ∧ 10 < 6 + 6 ∧ surplus x = surplus a + 24 ∧
    a.r < x.r ∧ x.n < a.n ∧ x.n = 15 ∧ x.s = 9
```

## MRX-047

**The general rate after the new technique spreads**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 337–338](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> allgemeine Rate

*Conditional inference*

a, b social averages · r normal monetary expression of labour · wage value of labour-power · ratios by cross products

Uses [MRX-019](#mrx-019) · [MRX-022](#mrx-022)

Used by [MRX-048](#mrx-048)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ((surplus a * wage b < surplus b
* wage a ↔ wage b < wage a) ∧ (surplus a < surplus b ↔ wage b < wage a))
```

[Lean 4 · general_rate](../../corpus/chapters/Marx.lean#L560)

```lean
theorem general_rate (a b : Day) (normal : a.r = b.r) (same : hours a = hours b) :
    (surplus a * wage b < surplus b * wage a ↔ wage b < wage a) ∧
    (surplus a < surplus b ↔ wage b < wage a)
```

## MRX-048

**Direct and indirect contributions to subsistence**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 334–335, 337–338](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Stiefels

*Interpretive model*

Basket fixed remainder plus k units at old and new values u, v · n necessary time

Uses [MRX-028](#mrx-028) · [MRX-047](#mrx-047)

Used by [MRX-049](#mrx-049)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ∀ (k u v : ℕ), (Basket a b k u v)
⟶ (v < u) ⟶ ((surplus a * wage b < surplus b * wage a ↔ 0 < k) ∧ (b.n < a.n ↔ 0 <
k))
```

[Lean 4 · basket_weight](../../corpus/chapters/Marx.lean#L583)

```lean
theorem basket_weight (a b : Day) (normal : a.r = b.r) (same : hours a = hours b)
    {k u v : Nat} (cost : Basket a b k u v) (cheaper : v < u) :
    (surplus a * wage b < surplus b * wage a ↔ 0 < k) ∧
    (b.n < a.n ↔ 0 < k)
```

## MRX-049

**One initial gain with two possible general rates**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 334–338](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Lebensmittel

*Countermodel*

a baseline · x exceptional sale · b, d after diffusion · Basket counts zero or one unit · pence and half-hours

Uses [MRX-046](#mrx-046) · [MRX-048](#mrx-048)

**Formal logic**

```text
∃ a x b d : Day, hours a = 24 ∧ hours x = hours a ∧ wage a = 60 ∧ wage x = wage a ∧
product x = 24 * 10 ∧ surplus x = surplus a + 24 ∧ hours b = hours a ∧ hours d =
hours a ∧ b.r = a.r ∧ d.r = a.r ∧ product b = 24 * 9 ∧ product d = 24 * 9 ∧ Basket a
b 0 12 9 ∧ Basket a d 1 12 9 ∧ surplus b = surplus a ∧ wage b = wage a ∧ surplus a *
wage d < surplus d * wage a
```

[Lean 4 · same_innovation](../../corpus/chapters/Marx.lean#L602)

```lean
theorem same_innovation :
    ∃ a x b d : Day, hours a = 24 ∧ hours x = hours a ∧ wage a = 60 ∧
    wage x = wage a ∧ product x = 24 * 10 ∧ surplus x = surplus a + 24 ∧
    hours b = hours a ∧ hours d = hours a ∧ b.r = a.r ∧ d.r = a.r ∧
    product b = 24 * 9 ∧ product d = 24 * 9 ∧
    Basket a b 0 12 9 ∧ Basket a d 1 12 9 ∧
    surplus b = surplus a ∧ wage b = wage a ∧
    surplus a * wage d < surplus d * wage a
```
