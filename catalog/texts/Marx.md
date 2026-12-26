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

**Use, labour and production for one’s own needs**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.1, p. 55](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-001) · [本章](../../corpus/systems/Marx.md)

Air is useful without labour. A person can also work for their own use. Marx distinguishes value, use value and production for others before asking how value appears in exchange. The last clause models a product kept for one's own needs.

> Wer durch sein Produkt sein eignes Bedürfnis befriedigt

*Conditional inference*

U use value · V value · L labour expended · C commodity · O produced for others · N satisfies the producer’s own need

**Formal logic**

```text
∀ (X : 𝒰) (U V L C O N : X ⟶ Prop), (∀ x, V x ⟶ U x) ⟶ (∀ x, V x ⟶ L x) ⟶ (∀ x, C x
⟶ O x) ⟶ (∃ x, U x ∧ ¬ L x) ⟶ (∃ x, L x ∧ ¬ U x) ⟶ (∃ x, N x ∧ U x ∧ L x ∧ ¬ O x) ⟶
(∃ x, U x ∧ ¬ V x) ∧ (∃ x, L x ∧ ¬ V x) ∧ (∃ x, N x ∧ U x ∧ L x ∧ ¬ C x)
```

**Back-translation**

Suppose value requires both use and labour, and commodities require production for others. Given a use without labour, labour without use, and a useful labour product made for oneself alone, there are a use without value, labour without value and a useful labour product meeting the producer’s own need outside commodity production.

**Scope of the reconstruction**

Each case requires an example. Production for others is a necessary condition here. The further conditions under which a product passes to others through exchange remain open.

[Lean 4 · use_boundary](../../corpus/chapters/Marx.lean#L10)

```lean
theorem use_boundary {X : Type} (U V L C O N : X → Prop)
    (requiresUse : ∀ x, V x → U x) (requiresLabour : ∀ x, V x → L x)
    (forOthers : ∀ x, C x → O x)
    (air : ∃ x, U x ∧ ¬ L x) (waste : ∃ x, L x ∧ ¬ U x)
    (own : ∃ x, N x ∧ U x ∧ L x ∧ ¬ O x) :
    (∃ x, U x ∧ ¬ V x) ∧ (∃ x, L x ∧ ¬ V x) ∧ (∃ x, N x ∧ U x ∧ L x ∧ ¬ C x)
```

## MRX-002

**A handloom hour after the technical change**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.1, pp. 53–54](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-002) · [本章](../../corpus/systems/Marx.md)

Power looms change what an hour of hand weaving counts for socially. The calculation idealizes the reported reduction to an exact halving of time per unit.

> Der englische Handweber

*Conditional inference*

q initial output · a, b socially necessary time per unit before and after

Used by [MRX-029](#mrx-029) · [MRX-043](#mrx-043)

**Formal logic**

```text
∀ (q a b : ℕ), (0 < q) ⟶ (q * a = (q * 2) * b) ⟶ (0 < b) ⟶ a = 2 * b ∧ b < a
```

**Back-translation**

For any positive output and positive new time per unit, if twice that output takes the same total time as before, the old unit time equals twice the new one and exceeds it.

**Scope of the reconstruction**

The calculation takes the approximate change as exact and concerns socially necessary time. The hand weaver’s personal hours are outside the equation.

[Lean 4 · handloom](../../corpus/chapters/Marx.lean#L23)

```lean
theorem handloom {q a b : Nat} (output : 0 < q)
    (sameTime : q * a = (q * 2) * b) (positive : 0 < b) :
    a = 2 * b ∧ b < a
```

## MRX-003

**The two poles of one expression**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.A.1, pp. 63–64](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-003) · [本章](../../corpus/systems/Marx.md)

In the linen expression the coat supplies the material in which the linen expresses its value. The poles belong to that act of expression.

> Pole desselben Wertausdrucks

*Conditional inference*

Single T a b the sole expression is of a’s value in b · Relative source · Equivalent target · transposeTable reverses each expression

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (a b : G), (Single T a b) ⟶ Relative T a ∧ Equivalent T b ∧
(∀ x, Relative T x ⟶ ¬ Equivalent T x) ∧ Single (transposeTable T) b a
```

**Back-translation**

Suppose a display contains just one expression, that of a’s value in b. Then a has the relative role and b the equivalent role. No kind occupies both roles in that display. Reversing it leaves only the expression of b’s value in a.

**Scope of the reconstruction**

The relation excludes self-expression. It keeps the direction of Marx’s linen and coat example but drops the quantities exchanged.

[Lean 4 · single_poles](../../corpus/chapters/Marx.lean#L45)

```lean
theorem single_poles {G : Type} {T : Table G} {a b : G} (h : Single T a b) :
    Relative T a ∧ Equivalent T b ∧
    (∀ x, Relative T x → ¬ Equivalent T x) ∧ Single (transposeTable T) b a
```

## MRX-004

**Reversing the whole expanded series**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.B.3–C.1, pp. 79–80](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-004) · [本章](../../corpus/systems/Marx.md)

Marx asks what the other owners are already doing when the owner of linen expresses its value in many commodities. Reversal applies to the series together.

> Jede dieser Gleichungen enthält aber rückbezüglich auch die identische Gleichung

*Conditional inference*

Expanded one source for all others · General one common target · transposeTable reverses every arrow

Used by [MRX-009](#mrx-009)

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (e : G), (Expanded T e ↔ General (transposeTable T) e)
```

**Back-translation**

In a nonempty display, the expressions are exactly those of e’s value in each other kind if and only if the reversed display consists exactly of the expressions of each other kind’s value in e. In an empty display neither form holds.

**Scope of the reconstruction**

Both forms require at least one expression and range over a given set of kinds. The relation encodes no terms of exchange.

[Lean 4 · reverse_total](../../corpus/chapters/Marx.lean#L66)

```lean
theorem reverse_total {G : Type} (T : Table G) (e : G) :
    Expanded T e ↔ General (transposeTable T) e
```

## MRX-005

**Exclusion from the unified relative form**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.2, pp. 82–83](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-005) · [本章](../../corpus/systems/Marx.md)

The commodity serving as common equivalent has to use the expanded series to express its own relative value. The exclusion is local to the general form.

> von der einheitlichen und daher allgemeinen relativen Wertform der Warenwelt ausgeschlossen

*Conditional inference*

General T e common equivalent · Relative source · Equivalent target

Used by [MRX-006](#mrx-006) · [MRX-010](#mrx-010) · [MRX-014](#mrx-014)

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (e : G), (General T e) ⟶ ((∀ x, Relative T x ↔ x ≠ e) ∧ (∀
x, Equivalent T x ↔ x = e))
```

**Back-translation**

If e serves as common equivalent, a kind occupies the relative position exactly when it differs from e, and the equivalent position exactly when it is e.

**Scope of the reconstruction**

This holds inside one unified expression. Expressing the value of e itself calls for another arrangement.

[Lean 4 · excluded](../../corpus/chapters/Marx.lean#L85)

```lean
theorem excluded {G : Type} {T : Table G} {e : G} (h : General T e) :
    (∀ x, Relative T x ↔ x ≠ e) ∧ (∀ x, Equivalent T x ↔ x = e)
```

## MRX-006

**Uniqueness within a display**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.2–3, pp. 82–83](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-006) · [本章](../../corpus/systems/Marx.md)

Uniqueness follows once all expressions in one display use the same equivalent. This leaves the choice of commodity open.

> mit einer einzigen Ausnahme

*Conditional inference*

T one display · e, f proposed common equivalents

Uses [MRX-005](#mrx-005)

Used by [MRX-012](#mrx-012) · [MRX-013](#mrx-013)

**Formal logic**

```text
∀ (G : 𝒰) (T : Table G) (e f : G), (General T e) ⟶ (General T f) ⟶ e = f
```

**Back-translation**

If two kinds each serve as common equivalent in the same display, they coincide.

**Scope of the reconstruction**

The definition already requires all expressions to terminate in a single kind. The proof leaves the social selection of that kind open.

[Lean 4 · unique_role](../../corpus/chapters/Marx.lean#L100)

```lean
theorem unique_role {G : Type} {T : Table G} {e f : G} (he : General T e)
    (hf : General T f) : e = f
```

## MRX-007

**A new commodity enters the common form**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.1, pp. 80–81](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-007) · [本章](../../corpus/systems/Marx.md)

Marx says that each newly appearing kind of commodity must follow the others in expressing its value in the same equivalent. To track this requirement across two displays, the model carries each earlier expression into the later display.

> jede neu auftretende Warenart muß das nachmachen

*Conditional inference*

embed map from old kinds to new field · z kind outside its image · e and f old and new common equivalents

**Formal logic**

```text
∀ (G : 𝒰) (L : 𝒰) (T : Table G) (U : Table L) (e : G) (f : L) (embed : G ⟶ L),
(General T e) ⟶ (General U f) ⟶ (∀ x y, T.shows x y ⟶ U.shows (embed x) (embed y)) ⟶
∀ (z : L), (∀ x, z ≠ embed x) ⟶ f = embed e ∧ U.shows z (embed e)
```

**Back-translation**

Given two general forms and a map preserving every old expression, for each kind outside the map’s image the new equivalent equals the image of the old one, and the newcomer expresses its value in that image.

**Scope of the reconstruction**

Preservation of the old expressions is an added condition. The map may identify old kinds. Marx’s discussion of entry supplies no general law of persistence across changing markets.

[Lean 4 · new_kind](../../corpus/chapters/Marx.lean#L108)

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

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-008) · [本章](../../corpus/systems/Marx.md)

The general equivalent form is available to different commodities. Four named kinds illustrate this formal availability before a particular kind gains social currency.

> Sie kann also jeder Ware zukommen

*Model construction*

Good linen, coat, gold, wheat · common e all others point to e

Used by [MRX-009](#mrx-009) · [MRX-011](#mrx-011) · [MRX-013](#mrx-013) · [MRX-014](#mrx-014) · [MRX-015](#mrx-015)

**Formal logic**

```text
∀ (e : Good), General (common e) e
```

**Back-translation**

Each of linen, coats, gold and wheat can be the common equivalent in the display constructed around that kind.

**Scope of the reconstruction**

The construction gives each kind a separate display. The social act that singles one out lies outside this four-kind example.

[Lean 4 · common_is_general](../../corpus/chapters/Marx.lean#L129)

```lean
theorem common_is_general (e : Good) : General (common e) e
```

## MRX-009

**Unordered pairs cannot identify the form**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.B.3–C.1, pp. 79–80](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-009) · [本章](../../corpus/systems/Marx.md)

Marx traces the reverse expression already contained in each equation of the expanded series. The following pair of displays tests how much of this change survives if we keep only the commodities paired.

> die identische Gleichung: 1 Rock = 20 Ellen Leinwand

*Countermodel*

Pairing forgets the direction · General common target · Expanded common source

Uses [MRX-004](#mrx-004) · [MRX-008](#mrx-008)

**Formal logic**

```text
∃ T U : Table Good, (∀ x y, Pairing T x y ↔ Pairing U x y) ∧ General T Good.linen ∧
Expanded U Good.linen ∧ ¬ ∃ e, General U e
```

**Back-translation**

Two displays on four kinds can have exactly the same unordered pairs, with linen the general equivalent in the first and the sole relative kind in the second, which has no common equivalent.

**Scope of the reconstruction**

Forgetting direction is an interpretive test of what the equations convey. Magnitudes and actual exchanges are absent.

[Lean 4 · pairing_insufficient](../../corpus/chapters/Marx.lean#L137)

```lean
theorem pairing_insufficient :
    ∃ T U : Table Good, (∀ x y, Pairing T x y ↔ Pairing U x y) ∧
    General T Good.linen ∧ Expanded U Good.linen ∧ ¬ ∃ e, General U e
```

## MRX-010

**When proposals can coexist without revision**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 2, p. 101](<https://e-und-p.org/mlwerke.de/me/me23/me23_099.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-010) · [本章](../../corpus/systems/Marx.md)

Each owner wants the others to recognize their own commodity as universal equivalent. Joint adoption tests what would happen if all kept their proposals.

> seine Ware daher als allgemeines Äquivalent aller andren Waren

*Interpretive model*

plans i proposed display · fav i nominated good · Joint one general display retaining all arrows

Uses [MRX-005](#mrx-005)

Used by [MRX-011](#mrx-011)

**Formal logic**

```text
∀ (G : 𝒰) (I : 𝒰) (plans : I ⟶ Table G) (fav : I ⟶ G), (∀ i, General (plans i) (fav
i)) ⟶ ∀ (base : I), (Joint plans ↔ ∀ i, fav i = fav base)
```

**Back-translation**

For any family of proposals each centred on its owner’s nominee, and any chosen owner, one general form retains every proposal’s expressions exactly when all nominees agree with that owner’s choice.

**Scope of the reconstruction**

The chosen owner supplies a starting point. Keeping all proposed expressions intact rules out negotiation or revision.

[Lean 4 · joint_iff](../../corpus/chapters/Marx.lean#L153)

```lean
theorem joint_iff {G : Type} {I : Type} (plans : I → Table G) (fav : I → G)
    (h : ∀ i, General (plans i) (fav i)) (base : I) :
    Joint plans ↔ ∀ i, fav i = fav base
```

## MRX-011

**Each owner nominates a different good**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 2, p. 101](<https://e-und-p.org/mlwerke.de/me/me23/me23_099.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-011) · [本章](../../corpus/systems/Marx.md)

Marx turns to social action to explain how a particular commodity is set apart. The example locates the obstacle to making every private proposal effective at once.

> nur die gesellschaftliche Tat kann eine bestimmte Ware zum allgemeinen Äquivalent machen

*Countermodel*

common i table centered on i · Joint simultaneous retention

Uses [MRX-008](#mrx-008) · [MRX-010](#mrx-010)

**Formal logic**

```text
(∀ i, General (common i) i) ∧ ¬ Joint common
```

**Back-translation**

Each of the four kinds has a general form centred on itself, yet no single general form preserves all four sets of expressions.

**Scope of the reconstruction**

One proposal per kind fixes the conflict in advance. The example leaves open how collective action settles it.

[Lean 4 · own_goods_conflict](../../corpus/chapters/Marx.lean#L173)

```lean
theorem own_goods_conflict : (∀ i, General (common i) i) ∧ ¬ Joint common
```

## MRX-012

**Uniqueness after stabilization**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.C.3–D, pp. 83–84](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-012) · [本章](../../corpus/systems/Marx.md)

Habit fixes the role to gold. Eventual persistence abstracts from the social process through which this happens.

> durch gesellschaftliche Gewohnheit endgültig mit der spezifischen Naturalform der Ware Gold

*Interpretive model*

H sequence of displays · Fixed eventually always the common equivalent

Uses [MRX-006](#mrx-006)

**Formal logic**

```text
∀ (G : 𝒰) (H : ℕ ⟶ Table G) (e f : G), (Fixed H e) ⟶ (Fixed H f) ⟶ e = f
```

**Back-translation**

In any sequence of displays, two kinds that each remain the common equivalent from some point onward must coincide.

**Scope of the reconstruction**

Eventual permanence gives a precise sense to fixation by custom. Its occurrence is left as a condition.

[Lean 4 · fixed_unique](../../corpus/chapters/Marx.lean#L183)

```lean
theorem fixed_unique {G : Type} {H : Nat → Table G} {e f : G}
    (he : Fixed H e) (hf : Fixed H f) : e = f
```

## MRX-013

**A finite run with gold cannot establish permanence**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.3.D, p. 84](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-013) · [本章](../../corpus/systems/Marx.md)

Marx describes the historical acquisition of the role by gold. A further question concerns what observations up to a given date establish about that history.

> eine bestimmte Ware historisch erobert, das Gold

*Countermodel*

P, Q histories · n final observed period · Fixed eventual permanence

Uses [MRX-006](#mrx-006) · [MRX-008](#mrx-008)

**Formal logic**

```text
∀ (n : ℕ), ∃ P Q : ℕ ⟶ Table Good, (∀ t, t ≤ n ⟶ P t = Q t) ∧ (∀ t, General (P t)
Good.gold) ∧ (∀ t, ∃ e, General (Q t) e) ∧ Fixed P Good.gold ∧ ¬ ∃ e, Fixed Q e
```

**Back-translation**

For every observation cutoff, two histories can agree through that date, one always and permanently centred on gold, the other always having a common equivalent yet never settling permanently on any kind.

**Scope of the reconstruction**

The second history is a constructed continuation. The question of what finite observations establish is an additional inquiry about the passage.

[Lean 4 · finite_window](../../corpus/chapters/Marx.lean#L192)

```lean
theorem finite_window (n : Nat) :
    ∃ P Q : Nat → Table Good, (∀ t, t ≤ n → P t = Q t) ∧
      (∀ t, General (P t) Good.gold) ∧ (∀ t, ∃ e, General (Q t) e) ∧
      Fixed P Good.gold ∧ ¬ ∃ e, Fixed Q e
```

## MRX-014

**An equivalent role is not a property of the body alone**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 1.4, pp. 86–87](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-014) · [本章](../../corpus/systems/Marx.md)

Marx asks how the social character of labour appears as an objective character of its products. Varying the display with the same bodies illustrates one relation that a physical list omits.

> Fetischismus, der den Arbeitsprodukten anklebt

*Interpretive model*

F classification by commodity kind alone · common e display centered on e

Uses [MRX-005](#mrx-005) · [MRX-008](#mrx-008)

**Formal logic**

```text
¬ ∃ F : Good ⟶ Prop, ∀ e x, Equivalent (common e) x ↔ F x
```

**Back-translation**

No classification of the four kinds by kind alone identifies the equivalent role correctly for every kind in every constructed common display.

**Scope of the reconstruction**

Varying the display isolates dependence on a relation. The social character of labour and its appearance in the products remain beyond this test.

[Lean 4 · mediated_role](../../corpus/chapters/Marx.lean#L213)

```lean
theorem mediated_role :
    ¬ ∃ F : Good → Prop, ∀ e x, Equivalent (common e) x ↔ F x
```

## MRX-015

**One value equivalent and two wheat prices**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 3.1, pp. 116–117](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-015) · [本章](../../corpus/systems/Marx.md)

Equal amounts of social labour in wheat and gold fix the benchmark at £2. Circumstances permit a quotation of £3 or compel one of £1. Those two possibilities enter as premises.

> Erlauben nun die Umstände, ihn zu 3 Pfd.St., oder zwingen sie, ihn zu 1 Pfd.St. zu notieren

*Model construction*

possible quotations under varying circumstances · T common gold display · 2 sterling equivalent of value

Uses [MRX-008](#mrx-008)

**Formal logic**

```text
∀ (possible : ℕ ⟶ Prop), possible 1 ⟶ possible 3 ⟶ ∃ T, General T Good.gold ∧ (∃ p,
Quote T possible p ∧ p < 2) ∧ (∃ p, Quote T possible p ∧ 2 < p)
```

**Back-translation**

For any set of possible prices containing £1 and £3, there is a display with gold as common equivalent where wheat admits both a quotation below £2 and one above it.

**Scope of the reconstruction**

The value benchmark and the possible quotations are given. The circumstances explaining a particular quotation are left unspecified.

[Lean 4 · wheat_prices](../../corpus/chapters/Marx.lean#L226)

```lean
theorem wheat_prices (possible : Nat → Prop) (low : possible 1) (high : possible 3) :
    ∃ T, General T Good.gold ∧ (∃ p, Quote T possible p ∧ p < 2) ∧
      (∃ p, Quote T possible p ∧ 2 < p)
```

## MRX-016

**A positive monetary increment**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.1, p. 165](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-016) · [本章](../../corpus/systems/Marx.md)

In money–commodity–money the difference at the end is quantitative. A positive increment records the result and leaves its production to the next argument.

> Dieses Inkrement oder den Überschuß über den ursprünglichen Wert

*Definition*

a money advanced · b money returned · Increment strictly positive excess

Used by [MRX-018](#mrx-018) · [MRX-020](#mrx-020) · [MRX-032](#mrx-032) · [MRX-035](#mrx-035) · [MRX-036](#mrx-036)

**Formal logic**

```text
∀ (a b : ℕ), (Increment a b ↔ a < b)
```

**Back-translation**

For any two money sums, the return contains a positive addition to the advance exactly when it exceeds the advance.

**Scope of the reconstruction**

This restates the quantitative condition in money terms. The intermediate purchase, sale and origin of the increase are open.

[Lean 4 · increment_iff](../../corpus/chapters/Marx.lean#L236)

```lean
theorem increment_iff (a b : Nat) : Increment a b ↔ a < b
```

## MRX-017

**Conservation through successive redistributions**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.2, p. 177](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-017) · [本章](../../corpus/systems/Marx.md)

A and B together hold £90 before the exchange and £90 afterward. Marx distinguishes this persistence of total value from the change in its distribution. The model iterates such redistributions.

> seine Verteilung zwischen A und B hat sich verändert

*Interpretive model*

Transfers finite shifts between closed accounts · a, b initial · x, y final values

Used by [MRX-018](#mrx-018)

**Formal logic**

```text
∀ (a b x y : ℕ), (Transfers a b x y) ⟶ a + b = x + y
```

**Back-translation**

Every finite sequence of transfers within a pair of accounts leaves their combined value unchanged.

**Scope of the reconstruction**

Only movements between the two accounts are allowed. The boundary excludes value entering through production or third parties.

[Lean 4 · redistribution](../../corpus/chapters/Marx.lean#L249)

```lean
theorem redistribution {a b x y : Nat} (t : Transfers a b x y) :
    a + b = x + y
```

## MRX-018

**Private gain and aggregate value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.2, pp. 177–178](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-018) · [本章](../../corpus/systems/Marx.md)

In Marx’s example the extra £10 in the seller’s hands corresponds to a loss for the second owner. The general calculation compares the directions of their changes.

> Nach dem Austausch haben wir denselben Gesamtwert von 90 Pfd.St.

*Conditional inference*

Increment positive excess · Transfers redistributions in a closed pair

Uses [MRX-016](#mrx-016) · [MRX-017](#mrx-017)

Used by [MRX-021](#mrx-021)

**Formal logic**

```text
∀ (a b x y : ℕ), (Transfers a b x y) ⟶ (¬ Increment (a+b) (x+y) ∧ (Increment a x ↔ y
< b))
```

**Back-translation**

After any finite sequence of transfers within two closed accounts their sum cannot increase, and the first account gains exactly when the second loses.

**Scope of the reconstruction**

The result concerns a redistribution of existing value. Individual exchange terms have no separate representation.

[Lean 4 · gain_and_loss](../../corpus/chapters/Marx.lean#L256)

```lean
theorem gain_and_loss {a b x y : Nat} (t : Transfers a b x y) :
    ¬ Increment (a+b) (x+y) ∧ (Increment a x ↔ y < b)
```

## MRX-019

**Transferred value and newly added value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 6, pp. 223–224, and ch. 7.1, pp. 226–228](<https://e-und-p.org/mlwerke.de/me/me23/me23_214.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-019) · [本章](../../corpus/systems/Marx.md)

The spinner preserves value from means of production while adding new value. The accounting uses only the portion consumed during the period.

> Er reproduziert sein eignes Äquivalent und einen Überschuß darüber

*Conditional inference*

d.c value of means of production used up · d.r positive value added per hour · d.n positive necessary hours · d.s surplus hours · advance c + rn · product c + r(n+s) · surplus rs

Used by [MRX-020](#mrx-020) · [MRX-032](#mrx-032) · [MRX-044](#mrx-044) · [MRX-045](#mrx-045) · [MRX-047](#mrx-047)

**Formal logic**

```text
∀ (d : Day), product d = advance d + surplus d
```

**Back-translation**

On every modelled day, the product equals the value advanced plus the surplus.

**Scope of the reconstruction**

The advance counts the means used up and the value of labour-power. A single hourly coefficient values all new labour, leaving the distinction between preserving and creating value in the definitions.

[Lean 4 · product_split](../../corpus/chapters/Marx.lean#L278)

```lean
theorem product_split (d : Day) : product d = advance d + surplus d
```

## MRX-020

**The threshold of valorization**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 5.2, pp. 208–209](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-020) · [本章](../../corpus/systems/Marx.md)

Marx continues the same process beyond the time needed to reproduce the value of labour-power. The inequality depends on a positive rate of value added.

> Dauert der Wertbildungsprozeß über diesen Punkt hinaus

*Conditional inference*

d.n hours replacing labour-power · hours full day · product and advance valued at par

Uses [MRX-016](#mrx-016) · [MRX-019](#mrx-019)

Used by [MRX-021](#mrx-021) · [MRX-024](#mrx-024) · [MRX-030](#mrx-030) · [MRX-034](#mrx-034)

**Formal logic**

```text
∀ (d : Day), (Increment (advance d) (product d) ↔ d.n < hours d)
```

**Back-translation**

For any day, the product exceeds the advance exactly when work continues past the time needed to replace the value of labour-power.

**Scope of the reconstruction**

The model fixes positive value added per hour and counts the product at its stipulated value. It gives no account of the conditions enabling prolonged work.

[Lean 4 · valorization](../../corpus/chapters/Marx.lean#L282)

```lean
theorem valorization (d : Day) : Increment (advance d) (product d) ↔ d.n < hours d
```

## MRX-021

**Twenty pounds of yarn at the stipulated values**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 5.2, pp. 208–209](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-021) · [本章](../../corpus/systems/Marx.md)

The second interval of spinning produces another batch. Twenty pounds of yarn embody 30 shillings against an advance of 27. The proof counts half-shillings.

> Das Pfund Garn kostet nach wie vor 1 sh. 6 d.

*Model construction*

d one working day · money in half-shillings · 20 pounds of yarn at 3 half-shillings per pound · Transfers pure redistribution

Uses [MRX-018](#mrx-018) · [MRX-020](#mrx-020)

**Formal logic**

```text
∃ d : Day, hours d = 12 ∧ wage d = 6 ∧ advance d = 54 ∧ product d = 60 ∧ product d =
20 * 3 ∧ Increment (advance d) (product d) ∧ ¬ Transfers (advance d) 0 (product d) 0
```

**Back-translation**

There is a twelve-hour day with labour-power worth 6 half-shillings, an advance of 54 and a product worth 60, equal to 20 pounds of yarn at 3 each. The product exceeds the advance, and transfers with an initially and finally empty second account cannot produce the increase.

**Scope of the reconstruction**

The yarn quantity and unit valuation come from the example. The product is recorded as a sum, so the numeral 20 carries its interpretation in pounds through the stated units. The transfer comparison adds a closed-account test.

[Lean 4 · yarn_case](../../corpus/chapters/Marx.lean#L292)

```lean
theorem yarn_case :
    ∃ d : Day, hours d = 12 ∧ wage d = 6 ∧ advance d = 54 ∧ product d = 60 ∧
      product d = 20 * 3 ∧
      Increment (advance d) (product d) ∧
      ¬ Transfers (advance d) 0 (product d) 0
```

## MRX-022

**The ratio of surplus labour to necessary labour**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 7.1, pp. 231–232](<https://e-und-p.org/mlwerke.de/me/me23/me23_226.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-022) · [本章](../../corpus/systems/Marx.md)

Necessary and surplus labour measure the two portions of newly added value when both hours have the same monetary expression.

> Diesen Teil des Arbeitstags nenne ich Surplusarbeitszeit

*Conditional inference*

wage value of labour-power · surplus added beyond it · d.n, d.s hours · ratios cross-multiplied

Used by [MRX-023](#mrx-023) · [MRX-031](#mrx-031) · [MRX-047](#mrx-047)

**Formal logic**

```text
∀ (d : Day), 0 < wage d ∧ surplus d * d.n = wage d * d.s
```

**Back-translation**

For each day the wage is positive, and surplus value divided by the wage equals surplus time divided by necessary time.

**Scope of the reconstruction**

Both portions of the day receive the same valuation per hour. Positive necessary time makes the cross-multiplied equality a ratio comparison.

[Lean 4 · time_ratio](../../corpus/chapters/Marx.lean#L304)

```lean
theorem time_ratio (d : Day) :
    0 < wage d ∧ surplus d * d.n = wage d * d.s
```

## MRX-023

**The share of the day falls below the rate of surplus value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 16, pp. 553–554](<https://e-und-p.org/mlwerke.de/me/me23/me23_553.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-023) · [本章](../../corpus/systems/Marx.md)

The denominator matters for the apparent division of the product. A share of the entire day understates the ratio to necessary labour when surplus labour is positive.

> II. Mehrarbeit /Arbeitstag

*Conditional inference*

d.s surplus hours · hours total hours · surplus divided by wage gives the rate

Uses [MRX-022](#mrx-022)

**Formal logic**

```text
∀ (d : Day), (0 < d.s) ⟶ wage d * d.s < surplus d * hours d
```

**Back-translation**

For every day with positive surplus time, surplus time as a fraction of the whole day is smaller than surplus value as a fraction of the wage.

**Scope of the reconstruction**

The result compares denominators at a common hourly valuation. The strict inequality would disappear at zero surplus.

[Lean 4 · share_below_rate](../../corpus/chapters/Marx.lean#L309)

```lean
theorem share_below_rate (d : Day) (s : 0 < d.s) :
    wage d * d.s < surplus d * hours d
```

## MRX-024

**Necessary labour leaves the length of the day open**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 8.1, pp. 245–246, 249](<https://e-und-p.org/mlwerke.de/me/me23/me23_245.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-024) · [本章](../../corpus/systems/Marx.md)

Marx draws three lines for seven, nine and twelve hours. Their initial segments coincide at six necessary hours. The varying extension measures surplus labour, leaving the limit of the working day to be explained.

> drei verschiedne Arbeitstage von 7, 9 und 12 Stunden

*Countermodel*

a, m, b days with the same six necessary hours · hours total duration · surplus value produced beyond replacement of the wage

Uses [MRX-020](#mrx-020)

**Formal logic**

```text
∃ a m b : Day, a.n = 6 ∧ m.n = 6 ∧ b.n = 6 ∧ wage a = wage m ∧ wage m = wage b ∧
hours a = 7 ∧ hours m = 9 ∧ hours b = 12 ∧ Increment (advance a) (product a) ∧
Increment (advance m) (product m) ∧ Increment (advance b) (product b) ∧ surplus a <
surplus m ∧ surplus m < surplus b
```

**Back-translation**

There are seven-, nine- and twelve-hour days with the same wage and six necessary hours each. All three yield positive increments, and surplus rises from the first through the third.

**Scope of the reconstruction**

These are the three contemplated extensions of the working day. Neither the physical limits nor the conflict over duration is encoded.

[Lean 4 · open_day](../../corpus/chapters/Marx.lean#L318)

```lean
theorem open_day :
    ∃ a m b : Day, a.n = 6 ∧ m.n = 6 ∧ b.n = 6 ∧ wage a = wage m ∧ wage m = wage b ∧
      hours a = 7 ∧ hours m = 9 ∧ hours b = 12 ∧
      Increment (advance a) (product a) ∧ Increment (advance m) (product m) ∧
      Increment (advance b) (product b) ∧ surplus a < surplus m ∧ surplus m < surplus b
```

## MRX-025

**A doubled rate and an unchanged mass of surplus value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 9, pp. 321–322](<https://e-und-p.org/mlwerke.de/me/me23/me23_321.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-025) · [本章](../../corpus/systems/Marx.md)

Marx illustrates compensation between the number employed and the rate of surplus value. At a constant value of labour-power, 100 workers supplying three hours of surplus labour each and 50 supplying six each produce the same mass of surplus value.

> ebenfalls einen Mehrwert von 50 Talern ab oder von 50 x 6 Arbeitsstunden

*Countermodel*

a, b average worker before and after the change · n necessary hours · s surplus hours · 100 and 50 workers · surplus divided by wage gives the rate

**Formal logic**

```text
∃ a b : Day, a.n = 6 ∧ b.n = 6 ∧ a.s = 3 ∧ b.s = 6 ∧ wage a = wage b ∧ surplus a <
surplus b ∧ surplus a * wage b < surplus b * wage a ∧ 50 * surplus b = 100 * surplus
a
```

**Back-translation**

At equal wages there are days with six necessary hours and respectively three and six surplus hours. Surplus per worker and its ratio to wages rise, yet 50 workers on the second day yield the same total surplus as 100 on the first.

**Scope of the reconstruction**

Marx’s numerical compensation assumes average workers and a constant value of labour-power. The calculation gives one feasible adjustment and leaves limits on extending work open.

[Lean 4 · mass_not_rate](../../corpus/chapters/Marx.lean#L332)

```lean
theorem mass_not_rate :
    ∃ a b : Day, a.n = 6 ∧ b.n = 6 ∧ a.s = 3 ∧ b.s = 6 ∧
      wage a = wage b ∧ surplus a < surplus b ∧
      surplus a * wage b < surplus b * wage a ∧ 50 * surplus b = 100 * surplus a
```

## MRX-026

**Two margins of change at a common intensity**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 15, §I, pp. 543–544, and III–IV, pp. 547–552](<https://e-und-p.org/mlwerke.de/me/me23/me23_542.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-026) · [本章](../../corpus/systems/Marx.md)

Marx varies productivity, intensity and duration in stages. This identity fixes value added per hour and records the net effect of movement in duration and necessary time.

> Größe des Arbeitstags und Intensität der Arbeit konstant

*Interpretive model*

d.r hourly value added · d.n necessary time · hours length of day

Used by [MRX-027](#mrx-027) · [MRX-028](#mrx-028)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (surplus a < surplus b ↔ hours a + b.n < hours b + a.n)
```

**Back-translation**

For any two days with equal value added per hour, surplus rises exactly when the later day plus the earlier necessary time exceeds the earlier day plus the later necessary time.

**Scope of the reconstruction**

The comparison holds hourly valuation fixed. Changes in intensity and productivity require separate assumptions about how they affect the two durations.

[Lean 4 · increase_test](../../corpus/chapters/Marx.lean#L340)

```lean
theorem increase_test (a b : Day) (intensity : a.r = b.r) :
    surplus a < surplus b ↔ hours a + b.n < hours b + a.n
```

## MRX-027

**Extension with necessary hours held constant**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 14, pp. 532–533](<https://e-und-p.org/mlwerke.de/me/me23/me23_531.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-027) · [本章](../../corpus/systems/Marx.md)

With necessary time held constant, prolonging work increases the surplus. Marx also considers the conditions making such prolongation possible.

> Produktion des absoluten Mehrwerts dreht sich nur um die Länge des Arbeitstags

*Conditional inference*

same fixed necessary hours · intensity common hourly value added

Uses [MRX-026](#mrx-026)

Used by [MRX-031](#mrx-031)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (a.n = b.n) ⟶ (surplus a < surplus b ↔ hours a < hours
b)
```

**Back-translation**

For two days with equal hourly valuation and equal necessary time, surplus rises exactly when total hours increase.

**Scope of the reconstruction**

Holding necessary time fixed isolates extension of the day. The institutional conditions of that extension remain outside the comparison.

[Lean 4 · absolute_route](../../corpus/chapters/Marx.lean#L351)

```lean
theorem absolute_route (a b : Day) (intensity : a.r = b.r) (same : a.n = b.n) :
    surplus a < surplus b ↔ hours a < hours b
```

## MRX-028

**Shortening necessary labour within the same day**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 331–334](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-028) · [本章](../../corpus/systems/Marx.md)

With the endpoint held fixed, Marx shifts the division within the day by shortening necessary labour.

> Subtraktion der notwendigen Arbeitszeit vom Gesamtarbeitstag

*Conditional inference*

same fixed total hours · d.n hours needed to reproduce labour-power

Uses [MRX-026](#mrx-026)

Used by [MRX-029](#mrx-029) · [MRX-048](#mrx-048)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ (surplus a < surplus b ↔ b.n <
a.n)
```

**Back-translation**

For two equally long days at the same hourly valuation, surplus rises exactly when necessary time falls.

**Scope of the reconstruction**

The endpoint is fixed. The comparison leaves open how the reproduction cost of labour-power falls.

[Lean 4 · relative_route](../../corpus/chapters/Marx.lean#L356)

```lean
theorem relative_route (a b : Day) (intensity : a.r = b.r)
    (same : hours a = hours b) :
    surplus a < surplus b ↔ b.n < a.n
```

## MRX-029

**Productivity in a subsistence industry**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 333–334, with ch. 1.1, pp. 53–54](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-029) · [本章](../../corpus/systems/Marx.md)

The innovation must reach the cost of reproducing labour-power. Here one component of the subsistence bundle becomes cheaper and the remainder stays fixed.

> dieselbe Masse Lebensmittel, die früher in 10, jetzt in 9 Stunden produziert wird

*Interpretive model*

q initial output · u, v time for one subsistence item · rest time for the remaining basket

Uses [MRX-002](#mrx-002) · [MRX-028](#mrx-028)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ∀ (q u v rest : ℕ), (0 < q) ⟶ (q
* u = (q * 2) * v) ⟶ (0 < v) ⟶ (a.n = rest + u) ⟶ (b.n = rest + v) ⟶ surplus a <
surplus b ∧ wage b < wage a
```

**Back-translation**

At fixed day length and hourly valuation, suppose positive output doubles in the same time, new unit time stays positive and necessary time consists of one such unit plus an unchanged remainder. Then surplus increases and the wage falls.

**Scope of the reconstruction**

Marx illustrates a fall from ten hours to nine for the whole subsistence bundle. This model takes exact doubling from the loom comparison and applies it to one component whose full saving enters necessary time.

[Lean 4 · basket_channel](../../corpus/chapters/Marx.lean#L363)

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

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-030) · [本章](../../corpus/systems/Marx.md)

The wage form makes the entire day appear paid. Paying the value of labour-power still leaves room for labour beyond its reproduction.

> Gesamtarbeitstags von 12 Stunden, welcher 6 unbezahlte Stunden enthält

*Interpretive model*

wage full value of labour-power · d.r × hours newly created value

Uses [MRX-020](#mrx-020)

**Formal logic**

```text
∀ (d : Day), (wage d < d.r * hours d ↔ Increment (advance d) (product d))
```

**Back-translation**

On any day the wage falls short of the entire newly added value exactly when product value exceeds the advance.

**Scope of the reconstruction**

Wages are set equal to the value of labour-power. The appearance of remuneration for all labour is a further issue in the wage form.

[Lean 4 · wage_appearance](../../corpus/chapters/Marx.lean#L377)

```lean
theorem wage_appearance (d : Day) :
    wage d < d.r * hours d ↔ Increment (advance d) (product d)
```

## MRX-031

**An unchanged daily wage and a falling hourly price**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 18, pp. 565–566](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-031) · [本章](../../corpus/systems/Marx.md)

A given daily sum can mask a fall in the hourly price as work is prolonged. The calculation keeps the daily sum unchanged.

> Der so gefundene Preis der Arbeitsstunde dient als Einheitsmaß

*Conditional inference*

wage daily amount · hours daily duration · hourly quotients compared by cross multiplication

Uses [MRX-022](#mrx-022) · [MRX-027](#mrx-027)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (a.n = b.n) ⟶ (hours a < hours b) ⟶ wage a = wage b ∧
wage b * hours a < wage a * hours b ∧ surplus a < surplus b
```

**Back-translation**

Whenever work is prolonged at unchanged necessary time and hourly valuation, the daily wage stays equal, the wage per hour falls and surplus rises.

**Scope of the reconstruction**

The hourly price is the daily payment divided by hours. Hourly value added is held fixed and has a different role in the calculation.

[Lean 4 · time_wage](../../corpus/chapters/Marx.lean#L384)

```lean
theorem time_wage (a b : Day) (intensity : a.r = b.r) (same : a.n = b.n)
    (longer : hours a < hours b) :
    wage a = wage b ∧ wage b * hours a < wage a * hours b ∧
    surplus a < surplus b
```

## MRX-032

**Dividing realized surplus between revenue and capital**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 22.3, pp. 617–618](<https://e-und-p.org/mlwerke.de/me/me23/me23_605.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-032) · [本章](../../corpus/systems/Marx.md)

Marx considers how much of realized surplus goes to the capitalist’s consumption and how much is accumulated. Dividing the entire product value between expenditure and the next advance lets the model compare the latter with the sum originally advanced.

> ein andrer Teil als Kapital angewandt oder akkumuliert

*Conditional inference*

Reinvest next capital plus spent revenue equals product value · advance replaced capital

Uses [MRX-016](#mrx-016) · [MRX-019](#mrx-019)

Used by [MRX-033](#mrx-033)

**Formal logic**

```text
∀ (d : Day) (spent next : ℕ), (Reinvest d spent next) ⟶ ((advance d = next ↔ spent =
surplus d) ∧ (Increment (advance d) next ↔ spent < surplus d))
```

**Back-translation**

Whenever spending and the next advance sum to the product value, the advance stays unchanged exactly when spending equals the surplus. The advance grows exactly when spending is less than the surplus.

**Scope of the reconstruction**

Only a balance equation is imposed. Spending beyond surplus can reduce capital, and the availability of replacement inputs remains untested.

[Lean 4 · division_of_surplus](../../corpus/chapters/Marx.lean#L397)

```lean
theorem division_of_surplus (d : Day) (spent next : Nat) (h : Reinvest d spent next) :
    (advance d = next ↔ spent = surplus d) ∧
    (Increment (advance d) next ↔ spent < surplus d)
```

## MRX-033

**A stationary stock and cumulative consumption**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 21, pp. 592–595](<https://e-und-p.org/mlwerke.de/me/me23/me23_589.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-033) · [本章](../../corpus/systems/Marx.md)

In simple reproduction the capital advanced stays numerically constant while the capitalist consumes the equivalent of the original advance over successive periods.

> Summe des verzehrten Mehrwerts = 5 × 200

*Conditional inference*

k capital by period · d.s surplus hours · t number of identical periods

Uses [MRX-032](#mrx-032)

**Formal logic**

```text
∀ (d : Day) (k : ℕ ⟶ ℕ), (k 0 = advance d) ⟶ (∀ t, k t = advance d ⟶ Reinvest d
(surplus d) (k (t+1))) ⟶ (0 < d.s) ⟶ (∀ t, k t = advance d) ∧ ∃ t, advance d ≤ t *
surplus d
```

**Back-translation**

Suppose the initial stock equals the advance and each return to that stock leads to spending the full surplus and carrying the remainder forward. With positive surplus time the stock stays constant, and cumulative spending eventually reaches or exceeds the initial advance.

**Scope of the reconstruction**

Each period repeats the same day. The general bound permits overshooting the original advance, whereas Marx’s five-period example reaches it exactly.

[Lean 4 · simple_reproduction](../../corpus/chapters/Marx.lean#L405)

```lean
theorem simple_reproduction (d : Day) (k : Nat → Nat) (start : k 0 = advance d)
    (renew : ∀ t, k t = advance d → Reinvest d (surplus d) (k (t+1)))
    (s : 0 < d.s) :
    (∀ t, k t = advance d) ∧ ∃ t, advance d ≤ t * surplus d
```

## MRX-034

**Surplus labour and full reinvestment**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 22.1, pp. 605–607](<https://e-und-p.org/mlwerke.de/me/me23/me23_605.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-034) · [本章](../../corpus/systems/Marx.md)

Turning surplus into additional means of production and labour-power requires the appropriate material product. The proof assumes realization and full reinvestment.

> ein Fünftel im Ankauf neuer Spinnarbeiter

*Conditional inference*

next capital carried forward · Reinvest d 0 next assigns all product value to that capital

Uses [MRX-020](#mrx-020)

**Formal logic**

```text
∀ (d : Day) (next : ℕ), (Reinvest d 0 next) ⟶ (Increment (advance d) next ↔ d.n <
hours d)
```

**Back-translation**

Whenever all product value goes to the next advance, capital grows exactly when the working day exceeds necessary time.

**Scope of the reconstruction**

The equality records full reinvestment in value terms. It presupposes realization and leaves the required additional means of production and labour-power unspecified.

[Lean 4 · expanded_reproduction](../../corpus/chapters/Marx.lean#L417)

```lean
theorem expanded_reproduction (d : Day) (next : Nat) (h : Reinvest d 0 next) :
    Increment (advance d) next ↔ d.n < hours d
```

## MRX-035

**Growth at an unchanged composition**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 23.1, pp. 640–641](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-035) · [本章](../../corpus/systems/Marx.md)

Marx first considers accumulation with the composition of capital unchanged. The variable component then grows in the stipulated proportion.

> die Zusammensetzung des Kapitals unverändert bleibt

*Conditional inference*

k, l total capital · v, w variable parts · ratio fixed variable share

Uses [MRX-016](#mrx-016)

**Formal logic**

```text
∀ (k l v w : ℕ), (0 < v) ⟶ (Increment k l) ⟶ (w * k = v * l) ⟶ v < w
```

**Back-translation**

For any increase in total capital with a positive initial variable component and unchanged proportional composition, the variable component increases.

**Scope of the reconstruction**

Composition is represented by a cross-product equality. A claim about numbers employed would also need a cost per worker.

[Lean 4 · unchanged_composition](../../corpus/chapters/Marx.lean#L425)

```lean
theorem unchanged_composition {k l v w : Nat} (positive : 0 < v)
    (growth : Increment k l) (ratio : w * k = v * l) : v < w
```

## MRX-036

**A falling variable share and a rising absolute amount**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 23.2, p. 652](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-036) · [本章](../../corpus/systems/Marx.md)

In the worked comparison, 3,000 of 6,000 becomes 3,600 of 18,000. The demand for labour may grow absolutely as its share falls.

> Er war 3.000 Pfd. St., er beträgt jetzt 3.600 Pfd. St.

*Model construction*

k, l totals in pounds · v, w variable capital · cross products compare shares

Uses [MRX-016](#mrx-016)

**Formal logic**

```text
∃ k l v w : ℕ, k = 6000 ∧ l = 18000 ∧ 2 * v = k ∧ 5 * w = l ∧ Increment k l ∧ v < w
∧ w * k < v * l
```

**Back-translation**

Total capital can grow from £6,000 to £18,000 while the variable part grows from half of the first total to a fifth of the second, increasing in amount and falling in share.

**Scope of the reconstruction**

The figures compare monetary magnitudes. Inferring labour demand from them depends on the terms for purchasing labour-power.

[Lean 4 · changing_composition](../../corpus/chapters/Marx.lean#L431)

```lean
theorem changing_composition :
    ∃ k l v w : Nat, k = 6000 ∧ l = 18000 ∧ 2 * v = k ∧ 5 * w = l ∧
      Increment k l ∧ v < w ∧ w * k < v * l
```

## MRX-037

**The two senses of freedom in the purchase of labour-power**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 4.3, pp. 182–184](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-037) · [本章](../../corpus/systems/Marx.md)

The seller can dispose of labour-power and lacks the means to put it to work independently. Marx asks how the money owner comes to encounter such a seller. The proof exhibits the same person under both descriptions.

> frei in dem Doppelsinn, daß er als freie Person über seine Arbeitskraft als seine Ware verfügt

*Conditional inference*

C capitalist purchase · L power to dispose of labour-power · A independent access to means of production · seller sells labour-power in the relation under discussion

Used by [MRX-039](#mrx-039) · [MRX-040](#mrx-040)

**Formal logic**

```text
∀ (P : 𝒰) (L A seller : P ⟶ Prop) (C : Prop), (C ⟶ ∃ x, seller x) ⟶ (∀ x, seller x ⟶
L x) ⟶ (∀ x, seller x ⟶ ¬ A x) ⟶ (C ⟶ ∃ x, seller x ∧ L x ∧ ¬ A x) ∧ ((∀ x, L x ⟶ A
x) ⟶ ¬ C)
```

**Back-translation**

Assume a capitalist purchase requires a seller and each seller can dispose of labour-power and lacks independent access to the means of production. The purchase then requires one person meeting all three descriptions, and is impossible if everyone with that power has access.

**Scope of the reconstruction**

The premises put both conditions on each seller. They leave the historical formation of such sellers and the duration of the sale open.

[Lean 4 · double_freedom](../../corpus/chapters/Marx.lean#L441)

```lean
theorem double_freedom {P : Type} (L A seller : P → Prop) (C : Prop)
    (purchase : C → ∃ x, seller x) (disposal : ∀ x, seller x → L x)
    (separated : ∀ x, seller x → ¬ A x) :
    (C → ∃ x, seller x ∧ L x ∧ ¬ A x) ∧ ((∀ x, L x → A x) → ¬ C)
```

## MRX-038

**Renewing separation across successive periods**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 21, pp. 595–596, 603](<https://e-und-p.org/mlwerke.de/me/me23/me23_589.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-038) · [本章](../../corpus/systems/Marx.md)

Production renews the separation on which it depends. The succession premise allows a different person to occupy that position in the next period.

> die Scheidung zwischen Arbeitskraft und Arbeitsbedingungen

*Interpretive model*

L disposal of labour-power · A independent access · Available someone can dispose of their labour-power but lacks independent access to the means of production

Used by [MRX-039](#mrx-039)

**Formal logic**

```text
∀ (P : 𝒰) (L A : ℕ ⟶ P ⟶ Prop), (Available (L 0) (A 0)) ⟶ (∀ t x, L t x ⟶ ¬ A t x ⟶
∃ y, L (t+1) y ∧ ¬ A (t+1) y) ⟶ ∀ (t : ℕ), Available (L t) (A t)
```

**Back-translation**

If someone initially can dispose of labour-power and lacks independent access to the means, and each such case yields some such case next period, every period has at least one such person.

**Scope of the reconstruction**

Reproduction of separation is supplied as the succession rule. Individual identity can change from one period to the next.

[Lean 4 · reproduced_separation](../../corpus/chapters/Marx.lean#L455)

```lean
theorem reproduced_separation {P : Type} (L A : Nat → P → Prop)
    (initial : Available (L 0) (A 0))
    (renew : ∀ t x, L t x → ¬ A t x → ∃ y, L (t+1) y ∧ ¬ A (t+1) y)
    (t : Nat) : Available (L t) (A t)
```

## MRX-039

**The genesis and persistence of separation**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 24.1, pp. 741–743](<https://e-und-p.org/mlwerke.de/me/me23/me23_741.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-039) · [本章](../../corpus/systems/Marx.md)

The historical question concerns the process that separates producers from their conditions of work. Universal initial access and an unchanged population are assumptions of this illustrative history.

> der historische Scheidungsprozeß von Produzent und Produktionsmittel

*Interpretive model*

C capitalist purchase · L disposal of labour-power · A access to means · k observed onset or later stage

Uses [MRX-037](#mrx-037) · [MRX-038](#mrx-038)

**Formal logic**

```text
∀ (P : 𝒰) (L A : ℕ ⟶ P ⟶ Prop) (C : ℕ ⟶ Prop), (∀ t, C t ⟶ Available (L t) (A t)) ⟶
(∀ x, A 0 x) ⟶ (∀ t x, L t x ⟶ ¬ A t x ⟶ ∃ y, L (t+1) y ∧ ¬ A (t+1) y) ⟶ ∀ (k : ℕ),
(C k) ⟶ ¬ C 0 ∧ (∃ x, A 0 x ∧ ¬ A k x) ∧ (∀ n, Available (L (k+n)) (A (k+n)))
```

**Back-translation**

Suppose every capitalist purchase of labour-power requires someone free to dispose of their labour-power but without independent access to the means of production. Whenever anyone is in that position, someone is in it the next period. Suppose everyone initially has independent access. If a purchase occurs at a given date, none occurred initially and someone has lost access since the start. In each period from the date of purchase onward, at least one person occupies that position.

**Scope of the reconstruction**

The population is fixed and initial access is universal by assumption. The proof supplies neither an account of expropriation nor a first date of purchase.

[Lean 4 · prior_expropriation](../../corpus/chapters/Marx.lean#L465)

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

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-040) · [本章](../../corpus/systems/Marx.md)

Peel transported people and means of production to Swan River. Independent access to land could let workers leave wage service. The argument tests access for the people who arrived with the stock.

> blieb Herr Peel, ohne einen Diener

*Conditional inference*

P persons travelling · stock cargo · L disposal of labour-power · origin, colony independent access before and after migration

Uses [MRX-037](#mrx-037)

**Formal logic**

```text
∀ (P : 𝒰) (stock : ℕ) (L origin colony : P ⟶ Prop), 0 < stock ⟶ Available L origin ⟶
(∀ x, L x ⟶ colony x) ⟶ ∃ x, L x ∧ ¬ origin x ∧ colony x ∧ stockAndDependence stock
L origin ∧ ¬ stockAndDependence stock L colony
```

**Back-translation**

Take positive stock and someone at origin free to sell labour-power but lacking access to means. If all who can sell have access in the colony, one such person gains access and the stock meets the dependence condition only at origin.

**Scope of the reconstruction**

The comparison holds persons, power of disposal and cargo fixed. Universal access in the colony strengthens what the Peel episode itself establishes.

[Lean 4 · peel](../../corpus/chapters/Marx.lean#L485)

```lean
theorem peel {P : Type} (stock : Nat) (L origin colony : P → Prop)
    (cargo : 0 < stock)
    (depart : Available L origin) (access : ∀ x, L x → colony x) :
    ∃ x, L x ∧ ¬ origin x ∧ colony x ∧
      stockAndDependence stock L origin ∧ ¬ stockAndDependence stock L colony
```

## MRX-041

**A material limit on the timing of replacement**

Karl Marx · Zur Kritik der politischen Ökonomie · [Vorwort (1859), MEW 13, p. 9](<https://e-und-p.org/mlwerke.de/me/me13/me13_007.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-041) · [本章](../../corpus/systems/Marx.md)

In the 1859 Preface Marx locates the maturation of the material conditions of higher relations inside the old society. A date for each condition encodes just the temporal constraint.

> die materiellen Existenzbedingungen derselben im Schoß der alten Gesellschaft

*Conditional inference*

I required material conditions · date i time ready · change transition to higher relations

**Formal logic**

```text
∀ (I : 𝒰) (date : I ⟶ ℕ) (change : ℕ ⟶ Prop), (∀ t, change t ⟶ Ready date t) ⟶ ∀ (i
: I) (t : ℕ), (t < date i) ⟶ ¬ change t
```

**Back-translation**

If any transition requires every material condition to have matured, then for every condition the transition is excluded at every time before its maturity date.

**Scope of the reconstruction**

A date represents availability from then onward. How conditions develop within the old society lies outside this timing constraint.

[Lean 4 · material_bound](../../corpus/chapters/Marx.lean#L499)

```lean
theorem material_bound {I : Type} (date : I → Nat) (change : Nat → Prop)
    (requiresReady : ∀ t, change t → Ready date t)
    (i : I) (t : Nat) (early : t < date i) : ¬ change t
```

## MRX-042

**Readiness alone supplies no deadline**

Karl Marx · Zur Kritik der politischen Ökonomie · [Vorwort (1859), MEW 13, p. 9](<https://e-und-p.org/mlwerke.de/me/me13/me13_007.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-042) · [本章](../../corpus/systems/Marx.md)

The sentence about replacement supplies a necessary condition. Arbitrarily late replacement tests a proposed deadline. Marx's further claim about tasks arising as their solution becomes possible needs a separate premise.

> neue höhere Produktionsverhältnisse treten nie an die Stelle, bevor

*Countermodel*

Ready all prerequisites present · lag arbitrary observation horizon · change eventual transition

**Formal logic**

```text
∀ (lag : ℕ), ∃ date : Unit ⟶ ℕ, ∃ change : ℕ ⟶ Prop, Ready date 0 ∧ (∀ t, change t ⟶
Ready date t) ∧ (∃ t, change t) ∧ (∀ t, t ≤ lag ⟶ ¬ change t)
```

**Back-translation**

For every finite delay there is a one-condition example ready at time zero in which every transition requires readiness and a transition occurs, yet none occurs through the specified delay.

**Scope of the reconstruction**

Delayed change is a test of the logical force of a prerequisite. It adds eventual occurrence for the example and gives no historical timetable.

[Lean 4 · no_deadline](../../corpus/chapters/Marx.lean#L504)

```lean
theorem no_deadline (lag : Nat) :
    ∃ date : Unit → Nat, ∃ change : Nat → Prop, Ready date 0 ∧
      (∀ t, change t → Ready date t) ∧ (∃ t, change t) ∧
      (∀ t, t ≤ lag → ¬ change t)
```

## MRX-043

**Transferred value limits the fall in unit value**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 335–336](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-043) · [本章](../../corpus/systems/Marx.md)

The example separates the value transferred to each piece from living labour added. Only the latter halves when output doubles in the same time.

> Der Wert der in jedem Stück vernutzten Produktionsmittel

*Conditional inference*

q old output · c transferred value per piece · u, v newly added value per piece at the ordinary valuation

Uses [MRX-002](#mrx-002)

Used by [MRX-046](#mrx-046)

**Formal logic**

```text
∀ (q c u v : ℕ), (0 < q) ⟶ (0 < c) ⟶ (q * u = (q * 2) * v) ⟶ (0 < v) ⟶ u = 2 * v ∧ c
+ v < c + u ∧ c + u < 2 * (c + v)
```

**Back-translation**

For positive initial output and transferred value per piece, if doubling output preserves total newly added value and the new addition per piece is positive, the old addition is twice the new one. The new total unit value falls but remains above half the old one.

**Scope of the reconstruction**

The transferred component per piece is held constant. Variations in the value of inputs would change the bound.

[Lean 4 · doubled_output](../../corpus/chapters/Marx.lean#L514)

```lean
theorem doubled_output {q c u v : Nat} (batch : 0 < q) (inputs : 0 < c)
    (labour : q * u = (q * 2) * v) (added : 0 < v) :
    u = 2 * v ∧ c + v < c + u ∧ c + u < 2 * (c + v)
```

## MRX-044

**The individual value and the realized margin**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 335–337](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-044) · [本章](../../corpus/systems/Marx.md)

A producer can sell above individual value while undercutting social value. Realizing the extra margin requires buyers for the larger output at that price.

> an jedem einzelnen Stück immer noch einen Extramehrwert von 1 d.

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

**Back-translation**

Suppose the innovator and the average producer have equal hours and wages. For a positive output, quantity times individual unit value equals the value of inputs used up plus hours worked at the ordinary hourly rate. Quantity times the sale price equals the innovator’s product value. For any nonnegative whole-number margin, the innovator’s surplus equals ordinary surplus plus quantity times the margin exactly when the sale price equals individual unit value plus the margin.

**Scope of the reconstruction**

All output sells at one price. The equation allows a zero margin and does not impose an upper bound at the social value.

[Lean 4 · extra_margin](../../corpus/chapters/Marx.lean#L523)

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

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-045) · [本章](../../corpus/systems/Marx.md)

Marx describes exceptionally productive labour as counting for more value in equal time. At the assumed selling price the innovator replaces the same five-shilling daily wage in seven and a half hours instead of ten.

> Die Arbeit von ausnahmsweiser Produktivkraft wirkt als potenzierte Arbeit

*Conditional inference*

a average day · x innovator · r monetary expression per time unit · n time replacing daily pay

Uses [MRX-019](#mrx-019)

Used by [MRX-046](#mrx-046)

**Formal logic**

```text
∀ (a x : Day), (hours x = hours a) ⟶ (wage x = wage a) ⟶ (surplus a < surplus x) ⟶
a.r < x.r ∧ x.n < a.n
```

**Back-translation**

For any innovator and average producer with the same hours and daily wage, greater surplus for the innovator entails both a higher monetary expression per time unit and a shorter time to replace the wage.

**Scope of the reconstruction**

The inference starts from a realized advantage. The market conditions under which unusually productive labour counts for more are left open.

[Lean 4 · exceptional_labour](../../corpus/chapters/Marx.lean#L542)

```lean
theorem exceptional_labour (a x : Day) (same : hours x = hours a)
    (pay : wage x = wage a) (gain : surplus a < surplus x) :
    a.r < x.r ∧ x.n < a.n
```

## MRX-046

**Twenty-four pieces sold at ten pence each**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 335–337](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-046) · [本章](../../corpus/systems/Marx.md)

At ten pence a piece the sale of twenty-four pieces changes the division of twelve hours. Here fifteen half-hours replace the wage and nine remain.

> 24 Stück, die er zu 10 d. per Stück oder zusammen zu 20 sh. verkauft

*Conditional inference*

a ordinary day · x innovator · v ordinary addition per piece after doubling output · pence and half-hours · n necessary time · s surplus time

Uses [MRX-043](#mrx-043) · [MRX-044](#mrx-044) · [MRX-045](#mrx-045)

Used by [MRX-049](#mrx-049)

**Formal logic**

```text
∀ (a x : Day) (v : ℕ), (24 * v = 12 * 6) ⟶ (a.r = 3) ⟶ (hours a = 24) ⟶ (wage a =
60) ⟶ (hours x = hours a) ⟶ (wage x = wage a) ⟶ (x.c = 24 * 6) ⟶ (24 * 10 = product
x) ⟶ 6 + v < 10 ∧ 10 < 6 + 6 ∧ surplus x = surplus a + 24 ∧ a.r < x.r ∧ x.n < a.n ∧
x.n = 15 ∧ x.s = 9
```

**Back-translation**

Suppose 24 pieces share the ordinary addition of 12 times 6 pence, the ordinary day lasts 24 half-hours at 3 pence each and pays 60 pence, and the innovator keeps hours and pay, transfers 6 pence per piece and sells all 24 at 10 pence. Price then lies between individual and social unit values, surplus rises by 24 pence, valuation per half-hour rises and necessary time falls to 15 half-hours, leaving 9 surplus half-hours.

**Scope of the reconstruction**

The sale at ten pence is stipulated. The time unit is half an hour, so the resulting division is seven and a half hours plus four and a half.

[Lean 4 · ten_pence](../../corpus/chapters/Marx.lean#L558)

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

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-047) · [本章](../../corpus/systems/Marx.md)

Once the method spreads, the exceptional advantage disappears. A change in the general rate now depends on the cost of reproducing labour-power.

> Die allgemeine Rate des Mehrwerts wird also durch den ganzen Prozeß schließlich nur berührt

*Conditional inference*

a, b social averages · r normal monetary expression of labour · wage value of labour-power · ratios by cross products

Uses [MRX-019](#mrx-019) · [MRX-022](#mrx-022)

Used by [MRX-048](#mrx-048)

**Formal logic**

```text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ((surplus a * wage b < surplus b
* wage a ↔ wage b < wage a) ∧ (surplus a < surplus b ↔ wage b < wage a))
```

**Back-translation**

For any equally long days at the same hourly valuation, a higher surplus-to-wage ratio is equivalent to a lower wage, and a larger surplus is also equivalent to a lower wage.

**Scope of the reconstruction**

The comparison starts from two social averages. Diffusion of the technique and the disappearance of the exceptional margin enter through the choice of cases.

[Lean 4 · general_rate](../../corpus/chapters/Marx.lean#L582)

```lean
theorem general_rate (a b : Day) (normal : a.r = b.r) (same : hours a = hours b) :
    (surplus a * wage b < surplus b * wage a ↔ wage b < wage a) ∧
    (surplus a < surplus b ↔ wage b < wage a)
```

## MRX-048

**Direct and indirect contributions to subsistence**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 334–335, 337–338](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-048) · [本章](../../corpus/systems/Marx.md)

A cheaper boot affects subsistence only to the extent that boots enter it. The fixed weight also allows an indirect contribution through inputs.

> der Wert eines Stiefels nicht nur durch die Schusterarbeit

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

**Back-translation**

At unchanged hours and hourly valuation, suppose one item becomes cheaper in a basket with fixed quantity and unchanged remaining cost. The surplus rate rises exactly when that quantity is positive, and necessary time falls under exactly the same condition.

**Scope of the reconstruction**

One fixed coefficient represents direct or indirect use. Substitution and changes in other costs are excluded.

[Lean 4 · basket_weight](../../corpus/chapters/Marx.lean#L605)

```lean
theorem basket_weight (a b : Day) (normal : a.r = b.r) (same : hours a = hours b)
    {k u v : Nat} (cost : Basket a b k u v) (cheaper : v < u) :
    (surplus a * wage b < surplus b * wage a ↔ 0 < k) ∧
    (b.n < a.n ↔ 0 < k)
```

## MRX-049

**One initial gain with two possible general rates**

Karl Marx · Das Kapital, Bd. I · [MEW 23, ch. 10, pp. 334–338](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

[逐条核读](../../corpus/notes/entries/22-Marx.md#mrx-049) · [本章](../../corpus/systems/Marx.md)

The initial extra return leaves open how much the commodity enters subsistence. Two bundles illustrate the missing information needed to infer a general change.

> die weder notwendige Lebensmittel liefern noch Produktionsmittel zu ihrer Herstellung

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

**Back-translation**

Four cases can be constructed, each with a working day of 24 half-hours. The baseline and innovator both pay 60 pence. Selling 24 pieces at 10 pence each gives the innovator 24 pence more surplus than the baseline. In two later cases, valuation per half-hour returns to the baseline and 24 pieces are valued at 9 pence each. In both cases the unit value falls from 12 to 9 pence and the rest of the subsistence basket costs as much as before. In one case the basket contains none of the item and wage and surplus stay at baseline. In the other it contains one unit and the surplus rate rises.

**Scope of the reconstruction**

These two constructed baskets share the same initial gain. Their different weights illustrate the further information required about subsistence when the new method spreads.

[Lean 4 · same_innovation](../../corpus/chapters/Marx.lean#L624)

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
