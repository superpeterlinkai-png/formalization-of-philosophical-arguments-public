# Selected reconstructions · C01–C56

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[C01](#c01) · [C02](#c02) · [C03](#c03) · [C04](#c04) · [C05](#c05) · [C06](#c06) · [C07](#c07) · [C08](#c08)

[C09](#c09) · [C10](#c10) · [C11](#c11) · [C12](#c12) · [C13](#c13) · [C14](#c14) · [C15](#c15) · [C16](#c16)

[C17](#c17) · [C18](#c18) · [C19](#c19) · [C20](#c20) · [C21](#c21) · [C22](#c22) · [C23](#c23) · [C24](#c24)

[C25](#c25) · [C26](#c26) · [C27](#c27) · [C28](#c28) · [C29](#c29) · [C30](#c30) · [C31](#c31) · [C32](#c32)

[C33](#c33) · [C34](#c34) · [C35](#c35) · [C36](#c36) · [C37](#c37) · [C38](#c38) · [C39](#c39) · [C40](#c40)

[C41](#c41) · [C42](#c42) · [C43](#c43) · [C44](#c44) · [C45](#c45) · [C46](#c46) · [C47](#c47) · [C48](#c48)

[C49](#c49) · [C50](#c50) · [C51](#c51) · [C52](#c52) · [C53](#c53) · [C54](#c54) · [C55](#c55) · [C56](#c56)

## C01

**How one apperception can accompany every representation**

Kant · Critique of Pure Reason · [A115–117, section III and the note at A117](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

**Formal logic**

```text
∀(R, E, S : 𝒰) (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R →
Prop) . (∀(r : R) . ∃(e : E) . canEnter(r, e)) ⟶ (∃(s : S) . ∀(e : E) . belongs(e,
s)) ⟶ (∀(r : R) (e : E) (s : S) . canEnter(r, e) ⟶ belongs(e, s) ⟶ canOwn(s, r)) ⟶
(∃(s : S) . ∀(r : R) . canOwn(s, r))
```

[Lean 4 · commonApperception](../../corpus/PhilosophyLean/KantCritiques.lean#L3961)

```lean
∀ {R E S : Type} (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R → Prop),
  (∀ (r : R), ∃ e, canEnter r e) →
    (∃ s, ∀ (e : E), belongs e s) →
      (∀ (r : R) (e : E) (s : S), canEnter r e → belongs e s → canOwn s r) → ∃ s, ∀ (r : R), canOwn s r
```

## C02

**A common consciousness and the temporal order of objects**

Kant · Critique of Pure Reason · [A177–178/B220, the principle of the analogies](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

**Formal logic**

```text
Together(recordOfPast) ∧ (∀(K : 𝒰) (order : ℕ → K) . order(0) = order(1) ⟶
¬FormCriterion(order, λ(i : ℕ) . i = 0))
```

[Lean 4 · unitedYetUndetermined](../../corpus/PhilosophyLean/KantCritiques.lean#L7314)

```lean
PhilosophyLean.KantCritiques.KrV.APath1781.Together PhilosophyLean.KantCritiques.KrV.recordOfPast ∧
  ∀ {K : Type} (order : Nat → K),
    order 0 = order 1 → ¬PhilosophyLean.KantCritiques.KrV.APath1781.FormCriterion order fun i => i = 0
```

## C03

**Existence judgments grounded in actual perception**

Kant · Critique of Pure Reason · [A219–226/B266–273, the postulates of empirical thought](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

**Formal logic**

```text
∀(X : 𝒰) (start : X → Prop) (edge : X → X → Prop) . (∀(x : X) . start(x) ⟶
reached(start, edge, x)) ∧ (∀(x, y : X) . reached(start, edge, x) ⟶ edge(x, y) ⟶
reached(start, edge, y)) ∧ (∀(q : X → Prop) . (∀(x : X) . start(x) ⟶ q(x)) ⟶ (∀(x, y
: X) . q(x) ⟶ edge(x, y) ⟶ q(y)) ⟶ (∀(x : X) . reached(start, edge, x) ⟶ q(x)))
```

[Lean 4 · leastExtension](../../corpus/PhilosophyLean/KantCritiques.lean#L9582)

```lean
∀ {X : Type} (start : X → Prop) (edge : X → X → Prop),
  (∀ (x : X), start x → PhilosophyLean.KantCritiques.KrV.CriticalUse.reached start edge x) ∧
    (∀ (x y : X),
        PhilosophyLean.KantCritiques.KrV.CriticalUse.reached start edge x →
          edge x y → PhilosophyLean.KantCritiques.KrV.CriticalUse.reached start edge y) ∧
      ∀ (q : X → Prop),
        (∀ (x : X), start x → q x) →
          (∀ (x y : X), q x → edge x y → q y) → ∀ (x : X), PhilosophyLean.KantCritiques.KrV.CriticalUse.reached start edge x → q x
```

## C04

**Judging existence before perceiving the object**

Kant · Critique of Pure Reason · [A225–226/B272–273, prior to perception and prior to experience](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

**Formal logic**

```text
∀(X : 𝒰) (s : Sensibility(X)) (p : Perception(s)) (edge : X → X → Prop) . (∀(y, x :
X) . path(p, y, x) ↔ (∃(n : ℕ) . Steps(edge, y, n, x))) ⟶ (∀(x : X) . Actual(p, x) ↔
reached(perceived(p), edge, x))
```

[Lean 4 · meetActual](../../corpus/PhilosophyLean/KantCritiques.lean#L9597)

```lean
∀ {X : Type} {s : PhilosophyLean.KantCritiques.KrV.Sensibility X} (p : PhilosophyLean.KantCritiques.KrV.Perception s)
  (edge : X → X → Prop),
  (∀ (y x : X), p.path y x ↔ ∃ n, PhilosophyLean.KantCritiques.KrV.Steps edge y n x) →
    ∀ (x : X),
      PhilosophyLean.KantCritiques.KrV.Actual p x ↔ PhilosophyLean.KantCritiques.KrV.CriticalUse.reached p.perceived edge x
```

## C05

**How an odorless object defeats both judgments**

Kant · Critique of Pure Reason · [A503/B531, the example of smell](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

**Formal logic**

```text
∀(D, P : Prop) . ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
```

[Lean 4 · neither](../../corpus/PhilosophyLean/KantCritiques.lean#L10550)

```lean
∀ (D P : Prop), ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
```

## C06

**What finitude and infinity both presuppose**

Kant · Critique of Pure Reason · [A504–506/B532–534, the magnitude of the world](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

**Formal logic**

```text
∀(whole, infinite, finite, split : Prop) . (infinite ↔ whole ∧ split) ⟶ (finite ↔
whole ∧ ¬split) ⟶ (¬infinite ∧ ¬finite ↔ ¬whole)
```

[Lean 4 · magnitude](../../corpus/PhilosophyLean/KantCritiques.lean#L10571)

```lean
∀ (whole infinite finite split : Prop), (infinite ↔ whole ∧ split) → (finite ↔ whole ∧ ¬split) → (¬infinite ∧ ¬finite ↔ ¬whole)
```

## C07

**Freedom as the ground of being of the moral law**

Kant · Critique of Practical Reason · [Preface, pp. 4–5 n. See also §5, pp. 51–52.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

**Formal logic**

```text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ ¬Free(c) ⟶
¬Universal(valid(rule(c)))
```

[Lean 4 · ratioEssendi](../../corpus/PhilosophyLean/KantCritiques.lean#L1641)

```lean
∀ {A I X : Type} (c : PhilosophyLean.KantCritiques.KpV.Preface.Account A I X),
  PhilosophyLean.KantCritiques.KpV.Preface.RationalForm c →
    ¬PhilosophyLean.KantCritiques.KpV.Preface.Free c → ¬PhilosophyLean.KantCritiques.KpV.Universal c.rule.valid
```

## C08

**The moral law as the ground of our knowledge of freedom**

Kant · Critique of Practical Reason · [Preface, pp. 4–5 and note. See §6 n., pp. 52–54, and §7 n., p. 56.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

**Formal logic**

```text
∀(A, I, X, W : 𝒰) (c : W → Account(A, I, X)) (allowed : W → Prop) . (∀(w : W) .
allowed(w) ⟶ RationalForm(c(w))) ⟶ (∃(w : W) . allowed(w) ∧
Universal(valid(rule(c(w))))) ⟶ (∃(w : W) . allowed(w) ∧ ¬Free(c(w))) ⟶ (∃(w : W) .
allowed(w) ∧ Free(c(w))) ∧ ¬Warrant(c, allowed) ∧ Warrant(c, WithLaw(c, allowed))
```

[Lean 4 · ratioCognoscendi](../../corpus/PhilosophyLean/KantCritiques.lean#L1654)

```lean
∀ {A I X W : Type} (c : W → PhilosophyLean.KantCritiques.KpV.Preface.Account A I X) (allowed : W → Prop),
  (∀ (w : W), allowed w → PhilosophyLean.KantCritiques.KpV.Preface.RationalForm (c w)) →
    (∃ w, allowed w ∧ PhilosophyLean.KantCritiques.KpV.Universal (c w).rule.valid) →
      (∃ w, allowed w ∧ ¬PhilosophyLean.KantCritiques.KpV.Preface.Free (c w)) →
        (∃ w, allowed w ∧ PhilosophyLean.KantCritiques.KpV.Preface.Free (c w)) ∧
          ¬PhilosophyLean.KantCritiques.KpV.Preface.Warrant c allowed ∧
            PhilosophyLean.KantCritiques.KpV.Preface.Warrant c (PhilosophyLean.KantCritiques.KpV.Preface.WithLaw c allowed)
```

## C09

**The same natural antecedents, different grounds of legislation**

Kant · Critique of Practical Reason · [Comparison for the note on p. 5. See also pp. 9–10.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

**Formal logic**

```text
[c : 𝔹 → Account(𝟙, 𝔹, Ground) ≔ λ(b : 𝔹) . casesOfWill(b, ⊥)] (∀(x : Ground) .
antecedent(c(true), x) ↔ antecedent(c(false), x)) ∧ (∃(w : 𝔹) . Free(c(w))) ∧
¬Warrant(c, λ(x : 𝔹) . ⊤) ∧ Warrant(c, WithLaw(c, λ(x : 𝔹) . ⊤))
```

[Lean 4 · sameHistory](../../corpus/PhilosophyLean/KantCritiques.lean#L1698)

```lean
let c := fun b => PhilosophyLean.KantCritiques.KpV.Preface.casesOfWill b False;
(∀ (x : PhilosophyLean.KantCritiques.KpV.Ground), (c true).antecedent x ↔ (c false).antecedent x) ∧
  (∃ w, PhilosophyLean.KantCritiques.KpV.Preface.Free (c w)) ∧
    (¬PhilosophyLean.KantCritiques.KpV.Preface.Warrant c fun x => True) ∧
      PhilosophyLean.KantCritiques.KpV.Preface.Warrant c (PhilosophyLean.KantCritiques.KpV.Preface.WithLaw c fun x => True)
```

## C10

**The demand for assent and the demonstrability of beauty**

Kant · Critique of the Power of Judgment · [§§55–57, pp. 228–234, especially pp. 231–234](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

**Formal logic**

```text
∀(X, A, C : 𝒰) (t : Taste(A, X, C)) (a : A) (x : X) . Common(t) ⟶ Pure(t, a, x) ⟶
(actual(t, a, x, false) ⟶ Accounted(t, a, x)) ⟶ (∀(G : 𝒰) (grounds, determinate : G
→ Prop) . (Exemplary(t, x) ⟶ (∃(g : G) . grounds(g))) ⟶ (∀(g : G) . grounds(g) ⟶
determinate(g) ⟶ concept(t, a, x)) ⟶ (∃(g : G) . grounds(g) ∧ ¬determinate(g)) ∧
¬(∃(g : G) . grounds(g) ∧ determinate(g)))
```

[Lean 4 · antinomyOfTaste](../../corpus/PhilosophyLean/KantCritiques.lean#L1196)

```lean
∀ {X A C : Type} {t : PhilosophyLean.KantCritiques.KU.Taste A X C} {a : A} {x : X},
  PhilosophyLean.KantCritiques.KU.Common t →
    PhilosophyLean.KantCritiques.KU.Pure t a x →
      (t.actual a x false → PhilosophyLean.KantCritiques.KU.Accounted t a x) →
        ∀ {G : Type} (grounds determinate : G → Prop),
          (PhilosophyLean.KantCritiques.KU.Exemplary t x → ∃ g, grounds g) →
            (∀ (g : G), grounds g → determinate g → t.concept a x) →
              (∃ g, grounds g ∧ ¬determinate g) ∧ ¬∃ g, grounds g ∧ determinate g
```

## C11

**From an undetermined ground to an indeterminable one**

Kant · Critique of the Power of Judgment · [§57, pp. 232–234, why an obscure concept of perfection will not suffice](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

**Formal logic**

```text
∀(G, X, A, C, W : 𝒰) (t : Taste(A, X, C)) (a : A) (x : X) . Common(t) ⟶ Pure(t, a,
x) ⟶ (actual(t, a, x, false) ⟶ Accounted(t, a, x)) ⟶ (∀(grounds, canSpecify : G →
Prop) (clarifies : G → W → Prop) . (Exemplary(t, x) ⟶ (∃(g : G) . grounds(g))) ⟶
(∀(g : G) . canSpecify(g) ⟶ (∃(w : W) . clarifies(g, w))) ⟶ (∀(g : G) (w : W) .
grounds(g) ⟶ clarifies(g, w) ⟶ concept(t, a, x)) ⟶ (∃(g : G) . grounds(g) ∧
¬canSpecify(g)) ∧ ¬(∃(g : G) (w : W) . grounds(g) ∧ clarifies(g, w)))
```

[Lean 4 · indeterminable](../../corpus/PhilosophyLean/KantCritiques.lean#L9247)

```lean
∀ {G X A C W : Type} {t : PhilosophyLean.KantCritiques.KU.Taste A X C} {a : A} {x : X},
  PhilosophyLean.KantCritiques.KU.Common t →
    PhilosophyLean.KantCritiques.KU.Pure t a x →
      (t.actual a x false → PhilosophyLean.KantCritiques.KU.Accounted t a x) →
        ∀ (grounds canSpecify : G → Prop) (clarifies : G → W → Prop),
          (PhilosophyLean.KantCritiques.KU.Exemplary t x → ∃ g, grounds g) →
            (∀ (g : G), canSpecify g → ∃ w, clarifies g w) →
              (∀ (g : G) (w : W), grounds g → clarifies g w → t.concept a x) →
                (∃ g, grounds g ∧ ¬canSpecify g) ∧ ¬∃ g w, grounds g ∧ clarifies g w
```

## C12

**Resolving the antinomy and identifying its ground**

Kant · Critique of the Power of Judgment · [§57, pp. 233–236, resolving the conflict and identifying its ground](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

**Formal logic**

```text
∃(grounds : 𝔹 → Option(𝔹) → Prop) (canSpecify : Option(𝔹) → Prop) . (∀(w : 𝔹) . (∃(g
: Option(𝔹)) . grounds(w, g)) ∧ ¬(∃(g : Option(𝔹)) . grounds(w, g) ∧ canSpecify(g)))
∧ (∃(g : Option(𝔹)) . canSpecify(g)) ∧ ¬(∃(g : Option(𝔹)) . ∀(w : 𝔹) . grounds(w,
g))
```

[Lean 4 · resolutionWithoutIdentification](../../corpus/PhilosophyLean/KantCritiques.lean#L9273)

```lean
∃ grounds canSpecify,
  (∀ (w : Bool), (∃ g, grounds w g) ∧ ¬∃ g, grounds w g ∧ canSpecify g) ∧ (∃ g, canSpecify g) ∧ ¬∃ g, ∀ (w : Bool), grounds w g
```

## C13

**Where mutual recognition lies within recognition**

Hegel · Phenomenology of Spirit · [IV.A, GW 9, 109–114](<https://hegel.idealismedition.com/text.html?work=gw-9>)

**Formal logic**

```text
∀(A : 𝒰) (r, d : A → A → Prop) . (∀(a, b : A) . d(a, b) ⟶ r(a, b)) ⟶ (∀(a, b : A) .
d(a, b) ⟶ d(b, a)) ⟶ (∀(a, b : A) . d(a, b) ⟶ Mutual(r, a, b))
```

[Lean 4 · mutual_maximal](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L260)

```lean
∀ {A : Type} {r d : A → A → Prop},
  (∀ (a b : A), d a b → r a b) → (∀ (a b : A), d a b → d b a) → ∀ (a b : A), d a b → PhilosophyLean.Spirit.Mutual r a b
```

## C14

**The roles in one-sided recognition**

Hegel · Phenomenology of Spirit · [IV.A, GW 9, 110–114](<https://hegel.idealismedition.com/text.html?work=gw-9>)

**Formal logic**

```text
∀(A : 𝒰) (r : A → A → Prop) (a, b : A) . r(a, b) ⟶ ¬r(b, a) ⟶ ¬Mutual(r, a, b) ∧
¬Expresses(UnorderedView, λ(q : A × A) . r(π₁(q), π₂(q)))
```

[Lean 4 · one_sided](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L268)

```lean
∀ {A : Type} {r : A → A → Prop} {a b : A},
  r a b →
    ¬r b a →
      ¬PhilosophyLean.Spirit.Mutual r a b ∧
        ¬PhilosophyLean.Spirit.Expresses PhilosophyLean.Spirit.UnorderedView fun q => r q.fst q.snd
```

## C15

**How a struggle to the death defeats recognition**

Hegel · Phenomenology of Spirit · [IV.A, GW 9, 112](<https://hegel.idealismedition.com/text.html?work=gw-9>)

**Formal logic**

```text
∀(A : 𝒰) (alive : A → Prop) (r : A → A → Prop) . (∀(a, b : A) . r(a, b) ⟶ alive(a))
⟶ (∀(a, b : A) . ¬alive(b) ⟶ ¬Mutual(r, a, b))
```

[Lean 4 · death_breaks_recognition](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L275)

```lean
∀ {A : Type} {alive : A → Prop} {r : A → A → Prop},
  (∀ (a b : A), r a b → alive a) → ∀ {a b : A}, ¬alive b → ¬PhilosophyLean.Spirit.Mutual r a b
```

## C16

**When one return entails all three**

Hegel · Encyclopedia of the Philosophical Sciences · [§§574–577, the three middle terms](<https://hegel.idealismedition.com/text.html?work=gw-20>)

**Formal logic**

```text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . ThreeInferences(f, g, h) ↔
Returns(f, g, h) ∧ Onto(f) ∧ Onto(g)
```

[Lean 4 · circleCriterion](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1251)

```lean
∀ {A B C : Type} (f : A → B) (g : B → C) (h : C → A),
  PhilosophyLean.HegelEncyclopedia.ThreeInferences f g h ↔
    PhilosophyLean.HegelEncyclopedia.Returns f g h ∧
      PhilosophyLean.HegelEncyclopedia.Onto f ∧ PhilosophyLean.HegelEncyclopedia.Onto g
```

## C17

**A complete circuit can miss a determination of Nature**

Hegel · Encyclopedia of the Philosophical Sciences · [§§15, 189, 574–577, testing the circle](<https://hegel.idealismedition.com/text.html?work=gw-20>)

**Formal logic**

```text
∃(f : 𝟙 → 𝔹) (g : 𝔹 → 𝟙) (h : 𝟙 → 𝟙) . Returns(f, g, h) ∧ ¬ThreeInferences(f, g, h)
```

[Lean 4 · oneReturnIsInsufficient](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1262)

```lean
∃ f g h, PhilosophyLean.HegelEncyclopedia.Returns f g h ∧ ¬PhilosophyLean.HegelEncyclopedia.ThreeInferences f g h
```

## C18

**What pointwise return requires of each transition**

Hegel · Encyclopedia of the Philosophical Sciences · [§§15, 574–577, conditions on the content of the system](<https://hegel.idealismedition.com/text.html?work=gw-20>)

**Formal logic**

```text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . ThreeInferences(f, g, h) ⟶
(Onto(f) ∧ (∀(x, y : A) . f(x) = f(y) ⟶ x = y)) ∧ (Onto(g) ∧ (∀(x, y : B) . g(x) =
g(y) ⟶ x = y)) ∧ Onto(h) ∧ (∀(x, y : C) . h(x) = h(y) ⟶ x = y)
```

[Lean 4 · allLegsFaithful](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1270)

```lean
∀ {A B C : Type} {f : A → B} {g : B → C} {h : C → A},
  PhilosophyLean.HegelEncyclopedia.ThreeInferences f g h →
    (PhilosophyLean.HegelEncyclopedia.Onto f ∧ ∀ (x y : A), f x = f y → x = y) ∧
      (PhilosophyLean.HegelEncyclopedia.Onto g ∧ ∀ (x y : B), g x = g y → x = y) ∧
        PhilosophyLean.HegelEncyclopedia.Onto h ∧ ∀ (x y : C), h x = h y → x = y
```

## C19

**When additional work increases the surplus**

Hegel · Elements of the Philosophy of Right · [§245, first printing, p. 233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

**Formal logic**

```text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(extra, absorbed : ℕ) . output ∸ demand
< (output + extra) ∸ (demand + absorbed) ↔ absorbed < extra)
```

[Lean 4 · excess_grows](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L5475)

```lean
∀ {output demand : Nat},
  demand ≤ output → ∀ (extra absorbed : Nat), output - demand < output + extra - (demand + absorbed) ↔ absorbed < extra
```

## C20

**How far transfers and work can cover a shortfall**

Hegel · Elements of the Philosophy of Right · [§245, first printing, pp. 232–233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

**Formal logic**

```text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(gap, absorbed, cap : ℕ) . (∃(gift,
earned : ℕ) . Plan(gap, output, demand, absorbed, cap, gift, earned)) ↔ gap ∸
absorbed ≤ cap)
```

[Lean 4 · relief_condition](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L5486)

```lean
∀ {output demand : Nat},
  demand ≤ output →
    ∀ (gap absorbed cap : Nat),
      (∃ gift earned, PhilosophyLean.RightDevelopment.PublicCare.Plan gap output demand absorbed cap gift earned) ↔
        gap - absorbed ≤ cap
```

## C21

**Two outcomes when work is the only remedy**

Hegel · Elements of the Philosophy of Right · [§245 and remark, first printing, p. 233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

**Formal logic**

```text
∀(output, demand, gap : ℕ) . demand ≤ output ⟶ 0 < gap ⟶ ¬(∃(gift, earned : ℕ) .
Plan(gap, output, demand, 0, 0, gift, earned)) ∧ (∃(earned : ℕ) . Plan(gap, output,
demand, gap, 0, 0, earned))
```

[Lean 4 · work_alone](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L5499)

```lean
∀ {output demand gap : Nat},
  demand ≤ output →
    0 < gap →
      (¬∃ gift earned, PhilosophyLean.RightDevelopment.PublicCare.Plan gap output demand 0 0 gift earned) ∧
        ∃ earned, PhilosophyLean.RightDevelopment.PublicCare.Plan gap output demand gap 0 0 earned
```

## C22

**Why an absolute beginning cannot already be determinate**

Hegel · Science of Logic · [GW 11, 33, 36–38, the argument from the absolute beginning](<https://hegel.idealismedition.com/text.html?work=gw-11>)

**Formal logic**

```text
∀(F : 𝒰) (p : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ EmptyContent(p)
```

[Lean 4 · unmediatedBeginning](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L92)

```lean
∀ {F : Type} {p : F → Prop} (a : PhilosophyLean.HegelLogic.Analysis p),
  PhilosophyLean.HegelLogic.Unmediated a → PhilosophyLean.HegelLogic.EmptyContent p
```

## C23

**How pure being and pure nothing agree in content**

Hegel · Science of Logic · [GW 11, 33, 43–45, from the absolute beginning to sameness of content](<https://hegel.idealismedition.com/text.html?work=gw-11>)

**Formal logic**

```text
∀(F : 𝒰) (being, nothing : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶
EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(nothing, being)
```

[Lean 4 · fromOpeningToSameness](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L124)

```lean
∀ {F : Type} {being nothing : F → Prop} (a : PhilosophyLean.HegelLogic.Analysis being),
  PhilosophyLean.HegelLogic.Unmediated a →
    PhilosophyLean.HegelLogic.EmptyContent nothing →
      PhilosophyLean.HegelLogic.SameContent being nothing ∧ ¬PhilosophyLean.HegelLogic.Difference nothing being
```

## C24

**Why sameness of content leaves transition open**

Hegel · Science of Logic · [GW 11, 44–45, sameness of content and transition](<https://hegel.idealismedition.com/text.html?work=gw-11>)

**Formal logic**

```text
∃(v : Pole → 𝔹 → Prop) . SameContent(v(being), v(nothing)) ∧ (∃(r, s : Pole → Pole →
Prop) . BothWays(r) ∧ ¬BothWays(s))
```

[Lean 4 · transitionUnderdetermined](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L153)

```lean
∃ v,
  PhilosophyLean.HegelLogic.SameContent (v PhilosophyLean.HegelLogic.Pole.being) (v PhilosophyLean.HegelLogic.Pole.nothing) ∧
    ∃ r s, PhilosophyLean.HegelLogic.BothWays r ∧ ¬PhilosophyLean.HegelLogic.BothWays s
```

## C25

**Marks that distinguish zero from one**

Frege · The Foundations of Arithmetic · [§88, pp. 100–101, especially p. 100 n. ** (Gutenberg n. 103). Compare §§74–78](<https://www.gutenberg.org/ebooks/48312>)

**Formal logic**

```text
∀(A, I : 𝒰[u]) (C : Counting(A, A)) (test : I → A → Prop) . (∀(i : I) . test(i,
zero(C)) ↔ test(i, one(C))) ⟶ ¬(∃(m : Marks(I)) . ∀(x : A) . satisfies(test, x, m) ↔
(∃(d : A) . Next(C, d, x)))
```

[Lean 4 · newBoundary](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L4322)

```lean
∀ {A I : Type u} (C : PhilosophyLean.Frege.Book.Counting A A) (test : I → A → Prop),
  (∀ (i : I), test i C.zero ↔ test i (PhilosophyLean.Frege.Book.one C)) →
    ¬∃ m, ∀ (x : A), PhilosophyLean.Frege.Book.Series.satisfies test x m ↔ ∃ d, C.Next d x
```

## C26

**Two functions with the same range can differ in continuity**

Frege · The Foundations of Arithmetic · [§88, p. 100. Modern neighbourhood model of the continuity example](<https://www.gutenberg.org/ebooks/48312>)

**Formal logic**

```text
(∀(m : Marks(𝔹)) . satisfies(hits, π₁, m) ↔ satisfies(hits, π₂, m)) ∧ atPoint(near,
disc, π₁, ⟨false, false⟩) ∧ ¬atPoint(near, disc, π₂, ⟨false, false⟩)
```

[Lean 4 · richerTest](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L11934)

```lean
(∀ (m : PhilosophyLean.Frege.Book.Series.Marks Bool),
    PhilosophyLean.Frege.Book.Series.satisfies PhilosophyLean.Frege.Book.Neighbourhood.hits Prod.fst m ↔
      PhilosophyLean.Frege.Book.Series.satisfies PhilosophyLean.Frege.Book.Neighbourhood.hits Prod.snd m) ∧
  PhilosophyLean.Frege.Book.Neighbourhood.atPoint PhilosophyLean.Frege.Book.Neighbourhood.near
      PhilosophyLean.Frege.Book.Neighbourhood.disc Prod.fst (false, false) ∧
    ¬PhilosophyLean.Frege.Book.Neighbourhood.atPoint PhilosophyLean.Frege.Book.Neighbourhood.near
        PhilosophyLean.Frege.Book.Neighbourhood.disc Prod.snd (false, false)
```

## C27

**Composing two judgments of continuity**

Frege · The Foundations of Arithmetic · [§§88–90, pp. 100–103. Modern composition test](<https://www.gutenberg.org/ebooks/48312>)

**Formal logic**

```text
∀(X, Y, Z : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (W : Z → (Z →
Prop) → Prop) (f : X → Y) (g : Y → Z) (x : X) . atPoint(U, V, f, x) ⟶ atPoint(V, W,
g, f(x)) ⟶ atPoint(U, W, λ(a : X) . g(f(a)), x)
```

[Lean 4 · composite](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L11918)

```lean
∀ {X Y Z : Type} (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (W : Z → (Z → Prop) → Prop) (f : X → Y) (g : Y → Z)
  (x : X),
  PhilosophyLean.Frege.Book.Neighbourhood.atPoint U V f x →
    PhilosophyLean.Frege.Book.Neighbourhood.atPoint V W g (f x) →
      PhilosophyLean.Frege.Book.Neighbourhood.atPoint U W (fun a => g (f a)) x
```

## C28

**When a preimage is itself a neighborhood**

Frege · The Foundations of Arithmetic · [§§88, 90, pp. 100–103. Inverse images in the modern reconstruction](<https://www.gutenberg.org/ebooks/48312>)

**Formal logic**

```text
∀(X, Y : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (f : X → Y) (x :
X) . (∀(s, t : X → Prop) . U(x, s) ⟶ (∀(a : X) . s(a) ⟶ t(a)) ⟶ U(x, t)) ⟶
(atPoint(U, V, f, x) ↔ (∀(t : Y → Prop) . V(f(x), t) ⟶ U(x, λ(a : X) . t(f(a)))))
```

[Lean 4 · inverseImage](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L11948)

```lean
∀ {X Y : Type} (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (f : X → Y) (x : X),
  (∀ (s t : X → Prop), U x s → (∀ (a : X), s a → t a) → U x t) →
    (PhilosophyLean.Frege.Book.Neighbourhood.atPoint U V f x ↔ ∀ (t : Y → Prop), V (f x) t → U x fun a => t (f a))
```

## C29

**Singleton neighborhoods separate the two formulations**

Frege · The Foundations of Arithmetic · [§90, pp. 102–103. Modern test of an omitted closure condition](<https://www.gutenberg.org/ebooks/48312>)

**Formal logic**

```text
∃(U : 𝔹 → (𝔹 → Prop) → Prop) . atPoint(U, disc, id, false) ∧ ¬(∀(t : 𝔹 → Prop) .
disc(false, t) ⟶ U(false, λ(a : 𝔹) . t(id(a))))
```

[Lean 4 · expansionLimit](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L11958)

```lean
∃ U,
  PhilosophyLean.Frege.Book.Neighbourhood.atPoint U PhilosophyLean.Frege.Book.Neighbourhood.disc id false ∧
    ¬∀ (t : Bool → Prop), PhilosophyLean.Frege.Book.Neighbourhood.disc false t → U false fun a => t (id a)
```

## C30

**Four connectives expressed through incompatibility**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, p. 147, incompatibility](<https://www.gutenberg.org/ebooks/41654>)

**Formal logic**

```text
∀(p, q : Prop) . (incompatible(p, p) ↔ ¬p) ∧ (incompatible(incompatible(p, p),
incompatible(q, q)) ↔ p ∨ q) ∧ (incompatible(p, incompatible(q, q)) ↔ p ⟶ q) ∧
(incompatible(incompatible(p, q), incompatible(p, q)) ↔ p ∧ q)
```

[Lean 4 · incompatibilityBasis](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L1080)

```lean
∀ (p q : Prop),
  (PhilosophyLean.Russell.Book.incompatible p p ↔ ¬p) ∧
    (PhilosophyLean.Russell.Book.incompatible (PhilosophyLean.Russell.Book.incompatible p p)
          (PhilosophyLean.Russell.Book.incompatible q q) ↔
        p ∨ q) ∧
      (PhilosophyLean.Russell.Book.incompatible p (PhilosophyLean.Russell.Book.incompatible q q) ↔ p → q) ∧
        (PhilosophyLean.Russell.Book.incompatible (PhilosophyLean.Russell.Book.incompatible p q)
            (PhilosophyLean.Russell.Book.incompatible p q) ↔
          p ∧ q)
```

## C31

**How the fourth principle exchanges disjuncts**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, p. 148, principle (4)](<https://www.gutenberg.org/ebooks/41654>)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(p ∨ q ∨ r, q ∨ p ∨ r)
```

[Lean 4 · fourth](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12037)

```lean
∀ (p q r : Prop), PhilosophyLean.Russell.Book.implies (p ∨ q ∨ r) (q ∨ p ∨ r)
```

## C32

**How the fifth principle preserves a common disjunct**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, p. 149, principle (5)](<https://www.gutenberg.org/ebooks/41654>)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(implies(q, r), implies(p ∨ q, p ∨ r))
```

[Lean 4 · fifth](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12043)

```lean
∀ (p q r : Prop),
  PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies q r)
    (PhilosophyLean.Russell.Book.implies (p ∨ q) (p ∨ r))
```

## C33

**Transitivity from the fifth and fourth principles**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, pp. 149–150](<https://www.gutenberg.org/ebooks/41654>)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(implies(p, q), implies(implies(q, r), implies(p, r)))
```

[Lean 4 · ordered_chain](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12048)

```lean
∀ (p q r : Prop),
  PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies p q)
    (PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies q r) (PhilosophyLean.Russell.Book.implies p r))
```

## C34

**A shorter proof when both implications are given**

Russell · Introduction to Mathematical Philosophy · [Compare chapter XIV, pp. 149–150](<https://www.gutenberg.org/ebooks/41654>)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(p, q) ⟶ implies(q, r) ⟶ implies(p, r)
```

[Lean 4 · implicationChain](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L1099)

```lean
∀ {p q r : Prop},
  PhilosophyLean.Russell.Book.implies p q → PhilosophyLean.Russell.Book.implies q r → PhilosophyLean.Russell.Book.implies p r
```

## C35

**When a sign lets us recover a content**

Wittgenstein · Tractatus Logico-Philosophicus · [4.01–4.0141, German PDF 110–111, English PDF 41–42](<https://www.gutenberg.org/ebooks/5740>)

**Formal logic**

```text
∀(S, A, B : 𝒰) (e : S → A) (m : S → B) . recoverable(e, m) ↔ (∀(s, t : S) . e(s) =
e(t) ⟶ m(s) = m(t))
```

[Lean 4 · usableRule](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9598)

```lean
∀ {S A B : Type} (e : S → A) (m : S → B), PhilosophyLean.TractatusProjection.recoverable e m ↔ ∀ (s t : S), e s = e t → m s = m t
```

## C36

**Recovering a score from a record and a record from a score**

Wittgenstein · Tractatus Logico-Philosophicus · [4.0141, the record, the symphony and the score](<https://www.gutenberg.org/ebooks/5740>)

**Formal logic**

```text
∀(S, A, B, C : 𝒰) (disc : S → A) (score : S → B) (music : S → C) . recoverable(disc,
music) ⟶ recoverable(score, music) ⟶ (recoverable(disc, score) ∧ recoverable(score,
disc) ↔ (∀(x, y : S) . music(x) = music(y) ⟶ (disc(x) = disc(y) ↔ score(x) =
score(y))))
```

[Lean 4 · discAndScore](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9612)

```lean
∀ {S A B C : Type} (disc : S → A) (score : S → B) (music : S → C),
  PhilosophyLean.TractatusProjection.recoverable disc music →
    PhilosophyLean.TractatusProjection.recoverable score music →
      (PhilosophyLean.TractatusProjection.recoverable disc score ∧ PhilosophyLean.TractatusProjection.recoverable score disc ↔
        ∀ (x y : S), music x = music y → (disc x = disc y ↔ score x = score y))
```

## C37

**Recognizing the music without recovering the score**

Wittgenstein · Tractatus Logico-Philosophicus · [4.0141–4.016, the meaning of recovery](<https://www.gutenberg.org/ebooks/5740>)

**Formal logic**

```text
[disc : 𝔹 × 𝔹 → 𝔹 ≔ λ(p : 𝔹 × 𝔹) . π₁(p)] recoverable(disc, π₁) ∧ recoverable(id,
(π₁ : 𝔹 × 𝔹 → 𝔹)) ∧ ¬recoverable(disc, id)
```

[Lean 4 · oneWorkTwoSpellings](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9621)

```lean
let disc := fun p => p.fst;
PhilosophyLean.TractatusProjection.recoverable disc Prod.fst ∧
  PhilosophyLean.TractatusProjection.recoverable id Prod.fst ∧ ¬PhilosophyLean.TractatusProjection.recoverable disc id
```

## C38

**The direction of inference and the possibilities excluded**

Wittgenstein · Tractatus Logico-Philosophicus · [5–5.122](<https://www.gutenberg.org/ebooks/5740>)

**Formal logic**

```text
∀(A : 𝒰) (q, p : Formula(A)) . Consequence(q ∷ [], p) ↔ ContentPart(p, q)
```

[Lean 4 · senseInclusion](../../corpus/PhilosophyLean/LanguageConstruction.lean#L125)

```lean
∀ {A : Type} (q p : PhilosophyLean.Wittgenstein.Formula A),
  PhilosophyLean.Wittgenstein.Consequence [q] p ↔ PhilosophyLean.Tractatus.ContentPart p q
```

## C39

**When a single bipolar proposition can assert both claims**

Wittgenstein · Tractatus Logico-Philosophicus · [5.11–5.1241, English PDF 58–59, German PDF 127–128](<https://www.gutenberg.org/ebooks/5740>)

**Formal logic**

```text
∀(A : 𝒰) (p, q : Formula(A)) . Bipolar(p) ⟶ ((∃(r : Formula(A)) . Bipolar(r) ∧
Consequence(r ∷ [], p) ∧ Consequence(r ∷ [], q)) ↔ (∃(w : A → 𝔹) . Ground(p, w) ∧
Ground(q, w)))
```

[Lean 4 · commonAssertion](../../corpus/PhilosophyLean/LanguageConstruction.lean#L1954)

```lean
∀ {A : Type} {p q : PhilosophyLean.Wittgenstein.Formula A},
  PhilosophyLean.Tractatus.Bipolar p →
    ((∃ r,
        PhilosophyLean.Tractatus.Bipolar r ∧
          PhilosophyLean.Wittgenstein.Consequence [r] p ∧ PhilosophyLean.Wittgenstein.Consequence [r] q) ↔
      ∃ w, PhilosophyLean.Wittgenstein.Ground p w ∧ PhilosophyLean.Wittgenstein.Ground q w)
```

## C40

**Three, two, and a reported total of four**

Carnap · The Logical Structure of the World · [§181, printed p. 257, the apples](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

**Formal logic**

```text
Reports(3, 2, 4) ∧ ¬(∃(x, y, z : ℕ) . Reports(x, y, z) ∧ z = x + y)
```

[Lean 4 · apple_rule](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9156)

```lean
PhilosophyLean.Aufbau.Boundary.Reports 3 2 4 ∧ ¬∃ x y z, PhilosophyLean.Aufbau.Boundary.Reports x y z ∧ z = x + y
```

## C41

**When two lists of apples give a total of four**

Carnap · The Logical Structure of the World · [§181, printed p. 257, the apples](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

**Formal logic**

```text
∀(shared : ℕ) . shared ≤ 2 ⟶ (3 + 2 = 4 + shared ↔ shared = 1) ∧ ((3 + 2) ∸ shared =
5 ↔ shared = 0)
```

[Lean 4 · apples](../../corpus/PhilosophyLean/LanguageConstruction.lean#L10027)

```lean
∀ (shared : Nat), shared ≤ 2 → (3 + 2 = 4 + shared ↔ shared = 1) ∧ (3 + 2 - shared = 5 ↔ shared = 0)
```

## C42

**The smallest domain generated by shared experience**

Carnap · The Logical Structure of the World · [§181, printed pp. 256–258](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

**Formal logic**

```text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (C : A → Prop) . (∀(p : A) .
seed(p) ⟶ C(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ (∀(q : A) . P(q) ⟶ C(q)) ⟶
C(p)) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ C(p))
```

[Lean 4 · minimal](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9131)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} (C : A → Prop),
  (∀ (p : A), seed p → C p) →
    (∀ (P : A → Prop) (p : A), R P p → (∀ (q : A), P q → C q) → C p) →
      ∀ (p : A), PhilosophyLean.Aufbau.Boundary.InField seed R p → C p
```

## C43

**When a claim based on revelation is open to testing**

Carnap · The Logical Structure of the World · [§181, printed pp. 256–257, revelation](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

**Formal logic**

```text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (p : A) . R(seed, p) ⟶
InField(seed, R, p)
```

[Lean 4 · contact](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9149)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} {p : A}, R seed p → PhilosophyLean.Aufbau.Boundary.InField seed R p
```

## C44

**Two conditions for excluding mystical intuition**

Carnap · The Logical Structure of the World · [§§181–183, printed pp. 256–260, especially pp. 257–258](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

**Formal logic**

```text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (I : A → Prop) . (∀(p : A) .
seed(p) ⟶ ¬I(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ I(p) ⟶ (∃(q : A) . P(q) ∧
I(q))) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ ¬I(p))
```

[Lean 4 · island](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9140)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} (I : A → Prop),
  (∀ (p : A), seed p → ¬I p) →
    (∀ (P : A → Prop) (p : A), R P p → I p → ∃ q, P q ∧ I q) → ∀ (p : A), PhilosophyLean.Aufbau.Boundary.InField seed R p → ¬I p
```

## C45

**A change of taste and the truth of an earlier assertion**

MacFarlane · Assessment Sensitivity: Relative Truth and Its Applications · [§1.4, pp. 21–23](<https://www.johnmacfarlane.net/reltruth.pdf>)

**Formal logic**

```text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(p : Claim(C)) .
tracksAssertion(p, likes) ⟶ tracksRetraction(p, likes) ⟶ ¬fixedExtension(p))
```

[Lean 4 · extension_obstruction](../../corpus/PhilosophyLean/Assessment.lean#L29)

```lean
∀ {C : Type} (likes : C → Prop) {y n : C},
  likes y →
    ¬likes n →
      ∀ (p : PhilosophyLean.Assessment.Claim C),
        PhilosophyLean.Assessment.tracksAssertion p likes →
          PhilosophyLean.Assessment.tracksRetraction p likes → ¬PhilosophyLean.Assessment.fixedExtension p
```

## C46

**Three accounts of truth and retraction**

MacFarlane · Assessment Sensitivity: Relative Truth and Its Applications · [§1.4, pp. 21–23](<https://www.johnmacfarlane.net/reltruth.pdf>)

**Formal logic**

```text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(constant : Prop)
. ¬tracksAssertion(λ(x, x′ : C) . constant, likes)) ∧
(tracksAssertion(personal(likes), likes) ∧ ¬tracksRetraction(personal(likes),
likes)) ∧ tracksAssertion(assessed(likes), likes) ∧
tracksRetraction(assessed(likes), likes) ∧ (∀(u : C) . assessed(likes, u, u) ⟶
likes(u)) ∧ (∀(u, v, a : C) . ¬(assessed(likes, u, a) ∧ ¬assessed(likes, v, a)))
```

[Lean 4 · taste_comparison](../../corpus/PhilosophyLean/Assessment.lean#L39)

```lean
∀ {C : Type} (likes : C → Prop) {y n : C},
  likes y →
    ¬likes n →
      (∀ (constant : Prop), ¬PhilosophyLean.Assessment.tracksAssertion (fun x x => constant) likes) ∧
        (PhilosophyLean.Assessment.tracksAssertion (PhilosophyLean.Assessment.personal likes) likes ∧
            ¬PhilosophyLean.Assessment.tracksRetraction (PhilosophyLean.Assessment.personal likes) likes) ∧
          PhilosophyLean.Assessment.tracksAssertion (PhilosophyLean.Assessment.assessed likes) likes ∧
            PhilosophyLean.Assessment.tracksRetraction (PhilosophyLean.Assessment.assessed likes) likes ∧
              (∀ (u : C), PhilosophyLean.Assessment.assessed likes u u → likes u) ∧
                ∀ (u v a : C), ¬(PhilosophyLean.Assessment.assessed likes u a ∧ ¬PhilosophyLean.Assessment.assessed likes v a)
```

## C47

**Two accounts agree whenever use and assessment coincide**

MacFarlane · Assessment Sensitivity: Relative Truth and Its Applications · [§1.4, pp. 21–23](<https://www.johnmacfarlane.net/reltruth.pdf>)

**Formal logic**

```text
∀(C : 𝒰) (likes : C → Prop) (rest : ℕ → Claim(C)) (q : TasteForm) (u : C) .
interpret(personal(likes), rest, q, u, u) ↔ interpret(assessed(likes), rest, q, u,
u)
```

[Lean 4 · diagonal_fragment](../../corpus/PhilosophyLean/Assessment.lean#L66)

```lean
∀ {C : Type} (likes : C → Prop) (rest : Nat → PhilosophyLean.Assessment.Claim C) (q : PhilosophyLean.Assessment.TasteForm)
  (u : C),
  PhilosophyLean.Assessment.interpret (PhilosophyLean.Assessment.personal likes) rest q u u ↔
    PhilosophyLean.Assessment.interpret (PhilosophyLean.Assessment.assessed likes) rest q u u
```

## C48

**Extending the range of accessible linguistic histories**

Brandom · From Empiricism to Expressivism: Brandom Reads Sellars · [Chapter 7, pp. 243–244, 264 n. 39 and 269](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

**Formal logic**

```text
∀(W, T, R : 𝒰) (A, B : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R)
(s : T) (cat : T → Prop) . (∀(v : W) . A(w, v) ⟶ B(w, v)) ⟶ distributed(virtualAt(A,
actual, w), role, s, cat) ⟶ (distributed(virtualAt(B, actual, w), role, s, cat) ↔
(∀(v : W) . B(w, v) ⟶ (∀(t : T) . actual(v, t) ⟶ role(t) = role(s) ⟶ cat(t))))
```

[Lean 4 · extend](../../corpus/PhilosophyLean/Brandom.lean#L3010)

```lean
∀ {W T R : Type} (A B : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop),
  (∀ (v : W), A w v → B w v) →
    PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt A actual w) role s cat →
      (PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt B actual w) role s cat ↔
        ∀ (v : W), B w v → ∀ (t : T), actual v t → role t = role s → cat t)
```

## C49

**Classification under every extension**

Brandom · From Empiricism to Expressivism: Brandom Reads Sellars · [Chapter 7, pp. 243–244 and 269, read alongside chapter 5](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

**Formal logic**

```text
∀(W, T, R : 𝒰) (A : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s
: T) (cat : T → Prop) . distributed(virtualAt(A, actual, w), role, s, cat) ⟶ ((∀(B :
W → W → Prop) . (∀(v : W) . A(w, v) ⟶ B(w, v)) ⟶ distributed(virtualAt(B, actual,
w), role, s, cat)) ↔ (∀(t : T) . (∃(v : W) . actual(v, t)) ⟶ role(t) = role(s) ⟶
cat(t)))
```

[Lean 4 · stable](../../corpus/PhilosophyLean/Brandom.lean#L3023)

```lean
∀ {W T R : Type} (A : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop),
  PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt A actual w) role s cat →
    ((∀ (B : W → W → Prop),
        (∀ (v : W), A w v → B w v) →
          PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt B actual w) role s cat) ↔
      ∀ (t : T), (∃ v, actual v t) → role t = role s → cat t)
```

## C50

**A criterion of shared role that reaches too far**

Brandom · From Empiricism to Expressivism: Brandom Reads Sellars · [Ch. 7, pp. 236–241 and 243–244, author’s first proofs](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

**Formal logic**

```text
∃(actual : Option(𝔹) → 𝔹 → Prop) (A, B : Option(𝔹) → Option(𝔹) → Prop) . (∀(t : 𝔹) .
¬actual(none, t)) ∧ (∀(v : Option(𝔹)) . A(none, v) ⟶ B(none, v)) ∧
distributed(virtualAt(A, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧
¬distributed(virtualAt(B, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧
distributed(virtualAt(B, actual, none), id, true, λ(t : 𝔹) . t = true)
```

[Lean 4 · widening](../../corpus/PhilosophyLean/Brandom.lean#L3036)

```lean
∃ actual A B,
  (∀ (t : Bool), ¬actual none t) ∧
    (∀ (v : Option Bool), A none v → B none v) ∧
      (PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt A actual none) (fun x => ())
          true fun t => t = true) ∧
        (¬PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt B actual none) (fun x => ())
              true fun t => t = true) ∧
          PhilosophyLean.Brandom.Nominalism.distributed (PhilosophyLean.Brandom.Nominalism.virtualAt B actual none) id true
            fun t => t = true
```

## C51

**Self-reports and the acquisition of a disposition**

Velleman · Foundations for Moral Relativism · [Chapter 2, printed pp. 18–21, reconstructing a disposition](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

**Formal logic**

```text
∀(obs : ℕ → Prop) . (∀(d, e : ℕ → 𝔹) . sameReport(obs, d, e) ⟶ developed(d) ⟶
developed(e)) ↔ (∀(n : ℕ) . obs(n))
```

[Lean 4 · allSamples](../../corpus/PhilosophyLean/RelativityBooks.lean#L6415)

```lean
∀ (obs : Nat → Prop),
  (∀ (d e : Nat → Bool),
      PhilosophyLean.Velleman.Agency.History.sameReport obs d e →
        PhilosophyLean.Velleman.Agency.History.developed d → PhilosophyLean.Velleman.Agency.History.developed e) ↔
    ∀ (n : Nat), obs n
```

## C52

**Two histories of shyness from the first observation**

Velleman · Foundations for Moral Relativism · [II, printed pp. 20–21, read with pp. 11 and 15](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

**Formal logic**

```text
∃(d, e : ℕ → 𝔹) . persists(d) ∧ persists(e) ∧ sameReport(λ(n : ℕ) . 0 < n, d, e) ∧
developed(d) ∧ ¬developed(e)
```

[Lean 4 · stableHistories](../../corpus/PhilosophyLean/RelativityBooks.lean#L6444)

```lean
∃ d e,
  PhilosophyLean.Velleman.Agency.History.persists d ∧
    PhilosophyLean.Velleman.Agency.History.persists e ∧
      PhilosophyLean.Velleman.Agency.History.sameReport (fun n => 0 < n) d e ∧
        PhilosophyLean.Velleman.Agency.History.developed d ∧ ¬PhilosophyLean.Velleman.Agency.History.developed e
```

## C53

**When the first and last observations suffice**

Velleman · Foundations for Moral Relativism · [Chapter 2, printed p. 21, completing the evidence](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

**Formal logic**

```text
∀(d : ℕ → 𝔹) . persists(d) ⟶ (∀(n : ℕ) . d(0) = false ∧ (∃(k : ℕ) . k ≤ n ∧ d(k + 1)
= true) ↔ d(0) = false ∧ d(n + 1) = true)
```

[Lean 4 · withinInterval](../../corpus/PhilosophyLean/RelativityBooks.lean#L6453)

```lean
∀ (d : Nat → Bool),
  PhilosophyLean.Velleman.Agency.History.persists d →
    ∀ (n : Nat), (d 0 = false ∧ ∃ k, k ≤ n ∧ d (k + 1) = true) ↔ d 0 = false ∧ d (n + 1) = true
```

## C54

**From three miles to five in two extrapolations**

Weatherson · Knowledge: A Human Interest Story · [§9.6, printed pp. 235–237](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

**Formal logic**

```text
∀(d, m : ℕ) . 0 < m ⟶ suggests(m, d, d + m) ∧ suggests(m, max(d, d), d + m) ∧
suggests(m, max(d + m, d), (d + m) + m) ∧ ¬suggests(m, max(d, d), (d + m) + m)
```

[Lean 4 · marginBreaksCut](../../corpus/PhilosophyLean/RelativityBooks.lean#L1191)

```lean
∀ (d m : Nat),
  0 < m →
    PhilosophyLean.Weatherson.suggests m d (d + m) ∧
      PhilosophyLean.Weatherson.suggests m (max d d) (d + m) ∧
        PhilosophyLean.Weatherson.suggests m (max (d + m) d) (d + m + m) ∧
          ¬PhilosophyLean.Weatherson.suggests m (max d d) (d + m + m)
```

## C55

**When cut holds for a fixed extrapolation margin**

Weatherson · Knowledge: A Human Interest Story · [§9.6, the limit of the margin model](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

**Formal logic**

```text
∀(m : ℕ) . CutFor(suggests(m)) ↔ m = 0
```

[Lean 4 · cutBoundary](../../corpus/PhilosophyLean/RelativityBooks.lean#L1208)

```lean
∀ (m : Nat), PhilosophyLean.Weatherson.CutFor (PhilosophyLean.Weatherson.suggests m) ↔ m = 0
```

## C56

**Inferred knowledge as fresh evidence**

Weatherson · Knowledge: A Human Interest Story · [§§9.6–9.7, printed pp. 237–239](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

**Formal logic**

```text
∀(d, m : ℕ) . 0 < m ⟶ (∀(known, evidence : ℕ → Prop) . known(d + m) ⟶ (∀(a, b : ℕ) .
evidence(a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b)) ⟶ ¬(∀(a : ℕ) . known(a) ⟶
evidence(a)) ∧ ¬evidence(d + m) ∧ ¬suggests(m, d, (d + m) + m) ∧ suggests(m, d + m,
(d + m) + m))
```

[Lean 4 · inferredNotBasic](../../corpus/PhilosophyLean/RelativityBooks.lean#L1672)

```lean
∀ (d m : Nat),
  0 < m →
    ∀ (known evidence : Nat → Prop),
      known (d + m) →
        (∀ (a b : Nat), evidence a → PhilosophyLean.Weatherson.suggests m a b → PhilosophyLean.Weatherson.suggests m d b) →
          (¬∀ (a : Nat), known a → evidence a) ∧
            ¬evidence (d + m) ∧
              ¬PhilosophyLean.Weatherson.suggests m d (d + m + m) ∧ PhilosophyLean.Weatherson.suggests m (d + m) (d + m + m)
```
