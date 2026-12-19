# Edmund Husserl

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Argument structure](../STRUCTURE.md) · [Proof dependencies](../STRUCTURE.md#proof-dependencies)

[HUS-001](#hus-001) · [HUS-002](#hus-002) · [HUS-003](#hus-003) · [HUS-004](#hus-004) · [HUS-005](#hus-005) · [HUS-006](#hus-006) · [HUS-007](#hus-007) · [HUS-008](#hus-008)

[HUS-009](#hus-009) · [HUS-010](#hus-010) · [HUS-011](#hus-011) · [HUS-012](#hus-012) · [HUS-013](#hus-013) · [HUS-014](#hus-014) · [HUS-015](#hus-015) · [HUS-016](#hus-016)

[HUS-017](#hus-017) · [HUS-018](#hus-018) · [HUS-019](#hus-019) · [HUS-020](#hus-020) · [HUS-021](#hus-021) · [HUS-022](#hus-022) · [HUS-023](#hus-023)

## HUS-001

**Reversing the order of collection**

Edmund Husserl · Über den Begriff der Zahl · [1887, p. 27 (PDF 29)](<https://freidok.uni-freiburg.de/files/5870/J0WOc0RQw7a-b8b4/Husserl_Ueber_den_Begriff_der_Zahl.pdf#page=29>)

> Alle diese Unterschiede hebt die logische Bedeutung auf

*Reconstruction*

v item at a position · r involution · j changed position

**Formal logic**

```text
∀ (I A : 𝒰) (v : I → A) (r : I → I) (j : I), (∀ i, r(r(i)) = i) ⟶ v(j) ≠ v(r(j)) ⟶
(∀ a, (∃ i, v(i) = a) ↔ ∃ i, v(r(i)) = a) ∧ v ≠ (λ i ↦ v(r(i)))
```

[Lean 4 · orderAndCollection](../../corpus/chapters/Husserl.lean#L7)

```lean
theorem orderAndCollection {I A : Type} (v : I → A) (r : I → I) (j : I)
    (inv : ∀ i, r (r i) = i) (diff : v j ≠ v (r j)) :
    (∀ a, (∃ i, v i = a) ↔ ∃ i, v (r i) = a) ∧ v ≠ (fun i => v (r i))
```

## HUS-002

**A fresh counterpart at every step**

Edmund Husserl · Philosophie der Arithmetik · [1891, ch. VI, p. 110 (PDF 126)](<https://freidok.uni-freiburg.de/files/6159/n_8AJ6nXQxUIp6c0/Husserl_Philosophie_der_Arithmetik_1891.pdf#page=126>)

> Schritt für Schritt ein neues

*Equivalence*

f matching from one collection to another

**Formal logic**

```text
∀ (A B : 𝒰) (f : A → B), ((∀ i j, f(i) = f(j) ⟶ i = j) ∧ (∀ b, ∃ i, f(i) = b)) ↔ ∀
b, ∃ i, f(i) = b ∧ ∀ j, f(j) = b ⟶ j = i
```

[Lean 4 · freshAndExhaustive](../../corpus/chapters/Husserl.lean#L21)

```lean
theorem freshAndExhaustive {A B : Type} (f : A → B) :
    ((∀ i j, f i = f j → i = j) ∧ (∀ b, ∃ i, f i = b)) ↔
      ∀ b, ∃ i, f i = b ∧ ∀ j, f j = b → j = i
```

## HUS-003

**Four apples and the last one counted**

Edmund Husserl · Philosophie der Arithmetik · [1891, Anhang zum ersten Theile, p. 196 (PDF 212)](<https://freidok.uni-freiburg.de/files/6159/n_8AJ6nXQxUIp6c0/Husserl_Philosophie_der_Arithmetik_1891.pdf#page=212>)

> die Anzahl dieser Aepfel sei vier

*Countermodel*

Apple two-bit label · each list stores counting order from last to first · last terminal item

**Formal logic**

```text
(∀ a : Apple, a ∈ fourApples ∧ a ∈ fourReordered) ∧ fourApples.length = 4 ∧
fourReordered.length = 4 ∧ ¬ (∃ last : ℕ → Apple, last(fourApples.length) =
(false,false) ∧ last(fourReordered.length) = (true,true))
```

[Lean 4 · countAndLast](../../corpus/chapters/Husserl.lean#L45)

```lean
theorem countAndLast :
    (∀ a : Apple, a ∈ fourApples ∧ a ∈ fourReordered) ∧
    fourApples.length = 4 ∧ fourReordered.length = 4 ∧
    ¬ ∃ last : Nat → Apple, last fourApples.length = (false,false) ∧
      last fourReordered.length = (true,true)
```

## HUS-004

**Opposed norms and an empty class of exemplars**

Edmund Husserl · Logische Untersuchungen I. Prolegomena zur reinen Logik · [2nd ed., 1913, §14, pp. 41–42 (PDF 63–64)](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=63>)

> Daß sich Sollen und Nichtsollen ausschließen

*Reconstruction*

G good under the norm · p candidate characteristic

**Formal logic**

```text
∀ (A : 𝒰) (G : A → Prop), (∀ p : A → Prop, ¬ ((∀ x, G(x) ⟶ p(x)) ∧ (∀ x, G(x) ⟶ ¬
p(x)))) ↔ ∃ x, G(x)
```

[Lean 4 · opposedNorms](../../corpus/chapters/Husserl.lean#L58)

```lean
theorem opposedNorms {A : Type} (good : A → Prop) :
    (∀ p : A → Prop, ¬ ((∀ x, good x → p x) ∧ (∀ x, good x → ¬ p x))) ↔
      ∃ x, good x
```

## HUS-005

**Species differences and a common truth predicate**

Edmund Husserl · Logische Untersuchungen I. Prolegomena zur reinen Logik · [2nd ed., 1913, §36, point 1, p. 117 (PDF 139)](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=139>)

> Was wahr ist, ist absolut

*Reconstruction*

T judgment indexed by species · V common truth predicate

**Formal logic**

```text
∀ (S P : 𝒰) (T : S → P → Prop), (∃ V : P → Prop, ∀ s p, T(s,p) ↔ V(p)) ↔ ∀ s t p,
T(s,p) ↔ T(t,p)
```

[Lean 4 · speciesAndTruth](../../corpus/chapters/Husserl.lean#L70)

```lean
theorem speciesAndTruth {S P : Type} (T : S → P → Prop) :
    (∃ truth : P → Prop, ∀ s p, T s p ↔ truth p) ↔
      ∀ s t p, T s p ↔ T t p
```

## HUS-006

**Meaning and reference in both directions**

Edmund Husserl · Logische Untersuchungen II/1. Untersuchungen zur Phänomenologie und Theorie der Erkenntnis · [2nd ed., 1913, I, §12, pp. 47–48 (PDF 58–59)](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=58>)

> Verschiedenes bedeuten, aber dasselbe nennen

*Conditional inference*

m meaning · r referent · E contextualized expression tokens

**Formal logic**

```text
∀ (E M O : 𝒰) (m : E → M) (r : E → O) (a b c d : E), r(a) = r(b) ⟶ m(a) ≠ m(b) ⟶
m(c) = m(d) ⟶ r(c) ≠ r(d) ⟶ ¬ (∃ f : O → M, ∀ x, m(x) = f(r(x))) ∧ ¬ (∃ g : M → O, ∀
x, r(x) = g(m(x)))
```

[Lean 4 · meaningAndReference](../../corpus/chapters/Husserl.lean#L81)

```lean
theorem meaningAndReference {E M O : Type} (m : E → M) (r : E → O)
    (a b c d : E) (hr : r a = r b) (hm : m a ≠ m b)
    (hm' : m c = m d) (hr' : r c ≠ r d) :
    (¬ ∃ f : O → M, ∀ x, m x = f (r x)) ∧
    (¬ ∃ g : M → O, ∀ x, r x = g (m x))
```

## HUS-007

**Independence through nested wholes**

Edmund Husserl · Logische Untersuchungen II/1. Untersuchungen zur Phänomenologie und Theorie der Erkenntnis · [2nd ed., 1913, III, §14, Satz 3, pp. 262–263 (PDF 273–274)](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=273>)

> selbständiger Teil eines selbständigen Teils

*Conditional inference*

D need for supplementation · p, g, w nested parts and whole · independent relative independence

**Formal logic**

```text
∀ (A : 𝒰) (D : A → A → Prop) (p g w : A → Prop), independent(D,p,g) ⟶
independent(D,g,w) ⟶ independent(D,p,w)
```

[Lean 4 · independentPart](../../corpus/chapters/Husserl.lean#L97)

```lean
theorem independentPart {A : Type} (D : A → A → Prop) (p g w : A → Prop)
    (pg : independent D p g) (gw : independent D g w) :
    independent D p w
```

## HUS-008

**A change of boundary can change independence**

Edmund Husserl · Logische Untersuchungen II/1. Untersuchungen zur Phänomenologie und Theorie der Erkenntnis · [2nd ed., 1913, III, §14, Satz 4, p. 263 (PDF 274)](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=274>)

> hinsichtlich eines untergeordneten Ganzen

*Countermodel*

D need for supplementation · p, g, w ranges of parts

**Formal logic**

```text
∃ (D : ℕ → ℕ → Prop) (p g w : ℕ → Prop), independent(D,p,g) ∧ (∀ x, g(x) ⟶ w(x)) ∧
(∃ x, g(x) ∧ ¬ p(x)) ∧ (∃ y, w(y) ∧ ¬ g(y)) ∧ ¬ independent(D,p,w)
```

[Lean 4 · smallerWhole](../../corpus/chapters/Husserl.lean#L105)

```lean
theorem smallerWhole :
    ∃ (D : Nat → Nat → Prop) (p g w : Nat → Prop),
      independent D p g ∧ (∀ x, g x → w x) ∧
      (∃ x, g x ∧ ¬ p x) ∧ (∃ y, w y ∧ ¬ g y) ∧ ¬ independent D p w
```

## HUS-009

**Intending Jupiter without an existing referent**

Edmund Husserl · Logische Untersuchungen II/1. Untersuchungen zur Phänomenologie und Theorie der Erkenntnis · [2nd ed., 1913, V, §11, p. 373 (PDF 384)](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=384>)

> Stelle ich den Gott Jupiter vor

*Conditional inference*

I intentional experience · R actual reference · a presentation of Jupiter

**Formal logic**

```text
∀ (A O : 𝒰) (I : A → Prop) (R : A → O → Prop) (a : A), I(a) ⟶ (∀ x, ¬ R(a,x)) ⟶ ¬ (∀
e, I(e) ⟶ ∃ x, R(e,x)) ∧ ¬ (∃ f : A → O, ∀ e, I(e) ⟶ R(e,f(e)))
```

[Lean 4 · emptyIntention](../../corpus/chapters/Husserl.lean#L121)

```lean
theorem emptyIntention {A O : Type} (I : A → Prop) (R : A → O → Prop)
    (a : A) (aim : I a) (empty : ∀ x, ¬ R a x) :
    ¬ (∀ e, I e → ∃ x, R e x) ∧ ¬ (∃ f : A → O, ∀ e, I e → R e (f e))
```

## HUS-010

**The limits of originary givenness**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §24, pp. 43–44 (PDF 57–58)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=57>)

> als was es sich gibt

*Reconstruction*

G originary givenness · Q claim · R range of admissible contents

**Formal logic**

```text
∀ (C : 𝒰) (G Q : C → Prop), (∀ R : C → Prop, (∀ x, G(x) ⟶ R(x)) ⟶ ∀ x, Q(x) ⟶ R(x))
↔ ∀ x, Q(x) ⟶ G(x)
```

[Lean 4 · limitsOfGivenness](../../corpus/chapters/Husserl.lean#L132)

```lean
theorem limitsOfGivenness {C : Type} (given claim : C → Prop) :
    (∀ right : C → Prop, (∀ x, given x → right x) → ∀ x, claim x → right x) ↔
      ∀ x, claim x → given x
```

## HUS-011

**The scope of epoché and the judgments left in use**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §32, pp. 56–57 (PDF 70–71)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=70>)

> negiere ich diese »Welt« also nicht

*Reconstruction*

u available judgments · w suspended range · p, n affirmation and denial · active remaining use

**Formal logic**

```text
∀ (C : 𝒰) (u w : C → Prop) (p n : C), w(p) ⟶ w(n) ⟶ ¬ active(u,w,p) ∧ ¬
active(u,w,n) ∧ ((∃ q, active(u,w,q)) ↔ ¬ (∀ q, u(q) ⟶ w(q)))
```

[Lean 4 · limitedSuspension](../../corpus/chapters/Husserl.lean#L145)

```lean
theorem limitedSuspension {C : Type} (u w : C → Prop) (p n : C)
    (hp : w p) (hn : w n) :
    ¬ active u w p ∧ ¬ active u w n ∧
      ((∃ q, active u w q) ↔ ¬ (∀ q, u q → w q))
```

## HUS-012

**The tree that can burn and its perceptual sense**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §89, pp. 183–184 (PDF 197–198)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=197>)

> Der Baum schlechthin kann abbrennen

*Conditional inference*

t tree · s perceptual sense · B burning in a given situation

**Formal logic**

```text
∀ (A W : 𝒰) (B : W → A → Prop) (t s : A), (∃ w, B(w,t)) ⟶ (∀ w, ¬ B(w,s)) ⟶ t ≠ s ∧
¬ (∀ w, B(w,t) ↔ B(w,s))
```

[Lean 4 · treeAndSense](../../corpus/chapters/Husserl.lean#L159)

```lean
theorem treeAndSense {A W : Type} (burn : W → A → Prop) (tree sense : A)
    (can : ∃ w, burn w tree) (cannot : ∀ w, ¬ burn w sense) :
    tree ≠ sense ∧ ¬ (∀ w, burn w tree ↔ burn w sense)
```

## HUS-013

**Even a single tone has duration**

Edmund Husserl · Vorlesungen zur Phänomenologie des inneren Zeitbewußtseins · [1928, §7, p. 385 (PDF 24)](<https://freidok.uni-freiburg.de/files/5974/2bmlJKvwRR9TH1Rz/Husserl_Vorlesungen_zur_Phaenomenologie_des_inneren_Zeitbewusstseins.pdf#page=24>)

> Jeder Ton hat selbst eine zeitliche Extension

*Countermodel*

a, b prior and current tone contents · f test on the current phase

**Formal logic**

```text
¬ (∃ f : 𝔹 → Prop, ∀ a b : 𝔹, f(b) ↔ a = b)
```

[Lean 4 · currentPhase](../../corpus/chapters/Husserl.lean#L166)

```lean
theorem currentPhase :
    ¬ ∃ f : Bool → Prop, ∀ a b : Bool, f b ↔ a = b
```

## HUS-014

**Retention, prior perception and external occurrence**

Edmund Husserl · Vorlesungen zur Phänomenologie des inneren Zeitbewußtseins · [1928, §13, pp. 393–394 (PDF 32–33)](<https://freidok.uni-freiburg.de/files/5974/2bmlJKvwRR9TH1Rz/Husserl_Vorlesungen_zur_Phaenomenologie_des_inneren_Zeitbewusstseins.pdf#page=32>)

> wahrgenommen gewesen sein muß

*Countermodel*

R retention · P perception · E external event · prior earlier occurrence

**Formal logic**

```text
(∀ R P : ℕ → Prop, prior(R,P) ⟶ ¬ R(0)) ∧ (∃ R P E : ℕ → Prop, prior(R,P) ∧ R(1) ∧
(∀ t, ¬ E(t)) ∧ ¬ prior(R,E))
```

[Lean 4 · retentionAndEvent](../../corpus/chapters/Husserl.lean#L177)

```lean
theorem retentionAndEvent :
    (∀ R P : Nat → Prop, prior R P → ¬ R 0) ∧
    (∃ R P E : Nat → Prop, prior R P ∧ R 1 ∧ (∀ t, ¬ E t) ∧ ¬ prior R E)
```

## HUS-015

**A necessary condition on jointly true judgments**

Edmund Husserl · Formale und transzendentale Logik · [1929, §§14–15, pp. 48–49 (PDF 59–60)](<https://freidok.uni-freiburg.de/files/6005/6eR9R6csuD39sjOF/Husserl_Formale_und_transzendentale_Logik.pdf#page=59>)

> Wesensbedingung möglicher Wahrheit

*Conditional inference*

H satisfaction · n negation · G theory · W situations

**Formal logic**

```text
∀ (J W : 𝒰) (H : W → J → Prop) (n : J → J) (G : J → Prop), (∀ w j, H(w,n(j)) ⟶ ¬
H(w,j)) ⟶ (∃ w, ∀ j, G(j) ⟶ H(w,j)) ⟶ ¬ (∃ j, G(j) ∧ G(n(j)))
```

[Lean 4 · truthAndConsistency](../../corpus/chapters/Husserl.lean#L192)

```lean
theorem truthAndConsistency {J W : Type} (holds : W → J → Prop) (neg : J → J)
    (theory : J → Prop) (law : ∀ w j, holds w (neg j) → ¬ holds w j)
    (model : ∃ w, ∀ j, theory j → holds w j) :
    ¬ ∃ j, theory j ∧ theory (neg j)
```

## HUS-016

**The angle sum of a triangle and the color red**

Edmund Husserl · Formale und transzendentale Logik · [1929, §90, pp. 195–196 (PDF 206–207)](<https://freidok.uni-freiburg.de/files/6005/6eR9R6csuD39sjOF/Husserl_Formale_und_transzendentale_Logik.pdf#page=206>)

> gleich der Farbe rot

*Reconstruction*

M meaningful judgment · v evaluation · none inapplicable

**Formal logic**

```text
∀ (J : 𝒰) (M : J → Prop) (v : J → Option 𝔹), (∀ j, M(j) ↔ v(j) ≠ none) ⟶ (∀ j, M(j)
↔ v(j) = some(true) ∨ v(j) = some(false)) ∧ ((∀ j, v(j) = some(true) ∨ v(j) =
some(false)) ↔ ∀ j, M(j))
```

[Lean 4 · restrictedBivalence](../../corpus/chapters/Husserl.lean#L202)

```lean
theorem restrictedBivalence {J : Type} (valid : J → Prop) (v : J → Option Bool)
    (domain : ∀ j, valid j ↔ v j ≠ none) :
    (∀ j, valid j ↔ v j = some true ∨ v j = some false) ∧
      ((∀ j, v j = some true ∨ v j = some false) ↔ ∀ j, valid j)
```

## HUS-017

**Rigor and the use of proofs**

Edmund Husserl · Philosophie als strenge Wissenschaft · [Logos 1 (1910/11), pp. 340–341 (article PDF 52–53, volume PDF 348–349)](<https://archive.org/details/logoszeitschrift1910/page/n348/mode/1up>)

> ohne den Apparat der Schlüsse und Beweise

*Conditional inference*

D direct intuition · P inferential proof used · K rigorous knowledge · C necessary condition

**Formal logic**

```text
∀ (A : 𝒰) (D P K : A → Prop), (∃ x, D(x) ∧ K(x) ∧ ¬ P(x)) ⟶ ¬ (∀ x, K(x) ⟶ P(x)) ∧
(∀ C : A → Prop, (∀ x, K(x) ⟶ C(x)) ⟶ ∃ x, D(x) ∧ C(x) ∧ ¬ P(x))
```

[Lean 4 · rigorAndMethod](../../corpus/chapters/Husserl.lean#L215)

```lean
theorem rigorAndMethod {A : Type} (D P K : A → Prop)
    (witness : ∃ x, D x ∧ K x ∧ ¬ P x) :
    (¬ ∀ x, K x → P x) ∧
    (∀ test : A → Prop, (∀ x, K x → test x) → ∃ x, D x ∧ test x ∧ ¬ P x)
```

## HUS-018

**The blackbird in the garden and the listener’s understanding**

Edmund Husserl · Logische Untersuchungen II/2. Elemente einer phänomenologischen Aufklärung der Erkenntnis · [2nd ed., 1921, VI, §4, pp. 14–16 (PDF 27–29)](<https://freidok.uni-freiburg.de/files/6158/qKt37Hjm98ZK_G98/Husserl_Logische_Untersuchungen_22_1921.pdf#page=27>)

> eine Amsel fliegt auf

*Conditional inference*

p accompanying perception · m meaning · a, b speakers’ acts · c hearer’s understanding

**Formal logic**

```text
∀ (A O M : 𝒰) (p : A → Option O) (m : A → M) (a b c : A) (o : O), p(a) = some(o) ⟶
p(b) = some(o) ⟶ m(a) ≠ m(b) ⟶ p(c) = none ⟶ m(c) = m(a) ⟶ ¬ (∀ x, m(x) = m(a) ⟶ ∃
t, p(x) = some(t)) ∧ ¬ (∃ f : O → M, ∀ x t, p(x) = some(t) ⟶ m(x) = f(t))
```

[Lean 4 · blackbird](../../corpus/chapters/Husserl.lean#L224)

```lean
theorem blackbird {A O M : Type} (per : A → Option O) (sense : A → M)
    (s other hear : A) (o : O)
    (a : per s = some o) (b : per other = some o) (c : sense s ≠ sense other)
    (d : per hear = none) (e : sense hear = sense s) :
    (¬ ∀ x, sense x = sense s → ∃ t, per x = some t) ∧
    (¬ ∃ f : O → M, ∀ x t, per x = some t → sense x = f t)
```

## HUS-019

**The same table and numerically distinct perceptions**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §41, pp. 73–74 (PDF 87–88)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=87>)

> Nur der Tisch ist derselbe

*Conditional inference*

A perceptual acts · same shared intended object · a, b acts before and after closing one's eyes

**Formal logic**

```text
∀ (A : 𝒰) (same : A → A → Prop) (a b : A), same(a,b) ⟶ a ≠ b ⟶ (∃ x y, same(x,y) ∧ x
≠ y) ∧ ¬ (∀ x y, same(x,y) ⟶ x = y)
```

[Lean 4 · tableRevisited](../../corpus/chapters/Husserl.lean#L239)

```lean
theorem tableRevisited {A : Type} (same : A → A → Prop) (a b : A)
    (synthesis : same a b) (distinct : a ≠ b) :
    (∃ x y, same x y ∧ x ≠ y) ∧ ¬ (∀ x y, same x y → x = y)
```

## HUS-020

**One intended thing and varying profiles**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §41, p. 74 (PDF 88)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=88>)

> Dieselbe Farbe erscheint

*Conditional inference*

A acts · O intended identities · P profiles · obj intended target · view mode of appearance

Uses [HUS-019](#hus-019)

**Formal logic**

```text
∀ (A O P : 𝒰) (obj : A → O) (view : A → P) (a b : A), obj(a) = obj(b) ⟶ view(a) ≠
view(b) ⟶ (∃ x y, obj(x) = obj(y) ∧ x ≠ y) ∧ ¬ ∃ f : O → P, ∀ x, view(x) = f(obj(x))
```

[Lean 4 · shiftingProfiles](../../corpus/chapters/Husserl.lean#L245)

```lean
theorem shiftingProfiles {A O P : Type} (obj : A → O) (view : A → P)
    (a b : A) (s : obj a = obj b) (v : view a ≠ view b) :
    (∃ x y, obj x = obj y ∧ x ≠ y) ∧ ¬ ∃ f : O → P, ∀ x, view x = f (obj x)
```

## HUS-021

**Each side in turn and no simultaneous totality**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §44, p. 80 (PDF 94)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=94>)

> immer neue

*Two-stage model*

a stage · s side · shown(a,s) present display, here a = s · Bool a two-element index

**Formal logic**

```text
(∀ s, ∃ a, shown(a,s)) ∧ ¬ (∃ a, ∀ s, shown(a,s)) ∧ (∃ s, shown(false,s) ∧ ¬
shown(true,s))
```

[Lean 4 · sidesAlternate](../../corpus/chapters/Husserl.lean#L258)

```lean
theorem sidesAlternate :
    (∀ s, ∃ a, shown a s) ∧ ¬ (∃ a, ∀ s, shown a s) ∧
      (∃ s, shown false s ∧ ¬ shown true s)
```

## HUS-022

**The scope of a claim under suspension**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §§24, 32, pp. 43–44, 56–57 (PDF 70–71, cf. 57–58)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=70>)

> außer Aktion

*Joint consequence*

G given within the specified limits · U propositions in use · W bracketed positions · p, n existence and denial · q descriptive claim

Uses [HUS-010](#hus-010) · [HUS-011](#hus-011)

**Formal logic**

```text
∀ (C : 𝒰) (G U W : C → Prop) (p n q : C), W(p) ⟶ W(n) ⟶ U(q) ⟶ ¬ W(q) ⟶ (∀ x,
active(U,W,x) ⟶ G(x)) ⟶ ¬ active(U,W,p) ∧ ¬ active(U,W,n) ∧ active(U,W,q) ∧ (∀ R : C
→ Prop, (∀ x, G(x) ⟶ R(x)) ⟶ R(q))
```

[Lean 4 · restrictedClaim](../../corpus/chapters/Husserl.lean#L267)

```lean
theorem restrictedClaim {C : Type} (G U W : C → Prop) (p n q : C)
    (pW : W p) (nW : W n) (allow : U q) (remain : ¬ W q)
    (bound : ∀ x, active U W x → G x) :
    ¬ active U W p ∧ ¬ active U W n ∧ active U W q ∧
      (∀ R : C → Prop, (∀ x, G x → R x) → R q)
```

## HUS-023

**The limits of what is currently displayed**

Edmund Husserl · Ideen zu einer reinen Phänomenologie und phänomenologischen Philosophie I · [1913, §§24, 44, pp. 43–44, 80 (PDF 94, cf. 57–58)](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=94>)

> einem Horizont

*Joint consequence*

shown present display · s side · a stage · R any set of sides including the displayed ones

Uses [HUS-021](#hus-021) · [HUS-010](#hus-010)

**Formal logic**

```text
(∀ s, ∃ a, shown(a,s)) ∧ ¬ (∃ a, ∀ R : 𝔹 → Prop, (∀ s, shown(a,s) ⟶ R(s)) ⟶ ∀ s,
R(s))
```

[Lean 4 · presentAndPossible](../../corpus/chapters/Husserl.lean#L278)

```lean
theorem presentAndPossible :
    (∀ s, ∃ a, shown a s) ∧
    ¬ (∃ a, ∀ R : Bool → Prop, (∀ s, shown a s → R s) → ∀ s, R s)
```
