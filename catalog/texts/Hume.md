# David Hume

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Argument structure](../STRUCTURE.md) · [Proof dependencies](../STRUCTURE.md#proof-dependencies)

[HUM-001](#hum-001) · [HUM-002](#hum-002) · [HUM-003](#hum-003) · [HUM-004](#hum-004) · [HUM-005](#hum-005) · [HUM-006](#hum-006) · [HUM-007](#hum-007) · [HUM-008](#hum-008)

[HUM-009](#hum-009) · [HUM-010](#hum-010) · [HUM-011](#hum-011) · [HUM-012](#hum-012) · [HUM-013](#hum-013) · [HUM-014](#hum-014) · [HUM-015](#hum-015) · [HUM-016](#hum-016)

[HUM-017](#hum-017) · [HUM-018](#hum-018) · [HUM-019](#hum-019) · [HUM-020](#hum-020) · [HUM-021](#hum-021) · [HUM-022](#hum-022) · [HUM-023](#hum-023)

## HUM-001

**The impression required for an invariant self**

David Hume · A Treatise of Human Nature · [I.iv.6, ¶2 (T 1.4.6.2)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=no%20impression%20constant%20and%20invariable>)

> no impression constant and invariable

*Conditional inference*

A idea of the invariant self · D originating impression · C unchanged presence at a time

**Formal logic**

```text
∀ (I T : 𝒰) (A : Prop) (D : I → Prop) (C : I → T → Prop), (A ⟶ ∃ i, D(i)) ⟶ (∀ i,
D(i) ⟶ ∀ t, C(i,t)) ⟶ (∀ i, ∃ t, ¬ C(i,t)) ⟶ ¬ A
```

[Lean 4 · noInvariantSource](../../corpus/chapters/Hume.lean#L8)

```lean
theorem noInvariantSource {I T : Type} (A : Prop) (D : I → Prop) (C : I → T → Prop)
    (origin : A → ∃ i, D i)
    (matching : ∀ i, D i → ∀ t, C i t)
    (change : ∀ i, ∃ t, ¬ C i t) : ¬ A
```

## HUM-002

**Passions and the judgments open to criticism**

David Hume · A Treatise of Human Nature · [II.iii.3, ¶¶5–6 (T 2.3.3.5–6)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=means%20insufficient%20for%20the%20end>)

> means insufficient for the end

*Conditional inference*

U unreasonable passion · S accompanying judgment · F false supposition · M ineffective means

**Formal logic**

```text
∀ (J : 𝒰) (U : Prop) (S F M : J → Prop), (U ⟶ ∃ j, S(j) ∧ (F(j) ∨ M(j))) ⟶ (∀ j,
S(j) ⟶ ¬ F(j) ∧ ¬ M(j)) ⟶ ¬ U
```

[Lean 4 · passionAndJudgment](../../corpus/chapters/Hume.lean#L18)

```lean
theorem passionAndJudgment {J : Type} (U : Prop) (S F M : J → Prop)
    (restriction : U → ∃ j, S j ∧ (F j ∨ M j))
    (sound : ∀ j, S j → ¬ F j ∧ ¬ M j) : ¬ U
```

## HUM-003

**A free normative value and a fixed description**

David Hume · A Treatise of Human Nature · [III.i.1, final paragraph (T 3.1.1.27)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=some%20new%20relation%20or%20affirmation>)

> some new relation or affirmation

*Countermodel*

C admissible description · R descriptive classifier · b normative assignment

**Formal logic**

```text
∀ (D : 𝒰) (C : D → Prop) (d : D), C(d) ⟶ ¬ (∃ R : D → Prop, ∀ x b, C(x) ⟶ (R(x) ↔ b
= true))
```

[Lean 4 · freeOught](../../corpus/chapters/Hume.lean#L26)

```lean
theorem freeOught {D : Type} (C : D → Prop) (d : D) (hd : C d) :
    ¬ ∃ R : D → Prop, ∀ x b, C x → (R x ↔ b = true)
```

## HUM-004

**The missing shade and the universal copy claim**

David Hume · An Enquiry Concerning Human Understanding · [II, Selby-Bigge §16 (EHU 2.8)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=one%20particular%20shade%20of%20blue>)

> one particular shade of blue

*Conditional inference*

I available idea · S prior sensation · a missing shade

**Formal logic**

```text
∀ (X : 𝒰) (I S : X → Prop) (a : X), I(a) ⟶ ¬ S(a) ⟶ (∀ x, x ≠ a ⟶ I(x) ⟶ S(x)) ⟶ ¬
(∀ x, I(x) ⟶ S(x)) ∧ (∀ x y, (I(x) ∧ ¬ S(x)) ⟶ (I(y) ∧ ¬ S(y)) ⟶ x = y)
```

[Lean 4 · oneMissingShade](../../corpus/chapters/Hume.lean#L33)

```lean
theorem oneMissingShade {X : Type} (I S : X → Prop) (a : X)
    (made : I a) (unseen : ¬ S a) (rest : ∀ x, x ≠ a → I x → S x) :
    ¬ (∀ x, I x → S x) ∧
    (∀ x y, (I x ∧ ¬ S x) → (I y ∧ ¬ S y) → x = y)
```

## HUM-005

**Bread and the next observation**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II, Selby-Bigge §32 (EHU 4.21)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20future%20will%20resemble%20the%20past>)

> the future will resemble the past

*Countermodel*

f, g histories of nourishment · n first unobserved trial

**Formal logic**

```text
∀ n : ℕ, ∃ f g : ℕ → 𝔹, (∀ i, i < n ⟶ f(i) = true ∧ g(i) = true) ∧ f(n) = true ∧
g(n) = false
```

[Lean 4 · finitePast](../../corpus/chapters/Hume.lean#L44)

```lean
theorem finitePast (n : Nat) :
    ∃ f g : Nat → Bool, (∀ i, i < n → f i = true ∧ g i = true) ∧
      f n = true ∧ g n = false
```

## HUM-006

**Regular succession and customary transition**

David Hume · An Enquiry Concerning Human Understanding · [VII, Part II, Selby-Bigge §60 (EHU 7.29)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=by%20a%20customary%20transition>)

> by a customary transition

*Countermodel with independently variable thought and succession*

F succeeding sound · T thought of the sound · false current instance · regular, customary defined in source

**Formal logic**

```text
(∃ F T, regular(F) ∧ ¬ customary(F,T)) ∧ (∃ F T, customary(F,T) ∧ ¬ regular(F))
```

[Lean 4 · twoDefinitions](../../corpus/chapters/Hume.lean#L56)

```lean
theorem twoDefinitions :
    (∃ F T, regular F ∧ ¬ customary F T) ∧
    (∃ F T, customary F T ∧ ¬ regular F)
```

## HUM-007

**Testimony to miracles and residual force**

David Hume · An Enquiry Concerning Human Understanding · [X, Part I, Selby-Bigge §91 (EHU 10.13)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=a%20mutual%20destruction%20of%20arguments>)

> a mutual destruction of arguments

*Reconstruction*

f anomaly of false testimony · m anomaly of the miracle · natural subtraction truncated at zero

**Formal logic**

```text
∀ f m : ℕ, (0 < f - m ↔ m < f) ∧ (m ≤ f ⟶ f - m + m = f)
```

[Lean 4 · residualForce](../../corpus/chapters/Hume.lean#L65)

```lean
theorem residualForce (f m : Nat) :
    (0 < f - m ↔ m < f) ∧ (m ≤ f → f - m + m = f)
```

## HUM-008

**The circumstances of justice**

David Hume · An Enquiry Concerning the Principles of Morals · [III, Part I (EPM 3.12)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=extreme%20abundance%20or%20extreme%20necessity>)

> extreme abundance or extreme necessity

*Conditional inference*

A abundance · N necessity · U public utility · O obligation of justice

**Formal logic**

```text
∀ (W : 𝒰) (A N U O : W → Prop), (∀ w, A(w) ∨ N(w) ⟶ ¬ U(w)) ⟶ (∀ w, ¬ U(w) ⟶ ¬ O(w))
⟶ ∀ w, O(w) ⟶ ¬ A(w) ∧ ¬ N(w)
```

[Lean 4 · conditionsOfJustice](../../corpus/chapters/Hume.lean#L70)

```lean
theorem conditionsOfJustice {W : Type} (A N U O : W → Prop)
    (extremes : ∀ w, A w ∨ N w → ¬ U w)
    (dependence : ∀ w, ¬ U w → ¬ O w) :
    ∀ w, O w → ¬ A w ∧ ¬ N w
```

## HUM-009

**A terminal object of desire**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, argument V (EPM App. 1.18–20)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=the%20ultimate%20ends%20of%20human%20actions>)

> the ultimate ends of human actions

*Reconstruction*

D desired ends · I intrinsic ends · r descending rank

**Formal logic**

```text
∀ (X : 𝒰) (D I : X → Prop) (r : X → ℕ), (∃ x, D(x)) ⟶ (∀ x, D(x) ⟶ I(x) ∨ ∃ y, D(y)
∧ r(y) < r(x)) ⟶ ∃ x, D(x) ∧ I(x)
```

[Lean 4 · chainOfEnds](../../corpus/chapters/Hume.lean#L79)

```lean
theorem chainOfEnds {X : Type} (D I : X → Prop) (r : X → Nat)
    (start : ∃ x, D x)
    (step : ∀ x, D x → I x ∨ ∃ y, D y ∧ r y < r x) :
    ∃ x, D x ∧ I x
```

## HUM-010

**The vault and the benefit of a system**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix III (EPM App. 3.5)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=the%20building%20of%20a%20vault>)

> the building of a vault

*Countermodel*

X, Y sets of stones · S structural support

**Formal logic**

```text
∃ S : (𝔹 → Prop) → Prop, (∀ X Y : 𝔹 → Prop, (∀ i, X(i) ⟶ Y(i)) ⟶ S(X) ⟶ S(Y)) ∧ S((λ
_ ↦ True)) ∧ ∀ b, ¬ S((λ i ↦ i = b))
```

[Lean 4 · vault](../../corpus/chapters/Hume.lean#L94)

```lean
theorem vault :
    ∃ S : (Bool → Prop) → Prop,
      (∀ X Y : Bool → Prop, (∀ i, X i → Y i) → S X → S Y) ∧
      S (fun _ => True) ∧ ∀ b, ¬ S (fun i => i = b)
```

## HUM-011

**From houses to the universe**

David Hume · Dialogues Concerning Natural Religion · [Part II, Philo (DNR 2.8)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=an%20architect%20or%20builder>)

> an architect or builder

*Reconstruction*

H observed houses · B unrestricted predicate · u universe

**Formal logic**

```text
∀ (X : 𝒰) (H : X → Prop) (u : X), (∀ B : X → Prop, (∀ x, H(x) ⟶ B(x)) ⟶ B(u)) ↔ H(u)
```

[Lean 4 · limitsOfTransfer](../../corpus/chapters/Hume.lean#L103)

```lean
theorem limitsOfTransfer {X : Type} (H : X → Prop) (u : X) :
    (∀ B : X → Prop, (∀ x, H x → B x) → B u) ↔ H u
```

## HUM-012

**One plan and one designer**

David Hume · Dialogues Concerning Natural Religion · [Part V, Philo (DNR 5.8)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=to%20prove%20the%20unity%20of%20the%20Deity>)

> to prove the unity of the Deity

*Countermodel*

P, Q assignments of agents to tasks · covered task coverage · sole unique assignment to one agent

**Formal logic**

```text
(∃ P, covered(P) ∧ sole(P)) ∧ (∃ Q, covered(Q) ∧ ¬ sole(Q))
```

[Lean 4 · onePlan](../../corpus/chapters/Hume.lean#L111)

```lean
theorem onePlan :
    (∃ P, covered P ∧ sole P) ∧ (∃ Q, covered Q ∧ ¬ sole Q)
```

## HUM-013

**Preventable evil and the priority of prevention**

David Hume · Dialogues Concerning Natural Religion · [Part X, Philo on Epicurus (DNR 10.24–25)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=whence%20then%20is%20evil%3F>)

> whence then is evil?

*Countermodel without a premise of willingness*

E specified evil · F feasible outcome · c actual outcome

**Formal logic**

```text
∀ (A : 𝒰) (F E : A → Prop) (c : A), E(c) ⟶ (∃ a, F(a) ∧ ¬ E(a)) ⟶ ¬ (∀ a, F(a) ⟶ ¬
E(a) ⟶ ¬ E(c))
```

[Lean 4 · evilAndPrevention](../../corpus/chapters/Hume.lean#L120)

```lean
theorem evilAndPrevention {A : Type} (F E : A → Prop) (c : A)
    (actual : E c) (possible : ∃ a, F a ∧ ¬ E a) :
    ¬ (∀ a, F a → ¬ E a → ¬ E c)
```

## HUM-014

**Whose opinion sustains coercive rule?**

David Hume · Essays. Of the First Principles of Government · [Of the First Principles of Government, ¶1](<https://www.gutenberg.org/cache/epub/36120/pg36120.txt#:~:text=support%20them%20but%20opinion>)

> support them but opinion

*Countermodel*

G governed member · C holder of coercive force · O opinion supporting rule

**Formal logic**

```text
∃ G C O : 𝔹 → Prop, (∃ x, G(x)) ∧ (∀ x, G(x) ⟶ ∃ y, C(y) ∧ O(y)) ∧ ¬ (∀ x, G(x) ⟶
O(x))
```

[Lean 4 · opinionAndForce](../../corpus/chapters/Hume.lean#L128)

```lean
theorem opinionAndForce :
    ∃ G C O : Bool → Prop, (∃ x, G x) ∧
      (∀ x, G x → ∃ y, C y ∧ O y) ∧ ¬ (∀ x, G x → O x)
```

## HUM-015

**Five more pounds for everyone**

David Hume · Political Discourses. Of Interest · [Of Interest, the overnight gift (In 9)](<https://www.gutenberg.org/cache/epub/59792/pg59792.txt#:~:text=any%20more%20lenders>)

> any more lenders

*Model with fixed counts on each side of the loan market*

M money · B borrowers · L lenders · r interest index

**Formal logic**

```text
∀ (W : 𝒰) (M B L : W → ℕ) (r : ℕ → ℕ → ℕ) (x y : W), 2 * M(x) < M(y) ⟶ B(x) = B(y) ⟶
L(x) = L(y) ⟶ ¬ (∀ i j, M(i) < M(j) ⟶ r(B(j),L(j)) < r(B(i),L(i)))
```

[Lean 4 · moneyAndInterest](../../corpus/chapters/Hume.lean#L136)

```lean
theorem moneyAndInterest {W : Type} (M B L : W → Nat) (r : Nat → Nat → Nat)
    (x y : W) (more : 2 * M x < M y) (borrowers : B x = B y)
    (lenders : L x = L y) :
    ¬ (∀ i j, M i < M j → r (B j) (L j) < r (B i) (L i))
```

## HUM-016

**The number of authors and their discernible attributes**

David Hume · The Natural History of Religion · [1757, II, ¶2 (NHR 2.2)](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/nhr/1757.mit>)

> without any distinction of attributes or operations

*Reconstruction*

A putative authors · s recorded powers and roles · P record predicate

**Formal logic**

```text
∀ (A X : 𝒰) (s : A → X), (∀ x y, s(x) = s(y)) ↔ (∀ P : X → Prop, ∀ x y, P(s(x)) ↔
P(s(y)))
```

[Lean 4 · indistinguishableRoles](../../corpus/chapters/Hume.lean#L146)

```lean
theorem indistinguishableRoles {A X : Type} (s : A → X) :
    (∀ x y, s x = s y) ↔ (∀ P : X → Prop, ∀ x y, P (s x) ↔ P (s y))
```

## HUM-017

**Adam and the motion of the second ball**

David Hume · An Abstract of a Book Lately Published · [1740, ¶11 (A 11)](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/a/1740.mit>)

> the second ball

*Conditional inference*

C conceivability · P possibility · E motion of second ball · I inference from ideas · D demonstration

**Formal logic**

```text
∀ (X : 𝒰) (C P E : X → Prop) (I D : Prop), (∃ x, C(x) ∧ ¬ E(x)) ⟶ (∀ x, C(x) ⟶ P(x))
⟶ (I ⟶ D) ⟶ (D ⟶ ∀ x, P(x) ⟶ E(x)) ⟶ ¬ D ∧ ¬ I
```

[Lean 4 · adamWithoutExperience](../../corpus/chapters/Hume.lean#L155)

```lean
theorem adamWithoutExperience {X : Type} (C P E : X → Prop) (I D : Prop)
    (conceivable : ∃ x, C x ∧ ¬ E x)
    (possibility : ∀ x, C x → P x)
    (reasonAlone : I → D)
    (demonstration : D → ∀ x, P x → E x) :
    ¬ D ∧ ¬ I
```

## HUM-018

**Two reports about Sancho’s cask**

David Hume · Of the Standard of Taste · [1757, Sancho episode and following paragraph](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/st/1757.mit>)

> an old key with a leathern thong

*Countermodel*

R report of a taste by a taster · two tasters and two notes

**Formal logic**

```text
∃ R : 𝔹 → 𝔹 → Prop, (∀ q, ∃ j, R(j,q)) ∧ ¬ (∃ j, ∀ q, R(j,q))
```

[Lean 4 · jointReports](../../corpus/chapters/Hume.lean#L166)

```lean
theorem jointReports :
    ∃ R : Bool → Bool → Prop, (∀ q, ∃ j, R j q) ∧ ¬ (∃ j, ∀ q, R j q)
```

## HUM-019

**A forecast based only on the past**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II, Selby-Bigge §§29–32](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20future%20will%20resemble%20the%20past>)

> the future will resemble the past

*Countermodel*

h history · successes(n,h) nourishment at every trial before n · guess forecast invariant on identical prefixes

Uses [HUM-005](#hum-005)

**Formal logic**

```text
∀ (n : ℕ) (guess : (ℕ → 𝔹) → 𝔹), (∀ f g, (∀ i, i < n ⟶ f(i) = g(i)) ⟶ guess(f) =
guess(g)) ⟶ ∃ h, successes(n,h) ∧ guess(h) ≠ h(n)
```

[Lean 4 · noCertainForecast](../../corpus/chapters/Hume.lean#L176)

```lean
theorem noCertainForecast (n : Nat) (guess : (Nat → Bool) → Bool)
    (depends : ∀ f g, (∀ i, i < n → f i = g i) → guess f = guess g) :
    ∃ h, successes n h ∧ guess h ≠ h n
```

## HUM-020

**Shared expectation with contrary outcomes**

David Hume · An Enquiry Concerning Human Understanding · [V, Part I, Selby-Bigge §§36–38](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20mind%20is%20carried%20by%20custom>)

> the mind is carried by custom

*Conditional model*

D acquired disposition · Q present cue · expect response · successes(n,h) all trials before n positive

Uses [HUM-005](#hum-005)

**Formal logic**

```text
∀ (n : ℕ) (D Q : (ℕ → 𝔹) → Prop) (expect : (ℕ → 𝔹) → 𝔹), (∀ h, successes(n,h) ⟶ D(h)
∧ Q(h)) ⟶ (∀ h, D(h) ⟶ Q(h) ⟶ expect(h) = true) ⟶ ∃ f g, successes(n,f) ∧
successes(n,g) ∧ expect(f) = true ∧ expect(g) = true ∧ f(n) = true ∧ g(n) = false
```

[Lean 4 · expectationWithoutSuccess](../../corpus/chapters/Hume.lean#L189)

```lean
theorem expectationWithoutSuccess (n : Nat) (D Q : (Nat → Bool) → Prop)
    (expect : (Nat → Bool) → Bool)
    (circumstances : ∀ h, successes n h → D h ∧ Q h)
    (custom : ∀ h, D h → Q h → expect h = true) :
    ∃ f g, successes n f ∧ successes n g ∧ expect f = true ∧
      expect g = true ∧ f n = true ∧ g n = false
```

## HUM-021

**An expectation cannot determine the event**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II and V, Part I, Selby-Bigge §§32, 38](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=to%20expect%20heat%20or%20cold>)

> to expect heat or cold

*Joint consequence*

D acquired disposition · Q present cue · E expectation · r decoder of the outcome from expectation

Uses [HUM-020](#hum-020)

**Formal logic**

```text
∀ (n : ℕ) (D Q : (ℕ → 𝔹) → Prop) (E : (ℕ → 𝔹) → 𝔹), (∀ h, successes(n,h) ⟶ D(h) ∧
Q(h)) ⟶ (∀ h, D(h) ⟶ Q(h) ⟶ E(h) = true) ⟶ ¬ ∃ r : 𝔹 → 𝔹, ∀ h, successes(n,h) ⟶
r(E(h)) = h(n)
```

[Lean 4 · expectationAndEvent](../../corpus/chapters/Hume.lean#L203)

```lean
theorem expectationAndEvent (n : Nat) (D Q : (Nat → Bool) → Prop)
    (E : (Nat → Bool) → Bool)
    (fixed : ∀ h, successes n h → D h ∧ Q h)
    (custom : ∀ h, D h → Q h → E h = true) :
    ¬ ∃ r : Bool → Bool, ∀ h, successes n h → r (E h) = h n
```

## HUM-022

**Preference requires some concern for the end**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, paragraph beginning “But though reason”](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=end%20totally%20indifferent%20to%20us>)

> end totally indifferent to us

*Conditional inference*

A actions · Z ends · U tendency to promote an end · C concern · P preference on grounds of utility

**Formal logic**

```text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop), (∀ a, (∀ z, U(a,z) ⟶ ¬
C(z)) ⟶ ¬ P(a)) ⟶ ∀ a, P(a) ⟶ ∃ z, U(a,z) ∧ C(z)
```

[Lean 4 · concernForEnds](../../corpus/chapters/Hume.lean#L218)

```lean
theorem concernForEnds {A Z : Type} (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop)
    (indifferent : ∀ a, (∀ z, U a z → ¬ C z) → ¬ P a) :
    ∀ a, P a → ∃ z, U a z ∧ C z
```

## HUM-023

**Agreement about tendencies and disagreement in preference**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, same paragraph on reason and humanity](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=a%20preference%20to%20the%20useful>)

> a preference to the useful

*Comparison of observers*

U common assessment of tendencies · C, D concern for ends · P, Q preferences on grounds of utility · a action

Uses [HUM-022](#hum-022)

**Formal logic**

```text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C D : Z → Prop) (P Q : A → Prop) (a : A), (∀ x, (∀
z, U(x,z) ⟶ ¬ C(z)) ⟶ ¬ P(x)) ⟶ (∀ x, (∀ z, U(x,z) ⟶ ¬ D(z)) ⟶ ¬ Q(x)) ⟶ P(a) ⟶ (∀
z, U(a,z) ⟶ ¬ D(z)) ⟶ (∃ z, U(a,z) ∧ C(z) ∧ ¬ D(z)) ∧ P ≠ Q
```

[Lean 4 · sharedAssessment](../../corpus/chapters/Hume.lean#L227)

```lean
theorem sharedAssessment {A Z : Type} (U : A → Z → Prop) (C D : Z → Prop)
    (P Q : A → Prop) (a : A)
    (i : ∀ x, (∀ z, U x z → ¬ C z) → ¬ P x)
    (j : ∀ x, (∀ z, U x z → ¬ D z) → ¬ Q x)
    (p : P a) (d : ∀ z, U a z → ¬ D z) :
    (∃ z, U a z ∧ C z ∧ ¬ D z) ∧ P ≠ Q
```
