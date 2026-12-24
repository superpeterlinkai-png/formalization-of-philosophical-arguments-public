# David Hume

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Argument structure](../STRUCTURE.md) · [Proof dependencies](../STRUCTURE.md#proof-dependencies)

[HUM-001](#hum-001) · [HUM-002](#hum-002) · [HUM-003](#hum-003) · [HUM-004](#hum-004) · [HUM-005](#hum-005) · [HUM-006](#hum-006) · [HUM-007](#hum-007) · [HUM-008](#hum-008)

[HUM-009](#hum-009) · [HUM-010](#hum-010) · [HUM-011](#hum-011) · [HUM-012](#hum-012) · [HUM-013](#hum-013) · [HUM-014](#hum-014) · [HUM-015](#hum-015) · [HUM-016](#hum-016)

[HUM-017](#hum-017) · [HUM-018](#hum-018) · [HUM-019](#hum-019) · [HUM-020](#hum-020) · [HUM-021](#hum-021) · [HUM-022](#hum-022) · [HUM-023](#hum-023)

## HUM-001

**The impression required for an invariant self**

David Hume · A Treatise of Human Nature · [I.iv.6, ¶2 (T 1.4.6.2)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=no%20impression%20constant%20and%20invariable>)

Pleasure gives way to pain and joy to grief. Hume asks which impression could supply an idea of a self supposed to remain the same throughout life. The matching premise requires that very constancy of the originating impression. The conclusion concerns the idea of a self so conceived.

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

A passion can accompany a false supposition about an object or a mistake about the means to an end. Hume locates the error in the accompanying judgment. The first premise makes those grounds exhaustive for calling the passion unreasonable, a use of the term Hume himself qualifies.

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

**Tracing the introduction of an ought**

David Hume · A Treatise of Human Nature · [III.i.1, final paragraph (T 3.1.1.27)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=some%20new%20relation%20or%20affirmation>)

Hume notices a change in the propositions of moral arguments and asks the writer to explain how the new relation is deduced. Mark each occurrence of ought or ought not and trace the cited lines backwards from the conclusion. If no initial premise carries the mark, one reaches a marked step whose immediate grounds all lack it. The theorem locates a step needing explanation. Its validity remains open.

> some new relation or affirmation

*Conditional reconstruction of an argument in numbered lines*

O marked line · uses(i,j) line i cites line j · n conclusion · Cited(uses,n,i) i is n or reached by following citations from n

**Formal logic**

```text
∀ (O : ℕ → Prop) (uses : ℕ → ℕ → Prop) (n : ℕ), O(n) ⟶ (∀ i j, uses(i,j) ⟶ j < i) ⟶
(∀ i, O(i) ⟶ ∃ j, uses(i,j)) ⟶ ∃ i, Cited(uses,n,i) ∧ O(i) ∧ (∃ j, uses(i,j)) ∧ ∀ j,
uses(i,j) ⟶ ¬ O(j)
```

[Lean 4 · traceOught](../../corpus/chapters/Hume.lean#L32)

```lean
theorem traceOught (O : Nat → Prop) (uses : Nat → Nat → Prop) (n : Nat)
    (last : O n) (order : ∀ i j, uses i j → j < i)
    (noInitialOught : ∀ i, O i → ∃ j, uses i j) :
    ∃ i, Cited uses n i ∧ O i ∧ (∃ j, uses i j) ∧ ∀ j, uses i j → ¬ O j
```

## HUM-004

**The missing shade and the universal copy claim**

David Hume · An Enquiry Concerning Human Understanding · [II, Selby-Bigge §16 (EHU 2.8)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=one%20particular%20shade%20of%20blue>)

The gap in an ordered series of blues lets a viewer imagine a shade never seen. Hume allows the exception and keeps his general maxim for ordinary use. The unseen idea defeats the unrestricted claim. Proving uniqueness would require the further premise about every other idea named rest.

> one particular shade of blue

*Conditional inference*

I available idea · S prior sensation · a missing shade

**Formal logic**

```text
∀ (X : 𝒰) (I S : X → Prop) (a : X), I(a) ⟶ ¬ S(a) ⟶ (∀ x, x ≠ a ⟶ I(x) ⟶ S(x)) ⟶ ¬
(∀ x, I(x) ⟶ S(x)) ∧ (∀ x y, (I(x) ∧ ¬ S(x)) ⟶ (I(y) ∧ ¬ S(y)) ⟶ x = y)
```

[Lean 4 · oneMissingShade](../../corpus/chapters/Hume.lean#L45)

```lean
theorem oneMissingShade {X : Type} (I S : X → Prop) (a : X)
    (made : I a) (unseen : ¬ S a) (rest : ∀ x, x ≠ a → I x → S x) :
    ¬ (∀ x, I x → S x) ∧
    (∀ x y, (I x ∧ ¬ S x) → (I y ∧ ¬ S y) → x = y)
```

## HUM-005

**Bread and the next observation**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II, Selby-Bigge §§29–32, especially EHU 4.21](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20future%20will%20resemble%20the%20past>)

A loaf with familiar colour and consistency prompts the expectation of nourishment. Hume asks what warrants attributing the same powers to it. Two histories agree on every trial so far and differ at the next. Allowing both histories tests what finite experience supplies before any assumption of uniformity.

> the future will resemble the past

*Countermodel*

f, g histories of nourishment · n first unobserved trial

**Formal logic**

```text
∀ n : ℕ, ∃ f g : ℕ → 𝔹, (∀ i, i < n ⟶ f(i) = true ∧ g(i) = true) ∧ f(n) = true ∧
g(n) = false
```

[Lean 4 · finitePast](../../corpus/chapters/Hume.lean#L56)

```lean
theorem finitePast (n : Nat) :
    ∃ f g : Nat → Bool, (∀ i, i < n → f i = true ∧ g i = true) ∧
      f n = true ∧ g n = false
```

## HUM-006

**Regular succession and customary transition**

David Hume · An Enquiry Concerning Human Understanding · [VII, Part II, Selby-Bigge §60 (EHU 7.29)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=by%20a%20customary%20transition>)

Hume gives two descriptions of a cause after noting our lack of access to the tie between events. One considers succession across similar instances, the other the passage of thought on seeing the cause. The models vary the two regularities independently while retaining the actual succession. Whether experience couples them is a further question.

> by a customary transition

*Countermodel with independently variable thought and succession*

F effect follows · T thought passes to effect · false observed instance · regular, customary defined in the Lean text

**Formal logic**

```text
(∃ F T, regular(F) ∧ ¬ customary(F,T)) ∧ (∃ F T, customary(F,T) ∧ ¬ regular(F))
```

[Lean 4 · twoDefinitions](../../corpus/chapters/Hume.lean#L68)

```lean
theorem twoDefinitions :
    (∃ F T, regular F ∧ ¬ customary F T) ∧
    (∃ F T, customary F T ∧ ¬ regular F)
```

## HUM-007

**Testimony to miracles and residual force**

David Hume · An Enquiry Concerning Human Understanding · [X, Part I, Selby-Bigge §91 (EHU 10.13)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=a%20mutual%20destruction%20of%20arguments>)

When a witness reports a resurrection, Hume weighs the marvel of false testimony against that of the event. The calculation represents the force left in favour of the testimony after deduction. Its whole-number scale and truncation at zero are choices for measuring one side of the comparison.

> a mutual destruction of arguments

*Reconstruction*

f anomaly of false testimony · m anomaly of the miracle · natural subtraction truncated at zero

**Formal logic**

```text
∀ f m : ℕ, (0 < f - m ↔ m < f) ∧ (m ≤ f ⟶ f - m + m = f)
```

[Lean 4 · residualForce](../../corpus/chapters/Hume.lean#L77)

```lean
theorem residualForce (f m : Nat) :
    (0 < f - m ↔ m < f) ∧ (m ≤ f → f - m + m = f)
```

## HUM-008

**The circumstances of justice**

David Hume · An Enquiry Concerning the Principles of Morals · [III, Part I (EPM 3.12)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=extreme%20abundance%20or%20extreme%20necessity>)

Hume varies both material circumstances and human dispositions to see when rules of justice cease to serve the public. This argument takes just the cases of extreme abundance and extreme need. The premise connecting loss of utility to suspension of obligation carries the normative inference.

> extreme abundance or extreme necessity

*Conditional inference*

A extreme abundance · N extreme necessity · U public utility · O obligation of justice

**Formal logic**

```text
∀ (W : 𝒰) (A N U O : W → Prop), (∀ w, A(w) ∨ N(w) ⟶ ¬ U(w)) ⟶ (∀ w, ¬ U(w) ⟶ ¬ O(w))
⟶ ∀ w, O(w) ⟶ ¬ A(w) ∧ ¬ N(w)
```

[Lean 4 · conditionsOfJustice](../../corpus/chapters/Hume.lean#L82)

```lean
theorem conditionsOfJustice {W : Type} (A N U O : W → Prop)
    (extremes : ∀ w, A w ∨ N w → ¬ U w)
    (dependence : ∀ w, ¬ U w → ¬ O w) :
    ∀ w, O w → ¬ A w ∧ ¬ N w
```

## HUM-009

**A terminal object of desire**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, argument V (EPM App. 1.18–20)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=the%20ultimate%20ends%20of%20human%20actions>)

Exercise may be sought for health, health to avoid pain or to pursue a calling. Hume follows these answers until the desire for an end supplies the stopping point. A decreasing natural number imposes termination on each chain considered here. The proof therefore tests the consequence of his rejection of an endless regress.

> the ultimate ends of human actions

*Reconstruction*

D desired ends · I intrinsic ends · r descending rank

**Formal logic**

```text
∀ (X : 𝒰) (D I : X → Prop) (r : X → ℕ), (∃ x, D(x)) ⟶ (∀ x, D(x) ⟶ I(x) ∨ ∃ y, D(y)
∧ r(y) < r(x)) ⟶ ∃ x, D(x) ∧ I(x)
```

[Lean 4 · chainOfEnds](../../corpus/chapters/Hume.lean#L91)

```lean
theorem chainOfEnds {X : Type} (D I : X → Prop) (r : X → Nat)
    (start : ∃ x, D x)
    (step : ∀ x, D x → I x ∨ ∃ y, D y ∧ r y < r x) :
    ∃ x, D x ∧ I x
```

## HUM-010

**The vault and the benefit of a system**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix III (EPM App. 3.5)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=the%20building%20of%20a%20vault>)

Each stone would fall alone. The vault stands through mutual support. Hume uses this image to explain how the public benefit of justice can depend on general observance. The model uses two supporting parts to exhibit a benefit absent from either part in isolation.

> the building of a vault

*Countermodel*

X, Y sets of stones · S structural support

**Formal logic**

```text
∃ S : (𝔹 → Prop) → Prop, (∀ X Y : 𝔹 → Prop, (∀ i, X(i) ⟶ Y(i)) ⟶ S(X) ⟶ S(Y)) ∧ S((λ
_ ↦ True)) ∧ ∀ b, ¬ S((λ i ↦ i = b))
```

[Lean 4 · vault](../../corpus/chapters/Hume.lean#L106)

```lean
theorem vault :
    ∃ S : (Bool → Prop) → Prop,
      (∀ X Y : Bool → Prop, (∀ i, X i → Y i) → S X → S Y) ∧
      S (fun _ => True) ∧ ∀ b, ¬ S (fun i => i = b)
```

## HUM-011

**How far the inference from houses can travel**

David Hume · Dialogues Concerning Natural Religion · [Part II, Philo (DNR 2.8)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=an%20architect%20or%20builder>)

Philo grants the experienced connection between houses and builders. The likeness of the universe to a house leaves room for conjecture. Requiring every predicate of observed houses to transfer would force the universe itself into that class. This tests a particularly demanding standard of transfer and leaves degrees of resemblance open.

> an architect or builder

*Test of unrestricted transfer*

H observed houses · B unrestricted predicate · u universe

**Formal logic**

```text
∀ (X : 𝒰) (H : X → Prop) (u : X), (∀ B : X → Prop, (∀ x, H(x) ⟶ B(x)) ⟶ B(u)) ↔ H(u)
```

[Lean 4 · limitsOfTransfer](../../corpus/chapters/Hume.lean#L115)

```lean
theorem limitsOfTransfer {X : Type} (H : X → Prop) (u : X) :
    (∀ B : X → Prop, (∀ x, H x → B x) → B u) ↔ H u
```

## HUM-012

**Dividing the tasks of design**

David Hume · Dialogues Concerning Natural Religion · [Part V, Philo (DNR 5.8)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=to%20prove%20the%20unity%20of%20the%20Deity>)

Philo points to the many people who build a house or ship together. The model assigns each task to a designer and compares a single designer with a division of labour. Both arrangements cover all tasks. The example leaves the coordination of their designs unspecified.

> to prove the unity of the Deity

*Countermodel*

P, Q assignments of agents to tasks · covered task coverage · sole unique assignment to one agent

**Formal logic**

```text
(∃ P, covered(P) ∧ sole(P)) ∧ (∃ Q, covered(Q) ∧ ¬ sole(Q))
```

[Lean 4 · onePlan](../../corpus/chapters/Hume.lean#L123)

```lean
theorem onePlan :
    (∃ P, covered P ∧ sole P) ∧ (∃ Q, covered Q ∧ ¬ sole Q)
```

## HUM-013

**Philo on willingness and the power to prevent an evil**

David Hume · Dialogues Concerning Natural Religion · [Part X, Philo on Epicurus (DNR 10.24–25)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=whence%20then%20is%20evil%3F>)

Philo recalls the questions of Epicurus about the power and willingness to prevent evil. Given an evil that occurs, granting either capacity or willingness excludes the other if their conjunction guarantees prevention. The guarantee makes explicit the inference at issue in the final question. Judgments about divine character require further grounds.

> whence then is evil?

*Conditional inference*

A ability to prevent this evil · W willingness to prevent it · E its occurrence

**Formal logic**

```text
∀ (A W E : Prop), E ⟶ (A ⟶ W ⟶ ¬ E) ⟶ (W ⟶ ¬ A) ∧ (A ⟶ ¬ W) ∧ ¬ (A ∧ W)
```

[Lean 4 · evilAndPrevention](../../corpus/chapters/Hume.lean#L133)

```lean
theorem evilAndPrevention (A W E : Prop)
    (actual : E) (effective : A → W → ¬ E) :
    (W → ¬ A) ∧ (A → ¬ W) ∧ ¬ (A ∧ W)
```

## HUM-014

**Whose opinion sustains coercive rule?**

David Hume · Essays. Of the First Principles of Government · [Of the First Principles of Government, ¶1](<https://www.gutenberg.org/cache/epub/36120/pg36120.txt#:~:text=support%20them%20but%20opinion>)

The ruler may command subjects against their inclination and still rely on the opinion of the soldiers who enforce his orders. The example allows those roles to be filled by different people. It demonstrates how support among the enforcers can coexist with dissent among the governed.

> support them but opinion

*Countermodel*

G governed member · C holder of coercive force · O opinion supporting rule

**Formal logic**

```text
∃ G C O : 𝔹 → Prop, (∃ x, G(x)) ∧ (∀ x, G(x) ⟶ ∃ y, C(y) ∧ O(y)) ∧ ¬ (∀ x, G(x) ⟶
O(x))
```

[Lean 4 · opinionAndForce](../../corpus/chapters/Hume.lean#L140)

```lean
theorem opinionAndForce :
    ∃ G C O : Bool → Prop, (∃ x, G x) ∧
      (∀ x, G x → ∃ y, C y ∧ O y) ∧ ¬ (∀ x, G x → O x)
```

## HUM-015

**Five more pounds for everyone**

David Hume · Political Discourses. Of Interest · [Of Interest, three circumstances of interest and the overnight gift (In 9)](<https://www.gutenberg.org/cache/epub/59792/pg59792.txt#:~:text=any%20more%20lenders>)

Hume imagines five pounds added overnight to every pocket without an immediate change in interest. Earlier he names the demand for loans, available wealth and profits from commerce. Holding these conditions fixed isolates the increase in money. The model assumes a common rate rule for the two situations and leaves later effects on trade open.

> any more lenders

*Comparison with fixed credit conditions and commercial profits*

M money · D loan demand · L wealth available to lend · P commercial profits · r rate rule on whole-number indices

**Formal logic**

```text
∀ (W : 𝒰) (M D L P : W → ℕ) (r : ℕ → ℕ → ℕ → ℕ) (x y : W), 2 * M(x) < M(y) ⟶ D(x) =
D(y) ⟶ L(x) = L(y) ⟶ P(x) = P(y) ⟶ r(D(x),L(x),P(x)) = r(D(y),L(y),P(y)) ∧ ¬ (∀ i j,
M(i) < M(j) ⟶ r(D(j),L(j),P(j)) < r(D(i),L(i),P(i)))
```

[Lean 4 · moneyAndInterest](../../corpus/chapters/Hume.lean#L149)

```lean
theorem moneyAndInterest {W : Type} (M D L P : W → Nat) (r : Nat → Nat → Nat → Nat)
    (x y : W) (more : 2 * M x < M y) (demand : D x = D y)
    (supply : L x = L y) (profits : P x = P y) :
    r (D x) (L x) (P x) = r (D y) (L y) (P y) ∧
    ¬ (∀ i j, M i < M j → r (D j) (L j) (P j) < r (D i) (L i) (P i))
```

## HUM-016

**The number of authors and their discernible attributes**

David Hume · The Natural History of Religion · [1757, II, ¶2 (NHR 2.2)](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/nhr/1757.mit>)

Hume asks what the supposition of several authors adds when their attributes and operations cannot be distinguished. If the recorded roles coincide, every test of those roles agrees. In the converse direction the proof uses equality with a particular recorded role as a test. Several bearers can still share that role.

> without any distinction of attributes or operations

*Reconstruction*

A putative authors · s recorded powers and roles · P record predicate

**Formal logic**

```text
∀ (A X : 𝒰) (s : A → X), (∀ x y, s(x) = s(y)) ↔ (∀ P : X → Prop, ∀ x y, P(s(x)) ↔
P(s(y)))
```

[Lean 4 · indistinguishableRoles](../../corpus/chapters/Hume.lean#L163)

```lean
theorem indistinguishableRoles {A X : Type} (s : A → X) :
    (∀ x y, s x = s y) ↔ (∀ P : X → Prop, ∀ x y, P (s x) ↔ P (s y))
```

## HUM-017

**Adam and the motion of the second ball**

David Hume · An Abstract of a Book Lately Published · [1740, ¶11 (A 11)](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/a/1740.mit>)

Adam sees one ball strike another. Hume asks what a comparison of ideas alone could teach him about the second ball. A conceivable alternative counts here as metaphysically possible. That premise rules out a demonstration of the expected motion and thereby blocks the proposed inference from ideas alone.

> the second ball

*Conditional inference*

C conceivability · P possibility · E motion of second ball · I inference from ideas · D demonstration

**Formal logic**

```text
∀ (X : 𝒰) (C P E : X → Prop) (I D : Prop), (∃ x, C(x) ∧ ¬ E(x)) ⟶ (∀ x, C(x) ⟶ P(x))
⟶ (I ⟶ D) ⟶ (D ⟶ ∀ x, P(x) ⟶ E(x)) ⟶ ¬ D ∧ ¬ I
```

[Lean 4 · adamWithoutExperience](../../corpus/chapters/Hume.lean#L172)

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

One of Sancho’s kinsmen reports leather and the other iron. The key and thong account for both reports. A record of just these two reports covers both notes although neither report names both. Silence about a note leaves the taster’s capacity to detect it undecided.

> an old key with a leathern thong

*Model of the two recorded verdicts*

R report of a taste by a taster · two tasters and two notes

**Formal logic**

```text
∃ R : 𝔹 → 𝔹 → Prop, (∀ q, ∃ j, R(j,q)) ∧ ¬ (∃ j, ∀ q, R(j,q))
```

[Lean 4 · jointReports](../../corpus/chapters/Hume.lean#L183)

```lean
theorem jointReports :
    ∃ R : Bool → Bool → Prop, (∀ q, ∃ j, R j q) ∧ ¬ (∃ j, ∀ q, R j q)
```

## HUM-019

**A forecast based only on the past**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II, Selby-Bigge §§29–32](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20future%20will%20resemble%20the%20past>)

Hume asks how experience could establish the very uniformity on which inferences from it depend. Consider a prediction rule allowed to use every previous trial. On the two continuations from HUM-005 it must issue the same forecast. At least one continuation defeats any guarantee of success.

> the future will resemble the past

*Countermodel*

h history · successes(n,h) nourishment at every trial before n · guess forecast invariant on identical prefixes

Uses [HUM-005](#hum-005)

**Formal logic**

```text
∀ (n : ℕ) (guess : (ℕ → 𝔹) → 𝔹), (∀ f g, (∀ i, i < n ⟶ f(i) = g(i)) ⟶ guess(f) =
guess(g)) ⟶ ∃ h, successes(n,h) ∧ guess(h) ≠ h(n)
```

[Lean 4 · noCertainForecast](../../corpus/chapters/Hume.lean#L193)

```lean
theorem noCertainForecast (n : Nat) (guess : (Nat → Bool) → Bool)
    (depends : ∀ f g, (∀ i, i < n → f i = g i) → guess f = guess g) :
    ∃ h, successes n h ∧ guess h ≠ h n
```

## HUM-020

**Shared expectation with contrary outcomes**

David Hume · An Enquiry Concerning Human Understanding · [V, Part I, Selby-Bigge §§36–38](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20mind%20is%20carried%20by%20custom>)

Repeated conjunction and a fresh impression of flame bring the thought of heat to mind. The model holds the disposition and the present cue fixed across two continuations of the observed history. Those conditions are supplied separately since the number of previous trials alone says little about the formation of a habit.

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

[Lean 4 · expectationWithoutSuccess](../../corpus/chapters/Hume.lean#L206)

```lean
theorem expectationWithoutSuccess (n : Nat) (D Q : (Nat → Bool) → Prop)
    (expect : (Nat → Bool) → Bool)
    (circumstances : ∀ h, successes n h → D h ∧ Q h)
    (custom : ∀ h, D h → Q h → expect h = true) :
    ∃ f g, successes n f ∧ successes n g ∧ expect f = true ∧
      expect g = true ∧ f n = true ∧ g n = false
```

## HUM-021

**Can the expectation alone identify the next outcome?**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II and V, Part I, Selby-Bigge §§32, 38](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=to%20expect%20heat%20or%20cold>)

Section V explains why an expectation arises. Section IV asks what warrants the inference about the event. Combining these questions, the model tests whether the expectation alone identifies the next outcome. The two continuations in HUM-020 give the same expectation and different outcomes.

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

[Lean 4 · expectationAndEvent](../../corpus/chapters/Hume.lean#L220)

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

Knowledge of usefulness tells us which end an action tends to promote. Hume observes that complete indifference to the end would leave us indifferent to the means on that account. Applying this condition to all the relevant ends yields a necessary condition for a preference grounded in utility.

> end totally indifferent to us

*Conditional inference*

A actions · Z ends · U tendency to promote an end · C concern · P preference on grounds of utility

**Formal logic**

```text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop), (∀ a, (∀ z, U(a,z) ⟶ ¬
C(z)) ⟶ ¬ P(a)) ⟶ ∀ a, P(a) ⟶ ∃ z, U(a,z) ∧ C(z)
```

[Lean 4 · concernForEnds](../../corpus/chapters/Hume.lean#L235)

```lean
theorem concernForEnds {A Z : Type} (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop)
    (indifferent : ∀ a, (∀ z, U a z → ¬ C z) → ¬ P a) :
    ∀ a, P a → ∃ z, U a z ∧ C z
```

## HUM-023

**Agreement about tendencies and disagreement in preference**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, same paragraph on reason and humanity](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=a%20preference%20to%20the%20useful>)

Hume assigns the discernment of tendencies to reason and the preference for public benefit to humanity. The comparison introduces a second observer indifferent to every end served by an action. Given the first observer’s preference on grounds of utility, the difference can be traced to an end that matters to that observer.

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

[Lean 4 · sharedAssessment](../../corpus/chapters/Hume.lean#L244)

```lean
theorem sharedAssessment {A Z : Type} (U : A → Z → Prop) (C D : Z → Prop)
    (P Q : A → Prop) (a : A)
    (i : ∀ x, (∀ z, U x z → ¬ C z) → ¬ P x)
    (j : ∀ x, (∀ z, U x z → ¬ D z) → ¬ Q x)
    (p : P a) (d : ∀ z, U a z → ¬ D z) :
    (∃ z, U a z ∧ C z ∧ ¬ D z) ∧ P ≠ Q
```
