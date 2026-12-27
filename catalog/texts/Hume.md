# David Hume

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Argument structure](../STRUCTURE.md) · [Proof dependencies](../STRUCTURE.md#proof-dependencies)

[HUM-001](#hum-001) · [HUM-002](#hum-002) · [HUM-003](#hum-003) · [HUM-004](#hum-004) · [HUM-005](#hum-005) · [HUM-006](#hum-006) · [HUM-007](#hum-007) · [HUM-008](#hum-008)

[HUM-009](#hum-009) · [HUM-010](#hum-010) · [HUM-011](#hum-011) · [HUM-012](#hum-012) · [HUM-013](#hum-013) · [HUM-014](#hum-014) · [HUM-015](#hum-015) · [HUM-016](#hum-016)

[HUM-017](#hum-017) · [HUM-018](#hum-018) · [HUM-019](#hum-019) · [HUM-020](#hum-020) · [HUM-021](#hum-021) · [HUM-022](#hum-022) · [HUM-023](#hum-023)

## HUM-001

**The impression required for an invariant self**

David Hume · A Treatise of Human Nature · [I.iv.6, ¶2 (T 1.4.6.2)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=no%20impression%20constant%20and%20invariable>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-001) · [本章](../../corpus/systems/Hume.md)

Pleasure gives way to pain and joy to grief. Hume asks which impression could supply an idea of a self supposed to remain the same throughout life. The matching premise requires that very constancy of the originating impression. The conclusion concerns the idea of a self so conceived.

> no impression constant and invariable

*Conditional inference*

A idea of the invariant self · D originating impression · C unchanged presence at a time

**Formal logic**

```text
∀ (I T : 𝒰) (A : Prop) (D : I → Prop) (C : I → T → Prop), (A ⟶ ∃ i, D(i)) ⟶ (∀ i,
D(i) ⟶ ∀ t, C(i,t)) ⟶ (∀ i, ∃ t, ¬ C(i,t)) ⟶ ¬ A
```

**Back-translation**

Suppose an idea of an invariant self would come from some impression and every such source would be present unchanged at every time. If each impression fails that test at some time, there can be no such idea.

**Scope of the reconstruction**

The times at which impressions fail can differ. The argument leaves Hume’s subsequent account of the attribution of identity to a sequence of perceptions open.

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

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-002) · [本章](../../corpus/systems/Hume.md)

A passion can accompany the mistaken supposition that an object exists or a mistake about the means to an end. Hume locates the error in the accompanying judgment. The first premise makes those grounds exhaustive for calling the passion unreasonable, a use of the term Hume himself qualifies.

> means insufficient for the end

*Conditional inference*

U unreasonable passion · S accompanying judgment · F supposing a nonexistent object to exist · M ineffective means

**Formal logic**

```text
∀ (J : 𝒰) (U : Prop) (S F M : J → Prop), (U ⟶ ∃ j, S(j) ∧ (F(j) ∨ M(j))) ⟶ (∀ j,
S(j) ⟶ ¬ F(j) ∧ ¬ M(j)) ⟶ ¬ U
```

**Back-translation**

Suppose that calling the passion unreasonable requires some accompanying judgment to involve a mistake about the existence of its object or a mistake about means. If each accompanying judgment avoids both mistakes, that charge fails.

**Scope of the reconstruction**

The restriction on grounds for criticism is a premise. The theorem offers no positive rational endorsement of a passion.

[Lean 4 · passionAndJudgment](../../corpus/chapters/Hume.lean#L18)

```lean
theorem passionAndJudgment {J : Type} (U : Prop) (S F M : J → Prop)
    (restriction : U → ∃ j, S j ∧ (F j ∨ M j))
    (sound : ∀ j, S j → ¬ F j ∧ ¬ M j) : ¬ U
```

## HUM-003

**Tracing the introduction of an ought**

David Hume · A Treatise of Human Nature · [III.i.1, final paragraph (T 3.1.1.27)](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt#:~:text=some%20new%20relation%20or%20affirmation>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-003) · [本章](../../corpus/systems/Hume.md)

Hume notices a change in the propositions of moral arguments and asks the writer to explain how the new relation is deduced. Mark each occurrence of ought or ought not and trace the cited lines backwards from the conclusion. If no initial premise carries the mark, one reaches a marked step whose immediate grounds all lack it. The theorem locates a step needing explanation. Its validity remains open.

> some new relation or affirmation

*Conditional reconstruction of an argument in numbered lines*

O occurrence of ought or ought not · uses(i,j) line i cites j · n conclusion · Cited(uses,n,i) i is n or reachable by following citations back from n

**Formal logic**

```text
∀ (O : ℕ → Prop) (uses : ℕ → ℕ → Prop) (n : ℕ), O(n) ⟶ (∀ i j, Cited(uses,n,i) ⟶
uses(i,j) ⟶ j < i) ⟶ (∀ i, Cited(uses,n,i) ⟶ O(i) ⟶ ∃ j, uses(i,j)) ⟶ ∃ i,
Cited(uses,n,i) ∧ O(i) ∧ (∃ j, uses(i,j)) ∧ ∀ j, uses(i,j) ⟶ ¬ O(j)
```

**Back-translation**

Start at a line containing an ought. Within its ancestry, including that line, let each citation go to a lower line number and each ought line cite at least one line. Somewhere in this ancestry an ought line cites one or more lines, none of which contains an ought.

**Scope of the reconstruction**

The argument locates at least one step in need of explanation. It neither singles out the first such line in the whole work nor determines whether the inference is defensible. A normative premise quoted elsewhere is irrelevant.

[Lean 4 · traceOught](../../corpus/chapters/Hume.lean#L32)

```lean
theorem traceOught (O : Nat → Prop) (uses : Nat → Nat → Prop) (n : Nat)
    (last : O n) (order : ∀ i j, Cited uses n i → uses i j → j < i)
    (noInitialOught : ∀ i, Cited uses n i → O i → ∃ j, uses i j) :
    ∃ i, Cited uses n i ∧ O i ∧ (∃ j, uses i j) ∧ ∀ j, uses i j → ¬ O j
```

## HUM-004

**The missing shade and the universal copy claim**

David Hume · An Enquiry Concerning Human Understanding · [II, Selby-Bigge §16 (EHU 2.8)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=one%20particular%20shade%20of%20blue>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-004) · [本章](../../corpus/systems/Hume.md)

Hume arranges the other blues in descending order. Can someone with long experience of colour supply the idea of the missing shade by imagination? Hume expects assent and judges the case too singular to alter his general maxim.

> one particular shade of blue

*Conditional inference*

X shades under consideration · I this observer can form the corresponding simple idea · S this observer has previously seen the shade · a missing shade

**Formal logic**

```text
∀ (X : 𝒰) (I S : X → Prop) (a : X), I(a) ⟶ ¬ S(a) ⟶ ¬ (∀ x, I(x) ⟶ S(x)) ∧ ((∀ x, x
≠ a ⟶ I(x) ⟶ S(x)) ⟶ ∀ x y, (I(x) ∧ ¬ S(x)) ⟶ (I(y) ∧ ¬ S(y)) ⟶ x = y)
```

**Back-translation**

If this observer can form the simple idea of a shade never seen, the claim that every such idea requires prior sight of its shade fails. If every other shade the observer can imagine has previously been seen, any two counterexamples coincide.

**Scope of the reconstruction**

Only the second conclusion takes the additional premise about other shades. The model grants the imaginative achievement Hume asks the reader to consider and leaves its psychological mechanism open.

[Lean 4 · oneMissingShade](../../corpus/chapters/Hume.lean#L52)

```lean
theorem oneMissingShade {X : Type} (I S : X → Prop) (a : X)
    (made : I a) (unseen : ¬ S a) :
    ¬ (∀ x, I x → S x) ∧
    ((∀ x, x ≠ a → I x → S x) →
      ∀ x y, (I x ∧ ¬ S x) → (I y ∧ ¬ S y) → x = y)
```

## HUM-005

**Bread and the next observation**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II, Selby-Bigge §§29–32, especially EHU 4.21](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20future%20will%20resemble%20the%20past>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-005) · [本章](../../corpus/systems/Hume.md)

A loaf with familiar colour and consistency prompts the expectation of nourishment. Hume asks what warrants attributing the same powers to it. Two histories agree on every trial so far and differ at the next. Allowing both histories tests what finite experience supplies before any assumption of uniformity.

> the future will resemble the past

*Countermodel*

f, g histories of nourishment · n first unobserved trial

**Formal logic**

```text
∀ n : ℕ, ∃ f g : ℕ → 𝔹, (∀ i, i < n ⟶ f(i) = true ∧ g(i) = true) ∧ f(n) = true ∧
g(n) = false
```

**Back-translation**

For any number of observations, one can give two histories in which every observed loaf nourishes. The next loaf nourishes in one history and fails to do so in the other.

**Scope of the reconstruction**

Allowing arbitrary sequences suspends any uniformity constraint. Neither continuation receives a probability.

[Lean 4 · finitePast](../../corpus/chapters/Hume.lean#L64)

```lean
theorem finitePast (n : Nat) :
    ∃ f g : Nat → Bool, (∀ i, i < n → f i = true ∧ g i = true) ∧
      f n = true ∧ g n = false
```

## HUM-006

**Regular succession and customary transition**

David Hume · An Enquiry Concerning Human Understanding · [VII, Part II, Selby-Bigge §60 (EHU 7.29)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=by%20a%20customary%20transition>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-006) · [本章](../../corpus/systems/Hume.md)

Hume describes what experience makes available when the tie between cause and effect escapes us. Each definition starts with one object followed by another. One then ranges over similar instances and the other over presentations of the cause to a mind.

> by a customary transition

*Unfolding two definitions under a shared observation*

a observed cause · similar instances like a · follows occurrence of a corresponding effect · T occasions · appears presentation of the cause · passes customary transition to the thought of the effect

**Formal logic**

```text
∀ (X T : 𝒰) (a : X) (similar follows : X → Prop) (appears passes : T → Prop),
follows(a) ⟶ (regular(a,similar,follows) ∧ customary(a,follows,appears,passes) ↔ (∀
x, similar(x) ⟶ follows(x)) ∧ (∀ t, appears(t) ⟶ passes(t)))
```

**Back-translation**

Assume a particular object is followed by its effect. Both definitions hold together exactly when every similar instance has a corresponding successor and every presentation of the cause occasions the customary thought of the effect.

**Scope of the reconstruction**

The two universal clauses range over different things. The proof unfolds the definitions. It leaves open how repetition establishes a custom and how the counterfactual formulation bears on succession.

[Lean 4 · twoDefinitions](../../corpus/chapters/Hume.lean#L82)

```lean
theorem twoDefinitions {X T : Type} (a : X) (similar follows : X → Prop)
    (appears passes : T → Prop) (actual : follows a) :
    (regular a similar follows ∧ customary a follows appears passes) ↔
      (∀ x, similar x → follows x) ∧ (∀ t, appears t → passes t)
```

## HUM-007

**Testimony to miracles and residual force**

David Hume · An Enquiry Concerning Human Understanding · [X, Part I, Selby-Bigge §91 (EHU 10.13)](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=a%20mutual%20destruction%20of%20arguments>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-007) · [本章](../../corpus/systems/Hume.md)

When a witness reports a resurrection, Hume weighs the marvel of false testimony against that of the event. The calculation represents the force left in favour of the testimony after deduction. Its whole-number scale and truncation at zero are choices for measuring one side of the comparison.

> a mutual destruction of arguments

*Reconstruction*

f anomaly of false testimony · m anomaly of the miracle · natural subtraction truncated at zero

**Formal logic**

```text
∀ f m : ℕ, (0 < f - m ↔ m < f) ∧ (m ≤ f ⟶ f - m + m = f)
```

**Back-translation**

Let f measure the anomaly of false testimony and m the anomaly of the miracle on a whole-number scale. Subtract m from f, stopping at zero. The remainder is positive exactly when f exceeds m. If f is at least m, adding m back to the remainder gives f.

**Scope of the reconstruction**

The scale and its arithmetic are imposed on one side of the contest. Hume’s assessment of actual witnesses would also require evidence of reliability.

[Lean 4 · residualForce](../../corpus/chapters/Hume.lean#L89)

```lean
theorem residualForce (f m : Nat) :
    (0 < f - m ↔ m < f) ∧ (m ≤ f → f - m + m = f)
```

## HUM-008

**The circumstances of justice**

David Hume · An Enquiry Concerning the Principles of Morals · [III, Part I (EPM 3.12)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=extreme%20abundance%20or%20extreme%20necessity>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-008) · [本章](../../corpus/systems/Hume.md)

Hume varies both material circumstances and human dispositions to see when rules of justice cease to serve the public. This argument takes just the cases of extreme abundance and extreme need. The premise connecting loss of utility to suspension of obligation carries the normative inference.

> extreme abundance or extreme necessity

*Conditional inference*

A extreme abundance · N extreme necessity · U public utility · O obligation of justice

**Formal logic**

```text
∀ (W : 𝒰) (A N U O : W → Prop), (∀ w, A(w) ∨ N(w) ⟶ ¬ U(w)) ⟶ (∀ w, ¬ U(w) ⟶ ¬ O(w))
⟶ ∀ w, O(w) ⟶ ¬ A(w) ∧ ¬ N(w)
```

**Back-translation**

Assume that at every extreme of abundance or necessity the rules of justice lose public utility and that whenever this utility disappears their obligation lapses. In any situation retaining the obligation neither extreme obtains.

**Scope of the reconstruction**

This covers two of Hume’s variations. The intermediate conditions alone do not establish an obligation.

[Lean 4 · conditionsOfJustice](../../corpus/chapters/Hume.lean#L94)

```lean
theorem conditionsOfJustice {W : Type} (A N U O : W → Prop)
    (extremes : ∀ w, A w ∨ N w → ¬ U w)
    (dependence : ∀ w, ¬ U w → ¬ O w) :
    ∀ w, O w → ¬ A w ∧ ¬ N w
```

## HUM-009

**A terminal object of desire**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, argument V (EPM App. 1.18–20)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=the%20ultimate%20ends%20of%20human%20actions>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-009) · [本章](../../corpus/systems/Hume.md)

Hume asks the same person why he exercises, wants health and avoids pain. Other answers are possible. The proof constructs a finite sequence by moving to a desired end of lower rank whenever the current aim is not wanted for its own sake.

> the ultimate ends of human actions

*Reconstruction*

D desired · I sought for its own sake · forSake(x,y) x pursued for y · Pursuit chain of zero or more such links · r rank · a starting aim

**Formal logic**

```text
∀ (X : 𝒰) (D I : X → Prop) (forSake : X → X → Prop) (r : X → ℕ) (a : X), D(a) ⟶ (∀
x, D(x) ⟶ I(x) ∨ ∃ y, forSake(x,y) ∧ D(y) ∧ r(y) < r(x)) ⟶ ∃ z, Pursuit(forSake,a,z)
∧ D(z) ∧ I(z)
```

**Back-translation**

Begin with any desired aim. Suppose each desired aim is valued for itself or pursued for some further desired end of smaller natural-number rank. A finite sequence of such pursuits, possibly empty, leads from the starting aim to an end desired for itself.

**Scope of the reconstruction**

Rank guarantees at least one terminating path. It leaves undecided whether all paths terminate and why sentiment gives the final end its appeal.

[Lean 4 · chainOfEnds](../../corpus/chapters/Hume.lean#L107)

```lean
theorem chainOfEnds {X : Type} (D I : X → Prop) (forSake : X → X → Prop)
    (r : X → Nat) (a : X) (start : D a)
    (step : ∀ x, D x → I x ∨ ∃ y, forSake x y ∧ D y ∧ r y < r x) :
    ∃ z, Pursuit forSake a z ∧ D z ∧ I z
```

## HUM-010

**The vault and the benefit of a system**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix III (EPM App. 3.5)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=the%20building%20of%20a%20vault>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-010) · [本章](../../corpus/systems/Hume.md)

Each stone would fall alone. The vault stands through mutual support. Hume uses this image to explain how the public benefit of justice can depend on general observance. The model uses two supporting parts to exhibit a benefit absent from either part in isolation.

> the building of a vault

*Countermodel*

X, Y sets of stones · S structural support

**Formal logic**

```text
∃ S : (𝔹 → Prop) → Prop, (∀ X Y : 𝔹 → Prop, (∀ i, X(i) ⟶ Y(i)) ⟶ S(X) ⟶ S(Y)) ∧ S((λ
_ ↦ True)) ∧ ∀ b, ¬ S((λ i ↦ i = b))
```

**Back-translation**

There is a rule for support on subsets of two stones such that adding stones preserves support, both together support the structure and each stone on its own fails to do so.

**Scope of the reconstruction**

This miniature vault illustrates a possible pattern of joint benefit. Neither a threshold for actual justice nor a law of masonry follows.

[Lean 4 · vault](../../corpus/chapters/Hume.lean#L122)

```lean
theorem vault :
    ∃ S : (Bool → Prop) → Prop,
      (∀ X Y : Bool → Prop, (∀ i, X i → Y i) → S X → S Y) ∧
      S (fun _ => True) ∧ ∀ b, ¬ S (fun i => i = b)
```

## HUM-011

**The degree of certainty Cleanthes concedes**

David Hume · Dialogues Concerning Natural Religion · [Part II, Philo and Cleanthes (D 2.7–9, KS 144–145)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=not%20altogether%20so%20certain>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-011) · [本章](../../corpus/systems/Hume.md)

Philo moves from familiar instances of circulation to increasingly weak analogies. He rates an inference from the universe to a cause like the builder of a house as conjectural. Cleanthes points to the adjustment of means to ends. He concedes that the inference about the use of human legs is less certain than the inference about the arrangement of stairs. He disputes the further reduction to conjecture.

> not altogether so certain

*Conditional reconstruction of a reply*

guess and stairs are ordinal ranks for conjecture and for the inference about the steps of a stair. Larger ranks indicate greater assurance. d ranges over ranks.

**Formal logic**

```text
∀ (guess stairs : ℕ), (∃ d, guess < d ∧ d < stairs) ⟶ ¬ ∀ d, d < stairs ⟶ d ≤ guess
```

**Back-translation**

If some rank lies strictly between conjecture and the certainty assigned to the stairs, then it is false that every rank below the latter is at most conjectural.

**Scope of the reconstruction**

The scale supplies only an order. The intermediate rank is a premise in this reconstruction. The proof assigns no rank to the inference concerning legs or to the argument for a deity.

[Lean 4 · limitsOfTransfer](../../corpus/chapters/Hume.lean#L131)

```lean
theorem limitsOfTransfer (guess stairs : Nat) (room : ∃ d, guess < d ∧ d < stairs) :
    ¬ ∀ d, d < stairs → d ≤ guess
```

## HUM-012

**Dividing the tasks of design**

David Hume · Dialogues Concerning Natural Religion · [Part V, Philo (DNR 5.8)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=to%20prove%20the%20unity%20of%20the%20Deity>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-012) · [本章](../../corpus/systems/Hume.md)

Philo points to the many people who build a house or ship together. The model assigns each task to a designer and compares a single designer with a division of labour. Both arrangements cover all tasks. The example leaves the coordination of their designs unspecified.

> to prove the unity of the Deity

*Countermodel*

P, Q assignments of agents to tasks · covered task coverage · sole unique assignment to one agent

**Formal logic**

```text
(∃ P, covered(P) ∧ sole(P)) ∧ (∃ Q, covered(Q) ∧ ¬ sole(Q))
```

**Back-translation**

With two candidate agents and two tasks there is a fully covered assignment in which precisely the same single agent handles every task. There is also a fully covered assignment lacking that property.

**Scope of the reconstruction**

In the second witness the agents divide the work. Coverage alone supplies no account of coordination or the relative likelihood of multiple designers.

[Lean 4 · onePlan](../../corpus/chapters/Hume.lean#L139)

```lean
theorem onePlan :
    (∃ P, covered P ∧ sole P) ∧ (∃ Q, covered Q ∧ ¬ sole Q)
```

## HUM-013

**Philo on willingness and the power to prevent an evil**

David Hume · Dialogues Concerning Natural Religion · [Part X, Philo on Epicurus (DNR 10.24–25)](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt#:~:text=whence%20then%20is%20evil%3F>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-013) · [本章](../../corpus/systems/Hume.md)

Philo recalls the questions of Epicurus about the power and willingness to prevent evil. Given an evil that occurs, granting either capacity or willingness excludes the other if their conjunction guarantees prevention. The guarantee makes explicit the inference at issue in the final question. Judgments about divine character require further grounds.

> whence then is evil?

*Conditional inference*

A ability to prevent this evil · W willingness to prevent it · E its occurrence

**Formal logic**

```text
∀ (A W E : Prop), E ⟶ (A ⟶ W ⟶ ¬ E) ⟶ (W ⟶ ¬ A) ∧ (A ⟶ ¬ W) ∧ ¬ (A ∧ W)
```

**Back-translation**

Suppose this evil occurs and joint ability and willingness to prevent it would ensure its absence. Willingness then excludes ability, ability excludes willingness, and the conjunction is impossible.

**Scope of the reconstruction**

Both conditions may be absent. The result concerns this evil and adds no judgment about malevolence.

[Lean 4 · evilAndPrevention](../../corpus/chapters/Hume.lean#L149)

```lean
theorem evilAndPrevention (A W E : Prop)
    (actual : E) (effective : A → W → ¬ E) :
    (W → ¬ A) ∧ (A → ¬ W) ∧ ¬ (A ∧ W)
```

## HUM-014

**The soldiers’ support for coercive rule**

David Hume · Essays. Of the First Principles of Government · [Of the First Principles of Government, ¶1](<https://www.gutenberg.org/cache/epub/36120/pg36120.txt#:~:text=support%20them%20but%20opinion>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-014) · [本章](../../corpus/systems/Hume.md)

The ruler may command subjects against their inclination and still rely on the opinion of the soldiers who enforce his orders. The example allows those roles to be filled by different people. A soldier who supports the ruler can enforce an order on a subject who gives the ruler no such support.

> support them but opinion

*Countermodel*

G governed by the ruler · O supports the ruler by opinion · C(y,x) y enforces the ruler’s command upon x

**Formal logic**

```text
∃ G O : 𝔹 → Prop, ∃ C : 𝔹 → 𝔹 → Prop, (∃ x, G(x) ∧ ¬ O(x) ∧ ∃ y, C(y,x)) ∧ ∀ y x,
C(y,x) ⟶ G(y) ∧ O(y) ∧ y ≠ x
```

**Back-translation**

In a two-person model, a subject who does not support the ruler is compelled to obey. Whenever one person compels another, the enforcer is also a subject, supports the ruler by opinion and is distinct from the person compelled.

**Scope of the reconstruction**

The soldier and the subject stand in one enforcement relation. This witnesses a possible distribution of support without deriving Hume’s general historical maxim.

[Lean 4 · opinionAndForce](../../corpus/chapters/Hume.lean#L158)

```lean
theorem opinionAndForce :
    ∃ G O : Bool → Prop, ∃ C : Bool → Bool → Prop,
      (∃ x, G x ∧ ¬ O x ∧ ∃ y, C y x) ∧
      ∀ y x, C y x → G y ∧ O y ∧ y ≠ x
```

## HUM-015

**Five more pounds for everyone**

David Hume · Political Discourses. Of Interest · [Of Interest, three circumstances of interest and the overnight gift (In 9)](<https://www.gutenberg.org/cache/epub/59792/pg59792.txt#:~:text=any%20more%20lenders>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-015) · [本章](../../corpus/systems/Hume.md)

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

**Back-translation**

Suppose money more than doubles between two states while demand for loans, funds available for lending and commercial profits stay fixed. Any rate determined by those three indices stays the same, refuting a strict fall for every increase in money.

**Scope of the reconstruction**

The common rate rule excludes direct sensitivity to money by construction. Its adequacy and the eventual effects of the gift require separate investigation.

[Lean 4 · moneyAndInterest](../../corpus/chapters/Hume.lean#L169)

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

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-016) · [本章](../../corpus/systems/Hume.md)

Hume asks what the supposition of several authors adds when their attributes and operations cannot be distinguished. If the recorded roles coincide, every test of those roles agrees. In the converse direction the proof uses equality with a particular recorded role as a test. Several bearers can still share that role.

> without any distinction of attributes or operations

*Reconstruction*

A putative authors · s recorded powers and roles · P record predicate

**Formal logic**

```text
∀ (A X : 𝒰) (s : A → X), (∀ x y, s(x) = s(y)) ↔ (∀ P : X → Prop, ∀ x y, P(s(x)) ↔
P(s(y)))
```

**Back-translation**

All putative authors receive the same record exactly when every predicate on records agrees for each pair of authors.

**Scope of the reconstruction**

The converse uses the test of identity with a particular record. Identity of records leaves the number of their bearers undetermined.

[Lean 4 · indistinguishableRoles](../../corpus/chapters/Hume.lean#L183)

```lean
theorem indistinguishableRoles {A X : Type} (s : A → X) :
    (∀ x y, s x = s y) ↔ (∀ P : X → Prop, ∀ x y, P (s x) ↔ P (s y))
```

## HUM-017

**Adam and the motion of the second ball**

David Hume · An Abstract of a Book Lately Published · [1740, ¶11 (A 11)](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/a/1740.mit>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-017) · [本章](../../corpus/systems/Hume.md)

Adam sees one ball strike another. Hume asks what a comparison of ideas alone could teach him about the second ball. A conceivable alternative counts here as metaphysically possible. That premise rules out a demonstration of the expected motion and thereby blocks the proposed inference from ideas alone.

> the second ball

*Conditional inference*

C conceivability · P possibility · E motion of second ball · I inference from ideas · D demonstration

**Formal logic**

```text
∀ (X : 𝒰) (C P E : X → Prop) (I D : Prop), (∃ x, C(x) ∧ ¬ E(x)) ⟶ (∀ x, C(x) ⟶ P(x))
⟶ (I ⟶ D) ⟶ (D ⟶ ∀ x, P(x) ⟶ E(x)) ⟶ ¬ D ∧ ¬ I
```

**Back-translation**

Suppose an impact followed by no motion in the second ball is conceivable and everything conceivable is possible. If demonstration would require motion in every possible case of that impact, and inference by comparing ideas alone would require demonstration, then neither demonstration nor inference by that route is available.

**Scope of the reconstruction**

The cases are read as alternatives with the first impact fixed. Conceivability and its bearing on possibility enter through separate assumptions.

[Lean 4 · adamWithoutExperience](../../corpus/chapters/Hume.lean#L192)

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

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-018) · [本章](../../corpus/systems/Hume.md)

One of Sancho’s kinsmen reports leather and the other iron. The discovery of a key and thong gives the company a reason to reconsider its laughter. Hume draws on this episode to discuss sensitivity to small or mixed qualities.

> an old key with a leathern thong

*Conditional inference*

reports(j,q) j reports note q · found object discovered in the cask · canYield(o,q) object o can give rise to note q

**Formal logic**

```text
∀ (Taster Note Object : 𝒰) (reports : Taster → Note → Prop) (found : Object → Prop)
(canYield : Object → Note → Prop) (leather iron : Note) (thong key : Object) (first
second : Taster), reports(first,leather) ⟶ reports(second,iron) ⟶ found(thong) ⟶
found(key) ⟶ canYield(thong,leather) ⟶ canYield(key,iron) ⟶ ∀ q, q = leather ∨ q =
iron ⟶ (∃ j, reports(j,q)) ∧ ∃ o, found(o) ∧ canYield(o,q)
```

**Back-translation**

Suppose the tasters report leather and iron respectively. If a thong and a key were found and could produce the respective notes, each of those notes has both a reporter and a possible source among the objects found.

**Scope of the reconstruction**

The theorem leaves room for further reports and further tastes. A possible source does not establish actual causation or allow a conclusion about what either person failed to perceive.

[Lean 4 · jointReports](../../corpus/chapters/Hume.lean#L204)

```lean
theorem jointReports {Taster Note Object : Type}
    (reports : Taster → Note → Prop) (found : Object → Prop)
    (canYield : Object → Note → Prop)
    (leather iron : Note) (thong key : Object)
    (first second : Taster) (r : reports first leather) (s : reports second iron)
    (strap : found thong) (metal : found key)
    (l : canYield thong leather) (i : canYield key iron) :
    ∀ q, q = leather ∨ q = iron → (∃ j, reports j q) ∧ ∃ o, found o ∧ canYield o q
```

## HUM-019

**A forecast based only on the past**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II, Selby-Bigge §§29–32](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20future%20will%20resemble%20the%20past>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-019) · [本章](../../corpus/systems/Hume.md)

Hume traces appeals to past experience back to the supposition that the future will resemble the past. The reconstruction lets a forecast use the entire history of n trials. Both continuations in HUM-005 begin with n successes, so this rule gives the same forecast in both. For each rule there is a continuation on which it fails.

> the future will resemble the past

*Countermodel*

h history · successes(n,h) nourishment at every trial before n · guess forecast invariant on identical prefixes

Uses [HUM-005](#hum-005)

**Formal logic**

```text
∀ (n : ℕ) (guess : (ℕ → 𝔹) → 𝔹), (∀ f g, (∀ i, i < n ⟶ f(i) = g(i)) ⟶ guess(f) =
guess(g)) ⟶ ∃ h, successes(n,h) ∧ guess(h) ≠ h(n)
```

**Back-translation**

Fix any number of previous trials and any predictor that returns the same forecast for histories agreeing on those trials. There is a history with success on every earlier trial in which that forecast is wrong on the next trial.

**Scope of the reconstruction**

The failing history may depend on the predictor. The quantifiers give no single history defeating every prediction rule.

[Lean 4 · noCertainForecast](../../corpus/chapters/Hume.lean#L220)

```lean
theorem noCertainForecast (n : Nat) (guess : (Nat → Bool) → Bool)
    (depends : ∀ f g, (∀ i, i < n → f i = g i) → guess f = guess g) :
    ∃ h, successes n h ∧ guess h ≠ h n
```

## HUM-020

**Shared expectation with contrary outcomes**

David Hume · An Enquiry Concerning Human Understanding · [V, Part I, Selby-Bigge §§36–38](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=the%20mind%20is%20carried%20by%20custom>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-020) · [本章](../../corpus/systems/Hume.md)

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

**Back-translation**

Fix a number of trials. Suppose every history of uninterrupted prior success supplies both a disposition and a fresh cue, and those conditions always produce a positive expectation. Two such histories can share that expectation and have opposite next outcomes.

**Scope of the reconstruction**

The first premise stipulates the conditions even for a prefix of length zero. Hume’s explanation of how repetition produces a disposition lies outside this test.

[Lean 4 · expectationWithoutSuccess](../../corpus/chapters/Hume.lean#L233)

```lean
theorem expectationWithoutSuccess (n : Nat) (D Q : (Nat → Bool) → Prop)
    (expect : (Nat → Bool) → Bool)
    (circumstances : ∀ h, successes n h → D h ∧ Q h)
    (custom : ∀ h, D h → Q h → expect h = true) :
    ∃ f g, successes n f ∧ successes n g ∧ expect f = true ∧
      expect g = true ∧ f n = true ∧ g n = false
```

## HUM-021

**One expectation and two possible continuations**

David Hume · An Enquiry Concerning Human Understanding · [IV, Part II and V, Part I, Selby-Bigge §§32, 38](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt#:~:text=to%20expect%20heat%20or%20cold>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-021) · [本章](../../corpus/systems/Hume.md)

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

**Back-translation**

If all histories successful up to the test supply the disposition and cue and these always prompt a positive expectation, no function of that expectation alone correctly identifies the next event in every such history.

**Scope of the reconstruction**

The admissible histories include contrary continuations and the decoder receives only the expectation. Additional evidence can change the problem.

[Lean 4 · expectationAndEvent](../../corpus/chapters/Hume.lean#L247)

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

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-022) · [本章](../../corpus/systems/Hume.md)

Knowledge of usefulness tells us which end an action tends to promote. Hume observes that complete indifference to the end would leave us indifferent to the means on that account. Applying this condition to all the relevant ends yields a necessary condition for a preference grounded in utility.

> end totally indifferent to us

*Conditional inference*

A actions · Z ends · U tendency to promote an end · C concern · P preference on grounds of utility

**Formal logic**

```text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop), (∀ a, (∀ z, U(a,z) ⟶ ¬
C(z)) ⟶ ¬ P(a)) ⟶ ∀ a, P(a) ⟶ ∃ z, U(a,z) ∧ C(z)
```

**Back-translation**

Suppose that whenever an observer is indifferent to every end an action tends to promote, the observer does not prefer the action on grounds of utility. Each action so preferred must tend to promote at least one end the observer cares about.

**Scope of the reconstruction**

Extracting a witness uses classical reasoning. The proof gives no sufficient condition for preference and does not identify the relevant feeling as humanity.

[Lean 4 · concernForEnds](../../corpus/chapters/Hume.lean#L262)

```lean
theorem concernForEnds {A Z : Type} (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop)
    (indifferent : ∀ a, (∀ z, U a z → ¬ C z) → ¬ P a) :
    ∀ a, P a → ∃ z, U a z ∧ C z
```

## HUM-023

**Concern for the happiness of mankind**

David Hume · An Enquiry Concerning the Principles of Morals · [Appendix I, ¶3 (M App1.3, SBN 286)](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt#:~:text=a%20feeling%20for%20the%20happiness%20of%20mankind>)

[逐条核读](../../corpus/notes/entries/20-Hume.md#hum-023) · [本章](../../corpus/systems/Hume.md)

Hume first says that indifference to an end would leave us indifferent to the means. He goes on to identify the ends towards which virtue and vice tend as human happiness and misery. The positive case here uses his identification of the benefit in view. The first step alone did not specify the end.

> a feeling for the happiness of mankind

*Conditional reconstruction of the favourable judgment*

U ends considered in assessing an action’s usefulness · C concern for the end · H an aspect of human happiness · P preference on grounds of utility · a action under consideration

Uses [HUM-022](#hum-022)

**Formal logic**

```text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C H : Z → Prop) (P : A → Prop) (a : A), (∀ x, (∀ z,
U(x,z) ⟶ ¬ C(z)) ⟶ ¬ P(x)) ⟶ (∀ z, U(a,z) ⟶ H(z)) ⟶ P(a) ⟶ ∃ z, U(a,z) ∧ H(z) ∧ C(z)
```

**Back-translation**

Suppose that indifference to every relevant end of an action precludes preferring it for its utility. Suppose also that the ends considered in the favourable assessment of this action all pertain to human happiness. If we prefer it for its utility, at least one of the ends it tends to promote is an aspect of human happiness that matters to us.

**Scope of the reconstruction**

The restriction to the ends in view is interpretive. It leaves incidental effects open. The proof treats only the favourable judgment. Hume also speaks of resentment of human misery and gives humanity a role in discriminating between tendencies.

[Lean 4 · concernForHumanHappiness](../../corpus/chapters/Hume.lean#L271)

```lean
theorem concernForHumanHappiness {A Z : Type} (U : A → Z → Prop) (C H : Z → Prop)
    (P : A → Prop) (a : A)
    (indifferent : ∀ x, (∀ z, U x z → ¬ C z) → ¬ P x)
    (benefit : ∀ z, U a z → H z) (prefers : P a) :
    ∃ z, U a z ∧ H z ∧ C z
```
