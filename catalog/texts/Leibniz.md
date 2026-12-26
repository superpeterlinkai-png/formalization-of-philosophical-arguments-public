# G. W. Leibniz

[Corpus index](../INDEX.md) · [Editions](../SOURCES.md) · [Notation and checks](../../corpus/chapters/README.md)

[Argument structure](../STRUCTURE.md) · [Proof dependencies](../STRUCTURE.md#proof-dependencies)

[LBN-001](#lbn-001) · [LBN-002](#lbn-002) · [LBN-003](#lbn-003) · [LBN-004](#lbn-004) · [LBN-005](#lbn-005) · [LBN-006](#lbn-006) · [LBN-007](#lbn-007) · [LBN-008](#lbn-008)

[LBN-009](#lbn-009) · [LBN-010](#lbn-010) · [LBN-011](#lbn-011) · [LBN-012](#lbn-012) · [LBN-013](#lbn-013) · [LBN-014](#lbn-014) · [LBN-015](#lbn-015) · [LBN-016](#lbn-016)

[LBN-017](#lbn-017) · [LBN-018](#lbn-018) · [LBN-019](#lbn-019) · [LBN-020](#lbn-020) · [LBN-021](#lbn-021) · [LBN-022](#lbn-022) · [LBN-023](#lbn-023)

## LBN-001

**Kingship and the complete concept of Alexander**

G. W. Leibniz · Discours de métaphysique · [§ VIII, Lestienne 1907, p. 36](<https://fr.wikisource.org/wiki/Discours_de_m%C3%A9taphysique#:~:text=la%20qualit%C3%A9%20de%20Roy>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-001) · [本章](../../corpus/systems/Leibniz.md)

Being king belongs to Alexander. Taken by itself, kingship leaves his other predicates open. Leibniz contrasts this with what God sees in Alexander’s complete individual concept. A single true predicate absent from the account of kingship separates the scopes of the two concepts, given the completeness premise.

> la qualité de Roy

*Conditional inference*

P predicates · trueOf truth of Alexander · complete complete concept · royal concept of king

**Formal logic**

```text
∀ (P : 𝒰) (trueOf complete royal : P → Prop), (∀ p, trueOf(p) ⟶ complete(p)) ⟶ (∃ p,
trueOf(p) ∧ ¬ royal(p)) ⟶ (∃ p, complete(p) ∧ ¬ royal(p)) ∧ complete ≠ royal
```

**Back-translation**

Suppose Alexander’s complete concept includes every predicate true of him and at least one such predicate falls outside the concept of kingship. Then some predicate belongs to his complete concept alone of the two, and the concepts differ.

**Scope of the reconstruction**

The proof uses the stipulated gap in the concept of kingship. It gives no method for reading all of Alexander’s predicates from his complete concept.

[Lean 4 · alexanderAndKing](../../corpus/chapters/Leibniz.lean#L10)

```lean
theorem alexanderAndKing {P : Type} (trueOf complete royal : P → Prop)
    (covers : ∀ p, trueOf p → complete p)
    (gap : ∃ p, trueOf p ∧ ¬ royal p) :
    (∃ p, complete p ∧ ¬ royal p) ∧ complete ≠ royal
```

## LBN-002

**Certainty and necessity at the Rubicon**

G. W. Leibniz · Discours de métaphysique · [§ XIII, Lestienne 1907, pp. 43–45](<https://fr.wikisource.org/wiki/Discours_de_m%C3%A9taphysique#:~:text=contingente%2C%20quoyqu%E2%80%99elle%20soit%20certaine>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-002) · [本章](../../corpus/systems/Leibniz.md)

Leibniz considers what leads Caesar to decide to cross the Rubicon instead of stopping there. His reasons make the decision certain in the freely selected course of things. The contrary need imply no contradiction. The model locates any such alternative outside that course.

> contingente, quoyqu’elle soit certaine

*Conditional inference*

W possible cases · D selected course obtains · P Caesar decides to cross the Rubicon · a actual case

**Formal logic**

```text
∀ (W : 𝒰) (D P : W → Prop) (a : W), D(a) ⟶ (∀ w, D(w) ⟶ P(w)) ⟶ P(a) ∧ ((∃ w, ¬
P(w)) ↔ ∃ w, ¬ D(w) ∧ ¬ P(w))
```

**Back-translation**

If the selected course obtains in the actual case and Caesar decides to cross in every case following that course, he actually decides to cross. There is a possible case in which he makes no such decision exactly when there is such a case outside the selected course.

**Scope of the reconstruction**

The possibility of the contrary still requires an argument. The theorem permits any range of cases and gives no rule for choosing among them.

[Lean 4 · rubiconConditional](../../corpus/chapters/Leibniz.lean#L20)

```lean
theorem rubiconConditional {W : Type} (D P : W → Prop) (a : W)
    (selected : D a) (settled : ∀ w, D w → P w) :
    P a ∧ ((∃ w, ¬ P w) ↔ ∃ w, ¬ D w ∧ ¬ P w)
```

## LBN-003

**Equal lifting effects and unequal quantities of motion**

G. W. Leibniz · Discours de métaphysique · [§ XVII, Lestienne 1907, pp. 54–56](<https://fr.wikisource.org/wiki/Discours_de_m%C3%A9taphysique#:~:text=la%20force%20de%20ces%20deux%20corps%20est%20egale>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-003) · [本章](../../corpus/systems/Leibniz.md)

Raising one pound four toises and four pounds one toise requires equal force on Leibniz’s assumptions. For the corresponding falls he takes the speeds in the ratio two to one. Multiplication by the weights then yields unequal quantities of motion. The arithmetic presupposes his lifting comparison and the stated law of fall.

> la force de ces deux corps est egale

*Numerical comparison*

Weight × height lifting effect · weight × speed quantity of motion

**Formal logic**

```text
(1 * 4 : ℕ) = 4 * 1 ∧ (1 * 2 : ℕ) ≠ 4 * 1
```

**Back-translation**

One times four equals four times one, while one times two differs from four times one.

**Scope of the reconstruction**

The products measure lifting effect and quantity of motion under the given weights, heights and speeds. The arithmetic supplies no physical law relating fall and rise.

[Lean 4 · equalLiftUnequalMotion](../../corpus/chapters/Leibniz.lean#L31)

```lean
theorem equalLiftUnequalMotion :
    (1 * 4 : Nat) = 4 * 1 ∧ (1 * 2 : Nat) ≠ 4 * 1
```

## LBN-004

**Agreement between independently evolving processes**

G. W. Leibniz · Système nouveau de la nature et de la communication des substances · [§§ 14–15, Janet I, pp. 641–642](<https://fr.wikisource.org/wiki/Syst%C3%A8me_nouveau_de_la_nature#:~:text=son%20propre%20fonds>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-004) · [本章](../../corpus/systems/Leibniz.md)

Leibniz asks how what arises from the soul’s own resources can conform to things outside it. Each sequence here advances by its own rule. Initial agreement extends to every subsequent step if the two rules jointly preserve it. The model takes this coordination as a condition on the rules and leaves its institution unexplained.

> son propre fonds

*Reconstruction*

x, y histories · f, g local transitions · R concordance

**Formal logic**

```text
∀ (A B : 𝒰) (x : ℕ → A) (y : ℕ → B) (f : A → A) (g : B → B) (R : A → B → Prop), (∀
n, x(n+1) = f(x(n))) ⟶ (∀ n, y(n+1) = g(y(n))) ⟶ R(x(0),y(0)) ⟶ (∀ a b, R(a,b) ⟶
R(f(a),g(b))) ⟶ ∀ n, R(x(n),y(n))
```

**Back-translation**

Suppose each sequence advances by its own rule. If their initial states correspond and every corresponding pair advances to another corresponding pair, their states correspond at every natural-number step.

**Scope of the reconstruction**

Coordination of the rules is assumed. Induction establishes its persistence while leaving the choice of those rules unexplained.

[Lean 4 · concordantPaths](../../corpus/chapters/Leibniz.lean#L37)

```lean
theorem concordantPaths {A B : Type} (x : Nat → A) (y : Nat → B)
    (f : A → A) (g : B → B) (R : A → B → Prop)
    (hx : ∀ n, x (n+1) = f (x n)) (hy : ∀ n, y (n+1) = g (y n))
    (initial : R (x 0) (y 0))
    (preserve : ∀ a b, R a b → R (f a) (g b)) :
    ∀ n, R (x n) (y n)
```

## LBN-005

**What the rule of copying tells us about the text**

G. W. Leibniz · De rerum originatione radicali · [Opening paragraph, Janet I, p. 659](<https://la.wikisource.org/wiki/De_rerum_orginatione_radicali#:~:text=semper%20alium%20ex%20alio%20descriptum>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-005) · [本章](../../corpus/systems/Leibniz.md)

Leibniz imagines endless copying of a geometry book and asks why there are books at all and why they are written this way. Numbering copies backwards gives each a predecessor. Perfect copying is compatible with different texts running through the entire series. The example addresses the question about content while presupposing that the series exists.

> semper alium ex alio descriptum

*Reconstruction*

n copy index counted backwards · n+1 prior exemplar · C texts · f, g contents in two series of copies

**Formal logic**

```text
(∀ n : ℕ, ∃ k : ℕ, k = n+1 ∧ n < k) ∧ ¬ (∃ k : ℕ, ∀ n : ℕ, n ≤ k) ∧ (∀ (C : 𝒰) (a b
: C), a ≠ b ⟶ ∃ f g : ℕ → C, f(0) = a ∧ g(0) = b ∧ ∀ n, f(n) = f(n+1) ∧ g(n) =
g(n+1) ∧ f(n) ≠ g(n))
```

**Back-translation**

Every copy index has a larger successor and no index bounds them all. For any two different texts there are two series starting with those texts in which each copy agrees with its preceding exemplar and the series differ at every index.

**Scope of the reconstruction**

The model stipulates an endless series and perfect copying. It tests the determination of content while taking the existence of copies for granted.

[Lean 4 · earlierCopies](../../corpus/chapters/Leibniz.lean#L52)

```lean
theorem earlierCopies :
    (∀ n : Nat, ∃ k : Nat, k = n+1 ∧ n < k) ∧
    ¬ (∃ k : Nat, ∀ n : Nat, n ≤ k) ∧
    (∀ (C : Type) (a b : C), a ≠ b → ∃ f g : Nat → C,
      f 0 = a ∧ g 0 = b ∧ ∀ n, f n = f (n+1) ∧ g n = g (n+1) ∧ f n ≠ g n)
```

## LBN-006

**The reach of examples and universal judgments**

G. W. Leibniz · Nouveaux essais sur l’entendement humain · [Préface, Janet I, pp. 15–16](<https://fr.wikisource.org/wiki/%C5%92uvres_philosophiques_de_Leibniz,_Alcan,_1900/Nouveaux_essais_sur_l%E2%80%99entendement_humain/Pr%C3%A9face#:~:text=les%20sens%20ne%20donnent%20jamais%20que%20des%20exemples>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-006) · [本章](../../corpus/systems/Leibniz.md)

Examples supplied by the senses can confirm a rule. Leibniz asks what could establish its universal necessity. The theorem first tests a weaker demand, transfer of every unrestricted predicate to every instance. Even that demand fails if a case lies outside the observations. Covering all actual cases would still leave necessity open.

> les sens ne donnent jamais que des exemples

*Reconstruction*

seen observed cases · P unrestricted test predicate

**Formal logic**

```text
∀ (A : 𝒰) (seen : A → Prop), (∀ P : A → Prop, (∀ x, seen(x) ⟶ P(x)) ⟶ ∀ x, P(x)) ↔
(∀ x, seen(x))
```

**Back-translation**

The inference from all observed cases to all cases is valid for every predicate if and only if every case has been observed.

**Scope of the reconstruction**

The test can use being observed as a predicate. The auxiliary result gives a predicate holding on any given initial segment and failing at the next index. Even universal coverage in one domain would leave modal necessity open.

[Lean 4 · examplesAndCoverage](../../corpus/chapters/Leibniz.lean#L64)

```lean
theorem examplesAndCoverage {A : Type} (seen : A → Prop) :
    (∀ P : A → Prop, (∀ x, seen x → P x) → ∀ x, P x) ↔
    (∀ x, seen x)
```

[Related proof · unobservedNext](../../corpus/chapters/Leibniz.lean#L73)

## LBN-007

**Forgetting, testimony and personal identity**

G. W. Leibniz · Nouveaux essais sur l’entendement humain · [II, ch. XXVII, §9 (second occurrence), Théophile, Janet I, pp. 195–196](<https://fr.wikisource.org/wiki/%C5%92uvres_philosophiques_de_Leibniz,_Alcan,_1900/Nouveaux_essais_sur_l%E2%80%99entendement_humain/Livre_second#:~:text=le%20t%C3%A9moignage%20des%20autres>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-007) · [本章](../../corpus/systems/Leibniz.md)

Théophile imagines an illness that interrupts recollection of a deliberate deed. Testimony can fill the gap and bear on punishment. A finite chain preserves personal attribution if each memory or testimonial link does so. The additional example checks what happens when a witness may be mistaken.

> le témoignage des autres

*Conditional inference*

R recollection · T testimony · owner personal attribution · Chain finite reflexive transitive closure

**Formal logic**

```text
∀ (S A : 𝒰) (R T : S → S → Prop) (owner : S → A), (∀ x y, R(x,y) ⟶ owner(x) =
owner(y)) ⟶ (∀ x y, T(x,y) ⟶ owner(x) = owner(y)) ⟶ ∀ x z : S, Chain((λ i j ↦ R(i,j)
∨ T(i,j)),x,z) ⟶ owner(x) = owner(z)
```

**Back-translation**

If both memory links and testimonial links connect stages attributed to the same person, the endpoints of any finite chain of these links, including an empty chain, belong to the same person.

**Scope of the reconstruction**

The auxiliary example permits a false attribution by testimony. The main proof requires the trustworthiness of every link it admits and supplies no criterion of legal responsibility.

[Lean 4 · memoryWithTestimony](../../corpus/chapters/Leibniz.lean#L83)

```lean
theorem memoryWithTestimony {S A : Type} (R T : S → S → Prop) (owner : S → A)
    (memory : ∀ x y, R x y → owner x = owner y)
    (witness : ∀ x y, T x y → owner x = owner y)
    (x z : S) (h : Chain (fun i j => R i j ∨ T i j) x z) :
    owner x = owner z
```

[Related proof · mistakenTestimony](../../corpus/chapters/Leibniz.lean#L93)

## LBN-008

**Creation in the absence of an optimum and the possibility of ties**

G. W. Leibniz · Essais de Théodicée · [Première partie, § 8, Janet II, p. 88](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier#:~:text=s%E2%80%99il%20n%E2%80%99y%20avait%20pas%20le%20meilleur>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-008) · [本章](../../corpus/systems/Leibniz.md)

Leibniz argues that perfect wisdom would create nothing if there were no best world. The model expresses this through the rule that any world actually produced must be optimal. It then asks a separate question about the uniqueness of an optimum on a numerical ranking. Two candidates can share the highest score.

> s’il n’y avait pas le meilleur

*Reconstruction*

W possible worlds · q degree of perfection on a numerical scale · made world produced · a a world taken to be produced

**Formal logic**

```text
∀ (W : 𝒰) (q : W → ℕ) (made : W → Prop), (∀ w, made(w) ⟶ ∀ v, q(v) ≤ q(w)) ⟶ (¬ (∃
w, ∀ v, q(v) ≤ q(w)) ⟶ ¬ (∃ w, made(w))) ∧ (∀ a, made(a) ⟶ ((∀ w, (∀ v, q(v) ≤ q(w))
⟶ w = a) ↔ (∀ w, q(w) = q(a) ⟶ w = a)))
```

**Back-translation**

Suppose every created world scores at least as high as any candidate. If no candidate attains a highest score, none is created. For each created world, it is the unique optimum exactly when no distinct world ties its score.

**Scope of the reconstruction**

The ranking by natural numbers and the auxiliary example of tied scores test what the optimization rule alone implies. The creation of a world is left open.

[Lean 4 · uniquelyBest](../../corpus/chapters/Leibniz.lean#L99)

```lean
theorem uniquelyBest {W : Type} (q : W → Nat) (made : W → Prop)
    (wise : ∀ w, made w → ∀ v, q v ≤ q w) :
    (¬ (∃ w, ∀ v, q v ≤ q w) → ¬ (∃ w, made w)) ∧
    (∀ a, made a → ((∀ w, (∀ v, q v ≤ q w) → w = a) ↔
      (∀ w, q w = q a → w = a)))
```

[Related proof · tiedPlans](../../corpus/chapters/Leibniz.lean#L113)

## LBN-009

**The officer required to hold his post**

G. W. Leibniz · Essais de Théodicée · [Première partie, § 24, Janet II, pp. 98–99](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier#:~:text=un%20devoir%20indispensable>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-009) · [本章](../../corpus/systems/Leibniz.md)

To prevent a quarrel between soldiers, an officer would have to abandon a post that duty requires him to guard. Given a way of discharging his duty, the model shows why he can fulfil it while allowing the quarrel to proceed. The conflict depends on his having to leave the post to intervene.

> un devoir indispensable

*Conditional inference*

D discharge of duty · S remaining at the post · I intervention in town

**Formal logic**

```text
∀ (A : 𝒰) (D S I : A → Prop), (∃ a, D(a)) ⟶ (∀ a, D(a) ⟶ S(a)) ⟶ (∀ a, I(a) ⟶ ¬
S(a)) ⟶ (∀ a, I(a) ⟶ ¬ D(a)) ∧ (∃ a, D(a) ∧ ¬ I(a))
```

**Back-translation**

Assume duty can be fulfilled, fulfilling it requires remaining at the post and intervening would mean leaving it. Every intervention would violate duty, and some way of fulfilling duty involves no intervention.

**Scope of the reconstruction**

The result concerns the officer’s available conduct. What the soldiers will do and whether anyone else intervenes are unspecified.

[Lean 4 · guardOnDuty](../../corpus/chapters/Leibniz.lean#L119)

```lean
theorem guardOnDuty {A : Type} (D S I : A → Prop)
    (possible : ∃ a, D a)
    (post : ∀ a, D a → S a)
    (away : ∀ a, I a → ¬ S a) :
    (∀ a, I a → ¬ D a) ∧ (∃ a, D a ∧ ¬ I a)
```

## LBN-010

**A settled choice whose opposite remains possible**

G. W. Leibniz · Essais de Théodicée · [Troisième partie, § 288, Janet II, pp. 273–274](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier#:~:text=l%E2%80%99incline%20sans%20la%20n%C3%A9cessiter>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-010) · [本章](../../corpus/systems/Leibniz.md)

Leibniz treats intelligence, spontaneity and contingency as conditions of freedom. Given intelligence and self-determination, a choice can be settled under specified conditions while its opposite remains possible elsewhere. The alternative is supplied as a premise, so the argument tests where it can occur.

> l’incline sans la nécessiter

*Conditional inference*

I intelligence · S spontaneity · D determining conditions · A action · w actual case

**Formal logic**

```text
∀ (W : 𝒰) (I S : Prop) (D A : W → Prop) (w : W), I ⟶ S ⟶ D(w) ⟶ (∀ u, D(u) ⟶ A(u)) ⟶
(∃ u, ¬ A(u)) ⟶ A(w) ∧ (I ∧ S ∧ ∃ u, ¬ A(u)) ∧ (∃ u, ¬ D(u) ∧ ¬ A(u))
```

**Back-translation**

Grant intelligence and spontaneity. Suppose the determining conditions actually obtain and always secure the action, and some possible case lacks the action. The action actually occurs, intelligence and spontaneity coexist with a possible contrary case, and in some such case the determining conditions are absent.

**Scope of the reconstruction**

The contrary case and the two capacities enter as separate premises. Intelligence and spontaneity play no role in the inference about where the contrary case falls.

[Lean 4 · freedomAndOrder](../../corpus/chapters/Leibniz.lean#L129)

```lean
theorem freedomAndOrder {W : Type} (I S : Prop) (D A : W → Prop) (w : W)
    (clear : I) (self : S) (actual : D w)
    (fixed : ∀ u, D u → A u) (alternative : ∃ u, ¬ A u) :
    A w ∧ (I ∧ S ∧ ∃ u, ¬ A u) ∧ (∃ u, ¬ D u ∧ ¬ A u)
```

## LBN-011

**Internal differences and the identity of indiscernibles**

G. W. Leibniz · La Monadologie · [§§ 8–9, Janet I, p. 708](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=une%20diff%C3%A9rence%20interne>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-011) · [本章](../../corpus/systems/Leibniz.md)

Sections 8 and 9 require an internal difference between any two distinct monads. Restrict the available predicates to marks counted as intrinsic. Under classical reasoning this requirement amounts to identity whenever all those marks agree. The range of intrinsic marks still needs a substantive account.

> une différence interne

*Equivalence*

P internal marks · F instantiation

**Formal logic**

```text
∀ (A P : 𝒰) (F : P → A → Prop), (∀ x y, x ≠ y ⟶ ∃ p, ¬ (F(p,x) ↔ F(p,y))) ↔ (∀ x y,
(∀ p, F(p,x) ↔ F(p,y)) ⟶ x = y)
```

**Back-translation**

Every distinct pair differs on at least one nominated internal mark exactly when agreement on all nominated marks entails identity.

**Scope of the reconstruction**

The range of marks must already capture what may count as an intrinsic difference. Both directions use classical reasoning.

[Lean 4 · internalDiscernment](../../corpus/chapters/Leibniz.lean#L137)

```lean
theorem internalDiscernment {A P : Type} (F : P → A → Prop) :
    (∀ x y, x ≠ y → ∃ p, ¬ (F p x ↔ F p y)) ↔
    (∀ x y, (∀ p, F p x ↔ F p y) → x = y)
```

## LBN-012

**What one can find inside the mill**

G. W. Leibniz · La Monadologie · [§ 17, Janet I, p. 709](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=comme%20dans%20un%20moulin>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-012) · [本章](../../corpus/systems/Leibniz.md)

Inside the enlarged machine one would encounter parts pushing one another. For the inspection to exclude a mechanical explanation of perception, such an explanation would have to be discoverable among the inspected items. Passing on to simple substance requires the further premise that the alternatives exhaust the inquiry. The supplementary model varies the first premise.

> comme dans un moulin

*Conditional inference*

S seek the explanation in simple substance · M mechanical account · explains perceptual explanation by an inspected item

**Formal logic**

```text
∀ (P : 𝒰) (M S : Prop) (explains : P → Prop), (M ⟶ ∃ p, explains(p)) ⟶ (∀ p, ¬
explains(p)) ⟶ ¬ M ∧ ((S ∨ M) ⟶ S)
```

**Back-translation**

If a mechanical explanation would be discoverable in some inspected item and none explains perception, a mechanical explanation is excluded. If a simple substance or a mechanical account exhausts the options, the inquiry must turn to simple substance.

**Scope of the reconstruction**

The auxiliary model grants a mechanical explanation that inspection fails to locate. The further move to simple substance depends on a separate restriction of the alternatives.

[Lean 4 · millTest](../../corpus/chapters/Leibniz.lean#L153)

```lean
theorem millTest {P : Type} (M S : Prop) (explains : P → Prop)
    (localize : M → ∃ p, explains p)
    (inspection : ∀ p, ¬ explains p) :
    ¬ M ∧ ((S ∨ M) → S)
```

[Related proof · millWithoutLocalization](../../corpus/chapters/Leibniz.lean#L163)

## LBN-013

**From awakening to unnoticed perception**

G. W. Leibniz · La Monadologie · [§§ 14, 20–23, Janet I, pp. 709–710](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=d%E2%80%99une%20autre%20perception>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-013) · [本章](../../corpus/systems/Leibniz.md)

On waking we become aware of perceptions. Leibniz argues that a perception arises naturally only out of another perception. Applied backwards along a finite series of such transitions, this takes us to a perception at a time stipulated to lack awareness. The first index is a point chosen during the interval.

> d’une autre perception

*Reconstruction*

P perception · A apperception · n+1 awakening

**Formal logic**

```text
∀ (P A : ℕ → Prop) (n : ℕ), (∀ t, A(t) ⟶ P(t)) ⟶ (∀ t, t < n+1 ⟶ P(t+1) ⟶ P(t)) ⟶
A(n+1) ⟶ ¬ A(0) ⟶ P(0) ∧ ¬ A(0)
```

**Back-translation**

Suppose awareness entails perception and, up to awakening, every perception at the next step requires one at the preceding step. If there is awareness at awakening and none at the starting time, there is perception at that starting time without awareness.

**Scope of the reconstruction**

A finite succession of indices substitutes for the intervening course of natural change. The starting index can be chosen during the interval of unawareness.

[Lean 4 · perceptionBeforeAwakening](../../corpus/chapters/Leibniz.lean#L170)

```lean
theorem perceptionBeforeAwakening (P A : Nat → Prop) (n : Nat)
    (awareness : ∀ t, A t → P t)
    (prior : ∀ t, t < n+1 → P (t+1) → P t)
    (awake : A (n+1)) (unaware : ¬ A 0) :
    P 0 ∧ ¬ A 0
```

## LBN-014

**An ultimate reason outside the contingent series**

G. W. Leibniz · Principes de la nature et de la grâce fondés en raison · [§§ 7–8, Janet I, p. 727](<https://fr.wikisource.org/wiki/Principes_de_la_nature_et_de_la_gr%C3%A2ce#:~:text=hors%20de%20cette%20suite%20des%20choses%20contingentes>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-014) · [本章](../../corpus/systems/Leibniz.md)

Tracing a movement to a previous movement leaves the existence of the series to be explained. Leibniz says that a sufficient reason in need of no further reason must be outside this series. The reconstruction first places the final ground outside the series of contingent things, then examines the further step to its necessary existence.

> hors de cette suite des choses contingentes

*Conditional inference*

G final ground of the series · C contingent member · N necessary existence · R(y,x) y gives a further reason for x

**Formal logic**

```text
∀ (A : 𝒰) (G C N : A → Prop) (R : A → A → Prop), (∃ x, G(x)) ⟶ (∀ x, C(x) ⟶ ∃ y,
R(y,x)) ⟶ (∀ x, G(x) ⟶ ¬ (∃ y, R(y,x))) ⟶ ∃ x, G(x) ∧ ¬ C(x) ∧ ((¬ N(x) ⟶ ∃ y,
R(y,x)) ⟶ N(x))
```

**Back-translation**

Assume a final ground exists, every contingent member has a further reason, and no final ground has one. Some final ground then lies outside the contingent series. For that ground, if lacking necessity would require a further reason, it exists necessarily.

**Scope of the reconstruction**

The existence of a final ground enters as a premise. The step to necessity requires the additional conditional only for the ground in question.

[Lean 4 · beyondTheSeries](../../corpus/chapters/Leibniz.lean#L187)

```lean
theorem beyondTheSeries {A : Type} (G C N : A → Prop) (R : A → A → Prop)
    (ground : ∃ x, G x) (contingent : ∀ x, C x → ∃ y, R y x)
    (terminal : ∀ x, G x → ¬ ∃ y, R y x) :
    ∃ x, G x ∧ ¬ C x ∧ ((¬ N x → ∃ y, R y x) → N x)
```

## LBN-015

**Reversing east and west**

G. W. Leibniz · Troisième écrit de Leibniz à Clarke · [Third reply, §5, Janet I, p. 743. Cf. Clarke, p. 748](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_%28F%C3%A9lix_Alcan%29/5#:~:text=un%20%C3%A9change%20de%20l%E2%80%99Orient%20et%20de%20l%E2%80%99Occident>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-015) · [本章](../../corpus/systems/Leibniz.md)

Exchanging east and west while preserving all relative positions prompts Leibniz to ask what could ground a preference for either arrangement. If the available reasons are invariant under that exchange, the demand for a distinguishing reason rules out counting these as different arrangements. The invariance assumption gives the relational reading its force.

> un échange de l’Orient et de l’Occident

*Conditional inference*

pos relative configuration · reason contrastive ground · x, y rival arrangements

**Formal logic**

```text
∀ (W C K : 𝒰) (pos : W → C) (reason : K → W → Prop) (x y : W), pos(x) = pos(y) ⟶ (∀
k, pos(x) = pos(y) ⟶ (reason(k,x) ↔ reason(k,y))) ⟶ (x ≠ y ⟶ ∃ k, reason(k,x) ∧ ¬
reason(k,y)) ⟶ x = y
```

**Back-translation**

Take two arrangements with the same relative configuration. Suppose each candidate reason applies to the first exactly when it applies to the second, and their being distinct would require a reason applying to the first alone of the two. The arrangements coincide.

**Scope of the reconstruction**

Invariance rules out a reason that distinguishes this pair by absolute location. Whether such a distinction is admissible belongs to the dispute with Clarke.

[Lean 4 · reversalOfSpace](../../corpus/chapters/Leibniz.lean#L196)

```lean
theorem reversalOfSpace {W C K : Type} (pos : W → C) (reason : K → W → Prop)
    (x y : W) (same : pos x = pos y)
    (invariant : ∀ k, pos x = pos y → (reason k x ↔ reason k y))
    (contrast : x ≠ y → ∃ k, reason k x ∧ ¬ reason k y) :
    x = y
```

## LBN-016

**Li, prime matter and the attribution of perfections**

G. W. Leibniz · Lettre de M. Leibniz sur la philosophie chinoise · [Section I, §§ IX, XII, XV, pp. 174–177](<https://fr.wikisource.org/wiki/Lettre_de_M._Leibniz_sur_la_philosophie_Chinoise/1#:~:text=la%20Raison%20ou%20la%20R%C3%A8gle>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-016) · [本章](../../corpus/systems/Leibniz.md)

Longobardi’s reports associate Li with the source of perfections. Leibniz asks how this could fit the purely passive prime matter of the schools. That attribute rules out the proposed identification with matter. A second model lets Li and God share it while remaining distinct, testing what this particular argument contributes to the proposed correspondence.

> la Raison ou la Règle

*Conditional inference and a test of the proposed identification*

S, T source of perfection · l, m principle and prime matter · 0, 1, 2 principle, God and prime matter

**Formal logic**

```text
∀ (A : 𝒰) (S : A → Prop) (l m : A), ((S(l) ∧ ¬ S(m)) ⟶ l ≠ m) ∧ (∃ T : ℕ → Prop,
T(0) ∧ T(1) ∧ ¬ T(2) ∧ (0 : ℕ) ≠ 1)
```

**Back-translation**

If Li is a source of perfection and prime matter lacks this attribute, they differ. A separate assignment on natural numbers gives that attribute to two distinct indices, zero and one, while withholding it from two.

**Scope of the reconstruction**

The indices illustrate how Li and God might share one attribute. Whether Leibniz’s reading of the reports warrants their identification requires other premises.

[Lean 4 · liAndMatter](../../corpus/chapters/Leibniz.lean#L207)

```lean
theorem liAndMatter {A : Type} (S : A → Prop) (l m : A) :
    ((S l ∧ ¬ S m) → l ≠ m) ∧
    (∃ T : Nat → Prop, T 0 ∧ T 1 ∧ ¬ T 2 ∧ (0 : Nat) ≠ 1)
```

## LBN-017

**A mover distinct from the whole and a mover outside it**

G. W. Leibniz · Dissertatio de arte combinatoria · [Leipzig, 1666, sig. A3v, Demonstratio existentiae Dei, ax. 1 and steps 14–19 (PDF 17)](<https://archive.org/details/ita-bnc-mag-00000844-001/page/n16/mode/1up>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-017) · [本章](../../corpus/systems/Leibniz.md)

Leibniz collects the moving bodies into one whole and invokes a mover distinct from it. A part can be distinct from the whole. The model exhibits that possibility and shows why the inference to an incorporeal mover needs a reason for excluding the parts as movers of the whole. It takes the motion of the whole and its distinct mover for granted.

> Si quid movetur, datur aliud movens.

*Countermodel*

c whole · body ranges over the whole and its parts by hypothesis · part proper part of c · moves mover of c · B, P, M counterparts on ℕ with c = 0

**Formal logic**

```text
∀ (A : 𝒰) (body part moves : A → Prop) (c : A), (∀ x, body(x) ⟶ x = c ∨ part(x)) ⟶
(∃ x, moves(x) ∧ x ≠ c) ⟶ ((∀ x, moves(x) ⟶ ¬ part(x)) ⟶ ∃ x, moves(x) ∧ ¬ body(x))
∧ (∃ B P M : ℕ → Prop, (∀ x, B(x) ⟶ x = 0 ∨ P(x)) ∧ (∃ x, M(x) ∧ x ≠ 0) ∧ (∀ x,
B(x)) ∧ (∀ x, M(x) ⟶ P(x)))
```

**Back-translation**

Suppose every body is the whole or part of it and something else moves the whole. Excluding parts as movers yields an incorporeal mover. A separate model with whole zero satisfies the initial conditions while making every individual bodily and every mover a part.

**Scope of the reconstruction**

The proof assumes motion and a distinct mover. The additional exclusion is what disallows the numerical example. It leaves the later inference to infinite power untouched.

[Lean 4 · moverOfWhole](../../corpus/chapters/Leibniz.lean#L216)

```lean
theorem moverOfWhole {A : Type} (body part moves : A → Prop) (c : A)
    (allBodies : ∀ x, body x → x = c ∨ part x)
    (cause : ∃ x, moves x ∧ x ≠ c) :
    ((∀ x, moves x → ¬ part x) → ∃ x, moves x ∧ ¬ body x) ∧
    (∃ B P M : Nat → Prop, (∀ x, B x → x = 0 ∨ P x) ∧
      (∃ x, M x ∧ x ≠ 0) ∧ (∀ x, B x) ∧ (∀ x, M x → P x))
```

## LBN-018

**Recognition and articulable marks**

G. W. Leibniz · Meditationes de cognitione, veritate et ideis · [1684, Janet I (1900), pp. 621–622, paragraph beginning Obscura est notio](<https://la.wikisource.org/wiki/Meditationes_de_cognitione%2C_veritate_et_ideis#:~:text=non%20vero%20notis%20enuntiabilibus>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-018) · [本章](../../corpus/systems/Leibniz.md)

A person recognizes red yet may have to show it to someone else to convey the distinction. Under the assumption that discriminating marks exist, a comparison that eludes all the marks one can state requires some mark one cannot state. This distinguishes the performance of recognition from an explicit analysis of its basis.

> non vero notis enuntiabilibus

*Conditional inference*

has possession of a mark · say articulability · recognize recognition

**Formal logic**

```text
∀ (X K : 𝒰) (has : K → X → Prop) (say : K → Prop) (x : X) (recognize : X → Prop),
recognize(x) ⟶ (∀ y, y ≠ x ⟶ ∃ k, has(k,x) ∧ ¬ has(k,y)) ⟶ (∃ y, y ≠ x ∧ ∀ k, say(k)
⟶ has(k,x) ⟶ has(k,y)) ⟶ recognize(x) ∧ (∃ k, has(k,x) ∧ ¬ say(k)) ∧ ¬ (∀ y, y ≠ x ⟶
∃ k, say(k) ∧ has(k,x) ∧ ¬ has(k,y))
```

**Back-translation**

Suppose an object is recognized. For each rival there is a mark the object has and that rival lacks, yet one rival shares all the object’s articulable marks. The object is recognized and has at least one inarticulable mark. For at least one rival, no articulable mark of the object distinguishes it from that rival.

**Scope of the reconstruction**

The rival sharing all statable marks is a premise. Failure on that comparison leaves open which other comparisons a spoken description could settle.

[Lean 4 · discriminatingMarks](../../corpus/chapters/Leibniz.lean#L234)

```lean
theorem discriminatingMarks {X K : Type} (has : K → X → Prop) (say : K → Prop)
    (x : X) (recognize : X → Prop) (known : recognize x)
    (discern : ∀ y, y ≠ x → ∃ k, has k x ∧ ¬ has k y)
    (gap : ∃ y, y ≠ x ∧ ∀ k, say k → has k x → has k y) :
    recognize x ∧ (∃ k, has k x ∧ ¬ say k) ∧
    ¬ (∀ y, y ≠ x → ∃ k, say k ∧ has k x ∧ ¬ has k y)
```

## LBN-019

**A nonextended constituent**

G. W. Leibniz · La Monadologie · [§§1–3, Janet I, p. 707](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=aggregatum%20des%20simples>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-019) · [本章](../../corpus/systems/Leibniz.md)

Leibniz defines a composite as an aggregate of simples. This supplies a simple constituent once a composite is granted. Since extension would allow division into parts, the same constituent must lack extension. The aggregate premise already makes a commitment about what constitutes a composite.

> aggregatum des simples

*Conditional inference*

composite, simple, extended on individuals · part proper constituent (part first)

**Formal logic**

```text
∀ (A : 𝒰) (composite simple extended : A → Prop) (part : A → A → Prop), (∃ x,
composite(x)) ⟶ (∀ x, composite(x) ⟶ ∃ y, simple(y) ∧ part(y,x)) ⟶ (∀ y, simple(y) ⟶
¬ ∃ z, part(z,y)) ⟶ (∀ y, extended(y) ⟶ ∃ z, part(z,y)) ⟶ ∃ x y, composite(x) ∧
part(y,x) ∧ simple(y) ∧ ¬ extended(y)
```

**Back-translation**

Assume a composite exists, each composite has a simple constituent, simples lack proper parts and everything extended has a proper part. Then some composite has a simple, unextended constituent.

**Scope of the reconstruction**

The existence of a simple constituent comes from the account of aggregation. The proof adds the conclusion about extension for that constituent.

[Lean 4 · constituent](../../corpus/chapters/Leibniz.lean#L249)

```lean
theorem constituent {A : Type} (composite simple extended : A → Prop)
    (part : A → A → Prop) (existsC : ∃ x, composite x)
    (aggregate : ∀ x, composite x → ∃ y, simple y ∧ part y x)
    (indiv : ∀ y, simple y → ¬ ∃ z, part z y)
    (division : ∀ y, extended y → ∃ z, part z y) :
    ∃ x y, composite x ∧ part y x ∧ simple y ∧ ¬ extended y
```

## LBN-020

**The internal source of natural change**

G. W. Leibniz · La Monadologie · [§§7, 10–11, Janet I, pp. 707–708](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=un%20principe%20interne>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-020) · [本章](../../corpus/systems/Leibniz.md)

Leibniz traces the natural changes of each created monad to an internal principle. The proof assumes that each such change has a source and uses the exclusion of outside influence to locate that source within the monad.

> un principe interne

*Conditional inference*

A creatures · K principles · S simple · C undergoes natural change · origin(k,x) k accounts for the change of x · inside(k,x) k is internal to x

**Formal logic**

```text
∀ (A K : 𝒰) (S C : A → Prop) (origin inside : K → A → Prop), (∀ x, S(x) ⟶ C(x)) ⟶ (∀
x, C(x) ⟶ ∃ k, origin(k,x)) ⟶ (∀ x k, S(x) ⟶ ¬ inside(k,x) ⟶ ¬ origin(k,x)) ⟶ ∀ x,
S(x) ⟶ C(x) ∧ ∃ k, origin(k,x) ∧ inside(k,x)
```

**Back-translation**

Suppose every created simple undergoes natural change and every creature undergoing natural change has some source of that change. No principle external to a simple can be such a source for it. Every created simple then undergoes natural change and has an internal source of that change.

**Scope of the reconstruction**

Being outside is read as failing to be internal to this particular simple. Classical reasoning is needed to infer internality on that reading. The proof supplies no thesis of a unique source.

[Lean 4 · sourceOfChange](../../corpus/chapters/Leibniz.lean#L261)

```lean
theorem sourceOfChange {A K : Type} (S C : A → Prop)
    (origin inside : K → A → Prop)
    (changes : ∀ x, S x → C x)
    (sources : ∀ x, C x → ∃ k, origin k x)
    (closed : ∀ x k, S x → ¬ inside k x → ¬ origin k x) :
    ∀ x, S x → C x ∧ ∃ k, origin k x ∧ inside k x
```

## LBN-021

**One and the same created simple**

G. W. Leibniz · La Monadologie · [§§1–3, 7, 10–11, Janet I, pp. 707–708](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=les%20changements%20naturels>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-021) · [本章](../../corpus/systems/Leibniz.md)

Combining the opening account of composition with the later account of change requires both to concern the same created simple. The argument takes the constituent found in LBN-019 and applies LBN-020 to it. The restriction to creatures matters because the premise of continual change concerns created beings.

> les changements naturels

*Joint consequence*

A creatures · K principles · S simple · C undergoes natural change · origin(k,x) k accounts for the change of x · inside(k,x) k is internal to x · B composite · X extended · P(y,x) y proper part of x

Uses [LBN-019](#lbn-019) · [LBN-020](#lbn-020)

**Formal logic**

```text
∀ (A K : 𝒰) (B S X C : A → Prop) (P : A → A → Prop) (origin inside : K → A → Prop),
(∃ x, B(x)) ⟶ (∀ x, B(x) ⟶ ∃ y, S(y) ∧ P(y,x)) ⟶ (∀ y, S(y) ⟶ ¬ ∃ z, P(z,y)) ⟶ (∀ y,
X(y) ⟶ ∃ z, P(z,y)) ⟶ (∀ x, S(x) ⟶ C(x)) ⟶ (∀ x, C(x) ⟶ ∃ k, origin(k,x)) ⟶ (∀ x k,
S(x) ⟶ ¬ inside(k,x) ⟶ ¬ origin(k,x)) ⟶ ∃ x y, B(x) ∧ P(y,x) ∧ S(y) ∧ ¬ X(y) ∧ C(y)
∧ ∃ k, origin(k,y) ∧ inside(k,y)
```

**Back-translation**

Assume a composite exists, every composite has a simple constituent, simples lack proper parts and extended things have proper parts. Every created simple undergoes natural change, every creature undergoing such change has a source of it, and no external principle accounts for a simple’s change. Some composite has a simple, unextended constituent that undergoes natural change and has an internal source of that change.

**Scope of the reconstruction**

The same constituent witnesses simplicity, lack of extension and change. The domain is restricted to creatures so the inference never applies the law of created change to God.

[Lean 4 · createdSimple](../../corpus/chapters/Leibniz.lean#L274)

```lean
theorem createdSimple {A K : Type} (B S X C : A → Prop) (P : A → A → Prop)
    (origin inside : K → A → Prop)
    (b : ∃ x, B x) (g : ∀ x, B x → ∃ y, S y ∧ P y x)
    (i : ∀ y, S y → ¬ ∃ z, P z y) (d : ∀ y, X y → ∃ z, P z y)
    (c : ∀ x, S x → C x) (f : ∀ x, C x → ∃ k, origin k x)
    (e : ∀ x k, S x → ¬ inside k x → ¬ origin k x) :
    ∃ x y, B x ∧ P y x ∧ S y ∧ ¬ X y ∧ C y ∧ ∃ k, origin k y ∧ inside k y
```

## LBN-022

**Local reasons without a terminal member**

G. W. Leibniz · La Monadologie · [§§32, 36–37, Janet I, pp. 712–713](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=contingents%20ant%C3%A9rieurs>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-022) · [本章](../../corpus/systems/Leibniz.md)

Each contingent detail can lead back to another that invites the same analysis. The example indexes these reasons backwards and gives each member a further reason without ever reaching a terminal member. It tests the pointwise requirement alone. Asking for the sufficient reason of the whole series adds a different demand.

> contingents antérieurs

*Countermodel*

x, y indices of contingencies · R(y,x) y supplies a prior reason for x · higher indices point further back

Uses [LBN-005](#lbn-005)

**Formal logic**

```text
∃ R : ℕ → ℕ → Prop, (∀ x, ∃ y, R(y,x)) ∧ (∀ y x, R(y,x) ⟶ x < y) ∧ ¬ (∃ z, ¬ ∃ y,
R(y,z))
```

**Back-translation**

There is a relation on natural numbers giving every member at least one earlier reason, always at a higher index. No member of this series lacks a further reason.

**Scope of the reconstruction**

The witness supplies local reasons throughout the series. A sufficient reason for the existence of the entire series would answer a different question.

[Lean 4 · localReasons](../../corpus/chapters/Leibniz.lean#L286)

```lean
theorem localReasons :
    ∃ R : Nat → Nat → Prop, (∀ x, ∃ y, R y x) ∧
      (∀ y x, R y x → x < y) ∧ ¬ (∃ z, ¬ ∃ y, R y z)
```

## LBN-023

**A final ground and the division of beings**

G. W. Leibniz · La Monadologie · [§§36–38, Janet I, pp. 712–713](<https://fr.wikisource.org/wiki/Monadologie_%28%C3%89dition_Janet,_1900%29#:~:text=une%20substance%20n%C3%A9cessaire>)

[逐条核读](../../corpus/notes/entries/19-Leibniz.md#lbn-023) · [本章](../../corpus/systems/Leibniz.md)

Section 38 locates the last reason in a necessary substance. The reconstruction posits a final ground for the series and uses the assumption that whatever lacks necessity is contingent. That assumption supplies the extra step in LBN-014 from the exclusion of further reasons to necessity. Uniqueness is pursued in the next section.

> une substance nécessaire

*Conditional inference*

G ultimate ground of the series · C contingent · N necessary · R(y,x) y is a further reason for x

Uses [LBN-014](#lbn-014)

**Formal logic**

```text
∀ (A : 𝒰) (G C N : A → Prop) (R : A → A → Prop), (∃ x, G(x)) ⟶ (∀ x, C(x) ⟶ ∃ y,
R(y,x)) ⟶ (∀ x, G(x) ⟶ ¬ (∃ y, R(y,x))) ⟶ ¬ (∀ x, C(x)) ∧ ((∀ x, ¬ N(x) ⟶ C(x)) ⟶ ∃
x, G(x) ∧ ¬ C(x) ∧ N(x))
```

**Back-translation**

Suppose a final ground exists, every contingent being has a further reason and no final ground has one. It follows that not everything is contingent. If every being lacking necessity is contingent, some final ground is both noncontingent and necessary.

**Scope of the reconstruction**

Only the second conclusion assumes the division of beings. The existence of a final ground is granted at the outset and its uniqueness remains open.

[Lean 4 · seriesAndNecessity](../../corpus/chapters/Leibniz.lean#L300)

```lean
theorem seriesAndNecessity {A : Type} (G C N : A → Prop) (R : A → A → Prop)
    (series : ∃ x, G x) (psr : ∀ x, C x → ∃ y, R y x)
    (finality : ∀ x, G x → ¬ ∃ y, R y x) :
    ¬ (∀ x, C x) ∧ ((∀ x, ¬ N x → C x) → ∃ x, G x ∧ ¬ C x ∧ N x)
```
