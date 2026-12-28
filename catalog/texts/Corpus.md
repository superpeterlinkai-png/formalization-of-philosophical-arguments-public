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

[逐条核读](../../corpus/notes/entries/01-KrV.md#0103) · [本章](../../corpus/systems/Kant.md)

At A115–117 Kant relates the functions of sense, imagination and apperception to one experience. The note at A117 connects scattered empirical consciousness with one original consciousness. Kant requires that representations be capable of being connected in one consciousness. Our second premise supplies a common subject.

[Further reading and proofs](../../corpus/READINGS.md#c01)

**Formal logic**

```text
∀(R, E, S : 𝒰) (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R →
Prop) . (∀(r : R) . ∃(e : E) . canEnter(r, e)) ⟶ (∃(s : S) . ∀(e : E) . belongs(e,
s)) ⟶ (∀(r : R) (e : E) (s : S) . canEnter(r, e) ⟶ belongs(e, s) ⟶ canOwn(s, r)) ⟶
(∃(s : S) . ∀(r : R) . canOwn(s, r))
```

**Back-translation**

每个表象都能进入某个经验意识。所有经验意识都归于同一个主体。对任意表象、经验意识和主体，若该表象能进入这个意识，而这个意识归于该主体，则该主体能把该表象算作自己的。在这三个前提下，有一个主体能把每个表象都算作自己的。

**Scope of the reconstruction**

共同主体由第二个前提给出。只对这个主体要求第三条规则也足够推出结论，原公式则对任意主体要求它。结论说每个表象都能归于同一主体，并未要求同时意识到所有表象。

[Lean 4 · commonApperception](../../corpus/PhilosophyLean/KantCritiques.lean#L3961)

```lean
∀ {R E S : Type} (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R → Prop),
  (∀ (r : R), ∃ e, canEnter r e) →
    (∃ s, ∀ (e : E), belongs e s) →
      (∀ (r : R) (e : E) (s : S), canEnter r e → belongs e s → canOwn s r) → ∃ s, ∀ (r : R), canOwn s r
```

## C02

**A common consciousness and the temporal order of objects**

Kant · Critique of Pure Reason · [A177–178/B219–220, the principle of the Analogies](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

[逐条核读](../../corpus/notes/entries/01-KrV.md#0158) · [本章](../../corpus/systems/Kant.md)

At A177–178/B219–220 Kant connects the unity of apperception with the requirement that empirical determinations of time stand under general rules. The Analogies concern persistence, succession and simultaneity. In our example the indices are numbers, but the labels placed on them may be of any type.

[Further reading and proofs](../../corpus/READINGS.md#c02)

**Formal logic**

```text
Together(recordOfPast) ∧ (∀(K : 𝒰) (order : ℕ → K) . order(0) = order(1) ⟶
¬FormCriterion(order, λ(i : ℕ) . i = 0))
```

**Back-translation**

在给定的过去记录里，一个主体伴随所有项。任何把第 0 项和第 1 项标成一样的次序标记，都无法让人只凭标记认出哪一项是第 0 项。

**Scope of the reconstruction**

同一主体可以伴随记录中的各项。只要给零号与一号的标记相同，任何只读标记的判据都会把两者同等对待。经验类比中规定时间关系的各条规则还须分别论证。

[Lean 4 · unitedYetUndetermined](../../corpus/PhilosophyLean/KantCritiques.lean#L7322)

```lean
PhilosophyLean.KantCritiques.KrV.APath1781.Together PhilosophyLean.KantCritiques.KrV.recordOfPast ∧
  ∀ {K : Type} (order : Nat → K),
    order 0 = order 1 → ¬PhilosophyLean.KantCritiques.KrV.APath1781.FormCriterion order fun i => i = 0
```

## C03

**Existence judgments grounded in actual perception**

Kant · Critique of Pure Reason · [A219–226/B266–273, the postulates of empirical thought](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

[逐条核读](../../corpus/notes/entries/01-KrV.md#0264) · [本章](../../corpus/systems/Kant.md)

The second postulate connects actuality with the material conditions of experience. Perception of an effect can give access to something that is not immediately perceived. Closing a domain under given laws represents the reach of the inference after those laws have been specified.

[Further reading and proofs](../../corpus/READINGS.md#c03)

**Formal logic**

```text
∀(X : 𝒰) (start : X → Prop) (edge : X → X → Prop) . (∀(x : X) . start(x) ⟶
reached(start, edge, x)) ∧ (∀(x, y : X) . reached(start, edge, x) ⟶ edge(x, y) ⟶
reached(start, edge, y)) ∧ (∀(q : X → Prop) . (∀(x : X) . start(x) ⟶ q(x)) ⟶ (∀(x, y
: X) . q(x) ⟶ edge(x, y) ⟶ q(y)) ⟶ (∀(x : X) . reached(start, edge, x) ⟶ q(x)))
```

**Back-translation**

从起点沿给定关系有限步能到的范围，包含所有起点，沿该关系再走一步仍在其中。任何满足这两点的范围都包含它。

**Scope of the reconstruction**

从起点到自身的零步也算。最小性只相对于所给起点与关系成立，不能据此决定哪些经验法则有资格把两项连起来。

[Lean 4 · leastExtension](../../corpus/PhilosophyLean/KantCritiques.lean#L9588)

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

[逐条核读](../../corpus/notes/entries/01-KrV.md#0265) · [本章](../../corpus/systems/Kant.md)

Kant calls the warrant “comparatively a priori.” From the observed attraction of iron filings we infer the existence of magnetic matter. Given the constitution of our organs, Kant says, direct perception of this matter is impossible for us. A judgment prior to perception of the thing can still rest on an actual perception connected with it under the Analogies.

[Further reading and proofs](../../corpus/READINGS.md#c04)

**Formal logic**

```text
∀(X : 𝒰) (s : Sensibility(X)) (p : Perception(s)) (edge : X → X → Prop) . (∀(y, x :
X) . path(p, y, x) ↔ (∃(n : ℕ) . Steps(edge, y, n, x))) ⟶ (∀(x : X) . Actual(p, x) ↔
reached(perceived(p), edge, x))
```

**Back-translation**

若知觉所用的联系路径恰好等于沿给定关系走有限步，那么按该知觉判为现实的对象，恰好是从某个已知觉对象有限步可达的对象。

**Scope of the reconstruction**

左边把直接知觉和从所知觉者经许可路径到达的情形合起来。右边用零步保留直接知觉。路径与有限链双向对应是前提，铁屑受吸引与磁性物质的联系须另由经验法则给出。

[Lean 4 · meetActual](../../corpus/PhilosophyLean/KantCritiques.lean#L9603)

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

[逐条核读](../../corpus/notes/entries/01-KrV.md#0311) · [本章](../../corpus/systems/Kant.md)

Kant first keeps the condition of having a smell in both descriptions. A body with no smell meets neither. When the whole description is denied, an odourless body counts among the bodies that are not fragrant. This change in the scope of negation prepares his treatment of the world’s magnitude.

[Further reading and proofs](../../corpus/READINGS.md#c05)

**Formal logic**

```text
∀(D, P : Prop) . ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
```

**Back-translation**

把两种肯定描述分别写成“有气味且好闻”和“有气味且不好闻”。它们同时不成立，当且仅当没有气味。

**Scope of the reconstruction**

式中固定一个物体，D 表示有气味，P 表示好闻。第二种描述把非 P 限在 D 成立时。否定整个第一种描述则连全无气味也包括在内。原段从每个物体说到有些物体，量词变化在此略去。

[Lean 4 · neither](../../corpus/PhilosophyLean/KantCritiques.lean#L10556)

```lean
∀ (D P : Prop), ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
```

## C06

**What finitude and infinity both presuppose**

Kant · Critique of Pure Reason · [A504–506/B532–534, the magnitude of the world](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

[逐条核读](../../corpus/notes/entries/01-KrV.md#0314) · [本章](../../corpus/systems/Kant.md)

In applying the example to the world Kant asks what entitled us to treat the series of appearances as an independently given whole. An indefinite continuation of the regress supplies no completed magnitude. The model isolates the presupposition shared by the two determinations.

[Further reading and proofs](../../corpus/READINGS.md#c06)

**Formal logic**

```text
∀(whole, infinite, finite, split : Prop) . (infinite ↔ whole ∧ split) ⟶ (finite ↔
whole ∧ ¬split) ⟶ (¬infinite ∧ ¬finite ↔ ¬whole)
```

**Back-translation**

若无限等于整体已给定并满足某规定，有限等于整体已给定而不满足该规定，则两者都不成立恰好意味着整体未给定。

**Scope of the reconstruction**

两条释义都把世界当作大小已经确定的全体。否定无限本身尚未肯定有限，后者还肯定了这个全体。世界能否当作如此现成的全体，要回到二律背反的论证。

[Lean 4 · magnitude](../../corpus/PhilosophyLean/KantCritiques.lean#L10577)

```lean
∀ (whole infinite finite split : Prop), (infinite ↔ whole ∧ split) → (finite ↔ whole ∧ ¬split) → (¬infinite ∧ ¬finite ↔ ¬whole)
```

## C07

**Freedom as the ground of being of the moral law**

Kant · Critique of Practical Reason · [Preface, pp. 4–5 n. See also §5, pp. 51–52.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

[逐条核读](../../corpus/notes/entries/02-KpV.md#0328) · [本章](../../corpus/systems/Kant.md)

At AA 5:4 n. Kant calls freedom the ratio essendi of the moral law. Section 5 asks what sort of will could be determined by the mere legislative form of maxims. Our test treats validity for every subject across variations in desire as a necessary feature of the law.

[Further reading and proofs](../../corpus/READINGS.md#c07)

**Formal logic**

```text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ ¬Free(c) ⟶
¬Universal(valid(rule(c)))
```

**Back-translation**

假定立法根据若属于形式就不属于显象。若有显象足以立法，该规则便不可能对每个主体在每个情形中都有效。

**Scope of the reconstruction**

模型要求质料立法依赖一项可能缺席的欲求。因此普遍效力排除质料立法，再由形式不属显象推出消极意义的自由。定理取其逆否方向。它没有从自由推出道德律，也未把存在根据当成时间上在先的原因。

[Lean 4 · ratioEssendi](../../corpus/PhilosophyLean/KantCritiques.lean#L1641)

```lean
∀ {A I X : Type} (c : PhilosophyLean.KantCritiques.KpV.Preface.Account A I X),
  PhilosophyLean.KantCritiques.KpV.Preface.RationalForm c →
    ¬PhilosophyLean.KantCritiques.KpV.Preface.Free c → ¬PhilosophyLean.KantCritiques.KpV.Universal c.rule.valid
```

## C08

**The moral law as the ground of our knowledge of freedom**

Kant · Critique of Practical Reason · [Preface, pp. 4–5 and note. See §6 n., pp. 52–54, and §7 n., p. 56.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

[逐条核读](../../corpus/notes/entries/02-KpV.md#0329) · [本章](../../corpus/systems/Kant.md)

At AA 5:4 Kant distinguishes what makes the law possible from how we first recognise freedom. In the example of the threatened witness at AA 5:30, the witness acknowledges that he can refuse because he knows he ought to. C08 concerns any class of permitted interpretations under the stated assumptions. C09 constructs a particular pair. The witness’s own judgment is examined in threatenedWitness.

[Further reading and proofs](../../corpus/READINGS.md#c08)

**Formal logic**

```text
∀(A, I, X, W : 𝒰) (c : W → Account(A, I, X)) (allowed : W → Prop) . (∀(w : W) .
allowed(w) ⟶ RationalForm(c(w))) ⟶ (∃(w : W) . allowed(w) ∧
Universal(valid(rule(c(w))))) ⟶ (∃(w : W) . allowed(w) ∧ ¬Free(c(w))) ⟶ (∃(w : W) .
allowed(w) ∧ Free(c(w))) ∧ ¬Warrant(c, allowed) ∧ Warrant(c, WithLaw(c, allowed))
```

**Back-translation**

在允许的每种解释里，立法的形式根据都不属于显象。若其中一种满足普遍效力，又有一种缺少自由，则至少有一种具有自由。原范围不能保证自由，加入普遍效力限制后，剩余解释非空且全都具有自由。

**Scope of the reconstruction**

一种许可解释满足普遍效力，因而符合消极自由的条件。另一种许可解释不自由。按普遍效力筛选以后留下的解释至少有一种，而且每一种都符合自由条件。这是重构中对认识根据的理解。附证所说的证人即使不敢预言自己会拒作伪证，也得承认能够拒绝。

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

[逐条核读](../../corpus/notes/entries/02-KpV.md#0330) · [本章](../../corpus/systems/Kant.md)

Kant restricts what theoretical cognition can establish about freedom. We hold a record of antecedents fixed as a test of that restriction. The formal construction leaves the assignment of legislative authority free, so it cannot establish the practical reality of freedom.

[Further reading and proofs](../../corpus/READINGS.md#c09)

**Formal logic**

```text
[c : 𝔹 → Account(𝟙, 𝔹, Ground) ≔ λ(b : 𝔹) . casesOfWill(b, ⊥)] (∀(x : Ground) .
antecedent(c(true), x) ↔ antecedent(c(false), x)) ∧ (∃(w : 𝔹) . Free(c(w))) ∧
¬Warrant(c, λ(x : 𝔹) . ⊤) ∧ Warrant(c, WithLaw(c, λ(x : 𝔹) . ⊤))
```

**Back-translation**

所构造的两种解释具有相同的自然先因。至少一种容许自由，两种合看不能保证自由。只保留满足普遍法则的解释以后，可以保证自由。

**Scope of the reconstruction**

两例的自然前因谓词逐项相同，立法根据分别取形式和质料。前一种解释满足消极自由，后一种不满足。保留普遍有效者以后，前一种仍在。这项构造未穷尽关于同一行动的解释。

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

[逐条核读](../../corpus/notes/entries/03-KU.md#0670) · [本章](../../corpus/systems/Kant.md)

The antinomy arises because a judgment of taste solicits agreement even though a proof cannot compel assent. The difference between contesting a judgment and settling it by proof motivates the two uses of concept in §57.

[Further reading and proofs](../../corpus/READINGS.md#c10)

**Formal logic**

```text
∀(X, A, C : 𝒰) (t : Taste(A, X, C)) (a : A) (x : X) . Common(t) ⟶ Pure(t, a, x) ⟶
(actual(t, a, x, false) ⟶ Accounted(t, a, x)) ⟶ (∀(G : 𝒰) (grounds, determinate : G
→ Prop) . (Exemplary(t, x) ⟶ (∃(g : G) . grounds(g))) ⟶ (∀(g : G) . grounds(g) ⟶
determinate(g) ⟶ concept(t, a, x)) ⟶ (∃(g : G) . grounds(g) ∧ ¬determinate(g)) ∧
¬(∃(g : G) . grounds(g) ∧ determinate(g)))
```

**Back-translation**

给定共同的评判条件、一次纯粹鉴赏及无利害快感的说明。若要求普遍赞同需要某个根据，而任何确定的根据都会使本案由概念决定，则存在不确定的根据，且没有确定的根据。

**Scope of the reconstruction**

快感的说明先列出魅力、目的、概念和协调四种解释。纯粹性排除前三种，由协调连同共同条件得到应当赞同。再由普遍要求引进某一根据。式中尚未要求这项根据就是概念，也未由未确定推出不可规定。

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

Kant · Critique of the Power of Judgment · [§57, pp. 232–234, a confused concept of perfection and the possibility of proof](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

[逐条核读](../../corpus/notes/entries/03-KU.md#0672) · [本章](../../corpus/systems/Kant.md)

Kant considers a merely confused concept of the understanding, for example a concept of perfection to which the sensible intuition of the beautiful could correspond. It would leave proof possible in principle. Our reconstruction specifies what a successful clarification of such a ground would imply for the judgment under examination.

[Further reading and proofs](../../corpus/READINGS.md#c11)

**Formal logic**

```text
∀(G, X, A, C, W : 𝒰) (t : Taste(A, X, C)) (a : A) (x : X) . Common(t) ⟶ Pure(t, a,
x) ⟶ (actual(t, a, x, false) ⟶ Accounted(t, a, x)) ⟶ (∀(grounds, canSpecify : G →
Prop) (clarifies : G → W → Prop) . (Exemplary(t, x) ⟶ (∃(g : G) . grounds(g))) ⟶
(∀(g : G) . canSpecify(g) ⟶ (∃(w : W) . clarifies(g, w))) ⟶ (∀(g : G) (w : W) .
grounds(g) ⟶ clarifies(g, w) ⟶ concept(t, a, x)) ⟶ (∃(g : G) . grounds(g) ∧
¬canSpecify(g)) ∧ ¬(∃(g : G) (w : W) . grounds(g) ∧ clarifies(g, w)))
```

**Back-translation**

沿用共同条件、纯粹性和快感说明。若普遍赞同要有根据、凡可规定者都可在某情形中得到澄清、澄清任何根据就会使本案由概念决定，则至少一个根据无法规定，且没有任何根据得到澄清。

**Scope of the reconstruction**

这里给澄清加了两个条件。可规定的候选项在某种情形下能得到澄清。再假定一个根据只要在任一情形下得到澄清，就会使当前判断由概念决定。凭这条跨情形的联系，才从此刻未确定推进到原则上不可规定。

[Lean 4 · indeterminable](../../corpus/PhilosophyLean/KantCritiques.lean#L9253)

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

[逐条核读](../../corpus/notes/entries/03-KU.md#0673) · [本章](../../corpus/systems/Kant.md)

At AA 5:340 Kant says that dissolving the apparent contradiction requires showing how the two claims could be compatible. He considers a concept indeterminable by intuition and speaks of what might be regarded as the supersensible substrate of humanity. Our example tests what the bare existence of such a ground in each interpretation would establish.

[Further reading and proofs](../../corpus/READINGS.md#c12)

**Formal logic**

```text
∃(grounds : 𝔹 → Option(𝔹) → Prop) (canSpecify : Option(𝔹) → Prop) . (∀(w : 𝔹) . (∃(g
: Option(𝔹)) . grounds(w, g)) ∧ ¬(∃(g : Option(𝔹)) . grounds(w, g) ∧ canSpecify(g)))
∧ (∃(g : Option(𝔹)) . canSpecify(g)) ∧ ¬(∃(g : Option(𝔹)) . ∀(w : 𝔹) . grounds(w,
g))
```

**Back-translation**

有一种安排使两个场合各有根据、各自的根据都不可规定。同时有可规定的候选项，却没有一项在两个场合都充当根据。

**Scope of the reconstruction**

两个场合分别用不同的候选项作根据。另有一项可规定，却不在任一场合充当根据。因此各有不可规定的根据尚不足以认出同一个根据。康德在第 57 节对超感性基底的说明须另读。

[Lean 4 · resolutionWithoutIdentification](../../corpus/PhilosophyLean/KantCritiques.lean#L9279)

```lean
∃ grounds canSpecify,
  (∀ (w : Bool), (∃ g, grounds w g) ∧ ¬∃ g, grounds w g ∧ canSpecify g) ∧ (∃ g, canSpecify g) ∧ ¬∃ g, ∀ (w : Bool), grounds w g
```

## C13

**Each sees the other doing the same**

Hegel · Phenomenology of Spirit · [IV A, ¶¶182–184, GW 9, 110](<https://hegel.idealismedition.com/text.html?work=gw-9>)

[逐条核读](../../corpus/notes/entries/04-PhG.md#0821) · [本章](../../corpus/systems/Hegel.md)

Paragraph 182 says that each does what it does only insofar as the other does the same. Each also sees the other doing it. We take the content of the deed to be shared, keeping the two acts and the two perspectives distinct.

[Further reading and proofs](../../corpus/READINGS.md#c13)

**Formal logic**

```text
∀(A, D : 𝒰) (acts : A → D → Prop) (sees : A → A → D → Prop) (a, b : A) (d : D) .
(acts(a, d) ⟶ acts(b, d)) ⟶ (acts(b, d) ⟶ acts(a, d)) ⟶ (acts(a, d) ⟶ sees(a, b, d))
⟶ (acts(b, d) ⟶ sees(b, a, d)) ⟶ acts(a, d) ∨ acts(b, d) ⟶ acts(a, d) ∧ acts(b, d) ∧
sees(a, b, d) ∧ sees(b, a, d)
```

**Back-translation**

在承认的运动中，若每一方都只在对方也做同一件事时才做成这件事，且各自在做时都看见对方也这样做，那么只要有一方做成了，双方就都做成了，各自也都看见了对方这样做。

**Scope of the reconstruction**

第 182 段说所要发生的事只有通过双方才得以实现。acts 限于这里实现了的活动。d 记同一内容，两方各自的活动和所见分别记下。第 184 段还要说明各自怎样通过对方回到自己。

[Lean 4 · actingAndSeeing](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L342)

```lean
∀ (A D : Type) (acts : A → D → Prop) (sees : A → A → D → Prop) (a b : A) (d : D),
  (acts a d → acts b d) →
    (acts b d → acts a d) →
      (acts a d → sees a b d) →
        (acts b d → sees b a d) → acts a d ∨ acts b d → acts a d ∧ acts b d ∧ sees a b d ∧ sees b a d
```

## C14

**The acknowledgement the lord receives**

Hegel · Phenomenology of Spirit · [IV A, ¶191, GW 9, 113](<https://hegel.idealismedition.com/text.html?work=gw-9>)

[逐条核读](../../corpus/notes/entries/04-PhG.md#0822) · [本章](../../corpus/systems/Hegel.md)

In both moments the servant posits himself as inessential and does to himself what the lord does to him. Hegel identifies the further moment required for recognition proper by specifying what the lord would do to himself and what the servant would do to the lord.

[Further reading and proofs](../../corpus/READINGS.md#c14)

**Formal logic**

```text
∀(A : 𝒰) (setsAside : A → A → Prop) (lord, servant : A) (works, bound, acknowledged,
full : Prop) . works ⟶ bound ⟶ (works ⟶ bound ⟶ setsAside(servant, servant)) ⟶
(setsAside(servant, servant) ⟶ acknowledged) ⟶ setsAside(lord, servant) ⟶
¬(setsAside(lord, lord) ∧ setsAside(servant, lord)) ⟶ (full ⟶ (setsAside(lord,
servant) ⟶ setsAside(lord, lord)) ∧ (setsAside(servant, servant) ⟶
setsAside(servant, lord))) ⟶ acknowledged ∧ setsAside(servant, servant) ∧ ¬full
```

**Back-translation**

服役者加工物，又依附于一定的定在。若他在这两方面扬弃了自己的自为存在，主人由此得到承认，而主人也对他这样做，那么在主人对自己、服役者对主人这两项做法没有一同具备时，只要真正的承认要求前者把对服役者的做法用于自己、后者把对自己的做法用于主人，主人就得到了承认，服役者也扬弃了自己的自为存在，真正的承认却尚未实现。

**Scope of the reconstruction**

setsAside 的第一项是行动者，第二项指明谁的自为存在被扬弃。acknowledged 专指第 191 段开头对主人而言的被承认。段末说一个环节欠缺，式中把该环节的两个分句合起来否定。

[Lean 4 · acknowledgementInService](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L359)

```lean
∀ (A : Type) (setsAside : A → A → Prop) (lord servant : A) (works bound acknowledged full : Prop),
  works →
    bound →
      (works → bound → setsAside servant servant) →
        (setsAside servant servant → acknowledged) →
          setsAside lord servant →
            ¬(setsAside lord lord ∧ setsAside servant lord) →
              (full →
                  (setsAside lord servant → setsAside lord lord) ∧
                    (setsAside servant servant → setsAside servant lord)) →
                acknowledged ∧ setsAside servant servant ∧ ¬full
```

## C15

**Certainty in the trial by death**

Hegel · Phenomenology of Spirit · [IV A, ¶188, GW 9, 112](<https://hegel.idealismedition.com/text.html?work=gw-9>)

[逐条核读](../../corpus/notes/entries/04-PhG.md#0823) · [本章](../../corpus/systems/Hegel.md)

Hegel first specifies what becomes certain through death and then for whom it fails to become certain. He describes the interruption of the reciprocal return through consciousness. We read this return as a condition for the certainty in question to be achieved by the participants themselves.

[Further reading and proofs](../../corpus/READINGS.md#c15)

**Formal logic**

```text
∀(P : 𝒰) (fought, receivesBack, certainFor : P → Prop) (death, riskEvident : Prop) .
death ⟶ (death ⟶ riskEvident) ⟶ (∀(x : P) . fought(x) ⟶ death ⟶ ¬receivesBack(x)) ⟶
(∀(x : P) . fought(x) ⟶ certainFor(x) ⟶ receivesBack(x)) ⟶ riskEvident ∧ (∀(x : P) .
fought(x) ⟶ ¬certainFor(x))
```

**Back-translation**

争斗以死亡告终。若死亡使双方曾冒生命之险、轻视自己和对方的生命成为确定的事，也使参战的各方都不能再通过意识从对方收回自己，而各方要在这次考验中获得上述确定性又都须有这样的返回，那么这件事虽已确定，参战的各方却都未能由此取得这份确定性。

**Scope of the reconstruction**

第 188 段先说确定了什么，紧接着说这份确定性没有为参与争斗者而成立。把后文所说的相互交还和收回读成取得这份确定性的必要条件，是这里补出的推理。

[Lean 4 · certaintyInTheTrial](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L376)

```lean
∀ (P : Type) (fought receivesBack certainFor : P → Prop) (death riskEvident : Prop),
  death →
    (death → riskEvident) →
      (∀ (x : P), fought x → death → ¬receivesBack x) →
        (∀ (x : P), fought x → certainFor x → receivesBack x) → riskEvident ∧ ∀ (x : P), fought x → ¬certainFor x
```

## C16

**The standpoint first adopted and finally attained**

Hegel · Encyclopedia of the Philosophical Sciences · [§§17, 574, GW 20, 59, 569](<https://hegel.idealismedition.com/text.html?work=gw-20>)

[逐条核读](../../corpus/notes/entries/05-Enz.md#1097) · [本章](../../corpus/systems/Hegel.md)

Section 17 requires the standpoint that first appears immediate to become the final result within science. Section 574 describes the logical as the universality confirmed in concrete content as its actuality. Reading this as the fulfilment of §17 gives the second premise.

[Further reading and proofs](../../corpus/READINGS.md#c16)

**Formal logic**

```text
∀(P, C : 𝒰) (opening, immediateAtFirst, lastResult : P → Prop) (confirmedIn : P → C
→ Prop) . (∀(p : P) . opening(p) ⟶ immediateAtFirst(p) ∧ lastResult(p)) ⟶ (∀(p : P)
. opening(p) ⟶ lastResult(p) ⟶ (∃(c : C) . confirmedIn(p, c))) ⟶ ∀(p : P) .
opening(p) ⟶ (∃(c : C) . immediateAtFirst(p) ∧ lastResult(p) ∧ confirmedIn(p, c))
```

**Back-translation**

若哲学开头所取的立场起初显为直接的，且在科学中成为最后的结果，又若作为结果的这一立场的普遍性已在具体内容中得到证实，那么就开头的同一立场，便能指出它起初显出的直接性、它作为结果的地位和证实其普遍性的内容。

**Scope of the reconstruction**

第 17 节所说的立场是思维以自身为对象。这里把第 574 节所说逻辑的东西读成这一要求的实现。起初直接和终点得到证实各有其时。

[Lean 4 · theStandpointRecoveredInScience](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1571)

```lean
∀ (P C : Type) (opening immediateAtFirst lastResult : P → Prop) (confirmedIn : P → C → Prop),
  (∀ (p : P), opening p → immediateAtFirst p ∧ lastResult p) →
    (∀ (p : P), opening p → lastResult p → ∃ c, confirmedIn p c) →
      ∀ (p : P), opening p → ∃ c, immediateAtFirst p ∧ lastResult p ∧ confirmedIn p c
```

## C17

**The circle of mutually presupposing mediations**

Hegel · Encyclopedia of the Philosophical Sciences · [§§183, 185–189, GW 20, 193–198](<https://hegel.idealismedition.com/text.html?work=gw-20>)

[逐条核读](../../corpus/notes/entries/05-Enz.md#1098) · [本章](../../corpus/systems/Hegel.md)

In §189 each premise of the first figure receives its mediation in one of the other two. They in turn presuppose the other figures. Following the mediation of both premises, starting with any one figure, brings all three into consideration.

[Further reading and proofs](../../corpus/READINGS.md#c17)

**Formal logic**

```text
∀(included : MediatingFigure → Prop) . (∃(f : MediatingFigure) . included(f)) ⟶ (∀(f
: MediatingFigure) . included(f) ⟶ (∃(g, h : MediatingFigure) . included(g) ∧
included(h) ∧ mediatedLink(g) = firstPremise(f) ∧ mediatedLink(h) =
secondPremise(f))) ⟶ ∀(j : MediatingFigure) . included(j)
```

**Back-translation**

在原书列出的三格中，若已取入至少一格，且每取入一格，也取入中介其两个前提的格，那么三格都在其中。

**Scope of the reconstruction**

各前提按所联的两项来记。第 189 节说中介的完成还只是在自身中，表现为相互预设的中介所成的圆圈。这里追踪各格的依存关系。

[Lean 4 · theCircleOfMediations](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1584)

```lean
∀ (included : PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.MediatingFigure → Prop),
  (∃ f, included f) →
    (∀ (f : PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.MediatingFigure),
        included f →
          ∃ g h,
            included g ∧
              included h ∧
                PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.mediatedLink g =
                    PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.firstPremise f ∧
                  PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.mediatedLink h =
                    PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.secondPremise f) →
      ∀ (j : PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.MediatingFigure), included j
```

## C18

**Nature and spirit across the three syllogisms**

Hegel · Encyclopedia of the Philosophical Sciences · [§§575–577, GW 20, 569–571](<https://hegel.idealismedition.com/text.html?work=gw-20>)

[逐条核读](../../corpus/notes/entries/05-Enz.md#1099) · [本章](../../corpus/systems/Hegel.md)

The first two appearances are the very ones to which §577 refers back. The third middle is self-knowing reason. The final premise spells out what the third syllogism says about spirit, nature and the two appearances.

[Further reading and proofs](../../corpus/READINGS.md#c18)

**Formal logic**

```text
∀(S, T : 𝒰) (middle, presupposed, universalEnd, manifestation : S → T → Prop) (one,
two, three : S) (nature, spirit, reason : T) . middle(one, nature) ⟶ middle(two,
spirit) ⟶ presupposed(two, nature) ⟶ middle(three, reason) ⟶ (∀(r : T) .
middle(three, r) ⟶ presupposed(three, spirit) ∧ universalEnd(three, nature) ∧
manifestation(one, r) ∧ manifestation(two, r)) ⟶ (∃(n, s, r : T) . middle(one, n) ∧
presupposed(two, n) ∧ universalEnd(three, n) ∧ middle(two, s) ∧ presupposed(three,
s) ∧ middle(three, r) ∧ manifestation(one, r) ∧ manifestation(two, r))
```

**Back-translation**

自然在第一次推论中居中。精神在第二次居中并以自然为前提。若第三次以自知的理性为中项，并按第 577 节规定精神、自然与前两种显现的位置，就能沿三次推论指认出同一自然先居中、继为前提、终为普遍端项，同一精神先居中而后为前提。前两种显现又都是这同一理性的显现。

**Scope of the reconstruction**

one、two、three 指原文的三次推论。前两次也就是末节回指的两种显现。每个称谓的所指沿用到下一次推论。末项所用的是第 577 节的自知理性。

[Lean 4 · natureAndSpiritInTheThreeSyllogisms](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1603)

```lean
∀ (S T : Type) (middle presupposed universalEnd manifestation : S → T → Prop) (one two three : S)
  (nature spirit reason : T),
  middle one nature →
    middle two spirit →
      presupposed two nature →
        middle three reason →
          (∀ (r : T),
              middle three r →
                presupposed three spirit ∧ universalEnd three nature ∧ manifestation one r ∧ manifestation two r) →
            ∃ n s r,
              middle one n ∧
                presupposed two n ∧
                  universalEnd three n ∧
                    middle two s ∧ presupposed three s ∧ middle three r ∧ manifestation one r ∧ manifestation two r
```

## C19

**When additional work increases the surplus**

Hegel · Elements of the Philosophy of Right · [§245, first printing, p. 233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

[逐条核读](../../corpus/notes/entries/06-GPR.md#1361) · [本章](../../corpus/systems/Hegel.md)

In §245 Hegel says that providing work would increase the volume of goods. He associates the existing difficulty with an excess of products and a relative shortage of consumers who are themselves producers. We leave the amounts of extra output and extra consumption open.

[Further reading and proofs](../../corpus/READINGS.md#c19)

**Formal logic**

```text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(extra, absorbed : ℕ) . output ∸ demand
< (output + extra) ∸ (demand + absorbed) ↔ absorbed < extra)
```

**Back-translation**

产量起初不低于需求时，剩余产品数量严格增加，当且仅当新增产量超过新增吸收量。

**Scope of the reconstruction**

减法最低取零。在原有产出不低于需求时，若增加就业也增加消费，便须比较两个增量。相等时余量不变。原文没有给出一个就业安排能多吸收多少产品。

[Lean 4 · excess_grows](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L5096)

```lean
∀ {output demand : Nat},
  demand ≤ output → ∀ (extra absorbed : Nat), output - demand < output + extra - (demand + absorbed) ↔ absorbed < extra
```

## C20

**Subsistence and the consequences of each expedient**

Hegel · Elements of the Philosophy of Right · [§245, first printing, pp. 232–233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

[逐条核读](../../corpus/notes/entries/06-GPR.md#1362) · [本章](../../corpus/systems/Hegel.md)

Hegel considers direct maintenance at the usual standard of living and subsistence mediated by work. He connects the former with a cost to independence and honour and the latter with a growth of output where productive consumers are already relatively scarce. The last inference depends on the circumstances in §245.

[Further reading and proofs](../../corpus/READINGS.md#c20)

**Formal logic**

```text
∀(M : 𝒰) (direct, byWork, secured, withoutWork, conflicts, moreGoods, worsens : M →
Prop) . (∀(m : M) . direct(m) ⟶ secured(m) ∧ withoutWork(m)) ⟶ (∀(m : M) .
secured(m) ⟶ withoutWork(m) ⟶ conflicts(m)) ⟶ (∀(m : M) . byWork(m) ⟶ moreGoods(m))
⟶ (∀(m : M) . byWork(m) ⟶ moreGoods(m) ⟶ worsens(m)) ⟶ ∀(m : M) . direct(m) ∨
byWork(m) ⟶ (direct(m) ∧ secured(m) ∧ conflicts(m)) ∨ (byWork(m) ∧ moreGoods(m) ∧
worsens(m))
```

**Back-translation**

按第 245 节的两种设想，足额直接供养能保障生计，生计未经劳动中介就同自立与荣誉的感受相冲突。靠提供工作来维持生计会使产量增加，在这里所说的情形下增产又会加重困难。于是，凡属这两种办法的，就有直接供养保住生计而有上述冲突，或由工作增产而加重困难。

**Scope of the reconstruction**

每一项后果都跟同一种办法相连。由增产到困难加重，用到黑格尔对既有产品过剩而自己也生产的消费者相对不足的判断。量词只及这里所谈的办法。

[Lean 4 · provisionAndItsConsequences](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L5105)

```lean
∀ (M : Type) (direct byWork secured withoutWork conflicts moreGoods worsens : M → Prop),
  (∀ (m : M), direct m → secured m ∧ withoutWork m) →
    (∀ (m : M), secured m → withoutWork m → conflicts m) →
      (∀ (m : M), byWork m → moreGoods m) →
        (∀ (m : M), byWork m → moreGoods m → worsens m) →
          ∀ (m : M), direct m ∨ byWork m → direct m ∧ secured m ∧ conflicts m ∨ byWork m ∧ moreGoods m ∧ worsens m
```

## C21

**The destinations of the search for consumers**

Hegel · Elements of the Philosophy of Right · [§246, first printing, pp. 233–234](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

[逐条核读](../../corpus/notes/entries/06-GPR.md#1363) · [本章](../../corpus/systems/Hegel.md)

Section 246 describes the peoples among whom this particular civil society seeks consumers. The relative clause links their lesser supply to the very means that the society has in excess. Hegel also mentions a difference in industrial skill. The verb at the end is to seek.

[Further reading and proofs](../../corpus/READINGS.md#c21)

**Formal logic**

```text
∀(P, G : 𝒰) (seeksAmong, lessIndustry : P → Prop) (inSurplus : G → Prop) (lessOf : P
→ G → Prop) . (∃(p : P) . seeksAmong(p) ∧ ((∃(g : G) . inSurplus(g) ∧ lessOf(p,g)) ∨
lessIndustry(p))) ↔ (∃(p : P) (g : G) . seeksAmong(p) ∧ inSurplus(g) ∧ lessOf(p,g))
∨ (∃(p : P) . seeksAmong(p) ∧ lessIndustry(p))
```

**Back-translation**

就这一市民社会而言，它到别的民族中去寻找消费者，所往之处或在本地过剩的某种资料上较为缺乏，或工艺一般地较为落后。等价地说，或有一个所往的民族和一种这里过剩而那里较少的资料，或有所往的民族在工艺上较为落后。

**Scope of the reconstruction**

黑格尔在这里所作的比较限定了寻找的去向。两地说的是同一种资料。后一个分句改说一般的工艺，未指明一件特定产品。两种描述可以同时适用。句末用的是 suchen。

[Lean 4 · thePeoplesAmongWhomConsumersAreSought](../../corpus/PhilosophyLean/HegelSpiritRight.lean#L5122)

```lean
∀ (P G : Type) (seeksAmong lessIndustry : P → Prop) (inSurplus : G → Prop) (lessOf : P → G → Prop),
  (∃ p, seeksAmong p ∧ ((∃ g, inSurplus g ∧ lessOf p g) ∨ lessIndustry p)) ↔
    (∃ p g, seeksAmong p ∧ inSurplus g ∧ lessOf p g) ∨ ∃ p, seeksAmong p ∧ lessIndustry p
```

## C22

**Why an absolute beginning cannot already be determinate**

Hegel · Science of Logic · [GW 11, 33, 36–38, the argument from the absolute beginning](<https://hegel.idealismedition.com/text.html?work=gw-11>)

[逐条核读](../../corpus/notes/entries/07-WdL.md#1447) · [本章](../../corpus/systems/Hegel.md)

An analysis of the representation of a beginning can turn up a relation between what is already there and what is yet to be. Taking this concrete unity as the immediate beginning would presuppose the mediation that produced it. At GW 11, 38 Hegel says that the beginning is to be no result.

[Further reading and proofs](../../corpus/READINGS.md#c22)

**Formal logic**

```text
∀(F : 𝒰) (p : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ EmptyContent(p)
```

**Back-translation**

在给定的规定分析下，若开端没有中介，就不存在属于其内容的规定。

**Scope of the reconstruction**

分析把规定所作的区分分为对外的区别与内部差别，要求每项规定至少占一种，每种区分都须有相应中介。附证放开分类的数目，仍要求对每项规定都能找出一项需要中介的区分。

[Lean 4 · unmediatedBeginning](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L92)

```lean
∀ {F : Type} {p : F → Prop} (a : PhilosophyLean.HegelLogic.Analysis p),
  PhilosophyLean.HegelLogic.Unmediated a → PhilosophyLean.HegelLogic.EmptyContent p
```

## C23

**How pure being and pure nothing agree in content**

Hegel · Science of Logic · [GW 11, 33, 43–45, from the absolute beginning to sameness of content](<https://hegel.idealismedition.com/text.html?work=gw-11>)

[逐条核读](../../corpus/notes/entries/07-WdL.md#1450) · [本章](../../corpus/systems/Hegel.md)

The descriptions of pure being and pure nothing each withhold determinate content. Agreement on the recorded marks follows. The names still occupy different places in the exposition.

[Further reading and proofs](../../corpus/READINGS.md#c23)

**Formal logic**

```text
∀(F : 𝒰) (being, nothing : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶
EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(nothing, being)
```

**Back-translation**

若纯有按给定分析没有中介，纯无又没有任何规定，则两者同具相同内容，且找不到一个纯无具备而纯有缺少的规定。

**Scope of the reconstruction**

纯有的内容为空是从开端分析和无中介推出的。纯无的内容为空另列作前提，依据是纯无段对空的直观与思维的说明。逐一比对规定还未涉及过渡。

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

[逐条核读](../../corpus/notes/entries/07-WdL.md#1452) · [本章](../../corpus/systems/Hegel.md)

At GW 11, 44–45 Hegel says that being and nothing have each already passed into the other. He insists on their absolute distinction and the immediate vanishing of each in its opposite. The test asks what can be inferred from agreement on a list of determinations when no rule connects that list to the transition relation.

[Further reading and proofs](../../corpus/READINGS.md#c24)

**Formal logic**

```text
∃(v : Pole → 𝔹 → Prop) . SameContent(v(being), v(nothing)) ∧ (∃(r, s : Pole → Pole →
Prop) . BothWays(r) ∧ ¬BothWays(s))
```

**Back-translation**

存在一种赋值，使有和无具有相同内容。另可找到两种关系，一种有两个方向的过渡，另一种不具备这两个方向。

**Scope of the reconstruction**

公式中第二种关系只须并非两向同时成立。证明选的是两个方向都不通的见证，还把两处内容取空。范围检验改用相同的非空内容。若只剩两个位置，另要求处处有去处且不得停在原位，附证已能推出双向通达，无须比较内容。

[Lean 4 · transitionUnderdetermined](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L153)

```lean
∃ v,
  PhilosophyLean.HegelLogic.SameContent (v PhilosophyLean.HegelLogic.Pole.being) (v PhilosophyLean.HegelLogic.Pole.nothing) ∧
    ∃ r s, PhilosophyLean.HegelLogic.BothWays r ∧ ¬PhilosophyLean.HegelLogic.BothWays s
```

## C25

**Marks that distinguish zero from one**

Frege · The Foundations of Arithmetic · [§88, pp. 100–101, especially p. 100 n. ** (Gutenberg n. 103). Compare §§74–78](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#1917) · [本章](../../corpus/systems/Frege.md)

Frege questions the idea that an analytic judgment merely extracts a mark from a subject concept. His geometrical comparison concerns the boundaries drawn by definitions. The footnote also covers disjunction. The test with zero and one uses earlier definitions to illustrate that argument.

[Further reading and proofs](../../corpus/READINGS.md#c25)

**Formal logic**

```text
∀(A, I : 𝒰[u]) (C : Counting(A, A)) (test : I → A → Prop) . (∀(i : I) . test(i,
zero(C)) ↔ test(i, one(C))) ⟶ ¬(∃(m : Marks(I)) . ∀(x : A) . satisfies(test, x, m) ↔
(∃(d : A) . Next(C, d, x)))
```

**Back-translation**

若每个给定标志对零与一的判定相同，就不能用这些标志构成一个条件，使它恰好识别有前驱的对象。

**Scope of the reconstruction**

Marks 从各个标志出发，有限次用合取和析取组合。一紧接零，零却没有直接前项。若初始标志一概不能区分零和一，这两种组合都划不出所求的边界。

[Lean 4 · newBoundary](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L4322)

```lean
∀ {A I : Type u} (C : PhilosophyLean.Frege.Book.Counting A A) (test : I → A → Prop),
  (∀ (i : I), test i C.zero ↔ test i (PhilosophyLean.Frege.Book.one C)) →
    ¬∃ m, ∀ (x : A), PhilosophyLean.Frege.Book.Series.satisfies test x m ↔ ∃ d, C.Next d x
```

## C26

**Two functions with the same range can differ in continuity**

Frege · The Foundations of Arithmetic · [§88, p. 100. Modern neighbourhood model of the continuity example](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#2012) · [本章](../../corpus/systems/Frege.md)

Frege names continuity as a case in which the determinations work together. This pair of functions is our example of how assigning the same range can fail to capture the way inputs and outputs covary.

[Further reading and proofs](../../corpus/READINGS.md#c26)

**Formal logic**

```text
(∀(m : Marks(𝔹)) . satisfies(hits, π₁, m) ↔ satisfies(hits, π₂, m)) ∧ atPoint(near,
disc, π₁, ⟨false, false⟩) ∧ ¬atPoint(near, disc, π₂, ⟨false, false⟩)
```

**Back-translation**

在这个二元坐标例里，每个由取值标志组成的测试对两个投影给出相同结果。第一个投影在指定点连续，第二个却不连续。

**Scope of the reconstruction**

标志只问某个值能否取到。两投影都能取到两个值。在（假，假）处，任一输入邻域都含（假，真），第一坐标不变而第二坐标已变。此例中的邻域和测试族由我们选定。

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

[逐条核读](../../corpus/notes/entries/08-Frege.md#1918) · [本章](../../corpus/systems/Frege.md)

Frege names continuity as a fruitful definition whose determinations work together. In this modern test a neighbourhood in the final space determines the choice of an intermediate neighbourhood, which in turn sets the task for the first map. Frege gives no neighbourhood proof of composition in §§88–90.

[Further reading and proofs](../../corpus/READINGS.md#c27)

**Formal logic**

```text
∀(X, Y, Z : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (W : Z → (Z →
Prop) → Prop) (f : X → Y) (g : Y → Z) (x : X) . atPoint(U, V, f, x) ⟶ atPoint(V, W,
g, f(x)) ⟶ atPoint(U, W, λ(a : X) . g(f(a)), x)
```

**Back-translation**

若第一个函数在给定点连续，第二个函数在第一函数给出的像点连续，则它们的复合在原点连续。

**Scope of the reconstruction**

从终点逐次选回中间邻域和起点邻域就得到复合的条件。式中的三个集合族甚至无须满足通常的邻域系公理。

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

[逐条核读](../../corpus/notes/entries/08-Frege.md#2013) · [本章](../../corpus/systems/Frege.md)

In our reconstruction of the example in §88 the order of the quantifiers matters. Replacing a neighbourhood contained in an inverse image with the whole inverse image uses upward closure. This is a requirement of the chosen mathematical language.

[Further reading and proofs](../../corpus/READINGS.md#c28)

**Formal logic**

```text
∀(X, Y : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (f : X → Y) (x :
X) . (∀(s, t : X → Prop) . U(x, s) ⟶ (∀(a : X) . s(a) ⟶ t(a)) ⟶ U(x, t)) ⟶
(atPoint(U, V, f, x) ↔ (∀(t : Y → Prop) . V(f(x), t) ⟶ U(x, λ(a : X) . t(f(a)))))
```

**Back-translation**

若一个点的邻域向扩大后的集合封闭，则函数在该点连续，当且仅当像点的每个邻域取逆像后都是原点的邻域。

**Scope of the reconstruction**

原点指给定的 x。从逆像含有一个输入邻域到逆像本身也是邻域，这一方向可用扩大封闭。反向只须拿逆像本身作见证。

[Lean 4 · inverseImage](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L11948)

```lean
∀ {X Y : Type} (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (f : X → Y) (x : X),
  (∀ (s t : X → Prop), U x s → (∀ (a : X), s a → t a) → U x t) →
    (PhilosophyLean.Frege.Book.Neighbourhood.atPoint U V f x ↔ ∀ (t : Y → Prop), V (f x) t → U x fun a => t (f a))
```

## C29

**Singleton neighborhoods separate the two formulations**

Frege · The Foundations of Arithmetic · [§90, pp. 102–103. Modern test of an omitted closure condition](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#2014) · [本章](../../corpus/systems/Frege.md)

The singleton family tests our abbreviation in case 28. It deliberately lacks upward closure. At §90 Frege is assessing the work still required to show that arithmetic is analytic. The example below concerns only our modern rendering of continuity.

[Further reading and proofs](../../corpus/READINGS.md#c29)

**Formal logic**

```text
∃(U : 𝔹 → (𝔹 → Prop) → Prop) . atPoint(U, disc, id, false) ∧ ¬(∀(t : 𝔹 → Prop) .
disc(false, t) ⟶ U(false, λ(a : 𝔹) . t(id(a))))
```

**Back-translation**

能给二元域选一个邻域族，使恒等映射在指定点按上述逐个选取的定义连续，但某个目标邻域的逆像不属于这个族。

**Scope of the reconstruction**

证明中输入集合必须含本点而不含另一点。输出取全域，逆像也是全域，虽含合格的单点集合，自己却不合格。这个集合族缺少通常邻域系的扩大封闭。

[Lean 4 · expansionLimit](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L11958)

```lean
∃ U,
  PhilosophyLean.Frege.Book.Neighbourhood.atPoint U PhilosophyLean.Frege.Book.Neighbourhood.disc id false ∧
    ¬∀ (t : Bool → Prop), PhilosophyLean.Frege.Book.Neighbourhood.disc false t → U false fun a => t (id a)
```

## C30

**Four connectives expressed through incompatibility**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, incompatibility. Gutenberg 41654, p. 147. Second edition, p. 148](<https://www.gutenberg.org/ebooks/41654>)

[逐条核读](../../corpus/notes/entries/09-Russell.md#2659) · [本章](../../corpus/systems/Russell.md)

Russell chooses incompatibility as one possible primitive after describing truth functions. Reusing one argument gives negation, which in turn makes the other definitions available. He also mentions joint falsehood as an alternative primitive.

[Further reading and proofs](../../corpus/READINGS.md#c30)

**Formal logic**

```text
∀(p, q : Prop) . (incompatible(p, p) ↔ ¬p) ∧ (incompatible(incompatible(p, p),
incompatible(q, q)) ↔ p ∨ q) ∧ (incompatible(p, incompatible(q, q)) ↔ p ⟶ q) ∧
(incompatible(incompatible(p, q), incompatible(p, q)) ↔ p ∧ q)
```

**Back-translation**

用“不同时为真”表示不相容。一个命题与自身不相容给出否定。两命题各自的否定互不相容给出析取。前件同后件的否定不相容给出蕴涵。两命题不相容这一判断的自否定给出合取。

**Scope of the reconstruction**

四个等价式在经典逻辑中按真假分情况证明。例如从两个否定不同时为真得到析取，需要把双重否定消去。这里的蕴涵写作 Lean 条件，C31 起按书中约定展开为否定前件与后件的析取。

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

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, principle (4). Gutenberg 41654, p. 148. Second edition, p. 149](<https://www.gutenberg.org/ebooks/41654>)

[逐条核读](../../corpus/notes/entries/09-Russell.md#2673) · [本章](../../corpus/systems/Russell.md)

Russell distinguishes the simple interchange of two disjuncts in principle (3) from the permutation inside a nested disjunction in (4). Substituting two negations in (4) permits an exchange of the first two antecedents of a nested implication.

[Further reading and proofs](../../corpus/READINGS.md#c31)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(p ∨ q ∨ r, q ∨ p ∨ r)
```

**Back-translation**

对任意三个命题，从第一项或括号内的第二、第三项，能按书中的蕴涵定义得到第二项或括号内的第一、第三项。

**Scope of the reconstruction**

前两项交换，末项不动。以非 p 和非 q 占前两处，就从 p 蕴涵（q 蕴涵 r）转到 q 蕴涵（p 蕴涵 r）。

[Lean 4 · fourth](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12037)

```lean
∀ (p q r : Prop), PhilosophyLean.Russell.Book.implies (p ∨ q ∨ r) (q ∨ p ∨ r)
```

## C32

**How the fifth principle preserves a common disjunct**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, principle (5). Gutenberg 41654, p. 149. Second edition, p. 150](<https://www.gutenberg.org/ebooks/41654>)

[逐条核读](../../corpus/notes/entries/09-Russell.md#2674) · [本章](../../corpus/systems/Russell.md)

The fifth principle holds one disjunct fixed as an implication changes the other. Substituting the negation of p for the fixed disjunct gives Russell’s premise A in the derivation of transitivity.

[Further reading and proofs](../../corpus/READINGS.md#c32)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(implies(q, r), implies(p ∨ q, p ∨ r))
```

**Back-translation**

若第二项蕴涵第三项，那么在二者左边各添同一个析取项后，所得的前一析取式蕴涵后一析取式。整个条件也按书中的蕴涵定义表达。

**Scope of the reconstruction**

令 p₁、p₂、p₃ 依次表示 p 蕴涵 q、q 蕴涵 r、p 蕴涵 r。两处同添非 p，得到的 A 是 p₂ 蕴涵（p₁ 蕴涵 p₃）。

[Lean 4 · fifth](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12043)

```lean
∀ (p q r : Prop),
  PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies q r)
    (PhilosophyLean.Russell.Book.implies (p ∨ q) (p ∨ r))
```

## C33

**Transitivity from the fifth and fourth principles**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, the double use of a principle. Gutenberg 41654, pp. 149–150. Second edition, pp. 150–151](<https://www.gutenberg.org/ebooks/41654>)

[逐条核读](../../corpus/notes/entries/09-Russell.md#2675) · [本章](../../corpus/systems/Russell.md)

Russell gives this proof to explain two uses of a principle of deduction. The instance of the fifth supplies a substantive premise. The instance of the fourth supplies the implication by which that premise is used.

[Further reading and proofs](../../corpus/READINGS.md#c33)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(implies(p, q), implies(implies(q, r), implies(p, r)))
```

**Back-translation**

对任意三个命题，第一项蕴涵第二项这件事，蕴涵了“若第二项蕴涵第三项，则第一项蕴涵第三项”。内外各层都用书中定义的蕴涵。

**Scope of the reconstruction**

第四条的实例 B 以前一步 A 为前件，以 p₁ 蕴涵（p₂ 蕴涵 p₃）为后件。分离时真正交给规则的两项是 A 和 B。

[Lean 4 · ordered_chain](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12048)

```lean
∀ (p q r : Prop),
  PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies p q)
    (PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies q r) (PhilosophyLean.Russell.Book.implies p r))
```

## C34

**A shorter proof when both implications are given**

Russell · Introduction to Mathematical Philosophy · [Compare chapter XIV. Gutenberg 41654, pp. 148–150. Second edition, pp. 149–151](<https://www.gutenberg.org/ebooks/41654>)

[逐条核读](../../corpus/notes/entries/09-Russell.md#2660) · [本章](../../corpus/systems/Russell.md)

Our shorter proof starts with the two implications available separately. Russell is deriving a single nested implication from his stock of principles. Changing the available premises changes what the example teaches about detachment.

[Further reading and proofs](../../corpus/READINGS.md#c34)

**Formal logic**

```text
∀(p, q, r : Prop) . implies(p, q) ⟶ implies(q, r) ⟶ implies(p, r)
```

**Back-translation**

分别给出第一项蕴涵第二项、第二项蕴涵第三项的证明，可以推出第一项蕴涵第三项。

**Scope of the reconstruction**

给定的两个前提由 Lean 函数箭头传入。在 q 蕴涵 r 的两端同添非 p，就能用手头已有的 p 蕴涵 q 作分离。C33 要直接取得整个嵌套的蕴涵式。

[Lean 4 · implicationChain](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L1099)

```lean
∀ {p q r : Prop},
  PhilosophyLean.Russell.Book.implies p q → PhilosophyLean.Russell.Book.implies q r → PhilosophyLean.Russell.Book.implies p r
```

## C35

**When a sign lets us recover a content**

Wittgenstein · Tractatus Logico-Philosophicus · [4.01–4.0141, German PDF 110–111, English PDF 41–42](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#2978) · [本章](../../corpus/systems/Wittgenstein.md)

At 4.011–4.0141 Wittgenstein starts from the appearance of a printed sentence and turns to notation, the record, the musical thought and sound waves. A general rule of projection accounts for their internal similarity. We isolate the condition under which the same record always gives the same specified information.

[Further reading and proofs](../../corpus/READINGS.md#c35)

**Formal logic**

```text
∀(S, A, B : 𝒰) (e : S → A) (m : S → B) . recoverable(e, m) ↔ (∀(s, t : S) . e(s) =
e(t) ⟶ m(s) = m(t))
```

**Back-translation**

从实际出现的记录能读出指定资料，当且仅当任意两个场合只要记录相同，资料也相同。

**Scope of the reconstruction**

读法只须在实际生成的记录上成功，其他输入可以不给结果。若相同记录总对应相同资料，就能从每种已出现的记录中选一个产生它的场合作代表，按代表给出读法。音乐家实际使用的投射规则还要说明怎样读谱和写谱。

[Lean 4 · usableRule](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9598)

```lean
∀ {S A B : Type} (e : S → A) (m : S → B), PhilosophyLean.TractatusProjection.recoverable e m ↔ ∀ (s t : S), e s = e t → m s = m t
```

## C36

**Recovering a score from a record and a record from a score**

Wittgenstein · Tractatus Logico-Philosophicus · [4.0141, the record, the symphony and the score](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#2979) · [本章](../../corpus/systems/Wittgenstein.md)

The musician reads a symphony from a score and a symphony can be derived from the groove. Applying the rule of projection gives notation again. We add a stronger question about retaining every distinction of the two inscriptions under translation.

[Further reading and proofs](../../corpus/READINGS.md#c36)

**Formal logic**

```text
∀(S, A, B, C : 𝒰) (disc : S → A) (score : S → B) (music : S → C) . recoverable(disc,
music) ⟶ recoverable(score, music) ⟶ (recoverable(disc, score) ∧ recoverable(score,
disc) ↔ (∀(x, y : S) . music(x) = music(y) ⟶ (disc(x) = disc(y) ↔ score(x) =
score(y))))
```

**Back-translation**

若刻纹和谱面各自足以读出乐曲，它们能相互恢复，当且仅当在演奏同一乐曲的任意两个场合，刻纹相同恰好等价于谱面相同。

**Scope of the reconstruction**

两种记录都已能分清不同作品。要逐项互相恢复，还须在同一作品之内保留完全相同的区别。4.0141 从刻纹循规则再写成谱。附证给出从作品写回的那份谱。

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

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#2980) · [本章](../../corpus/systems/Wittgenstein.md)

Wittgenstein describes deriving the score again by the first rule. We give the score one extra feature representing a choice of notation. Only the first feature is needed to recover the work. The example tests the stronger editorial demand that a transcription reproduce the particular spelling as well.

[Further reading and proofs](../../corpus/READINGS.md#c37)

**Formal logic**

```text
[disc : 𝔹 × 𝔹 → 𝔹 ≔ λ(p : 𝔹 × 𝔹) . π₁(p)] recoverable(disc, π₁) ∧ recoverable(id,
(π₁ : 𝔹 × 𝔹 → 𝔹)) ∧ ¬recoverable(disc, id)
```

**Back-translation**

把谱面记作两个二值特征，刻纹只记录第一个。两种记录都能确定第一项，刻纹却不能确定整个有序对。

**Scope of the reconstruction**

同一作品可用两种写法。附证另给一种约定的写谱法。按此法写后再读，读到的仍是原作。重写后仍得原谱，当且仅当这份谱本来就是该法可以写出的谱。

[Lean 4 · oneWorkTwoSpellings](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9621)

```lean
let disc := fun p => p.fst;
PhilosophyLean.TractatusProjection.recoverable disc Prod.fst ∧
  PhilosophyLean.TractatusProjection.recoverable id Prod.fst ∧ ¬PhilosophyLean.TractatusProjection.recoverable disc id
```

## C38

**The direction of inference and the possibilities excluded**

Wittgenstein · Tractatus Logico-Philosophicus · [5.11–5.122, German PDF pp. 127–128. Compare the 1921 printing, p. 229](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#3024) · [本章](../../corpus/systems/Wittgenstein.md)

At 5.12 the 1922 German text makes the truth grounds of the second proposition, q, truth grounds of the first, p. The 1921 printing on p. 229 puts the two ordinals in the opposite order. The 1922 order agrees with 5.11. When p follows from q, 5.122 places the sense of p within the sense of q.

[Further reading and proofs](../../corpus/READINGS.md#c38)

**Formal logic**

```text
∀(A : 𝒰) (q, p : Formula(A)) . Consequence(q ∷ [], p) ↔ ContentPart(p, q)
```

**Back-translation**

以排除的赋值表示内容时，从单独的 q 能推出 p，当且仅当 p 的内容包含在 q 的内容中。

**Scope of the reconstruction**

依 1922 年版，令 q 真的每个赋值也令 p 真。改用被排除的赋值表示内容，包含方向随取补而反转。5.12 用 wenn 引出一个条件，式中的充要关系来自对单前提推出与内容包含的定义。

[Lean 4 · senseInclusion](../../corpus/PhilosophyLean/LanguageConstruction.lean#L125)

```lean
∀ {A : Type} (q p : PhilosophyLean.Wittgenstein.Formula A),
  PhilosophyLean.Wittgenstein.Consequence [q] p ↔ PhilosophyLean.Tractatus.ContentPart p q
```

## C39

**When a single bipolar proposition can assert both claims**

Wittgenstein · Tractatus Logico-Philosophicus · [5.11–5.1241, English PDF 58–59, German PDF 127–128](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#3023) · [本章](../../corpus/systems/Wittgenstein.md)

The conjunction at 5.1241 illustrates how a single proposition can affirm both propositions. The qualification concerning sense motivates checking that the proposed conjunction can be true and can be false.

[Further reading and proofs](../../corpus/READINGS.md#c39)

**Formal logic**

```text
∀(A : 𝒰) (p, q : Formula(A)) . Bipolar(p) ⟶ ((∃(r : Formula(A)) . Bipolar(r) ∧
Consequence(r ∷ [], p) ∧ Consequence(r ∷ [], q)) ↔ (∃(w : A → 𝔹) . Ground(p, w) ∧
Ground(q, w)))
```

**Back-translation**

若 p 既能真又能假，则存在一个既能真又能假且同时推出 p、q 的命题，当且仅当有一个赋值同时使 p 和 q 成立。

**Scope of the reconstruction**

只要能给出一个使 p、q 同真的赋值，合取就可真。另取一个使 p 为假的赋值，合取就可假，无须另行假定 q 也可假。这里参照 4.46，把有意义（sinnvoll）具体化为既可能真也可能假。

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

[逐条核读](../../corpus/notes/entries/11-Carnap.md#3463) · [本章](../../corpus/systems/Carnap.md)

At §181 Carnap starts with empirical claims that both parties count as belonging to the field of knowledge. They need not agree that the claims are true. Three conjectured reports about apples conflict with the equation 3 + 2 = 5 under ordinary separate counting. This connection admits an arithmetical claim to the field.

[Further reading and proofs](../../corpus/READINGS.md#c40)

**Formal logic**

```text
Reports(3, 2, 4) ∧ ¬(∃(x, y, z : ℕ) . Reports(x, y, z) ∧ z = x + y)
```

**Back-translation**

三条报告分别给出三个、两个和合计四个。满足这三条报告的数值存在，但不存在既满足它们又使总数等于前两数之和的取值。

**Scope of the reconstruction**

Reports 只把三个数分别定为 3、2、4。抵触来自另加的合计规则。附证把抵触当作前提，才得到算术句进入知识领域的结论。归入这一领域与断定句子为真分属两步。

[Lean 4 · apple_rule](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9156)

```lean
PhilosophyLean.Aufbau.Boundary.Reports 3 2 4 ∧ ¬∃ x y z, PhilosophyLean.Aufbau.Boundary.Reports x y z ∧ z = x + y
```

## C41

**When two lists of apples give a total of four**

Carnap · The Logical Structure of the World · [§181, printed p. 257, the apples](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

[逐条核读](../../corpus/notes/entries/11-Carnap.md#3452) · [本章](../../corpus/systems/Carnap.md)

We vary the convention used to count the apples. Counting one apple in both stocks changes which reports conflict. This is a qualification of our use of the example. Carnap uses the original count to illustrate negative dependence.

[Further reading and proofs](../../corpus/READINGS.md#c41)

**Formal logic**

```text
∀(shared : ℕ) . shared ≤ 2 ⟶ (3 + 2 = 4 + shared ↔ shared = 1) ∧ ((3 + 2) ∸ shared =
5 ↔ shared = 0)
```

**Back-translation**

若两批苹果重合数不超过二，则三加二等于四加重合数，恰在重合一个时成立。去重后共五个，恰在没有重合时成立。

**Scope of the reconstruction**

准许两人共同占有是这里增设的变例。分别计数时同一只苹果可能算了两遍，合计时只算一次。改变的是报告中合计的算法，三加二仍等于五。

[Lean 4 · apples](../../corpus/PhilosophyLean/LanguageConstruction.lean#L10027)

```lean
∀ (shared : Nat), shared ≤ 2 → (3 + 2 = 4 + shared ↔ shared = 1) ∧ (3 + 2 - shared = 5 ↔ shared = 0)
```

## C42

**The smallest domain generated by shared experience**

Carnap · The Logical Structure of the World · [§181, printed pp. 256–258](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

[逐条核读](../../corpus/notes/entries/11-Carnap.md#3462) · [本章](../../corpus/systems/Carnap.md)

Carnap proposes extending a shared field by confirmation or contradiction and then repeating the procedure. His apple example needs several reports taken together. The least closed field below accommodates dependence on a whole group of statements.

[Further reading and proofs](../../corpus/READINGS.md#c42)

**Formal logic**

```text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (C : A → Prop) . (∀(p : A) .
seed(p) ⟶ C(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ (∀(q : A) . P(q) ⟶ C(q)) ⟶
C(p)) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ C(p))
```

**Back-translation**

一个范围若包含初始材料，又接纳每个由其中一组材料经给定规则引出的判断，它就包含依这些起点和规则形成的领域中的每一项。

**Scope of the reconstruction**

R 可把一组材料与一项判断联系起来，材料不必只有一项，式中也未要求它有限。归纳用到每项根据均已在域内。判断是真是假、具体联系是否构成证实或抵触，仍须另查。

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

[逐条核读](../../corpus/notes/entries/11-Carnap.md#3465) · [本章](../../corpus/systems/Carnap.md)

Carnap distinguishes holding a report or a revelation true from faith as an inner attitude. The first can lead to knowledge on examination. The attitude can itself be studied. Admission of a claim by the rule below requires a specified relation to the shared field.

[Further reading and proofs](../../corpus/READINGS.md#c43)

**Formal logic**

```text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (p : A) . R(seed, p) ⟶
InField(seed, R, p)
```

**Back-translation**

若一个判断能由初始材料整体按规则直接引出，它属于生成的领域。

**Scope of the reconstruction**

这里直接假定 R 对整个起始范围和该判断成立。单说判断来自启示还没有给出证实或抵触关系。即使找到了这样的关系，判断进入知识领域，真假仍待考察。

[Lean 4 · contact](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9149)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} {p : A}, R seed p → PhilosophyLean.Aufbau.Boundary.InField seed R p
```

## C44

**Two conditions for excluding mystical intuition**

Carnap · The Logical Structure of the World · [§§181–183, printed pp. 256–260, especially pp. 257–258](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

[逐条核读](../../corpus/notes/entries/11-Carnap.md#3457) · [本章](../../corpus/systems/Carnap.md)

Carnap compares the content of an ineffable vision to an island with no route from the continent of rational knowledge. He distinguishes what an intuition can put into words from the state of having the experience, which can itself be studied. He leaves the value of the experience in life open.

[Further reading and proofs](../../corpus/READINGS.md#c44)

**Formal logic**

```text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (I : A → Prop) . (∀(p : A) .
seed(p) ⟶ ¬I(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ I(p) ⟶ (∃(q : A) . P(q) ∧
I(q))) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ ¬I(p))
```

**Back-translation**

若起点里没有某类判断，且每次按规则引入这一类判断时都得先用到同类判断，那么生成的领域里始终没有这一类判断。

**Scope of the reconstruction**

岛内各项起初都不在域中。此后每次要引入岛内一项都须先有岛内材料，这就截断了所有间接路线。仅仅同起点没有直接联系还不够。若用来解释不可言说的内容，仍须论证隔绝条件，区分体验状态和所称的内容。

[Lean 4 · island](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9140)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} (I : A → Prop),
  (∀ (p : A), seed p → ¬I p) →
    (∀ (P : A → Prop) (p : A), R P p → I p → ∃ q, P q ∧ I q) → ∀ (p : A), PhilosophyLean.Aufbau.Boundary.InField seed R p → ¬I p
```

## C45

**A change of taste and the truth of an earlier assertion**

MacFarlane · Assessment Sensitivity: Relative Truth and Its Applications · [§1.4, pp. 21–23. Compare the fish sticks on pp. 13–14 and §5.4, p. 108](<https://www.johnmacfarlane.net/reltruth.pdf>)

[逐条核读](../../corpus/notes/entries/12-MacFarlane.md#3554) · [本章](../../corpus/systems/MacFarlane.md)

At pp. 13–14 MacFarlane recalls telling his mother that fish sticks are tasty. He would now take that assertion back. The flavour to be assessed is the one the fish sticks had when he spoke. The palate with which he judges it can change. Section 1.4 uses this distinction to formulate the condition on retraction.

[Further reading and proofs](../../corpus/READINGS.md#c45)

**Formal logic**

```text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(p : Claim(C)) .
tracksAssertion(p, likes) ⟶ tracksRetraction(p, likes) ⟶ ¬fixedExtension(p))
```

**Back-translation**

有喜欢和不喜欢两种场合时，任何在当场符合断言条件并在后来不再喜欢时符合撤回条件的判断，都无法在固定使用场合后对所有评估保持同一真值。

**Scope of the reconstruction**

当场为真当且仅当喜欢。若当场真而重评时不喜欢，模型要求原句在该次重评中为假。只消一次使用在两处得到不同结果，就能否定所有使用都不随评估而变。式中没有为语境指定时间次序。§5.4 第 108 页另谈尚未撤回的断言及撤回解除的承诺，这些规范后果不在真值函数里。

[Lean 4 · extension_obstruction](../../corpus/PhilosophyLean/Assessment.lean#L31)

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

[逐条核读](../../corpus/notes/entries/12-MacFarlane.md#3555) · [本章](../../corpus/systems/MacFarlane.md)

MacFarlane first considers speakers who know the flavour first-hand. He asks when calling the food tasty is warranted, when a speaker will take the claim back, and how taste claims express attitudes, sustain disagreement and enter complex sentences. The comparison below models two of those demands through truth at use and truth on reassessment.

[Further reading and proofs](../../corpus/READINGS.md#c46)

**Formal logic**

```text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(constant : Prop)
. ¬tracksAssertion(λ(x, x′ : C) . constant, likes)) ∧
(tracksAssertion(personal(likes), likes) ∧ ¬tracksRetraction(personal(likes),
likes)) ∧ tracksAssertion(assessed(likes), likes) ∧
tracksRetraction(assessed(likes), likes) ∧ (∀(u : C) . assessed(likes, u, u) ⟶
likes(u)) ∧ (∀(u, v, a : C) . ¬(assessed(likes, u, a) ∧ ¬assessed(likes, v, a)))
```

**Back-translation**

有喜欢和不喜欢的场合时，常值方案不能符合断言条件。随使用者口味的方案符合断言条件却不符合撤回条件。随评估者口味的方案满足两条件，当场成立可推出喜欢，同一评估下也不能一真一假。

**Scope of the reconstruction**

亲尝与否未单独列入公式，解释时须选定合适的语境。常值、依使用处的喜好赋值、依评估处的喜好赋值是三种具体方案。末两项只检验当场为真能否推出喜欢，以及一次评估能否给两次使用相反的真值。实际发言怎样表达态度或双方怎样发生分歧，仍须另作说明。

[Lean 4 · taste_comparison](../../corpus/PhilosophyLean/Assessment.lean#L43)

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

[逐条核读](../../corpus/notes/entries/12-MacFarlane.md#3556) · [本章](../../corpus/systems/MacFarlane.md)

The demand for generality in §1.4 includes occurrences of “tasty” inside longer sentences. This restricted language builds formulas by negation and conjunction from the taste claim and other atoms. With use and assessment set to the same context the two assignments agree on the taste claim, and the agreement survives both operations.

[Further reading and proofs](../../corpus/READINGS.md#c47)

**Formal logic**

```text
∀(C : 𝒰) (likes : C → Prop) (rest : ℕ → Claim(C)) (q : TasteForm) (u : C) .
interpret(personal(likes), rest, q, u, u) ↔ interpret(assessed(likes), rest, q, u,
u)
```

**Back-translation**

对该片段的任意公式和任意其余原子解释，只要使用语境和评估语境相同，按使用者口味与按评估者口味得到的判断等价。

**Scope of the reconstruction**

其余原子在两套解释中共用同一赋值。归纳只走过否定和合取，原文还关心量词、条件句和态度报告。重评早先一次断言时，使用与评估也可以分处两个语境。

[Lean 4 · diagonal_fragment](../../corpus/PhilosophyLean/Assessment.lean#L72)

```lean
∀ {C : Type} (likes : C → Prop) (rest : Nat → PhilosophyLean.Assessment.Claim C) (q : PhilosophyLean.Assessment.TasteForm)
  (u : C),
  PhilosophyLean.Assessment.interpret (PhilosophyLean.Assessment.personal likes) rest q u u ↔
    PhilosophyLean.Assessment.interpret (PhilosophyLean.Assessment.assessed likes) rest q u u
```

## C48

**A German illustration of the same role**

Brandom · From Empiricism to Expressivism: Brandom Reads Sellars · [Chapter 7, pp. 239, 242–244 and 262](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

[逐条核读](../../corpus/notes/entries/13-Brandom.md#3941) · [本章](../../corpus/systems/Brandom.md)

In an account phrased with dot quotation, the German illustration can be translated along with the rest of the sentence. Role equivalence preserves the adjectival classification. The use of the German expression supplies an example even in a world that lacks English.

[Further reading and proofs](../../corpus/READINGS.md#c48)

**Formal logic**

```text
∀(E : 𝒰) (role : E → E → Prop) (used, adjective : E → Prop) (triangular, dreieckig :
E) . (∀(e : E) . role(e,e)) ⟶ (∀(e, f : E) . role(e,f) ⟶ role(f,e)) ⟶ (∀(e, f, g :
E) . role(e,f) ⟶ role(f,g) ⟶ role(e,g)) ⟶ role(triangular,dreieckig) ⟶
¬used(triangular) ⟶ used(dreieckig) ⟶ (∀(e : E) . role(e,dreieckig) ⟶ adjective(e))
⟶ (∀(e : E) . role(e,triangular) ⟶ adjective(e)) ∧ (∃(e : E) . used(e) ∧
role(e,triangular) ∧ e ≠ triangular ∧ adjective(e))
```

**Back-translation**

若同职是等价关系，德语与英语样本同职，以德语样本示范的一类都是形容词，换英语样本作同样的归类也成立。若当地用德语词而未用英语词，德语词本身就是一个不同于英语词的在用实例。

**Scope of the reconstruction**

第 239 页的困难在于提到哪一种语言里的哪个词。第 244 页让样本随译文更换，实际用例由这里的德语条件提供。

[Lean 4 · usingTheGermanIllustration](../../corpus/PhilosophyLean/Brandom.lean#L2647)

```lean
∀ (E : Type) (role : E → E → Prop) (used adjective : E → Prop) (triangular dreieckig : E),
  (∀ (e : E), role e e) →
    (∀ (e f : E), role e f → role f e) →
      (∀ (e f g : E), role e f → role f g → role e g) →
        role triangular dreieckig →
          ¬used triangular →
            used dreieckig →
              (∀ (e : E), role e dreieckig → adjective e) →
                (∀ (e : E), role e triangular → adjective e) ∧
                  ∃ e, used e ∧ role e triangular ∧ e ≠ triangular ∧ adjective e
```

## C49

**An expression type in a merely possible language**

Brandom · From Empiricism to Expressivism: Brandom Reads Sellars · [Chapter 7, pp. 244, 249–250 and 269](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

[逐条核读](../../corpus/notes/entries/13-Brandom.md#3942) · [本章](../../corpus/systems/Brandom.md)

Brandom includes expression types from merely possible languages. The type in the premise can witness the classification even in the absence of speakers. Counting it in the narrow world calls for a further step. If all matching types are excluded from that world, a possible language supplies an example outside it. Brandom raises this difficulty on page 269.

[Further reading and proofs](../../corpus/READINGS.md#c49)

**Formal logic**

```text
∀(E, L : 𝒰) (possible : L → Prop) (belongs : E → L → Prop) (asTriangular, predicate,
narrow : E → Prop) . (∃(l : L) (e : E) . possible(l) ∧ belongs(e,l) ∧
asTriangular(e)) ⟶ (∀(l : L) (e : E) . possible(l) ⟶ belongs(e,l) ⟶ asTriangular(e)
⟶ predicate(e)) ⟶ ((∀(e : E) . (∃(l : L) . possible(l) ∧ belongs(e,l)) ⟶
asTriangular(e) ⟶ narrow(e)) ⟶ (∃(e : E) . narrow(e) ∧ asTriangular(e) ∧
predicate(e))) ∧ (¬(∃(e : E) . narrow(e) ∧ asTriangular(e)) ⟶ (∃(l : L) (e : E) .
possible(l) ∧ belongs(e,l) ∧ asTriangular(e) ∧ predicate(e) ∧ ¬narrow(e)))
```

**Back-translation**

若一种可能语言中确有同职项，且这些项都算谓词，那么再把这些型收入狭义世界，那里就有这样一个谓词。若狭义世界里没有同职项，便有一个属于可能语言却不在狭义世界之内的同职谓词。

**Scope of the reconstruction**

第 269 页没有解决怎样说明狭义世界。这里写明由所谈的型到那个世界里的存在还用到了哪一步。

[Lean 4 · narrowStandingOfVirtualTypes](../../corpus/PhilosophyLean/Brandom.lean#L2661)

```lean
∀ (E L : Type) (possible : L → Prop) (belongs : E → L → Prop) (asTriangular predicate narrow : E → Prop),
  (∃ l e, possible l ∧ belongs e l ∧ asTriangular e) →
    (∀ (l : L) (e : E), possible l → belongs e l → asTriangular e → predicate e) →
      ((∀ (e : E), (∃ l, possible l ∧ belongs e l) → asTriangular e → narrow e) →
          ∃ e, narrow e ∧ asTriangular e ∧ predicate e) ∧
        ((¬∃ e, narrow e ∧ asTriangular e) → ∃ l e, possible l ∧ belongs e l ∧ asTriangular e ∧ predicate e ∧ ¬narrow e)
```

## C50

**Triangularity in a world without speakers**

Brandom · From Empiricism to Expressivism: Brandom Reads Sellars · [Chapter 7, pp. 244 and 269](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

[逐条核读](../../corpus/notes/entries/13-Brandom.md#3901) · [本章](../../corpus/systems/Brandom.md)

Sellars’s paraphrase must preserve the claim that triangularity is a property even in the absence of language. Brandom takes this to commit him to the corresponding predicate classification. The inference to narrow existence here adds a possible illustration and the admission principle isolated in case 49.

[Further reading and proofs](../../corpus/READINGS.md#c50)

**Formal logic**

```text
∀(W, L, E : 𝒰) (silent, propertyClaim, predicateClaim : W → Prop) (possible : W → L
→ Prop) (belongs : E → L → Prop) (asTriangular, predicate : E → Prop) (narrow : W →
E → Prop) . (∀(w : W) . silent(w) ⟶ propertyClaim(w)) ⟶ (∀(w : W) . propertyClaim(w)
⟶ predicateClaim(w)) ⟶ (∀(w : W) . predicateClaim(w) ⟶ (∀(l : L) (e : E) .
possible(w,l) ⟶ belongs(e,l) ⟶ asTriangular(e) ⟶ predicate(e))) ⟶ (∀(w : W) .
silent(w) ⟶ predicateClaim(w) ∧ ((∃(l : L) (e : E) . possible(w,l) ∧ belongs(e,l) ∧
asTriangular(e)) ⟶ (∀(e : E) . (∃(l : L) . possible(w,l) ∧ belongs(e,l)) ⟶
asTriangular(e) ⟶ narrow(w,e)) ⟶ (∃(e : E) . narrow(w,e) ∧ asTriangular(e) ∧
predicate(e))))
```

**Back-translation**

即使从未有过说话者，「三角性是一种性质」仍然为真。若照塞拉斯的释义，「•triangular• 这一类是谓词」也要为真。若再有一种可能语言提供同职的型，又把这样的型收入狭义世界，就可在狭义世界里找到一个同职的谓词。

**Scope of the reconstruction**

第 269 页布兰顿把前一项承诺归给塞拉斯，又指出后一项存在要求还需说明。这里把可能的实例和把有关的型算入狭义世界分别写成条件。

[Lean 4 · predicationWithoutSpeech](../../corpus/PhilosophyLean/Brandom.lean#L2677)

```lean
∀ (W L E : Type) (silent propertyClaim predicateClaim : W → Prop) (possible : W → L → Prop) (belongs : E → L → Prop)
  (asTriangular predicate : E → Prop) (narrow : W → E → Prop),
  (∀ (w : W), silent w → propertyClaim w) →
    (∀ (w : W), propertyClaim w → predicateClaim w) →
      (∀ (w : W), predicateClaim w → ∀ (l : L) (e : E), possible w l → belongs e l → asTriangular e → predicate e) →
        ∀ (w : W),
          silent w →
            predicateClaim w ∧
              ((∃ l e, possible w l ∧ belongs e l ∧ asTriangular e) →
                (∀ (e : E), (∃ l, possible w l ∧ belongs e l) → asTriangular e → narrow w e) →
                  ∃ e, narrow w e ∧ asTriangular e ∧ predicate e)
```

## C51

**Acting with an avatar**

Velleman · Foundations for Moral Relativism · [II, pp. 11–14](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

[逐条核读](../../corpus/notes/entries/14-Velleman.md#4087) · [本章](../../corpus/systems/Velleman.md)

The skilled player acts with the avatar. Beliefs and desires about the virtual world motivate the very intentions that directly control its movements. Velleman takes this relation to account for the player's first-person attribution of bodily action.

[Further reading and proofs](../../corpus/READINGS.md#c51)

**Formal logic**

```text
∀(I, A : 𝒰) (ownMotive : I → Prop) (directs : I → A → Prop) (withAvatar,
bodilyAgency : A → Prop) . (∀(a : A) . withAvatar(a) ⟶ (∃(i : I) . ownMotive(i) ∧
directs(i,a))) ⟶ (∀(i : I) (a : A) . ownMotive(i) ⟶ directs(i,a) ⟶ bodilyAgency(a))
⟶ (∀(a : A) . withAvatar(a) ⟶ bodilyAgency(a))
```

**Back-translation**

若在所取的每次化身行动中，都有一项由玩家自己的信念和欲望促成的意向直接支配它，而这样的支配足以使动作具有身体行动中有关施事的特征，则所取的每次化身行动都具有这一特征。

**Scope of the reconstruction**

这里取长时间使用同一化身、已经熟练的玩家。两处都指同一项意向。第二项前提采用第 14 页对身体行动的分析。

[Lean 4 · actingWithAvatar](../../corpus/PhilosophyLean/RelativityBooks.lean#L5737)

```lean
∀ (I A : Type) (ownMotive : I → Prop) (directs : I → A → Prop) (withAvatar bodilyAgency : A → Prop),
  (∀ (a : A), withAvatar a → ∃ i, ownMotive i ∧ directs i a) →
    (∀ (i : I) (a : A), ownMotive i → directs i a → bodilyAgency a) → ∀ (a : A), withAvatar a → bodilyAgency a
```

## C52

**Growing into the part**

Velleman · Foundations for Moral Relativism · [II, pp. 19–21](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

[逐条核读](../../corpus/notes/entries/14-Velleman.md#3958) · [本章](../../corpus/systems/Velleman.md)

The musician in the suit gives Velleman his analogy for the acquisition of a trait. He transfers it to the player and takes first-person reports of shyness as confirmation. The inference rests on the analogy. Its conclusion records what he expects to follow.

[Further reading and proofs](../../corpus/READINGS.md#c52)

**Formal logic**

```text
∀(T : 𝒰) (fits, enacted, expectAcquisition, expectToGuide : T → Prop) . (∃(t : T) .
fits(t) ∧ enacted(t)) ⟶ (∀(t : T) . fits(t) ⟶ enacted(t) ⟶ expectAcquisition(t)) ⟶
(∀(t : T) . expectAcquisition(t) ⟶ expectToGuide(t)) ⟶ (∃(t : T) . fits(t) ∧
enacted(t) ∧ expectAcquisition(t) ∧ expectToGuide(t))
```

**Back-translation**

若有一种性情与化身的外表相称，且已在举止中表现出来，若据此可以预期玩家会养成相应性情，进而可以预期它会引导后来的行动，就有这样一种性情，与外表相称，见于举止，两项预期也都关乎它。

**Scope of the reconstruction**

第 21 页从乐手穿上西装说到玩家，原文用 should。第二项前提写入这个类比所许可的预期。后文玩家说自己害羞，维勒曼用这句话印证推断。这里没有把所有玩家都已养成相应性情写进结论。

[Lean 4 · growingIntoTheSuit](../../corpus/PhilosophyLean/RelativityBooks.lean#L5750)

```lean
∀ (T : Type) (fits enacted expectAcquisition expectToGuide : T → Prop),
  (∃ t, fits t ∧ enacted t) →
    (∀ (t : T), fits t → enacted t → expectAcquisition t) →
      (∀ (t : T), expectAcquisition t → expectToGuide t) →
        ∃ t, fits t ∧ enacted t ∧ expectAcquisition t ∧ expectToGuide t
```

## C53

**One mind and two conceptions of self**

Velleman · Foundations for Moral Relativism · [II, p. 21](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

[逐条核读](../../corpus/notes/entries/14-Velleman.md#4088) · [本章](../../corpus/systems/Velleman.md)

Velleman describes a hybrid of a fictional body and a real mind. This same mind conceives of the wholly real human being as well. Indexing a self-conception to the creature conceived makes the difference between the two conceptions explicit.

[Further reading and proofs](../../corpus/READINGS.md#c53)

**Formal logic**

```text
∀(M, C, V : 𝒰) (mind : C → M) (ofCreature : V → C) (holds : M → V → Prop) (x, y : C)
. x ≠ y ⟶ mind(x) = mind(y) ⟶ (∀(z : C) . z = x ∨ z = y ⟶ (∃(v : V) .
holds(mind(z),v) ∧ ofCreature(v) = z)) ⟶ (∃(m : M) (v, w : V) . holds(m,v) ∧
holds(m,w) ∧ ofCreature(v) = x ∧ ofCreature(w) = y ∧ v ≠ w)
```

**Back-translation**

若 x 与 y 是不同的生灵，同属一个心灵，这心灵对每一位都有以其为对象的自我构想，而每项构想都指向特定的一位，则有同一心灵持有相异的两项构想，分别关于 x 与 y。

**Scope of the reconstruction**

x、y 在第 21 页分别指虚拟身体与真实心灵结合的生灵、生活在现实中的人。ofCreature 把每项构想的对象记为一个。两项构想即使所述性情相同，也能依对象区分。

[Lean 4 · selvesOfOneMind](../../corpus/PhilosophyLean/RelativityBooks.lean#L5763)

```lean
∀ (M C V : Type) (mind : C → M) (ofCreature : V → C) (holds : M → V → Prop) (x y : C),
  x ≠ y →
    mind x = mind y →
      (∀ (z : C), z = x ∨ z = y → ∃ v, holds (mind z) v ∧ ofCreature v = z) →
        ∃ m v w, holds m v ∧ holds m w ∧ ofCreature v = x ∧ ofCreature w = y ∧ v ≠ w
```

## C54

**From three miles to five in two extrapolations**

Weatherson · Knowledge: A Human Interest Story · [§9.6, pp. 234–237, especially the third inference on p. 236](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

[逐条核读](../../corpus/notes/entries/15-Weatherson.md#4320) · [本章](../../corpus/systems/Weatherson.md)

Weatherson takes Γ and Δ to be the same observations within three miles. A concerns the ring from three to four miles and B the ring from four to five. The third inference on p. 236 prints A as its conclusion. We read B, as required by the Cut schema on p. 234 and the explanation about five miles immediately following it.

[Further reading and proofs](../../corpus/READINGS.md#c54)

**Formal logic**

```text
∀(d, m : ℕ) . 0 < m ⟶ suggests(m, d, d + m) ∧ suggests(m, max(d, d), d + m) ∧
suggests(m, max(d + m, d), (d + m) + m) ∧ ¬suggests(m, max(d, d), (d + m) + m)
```

**Back-translation**

对任意正的单步余量，原观察可外推一步。重复原观察不改变这一步。把推得的范围连同原观察当作新依据才能在此规则下再走一步，原观察本身不能直接走两步。

**Scope of the reconstruction**

式中用累积覆盖的半径表示原文的环带接在已有观察之后所得的范围。两份材料从同一中心向外而没有空隙，合并便取较大半径。把推得的覆盖也当成新依据，第二步才能再用同样的正余量。

[Lean 4 · marginBreaksCut](../../corpus/PhilosophyLean/RelativityBooks.lean#L1107)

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

[逐条核读](../../corpus/notes/entries/15-Weatherson.md#4322) · [本章](../../corpus/systems/Weatherson.md)

The fixed allowance is an idealisation of a short inductive step in a space of similarities. We vary this allowance to locate the failure of Cut in that model. Weatherson needs the possibility of a gap between short and long steps.

[Further reading and proofs](../../corpus/READINGS.md#c55)

**Formal logic**

```text
∀(m : ℕ) . CutFor(suggests(m)) ↔ m = 0
```

**Back-translation**

在固定的自然数余量模型中，任意一次中间推断都可从后续推论中消去，当且仅当余量为零。

**Scope of the reconstruction**

切规则允许从 Γ 推到 A、再由 A 和 Δ 推到 B 后，直接从 Γ 和 Δ 推到 B。这里只用同心连续覆盖，合并取较大半径，余量固定。余量为零时只能保持或缩小范围。第 235 页注 6 另提到按比例放大距离。

[Lean 4 · cutBoundary](../../corpus/PhilosophyLean/RelativityBooks.lean#L1124)

```lean
∀ (m : Nat), PhilosophyLean.Weatherson.CutFor (PhilosophyLean.Weatherson.suggests m) ↔ m = 0
```

## C56

**Inferred knowledge as fresh evidence**

Weatherson · Knowledge: A Human Interest Story · [§§9.6–9.7, pp. 237–241, reusing a conclusion and forgetting its source](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

[逐条核读](../../corpus/notes/entries/15-Weatherson.md#4323) · [本章](../../corpus/systems/Weatherson.md)

Weatherson distinguishes knowing that the four-mile claim holds from being able to use it as evidence for the next mile. Observing the fourth mile changes what can be inferred. In §9.7 Bird’s inquirer still remembers B after forgetting its ground A and then learns C. By p. 241 Weatherson allows a retained conclusion to become basic when its source is reasonably forgotten.

[Further reading and proofs](../../corpus/READINGS.md#c56)

**Formal logic**

```text
∀(d, m : ℕ) . 0 < m ⟶ (∀(known, evidence : ℕ → Prop) . known(d + m) ⟶ (∀(a, b : ℕ) .
evidence(a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b)) ⟶ ¬(∀(a : ℕ) . known(a) ⟶
evidence(a)) ∧ ¬evidence(d + m) ∧ ¬suggests(m, d, (d + m) + m) ∧ suggests(m, d + m,
(d + m) + m))
```

**Back-translation**

若单步余量为正，且已知道一步外推的结论，又规定任何证据支持的外推均能由原观察支持，则这一已知结论不属于证据。它本身能再支持一步，原观察却不能，所以并非所有已知项都属于证据。

**Scope of the reconstruction**

当前证据所许可的外推都不得超过原观察的余量。这项前提使刚推得的边界虽已知却不能充作新证据。第一项附证另要求 A、B 中至少一项是基本根据，忘掉 A 后便只剩 B 可作见证。第二项只要求有某个基本根据支持 B，因而只能保证有一个异于 A 的根据。

[Lean 4 · inferredNotBasic](../../corpus/PhilosophyLean/RelativityBooks.lean#L1533)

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
