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

[Lean 4 · commonApperception](../../corpus/PhilosophyLean/KantCritiques.lean#L3781)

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

[Lean 4 · unitedYetUndetermined](../../corpus/PhilosophyLean/KantCritiques.lean#L6908)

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

[Lean 4 · leastExtension](../../corpus/PhilosophyLean/KantCritiques.lean#L8944)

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

[Lean 4 · meetActual](../../corpus/PhilosophyLean/KantCritiques.lean#L8959)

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

[Lean 4 · neither](../../corpus/PhilosophyLean/KantCritiques.lean#L9916)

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

[Lean 4 · magnitude](../../corpus/PhilosophyLean/KantCritiques.lean#L9937)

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

[Lean 4 · ratioEssendi](../../corpus/PhilosophyLean/KantCritiques.lean#L1614)

```lean
∀ {A I X : Type} (c : PhilosophyLean.KantCritiques.KpV.Preface.Account A I X),
  PhilosophyLean.KantCritiques.KpV.Preface.RationalForm c →
    ¬PhilosophyLean.KantCritiques.KpV.Preface.Free c → ¬PhilosophyLean.KantCritiques.KpV.Universal c.rule.valid
```

## C08

**The moral law as the ground of our knowledge of freedom**

Kant · Critique of Practical Reason · [Preface, pp. 4–5 and note. See §6 n., pp. 52–54, and §7 n., p. 56.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

[逐条核读](../../corpus/notes/entries/02-KpV.md#0329) · [本章](../../corpus/systems/Kant.md)

At AA 5:4 Kant distinguishes what makes the law possible from how we first recognise freedom. In the example of the threatened witness at AA 5:30, the witness acknowledges that he can refuse because he knows he ought to. C08 concerns any class of permitted interpretations under the stated assumptions. The witness’s own judgment is examined in threatenedWitness.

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

[Lean 4 · ratioCognoscendi](../../corpus/PhilosophyLean/KantCritiques.lean#L1627)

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

**Freedom and natural mechanism in one subject**

Kant · Critique of Practical Reason · [Preface, AA V 6 n.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

[逐条核读](../../corpus/notes/entries/02-KpV.md#0330) · [本章](../../corpus/systems/Kant.md)

In the note on AA V 6 Kant ascribes both freedom and natural mechanism to one human subject. For freedom, as disclosed by the moral law, we represent ourselves as things in themselves in pure consciousness. For mechanism under natural law we represent ourselves as appearances in empirical consciousness. The premise ascribing both causalities to one subject supplies the shared witness.

[Further reading and proofs](../../corpus/READINGS.md#c09)

**Formal logic**

```text
∀(X : 𝒰) (freeCausality, naturalMechanism, inPureConsciousness,
inEmpiricalConsciousness : X ⟶ Prop) . (∀(x : X) . freeCausality(x) ⟶
inPureConsciousness(x)) ⟶ (∀(x : X) . naturalMechanism(x) ⟶
inEmpiricalConsciousness(x)) ⟶ (∃(x : X) . freeCausality(x) ∧ naturalMechanism(x)) ⟶
∃(x : X) . freeCausality(x) ∧ naturalMechanism(x) ∧ inPureConsciousness(x) ∧
inEmpiricalConsciousness(x)
```

**Back-translation**

若自由的因果性要求在纯粹意识中将主体表象为自在之物，自然机制要求在经验意识中将主体表象为现象，而且确有同一主体兼具这两种因果性，那么这个主体须在上述两层关系中得到表象。

**Scope of the reconstruction**

存在量词从前提到结论沿用同一主体。两种表象的规定都取自脚注。

[Lean 4 · oneSubjectOfBothCausalities](../../corpus/PhilosophyLean/KantCritiques.lean#L1656)

```lean
∀ (X : Type) (freeCausality naturalMechanism inPureConsciousness inEmpiricalConsciousness : X → Prop),
  (∀ (x : X), freeCausality x → inPureConsciousness x) →
    (∀ (x : X), naturalMechanism x → inEmpiricalConsciousness x) →
      (∃ x, freeCausality x ∧ naturalMechanism x) →
        ∃ x, freeCausality x ∧ naturalMechanism x ∧ inPureConsciousness x ∧ inEmpiricalConsciousness x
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

[Lean 4 · antinomyOfTaste](../../corpus/PhilosophyLean/KantCritiques.lean#L1184)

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

[Lean 4 · indeterminable](../../corpus/PhilosophyLean/KantCritiques.lean#L8609)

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

[Lean 4 · resolutionWithoutIdentification](../../corpus/PhilosophyLean/KantCritiques.lean#L8635)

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

[Lean 4 · theStandpointRecoveredInScience](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1634)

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

[Lean 4 · theCircleOfMediations](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1647)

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

[Lean 4 · natureAndSpiritInTheThreeSyllogisms](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L1666)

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

**Determination and mediation at the absolute beginning**

Hegel · Science of Logic · [GW 11, 33, 36–38](<https://hegel.idealismedition.com/text?work=gw-11>)

[逐条核读](../../corpus/notes/entries/07-WdL.md#1447) · [本章](../../corpus/systems/Hegel.md)

On page 33 Hegel considers a determination relative to something else and a distinction within the beginning itself. Each would relate different terms, introducing mediation. On pages 36–38 he considers an analysis of the familiar representation of a beginning. The concrete unity disclosed by the analysis already presupposes a movement of mediation.

[Further reading and proofs](../../corpus/READINGS.md#c22)

**Formal logic**

```text
∀(F : 𝒰) (p : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ EmptyContent(p)
```

**Back-translation**

在给定的规定分析下，若开端没有中介，就不存在属于其内容的规定。

**Scope of the reconstruction**

每一规定都须引入对外或内部的区别，每一种区别都涉及中介。在排除这些中介的条件下，开端没有任何这样的规定。附证 beginningWithOpenModes 将这一步推广到任意多种区别。

[Lean 4 · unmediatedBeginning](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L93)

```lean
∀ {F : Type} {p : F → Prop} (a : PhilosophyLean.HegelLogic.Analysis p),
  PhilosophyLean.HegelLogic.Unmediated a → PhilosophyLean.HegelLogic.EmptyContent p
```

## C23

**Pure being and pure nothing in empty intuition and thought**

Hegel · Science of Logic · [GW 11, 33, 43–44](<https://hegel.idealismedition.com/text?work=gw-11>)

[逐条核读](../../corpus/notes/entries/07-WdL.md#1450) · [本章](../../corpus/systems/Hegel.md)

Section A describes pure being as empty intuition and empty thought. Section B says that intuiting or thinking nothing has a meaning. It identifies this very intuition or thinking as empty, just as in the account of pure being. The proof takes the absence of any determinate content in pure nothing as a premise from section B.

[Further reading and proofs](../../corpus/READINGS.md#c23)

**Formal logic**

```text
∀(F : 𝒰) (being, nothing : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶
EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(nothing, being)
```

**Back-translation**

若纯有按给定分析没有中介，纯无又没有任何规定，则两者同具相同内容，且找不到一个纯无具备而纯有缺少的规定。

**Scope of the reconstruction**

纯有的无规定性由第 33 页的开端论证得到，纯无的无规定性另从第 44 页取作前提。两者在逐项比较所列规定时相同。

[Lean 4 · fromOpeningToSameness](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L129)

```lean
∀ {F : Type} {being nothing : F → Prop} (a : PhilosophyLean.HegelLogic.Analysis being),
  PhilosophyLean.HegelLogic.Unmediated a →
    PhilosophyLean.HegelLogic.EmptyContent nothing →
      PhilosophyLean.HegelLogic.SameContent being nothing ∧ ¬PhilosophyLean.HegelLogic.Difference nothing being
```

## C24

**The transition into the other and its representation by a relation**

Hegel · Science of Logic · [GW 11, 44, 49–51](<https://hegel.idealismedition.com/text?work=gw-11>)

[逐条核读](../../corpus/notes/entries/07-WdL.md#1452) · [本章](../../corpus/systems/Hegel.md)

Hegel writes that each has already passed into the other. Each vanishes immediately in its opposite, and their truth is this movement. On page 49 he treats the proposition expressing sameness as containing both determinations in their distinction. The formal test fixes a list of marks and varies an independently supplied relation on two positions.

[Further reading and proofs](../../corpus/READINGS.md#c24)

**Formal logic**

```text
∃(v : Pole → 𝔹 → Prop) . SameContent(v(being), v(nothing)) ∧ (∃(r, s : Pole → Pole →
Prop) . BothWays(r) ∧ ¬BothWays(s))
```

**Back-translation**

存在一种赋值，使有和无具有相同内容。另可找到两种关系，一种有两个方向的过渡，另一种不具备这两个方向。

**Scope of the reconstruction**

两处同具空的内容。证明另给两种关系，分别联系内容相同而位置有别的两项和内容相同且位置相同的两项。由此一项双向通达，另一项并不双向通达。黑格尔在第 44 页正面写出各自立即消逝在对方中，补证 vanishingInTheOther 直接取这一句为前提。

[Lean 4 · transitionUnderdetermined](../../corpus/PhilosophyLean/HegelLogicSystem.lean#L161)

```lean
∃ v,
  PhilosophyLean.HegelLogic.SameContent (v PhilosophyLean.HegelLogic.Pole.being) (v PhilosophyLean.HegelLogic.Pole.nothing) ∧
    ∃ r s, PhilosophyLean.HegelLogic.BothWays r ∧ ¬PhilosophyLean.HegelLogic.BothWays s
```

## C25

**Parts of the boundaries already drawn**

Frege · The Foundations of Arithmetic · [§88, pp. 99–101, especially p. 100 n. ** (Gutenberg n. 103)](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#1917) · [本章](../../corpus/systems/Frege.md)

In §88 Frege represents a concept defined by coordinate marks by the common part of their regions. The double-asterisk note on p. 100 also covers disjunction. In the local reconstruction a point is on a boundary if membership changes relative to that point in every neighbourhood. Intersection lets one combine the two neighbourhoods on which the constituents are constant.

[Further reading and proofs](../../corpus/READINGS.md#c25)

**Formal logic**

```text
∀(A, I : 𝒰[u]) (test : I → A → Prop) (N : (A → Prop) → Prop) (x : A) (m : Marks(I))
. (∀(U, V : A → Prop) . N(U) ⟶ N(V) ⟶ N(λ(y : A) . U(y) ∧ V(y))) ⟶
boundaryAt(N,x,λ(y : A) . satisfies(test,y,m)) ⟶ (∃(i : I) . usedMark(i,m) ∧
boundaryAt(N,x,test(i)))
```

**Back-translation**

给定一点及其邻域，邻域能两两取交。若有限次取交、并所得的区域在此点有边界，就有一项实际用到的标志也在此点有边界。

**Scope of the reconstruction**

将界点写为每个邻域内都有一点同本点的归属不同。若两项各在一个邻域中归属不变，它们在两个邻域的交内都不变，因而合取、析取也不变。逐层回推到原有标志。

[Lean 4 · boundaryFromConstituentMarks](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L4465)

```lean
∀ (A I : Type u) (test : I → A → Prop) (N : (A → Prop) → Prop) (x : A) (m : PhilosophyLean.Frege.Book.Series.Marks I),
  (∀ (U V : A → Prop), N U → N V → N fun y => U y ∧ V y) →
    (PhilosophyLean.Frege.Book.Series.boundaryAt N x fun y => PhilosophyLean.Frege.Book.Series.satisfies test y m) →
      ∃ i, PhilosophyLean.Frege.Book.Series.usedMark i m ∧ PhilosophyLean.Frege.Book.Series.boundaryAt N x (test i)
```

## C26

**A universal judgment and an assertion of existence**

Frege · The Foundations of Arithmetic · [§§53, 88, pp. 64–65, 99–100. Compare §§74–75, pp. 87–89](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#2012) · [本章](../../corpus/systems/Frege.md)

Frege considers a universal affirmative in which the predicate concept might be contained in the subject concept. He asks how that account would apply to an existential judgment. We use his statement in §53 about affirming existence to compare the two forms. One counts exceptions to a universal, the other counts instances of a conjunction.

[Further reading and proofs](../../corpus/READINGS.md#c26)

**Formal logic**

```text
∀(A, B : 𝒰) (C : Counting(A,B)) (F, P : A → Prop) . ((∀(x : A) . F(x) ⟶ P(x)) ↔
Counting.count(C,λ(x : A) . F(x) ∧ ¬P(x)) = Counting.zero(C)) ∧ ((∃(x : A) . F(x) ∧
P(x)) ↔ Counting.count(C,λ(x : A) . F(x) ∧ P(x)) ≠ Counting.zero(C))
```

**Back-translation**

「每个 F 都是 P」相当于「是 F 而非 P」的数为零。「有的 F 是 P」相当于「既是 F 也是 P」的数非零。

**Scope of the reconstruction**

把 §53 的存在说法用于 §88 提到的两种句式。第一句排除反例，第二句要有共同实例。由前一概念为空恢复全称肯定时使用经典推理。

[Lean 4 · universalAndExistentialJudgments](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12253)

```lean
∀ (A B : Type) (C : PhilosophyLean.Frege.Book.Counting A B) (F P : A → Prop),
  ((∀ (x : A), F x → P x) ↔ (C.count fun x => F x ∧ ¬P x) = C.zero) ∧
    ((∃ x, F x ∧ P x) ↔ (C.count fun x => F x ∧ P x) ≠ C.zero)
```

## C27

**Removing an instance of the given concept**

Frege · The Foundations of Arithmetic · [§§73, 76, 78, pp. 85–86, 89–92. Read with §88, p. 101](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#1918) · [本章](../../corpus/systems/Frege.md)

The concept in the definition of immediate succession in §76 is quantified over. Given that the number of G immediately follows the number of F, choose the concept H and the instance a furnished by that definition. A matching sends a to an instance of G. Deleting the two matched objects permits G itself to supply the witness, an application here of the combination of definitions discussed in §88.

[Further reading and proofs](../../corpus/READINGS.md#c27)

**Formal logic**

```text
∀(A, B : 𝒰) (C : Counting(A,B)) (F, G : A → Prop) .
Counting.Next(C,Counting.count(C,F),Counting.count(C,G)) ↔ (∃(x : A) . G(x) ∧
Equinumerous(without(G,x),F))
```

**Back-translation**

G 的数紧接在 F 的数之后，恰当能在 G 之下取出一项，使余下的概念与 F 等数。

**Scope of the reconstruction**

§76 给出的见证可以是另一个与 G 等数的概念。借配对把原来取出的对象移到 G 下，两端各去一项，余下的仍可配齐，才得到关于指定的 G 的说法。

[Lean 4 · successionByDeletingFromTheGivenConcept](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12236)

```lean
∀ (A B : Type) (C : PhilosophyLean.Frege.Book.Counting A B) (F G : A → Prop),
  C.Next (C.count F) (C.count G) ↔
    ∃ x, G x ∧ PhilosophyLean.Frege.Equinumerous (PhilosophyLean.Frege.Book.without G x) F
```

## C28

**A number immediately following itself**

Frege · The Foundations of Arithmetic · [§§76, 83–84, pp. 89–90, 95–97. Compare §88, p. 101](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#2013) · [本章](../../corpus/systems/Frege.md)

Section 83 requires that no finite number follow itself. Frege says in §84 that the number of finite numbers does follow itself. Taking the same concept in both places of the preceding deletion criterion gives a route to this conclusion. In same-domain counting, pair the finite numbers with their successors and delete zero.

[Further reading and proofs](../../corpus/READINGS.md#c28)

**Formal logic**

```text
∀(A, B : 𝒰) (C : Counting(A,B)) (F : A → Prop) . (∃(x : A) . F(x) ∧
Equinumerous(without(F,x),F)) ↔
Counting.Next(C,Counting.count(C,F),Counting.count(C,F)) ∧
¬Counting.Finite(C,Counting.count(C,F))
```

**Back-translation**

能从 F 下去掉一项仍与 F 等数，恰当 F 的数紧接自身而且不在有限数列中。

**Scope of the reconstruction**

用同一个 F 占据紧接两端的概念位置，再由 §83 的无环性排除有限。反向只用自接。§84 说 ∞₁ 跟随自身。这里取「有限数」为 F，删去零，即可补出紧接自身这一步。

[Lean 4 · selfSuccessionAndInfinity](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12267)

```lean
∀ (A B : Type) (C : PhilosophyLean.Frege.Book.Counting A B) (F : A → Prop),
  (∃ x, F x ∧ PhilosophyLean.Frege.Equinumerous (PhilosophyLean.Frege.Book.without F x) F) ↔
    C.Next (C.count F) (C.count F) ∧ ¬C.Finite (C.count F)
```

## C29

**Two series ending in finite numbers**

Frege · The Foundations of Arithmetic · [§§81–83, 91, pp. 94–96, 103–104. See also Begriffsschrift (1879), pp. 86–87, formula (133)](<https://www.gutenberg.org/ebooks/48312>)

[逐条核读](../../corpus/notes/entries/08-Frege.md#2014) · [本章](../../corpus/systems/Frege.md)

Frege cites the last numbered formula of the Begriffsschrift for the comparison of two terms following the same starting point. Apply it to finite numbers following zero. Membership in a series also includes identity, so the possibility of a term equal to zero needs a separate step. The inclusion of one series in the other is a consequence drawn here.

[Further reading and proofs](../../corpus/READINGS.md#c29)

**Formal logic**

```text
∀(A : 𝒰) (C : Counting(A,A)) (m, y : A) . Counting.Finite(C,m) ⟶
Counting.Finite(C,y) ⟶ (∀(z : A) . Reach(Counting.Next(C),z,m) ⟶
Reach(Counting.Next(C),z,y)) ∨ (∀(z : A) . Reach(Counting.Next(C),z,y) ⟶
Reach(Counting.Next(C),z,m))
```

**Back-translation**

任给两个有限数，取分别以它们为末项的系列，总有一段包含在另一段中。

**Scope of the reconstruction**

§91 引式 133 说的是共同起点以后的两项可比较。这里用在从零起的列。若一项正是零，须另取 §81 允许相同的条款。其余情形由该式和跟随的传递得到包含。

[Lean 4 · nestedSegmentsOfFiniteNumbers](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12279)

```lean
∀ (A : Type) (C : PhilosophyLean.Frege.Book.Counting A A) (m y : A),
  C.Finite m →
    C.Finite y →
      (∀ (z : A), PhilosophyLean.Frege.Book.Reach C.Next z m → PhilosophyLean.Frege.Book.Reach C.Next z y) ∨
        ∀ (z : A), PhilosophyLean.Frege.Book.Reach C.Next z y → PhilosophyLean.Frege.Book.Reach C.Next z m
```

## C30

**Four connectives expressed through incompatibility**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, pp. 147–148, 151–152, incompatibility](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf>)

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

[Lean 4 · incompatibilityBasis](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L1154)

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

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, pp. 149–150, principle (4)](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf>)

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

[Lean 4 · fourth](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12374)

```lean
∀ (p q r : Prop), PhilosophyLean.Russell.Book.implies (p ∨ q ∨ r) (q ∨ p ∨ r)
```

## C32

**How the fifth principle preserves a common disjunct**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, p. 150, principle (5)](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf>)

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

[Lean 4 · fifth](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12380)

```lean
∀ (p q r : Prop),
  PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies q r)
    (PhilosophyLean.Russell.Book.implies (p ∨ q) (p ∨ r))
```

## C33

**Transitivity from the fifth and fourth principles**

Russell · Introduction to Mathematical Philosophy · [Chapter XIV, pp. 150–151, the two uses of a principle](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf>)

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

[Lean 4 · ordered_chain](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L12385)

```lean
∀ (p q r : Prop),
  PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies p q)
    (PhilosophyLean.Russell.Book.implies (PhilosophyLean.Russell.Book.implies q r) (PhilosophyLean.Russell.Book.implies p r))
```

## C34

**A shorter proof when both implications are given**

Russell · Introduction to Mathematical Philosophy · [Compare Chapter XIV, pp. 149–151](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf>)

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

两个前提由 Lean 的函数箭头传入。在 q 蕴涵 r 的两端同添非 p，得到一条新蕴涵。它的前件正是给定的 p 蕴涵 q，分离得到 p 蕴涵 r。C33 证明的是一个完整的嵌套蕴涵式。

[Lean 4 · implicationChain](../../corpus/PhilosophyLean/FregeRussellBooks.lean#L1173)

```lean
∀ {p q r : Prop},
  PhilosophyLean.Russell.Book.implies p q → PhilosophyLean.Russell.Book.implies q r → PhilosophyLean.Russell.Book.implies p r
```

## C35

**Reading the symphony from the score**

Wittgenstein · Tractatus Logico-Philosophicus · [4.011–4.0141, German pp. 62–64](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#2978) · [本章](../../corpus/systems/Wittgenstein.md)

At 4.011 a printed proposition hardly looks like a picture. Musical notation is another instance. Even sharps and flats, the apparent irregularities of 4.013, picture what they express. At 4.0141 the musician reads a symphony from a score. Given the signs and what is to be read, a function that does this exists just when the same signs always give the same content.

[Further reading and proofs](../../corpus/READINGS.md#c35)

**Formal logic**

```text
∀(S, A, B : 𝒰) (e : S → A) (m : S → B) . recoverable(e, m) ↔ (∀(s, t : S) . e(s) =
e(t) ⟶ m(s) = m(t))
```

**Back-translation**

要有一种读法能从实际产生的每份记录读出所记的内容，充要条件是只要记录一样，所记的内容也一样。

**Scope of the reconstruction**

读法只须在实际生成的记录上成功，其他输入可以不给结果。证明从产生同一记录的场合中任选一次作代表，取得这样的函数。音乐家读谱本有通则可循。附证从刻纹写成总谱，再从谱读回交响曲。

[Lean 4 · usableRule](../../corpus/PhilosophyLean/LanguageConstruction.lean#L10049)

```lean
∀ {S A B : Type} (e : S → A) (m : S → B), PhilosophyLean.TractatusProjection.recoverable e m ↔ ∀ (s t : S), e s = e t → m s = m t
```

## C36

**Translating between the score and the record**

Wittgenstein · Tractatus Logico-Philosophicus · [4.014–4.0141, German p. 64](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#2979) · [本章](../../corpus/systems/Wittgenstein.md)

At 4.0141 the symphony can be derived both from the score and from the line on the record. The last sentence gives a translation from notation to record. If we specify what counts as the same notation and the same groove under translation, we can state the condition for translating in both directions just for instances of one symphony.

[Further reading and proofs](../../corpus/READINGS.md#c36)

**Formal logic**

```text
∀(S, A, B, C : 𝒰) (disc : S → A) (score : S → B) (music : S → C) . recoverable(disc,
music) ⟶ recoverable(score, music) ⟶ (recoverable(disc, score) ∧ recoverable(score,
disc) ↔ (∀(x, y : S) . music(x) = music(y) ⟶ (disc(x) = disc(y) ↔ score(x) =
score(y))))
```

**Back-translation**

若从刻纹和谱都能读出交响曲，那么两者可相互读出，恰在记录同一交响曲的各个场合中，刻纹相同等价于谱相同时。

**Scope of the reconstruction**

给定这两种记法，交响曲不同，谱必不同，刻纹也必不同。所以只需考察同一交响曲的各个场合。附证把总谱译成唱片的记法，再循刻纹经交响曲写回谱，说明来回之后仍能从谱读出原曲。

[Lean 4 · discAndScore](../../corpus/PhilosophyLean/LanguageConstruction.lean#L10065)

```lean
∀ {S A B C : Type} (disc : S → A) (score : S → B) (music : S → C),
  PhilosophyLean.TractatusProjection.recoverable disc music →
    PhilosophyLean.TractatusProjection.recoverable score music →
      (PhilosophyLean.TractatusProjection.recoverable disc score ∧ PhilosophyLean.TractatusProjection.recoverable score disc ↔
        ∀ (x y : S), music x = music y → (disc x = disc y ↔ score x = score y))
```

## C37

**From the groove through the symphony to the score**

Wittgenstein · Tractatus Logico-Philosophicus · [4.0141, German p. 64](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#2980) · [本章](../../corpus/systems/Wittgenstein.md)

At 4.0141 the 1921 printing, p. 213, has only a reference to supplement no. 72. In the 1922 passage one derives the symphony from the line on the gramophone record and then derives the score again by the first rule. Here that rule projects the symphony into notation. Reading the resulting score must yield the symphony the musician started with.

[Further reading and proofs](../../corpus/READINGS.md#c37)

**Formal logic**

```text
∀(P, D, M, S : 𝒰) (disc : P → D) (music : P → M) (play : D → M) (write : M → S)
(read : S → M) . (∀(p : P) . play(disc(p)) = music(p)) ⟶ (∀(m : M) . read(write(m))
= m) ⟶ recoverable(disc,write ∘ music) ∧ (∀(p : P) . read(write(music(p))) =
play(disc(p))) ∧ (∀(p, q : P) . write(music(p)) = write(music(q)) ↔ music(p) =
music(q))
```

**Back-translation**

设循刻纹能得到所录的交响曲，依投射规则写成的谱又能读回所写的交响曲。于是从刻纹就能得到按这条规则写成的总谱。读这份谱，所得与循刻纹所得相同。两份这样的谱相同，恰在交响曲相同时。

**Scope of the reconstruction**

按指定的投射规则写成的谱可以直接由刻纹取得。因为读谱能读回乐曲，相同的谱也就给出相同的交响曲。附证再说明从谱出发走完一趟，重得原谱的充要条件是这份谱本来就能依该规则写出。

[Lean 4 · scoreFromTheSymphony](../../corpus/PhilosophyLean/LanguageConstruction.lean#L10077)

```lean
∀ (P D M S : Type) (disc : P → D) (music : P → M) (play : D → M) (write : M → S) (read : S → M),
  (∀ (p : P), play (disc p) = music p) →
    (∀ (m : M), read (write m) = m) →
      PhilosophyLean.TractatusProjection.recoverable disc (write ∘ music) ∧
        (∀ (p : P), read (write (music p)) = play (disc p)) ∧
          ∀ (p q : P), write (music p) = write (music q) ↔ music p = music q
```

## C38

**The sense of the conclusion within that of the premise**

Wittgenstein · Tractatus Logico-Philosophicus · [5.11–5.122, German pp. 104–106. See also 4.463](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#3024) · [本章](../../corpus/systems/Wittgenstein.md)

At 5.12 the 1922 German text makes all truth-grounds of the second proposition, q, truth-grounds of the first, p. The 1921 printing on p. 229 interchanges the ordinals. The 1922 order agrees with 5.11. When p follows from q, 5.122 places the sense of p within the sense of q.

[Further reading and proofs](../../corpus/READINGS.md#c38)

**Formal logic**

```text
∀(A : 𝒰) (q, p : Formula(A)) . Consequence(q ∷ [], p) ↔ ContentPart(p, q)
```

**Back-translation**

以句子排除的可能表示它的内容，从 q 推出 p，恰在 p 的内容包含于 q 的内容中时。

**Scope of the reconstruction**

依 1922 年版，令 q 真的每个赋值也令 p 真。参照 4.463，以被排除的赋值表示内容，包含方向便随取补而反转。5.12 用 wenn 引出一个条件，式中的充要关系来自对单前提推出与内容包含的定义。

[Lean 4 · senseInclusion](../../corpus/PhilosophyLean/LanguageConstruction.lean#L155)

```lean
∀ {A : Type} (q p : PhilosophyLean.Wittgenstein.Formula A),
  PhilosophyLean.Wittgenstein.Consequence [q] p ↔ PhilosophyLean.Tractatus.ContentPart p q
```

## C39

**A proposition that affirms both propositions**

Wittgenstein · Tractatus Logico-Philosophicus · [5.124–5.1241, German p. 106. See also 4.46–4.463](<https://www.gutenberg.org/ebooks/5740>)

[逐条核读](../../corpus/notes/entries/10-Wittgenstein.md#3023) · [本章](../../corpus/systems/Wittgenstein.md)

By 5.124 a proposition affirms every proposition that follows from it. The conjunction at 5.1241 affirms both p and q. The next sentence calls them opposed if no meaningful proposition affirms both. We use 4.46–4.463 to interpret that qualification in terms of having both a true case and a false case.

[Further reading and proofs](../../corpus/READINGS.md#c39)

**Formal logic**

```text
∀(A : 𝒰) (p, q : Formula(A)) . Bipolar(p) ⟶ ((∃(r : Formula(A)) . Bipolar(r) ∧
Consequence(r ∷ [], p) ∧ Consequence(r ∷ [], q)) ↔ (∃(w : A → 𝔹) . Ground(p, w) ∧
Ground(q, w)))
```

**Back-translation**

若 p 能真也能假，就有一个能真能假的句子同时推出 p、q，当且仅当 p、q 有共同的真值根据。

**Scope of the reconstruction**

参照 4.46–4.463，把有意义（sinnvoll）落实为能真也能假。若有一个这样的句子同时肯定两者，从它取一个真例就得到共同根据。反过来用合取，拿共同根据作它的真例，再取 p 的一个假例作它的假例。

[Lean 4 · commonAssertion](../../corpus/PhilosophyLean/LanguageConstruction.lean#L2076)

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

[Lean 4 · apple_rule](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9613)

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

[Lean 4 · apples](../../corpus/PhilosophyLean/LanguageConstruction.lean#L10530)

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

[Lean 4 · minimal](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9588)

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

[Lean 4 · contact](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9606)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} {p : A},
  R seed p → PhilosophyLean.Aufbau.Boundary.InField seed R p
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

[Lean 4 · island](../../corpus/PhilosophyLean/LanguageConstruction.lean#L9597)

```lean
∀ {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop} (I : A → Prop),
  (∀ (p : A), seed p → ¬I p) →
    (∀ (P : A → Prop) (p : A), R P p → I p → ∃ q, P q ∧ I q) →
      ∀ (p : A), PhilosophyLean.Aufbau.Boundary.InField seed R p → ¬I p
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
