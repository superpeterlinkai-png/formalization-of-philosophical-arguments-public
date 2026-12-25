# Reading the 56 cases in context

Each entry starts with the problem in the text. The Chinese rendering states the premises and conclusion of the formula. The following note marks what the reconstruction assumes or leaves open. The source links lead to the edition or its catalogue entry.

[How the translations were tested](SEMANTICS.md) · [Search all declarations](REVIEW.md)

## Kant · Critique of Pure Reason

### C01

[A115–117, section III and the note at A117](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

At A115–117 Kant asks how sensibility, imagination and apperception cooperate in one experience. The note at A117 relates scattered empirical consciousness to one original consciousness. The common subject in this calculation is supplied at that point. The formula starts after the synthesis that makes such belonging possible.

~~~text
∀(R, E, S : 𝒰) (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R → Prop) . (∀(r : R) . ∃(e : E) . canEnter(r, e)) ⟶ (∃(s : S) . ∀(e : E) . belongs(e, s)) ⟶ (∀(r : R) (e : E) (s : S) . canEnter(r, e) ⟶ belongs(e, s) ⟶ canOwn(s, r)) ⟶ (∃(s : S) . ∀(r : R) . canOwn(s, r))
~~~

**回译**　每个表象都能进入某个经验意识。所有经验意识都归于同一个主体。对任意表象、经验意识和主体，若该表象能进入这个意识，而这个意识归于该主体，则该主体能把该表象算作自己的。在这三个前提下，有一个主体能把每个表象都算作自己的。

**范围**　共同主体由第二个前提给出。只对这个主体要求第三条规则也足够推出结论。第三条规则本身更强。综合如何使共同归属成为可能，仍须回到 A115–117。

[Lean · commonApperception](PhilosophyLean/KantCritiques.lean#L3961) · [Scope test](TranslationTests.lean#L16)

### C02

[A177–178/B220, the principle of the analogies](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

Kant brings the apprehensions under rules that determine how appearances stand to one another in time. The Analogies take up persistence, succession and simultaneity. The numerical tag used here belongs to our illustration. Losing a tag cannot by itself explain the need for any particular rule.

~~~text
Together(recordOfPast) ∧ (∀(K : 𝒰) (order : ℕ → K) . order(0) = order(1) ⟶ ¬FormCriterion(order, λ(i : ℕ) . i = 0))
~~~

**回译**　在给定的过去记录里，一个主体伴随所有项。任何把第 0 项和第 1 项标成一样的次序标记，都无法让人只凭标记认出哪一项是第 0 项。

**范围**　例子检验标记遗漏了什么。经验类比还要给出规定现象间时间关系的规则。

[Lean · unitedYetUndetermined](PhilosophyLean/KantCritiques.lean#L7314)

### C03

[A219–226/B266–273, the postulates of empirical thought](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

The second postulate connects actuality with the material conditions of experience. Perception of an effect can give access to something that is not immediately perceived. Closing a domain under given laws represents the reach of the inference after those laws have been specified.

~~~text
∀(X : 𝒰) (start : X → Prop) (edge : X → X → Prop) . (∀(x : X) . start(x) ⟶ reached(start, edge, x)) ∧ (∀(x, y : X) . reached(start, edge, x) ⟶ edge(x, y) ⟶ reached(start, edge, y)) ∧ (∀(q : X → Prop) . (∀(x : X) . start(x) ⟶ q(x)) ⟶ (∀(x, y : X) . q(x) ⟶ edge(x, y) ⟶ q(y)) ⟶ (∀(x : X) . reached(start, edge, x) ⟶ q(x)))
~~~

**回译**　从起点沿给定关系有限步能到的范围，包含所有起点，沿该关系再走一步仍在其中。任何满足这两点的范围都包含它。

**范围**　这里证明的是最小闭包。康德的公设还要求说明经验证据怎样同知觉相连。

[Lean · leastExtension](PhilosophyLean/KantCritiques.lean#L9582)

### C04

[A225–226/B272–273, prior to perception and prior to experience](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

The attraction of iron filings makes Kant’s point about the timing of the judgment. We judge the magnetic matter to exist before perceiving it directly because we already have a perception linked to it by an empirical law. Remove that link and the indirect warrant goes with it.

~~~text
∀(X : 𝒰) (s : Sensibility(X)) (p : Perception(s)) (edge : X → X → Prop) . (∀(y, x : X) . path(p, y, x) ↔ (∃(n : ℕ) . Steps(edge, y, n, x))) ⟶ (∀(x : X) . Actual(p, x) ↔ reached(perceived(p), edge, x))
~~~

**回译**　若知觉所用的联系路径恰好等于沿给定关系走有限步，那么按该知觉判为现实的对象，恰好是从某个已知觉对象有限步可达的对象。

**范围**　零步包含直接知觉。铁屑例所依赖的经验法则由路径前提引入。

[Lean · meetActual](PhilosophyLean/KantCritiques.lean#L9597)

### C05

[A503/B531, the example of smell](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

At A503/B531 Kant changes the scope of the negation. A body with no smell can defeat both positive descriptions. The denial of the first description still holds of it. This prepares the distinction between contradictory and dialectically opposed judgments.

~~~text
∀(D, P : Prop) . ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
~~~

**回译**　把两种肯定描述分别写成“有气味且好闻”和“有气味且不好闻”。它们同时不成立，当且仅当没有气味。

**范围**　否定整个合取也容许无气味。式中第二种描述已用共同条件下的补项表示，不能直接读成对一切嗅觉经验的分类。

[Lean · neither](PhilosophyLean/KantCritiques.lean#L10550)

### C06

[A504–506/B532–534, the magnitude of the world](<https://kant.bbaw.de/de/abt-i/die-drei-kritiken>)

In applying the example to the world Kant asks what entitled us to treat the series of appearances as an independently given whole. An indefinite continuation of the regress supplies no completed magnitude. The model isolates the presupposition shared by the two determinations.

~~~text
∀(whole, infinite, finite, split : Prop) . (infinite ↔ whole ∧ split) ⟶ (finite ↔ whole ∧ ¬split) ⟶ (¬infinite ∧ ¬finite ↔ ¬whole)
~~~

**回译**　若无限等于整体已给定并满足某规定，有限等于整体已给定而不满足该规定，则两者都不成立恰好意味着整体未给定。

**范围**　两个等价式是解释前提。世界作为完成的整体能否给定，仍须回到二律背反的论证。

[Lean · magnitude](PhilosophyLean/KantCritiques.lean#L10571)

## Kant · Critique of Practical Reason

### C07

[Preface, pp. 4–5 n. See also §5, pp. 51–52.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

Kant calls freedom the ground of the being of the moral law at AA 5:4 n. The later problem at AA 5:28–29 starts conditionally from the form of legislation. Varying a desire is our test of dependence. It presupposes that the law applies across the situations being compared.

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ ¬Free(c) ⟶ ¬Universal(valid(rule(c)))
~~~

**回译**　假定立法根据若属于形式就不属于显象。若有显象足以立法，该规则便不可能对每个主体在每个情形中都有效。

**范围**　模型中的自由排除显象成为充分立法根据。自由的积极规定和行动的因果过程另须说明。

[Lean · ratioEssendi](PhilosophyLean/KantCritiques.lean#L1641)

### C08

[Preface, pp. 4–5 and note. See §6 n., pp. 52–54, and §7 n., p. 56.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

At AA 5:4 Kant distinguishes what makes the law possible from how we first recognise freedom. In the example of the threatened witness at AA 5:30, the witness acknowledges that he can refuse because he knows he ought to. C08 concerns any class of permitted interpretations under the stated assumptions. C09 constructs a particular pair. The witness’s own judgment is examined in threatenedWitness.

~~~text
∀(A, I, X, W : 𝒰) (c : W → Account(A, I, X)) (allowed : W → Prop) . (∀(w : W) . allowed(w) ⟶ RationalForm(c(w))) ⟶ (∃(w : W) . allowed(w) ∧ Universal(valid(rule(c(w))))) ⟶ (∃(w : W) . allowed(w) ∧ ¬Free(c(w))) ⟶ (∃(w : W) . allowed(w) ∧ Free(c(w))) ∧ ¬Warrant(c, allowed) ∧ Warrant(c, WithLaw(c, allowed))
~~~

**回译**　在允许的每种解释里，立法的形式根据都不属于显象。若其中一种满足普遍效力，又有一种缺少自由，则至少有一种具有自由。原范围不能保证自由，加入普遍效力限制后，剩余解释非空且全都具有自由。

**范围**　这里改变可接受解释的范围。证人在威胁下怎样认识自己的能力，见增补的证人例。

[Lean · ratioCognoscendi](PhilosophyLean/KantCritiques.lean#L1654) · [threatenedWitness](Passages.lean#L24)

### C09

[Comparison for the note on p. 5. See also pp. 9–10.](<https://www.deutschestextarchiv.de/kant_pvernunft_1788>)

Kant restricts what theoretical cognition can establish about freedom. We hold a record of antecedents fixed as a test of that restriction. The formal construction leaves the assignment of legislative authority free, so it cannot establish the practical reality of freedom.

~~~text
[c : 𝔹 → Account(𝟙, 𝔹, Ground) ≔ λ(b : 𝔹) . casesOfWill(b, ⊥)] (∀(x : Ground) . antecedent(c(true), x) ↔ antecedent(c(false), x)) ∧ (∃(w : 𝔹) . Free(c(w))) ∧ ¬Warrant(c, λ(x : 𝔹) . ⊤) ∧ Warrant(c, WithLaw(c, λ(x : 𝔹) . ⊤))
~~~

**回译**　所构造的两种解释具有相同的自然先因。至少一种容许自由，两种合看不能保证自由。只保留满足普遍法则的解释以后，可以保证自由。

**范围**　两种解释来自特定构造，模型没有穷尽对同一行动的解释。

[Lean · sameHistory](PhilosophyLean/KantCritiques.lean#L1698)

## Kant · Critique of the Power of Judgment

### C10

[§§55–57, pp. 228–234, especially pp. 231–234](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

The antinomy arises because a judgment of taste solicits agreement even though a proof cannot compel assent. The difference between contesting a judgment and settling it by proof motivates the two uses of concept in §57.

~~~text
∀(X, A, C : 𝒰) (t : Taste(A, X, C)) (a : A) (x : X) . Common(t) ⟶ Pure(t, a, x) ⟶ (actual(t, a, x, false) ⟶ Accounted(t, a, x)) ⟶ (∀(G : 𝒰) (grounds, determinate : G → Prop) . (Exemplary(t, x) ⟶ (∃(g : G) . grounds(g))) ⟶ (∀(g : G) . grounds(g) ⟶ determinate(g) ⟶ concept(t, a, x)) ⟶ (∃(g : G) . grounds(g) ∧ ¬determinate(g)) ∧ ¬(∃(g : G) . grounds(g) ∧ determinate(g)))
~~~

**回译**　给定共同的评判条件、一次纯粹鉴赏及无利害快感的说明。若要求普遍赞同需要某个根据，而任何确定的根据都会使本案由概念决定，则存在不确定的根据，且没有确定的根据。

**范围**　从纯粹性到应赞同已经用到快感说明。此处尚未断定该根据永远无法规定。

[Lean · antinomyOfTaste](PhilosophyLean/KantCritiques.lean#L1196) · [dispute](Passages.lean#L42)

### C11

[§57, pp. 232–234, why an obscure concept of perfection will not suffice](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

Kant considers whether an obscure concept of perfection could ground taste. Such a concept would still be determinable in principle. The proposed route to clarification below spells out a consequence required of that rival account.

~~~text
∀(G, X, A, C, W : 𝒰) (t : Taste(A, X, C)) (a : A) (x : X) . Common(t) ⟶ Pure(t, a, x) ⟶ (actual(t, a, x, false) ⟶ Accounted(t, a, x)) ⟶ (∀(grounds, canSpecify : G → Prop) (clarifies : G → W → Prop) . (Exemplary(t, x) ⟶ (∃(g : G) . grounds(g))) ⟶ (∀(g : G) . canSpecify(g) ⟶ (∃(w : W) . clarifies(g, w))) ⟶ (∀(g : G) (w : W) . grounds(g) ⟶ clarifies(g, w) ⟶ concept(t, a, x)) ⟶ (∃(g : G) . grounds(g) ∧ ¬canSpecify(g)) ∧ ¬(∃(g : G) (w : W) . grounds(g) ∧ clarifies(g, w)))
~~~

**回译**　沿用共同条件、纯粹性和快感说明。若普遍赞同要有根据、凡可规定者都可在某情形中得到澄清、澄清任何根据就会使本案由概念决定，则至少一个根据无法规定，且没有任何根据得到澄清。

**范围**　结论依赖两个关于澄清的前提。仅仅尚未说清楚，不足以推出原则上不可规定。

[Lean · indeterminable](PhilosophyLean/KantCritiques.lean#L9247) · [dispute](Passages.lean#L42)

### C12

[§57, pp. 233–236, resolving the conflict and identifying its ground](<https://www.deutschestextarchiv.de/kant_urtheilskraft_1790>)

Kant can dissolve the contradiction by allowing an indeterminate ground. His suggestion of a supersensible substrate has a further interpretive role. A consistency argument on its own does not select the referent of that suggestion.

~~~text
∃(grounds : 𝔹 → Option(𝔹) → Prop) (canSpecify : Option(𝔹) → Prop) . (∀(w : 𝔹) . (∃(g : Option(𝔹)) . grounds(w, g)) ∧ ¬(∃(g : Option(𝔹)) . grounds(w, g) ∧ canSpecify(g))) ∧ (∃(g : Option(𝔹)) . canSpecify(g)) ∧ ¬(∃(g : Option(𝔹)) . ∀(w : 𝔹) . grounds(w, g))
~~~

**回译**　有一种安排使两个场合各有根据、各自的根据都不可规定。同时有可规定的候选项，却没有一项在两个场合都充当根据。

**范围**　此例检验各有根据能否推出共享同一根据。它没有确定康德所指的超感性基底。

[Lean · resolutionWithoutIdentification](PhilosophyLean/KantCritiques.lean#L9273) · [dispute](Passages.lean#L42)

## Hegel · Phenomenology of Spirit

### C13

[IV.A, GW 9, 109–114](<https://hegel.idealismedition.com/text.html?work=gw-9>)

Each consciousness sees the other acting as it acts and does what it demands of the other. Restricting a relation to its symmetric part preserves directed acts. The recognition of the other as recognising still requires an account of what each sees.

~~~text
∀(A : 𝒰) (r, d : A → A → Prop) . (∀(a, b : A) . d(a, b) ⟶ r(a, b)) ⟶ (∀(a, b : A) . d(a, b) ⟶ d(b, a)) ⟶ (∀(a, b : A) . d(a, b) ⟶ Mutual(r, a, b))
~~~

**回译**　任取一种只包含实际发生的承认行动且具有对称性的关系，它的每一对成员都在原来的行动关系中相互承认。

**范围**　对称性在候选关系上给定。双方怎样在自己的行动中理解对方，超出了这个包含关系。

[Lean · mutual_maximal](PhilosophyLean/HegelSpiritRight.lean#L260) · [responseAtIssue](RevisitHegel.lean#L26)

### C14

[IV.A, GW 9, 110–114](<https://hegel.idealismedition.com/text.html?work=gw-9>)

At GW 9, 112–114 the positions come apart. What the lord requires from the other and what he does himself are different. Removing the order of the names erases who meets a demand in this particular representation.

~~~text
∀(A : 𝒰) (r : A → A → Prop) (a, b : A) . r(a, b) ⟶ ¬r(b, a) ⟶ ¬Mutual(r, a, b) ∧ ¬Expresses(UnorderedView, λ(q : A × A) . r(π₁(q), π₂(q)))
~~~

**回译**　若甲承认乙且乙不承认甲，则二人没有相互承认。只保留无序人对的记录也无法表达原来有方向的承认关系。

**范围**　丢失方向是改动记录造成的，主奴双方如何形成不平等关系还需原文的过程说明。

[Lean · one_sided](PhilosophyLean/HegelSpiritRight.lean#L268) · [responseAtIssue](RevisitHegel.lean#L26)

### C15

[IV.A, GW 9, 112](<https://hegel.idealismedition.com/text.html?work=gw-9>)

Each risks life to demonstrate independence from it. Death removes the living consciousness from which acknowledgment was sought. Requiring a surviving participant on both sides expresses why the test defeats its own purpose.

~~~text
∀(A : 𝒰) (alive : A → Prop) (r : A → A → Prop) . (∀(a, b : A) . r(a, b) ⟶ alive(a)) ⟶ (∀(a, b : A) . ¬alive(b) ⟶ ¬Mutual(r, a, b))
~~~

**回译**　假定每个承认行动的发出者活着。乙若已经死亡，任何甲都不能在此时与乙相互承认。

**范围**　此时不能继续承认，仍容许过去发生过承认。把生命置于危险的理由不在断言中。

[Lean · death_breaks_recognition](PhilosophyLean/HegelSpiritRight.lean#L275) · [pastAndPresent](RevisitHegel.lean#L39)

## Hegel · Encyclopedia of the Philosophical Sciences

### C16

[§§574–577, the three middle terms](<https://hegel.idealismedition.com/text.html?work=gw-20>)

Hegel presents the syllogisms successively. What serves as middle changes from nature to spirit to the self-knowing idea. Cycling labels only recovers all three presentations when a rule connecting the distinct mediations has been supplied.

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . ThreeInferences(f, g, h) ↔ Returns(f, g, h) ∧ Onto(f) ∧ Onto(g)
~~~

**回译**　在三个依次相接的映射里，从任一处出发都逐项回到起点，等价于从第一处出发能逐项返回且前两个映射各自覆盖其目标域。

**范围**　把三次推论看成同一组映射轮换，另加逐项复原，才有这个判准。

[Lean · circleCriterion](PhilosophyLean/HegelLogicSystem.lean#L1251) · [severalPresentations](RevisitHegel.lean#L59)

### C17

[§§15, 189, 574–577, testing the circle](<https://hegel.idealismedition.com/text.html?work=gw-20>)

In §15 each part is itself a whole, developing further and breaking its own limits. A return to the first term can miss that development. The finite circuit tests a reading of return as traversal.

~~~text
∃(f : 𝟙 → 𝔹) (g : 𝔹 → 𝟙) (h : 𝟙 → 𝟙) . Returns(f, g, h) ∧ ¬ThreeInferences(f, g, h)
~~~

**回译**　有从单元素域到二元域再经两个单元素域返回的映射。从第一处出发能逐项返回，却不能从三处都这样返回。

**范围**　这是对一次返回的充分性所作的有限试验，原书各中项的作用要另读。

[Lean · oneReturnIsInsufficient](PhilosophyLean/HegelLogicSystem.lean#L1262) · [severalPresentations](RevisitHegel.lean#L59)

### C18

[§§15, 574–577, conditions on the content of the system](<https://hegel.idealismedition.com/text.html?work=gw-20>)

The final syllogism makes the idea itself the middle. A test for preserving individual determinations depends on a prior account of which determinations the development must preserve. No criterion for that selection comes from a cycle of names.

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . ThreeInferences(f, g, h) ⟶ (Onto(f) ∧ (∀(x, y : A) . f(x) = f(y) ⟶ x = y)) ∧ (Onto(g) ∧ (∀(x, y : B) . g(x) = g(y) ⟶ x = y)) ∧ Onto(h) ∧ (∀(x, y : C) . h(x) = h(y) ⟶ x = y)
~~~

**回译**　三个位置各自都能沿同一回路逐项返回时，每一步都覆盖目标域，而且不会合并两个不同的起点。

**范围**　双射是由逐项返回推出的。若同一规定可以有不同呈现，须重新考察返回的含义。

[Lean · allLegsFaithful](PhilosophyLean/HegelLogicSystem.lean#L1270) · [severalPresentations](RevisitHegel.lean#L59)

## Hegel · Elements of the Philosophy of Right

### C19

[§245, first printing, p. 233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

In §245 providing more work would increase the quantity of goods in a society already facing overproduction and insufficient consumption. The calculation assumes how much extra demand accompanies that production. The chapter on civil society supplies no constant rate.

~~~text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(extra, absorbed : ℕ) . output ∸ demand < (output + extra) ∸ (demand + absorbed) ↔ absorbed < extra)
~~~

**回译**　产量起初不低于需求时，剩余产品数量严格增加，当且仅当新增产量超过新增吸收量。

**范围**　减法最低取零。这一比较给出数量条件，增加就业的人同时也是消费者。

[Lean · excess_grows](PhilosophyLean/HegelSpiritRight.lean#L5475) · [workAndConsumption](RevisitHegel.lean#L88)

### C20

[§245, first printing, pp. 232–233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

Maintenance without work would deprive beneficiaries of the mediation of their subsistence by work and its accompanying sense of independence. Counting transfers can assess material provision while leaving this objection intact.

~~~text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(gap, absorbed, cap : ℕ) . (∃(gift, earned : ℕ) . Plan(gap, output, demand, absorbed, cap, gift, earned)) ↔ gap ∸ absorbed ≤ cap)
~~~

**回译**　产量起初不低于需求。存在不超过上限的供养和一份劳动收入，足以补足缺口且不增加剩余产品，当且仅当扣除新增吸收量后还剩的缺口不超过供养上限。

**范围**　模型设每单位劳动收入恰好增加一单位产品，尚未表示以自己的活动维生的独立感。

[Lean · relief_condition](PhilosophyLean/HegelSpiritRight.lean#L5486) · [workAtAnyDemand](RevisitHegel.lean#L103)

### C21

[§245 and remark, first printing, p. 233](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf>)

The two expedients in §245 respond to the difficulty within civil society. The following paragraphs turn to markets outside it. Keeping demand fixed for a calculation restricts the scope of the proposed remedy.

~~~text
∀(output, demand, gap : ℕ) . demand ≤ output ⟶ 0 < gap ⟶ ¬(∃(gift, earned : ℕ) . Plan(gap, output, demand, 0, 0, gift, earned)) ∧ (∃(earned : ℕ) . Plan(gap, output, demand, gap, 0, 0, earned))
~~~

**回译**　在产量不低于需求且缺口为正时，若禁止直接供养且没有新增吸收，就无可行方案。新增吸收量恰等于缺口时，存在只靠劳动收入的方案。

**范围**　两组购买量是算例，更一般的需求变化见增补证明。

[Lean · work_alone](PhilosophyLean/HegelSpiritRight.lean#L5499) · [workAtAnyDemand](RevisitHegel.lean#L103)

## Hegel · Science of Logic

### C22

[GW 11, 33, 36–38, the argument from the absolute beginning](<https://hegel.idealismedition.com/text.html?work=gw-11>)

The demand for an immediate beginning excludes determinations that presuppose mediation. The two familiar forms of difference are one account of how mediation could enter. An open family of modes lets the proof display exactly where coverage is needed.

~~~text
∀(F : 𝒰) (p : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ EmptyContent(p)
~~~

**回译**　在给定的规定分析下，若开端没有中介，就不存在属于其内容的规定。

**范围**　分析结构已经要求每种规定引入某种区分，并由区分索取中介。

[Lean · unmediatedBeginning](PhilosophyLean/HegelLogicSystem.lean#L92) · [beginningWithOpenModes](RevisitHegel.lean#L124)

### C23

[GW 11, 33, 43–45, from the absolute beginning to sameness of content](<https://hegel.idealismedition.com/text.html?work=gw-11>)

The descriptions of pure being and pure nothing each withhold determinate content. Agreement on the recorded marks follows. The names still occupy different places in the exposition.

~~~text
∀(F : 𝒰) (being, nothing : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶ EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(nothing, being)
~~~

**回译**　若纯有按给定分析没有中介，纯无又没有任何规定，则两者同具相同内容，且找不到一个纯无具备而纯有缺少的规定。

**范围**　无规定性作为输入出现。这里比较规定，未推出两个名称何以各已过渡到对方。

[Lean · fromOpeningToSameness](PhilosophyLean/HegelLogicSystem.lean#L124) · [forcedDestination](RevisitHegel.lean#L140)

### C24

[GW 11, 44–45, sameness of content and transition](<https://hegel.idealismedition.com/text.html?work=gw-11>)

At GW 11, 44–45 Hegel speaks of each having already passed into the other. He subsequently rejects taking the terms as independently subsisting. The two freely selected relations in C24 test how much follows from a bare list of marks. The proof supplies empty contents. The formula asks only for agreement. The additional example uses a nonempty content, and the later test in RevisitHegel examines a rule required to respect the marks.

~~~text
∃(v : Pole → 𝔹 → Prop) . SameContent(v(being), v(nothing)) ∧ (∃(r, s : Pole → Pole → Prop) . BothWays(r) ∧ ¬BothWays(s))
~~~

**回译**　存在一种赋值，使有和无具有相同内容。另可找到两种关系，一种有两个方向的过渡，另一种不具备这两个方向。

**范围**　公式没有要求关系从内容产生，也没有要求每个内容都空。存在这样的赋值，尚不足以解释黑格尔说的消逝。

[Lean · transitionUnderdetermined](PhilosophyLean/HegelLogicSystem.lean#L153) · [forcedDestination](RevisitHegel.lean#L140) · [twoPositions](RevisitHegel.lean#L159) · [Scope test](TranslationTests.lean#L49)

## Frege · The Foundations of Arithmetic

### C25

[§88, pp. 100–101, especially p. 100 n. ** (Gutenberg n. 103). Compare §§74–78](<https://www.gutenberg.org/ebooks/48312>)

Frege questions the idea that an analytic judgment merely extracts a mark from a subject concept. His geometrical comparison concerns the boundaries drawn by definitions. The footnote also covers disjunction. The test with zero and one uses earlier definitions to illustrate that argument.

~~~text
∀(A, I : 𝒰[u]) (C : Counting(A, A)) (test : I → A → Prop) . (∀(i : I) . test(i, zero(C)) ↔ test(i, one(C))) ⟶ ¬(∃(m : Marks(I)) . ∀(x : A) . satisfies(test, x, m) ↔ (∃(d : A) . Next(C, d, x)))
~~~

**回译**　若每个给定标志对零与一的判定相同，就不能用这些标志构成一个条件，使它恰好识别有前驱的对象。

**范围**　这里只考察 Marks 允许的构成法，不能据此判定所有分析判断的界限。

[Lean · newBoundary](PhilosophyLean/FregeRussellBooks.lean#L4322)

### C26

[§88, p. 100. Modern neighbourhood model of the continuity example](<https://www.gutenberg.org/ebooks/48312>)

Frege names continuity as a case in which the determinations work together. This pair of functions is our example of how assigning the same range can fail to capture the way inputs and outputs covary.

~~~text
(∀(m : Marks(𝔹)) . satisfies(hits, π₁, m) ↔ satisfies(hits, π₂, m)) ∧ atPoint(near, disc, π₁, ⟨false, false⟩) ∧ ¬atPoint(near, disc, π₂, ⟨false, false⟩)
~~~

**回译**　在这个二元坐标例里，每个由取值标志组成的测试对两个投影给出相同结果。第一个投影在指定点连续，第二个却不连续。

**范围**　邻域、点和测试族取自编者的例子。弗雷格用连续性说明定义怎样共同起作用。

[Lean · richerTest](PhilosophyLean/FregeRussellBooks.lean#L11934)

### C27

[§§88–90, pp. 100–103. Modern composition test](<https://www.gutenberg.org/ebooks/48312>)

The point of §88 is that several definitions can jointly yield a consequence one cannot read off a list of marks. We use the dependence of one neighbourhood choice on another to illustrate this. Frege gives no neighbourhood proof of composition in §§88–90.

~~~text
∀(X, Y, Z : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (W : Z → (Z → Prop) → Prop) (f : X → Y) (g : Y → Z) (x : X) . atPoint(U, V, f, x) ⟶ atPoint(V, W, g, f(x)) ⟶ atPoint(U, W, λ(a : X) . g(f(a)), x)
~~~

**回译**　若第一个函数在给定点连续，第二个函数在第一函数给出的像点连续，则它们的复合在原点连续。

**范围**　这里连续指逐个目标邻域找到合适的源邻域。邻域说法属于现代重建。

[Lean · composite](PhilosophyLean/FregeRussellBooks.lean#L11918)

### C28

[§§88, 90, pp. 100–103. Inverse images in the modern reconstruction](<https://www.gutenberg.org/ebooks/48312>)

In our reconstruction of the example in §88 the order of the quantifiers matters. Replacing a neighbourhood contained in an inverse image with the whole inverse image uses upward closure. This is a requirement of the chosen mathematical language.

~~~text
∀(X, Y : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (f : X → Y) (x : X) . (∀(s, t : X → Prop) . U(x, s) ⟶ (∀(a : X) . s(a) ⟶ t(a)) ⟶ U(x, t)) ⟶ (atPoint(U, V, f, x) ↔ (∀(t : Y → Prop) . V(f(x), t) ⟶ U(x, λ(a : X) . t(f(a)))))
~~~

**回译**　若一个点的邻域向扩大后的集合封闭，则函数在该点连续，当且仅当像点的每个邻域取逆像后都是原点的邻域。

**范围**　从含有一个邻域到自身是邻域，需要明列的扩张条件。

[Lean · inverseImage](PhilosophyLean/FregeRussellBooks.lean#L11948)

### C29

[§90, pp. 102–103. Modern test of an omitted closure condition](<https://www.gutenberg.org/ebooks/48312>)

The singleton family tests our abbreviation in case 28. It deliberately lacks upward closure. At §90 Frege is assessing the work still required to show that arithmetic is analytic. The example below concerns only our modern rendering of continuity.

~~~text
∃(U : 𝔹 → (𝔹 → Prop) → Prop) . atPoint(U, disc, id, false) ∧ ¬(∀(t : 𝔹 → Prop) . disc(false, t) ⟶ U(false, λ(a : 𝔹) . t(id(a))))
~~~

**回译**　能给二元域选一个邻域族，使恒等映射在指定点按上述逐个选取的定义连续，但某个目标邻域的逆像不属于这个族。

**范围**　此处有意放松源邻域的公理。反例检验的是省去前提后的写法。

[Lean · expansionLimit](PhilosophyLean/FregeRussellBooks.lean#L11958)

## Russell · Introduction to Mathematical Philosophy

### C30

[Chapter XIV, p. 147, incompatibility](<https://www.gutenberg.org/ebooks/41654>)

Russell chooses incompatibility as one possible primitive after describing truth functions. Reusing one argument gives negation, which in turn makes the other definitions available. He also mentions joint falsehood as an alternative primitive.

~~~text
∀(p, q : Prop) . (incompatible(p, p) ↔ ¬p) ∧ (incompatible(incompatible(p, p), incompatible(q, q)) ↔ p ∨ q) ∧ (incompatible(p, incompatible(q, q)) ↔ p ⟶ q) ∧ (incompatible(incompatible(p, q), incompatible(p, q)) ↔ p ∧ q)
~~~

**回译**　用“不同时为真”表示不相容。一个命题与自身不相容给出否定。两命题各自的否定互不相容给出析取。前件同后件的否定不相容给出蕴涵。两命题不相容这一判断的自否定给出合取。

**范围**　四个等价式使用经典命题逻辑，不能把其中的双重否定消去无条件移往其他逻辑。

[Lean · incompatibilityBasis](PhilosophyLean/FregeRussellBooks.lean#L1080)

### C31

[Chapter XIV, p. 148, principle (4)](<https://www.gutenberg.org/ebooks/41654>)

A written disjunction puts its arguments in an order. Russell needs an explicit permutation to put a conditional in the order required by a later detachment. The fourth principle supplies that permutation inside the expression.

~~~text
∀(p, q, r : Prop) . implies(p ∨ q ∨ r, q ∨ p ∨ r)
~~~

**回译**　对任意三个命题，从第一项或括号内的第二、第三项，能按书中的蕴涵定义得到第二项或括号内的第一、第三项。

**范围**　换位改变的是嵌套次序。它在罗素后续推导中安排下一次代入。

[Lean · fourth](PhilosophyLean/FregeRussellBooks.lean#L12037)

### C32

[Chapter XIV, p. 149, principle (5)](<https://www.gutenberg.org/ebooks/41654>)

The fifth principle permits one disjunct to be held fixed while an implication changes the other. Substituting the negation of the first antecedent prepares the conditional used as a premise on page 149.

~~~text
∀(p, q, r : Prop) . implies(implies(q, r), implies(p ∨ q, p ∨ r))
~~~

**回译**　若第二项蕴涵第三项，那么在二者左边各添同一个析取项后，所得的前一析取式蕴涵后一析取式。整个条件也按书中的蕴涵定义表达。

**范围**　左边添入的命题在两处相同，不能随代入改变。

[Lean · fifth](PhilosophyLean/FregeRussellBooks.lean#L12043)

### C33

[Chapter XIV, pp. 149–150](<https://www.gutenberg.org/ebooks/41654>)

Russell gives this proof to explain two uses of a principle of deduction. The instance of the fifth supplies a substantive premise. The instance of the fourth supplies the implication by which that premise is used.

~~~text
∀(p, q, r : Prop) . implies(implies(p, q), implies(implies(q, r), implies(p, r)))
~~~

**回译**　对任意三个命题，第一项蕴涵第二项这件事，蕴涵了“若第二项蕴涵第三项，则第一项蕴涵第三项”。内外各层都用书中定义的蕴涵。

**范围**　要说明罗素怎样得到这个嵌套命题，须检查推导次序和原则的两次应用。

[Lean · ordered_chain](PhilosophyLean/FregeRussellBooks.lean#L12048)

### C34

[Compare chapter XIV, pp. 149–150](<https://www.gutenberg.org/ebooks/41654>)

Our shorter proof starts with the two implications available separately. Russell is deriving a single nested implication from his stock of principles. Changing the available premises changes what the example teaches about detachment.

~~~text
∀(p, q, r : Prop) . implies(p, q) ⟶ implies(q, r) ⟶ implies(p, r)
~~~

**回译**　分别给出第一项蕴涵第二项、第二项蕴涵第三项的证明，可以推出第一项蕴涵第三项。

**范围**　两个前提通过 Lean 的函数箭头交给证明。这条短证和上一条的起点与任务有别。

[Lean · implicationChain](PhilosophyLean/FregeRussellBooks.lean#L1099)

## Wittgenstein · Tractatus Logico-Philosophicus

### C35

[4.01–4.0141, German PDF 110–111, English PDF 41–42](<https://www.gutenberg.org/ebooks/5740>)

At 4.013–4.0141 the visible differences among signs prompt a question about their shared logical structure. Wittgenstein explains the internal similarity by a general rule of projection. The function here tests one condition on a rule for reading signs.

~~~text
∀(S, A, B : 𝒰) (e : S → A) (m : S → B) . recoverable(e, m) ↔ (∀(s, t : S) . e(s) = e(t) ⟶ m(s) = m(t))
~~~

**回译**　从实际出现的记录能读出指定资料，当且仅当任意两个场合只要记录相同，资料也相同。

**范围**　能选择一个读法不保证它就是音乐家使用的投射规则。原段的读谱与写谱另见增补证明。

[Lean · usableRule](PhilosophyLean/LanguageConstruction.lean#L9598) · [fromGroove](Passages.lean#L66)

### C36

[4.0141, the record, the symphony and the score](<https://www.gutenberg.org/ebooks/5740>)

The musician reads a symphony from a score and a symphony can be derived from the groove. Applying the rule of projection gives notation again. We add a stronger question about retaining every distinction of the two inscriptions under translation.

~~~text
∀(S, A, B, C : 𝒰) (disc : S → A) (score : S → B) (music : S → C) . recoverable(disc, music) ⟶ recoverable(score, music) ⟶ (recoverable(disc, score) ∧ recoverable(score, disc) ↔ (∀(x, y : S) . music(x) = music(y) ⟶ (disc(x) = disc(y) ↔ score(x) = score(y))))
~~~

**回译**　若刻纹和谱面各自足以读出乐曲，它们能相互恢复，当且仅当在演奏同一乐曲的任意两个场合，刻纹相同恰好等价于谱面相同。

**范围**　双向恢复要求保留选定的全部细节。原文说明记号之间如何依规则相通。

[Lean · discAndScore](PhilosophyLean/LanguageConstruction.lean#L9612) · [returnToNotation](Passages.lean#L69)

### C37

[4.0141–4.016, the meaning of recovery](<https://www.gutenberg.org/ebooks/5740>)

The definite article in the German expression for deriving the score again leaves a choice of relevant differences. A transcriber can produce a playable score. Determining which manuscript was used at the recording session requires evidence of its provenance.

~~~text
[disc : 𝔹 × 𝔹 → 𝔹 ≔ λ(p : 𝔹 × 𝔹) . π₁(p)] recoverable(disc, π₁) ∧ recoverable(id, (π₁ : 𝔹 × 𝔹 → 𝔹)) ∧ ¬recoverable(disc, id)
~~~

**回译**　把谱面记作两个二值特征，刻纹只记录第一个。两种记录都能确定第一项，刻纹却不能确定整个有序对。

**范围**　第二项代表编者要保留的写法。按规则写出一份谱与识别原来那一份谱仍有距离。

[Lean · oneWorkTwoSpellings](PhilosophyLean/LanguageConstruction.lean#L9621) · [exactOnProjected](Passages.lean#L75)

### C38

[5–5.122](<https://www.gutenberg.org/ebooks/5740>)

At 5.12 the truth grounds of the premise lie among those of its consequence. At 5.122 the sense of the consequence is contained in that of the premise. Complementing the sets illustrates how these directions can coexist under one interpretation of sense.

~~~text
∀(A : 𝒰) (q, p : Formula(A)) . Consequence(q ∷ [], p) ↔ ContentPart(p, q)
~~~

**回译**　以排除的赋值表示内容时，从单独的 q 能推出 p，当且仅当 p 的内容包含在 q 的内容中。

**范围**　注意内容的方向。换用使命题为真的赋值来写，集合包含关系也要换向。

[Lean · senseInclusion](PhilosophyLean/LanguageConstruction.lean#L125)

### C39

[5.11–5.1241, English PDF 58–59, German PDF 127–128](<https://www.gutenberg.org/ebooks/5740>)

The conjunction at 5.1241 illustrates how a single proposition can affirm both propositions. The qualification concerning sense motivates checking that the proposed conjunction can be true and can be false.

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Bipolar(p) ⟶ ((∃(r : Formula(A)) . Bipolar(r) ∧ Consequence(r ∷ [], p) ∧ Consequence(r ∷ [], q)) ↔ (∃(w : A → 𝔹) . Ground(p, w) ∧ Ground(q, w)))
~~~

**回译**　若 p 既能真又能假，则存在一个既能真又能假且同时推出 p、q 的命题，当且仅当有一个赋值同时使 p 和 q 成立。

**范围**　两极性只要求于 p 和构造出的共同断言。相容性由一个共同的真值见证表达。

[Lean · commonAssertion](PhilosophyLean/LanguageConstruction.lean#L1954)

## Carnap · The Logical Structure of the World

### C40

[§181, printed p. 257, the apples](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

Carnap asks how arithmetic can enter a domain both parties initially recognise through empirical examples. A conflict with the three reports makes the arithmetical statement relevant. The criterion admits a question to the field of knowledge before its truth has been decided.

~~~text
Reports(3, 2, 4) ∧ ¬(∃(x, y, z : ℕ) . Reports(x, y, z) ∧ z = x + y)
~~~

**回译**　三条报告分别给出三个、两个和合计四个。满足这三条报告的数值存在，但不存在既满足它们又使总数等于前两数之和的取值。

**范围**　报告可进入讨论，还须说明两批苹果如何计数。加法条件是这项冲突的关键。

[Lean · apple_rule](PhilosophyLean/LanguageConstruction.lean#L9156) · [appleAdmission](Passages.lean#L92)

### C41

[§181, printed p. 257, the apples](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

We vary the convention used to count the apples. Counting one apple in both stocks changes which reports conflict. This is a qualification of our use of the example. Carnap uses the original count to illustrate negative dependence.

~~~text
∀(shared : ℕ) . shared ≤ 2 ⟶ (3 + 2 = 4 + shared ↔ shared = 1) ∧ ((3 + 2) ∸ shared = 5 ↔ shared = 0)
~~~

**回译**　若两批苹果重合数不超过二，则三加二等于四加重合数，恰在重合一个时成立。去重后共五个，恰在没有重合时成立。

**范围**　改变重合约定可以解释计数差异。这里没有改动加法本身。

[Lean · apples](PhilosophyLean/LanguageConstruction.lean#L10027) · [appleAdmission](Passages.lean#L92)

### C42

[§181, printed pp. 256–258](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

Carnap proposes extending a shared starting field by both confirmation and contradiction, then repeating the procedure. Taking the least closed field spells out this iteration. A sentence can belong to it even when its negation is true.

~~~text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (C : A → Prop) . (∀(p : A) . seed(p) ⟶ C(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ (∀(q : A) . P(q) ⟶ C(q)) ⟶ C(p)) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ C(p))
~~~

**回译**　一个范围若包含初始材料，又接纳每个由其中一组材料经给定规则引出的判断，它就包含依这些起点和规则形成的领域中的每一项。

**范围**　最小性只处理给定规则。什么联系算确认或反驳仍需解释。

[Lean · minimal](PhilosophyLean/LanguageConstruction.lean#L9131) · [extendByConflict](Passages.lean#L106)

### C43

[§181, printed pp. 256–257, revelation](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

At §181 faith in a report can occasion further inquiry. To assess it one has to identify the claim that can be formulated and examined. An attitude of faith can remain an object of psychological study independently of that claim.

~~~text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (p : A) . R(seed, p) ⟶ InField(seed, R, p)
~~~

**回译**　若一个判断能由初始材料整体按规则直接引出，它属于生成的领域。

**范围**　进入讨论范围并不保证判断为真，也不保证报告可靠。

[Lean · contact](PhilosophyLean/LanguageConstruction.lean#L9149) · [extendByConflict](Passages.lean#L106)

### C44

[§§181–183, printed pp. 256–260, especially pp. 257–258](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf>)

Carnap asks whether an inexpressible intuition can answer a scientific question. He also expressly leaves its value in life open. The isolated class in the proof represents a stronger assumption about every route of dependence through expressible contents.

~~~text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (I : A → Prop) . (∀(p : A) . seed(p) ⟶ ¬I(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ I(p) ⟶ (∃(q : A) . P(q) ∧ I(q))) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ ¬I(p))
~~~

**回译**　若起点里没有某类判断，且每次按规则引入这一类判断时都得先用到同类判断，那么生成的领域里始终没有这一类判断。

**范围**　若要把结论用于不可说的体验，必须另证这两项前提。

[Lean · island](PhilosophyLean/LanguageConstruction.lean#L9140) · [extendByConflict](Passages.lean#L106)

## MacFarlane · Assessment Sensitivity: Relative Truth and Its Applications

### C45

[§1.4, pp. 21–23](<https://www.johnmacfarlane.net/reltruth.pdf>)

MacFarlane keeps the flavour at the time of tasting fixed and allows the speaker’s tastes to change. A later retraction addresses the earlier assertion. This explains why the taste parameter at assessment cannot be replaced by the food’s present flavour. The fish sticks example is on pp. 13–14. Holding the flavour constant makes the change in the speaker’s assessment explicit.

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(p : Claim(C)) . tracksAssertion(p, likes) ⟶ tracksRetraction(p, likes) ⟶ ¬fixedExtension(p))
~~~

**回译**　有喜欢和不喜欢两种场合时，任何在当场符合断言条件并在后来不再喜欢时符合撤回条件的判断，都无法在固定使用场合后对所有评估保持同一真值。

**范围**　只固定某次使用。这里把撤回条件限于当初成立而重评时不再喜欢的场合。

[Lean · extension_obstruction](PhilosophyLean/Assessment.lean#L29) · [withdrawEarlier](Passages.lean#L163)

### C46

[§1.4, pp. 21–23](<https://www.johnmacfarlane.net/reltruth.pdf>)

The five desiderata in §1.4 include disagreement, the expression of an attitude and generality. The calculation compares specific assignments of an extension for assertion and retraction. Success on those two tests does not settle the other three.

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(constant : Prop) . ¬tracksAssertion(λ(x, x′ : C) . constant, likes)) ∧ (tracksAssertion(personal(likes), likes) ∧ ¬tracksRetraction(personal(likes), likes)) ∧ tracksAssertion(assessed(likes), likes) ∧ tracksRetraction(assessed(likes), likes) ∧ (∀(u : C) . assessed(likes, u, u) ⟶ likes(u)) ∧ (∀(u, v, a : C) . ¬(assessed(likes, u, a) ∧ ¬assessed(likes, v, a)))
~~~

**回译**　有喜欢和不喜欢的场合时，常值方案不能符合断言条件。随使用者口味的方案符合断言条件却不符合撤回条件。随评估者口味的方案满足两条件，当场成立可推出喜欢，同一评估下也不能一真一假。

**范围**　书中还讨论一般性、态度表达和分歧。这几项检验只及模型列出的条件。

[Lean · taste_comparison](PhilosophyLean/Assessment.lean#L39)

### C47

[§1.4, pp. 21–23](<https://www.johnmacfarlane.net/reltruth.pdf>)

At the time of use the two taste parameters can coincide. We extend the resulting agreement through a fragment of the language. To see the reason for introducing assessment, return to the same assertion after the speaker’s tastes have changed.

~~~text
∀(C : 𝒰) (likes : C → Prop) (rest : ℕ → Claim(C)) (q : TasteForm) (u : C) . interpret(personal(likes), rest, q, u, u) ↔ interpret(assessed(likes), rest, q, u, u)
~~~

**回译**　对该片段的任意公式和任意其余原子解释，只要使用语境和评估语境相同，按使用者口味与按评估者口味得到的判断等价。

**范围**　结论限于规定的语法片段和重合的语境。对先前断言的重评需让两个位置分开。

[Lean · diagonal_fragment](PhilosophyLean/Assessment.lean#L66)

## Brandom · From Empiricism to Expressivism: Brandom Reads Sellars

### C48

[Chapter 7, pp. 243–244, 264 n. 39 and 269](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

Brandom treats the relevant respects of functional similarity as a parameter of dot quotation. The displayed token illustrates a role governed by norms. We enlarge the range of languages to see whether a proposed specification of that role survives the change.

~~~text
∀(W, T, R : 𝒰) (A, B : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop) . (∀(v : W) . A(w, v) ⟶ B(w, v)) ⟶ distributed(virtualAt(A, actual, w), role, s, cat) ⟶ (distributed(virtualAt(B, actual, w), role, s, cat) ↔ (∀(v : W) . B(w, v) ⟶ (∀(t : T) . actual(v, t) ⟶ role(t) = role(s) ⟶ cat(t))))
~~~

**回译**　原可及范围中已有同职实例并且全都符合指定类别。扩大可及范围后，该分类仍成立，恰在扩大后各段历史里每个实际出现的同职实例都符合该类别时。

**范围**　存在见证由原范围带入。要检验何谓同职，先须说明与这次分类有关的用途。

[Lean · extend](PhilosophyLean/Brandom.lean#L3010) · [exchangeIllustration](Passages.lean#L123)

### C49

[Chapter 7, pp. 243–244 and 269, read alongside chapter 5](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

The challenge on page 269 concerns a world without discursive beings. Quantifying over histories in which an expression occurs is one interpretation of the modal force of the reply. A universal conditional can hold in an empty history without explaining its truth there.

~~~text
∀(W, T, R : 𝒰) (A : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop) . distributed(virtualAt(A, actual, w), role, s, cat) ⟶ ((∀(B : W → W → Prop) . (∀(v : W) . A(w, v) ⟶ B(w, v)) ⟶ distributed(virtualAt(B, actual, w), role, s, cat)) ↔ (∀(t : T) . (∃(v : W) . actual(v, t)) ⟶ role(t) = role(s) ⟶ cat(t)))
~~~

**回译**　假定原分类已经成立。对可及范围作任何扩大都能维持它，恰在每一个曾在任一候选历史中出现的同职实例都符合所要求的类别时。

**范围**　量化的是模型允许的全部历史，不能由当前样本独自决定其范围。

[Lean · stable](PhilosophyLean/Brandom.lean#L3023) · [exchangeIllustration](Passages.lean#L123)

### C50

[Ch. 7, pp. 236–241 and 243–244, author’s first proofs](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf>)

The early objections ask how the paraphrase travels between languages and how it can hold without actual speakers. On page 243 Brandom returns to the role of the illustrating expression. The example below tests a proposed respect of similarity that ignores a relevant difference in use.

~~~text
∃(actual : Option(𝔹) → 𝔹 → Prop) (A, B : Option(𝔹) → Option(𝔹) → Prop) . (∀(t : 𝔹) . ¬actual(none, t)) ∧ (∀(v : Option(𝔹)) . A(none, v) ⟶ B(none, v)) ∧ distributed(virtualAt(A, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧ ¬distributed(virtualAt(B, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧ distributed(virtualAt(B, actual, none), id, true, λ(t : 𝔹) . t = true)
~~~

**回译**　有一个当地没有表达式的场合。按粗略角色分类时，从较小的可及范围扩大后，原来成立的分类会失败。改用区分两个词型的角色后，扩大范围内的分类又成立。

**范围**　这是一个存在例。跨历史借用例词和在当地承诺它存在需要分开论证。

[Lean · widening](PhilosophyLean/Brandom.lean#L3036) · [exchangeIllustration](Passages.lean#L123)

## Velleman · Foundations for Moral Relativism

### C51

[Chapter 2, printed pp. 18–21, reconstructing a disposition](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

Velleman follows a player from a need to be intelligible to others to conduct suited to the avatar and eventually to traits the player avows. His analogy is someone growing into a suit. We ask an additional evidential question about dating the change from reports.

~~~text
∀(obs : ℕ → Prop) . (∀(d, e : ℕ → 𝔹) . sameReport(obs, d, e) ⟶ developed(d) ⟶ developed(e)) ↔ (∀(n : ℕ) . obs(n))
~~~

**回译**　对任意观察时点集合，要让所有在观察点报告相同的历程都对性情是否从无到有给出相同答案，恰好需要观察每个时点。

**范围**　模型允许任意短暂变化。玩家当下自述是否表达真实感受，属于另一问题。

[Lean · allSamples](PhilosophyLean/RelativityBooks.lean#L6415) · [indexAvowal](Passages.lean#L145)

### C52

[II, printed pp. 20–21, read with pp. 11 and 15](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

On page 21 the first-person avowal bears on whose thoughts and feelings animate a fictional body. The time at which shyness arose is our further question. The model stipulates that later reports track the trait reliably.

~~~text
∃(d, e : ℕ → 𝔹) . persists(d) ∧ persists(e) ∧ sameReport(λ(n : ℕ) . 0 < n, d, e) ∧ developed(d) ∧ ¬developed(e)
~~~

**回译**　存在两条性情一旦出现便持续的历程。在零时刻以后的每次观察上两者报告都相同，却只有前一条发生了从无到有的变化。

**范围**　缺少初始资料就分不清后来养成和本来已有。持续性在这个构造中由两条历程同时满足。

[Lean · stableHistories](PhilosophyLean/RelativityBooks.lean#L6444) · [indexAvowal](Passages.lean#L145)

### C53

[Chapter 2, printed p. 21, completing the evidence](<https://www.openbookpublishers.com/books/10.11647/obp.0086>)

The endpoint test adds a persistence assumption to our account of observation. It can identify a change during an interval under that assumption. Explaining why living through an avatar might bring about the change requires the earlier argument about intelligibility.

~~~text
∀(d : ℕ → 𝔹) . persists(d) ⟶ (∀(n : ℕ) . d(0) = false ∧ (∃(k : ℕ) . k ≤ n ∧ d(k + 1) = true) ↔ d(0) = false ∧ d(n + 1) = true)
~~~

**回译**　若性情一经出现便持续，从初始时刻缺少该性情到截止时刻以前或当时出现过它，等价于初始时刻没有而截止时刻有它。截止时刻取任意正整数。

**范围**　这里证明持续性足以支持端点比较。性情产生的原因仍待说明。

[Lean · withinInterval](PhilosophyLean/RelativityBooks.lean#L6453) · [indexAvowal](Passages.lean#L145)

## Weatherson · Knowledge: A Human Interest Story

### C54

[§9.6, printed pp. 235–237](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

In §9.6 the same observations are available twice. The second step treats a four-mile conclusion as though it supplied evidence to four miles. The intended final conclusion concerns the fifth mile, labelled B in the example.

~~~text
∀(d, m : ℕ) . 0 < m ⟶ suggests(m, d, d + m) ∧ suggests(m, max(d, d), d + m) ∧ suggests(m, max(d + m, d), (d + m) + m) ∧ ¬suggests(m, max(d, d), (d + m) + m)
~~~

**回译**　对任意正的单步余量，原观察可外推一步。重复原观察不改变这一步。把推得的范围连同原观察当作新依据才能在此规则下再走一步，原观察本身不能直接走两步。

**范围**　半径按自然数计，合并同心且无缺口的范围取较大者。这个处理保留了例子的推理次序。

[Lean · marginBreaksCut](PhilosophyLean/RelativityBooks.lean#L1191)

### C55

[§9.6, the limit of the margin model](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

The fixed allowance is an idealisation of a short inductive step in a space of similarities. We vary this allowance to locate the failure of Cut in that model. Weatherson needs the possibility of a gap between short and long steps.

~~~text
∀(m : ℕ) . CutFor(suggests(m)) ↔ m = 0
~~~

**回译**　在固定的自然数余量模型中，任意一次中间推断都可从后续推论中消去，当且仅当余量为零。

**范围**　这条等价取决于固定余量及合并规则，不能据此断定所有归纳推理的性质。

[Lean · cutBoundary](PhilosophyLean/RelativityBooks.lean#L1208)

### C56

[§§9.6–9.7, printed pp. 237–239](<https://www.openbookpublishers.com/books/10.11647/obp.0425>)

Weatherson questions whether everything known can do the work of evidence. In §9.7 the example of a forgotten ground complicates equating basic knowledge with knowledge never acquired by inference. This proof addresses the reuse of one freshly inferred conclusion. In Bird’s case the inquirer remembers B after forgetting A, then learns C. Limiting the grounds for B to A and B yields a stronger result than leaving the possible grounds open.

~~~text
∀(d, m : ℕ) . 0 < m ⟶ (∀(known, evidence : ℕ → Prop) . known(d + m) ⟶ (∀(a, b : ℕ) . evidence(a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b)) ⟶ ¬(∀(a : ℕ) . known(a) ⟶ evidence(a)) ∧ ¬evidence(d + m) ∧ ¬suggests(m, d, (d + m) + m) ∧ suggests(m, d + m, (d + m) + m))
~~~

**回译**　若单步余量为正，且已知道一步外推的结论，又规定任何证据支持的外推均能由原观察支持，则这一已知结论不属于证据。它本身能再支持一步，原观察却不能，所以并非所有已知项都属于证据。

**范围**　把刚推得的判断再用作根据与多年后忘掉最初根据的情形不同。后一种情形见增补证明。

[Lean · inferredNotBasic](PhilosophyLean/RelativityBooks.lean#L1672) · [rememberedConclusion](Passages.lean#L188) · [openGrounds](Passages.lean#L203)
