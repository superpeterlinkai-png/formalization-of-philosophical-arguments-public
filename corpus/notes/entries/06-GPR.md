# 黑格尔《法哲学原理》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/06-GPR.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 生活形态成熟之后的哲学把握

[《法哲学原理》序，初印本 XXIII–XXIV 页，参 §32](<https://www.hegel-system.de/de/werke/07/07-01.htm#A24>)

> die Eule der Minerva

黑格尔以密涅瓦的猫头鹰到黄昏才起飞比喻哲学的到来。现实的形成过程已经完成，思想才把握这个世界。下例把形成与把握的时刻分开，检验它们之间的先后关系。

### 1156

推论　[`later_understanding`](../../PhilosophyLean/HegelSpiritRight.lean#L721)

假定各项不早于形成时才被把握。若把握甲还早于乙形成，则甲先于乙形成，也先于乙被把握。

~~~text
∀(X : 𝒰) (formed, grasped : X → ℕ) . Retrospective(formed, grasped) ⟶ (∀(a, b : X) . grasped(a) < formed(b) ⟶ formed(a) < formed(b) ∧ grasped(a) < grasped(b))
~~~

**范围**　容许形成与把握同时。严格先后来自跨项的不等式，仅从把握的先后还不能恢复形成次序。

## 修院旧日的功用与环境改变后的存续理由

[导论 §§1–3，尤 §3 说明，初印本 8–9 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P3>)

> für Aufrechthaltung der Klöster

开垦荒地、安置人口、传抄和教学是修院曾有的功绩。若把这些功绩当作修院继续存在的根据，黑格尔指出，环境完全改变后，恰可在这些方面得出修院已属多余的结论。

### 1157

推论　[`changed_circumstances`](../../PhilosophyLean/HegelSpiritRight.lean#L1504)

若昔日所做确有一项当时需要，今日这些事却都不再需要它做，则只凭它做过什么，不能总判断有没有需要它的这类根据。

~~~text
∀(X : 𝒰) (served, thenNeeded, nowNeeded : X → Prop) . HistoricalGround(served, thenNeeded) ⟶ (∀(x : X) . served(x) ⟶ ¬nowNeeded(x)) ⟶ ¬Expresses(λ(x : X → Prop) . served, HistoricalGround(served))
~~~

**范围**　随情势变化的是所需事项，过去的功绩固定。别的现存依据并未排除。

## 意志抽去一切规定又给自己确定内容

[§§4–7，尤 §§5、7 说明，初印本 16–20 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P7>)

> die Einheit dieser beiden Momente

从一切规定退回自己的能力，和给自己一个确定内容的活动，在 §7 被要求同在。撤销后能否再由自己设定，使主体名号不变同主体能够支配某项内容有了可查的分别。

### 1158

概念与条件　[`remains_itself`](../../PhilosophyLean/HegelSpiritRight.lean#L736)

把意志现有内容撤掉再给定一项，主体仍同前，内容已异于撤空状态，再撤空则同第一次相同。

~~~text
∀(A, X : 𝒰) (w : Will(A, X)) (x : X) . [u : Will(A, X) ≔ determine(abstractFrom(w), x)] self(u) = self(w) ∧ content(u) ≠ content(abstractFrom(w)) ∧ abstractFrom(u) = abstractFrom(w)
~~~

**范围**　撤销与填入按定义保留主体。还没问是谁有能力设定这一项。

### 1159

概念与条件　[`free_determinations`](../../PhilosophyLean/HegelSpiritRight.lean#L755)

从某人没有特定内容的状态可到达的，恰是主体仍为此人且若有内容便可由他设定的状态。

~~~text
∀(A, X : 𝒰) (canSet : A → X → Prop) (a : A) (u : Will(A, X)) . Develops(Volition(canSet), mk(a, none), u) ↔ self(u) = a ∧ Ownable(canSet, u)
~~~

**范围**　只准撤销和从空位设定，容许零步。何种内容可由本人设定是给定关系。

### 1160

推论　[`empty_freedom`](../../PhilosophyLean/HegelSpiritRight.lean#L1515)

若目标的每一种实现都要有某项确定组织，就无从既实现目标又不容任何组织。

~~~text
∀(X, W : 𝒰) (aim : W → Prop) (organized : W → X → Prop) . (∀(w : W) . aim(w) ⟶ (∃(x : X) . organized(w, x))) ⟶ ¬(∃(w : W) . aim(w) ∧ (∀(x : X) . ¬organized(w, x)))
~~~

**范围**　对应 §5 对空虚自由的批评。要有某种确定组织这一步来自前提，未指定组织形式。

### 1161

概念与条件　[`freely_recovered`](../../PhilosophyLean/HegelSpiritRight.lean#L778)

从原状态和撤空后能到达的范围完全相同，恰好当原有内容若存在就可由自己设定。

~~~text
∀(A, X : 𝒰) (canSet : A → X → Prop) (w : Will(A, X)) . (∀(v : Will(A, X)) . Develops(Volition(canSet), w, v) ↔ Develops(Volition(canSet), abstractFrom(w), v)) ↔ Ownable(canSet, w)
~~~

**范围**　原状态从自身零步可达。撤空后能否取回它，在这里正是检验所在。

### 1162

推论　[`imposed_content`](../../PhilosophyLean/HegelSpiritRight.lean#L788)

若给到一人的内容不能由他自己设定，则撤空后主体仍是他，却不能由撤空状态重新得到原状态。

~~~text
∀(A, X : 𝒰) (canSet : A → X → Prop) (a : A) (x : X) . ¬canSet(a, x) ⟶ ([w : Will(A, X) ≔ mk(a, some(x))] self(abstractFrom(w)) = self(w) ∧ ¬Develops(Volition(canSet), abstractFrom(w), w))
~~~

**范围**　强加以不可自设表示。先受外界影响而后来能够认可的内容未必符合这一限制。

### 1163

推论　[`willing_as_mediation`](../../PhilosophyLean/HegelSpiritRight.lean#L796)

若一项内容可自设，则凡从空位起并随意志活动封闭的每个范围都包含的状态，恰是从已设该项可达者。空位还可到达不同状态，且单看末态判不出含末态在内的整个历程中是否出现过该规定。

~~~text
∀(A, X : 𝒰) (canSet : A → X → Prop) (a : A) (x : X) . canSet(a, x) ⟶ (∀(v : Will(A, X)) . ImpliedByPurpose(Volition(canSet), mk(a, none), v) ↔ Develops(Volition(canSet), mk(a, some(x)), v)) ∧ (∃(v : Will(A, X)) . Develops(Volition(canSet), mk(a, none), v) ∧ v ≠ mk(a, none)) ∧ ¬Expresses(result, Retains(λ(v : Will(A, X)) . v = mk(a, some(x))))
~~~

**范围**　最后量化一般历程记录，包含末态本身，未限制记录全由合法步骤生成。前一项的封闭性也没有预设无限次选择。

**相关校读证明**　[GPR.twoDecisions](../companion/GPR.md#s1)

## 主观目的经由活动和手段取得外在存在

[§§7–9，初印本 19–21 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P8>)

> Das weiter Bestimmte der Besonderung

主观方面的目的有了内容，还须通过活动和手段使客观方面符合目的。若目的有许多项，手段能否接起来尤其重要。

### 1164

推论　[`first_means`](../../PhilosophyLean/HegelSpiritRight.lean#L1539)

若由起点可达终点，则两点相同，或能从起点走一步后再达终点。

~~~text
∀(W : 𝒰) (step : W → W → Prop) (w, v : W) . Develops(step, w, v) ⟶ w = v ∨ (∃(u : W) . step(w, u) ∧ Develops(step, u, v))
~~~

**范围**　第一种情形也容许另有回路。只凭可达还不能断定真的使用过手段。

### 1165

推论　[`assemble`](../../PhilosophyLean/HegelSpiritRight.lean#L1552)

若在每一状态对目标每项都能走一步取得且不丢失目标中已成立的项，则从任一起点可达一个满足任给目标子清单的状态。

~~~text
∀(X, W : 𝒰) (step : W → W → Prop) (holds : W → X → Prop) (goal : List(X)) . (∀(w : W) (x : X) . x ∈ goal ⟶ (∃(v : W) . step(w, v) ∧ holds(v, x) ∧ (∀(y : X) . y ∈ goal ⟶ holds(w, y) ⟶ holds(v, y)))) ⟶ (∀(w : W) (part : List(X)) . (∀(x : X) . x ∈ part ⟶ x ∈ goal) ⟶ (∃(v : W) . Develops(step, w, v) ∧ Meets(holds, part, v)))
~~~

**范围**　清单有限，目标之外能否保存不限。条件足够强，未证明每个可完成的计划都有这种逐项取得法。

### 1166

推论　[`subjective_to_objective`](../../PhilosophyLean/HegelSpiritRight.lean#L1569)

若主体能由未定目的进到自定清单，初始状态尚未满足它，且对他能设的每份清单、任一出发状态、单上任一项目，都可用一步行动取得该项并保留单上已有各项，就能从初始状态实际使用一次手段，再经零步或有限多步行动使原定清单得到满足。

~~~text
∀(A, X, W, M : 𝒰) (canSet : A → List(X) → Prop) (use : A → List(X) → W → M → W → Prop) (holds : W → X → Prop) (a : A) (goal : List(X)) (w : W) . Develops(Volition(canSet), mk(a, none), mk(a, some(goal))) ⟶ ¬Meets(holds, goal, w) ⟶ (∀(g : List(X)) . canSet(a, g) ⟶ (∀(u : W) (x : X) . x ∈ g ⟶ (∃(v : W) . Act(use, a, g, u, v) ∧ holds(v, x) ∧ (∀(y : X) . y ∈ g ⟶ holds(u, y) ⟶ holds(v, y))))) ⟶ Executable(use, holds, a, goal, w)
~~~

**范围**　首次使用手段单列。初态有所欠排除了以零步冒作执行。可实行性所需的外部能力已明定。

### 1167

反例　[`separate_means_fail`](../../PhilosophyLean/HegelSpiritRight.lean#L1591)

两灯全亮可以是可设目标，也有全亮的状态。任意时候每盏灯各能点亮，从全暗起仍可能不能使两灯同亮。

~~~text
[g : List(𝔹) ≔ true ∷ false ∷ []] [w : 𝔹 × 𝔹 ≔ ⟨false, false⟩] Develops(Volition(λ(x : 𝟙) (x′ : List(𝔹)) . ⊤), mk(⋆, none), mk(⋆, some(g))) ∧ Meets(lit, g, ⟨true, true⟩) ∧ (∀(u : 𝔹 × 𝔹) (x : 𝔹) . ∃(v : 𝔹 × 𝔹) . Act(switchLamp, ⋆, g, u, v) ∧ lit(v, x)) ∧ ¬Executable(switchLamp, lit, ⋆, g, w)
~~~

**范围**　每次开关使一亮一灭。状态存在与可由这些手段达到是两项条件。

## 决断和任意选择

[§§10–16，另参 §§21、27，初印本 21–26 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P15>)

> Die Freiheit des Willens ist nach dieser Bestimmung Willkür

意志作出决断成为这一个意志。备选内容仍可能由既有冲动提供。考察增添备选、改换决断以及追问内容的由来，会看见各自不同的要求。

### 1168

概念与条件　[`one_offer_suffices`](../../PhilosophyLean/HegelSpiritRight.lean#L2119)

把各期备选合在一起后能从空位决定这一项，恰好当有一期单凭那期备选就能决定它。

~~~text
∀(A, X : 𝒰) (offer : ℕ → A → X → Prop) (a : A) (x : X) . Develops(Volition(Pool(offer)), mk(a, none), mk(a, some(x))) ↔ (∃(n : ℕ) . Develops(Volition(offer(n)), mk(a, none), mk(a, some(x))))
~~~

**范围**　允许先撤去别项。若决定本身要靠几期活动逐渐形成，这个规则便不适用。

### 1169

反例　[`unbounded_replacement`](../../PhilosophyLean/HegelSpiritRight.lean#L2140)

每期旧选项都保留且再添一项。新项前期从空位不可达，后期从任一状态都可达。即使汇集全部时期，仍不能从空位决定以自身为目的的另一个值。

~~~text
(∀(n : ℕ) . (∀(x : End) . More(n, ⋆, x) ⟶ More(n + 1, ⋆, x)) ∧ ¬Develops(Volition(More(n)), mk(⋆, none), mk(⋆, some(offered(n + 1)))) ∧ (∀(w : Will(𝟙, End)) . Develops(Volition(More(n + 1)), w, mk(⋆, some(offered(n + 1)))))) ∧ ¬Develops(Volition(Pool(More)), mk(⋆, none), mk(⋆, some(selfAim)))
~~~

**范围**　最后一项另设了不同的构造，故不会随编号增多而自动出现。没有从对象数目证明自由的有无。

### 1170

推论　[`origin_not_read_off_choice`](../../PhilosophyLean/HegelSpiritRight.lean#L2166)

若某人可选一项，则在该选择表中他能达到相应决断。仅凭同一份可选范围却不能判断在变动的自设关系下他能否自行达到这一项。

~~~text
∀(A, X : 𝒰) (menu : A → X → Prop) (a : A) (x : X) . menu(a, x) ⟶ Reach(menu, a, mk(a, some(x))) ∧ ¬Expresses(λ(x′ : A → X → Prop) . Reach(menu, a), λ(own : A → X → Prop) . Develops(Volition(own), mk(a, none), mk(a, some(x))))
~~~

**范围**　菜单和自设关系可独立变化。若两者由制度或主体形成史联结，须进一步写出关联。

### 1171

推论　[`arbitrary_choice_limit`](../../PhilosophyLean/HegelSpiritRight.lean#L821)

若自由这一内容根本不在所给选项里，选择任一已给项都不能与设定自由得到同一意志状态。

~~~text
∀(A, X : 𝒰) (given : X → Prop) (freedom : X) . ¬given(freedom) ⟶ (∀(w : Will(A, X)) . ¬(∃(x : X) . given(x) ∧ determine(w, x) = determine(w, freedom)))
~~~

**范围**　以不同内容产生不同记录作约束。“自由”在此是内容域的一项，并未说明自由意志何以意欲自身。

## 反思给冲动排次序

[§§17–20，初印本 26–28 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P17>)

> Dialektik der Triebe und Neigungen

满足一种冲动会以牺牲别种为代价。计算可以把二者都计入，可是由什么规定各自分量。这里把这种选择移到评定办法本身。

### 1172

推论　[`rival_measures`](../../PhilosophyLean/HegelSpiritRight.lean#L2187)

若两项冲动各有许可的满足者而无共同满足者，则给前者较大权重时前者的满足者最优，倒换权重后后者的满足者最优，没有两表共同最优者。

~~~text
∀(X : 𝒰) (p, q : X → 𝔹) (allowed : X → Prop) (x, y : X) . allowed(x) ⟶ allowed(y) ⟶ p(x) = true ⟶ q(y) = true ⟶ (∀(z : X) . allowed(z) ⟶ p(z) = true ⟶ q(z) = false) ⟶ Best(allowed, Score(p, q), x) ∧ Best(allowed, Score(q, p), y) ∧ ¬(∃(z : X) . Best(allowed, Score(p, q), z) ∧ Best(allowed, Score(q, p), z))
~~~

**范围**　每项满足取两值，权重为二和一。没有将冲动的净化或普遍化定义成最大化。

## 把意志自身的规定作为目的

[§§21–29，尤 §§25–29，初印本 28–35 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P27>)

> Die absolute Bestimmung

意志以自由为目的时，主观性和客观性的关系不只及一个选定对象。试要求现实状态支持这个主体按原则能给自己的各项规定，查实现的条件。

### 1173

反例　[`execution_varies`](../../PhilosophyLean/HegelSpiritRight.lean#L2218)

同一位主体能设两灯同亮的目标。若手段可一同点亮就能从全暗执行，若只能一亮一灭则不能。

~~~text
[g : List(𝔹) ≔ true ∷ false ∷ []] [w : 𝔹 × 𝔹 ≔ ⟨false, false⟩] Develops(Volition(λ(x : 𝟙) (x′ : List(𝔹)) . ⊤), mk(⋆, none), mk(⋆, some(g))) ∧ Executable(Both, lit, ⋆, g, w) ∧ ¬Executable(switchLamp, lit, ⋆, g, w)
~~~

**范围**　差别全在外部可用的操作。主观目标可设的条件在两边相同。

### 1174

推论　[`preserve_self_determination`](../../PhilosophyLean/HegelSpiritRight.lean#L2231)

若主体按原则能定的内容恰由有限清单列尽，且可逐项取得相应能力并保留已具的各项，则由任一处可达一处，凡按原则能作的意志规定在此都有能力做到。

~~~text
∀(A, X, W : 𝒰) (a : A) (principle : A → X → Prop) (can : W → A → X → Prop) (step : W → W → Prop) (g : List(X)) . (∀(x : X) . principle(a, x) ↔ x ∈ g) ⟶ (∀(w : W) (x : X) . x ∈ g ⟶ (∃(v : W) . step(w, v) ∧ can(v, a, x) ∧ (∀(y : X) . y ∈ g ⟶ can(w, a, y) ⟶ can(v, a, y)))) ⟶ (∀(w : W) . ∃(v : W) . Develops(step, w, v) ∧ (∀(u : Will(A, X)) . Reach(principle, a, u) ⟶ Reach(can(v), a, u)))
~~~

**范围**　只要求实现能力包含原则所许，没有排除额外能力。还未说明何种原则就是法。

## 概念次序和形成次序

[§§32–33，初印本 37–40 页，参序言](<https://www.hegel-system.de/de/werke/07/07-01.htm#P32>)

> Die Bestimmungen in der Entwicklung des Begriffs

说明法的概念发展怎样同现实形态相联时，黑格尔也提醒一项规定在科学中所居的位置和它在时间中的出现。用序言的最低时间条件再试一次。

### 1175

反例　[`formation_order`](../../PhilosophyLean/HegelSpiritRight.lean#L2252)

可以每项都在形成时或以后才被把握，甲先被把握，乙却先形成，且甲的把握没有早到乙形成之前。

~~~text
∃(formed, grasped : 𝔹 → ℕ) . Retrospective(formed, grasped) ∧ grasped(false) < grasped(true) ∧ formed(true) < formed(false) ∧ ¬(grasped(false) < formed(true))
~~~

**范围**　把握时刻还不能直接充当科学中的概念次序。此例只表明回顾性约束不足以定形成先后。

## 形式的人格与尊重别人的命令

[第一篇，抽象法 §§34–38，初印本 41–43 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P36>)

> Die Persönlichkeit enthält überhaupt die Rechtsfähigkeit

撇开特殊目的，意志作为人格是法权能力的根据。§36 要求人格也尊重他人为人格。下例给出一条人人同用却各自只保护自己的规则，检验它同这项命令的距离。

### 1176

概念与条件　[`remove_particular_purposes`](../../PhilosophyLean/HegelSpiritRight.lean#L2276)

一种判断在彼此可达的意志状态间不变，恰好当在内容可自设的状态上仅凭主体就能判定它。

~~~text
∀(A, X : 𝒰) (can : A → X → Prop) (J : Will(A, X) → Prop) . FormalOn(can, J) ↔ (∃(status : A → Prop) . ∀(w : Will(A, X)) . Ownable(can, w) ⟶ (J(w) ↔ status(self(w))))
~~~

**范围**　只把可撤可复的规定略掉。给主体记一个号没有刻画人格的自我意识。

### 1177

反例　[`status_difference`](../../PhilosophyLean/HegelSpiritRight.lean#L2308)

即使两位主体都能设同一内容，一种在彼此可达状态间不变的资格判断也能让其中一人合格、另一人不合格。

~~~text
∀(X : 𝒰) (x : X) . [can : 𝔹 → X → Prop ≔ λ(x′ : 𝔹) (x′′ : X) . ⊤] [status : Will(𝔹, X) → Prop ≔ λ(w : Will(𝔹, X)) . self(w) = true] (∀(a : 𝔹) . Develops(Volition(can), mk(a, none), mk(a, some(x)))) ∧ FormalOn(can, status) ∧ status(mk(true, some(x))) ∧ ¬status(mk(false, some(x)))
~~~

**范围**　资格只按身份标记分配，故形式上不问目的仍会区别待人。此例检验不足，不为差别待遇辩护。

### 1178

反例　[`simultaneous_renaming`](../../PhilosophyLean/HegelSpiritRight.lean#L2330)

只许不害自己的规则能使每个人自己受保护，改写人的名字及受害记录仍相配，保护关系也对称。两个不同的人之间却无相互保护。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(i : A) . Protected(SelfOnly, i, i)) ∧ (∀(f : A → A) (i : A) (h : A → Prop) . SelfOnly(f(i), h) ↔ SelfOnly(i, λ(j : A) . h(f(j)))) ∧ (∀(i, j : A) . Protected(SelfOnly, i, j) ↔ Protected(SelfOnly, j, i)) ∧ ¬Mutual(Protected(SelfOnly), a, b)
~~~

**范围**　改名在公式中容许任意映射。两人之间都没有保护也能满足对称性，不能从对称性省去尊重别人的要求。

### 1179

推论　[`greatest_permission`](../../PhilosophyLean/HegelSpiritRight.lean#L2355)

不许伤害任何人的规则既保护自己，亦容固定行动者后对调各受害位置。凡同时符合这两点的规则所许情形都在它以内，并使人人互受保护。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) . ((∀(a : A) . Protected(Unharmed, a, a)) ∧ Impartial(Unharmed[A:=A])) ∧ (∀(rule : A → (A → Prop) → Prop) . (∀(a : A) . Protected(rule, a, a)) ⟶ Impartial(rule) ⟶ (∀(a : A) (h : A → Prop) . rule(a, h) ⟶ Unharmed(a, h)) ∧ (∀(a, b : A) . Mutual(Protected(rule), a, b)))
~~~

**范围**　这里所加的不偏袒比一起改名强，须在行动者不动时也可交换受影响的两人。最大说的是许可范围最宽。

## 不侵害人格的禁令与取得、契约的积极条件

[§§38–40，初印本 43–46 页，另见 §§50–51](<https://www.hegel-system.de/de/werke/07/07-01.htm#P40>)

> Besitz, welcher Eigentum

从人格的一般禁令到权利在外物上的定在，涉及取得、共同意志和侵害。下例把所考察的侵害限于未经同意改变他人权属，再查取得和契约还须满足的条件。

### 1180

概念与条件　[`noninjury_of_title`](../../PhilosophyLean/HegelSpiritRight.lean#L2374)

就给定行为人看，没有人受此种侵害，恰好当未获同意的每一他人旧权属都保留。

~~~text
∀(A, X : 𝒰) (a : A) (before, after : X → Option(A)) (consent : X → Prop) . Unharmed(a, Injury(a, before, after, consent)) ↔ RespectsOthers(a, before, after, consent)
~~~

**范围**　变更自己的权属和原无主之物未列入侵害。此项仅检验这一种财产权。

### 1181

推论　[`distinct_possibilities`](../../PhilosophyLean/HegelSpiritRight.lean#L2384)

若物无主且表示可见，每位主体都可保持现状或各自以自己的意志取得而不犯这项禁令。两个不同的人却不能在同一个记录里各有该物的单独权属。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(thing : X) (visible : Prop) . visible ⟶ ([vacant : Holding(A) ≔ Holding.mk(none, none)] [ok : A → Holding(A) → Prop ≔ λ(i : A) (h : Holding(A)) . Unharmed(i, Injury(i, λ(x : 𝟙) . title(vacant), λ(x : 𝟙) . title(h), λ(x : 𝟙) . ⊥))] (∀(i : A) . ok(i, vacant) ∧ (∃(h : Holding(A)) . Acquisition(vacant, Will.mk(i, some(thing)), thing, visible, h) ∧ ok(i, h) ∧ title(h) = some(i))) ∧ ¬(∃(h : Holding(A)) . title(h) = some(a) ∧ title(h) = some(b))))
~~~

**范围**　人人各有一种可行结果没有给出同时取得。权属栏只容一个登记，未处理共有。

### 1182

推论　[`owner_consent`](../../PhilosophyLean/HegelSpiritRight.lean#L2407)

若卖方确有权属且异于买方，则把权属换到买方名下对买方而言不构成所说侵害，恰好当卖方同意。有效的契约满足这个条件。

~~~text
∀(A : 𝒰) (h : Holding(A)) (d : Pact(A)) . title(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ ([safe : Prop ≔ Unharmed(buyer(d), Injury(buyer(d), λ(x : 𝟙) . title(h), λ(x : 𝟙) . title(stipulate(h, d)), λ(x : 𝟙) . consents(d, seller(d))))] (safe ↔ consents(d, seller(d))) ∧ (Valid(h, d) ⟶ safe))
~~~

**范围**　检验假定写入新权属的操作已经给定。卖方同意尚未保证买方同意。

### 1183

反例　[`common_will_needed`](../../PhilosophyLean/HegelSpiritRight.lean#L2429)

对两个不同的人，只有卖方同意时可不侵害其旧权属，试写入的结果又与双方同意时一样，单方情形却无有效转让，双方情形可有效。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ ([h : Holding(A) ≔ Holding.mk(some(a), some(a))] [unilateral : Pact(A) ≔ Pact.mk(a, b, λ(i : A) . i = a, ⊤, ⊤)] [joint : Pact(A) ≔ Pact.mk(a, b, λ(i : A) . i = a ∨ i = b, ⊤, ⊤)] Unharmed(b, Injury(b, λ(x : 𝟙) . title(h), λ(x : 𝟙) . title(stipulate(h, unilateral)), λ(x : 𝟙) . consents(unilateral, a))) ∧ stipulate(h, unilateral) = stipulate(h, joint) ∧ ¬(∃(k : Holding(A)) . Transfer(h, unilateral, k)) ∧ Transfer(h, joint, stipulate(h, joint)))
~~~

**范围**　写入结果是操作所算的候选记录。交易双方合意要求不能只由结果和旧主不反对取代。

### 1184

反例　[`same_debtor`](../../PhilosophyLean/HegelSpiritRight.lean#L2447)

同一债务人若涉及两件有别的给付，单凭债务人不能判断所涉是否第一件，也不能说这两件都等于第一件。

~~~text
∀(A, X : 𝒰) (x, y : X) . x ≠ y ⟶ (∀(a : A) . ¬Expresses(π₁, λ(e : A × X) . π₂(e) = x) ∧ ¬(∀(z : X) . z = x ∨ z = y ⟶ z = x))
~~~

**范围**　原书说明在讨论权利的分类。公式只区分人和特定的所负给付，未推认对人本身的支配。

## 人格须有外在领域

[所有权 §§39–43，初印本 46–49 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P41>)

> eine äußere Sphäre ihrer Freiheit

人格须给自己的自由一个外在领域。以下先用一种他人可辨的表示来检验外在显现同所有权的联系。谈到能力的特定产物可以交给他人，人和物的界限又关系到让与的范围。

### 1185

推论　[`outward_difference`](../../PhilosophyLean/HegelSpiritRight.lean#L2471)

若可凭外部记录判断是否意欲某一内容，则由撤空状态设定它时，主体虽未变，外部至少有一项记录得有差别。

~~~text
∀(A, X, Y : 𝒰) (outward : Will(A, X) → Y → Prop) (x : X) . Embodied(outward, x) ⟶ (∀(w : Will(A, X)) . [u : Will(A, X) ≔ determine(abstractFrom(w), x)] self(u) = self(w) ∧ (∃(y : Y) . ¬(outward(u, y) ↔ outward(abstractFrom(w), y))))
~~~

**范围**　外部能够辨认的要求从前提给定。并未指定哪一种物或占有方式。

### 1186

反例　[`public_without_property`](../../PhilosophyLean/HegelSpiritRight.lean#L2487)

可把每项意志内容都表示出来，各状态的权属却全都空着，任意两状态间也都不伤及原有他人权属。

~~~text
∀(A, X : 𝒰) . ∃(record : Will(A, X) → X → Prop) . (∀(x : X) . Embodied(record, x)) ∧ (∃(title : Will(A, X) → X → Option(A)) . (∀(w : Will(A, X)) . Ownerless(title(w))) ∧ (∀(a : A) (w, u : Will(A, X)) . RespectsOthers(a, title(w), title(u), λ(x : X) . ⊥)))
~~~

**范围**　没有旧主使不侵害条件自然满足。可辨性与所有权另设，未由前者推出后者。

### 1187

例证　[`one_performance`](../../PhilosophyLean/HegelSpiritRight.lean#L2498)

若同一人有两种不同给付，要问交的是不是第一种，可凭给付项判断，单凭人不能判断，两种也不能混同。

~~~text
∀(A, X : 𝒰) (x, y : X) . x ≠ y ⟶ (∀(a : A) . [delivered : A × X → Prop ≔ λ(pair : A × X) . π₂(pair) = x] Expresses(π₂, delivered) ∧ ¬Expresses(π₁, delivered) ∧ ¬(∀(z : X) . z = x ∨ z = y ⟶ z = x))
~~~

**范围**　仅把给付从人的记录中分出。交付某一次劳动不等于可以处分其一生能力。

### 1188

推论　[`protected_even_without_command`](../../PhilosophyLean/HegelSpiritRight.lean#L2507)

若规则既保护每个人自己又许固定行为人、交换受害人，而某种处分许可一旦成立就容许伤及被处分者，则该处分不能获准。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (rule : A → (A → Prop) → Prop) . (∀(a : A) . Protected(rule, a, a)) ⟶ Impartial(rule) ⟶ (∀(a, b : A) (mayDispose : Prop) . (mayDispose ⟶ (∃(h : A → Prop) . rule(a, h) ∧ h(b))) ⟶ ¬mayDispose)
~~~

**范围**　并未要求对方能自己发命令。要把特定处分认作侵害须有独立理由。

## 有财产的资格和已经分得的财物

[§§44–46、49–51，初印本 50–55 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P49>)

> daß Ich Eigentum besitze

§49 分开我应有财产和我实际拥有什么、拥有多少财产。共同财产一例中，成员在共有物中有份和某位成员独有其物还须分开辨认。

### 1189

例证　[`equal_capacity_unequal_shares`](../../PhilosophyLean/HegelSpiritRight.lean#L2520)

两人对四件无主物各有取得资格，逐件的分配也合此资格，两人均有所得。其中一人只得一件，另一人至少得两件。

~~~text
[start : Holding(𝔹) ≔ Holding.mk(none, none)] [claim : 𝔹 → 𝔹 × 𝔹 → Prop ≔ λ(i : 𝔹) (x : 𝔹 × 𝔹) . Acquisition(start, Will.mk(i, some(x)), x, ⊤, Holding.mk(some(i), some(i)))] (∀(i : 𝔹) (x : 𝔹 × 𝔹) . claim(i, x)) ∧ (∀(x : 𝔹 × 𝔹) . claim(Allocation(x), x)) ∧ (∀(a : 𝔹) . ∃(x : 𝔹 × 𝔹) . Allocation(x) = a) ∧ (∀(x, y : 𝔹 × 𝔹) . Allocation(x) = true ⟶ Allocation(y) = true ⟶ x = y) ∧ (∃(x, y : 𝔹 × 𝔹) . Allocation(x) = false ∧ Allocation(y) = false ∧ x ≠ y)
~~~

**范围**　实例可按一与三分。逐件检验容许这样分配，没有由法权能力推出何种分配公正。

### 1190

例证　[`private_and_shared`](../../PhilosophyLean/HegelSpiritRight.lean#L2538)

给定一名家庭成员，可以有一份记录使他享有家庭财产中的份而不为个人独有，又有一份记录归他个人独有。

~~~text
∀(A, X : 𝒰) (a : A) (kin : A → Prop) . kin(a) ⟶ (∀(x : X) . ∃(family, privateHolding : Holding(Owner(A))) . Share(family, a) ∧ title(family) ≠ some(person(a)) ∧ title(privateHolding) = some(person(a)))
~~~

**范围**　两份记录分立。所传物项没有进入结论，不能说同一物同时受两种互斥权属支配。

## 我有身体，身体又是我的存在

[§§47–48，参 §§57、70，初印本 52–53、59–61 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P47>)

> Ich bin lebendig

意志可以陶冶身体使它成为自己的器官，人格也以活的身体存在。下例只记录意向，检验这种记录对身体能力实际行使的说明力。

### 1191

推论　[`bodily_condition`](../../PhilosophyLean/HegelSpiritRight.lean#L2550)

若行使任何能力都需具身，原能做一事、后来不再具身，而两处意向记载相同，则后来无一事可做，且凭这份意向不能判断原先那事能否做。

~~~text
∀(X, Y, S : 𝒰) (can : S → X → Prop) (embodied : S → Prop) (intent : S → Y) (before, after : S) (x : X) . (∀(s : S) (y : X) . can(s, y) ⟶ embodied(s)) ⟶ can(before, x) ⟶ ¬embodied(after) ⟶ intent(before) = intent(after) ⟶ (∀(y : X) . ¬can(after, y)) ∧ ¬Expresses(intent, λ(s : S) . can(s, x))
~~~

**范围**　意向相等用来固定记录。没有主张脱离身体后仍有一位实际意欲的主体。

## 先占、实际持有和标记的范围

[§§45、50–58，初印本 50、55–61 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P51>)

> Zum Eigentum als dem Dasein der Persönlichkeit

物已为一人所有，后来别人又握在手中，何种改变算权属改变。取占还须有他人可识别的外在表示。标明某人的记号能否同时划清地界也须检查。

### 1192

推论　[`first_possession`](../../PhilosophyLean/HegelSpiritRight.lean#L2567)

若起初权属已归一人，沿本处所许的占有步骤走任意有限次，权属仍是他的，谁都不能再当无主物初次取得。

~~~text
∀(A, X : 𝒰) (thing : X) (h, k : Holding(A)) (a : A) . title(h) = some(a) ⟶ Develops(Occupy(thing), h, k) ⟶ title(k) = some(a) ∧ (∀(w : Will(A, X)) (p : Prop) . ¬FreeToTake(k, w, thing, p))
~~~

**范围**　限于这套取占步骤，没有将抛弃、契约等一切变动算入。

### 1193

例证　[`control_can_change`](../../PhilosophyLean/HegelSpiritRight.lean#L2580)

两人不同时，可从无人持有也无主的状态走到物在乙手而权属在甲的状态，此时依然不能再当无主物取得。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(thing : X) . [empty : Holding(A) ≔ mk(none, none)] ∃(k : Holding(A)) . Develops(Occupy(thing), empty, k) ∧ hands(k) = some(b) ∧ title(k) = some(a) ∧ hands(k) ≠ title(k) ∧ (∀(w : Will(A, X)) (p : Prop) . ¬FreeToTake(k, w, thing, p)))
~~~

**范围**　记录分开手中持有和权属。持有的变动没有以当事人合意转让为条件。

### 1194

概念与条件　[`notice_test`](../../PhilosophyLean/HegelSpiritRight.lean#L2597)

一项标记能判断权属人是否任给的某人以及各物是否落在范围内，恰好当同记号总同人且逐物范围相同。

~~~text
∀(A, X, Y, S : 𝒰) (mark : S → Y) (who : S → A) (scope : S → X → Prop) . Notice(mark, who, scope) ↔ (∀(s, t : S) . mark(s) = mark(t) ⟶ who(s) = who(t) ∧ (∀(x : X) . scope(s, x) ↔ scope(t, x)))
~~~

**范围**　公示只取辨识功能。不能据此断定记号原本真实合法或每人实际都已读到。

### 1195

反例　[`disputed_extent`](../../PhilosophyLean/HegelSpiritRight.lean#L2611)

可使标记始终指同一人，对谁是该人足以判定，却因有一块地时而在内时而在外而不能完成范围公示。

~~~text
∀(A : 𝒰) (a : A) . [mark : 𝔹 → A ≔ λ(x : 𝔹) . a] [who : 𝔹 → A ≔ λ(x : 𝔹) . a] [extent : 𝔹 → 𝔹 → Prop ≔ λ(beyond, lot : 𝔹) . lot = false ∨ beyond = true] (∀(i : A) . Expresses(mark, λ(s : 𝔹) . who(s) = i)) ∧ ¬Notice(mark, who, extent)
~~~

**范围**　恰好丢掉边界信息。标记还可配合地形和其他证据，未定争议归属。

## 使用权终有届期与所有权空名

[§§59–62，初印本 62–65 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P62>)

> ein teilweiser oder temporärer Gebrauch

物的使用实现物的用途。有限期的使用还给所有人留下别的使用。若把一切时日的一切使用都交给别人，黑格尔指出，保留的所有权就成了空名。

### 1196

推论　[`reversion`](../../PhilosophyLean/HegelSpiritRight.lean#L2625)

若每一时点每种使用只能归一人，期限前全归甲，则不同的乙若有任何使用，其时不早于届期，且甲并未包揽一切时间的一切使用。

~~~text
∀(A, X : 𝒰) (right : A → ℕ × X → Prop) (a, b : A) . a ≠ b ⟶ (∀(i, j : A) (x : ℕ × X) . right(i, x) ⟶ right(j, x) ⟶ i = j) ⟶ (∀(limitTime : ℕ) . (∀(t : ℕ) . t < limitTime ⟶ (∀(x : X) . right(a, ⟨t, x⟩))) ⟶ (∀(t : ℕ) (x : X) . right(b, ⟨t, x⟩) ⟶ limitTime ≤ t ∧ ¬(∀(u : ℕ × X) . right(a, u))))
~~~

**范围**　条件是乙确有一项权利。没有单从届期推出这一项必回转给乙。

### 1197

推论　[`entire_use`](../../PhilosophyLean/HegelSpiritRight.lean#L2637)

若使用逐项排他且全归甲，所有人必有至少一项使用，且确有所有人，那么恰好甲是所有人。

~~~text
∀(A, X : 𝒰) (right : A → X → Prop) (title : A → Prop) (a : A) . (∀(i, j : A) (x : X) . right(i, x) ⟶ right(j, x) ⟶ i = j) ⟶ (∀(x : X) . right(a, x)) ⟶ (∀(i : A) . title(i) ⟶ (∃(x : X) . right(i, x))) ⟶ (∃(i : A) . title(i)) ⟶ (∀(b : A) . title(b) ↔ b = a)
~~~

**范围**　最后两条堵住空名和根本没有权属的情形。单说全用没有这些保证。

### 1198

反例　[`empty_title`](../../PhilosophyLean/HegelSpiritRight.lean#L2649)

任取相异的甲乙。可使使用权排他，甲享有唯一一项使用权而没有名义权属，乙有名义权属却无一项使用权。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(right : A → 𝟙 → Prop) (title : A → Prop) . (∀(i, j : A) (x : 𝟙) . right(i, x) ⟶ right(j, x) ⟶ i = j) ∧ (∀(x : 𝟙) . right(a, x)) ∧ title(b) ∧ ¬title(a) ∧ ¬(∃(x : 𝟙) . right(b, x)))
~~~

**范围**　未规定第三人是否有名义权属。这个例子省去了所有人必须保有使用的条件，原书恰在质疑这种空名。

## 价值比较和不使用的时间

[§§59、63–66，初印本 62、66–69 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P63>)

> ein spezifisches Bedürfnis

同一需要内的数量变化和不同种效用间的比较不能共用一个未经解释的尺度。以使用作为意志的外在表现时，还须交代观察多久、还有没有别的标志。

### 1199

反例　[`comparison_needs_scale`](../../PhilosophyLean/HegelSpiritRight.lean#L2661)

两个尺度都保持同类物数量的次序，却能把两类各一单位排成相反高低。

~~~text
(∀(p, k : 𝔹) (m, n : ℕ) . m ≤ n ⟶ Scale(p, ⟨k, m⟩) ≤ Scale(p, ⟨k, n⟩)) ∧ Scale(true, ⟨false, 1⟩) < Scale(true, ⟨true, 1⟩) ∧ Scale(false, ⟨true, 1⟩) < Scale(false, ⟨false, 1⟩)
~~~

**范围**　给偏重的一类计双倍。若要确定交换比，须另给跨类的比较尺度。

### 1200

反例　[`disuse`](../../PhilosophyLean/HegelSpiritRight.lean#L2677)

任取相邻的 n 与 n 加一两个时刻。设始终没有使用，只有 n 时刻有标记。含两刻的时段能见意志表现，单看后一刻却见不到。另把标记全部撤去，让使用情况变化，也无法只凭后一刻的使用判定整段是否有使用。

~~~text
∀(n : ℕ) . [never : ℕ → Prop ≔ λ(x : ℕ) . ⊥] [atN : ℕ → Prop ≔ λ(t : ℕ) . t = n] ¬never(n + 1) ∧ Evidence(never, atN, n, n + 1) ∧ ¬Evidence(never, atN, n + 1, n + 1) ∧ ¬Expresses(λ(u : ℕ → Prop) . u(n + 1), λ(u : ℕ → Prop) . Evidence(u, never, n, n + 1))
~~~

**范围**　窗口两端计入。没有给时效规定年数，也没有把一次不用判为放弃。

## 出让一次劳作与出让一生的活动

[§§65–67、70，初印本 67–70、74–75 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P67>)

> Von meinen besonderen, körperlichen und geistigen Geschicklichkeiten

能力在一定的时间内供他人使用，和让他人取得自己活动的全部时间，涉及人格本身。把期限长短、订约次数和人生的时限分开，才能检查每一份只及部分是否就已足够。

### 1201

推论　[`finite_terms`](../../PhilosophyLean/HegelSpiritRight.lean#L2701)

若只列有限份让与且每份往后都有一刻起不再约束，则有一个共同时间，从此不再受这些让与中任何一份约束。

~~~text
∀(grants : List(ℕ → Prop)) . (∀(c : ℕ → Prop) . c ∈ grants ⟶ (∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ ¬c(t))) ⟶ (∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ ¬Bound(grants, t))
~~~

**范围**　可取各终止点的最大值。这个时间是否还落在一个人的一生之内没有保证。

### 1202

推论　[`finite_and_total`](../../PhilosophyLean/HegelSpiritRight.lean#L2716)

有限份终有届期的约束不能包尽总还有更晚工作时刻的活动。容许按自然数无限列约时，每份都到期仍可合起来覆盖一切时刻。

~~~text
(∀(grants : List(ℕ → Prop)) . (∀(c : ℕ → Prop) . c ∈ grants ⟶ (∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ ¬c(t))) ⟶ (∀(work : ℕ → Prop) . (∀(n : ℕ) . ∃(t : ℕ) . n ≤ t ∧ work(t)) ⟶ ¬(∀(t : ℕ) . work(t) ⟶ Bound(grants, t)))) ∧ (∃(grant : ℕ → ℕ → Prop) . (∀(i : ℕ) . ∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ ¬grant(i, t)) ∧ (∀(t : ℕ) . ∃(i : ℕ) . grant(i, t)))
~~~

**范围**　第一项另加了工作时间无上界，第二项另加无限多份。二者都不能替一个具体劳动者判定是否交出全部活动。

**相关校读证明**　[GPR.serialGrants](../companion/GPR.md#s2)

### 1203

反例　[`bounded_life`](../../PhilosophyLean/HegelSpiritRight.lean#L2734)

在只有两段的时间内，两份约定可以各自留一段不约束，合起来却无一段余下。

~~~text
∃(x, y : 𝔹 → Prop) . (∃(t : 𝔹) . ¬x(t)) ∧ (∃(t : 𝔹) . ¬y(t)) ∧ (∀(t : 𝔹) . x(t) ∨ y(t))
~~~

**范围**　生涯有终点时，有限份、每份只及部分也可能包尽一生。没有给出法定最长工期。

## 单册的所有权与作者保留的复制方式

[§§68–69 及说明，初印本 70–74 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P69>)

> an dem Exemplar

购书者对该册的使用和价值享有完整的所有权。作者让出这一册时，仍可保留一般的复制方式。讲习所需的重述和文字挪用又使界限难以逐字标定。

### 1204

概念与条件　[`specimen_and_reproduction`](../../PhilosophyLean/HegelSpiritRight.lean#L2743)

读者与作者为两人时，存在一套逐项独占的授权，单件使用都给读者、复制都给作者，恰好当两类活动没有重合。

~~~text
∀(A, X : 𝒰) (reader, author : A) . reader ≠ author ⟶ (∀(use, copy : X → Prop) . (∃(grant : A → X → Prop) . (∀(i, j : A) (x : X) . grant(i, x) ⟶ grant(j, x) ⟶ i = j) ∧ (∀(x : X) . use(x) ⟶ grant(reader, x)) ∧ (∀(x : X) . copy(x) ⟶ grant(author, x))) ↔ (∀(x : X) . use(x) ⟶ ¬copy(x)))
~~~

**范围**　授权的排他性与活动分类是所选解释。不据此规定当代读者的具体复制权限。

### 1205

推论　[`repetition`](../../PhilosophyLean/HegelSpiritRight.lean#L2763)

若教学重述和仿写出现相同字句，所主张的那项资格或归属却一无一有，就不能仅按字句判这项差异。

~~~text
∀(Y, S : 𝒰) (words : S → Y) (claimed : S → Prop) (lesson, imitation : S) . words(lesson) = words(imitation) ⟶ ¬claimed(lesson) ⟶ claimed(imitation) ⟶ ¬Expresses(words, claimed)
~~~

**范围**　两例的归属先给。并未凭重复多少判剽窃，原文也在讨论这种划界之难。

## 让与中相互承认的人格与共同意志

[契约 §§71–75，初印本 75–78 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P71>)

> Sein für anderes

订约双方须把对方当作人格和所有人。在物的让与中形成共同意志时，双方仍有各自的意愿。下例把共同说定的内容同物的可让与条件分别列出。

### 1206

例证　[`consent_and_recognition`](../../PhilosophyLean/HegelSpiritRight.lean#L2775)

若让与有效且双方有别，则可得到约定后的转让，能配上使双方互认的关系，也能配上只有一向承认而不满足互认契约的关系。

~~~text
∀(A : 𝒰) (h : Holding(A)) (d : Pact(A)) . Valid(h, d) ⟶ seller(d) ≠ buyer(d) ⟶ Transfer(h, d, stipulate(h, d)) ∧ (∃(ack : A → A → Prop) . ContractWithRecognition(ack, h, d)) ∧ (∃(ack : A → A → Prop) . ack(seller(d), buyer(d)) ∧ ¬ack(buyer(d), seller(d)) ∧ ¬ContractWithRecognition(ack, h, d))
~~~

**范围**　原有效性只验权属、合意、声明和可让与。另给承认关系才可检验 §71 的要求。

### 1207

概念与条件　[`range_of_settlement`](../../PhilosophyLean/HegelSpiritRight.lean#L2926)

对不同且互认的两人，按给定提议办法可说定一物并使其改归乙，恰好当原属甲、甲愿给且乙愿取。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(ack : A → A → Prop) . Mutual(ack, a, b) ⟶ (∀(h : X → Holding(A)) (give, take : X → Prop) (x : X) . (∃(k : Holding(A)) . Settled(ack, h(x), proposal(a, b, give, take, x), k) ∧ title(k) = some(b) ∧ title(k) ≠ title(h(x))) ↔ title(h(x)) = some(a) ∧ give(x) ∧ take(x)))
~~~

**范围**　提议办法另保证可让与和对外声明。限于这种办法，不能省去其他类型契约的条件。

### 1208

例证　[`distinct_wills`](../../PhilosophyLean/HegelSpiritRight.lean#L2943)

甲乙相异，且彼此承认。任给满足这一条件的承认关系，三物起初均由甲占有、归甲所有，都可以安排如下意愿。甲有愿给而乙不取的物，乙有愿取而甲不给的物。恰是第三物可以完成把权属从甲转给乙的手续。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Option(𝔹) → Holding(A) ≔ λ(x : Option(𝔹)) . mk(some(a), some(a))] ∃(give, take : Option(𝔹) → Prop) . (∃(x : Option(𝔹)) . give(x) ∧ ¬take(x)) ∧ (∃(y : Option(𝔹)) . take(y) ∧ ¬give(y)) ∧ (∀(x : Option(𝔹)) . (∃(k : Holding(A)) . Settled(ack, h(x), proposal(a, b, give, take, x), k) ∧ title(k) = some(b) ∧ title(k) ≠ title(h(x))) ↔ x = none)))
~~~

**范围**　第三项用 none 编号，仍是一件物。就一物的共同意志不等于各人全部意愿相同。

### 1209

反例　[`unanimity_and_scope`](../../PhilosophyLean/HegelSpiritRight.lean#L2966)

任取彼此承认的甲乙，起初由甲占有并享有权属。可安排两段服务，各自都能说定，合起来人人都同意且已表达合意，却没有任何有效转让的结果。

~~~text
∀(A : 𝒰) (a, b : A) (ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Holding(A) ≔ mk(some(a), some(a))] ∃(u, v : 𝔹 → Prop) . (∃(k : Holding(A)) . Settled(ack, h, service(a, b, u), k)) ∧ (∃(k : Holding(A)) . Settled(ack, h, service(a, b, v), k)) ∧ ([both : Pact(A) ≔ service(a, b, λ(t : 𝔹) . u(t) ∨ v(t))] (∀(i : A) . consents(both, i)) ∧ Agreed(both) ∧ ¬(∃(k : Holding(A)) . Transfer(h, both, k))))
~~~

**范围**　服务的可让与要求至少留下一段。失败来自范围约束，即使扩大同意者人数仍在。

## 物的互换、价值保留和超过一半的损失

[§§72、74、76–77，初印本 77–81 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P77>)

> die Hälfte des Werts übersteigt

在有对待给付的契约里，各人让出一物又在价值方面保有其财产。§77 接着提到过度损失的具体限度及根本不可让与的东西。三者对数值的要求不同。

### 1210

推论　[`barter`](../../PhilosophyLean/HegelSpiritRight.lean#L2994)

若同一对不同当事人就两物反向说定转让，则物必不同，各失原物权属并得对方原物。计入不变的其余财产后，人人总值保持恰好当两物等值。

~~~text
∀(A, X : 𝒰) (inst : DecidableEq(A)) (d, e : Pact(A)) (ack : A → A → Prop) (before, after : X → Holding(A)) (x, y : X) . Settled(ack, before(x), d, after(x)) ⟶ Settled(ack, before(y), e, after(y)) ⟶ seller(d) ≠ buyer(d) ⟶ seller(e) = buyer(d) ⟶ buyer(e) = seller(d) ⟶ (∀(value : X → ℕ) (rest : A → ℕ) . x ≠ y ∧ title(after(x)) ≠ some(seller(d)) ∧ title(after(y)) = some(seller(d)) ∧ title(after(y)) ≠ some(buyer(d)) ∧ title(after(x)) = some(buyer(d)) ∧ ((∀(i : A) . rest(i) + balance(i, before(x), before(y), value(x), value(y)) = rest(i) + balance(i, after(x), after(y), value(x), value(y))) ↔ value(x) = value(y)))
~~~

**范围**　价值取自然数并可相加。此次只变动两物，未计交换费用或当事人不同估价。

### 1211

概念与条件　[`loss_boundary`](../../PhilosophyLean/HegelSpiritRight.lean#L3027)

让出和所得都以自然数计，损失超过让出价值一半，恰好当所得的两倍还小于让出值。若所得为正，恰好让出所得的两倍时双方已不等值，损失却未越界。这时再多让出一单位就越界。

~~~text
∀(v, w, n : ℕ) . (BeyondHalf(v, w) ↔ w + w < v) ∧ (¬BeyondHalf(2 · (n + 1), n + 1) ∧ 2 · (n + 1) ≠ n + 1) ∧ BeyondHalf(2 · (n + 1) + 1, n + 1)
~~~

**范围**　用严格不等式，恰好一半不计入。§77 另论不可让与之物，不能归入这个数值门槛。

## 说定以后、实际交付以前

[§§77–79，尤 §79 说明，初印本 80–83 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P79>)

> unmittelbar zur Leistung rechtlich verbunden

黑格尔把直接履行的法律义务系于约定本身，批评把它推迟到对方已经开始履行的做法。他还就时间、事物、行动的无限可分提出诘难。以下分别检验履行开始的界限和履行义务的根据。

### 1212

推论　[`reversal_requires_recipient`](../../PhilosophyLean/HegelSpiritRight.lean#L3037)

若不同双方已说定且物仍在卖方手中，持有就与权属分开。无论此时还是交付后，卖方要恢复旧权属而不犯这项侵害，恰好须新权利人同意。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) (ack : A → A → Prop) . Settled(ack, h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(agrees : Prop) . hands(k) = some(seller(d)) ∧ hands(k) ≠ title(k) ∧ (∀(s : Holding(A)) . s = k ∨ s = deliver(k) ⟶ (Unharmed(seller(d), Injury(seller(d), λ(x : 𝟙) . title(s), λ(x : 𝟙) . title(h), λ(x : 𝟙) . agrees)) ↔ agrees)))
~~~

**范围**　同意只针对权属回转。未规定什么情形法院可强制撤销或解除契约。

### 1213

推论　[`no_first_installment`](../../PhilosophyLean/HegelSpiritRight.lean#L3066)

若起始不严格早于自己、先后传递、确有稍后时点且起始和任一稍后时点之间还可插入一点，则“严格晚于起始”可以有实例、往后持续、起始时不成立，却没有第一个成立点。

~~~text
∀(T : 𝒰) (before : T → T → Prop) (start : T) . ¬before(start, start) ⟶ (∀(i, j, k : T) . before(i, j) ⟶ before(j, k) ⟶ before(i, k)) ⟶ (∃(t : T) . before(start, t)) ⟶ (∀(t : T) . before(start, t) ⟶ (∃(u : T) . before(start, u) ∧ before(u, t))) ⟶ (∃(due : T → Prop) . ¬due(start) ∧ (∃(t : T) . due(t)) ∧ (∀(t : T) . due(t) ↔ before(start, t)) ∧ (∀(i, j : T) . due(i) ⟶ before(i, j) ⟶ due(j)) ∧ ¬(∃(t : T) . due(t) ∧ (∀(u : T) . before(u, t) ⟶ ¬due(u))))
~~~

**范围**　无第一点并不妨碍划定一个开放区间。这个关系例没有论证什么时候发生法律约束。

## 债额、担保物价值与实际清偿的限额

[§80 C，初印本 86 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P80>)

> Die Einteilung der Verträge

给付可以由物作保。若担保所及限于债额，物本身却可值更多或更少，清偿份额与余下价值如何相联。

### 1214

推论　[`security_and_surplus`](../../PhilosophyLean/HegelSpiritRight.lean#L3085)

可将担保物价值分为清偿与余值，清偿不超债额且有余时债已满偿。任何这样的分法都清偿债额和物值中较小者，足额恰在物值不低于债额，余值为截零后的差且物值较高时才为正。

~~~text
∀(debt, asset : ℕ) . (∃(c, r : ℕ) . Pledged(debt, asset, c, r)) ∧ (∀(c, r : ℕ) . Pledged(debt, asset, c, r) ⟶ c = min(debt, asset) ∧ (c = debt ↔ debt ≤ asset) ∧ r = asset ∸ debt ∧ (0 < r ↔ debt < asset))
~~~

**范围**　自然数计量，假设整件物都可变价且没有费用、顺位或折扣。

## 约定了还可能不交付

[§§81–82，初印本 86–88 页，参 §§7、79](<https://www.hegel-system.de/de/werke/07/07-01.htm#P81>)

> Im Verhältnis unmittelbarer Personen

契约已有共同意志，当事人却仍能作为特殊意志对待它。这里把撤回履行动作的决定与既已改归买方的权属分开。

### 1215

推论　[`compliance_after_stipulation`](../../PhilosophyLean/HegelSpiritRight.lean#L3113)

两人说定后物仍在卖方手中。从卖方未决定起，可经决定使物交到买方手里恰好当卖方可决定交付。权属总归买方，每一可达决断又可撤空，此种未决定的结果仍持有、权属分离。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) (ack : A → A → Prop) . Settled(ack, h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(can : A → 𝔹 → Prop) . [w : Will(A, 𝔹) ≔ mk(seller(d), none)] [acts : Will(A, 𝔹) → Prop ≔ λ(s : Will(A, 𝔹)) . Develops(Volition(can), w, s)] ((∃(s : Will(A, 𝔹)) . acts(s) ∧ hands(outcome(k, s)) = some(buyer(d))) ↔ can(seller(d), true)) ∧ (∀(s : Will(A, 𝔹)) . title(outcome(k, s)) = some(buyer(d))) ∧ (∀(s : Will(A, 𝔹)) . acts(s) ⟶ acts(abstractFrom(s)) ∧ hands(outcome(k, abstractFrom(s))) ≠ title(outcome(k, abstractFrom(s)))))
~~~

**范围**　交付按一个肯定值触发。撤去的是在候选状态中的决定，没有建模已经交付后又实际取回。

## 各执一种权利根据

[不法 §§83–86，初印本 89–90 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P84>)

> Die Besitznahme

取占和契约都可作权利根据，同一物因而可以引出相互冲突的主张。下例只记提出主张的人，省去各自主张所据的经过，检验裁断所受的影响。

### 1216

例证　[`two_grounds`](../../PhilosophyLean/HegelSpiritRight.lean#L3148)

对任意不同两人和一物，可先由甲取得并约定让与乙，物仍归甲持有而权属归乙。两人各有一据，照收双方主张却不能裁出权属。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . ∃(k : Holding(A)) . HistoryOfClaim(a, b, x, k) ∧ hands(k) = some(a) ∧ title(k) = some(b) ∧ Claim(k, a) ∧ Claim(k, b) ∧ ¬Resolves(k, Claim(k)))
~~~

**范围**　“有据”仅指持有或享有权属之一。没有预设双方的主张同样有效。

### 1217

反例　[`parties_alone_inconclusive`](../../PhilosophyLean/HegelSpiritRight.lean#L3161)

可把取得和受让角色对换，两段历程有同一组主张者而权属不同。所以单凭主张人名单不能判物归不归乙。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . ∃(h, k : Holding(A)) . HistoryOfClaim(a, b, x, h) ∧ HistoryOfClaim(b, a, x, k) ∧ Claim(h) = Claim(k) ∧ title(h) ≠ title(k) ∧ ¬Expresses(Claim, λ(s : Holding(A)) . title(s) = some(b)))
~~~

**范围**　证据不足专指这份名单。谁先取得、是否有契约，若保留就可排除此例的混淆。

## 权利外观与实际给付

[§§87–89，初印本 90–91 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P88>)

> der besonderen Beschaffenheit der Sache

欺诈保留权利的外观，特殊物的性状和价值却可能不合。试分开查卖方有没有权利和实际价值是否符合表示。

### 1218

反例　[`two_defects`](../../PhilosophyLean/HegelSpiritRight.lean#L3179)

若买卖双方相异且都同意，契约已声明，标的可让与，则在卖方同样持物的两种状态中，权属在卖方时可按约转让，原在买方时却不能由该卖方转让。任取一个所称价值，即使同时给出持有、权属、契约和这个数值，也不能总判准转让是否既有效又实际等值。

~~~text
∀(A : 𝒰) (d : Pact(A)) . Agreed(d) ⟶ alienable(d) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(v : ℕ) . [own : Holding(A) ≔ mk(some(seller(d)), some(seller(d)))] [other : Holding(A) ≔ mk(some(buyer(d)), some(seller(d)))] hands(own) = hands(other) ∧ Transfer(own, d, stipulate(own, d)) ∧ ¬(∃(k : Holding(A)) . Transfer(other, d, k)) ∧ ¬Expresses(λ(s : Holding(A) × ℕ) . ⟨π₁(s), ⟨d, v⟩⟩, λ(s : Holding(A) × ℕ) . Valid(π₁(s), d) ∧ π₂(s) = v))
~~~

**范围**　实际价值是未入记录的变量。欺骗的故意、相对人受骗与否均未编码。

## 意志退回自身后身体与所有物仍可受强制

[§§90–98，初印本 91–96 页，参 §§48、79](<https://www.hegel-system.de/de/werke/07/07-01.htm#P93>)

> daß Zwang durch Zwang

意志可以从外在存在退回，身体与所有物仍会受到强制。恢复权利所需的外在改变、犯罪对法权能力的否定、物的损害如何补偿，在这里依次分开。

### 1219

反例　[`withdrawal_and_action`](../../PhilosophyLean/HegelSpiritRight.lean#L3196)

可让主体撤回并重新设定给定内容，却有一种处境什么都不能做。仅记同一意志状态读不出实际能否做这一件事。

~~~text
∀(A, X : 𝒰) (a : A) (x : X) . [w : Will(A, X) ≔ mk(a, some(x))] [canSet : A → X → Prop ≔ λ(x′ : A) (x′′ : X) . ⊤] [act : 𝔹 → X → Prop ≔ λ(s : 𝔹) (x′ : X) . s = true] Develops(Volition(canSet), w, abstractFrom(w)) ∧ Develops(Volition(canSet), abstractFrom(w), w) ∧ (∀(y : X) . ¬act(false, y)) ∧ ¬Expresses(λ(x′ : 𝔹) . w, λ(s : 𝔹) . act(s, x))
~~~

**范围**　先许一切内容可自设，行动条件另给。外在阻碍未必就是他人的不法强制。

### 1220

推论　[`external_step`](../../PhilosophyLean/HegelSpiritRight.lean#L3212)

若说定时物由卖方持有，后来沿一段过程到达不同的买方持有的状态，则途中至少有一次外在步骤改变了实际持有人。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) (ack : A → A → Prop) . Settled(ack, h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(step : Holding(A) → Holding(A) → Prop) (z : Holding(A)) . Develops(step, k, z) ⟶ hands(z) = some(buyer(d)) ⟶ (∃(u, v : Holding(A)) . Develops(step, k, u) ∧ step(u, v) ∧ hands(u) ≠ hands(v) ∧ Develops(step, v, z)))
~~~

**范围**　没有断定该步骤必须是强制，也没有证明强制的正当性。

### 1221

例证　[`denial_and_capacity`](../../PhilosophyLean/HegelSpiritRight.lean#L3249)

可有两套许可，都不许第一件物归甲。较窄的否定仍许甲有别物，较广的否定使甲任何物都不能有而乙仍能有物。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(narrow, wide : (𝔹 → Option(A)) → Prop) . (∀(f : 𝔹 → Option(A)) . narrow(f) ⟶ f(false) ≠ some(a)) ∧ (∀(f : 𝔹 → Option(A)) . wide(f) ⟶ f(false) ≠ some(a)) ∧ CanHold(narrow, a) ∧ ¬CanHold(wide, a) ∧ CanHold(wide, b))
~~~

**范围**　只把权利能力取作有可能持有某物。个别权利被否定与整个人格遭否定在原论证中还涉及行为性质。

### 1222

推论　[`adjustment_or_return`](../../PhilosophyLean/HegelSpiritRight.lean#L3231)

保持权属，把持有人记为 a（也容许原来就是 a）。此后凡保持这一权属并使持有合于权属的记录，都等于按权属交付的结果。交付后恰好恢复原记录，当且仅当原记录中持有合于权属。

~~~text
∀(A : 𝒰) (h : Holding(A)) (a : A) . (∀(k : Holding(A)) . title(k) = title(dispossess(h, a)) ⟶ hands(k) = title(k) ⟶ k = deliver(dispossess(h, a))) ∧ (deliver(dispossess(h, a)) = h ↔ hands(h) = title(h))
~~~

**范围**　记录只有权属和持有两栏。物的状态和经过损耗未列入。

### 1223

反例　[`value_replacement`](../../PhilosophyLean/HegelSpiritRight.lean#L3264)

被毁之物已不在库存。两个都保持同类数量次序的尺度，一个可在库存中找到等值替代，另一个却找不到。

~~~text
[destroyed : 𝔹 × ℕ ≔ ⟨true, 1⟩] [stock : 𝔹 × ℕ → Prop ≔ λ(x : 𝔹 × ℕ) . x = ⟨false, 2⟩] ¬stock(destroyed) ∧ (∀(p, k : 𝔹) (m, n : ℕ) . m ≤ n ⟶ Scale(p, ⟨k, m⟩) ≤ Scale(p, ⟨k, n⟩)) ∧ (∃(x : 𝔹 × ℕ) . stock(x) ∧ Scale(true, x) = Scale(true, destroyed)) ∧ ¬(∃(x : 𝔹 × ℕ) . stock(x) ∧ Scale(false, x) = Scale(false, destroyed))
~~~

**范围**　原物一单位与异类两单位是否等价取决于折算。认可价值补偿还没确定折算办法。

## 刑罚对犯罪者本人的法权根据与刑量

[§§99–101 及说明，初印本 96–101 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P100>)

> Die Verletzung, die dem Verbrecher widerfährt

黑格尔把犯罪者自己的行为所设定的规则反用于行为人，据此说明施以刑罚对他本人也有法权根据。下例分别检验从效果认定行为人，反向应用规则，以及按价值接近来量刑所需的条件。

### 1224

推论　[`effects_and_attribution`](../../PhilosophyLean/HegelSpiritRight.lean#L3279)

若所涉行为人与另一个人不同而效果记录一样，则仅凭效果判不出是不是此人，也不能对所有人由效果倒认是谁。

~~~text
∀(A, X : 𝒰) (effect : A → X) (actor, other : A) . actor ≠ other ⟶ effect(actor) = effect(other) ⟶ ¬Expresses(effect, λ(i : A) . i = actor) ∧ ¬(∃(choose : X → A) . ∀(i : A) . choose(effect(i)) = i)
~~~

**范围**　关于归属的资料损失不等于惩罚的实际效果没有意义。这里没有比较不同惩罚学说。

### 1225

推论　[`inverse_application`](../../PhilosophyLean/HegelSpiritRight.lean#L3293)

若关系在任意交换两个姓名后仍成立，甲对乙适用就可反过来。此外可有两条如此的规则均适用于不同的甲乙，却只有一条适用于甲对自己。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (a, b : A) . a ≠ b ⟶ (∀(law : A → A → Prop) . NameIndependent(law) ⟶ law(a, b) ⟶ law(b, a)) ∧ (∃(r, s : A → A → Prop) . NameIndependent(r) ∧ NameIndependent(s) ∧ r(a, b) ∧ s(a, b) ∧ ¬r(a, a) ∧ s(a, a))
~~~

**范围**　对称性由换名取得。适用方向能够翻转仍未规定哪种内容是行为人所立的法。

### 1226

例证　[`two_best_approximations`](../../PhilosophyLean/HegelSpiritRight.lean#L3313)

给定奇数目标而只许取偶数，无法恰好相等，左右相邻的两个不同偶数却都达最小差距。

~~~text
∀(n : ℕ) . [target : ℕ ≔ 2 · n + 1] (∀(i : ℕ) . 2 · i ≠ target) ∧ 2 · n ≠ 2 · (n + 1) ∧ (∀(i : ℕ) . distance(target, 2 · n) ≤ distance(target, 2 · i) ∧ distance(target, 2 · (n + 1)) ≤ distance(target, 2 · i))
~~~

**范围**　限于等距的自然数档位，距离作绝对差。原文论报偿等值所面对的质的差异没有由此化尽。

## 私人复仇成为下一次报复所据的侵害

[§§102–104，初印本 101–104 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P102>)

> zunächst Rache

同一举动一面要取消侵害，一面又由一个特殊意志去作，对方还可把它看成新的侵害。要求超出私人的报复之后，又须说明审断的意志如何与自身相关。

### 1227

推论　[`retaliation_cycle`](../../PhilosophyLean/HegelSpiritRight.lean#L3324)

给定不同双方间的侵害且每次都会产生反向侵害，则交替的每一段都有侵害，隔两次角色复原，头两次不同。也没有只按双方次序计的自然数等级能每次严格下降。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(injury : A → A → Prop) . injury(a, b) ⟶ (∀(i, j : A) . injury(i, j) ⟶ injury(j, i)) ⟶ (∀(n : ℕ) . injury(π₁(grievance(⟨a, b⟩, n)), π₂(grievance(⟨a, b⟩, n)))) ∧ (∀(n : ℕ) . grievance(⟨a, b⟩, n + 2) = grievance(⟨a, b⟩, n)) ∧ grievance(⟨a, b⟩, 0) ≠ grievance(⟨a, b⟩, 1) ∧ ¬(∃(rank : A × A → ℕ) . ∀(n : ℕ) . rank(grievance(⟨a, b⟩, n + 1)) < rank(grievance(⟨a, b⟩, n))))
~~~

**范围**　把每次回应都算成新的侵害是循环前提。若加入损害程度、程序、时间等，等级函数的取值域和输入仍需区分。

### 1228

反例　[`judgment_and_self_relation`](../../PhilosophyLean/HegelSpiritRight.lean#L3347)

可以两套意愿范围都让人人以恢复各人的权利为目标，却只有一套让所论者以自身人格为目标。只看前一类目标不能判定后一类。

~~~text
∀(A : 𝒰) (a : A) . ∃(broad, narrow : A → Aim(A) → Prop) . (∀(i, j : A) . Available(broad, i, restore(j)) ∧ Available(narrow, i, restore(j))) ∧ Available(broad, a, personality(a)) ∧ ¬Available(narrow, a, personality(a)) ∧ ¬Expresses(λ(rule : A → Aim(A) → Prop) (i, j : A) . Available(rule, i, restore(j)), λ(rule : A → Aim(A) → Prop) . Available(rule, a, personality(a)))
~~~

**范围**　两种目的另作标记。可作何种意愿未等于已形成实际裁判者，更未等于正义。

## 把初占、全用和劳作的范围逐一固定

[补读 §§45–54、59–62、65–67](<https://www.hegel-system.de/de/werke/07/07-01.htm#P54>)

> Die Besitznahme ist teils

前三组例子的简要前提另列在这里。初占改了权属，全用牵涉排他性，出让部分劳动还应能指出究竟留下什么。

### 1229

推论　[`initial_acquisition`](../../PhilosophyLean/HegelSpiritRight.lean#L844)

若原来无主且表示可见，则一个人定意取得给定物后可按初占规则得到它，权属归他，此后谁都不能对该状态再行初占。

~~~text
∀(A, X : 𝒰) (h : Holding(A)) (w : Will(A, X)) (x : X) (visible : Prop) . title(h) = none ⟶ visible ⟶ ([u : Will(A, X) ≔ determine(abstractFrom(w), x)] Acquisition(h, u, x, visible, possess(u)) ∧ title(possess(u)) = some(self(w)) ∧ (∀(v : Will(A, X)) . ¬FreeToTake(possess(u), v, x, visible)))
~~~

**范围**　未要求持有栏原先也空，判断无主只看权属。时序先后须由给定过程补足。

### 1230

推论　[`all_use`](../../PhilosophyLean/HegelSpiritRight.lean#L855)

若使用逐项排他，一人拥有全部使用而另一被指称者至少有一项使用，则两称呼必指同一人。

~~~text
∀(A, X : 𝒰) (entitled : A → X → Prop) (a, b : A) . (∀(i, j : A) (x : X) . entitled(i, x) ⟶ entitled(j, x) ⟶ i = j) ⟶ (∀(x : X) . entitled(a, x)) ⟶ (∃(x : X) . entitled(b, x)) ⟶ a = b
~~~

**范围**　比上一条全用与权属的推断所用条件少。这里没有权属谓词，结论只辨认使用者。

### 1231

推论　[`limited_service`](../../PhilosophyLean/HegelSpiritRight.lean#L862)

若有一项属人的活动而没有让出，就不能说该范围的一切都已让出。

~~~text
∀(X : 𝒰) (sold, person : X → Prop) . (∃(x : X) . person(x) ∧ ¬sold(x)) ⟶ ¬(∀(x : X) . person(x) ⟶ sold(x))
~~~

**范围**　先得给出留存的活动。没有从约定写着某个期限便断定这点。

## 只检查契约本身的栏目

[补读 §§71、74–75、78–89](<https://www.hegel-system.de/de/werke/07/07-01.htm#P78>)

> Der Unterschied von Eigentum und Besitz

当事人的共同意志涉及特定物、特定人和特定给付。沿着说定、交付、争执的次序看，哪几项事实随它而定，哪几项还不能仅凭合意决定。

### 1232

推论　[`agreement_is_particular`](../../PhilosophyLean/HegelSpiritRight.lean#L886)

若契约双方同意且已作声明，却有一人不同意，则这人不等于任一契约方，也并非所有人都同意。

~~~text
∀(A : 𝒰) (d : Pact(A)) (third : A) . Agreed(d) ⟶ ¬consents(d, third) ⟶ third ≠ seller(d) ∧ third ≠ buyer(d) ∧ ¬(∀(a : A) . consents(d, a))
~~~

**范围**　另给异议者。原书所说普遍意志的意义也不等于把所有个人的同意收齐。

### 1233

推论　[`title_before_delivery`](../../PhilosophyLean/HegelSpiritRight.lean#L891)

若两位不同的人已作有效转让，原物在卖方手中，则权属已归买方而持有与之分离。随后交付不再变动权属，持有才归买方。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ title(k) = some(buyer(d)) ∧ hands(k) ≠ title(k) ∧ title(deliver(k)) = title(k) ∧ hands(deliver(k)) = some(buyer(d))
~~~

**范围**　按 §79 对说定的理解设置变更时点。不推及每一法律制度。

### 1234

推论　[`competing_grounds`](../../PhilosophyLean/HegelSpiritRight.lean#L905)

在这种已转让而未交付的情形，卖方、买方各能提出主张。原封接受有主张者的名单无法正好判给享有权属者。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ Claim(k, seller(d)) ∧ Claim(k, buyer(d)) ∧ ¬Resolves(k, Claim(k))
~~~

**范围**　主张依据仍是持有或权属任一。判准以给定权属为信，不等于查明事实的完整程序。

### 1235

推论　[`apparent_title`](../../PhilosophyLean/HegelSpiritRight.lean#L914)

若虽有合意声明、权属却在卖方以外的人名下，合意仍在却没有有效转让的结果。

~~~text
∀(A : 𝒰) (h : Holding(A)) (d : Pact(A)) (other : A) . Agreed(d) ⟶ title(h) = some(other) ⟶ other ≠ seller(d) ⟶ Agreed(d) ∧ ¬(∃(k : Holding(A)) . Transfer(h, d, k))
~~~

**范围**　没有任何转授权或代理规定。这里单查出让人的权属缺口。

## 恢复占有与报复所留下的关系

[补读 §§90–99、102–104](<https://www.hegel-system.de/de/werke/07/07-01.htm#P98>)

> Schaden an irgendeiner Weise

把占有调回原状，可以和两方的侵害主张是否继续分开。前者取决于原权属和持有，后者取决于反向回应被算成什么。

### 1236

推论　[`civil_repair`](../../PhilosophyLean/HegelSpiritRight.lean#L925)

若起先持有与权属一致，单改持有人后再按权属交付，会得到最初记录。

~~~text
∀(A : 𝒰) (h : Holding(A)) (a : A) . hands(h) = title(h) ⟶ deliver(dispossess(h, a)) = h
~~~

**范围**　原先也可能两栏都空。损失程度和物本身的改变未记录。

### 1237

推论　[`repeated_revenge`](../../PhilosophyLean/HegelSpiritRight.lean#L938)

若已有一个方向的侵害，每项侵害反向也算侵害，则无论对调多少回，按那时的角色顺序仍有侵害关系。

~~~text
∀(A : 𝒰) (injury : A → A → Prop) (a, b : A) . injury(a, b) ⟶ (∀(i, j : A) . injury(i, j) ⟶ injury(j, i)) ⟶ (∀(n : ℕ) . injury(π₁(grievance(⟨a, b⟩, n)), π₂(grievance(⟨a, b⟩, n))))
~~~

**范围**　甚至容许双方同一。反向关系并非从一次侵害中自动演绎得来。

## 由审断的要求转向主体的意志

[第二篇，道德 §§105–108，初印本 105–107 页，回看 §§86、103–104](<https://www.hegel-system.de/de/werke/07/07-01.htm#P105>)

> Der moralische Standpunkt

主体在自身意志中与自己相联，和作出一个合于权利的结果各有条件。这里把想要什么与凭什么作正确判断并列来试验这个过渡。

### 1238

概念与条件　[`adjudication_conditions`](../../PhilosophyLean/HegelSpiritRight.lean#L3562)

本模型中能裁断，恰好须能以自身人格为目标、能以恢复任何人权利为目标，且相同可见资料总指向相同权属。

~~~text
∀(A, Y : 𝒰) (can : A → Aim(A) → Prop) (i : A) (view : Holding(A) → Y) . Adjudicable(can, i, view) ↔ Available(can, i, personality(i)) ∧ (∀(b : A) . Available(can, i, restore(b))) ∧ (∀(h, k : Holding(A)) . view(h) = view(k) ⟶ title(h) = title(k))
~~~

**范围**　要求对每一可能权属记录判准，并令应当恢复之事都可意愿。没有把这一试验当成 §105 的道德定义。

### 1239

反例　[`two_limits`](../../PhilosophyLean/HegelSpiritRight.lean#L3590)

有两位不同的人和一件物时，可在一种能力表下凭权属裁断，换成仍可意愿恢复人人权利的另一表就不行。保留第一表而只给主张名单也不行。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . ∃(u, v : A → Aim(A) → Prop) . (∀(j : A) . Available(v, a, restore(j))) ∧ Adjudicable(u, a, title) ∧ ¬Adjudicable(v, a, title) ∧ ¬Adjudicable(u, a, Claim))
~~~

**范围**　分别去掉主体对自己的目标、辨认权属的资料。物项用于构造无法辨认的两段来历。

## 主体在实现的目的中认出自己的活动

[§§109–113，初印本 107–111 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P109>)

> die Entgegensetzung der Subjektivität und Objektivität

目的成为客观存在，主体在其中认出自己的活动。行动还与别人的意志发生关系。以下分别记录结果合于目标、活动归于自己、他人同意以及合于法的根据。

### 1240

推论　[`purpose_and_origin`](../../PhilosophyLean/HegelSpiritRight.lean#L3609)

若主体由未定目的进到自定清单 g，初始状态未满足 g，且对该主体能设的每份清单、每一出发状态、清单内每个项目，都有主体的一步行动能实现该项并保留单上已实现的各项，则有一份历程记载该主体从初始状态实行 g 且终态满足 g，单凭终态却不能判明历程是否出自这样的实行。

~~~text
∀(A, X, W, M : 𝒰) (can : A → List(X) → Prop) (use : A → List(X) → W → M → W → Prop) (holds : W → X → Prop) (a : A) (g : List(X)) (w : W) . Develops(Volition(can), mk(a, none), mk(a, some(g))) ⟶ ¬Meets(holds, g, w) ⟶ (∀(goal : List(X)) . can(a, goal) ⟶ (∀(u : W) (x : X) . x ∈ goal ⟶ (∃(v : W) . Act(use, a, goal, u, v) ∧ holds(v, x) ∧ (∀(y : X) . y ∈ goal ⟶ holds(u, y) ⟶ holds(v, y))))) ⟶ (∃(h : History(W)) . DoneBy(use, holds, a, g, w, h) ∧ Meets(holds, g, result(h))) ∧ ¬Expresses(result, DoneBy(use, holds, a, g, w))
~~~

**范围**　实行条件要求前史列出第一步所得且它通到终态，并不逐项核对前史顺序。反例可以把这段记载删去。

**相关校读证明**　[GPR.twoCompletePaths](../companion/GPR.md#s3)

### 1241

反例　[`delivery_and_approval`](../../PhilosophyLean/HegelSpiritRight.lean#L3628)

互认的双方可分别约定两段服务。把两段合起来，即使人人同意又见物在受让方手中，也可能没有一次合法转让经交付造成这种持有。

~~~text
∀(A : 𝒰) (a, b : A) (ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Holding(A) ≔ mk(some(a), some(a))] ∃(u, v : 𝔹 → Prop) . (∃(k : Holding(A)) . Settled(ack, h, service(a, b, u), k)) ∧ (∃(k : Holding(A)) . Settled(ack, h, service(a, b, v), k)) ∧ ([d : Pact(A) ≔ service(a, b, λ(t : 𝔹) . u(t) ∨ v(t))] [seen : Holding(A) ≔ dispossess(h, b)] (∀(i : A) . consents(d, i)) ∧ hands(seen) = some(b) ∧ ¬(∃(k : Holding(A)) . Transfer(h, d, k) ∧ hands(deliver(k)) = hands(seen))))
~~~

**范围**　合并后无保留使可让与条件失败。所见只是一栏持有事实，不替代对来由的查验。

### 1242

推论　[`abstention_and_performance`](../../PhilosophyLean/HegelSpiritRight.lean#L3644)

若说定后物仍留在不同于买方的卖方手中且他能决定交付，则每种备选决定都可保留他人权属，却既有可达决定使买方持物，也可撤空该决定而仍未交付。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) (ack : A → A → Prop) . Settled(ack, h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(can : A → 𝔹 → Prop) . can(seller(d), true) ⟶ ([acts : Will(A, 𝔹) → Prop ≔ λ(s : Will(A, 𝔹)) . Develops(Volition(can), mk(seller(d), none), s)] [respects : Will(A, 𝔹) → Prop ≔ λ(s : Will(A, 𝔹)) . RespectsOthers(seller(d), λ(x : 𝟙) . title(k), λ(x : 𝟙) . title(outcome(k, s)), λ(x : 𝟙) . ⊥)] (∀(s : Will(A, 𝔹)) . respects(s)) ∧ (∃(s : Will(A, 𝔹)) . acts(s) ∧ hands(outcome(k, s)) = some(buyer(d)) ∧ acts(abstractFrom(s)) ∧ hands(outcome(k, abstractFrom(s))) ≠ some(buyer(d)))))
~~~

**范围**　不再侵犯已转的权属比积极交付所需的条件弱。撤空两字指决定的比较，未把实物从买方拿回。

## 参与造成、应当负责和事前所知

[预谋和责任 §§115–118，初印本 112–115 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P117>)

> die Vorstellung der Umstände

在既有的外部处境中行动，许多条件都对结果有份。自己的东西造成损害、行为人知道哪些情状、何种后果本就在行动之内，又是不同的归属问题。以下给出几项最低检验。

### 1243

例证　[`plural_conditions`](../../PhilosophyLean/HegelSpiritRight.lean#L3667)

只要有两个不同的条件，就能构造一件在条件全备时发生、独去任一项就不发生的事，故必要条件没有唯一的一项。

~~~text
∀(X : 𝒰) (i, j : X) . i ≠ j ⟶ (∃(event : (X → Prop) → Prop) . (∀(x : X) . Needed(event, x)) ∧ ¬(∃(unique : X) . ∀(x : X) . Needed(event, x) ⟶ x = unique))
~~~

**范围**　去除检验逐次从全有状态出发。每项都必要未给出唯一应负责的人。

### 1244

概念与条件　[`liability_for_things`](../../PhilosophyLean/HegelSpiritRight.lean#L3677)

给定物归某人，若按归属、控制、受损三项相合计算负担，则对任意损害表，较前控制范围下须负担者都在后一范围也须负担，恰好当控制范围包含关系如此。

~~~text
∀(A, X : 𝒰) (h : Holding(A)) (a : A) . title(h) = some(a) ⟶ (∀(u, v : X → Prop) . (∀(damage : X → Prop) (x : X) . Burden(h, a, u, damage, x) ⟶ Burden(h, a, v, damage, x)) ↔ (∀(x : X) . u(x) ⟶ v(x)))
~~~

**范围**　实际损害是否可预见、属于何种过失没有列入。反向使用了可任意变换损害表的条件。

### 1245

推论　[`what_was_known`](../../PhilosophyLean/HegelSpiritRight.lean#L3697)

在实情列入可能情形时，对于已经发生且属固有的变化，若可归责则所需事实确实具备。不可归责恰好当某一未排除的情形里缺一项所需事实。

~~~text
∀(X, Y, W : 𝒰) (change, intrinsic : Y → Prop) (possible : W → Prop) (fact : W → X → Prop) (requires : Y → X → Prop) (w : W) . possible(w) ⟶ (∀(y : Y) . change(y) ⟶ intrinsic(y) ⟶ (Imputed(AsDeed(change, intrinsic, possible, fact, requires), y) ⟶ (∀(x : X) . requires(y, x) ⟶ fact(w, x))) ∧ (¬Imputed(AsDeed(change, intrinsic, possible, fact, requires), y) ↔ (∃(v : W) (x : X) . possible(v) ∧ requires(y, x) ∧ ¬fact(v, x))))
~~~

**范围**　用所有未排除情形都如此来解作知道。实际发生和固有性两项在这条中已固定为真。

### 1246

例证　[`circumstances_of_purchase`](../../PhilosophyLean/HegelSpiritRight.lean#L3716)

若买卖双方相异且都同意，契约已声明，标的可让渡、在卖方手中并归他所有，则有转让结果。把所需知道的事实限于能有效转让，保留权属相同的情形时可归责，仅保留持有相同的情形时却不可。

~~~text
∀(A : 𝒰) (d : Pact(A)) . Agreed(d) ⟶ alienable(d) ⟶ seller(d) ≠ buyer(d) ⟶ ([h : Holding(A) ≔ mk(some(seller(d)), some(seller(d)))] [fact : Holding(A) → 𝟙 → Prop ≔ λ(k : Holding(A)) (x : 𝟙) . ∃(v : Holding(A)) . Transfer(k, d, v)] [act : (Holding(A) → Prop) → Deed(𝟙) ≔ λ(view : Holding(A) → Prop) . AsDeed(λ(x : 𝟙) . ⊤, λ(x : 𝟙) . ⊤, view, fact, λ(x, x′ : 𝟙) . ⊤)] (∃(v : Holding(A)) . Transfer(h, d, v)) ∧ Imputed(act(λ(k : Holding(A)) . title(k) = title(h)), ⋆) ∧ ¬Imputed(act(λ(k : Holding(A)) . hands(k) = hands(h)), ⋆))
~~~

**范围**　有意把所需事实缩为转让可能。没有从持有外观推定实际买方有过失。

### 1247

推论　[`external_intervention`](../../PhilosophyLean/HegelSpiritRight.lean#L3736)

若从起点借内部或外来步骤可达某后果，单凭内部步骤却到不了，则有一外来步骤从内部可达处走到内部不可达处，余程仍能到该后果。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (x, y : X) (knew : X → Prop) . changed(Consequences(r, s, x, knew), y) ⟶ ¬inherent(Consequences(r, s, x, knew), y) ⟶ (∃(u, v : X) . Develops(r, x, u) ∧ s(u, v) ∧ ¬Develops(r, x, v) ∧ Develops(λ(a, b : X) . r(a, b) ∨ s(a, b), v, y))
~~~

**范围**　内外由两套关系预先分列。只找出一次跨越，并未由此给现实后果定性。

### 1248

反例　[`consequences_alone`](../../PhilosophyLean/HegelSpiritRight.lean#L3755)

可以实际变化与所知内容在两案都相同，两案第一项都可归责，第二项却只有一案可归责。前两张记录不能判出这第二项。

~~~text
∃(d, e : Deed(𝔹)) . changed(d) = changed(e) ∧ knew(d) = knew(e) ∧ Imputed(d, false) ∧ Imputed(e, false) ∧ Imputed(d, true) ∧ ¬Imputed(e, true) ∧ ¬Expresses(λ(a : Deed(𝔹)) . ⟨changed(a), knew(a)⟩, λ(a : Deed(𝔹)) . Imputed(a, true))
~~~

**范围**　变化是否由事情自身引出另占一栏，正是两案相差处。所知在此按内容给定。

### 1249

推论　[`imputability_limits`](../../PhilosophyLean/HegelSpiritRight.lean#L956)

若既有已经发生却非固有的变化，也有可归责的变化，则不能将每一变化尽归行动者，也不能一概排除归责。

~~~text
∀(X : 𝒰) (d : Deed(X)) . (∃(x : X) . changed(d, x) ∧ ¬inherent(d, x)) ⟶ (∃(x : X) . Imputed(d, x)) ⟶ ¬(∀(x : X) . changed(d, x) ⟶ Imputed(d, x)) ∧ ¬(∀(x : X) . ¬Imputed(d, x))
~~~

**范围**　两边都有实例才下这个结论。不能把责任比例或处罚程度从中读出。

## 行动的一般性质与所知细节

[意图和福利 §§119–120，初印本 116–118 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P120>)

> die allgemeine Qualität der Handlung

行动可以无限细分。认定所做之事的一般性质，既牵涉行为人所知的细节，也牵涉他应当知道的一般内容。下例单独检验由一个已知实例推到已知全类的一步。

### 1250

概念与条件　[`scope_of_kind`](../../PhilosophyLean/HegelSpiritRight.lean#L3785)

若把懂得一类定义成其中至少有一项可归责，则凡已发生且固有的项目都能由懂得此类推出知道该项，恰好当这样的同类项目在是否知道上总相同。

~~~text
∀(X, Y : 𝒰) (d : Deed(X)) (kind : X → Y) . (∀(y : X) . changed(d, y) ⟶ inherent(d, y) ⟶ Understood(d, kind, kind(y)) ⟶ knew(d, y)) ↔ (∀(x, y : X) . Core(d, x) ⟶ Core(d, y) ⟶ kind(x) = kind(y) ⟶ (knew(d, x) ↔ knew(d, y)))
~~~

**范围**　同类所知完全一致是一条很强的限制。这里没有区分事实所知与理应知道。

### 1251

反例　[`known_kind_variable_detail`](../../PhilosophyLean/HegelSpiritRight.lean#L3800)

可有两项都属于已发生的固有变化，归在同一个类，这一类按上述办法已懂得，却仍有一项不知、不能归责。

~~~text
∃(d : Deed(𝔹)) (kind : 𝔹 → 𝟙) . (∀(x : 𝔹) . Core(d, x)) ∧ (∀(k : 𝟙) . Understood(d, kind, k)) ∧ ¬Imputed(d, true) ∧ ¬(∀(y : 𝔹) . changed(d, y) ⟶ inherent(d, y) ⟶ Understood(d, kind, kind(y)) ⟶ knew(d, y))
~~~

**范围**　已知另一项就足够见证懂得这一类。反例指向这个弱定义。

### 1252

推论　[`intentional_kind`](../../PhilosophyLean/HegelSpiritRight.lean#L964)

若预设凡已发生且固有的变化只要懂得其类便知道它，则同属已懂得的一类而已发生且固有的另一变化也可归责。

~~~text
∀(X, Y : 𝒰) (d : Deed(X)) (kind : X → Y) (understood : Y → Prop) . (∀(x : X) . changed(d, x) ⟶ inherent(d, x) ⟶ understood(kind(x)) ⟶ knew(d, x)) ⟶ (∀(x, y : X) . kind(x) = kind(y) ⟶ understood(kind(x)) ⟶ changed(d, y) ⟶ inherent(d, y) ⟶ Imputed(d, y))
~~~

**范围**　这里“懂得”由独立谓词给出。把一般性质推至个别知识的桥梁已是前提。

## 目的又可成为手段，行动者也在行动中得到满足

[§§121–124，尤 §124 说明，初印本 118–121 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P124>)

> die subjektive Befriedigung des Individuums

行动的一个目的还可降为下一目的的手段。黑格尔考察以行动者也从中获得的荣誉等利益解释整个行动的做法。以下另给一列都有回报的行动，检验由此推断无回报时所作选择的限度。

### 1253

推论　[`further_ends`](../../PhilosophyLean/HegelSpiritRight.lean#L3819)

若从给定目的可达的每一目的都可通向下一目的，且每走一步某个自然数等级都严格上升，则任给自然数 n，都有可达目的的等级比起点至少高 n 级，因而可达等级没有共同上界。

~~~text
∀(X : 𝒰) (means : X → X → Prop) (x : X) . (∀(y : X) . Develops(means, x, y) ⟶ (∃(z : X) . means(y, z))) ⟶ (∀(level : X → ℕ) . (∀(y, z : X) . means(y, z) ⟶ level(y) < level(z)) ⟶ (∀(n : ℕ) . ∃(y : X) . Develops(means, x, y) ∧ level(x) + n ≤ level(y)) ∧ ¬(∃(bound : ℕ) . ∀(y : X) . Develops(means, x, y) ⟶ level(y) ≤ bound))
~~~

**范围**　后继和严格升序都须给定。若目的互为手段形成循环，就未必有这样的等级。

### 1254

反例　[`series_and_motive`](../../PhilosophyLean/HegelSpiritRight.lean#L3844)

可有两套行动方式。有回报时两者每次都做，撤去回报后第一种每次仍做，第二种每次都不做。仅凭有回报时的全部行动，判不出是否每逢有回报会做，无回报就不做。

~~~text
[history : (ℕ → 𝔹 → Prop) → ℕ → Prop ≔ λ(p : ℕ → 𝔹 → Prop) (t : ℕ) . p(t, true)] (∃(p, q : ℕ → 𝔹 → Prop) . (∀(n : ℕ) . history(p, n) ∧ history(q, n)) ∧ (∀(n : ℕ) . p(n, false) ∧ ¬q(n, false))) ∧ ¬Expresses(history, Mercenary)
~~~

**范围**　这是检查“唯一目的”的一种反事实要求。没有由依赖回报这一事实直接认定动机的道德价值。

## 为福利行事与生命陷于危险

[§§125–128，尤 §127 正文、说明，初印本 121–125 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P127>)

> ihre einfache Totalität

促进自己的或别人的福利，怎样同已有权利并立。个人生命在现实危险中与一项限量的财产权相冲突时，黑格尔提出紧急权，另以债务人维持生活的必要使用为例。

### 1255

反例　[`benefit_and_right`](../../PhilosophyLean/HegelSpiritRight.lean#L3861)

可给定完全相同的受益者表，让甲保持乙的全部原有权属或擅自改变它。一个合于不侵害要求，另一个不合，故只凭受益者表不能定。

~~~text
∀(X, A : 𝒰) (a, b : A) . b ≠ a ⟶ (∀(benefit : A → Prop) (x : X) . [before : X → Option(A) ≔ λ(x′ : X) . some(b)] [ok : (X → Option(A)) → Prop ≔ λ(after : X → Option(A)) . RespectsOthers(a, before, after, λ(x′ : X) . ⊥)] ∃(keep, take : X → Option(A)) . ok(keep) ∧ ¬ok(take) ∧ ¬Expresses(λ(x′ : X → Option(A)) . benefit, ok))
~~~

**范围**　利益和权属在此独立。没有把这类普通获益同生命危险放在同一位置。

### 1256

概念与条件　[`last_resort`](../../PhilosophyLean/HegelSpiritRight.lean#L3886)

对确实可行、能救命却未保全原权属的选择，本条救济条件成立恰好当有危险、损害有限且无另一可行救命又保全权属的办法。

~~~text
∀(C : 𝒰) (feasible, saves, respects, limited : C → Prop) (danger : Prop) (c : C) . feasible(c) ⟶ saves(c) ⟶ ¬respects(c) ⟶ (Relief(feasible, saves, respects, limited, danger, c) ↔ danger ∧ limited(c) ∧ ¬(∃(alternative : C) . feasible(alternative) ∧ saves(alternative) ∧ respects(alternative)))
~~~

**范围**　无兼顾选项以全域检验。损害有限和是否救得生命须各自查明，未规定一套实际裁量程序。

### 1257

例证　[`limited_injury`](../../PhilosophyLean/HegelSpiritRight.lean#L3901)

任取不同的甲乙两人。可以给两物的归属订两种规则，两者都不允许甲持有第一物。设危险既成，唯一的办法可行、能救命却不合原有权属，并以甲仍可持有某物表示侵害范围有限，则一种规则下许可救济，另一种不许可。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(u, v : (𝔹 → Option(A)) → Prop) . (∀(f : 𝔹 → Option(A)) . u(f) ⟶ f(false) ≠ some(a)) ∧ (∀(f : 𝔹 → Option(A)) . v(f) ⟶ f(false) ≠ some(a)) ∧ ([permitted : ((𝔹 → Option(A)) → Prop) → Prop ≔ λ(rule : (𝔹 → Option(A)) → Prop) . Relief(λ(x : 𝟙) . ⊤, λ(x : 𝟙) . ⊤, λ(x : 𝟙) . ⊥, λ(x : 𝟙) . CanHold(rule, a), ⊤, ⋆)] permitted(u) ∧ ¬permitted(v)))
~~~

**范围**　把不抹掉权利能力作为损害有限的检验。未衡量这件具体财物对物主的生活分量。

### 1258

推论　[`debtor_reserve`](../../PhilosophyLean/HegelSpiritRight.lean#L3917)

有一笔不超债额且留足生活需要的偿款，恰好当资产至少够维生。此时可付上限是所欠与预留后余额的较小者，足额偿付恰需资产兼够维生与还债。

~~~text
∀(assets, need, debt : ℕ) . ((∃(paid : ℕ) . Collectible(assets, need, debt, paid)) ↔ need ≤ assets) ∧ (need ≤ assets ⟶ ([most : ℕ ≔ min(debt, assets ∸ need)] Collectible(assets, need, debt, most) ∧ (∀(paid : ℕ) . Collectible(assets, need, debt, paid) ⟶ paid ≤ most) ∧ (most = debt ↔ need + debt ≤ assets)))
~~~

**范围**　容许付零。若连基本需要都不够，按这里“留足”的定义连零也不能成为满足方案。

### 1259

概念与条件　[`necessity_boundary`](../../PhilosophyLean/HegelSpiritRight.lean#L975)

若原权属未受尊重而损害有限，则按“尊重权属或生命有险且损害有限”这个判准，能否辩护只随生命是否有险而定。

~~~text
∀(title, life, loss : Prop) . ¬title ⟶ loss ⟶ (PropertyDefence(title, life, loss) ↔ life)
~~~

**范围**　较简的判准没有另查可行替代。不能省略本节其余关于冲突的分析。

### 1260

推论　[`collision_and_priority`](../../PhilosophyLean/HegelSpiritRight.lean#L3948)

若资产够维生却不足兼还全债，则无足额方案，但有低于债额的可还上限，且任何合条件方案达到最大恰好当数额等于它。

~~~text
∀(assets, need, debt : ℕ) . need ≤ assets ⟶ assets < need + debt ⟶ ¬(∃(paid : ℕ) . Collectible(assets, need, debt, paid) ∧ paid = debt) ∧ (∃(maxPay : ℕ) . Collectible(assets, need, debt, maxPay) ∧ maxPay < debt ∧ (∀(paid : ℕ) . Collectible(assets, need, debt, paid) ⟶ ((∀(other : ℕ) . Collectible(assets, need, debt, other) ⟶ other ≤ paid) ↔ paid = maxPay)))
~~~

**范围**　把维生列作硬约束，因此优先次序已明定。算式没有从财产概念推得这个次序。

## 主体对善的认可与客观法律的效力

[善与良心 §132 说明，初印本 126–129 页，对读 §§209–219](<https://www.hegel-system.de/de/werke/07/07-01.htm#P132>)

> als gut eingesehen werde

主体有权要求自己明白所认可者为善。进入客观行动领域，又有外在有效的法律以及知悉它的可能。下例借用先前的财产权争议，检验主体的认可与正确裁断的关系。

### 1261

概念与条件　[`judgment_and_publicity`](../../PhilosophyLean/HegelSpiritRight.lean#L3964)

可按所设条件裁断，恰好当判者能意欲自己的人格和恢复各人的权利，同时能由可见记录逐人判断权属。

~~~text
∀(A, Y : 𝒰) (i : A) (can : A → Aim(A) → Prop) (view : Holding(A) → Y) . Adjudicable(can, i, view) ↔ Available(can, i, personality(i)) ∧ (∀(b : A) . Available(can, i, restore(b))) ∧ PublicTitle(view)
~~~

**范围**　公示在这里专指权属可辨，尚未表现法律条文怎样公布、是否被读懂。

### 1262

反例　[`familiarity_and_validity`](../../PhilosophyLean/HegelSpiritRight.lean#L3980)

设物原归卖方所有，也由卖方持有。买卖双方不同，双方同意并已声明，标的可转让。现依约把所有权转给买方，仍由卖方持有。存在一条规则，只把物判给实际持有它的人。这条规则起初判对，转让后判错，单凭持有记录不能总是判出这条规则是否判对。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∃(rule : Option(A) → A → Prop) . (∀(f : Option(A)) (b : A) . rule(f, b) ↔ f = some(b)) ∧ Resolves(h, rule(hands(h))) ∧ ¬Resolves(k, rule(hands(k))) ∧ ¬Expresses(hands, λ(v : Holding(A)) . Resolves(v, rule(hands(v)))))
~~~

**范围**　同一个持有者在两次都有，适合那些事实的权利判断却变了。未否定持有有证据意义。

## 形式义务检验中已经假定的财产关系

[§§133–139，尤 §135 说明，初印本 129–137 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P135>)

> in der Bestimmung der Pflicht selbst

在论义务的规定性时黑格尔拿财产举例。要求所有人一同独占同一物，与任何人都不得破坏已经承认的他人权属，给出的条件不同。必先说明比较哪一种行为、以什么制度为起点。

### 1263

推论　[`two_tests`](../../PhilosophyLean/HegelSpiritRight.lean#L4008)

有两人时，同一物不能各为人人独有。每物有主和全无主却都可原封保持而合乎每人的不侵害检验。无人同意让出时，这一检验恰要求保留一切旧主的权属。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . ¬(∃(f : X → Option(A)) . ∀(i : A) . f(x) = some(i)) ∧ (∃(f : X → Option(A)) . Private(f) ∧ ForAllActors(f, f)) ∧ (∃(f : X → Option(A)) . Ownerless(f) ∧ ForAllActors(f, f)) ∧ (∀(f, g : X → Option(A)) . ForAllActors(f, g) ↔ (∀(y : X) (i : A) . f(y) = some(i) ⟶ g(y) = some(i))))
~~~

**范围**　两项检验的量词落点不同。第二项对无旧主之物没有约束，故无法独定应取何种制度。

### 1264

反例　[`shared_capacity`](../../PhilosophyLean/HegelSpiritRight.lean#L4031)

对任意相异的甲乙和任一物，可安排甲先取得该物再转让给乙的一段权属经过，使甲能以自身人格为目标，也可赞同两种只支持已有主张者的裁断。一判合权属且不支持甲，另一判不合权属却支持甲。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . ∃(h : Holding(A)) (can : A → Aim(A) → Prop) (u, v : A → Prop) . HistoryOfClaim(a, b, x, h) ∧ Available(can, a, personality(a)) ∧ Endorsable(can, a, u) ∧ Endorsable(can, a, v) ∧ (∀(j : A) . u(j) ⟶ Claim(h, j)) ∧ (∀(j : A) . v(j) ⟶ Claim(h, j)) ∧ Resolves(h, u) ∧ ¬Resolves(h, v) ∧ v(a) ∧ ¬u(a))
~~~

**范围**　可赞同只要求有能力意欲恢复所判给者的权利。没有把这种能力称作真实良心。

### 1265

推论　[`formal_duty`](../../PhilosophyLean/HegelSpiritRight.lean#L988)

若物本归别人、没有同意便改到自己名下，则尽管全无主和每物有主两种安排各可构造，此次变更不尊重他人。

~~~text
∀(A, X : 𝒰) (before, after : X → Option(A)) (a, b : A) (x : X) (consent : X → Prop) . before(x) = some(b) ⟶ b ≠ a ⟶ ¬consent(x) ⟶ after(x) = some(a) ⟶ (∃(title : X → Option(A)) . Ownerless(title)) ∧ (∃(title : X → Option(A)) . Private(title)) ∧ ¬RespectsOthers(a, before, after, consent)
~~~

**范围**　存在别的制度安排与在已给制度内的行为评价分别判断。本条不裁定康德全部论证。

## 自知不当和在别人面前装成正当

[§140 说明 a、b，初印本 137–140 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P140>)

> Heuchelei

行为人知道禁令，把所为同禁令相比，明白自己的行为是恶的。§140 b 另加上对外的表示，他把自己说成善良、虔敬。模型分记公开的表示和行为人自己已作的比较。

### 1266

推论　[`pretense_limits`](../../PhilosophyLean/HegelSpiritRight.lean#L4059)

在此定义下伪善必有坏良心，有坏良心却可没有伪善。只看实施、禁止、自我称许三项也不足判定伪善。

~~~text
(∀(d : Avowal) . Hypocrisy(d) ⟶ BadConscience(d)) ∧ (∃(d : Avowal) . BadConscience(d) ∧ ¬Hypocrisy(d)) ∧ ¬Expresses(λ(d : Avowal) . ⟨acts(d), ⟨prohibited(d), praises(d)⟩⟩, Hypocrisy)
~~~

**范围**　是否知道规则、有没有作比较仍可变化。比较由独立项表示，未要求它一定正确反映行为。

## 或然论中的好理由与良心的安稳

[§140 说明 c，初印本 140–141 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#A490>)

> die Autorität eines Theologen

或然论容许主体凭找到的一个好理由就安心行事。黑格尔举某位神学家的判断为例，即使明知其他神学家的意见相去甚远，这项根据也可派上用场。他还承认要求以理由为准尚有一丝客观性。下例把可找出的理由分别列在它们所支持的答复下。

### 1267

概念与条件　[`rival_authorities`](../../PhilosophyLean/HegelSpiritRight.lean#L4076)

在两个相反答案中，恰有一个能找到支持理由，恰好当至少有支持某答复的理由，又找不到分别支持两答复的理由。

~~~text
∀(I : 𝒰) (evidence : I → 𝔹 → Prop) . (∃(b : 𝔹) . Defensible(evidence, b) ∧ (∀(c : 𝔹) . Defensible(evidence, c) ⟶ c = b)) ↔ (∃(i : I) (b : 𝔹) . evidence(i, b)) ∧ ¬(∃(i, j : I) . evidence(i, true) ∧ evidence(j, false))
~~~

**范围**　允许同一项理由支持不同答复。这里只检验有理由支持的答复是否唯一。校记另列已知理由与实际采用的理由，回看第 140 页末跨到第 141 页的句子。

**相关校读证明**　[GPR.oneAnswerWrong](../companion/GPR.md#s4) · [GPR.defensibleAndSound](../companion/GPR.md#s5)

## 从行动中可取的一面到目的与手段的评价

[§140 说明 d，初印本 141–145 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#A490>)

> der Zweck heiligt die Mittel

黑格尔批评从行动中指出一点好处就把整个行动说成善的做法。再谈“目的使手段神圣”时，目的本身和某物作为它的手段的根据都须说明。

### 1268

推论　[`favorable_aspect`](../../PhilosophyLean/HegelSpiritRight.lean#L4096)

若每项行动都有某一正面且确有受禁者，则只问是否有正面会让全部通过、包括受禁者。再加任何限制，合并后的效力恰等于那条限制本身。

~~~text
∀(X, Y : 𝒰) (aspect : X → Y → Prop) (positive : Y → Prop) (forbidden : X → Prop) . (∀(x : X) . ∃(y : Y) . aspect(x, y) ∧ positive(y)) ⟶ (∃(x : X) . forbidden(x)) ⟶ ([passes : X → Prop ≔ λ(x : X) . ∃(y : Y) . aspect(x, y) ∧ positive(y)] (∀(x : X) . passes(x)) ∧ ¬(∀(x : X) . passes(x) ⟶ ¬forbidden(x)) ∧ (∀(restriction : X → Prop) (x : X) . passes(x) ∧ restriction(x) ↔ restriction(x)))
~~~

**范围**　所取正面可以因行动而异。没有从存在某一好处判定善的具体内容。

### 1269

反例　[`same_end_different_means`](../../PhilosophyLean/HegelSpiritRight.lean#L4108)

在两个同样救命的场合，有限侵害的一项手段可于别无选择时合乎前述紧急救济条件，却在有可行而保全权属的替代时不合。

~~~text
[available : 𝔹 → 𝔹 → Prop ≔ λ(spare, c : 𝔹) . c = false ∨ spare = true] [assessment : 𝔹 → Prop ≔ λ(spare : 𝔹) . Relief(available(spare), λ(x : 𝔹) . ⊤, λ(b : 𝔹) . b = true, λ(x : 𝔹) . ⊤, ⊤, false)] assessment(false) ∧ ¬assessment(true)
~~~

**范围**　只变更替代办法是否可用。此例借 §127 来试读手段问题，未断定一切手段都服从同一紧急标准。

## 确信与反讽

[§140 说明 e、f，初印本 145–153 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P140>)

> Überzeugung

把行为的效力系于自己的确信时，意见可以因人而异。下例进一步让判断相同，再与已经发生的关系核对。到了反讽一节，考察的是主体把自己所立的规定再次撤回的能力。

### 1270

概念与条件　[`conviction_and_error`](../../PhilosophyLean/HegelSpiritRight.lean#L4127)

至少有一人时，一套标准可与每个人对每一项的意见完全符合，恰好当任何一人认可一项就人人都认可该项。

~~~text
∀(A, X : 𝒰) (a : A) (opinion : A → X → Prop) . (∃(standard : X → Prop) . ∀(i : A) (x : X) . opinion(i, x) ↔ standard(x)) ↔ (∀(i, j : A) (x : X) . opinion(i, x) ⟶ opinion(j, x))
~~~

**范围**　可用其中一人的意见充任共同表。所得标准只是重现意见，亦可全体反对某项。

### 1271

例证　[`unanimous_mistake`](../../PhilosophyLean/HegelSpiritRight.lean#L4136)

任取相异的 a 和 b 以及任一标的 x，都可以安排 a 先占有 x 再转让给 b，人人对谁有权的判断都与同一套共同意见相合，却人人判错。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . ∃(h : Holding(A)) (opinion : A → A → Prop) . HistoryOfClaim(a, b, x, h) ∧ (∃(common : A → Prop) . ∀(i, j : A) . opinion(i, j) ↔ common(j)) ∧ (∀(i : A) . ¬Resolves(h, opinion(i))))
~~~

**范围**　正确与否按该次转让的实际权属另验。共同标准的来源要与一致性分开问。

### 1272

推论　[`reversal_and_authority`](../../PhilosophyLean/HegelSpiritRight.lean#L4150)

若主体能设某条规则不许的内容，则由一个已有内容出发仍能转到该项，不能说每一可达状态的每一内容都合规则。

~~~text
∀(A, X : 𝒰) (can : A → X → Prop) (a : A) (x, y : X) . can(a, y) ⟶ (∀(rule : X → Prop) . ¬rule(y) ⟶ ([start : Will(A, X) ≔ mk(a, some(x))] (∃(w : Will(A, X)) . Develops(Volition(can), start, w) ∧ content(w) = some(y)) ∧ ¬(∀(w : Will(A, X)) . Develops(Volition(can), start, w) ⟶ (∀(z : X) . content(w) = some(z) ⟶ rule(z)))))
~~~

**范围**　撤回和另立表达主体的能力。没有说因此就有权废除规则，也未假定原内容合规。

## 善的具体规定与良心的客观内容

[§141 及说明，初印本 153–155 页，接 §§142–145](<https://www.hegel-system.de/de/werke/07/07-01.htm#P141>)

> das substantielle Allgemeine der Freiheit

善还需要具体的规定，良心对自己的确信也需要客观内容。下例把二者简写为两张评价表，检验表项相同与实际裁断、实行的关系。

### 1273

反例　[`empty_agreement`](../../PhilosophyLean/HegelSpiritRight.lean#L4164)

对任意两不同项，可令善和确信处处相当且这两项都受肯定，找不到唯一一项可统摄所有同受肯定者为同一项。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(good, certainty : A → Prop) . (∀(i : A) . good(i) ↔ certainty(i)) ∧ good(a) ∧ certainty(a) ∧ good(b) ∧ certainty(b) ∧ ¬(∃(only : A) . ∀(i : A) . good(i) ⟶ certainty(i) ⟶ i = only))
~~~

**范围**　同外延不保证唯一实例。若本来容许多种善行，就没有必须唯一的要求。

### 1274

推论　[`realized_and_public`](../../PhilosophyLean/HegelSpiritRight.lean#L4174)

若各次行动所知恰与权属相合且权利所归者都有相应的固有变化，则能从资料逐人判定归责，恰好当有一种依据这些资料裁对每件权属的办法。

~~~text
∀(A, Y : 𝒰) (act : Holding(A) → Deed(A)) (view : Holding(A) → Y) . (∀(h : Holding(A)) (b : A) . knew(act(h), b) ↔ title(h) = some(b)) ⟶ (∀(h : Holding(A)) (b : A) . title(h) = some(b) ⟶ changed(act(h), b) ∧ inherent(act(h), b)) ⟶ ((∀(b : A) . Expresses(view, λ(h : Holding(A)) . Imputed(act(h), b))) ↔ Adjudicates(view))
~~~

**范围**　这里将善的客观内容限为认定并恢复权属，还先假定认识正确、实际发生。不能推广成所有伦理问题都可化作登记。

### 1275

推论　[`practice_required`](../../PhilosophyLean/HegelSpiritRight.lean#L1001)

若所知恰与善相合，则可归责的所为恰好实现全部善，等价于每项善都实际发生且是行动的固有内容。

~~~text
∀(X : 𝒰) (d : Deed(X)) (good : X → Prop) . (∀(x : X) . knew(d, x) ↔ good(x)) ⟶ (Realised(d, good) ↔ (∀(x : X) . good(x) ⟶ changed(d, x) ∧ inherent(d, x)))
~~~

**范围**　所知相合只替归责条件补了一项。没有证明知道善即会去做。

## 活的善在自我意识中的知识、意愿和行动

[第三篇，伦理 §§142–146，初印本 156–158 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P142>)

> als das lebendige Gute

善在自我意识中有知识和意愿，通过行动获得现实性。下例把意愿和实行记在各自的承担者名下，分别试验两者分属不同成员以及成员离开的情形。

### 1276

推论　[`shared_actuality`](../../PhilosophyLean/HegelSpiritRight.lean#L4470)

假定各人就自己意欲之事，所知恰与善相合。有人意愿且可归于此人所为的项目恰为善，等价于每项善都有同一人意愿它并使之作为固有变化发生。

~~~text
∀(A, X : 𝒰) (d : A → Deed(X)) (wills : A → X → Prop) (good : X → Prop) . (∀(i : A) (x : X) . wills(i, x) ⟶ (knew(d(i), x) ↔ good(x))) ⟶ ((∀(x : X) . Practised(d, wills, x) ↔ good(x)) ↔ (∀(x : X) . good(x) ⟶ (∃(i : A) . wills(i, x) ∧ changed(d(i), x) ∧ inherent(d(i), x))))
~~~

**范围**　每项可以由不同的人担当。但在同一项上须联结意愿和实行。全无意欲之物上的所知不受限。

### 1277

反例　[`separate_witnesses_fail`](../../PhilosophyLean/HegelSpiritRight.lean#L4486)

即使两人都知道一项，有人意欲它，也有人可就它归责，仍可无人既意欲又亲自实现。

~~~text
∀(X : 𝒰) (x : X) . ∃(d : 𝔹 → Deed(X)) (wills : 𝔹 → X → Prop) . (∀(i : 𝔹) . knew(d(i), x)) ∧ (∃(i : 𝔹) . wills(i, x)) ∧ (∃(i : 𝔹) . Imputed(d(i), x)) ∧ ¬Practised(d, wills, x)
~~~

**范围**　愿与行的两个见证未必相同。未将分工协作的集体行动并入这项单人判准。

### 1278

概念与条件　[`survives_one_absence`](../../PhilosophyLean/HegelSpiritRight.lean#L4498)

给定至少一名成员，不论剔除谁的意愿资格该项都仍有人愿而实行，恰好当已有两位不同的人各自愿且实行。

~~~text
∀(A, X : 𝒰) (inst : DecidableEq(A)) (i₀ : A) (d : A → Deed(X)) (wills : A → X → Prop) (x : X) . (∀(absent : A) . Practised(d, λ(i : A) (y : X) . wills(i, y) ∧ i ≠ absent, x)) ↔ (∃(i, j : A) . i ≠ j ∧ (wills(i, x) ∧ Imputed(d(i), x)) ∧ wills(j, x) ∧ Imputed(d(j), x))
~~~

**范围**　只撤一个候选的资格，余人行动不连带改变。若人们互相依赖，离开一人会影响另一人，这还需要新条件。

## 义务的拘束与自由

[§§148–150，初印本 158–162 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P149>)

> Als Beschränkung kann die bindende Pflicht

义务限制的是抽象任意和未受规定的冲动。黑格尔同时考察个人在伦理生活中由此获得的自由。下例把日常条件下通行的义务同异常冲突中的个案裁断分开。

### 1279

概念与条件　[`secure_uses`](../../PhilosophyLean/HegelSpiritRight.lean#L4519)

用同一域给人和各自专用项编号，人人能用自己的项且别人不能用它，恰好当许可关系只把每个人连到自己的编号。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (allowed : A → A → Prop) . (∀(a : A) . Secure(allowed, a)) ↔ (∀(i, x : A) . allowed(i, x) ↔ i = x)
~~~

**范围**　安全在此取专用意义。不涉及共有或人人都能享受的公共服务。

### 1280

例证　[`restriction_and_freedom`](../../PhilosophyLean/HegelSpiritRight.lean#L4537)

改由人人随便用为各人专用，可达决定缩少，乙不能再选甲那一项，却使人人的专用有保障，原先甲没有这种保障。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (a, b : A) . a ≠ b ⟶ ([openUse : A → A → Prop ≔ λ(x, x′ : A) . ⊤] [restricted : A → A → Prop ≔ λ(i, x : A) . i = x] (∀(i : A) (v : Will(A, A)) . Reach(restricted, i, v) ⟶ Reach(openUse, i, v)) ∧ (Reach(openUse, b, mk(b, some(a))) ∧ ¬Reach(restricted, b, mk(b, some(a)))) ∧ (∀(i : A) . Secure(restricted, i)) ∧ ¬Secure(openUse, a))
~~~

**范围**　通过一种特定配置展示限制和保障如何并存。未断言任何限制都增加自由。

### 1281

例证　[`ordinary_collision`](../../PhilosophyLean/HegelSpiritRight.lean#L4552)

从两灯全暗开始，交替开关可使每个单项目标各自实现，却不能使它们一同实现。改用联动开关便能同亮。

~~~text
[goals : List(𝔹) ≔ true ∷ false ∷ []] [start : 𝔹 × 𝔹 ≔ ⟨false, false⟩] (∀(x : 𝔹) . x ∈ goals ⟶ Executable(switchLamp, lit, ⋆, x ∷ [], start)) ∧ ¬Executable(switchLamp, lit, ⋆, goals, start) ∧ Executable(Both, lit, ⋆, goals, start)
~~~

**范围**　借日常操作检查冲突是否依赖现有手段。没有借此代替 §150 的德性论。

## 风俗、习惯与主体的认同

[§§151–154，初印本 162–163 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P151>)

> die Gewohnheit

伦理在个人通常的行动方式中成为风俗。为检验稳定性，须区分每次所见都合宜、从此能继续合宜以及行动者认可其内容。

### 1282

概念与条件　[`stable_practice`](../../PhilosophyLean/HegelSpiritRight.lean#L4573)

从当前状态能到达之处全合宜，恰好当有一种倾向在当前成立、随每一步都保持、且凡具有它的状态都合宜。

~~~text
∀(W : 𝒰) (step : W → W → Prop) (proper : W → Prop) (w : W) . After(step, proper, w) ↔ (∃(disposition : W → Prop) . disposition(w) ∧ ClosedUnder(step, disposition) ∧ (∀(v : W) . disposition(v) ⟶ proper(v)))
~~~

**范围**　可取从当前可达的范围作这种倾向。这样表示的是稳定条件，尚未描述经习惯养成的过程。

### 1283

反例　[`no_finite_test`](../../PhilosophyLean/HegelSpiritRight.lean#L4582)

任给有限截止时刻，两种历程到这里可以次次合宜，由此以后却一种一直合宜、另一种做不到。

~~~text
∀(n : ℕ) . [advance : ℕ → ℕ → Prop ≔ λ(i, j : ℕ) . j = i + 1] ∃(p, q : ℕ → Prop) . (∀(t : ℕ) . t ≤ n ⟶ p(t) ∧ q(t)) ∧ After(advance, p, n) ∧ ¬After(advance, q, n)
~~~

**范围**　时间按自然数递增。观察长度可以任给，反例也随长度重选。

### 1284

反例　[`conformity_not_endorsement`](../../PhilosophyLean/HegelSpiritRight.lean#L4592)

只一名行动者时，可使每一时刻的可归责结果都恰合所给的善，仍不能由这串记录读出该人是否也意欲并实行它。

~~~text
∀(X : 𝒰) (x : X) . [d : 𝟙 → Deed(X) ≔ λ(x′ : 𝟙) . mk(λ(y : X) . y = x, λ(x′′ : X) . ⊤, λ(y : X) . y = x)] [series : (𝟙 → X → Prop) → ℕ → 𝟙 → Deed(X) ≔ λ(x′ : 𝟙 → X → Prop) (x′′ : ℕ) . d] (∀(w : 𝟙 → X → Prop) (t : ℕ) . Realised(series(w, t, ⋆), λ(y : X) . y = x)) ∧ ¬Expresses(series, λ(w : 𝟙 → X → Prop) . Practised(d, w, x))
~~~

**范围**　记录保留变化、固有性和知道，没记意愿。只要允许意愿独立变化，就会留下此缺口。

## 伦理关系中权利与义务的统一

[§155，初印本 164 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P155>)

> Pflicht und Recht in Eins

§155 把权利和义务归于同一伦理关系。下例另用他人对我负有义务表示我有一项权利，检查这一写法是否要求同一对人彼此直接负有义务。

### 1285

推论　[`common_membership`](../../PhilosophyLean/HegelSpiritRight.lean#L1017)

若负有义务的双方都是成员且每名成员都有权利也有义务，则对任一人有权利恰好当有义务。

~~~text
∀(A : 𝒰) (owes : A → A → Prop) (member : A → Prop) . (∀(a, b : A) . owes(a, b) ⟶ member(a) ∧ member(b)) ⟶ (∀(a : A) . member(a) ⟶ HasRight(owes, a)) ⟶ (∀(a : A) . member(a) ⟶ HasDuty(owes, a)) ⟶ (∀(a : A) . HasRight(owes, a) ↔ HasDuty(owes, a))
~~~

**范围**　大部分内容由成员假设给出。没有要求两者对象、内容、数额相同。

### 1286

推论　[`circulation`](../../PhilosophyLean/HegelSpiritRight.lean#L4609)

若每一项有向义务都能沿若干项义务从受益人走回义务人，则任给一人，有权利恰好当他也有义务。

~~~text
∀(A : 𝒰) (r : A → A → Prop) . Returnable(r) ⟶ (∀(a : A) . HasRight(r, a) ↔ HasDuty(r, a))
~~~

**范围**　允许经其他人回到起点。这里的连通是一个充分条件，未称为唯一安排。

### 1287

例证　[`indirect_return`](../../PhilosophyLean/HegelSpiritRight.lean#L4631)

三人各向下一人负有义务成环，人人有权利恰好也有义务，可是每项直接义务都没有反向那一项。

~~~text
[r : Three → Three → Prop ≔ λ(i, j : Three) . next(i) = j] Returnable(r) ∧ (∀(i : Three) . HasRight(r, i) ↔ HasDuty(r, i)) ∧ (∀(i, j : Three) . r(i, j) ⟶ ¬r(j, i))
~~~

**范围**　反驳把同一个人身上权利义务的并存加强为每对人间逐项互负。

### 1288

反例　[`scope_without_return`](../../PhilosophyLean/HegelSpiritRight.lean#L4648)

可有四个位置，每人都既受益又有所负，却有一项义务从受益方无路走回负担方。

~~~text
[r : 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop ≔ λ(i, j : 𝔹 × 𝔹) . j = ⟨π₁(i), notᵦ(π₂(i))⟩ ∨ π₁(i) = false ∧ π₁(j) = true] (∀(i : 𝔹 × 𝔹) . HasRight(r, i) ↔ HasDuty(r, i)) ∧ ¬Returnable(r)
~~~

**范围**　两组各在内部互通，组间只通一向。上一条的回行条件并非必需。

## 家庭统一解体时凸显的成员权利

[家庭 §§158–160、163–164，初印本 166–172 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P159>)

> auf dem Grund der Familieneinheit

家庭成员在家庭生活中的地位，到家庭关系分解时才会以分立权利要求的形式突出。家庭本身如何成立也要看意愿怎样公开表达并得到承认。

### 1289

推论　[`member_and_claim`](../../PhilosophyLean/HegelSpiritRight.lean#L4678)

财物归家庭且某人是成员时，他在其中有份而无个人独占权。对给定正额，未分离时没有单独请求，进入分离状态则有。

~~~text
∀(A : 𝒰) (h : Holding(Owner(A))) (kin : A → Prop) (a : A) . title(h) = some(household(kin)) ⟶ kin(a) ⟶ (∀(due : ℕ) . 0 < due ⟶ Share(h, a) ∧ title(h) ≠ some(person(a)) ∧ ¬SeparateClaim(h, a, ⊥, due) ∧ SeparateClaim(h, a, ⊤, due))
~~~

**范围**　分离开关和正额是请求条件的定义项。没有算出具体某人的应得数目。

### 1290

推论　[`no_household_by_exchange`](../../PhilosophyLean/HegelSpiritRight.lean#L4694)

若起初是个人所有，每次转让又只在个人间进行，则有限次后仍属个人，没有任何成员以家庭共有方式有份。

~~~text
∀(A : 𝒰) (h, k : Holding(Owner(A))) . PersonallyOwned(h) ⟶ Develops(BetweenPersons, h, k) ⟶ PersonallyOwned(k) ∧ (∀(i : A) . ¬Share(k, i))
~~~

**范围**　模型给家庭和个人不同的权属形式。个人交换始终不产生家庭这一点，取决于限制了所许步骤。

### 1291

推论　[`declaration_and_confirmation`](../../PhilosophyLean/HegelSpiritRight.lean#L4716)

在所给不同双方转让而卖方仍持有的情形中，权属已归买方。可给同一份合意配上家庭和共同体确认使仪式齐备，却不能只凭合意记录判定仪式是否齐备。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ title(k) = some(buyer(d)) ∧ hands(k) ≠ title(k) ∧ (∃(c : Ceremony(A)) . pair(c) = d ∧ Solemn(c)) ∧ ¬Expresses(pair, Solemn[A:=A])
~~~

**范围**　§164 以契约的说定作比较。仪式借用合意资料，不把婚姻本身当作物的买卖。

## 黑格尔对男女在家庭内外职分的分派

[§§165–166，参 §§171、177，初印本 172–174 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P166>)

> die für sich seiende persönliche Selbständigkeit

§166 把面向外部的活动归给男子，把维系家庭内的统一归给女子，§171 又指定丈夫对外代表家庭。以下只保留两项职分有别的条件，检验这项条件对具体分派的约束。

### 1292

例证　[`roles_not_assigned`](../../PhilosophyLean/HegelSpiritRight.lean#L4732)

把两人和两职各只取两个值，若二人任职不同，则分派或照原编号或正好反转，两种都能满足差异要求。

~~~text
(∀(r : 𝔹 → 𝔹) . Complementary(r) ⟶ (∀(b : 𝔹) . r(b) = b) ∨ (∀(b : 𝔹) . r(b) = notᵦ(b))) ∧ (∃(r : 𝔹 → 𝔹) . Complementary(r) ∧ r(false) = false) ∧ (∃(r : 𝔹 → 𝔹) . Complementary(r) ∧ r(false) = true)
~~~

**范围**　只检验互异所能决定的事。二人两职是对原推理的一次限制性检验，没有证明角色天然如此区分。

## 专一性、结合和亲属关系

[§§167–168，另见 §§158、172，初印本 174–175、177 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P167>)

> Die Ehe ist wesentlich Monogamie

黑格尔由人格的排他单一性谈一夫一妻，又由两方的自由结合谈出身有别。若只写全心交付、相互关系和家庭分立，还要补哪些约束。

### 1293

推论　[`exclusive_moment`](../../PhilosophyLean/HegelSpiritRight.lean#L4751)

若至少有一项对同一给与者至多有一个接受者，那么该人把全部都给乙又全给丙时，乙丙必为同一人。

~~~text
∀(A, X : 𝒰) (gives : A → A → X → Prop) (a, b, c : A) . (∃(x : X) . ∀(i, j : A) . gives(a, i, x) ⟶ gives(a, j, x) ⟶ i = j) ⟶ Entire(gives, a, b) ⟶ Entire(gives, a, c) ⟶ b = c
~~~

**范围**　排他性由某一项的唯一性给出。这里没有从人格的定义推出存在这种项。

### 1294

反例　[`reciprocity_without_exclusivity`](../../PhilosophyLean/HegelSpiritRight.lean#L4758)

有三个不同的人和至少一项内容时，可以一切全体给与都相互、无人给自己，而甲对乙丙都给出全部，且没有一项要求甲的接受者唯一。

~~~text
∀(A, X : 𝒰) (a, b, c : A) . a ≠ b ⟶ a ≠ c ⟶ b ≠ c ⟶ (∀(x : X) . ∃(gives : A → A → X → Prop) . (∀(i, j : A) . Entire(gives, i, j) ⟶ Entire(gives, j, i)) ∧ Entire(gives, a, b) ∧ Entire(gives, a, c) ∧ (∀(i : A) . ¬Entire(gives, i, i)) ∧ ¬(∃(y : X) . ∀(i, j : A) . gives(a, i, y) ⟶ gives(a, j, y) ⟶ i = j))
~~~

**范围**　完全互惠仍未推出专一。例子只查取值关系，没有为具体婚制给出结论。

### 1295

概念与条件　[`origins_and_kinship`](../../PhilosophyLean/HegelSpiritRight.lean#L4773)

不同出身者沿亲属关系都到不了同一项，恰好当每一步亲属联系都不改变所记出身。

~~~text
∀(A, F : 𝒰) (home : A → F) (kin : A → A → Prop) (inst : DecidableEq(F)) . (∀(i, j : A) . home(i) ≠ home(j) ⟶ ¬(∃(z : A) . Develops(kin, i, z) ∧ Develops(kin, j, z))) ↔ (∀(i, j : A) . kin(i, j) ⟶ home(i) = home(j))
~~~

**范围**　零步也可到自身。“同一项”若作共同祖先，关系须按上溯取向，家属编号还须代代不变。

### 1296

反例　[`separate_but_related`](../../PhilosophyLean/HegelSpiritRight.lean#L4791)

只要有两个不同的家庭编号，就可以两人家庭有别而所记亲代相同。

~~~text
∀(F : 𝒰) (f, g : F) . f ≠ g ⟶ (∃(home : 𝔹 → F) (parent : 𝔹 → ℕ) . home(false) ≠ home(true) ∧ parent(false) = parent(true) ∧ ¬(∀(i, j : 𝔹) . home(i) ≠ home(j) ⟶ ¬(parent(i) = parent(j))))
~~~

**范围**　以一个亲代编号为见证。所属家庭不同不足以排除亲属联系。

## 家庭的共同财产、丈夫的管理权与子女的养育要求

[§§158–159、169–174，初印本 175–178 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P171>)

> Die Familie als rechtliche Person

§171 指定丈夫作为家长对外代表家庭，主要承担取得、处分和管理家产的职责。家产属于家庭共有。§174 明说子女有权从共同家产获得养育和教育。下例另给具体的金额，核算各项开支能否并存。

### 1297

推论　[`family_estate`](../../PhilosophyLean/HegelSpiritRight.lean#L1038)

权属既归某家庭，则它的每名成员都有一份却不以个人身份独有。

~~~text
∀(A : 𝒰) (m : A → Prop) (h : Holding(Owner(A))) . title(h) = some(household(m)) ⟶ (∀(a : A) . m(a) ⟶ Share(h, a) ∧ title(h) ≠ some(person(a)))
~~~

**范围**　家庭登记与个人登记按不同构造表示。份额大小与是否立刻可请求，均未写入。

### 1298

概念与条件　[`provision_boundary`](../../PhilosophyLean/HegelSpiritRight.lean#L4804)

一定另项开支下仍能安排足额的生活和教育费用，恰好当家产至少够两项合计且另项开支不超过预留后的余额。

~~~text
∀(estate, support, schooling, spent : ℕ) . Provides(estate, support, schooling, spent) ↔ support + schooling ≤ estate ∧ spent ≤ estate ∸ (support + schooling)
~~~

**范围**　费用按自然数相加。先检验够不够，避免把截减到零误读成够而无余。

### 1299

推论　[`power_and_claim`](../../PhilosophyLean/HegelSpiritRight.lean#L4814)

若家长和孩子同属这个财产所属的家庭，生活教育所需为正且不超家产，则孩子有份、家长并非独有。另项开支在财产之内既有能留足的数也有留不足的数。

~~~text
∀(A : 𝒰) (h : Holding(Owner(A))) (kin : A → Prop) (head, child : A) . title(h) = some(household(kin)) ⟶ kin(head) ⟶ kin(child) ⟶ (∀(estate, support, schooling : ℕ) . support + schooling ≤ estate ⟶ 0 < support + schooling ⟶ Share(h, child) ∧ title(h) ≠ some(person(head)) ∧ (∃(paid : ℕ) . paid ≤ estate ∧ Provides(estate, support, schooling, paid)) ∧ (∃(paid : ℕ) . paid ≤ estate ∧ ¬Provides(estate, support, schooling, paid)))
~~~

**范围**　当家人不超支仍可能影响子女受养的权利。没有推出如何分配管理职位。

### 1300

推论　[`care_limited`](../../PhilosophyLean/HegelSpiritRight.lean#L4828)

若可要求孩子承担的服务都属共同家事，又有能做却不属家事的工作，就不能认为能做的全都应做。

~~~text
∀(X : 𝒰) (due, common : X → Prop) . (∀(x : X) . due(x) ⟶ common(x)) ⟶ (∀(able : X → Prop) . (∃(x : X) . able(x) ∧ ¬common(x)) ⟶ ¬(∀(x : X) . able(x) ⟶ due(x)))
~~~

**范围**　以共同照料限定服务请求，只给出必要条件。不是每件家事都已被指定给孩子。

## 教育、分离与另立家庭

[§§175–177，初印本 179–181 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P175>)

> Die Kinder sind an sich Freie

教育以子女自由独立为指向。成年带来的独立、夫妻疏离时家庭解体与另立财产的可能各有条件。§176 对疏离的判断另求第三方，不宜把当下一次争执当作终局。

### 1301

推论　[`formation_and_departure`](../../PhilosophyLean/HegelSpiritRight.lean#L4836)

若沿变化一直符合原来的准备条件，从初态走到后来一态时新得设定一项目标的能力，则后来仍持续符合条件；从相应的未决定状态出发，先前不能定此目标，后来可以。

~~~text
∀(A, X, F : 𝒰) (step : X → X → Prop) (ready : X → Prop) (a : A) (x, y : X) . After(step, ready, x) ⟶ Develops(step, x, y) ⟶ (∀(can : X → A → F → Prop) (goal : F) . ¬can(x, a, goal) ⟶ can(y, a, goal) ⟶ After(step, ready, y) ∧ ¬Develops(Volition(can(x)), mk(a, none), mk(a, some(goal))) ∧ Develops(Volition(can(y)), mk(a, none), mk(a, some(goal))))
~~~

**范围**　能力的增加是前提，未从原来的合宜状态自动推出成年或离家。

### 1302

反例　[`estrangement_test`](../../PhilosophyLean/HegelSpiritRight.lean#L4853)

任给一段有限观察，两段历程可在这段中都一直疏离，一种始终如此，一种终会结束。只依这段资料的判法无法收进所有前者又排除所有后者。

~~~text
∀(n : ℕ) . ∃(p, q : ℕ → Prop) . (∀(t : ℕ) . t ≤ n ⟶ p(t) ∧ q(t)) ∧ Complete(p) ∧ Temporary(q) ∧ ¬(∃(judge : (ℕ → Prop) → Prop) . (∀(u, v : ℕ → Prop) . (∀(t : ℕ) . t ≤ n ⟶ (u(t) ↔ v(t))) ⟶ judge(u) ⟶ judge(v)) ∧ (∀(u : ℕ → Prop) . Complete(u) ⟶ judge(u)) ∧ (∀(v : ℕ → Prop) . Temporary(v) ⟶ ¬judge(v)))
~~~

**范围**　“彻底”强取为所有时刻都如此，暂时强取为以后全无。原文没有用无限期监测定义婚姻破裂。

### 1303

例证　[`possible_new_estate`](../../PhilosophyLean/HegelSpiritRight.lean#L4868)

若原财产归该家庭，且甲是其成员，则就每一给定的物，甲在家产中有份，把该物另设为无人持有的无主物、甲意欲取得且取得条件获准，可以使这件物归甲个人。也有一条从该无主状态出发的允许历程，结尾仍无权属。

~~~text
∀(A, X : 𝒰) (h : Holding(Owner(A))) (kin : A → Prop) (a : A) . title(h) = some(household(kin)) ⟶ kin(a) ⟶ (∀(x : X) . [free : Holding(Owner(A)) ≔ Holding.mk(none, none)] [step : Holding(Owner(A)) → Prop ≔ Acquisition(free, Will.mk(person(a), some(x)), x, ⊤)] Share(h, a) ∧ (∃(k : Holding(Owner(A))) . step(k) ∧ title(k) = some(person(a))) ∧ (∃(k : Holding(Owner(A))) . Develops(λ(u, v : Holding(Owner(A))) . u = free ∧ step(v), free, k) ∧ title(k) = none))
~~~

**范围**　最后可以零步不取。表明取得许可不等于必然取得，不是声称取得以后权属会无故消失。

### 1304

推论　[`emancipation`](../../PhilosophyLean/HegelSpiritRight.lean#L1047)

若家庭财产中有某成员一份，而他以个人身份就另一无主物定意，表示可见，则旧物仍无个人独有权，新物可归私人。

~~~text
∀(A, X : 𝒰) (m : A → Prop) (h : Holding(Owner(A))) . title(h) = some(household(m)) ⟶ (∀(a : A) . m(a) ⟶ (∀(w : Will(Owner(A), X)) . self(w) = person(a) ⟶ (∀(newThing : Holding(Owner(A))) . title(newThing) = none ⟶ (∀(x : X) . Share(h, a) ∧ title(h) ≠ some(person(a)) ∧ (∃(k : Holding(Owner(A))) . Acquisition(newThing, determine(abstractFrom(w), x), x, ⊤, k) ∧ title(k) = some(person(a)))))))
~~~

**范围**　两份记录分别考查。以独立行动者出场是条件，没有推导法定成年年龄。

## 继承中的共同所有与遗嘱裁量

[§§178–180 及说明，初印本 181–185 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P180>)

> zu selbständigen rechtlichen Personen

父母死亡后遗产的去向，不能略过家庭成员原来就有的关系。若保障一定底额又让立遗嘱者保留裁量，两者在什么数额条件下可并存。底额的设置用于试验。

### 1305

推论　[`shared_or_vacant`](../../PhilosophyLean/HegelSpiritRight.lean#L4881)

若一人已在家产中有份，则任何后来者不能按无主物规则取得。若抹掉权属而保留手中持有的情况，则同一个人可以依这套规则取得。

~~~text
∀(A, X : 𝒰) (h : Holding(Owner(A))) (a : A) . Share(h, a) ⟶ (∀(stranger : A) (x : X) . ¬(∃(k : Holding(Owner(A))) . Acquisition(h, Will.mk(person(stranger), some(x)), x, ⊤, k)) ∧ (∃(k : Holding(Owner(A))) . Acquisition(Holding.mk(none, hands(h)), Will.mk(person(stranger), some(x)), x, ⊤, k) ∧ title(k) = some(person(stranger))))
~~~

**范围**　后一情形是删去原有权属所造的对照。没有把死亡直接定义成物归无主。

### 1306

概念与条件　[`room_for_discretion`](../../PhilosophyLean/HegelSpiritRight.lean#L4900)

把全部财产分给两名继承人且各不少于同一底额，有一种可行分法恰好当财产不少于两倍底额。

~~~text
∀(estate, floor : ℕ) . (∃(x : ℕ) . PermittedDivision(estate, floor, x)) ↔ 2 · floor ≤ estate
~~~

**范围**　刚好两倍时有分法，未必有选择。没有假定原书给出这样的份额标准。

### 1307

概念与条件　[`different_bequests`](../../PhilosophyLean/HegelSpiritRight.lean#L4909)

在上述两人等底额条件下，至少有两种不同可行分配，恰好当财产严格大于两倍底额。

~~~text
∀(estate, floor : ℕ) . (∃(x, y : ℕ) . PermittedDivision(estate, floor, x) ∧ PermittedDivision(estate, floor, y) ∧ x ≠ y) ↔ 2 · floor < estate
~~~

**范围**　按第一人的所得区分分法，全部分完时另一人所得随之确定。

### 1308

推论　[`excluded_heir`](../../PhilosophyLean/HegelSpiritRight.lean#L4919)

若底额为正，无论家产多少，全给第一人或使第一人分文不得都不合条件。

~~~text
∀(floor : ℕ) . 0 < floor ⟶ (∀(estate : ℕ) . ¬PermittedDivision(estate, floor, estate) ∧ ¬PermittedDivision(estate, floor, 0))
~~~

**范围**　家产不足时连分法都没有。所证为排除两端，并未同时证明有可行方案。

### 1309

概念与条件　[`equality_and_unique_choice`](../../PhilosophyLean/HegelSpiritRight.lean#L4927)

若所许两人分配都用尽家产且互换二人仍可行，则至多有一种分配，恰好当每一可行分配都均等。

~~~text
∀(estate : ℕ) (allowed : ℕ → ℕ → Prop) . (∀(x, y : ℕ) . allowed(x, y) ⟶ x + y = estate) ⟶ (∀(x, y : ℕ) . allowed(x, y) ⟶ allowed(y, x)) ⟶ ((∀(x, y, u, v : ℕ) . allowed(x, y) ⟶ allowed(u, v) ⟶ x = u ∧ y = v) ↔ (∀(x, y : ℕ) . allowed(x, y) ⟶ x = y))
~~~

**范围**　无可行分配时两边也成立。互换不改许可本身并不足以指定均分。

## 由一个家庭到许多家庭

[§181，初印本 185–186 页，参 §§157、172、177](<https://www.hegel-system.de/de/werke/07/07-01.htm#P181>)

> in eine Vielheit von Familien

人格独立使家庭分出为多个家庭。在成员和家产上如何看出两家已有各自的关系，是进到市民社会之前的一项局部试验。

### 1310

推论　[`distinct_households`](../../PhilosophyLean/HegelSpiritRight.lean#L4943)

若某人为第一家成员却不属第二家，两项财产各归其家，则权属不同，他在前项有份、在后项无份。

~~~text
∀(A : 𝒰) (first, second : A → Prop) (a : A) . first(a) ⟶ ¬second(a) ⟶ (∀(old, new : Holding(Owner(A))) . title(old) = some(household(first)) ⟶ title(new) = some(household(second)) ⟶ title(old) ≠ title(new) ∧ Share(old, a) ∧ ¬Share(new, a))
~~~

**范围**　用成员集合辨认家庭。并不要求两家成员全不相交，也未由此推出完整的市民社会关系。

## 需要体系中的普遍依赖与实际供给

[市民社会 §§182–185，初印本 187–188 页，对读 §§195、243–245](<https://www.hegel-system.de/de/werke/07/07-01.htm#P183>)

> Der selbstsüchtige Zweck

个人追求自己的满足须通过他人的活动。下例把不能自行生产的所需品同各生产者连接起来，检验依赖的范围，并分别记录消费者和生产者需要的满足。

### 1311

概念与条件　[`extent_of_dependence`](../../PhilosophyLean/HegelSpiritRight.lean#L4970)

由任何人沿依赖都能走到任何人，恰好当每个非空且把成员所依赖的生产者都包括进来的群体已经包含所有人。

~~~text
∀(A, X : 𝒰) (need, make : A → X → Prop) . (∀(i, j : A) . Develops(Source(need, make), i, j)) ↔ (∀(s : A → Prop) . (∃(i : A) . s(i)) ⟶ ClosedUnder(Source(need, make), s) ⟶ (∀(j : A) . s(j)))
~~~

**范围**　把普遍依赖读得很强，要求全域相通。若原意只是人人都离不开别人，此条件过强。

### 1312

反例　[`two_markets`](../../PhilosophyLean/HegelSpiritRight.lean#L4982)

四人可各有需要他人之物且所需都有人制造，每条依赖也能绕回。仍可分为两个市场，不能处处相通。

~~~text
[need : 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop ≔ λ(i, x : 𝔹 × 𝔹) . partner(i) = x] [make : 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop ≔ λ(i, x : 𝔹 × 𝔹) . i = x] (∀(i : 𝔹 × 𝔹) . Supplied(need, make, i) ∧ (∃(x : 𝔹 × 𝔹) . need(i, x) ∧ ¬make(i, x))) ∧ Returnable(Source(need, make)) ∧ ¬(∀(i, j : 𝔹 × 𝔹) . Develops(Source(need, make), i, j))
~~~

**范围**　每一组内部两人相互供给，组间没有依赖。这已足以区分互有所需与全域相通。

### 1313

例证　[`plenty_with_want`](../../PhilosophyLean/HegelSpiritRight.lean#L5011)

任给种数，可让甲所需都有来源，且前述任意多类需要都由乙生产，乙自己却有一项需要没有供给。

~~~text
∀(n : ℕ) . ∃(need, make : 𝔹 → ℕ → Prop) . Supplied(need, make, true) ∧ (∀(k : ℕ) . k < n ⟶ need(true, k + 1) ∧ make(false, k + 1)) ∧ need(false, 0) ∧ ¬Supplied(need, make, false)
~~~

**范围**　产品种类可任意多，没有测算总财富或收入。也未把一项缺失直接说成贫民阶层的形成。

## 需要因模仿和寻求新手段而增殖

[需要的体系 §§189–195，初印本 194–198 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P192>)

> Die Bedürfnisse und die Mittel

他人已经有的需要、手段和占有的方式都成了我面对的东西。模仿能将已有需要带给别人，原有目的又可带出对新手段的需要。把人和所需对象都记下来，便能追查两条路径。

### 1314

概念与条件　[`need_and_imitation`](../../PhilosophyLean/HegelSpiritRight.lean#L5033)

从甲对物 x 的需要发展到乙对物 y 的需要，恰好既能循模仿关系从被模仿者一端由甲走到乙，又能沿手段联系从 x 走到 y。两条路径都容许零步。

~~~text
∀(A, X : 𝒰) (copies : A → A → Prop) (means : X → X → Prop) (a, b : A) (x, y : X) . Develops(Demand(copies, means), ⟨a, x⟩, ⟨b, y⟩) ↔ Develops(λ(i, j : A) . copies(j, i), a, b) ∧ Develops(means, x, y)
~~~

**范围**　两种步骤各次只动一项，且彼此不设门槛。因此可分开完成，再把两段接上。

### 1315

推论　[`new_kinds`](../../PhilosophyLean/HegelSpiritRight.lean#L5054)

若需要一项还能引出编号恰加一的手段，同一人从零号可进到任何正编号。若只有模仿而无手段步骤，就不能把零号传成别的物项。

~~~text
∀(A : 𝒰) (copies : A → A → Prop) (a : A) (n : ℕ) . Develops(Demand(copies, λ(x, y : ℕ) . y = x + 1), ⟨a, 0⟩, ⟨a, n + 1⟩) ∧ ¬(∃(b : A) . Develops(Demand(copies, λ(x, x′ : ℕ) . ⊥), ⟨a, 0⟩, ⟨b, n + 1⟩))
~~~

**范围**　正编号的各项已由自然数域提供。这里不从模仿关系生造新的需要种类。

## 生产分工下取得生活资料所依的条件

[§§189、195–199，初印本 194、197–200 页，参 §§59、71](<https://www.hegel-system.de/de/werke/07/07-01.htm#P195>)

> Diese Befreiung ist formell

所需之物增加，取得手段和满足需要也有了新的依赖。劳动分工直至机器代劳会改变能够提供物品的来源。试固定准予取得的条件，观察哪一项生产若中断就无法补上。

### 1316

概念与条件　[`blocked_item`](../../PhilosophyLean/HegelSpiritRight.lean#L5073)

在所需每项都有人生产时，未能全部取得，恰好当有一所需之物虽有人生产，却没有任何生产者向此人开放该项。

~~~text
∀(A, X : 𝒰) (need, make : A → X → Prop) (i : A) . Supplied(need, make, i) ⟶ (∀(release : A → A → X → Prop) . ¬Accessible(need, make, release, i) ↔ (∃(x : X) . need(i, x) ∧ (∃(j : A) . make(j, x)) ∧ (∀(j : A) . make(j, x) ⟶ ¬release(i, j, x))))
~~~

**范围**　排除单纯无产出的情形。开放可以综合多种条件，未单独推出是价格或制度所致。

### 1317

推论　[`machine_and_access`](../../PhilosophyLean/HegelSpiritRight.lean#L5097)

若某人原有所需都可取得，以机器替换指定生产者并沿用他的开放条件后仍能取得全部，恰好当此人原来只能经这个生产者取得的物品机器都能生产。

~~~text
∀(A, X : 𝒰) (inst : DecidableEq(A)) (need, make : A → X → Prop) (release : A → A → X → Prop) (a : A) . Accessible(need, make, release, a) ⟶ (∀(i : A) (machine : X → Prop) . Accessible(need, Substitute(make, i, machine), release, a) ↔ (∀(x : X) . need(a, x) ⟶ (∀(j : A) . make(j, x) ⟶ release(a, j, x) ⟶ j = i) ⟶ machine(x)))
~~~

**范围**　机器占用原来的生产者位置。就业、工资和消费变化会改变开放条件，均未在此固定关系内。

### 1318

推论　[`division_of_labour`](../../PhilosophyLean/HegelSpiritRight.lean#L1062)

某人有所需而不能自己生产，若所需各项都有生产者，就有一个别人生产他所需的至少一项。

~~~text
∀(A, X : 𝒰) (needs, makes : A → X → Prop) (a : A) . (∃(x : X) . needs(a, x) ∧ ¬makes(a, x)) ⟶ Supplied(needs, makes, a) ⟶ (∃(b : A) . b ≠ a ∧ (∃(x : X) . needs(a, x) ∧ makes(b, x)))
~~~

**范围**　生产者可以不止一个，结论也没有说双方已经交换。

### 1319

推论　[`contribution`](../../PhilosophyLean/HegelSpiritRight.lean#L5124)

若某人的需要都有来源且有他不能自制的物品，并且每一依赖都可循路回行，则确有另一人需要他所生产而那人不能自制的一项。

~~~text
∀(A, X : 𝒰) (need, make : A → X → Prop) (i : A) . Supplied(need, make, i) ⟶ (∃(x : X) . need(i, x) ∧ ¬make(i, x)) ⟶ Returnable(Source(need, make)) ⟶ (∃(j : A) . j ≠ i ∧ (∃(x : X) . need(j, x) ∧ ¬make(j, x) ∧ make(i, x)))
~~~

**范围**　可循路回行是附加条件。受他供给的那人未必正好是他最先依赖的生产者。

## 个人以资本和技能参与共同财富

[§§199–200、205，初印本 199–203 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P200>)

> Die Möglichkeit der Teilnahme

个人财产取决于资本、技能和各种具体情状。若只保留启动费用与训练门槛，条件变好时哪些职业才会新开放。一般等级从事公共事务还须有生活来源。

### 1320

推论　[`unequal_opportunities`](../../PhilosophyLean/HegelSpiritRight.lean#L5138)

若资本与技能都不减，原能进入的仍能进入。确有新增机会恰好当有一项同时过了新门槛而费用或训练至少一项超过旧能力。

~~~text
∀(X : 𝒰) (c, d, s, t : ℕ) . c ≤ d ⟶ s ≤ t ⟶ (∀(cost, training : X → ℕ) . (∀(x : X) . OpenTo(c, s, cost, training, x) ⟶ OpenTo(d, t, cost, training, x)) ∧ ((∃(x : X) . OpenTo(d, t, cost, training, x) ∧ ¬OpenTo(c, s, cost, training, x)) ↔ (∃(x : X) . cost(x) ≤ d ∧ training(x) ≤ t ∧ (c < cost(x) ∨ s < training(x)))))
~~~

**范围**　费用和训练要求固定，各项必须都够。没有把实际职业选择化为门槛判定。

### 1321

反例　[`unequal_means_equal_access`](../../PhilosophyLean/HegelSpiritRight.lean#L5154)

两种机会的费用和训练分别都为一或都为五。资本技能各一和各四的人能进的范围完全相同，较富者也只有低门槛一项能进。

~~~text
[cost : 𝔹 → ℕ ≔ λ(x : 𝔹) . if x = true then 5 else 1] (∀(x : 𝔹) . OpenTo(1, 1, cost, cost, x) ↔ OpenTo(4, 4, cost, cost, x)) ∧ OpenTo(4, 4, cost, cost, false) ∧ ¬OpenTo(4, 4, cost, cost, true)
~~~

**范围**　有机会也有阻隔。手段相差没有恰好跨过任何门槛。

### 1322

概念与条件　[`supplement`](../../PhilosophyLean/HegelSpiritRight.lean#L5170)

用自有所得与薪俸合计足以维生表示能专务公务，则能专务公务当且仅当薪俸至少补齐缺口，已有盈余时缺口计零。两项各自不足又合计足够，恰是缺口为正、薪俸够填而单独仍不足。

~~~text
∀(need, own, salary : ℕ) . (FreedForOffice(need, own, salary) ↔ need ∸ own ≤ salary) ∧ (FreedForOffice(need, own, salary) ∧ own < need ∧ salary < need ↔ 0 < need ∸ own ∧ need ∸ own ≤ salary ∧ salary < need)
~~~

**范围**　只作最低生活核算。是否有任职能力、受任命以及秉公行为都须另看。

## 职业选择与各等级的成员

[§§201–207，尤 §206 说明，初印本 201–206 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P206>)

> die sich objektiv gewordene Besonderheit

等级的分化和个人的意见、选择须同时进入考察。下例为农业、工商业、一般等级各设一个位置，把各人愿意加入的等级列成表，检验逐人逐项都有选择时能否同时配成。

### 1323

反例　[`no_joint_placement`](../../PhilosophyLean/HegelSpiritRight.lean#L5184)

三人各有可入等级，每等级分别都有人可入，却无法给每人定一职而同时遍及三等级。

~~~text
(∀(i : Three) . ∃(e : Estate) . options(i, e)) ∧ (∀(e : Estate) . ∃(i : Three) . options(i, e)) ∧ ¬Placement(options)
~~~

**范围**　前两人只肯进农业，工商业和一般等级都只能由第三人承担。模型不容一人兼任。

### 1324

推论　[`opening_a_choice`](../../PhilosophyLean/HegelSpiritRight.lean#L5200)

若原有意愿都保留，能找到兼顾个人意愿又遍及三等级的安排，恰好当头两人中至少有一人也愿进工商业或一般等级。

~~~text
∀(willing : Three → Estate → Prop) . (∀(i : Three) (e : Estate) . options(i, e) ⟶ willing(i, e)) ⟶ (Placement(willing) ↔ (∃(i : Three) . i ≠ third ∧ (willing(i, trades) ∨ willing(i, general))))
~~~

**范围**　只在前一个三人例的意愿基础上增加选择。没有说改变谁的志向在伦理上更好。

## 人格和财产关系在司法中取得普遍承认

[§§208–211，初印本 206–210 页，参 §§35、79、85](<https://www.hegel-system.de/de/werke/07/07-01.htm#P208>)

> Das Prinzip dieses Systems der Bedürfnisse

相互需要形成的关系还牵涉人格和财产，在法中获得普遍的承认与确定。下例仅记录实际供给关系，检验由此辨认权属与法权能力的限度。

### 1325

反例　[`supply_and_title`](../../PhilosophyLean/HegelSpiritRight.lean#L5250)

设买卖双方相异，物原在卖方手里，契约转让已成而尚未交付。只把买方记作需用此物的人、把握有实物者记作供给者，转让前后买方都依赖卖方。合看持有与这种供给仍读不出权属是否已归买方。

~~~text
∀(A, X : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(x : X) . [need : A → X → Prop ≔ λ(i : A) (y : X) . i = buyer(d) ∧ y = x] [make : Holding(A) → A → X → Prop ≔ λ(u : Holding(A)) (i : A) (y : X) . hands(u) = some(i) ∧ y = x] Source(need, make(h), buyer(d), seller(d)) ∧ Source(need, make(k), buyer(d), seller(d)) ∧ ¬Expresses(λ(u : Holding(A)) . ⟨hands(u), make(u)⟩, λ(u : Holding(A)) . title(u) = some(buyer(d))))
~~~

**范围**　供给只取持有者能提供这件物。这里特意没有让供给表预先载入权属。

### 1326

推论　[`equal_capacity`](../../PhilosophyLean/HegelSpiritRight.lean#L5283)

若所有许可的权属表经任一换两次可还原的人名替换后仍许可，则有一人可能取得财物就人人都可能取得。

~~~text
∀(A, X : 𝒰) (permitted : (X → Option(A)) → Prop) . (∀(swap : A → A) . (∀(i : A) . swap(swap(i)) = i) ⟶ (∀(f : X → Option(A)) . permitted(f) ⟶ permitted(Relabel(swap, f)))) ⟶ (∀(inst : DecidableEq(A)) (a : A) . CanHold(permitted, a) ⟶ (∀(b : A) . CanHold(permitted, b)))
~~~

**范围**　可只交换两人的名字。替换不变性是实质要求，没有据此要求每人当前有同样多的财产。

### 1327

概念与条件　[`precedents`](../../PhilosophyLean/HegelSpiritRight.lean#L5307)

任一规则只要与给定规则在案例记录所及都相符就处处相符，恰好当记录遍及所有案件。

~~~text
∀(X : 𝒰) (record, r : X → Prop) . (∀(s : X → Prop) . Matches(record, r, s) ⟶ (∀(x : X) . r(x) ↔ s(x))) ↔ (∀(x : X) . record(x))
~~~

**范围**　容许任意改写未见案件上的规则。若已有法律原则约束候选规则，未必需要逐案穷尽。

### 1328

推论　[`possession_insufficient`](../../PhilosophyLean/HegelSpiritRight.lean#L1074)

给定双方有别的已转让未交付一例，若卖方此前持物，则仅凭持有不足公示全部权属。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ ¬PublicTitle(hands[A:=A])
~~~

**范围**　比较说定前后的两份状态，旧主仍持有而权属已变。此例不要求卖方欺骗。

## 成文法的效力、范围和最后决定

[§§212–214，初印本 210–213 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P212>)

> was Gesetz ist

法有了实定形式，法律所命与合于法的内容还有可能出现出入。哪些事项能进外在规定，法条将数量压到一个范围时又还须怎样决定，分别牵涉材料和裁量。

### 1329

例证　[`positive_rule_can_err`](../../PhilosophyLean/HegelSpiritRight.lean#L1104)

设买卖双方相异，物原由卖方持有，已转让而未交付。存在一套只根据持有人判权属的规则，在转让前判准了，转让后却判错。

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∃(decideTitle : Option(A) → A → Prop) . Resolves(h, decideTitle(hands(h))) ∧ ¬Resolves(k, decideTitle(hands(k))))
~~~

**范围**　这是规则与权属可以有偏差的例子。没有把此规则说成某国实际颁布的法条。

### 1330

推论　[`limits_of_legislation`](../../PhilosophyLean/HegelSpiritRight.lean#L5320)

固定成员和家庭财产，知道是否进入分离情形以及应付数额就能判定所设分立请求，却不能凭它们判断另一个内在标记。

~~~text
∀(A : 𝒰) (h : Holding(Owner(A))) (a : A) . [outward : (Prop × ℕ) × 𝔹 → Prop × ℕ ≔ λ(z : (Prop × ℕ) × 𝔹) . π₁(z)] Expresses(outward, λ(z : (Prop × ℕ) × 𝔹) . SeparateClaim(h, a, π₁(π₁(z)), π₂(π₁(z)))) ∧ ¬Expresses(outward, λ(z : (Prop × ℕ) × 𝔹) . π₂(z) = true)
~~~

**范围**　内在态度经独立的第三栏给出。法律能否用别种外在迹象审查意图没有在这里解决。

### 1331

概念与条件　[`bounds_and_decision`](../../PhilosophyLean/HegelSpiritRight.lean#L5333)

若各案下限不超过上限，就可选到一套合乎范围的数额。任意两套都相同恰好当每案上下限相等。

~~~text
∀(X : 𝒰) (lo, hi : X → ℕ) . (∀(x : X) . lo(x) ≤ hi(x)) ⟶ (∃(choice : X → ℕ) . Between(lo, hi, choice)) ∧ ((∀(f, g : X → ℕ) . Between(lo, hi, f) ⟶ Between(lo, hi, g) ⟶ (∀(x : X) . f(x) = g(x))) ↔ (∀(x : X) . lo(x) = hi(x)))
~~~

**范围**　可逐案选择上下端作检验。上下限本身和选取何点所凭的理由都另给。

## 法律的公布、续订、外在形式

[§§215–218，初印本 213–217 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P216>)

> Für das öffentliche Gesetzbuch

法律要能普遍知悉，法典既要有通用规定，又会随着材料和具体化的要求继续展开。产权等关系须进入可证明的形式。犯罪对整个市民社会的危险也会随情状改变。

### 1332

反例　[`continuing_code`](../../PhilosophyLean/HegelSpiritRight.lean#L5347)

任给一套规则和一个有限截止编号，总能作出两套在此前连同截止项都与它相合、下一项却一肯一否的规则。

~~~text
∀(n : ℕ) (r : ℕ → Prop) . ∃(s, t : ℕ → Prop) . Matches(λ(x : ℕ) . x ≤ n, s, r) ∧ Matches(λ(x : ℕ) . x ≤ n, t, r) ∧ s(n + 1) ∧ ¬t(n + 1)
~~~

**范围**　预设案件可无限编号，规则无别的约束。未否定用有限条文陈述普遍原则。

### 1333

概念与条件　[`adequate_form`](../../PhilosophyLean/HegelSpiritRight.lean#L5358)

旧资料加一项新资料足以据之正确裁断权属，恰好当旧资料相同而权属不同的任何两案都有不同的新资料。

~~~text
∀(A, Y, Z : 𝒰) (old : Holding(A) → Y) (extra : Holding(A) → Z) . Adjudicates(λ(h : Holding(A)) . ⟨old(h), extra(h)⟩) ↔ (∀(h, k : Holding(A)) . old(h) = old(k) ⟶ title(h) ≠ title(k) ⟶ extra(h) ≠ extra(k))
~~~

**范围**　新资料可以只补有歧义之处。不要求全部细节一律登记。

### 1334

概念与条件　[`danger_in_context`](../../PhilosophyLean/HegelSpiritRight.lean#L5384)

只凭行为本身足以判定危险，恰好当每一行为在任意社会情境中的危险判断都与指定基准情境相同。

~~~text
∀(X, Y : 𝒰) (base : Y) (danger : X → Y → Prop) . Expresses(π₁, λ(z : X × Y) . danger(π₁(z), π₂(z))) ↔ (∀(x : X) (context : Y) . danger(x, context) ↔ danger(x, base))
~~~

**范围**　设有一个基准，并允许每种行为和任一情境配对。没有证明现实中的危险程度不随情境而变。

## 由私人报复转到法院

[法院 §§219–221，对读 §§102–103、215、217、228](<https://www.hegel-system.de/de/werke/07/07-01.htm#P220>)

> in der Form der Rache

§220 说受侵害的普遍者在法院中取得现实性，接替受害一方追诉、惩治犯罪。黑格尔由此说明私人报复中的偶然性如何消去，刑罚中法律如何恢复其效力。下文分别模拟保留报复规则的循环、据以裁判的公示和交付后权属与持有的一致。

### 1335

反例　[`office_alone`](../../PhilosophyLean/HegelSpiritRight.lean#L5397)

假如不同两人的侵害按原规则反复倒转，每一步加同一个机关名，也不存在只按机关和双方次序算出的自然数等级会步步严格降低。

~~~text
∀(A, Z : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(court : Z) (injury : A → A → Prop) . injury(a, b) ⟶ (∀(i, j : A) . injury(i, j) ⟶ injury(j, i)) ⟶ ¬(∃(rank : Z × (A × A) → ℕ) . ∀(n : ℕ) . rank(Official(court, grievance(⟨a, b⟩, n + 1))) < rank(Official(court, grievance(⟨a, b⟩, n)))))
~~~

**范围**　没有改写处理方式或终止条件。所否定的是附一个名字就能终止循环的想法。

### 1336

概念与条件　[`public_adjudication`](../../PhilosophyLean/HegelSpiritRight.lean#L1088)

存在一种依登记能正确裁出每项权属的办法，恰好当登记足以逐人判定是否权利人。

~~~text
∀(A, Y : 𝒰) (register : Holding(A) → Y) . Adjudicates(register) ↔ PublicTitle(register)
~~~

**范围**　此处公示按信息是否够用来定义。实际法院能否获取、理解资料另有条件。

### 1337

推论　[`executed_order`](../../PhilosophyLean/HegelSpiritRight.lean#L5409)

设买卖双方相异，物原在卖方手里，已经让与而未交付。凡资料足以公示权属，就有同一条据此裁判的规则，对每份持有记录都能判准，且在本案中裁给买方、排除卖方。依主张人名单裁断此案，交付前判不准，交付后可以判准，重做交付也不再改变记录。

~~~text
∀(A, Y : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(view : Holding(A) → Y) . PublicTitle(view) ⟶ (∃(court : Y → A → Prop) . (∀(u : Holding(A)) . Resolves(u, court(view(u)))) ∧ court(view(k), buyer(d)) ∧ ¬court(view(k), seller(d)) ∧ ¬Resolves(k, Claim(k)) ∧ Resolves(deliver(k), Claim(deliver(k))) ∧ deliver(deliver(k)) = deliver(k)))
~~~

**范围**　最后两点限于此种交付办法。判令怎样得到执行未从公示本身推出。

## 诉讼行为的细分可能反过来妨碍权利

[§§221–223 及说明，初印本 219–220 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P223>)

> Durch die Zersplitterung dieser Handlungen

各项诉讼行为还可细分，各人有权在每一项上主张，程序便可能反过来妨碍权利。考察保证有结局和总有结案选项的差异，尤其关系到和解能做到什么。

### 1338

推论　[`procedural_end`](../../PhilosophyLean/HegelSpiritRight.lean#L5425)

若各状态或已结案或能走一步，且每步都令一个自然数指标降低，则从任何状态都能走到某一结案状态。

~~~text
∀(X : 𝒰) (move : X → X → Prop) (done : X → Prop) . (∀(x : X) . done(x) ∨ (∃(y : X) . move(x, y))) ⟶ (∀(limit : X → ℕ) . (∀(x, y : X) . move(x, y) ⟶ limit(y) < limit(x)) ⟶ (∀(x : X) . ∃(y : X) . Develops(move, x, y) ∧ done(y)))
~~~

**范围**　前一条件防止卡在未结案处。已经结案时零步可到达，不要求以后绝不能再开。

### 1339

推论　[`no_endless_process`](../../PhilosophyLean/HegelSpiritRight.lean#L5446)

若每步都使某一自然数指标严格减少，就没有能照规则一直走下去的无限序列。

~~~text
∀(X : 𝒰) (move : X → X → Prop) (limit : X → ℕ) . (∀(x, y : X) . move(x, y) ⟶ limit(y) < limit(x)) ⟶ ¬(∃(path : ℕ → X) . ∀(i : ℕ) . move(path(i), path(i + 1)))
~~~

**范围**　可以走到无下一步却仍未结案的处境。要保证能完成还须防这种中止。

### 1340

反例　[`possible_settlement`](../../PhilosophyLean/HegelSpiritRight.lean#L5465)

每次听审都可直接和解结案，仍可每回都转下一次听审而无穷继续，故也不存在每步都递减的自然数指标。

~~~text
(∀(n : ℕ) . Develops(Hearing, some(n), none)) ∧ (∃(path : ℕ → Option(ℕ)) . ∀(i : ℕ) . Hearing(path(i), path(i + 1))) ∧ ¬(∃(limit : Option(ℕ) → ℕ) . ∀(x, y : Option(ℕ)) . Hearing(x, y) ⟶ limit(y) < limit(x))
~~~

**范围**　主动选择继续是规则允许的。和解通道存在不能保证人人必经此通道。

### 1341

例证　[`preliminary_hearing`](../../PhilosophyLean/HegelSpiritRight.lean#L5474)

若每次准备都恰好转入下一次准备，从零可到任何编号，每处都有后续，没有可达的最后一次。

~~~text
[move : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . y = x + 1] (∀(x : ℕ) . ∃(y : ℕ) . move(x, y)) ∧ (∀(y : ℕ) . Develops(move, 0, y)) ∧ ¬(∃(y : ℕ) . Develops(move, 0, y) ∧ ¬(∃(z : ℕ) . move(y, z)))
~~~

**范围**　故意让规则只有追加程序。例子没有断言现实预审一定会走到这种地步。

## 查明案情、归入法条和当事人理解裁判

[§§224–228，初印本 220–224 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P225>)

> Anwendung des Gesetzes auf den einzelnen Fall

裁判中要查个案情形及其定性，又要把所得归到法律规定下。§227 说到证言和确信的性质。若已公布的材料再经一次阅读，哪些差别须传到读者那里。

### 1342

概念与条件　[`discerning_iff`](../../PhilosophyLean/HegelSpiritRight.lean#L5492)

资料能对每种可能的事实值判定它是不是实情，恰好当相同资料的案件必同实情。

~~~text
∀(X, Y, Z : 𝒰) (view : X → Y) (fact : X → Z) . Discerns(view, fact) ↔ (∀(x, y : X) . view(x) = view(y) ⟶ fact(x) = fact(y))
~~~

**范围**　只看指定事实函数，不强求个案每一方面全同。

### 1343

推论　[`subsumption`](../../PhilosophyLean/HegelSpiritRight.lean#L5500)

若资料足以辨认事实，则对任一按该事实所定的法律条件，资料也足以判定是否合乎。

~~~text
∀(X, Y, Z : 𝒰) (view : X → Y) (fact : X → Z) (law : Z → Prop) . Discerns(view, fact) ⟶ Expresses(view, λ(x : X) . law(fact(x)))
~~~

**范围**　法条的适用条件已经给成一个谓词，解释该谓词的工作未在判别内。

### 1344

反例　[`same_result_different_facts`](../../PhilosophyLean/HegelSpiritRight.lean#L5507)

两项事实中只看第一项可判一个只依第一项的法条，却不能据此把两项事实都辨明。

~~~text
[fact : 𝔹 × 𝔹 → 𝔹 × 𝔹 ≔ λ(x : 𝔹 × 𝔹) . x] [law : 𝔹 × 𝔹 → Prop ≔ λ(z : 𝔹 × 𝔹) . π₁(z) = true] Expresses(π₁, λ(x : 𝔹 × 𝔹) . law(fact(x))) ∧ ¬Discerns(π₁, fact)
~~~

**范围**　法律结论恰好相同并不要求事实重构唯一。

### 1345

推论　[`testimony`](../../PhilosophyLean/HegelSpiritRight.lean#L5519)

若两案逐人报告完全相同而事实不同，则报告总表不足辨明事实，且任何据总表决定事实的办法都不会在两案同对。

~~~text
∀(A, X, Y, Z : 𝒰) (fact : X → Z) (report : X → A → Y) (x, y : X) . (∀(i : A) . report(x, i) = report(y, i)) ⟶ fact(x) ≠ fact(y) ⟶ ¬Discerns(report, fact) ∧ (∀(rule : (A → Y) → Z) . ¬(rule(report(x)) = fact(x) ∧ rule(report(y)) = fact(y)))
~~~

**范围**　逐人跨案比较，不要求同一案中证人彼此一致。未判断实际某证言可靠与否。

### 1346

推论　[`public_understanding`](../../PhilosophyLean/HegelSpiritRight.lean#L5529)

若原资料足以辨明事实，则经一定读法所得仍然足够，恰好当资料和事实都有差异的案件经此读法仍得不同结果。

~~~text
∀(X, Y, Z, W : 𝒰) (view : X → Y) (fact : X → Z) (read : Y → W) . Discerns(view, fact) ⟶ (Discerns(λ(x : X) . read(view(x)), fact) ↔ (∀(x, y : X) . view(x) ≠ view(y) ⟶ fact(x) ≠ fact(y) ⟶ read(view(x)) ≠ read(view(y))))
~~~

**范围**　阅读可以合并记录无关的差别。这里关心所问事实在解释中是否仍能分辨。

## 司法保障下还可能取不到生活所需

[§§229–230，初印本 225–226 页，参 §§184、195、208](<https://www.hegel-system.de/de/werke/07/07-01.htm#P229>)

> In der Rechtspflege

司法使普遍权利能及于个别情形。个人的生计在需要体系中仍受偶然情形左右。即使权利一概判明、生产也有来源，还得看谁能取得，来源断绝时能否替补。

### 1347

例证　[`judgment_and_need`](../../PhilosophyLean/HegelSpiritRight.lean#L5543)

甲需要一物，乙生产并享有权属。若仅许权利人取得，则按权属可以裁断且甲所需有人生产，甲本人依然取不到。

~~~text
∀(A, X : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : X) . [need : A → X → Prop ≔ λ(i : A) (y : X) . i = a ∧ y = x] [make : A → X → Prop ≔ λ(i : A) (y : X) . i = b ∧ y = x] [h : Holding(A) ≔ mk(some(b), some(b))] [permitted : A → A → X → Prop ≔ λ(i, x′ : A) (x′′ : X) . title(h) = some(i)] Adjudicates(title[A:=A]) ∧ Supplied(need, make, a) ∧ ¬Accessible(need, make, permitted, a))
~~~

**范围**　另限取得须本人有权属。购买、给付和救济均会改变条件。

### 1348

概念与条件　[`spare_source`](../../PhilosophyLean/HegelSpiritRight.lean#L5792)

任一生产者退出后某人都仍能取得所需，恰好当对他的每项需要都有两个不同且向他开放的生产者。

~~~text
∀(A, X : 𝒰) (inst : DecidableEq(A)) (need, make : A → X → Prop) (release : A → A → X → Prop) (a : A) . (∀(out : A) . Accessible(need, λ(j : A) (x : X) . make(j, x) ∧ j ≠ out, release, a)) ↔ (∀(x : X) . need(a, x) ⟶ (∃(i, j : A) . i ≠ j ∧ (make(i, x) ∧ release(a, i, x)) ∧ make(j, x) ∧ release(a, j, x)))
~~~

**范围**　逐项可另取两人。只去一名，未计退出牵连的产能、价格或他人资格改变。

## 公共照管的界限与预防损害

[警察与同业公会 §§231–236，初印本 226–228 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P234>)

> Die Beziehungen des äußerlichen Daseins

此处警察的范围及于公共照管。原本可许的行为在特定外在联系中也能致害。若要在事前凭有限记录判断，哪些行为会被连带挡下，增加什么观察才有用。

### 1349

概念与条件　[`greatest_safe_rule`](../../PhilosophyLean/HegelSpiritRight.lean#L5813)

一种只据记录许可的办法在一切场合都避免损害，恰好当它只许可那些无论何种相同记录下都不会有害的项。

~~~text
∀(W, Y : 𝒰) (view : W → Y) (harm : W → Prop) (allow : Y → Prop) . (∀(w : W) . allow(view(w)) ⟶ ¬harm(w)) ↔ (∀(y : Y) . allow(y) ⟶ Cautious(view, harm, y))
~~~

**范围**　以绝不漏放损害为强目标。没有判定政府实际应否要求零风险。

### 1350

反例　[`contingent_effect`](../../PhilosophyLean/HegelSpiritRight.lean#L5820)

若同一记录在一处有害、另一处无害，则那处无害者的记录也通不过上述审慎条件，不存在既绝不放过有害项又尽放无害项的办法。

~~~text
∀(W, Y : 𝒰) (view : W → Y) (harm : W → Prop) (u, v : W) . view(u) = view(v) ⟶ harm(u) ⟶ ¬harm(v) ⟶ ¬Cautious(view, harm, view(v)) ∧ ¬(∃(allow : Y → Prop) . (∀(w : W) . allow(view(w)) ⟶ ¬harm(w)) ∧ (∀(w : W) . ¬harm(w) ⟶ allow(view(w))))
~~~

**范围**　记录相同由前提给出。不能据此取消特定情境中的事实差别。

### 1351

概念与条件　[`joint_inquiry`](../../PhilosophyLean/HegelSpiritRight.lean#L5831)

添查一项以后所有无害场合都能通过审慎条件，恰好当每一对旧记录相同而有害与否不同的场合在新项上都有区别。

~~~text
∀(W, Y, Z : 𝒰) (view : W → Y) (extra : W → Z) (harm : W → Prop) . (∀(w : W) . ¬harm(w) ⟶ Cautious(λ(v : W) . ⟨view(v), extra(v)⟩, harm, ⟨view(w), extra(w)⟩)) ↔ (∀(u, v : W) . view(u) = view(v) ⟶ harm(u) ⟶ ¬harm(v) ⟶ extra(u) ≠ extra(v))
~~~

**范围**　只需解决旧记录混淆的危险差别，没说明取得这些资料的代价和权限。

### 1352

反例　[`label_and_goods`](../../PhilosophyLean/HegelSpiritRight.lean#L5841)

若不实在于标签和实物两项不符，单看任一项都读不出是否不符。两项同查时所有相符情形都可通过审慎条件。

~~~text
[wrong : 𝔹 × 𝔹 → Prop ≔ λ(w : 𝔹 × 𝔹) . π₁(w) ≠ π₂(w)] ¬Expresses(π₁, wrong) ∧ ¬Expresses(π₂, wrong) ∧ (∀(w : 𝔹 × 𝔹) . ¬wrong(w) ⟶ Cautious(λ(v : 𝔹 × 𝔹) . ⟨π₁(v), π₂(v)⟩, wrong, ⟨π₁(w), π₂(w)⟩))
~~~

**范围**　标签与实物各简化成两值，并假设已查明实物。不能据此保证现实检验无错。

### 1353

例证　[`duration`](../../PhilosophyLean/HegelSpiritRight.lean#L5857)

任定一个截止点，自行恢复可迟至此点之后。虽恢复后一定不缺，若储备也等到恢复才动用，截止当时仍缺。提前至截止点动用就不再缺，且不会增添短缺时刻。

~~~text
∀(deadline : ℕ) . ∃(r : ℕ) . (∀(s, t : ℕ) . r ≤ t ⟶ ¬Lack(r, s, t)) ∧ Lack(r, r, deadline) ∧ (∀(t : ℕ) . Lack(r, deadline, t) ⟶ Lack(r, r, t)) ∧ ¬Lack(r, deadline, deadline)
~~~

**范围**　将短缺定义为既未自行恢复又未启用储备，假设任一办法当即足够。未推出现实储备的规模。

## 教育、节用和救济

[§§237–242，初印本 229–231 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P241>)

> zufällige, physische

参与社会财富的可能成为现实，要靠技能和资本。丧失生活保障，可能来自挥霍，也可能来自身体状况和外在遭遇。即使私人施与有其作用，何以还有共同照管的要求。

### 1354

概念与条件　[`training`](../../PhilosophyLean/HegelSpiritRight.lean#L5865)

能在预算内加训练而进入一项适合的工作，恰好当有适合的工作费用不超资本，训练要求扣掉现有技能后的不足也不超预算。

~~~text
∀(X : 𝒰) (capital, skill, budget : ℕ) (cost, level : X → ℕ) (fit : X → Prop) . (∃(x : X) (n : ℕ) . n ≤ budget ∧ fit(x) ∧ OpenTo(capital, skill + n, cost, level, x)) ↔ (∃(x : X) . fit(x) ∧ cost(x) ≤ capital ∧ level(x) ∸ skill ≤ budget)
~~~

**范围**　单位训练按单位技能计，训练预算与就业资本分列。没有假设单靠教育可解决资本不足。

### 1355

概念与条件　[`saving`](../../PhilosophyLean/HegelSpiritRight.lean#L5878)

能削减不超过原有额的另项开支而保全生活和教育，恰好当家产本身足付这两项。

~~~text
∀(estate, food, school, spent : ℕ) . (∃(cut : ℕ) . cut ≤ spent ∧ Provides(estate, food, school, spent ∸ cut)) ↔ food + school ≤ estate
~~~

**范围**　最远可将另项全停。即使如此仍不够时，不能归结为只需节省开支。

### 1356

推论　[`least_cut`](../../PhilosophyLean/HegelSpiritRight.lean#L5887)

在家产足付生活和教育且削减不超另项开支时，减后可以保全这两项，恰好当削减量至少补上三项合计超出家产的部分。

~~~text
∀(estate, food, school, spent, cut : ℕ) . cut ≤ spent ⟶ food + school ≤ estate ⟶ (Provides(estate, food, school, spent ∸ cut) ↔ ((food + school) + spent) ∸ estate ≤ cut)
~~~

**范围**　所需最低额已固定。算术界限未规定公共干预以何种权限实施。

### 1357

推论　[`common_relief`](../../PhilosophyLean/HegelSpiritRight.lean#L5895)

若每人都可能一次得不到私人施与，则不论怎样施与都使每人生活有着落，恰好当固定救济单独已够每人所需。

~~~text
∀(A, W : 𝒰) (need, grant : A → ℕ) (gift : W → A → ℕ) . (∀(i : A) . ∃(w : W) . gift(w, i) = 0) ⟶ ((∀(w : W) (i : A) . need(i) ≤ grant(i) + gift(w, i)) ↔ (∀(i : A) . need(i) ≤ grant(i)))
~~~

**范围**　可以每人各有一次落空，无须大家同时落空。检验的是保证程度，未否定私人帮助本身。

## 财富积聚与大批成员跌至通常生计水平以下

[§§243–244，初印本 232 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P244>)

> zum Verluste des Gefühls des Rechts

黑格尔将财富积聚、劳动的片面化和依赖加深相联。大批人跌落到一个成员通常必需的生计水平以下，又连到权利感、正直感和靠自己劳动自立的荣誉感的丧失。这里要看数字节录了其中哪几项。

### 1358

推论　[`unequal_growth`](../../PhilosophyLean/HegelSpiritRight.lean#L5908)

两人起初同处原生活水平。若一人的增收低于必要水平的上升，后者又低于另一人增收，则新收入一低一高地分处新界线两侧，总收入上升，差距等于增收之差。

~~~text
∀(ordinary, gain, wage, rise : ℕ) . wage < rise ⟶ rise < gain ⟶ ([earning : 𝔹 → ℕ ≔ λ(i : 𝔹) . ordinary + (if i = true then gain else wage)] earning(false) < ordinary + rise ∧ ordinary + rise < earning(true) ∧ ordinary + ordinary < earning(false) + earning(true) ∧ earning(true) ∸ earning(false) = gain ∸ wage)
~~~

**范围**　连较少者也未必减收。把生活界线的移动给作参数，没有由社会发展推导它的形成。

### 1359

推论　[`honour_and_income`](../../PhilosophyLean/HegelSpiritRight.lean#L5920)

给定一非空群体都收入低于界线，若可以独立变更是否丧失上述感受，只给全体收入和界线就判不出该群体是否人人既贫乏又失去这些感受。

~~~text
∀(A : 𝒰) (earning : A → ℕ) (floor : ℕ) (group : A → Prop) . (∃(i : A) . group(i)) ⟶ (∀(i : A) . group(i) ⟶ earning(i) < floor) ⟶ ¬Expresses(λ(x : A → Prop) . ⟨earning, floor⟩, λ(lost : A → Prop) . ∀(i : A) . group(i) ⟶ earning(i) < floor ∧ lost(i))
~~~

**范围**　原文把二者联系起来，试验恰将这层联系留下待解释。不能只按收入把一个人指认为原文所称的 Pöbel。

## 让没有生计者靠工作取得收入

[§245 及说明，初印本 232–233 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P245>)

> Mangel der verhältnismäßigen selbst produktiven Konsumenten

直接供养可以保住生计，却牵涉独立和荣誉。用工作机会救济又会添出产品，原文说的问题本来就涉及产品过多和相应的、有生产活动的消费者不足。若消费者也有了新收入，计算还缺一项吸收量。

### 1360

推论　[`poverty_by_more_output`](../../PhilosophyLean/HegelSpiritRight.lean#L1119)

在需求原已不超过产出的条件下，若需求不动而产出增加正量，未被吸收的余量就上升。

~~~text
∀(output, demand, extra : ℕ) . demand ≤ output ⟶ 0 < extra ⟶ output ∸ demand < (output + extra) ∸ demand
~~~

**范围**　题名提及贫困，公式只计算产品差额。没有由差额推出贫困人口也增加。

### 1361

推论　[`excess_grows`](../../PhilosophyLean/HegelSpiritRight.lean#L5930) · [C19](../../READINGS.md#c19)

若起初产出不少于需求，则加入新产出和新吸收量后，余量增大恰好当吸收增量小于产出增量。

~~~text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(extra, absorbed : ℕ) . output ∸ demand < (output + extra) ∸ (demand + absorbed) ↔ absorbed < extra)
~~~

**范围**　相等时余量不增。对需求的变动没有先取零，也未由就业本身给出新的消费数。

### 1362

推论　[`relief_condition`](../../PhilosophyLean/HegelSpiritRight.lean#L5941) · [C20](../../READINGS.md#c20)

在原来已无需求超额时，能以有上限的直接给付加劳动所得补足生计缺口而不使产品余量增加，恰好当缺口扣去新增吸收量后余下的不超过给付上限。

~~~text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(gap, absorbed, cap : ℕ) . (∃(gift, earned : ℕ) . Plan(gap, output, demand, absorbed, cap, gift, earned)) ↔ gap ∸ absorbed ≤ cap)
~~~

**范围**　一单位劳动所得按一单位产品增加计。两法并用是补做的试验，未衡量独立感和荣誉。

### 1363

推论　[`work_alone`](../../PhilosophyLean/HegelSpiritRight.lean#L5954) · [C21](../../READINGS.md#c21)

若缺口为正、起初已有足够产出，既不准直接给付又无新吸收，便没有补齐而不增余量的方案。新增吸收恰等于缺口时可全凭劳动所得办到。

~~~text
∀(output, demand, gap : ℕ) . demand ≤ output ⟶ 0 < gap ⟶ ¬(∃(gift, earned : ℕ) . Plan(gap, output, demand, 0, 0, gift, earned)) ∧ (∃(earned : ℕ) . Plan(gap, output, demand, gap, 0, 0, earned))
~~~

**范围**　后半只给充分情形。吸收量足不足是待解释的经济条件，不能先认定它必然达到。

## 销路转到外面

[§§246–248，初印本 233–235 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P246>)

> über sich hinausgetrieben

黑格尔转谈向外寻找消费者、海上贸易和殖民。在两地之间只把同种余货互相输送，不增加当地吸收时，两地的过剩可否一同下降。

### 1364

推论　[`reciprocal_exports`](../../PhilosophyLean/HegelSpiritRight.lean#L5965)

若第一地原余量加进口再减出口后小于原量，第二地按反向的同一批货算，新余量就不小于原量。

~~~text
∀(s₁, s₂, x, y : ℕ) . (s₁ + y) ∸ x < s₁ ⟶ s₂ ≤ (s₂ + x) ∸ y
~~~

**范围**　相减最低取零。只有同一种货物在两地调动，没有新需求，未评价贸易的一切效果或为殖民政策辩护。

## 同业公会的入会资格与成员互助

[§§249–254，初印本 235–239 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P252>)

> unter der Aufsicht der öffentlichen Macht

公共照管从外面维持秩序，同业公会使职业中的共同事务能由成员自己意愿和办理。入会须审查技能和品行，还要考虑同一般联系相应的名额。以下查验从会员身份能够认出的资格。

### 1365

例证　[`outward_order`](../../PhilosophyLean/HegelSpiritRight.lean#L5980)

同一组可归责的行为可以人人都实现指定内容。若成员意欲这件事就构成此处所说共同实践，换成无人意欲它却不构成。

~~~text
∀(X : 𝒰) (x : X) . [d : 𝔹 → Deed(X) ≔ λ(x′ : 𝔹) . mk(λ(y : X) . y = x, λ(x′′ : X) . ⊤, λ(y : X) . y = x)] (∀(i : 𝔹) . Realised(d(i), λ(y : X) . y = x)) ∧ Practised(d, λ(x′ : 𝔹) (y : X) . y = x, x) ∧ ¬Practised(d, λ(x′ : 𝔹) (y : X) . y ≠ x, x)
~~~

**范围**　实际事迹固定，只变意愿表。这里没有从符合公共秩序反推自主参与。

### 1366

推论　[`two_vacancies`](../../PhilosophyLean/HegelSpiritRight.lean#L5991)

若两人各至少适合一职，则能分就两个不同且各自合适的位置，恰好当他们的可选位置合起来至少有两个。

~~~text
∀(G : 𝒰) (fit : 𝔹 → G → Prop) . (∀(a : 𝔹) . ∃(g : G) . fit(a, g)) ⟶ ((∃(choose : 𝔹 → G) . (∀(a : 𝔹) . fit(a, choose(a))) ∧ choose(false) ≠ choose(true)) ↔ (∃(g, h : G) . g ≠ h ∧ (∃(i : 𝔹) . fit(i, g)) ∧ (∃(j : 𝔹) . fit(j, h))))
~~~

**范围**　仅限两人。人数增多时还要检查部分人是否都挤在同一小批位置上。

### 1367

推论　[`credential`](../../PhilosophyLean/HegelSpiritRight.lean#L6024)

若会员都合格且确有不合格者，则凭会员与否就能判资格，恰好当合格者全已入会。

~~~text
∀(A : 𝒰) (member, fit : A → Prop) . (∀(i : A) . member(i) ⟶ fit(i)) ⟶ (∃(j : A) . ¬fit(j)) ⟶ (Expresses(member, fit) ↔ (∀(i : A) . fit(i) ⟶ member(i)))
~~~

**范围**　既有一名不合格的非会员，就必须没有合格非会员才行。限额可以使具备资格者仍在会外。

## 从各自的共同目的到普遍目的

[§§251、255–256，初印本 236、239–240 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P256>)

> Der Zweck der Korporation

同业公会的目的有其范围。若让许多公会分别照管成员，会外者怎样，有了全员覆盖后又如何说到整体相联，须分开考察。

### 1368

推论　[`corporate_limit`](../../PhilosophyLean/HegelSpiritRight.lean#L1131)

若每个团体都帮助所属成员，却有人不属任何团体，则每一入会者都得到所属团体保护，但并非人人有这种保护。

~~~text
∀(A, X : 𝒰) (belongs : A → X → Prop) (helps : X → A → Prop) . (∀(a : A) (g : X) . belongs(a, g) ⟶ helps(g, a)) ⟶ (∃(a : A) . ∀(g : X) . ¬belongs(a, g)) ⟶ (∀(a : A) . (∃(g : X) . belongs(a, g)) ⟶ ProtectedBy(belongs, helps, a)) ∧ ¬(∀(a : A) . ProtectedBy(belongs, helps, a))
~~~

**范围**　只能由所属团体提供的保护按定义排除了会外者。没有排除其另获援助。

### 1369

概念与条件　[`purpose_across_branches`](../../PhilosophyLean/HegelSpiritRight.lean#L6043)

任何在同一团体成员间都能传递的性质都可从一人传到所有人，恰好当任两人可沿共同成员关系连通。

~~~text
∀(A, G : 𝒰) (member : A → G → Prop) . (∀(p : A → Prop) . (∀(g : G) (i, j : A) . member(i, g) ⟶ member(j, g) ⟶ p(i) ⟶ p(j)) ⟶ (∀(i, j : A) . p(i) ⟶ p(j))) ↔ (∀(i, j : A) . Develops(Fellow(member), i, j))
~~~

**范围**　从一人转到下一人须同属某团体。相联只保证这类性质的传播，未从职业团体拼出国家。

### 1370

反例　[`all_assisted`](../../PhilosophyLean/HegelSpiritRight.lean#L6056)

四人分两会，每会至少两人，每人都得会内保护，两会仍可完全不相通。

~~~text
[member : 𝔹 × 𝔹 → 𝔹 → Prop ≔ λ(i : 𝔹 × 𝔹) (g : 𝔹) . π₁(i) = g] [helps : 𝔹 → 𝔹 × 𝔹 → Prop ≔ λ(g : 𝔹) (i : 𝔹 × 𝔹) . π₁(i) = g] (∀(i : 𝔹 × 𝔹) . ProtectedBy(member, helps, i)) ∧ (∀(g : 𝔹) . ∃(i, j : 𝔹 × 𝔹) . i ≠ j ∧ member(i, g) ∧ member(j, g)) ∧ ¬(∀(i, j : 𝔹 × 𝔹) . Develops(Fellow(member), i, j))
~~~

**范围**　没有无人照顾的例外也不保证目的贯通各会。连接之所以缺少，在没有人兼属两会。

## 以同意或自然优势说明国家的限度

[国家 §§257–258 及长注，初印本 241–250 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P258>)

> die Wirklichkeit des substantiellen Willens

黑格尔先问把国家目的限于保护财产和个人自由的后果，继而在批评哈勒时追问自然优势和若干格言究竟规定了什么权利。以下用尚未交付的买卖与征取来检验判据。

### 1371

反例　[`consent_and_force`](../../PhilosophyLean/HegelSpiritRight.lean#L6110)

设能判定任意两位当事人是否为同一人。对一项有效转让，若原由卖方持物且买卖双方相异，就能安排意见和强弱，使人人主张财物归卖方，卖方比买方强，而仅据持有、各人意见和强弱作判断的规则没有一种能在说定前后都判对。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∃(vote : A → Option(A)) (rank : A → ℕ) . (∀(a : A) . vote(a) = some(seller(d))) ∧ rank(buyer(d)) < rank(seller(d)) ∧ ¬(∃(rule : Option(A) → (A → Option(A)) → (A → ℕ) → A → Prop) . Resolves(h, rule(hands(h), vote, rank)) ∧ Resolves(k, rule(hands(k), vote, rank))))
~~~

**范围**　已说定未交付的转让改变了权属，三份资料却全不变。这个权属例没有单凭一案裁断国家的正当性。

### 1372

推论　[`natural_maxim`](../../PhilosophyLean/HegelSpiritRight.lean#L6127)

若某一项未向某人索求，则可有两套债务表都让索求不超出所欠，一套不欠这一项，一套欠这一项。

~~~text
∀(A, X : 𝒰) (claim : A → X → Prop) (i : A) (x : X) . ¬claim(i, x) ⟶ (∃(debt₁, debt₂ : A → X → Prop) . (∀(j : A) (y : X) . claim(j, y) ⟶ debt₁(j, y)) ∧ (∀(j : A) (y : X) . claim(j, y) ⟶ debt₂(j, y)) ∧ ¬debt₁(i, x) ∧ debt₂(i, x))
~~~

**范围**　“不取别人所不欠的”只给索求以上界。究竟欠什么还须另查。

### 1373

反例　[`same_levy`](../../PhilosophyLean/HegelSpiritRight.lean#L6136)

任给征额，都可有两人同样足付、所征相同，一个付后全无所余，一个仍有剩余。所征额不能判别有无剩余。

~~~text
∀(due : ℕ) . ∃(exhausted, retained : ℕ) . due ≤ exhausted ∧ due ≤ retained ∧ exhausted ∸ due = 0 ∧ 0 < retained ∸ due ∧ ¬Expresses(λ(stock : ℕ) . Nat.min(due, stock), λ(stock : ℕ) . 0 < stock ∸ due)
~~~

**范围**　只问算术剩余是否为正。生活所需和征取所据的权利未由此确定。

## 特殊利益的发展与共同目的的自觉实行

[§§257、260，初印本 241、251 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P260>)

> die Wirklichkeit der konkreten Freiheit

黑格尔把特殊利益得到发展和承认，同个人自觉地知道并愿意以普遍事务为自己的事务，一并列入具体自由的现实性。

### 1374

例证　[`projects_without_participation`](../../PhilosophyLean/HegelSpiritRight.lean#L6085)

可以每一共同事项都有人愿而实行，一位成员在其中有自己的利益并参与，另一位却没有实际参与任何一项。

~~~text
[act : 𝔹 → Deed(𝔹) ≔ λ(a : 𝔹) . mk(λ(x : 𝔹) . a = true, λ(x : 𝔹) . ⊤, λ(x : 𝔹) . ⊤)] [all : 𝔹 → 𝔹 → Prop ≔ λ(x, x′ : 𝔹) . ⊤] [end₁ : 𝔹 → Prop ≔ λ(x : 𝔹) . ⊤] (∀(x : 𝔹) . Practised(act, all, x) ↔ end₁(x)) ∧ Engaged(act, all, all, end₁, true) ∧ ¬Engaged(act, all, all, end₁, false)
~~~

**范围**　两人都被赋予全部意愿和利益，差别只在实际完成。事务无遗漏和成员无遗漏交换了量词。

### 1375

例证　[`participation_without_projects`](../../PhilosophyLean/HegelSpiritRight.lean#L6097)

每人都愿意并实际参与与自身利益相联的一项共同事务，仍可有另一共同事项无人实行。

~~~text
[act : 𝔹 → Deed(𝔹) ≔ λ(x : 𝔹) . mk(λ(x′ : 𝔹) . x′ = true, λ(x′ : 𝔹) . ⊤, λ(x′ : 𝔹) . ⊤)] [all : 𝔹 → 𝔹 → Prop ≔ λ(x, x′ : 𝔹) . ⊤] [common : 𝔹 → Prop ≔ λ(x : 𝔹) . ⊤] (∀(i : 𝔹) . Engaged(act, all, all, common, i)) ∧ ¬Practised(act, all, false)
~~~

**范围**　两人都只完成同一项。上一例改动参与者，这里改动事项覆盖面。

### 1376

推论　[`enacted_rights`](../../PhilosophyLean/HegelSpiritRight.lean#L1146)

若所欠双方都是成员，每个成员都享权且负义务，行动所知恰及负义务者，又在每一负义务者上产生内在于行动的改变，那么可归责的范围正好是享权者。

~~~text
∀(A : 𝒰) (owes : A → A → Prop) (members : A → Prop) (d : Deed(A)) . (∀(a, b : A) . owes(a, b) ⟶ members(a) ∧ members(b)) ⟶ (∀(a : A) . members(a) ⟶ HasRight(owes, a)) ⟶ (∀(a : A) . members(a) ⟶ HasDuty(owes, a)) ⟶ (∀(a : A) . knew(d, a) ↔ HasDuty(owes, a)) ⟶ (∀(a : A) . HasDuty(owes, a) ⟶ changed(d, a) ∧ inherent(d, a)) ⟶ Realised(d, HasRight(owes))
~~~

**范围**　同一类型既指人又充当行动所及对象。知情条件很强，未推论每人都已经行使自己的具体权利。

## 对国家的义务和实现的权利

[§261 及说明，初印本 251–254 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P261>)

> ihr immanenter Zweck

国家对家庭和市民社会有外在的约束力，同时又被黑格尔说成这些领域内在的目的。他从个人的特殊利益在服从中获得的满足，进到权利与义务的联系，区分形式上的对应和内容的差异。

### 1377

推论　[`local_reciprocity`](../../PhilosophyLean/HegelSpiritRight.lean#L6148)

每个领域中如每项负欠都可沿该领域的负欠链走回，则在各领域分别看、合起来看，享有任一权利与负有任一义务都同在一人身上或都无。

~~~text
∀(A, X : 𝒰) (due : X → A → A → Prop) . (∀(x : X) . Returnable(due(x))) ⟶ Within(due) ∧ (∀(i : A) . HasRight(λ(a, b : A) . ∃(x : X) . due(x, a, b), i) ↔ HasDuty(λ(a, b : A) . ∃(x : X) . due(x, a, b), i))
~~~

**范围**　允许经第三人返回。一个方向只取存在，不能据此开列给付清单。

### 1378

反例　[`cross_sphere`](../../PhilosophyLean/HegelSpiritRight.lean#L6162)

甲只在第一域欠乙，乙只在第二域欠甲。合看人人都有权有责，各域内却不成立。

~~~text
[due : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(x, i, j : 𝔹) . i = x ∧ j = notᵦ(x)] [total : 𝔹 → 𝔹 → Prop ≔ λ(a, b : 𝔹) . ∃(x : 𝔹) . due(x, a, b)] (∀(i : 𝔹) . HasRight(total, i) ∧ HasDuty(total, i)) ∧ ¬Within(due)
~~~

**范围**　遗漏领域会掩盖不对称。模型里并无一条国家法来协调两域。

### 1379

例证　[`unlike_performances`](../../PhilosophyLean/HegelSpiritRight.lean#L6173)

双方互有权责，任何一笔给付都没有同内容的反向给付。

~~~text
[gives : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(i, j, x : 𝔹) . j = notᵦ(i) ∧ x = i] [due : 𝔹 → 𝔹 → Prop ≔ λ(i, j : 𝔹) . ∃(x : 𝔹) . gives(i, j, x)] (∀(i : 𝔹) . HasRight(due, i) ∧ HasDuty(due, i)) ∧ (∀(i, j, x : 𝔹) . gives(i, j, x) ⟶ ¬gives(j, i, x))
~~~

**范围**　人和内容各设两种，给付内容随给方而定。原文另谈税、服役与保障的具体差别。

## 日常信任的制度条件

[§§264–268，初印本 254–257 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P268>)

> das zur Gewohnheit gewordene Wollen

黑格尔把爱国心的日常形态置于制度形成的信赖之中。个人从平常的事务中知道自己的特殊利益在共同体中受到保持。那种在危急时刻表现出来的意愿便有了来历。

### 1380

推论　[`two_interests`](../../PhilosophyLean/HegelSpiritRight.lean#L6188)

从现状每经有限次变化仍兼保己利与公益，当且仅当可分别找两个含现状、经一步变化就仍在内的范围，其中一个保己利，另一个保公益。

~~~text
∀(W : 𝒰) (step : W → W → Prop) (own, publicEnd : W → Prop) (w : W) . Trustworthy(step, own, publicEnd, w) ↔ (∃(keep : W → Prop) . keep(w) ∧ ClosedUnder(step, keep) ∧ (∀(v : W) . keep(v) ⟶ own(v))) ∧ (∃(keep : W → Prop) . keep(w) ∧ ClosedUnder(step, keep) ∧ (∀(v : W) . keep(v) ⟶ publicEnd(v)))
~~~

**范围**　两范围可以不同。把信赖所及的内容译成持续满足，尚未表示信赖者的认识和习惯。

### 1381

反例　[`exceptional_pledge`](../../PhilosophyLean/HegelSpiritRight.lean#L6196)

任定截至哪天，只记一项特殊表态和截至当日的满足纪录，都无法判定从当日起己利是否始终受保障，即使公益一直有保障。

~~~text
∀(n : ℕ) . [nextDay : ℕ → ℕ → Prop ≔ λ(i, j : ℕ) . j = i + 1] [record : 𝔹 × (ℕ → Prop) → 𝔹 × (ℕ → Prop) ≔ λ(w : 𝔹 × (ℕ → Prop)) . ⟨π₁(w), λ(t : ℕ) . t ≤ n ∧ π₂(w, t)⟩] ¬Expresses(record, λ(w : 𝔹 × (ℕ → Prop)) . Trustworthy(nextDay, π₂(w), λ(x : ℕ) . ⊤, n))
~~~

**范围**　在不限制未来变化的历程上构造。已有其他制度约束时纪录的效力要另考察。

## 国家和宗教的共同内容

[§270 说明，初印本 258–262、268–269 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> Erhaltung der besonderen Interessen

黑格尔先写国家如何知道并实行其目的，继而追问以宗教为国家基础时，原则一致与两者各自规定的职分怎样相容。

### 1382

推论　[`shared_principle`](../../PhilosophyLean/HegelSpiritRight.lean#L6224)

在全部三元组合上，一项内容既可由共同项与世俗资料判定，也可由共同项与信仰资料判定，当且仅当仅用共同项就能判定这一内容。

~~~text
∀(C, S, F : 𝒰) (content : C × (S × F) → Prop) . Expresses(civilView, content) ∧ Expresses(faithView, content) ↔ Expresses(π₁, content)
~~~

**范围**　论域含全部三元组合，允许把两处的资料交叉重配。若实际可行组合受到限制，结论会变。

**相关校读证明**　[GPR.correlated](../companion/GPR.md#s6)

### 1383

例证　[`distinct_matters`](../../PhilosophyLean/HegelSpiritRight.lean#L6242)

两个视角都可判定同一原则，秩序还看世俗项，信念还看信仰项。各自增添的内容不能只从另一视角读出。

~~~text
[principle : 𝔹 × (𝔹 × 𝔹) → Prop ≔ λ(w : 𝔹 × (𝔹 × 𝔹)) . π₁(w) = true] [order : 𝔹 × (𝔹 × 𝔹) → Prop ≔ λ(w : 𝔹 × (𝔹 × 𝔹)) . principle(w) ∧ π₁(π₂(w)) = true] [conviction : 𝔹 × (𝔹 × 𝔹) → Prop ≔ λ(w : 𝔹 × (𝔹 × 𝔹)) . principle(w) ∧ π₂(π₂(w)) = true] (Expresses(civilView, principle) ∧ Expresses(faithView, principle)) ∧ Expresses(civilView, order) ∧ ¬Expresses(faithView, order) ∧ Expresses(faithView, conviction) ∧ ¬Expresses(civilView, conviction)
~~~

**范围**　人为规定三项真假独立。历史上两种内容如何交涉仍待考察。

## 直接服役和其他给付

[§270 脚注，初印本 263–264 页](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=288>)

> Tausch gegen andere Leistung

脚注举贵格会、再洗礼派等，涉及宣誓、保卫国家的直接义务和其他给付。原书提到团体人数，未列替代给付的换算率。

### 1384

推论　[`substitutions`](../../PhilosophyLean/HegelSpiritRight.lean#L6261)

免役数和所需数都不超总数时，能从储备中替补且替补不超免役数并满足需要，恰要求免役数不超原来富余数加储备。

~~~text
∀(total, excused, need, reserve : ℕ) . excused ≤ total ⟶ need ≤ total ⟶ ((∃(replacements : ℕ) . replacements ≤ reserve ∧ replacements ≤ excused ∧ need ≤ (total ∸ excused) + replacements) ↔ excused ≤ (total ∸ need) + reserve)
~~~

**范围**　用等量替补来清点人手。其他给付如何相抵、国家宽容的根据都不由人数等式决定。

## 承认犹太人的市民权利与法权人格的自觉

[§270 脚注，初印本 264–265 页，参 §209](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=289>)

> zuallererst Menschen sind

黑格尔反对以犹太人遭指责的分离状态为拒绝其市民权利的理由。他从人之为人谈起，接着写权利获承认如何促成人自觉地把自己看作市民社会中的法权人格。排除本身可能延续被指责的分离。

### 1385

推论　[`conditions_of_inclusion`](../../PhilosophyLean/HegelSpiritRight.lean#L6280)

从权利和相应自觉都缺乏到两者俱有，存在有限步骤恰好要求授予时不先索取这种自觉。

~~~text
∀(prior : 𝔹) . Develops(Recognition(prior), ⟨false, false⟩, ⟨true, true⟩) ↔ prior = false
~~~

**范围**　规则只许授权、获权后形成自觉或等待。若自觉能先独立形成，必要条件随之失效。可以到达也不保证迟早到达。

**相关校读证明**　[GPR.otherWay](../companion/GPR.md#s7) · [GPR.delayed](../companion/GPR.md#s8)

## 内在确信、公开教导和多个教会

[§270 说明，初印本 264–273 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> als Lehre vielmehr Äußerung

内在所信一旦作为教义表达，会触及伦理和法律的共同对象。段尾把教会内部的分立同国家取得思想的普遍性联系起来。

### 1386

概念与条件　[`inward_limit`](../../PhilosophyLean/HegelSpiritRight.lean#L6300)

规则只凭外部情况可判定，恰当且仅当在任一固定外部情况下，只要对一种内在信念成立，就对任意另一种也成立。

~~~text
∀(S, F : 𝒰) (rule : S × F → Prop) . Expresses(π₁, rule) ↔ (∀(s : S) (f, g : F) . rule(⟨s, f⟩) ⟶ rule(⟨s, g⟩))
~~~

**范围**　两个信念均全称量化，可交换。规则对所有信念都不成立也满足条件。

### 1387

例证　[`teaching_is_expression`](../../PhilosophyLean/HegelSpiritRight.lean#L6312)

若争点要求世俗项与信仰项都为真，合看两项可判定，单看共同项或给共同项添其中任一项都不够。

~~~text
[dispute : 𝔹 × (𝔹 × 𝔹) → Prop ≔ λ(w : 𝔹 × (𝔹 × 𝔹)) . π₁(π₂(w)) = true ∧ π₂(π₂(w)) = true] Expresses(π₂, dispute) ∧ ¬Expresses(π₁, dispute) ∧ ¬Expresses(civilView, dispute) ∧ ¬Expresses(faithView, dispute)
~~~

**范围**　把两项齐备设为争点。尚未决定国家在一场具体教义争议中能干预到哪一步。

### 1388

推论　[`no_single_church`](../../PhilosophyLean/HegelSpiritRight.lean#L6327)

若有两位市民所属教会不同，就没有一个教会的成员范围恰等于全体市民。

~~~text
∀(F, A : 𝒰) (citizen : A → Prop) (church : A → F) (i, j : A) . citizen(i) ⟶ citizen(j) ⟶ church(i) ≠ church(j) ⟶ ¬(∃(c : F) . ∀(k : A) . citizen(k) ↔ church(k) = c)
~~~

**范围**　每人只配一个所属教会。论断用到两位实际市民，单说有多个教会还不够。

### 1389

反例　[`one_community`](../../PhilosophyLean/HegelSpiritRight.lean#L6335)

即便人人所属教会相同，仍可以按具体个人分辨某项资格而无法按其教会分辨。

~~~text
[church : 𝔹 → 𝟙 ≔ λ(x : 𝔹) . ⋆] [entitled : 𝔹 → Prop ≔ λ(x : 𝔹) . x = true] (∀(i, j : 𝔹) . church(i) = church(j)) ∧ Expresses(id, entitled) ∧ ¬Expresses(church, entitled)
~~~

**范围**　只给一人资格以展示信息差别。资格内容和授予依据未定。

## 国家权力的分殊与联系

[§§269、271–273，初印本 257、273–277 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P272>)

> die anderen Momente in sich wirksam

每项权力在自身的活动中还包含其余环节的活动。以下分别检查相互依存、相互阻止各能说明诸权力间何种联系。

### 1390

推论　[`continuous_operation`](../../PhilosophyLean/HegelSpiritRight.lean#L6362)

一项职能经得起任意有限层的依赖检查，恰在它自身和从它沿需要关系可到的一切职能都有履行能力时。

~~~text
∀(I : 𝒰) (needs : I → I → Prop) (can : I → Prop) (i : I) . Lasting(needs, can, i) ↔ (∀(j : I) . Develops(needs, i, j) ⟶ can(j))
~~~

**范围**　零步包括自己。允许循环，只考察能力，未安排实际的先后和资源调度。

### 1391

例证　[`mutual_veto`](../../PhilosophyLean/HegelSpiritRight.lean#L6405)

两方都须赞成所选结果时，每方都能使任何指定结果被否决。某个结果能获通过恰在两方选择相同之时。

~~~text
[approve : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(a, b, x : 𝔹) . a = x ∧ b = x] (∀(a, x : 𝔹) . ∃(b : 𝔹) . ¬approve(a, b, x)) ∧ (∀(b, x : 𝔹) . ∃(a : 𝔹) . ¬approve(a, b, x)) ∧ (∀(a, b : 𝔹) . (∃(x : 𝔹) . approve(a, b, x)) ↔ a = b)
~~~

**范围**　二值全体一致制有可能僵持。并未把一切分权制度预先规定成这个表决程序。

## 宪法的形成与已有宪法的变更

[§273 说明及 §274，初印本 280–281 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P274>)

> Bildung des Selbstbewußtseins

宪法的现实性同民族对自身的意识如何形成相关。移交一份文本还没有交代这种形成。此处只抽取既有宪法变更时的连续性。

### 1392

推论　[`accepted_revisions`](../../PhilosophyLean/HegelSpiritRight.lean#L6416)

起点已获接受时，所有有限次修订可达的文本都获接受，恰当且仅当从每一可达且已获接受的文本再改一次仍获接受。

~~~text
∀(X : 𝒰) (amend : X → X → Prop) (accepted : X → Prop) (x : X) . accepted(x) ⟶ ((∀(y : X) . Develops(amend, x, y) ⟶ accepted(y)) ↔ (∀(u, v : X) . Develops(amend, x, u) ⟶ accepted(u) ⟶ amend(u, v) ⟶ accepted(v)))
~~~

**范围**　接受由外部谓词给定，未把自我意识的历史等同于逐次表决。

## 法律、具体裁断与职务

[§§273、275–277，初印本 277、282–283 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P277>)

> allgemeinen und objektiven Qualitäten

君权中也有宪法与法律、商议和最后决定。说到职务，由具有相应客观资格的个人执行职能，职权仍属于国家。

### 1393

推论　[`powers_coordinate`](../../PhilosophyLean/HegelSpiritRight.lean#L1161)

若分类后再作决定的结果足以判定某案是否合乎法律，只看分类也一定足以判定。

~~~text
∀(X, Y, Z : 𝒰) (classify : X → Y) (decideCase : Y → Z) (law : X → Prop) . Governs(classify, decideCase, law) ⟶ Expresses(classify, law)
~~~

**范围**　分类时丢掉的差别不能在固定的后续函数中恢复。充分区分尚不保证判得正确。

### 1394

例证　[`office_and_sale`](../../PhilosophyLean/HegelSpiritRight.lean#L6430)

设权属在合格的甲名下，乙却不合格，则甲乙必相异。可以订立买方为乙、双方均同意且已声明的契约，标的可让与，按约确有转让结果，却不能保证转让后的权利人总合格。

~~~text
∀(A : 𝒰) (h : Holding(A)) (fit : A → Prop) (a, b : A) . title(h) = some(a) ⟶ fit(a) ⟶ ¬fit(b) ⟶ a ≠ b ∧ (∃(d : Pact(A)) . buyer(d) = b ∧ Agreed(d) ∧ alienable(d) ∧ (∃(k : Holding(A)) . Transfer(h, d, k)) ∧ ¬(∀(k : Holding(A)) . Transfer(h, d, k) ⟶ (∀(i : A) . title(k) = some(i) ⟶ fit(i))))
~~~

**范围**　契约依财产规则构造。问题正出在若把这种让渡方式用于公职，任职条件如何维持。

## 对内主权、君主的个人形态与继承

[§§278–281 及附释，初印本 283–293 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P279>)

> das Letzte der Entscheidung

§278 把各项职能追到国家的统一，§279 从最后决定的主体性说到君主个人。由此人被指定为君主到出生与世袭，黑格尔用直接性与自然性的过渡来说明。§281 的附释还交代防止派系争夺在这段论证中的位置。

### 1395

概念与条件　[`public_functions`](../../PhilosophyLean/HegelSpiritRight.lean#L6448)

按 §278 的两项限定，国家职能逐项都不独立自存，也都不以个人的特殊意志为最后根据，等价于对全部职能分别作出这两项限定。

~~~text
∀(A : 𝒰) (office, independent, privateWill : A → Prop) . InternalSovereignty(office, independent, privateWill) ↔ (∀(i : A) . office(i) ⟶ ¬independent(i)) ∧ (∀(i : A) . office(i) ⟶ ¬privateWill(i))
~~~

**范围**　黑格尔把各项职能的最终根源放在国家的统一中。式中只展开「既不……也不……」所及的范围。

### 1396

推论　[`decisive_subject`](../../PhilosophyLean/HegelSpiritRight.lean#L6464)

若有最后决定这一环节，凡起最后决定作用的环节都具有人格形式，而具有人格形式的环节都体现于一个人，那么便有一个人体现了具有人格形式的最后决定环节。

~~~text
∀(A, X : 𝒰) (decisive, personal : X → Prop) (embodies : A → X → Prop) . (∃(m : X) . decisive(m)) ⟶ (∀(m : X) . decisive(m) ⟶ personal(m)) ⟶ (∀(m : X) . personal(m) ⟶ (∃(a : A) . embodies(a, m))) ⟶ (∃(a : A) (m : X) . decisive(m) ∧ personal(m) ∧ embodies(a, m))
~~~

**范围**　§279 还说，宪制的各环节都有自己的独立形态。这里只写从人格到具体的人的存在条件，人数的唯一性另须说明。

### 1397

推论　[`birth`](../../PhilosophyLean/HegelSpiritRight.lean#L6478)

就国家意志最后的自我而言，若君主是直接的个体，这一直接性带有自然的规定，这里的自然规定又落实为出生，那么君主因出生而被指定。

~~~text
∀(A : 𝒰) (monarch, immediate, natural, byBirth : A → Prop) . (∀(a : A) . monarch(a) ⟶ immediate(a)) ⟶ (∀(a : A) . immediate(a) ⟶ natural(a)) ⟶ (∀(a : A) . natural(a) ⟶ byBirth(a)) ⟶ (∀(a : A) . monarch(a) ⟶ byBirth(a))
~~~

**范围**　§280 把从纯粹自决到存在的直接性和自然性的过渡称为思辨性质的过渡。式中各步均列作前提。

### 1398

推论　[`vacancy`](../../PhilosophyLean/HegelSpiritRight.lean#L6492)

若每逢王位空缺，继承次序都已确定，且这种确定能使各派免于争夺空缺的王位，则没有一次空缺伴有派系争位。

~~~text
∀(X : 𝒰) (vacant, fixed, rivalry : X → Prop) . (∀(x : X) . vacant(x) ⟶ fixed(x)) ⟶ (∀(x : X) . vacant(x) ⟶ fixed(x) ⟶ ¬rivalry(x)) ⟶ ¬(∃(x : X) . vacant(x) ∧ rivalry(x))
~~~

**范围**　第二个条件是黑格尔对这种安排的效果所作的判断。他在 §281 附释把防止争位列作后果。

### 1399

推论　[`different_consequences`](../../PhilosophyLean/HegelSpiritRight.lean#L6507)

把可从人民福祉经某个可用中项引出的判断称为这里的结论。若世袭可以这样推出，又有可用的中项引出不同的判断，世袭便是可得的结论之一，结论并不唯一。

~~~text
∀(A, X : 𝒰) (admissible : X → Prop) (yields : X → A → Prop) (heredity : A) . Consequence(admissible, yields, heredity) ⟶ (∃(m : X) (a : A) . admissible(m) ∧ yields(m, a) ∧ a ≠ heredity) ⟶ Consequence(admissible, yields, heredity) ∧ ¬(∀(a : A) . Consequence(admissible, yields, a) ⟶ a = heredity)
~~~

**范围**　§281 附释明确说还容许别的中项和后果。式中保留此项条件。末段另有黑格尔对选举君主制的讨论。

## 主权所包含的赦免权

[§282，初印本 293–294 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P282>)

> das Geschehene ungeschehen zu machen

黑格尔从主权说到赦免权，用「使既成之事归于未成」、宽恕和遗忘来讲精神的力量。

### 1400

推论　[`right_of_pardon`](../../PhilosophyLean/HegelSpiritRight.lean#L6522)

设主权者能实现黑格尔所说使已发生之事归于未发生的精神力量，由此有赦免权，而且这种实现能力专属于主权者。于是主权者有赦免权，非主权者没有上述实现能力。

~~~text
∀(A : 𝒰) (sovereign, undo, pardon : A → Prop) . (∀(a : A) . sovereign(a) ⟶ undo(a)) ⟶ (∀(a : A) . undo(a) ⟶ pardon(a)) ⟶ (∀(a : A) . undo(a) ⟶ sovereign(a)) ⟶ (∀(a : A) . sovereign(a) ⟶ pardon(a)) ∧ (∀(a : A) . ¬sovereign(a) ⟶ ¬undo(a))
~~~

**范围**　§282 以宽恕与遗忘说明这种力量。式子所记的是能力和权利的归属。

## 商议的根据与责任

[§§283–285，初印本 294–295 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P284>)

> des Beweises der Objektivität

商议机关和人员把案情、法律及根据呈交君主。黑格尔认为能就决断的客观方面提出证明，由此把责任系于商议者。

### 1401

推论　[`advice`](../../PhilosophyLean/HegelSpiritRight.lean#L6538)

设呈请裁断某一事务的商议者都要提出该事的客观根据，提出根据者须就此负责。凡经呈请的事务，都有一位商议者既呈请此事，又提出根据并为此负责。

~~~text
∀(A, X : 𝒰) (submitted, objective, accountable : A → X → Prop) . (∀(a : A) (x : X) . submitted(a, x) ⟶ objective(a, x)) ⟶ (∀(a : A) (x : X) . objective(a, x) ⟶ accountable(a, x)) ⟶ (∀(x : X) . (∃(a : A) . submitted(a, x)) ⟶ (∃(a : A) . submitted(a, x) ∧ objective(a, x) ∧ accountable(a, x)))
~~~

**范围**　依 §283，商议者可以是机关或个人。§284 把能就客观性提出证明同应负责任联系起来。

### 1402

推论　[`final_capacity`](../../PhilosophyLean/HegelSpiritRight.lean#L6553)

若就政府行为负此责任的只有商议职分，而作最后决断这一职分有别于商议职分，那么最后决断这一职分不负此责，凡负此责的职分都与之有别。

~~~text
∀(A : 𝒰) (advisory, accountable : A → Prop) (finalRole : A) . (∀(a : A) . accountable(a) ⟶ advisory(a)) ⟶ ¬advisory(finalRole) ⟶ ¬accountable(finalRole) ∧ (∀(a : A) . accountable(a) ⟶ a ≠ finalRole)
~~~

**范围**　按 §284，黑格尔据此把作为最后决断主体的君主置于这种责任之外。这里只在他所分的职分上量化。

## 君权的客观保证与各领域保持其权利义务

[§§285–286，初印本 295–297 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P286>)

> jedes Glied, indem es sich für sich erhält

君权和王位继承的客观保证，牵涉其他各领域也保持各自的权利与义务。考察这种保证对依存关系有何要求。

### 1403

推论　[`guarantees`](../../PhilosophyLean/HegelSpiritRight.lean#L6379)

任意配置能力时，只要甲经得起任意有限层依赖检查就保证乙也经得起，恰好要求从甲沿需要关系能走到乙。

~~~text
∀(I : 𝒰) (needs : I → I → Prop) (i, j : I) . (∀(can : I → Prop) . Lasting(needs, can, i) ⟶ Lasting(needs, can, j)) ↔ Develops(needs, i, j)
~~~

**范围**　全称遍历能力配置至关重要。甲乙相同可走零步。

### 1404

例证　[`circle_of_offices`](../../PhilosophyLean/HegelSpiritRight.lean#L6390)

三职务单向成环，没有一对直接互相依赖，仍在任何能力配置下各自的持续运作都能保证其余两项。

~~~text
[r : Three → Three → Prop ≔ λ(i, j : Three) . next(i) = j] (∀(i, j : Three) . r(i, j) ⟶ ¬r(j, i)) ∧ (∀(can : Three → Prop) (i, j : Three) . Lasting(r, can, i) ⟶ Lasting(r, can, j))
~~~

**范围**　间接路径已够。用环说明关联，不据此列举现实部门。

## 从合格到任命

[§§291–292，初印本 300–301 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P292>)

> unter denen der Vorzug nichts absolut Bestimmbares ist

任职的客观条件是对能力的认识和证明。合格者有多名，选定其中一人并授权他执行公务，还涉及君主的决定。

### 1405

推论　[`another_qualified`](../../PhilosophyLean/HegelSpiritRight.lean#L7172)

给定这一职位的获任者。若有至少两位不同的人具备任职能力，就有一位具备能力的人有别于获任者。

~~~text
∀(A : 𝒰) (fit : A → Prop) (named : A) . (∃(x, y : A) . fit(x) ∧ fit(y) ∧ x ≠ y) ⟶ (∃(z : A) . fit(z) ∧ z ≠ named)
~~~

**范围**　§292 把任命归于君主的决定。证明只取合格者可以有多位这一点，并未假定任命的依据就是能力的高下。

## 上下两处的监督

[§§295–297，参 §301，初印本 303–305、309–311 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P295>)

> von unten ergänzt

官员向上负责，地方共同体和同业团体也有其权利。自下的检查可以补及上级监督未能深入的个别行为。

### 1406

推论　[`local_check`](../../PhilosophyLean/HegelSpiritRight.lean#L7184)

上级和地方材料合用足以分辨事实，恰当且仅当上级资料相同而事实不同的每一对情况都能由地方资料分开。

~~~text
∀(W, A, B, C : 𝒰) (up : W → A) (localView : W → B) (fact : W → C) . Determines(λ(x : W) . ⟨up(x), localView(x)⟩, fact) ↔ (∀(x, y : W) . up(x) = up(y) ⟶ fact(x) ≠ fact(y) ⟶ localView(x) ≠ localView(y))
~~~

**范围**　针对指定的事实变量，地方资料在其他情况下可以完全相同。

### 1407

推论　[`individual_conduct`](../../PhilosophyLean/HegelSpiritRight.lean#L7195)

设上级与地方的材料合在一起能辨明某项行为。若有上级材料相同而行为有别的情形，就有这样一组情形，地方材料能显出差别。

~~~text
∀(W, A, B, C : 𝒰) (up : W → A) (town : W → B) (act : W → C) . Determines(λ(w : W) . ⟨up(w), town(w)⟩, act) ⟶ (∃(x, y : W) . up(x) = up(y) ∧ act(x) ≠ act(y)) ⟶ (∃(x, y : W) . up(x) = up(y) ∧ act(x) ≠ act(y) ∧ town(x) ≠ town(y))
~~~

**范围**　这里把上级监督所不及的「个别行为」定为所要查明的事。两处材料合用便足够，是对「补足」的一种解释。

## 代表的选派与受托商议

[§§309–311，初印本 318–320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P309>)

> Abgeordneten

代表出自具体社会领域，切身了解行业的需要和障碍。选派出于信任，议员须和其他代表相互告知、说服，商议公共事务。

### 1408

推论　[`deputy`](../../PhilosophyLean/HegelSpiritRight.lean#L7204)

若每个部门都派出代表，凡获派者都熟悉本部门的需要，也都负有商议公共利益的职责，那么各部门都派出了兼具这份见识和职责的代表。

~~~text
∀(S, A : 𝒰) (sent, familiar : S → A → Prop) (common : A → Prop) . (∀(s : S) . ∃(a : A) . sent(s, a)) ⟶ (∀(s : S) (a : A) . sent(s, a) ⟶ familiar(s, a)) ⟶ (∀(s : S) (a : A) . sent(s, a) ⟶ common(a)) ⟶ (∀(s : S) . ∃(a : A) . sent(s, a) ∧ familiar(s, a) ∧ common(a))
~~~

**范围**　§309 交代所议事务，§311 说明切身的了解从何而来。这里按两节说的选派目的列条件，表决结果留待商议。

## 公开发表言论的危险

[§319 附释，初印本 328 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P319>)

> wie ein Funke auf einen Pulverhaufen

第 319 节附释回引第 218 节。黑格尔以火星落处说明判断言论的危险要考虑言论在怎样的环境里发生作用。

### 1409

推论　[`spark`](../../PhilosophyLean/HegelSpiritRight.lean#L7214)

就同一火星说，若落在火药堆上和落在坚实地上所生的危险有别，就没有一种危险程度适用于所有落处。

~~~text
∀(G, D : 𝒰) (danger : G → D) (powder, earth : G) . danger(powder) ≠ danger(earth) ⟶ ¬(∃(d : D) . ∀(g : G) . danger(g) = d)
~~~

**范围**　这是 §319 附释的比喻。黑格尔用它说明言论的危险同接收它的情境有关。式中没有给危险定量。

## 保全和牺牲生命财产

[§324 及附释，初印本 332–333 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P324>)

> Aufopferung ihres Eigentums und Lebens

黑格尔以维持国家的独立和主权来说明公民冒生命和财产危险的义务。附释批评一种计算，它把国家的终极目的限定在保障个人生命和财产上。

### 1410

推论　[`sacrifice`](../../PhilosophyLean/HegelSpiritRight.lean#L7220)

若实际牺牲掉的东西就没有保住，而本要保全的生命或财产中确有一项被牺牲，便没有把原要保全的每一项都保住。

~~~text
∀(A : 𝒰) (atStake, taken, kept : A → Prop) . (∀(x : A) . taken(x) ⟶ ¬kept(x)) ⟶ (∃(x : A) . atStake(x) ∧ taken(x)) ⟶ ¬(∀(x : A) . atStake(x) ⟶ kept(x))
~~~

**范围**　§324 附释针对把保护个人生命财产当作国家唯一终极目的的算法。这里按同一项来核算。正文以维持国家的独立与主权来说明义务。

## 国家间未达协议时的争议裁决

[§§333–334，初印本 338–340 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P334>)

> nur durch Krieg entschieden

条约应当遵守，主权国家之间却没有一个已经设立并强制裁判的共同意志。§334 在特殊意志未达协议的条件下谈战争裁决。

### 1411

推论　[`means_of_decision`](../../PhilosophyLean/HegelSpiritRight.lean#L7228)

设仲裁须得同意，而有关国家没有同意仲裁。再设在各可能结局中，若未达协议而争执得以裁决，就只能诉诸战争。若确有未达协议而得以裁决的可能结局，那么仲裁行不通，并且有一种可能结局是在未达协议时经战争裁决。

~~~text
∀(O : 𝒰) (openTo, agreed, decided, war : O → Prop) (consent, arbitration : Prop) . (arbitration ⟶ consent) ⟶ ¬consent ⟶ (∀(o : O) . openTo(o) ⟶ ¬agreed(o) ⟶ decided(o) ⟶ war(o)) ⟶ (∃(o : O) . openTo(o) ∧ ¬agreed(o) ∧ decided(o)) ⟶ ¬arbitration ∧ (∃(o : O) . openTo(o) ∧ ¬agreed(o) ∧ decided(o) ∧ war(o))
~~~

**范围**　§333 所说的同意仲裁和 §334 所说的达成协议分开记。这里只说一种可能结局，实际是否发生战争仍未定。

**相关校读证明**　[GPR.warIfDecided](../companion/GPR.md#s9) · [GPR.openDispute](../companion/GPR.md#s10) · [GPR.Interstate.retained](../companion/GPR.md#s18) · [GPR.Interstate.envoys](../companion/GPR.md#s19) · [GPR.Interstate.remainsOpen](../companion/GPR.md#s20) · [GPR.Interstate.changedConduct](../companion/GPR.md#s21) · [GPR.Interstate.possibility](../companion/GPR.md#s22) · [GPR.Interstate.noException](../companion/GPR.md#s23)

## 世界历史中的承担者、四项原则和最后一节的和解

[§§346–347、352–360，初印本 346–355 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P354>)

> der welthistorischen Reiche die viere

§347 回指一个民族所担负的原则。§352 先说原则有四项，§353 再依次说明实体性的统一、伦理的个体性、抽象普遍性和精神的和解。§354 依此列出东方、希腊、罗马、日耳曼四个历史世界的名称。§360 收束对和解的叙述。

### 1412

推论　[`once_in_history`](../../PhilosophyLean/HegelSpiritRight.lean#L7238)

若同一民族所担负的时代使命总属同一原则，又以原则相同为同一时代的充分条件，则一个民族至多能担负一个时代的使命。

~~~text
∀(N, E, P : 𝒰) (carries : N → E → Prop) (p : E → P) . (∀(n : N) (i, j : E) . carries(n, i) ⟶ carries(n, j) ⟶ p(i) = p(j)) ⟶ (∀(i, j : E) . p(i) = p(j) ⟶ i = j) ⟶ (∀(n : N) (i, j : E) . carries(n, i) ⟶ carries(n, j) ⟶ i = j)
~~~

**范围**　「在世界历史中开创时代」在这里限于充当一个发展阶段的承担者。§347 回指 §346。由同一原则辨认同一时代，是本次读法补明的条件。

### 1413

概念与条件　[`fourth_principle`](../../PhilosophyLean/HegelSpiritRight.lean#L7245)

把第四种形态写成包含一次返回，把这里的返回限定为从无限对立中返回。若 x 属第四种形态，便有一种以无限对立为特征的形态，x 是从它返回的。

~~~text
∀(S : 𝒰) (fourth : S → Prop) (returns : S → S → Prop) (opposition : S → Prop) (x : S) . (∀(s : S) . fourth(s) ⟶ (∃(t : S) . returns(s, t))) ⟶ (∀(s, t : S) . returns(s, t) ⟶ opposition(t)) ⟶ fourth(x) ⟶ (∃(t : S) . opposition(t) ∧ returns(x, t))
~~~

**范围**　§353 第四项说精神经由无限对立而返回最初的实体性。式中保留了「从何处返回」，四项的数目在 §352 已经提出。

### 1414

概念与条件　[`forms_of_truth`](../../PhilosophyLean/HegelSpiritRight.lean#L7254)

给定同一真理 t，自我意识在国家中见到它的现实，在宗教中有对它的感受和表象，在科学中有对它的概念认识。由此可以说，有一项真理在这三种形式中呈现。

~~~text
∀(T : 𝒰) (actual, represented, understood : T → Prop) (t : T) . actual(t) ⟶ represented(t) ⟶ understood(t) ⟶ (∃(u : T) . actual(u) ∧ represented(u) ∧ understood(u))
~~~

**范围**　§360 末句连续回指「这一真理」。同一性按原句写在三个前提里。此式只标明指代关系。

## 选任、资格与履职内容

[§§288、291–294，初印本 298–302 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P288>)

> in den Korporationen

市镇和行业的特别事务也受较高的国家利益支配。地方选举、上级认可和一般公职所需的能力解决的是选任的不同环节。

### 1415

概念与条件　[`localAndHigher`](../../PhilosophyLean/HegelSpiritRight.lean#L7445)

无人既当选又获认可，等价于每个当选者都未获认可。

~~~text
∀(A : 𝒰) (elected, approved : A → Prop) . ¬(∃(a : A) . elected(a) ∧ approved(a)) ↔ (∀(a : A) . elected(a) ⟶ ¬approved(a))
~~~

**范围**　无人当选时同样成立。此式没有产生一个可以任命的人。

### 1416

推论　[`appointment`](../../PhilosophyLean/HegelSpiritRight.lean#L7473)

若两位不同的人都有能力，资格真假无法单独挑出指定一人。任给任务范围，都可安排所有合格者恰好履行这些任务，使两人的履职范围相同。

~~~text
∀(X, A : 𝒰) (able : A → Prop) (a, b : A) . able(a) ⟶ able(b) ⟶ a ≠ b ⟶ (∀(tasks : X → Prop) . ¬Expresses(able, λ(c : A) . c = a) ∧ (∃(perform : A → X → Prop) . (∀(c : A) . able(c) ⟶ (∀(x : X) . perform(c, x) ↔ tasks(x))) ∧ perform(a) = perform(b)))
~~~

**范围**　安排的存在由给所有人同一任务表见证。未要求一职只能一人担任。

## 查明一次滥权所需的事实

[§§295–297，初印本 303–305 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P295>)

> Mißbrauch der Gewalt

从恢复全部事实收窄到查明一次滥权，所需的信息可以更少。

### 1417

推论　[`complementaryReview`](../../PhilosophyLean/HegelSpiritRight.lean#L7451)

合看上级和地方资料能认出滥权，恰要求上级看来相同的一件滥权和一件无滥权的事必有地方资料的差异。

~~~text
∀(X, Y, Z : 𝒰) (upper : X → Y) (localView : X → Z) (abuse : X → Prop) . Expresses(λ(x : X) . ⟨upper(x), localView(x)⟩, abuse) ↔ (∀(x, y : X) . upper(x) = upper(y) ⟶ abuse(x) ⟶ ¬abuse(y) ⟶ localView(x) ≠ localView(y))
~~~

**范围**　只须区分结论相反的案件，不能要求每两次滥权都可区别。

### 1418

例证　[`aloneInsufficient`](../../PhilosophyLean/HegelSpiritRight.lean#L7461)

若两份是非记录互异算作违规，单看哪一份都不足以判别，合看就够。

~~~text
[bad : 𝔹 × 𝔹 → Prop ≔ λ(x : 𝔹 × 𝔹) . π₁(x) ≠ π₂(x)] ¬Expresses(π₁, bad) ∧ ¬Expresses(π₂, bad) ∧ Expresses(λ(x : 𝔹 × 𝔹) . ⟨π₁(x), π₂(x)⟩, bad)
~~~

**范围**　不相符是这个例子另定的检查标准，未说机关意见有别就是滥权。

## 把争议带到已有法的适用中

[§287，参 §§50–51、79、85、219、298](<https://www.hegel-system.de/de/werke/07/07-01.htm#P287>)

> Subsumtion

政府将既定决定与法律用于特殊事务。回到最初的占有和契约，问该凭哪一种记载解决两人都能提出的请求。

### 1419

例证　[`acquired_then_contracted`](../../PhilosophyLean/HegelSpiritRight.lean#L1182)

从尚无权属的任一状态出发，若出卖人对标的物的意志规定可见，双方相异且都表示同意，契约已声明，标的又可让渡，则有先取得再转让的一对状态，转让后买卖双方都有提出请求的依据。就全部状态说，仅凭谁持物不能判权，凭权属可以。

~~~text
∀(A, X : 𝒰) (start : Holding(A)) . title(start) = none ⟶ (∀(w : Will(A, X)) (thing : X) (visible : Prop) . visible ⟶ (∀(d : Pact(A)) . self(w) = seller(d) ⟶ Agreed(d) ⟶ alienable(d) ⟶ seller(d) ≠ buyer(d) ⟶ (∃(h, k : Holding(A)) . Acquisition(start, determine(abstractFrom(w), thing), thing, visible, h) ∧ Transfer(h, d, k) ∧ Claim(k, seller(d)) ∧ Claim(k, buyer(d)) ∧ ¬Adjudicates(hands[A:=A]) ∧ Adjudicates(title[A:=A]))))
~~~

**范围**　请求或据在手、或据名义，判决标准固定为名义。一般的不可判定量化到全部状态，非单个案例独力证明。

## 公民给付的通约

[§299 及说明，初印本 306–308 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P299>)

> was durch den Staat ihnen zugute kommt

立法所定既有所享也有所给。用货币表示应承担的份额，使市民仍可以自行选择怎样从事活动并取得这笔款项。

### 1420

概念与条件　[`equalBurden`](../../PhilosophyLean/HegelSpiritRight.lean#L7484)

存在某一金额可由两项不同的可行给付达到，等价于价格在可行范围上不具单射性。

~~~text
∀(X : 𝒰) (price : X → ℕ) (possible : X → Prop) . (∃(due : ℕ) (x, y : X) . possible(x) ∧ possible(y) ∧ x ≠ y ∧ price(x) = due ∧ price(y) = due) ↔ ¬(∀(x, y : X) . possible(x) ⟶ possible(y) ⟶ price(x) = price(y) ⟶ x = y)
~~~

**范围**　只对某个金额存在选择。未说每项义务都可替换或计价。

## 等级会议在政府与各社会领域之间的中介作用

[§§302–305，初印本 311–314 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P302>)

> Als vermittelndes Organ

等级会议居政府和分成各领域的人民之间，成员也与官员方面共同发挥中介作用。

### 1421

推论　[`officesAndEstates`](../../PhilosophyLean/HegelSpiritRight.lean#L7497)

若甲需要中项、中项需要乙、乙又需要甲，则任意能力条件下甲与乙能持续运作等价。

~~~text
∀(A : 𝒰) (need : A → A → Prop) (a, m, b : A) . need(a, m) ⟶ need(m, b) ⟶ need(b, a) ⟶ (∀(can : A → Prop) . Lasting(need, can, a) ↔ Lasting(need, can, b))
~~~

**范围**　只要求这些依赖存在，不限其他联系，也未要求三项必为三个不同机关。

## 土地财产的稳定与家内分配

[§§305–307，参 §180，初印本 314–316 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P306>)

> Gunst der Regierungsgewalt

为使这一等级不靠政府或众人的恩惠，也不任意处分家产，黑格尔要求对土地财产的继承作例外安排。模型缩小到分配家产后各份维持生计的数额条件。

### 1422

推论　[`estateAndSupport`](../../PhilosophyLean/HegelSpiritRight.lean#L7515)

最低所需为正时，把全部收入给一方不合双方都有保障的条件。等分且双方够用恰要求总额至少为两倍所需并能整分为两份。

~~~text
∀(income, need : ℕ) . 0 < need ⟶ ¬PermittedDivision(income, need, income) ∧ ((∃(share : ℕ) . share + share = income ∧ need ≤ share) ↔ 2 · need ≤ income ∧ (∃(k : ℕ) . k + k = income))
~~~

**范围**　以自然数计收入，以两人各自够用为判准。对政治独立性、世代连续和长子继承的理由未下结论。

## 各领域派出代表的经验与信任条件

[§§308、310–311，参 §252，初印本 316、318–320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P311>)

> Abordnung

代表须对本领域的事务有经验，受成员信任并由该领域派出。以下把这三项要求落在同一位候选人身上，再查各领域推派人选的条件。

### 1423

推论　[`seats`](../../PhilosophyLean/HegelSpiritRight.lean#L7531)

两个领域各有合资格者时，能各选一名合资格且彼此不同的人，恰在两个候选范围合起来至少有两人时。

~~~text
∀(A : 𝒰) (belongs, sent : 𝔹 → A → Prop) (tested : A → Prop) . (∀(i : 𝔹) . ∃(a : A) . qualified(belongs, sent, tested, i, a)) ⟶ ((∃(choose : 𝔹 → A) . (∀(i : 𝔹) . qualified(belongs, sent, tested, i, choose(i))) ∧ choose(false) ≠ choose(true)) ↔ (∃(a, b : A) . a ≠ b ∧ (∃(i : 𝔹) . qualified(belongs, sent, tested, i, a)) ∧ (∃(j : 𝔹) . qualified(belongs, sent, tested, j, b))))
~~~

**范围**　一人可同时合乎两边的条件，实际选取要求分席。两领域的判据不能直接推广到任意多个领域。

### 1424

反例　[`oneInsider`](../../PhilosophyLean/HegelSpiritRight.lean#L7539)

人人都有所属领域，各领域也都有合资格者，却仍可能选不出两位不同代表。

~~~text
∃(belongs, sent : 𝔹 → 𝔹 → Prop) (tested : 𝔹 → Prop) . (∀(i : 𝔹) . ∃(a : 𝔹) . qualified(belongs, sent, tested, i, a)) ∧ (∀(a : 𝔹) . ∃(i : 𝔹) . belongs(i, a)) ∧ ¬(∃(choose : 𝔹 → 𝔹) . (∀(i : 𝔹) . qualified(belongs, sent, tested, i, choose(i))) ∧ choose(false) ≠ choose(true))
~~~

**范围**　人人都属两个领域且都通过考验，两个领域只委派同一人。卡在派出这一条件。

## 受托商议与事先固定的投票

[§§309–311，初印本 318–320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P309>)

> zur Beratung und Beschließung

受信任的代表就一般事务参与商议，其他人提出的理由也应能进入决定。下例以同一议题在新材料出现前后的表决检验预先固定投票的条件。

### 1425

推论　[`fixedVote`](../../PhilosophyLean/HegelSpiritRight.lean#L7552)

能按议题预先列定与每次实际表决相符的投票表，当且仅当议题相同的两次投票必相同。

~~~text
∀(X, A : 𝒰) (topic : X → A) (vote : X → 𝔹) . (∃(prior : A → 𝔹) . ∀(x : X) . prior(topic(x)) = vote(x)) ↔ (∀(x, y : X) . topic(x) = topic(y) ⟶ vote(x) = vote(y))
~~~

**范围**　只说存在一张相符的表。不能反推它事先就存在、有人发过指令。

### 1426

例证　[`revisedVote`](../../PhilosophyLean/HegelSpiritRight.lean#L7570)

每个原意见都兼容两种情况。若赞成要原已赞成且新材料也支持，事前意见不能独定最终票，加上新材料就能。

~~~text
[earlier : 𝔹 × 𝔹 → 𝔹 ≔ π₁] [after : 𝔹 × 𝔹 → 𝔹 ≔ λ(x : 𝔹 × 𝔹) . π₁(x) ∧ᵦ π₂(x)] (∀(a : 𝔹) . ∃(y, z : 𝔹 × 𝔹) . earlier(y) = a ∧ earlier(z) = a ∧ y ≠ z) ∧ ¬(∃(prior : 𝔹 → 𝔹) . ∀(x : 𝔹 × 𝔹) . prior(earlier(x)) = after(x)) ∧ (∃(rule : 𝔹 → 𝔹 → 𝔹) . ∀(x : 𝔹 × 𝔹) . rule(earlier(x), π₂(x)) = after(x))
~~~

**范围**　只在起初赞成时材料会改变投票。这个例子没有让所有人都改变意见。

### 1427

例证　[`authorizedRevision`](../../PhilosophyLean/HegelSpiritRight.lean#L7584)

每领域有合格人、合计不少于两名，就能选出分属两席的合格者，安排他们见同一证据时同投一票，却没有只依领域预定的表能涵盖所有证据下的投票。

~~~text
∀(A : 𝒰) (belongs, sent : 𝔹 → A → Prop) (tested : A → Prop) . (∀(i : 𝔹) . ∃(a : A) . qualified(belongs, sent, tested, i, a)) ⟶ (∃(a, b : A) . a ≠ b ∧ (∃(i : 𝔹) . qualified(belongs, sent, tested, i, a)) ∧ (∃(j : 𝔹) . qualified(belongs, sent, tested, j, b))) ⟶ (∃(choose : 𝔹 → A) . (∀(i : 𝔹) . belongs(i, choose(i)) ∧ sent(i, choose(i)) ∧ tested(choose(i))) ∧ choose(false) ≠ choose(true) ∧ (∃(vote : A → 𝔹 → 𝔹) . (∀(evidence : 𝔹) . vote(choose(false), evidence) = vote(choose(true), evidence)) ∧ ¬(∃(prior : 𝔹 → 𝔹) . ∀(i, evidence : 𝔹) . prior(i) = vote(choose(i), evidence))))
~~~

**范围**　授权条件照旧。构造让票随证据而变，未由选任制度强制推出这种投法。

## 人数众多时一票的分量

[§311 说明，初印本 320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P311>)

> Gleichgültigkeit gegen das Geben seiner Stimme

个人一票显得微不足道，许多人放弃投票，少数有组织者就可能左右选举。这里列明这一结果要求的票差。

### 1428

推论　[`turnout`](../../PhilosophyLean/HegelSpiritRight.lean#L7600)

设一方全员投票，对方弃投数从零到该方人数。前者人数较少却在实际票数上严格胜出，当且仅当前者人数较少且对方弃投数超过双方原有人数之差。

~~~text
∀(bloc, other, abstain : ℕ) . abstain ≤ other ⟶ (bloc < other ∧ other ∸ abstain < bloc ↔ bloc < other ∧ other ∸ bloc < abstain)
~~~

**范围**　弃投等于原票差时平局。假定这一方全部到场，未从冷漠推算弃投人数。

## 两院复审对一时情绪和偶然多数的约束

[§§312–313，初印本 321 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P313>)

> Reife der Entschließung

分院让决议多经一层考虑，削弱一时情绪和偶然多数的作用。黑格尔更看重等级会议因此较少直接同政府对立。

### 1429

推论　[`secondChamber`](../../PhilosophyLean/HegelSpiritRight.lean#L7608)

加设两院都同意才通过，则共同误准必为第一院误准。至少拦下一项误准，恰在第二院不通过某项第一院误准的议案时。

~~~text
∀(X : 𝒰) (first, second, sound : X → Prop) . (∀(x : X) . Mistake(λ(y : X) . first(y) ∧ second(y), sound, x) ⟶ Mistake(first, sound, x)) ∧ ((∃(x : X) . Mistake(first, sound, x) ∧ ¬Mistake(λ(y : X) . first(y) ∧ second(y), sound, x)) ↔ (∃(x : X) . first(x) ∧ ¬sound(x) ∧ ¬second(x)))
~~~

**范围**　只把通过欠妥议案计为错误。补证亦计入被拒的妥当议案。中介作用尚未入式。

**相关校读证明**　[GPR.lostBill](../companion/GPR.md#s11)

## 会议公开使公众了解政务和官员的能力

[§§314–315，初印本 321–322 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P315>)

> zur Einsicht in den Zustand und Begriff des Staates

知道政务、了解官员的能力，能够形成有根据的公共判断，都与会议公开有关。具体能否增加知识，还要看公布了辩论的哪些部分。

### 1430

推论　[`publishedProceedings`](../../PhilosophyLean/HegelSpiritRight.lean#L7621)

结果连同公布的辩论内容能判明某事，恰在结果一样、该事一真一假的情形下，所公布内容必有区别。

~~~text
∀(X, A, B, C : 𝒰) (outcome : X → A) (debate : X → B) (publish : B → C) (issue : X → Prop) . Expresses(λ(x : X) . ⟨outcome(x), publish(debate(x))⟩, issue) ↔ (∀(x, y : X) . outcome(x) = outcome(y) ⟶ issue(x) ⟶ ¬issue(y) ⟶ publish(debate(x)) ≠ publish(debate(y)))
~~~

**范围**　辩论经过出版环节。现场听得出的区别可以在摘要里消失。

### 1431

推论　[`publicLearning`](../../PhilosophyLean/HegelSpiritRight.lean#L7631)

旧材料能确定的，加上辩论仍能确定。某一事实在此时才可确定，恰要求旧材料容有反例，且辩论把本案同每一这类反例分开。

~~~text
∀(X, A, B : 𝒰) (old : X → A) (debate : X → B) (p : X → Prop) (x : X) . (Established(old, p, x) ⟶ Established(λ(y : X) . ⟨old(y), debate(y)⟩, p, x)) ∧ (Established(λ(y : X) . ⟨old(y), debate(y)⟩, p, x) ∧ ¬Established(old, p, x) ↔ (∃(y : X) . old(x) = old(y) ∧ ¬p(y)) ∧ (∀(y : X) . old(x) = old(y) ⟶ ¬p(y) ⟶ debate(x) ≠ debate(y)))
~~~

**范围**　按与记录相符的全部情况来解释确定，只讨论一个给定情境。学习能力和理解过程未入式。

### 1432

例证　[`recordAndMandate`](../../PhilosophyLean/HegelSpiritRight.lean#L7651)

原先赞成而新证据不支持，可由原意见加证据判明，重复原意见两遍则不行。在实际给定的一例上，增加证据才可确认这种变化条件。

~~~text
[before : 𝔹 × 𝔹 → 𝔹 ≔ π₁] [evidence : 𝔹 × 𝔹 → 𝔹 ≔ π₂] [revise : 𝔹 × 𝔹 → Prop ≔ λ(x : 𝔹 × 𝔹) . π₁(x) = true ∧ π₂(x) = false] Expresses(λ(x : 𝔹 × 𝔹) . ⟨before(x), evidence(x)⟩, revise) ∧ ¬Expresses(λ(x : 𝔹 × 𝔹) . ⟨before(x), before(x)⟩, revise) ∧ Established(λ(x : 𝔹 × 𝔹) . ⟨before(x), evidence(x)⟩, revise, ⟨true, false⟩) ∧ ¬Established(before, revise, ⟨true, false⟩)
~~~

**范围**　谓词只记两项输入。要称作实际改票，还需 §309 例中的投票规则。

## 舆论中的需要、归责和听取

[§§316–319，初印本 322–329 页，参 §218](<https://www.hegel-system.de/de/werke/07/07-01.htm#P317>)

> Die öffentliche Meinung enthält

舆论里有真实的需要，也杂有偏见和偶然的评价。§319 把言论的作用放回表达与听受的具体联系。下例分开检验需要的报告、责任的归属和消息的接受。

### 1433

例证　[`publicMixture`](../../PhilosophyLean/HegelSpiritRight.lean#L7670)

每次如实报告需要却一律指称有责任时，有一例从无信息到能确定需要。报告不能判明是否真负责任，而且可使每次有需要时都有指称。

~~~text
[need : 𝔹 × 𝔹 → Prop ≔ λ(x : 𝔹 × 𝔹) . π₁(x) = true] [responsible : 𝔹 × 𝔹 → Prop ≔ λ(x : 𝔹 × 𝔹) . π₂(x) = true] [view : 𝔹 × 𝔹 → 𝔹 × 𝔹 ≔ λ(x : 𝔹 × 𝔹) . ⟨π₁(x), true⟩] (Established(view, need, ⟨true, false⟩) ∧ ¬Established(λ(x : 𝔹 × 𝔹) . ⋆, need, ⟨true, false⟩)) ∧ ¬Expresses(view, responsible) ∧ (∃(allegation : 𝔹 × 𝔹 → Prop) . ∀(x : 𝔹 × 𝔹) . need(x) ⟶ allegation(view(x)))
~~~

**范围**　最后一项只量化某种指称的存在，即使处处作肯定指称也满足。补证另要求指称确实有错。

**相关校读证明**　[GPR.misplacedBlame](../companion/GPR.md#s12)

### 1434

反例　[`reception`](../../PhilosophyLean/HegelSpiritRight.lean#L7686)

只要有接受者也有不接受者，是否发出指定消息并得到接受，就不能由消息本身判定。

~~~text
∀(A, B : 𝒰) (message : A) (receptive : B → Prop) (u, v : B) . receptive(u) ⟶ ¬receptive(v) ⟶ ¬Expresses(π₁, λ(z : A × B) . π₁(z) = message ∧ receptive(π₂(z)))
~~~

**范围**　接受取决于听者，所有消息与听者的组合都容许。具体言论的法律责任需其他条件。

## 舆论末尾回到君权

[§320，初印本 329 页，参 §279，初印本 285 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P320>)

> Subjektivität als identisch mit dem substantiellen Willen

§320 从舆论中各自发表意见的主体性回到同实体性意志合一的主体性。黑格尔由此重提君权。

### 1435

推论　[`princely_power`](../../PhilosophyLean/HegelSpiritRight.lean#L7695)

若有与实体性意志同一的主体性环节，这种主体性具有人格形式，而人格形式又体现于具体的人，则有人体现这种同实体性意志合一的主体性。

~~~text
∀(X, A : 𝒰) (united, personal : X → Prop) (embodies : A → X → Prop) . (∃(m : X) . united(m)) ⟶ (∀(m : X) . united(m) ⟶ personal(m)) ⟶ (∀(m : X) . personal(m) ⟶ (∃(a : A) . embodies(a, m))) ⟶ (∃(a : A) (m : X) . embodies(a, m) ∧ united(m))
~~~

**范围**　§320 在舆论之后重提君权的概念。从主体性到个人这一步据 §279 补入，证明调用第 1396 条。

## 国家间的条约与履行

[§333，初印本 338–339 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P333>)

> gehalten werden sollen

黑格尔将国际法的一般原则同个别条约的特定内容分开。一般原则是条约应当遵守。权利的现实仍取决于各国的特殊意志。

### 1436

概念与条件　[`treaty`](../../PhilosophyLean/HegelSpiritRight.lean#L1202)

设「条约应当遵守」在一切场合都成立，国家之间先前的关系符合条约，后来不再符合。那么这项原则先前有效，后来关系不再符合条约时也仍有效。

~~~text
∀(X : 𝒰) (ought, conforms : X → Prop) (before, after : X) . (∀(x : X) . ought(x)) ⟶ conforms(before) ⟶ ¬conforms(after) ⟶ (ought(before) ∧ conforms(before)) ∧ ought(after) ∧ ¬conforms(after)
~~~

**范围**　这里前后沿用的是国际法的一般原则。某一条约后来是否仍有效，须看这项条约本身。

## 世界历史的进展和一个时代的承担者

[§§342–347，初印本 344–347 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P347>)

> nur einmal Epoche machen

§347 把实现一定原则的使命交给一个民族，说其余民族的精神对这项绝对权利而言是无权的。要了解这里所说的阶段，还须回到 §343 对精神把握自己的说明。

### 1437

推论　[`stage_bearer`](../../PhilosophyLean/HegelSpiritRight.lean#L1210)

固定当下的发展阶段。若其承担者享有黑格尔所称的这项权利，又若某民族一旦承担此阶段，其他民族就都无此权利，那么本阶段至多有一个承担民族。

~~~text
∀(A : 𝒰) (carries, entitled : A → Prop) . (∀(a : A) . carries(a) ⟶ entitled(a)) ⟶ (∀(a : A) . carries(a) ⟶ (∀(b : A) . b ≠ a ⟶ ¬entitled(b))) ⟶ (∀(a, b : A) . carries(a) ⟶ carries(b) ⟶ b = a)
~~~

**范围**　§347 原文有 rechtlos。排他性是黑格尔赋予这一地位的规定。第 1412 条所计的则是一个民族能担负几个时代的使命。

### 1438

推论　[`grasping_anew`](../../PhilosophyLean/HegelSpiritRight.lean#L1220)

若每次完成的自我把握又成为下一次把握的对象，而且这次再把握相对于它所把握的那一次处在更高阶段，则每次完成的自我把握，都有一次以它为对象且处在更高阶段的把握。

~~~text
∀(X : 𝒰) (completed : X → Prop) (grasps, higher : X → X → Prop) . (∀(x : X) . completed(x) ⟶ (∃(y : X) . grasps(y, x))) ⟶ (∀(y, x : X) . grasps(y, x) ⟶ higher(y, x)) ⟶ (∀(x : X) . completed(x) ⟶ (∃(y : X) . grasps(y, x) ∧ higher(y, x)))
~~~

**范围**　§343 用「再把握这一把握」说明精神同前一阶段的联系。每次都发生再把握，是对过渡的条件性读法。

## 宗教领域与世俗领域的和解

[§§359–360，初印本 354–355 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P360>)

> die freie begriffene Erkenntnis

第 360 节先讲世俗与宗教这两个领域的对立怎样失去力量，再说自我意识在国家、宗教、科学中如何把握同一真理。第 1439 条是编者对前两种呈现的检验，第 1440 条取原段关于和解的判断。

### 1439

推论　[`common_truth`](../../PhilosophyLean/HegelSpiritRight.lean#L1237)

国家和宗教各自能判定某项真理，恰在每一步保持国家呈现或宗教呈现不变的任意有限链上，这项真理都从首项传至末项。

~~~text
∀(X, Y, Z : 𝒰) (state : X → Y) (faith : X → Z) (truth : X → Prop) . Expresses(state, truth) ∧ Expresses(faith, truth) ↔ (∀(a, b : X) . Connected(state, faith, a, b) ⟶ truth(a) ⟶ truth(b))
~~~

**范围**　允许不同步骤换用不同呈现。未要求两者的形式相同。补证另问纳入科学这第三种呈现还需什么。

**相关校读证明**　[GPR.threeWays](../companion/GPR.md#s13) · [GPR.independentView](../companion/GPR.md#s14)

### 1440

推论　[`reconciliation`](../../PhilosophyLean/HegelSpiritRight.lean#L1253)

设宗教领域进入世俗生活、世俗领域发展到法和法律的合理性，二者合在一起使和解成为客观的。再设这种和解使国家成为理性的现实。若上述两种变化发生，便有客观的和解，国家也成为理性的现实。

~~~text
∀(X : 𝒰) (worldly, lawful, reconciled, actual : X → Prop) . (∀(x : X) . worldly(x) ⟶ lawful(x) ⟶ reconciled(x)) ⟶ (∀(x : X) . reconciled(x) ⟶ actual(x)) ⟶ (∀(x : X) . worldly(x) ⟶ lawful(x) ⟶ reconciled(x) ∧ actual(x))
~~~

**范围**　§§359–360 所说的变化还包含两者的冲突及其共同根源。这里抽出 §360 末句中先后用到的两重判断。

## 法权给予的许可

[§38，抽象法导入](<https://www.hegel-system.de/de/werke/07/07-01.htm#P38>)

> eine Erlaubnis oder Befugnis

抽象法在具体行动中给出权限，其必然性先表现为不得侵犯人格和由此而来的权利。两条原索引缺页码的定理据此定位。

### 1441

推论　[`optional_exercise`](../../PhilosophyLean/HegelRight.lean#L24)

若有合乎法的做法行使此权，也有合乎法的做法不行使，则行使被许可且并非必需。

~~~text
∀(Course : 𝒰) (lawful, exercise : Course → Prop) . Permitted(lawful, exercise) ⟶ Permitted(lawful, λ(choice : Course) . ¬exercise(choice)) ⟶ Permitted(lawful, exercise) ∧ ¬Required(lawful, exercise)
~~~

**范围**　合法途径有两个不同见证。对这次是否另负伦理义务不下断言。

### 1442

例证　[`exercise_optional_and_violation_excluded`](../../PhilosophyLean/HegelRight.lean#L43)

给定行使、暂不行使和侵犯他人权利三种选择，前两种合法时，在只排除第三种的规定下，行使可选，侵犯不获许可。

~~~text
(Permitted(lawfulHere, exerciseHere) ∧ ¬Required(lawfulHere, exerciseHere)) ∧ ¬Permitted(lawfulHere, λ(choice : Course) . choice = violateAnothersRight)
~~~

**范围**　把抽象法的限制写入合法路径，再检查限定内的自由。禁止侵犯是输入。

## 仅按持有者分类对契约纠纷裁断的影响

[§287，参 §§79、85、219、275](<https://www.hegel-system.de/de/werke/07/07-01.htm#P287>)

> Subsumtion

回看契约完成而尚未交付的情形，检验从一般规范到个案裁决之间的分类是否保留了必要事实。

### 1443

反例　[`constitutional_case`](../../PhilosophyLean/HegelSpiritRight.lean#L1168)

买卖双方不同、卖者持物而权属已转，双方都有主张依据。按在手人分类，无论事后如何处理都无法普遍判对所有人的权属，按权属记载则可以。

~~~text
∀(A, Z : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∀(decideCase : Option(A) → Z) . (Claim(k, seller(d)) ∧ Claim(k, buyer(d))) ∧ ¬(∀(a : A) . Governs(hands, decideCase, λ(j : Holding(A)) . title(j) = some(a))) ∧ Adjudicates(title[A:=A]))
~~~

**范围**　下游只能使用传入的材料。并未否认法庭可另查契约来纠正分类。
