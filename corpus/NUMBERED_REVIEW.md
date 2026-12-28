# 4,737 条编号命题的公式与中文回译

[逐条核读](notes/README.md) · [读本 548 项](READER_REVIEW.md) · [各轮说明](SEMANTICS.md) · [全部原评语、题目和定义摘录](data/numbered_review.json) · [重建题本](tools/numbered_review.py)

原有 4,391 条和七章 346 条各呈现一次，分给 25 个同模型 AI 会话。各组内次序打乱。每题只给临时题号、符号式、中文回译及定义摘录的索引。会话可读对应的定义，看不到原段、段落解读、范围说明、证明过程或其他会话的评语。

保留同义的意译。若量词、条件、指代、数值或推论方向的差别会改变判断，记有差异。仅凭所给材料无法决定的记存疑。本轮未混入刻意改写的题。同一模型在写作和评阅时可能沿用同一误读，尤其是定义本身已经体现某种解释时。

| 评阅时的材料 | 一致 | 有差异 | 存疑 | 题数 |
| --- | ---: | ---: | ---: | ---: |
| 原式和当时的回译 | 4625 | 103 | 9 | 4,737 |

原样呈现中，4,625/4,737 获判一致（97.6%）。每对原式与回译只给一个会话评阅，故这一列不能用来计算评阅者之间的一致率。

## 逐书统计

末列只计评阅后中文回译有变动的条目，包含顺读相邻条目时补明的前提。款目下的语境、范围注、原典定位或其他文字的变化另见正文。各项保留评阅时的判词。

| 核读页 | 条目 | 一致 | 有差异 | 存疑 | 回译有改动 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [康德《纯粹理性批判》](notes/entries/01-KrV.md) | 326 | 316 | 9 | 1 | 241 |
| [康德《实践理性批判》](notes/entries/02-KpV.md) | 190 | 182 | 8 | 0 | 109 |
| [康德《判断力批判》](notes/entries/03-KU.md) | 224 | 219 | 5 | 0 | 151 |
| [黑格尔《精神现象学》](notes/entries/04-PhG.md) | 193 | 192 | 1 | 0 | 191 |
| [黑格尔《哲学科学全书》](notes/entries/05-Enz.md) | 222 | 214 | 8 | 0 | 216 |
| [黑格尔《法哲学原理》](notes/entries/06-GPR.md) | 288 | 280 | 8 | 0 | 281 |
| [黑格尔《逻辑学》](notes/entries/07-WdL.md) | 344 | 334 | 10 | 0 | 336 |
| [弗雷格](notes/entries/08-Frege.md) | 571 | 557 | 11 | 3 | 289 |
| [罗素](notes/entries/09-Russell.md) | 528 | 507 | 19 | 2 | 69 |
| [维特根斯坦《逻辑哲学论》](notes/entries/10-Wittgenstein.md) | 309 | 305 | 2 | 2 | 309 |
| [卡尔纳普](notes/entries/11-Carnap.md) | 348 | 344 | 4 | 0 | 62 |
| [麦克法兰](notes/entries/12-MacFarlane.md) | 216 | 211 | 4 | 1 | 214 |
| [布兰顿](notes/entries/13-Brandom.md) | 191 | 184 | 7 | 0 | 191 |
| [维勒曼](notes/entries/14-Velleman.md) | 159 | 157 | 2 | 0 | 150 |
| [韦瑟森](notes/entries/15-Weatherson.md) | 282 | 277 | 5 | 0 | 211 |
| [亚里士多德](notes/entries/16-Aristotle.md) | 50 | 50 | 0 | 0 | 0 |
| [笛卡尔](notes/entries/17-Descartes.md) | 44 | 44 | 0 | 0 | 0 |
| [斯宾诺莎](notes/entries/18-Spinoza.md) | 134 | 134 | 0 | 0 | 8 |
| [莱布尼茨](notes/entries/19-Leibniz.md) | 23 | 23 | 0 | 0 | 2 |
| [休谟](notes/entries/20-Hume.md) | 23 | 23 | 0 | 0 | 5 |
| [胡塞尔](notes/entries/21-Husserl.md) | 23 | 23 | 0 | 0 | 0 |
| [马克思](notes/entries/22-Marx.md) | 49 | 49 | 0 | 0 | 1 |

与评阅当时相比，现有 3,036 条回译改过。另见[命题修订](REVISIONS.md)，相关旧评语只适用于旧命题。

## 有差异与存疑的各条

例见 [2540](notes/entries/09-Russell.md#2540)。罗素把二和四移到无穷列末尾。书中从一开始计数，Lean 的下标从零开始。删去的两个下标是一和三。当时这层约定只在范围注里，现行回译直接给出下标。这种读法上的迟疑与漏写严格全序等数学条件可逐条区分。

下列链接通往段落、范围与 Lean。原评语逐字保留，有些评语的判断须结合原段重看。命题与回译的评阅结果不能用来计算原典解释的准确率。

## 康德《纯粹理性批判》

### 0108

[对读与证明](notes/entries/01-KrV.md#0108)

~~~text
∀(inItself, external, internal, appearance, independent, valid : Prop) . inItself ∨ appearance ⟶ (inItself ⟶ external ∨ internal) ⟶ (external ⟶ ¬independent) ⟶ (inItself ⟶ internal ⟶ ¬valid) ⟶ independent ⟶ valid ⟶ appearance
~~~

**评阅时的回译**　设对象穷尽于自在之物和现象两种考虑。若针对自在之物的概念只可能取自对象或取自主体，前一路损失经验独立性，后一路无从保证对象效力，则兼有独立性和效力时须落在现象一边。

**G01-134　有差异**　自在且取自主体时，公式要求对象效力不成立。无从保证效力仍容许实际有效，因而不足以凭独立和有效排除这一路。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(inItself, external, internal, appearance, independent, valid : Prop) . inItself ∨ appearance ⟶ (inItself ⟶ external ∨ internal) ⟶ (inItself ⟶ external ⟶ ¬independent) ⟶ (inItself ⟶ internal ⟶ ¬valid) ⟶ independent ⟶ valid ⟶ appearance
~~~

**现行回译**　设对象按自在之物或按现象来考虑。若按自在之物考虑，概念须取自对象或取自主体。在这一考察下，取自对象就不独立于经验。若按自在之物考虑而概念取自主体，则仅凭主体所出的概念不能规定对象的性状。在这些假定下，兼有经验独立性与对象效力时就须按现象考虑。

### 0125

[对读与证明](notes/entries/01-KrV.md#0125)

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ (∀(n : ℕ) (d : D) . below(zero, d) ⟶ Descent(below, zero, d, n))
~~~

**评阅时的回译**　若零之上的每一度与零之间都有另一度，就能从任一正度作任意指定有限步数的下降，末项仍在零之上。

**G01-150　有差异**　公式只要求存在 c 满足零低于 c 且 c 低于 d，未要求 c 异于 d。若唯一正度 d 与自身有此关系，公式仍能反复下降，回译的“另一度”却不存在。

**现行回译**　若每个高于零的度和零之间都有一个中间度，就可以从任一正度起往下取任意指定的有限步，末项仍高于零。

### 0165

[对读与证明](notes/entries/01-KrV.md#0165)

~~~text
∃(p, q : ℕ → ℕ) . (∀(x, y : ℕ) . p(x) < p(y) ↔ q(x) < q(y)) ∧ q(1) ∸ q(0) ≠ p(1) ∸ p(0)
~~~

**评阅时的回译**　两张刻度可在所有先后比较上一致，从零号到一号的读数差仍不同。

**G02-057　有差异**　公式比较自然数截断差。回译未说明截断，若两张刻度从零号到一号都下降且降幅不同，通常的读数差不同而截断差都为零。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(S : 𝒰) (present : ℕ → S → Prop) (s : S) (i, j, k : ℕ) . i ≤ j ⟶ j ≤ k ⟶ (∀(t : ℕ) . i ≤ t ⟶ t ≤ j ⟶ present(t, s)) ⟶ (∀(t : ℕ) . j ≤ t ⟶ t ≤ k ⟶ present(t, s)) ⟶ (∀(t : ℕ) . i ≤ t ⟶ t ≤ k ⟶ present(t, s)) ∧ k ∸ i = (j ∸ i) + (k ∸ j)
~~~

**现行回译**　在自然数刻度上，若同一物在相接的两段时间内都始终实存，它在整个区间也始终实存，且全段时长等于两段时长之和。

### 0188

[对读与证明](notes/entries/01-KrV.md#0188)

~~~text
∀(R, S, W : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ (∀(actual : W) (borrowedChange : Prop) . borrowedChange ⟶ (∃(proof : Ground(actual, Necessary, λ(w : W) . ∀(n : ℕ) . event(u(w), n) ⟶ ObjectiveOrder(k(w), n))) . Independent(proof) ∧ ¬Pure(proof, borrowedChange)))
~~~

**评阅时的回译**　沿用这些条件，若变易概念有经验来源，则有一份关于事件次序的论证，推理根据独立于经验而概念材料未达纯粹。

**G02-025　存疑**　“沿用这些条件”没有可核的所指，无法确认是否逐情形要求三重综合或统觉。独立而不纯粹与给定经验来源相合。

**现行回译**　沿用上一项的知性、图型和综合条件，取族内任一情形为实际情形。若以外加条件标记变易概念取自经验，就能构造一份给出事件客观次序的论证，其推理根据独立于经验，概念材料却不纯粹。

### 0223

[对读与证明](notes/entries/01-KrV.md#0223)

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) . (∀(x, y : R) . Framed(s, x) ⟶ path(p, x, y) ⟶ Framed(s, y)) ⟶ (∀(y : R) . Actual(p, y) ⟶ Framed(s, y))
~~~

**评阅时的回译**　若从知觉可循的路径保留感性形式，则按直接知觉或经这样的路径定义的现实者都有时间形式，属于外表象时另有空间形式。

**G02-127　有差异**　公式要求任意具感性形式的 x 沿许可路径都保留形式。回译仅说从知觉可循的路径，未覆盖具形式但未被知觉的起点。

**现行回译**　若从任一具备感性形式的表象出发，沿许可的路径所及的表象也具备这些形式，则直接知觉或从知觉沿路径所及的现实者都有时间形式，属外表象时另有空间形式。

### 0245

[对读与证明](notes/entries/01-KrV.md#0245)

~~~text
∀(T, K : 𝒰) (prior : T → T → Prop) (world : T → Prop) (conditions : T → K) . (∀(u, t : T) . prior(u, t) ⟶ (∀(v : T) . prior(v, t) ⟶ ¬world(v)) ⟶ conditions(t) = conditions(u)) ⟶ (∀(t : T) . Begins(prior, world, t) ⟶ HasGround(conditions, world, t)) ⟶ ¬(∃(t : T) . Begins(prior, world, t))
~~~

**评阅时的回译**　若过去全空时，开端与每个更早时刻的条件相同，又要求每个开端都有以这些条件为凭的充分标志，则不存在开端。

**G02-014　有差异**　条件相同要求涵盖一切此前全空的时刻 t，哪怕世界在 t 仍不存在。回译限于开端，额外要求世界已在 t 存在。

**现行回译**　任取时刻 t，若此前世界始终不存在，t 的条件就和每个更早时刻相同。又设世界每次开始时都有依这些条件而定、足以保证它存在的标志。由此推出世界没有这样的开端。

### 0255

[对读与证明](notes/entries/01-KrV.md#0255)

~~~text
∀(E : 𝒰) (e : E) (law : E → Prop) . law(e) ⟶ (∃(w : Standpoint(E)) . law(appearance(w)) ∧ freedom(w) ∧ necessaryGround(w)) ∧ ¬Settled(SameEvidence[E:=E], freedom) ∧ ¬Settled(SameEvidence[E:=E], necessaryGround)
~~~

**评阅时的回译**　给定一个守规律的现象，可配一立场同时肯定自由和必然根据，也能在现象不变时改变这两种判断。

**G02-153　有差异**　公式只要求某立场的现象守规律，未写其现象等于给定的 e。两项不可判定也各自陈述，未指定都在 e 上改变判断。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(searchForEmpiricalConditions, positsIndependentMember, excludesIntelligibleGroundOfWhole : Prop) . (searchForEmpiricalConditions ⟶ ¬positsIndependentMember) ⟶ searchForEmpiricalConditions ⟶ (¬excludesIntelligibleGroundOfWhole) ⟶ searchForEmpiricalConditions ∧ ¬positsIndependentMember ∧ ¬excludesIntelligibleGroundOfWhole
~~~

**现行回译**　若经验规则要求继续寻找条件，这一要求排除把系列中的一项立作绝对独立者，而规则又未排除整个系列以理知者为根据，三项限定就同时成立。

### 0283

[对读与证明](notes/entries/01-KrV.md#0283)

~~~text
∀(n : ℕ) . ∃(ask, given : ℕ → ℕ → Prop) . (∀(i, j : ℕ) . given(i, j) ⟶ ask(i, j)) ∧ (∀(k : ℕ) . ∃(x : ℕ) . Steps(ask, 0, k, x)) ∧ Steps(given, 0, n, n) ∧ ¬(∃(x : ℕ) . Steps(given, 0, n + 1, x))
~~~

**评阅时的回译**　任给截止数，可让每一已给联系都属可追问的联系，可追问的链达到任一有限步，而已给链恰能走到该步、不能再多一步。

**G02-159　有差异**　公式指定两类链都从零出发，且已给链走 n 步须到达编号 n。回译只交代最大步数，未交代起点与终点编号。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(magnitudeDeterminedInRegress, givenBeforeRegress, presupposesGivenInfinity, indefiniteAdvance : Prop) . (magnitudeDeterminedInRegress ⟶ ¬givenBeforeRegress) ⟶ (presupposesGivenInfinity ⟶ givenBeforeRegress) ⟶ magnitudeDeterminedInRegress ⟶ indefiniteAdvance ⟶ indefiniteAdvance ∧ ¬presupposesGivenInfinity
~~~

**现行回译**　若大小在回溯中才得到规定，预设已给的无限大小又须在此以前已经给出大小，那么在依规则向不定远处推进时，不得预设这样的已给无限。

### 0296

[对读与证明](notes/entries/01-KrV.md#0296)

~~~text
∀(Angle : 𝒰) (join : Angle → Angle → Angle) . (∀(x, y, z : Angle) . join(x, join(y, z)) = join(join(x, y), z)) ⟶ (∀(a, b, c, d, e, line, right : Angle) . join(a, line) = join(right, right) ⟶ line = join(d, e) ⟶ d = b ⟶ e = c ⟶ join(join(a, b), c) = join(right, right))
~~~

**评阅时的回译**　若角的合并满足结合律，一角与余角合成两直角，余角可分成两角又分别等于另两个内角，则三内角合成两直角。

**G02-147　有差异**　公式要求一角与另一角合成两直角，几何术语应为“补角”。“余角”按通常定义与原角合成一直角。

**现行回译**　若角的合并满足结合律，三角形一内角与它的补角合成两直角，且该补角可分成两角，分别等于另两个内角，则三内角合成两直角。

### 0308

[对读与证明](notes/entries/01-KrV.md#0308)

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(govern, beyond, options : W → Prop) (v : W) . r(w, v) ⟶ ¬(govern(v) ∧ beyond(v)) ⟶ (∀(adopt : Prop) . adopt ⟶ (∃(z : W) . options(z)) ⟶ (∀(z : W) . options(z) ⟶ govern(z)) ⟶ (∀(z : W) . options(z) ⟶ beyond(z)) ⟶ ([q : W → Prop ≔ λ(z : W) . govern(z) ∧ beyond(z)] Faith(practicalGround(adopt, options, q), Argument(base, q)) ∧ ¬Knowledge(practicalGround(adopt, options, q), Argument(base, q))))))
~~~

**评阅时的回译**　若基础前提从起点沿关系保真，且有可及反例不兼具两项信念内容，而主体已采纳道德准则，实践选项非空且全都要求两项内容，则在简式定义下为信而非知。

**G02-136　有差异**　公式分别要求全部基础前提在起点成立和沿关系保真。回译只说从起点沿关系保真，起点为假的前提也能满足保真条件。

**现行回译**　若各条基础前提都沿给定关系保真，且在起点全部成立，有一个从起点可达的情形不兼有两项信念内容，而主体已采纳道德准则，实践选项非空且全都要求两项内容，则在简式定义下为信而非知。

## 康德《实践理性批判》

### 0393

[对读与证明](notes/entries/02-KpV.md#0393)

~~~text
∃(likes, v, w : 𝔹 → 𝔹 → Prop) . likes(true, true) ∧ v(true, true) ∧ ¬Shared(likes, v) ∧ Shared(likes, w) ∧ ¬Universal(w)
~~~

**评阅时的回译**　一个人有某好恶且该规定对他有效，仍可有同好者不受它约束。另一规定可覆盖全部同好者，却仍非普遍有效。

**G03-010　有差异**　不满足 Shared 只要求另有一对主体和条件喜欢而规定无效，可能仍是原主体换了条件，不能保证有另一位同好者。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (law, objective, subjective, aPriori : X ⟶ Prop) . (∀(x : X) . law(x) ⟶ objective(x) ∧ subjective(x)) ⟶ (∀(x : X) . law(x) ⟶ aPriori(x)) ⟶ ∀(x : X) . law(x) ⟶ aPriori(x) ∧ objective(x) ∧ subjective(x)
~~~

**现行回译**　若法则是既客观又主观的自由原则，并且是先天的，则三项规定同时属于这条法则。

### 0397

[对读与证明](notes/entries/02-KpV.md#0397)

~~~text
∀(W, A : 𝒰) (member, indifferent, accept : A → W → Prop) (aids : A → A → W → Prop) (self : A) . (∀(w : W) . member(self, w) ⟶ accept(self, w) ⟶ (∃(a : A) . member(a, w) ∧ aids(a, self, w))) ⟶ (∀(a : A) (w : W) . indifferent(a, w) ⟶ ¬aids(a, self, w)) ⟶ ¬Pass(member, indifferent, accept, self)
~~~

**评阅时的回译**　若自身作为成员接受某秩序就必须有人能援助自己，而漠然者一概不援助自己，则没有自己身处其中、所有成员都漠然且自己能接受的秩序。

**G03-174　有差异**　公式要求接受时有一名成员援助自己。回译只说有人能援助，域外的人也可能援助，不能由全体成员漠然推出无人援助。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A, W, C : 𝒰) (member, indifferent : A → W → Prop) (need : W → C → Prop) (canHelp : A → W → C → Prop) (w : W) . (∀(a : A) . member(a,w) ⟶ indifferent(a,w)) ⟶ (∀(a : A) (c : C) . member(a,w) ⟶ indifferent(a,w) ⟶ need(w,c) ⟶ ¬canHelp(a,w,c)) ⟶ ¬(∃(c : C) (a : A) . need(w,c) ∧ member(a,w) ∧ canHelp(a,w,c))
~~~

**现行回译**　对给定秩序，若所有成员都采取漠然对待他人急难的准则，而持此准则的成员在我有需要的每一场合都不会相助，就没有一个我有需要的场合还能指望某位成员相助。

### 0436

[对读与证明](notes/entries/02-KpV.md#0436)

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(prudence : A → I → Prop) . Material(prudence) ⟶ (∀(o : Order(W)) . ¬NaturalNecessity(o) ⟶ (∀(mediated : Prop) . Alternatives(l, prudence, o, mediated) ↔ mediated)))
~~~

**评阅时的回译**　在上述条件下若纯自然秩序还不保证有德必得相称幸福，则所列四路的析取成立，恰好当经中介的联结成立。

**G03-179　有差异**　“上述条件”没有交代审慎原则依赖可缺的欲求。若审慎与普遍法则重合，四路析取可不经中介即成立，须补明这一前提。

**现行回译**　设立法原则对每一主体在所有条件下都有效。审慎原则的适用以某种欲求为条件，而有主体在某些条件下并无这种欲求。再设自然秩序不保证有德者必得相称的幸福。则所列四路的析取成立，恰好当经中介的联结成立。

### 0457

[对读与证明](notes/entries/02-KpV.md#0457)

~~~text
∀(limit : ℕ) . ∃(met : ℕ → ℕ → Prop) . Continuance(progressModel, true) ∧ (∀(k, n : ℕ) . n ≤ limit ⟶ (met(k, n) ↔ k ≤ n)) ∧ (∀(k, n, m : ℕ) . met(k, n) ⟶ n ≤ m ⟶ met(k, m)) ∧ ¬EventuallyAll(met)
~~~

**评阅时的回译**　任取有限截止点，可有一历程一直存续，在此前逐步符合预期，已达到者也都保留，却有些要求始终达不到。

**G03-137　有差异**　“逐步符合预期”没有说明截止点也包含在内，且此前第 n 步恰好满足编号不大于 n 的项。单说逐步进展漏掉了这一精确条件。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (experiencedImprovement, steadfastResolve, reasonToHope : X ⟶ Prop) . (∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x)) ⟶ (∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x) ⟶ reasonToHope(x)) ⟶ ∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x) ∧ reasonToHope(x)
~~~

**现行回译**　若经考验的进步使主体认识到坚持的决心，而这些又给他继续进步的希望，则他既认识到这种决心，也有理由怀抱希望。

### 0471

[对读与证明](notes/entries/02-KpV.md#0471)

~~~text
∀(X : 𝒰) (desired : X → Prop) . (∃(x : X) . desired(x)) ⟶ (∃(yearns : 𝔹 → Prop) (real : 𝔹 → X → Prop) . (∀(b : 𝔹) . yearns(b)) ∧ (∀(b : 𝔹) (x : X) . real(b, x) ⟶ desired(x)) ∧ ¬(∀(b : 𝔹) . yearns(b) ⟶ (∃(x : X) . real(b, x))))
~~~

**评阅时的回译**　给定一种愿望所指的描述，可使两种情形都热望，所设实存者也都符合这种描述，却不能保证有热望就有相应实存者。

**G03-055　有差异**　公式先要求至少有一个对象满足所欲描述，给定一种描述本身没有保证它有实例。可改成给定至少有一候选对象符合的描述。

**现行回译**　给定至少有一个候选对象符合的愿望描述，可让两种情形里都有热望，所有实际存在的对象都符合这项描述，仍不能保证只要有热望就有实存对象。

### 0478

[对读与证明](notes/entries/02-KpV.md#0478)

~~~text
∃(law, gain : 𝔹 → 𝔹) . (∃(x : 𝔹) . Worth(response(law, form, x))) ∧ (∀(x : 𝔹) . ¬Worth(response(gain, matter, x))) ∧ (∀(x : 𝔹) . conforms(response(gain, matter, x))) ∧ ¬(∀(x : 𝔹) . conforms(response(gain, matter, x)) ⟶ conforms(response(law, form, x)))
~~~

**评阅时的回译**　可有法则动机带来有价值行为的一例，利益动机下全无这种价值却全都合规，而法则动机下仍有不合规的一例。

**G03-070　有差异**　按 response 定义，法则方案一旦不合规，实际动机会改为质料。末句应说法则方案仍有不合规例，不能称其出于法则动机。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (observation, showsReceptivity, provesImprovement : X ⟶ Prop) . (∀(x : X) . observation(x) ⟶ showsReceptivity(x)) ⟶ (∀(x : X) . observation(x) ⟶ ¬provesImprovement(x)) ⟶ (∃(x : X) . observation(x)) ⟶ ∃(x : X) . showsReceptivity(x) ∧ ¬provesImprovement(x)
~~~

**现行回译**　若这里的观察显示人能感受这种动因，尚未证实道德改善的效果，则有这样的观察时就有感受力的证据，而不能凭它证实改善。

### 0481

[对读与证明](notes/entries/02-KpV.md#0481)

~~~text
∀(i : ℕ) . ∃(a, b : ℕ → Deed) . (∀(n : ℕ) . n < i + 1 ⟶ a(n) = b(n) ∧ HappinessMotive(a(n))) ∧ (∀(n : ℕ) . conforms(a(n)) ∧ conforms(b(n))) ∧ SteadyFrom(a, i + 1) ∧ ¬(∃(k : ℕ) . SteadyFrom(b, k))
~~~

**评阅时的回译**　任给一段正的初期长度，都有两条外观始终合规、初期动机同为求福的历程。一条此后一直出于义务，另一条始终达不到这样的阶段。

**G03-150　有差异**　公式要求初期两历程逐步为同一行为。合规且同有求福动机仍容许一方兼有形式动机，未保证完整动机相同，宜补明初期行为逐项相同。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (lastingAndExact, pureMoralInterest, merelyByGain : X ⟶ Prop) . (∀(x : X) . lastingAndExact(x) ⟶ pureMoralInterest(x)) ⟶ (∀(x : X) . merelyByGain(x) ⟶ ¬pureMoralInterest(x)) ⟶ ∀(x : X) . merelyByGain(x) ⟶ ¬lastingAndExact(x)
~~~

**现行回译**　若持久而准确的遵循要求纯粹道德兴趣，单凭利益的行为又没有这项兴趣，则单凭利益达不到这里所要求的遵循。

### 0482

[对读与证明](notes/entries/02-KpV.md#0482)

~~~text
∀(X : 𝒰) (cases : X → Deed) (i : ℕ) . ∃(a, b : Pupil(X)) . Trained(cases, a) ∧ Trained(cases, b) ∧ Evidence(i, a, b) ∧ (∀(n : ℕ) . n < i ⟶ Worth(practice(b, n))) ∧ SteadyFrom(practice(a), 0) ∧ ¬(∃(k : ℕ) . SteadyFrom(practice(b), k)) ∧ ¬Settled(Evidence(i), λ(p : Pupil(X)) . ∃(k : ℕ) . SteadyFrom(practice(p), k))
~~~

**评阅时的回译**　任取练习集和有限考察期，两名学生都可爱好判断且逐例评对，早期行为完全相同、都有道德价值，毕生合规表现相同，却只有一人后来稳定出于义务。

**G03-119　有差异**　公式要求第一人自第零步起每步都有道德价值。回译只给出早期有价值及后来稳定，容许中途间断，应改为一人自始至终出于义务。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (exercise, distinguishesPurity, groundsHopeOfLastingImpression : X ⟶ Prop) . (∀(x : X) . exercise(x) ⟶ distinguishesPurity(x)) ⟶ (∀(x : X) . exercise(x) ⟶ distinguishesPurity(x) ⟶ groundsHopeOfLastingImpression(x)) ⟶ ∀(x : X) . exercise(x) ⟶ groundsHopeOfLastingImpression(x)
~~~

**现行回译**　若反复练习使人分辨行为动因的纯粹性，而这样练习和分辨使人有理由期待持久印象，那么这种练习给出上述期待的根据。

## 康德《判断力批判》

### 0548

[对读与证明](notes/entries/03-KU.md#0548)

~~~text
∃(t : Taste(𝔹, 𝔹, 𝟙)) (made : 𝔹 → Prop) (intelligible : 𝔹 → 𝔹 → Prop) (byWill : 𝔹 → Prop) . (∀(x : 𝔹) . AsIf(intelligible, byWill, x) ∧ ¬aim(t, true, x) ∧ Exemplary(t, x)) ∧ (∃(e : 𝔹) . ¬byWill(e)) ∧ ¬Settled(λ(x, y : 𝔹) . ∀(e : 𝔹) . intelligible(x, e) ↔ intelligible(y, e), made)
~~~

**评阅时的回译**　可使每个对象都至少有一个可理解的解释，且凡可理解的解释都诉诸意志，另有非意志的候选解释。判断者都未用目的规定判断，人人应赞同，却不能由可理解解释的全表定出对象是否制成。

**G04-191　有差异**　公式只要求同一位指定判断者对每个对象都未依目的判断，回译“判断者都未用目的”扩大到全体判断者。人人应赞同才是全称条件。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(intelligibleOnlyByAnalogy, purposiveInReflection, positsActualEnd : Prop) . (intelligibleOnlyByAnalogy ⟶ purposiveInReflection) ⟶ intelligibleOnlyByAnalogy ⟶ (¬positsActualEnd) ⟶ purposiveInReflection ∧ ¬positsActualEnd
~~~

**现行回译**　若只能借意志因果性的类比理解这一形式便可在反思中称它合目的，且这里具备此条件而没有设定实际目的，就有未设实际目的的合目的性。

### 0650

[对读与证明](notes/entries/03-KU.md#0650)

~~~text
∃(link : ℕ → ℕ → Prop) (says : 𝟙 → ℕ → Prop) . (∀(n, x : ℕ) . Steps(link, 0, n, x) ⟶ (∃(y : ℕ) . link(x, y))) ∧ (∀(n : ℕ) . Steps(link, 0, n, n + n)) ∧ (∀(n, x : ℕ) . Steps(link, 0, n, x) ⟶ says(⋆, x)) ∧ ¬says(⋆, 1)
~~~

**评阅时的回译**　可以从零起每次再走两格，链总可续，第 n 步到两倍 n，同一个描述已覆盖全部可达项，却不覆盖一。

**G04-166　有差异**　公式只要求每个 n 都有一条长 n 的路径抵达 2n，未要求各路径相接成逐次加二的链。例如零可到二和三，二仅自环，三到四后逐次加二，也满足这些条件。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(imageOfEvening, recallsFineDay, animatesCosmopolitanIdea : Prop) . (imageOfEvening ⟶ recallsFineDay) ⟶ (recallsFineDay ⟶ animatesCosmopolitanIdea) ⟶ imageOfEvening ⟶ recallsFineDay ∧ animatesCosmopolitanIdea
~~~

**现行回译**　若晚景唤起对美好一日的记忆，这一记忆又使临终仍关怀世人的理念生动起来，则诗中的晚景有这两重作用。

### 0705

[对读与证明](notes/entries/03-KU.md#0705)

~~~text
∀(X : 𝒰) (natural, moral : X → Prop) (requires : X → X → Prop) . (∀(x : X) . natural(x) ⟶ (∃(y : X) . requires(x, y))) ⟶ (∀(x : X) . natural(x) ∨ moral(x)) ⟶ (∀(endPoint : X) . FinalEnd(requires, endPoint) ⟶ moral(endPoint) ∧ ¬natural(endPoint))
~~~

**评阅时的回译**　若每一自然项都还需要别项，候选者又全都属于自然或道德之一，则任何不需要别项的终极目的都属道德并且不属自然。

**G04-090　有差异**　公式允许一项仅以自己为条件，此时也不算终极目的。“需要别项”和“不需要别项”都加了相异限制，宜改作“有条件”和“无任何条件”。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (requires : X → X → Prop) (natural : X → Prop) . (∀(x : X) . natural(x) ⟶ (∃(y : X) . y ≠ x ∧ requires(x, y))) ⟶ (∀(x : X) . FinalEnd(requires, x) ⟶ ¬natural(x))
~~~

**现行回译**　若作为自然中有条件的目的都以另一目的为条件，则终极目的不属于这类自然目的。

### 0733

[对读与证明](notes/entries/03-KU.md#0733)

~~~text
∀(S : 𝒰) (firsthand, reports : S → Prop) (relays : S → S → Prop) . (∀(x : S) . firsthand(x) ⟶ reports(x)) ⟶ (∀(x, y : S) . relays(x, y) ⟶ reports(x) ⟶ reports(y)) ⟶ (∀(x, y : S) (n : ℕ) . Steps(relays, x, n, y) ⟶ firsthand(x) ⟶ reports(y) ∧ (∃(z : S) . firsthand(z)))
~~~

**评阅时的回译**　若亲见者会报告，传递会把已有报告带到下一人，则从一位亲见者沿任意有限传递链到达的人都有报告，而且确有亲见者。

**G04-024　有差异**　公式只有在给定一条从亲见者出发的链时才推出亲见者存在。回译把“而且确有亲见者”并列为两条传递规则的结论，无亲见者时这两条规则仍可成立。

**现行回译**　若亲见者会报告，且每次传递都把已有报告带到下一人，那么给定任意一条以亲见者为起点的有限传递链，末端就有报告，而且可以举出亲见者。

### 0737

[对读与证明](notes/entries/03-KU.md#0737)

~~~text
∃(chosen : 𝔹 → 𝔹) (felt : 𝔹 → Prop) . (∀(a : 𝔹) . Best(λ(x : 𝔹) . ⊤, λ(x : 𝔹) . 1, chosen(a))) ∧ ¬(∀(a, b : 𝔹) . felt(chosen(a)) ↔ felt(chosen(b)))
~~~

**评阅时的回译**　即使两人都选到最优，所选项引起哪种感受也可有别。

**G04-180　有差异**　公式只区分是否有某一感受，可一项有而另一项没有。回译说成引起哪种感受不同，增加了感受种类的区分。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(communicableCognition, communicableFeeling, presupposesCommonSense : Prop) . (communicableCognition ⟶ communicableFeeling) ⟶ (communicableFeeling ⟶ presupposesCommonSense) ⟶ ¬presupposesCommonSense ⟶ ¬communicableCognition
~~~

**现行回译**　若认识可普遍传达须以调谐的感受可以传达为条件，感受的传达又预设共通感，则不预设共通感就不能按此说明接受认识的普遍可传达性。

## 黑格尔《精神现象学》

### 0921

[对读与证明](notes/entries/04-PhG.md#0921)

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) (xs : List(X)) . Develops(OpenOne(n), Begun(a), s) ⟶ (∃(u : X → Prop) . Develops(OpenOne(n), s, u) ∧ (∀(x : X) . x ∈ xs ⟶ ImpliedByPurpose(n, a, x) ⟶ u(x)))
~~~

**评阅时的回译**　由开端展开所得的任一清单都可再展开到某清单，使任给有限表里凡为目的所要求的项全部在内。

**G05-180　有差异**　公式是每给一张有限表可相应找一份扩充清单，回译先选某清单再要求它覆盖任给有限表。应改为“任给一张有限表，原清单都可扩充到含该表中全部目的所要求之项的清单”。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(R, M : 𝒰) (analysed : R → Prop) (separatedOut, sameForm, fixedThought, dependentInWhole, standsOnItsOwn, workOfUnderstanding : R → M → Prop) . (∀(r : R) . analysed(r) ⟶ (∃(m : M) . separatedOut(r,m) ∧ dependentInWhole(r,m) ∧ ¬sameForm(r,m))) ⟶ (∀(r : R) (m : M) . separatedOut(r,m) ⟶ fixedThought(r,m) ∧ workOfUnderstanding(r,m)) ⟶ (∀(r : R) (m : M) . dependentInWhole(r,m) ⟶ workOfUnderstanding(r,m) ⟶ standsOnItsOwn(r,m)) ⟶ (∀(r : R) . analysed(r) ⟶ (∃(m : M) . dependentInWhole(r,m) ∧ ¬sameForm(r,m) ∧ fixedThought(r,m) ∧ standsOnItsOwn(r,m)))
~~~

**现行回译**　设通常的分析从表象中分离出一个原先依存于整体联系、现在已不具原来表象形式的环节。由这种分析分出的思想规定本身仍旧固定。若知性的分离工作能使原先依存于联系的环节独立存在，那么这个形式已经改变而本身仍旧固定的环节，也就在思维中取得了独立性。

## 黑格尔《哲学科学全书》

### 0970

[对读与证明](notes/entries/05-Enz.md#0970)

~~~text
∃(done : ℕ → ℕ → Prop) . (∀(i : ℕ) . ∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ done(m, i)) ∧ (∀(n : ℕ) . ∃(i : ℕ) . ¬done(n, i) ∧ done(n + 1, i)) ∧ ¬(∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ (∀(i : ℕ) . done(m, i)))
~~~

**评阅时的回译**　各项都终有一天永远完成，每一步还可新完成一项，而始终没有一刻从此全部完成。

**G06-140　有差异**　公式断言存在一种完成历程，同时逐项最终恒成、逐步有新完成者、无统一永久全成时点。“每一步还可”只说各步，宜把整句限定为可构造的历程。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(C, L, I : 𝒰) (knowsLimit : C → L → Prop) (comparesWith : C → L → I → Prop) (ideaOfWhole : I → Prop) (present : C → I → Prop) (beyondLimit : C → L → Prop) . (∀(c : C) (l : L) . knowsLimit(c,l) ⟶ (∃(i : I) . comparesWith(c,l,i) ∧ ideaOfWhole(i))) ⟶ (∀(c : C) (l : L) (i : I) . comparesWith(c,l,i) ⟶ present(c,i)) ⟶ (∀(c : C) (l : L) (i : I) . comparesWith(c,l,i) ⟶ ideaOfWhole(i) ⟶ beyondLimit(c,l)) ⟶ (∀(c : C) (l : L) . knowsLimit(c,l) ⟶ (∃(i : I) . ideaOfWhole(i) ∧ present(c,i) ∧ comparesWith(c,l,i)) ∧ beyondLimit(c,l))
~~~

**现行回译**　认识的限度要被知道为限度，若须同完整者的理念比较，参加比较的东西又须在意识中，而同完整者相比就已超出这个限度，那么认识限度的当下，意识中已有一个完整者的理念用来比较，意识也已在这一层意义上超出限度。

### 1005

[对读与证明](notes/entries/05-Enz.md#1005)

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(a, b : X) . r(a, b) ⟶ r(b, a)) ⟶ ((∀(a, b, c : X) . r(a, b) ⟶ r(b, c) ⟶ a = c) ↔ (∀(a, b, c : X) . r(a, b) ⟶ r(a, c) ⟶ b = c)) ∧ (∀(n : ℕ) . ∃(z : 𝔹) . steps(λ(x, y : 𝔹) . x ≠ y, n, false, z)) ∧ (∃(a, b, c : ℕ) . a ≠ b ∧ b ≠ c ∧ a ≠ c)
~~~

**评阅时的回译**　对称关系中，任走两步都回原项，恰好当每项至多通向一个他项。二值间可相异地走任意步，三自然数则能相邻都异而两端也异。

**G06-029　有差异**　“至多通向一个他项”若只数异于自身的对象，便容许一个自环加一条外连，仍可能两步不归。公式要求每项的全部后继至多一个，包括自身。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (passesInto, otherTo : X → X → Prop) (other : X → Prop) . (∀(x, y : X) . passesInto(x,y) ⟶ otherTo(y,x)) ⟶ (∀(x, y : X) . otherTo(x,y) ⟶ otherTo(y,x)) ⟶ (∀(x : X) . other(x) ↔ (∃(y : X) . otherTo(x,y))) ⟶ (∀(x, y : X) . passesInto(x,y) ⟶ otherTo(x,y) ∧ otherTo(y,x) ∧ other(x) ∧ other(y))
~~~

**现行回译**　若某物所变成的是它的他者，而一方对另一方为他者时反过来也如此，凡相对于一项是他者的就有「是一个他者」这一规定，那么在同一次过渡中两端彼此为他者，两端也都有这同一个规定。

### 1071

[对读与证明](notes/entries/05-Enz.md#1071)

~~~text
∃(available : 𝔹 → ℕ → Prop) (sees : 𝔹 → 𝔹 → Prop) (recog : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . available(i, 0)) ∧ (∀(i, j : 𝔹) (t : ℕ) . available(i, t) ⟶ available(j, t + 1)) ∧ (∀(i : 𝔹) (t : ℕ) . available(i, t)) ∧ (∀(w : 𝔹) . sees(w, w)) ∧ (∀(i, j : 𝔹) . i ≠ j ⟶ recog(true, i, j)) ∧ (recog(false, false, true) ∧ ¬recog(false, true, false)) ∧ ¬certain(sees, true, λ(w : 𝔹) . recog(w, true, false))
~~~

**评阅时的回译**　可让双方的手段起初都可用、任一方本次可用便足以使任一方下次可用，因而一直可用。当前不同两方互认，却有另一不能排除的单向情形，使其中一个方向的承认无法由当前所知得到保证。

**G06-169　有差异**　双方手段、互认和另一可及情形都对应，但公式还要求每个情形都可及自身。仅有当前可及另一单向情形，尚不能保证这项自反条件。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(S, O : 𝒰) (serves, commonCare : S → S → Prop) (worksOn, preserves, lastingMeansFor : S → O → Prop) (overcomesImmediateDesire : S → Prop) . (∀(s, m : S) . serves(s,m) ⟶ commonCare(s,m)) ⟶ (∀(s, m : S) . commonCare(s,m) ⟶ (∃(o : O) . worksOn(s,o) ∧ preserves(s,o))) ⟶ (∀(s : S) (o : O) . worksOn(s,o) ⟶ preserves(s,o) ⟶ lastingMeansFor(s,o)) ⟶ (∀(s, m : S) (o : O) . serves(s,m) ⟶ worksOn(s,o) ⟶ overcomesImmediateDesire(s)) ⟶ (∀(s, m : S) . serves(s,m) ⟶ (∃(o : O) . worksOn(s,o) ∧ preserves(s,o) ∧ lastingMeansFor(s,o)) ∧ overcomesImmediateDesire(s))
~~~

**现行回译**　若服役关系带来满足需要的共同关切，从而使仆人加工并保存对象，而这样的对象可作持久的手段，那么就能在同一个对象上看到加工、保存和持久使用。若服役中的劳动还使劳动者克服欲望的直接性，仆人自己也经历这种改变。

### 1083

[对读与证明](notes/entries/05-Enz.md#1083)

~~~text
∀(A, B, C : 𝒰) (families : A → Prop) (child : A → B → Prop) (education : B → C → Prop) (independent : C → Prop) . (∀(a : A) . families(a) ⟶ (∃(b : B) . child(a, b))) ⟶ (∀(a : A) (b : B) . child(a, b) ⟶ (∃(c : C) . education(b, c) ∧ independent(c))) ⟶ (∀(a : A) . families(a) ⟶ (∃(c : C) . Through(child, education, a, c) ∧ independent(c)))
~~~

**评阅时的回译**　若所论每个家庭都有孩子，且每名这样的孩子都能经教育取得一个独立结果，则每个家庭都有一条经孩子和教育到独立的路。

**G06-049　有差异**　“每名这样的孩子”把教育前提限于所论家庭的孩子，公式对所有满足 child(a,b) 的配对提出该条件，并未在第二前提要求 families(a)。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(P, F : 𝒰) (raisedToIndependence, leaves : P → F → Prop) (independent, calledToFoundAFamily : P → Prop) . (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ independent(p)) ⟶ (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ independent(p) ⟶ leaves(p,f)) ⟶ (∀(p : P) (f : F) . independent(p) ⟶ leaves(p,f) ⟶ calledToFoundAFamily(p)) ⟶ (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ leaves(p,f) ∧ calledToFoundAFamily(p))
~~~

**现行回译**　若在原家庭中达到教养的目的使子女成为独立人格，独立便使他们脱离原家庭中作为子女的生活，并由此有了自己建立家庭的规定，那么这种教养完成时，既有脱离旧家庭的一面，也有指向新家庭的一面。

### 1091

[对读与证明](notes/entries/05-Enz.md#1091)

~~~text
∀(A, B, C : 𝒰) (faith : A → Prop) (worship : A → B → Prop) (reconcile : B → C → Prop) (fulfilled : C → Prop) . (∀(a : A) . faith(a) ⟶ (∃(b : B) . worship(a, b))) ⟶ (∀(a : A) (b : B) . worship(a, b) ⟶ (∃(c : C) . reconcile(b, c) ∧ fulfilled(c))) ⟶ (∀(a : A) . faith(a) ⟶ (∃(c : C) . Through(worship, reconcile, a, c) ∧ fulfilled(c)))
~~~

**评阅时的回译**　若每一信仰实例都有礼拜，且每次这样的礼拜都通向至少一次达到要求的和解，则每一信仰实例都有经礼拜而达的和解。

**G06-082　有差异**　第二前提覆盖一切礼拜配对，回译的“这样的礼拜”限于信仰实例。结论还须明说能经礼拜达到满足要求的和解。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(F, C, W : 𝒰) (certainty, containsOpposition : F → C → Prop) (cultus : W → F → Prop) (aimsToConfirm, aimsAtReconciliation : W → C → Prop) . (∀(f : F) (c : C) . certainty(f,c) ⟶ containsOpposition(f,c)) ⟶ (∀(w : W) (f : F) (c : C) . cultus(w,f) ⟶ containsOpposition(f,c) ⟶ aimsToConfirm(w,c)) ⟶ (∀(w : W) (c : C) . aimsToConfirm(w,c) ⟶ aimsAtReconciliation(w,c)) ⟶ (∀(w : W) (f : F) (c : C) . cultus(w,f) ⟶ certainty(f,c) ⟶ aimsToConfirm(w,c) ∧ aimsAtReconciliation(w,c))
~~~

**现行回译**　若信仰在直接确信中也包含主体和所信真理的对立，由此展开的礼拜旨在通过克服对立来证实这确信，而它的具体规定就是和解，那么礼拜所要证实的正是信仰已有的确信，要在同一内容上达到和解。

### 1107

[对读与证明](notes/entries/05-Enz.md#1107)

~~~text
∃(ready : 𝔹 → 𝔹 → Prop) . (∀(c : 𝔹) . ∃(t : 𝔹) . ready(t, c)) ∧ (∀(t : 𝔹) . ∃(c : 𝔹) . ready(t, c)) ∧ ¬(∃(t : 𝔹) . ∀(c : 𝔹) . ready(t, c))
~~~

**评阅时的回译**　每项条件都能在某时具备，每时也总有一项具备，却没有一次全部具足。

**G06-157　有差异**　公式仅断言可安排两条件、两时点使逐条件有时具备、逐时有条件而无全具时点。回译直接陈述这些性质，遗漏存在某种安排的限定。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (condition : X → X → Prop) (presupposed, actual : X → Prop) (thing : X) . condition(thing,thing) ⟶ ((∀(c : X) . condition(c,thing) ⟶ presupposed(c)) ⟶ actual(thing)) ⟶ ((∀(c : X) . condition(c,thing) ⟶ presupposed(c)) ↔ presupposed(thing) ∧ (∀(c : X) . condition(c,thing) ⟶ c ≠ thing ⟶ presupposed(c))) ∧ (presupposed(thing) ⟶ (∀(c : X) . condition(c,thing) ⟶ c ≠ thing ⟶ presupposed(c)) ⟶ actual(thing))
~~~

**现行回译**　若事情本身也是它的一个条件，条件全部具足就意味着事情作为内在内容已被预设，其余各项条件也都已具备，反过来这两者合起来就给出全体条件。按第 147 节，事情于是成为现实。

### 1121

[对读与证明](notes/entries/05-Enz.md#1121)

~~~text
∃(recall : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(c : 𝔹) . ∃(cue : 𝔹) . ∀(attention : 𝔹) . recall(c, cue, attention)) ∧ (∀(c, cue : 𝔹) . recall(c, cue, true) ↔ recall(c, cue, false)) ∧ ¬(∃(c : 𝔹) . ∀(cue : 𝔹) . recall(c, cue, true))
~~~

**评阅时的回译**　每项内容都有一线索可使它无论注意与否都被唤起。固定内容和线索时，注意与否总无差别。却没有一项只要注意了、遇到任何线索都能想起。

**G06-044　有差异**　公式只构造一种满足三条性质的二值唤起关系。回译径称每项都有线索、注意总无差别，遗漏了存在例的限定，宜加“可以有这样一种唤起安排”。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(R : 𝒰) (longForgotten, recursInIllness, retained, presentBefore, atDisposalBefore : R → Prop) . (∃(r : R) . longForgotten(r) ∧ recursInIllness(r)) ⟶ (∀(r : R) . longForgotten(r) ⟶ ¬presentBefore(r) ∧ ¬atDisposalBefore(r)) ⟶ (∀(r : R) . recursInIllness(r) ⟶ retained(r)) ⟶ (∃(r : R) . retained(r) ∧ ¬presentBefore(r) ∧ ¬atDisposalBefore(r) ∧ recursInIllness(r)) ∧ ¬(∀(r : R) . retained(r) ⟶ atDisposalBefore(r))
~~~

**现行回译**　设有久已遗忘的表象在病中再现。在这以前，表象既未呈现于意识，也不能由主体取用。若再现表明它原已保存，就有虽已保存而先前既未意识到又不能取用的表象，保存因而并不足以保证当时能取用。

### 1131

[对读与证明](notes/entries/05-Enz.md#1131)

~~~text
∃(make : 𝔹 → 𝔹 → Prop) (reach : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . ∃(i : 𝔹) . make(i, x)) ∧ (∀(w, i : 𝔹) . reach(w, i, i)) ∧ (∀(i, x : 𝔹) . ∃(j : 𝔹) . reach(true, i, j) ∧ make(j, x)) ∧ (∀(i : 𝔹) . ∃(x : 𝔹) . ¬(∃(j : 𝔹) . reach(false, i, j) ∧ make(j, x)))
~~~

**评阅时的回译**　物品各有人生产，每人总能接触自己。互通时人人都能接触到生产任一所需物者，隔断后人人都有一项无从取得。

**G06-128　有差异**　公式说可构造一套两人两物的生产及接触安排，同时满足自达、互通可得和隔断各有所缺。回译把这些写为直接断言，缺少存在例的限定。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(P, G : 𝒰) (acquires, owns, consentsToTransfer, produces, exchangeableFor : P → G → Prop) (offeredFor : G → G → Prop) . (∀(p : P) (x : G) . acquires(p,x) ⟶ (∃(q : P) . owns(q,x) ∧ consentsToTransfer(q,x))) ⟶ (∀(p : P) (x : G) . acquires(p,x) ⟶ exchangeableFor(p,x)) ⟶ (∀(p : P) (x : G) . exchangeableFor(p,x) ⟶ (∃(y : G) . produces(p,y) ∧ offeredFor(y,x))) ⟶ (∀(p : P) (x : G) . acquires(p,x) ⟶ (∃(q : P) (y : G) . owns(q,x) ∧ consentsToTransfer(q,x) ∧ produces(p,y) ∧ offeredFor(y,x)))
~~~

**现行回译**　若靠交换取得所需物品须有所有者同意，又须自己有可换取此物的手段，这手段来自本人的劳动，那么在同一次取得中可以同时指出同意让与的所有者和由取得者生产、用作交换的物品。

## 黑格尔《法哲学原理》

### 1163

[对读与证明](notes/entries/06-GPR.md#1163)

~~~text
∀(A, X : 𝒰) (canSet : A → X → Prop) (a : A) (x : X) . canSet(a, x) ⟶ (∀(v : Will(A, X)) . ImpliedByPurpose(Volition(canSet), mk(a, none), v) ↔ Develops(Volition(canSet), mk(a, some(x)), v)) ∧ (∃(v : Will(A, X)) . Develops(Volition(canSet), mk(a, none), v) ∧ v ≠ mk(a, none)) ∧ ¬Expresses(result, Retains(λ(v : Will(A, X)) . v = mk(a, some(x))))
~~~

**评阅时的回译**　若一项内容可自设，则凡从空位起并随意志活动封闭的每个范围都包含的状态，恰是从已设该项可达者。空位还可到达不同状态，且单看末态判不出原先是否出现该规定。

**G07-132　有差异**　前两项相合，但保留某规定包含末态本身就是该规定。“原先是否出现”只问较早记录，应改为“整个历程含末态是否出现过”。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(W, C : 𝒰) (will : W → Prop) (posits, sublates, returnsThrough : W → C → Prop) . (∀(w : W) . will(w) ⟶ (∃(c : C) . posits(w,c) ∧ sublates(w,c))) ⟶ (∀(w : W) (c : C) . will(w) ⟶ posits(w,c) ⟶ sublates(w,c) ⟶ returnsThrough(w,c)) ⟶ ∀(w : W) . will(w) ⟶ ¬(∀(c : C) . posits(w,c) ⟶ ¬returnsThrough(w,c))
~~~

**现行回译**　若意志必有设下规定又扬弃这项规定的活动，并通过这种活动返回自身，那么对任何意志，都不能说它没有通过任何一项所设的规定返回自身。

### 1198

[对读与证明](notes/entries/06-GPR.md#1198)

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(right : A → 𝟙 → Prop) (title : A → Prop) . (∀(i, j : A) (x : 𝟙) . right(i, x) ⟶ right(j, x) ⟶ i = j) ∧ (∀(x : 𝟙) . right(a, x)) ∧ title(b) ∧ ¬title(a) ∧ ¬(∃(x : 𝟙) . right(b, x)))
~~~

**评阅时的回译**　若去掉所有人必须保有使用的限制，可将唯一用途全给甲、名义所有权只给乙，乙连一项使用也无。

**G07-047　有差异**　原式只规定乙有名义权属、甲没有，未排除第三人也有。若要表达“只给乙”，应另要求所有有权属者都等于乙。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A, X : 𝒰) (allUse, abstractTitle, objectivelyPresent : A → X → Prop) (a, b : A) (x : X) . a ≠ b ⟶ allUse(a,x) ⟶ (∀(i : A) (y : X) . allUse(i,y) ⟶ objectivelyPresent(i,y)) ⟶ (∀(i, j : A) (y : X) . i ≠ j ⟶ allUse(i,y) ⟶ abstractTitle(j,y) ⟶ ¬objectivelyPresent(i,y)) ⟶ objectivelyPresent(a,x) ∧ ¬abstractTitle(b,x)
~~~

**现行回译**　设这件物的全部用途归甲，甲乙有别。若全部用途使甲的意志在物中得到客观存在，而此时还给乙保留一项空名所有权便要否定甲的意志在物中的客观存在，那么甲的意志在物中得到客观存在，乙不能保有这项空名权属。

### 1200

[对读与证明](notes/entries/06-GPR.md#1200)

~~~text
∀(n : ℕ) . [never : ℕ → Prop ≔ λ(x : ℕ) . ⊥] [atN : ℕ → Prop ≔ λ(t : ℕ) . t = n] ¬never(n + 1) ∧ Evidence(never, atN, n, n + 1) ∧ ¬Evidence(never, atN, n + 1, n + 1) ∧ ¬Expresses(λ(u : ℕ → Prop) . u(n + 1), λ(u : ℕ → Prop) . Evidence(u, never, n, n + 1))
~~~

**评阅时的回译**　即使后一次没有使用，若前一次有标记，则含两刻的时段有意志表现，单看后一次没有。即便不计标记，也不能从后一次是否使用读出整段有无使用。

**G07-091　有差异**　公式规定标记只在前一刻出现。回译只说前一刻有标记、后一刻无使用，若后一刻也有标记，则单看后一刻仍有表现。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X, T : 𝒰) (marked, abandoned, ownerless : X → Prop) (expression : X → T → Prop) . (∀(x : X) . ¬(∃(t : T) . expression(x,t)) ⟶ abandoned(x)) ⟶ (∀(x : X) . abandoned(x) ⟶ ownerless(x)) ⟶ ∀(x : X) . marked(x) ⟶ ¬(∃(t : T) . expression(x,t)) ⟶ marked(x) ∧ ownerless(x)
~~~

**现行回译**　标记还在，意志在所论期间却已全无表现。若这表示意志和占有实际上已离开了物，而这样被遗弃的东西成为无主物，那么这件物还留有标记，却已无主。

### 1208

[对读与证明](notes/entries/06-GPR.md#1208)

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Option(𝔹) → Holding(A) ≔ λ(x : Option(𝔹)) . mk(some(a), some(a))] ∃(give, take : Option(𝔹) → Prop) . (∃(x : Option(𝔹)) . give(x) ∧ ¬take(x)) ∧ (∃(y : Option(𝔹)) . take(y) ∧ ¬give(y)) ∧ (∀(x : Option(𝔹)) . (∃(k : Holding(A)) . Settled(ack, h(x), proposal(a, b, give, take, x), k) ∧ title(k) = some(b) ∧ title(k) ≠ title(h(x))) ↔ x = none)))
~~~

**评阅时的回译**　三物本都属甲，可以甲有愿给而乙不取的物，乙也有愿取而甲不给的物，只有第三物完成权属改变。

**G07-032　有差异**　原式要求甲乙相异且相互承认，并对每种满足该条件的承认关系构造给取意愿。回译漏了互认，缺少互认时第三物也不能说定转让。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(W, X : 𝒰) (relates : W → W → X → Prop) (intends : W → X → Prop) (a, b : W) (x : X) . relates(a,b,x) ⟶ (∀(i, j : W) (e : X) . relates(i,j,e) ⟶ intends(i,e) ∧ intends(j,e)) ⟶ (∀(i, j : W) (e : X) . relates(i,j,e) ⟶ i ≠ j) ⟶ (∃(e : X) . intends(a,e) ∧ intends(b,e)) ∧ a ≠ b
~~~

**现行回译**　双方就这次转让订约。若订约双方共同意愿这一转让，又各自仍是有别的意志，就能指出双方所共同意愿的内容，同时两意志有别。

### 1209

[对读与证明](notes/entries/06-GPR.md#1209)

~~~text
∀(A : 𝒰) (a, b : A) (ack : A → A → Prop) . Mutual(ack, a, b) ⟶ ([h : Holding(A) ≔ mk(some(a), some(a))] ∃(u, v : 𝔹 → Prop) . (∃(k : Holding(A)) . Settled(ack, h, service(a, b, u), k)) ∧ (∃(k : Holding(A)) . Settled(ack, h, service(a, b, v), k)) ∧ ([both : Pact(A) ≔ service(a, b, λ(t : 𝔹) . u(t) ∨ v(t))] (∀(i : A) . consents(both, i)) ∧ Agreed(both) ∧ ¬(∃(k : Holding(A)) . Transfer(h, both, k))))
~~~

**评阅时的回译**　可使两段服务各自能说定，合起来人人都同意且已表达合意，却不能有效转让全部。

**G07-111　有差异**　原式以双方互认为前提，并对任一互认的双方给出构造。仅说两段可分别说定漏了互认，欠缺它时连单段也不能说定。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (mayBeContracted, alienable, externalByNature, constitutesPerson : X → Prop) . (∀(x : X) . mayBeContracted(x) ⟶ alienable(x)) ⟶ (∀(x : X) . alienable(x) ⟶ externalByNature(x)) ⟶ (∀(x : X) . constitutesPerson(x) ⟶ ¬externalByNature(x)) ⟶ ∀(x : X) . constitutesPerson(x) ⟶ ¬mayBeContracted(x)
~~~

**现行回译**　契约的对象须是当事人可以让出的东西。若能让出的限于依本性外在的东西，而构成人格的规定不属于这样的外在者，那么构成人格的规定不能是契约的对象。

### 1211

[对读与证明](notes/entries/06-GPR.md#1211)

~~~text
∀(v, w, n : ℕ) . (BeyondHalf(v, w) ↔ w + w < v) ∧ (¬BeyondHalf(2 · (n + 1), n + 1) ∧ 2 · (n + 1) ≠ n + 1) ∧ BeyondHalf(2 · (n + 1) + 1, n + 1)
~~~

**评阅时的回译**　按让出值计，损失超过一半恰好当收入两倍还小于让出值。恰为两倍时已不等值却未越界，此时再让出一单位就越界。

**G07-120　有差异**　越半判准无误，但两倍而不等值的例子中收入是正数 n＋1。回译漏了正数条件，收入和让出值同为零时也成两倍却等值。

**现行回译**　让出和所得都以自然数计，损失超过让出价值一半，恰好当所得的两倍还小于让出值。若所得为正，恰好让出所得的两倍时双方已不等值，损失却未越界。这时再多让出一单位就越界。

### 1253

[对读与证明](notes/entries/06-GPR.md#1253)

~~~text
∀(X : 𝒰) (means : X → X → Prop) (x : X) . (∀(y : X) . Develops(means, x, y) ⟶ (∃(z : X) . means(y, z))) ⟶ (∀(level : X → ℕ) . (∀(y, z : X) . means(y, z) ⟶ level(y) < level(z)) ⟶ (∀(n : ℕ) . ∃(y : X) . Develops(means, x, y) ∧ level(x) + n ≤ level(y)) ∧ ¬(∃(bound : ℕ) . ∀(y : X) . Develops(means, x, y) ⟶ level(y) ≤ bound))
~~~

**评阅时的回译**　若从给定目的可达的每一目的又可通向后一个，且每次都使某自然数等级上升，则可达等级比起点多任给数都办得到，没有共同上界。

**G07-051　有差异**　公式只保证可达等级至少比起点高任给数。“多任给数都办得到”易读成差额可恰取任给数，每步升两级即无此保证。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(P : 𝒰) (finiteEnd : P → Prop) (canServe : P → P → Prop) (p : P) . finiteEnd(p) ⟶ (∀(q : P) . finiteEnd(q) ⟶ (∃(r : P) . finiteEnd(r) ∧ canServe(q,r))) ⟶ ∀(n : ℕ) . ∃(f : ℕ → P) . f(0) = p ∧ finiteEnd(f(n)) ∧ (∀(i : ℕ) . i < n ⟶ canServe(f(i),f(i + 1)))
~~~

**现行回译**　若每个有限目的都能再成为一个有限目的的手段，则从给定的有限目的出发，任取一个有限步数，都可逐步把目的用作下一目的的手段，末项仍是有限目的。

### 1254

[对读与证明](notes/entries/06-GPR.md#1254)

~~~text
[history : (ℕ → 𝔹 → Prop) → ℕ → Prop ≔ λ(p : ℕ → 𝔹 → Prop) (t : ℕ) . p(t, true)] (∃(p, q : ℕ → 𝔹 → Prop) . (∀(n : ℕ) . history(p, n) ∧ history(q, n)) ∧ (∀(n : ℕ) . p(n, false) ∧ ¬q(n, false))) ∧ ¬Expresses(history, Mercenary)
~~~

**评阅时的回译**　有回报时的行动可以每次完全相同，撤去回报后一人每次仍做，另一人每次都不做。仅凭有回报的整段历史读不出是否次次无回报便不做。

**G07-099　有差异**　例子中两人有回报时次次都做，但末项判准只在有回报会做的时刻要求无回报便不做。回译末句把它扩大到所有时刻。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A, E : 𝒰) (valid : E → Prop) (executes, satisfiedIn : A → E → Prop) . (∀(a : A) (e : E) . executes(a,e) ⟶ valid(e) ⟶ satisfiedIn(a,e)) ⟶ ∀(a : A) . (∃(e : E) . executes(a,e) ∧ valid(e)) ⟶ ¬(∀(e : E) . executes(a,e) ⟶ satisfiedIn(a,e) ⟶ ¬valid(e))
~~~

**现行回译**　若在实行自在自为有效的目的时，行动者也有自己的满足，那么只要他实行过这种目的，就不能说他实行的目的凡有自己的满足在内便都失去这种效力。

## 黑格尔《逻辑学》

### 1518

[对读与证明](notes/entries/07-WdL.md#1518)

~~~text
∀(X, D, S, I : 𝒰) (part : X → X → Prop) (substance : X → Prop) (present : S → X → Prop) (bound : S → I → Prop) (subregion : D → D → Prop) (place : X → D) . (∃(x : X) . substance(x)) ⟶ (∀(s : S) (x : X) . substance(x) ⟶ present(s, x)) ⟶ (∀(s : S) (x, y : X) . present(s, x) ⟶ part(x, y) ⟶ (∃(i : I) . bound(s, i))) ⟶ (∀(d : D) . ∃(e : D) . subregion(d, e)) ⟶ (∀(x : X) (d : D) . subregion(place(x), d) ⟶ (∃(y : X) . part(x, y) ∧ place(y) = d)) ⟶ ¬(∃(s : S) . ∀(x : I) . ¬bound(s, x))
~~~

**评阅时的回译**　有实体且在所有情形仍在，有部分即需联结，所占区域可分且各子区转成该物的部分，则不存在一切联结都撤去的情形。

**G09-124　有差异**　公式要求每个区域都有子区，包括没有物占据的区域。回译只要求所占区域可分，缩小了前提的范围。联结条件在公式中也限于当时在场的物。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X, S : 𝒰) (stripped : S → Prop) (substantial, simple, composite : X → Prop) (remains : S → X → Prop) (spatialPart, occupiesSpace, manifold : X → Prop) . (∃(s : S) . stripped(s)) ⟶ (∀(s : S) . stripped(s) ⟶ (∃(x : X) . substantial(x) ∧ remains(s,x))) ⟶ (∀(s : S) (x : X) . stripped(s) ⟶ remains(s,x) ⟶ ¬composite(x)) ⟶ (∀(x : X) . substantial(x) ⟶ ¬composite(x) ⟶ simple(x)) ⟶ (∀(x : X) . spatialPart(x) ⟶ occupiesSpace(x)) ⟶ (∀(x : X) . occupiesSpace(x) ⟶ manifold(x)) ⟶ (∀(x : X) . manifold(x) ⟶ composite(x)) ⟶ (∀(x : X) . simple(x) ⟶ ¬composite(x)) ⟶ (∃(x : X) . substantial(x) ∧ simple(x) ∧ ¬spatialPart(x))
~~~

**现行回译**　按正题的条件，撤去一切组合仍有单纯的实体性东西留下。按反题的空间条件，空间中的这些部分都不能单纯。两边若沿用同一对单纯、复合规定，就有一个正题所得的单纯者不在反题所论的空间部分之列。

### 1532

[对读与证明](notes/entries/07-WdL.md#1532)

~~~text
∀(x : Trace) (n, k, u : ℕ) . ∃(xs, ys : List(Trace)) . covers(x, n, n + k, xs) ∧ covers(x, n, n + (k + 1), ys) ∧ len(xs) < len(ys) ∧ measured(u + u, len(xs)) = measured(u, len(ys))
~~~

**评阅时的回译**　可取相邻两层恰好覆盖同一范围，较细层的份数严格更多。粗层一份取细层两份的值，两次测得的总值相同。

**G09-033　有差异**　公式对任给范围、层差 k 和单位值都要求可找两份清单，层次固定为 n+k 与 n+k+1。回译说可取相邻两层，容许只选某一对层次。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(u, k, n : ℕ) . measured(u · k,n) = measured(u,k · n) ∧ (1 < k ⟶ 0 < n ⟶ n < k · n)
~~~

**现行回译**　以 k 个旧单位作一个新单位，取 n 个新单位同取 k 乘 n 个旧单位所得相等。若 k 大于一且 n 为正，则用旧单位计的份数严格更多。

### 1547

[对读与证明](notes/entries/07-WdL.md#1547)

~~~text
∀(X : 𝒰) (d : X → ℕ) (x : X) . ∃(e : X × 𝔹 → ℕ) . (∀(a, b : X × 𝔹) . comparisons(λ(z : X × 𝔹) . d(π₁(z)), a, b) ↔ comparisons(e, a, b)) ∧ ¬(∃(recover : ℕ → ℕ → 𝔹) . ∀(z : X × 𝔹) . recover(d(π₁(z)), e(z)) = π₂(z))
~~~

**评阅时的回译**　在有对象的论域上可给两套等值比较完全相同的读数，即使两套读数合用仍无法复原另设的解释标记。

**G09-171　有差异**　公式从任意给定的原读数 d 出发，在附加布尔标记后再找 e。回译只说可给两套读数，未保留对每一种给定 d 都能配出 e 的要求。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(Q : 𝒰) (countOfParts, degreeOfForce, extensive, intensive : Q → Prop) . (∀(q : Q) . countOfParts(q) ⟶ extensive(q)) ⟶ (∀(q : Q) . degreeOfForce(q) ⟶ intensive(q)) ⟶ (∀(q : Q) . extensive(q) ↔ intensive(q)) ⟶ (∀(q : Q) . countOfParts(q) ∨ degreeOfForce(q) ⟶ extensive(q) ∧ intensive(q))
~~~

**现行回译**　若以部分的数目说量时先给出外延形式，以充满空间的力的程度说量时先给出强度形式，而同一量的规定可以两种形式出现，那么任一说法中的量都能在两面得到规定。

### 1548

[对读与证明](notes/entries/07-WdL.md#1548)

~~~text
∀(unit, offset : ℕ) . 0 < offset ⟶ (∃(v : ℕ → ℕ) . (∀(a, b : ℕ) . measured(unit, a) < measured(unit, b) ↔ v(a) < v(b)) ∧ (∀(a, b : ℕ) . measured(unit, a + b) = measured(unit, a) + measured(unit, b) ∧ v(a + b) ≠ v(a) + v(b)))
~~~

**评阅时的回译**　任给单位和正的偏移量，可以保持原读数的严格大小比较。原测量对份数相加可加，平移后的读数对每一对份数都不再可加。

**G09-104　有差异**　公式只要求存在保持严格比较、对每对输入都不满足加法的读数 v，未规定 v 是平移所得。回译的“平移后”另要求 v(n) 等于原读数加给定偏移量。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(T, L, W : 𝒰) (hotter : T → T → Prop) (longer : L → L → Prop) (narrower : W → W → Prop) (length : T → L) (width : T → W) . (∀(u : L) . ¬longer(u,u)) ⟶ (∀(v : W) . ¬narrower(v,v)) ⟶ (∀(a, b : T) . hotter(a,b) ⟶ longer(length(a),length(b)) ∧ narrower(width(a),width(b))) ⟶ (∀(a, b : T) . hotter(a,b) ⟶ length(a) ≠ length(b) ∧ width(a) ≠ width(b))
~~~

**现行回译**　依原例，温度较高时水银柱较长而陶土柱较细。若没有一物比自己更长或更细，那么这两种外延量各自都能把这两次温度区别开。

### 1589

[对读与证明](notes/entries/07-WdL.md#1589)

~~~text
∀(a : ℕ) . (∀(x, y : ℕ) . sameRatio(⟨x, a · x⟩, ⟨y, a · y⟩)) ∧ (∃(f : ℕ → ℕ) . (∀(n, m : ℕ) . f(n) = f(m) ↔ n = m) ∧ ¬sameRatio(⟨f(1), 1⟩, ⟨f(2), 2⟩) ∧ ¬(∃(p : ℕ) . ∀(n : ℕ) . 0 < n ⟶ parabola(p, ⟨n, f(n)⟩)))
~~~

**评阅时的回译**　直线 y = ax 上任取两点，直接比的交叉乘积相等。也可另取一条能由输出复原输入的规律，直接比会变，并且没有使它对全体正输入都满足上式抛物线的常参数。

**G09-043　有差异**　公式指定输入一和二的两个直接比不同，回译只说比会变，允许它在这两处相同而在别处变化。抛物线条件是所有正 n 都满足 f(n)²=pn。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(a, p : ℕ) (u, v : ℕ × ℕ) . proper(u) ⟶ proper(v) ⟶ parabola(p,u) ⟶ parabola(p,v) ⟶ π₁(u) ≠ π₁(v) ⟶ sameRatio(⟨a · π₁(u),π₁(u)⟩,⟨a · π₁(v),π₁(v)⟩) ∧ ¬sameRatio(u,v)
~~~

**现行回译**　在同一抛物线上取两个横坐标不同的正整数点。用这两个横坐标代入直线 y = ax，所得纵横比相同，原来两点的直接比却不同。

### 1634

[对读与证明](notes/entries/07-WdL.md#1634)

~~~text
∀(u, v : ℕ) . 0 < u ⟶ pairOfMeasures(u, v, 1) = ⟨measured(u, 1), measured(v, 1)⟩ ∧ (∀(n : ℕ) . 1 < n ⟶ measured(u, n) < π₁(pairOfMeasures(u, v, n)))
~~~

**评阅时的回译**　在计数一处，二量恰为各一单位。计数过一，第一量便严格大于按第一单位匀速累加的量。

**G10-105　有差异**　公式前提是第一单位 u 为正。回译未限定，按定义 u 取零时第一量和匀速累加量恒为零，计数过一也无严格大于。

**现行回译**　计数为一时，二量恰为各一单位。计数超过一，按平方计的路程就严格大于按第一单位匀速累加的路程。

### 1644

[对读与证明](notes/entries/07-WdL.md#1644)

~~~text
∀(a, b, x : ℕ) . b < a ⟶ 0 < b ⟶ 0 < x ⟶ ([effective : ℕ → 𝔹 → ℕ × ℕ ≔ λ(y : ℕ) (blocked : 𝔹) . ⟨a · x, a · x + (if blocked = true then 0 else b · y)⟩] ∃(y : ℕ) . 0 < y ∧ below(⟨0, 1⟩, effective(y, false)) ∧ below(effective(y, false), ⟨1, 2⟩) ∧ sameRatio(effective(y, true), ⟨1, 1⟩))
~~~

**评阅时的回译**　规定贡献等于每份能力乘可用量。较强者的正量固定，能为较弱者选到一个正量，使前者的份额在零与一半之间。若同一情形下排除较弱者的作用，前者便占全部。

**G10-097　有差异**　公式要求较弱者的每份能力 b 也为正。回译只给可用量为正，若 b 为零，任加可用量，较强者仍占全部。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(a, b, x, y : ℕ) . 0 < a ⟶ 0 < b ⟶ 0 < x ⟶ 0 < y ⟶ proper(⟨a · x,b · y⟩) ∧ (a · x = b · y ↔ sameRatio(⟨a,b⟩,⟨y,x⟩)) ∧ (b · y < a · x ↔ below(⟨y,x⟩,⟨a,b⟩)) ∧ (b < a ⟶ a · x = b · y ⟶ x < y)
~~~

**现行回译**　两种能力 a、b 和用量 x、y 均为正，效力 ax、by 也为正。两者相等，恰在 a 比 b 等于 y 比 x。前者效力较大，恰在能力之比大于用量的倒比。两者效力相等时，能力大的用量较小。

### 1715

[对读与证明](notes/entries/07-WdL.md#1715)

~~~text
∀(X, I, S : 𝒰) (need : I → Prop) (present : X → I → Prop) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(r, s : X → X → Prop) (means : X → Prop) . Means(r, s, genus, means, genus) ⟶ (∀(t : S) (i : I) . need(i) ⟶ Requires(species(t), λ(x : X) . present(x, i))) ⟶ (∀(known : X → I → Prop) . Accurate(known, present) ⟶ (∀(x : X) . genus(x) ⟶ (∀(n : ℕ) . ∃(y : X) . Rounds(Through(r, s), n, x, y) ∧ Complete(need, known, y)))))
~~~

**评阅时的回译**　另给保证从属内经两步仍归属内的手段，各种的实例都实际具备所需的每项规定，所知与实际逐项相合。则从属内任一起点走任给轮数，都有一条路使末项所知的规定包含所需各项。

**G10-041　有差异**　回译漏了属的完整划分，特别是每个属员必归某种。若有未归种的属员，逐种齐备不能保证从它出发零轮时就已知全部所需规定。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(P, W : 𝒰) (changes, achievedIn, knownIn : P → W → Prop) (objective : W → Prop) . (∀(p : P) (w : W) . changes(p,w) ⟶ achievedIn(p,w) ∧ objective(w)) ⟶ (∀(p : P) (w : W) . objective(w) ⟶ achievedIn(p,w) ⟶ knownIn(p,w)) ⟶ (∀(p : P) . (∃(w : W) . changes(p,w)) ⟶ (∃(w : W) . objective(w) ∧ achievedIn(p,w) ∧ knownIn(p,w)))
~~~

**现行回译**　若这种行动改变现实，在其中实现目的又使现实被设定为自身实有，而认识在这样的现实中把握已实行的目的，那么便有同一现实既是目的实现之处，也是认识把握这目的之处。

### 1761

[对读与证明](notes/entries/07-WdL.md#1761)

~~~text
∃(seekM, seekT : 𝔹 → Prop) . (∀(x : 𝔹) . seekM(x)) ∧ (∃(x : 𝔹) . seekT(x)) ∧ ¬(∀(x : 𝔹) . seekM(x) ⟶ ¬seekT(x))
~~~

**评阅时的回译**　可有两个场合，处处寻求机械解释，有处也寻求目的解释，并非凡寻求前者处都不许寻求后者。

**G10-157　有差异**　末项只否定“凡寻求机械解释处都没有寻求目的解释”，即两种寻求实际共存。回译的“不许”变成许可判断，公式没有规定是否允许。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(X : 𝒰) (material, mechanicallyPossible, seekMechanism, seekEnds : X → Prop) . ¬((∀(x : X) . material(x) ⟶ mechanicallyPossible(x)) ∧ (∃(x : X) . material(x) ∧ ¬mechanicallyPossible(x))) ∧ (((∀(x : X) . material(x) ⟶ seekMechanism(x)) ∧ (∃(x : X) . material(x) ∧ seekEnds(x))) ⟶ (∃(x : X) . material(x) ∧ seekMechanism(x) ∧ seekEnds(x)))
~~~

**现行回译**　把两项都读成关于产生之可能性的断言，则凡是物质的都可由机械规律产生，同有些不能这样产生相抵触。按反思准则读，若一切都应探求机制，有些还应探求终因，则有些形式须同时作这两种考察。

### 1780

[对读与证明](notes/entries/07-WdL.md#1780)

~~~text
∃(r, p : 𝔹 → 𝔹 → Prop) . Arises(r, false, true) ∧ Arises(r, true, false) ∧ (∀(z : 𝔹) . Arises(r, false, z) ↔ Arises(r, true, z)) ∧ (∀(i : 𝔹) . p(false, i) ⟶ p(true, i)) ∧ Difference(p(true), p(false))
~~~

**评阅时的回译**　可使真假两个位置互达、可达范围相同，后者保留前者的每项规定又多出一项。

**G10-076　有差异**　回译先列真后列假，故“后者保留前者”指假保留真。公式要求真保留假的所有规定，并有真具备而假不具备的规定。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(S, C : 𝒰) (conclusion, beginning : S → C → Prop) (returnsToStart : C → S → Prop) . (∀(s : S) (c : C) . conclusion(s,c) ⟶ returnsToStart(c,s)) ⟶ (∀(s : S) (c : C) . conclusion(s,c) ⟶ returnsToStart(c,s) ⟶ (∃(t : S) . t ≠ s ∧ beginning(t,c))) ⟶ (∀(s : S) . (∃(c : C) . conclusion(s,c)) ⟶ (∃(c : C) (t : S) . t ≠ s ∧ conclusion(s,c) ∧ returnsToStart(c,s) ∧ beginning(t,c)))
~~~

**现行回译**　若一门科学的结尾返回它自己的开端，又在这一返回中开出另一环节，那么能指出同一内容既收束这一门、回到它的开端，又构成另一门科学的开端。

## 弗雷格

### 1796

[对读与证明](notes/entries/08-Frege.md#1796)

~~~text
∃(f : ℕ → ℕ → ℕ) . (rightStep(f) ∧ (∀(a : ℕ) . f(a, 0) = a + 1)) ∧ (∀(g : ℕ → ℕ → ℕ) . rightStep(g) ⟶ (∀(a : ℕ) . g(a, 0) = a + 1) ⟶ g = f)
~~~

**评阅时的回译**　再要求加首项得到后继，就有唯一的下标运算同时满足两条要求。

**G11-048　存疑**　回译给出首项条件，但“两条要求”中的另一条无明确所指，无法核实是否指右下标增加一时结果也增加一。

**现行回译**　以零为首项下标，若再规定右下标为零时，和的下标是左下标的后继，就恰有一个运算满足这条规定与前一条递推式。

### 1860

[对读与证明](notes/entries/08-Frege.md#1860)

~~~text
∀(B : 𝒰[v]) . ∃(R : ℕ → ℕ → Prop) . (∀(x : ℕ) . R(x, x)) ∧ (∀(x, y : ℕ) . R(x, y) ⟶ R(y, x)) ∧ (∀(d : ℕ → B) . ¬presents(R, d))
~~~

**评阅时的回译**　自然数上有自反且对称的关系，对任给的值域都不能写成取值相等。

**G11-180　有差异**　公式先任给值域 B，再选不能由 B 值相等表示的关系 R。回译把 R 放在任取值域之前，要求同一个关系对所有值域都不行。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(Line : 𝒰[u]) (Direction : 𝒰[v]) (parallel : Line → Line → Prop) (a, b, c : Line) . parallel(a,c) ⟶ parallel(b,c) ⟶ ¬parallel(a,b) ⟶ ¬(∃(d : Line → Direction) . presents(parallel,d))
~~~

**现行回译**　若 a、b 都平行于 c 却不彼此平行，就没有一种方向指派能把平行写成方向相等。

### 1901

[对读与证明](notes/entries/08-Frege.md#1901)

~~~text
∀(limit : ℕ) . [R : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . x + 1 = y] Follows(R, 0, limit + 1) ∧ (∀(k : ℕ) . k ≤ limit ⟶ ¬travel(R, 0, k, limit + 1))
~~~

**评阅时的回译**　给任何步数上限，按自然数后继都能找到跟随零的一个数，在限内任何长度都到不了。

**G11-156　有差异**　公式特指上限加一这个后项在限内不可达。回译只说能找出某个这样的数，没有保留上限与指定后项的数值关系。

**现行回译**　给定 n，按自然数后继关系，n＋1 跟随零，而从零出发走至多 n 步到不了 n＋1。

### 1921

[对读与证明](notes/entries/08-Frege.md#1921)

~~~text
∀(A : 𝒰) (k : ℕ) . ∃(j : ℕ) . ¬seen(k, 0, j) ∧ seen(k + 1, 0, j) ∧ (∀(d : ℕ → A) . D(given(d) ⟶ d(0) = d(j)) ∧ (given(d) ↔ given(d) ∧ d(0) = d(j)))
~~~

**评阅时的回译**　只准由相邻名称起步，两条已认出的同一每轮接一次。无论做到哪轮，总有一个远端同一恰在下一轮可认出，且把它加到原条件上不改变满足者。

**G11-015　有差异**　回译交代了接通轮次和满足者不变，漏了对每个解释 d，原条件推出远端同一的条件句在 D 中可证。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A : 𝒰) (C : Counting(A,A)) (m : A) . (Counting.Next(C,m,one(C)) ↔ m = Counting.zero(C)) ∧ ¬Counting.Next(C,m,Counting.zero(C))
~~~

**现行回译**　任给 m，m 紧邻在一之前恰好是说 m 等于零。没有 m 紧邻在零之前。

### 1924

[对读与证明](notes/entries/08-Frege.md#1924)

~~~text
∃(R : ℕ → ℕ → Prop) . Follows(R, 0, 1) ∧ Follows(R, 0, 2) ∧ ¬(Follows(R, 2, 1) ∨ 2 = 1 ∨ Follows(R, 1, 2))
~~~

**评阅时的回译**　有一个从零直达一和二的关系。一和二都跟随零，却既不相等也不互相跟随。

**G11-174　有差异**　公式只要求一和二都跟随零，可经多步到达。回译增加了从零到两者各有一步直达的条件。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A : 𝒰[u]) (child : A → A → Prop) (parent, y, z : A) . child(parent,y) ⟶ child(parent,z) ⟶ y ≠ z ⟶ Follows(child,parent,y) ∧ Follows(child,parent,z) ∧ ¬(∀(p, m, n : A) . child(p,m) ⟶ child(p,n) ⟶ m = n)
~~~

**现行回译**　以「后项是前项的孩子」为关系，若有两个不同的孩子，他们都跟随同一亲本，所取关系也就不是单值的。

### 1930

[对读与证明](notes/entries/08-Frege.md#1930)

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . Unique(R) ⟶ Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**评阅时的回译**　将简证结论按第 103 页展开，y 在 m 之前、与 m 同一、或在 m 之后，至少有一项成立。

**G11-114　有差异**　公式以 R 单值及 y、m 都跟随同一 x 为前提。回译只说三支至少一支成立，所引“简证”未交代这两项限制。

**现行回译**　若关系单值，m、y 均跟随 x，那么 y 在 m 以前，与 m 相同，或在 m 以后。

### 1940

[对读与证明](notes/entries/08-Frege.md#1940)

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**评阅时的回译**　单值时，若 y 与 m 可比较，x 又是 y 的一步结果，则 x 与 m 可比较。

**G11-122　有差异**　回译只给出单值关系下可比性沿一步传递的断言，公式还要求在指定演绎系统 D 内有这一条件句的推演。

**现行回译**　若 R 单值，y 与 m 可比较，且从 y 经 R 一步到 x，那么 x 与 m 可比较。

### 1946

[对读与证明](notes/entries/08-Frege.md#1946)

~~~text
Unique(loopOnly) ∧ (∀(z : Point) . tests(Start(tests, loopOnly, z))) ∧ After(tests, loopOnly, stem, left) ∧ After(tests, loopOnly, stem, right) ∧ ¬Compare(tests, loopOnly, left, right) ∧ ¬tests(Compare(tests, loopOnly, left))
~~~

**评阅时的回译**　三点中只让茎点自环。许可的性质若含茎点就须含所有点。这样每个含首项的系列都获准，两个孤点却同被算作在后而互不可比。

**G11-095　有差异**　漏掉最后一项，即“可与左孤点比较”这一性质本身不获许可。它含茎点而不含右孤点，正违反 tests。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A : 𝒰[u]) (a : A) (xs : List(A)) (heap : (A → Prop) → Prop) . once(List.cons(a,xs)) ⟶ heap(entries(List.cons(a,xs))) ⟶ Hereditary(takeBean,heap) ⟶ (∃(b : A) . heap(λ(t : A) . t = b)) ∧ heap(λ(_ : A) . False)
~~~

**现行回译**　把一堆豆子逐颗列出，起初至少有一颗。若每次取去一颗都保留「是堆」，则剩一颗和一颗不剩的情形都得算作堆。

### 1953

[对读与证明](notes/entries/08-Frege.md#1953)

~~~text
∀(A : 𝒰[u]) (add : A → A → A) (u, d : A) . add(u, u) = d ⟶ add(d, u) ≠ u ⟶ (∀(x, y, z : A) . add(add(x, y), z) = add(x, add(y, z))) ⟶ ¬(∃(x : A) . add(x, u) = d ∧ add(x, d) = u)
~~~

**评阅时的回译**　只要仍有一加一为二，二加一异于一，又保留结合律，任意域中这两个要求都不能同在一项上成立。

**G11-109　存疑**　回译保留结合律及一、二的两条前提，但未交代“这两个要求”，仅凭此句无法核对是否指同一项加一得二且加二得一。

**现行回译**　在任意论域中，若一加一为二、二加一不同于一且加法结合，就没有同一项能在加一时得二、加二时得一。

### 1977

[对读与证明](notes/entries/08-Frege.md#1977)

~~~text
∀(X : M) . ∀(nz : Prf(X ≠ 0)) . X · inverse(X, nz) = 1
~~~

**评阅时的回译**　每个非零的有界段 X 都能给出一个段，使二者之积为一。

**G11-173　有差异**　公式验证 X 乘按 inverseEntry 构成的指定逆段得一。回译只断言存在某段与 X 相乘得一，未指明该构造有效。

**现行回译**　每给定一个有界段 X 及其非零的证明，取按 inverse 定义构成的逆段。用 X 乘这个逆段，所得恰为一。

### 1989

[对读与证明](notes/entries/08-Frege.md#1989)

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) (x, y : O ⊎ Name) . mixed(old, x, y) ↔ (∀(p : Sentence(Option(O ⊎ Name), O)) . truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, x)), oldValue ∘ old, p) ↔ truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, y)), oldValue ∘ old, p))
~~~

**评阅时的回译**　新旧两名比较相同，等价于在给定句法里把留空处全填上一个或全填另一个，每个句子的真假都不变。

**G12-138　有差异**　x、y 各自可取旧名或新名，包含两个旧名、两个新名及两种交叉次序。“新旧两名”容易限为一新一旧，宜写“从新旧名中任取两名”。

**现行回译**　新旧名中的任意两个名字按给定规则同指，当且仅当用其中任何一个填满各处空位，所得语句真值相同。

### 2038

[对读与证明](notes/entries/08-Frege.md#2038)

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(n : ℕ) . F(listMembers(h, n))
~~~

**评阅时的回译**　从零起找第一项，随后逐次以刚找到的数加一为门槛。每一项都满足 F。

**G12-024　有差异**　公式以 F 无上界为前提，保证任一门槛之后都能继续取项。回译漏掉该条件，有限的 F 可能取到末项即止。

**现行回译**　若 F 在自然数中无上界，先取满足 F 的最小项，此后每次从刚取得的数加一开始找。列到的每一项都满足 F。

### 2050

[对读与证明](notes/entries/08-Frege.md#2050)

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (xs : List(A)) . ¬entries(xs, a) ⟶ Next(C, count(C, entries(xs)), count(C, entries(a ∷ xs)))
~~~

**评阅时的回译**　若 a 在表中从未出现，将它添在表头，新出现过的对象之数便紧随原数。

**G12-174　有差异**　entries(a ∷ xs) 包含原表所有出现项及 a。“新出现过的对象”只指新增项时仅有 a，应改为“新表中出现过的对象之数”。

**现行回译**　若 a 从未在表中出现，把它添在表头，新表所列对象的数便紧随旧表所列对象的数。

### 2204

[对读与证明](notes/entries/08-Frege.md#2204)

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(((∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x)) ⟶ U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

**评阅时的回译**　若能从上一条关于任意输入的判断取得它在 y 的实例，则由 U(R)、Ryx 可以断定 y 的所有结果都同于 x。

**G13-189　存疑**　后件相符。前件要把固定 x 的「任意 d 若 Rdx 则其所有结果都等于 x」实例化到 y。回译仅指称「上一条」，现有题序无法核定该指代。

**现行回译**　若可从「任给 d，直接通到 x 的 d 的所有结果都等于 x」取出关于 y 的实例，那么据 U(R) 和 Ryx，便得 y 的所有结果都等于 x。

## 罗素

### 2368

[对读与证明](notes/entries/09-Russell.md#2368)

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Equinumerous(F, G) ↔ (∃(R : A → A → Prop) . OneMany(R) ∧ OneMany(λ(y, x : A) . R(x, y)) ∧ (∀(x : A) . F(x) ↔ (∃(y : A) . R(x, y))) ∧ (∀(y : A) . G(y) ↔ (∃(x : A) . R(x, y))))
~~~

**评阅时的回译**　两类等数，恰有一关系两个方向都单值，域恰为第一类，逆域恰为第二类。

**G14-028　有差异**　“恰有一关系”表示唯一，公式只要求存在这样的关系。两个二元类之间有两种双射，应写成“当且仅当存在一个关系”。

**现行回译**　两类等数，当且仅当存在一个关系，在两个方向都单值，且域恰为第一类，逆域恰为第二类。

### 2391

[对读与证明](notes/entries/09-Russell.md#2391)

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x : A) . SixLaws(B) ⟶ a ≠ b ⟶ (∀(i, j : ℕ) . Zone(B, a, b, x, i) ⟶ Zone(B, a, b, x, j) ⟶ i = j)
~~~

**评阅时的回译**　若 a、b 相异，一个点若被分入第 i 和第 j 区，必有 i＝j。

**G14-252　有差异**　漏了 SixLaws(B)。只假定基点相异不能排除同一点在任意三元关系中兼属不同区。

**现行回译**　若居间关系满足六律，a、b 相异，点 x 同时在第 i 区和第 j 区，则 i＝j。

### 2392

[对读与证明](notes/entries/09-Russell.md#2392)

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y : A) . SixLaws(B) ⟶ B(a, x, b) ⟶ B(a, y, b) ⟶ x ≠ y ⟶ B(x, y, b) ∨ B(y, x, b)
~~~

**评阅时的回译**　x、y 同在 a、b 之间又相异，则 y 在 x 和 b 之间或 x 在 y 和 b 之间。

**G14-067　有差异**　漏了 SixLaws(B) 前提。任意三元关系只给出两个共同内点且相异，未必满足结论的两个居间式之一。

**现行回译**　假定居间关系满足六律。若相异的 x、y 都在 a、b 之间，则 y 在 x 和 b 之间或 x 在 y 和 b 之间。

### 2393

[对读与证明](notes/entries/09-Russell.md#2393)

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y : A) . SixLaws(B) ⟶ (∀(i : ℕ) . Zone(B, a, b, x, i) ⟶ Zone(B, a, b, y, i) ⟶ x ≠ y ⟶ localLeft(B, a, b, i, x, y) ∨ localLeft(B, a, b, i, y, x))
~~~

**评阅时的回译**　同区异点总能按该区规则比出左右。

**G14-233　有差异**　缺少 SixLaws(B)。任意三元关系即使把两异点都置于中区，也未必给出两者间的区内先后。

**现行回译**　设居间关系满足六律。若相异的 x、y 在同一区内，按该区的比较法，或 x 在 y 左边，或 y 在 x 左边。

### 2394

[对读与证明](notes/entries/09-Russell.md#2394)

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y, z : A) . SixLaws(B) ⟶ (∀(i : ℕ) . Zone(B, a, b, x, i) ⟶ localLeft(B, a, b, i, x, y) ⟶ localLeft(B, a, b, i, y, z) ⟶ localLeft(B, a, b, i, x, z))
~~~

**评阅时的回译**　三项在同一区，若第一按区内法先于第二，第二先于第三，则第一先于第三。

**G14-042　有差异**　公式假设六律，只要求 x 在 i 区，未要求 y、z 在该区。回译漏掉六律，另加三项同区。

**现行回译**　假定居间关系满足六律。给定两个基准点 a、b，任取区号 i，若 x 在第 i 区，按第 i 区的比较法 x 先于 y 且 y 先于 z，则依此法 x 先于 z。

### 2449

[对读与证明](notes/entries/09-Russell.md#2449)

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (U : A → A → A → Prop) (V : B → B → B → Prop) (f : BetweenMap(U, V)) . SixLaws(U) ⟶ (∀(a, b : A) . a ≠ b ⟶ Serial(leftOf(V, point(f, a), point(f, b))))
~~~

**评阅时的回译**　源端满足第四章六条且基点相异，像端两基点定出的线上按相应方向成严格全序。

**G14-189　有差异**　漏去 f 为 BetweenMap 的要求。像端的基点要由全域双射送出，且该双射须保留并反映居间关系，仅有源端六律及基点相异不足。

**现行回译**　设 f 是全域双射，保持并反映居间关系。若原域满足第四章所取的六条，a、b 相异，则在 f(a)、f(b) 定出的线上，「左于」成严格全序。

### 2461

[对读与证明](notes/entries/09-Russell.md#2461)

~~~text
∀(m, p : ℕ) . ratio(m, 1) = ratio(p, 1) ↔ m = p
~~~

**评阅时的回译**　m/1 与 p/1 所给关系相等，恰当两个整数相等。

**G14-251　有差异**　公式只量化自然数 m、p，回译称两个整数，会把负整数也包括进来。这里应写“两个自然数相等”。

**现行回译**　对任意自然数 m、p，m/1 与 p/1 所给的关系相等，当且仅当 m＝p。

### 2464

[对读与证明](notes/entries/09-Russell.md#2464)

~~~text
∀(m, n : ℕ) . Pairing(ratio(m, n)) ↔ 0 < m ∧ 0 < n
~~~

**评阅时的回译**　作为整数间关系的比在两向都至多一值，当且仅当分子和分母都正。

**G14-050　有差异**　ratio 的参数和两端都取自然数，回译写成整数。若允许负的分子分母，双向单值也可在二者不全为正时成立。

**现行回译**　分子、分母和比所联系的两项都取自然数。比关系在两个方向都至多一值，当且仅当分子和分母都为正。

### 2540

[对读与证明](notes/entries/09-Russell.md#2540)

~~~text
∀(n : ℕ) . Nonempty(Correlator(omegaTail(n), moved(n)))
~~~

**评阅时的回译**　移走最前 n 个偶数按原次序放到末尾，重排后与进列后接 n 项同序。

**G14-229　有差异**　detached 要求余数为 1 且小于 2n，移到末尾的是最前 n 个奇数。回译误作偶数。

**现行回译**　把下标 1、3、…、2n−1 依次移到末尾，所得排列与一条进列后接 n 项同序。

### 2541

[对读与证明](notes/entries/09-Russell.md#2541)

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) . Embeds(R, S) ↔ (∃(D : B → Prop) . Nonempty(Correlator(R, onClass(S, D))))
~~~

**评阅时的回译**　存在一一且保持和反映关系的嵌入，等价于能找出目标域的一个子类，其限制关系与原关系相似。

**G14-066　有差异**　公式要求原关系全域与目标子类全域同构。“相似”按 Like 只匹配入场项，会漏掉孤立项，宜写“全域同构”。

**现行回译**　一一地嵌入且保持并反映关系，当且仅当能找出目标域的一个子类，使原关系的全域与限制在该子类上的关系全域同构。

### 2549

[对读与证明](notes/entries/09-Russell.md#2549)

~~~text
Nonempty(Correlator(twiceOmega, oddBlock))
~~~

**评阅时的回译**　两条进列首尾相接，与先排正奇数后排正偶数、块内照原序的排法同序。

**G14-065　有差异**　oddBlock 按除以二的余数从小到大排列，先偶后奇且包含零。回译改为正奇数在先、正偶数在后。

**现行回译**　两条自然数进列首尾相接，与先排包括零在内的偶数、再排奇数、各段内部按原先大小排列的整个自然数域同序。

### 2561

[对读与证明](notes/entries/09-Russell.md#2561)

~~~text
∀(a, b, k : ℕ) . a < b ⟶ b ≤ 10 ^ k ⟶ (∃(m : ℕ) . m mod 10 ≠ 0 ∧ m < 10 ^ (k + 1) ∧ a · 10 ^ (k + 1) < m · 10 ^ k ∧ m · 10 ^ k < b · 10 ^ (k + 1))
~~~

**评阅时的回译**　在有 10 的 k 次幂作共同分母的两数之间，把位数加一，可以插入一个新分子末位非零且小于新分母的小数。

**G14-253　有差异**　漏去 b≤10^k，即较大那个数至多为一。若两数都大于一，分子小于新分母的小数不可能夹在其间。

**现行回译**　设自然数 a、b、k 满足 a＜b≤10ᵏ。可在 a/10ᵏ 和 b/10ᵏ 之间插入一个以 10ᵏ⁺¹ 为分母的小数，其分子末位非零，且小于该分母。

### 2656

[对读与证明](notes/entries/09-Russell.md#2656)

~~~text
∀(k : ℕ) . numeral(Fin(k), k) ≠ numeral(Fin(k), k + 1) ∧ increment(numeral(Fin(k), k)) = increment(numeral(Fin(k), k + 1))
~~~

**评阅时的回译**　第 k 束和第 k＋1 束有别，二者的后继却相同。

**G15-150　有差异**　漏掉个体域恰有 k 项。两后继相同依赖该限制，域有 k+1 项时第 k+1 束仍非空，第 k+2 束为空。

**现行回译**　个体域恰有 k 项时，第 k 束和第 k＋1 束有别，二者的后继却相同。

### 2675

[对读与证明](notes/entries/09-Russell.md#2675)

~~~text
∀(p, q, r : Prop) . implies(implies(p, q), implies(implies(q, r), implies(p, r)))
~~~

**评阅时的回译**　p₁ 蕴涵（p₂ 蕴涵 p₃）。

**G15-263　存疑**　摘录未给 p₁、p₂、p₃ 的含义。需分别指 p 蕴涵 q、q 蕴涵 r、p 蕴涵 r 才与公式相符。

**现行回译**　若 p 蕴涵 q，则「q 蕴涵 r」蕴涵「p 蕴涵 r」。

### 2676

[对读与证明](notes/entries/09-Russell.md#2676)

~~~text
∀(p, q, r, s, t : 𝔹) . bar(bar(p, bar(q, r)), bar(bar(t, bar(t, t)), bar(bar(s, q), bar(bar(p, s), bar(p, s))))) = true
~~~

**评阅时的回译**　把五个变项任意赋予两种真值，P∣(π∣Q) 总取真。

**G15-044　存疑**　摘录只定义了与非运算，未给 P、π、Q 各自代表的五变量子式，无法逐层核对。

**现行回译**　以 ∣ 表示与非。记 P＝p∣(q∣r)，π＝t∣(t∣t)，Q＝(s∣q)∣((p∣s)∣(p∣s))。任给五个变项 p、q、r、s、t 各赋一个真值，P∣(π∣Q) 总取真。

### 2702

[对读与证明](notes/entries/09-Russell.md#2702)

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (F : A → Prop) (a, b : A) . Serial(R) ⟶ Boundary(R, F, a) ⟶ Boundary(R, F, b) ⟶ a = b
~~~

**评阅时的回译**　若 a 和 b 的前项都恰好是某个 F 成员的前项所组成的全段，则 a 和 b 相同。

**G15-231　有差异**　漏掉严格全序前提。两点上的空关系使两点前项同为空、均满足界点定义，仍不能推出两点相等。

**现行回译**　在严格全序中，若 a、b 同为 F 的界点，则 a＝b。

### 2778

[对读与证明](notes/entries/09-Russell.md#2778)

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (F : A → Prop) . Segment(R, F) ⟶ (∀(z : A) . Boundary(R, F, z) ↔ (∀(x : A) . R(x, z) ↔ F(x)))
~~~

**评阅时的回译**　F 向下闭且没有最大项时，z 为它的界点，恰当 z 的那些前项就是 F。

**G15-103　有差异**　R 未限于全序。Segment 要求每个 F 项之后仍有 F 项，单说无最大项容许多个互不可比的极大项。

**现行回译**　设 F 向下封闭，每个 F 项之后都还有 F 项。z 是 F 的界点，当且仅当 z 的前项恰好是全体 F 项。

### 2798

[对读与证明](notes/entries/09-Russell.md#2798)

~~~text
∀(z : Pos) . lt(atRatio(z), atRatio(twoPos)) ⟶ (∃(p : Pos) . lower(atRatio(p)) ∧ lt(atRatio(z), atRatio(times(p, p))))
~~~

**评阅时的回译**　每个小于二的正比 z 上面，都能找到一个下侧的点，它的平方大于 z。

**G15-180　有差异**　“z 上面”的点另要求 p>z，公式只要求 z<p²<2。例如 z=3/2 时下侧点本身均小于 z。

**现行回译**　对每个小于二的正比 z，能找到一个下侧的正比 p，使 z＜p²＜2。

### 2814

[对读与证明](notes/entries/09-Russell.md#2814)

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . ∀(I : Interval(R)) . R(π₁(val(I)), pivot(d, I)) ∧ R(pivot(d, I), π₂(val(I)))
~~~

**评阅时的回译**　稠密关系中，规定的分点严格处在两端之间。

**G15-189　有差异**　只假定稠密，公式仅给出两段 R 关系。单点域的全关系也稠密，分点可与端点相同，不能保证严格居间。

**现行回译**　设 R 稠密，区间 I 的两端为 a、b。选出的分点 c 满足 R(a,c) 和 R(c,b)。

### 2828

[对读与证明](notes/entries/09-Russell.md#2828)

~~~text
∀(x, y, n : ℕ) . x < 2 · n ⟶ y < 2 · n ⟶ (moved(n, x, y) ↔ oddBlock(x, y))
~~~

**评阅时的回译**　若 x、y 都小于二倍 n，在第 n 次移排后的先后已与先全奇后全偶的先后相同。

**G15-186　有差异**　oddBlock 以 x 的余数小于 y 的余数判先后，故偶数在前、奇数在后。取 n=1，0 先于 1。

**现行回译**　若下标 x、y 都小于 2n，第 n 次移排中它们的次序已与先排偶下标、后排奇下标、各组内从小到大的次序一致。

### 2858

[对读与证明](notes/entries/09-Russell.md#2858)

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Approached(Q, a) ⟶ Approached(rev(Q), a) ⟶ Interior(P, f(a)) ⟶ (ContinuousAt(Q, P, f, a) ↔ Both(Q, P, f, a, f(a)))
~~~

**评阅时的回译**　变元严格全序，在 a 两侧凡有项就能再向 a 插一项，且 f(a) 在值域两侧各有邻项时，开区间连续等价于左右极限条件都由 f(a) 满足。

**G15-232　有差异**　Interior 只要求 f(a) 两侧各有一项，“邻项”若指紧邻则加重了条件。稠密序中的内点没有紧邻项。

**现行回译**　设变元成严格全序，在 a 两侧凡有项就能再向 a 插一项，且值域中有项在 f(a) 之前，也有项在它之后。按开区间定义，f 在 a 连续，当且仅当 f(a) 同时满足左右极限条件。

## 维特根斯坦《逻辑哲学论》

### 2905

[对读与证明](notes/entries/10-Wittgenstein.md#2905)

~~~text
[has : Fin(3) → Fin(3) → Prop ≔ λ(w, f : Fin(3)) . w ≠ f] (∀(w, v : Fin(3)) . ∃(f : Fin(3)) . has(w, f) ∧ has(v, f)) ∧ ¬(∃(f : Fin(3)) . ∀(w : Fin(3)) . has(w, f))
~~~

**评阅时的回译**　三世界各少一种不同的形式，则每两世界都有共同形式，却没有一个形式三处共有。

**G16-035　有差异**　公式同时限定三个世界和三种形式。回译只限定世界数，若另有第四种共有形式，各少一种不同形式仍可三处有共同形式。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(W, O, F : 𝒰) (form : W → F → Prop) (object : W → O → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . form(actual,f) ∧ form(w,f)) ⟶ (∀(w : W) (f : F) . form(w,f) ⟶ (∃(x : O) . object(w,x))) ⟶ (∀(w : W) . (∃(x : O) . object(actual,x)) ∧ (∃(x : O) . object(w,x)))
~~~

**现行回译**　每个设想的世界都与现实有一个共同的固定形式。若只有存在对象才能有固定形式，现实和每个设想的世界便都得有对象。

### 2930

[对读与证明](notes/entries/10-Wittgenstein.md#2930)

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l, r, π(i))) ⟶ coherent(π, mark) ⟶ (∀(seen : O × O → Prop) . sufficient(l, r, π, mark, seen) ↔ (∀(i : I) . seen(π(i))))
~~~

**评阅时的回译**　同样条件下，要求相容的图，其真假由所见各读数决定，当且仅当每个被投到的对都可见。

**G16-067　存疑**　“同样条件下”未指明是否包括每个投射对都获准。仅要求同对标记一致时，不可行对标真会使图恒不合，未见该对也足以判断。

**现行回译**　若图中所示的结合都可能、标记一致、对象可判等，则知道一批结合成立与否足以确定这幅图的真假，恰在这批结合包含每处所画的结合时。

### 3142

[对读与证明](notes/entries/10-Wittgenstein.md#3142)

~~~text
∀(n : ℕ) . [price : Option(ℕ) → ℕ ≔ λ(k : Option(ℕ)) . if k = some(n) then 0 else 1] ∀(i : Option(ℕ)) . Cheapest(price, n, sunrise(none), i) ↔ i = some(n)
~~~

**评阅时的回译**　只把从 n 停止一案计作零、其余一律计一，最廉者就只有该案。

**G17-086　有差异**　Cheapest 先筛选与前 n 日全升记录相合的方案，再比较代价。回译只说定价，遗漏了记录和匹配范围，若此前有未升日，该零价方案就不合格。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(History, Law : 𝒰) (old, more : History → Prop) (holds : Law → History → Prop) (simpler : Law → Law → Prop) (h : Law) . Simplest(old,holds,simpler,h) ⟶ (∀(w : History) . more(w) ⟶ old(w)) ⟶ (Simplest(more,holds,simpler,h) ↔ Compatible(more,holds(h)))
~~~

**现行回译**　已从能和观察相合的律中采纳最简单的一条。增加观察，候选的律和简繁关系不变。它仍属最简单的相合律，恰在它仍能与观察相合时。

### 3194

[对读与证明](notes/entries/10-Wittgenstein.md#3194)

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) . Consequence(nor(nor(p, q), nor(p, q)) ∷ nor(p, p) ∷ [], q)
~~~

**评阅时的回译**　把前面两个前提都写成或非式，仍推出 q。

**G16-008　存疑**　公式前提为或非写法的 p 或 q 与非 p。回译只说“前面两个前提”，本题和定义未交代其所指。

**现行回译**　两个前提都只用联合否定来写，仍能推出 q。

## 卡尔纳普

### 3344

[对读与证明](notes/entries/11-Carnap.md#3344)

~~~text
∀(I, S, T : 𝒰) (near : Rel(S)) (path : I → T → S) . stays(near, path) ⟶ (∀(t, u : T) (i, j : I) . Chain(links(near, path, t), i, j) ↔ Chain(links(near, path, u), i, j))
~~~

**评阅时的回译**　若各线在每个时刻之间的对应邻接完全相同，则沿邻接链能互达的线对也完全相同。

**G19-007　有差异**　公式对任意有序对保持从 i 到 j 的单向可达性。邻接未要求对称，互达限定为两向都通，漏掉只通一向的情形。

**现行回译**　若各线之间的邻接关系在所有时刻保持不变，那么对任意两条线 i、j，时刻 t 可沿邻接链从 i 到 j，当且仅当时刻 u 也可以。

### 3357

[对读与证明](notes/entries/11-Carnap.md#3357)

~~~text
∀(Q : 𝒰) (n : ℕ) (early : ℕ → Q) (x, y : Q) . x ≠ y ⟶ ([row : Q → ℕ → Q ≔ λ(z : Q) (t : ℕ) . if t < n then early(t) else z] (∀(i : Fin(n)) . row(x, val(i)) = row(y, val(i))) ∧ ¬(∃(f : (Fin(n) → Q) → Q) . ∀(z : Q) . f(λ(i : Fin(n)) . row(z, val(i))) = row(z, n)))
~~~

**评阅时的回译**　若可能的续值至少有两个，对任何 n 都能安排前 n 项完全相同、下一项不同的历程，故没有只靠此前 n 项就对所有这些续法都正确的预测函数。

**G19-032　有差异**　公式量化任意给定的前 n 项和任意两个不同续值。回译只说对每个 n 能安排一对这样的历程，弱化了对前缀和续值的全称要求。

**现行回译**　任给前 n 项和两个相异的值 x、y。从第 n 号位置起分别恒取 x、恒取 y，所得两列在前 n 项逐项相同。没有只读这 n 项的函数，能对每一种恒取 z 的续法都算对第 n 号位置的值。

### 3358

[对读与证明](notes/entries/11-Carnap.md#3358)

~~~text
∀(Q, T : 𝒰) (tasted, heard : T → Option(Q)) (q, r : Q) . (∀(t : T) . tasted(t) = none ∨ tasted(t) = some(q)) ⟶ (∀(t, u : T) . tasted(t) = some(q) ⟶ heard(t) = some(q) ⟶ heard(u) = some(r) ⟶ q ≠ r ⟶ Describes(compatible(tasted), q) ∧ ¬(∃(p : Q) . compatible(heard, p)))
~~~

**评阅时的回译**　味觉有一次 q 其余只有 q 或缺测，故唯一可恒取 q。听觉在两时刻分别记录 q 与另一值，就无法恒取一值。

**G19-071　有差异**　公式用同一 t 要求味觉和听觉同时记录 q。回译允许二者在不同时刻记录 q，漏掉了共同观测的前提。

**现行回译**　设味觉在各时刻只记 q 或缺测。在 t，味觉和听觉同记 q，在 u，听觉记到异于 q 的 r。则味觉只有常值 q 与记录相合，听觉没有任何相合的常值。

### 3428

[对读与证明](notes/entries/11-Carnap.md#3428)

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ⟶ (∀(i : E) (u, v : Prop) . ∃(p : ClassOf(A)) (q : ClassOf(B)) . (∀(x, y : E) . l(x) = l(y) ⟶ (p(l(x)) ↔ p(l(y)))) ∧ (∀(x, y : E) . r(x) = r(y) ⟶ (q(r(x)) ↔ q(r(y)))) ∧ (∀(j : E) . (p(l(j)) ↔ l(j) = l(i) ∧ u) ∧ (q(r(j)) ↔ l(j) = l(i) ∧ v)))
~~~

**评阅时的回译**　固定一个重现的成分对，可以分别指定两端是否具有某种用途，使各列对同值重复给出同样标记。

**G19-164　有差异**　公式先假定两列双向平行，且要求只在所选左值的重现处按指定真假标记，其他各处均为假。回译仅说固定一对、同值同标，漏掉平行前提和其他值的限制。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ⟶ (∀(i : E) . (λ(j : E) . l(j) = l(i)) = (λ(j : E) . r(j) = r(i)))
~~~

**现行回译**　若两列成分相随重现，则固定一次体验后，其左列成分再现的全部场合同右列成分再现的全部场合构成同一个类。

## 麦克法兰

### 3613

[对读与证明](notes/entries/12-MacFarlane.md#3613)

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ personal(likes, early, early) ∧ assessed(likes, early, early) ∧ Required(assessed(likes), ⊤, early, late) ∧ ¬Required(personal(likes), ⊤, early, late)
~~~

**评阅时的回译**　原处按两套标准都真。旧话仍在，改用现时口味触发撤回，沿用旧口味不触发。

**G20-152　有差异**　漏了后来不喜欢的条件。若现在仍喜欢，即使按现时口味重评也不会触发撤回。

**现行回译**　十岁时喜欢鱼条，二十岁时不喜欢了。当年的肯定在原处自评，按两种读法都真。若还没收回，按评估时的口味重评便须收回，按发言时的口味重评就没有触发这条规则。

### 3648

[对读与证明](notes/entries/12-MacFarlane.md#3648)

~~~text
∀(C : 𝒰) (L : C → Prop) (me, dog : C) . L(me) ⟶ ¬L(dog) ⟶ (∃(B : C → (C → Prop) → Prop) . B(me, personal(L, dog)) ∧ ¬B(me, assessed(L, me)))
~~~

**评阅时的回译**　有二元关系使琼相信对狗可口却不相信裸谓词表达的内容。

**G20-148　有差异**　漏了琼喜欢而狗不喜欢的条件。若二者都不喜欢且各处均不喜欢，两项内容相同，任何关系都不能一信一不信。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A, P : 𝒰) (believes : A → P → Prop) (joan : A) (tasty, tastyForDog : P) . believes(joan, tastyForDog) ⟶ ¬believes(joan, tasty) ⟶ tastyForDog ≠ tasty ∧ ¬(∃(p : P) . (believes(joan, p) ↔ believes(joan, tastyForDog)) ∧ (believes(joan, p) ↔ believes(joan, tasty)))
~~~

**现行回译**　若琼相信这种狗粮对狗可口，却不相信这种狗粮可口，那么这两项内容有别。用人与内容之间的二元相信关系，若人和内容全都固定，就无法分别给这两句信念报告配上所需的真值。

### 3690

[对读与证明](notes/entries/12-MacFarlane.md#3690)

~~~text
∀(W : 𝒰) (p, q : W → Prop) (w : W) (r, s, t : W → Prop) . knows(p, w, ⊤, r, s) ⟶ (∀(x : W) . p(x) ⟶ q(x)) ⟶ (∃(x : W) . t(x) ∧ ¬q(x) ∧ ¬r(x)) ⟶ knows(q, w, ⊤, r, s) ∧ ¬knows(p, w, ⊤, r, t) ∧ ¬knows(q, w, ⊤, r, t)
~~~

**评阅时的回译**　若原先知道 p，p 逐点蕴涵 q，另一标准却收入未排除的非 q 情形，则原标准下也知道 q，新标准下两项都不知道。

**G20-190　有差异**　公式把相信 q 也设为真，回译未交代。仅凭已知 p 与逐点蕴涵不能保证相信 q，因而不足以推出原处知道 q。

**现行回译**　若按原标准知道 p，且 p 逐点蕴涵 q，另一个标准又纳入了尚未排除的非 q 情形，那么原标准下知道 q，改用后一标准，两项都不知道。

### 3713

[对读与证明](notes/entries/12-MacFarlane.md#3713)

~~~text
[rain : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [dry : 𝔹 → Prop ≔ λ(b : 𝔹) . b = false] accept(indicative(fact(rain), impossibleAt(dry)), unknown) ∧ accept(possibleAt(fact(dry)), unknown) ∧ ¬allAt(unknown, λ(w : 𝔹) . ¬rain(w))
~~~

**评阅时的回译**　一处无雨且干，一处有雨且不干。原集接受例 20 两前提，却不接受无雨。

**G20-023　存疑**　公式的两前提是若有雨则不可能干及可能干，回译仅指例 20，所给定义未列该例的前提。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(W : 𝒰) (i, rain, dry : W → Prop) . might(i, rain) ⟶ might(i, dry) ⟶ (∀(w : W) . i(w) ⟶ rain(w) ⟶ ¬dry(w)) ⟶ accept(indicative(fact(rain), impossibleAt(dry)), i) ∧ accept(possibleAt(fact(dry)), i) ∧ might(i, λ(w : W) . ¬rain(w)) ∧ ¬allAt(i, λ(w : W) . ¬rain(w))
~~~

**现行回译**　雨还可能，街面干也还可能，未排除的情形中两者不同时出现。于是原信息接受「若下雨，街面就不可能干」和「街面可能干」。原信息容许没有下雨，却不接受「没有下雨」。

### 3719

[对读与证明](notes/entries/12-MacFarlane.md#3719)

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (x, y, one : A) . topChoice(d, x) ⟶ topChoice(d, y) ⟶ ¬needs(d, x, y) ⟶ ¬needs(d, y, x) ⟶ (∀(z : A) . topChoice(d, z) ⟶ needs(d, z, one)) ⟶ duty(d, one) ∧ ¬duty(d, x) ∧ ¬duty(d, y)
~~~

**评阅时的回译**　救甲救乙各为最优且互不要求，最优行动又都要求救人，则该救人，未必该专救甲，也未必该专救乙。

**G20-179　有差异**　给定两最优项互不要求，各自都有确定的反例，公式断定甲、乙各自都不构成单独义务，未必一词弱化了这一结论。

**现行回译**　救甲和救乙都是最优行动，救了其中一个仍可不救另一个。若每项最优行动都要求救人，就应当救人，却没有一定要救甲或一定要救乙的义务。

## 布兰顿

### 3776

[对读与证明](notes/entries/13-Brandom.md#3776)

~~~text
¬(∃(decode : (𝔹 → 𝔹 → Prop) → (𝔹 → Prop) → 𝔹 → 𝔹 → Prop) . ∀(input : 𝔹 → 𝔹 → Prop) (due : 𝔹 → Prop) (step : 𝔹 → 𝔹 → Prop) . (∀(a : 𝔹) . ∃(x : 𝔹) . input(x, a)) ⟶ (∀(a : 𝔹) . due(a)) ⟶ (∀(a, b : 𝔹) . step(a, b) ⟶ a ≠ b) ⟶ (∃(a, b : 𝔹) . step(a, b)) ⟶ (∀(a, b : 𝔹) . decode(input, due, a, b) ↔ step(a, b)))
~~~

**评阅时的回译**　两个词都有应用入口，也都可以追问，单凭这些资料仍不能统一还原允许的推论。

**G21-168　有差异**　公式限定可还原的候选关系至少有一步且无自环。回译漏了这两项，只说一般不能还原，丢失了这些限制下仍不能还原的结论。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(O, C : 𝒰) (applies : C → O → Prop) (follows : C → C → Prop) (description : C → Prop) (p : C) (x : O) . description(p) ⟶ applies(p,x) ⟶ (∀(c : C) . description(c) ⟶ (∃(d : C) . d ≠ c ∧ description(d) ∧ follows(c,d))) ⟶ (∀(c, d : C) . follows(c,d) ⟶ applies(c,x) ⟶ applies(d,x)) ⟶ (∃(q : C) . q ≠ p ∧ description(q) ∧ follows(p,q) ∧ applies(q,x))
~~~

**现行回译**　设用某个概念描述眼前的对象是合宜的。若描述总有通向别的描述的推论后果，这一次又能实行那步推论，就有另一个描述也合于这同一对象。

### 3802

[对读与证明](notes/entries/13-Brandom.md#3802)

~~~text
∀(O, K, M, S : 𝒰) (ordinary : M → O) (science : S → O) (feature : K → O → Prop) (m : M) . (∀(s : S) . ∃(k : K) . feature(k, ordinary(m)) ∧ ¬feature(k, science(s))) ⟶ ¬imageCoverage(ordinary, science)
~~~

**评阅时的回译**　给定一个有指称的日常词，若它同每个科学候选所指都能由一项对象性质分开，就不能逐一配出同指词。

**G21-132　有差异**　“由一项对象性质分开”也包括只有科学所指具备该性质的情形。公式要求对每个候选都有日常所指具备而科学所指不具备的性质，未假定性质集对取补封闭。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(M, S, O, C : 𝒰) (manifest : M → O → Prop) (science : S → O → Prop) (remains : O → C → Prop) (violin : M) (v : O) . manifest(violin,v) ⟶ (∀(s : S) (x : O) . science(s,x) ⟶ ¬(∀(c : C) . remains(x,c) ↔ remains(v,c))) ⟶ (∀(s : S) (x : O) . science(s,x) ⟶ x ≠ v) ∧ ¬(∀(x : O) . (∃(m : M) . manifest(m,x)) ⟶ (∃(s : S) . science(s,x)))
~~~

**现行回译**　若用科学词项能指明的候选者没有一个与这把小提琴的持存条件全都相合，每个候选者便都同琴有别。既然日常的「这把琴」确有所指，科学图景就未能包括日常用语的全部所指。

### 3826

[对读与证明](notes/entries/13-Brandom.md#3826)

~~~text
∀(W, C : 𝒰) (answer : W → C → Prop) (withhold : W → Prop) . (∀(w : W) (c : C) . answer(w, c) ⟶ (∃(v : W) . answer(v, c) ∧ ¬withhold(v))) ⟶ (∃(c : C) . shopMoves(answer, withhold, seems(c))) ⟶ (∃(c : C) . shopMoves(answer, withhold, seems(c)) ∧ shopMoves(answer, withhold, actual(c))) ∧ ¬(∀(m : Idiom(C)) . shopMoves(answer, withhold, m) ⟶ (∃(c : C) . m = seems(c)))
~~~

**评阅时的回译**　若每种应答都能在别处不受暂缓地作出，且有显色用法，就有某项内容既能说看似如此，也能直接说是如此，动作不会全是前一种。

**G21-052　有差异**　“别处”要求另一场合。公式只要求有一次同内容且不暂缓的应答，原本未暂缓时允许这一次本身作证。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A : 𝒰) (discriminates, reasonsWithGreen, observesGreen : A → Prop) (parrot, colorBlind : A) . (∀(a : A) . observesGreen(a) ⟶ discriminates(a) ∧ reasonsWithGreen(a)) ⟶ discriminates(parrot) ⟶ ¬reasonsWithGreen(parrot) ⟶ reasonsWithGreen(colorBlind) ⟶ ¬discriminates(colorBlind) ⟶ ¬observesGreen(parrot) ∧ ¬observesGreen(colorBlind) ∧ ¬(∀(a : A) . discriminates(a) ⟶ observesGreen(a)) ∧ ¬(∀(a : A) . reasonsWithGreen(a) ⟶ observesGreen(a))
~~~

**现行回译**　若观察报告绿色要求既能看出绿又会用这个词推论，能辨绿却不会推论的鹦鹉和会作推论却不能这样辨绿的色盲说话者，都还不能作这种观察报告。两项本领各自都不足以成事。

### 3833

[对读与证明](notes/entries/13-Brandom.md#3833)

~~~text
¬(∃(read : List(Option(𝔹)) → Prop) . ∀(j : Option(𝔹) → Option(𝔹)) . distinguishes(j) ⟶ (read(map(j, some(true) ∷ some(false) ∷ [])) ↔ j(none) = some(true)))
~~~

**评阅时的回译**　即使能在两项上分出保持与失效，也没有办法总从这两项的回答算出第三项是否获肯定。

**G21-086　有差异**　distinguishes 只要求三项中某处肯定、某处否定，未要求被读取的头两项本身分出保持和失效。第三项也可以提供其中一种回答。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(A, C, I, H : 𝒰) (grasps : A → C → Prop) (uses : I → C → Prop) (takesAsGood : A → I → Prop) (retains, retracts : A → I → H → Prop) . (∀(a : A) (c : C) . grasps(a,c) ⟶ (∃(i : I) . uses(i,c) ∧ takesAsGood(a,i))) ⟶ (∀(a : A) (i : I) . takesAsGood(a,i) ⟶ (∃(h : H) . retains(a,i,h) ∨ retracts(a,i,h))) ⟶ (∀(a : A) (c : C) . (∀(i : I) (h : H) . uses(i,c) ⟶ ¬retains(a,i,h) ∧ ¬retracts(a,i,h)) ⟶ ¬grasps(a,c))
~~~

**现行回译**　若掌握描述概念就要认可某项用到它的推论，而认可推论本来就包括能就某些附加前提判断该保留还是撤回推论，那么连一次这种判断也不会作，就谈不上掌握这个概念。

### 3900

[对读与证明](notes/entries/13-Brandom.md#3900)

~~~text
∀(X, C, D, M, S, O : 𝒰) (ordinary : M → X) (science : S → X) (ref : X → O) (o : C → X → Prop) (s : D → X → Prop) . (∀(a, b : X) . ref(a) = ref(b) ⟶ agrees(o, a, b)) ⟶ (∀(d : D) (x : X) . s(d, x) ⟶ (∃(c : C) . o(c, x) ∧ (∀(y : X) . o(c, y) ⟶ s(d, y)))) ⟶ (∀(m : M) . (∀(t : S) . ∃(d : D) . s(d, ordinary(m)) ∧ ¬s(d, science(t))) ⟶ ¬imageCoverage(λ(u : M) . ref(ordinary(u)), λ(t : S) . ref(science(t))))
~~~

**评阅时的回译**　设同指保证普通描述一致，且每次倾向适用都有足以保证它的当地描述。若某日常词与每个科学候选都在一项倾向上有别，就不存在全覆盖的同指对应。

**G21-190　有差异**　“在一项倾向上有别”未限定方向。公式要求逐个科学候选找到日常词具有而该候选不具有的倾向，只有反向差异时不满足这个前提。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(N, O, H : 𝒰) (manifest, scientific : N → Prop) (ref : N → O) (remains : N → H → Prop) (admitted : H → Prop) (m : N) . manifest(m) ⟶ (∀(h : H) (u, v : N) . admitted(h) ⟶ ref(u) = ref(v) ⟶ remains(u,h) ⟶ remains(v,h)) ⟶ (∀(s : N) . scientific(s) ⟶ (∃(h : H) . dividesOnSurvival(remains,m,s,h))) ⟶ ((∀(v : N) . manifest(v) ⟶ (∃(s : N) . scientific(s) ∧ ref(v) = ref(s))) ⟶ (∃(s : N) . scientific(s) ∧ ref(m) = ref(s) ∧ (∃(h : H) . dividesOnSurvival(remains,m,s,h) ∧ ¬admitted(h)) ∧ (∀(h : H) . dividesOnSurvival(remains,m,s,h) ⟶ ¬admitted(h)))) ∧ ((∀(s : N) . scientific(s) ⟶ (∃(h : H) . dividesOnSurvival(remains,m,s,h) ∧ admitted(h))) ⟶ ¬(∀(v : N) . manifest(v) ⟶ (∃(s : N) . scientific(s) ∧ ref(v) = ref(s))))
~~~

**现行回译**　取一个日常词项，假定它和每一个科学词项在持存条件上都有差别。在准许同指替换的情形中，同指项所说的东西必须同存同亡。要保住同指要求，就得为这个日常词找到一个同指的科学词，二者的每一项持存差异都在准许替换的范围之外。若每个科学词和这个日常词之间都还有一项持存差异落在准许替换的范围内，同指要求就不能成立。

### 3908

[对读与证明](notes/entries/13-Brandom.md#3908)

~~~text
∀(T, R, I, W : 𝒰) (users : W → I → Prop) (actual : W → T → Prop) . (∀(w : W) (t : T) . actual(w, t) ⟶ (∃(i : I) . users(w, i))) ⟶ (∀(access : W → W → Prop) (role : T → R) (s : T) (category : T → Prop) . category(s) ⟶ respects(role, category) ⟶ (∀(w : W) . neverUsers(users, w) ⟶ ¬distributed(actual(w), role, s, category)) ∧ ((∀(w : W) . neverUsers(users, w) ⟶ distributed(virtualAt(access, actual, w), role, s, category)) ↔ (∀(w : W) . neverUsers(users, w) ⟶ (∃(v : W) . access(w, v) ∧ (∃(i : I) . users(v, i)) ∧ (∃(t : T) . actual(v, t) ∧ role(t) = role(s))))))
~~~

**评阅时的回译**　实际使用须有使用者。若样本合格且同职保持分类，无人历史中实际分配判断失败，所有无人历史中虚拟分类都成立当且仅当各自都通向含同职使用者的历史。

**G21-001　有差异**　同职约束的是可达历史中实际使用的项 t，与样本 s 比较。使用者 i 只须存在，公式没有给使用者分配职能。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(L, E : 𝒰) (possible, actual, hasUsers : L → Prop) (belongs : E → L → Prop) (asTriangular, adjective : E → Prop) . (∀(l : L) . actual(l) ⟶ hasUsers(l)) ⟶ (∀(l : L) . ¬hasUsers(l)) ⟶ (∃(l : L) (e : E) . possible(l) ∧ belongs(e,l) ∧ asTriangular(e)) ⟶ (∀(l : L) (e : E) . possible(l) ⟶ belongs(e,l) ⟶ asTriangular(e) ⟶ adjective(e)) ⟶ (∃(e : E) . asTriangular(e) ∧ adjective(e) ∧ (∃(l : L) . possible(l) ∧ belongs(e,l)) ∧ ¬(∃(l : L) . actual(l) ∧ belongs(e,l)))
~~~

**现行回译**　设从来没有说话者，而现实语言总得有人使用。若有一种可能的语言含有与 triangular 同职的表达式，这些同职项又都算形容词，就能指出这样一个形容词的型，虽属某种可能语言，却不属于那一世界的任何现实语言。

### 3913

[对读与证明](notes/entries/13-Brandom.md#3913)

~~~text
∀(T, R : 𝒰) (role : T → R) (c : T → Category) . (∀(t, u : T) . role(t) = role(u) ⟶ c(t) = c(u)) ⟶ (∀(s : T) . c(s) = adjective ⟶ asCategory(role, c, inl(s), adjective) ∧ ¬asCategory(role, c, inl(s), dst) ∧ asCategory(role, c, inr(s), dst) ∧ ¬asCategory(role, c, inr(s), adjective))
~~~

**评阅时的回译**　原样本若为形容词，第一层是形容词而非分配式单称词，第二层是分配式单称词而非形容词。

**G21-038　有差异**　漏了同职项语法类别相同的前提。若同职另有非形容词，第一层的分配式形容词判断就失败。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(E : 𝒰) (predicative, dst : E → Prop) (dot, formThe : E → E) (role : E → E → Prop) (triangular : E) . predicative(triangular) ⟶ (∀(x : E) . dst(formThe(dot(x)))) ⟶ (∀(x : E) . predicative(x) ⟶ ¬dst(x)) ⟶ (∀(x, y : E) . role(x,y) ⟶ ((predicative(x) ↔ predicative(y)) ∧ (dst(x) ↔ dst(y)))) ⟶ (∀(x : E) . role(x,triangular) ⟶ predicative(x) ∧ ¬dst(x)) ∧ (∀(x : E) . role(x,formThe(dot(triangular))) ⟶ dst(x) ∧ ¬predicative(x)) ∧ ¬role(triangular,formThe(dot(triangular)))
~~~

**现行回译**　拿 triangular 来举例，同职项都是谓词，不是分配式单称词。先加点引号再冠以 the，用所得表达来举例，同职项都是分配式单称词，不是谓词。依这两类语法作用互斥的条件，两种样本就不能同职。

## 维勒曼

### 4012

[对读与证明](notes/entries/14-Velleman.md#4012)

~~~text
∀(live : Scene → Prop) . live(street) ⟶ (∀(identifies : Scene → 𝔹 → Prop) . (∀(x : Scene) (i : 𝔹) . intends(x, i) ⟶ intends(x, notᵦ(i)) ⟶ identifies(x, i)) ⟶ (common(afterNews(live), street, λ(x : Scene) . ∀(i : 𝔹) . intends(x, i)) ∧ common(afterNews(live), street, λ(x : Scene) . ∀(i : 𝔹) . identifies(x, i)) ↔ ¬(live(doorway) ∧ live(gathering))))
~~~

**评阅时的回译**　在此三场景中，若双方都有意向须能识别行动，公开修正后双方有意向和双方能识别同时成为共同知识，恰当门口与聚会没有同时保留。

**G22-005　有差异**　公式以仍保留的街上为共同知识的考察点，回译未交代。若只保留聚会并从聚会看，门口与聚会未同时保留，双方却并非都有意向。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(P O : 𝒰) (gives takes : P → O → Prop) (handoff : P → P → O → Prop) (wallet : O) (victim robber : P) . victim ≠ robber ⟶ gives(victim,wallet) ⟶ takes(robber,wallet) ⟶ (∀(p q : P) . gives(p,wallet) ⟶ takes(q,wallet) ⟶ handoff(p,q,wallet)) ⟶ ∃(p q : P) . p ≠ q ∧ gives(p,wallet) ∧ takes(q,wallet) ∧ handoff(p,q,wallet)
~~~

**现行回译**　在这次劫财的遭遇中，受害者交出钱包，劫匪接过它。若这两项举动合在一起构成该次交接，就有两名有别的参与者，交出和接过的是同一只钱包，共同完成的是这次交接。

### 4071

[对读与证明](notes/entries/14-Velleman.md#4071)

~~~text
∃(p, first, later : ℕ → Prop) . (∃(t : ℕ) . p(t)) ∧ (∃(t : ℕ) . later(t)) ∧ ¬collision(p, later) ∧ collision(p, first)
~~~

**评阅时的回译**　可以有持续投入的时刻，也有后来认出问题的时刻，二者从不重叠。提前认出问题则可与投入同在一刻。

**G22-050　有差异**　公式只要求投入与 later 各非空且不重叠、与 first 重叠，未要求 first 的识别先于 later。回译的提前和后来补入了时间次序。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(speaking aware : ℕ → Prop) (learn : ℕ) . aware(learn) ⟶ (∀(u v : ℕ) . u < v ⟶ aware(u) ⟶ aware(v)) ⟶ (∃(t : ℕ) . learn < t ∧ speaking(t)) ⟶ ∃(t : ℕ) . learn < t ∧ speaking(t) ∧ aware(t)
~~~

**现行回译**　发言者得知议案已经通过，在这段发言里始终记着所知的结果，得知以后还有支持这项议案的话说出口。那么有一个晚于得知的时刻，他既在发言，也知道议案已经通过。

## 韦瑟森

### 4125

[对读与证明](notes/entries/15-Weatherson.md#4125)

~~~text
∃(k : (Pair → Prop) → Prop) (basic : 𝔹 → (Pair → Prop) → Prop) (allowed : (Pair → Prop) → Prop) (rat : Pair → Prop) . (∀(p : Pair → Prop) . k(p) ⟶ p(⟨true, true⟩)) ∧ k(blueFixed) ∧ basic(false, blueFixed) ∧ ¬basic(true, blueFixed) ∧ (∀(p : Pair → Prop) . k(p) ∧ basic(true, p) ↔ permitsExclusion(allowed, p)) ∧ (∀(d : Pair → Prop) (a : Pair) . allowed(d) ⟶ Best(prize, d, a) ⟶ rat(a)) ∧ rat(redTrue) ∧ ¬rat(blueTrue)
~~~

**评阅时的回译**　有一组安排，知识都真、两时都知道蓝句，它起初基本，入局便不基本。局内已知又基本恰对应许可排除反例，红真合理、蓝真不合理。

**G23-190　有差异**　漏了每张许可表上所有逐列最优选项都须合理的全称约束。仅列红真合理和蓝真不合理无法保证此条件。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(Q, P : 𝒰) (known, basic, evidence : Q → P → Prop) (history, reliability : Q) (report : P) . (∀(q : Q) (p : P) . evidence(q, p) ↔ known(q, p) ∧ basic(q, p)) ⟶ evidence(history, report) ⟶ ¬evidence(reliability, report) ⟶ known(history, report) ∧ basic(history, report) ∧ (known(reliability, report) ⟶ ¬basic(reliability, report))
~~~

**现行回译**　若证据恰是可作基本理由的知识，且史书所载的一件事在研究历史时算证据、考察这本书的可靠性时不算，前一项考察中就知道它且可直接以它为理由。后一项考察中，若还知道它，它便不再是基本理由。

### 4188

[对读与证明](notes/entries/15-Weatherson.md#4188)

~~~text
∀(base : Prop) (v, h : ℕ) . base ⟶ v < h ⟶ verdict(base, v, h, h) ∧ ¬verdict(base, v, h, v) ∧ ¬sameRoute(base, v, h, h)
~~~

**评阅时的回译**　限两张钞票，通常条件已经满足。只查同分，预取都真能过关，预取第一张真不能过关。合取若另查答复途径也过不了关。

**G23-273　有差异**　还须给出v<h，即预取为真后的单张估值严格提高。若h=v，只预取第一张仍同分，回译的不过关就不成立。

**现行回译**　取两张钞票，原先同得 v，给定真钞时相应一张得 h，且 v 小于 h。若一般条件满足，只看是否同分，给定全真能过关，只给定第一张真就过不了关。对全真再核对得出平局的方法，也过不了关。

### 4245

[对读与证明](notes/entries/15-Weatherson.md#4245)

~~~text
∀(b, mistake, might : Prop) (threshold : ℕ) . threshold ≤ 999 ⟶ (b ⟶ mistake) ⟶ ¬mistake ⟶ might ⟶ ¬(threshold ≤ 999 ⟶ b) ∧ ((threshold ≤ 999 ⟶ b) ⟶ b ∧ might)
~~~

**评阅时的回译**　若信这项落空的预报会算犯错，而玛丽没有犯错，则任何已达到的门槛都不能保证她相信事件会发生。若仍按门槛归信，又会同时归给她相信和承认可能落空。

**G23-059　有差异**　公式另以might成立为前提，即玛丽已承认可能落空。回译只在结论中出现它，使归信看似还会推出这一承认。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀(believesEvent, saysMightFail, believesMightFail : Prop) (threshold : ℕ) . threshold ≤ 999 ⟶ (threshold ≤ 999 ⟶ believesEvent) ⟶ saysMightFail ⟶ (saysMightFail ⟶ believesMightFail) ⟶ believesEvent ∧ believesMightFail
~~~

**现行回译**　假定门槛至多为千分之九百九十九，达到它就算相信事情会发生。若玛丽真诚地说事情可能不发生，且凭这句答复能归给她对这种可能的信念，就会把事情会发生和事情可能不发生两项信念一同归给她。

### 4284

[对读与证明](notes/entries/15-Weatherson.md#4284)

~~~text
∀(k, z : ℤ) . (4 · (k + z)) · (4 · k) = (2 · (4 · k) + 8 · z) · (2 · k)
~~~

**评阅时的回译**　在偏移分子 z 介于 0 与 k 时，配合概率是 (k+z)/(2k)，乘 4 得 2+8z/d。

**G23-049　有差异**　公式仅给出任意整数k、z上的交叉乘积恒等式，未规定0≤z≤k，也未断言该比值是配合概率。除成分式还须k非零。

**现行回译**　任给整数 k、z，4(k＋z) 乘 4k 等于 (2·4k＋8z) 乘 2k。

### 4309

[对读与证明](notes/entries/15-Weatherson.md#4309)

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] (∀(a, e : 𝔹) . rationalizes(k, x, a, e) = interpreter(a, e)) ∧ (∀(a, e : 𝔹) . take(k, x, a, e) = 16 · betReturn(loss, a, e)) ∧ mutualReplies(k, 16 · k, true) ∧ mutualReplies(k, 0, false))
~~~

**评阅时的回译**　任一 L 大于 9，实际格上双方收益都照原表。人的切换点 4 与恒纳入、人的切换点 0 与恒排除，分别在所有容许信号和状态上互为最佳回应。

**G23-218　有差异**　两组互为最佳回应的组合相符，但人方各格的数值是原下注表的16倍，仅解释者逐格相等。回译须标明人方的单位换算。

**现行回译**　取整数 L＞9，令 k＝L＋1，x＝16(L−9)。在这个 x 上解释者四格的得分与配合表相同，人的收益逐格等于赌注收益的十六倍。恒计入 p 配以人的切换点 16k、恒排除 p 配以切换点零，在指定的信号和状态范围内都相互构成最佳回应。
