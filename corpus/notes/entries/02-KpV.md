# 康德《实践理性批判》　逐条核读

[著述与体系](../../systems/Kant.md) · [总目](../README.md) · [数据](../readings/02-KpV.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 纯粹理性自身对意志的规定

[《实践理性批判》序初印第 3 页，导论第 29–32 页，AA V 3、15–16](<https://www.korpora.org/Kant/aa05/003.html>)

> als reine Vernunft wirklich praktisch

康德把批判的首要任务定为说明纯粹理性实际具有实践效力。若纯粹理性自身能规定意志，经验性的理性便不能要求独占意志的规定。下文把这种要求写作一切规定根据皆为质料。

### 0327

推论　[`againstMonopoly`](../../PhilosophyLean/KantCritiques.lean#L1559)

在给定的立法结构里，若法则对每个主体和好恶条件都有效，便可找到形式这一规定根据，且不能说凡规定根据皆为质料。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∃(g : Ground) . determines(l, g) ∧ g = form) ∧ ¬(∀(g : Ground) . determines(l, g) ⟶ g = matter)
~~~

**范围**　规定根据至少有一项、类型只有形式与质料、质料效力依赖可缺的欲求，均已写入结构。未断言意欲的效果已经实现。

## 自由是道德律的存在根据，道德律是自由的认识根据

[序第 4–5 页注，参 §§5–7 第 51–56 页，AA V 4、28–31](<https://www.korpora.org/Kant/aa05/004.html>)

> die ratio essendi des moralischen Gesetzes

没有自由，就不会在我们心中遇到道德律。我们却须凭道德律的意识才有根据承认自由。下文先取消极意义的自由，把能为意志立法的根据置于现象因果系列之外。

### 0328

推论　[`ratioEssendi`](../../PhilosophyLean/KantCritiques.lean#L1605) · [C07](../../READINGS.md#c07)

若形式作为立法根据时不属现象，则缺少上述自由就不能有跨主体、跨好恶的普遍效力。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ ¬Free(c) ⟶ ¬Universal(valid(rule(c)))
~~~

**范围**　从普遍效力排除质料，依形式条件得到自由，再取逆否。没有从自由单向推出道德律，也没有把根据关系解释成先后发生。

### 0329

推论　[`ratioCognoscendi`](../../PhilosophyLean/KantCritiques.lean#L1618) · [C08](../../READINGS.md#c08)

若许可解释均满足形式条件，至少一例具普遍效力、至少一例不自由，则许可域里有自由的例子，却不能在全域认定自由。再以法则普遍有效筛选后，保留的域非空且例例自由。

~~~text
∀(A, I, X, W : 𝒰) (c : W → Account(A, I, X)) (allowed : W → Prop) . (∀(w : W) . allowed(w) ⟶ RationalForm(c(w))) ⟶ (∃(w : W) . allowed(w) ∧ Universal(valid(rule(c(w))))) ⟶ (∃(w : W) . allowed(w) ∧ ¬Free(c(w))) ⟶ (∃(w : W) . allowed(w) ∧ Free(c(w))) ∧ ¬Warrant(c, allowed) ∧ Warrant(c, WithLaw(c, allowed))
~~~

**范围**　把认识根据表达成增添一条证据后缩小解释域。道德律的意识何以有这种效力并未由筛选证明。

### 0330

例证　[`sameHistory`](../../PhilosophyLean/KantCritiques.lean#L1662) · [C09](../../READINGS.md#c09)

两种解释的自然前因逐项相同。其中确有自由者，保留两种时自由未获保证，要求法则普遍有效后便获保证。

~~~text
[c : 𝔹 → Account(𝟙, 𝔹, Ground) ≔ λ(b : 𝔹) . casesOfWill(b, ⊥)] (∀(x : Ground) . antecedent(c(true), x) ↔ antecedent(c(false), x)) ∧ (∃(w : 𝔹) . Free(c(w))) ∧ ¬Warrant(c, λ(x : 𝔹) . ⊤) ∧ Warrant(c, WithLaw(c, λ(x : 𝔹) . ⊤))
~~~

**范围**　相同的是前因谓词的外延，立法根据分别取形式和质料。没有声称两人的全部内在意识相同。

## 道德律的条件和它要求的对象

[序第 5–8 页，参第 99、215–241 页，AA V 4–6、54–55、119–132](<https://www.korpora.org/Kant/aa05/004.html>)

> Bedingungen des nothwendigen Objects

自由关系到道德律本身的可能。上帝和不死则是受法则规定的意志所必然要求的对象得以实现的条件。康德在辩证论中由最高善来说明这种需要。

### 0331

推论　[`objectConditions`](../../PhilosophyLean/KantCritiques.lean#L1692)

在所给最高善结构中，若法则普遍有效，思辨上又容许一例不兼有持续存在和经由创始者的安排，这两项合取就属简式的实践信念，并有思辨上容许的相合例。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (p : Project(W)) (o : Order(W)) (s : Progress(W)) (h : Highest(l, p, o, s)) . Universal(valid(l)) ⟶ (∃(w : W) . speculative(p, w) ∧ ¬(Continuance(s, w) ∧ throughAuthor(o, w))) ⟶ Faith(Need(p, λ(w : W) . Continuance(s, w) ∧ throughAuthor(o, w)), ∀(w : W) . speculative(p, w) ⟶ Continuance(s, w) ∧ throughAuthor(o, w)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(s, w) ∧ throughAuthor(o, w))
~~~

**范围**　从任务到德性与相称幸福、从二者到进展与创始者，分别由结构字段负担。持续存在只表示每一有限阶段都还在。

### 0332

推论　[`practicalCause`](../../PhilosophyLean/KantCritiques.lean#L2003)

在给定立法结构中，设形式作为立法根据时不属现象，法则又对每个主体和每种好恶条件都有效。若凡立法根据都算原因，理论认识均要有直观，直观所及都属现象，则有一项既是原因又是立法根据，既不列作自然前因，也不为这一理论认识所知。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(cause, intuition, known : X → Prop) . (∀(x : X) . legislates(c, x) ⟶ cause(x)) ⟶ (∀(x : X) . known(x) ⟶ intuition(x)) ⟶ (∀(x : X) . intuition(x) ⟶ appears(c, x)) ⟶ (∃(x : X) . cause(x) ∧ legislates(c, x) ∧ ¬antecedent(c, x) ∧ ¬known(x)))
~~~

**范围**　“立法者算原因”专就规定根据说，直接列为前提。结果不提供超感性原因的理论图景。

### 0333

推论　[`throughObject`](../../PhilosophyLean/KantCritiques.lean#L2017)

按给定最高善结构，法则有普遍效力时，凡德性及相称幸福共同保证的条件，都是实践所需，且有思辨容许的情形满足该条件。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (p : Project(W)) (o : Order(W)) (s : Progress(W)) (h : Highest(l, p, o, s)) . Universal(valid(l)) ⟶ (∀(q : W → Prop) . (∀(w : W) . Complete(o, w) ⟶ q(w)) ⟶ Need(p, q) ∧ (∃(w : W) . speculative(p, w) ∧ q(w)))
~~~

**范围**　从对象的必要条件转移到所有实践许可项，靠任务要求对象在这些项中皆能成立。实践许可域另有非空及相容要求。

### 0334

反例　[`coincidence`](../../PhilosophyLean/KantCritiques.lean#L2025)

即使最高善在每一实践许可情形都齐备，某一这样的情形也伴随另一条件，仍可有实践许可情形缺它。

~~~text
∃(p : Project(𝔹)) (o : Order(𝔹)) (q : 𝔹 → Prop) . Need(p, Complete(o)) ∧ (∃(w : 𝔹) . admissible(p, w) ∧ Complete(o, w) ∧ q(w)) ∧ ¬Need(p, q)
~~~

**范围**　在一个相合例中伴随出现只给存在见证。要说是该对象所需，须考察全部相关情形。

## 在内感官中给出的我

[序第 9–13 页及注，参第 53、56、169–175、188–189 页，AA V 6–7、29–31、94–97、104](<https://www.korpora.org/Kant/aa05/006.html>)

> in der Kritik der praktischen Vernunft

康德在这里接回第一批判的内直观学说。我在内感官中被给予为现象，在时间中的行动因而受自然前因规定。下列模型分别记录行动经过和法则意识，考察按时间追溯前因所能确定的内容。

### 0335

推论　[`innerAppearance`](../../PhilosophyLean/KantCritiques.lean#L2063)

若同一状态决定下一状态，某步状态决定行动，而给定行动与另一个许可选项相反，则两者初态不同。若自在读法会固定各选项初态，且自在与现象两种读法穷尽，便排除前者并得到后者。

~~~text
∀(W, S : 𝒰) (state : W → ℕ → S) (act : W → 𝔹) (n : ℕ) . (∀(u, v : W) (i : ℕ) . state(u, i) = state(v, i) ⟶ state(u, i + 1) = state(v, i + 1)) ⟶ (∀(u, v : W) . state(u, n) = state(v, n) ⟶ act(u) = act(v)) ⟶ (∀(w : W) . act(w) = true ⟶ (∀(options : W → Prop) . (∃(v : W) . options(v) ∧ act(v) = false) ⟶ (∀(intrinsic, appearance : Prop) . intrinsic ∨ appearance ⟶ (intrinsic ⟶ (∀(v : W) . options(v) ⟶ state(w, 0) = state(v, 0))) ⟶ (∃(v : W) . options(v) ∧ act(v) = false ∧ state(w, 0) ≠ state(v, 0)) ∧ ¬intrinsic ∧ appearance)))
~~~

**范围**　把自在读法同初态固定相连以及两项穷尽都是额外假设。不能只由递推方程导出主体的现象性。

### 0336

推论　[`twoStandpoints`](../../PhilosophyLean/KantCritiques.lean#L1633)

若形式条件和普遍效力成立且确有自然前因，则有立法根据不是自然前因，也有自然前因不作立法根据。因此并非所有自然前因都为意志立法。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∃(x : X) . antecedent(c, x)) ⟶ (∃(x : X) . legislates(c, x) ∧ ¬antecedent(c, x)) ∧ (∃(y : X) . antecedent(c, y) ∧ ¬legislates(c, y)) ∧ ¬(∀(x : X) . antecedent(c, x) ⟶ legislates(c, x))
~~~

**范围**　结论分的是两类根据的作用。它们仍可以就同一主体的一次行动考察。

### 0337

推论　[`innerSequence`](../../PhilosophyLean/KantCritiques.lean#L1707)

若同态必有同一后继，所取阶段的状态又决定行动，则给定一次肯定行动后，不能有另一个同初态而在此处取否定行动的历程。

~~~text
∀(W, S : 𝒰) (state : W → ℕ → S) (act : W → 𝔹) (n : ℕ) . (∀(u, v : W) (i : ℕ) . state(u, i) = state(v, i) ⟶ state(u, i + 1) = state(v, i + 1)) ⟶ (∀(u, v : W) . state(u, n) = state(v, n) ⟶ act(u) = act(v)) ⟶ (∀(w : W) . act(w) = true ⟶ ¬(∃(v : W) . state(w, 0) = state(v, 0) ∧ act(v) = false))
~~~

**范围**　每步同态同后继是跨历程要求。证明未把意志的立法根据当作序列中的一个状态。

### 0338

反例　[`awareness`](../../PhilosophyLean/KantCritiques.lean#L2446)

凡仅随所列自然前因而定的记录，都不能在这两种意志模型中判明法则是否普遍有效。

~~~text
∀(D : 𝒰) (record : 𝔹 → D) . (∀(u, v : 𝔹) . (∀(x : Ground) . antecedent(casesOfWill(u, ⊥), x) ↔ antecedent(casesOfWill(v, ⊥), x)) ⟶ record(u) = record(v)) ⟶ ¬(∃(readLaw : D → Prop) . ∀(w : 𝔹) . readLaw(record(w)) ↔ Universal(valid(rule(casesOfWill(w, ⊥)))))
~~~

**范围**　一边形式、一边质料，前因恰同。这里只否定由这种记录完全读出效力，并未给出道德意识的全部内容。

## 批判、人的义务及角色规范

[序第 14–15 页、20–21 页注，AA V 8、11，参 V 66](<https://www.korpora.org/Kant/aa05/008.html>)

> Menschenpflichten

义务原则的批判和针对人的义务分类所需材料不同。康德还借演说者与诗人能否造词说明，在特定身份下说许可或不许可，未必在谈道德义务。

### 0339

推论　[`dutiesNeedContext`](../../PhilosophyLean/KantCritiques.lean#L2119)

若两个场合原则相同而义务分类不同，就没有只读该原则能在一切场合复原分类的函数。

~~~text
∀(W, P, D : 𝒰) (principle : W → P) (division : W → D) (u, v : W) . principle(u) = principle(v) ⟶ division(u) ≠ division(v) ⟶ ¬(∃(f : P → D) . ∀(w : W) . division(w) = f(principle(w)))
~~~

**范围**　差异例必须另给。康德说还要了解作为主体的人，模型未把这些人类学条件列全。

### 0340

推论　[`rolePermission`](../../PhilosophyLean/KantCritiques.lean#L2128)

若演说者不获许可，诗人获许可，而两者的义务判断相同，则角色许可与义务判断不能处处等价。

~~~text
∀(A : 𝒰) (permit, duty : A → Prop) (orator, poet : A) . ¬permit(orator) ⟶ permit(poet) ⟶ (duty(orator) ↔ duty(poet)) ⟶ ¬(∀(a : A) . permit(a) ↔ duty(a))
~~~

**范围**　以造词为同一活动，诗人的自由有程度限制，布尔值只取准许差异。这里比较角色许可和义务，未定义道德上的许可。

## 赞同、习惯与数学的可分性

[序第 23–27 页，AA V 12–14，参第 88–90 页](<https://www.korpora.org/Kant/aa05/013.html>)

> die unendliche Theilbarkeit des Raumes

康德讨论用主观习惯替代客观必然会怎样影响判断的效力，并由休谟对数学的看法转到空间无限可分同彻底经验论的冲突。下面分别检查既往一致与有限检验能力。

### 0341

反例　[`expectation`](../../PhilosophyLean/KantCritiques.lean#L2137)

任一有限观察段都可使两种情形次次符合预期，且所有人都赞同，却不能由相同的旧结果固定接下来一次的结果。

~~~text
∀(n : ℕ) . ∃(result : 𝔹 → ℕ → Prop) (assent : 𝔹 → Prop) . (∀(a : 𝔹) . assent(a)) ∧ (∀(w : 𝔹) (i : ℕ) . i < n ⟶ result(w, i)) ∧ ¬Settled(λ(u, v : 𝔹) . ∀(i : ℕ) . i < n ⟶ (result(u, i) ↔ result(v, i)), λ(w : 𝔹) . result(w, n))
~~~

**范围**　赞同与结果用两个谓词分别记，模型没有让赞同本身提供新的证据。

### 0342

例证　[`depthTest`](../../PhilosophyLean/KantCritiques.lean#L2459)

无论先定多大的检验深度，自零逐步加一都能走到任意深处且继续，故该上限不能约束所有这样的链。

~~~text
∀(cap : ℕ) . (∀(n : ℕ) . ∃(y : ℕ) . Steps(λ(i, j : ℕ) . j = i + 1, 0, n, y) ∧ (∃(z : ℕ) . z = y + 1)) ∧ ¬(∀(n, y : ℕ) . Steps(λ(i, j : ℕ) . j = i + 1, 0, n, y) ⟶ n ≤ cap)
~~~

**范围**　用编号模拟分割的层次，没有构造空间的分割。把经验能力设为固定上界也是用来试验的一种解释。

## 为老年不匮乏而储蓄

[§1 初印第 35–38 页、§3 第 46 页注，AA V 19–21、25](<https://www.korpora.org/Kant/aa05/020.html>)

> arbeiten und sparen

康德以青年时工作储蓄的劝告说明，理性可以在指定目的下告诉人应取什么手段。若另有资源，劝告的条件就不一样。他随即换到不可作虚假承诺的例子。

### 0343

推论　[`saving`](../../PhilosophyLean/KantCritiques.lean#L2474)

若有该目的且须自备就须储蓄，又有追求该目的却无需自备且未储蓄的一例，则条件句普遍适用，持此目的而未储蓄者无需自备。仅给目的就必储蓄、人人皆有该目的并须自备，两者都不成立。

~~~text
∀(A, I : 𝒰) (aim, needsOwn, save : A → I → Prop) . (∀(a : A) (i : I) . aim(a, i) ⟶ needsOwn(a, i) ⟶ save(a, i)) ⟶ (∃(a : A) (i : I) . aim(a, i) ∧ ¬needsOwn(a, i) ∧ ¬save(a, i)) ⟶ Universal(λ(a : A) (i : I) . aim(a, i) ⟶ needsOwn(a, i) ⟶ save(a, i)) ∧ (∀(a : A) (i : I) . aim(a, i) ⟶ ¬save(a, i) ⟶ ¬needsOwn(a, i)) ∧ ¬Universal(λ(a : A) (i : I) . aim(a, i) ⟶ save(a, i)) ∧ ¬Universal(λ(a : A) (i : I) . aim(a, i) ∧ needsOwn(a, i))
~~~

**范围**　第一前提只给从两条件到储蓄的方向，未给反向。谓词若指实际行为，就已经假设有关人照办，不能由一项劝告保证。

**相关校读证明**　[KpV.counsel](../companion/KpV.md#s1)

## 空间的分割和检查深度

[序第 26–28 页，AA V 13–14。参第一批判 A165–166、A466–476、A523–526](<https://www.korpora.org/Kant/aa05/013.html>)

> die unendliche Theilbarkeit des Raumes

康德以空间的无限可分检验彻底经验论。下例给观测加上固定的可辨深度，几何分割则允许在每个层级再分。把分割的结论用到物体还需要两种操作之间的联系。

### 0344

辅助引理　[`noLastLevel`](../../PhilosophyLean/KantCritiques.lean#L10130)

每一自然数都有更大的数，而且没有一个自然数能压住所有自然数。

~~~text
(∀(n : ℕ) . ∃(m : ℕ) . n < m) ∧ ¬(∃(m : ℕ) . ∀(n : ℕ) . n ≤ m)
~~~

**范围**　这里只证层次编号可以继续，不涉及观察仪器能分辨到哪一级。

### 0345

反例　[`sameInspection`](../../PhilosophyLean/KantCritiques.lean#L10674)

任给深度 n，一条到 n 截止的关系与一直加一的关系，在从零起不超过 n 步能到哪些点上完全相同。后者能走 n 加一步，前者不能。

~~~text
∀(n : ℕ) . (∀(k, y : ℕ) . k ≤ n ⟶ (Steps(cut(n), 0, k, y) ↔ Steps(λ(i, j : ℕ) . j = i + 1, 0, k, y))) ∧ (∃(y : ℕ) . Steps(λ(i, j : ℕ) . j = i + 1, 0, n + 1, y)) ∧ ¬(∃(y : ℕ) . Steps(cut(n), 0, n + 1, y))
~~~

**范围**　截断点随检验深度而设。任何一次有限检查都不能区分这对为它构造的情形。

### 0346

推论　[`fromGeometry`](../../PhilosophyLean/KantCritiques.lean#L10701)

若每一次从已对应的空间位置作几何细分，都有一次物理细分能到相应位置，那么任意有限步几何细分都有同样步数的物理细分相配。

~~~text
∀(X, Y : 𝒰) (space : X → Y) (physical : X → X → Prop) (geometric : Y → Y → Prop) . (∀(x : X) (z : Y) . geometric(space(x), z) ⟶ (∃(y : X) . physical(x, y) ∧ space(y) = z)) ⟶ (∀(x : X) (n : ℕ) (z : Y) . Steps(geometric, space(x), n, z) ⟶ (∃(y : X) . Steps(physical, x, n, y) ∧ space(y) = z))
~~~

**范围**　逐步对应是实质前提。单从几何上没有最后一级还未取得它。

## 命令的语气和规定意志的根据

[§§1–3，第 37–47 页，AA V 20–26](<https://www.korpora.org/Kant/aa05/021.html>)

> er solle niemals lügenhaft

一条规则可以不把命令挂在当事人眼下的目的上。若对象实际存在所带来的快感先充当规定根据，还得问这种快感是否可对一切有关主体保证。两处普遍性的主语不同。

### 0347

反例　[`twoCommands`](../../PhilosophyLean/KantCritiques.lean#L10715)

两条命令都可在每种场合提出要求，一条正当另一条不正当，因此仅看要求所及的范围判不出正当性。

~~~text
∃(requires : 𝔹 → 𝔹 → Prop) (right : 𝔹 → Prop) . (∀(rule, situation : 𝔹) . requires(rule, situation)) ∧ right(true) ∧ ¬right(false) ∧ ¬FormCriterion(requires, right)
~~~

**范围**　构造把是否提出要求同有无根据独立记录。命令一律措辞并不自带立法资格。

### 0348

推论　[`materialCannotLegislate`](../../PhilosophyLean/KantCritiques.lean#L776)

若有效必须先有某欲求，且该欲求在至少一人一种情形下缺席，就不能对所有人所有情形有效。

~~~text
∀(A, I : 𝒰) (valid : A → I → Prop) . Material(valid) ⟶ ¬Universal(valid)
~~~

**范围**　Material 已经包含欲求缺席的实例。为何质料性的根据必容许这种差异还得看原文。

### 0349

推论　[`variableGround`](../../PhilosophyLean/KantCritiques.lean#L2488)

若有效要求欲求、欲求要求愉悦，同一人在一处有效而在另一处缺少愉悦，则一处有愉悦、另一处无相应欲求，且普遍效力不成立。

~~~text
∀(A, I : 𝒰) (valid, desire, joy : A → I → Prop) . (∀(a : A) (i : I) . valid(a, i) ⟶ desire(a, i)) ⟶ (∀(a : A) (i : I) . desire(a, i) ⟶ joy(a, i)) ⟶ (∃(a : A) (i, j : I) . valid(a, i) ∧ ¬joy(a, j)) ⟶ (∃(a : A) (i, j : I) . joy(a, i) ∧ ¬desire(a, j)) ∧ ¬Universal(valid)
~~~

**范围**　把根据和感受之间的依赖列成两个单向条件。变动的见证只需同一主体的两个处境。

## 愉悦的比较同普遍效力

[§§3–4，第 40–51 页，AA V 22–28](<https://www.korpora.org/Kant/aa05/022.html>)

> zum Princip der Selbstliebe

表象来源各异，只要都靠预期的愉悦决定选择，便仍以同类的根据规定意欲。康德接着考察各人共同追求自己的幸福能否给每个人同一条实践法则。

### 0350

例证　[`oneEnjoyment`](../../PhilosophyLean/KantCritiques.lean#L2501)

一选择开头的愉悦比另一选择多，此后却每一步都为零，另一选择每一步都有正量。

~~~text
∃(joy : 𝔹 → ℕ → ℕ) . joy(true, 0) > joy(false, 0) ∧ (∀(n : ℕ) . joy(false, n) > 0) ∧ (∀(n : ℕ) . joy(true, n + 1) = 0) ∧ ¬(∀(n : ℕ) . joy(true, n) > 0)
~~~

**范围**　用整数把当期强弱和持续满足拆开。未给幸福规定总和公式，更未要求每一步都追求最大值。

### 0351

反例　[`actualAgreement`](../../PhilosophyLean/KantCritiques.lean#L783)

只要主体域非空，两套效力规定便可以在一种情状下对所有人完全相同，其中一套普遍有效，另一套依赖可缺席的欲求而不普遍。

~~~text
∀(A : 𝒰) (a : A) . ∃(v, w : A → 𝔹 → Prop) . (∀(x : A) . v(x, true) ↔ w(x, true)) ∧ Universal(v) ∧ Material(w) ∧ ¬Universal(w)
~~~

**范围**　考察一处得到的一致不能决定换一种好恶时仍然有效。模型保留了同一批主体。

## 物主死后无人能举证的寄存

[§4 注第 49 页，AA V 27](<https://www.korpora.org/Kant/aa05/027.html>)

> dessen Eigenthümer verstorben ist

康德设定手边有一笔寄存，物主去世且未留字据。为了安全地增加财产而否认这样的寄存，一旦成为谁都可用的法则，便会损及寄存本身得以成立的条件。

### 0352

推论　[`selfDefeat`](../../PhilosophyLean/KantCritiques.lean#L805)

若每人都可抵赖，而这种许可使任何人都不再指望从有权抵赖者那里取回寄物，又规定交付以返还预期为条件，就不再有寄存。

~~~text
∀(A : 𝒰) (d : Deposit(A)) . Public(d) ⟶ (∀(a : A) . mayDeny(d, a)) ⟶ ¬Viable(d)
~~~

**范围**　Public 在这里含许可消除预期这一实质后果。仅仅让人知道准则，尚不足以代入。

### 0353

反例　[`permissionAlone`](../../PhilosophyLean/KantCritiques.lean#L810)

给定至少一人，可以人人都获准抵赖，仍有寄存，而且许可摧毁返还预期的条件失败。

~~~text
∀(A : 𝒰) (a : A) . ∃(d : Deposit(A)) . (∀(x : A) . mayDeny(d, x)) ∧ Viable(d) ∧ ¬Public(d)
~~~

**范围**　关系准许交付者和保管者相同。这个最小反例未描述真实寄存人的信赖心理。

**相关校读证明**　[KpV.knownToEach](../companion/KpV.md#s2)

### 0354

例证　[`documentedDeposit`](../../PhilosophyLean/KantCritiques.lean#L2560)

可并列两套制度。第一套中公开许可消除返还期待，人人可抵赖，寄存消失。第二套中同一条件句成立且有寄存。

~~~text
∀(A : 𝒰) (a : A) . ∃(ds : 𝔹 → Deposit(A)) . Public(ds(false)) ∧ (∀(x : A) . mayDeny(ds(false), x)) ∧ ¬Viable(ds(false)) ∧ Public(ds(true)) ∧ Viable(ds(true))
~~~

**范围**　见证把有凭据的一类排除在抵赖许可之外。两种制度以标签区分，并未证明文书本身必能保障履行。

**相关校读证明**　[KpV.proofOfDeposit](../companion/KpV.md#s3)

## 兄弟都想要米兰的笑谈

[§4 注第 50–51 页，AA V 28](<https://www.korpora.org/Kant/aa05/028.html>)

> mein Bruder Karl haben will

康德借一句笑谈说明以各自的幸福为根据时的冲突。兄弟俩都想要米兰，各自愿望的内容却包含把米兰归给自己。

### 0355

例证　[`milan`](../../PhilosophyLean/KantCritiques.lean#L2510)

有两名不同人时，人人分别都可作唯一获授者，不能有同一个获授者等于每个人，也不能从无差别的共同输入选出一个等于所有人的结果。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : A) . ∃(award : A) . award = x) ∧ ¬(∃(award : A) . ∀(x : A) . award = x) ∧ ¬(∃(common : 𝟙 → A) . ∀(x : A) . x = common(⋆))
~~~

**范围**　用一个位置表达排他授予。如果能共享，形式条件就已改变。

## 从立法形式推到自由，再从自由确定法则

[§§5–6，第 51–53 页，AA V 28–29，参序第 5 页注](<https://www.korpora.org/Kant/aa05/029.html>)

> weisen also wechselweise auf einander

先假定唯有准则的立法形式能规定意志，问这种意志的性质。再假定意志自由，问什么样的法则能够规定它。两个方向都用到对质料或形式来源的说明。

### 0356

推论　[`fromForm`](../../PhilosophyLean/KantCritiques.lean#L1591)

若立法根据恰为形式，而作为立法根据的形式不属现象，则凡立法根据都不属现象。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ FormAlone(determines(rule(c))) ⟶ Free(c)
~~~

**范围**　从种类回到具体根据，要用结构中种类和实例的对应。此处取自由的消极规定。

### 0357

推论　[`fromFreedom`](../../PhilosophyLean/KantCritiques.lean#L1596)

若质料作为规定根据总属现象，而立法根据不属现象，则惟有形式规定。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . SensibleMatter(c) ⟶ Free(c) ⟶ FormAlone(determines(rule(c)))
~~~

**范围**　由自由排除质料。再由形式和质料穷尽且实际有根据得到形式，后两点已内置。

### 0358

反例　[`missingPremise`](../../PhilosophyLean/KantCritiques.lean#L1680)

可有普遍效力、排除质料作根据、质料若立法必属现象，仍让形式也属现象，从而缺少规定中的自由。

~~~text
∃(c : Account(𝟙, 𝔹, Ground)) . Universal(valid(rule(c))) ∧ Independent(determines(rule(c))) ∧ SensibleMatter(c) ∧ ¬RationalForm(c) ∧ ¬Free(c)
~~~

**范围**　这回形式作为立法根据不属现象的条件明确失败。用来测量上一方向不可偷省的前提。

## 道德律对受感性影响的意志具有约束力

[§1 第 36 页、§7 第 57–58 页，AA V 20、32](<https://www.korpora.org/Kant/aa05/032.html>)

> keiner dem moralischen Gesetze

对受感性影响的理性者，道德律带有约束。康德设想神圣意志不可能把违背法则的准则采作自己的准则，由此分清法则的适用和约束的方式。

### 0359

例证　[`holyContrast`](../../PhilosophyLean/KantCritiques.lean#L2548)

可有普遍有效的一条要求，两个主体各有合乎要求的可能选择，凡可能且符合者都在适用范围内，但只有其中一位可能违反。

~~~text
∃(valid, possible, conforms : 𝔹 → 𝔹 → Prop) . Universal(valid) ∧ (∀(a : 𝔹) . ∃(i : 𝔹) . possible(a, i) ∧ conforms(a, i)) ∧ (∀(a, i : 𝔹) . possible(a, i) ⟶ conforms(a, i) ⟶ valid(a, i)) ∧ CanOppose(possible, conforms, false) ∧ ¬CanOppose(possible, conforms, true)
~~~

**范围**　模型只把反对选择是否可能作为差异。没有从两类取值推得一个神圣意志现实存在。

### 0360

概念与条件　[`reciprocal`](../../PhilosophyLean/KantCritiques.lean#L826)

只要有某种规定根据，且种类限为形式和质料，则恰由形式规定当且仅当排除质料规定。

~~~text
∀(d : Ground → Prop) . (∃(g : Ground) . d(g)) ⟶ (FormAlone(d) ↔ Independent(d))
~~~

**范围**　此处 Independent 只是否定质料规定。与第 356–358 项排除现象的自由相联，仍须说明形式与质料从何而来。

## 绞架前能否拒绝伪证

[§6 注第 54 页，AA V 30，参第 171 页](<https://www.korpora.org/Kant/aa05/030.html>)

> ein falsches Zeugniß

先问眼前享乐后立即处死能否压过欲望，再问君主要人诬陷一个正直者、以处死相威胁时能否拒绝。康德把不能预断自己将怎样做和承认自己能够怎样做放在同一回答里。

### 0361

推论　[`refusal`](../../PhilosophyLean/KantCritiques.lean#L2039)

若至少有一个可行答复合乎要求，而合乎要求排除伪证，就有一个可行答复不作伪证。

~~~text
∀(W : 𝒰) (openTo, right, falseWitness : W → Prop) . (∃(w : W) . openTo(w) ∧ right(w)) ⟶ (∀(w : W) . right(w) ⟶ ¬falseWitness(w)) ⟶ CanRefuse(openTo, falseWitness)
~~~

**范围**　由应当通向能够的关键工作放在第一项可行性里。模型没有从命令的句法推出行动能力。

### 0362

例证　[`answerUndecided`](../../PhilosophyLean/KantCritiques.lean#L2046)

可有合乎要求的可行答复且合规排除说谎，并能拒绝。仍可既非每一可行答复都说谎，也非每一可行答复都不说谎。

~~~text
∃(openTo, right, lie : 𝔹 → Prop) . (∃(w : 𝔹) . openTo(w) ∧ right(w)) ∧ (∀(w : 𝔹) . right(w) ⟶ ¬lie(w)) ∧ CanRefuse(openTo, lie) ∧ ¬(∀(w : 𝔹) . openTo(w) ⟶ ¬lie(w)) ∧ ¬(∀(w : 𝔹) . openTo(w) ⟶ lie(w))
~~~

**范围**　两个选项分属两侧。开放性条件不足以预测实际选了什么。

## 自律和意欲的对象

[§§7–8 第 54–61 页及第 72–87 页，AA V 31–34、41–48](<https://www.korpora.org/Kant/aa05/034.html>)

> alles Wollen auch einen Gegenstand

康德承认一切意欲都要有所欲。他以他人的幸福为例，说明把它作为意欲的对象和以同情的欲求作为准则有效的条件，对准则的普遍性有不同影响。

### 0363

推论　[`autonomy`](../../PhilosophyLean/KantCritiques.lean#L850)

在给定立法结构里，若效力遍及所有主体和好恶条件，则只有形式作规定根据且排除了质料。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ FormAlone(determines(l)) ∧ Independent(determines(l))
~~~

**范围**　普遍效力是输入。以质料立法必依赖可变欲求、形式质料两类穷尽且确有根据，都是结构的规定。

### 0364

例证　[`objectCanRemainWithoutBeingCondition`](../../PhilosophyLean/KantCritiques.lean#L2962)

有主体时可让效力普遍、凡有效处都有所欲对象，同时有对象而无同情的一例。因此效力不以同情为必要条件，也不属模型的质料依赖。

~~~text
∀(A : 𝒰) (a : A) . ∃(valid, object, sympathy : A → 𝔹 → Prop) . Universal(valid) ∧ (∀(x : A) (i : 𝔹) . valid(x, i) ⟶ object(x, i)) ∧ (∃(x : A) (i : 𝔹) . object(x, i) ∧ ¬sympathy(x, i)) ∧ ¬ConditionedBy(valid, sympathy) ∧ ¬Material(valid)
~~~

**范围**　对象在此记为有所指向。它为何被形式法则纳为目的，须另给论证。

### 0365

推论　[`antecedentEndCannotLegislate`](../../PhilosophyLean/KantCritiques.lean#L2984)

若准则有效要求预先给定某个目的，且有一人一情形没有该目的，则准则不普遍有效。

~~~text
∀(A, I : 𝒰) (valid, endGiven : A → I → Prop) . (∀(a : A) (i : I) . valid(a, i) ⟶ endGiven(a, i)) ⟶ (∃(a : A) (i : I) . ¬endGiven(a, i)) ⟶ ¬Universal(valid)
~~~

**范围**　缺失一例是反证所需见证。由法则本身规定的目的如何取得，尚未讨论。

## 伪证者、受罚者和自我满意

[§8 注二，第 62–68 页，AA V 35–39](<https://www.korpora.org/Kant/aa05/035.html>)

> eines falschen abgelegten Zeugnisses

友人拿好处替自己的伪证辩护，推荐管家时又想用精于自利证明他值得信赖。康德用这两个例子辨别幸福和义务的标准，再考察行动能力、处罚的正当性和履行义务后的自我满意。

### 0366

例证　[`falseTestimonySeparatesStandards`](../../PhilosophyLean/KantCritiques.lean#L3000)

可让同一行为按审慎尺度合算、按道德尺度不合格，两种判断便不会处处一致。

~~~text
∃(s : Assessment(𝔹)) . prudent(s, true) ∧ ¬moral(s, true) ∧ ¬SameVerdict(s)
~~~

**范围**　给两套评价直接赋值，演示它们可以分开。未证明所有听者的实际反应。

### 0367

推论　[`powerConditionSeparatesPrescriptions`](../../PhilosophyLean/KantCritiques.lean#L3026)

若道德上要求的都能做到，而至少有一样幸福所要求的做不到，则两套要求并不处处等价。

~~~text
∀(A, I : 𝒰) (moral, happiness, canDo : A → I → Prop) . (∀(a : A) (i : I) . moral(a, i) ⟶ canDo(a, i)) ⟶ (∃(a : A) (i : I) . happiness(a, i) ∧ ¬canDo(a, i)) ⟶ ¬(∀(a : A) (i : I) . moral(a, i) ↔ happiness(a, i))
~~~

**范围**　“要求便能做”是论证前提，幸福方面也须给出缺少手段或能力的实例。

### 0368

推论　[`independentDesertRefutesPenaltyAccount`](../../PhilosophyLean/KantCritiques.lean#L3039)

把犯罪与幸福损失等同，又把损失都归在受罚的情形下，会同一件已构成犯罪而未受罚的事相矛盾。

~~~text
∀(X : 𝒰) (crime, penalized, loss : X → Prop) . (∀(x : X) . crime(x) ↔ loss(x)) ⟶ (∀(x : X) . loss(x) ⟶ penalized(x)) ⟶ (∃(x : X) . crime(x) ∧ ¬penalized(x)) ⟶ ⊥
~~~

**范围**　未受罚而有罪是独立的规范判断。此处只须由犯罪到损失这一个方向，未说人人受罚后才有罪。

### 0369

反例　[`effectDoesNotSupplySoleGround`](../../PhilosophyLean/KantCritiques.lean#L3051)

可令有所感受要求先有相应认识，仍有已认识却无该感受的实例，于是两者并不等价。

~~~text
∃(recognize, feel : 𝔹 → Prop) . (∀(x : 𝔹) . feel(x) ⟶ recognize(x)) ∧ (∃(x : 𝔹) . recognize(x) ∧ ¬feel(x)) ∧ ¬(∀(x : 𝔹) . recognize(x) ↔ feel(x))
~~~

**范围**　联系写成必要条件，没有写先后时序。康德谈培养道德感时还要说明认识义务如何可能产生满意。

## 质料规定根据的表格

[§8 注二第 68–71 页，初印第 69 页表，AA V 39–41](<https://www.korpora.org/Kant/aa05/040.html>)

> Praktische materiale Bestimmungsgründe

表中先区分主观和客观，再分外在和内在。教育、政制、身体感受、道德感、完善和神意是所举的六项。各家名字标的是康德在这里怎样归类，解释各家仍要回到各自作品。

### 0370

概念与条件　[`eachCellRepresented`](../../PhilosophyLean/KantCritiques.lean#L3094)

给定任一立场和位置，六个名称中至少有一个落在这一格。

~~~text
∀(s : Standpoint) (l : Location) . ∃(g : NamedMaterialGround) . standpoint(g) = s ∧ location(g) = l
~~~

**范围**　四格不空并不等于所有学说已经列尽。允许同一格内再有其他根据时，此结论依然成立。

### 0371

推论　[`formalConclusion`](../../PhilosophyLean/KantCritiques.lean#L3118)

在所用立法结构中，只要效力普遍，就只有形式为规定根据且无质料规定。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ FormAlone(determines(l)) ∧ Independent(determines(l))
~~~

**范围**　复用第 363 项的结构推论。表中列出六名这一事实没有承担从所有候选中排除质料的工作。

## 道德律的演绎与自由的积极规定

[第一章一，第 72–82 页，参 167–168 页，AA V 41–47、92–93](<https://www.korpora.org/Kant/aa05/046.html>)

> Deduction des moralischen Gesetzes

康德在道德律处改变了知性范畴演绎的证明方向。道德律本身给自由这种因果性以实践上的实在性。下例只给出不受自然前因规定的条件，考察从中取得积极立法根据还缺的前提。

### 0372

推论　[`twoDescriptions`](../../PhilosophyLean/KantCritiques.lean#L3965)

若形式作为根据不属现象而质料作为根据属现象，则仅由形式规定与立法不依现象等价，后者又与排除质料等价。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ SensibleMatter(c) ⟶ (FormAlone(determines(rule(c))) ↔ Free(c)) ∧ (Free(c) ↔ Independent(determines(rule(c))))
~~~

**范围**　两项来源假设及根据分类共同支撑双向关系。参与等价的三个谓词还没有“普遍有效”。

### 0373

推论　[`positiveDetermination`](../../PhilosophyLean/KantCritiques.lean#L3979)

若形式条件和普遍效力成立，立法根据都不属现象，确有立法根据具形式且不属现象，并且每一立法根据都如此。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ Free(c) ∧ (∃(x : X) . ByReason(c, x)) ∧ (∀(x : X) . legislates(c, x) ⟶ ByReason(c, x))
~~~

**范围**　单列存在项避免没有任何规定时全称空真。ByReason 就取这三项要求，没有说明实践作用的物理机制。

### 0374

反例　[`reverseNeedsMore`](../../PhilosophyLean/KantCritiques.lean#L4002)

可同时满足形式与质料的来源要求、立法不依现象、仅由形式规定且有如此规定的实例，仍没有普遍效力。

~~~text
∃(c : Account(𝟙, 𝔹, Ground)) . RationalForm(c) ∧ SensibleMatter(c) ∧ Free(c) ∧ FormAlone(determines(rule(c))) ∧ (∃(x : Ground) . ByReason(c, x)) ∧ ¬Universal(valid(rule(c)))
~~~

**范围**　结构只限制质料规定对欲求的依赖。要从形式反推每人都受约束，尚缺适用范围的理由。

## 原型、摹本及两条准则的检验

[第一章一，第 74–81 页，AA V 43–46，参第 123 页](<https://www.korpora.org/Kant/aa05/044.html>)

> als allgemeines Naturgesetz

法则给感性自然提供一种可思想的秩序，同时须保留自然机制。康德请读者把作证、任意处分生命等准则当成普遍自然法则，考察这样的自然能否维持。几种检验所需的“普遍”各有所指。

### 0375

反例　[`separatePowers`](../../PhilosophyLean/KantCritiques.lean#L4019)

每一成员都可在某个合乎自然条件的历程中行为合式，却未必有一个这样的历程让全体同时合式。

~~~text
∃(nature : 𝔹 → Prop) (fits : 𝔹 → 𝔹 → Prop) . (∀(a : 𝔹) . ∃(w : 𝔹) . nature(w) ∧ fits(a, w)) ∧ ¬Copy(nature, fits)
~~~

**范围**　摹本在这里要求共同实现。分开给予足够的物理能力尚不能拼成这个共同见证。

### 0376

推论　[`testimony`](../../PhilosophyLean/KantCritiques.lean#L4029)

若能作证据就排除被看作虚假，而所有陈述都被看作虚假，则没有陈述还能作证据。

~~~text
∀(X : 𝒰) (evidence, seenFalse : X → Prop) . (∀(x : X) . evidence(x) ⟶ ¬seenFalse(x)) ⟶ (∀(x : X) . seenFalse(x)) ⟶ ¬(∃(x : X) . evidence(x))
~~~

**范围**　所说是被当作故意不实。由暗中作伪到普遍被识破另有一步。

### 0377

例证　[`concealedIntention`](../../PhilosophyLean/KantCritiques.lean#L4034)

每项陈述都可存心作假，仍有被采为证据的陈述，已被看破的都不能作证据，并非每项都被看破。

~~~text
∃(evidence, seenFalse, intendedFalse : 𝔹 → Prop) . (∀(x : 𝔹) . evidence(x) ⟶ ¬seenFalse(x)) ∧ (∀(x : 𝔹) . intendedFalse(x)) ∧ (∃(x : 𝔹) . evidence(x)) ∧ ¬(∀(x : 𝔹) . seenFalse(x))
~~~

**范围**　意图与人们关于它的判断分别给值，显示上一项中全体被视作虚假的分量。

### 0378

反例　[`permissionAndPermanence`](../../PhilosophyLean/KantCritiques.lean#L4047)

可设每一步都获许可，行使者必获许可，同时任何有限阶段内都没有人行使。

~~~text
∃(permit, exercise : ℕ → Prop) . (∀(i : ℕ) . permit(i)) ∧ (∀(i : ℕ) . exercise(i) ⟶ permit(i)) ∧ (∀(n, i : ℕ) . i ≤ n ⟶ ¬exercise(i))
~~~

**范围**　验证从普遍许可到实际瓦解的缺口。康德能否意愿一个人人依该准则行事的自然，还要作反事实检验。

### 0379

例证　[`noPerfectExample`](../../PhilosophyLean/KantCritiques.lean#L4056)

即使两种处境里都未遵行，也可以有普遍效力及理性规定的实例，且同样的效力资料判不出行动成败。

~~~text
∃(c : Account(𝟙, 𝔹, Ground)) (obey, success : 𝔹 → Prop) . Universal(valid(rule(c))) ∧ (∀(i : 𝔹) . ¬obey(i)) ∧ (∃(x : Ground) . ByReason(c, x)) ∧ ¬Settled(λ(i, j : 𝔹) . valid(rule(c), ⋆, i) ↔ valid(rule(c), ⋆, j), success)
~~~

**范围**　立法根据存在与实际执行成功分别记。没有把未遵行反向归因于法则无效。

## 同一行动与两种因果说明

[第一章一、二，第 80–98 页，AA V 46–55](<https://www.korpora.org/Kant/aa05/049.html>)

> Begriff der Ursache

法则提供自由的实践规定，第一批判的因果范畴则约束事件经验。康德容许同一行动在时间中的发生接受因果说明，作为可归责的行为又涉及意志的规定根据。以下分别写出两项检验，再规定涉及同一行动的条件。

### 0380

例证　[`historyAndLaw`](../../PhilosophyLean/KantCritiques.lean#L4071)

对指定历史的每一项都可给客观次序并回溯任意有限步。另一对意志解释中，起初自由未获保证。加入法则要求后仍有解释存留，每个存留者都有理性规定的根据。

~~~text
∀(m : ℕ) . [c : 𝔹 → Account(𝟙, 𝔹, Ground) ≔ λ(b : 𝔹) . casesOfWill(b, ⊥)] ObjectiveOrder(earlierState, m) ∧ (∀(d : ℕ) . ∃(j : ℕ) . Steps(Prior(earlierState), m, d, j)) ∧ ¬Warrant(c, λ(x : 𝔹) . ⊤) ∧ (∃(w : 𝔹) . WithLaw(c, λ(x : 𝔹) . ⊤, w)) ∧ (∀(w : 𝔹) . WithLaw(c, λ(x : 𝔹) . ⊤, w) ⟶ (∃(x : Ground) . ByReason(c(w), x)))
~~~

**范围**　两组结论合取。这里还没有一条等式把那段历史的特定前项认作某一解释里的自然前因。

### 0381

推论　[`oneAction`](../../PhilosophyLean/KantCritiques.lean#L4093)

若该行动是事件经验，图型要求的前项均属其自然前因，并有形式条件和普遍效力，再给立法根据作原因及理论认识须经现象直观两项要求，就有不同的两项。一个在先且不立法，一个依理性立法、算原因却不被理论认识。

~~~text
∀(A, I, R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) (m : ℕ) . Experience(t, u, m) ⟶ (∀(c : Account(A, I, R)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(x : R) . requiresBefore(k, x, item(t, m)) ⟶ antecedent(c, x)) ⟶ (∀(cause, intuition, known : R → Prop) . (∀(x : R) . legislates(c, x) ⟶ cause(x)) ⟶ (∀(x : R) . known(x) ⟶ intuition(x)) ⟶ (∀(x : R) . intuition(x) ⟶ appears(c, x)) ⟶ (∃(y, x : R) . order(k, m, y, item(t, m)) ∧ antecedent(c, y) ∧ ¬legislates(c, y) ∧ ByReason(c, x) ∧ cause(x) ∧ ¬known(x) ∧ y ≠ x)))
~~~

**范围**　同一个行动指标和前项对应把两种说明接上。没有把理性原因安排为时间系列中更早的一件事。

### 0382

反例　[`necessityLeavesCauseOpen`](../../PhilosophyLean/KantCritiques.lean#L4123)

任给 n，可以两种图型处处给出客观次序，次序记录完全同一，前 n 项对所需前因也一致，但在第 n 号没有一个共同的必需前因。

~~~text
∀(n : ℕ) . ∃(k : 𝔹 → Schema(history)) . (∀(b : 𝔹) (i : ℕ) . ObjectiveOrder(k(b), i)) ∧ (∀(a, i, j : ℕ) . order(k(true), j, a, i) ↔ order(k(false), j, a, i)) ∧ (∀(i : ℕ) . i < n ⟶ (∀(a : ℕ) . requiresBefore(k(true), a, i) ↔ requiresBefore(k(false), a, i))) ∧ ¬(∃(a : ℕ) . ∀(b : 𝔹) . requiresBefore(k(b), a, n))
~~~

**范围**　总有某个依法在先者与能说出哪一个必定在先不同。计数从零开始。

## 其余范畴同纯粹意志的联系

[第一章二第 98–100 页，AA V 55–56](<https://www.korpora.org/Kant/aa05/056.html>)

> allen übrigen Kategorien

康德把扩展限制到同纯粹意志的规定根据或对象相联系的范围。这里专测前一条途径，对每个待扩展的范畴检查这种联系是否不可分。

### 0383

推论　[`restrictedExtension`](../../PhilosophyLean/KantCritiques.lean#L4151)

设许可域都满足形式条件，有一例还符合法则。若某范畴的使用由域内任何理性立法实例保证，另有一许可例没有这种使用，则有许可例使用它，且在法则限制下全有、原域内并非全有。

~~~text
∀(A, I, X, W : 𝒰) (c : W → Account(A, I, X)) (allowed : W → Prop) . (∀(w : W) . allowed(w) ⟶ RationalForm(c(w))) ⟶ (∃(w : W) . WithLaw(c, allowed, w)) ⟶ (∀(useOf : Category → W → Prop) (cat : Category) . BoundToLaw(c, allowed, useOf, cat) ⟶ (∃(w : W) . allowed(w) ∧ ¬useOf(cat, w)) ⟶ (∃(w : W) . allowed(w) ∧ useOf(cat, w)) ∧ Faith(∀(w : W) . WithLaw(c, allowed, w) ⟶ useOf(cat, w), ∀(w : W) . allowed(w) ⟶ useOf(cat, w)))
~~~

**范围**　末两项按简式 Faith 组合，表示两域保证程度的差异。它没有证明某个具体范畴的不可分联系。

### 0384

反例　[`oneUseIsInsufficient`](../../PhilosophyLean/KantCritiques.lean#L4166)

任取范畴，能让两种情形都符合法则、都有理性规定实例，该范畴在一处有用法，却不能说这种用法随立法根据必然给出。

~~~text
∀(cat : Category) . ∃(c : 𝔹 → Account(𝟙, 𝔹, Ground)) (q : Category → 𝔹 → Prop) . (∀(w : 𝔹) . WithLaw(c, λ(x : 𝔹) . ⊤, w)) ∧ (∀(w : 𝔹) . ∃(x : Ground) . ByReason(c(w), x)) ∧ q(cat, true) ∧ ¬BoundToLaw(c, λ(x : 𝔹) . ⊤, q, cat)
~~~

**范围**　使用谓词只在一处成立。单举一次实际使用没有覆盖所有有关情形。

## 实践理性的对象是自由所能产生的效果

[第二章第 100–103 页，AA V 57–58，参第 78–79、111–112 页](<https://www.korpora.org/Kant/aa05/057.html>)

> Wirkung durch Freiheit

康德把实践理性的对象理解为对某物作为自由之可能效果的表象。他把意愿一项行动的判断同执行它所需的能力区分开来。说一项手段好，还须连同目的来判断。

### 0385

推论　[`objectFirst`](../../PhilosophyLean/KantCritiques.lean#L858)

若法则有效先要求对象被算作好，而这个好的标准依赖可缺少的欲求，则法则不能普遍有效。

~~~text
∀(A, I : 𝒰) (good : A → I → Prop) (l : Legislation(A, I)) . (∀(a : A) (i : I) . valid(l, a, i) ⟶ good(a, i)) ⟶ Material(good) ⟶ ¬Universal(valid(l))
~~~

**范围**　结论受质料性限制。它不排除法则先行规定什么是善。

### 0386

推论　[`executionDependsOnPower`](../../PhilosophyLean/KantCritiques.lean#L4191)

若有准许意愿且指向该对象的行动，那么任取能力条件，能依其执行就仍可意愿。还可选两套能力配置，一套可执行，另一套不可。

~~~text
∀(X, W : 𝒰) (aim : X → W → Prop) (permitted : X → Prop) (o : W) . MayWill(aim, permitted, o) ⟶ (∀(able : X → Prop) . CanExecute(aim, permitted, able, o) ⟶ MayWill(aim, permitted, o)) ∧ (∃(power : 𝔹 → X → Prop) . CanExecute(aim, permitted, power(true), o) ∧ ¬CanExecute(aim, permitted, power(false), o))
~~~

**范围**　执行判准含指向、许可和能力，未要求实际完成。能力的变化是另设情形。

### 0387

例证　[`differentEnds`](../../PhilosophyLean/KantCritiques.lean#L4203)

可以每个愿望都有合用的手段，每个手段也都服务于某一愿望，却没有一个手段适合全部愿望。

~~~text
∃(serves : 𝔹 → 𝔹 → Prop) . (∀(wish : 𝔹) . ∃(means : 𝔹) . serves(means, wish)) ∧ (∀(means : 𝔹) . ∃(wish : 𝔹) . serves(means, wish)) ∧ ¬(∃(means : 𝔹) . ∀(wish : 𝔹) . serves(means, wish))
~~~

**范围**　手段的“好”相对于所求目的。没有从各有用途筛出无条件的善。

## 善恶、祸福与判断的先后

[第二章第 103–108 页及第 104 页注，AA V 59–61](<https://www.korpora.org/Kant/aa05/059.html>)

> das Gute und das Wohl

康德辨明 bonum、malum 各可有两层意思。评判意志的善恶同感受境况的苦乐不必重合。注中又问，是因有所欲才称好，还是已判断为好所以意欲。

### 0388

反例　[`agreementDoesNotOrderGrounds`](../../PhilosophyLean/KantCritiques.lean#L4219)

两种依赖方向能对所有日常输入给出相同的欲求和认可记录。若初始判断为否而单改欲求为是，是否认可便不能由旧记录确定。

~~~text
(∀(b : 𝔹) . Report(true, b) = Report(false, b)) ∧ ¬Settled(λ(u, v : 𝔹) . ∀(b : 𝔹) . Report(u, b) = Report(v, b), λ(u : 𝔹) . Approves(u, false, true) = true)
~~~

**范围**　日常资料特设成两项同向。单改一项是重构安排的试验，未说康德做过这样的心理实验。

### 0389

例证　[`painAndConduct`](../../PhilosophyLean/KantCritiques.lean#L4229)

痛苦与行为合规可以同在，相同的痛苦判断不能固定合规判断，相同的合规判断也不能固定有无痛苦。

~~~text
∃(pain, conforms : 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . pain(x) ∧ conforms(x)) ∧ ¬Settled(λ(u, v : 𝔹 × 𝔹) . pain(u) ↔ pain(v), conforms) ∧ ¬Settled(λ(u, v : 𝔹 × 𝔹) . conforms(u) ↔ conforms(v), pain)
~~~

**范围**　痛苦是感受的一个例子，合规也只看是否符合要求，尚未判断行动的动机。

## 善恶概念须在道德律之后得到规定

[第二章第 109–114 页，AA V 62–65，参第 75 页](<https://www.korpora.org/Kant/aa05/062.html>)

> das Paradoxon der Methode

康德称这里有一个方法上的悖论。善恶的概念须在道德律之后并通过它来规定。若先拿对象的快感为标准，意志就要等这种感受来给法则划界。最高善仍可作为意志必须促成的对象进入。

### 0390

推论　[`priority`](../../PhilosophyLean/KantCritiques.lean#L4244)

若立法普遍有效，而一个预定的善必伴随某种愉悦，后者又可缺席，则只有形式立法，且有有效而不符合这项善标准的实例。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(good, joy : A → I → Prop) . (∀(a : A) (i : I) . good(a, i) ⟶ joy(a, i)) ⟶ (∃(a : A) (i : I) . ¬joy(a, i)) ⟶ FormAlone(determines(l)) ∧ ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ good(a, i)) ∧ (∃(a : A) (i : I) . valid(l, a, i) ∧ ¬good(a, i)))
~~~

**范围**　挑出无愉悦的一例即可。反驳针对把这种善作为一切效力的前件条件。

### 0391

例证　[`highestAfterLaw`](../../PhilosophyLean/KantCritiques.lean#L4257)

在指定结构中，纯法则只有形式规定，德性与相称幸福同时具备为实践所需且有许可实例，自然秩序本身却不保证有德便有相称幸福。

~~~text
FormAlone(determines(pureLaw)) ∧ Need(possibleOrders, Complete(distribution)) ∧ (∃(w : 𝔹) . admissible(possibleOrders, w) ∧ Complete(distribution, w)) ∧ ¬NaturalNecessity(distribution)
~~~

**范围**　这是一个相容模型。把最高善列为后续任务，并不就是让幸福回过头充当立法动机。

## 自由范畴表中的准则、法则和义务

[第二章第 114–119 页，初印第 117–118 页表，AA V 65–67](<https://www.korpora.org/Kant/aa05/066.html>)

> Freiheit

行动作为事件受自然法则约束，作为自由的作用又须按意志的规定来分类。表中量的一栏从个人准则、对一类人共同适用的规定到法则，模态栏还出现许可、义务等。康德接着把归摄个案的工作交给判断力。下例检验仅有分类时个案裁断所受的限制。

### 0392

推论　[`modesOfOneCausality`](../../PhilosophyLean/KantCritiques.lean#L4275)

若只把各样式应用于能为意志立法的根据，且有形式条件与普遍效力，则每次应用的根据都是理性规定的，不能同时列为自然前因。

~~~text
∀(A, I, X, M : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(applies : M → X → Prop) . UsesGround(c, applies) ⟶ (∀(m : M) (x : X) . applies(m, x) ⟶ ByReason(c, x)) ∧ ¬(∃(m : M) (x : X) . applies(m, x) ∧ antecedent(c, x)))
~~~

**范围**　模式域可以为空。命题只传递共同限制，未从一个概念导出全表的各个位置。

### 0393

例证　[`scopeSteps`](../../PhilosophyLean/KantCritiques.lean#L2153)

两个主体、两种条件的模型里可以有这样的两条规定。指定主体在指定条件下有某种喜好，第一条规定在此有效，却没有覆盖所有具此喜好的主体与条件组合。第二条覆盖全部具此喜好的组合，仍未覆盖一切组合。

~~~text
∃(likes, v, w : 𝔹 → 𝔹 → Prop) . likes(true, true) ∧ v(true, true) ∧ ¬Shared(likes, v) ∧ Shared(likes, w) ∧ ¬Universal(w)
~~~

**范围**　证明为第一条规定选的是换了主体仍有同好而规定失效。式子也允许主体不变而条件改变。

### 0394

推论　[`typic`](../../PhilosophyLean/KantCritiques.lean#L870)

任取一位保管者，没有一套寄存安排能同时允许所有人抵赖、让许可消除返还预期，又有人实际向这位保管者寄存。

~~~text
∀(A : 𝒰) (a : A) . ¬PassesDepositTest(a)
~~~

**范围**　调用第 352 项。此项检查的是一套制度能否成立，还须说明通过该试验为何是道德许可所必需。

### 0395

反例　[`tableLeavesVerdictOpen`](../../PhilosophyLean/KantCritiques.lean#L4287)

可以让两个行动都可能，两套法则各自都规定了某个可能行动为义务，却没有一套只看行动的判词能复现两法则的一切判断。

~~~text
∃(possible : 𝔹 → Prop) (duty : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . possible(x)) ∧ (∀(law : 𝔹) . ∃(x : 𝔹) . possible(x) ∧ duty(law, x)) ∧ ¬(∃(verdict : 𝔹 → Prop) . ∀(law, x : 𝔹) . duty(law, x) ↔ verdict(x))
~~~

**范围**　分类表中的“可能”标记没有替人选定实质法则。各法则的义务范围是构造给定的。

## 作为典型的自然法则

[纯粹实践判断力的典型论，第 119–124 页，AA V 67–70，兼读《奠基》AA IV 423](<https://www.korpora.org/Kant/aa05/069.html>)

> Typus des Sittengesetzes

道德律是自由的法则，个案却在感性世界发生。康德取自然法则的形式帮助判断，问若自己也属于按此准则普遍行事的秩序，能否以意志赞同它。康德在这里提出漠然对待别人困厄的情形，意志冲突的具体理由见《奠基》第二章第四例。

### 0396

推论　[`depositVerdict`](../../PhilosophyLean/KantCritiques.lean#L4338)

若一项准则在道德上可能就须通过前述寄存检验，则它在道德上不可能。

~~~text
∀(A : 𝒰) (a : A) (morallyPossible : Prop) . (morallyPossible ⟶ PassesDepositTest(a)) ⟶ ¬morallyPossible
~~~

**范围**　前一证明给出不能通过，另加的条件才把制度冲突接到道德裁断上。

### 0397

推论　[`universalRefusal`](../../PhilosophyLean/KantCritiques.lean#L4313)

对给定秩序，若所有成员都采取漠然对待他人急难的准则，而持此准则的成员在我有需要的每一场合都不会相助，就没有一个我有需要的场合还能指望某位成员相助。

~~~text
∀(A, W, C : 𝒰) (member, indifferent : A → W → Prop) (need : W → C → Prop) (canHelp : A → W → C → Prop) (w : W) . (∀(a : A) . member(a,w) ⟶ indifferent(a,w)) ⟶ (∀(a : A) (c : C) . member(a,w) ⟶ indifferent(a,w) ⟶ need(w,c) ⟶ ¬canHelp(a,w,c)) ⟶ ¬(∃(c : C) (a : A) . need(w,c) ∧ member(a,w) ∧ canHelp(a,w,c))
~~~

**范围**　C 是所考虑的可能场合。canHelp 记按这条准则行事时仍可能获得的援助。这里接读《奠基》第二章第四例的「一切希望」。

### 0398

推论　[`willAndHope`](../../PhilosophyLean/KantCritiques.lean#L4325)

若在我所属的各个秩序中，我都可能陷于急难，而意愿这样的秩序须在有需时仍保留获援的可能，持漠然准则的成员又一概不会相助，就没有我身处其中、所有成员都如此行事而我又能意愿的秩序。

~~~text
∀(A, W, C : 𝒰) (member, indifferent, accept : A → W → Prop) (need : W → C → Prop) (canHelp : A → W → C → Prop) (self : A) . (∀(w : W) . member(self,w) ⟶ (∃(c : C) . need(w,c))) ⟶ (∀(w : W) . member(self,w) ⟶ accept(self,w) ⟶ (∃(c : C) . need(w,c)) ⟶ (∃(c : C) (a : A) . need(w,c) ∧ member(a,w) ∧ canHelp(a,w,c))) ⟶ (∀(w : W) (a : A) (c : C) . member(a,w) ⟶ indifferent(a,w) ⟶ need(w,c) ⟶ ¬canHelp(a,w,c)) ⟶ ¬Pass(member,indifferent,accept,self)
~~~

**范围**　Pass 记录我身在其中、准则普遍实行、我能意愿三个条件。保留获援的希望是这次依《奠基》补明的实践前提。结论所排除的是这样的意愿。

## 行动的合规性和动机

[典型论结尾及第三章第 124–134、144 页，AA V 70–75、80](<https://www.korpora.org/Kant/aa05/071.html>)

> Das Wesentliche alles sittlichen Werths

康德从行动的合规性转向意志的主观规定根据，继而考察法则本身对感性受影响者产生的作用。先在的快感若决定选择，规定意志的根据便随之改变。

### 0399

反例　[`mereResults`](../../PhilosophyLean/KantCritiques.lean#L4345)

任何对合规性相同的行为总给同一判断的检验，都不能在这个行为域里准确判定道德价值。

~~~text
∀(test : Deed → Prop) . (∀(x, y : Deed) . conforms(x) = conforms(y) ⟶ (test(x) ↔ test(y))) ⟶ ¬(∀(x : Deed) . test(x) ↔ Worth(x))
~~~

**范围**　记录中还允许同样合规而动机不同。形式前提只谈合规性，名称里的“结果”没有另行记录自然后果。

### 0400

推论　[`respect`](../../PhilosophyLean/KantCritiques.lean#L888)

若法则普遍有效，行动动机恰是法则的规定根据，行为合规，且仅凭形式规定就会有相应感受，则该行动有道德价值、确有这种感受且不以幸福为动机。

~~~text
∀(A, I : 𝒰) (x : Deed) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ motive(x) = determines(l) ⟶ conforms(x) ⟶ (∀(felt : Prop) . (FormAlone(motive(x)) ⟶ felt) ⟶ Worth(x) ∧ felt ∧ ¬HappinessMotive(x))
~~~

**范围**　从形式到敬重之感由单列前提承担，证明没有从合规本身读出敬重。

### 0401

概念与条件　[`letterAndSpirit`](../../PhilosophyLean/KantCritiques.lean#L4361)

一行为已合规时，有道德价值当且仅当没有质料作为其动机。

~~~text
∀(x : Deed) . conforms(x) ⟶ (Worth(x) ↔ ¬motive(x, matter))
~~~

**范围**　行为结构保证有动机，且只分形式和质料。对多种动机共同作用的心理学解释尚未提供。

## 自爱的限度和自负受挫

[第三章第 129–134、139–140 页，AA V 73–75、78–79](<https://www.korpora.org/Kant/aa05/075.html>)

> das Hinderniß der reinen praktischen Vernunft

康德容许同法则一致的自爱，把自负的要求另行处理。他又说去掉对纯粹实践理性的阻碍可从积极方面看。要说这样就增进了行动的可能，得看阻碍原先挡住了什么。

### 0402

推论　[`limitsOfSelfLove`](../../PhilosophyLean/KantCritiques.lean#L4384)

若有许可的欲求，也有不许可的欲求，且法则普遍有效，那么限制后的欲求有实例，原欲求又有未保留者，质料不为立法根据。

~~~text
∀(A, I, X : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(desires, allowed : X → Prop) . (∃(x : X) . desires(x) ∧ allowed(x)) ⟶ (∃(x : X) . desires(x) ∧ ¬allowed(x)) ⟶ (∃(x : X) . Limited(desires, allowed, x)) ∧ (∃(y : X) . desires(y) ∧ ¬Limited(desires, allowed, y)) ∧ ¬determines(l, matter))
~~~

**范围**　“限制后”只是取欲求同许可两域的交集。哪些欲求被保留，两条存在前提先给了例子。

### 0403

推论　[`removal`](../../PhilosophyLean/KantCritiques.lean#L4401)

若新阻碍都是旧阻碍，旧阻碍逐例可判，则先前有理由且无阻碍的项仍畅通。新增畅通项存在，恰好当有一项本有理由且原受阻、现已不受阻。

~~~text
∀(X : 𝒰) (reason, before, after : X → Prop) . (∀(x : X) . after(x) ⟶ before(x)) ⟶ (∀(x : X) . before(x) ∨ ¬before(x)) ⟶ (∀(x : X) . Unblocked(reason, before, x) ⟶ Unblocked(reason, after, x)) ∧ ((∃(x : X) . Unblocked(reason, after, x) ∧ ¬Unblocked(reason, before, x)) ↔ (∃(x : X) . reason(x) ∧ before(x) ∧ ¬after(x)))
~~~

**范围**　积极根据在比较中固定。判定旧阻碍用来从先前不畅通恢复出原来确有阻碍。

### 0404

反例　[`removalWithoutPositiveGround`](../../PhilosophyLean/KantCritiques.lean#L4413)

即使确有积极理由、阻碍只减不增且确实去掉了一处，仍可没有任何新增的有理由而畅通的项。

~~~text
∃(reason, before, after : 𝔹 → Prop) . (∃(x : 𝔹) . reason(x)) ∧ (∀(x : 𝔹) . after(x) ⟶ before(x)) ∧ (∃(x : 𝔹) . before(x) ∧ ¬after(x)) ∧ ¬(∃(x : 𝔹) . Unblocked(reason, after, x) ∧ ¬Unblocked(reason, before, x))
~~~

**范围**　让理由与被移除的障碍落在不同对象上即可。两处存在量词不能预先合并。

## 敬重、官位与才干

[第三章第 134–144 页，AA V 75–80](<https://www.korpora.org/Kant/aa05/077.html>)

> große Talente

外在身份能引起礼节，才干能引起赞叹。康德把对正直者的敬重追到榜样所显示的法则。谈到才干，他还考察成就中可归于本人努力的部分。敬重作为感觉又以主体能受感性影响为条件。

### 0405

推论　[`respectInFiniteSubject`](../../PhilosophyLean/KantCritiques.lean#L4435)

在动机同普遍有效的立法根据一致且行为合规时，若受感性影响加形式规定便有此感受，有感受又要求受影响，并规定先在诱因即属质料，则有道德价值，感受与受影响等价，且没有这种先在诱因。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(x : Deed) . motive(x) = determines(l) ⟶ conforms(x) ⟶ (∀(affected, feels, prior : Prop) . (affected ⟶ FormAlone(motive(x)) ⟶ feels) ⟶ (feels ⟶ affected) ⟶ (prior ⟶ motive(x, matter)) ⟶ Worth(x) ∧ (feels ↔ affected) ∧ ¬prior))
~~~

**范围**　等价受特定行为与感受条件限制。不能据此把人受到的每一感性刺激都叫敬重。

### 0406

反例　[`talentAndEffort`](../../PhilosophyLean/KantCritiques.lean#L4450)

若以才干和努力的自然数之和记成就，就没有只看成就而总能还原努力的估算函数。

~~~text
¬(∃(estimate : ℕ → ℕ) . ∀(x : ℕ × ℕ) . π₂(x) = estimate(π₁(x) + π₂(x)))
~~~

**范围**　一份才干零份努力同相反配比总数相同。可加计量是人为试验，原文只说对功绩的归属带有推测。

## 实践的爱与趋近法则的心意

[第三章第 145–151 页，含第 147–148 页注，AA V 81–84](<https://www.korpora.org/Kant/aa05/082.html>)

> Gesetz der Heiligkeit

「爱」若指依倾向而有的感受，便无法听命而生。康德因此转而说明实践的爱以及努力趋近法则所要求的心意，同时保留有限意志同神圣意志的差别。

### 0407

推论　[`practicalLove`](../../PhilosophyLean/KantCritiques.lean#L4466)

若凡可直接命令的事都在听命即可做到的范围内，倾向之爱不在这一范围内，而为养成乐意尽责的心意而努力是受命之事，则倾向之爱不可直接命令，这种努力听命可以做到，且它有别于倾向之爱。

~~~text
∀(X : 𝒰) (command, can : X → Prop) (love, strive : X) . (∀(x : X) . command(x) ⟶ can(x)) ⟶ ¬can(love) ⟶ command(strive) ⟶ ¬command(love) ∧ can(strive) ∧ strive ≠ love
~~~

**范围**　can 在三个位置都限为听命即可做到。「命令人努力」是另给的前提。对人自发发生倾向之爱也有可能。乐意尽责的心意本身为何不能径命，康德在 AA V 83.14–22 另有一段推论。

### 0408

推论　[`striving`](../../PhilosophyLean/KantCritiques.lean#L4476)

若每个存续阶段都有诱惑，神圣排除诱惑，而起初存续且凡存续未达神圣就进入下一阶段，则每个有限阶段都存续而未达神圣。

~~~text
∀(W : 𝒰) (live, tempted, holy : W → ℕ → Prop) . (∀(w : W) (n : ℕ) . live(w, n) ⟶ tempted(w, n)) ⟶ (∀(w : W) (n : ℕ) . holy(w, n) ⟶ ¬tempted(w, n)) ⟶ (∀(w : W) . live(w, 0) ⟶ (∀(n : ℕ) . live(w, n) ⟶ ¬holy(w, n) ⟶ live(w, n + 1)) ⟶ (∀(n : ℕ) . live(w, n) ∧ ¬holy(w, n)))
~~~

**范围**　按自然数归纳，继续存在的根据由递进条件给出。诱惑未消失也不等于已经违犯。

## 榜样、人格和作为自身目的的人

[第三章第 151–156 页，AA V 84–87](<https://www.korpora.org/Kant/aa05/087.html>)

> Zweck an sich selbst

榜样能显示行动做得到，却未让旁观者直接看透动机。康德把敬重归到义务，追问义务的来源，转到人格及理性者何以能共同立法。对待人的准则须能和这种地位相容。

### 0409

例证　[`exampleAndMotive`](../../PhilosophyLean/KantCritiques.lean#L4457)

确有合规行动。但只要求两行为合规状况相同，不能保证它们的道德价值一致。

~~~text
(∃(x : Deed) . conforms(x)) ∧ ¬Settled(λ(x, y : Deed) . conforms(x) = conforms(y), Worth)
~~~

**范围**　同一外观可配不同动机。这项存在见证没有断言现实榜样已出于纯粹动机。

### 0410

推论　[`endsInThemselves`](../../PhilosophyLean/KantCritiques.lean#L4493)

若谁获准作一事都要与所有受其影响者可能共同立法相容，有一受影响者不能给这行动立法，则这人自己和任一行动者都不获准这样做。

~~~text
∀(A, X : 𝒰) (patient : X → A → Prop) (couldLegislate, permitted : A → X → Prop) . (∀(agent : A) (x : X) . permitted(agent, x) ⟶ Compatibility(patient, couldLegislate, x)) ⟶ (∀(a : A) (x : X) . patient(x, a) ⟶ ¬couldLegislate(a, x) ⟶ ¬permitted(a, x) ∧ (∀(agent : A) . ¬permitted(agent, x)))
~~~

**范围**　能为之立法是表示相容的判准，未化为实际上说过“同意”。兼顾自己的条款也由无例外的量词得到。

### 0411

反例　[`ownAssentInsufficient`](../../PhilosophyLean/KantCritiques.lean#L4502)

两个人都受同一行动影响，其中一人可以为它立法，仍不能保证与所有受影响者的共同立法相容。

~~~text
∃(patient : 𝟙 → 𝔹 → Prop) (couldLegislate : 𝔹 → 𝟙 → Prop) . (∀(a : 𝔹) . patient(⋆, a)) ∧ couldLegislate(true, ⋆) ∧ ¬Compatibility(patient, couldLegislate, ⋆)
~~~

**范围**　从本人一侧得到肯定，尚未检查另一人的地位。行动域只需一项。

## 正直者在不幸中的安慰

[第三章第 156–159 页，AA V 87–89](<https://www.korpora.org/Kant/aa05/088.html>)

> Dieser Trost ist nicht Glückseligkeit

不肯违背义务反而招致不幸，正直者还可以从自己仍保有尊严得到安慰。把这份安慰算作当初行动所要换取的幸福，就改变了规定意志的根据。

### 0412

例证　[`accompanyingPleasure`](../../PhilosophyLean/KantCritiques.lean#L4369)

两种行动都合规也都伴随愉快，一种有道德价值且没有质料动机，另一种以质料为动机而无此价值。

~~~text
∃(x, y : Deed) (pleasant : Deed → Prop) . pleasant(x) ∧ pleasant(y) ∧ conforms(x) ∧ conforms(y) ∧ Worth(x) ∧ ¬motive(x, matter) ∧ motive(y, matter) ∧ ¬Worth(y)
~~~

**范围**　把愉快记为另一个伴随谓词。例子未将康德所说的消极安宁直接定义成快乐。

## 分析论的次序与幸福论的分界

[批判性阐明第 162–168 页，AA V 89–94](<https://www.korpora.org/Kant/aa05/093.html>)

> die Achtung für seine eigene Person

理论认识从感性走向概念，实践分析从法则走向对象和主观规定。康德用诚实同利益相冲突的判断说明排除利益立法之后，在别的场合利益仍可受理性考虑，有时幸福的条件还间接关系到履行义务。

### 0413

推论　[`practicalSyllogism`](../../PhilosophyLean/KantCritiques.lean#L4518)

若法则普遍有效，合规且以法则的规定根据为动机的行为就有道德价值。也能举出合规而动机不同、无这种价值的行为。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(x : Deed) . conforms(x) ⟶ motive(x) = determines(l) ⟶ Worth(x)) ∧ (∃(x : Deed) . conforms(x) ∧ ¬Worth(x) ∧ motive(x) ≠ determines(l))
~~~

**范围**　把主观意志规定单列入小前提的使用条件。没有从行为落在规则之下直接推出动机。

### 0414

例证　[`advantageSeparated`](../../PhilosophyLean/KantCritiques.lean#L4531)

两个处境中都可分别有合义务和有利益的选择。一个处境中找不到兼具者，另一个却有。

~~~text
∃(duty, gain : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(x : 𝔹) . duty(i, x)) ∧ (∀(i : 𝔹) . ∃(x : 𝔹) . gain(i, x)) ∧ ¬(∃(x : 𝔹) . Limited(gain(false), duty(false), x)) ∧ (∃(x : 𝔹) . Limited(gain(true), duty(true), x))
~~~

**范围**　以交集表示利益合乎义务。分界并不要求所有处境都发生冲突。

### 0415

推论　[`indirectRequirement`](../../PhilosophyLean/KantCritiques.lean#L4540)

若实践许可情形都要求某义务，而该义务总离不开一种手段，就也要求这手段且容许两者同有。若思辨上另容许有手段而无该义务的一例，二者就不在思辨域内等价。

~~~text
∀(W : 𝒰) (p : Project(W)) (duty, means : W → Prop) . Need(p, duty) ⟶ (∀(w : W) . duty(w) ⟶ means(w)) ⟶ (∃(w : W) . speculative(p, w) ∧ means(w) ∧ ¬duty(w)) ⟶ Need(p, means) ∧ (∃(w : W) . speculative(p, w) ∧ duty(w) ∧ means(w)) ∧ ¬(∀(w : W) . speculative(p, w) ⟶ (means(w) ↔ duty(w)))
~~~

**范围**　由义务到必需手段只走一个方向。此处没有规定所有幸福追求都是这种手段。

### 0416

反例　[`psychologyLimit`](../../PhilosophyLean/KantCritiques.lean#L4554)

在前述两个意志解释里，凡只随自然前因记录而变的资料，都不足以判定自由。

~~~text
∀(D : 𝒰) (record : 𝔹 → D) . (∀(u, v : 𝔹) . (∀(x : Ground) . antecedent(casesOfWill(u, ⊥), x) ↔ antecedent(casesOfWill(v, ⊥), x)) ⟶ record(u) = record(v)) ⟶ ¬(∃(detect : D → Prop) . ∀(b : 𝔹) . detect(record(b)) ↔ Free(casesOfWill(b, ⊥)))
~~~

**范围**　前因相同，立法依据是否属现象却不同。心理学记录在模型中被限于这种信息，不能据此评断一切内在经验。

## 既成的盗窃和“本来能够不做”

[批判性阐明第 169–175 页，AA V 94–98](<https://www.korpora.org/Kant/aa05/095.html>)

> einen Diebstahl verübt

盗窃作为时间中的事件按自然因果关系取决于过去，归责却以行为者能够不盗为条件。康德在此尤其反对仅因原因在主体内部便称之为自由。

### 0417

推论　[`theft`](../../PhilosophyLean/KantCritiques.lean#L2578)

给定一次盗窃，若有一条可选的始终合义务的历程且该时的义务排除盗窃，就有不盗的选项。若初态决定逐步后继、当时状态决定行动，限制到同一初态后便没有这样的选项。

~~~text
∀(X, S : 𝒰) (hist : X → ℕ → 𝔹) (state : X → ℕ → S) (can : X → Prop) (duty : X → ℕ → Prop) (i : ℕ) (x : X) . hist(x, i) = true ⟶ (∃(y : X) . can(y) ∧ (∀(j : ℕ) . duty(y, j))) ⟶ (∀(y : X) . duty(y, i) ⟶ hist(y, i) = false) ⟶ (∀(u, v : X) (n : ℕ) . state(u, n) = state(v, n) ⟶ state(u, n + 1) = state(v, n + 1)) ⟶ (∀(u, v : X) . state(u, i) = state(v, i) ⟶ hist(u, i) = hist(v, i)) ⟶ Omissible(hist, can, i) ∧ ¬Omissible(hist, λ(y : X) . can(y) ∧ state(x, 0) = state(y, 0), i)
~~~

**范围**　不盗的见证是前提提供的另一条合规律历程。自然决定性所排除的可能只限于固定了经验初态之后。

### 0418

反例　[`differentCharacters`](../../PhilosophyLean/KantCritiques.lean#L2084)

两种性格都可算作可选，整个行为历程也不同，仍能都在首步做了同一件事，因而首步不可免。

~~~text
∃(h : 𝔹 → ℕ → 𝔹) (a : 𝔹 → Prop) . a(true) ∧ a(false) ∧ h(true) ≠ h(false) ∧ h(true, 0) = true ∧ ¬Omissible(h, a, 0)
~~~

**范围**　允许不同性格还没保证在所追问的那个行为上有差异。

## 往事的追悔与性格的可预见性

[批判性阐明第 175–179 页，AA V 98–100](<https://www.korpora.org/Kant/aa05/098.html>)

> eine längst begangene That

很久以前的行为每逢忆起仍能引起追悔，幼年即显出的性格有时使后来行动十分可预料。康德在两例中都把行动归给主体。以下分别记录回顾的时间、行动时的状态和行动的归属。

### 0419

推论　[`laterCensure`](../../PhilosophyLean/KantCritiques.lean#L2101)

若行为在第一次回顾前或当时已发生，且第二次回顾不更早，模型对同一人在这两次能否受责的判断相同。

~~~text
∀(A, X : 𝒰) (history : X → ℕ → 𝔹) (adopted : A → X → Prop) (sane, forbidden : ℕ → Prop) (a : A) (i, j, k : ℕ) . i ≤ j ⟶ j ≤ k ⟶ (Censure(history, adopted, sane, forbidden, a, i, j) ↔ Censure(history, adopted, sane, forbidden, a, i, k))
~~~

**范围**　责任依据只取当时清醒、行为被禁及行为史为此人所采纳，回顾时刻只管事件是否已经发生。并未预测追悔情感恒定。

### 0420

反例　[`authorshipGap`](../../PhilosophyLean/KantCritiques.lean#L2108)

即使行动史每一步都同前一步相同，固定清醒和禁止条件，改变谁承当这段历史就能改变同一人所受的责断。

~~~text
∃(h : 𝟙 → ℕ → 𝔹) (owner, other : 𝔹 → 𝟙 → Prop) . (∀(i : ℕ) . h(⋆, i) = h(⋆, i + 1)) ∧ Censure(h, owner, λ(x : ℕ) . ⊤, λ(x : ℕ) . ⊤, true, 0, 0) ∧ ¬Censure(h, other, λ(x : ℕ) . ⊤, λ(x : ℕ) . ⊤, true, 0, 0)
~~~

**范围**　特意只变归属关系。看行为的齐一程度不足以代替对人格归属的说明。

## 创始者和起始状态

[批判性阐明第 179–189 页，AA V 100–105](<https://www.korpora.org/Kant/aa05/102.html>)

> ein Schöpfer von Erscheinungen

康德考虑若连主体在时间中的一切规定都直接归于创始者，自由还能否保留。区分作为现象的时间规定和作为自在者对创始者的依赖，才可进一步追问后一依赖决定哪些内容。

### 0421

推论　[`makerFixes`](../../PhilosophyLean/KantCritiques.lean#L2519)

若同来源必同初态，同态必同后继，所取阶段同态必同一行动，且该行动确实发生，则相同来源的其他情形都不能免去这次行动。

~~~text
∀(X, W, S : 𝒰) (origin : W → X) (state : W → ℕ → S) (act : W → 𝔹) (n : ℕ) (w : W) . act(w) = true ⟶ (∀(u, v : W) . origin(u) = origin(v) ⟶ state(u, 0) = state(v, 0)) ⟶ (∀(u, v : W) (i : ℕ) . state(u, i) = state(v, i) ⟶ state(u, i + 1) = state(v, i + 1)) ⟶ (∀(u, v : W) . state(u, n) = state(v, n) ⟶ act(u) = act(v)) ⟶ ¬CanRefuse(λ(v : W) . origin(w) = origin(v), λ(v : W) . act(v) = true)
~~~

**范围**　由来源到初态是单列的强条件。只谈在此条件下的历程，并未把来源关系解释为经验时间中的第一件事。

### 0422

反例　[`creatorLimit`](../../PhilosophyLean/KantCritiques.lean#L2534)

两个历程可来源相同、各自状态决定后继，而一边每一步都行动，另一边每一步都能见到该行动没有发生。相同来源这时不保证同初态。

~~~text
∃(origin : 𝔹 → 𝟙) (state : 𝔹 → ℕ → 𝔹) . (∀(u, v : 𝔹) . origin(u) = origin(v)) ∧ (∀(u, v : 𝔹) (i : ℕ) . state(u, i) = state(v, i) ⟶ state(u, i + 1) = state(v, i + 1)) ∧ (∀(i : ℕ) . state(true, i) = true ∧ Omissible(state, λ(v : 𝔹) . origin(true) = origin(v), i)) ∧ ¬(∀(u, v : 𝔹) . origin(u) = origin(v) ⟶ state(u, 0) = state(v, 0))
~~~

**范围**　两初态不同，故并不违背逐步决定性。模型展示初态联结的作用，未证明一种实在的创造机制。

## 同类条件与继续回溯

[批判性阐明第 186–189 页，辩证论第一章第 192–193 页，AA V 103–107](<https://www.korpora.org/Kant/aa05/105.html>)

> das Unbedingte und Intelligibele

按现象的因果秩序向后追问，每次所得条件仍是现象。康德又为不同于这类条件的理知根据留下位置。只规定同类、规定每项仍有条件，两项约束的后果需要逐一看。

### 0423

反例　[`homogeneousAlone`](../../PhilosophyLean/KantCritiques.lean#L8084)

可以从一个时空项确实走出一步，所有回溯都留在时空域，而该起点的每个直接前项都再无前项，因而一步就达到无条件项。

~~~text
∃(spaceTime : 𝔹 → Prop) (back : 𝔹 → 𝔹 → Prop) . spaceTime(false) ∧ (∃(y : 𝔹) . back(false, y)) ∧ (∀(x, y : 𝔹) . spaceTime(x) ⟶ back(x, y) ⟶ spaceTime(y)) ∧ (∀(y : 𝔹) . back(false, y) ⟶ Unconditioned(back, y)) ∧ (∃(y : 𝔹) . Steps(back, false, 1, y) ∧ Unconditioned(back, y))
~~~

**范围**　无条件只读为在这关系下无后续根据。域封闭没要求每项仍有所依。

### 0424

推论　[`continuedDependence`](../../PhilosophyLean/KantCritiques.lean#L8098)

若起点在域内，回溯保留域，且每个域内项都还有条件，则能回溯两步，直接前项不全是无条件者，任意有限步都到不了无条件者。

~~~text
∀(X : 𝒰) (s : X → Prop) (b : X → X → Prop) (x : X) . s(x) ⟶ (∀(a, c : X) . s(a) ⟶ b(a, c) ⟶ s(c)) ⟶ (∀(a : X) . s(a) ⟶ (∃(c : X) . b(a, c))) ⟶ (∃(y, z : X) . b(x, y) ∧ b(y, z) ∧ s(z)) ∧ ¬(∀(y : X) . b(x, y) ⟶ Unconditioned(b, y)) ∧ ¬(∃(n : ℕ) (y : X) . Steps(b, x, n, y) ∧ Unconditioned(b, y))
~~~

**范围**　每项仍有所依是排除终点的关键。未要求链上各点不同。

### 0425

推论　[`seriesOfAppearances`](../../PhilosophyLean/KantCritiques.lean#L5681)

若从现象起步，所追溯的条件都属现象且现象皆有条件，那么对任一有限长度都能到达仍有条件的现象，没有有限链到达无条件者。

~~~text
∀(X : 𝒰) (visible : X → Prop) (back : X → X → Prop) (start : X) . visible(start) ⟶ (∀(x, y : X) . visible(x) ⟶ back(x, y) ⟶ visible(y)) ⟶ (∀(x : X) . visible(x) ⟶ (∃(y : X) . back(x, y))) ⟶ (∀(n : ℕ) . ∃(y : X) . Steps(back, start, n, y) ∧ visible(y) ∧ ¬Unconditioned(back, y)) ∧ ¬(∃(n : ℕ) (y : X) . Steps(back, start, n, y) ∧ Unconditioned(back, y))
~~~

**范围**　比只排除终点多给任意步数的存在见证，未对序列之外的可能根据作否定。

### 0426

例证　[`closureWithoutLast`](../../PhilosophyLean/KantCritiques.lean#L5702)

在自然数后继关系里，凡含零并对后继封闭的范围都含全部自然数，且越过任意给定上界。其中没有无条件的末项。

~~~text
(∀(domain : ℕ → Prop) . domain(0) ⟶ (∀(n : ℕ) . domain(n) ⟶ domain(n + 1)) ⟶ (∀(n : ℕ) . domain(n)) ∧ (∀(bound : ℕ) . ∃(n : ℕ) . domain(n) ∧ bound < n)) ∧ ¬(∃(n : ℕ) . Unconditioned(λ(i, j : ℕ) . j = i + 1, n))
~~~

**范围**　用一个可完整规定的域演示，规则上封闭和有末项并不相随。这个数学模型没有把经验系列作为自在整体给出。

## 最高善通过其中所含的道德律规定意志

[辩证论第一章第 194、196–197 页，参第 60–61、112–114 页，AA V 108–110](<https://www.korpora.org/Kant/aa05/109.html>)

> das moralische Gesetz als oberste Bedingung

若先提出一个善的对象、再从中导出根本法则，康德认为会落回他律。若最高善的概念已含道德律为首要条件，意志可以通过它所含的法则受规定。这里追问表象中究竟哪项在起作用。

### 0427

推论　[`lawWithin`](../../PhilosophyLean/KantCritiques.lean#L5725)

若形式条件和普遍效力成立，则内容含有立法根据恰好当其中有理性规定的实例。只取其中质料部分就不含该根据。若把所有这类理性规定都收入内容，必含立法根据。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(content : X → Prop) . (Carries(c, content) ↔ (∃(x : X) . content(x) ∧ ByReason(c, x))) ∧ ¬Carries(c, OnlyMatter(c, content)) ∧ ((∀(x : X) . ByReason(c, x) ⟶ content(x)) ⟶ Carries(c, content)))
~~~

**范围**　“含有”按存在一项解释。最后一步还须确有立法根据，立法结构提供这个见证。

### 0428

例证　[`retainedObject`](../../PhilosophyLean/KantCritiques.lean#L5739)

一个表象可在法则普遍有效时含立法根据，也确有质料项，质料部分却不含立法根据，因此表象中的项不全立法。

~~~text
∃(c : Account(𝟙, 𝔹, Ground)) (content : Ground → Prop) . Universal(valid(rule(c))) ∧ Carries(c, content) ∧ (∃(x : Ground) . OnlyMatter(c, content, x)) ∧ ¬Carries(c, OnlyMatter(c, content)) ∧ ¬(∀(x : Ground) . content(x) ⟶ legislates(c, x))
~~~

**范围**　对象性内容可以保留。给内容中每项都装上立法资格才会与例中情形相冲突。

### 0429

推论　[`noPriorGood`](../../PhilosophyLean/KantCritiques.lean#L5752)

若法则普遍有效，某种善又离不开一项会缺少的愉悦，则不论再加什么条件，都不能要求每个有效场合兼具这项善和新增条件。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(good, joy : A → I → Prop) . (∀(a : A) (i : I) . good(a, i) ⟶ joy(a, i)) ⟶ (∃(a : A) (i : I) . ¬joy(a, i)) ⟶ (∀(further : A → I → Prop) . ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ good(a, i) ∧ further(a, i))))
~~~

**范围**　在原有条件上加合取无法消掉原反例。此处未排除按法则重新确定善的含义。

## 至上与完满两层意思

[辩证论第二章第 198–199 页，AA V 110–111](<https://www.korpora.org/Kant/aa05/110.html>)

> das Oberste

“最高”可以指不再从属于另一条件，也可以指不再是同类较大整体的一部分。德性作为至上条件居于首位。对于还需要幸福的有限理性者，完满的善也须包括与德性相称的幸福。

### 0430

概念与条件　[`supremeAndWhole`](../../PhilosophyLean/KantCritiques.lean#L5774)

在德性与幸福两项中，只有德性无更高条件。单有德性符合依赖要求，却还没有成为该域中不可扩充的整体。

~~~text
(∀(x : Part) . Supreme(x) ↔ x = virtue) ∧ AdmissibleParts(λ(x : Part) . x = virtue) ∧ ¬Consummate(AdmissibleParts, λ(x : Part) . x = virtue)
~~~

**范围**　依赖表先规定幸福以德性为条件，反向不成立。这里准许把二者合起来，实际世界能否实现仍待论证。

### 0431

推论　[`wholeCriterion`](../../PhilosophyLean/KantCritiques.lean#L5788)

若候选域中确有一个同时含德性和幸福的组合，则一个组合是此域的完满整体，恰好当它属于候选域并兼具两项。

~~~text
∀(kind : (Part → Prop) → Prop) . (∃(y : Part → Prop) . kind(y) ∧ y(virtue) ∧ y(happiness)) ⟶ (∀(x : Part → Prop) . Consummate(kind, x) ↔ kind(x) ∧ x(virtue) ∧ x(happiness))
~~~

**范围**　总共只设这两个部分。必要方向要用到同时含两项的组合确实获准。

### 0432

反例　[`restrictedWhole`](../../PhilosophyLean/KantCritiques.lean#L5804)

可以所有获准组合都满足原有依赖要求，单有德性却已是完满整体，且没有一个获准组合兼有两项。

~~~text
∃(kind : (Part → Prop) → Prop) . (∀(x : Part → Prop) . kind(x) ⟶ AdmissibleParts(x)) ∧ Consummate(kind, λ(x : Part) . x = virtue) ∧ ¬(∃(x : Part → Prop) . kind(x) ∧ x(virtue) ∧ x(happiness))
~~~

**范围**　收紧同类候选的范围即可。说明“完满”相对于什么范围，不能省略。

### 0433

例证　[`impartialityAndProportion`](../../PhilosophyLean/KantCritiques.lean#L5819)

给定两份不同的正份额，可以两种分配都使人人有份、出现的份额也完全一样，其中仅一种按人符合各自应得。

~~~text
∀(D : 𝒰) (positive : D → Prop) (low, high : D) . positive(low) ⟶ positive(high) ⟶ low ≠ high ⟶ (∃(due, grant, swap : 𝔹 → D) . (∀(x : 𝔹) . positive(grant(x)) ∧ positive(swap(x))) ∧ (∀(share : D) . (∃(a : 𝔹) . grant(a) = share) ↔ (∃(b : 𝔹) . swap(b) = share)) ∧ Fitting(due, grant) ∧ ¬Fitting(due, swap))
~~~

**范围**　交换两人的份额。应得由另一张表先给，证明未给德性定量，也没有把份额集合相等误读成每人的配称。

## 德性与幸福在最高善中的联结

[辩证论第二章第 199–206 页，AA V 111–114](<https://www.korpora.org/Kant/aa05/111.html>)

> Grund und Folge

康德把伊壁鸠鲁派与斯多亚派都列在分析地联结德福的尝试之下，继而转到综合联结中的因果方向和中介。这份分类呈现的是他展开辩证论的步骤。

### 0434

例证　[`samePartsDifferentOrder`](../../PhilosophyLean/KantCritiques.lean#L5853)

两套依赖关系都提到德性和幸福，一套只有德性不再从属，另一套只有幸福不再从属，故两套关系不同。

~~~text
∃(r, s : Part → Part → Prop) . (∀(x : Part) . AppearsIn(r, x) ∧ AppearsIn(s, x)) ∧ (∀(x : Part) . Unconditioned(r, x) ↔ x = virtue) ∧ (∀(x : Part) . Unconditioned(s, x) ↔ x = happiness) ∧ ¬(∀(x, y : Part) . r(x, y) ↔ s(x, y))
~~~

**范围**　只取两项并交换从属次序。两派是否各把一项分析地归入另一项还须读各派文本。

### 0435

推论　[`differentPrinciples`](../../PhilosophyLean/KantCritiques.lean#L5878)

若道德法则普遍有效，审慎原则依赖可缺席的欲求，两者便不处处一致，而且有一情形法则有效而该审慎条件不成立。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(prudence : A → I → Prop) . Material(prudence) ⟶ ¬Coincide(valid(l), prudence) ∧ (∃(x : A) (i : I) . valid(l, x, i) ∧ ¬prudence(x, i)))
~~~

**范围**　只用效力逐项相同作为原则同一的必要条件。见证来自欲求缺席，未说每一次审慎行为都违背义务。

### 0436

推论　[`remainingBranch`](../../PhilosophyLean/KantCritiques.lean#L5894)

设立法原则对每一主体在所有条件下都有效。审慎原则的适用以某种欲求为条件，而有主体在某些条件下并无这种欲求。再设自然秩序不保证有德者必得相称的幸福。则所列四路的析取成立，恰好当经中介的联结成立。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(prudence : A → I → Prop) . Material(prudence) ⟶ (∀(o : Order(W)) . ¬NaturalNecessity(o) ⟶ (∀(mediated : Prop) . Alternatives(l, prudence, o, mediated) ↔ mediated)))
~~~

**范围**　排去原则同一、以求福作德性动机及纯自然必然三项。仍须证明分类穷尽及至少一路成立，中介在这里也没有命名。

## 自然条件与幸福的配称

[辩证论第二章 I，第 204–205、225 页，AA V 113–114、124–125](<https://www.korpora.org/Kant/aa05/113.html>)

> Verknüpfung der Glückseligkeit mit der Tugend

能依自然规律产生某种后果，要看对自然原因的知识和运用能力。这种联系未按各人的道德意向规定幸福。模型固定分配所能据以判断的资料，检验它们能否分清各人所配得的。

### 0437

概念与条件　[`exactFromData`](../../PhilosophyLean/KantCritiques.lean#L5911)

存在一个只随资料而定且人人领得恰当的结果，等价于资料相同者本就应得相同。

~~~text
∀(X, D, S : 𝒰) (data : X → S) (due : X → D) . (∃(outcome : X → D) . FromData(data, outcome) ∧ Fitting(due, outcome)) ↔ FromData(data, due)
~~~

**范围**　“随资料而定”只指同输入同输出。逆向可直接令所得等于所应得，未造出实际分配机制。

### 0438

推论　[`noNaturalGuarantee`](../../PhilosophyLean/KantCritiques.lean#L5919)

若结果只随现有资料而定，给出两例资料相同而应得不同，就能排除处处精确配称。

~~~text
∀(X, D, S : 𝒰) (data : X → S) (due, outcome : X → D) . FromData(data, outcome) ⟶ (∀(x, y : X) . data(x) = data(y) ⟶ due(x) ≠ due(y) ⟶ ¬Fitting(due, outcome))
~~~

**范围**　两例差异须另证。换一套能见到更多差别的资料后，结论未必沿用。

### 0439

反例　[`outwardDeeds`](../../PhilosophyLean/KantCritiques.lean#L5927)

只记录行动合规与否，无法写出对每个行为都准确报告道德价值的判词。

~~~text
¬(∃(report : Deed → Prop) . FromData(conforms, report) ∧ (∀(x : Deed) . report(x) ↔ Worth(x)))
~~~

**范围**　同样的合规表现允许有不同动机。这只排除一种输入，不能由此推尽自然的一切可能根据。

## 促成最高善和取得最高善

[第 205–207、214–215 页，AA V 114–115、119，参第 75、166–167 页](<https://www.korpora.org/Kant/aa05/114.html>)

> Beförderung des höchsten Guts

康德把促成最高善称作道德律规定的任务，又考察最高善本身若不可能对道德律有何后果。论证经过的两处可能性，一处涉及尽力促成，一处涉及整个对象。

### 0440

反例　[`contributionAndResult`](../../PhilosophyLean/KantCritiques.lean#L5939)

可令一切实践许可情形都具备能力并有所贡献，思辨上仍容许能做而未做。即使贡献都发生在自然秩序中且具德性，思辨范围内仍可没有一个完整最高善的实例。

~~~text
∃(p : Project(𝔹)) (o : Order(𝔹)) (contributes, able : 𝔹 → Prop) . Need(p, contributes) ∧ Need(p, able) ∧ (∃(w : 𝔹) . speculative(p, w) ∧ able(w) ∧ ¬contributes(w)) ∧ (∀(w : 𝔹) . contributes(w) ⟶ natural(o, w) ∧ virtuous(o, w)) ∧ ¬(∃(w : 𝔹) . speculative(p, w) ∧ Complete(o, w))
~~~

**范围**　把任务削弱为贡献，就保留了德福失配的余地。最强的对象可能性并不随之给出。

### 0441

推论　[`impossibleEnd`](../../PhilosophyLean/KantCritiques.lean#L5959)

若仅由形式立法就有此任务，任务又要求至少有一个思辨相容的完满实例，同时全部思辨情形都排除这种实例，则法则不能普遍有效。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (task : Prop) (p : Project(W)) (o : Order(W)) . (FormAlone(determines(l)) ⟶ task) ⟶ (task ⟶ (∃(w : W) . speculative(p, w) ∧ Complete(o, w))) ⟶ (∀(w : W) . speculative(p, w) ⟶ ¬Complete(o, w)) ⟶ ¬Universal(valid(l))
~~~

**范围**　反证的关键是从任务到整体可实现的假设。只要求贡献时，上一项已经给出另一种情形。

### 0442

推论　[`antinomy`](../../PhilosophyLean/KantCritiques.lean#L908)

若自然中有德而幸福不称的一例，且经创始者安排必使有德者得相称幸福，则以幸福作动机者无所定道德价值，单靠自然不保证配称，确有有德而不完满的例子，经该安排则有德者完满。

~~~text
∀(W : 𝒰) (o : Order(W)) . (∃(w : W) . natural(o, w) ∧ virtuous(o, w) ∧ ¬adequate(o, w)) ⟶ (∀(w : W) . throughAuthor(o, w) ⟶ virtuous(o, w) ⟶ adequate(o, w)) ⟶ (∀(x : Deed) . HappinessMotive(x) ⟶ ¬Worth(x)) ∧ ¬NaturalNecessity(o) ∧ (∃(w : W) . virtuous(o, w) ∧ ¬Complete(o, w)) ∧ (∀(w : W) . throughAuthor(o, w) ⟶ virtuous(o, w) ⟶ Complete(o, w))
~~~

**范围**　动机一支依价值定义，另一支依失配见证与中介条件。未从失配本身推出创始者存在。

### 0443

例证　[`twoRanges`](../../PhilosophyLean/KantCritiques.lean#L5970)

给定分配中，自然本身不保证配称。经创始者安排则有德者完满，并有一例同时在自然中、经这种安排且完满，思辨许可的情形却未必都完满。

~~~text
¬NaturalNecessity(distribution) ∧ (∀(w : 𝔹) . throughAuthor(distribution, w) ⟶ virtuous(distribution, w) ⟶ Complete(distribution, w)) ∧ (∃(w : 𝔹) . natural(distribution, w) ∧ throughAuthor(distribution, w) ∧ Complete(distribution, w)) ∧ ¬(∀(w : 𝔹) . speculative(possibleOrders, w) ⟶ Complete(distribution, w))
~~~

**范围**　自然和经中介两项可以重叠。区分是否有保证，无须把它们画成两个不相交的世界。

### 0444

反例　[`mediationNotYetRequired`](../../PhilosophyLean/KantCritiques.lean#L5989)

可使实践要求完满、自然而然的保证失败、经创始者安排足以使德福配称，仍有许可实例完满而未经这种安排，因此实践还未必要求这一中介。

~~~text
∃(o : Order(𝔹)) . Need(possibleOrders, Complete(o)) ∧ ¬NaturalNecessity(o) ∧ (∀(w : 𝔹) . throughAuthor(o, w) ⟶ virtuous(o, w) ⟶ adequate(o, w)) ∧ (∃(w : 𝔹) . admissible(possibleOrders, w) ∧ Complete(o, w) ∧ ¬throughAuthor(o, w)) ∧ ¬Need(possibleOrders, throughAuthor(o))
~~~

**范围**　充分条件不能倒推为必要条件。晚些时候引入的途径穷尽条件承担额外工作。

## 依道德律行事后的满足与意志的最初动机

[第 208–214 页，AA V 115–119，参序第 15–17 页注](<https://www.korpora.org/Kant/aa05/116.html>)

> Gefühl der Annehmlichkeit

康德重读伊壁鸠鲁时指出，能从正直中得到这种愉快，已经预设对正直的重视。意志受法则规定也能产生行动的冲动，因而容易把此后感到的满足误当作起初预期的动机。

### 0445

推论　[`noFirstIncentive`](../../PhilosophyLean/KantCritiques.lean#L6014)

设初始只有既有评价，后续只能保留已得评价或靠上一步的愉悦取得，而愉悦又要求当步已有评价。则每步能有评价恰好取决于最初已有，没有它就始终没有这种愉悦。

~~~text
∀(prior : Prop) (joy : ℕ → Prop) . (∀(n : ℕ) . joy(n) ⟶ ByPromise(prior, joy, n)) ⟶ (∀(n : ℕ) . ByPromise(prior, joy, n) ↔ prior) ∧ (¬prior ⟶ (∀(n : ℕ) . ¬joy(n)))
~~~

**范围**　步骤表示给根据的次序。把期待愉悦限定成唯一增添渠道是专门用来查循环的假设。

### 0446

推论　[`consequentPleasure`](../../PhilosophyLean/KantCritiques.lean#L6028)

若法则普遍有效，行为合规且由该法则规定动机，从仅凭形式规定能有相应意识，由意识又有愉快，而预先拿愉快作诱因会落在幸福动机下，则有道德价值并有愉快，且没有这种先在诱因。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(d : Deed) . conforms(d) ⟶ motive(d) = determines(l) ⟶ (∀(conscious, pleased, prior : Prop) . (FormAlone(motive(d)) ⟶ conscious) ⟶ (conscious ⟶ pleased) ⟶ (prior ⟶ HappinessMotive(d)) ⟶ Worth(d) ∧ pleased ∧ ¬prior))
~~~

**范围**　意识和感受的发生靠两个前提。末项所排除的是作为决定根据的愉快。

### 0447

反例　[`indistinguishableImpulse`](../../PhilosophyLean/KantCritiques.lean#L6036)

两个行为都合规且都有冲动，冲动有无和合规情况完全一致，仍可有不同的道德价值。

~~~text
∃(d : 𝔹 → Deed) (impulse : 𝔹 → Prop) . (∀(b : 𝔹) . conforms(d(b)) ∧ impulse(b)) ∧ ¬Settled(λ(b, c : 𝔹) . (impulse(b) ↔ impulse(c)) ∧ conforms(d(b)) = conforms(d(c)), λ(b : 𝔹) . Worth(d(b)))
~~~

**范围**　只记录现象层的两项，没有记录冲动与法则谁先规定意志。

### 0448

例证　[`affectedStillFree`](../../PhilosophyLean/KantCritiques.lean#L6054)

一个行动可以有道德价值且动机独立于质料，两个处境却都受感性影响，其中一个得到满足，另一个没有。

~~~text
∃(d : Deed) (affected, satisfied : 𝔹 → Prop) . Worth(d) ∧ Independent(motive(d)) ∧ (∀(b : 𝔹) . affected(b)) ∧ (∃(b : 𝔹) . satisfied(b)) ∧ (∃(b : 𝔹) . ¬satisfied(b)) ∧ ¬(∀(b : 𝔹) . Independent(motive(d)) ⟶ ¬affected(b)) ∧ ¬(∀(b : 𝔹) . Worth(d) ⟶ satisfied(b))
~~~

**范围**　由此同时排除独立就全无感性影响、有价值就总获满足两个全称。动机是否独立与处境索引分开给定。

## 纯粹实践理性的优先地位

[第二章 III 第 215–219 页，AA V 119–121，参第 257–259 页](<https://www.korpora.org/Kant/aa05/119.html>)

> Primat der reinen praktischen Vernunft

理性的两种使用相联，实践兴趣可以要求思辨理性接纳某些命题。康德先限制要求的来源，再要求与思辨理性已有认识不抵触。这里把不抵触和有共同实践立场写成明确条件。

### 0449

推论　[`primacy`](../../PhilosophyLean/KantCritiques.lean#L929)

若一项要求在所有实践许可情形中成立，就有一个思辨相容的情形满足它。

~~~text
∀(W : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∃(w : W) . speculative(p, w) ∧ q(w))
~~~

**范围**　实践许可域在定义中非空，且包含于思辨许可域。由此只得相容，尚未证明它在理论上必然。

### 0450

推论　[`properExtension`](../../PhilosophyLean/KantCritiques.lean#L6079)

若实践需要某项而思辨允许它不成立，则思辨已定者都为实践所保留，反向不全成立，思辨也不能确立其否定，且有一个思辨相容的情形同时满足全部实践要求。

~~~text
∀(W : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∃(w : W) . speculative(p, w) ∧ ¬q(w)) ⟶ (∀(r : W → Prop) . Established(p, r) ⟶ Need(p, r)) ∧ ¬(∀(r : W → Prop) . Need(p, r) ⟶ Established(p, r)) ∧ ¬Established(p, λ(w : W) . ¬q(w)) ∧ (∃(w : W) . speculative(p, w) ∧ (∀(r : W → Prop) . Need(p, r) ⟶ r(w)))
~~~

**范围**　取任何一个实践许可的情形作共同见证。所谓“已定”限制为思辨域全称。

### 0451

反例　[`separateCompatibility`](../../PhilosophyLean/KantCritiques.lean#L6093)

两项要求可以各自与理论相容，却没有一个思辨域保持原样且同时需要二者的实践方案。

~~~text
∃(theory : 𝔹 → Prop) (q : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(w : 𝔹) . theory(w) ∧ q(i, w)) ∧ ¬(∃(p : Project(𝔹)) . (∀(w : 𝔹) . speculative(p, w) ↔ theory(w)) ∧ (∀(i : 𝔹) . Need(p, q(i))))
~~~

**范围**　各取不同的见证不保证可以合在一起。模型要求实践方案至少有一个可行实例。

### 0452

反例　[`arbitraryRestriction`](../../PhilosophyLean/KantCritiques.lean#L6105)

可以构造两个思辨域全同的实践方案，各自把不同的指定值定为必需，并非每个方案都要求完整的最高善。

~~~text
∃(f : 𝔹 → Project(𝔹)) . (∀(i, w : 𝔹) . speculative(f(i), w)) ∧ (∀(i : 𝔹) . Need(f(i), λ(w : 𝔹) . w = i)) ∧ ¬(∀(i : 𝔹) . Need(f(i), Complete(distribution)))
~~~

**范围**　若只用缩小范围来解释优先，选择哪个子域会失去根据。法则为什么要求这个目的须另行说明。

## 不死、同一人格与无限进展

[第二章 IV 第 219–223 页及续注，AA V 122–123](<https://www.korpora.org/Kant/aa05/122.html>)

> Persönlichkeit desselben vernünftigen Wesens

法则要求意向与法则完全相称，感性世界的理性者却无一时刻可自许已达神圣。康德把进展同同一个理性者的持续存在及人格相接，又考虑无限者怎样看这条序列。以下不把这种眼光化约成某个有限时刻。

### 0453

推论　[`endless`](../../PhilosophyLean/KantCritiques.lean#L947)

若起初在场，任何在场而未神圣的阶段都延续至下一阶段，且任何有限的在场阶段都未神圣，则每个有限阶段都仍在场。

~~~text
∀(W : 𝒰) (r : Progress(W)) (w : W) . Pursuit(r, w) ⟶ Continuance(r, w)
~~~

**范围**　继续存续已在下一步条件里。逐步归纳没有单独证明人格同一或一个超时间的终点。

**相关校读证明**　[KpV.remainingIsNotAdvancing](../companion/KpV.md#s4)

### 0454

反例　[`successiveSubjects`](../../PhilosophyLean/KantCritiques.lean#L955)

每个时刻各有相同编号的主体，仍找不到一个编号在每时都等于当时编号。

~~~text
(∀(i : ℕ) . ∃(a : ℕ) . a = i) ∧ ¬(∃(a : ℕ) . ∀(i : ℕ) . a = i)
~~~

**范围**　各期有人和同一个人持续是两种要求。编号相同只用来检验量词。

### 0455

例证　[`neverAtOneTime`](../../PhilosophyLean/KantCritiques.lean#L6130)

可以每一项要求从某时起一直满足，同时每一时刻都有尚未满足的一项，于是从无一个时刻全数满足。

~~~text
∃(met : ℕ → ℕ → Prop) . EventuallyAll(met) ∧ (∀(n : ℕ) . ∃(k : ℕ) . ¬met(k, n)) ∧ ¬AllAtOnce(met)
~~~

**范围**　令第 k 项要求在第 k 步起满足。要求的编号没有给人按德性打分。

### 0456

推论　[`cumulative`](../../PhilosophyLean/KantCritiques.lean#L6142)

若持续进展条件成立，初项已达、已达者在以后存续时保留，且每次在场未神圣而达到某级都能再往后达到下一级，则一直存续，每项终会稳定达到，每个有限阶段却都未达神圣。

~~~text
∀(W : 𝒰) (r : Progress(W)) (w : W) . Pursuit(r, w) ⟶ (∀(met : ℕ → ℕ → Prop) . met(0, 0) ⟶ (∀(k, n, m : ℕ) . met(k, n) ⟶ n ≤ m ⟶ live(r, w, m) ⟶ met(k, m)) ⟶ (∀(k, n : ℕ) . live(r, w, n) ⟶ ¬holy(r, w, n) ⟶ met(k, n) ⟶ (∃(m : ℕ) . n < m ∧ met(k + 1, m))) ⟶ Continuance(r, w) ∧ EventuallyAll(met) ∧ (∀(n : ℕ) . ¬holy(r, w, n)))
~~~

**范围**　逐级增进与成果不失各是一条额外输入。分别终于达到仍不是同时达到。

### 0457

反例　[`plateau`](../../PhilosophyLean/KantCritiques.lean#L6165)

任取有限截止点，可让历程一直存续。在第 n 步，只要 n 不超过截止点，达到的要求就恰是编号不大于 n 的各项。在整个历程中，已达到的要求从此总能保留，仍有要求始终达不到。

~~~text
∀(limit : ℕ) . ∃(met : ℕ → ℕ → Prop) . Continuance(progressModel, true) ∧ (∀(k, n : ℕ) . n ≤ limit ⟶ (met(k, n) ↔ k ≤ n)) ∧ (∀(k, n, m : ℕ) . met(k, n) ⟶ n ≤ m ⟶ met(k, m)) ∧ ¬EventuallyAll(met)
~~~

**范围**　截止后停止增加即可。既往的进步加上存续还不能担保无限进步。

## 幸福合乎道德意向的原因

[第二章 V 第 223–227 页，AA V 124–126，参第 261–262 页](<https://www.korpora.org/Kant/aa05/125.html>)

> Urheber

康德从幸福与道德性的精确联系追问自然何以能配合意向，再转到能依照法则的表象行动的知性和意志。以下分开列出配称要求、现有资料的局限以及对原因的分类。

### 0458

推论　[`sourceInRange`](../../PhilosophyLean/KantCritiques.lean#L6198)

在实践许可情形中，若配称保证实际份额恰合应得，有两例资料相同而应得不同，又规定分配或全由资料决定或经创始者安排，则配称时必走后一条路。

~~~text
∀(X, S, D, W : 𝒰) (p : Project(W)) (o : Order(W)) (a : Account(p, o, X, S, D)) (w : W) . admissible(p, w) ⟶ adequate(o, w) ⟶ throughAuthor(o, w)
~~~

**范围**　资料途径不足靠一对差异见证。两路穷尽是外加的，排除一种机制本身不能证明另一路不可替代。

### 0459

推论　[`joinedRequirements`](../../PhilosophyLean/KantCritiques.lean#L6210)

法则普遍有效，若形式立法要求任务、任务要求最高善、许可域中德性带来进展，并用上一项的配给结构，则立法独立于质料，实践同时需要存续和创始者安排，思辨上有一例二者相容。

~~~text
∀(A, I, X, S, D, W : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(p : Project(W)) (o : Order(W)) (r : Progress(W)) (a : Account(p, o, X, S, D)) (task : Prop) . (FormAlone(determines(l)) ⟶ task) ⟶ (task ⟶ Need(p, Complete(o))) ⟶ (∀(w : W) . admissible(p, w) ⟶ virtuous(o, w) ⟶ Pursuit(r, w)) ⟶ Independent(determines(l)) ∧ Need(p, Continuance(r)) ∧ Need(p, throughAuthor(o)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(r, w) ∧ throughAuthor(o, w)))
~~~

**范围**　两项由同一实践许可域连接。延续由进展要求给出，创始者由配给结构的排除法引入。

### 0460

推论　[`postulates`](../../PhilosophyLean/KantCritiques.lean#L968)

若法则普遍有效，且给定最高善结构，则在实践上需要持续存在与经创始者的安排，并有一个思辨相容的情形同时满足两者。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (p : Project(W)) (o : Order(W)) (r : Progress(W)) (h : Highest(l, p, o, r)) . Universal(valid(l)) ⟶ Need(p, Continuance(r)) ∧ Need(p, throughAuthor(o)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(r, w) ∧ throughAuthor(o, w))
~~~

**范围**　旧结构直接给了“配称要求创始者”一项。第 458–459 项拆开这一假设，仍保留途径穷尽的限制。

## 合乎德性的幸福作为希望的对象

[第二章 V 第 227–235 页，AA V 126–131，参第 166–167、196–197 页](<https://www.korpora.org/Kant/aa05/129.html>)

> zum Gegenstande der Hoffnung

康德比较希腊学派与基督教道德，说明由道德律走向宗教时，对与德性相称的幸福可以怀有希望。若先以这一希望作为行为的主观规定根据，就改变了判断行动价值的条件。

### 0461

例证　[`hopeNotLegislation`](../../PhilosophyLean/KantCritiques.lean#L6309)

纯法则可以普遍有效且不依赖质料。实践域要求经创始者安排，思辨域内却不能只由法则效力推出这种安排。由求福决定的行为即使合规也不具模型所说的道德价值。

~~~text
Universal(valid(pureLaw)) ∧ Independent(determines(pureLaw)) ∧ Need(byPracticalInterest, throughAuthor(ways)) ∧ ¬(∀(w : 𝔹 × 𝔹) . speculative(byPracticalInterest, w) ⟶ Universal(valid(pureLaw)) ⟶ throughAuthor(ways, w)) ∧ (∀(d : Deed) . HappinessMotive(d) ⟶ conforms(d) ⟶ ¬Worth(d))
~~~

**范围**　三层判断在同一构造中相容。没有把信条写成取得普遍效力的前置条件。

## 三项公设与实践认识的增加

[第二章 VI–VII 第 238–249 页，AA V 132–138，回看序第 5–8 页](<https://www.korpora.org/Kant/aa05/132.html>)

> Diese Postulate

不死、积极意义的自由、上帝，在这里一同列出。法则怎样规定意志与法则所要求的整个对象怎样可能，仍有不同的论证次序。讨论认识的扩展时还须分清能用一个概念和能给对象添什么理论规定。

### 0462

推论　[`distinctRoutes`](../../PhilosophyLean/KantCritiques.lean#L6331)

若形式条件、普遍效力和最高善结构都具备，则有理性规定的实例且立法不依现象。经最高善的要求，实践还需持续存在与创始者安排，并有同时满足它们的思辨相容例。

~~~text
∀(A, I, X, W : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(p : Project(W)) (o : Order(W)) (r : Progress(W)) (h : Highest(rule(c), p, o, r)) . (∃(x : X) . ByReason(c, x)) ∧ Free(c) ∧ Need(p, λ(w : W) . Continuance(r, w) ∧ throughAuthor(o, w)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(r, w) ∧ throughAuthor(o, w)))
~~~

**范围**　自由一侧用意志规定，后两项用任务、进展与配给。合取结论不意味着三者全由同一前提直接推出。

### 0463

例证　[`practicalAccession`](../../PhilosophyLean/KantCritiques.lean#L8114)

设定的实践域要求创始者安排，思辨域允许却没有确立它。即使固定一个实践许可的情况，另附的二值细节仍判不定。

~~~text
Need(possibleOrders, throughAuthor(distribution)) ∧ (∃(w : 𝔹) . speculative(possibleOrders, w) ∧ throughAuthor(distribution, w)) ∧ ¬Established(possibleOrders, throughAuthor(distribution)) ∧ ¬Settled(λ(u, v : 𝔹 × 𝔹) . admissible(possibleOrders, π₁(u)) ∧ π₁(u) = π₁(v), λ(w : 𝔹 × 𝔹) . π₂(w) = true)
~~~

**范围**　新增坐标自由变化。取得一种实践使用并未将这个坐标的任一取值变成理论定论。

### 0464

推论　[`useUnchanged`](../../PhilosophyLean/KantCritiques.lean#L6353)

给每一情形添上一个可任取的细节坐标，原命题仍只看首坐标，则实践上所需和思辨上已定两种地位各自保持原样。

~~~text
∀(W, S : 𝒰) (p : Project(W)) (s : S) (q : W → Prop) . (Need(enrich(p, s), λ(v : W × S) . q(π₁(v))) ↔ Need(p, q)) ∧ (Established(enrich(p, s), λ(v : W × S) . q(π₁(v))) ↔ Established(p, q))
~~~

**范围**　原域中的每个情形都能用指定细节扩成一例，反向才有保证。并未讨论与原事实紧密相关的新属性。

### 0465

推论　[`noAddedDescription`](../../PhilosophyLean/KantCritiques.lean#L6359)

若某项原为实践所需，添入的细节有一真例和一假例，则原项仍必需，而该细节的肯定和否定都非必需，固定许可的首坐标也判不定它。

~~~text
∀(W, S : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∀(property : S → Prop) (x, y : S) . property(x) ⟶ ¬property(y) ⟶ Need(enrich(p, x), λ(v : W × S) . q(π₁(v))) ∧ ¬Need(enrich(p, x), λ(v : W × S) . property(π₂(v))) ∧ ¬Need(enrich(p, x), λ(v : W × S) . ¬property(π₂(v))) ∧ ¬Settled(λ(u, v : W × S) . admissible(p, π₁(u)) ∧ π₁(u) = π₁(v), λ(v : W × S) . property(π₂(v))))
~~~

**范围**　这个结果依赖细节未被其他条件约束，不能用来排除有实践根据的进一步规定。

## 从世界判断其作者的完善性

[第二章 VII 第 249–255 页，AA V 138–141，参第 225、256 页](<https://www.korpora.org/Kant/aa05/138.html>)

> alle mögliche Welten

从所识世界的完善程度推到一切可能世界中的最高程度，需要扩大比较的范围。康德随后转向实践要求，从判断人的意向考察需有何种知悉。观察资料的充足性在两段的用法不同。

### 0466

反例　[`comparisonIncomplete`](../../PhilosophyLean/KantCritiques.lean#L6376)

任取有限的考察上界，可以此前都没有更好的候选，两情形比较记录完全相同，却不能判定是否根本没有更好的。

~~~text
∀(bound : ℕ) . ∃(better : 𝔹 → ℕ → Prop) . (∀(b : 𝔹) (n : ℕ) . n ≤ bound ⟶ ¬better(b, n)) ∧ ¬Settled(λ(b, c : 𝔹) . ∀(n : ℕ) . n ≤ bound ⟶ (better(b, n) ↔ better(c, n)), λ(b : 𝔹) . Best(better(b)))
~~~

**范围**　构造只让未检查处改变，未宣告实际另有更好的世界。“最佳”也没有规定只有一个。

### 0467

反例　[`contentAndExistence`](../../PhilosophyLean/KantCritiques.lean#L6392)

若概念域可举出一项，则可安排两种实存状况，实存者都符合该概念，概念内容相同却不能决定有无实存者。

~~~text
∀(X : 𝒰) (concept : X → Prop) . (∃(x : X) . concept(x)) ⟶ (∃(real : 𝔹 → X → Prop) . (∀(b : 𝔹) (x : X) . real(b, x) ⟶ concept(x)) ∧ ¬Settled(λ(x, x′ : 𝔹) . ∀(x′′ : X) . concept(x′′) ↔ concept(x′′), λ(b : 𝔹) . ∃(x : X) . real(b, x)))
~~~

**范围**　起点的见证是模型域中可描述的项。实存在另一个谓词里给出，不可把起点偷读为现实见证。

### 0468

推论　[`requiredInsight`](../../PhilosophyLean/KantCritiques.lean#L6278)

若一族应得判断能区分任意两个不同处境，且每项都能由观察资料精确配给，那么观察资料相同就必是同一处境。

~~~text
∀(X, S, D, T : 𝒰) (observes : X → S) (tests : T → X → D) . Separates(tests) ⟶ (∀(t : T) . ∃(award : X → D) . FromData(observes, award) ∧ Fitting(tests(t), award)) ⟶ (∀(x, y : X) . observes(x) = observes(y) ⟶ x = y)
~~~

**范围**　把结论读成全知要求，须先说明任何事实差异都影响某个相应判断。否则只需要分清有关差异。

### 0469

反例　[`unexaminedFact`](../../PhilosophyLean/KantCritiques.lean#L6287)

即使所有要求都能由观察资料精确满足、每种读数也都出现，判断族仍可不能分清所有处境，而观察也可能遗漏差异。

~~~text
∃(observes : 𝔹 × 𝔹 → 𝔹) (tests : 𝔹 → 𝔹 × 𝔹 → 𝔹) . (∀(t : 𝔹) . ∃(award : 𝔹 × 𝔹 → 𝔹) . FromData(observes, award) ∧ Fitting(tests(t), award)) ∧ (∀(b : 𝔹) . ∃(x : 𝔹 × 𝔹) . observes(x) = b) ∧ ¬Separates(tests) ∧ ¬(∀(x, y : 𝔹 × 𝔹) . observes(x) = observes(y) ⟶ x = y)
~~~

**范围**　取二坐标只观察其一，让待检验的要求也忽略另一坐标。读数齐备与事实分辨力各有范围。

## 爱恋者的愿望与理性的需要

[第二章 VIII 第 255–263 页，尤第 259 页注，AA V 142–146](<https://www.korpora.org/Kant/aa05/143.html>)

> eines Verliebten

康德引维岑曼的爱恋者。恋慕想象中的美，未足以断言真有这样的对象。康德承认依倾向而来的愿望不能给出这种推论的根据，继而诉诸来自义务的理性需要。要顺着这一需要推出设准，还要检验整个实践对象的可能条件。

### 0470

概念与条件　[`practicalFaith`](../../PhilosophyLean/KantCritiques.lean#L1016)

若实践域要求某项而思辨域容许反例，则以前者作主观充分、思辨全称作客观充分时，满足简式的信。

~~~text
∀(W : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∃(w : W) . speculative(p, w) ∧ ¬q(w)) ⟶ Faith(Need(p, q), ∀(w : W) . speculative(p, w) ⟶ q(w))
~~~

**范围**　这里把充分性的两个位置分别填入，未模拟信者对自己理由的反思。可与第一批判第 306 项对读。

### 0471

反例　[`admirer`](../../PhilosophyLean/KantCritiques.lean#L6405)

给定至少有一个候选对象符合的愿望描述，可让两种情形里都有热望，所有实际存在的对象都符合这项描述，仍不能保证只要有热望就有实存对象。

~~~text
∀(X : 𝒰) (desired : X → Prop) . (∃(x : X) . desired(x)) ⟶ (∃(yearns : 𝔹 → Prop) (real : 𝔹 → X → Prop) . (∀(b : 𝔹) . yearns(b)) ∧ (∀(b : 𝔹) (x : X) . real(b, x) ⟶ desired(x)) ∧ ¬(∀(b : 𝔹) . yearns(b) ⟶ (∃(x : X) . real(b, x))))
~~~

**范围**　从所想内容到实在对象仍少一步。例子直接针对倾向的愿望，未替关于义务的另一条论证下结论。

### 0472

例证　[`subjectivelyNecessary`](../../PhilosophyLean/KantCritiques.lean#L6254)

模型里实践需要创始者，思辨上却容许德福配称而未诉诸创始者、也不满足所设可理解条件的一例。自然不作配称保证，思辨也既未确立配称必经创始者，又未排除创始者。

~~~text
Need(byPracticalInterest, throughAuthor(ways)) ∧ (∃(w : 𝔹 × 𝔹) . speculative(byPracticalInterest, w) ∧ Complete(ways, w) ∧ ¬throughAuthor(ways, w) ∧ ¬intelligible(w)) ∧ ¬NaturalNecessity(ways) ∧ ¬Established(byPracticalInterest, λ(w : 𝔹 × 𝔹) . Complete(ways, w) ⟶ throughAuthor(ways, w)) ∧ ¬Established(byPracticalInterest, λ(w : 𝔹 × 𝔹) . ¬throughAuthor(ways, w))
~~~

**范围**　这里可理解只准两路，按现有资料分配或经创始者安排。实践域另要求它成立，思辨域未加这项限制。

### 0473

推论　[`rationalFaith`](../../PhilosophyLean/KantCritiques.lean#L6417)

若基础前提都在指定起点成立且只随第二坐标保持，那么创始者安排在模型中属实践信念，前提既证不出它也证不出它的否定。

~~~text
∀(base : (𝔹 × 𝔹 → Prop) → Prop) . (∀(q : 𝔹 × 𝔹 → Prop) . base(q) ⟶ Settled(λ(u, v : 𝔹 × 𝔹) . π₂(u) = π₂(v), q)) ⟶ (∀(q : 𝔹 × 𝔹 → Prop) . base(q) ⟶ q(⟨true, true⟩)) ⟶ Faith(Need(byPracticalInterest, throughAuthor(ways)), Argument(base, throughAuthor(ways))) ∧ ¬Argument(base, λ(w : 𝔹 × 𝔹) . ¬throughAuthor(ways, w))
~~~

**范围**　第一坐标指中介，第二坐标指配称。保留同样结果而可改变中介，正是这套理论根据未能分辨之处。

## 若奖罚始终明摆在眼前

[第二章 IX 第 263–266 页，AA V 146–148](<https://www.korpora.org/Kant/aa05/147.html>)

> Marionettenspiel

康德设想若上帝与永恒始终带着威严呈现在眼前，大量行为可能因恐惧或希望而合规，场面如牵线戏。这个推断依赖人怎样回应如此显明的对象。

### 0474

推论　[`marionettes`](../../PhilosophyLean/KantCritiques.lean#L6431)

若一切行为都合规，每项都出于恐惧或求赏，且这两种都属于以幸福作动机，则合规仍在，却没有一项具有道德价值。

~~~text
∀(X : 𝒰) (scene : X → Deed) (fear, reward : X → Prop) . (∀(x : X) . conforms(scene(x))) ⟶ (∀(x : X) . fear(x) ∨ reward(x)) ⟶ (∀(x : X) . fear(x) ⟶ HappinessMotive(scene(x))) ⟶ (∀(x : X) . reward(x) ⟶ HappinessMotive(scene(x))) ⟶ (∀(x : X) . conforms(scene(x))) ∧ ¬(∃(x : X) . Worth(scene(x)))
~~~

**范围**　行为动机全落在两种诱因里已由前提规定。论证未把知识本身当作足以排除道德价值的条件。

**相关校读证明**　[KpV.incentiveCoverage](../companion/KpV.md#s5)

### 0475

反例　[`certaintyAlone`](../../PhilosophyLean/KantCritiques.lean#L6441)

可以人人都有知识且行为合规，仍同时存在有道德价值与无道德价值的行为。

~~~text
∃(knows : 𝔹 → Prop) (scene : 𝔹 → Deed) . (∀(x : 𝔹) . knows(x) ∧ conforms(scene(x))) ∧ (∃(x : 𝔹) . Worth(scene(x))) ∧ (∃(x : 𝔹) . ¬Worth(scene(x)))
~~~

**范围**　知识在此只作为共同标记。若要说明确定性会系统地改变动机，还需要心理前提。

## 使客观实践法则对人的准则发生作用

[方法论初印第 267–272 页及第 284–287 页，AA V 151–153、159–161](<https://www.korpora.org/Kant/aa05/151.html>)

> Einfluß auf die Maximen

方法论在这里问，客观实践的法则怎样对人的准则实际发生作用。以奖惩引导合规，示范出于义务的行动，以及学习者自己能否稳定采用这种动机，需要不同证据。

### 0476

例证　[`exercises`](../../PhilosophyLean/KantCritiques.lean#L1022)

任给一项确实符合要求的判定，可造两个外在合规判断都等于它的行为，一个有道德价值，一个没有。

~~~text
∀(right : Prop) . right ⟶ (∃(x, y : Deed) . conforms(x) = right ∧ conforms(y) = right ∧ Worth(x) ∧ ¬Worth(y))
~~~

**范围**　练习材料把动机分别指定。这里只保证这类配对在模型内可造。

### 0477

概念与条件　[`worthAndEfficacy`](../../PhilosophyLean/KantCritiques.lean#L8197)

按法则为动机的练习反应有价值恰好当它合规，以利益为动机的都无此价值。凡利益法使之合规者法则法也能使之合规，等价于两反应函数的肯定值逐项包含。

~~~text
∀(X : 𝒰) (law, gain : X → 𝔹) . (∀(x : X) . Worth(response(law, form, x)) ↔ law(x) = true) ∧ (∀(x : X) . ¬Worth(response(gain, matter, x))) ∧ ((∀(x : X) . conforms(response(gain, matter, x)) ⟶ conforms(response(law, form, x))) ↔ (∀(x : X) . gain(x) = true ⟶ law(x) = true))
~~~

**范围**　前半依据价值定义。后半只是教育效果命题的改写，未从前半推出哪种教法更有效。

### 0478

反例　[`noComparativePrediction`](../../PhilosophyLean/KantCritiques.lean#L8213)

可以有两套方案。诉诸法则的方案有一次回应具道德价值，也有一次没能合规。诉诸利益的方案每次都合规，却无一次具这种价值。

~~~text
∃(law, gain : 𝔹 → 𝔹) . (∃(x : 𝔹) . Worth(response(law, form, x))) ∧ (∀(x : 𝔹) . ¬Worth(response(gain, matter, x))) ∧ (∀(x : 𝔹) . conforms(response(gain, matter, x))) ∧ ¬(∀(x : 𝔹) . conforms(response(gain, matter, x)) ⟶ conforms(response(law, form, x)))
~~~

**范围**　前一方案只在合规时按法则的形式规定动机。不合规时，模型也把实际动机记作质料。由合规率比较教育成效，仍读不出道德价值的大小。

### 0479

推论　[`recurringInducement`](../../PhilosophyLean/KantCritiques.lean#L8141)

若每个被标记的阶段都由求福决定，且无论从何时起以后总还有被标记阶段，就不存在从此步步有道德价值的起点。

~~~text
∀(acts : ℕ → Deed) (atStage : ℕ → Prop) . Prompted(acts, atStage) ⟶ (∀(i : ℕ) . ∃(j : ℕ) . i ≤ j ∧ atStage(j)) ⟶ ¬(∃(i : ℕ) . SteadyFrom(acts, i))
~~~

**范围**　无须每时都有诱因。所排除的是最终持续有价值，未否认其间可以有尽责之举。

### 0480

概念与条件　[`turningPoint`](../../PhilosophyLean/KantCritiques.lean#L8157)

在前 i 步因利合规、此后出于义务的构造中，从 k 步起每次都有道德价值，恰好当 k 不早于 i。

~~~text
∀(i, k : ℕ) . SteadyFrom(changeAt(i), k) ↔ i ≤ k
~~~

**范围**　动机转折点由定义给出，未说明实际教学何以能促成这一改变。

### 0481

反例　[`preparation`](../../PhilosophyLean/KantCritiques.lean#L8171)

任给一段正的初期长度，都可有两条始终合规的历程，初期每一步的行为逐项相同，动机都包含求福。一条从紧接着的那一步起始终具道德价值，另一条始终达不到这样的阶段。

~~~text
∀(i : ℕ) . ∃(a, b : ℕ → Deed) . (∀(n : ℕ) . n < i + 1 ⟶ a(n) = b(n) ∧ HappinessMotive(a(n))) ∧ (∀(n : ℕ) . conforms(a(n)) ∧ conforms(b(n))) ∧ SteadyFrom(a, i + 1) ∧ ¬(∃(k : ℕ) . SteadyFrom(b, k))
~~~

**范围**　同一准备历程容许两种后续。早期诱因既未强制转变，也未在这个例子里阻断转变。

### 0482

反例　[`receptivityLimit`](../../PhilosophyLean/KantCritiques.lean#L8241)

任给练习集和有限考察期，两名学生都可爱好作判断且逐例评对，考察期内的行为完全相同且都有道德价值，毕生合规表现也相同。其中一人从第零步起每次行动都有道德价值，另一人却从未达到此后每次都有道德价值的状态。这些观察条件决定不了以后能否稳定做到这一点。

~~~text
∀(X : 𝒰) (cases : X → Deed) (i : ℕ) . ∃(a, b : Pupil(X)) . Trained(cases, a) ∧ Trained(cases, b) ∧ Evidence(i, a, b) ∧ (∀(n : ℕ) . n < i ⟶ Worth(practice(b, n))) ∧ SteadyFrom(practice(a), 0) ∧ ¬(∃(k : ℕ) . SteadyFrom(practice(b), k)) ∧ ¬Settled(Evidence(i), λ(p : Pupil(X)) . ∃(k : ℕ) . SteadyFrom(practice(p), k))
~~~

**范围**　连评判能力和早期动机都给足，仍无法保证终身实践。考察期可为零，此时早期条件空真。

## 给孩子讲一个拒绝诬陷的故事

[方法论第 273–279 页，AA V 153–156](<https://www.korpora.org/Kant/aa05/155.html>)

> den Verleumdern einer unschuldigen

先给重礼或高位，再威胁友谊、继承、庇护、自由、生命及家人处境。听者随着故事展开，愈发敬重拒绝参加诬陷的正直者。下例为每种动机解释列出所必需的利益，依次检查情节排除了哪些解释。

### 0483

概念与条件　[`newLoss`](../../PhilosophyLean/KantCritiques.lean#L8297)

一种解释经受得住两批损失合并起来的考验，恰好当它分别经受得住两批考验。

~~~text
∀(X, I : 𝒰) (requires : X → I → Prop) (previous, further : I → Prop) (x : X) . Survives(requires, λ(i : I) . previous(i) ∨ further(i), x) ↔ Survives(requires, previous, x) ∧ Survives(requires, further, x)
~~~

**范围**　“经受得住”规定为它所必需的利益无一列在损失中。这里未让人的动机随打击改换。

### 0484

例证　[`remainingExplanation`](../../PhilosophyLean/KantCritiques.lean#L8342)

只谢绝赠礼高位时，以保全自由为理由的解释尚能成立。加入故事其余损失后该解释失效，另加的自我赞赏和不靠私利两种解释却都保留，仍判不定拒绝的道德价值。

~~~text
(∀(i : Interest) . named(i) ↔ i ≠ selfPraise) ∧ Survives(singleStake, declined, some(liberty)) ∧ ¬Survives(singleStake, named, some(liberty)) ∧ Survives(singleStake, named, some(selfPraise)) ∧ Survives(singleStake, named, none) ∧ ¬Settled(λ(x, y : Option(Interest)) . conforms(refusal(x)) = conforms(refusal(y)) ∧ (Survives(singleStake, named, x) ↔ Survives(singleStake, named, y)), λ(x : Option(Interest)) . Worth(refusal(x)))
~~~

**范围**　程序的九种标记中，原故事所列恰好漏下自我赞赏。这一项是检验清单是否穷尽的假设，没有归给故事中的人。

### 0485

概念与条件　[`allStakesRemoved`](../../PhilosophyLean/KantCritiques.lean#L8372)

在每项私利解释只依赖一项利益的模型里，若排除整个利益表，仍站得住的拒绝解释恰好具有道德价值。

~~~text
∀(x : Option(Interest)) . Survives(singleStake, λ(x′ : Interest) . ⊤, x) ↔ Worth(refusal(x))
~~~

**范围**　连另加的自我赞赏也排除了，表外没有别的可能诱因，且全部拒绝都先判为合规。

**相关校读证明**　[KpV.completeTable](../companion/KpV.md#s6)

### 0486

推论　[`testOfPurity`](../../PhilosophyLean/KantCritiques.lean#L8307)

若每项行动合规，凡依靠某利益都属求福动机，且每一求福动机都能在已排除的利益中找出一项依赖，那么解释能经受排除当且仅当行动有道德价值。

~~~text
∀(X, I : 𝒰) (readAs : X → Deed) (requires : X → I → Prop) (lost : I → Prop) . (∀(x : X) . conforms(readAs(x))) ⟶ (∀(x : X) (i : I) . requires(x, i) ⟶ HappinessMotive(readAs(x))) ⟶ (∀(x : X) . HappinessMotive(readAs(x)) ⟶ (∃(i : I) . requires(x, i) ∧ lost(i))) ⟶ (∀(x : X) . Survives(requires, lost, x) ↔ Worth(readAs(x)))
~~~

**范围**　清单不必包含每个名目，但必须击中每个质料动机。由此可查上一例的充分条件究竟在哪里。

### 0487

反例　[`increasingAdmiration`](../../PhilosophyLean/KantCritiques.lean#L8393)

可使两种反应随代价和纯粹性共同增加而完全一致并逐步增强，但只提高纯粹性、固定代价时，只有一种始终增强。

~~~text
∃(p, q : ℕ → ℕ → ℕ) . (∀(n : ℕ) . p(n, n) = q(n, n)) ∧ (∀(n : ℕ) . p(n, n) < p(n + 1, n + 1)) ∧ (∀(n : ℕ) . q(n, n) < q(n + 1, n + 1)) ∧ StrongerByPurity(p) ∧ ¬StrongerByPurity(q) ∧ ¬Settled(λ(a, b : ℕ → ℕ → ℕ) . ∀(n : ℕ) . a(n, n) = b(n, n), StrongerByPurity)
~~~

**范围**　反应强弱用自然数次序表示。听者越来越敬佩的记录没有单独识别哪一项变化起作用。

### 0488

推论　[`identifyImpediment`](../../PhilosophyLean/KantCritiques.lean#L8409)

若新阻碍只比旧阻碍少，旧阻碍可判，去除的都属于动机混杂，且确有一项法则要求新获畅通，就有一项法则所及的混杂障碍原在而今去。

~~~text
∀(X : 𝒰) (law, before, after, mixed : X → Prop) . (∀(x : X) . after(x) ⟶ before(x)) ⟶ (∀(x : X) . before(x) ∨ ¬before(x)) ⟶ (∀(x : X) . before(x) ⟶ ¬after(x) ⟶ mixed(x)) ⟶ (∃(x : X) . Unblocked(law, after, x) ∧ ¬Unblocked(law, before, x)) ⟶ (∃(x : X) . law(x) ∧ mixed(x) ∧ before(x) ∧ ¬after(x))
~~~

**范围**　必须先证被去除的是什么。“有新的通路”本身不足以把障碍命名为动机混杂。

## 一时激昂、英勇牺牲和不可违的要求

[方法论第 279–284 页，AA V 156–159，参第 54 页](<https://www.korpora.org/Kant/aa05/158.html>)

> sich von selbst und unbefohlen

康德忧虑鼓动少年过早追求高尚非常的行为，随后请人比较冒险救援、主动为国捐躯与在威胁下拒绝违背义务。关键包括这些事是否无可推辞，以及呈现方式能否持久影响意向。

### 0489

推论　[`passingFervour`](../../PhilosophyLean/KantCritiques.lean#L8274)

若挑战一再出现，激动终会消退，而面对挑战时只有激动才能促使行动，那么从任一时刻往后都找得到遭遇挑战却未行动的一次。

~~~text
∀(challenge, excitement, acts : ℕ → Prop) . (∀(i : ℕ) . ∃(j : ℕ) . i ≤ j ∧ challenge(j)) ⟶ (∃(i : ℕ) . ∀(j : ℕ) . i ≤ j ⟶ ¬excitement(j)) ⟶ (∀(j : ℕ) . challenge(j) ⟶ acts(j) ⟶ excitement(j)) ⟶ (∀(i : ℕ) . ∃(j : ℕ) . i ≤ j ∧ challenge(j) ∧ ¬acts(j))
~~~

**范围**　排除其他动机是这项不足证明的要件。热情可消退本身并不决定以后不行动。

### 0490

推论　[`doubtAboutSacrifice`](../../PhilosophyLean/KantCritiques.lean#L8431)

若自愿牺牲与不自愿牺牲各有合规的可选答复，则自愿牺牲和拒绝自愿牺牲都非每种尽责答复必取的做法。

~~~text
∀(X : 𝒰) (answers, right, volunteers : X → Prop) . (∃(x : X) . answers(x) ∧ right(x) ∧ volunteers(x)) ⟶ (∃(x : X) . answers(x) ∧ right(x) ∧ ¬volunteers(x)) ⟶ ¬Required(answers, right, volunteers) ∧ ¬Required(answers, right, λ(x : X) . ¬volunteers(x))
~~~

**范围**　两种合规答复的存在是对原文疑虑的一种试读。未裁定某一具体救援的义务。

### 0491

推论　[`refusalAndEffect`](../../PhilosophyLean/KantCritiques.lean#L8443)

若有合规答复，合规排除伪证，且也有作伪证的可选答复，则合规答复都必须拒绝伪证，拒绝确实可行，全部答复却既非都合规也非都作伪证。

~~~text
∀(X : 𝒰) (answers, right, falseWitness : X → Prop) . (∃(x : X) . answers(x) ∧ right(x)) ⟶ (∀(x : X) . right(x) ⟶ ¬falseWitness(x)) ⟶ (∃(y : X) . answers(y) ∧ falseWitness(y)) ⟶ Required(answers, right, λ(x : X) . ¬falseWitness(x)) ∧ CanRefuse(answers, falseWitness) ∧ ¬(∀(x : X) . answers(x) ⟶ right(x)) ∧ ¬(∀(x : X) . answers(x) ⟶ falseWitness(x))
~~~

**范围**　规范要求在合规答复中量化，实际可选范围还包括违反要求的答复。没有预测这个人会怎样答。

## 先辨行动合乎的义务，再辨是否出于义务

[方法论第 284–286 页，AA V 159–160](<https://www.korpora.org/Kant/aa05/159.html>)

> leges obligandi a legibus obligantibus

判断练习先辨明行动在客观上是否合乎法则，哪些法则只供给有义务的根据，哪些在此事上确有约束力。康德以他人的需要和权利为例，再让学习者问行动是否为了法则而做。

### 0492

概念与条件　[`scopeOfFirstQuestion`](../../PhilosophyLean/KantCritiques.lean#L8469)

满足所有相关根据一定满足有约束力的要求。若一项合格行动还能遗漏某个根据，这种事发生恰好当有非约束性根据可被某项合格行动遗漏。

~~~text
∀(X, D : 𝒰) (c : Case(D, X)) . (∀(x : X) . MeetsAllGrounds(c, x) ⟶ Meets(c, x)) ∧ ((∃(x : X) (d : D) . Meets(c, x) ∧ ground(c, d) ∧ ¬fulfills(c, d, x)) ↔ (∃(d : D) . ground(c, d) ∧ ¬binding(c, d) ∧ (∃(x : X) . Meets(c, x) ∧ ¬fulfills(c, d, x))))
~~~

**范围**　每一真正约束的要求都是理由，反向没有假设。也没有把非约束性理解成必被违反。

### 0493

例证　[`oneResource`](../../PhilosophyLean/KantCritiques.lean#L8492)

一份资源只可用于援助或归还时，两者都给出理由。若此时只有归还请求具有约束力，则合格答复恰为履行权利要求，不能同时满足两个理由。

~~~text
(∀(d : Claim) . ground(repayment, d)) ∧ (∀(act : Claim) . Meets(repayment, act) ↔ act = right) ∧ ¬(∃(act : Claim) . MeetsAllGrounds(repayment, act)) ∧ ¬binding(repayment, need)
~~~

**范围**　归还、资源排他和本案的优先次序是重构另设，康德在此给出的是需要与权利的区分。

### 0494

推论　[`twoQuestions`](../../PhilosophyLean/KantCritiques.lean#L8512)

把个案的合格性和所配动机合成行为，其道德价值等价于合格且非求福动机。有某种配法取得价值恰好当合格。即使合格，单看这一点也不够决定价值。

~~~text
∀(X, D : 𝒰) (c : Case(D, X)) (x : X) . (∀(m : Deed) . Worth(asDeed(c, x, m)) ↔ Meets(c, x) ∧ ¬HappinessMotive(m)) ∧ ((∃(m : Deed) . Worth(asDeed(c, x, m))) ↔ Meets(c, x)) ∧ (Meets(c, x) ⟶ ¬Settled(λ(a, b : Deed) . conforms(asDeed(c, x, a)) ↔ conforms(asDeed(c, x, b)), λ(m : Deed) . Worth(asDeed(c, x, m))))
~~~

**范围**　可自由加入一种合式动机是存在方向的根据。它不保证现实行动者真用了这种动机。

### 0495

反例　[`admirationAlone`](../../PhilosophyLean/KantCritiques.lean#L10198)

可列出步步有道德价值的榜样，同时本人每次行为都合规却从无同样价值。

~~~text
∃(exemplar, act : ℕ → Deed) . (∀(n : ℕ) . Worth(exemplar(n))) ∧ (∀(n : ℕ) . conforms(act(n))) ∧ (∀(n : ℕ) . ¬Worth(act(n)))
~~~

**范围**　公式没有表示实际的赞赏心理，也没有规定仿效关系。仅凭两串外在合规行为不能完成动机的传递。

## 承认过错和提出补偿

[方法论第 286–288 页，AA V 160–161](<https://www.korpora.org/Kant/aa05/161.html>)

> Anerbietung zur Genugthuung

只有自己知道错在己方时，坦白并提出补偿会遇到虚荣、私利和对方引起的厌恶。康德让学习者注意即使感到这些阻力，也可以不由它们决定行动。自重还会在新的选择中发挥防护作用。

### 0496

推论　[`negativePerfection`](../../PhilosophyLean/KantCritiques.lean#L8543)

若动机清单充分，则感受到的各项诱因都没有作决定，恰好当动机独立于质料。行为有道德价值又恰好当它合规并经受住这些诱因。

~~~text
∀(I : 𝒰) (d : Deliberation(I)) . AdequateList(d) ⟶ (Withstands(d) ↔ Independent(motive(act(d)))) ∧ (Worth(act(d)) ↔ conforms(act(d)) ∧ Withstands(d))
~~~

**范围**　每个决定性的列入项都被感到且属质料。充分性反向要求任何质料动机都留下某个决定项。

### 0497

反例　[`reparation`](../../PhilosophyLean/KantCritiques.lean#L8568)

两次补偿都可感到全部列出的阻力、未由其中任何一项决定且行为合规，一例清单充分并有道德价值，另一例清单不全且没有这种价值。

~~~text
∃(a, b : Deliberation(Objection)) . (∀(i : Objection) . felt(a, i) ∧ felt(b, i)) ∧ Withstands(a) ∧ Withstands(b) ∧ conforms(act(a)) ∧ conforms(act(b)) ∧ AdequateList(a) ∧ ¬AdequateList(b) ∧ Worth(act(a)) ∧ ¬Worth(act(b))
~~~

**范围**　第二人可以有表外动机。要据清单推断价值，光看各个栏位都排除了什么还不够。

### 0498

推论　[`selfScrutiny`](../../PhilosophyLean/KantCritiques.lean#L8587)

若清单充分，任何决定性私利都会受到自审谴责，而被谴责的都不让它作决定，则行动经受住所感诱因，且其价值与合规性相当。

~~~text
∀(I : 𝒰) (d : Deliberation(I)) . AdequateList(d) ⟶ (∀(censured : I → Prop) . (∀(i : I) . decides(d, i) ⟶ censured(i)) ⟶ Cleared(d, censured) ⟶ Withstands(d) ∧ (Worth(act(d)) ↔ conforms(act(d))))
~~~

**范围**　识别无遗漏且把关有效是独立保证。并未证明这样筛查就会做出某个合规行动。

## 星空下的感性位置与人格的使命

[结语第 288–290 页，AA V 161–162，参不死公设](<https://www.korpora.org/Kant/aa05/161.html>)

> der bestirnte Himmel über mir

康德由自己在外部感性世界所占的位置向更大的世界系统展开，又由不可见的自我转向人格及普遍必然的法则，谈使命超出此生的意义。下列测试限定为情状变动、法则范围和存续之间的关系。

### 0499

推论　[`differentRelations`](../../PhilosophyLean/KantCritiques.lean#L8605)

法则普遍有效时，若某种情状有时在有时不在，则对同一主体两类实例都有效，法则效力不等于该情状，规定根据也排除质料。

~~~text
∀(I, A : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(a : A) (situation : I → Prop) . (∃(i : I) . situation(i)) ⟶ (∃(j : I) . ¬situation(j)) ⟶ (∃(i : I) . situation(i) ∧ valid(l, a, i)) ∧ (∃(j : I) . ¬situation(j) ∧ valid(l, a, j)) ∧ ¬(∀(i : I) . valid(l, a, i) ↔ situation(i)) ∧ Independent(determines(l)))
~~~

**范围**　模型只取法则与变动情状的关系。它没有以一个情状谓词代替星空在结语中的意象与尺度。

### 0500

反例　[`unlimitedDemand`](../../PhilosophyLean/KantCritiques.lean#L8619)

可令要求适用的阶段没有上界且覆盖所有在场阶段，两条历程在任给有限期限内都存续，一条永续，另一条停止且不满足继续追求的条件。因此短期记录不决定永续。

~~~text
∀(limit : ℕ) . ∃(applies : ℕ → Prop) (life : Progress(𝔹)) . (∀(m : ℕ) . ∃(n : ℕ) . m < n ∧ applies(n)) ∧ (∀(w : 𝔹) (n : ℕ) . live(life, w, n) ⟶ applies(n)) ∧ (∀(w : 𝔹) (n : ℕ) . n ≤ limit ⟶ live(life, w, n)) ∧ Continuance(life, true) ∧ ¬Continuance(life, false) ∧ ¬Pursuit(life, false) ∧ ¬Settled(λ(u, v : 𝔹) . ∀(n : ℕ) . n ≤ limit ⟶ (live(life, u, n) ↔ live(life, v, n)), Continuance(life))
~~~

**范围**　适用阶段超过每个有限界与这个主体必然一直存在分别量化。要得到后者仍须第 453 项所用的进展条件。

## 像化学那样把混在一起的根据分开

[结语第 290–292 页，AA V 162–163，参方法论第 272、285–286 页](<https://www.korpora.org/Kant/aa05/163.html>)

> der Chemie ähnliches Verfahren

康德在落石、投石索和天文学的回顾后，建议在普通人的判断中反复尝试分开经验成分和理性成分，看各自能做什么。这里用题面是否突出两种成分作四种安排，反应暂不预设可加。

### 0501

概念与条件　[`whatTrialsDetermine`](../../PhilosophyLean/KantCritiques.lean#L8656)

若对反应规律不作其他限制，某种题面下的回答可由全部既有答题记录确定，恰好当这种题面确实出现过。

~~~text
∀(I : 𝒰) (schedule : I → Presentation) (target : Presentation) . Tells(schedule, target) ↔ (∃(i : I) . schedule(i) = target)
~~~

**范围**　未出现处可另定反应而不改已答部分。若两种反应受共同规律约束，逆向须重新检查。

### 0502

推论　[`separateTrials`](../../PhilosophyLean/KantCritiques.lean#L8670)

要同时确定单独突出理性和单独突出经验时的反应，恰好须两种安排都出现，且各自的出现位置不同。

~~~text
∀(I : 𝒰) (schedule : I → Presentation) . Tells(schedule, aloneR) ∧ Tells(schedule, aloneE) ↔ (∃(i : I) . schedule(i) = aloneR) ∧ (∃(j : I) . schedule(j) = aloneE) ∧ (∀(i, j : I) . schedule(i) = aloneR ⟶ schedule(j) = aloneE ⟶ i ≠ j)
~~~

**范围**　一题不能同时是两种单独安排。这里不要求同一安排只做一次。

### 0503

反例　[`repetitionWithoutSeparation`](../../PhilosophyLean/KantCritiques.lean#L8685)

若每题两种成分都同开同关，就能有两套反应对所有题目一致，同开时都肯定、同关时都否定，而对两个单独安排分别给出相反判断，二者都无法被确定。

~~~text
∀(schedule : ℕ → Presentation) . (∀(i : ℕ) . rational(schedule(i)) = empirical(schedule(i))) ⟶ (∃(a, b : Presentation → Prop) . SameAnswers(schedule, a, b) ∧ a(together) ∧ b(together) ∧ ¬a(neither) ∧ ¬b(neither) ∧ a(aloneR) ∧ ¬b(aloneR) ∧ b(aloneE) ∧ ¬a(aloneE)) ∧ ¬Tells(schedule, aloneR) ∧ ¬Tells(schedule, aloneE)
~~~

**范围**　反复次数可以无限。缺的仍是分开呈现时会如何回答这项资料。

### 0504

反例　[`separateNotCombined`](../../PhilosophyLean/KantCritiques.lean#L8706)

规定的分离练习能确定分别突出和都不突出的三种回答，不能确定两种一起突出时的回答。

~~~text
Tells(isolated, aloneR) ∧ Tells(isolated, aloneE) ∧ Tells(isolated, neither) ∧ ¬Tells(isolated, together)
~~~

**范围**　没有加入把两种成分效果合起来的法则。联合情形须另测。

### 0505

反例　[`completeJudgments`](../../PhilosophyLean/KantCritiques.lean#L8724)

逐一给出全部题面，可以定出每一种回答。无论怎样给题面配行为，每给定一个有限步数 n，仍有两名受训者，对各题的判断和评判的兴致相合，前 n 步实践相同，且每一步行动是否合乎义务也相合，却有一人从一开始就始终出于义务，另一人从哪一步算起都做不到。

~~~text
∀(cases : Presentation → Deed) (n : ℕ) . (∀(target : Presentation) . Tells(λ(x : Presentation) . x, target)) ∧ (∃(a, b : Pupil(Presentation)) . Trained(cases, a) ∧ Trained(cases, b) ∧ Evidence(n, a, b) ∧ SteadyFrom(practice(a), 0) ∧ ¬(∃(k : ℕ) . SteadyFrom(practice(b), k)))
~~~

**范围**　穷尽的是判断任务的题面。日后实践的动机另有变量。与第 482 项用同一受训标准。

## 回看低级欲求能力与法则

[§3 第 41、44–45 页，第 102、113、125、130 页，AA V 22–25、58–72](<https://www.korpora.org/Kant/aa05/022.html>)

> Die Lust

康德将预期的愉快规定欲求的情形归入低级欲求能力。即使愉快来自智性的活动，分类的根据也相同。下例把这个判别用回善的概念，检验以快感作先行条件的后果。

### 0506

例证　[`lowerSurvives`](../../PhilosophyLean/KantCritiques.lean#L10137)

有行为可以合规，以求福为动机且不具模型中的道德价值。

~~~text
∃(d : Deed) . ¬Worth(d) ∧ conforms(d) ∧ HappinessMotive(d)
~~~

**范围**　保留这种行为的存在，并没给欲求的对象定高低。此处按规定根据分类。

### 0507

推论　[`lawAsPleasure`](../../PhilosophyLean/KantCritiques.lean#L10143)

法则普遍有效时，若会使人愉快这项标准依赖可缺的欲求，就不能要求法则每一有效场合都伴随这种愉快。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(pleases : A → I → Prop) . Material(pleases) ⟶ ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ pleases(a, i)))
~~~

**范围**　这里排除把经验的快乐条件立为普遍必要项。事后伴随的满意另见第 446 项。

## 关于系列、自由和认识限度的两个量词

[批判性阐明第 186–187 页，辩证论第 192、217 页，AA V 103–107、120](<https://www.korpora.org/Kant/aa05/105.html>)

> unbedingte Causalität

以下两项检验分别改动自由与思辨认识的量词范围。前者把自由施加给系列的全体成员，后者用两件待判事项区分全都不知道和没有全都知道。

### 0508

概念与条件　[`scopeOfContradiction`](../../PhilosophyLean/KantCritiques.lean#L10150)

若凡系列内成员都不自由，则“所有成员都自由”成立恰好当系列为空。

~~~text
∀(X : 𝒰) (inSeries, free : X → Prop) . (∀(x : X) . inSeries(x) ⟶ ¬free(x)) ⟶ ((∀(x : X) . inSeries(x) ⟶ free(x)) ↔ ¬(∃(x : X) . inSeries(x)))
~~~

**范围**　只对同一范围、同一意义上的自由作检验。不同考察方式下的谓词不能径行代入。

### 0509

例证　[`mixedKnowledge`](../../PhilosophyLean/KantCritiques.lean#L10160)

可有两个待判事项，既没有全都知道，也没有全都不知道。

~~~text
∃(know : 𝔹 → Prop) . ¬(∀(i : 𝔹) . know(i)) ∧ ¬(∀(i : 𝔹) . ¬know(i))
~~~

**范围**　构造一知一不知，表明“未能尽知”没有给出“全然不知”。未指定某一具体公设必属哪边。

## 实践选择对思辨范围的限制

[第 225–226、257、259、261–263 页，AA V 125–126、142–146](<https://www.korpora.org/Kant/aa05/143.html>)

> ein Vernunftbedürfniß

回查在已经给定的思辨可能范围中，怎样把与实践任务相合的解释选出来。这里的“符合”仅指思辨可容许且德福配称，与第 433 项按人逐项分配的同名函数用法不同。

### 0510

推论　[`selection`](../../PhilosophyLean/KantCritiques.lean#L10169)

若实践既要求完整最高善又要求创始者安排，就有一个思辨相容而完满的情形符合后一要求。任何虽完满却不经此安排的思辨情形都不能进实践许可域。

~~~text
∀(W : 𝒰) (p : Project(W)) (o : Order(W)) . Need(p, Complete(o)) ⟶ Need(p, throughAuthor(o)) ⟶ (∃(w : W) . Fitting(p, o, w) ∧ throughAuthor(o, w)) ∧ (∀(w : W) . Fitting(p, o, w) ⟶ ¬throughAuthor(o, w) ⟶ ¬admissible(p, w))
~~~

**范围**　这是已把安排列为必要条件后的筛选效果。为何要列入，不能由筛选本身证明。

### 0511

例证　[`subjectOnly`](../../PhilosophyLean/KantCritiques.lean#L10179)

可使完整最高善和创始者安排都为实践所需，思辨上与最高善相合的情形中却既有不经创始者者，也有经创始者者。

~~~text
Need(possibleOrders, Complete(twoWays)) ∧ Need(possibleOrders, throughAuthor(twoWays)) ∧ (∃(w : 𝔹) . Fitting(possibleOrders, twoWays, w) ∧ ¬throughAuthor(twoWays, w)) ∧ (∃(w : 𝔹) . Fitting(possibleOrders, twoWays, w) ∧ throughAuthor(twoWays, w))
~~~

**范围**　额外限制出现在许可域的选择中。思辨域未把配称和来源之间的联系定成必要。

## 从观察榜样到出于义务行动

[方法论第 283–286 页，AA V 158–160](<https://www.korpora.org/Kant/aa05/160.html>)

> Reinigkeit des Willens

观察榜样所作的判断容易成为一种练习，但由能分辨到自己照做，尤其到自己出于义务而做，中间需要考察意志的规定根据。

### 0512

推论　[`admiration`](../../PhilosophyLean/KantCritiques.lean#L10190)

若每个榜样行为都有道德价值，本人的行为都合规且所用动机逐项与榜样相同，则本人各次也都有道德价值。

~~~text
∀(S : 𝒰) (exemplar, act : S → Deed) . (∀(s : S) . Worth(exemplar(s))) ⟶ (∀(s : S) . conforms(act(s))) ⟶ (∀(s : S) . motive(act(s)) = motive(exemplar(s))) ⟶ (∀(s : S) . Worth(act(s)))
~~~

**范围**　动机相同明列为条件。名称虽说赞赏，形式命题没有从赞赏推出这种相同。

### 0513

推论　[`noVirtueFromHappiness`](../../PhilosophyLean/KantCritiques.lean#L885)

凡由求福动机规定的行动都不具此处定义的道德价值。

~~~text
∀(x : Deed) . HappinessMotive(x) ⟶ ¬Worth(x)
~~~

**范围**　两类根据穷尽且确有动机，排除质料与惟有形式才可互换。结论也没有说行动者感受不到快乐。

## 共同名目和六项质料根据

[§8 注二，第 62–71 页，AA V 35–41](<https://www.korpora.org/Kant/aa05/040.html>)

> Bestimmungsgründe

大家都用“幸福”这一名称，不保证每种场合都承认相同规则。表中归类也仍须逐项说明其规定根据为什么依赖经验。

### 0514

反例　[`commonTitleDoesNotGiveCommonRule`](../../PhilosophyLean/KantCritiques.lean#L3012)

可以人人在各种情形都使用共同名目，各人都有规则适用的一例，却没有这条规则的普遍效力。

~~~text
∃(title, rule : 𝔹 → 𝔹 → Prop) . Universal(title) ∧ (∀(a : 𝔹) . ∃(i : 𝔹) . rule(a, i)) ∧ ¬Universal(rule)
~~~

**范围**　名目和规则范围由两个谓词记录。模型未判定任何具体幸福学说的内容。

### 0515

推论　[`namedMaterialGroundsCannotLegislate`](../../PhilosophyLean/KantCritiques.lean#L3109)

若表中每项的效力都满足对可缺欲求的依赖条件，则六项无一普遍有效。

~~~text
∀(A, I : 𝒰) (valid : NamedMaterialGround → A → I → Prop) . (∀(g : NamedMaterialGround) . Material(valid(g))) ⟶ (∀(g : NamedMaterialGround) . ¬Universal(valid(g)))
~~~

**范围**　逐项归入 Material 是输入。没有用表的排列替那六份论证，也未排除未列的第七项。

## 受辱必报的私人准则

[§1 初印第 35–36 页，AA V 19](<https://www.korpora.org/Kant/aa05/019.html>)

> keine Beleidigung ungerächt zu erdulden

康德举受辱必报为例。采纳这条准则时可以同时承认它不具有实践法则的效力。下例另设两位行动者，各自都采纳这条准则，检验人人为自己采纳与承认为一切意志有效的差别。

### 0516

例证　[`shared_private_rule`](../../PhilosophyLean/KantPracticalJudgment.lean#L46)

可以人人只把这项条件判给自己的意志，因而人人承认它约束自己，却无一人承认它约束所有人。

~~~text
∃(takesAsBinding : Person → Person → Prop) . (∀(a : Person) . OwnWillOnly(takesAsBinding, a)) ∧ (∀(a : Person) . takesAsBinding(a, a)) ∧ (∀(a : Person) . ¬RecognizesUniversalScope(takesAsBinding, a))
~~~

**范围**　“只”被写成对方就是本人的双条件。两人各自这样判是量词试验所加，不能由旁观者数出人人遵循就代替每人对效力的判断。

**相关校读证明**　[KpV.conflicted](../companion/KpV.md#s7)
