# 布兰顿　逐条核读

[著述与体系](../../systems/Brandom.md) · [总目](../README.md) · [数据](../readings/13-Brandom.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 从作判断到有责任给出理由

[导言第 2–4 页，参看第四章第 171–173 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=15>)

> standing obligation

布兰顿从塞拉斯读康德讲起。把一段情形算作知道了某事，涉及说出理由并能回答追问。判断连带承担的后果，稍后要用承诺和资格分别说明。

### 3760

推论　[`derivativeChallenge`](../../PhilosophyLean/Brandom.lean#L203)

已承诺起点，沿有限条各自传递承诺和资格的步骤走到终点。若对承诺的内容都要答复追问，终点也须答复。

~~~text
∀(C : 𝒰) (s : Score(C)) (liable : C → Prop) . (∀(x : C) . committed(s, x) ⟶ liable(x)) ⟶ (∀(step : C → C → Prop) . (∀(x, y : C) . step(x, y) ⟶ licenses(s, x, y)) ⟶ (∀(p, q : C) . committed(s, p) ⟶ Chain(step, p, q) ⟶ liable(q)))
~~~

**范围**　只用到承诺的传递。该链是一项起步再逐步接续，没有把新的反驳纳入条件。

## 观察报告的内容与推论联系

[导言第 6–7、22–23 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=18>)

> functional role

一项信念可以直接因感官刺激而生，内容却涉及它同其他信念的推论联系。第 23 页至少要求经验之间有这种联系。第 6 页还提到经推论取得、在该处未起报告作用的信念。

### 3761

推论　[`reportFragment`](../../PhilosophyLean/Brandom.lean#L219)

片段内有一起点，沿构成内容的步骤到达片段外，就不能在片段内保全每一步。

~~~text
∀(C : 𝒰) (part : C → Prop) (essential : C → C → Prop) (x, y : C) . part(x) ⟶ ¬part(y) ⟶ Chain(essential, x, y) ⟶ ¬closedUnder(part, essential)
~~~

**范围**　这里用按指定步骤封闭解释保全。要应用到全部报告上，须说明哪条必需的联系越出了报告范围。

### 3762

反例　[`internalLinks`](../../PhilosophyLean/Brandom.lean#L231)

两个报告互相连接，另有一项留在外面。每一报告都连到别项，整体仍然封闭。

~~~text
∃(part : Option(𝔹) → Prop) (edge : Option(𝔹) → Option(𝔹) → Prop) . part(some(true)) ∧ ¬part(none) ∧ closedUnder(part, edge) ∧ (∀(x : Option(𝔹)) . part(x) ⟶ (∃(y : Option(𝔹)) . y ≠ x ∧ edge(x, y)))
~~~

**范围**　第三项没有成为任何报告必需的终点。给出的是关系结构。

### 3767

推论　[`autonomous_layer`](../../PhilosophyLean/Brandom.lean#L525)

有一片仅含报告、包住所需起点且封闭的范围，当且仅当起点和由它们沿有限步可达的内容全是报告。

~~~text
∀(C : 𝒰) (seed, report : C → Prop) (link : C → C → Prop) . (∃(layer : C → Prop) . (∀(x : C) . seed(x) ⟶ layer(x)) ∧ (∀(x : C) . layer(x) ⟶ report(x)) ∧ closedUnder(layer, link)) ↔ (∀(x : C) . seed(x) ⟶ report(x)) ∧ (∀(x, y : C) . seed(x) ⟶ Chain(link, x, y) ⟶ report(y))
~~~

**范围**　构造时保留起点，因为链定义至少走一步。闭合并不自行给予作证据的资格。

### 3768

反例　[`dependence_among_reports`](../../PhilosophyLean/Brandom.lean#L546)

三项中可让 some(true) 是报告，none 不是报告，使每项报告都依赖另一项，而从报告出发的任意有限依赖链只到达报告。

~~~text
∃(report : Option(𝔹) → Prop) (link : Option(𝔹) → Option(𝔹) → Prop) . report(some(true)) ∧ ¬report(none) ∧ (∀(x : Option(𝔹)) . report(x) ⟶ (∃(y : Option(𝔹)) . y ≠ x ∧ link(x, y))) ∧ (∀(x, y : Option(𝔹)) . report(x) ⟶ Chain(link, x, y) ⟶ report(y))
~~~

**范围**　把两报告相联的例子推广到任意链长，标明第 23 页括号内条件本身的力度。

## 塞拉斯的三种饮料与两两相容

[导言第 11–12 页，参看第 14 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=24>)

> boilermaker

塞拉斯把三命题可两两相容却不能合取的结构搬到口味上。布兰顿答啤酒、威士忌、七喜，逐一指认两两配出的饮料，三样全混则令他反感。

### 3763

例证　[`paired_but_not_joint`](../../PhilosophyLean/Brandom.lean#L308)

三个候选物各缺一种标记，任两项都有共同见证，三项没有。

~~~text
(∀(x, y : Mark) . ∃(a : Mark) . fits(a, x) ∧ fits(a, y)) ∧ ¬(∃(a : Mark) . ∀(x : Mark) . fits(a, x))
~~~

**范围**　绿、熟、品种只是标记名。有关饮料的判断是布兰顿的举例。

### 3764

反例　[`joint_not_recoverable`](../../PhilosophyLean/Brandom.lean#L318)

不存在只靠两两可共同满足的表就对每种实现关系判准三项能否合取的办法。

~~~text
¬(∃(decode : (Mark → Mark → Prop) → Prop) . ∀(realizes : Option(Mark) → Mark → Prop) . decode(λ(x, y : Mark) . ∃(a : Option(Mark)) . realizes(a, x) ∧ realizes(a, y)) ↔ (∃(a : Option(Mark)) . ∀(x : Mark) . realizes(a, x)))
~~~

**范围**　同一候选域中让一个空位改成全满足者，改变三项结果而不改变成对的表。

## 用理论说明行为

[导言第 16–17 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=28>)

> behavioral vocabulary

布兰顿回忆与塞拉斯谈理论实体时，把心灵和意向词汇同科学理论词汇相比。说明行为是提出这类理论的目的，能在行为词汇中定义理论词又是另一项要求。

### 3765

概念与条件　[`definedByConduct`](../../PhilosophyLean/Brandom.lean#L501)

理论归属能写成行为记录的某个谓词，当且仅当记录相同的候选者在此归属上总是一致。

~~~text
∀(X, D : 𝒰) (record : X → D) (theory : X → Prop) . (∃(p : D → Prop) . ∀(x : X) . theory(x) ↔ p(record(x))) ↔ (∀(x, y : X) . record(x) = record(y) ⟶ (theory(x) ↔ theory(y)))
~~~

**范围**　逆向取所有实际有正例的记录。这个集合未必能用手头的行为语言定义。

### 3766

例证　[`predicts_not_defines`](../../PhilosophyLean/Brandom.lean#L513)

把状态第一位记为行为反应，两种记录都有来源。第二位取真却无法仅用记录定义。

~~~text
[recd : 𝔹 × 𝔹 → 𝔹 ≔ λ(s : 𝔹 × 𝔹) . π₁(s)] [latent : 𝔹 × 𝔹 → Prop ≔ λ(s : 𝔹 × 𝔹) . π₂(s) = true] (∀(b : 𝔹) . ∃(s : 𝔹 × 𝔹) . recd(s) = b) ∧ ¬(∃(p : 𝔹 → Prop) . ∀(s : 𝔹 × 𝔹) . latent(s) ↔ p(recd(s)))
~~~

**范围**　从状态到记录的映射是预设。例子没有量过某一理论对行为的预测表现。

## 类别词和持续条件

[导言第 27–28 页，参看第六章第 221–235 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=39>)

> criteria of identity

第六章将借物体在改变后是否仍然存在，检查以不同类别词认定的东西能否同一。导言指出这会影响将日常物体认作科学所说对象的方案。

### 3769

推论　[`distinct_by_persistence`](../../PhilosophyLean/Brandom.lean#L557)

在同一个变化下，若甲保存而乙不保存，两者有别。

~~~text
∀(X, C : 𝒰) (keep : C → X → Prop) (x, y : X) . (∃(c : C) . keep(c, x) ∧ ¬keep(c, y)) ⟶ x ≠ y
~~~

**范围**　以同一个外延谓词检验两物。模态表述能否作这种替换须另查。

### 3770

反例　[`sortal_scope`](../../PhilosophyLean/Brandom.lean#L565)

按两个坐标认同对象，各有成对输入会被一种判准归并而被另一种分开，但对角输入仍有相同输出，任何外延谓词都分不开。

~~~text
[a : 𝔹 × 𝔹 → 𝔹 ≔ λ(z : 𝔹 × 𝔹) . π₁(z)] [b : 𝔹 × 𝔹 → 𝔹 ≔ λ(z : 𝔹 × 𝔹) . π₂(z)] (∃(x, y : 𝔹 × 𝔹) . a(x) = a(y) ∧ b(x) ≠ b(y)) ∧ (∃(x, y : 𝔹 × 𝔹) . b(x) = b(y) ∧ a(x) ≠ a(y)) ∧ (∃(x : 𝔹 × 𝔹) . a(x) = b(x) ∧ ¬(∃(p : 𝔹 → Prop) . p(a(x)) ∧ ¬p(b(x))))
~~~

**范围**　输出域特意取成同一类型。从两套判准有别推到每次都异指，需要补逐项论证。

## 描述世界与明说概念用法

[第一章第 30–32、96–98 页，参看导言第 3 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=42>)

> measure of all things

布兰顿把塞拉斯关于科学在描述和解释中充当尺度的命题，放到知识在理由空间中的地位旁边读。以下分开记录描述的适用范围与明说用法的功能，考察前一命题覆盖哪些话。

### 3944

推论　[`limited_authority`](../../PhilosophyLean/Brandom.lean#L24)

若明说用法与描述互斥，给定一项明说用法，可以找一个覆盖所有描述却不含这一项的范围。

~~~text
∀(T : 𝒰) (p : Use(T)) (explicitTerm : T) . makesExplicit(p, explicitTerm) ⟶ exclusive(p) ⟶ (∃(scientific : T → Prop) . scientificScope(p, scientific) ∧ ¬scientific(explicitTerm))
~~~

**范围**　直接取描述本身作见证。互斥是另加限制，科学尺度命题这里只取描述部分。

### 3771

例证　[`independent_axes`](../../PhilosophyLean/Brandom.lean#L31)

同一组两种互斥用法，均略去明说用法时，有一种范围覆盖描述，另一种没有。

~~~text
∃(p : Use(𝔹)) . exclusive(p) ∧ makesExplicit(p, true) ∧ describes(p, false) ∧ (∃(s : 𝔹 → Prop) . scientificScope(p, s) ∧ ¬s(true)) ∧ (∃(s : 𝔹 → Prop) . ¬scientificScope(p, s) ∧ ¬s(true))
~~~

**范围**　后一个范围为空。这里只说明互斥条件留出的选择，科学如何解释具体描述仍待论证。

## 用法分得开，概念可以相同

[第一章第 35 页注 5，参看第 94 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=47>)

> corresponding kinds

作者列举模态、规范和语义词汇可明说描述活动中的结构。注 5 要求分清按用途分类和按概念分类，后文还会谈派生的描述功能。

### 3772

反例　[`oneConceptTwoUses`](../../PhilosophyLean/Brandom.lean#L589)

把两次用途分给同一概念，一次描述，一次明说规则，逐次互斥。任何只看概念的判准都分不出哪一次是描述。

~~~text
∃(p : Use(𝔹)) (concept : 𝔹 → 𝟙) . exclusive(p) ∧ makesExplicit(p, true) ∧ describes(p, false) ∧ ¬(∃(kind : 𝟙 → Prop) . ∀(t : 𝔹) . describes(p, t) ↔ kind(concept(t)))
~~~

**范围**　单一概念是构造的输入，起到检验分类推论的作用。

## 力、质量和加速度之间的规律联系

[第一章第 37–38 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=49>)

> force and mass

若先把力和质量的全部规律性联系撤掉，很难交代凭什么说已经有了这两个牛顿力学概念。布兰顿借此说明概念同可在假设下使用的规则的关系。

### 3773

例证　[`accelerationRule`](../../PhilosophyLean/Brandom.lean#L601)

若一切情形的合力都等于质量乘加速度，则任取两种情形，只要合力相同，质量相同且为正，加速度也相同。

~~~text
∀(W : 𝒰) (force, mass, accel : W → ℕ) . (∀(w : W) . force(w) = mass(w) · accel(w)) ⟶ (∀(s, t : W) . 0 < mass(s) ⟶ force(s) = force(t) ⟶ mass(s) = mass(t) ⟶ accel(s) = accel(t))
~~~

**范围**　量取自然数，固定方向。先承认方程才能这样计算，计算本身没有规定概念同一的条件。

### 3948

辅助引理　[`degenerateEquation`](../../PhilosophyLean/Brandom.lean#L609)

两个不同数同乘零可以相等。

~~~text
∃(a, b : ℕ) . a ≠ b ∧ 0 · a = 0 · b
~~~

**范围**　说明上一项的消去步骤用了正质量。没有给零质量物体作物理解释。

## 贴标签的合宜性与描述的推论后果

[第一章第 41–43 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=53>)

> mislabeling

布兰顿列出实际引发、倾向引发、理当引发标签的情形。到第三种才有条件讲错贴。描述还在于用了这一说法，接着哪些说法随之可用，改变假设又能保留哪些后果。

### 3775

推论　[`disposition_test`](../../PhilosophyLean/Brandom.lean#L344)

若每次实际反应都体现倾向，以倾向作准便找不到错贴。只要有过一次反应，就能构造使之算错的另一判准。

~~~text
∀(S : 𝒰) (react, prone : S → Prop) . (∀(s : S) . react(s) ⟶ prone(s)) ⟶ (∃(s : S) . react(s)) ⟶ ¬mislabels(react, prone) ∧ (∃(proper : S → Prop) . mislabels(react, proper))
~~~

**范围**　新判准直接排除那个实例，未说明实际规范怎么选。

### 3776

反例　[`upstreamGap`](../../PhilosophyLean/Brandom.lean#L246)

两个词各有应用入口，也都可以追问。即使限定推论关系至少有一步且没有从一个词回到自身的单步，仍不存在一种办法能只凭入口和追问资料还原每一种这样的推论关系。

~~~text
¬(∃(decode : (𝔹 → 𝔹 → Prop) → (𝔹 → Prop) → 𝔹 → 𝔹 → Prop) . ∀(input : 𝔹 → 𝔹 → Prop) (due : 𝔹 → Prop) (step : 𝔹 → 𝔹 → Prop) . (∀(a : 𝔹) . ∃(x : 𝔹) . input(x, a)) ⟶ (∀(a : 𝔹) . due(a)) ⟶ (∀(a, b : 𝔹) . step(a, b) ⟶ a ≠ b) ⟶ (∃(a, b : 𝔹) . step(a, b)) ⟶ (∀(a, b : 𝔹) . decode(input, due, a, b) ↔ step(a, b)))
~~~

**范围**　把唯一一步反过来，入口与追问表保持原样。模型允许这样单独变更推论。

### 3777

反例　[`robustness_extra`](../../PhilosophyLean/Brandom.lean#L352)

当下能从甲推到乙，未必有一条各步在所有指定条件下都获准的路径。

~~~text
∃(good : 𝔹 → 𝔹 → 𝔹 → Prop) . Chain(good(true), true, false) ∧ ¬Chain(λ(x, y : 𝔹) . ∀(c : 𝔹) . good(c, x, y), true, false)
~~~

**范围**　另一条件下连第一步都走不出。检验哪些改变须另行指定。

### 3778

推论　[`widerMastery`](../../PhilosophyLean/Brandom.lean#L429)

老手包含新手的每一步，又能从新手封闭的范围内走出去，则老手保留新手的全部有限路径，并多出至少一对可连通的起终点。

~~~text
∀(C : 𝒰) (novice, expert : C → C → Prop) (a, b : C) . (∀(x, y : C) . novice(x, y) ⟶ expert(x, y)) ⟶ (∀(field : C → Prop) . closedUnder(field, novice) ⟶ field(a) ⟶ ¬field(b) ⟶ expert(a, b) ⟶ (∀(x, y : C) . Chain(novice, x, y) ⟶ Chain(expert, x, y)) ∧ (∃(x, y : C) . Chain(expert, x, y) ∧ ¬Chain(novice, x, y)))
~~~

**范围**　模型按能推出哪些结论来比较掌握程度。给旧结论加条捷径未必增加可达点。

## 用一套词汇说明另一套词汇的实践

[第一章第 48–50 页，图 1.1](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=61>)

> Figure 1.1

若明说实践的词汇能充分规定一组能力，而具备这些能力就足以使用另一套词汇，二者有了经实践连起来的语义关系。下列重构只取单前提推论，将前后内容配成有序对。

### 3947

辅助引理　[`translate`](../../PhilosophyLean/Brandom.lean#L265)

第一种实践许可的每一步在第二种都可走，则任何有限推论链也可逐步照走。

~~~text
∀(C : 𝒰) (s, t : C → C → Prop) . (∀(x, y : C) . s(x, y) ⟶ t(x, y)) ⟶ (∀(x, y : C) . Chain(s, x, y) ⟶ Chain(t, x, y))
~~~

**范围**　不要求第二种的步骤反过来都有对应项。

### 3780

推论　[`explicate`](../../PhilosophyLean/Brandom.lean#L273)

表中各对都有实际许可，每步许可也都入表，循表与实际推论能连通的起终点完全相同。

~~~text
∀(C : 𝒰) (step : C → C → Prop) (text : C × C → Prop) . (∀(x, y : C) . text(⟨x, y⟩) ⟶ step(x, y)) ⟶ (∀(x, y : C) . step(x, y) ⟶ text(⟨x, y⟩)) ⟶ (∀(x, y : C) . Chain(says(text), x, y) ↔ Chain(step, x, y))
~~~

**范围**　比较正长度有限链，单步双向符合已当前提。

### 3781

推论　[`ruleBook`](../../PhilosophyLean/Brandom.lean#L281)

任给许可关系，都有一张表使有限链的起终点同原来完全相符。

~~~text
∀(C : 𝒰) (step : C → C → Prop) . ∃(text : C × C → Prop) . ∀(x, y : C) . Chain(says(text), x, y) ↔ Chain(step, x, y)
~~~

**范围**　直接以关系自身定义表。容许任意集合，表可能写不完。

### 3782

推论　[`statedChallenge`](../../PhilosophyLean/Brandom.lean#L286)

若各步传递承诺与资格，承诺都须应答，可取一张保留路径的表，使从承诺起步查出的间接结论也须应答。

~~~text
∀(C : 𝒰) (s : Score(C)) (due : C → Prop) . (∀(x : C) . committed(s, x) ⟶ due(x)) ⟶ (∀(step : C → C → Prop) . (∀(x, y : C) . step(x, y) ⟶ licenses(s, x, y)) ⟶ (∃(text : C × C → Prop) . (∀(x, y : C) . Chain(says(text), x, y) ↔ Chain(step, x, y)) ∧ (∀(x, y : C) . committed(s, x) ⟶ Chain(says(text), x, y) ⟶ due(y))))
~~~

**范围**　接用导言的责任条件。生成表之前就已指定各步的许可。

## 从判断实质推论到说出条件句

[第一章第 50–53 页，图 1.2–3](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=63>)

> Figure 1.2

布兰顿建议，已经能够分辨实质推论好坏，就可按此承担相应条件句。第 52 页还说明承担条件句的后果。以下先查把判断写成条件句这一步。

### 3783

概念与条件　[`conditional_entry`](../../PhilosophyLean/Brandom.lean#L377)

条件句入表当且仅当其前后项在待查清单内，且主体明确认可这条推论。

~~~text
∀(C : 𝒰) (judge : C → C → Option(𝔹)) (work : List(C × C)) (x, y : C) . ⟨x, y⟩ ∈ writeConditionals(judge, work) ↔ ⟨x, y⟩ ∈ work ∧ judge(x, y) = some(true)
~~~

**范围**　清单、逐条读写和三种答复由模型提供。拒绝与未判断都不入表。

### 3784

推论　[`elaborated_paths`](../../PhilosophyLean/Brandom.lean#L403)

按写出的条件句接成路径，恰好能还原清单内获认可的步骤接成的路径。

~~~text
∀(C : 𝒰) (judge : C → C → Option(𝔹)) (work : List(C × C)) (x, y : C) . Chain(says(λ(p : C × C) . p ∈ writeConditionals(judge, work)), x, y) ↔ Chain(λ(a, b : C) . ⟨a, b⟩ ∈ work ∧ judge(a, b) = some(true), x, y)
~~~

**范围**　逐步都有清单限制。观察报告等其他经验能力不在此路径里。

### 3785

例证　[`fallible_articulation`](../../PhilosophyLean/Brandom.lean#L411)

主体把不合格的推论判好，对合格的那条未表态，写出的表收了前者却漏掉后者。

~~~text
[j : 𝔹 → 𝔹 → Option(𝔹) ≔ λ(a, x : 𝔹) . if a = true then some(true) else none] [w : List(𝔹 × 𝔹) ≔ ⟨true, false⟩ ∷ ⟨false, true⟩ ∷ []] [good : 𝔹 → 𝔹 → Prop ≔ λ(a, b : 𝔹) . a = false ∧ b = true] (⟨true, false⟩ ∈ writeConditionals(j, w) ∧ ¬good(true, false)) ∧ good(false, true) ∧ ¬(⟨false, true⟩ ∈ writeConditionals(j, w))
~~~

**范围**　另外给定合格标准，才看出照实记录主体所认与记录正确规则的距离。

## 在不同假设下复查推论

[第一章第 42–45、51–55 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=57>)

> subjunctive robustness

能支持解释的推论还得经得住有关的反事实变化。下列模型把需要复查的场合列出来，检验从有限次答复说到所有场合所需的条件。

### 3779

概念与条件　[`tested_correct`](../../PhilosophyLean/Brandom.lean#L445)

一项推论通过清单检验当且仅当每个列入场合都明确认可。

~~~text
∀(C, S : 𝒰) (judge : S → C → C → Option(𝔹)) (sample : List(S)) (p, q : C) . tested(judge, sample, p, q) = true ↔ (∀(s : S) . s ∈ sample ⟶ judge(s, p, q) = some(true))
~~~

**范围**　空清单也返回通过，有待判断则不能通过。

### 3786

推论　[`write_tests`](../../PhilosophyLean/Brandom.lean#L452)

先合并各场合答复再写条件句，一条入表当且仅当它在候选清单且每个测试场合都认可。

~~~text
∀(C, S : 𝒰) (judge : S → C → C → Option(𝔹)) (sample : List(S)) (work : List(C × C)) (p, q : C) . ⟨p, q⟩ ∈ writeConditionals(λ(a, b : C) . some(tested(judge, sample, a, b)), work) ↔ ⟨p, q⟩ ∈ work ∧ (∀(s : S) . s ∈ sample ⟶ judge(s, p, q) = some(true))
~~~

**范围**　取合取作为合并办法。它不会给出未过关的原因。

### 3787

推论　[`robust_readout`](../../PhilosophyLean/Brandom.lean#L461)

若答复可以任意分布，有办法只看记录就总能判定全域认可，当且仅当清单覆盖所有场合。

~~~text
∀(S : 𝒰) (sample : List(S)) . (∃(read : List(Option(𝔹)) → Prop) . ∀(j : S → Option(𝔹)) . read(map(j, sample)) ↔ (∀(s : S) . j(s) = some(true))) ↔ (∀(s : S) . s ∈ sample)
~~~

**范围**　任一漏项都可单独改成拒绝而保持记录不变。

### 3774

推论　[`representativeTests`](../../PhilosophyLean/Brandom.lean#L615)

若每类都有样本且同类对每条推论判断相同，则入表当且仅当列为候选且所有场合都认可。

~~~text
∀(X, W, C : 𝒰) (kind : W → X) (judge : W → C → C → Option(𝔹)) (sample : List(W)) (work : List(C × C)) . (∀(w : W) . ∃(v : W) . v ∈ sample ∧ kind(w) = kind(v)) ⟶ (∀(w, v : W) . kind(w) = kind(v) ⟶ (∀(p, q : C) . judge(w, p, q) = judge(v, p, q))) ⟶ (∀(p, q : C) . ⟨p, q⟩ ∈ writeConditionals(λ(a, b : C) . some(tested(judge, sample, a, b)), work) ↔ ⟨p, q⟩ ∈ work ∧ (∀(w : W) . judge(w, p, q) = some(true)))
~~~

**范围**　只测代表就够用，靠的是对未测者也成立的类内一致条件。

## 科学图景与规范词汇的规定用途

[第一章第 56–58 页、第 91 页注 57 及第 94 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=70>)

> prescriptively

第 58 页从规范词汇的规定用途讨论只陈述科学图景的一套词汇能否构成自立的言说实践。第 91 页注 57 说有描述词汇就得有规范词能明说的现象，明用这些词还须另讲。

### 3788

推论　[`scienceNeedsMore`](../../PhilosophyLean/Brandom.lean#L633)

假定自立实践都实际使用某个规定性表达，且这类用途在狭义描述之外，则仅含描述的科学词汇不能自立，每个自立实践都另有用法。

~~~text
∀(T : 𝒰) (p : Use(T)) (prescribes, sci : T → Prop) . (∀(t : T) . sci(t) ⟶ describes(p, t)) ⟶ (∀(t : T) . prescribes(t) ⟶ ¬describes(p, t)) ⟶ (∀(adp : (T → Prop) → Prop) . (∀(v : T → Prop) . adp(v) ⟶ (∃(t : T) . v(t) ∧ prescribes(t))) ⟶ ¬adp(sci) ∧ (∀(v : T → Prop) . adp(v) ⟶ (∃(t : T) . v(t) ∧ ¬sci(t))))
~~~

**范围**　实际使用规定性表达这个前提强于注 57 的条件。狭义描述也只限定所述图景。

## 从理论推定到直接观察

[第一章第 59–62 页，冥王星例](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=72>)

> Pluto

望远镜的进步改变了认识冥王星的途径。能在直接观察到以前就指称它，给理论项留下位置。要把日常词的所指一一安放进科学图景，还得检查这张对应表。

### 3789

例证　[`changingAccess`](../../PhilosophyLean/Brandom.lean#L652)

一个理论词在可观察前后所指不变，另一个始终可观察的日常对象却始终没有与之同指的科学词。

~~~text
∃(refer : 𝔹 → 𝟙 → 𝔹) (observable : 𝔹 → 𝔹 → Prop) . (∀(t : 𝔹) . refer(t, ⋆) = true) ∧ ¬observable(false, refer(false, ⋆)) ∧ observable(true, refer(true, ⋆)) ∧ (∀(t : 𝔹) . observable(t, false)) ∧ (∀(t : 𝔹) . ¬imageCoverage(λ(b : 𝔹) . b, refer(t)))
~~~

**范围**　科学词只给了一个，日常词给了两个。考察的是两个主张之间的推论。

## 鲍勃·迪伦和鲍勃·齐默尔曼

[第一章第 63–64 页，例 1–5](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=75>)

> Zimmerman

身高陈述容许换用这两个名字。若把歌曲作者的说法嵌进关于相信和怀疑的长句，认得一个名字未必认得另一个。

### 3790

概念与条件　[`transparentFrame`](../../PhilosophyLean/Brandom.lean#L666)

同指词换入句框总保真，当且仅当句框真值可由所指对象的某个谓词给出。

~~~text
∀(T, O : 𝒰) (ref : T → O) (frame : T → Prop) . (∀(a, b : T) . ref(a) = ref(b) ⟶ (frame(a) ↔ frame(b))) ↔ (∃(property : O → Prop) . ∀(t : T) . frame(t) ↔ property(ref(t)))
~~~

**范围**　谓词可直接取使句框成立的词的所指集合，未必有现成语词表达它。

### 3791

反例　[`nameSensitiveFrame`](../../PhilosophyLean/Brandom.lean#L673)

两名同指，唯一信念情形只认第一个名字。相信前者可推出相信前者，换掉后一个位置便失败，整个测试无法只靠所指判定。

~~~text
∃(ref : 𝔹 → 𝟙) (believes : 𝟙 → 𝔹 → Prop) . ref(true) = ref(false) ∧ (∀(i : 𝟙) . believes(i, true) ⟶ believes(i, true)) ∧ ¬(∀(i : 𝟙) . believes(i, true) ⟶ believes(i, false)) ∧ ¬(∃(p : 𝟙 → Prop) . ∀(t : 𝔹) . (∀(i : 𝟙) . believes(i, true) ⟶ believes(i, t)) ↔ p(ref(t)))
~~~

**范围**　只取嵌入句中的信念蕴含，没有解释外一层「从未有人怀疑」。

## 铁块的质量带来的推论

[第一章第 65–68 页，例 6–9，参看第六章第 226–228 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=79>)

> 1 Newton

把铁块说成一千克，就连带说到施加一牛顿的力会产生怎样的加速度。要由这种承诺反查一处资料够不够判定质量，关键在于固定资料后还容许什么变化。

### 3792

反例　[`consequenceGap`](../../PhilosophyLean/Brandom.lean#L693)

令第一事实就是适用条件，两项事实的析取是必要后果。后果有时随第二项变，适用性却完全由第一项决定。

~~~text
∃(p, q : 𝔹 × 𝔹 → Prop) . (∀(w : 𝔹 × 𝔹) . p(w) ⟶ q(w)) ∧ (∃(w : 𝔹 × 𝔹) . p(w)) ∧ (∃(w : 𝔹 × 𝔹) . ¬q(w)) ∧ localAt(π₁, p) ∧ ¬localAt(π₁, q)
~~~

**范围**　第二项能改变析取真值的地方恰是第一项不成立的地方。

### 3793

推论　[`lossOfLocality`](../../PhilosophyLean/Brandom.lean#L706)

若适用必有某后果，却能从一次实际适用出发，固定所给资料而使后果失效，就无法只凭这些资料判定适用。

~~~text
∀(X, W : 𝒰) (data : W → X) (p, q : W → Prop) . (∀(s : W) . p(s) ⟶ q(s)) ⟶ (∃(s, t : W) . p(s) ∧ data(s) = data(t) ∧ ¬q(t)) ⟶ ¬(∃(d : X → Prop) . ∀(s : W) . p(s) ↔ d(data(s)))
~~~

**范围**　反例必须从适用处起步。物理规律是否允许这对变化仍待逐例说明。

## 恰有原物所缺全部性质的对象

[第一章第 68–70 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=81>)

> converse of an object

一千克的物体既没有五千克的质量，也没有十千克的质量。若让反项具有原物所缺的一切性质，它就得同时有这两个互斥的质量。布兰顿借此说明确定性质之间的排斥。

### 3794

推论　[`excludedPair`](../../PhilosophyLean/Brandom.lean#L719)

某物同时缺少两项彼此排斥的性质，就不存在恰好具有它所缺全部性质的对象。

~~~text
∀(T, O : 𝒰) (has : O → T → Prop) (a : O) (r, s : T) . ¬has(a, r) ⟶ ¬has(a, s) ⟶ (∀(x : O) . has(x, r) ⟶ ¬has(x, s)) ⟶ ¬(∃(b : O) . converseOf(has, a, b))
~~~

**范围**　反证只用到补入缺项，连不得保留原性质这一半都不必用。

### 3795

例证　[`twoAlternatives`](../../PhilosophyLean/Brandom.lean#L728)

只有两种互斥取值时，各对象都有反项。

~~~text
(∀(x : 𝔹) . x = true ⟶ ¬(x = false)) ∧ (∀(a : 𝔹) . ∃(b : 𝔹) . converseOf(λ(x, k : 𝔹) . x = k, a, b))
~~~

**范围**　性质只是取这个值或那个值。原物至多缺一项，质量例所用的成对缺失没有出现。

### 3949

推论　[`freeCombinations`](../../PhilosophyLean/Brandom.lean#L737)

给每种性质组合都配一个恰好实现它的对象，即可为任意对象找到反项。

~~~text
∀(T, O : 𝒰) (has : O → T → Prop) . (∀(p : T → Prop) . ∃(x : O) . ∀(k : T) . has(x, k) ↔ p(k)) ⟶ (∀(a : O) . ∃(b : O) . converseOf(has, a, b))
~~~

**范围**　取其全部性质的补集。这个充分条件涉及整组实现，两两可实现仍不足。

## 中毒前已服解毒剂

[第一章第 71–73 页，例 10–11，参看第 97–98 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=84>)

> antidote

摄入毒物会受害，添上已给解毒剂后就可能得出别的结果。用「其他条件相同」标出可被推翻的性质，尚未列出所有干预。以下另按给定次序选取最常规的前件实例。

### 3796

例证　[`defeater`](../../PhilosophyLean/Brandom.lean#L767)

原先入选的情形都支持后件，增添前提再选则都支持其否定，并且不能保留原后件。

~~~text
∃(rank : 𝔹 → ℕ) (a, e, q : 𝔹 → Prop) . (∃(w : 𝔹) . selected(rank, a, w)) ∧ (∃(w : 𝔹) . selected(rank, λ(z : 𝔹) . a(z) ∧ e(z), w)) ∧ ordinarily(rank, a, q) ∧ ordinarily(rank, λ(z : 𝔹) . a(z) ∧ e(z), λ(w : 𝔹) . ¬q(w)) ∧ ¬ordinarily(rank, λ(z : 𝔹) . a(z) ∧ e(z), q)
~~~

**范围**　两次都确有入选者。取正常程度最高者是重构的求值办法。

### 3797

推论　[`strengtheningCriterion`](../../PhilosophyLean/Brandom.lean#L760)

次序固定时，添加前提能保持任意后件，当且仅当新入选的场合全是旧入选者。

~~~text
∀(W : 𝒰) (rank : W → ℕ) (a, e : W → Prop) . (∀(q : W → Prop) . ordinarily(rank, a, q) ⟶ ordinarily(rank, λ(w : W) . a(w) ∧ e(w), q)) ↔ (∀(w : W) . selected(rank, λ(z : W) . a(z) ∧ e(z), w) ⟶ selected(rank, a, w))
~~~

**范围**　必要性把原入选范围本身当后件，故需能表达它。

## 往返的旅客与当选总统的人

[第一章第 74–77 页，例 15–23](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=87>)

> round-trip

布兰顿去程回程各计一名旅客，若根本没有乘机，这个人仍在。以当选职务描述奥巴马时，换一种选举结果又可能换掉描述所指的人。两例要分别查计数方法和模态语句的读法。

### 3798

推论　[`twoPassengers`](../../PhilosophyLean/Brandom.lean#L791)

去程与回程旅客既然算作两个，就不能都严格同一于那位乘机人。

~~~text
∀(O : 𝒰) (out, back, person : O) . out ≠ back ⟶ ¬(out = person ∧ back = person)
~~~

**范围**　由传递性只排除两式合取。逐一排除还用到未乘机时的持续条件。

### 3799

例证　[`officeDeDicto`](../../PhilosophyLean/Brandom.lean#L797)

现实中姓名与职务同指。让职务逐情形选出胜选者，姓名总指原人，则每次任职者都胜选，原人却可能落选。固定实际所指后两说重新一致。

~~~text
∃(person, office : 𝔹 → 𝔹) (won : 𝔹 → 𝔹 → Prop) . person(true) = office(true) ∧ (∀(w : 𝔹) . person(w) = person(true)) ∧ (∀(w : 𝔹) . won(w, office(w))) ∧ (∃(w : 𝔹) . ¬won(w, person(w))) ∧ (∀(w : 𝔹) . won(w, office(true)) ↔ won(w, person(true)))
~~~

**范围**　检验例 20–22。第 76 页例 23 前后的任次标注不参与模型。

### 3800

推论　[`localCriterion`](../../PhilosophyLean/Brandom.lean#L808)

若两种判准确实都在检查各自所指是否延续，在当前个案上对同一后续候选一肯定一否定，就能断定两所指不同。

~~~text
∀(W, O, X : 𝒰) (a, b : X → O) (continues : W → O → Prop) (sameA, sameB : X → W → Prop) . (∀(x : X) (w : W) . sameA(x, w) ↔ continues(w, a(x))) ⟶ (∀(x : X) (w : W) . sameB(x, w) ↔ continues(w, b(x))) ⟶ (∀(x : X) . (∃(w : W) . sameA(x, w) ∧ ¬sameB(x, w)) ⟶ a(x) ≠ b(x))
~~~

**范围**　借同一个延续关系连接判准。全局上分类不同未必给每个个案提供这个见证。

### 3801

例证　[`mixedTransparency`](../../PhilosophyLean/Brandom.lean#L820)

两套句框都不能只看当前所记事实。一套读所指与别处事实，能分辨对象且容许同指替换。另一套读名称的另一位，替换失败。

~~~text
∃(ref : 𝔹 × 𝔹 → 𝔹) (frame : 𝔹 → 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop) . (∀(k : 𝔹) (t : 𝔹 × 𝔹) . ¬localAt(π₁, frame(k, t))) ∧ (∀(w, a, b : 𝔹 × 𝔹) . ref(a) = ref(b) ⟶ (frame(true, a, w) ↔ frame(true, b, w))) ∧ (∃(w, a, b : 𝔹 × 𝔹) . ref(a) = ref(b) ∧ frame(false, a, w) ∧ ¬frame(false, b, w)) ∧ (∃(w, a, b : 𝔹 × 𝔹) . frame(true, a, w) ∧ ¬frame(true, b, w))
~~~

**范围**　把语词和场合各用两个坐标表示。区分对象性质和词项用法仍需语义根据。

## 部件换位以后

[第一章第 77–80 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=90>)

> rearrangement

部件还在，换一换排列，原物的功能就可能守不住。要说清股灾、抵押权在什么条件下仍成立，还会涉及其他社会规范。布兰顿据此考察日常描述与科学描述的同指要求。

### 3802

推论　[`brokenCoverage`](../../PhilosophyLean/Brandom.lean#L839)

给定一个日常词。若对每个科学候选词，都有一项性质为这个日常词的所指具有、其候选词的所指不具有，就无法给所有日常词配出同指的科学词。

~~~text
∀(O, K, M, S : 𝒰) (ordinary : M → O) (science : S → O) (feature : K → O → Prop) (m : M) . (∀(s : S) . ∃(k : K) . feature(k, ordinary(m)) ∧ ¬feature(k, science(s))) ⟶ ¬imageCoverage(ordinary, science)
~~~

**范围**　性质可以随候选变，但全部候选都必须检查到。

### 3803

推论　[`rearrangement`](../../PhilosophyLean/Brandom.lean#L849)

若换位总保留部件记录，至少一次却使功能丧失，功能就无法从这份记录中读出。

~~~text
∀(X, T : 𝒰) (parts : X → T) (reorder : X → X) (works : X → Prop) . (∀(x : X) . parts(reorder(x)) = parts(x)) ⟶ (∃(x : X) . works(x) ∧ ¬works(reorder(x))) ⟶ ¬(∃(q : T → Prop) . ∀(x : X) . works(x) ↔ q(parts(x)))
~~~

**范围**　记录若已包含排列和环境，换位未必还能保全记录。

## 隔壁桌上的番茄

[第一章第 82–83 页，例 25–26，参看第 84–87 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=94>)

> tomato

真走进屋看桌面，和只仿佛走进去看，后者还包括想象，未必都出现预期的红橙色表面。把条件句前件改成现象语言，可能连带改变它筛出的情形。

### 3805

反例　[`tomato`](../../PhilosophyLean/Brandom.lean#L906)

可以安排四种场合中的表象、察看和结果，使至少有一次实际察看，凡实际察看都有预期结果，却无法只凭是否似乎在看来选出一批场合，既收入所有实际察看又保证所选场合都有预期结果。

~~~text
∃(appearance : 𝔹 × 𝔹 → 𝔹) (visit, result : 𝔹 × 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . visit(x) ⟶ result(x)) ∧ (∃(x : 𝔹 × 𝔹) . visit(x)) ∧ ¬(∃(choose : 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . visit(x) ⟶ choose(appearance(x))) ∧ (∀(x : 𝔹 × 𝔹) . choose(appearance(x)) ⟶ result(x)))
~~~

**范围**　第一位相同、第二位有别的两个场合已够。存在实际察看一项也可由末项反推。若一次都没人察看，什么都不选就能同时满足两个全称条件。

### 3807

推论　[`antecedentCriterion`](../../PhilosophyLean/Brandom.lean#L919)

只按记录筛选，既须收入指定情形又须保证后件，当且仅当凡与指定情形记录相同的场合都满足后件。

~~~text
∀(W, X : 𝒰) (record : W → X) (mustInclude, acceptable : W → Prop) . (∃(select : X → Prop) . (∀(w : W) . mustInclude(w) ⟶ select(record(w))) ∧ (∀(w : W) . select(record(w)) ⟶ acceptable(w))) ↔ (∀(u, v : W) . mustInclude(u) ⟶ record(u) = record(v) ⟶ acceptable(v))
~~~

**范围**　直接收入各指定情形的记录就行。能在保留的词汇中说出这个筛选办法另有要求。

## 拉姆齐化以后的候选实现

[第一章第 80–85 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=96>)

> best realizers

把日常理论中待说明的项换成变量，再到科学词汇中找最合适的实现。只保留结构可能出现一批同样合格的赋值。这里按满足的要求比较候选者。

### 3804

推论　[`tiedRealizers`](../../PhilosophyLean/Brandom.lean#L864)

变换保留每项已满足的要求，又总能改动赋值，则任一最佳赋值都有另一个并列者。

~~~text
∀(X, K : 𝒰) (req : X → K → Prop) (shift : X → X) . (∀(x : X) (k : K) . req(x, k) ⟶ req(shift(x), k)) ⟶ (∀(x : X) . shift(x) ≠ x) ⟶ (∀(x : X) . best(req, x) ⟶ (∃(y : X) . y ≠ x ∧ best(req, y)))
~~~

**范围**　最佳指凡有候选满足的要求它全满足。前提没有保证最佳者存在。

### 3806

例证　[`ramsifiedPair`](../../PhilosophyLean/Brandom.lean#L873)

两个位置只要求取值不同，原序、互换都最佳。再给第一位指定真值，便只有原序最佳。

~~~text
[req : (𝔹 → 𝔹) → 𝟙 → Prop ≔ λ(f : 𝔹 → 𝔹) (x : 𝟙) . f(true) ≠ f(false)] [fixed : (𝔹 → 𝔹) → 𝔹 → Prop ≔ λ(f : 𝔹 → 𝔹) (k : 𝔹) . if k = true then f(true) ≠ f(false) else f(true) = true] (best(req, id) ∧ (∃(f : 𝔹 → 𝔹) . f ≠ id ∧ best(req, f))) ∧ best(fixed, id) ∧ (∀(f : 𝔹 → 𝔹) . best(fixed, f) ⟶ (∀(x : 𝔹) . f(x) = x))
~~~

**范围**　额外指定一位打破了对称。保留的科学词汇中如何确定这一位是应用时的条件。

## 从描述活动逐步说明其他用法

[第一章第 88–98 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=105>)

> pragmatics

布兰顿回到塞拉斯早年的纯语用学，考察能否从描述实践说明说话者怎样用范畴词。到结尾，他仍保留关于科学图景和日常图景关系的论证可被新理由修正这一点。

### 3808

推论　[`groundedUse`](../../PhilosophyLean/Brandom.lean#L936)

若每相邻层的用法资料都是前层资料的函数，那么沿任一有限链，末层也是起始层的函数。

~~~text
∀(W, X, T : 𝒰) (use : T → W → X) (step : T → T → Prop) . (∀(a, b : T) . step(a, b) ⟶ determines(use, a, b)) ⟶ (∀(a, b : T) . Chain(step, a, b) ⟶ determines(use, a, b))
~~~

**范围**　将各层资料编码到同一类型。怎样从经验实践展开每项能力须分别构造。

### 3809

反例　[`useWithoutCoverage`](../../PhilosophyLean/Brandom.lean#L949)

两层用法都随情形变，且上层完全取决于下层，仍能有日常所指没有相应的科学词。

~~~text
∃(use : 𝔹 → 𝔹 → 𝔹) (ordinary : 𝔹 → 𝔹) (science : 𝟙 → 𝔹) . determines(use, false, true) ∧ use(false, true) ≠ use(false, false) ∧ use(true, true) ≠ use(true, false) ∧ ¬imageCoverage(ordinary, science)
~~~

**范围**　例中用法关系和指称表可分别指定。由前者推出后者须给出连接两者的条件。

## 鹦鹉喊「红」与观察报告的条件

[第二章第 99–103 页，参看第 107 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=113>)

> parrot

鹦鹉也能在红物面前可靠地发出声音。观察者还把猩红当成说红的根据，把有色当成说红的后果，并承担据此作出报告的责任。布兰顿借此展开塞拉斯关于观察的两项条件。

### 3810

概念与条件　[`ascription_requires_reasons`](../../PhilosophyLean/Brandom.lean#L61)

模型中报告红，刺激就是红，发话者参与理由实践且认可此次所说的内容。

~~~text
∀(Stimulus : 𝒰) (r : Reporter(Stimulus)) (red : Stimulus → Prop) (x : Stimulus) . report(r, red, x) ⟶ red(x) ∧ inReasons(r) ∧ endorses(r, x)
~~~

**范围**　首项靠对所有刺激都恰好辨准的强定义。书中第 107 页只说一般可靠，现实报告可以失误。

### 3811

反例　[`no_acoustic_test`](../../PhilosophyLean/Brandom.lean#L67)

在红物前，即使已限于可靠辨别者，也没有只凭逐项声音反应就能判准谁作了红色报告的办法。

~~~text
∀(Stimulus : 𝒰) (red : Stimulus → Prop) (x : Stimulus) . red(x) ⟶ ¬(∃(test : (Stimulus → Prop) → Prop) . ∀(r : Reporter(Stimulus)) . reliable(r, red) ⟶ (test(soundsRed(r)) ↔ report(r, red, x)))
~~~

**范围**　观察者与鹦鹉反应表完全一样，参与理由实践和认可内容两项同时改变。

### 3945

推论　[`withheld_endorsement`](../../PhilosophyLean/Brandom.lean#L78)

给定可靠反应和红色刺激，发出红的声音却暂不认可这次判断，便没有作出此处定义的报告。

~~~text
∀(Stimulus : 𝒰) (r : Reporter(Stimulus)) (red : Stimulus → Prop) (x : Stimulus) . reliable(r, red) ⟶ red(x) ⟶ ¬endorses(r, x) ⟶ soundsRed(r, x) ∧ ¬report(r, red, x)
~~~

**范围**　保留了第一项能力。说「看起来红」还有说明发话姿态的作用。

## 报告的动作与报告的内容

[第二章第 103–105 页，第三章第 124–125 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=116>)

> Noninferential reports

观察报告可以直接作出，又能拿去作推论的前提。第 105 页甚至容许一个语言游戏中所有概念都有非推论用法。到了第三章，不能独立成局的是只作报告的那些活动。

### 3812

推论　[`noBareReporting`](../../PhilosophyLean/Brandom.lean#L981)

若许可的每项报告都可用作获准推论的前提，且至少允许一次报告，则许可的动作中必有推论。

~~~text
∀(C : 𝒰) (permitted : Move(C) → Prop) . hasConsequences(permitted) ⟶ (∃(p : C) . permitted(entry(p))) ⟶ ¬(∀(a : Move(C)) . permitted(a) ⟶ onlyEntries(a))
~~~

**范围**　有这种用法就够了，无须每次报告完马上推论。

### 3813

例证　[`reportableLanguage`](../../PhilosophyLean/Brandom.lean#L990)

两项内容都能直接报告，又可彼此推出。由这些内容组成的范围封闭，许可的动作却超出了直接报告。

~~~text
∃(permitted : Move(𝔹) → Prop) (step′ : 𝔹 → 𝔹 → Prop) . (∀(p : 𝔹) . permitted(entry(p))) ∧ (∀(p, q : 𝔹) . permitted(step(p, q)) ↔ step′(p, q)) ∧ (∀(p : 𝔹) . ∃(q : 𝔹) . q ≠ p ∧ step′(p, q) ∧ step′(q, p)) ∧ (∃(layer : 𝔹 → Prop) . (∀(p : 𝔹) . layer(p)) ∧ (∀(p : 𝔹) . layer(p) ⟶ permitted(entry(p))) ∧ closedUnder(layer, step′)) ∧ ¬(∀(a : Move(𝔹)) . permitted(a) ⟶ onlyEntries(a))
~~~

**范围**　区分每项都可报告和每次运用都在报告，后者会丢掉推论活动。

## 约翰在领带店学说「看着绿」

[第二章第 105–108 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=119>)

> electric lights

约翰在店内遇到平时会叫绿的领带，拿到日光下却认出是蓝的。他保留那种反应，暂缓断定它是绿色的。「看着绿」在此表露了反应倾向，布兰顿没有把它解释成报告一种内在倾向。

### 3814

反例　[`learningOrderGap`](../../PhilosophyLean/Brandom.lean#L1089)

可以排出两份时间表，一份先学实色再学显色，另一份顺序相反。单凭前一份无法确定学习必经的顺序。

~~~text
∃(learn : 𝔹 → 𝔹 → ℕ) . (∀(plan, c : 𝔹) . learn(plan, c) ≤ 1) ∧ learn(true, false) < learn(true, true) ∧ ¬(∀(plan : 𝔹) . learn(plan, false) ≤ learn(plan, true))
~~~

**范围**　日程表可写出，不保证反向学习在生活中行得通。第 106 页保留了进一步论证的任务。

### 3815

例证　[`shop`](../../PhilosophyLean/Brandom.lean#L1033)

可以在两种光照、两条领带的记录上作如下安排。日光下的肯定答复恰好对应绿色，既有肯定也有否定。一条领带在非日光下并不绿，却引出肯定，在日光下则得到否定。合看各次报告便不满足逐次可靠。

~~~text
∃(daylight, green, answer : 𝔹 × 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . daylight(x) ⟶ (answer(x) ↔ green(x))) ∧ (∃(x : 𝔹 × 𝔹) . daylight(x) ∧ answer(x)) ∧ (∃(x : 𝔹 × 𝔹) . daylight(x) ∧ ¬answer(x)) ∧ (∃(x, y : 𝔹 × 𝔹) . ¬daylight(x) ∧ daylight(y) ∧ π₂(x) = π₂(y) ∧ answer(x) ∧ ¬green(x) ∧ ¬answer(y)) ∧ ¬reliable(mk(answer, ⊤, answer), green)
~~~

**范围**　用第二坐标固定实色。日光下的双向无误是例子的加强条件。

### 3816

推论　[`looksTwice`](../../PhilosophyLean/Brandom.lean#L1025)

在给定范围内暂缓认可，反应倾向不变。对同一范围再做一遍，所承担内容也不再变。

~~~text
∀(C : 𝒰) (a : Performance(C)) (scope : C → Prop) . inclination(holdsBack(a, scope)) = inclination(a) ∧ (∀(c : C) . undertakes(holdsBack(holdsBack(a, scope), scope), c) ↔ undertakes(holdsBack(a, scope), c))
~~~

**范围**　只计算剩余的承诺，暂不认可没有转成承诺相反判断。

## 红苹果三句话中「看起来」的辖域

[第二章第 108–110 页，例 i–iii](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=121>)

> apple

「那苹果是红的」「那苹果看起来红」「仿佛那里有个红苹果」可以发自同一反应。否认有苹果便与前两句相冲突，否认红则只与第一句的承诺相冲突。这样取得的免错性也影响把话拿去当理由的可能。

### 3817

推论　[`noFoundation`](../../PhilosophyLean/Brandom.lean#L1053)

把所有内容的认可都悬置，便既无承担而错误的内容，也无可作推论链起点的已承担内容。

~~~text
∀(C : 𝒰) (a : Performance(C)) (actual : C → Prop) (infer : C → C → Prop) . [b : Performance(C) ≔ holdsBack(a, λ(x : C) . ⊤)] ¬(∃(p : C) . undertakes(b, p) ∧ ¬actual(p)) ∧ ¬(∃(p, q : C) . undertakes(b, p) ∧ Chain(infer, p, q))
~~~

**范围**　只论这一次发话保留下来的承诺。部分悬置还须另看作用域。

### 3818

例证　[`appleScopes`](../../PhilosophyLean/Brandom.lean#L1062)

三句保持相同倾向。第一句承担苹果存在和红，第二句只承担苹果存在，第三句两项都未承担。

~~~text
[full : Performance(𝔹) ≔ mk(λ(x : 𝔹) . ⊤, λ(x : 𝔹) . ⊤)] [quality : Performance(𝔹) ≔ holdsBack(full, λ(c : 𝔹) . c = true)] [whole : Performance(𝔹) ≔ holdsBack(full, λ(x : 𝔹) . ⊤)] (inclination(full) = inclination(quality) ∧ inclination(quality) = inclination(whole)) ∧ (undertakes(full, false) ∧ undertakes(quality, false) ∧ ¬undertakes(whole, false)) ∧ undertakes(full, true) ∧ ¬undertakes(quality, true) ∧ ¬undertakes(whole, true)
~~~

**范围**　只对照存在、颜色两个承诺。未承担存在仍可与真实有苹果相容。

### 3819

例证　[`genericLook`](../../PhilosophyLean/Brandom.lean#L1076)

每种候选情形都有唯一的具体色调，且总属给定二色之一，却没有一个色调通用于全部情形。

~~~text
∃(shade : 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . ∃(s : 𝔹) . shade(w, s) ∧ (∀(t : 𝔹) . shade(w, t) ⟶ t = s)) ∧ (∀(w : 𝔹) . shade(w, true) ∨ shade(w, false)) ∧ ¬(∃(s : 𝔹) . ∀(w : 𝔹) . shade(w, s))
~~~

**范围**　把泛称当作两个细类的析取。每处有定色与发话时指定哪一色所需的量词次序不同。

## 概念的掌握与承担推论后果的能力

[第二章第 111–113 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=125>)

> bank

从训练声响到用词，要学会许多应用前提和后果。布兰顿又借在银行签字说明社群如何把足够的能力算作可以承担责任，特地注明塞拉斯在《经验主义与心灵哲学》中未明说自己的这个解读。

### 3820

推论　[`oneWordInsufficient`](../../PhilosophyLean/Brandom.lean#L1100)

若每个已掌握概念都另需一项不同概念，且这些必要项也都掌握了，便没有只掌握一个概念的情形。

~~~text
∀(C : 𝒰) (mastered : C → Prop) (needs : C → C → Prop) . (∀(p : C) . mastered(p) ⟶ (∃(q : C) . q ≠ p ∧ needs(p, q))) ⟶ closedUnder(mastered, needs) ⟶ ¬(∃(p : C) . mastered(p) ∧ (∀(q : C) . mastered(q) ⟶ q = p))
~~~

**范围**　推断的是掌握范围，取得这些能力的先后仍开放。

### 3821

例证　[`recognitionNotSkill`](../../PhilosophyLean/Brandom.lean#L1110)

理解较深者未获承认，较浅者获承认时，任何仅按理解程度设置的统一下限都不能重现这个分配。

~~~text
∃(skill : 𝔹 → ℕ) (trusted : 𝔹 → Prop) . skill(false) < skill(true) ∧ trusted(false) ∧ ¬trusted(true) ∧ ¬(∃(k : ℕ) . ∀(x : 𝔹) . trusted(x) ↔ k ≤ skill(x))
~~~

**范围**　类比十七岁和二十二岁的签署者。社群怎样判断能力是否足够还未形式化。

## 云室里的粒子和弯钩形雾迹

[第二章第 114–116 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=127>)

> mu meson

受过训练的物理学家可以直接报告 μ 子，受到质疑时再指出雾迹。比手指小得多是报告粒子的推论后果，单说有这种雾迹则不带来这个后果。

### 3822

反例　[`trailAndParticle`](../../PhilosophyLean/Brandom.lean#L1148)

可使雾迹与粒子两种报告都在 true 情形触发、在 false 情形不触发。雾迹能给粒子报告提供理由，大小推论却只跟粒子走。因而光看触发表不能分出哪项有这个后果。

~~~text
∃(hit : 𝔹 → 𝔹 → Prop) (marksSmall : 𝔹 → Prop) (canDefend : 𝔹 → 𝔹 → Prop) . (∀(s : 𝔹) . hit(s, true) ↔ hit(s, false)) ∧ hit(true, true) ∧ ¬hit(false, true) ∧ canDefend(false, true) ∧ marksSmall(true) ∧ ¬marksSmall(false) ∧ ¬(∃(d : (𝔹 → Prop) → Prop) . ∀(c : 𝔹) . marksSmall(c) ↔ d(λ(s : 𝔹) . hit(s, c)))
~~~

**范围**　辩护关系单独给定。事后可辩护与报告当时是否经过推论各有条件。

## 单个概念取得观察用法

[第二章第 116–119 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=129>)

> RDRDs

有了理论概念以后可以再练习直接辨别。把这种分开掌握的可能推广到整套语言时，布兰顿转而检查交谈者怎样回应别人的话，继而考察推论上隔开的领域和陶片分类的训练。

### 3823

例证　[`localIndependence`](../../PhilosophyLean/Brandom.lean#L1131)

可给两个概念安排四种情形，每种都有某个概念可观察到。目标概念的直接反应和推论地位可分别有无。两项俱备时观察到它，只具其中任一项时都没有观察到它。

~~~text
∃(a : 𝔹 → 𝔹 → Ability(𝔹)) . (∀(i, j : 𝔹) . anchored(a(i, j))) ∧ (∀(i, j : 𝔹) . direct(a(i, j), true) ↔ i = true) ∧ (∀(i, j : 𝔹) . reasons(a(i, j), true) ↔ j = true) ∧ observes(a(true, true), true) ∧ ¬observes(a(true, false), true) ∧ ¬observes(a(false, true), true)
~~~

**范围**　四种能力分配是静态组合，未证明每种学习顺序都能实际实现。

### 3824

推论　[`conversationalAnchor`](../../PhilosophyLean/Brandom.lean#L1162)

若交谈至少有一项领会对方发话的反应，这些反应都直接发生又能进入理由实践，就有可观察概念，整套语言不会全由纯理论概念组成。

~~~text
∀(C : 𝒰) (a : Ability(C)) (uptake : C → Prop) . (∃(c : C) . uptake(c)) ⟶ (∀(c : C) . uptake(c) ⟶ reasons(a, c)) ⟶ (∀(c : C) . uptake(c) ⟶ direct(a, c)) ⟶ anchored(a) ∧ ¬(∀(c : C) . reasons(a, c) ⟶ ¬direct(a, c))
~~~

**范围**　从参与对话到具有非推论入口用的是显式前提。

### 3825

例证　[`insulatedRegion`](../../PhilosophyLean/Brandom.lean#L1173)

可安排四项内容，每项都能进入理由实践，也各有另一项同它互推。其中有的可作观察报告，有的不能直接辨别，任何不能直接辨别的项都没有通到可直接辨别项的有限推论链。

~~~text
∃(a : Ability(𝔹 × 𝔹)) (edge : 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop) . anchored(a) ∧ (∀(x : 𝔹 × 𝔹) . reasons(a, x)) ∧ (∀(x : 𝔹 × 𝔹) . ∃(y : 𝔹 × 𝔹) . y ≠ x ∧ edge(x, y) ∧ edge(y, x)) ∧ (∃(x : 𝔹 × 𝔹) . ¬direct(a, x)) ∧ (∀(x, y : 𝔹 × 𝔹) . ¬direct(a, x) ⟶ direct(a, y) ⟶ ¬Chain(edge, x, y))
~~~

**范围**　给的是推论隔离的可能结构。第 118 页布兰顿认为纯数学原则上仍可应用于经验对象。

## 把显色词或第二性质词当作基础

[第三章第 123–126、131 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=138>)

> looks-green

从约翰学会暂缓原有判断，可以说明为何只用「看起来」说不完这种实践。布兰顿接着考虑第二性质，明确列出把这个论证移过去还得做的工作。

### 3826

推论　[`appearanceDependence`](../../PhilosophyLean/Brandom.lean#L1212)

若每次应答都有一次同内容且未暂缓判断的应答，又有一次「看似如此」的用法，就有同一内容既能说「看似如此」，又能直陈「确是如此」。可作出的言语动作不会全属前一种。

~~~text
∀(W, C : 𝒰) (answer : W → C → Prop) (withhold : W → Prop) . (∀(w : W) (c : C) . answer(w, c) ⟶ (∃(v : W) . answer(v, c) ∧ ¬withhold(v))) ⟶ (∃(c : C) . shopMoves(answer, withhold, seems(c))) ⟶ (∃(c : C) . shopMoves(answer, withhold, seems(c)) ∧ shopMoves(answer, withhold, actual(c))) ∧ ¬(∀(m : Idiom(C)) . shopMoves(answer, withhold, m) ⟶ (∃(c : C) . m = seems(c)))
~~~

**范围**　未暂缓时，原应答自身即可作证。领带店例里，改用「看着绿」的那次应答暂缓了断定，同一内容的直陈便需另一个场合。

### 3827

反例　[`secondaryLimit`](../../PhilosophyLean/Brandom.lean#L1228)

在 none、some(false)、some(true) 三项中可令 some(true) 属于第二性质而 none 不属于。第二性质词与配有显相说法的词逐项重合，每个第二性质词都需要某个别项，且从它沿需要关系成链所达的各项都属第二性质。

~~~text
∃(quality, look : Option(𝔹) → Prop) (needs : Option(𝔹) → Option(𝔹) → Prop) . quality(some(true)) ∧ ¬quality(none) ∧ (∀(x : Option(𝔹)) . quality(x) ↔ look(x)) ∧ (∀(x : Option(𝔹)) . quality(x) ⟶ (∃(y : Option(𝔹)) . y ≠ x ∧ needs(x, y))) ∧ (∀(x, y : Option(𝔹)) . quality(x) ⟶ Chain(needs, x, y) ⟶ quality(y))
~~~

**范围**　还需找出掌握这种词汇所不可少、通到第一性质的联系。范围外的点本身不带这种联系。

## 苹果没有转过来的背面

[第三章第 127–131 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=140>)

> turn the apple

若把苹果转过来，切开，或者重新走进厨房，还会看到什么，参与说明眼前看到的是个持续存在的物体。换到仪表指针的例子，读数能看见，保证出现读数的条件还会用到装置的功能与材料。

### 3950

辅助引理　[`missingObservation`](../../PhilosophyLean/Brandom.lean#L1240)

两种情形留下相同记录，假如察看会见到什么却分开，记录先经任何编码再解读都无法判准两处。

~~~text
∀(W, X, Y : 𝒰) (record : W → X) (wouldSee : W → Prop) . (∃(u, v : W) . record(u) = record(v) ∧ wouldSee(u) ∧ ¬wouldSee(v)) ⟶ ¬(∃(encode : X → Y) (read : Y → Prop) . ∀(w : W) . wouldSee(w) ↔ read(encode(record(w))))
~~~

**范围**　反例须在记录完全相同处成立，增加资料后要重新检验。

### 3828

反例　[`unseenSide`](../../PhilosophyLean/Brandom.lean#L1251)

两条实际经验序列可以在每个自然数时刻都相符，而对未进行的观察给出不同结果。先把序列压到一个布尔值再判断也无济于事。

~~~text
∃(record : 𝔹 → ℕ → 𝔹) (wouldSee : 𝔹 → Prop) . (∀(n : ℕ) . record(true, n) = record(false, n)) ∧ ¬(∃(f : (ℕ → 𝔹) → 𝔹) (p : 𝔹 → Prop) . ∀(w : 𝔹) . wouldSee(w) ↔ p(f(record(w))))
~~~

**范围**　假设结果可独立指定。代码取无限序列，排除了仅因记录太短才有差别的解释。

### 3829

反例　[`antecedentStillNeeded`](../../PhilosophyLean/Brandom.lean#L1264)

后来的记录足以表示结果，准备条件又保证该结果，仍可能无法只用先前记录选中所有准备充分的场合并保证结果。

~~~text
∃(before, after : 𝔹 × 𝔹 → 𝔹) (ready, result : 𝔹 × 𝔹 → Prop) . (∃(q : 𝔹 → Prop) . ∀(w : 𝔹 × 𝔹) . result(w) ↔ q(after(w))) ∧ (∀(w : 𝔹 × 𝔹) . ready(w) ⟶ result(w)) ∧ ¬(∃(sel : 𝔹 → Prop) . (∀(w : 𝔹 × 𝔹) . ready(w) ⟶ sel(before(w))) ∧ (∀(w : 𝔹 × 𝔹) . sel(before(w)) ⟶ result(w)))
~~~

**范围**　把前后记录分作两个映射，检验还原后件可否顺带还原前件。

## 明说纯铜必然导电

[第三章第 134–140 页，参看第四章第 152–155 页、第五章第 186–190 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=148>)

> Pure copper

断言纯铜必然导电，实际认可从纯铜到导电的推论。布兰顿以晴空句作嵌入检验，指出说话时表现出的承诺与句子本身在条件句中带来的后果各有用途。

### 3830

反例　[`sharedAct`](../../PhilosophyLean/Brandom.lean#L1279)

描述和明说模态判断都要求认可推论，有时也确有明说，但仍可能有一次只作描述。

~~~text
∃(describe, modal, endorse : 𝔹 → Prop) . (∀(w : 𝔹) . describe(w) ⟶ endorse(w)) ∧ (∀(w : 𝔹) . modal(w) ⟶ endorse(w)) ∧ (∃(w : 𝔹) . modal(w)) ∧ (∃(w : 𝔹) . describe(w) ∧ ¬modal(w))
~~~

**范围**　模型让各处都认可该推论。共有一项要求不决定是否已经说出了模态句。

### 3831

例证　[`embedding`](../../PhilosophyLean/Brandom.lean#L1289)

可以使晴空排除下雨、诚实断言晴空者相信天晴。有一次确实天晴且说者这样断言，也确有下雨的时候，还可有一次天晴而说者并不相信天晴。

~~~text
∃(clear, raining, asserts, believes : 𝔹 × 𝔹 → Prop) . (∀(w : 𝔹 × 𝔹) . clear(w) ⟶ ¬raining(w)) ∧ (∀(w : 𝔹 × 𝔹) . asserts(w) ⟶ believes(w)) ∧ (∃(w : 𝔹 × 𝔹) . asserts(w) ∧ clear(w)) ∧ (∃(w : 𝔹 × 𝔹) . raining(w)) ∧ ¬(∀(w : 𝔹 × 𝔹) . clear(w) ⟶ believes(w))
~~~

**范围**　两个前件是天气状况与说话行为。此检验只取语境蕴涵的例子，没把模态句翻成对说话人的报告。

## 母狮还会追逐羚羊的条件

[第三章第 141–144 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=154>)

> antelope

改成星期二或远处甲虫多爬一点，不妨碍饥饿母狮追逐羚羊。心脏停跳就不同。布兰顿要求能作某些这类分辨，保留人会迟疑、会判错及究竟有哪些规律须经探究的余地。

### 3832

例证　[`partialJudgment`](../../PhilosophyLean/Brandom.lean#L1307)

三种变化分别获肯定、否定、暂未判断。只考第一和第三项并未通过，却没有一道明确判为否定。

~~~text
∃(j : Option(𝔹) → Option(𝔹)) . distinguishes(j) ∧ j(none) = none ∧ tested(λ(s : Option(𝔹)) (x, x′ : 𝟙) . j(s), some(true) ∷ none ∷ [], ⋆, ⋆) = false ∧ ¬(∃(s : Option(𝔹)) . s ∈ some(true) ∷ none ∷ [] ∧ j(s) = some(false))
~~~

**范围**　检验要求全部肯定，故一次空白已足以使它失败。

### 3833

反例　[`someDiscrimination`](../../PhilosophyLean/Brandom.lean#L1355)

在对三项的回答中至少有一项肯定、一项否定，允许有空白。不存在一种读法，总能只凭指定的前两项回答判定第三项是否获肯定。

~~~text
¬(∃(read : List(Option(𝔹)) → Prop) . ∀(j : Option(𝔹) → Option(𝔹)) . distinguishes(j) ⟶ (read(map(j, some(true) ∷ some(false) ∷ [])) ↔ j(none) = some(true)))
~~~

**范围**　反例取两位判断者在头两项一同肯定第一项、否定第二项，在第三项分别认可与拒绝。条件本身允许第三项提供那一次肯定或否定。

### 3834

推论　[`twoRegisters`](../../PhilosophyLean/Brandom.lean#L1323)

若承诺和资格关系各可判定，分开列表就能在候选清单上各自还原这两种判断。

~~~text
∀(C : 𝒰) (promise, warrant : C → C → Prop) (inst : DecidableRel(promise)) (inst′ : DecidableRel(warrant)) (work : List(C × C)) (p, q : C) . ⟨p, q⟩ ∈ work ⟶ (⟨p, q⟩ ∈ recordScore(promise, work) ↔ promise(p, q)) ∧ (⟨p, q⟩ ∈ recordScore(warrant, work) ↔ warrant(p, q))
~~~

**范围**　用的是两个现成关系和第一章的记录程序。清单外的推论未作判断。

### 3836

辅助引理　[`restrict_scope`](../../PhilosophyLean/Brandom.lean#L88)

假如在大范围每个前提成立处结论也成立，缩到其任一子范围仍然成立。

~~~text
∀(W : 𝒰) (small, large, p, q : W → Prop) . (∀(w : W) . small(w) ⟶ large(w)) ⟶ stable(large, p, q) ⟶ stable(small, p, q)
~~~

**范围**　保持同一前后件，直接缩小检验范围。重新挑选最常规实例另有条件。

### 3835

反例　[`noFixedLaw`](../../PhilosophyLean/Brandom.lean#L1332)

每种实践都有一条候选规律处处成立，也有一条会失效，却没有同一条规律在所有实践都处处成立。

~~~text
∃(holds : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(practice : 𝔹) . ∃(law : 𝔹) . ∀(w : 𝔹) . holds(practice, law, w)) ∧ (∀(practice : 𝔹) . ∃(law, w : 𝔹) . ¬holds(practice, law, w)) ∧ ¬(∃(law : 𝔹) . ∀(practice, w : 𝔹) . holds(practice, law, w))
~~~

**范围**　区分框架中须有规律与具体是哪一条。布尔表只检验量词次序。

## 可能世界的可及关系

[第四章第 145–149 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=159>)

> accessibility

可能世界语义学可把模态运算写成对世界的量化。布兰顿指出，答复休谟的疑虑还涉及这些可能情形及其可及关系从何而来。

### 3837

例证　[`accessibilityMatters`](../../PhilosophyLean/Brandom.lean#L1376)

固定两处的事实。只可及自身时，从真前提到指定事实的推论在第一处稳定。两处互通时则不稳定。

~~~text
∃(base : 𝔹 → Prop) (r, s : 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . r(w, w) ∧ s(w, w)) ∧ stable(r(true), λ(x : 𝔹) . ⊤, base) ∧ ¬stable(s(true), λ(x : 𝔹) . ⊤, base)
~~~

**范围**　两种可及关系都自反，另一处恰有反例。运算开始前已须给出可及范围。

## 概念的内容与经验判断中的使用

[第四章第 150 页注 4 及第 150–153 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=162>)

> empirical judgments

按布兰顿的读法，塞拉斯把决定相关反事实句真值的规律放在特定概念的内容里，康德则从在经验判断中使用概念会承担什么讲起。把前者读成概念独自确定每一项实际判断，条件就更强。

### 3838

概念与条件　[`contentCriterion`](../../PhilosophyLean/Brandom.lean#L1556)

所有判断模式能按概念和假设查出，当且仅当使用同一概念的任意两次在每个假设上判断一致。

~~~text
∀(U, C, H : 𝒰) (term : U → C) (pattern : U → H → Prop) . (∃(law : C → H → Prop) . ∀(u : U) (h : H) . pattern(u, h) ↔ law(term(u), h)) ↔ (∀(u, v : U) . term(u) = term(v) ⟶ (∀(h : H) . pattern(u, h) ↔ pattern(v, h)))
~~~

**范围**　可以把实际肯定过的概念与假设组合收成一张表。判断者误判或另用辅助前提都会影响这项加强条件。

### 3839

反例　[`empiricalUse`](../../PhilosophyLean/Brandom.lean#L1568)

同一概念两次运用都保留一种变化，排除另一种，仍能在第三种上分歧，使概念本身无法确定全表。

~~~text
∃(term : 𝔹 → 𝟙) (pat : 𝔹 → Option(𝔹) → Prop) . (∀(u : 𝔹) . pat(u, some(true)) ∧ ¬pat(u, some(false))) ∧ ¬(∃(law : 𝟙 → Option(𝔹) → Prop) . ∀(u : 𝔹) (a : Option(𝔹)) . pat(u, a) ↔ law(term(u), a))
~~~

**范围**　分歧只用一个附加位置，前两处的共同规则保持不变。

## 从实践依赖到词汇预设

[第四章第 156–158 页，图 4.2–3](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=169>)

> Figure 4.2

图 4.2 从说看起来怎样的实践追到说事物怎样的能力。图 4.3 换用观察与推论。沿图推到词汇间的必要关系时，要留意箭头说的是足以使用还是缺之不可。

### 3840

反例　[`sufficientRoute`](../../PhilosophyLean/Brandom.lean#L1386)

一种训练路径足以教会说「看起来」，又要求足以说「是」的承担能力。即便确有受训者，还可给出会用前者却不用后者的配置。

~~~text
∃(looks, isClaim, trained, canCommit : 𝔹 → Prop) . (∀(x : 𝔹) . trained(x) ⟶ looks(x)) ∧ (∀(x : 𝔹) . trained(x) ⟶ canCommit(x)) ∧ (∀(x : 𝔹) . canCommit(x) ⟶ isClaim(x)) ∧ (∃(x : 𝔹) . trained(x)) ∧ ¬(∀(x : 𝔹) . looks(x) ⟶ isClaim(x))
~~~

**范围**　多出的一点未参加这套训练，只检验给定充分条件的推力，没有展示另一种可行教学法。

### 3841

推论　[`allRoutes`](../../PhilosophyLean/Brandom.lean#L1397)

若每个使用甲词汇者都经某条路径，每条路径又都需要足以使用乙的能力，则使用甲须能用乙。

~~~text
∀(W, P : 𝒰) (useA, useB : W → Prop) (route : P → W → Prop) (required : W → Prop) . (∀(w : W) . useA(w) ⟶ (∃(p : P) . route(p, w))) ⟶ (∀(p : P) (w : W) . route(p, w) ⟶ required(w)) ⟶ (∀(w : W) . required(w) ⟶ useB(w)) ⟶ (∀(w : W) . useA(w) ⟶ useB(w))
~~~

**范围**　从使用者找到一条路径需要覆盖条件。图上的必要性箭头从所需能力指向依赖它的实践。

## 口袋里的铜币

[第四章第 161–163 页，参看第 166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=174>)

> pocket

口袋中硬币恰好都是铜的，随手从中取一枚也会是铜的。把一枚银币先放进去再问就变了。即使偶然概括，也要看它支持的假设变化到哪里为止。

### 3842

推论　[`conditionalRange`](../../PhilosophyLean/Brandom.lean#L1407)

固定容许范围，前提为真处后件总真，当且仅当没有前真后假的容许情形。

~~~text
∀(W : 𝒰) (scope, p, q : W → Prop) (inst : DecidablePred(q)) . stable(scope, p, q) ↔ ¬(∃(w : W) . scope(w) ∧ p(w) ∧ ¬q(w))
~~~

**范围**　逆向从不可能有反例回到后件成立，使用后件可判定的条件。

### 3843

例证　[`coinRange`](../../PhilosophyLean/Brandom.lean#L1418)

口袋中两项都属铜，第三项不在袋中。限于袋内取样总得铜，扩大到全域就失败。

~~~text
∃(pocket, copper : Option(𝔹) → Prop) . pocket(some(true)) ∧ pocket(some(false)) ∧ ¬pocket(none) ∧ stable(pocket, λ(x : Option(𝔹)) . ⊤, copper) ∧ ¬stable(λ(x : Option(𝔹)) . ⊤, λ(x : Option(𝔹)) . ⊤, copper)
~~~

**范围**　给第三项指定非铜即可，没规定必须用银。

### 3844

例证　[`scope_matters`](../../PhilosophyLean/Brandom.lean#L92)

小范围内前提确有实例且稳定地带来后件，大范围含小范围却失去稳定性。

~~~text
∃(small, large, p, q : 𝔹 → Prop) . (∀(w : 𝔹) . small(w) ⟶ large(w)) ∧ (∃(w : 𝔹) . small(w) ∧ p(w)) ∧ stable(small, p, q) ∧ ¬stable(large, p, q)
~~~

**范围**　大小范围共用同一前提、后件。小范围中的成立有实例支撑。

## 火柴划着时的附带条件

[第四章第 163–165 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=176>)

> well-made match

划一根干燥完好的火柴，通常就会点燃。把「其他条件相同」补在话里，提醒还有使推论落空的干预。要拿这句话作检验，还得能独立辨认哪些变化要紧。

### 3845

反例　[`circularProviso`](../../PhilosophyLean/Brandom.lean#L1578)

把所有前真后假处排除在范围之外，任何推论都能通过。若确有反例，撤掉该限制便失败。

~~~text
∀(U : 𝒰) (a, b : U → Prop) (inst : DecidablePred(b)) . stable(λ(u : U) . ¬(a(u) ∧ ¬b(u)), a, b) ∧ ((∃(u : U) . a(u) ∧ ¬b(u)) ⟶ ¬stable(λ(x : U) . ⊤, a, b))
~~~

**范围**　按待检结论筛选场合，就失去了判别力。逆推后件用到可判定性。

### 3846

例证　[`localDefeat`](../../PhilosophyLean/Brandom.lean#L1471)

一条推论初始可用，添一项便失效，再添一项又恢复。另一条在任意增补清单下都保持。

~~~text
∃(good : 𝔹 → List(𝔹) → Prop) . good(true, []) ∧ ¬good(true, true ∷ []) ∧ good(true, false ∷ true ∷ []) ∧ (∀(changes : List(𝔹)) . good(false, changes))
~~~

**范围**　回到只有第一项的清单就再次失效。例子把改动列成清单，没有另设动态修订规则。

## 信念修订与推论的重查

[第四章第 165–166 页及第 166 页注 18，参看第五章第 191–193 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=178>)

> complementation

按每条新信念列出可能受损的推论，倒过来查每条推论有哪些可能使它失效的增补，再取补集，就得到实践中承认的稳定范围。注 18 用句长限制保证有限。以下直接给两份有限清单。

### 3847

概念与条件　[`reviewCorrect`](../../PhilosophyLean/Brandom.lean#L1434)

给定推论，待查表恰收录列出的、把它列作待查项的变化。保留表收录其余已列变化。

~~~text
∀(I, B : 𝒰) (inst : DecidableEq(I)) (candidates : B → List(I)) (changes : List(B)) (i : I) (b : B) . (b ∈ review(candidates, changes, i) ↔ b ∈ changes ∧ i ∈ candidates(b)) ∧ (b ∈ retain(candidates, changes, i) ↔ b ∈ changes ∧ ¬(i ∈ candidates(b)))
~~~

**范围**　检验的是成员资格，变化漏列时两表都不会出现。

### 3848

推论　[`transposeTwice`](../../PhilosophyLean/Brandom.lean#L1585)

在两份清单之间两次倒查取补，在每个列出的行上恢复原成员与给定列集的交集。

~~~text
∀(U, H : 𝒰) (inst : DecidableEq(U)) (inst′ : DecidableEq(H)) (t : U → List(H)) (us : List(U)) (hs : List(H)) (u : U) (h : H) . u ∈ us ⟶ (h ∈ retain(retain(t, us), hs, u) ↔ h ∈ hs ∧ h ∈ t(u))
~~~

**范围**　要求能判等。恢复的是限定范围内的成员，重复次数及顺序未在结论中。

### 3849

推论　[`safeRetention`](../../PhilosophyLean/Brandom.lean#L1442)

列出的变化中，所有实际失效都触发重查，当且仅当留在保留表内的组合无一失效。

~~~text
∀(I, B : 𝒰) (inst : DecidableEq(I)) (candidates : B → List(I)) (changes : List(B)) (fails : B → I → Prop) . (∀(b : B) . b ∈ changes ⟶ (∀(i : I) . fails(b, i) ⟶ i ∈ candidates(b))) ↔ (∀(i : I) (b : B) . b ∈ retain(candidates, changes, i) ⟶ ¬fails(b, i))
~~~

**范围**　实际失效由独立关系给出。表格换向本身不保证安全。

### 3850

例证　[`overcautious`](../../PhilosophyLean/Brandom.lean#L1455)

有真正失效的组合和获保留的组合，保留全都安全，仍有一项原可保持的组合被列入重查。

~~~text
∃(candidates : 𝔹 → List(𝔹)) (fails : 𝔹 → 𝔹 → Prop) . (∀(i, b : 𝔹) . b ∈ retain(candidates, true ∷ false ∷ [], i) ⟶ ¬fails(b, i)) ∧ (∃(b, i : 𝔹) . fails(b, i)) ∧ (∃(b, i : 𝔹) . b ∈ retain(candidates, true ∷ false ∷ [], i)) ∧ (∃(b, i : 𝔹) . b ∈ review(candidates, true ∷ false ∷ [], i) ∧ ¬fails(b, i))
~~~

**范围**　例中只有两条推论，两次变化。待查多于真正失效的是推论与变化组成的配对。

### 3851

反例　[`jointUpdate`](../../PhilosophyLean/Brandom.lean#L1593)

可以有两种判断，空背景下都成立，单独加入任一项也都成立，依次列入 true、false 两项后，第一种仍成立，第二种不成立。

~~~text
∃(a, b : List(𝔹) → Prop) . a([]) ∧ b([]) ∧ (∀(x : 𝔹) . a(x ∷ []) ∧ b(x ∷ [])) ∧ a(true ∷ false ∷ []) ∧ ¬b(true ∷ false ∷ [])
~~~

**范围**　要反映联合作用，可把组合另列或在已改变的背景下重查。

### 3852

推论　[`writeRetention`](../../PhilosophyLean/Brandom.lean#L1481)

将保留表接到条件句写入程序，一对前后项获写入当且仅当它和给定变化均已列出，且该变化没把这对列入待查。

~~~text
∀(B, C : 𝒰) (inst : DecidableEq(C)) (inst′ : DecidableEq(B)) (candidates : B → List(C × C)) (changes : List(B)) (work : List(C × C)) (b : B) (p, q : C) . ⟨p, q⟩ ∈ writeConditionals(λ(x, y : C) . some(decide(b ∈ retain(candidates, changes, ⟨x, y⟩))), work) ↔ ⟨p, q⟩ ∈ work ∧ b ∈ changes ∧ ¬(⟨p, q⟩ ∈ candidates(b))
~~~

**范围**　写出的是实践者所作区分。没列作潜在反例不保证客观上无反例。

## 从科达是狗推出科达是哺乳动物

[第四章第 166 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=178>)

> Coda

从科达是狗推出它是哺乳动物，可用排斥关系来讲。凡与它是哺乳动物相冲突的，也与它是狗相冲突。检验能否从排斥反推后承，取决于拿哪些内容来试。

### 3853

推论　[`incompatibilityInclusion`](../../PhilosophyLean/Brandom.lean#L1495)

把不相容读成无共同实例，p 的实例全属 q，当且仅当与 q 不相容的每项也都与 p 不相容。

~~~text
∀(W : 𝒰) (p, q : W → Prop) (inst : DecidablePred(q)) . (∀(w : W) . p(w) ⟶ q(w)) ↔ (∀(t : W → Prop) . incompatible(q, t) ⟶ incompatible(p, t))
~~~

**范围**　逆向能专取有 p 无 q 作为测试项，且 q 可判定。

### 3854

反例　[`restrictedTests`](../../PhilosophyLean/Brandom.lean#L1603)

可只取一个本身有实例的测试项，q 同它相斥，且只要 q 同它相斥，p 也同它相斥。与此同时，p 和 q 有共同实例，却并非每个 p 的实例都是 q 的实例。

~~~text
∃(p, q, test : Option(𝔹) → Prop) . (∃(w : Option(𝔹)) . p(w) ∧ q(w)) ∧ (∃(w : Option(𝔹)) . test(w)) ∧ incompatible(q, test) ∧ (incompatible(q, test) ⟶ incompatible(p, test)) ∧ ¬(∀(w : Option(𝔹)) . p(w) ⟶ q(w))
~~~

**范围**　那项测试本身有实例，问题在于它没有检出多出的这一处。

## 断言色样为红后承担的内容

[第四章第 169–172 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=181>)

> swatch

说色样是红的，就也该把有色记在承诺一边，即使说话者还没准备好这样答。追问凭什么这样说时，又要记他对哪项有资格。下面分别检验两种地位沿推论保留的条件。

### 3855

例证　[`scoreAndConduct`](../../PhilosophyLean/Brandom.lean#L1506)

只准备说前项，两项却都已承担。让前项有资格、后项没有，承诺虽传递，同时传递两项地位的条件就失败。

~~~text
∃(s : Score(𝔹)) (prepared : 𝔹 → Prop) . prepared(true) ∧ ¬prepared(false) ∧ committed(s, true) ∧ (committed(s, true) ⟶ committed(s, false)) ∧ ¬entitled(s, false) ∧ entitled(s, true) ∧ ¬licenses(s, true, false)
~~~

**范围**　未准备说有色取自原例，资格中断是另设的测试。

### 3946

辅助引理　[`successive_licenses`](../../PhilosophyLean/Brandom.lean#L109)

同一次记分中，甲至乙和乙至丙各自保留承诺与资格，甲至丙也各自保留。

~~~text
∀(P : 𝒰) (s : Score(P)) (p, q, r : P) . licenses(s, p, q) ⟶ licenses(s, q, r) ⟶ licenses(s, p, r)
~~~

**范围**　两个保留条件都是单向蕴涵，没有中途改记背景。

### 3856

例证　[`commitment_without_entitlement`](../../PhilosophyLean/Brandom.lean#L113)

即使两项保留条件都成立，起点和终点都已承担，仍可对终点没有资格。

~~~text
∃(s : Score(𝔹)) . licenses(s, true, false) ∧ committed(s, true) ∧ committed(s, false) ∧ ¬entitled(s, false)
~~~

**范围**　例中起点也没有资格，相应蕴涵无须提供任何正面根据。

### 3857

推论　[`breakInWarrant`](../../PhilosophyLean/Brandom.lean#L1615)

若每个许可步骤都保留承诺，各项有无资格可判，且有有限链由已有承诺和资格的起点通到无资格的终点，则终点仍有承诺，且至少有一个许可步骤从既有承诺又有资格的项通到无资格的项。

~~~text
∀(C : 𝒰) (s : Score(C)) (step : C → C → Prop) . (∀(a, b : C) . step(a, b) ⟶ committed(s, a) ⟶ committed(s, b)) ⟶ (∀(inst : DecidablePred(entitled(s))) (p, q : C) . Chain(step, p, q) ⟶ committed(s, p) ⟶ entitled(s, p) ⟶ ¬entitled(s, q) ⟶ committed(s, q) ∧ (∃(a, b : C) . step(a, b) ∧ committed(s, a) ∧ entitled(s, a) ∧ ¬entitled(s, b)))
~~~

**范围**　逐点须能判定资格。找出一步不保证那是唯一断处。

## 将对说话人的实际态度说出来

[第四章第 172–173 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=184>)

> scorekeeping

规范词汇让实践者直说某人承诺了什么，对什么有资格。布兰顿同时说明使用这种归属句时应怎样在实践中对待说话人。下列模型先查归属句须保留哪些资料。

### 3858

概念与条件　[`scoreSentence`](../../PhilosophyLean/Brandom.lean#L1525)

得到一条肯定归属句，当且仅当说话人、内容、地位三项对应，原来的实践答复为肯定。

~~~text
∀(P, I : 𝒰) (answer : P → I → Status → 𝔹) (w, x : P) (p, q : I) (k, l : Status) . verbalize(answer, w, p, k) = some(⟨x, ⟨q, l⟩⟩) ↔ w = x ∧ p = q ∧ k = l ∧ answer(x, q, l) = true
~~~

**范围**　把句子编码为三项全可识别的记录。没有分别编码拒绝和未表态。

### 3859

推论　[`eraseStatus`](../../PhilosophyLean/Brandom.lean#L1636)

去掉地位一栏后还能完全恢复两种归属，当且仅当对每人每项内容承诺和资格都同值。

~~~text
∀(U, C : 𝒰) (j : U → C → Status → Prop) . (∃(r : U → C → Prop) . ∀(u : U) (c : C) (k : Status) . j(u, c, k) ↔ r(u, c)) ↔ (∀(u : U) (c : C) . j(u, c, commitment) ↔ j(u, c, entitlement))
~~~

**范围**　只要有一次承担却无资格，同一行就需要给出两种答案。

## 相同辅助前提下的后果

[第五章第 174–178 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=189>)

> derivable

布兰顿采用麦克白对弗雷格概念文字的解读，把一般性记号同表达概念之间的必然联系放在一起。比较判断的推论后果时，可以逐组固定辅助前提，也可查某个范围内始终保留什么。

### 3860

推论　[`sameConsequences`](../../PhilosophyLean/Brandom.lean#L1659)

两判断在每组相同辅助前提下都有相同后果，当且仅当在任意范围内始终保留的后果都相同。

~~~text
∀(P, A, C : 𝒰) (out : C → A → P → Prop) (a, b : C) . (∀(h : A) (p : P) . out(a, h, p) ↔ out(b, h, p)) ↔ (∀(scope : A → Prop) (p : P) . (∀(h : A) . scope(h) ⟶ out(a, h, p)) ↔ (∀(h : A) . scope(h) ⟶ out(b, h, p)))
~~~

**范围**　逆向把每组辅助前提单独列成范围。这里重构推论判准，未解释弗雷格的全部记号。

## 长尾猴的警报

[第五章第 178–182 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=193>)

> vervet

蛇、鹰、豹引起不同叫声。布兰顿借猴群听到叫声后的反应说明，理解信号还要看它引向什么。把这一点用于描述概念，又涉及它在推论中的作用。

### 3861

例证　[`twoComponents`](../../PhilosophyLean/Brandom.lean#L1673)

每项都有适用场合和后果，仍可有两项适用条件相同而后果不同，也可后果相同而适用条件不同。

~~~text
∃(whenUse, thenDo : 𝔹 × 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . (∃(u : 𝔹) . whenUse(x, u)) ∧ (∃(v : 𝔹) . thenDo(x, v))) ∧ (∃(x, y : 𝔹 × 𝔹) (a : 𝔹) . whenUse(x) = whenUse(y) ∧ thenDo(x, a) ∧ ¬thenDo(y, a)) ∧ (∃(x, y : 𝔹 × 𝔹) (a : 𝔹) . thenDo(x) = thenDo(y) ∧ whenUse(x, a) ∧ ¬whenUse(y, a))
~~~

**范围**　以两位各记一面，容许自由组合。猴群例用来说明考察反应的意义。

## 物理必然性和先天根据

[第五章第 183–186 页，三命题](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=197>)

> triad

若物理必然性属于概念必然性，又必须靠经验确立，就不能再说概念必然性全都可以先天确立。布兰顿将放弃第三项同塞拉斯允许在探究中修订概念的立场联系起来。

### 3862

推论　[`triad`](../../PhilosophyLean/Brandom.lean#L1684)

只要有一项物理必然事实，且这类事实都是概念的又无法仅凭先天根据确立，就有一项概念必然事实不具这种先天性。

~~~text
∀(P : 𝒰) (physical, conceptual, prior : P → Prop) . (∃(p : P) . physical(p)) ⟶ (∀(p : P) . physical(p) ⟶ conceptual(p)) ⟶ (∀(p : P) . physical(p) ⟶ ¬prior(p)) ⟶ (∃(p : P) . conceptual(p) ∧ ¬prior(p)) ∧ ¬(∀(p : P) . conceptual(p) ⟶ prior(p))
~~~

**范围**　存在前提防止前两项空真。此处只取原列举中的必然性一支。

## 把认可的推论说成模态句

[第五章第 190–194 页，注 24](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=205>)

> subjunctive mood

第 191 页谨慎地区分已有足够的实践能力与原来的规范决定新增词汇的规范。普通条件句可表达对实质推论的认可。模态说法还涉及增添什么条件后仍能认可。

### 3863

反例　[`elaborationVsRules`](../../PhilosophyLean/Brandom.lean#L1694)

有两人的旧表和新表，每人的新表都保留旧表的各项取值，增加一项后表中既有真也有假。没有一个函数能只取各自的旧表便同时复现两人的新表。

~~~text
∃(ordinary : 𝔹 → 𝔹 → 𝔹) (modal : 𝔹 → Option(𝔹) → 𝔹) . (∀(p : 𝔹) . ∃(f : Option(𝔹) → 𝔹) . (∀(x : 𝔹) . f(some(x)) = ordinary(p, x)) ∧ (∃(x : Option(𝔹)) . f(x) = true) ∧ (∃(x : Option(𝔹)) . f(x) = false) ∧ modal(p) = f) ∧ ¬(∃(f : (𝔹 → 𝔹) → Option(𝔹) → 𝔹) . ∀(p : 𝔹) . modal(p) = f(ordinary(p)))
~~~

**范围**　只要求延长表格，未给出一个共同的实际展开程序。原文对能力的分析还包括怎样使用新句。

### 3864

反例　[`modalFallacy`](../../PhilosophyLean/Brandom.lean#L1706)

实际前件和后件都真，前件又在各处推出后件，仍不能说后件各处都真。

~~~text
∃(p, q : 𝔹 → Prop) . p(true) ∧ q(true) ∧ stable(λ(x : 𝔹) . ⊤, p, q) ∧ ¬(∀(w : 𝔹) . q(w))
~~~

**范围**　补入一个前后件都不成立的情形。注 24 提醒，省去所依的条件可能掩盖这一误推。

### 3865

例证　[`localExplanations`](../../PhilosophyLean/Brandom.lean#L1714)

三条推论各经得住两种不同变化，没有一条经得住所有变化。

~~~text
∃(good : Mark → Mark → Prop) . (∀(i : Mark) . ∃(x, y : Mark) . x ≠ y ∧ good(i, x) ∧ good(i, y)) ∧ ¬(∃(i : Mark) . ∀(x : Mark) . good(i, x))
~~~

**范围**　说明局部保持与不受限制的普遍律有别。各候选是否能提供解释还需要内容。

## 概念使用者出现以前的定律

[第五章第 195–197 页，MR1–3 及注 30](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=208>)

> Noether

承认某些模态断言为真，承认它们陈述事实，再到即使从无概念使用者这些事实也会成立，最后一步引入了另一段可能历史。作者援引自然律的时间对称性和早期光子的例子。

### 3867

反例　[`prehistoryGap`](../../PhilosophyLean/Brandom.lean#L1732)

定律在每段历史内恒定。在有使用者的历史里，它早于使用者就成立。在从无使用者的另一段历史里，它可以始终不成立。

~~~text
∃(law, users : 𝔹 → 𝔹 → Prop) . constantInTime(law) ∧ law(true, false) ∧ ¬users(true, false) ∧ users(true, true) ∧ neverUsers(users, false) ∧ (∀(t : 𝔹) . ¬law(false, t))
~~~

**范围**　只检查时间不变性这项前提。两段历史之间还没加入任何物理制约。

### 3868

推论　[`oneAnchor`](../../PhilosophyLean/Brandom.lean#L1742)

逐段时间恒定时，定律在每段无人历史的每个时刻都真，当且仅当在所取同一时刻对每段无人历史都真。

~~~text
∀(W, T : 𝒰) (law, users : W → T → Prop) . constantInTime(law) ⟶ (∀(t : T) . (∀(w : W) . neverUsers(users, w) ⟶ (∀(u : T) . law(w, u))) ↔ (∀(w : W) . neverUsers(users, w) ⟶ law(w, t)))
~~~

**范围**　恒定性能在一段历史内部延伸，跨历史成立须另给。这里未形式化诺特定理。

### 3869

推论　[`timeAndTruth`](../../PhilosophyLean/Brandom.lean#L1749)

若逐时可去掉真谓词，过去已有光子而无人发话，则今天说过去有光子为真与当时有光子为真相合。当时没有真的发话事件。

~~~text
∀(T : 𝒰) (truth : T → (T → Prop) → Prop) . (∀(t : T) (p : T → Prop) . truth(t, p) ↔ p(t)) ⟶ (∀(photons : T → Prop) (before, now : T) (says : T → (T → Prop) → Prop) . photons(before) ⟶ (∀(p : T → Prop) . ¬says(before, p)) ⟶ (truth(now, λ(x : T) . photons(before)) ↔ truth(before, photons)) ∧ truth(before, photons) ∧ ¬(∃(p : T → Prop) . says(before, p) ∧ truth(before, p)))
~~~

**范围**　把可真的内容和说出的事件分别量化。过去某时无人尚未触及整段历史无人。

## 方、圆与绿之间的排斥

[第五章第 198–200 页，注 33](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=212>)

> Square and green

方与圆相斥，绿与方可以同在，但它们所排斥的性质有别。注 33 先给性质贴标签，再用所排斥的标签集合把它们归类。这使「有别」的输入究竟是名称还是已经分清的性质变得重要。

### 3870

推论　[`exchangeLabels`](../../PhilosophyLean/Brandom.lean#L1763)

若排斥对称，两端分别换成排斥范围相同的标签，排斥关系保持。

~~~text
∀(P : 𝒰) (conflict : P → P → Prop) . (∀(a, b : P) . conflict(a, b) ⟶ conflict(b, a)) ⟶ (∀(x, y, a, b : P) . sameProfile(conflict, x, y) ⟶ sameProfile(conflict, a, b) ⟶ (conflict(x, a) ↔ conflict(y, b)))
~~~

**范围**　一次换一端，换第二端用到对称性。把同范围标签认作一个性质另有约定。

### 3871

反例　[`differenceOnly`](../../PhilosophyLean/Brandom.lean#L1776)

三个标签可排成两两相斥，也可只让一对相斥。两表内部都能靠各自排斥范围区分全部标签，具体排斥对却不同。

~~~text
∃(r, s : Option(𝔹) → Option(𝔹) → Prop) . (∀(x : Option(𝔹)) . ¬r(x, x) ∧ ¬s(x, x)) ∧ (∀(x, y : Option(𝔹)) . (r(x, y) ↔ r(y, x)) ∧ (s(x, y) ↔ s(y, x))) ∧ separated(r) ∧ separated(s) ∧ (∃(x, y : Option(𝔹)) . r(x, y) ∧ ¬s(x, y))
~~~

**范围**　两表都对称且没有自斥。单看标签互异还看不出哪对互斥。

### 3872

概念与条件　[`indifferentTable`](../../PhilosophyLean/Brandom.lean#L1991)

四个标签的两套表里，「互不排斥但排斥范围有别」都恰好发生在孤立点与任一非孤立点之间。

~~~text
∀(d : 𝔹) (x, y : 𝔹 × 𝔹) . indifferent(link(d), x, y) ↔ x = ⟨false, false⟩ ∧ y ≠ ⟨false, false⟩ ∨ y = ⟨false, false⟩ ∧ x ≠ ⟨false, false⟩
~~~

**范围**　其余三个点或首尾相连成一条链，或彼此相连。链的两个端点排斥范围相同。

### 3873

反例　[`hiddenAlias`](../../PhilosophyLean/Brandom.lean#L2028)

两套表的上述差别关系相同且非空，仍有一对在一表内相斥、在另一表内不相斥。

~~~text
(∀(x, y : 𝔹 × 𝔹) . indifferent(link(false), x, y) ↔ indifferent(link(true), x, y)) ∧ (∃(x, y : 𝔹 × 𝔹) . indifferent(link(false), x, y)) ∧ (∃(x, y : 𝔹 × 𝔹) . ¬link(false, x, y) ∧ link(true, x, y))
~~~

**范围**　链的两个端点换到三角形里成为直接相斥者。是否先合并同一排斥范围的标签会影响复原。

### 3874

推论　[`knownIdentity`](../../PhilosophyLean/Brandom.lean#L1976)

若排斥范围已足以认定同一，且排斥可判定，对已知有别的两项，前者排斥后者当且仅当二者不属上述单纯差别关系。

~~~text
∀(P : 𝒰) (r : P → P → Prop) . separated(r) ⟶ (∀(inst : DecidableRel(r)) (x, y : P) . x ≠ y ⟶ (r(x, y) ↔ ¬indifferent(r, x, y)))
~~~

**范围**　已排除同范围异名。定理只写给定方向，按互斥解读还用到排斥对称。

## 左腿没有的性质

[第五章第 201–204 页，参看第一章第 69 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=213>)

> left leg

布兰顿的左腿既非巴赫第二勃兰登堡协奏曲也非弗雷格。若有一个对象恰有它所缺的全部性质，就要同时与这两者同一。作者借此考察确定性所需的排斥结构。

### 3875

推论　[`asymmetry`](../../PhilosophyLean/Brandom.lean#L1827)

若每种性质的补性质都在域内，且对每个对象都能取 p、q，使对象两者皆缺、没有对象能同时有 p 和 q（不要求 p≠q），则性质都有反项，对象却都没有。

~~~text
∀(P, A : 𝒰) (has : A → P → Prop) . (∀(p : P) . ∃(q : P) . ∀(x : A) . has(x, q) ↔ ¬has(x, p)) ⟶ (∀(x : A) . ∃(p, q : P) . ¬has(x, p) ∧ ¬has(x, q) ∧ (∀(z : A) . has(z, p) ⟶ ¬has(z, q))) ⟶ (∀(p : P) . ∃(q : P) . converseOf(λ(k : P) (x : A) . has(x, k), p, q)) ∧ (∀(x : A) . ¬(∃(y : A) . converseOf(has, x, y)))
~~~

**范围**　补性质闭合单独设定。要逐物排除反项，还须为每物找到缺失的一对。

### 3876

反例　[`noPairConflict`](../../PhilosophyLean/Brandom.lean#L1808)

三个对象各缺一项，任两性质都有共同实例，仍无一对象有反项。

~~~text
(∀(p, q : Mark) . ∃(a : Mark) . fits(a, p) ∧ fits(a, q)) ∧ (∀(a : Mark) . ¬(∃(b : Mark) . converseOf(fits, a, b)))
~~~

**范围**　原物具有两项，反项只能有一项，候选中没有。两两相容弱于所有组合都可实现。

### 3877

反例　[`noLiveRival`](../../PhilosophyLean/Brandom.lean#L1840)

容许任意谓词时，有实际例子的普遍性质找不到同样有例子且与之相斥的对手，对象仍然都没有反项。

~~~text
∃(p : Mark → Prop) . (∃(x : Mark) . p(x)) ∧ (∀(q : Mark → Prop) . (∃(x : Mark) . q(x)) ⟶ ¬incompatible(p, q)) ∧ (∀(x : Mark) . ¬(∃(y : Mark) . converseOf(λ(a : Mark) (k : Mark → Prop) . k(a), x, y)))
~~~

**范围**　普遍性质与任何有例子的性质共享实例。要谈每个确定性质的对立面，须先划定这些性质。

## 未有人类时的日落

[第五章第 208–210 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=221>)

> sunsets

理解令人愉悦的美要懂得愉悦。无人看过的日落也可能使当时若在场的人愉悦。布兰顿用它说明，理解事实与规律要懂得断言和推论，这层依赖怎样仍容许无人实际断言的事实。

### 3878

反例　[`noFinalLexicon`](../../PhilosophyLean/Brandom.lean#L1851)

每套有限词汇都能漏掉事实，而每个事实又都能在某套里说出，因此没有一个事实必定为所有词汇遗漏。

~~~text
∃(saysFact : ℕ → ℕ → Prop) . (∀(v : ℕ) . ∃(f : ℕ) . ¬saysFact(v, f)) ∧ (∀(f : ℕ) . ∃(v : ℕ) . saysFact(v, f)) ∧ ¬(∃(f : ℕ) . ∀(v : ℕ) . ¬saysFact(v, f))
~~~

**范围**　用逐步扩大的自然数初段示例。没有假定现实中所有可能词汇可枚举。

### 3879

例证　[`sunset`](../../PhilosophyLean/Brandom.lean#L1862)

可使每件对象在任一处被判为美，恰好当它在所有有人之处都引起愉悦。确有人理解这个判准，凡理解它的都懂得愉悦反应。第一件对象在某个有人之处引起愉悦。在另一个无人且没有任何愉悦的地方，第一件对象仍美，第二件却不美。

~~~text
∃(human : 𝔹 → Prop) (pleasure, beauty : 𝔹 → 𝔹 → Prop) (graspsRule, graspsResponse : 𝔹 → Prop) . (∀(w, x : 𝔹) . beauty(w, x) ↔ (∀(v : 𝔹) . human(v) ⟶ pleasure(v, x))) ∧ (∀(a : 𝔹) . graspsRule(a) ⟶ graspsResponse(a)) ∧ (∃(a : 𝔹) . graspsRule(a)) ∧ (∃(w : 𝔹) . human(w) ∧ pleasure(w, true)) ∧ beauty(false, true) ∧ ¬beauty(false, false) ∧ ¬human(false) ∧ ¬(∃(x : 𝔹) . pleasure(false, x))
~~~

**范围**　把有关反应按所有有人情形量化，另保留一处实际愉悦。这只解释类比的相容性。

## 陈述受事实约束并随事实改变

[第五章第 210–212 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=223>)

> epistemic tracking

一项陈述应承担哪些后果、排除哪些资格，要跟有关事实的后承和排斥相配。若事实不同，陈述也应相应不同。布兰顿指出，说明陈述指向什么时，不能只看实际伴随变化。

### 3880

推论　[`uniqueFact`](../../PhilosophyLean/Brandom.lean#L1890)

若相关事实全有表达，且排斥范围能分辨事实，则与一项陈述的后承和排斥同时匹配的事实至多一个。

~~~text
∀(F, C : 𝒰) (claims : Profile(C)) (facts : Profile(F)) (about : C → F) . (∀(f : F) . ∃(c : C) . about(c) = f) ⟶ separated(rulesOut(facts)) ⟶ (∀(c : C) (f, g : F) . matchesAt(claims, facts, about, c, f) ⟶ matchesAt(claims, facts, about, c, g) ⟶ f = g)
~~~

**范围**　证明实际只用排斥半边。对应表已给定，唯一性没有保证存在匹配或遵守规范。

### 3881

推论　[`trackingFromFit`](../../PhilosophyLean/Brandom.lean#L1904)

沿用覆盖和可分辨条件，若逐处匹配，则事实有别的两处陈述内容也不同。

~~~text
∀(W, F, C : 𝒰) (claims : Profile(C)) (facts : Profile(F)) (about : C → F) . (∀(f : F) . ∃(c : C) . about(c) = f) ⟶ separated(rulesOut(facts)) ⟶ (∀(fact : W → F) (claim : W → C) . (∀(w : W) . matchesAt(claims, facts, about, claim(w), fact(w))) ⟶ tracksDifference(fact, claim))
~~~

**范围**　同一句若对应两事实就违反上一条。结论只记相异，省下了朝哪个方向改。

### 3882

反例　[`trackingIsNotFit`](../../PhilosophyLean/Brandom.lean#L1916)

总说反话也能随每个事实差异改变，却处处不合。始终只说一句又可恰在眼前符合，换一处便跟不上。

~~~text
∃(p : Profile(𝔹)) (fact, inverted, fixed : 𝔹 → 𝔹) . (∀(w : 𝔹) . matchesAt(p, p, id, fact(w), fact(w))) ∧ tracksDifference(fact, inverted) ∧ (∀(w : 𝔹) . ¬matchesAt(p, p, id, inverted(w), fact(w))) ∧ matchesAt(p, p, id, fixed(true), fact(true)) ∧ ¬tracksDifference(fact, fixed)
~~~

**范围**　故只看一处符合或只看会随之改变，都遗漏了第 211 页所说的相应变化。

## 探究同时修订概念和事实判断

[第五章第 213–215 页，参看第 198 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=225>)

> three-stage

布兰顿追问，在普通经验判断接受检验的过程中，所表达的模态关系怎样也受事实约束。模型先列出一种足以使两边后承和排斥一致的严格要求，再看漏掉一处可能情形会怎样。

### 3883

推论　[`rangeTransfer`](../../PhilosophyLean/Brandom.lean#L1935)

若每一客观可能都有相应的判断场合，且两项判断逐处符合所指性质，实践侧的后承及不相容各与事实侧等值。

~~~text
∀(W, S : 𝒰) (realize : S → W) . (∀(w : W) . ∃(s : S) . realize(s) = w) ⟶ (∀(p, q : W → Prop) (u, v : S → Prop) . (∀(s : S) . u(s) ↔ p(realize(s))) ⟶ (∀(s : S) . v(s) ↔ q(realize(s))) ⟶ ((∀(s : S) . u(s) ⟶ v(s)) ↔ (∀(w : W) . p(w) ⟶ q(w))) ∧ (incompatible(u, v) ↔ incompatible(p, q)))
~~~

**范围**　逐处符合和覆盖是前提。探究如何做到这两点尚未用定理解释。

### 3884

反例　[`missedPossibility`](../../PhilosophyLean/Brandom.lean#L1955)

可使前件 p 与候选后件 q、r 在 some(true) 处同真，在 some(false) 处同假。遍看全域，p 总能保证 q，却不总能保证 r。

~~~text
∃(p, q, r : Option(𝔹) → Prop) . (∀(w : Option(𝔹)) . p(w) ⟶ q(w)) ∧ (∀(b : 𝔹) . p(some(b)) ↔ b = true) ∧ (∀(b : 𝔹) . (q(some(b)) ↔ b = true) ∧ (r(some(b)) ↔ b = true)) ∧ ¬(∀(w : Option(𝔹)) . p(w) ⟶ r(w))
~~~

**范围**　第三处漏检，恰是另一个后件的反例。

### 3866

例证　[`modal_coexistence`](../../PhilosophyLean/Brandom.lean#L121)

给定某范围内稳定的推论，可设同一项既作描述又明说用法，从而不满足功能互斥。

~~~text
∀(W : 𝒰) (p, q, region : W → Prop) . stable(region, p, q) ⟶ (∃(practice : Use(𝟙)) . makesExplicit(practice, ⋆) ∧ describes(practice, ⋆) ∧ ¬exclusive(practice))
~~~

**范围**　直接把稳定性记为描述条件，把明说条件设为真。这是可并存的赋值，尚未给出上面所查的语义对应。

## 计数单位与同一性判准

[第六章第 216–221 页，注 1、例 1–7](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=228>)

> liters

杯里的水可按升计，金子可按克计。计数单位要给出何时算同一份的条件。把几只幼猫算作几只猫，和把几名旅客算作几个人，因而要分别核对计数判准。

### 3885

反例　[`indistinguishableSteps`](../../PhilosophyLean/Brandom.lean#L2069)

若相邻及重合处算辨不出，隔两步便可分辨，就不能以单个编号相同表示这种辨不出。

~~~text
∀(K : 𝒰) . ¬(∃(shade : ℕ → K) . ∀(x, y : ℕ) . shade(x) = shade(y) ↔ x ≤ y + 1 ∧ y ≤ x + 1)
~~~

**范围**　零与一、一与二两次相等会强迫零与二相等。此处定的是示意级距。

### 3886

推论　[`preserveCount`](../../PhilosophyLean/Brandom.lean#L2051)

若幼类都属大类，且任两幼类实例在大类算同一就也在幼类算同一，则幼类至少 n 个推出大类至少 n 个。

~~~text
∀(X, K, Y : 𝒰) (n : ℕ) (young, adultKind : X → Prop) (a : X → K) (b : X → Y) . (∀(x : X) . young(x) ⟶ adultKind(x)) ⟶ (∀(x, y : X) . young(x) ⟶ young(y) ⟶ b(x) = b(y) ⟶ a(x) = a(y)) ⟶ atLeast(n, young, a) ⟶ atLeast(n, adultKind, b)
~~~

**范围**　从 n 个不同见证出发，只用保持其互异的这一个方向。大类在例中指所有猫。

### 3887

例证　[`twoTrips`](../../PhilosophyLean/Brandom.lean#L2061)

往返两段按旅客可数出至少两名，按乘机人却数不出两位。

~~~text
∃(passenger : Fin(2) → Fin(2)) (person : Fin(2) → 𝟙) . atLeast(2, λ(x : Fin(2)) . ⊤, passenger) ∧ ¬atLeast(2, λ(x : Fin(2)) . ⊤, person)
~~~

**范围**　两套编号各自都用普通相等。仅凭计数结果还选不出吉奇的相对同一方案。

## 猫长大，黏土改塑

[第六章第 221–224 页，P1–4，参看第 228–229 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=234>)

> Paws

用幼猫和猫分别固定同一只猫的名字，过了一岁仍可用原名指它。把雕像戈利亚改塑成球却会毁掉像而留下那团黏土。布兰顿借这些例子查对同一者替换要放进哪些性质。

### 3888

推论　[`laterCat`](../../PhilosophyLean/Brandom.lean#L2077)

两名一直各指原物，眼前同指。以一名称说幼，另一名在后来已不幼，换名后各时判断照旧，任一对象谓词也可逐处互换。

~~~text
∀(O, W : 𝒰) (kitten, cat : W → O) (now, later : W) (young : W → O → Prop) . (∀(w : W) . kitten(w) = kitten(now)) ⟶ (∀(w : W) . cat(w) = cat(now)) ⟶ kitten(now) = cat(now) ⟶ young(now, kitten(now)) ⟶ ¬young(later, cat(later)) ⟶ young(now, cat(now)) ∧ ¬young(later, kitten(later)) ∧ (∀(w : W) (p : O → Prop) . p(kitten(w)) ↔ p(cat(w)))
~~~

**范围**　把两词当作固定的名字。「幼」是随时间变的谓词，不能据它失效就说原物消失。

### 3889

例证　[`statueAndClay`](../../PhilosophyLean/Brandom.lean#L2088)

实际两时刻，同处再一同消失。另看两种改变，一种都保存，一种只留下黏土。这两项在模型内不同。

~~~text
∃(place : 𝔹 → 𝔹 → Option(ℕ)) (survive : 𝔹 → 𝔹 → Prop) . (∀(t : 𝔹) . place(t, true) = place(t, false)) ∧ place(true, true) = some(0) ∧ place(false, false) = none ∧ survive(true, true) ∧ survive(true, false) ∧ survive(false, true) ∧ ¬survive(false, false) ∧ true ≠ false
~~~

**范围**　实际位置和假设下持续分用两张表。模型一开始就用两个不同对象，说明相合而有别的可能。

### 3890

推论　[`divergent_persistence`](../../PhilosophyLean/Brandom.lean#L130)

若同一改变保留甲而不保留乙，两者不同。

~~~text
∀(Obj, W : 𝒰) (survives : Obj → W → Prop) (a, b : Obj) (w : W) . survives(a, w) ⟶ ¬survives(b, w) ⟶ a ≠ b
~~~

**范围**　此处直接按对象相等作谓词替换。应用到 P1 或 P4 前，还得准许相应的模态谓词这样替换。

## 合取不断增多时的替换许可

[第六章第 224–225 页，LL1](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=237>)

> LL1

一项性质许可同指替换，添上另一项后的合取可能不再许可。第 225 页进一步提出交替的长序列。以下把每个编号分作两种呈现。

### 3891

例证　[`alternating`](../../PhilosophyLean/Brandom.lean#L2107)

从编号 n 起两种呈现都算，先在 n 处只留一种，再把这处全删。每步真缩小范围，替换由可行到失败，下一轮起点又可行。

~~~text
∀(n : ℕ) . respects(π₁, cut(n)) ∧ ¬respects(π₁, finer(n)) ∧ (∀(x : ℕ × 𝔹) . finer(n, x) ↔ cut(n, x) ∧ (n ≠ π₁(x) ∨ π₂(x) = true)) ∧ (∀(x : ℕ × 𝔹) . cut(n + 1, x) ↔ finer(n, x) ∧ n ≠ π₁(x)) ∧ (∃(x : ℕ × 𝔹) . cut(n, x) ∧ ¬finer(n, x)) ∧ (∃(x : ℕ × 𝔹) . finer(n, x) ∧ ¬cut(n + 1, x))
~~~

**范围**　只按编号认同对象。对任意 n 给出同样两步，所以可以一直重复。

## 每项倾向都有根据与这件东西具备该根据

[第六章第 228 页正文及注 14](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=240>)

> nondispositional

注 14 对任一倾向谓词，都说可构造某个适用时保证该倾向的普通描述。要从两个对象的所有普通描述相同进一步推出它们的倾向相同，还得看具备倾向的这个对象是否恰好满足相应描述。

### 3892

反例　[`footnoteFourteen`](../../PhilosophyLean/Brandom.lean#L2142)

可安排两项普通描述和两项倾向，使每项普通描述各有实例且能推出同编号的倾向，每项倾向各有不满足它的对象，也都能由有实例的普通描述推出。仍有两物的普通描述全同，倾向有别。

~~~text
∃(o, s : 𝔹 → 𝔹 × 𝔹 → Prop) . (∀(c : 𝔹) . (∃(x : 𝔹 × 𝔹) . o(c, x)) ∧ (∃(x : 𝔹 × 𝔹) . ¬s(c, x)) ∧ (∀(x : 𝔹 × 𝔹) . o(c, x) ⟶ s(c, x))) ∧ (∀(d : 𝔹) . supported(o, s(d))) ∧ (∃(a, b : 𝔹 × 𝔹) . agrees(o, a, b) ∧ ¬agrees(s, a, b))
~~~

**范围**　普通描述只查第一位，一项倾向还可因第二位成立。两个对象都不满足原先足以保证这一倾向的描述。

### 3893

推论　[`pointwiseCover`](../../PhilosophyLean/Brandom.lean#L2160)

若每当对象有某倾向，都有该对象满足的一项普通描述足以推出此倾向，则普通描述全同推出倾向全同。

~~~text
∀(X, C, D : 𝒰) (o : C → X → Prop) (s : D → X → Prop) . (∀(d : D) (x : X) . s(d, x) ⟶ (∃(c : C) . o(c, x) ∧ (∀(y : X) . o(c, y) ⟶ s(d, y)))) ⟶ (∀(a, b : X) . agrees(o, a, b) ⟶ agrees(s, a, b))
~~~

**范围**　把见证放在每次适用之下。不同对象可以凭不同描述获得同一倾向。

### 3894

概念与条件　[`exactTransfer`](../../PhilosophyLean/Brandom.lean#L2174)

对所有对象，普通描述全同必有相同倾向，当且仅当每项倾向可按完整普通描述真值表判定。

~~~text
∀(X, C, D : 𝒰) (o : C → X → Prop) (s : D → X → Prop) . (∀(a, b : X) . agrees(o, a, b) ⟶ agrees(s, a, b)) ↔ (∀(d : D) . ∃(decode : (C → Prop) → Prop) . ∀(x : X) . s(d, x) ↔ decode(λ(c : C) . o(c, x)))
~~~

**范围**　判定用任意集合上的谓词，不要求有可执行算法或原语言中的定义。

## 给可替换谓词划定范围

[第六章第 228 页注 15 至第 230 页，参看第 77 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=241>)

> Leibniz’s Law

布兰顿在注 15 留下把涉及模态的谓词再分组的可能。若以不曾乘机来分开鲍勃和某次行程的旅客，就须承认这项区别属于同一者应当共有的性质。

### 3895

推论　[`partitionCheck`](../../PhilosophyLean/Brandom.lean#L2189)

若保留的句框都容许同指替换，那么在已当成同指的两个词间作出区分的句框都得剔除。

~~~text
∀(X, K, O : 𝒰) (name : X → O) (frame : K → X → Prop) (keep : K → Prop) . (∀(k : K) . keep(k) ⟶ respects(name, frame(k))) ⟶ (∀(a, b : X) . name(a) = name(b) ⟶ (∀(k : K) . frame(k, a) ⟶ ¬frame(k, b) ⟶ ¬keep(k)))
~~~

**范围**　若同指本身正待检验，须另有分组理由，才不会按待证结论分组。

### 3896

反例　[`globalNotEach`](../../PhilosophyLean/Brandom.lean#L2198)

两表对每位候选都有成立处，某处给出相反判断，仍可对另一候选在全部情形下一致。

~~~text
∃(a, b : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . ∃(w : 𝔹) . a(x, w)) ∧ (∀(x : 𝔹) . ∃(w : 𝔹) . b(x, w)) ∧ (∃(x, w : 𝔹) . a(x, w) ∧ ¬b(x, w)) ∧ (∃(y : 𝔹) . ∀(w : 𝔹) . a(y, w) ↔ b(y, w))
~~~

**范围**　要对所有跨类别词的个案排除同一，须把差异落实到每对所指。

### 3897

例证　[`partsAndStructure`](../../PhilosophyLean/Brandom.lean#L2215)

可以保留部件清单而改变结构，也能保留结构而替换部件。用一种记录总不能单独恢复另一种。

~~~text
∃(sumKey, objectKey : 𝔹 × 𝔹 → 𝔹) . (∀(x : 𝔹 × 𝔹) . ∃(y : 𝔹 × 𝔹) . sumKey(y) = sumKey(x) ∧ objectKey(y) ≠ objectKey(x)) ∧ (∀(x : 𝔹 × 𝔹) . ∃(z : 𝔹 × 𝔹) . objectKey(z) = objectKey(x) ∧ sumKey(z) ≠ sumKey(x)) ∧ ¬(∃(f : 𝔹 → 𝔹) . ∀(x : 𝔹 × 𝔹) . objectKey(x) = f(sumKey(x))) ∧ ¬(∃(g : 𝔹 → 𝔹) . ∀(x : 𝔹 × 𝔹) . sumKey(x) = g(objectKey(x)))
~~~

**范围**　用结构模拟持续判准的一项。重排与换件分别作用在两个独立坐标上。

## 外延性的两种要求

[第六章第 232–233 页，EXT1、EXT2](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=245>)

> EXT1

一项检验换入同指词是否保真，另一项检验说法在此世界是否成立只需看这里的事实。作者要说明，诉诸其他可能情形的倾向谓词仍可容许同指替换。

### 3898

例证　[`substitution_not_locality`](../../PhilosophyLean/Brandom.lean#L140)

处处成立这一性质可对相同对象替换，但两套表在当前世界逐物一致，全域结果仍可能不同。

~~~text
(∀(h : 𝔹 → 𝔹 → Prop) (x, y : 𝔹) . x = y ⟶ throughout(h, x) ⟶ throughout(h, y)) ∧ (∃(h, k : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . h(true, x) ↔ k(true, x)) ∧ throughout(h, true) ∧ ¬throughout(k, true))
~~~

**范围**　改动另一世界的记录即可。取全称只是依赖别处资料的一种做法。

### 3899

例证　[`localOpaque`](../../PhilosophyLean/Brandom.lean#L2233)

反过来，句框只读本地记录，也可在某处区分同指词。

~~~text
∃(reference : 𝔹 × 𝔹 → 𝔹) (sentence : 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . localAt(π₁, sentence(x))) ∧ (∃(w, x, y : 𝔹 × 𝔹) . reference(x) = reference(y) ∧ sentence(x, w) ∧ ¬sentence(y, w))
~~~

**范围**　额外读取词的写法。例子适用于这样的句框，不直接归类为普通对象性质。

## 日常词的所指与科学图景

[第六章第 234–235 页，参看第 228 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=246>)

> auxiliary hypotheses

本章最后回到塞拉斯的两项主张。若描述带有这些模态后果，能否仍把日常对象一一认作科学图景里的对象，取决于前面说明的替换和持续条件。

### 3900

推论　[`clash`](../../PhilosophyLean/Brandom.lean#L2245)

设同指保证普通描述一致，且每次倾向适用都有足以保证该倾向的普通描述。给定一个日常词，若对每个科学候选词，都有一项倾向适用于这个日常词却不适用于该候选词，就不存在覆盖所有日常词的同指对应。

~~~text
∀(X, C, D, M, S, O : 𝒰) (ordinary : M → X) (science : S → X) (ref : X → O) (o : C → X → Prop) (s : D → X → Prop) . (∀(a, b : X) . ref(a) = ref(b) ⟶ agrees(o, a, b)) ⟶ (∀(d : D) (x : X) . s(d, x) ⟶ (∃(c : C) . o(c, x) ∧ (∀(y : X) . o(c, y) ⟶ s(d, y)))) ⟶ (∀(m : M) . (∀(t : S) . ∃(d : D) . s(d, ordinary(m)) ∧ ¬s(d, science(t))) ⟶ ¬imageCoverage(λ(u : M) . ref(ordinary(u)), λ(t : S) . ref(science(t))))
~~~

**范围**　须对每一候选提供差异，且第 228 页注 14 需加强到逐实例覆盖。

## 先会说「例示三角性」

[第七章第 238–239、263–264 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=251>)

> Dreieckigkeit

学习者也可以先把长串「例示三角性」当作辨认图形的整句来用。等到真的会把性质与例示分开来讲，已有的谓词用法才显出它在解释中的先后地位。

### 3902

例证　[`surfaceOrder`](../../PhilosophyLean/Brandom.lean#L2642)

可使长说法在时刻 0 已出现，短说法在 0 未出现而在 1 出现。规定分析性用法要求基本分类，两套安排中每一时刻所掌握的用法都连同所要求的用法一起掌握，有长说法时都掌握基本分类。两套安排下基本分类都从 0 首次掌握，分析性用法一套在 1 首次掌握，另一套在 0 首次掌握。

~~~text
∃(longForm, shortForm : ℕ → Prop) (master : 𝔹 → ℕ → 𝔹 → Prop) (requires : 𝔹 → 𝔹 → Prop) . longForm(0) ∧ ¬shortForm(0) ∧ shortForm(1) ∧ requires(true, false) ∧ (∀(route : 𝔹) (t : ℕ) . closedUnder(master(route, t), requires)) ∧ (∀(route : 𝔹) (t : ℕ) . longForm(t) ⟶ master(route, t, false)) ∧ earliest(master(true), false, 0) ∧ earliest(master(true), true, 1) ∧ earliest(master(false), false, 0) ∧ earliest(master(false), true, 0)
~~~

**范围**　把能说某个词串与理解内部作用分开记录。所给时间表只说明先后可以怎样安排。

### 3918

推论　[`firstMastery`](../../PhilosophyLean/Brandom.lean#L2629)

若每个时刻已掌握的能力都包含各自先决条件，沿有限依赖链追溯，条件初次具备的时间不晚于依赖它的能力。

~~~text
∀(X : 𝒰) (master : ℕ → X → Prop) (required : X → X → Prop) . (∀(t : ℕ) . closedUnder(master(t), required)) ⟶ (∀(a, b : X) . Chain(required, a, b) ⟶ (∀(m, n : ℕ) . earliest(master, a, m) ⟶ earliest(master, b, n) ⟶ n ≤ m))
~~~

**范围**　允许同时具备。并未由两种说法真值相同推定学习顺序。

## 英语从未出现也能谈三角性

[第七章第 239–244 页，点引号及举例的符号设计原则](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=256>)

> English speakers

直接引述英语字样会在翻译和反事实里碰壁。塞拉斯用点引号把眼前的表达拿作样本，归在一起的是起相同作用的表达。第 243 页还涉及语言入口、语言内转移和语言出口各自的规范。

### 3903

例证　[`absentEnglish`](../../PhilosophyLean/Brandom.lean#L2270)

可使一处英德两词都在场，另一处只有德语词在场。被算作谓词的词都在场，后一处德语词是谓词、英语词不是。两处各取任一词作样本，都有与之同职的词在场，且在场的同职词都是谓词。

~~~text
∃(present : 𝔹 → 𝔹 → Prop) (role : 𝔹 → 𝟙) (predicate : 𝔹 → 𝔹 → Prop) . present(true, true) ∧ present(true, false) ∧ ¬present(false, true) ∧ present(false, false) ∧ (∀(w, t : 𝔹) . predicate(w, t) ⟶ present(w, t)) ∧ ¬predicate(false, true) ∧ predicate(false, false) ∧ (∀(w, s : 𝔹) . (∃(t : 𝔹) . present(w, t) ∧ sameRole(role, s, t)) ∧ (∀(t : 𝔹) . present(w, t) ⟶ sameRole(role, s, t) ⟶ predicate(w, t)))
~~~

**范围**　由评估者提供英语样本，同职已假定。样本本身无须在被谈的场合出现。

### 3904

概念与条件　[`quotationTest`](../../PhilosophyLean/Brandom.lean#L2290)

两样本在选定检验上相合，当且仅当以任一样本分类后，对类中所有成员所作的每种全称判断都相同。

~~~text
∀(T, I : 𝒰) (test : I → T → Prop) (keep : I → Prop) (x, y : T) . similar(test, keep, x, y) ↔ (∀(p : T → Prop) . (∀(t : T) . similar(test, keep, x, t) ⟶ p(t)) ↔ (∀(t : T) . similar(test, keep, y, t) ⟶ p(t)))
~~~

**范围**　逆向能取原分类本身作谓词。相似在此按所选检验逐项等值处理。

### 3905

例证　[`choiceOfTests`](../../PhilosophyLean/Brandom.lean#L2303)

可取两组检验，细检包含粗检的所有项目。形容词样本与一项非形容词在粗检下相合，在细检下不合。同这个样本在细检下相合的都是形容词，在粗检下相合的却并非全是形容词。

~~~text
∃(test : 𝔹 → 𝔹 × 𝔹 → Prop) (coarse, fine : 𝔹 → Prop) (adjective : 𝔹 × 𝔹 → Prop) (a, b : 𝔹 × 𝔹) . (∀(i : 𝔹) . coarse(i) ⟶ fine(i)) ∧ similar(test, coarse, a, b) ∧ ¬similar(test, fine, a, b) ∧ adjective(a) ∧ ¬adjective(b) ∧ (∀(t : 𝔹 × 𝔹) . similar(test, fine, a, t) ⟶ adjective(t)) ∧ ¬(∀(t : 𝔹 × 𝔹) . similar(test, coarse, a, t) ⟶ adjective(t))
~~~

**范围**　检验项目直接决定归类。用哪些实践规范分开它们需要具体说明。

### 3906

推论　[`interchangeable_samples`](../../PhilosophyLean/Brandom.lean#L157)

若两样本作用相同，拿第三个表达来比，归入第一类当且仅当也归入第二类。

~~~text
∀(T, R : 𝒰) (role : T → R) (x, y : T) . sameRole(role, x, y) ⟶ (∀(z : T) . sameRole(role, x, z) ↔ sameRole(role, y, z))
~~~

**范围**　同职直接定义为角色值相等，可作对称、传递替换。

### 3907

推论　[`changeIllustration`](../../PhilosophyLean/Brandom.lean#L2326)

在固定范围内换用同职样本，既有同类实例又全都满足谓词的判断不变。

~~~text
∀(T, R : 𝒰) (domain : T → Prop) (role : T → R) (a, b : T) . sameRole(role, a, b) ⟶ (∀(p : T → Prop) . distributed(domain, role, a, p) ↔ distributed(domain, role, b, p))
~~~

**范围**　分配式读法在此另求至少一例，故同类缺席时不会空真。

## 狮子的毛色和棋兵的走法

[第七章第 245–251 页，尤见第 248 页注 16](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=260>)

> non-tawny

把「狮子呈黄褐色」改成复数说法，仍须解释为什么偶见不同毛色不推翻它。棋兵不能参加王车易位取决于棋规，木料与走过哪些棋步都不足以说明。塞拉斯按后一例解释语言表达的分配式单称词。

### 3909

例证　[`genericExceptions`](../../PhilosophyLean/Brandom.lean#L2394)

任给例外数 n，令最常规的一例满足谓词，另外 n 例都不满足，按最高常规程度选取仍得到肯定。

~~~text
∀(n : ℕ) . ∃(k, f : ℕ → Prop) . ordinarily(id, k, f) ∧ selected(id, k, 0) ∧ f(0) ∧ (∀(i : ℕ) . i < n ⟶ k(i + 1) ∧ ¬f(i + 1)) ∧ (∀(i : ℕ) . k(i) ⟶ i ≤ n) ∧ (∀(i : ℕ) . k(i) ⟶ f(i) ⟶ i = 0)
~~~

**范围**　这是第一章选择办法的应用，非自然类通称的完整语义。允许例外多过正例。

### 3910

反例　[`pawnRecord`](../../PhilosophyLean/Brandom.lean#L2405)

有两枚木制的棋子，每枚都走过标为 false 的一步。两套棋规都容许所有已走的步，标为 true 的一步在第一套中一律禁止，在第二套中一律允许。只凭材质和棋谱，没有一种判法能对两套规则都判准这一步是否一律禁止。

~~~text
∃(wood : 𝔹 → Prop) (played, a, b : 𝔹 → 𝔹 → Prop) . (∀(pawn : 𝔹) . wood(pawn)) ∧ (∀(pawn : 𝔹) . played(pawn, false)) ∧ (∀(p, m : 𝔹) . played(p, m) ⟶ a(p, m) ∧ b(p, m)) ∧ (∀(p : 𝔹) . ¬a(p, true)) ∧ (∀(p : 𝔹) . b(p, true)) ∧ ¬(∃(test : (𝔹 → Prop) → (𝔹 → 𝔹 → Prop) → Prop) . (test(wood, played) ↔ (∀(p : 𝔹) . ¬a(p, true))) ∧ (test(wood, played) ↔ (∀(p : 𝔹) . ¬b(p, true))))
~~~

**范围**　变动的是规则。棋兵的现实走法用来给这项区分以内容。

### 3911

推论　[`distributedOrOne`](../../PhilosophyLean/Brandom.lean#L2421)

对每种测试，分配判断同单独测试某一件东西等值，当且仅当该件在范围内、与样本同职而且是唯一这样的实例。

~~~text
∀(T, R : 𝒰) (domain : T → Prop) (role : T → R) (s, d : T) . (∀(p : T → Prop) . distributed(domain, role, s, p) ↔ p(d)) ↔ domain(d) ∧ sameRole(role, s, d) ∧ (∀(t : T) . domain(t) ⟶ sameRole(role, s, t) ⟶ t = d)
~~~

**范围**　允许专测是否就是该件。把诸项合成一个部分之和会另改所指。

## 用点引号构成的表达再做样本

[第七章第 250 页注 19、第 252–254 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=266>)

> meta-metalinguistic

第 254 页的两种「三角性」须看排印层次。一处用 triangular 示范形容词，另一处把以它组成的分配式单称词整体拿来示范。于是两句肯定与否定落在不同层上。

### 3912

推论　[`nestedQuotation`](../../PhilosophyLean/Brandom.lean#L2454)

若同职保持文法类别，原样本归类等同于读出自身类别。拿分配式单称词再作样本，就归到这种单称词一类。

~~~text
∀(T, R : 𝒰) (role : T → R) (c : T → Category) . (∀(t, u : T) . role(t) = role(u) ⟶ c(t) = c(u)) ⟶ (∀(s : T) (k : Category) . (asCategory(role, c, inl(s), k) ↔ c(s) = k) ∧ (asCategory(role, c, inr(s), k) ↔ k = dst))
~~~

**范围**　用两种带标记的输入保存层次，第二层的文法类别由构造指定。注 19 还区分词型和符号设计型。

### 3913

推论　[`twoTriangularities`](../../PhilosophyLean/Brandom.lean#L2476)

设同职项的文法类别相同，原样本为形容词。第一层是形容词而非分配式单称词，第二层是分配式单称词而非形容词。

~~~text
∀(T, R : 𝒰) (role : T → R) (c : T → Category) . (∀(t, u : T) . role(t) = role(u) ⟶ c(t) = c(u)) ⟶ (∀(s : T) . c(s) = adjective ⟶ asCategory(role, c, inl(s), adjective) ∧ ¬asCategory(role, c, inl(s), dst) ∧ asCategory(role, c, inr(s), dst) ∧ ¬asCategory(role, c, inr(s), adjective))
~~~

**范围**　证明依赖两类标记确实不同。第 254 页关于函数和对象的解释还需进一步论证。

## 再给例示关系起个名字

[第七章第 255–257 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=267>)

> Bradleyan

若谓述还须靠另一个名为例示的关系把名称接到一起，这个关系与其余项又待接合。若用已经会理解图示关系来说明怎样理解图示，则回到了起点。

### 3914

推论　[`deferredGround`](../../PhilosophyLean/Brandom.lean#L2504)

若一批待解任务没有一项已直接解决，且每项都还需要其中某一项，那么没有有限深度足够完成其中任一项。

~~~text
∀(X : 𝒰) (given, pending : X → Prop) (requires : X → X → Prop) . (∀(x : X) . pending(x) ⟶ ¬given(x)) ⟶ (∀(x : X) . pending(x) ⟶ (∃(y : X) . requires(x, y) ∧ pending(y))) ⟶ (∀(n : ℕ) (x : X) . pending(x) ⟶ ¬grounded(given, requires, n, x))
~~~

**范围**　每一步都要求其依赖任务全解。即使其他辅助任务已完成，仍留下这一项。

### 3915

例证　[`regressAndCircle`](../../PhilosophyLean/Brandom.lean#L2519)

依次从 n 要求 n 加一和始终要求自身，两者都不能从空白基础有限完成。前者没有回路，后者一步就回到自身。

~~~text
[fresh : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . y = x + 1] [loop : 𝟙 → 𝟙 → Prop ≔ λ(x, y : 𝟙) . y = x] (∀(n : ℕ) . ¬grounded(λ(x : ℕ) . ⊥, fresh, n, 0)) ∧ (∀(x : ℕ) . ¬Chain(fresh, x, x)) ∧ (∀(n : ℕ) . ¬grounded(λ(x : 𝟙) . ⊥, loop, n, ⋆)) ∧ Chain(loop, ⋆, ⋆)
~~~

**范围**　两种依赖图分别刻画增添关系与借原关系自解的结构。

## 从「这是真的」回到原来的话

[第七章第 257–259 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=269>)

> truth-talk

塞拉斯把话与世界相接的一步落在实际推论上。由「a 是绿的」为真走到 a 是绿的，布兰顿沿此说明为什么真、断言和对性质的谈论会在此相遇。

### 3916

推论　[`truthElimination`](../../PhilosophyLean/Brandom.lean#L2539)

若许可每次去掉一层真谓词，就能去掉任意有限层。即使相邻各层真值一致且只接受真的内容，接受零层和一层也可不接受二层。

~~~text
(∀(accept : ℕ → Prop) . (∀(n : ℕ) . accept(n + 1) ⟶ accept(n)) ⟶ (∀(n, m : ℕ) . m ≤ n ⟶ accept(n) ⟶ accept(m))) ∧ (∃(accept, holds : ℕ → Prop) . (∀(n : ℕ) . holds(n + 1) ↔ holds(n)) ∧ (∀(n : ℕ) . accept(n) ⟶ holds(n)) ∧ (∀(n : ℕ) . accept(n + 1) ⟶ accept(n)) ∧ accept(1) ∧ accept(0) ∧ ¬accept(2))
~~~

**范围**　前段是反复消去，后段另给接受表。要反向增加承诺还需引入规则。

## 把姓名的字体和大小也读进去

[第七章第 259–262 页，Jumblese](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=273>)

> Jumblese

写古斯塔夫的名字时用特定字体表示他是奥地利人，拿两个姓名的字号大小表示谁比谁细腻。姓名怎样写和怎样排列在这里做了通常由谓词做的事。

### 3917

例证　[`layoutMatters`](../../PhilosophyLean/Brandom.lean#L2581)

按约定写姓名再读回可恢复原陈述，真值也保留。姓名次序不变而字号互换却能翻转真值，故只读姓名序列无法判准。

~~~text
∀(N : 𝒰) . (∀(c : Claim(N)) . readNames(writeNames(c)) = some(c)) ∧ (∀(a : N → Prop) (r : N → N → Prop) (c : Claim(N)) . trueLayout(a, r, writeNames(c)) ↔ stated(a, r, c)) ∧ (∃(a : 𝔹 → Prop) (r : 𝔹 → 𝔹 → Prop) (u, v : List(𝔹 × Style)) . map(π₁, u) = map(π₁, v) ∧ readNames(v) = some(subtler(false, true)) ∧ trueLayout(a, r, u) ∧ ¬trueLayout(a, r, v) ∧ ¬(∃(interpret : List(𝔹) → Prop) . ∀(l : List(𝔹 × Style)) . (∃(c : Claim(𝔹)) . readNames(l) = some(c)) ⟶ (interpret(map(π₁, l)) ↔ trueLayout(a, r, l))))
~~~

**范围**　只编码一种一元判断和一种有方向的比较。字体本身作为谈论对象另需名称。

## 从样本到句法分类

[第七章第 264 页、注 39，参看第 244 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=276>)

> predicate-adjectives

第 264 页赞成可以从会使用形容词的能力展开对名词化表达的使用。要把展开办法落实成逐项比对，还须知道同职项有哪些，或知道为什么同职会保留要查的类别。

### 3919

推论　[`rosterCriterion`](../../PhilosophyLean/Brandom.lean#L2672)

角色和词项可判等时，名册对每个测试都能算对全域的分配判断，当且仅当它列齐了与样本同职的项。

~~~text
∀(T, R : 𝒰) (inst : DecidableEq(R)) (inst′ : DecidableEq(T)) (entries : List(T)) (role : T → R) (s : T) . (∀(check : T → 𝔹) . elaborate(entries, role, s, check) = true ↔ distributed(λ(x : T) . ⊤, role, s, λ(t : T) . check(t) = true)) ↔ (∀(t : T) . sameRole(role, s, t) ⟶ t ∈ entries)
~~~

**范围**　用是否在名册内作一次测试便能检出漏列。其他角色可以漏列。

### 3920

推论　[`sampleAlone`](../../PhilosophyLean/Brandom.lean#L2693)

若测试对同职替换保持，单列样本就足以算出全域同职项是否都通过。

~~~text
∀(T, R : 𝒰) (inst : DecidableEq(R)) (role : T → R) (s : T) (check : T → 𝔹) . respects(role, λ(t : T) . check(t) = true) ⟶ (elaborate(s ∷ [], role, s, check) = true ↔ distributed(λ(x : T) . ⊤, role, s, λ(t : T) . check(t) = true))
~~~

**范围**　样本自己提供存在见证。难点移到为何这项检验在同职范围内保持。

### 3921

推论　[`categoryFromUses`](../../PhilosophyLean/Brandom.lean#L3069)

若每个句法位置能否容纳某词都只看它的角色，那么满足全部必需位置的条件也容许同职替换。

~~~text
∀(T, R, I : 𝒰) (role : T → R) (fits : T → I → Prop) (required : I → Prop) . (∃(table : R → I → Prop) . ∀(t : T) (i : I) . fits(t, i) ↔ table(role(t), i)) ⟶ respects(role, λ(t : T) . ∀(i : I) . required(i) ⟶ fits(t, i))
~~~

**范围**　要解释形容词分类，还须指定哪些位置共同刻画该类别。

## 把分类作用解释为指称的依据

[第七章第 265–268 页，注 45](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=280>)

> permissive

承认跨范畴名词化表达能给语言表达分类以后，还要说明为什么这种作用能穷尽语义。第 268 页注 45 提到用等价关系确定抽象原则。以下保留普通名称原有的所指或指称失败，试作容许抽象指称的解释。

### 3922

概念与条件　[`commonReferent`](../../PhilosophyLean/Brandom.lean#L2724)

两种解释对所有普通名称的指称完全一致。在准许名词化项指称角色的解释下，两项有所指相同当且仅当样本同职。

~~~text
∀(N, X, T, R : 𝒰) (ordinary : N → Option(X)) (role : T → R) . (∀(n : N) (o : X ⊎ R) . refers(ordinary, role, false, inl(n), o) ↔ refers(ordinary, role, true, inl(n), o)) ∧ (∀(s, t : T) . (∃(o : X ⊎ R) . refers(ordinary, role, true, inr(s), o) ∧ refers(ordinary, role, true, inr(t), o)) ↔ sameRole(role, s, t))
~~~

**范围**　把通常对象和角色置于不同分支。另一解释直接不给名词化项指称。

### 3923

推论　[`abstractorFromTests`](../../PhilosophyLean/Brandom.lean#L2744)

以样本在选定规范检验中的表现作所指，两名词化项同指当且仅当各自分类所得的全部分配判断一致。

~~~text
∀(N, X, T, I : 𝒰) (ordinary : N → Option(X)) (test : I → T → Prop) (keep : I → Prop) (a, b : T) . (∃(o : X ⊎ (I → Prop)) . refers(ordinary, signature(test, keep), true, inr(a), o) ∧ refers(ordinary, signature(test, keep), true, inr(b), o)) ↔ (∀(p : T → Prop) . (∀(t : T) . similar(test, keep, a, t) ⟶ p(t)) ↔ (∀(t : T) . similar(test, keep, b, t) ⟶ p(t)))
~~~

**范围**　可对分类范围作任意谓词检验。把检验结果当成所指采用了注 45 提示的一种扩展办法。

### 3924

推论　[`agreementCriterion`](../../PhilosophyLean/Brandom.lean#L2782)

对普通谓述、性质归类和例示三种原子句，两解释真值全同，当且仅当同职词在形容词资格及对每个对象的适用上全同。

~~~text
∀(N, X, T, R : 𝒰) (ordinary : N → Option(X)) (role : T → R) (adj : T → Prop) (applies : T → X → Prop) . (∀(q : Atom(X, T)) . content(ordinary, role, adj, applies, false, q) ↔ content(ordinary, role, adj, applies, true, q)) ↔ respects(role, adj) ∧ (∀(x : X) . respects(role, λ(t : T) . applies(t, x)))
~~~

**范围**　一路按原谓述及全体同职项判定，另一路经角色寻找某个相应实例。后者有见证未必保证全体合格。

### 3925

反例　[`pragmaticGap`](../../PhilosophyLean/Brandom.lean#L2811)

若同职保持这两项判断，又给有一个样本，便有解释禁止名词化项指称，有解释准许并实现它，凭三类句子的整张真值表无法分辨。

~~~text
∀(N, X, T, R : 𝒰) (ordinary : N → Option(X)) (role : T → R) (s : T) (adj : T → Prop) (applies : T → X → Prop) . respects(role, adj) ⟶ (∀(x : X) . respects(role, λ(t : T) . applies(t, x))) ⟶ semanticRestriction(refers(ordinary, role, false), isNominal) ∧ ¬semanticRestriction(refers(ordinary, role, true), isNominal) ∧ ¬(∃(test : (Atom(X, T) → Prop) → Prop) . ∀(b : 𝔹) . test(content(ordinary, role, adj, applies, b)) ↔ semanticRestriction(refers(ordinary, role, b), isNominal))
~~~

**范围**　词汇及角色表固定。若增加直接谈指称的句子，须重新检查可区分性。

### 3926

例证　[`twoLanguages`](../../PhilosophyLean/Brandom.lean#L2839)

两路解释的原子句表逐项相同。两路都把 (真,假) 判为性质，(假,真) 不判为性质，真对象例示 (真,真)，假对象则不例示。普通名真指真对象，假无所指。第一路的所有名词化项都无所指。第二路中来自两种语言的 (真,假) 与 (真,真) 名词化后指到同一项。

~~~text
[ordinary : 𝔹 → Option(𝔹) ≔ λ(n : 𝔹) . if n = true then some(true) else none] [role : 𝔹 × 𝔹 → 𝔹 ≔ λ(t : 𝔹 × 𝔹) . π₁(t)] [adj : 𝔹 × 𝔹 → Prop ≔ λ(t : 𝔹 × 𝔹) . π₁(t) = true] [applies : 𝔹 × 𝔹 → 𝔹 → Prop ≔ λ(t : 𝔹 × 𝔹) (x : 𝔹) . π₁(t) = x] [table : 𝔹 → Atom(𝔹, 𝔹 × 𝔹) → Prop ≔ content(ordinary, role, adj, applies)] (∀(q : Atom(𝔹, 𝔹 × 𝔹)) . table(false, q) ↔ table(true, q)) ∧ (∀(b : 𝔹) . table(b, property(⟨true, false⟩)) ∧ ¬table(b, property(⟨false, true⟩)) ∧ table(b, exemplifies(true, ⟨true, true⟩)) ∧ ¬table(b, exemplifies(false, ⟨true, true⟩)) ∧ refers(ordinary, role, b, inl(true), inl(true)) ∧ (∀(o : 𝔹 ⊎ 𝔹) . ¬refers(ordinary, role, b, inl(false), o))) ∧ semanticRestriction(refers(ordinary, role, false), isNominal) ∧ (∃(o : 𝔹 ⊎ 𝔹) . refers(ordinary, role, true, inr(⟨true, false⟩), o) ∧ refers(ordinary, role, true, inr(⟨true, true⟩), o))
~~~

**范围**　第一位记录作用，第二位区分语言，适用性只看第一位和对象。

## 从未有过语言的世界与虚拟表达式类型

[第七章第 244、269 页，参看第五章第 195–197 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=281>)

> narrow sense

没有英语还可举德语例。连说话者都没有时，塞拉斯把仅在可能语言里出现的表达式类型也算入。布兰顿在第 269 页进一步追问，这些项要怎样算在狭义世界之内。以下用可及历史中的实际使用代表虚拟类型。

### 3908

推论　[`virtualLanguages`](../../PhilosophyLean/Brandom.lean#L2344)

假定有项在某段历史中实际使用，该历史就有使用者。设样本 s 属于所论类别，同职项的归类一致。在每段从无使用者的历史中，实际域上的分配判断都失败。虚拟域上的判断在所有这类历史中都成立，当且仅当从每段这样的历史都能到达一段有使用者且实际用到与 s 同职的表达式的历史。

~~~text
∀(T, R, I, W : 𝒰) (users : W → I → Prop) (actual : W → T → Prop) . (∀(w : W) (t : T) . actual(w, t) ⟶ (∃(i : I) . users(w, i))) ⟶ (∀(access : W → W → Prop) (role : T → R) (s : T) (category : T → Prop) . category(s) ⟶ respects(role, category) ⟶ (∀(w : W) . neverUsers(users, w) ⟶ ¬distributed(actual(w), role, s, category)) ∧ ((∀(w : W) . neverUsers(users, w) ⟶ distributed(virtualAt(access, actual, w), role, s, category)) ↔ (∀(w : W) . neverUsers(users, w) ⟶ (∃(v : W) . access(w, v) ∧ (∃(i : I) . users(v, i)) ∧ (∃(t : T) . actual(v, t) ∧ role(t) = role(s))))))
~~~

**范围**　分类要求非空。可及性须另给，不能从一段历史的前后关系直接读出。

### 3928

概念与条件　[`localVirtual`](../../PhilosophyLean/Brandom.lean#L3078)

给定样本，虚拟分配判断成立当且仅当可及处有同职实例，且每个可及处的同职实例都属所说类别。

~~~text
∀(W, T, R : 𝒰) (access : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop) . distributed(virtualAt(access, actual, w), role, s, cat) ↔ (∃(v : W) (t : T) . access(w, v) ∧ actual(v, t) ∧ role(t) = role(s)) ∧ (∀(v : W) (t : T) . access(w, v) ⟶ actual(v, t) ⟶ role(t) = role(s) ⟶ cat(t))
~~~

**范围**　只检查这个样本所在的一组，不预设全语言每一角色都固定语法类别。

### 3927

例证　[`virtualScope`](../../PhilosophyLean/Brandom.lean#L2367)

本地没有实际用例，虚拟分类却成立。两个候选对象域保留同一个普通对象，仅较大的域含与样本同职的表达式类型。

~~~text
∃(actual : 𝔹 → 𝔹 → Prop) (narrow, wide : Option(𝔹) → Prop) (role : 𝔹 → 𝔹) (s : 𝔹) . (∀(t : 𝔹) . ¬actual(false, t)) ∧ distributed(virtualAt(λ(x, x′ : 𝔹) . ⊤, actual, false), role, s, λ(t : 𝔹) . t = true) ∧ narrow(none) ∧ wide(none) ∧ (∀(t : Option(𝔹)) . narrow(t) ⟶ wide(t)) ∧ ¬(∃(t : 𝔹) . narrow(some(t)) ∧ sameRole(role, s, t)) ∧ (∃(t : 𝔹) . wide(some(t)) ∧ sameRole(role, s, t))
~~~

**范围**　可及记录和对象域分别设置，跨域的存在承诺尚待说明。

### 3943

推论　[`localDemand`](../../PhilosophyLean/Brandom.lean#L3050)

若本地无一实际用例，又要求每个本地类型都实际用过，则不能把已成立的虚拟分类中所有同职项都算成本地类型。

~~~text
∀(W, T, R : 𝒰) (A : W → W → Prop) (actual : W → T → Prop) (w : W) . (∀(t : T) . ¬actual(w, t)) ⟶ (∀(role : T → R) (s : T) (cat, localType : T → Prop) . distributed(virtualAt(A, actual, w), role, s, cat) ⟶ (∀(t : T) . localType(t) ⟶ actual(w, t)) ⟶ ¬(∀(t : T) . virtualAt(A, actual, w, t) ⟶ role(t) = role(s) ⟶ localType(t)))
~~~

**范围**　已成立的分类提供至少一个见证，冲突用到了必须在本地实现的要求。

### 3932

推论　[`narrowTransfer`](../../PhilosophyLean/Brandom.lean#L3156)

每次虚拟分类成立都能在狭义域找到同职项，当且仅当可能域里每种实际占用的角色在狭义域都有代表。

~~~text
∀(T, R : 𝒰) (possible, narrow : T → Prop) (role : T → R) . (∀(s : T) (p : T → Prop) . distributed(possible, role, s, p) ⟶ (∃(t : T) . narrow(t) ∧ sameRole(role, s, t))) ↔ (∀(u : T) . possible(u) ⟶ (∃(t : T) . narrow(t) ∧ role(t) = role(u)))
~~~

**范围**　必要性可取恒真测试。这只要求代表，不必逐个接纳所有可能类型。

## 扩大所考虑的语言范围

[第七章第 239–244、264、269 页，参看第五章第 196–197 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=256>)

> virtual ones

点引号是为了保留跨语言的分类。扩大所考虑的可能语言时，若按原先的作用分类会纳入文法类别不同的表达，旧判断就要复查。这是项目对可能语言方案的进一步检验。

### 3941

推论　[`extend`](../../PhilosophyLean/Brandom.lean#L3010) · [C48](../../READINGS.md#c48)

在起点扩大可及范围，原分类已成立，则新分类成立当且仅当扩展范围中每项实际同职者都合格。

~~~text
∀(W, T, R : 𝒰) (A, B : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop) . (∀(v : W) . A(w, v) ⟶ B(w, v)) ⟶ distributed(virtualAt(A, actual, w), role, s, cat) ⟶ (distributed(virtualAt(B, actual, w), role, s, cat) ↔ (∀(v : W) . B(w, v) ⟶ (∀(t : T) . actual(v, t) ⟶ role(t) = role(s) ⟶ cat(t))))
~~~

**范围**　存在见证由旧范围带过来，剩下的全称条件仍遍历整个新范围。

### 3929

推论　[`extensionTest`](../../PhilosophyLean/Brandom.lean#L3094)

在同样的扩大条件下，保留分类当且仅当新增历史中没有同职而不合格者。

~~~text
∀(W, T, R : 𝒰) (a, b : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop) . (∀(v : W) . a(w, v) ⟶ b(w, v)) ⟶ distributed(virtualAt(a, actual, w), role, s, cat) ⟶ (distributed(virtualAt(b, actual, w), role, s, cat) ↔ (∀(v : W) (t : T) . b(w, v) ⟶ ¬a(w, v) ⟶ actual(v, t) ⟶ role(t) = role(s) ⟶ cat(t)))
~~~

**范围**　把旧范围内已经通过的部分扣掉，就只须检验新增处。

### 3901

反例　[`widening`](../../PhilosophyLean/Brandom.lean#L3036) · [C50](../../READINGS.md#c50)

起点无用例，先只纳入合格项，扩展后加入同职而异类的一项，分类便失败。细分角色可以恢复分类。

~~~text
∃(actual : Option(𝔹) → 𝔹 → Prop) (A, B : Option(𝔹) → Option(𝔹) → Prop) . (∀(t : 𝔹) . ¬actual(none, t)) ∧ (∀(v : Option(𝔹)) . A(none, v) ⟶ B(none, v)) ∧ distributed(virtualAt(A, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧ ¬distributed(virtualAt(B, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧ distributed(virtualAt(B, actual, none), id, true, λ(t : 𝔹) . t = true)
~~~

**范围**　新角色直接按两项本身区分。语言分析还须说明为何这种区分确实关乎用途。

### 3942

推论　[`stable`](../../PhilosophyLean/Brandom.lean#L3023) · [C49](../../READINGS.md#c49)

已有非空分类能经受任意可及范围扩展，当且仅当凡在某处实际出现且与样本同职的项全数合格。

~~~text
∀(W, T, R : 𝒰) (A : W → W → Prop) (actual : W → T → Prop) (w : W) (role : T → R) (s : T) (cat : T → Prop) . distributed(virtualAt(A, actual, w), role, s, cat) ⟶ ((∀(B : W → W → Prop) . (∀(v : W) . A(w, v) ⟶ B(w, v)) ⟶ distributed(virtualAt(B, actual, w), role, s, cat)) ↔ (∀(t : T) . (∃(v : W) . actual(v, t)) ⟶ role(t) = role(s) ⟶ cat(t)))
~~~

**范围**　允许把所有历史都纳入一次扩展。若只允许部分扩展，必要条件会减弱。

### 3930

例证　[`twoExtensions`](../../PhilosophyLean/Brandom.lean#L3113)

可让定律在所有历史中恒真，指定历史从无使用者，每段历史只要有实际实例就有使用者。从指定处看可及历史中的实际实例，以 true 为样本并只认可 true，粗分两项为同职时，起初有同职实例且全合格，扩大可及范围后这一判断失效。改为逐项分职，扩大后这一判断又成立。

~~~text
∃(users : Option(𝔹) → 𝟙 → Prop) (actual : Option(𝔹) → 𝔹 → Prop) (a, b : Option(𝔹) → Option(𝔹) → Prop) (law : Option(𝔹) → 𝟙 → Prop) . neverUsers(users, none) ∧ (∀(v : Option(𝔹)) (t : 𝔹) . actual(v, t) ⟶ users(v, ⋆)) ∧ constantInTime(law) ∧ (∀(w : Option(𝔹)) (i : 𝟙) . law(w, i)) ∧ (∀(v : Option(𝔹)) . a(none, v) ⟶ b(none, v)) ∧ distributed(virtualAt(a, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧ ¬distributed(virtualAt(b, actual, none), λ(x : 𝔹) . ⋆, true, λ(t : 𝔹) . t = true) ∧ distributed(virtualAt(b, actual, none), id, true, λ(t : 𝔹) . t = true)
~~~

**范围**　时间只给一点，定律恒真。定律在无人世界成立不提供语法归类信息。

### 3931

推论　[`silentTests`](../../PhilosophyLean/Brandom.lean#L3138)

若时间内恒定、使用须有人，且同职保持样本所属类别，要在每段无人历史里同时有全时定律和虚拟分类，恰需各段在所取时刻有该定律并各有一条通到同职使用的路径。

~~~text
∀(W, T, R, I : 𝒰) (users, law : W → I → Prop) . constantInTime(law) ⟶ (∀(i : I) (actual : W → T → Prop) . (∀(w : W) (t : T) . actual(w, t) ⟶ (∃(j : I) . users(w, j))) ⟶ (∀(a : W → W → Prop) (role : T → R) (s : T) (cat : T → Prop) . cat(s) ⟶ respects(role, cat) ⟶ ((∀(w : W) . neverUsers(users, w) ⟶ (∀(j : I) . law(w, j)) ∧ distributed(virtualAt(a, actual, w), role, s, cat)) ↔ (∀(w : W) . neverUsers(users, w) ⟶ law(w, i)) ∧ (∀(w : W) . neverUsers(users, w) ⟶ (∃(v : W) . a(w, v) ∧ (∃(j : I) . users(v, j)) ∧ (∃(t : T) . actual(v, t) ∧ role(t) = role(s)))))))
~~~

**范围**　前一部分用时间恒定，后一部分用跨历史见证。第 197 页注 30 的去真运算只涉及前者所用的时间。

## 可用真正单称词命名的范围

[第七章第 267、269–272 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=282>)

> nameables

某词有资格用来指称，实际使用时仍可指称失败。布兰顿把实物论的要求写成真实存在者能由真正单称词指称。由一类表达没有指称过渡到相应对象根本不存在，须检查还有哪些命名途径。

### 3939

反例　[`semantic_gap`](../../PhilosophyLean/Brandom.lean#L167)

令争议中的名词化项全无指称，一个对象有普通名称，仍可另有一个没有名称的对象。

~~~text
∃(refers : 𝔹 → 𝔹 → Prop) . semanticRestriction(refers, λ(n : 𝔹) . n = true) ∧ refers(false, false) ∧ (∃(o : 𝔹) . ∀(n : 𝔹) . ¬refers(n, o))
~~~

**范围**　只查固定名表。表中缺名还没有排除可能的命名。

### 3940

推论　[`extra_reference_premises`](../../PhilosophyLean/Brandom.lean#L176)

若每个对象都已有名称，能指抽象对象的又只能是无指称的那类名词化项，就不存在抽象对象。

~~~text
∀(Name, Obj : 𝒰) (refers : Name → Obj → Prop) (nominal : Name → Prop) (abstractObject : Obj → Prop) . semanticRestriction(refers, nominal) ⟶ (∀(o : Obj) . ∃(n : Name) . refers(n, o)) ⟶ (∀(n : Name) (o : Obj) . refers(n, o) ⟶ abstractObject(o) ⟶ nominal(n)) ⟶ (∀(o : Obj) . ¬abstractObject(o))
~~~

**范围**　要求现成名称强于可命名。还把通向抽象对象的其他命名途径全排除了。

### 3933

推论　[`exclusionCriterion`](../../PhilosophyLean/Brandom.lean#L2892)

凡真正名称在任何场合都指不到的类别均无真实成员，当且仅当每个真实对象都可由真正名称指到。

~~~text
∀(N, W, O : 𝒰) (real : O → Prop) (genuine : N → Prop) (ref : W → N → O → Prop) (inst : DecidablePred(nameable(genuine, ref))) . (∀(kind : O → Prop) . outsideRange(genuine, ref, kind) ⟶ (∀(x : O) . real(x) ⟶ ¬kind(x))) ↔ reism(real, genuine, ref)
~~~

**范围**　取只含待查对象的类别，另用可命名性可判定把双重否定还原为肯定。

### 3934

推论　[`limitedBridge`](../../PhilosophyLean/Brandom.lean#L2911)

若目标类真实成员都应可由真正名称指到，然而指到该类者必是被排除的跨范畴名词化项，就没有该类真实成员。

~~~text
∀(N, W, O : 𝒰) (real, kind : O → Prop) (cross, genuine : N → Prop) (ref : W → N → O → Prop) . (∀(n : N) . cross(n) ⟶ ¬genuine(n)) ⟶ (∀(w : W) (n : N) (x : O) . ref(w, n, x) ⟶ kind(x) ⟶ cross(n)) ⟶ (∀(x : O) . real(x) ⟶ kind(x) ⟶ nameable(genuine, ref, x)) ⟶ (∀(x : O) . real(x) ⟶ ¬kind(x))
~~~

**范围**　把可命名要求限在目标类已足够，仍须封住通向该类的其他名称。

## 一次游泳的名字

[第七章第 271 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=283>)

> particular swimming

游泳、加热等动名词可能用来谈个别事件。布兰顿指出，塞拉斯没有专论此例，而晚期关于过程的看法又使这类用法格外值得检查。

### 3935

例证　[`gerundFork`](../../PhilosophyLean/Brandom.lean#L2924)

可给两种解释，共用一套真名资格。指定的动名词 some true 不是真名，some false 是真名。两种解释都在一切场合禁止前一词指称，当下都用 none 指首个对象，且没有词指这次游泳。把二者都算作真实对象时，二者都能在某处由真名指到恰好在模式 true 成立。

~~~text
∃(ref : 𝔹 → 𝔹 → Option(𝔹) → 𝔹 → Prop) (genuine : Option(𝔹) → Prop) . ¬genuine(some(true)) ∧ genuine(some(false)) ∧ (∀(mode, w : 𝔹) . semanticRestriction(ref(mode, w), λ(n : Option(𝔹)) . n = some(true))) ∧ (∀(mode : 𝔹) . ref(mode, false, none, false) ∧ (∀(n : Option(𝔹)) . ¬ref(mode, false, n, true))) ∧ (∀(mode : 𝔹) . reism(λ(x : 𝔹) . ⊤, genuine, ref(mode)) ↔ mode = true)
~~~

**范围**　禁令只落在标出的一个词上。以别名称事件是一种备选安排。

### 3936

推论　[`eventDilemma`](../../PhilosophyLean/Brandom.lean#L3168)

若一切真实者都可由真正的名称指到，则对每一真实对象，或有某处的真正名称指到它而该名非动名词，或有某处的真正名称指到它而该名是动名词。

~~~text
∀(W, O, N : 𝒰) (real : O → Prop) (genuine, gerund : N → Prop) (ref : W → N → O → Prop) . reism(real, genuine, ref) ⟶ (∀(x : O) . real(x) ⟶ (∃(w : W) (n : N) . genuine(n) ∧ ref(w, n, x) ∧ ¬gerund(n)) ∨ (∃(w : W) (n : N) . genuine(n) ∧ ref(w, n, x) ∧ gerund(n)))
~~~

**范围**　两种途径可以兼有。该分类没有预断哪个具体用例算真正名称。

## 科学描述和无名对象

[第七章第 272 页，参看第一章第 30–32 页](<https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf#page=284>)

> reistic

末页回到「科学是尺度」在描述和解释中的限定。布兰顿认为即使只算可描述的东西，如何解释描述所用的语言依然有余地，实物论的可命名承诺需要独立承担。

### 3937

推论　[`descriptionCriterion`](../../PhilosophyLean/Brandom.lean#L2951)

扩大对象域后，所有仅据一元描述资料作的存在判断不变，当且仅当大域各对象在小域里都有描述资料相同的对应者。

~~~text
∀(O, C : 𝒰) (profile : O → C) (small, large : O → Prop) . (∀(x : O) . small(x) ⟶ large(x)) ⟶ ((∀(p : C → Prop) . (∃(x : O) . small(x) ∧ p(profile(x))) ↔ (∃(x : O) . large(x) ∧ p(profile(x)))) ↔ (∀(x : O) . large(x) ⟶ (∃(y : O) . small(y) ∧ profile(y) = profile(x))))
~~~

**范围**　可以直接测是否具有某份完整资料。带同一号数出有几个对象的句子超出了范围。

### 3938

反例　[`scienceAndNames`](../../PhilosophyLean/Brandom.lean#L2970)

在三项的域上，可以使凡描述用语都在科学范围内，起明示作用的用语都不作描述，指定词 none 负责明示且在两种情形中都无指称。每个对象配有两种科学描述之一。小域已有描述不同的两项，且每项在某种情形下都能由真正名称指到。扩大到全域，一切仅按描述值判断的存在句都不变，普遍可命名性却不再成立。

~~~text
∃(practice : Use(Option(𝔹))) (sci : Option(𝔹) → Prop) (profile : Option(𝔹) → 𝔹) (small, genuine : Option(𝔹) → Prop) (ref : 𝔹 → Option(𝔹) → Option(𝔹) → Prop) . scientificScope(practice, sci) ∧ exclusive(practice) ∧ makesExplicit(practice, none) ∧ (∀(x : Option(𝔹)) . describes(practice, some(profile(x))) ∧ sci(some(profile(x)))) ∧ (∃(x, y : Option(𝔹)) . small(x) ∧ small(y) ∧ profile(x) ≠ profile(y)) ∧ (∀(w : 𝔹) . semanticRestriction(ref(w), λ(n : Option(𝔹)) . n = none)) ∧ (∀(p : 𝔹 → Prop) . (∃(x : Option(𝔹)) . small(x) ∧ p(profile(x))) ↔ (∃(x : Option(𝔹)) . ⊤ ∧ p(profile(x)))) ∧ reism(small, genuine, ref) ∧ ¬reism(λ(x : Option(𝔹)) . ⊤, genuine, ref)
~~~

**范围**　新对象同某个旧对象共用描述值。这检验描述与命名的推论关系，未给出真实科学对象的分类。
