# 韦瑟森　逐条核读

[著述与体系](../../systems/Weatherson.md) · [总目](../README.md) · [数据](../readings/15-Weatherson.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 筹办晚餐时对花生过敏的判断

[第一章第 7、19–20 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=16>)

> allergic to peanuts

给朋友准备晚餐，可以从菜橱里的食材和客人的喜好想起。若要用花生，客人对花生不过敏这件事，即使把握超过了原来选定的门槛，仍可能须先问清。韦瑟森据此反对用一个低于绝对确定性的固定下限决定一切探究的起点。

### 4113

概念与条件　[`startingWithAnAllergyJudgment`](../../PhilosophyLean/RelativityBooks.lean#L960)

若对每一道低于绝对确定性的门槛，都可能有一顿晚餐，证据的支持虽已超过它，筹办者仍不宜把客人对花生不过敏当作已定，就没有这样一道门槛能让所有超过它的晚餐情形都适宜作此假定。

~~~text
∀(T, D : 𝒰) (shortOfCertainty : T → Prop) (above : D → T → Prop) (mayAssumeNoAllergy : D → Prop) . (∀(t : T) . shortOfCertainty(t) ⟶ (∃(d : D) . above(d,t) ∧ ¬mayAssumeNoAllergy(d))) ⟶ ¬(∃(t : T) . shortOfCertainty(t) ∧ (∀(d : D) . above(d,t) ⟶ mayAssumeNoAllergy(d)))
~~~

**范围**　先给门槛，再说证据刚好超过它的情形。可对任一所选门槛这样举例，是取自第 7 页的论证前提。这里的结论只说把握本身是否已够。

## 以理性行动为据的反怀疑论论证

[第一章第 12–13 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=22>)

> some actions are rational

经由亚当森和加内里所述的正理派材料，韦瑟森引出一段很短的论证。他称许这段话把反怀疑论的结论立在知识的实践性质上。书中另有一层关切，即人已知道的事怎样参与探究。

### 4111

推论　[`action_witness`](../../PhilosophyLean/RelativityBooks.lean#L982)

确有理性行动，凡理性行动都至少依据一件已知之事，因此确有已知之事。

~~~text
∀(A, P : 𝒰) (rational : A → Prop) (based : A → P → Prop) (knows : P → Prop) . (∃(a : A) . rational(a)) ⟶ (∀(a : A) . rational(a) ⟶ (∃(p : P) . based(a, p) ∧ knows(p))) ⟶ (∃(p : P) . knows(p))
~~~

**范围**　韦瑟森以 More bluntly 引出自己的扼要说法。前提是以知识为据，方向从理性行动到它所依据的知识。

## 找猫用不着汉尼拔越过阿尔卑斯山的年份

[第一章第 14 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=23>)

> where the cat is

探究从什么开始、探究什么、以什么为目的，第 14 页分开讨论。知道汉尼拔越过阿尔卑斯山是哪一年，找猫时也可以说对年份有足够把握。若这个年份不该用，理由在于它与找猫无关。

### 4112

例证　[`hannibalAndTheCat`](../../PhilosophyLean/RelativityBooks.lean#L950)

找猫时，若已知之事的把握就已够用，不相关的事实不宜用作起点，而且确实知道汉尼拔越过阿尔卑斯山的年份，这件事又与找猫无关，就对这年份有足够把握，却不宜取它为起点。

~~~text
∀(P : 𝒰) (known, certainEnough, irrelevant, usable : P → Prop) (year : P) . (∀(p : P) . known(p) ⟶ certainEnough(p)) ⟶ (∀(p : P) . irrelevant(p) ⟶ ¬usable(p)) ⟶ known(year) ⟶ irrelevant(year) ⟶ certainEnough(year) ∧ ¬usable(year)
~~~

**范围**　原文说大概不该这样用。证明以不相关为条件。certainEnough 限于把握这一项，usable 是在找猫时可以采用。

## 估计命题本身的概率

[第一章第 20 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=29>)

> as precisely as possible the probability

这里要尽可能精确地说明证据给 p 多大支持。先把 p 当作已定，答案就成了 1。答案真是 1 的情形须留出来。第 20 页还说，不合宜的起点有时也会让人凭错误的理由得到正确的答案。

### 4114

推论　[`inquiringIntoTheProbability`](../../PhilosophyLean/RelativityBooks.lean#L972)

设在正要估计 p 的概率时，若知道 p，起初就可适当地把 p 当作已定，且在这里能这样做就会得出正确的概率。若把 p 当作已定便答成 1，正确答案却不是 1，就不能说当事人在这项探究中知道 p。

~~~text
∀(P, V : 𝒰) (answerIfSettled, correctAnswer : P → V) (proper, known : P → Prop) (one : V) . (∀(p : P) . known(p) ⟶ proper(p)) ⟶ (∀(p : P) . proper(p) ⟶ answerIfSettled(p) = correctAnswer(p)) ⟶ ∀(p : P) . answerIfSettled(p) = one ⟶ correctAnswer(p) ≠ one ⟶ ¬known(p)
~~~

**范围**　这里从答错说明起点不合宜。即使碰巧答对，从何得来仍有关系。one 只标出 1，没有限定其余可能取值的数目。

## 阿妮莎答对了蓝字那句

[第二章第 25–26、28 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=35>)

> because it creates a needless risk

第 25 页先交代游戏的两次选择，挑一种颜色，再说那种颜色写的话是真是假。红字写二加二等于四，蓝字写阿金库尔战役发生在 1415 年。阿妮莎读到过这个年份，选了蓝字，答真，拿到五十美元。韦瑟森第 28 页说明，用作出发点的直觉是这样选冒了多余的风险。她在局中是否知道年份，要由后文论证。

### 4115

例证　[`anisa_risk`](../../PhilosophyLean/RelativityBooks.lean#L339)

红蓝两句都真时，选蓝答真和选红答真都得五十。只固定红字为真，选红答真在每一列都至少一样好，其中一列严格较好。

~~~text
prize(blueTrue, ⟨true, true⟩) = 50 ∧ prize(redTrue, ⟨true, true⟩) = 50 ∧ WeaklyBeats(prize, redFixed, redTrue, blueTrue)
~~~

**范围**　保留了蓝字那句若错会怎样的一列。这张表本身没有判定阿妮莎可否略去那一列。

### 4343

推论　[`beaten_not_best`](../../PhilosophyLean/RelativityBooks.lean#L323)

若甲弱支配乙，乙便做不到在所有保留的列里都至少同每个选项一样好。

~~~text
∀(W, Act : 𝒰) (t : Table(Act, W)) (d : W → Prop) (a, b : Act) . WeaklyBeats(t, d, a, b) ⟶ ¬Best(t, d, b)
~~~

**范围**　用甲胜过乙的那一列即可。逐列比较的结果怎样影响选择，另有论证。

## 理论对阿妮莎的判断

[第二章第 29–32 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=41>)

> Does the theory say that Anisa knew last night

第 32 页依次列出作者的三个问题。阿妮莎昨晚读完书时知不知道年份，在游戏中选蓝答真是否合理，作选择时还知不知道年份。前一个回答有时已经决定理论在这套分法中的归属。

### 4116

概念与条件　[`anisa_families`](../../PhilosophyLean/RelativityBooks.lean#L990)

昨晚不知归入怀疑论。昨晚知道且如今这样选合理，归入认识主义。若昨晚知道，如今这样选却不合理，作选择时已不知归入实用主义，仍知归入正统说。

~~~text
∀(home, reasonable, game : Prop) . ¬home ∨ home ∧ reasonable ∨ home ∧ ¬reasonable ∧ ¬game ∨ home ∧ ¬reasonable ∧ game
~~~

**范围**　第 32 页在第二问答是便归类。第 30 页介绍的典型认识主义还主张作选择时仍知。

## 推广到 Hero 的事例时逐次缩小所考察的范围

[第二章第 33–34 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=42>)

> restrict attention to those cases where they do know

韦瑟森把阿妮莎的情形推广到一类事例。Hero 起初凭很强的证据相信 p，后来遇到一种只在 p 时最优的冒险选项，并把 p 用于决定冒险。第 33 页先用 generally，再用 every case，最后问余下的事例中有没有一例，正因有了这一选择而使 Hero 失去知识。

### 4117

概念与条件　[`hero_families`](../../PhilosophyLean/RelativityBooks.lean#L1003)

不承认起初一般知道，归入怀疑论。承认一般知道之后，若在起初知道的每一例中冒险都合理，归入认识主义。若其中有冒险不合理的情形，只要有一例正因得到选项而失知，就归入实用主义。若这种失知一例也没有，归入正统说。

~~~text
∀(C : 𝒰) (usually : Prop) (home, reasonable, lost : C → Prop) . ¬usually ∨ usually ∧ (∀(c : C) . home(c) ⟶ reasonable(c)) ∨ usually ∧ (∃(c : C) . home(c) ∧ ¬reasonable(c) ∧ lost(c)) ∨ usually ∧ (∃(c : C) . home(c) ∧ ¬reasonable(c)) ∧ (∀(c : C) . home(c) ⟶ ¬reasonable(c) ⟶ ¬lost(c))
~~~

**范围**　usually 记录关于这类事例通常怎样的判断。lost 特指得到选项使人失去知识。这里没有替通常给出一个比例。

## 查马里解释自己拒绝打赌的理由

[第二章第 34–35 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=44>)

> she has ended up assenting

按这里所考察的正统说，得到打赌的机会后，理性的查马里还知道战役的日期，仍会拒绝打赌。问她日期，她答 1415 年 10 月 25 日。解释拒赌时，她又承认可能会输。对话末尾，她亲口赞同战役在 1415 年、又可能不在那一年发生这整句话。韦瑟森说，按这套说法她每一步都答得再好不过，最后竟赞同了一句通常认为无法理性赞同的话。下文讨论了三种回应。

### 4118

推论　[`chamariLastAssent`](../../PhilosophyLean/RelativityBooks.lean#L1212)

若依这里的正统说查马里的每一答都可理性地给出，最后一答确是其中之一，且在这一答中赞同了摩尔悖论式的句子，又若在这里无法理性地赞同这样的句子，则按上述方式理解的正统说不能成立。

~~~text
∀(R : 𝒰) (reply, rational, moorean : R → Prop) (orthodox : Prop) (last : R) . (orthodox ⟶ (∀(r : R) . reply(r) ⟶ rational(r))) ⟶ reply(last) ⟶ moorean(last) ⟶ (∀(r : R) . moorean(r) ⟶ ¬rational(r)) ⟶ ¬orthodox
~~~

**范围**　最后一答中赞同的是 p 却可能非 p。第 35 页先考虑允许在此赞同这句话的回应。证明把不许这样赞同写明为前提。

## 谈及赌注时语境论者提出的断言标准

[第二章第 36–38 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=46>)

> would be true to say I know that p

查马里第一次交谈没有用到「知道」这个动词。韦瑟森介绍一些语境论者怎样借一句关于知识的话来评断她的断言。照他们提出的标准，要看她在当时说「我知道 p」会不会说真话。第 37–38 页又改写了交谈次序，先闲谈历史，后谈赌注。后来查马里说自己当时肯定不知道，却说当时报出年份大概是对的。原文保留了这一处「大概」。

### 4119

概念与条件　[`contextualistAssertion`](../../PhilosophyLean/RelativityBooks.lean#L1222)

固定报出日期的那句话。若在各语境中，负责地说这话当且仅当在该处说「我知道」会是真的，且解释拒赌时这样说不会是真的，那么在那里径直报日期就不合宜。

~~~text
∀(C : 𝒰) (responsible, trueToSayIKnow : C → Prop) (explaining : C) . (∀(c : C) . responsible(c) ↔ trueToSayIKnow(c)) ⟶ ¬trueToSayIKnow(explaining) ⟶ ¬responsible(explaining)
~~~

**范围**　这是韦瑟森转述的一项标准。第二段对话中后来否认当时知道，与当时自称知道会不会真，所考察的语句和说话时刻都不同。

## 获奖的保证和规则的根据

[第二章第 39–41 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=50>)

> Anisa does not super-know

阿妮莎靠史家的记载知道日期，也靠主持人的话知道规则。若因前者是转述而要求更高标准，还须交代误解规则或游戏未照规则进行的可能。第 41 页以两句话小结这段推论，第二句已经带有否定。

### 4120

校读　[`strongerTest`](../../PhilosophyLean/RelativityBooks.lean#L1232)

若选红答真能得奖达到强标准须规则也达到它，规则达到便足使年份达到，两者合起来又足使选蓝答真能得奖达到，则不能一面让红过关，一面让蓝不过关。红过关还推出并非蓝不过关。

~~~text
∀(rules, history, redWin, blueWin : Prop) . (redWin ⟶ rules) ⟶ (rules ⟶ history) ⟶ (rules ⟶ history ⟶ blueWin) ⟶ ¬(redWin ∧ ¬blueWin) ∧ (redWin ⟶ ¬(¬blueWin))
~~~

**范围**　这排除了印本第 1、2 句同真。第 41 页说的是第 1 句真而第 2 句假，按字面容许两边都过关。第 40 页的合取封闭假定用在合并红句和规则、再传到蓝句的步骤。这里依该页的推论保留两次否定。

## 蓝字换成稍繁的算术真理

[第二章第 43 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=52>)

> Thirteen times seventeen equals two hundred and twenty one

第 43 页让蓝字写十三乘十七等于二百二十一，或写一个稍繁的逻辑真理。蓝句的概率也是一，韦瑟森仍说唯一理性的选法是选红答真。若把算错的可能保留在审议的表上，又给这一列零权重，就能分别检查加权得分和逐列比较给了哪些信息。

### 4121

例证　[`arithmeticBlueUnitWeight`](../../PhilosophyLean/RelativityBooks.lean#L1242)

固定红字为真，给蓝句为真和为假两列的权重为一和零，两种答真的选法加权都得五十。保留这两列时，选红答真仍弱支配选蓝答真，后者未能逐列最优。只留两句都真一列，后者也逐列最优。

~~~text
[value : Pair → ℕ ≔ λ(a : Pair) . 1 · prize(a, ⟨true, true⟩) + 0 · prize(a, ⟨true, false⟩)] value(redTrue) = 50 ∧ value(blueTrue) = 50 ∧ WeaklyBeats(prize, redFixed, redTrue, blueTrue) ∧ ¬Best(prize, redFixed, blueTrue) ∧ Best(prize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), blueTrue)
~~~

**范围**　这张表保留了计算可能有误的一列。韦瑟森给出概率和选择上的判断，表中的两种比较是这里对此的分析。

## 帕尔温在餐馆里看见拉胡尔

[第二章第 44–45 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=54>)

> Rahul is in the restaurant

帕尔温隔着人群瞥见老友，先前还以为他住在意大利。平常她会据此考虑要不要走过去打个招呼。游戏开始，蓝字写拉胡尔在这家餐馆里。韦瑟森指出，如果这件事就在帕尔温的证据里，它的证据概率就是一。若要用概率不足解释选蓝答真不合理，同时又坚持参加游戏不改变证据，排除这件事的后果就会一直延伸到平常情形。

### 4122

推论　[`parveenEvidence`](../../PhilosophyLean/RelativityBooks.lean#L1254)

若平常算证据的到了相应游戏仍算证据，局中凡证据的证据概率为一，概率不够就达不到一，则凡在游戏中这样不够的命题，局中和平常都不能算证据。

~~~text
∀(P : 𝒰) (ordinaryEvidence, gameEvidence, probabilityOne, fallsShort : P → Prop) . (∀(p : P) . ordinaryEvidence(p) ⟶ gameEvidence(p)) ⟶ (∀(p : P) . gameEvidence(p) ⟶ probabilityOne(p)) ⟶ (∀(p : P) . fallsShort(p) ⟶ ¬probabilityOne(p)) ⟶ ∀(p : P) . fallsShort(p) ⟶ ¬gameEvidence(p) ∧ ¬ordinaryEvidence(p)
~~~

**范围**　fallsShort 记录用证据概率不足来解释选择时给出的判断。第 44 页说也可以设想证据随关切而变、知识照旧。此处推到平常情形用到了证据保留的假设。

## 赔率、得失和所用的计量单位

[第二章第 46–47 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=56>)

> The right-hand side expresses how high those odds have to be

第 46 页把稳妥选项的收益写成 S，冒险成功多得 G，失败少得 L。第 47 页比较胜算和 L 除以 G。这里用有共同分母的整数权重记录胜负的可能性，用相同单位记录得失。两边的分母都为正时，书中的严格不等式可以交叉相乘。下面先核算改变计量单位的影响。

### 4344

辅助引理　[`extend_scale`](../../PhilosophyLean/RelativityBooks.lean#L351)

先把收益或损失折成 n 倍数目的小单位再加权，等于先加权再折算。

~~~text
∀(x, y, n : ℕ) . x · (y · n) = (x · y) · n
~~~

**范围**　这里用自然数乘法结合律。

### 4345

辅助引理　[`positive_scale`](../../PhilosophyLean/RelativityBooks.lean#L357)

两个数同乘一个正整数，前一乘积较小当且仅当前一个数较小。

~~~text
∀(x, y, n : ℕ) . 0 < n ⟶ (x · n < y · n ↔ x < y)
~~~

**范围**　这里用正数保证严格的大小次序得到保留。

### 4123

推论　[`scale_invariant`](../../PhilosophyLean/RelativityBooks.lean#L361)

给定胜负权重，增益和损失同乘正整数，冒险能否严格胜过稳妥选项的结果不变。

~~~text
∀(w, l, g, d, k : ℕ) . 0 < k ⟶ (worth(w, l, g · k, d · k) ↔ worth(w, l, g, d))
~~~

**范围**　书中比较的是效用。证明只涉及两项一同按比例变动的情形。

## 达里娅可以先查日期

[第二章第 47–48 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=57>)

> Google the answer

题目问斐迪南大公遇刺的日期。达里娅昨天刚读到 1914 年 6 月 28 日。第 48 页表 2.1 写明，直接作答可能得五十美元，也可能什么都得不到。查过再答，两列都得五十减去查询费用。手机就在身边时，查一下可以极其便宜。韦瑟森先判断这时应当查，再用它说明达里娅此时的知识。

### 4124

推论　[`cheapSearch`](../../PhilosophyLean/RelativityBooks.lean#L370)

答对和答错的权重为 n 和 m，每美元折成 unit 个小单位，费用不超过奖金。总权重乘费用小于答错权重乘奖金，恰在查询后作答的加权所得严格较高时。

~~~text
∀(n, m, unit, cost : ℕ) . cost ≤ 50 · unit ⟶ ((n + m) · cost < m · (50 · unit) ↔ n · (50 · unit) < (n + m) · (50 · unit ∸ cost))
~~~

**范围**　读作金额时 unit 取正，权重之和也取正。等式变形还适用于取零的情形。换用更小的单位可以表示低于一美元的费用。

### 4126

校读　[`darjaPayoffs`](../../PhilosophyLean/RelativityBooks.lean#L1277)

按表 2.1，设费用不超过奖金。答对省下费用，答错少得奖金减费用。加权增益严格大于加权损失，等价于直接答比先查的加权所得高。增益与损失加权后相等，恰好两项打平。

~~~text
∀(n, m, unit, cost : ℕ) . cost ≤ 50 · unit ⟶ (worth(n, m, cost, 50 · unit ∸ cost) ↔ (n + m) · (50 · unit ∸ cost) < n · (50 · unit)) ∧ (m · (50 · unit ∸ cost) = n · cost ↔ (n + m) · (50 · unit ∸ cost) = n · (50 · unit))
~~~

**范围**　n、m 和 unit 取法同上一项。第 47 页用了严格不等式。若把并列最高也叫最大化，打平时两种做法都达到了最大值。

## 只在心里想象这场游戏

[第二章第 49–50 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=58>)

> she is idly musing

阿妮莎此时没有真的在玩。她在想假如轮到自己会怎么选。韦瑟森把理性选择的条件推进到她认真考虑的理论问题。在这个设想中，取年份为已定会使两种答真的选法一样好。他的判断是阿妮莎在想象中也该认为选红答真较好。

### 4128

推论　[`anisaMusing`](../../PhilosophyLean/RelativityBooks.lean#L1306)

若知道年份就须让所关心的每一题在给定年份前后有相同的理性回答，而阿妮莎正在想象自己参赛时会如何选择，原来应偏好红字，给定年份后应无差别，两者有别，则在这样想的时候她不知道年份。

~~~text
∀(Q, A : 𝒰) (interested : Q → Prop) (answer, givenDate : Q → A) (wouldChoose : Q) (preferRed, indifferent : A) (knows : Prop) . (knows ⟶ (∀(q : Q) . interested(q) ⟶ answer(q) = givenDate(q))) ⟶ interested(wouldChoose) ⟶ answer(wouldChoose) = preferRed ⟶ givenDate(wouldChoose) = indifferent ⟶ preferRed ≠ indifferent ⟶ ¬knows
~~~

**范围**　这里用第 49 页末尾的判断给出两个回答。日期只用作条件，阿妮莎当下没有参赛。

## 证据是可作基本理由的知识

[第二章第 51 页，参见第九章第 238–239 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=60>)

> which subset it is

第 51 页预告，证据是知识的一部分，哪些已知之事算作证据也受探究内容影响。若要用证据概率解释知识的变化，证据本身会变这一点就有关系。第 238–239 页回头说明他所说的基本理由。可靠史书所载的事实，讨论历史时可以直接据以推论，考察这本书有多可靠时，却也需要为它给出根据。

### 4125

概念与条件　[`historyAndTheBook`](../../PhilosophyLean/RelativityBooks.lean#L1266)

若证据恰是可作基本理由的知识，且史书所载的一件事在研究历史时算证据、考察这本书的可靠性时不算，前一项考察中就知道它且可直接以它为理由。后一项考察中，若还知道它，它便不再是基本理由。

~~~text
∀(Q, P : 𝒰) (known, basic, evidence : Q → P → Prop) (history, reliability : Q) (report : P) . (∀(q : Q) (p : P) . evidence(q, p) ↔ known(q, p) ∧ basic(q, p)) ⟶ evidence(history, report) ⟶ ¬evidence(reliability, report) ⟶ known(history, report) ∧ basic(history, report) ∧ (known(reliability, report) ⟶ ¬basic(reliability, report))
~~~

**范围**　第 239 页所举的是证据地位的变化。在考察书的可靠性时是否还知道那件事，这里留待另论。

## A 说 B 知道 p

[第二章第 52–53 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=61>)

> the rational answer for B to give

原书第 52 页两项原则的答题者都是 B。原则 A 考虑 A 所关心的题，原则 B 考虑 B 所关心的题。韦瑟森赞成 B，认为 A 可与 B 并用，又把是否接受语境论留了下来。第 11 注说，涉及自身行动的问题，有时很难说明另一个人怎样才能算在回答那一题。

### 4127

概念与条件　[`attributionRequirements`](../../PhilosophyLean/RelativityBooks.lean#L1291)

原则 A 和 B 合起来，等价于这一要求。若 A 说 B 知道 p 这句话为真，则凡 A 或 B 所关心的题，B 无条件的理性回答与给定 p 时的理性回答须相同。

~~~text
∀(Q, V : 𝒰) (speaker, subject : Q → Prop) (answerB, givenB : Q → V) (ascription : Prop) . ((ascription ⟶ (∀(q : Q) . speaker(q) ⟶ answerB(q) = givenB(q))) ∧ (ascription ⟶ (∀(q : Q) . subject(q) ⟶ answerB(q) = givenB(q)))) ↔ (ascription ⟶ (∀(q : Q) . speaker(q) ∨ subject(q) ⟶ answerB(q) = givenB(q)))
~~~

**范围**　两边都只给这句话为真的必要条件。依第 11 注，这里先就能够共同指明题目的情形处理。

## 用来推理的地图

[第三章第 55–56、58–60 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=69>)

> which map I steer by

韦瑟森先说墨尔本的 Melways 街道图册。开车赴约，报出页码和方格坐标就够了。徒步时却会缺小径和地形。接着谈酒价下限、最低工资和电价。要预估最低电价的影响，又牵涉小企业是否提前锁定三年的购电价格，理论和实践上的关切合起来就可能使他改用一个较复杂的模型。原书随后给出从地图到信念的推论，限于通常情形。

### 4130

推论　[`mapsAndBeliefs`](../../PhilosophyLean/RelativityBooks.lean#L1696)

照韦瑟森在这里给的信念解释，一项探究中相信什么，就看所循的地图把什么表示为真。若按第一项探究所循的图，p 算作真，按第二项所循的图却没有这一点，那么在第一项探究中相信 p，在第二项中就没有这一信念。

~~~text
∀(Q, M, P : 𝒰) (steersBy : Q → M) (takesAsTrue : M → P → Prop) (believes : Q → P → Prop) (i, j : Q) (p : P) . (∀(q : Q) (s : P) . believes(q, s) ↔ takesAsTrue(steersBy(q), s)) ⟶ takesAsTrue(steersBy(i), p) ⟶ ¬takesAsTrue(steersBy(j), p) ⟶ believes(i, p) ∧ ¬believes(j, p)
~~~

**范围**　差异须落在具体内容 p 上。改用更精细的图本身还没有说出这一差异。第 55 页把信念同思考时愿意采用的起点联系起来。

## 斯塔比徒步时仍用街道图

[第三章第 59–62 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=70>)

> one’s beliefs should be

斯塔比徒步时也用 Melways，作宏观经济预测仍用简单的供求模型。他知道有理由灵活些，所用的图却照旧。原文用他说明，适合某个用途是对选图的要求，实际采用什么图还得看这位使用者。第 62 页又谈到正常情形下换图的可逆性、可预料性和感受。

### 4131

例证　[`stubbornHiker`](../../PhilosophyLean/RelativityBooks.lean#L1706)

就这里的用图任务而言，若斯塔比一律用 Melways 而这本图册不适合徒步，他便没有做到处处用合宜的图，实际所用也没有一次随任务而变。

~~~text
∀(I, M : 𝒰) (suits : I → M → Prop) (uses : I → M) (hiking : I) (melways : M) . (∀(i : I) . uses(i) = melways) ⟶ ¬suits(hiking, melways) ⟶ ¬(∀(i : I) . suits(i, uses(i))) ∧ ¬(∃(i, j : I) . uses(i) ≠ uses(j))
~~~

**范围**　只须知道这本图册不适合徒步，允许有多种合宜的徒步地图。第 62 页说明信念通常怎样随关切改变，另有一段论述。

## 萨利下注时所依据的往届赛果

[第三章第 55、62–65 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=73>)

> If I’ve misremembered

A 依本季红袜队是否夺冠付五十或零。B 依本季冠军是否就是 2004 年的那支球队付六十或零。萨利记得红袜队在 2004 年夺冠。表 3.1 因而只列本季胜与不胜。麦克选的也是 B，却还顾虑自己记错了年份。韦瑟森第 64 页让萨利自己说，若记错，A 也可能付得更多。

### 4129

例证　[`sullyTableAndTheYear`](../../PhilosophyLean/RelativityBooks.lean#L1680)

萨利的表上 B 弱支配 A。若把红袜队今年夺冠、2004 年却未夺冠的情形也列入，此列 A 得五十而 B 得零，B 就不再弱支配 A。

~~~text
WeaklyBeats(redSoxBet, λ(_w : 𝔹) . ⊤, true, false) ∧ (∀(pay : Table(𝔹, Pair)) (kept : Pair → Prop) . kept(⟨true, false⟩) ⟶ pay(false, ⟨true, false⟩) = 50 ⟶ pay(true, ⟨true, false⟩) = 0 ⟶ ¬WeaklyBeats(pay, kept, true, false))
~~~

**范围**　第一张表的列只记本季赛果。第二部分的两个位置依次记本季和 2004 年。麦克仍选 B 的理由见第 63 页，原书没有给他填上具体赔率。

## 书上没有印在列标题里的事

[第三章第 62–65 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=74>)

> Each column has to take a stance

表头写红袜队本季夺冠和未夺冠。两列都把 2004 年的胜者当作红袜队，也都采用约定的付款规则，这才能填进格里的数字。第 65 页的 Given 要求，在某一可能的决定中，当事人有依这张表作支配推理的倾向，表的每一列又都肯定 p。若有一列压根不表示 p，只凭没有一列明说非 p 就还不够。

### 4132

例证　[`sullyColumns`](../../PhilosophyLean/RelativityBooks.lean#L1722)

若萨利有在这道选择中作支配推理的倾向，表又恰好保留把 2004 年夺冠记为真的各列，往届夺冠就满足 Given。本季胜与不胜各有一列，本季胜而往届未胜的情形未列入。

~~~text
∀(Q, R : 𝒰) (d : Dispositions(Q, Pair, R)) (bets : Q) . Dispositions.invokesDominance(d, bets) ⟶ (∀(w : Pair) . Dispositions.columns(d, bets, w) ↔ π₂(w) = true) ⟶ Given(d, λ(w : Pair) . π₂(w) = true) ∧ Dispositions.columns(d, bets, ⟨true, true⟩) ∧ Dispositions.columns(d, bets, ⟨false, true⟩) ∧ ¬Dispositions.columns(d, bets, ⟨true, false⟩)
~~~

**范围**　两个位置只记录两次赛果。Given 所要求的是至少一项可能的决定。这一证明只使用表 3.1 所示的那一项。

## 答出的数和据以作答的理由

[第三章第 66–67 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=76>)

> My reasons

埃尔温算战役过去了几个整世纪，直接问和先给出年份再问都答六。年份在直接回答时是他用的一个理由，在条件问法里已经给定。除去这一点，还要看他依据什么，也看什么使他给出这个答复。第 67 页韦瑟森改用自己的两次作答来说明理由的差别。一加一的结果和费马方程允许正整数解的最大指数，他都答二。后一答几乎全靠别人的告知。

### 4133

概念与条件　[`answerAndGrounds`](../../PhilosophyLean/RelativityBooks.lean#L1738)

若两次作答报出的数都是二，根据却有别，那么就数值来说答复相同，连同根据记下的两次作答却有别。

~~~text
∀(R : 𝒰) (first, second : ℕ × R) . π₁(first) = 2 ⟶ π₁(second) = 2 ⟶ π₂(first) ≠ π₂(second) ⟶ π₁(first) = π₁(second) ∧ first ≠ second
~~~

**范围**　第二个位置记录所比较的作答根据。用到埃尔温的条件问题时，原来用作理由、现已给定的年份要依第 67 页说明另作处理。

## 以年份为条件的问法

[第二章第 25–26 页，参见第三章第 65–69 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=77>)

> what options of Anisa’s maximise expected utility

给定战役在 1415 年，选蓝答真也达到了最高期望效用。韦瑟森说，未给定年份时，相应问题的答案会不同。若把所有可能的题都计入，就连只在算过去了几个世纪时也要考虑阿妮莎的游戏。他在第 69 页把检验限于当事人眼下所关心的题。

### 4346

辅助引理　[`blue_best_assuming_date`](../../PhilosophyLean/RelativityBooks.lean#L399)

在蓝句为真的每一列，选蓝答真都至少和任何选项一样好。

~~~text
Best(prize, blueFixed, blueTrue)
~~~

**范围**　这里直接比较各列的奖金。第 68 页的判断用期望效用，按奖金计值时各列都取得最高奖便足够。

### 4139

推论　[`anisaConditionalAnswer`](../../PhilosophyLean/RelativityBooks.lean#L408)

设年份满足 Given，当事人现在关心阿妮莎哪些选法使期望效用最大。若直接回答不含选蓝答真，给定年份的答复却含这一项，那么 Given 仍成立，信念的两项要求已经不能全满足。

~~~text
∀(Q, R : 𝒰) (d : Dispositions(Q, Pair, R)) (maxIncludesBlue : R → Prop) (play : Q) . Given(d, blueFixed) ⟶ Dispositions.interested(d, play) ⟶ ¬maxIncludesBlue(Dispositions.plain(d, play)) ⟶ maxIncludesBlue(Dispositions.supposing(d, blueFixed, play)) ⟶ Given(d, blueFixed) ∧ ¬BeliefConditions(d, blueFixed)
~~~

**范围**　两次答复对选蓝答真的判断取自第 68 页。只须它们在选项上有差异，这次就不能算以同样方式作答。满足 Given 所凭的那道可能的选择题，证明只取其存在。

## 新增一项关切时

[第三章第 68–70 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=78>)

> jointly sufficient for belief

第 69 页先说 Given 和相关条件问题的要求都是必要条件，再说明在哪些限定下愿意说两者合起来足够。主体须能有信念，内容须在原则上可以成为这个主体的信念。下面把只改变所关心的题这一情形单列出来。

### 4134

推论　[`oneMoreQuestion`](../../PhilosophyLean/RelativityBooks.lean#L2306)

原来相信 p，主体能有信念，p 也是它可以相信的内容。若两次都采用上述判据，所关心的题中添入一道，其他倾向不变，则仍相信 p 恰在新增的题给定 p 前后作答方式相同时。

~~~text
∀(Q, W, R : 𝒰) (capable, expressible, before, after : Prop) (d : Dispositions(Q, W, R)) (p : W → Prop) (q : Q) . BeliefProposal(capable, expressible, before, d, p) ⟶ BeliefProposal(capable, expressible, after, alsoAsk(d, q), p) ⟶ capable ⟶ expressible ⟶ before ⟶ (after ↔ plain(d, q) = supposing(d, p, q))
~~~

**范围**　作答方式包括须比较的理由。由仍相信推到新增题用必要条件，反向用到作者有所保留的充分性提议。

## “七点”与开赛时间的精度

[第三章第 70–71 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=80>)

> questions with different appropriate answers are different questions

第 70 页把注意力放在心里所想的内容。红袜队今晚几点开赛，听到“七点”，有人知道大约七点便不再想这件事，有人还在想七点几分。问话可以一字不差。韦瑟森据此提醒，若把正在考虑的题读得过于精细，就会低估当事人可以合理地取为已定的事，连带低估他所知道的事。

### 4135

推论　[`questionsAndAnswers`](../../PhilosophyLean/RelativityBooks.lean#L2327)

若两问措辞相同，“七点左右”能回答前一问，不能回答要求精确到分钟的后一问，那么所问有别，不能由措辞相同一概推出所问相同。

~~~text
∀(Q, A, S : 𝒰) (wording : Q → S) (accepts : Q → A → Prop) (approx, minute : Q) (seven : A) . wording(approx) = wording(minute) ⟶ accepts(approx, seven) ⟶ ¬accepts(minute, seven) ⟶ approx ≠ minute ∧ ¬(∀(q, r : Q) . wording(q) = wording(r) ⟶ q = r)
~~~

**范围**　把可接受的答复看作随问题内容而定。知识随精度怎样变化，还用到合理取为已定的条件。

## 回答时举出一项

[第三章第 71–72 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=81>)

> Market Lane

问披头士乐队有哪些成员，通常单报约翰·列侬还缺了其他人。问墨尔本哪里能喝到好咖啡，举出 Market Lane 就可以了。举出这一家，答话中并没有说城里只有这一家。韦瑟森也说前一种问法另有用法。

### 4136

概念与条件　[`singleAnswer`](../../PhilosophyLean/RelativityBooks.lean#L2342)

若有两个相异的合格项，只报其中指定的一项便符合至少报一个合格项的要求，达不到报全的要求。

~~~text
∀(A : 𝒰) (fits : A → Prop) (x, y : A) . fits(x) ⟶ fits(y) ⟶ y ≠ x ⟶ NamesSome(fits, λ(z : A) . z = x) ∧ ¬NamesAll(fits, λ(z : A) . z = x)
~~~

**范围**　这两项条件核对答复列出的对象。书中还说到答话是否暗示已经列全，须按用法理解。

## 迟疑和拿定主意

[第三章第 73–74 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=83>)

> I will buy this carton in particular

在超市面对一排鸡蛋，韦瑟森设想自己知道有许多盒都可以买，也知道没有哪盒是非买它不可的，仍拿不定主意。径直买下这盒便可以接受“我就买这盒”。第 74 页注 11 把这段话用到他早先以期望效用判断解释选择的做法上。

### 4137

例证　[`choiceRequiresMore`](../../PhilosophyLean/RelativityBooks.lean#L2352)

若有相异的两盒都可以买，尚未选择时未定下买哪盒，选下其中任一盒便定下来了。也没有哪盒能涵盖全部获准的选择。

~~~text
∀(A : 𝒰) (can : A → Prop) (x, y : A) . can(x) ⟶ can(y) ⟶ x ≠ y ⟶ ¬SettledChoice(can, none) ∧ SettledChoice(can, some(x)) ∧ SettledChoice(can, some(y)) ∧ ¬(∃(z : A) . ∀(a : A) . can(a) ⟶ a = z)
~~~

**范围**　用同一个许可范围检验尚未选和已选。末项只说获准的不止一盒。书中“没有哪一盒是我应当买的”另牵涉 should 的读法。

## 条件所约束的医嘱

[第三章第 74–75 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=83>)

> if the fact that the patient has hepatitis is taken as given

J 问 K，病人若有肝炎，该怎么办。书中让 K 回答做 X，X 没有指定疗法。病人实患肝炎而症状混杂时，先做检查或许更好。K 作答所依据的是已经把肝炎诊断取为给定的情形。第 75 页把这层意思带回 Relevant Conditional Questions。

### 4138

推论　[`adviceOnSupposition`](../../PhilosophyLean/RelativityBooks.lean#L2369)

若当前所考虑的情形包括实患肝炎的本例和未患病的另一情形，且非空范围内给定诊断时医嘱是做 X，则当前范围里诊断尚未给定。只取患病情形后范围非空，医嘱适用。

~~~text
∀(W : 𝒰) (openCases, hepatitis : W → Prop) (recommendX : (W → Prop) → Prop) (actual, other : W) . openCases(actual) ⟶ hepatitis(actual) ⟶ openCases(other) ⟶ ¬hepatitis(other) ⟶ (∀(d : W → Prop) . (∃(w : W) . d(w)) ⟶ FixedIn(d, hepatitis) ⟶ recommendX(d)) ⟶ ¬FixedIn(openCases, hepatitis) ∧ (∃(w : W) . openCases(w) ∧ hepatitis(w)) ∧ recommendX(λ(w : W) . openCases(w) ∧ hepatitis(w))
~~~

**范围**　把一种诊断取为给定，按所考虑的情形都符合诊断来表示。此前如何行动仍未定。

## 韦瑟森对自己旧说的说明

[第三章第 75–76 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=84>)

> Is a tautology true?

第 75 页先把旧说写简。对当事人关心的真假题 A 和数量题 Q，给定 A 所作的回答，要同再给定 p 的回答相同。对 p 的信度还须过半。恒真式的真假总在所关心的题之列。以它作 A 便得到一次条件化的比较。第 76 页说，现在把作答所用的方式也算进去，就不再要求逐一作那样的双重假定。

### 4140

推论　[`emptyAntecedent`](../../PhilosophyLean/RelativityBooks.lean#L2388)

若旧说的两项要求成立，当事人关心恒真式的真假，给定恒真式作答等于直接作答，再给定 p 作答等于只给定 p 作答，那么对他关心的各个数量题，直接的回答和给定 p 的回答相同。

~~~text
∀(Q, R, T : 𝒰) (alethic : T → Prop) (quantitative : Q → Prop) (keep, add : T → Q → R) (plain, onP : Q → R) (yes, no : ℕ) (taut : T) . OldTest(alethic, quantitative, keep, add, yes, no) ⟶ alethic(taut) ⟶ (∀(q : Q) . keep(taut, q) = plain(q)) ⟶ (∀(q : Q) . add(taut, q) = onP(q)) ⟶ (∀(q : Q) . quantitative(q) ⟶ plain(q) = onP(q))
~~~

**范围**　第一个谓词记当事人关心哪些真假题，第二个记哪些数量题。这里只用旧说中关于答复的要求。

## 假信念导致表里遗漏实况

[第三章第 76–77 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=86>)

> And whatever does obtain, might obtain.

韦瑟森接受罗斯和施罗德对他早先说法的批评。信度过半可能很合理，信念却仍会把世界说错。新说可以指出推理在哪一步出了错。条件逐项列出时，结论只在相应的条件下有根据。若每列都把假命题取为给定，表里便漏掉了实情，而实情当然可能发生。

### 4141

推论　[`falseGiven`](../../PhilosophyLean/RelativityBooks.lean#L2396)

若把 p 取为给定的倾向满足 Given 而 p 在实况为假，就有一项可能的决定，当事人会据一张非空表作支配推理，表里不含实况。

~~~text
∀(Q, W, R : 𝒰) (d : Dispositions(Q, W, R)) (p : W → Prop) (actual : W) . Given(d, p) ⟶ ¬p(actual) ⟶ (∃(q : Q) . invokesDominance(d, q) ∧ (∃(w : W) . columns(d, q, w)) ∧ ¬columns(d, q, actual))
~~~

**范围**　Taken as given 在这里用 Given 表示。第 77 页以此说明信念按正确性标准出了差错，行动仍可能合理。

### 4142

推论　[`actualityAndPossibility`](../../PhilosophyLean/RelativityBooks.lean#L2404)

实况可能发生，p 在实况为假。若表中各列都肯定 p，就有可能发生的情形落在表外，这张表未穷尽可能情形。

~~~text
∀(W : 𝒰) (possible, columns, p : W → Prop) (actual : W) . possible(actual) ⟶ ¬p(actual) ⟶ (∀(w : W) . columns(w) ⟶ p(w)) ⟶ (∃(w : W) . possible(w) ∧ ¬columns(w)) ∧ ¬(∀(w : W) . possible(w) ⟶ columns(w))
~~~

**范围**　每列按所容纳的情形表示。推论只涉及覆盖范围，未给实况中的行动指定收益。

## 溪边的思绪与掷骰子

[第三章第 75、77–78 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=87>)

> the possibility that this next die roll will land 5 or 6

看水波的时候，战役在 1415 年还是 1416 年，都不影响韦瑟森此刻关心的那几个问题的答复。旧说的第二条为避免这样轻易就算相信而设。下一掷得一至四点的信度有三分之二，也不影响他的思绪，仍过了旧说两关。他说自己作支配推理时，在任何情境都不会径直撇开五点或六点的可能。

### 4356

辅助引理　[`noGivenIfOpen`](../../PhilosophyLean/RelativityBooks.lean#L2415)

若凡是有用支配推理的倾向的场合，表里都保留至少一种 p 为假的情形，Given 便不成立。

~~~text
∀(Q, W, R : 𝒰) (d : Dispositions(Q, W, R)) (p : W → Prop) . (∀(q : Q) . invokesDominance(d, q) ⟶ (∃(w : W) . columns(d, q, w) ∧ ¬p(w))) ⟶ ¬Given(d, p)
~~~

**范围**　第 78 页的判断涉及各种可能的选择，单凭溪边当下所想，还不足以排除这种倾向。

### 4143

例证　[`dieTest`](../../PhilosophyLean/RelativityBooks.lean#L2429)

按一至四点同五、六点的权重四比二，若模型只留一道题，怎样假定都答得一样，推理表又保留六面，则旧说的检验和 RCQ 都成立，Given 不成立。

~~~text
OldTest(λ(x : 𝟙) . ⊤, interested(byTheStream), λ(x : 𝟙) . plain(byTheStream), λ(x : 𝟙) . supposing(byTheStream, λ(w : Fin(6)) . val(w) < 4), 4, 2) ∧ RCQ(byTheStream, λ(w : Fin(6)) . val(w) < 4) ∧ ¬Given(byTheStream, λ(w : Fin(6)) . val(w) < 4)
~~~

**范围**　一个题目、一个真假条件、一个恒定答复用于重现书中的判断。原文容许有多道问题。

## 多出来的百元选项

[第二章第 25–26 页，参见第三章第 78–79 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=88>)

> she can simply settle for concluding that they are suboptimal

阿妮莎略读红蓝两句。第五项问第一位获奥运金牌的美国女性，书中让她答 Margaret Abbott，拿到一百美元。她有理由舍下红真和蓝真，知道两项都不如第五项已经够用。她仍有在这两项中偏向红真的倾向。若又给定战役年份，两项之间的偏好会变。韦瑟森说她此刻并没有比较这两项的需要。

### 4144

例证　[`fiveWay`](../../PhilosophyLean/RelativityBooks.lean#L2443)

按她能答对第五项计，取得百元在每一列都严格胜过原四项。给定红真时红真一项弱支配蓝真，再给定蓝真便失去这项优势。

~~~text
(∀(a : Pair) . StrictlyBeats(fivePrizes, λ(x : Pair) . ⊤, none, some(a))) ∧ WeaklyBeats(prize, redFixed, redTrue, blueTrue) ∧ ¬WeaklyBeats(prize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), redTrue, blueTrue)
~~~

**范围**　这里算的是奖金表。书中还谈到稳定的选择倾向和严格偏好。是否关心这项比较，要看阿妮莎实际考虑了什么。

## 两罐鹰嘴豆的保质期

[第三章第 79–80 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=89>)

> the probability is not zero

两罐都顺手，过期的概率相等，很小，仍大于零。若第一罐没过期，选它所得 h 高于事前的平均。要比的是给定这个消息之后两罐各自的期望。把两罐的情况合写，便看出第二罐在这一条件下仍有过期的可能是严格胜出的关键。韦瑟森在这一页着重区分戴维究竟在选哪罐，还是在算哪一罐的期望效用最高，第六章再回来说明。

### 4145

推论　[`chickpeaGap`](../../PhilosophyLean/RelativityBooks.lean#L2463)

两罐都好、仅第一罐好、仅第二罐好、两罐都坏的权重为 a、b、b、c，好罐的得分 h 高于坏罐的 l。事先两罐同分。限于第一罐好，第一罐得分严格更高恰在 b 为正时。

~~~text
∀(a, b, c, h, l : ℕ) . l < h ⟶ firstScore(a, b, c, h, l) = secondScore(a, b, c, h, l) ∧ (a · h + b · l < a · h + b · h ↔ 0 < b)
~~~

**范围**　按期望效用理解时，须有 a+b 为正。这里只省去每一次比较中共用的分母。

### 4146

校读　[`cansExpireTogether`](../../PhilosophyLean/RelativityBooks.lean#L2476)

若只有两罐都好和两罐都坏有正权重 a、c，且 h 高于 l，两罐事前同分。第一罐好和第一罐坏各有正权重，给定第一罐好时，它的得分仍未超过第二罐。

~~~text
∀(a, c, h, l : ℕ) . 0 < a ⟶ 0 < c ⟶ l < h ⟶ 0 < a + 0 ∧ 0 < 0 + c ∧ firstScore(a, 0, c, h, l) = secondScore(a, 0, c, h, l) ∧ ¬(a · h + 0 · l < a · h + 0 · h)
~~~

**范围**　这是核对第 80 页计算时取的边界情形。两罐过期概率相等并且非零，尚未规定它们在给定其中一罐的情况后怎样关联。

## 信息变了，“必定”据以判断的范围也变了

[第三章第 81–82 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=91>)

> Red must be in the box

第三章第七节最后说到吉利斯的弹珠例。盒中有一颗，不知是红是黄。照原来的范围断言“红球必定在盒中”，再只计黄球不在的情形，原来那个必然性判断还是不成立。若先排掉黄球再作判断，剩下的可能性里就处处是红球。

### 4147

概念与条件　[`modalUpdate`](../../PhilosophyLean/RelativityBooks.lean#L2488)

有红球在盒中的情形。在每个这样的情形，依原来的整个范围判断，“必定是红球”仍不成立。依红球范围重算就成立。

~~~text
(∃(w : 𝔹) . redMarble(w)) ∧ (∀(w : 𝔹) . redMarble(w) ⟶ ¬FixedIn(λ(x : 𝔹) . ⊤, redMarble)) ∧ FixedIn(redMarble, redMarble)
~~~

**范围**　已知红黄中恰有一颗在盒中，所以可以把排掉黄球写成只留红球。公式只处理范围和真值。

## 概率为一时的支配推理

[第三章第 83 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=92>)

> even probability 1 is insufficient

在 q 的情形中，A 与 B 所得一样。在余下的每一种可能里 A 较好。韦瑟森容许 q 的概率为一，同时还有非 q 的可能。照弱支配来比，A 较好。给定能排除非 q 的 p，这个判断就不再成立。若当事人正在作这项比较，即使 p 的概率也达到一，仍未满足 RCQ。第八章再为保留零概率的可能性申辩。

### 4148

例证　[`zeroWeightComparison`](../../PhilosophyLean/RelativityBooks.lean#L2512)

取 p 就是 q。两项加权同分。计入两列时第一项弱支配第二项，限于 q 后这项支配关系不再成立。在意并且据此回答这项比较时，RCQ 不成立。

~~~text
[fixed : 𝔹 → Prop ≔ λ(w : 𝔹) . w = true] zeroWeightScore(true) = zeroWeightScore(false) ∧ WeaklyBeats(modalPrize, λ(_w : 𝔹) . ⊤, true, false) ∧ ¬WeaklyBeats(modalPrize, fixed, true, false) ∧ ¬RCQ(modalMind, fixed)
~~~

**范围**　两列分别取权重一和零。先在所用的全表作比较，再按题设删列。书中一般要求 p 排除非 q。

## 伦齐计算期望时所用的四种概率

[第三章第 83–85 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=94>)

> they regard q as an open question

罗斯和施罗德把在推理中照 p 为真来使用的默认倾向写进信念所起的作用。韦瑟森接受他们对理论兴趣的重视。伦齐本可只算 p 和非 p 下的收益，却又按无关的 q 各分两种。他实际算了每种的概率。因此，纵使合起来的收益相同，给定 q 时有两项概率消为零，他在意的题里已有回答不同的了。

### 4149

推论　[`renziRefinement`](../../PhilosophyLean/RelativityBooks.lean#L2530)

若非 q 两列总权重 b+d 为正，按 q 细分再合并，分别给 p 与非 p 收益 u 与 v 所算的总收益不变。给定 q 删去这两列后，非 q 有无正权重这一判断会变。

~~~text
∀(a, b, c, d, u, v : ℕ) . 0 < b + d ⟶ (a · u + b · u) + (c · v + d · v) = (a + b) · u + (c + d) · v ∧ decide(0 < b + d) ≠ decide(0 < 0)
~~~

**范围**　删列后直接把相应权重置零。按条件概率解读另需所留两列的总权重 a+c 为正。公式逐个行动核算。书中当事人实际求了四项概率，这里只取其中已足以看出答复有异的一点。

## 斯特拉面对赌约时的六项判断

[第三章第 85–87 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=95>)

> Stella won’t take the bet.

给定钢比泡沫塑料结实，赌一回可净得一便士。若这句话是假的，斯特拉就要赔上性命。罗斯和施罗德认为，她取这句话为真的倾向此刻受到压制，仍然可以有这个信念。韦瑟森列出六项，接受第二、四、六项后再看余下的三项。他宁愿承认此刻她不再相信这句话，也要保留从信念作这一步推断和照所信取得所欲的两项要求。

### 4150

推论　[`stellaAttends`](../../PhilosophyLean/RelativityBooks.lean#L2545)

斯特拉若实际考虑能否净得一便士，相信若钢更结实，接受赌约便净得一便士，偏好白得这一便士，且按第 3、5 项推理和行动，那么拒赌排除了她此刻仍相信钢比泡沫塑料结实。

~~~text
∀(s, r, c, g, p, t : Prop) . c ⟶ r ⟶ (s ⟶ r ⟶ c ⟶ g) ⟶ p ⟶ (g ⟶ p ⟶ t) ⟶ ¬t ⟶ ¬s
~~~

**范围**　两个条件只用于这笔赌约。她原先的信念和此间没添反面证据，是讨论稳定性时另用的情况。

### 4151

校读　[`stellaMissingPremise`](../../PhilosophyLean/RelativityBooks.lean#L2549)

只按列出的六句作命题演算，取她既没考虑能否白得一便士也不信会白得这一便士，其余照列举所说，便可同时为真。六句若全真，她就没作这项考虑。

~~~text
Stella(⊤, ⊤, ⊥, ⊥, ⊤, ⊥) ∧ (∀(s, r, c, g, p, t : Prop) . Stella(s, r, c, g, p, t) ⟶ ¬c)
~~~

**范围**　这一赋值用于核对原文说六项不相容时所用的条件。若把实际考虑净收益读入赌约情境，就可以用上一条的推导。

## 第四章开头暂搁的一条推理

[第四章第 89–90 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=98>)

> I’m not going to rely on this argument.

知道就正确地相信，相信又包括在相关探究中把所信的事取为给定。若要由此说取为给定也正确，还得让正确性传到这项用法。韦瑟森说他基本赞成这条论证，同时对前提和推理都有保留。接着他从实际选择和理论探究分别说明，知道的事在正在做或应当做的探究中可以正当地用作给定。

### 4152

概念与条件　[`correctnessInInquiry`](../../PhilosophyLean/RelativityBooks.lean#L2558)

若相信就会在正在做或应做的每项探究中取所信为给定，知识又包含正确的信念，并且这份正确性及于在这些探究中的这种取用，那么知道的事就能在各项相关探究中正当地取为给定。

~~~text
∀(Q : 𝒰) (believes, known, correctBelief : Prop) (conducts, ought, takes, proper : Q → Prop) . (believes ⟶ (∀(q : Q) . conducts(q) ∨ ought(q) ⟶ takes(q))) ⟶ (known ⟶ believes ∧ correctBelief) ⟶ (∀(q : Q) . conducts(q) ∨ ought(q) ⟶ correctBelief ⟶ takes(q) ⟶ proper(q)) ⟶ known ⟶ (∀(q : Q) . conducts(q) ∨ ought(q) ⟶ proper(q))
~~~

**范围**　第三个前提是这里对推理所作的补充。它只适用于相关探究中的这种取用。

## 第 4.1 节的上班路线

[第四章第 90–92 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=99>)

> Ragnar’s trip to work

拉格纳去上班。若下雨，步行得零，乘车得三。若干燥，步行得五，乘车得四。按四成雨算，乘车的期望得分较高，虽然更可能遇到的是宜步行的天气。表能用来评价怎么走，有时也能让拉格纳据以作决定。若对天气估错了，计算就得另做。

### 4153

推论　[`ragnarThreshold`](../../PhilosophyLean/RelativityBooks.lean#L2572)

雨、干燥的权重为 r、d，乘车得分较高恰在 d 小于 3r 时。雨占四成，步行和乘车的加权和分别为 30、36。雨占两成，步行较高。

~~~text
∀(r, d : ℕ) . (walkScore(r, d) < busScore(r, d) ↔ d < r · 3) ∧ (walkScore(4, 6) = 30 ∧ busScore(4, 6) = 36) ∧ busScore(2, 8) < walkScore(2, 8)
~~~

**范围**　两次都取总权重 10，除后才是书中所写的期望值。第 91 页把两成写作一种可能的修正，随后暂搁如何确定概率。

## 十种差错中的第七种

[第四章第 91–94 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=102>)

> A state could be improperly excluded.

头两项是数值和概率出了错。第三到六项查行动，第七到十项查情形，都涉及漏列、多列、分得太粗、分得太细。漏了雪天是一回事，干燥天里还要不要分晴天和多云又是一回事。第 94 页把全书特别要处理的事落在第七项，即什么情形可以从表上排除。

### 4154

例证　[`rangeAndGrain`](../../PhilosophyLean/RelativityBooks.lean#L2588)

若两项都该列出而且应分开，列全了却合成一栏，范围正确而划分过粗。若只列一项，所列部分可以分得恰当，范围却不全。

~~~text
(ExactRange(λ(x : 𝔹) . ⊤, λ(x : 𝔹) . ⊤) ∧ ¬ExactGrain(λ(x : 𝔹) . ⊤, Eq, λ(x, x′ : 𝔹) . ⊤)) ∧ ¬ExactRange(λ(x : 𝔹) . ⊤, λ(a : 𝔹) . a = true) ∧ ExactGrain(λ(a : 𝔹) . a = true, Eq, Eq)
~~~

**范围**　模型只在实际收入的项目中核对划分。原书把是否应当区分晴天和多云留待具体判断。

## 冰淇淋车和表 4.2

[第四章第 95–96 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=104>)

> numbered 1 to 5

第 95 页把地点数写作 seven，同一句又写编号一至五。各处两位顾客，共十人。表 4.2 列五行五列，这里随表取五处。两辆车同时选址，顾客就近购买，等距时一人买一辆车的冰淇淋。脚注 6 说明这是教材里常见的讲法，霍特林原文另有定价的余地。

### 4155

例证　[`first_deletion`](../../PhilosophyLean/RelativityBooks.lean#L429)

按书中的编号，面对对方任何一种选址，选第 2 位销量总胜第 1 位，第 4 位总胜第 5 位。此时第 3 位还不能处处胜第 2 位。

~~~text
StrictlyBeats(sales, λ(x : Spot) . ⊤, 1, 0) ∧ StrictlyBeats(sales, λ(x : Spot) . ⊤, 3, 4) ∧ ¬StrictlyBeats(sales, λ(x : Spot) . ⊤, 2, 1)
~~~

**范围**　Lean 各号减一。销量按表 4.2 的行方计算，另一辆车只需互换行列。

## 只保留表 4.3 的三列

[第四章第 95–97 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=105>)

> both players, option 3 dominates

全表中，对方停第一位时，第二位可卖八份，第三位只卖七份。排掉两个端点后，第三位在余下三列依次能卖六、五、六份，每列都超过左右两邻。表的改变使第二步推理成为可能。

### 4347

推论　[`second_deletion`](../../PhilosophyLean/RelativityBooks.lean#L436)

若对方只可能选内侧三处，书中第 3 位便在每一列都严格胜过另两处内侧位置。

~~~text
∀(a : Spot) . inner(a) ⟶ a ≠ 2 ⟶ StrictlyBeats(sales, inner, 2, a)
~~~

**范围**　Lean 编号为 2。这里已经把对方在端点的可能删去。

### 4156

推论　[`centre_only`](../../PhilosophyLean/RelativityBooks.lean#L444)

同一位置在全表和内三列表上都不受严格支配，就只能是书中的第 3 位。

~~~text
∀(a : Spot) . Undominated(sales, λ(x : Spot) . ⊤, a) ⟶ Undominated(sales, inner, a) ⟶ a = 2
~~~

**范围**　这一步合用前两项比较。为什么可以照后面那张表来选，是紧接着要谈的删列依据。

## 相互知道时可作的删列

[第四章第 94–98 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=106>)

> merely mutual knowledge

第 96 页先假定共同知识，双方知道收益表，也知道双方不会选受严格支配的位置，知道这件事还可以逐层迭加。第 97 页只要求各方都知道表和行事准则。各自便可排除对方取端点，按内三列来选。五处时已够定下中点。若有七处，这样推到第三至第五处就得停。第 98 页把依所知排除相反可能的许可写成 KAE，并说明何以愿意把此例的推理推广。

### 4157

推论　[`local_centre`](../../PhilosophyLean/RelativityBooks.lean#L1022)

若全表可用，也可用某张非空而只含内侧列的表，且所选位置在每张可用表上都不受严格支配，那么只能选书中第 3 位。

~~~text
∀(allowed : (Spot → Prop) → Prop) (a : Spot) . allowed(λ(x : Spot) . ⊤) ⟶ permitsExclusion(allowed, inner) ⟶ (∀(d : Spot → Prop) . allowed(d) ⟶ Undominated(sales, d, a)) ⟶ a = 2
~~~

**范围**　内侧列不必全部保留。只要所留各列都在内侧，中点逐列胜过邻位这一点仍然成立。

### 4158

推论　[`mutualExclusion`](../../PhilosophyLean/RelativityBooks.lean#L1033)

若双方分别知道对方只在内侧选址，各自按 KAE 可排掉同已知相冲突的列，也各自可用全表，且所选位置在本人能用的每张表上都不受严格支配，两车便都到中间。

~~~text
∀(leftKnows, rightKnows, leftPermits, rightPermits : (Spot → Prop) → Prop) (a, b : Spot) . KAE(leftKnows, permitsExclusion(leftPermits)) ⟶ KAE(rightKnows, permitsExclusion(rightPermits)) ⟶ leftKnows(inner) ⟶ rightKnows(inner) ⟶ leftPermits(λ(_x : Spot) . ⊤) ⟶ rightPermits(λ(_x : Spot) . ⊤) ⟶ (∀(d : Spot → Prop) . leftPermits(d) ⟶ Undominated(sales, d, a)) ⟶ (∀(d : Spot → Prop) . rightPermits(d) ⟶ Undominated(sales, d, b)) ⟶ a = 2 ∧ b = 2
~~~

**范围**　两套知识和许可分别给出。这里从各方已据收益和理性条件知道对方不选端点处算起。KAE 的一般性是第 98 页另作的推论。

## “以上皆非”这一栏的得失

[第四章第 98–99 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=108>)

> None of these 32 teams win the league

能否始终添上“以上皆非”使表穷尽一切可能，第 98 至 99 页拿超级碗聚会来算。三十二队谁都没赢，可能因为比赛取消，也可能因为新加入的队赢了。取消会让在拉斯维加斯办大聚会的打算落空，新队夺冠却会引来更多兴趣。给这栏填期望收益，得先有这些情形相对概率的根据。原文说他无从作这样的估计。

### 4162

概念与条件　[`unlistedWinner`](../../PhilosophyLean/RelativityBooks.lean#L1074)

若取消比赛和新队夺冠都记在同一栏，前一情形中聚会所得又较低，就不能给每栏各填一个数来逐一还原每种情形的所得。

~~~text
∀(S, C : 𝒰) (column : S → C) (returnOfParty : S → ℕ) (cancelled, newcomer : S) . column(cancelled) = column(newcomer) ⟶ returnOfParty(cancelled) < returnOfParty(newcomer) ⟶ ¬(∃(pay : C → ℕ) . (∀(s : S) . pay(column(s)) = returnOfParty(s)))
~~~

**范围**　自然数只用来记次序。知道各自的权重，仍可以给合写的这一栏算出期望。权重难以估计这一点见原书。

## 第 4.3.2 节所说的排除

[第四章第 99–100 页，参见第九章第 238–239 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=109>)

> evidence entails knowledge

第 100 页开头把 EAE 印成可排除 p 当且仅当 p 属于证据。同页下文却说，凭证据可撇开与它不相容的命题。这里随下文，以 p 表示所得的证据，排除的是与 p 不相容的可能。韦瑟森认为，若证据蕴涵知识，改用 EAE 仍可得到兴趣相对性。第九章说明证据还须能用作基本理由，这个条件本身也会随探究改变。

### 4159

概念与条件　[`evidenceAndExclusion`](../../PhilosophyLean/RelativityBooks.lean#L1057)

设按 EAE，有证据地位恰能排除相反的可能，并依第九章把证据读作基本的知识。若先有这项许可、后来没有，先前有证据也有知识，后来已不算证据。若仍可作基本理由，就已不知。若仍知，就不再是基本理由。

~~~text
∀(C : 𝒰) (evidence, knows, permits, basic : C → Prop) (earlier, later : C) . (∀(c : C) . evidence(c) ↔ permits(c)) ⟶ (∀(c : C) . evidence(c) ↔ knows(c) ∧ basic(c)) ⟶ permits(earlier) ⟶ ¬permits(later) ⟶ evidence(earlier) ∧ knows(earlier) ∧ ¬evidence(later) ∧ (basic(later) ⟶ ¬knows(later)) ∧ (knows(later) ⟶ ¬basic(later))
~~~

**范围**　要由许可的变化推到知识的变化，末两项显示了基本理由的地位所起的作用。这个条件取自第九章。

## 阿妮莎若先把 1415 年给定

[第四章第 94、102–103 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=111>)

> Table 4.4

第 101 至 102 页说明作者还有哪些办法没有详论，随后把 KAE 用回红蓝游戏。表 4.4 给定阿金库尔战役在 1415 年，保留算术句真、假两列。选蓝答真在每列得五十美元，看起来就成了至少可以合理选择的一项。阿妮莎在原来的选择里却会为此白担风险。第 103 页据此说，她玩游戏时不知道这一年份，平常知道。

### 4163

例证　[`blueOnTableFour`](../../PhilosophyLean/RelativityBooks.lean#L1084)

按表 4.4 固定蓝句为真，选蓝答真弱支配其余每一项。若再限于算术也正确的列，它就不再弱支配选红答真。

~~~text
(∀(a : Pair) . a ≠ blueTrue ⟶ WeaklyBeats(prize, blueFixed, blueTrue, a)) ∧ ¬WeaklyBeats(prize, λ(w : Pair) . blueFixed(w) ∧ redFixed(w), blueTrue, redTrue)
~~~

**范围**　表 4.4 实际保留了算术出错的一列。只留两句都对的列后，两种答真都达到最高奖。

### 4160

推论　[`loses_date`](../../PhilosophyLean/RelativityBooks.lean#L462)

若知道一件事就获准使用恰好保留它所有真列的表，在可用表上逐列最优的选项都合理，而在固定算术为真的表上受弱支配的选项一概不合理，就不能在游戏中知道蓝句所说的年份。

~~~text
∀(knows, ok : (Pair → Prop) → Prop) (rational : Pair → Prop) . KAE(knows, ok) ⟶ (∀(d : Pair → Prop) (a : Pair) . ok(d) ⟶ Best(prize, d, a) ⟶ rational(a)) ⟶ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rational(b)) ⟶ ¬knows(blueFixed)
~~~

**范围**　这里把 KAE 具体读成可使用整个真域，才能直接取表 4.4。两项关于合理选择的要求也作为前提给出。

### 4161

推论　[`loses_date_by_witness`](../../PhilosophyLean/RelativityBooks.lean#L1045)

若每项所知都容许用某张非空、只留它为真的列的表，许可表中逐列最优者都合理，而在固定算术为真的表上受弱支配者都不合理，就不能在游戏中知道蓝句所说的年份。

~~~text
∀(knows, allowed : (Pair → Prop) → Prop) (rational : Pair → Prop) . KAE(knows, permitsExclusion(allowed)) ⟶ (∀(d : Pair → Prop) (a : Pair) . allowed(d) ⟶ Best(prize, d, a) ⟶ rational(a)) ⟶ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rational(b)) ⟶ ¬knows(blueFixed)
~~~

**范围**　蓝真在每张只留年份正确的表上都逐列最优。即使也删去算术出错的列，推理依然成立。

## 估计史书出错的可能

[第四章第 104–105 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=113>)

> individual inquiries

阿妮莎可以只考虑如何玩这场游戏。她也可以在读书第二天着手估计史书把年份记错的可能。若先就认定年份正确，核查便失了用处。可是要着手核查，她还得接受书上确实这样写、这场战役确实发生过等事。作者估计，有的前提通盘看来或许比年份本身还不大可能为真。

### 4164

推论　[`inquiryAndLikelihood`](../../PhilosophyLean/RelativityBooks.lean#L473)

若核查中可事先接受一项背景判断，却不能把年份取为已定，而且那项背景判断的可信程度不高于年份，就没有一道下限恰好划出这项探究中可以取为已定的命题。

~~~text
∀(P : 𝒰) (given : P → Prop) (likelihood : P → ℕ) (background, date : P) . given(background) ⟶ ¬given(date) ⟶ likelihood(background) ≤ likelihood(date) ⟶ ¬(∃(t : ℕ) . (∀(p : P) . given(p) ↔ t ≤ likelihood(p)))
~~~

**范围**　自然数只记录可信程度的次序。有这种排序是作者的估计，故在公式里列为条件。

## 回看游戏中对年份的把握

[第一章第 7、19–20 页，参见第四章第 102–105 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=113>)

> some threshold of likelihood

这里把第 7 页和第 19 至 20 页所论的确定程度同第 102 至 103 页的游戏放在一起。上一条考察同一项探究中的不同前提。这里另就前后两次对同一个年份把握相同的情形，检验固定门槛的解释。

### 4110

概念与条件　[`no_fixed_threshold`](../../PhilosophyLean/RelativityBooks.lean#L301)

若在家时知道，游戏中已不知道，对年份的把握程度却相同，就不存在同一门槛使这两次知道都恰好等于达到门槛。

~~~text
∀(k₁, k₂ : Prop) (c₁, c₂ : ℕ) . k₁ ⟶ ¬k₂ ⟶ c₁ = c₂ ⟶ ¬(∃(t : ℕ) . (k₁ ↔ t ≤ c₁) ∧ (k₂ ↔ t ≤ c₂))
~~~

**范围**　数值只用来表示把握的次序。这里把前后是否知道分别写进假设。第 4160 和 4161 条再看游戏中支持失去知识这一说法的论证。

## 艾达从进球推到比赛

[第四章第 108–110 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=118>)

> presupposes 3

艾达见球被踢入网，也没判犯规，认出进了一球，继而推出现场正在比赛。韦瑟森讨论赖特的例子时说，若首句是她认出进球的唯一证据，从首句到进球这一步又已预设正在比赛，最后那步推断就有问题。他只把这当作初步解释。她仍可知道进了球，也知道确实在比赛。

### 4165

概念与条件　[`adaInference`](../../PhilosophyLean/RelativityBooks.lean#L1317)

若进球蕴涵正在比赛，球入网且未判犯规是艾达判断进球的唯一证据，这一步判断又预设正在比赛，按书中试提的限制，蕴涵关系成立，由进球推比赛的做法仍有缺陷。

~~~text
∀(P : 𝒰) (entails, onlyGrounds : P → P → Prop) (presupposes : P → P → P → Prop) (flawed : P → P → Prop) (observed, goal, matchOn : P) . entails(goal, matchOn) ⟶ onlyGrounds(observed, goal) ⟶ presupposes(observed, goal, matchOn) ⟶ (∀(a, b, c : P) . onlyGrounds(a, b) ⟶ presupposes(a, b, c) ⟶ flawed(b, c)) ⟶ entails(goal, matchOn) ∧ flawed(goal, matchOn)
~~~

**范围**　限制是，若由唯一证据走到中间判断必须预设结论，就不当再循此中间判断推出那项结论。这里没有从推理的缺陷判定艾达不知其事。

## 知识能回答的那一种批评

[第四章第 89、105–111 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=119>)

> the premise she used might not be true

引无关的事实，用了不支持结论的推理，乃至做了此刻不该去做的考察，都可能受批评。第 107 至 108 页还谈到推理本身能否在道德上受责。韦瑟森放弃列尽所有例外，转而指出，若批评艾达说进球这事可能是假的，她尽可以回答球分明进了。批评她那样推论还可另有理由。

### 4348

推论　[`single_objection`](../../PhilosophyLean/RelativityBooks.lean#L512)

若知道 p 就能在正在做或应做的各项探究中免于“把 p 当作起点不当，因为 p 可能为假”这项批评，只要有一项相关探究确实容许这种批评，就不能说当事人知道 p。

~~~text
∀(Q, P : 𝒰) (i : Inquiry(Q, P)) (knows : P → Prop) . RespectsIRT(i, knows) ⟶ (∀(q : Q) (p : P) . Live(i, q) ⟶ risky(i, q, p) ⟶ ¬knows(p))
~~~

**范围**　这里要求批评成立。推论所用的起点绕回结论等其他缺陷，须另行判断。

## 一项项可用和可以合用

[第四章第 111–112、117–118 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=120>)

> all of those things

第 111 页把两种说法并排列出。韦瑟森要的是，知道若干事就能把这些事一道取为给定。第 112 页先引霍桑提出的闭合条件，推理要得当，结论的信念由此取得，前提的知识在推理中始终保留。韦瑟森只给了知识的必要条件，他要说明加上这一条件不会添出新的闭合性困难。

### 4166

例证　[`separateUses`](../../PhilosophyLean/RelativityBooks.lean#L488)

两项可同时为真，各自可在某张非空的许可表上给定，却可能没有一张这样的表把两项都给定。

~~~text
∃(ok : (Pair → Prop) → Prop) . JointUse(ok, redFixed, redFixed) ∧ JointUse(ok, blueFixed, blueFixed) ∧ (∃(w : Pair) . redFixed(w) ∧ blueFixed(w)) ∧ ¬JointUse(ok, redFixed, blueFixed)
~~~

**范围**　把两次参数填成同一项，表示单独给定它。证明只让两张各自固定一项的表可用。用于莫滕的例子时，两项表示两句史实。

## 玛吉特两次得出平局的步骤

[第四章第 113–115 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=123>)

> equally good evidence

玛吉特从同一本可靠却会出错的史书读到 A、B 两件事。两项的证据相当，红真蓝真同样好。只假定其中一句，就该押这一句。若同时给定两句，又打成平手。第 114 页韦瑟森收回先由定义给玛吉特添上某些条件问题的做法。直接看她如何得出平局。第一次须核对两件史实的证据是否均衡，第二次已取两者为真。第 115 页还讨论她若能合理地两次都照后一种方式答题，先前单给一句就改答的条件便要跟着改。

### 4168

例证　[`margitSymmetry`](../../PhilosophyLean/RelativityBooks.lean#L1328)

若两句同真的权重 n、只真一句的两种情形各自的权重 m 都为正，红真蓝真起先同得 n+m。给定其中一句，相应得分 n+m 高于另一项的 n。给定两句时同得 n。两次平局的判断相同，把作答步骤也记下的答复有别。

~~~text
∀(n, m : ℕ) . 0 < n ⟶ 0 < m ⟶ ([red : ℕ ≔ n + m] [blue : ℕ ≔ n + m] red = blue ∧ n < red ∧ n < blue ∧ π₁(tieAnswer(compareRisk, red, n)) = false ∧ π₁(tieAnswer(compareRisk, n, blue)) = false ∧ π₁(tieAnswer(compareRisk, red, blue)) = π₁(tieAnswer(takeAsFixed, n, n)) ∧ tieAnswer(compareRisk, red, blue) ≠ tieAnswer(takeAsFixed, n, n) ∧ 0 < n)
~~~

**范围**　按每次比较各自略去共同分母和奖额。“核对证据是否均衡”和“直接接受两句”为模型记下的步骤。书中另谈允许合理地采用同一方法的情形。

## 合用前提时的合取

[第四章第 115–117、123 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=126>)

> take their conjunction for granted

第 115 至 116 页从单前提推理说起。能在回答时把 X 取为给定，便可以再走一步，从 X 得到 Y。涉及多项前提时，作者为分析方便，先把它们合取，再从合取推出结论。第 117 页明说这番推理所能说明的限度。若有别的理由怀疑多前提闭合，仍可保留。

### 4167

推论　[`sharedConsequence`](../../PhilosophyLean/RelativityBooks.lean#L500)

若两项可在同一张非空许可表上给定，且它们逐列蕴涵一项结论，就有一张非空许可表让结论也逐列成立。

~~~text
∀(W : 𝒰) (ok : (W → Prop) → Prop) (p, q, r : W → Prop) . JointUse(ok, p, q) ⟶ (∀(w : W) . p(w) ⟶ q(w) ⟶ r(w)) ⟶ (∃(d : W → Prop) . ok(d) ∧ (∃(w : W) . d(w)) ∧ (∀(w : W) . d(w) ⟶ r(w)))
~~~

**范围**　直接沿用那张表。取结论为合取就得到第 117 页所用的一步。若要推出当事人知道结论，还得考虑他怎样推得并相信它。

## 莫滕的蓝句是两件史实的合取

[第四章第 117–123 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=127>)

> he does not know both

莫滕的红句又是二加二等于四，蓝句却写 A 和 B 都真。只给定其中一件，另一件仍有出错的可能。把两件合用，选蓝答真也能得最高奖。第 118 页就此否定莫滕两件都知道。随后韦瑟森借帕勒瑟教授先后推掉两项工作来说明，分别看来都能推掉，不等于在眼下情形可以两项都推。第 122 至 123 页，他通常倾向于哪一件仍知道并不确定，也容许证据强弱和使用次序会有影响。

### 4169

校读　[`mortenChoice`](../../PhilosophyLean/RelativityBooks.lean#L1349)

若固定算术正确，单独给定任一史实，选红答真仍弱支配选蓝答真。两条都给定，红真蓝真都逐列最优。

~~~text
WeaklyBeats(mortenPrize, redFixed, redTrue, blueTrue) ∧ WeaklyBeats(mortenPrize, blueFixed, redTrue, blueTrue) ∧ Best(mortenPrize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), blueTrue) ∧ Best(mortenPrize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), redTrue)
~~~

**范围**　第 118 页还说蓝真可望弱支配红真。要见到严格胜出的一列，须像表 4.4 那样容纳算术出错。

### 4170

推论　[`mortenJointLimit`](../../PhilosophyLean/RelativityBooks.lean#L1370)

若知道两项就可合用，且非空许可表上逐列最优的选项都合理，那么选蓝答真不合理就排除了两项合用，也排除了两项都知道。

~~~text
∀(ok : (Pair → Prop) → Prop) (rat : Pair → Prop) (ka, kb : Prop) . (ka ⟶ kb ⟶ JointUse(ok, redFixed, blueFixed)) ⟶ (∀(d : Pair → Prop) (a : Pair) . ok(d) ⟶ (∃(w : Pair) . d(w)) ⟶ Best(mortenPrize, d, a) ⟶ rat(a)) ⟶ ¬rat(blueTrue) ⟶ ¬JointUse(ok, redFixed, blueFixed) ∧ ¬(ka ∧ kb)
~~~

**范围**　这里两位分别记 A、B。结论保留了作者随后对各项知识是否确定的讨论余地。

## 弗洛里安复核秤的读数

[第五章第 127–130 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=138>)

> other scale

第 127 至 128 页韦瑟森接受弗里德曼把相信 p 解释为肯定地解决了 p 的真假，又看重信念可以拿来开始下一项探究。弗洛里安的主秤显示咖啡豆重 24 克。现在他想查这秤最近是否出了毛病。仍靠这台秤认定豆重 24 克，再用豆重去核对秤，便看不出这种毛病。备秤平常稍逊，却可能显示出偏差。

### 4171

例证　[`checkingScales`](../../PhilosophyLean/RelativityBooks.lean#L2610)

若主备两秤在实况下读数相同，发生所考察的故障时读数不同，主秤同自身比不能分辨这两种情形，和备秤比就能。

~~~text
∀(W : 𝒰) (main, backup : W → ℕ) (actual, fault : W) . main(actual) = backup(actual) ⟶ main(fault) ≠ backup(fault) ⟶ ¬Distinguishes(λ(w : W) . main(w) = main(w), actual, fault) ∧ Distinguishes(λ(w : W) . main(w) = backup(w), actual, fault)
~~~

**范围**　只检验遇上指定故障时读数能否反映差错。第 130 页说复核有时能增加这种敏感性。

## 查《时代报》的赛果报道

[第五章第 130 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=139>)

> The Age

读到《卫报》所载的赛果，又知道两报都刊登了同一项正确的赛果，便可据此知道墨尔本《时代报》登了什么。若《时代报》这次偏偏另有说法，单读《卫报》却看不出来。韦瑟森把这种可能漏看的变化用来解释，已经知道还可以有理由去查。

### 4172

推论　[`reportingAndChecking`](../../PhilosophyLean/RelativityBooks.lean#L2618)

若《卫报》在两种情形登的赛果相同，《时代报》登的却有别，单据《卫报》推断而在实际这一次说对了《时代报》所载的内容，那么同样推断到了另一个情形就会说错。

~~~text
∀(W, A : 𝒰) (guardian, age : W → A) (actual, other : W) (inferFrom : A → A) . guardian(actual) = guardian(other) ⟶ age(actual) ≠ age(other) ⟶ inferFrom(guardian(actual)) = age(actual) ⟶ inferFrom(guardian(other)) ≠ age(other)
~~~

**范围**　其他背景知识和推断方法保持不变。原文说这种推断可以使人知道实际报道了什么。

## 照例查锁

[第五章第 131 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=140>)

> always checking that the door is locked

关门时一律查一遍，有时比每次先琢磨值不值得查更省。职业中的抽检还会用到制度上的理由。第 131 至 133 页接着讲，听别人说吃肉在道德上有错，可以已经知道而还想弄懂为什么。帕勒瑟教授也可以明明知道这周谁来讲学，临近报告时没想起来，上网看日程反倒比费劲回想省事。

### 4173

概念与条件　[`checkRule`](../../PhilosophyLean/RelativityBooks.lean#L2627)

若先筛选可以恰好挑出必要的检查，检查每次同价，一律查比先筛后查便宜，当且仅当本可省掉的检查合计比筛选所费的总数便宜。

~~~text
∀(avoidable, necessary, inspect, screening : ℕ) . (avoidable + necessary) · inspect < screening + necessary · inspect ↔ avoidable · inspect < screening
~~~

**范围**　这是对第 131 页查锁规则的成本计算。筛得准和每次检查代价相同都是模型假设，另有职业义务时还须计入它。

## 再取得可以共同检验的根据

[第五章第 133–135 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=143>)

> you can rerun my experiments

在韦瑟森转述的斯特雷文斯的解释中，科学家即使由某些形而上学原理已经信服一项理论，要说服同行，仍需找数据。他的实验原则上可以由同行重做。韦瑟森把这一点同政治哲学里对公共理由的要求联系起来。一个人已经知道某项规则好，也可能还得继续探究，以找到大家能够接受的理由。

### 4174

推论　[`publicEvidence`](../../PhilosophyLean/RelativityBooks.lean#L2637)

若研究者手头有自己信服的根据，所持根据却都不属经验材料，而共同讨论只接纳经验材料，他便有自己的根据却还拿不出可在讨论中采用的根据。凡合乎该要求的根据，都还要另取。

~~~text
∀(R : 𝒰) (personalGround, empirical, admissible : R → Prop) (has : R → Prop) (r : R) . has(r) ⟶ personalGround(r) ⟶ (∀(d : R) . admissible(d) ⟶ empirical(d)) ⟶ (∀(d : R) . has(d) ⟶ ¬empirical(d)) ⟶ (∃(d : R) . has(d) ∧ personalGround(d)) ∧ ¬(∃(d : R) . has(d) ∧ admissible(d)) ∧ (∀(d : R) . admissible(d) ⟶ ¬has(d))
~~~

**范围**　按第 134 页转述的科学论证要求，考察研究者未取得数据时的情况。政治规则适用哪种公共理由另说。

## 把已经推知的事收作证据

[第五章第 135 页，参见第九章第 235–237 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=144>)

> the evidence to be gathered

第 135 页预告第九章的归纳推理。第 237 页设想，观察过方圆三英里之内所有的 F，知道它们都是 G，据此推知四英里以内也如此。再把观察做到四英里之内，看到的正是已经知道的情形。现在才可以把这个推论推到五英里处。

### 4175

例证　[`additionalEvidence`](../../PhilosophyLean/RelativityBooks.lean#L2649)

在书中的一英里余量下，观察到三英里可以推到四英里，还没观察到四，也不能推到五。观察到四才可推到五，用四作这一推论的中间步骤所受的限制也随之消失。

~~~text
infer(3, 4) ∧ ¬observed(3, 4) ∧ observed(4, 4) ∧ ¬infer(3, 5) ∧ infer(4, 5) ∧ Inquiry.restricted(projection(3), 5, 4) ∧ ¬Inquiry.restricted(projection(4), 5, 4)
~~~

**范围**　第 237 页设定原先已推知四英里以内的情形。公式计算观察、归纳范围和取用限制。余量是作者简化的数值。

## 第 5.1.7 节对上述六类情形的保留

[第五章第 135–137 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=145>)

> My response will be disjunctive

韦瑟森承认，可以逐个争论当事人原来是否知道，后来做的事是否合理、是否真在探究、是否还在探究原来知道的事。他只需解释为何会有看起来完全合理的复核。第 136 页确实把答复分成两路。他自己认为，除了得到知识，探究也可以改善已有的认识处境。

### 4176

概念与条件　[`checkingDilemma`](../../PhilosophyLean/RelativityBooks.lean#L2669)

若探究只求取得知识时重查已知之事并不合理，另有所求时合理的复核又不会让所知之事因可能为假而不宜用作起点，就不会有既属合理复核又构成这种风险的情形。

~~~text
∀(sole, rational, risky : Prop) (inst : Decidable(sole)) . (sole ⟶ ¬rational) ⟶ (¬sole ⟶ rational ⟶ ¬risky) ⟶ ¬(rational ∧ risky)
~~~

**范围**　这两项条件各须论证。第 137 页接着说明，为了增加敏感性而限制所用手段时，批评落在哪里。

## 复核所受的限制

[第五章第 136–138 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=146>)

> they violated those restrictions

为免错过可能的差错而来复核，却直接从 p 得到 p 就停下来。恒等推理本身没有毛病，要在复核中达到的目的却落空了。第 138 页还分开讲，认识处境的不足可以是着手探究的理由，在探究中该怎样使用所知又是另一层。

### 4177

例证　[`independent_check`](../../PhilosophyLean/RelativityBooks.lean#L549)

在一个只有一项探究和一项内容的模型中，取它为已知、把探究列为正在进行、规定复核不得径用待查项，仍符合知识使前提免于风险批评的要求。

~~~text
RespectsIRT(recheck, λ(x : 𝟙) . ⊤) ∧ Live(recheck, ⋆) ∧ restricted(recheck, ⋆, ⋆)
~~~

**范围**　此例把能否循某种方法复核和前提会不会为假分别设定。能同时成立是这里所检验的事。

### 4178

推论　[`criticismUnderKnowledge`](../../PhilosophyLean/RelativityBooks.lean#L2659)

若采用已知前提能免于风险批评，且在一项相关探究中当事人知道 p，那么“用 p 违反方法限制或因 p 可能为假而不当”成立，恰在方法限制这一项成立时。

~~~text
∀(A, R : 𝒰) (i : Inquiry(A, R)) (knows : R → Prop) . RespectsIRT(i, knows) ⟶ (∀(q : A) (p : R) . Live(i, q) ⟶ knows(p) ⟶ (Challenge(i, q, p) ↔ restricted(i, q, p)))
~~~

**范围**　这里只合列这两种批评。无关等别的批评仍可成立。

## 同侪不同意时的独立复核

[第五章第 138–140 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=149>)

> local but not global equilibria

同样证据下同侪不同意，给了重新检查的理由。第 139 页说重新做时有理由暂搁刚才那套推断。第 140 页以爬到小山顶为喻，身边每一步都往下，远处仍有更高的山。把同样的演算重做一遍，往往可以查出执行时的失误，若毛病在所用办法本身，重做就可能原样通过。韦瑟森仍主张，见到分歧这件事本身不使原来有根据的信念应当被放弃。

### 4179

推论　[`locallySettled`](../../PhilosophyLean/RelativityBooks.lean#L2680)

若小改动都会使目前的认识处境变坏，却还存在更好的处境，便有一个更好的去处超出小改动所及，任何小改动都达不到当前的水准。

~~~text
∀(S : 𝒰) (small : S → S → Prop) (quality : S → ℕ) (here : S) . (∀(s : S) . small(here, s) ⟶ quality(s) < quality(here)) ⟶ (∃(s : S) . quality(here) < quality(s)) ⟶ (∃(s : S) . quality(here) < quality(s) ∧ ¬small(here, s)) ∧ ¬(∃(s : S) . small(here, s) ∧ quality(here) ≤ quality(s))
~~~

**范围**　自然数只用来记认识处境的高低。这一步说明局部稳定，能否凭新的复核方法查出来还得另说。

## 听说有分歧以前已经复算

[第五章第 140–141 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=150>)

> by a different technique

埃弗罗西妮先算了一次，又换个方法核对过，这才听说同侪有异议。通常只消把已有的演算展示出来。韦瑟森也容许少数时候有理由把两次计算合在一起再检查。

### 4180

概念与条件　[`efrosyni`](../../PhilosophyLean/RelativityBooks.lean#L2691)

若只用了一种方法，便有已用的方法还未由另一种核对。两种方法都用过，每种就都有另一种已做过的方法与它相对照。

~~~text
¬CheckedByAnother(λ(m : 𝔹) . m = false) ∧ CheckedByAnother(λ(x : 𝔹) . ⊤)
~~~

**范围**　两种方法用布尔值标记。模型只看有无另一种已做过的方法，两者仍可共用某个错误前提。

## 从手术前查病历到第十七次翻看

[第五章第 141–143 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=152>)

> the last sixteen times

布朗的例子里，外科医生早晨知道病的是左肾，下午手术前仍应看病历。这样做能发现自己记错了早晨的情形。接着韦瑟森让医生每次拿起手术刀又回头看。第十七次若为查前十六次都读错了，作者认为这种敏感性已不值得再求。他把这一点放在一个通常成立的判断下，复查已知之事需要另有值得取得的认识收益。

### 4181

推论　[`checkingTheChart`](../../PhilosophyLean/RelativityBooks.lean#L2705)

若要推翻通常无须复查已知之事的推定，须还有值得取得的认识收益。若首次查病历能发现记忆出错，且值得查，首次便满足这项必要条件。若第十七次仅能再查前十六次是否都读错，此项收益又不值得追求，它便未能推翻原推定。

~~~text
∀(T, G : 𝒰) (worthwhile : G → Prop) (available : T → G → Prop) (defeatsPresumption : T → Prop) (first, seventeenth : T) (memory, repeatedError : G) . (∀(t : T) . defeatsPresumption(t) ⟶ (∃(g : G) . available(t, g) ∧ worthwhile(g))) ⟶ available(first, memory) ⟶ worthwhile(memory) ⟶ (∀(g : G) . available(seventeenth, g) ⟶ g = repeatedError) ⟶ ¬worthwhile(repeatedError) ⟶ (∃(g : G) . available(first, g) ∧ worthwhile(g)) ∧ ¬defeatsPresumption(seventeenth)
~~~

**范围**　把这次复核能有的收益和作者对其价值的估计写作前提。证明没有给复核次数定一条通例。

## 该做而没做的核查

[第五章第 144–147 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=155>)

> what one should be inquiring into

第 145 页谈一种轻易便能做的核查。p 真时行动略有好处，p 假时却会造成灾难。行动者有的全不在意受害的旁人，有的很在意却一时忘了把这种后果算进去。两次都碰巧无事。韦瑟森仍说这冒了不该冒的险。他因而把应当进行的探究也算进去。

### 4182

推论　[`required_inquiry`](../../PhilosophyLean/RelativityBooks.lean#L517)

若所知之事在相关探究中都能免于风险批评，而确有一项应做的探究，在其中预取 p 要因 p 可能为假受批评，那么当事人不知道 p。

~~~text
∀(Q, P : 𝒰) (i : Inquiry(Q, P)) (knows : P → Prop) . RespectsIRT(i, knows) ⟶ (∀(q : Q) (p : P) . required(i, q) ⟶ risky(i, q, p) ⟶ ¬knows(p))
~~~

**范围**　负有进行这项探究的义务就够让它进入检验。这里没有再要求当事人已经动手。

### 4183

例证　[`rescueAndFeed`](../../PhilosophyLean/RelativityBooks.lean#L2726)

设实际未作核查，只在核查这道题上预取 p 会受到风险批评，这时免于该批评恰在没有核查义务时。

~~~text
∀(mustCheck : Prop) . Immune(moralInquiry(mustCheck), ⋆) ↔ ¬mustCheck
~~~

**范围**　第 146 页把抽身核查会耽误救援同会耽误浏览社交动态分开考虑。义务怎样判定是实际条件。作者另据反怀疑论的考虑把前者说成知道。

## 在同一时刻进行几项探究

[第五章第 147–149 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=156>)

> the inquiries of the person

第 147 页的知识归属记有时间、认识者、所知命题。所做的探究经由认识者进入判断。熟睡时全无探究，真假、证据等条件仍须考察。并做几项时，韦瑟森要求能在各项里使用这一前提而不受风险批评。这给他带来了自己也不大满意的结果。

### 4184

概念与条件　[`allCurrent`](../../PhilosophyLean/RelativityBooks.lean#L2744)

合并两组探究后免于风险批评，当且仅当分别在两组中都免于该批评。

~~~text
∀(A, R : 𝒰) (i, j : Inquiry(A, R)) (p : R) . Immune(unite(i, j), p) ↔ Immune(i, p) ∧ Immune(j, p)
~~~

**范围**　每一组所用的风险条件只在这组实际进行或应当进行的题目中检验。没有这样的题目时，这一条件自动成立。

## 托丽考订黑斯廷斯战役的年份

[第五章第 148–150 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=158>)

> relative to inquirers

日常研究中，托丽照常把黑斯廷斯战役记在 1066 年。有些文献里的异常，若改在 1067 年就讲得通。尽管她觉得传抄出错之类简单解释的可能性极大，她还是在业余时间断续考订了好几年。预先锁定年份会妨碍她判断异常的由来。若她有理由进行这项考订，在考订期间就不能把 1066 年当作已定。第 149 至 150 页说，在其他工作里她还可以保存支持年代判断的证据，必要时直接从那里推论。

### 4185

例证　[`tori_concurrent`](../../PhilosophyLean/RelativityBooks.lean#L530)

只有日常研究时，1066 年通过风险检验。加入年代考订，原来的研究本身仍不排斥这一前提，但凡知识必经各项探究的检验，托丽就不能算知道这一年份。

~~~text
Immune(historian(false), ⋆) ∧ ¬risky(historian(true), false, ⋆) ∧ (∀(k : 𝟙 → Prop) . RespectsIRT(historian(true), k) ⟶ ¬k(⋆))
~~~

**范围**　模型设考订确实在进行且预取这个年份会受风险批评。书中没有在同一时刻为同一位托丽分项目给出两个知识归属。

## 同人合作时说出这个年份

[第五章第 149–152 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=159>)

> Sufficient Evidence Norm of Assertion

韦瑟森提出一条断言规范，说话人的证据须足以使听众知道所说的事。普通合作人不查那些文献异常，托丽手中的证据便够用了。若其中也有一位同样查它，她直说年份，听者有理由以为她已经解决了那些疑点。第 151 页把合作人所从事的工作和听到断言后有理由作的推断一并考虑。

### 4186

例证　[`toriTestimony`](../../PhilosophyLean/RelativityBooks.lean#L2773)

若知识要通过当前各项探究的检验，在考订仍进行的模型中，托丽不知道这个年份。另设她手中的证据只够普通听者知道此事。听众限于普通听者时证据人人够用，纳入一位也在追查异常的听者后便不再对所有人够用。

~~~text
∀(knows : 𝟙 → Prop) . RespectsIRT(historian(true), knows) ⟶ ¬knows(⋆) ∧ EnoughFor(λ(a : 𝔹) . a = false, λ(a : 𝔹) . a = false) ∧ ¬EnoughFor(λ(x : 𝔹) . ⊤, λ(a : 𝔹) . a = false)
~~~

**范围**　两种听者所需的证据另行设定。托丽自己的知识状况不能直接决定这些条件。

### 4187

推论　[`oneMoreListener`](../../PhilosophyLean/RelativityBooks.lean#L2761)

若说者的证据对原听众中的每一位都够用，加入一位之后能否仍满足全体要求，就看它对新来者是否也够用。

~~~text
∀(A : 𝒰) (audience, enough : A → Prop) (newcomer : A) . EnoughFor(audience, enough) ⟶ (EnoughFor(λ(a : A) . audience(a) ∨ a = newcomer, enough) ↔ enough(newcomer))
~~~

**范围**　这里保持原听众的条件不变。第 152 页谈印刷和期刊让听众的用途难以预料，作者把有关知识论史的说法留作猜想。

## 第六章从条件偏好的限制说起

[第六章第 153–158 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=164>)

> ph + (1-p)l

韦瑟森沿用弗兰基·李挑十元钞的情景，又自己加了小额伪钞风险。各张为真的概率一样，真假相互独立，取到真钞的效用 h 高于伪钞的 l。原先每张的期望都是 ph+(1−p)l。给定一张真，不影响别张，却使这一张的期望升到 h。若给定所有钞票都真，便又无差别。IRT-CP 是他在第 155 页为检验这一步写出的学说，他说自己并不清楚有谁持这种主张。

### 4188

例证　[`conjunctionGap`](../../PhilosophyLean/RelativityBooks.lean#L2794)

取两张钞票，原先同得 v，给定真钞时相应一张得 h，且 v 小于 h。若一般条件满足，只看是否同分，给定全真能过关，只给定第一张真就过不了关。对全真再核对得出平局的方法，也过不了关。

~~~text
∀(base : Prop) (v, h : ℕ) . base ⟶ v < h ⟶ verdict(base, v, h, h) ∧ ¬verdict(base, v, h, v) ∧ ¬sameRoute(base, v, h, h)
~~~

**范围**　这里把通常的知识条件合记为一个前提。原先是平局，故是否同分已能检出这一次偏好的变化。

## 钞票排成一行

[第六章第 155–157 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=165>)

> he has to reach further

伸手越远，取钞的成本越大。第 156 页设各笔成本都比排除伪钞风险所增加的效用小。起初弗兰基偏爱最近的一张。只给定较远的一张真时，严格偏好也会倒过来。所以即使只管严格偏好的逆转，麻烦仍在。

### 4189

推论　[`reachReverses`](../../PhilosophyLean/RelativityBooks.lean#L2803)

若近钞的伸手成本 r 低于远钞的 s，免去伪钞风险的增益 g 又高于 s，则起初、只给定近钞为真、都给定为真时均偏好近钞，只给定远钞为真时改为偏好远钞。

~~~text
∀(v, g, r, s : ℕ) . r < s ⟶ s < g ⟶ netBetter(v, r, v, s) ∧ netBetter(v + g, s, v, r) ∧ netBetter(v + g, r, v, s) ∧ netBetter(v + g, r, v + g, s)
~~~

**范围**　给定其中一张为真，另一张的估值保持。书中所设足以推出逆转，实际只要增益大于两笔成本之差。

## 第八张换成塑料钞

[第六章第 155、157 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=166>)

> lucky n8

弗兰基知道当地还没人能仿制足以乱真的塑料钞。选它就有办法避开拿纸钞时要冒的险。韦瑟森认可这个变例里条件偏好检验所给的答案，把伪钞风险能否实际避开的分别留到本章末尾。

### 4190

推论　[`plasticAndPaper`](../../PhilosophyLean/RelativityBooks.lean#L2816)

若真钞优于伪钞，纸钞真伪分别占 good 和 bad 的权重，塑料钞在两种情形下都取真钞的分值，便恰在 bad 为正时严格胜出，恰在 bad 为零时打平。

~~~text
∀(good, bad, h, l : ℕ) . l < h ⟶ (good · h + bad · l < good · h + bad · h ↔ 0 < bad) ∧ (good · h + bad · l = good · h + bad · h ↔ bad = 0)
~~~

**范围**　读为期望时总权重须为正。若要给定纸钞为真再比，真钞还须占正权重。

## 原来同分和给定全真后同分

[第六章第 154–159 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=167>)

> different pathways

先比较各张是伪钞的风险，看到各张证据大体均衡，才知道拿哪张期望都相同。给定全真时已可省掉这一步。第 158 页借此解释只比较最后的偏好为何会漏掉推理的变化。还有一种情形，若本来就应当略去伪钞风险，给定钞票为真连选择方法也可以不变。接下来要说明何时有理由这样省力。

### 4191

概念与条件　[`banknotes`](../../PhilosophyLean/RelativityBooks.lean#L563)

从同得 v 到同得较高的 h，同分未变，从比较风险变成给定全真，答法便变了。只让第一张升到 h 会破平。若两次都直接挑取，两个平局的记录又相同。

~~~text
∀(v, h : ℕ) . v < h ⟶ π₁(tieAnswer(compareRisk, v, v)) = π₁(tieAnswer(takeAsFixed, h, h)) ∧ tieAnswer(compareRisk, v, v) ≠ tieAnswer(takeAsFixed, h, h) ∧ π₁(tieAnswer(compareRisk, v, v)) ≠ π₁(tieAnswer(compareRisk, h, v)) ∧ tieAnswer(pick, v, v) = tieAnswer(pick, h, h)
~~~

**范围**　记录只收同分与否和办法类别。具体取到哪一张没有记入。

## 货架前容许拿的几罐

[第六章第 159–165 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=173>)

> the choices are equal in expected utility

戴维要买鹰嘴豆，前排的罐头略容易拿，有的标签稍褪色，有的罐身略凹。第 164 页用这些差别指出，伸手可及、看不出明显缺陷的几罐都可以拿，期望效用却未必分毫不差。即使恰好同分，戴维也很难知道这一点。

### 4192

推论　[`equalWhenPermitted`](../../PhilosophyLean/RelativityBooks.lean#L2833)

若可选的每一项都达到最高期望，任意两项同时可选，期望就必须相等。

~~~text
∀(A : 𝒰) (allowed : A → Prop) (u : A → ℕ) (x, y : A) . OnlyMax(allowed, u) ⟶ allowed(x) ⟶ allowed(y) ⟶ u(x) = u(y)
~~~

**范围**　只比较期望的次序。第 165 页说不同罐头的期望效用恰好相等是零测度事件。这一判断还涉及效用的分布。

## 挑到手以后还可能有代价

[第六章第 165–166 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=175>)

> a hedonic cost

第 165 至 166 页把搜寻和计算所花的时间、精力、金钱同作出选择以后还可能延续的心理代价一起考虑。即使最后挑中的是同一件商品，换一种挑法会不会更满意，仍要看挑选过程。

### 4193

概念与条件　[`searchTradeoff`](../../PhilosophyLean/RelativityBooks.lean#L2839)

直接拿取的净值较高，恰在继续搜寻多得的商品价值小于执行成本和后续心理成本之和时。

~~~text
∀(v, gain, c, h : ℕ) . netBetter(v, 0, v + gain, c + h) ↔ gain < c + h
~~~

**范围**　把收益和两类成本折成可相加的单位。这里尚未另计琢磨这些收益成本所花的工夫。

## 分组调查和改换挑选办法

[第六章第 165–166 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=175>)

> better off switching

书中转述一些调查，寻求最优的人对结果较不满意。换一种划分人群的办法可能就看不到这种关系。即便调查显示了这种关系，韦瑟森也保留同一位参与者换了办法仍未必更满意的可能。他以纽康问题说明这一层，还指出已有一些证据不利于这种解释。

### 4194

校读　[`switchingProcedure`](../../PhilosophyLean/RelativityBooks.lean#L2847)

若观察到一位寻优者的满意度低于一位采用另一种方法的参与者，可以给出两套结果，照各人实际办法都重现所有观察值，后一位照原办法的结果也相同，前一位改用后一种办法则在一套中提高，在另一套中不变。

~~~text
∀(S : 𝒰) (maximises : S → 𝔹) (observed : S → ℕ) (x, y : S) . maximises(x) = true ⟶ maximises(y) = false ⟶ observed(x) < observed(y) ⟶ (∃(up, flat : S → 𝔹 → ℕ) . (∀(a : S) . up(a, maximises(a)) = observed(a) ∧ flat(a, maximises(a)) = observed(a)) ∧ up(y, false) = flat(y, false) ∧ observed(x) < up(x, false) ∧ flat(x, false) = observed(x))
~~~

**范围**　这一检验把同一参与者换办法后的结果单独列出。书中转述的是分组研究，这里只核对涉及个人的那个推断，未填入调查数据。

## 把审议所费也算进去

[第六章第 167–171 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=177>)

> the regress of problems

康利斯把原先的题写成 P，把选择办法本身的审议成本计入便得 F(P)。求解这个新问题又要花费，于是又有 F²(P)。韦瑟森在第 169 至 170 页说，合乎要求的行动倾向可以使人照 F(P) 的最优做法行事。他不必先算清这办法最优，再为这件事另做一次优化。

### 4195

推论　[`noPriorCalculationAtEveryLevel`](../../PhilosophyLean/RelativityBooks.lean#L2862)

若完成次序以自然数编号，就不可能对每一层都让高一层的计算更早完成。

~~~text
∀(rank : ℕ → ℕ) . ¬(∀(n : ℕ) . rank(n + 1) < rank(n))
~~~

**范围**　无限递降的次序要从“实际先完成计算”这个要求才会引出。第 170 页说到依规行事的倾向，并未加上这项要求。

## 知道行程所经各点

[第六章第 171–172 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=181>)

> all the points she has to drive to

韦瑟森接着康利斯写火星经济学家的设想。他让模型里的行动者知道所有真的观察句，包括关于尚未进行的观察的陈述，却未必知道由定义和演绎还能得到什么。要去的各点和两点之间的路费都知道，最合算的路线仍未算出，正是这个设想容许的情形。

### 4196

推论　[`observationsAndRoute`](../../PhilosophyLean/RelativityBooks.lean#L2875)

若所有真的观察句都知道，且路线的各项输入都是这样的句子，那么各项输入都知道。若指出最佳路线的一个真命题仍未知，它就不在观察句之列。

~~~text
∀(P : 𝒰) (observation, trueOfTrip, knows, input : P → Prop) (optimalRoute : P) . (∀(p : P) . observation(p) ⟶ trueOfTrip(p) ⟶ knows(p)) ⟶ (∀(p : P) . input(p) ⟶ observation(p) ∧ trueOfTrip(p)) ⟶ trueOfTrip(optimalRoute) ⟶ ¬knows(optimalRoute) ⟶ (∀(p : P) . input(p) ⟶ knows(p)) ∧ ¬observation(optimalRoute)
~~~

**范围**　把各点和路费列为输入。行动者尚不知最佳路线是原例的设定，证明只说明这个设定对观察句范围的要求。

## 第 173 页的换序假定

[第六章第 171–175 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=182>)

> plausible commutativity principle

原问题 O 是客观上做什么最好。I 把信息所限计入，F 把计算所限计入。从 I(O) 出发再计计算代价，或从 F(O) 出发再计信息所限，若这两步可换序，就会指向同一个问题。页上 F(I(O) 末尾少了一个闭括号。这里按下一句 F(P) = I(Q) 补齐。

### 4197

推论　[`limitedProblem`](../../PhilosophyLean/RelativityBooks.lean#L2886)

若 P 是 I(O)，Q 是 F(O)，且在 O 上先计信息再计计算和反过来结果相同，则 F(P) 等于 I(Q)，解前者的办法也恰是解后者的办法。

~~~text
∀(X, A : 𝒰) (information, computation : X → X) (o, p, q : X) (solves : A → X → Prop) . p = information(o) ⟶ q = computation(o) ⟶ information(computation(o)) = computation(information(o)) ⟶ computation(p) = information(q) ∧ (∀(a : A) . solves(a, computation(p)) ↔ solves(a, information(q)))
~~~

**范围**　换序是作者认为可信的前提。这里没有把两种限制都解释成对现有选项删行。

## 辨别重言式时使用计算机

[第六章第 173–174 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=183>)

> a small fee

在杰克逊一类例子中，期望值最高的行动在实现的情形里肯定得不到最高实际值。第 174 页把这种考虑用在计算限制上。报对某个真值函项句子是否重言式就有奖励，可以付费让计算机判定。若能直接报出正确答案，径直报出便省了费用。实际有计算困难时，付费能省下猜错的损失。

### 4198

概念与条件　[`payToCompute`](../../PhilosophyLean/RelativityBooks.lean#L2898)

若判定费为正，直接报对比付费后报对净得更多。若自行作答的对错次数总和为正，按总次数交费的费用又小于自行答错所失的总奖额，则付费求准的净收益较高。

~~~text
∀(reward, fee, right, wrong : ℕ) . (0 < fee ⟶ netBetter(reward, 0, reward, fee)) ∧ (0 < right + wrong ⟶ (right + wrong) · fee < wrong · reward ⟶ netBetter((right + wrong) · reward, (right + wrong) · fee, right · reward, 0))
~~~

**范围**　把奖励按固定数额计，答错没有奖励。加入自行作答的对错次数，用来解释第 174 页所说的长期表现。

## 外观完好的罐头

[第六章第 159–161、175–177 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=185>)

> the contents of undamaged cans are safe

戴维拿起最顺手的一罐，严重凹损或渗漏会使他放回去。内在污染少见，日期又印得小，逐罐仔细找不合算。韦瑟森说，简化的购物模型把外观完好的罐头都当作安全，还可因发现异样而放弃这一做法。第 177 页把 0.99999 接在伪造或污染的概率后，与上页说的罕见不合。这里按第 176 页明述的模型读，未采用那个数。

### 4199

推论　[`toyModel`](../../PhilosophyLean/RelativityBooks.lean#L2913)

若简表的每一列都已满足 p，再把 p 加入列的条件，任一选项是否逐列最优都不变。

~~~text
∀(A, W : 𝒰) (t : Table(A, W)) (domain, p : W → Prop) (a : A) . (∀(w : W) . domain(w) ⟶ p(w)) ⟶ (Best(t, domain, a) ↔ Best(t, λ(w : W) . domain(w) ∧ p(w), a))
~~~

**范围**　这里只看一道题的一种判断。第 177 页归知罐头安全，还要它确实安全，且信念和事实经由证据有恰当的联系。

## 罐头、鸡蛋和牛奶

[第六章第 159–161、165–166、176–178 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=187>)

> the relative cost of being wrong

第 160 页写三样商品各五元，出问题的风险依次增大。到第 178 页，韦瑟森说明，即使买坏鸡蛋和买坏罐头的损失一样，也还得考虑出错概率和核查代价。揭开蛋盒看一眼很容易，买之前检验罐内情况却难。牛奶瓶上若把到期日印得很醒目，就值得看日期。离到期还早的那瓶是否已经变质，店里很难开瓶去闻。

### 4349

辅助引理　[`repeated_check`](../../PhilosophyLean/RelativityBooks.lean#L583)

若每轮可免的损失和检查成本固定且可相加，重复任意正次数后总收益严格超过总成本，恰在单次就严格超过时。

~~~text
∀(benefit, cost, n : ℕ) . 0 < n ⟶ (economical(benefit · n, cost · n) ↔ economical(benefit, cost))
~~~

**范围**　按许多次相似的购物来算。连续查同一件商品若收益递减，就不能用这个假设。

### 4200

概念与条件　[`costsOfChecking`](../../PhilosophyLean/RelativityBooks.lean#L590)

出错的损失相同。若罐头可查出的风险权重乘以损失不高于检查代价，鸡蛋相应的数却超过检查代价，则重复任意正次数后，只有检查鸡蛋的总收益严格超过它的总成本。

~~~text
∀(loss, cans, eggs, canCost, eggCost, n : ℕ) . 0 < n ⟶ cans · loss ≤ canCost ⟶ eggCost < eggs · loss ⟶ ¬economical(cans · loss · n, canCost · n) ∧ economical(eggs · loss · n, eggCost · n)
~~~

**范围**　只计检查可以免去的损失，成本按风险权重的同一分母折算。两种商品检查难易不同。大小关系是读例所设，书中没有实测数值。

### 4201

概念与条件　[`sameRiskDifferentCosts`](../../PhilosophyLean/RelativityBooks.lean#L2920)

若可免的预期损失相同，便宜的检查成本低于它，昂贵的达到或超过它，重复任意正次数，仍只有便宜的检查严格划算。

~~~text
∀(benefit, cheap, costly, n : ℕ) . 0 < n ⟶ cheap < benefit ⟶ benefit ≤ costly ⟶ economical(benefit · n, cheap · n) ∧ ¬economical(benefit · n, costly · n)
~~~

**范围**　保持可免损失不变是为单看成本的作用。第 178 页牛奶的两个检查项目还各有出错的可能和不同的可查程度。

## 赖特所固定的证据和斯坦利接受的 E=K

[第七章第 179–181 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=189>)

> all and only what one knows

赖特列出两个时刻，关于 p 的证据全同，后来才知道 p。韦瑟森在第 180 页先用斯坦利所接受的证据说来看这句话。若证据恰好由所知组成，所知改变，证据也跟着改变。赖特仍可改说两次收到的信号和作出的反应相同。韦瑟森接下来亲自考察这种情形。

### 4202

推论　[`evidenceIdentity`](../../PhilosophyLean/RelativityBooks.lean#L2934)

若每个场合下属证据恰好就是已知，两场合中 p 是否属证据相同，它是否已知也相同。

~~~text
∀(W, P : 𝒰) (e, k : W → P → Prop) . (∀(w : W) (p : P) . e(w, p) ↔ k(w, p)) ⟶ (∀(x, y : W) (p : P) . (e(x, p) ↔ e(y, p)) ⟶ (k(x, p) ↔ k(y, p)))
~~~

**范围**　用的是斯坦利接受的证据与知识同一说。只固定收到的信号和反应还没有固定该意义的证据。

## 夏洛特在旧书店拿到的那一册

[第七章第 182、185–186、191–192 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=194>)

> the first one she saw

第 182 页写夏洛特读克拉克的《梦游者》，读到亨丽埃特·卡约在 1914 年 7 月获判无罪。变例 S 让编辑把无罪改为有罪，只有第一次印刷出了这个错。店里两册书，她拿起先看到的后印本，换个方向走进来就会拿到初印本。变例 K 中她只读 Kindle，电子版从未有过这个错。

### 4350

例证　[`charlotte`](../../PhilosophyLean/RelativityBooks.lean#L613)

后印本和电子本的叙述都正确。买纸本时还很容易拿到错的初印本，只读 Kindle 时所列近况中的叙述都正确。按这里列出的近况，前一办法不安全，后一办法安全。

~~~text
accurate(corrected) ∧ accurate(digital) ∧ nearby(false, corrected) ∧ nearby(true, digital) ∧ ¬SafeMethod(false) ∧ SafeMethod(true)
~~~

**范围**　纸本和电子本各有哪些邻近情形，由变例 S 和 K 指定。两次都读到无罪的记述。

### 4203

推论　[`format_sensitive`](../../PhilosophyLean/RelativityBooks.lean#L632)

若只读 Kindle 的夏洛特知道卡约获判无罪，而知识要求取信方法安全，就可断定变例 S 里买纸本的夏洛特不知道这件事。

~~~text
∀(knows : 𝔹 → Prop) . knows(true) ⟶ (∀(b : 𝔹) . knows(b) ⟶ SafeMethod(b)) ⟶ knows(true) ∧ ¬knows(false)
~~~

**范围**　第 191 页明说 K 知道而 S 不知道。这里只用安全的必要性排除 S。K 知道是前提。

## 夏洛特漏收的一次更新

[第七章第 180、187–188 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=197>)

> the only one not to get the push

变例 S\* 有三次阅读。第一次她读到 p。第二次所有 Kindle 都应收到改成非 p 的版本，唯独她的机器因网络故障漏收，眼前还是 p。第三次她收到了改回 p 的版本。韦瑟森说第二次她不知道，第三次她知道了。

### 4204

例证　[`updateFailure`](../../PhilosophyLean/RelativityBooks.lean#L2946)

复读时漏收了错误的更新，再读时收到了改正的更新，两次屏幕上显示同一句话。前次若收到会错，后次收不收都对。

~~~text
textAt(false, false) = textAt(true, true) ∧ ¬safeText(false) ∧ safeText(true)
~~~

**范围**　前后指 t 和 t\*。两种送达情形都算近况，漏收时仍显示最初读到的 p。后次若也漏收，仍读到 p，这是模型沿用初版得出的结果。

### 4205

推论　[`cannotReadOffSignal`](../../PhilosophyLean/RelativityBooks.lean#L2954)

若知识须安全且夏洛特在改正后已有知识，就没有只凭屏幕上这一句而两次都能符合知识归属的判法。

~~~text
∀(k : 𝔹 → Prop) . (∀(t : 𝔹) . k(t) ⟶ safeText(t)) ⟶ k(true) ⟶ ¬(∃(f : 𝔹 → Prop) . ∀(t : 𝔹) . k(t) ↔ f(textAt(t, t)))
~~~

**范围**　第 188 页用呈现给读者的材料考察赖特的例子。式中固定屏幕上读到的句子。夏洛特又读了几遍，前后是否拥有完全相同的证据仍须另查。

## 大战爆发的说明和没有落下的小行星

[第七章第 189–190 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=198>)

> A complete explanation need not be an entailing explanation

韦瑟森把两句话排在一起。巨大小行星若于 1914 年 6 月 27 日撞上萨拉热窝，第一次世界大战就不会在当时爆发。没有发生这次撞击却不属于说明大战何以在当时爆发的那些事实。第 190 页写到，当说明中的各项事实还在而另有一次撞击时，会有什么后果。

### 4206

推论　[`contingentExplanation`](../../PhilosophyLean/RelativityBooks.lean#L2966)

若实际情形有各项说明根据和所说明的结果，另一情形中根据都保留而结果消失，那么实际情形中两者同在，各项根据却没有在所有情形下都蕴涵结果。

~~~text
∀(W : 𝒰) (grounds, result : W → Prop) (actual, changed : W) . grounds(actual) ⟶ result(actual) ⟶ grounds(changed) ⟶ ¬result(changed) ⟶ (grounds(actual) ∧ result(actual)) ∧ ¬Entailing(grounds, result)
~~~

**范围**　把说明项全部保留是推理里用到的一步。所列根据是否已经给出完整的因果说明，须另由历史材料判定。

## 真、相信和态度合理在当时足以构成知识

[第七章第 188–190 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=199>)

> suffice in the circumstances

第 188–189 页把某人知道 p、p 为真、他对 p 的态度合理以及他相信 p 列为四项。在知道时，后三项给出第一项的完整说明，它们之间的相互作用可能也参与其中。第 190 页另说关切能影响这几项在具体场合够不够。韦瑟森因此容许这种构成关系是偶然的。

### 4207

概念与条件　[`buildingWithoutEntailment`](../../PhilosophyLean/RelativityBooks.lean#L2975)

在眼下的场合已知 p。若凡知道时，p 为真、对 p 的态度合理和相信 p 这三项共同给出知识的完整说明，又有一处三者齐备却没有知识，那么三项在眼下给出完整说明，又没有在所有场合都蕴涵知识。

~~~text
∀(W : 𝒰) (truth, rational, belief, knows : W → Prop) (explains : (W → Prop) → (W → Prop) → W → Prop) (actual : W) . knows(actual) ⟶ (∀(w : W) . knows(w) ⟶ explains(λ(u : W) . truth(u) ∧ rational(u) ∧ belief(u), knows, w)) ⟶ (∃(w : W) . truth(w) ∧ rational(w) ∧ belief(w) ∧ ¬knows(w)) ⟶ explains(λ(u : W) . truth(u) ∧ rational(u) ∧ belief(u), knows, actual) ∧ ¬Entailing(λ(u : W) . truth(u) ∧ rational(u) ∧ belief(u), knows)
~~~

**范围**　explains 记第 189 页的形而上学说明。反例取自韦瑟森承认理性真信念也会不足以构成知识这一点。第 190 页涉及关切的论断还要说明何时足够，证明只走到说明与蕴涵的区别。

## 很可能置身其中的地方

[第七章第 192 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=201>)

> a network of college towns and universities

韦瑟森说，自己很可能身处世界各地的一些大学和大学城，开车不远的好些地方却不在这个范围。假如他的兴趣转向附近的郊区，这个范围就会改变。他沿用达斯关于环境的说法，再看取信方法在这样的环境里表现怎样。

### 4208

例证　[`placesWithinReach`](../../PhilosophyLean/RelativityBooks.lean#L2988)

若一种关切下的环境由当事人很可能身处的地方组成，换了关切后他现在很可能身处某地而先前并非如此，就有一处地方在后来的环境中而不在从前的环境中，两个环境因而不同。

~~~text
∀(I, P : 𝒰) (easy, environment : I → P → Prop) (earlier, later : I) . (∀(i : I) (p : P) . environment(i, p) ↔ easy(i, p)) ⟶ (∃(p : P) . easy(later, p) ∧ ¬easy(earlier, p)) ⟶ (∃(p : P) . environment(later, p) ∧ ¬environment(earlier, p)) ∧ environment(later) ≠ environment(earlier)
~~~

**范围**　取附近一处郊区作见证是对原例的具体化。别处也可能退出这个范围。

## 方法在实际环境里的出错情形

[第七章第 192–193 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=201>)

> frequently goes wrong

韦瑟森说，一种方法在实际环境里经常出错，即便这一次结果正确，也不能凭它取得知识。收到的信号和身边的情形都相同，关切的差异仍可能使当事人处于不同的环境，方法在那里成功的程度也就可能不同。

### 4209

推论　[`frequentErrorInAnEnvironment`](../../PhilosophyLean/RelativityBooks.lean#L3002)

固定取信方法。两种关切下收到相同的信号，第一种情形中已经知道，第二种中这次答对而方法在该环境里经常出错。若知识要求方法在所在环境中不常出错，两次信号虽相同，第二次答对也没有取得知识，两个环境必有不同。

~~~text
∀(I, P, S : 𝒰) (environment : I → P → Prop) (signal : I → S) (frequentErrors : (P → Prop) → Prop) (right, knows : I → Prop) (i, j : I) . signal(i) = signal(j) ⟶ knows(i) ⟶ right(j) ⟶ frequentErrors(environment(j)) ⟶ (∀(k : I) . knows(k) ⟶ ¬frequentErrors(environment(k))) ⟶ signal(i) = signal(j) ∧ right(j) ∧ ¬knows(j) ∧ environment(i) ≠ environment(j)
~~~

**范围**　frequentErrors 记同一种方法在一处环境里常出错。书中没有给「常」规定数值，也未由不常出错推出已知。

## 信念的两项条件与合理性的评判

[第八章第 195–196 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=204>)

> Atomism about Rational Belief

韦瑟森重新列出第三章提出的两个必要条件。至少在一项可能的选择里把 p 当作给定，且在关心的每一项问题上加上 p 都不改变答复和理由。他把两项合起来能否充分刻画信念留作可能。柯拉琳一例接下来说明，评判一项信念的合理性时，须看她作出失当选择的原因。

### 4210

推论　[`relevantDisagreement`](../../PhilosophyLean/RelativityBooks.lean#L3509)

若信 p 须满足以上两项条件，且当事人关心的一道题在给定 p 前后答法不同，就不能说她信 p。

~~~text
∀(Q, W, R : 𝒰) (d : Dispositions(Q, W, R)) (p : W → Prop) (b : Prop) . (b ⟶ BeliefConditions(d, p)) ⟶ (∀(q : Q) . interested(d, q) ⟶ plain(d, q) ≠ supposing(d, p, q) ⟶ ¬b)
~~~

**范围**　答法包括所给理由。本步用到第二项必要条件。

## 柯拉琳把赌约当作白得一美元

[第八章第 196–197 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=205>)

> she thinks it is a free dollar

柯拉琳读可靠的历史书，记得阿金库尔战役发生在 1415 年。赌对年份可赢一美元，赌错输掉纸条上写的数目。她几分钟前见过纸条，明明写的是十亿，现在却确信是十。她愿意按十下注，若知道要冒损失十亿的危险就会退出。她押对了年份。

### 4211

例证　[`coraline`](../../PhilosophyLean/RelativityBooks.lean#L640)

设押对与押错的权重之比为 w 比一，w 大于十、小于十亿。赢一输十严格优于退出，赢一输十亿就不再严格优于退出。

~~~text
∀(w : ℕ) . 10 < w ⟶ w < 1000000000 ⟶ worth(w, 1, 1, 10) ∧ ¬worth(w, 1, 1, 1000000000)
~~~

**范围**　取自然数权重并只按金钱算，是用来说明两种选择的计算。第 196 页给出柯拉琳的选择，未给出她为年份所设的权重。

### 4212

例证　[`dispositionAndMerit`](../../PhilosophyLean/RelativityBooks.lean#L3476)

模型中只有接受赌约这一题。年份已作为给定，直接问与给定年份后问，回答都是接受，信念的两项条件都满足。在上述权重范围，按十计算期望净收益为正，按十亿计算则不为正。另有十小于五十，五十小于十亿。

~~~text
∀(w : ℕ) . 10 < w ⟶ w < 1000000000 ⟶ BeliefConditions(betMind, λ(w′ : 𝔹) . w′ = true) ∧ worth(w, 1, 1, 10) ∧ ¬worth(w, 1, 1, 1000000000) ∧ 10 < 50 ∧ 50 < 1000000000
~~~

**范围**　这里把「白得一美元」视作两次答复的共同理由，式中只记答复本身，按 RCQ 把理由也列入答复时须另给这个共同理由。第 197 页另让她在五十美元和纸条上的数目间选择，这一步与战役无关。

## 用五十美元和更换赌题追踪失当的缘由

[第八章第 197–199 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=206>)

> a pattern of irrational dispositions

让柯拉琳在五十美元和纸条的金额中选，她取五十。仍用那只信封，把战役换成别的证据很好而又不确凿的事情，她仍会下注。韦瑟森借这些做法把失当的原因追到她对信封的看法。第 199 页又容许她换掉信封以后因别的失误仍会选错。

### 4213

例证　[`dateAndEnvelope`](../../PhilosophyLean/RelativityBooks.lean#L3440)

对年份、对信封的两项态度都参与最初下注。换去信封后，再有一项涉及年份的失当选择。这与以下评判可以并存。在证明所取的例子里，第一次失当归因于她对信封的态度，第二次失当的具体原因在这两项中留空。对年份的信念仍合理。

~~~text
∃(role, source : 𝔹 → 𝔹 → Prop) . Diagnosis(role, source, λ(x : 𝔹) . ⊤, λ(p : 𝔹) . p = false) ∧ role(false, true) ∧ role(true, true) ∧ role(false, false) ∧ ¬role(true, false) ∧ source(true, true) ∧ (∀(p : 𝔹) . ¬source(p, false)) ∧ Attributed(role, source, λ(x : 𝔹) . ⊤, true) ∧ ¬Attributed(role, source, λ(x : 𝔹) . ⊤, false)
~~~

**范围**　第 199 页说另一次选择仍可能出错。例中假定确有这次失误。role 记录一种倾向涉及哪项信念，source 记录对哪一项的态度解释了失当。

### 4214

概念与条件　[`envelopeAcrossDecisions`](../../PhilosophyLean/RelativityBooks.lean#L3457)

设年份信念合理，下注失当且涉及年份与金额，选取五十美元也失当，在这两项中只涉及金额。若对某事的态度解释了相关倾向的失当就足以判这项信念不合理，而且对金额的态度至少解释了上述一次失误，那么对年份的态度不解释下注失当，金额信念不合理，确有与金额相关而与年份无关的失当选择。

~~~text
∀(P, D : 𝒰) (role, source : P → D → Prop) (defective : D → Prop) (rational : P → Prop) (date, amount : P) (bet, cash : D) . Diagnosis(role, source, defective, rational) ⟶ rational(date) ⟶ role(date, bet) ⟶ defective(bet) ⟶ role(amount, bet) ⟶ role(amount, cash) ⟶ ¬role(date, cash) ⟶ defective(cash) ⟶ (source(amount, bet) ∨ source(amount, cash)) ⟶ ¬source(date, bet) ∧ ¬rational(amount) ∧ (∃(d : D) . role(amount, d) ∧ ¬role(date, d) ∧ defective(d))
~~~

**范围**　第 197 页把多次选择的情形用作归因的证据。式中把这个归因单列为前提，保留原文由失当及其解释推得信念不合理的方向。

## 碰上十亿这个数时失去警觉

[第八章第 198–199 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=207>)

> epistemic vigilance

韦瑟森再让柯拉琳对信封里的金额有合理的信念。每逢恰好涉及十亿，她却可能没能重新考虑平日视作当然的事情。只要已经开始有意识地推敲要不要重审，就已在某种意义上重启了探究。这是他在这里谈警觉这种倾向的缘由。

### 4215

例证　[`failingToReconsider`](../../PhilosophyLean/RelativityBooks.lean#L3487)

设柯拉琳对金额的判断正确，对年份的信念合理，却仍把年份视作给定。若在此情形下沿用年份便没有重新考虑而会接受赌约，且看准这笔金额仍不重新考虑就构成实践上的失误，她会在看准金额、合理相信年份时接受赌约，并有实践上的失误。

~~~text
∀(amountCorrect, staysGiven, reopens, accepts, dateRational, practicalFailure : Prop) . amountCorrect ⟶ dateRational ⟶ staysGiven ⟶ (staysGiven ⟶ ¬reopens) ⟶ (staysGiven ⟶ accepts) ⟶ (amountCorrect ⟶ ¬reopens ⟶ practicalFailure) ⟶ amountCorrect ∧ accepts ∧ practicalFailure ∧ dateRational
~~~

**范围**　第 199 页把对这次失误的评价写成一种可能的读法。式中把这项评价列为条件。金额判断正确和未能重新考虑分开记录。

## 对战役年份的合理真信念

[第五章第 145–146 页，参见第八章第 196–197、199–200、216 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=209>)

> a rational, true belief that is not knowledge

柯拉琳相信战役发生在 1415 年有独立的来由。她误判了要承担的风险，仍照常运用这个信念。韦瑟森在第 200 页判定她有合理真信念而无知识，并指出她没有从错误信念推得年份。

### 4216

推论　[`dateBeliefAndRisk`](../../PhilosophyLean/RelativityBooks.lean#L3499)

若年份属实，柯拉琳相信它且信得合理，又若在一项该作的探究里，预取年份会因为年份可能有误而应受批评，那么按本书的知识条件，她有关于年份的合理真信念而不知道年份属实，理性真信念普遍足以构成知识的说法也随之失效。

~~~text
∀(Q, P : 𝒰) (i : Inquiry(Q, P)) (knows, trueOf, believed, rational : P → Prop) (date : P) (q : Q) . RespectsIRT(i, knows) ⟶ Inquiry.required(i, q) ⟶ Inquiry.risky(i, q, date) ⟶ trueOf(date) ⟶ believed(date) ⟶ rational(date) ⟶ (trueOf(date) ∧ believed(date) ∧ rational(date)) ∧ ¬knows(date) ∧ ¬(∀(p : P) . trueOf(p) ⟶ believed(p) ⟶ rational(p) ⟶ knows(p))
~~~

**范围**　第 200 页归给她合理真信念而不归知识。这里借第 145–146 页把核查的必要性和冒错的批评写成两个前提。她误判赌约的内容另解释她为何这样选择。

## 首掷以后再也没有正面

[第八章第 201 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=210>)

> the first coin toss lands heads

公平硬币掷到第二次出现正面就停。抛掷越来越快，纵使有无穷多次也能在有限时间内完成。A 说至少一掷出现正面或反面，B 说至少有一掷为正面，C 说首掷之后至少有一掷为正面。韦瑟森取自威廉森的论证用到 B 真而 C 假的那种结果。

### 4217

概念与条件　[`exceptionalSequence`](../../PhilosophyLean/RelativityBooks.lean#L3521)

B 真 C 假恰好是首掷为正、随后永远为反。这样的序列存在。

~~~text
∀(s : ℕ → 𝔹) . (ever(s) ∧ ¬later(s) ↔ s(0) = true ∧ (∀(n : ℕ) . s(n + 1) = false)) ∧ (∃(t : ℕ → 𝔹) . ever(t) ∧ ¬later(t))
~~~

**范围**　序列取自然数编号，首掷记 0。在这条例外序列上始终没有第二次正面。

## 两局红蓝游戏各自严格胜出的那一列

[第八章第 201–202 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=211>)

> betting on A weakly dominates betting on B

书上第一局红句说 B，蓝句说 C。第二局红句说 A，蓝句说 B。第二局押红只有在全为反面时才独胜。第一局押红独胜的情形正是上一项写出的序列。韦瑟森认为两局中合理的选择都是红真。

### 4351

推论　[`weaker_coin_claim_dominates`](../../PhilosophyLean/RelativityBooks.lean#L656)

在各列中押 B 所得都不少于押 C。首掷为正而此后全为反时，押 B 得一分，押 C 得零分。

~~~text
WeaklyBeats(headsBet, λ(x : Pair) . ⊤, false, true)
~~~

**范围**　一分和零分由证明中选定的那一列按 headsBet 直接计算。结论概括为弱占优。两位置分别记录首掷是否为正、以后是否有正面。第 4219 项再说明这里严格胜出的情形只有这一种。

### 4220

例证　[`anyOutcomeAndAHead`](../../PhilosophyLean/RelativityBooks.lean#L3585)

第二局押 A 弱支配押 B，押 A 严格多得恰好在首掷和后面各掷都没有正面的那一列。

~~~text
WeaklyBeats(outcomeBet, λ(_w : Pair) . ⊤, false, true) ∧ (∀(w : Pair) . outcomeBet(true, w) < outcomeBet(false, w) ↔ w = ⟨false, false⟩)
~~~

**范围**　本表中每种序列都有首掷，且只取正面或反面，所以 A 在各列都为真。押 B 在全为反面那一列落空。

## B 和 C 失败的概率

[第八章第 201–202 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=211>)

> one-half the probability

B 假须 C 假且首掷也为反，按首掷的公平性与独立性，B 失败的概率是 C 的一半。再看从首掷开始或从下一掷开始一直为反，韦瑟森写出使两者等概率的假定。两项合用才算出失败概率为零。

### 4218

推论　[`probability_one_and_dominance`](../../PhilosophyLean/RelativityBooks.lean#L664)

若 B 与 C 的失败权重相等，前者两倍又等于后者，且 B 真 C 假的权重不大于 C 的失败权重，则三者都为零。全表上押 C 仍做不到逐列最优。

~~~text
∀(failB, failC, exception : ℕ) . failB = failC ⟶ failB + failB = failC ⟶ exception ≤ failC ⟶ failB = 0 ∧ failC = 0 ∧ exception = 0 ∧ ¬Best(headsBet, λ(x : Pair) . ⊤, true)
~~~

**范围**　等概率这一步另用到序列性质的概率随各次抛掷的概率而定的假设。证明只在同分母的非负整数权重上解方程。无穷抛掷过程的概率解释需另给。

## 把唯一严格多得的情形看作可能

[第八章第 201–202 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=211>)

> they will take its negation to be possible

第 202 页用来反驳信度门槛的命题是「B 假或 C 真」。即使这个命题的概率为一，押 B 的理由仍用到 B 真而 C 假的可能。韦瑟森明说，从承认某事可能到不相信它的否定，接受门槛说的人未必肯走这一步。

### 4221

推论　[`takingTheExceptionAsPossible`](../../PhilosophyLean/RelativityBooks.lean#L3597)

设总重为正，B 与 C 的失败权重满足相等与折半两项条件，B 真 C 假的权重不超过 C 失败的权重。若选择者认为「B 假或 C 真」的否定有可能，且凡认为否定有可能时就不相信原命题，那么这个命题占满总重，选择者仍不相信它，也没有一个不超过总重、达到就足以让她相信它的门槛。

~~~text
∀(total, failB, failC, exc : ℕ) (might, believes : (Pair → Prop) → Prop) . 0 < total ⟶ failB = failC ⟶ failB + failB = failC ⟶ exc ≤ failC ⟶ might(λ(w : Pair) . ¬implicationBC(w)) ⟶ (∀(p : Pair → Prop) . might(λ(w : Pair) . ¬p(w)) ⟶ ¬believes(p)) ⟶ total ∸ exc = total ∧ ¬believes(implicationBC) ∧ ¬(∃(t : ℕ) . t ≤ total ∧ (t ≤ total ∸ exc ⟶ believes(implicationBC)))
~~~

**范围**　韦瑟森承认关于可能与信念的推论可能受到质疑。式中把它和选择者对这一列所持的态度分开列出。要作规范的解读，还须说明给这些权重、持这些态度的合理性。

## 在游戏中把较强的命题当作给定

[第八章第 201–202、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> they would be indifferent between the bets

韦瑟森到第 215 页再从相信所需的倾向出发。押 B 本来有一列严格多得，把 C 当作给定后那一列消失，留下的各列两边所得都相同。第 202 页的「B 假或 C 真」也能排除同一列。下列推导依第三章的条件答复要求来写。

### 4219

概念与条件　[`coinAgreement`](../../PhilosophyLean/RelativityBooks.lean#L3545)

任取保留列的范围，押 B 弱支配押 C 恰当且仅当还保留首掷独正的一列。

~~~text
∀(p : Pair → Prop) . WeaklyBeats(headsBet, p, false, true) ↔ p(⟨true, false⟩)
~~~

**范围**　这一列是唯一严格优势的来源。改权重本身不改留列范围。

### 4357

推论　[`dominanceQuestionOnTheCoins`](../../PhilosophyLean/RelativityBooks.lean#L3569)

若一种假定排除了首掷为正、以后全为反的那列，它就使押 B 是否弱支配押 C 的答复改变，因而既不满足 RCQ，也不满足两项信念条件的合取。

~~~text
∀(p : Pair → Prop) . ¬p(⟨true, false⟩) ⟶ ¬RCQ(coinQuestion, p) ∧ ¬BeliefConditions(coinQuestion, p)
~~~

**范围**　当事人关心两项赌注的比较，原答复按全表比较，条件答复在同一张表上留取满足条件的列。第 215 页直接说给定较强命题后两项无差别。

## 表 8.1 两行各自的收益

[第八章第 203 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=212>)

> An underspecified decision problem

第一行在两列得四和零，第二行在两列都得一。韦瑟森给定表中各数，却没有说明两列所列情形的相对概率。拿到这种资料，还能算出改变偏好的分界。

### 4222

概念与条件　[`tableEightOne`](../../PhilosophyLean/RelativityBooks.lean#L3642)

给两列权重 x、y。第一行得四或零，第二行恒得一。第一行的加权收益较大恰在 y 小于 3x 时，第二行较大恰在 y 大于 3x 时。

~~~text
∀(x, y : ℕ) . (weighted(choiceValue, false, x, y) < weighted(choiceValue, true, x, y) ↔ y < 3 · x) ∧ (weighted(choiceValue, true, x, y) < weighted(choiceValue, false, x, y) ↔ 3 · x < y)
~~~

**范围**　等于 3x 时同分。把两数之比读作概率比时须总重为正。

## 表 8.2 的列由另一位玩家选择

[第八章第 204 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=213>)

> choices of Column

列方选第二列总得一，选第一列总得零。表中收益和双方的理性为共同知识。行方从列方的利益就能判定她会出第二列，从而选第二行。韦瑟森据此说明，推断别的理性行动者会怎样选，能提供先前所缺的信息。

### 4223

例证　[`tableEightTwo`](../../PhilosophyLean/RelativityBooks.lean#L3651)

列方选第二列总比第一列多得，双方互为最佳回应的纯选择恰是第二行和第二列。

~~~text
∀(a, b : 𝔹) . (∀(x : 𝔹) . otherValue(x, true) < otherValue(x, false)) ∧ (mutualBest(choiceValue, otherValue, a, b) ↔ a = false ∧ b = false)
~~~

**范围**　由列方严格占优先确定它的选择。行方的收益数值仍跟上表相同。

## 表 8.3 与混合策略的认识论解释

[第八章第 205–206 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=214>)

> Death in Damascus

没有哪一格能让双方都无意单方面改变选择。让每一方依他对对手的判断计算两项选择的收益，就能找出两项同分所需的概率。韦瑟森随即引斯塔尔纳克，说明怎样把这个概率读成对另一位玩家会怎样选的信度。

### 4224

概念与条件　[`mixedDamascus`](../../PhilosophyLean/RelativityBooks.lean#L3665)

正分母 d 下，给第一行权重 r、第一列权重 c，只有最佳回应得正权重，恰在 2r=d 且 20c=11d 时。

~~~text
∀(d, r, c : ℕ) . 0 < d ⟶ (damascus(d, r, c) ↔ 2 · r = d ∧ 20 · c = 11 · d)
~~~

**范围**　行方各格先同加 1 消去负数，得到第一行概率二分之一、第一列二十分之十一。整数分母须能表示它们。

## 表 8.4 的向上、向下

[第八章第 206–207、209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=215>)

> at least one player plays

只要有一人出向上，两人各得一美元。都出向下则一无所得。韦瑟森先分开算其中一人的收益，再用博弈的对称性和暂取的唯一性假设，把双方出向上的概率写成同一个 x。

### 4238

概念与条件　[`conditionalBest`](../../PhilosophyLean/RelativityBooks.lean#L6059)

依出牌时给对手向上、向下的权重 x、y，自己向上总能达到最大，向下也达到最大恰在 y 为零时。

~~~text
∀(x, y : ℕ) . bestArrow(true, x, y) ∧ (bestArrow(false, x, y) ↔ y = 0)
~~~

**范围**　两者都零仍有形式等式。把权重读成概率须总重为正，且取玩家决定时所据的估计。

### 4225

概念与条件　[`upDownEquilibria`](../../PhilosophyLean/RelativityBooks.lean#L3676)

两人的向上权重各为 a、b，总重各为 d。正权重只给期望最佳回应，恰好要求 a、b 均不超过 d，且至少一项等于 d。

~~~text
∀(d, a, b : ℕ) . upDown(d, a, b) ↔ a ≤ d ∧ b ≤ d ∧ (a = d ∨ b = d)
~~~

**范围**　取共同正分母才能解释为概率。书中先加上共同概率的限制，下项把它代入。

### 4226

推论　[`symmetryStep`](../../PhilosophyLean/RelativityBooks.lean#L3681)

两位玩家出向上的权重同为 x 时，互为最佳回应恰好要求 x 等于总重 d。

~~~text
∀(d, x : ℕ) . upDown(d, x, x) ↔ x = d
~~~

**范围**　韦瑟森借博弈的对称性和同一证据只许一种理性信度来取得相同的 x。第 206 页明说他暂用这项唯一性假设，随后撤去它。

## 根据理性得知 A 会出向上的反证

[第八章第 206–207 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=216>)

> Whatever reason

若单凭已知的理性就能知道 A 会出向上，同一理由也应使 A 认定 B 会出向上。这时 A 出哪张牌都得一。若两项同分就可以任选，原来那份关于理性的资料便不能单独决定 A 的出牌。韦瑟森接下来详论同分时是否仍有他所未算入的理由。

### 4227

推论　[`notForcedUp`](../../PhilosophyLean/RelativityBooks.lean#L3753)

若能单凭理性得知 A 向上便能让 A 排除 B 向下，若 A 向下在所留各列都最优便可选，又若单凭理性得知 A 向上要求一切许可的选择都向上，就不能由此得知 A 向上。

~~~text
∀(know : Prop) (domain, allowed : 𝔹 → Prop) . (know ⟶ ¬domain(false)) ⟶ (Best(arrow, domain, false) ⟶ allowed(false)) ⟶ (know ⟶ (∀(b : 𝔹) . allowed(b) ⟶ b = true)) ⟶ ¬know
~~~

**范围**　把理由对另一方也有效、同分时可选以及所用资料足以确定选择分成三项前提。题中的已知限于此处列出的资料。

## 对手的理性和收益表都已知

[第八章第 206–208 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=217>)

> no way that DOWN can return 0

如果对方可能出向下，自己出向下就可能一无所得。若已知对方理性，又把向上当作理性的必然结果，表中带来零收益的那一列也就不能再用。韦瑟森特别说明了假定双方都知道表的正确性和对手的理性在此处的作用。

### 4228

概念与条件　[`gameDomain`](../../PhilosophyLean/RelativityBooks.lean#L3719)

自己向上弱支配向下恰在域内还有对手向下这一列时，自己向下能逐列最优则恰在这一列已删时。

~~~text
∀(domain : 𝔹 → Prop) . (WeaklyBeats(arrow, domain, true, false) ↔ domain(false)) ∧ (Best(arrow, domain, false) ↔ ¬domain(false))
~~~

**范围**　保留一列但给零权重，仍能提供严格支配差额。

### 4230

推论　[`whenRationalityFixesTheMove`](../../PhilosophyLean/RelativityBooks.lean#L3768)

若保留的各列中对手都理性，且理性要求他出向上，就排除了他出向下的那列。自己出向下便在余下各列同样最优，向上也就不再弱支配向下。

~~~text
∀(live, rational : 𝔹 → Prop) . (∀(b : 𝔹) . live(b) ⟶ rational(b)) ⟶ (∀(b : 𝔹) . rational(b) ⟶ b = true) ⟶ ¬live(false) ∧ Best(arrow, live, false) ∧ ¬WeaklyBeats(arrow, live, true, false)
~~~

**范围**　理性必然要求向上是第 208 页这一步暂取的假定。收益按表 8.4 固定。

## 第 208 页的数字和表 8.4

[第八章第 206–208 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=217>)

> But if the table is wrong

第 208 页第二段印的是「There is no outcome on the table where UP returns 1」。表 8.4 上排两格却都得一，下句也把向上可能得零放在表有误的情形下。依这两处，前句末尾的 1 疑应作 0。同页关于双方确信哪一项更多的措辞，与前页所举情形次序也有出入。以下只用明确给出的数值。

### 4229

校读　[`bothRisks`](../../PhilosophyLean/RelativityBooks.lean#L3744)

若另加一列代表收益表有误，并在这列给向上零、向下一，连同原有两列比较，两种选择都不弱支配另一种。

~~~text
¬WeaklyBeats(uncertainTable, λ(x : Option(𝔹)) . ⊤, true, false) ∧ ¬WeaklyBeats(uncertainTable, λ(x : Option(𝔹)) . ⊤, false, true)
~~~

**范围**　第 208 页只说表有误时向上也可能得零。让向下在该列得一是这次计算为显示严格差额所加的数。

## 观察者 C 给 A 向下的信度

[第八章第 208–209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> C must have at least credence

韦瑟森现在撤去唯一性假定。若 C 给 A 向下的信度为正数 ε，且 A 会最大化期望效用是共同接受的，那么 C 至少要以 ε 的信度认为 A 给 B 向上的信度为一。这一步先要用到 A 出牌时怎样看 B。下列有限计算逐个记录 C 所考虑的情形。

### 4233

推论　[`observerBound`](../../PhilosophyLean/RelativityBooks.lean#L6020)

C 的有限记录中，每项正权记录都让 A 作期望最佳回应，则 A 向下的总权重不大于 A 给 B 向下零权重的记录总重。

~~~text
∀(records : List(Report)) . (∀(r : Report) . r ∈ records ⟶ 0 < mass(r) ⟶ bestArrow(move(r), yes(r), no(r))) ⟶ tally(goesDown, records) ≤ tally(certainUp, records)
~~~

**范围**　逐项计入后求和，不要求 ε 全落在一个情形上。读成概率一须各自的总重为正。

### 4239

推论　[`witnessForTheObserver`](../../PhilosophyLean/RelativityBooks.lean#L6078)

若在 C 赋予正权的每条记录里，A 对 B 的预测有正的总重，所选也是期望最佳回应，且 C 给 A 向下的总重为正，那么有一条 C 赋予正权的记录，其中 A 选向下，给 B 向上正权、向下零权。

~~~text
∀(records : List(Report)) . (∀(r : Report) . r ∈ records ⟶ 0 < Report.mass(r) ⟶ bestArrow(Report.move(r), Report.yes(r), Report.no(r))) ⟶ (∀(r : Report) . r ∈ records ⟶ 0 < Report.mass(r) ⟶ 0 < Report.yes(r) + Report.no(r)) ⟶ 0 < tally(goesDown, records) ⟶ (∃(r : Report) . r ∈ records ∧ 0 < Report.mass(r) ∧ Report.move(r) = false ∧ 0 < Report.yes(r) ∧ Report.no(r) = 0)
~~~

**范围**　第 4233 项算所涉记录的总重。这里从中取出一条，明列 A 自己的总重为正的要求。各条里的 A 不必使用同一个分母。

## 对同一个事件是否给零权的判断

[第八章第 208–209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> given the exact same evidence

韦瑟森提出的第一条理由是，两人有完全相同的证据，却把一种可能看得相对另一种无限地不可能，颇为奇怪。下面只取其中从零权到零权这一步。A 给 B 向下零权，传给 C 时，所谈的仍是 B 的行动。

### 4234

推论　[`oneEventOnly`](../../PhilosophyLean/RelativityBooks.lean#L6041)

设在 C 赋予正权的每条记录中 A 都作期望最佳回应。又设每逢这样的记录中 A 给 B 向下零权，C 也给 B 向下零权。若 C 给 A 向下的总权重大于零，则 C 给 B 向下零权。

~~~text
∀(records : List(Report)) (cDownB : ℕ) . (∀(r : Report) . r ∈ records ⟶ 0 < mass(r) ⟶ bestArrow(move(r), yes(r), no(r))) ⟶ (∀(r : Report) . r ∈ records ⟶ 0 < mass(r) ⟶ no(r) = 0 ⟶ cDownB = 0) ⟶ 0 < tally(goesDown, records) ⟶ cDownB = 0
~~~

**范围**　所加条件把同一事件的零权判断从 A 传给 C。前提的正权说的是 A 的出牌，所得零权说的是 B 的出牌。

### 4235

例证　[`commonZerosWithoutUniqueness`](../../PhilosophyLean/RelativityBooks.lean#L5998)

给两种结果配一比二和二比一两套权重。对每个事件，两套配法都同意它是不是零权重，其中一个结果的概率却分别是三分之一和三分之二。

~~~text
(∀(p : 𝔹 → 𝔹) . twoMass(1, 2, p) = 0 ↔ twoMass(2, 1, p) = 0) ∧ twoMass(1, 2, id) ≠ twoMass(2, 1, id)
~~~

**范围**　这是我们用来说明同判零权这项条件强弱的算例。第 209 页明说韦瑟森仍不接受信度唯一性。

## B 对 A 的预测与 C 的预测相同的可能

[第八章第 206、208–209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> someone in the same evidential situation

第二条理由涉及 C 怎样估计 B 对 A 的信度。若 B 和 C 都给 A 向下同一份正信度，则按表 8.4，B 向上严格多得。书中接着说 C 得以信度一排除两者同意，随后质疑这样做是否合理。以下把收益的计算、排除同意的要求及其后果分开。

### 4240

推论　[`agreeingWithAnObserver`](../../PhilosophyLean/RelativityBooks.lean#L6108)

若 B 同 C 一样给 A 向下以正权重，且 B 选的是期望最佳回应，B 就出向上，向下不能成为期望最佳回应。

~~~text
∀(aUp, aDown : ℕ) (choice : 𝔹) . 0 < aDown ⟶ bestArrow(choice, aUp, aDown) ⟶ choice = true ∧ ¬bestArrow(false, aUp, aDown)
~~~

**范围**　aUp 和 aDown 是 B 给 A 的两项权重。用到的只有后者为正。这一步得出 B 的选择，还要另列 C 对 B 所持看法的估计。

### 4241

概念与条件　[`probabilityOfAgreement`](../../PhilosophyLean/RelativityBooks.lean#L6121)

设 C 给 A 向下的权重和给 B 与自己同意的权重都不超过共同的正总重。若给向下正权就得给同意零权，且 C 给同意正权，那么 C 给向下零权，给向上满权，仍给同意正权。

~~~text
∀(forecastDown, agreement, total : ℕ) . 0 < total ⟶ forecastDown ≤ total ⟶ agreement ≤ total ⟶ (0 < forecastDown ⟶ agreement = 0) ⟶ 0 < agreement ⟶ forecastDown = 0 ∧ total ∸ forecastDown = total ∧ 0 < agreement
~~~

**范围**　韦瑟森以 Somehow 引出确信不同意这一步。式中把它单列为条件。另把他对零信度的疑虑读成给同意正权的要求。两个前提各有来由。

## 模型检验所用的预测和行动

[第八章第 206、208–209、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> the same credences they do

为核对上一步中用 Somehow 引出的判断，先只取表 8.4 和最大化期望效用。我们让 A 对 B 出向上的信度为一，B 和 C 对 A 出向上的信度都小于一。这是一组检验条件。韦瑟森在第 215 页还判定 A 在两项行动之间无差异是不合理的。

### 4231

例证　[`asymmetricReplies`](../../PhilosophyLean/RelativityBooks.lean#L3685)

取 a 小于 d，给 A 向上权重 a，给 B 向上满权重 d。A 的两项同分，B 严格偏好向上，仍互为期望最佳回应。两人的向上权重都取 a 便不满足该条件。

~~~text
∀(d, a : ℕ) . a < d ⟶ upDown(d, a, d) ∧ ¬upDown(d, a, a) ∧ weighted(arrow, false, d, 0) = weighted(arrow, true, d, 0) ∧ weighted(arrow, false, a, d ∸ a) < weighted(arrow, true, a, d ∸ a)
~~~

**范围**　这里仅按期望评判。同分时用到的许可正是第 207 页讨论过的前提。

### 4232

例证　[`sharedForecast`](../../PhilosophyLean/RelativityBooks.lean#L3700)

C 和 B 同给 A 向上权重 a，总重 d 大于 a。A 给 B 向上满权，则 A 两项都能最大化期望，B 出向上也最大化期望。可以安排 C 在 A 的两种行动下都预期 B 与自己同意，给同意的权重于是为 d。

~~~text
∀(d, a : ℕ) . a < d ⟶ 0 < d ∸ a ∧ upDown(d, a, d) ∧ (∀(actual : 𝔹) . bestArrow(actual, d, 0) ∧ bestArrow(true, a, d ∸ a)) ∧ (∃(cb : 𝔹 → ℕ) . (∀(actual : 𝔹) . cb(actual) = a) ∧ (if cb(true) = a then a else 0) + (if cb(false) = a then d ∸ a else 0) = d)
~~~

**范围**　第 4241 项关于同意权重为零的条件还需要表中最佳回应之外的理由。这里写出只按最佳回应时容许的一种预测。

## 模型中对行动和预测的逐层把握

[第八章第 206、208–209、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> common ground

第 209 页把 A 会最大化期望效用称为共同接受的事。我们让 A 知道自己的选择，让 B 和 C 在两种选择之间保持同一组权重。在这些补设下，关于最佳回应的判断可以一层层重复。这里的信念按每个正权情形都成立来解释，量词及于任意有限层数。

### 4340

例证　[`everyOrder`](../../PhilosophyLean/RelativityBooks.lean#L5812)

A 两种行动权重均正。在任何有限长度、任意人次的信念嵌套下，都保留双方的期望最佳回应、B 与 C 预测相同、C 给 A 向下正权以及各人未排除实况。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ 0 < b ⟶ (∀(chain : List(Person)) (w : 𝔹) . nested(a, b, facts(a, b), chain, w))
~~~

**范围**　这里每一层「信」按所有正权世界都真解释。没有把第三章的 Given 与 RCQ 直接拿来定义这些高阶态度。

### 4341

概念与条件　[`swap`](../../PhilosophyLean/RelativityBooks.lean#L5830)

此族联合权重在对调 A、B 后不变，恰在 A 向下权重为零时。

~~~text
∀(a, b : ℕ) . (∀(x, y : 𝔹) . joint(a, b, x, y) = joint(a, b, y, x)) ↔ b = 0
~~~

**范围**　收益表已对称。出牌分布也要对称是另加条件。

### 4342

反例　[`strictness`](../../PhilosophyLean/RelativityBooks.lean#L5839)

两种权重均正时，所有有限层的上述判断成立，C 却不确信 A 向上，联合分布也不对称。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ 0 < b ⟶ (∀(w : 𝔹) . (∀(chain : List(Person)) . nested(a, b, facts(a, b), chain, w)) ∧ ¬believes(a, b, C, λ(v : 𝔹) . v = true, w) ∧ ¬(∀(x, y : 𝔹) . joint(a, b, x, y) = joint(a, b, y, x)))
~~~

**范围**　若另采第 215 页排除无差异的理性标准，A 的行为便不再满足要求。

## 调换玩家后仍许可的预测

[第八章第 206、209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> even without Uniqueness

若还要让证据地位相同的玩家可以互换，可以在模型里要求对换后的预测也获准。再要求各种预测对 A 向下是否为零保持一致，就把关于同一件事的判断和玩家间的对称性连了起来。这是我们补出的一种推法。

### 4236

推论　[`swapAndNull`](../../PhilosophyLean/RelativityBooks.lean#L5953)

若每对获准预测都符合期望最佳回应且对调后仍获准，各预测对 A 向下是否零权意见一致，恰好等于每对都给双方向上满权重。

~~~text
∀(d : ℕ) (R : ℕ → ℕ → Prop) . (∀(a, b : ℕ) . R(a, b) ⟶ upDown(d, a, b)) ⟶ exchangeableSet(R) ⟶ (sameNull(d, R) ↔ (∀(a, b : ℕ) . R(a, b) ⟶ a = d ∧ b = d))
~~~

**范围**　只需对同一玩家的一个零事件比较。把每对预测都用于双方行动时的计算，是额外要求。

### 4237

反例　[`separateRequirements`](../../PhilosophyLean/RelativityBooks.lean#L5967)

设 A 向上不足满权、B 满权。连交换所得一起收下，能换位却不再同判零权。只留原来一对，便同判零权却不许换位。

~~~text
∀(d, a : ℕ) . a < d ⟶ (∃(R : ℕ → ℕ → Prop) . (∀(u, v : ℕ) . R(u, v) ⟶ upDown(d, u, v)) ∧ R(a, d) ∧ exchangeableSet(R) ∧ ¬sameNull(d, R)) ∧ (∃(R : ℕ → ℕ → Prop) . (∀(u, v : ℕ) . R(u, v) ⟶ upDown(d, u, v)) ∧ R(a, d) ∧ sameNull(d, R) ∧ ¬exchangeableSet(R))
~~~

**范围**　两套都满足最佳回应条件。可否交换得看两方证据是否真能这样换。

## 从不能知道到不能完全相信

[第八章第 207、209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> full belief is incompatible

第 209 页末段重提第 207 页的反证，接着说我们知道这个证明，又说完全相信一件事与知道自己不可能知道它不相容。凭这两步，他从不能知道走到不能完全相信，回到本章所论信度为一能否充分说明信念。

### 4242

推论　[`fromNotKnowing`](../../PhilosophyLean/RelativityBooks.lean#L3760)

若已论证无法知道，且主体由此认清这一限制，而完全相信又不容同时认清该限制，便不能完全相信。

~~~text
∀(canKnow, knowsLimit, full : Prop) . ¬canKnow ⟶ (¬canKnow ⟶ knowsLimit) ⟶ (full ⟶ ¬knowsLimit) ⟶ ¬full
~~~

**范围**　后两项是书页 209 从不可知走到不信所用的认识前提，不能从四格计算读出。

## 在两个信度之间划线

[第八章第 210–211 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=219>)

> 0.98755

第 210 页把信度 0.9876、0.9875 和门槛 0.98755 放在一起。周围情形若没有让这些数字本身显得要紧，极小的差额却会决定是否相信。韦瑟森接着比较「热天」这类日常说法和信念在解释行动时的作用。

### 4243

辅助引理　[`arbitraryLine`](../../PhilosophyLean/RelativityBooks.lean#L3784)

取十万分之一为单位，98755 高于 98750 而低于 98760。若只要达到门槛便算信，要使后一数达标、前一数不达标，门槛须大于 98750 且不大于 98760。

~~~text
98750 < 98755 ∧ 98755 < 98760 ∧ (∀(t : ℕ) . ¬(t ≤ 98750) ∧ t ≤ 98760 ↔ 98750 < t ∧ t ≤ 98760)
~~~

**范围**　第 210 页还讨论分界模糊的解释。算术只标出这三个数的位置。

## 有例外仍能解释行动的概括

[第二章第 27 页，参见第八章第 211–212 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=220>)

> the only way to get

韦瑟森说，想得到 O，相信做 X 是唯一途径，又相信做 X 的代价相对 O 的好处不大，且不会因此失去取得其他相当好结果的机会，通常就会做 X。这种概括容许例外，仍可用于说明行动。他承认赋给信念这种解释作用是自己的前提。第 27 页布莱斯已为婴儿一秒钟的快乐下注，若年份错了，代价是全人类永受苦难。第 211 页再谈照高信度归给他信念时，拒赌仍可能很合理。

### 4244

例证　[`highChanceBadBet`](../../PhilosophyLean/RelativityBooks.lean#L3794)

任给 m/n 小于一，取胜负权重为 m+1 与 n−m，胜率便严格超过原线。胜得一、败失 m+2 时，加权损失仍大于加权收益。

~~~text
∀(m, n : ℕ) . m < n ⟶ (m + 1) · n > m · (n + 1) ∧ (n ∸ m) · (m + 2) > (m + 1) · 1 ∧ ¬worth(m + 1, n ∸ m, 1, m + 2)
~~~

**范围**　这是我们用有限数值说明一种悬殊的得失。布莱斯所遇到的后果在书里没有标价。

## 玛丽如实报告发生的机会

[第八章第 212 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=221>)

> one in a thousand

玛丽知道机会是 0.999，信度也随所知的机会而定。她答助手说大概要发生，仍有千分之一的可能不发生。事情恰好没有发生。韦瑟森肯定她的回答完全正确，接着说明若另把对事件的信念归给她，就要说她犯过一次错。

### 4246

推论　[`anAccurateChanceReport`](../../PhilosophyLean/RelativityBooks.lean#L3815)

用千分数记机会为 999，信度与机会相等，报告的数又同信度相等。若事情没有发生，相信它会发生就会犯错，而玛丽没有犯错，那么她报告的机会正确，信度是千分之九百九十九，事情没有发生，她也没有相信它会发生。

~~~text
∀(chance, credence, reported : ℕ) (happens, believes, mistaken : Prop) . chance = 999 ⟶ credence = chance ⟶ reported = credence ⟶ ¬happens ⟶ (believes ⟶ ¬happens ⟶ mistaken) ⟶ ¬mistaken ⟶ reported = chance ∧ credence = 999 ∧ ¬happens ∧ ¬believes
~~~

**范围**　believes 的内容是 p 会发生。玛丽没有犯错是第 212 页另给的判断。只凭报告的数值正确还得不到这个判断。

## 照门槛说归给玛丽的两项信念

[第八章第 212–213 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=222>)

> she believes both

玛丽认真说出了也可能不发生。若信度达到门槛便相信事情会发生，而她又相信这件事可能不发生，便要把两项信念都归给她。韦瑟森用她的答复和红蓝游戏中的选择讨论这种归属带来的困难。

### 4245

概念与条件　[`bothAttitudesUnderTheThreshold`](../../PhilosophyLean/RelativityBooks.lean#L3805)

假定门槛至多为千分之九百九十九，达到它就算相信事情会发生。若玛丽真诚地说事情可能不发生，且凭这句答复能归给她对这种可能的信念，就会把事情会发生和事情可能不发生两项信念一同归给她。

~~~text
∀(believesEvent, saysMightFail, believesMightFail : Prop) (threshold : ℕ) . threshold ≤ 999 ⟶ (threshold ≤ 999 ⟶ believesEvent) ⟶ saysMightFail ⟶ (saysMightFail ⟶ believesMightFail) ⟶ believesEvent ∧ believesMightFail
~~~

**范围**　这里检验第 213 页按门槛说会有的归属。第二项的内容是「可能不发生」。韦瑟森还评价这种信念组合的合理性，评价所用的前提须另说明。

## 两个合取支各自过线

[第八章第 213–214 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=223>)

> credence in C is greater

韦瑟森列出理性主体对两个命题和它们的合取各有怎样的信度。两个命题各自都严格过线，合取却严格低于线。这里给出四种互斥情形的整数权重，检查这种数值组合是否可能。

### 4247

例证　[`conjunctionAtAnyLine`](../../PhilosophyLean/RelativityBooks.lean#L3825)

对零与一之间的任意有理门槛 m/n，给同真、仅前真、仅后真、同假各 3m−1、2、2、3(n−m−1) 份。总数为 3n。每个命题各占 3m+1，合取却只有 3m−1。

~~~text
∀(m, n : ℕ) . 0 < m ⟶ m < n ⟶ (∃(both, first, second, neither : ℕ) . ((both + first) + second) + neither = 3 · n ∧ 3 · m < both + first ∧ 3 · m < both + second ∧ both < 3 · m)
~~~

**范围**　数值都严格离开门槛，达标含不含等号不影响这一例。这是我们补出的构造。主体是否知晓并反思认可自己的各项态度，另见下项。

## 从一种例子常见推到另一种也常见

[第八章第 213–214 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=223>)

> just as common

前一种三元组中，主体相信两项却不相信合取。后一种写的是三项信度分别比门槛高还是低。两次都要求主体知道自己的这些态度并经反思认可。韦瑟森把能否有一例和是否同样常见分开讨论。这是他谈序言悖论的用意。

### 4248

推论　[`strictCrossingsTransfer`](../../PhilosophyLean/RelativityBooks.lean#L3834)

若信度严格高于门槛就信，严格低于就不信，那么凡具备共同资格、两个命题各自的信度都严格过线、合取的信度严格低于线的事例，都给出一个具备共同资格、信两项而不信合取的事例。

~~~text
∀(S : 𝒰) (shared : S → Prop) (b : S → 𝔹 → 𝔹 → Prop) (c : S → 𝔹 → 𝔹 → ℕ) (t : ℕ) . (∀(s : S) (x, y : 𝔹) . t < c(s, x, y) ⟶ b(s, x, y)) ⟶ (∀(s : S) (x, y : 𝔹) . c(s, x, y) < t ⟶ ¬b(s, x, y)) ⟶ (∀(s : S) . shared(s) ⟶ t < c(s, true, false) ⟶ t < c(s, false, true) ⟶ c(s, true, true) < t ⟶ shared(s) ∧ b(s, true, false) ∧ b(s, false, true) ∧ ¬b(s, true, true))
~~~

**范围**　shared 要求两种写法都保留理性、自知和反思认可。这是一项逐例的推论。对恰在门槛上的情形没有规定。要比较常见程度，所取样本和资格须一致。

## 第 215 页新添的「第二掷以后」

[第八章第 201、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> after the second

第 201 页的停止规则是第二次出现正面就停。第 215 页把首掷以后有正面和第二掷以后有正面一并列为概率一。照前面的规则，如果开头两次都是正面，后者就没有机会发生。以下计算保留规则，把「第二掷以后」读作第二次投掷结束之后。

### 4249

校读　[`stoppingMatters`](../../PhilosophyLean/RelativityBooks.lean#L3614)

四种开局各 n 份，n 为正，每种开局符合条件的份数至多 n，两正开局为零。合计至多 3n，低于总共的 4n。

~~~text
∀(afterTwo : Pair → ℕ) (n : ℕ) . 0 < n ⟶ (∀(i : Pair) . afterTwo(i) ≤ n) ⟶ (∀(i : Pair) . firstTwo(i) ⟶ afterTwo(i) = 0) ⟶ ([count : ℕ ≔ ((afterTwo(⟨true, true⟩) + afterTwo(⟨true, false⟩)) + afterTwo(⟨false, true⟩)) + afterTwo(⟨false, false⟩)] count ≤ 3 · n ∧ count < 4 · n)
~~~

**范围**　要把它读成四分之三的上界，须两掷独立公平。其余开局的尾部还没计入成功率。

### 4364

辅助引理　[`earliestHead`](../../PhilosophyLean/RelativityBooks.lean#L4831)

尾序列有正面，当且仅当其中有一次正面，在它之前的尾部投掷全为反面。

~~~text
∀(s : ℕ → 𝔹) . reachedHead(s) ↔ ever(s)
~~~

**范围**　用自然数的最早出现位置，找出停掷前实际能掷到的第一枚尾部正面。

### 4250

概念与条件　[`literalReading`](../../PhilosophyLean/RelativityBooks.lean#L4847)

把余下的结果预先备好，第二掷以后实际再有正面，恰在前两掷未同正且备用序列有正面时。前两掷同正则不可能。

~~~text
∀(i : Pair) (s : ℕ → 𝔹) . (afterSecond(i, s) ↔ ¬firstTwo(i) ∧ ever(s)) ∧ (afterSecond(⟨true, true⟩, s) ↔ ⊥)
~~~

**范围**　只要开头尚未停，到备用序列首次正面以前就不会停。未用到的结果不算实际掷出。

## 按开头两次投掷分别计算

[第八章第 201–202、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> assigns probability one to these propositions

把尚未掷出的各次结果先写成备用序列。开头两次都为正面时已经停掷，其余三种开头都能掷到后段第一个正面。先用有限长的序列核算，再把第 202 页对无限尾段所用的概率条件代回去。

### 4251

推论　[`finiteCounts`](../../PhilosophyLean/RelativityBooks.lean#L5687)

再备 m 掷，三种未停开局共 3(2ᵐ−1) 种后续达成目标。若四种开局都继续，则有 4(2ᵐ−1) 种。

~~~text
∀(m : ℕ) . [hits : ℕ ≔ ((stoppedCount(⟨true, true⟩, m) + stoppedCount(⟨true, false⟩, m)) + stoppedCount(⟨false, true⟩, m)) + stoppedCount(⟨false, false⟩, m)] hits + 3 = 3 · 2 ^ m ∧ 4 · hitCount(m) + 4 = 4 · 2 ^ m
~~~

**范围**　分别把未用的位置任意补满。每个可继续的开局仅全反的尾串没有正面。

### 4365

辅助引理　[`finiteTailError`](../../PhilosophyLean/RelativityBooks.lean#L4867)

任给自然数 q，可选 m 使 3q 小于 4·2ᵐ，三个未停开局的成功串数加三正好是 3·2ᵐ。

~~~text
∀(q : ℕ) . ∃(m : ℕ) . 3 · (2 ^ m ∸ 1) + 3 = 3 · 2 ^ m ∧ 3 · q < 4 · 2 ^ m
~~~

**范围**　q 为正时，有限比例距四分之三可小于 1/q。计数仍保留那三条全反尾串。

### 4252

推论　[`exactThreeQuarters`](../../PhilosophyLean/RelativityBooks.lean#L4857)

四种开头都取同样的正权重 n。若各自后段始终为反面的权重相同，又满足第 202 页的相等与折半关系，这个权重就为零。保留停止规则时，第二掷以后有正面的总重为 3n。若四种开头都能继续，总重便是 4n。

~~~text
∀(n, a, b : ℕ) . 0 < n ⟶ a = b ⟶ a + a = b ⟶ ([stopped : ℕ ≔ ((n ∸ a) + (n ∸ a)) + (n ∸ a)] [continued : ℕ ≔ stopped + (n ∸ a)] stopped = 3 · n ∧ continued = 4 · n ∧ stopped < continued)
~~~

**范围**　前者的概率为四分之三，后者为一。对无限尾段仍用给定的概率关系。第 201 页 C 从首掷以后算，开头两个正面也使 C 成立。

## 预取对方出向上以后

[第八章第 206–209、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> indifferent between UP and DOWN

第 215 页说，若相信对方会出向上，自己在两种出牌之间便会无差异。他在这里认为无差异不合理。第 207–208 页还谈到双方对收益表和彼此理性的了解。下两项固定表 8.4，只检查把弱支配的比较列入关心的题目时，给定对手向上对答复的影响。

### 4253

概念与条件　[`decidingColumn`](../../PhilosophyLean/RelativityBooks.lean#L6143)

另设一道已经排除对手向下的选择题，为 Given 提供见证。当前关心向上是否弱支配向下。模型中信念的两项条件都满足，恰好在当前表已无对手向下那一列时。

~~~text
∀(live : 𝔹 → Prop) . Given(comparison(live), otherUp) ∧ (BeliefConditions(comparison(live), otherUp) ↔ ¬live(false))
~~~

**范围**　这个比较用的是原表与给定对手向上以后保留的列。原表若留着向下那一列，求交便删掉唯一严格多得的情形。

### 4254

例证　[`sameForecastDifferentQuestions`](../../PhilosophyLean/RelativityBooks.lean#L6167)

双方给向上满权重时互为最佳回应，两种出牌期望相同。当前表仅留对手向上，两项信念检验都通过。全表都留着就不能都通过。

~~~text
∀(d : ℕ) . upDown(d, d, d) ∧ weighted(arrow, false, d, 0) = weighted(arrow, true, d, 0) ∧ BeliefConditions(comparison(otherUp), otherUp) ∧ ¬BeliefConditions(comparison(λ(x : 𝔹) . ⊤), otherUp)
~~~

**范围**　概率解释取正总重。两次计算只改变是否保留零权重列。

## 把给定 p 时的偏好带回直接选择

[第三章第 69 页，参见第八章第 215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> lawlike generalisations

第 215 页回应划线的困难。相信 p，又相信在 p 下 A 胜于 B，通常就会偏好 A 胜于 B。韦瑟森说，发生例外时得说明出了什么事。这里按第 69 页只检验当事人关心这道题且确实满足条件答复要求的情形。

### 4255

推论　[`preferenceTransfer`](../../PhilosophyLean/RelativityBooks.lean#L3845)

若当事人关心这项比较，p 通过两项信念条件，且给定 p 后她肯定 A 比 B 好，那么直接作答她也肯定 A 比 B 好。

~~~text
∀(Q, W : 𝒰) (d : Dispositions(Q, W, Prop)) (p : W → Prop) (q : Q) . interested(d, q) ⟶ BeliefConditions(d, p) ⟶ supposing(d, p, q) ⟶ plain(d, q)
~~~

**范围**　只用到 RCQ 对答复的要求。书中还说明了概括能解释行动、例外另待解释这层意思。

## 关于选择的严重误判

[第八章第 196–200、216 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=225>)

> a seriously mistaken belief

第 216 页回到柯拉琳这类情形。p 也许不真可以成为不该这样做的根据。至于她竟作出了失当的选择，原因还可能是她严重误解了自己面对的是怎样的选择。两处解释各有所指。

### 4256

推论　[`groundsOfCriticism`](../../PhilosophyLean/RelativityBooks.lean#L3850)

给定风险异议成立且能推出信念不合理或另有严重错误，再给定严重错误会排除以该风险解释行为失当，则保留信念合理性就须有严重错误，而失当若确由风险解释则信念不合理。

~~~text
∀(rational, riskObjection, serious, becauseRisk : Prop) . (riskObjection ⟶ ¬rational ∨ serious) ⟶ (serious ⟶ ¬becauseRisk) ⟶ riskObjection ⟶ (rational ⟶ serious) ∧ (becauseRisk ⟶ ¬rational)
~~~

**范围**　「应受批评」和「为什么行为失当」分作两个命题。这里用的是两条关于行为归因的前提。

## 帕尔温的证据也会随关切而变

[第九章第 217–219 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=226>)

> Rahul is in this restaurant

帕尔温在餐馆里看见拉胡尔。日常情形下，韦瑟森把拉胡尔在场算进她的证据。玩红蓝游戏后，按原先那一份证据，答蓝真也会成为合理的选择，和他判定只有红真合理相冲突。第 217–218 页明说，本章要同时说明关切何时影响证据、何时影响知识。他早先解释丧失知识的办法在两次关切之间固定了证据，在餐馆例中恰好还得说明它会怎样变。背景 K 不变，p 是拉胡尔在场，新关切只涉及一项选择的期望值是否达到 x。第 218 页给的是知道 p 的必要条件。先把单凭 K 的估值和凭 K 连同 p 的估值取平均。按下一页的示例，蓝真原可估四十五美元，加入 p 后估五十，平均四十七点五，仍不及红真。韦瑟森指出，这还不足以说明为什么两边各给一半。

### 4257

例证　[`manyAverages`](../../PhilosophyLean/RelativityBooks.lean#L3866)

只要给四十五正权重，给五十任一非负权重，加权平均就低于五十。等权时两项之和也小于一百。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ a · 45 + b · 50 < (a + b) · 50 ∧ 45 + 50 < 2 · 50
~~~

**范围**　四十五和五十都是按第 219 页取的示例数。除去分母时用到总权重为正。这条必要条件还限定在只有一项证据的地位受争议并有一项新关切的场合。

## 表 9.1 中预测和取盒的配合

[第九章第 219–220 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=228>)

> Newcomb’s problem as a game

人选择取一盒还是取两盒，预测者因猜中而得益。韦瑟森借哈珀的改写说明，先给出双方所求，再看什么选择能使双方都没有理由单独改选。

### 4258

例证　[`newcombGame`](../../PhilosophyLean/RelativityBooks.lean#L3876)

固定预测，取两盒都比只取一盒多得 1。预测者要猜准，双方互为最佳回应的纯选择只剩取两盒并预言取两盒。

~~~text
∀(one, prediction : 𝔹) . boxes(false, prediction) = boxes(true, prediction) + 1 ∧ (mutualBest(boxes, predictionScore, one, prediction) ↔ one = false ∧ prediction = false)
~~~

**范围**　这是同时博弈的表内结论。预测和行动之间另有依赖关系时，须核对能否固定预测比较。

## 人依实际拥有的证据行动

[第九章第 220–221 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=229>)

> the evidence they actually have

彻底解释者给人归以心理状态，希望他实际所做的选择是合理的。人的目标是在实际拥有的证据下使期望效用最大。韦瑟森在这里特意用 de re，人的证据即使和他自己对证据的看法有出入，计算也依实际所得。第二种配合印成仍把 p 算作证据，人却单凭 K 行动。下页的表可用来核对这句话。

### 4259

校读　[`coordination`](../../PhilosophyLean/RelativityBooks.lean#L3884)

按表 9.2，拒赌使人的收益最大恰在 p 不算入证据时。拒赌与解释者的选择构成纳什均衡也恰在 p 不算入时。

~~~text
∀(e : 𝔹) . ((∀(other : 𝔹) . human(other, e) ≤ human(false, e)) ↔ e = false) ∧ (Nash(false, e) ↔ e = false)
~~~

**范围**　第 220 页第二项仍印作 p is part，按人只依 K 计算和表的右下格，疑漏一处否定。证明用表中的取值。

## 押中得一，押错失一百

[第九章第 221–222 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=230>)

> The Radical Interpreter game

只凭 K 时 p 的概率是十分之九。把 p 也算作证据，接受的收益便是一。只算 K，接受的期望收益是负九点一。拒绝的收益始终为零。解释者在所归证据能使实际选择合理时得一，其他格得零。以下以十分之一效用为单位记录人的收益。

### 4358

辅助引理　[`binaryCases`](../../PhilosophyLean/RelativityBooks.lean#L3890)

一种性质在布尔域全体成立，恰在两个输入上分别成立。

~~~text
∀(p : 𝔹 → Prop) . (∀(b : 𝔹) . p(b)) ↔ p(false) ∧ p(true)
~~~

**范围**　把单方改选展开成表中的两项。以下还用同一办法检查表 9.5。

### 4352

概念与条件　[`interpreter_equilibria`](../../PhilosophyLean/RelativityBooks.lean#L693)

人的接受与解释者的纳入两标记相同，恰为纯策略纳什均衡。

~~~text
∀(a, e : 𝔹) . Nash(a, e) ↔ a = e
~~~

**范围**　两种配合各自经得起单方改选，单凭均衡还选不出哪一种。

## 在已配合的结果之间作选择

[第九章第 221–222、226 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=231>)

> risk-optimal

第 222 页先看双方都配合时各自得到什么，再把同一方的一项选择在对手的两种应对下各得多少相加。代入表 9.2，接受并纳入给人较多收益，解释者两边同分。就两列合计，接受得负八点一，拒绝得零。

### 4260

推论　[`pareto_and_risk`](../../PhilosophyLean/RelativityBooks.lean#L708)

两处配合都是均衡。接受并纳入使人得益更多、解释者得益相同，却过不了总收益检验。拒绝并排除能通过。

~~~text
Nash(true, true) ∧ Nash(false, false) ∧ human(true, true) > human(false, false) ∧ interpreter(true, true) = interpreter(false, false) ∧ ¬RiskTest(true, true) ∧ RiskTest(false, false)
~~~

**范围**　两种判定分别比较已协调的结果与面对两种可能应对的总分。

### 4353

推论　[`decline_selected`](../../PhilosophyLean/RelativityBooks.lean#L701)

若要求双方互为最佳回应，还要求各自在对方两种选择下所得的合计不低于改选后的合计，只有拒赌且不纳入 p 这项配合满足。

~~~text
∀(a, e : 𝔹) . Nash(a, e) ∧ RiskTest(a, e) ↔ a = false ∧ e = false
~~~

**范围**　解释者两种合计相同。人的两种合计不同。由这个比较走到在信号不精确时应选哪一格，韦瑟森还用到后面的逐轮删除。

## 把表 9.3 的八个条件用于赌约

[第九章第 221–222、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=231>)

> eight characteristics

前四个不等式保证左上、右下都是严格均衡。第五个要求行方严格偏好左上，第六个允许列方无差异。第五个和紧接的说明中「neither player prefers Aa to Bb」方向有出入，下一句又说有一方严格偏好 Aa。按表中不等式计算，最后两项才涉及总和。

### 4262

推论　[`doubleBest`](../../PhilosophyLean/RelativityBooks.lean#L3901)

输额 L 大于 9，纳入时下注得 10，不纳入得 9−L，拒赌都为零。双方互为最佳回应恰好就是配合成功。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ (∀(a, e : 𝔹) . (∀(b : 𝔹) . betReturn(loss, b, e) ≤ betReturn(loss, a, e)) ∧ (∀(f : 𝔹) . interpreter(a, f) ≤ interpreter(a, e)) ↔ a = e)
~~~

**范围**　这个范围只保证两处严格协调，风险筛选还有另一条分界。

### 4263

校读　[`stagRange`](../../PhilosophyLean/RelativityBooks.lean#L3939)

把表 9.3 下的八项大小关系代入表 9.2 的变式，它们同时成立恰在 L 大于 19 时。

~~~text
∀(loss : ℤ) . stag(betReturn(loss), interpreter) ↔ 19 < loss
~~~

**范围**　第 222 页第 5 项规定行方严格偏好左上，紧跟的文字却说无人偏好左上。数式和随后一句支持前一种读法。

### 4264

概念与条件　[`evidenceBoundary`](../../PhilosophyLean/RelativityBooks.lean#L3907)

输额 L 大于九时，双方互为最佳回应而各自合计不低于改选，恰在接受并纳入且 L 不超过十九，或拒绝并排除且 L 不低于十九。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ (∀(a, e : 𝔹) . screened(loss, a, e) ↔ a = true ∧ e = true ∧ loss ≤ 19 ∨ a = false ∧ e = false ∧ 19 ≤ loss)
~~~

**范围**　等于十九时两种都满足。第 222 页第七项用严格大于，行方两项合计相等时不满足它。

## 第 226 页回指的平均式

[第九章第 218–219、221–222、226 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=235>)

> the equation used there holds

第 218 页给出知道 p 的必要条件，平均估值不低于门槛。第 226 页写的是该式成立恰在解释者应把 p 排除时。回到表 9.2，退出的收益为零，代入后可以逐项核对不等式的方向及等号。

### 4270

校读　[`midpointAndScreen`](../../PhilosophyLean/RelativityBooks.lean#L3922)

输额大于九时，接受并纳入满足两项筛选条件恰在两种下注估值之和非负，拒绝并排除满足条件恰在总和非正。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ (screened(loss, true, true) ↔ 0 ≤ betReturn(loss, true, true) + betReturn(loss, true, false)) ∧ (screened(loss, false, false) ↔ betReturn(loss, true, true) + betReturn(loss, true, false) ≤ 0)
~~~

**范围**　此处筛选指均衡和双方合计都不低于改选。第 226 页把第 218 页的式子同排除相连。计算所得的方向和这个回指有出入，还要留意前页谈知识的必要条件，本页谈证据。

## 由表 9.2 回到餐馆

[第九章第 217–222、226 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=235>)

> Applied to the case of Parveen and Rahul

韦瑟森把赌约中的结果用到餐馆，认为解释者应当排除拉胡尔在场。把餐馆的四十五、五十代回去时，红真两列都得五十，算入 p 后蓝真也达到五十。我们的计算按第 220 页的目标，凡实际选择达到所归证据下的最大值，就给解释者一分。

### 4271

校读　[`weakInsteadOfStrict`](../../PhilosophyLean/RelativityBooks.lean#L5714)

蓝真在两列都不高于红真。未计入 p 时较低，计入时相等。因此第 222 页的严格配合条件不全满足，解释者看到红真，给哪种证据都得一。

~~~text
(∀(e : 𝔹) . value(true, e) ≤ value(false, e)) ∧ value(true, false) < value(false, false) ∧ value(true, true) = value(false, true) ∧ ¬stag(value, credit) ∧ credit(false, true) = 1 ∧ credit(false, false) = 1
~~~

**范围**　这里用表 9.3 下的第一项。蓝真所能达到的是与红真同分。

### 4272

概念与条件　[`redDoesNotSettle`](../../PhilosophyLean/RelativityBooks.lean#L5721)

双方互为最佳回应，恰当且仅当选红真或纳入 p。四格中只有选蓝真且排除 p 不行。

~~~text
∀(blue, e : 𝔹) . (∀(i : 𝔹) . value(i, e) ≤ value(blue, e)) ∧ (∀(j : 𝔹) . credit(blue, j) ≤ credit(blue, e)) ↔ blue = false ∨ e = true
~~~

**范围**　由红真这次实际选择本身，不能反推出解释者会排除 p。

### 4273

推论　[`licenseNeeded`](../../PhilosophyLean/RelativityBooks.lean#L5728)

若一切获准选择只能是红真，且纳入 p 就许可该列中每个最优选项，则 p 不能纳入。

~~~text
∀(permitted : 𝔹 → Prop) (included : Prop) . (∀(i : 𝔹) . permitted(i) ⟶ i = false) ⟶ (included ⟶ (∀(i : 𝔹) . (∀(j : 𝔹) . value(j, true) ≤ value(i, true)) ⟶ permitted(i))) ⟶ ¬included
~~~

**范围**　关键是纳入会许可并列的蓝真。这里回用第二章的唯一许可判断，尚未从失去证据地位推出失知。

## 表 9.4 的鹿、兔和表 9.5 的参数

[第九章第 222–224 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=232>)

> a very particular instance of Stag Hunt

第 223 页所引卢梭写取鹿须各守岗位，兔子一来，追去的猎人就顾不上同伴。表 9.4 把共同取鹿的收益写成四，单独取鹿为零，取兔得三。第 224 页表 9.5 把三换成 x。该页末段有一句说 x 小于四时 Bb 是帕累托最优。按上面的表，当两人都可得四时，每人都宁取四而舍 x。

### 4266

校读　[`stagTable`](../../PhilosophyLean/RelativityBooks.lean#L3952)

任取整数 d 和 x，取兔得 x，独自猎鹿得零，共同猎鹿各得 4d。此表满足表 9.3 的八项条件，恰在 2d＜x＜4d 时。

~~~text
∀(d, x : ℤ) . stag(row(d, x), λ(a, b : 𝔹) . row(d, x, b, a)) ↔ 2 · d < x ∧ x < 4 · d
~~~

**范围**　满足该式就有 d 为正，除以 d 得到取兔收益 x/d。这里双方都更偏好 Aa，按两行两列分别相加的条件却是 Bb 占优。

## 误差为零时的选择

[第九章第 223–225 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=234>)

> The limit case

韦瑟森第 225 页明说自己改了 2018 年的看法。即使任何正误差下的推论都适用，他也不再接受由此直接推到两方都精确知道收益的博弈。在实际举的证据例里，行动者可能不知道自己确切有哪些证据，因而还要考察一方的信号精确、另一方的信号有误差的情形。

### 4267

推论　[`preciseSignals`](../../PhilosophyLean/RelativityBooks.lean#L3957)

兔收益用 x/d 表示，0\<x\<4d。在精确信息的表中，纯策略组合是均衡当且仅当双方选择相同。共同猎鹿时行方的收益严格高于共同取兔时。

~~~text
∀(d, x : ℤ) . 0 < x ⟶ x < 4 · d ⟶ (∀(a, b : 𝔹) . (completeGame(d, x, a, b) ↔ a = b) ∧ row(d, x, false, false) < row(d, x, true, true))
~~~

**范围**　即使每个正误差情形都有特定选择，也没有靠这项计算删去零误差时的另一个均衡。

## 证据未定对接注期望的影响

[第九章第 220–221、225 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=234>)

> those payoffs are expected values

韦瑟森从人不能确知自己有哪些证据说到人不能确知收益，因为收益是期望值。表 9.2 说明这一步如何落实。接受的期望值会随 p 的归属而改变，拒绝的收益却固定为零。

### 4268

推论　[`imperfectInformation`](../../PhilosophyLean/RelativityBooks.lean#L3965)

若仍有两种可能情况且待估的值不同，就没有一个答案在所有可能情形都恰好报准。

~~~text
∀(W, V : 𝒰) (live : W → Prop) (price : W → V) (u, v : W) . live(u) ⟶ live(v) ⟶ price(u) ≠ price(v) ⟶ ¬(∃(answer : V) . ∀(w : W) . live(w) ⟶ answer = price(w))
~~~

**范围**　应用于人的证据反思有限时，要确认未分清的证据归属确会改变所问期望值。

### 4269

例证　[`theUnsettledBetValue`](../../PhilosophyLean/RelativityBooks.lean#L3974)

当 p 是否计入证据两种情形都保留时，不能用一个数同时报准接受赌约的期望值。拒绝在两列都得零。接受在计入与不计入时各得十和负九十一，以十分之一效用计。

~~~text
(¬(∃(value : ℤ) . ∀(e : 𝔹) . value = human(true, e))) ∧ (∀(e : 𝔹) . human(false, e) = 0) ∧ human(true, true) = 10 ∧ human(true, false) = −91
~~~

**范围**　这里核实第 225 页所需的依赖关系。由两种可能的估值给不出误差的具体分布。

## 把人的收益和解释者的收益分别配回表中

[第九章第 221、224–226 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=234>)

> in the game between Human and The Radical Interpreter

第 225–226 页从猎鹿博弈回到赌约。先按表 9.2 计算收益无差异时，人与解释者分别给对方的选择多大的概率。人的分界随输额变动。解释者只要配合成功就得一，分界一直是二分之一。在表 9.5 中两人却共用一个分界。这个差异影响后文怎样把计算用于解释者。

### 4265

概念与条件　[`sameCutoff`](../../PhilosophyLean/RelativityBooks.lean#L5375)

按表 9.2 分别令两方期望收益相等，手算得 L 大于 9 时，人的无差异点是纳入概率 (L−9)/(L+1)，解释者的是二分之一。若用表 9.5 同一个 x/(4d) 同时配准二者，恰须 L 等于 19。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ((∃(x, d : ℤ) . 0 < d ∧ (4 · d) · (loss − 9) = x · (loss + 1) ∧ 4 · d = x · 2) ↔ loss = 19)
~~~

**范围**　式中直接检验两条无差异方程是否有共同的解。表 9.2 的原输额 100 不满足此式。将对称表的删除论证用于原表还要说明两边各自的界限。

## 收到信号后对取兔收益的估计

[第九章第 224、227 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> the posterior distribution of x

表 9.5 先在 \[−1,5\] 上均匀抽取 x。给定 x，行方、列方各在 \[x−¼,x＋¼\] 上独立均匀抽取信号。收到 s 后，只有可能发出这个信号的 x 还留在先验范围内，各处密度相同。下文用正整数 k 表示四分之一，把原单位放大 d＝4k 倍，用整数核算端点和面积。

### 4366

概念与条件　[`posteriorSlice`](../../PhilosophyLean/RelativityBooks.lean#L4887)

x 落在端点 max(−4k,s−k)、min(20k,s+k) 之间，等价于它在先验范围内且它能发出信号 s。

~~~text
∀(k, s, x : ℤ) . left(k, s) ≤ x ∧ x ≤ right(k, s) ↔ (−4 · k ≤ x ∧ x ≤ 20 · k) ∧ x − k ≤ s ∧ s ≤ x + k
~~~

**范围**　这一步给相容范围。要在这个范围上取均匀后验，还用到了先验和误差的密度均匀。

### 4275

推论　[`interiorMean`](../../PhilosophyLean/RelativityBooks.lean#L4895)

当 −3k≤s≤19k，截面宽为 2k，右端平方减左端平方等于两倍 s 乘宽度。

~~~text
∀(k, s : ℤ) . −3 · k ≤ s ∧ s ≤ 19 · k ⟶ right(k, s) − left(k, s) = 2 · k ∧ right(k, s) · right(k, s) − left(k, s) · left(k, s) = (s + s) · (right(k, s) − left(k, s))
~~~

**范围**　对均匀截面按长度归一化才得条件均值 s。读作均值要求截面有正长度。

## 先验区间对可能收益范围的截断

[第九章第 224、227、230 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=239>)

> Unless the signal is very close to 5

给定信号 s 时，相容的 x 区间有多宽，决定了这个信号的密度。在先验两端附近，后验均值会偏离 s。第 230 页注 4、5 各说一方在上端如何选择。用信号 5 就可直接查表。

### 4276

推论　[`signalDensity`](../../PhilosophyLean/RelativityBooks.lean#L5283)

取正整数 k 和整数信号 s。截面宽在 \[−5k,−3k\] 是 s+5k，在 \[−3k,19k\] 是 2k，在 \[19k,21k\] 是 21k−s。任将 s 换成 16k−s，左右端点都反射到各自另一端关于 8k 的对称点。两块三角形与中间矩形的面积加倍合计 2(2k)² + 2(22k)(2k)，等于 2(24k)(2k)。

~~~text
∀(k, s : ℤ) . 0 < k ⟶ (−5 · k ≤ s ⟶ s ≤ −3 · k ⟶ right(k, s) − left(k, s) = s + 5 · k) ∧ (−3 · k ≤ s ⟶ s ≤ 19 · k ⟶ right(k, s) − left(k, s) = 2 · k) ∧ (19 · k ≤ s ⟶ s ≤ 21 · k ⟶ right(k, s) − left(k, s) = 21 · k − s) ∧ left(k, 16 · k − s) = 16 · k − right(k, s) ∧ right(k, 16 · k − s) = 16 · k − left(k, s) ∧ 2 · ((2 · k) · (2 · k)) + 2 · ((22 · k) · (2 · k)) = 2 · ((24 · k) · (2 · k))
~~~

**范围**　按原单位还原并归一化，中央信号密度为六分之一。两端的三角形区域不能直接沿用中央的条件均值。

### 4367

例证　[`truncatedEdge`](../../PhilosophyLean/RelativityBooks.lean#L4905)

取 k=4、s=80，即信号为 5，x 只在 76 到 80 之间。中点小于信号，最低也高于 64，即实际收益 4。

~~~text
left(4, 80) = 76 ∧ right(4, 80) = 80 ∧ left(4, 80) + right(4, 80) < 2 · 80 ∧ 4 · 16 < left(4, 80)
~~~

**范围**　第 230 页注 4 提到选 a，但此时精确方的 x 高过 4，依表应选 b。注 5 的行方也应取 B。

## 在收到信号前比较两条策略

[第九章第 224、227 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> Before getting the signal

书中先约定行动者选一条从信号到行动的规则。切换点以上选 B，以下选 A，恰好相等的情形暂置。第 224 页曾把大于二时的选择写成 A，第 227 页又把 A 的收益写成保证得四。按表 9.5，对方取兔时 A 得零，两人都猎鹿才各得四，B 则总得 x。先排除无论对方怎样选都该取兔或都该猎鹿的区间里的错误选择。

### 4274

推论　[`initialBounds`](../../PhilosophyLean/RelativityBooks.lean#L3995)

误差至多 k，若 s 大于 17k 则 x 大于 16k，若 s 小于 −k 则 x 小于零。

~~~text
∀(k, x, s : ℤ) . s − k ≤ x ∧ x ≤ s + k ⟶ (17 · k < s ⟶ 16 · k < x) ∧ (s < −k ⟶ x < 0)
~~~

**范围**　还原为 4.25 和负 0.25 两端。前一范围内猎鹿最多得 4，后一范围取兔连零也达不到。

### 4277

推论　[`startDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5297)

取 k\>0、b\>17k，令 c 为 b 和 19k 中较小者，则 17k\<c≤b，c≤19k，且 (c−17k)(c−15k)\>0。任给 s 和 x，若 s\>17k 且 x 不小于左端点，便有 x\>16k 和 16k−x\<0。若 s\<−k 且 x 不大于右端点，便有 x\<0。

~~~text
∀(k, b : ℤ) . 0 < k ⟶ 17 · k < b ⟶ ([c : ℤ ≔ min(b, 19 · k)] 17 · k < c ∧ c ≤ b ∧ c ≤ 19 · k ∧ 0 < (c − 17 · k) · (c − 15 · k) ∧ (∀(s, x : ℤ) . 17 · k < s ⟶ left(k, s) ≤ x ⟶ 16 · k < x ∧ 16 · k − x < 0) ∧ (∀(s, x : ℤ) . s < −k ⟶ x ≤ right(k, s) ⟶ x < 0))
~~~

**范围**　乘积对应把 s−16k 在这段积分后加倍。高端原动作至多得 4，书页 227 说保证得 4 过强。

## 给定行方信号，列方有多大机会猎鹿

[第九章第 224、227–228 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=237>)

> all the symmetries

列方在信号低于自己的切换点时猎鹿。切换点升高，满足条件的区间随之扩大。第 227 页有一句把变化方向说反了，接着取上界 y 来求 A 收益的上界，用的仍是扩大这一方向。给定行方的信号，先看 x 的后验区间，再看每个 x 下列方信号的区间。两段等长，逐条量出列方猎鹿的部分，就得到第 228 页所用的概率。

### 4279

概念与条件　[`squareSection`](../../PhilosophyLean/RelativityBooks.lean#L4913)

各数取整数。令 z=y−s，x=s−k+t，对方信号 x−k+u 低于 y 当且仅当 u \< 2k+z−t。若 0 ≤ z ≤ 2k 且 0 ≤ t ≤ 2k，则截线长在 t ≤ z 时为 2k，在 t \> z 时为 2k+z−t。

~~~text
∀(k, s, y, t, u : ℤ) . ((((s − k) + t) − k) + u < y ↔ u < (2 · k + (y − s)) − t) ∧ (0 ≤ y − s ⟶ y − s ≤ 2 · k ⟶ 0 ≤ t ⟶ t ≤ 2 · k ⟶ slice(2 · k, y − s, t) = (if t ≤ y − s then 2 · k else (2 · k + (y − s)) − t))
~~~

**范围**　两项平移后的坐标各在 0 至 2k 间。以面积计概率依赖均匀后验和给定 x 的条件独立。

### 4280

推论　[`sectionIntegral`](../../PhilosophyLean/RelativityBooks.lean#L4929)

对边长 w 的方形，0≤z≤w 时有利面积可拆成宽 z 的矩形和余下梯形。换成负 z 后只余直角三角形，两面积之和等于整方形。

~~~text
∀(w, z : ℤ) . 0 < w ⟶ 0 ≤ z ⟶ z ≤ w ⟶ squareMass(w, z) = z · (slice(w, z, 0) + slice(w, z, z)) + (w − z) · (slice(w, z, z) + slice(w, z, w)) ∧ squareMass(w, −z) = (w − z) · (slice(w, −z, 0) + slice(w, −z, w − z)) ∧ squareMass(w, z) + squareMass(w, −z) = 2 · (w · w)
~~~

**范围**　程序存两倍面积，故和为 2w²。截线端点的严格不等号不影响长度。

### 4368

辅助引理　[`supportEnds`](../../PhilosophyLean/RelativityBooks.lean#L4954)

偏移达到 w，任一截线都长 w，两倍面积为 2w²。偏移不高于负 w，各截线长和面积都为零。

~~~text
∀(w, z, t : ℤ) . 0 ≤ t ∧ t ≤ w ⟶ (w ≤ z ⟶ slice(w, z, t) = w ∧ squareMass(w, z) = 2 · (w · w)) ∧ (z ≤ −w ⟶ slice(w, z, t) = 0 ∧ squareMass(w, z) = 0)
~~~

**范围**　此处 w=2k，换算后偏离半个单位便到边界。

### 4278

辅助引理　[`twoTriangles`](../../PhilosophyLean/RelativityBooks.lean#L4000)

从整方形减去角上的三角形，收益分子 4d²−2(d−2z)² 可写成 2d²+8zd−8z²。

~~~text
∀(d, z : ℤ) . 4 · (d · d) − 2 · ((d − 2 · z) · (d − 2 · z)) = (2 · (d · d) + 8 · (z · d)) − 8 · (z · z)
~~~

**范围**　在 0≤z≤d/2 才用这项面积解释。取 d 正，除以 d² 再除以 4 得配合概率。

### 4281

概念与条件　[`fromSquare`](../../PhilosophyLean/RelativityBooks.lean#L5004)

双噪声模型中，取整数 k\>0，任给整数偏移 z。式 plusA(true,k,z) 等于边长 2k 的方形中两倍有利面积与整个方形面积的差乘以 8。

~~~text
∀(k, z : ℤ) . 0 < k ⟶ plusA(true, k, z) = 8 · (squareMass(2 · k, z) − (2 · k) · (2 · k))
~~~

**范围**　在奖金模型中以 d=4k，plusA 对应猎鹿收益减去 2 后再乘 d²。这一项计算两段 rise 的差。面积公式也包括越过边界后的常值。

## 表 9.6 的十轮上界

[第九章第 227–229 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=238>)

> Upper Bound on Threshold

设列方的切换点至多为 y。行方信号为 s，且 z＝y−s 在零和二分之一之间时，行方选 A 最多得 2＋8z−8z²，选 B 的期望为 s。令两项相等，解得下一轮的上界。第 228 页在等式之后连用两次 ≥，第 229 页逐轮代入用的都是 ≤。两项的方向关系到下一轮还能保留哪些策略。

### 4282

概念与条件　[`atIndifference`](../../PhilosophyLean/RelativityBooks.lean#L4019)

当 h=t+z，等式 td=8zd−8z² 恰等价于 hd=9zd−8z²。

~~~text
∀(d, h, t, z : ℤ) . h = t + z ⟶ (t · d = excess(d, z) ↔ h · d = previous(d, z))
~~~

**范围**　前式使取兔与猎鹿同值，后式用旧界定位间距。趋近 2 的是切换点界限，实际收到的信号仍随机。

### 4359

辅助引理　[`triangleOrder`](../../PhilosophyLean/RelativityBooks.lean#L4011)

间距由 z 增至 t，若 0≤z\<t≤d/2，两条多项式 9zd−8z² 与 8zd−8z² 都严格上升。

~~~text
∀(d, z, t : ℤ) . 0 ≤ z ⟶ z < t ⟶ 2 · t ≤ d ⟶ previous(d, z) < previous(d, t) ∧ excess(d, z) < excess(d, t)
~~~

**范围**　在允许的间距内可据此夹逼根。超出半宽就不能再这样定位。

### 4283

校读　[`tenRounds`](../../PhilosophyLean/RelativityBooks.lean#L4040)

用一千万倍的整数区间逐轮夹住间距与新界。首两轮精确为 4.250、3.875，随后得到 3.599、3.378、3.195、3.041、2.910、2.798、2.701、2.617。

~~~text
4 · 22500000 = (9 : ℤ) · 10000000 ∧ certifiedRows(22500000, 22500000, ⟨3750000, ⟨3750000, ⟨18750000, ⟨18750000, 3875⟩⟩⟩⟩ ∷ ⟨2760889, ⟨2760891, ⟨15989105, ⟨15989113, 3599⟩⟩⟩⟩ ∷ ⟨2211168, ⟨2211171, ⟨13777932, ⟨13777947, 3378⟩⟩⟩⟩ ∷ ⟨1827868, ⟨1827871, ⟨11950062, ⟨11950079, 3195⟩⟩⟩⟩ ∷ ⟨1538063, ⟨1538067, ⟨10411993, ⟨10412016, 3041⟩⟩⟩⟩ ∷ ⟨1309257, ⟨1309261, ⟨9102732, ⟨9102757, 2910⟩⟩⟩⟩ ∷ ⟨1123643, ⟨1123648, ⟨7979085, ⟨7979117, 2798⟩⟩⟩⟩ ∷ ⟨970242, ⟨970247, ⟨7008840, ⟨7008873, 2701⟩⟩⟩⟩ ∷ ⟨841740, ⟨841745, ⟨6167099, ⟨6167133, 2617⟩⟩⟩⟩ ∷ []) = true
~~~

**范围**　核验的是每行界限和舍入区间。表列保留三位小数，书页 228 所称三位有效数字不合表格。

## 列方看见确切收益，行方仍收到带误差的信号

[第九章第 230–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=239>)

> Making One Signal Precise

第 230 页起列方知道 x。若 x 大于四，直接取兔。行方只知道列方的切换点不超过 y 时，在后验区间未受截短处，只要行方信号达到 y，列方猎鹿的概率就至多一半。等于一半的情形也要保留。反过来，列方已知 x，可以在行方信号的整个区间内计算行方猎鹿的概率。

### 4369

概念与条件　[`uniformCdf`](../../PhilosophyLean/RelativityBooks.lean#L4976)

取 k\>0。偏移 z 不超过 −k 时，下段长度为零。在 −k≤z≤k 时长度为 k+z，z≥k 时为 2k。任意相反偏移处的两段长度相加都等于 2k。

~~~text
∀(k, z : ℤ) . 0 < k ⟶ (z ≤ −k ⟶ lengthBelow(k, z) = 0) ∧ (−k ≤ z ⟶ z ≤ k ⟶ lengthBelow(k, z) = k + z) ∧ (k ≤ z ⟶ lengthBelow(k, z) = 2 · k) ∧ lengthBelow(k, z) + lengthBelow(k, −z) = 2 · k
~~~

**范围**　若换由行方推列方的精确信号，要求行方的后验区间没有被先验边缘截短。

## 第 231 页线性项的系数

[第九章第 227、230–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>)

> the probability that Row plays A

令行方切换点为 y，z＝y−x 在零与四分之一之间。行方会猎鹿的区间从 x−¼ 到 y，长 ¼＋z，占总长 ½ 的 ½＋2z。书中括注写了高于 y，印出的概率又是 (1＋2z)/2。两处都影响收益。这里沿用第 227 页的选择规则，并列保留书中原式和依区间长度所得的式子。

### 4284

校读　[`uniformLength`](../../PhilosophyLean/RelativityBooks.lean#L4057)

任给整数 k、z，4(k＋z) 乘 4k 等于 (2·4k＋8z) 乘 2k。

~~~text
∀(k, z : ℤ) . (4 · (k + z)) · (4 · k) = (2 · (4 · k) + 8 · z) · (2 · k)
~~~

**范围**　用在书页 231 的算例时，另取 k＞0、d＝4k、0≤z≤k。在相应的均匀区间中，配合概率是 (k＋z)/(2k)。交叉相乘的恒等式使四倍概率等于 2＋8z/d，书中把实际距离的一次项系数写成 4。

### 4370

概念与条件　[`fromLine`](../../PhilosophyLean/RelativityBooks.lean#L5035)

单噪声模型中，取整数 k\>0、d=4k。任给整数偏移 z，以切换点以下的长度减去半宽 k，再乘 8d，所得恰是 plusA(false,k,z)。

~~~text
∀(k, z : ℤ) . 0 < k ⟶ plusA(false, k, z) = 8 · ((lengthBelow(k, z) − k) · (4 · k))
~~~

**范围**　按整段长度 2k 归一化以后，可把 plusA 读作猎鹿收益减去 2 后再乘 d²。端点以外也适用截短后的长度。

### 4286

校读　[`threeReadings`](../../PhilosophyLean/RelativityBooks.lean#L4987)

取 x=22/8、y=23/8。高于 y 的概率为四分之一，印出的式子给八分之五，低于 y 的概率为四分之三。相应的猎鹿收益 1 和 2.5 都小于取兔收益 x，第三种收益 3 大于 x。此时还有 5x\>2+4y 和 9x\<2+8y。

~~~text
[low : ℤ ≔ lengthBelow(2, 23 − 22)] [high : ℤ ≔ 4 − low] [printed : ℤ ≔ 5] 2 · high = 2 ∧ 2 · low = 6 ∧ 4 · (2 · high) < 22 ∧ 4 · printed < 22 ∧ 22 < 4 · (2 · low) ∧ 5 · 22 > 2 · 8 + 4 · 23 ∧ 9 · 22 < 2 · 8 + 8 · 23
~~~

**范围**　只有依行方实际策略取低于 y 的长度才能超过取兔的 2.75。只改概率的比较方向仍要核对系数。

### 4285

反例　[`printedSlopeFails`](../../PhilosophyLean/RelativityBooks.lean#L4069)

同一组数满足间距严格介于零和四分之一。按印式得 20/8，按区间得 24/8，取兔的 22/8 在二者之间。

~~~text
[d : ℤ ≔ 8] [x : ℤ ≔ 22] [y : ℤ ≔ 23] 0 < y − x ∧ 4 · (y − x) < d ∧ 2 · d + 4 · (y − x) < x ∧ x < 2 · d + 8 · (y − x) ∧ 2 · d + 4 · y < 5 · x ∧ 9 · x < 2 · d + 8 · y
~~~

**范围**　两个公式的误差足以逆转严格偏好，连带改变应当删去的切换点。

### 4287

校读　[`preciseColumn`](../../PhilosophyLean/RelativityBooks.lean#L4063)

比较 x 与 2d+8(y−x)，无论哪边严格较大，等价于同方向比较 9x 与 2d+8y。

~~~text
∀(d, x, y : ℤ) . (x < 2 · d + 8 · (y − x) ↔ 9 · x < 2 · d + 8 · y) ∧ (2 · d + 8 · (y − x) < x ↔ 2 · d + 8 · y < 9 · x)
~~~

**范围**　还原实际单位，内段新上界为 (2+8y)/9。较印本 (2+4y)/5 收缩得慢，两者的不动点同为 2。

## 一次剔除后剩下的范围

[第九章第 228、230–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=237>)

> Repeating this reasoning

这里给第 228、231 页的两次推导补一个都适用的估计。在相对二的坐标上，固定对方的切换点上界 h，令自己的信号偏移为 t。两方都收到带误差信号时，略去猎鹿收益里的负二次项，所得的直线仍给出上界。一方精确时，区间内部恰好得到这条线。超过相应范围后，猎鹿至多得四。

### 4371

辅助引理　[`reflection`](../../PhilosophyLean/RelativityBooks.lean#L5043)

两种模型中偏移反号，猎鹿的有符号超额收益也恰好反号。

~~~text
∀(two : 𝔹) (k, z : ℤ) . plusA(two, k, −z) = −plusA(two, k, z)
~~~

**范围**　中点两侧的正部相减定义了这个量，前面的面积和长度互补式说明它的解释。

### 4380

辅助引理　[`saturation`](../../PhilosophyLean/RelativityBooks.lean#L5272)

设 k\>0、d=4k。单噪声下偏移 z≥k，或双噪声下偏移 z≥2k 时，超额收益的正部都是 2d²。

~~~text
∀(two : 𝔹) (k, z : ℤ) . 0 < k ⟶ radius(two, k) ≤ z ⟶ rise(two, k, z) = 2 · ((4 · k) · (4 · k))
~~~

**范围**　这对应猎鹿已稳得 4。继续增加对方的切换点不会再提高收益。

### 4372

概念与条件　[`upperFormula`](../../PhilosophyLean/RelativityBooks.lean#L5049)

在单、双噪声两种算法中，任给正的 k 和整数偏移 z，截出的正半边超额收益 rise 恰等于在分母 4k、偏移 z 处算出的分段上界 cap。

~~~text
∀(two : 𝔹) (k, z : ℤ) . 0 < k ⟶ rise(two, k, z) = cap(two, 4 · k, z)
~~~

**范围**　负偏移在这个上界内一律取零，真正的有符号超额却可能小于零。

### 4360

推论　[`capLinear`](../../PhilosophyLean/RelativityBooks.lean#L4085)

分母 d 和偏移 z 都为正时，单、双噪声两种模型的分段上界都不超过 8zd。

~~~text
∀(two : 𝔹) (d, z : ℤ) . 0 < d ⟶ 0 < z ⟶ cap(two, d, z) ≤ 8 · (z · d)
~~~

**范围**　双噪声内段要减去 8z²，达到上限以后线性界仍向上增长。

### 4288

推论　[`oneDeletion`](../../PhilosophyLean/RelativityBooks.lean#L4101)

在单、双噪声两种模型中，设分母 d 为正，对方切换点的上界偏移 h 非负。若本方信号 t 对应的取兔超额 td 不高于偏移 h−t 处的猎鹿上界，则 9t≤8h。

~~~text
∀(two : 𝔹) (d, h, t : ℤ) . 0 < d ⟶ 0 ≤ h ⟶ t · d ≤ cap(two, d, h − t) ⟶ 9 · t ≤ 8 · h
~~~

**范围**　这是仍能保留猎鹿选项的必要条件。双噪声下用直线替代二次式会放宽约束。

### 4289

推论　[`pointwiseDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5072)

单、双噪声均取整数 k、h、y、t，设 k\>0、h≥0、y≤h、9t\>8h。取兔的超额 t·(4k) 严格大于猎鹿的超额 plusA(two,k,y−t)。将 y 和 t 同时反号，取兔的超额 (−t)·(4k) 就严格小于猎鹿的超额 plusA(two,k,−y−(−t))。

~~~text
∀(two : 𝔹) (k, h, y, t : ℤ) . 0 < k ⟶ 0 ≤ h ⟶ y ≤ h ⟶ 8 · h < 9 · t ⟶ plusA(two, k, y − t) < t · (4 · k) ∧ −t · (4 · k) < plusA(two, k, −y − −t)
~~~

**范围**　按收益解读限于信号区间未被先验边界截短的情形。证明比较各个信号上的得失，下一步才把信号出现的机会计入策略收益。

## 整条策略的期望收益

[第九章第 227–228、230–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> the return to the strategy pair

行动者选策略时尚未收到信号。书中以两条策略给出的期望值作收益。下面把区间内逐点比较的结果加总。设对手切换点为 y，在信号 t 处取 z＝y−t，先积猎鹿收益高于二的部分。单方误差时用直线，两方误差时用抛物线，两者超过各自范围后都接上常值。为避免分数，原函数按三倍计。Lean 核验相接的各段和端点代数，均匀分布与积分的解释写在这里。

### 4373

辅助引理　[`cubicIdentity`](../../PhilosophyLean/RelativityBooks.lean#L5118)

一段的系数乘端点差，等于 12dv² 在两端的差。双噪声时还要减去 8v³ 在两端的差。

~~~text
∀(two : 𝔹) (d, u, v : ℤ) . curve(two, d, u, v) · (v − u) = (12 · ((v · v) · d) − (if two = true then 8 · ((v · v) · v) else 0)) − (12 · ((u · u) · d) − (if two = true then 8 · ((u · u) · u) else 0))
~~~

**范围**　v 在这里表示积分端点变量。三次项来自双噪声配合概率里的二次项。

### 4379

辅助引理　[`quadraticMean`](../../PhilosophyLean/RelativityBooks.lean#L5256)

在未饱和的非负区间，若中点能用当前整数单位表示，两端和中点的正部收益按 1、4、1 加权相加，等于该段系数的两倍。

~~~text
∀(two : 𝔹) (k, a, m, b : ℤ) . 0 ≤ a ⟶ 2 · m = a + b ⟶ a ≤ b ⟶ b ≤ radius(two, k) ⟶ 2 · curve(two, 4 · k, a, b) = (rise(two, k, a) + 4 · rise(two, k, m)) + rise(two, k, b)
~~~

**范围**　辛普森公式在这段至多二次的曲线上给精确值。若区间跨越饱和点须先分开。

### 4290

概念与条件　[`integralBands`](../../PhilosophyLean/RelativityBooks.lean#L5127)

两端原函数值之差，等于区间在变化段中的有向长度乘该段系数，另加超过饱和点的有向长度乘 6d²。

~~~text
∀(two : 𝔹) (k, a, b : ℤ) . primitive(two, k, b) − primitive(two, k, a) = curve(two, 4 · k, clip(two, k, a), clip(two, k, b)) · (clip(two, k, b) − clip(two, k, a)) + (6 · ((4 · k) · (4 · k))) · (tail(two, k, b) − tail(two, k, a))
~~~

**范围**　这是正半边的积分。负偏移的贡献在计算完整收益差时由反射补入。

### 4374

辅助引理　[`curveBounds`](../../PhilosophyLean/RelativityBooks.lean#L5136)

若 0≤u≤v≤d，变化段的系数介于零与 24vd 之间。

~~~text
∀(two : 𝔹) (d, u, v : ℤ) . 0 ≤ u ⟶ u ≤ v ⟶ v ≤ d ⟶ 0 ≤ curve(two, d, u, v) ∧ curve(two, d, u, v) ≤ 24 · (v · d)
~~~

**范围**　允许区间比实际变化段大，便于统一界定两种模型。

### 4375

推论　[`integralBounds`](../../PhilosophyLean/RelativityBooks.lean#L5150)

在单、双噪声两种模型中令 k\>0、d=4k。若 a≤b，q 非负且至少为 24b，正部原函数从 a 到 b 的增量就非负，且不超过 qd(b−a)。

~~~text
∀(two : 𝔹) (k, a, b, q : ℤ) . 0 < k ⟶ a ≤ b ⟶ 0 ≤ q ⟶ 24 · b ≤ q ⟶ 0 ≤ primitive(two, k, b) − primitive(two, k, a) ∧ primitive(two, k, b) − primitive(two, k, a) ≤ (q · (4 · k)) · (b − a)
~~~

**范围**　这个界已把饱和段算入。q 用来控制整段，未要求逐点恰取上确界。

## 调低切换点有多少事前收益

[第九章第 227–228、230–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> expected return can be computed

由 b 调至 a，只有中间那段信号改变取法。猎鹿低于二的那部分用反射补入，取兔则直接积一次式。若整段的信号密度都是六分之一，用 36d³ 去除下列增益分子，就得到两条策略的期望差。这个分母包括坐标换算、原函数所用的倍数和密度。

### 4376

辅助引理　[`splitGain`](../../PhilosophyLean/RelativityBooks.lean#L5195)

固定对手，连续两次调整的收益差相加等于直接调整。反向调整使增益反号，不调整为零，把双方偏移一同反号则增益不变。

~~~text
∀(two : 𝔹) (k, y, a, b, c : ℤ) . gain(two, k, y, a, b) + gain(two, k, y, b, c) = gain(two, k, y, a, c) ∧ gain(two, k, y, b, a) = −gain(two, k, y, a, b) ∧ gain(two, k, y, a, a) = 0 ∧ gain(two, k, −y, −a, −b) = gain(two, k, y, a, b)
~~~

**范围**　这些是有向差的等式。要作为期望差使用，还须在相应密度适用的范围内。

### 4377

辅助引理　[`squareGain`](../../PhilosophyLean/RelativityBooks.lean#L5205)

从 b²−a² 减去 2a(b−a) 得 (b−a)²，整体乘 3d 等式仍成立。

~~~text
∀(d, a, b : ℤ) . 3 · (d · (b · b − a · a)) − 2 · (((3 · a) · d) · (b − a)) = 3 · (d · ((b − a) · (b − a)))
~~~

**范围**　前一项来自取兔的线性收益积分，减去的项来自给猎鹿的上界。

### 4291

推论　[`exAnteBound`](../../PhilosophyLean/RelativityBooks.lean#L5213)

在单、双噪声两种算法中，设 k\>0，d=4k。若对方偏移 y 不超过非负的 h，8h≤9a 且 a≤b，由 b 改用 a 的增益分子至少为 3d(b−a)²。

~~~text
∀(two : 𝔹) (k, h, y, a, b : ℤ) . 0 < k ⟶ 0 ≤ h ⟶ y ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a ≤ b ⟶ 3 · ((4 · k) · ((b − a) · (b − a))) ≤ gain(two, k, y, a, b)
~~~

**范围**　在恒密度内，还原为实际期望至少增加 ((b−a)/d)² 除以 12。相同切换点只能得到零。

## 在一段信号区间上改选所增加的事前期望

[第九章第 227–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=238>)

> assign positive probability

第 229 页把剔除扩及在切换点以上仍有机会选 A 的策略。下列证明先用首轮的界限保证整段都落在可用恒密度的区间，再算出把一整段上的正权重移给较优行动会多得多少。只改动单个信号时，这种期望比较看不出差别。注 3 特别提到信号为二，还要用到收到特定信号后的行动比较。

### 4292

推论　[`exAnteDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5229)

无论单噪声还是双噪声，整数 k \> 0、a \< b ≤ h ≤ 9k 且 8h ≤ 9a 时，有 −3k ≤ 8k−b 和 8k+b ≤ 19k。对手的整数偏移 y 只要在 −h 至 h 之间（含两端），己方从 b 改到 a 和从 −b 改到 −a 都严格获益。

~~~text
∀(two : 𝔹) (k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (−3 · k ≤ 8 · k − b ∧ 8 · k + b ≤ 19 · k) ∧ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(two, k, y, a, b) ∧ 0 < gain(two, k, y, −a, −b))
~~~

**范围**　第一轮界限离 2 至多 2.25，保证可用这段密度。这里比较的是切换点策略。

### 4378

推论　[`preciseSupport`](../../PhilosophyLean/RelativityBooks.lean#L5247)

一方信号精确，k\>0、a\<b≤h≤8k 且 8h≤9a 时，−4k≤8k−b 且 8k+b≤20k。任取对方在 −h 至 h 间的整数偏移 y（含两端），己方从 b 改到 a 和从 −b 改到 −a 都严格获益。

~~~text
∀(k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 8 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (−4 · k ≤ 8 · k − b ∧ 8 · k + b ≤ 20 · k) ∧ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(false, k, y, a, b) ∧ 0 < gain(false, k, y, −a, −b))
~~~

**范围**　精确方直接按 x 的密度计算，起始两端为 0 和 4。

### 4293

校读　[`positiveMix`](../../PhilosophyLean/RelativityBooks.lean#L5314)

取满足上述界限的正长区间，把整段上同一正权重移给较优取法，所得加权增益严格为正。在退化为一点的区间上，增益为零。

~~~text
∀(two : 𝔹) (k, h, a, b, y, w : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ −h ≤ y ⟶ y ≤ h ⟶ 0 < w ⟶ 0 < w · gain(two, k, y, a, b) ∧ w · gain(two, k, y, b, b) = 0
~~~

**范围**　第 229 页注 3 指出在二处仍可混合。只比较事前期望，其他孤立点的改动也无差别。要保留各点之别，可逐点再检验收到该信号后的取法。

## 每轮改用更细的单位

[第九章第 227–228、231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>)

> in a finite number of steps

为检查逐轮计算，先核对用不同分母写同一个切换点是否改变收益。把分子分母同乘一个正整数，端点、面积、积分依次引入一次、二次和三次的放大倍数。比较切换点时，增益分子和归一化分母的倍数彼此消去。

### 4390

辅助引理　[`rescaleClip`](../../PhilosophyLean/RelativityBooks.lean#L5619)

把 k 和偏移同乘正整数 n，裁到变化段的长度与超出饱和点的长度都恰乘 n。

~~~text
∀(two : 𝔹) (k, z, n : ℤ) . 0 < n ⟶ clip(two, n · k, n · z) = n · clip(two, k, z) ∧ tail(two, n · k, n · z) = n · tail(two, k, z)
~~~

**范围**　正倍数保留与零及两个端点的相对次序。

### 4391

辅助引理　[`rescaleIntegral`](../../PhilosophyLean/RelativityBooks.lean#L5644)

同样换单位后，正部原函数值变为原来的 n³ 倍。

~~~text
∀(two : 𝔹) (k, z, n : ℤ) . 0 < n ⟶ primitive(two, n · k, n · z) = n · (n · (n · primitive(two, k, z)))
~~~

**范围**　变化段的二次项还带一倍尺度，饱和段的线性项带两倍尺度，因此整体齐次。

### 4295

推论　[`sameExpectation`](../../PhilosophyLean/RelativityBooks.lean#L5652)

无论单噪声还是双噪声，误差尺度、对手切换点和己方两次切换点按同一正整数 n 放大，增益分子恰放大 n³ 倍。

~~~text
∀(two : 𝔹) (k, y, a, b, n : ℤ) . 0 < n ⟶ gain(two, n · k, n · y, n · a, n · b) = n · (n · (n · gain(two, k, y, a, b)))
~~~

**范围**　分母 36d³ 也放大 n³ 倍。改用更细的有理单位不改变期望比较。

## 每一个切换点所需的有限轮数

[第九章第 228、231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>)

> there is no upper bound

书中先固定大于二的某个切换点，才说有限步足够。附算从正的初始偏差上界 b 出发，每轮把它缩到原来的九分之八。对这列几何上界，给定任何轮数，仍可取一个足够接近二的有理切换点落在界内。反过来，先固定正的有理偏差，便能给出越界的轮次。较宽的代数上界本身不保证界内每一条策略都还没有被别的理由排除。

### 4361

辅助引理　[`growth`](../../PhilosophyLean/RelativityBooks.lean#L4118)

任意自然数 n 都有 (n+8)8ⁿ≤8·9ⁿ。

~~~text
∀(n : ℕ) . (n + 8) · 8 ^ n ≤ 8 · 9 ^ n
~~~

**范围**　除回正数，得到 (9/8)ⁿ 至少等于 1+n/8，可按轮数直接估计。

### 4362

推论　[`finiteExclusion`](../../PhilosophyLean/RelativityBooks.lean#L4130)

起始分子 a 为正，n 至少为 8b 时，a·9ⁿ 严格大于 b·8ⁿ。

~~~text
∀(a, b, n : ℕ) . 0 < a ⟶ 8 · b ≤ n ⟶ b · 8 ^ n < a · 9 ^ n
~~~

**范围**　这是足够的轮数，依赖一开始选的整数表示，未求最少几轮。

### 4363

推论　[`individualAndUniformRounds`](../../PhilosophyLean/RelativityBooks.lean#L4141)

每个正整数上界 b 都有如下性质。每个正有理数 a/c 到某一轮都会严格超过 b(8/9)ⁿ。可是在任何给定的第 n 轮，都还找得到正数 1/c 严格低于这个界。

~~~text
∀(b : ℕ) . 0 < b ⟶ (∀(a, c : ℕ) . 0 < a ⟶ 0 < c ⟶ (∃(n : ℕ) . (b · c) · 8 ^ n < a · 9 ^ n)) ∧ (∀(n : ℕ) . ∃(c : ℕ) . 0 < c ∧ 9 ^ n < (b · c) · 8 ^ n)
~~~

**范围**　这是第 231 页的量词次序在几何估计上的体现。界内的策略还有没有其他剔除理由，须另查收益。

### 4294

推论　[`candidateFails`](../../PhilosophyLean/RelativityBooks.lean#L4159)

单、双噪声两种算法各自都有如下结果。给定正分母 d、正偏移分子 a 和非负原界分子 b，存在一轮 n，令 D=d·9ⁿ、H=b·8ⁿ、T=a·9ⁿ，则偏移 H−T 处按 D 算的猎鹿超额上界严格低于取兔超额 T·D。

~~~text
∀(two : 𝔹) (d, a, b : ℕ) . 0 < d ⟶ 0 < a ⟶ (∃(n : ℕ) . [D : ℤ ≔ cast(d · 9 ^ n)] [H : ℤ ≔ cast(b · 8 ^ n)] [T : ℤ ≔ cast(a · 9 ^ n)] cap(two, D, H − T) < T · D)
~~~

**范围**　处理给定有理数的逐点比较，尚须找到有正长度的获益区间来删策略。

## 由越界的一轮回到策略收益

[第九章第 227–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>)

> for any tipping point above 2

要用事前收益比较两条策略，先找出候选切换点还在上一轮界内、却已经落在下一轮界外的那一步。这样改变行动的整段都处在算过密度的区间里。负偏移由反射处理。计算限于可用整数共同表示的切换点。

### 4381

辅助引理　[`firstCrossing`](../../PhilosophyLean/RelativityBooks.lean#L5323)

若 0\<a≤b，有一轮 n 使 a·9ⁿ 尚不大于 b·8ⁿ，下一轮就严格超过。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ a ≤ b ⟶ (∃(n : ℕ) . a · 9 ^ n ≤ b · 8 ^ n ∧ b · 8 ^ (n + 1) < a · 9 ^ (n + 1))
~~~

**范围**　定位在仍属旧界、已越新界的一步，才便同上一段允许的策略比较。

### 4382

辅助引理　[`roundsBounded`](../../PhilosophyLean/RelativityBooks.lean#L5336)

若 b≤9k，任意 n 都有 b·8ⁿ≤9(k·9ⁿ)。

~~~text
∀(b, k, n : ℕ) . b ≤ 9 · k ⟶ b · 8 ^ n ≤ 9 · (k · 9 ^ n)
~~~

**范围**　反复改分母以后，界限仍处在可用恒密度的比例范围内。

### 4296

推论　[`finiteStrategyDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5344)

无论单噪声还是双噪声，取自然数 0 \< a ≤ b ≤ 9k，均有自然数 n，令 K = k·9^(n+1)、H = b·8^n、T = a·9^(n+1)，则 8H \< T ≤ 9H ≤ 9K。对手的整数偏移 y 在 −9H 到 9H 之间（含两端）时，尺度 K 下由 T 改为 8H、由 −T 改为 −8H 两项增益都严格为正。

~~~text
∀(two : 𝔹) (a, b, k : ℕ) . 0 < a ⟶ a ≤ b ⟶ b ≤ 9 · k ⟶ (∃(n : ℕ) . [K : ℤ ≔ cast(k · 9 ^ (n + 1))] [H : ℤ ≔ cast(b · 8 ^ n)] [T : ℤ ≔ cast(a · 9 ^ (n + 1))] 8 · H < T ∧ T ≤ 9 · H ∧ 9 · H ≤ 9 · K ∧ (∀(y : ℤ) . −(9 · H) ≤ y ⟶ y ≤ 9 · H ⟶ 0 < gain(two, K, y, 8 · H, T) ∧ 0 < gain(two, K, y, −(8 · H), −T)))
~~~

**范围**　这里 9H 和 8H 分别是同一尺度下的旧界与新界。轮数可随候选项变化。

### 4297

推论　[`centreReplies`](../../PhilosophyLean/RelativityBooks.lean#L5660)

无论单噪声还是双噪声，凡整数 k 为正、整数偏移 b 非零，对手偏移为零时，把自己的偏移 b 改回零，增益式 gain(two,k,0,0,b) 都严格为正。

~~~text
∀(two : 𝔹) (k, b : ℤ) . 0 < k ⟶ b ≠ 0 ⟶ 0 < gain(two, k, 0, 0, b)
~~~

**范围**　偏移从切换点 2 算起。在内段这是切换点 2 的最佳回应检验。对外段策略还须先用初始剔除，不能把恒密度延伸到任意信号。

## 经由相容信号逐步到达猎鹿严格占优的情形

[第九章第 224、227、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=241>)

> a high but finite number

第 232 页第一条异议关心的是，帕尔温的情形里还有没有使 A 严格占优、从而可以开始剔除的收益值。韦瑟森的回答诉诸多层知识。这里另取表 9.5 检验这种可能性。相邻两个 x 可以产生同一个信号，才算走一步。取 x＝3，给定 n≥3，把误差半径取为 3/(2n)。即使每步都尽量降低 x，走 n 步也只能到零。再走一步就能进入取兔得负数的区间，此时不论对方怎样选，猎鹿都更好。n＝6 恰用书中的四分之一。此项只在收益值上投影相容关系，帕尔温实际保留哪些可能性，书中另有主张。

### 4298

例证　[`sharedSignalAndDominance`](../../PhilosophyLean/RelativityBooks.lean#L4188)

任给 n≥3，用 1/(2n) 作单位，初始取兔收益为 6n，信号误差至多三。经过至多 n 步共享信号的移动，取兔收益仍非负。第 n＋1 步有一条路到达负六，低于猎鹿的两种收益。

~~~text
∀(n : ℕ) . 3 ≤ n ⟶ (∀(j : ℕ) (x : ℤ) . j ≤ n ⟶ signalPath(2 · cast(n), j, 6 · cast(n), x) ⟶ 0 ≤ x) ∧ signalPath(2 · cast(n), n + 1, 6 · cast(n), −6) ∧ (∀(v : ℤ) . v = 0 ∨ v = 4 · (2 · cast(n)) ⟶ −6 < v)
~~~

**范围**　相邻状态只要求存在一个相容信号。下式没有固定每一方实际看见的信号，不能据此给帕尔温断定具体的知识层数。

## 把表 9.2 的赌注放进变动的收益表

[第九章第 221、224–226、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=234>)

> precisely what the payoffs are

韦瑟森从不确知证据说到不确知收益，再用信号模型选均衡。书里给出了实际赌注，也给出了猎鹿收益随 x 变化的表。要把后一张表逐格用于前一张，还要指定其他 x 上的赌注和解释者的得分。这里试算一种接法。把表 9.5 的行方收益一律减去 x，让退出总得零。取 k＝L＋1，把横坐标放大 4k 倍。这样选定的实际状态可以逐格还原赢一输 L 的赌注。

### 4383

概念与条件　[`rowFamily`](../../PhilosophyLean/RelativityBooks.lean#L5399)

以 4k 为尺度，猎鹿表中行方每格减去 x，得到退出为零的下注表。

~~~text
∀(k, x : ℤ) (a, e : 𝔹) . take(k, x, a, e) = row(4 · k, x, a, e) − x
~~~

**范围**　同一状态各格减去同一数，行动间的收益差保持。

### 4300

例证　[`realisedTable`](../../PhilosophyLean/RelativityBooks.lean#L5403)

取整数 L＞9，k＝L＋1，横坐标分子 x＝16(L−9) 落在零与 16k 之间。在这个状态，人的四格收益都等于原赌注按十分之一效用所计数值的十六倍。x＜8k 恰在 L＜19 时，x＞8k 恰在 L＞19 时。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] (0 < x ∧ x < 16 · k) ∧ (∀(a, e : 𝔹) . take(k, x, a, e) = 16 · betReturn(loss, a, e)) ∧ (x < 8 · k ↔ loss < 19) ∧ (8 · k < x ↔ 19 < loss))
~~~

**范围**　还原横坐标得 4(L−9)/(L＋1)。在其余状态，接受赌约的收益随横坐标而变。只有选定的状态才逐格复原表中的赌注。

## 把表 9.2 的配合得分沿用到其余状态

[第九章第 220–221、224–226、230–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=230>)

> Human takes the bet iff

在表 9.2，解释者在接受且计入 p、拒绝且排除 p 的两格得一，其余得零。先把这四个数固定下来。解释者看见 x，因而能计算人的信号落在切换点哪一侧的机会。跟随人的分界，就能使预期配合得分最高。这一次，两方的收益函数各不相同。

### 4301

推论　[`matchingCut`](../../PhilosophyLean/RelativityBooks.lean#L5416)

取正整数 k，给定人的切换点 y。解释者的纳入得分是偏移 y−x 时取到的下段长度，排除得分是 2k 减此长度。纳入较高、排除较高、两者相等，分别当且仅当 x\<y、y\<x、x=y。

~~~text
∀(k, y, x : ℤ) . 0 < k ⟶ (lengthBelow(k, y − x) < 2 · k − lengthBelow(k, y − x) ↔ y < x) ∧ (2 · k − lengthBelow(k, y − x) < lengthBelow(k, y − x) ↔ x < y) ∧ (lengthBelow(k, y − x) = 2 · k − lengthBelow(k, y − x) ↔ x = y)
~~~

**范围**　按人在误差区间内下注的长度与其余长度计分，解释者自己的分界直接跟随 y。

### 4384

辅助引理　[`matchMargin`](../../PhilosophyLean/RelativityBooks.lean#L5427)

取 k\>0。写 t=x−y 且 t≥0，排除比纳入多得的配合长度为 2min(k,t)，累积面积在 t≤k 时为 t²，在 t≥k 时为 2tk−k²。

~~~text
∀(k, y, x : ℤ) . 0 < k ⟶ y ≤ x ⟶ (2 · k − lengthBelow(k, y − x)) − lengthBelow(k, y − x) = 2 · min(k, x − y) ∧ (x − y ≤ k ⟶ matchArea(k, x − y) = (x − y) · (x − y)) ∧ (k ≤ x − y ⟶ matchArea(k, x − y) = 2 · ((x − y) · k) − k · k)
~~~

**范围**　面积给整段的差，换成平均分需按信号区间的长度归一化。

### 4385

辅助引理　[`matchIncrease`](../../PhilosophyLean/RelativityBooks.lean#L5441)

k 为正，在非负半轴上，增加距分界的距离便严格增加累积配合面积。

~~~text
∀(k, u, v : ℤ) . 0 < k ⟶ 0 ≤ u ⟶ u < v ⟶ matchArea(k, u) < matchArea(k, v)
~~~

**范围**　单点配合优势饱和以后，累积量仍以正常数斜率增长。

### 4302

推论　[`alternating`](../../PhilosophyLean/RelativityBooks.lean#L5466)

在只有一方信号带噪声的模型中，取整数 k、h、a、b，令 k\>0、a\<b≤h≤9k 且 8h≤9a。对方偏移 y 位于 −h 到 h 之间时，人的切换点由 b 改到 a 和由 −b 改到 −a 都严格获益。若 y 位于 −a 到 a 之间，则配合差额的累积面积在 a−y 处小于 b−y 处，在 a+y 处也小于 b+y 处。偏移取整数，两个区间都含端点。

~~~text
∀(k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(false, k, y, a, b) ∧ 0 < gain(false, k, y, −a, −b)) ∧ (∀(y : ℤ) . −a ≤ y ⟶ y ≤ a ⟶ matchArea(k, a − y) < matchArea(k, b − y) ∧ matchArea(k, a + y) < matchArea(k, b + y))
~~~

**范围**　在此变式中，人先收界。解释者的面积量记离开最佳配合所失的分数，面积减小才是改进。原书第 231 页的猎鹿收益表把收界工作交给精确信号方。

## 在书中两种输额下逐项核对行动

[第九章第 221–222、225–226、230、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=235>)

> should decline the bet

第 226 页把选定均衡应用于表 9.2，又回到帕尔温和拉胡尔。到第 232 页，赌注的输额换成十五。这里检验刚补入的信号设定能否给出这两个结果。还要把解释者见到的实际收益与人见到的信号分开计算，因为人的误差区间有可能跨过分界。

### 4303

概念与条件　[`robustCoordination`](../../PhilosophyLean/RelativityBooks.lean#L5480)

取整数输额 L \> 9，令 k=L+1、x=16(L−9)，信号 s 遍及 x−k 到 x+k 间的所有整数（含端点）。全部 s 均严格高于 8k 当且仅当 7L \> 153，全部 s 均严格低于 8k 当且仅当 9L \< 151。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] ((∀(s : ℤ) . x − k ≤ s ⟶ s ≤ x + k ⟶ 8 · k < s) ↔ 153 < 7 · loss) ∧ ((∀(s : ℤ) . x − k ≤ s ⟶ s ≤ x + k ⟶ s < 8 · k) ↔ 9 · loss < 151))
~~~

**范围**　把实际状态公式代入误差半宽四分之一的区间。端点碰到分界也不算全在严格一侧。

### 4304

例证　[`bookStakes`](../../PhilosophyLean/RelativityBooks.lean#L5498)

L 为 100 时实际状态为 364/101，信号全高过 2，总分筛选给拒赌和排除。L 为 15 时状态为 1.5，信号全低于 2，筛选给下注和纳入。

~~~text
(∀(s : ℤ) . 16 · 91 − 101 ≤ s ⟶ s ≤ 16 · 91 + 101 ⟶ 8 · 101 < s) ∧ (∀(s : ℤ) . 16 · 6 − 16 ≤ s ⟶ s ≤ 16 · 6 + 16 ⟶ s < 8 · 16) ∧ (∀(a, e : 𝔹) . screened(100, a, e) ↔ a = false ∧ e = false) ∧ (∀(a, e : 𝔹) . screened(15, a, e) ↔ a = true ∧ e = true)
~~~

**范围**　两例中信号规则与总分规则都给同一配合。这个检验限于补设的表族。

### 4305

例证　[`nearBoundary`](../../PhilosophyLean/RelativityBooks.lean#L5507)

另取 L 为二十或十八，前一项总分筛选给拒赌和排除，实际横坐标略高于二，后一项给接受和计入，横坐标略低于二。两个信号区间内部都经过二。

~~~text
screened(20, false, false) ∧ ([k : ℤ ≔ 21] [x : ℤ ≔ 16 · 11] 8 · k < x ∧ x − k < 8 · k ∧ 8 · k < x + k) ∧ screened(18, true, true) ∧ ([k : ℤ ≔ 19] [x : ℤ ≔ 16 · 9] x < 8 · k ∧ x − k < 8 · k ∧ 8 · k < x + k)
~~~

**范围**　这两个数取自补算。依各自所见作决定时，人偏离配合的信号占了一段正长度。

## 回到书中对解释者目标的说明

[第九章第 220–221、224–225、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=229>)

> making the action Human actually chooses the rational choice

第 220 页从行动讲解释者的目标。给人归上某种证据，人的实际选择在这些证据下就应当合理。第 221 页表中的配合格确实满足这项要求。若把这个目标用到其余状态，可以逐格问，在所给的证据下换一种行动会不会提高人的收益。这里给没有更好行动的格子一分，允许并列最优。

### 4306

推论　[`localAgreement`](../../PhilosophyLean/RelativityBooks.lean#L5526)

当 0\<x\<16k，每一种行动与证据组合按合理性计分和按配合计分完全相同。

~~~text
∀(k, x : ℤ) . 0 < x ⟶ x < 16 · k ⟶ (∀(a, e : 𝔹) . rationalizes(k, x, a, e) = interpreter(a, e))
~~~

**范围**　这是原单位中状态在 0 与 4 之间的开区间，包含所有上述实际赌注。

### 4307

推论　[`differentTails`](../../PhilosophyLean/RelativityBooks.lean#L5530)

k 为正。横坐标分子 x 在零以下或在 16k 以上时，固定实际行动，按该行动是否最优来给分，解释者计入和排除 p 所得相等。若仍按是否配合给分，两项所得却不等。

~~~text
∀(k, x : ℤ) . 0 < k ⟶ (∀(a : 𝔹) . x < 0 ∨ 16 · k < x ⟶ rationalizes(k, x, a, true) = rationalizes(k, x, a, false) ∧ interpreter(a, true) ≠ interpreter(a, false))
~~~

**范围**　在这两段里，对占优行动，两种证据归属都能给出理由。对较差的行动，两种归属都不能。

## 解释者已知收益时双方的最佳回应

[第九章第 220–221、224–225、230 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=234>)

> the payouts in the different states

这里保留前面的收益表和信号分布。给定解释者在各状态都计入 p 的规则，人的后验均值决定接受赌约的范围。恒排除 p 时同样计算。再按人的两种取法各占多长一段信号，计算解释者的预期得分。两个端点处会出现同分，须单独列出。

### 4386

推论　[`constantVerdict`](../../PhilosophyLean/RelativityBooks.lean#L5544)

对任一正整数 k 和各整数信号 s，解释者恒纳入时人以 16k 为切换点符合最优条件，解释者恒排除时以零为切换点也符合。

~~~text
∀(k, s : ℤ) . 0 < k ⟶ optimalForHuman(k, s, 16 · k, true) ∧ optimalForHuman(k, s, 0, false)
~~~

**范围**　还原为 4 和 0。后验解释限于 −5k 至 21k 的信号，域外只保留代数比较。比较使用后验两端的和，包含截短的后验，零密度端点沿用单点值。

### 4387

概念与条件　[`interiorScore`](../../PhilosophyLean/RelativityBooks.lean#L5555)

若 0\<x\<16k，则对任一整数切换点 r，纳入的加权分数恰为在 r−x 处算出的下段长度，排除得 2k 减去这一长度。

~~~text
∀(k, x, r : ℤ) . 0 < x ⟶ x < 16 · k ⟶ expectedScore(k, x, r, true) = lengthBelow(k, r − x) ∧ expectedScore(k, x, r, false) = 2 · k − lengthBelow(k, r − x)
~~~

**范围**　这是先用内段两种计分一致，再对人的两种可能行动加权。

### 4388

推论　[`exteriorScore`](../../PhilosophyLean/RelativityBooks.lean#L5560)

若 k\>0，且 x\<0 或 x\>16k 这两个外段条件有一个成立，则人的切换点任取，解释者纳入和排除的加权分数都相同。

~~~text
∀(k, x, r : ℤ) . 0 < k ⟶ x < 0 ∨ 16 · k < x ⟶ expectedScore(k, x, r, true) = expectedScore(k, x, r, false)
~~~

**范围**　两项实际行动分别给两种归属同分，因此怎样加权都不能使解释者严格偏向一边。

### 4389

辅助引理　[`endpointScores`](../../PhilosophyLean/RelativityBooks.lean#L5565)

给定正整数 k，在 x=0 或 x=16k 的端点，人的切换点若为 16k，解释者纳入的分数不低于排除。切换点若为零，排除的分数不低于纳入。

~~~text
∀(k, x : ℤ) . 0 < k ⟶ x = 0 ∨ x = 16 · k ⟶ expectedScore(k, x, 16 · k, false) ≤ expectedScore(k, x, 16 · k, true) ∧ expectedScore(k, x, 0, true) ≤ expectedScore(k, x, 0, false)
~~~

**范围**　端点上可能有并列最优的行动，须直接按合理性给分。

### 4308

推论　[`interpreterReplies`](../../PhilosophyLean/RelativityBooks.lean#L5579)

对任一正整数 k 和整数状态 x，切换点 16k 时纳入的期望得分不低于排除，切换点为零时排除的期望得分不低于纳入。

~~~text
∀(k, x : ℤ) . 0 < k ⟶ expectedScore(k, x, 16 · k, false) ≤ expectedScore(k, x, 16 · k, true) ∧ expectedScore(k, x, 0, true) ≤ expectedScore(k, x, 0, false)
~~~

**范围**　结论保留弱不等号，因此允许别的归属也得相同分。

## 其他收益状态上的计分影响均衡选择

[第九章第 220–221、224–226、230、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=241>)

> These cases serve as a base step

第 232 页说使某个选项严格占优的情形对开始剔除有用。上面的补算显示，在这些情形里，解释者的目标怎样计分也影响推导。若逐状态奖励那种能使实际行动合理的归属，下面两组策略都是相互最佳回应。它们在实际状态沿用表 9.2 的计分。要从带误差的猎鹿模型推到唯一的证据归属，远端各格仍须交代。

### 4309

例证　[`twoSurvivingPairs`](../../PhilosophyLean/RelativityBooks.lean#L5601)

取整数 L＞9，令 k＝L＋1，x＝16(L−9)。在这个 x 上解释者四格的得分与配合表相同，人的收益逐格等于赌注收益的十六倍。恒计入 p 配以人的切换点 16k、恒排除 p 配以切换点零，在指定的信号和状态范围内都相互构成最佳回应。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] (∀(a, e : 𝔹) . rationalizes(k, x, a, e) = interpreter(a, e)) ∧ (∀(a, e : 𝔹) . take(k, x, a, e) = 16 · betReturn(loss, a, e)) ∧ mutualReplies(k, 16 · k, true) ∧ mutualReplies(k, 0, false))
~~~

**范围**　还原单位，两个切换点是四、零。此处的计分和信号分布是一种补充模型。它把第 220 页的目标落实到各状态，第 221 页原表本身只须在实际状态上成立。

## 把输额从一百换成十五

[第九章第 221–222、232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=241>)

> the bet loses 15 utils

第 232 页第三条异议仍让 p 在 K 下有十分之九的概率。这时不纳入 p 的一列，下注的期望值是负零点六，低于退出来的零。若纳入与否尚待决定，另一列的正一也要算进来，两项的总和就改为正数。韦瑟森接受异议所指出的后果，继续谈证据和知识各自的条件。

### 4261

例证　[`changingTheLoss`](../../PhilosophyLean/RelativityBooks.lean#L736)

输额为一百时，只有拒赌且不计入 p 既构成均衡，又使双方的收益合计都不低于改选。输额为十五时，只有接受且计入 p 同时满足。输额一百时各格收益与原表相同。

~~~text
(∀(a, e : 𝔹) . screened(100, a, e) ↔ a = false ∧ e = false) ∧ (∀(a, e : 𝔹) . screened(15, a, e) ↔ a = true ∧ e = true) ∧ (∀(a, e : 𝔹) . betReturn(100, a, e) = human(a, e))
~~~

**范围**　保留表 9.2 的获胜机会和解释者的得分规则。人的收益按十分之一效用为单位表示。

### 4299

概念与条件　[`lossFifteen`](../../PhilosophyLean/RelativityBooks.lean#L3914)

输额为十五时，只有接受并纳入 p 通过筛选。若确定不纳入 p，接受的收益是负零点六，严格低于拒赌。另取输额十九，接受并纳入、拒绝并排除都通过。

~~~text
(∀(a, e : 𝔹) . screened(15, a, e) ↔ a = true ∧ e = true) ∧ betReturn(15, true, false) = −6 ∧ betReturn(15, true, false) < betReturn(15, false, false) ∧ screened(19, true, true) ∧ screened(19, false, false)
~~~

**范围**　程序把负零点六记作负六。十五是书中的改例，十九用来核查第 4264 项的等号。筛选合用最佳回应和各自合计不低于改选这两项要求。

## 结论在下一次推理中作前提

[第九章第 233–234 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=242>)

> rationally inferred

第 233 页的 ⊨ 读作可以合理地推出。行动者、背景证据和能力暂时固定。韦瑟森在这一节还容许把它读成据此能知道，尽管他自己接受有些错误信念也能合理。第 234 页的两位朋友分别报告杰克上山和吉尔做了同一件事。杰克上山先作结论，随即作前提。切规则说，若由 Γ 可得 A，由 A 连同 Δ 可得 B，那么仅从 Γ 与 Δ 合在一起也应能得到 B。

### 4312

例证　[`hillWitnesses`](../../PhilosophyLean/RelativityBooks.lean#L1425)

第一位报告杰克上山，第二位报告吉尔和杰克做了同一件事。只给这两份报告，在这组规则中，能推出吉尔上山恰好要两份都能采信。

~~~text
∀(f, s : Prop) . HillProof(f, s, λ(x : HillClaim) . x = firstReport ∨ x = secondReport, jill) ↔ f ∧ s
~~~

**范围**　这里限定了推理途径。报告以外的材料以及采信条件的变化都可能改变结果。

### 4311

推论　[`testimonyCut`](../../PhilosophyLean/RelativityBooks.lean#L1405)

在这个证言片段中，固定两项采信条件。若从前提集 g 能推出 a，又从 a 和前提集 d 能推出 b，那么合并 g 和 d 也能推出 b。

~~~text
∀(f, s : Prop) (g, d : HillClaim → Prop) (a, b : HillClaim) . HillProof(f, s, g, a) ⟶ HillProof(f, s, λ(x : HillClaim) . x = a ∨ d(x), b) ⟶ HillProof(f, s, λ(x : HillClaim) . g(x) ∨ d(x), b)
~~~

**范围**　合并没有改变两位朋友各自的采信条件。这是此项代入能逐步进行的根据。

## 新增材料会不会使第一步失效

[第九章第 234–235 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=244>)

> Tweety is a penguin

韦瑟森按合并 Δ 后还能否从 Γ 与 Δ 得出 A 来分两类。在翠蒂的例子里，A 和 B 都是翠蒂会飞。若已明给它会飞，再加上它是企鹅，仍可直接引用会飞。若只给它是鸟、又是企鹅，由鸟推飞行的根据就失效了。

### 4314

反例　[`tweetyDefeat`](../../PhilosophyLean/RelativityBooks.lean#L1467)

只知是鸟，按默认规则可推飞行。已给能飞再加企鹅也能得能飞。仅合并是鸟与企鹅却推不出飞行。

~~~text
[g : BirdClaim → Prop ≔ λ(x : BirdClaim) . x = bird] [d : BirdClaim → Prop ≔ λ(x : BirdClaim) . x = penguin] flightFrom(g) ∧ flightFrom(λ(x : BirdClaim) . x = flies ∨ d(x)) ∧ ¬flightFrom(λ(x : BirdClaim) . g(x) ∨ d(x))
~~~

**范围**　原先由鸟到能飞的第一步已被新材料击败。下文归纳例特意让这一步仍成立。

### 4313

概念与条件　[`diagonalCut`](../../PhilosophyLean/RelativityBooks.lean#L1456)

凡允许直接引用前提的推理关系，把切规则限为中间结论与最终结论都是 A，并对全部背景量化，就等价于扩大前提不损失原结论。

~~~text
∀(C : 𝒰) (r : (C → Prop) → C → Prop) . (∀(p : C → Prop) (x : C) . p(x) ⟶ r(p, x)) ⟶ ((∀(g, d : C → Prop) (a : C) . r(g, a) ⟶ r(λ(x : C) . x = a ∨ d(x), a) ⟶ r(λ(x : C) . g(x) ∨ d(x), a)) ↔ (∀(g, d : C → Prop) (a : C) . r(g, a) ⟶ r(λ(x : C) . g(x) ∨ d(x), a)))
~~~

**范围**　换成第 235 页的一次应用，只须追踪该次追加的 Δ 是否保留 A。

## 从三英里向外推断

[第九章第 234–236 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=245>)

> all the F within 5 miles

第 236 页的 Γ 与 Δ 都说三英里内所有 F 都是 G。A 说三至四英里的环带也如此，B 说四至五英里的环带也如此。文中先肯定由 Γ 可得 A，又把合并 Γ 和 Δ 后不能推出的项印成 A。紧跟的解释说从三英里推到五英里走远了。按这句和第 234 页切规则的第三项，以下检验不能推出 B，并另外核对合并以后还能推出 A。

### 4317

概念与条件　[`annulusJoin`](../../PhilosophyLean/RelativityBooks.lean#L1507)

半径 d 内处处合乎规律，并且大于 d 直到 d+m 的环带也处处合乎规律，恰等于半径 d+m 内处处如此。

~~~text
∀(d, m : ℕ) (g : ℕ → Prop) . (∀(i : ℕ) . i ≤ d ⟶ g(i)) ∧ (∀(i : ℕ) . d < i ⟶ i ≤ d + m ⟶ g(i)) ↔ (∀(i : ℕ) . i ≤ d + m ⟶ g(i))
~~~

**范围**　距离取整数，边界归内圈。A 和 Δ 一起才给出下一次归纳所需的整片覆盖。

### 4354

推论　[`monotone_margin`](../../PhilosophyLean/RelativityBooks.lean#L753)

观察半径扩大，一英里余量内原能支持的每个距离判断仍受支持。

~~~text
∀(r, s, a : ℕ) . r ≤ s ⟶ infer(r, a) ⟶ infer(s, a)
~~~

**范围**　给的是覆盖范围的扩大，补进的观察都合规律，没有引入反例。

### 4319

反例　[`inductive_cut_fails`](../../PhilosophyLean/RelativityBooks.lean#L756)

由 3 可推 4，给足 4 的覆盖再合 3 可推 5。两份 3 合起来仍能推 4，却不能推 5，因此切规则失败。

~~~text
infer(3, 4) ∧ infer(max(4, 3), 5) ∧ infer(max(3, 3), 4) ∧ ¬infer(max(3, 3), 5) ∧ ¬CutFor(infer)
~~~

**范围**　同心整片合并取较大半径。这是第一步未被追加材料推翻仍发生的失败。

## 再观察已经知道的事

[第九章第 236–237 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=246>)

> Observing something that we knew to be true

起初已经知道四英里内的情形。后来实地观察完三至四英里这一圈，所见恰如先前所知。此时可以再判断五英里以内的情况。书里用这次没有带来意外的观察，指出一项已知判断在下一次归纳中能起的作用发生了变化。

### 4355

推论　[`new_observation`](../../PhilosophyLean/RelativityBooks.lean#L765)

观察到 r 便能推到 r+1，尚未观察到那里，也不能推到 r+2。实际观察到 r+1 后便可推到 r+2。

~~~text
∀(r : ℕ) . infer(r, r + 1) ∧ ¬observed(r, r + 1) ∧ ¬infer(r, r + 2) ∧ infer(r + 1, r + 2)
~~~

**范围**　增加的是观察依据。中间结论可以早已知道。

## 用相似性距离表述归纳所容许的一步

[第九章第 234–237 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=245>)

> inductive margin of inference

书中用当地鸽子的食性说明哪些规律可以在近处延用。三英里与一英里都只是例数。一般说法要指定相似性、已覆盖的距离 d，以及在这个范围以外仍可推及的余量 m。下面用无缺口的同心区域表示覆盖，合并时取较远的边界。若要让第二次推断也成立，实际观察推进之后仍应有足够的余量。

### 4320

反例　[`marginBreaksCut`](../../PhilosophyLean/RelativityBooks.lean#L1107) · [C54](../../READINGS.md#c54)

任意起点 d 和正步长 m，两份 d 合并仍可推 d+m。把 d+m 当作覆盖并合入 d，可推 d+2m，原来两份 d 却办不到。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ suggests(m, d, d + m) ∧ suggests(m, max(d, d), d + m) ∧ suggests(m, max(d + m, d), (d + m) + m) ∧ ¬suggests(m, max(d, d), (d + m) + m)
~~~

**范围**　四项用同一正余量，特别要求起点外移后仍能走同样长的一步。

### 4321

推论　[`noRecycling`](../../PhilosophyLean/RelativityBooks.lean#L1115)

给正余量，不能一概从 d 可推 a、a 可推 b 就断言 d 可推 b。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ ¬(∀(a, b : ℕ) . suggests(m, d, a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b))
~~~

**范围**　取 a 与 b 分别为一步和两步尽头便得到反例，此处连额外的 Δ 也可省去。

### 4322

概念与条件　[`cutBoundary`](../../PhilosophyLean/RelativityBooks.lean#L1124) · [C55](../../READINGS.md#c55)

同心无缺口的固定余量模型中，四参数切规则成立恰在余量为零。

~~~text
∀(m : ℕ) . CutFor(suggests(m)) ↔ m = 0
~~~

**范围**　零时只准缩小范围，合并取最大半径即可传递。结论限于该族推断。

## 观察范围按比例扩大时

[第九章第 234–236 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=244>)

> some multiple of d

第 235 页注 6 说，在较实际的情形里，拿 d 的某个倍数作界比固定增加一个数合适。下两项把这条建议限于整数倍来试算。倍数大于一且已有正的覆盖时，一次能到 dk。若确有 dk 的覆盖，按同一比例又可达到 dk²。

### 4315

反例　[`scaledJump`](../../PhilosophyLean/RelativityBooks.lean#L1481)

起点 d 为正、整数倍数 k 大于 1，第一步达到 dk，第二步以此为新覆盖可达 dk²。重复原始观察只到 dk。

~~~text
∀(d, k : ℕ) . 0 < d ⟶ 1 < k ⟶ scaledReach(k, d, d · k) ∧ scaledReach(k, max(d, d), d · k) ∧ scaledReach(k, max(d · k, d), (d · k) · k) ∧ ¬scaledReach(k, max(d, d), (d · k) · k)
~~~

**范围**　起点若为零，乘任何倍数都不前进，这个见证便不起作用。

### 4316

概念与条件　[`scaledCutBoundary`](../../PhilosophyLean/RelativityBooks.lean#L1493)

正整数倍数下，比例版切规则恰在倍数为 1 时成立。

~~~text
∀(k : ℕ) . 0 < k ⟶ (CutFor(scaledReach(k)) ↔ k = 1)
~~~

**范围**　倍数 1 等同零加法余量。分数倍与有缺口的地域分布未列入。

## 迈阿密的降雪预报说明的范围

[第九章第 235–237 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=245>)

> Miami’s weather

作者说他知道接下来几百个圣诞节迈阿密不会下雪，把年数延到几百万就说不上知道。他也不知道界限确切落在哪里。下面另设一个固定的预报上限检验这段说明的作用。近处可推、远处不可推，与新增观察后能否再次外推，是归纳例中各自要用到的条件。

### 4318

反例　[`horizonAlone`](../../PhilosophyLean/RelativityBooks.lean#L1522)

设自然数步长 m\>0，准许的范围取现有覆盖与固定上限 d+m 中较远者。可从 d 推到 d+m，不能从 d 推到 d+2m，也不能从 d+m 推到 d+2m，且切规则成立。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ cappedForecast(d + m, d, d + m) ∧ ¬cappedForecast(d + m, d, (d + m) + m) ∧ ¬cappedForecast(d + m, d + m, (d + m) + m) ∧ CutFor(cappedForecast(d + m))
~~~

**范围**　即使实际覆盖推进至 d+m 也不能再推一步。这点使单有近可知、远不可知的天气比较不足以给出归纳反例。

## 以现在的证据为准，限制从中间结论继续外推

[第九章第 233、235–237 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=246>)

> No Feedback

第 233 页说，韦瑟森的看法与属于证据的都已知道相容，或许还要求这一方向。明确放弃的是所知都属于证据。第 237 页借韦斯伯格的原则说明这一步。如果一个结论借中间项才得到，原则要求原有前提至少原则上也能支持它。在这里，若把已经知道的四英里判断算作新的证据，原有三英里的材料就能经由它一直支持到五英里，恰与前面的判断冲突。

### 4323

推论　[`inferredNotBasic`](../../PhilosophyLean/RelativityBooks.lean#L1533) · [C56](../../READINGS.md#c56)

给定起点 d 和正余量 m。若已经知道 d＋m，且从当前任一证据出发能推到的地方，从 d 也应能推到，那么 d＋m 不属于当前证据，因而有所知没有算作证据。d＋m＋m 能从 d＋m 推到，从 d 推不到。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ (∀(known, evidence : ℕ → Prop) . known(d + m) ⟶ (∀(a, b : ℕ) . evidence(a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b)) ⟶ ¬(∀(a : ℕ) . known(a) ⟶ evidence(a)) ∧ ¬evidence(d + m) ∧ ¬suggests(m, d, (d + m) + m) ∧ suggests(m, d + m, (d + m) + m))
~~~

**范围**　承担这一步的前提是当前证据不能借中间结论越出原有支持范围。实际继续观察后，前提中的起点也跟着变。

## 伯德例中还记得的结论

[第九章第 237–239 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=247>)

> the inquirer remembers B

先看见 A，据此推出 B。后来仍记得 B，已经忘了 A 和当初的推断。现在得知 C，韦瑟森认为这时可以断定 B 与 C，却不能就这样断定 A 与 C。若筛选时只看最初是不是推得的，A 会入选，B 会落选。即使再加上现在还须记得，也找不回 B。书中由此转到一个判断在当下是否还须另给理由。

### 4324

例证　[`birdAndCurrentStartingPoints`](../../PhilosophyLean/RelativityBooks.lean#L4250)

若只看非推得的来路，A 可以与 C 合用，B 不行。再要求保留至今，A 和 B 都落选。取现时可直接起用的 B 和 C，就能合说 B 与 C，不能这样合说 A 与 C。

~~~text
[origin : Report → Prop ≔ λ(p : Report) . p ≠ Report.B] [available : Report → Prop ≔ λ(p : Report) . p ≠ Report.A] [both : Report → Prop ≔ λ(p : Report) . origin(p) ∧ available(p)] combine(origin, Report.A) ∧ ¬combine(origin, Report.B) ∧ ¬combine(both, Report.A) ∧ ¬combine(both, Report.B) ∧ combine(available, Report.B) ∧ ¬combine(available, Report.A)
~~~

**范围**　末项只把伯德这个例子里仍有的 B 和新来的 C 当作基本理由。式中只检查直接取两项合说的办法。

## 把史书的记载用作推论的起点

[第九章第 238–239 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=248>)

> a reliable history book

第 239 页举例，研究历史时，一本可靠史书所记的事实可以直接作据。研究这本书本身的可靠性时，那些记载还要再求支持。作者用这个例子说明基本理由可以随所从事的研究而变。他接着说，这里关于证据的论证所需的只是基本理由无须再求支持。

### 4326

推论　[`dependenceOnTheUse`](../../PhilosophyLean/RelativityBooks.lean#L4278)

固定一条史书记载。若两次来路相同，研究历史时知道这件事又无须另给根据，考察该书的可靠性时须另给根据，并且以无须另给根据的知识为证据，那么这条记载在前一处算证据，在后一处不算。只按来路作判断的条件无法同时符合两次结果。

~~~text
∀(Q, O : 𝒰) (history, reliability : Q) (supportNeeded, known, evidence : Q → Prop) (source : Q → O) . source(history) = source(reliability) ⟶ known(history) ⟶ ¬supportNeeded(history) ⟶ supportNeeded(reliability) ⟶ (∀(q : Q) . evidence(q) ↔ known(q) ∧ ¬supportNeeded(q)) ⟶ evidence(history) ∧ ¬evidence(reliability) ∧ ¬(∃(test : O → Prop) . ∀(q : Q) . evidence(q) ↔ test(source(q)))
~~~

**范围**　考察可靠性时还知不知道这件事，证明没有预定。两次对所需支持的判断取自作者的例子。

## 杰登忘了这件事是从谁那里读来的

[第九章第 239–241 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=249>)

> originally grounded in testimony

杰登当初有理由信任历史学家 H，H 也确实可靠。半年后朋友认错了人，杰登因此暂停对 H 可靠性的判断，打算凡是 H 所说都先求印证。此时他已忘了 p 来自 H。韦瑟森判断，杰登仍知 p，也无须再从 H 的证言寻求支持，p 因而成为证据。若还记得出处，新的核查要求便会及于 p。朋友的批评、原有的可靠来路，两种情形都保留。

### 4310

推论　[`jaidynAfterTheReport`](../../PhilosophyLean/RelativityBooks.lean#L4231)

false 表示已经忘了出处，true 表示还记得。若记得出处时须另得印证才能知道 p，当前又无这种印证，且如作者所判，忘了出处时仍知 p，也无须再求理由，那么按基本知识说，忘记出处时 p 是证据，仍记得出处时既不知 p，也不以 p 为证据。此时知道 p 不总要记得出处。

~~~text
∀(remembers, knows, needs, evidence : 𝔹 → Prop) (confirmed : Prop) . ¬remembers(false) ⟶ remembers(true) ⟶ ¬confirmed ⟶ (∀(i : 𝔹) . remembers(i) ⟶ knows(i) ⟶ confirmed) ⟶ knows(false) ⟶ ¬needs(false) ⟶ (∀(i : 𝔹) . evidence(i) ↔ knows(i) ∧ ¬needs(i)) ⟶ evidence(false) ∧ ¬knows(true) ∧ ¬evidence(true) ∧ ¬(∀(i : 𝔹) . knows(i) ⟶ remembers(i))
~~~

**范围**　朋友的话使杰登改变了对 H 的态度。实际情形下仍有知识和不再需要另给支持是两条明列的判断。原先得到知识的根据仍是可靠的证言。

## 作者把遗忘的情形带回三英里的例子

[第九章第 236–241 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=250>)

> one round of inductive reasoning

这次没有新增第四英里的观察。探究者合理地忘了三至四英里那一圈原先靠推断才知道，仍保有这项知识。韦瑟森认为在这些条件下，它可以成为基本知识，作为证据再支持一轮归纳。下式把支撑第五英里判断所用的起点写出来。

### 4325

概念与条件　[`forgottenOrigin`](../../PhilosophyLean/RelativityBooks.lean#L4264)

最初观察到 r，能推断 r＋1，却推不到 r＋2。若约定当且仅当知识保留且成为基本理由时才把起点移到 r＋1，则能由现有起点推到 r＋2 恰在这两项条件成立时。

~~~text
∀(r : ℕ) (k, basic : Prop) (inst : Decidable(k)) (inst′ : Decidable(basic)) . infer(r, r + 1) ∧ ¬infer(r, r + 2) ∧ (infer(basisAfter(r, k, basic), r + 2) ↔ k ∧ basic)
~~~

**范围**　原有观察未增加。遗忘是否合理、所知能否继续保留以及是否仍需要支持，须从例子本身判断。

## 凯特在路口看见两块街牌

[第九章第 241–243 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=251>)

> the contents of the sign

内塔的例子里，凯特必须在中午前赶到 Main 街，性命攸关。到了路口，她清楚地看见 Main 和 State 两个街名。韦瑟森暂且接受还应查证的设定，提到她口袋里的手机地图。他用自己开车依指示牌驶入高速公路的习惯说明，性命攸关这一点还说不清何以需要复核。接着才讨论能否把所在位置直接算入证据。

### 4327

推论　[`signsAsEvidence`](../../PhilosophyLean/RelativityBooks.lean#L4295)

若两项位置都算作直接证据就可以免查，现须核查，且两块街牌应受同样处理，那么两项都不能直接计入。

~~~text
∀(main, state, skip : Prop) . (main ∧ state ⟶ skip) ⟶ ¬skip ⟶ (main ↔ state) ⟶ ¬main ∧ ¬state
~~~

**范围**　同样处理是另一项前提。两牌同样可靠，凯特所掌握的可靠性证据也一样，作者据此要求一致。看清两块牌上的字样仍在证据中。

## 从街牌的字样推出所在位置

[第九章第 242–244 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=252>)

> antecedently believe they are correct

凯特还能不能凭看清的文字推出自己在 State 街，取决于如何采信这一处的街牌。韦瑟森说，若据此作推断，就得先相信这里的街牌指示得对。这同一份信任也会使她相信自己在 Main 街，与此时须复核的设定冲突。论证用到的来源范围正是这两块街牌。

### 4328

推论　[`signsAsReasons`](../../PhilosophyLean/RelativityBooks.lean#L4302)

若要接受身在 State 街须信这组街牌或另有来源，信牌又会使她接受身在 Main 街，而后一项不能接受，则接受 State 须另有来源。没有别的来源时也不能接受 State。

~~~text
∀(main, state, trust, other : Prop) . (state ⟶ trust ∨ other) ⟶ (trust ⟶ main) ⟶ ¬main ⟶ (state ⟶ other) ∧ (¬other ⟶ ¬state)
~~~

**范围**　这里检验从牌上文字往位置推的途径，承认看清字样仍可作证据。

## 同一本书中记载和推测的用途

[第九章第 243–244 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=253>)

> other, more speculative, parts

第 244 页谈到方法如何划分。书中有些部分能直接给出关于世界的证据。推测较多的部分先能证明作者有这样的说法，进而才间接支持关于世界的判断。这说明信任书面证言可以涉及多种具体用法。作者在下段把挫败效应的推广限定于探究者知道自己有哪些证据、又知道两项证据完全相同之时。

### 4329

例证　[`usesOfWrittenTestimony`](../../PhilosophyLean/RelativityBooks.lean#L4311)

同一类阅读方法下，记载直接给出关于世界的证据，推测的段落只直接给出作者这样说的证据。若在这些材料中后者能间接支持关于世界的判断，推测部分仍有这种作用。只按这一粗分的方法，给不出各段的直接作用。

~~~text
∀(T, M : 𝒰) (record, conjecture : T) (method : T → M) (directWorld, directReport, indirectWorld : T → Prop) . method(record) = method(conjecture) ⟶ directWorld(record) ⟶ ¬directWorld(conjecture) ⟶ directReport(conjecture) ⟶ (∀(t : T) . directReport(t) ⟶ indirectWorld(t)) ⟶ indirectWorld(conjecture) ∧ ¬(∃(rule : M → Prop) . ∀(t : T) . directWorld(t) ↔ rule(method(t)))
~~~

**范围**　由作者所说得到间接支持是这里对所论材料的条件。凯特对这两块街牌的处理同样取决于来源的具体范围。

## 已知前提的证据地位对进一步推断的影响

[第九章第 236–237、244–246 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=254>)

> if they had A as evidence

范特尔和麦格拉思用一条反事实条件来说明哪一方面构成阻碍。若其他相关因素不变，改变这方面就能改变结果，便足以这样说。第 245 页中段有一句把证据与知识的位置倒置，印成 merely evidence and not knowledge。前文说近处的规律已经知道，却尚未成为证据，后文又说如果 A 成为证据就可以推 B。这里依这两处相合的说明理解。

### 4330

例证　[`no_feedback`](../../PhilosophyLean/RelativityBooks.lean#L778)

把一步以内可推出的判断记为知识，把以可能出错为由的批评限于更远的判断，就满足相应的知识规范。借 r＋1 推至 r＋2 另受限制。增加一英里观察以后，这项限制消失。

~~~text
∀(r : ℕ) . RespectsIRT(projection(r), infer(r)) ∧ restricted(projection(r), r + 2, r + 1) ∧ ¬restricted(projection(r + 1), r + 2, r + 1)
~~~

**范围**　这是检验两项要求能够并存的模型。对重复外推的批评依据仍要回到原有材料能支持多远。

## 法律未撤销与行为违法的理由

[第九章第 236–237、244–246 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=255>)

> the ground or explanation

书中举了一项已经通过的法律。若法院判它无效，或后来立法废止它，这一行为便不会违法。说明行为何以违法，援引已通过的法律和行为如何触犯它就已足够。回到归纳，新增观察会使第二步获准。韦瑟森仍把原来的错误解释为拿同一份材料重复外推，援用第 237 页的原则。他所承诺的免受批评限于以已知前提可能有误或使用它太冒险为理由的批评。

### 4331

推论　[`counterfactualAndGround`](../../PhilosophyLean/RelativityBooks.lean#L4327)

原先可推 r＋1。借此再推至 r＋2 受到批评，但批评的理由没有落在所用前提可能出错上。实际观察推进一英里后，该步不再受批评。

~~~text
∀(r : ℕ) . infer(r, r + 1) ∧ Challenge(projection(r), r + 2, r + 1) ∧ ¬risky(projection(r), r + 2, r + 1) ∧ ¬Challenge(projection(r + 1), r + 2, r + 1)
~~~

**范围**　书中说中间项在某种意义上仍有风险。这里的 risky 指以风险为由的批评。法律例说明的是作者何以拒绝单凭反事实差异认定批评的根据。

## 卢平照密码打开手机

[第十章第 247 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=256>)

> deliberately unlock the phone

手指恰好按出 220348，与知道密码后照着输入，可以是同样的身体动作。韦瑟森说知识使卢平能有意地解锁手机，把这点接到正理派以合理行动的可能性回应怀疑论的做法。注 1 用有方法来解释这里所说的能。下式把方法写成照掌握的信息选定一次输入，检验信息须能区分到什么程度。

### 4332

例证　[`enteringThePasscode`](../../PhilosophyLean/RelativityBooks.lean#L4353)

若 220348 与另一个不同密码给出同一信号，仍可以恰好输入 220348，却没有一种按这信号行事的方法能在两种情形中都输对。若能读出密码本身，就有相应的方法。

~~~text
∀(S : 𝒰) (signal : ℕ → S) (other : ℕ) . other ≠ 220348 ⟶ signal(220348) = signal(other) ⟶ (∃(a : ℕ) . a = 220348) ∧ ¬(∃(method : S → ℕ) . method(signal(220348)) = 220348 ∧ method(signal(other)) = other) ∧ canSelect(λ(w : ℕ) . w, Eq)
~~~

**范围**　把密码作自然数处理，检验一次输入。是否知道、是否有意照此行事以及行动何以合理，仍由正文说明。

### 4333

推论　[`informationNeeded`](../../PhilosophyLean/RelativityBooks.lean#L4362)

每种状态下成功都只许匹配该状态的行动，且有据所收信号必成的方法，则给同一信号的两个状态必相同。

~~~text
∀(W, S : 𝒰) (signal : W → S) (success : W → W → Prop) . (∀(a, w : W) . success(a, w) ⟶ a = w) ⟶ canSelect(signal, success) ⟶ (∀(x, y : W) . signal(x) = signal(y) ⟶ x = y)
~~~

**范围**　若几种情况共用一种成功操作，就无需逐一辨认它们。信息可分辨也还不是知识的充分条件。

## 以知识为据形成行动意图

[第十章第 247–248 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=257>)

> Means-End Rationality

第十章开头，卢平知道手机的密码，能有意地打开它。侥幸按对键也有一样的手部动作。这里知识所带来的能力在于，照已知的方法做成这件事。第 248 页把应当追求的目的写进手段与目的的原则。若行动者知道某项行动是唯一手段，又知道它确能达到目的，就应当有做它的意图。

### 4334

推论　[`meansAndIntention`](../../PhilosophyLean/RelativityBooks.lean#L791)

若目的应当追求，能合用的两项前提一项保证达成目的只能做甲，一项保证做甲就成，则有一张非空许可表，甲是其上唯一处处成功的手段。若依这样的表应当形成采用唯一有效手段的意图，就应当有做甲的意图。

~~~text
∀(W, Act : 𝒰) (a : Act) (success : Act → W → Prop) (ok : (W → Prop) → Prop) (p, q : W → Prop) (shouldAim : Prop) (oughtIntend : Act → Prop) . shouldAim ⟶ JointUse(ok, p, q) ⟶ (∀(w : W) . p(w) ⟶ (∀(b : Act) . success(b, w) ⟶ b = a)) ⟶ (∀(w : W) . q(w) ⟶ success(a, w)) ⟶ (∀(d : W → Prop) (x : Act) . shouldAim ⟶ ok(d) ⟶ (∃(w : W) . d(w)) ⟶ Achieves(success, d, x) ⟶ (∀(b : Act) . Achieves(success, d, b) ⟶ b = x) ⟶ oughtIntend(x)) ⟶ (∃(d : W → Prop) . ok(d) ∧ (∃(w : W) . d(w)) ∧ Achieves(success, d, a) ∧ (∀(b : Act) . Achieves(success, d, b) ⟶ b = a)) ∧ oughtIntend(a)
~~~

**范围**　把知道两项的作用落实为合用许可。手段的唯一性从表内得出，应形成意图这一步明用实践规范。

## 严格支配中的情形划分

[第十章第 248–249 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=257>)

> Strict Dominance Reasoning

行动者要从 A 和 B 里择一。他知道所分各项恰有一项实现，做哪个行动不影响实现的是哪一项，而且每一项下 A 都比 B 好。韦瑟森据此说他应偏好 A。第 249 页注 2 说明博弈论会反复用到这样的原则。

### 4335

推论　[`partitionAndPreference`](../../PhilosophyLean/RelativityBooks.lean#L810)

若须在甲乙间选择，可合用的前提保证各情形落在所列的一格且所落格不因行动而变，又保证该格下甲优于乙，就有一张非空许可表上甲逐列严格胜乙。若按这种严格支配应当偏好胜出者，就应当偏好甲。

~~~text
∀(W, Act, I : 𝒰) (a, b : Act) (t : Table(Act, W)) (ok : (W → Prop) → Prop) (p, q : W → Prop) (cell : Act → W → I) (listed : I → Prop) (choosing, oughtPreferA : Prop) . choosing ⟶ JointUse(ok, p, q) ⟶ (∀(w : W) . p(w) ⟶ listed(cell(a, w)) ∧ cell(a, w) = cell(b, w)) ⟶ (∀(w : W) . q(w) ⟶ (∀(i : I) . listed(i) ⟶ cell(a, w) = i ⟶ cell(b, w) = i ⟶ t(b, w) < t(a, w))) ⟶ (∀(d : W → Prop) . choosing ⟶ ok(d) ⟶ (∃(w : W) . d(w)) ⟶ StrictlyBeats(t, d, a, b) ⟶ oughtPreferA) ⟶ (∃(d : W → Prop) . ok(d) ∧ (∃(w : W) . d(w)) ∧ StrictlyBeats(t, d, a, b)) ∧ oughtPreferA
~~~

**范围**　函数给每种行动和情形指定一格。两行动下格子相同另列为条件。所知之事可以合用，以及怎样从严格支配得到规范判断，都明列在前提中。

## 支配推理在选址表里连续用两次

[第四章第 95–98 页，参见第十章第 248–249 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=258>)

> iterate principles like this

第 249 页注 2 提到博弈中的反复运用。回到第 95 至 98 页的冰淇淋车，先看五列，再看内三列。两车都可按所知缩小表的范围，也都遵守严格支配规则时，所选须在中央。下面另算一种只在每列都至少多卖两份时才排除选址的办法，用来检查第二次推理需要多精确。

### 4336

推论　[`both_at_centre`](../../PhilosophyLean/RelativityBooks.lean#L825)

若凡已知的范围都获准使用，已知对手只在内侧，又准用全部位置，且两车的选址在每一许可范围内都不受严格支配，则两车都取中央，即书中第 3 位（Lean 编号 2）。

~~~text
∀(a, b : Spot) (knows, ok : (Spot → Prop) → Prop) . KAE(knows, ok) ⟶ knows(inner) ⟶ ok(λ(x : Spot) . ⊤) ⟶ (∀(d : Spot → Prop) . ok(d) ⟶ Undominated(sales, d, a) ∧ Undominated(sales, d, b)) ⟶ a = 2 ∧ b = 2
~~~

**范围**　程序让两车共用知识和许可条件。各自如何知道对方不取端点，须回看第四章的推理。

### 4338

例证　[`oneSaleInTheSecondTable`](../../PhilosophyLean/RelativityBooks.lean#L4385)

若要各列都至少多卖两份才排除一个选址，全表上恰好留下内三处。只看内三列时仍留下三处。按严格支配检查内三列则只留中央一处。

~~~text
∀(a : Spot) . (avoidsLargeLoss(λ(_w : Spot) . ⊤, a) ↔ inner(a)) ∧ (avoidsLargeLoss(inner, a) ↔ inner(a)) ∧ (Undominated(sales, inner, a) ↔ a = 2)
~~~

**范围**　这是以表 4.2、4.3 补算的容差。第二轮中央比相邻两处有时只多卖一份。书中编号三在程序中是二。

## 说话者的用途和行动者应做的事

[第十章第 248–250 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=258>)

> for one’s own purposes

韦瑟森承认，参照说话者的用途，可以说明知识断言的界限为何落在这里。要用这些断言表述手段与目的、严格支配两条原则时，行动者自己的需要又会起作用。改用行动者能否如实自称知道，会把说某种语言的条件带进行动原则。书中限定的是这条保留知识不随行动者关切而变的论证，其他支持语境主义的理由留待另论。

### 4337

推论　[`ascriptionAcrossStrengths`](../../PhilosophyLean/RelativityBooks.lean#L4371)

把证据强度和所需强度都写成自然数。凡够说话者使用的证据都够行动者使用，恰在行动者的要求不高于说话者时。若说话者要求较低，就有达到说话者所需而未达到行动者所需的强度。

~~~text
∀(speaker, actor : ℕ) . ((∀(strength : ℕ) . speaker ≤ strength ⟶ actor ≤ strength) ↔ actor ≤ speaker) ∧ (speaker < actor ⟶ (∃(strength : ℕ) . speaker ≤ strength ∧ ¬actor ≤ strength))
~~~

**范围**　这个数值模型只检查强度条件。书中另有对自我归知和把语言写进实践原则的讨论。

## 所从事和应当从事的探究

[第五章第 145–151 页，参见第十章第 250–251 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=260>)

> should be, engaged in

结尾回顾第三章两类不相干的题目、第五章重查和第六章几乎分不清的选项。第 251 页把主张收在要有多少证据才算知道，取决于正在以及应当从事的探究。第五章的核查义务说明，应当从事而实际未做的事也在范围内。如果该查而把正要核实的事先作定论，恰会引来以可能出错为理由的批评。

### 4339

推论　[`dutyAndKnowledge`](../../PhilosophyLean/RelativityBooks.lean#L4393)

设在原有探究中，使用 p 免受可能出错这项批评。再加一项这样的核查，合并后仍免受该批评恰在没有这项核查义务时。若确有义务，遵守所述知识规范就不能把 p 算作已知。

~~~text
∀(i : Inquiry(𝔹, 𝟙)) . Immune(i, ⋆) ⟶ (∀(check : Prop) . (Immune(unite(i, moralInquiry(check)), ⋆) ↔ ¬check) ∧ (∀(k : 𝟙 → Prop) . RespectsIRT(unite(i, moralInquiry(check)), k) ⟶ check ⟶ ¬k(⋆)))
~~~

**范围**　这里的核查沿用第五章的设定，预先假定待查内容会引来风险批评。能否免受这类批评只是知识的一项必要条件。
