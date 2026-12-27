# 韦瑟森　逐条核读

[著述与体系](../../systems/Weatherson.md) · [总目](../README.md) · [数据](../readings/15-Weatherson.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 从已知的食材安排晚餐

[2024 年版，第一章第 7、12–14 页，注 5](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=16>)

> allergic to peanuts

韦瑟森从筹办晚餐写起。菜橱里有什么，客人爱吃什么，通常已够作为出发点。牵涉花生过敏，有把握仍可能须先问清。他经由亚当森和加内里谈及正理派对怀疑论的答复，再区分探究的起点、对象和目的。

### 4111

推论　[`action_witness`](../../PhilosophyLean/RelativityBooks.lean#L1058)

只要确有理性行动，每项理性行动又至少依据一件已知之事，就有已知之事。

~~~text
∀(A, P : 𝒰) (rational : A → Prop) (based : A → P → Prop) (knows : P → Prop) . (∃(a : A) . rational(a)) ⟶ (∀(a : A) . rational(a) ⟶ (∃(p : P) . based(a, p) ∧ knows(p))) ⟶ (∃(p : P) . knows(p))
~~~

**范围**　这是韦瑟森抽出的论式。选出支持该行动的知识之后，尚未考察它在别项探究中的相关性。

### 4110

推论　[`no_fixed_threshold`](../../PhilosophyLean/RelativityBooks.lean#L344)

若两次把握相同，初次知道、后来不知，就没有一个固定下限，能让这两次的知识归属都等价于把握达标。

~~~text
∀(k₁, k₂ : Prop) (c₁, c₂ : ℕ) . k₁ ⟶ ¬k₂ ⟶ c₁ = c₂ ⟶ ¬(∃(t : ℕ) . (k₁ ↔ t ≤ c₁) ∧ (k₂ ↔ t ≤ c₂))
~~~

**范围**　知识变化在这里已给定。第二章另用阿妮莎的选择来论证这种变化。

## 核实消息与精确估计

[第一章第 19–20 页，参第 7、14 页与 §4.5 第 104 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=28>)

> cost of checking

可以随手核实会改变直接采用消息的得失。另一种牵动知识的探究是精确评定证据支持度。以下把「可以因这个起点使探究冒错而批评它」具体化，再采用知识须免于此项批评的必要条件。

### 4112

例证　[`affordable_check`](../../PhilosophyLean/RelativityBooks.lean#L1024)

真假权重为 n 比 1，n 为正，错一次损失 n 加 2。花 2 核实，直接采用消息免于这项批评。只花 1 就能核实，则在给定规范下不能说知道。

~~~text
∀(n : ℕ) . 0 < n ⟶ (∀(k : 𝟙 → Prop) . RespectsIRT(checkingInquiry(n, n + 2, 1), k) ⟶ Immune(checkingInquiry(n, n + 2, 2), ⋆) ∧ ¬k(⋆))
~~~

**范围**　假定核实能消除错误、无论真假都收费。n 等于 1 时，花 2 核实与直接作答恰好打平。

### 4113

推论　[`no_uniform_sufficiency`](../../PhilosophyLean/RelativityBooks.lean#L1037)

这组廉价核实的情形若都满足上述规范，就找不到一个自然数下限，超过或达到它的真假权比一概足以保证知识。

~~~text
∀(k : ℕ → 𝟙 → Prop) . (∀(n : ℕ) . RespectsIRT(checkingInquiry(n, n + 2, 1), k(n))) ⟶ ¬(∃(t : ℕ) . ∀(n : ℕ) . t ≤ n ⟶ k(n, ⋆))
~~~

**范围**　给下限 t，取 n 为 t 加 1，错误代价也跟着提高。量化范围内没有绝对确定的情形。

### 4114

推论　[`precision_reopens`](../../PhilosophyLean/RelativityBooks.lean#L1051)

赞成和反对 p 的权重 a、b 都为正，预取 p 会把应答的 a/(a+b) 变成 1。按此偏差即可批评起点的规范，主体不知 p。

~~~text
∀(yes, no : ℕ) . 0 < yes ⟶ 0 < no ⟶ (∀(k : 𝟙 → Prop) . RespectsIRT(exactSupport(yes, no), k) ⟶ ¬k(⋆))
~~~

**范围**　交叉相乘精确比值。若任务只求约数，须另定允许的误差。

## 阿妮莎读到的年份和游戏中的选择

[§§2.1–2.2 第 25–33 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=34>)

> Battle of Agincourt

红字说二加二等于四，蓝字说阿金库尔战役在 1415 年。选一种颜色，答对真假就得 50 美元。韦瑟森追问阿妮莎先前读史时是否知道年份、选蓝真是否合理、作此选择时是否还知道年份，并把分类扩展到一批相似案例。

### 4115

例证　[`anisa_risk`](../../PhilosophyLean/RelativityBooks.lean#L382)

实际两句都真，蓝真与红真各得 50。固定红句为真，红真逐列不差于蓝真，蓝句为假那列严格较好。

~~~text
prize(blueTrue, ⟨true, true⟩) = 50 ∧ prize(redTrue, ⟨true, true⟩) = 50 ∧ WeaklyBeats(prize, redFixed, redTrue, blueTrue)
~~~

**范围**　把史书出错留作一列，才有严格胜出的见证。

### 4343

推论　[`beaten_not_best`](../../PhilosophyLean/RelativityBooks.lean#L366)

甲弱支配乙，则乙无法在每一保留列上都至少同所有其他选项一样好。

~~~text
∀(W, Act : 𝒰) (t : Table(Act, W)) (d : W → Prop) (a, b : Act) . WeaklyBeats(t, d, a, b) ⟶ ¬Best(t, d, b)
~~~

**范围**　只用甲胜出的那一列即可排除逐列最优。由此到理性评价还须选择规范。

### 4116

概念与条件　[`anisa_families`](../../PhilosophyLean/RelativityBooks.lean#L1066)

依第 32 页的次序，初不知归怀疑论，初知且选择合理归认识主义。初知而选择不合理的，现已不知归实用主义，仍知归正统说。

~~~text
∀(home, reasonable, game : Prop) . ¬home ∨ home ∧ reasonable ∨ home ∧ ¬reasonable ∧ ¬game ∨ home ∧ ¬reasonable ∧ game
~~~

**范围**　第二个分支到合理性为止。第 30 页介绍的典型认识主义还主张现仍知。

### 4117

概念与条件　[`hero_families`](../../PhilosophyLean/RelativityBooks.lean#L1079)

一般初知时，凡初知者冒险都合理就落入第二支。若有不合理的，其中只消一例因得到选项而失知就入第三支，一例也没有则入第四支。其余即连一般初知也不接受的第一支。

~~~text
∀(C : 𝒰) (usually : Prop) (home, reasonable, lost : C → Prop) . ¬usually ∨ usually ∧ (∀(c : C) . home(c) ⟶ reasonable(c)) ∨ usually ∧ (∃(c : C) . home(c) ∧ ¬reasonable(c) ∧ lost(c)) ∨ usually ∧ (∃(c : C) . home(c) ∧ ¬reasonable(c)) ∧ (∀(c : C) . home(c) ⟶ ¬reasonable(c) ⟶ ¬lost(c))
~~~

**范围**　「一般」单列成命题。四类穷尽只给出分类，兴趣相对论在第三类中仍有同类方案。

## 查马里的两次回答

[§2.3.1 第 34–38 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=44>)

> Chamari

查马里说出年份，又以年份可能不对解释拒赌。原对话末尾她同意把两句连在一起。改写的对话把赌错的后果放在中途说明，牵涉她怎样看待先前说过的话。

### 4118

推论　[`chamariJoint`](../../PhilosophyLean/RelativityBooks.lean#L1339)

若知道就可负责地报年份，也确可承认出错风险。若两种答复可以合成一项负责的答复，而报年份的答复都不能同时承认这种风险，就得放弃仍知的判断。

~~~text
∀(R : 𝒰) (date, risk : R → Prop) (knows : Prop) . (knows ⟶ (∃(r : R) . date(r))) ⟶ (∃(r : R) . risk(r)) ⟶ (∀(x, y : R) . date(x) ⟶ risk(y) ⟶ (∃(z : R) . date(z) ∧ risk(z))) ⟶ (∀(r : R) . date(r) ⟶ ¬risk(r)) ⟶ ¬knows
~~~

**范围**　合成原则只要求另有答复兼具两项内容。两个单独的许可还不够。

### 4119

例证　[`chamariSeparate`](../../PhilosophyLean/RelativityBooks.lean#L1351)

两种答复各承载一项内容，各自都能给出，又彼此排斥。这个安排恰好使合成原则失败。

~~~text
∃(date, risk : 𝔹 → Prop) . (∃(r : 𝔹) . date(r)) ∧ (∃(r : 𝔹) . risk(r)) ∧ (∀(r : 𝔹) . date(r) ⟶ ¬risk(r)) ∧ ¬(∀(x, y : 𝔹) . date(x) ⟶ risk(y) ⟶ (∃(z : 𝔹) . date(z) ∧ risk(z)))
~~~

**范围**　要用它解释原对话，仍须处理查马里亲口接受合说这一步。

## 规则的可靠性与算错的一列

[§§2.3.2–2.3.3 第 39–43 页，注 4、5](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=52>)

> Thirteen times seventeen

若用比知识更强的把握解释红真何以独胜，连游戏规则会兑现也须过关。若按概率排选项，蓝字换成较难却同样为真的算式，概率为零的一列是否仍能影响抉择便有了分量。

### 4120

校读　[`strongerTest`](../../PhilosophyLean/RelativityBooks.lean#L1366)

若红真得奖达到强标准须规则可靠过关，规则过关又保证年份过关，两者合起来足使蓝真得奖过关，则红过关而蓝未过关不可能。

~~~text
∀(rules, history, redWin, blueWin : Prop) . (redWin ⟶ rules) ⟶ (rules ⟶ history) ⟶ (rules ⟶ history ⟶ blueWin) ⟶ ¬(redWin ∧ ¬blueWin) ∧ (redWin ⟶ ¬(¬blueWin))
~~~

**范围**　第 41 页第 2 项本身含否定。按正文论意要排除第 1、2 项同真，印本所说第 1 真而第 2 假却容许两边都过关。

### 4121

例证　[`nullColumnTie`](../../PhilosophyLean/RelativityBooks.lean#L1376)

固定红真，给蓝假列零权重，红真与蓝真加权同分。保留这列时红真仍弱支配蓝真，蓝真达不到逐列最优。删去这列后蓝真也逐列最优。

~~~text
∀(n : ℕ) . [value : Pair → ℕ ≔ λ(a : Pair) . n · prize(a, ⟨true, true⟩) + 0 · prize(a, ⟨true, false⟩)] value(redTrue) = value(blueTrue) ∧ WeaklyBeats(prize, redFixed, redTrue, blueTrue) ∧ ¬Best(prize, redFixed, blueTrue) ∧ Best(prize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), blueTrue)
~~~

**范围**　表中两列均可作为审议的表征。算术出错能否这样列入，正是应用时要交代的地方。

## 蓝句作为基本理由的条件

[§§2.3.4、2.6 第 44–45、51 页，参第 100、217–218、233、238–240 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=53>)

> Parveen

帕尔温看见貌似拉胡尔的身影。若拉胡尔在餐馆这一日常推理的起点在游戏中仍属证据，便可据此删列。以下把蓝句当作待考的内容，接上第四章的选择规范和第九章关于基本理由的讨论。

### 4122

推论　[`blueBasicLimit`](../../PhilosophyLean/RelativityBooks.lean#L1389)

若基本的已知项进入证据，证据许可排除反例，在许可表上逐列最优的选项都合理，而在固定红真的表上受弱支配的选项都不合理，则蓝句不属证据。保留知识就须放弃其基本地位，保留基本地位就须放弃知识。

~~~text
∀(evidence, knows, basic, allowed : (Pair → Prop) → Prop) (rational : Pair → Prop) . (∀(p : Pair → Prop) . knows(p) ⟶ basic(p) ⟶ evidence(p)) ⟶ (∀(p : Pair → Prop) . evidence(p) ⟶ permitsExclusion(allowed, p)) ⟶ (∀(d : Pair → Prop) (a : Pair) . allowed(d) ⟶ Best(prize, d, a) ⟶ rational(a)) ⟶ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rational(b)) ⟶ ¬evidence(blueFixed) ∧ (knows(blueFixed) ⟶ ¬basic(blueFixed)) ∧ (basic(blueFixed) ⟶ ¬knows(blueFixed))
~~~

**范围**　论证只用知识且基本才进入证据的方向。「基本」能否随探究改变，直接影响失知的结论。

### 4125

反例　[`varyingBasis`](../../PhilosophyLean/RelativityBooks.lean#L1403)

可使知识在红蓝均真的实际情形全为真，蓝句一直为已知，起初基本，入局后不再基本。局内一项命题已知且基本，当且仅当有一张非空许可表只留它为真的列。每张许可表上逐列最优的选项都合理。在这组安排中，选红真合理，选蓝真不合理。

~~~text
∃(k : (Pair → Prop) → Prop) (basic : 𝔹 → (Pair → Prop) → Prop) (allowed : (Pair → Prop) → Prop) (rat : Pair → Prop) . (∀(p : Pair → Prop) . k(p) ⟶ p(⟨true, true⟩)) ∧ k(blueFixed) ∧ basic(false, blueFixed) ∧ ¬basic(true, blueFixed) ∧ (∀(p : Pair → Prop) . k(p) ∧ basic(true, p) ↔ permitsExclusion(allowed, p)) ∧ (∀(d : Pair → Prop) (a : Pair) . allowed(d) ⟶ Best(prize, d, a) ⟶ rat(a)) ∧ rat(redTrue) ∧ ¬rat(blueTrue)
~~~

**范围**　这个见证只对游戏给出排除许可的双向条件，显示该条件与知识保持相容。

## 达尔娅查日期的费用

[§2.4 第 46–48 页，表 2.1](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=57>)

> checking Google

达尔娅自己说出 1914 年 6 月 28 日，答对得 50，答错一无所获。搜索后得 50 减查询费。相对安全选项，直接作答的增益是省下的费用，损失是放弃的净收入。

### 4344

辅助引理　[`extend_scale`](../../PhilosophyLean/RelativityBooks.lean#L394)

权重乘已经放大 n 倍的单位收益，等于先加权再放大 n 倍。

~~~text
∀(x, y, n : ℕ) . x · (y · n) = (x · y) · n
~~~

**范围**　这里用自然数乘法结合律，对收益和损失分别算。

### 4345

辅助引理　[`positive_scale`](../../PhilosophyLean/RelativityBooks.lean#L400)

同乘正整数，乘积严格较小当且仅当原数严格较小。

~~~text
∀(x, y, n : ℕ) . 0 < n ⟶ (x · n < y · n ↔ x < y)
~~~

**范围**　若乘数为零，原先的严格差别会消失。

### 4123

推论　[`scale_invariant`](../../PhilosophyLean/RelativityBooks.lean#L404)

权重不动，增益和损失同乘正整数，直接冒险严格占优的判定不变。

~~~text
∀(w, l, g, d, k : ℕ) . 0 < k ⟶ (worth(w, l, g · k, d · k) ↔ worth(w, l, g, d))
~~~

**范围**　固定了效用比例。若金钱与效用关系改变，还须重算增益和损失。

### 4124

例证　[`checking_price`](../../PhilosophyLean/RelativityBooks.lean#L411)

胜负权重 99 比 1，损失固定为 100，获胜省 2 时值得冒险，省 1 时不值得。

~~~text
worth(99, 1, 2, 100) ∧ ¬worth(99, 1, 1, 100)
~~~

**范围**　这是固定损失的插例。表 2.1 的净损失会随费用一起变动。

### 4126

校读　[`darjaPrice`](../../PhilosophyLean/RelativityBooks.lean#L1419)

按表 2.1，答对、答错权重各为 n、m，费用 c 在 0 到 50 之间。直接答严格较好恰在 50n 大于 (n+m)(50−c) 时。相等恰好是加权增益与加权损失打平。

~~~text
∀(n, m, cost : ℕ) . cost ≤ 50 ⟶ (worth(n, m, cost, 50 ∸ cost) ↔ (n + m) · (50 ∸ cost) < n · 50) ∧ (m · (50 ∸ cost) = n · cost ↔ (n + m) · (50 ∸ cost) = n · 50)
~~~

**范围**　书页 47 的严格不等式检验严格胜出。若把相等也算最大化，平局时仍能选直接答。

## 归知者和当事人关心的题目

[§2.7.1 第 52–53 页，注 11](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=61>)

> principle B

甲说乙知道 p。原则 A 查甲关心的题目，原则 B 查乙关心的题目。两条都看乙的理性答复在加上 p 后会不会变。韦瑟森接受 B，对 A 保留判断。

### 4127

概念与条件　[`twoInterests`](../../PhilosophyLean/RelativityBooks.lean#L1431)

甲乙各自关心的所有题目上答复都不变，等价于两人的题目合在一起逐题都不变。

~~~text
∀(Q : 𝒰) (a, b, stable : Q → Prop) . (∀(q : Q) . a(q) ⟶ stable(q)) ∧ (∀(q : Q) . b(q) ⟶ stable(q)) ↔ (∀(q : Q) . a(q) ∨ b(q) ⟶ stable(q))
~~~

**范围**　共用了一套题目标识。注 11 特别提到涉及自身行动的问题未必能直接跨人对应。

### 4128

例证　[`splitInterests`](../../PhilosophyLean/RelativityBooks.lean#L1440)

两人各关心不同一题，可以只通过任意一方的检验，也能两题都通过。

~~~text
[check : 𝔹 → (𝔹 → Prop) → Prop ≔ λ(who : 𝔹) (stable : 𝔹 → Prop) . ∀(q : 𝔹) . q = who ⟶ stable(q)] (∀(who : 𝔹) . ∃(s : 𝔹 → Prop) . check(who, s) ∧ ¬check(notᵦ(who), s)) ∧ (∃(s : 𝔹 → Prop) . check(true, s) ∧ check(false, s))
~~~

**范围**　模型分别赋予各题答复稳定性，展示两个必要条件可以并存。

## 地图的用途与实际采用的地图

[§§3.1–3.3 第 55–62 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=70>)

> Melways

这里的相信是推理时取为已定。地图的用处取决于行程，预测电价下限的效应要看研究所求与商店签长期合约的打算。斯塔比偏偏走到哪里都沿用同一本地图。

### 4130

例证　[`combinedInterestsCanSwitch`](../../PhilosophyLean/RelativityBooks.lean#L1889)

理论和实践关切各自单独出现时都不用细图，合在一起才用。

~~~text
¬detailedMap(true, false) ∧ ¬detailedMap(false, true) ∧ detailedMap(true, true)
~~~

**范围**　取两种条件的合取为启用标准，示出关切可以合起来起作用。书中还涉及各有多强。

### 4131

推论　[`stubbornNormMetaphysicsSeparate`](../../PhilosophyLean/RelativityBooks.lean#L1905)

两项任务所宜的图不同，始终用同一图便不能处处合宜，实际用图也找不到一次随任务而变。

~~~text
∀(I, M : 𝒰) (recommended : I → M) (i, j : I) (m : M) . recommended(i) ≠ recommended(j) ⟶ ¬FollowsMapNorm(recommended, λ(x : I) . m) ∧ ¬InterestSensitiveMap(λ(x : I) . m)
~~~

**范围**　这是对顽固用图者的判断。作者在正常情形下还考虑换图的可逆性、可预料性与情绪表现。

## 红袜队两次夺冠与下注的理由

[§3.4 第 62–65 页，表 3.1，参 §3.1 第 55–58 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=71>)

> Boston Red Sox

A 押红袜队今年夺冠得 50，B 押今年冠军和 2004 年相同得 60。萨利把当年红袜队获胜作为已定事实写进每列。麦克还盘算记错年份的可能性。两人最后都要 B。

### 4129

校读　[`sameChoiceDifferentRoutes`](../../PhilosophyLean/RelativityBooks.lean#L1873)

固定往届冠军后，B 在本季两种结果上弱支配 A。给本季夺冠任何正权重，B 的加权收益也较大。

~~~text
∀(wins : ℕ) . 0 < wins ⟶ WeaklyBeats(redSoxBet, λ(x : 𝔹) . ⊤, true, false) ∧ weightedRedSoxBet(wins, false) < weightedRedSoxBet(wins, true)
~~~

**范围**　两种算法都已把往届结果固定。要表示麦克的顾虑，还须让 2004 年谁获胜也能变。

### 4132

例证　[`sullyTakesHistoryGiven`](../../PhilosophyLean/RelativityBooks.lean#L1926)

萨利的表保留本季胜、负两列，两列都认定 2004 年胜，本季胜而往届未胜的一列被排除。往届夺冠满足取为已定和相关条件问题两项要求。

~~~text
Given(sullyMind, λ(w : Pair) . π₂(w) = true) ∧ columns(sullyMind, ⋆, ⟨true, true⟩) ∧ columns(sullyMind, ⋆, ⟨false, true⟩) ∧ ¬columns(sullyMind, ⋆, ⟨true, false⟩) ∧ BeliefConditions(sullyMind, λ(w : Pair) . π₂(w) = true)
~~~

**范围**　第一项要求有某个使用支配推理的非空表各列都认定此事。第二项在此由恒定的答复标记保证。

## 取为已定的题目与当前关切

[§3.5 第 66–69 页，参第 65、70、74–75 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=78>)

> Conditional Questions

埃尔温因年份可能有误不肯下注。假定年份无误再问他，作答方式会变。韦瑟森要求当前关心的问题在加进所信内容前后答复和根据相同，简称 RCQ。它与某次支配推理中取为已定的条件 Given 合用，还要考虑主体及内容是否具备形成信念的资格。

### 4346

辅助引理　[`blue_best_assuming_date`](../../PhilosophyLean/RelativityBooks.lean#L446)

确定蓝句为真，蓝真在所有余列都能与任意选项比而不输。

~~~text
Best(prize, blueFixed, blueTrue)
~~~

**范围**　只需固定蓝句，算术句怎样取值都不影响这笔奖金。

### 4139

反例　[`given_insufficient`](../../PhilosophyLean/RelativityBooks.lean#L452)

另有一题的支配推理把蓝句为真（阿金库尔战役发生于 1415 年）取作已定，故蓝句满足 Given，却不满足两项信念条件的合取。

~~~text
Given(gameMind, blueFixed) ∧ ¬BeliefConditions(gameMind, blueFixed)
~~~

**范围**　在所关心的红蓝题上，选蓝真在固定红真的表中未能逐列最优，换成固定蓝真的表便能，故 RCQ 失败。若在红真表内再加蓝真删列，蓝真同样达到逐列最优。

### 4133

反例　[`relevantQuestionsNotUnrestricted`](../../PhilosophyLean/RelativityBooks.lean#L1952)

当前关心的唯一一道题答复不变，另一题改变，两项信念条件照样满足。

~~~text
BeliefConditions(selectiveQuestionMind, λ(x : 𝟙) . ⊤) ∧ ¬(∀(q : 𝔹) . plain(selectiveQuestionMind, q) = supposing(selectiveQuestionMind, λ(x : 𝟙) . ⊤, q))
~~~

**范围**　把所有可能问题都纳入检验会排除这个例子。答复以符号记录，未拆出理由。

### 4134

推论　[`oneMoreQuestion`](../../PhilosophyLean/RelativityBooks.lean#L2686)

已有信念、主体与内容合格，且两时都采用书中信念方案。只新增一道关心的题，保住信念恰当且仅当该题加条件前后答法相同。

~~~text
∀(Q, W, R : 𝒰) (capable, expressible, before, after : Prop) (d : Dispositions(Q, W, R)) (p : W → Prop) (q : Q) . BeliefProposal(capable, expressible, before, d, p) ⟶ BeliefProposal(capable, expressible, after, alsoAsk(d, q), p) ⟶ capable ⟶ expressible ⟶ before ⟶ (after ↔ plain(d, q) = supposing(d, p, q))
~~~

**范围**　支配推理所用的表和答题倾向保持不变。充分方向动用了作者对两项合用的提议。

## 问开赛时间、咖啡店和买哪盒蛋

[§3.6 第 70–75 页，注 8–12，另见 §§6.2–6.4 第 158–162 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=81>)

> coffee in Melbourne

问开赛时间可以只求大约几点，列披头士成员通常要列全，在墨尔本找好咖啡往往只需一处。哪些答复算解决了题目，还受探究目的影响。买鸡蛋时，可以已经看清哪些都能买，却还没定下买哪盒。

### 4135

推论　[`precisionAndStability`](../../PhilosophyLean/RelativityBooks.lean#L2706)

细答一致，照同一函数粗分仍一致。第 3 和第 5 分钟分属同一十分钟区间，粗答一致却可有两种细答。

~~~text
∀(R, A : 𝒰) (coarsen : A → R) (x, y : A) . (x = y ⟶ coarsen(x) = coarsen(y)) ∧ (∃(a, b : ℕ) . a ≠ b ∧ a / 10 = b / 10)
~~~

**范围**　函数得把细答的相应部分一起带入粗答。若另考作答理由，时间数值本身就不够。

### 4136

概念与条件　[`singleAnswer`](../../PhilosophyLean/RelativityBooks.lean#L2718)

有两个相异的合格项，只报其中指定的一项便符合至少报一个的要求，达不到报全的要求。

~~~text
∀(A : 𝒰) (fits : A → Prop) (x, y : A) . fits(x) ⟶ fits(y) ⟶ y ≠ x ⟶ NamesSome(fits, λ(z : A) . z = x) ∧ ¬NamesAll(fits, λ(z : A) . z = x)
~~~

**范围**　列全与举一是在给定合格项后检验，同一句问话究竟要哪一种还看语境。

### 4137

例证　[`choiceRequiresMore`](../../PhilosophyLean/RelativityBooks.lean#L2728)

两盒都可买，未选时仍未决定，选其中任一盒便可定下来。找不到一盒使所有准买的都只能是它。

~~~text
∀(A : 𝒰) (can : A → Prop) (x, y : A) . can(x) ⟶ can(y) ⟶ x ≠ y ⟶ ¬SettledChoice(can, none) ∧ SettledChoice(can, some(x)) ∧ SettledChoice(can, some(y)) ∧ ¬(∃(z : A) . ∀(a : A) . can(a) ⟶ a = z)
~~~

**范围**　「决定」要求已经指明一项获准的选择。这里没有给候选项另排效用次序。

### 4138

概念与条件　[`conditionAsGiven`](../../PhilosophyLean/RelativityBooks.lean#L2742)

实情是病人患肝炎，若审议仍容许未患病的情形，病情就没有定下来。限制到患病情形后它才定下，实际一例也留下。

~~~text
∀(W : 𝒰) (p : W → Prop) (actual, other : W) . p(actual) ⟶ ¬p(other) ⟶ p(actual) ∧ ¬FixedIn(λ(x : W) . ⊤, p) ∧ FixedIn(λ(w : W) . ⊤ ∧ p(w), p) ∧ ⊤ ∧ p(actual)
~~~

**范围**　书中给定诊断的医嘱用于后一种审议。症状混杂时先作检查仍属前一种。

## 旧方案的概率门槛与溪畔的骰子

[§§3.7–3.7.2 第 75–78 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=86>)

> watching the ripples

旧方案查把握是否过半，再查若干条件下的数量答复。溪畔看水波时，骰子是一至四点的概率有三分之二，预取此事不改变眼下的回答。新方案还要看有没有会把点数范围固定下来的支配推理。

### 4140

推论　[`oldNullCase`](../../PhilosophyLean/RelativityBooks.lean#L2755)

若对每个真背景和每个计入的题目，加入 p 前后答复相同，且 no 小于 yes，那么任给的背景 empty 只要为真，各计入题目的答复在加入 p 前后就相同。

~~~text
∀(Q, R, T : 𝒰) (truth : T → Prop) (count : Q → Prop) (keep, add : T → Q → R) (yes, no : ℕ) (empty : T) . OldTest(truth, count, keep, add, yes, no) ⟶ truth(empty) ⟶ (∀(q : Q) . count(q) ⟶ keep(empty, q) = add(empty, q))
~~~

**范围**　证明只用所选背景为真。把它读成空背景，还须看答复函数如何解释这个参数。

### 4141

推论　[`falseGiven`](../../PhilosophyLean/RelativityBooks.lean#L2763)

若 p 被取为已定而在实况为假，至少有一张采用支配推理的非空表漏掉实况。

~~~text
∀(Q, W, R : 𝒰) (d : Dispositions(Q, W, R)) (p : W → Prop) (actual : W) . Given(d, p) ⟶ ¬p(actual) ⟶ (∃(q : Q) . invokesDominance(d, q) ∧ (∃(w : W) . columns(d, q, w)) ∧ ¬columns(d, q, actual))
~~~

**范围**　能否据此批评这次推理，取决于实际可能的选项是否都应保留。

### 4142

例证　[`omittedActual`](../../PhilosophyLean/RelativityBooks.lean#L2771)

只留第一列，甲严格胜乙。实况若是第二列，甲反会少得，合看两列甲也不弱支配乙。

~~~text
StrictlyBeats(matchValue, λ(w : 𝔹) . w = true, true, false) ∧ matchValue(true, false) < matchValue(false, false) ∧ ¬WeaklyBeats(matchValue, λ(x : 𝔹) . ⊤, true, false)
~~~

**范围**　每列给与它匹配的一项 1 分。由漏列到实况吃亏是可发生的后果。

### 4356

辅助引理　[`noGivenIfOpen`](../../PhilosophyLean/RelativityBooks.lean#L2782)

若每个用到支配推理的问题都保留至少一个 p 为假的情形，Given 就不成立。

~~~text
∀(Q, W, R : 𝒰) (d : Dispositions(Q, W, R)) (p : W → Prop) . (∀(q : Q) . invokesDominance(d, q) ⟶ (∃(w : W) . columns(d, q, w) ∧ ¬p(w))) ⟶ ¬Given(d, p)
~~~

**范围**　只检查眼前溪畔的一题，尚不足覆盖其余可能用到的表。

### 4143

例证　[`dieTest`](../../PhilosophyLean/RelativityBooks.lean#L2796)

六面骰的前四面与后两面权重为 4 比 2。溪畔答复恒定，旧检验与 RCQ 都过关，Given 却失败。

~~~text
OldTest(λ(x : 𝟙) . ⊤, interested(byTheStream), λ(x : 𝟙) . plain(byTheStream), λ(x : 𝟙) . supposing(byTheStream, λ(w : Fin(6)) . val(w) < 4), 4, 2) ∧ RCQ(byTheStream, λ(w : Fin(6)) . val(w) < 4) ∧ ¬Given(byTheStream, λ(w : Fin(6)) . val(w) < 4)
~~~

**范围**　模型只容纳一道题，它的表保留六面。书中的倾向判断还须推广到其他题。

## 附加题与两罐鹰嘴豆

[§§3.7.3–3.7.4 第 78–80 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=89>)

> can of chickpeas

阿妮莎可答一道已知答案的附加题拿 100。红蓝之间如何排名未必进入这次选择。大卫购物时两罐鹰嘴豆过期的机会相同，预取一罐没过期会怎样影响另一罐的估价，取决于两罐怎样一起出问题。

### 4144

例证　[`fiveWay`](../../PhilosophyLean/RelativityBooks.lean#L2810)

附加题在每列都严格胜出。固定红真时红真弱支配蓝真，再固定蓝真就失去这项优势。

~~~text
(∀(a : Pair) . StrictlyBeats(fivePrizes, λ(x : Pair) . ⊤, none, some(a))) ∧ WeaklyBeats(prize, redFixed, redTrue, blueTrue) ∧ ¬WeaklyBeats(prize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), redTrue, blueTrue)
~~~

**范围**　最高奖的选择始终一样。是否在意另外两项之间的比较还须单说。

### 4145

推论　[`chickpeaGap`](../../PhilosophyLean/RelativityBooks.lean#L2830)

两罐都好、仅第一好、仅第二好、都坏的权重依次是 a、b、b、c，好胜于坏。起先两罐同分，预取第一罐好后它严格领先恰在 b 为正时。

~~~text
∀(a, b, c, h, l : ℕ) . l < h ⟶ firstScore(a, b, c, h, l) = secondScore(a, b, c, h, l) ∧ (a · h + b · l < a · h + b · h ↔ 0 < b)
~~~

**范围**　作条件期望解释还要 a+b 为正。胜出的关键是仅第一罐好的情形仍有正权重。

### 4146

反例　[`cansExpireTogether`](../../PhilosophyLean/RelativityBooks.lean#L2843)

两罐都好、都坏各有正权重 a、c，另两种情形权重为零，好的得分 h 严格高于坏的得分 l。则 a+0 与 0+c 均为正，两罐事先同分。以第一罐好为已知时，a·h+0·l 不低于 a·h+0·h。

~~~text
∀(a, c, h, l : ℕ) . 0 < a ⟶ 0 < c ⟶ l < h ⟶ 0 < a + 0 ∧ 0 < 0 + c ∧ firstScore(a, 0, c, h, l) = secondScore(a, 0, c, h, l) ∧ ¬(a · h + 0 · l < a · h + 0 · h)
~~~

**范围**　两者同有风险并不保证一罐没过期时另一罐还有风险。

## 红球、必然与零权重列

[§3.7.5 第 81–83 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=91>)

> Ramsey test

书中用拉姆齐检验讨论给定一个条件后怎样理解「必然」。只在原先的判断上加条件，与先删去黄球再重新判定颜色，会给出不同结果。随后作者把这个区别带到弱支配。

### 4147

概念与条件　[`modalUpdate`](../../PhilosophyLean/RelativityBooks.lean#L2855)

有红球的情形。在每个这样的情形，依原来的整个范围说必为红仍不成立。只在红球范围内重算就成立。

~~~text
(∃(w : 𝔹) . redMarble(w)) ∧ (∀(w : 𝔹) . redMarble(w) ⟶ ¬FixedIn(λ(x : 𝔹) . ⊤, redMarble)) ∧ FixedIn(redMarble, redMarble)
~~~

**范围**　「必」在这里指所用范围内处处成立。两个范围都非空。

### 4148

校读　[`fullWeightNotEnough`](../../PhilosophyLean/RelativityBooks.lean#L2876)

取 p 就是 q。两项加权同分，零权重的非 q 列却让甲独胜，加上 p 就失去这点。模型满足 Given，RCQ 失败。

~~~text
zeroWeightScore(true) = zeroWeightScore(false) ∧ Given(modalMind, λ(w : 𝔹) . w = true) ∧ ¬RCQ(modalMind, λ(w : 𝔹) . w = true)
~~~

**范围**　底层只有一道题，Given 所读的表仅收 q，未加条件的答复却另用全表。补证 fullWeight 让每题都从自己的原表删列，另设一题供 Given 作证。

## 伦齐的四格与斯特拉的赌注

[§3.8 第 84–87 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=95>)

> Stella

伦齐多算了与收益无关的 q，把表分成四格，实际还在盘算 q 会不会假。斯特拉极有把握钢比泡沫塑料结实，却不愿拿性命赌一便士。韦瑟森据此讨论罗斯和施罗德提出的默认推理倾向与信念稳定性。

### 4149

推论　[`renziRefinement`](../../PhilosophyLean/RelativityBooks.lean#L2893)

若非 q 原有的总权重 b+d 为正，则按 q 细分再合并，分别给 p 与非 p 收益 u 与 v 所算的总收益不变。把非 q 的权重改为零后，「它有无正权重」的答复便变了。

~~~text
∀(a, b, c, d, u, v : ℕ) . 0 < b + d ⟶ (a · u + b · u) + (c · v + d · v) = (a + b) · u + (c + d) · v ∧ decide(0 < b + d) ≠ decide(0 < 0)
~~~

**范围**　这是比较中间判断。只有当伦齐确实在意该项时，这个变化才触及 RCQ。

### 4150

推论　[`stellaAttends`](../../PhilosophyLean/RelativityBooks.lean#L2908)

若斯特拉确实考虑净得一便士，接受赌约条件，偏好白得一便士，又按第 3、5 项形成判断并采取行动，那么拒赌排除了她仍相信钢更结实。

~~~text
∀(s, r, c, g, p, t : Prop) . c ⟶ r ⟶ (s ⟶ r ⟶ c ⟶ g) ⟶ p ⟶ (g ⟶ p ⟶ t) ⟶ ¬t ⟶ ¬s
~~~

**范围**　用到的两条推理都只针对这笔赌约。另一次没有赌约时信念如何，还要另给事实。

### 4151

校读　[`stellaMissingPremise`](../../PhilosophyLean/RelativityBooks.lean#L2912)

书页 86 所列六项可同时成立，取她既没考虑也不信会白得一便士即可。六项若全真，她一定没作这项考虑。

~~~text
Stella(⊤, ⊤, ⊥, ⊥, ⊤, ⊥) ∧ (∀(s, r, c, g, p, t : Prop) . Stella(s, r, c, g, p, t) ⟶ ¬c)
~~~

**范围**　第 3 项把实际考虑写在前件里。知道赌约内容是否就算已考虑净收益，关系到书中不相容的判断。

## 信念正确与取作前提合宜

[第四章第 89–90 页，参第 110–111 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=98>)

> correctly believed

第三章从作答方式说明相信，第四章转向什么能正当地取为已定。作者暂放下由正确信念直接过渡的捷径，先看实践审议怎样列出可能的情形。

### 4152

反例　[`correctBeliefGap`](../../PhilosophyLean/RelativityBooks.lean#L2921)

可以使知识成立、知识要求正确信念、相信便取为已定全都成立，却不给这次取为已定以正当性。

~~~text
∃(know, believe, correctBelief, take, correctTaking : Prop) . know ∧ (believe ⟶ take) ∧ (know ⟶ believe ∧ correctBelief) ∧ ¬correctTaking
~~~

**范围**　「信得对」和「用作前提合宜」分列成命题。由前者过渡到后者须交代正确性怎样传过去。

## 拉格纳乘车的表和列法

[§4.1 第 90–94 页，表 4.1](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=99>)

> Ragnar

拉格纳在步行与乘公交间作决定。晴雨的概率、各格效用以外，决策表还可能漏列、多列、分得过粗或过细。作者尤其关心哪种情形可以排除。

### 4153

推论　[`ragnarThreshold`](../../PhilosophyLean/RelativityBooks.lean#L2931)

雨、干燥的权重为 r、d，乘车得分较高恰在 d 小于 3r 时。雨占四成，步行和乘车的加权和各为 30、36。雨占两成，步行较高。

~~~text
∀(r, d : ℕ) . (walkScore(r, d) < busScore(r, d) ↔ d < r · 3) ∧ (walkScore(4, 6) = 30 ∧ busScore(4, 6) = 36) ∧ busScore(2, 8) < walkScore(2, 8)
~~~

**范围**　权重之和取 10，除后才是书中的 3 和 3.6。用哪组权重还得看证据。

### 4154

例证　[`rangeAndGrain`](../../PhilosophyLean/RelativityBooks.lean#L2947)

两项都收入，却把本应分开的合成一格，范围对而划分过粗。只收入一项也能使已收部分划分得当，却漏了另一项。

~~~text
(ExactRange(λ(x : 𝔹) . ⊤, λ(x : 𝔹) . ⊤) ∧ ¬ExactGrain(λ(x : 𝔹) . ⊤, Eq, λ(x, x′ : 𝔹) . ⊤)) ∧ ¬ExactRange(λ(x : 𝔹) . ⊤, λ(a : 𝔹) . a = true) ∧ ExactGrain(λ(a : 𝔹) . a = true, Eq, Eq)
~~~

**范围**　划分检验只比较已表征的项目。是否有理由删项须单独判。

## 两辆冰淇淋车的选址

[§4.2 第 94–98 页，表 4.2、4.3](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=104>)

> seven locations

两辆车同时在海滩选址，顾客去较近的车。第 95 页把地点数写作七，却编号 1 至 5。以下依两张表和十位顾客取五处，程序用 0 至 4，正文沿用书中编号。作者把逐次剔除所需的知识同删列许可联系起来。

### 4155

例证　[`first_deletion`](../../PhilosophyLean/RelativityBooks.lean#L471)

按书中第 1 至第 5 位编号（在 Lean 中各减 1），面对对方任意选址，选第 2 位总胜第 1 位，第 4 位总胜第 5 位。此时第 3 位还不能处处胜第 2 位。

~~~text
StrictlyBeats(sales, λ(x : Spot) . ⊤, 1, 0) ∧ StrictlyBeats(sales, λ(x : Spot) . ⊤, 3, 4) ∧ ¬StrictlyBeats(sales, λ(x : Spot) . ⊤, 2, 1)
~~~

**范围**　第一轮只得到端点受严格支配。表内销量比较可直接按五列逐格检查。

### 4347

推论　[`second_deletion`](../../PhilosophyLean/RelativityBooks.lean#L478)

若对方只可能选内侧三处，书中第 3 位（Lean 编号 2）便在每一列严格胜过另两处内侧位置。

~~~text
∀(a : Spot) . inner(a) ⟶ a ≠ 2 ⟶ StrictlyBeats(sales, inner, 2, a)
~~~

**范围**　把对方在端点的可能性删去后，比较所据的列已变。

### 4156

推论　[`centre_only`](../../PhilosophyLean/RelativityBooks.lean#L486)

同一位置若在全表和内三列表中都不受严格支配，只可能是书中第 3 位（Lean 编号 2）。

~~~text
∀(a : Spot) . Undominated(sales, λ(x : Spot) . ⊤, a) ⟶ Undominated(sales, inner, a) ⟶ a = 2
~~~

**范围**　这是必要性。下一组构造直接核对 3 在这两张表上都能通过。

### 4157

推论　[`local_centre`](../../PhilosophyLean/RelativityBooks.lean#L1098)

若全表获准，且有一张非空许可表只保留内侧位置，选择在每张许可表上都不受严格支配，那么只能选书中第 3 位（Lean 从 0 起算，a = 2）。

~~~text
∀(allowed : (Spot → Prop) → Prop) (a : Spot) . allowed(λ(x : Spot) . ⊤) ⟶ permitsExclusion(allowed, inner) ⟶ (∀(d : Spot → Prop) . allowed(d) ⟶ Undominated(sales, d, a)) ⟶ a = 2
~~~

**范围**　只保留内侧中的一部分也行，逐列严格占优会沿删列保留。此处直接给出许可，尚未从相互知识推出。

### 4158

反例　[`local_not_general`](../../PhilosophyLean/RelativityBooks.lean#L1109)

实况取书中第 3 位（Lean 编号 2）。可以使所有已知项都在此为真，已知对方在内侧，且获准使用一张非空的只含内侧位置的表。全表也获准，第 3 位在一切许可表中都不受严格支配，但至少有一个已知项无法依许可删去所有与它不相容的列而留下非空表。

~~~text
∃(knows, allowed : (Spot → Prop) → Prop) . (∀(p : Spot → Prop) . knows(p) ⟶ p(2)) ∧ knows(inner) ∧ permitsExclusion(allowed, inner) ∧ allowed(λ(x : Spot) . ⊤) ∧ (∀(d : Spot → Prop) . allowed(d) ⟶ Undominated(sales, d, 2)) ∧ ¬KAE(knows, permitsExclusion(allowed))
~~~

**范围**　证明取在书中第 2、3 位同真的命题为已知项，只许可全表和内三列表。已知对方不在第 4 位，却没有一张许可表能删掉第 4 位。

## 证据允许删列的方向

[§4.3.2 第 100–101 页，参 §4.4 第 102 页与 §§9.6–9.7 第 233、238–239 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=109>)

> Evidence Allows Exclusion

书中考虑凭证据排除可能性的方案 EAE。为对照知识允许删列的原则 KAE，把排除对象读成与所持内容不相容的可能性。即使证据都属知识，取消删列许可首先触及的仍是它能否充当证据。

### 4159

反例　[`evidence_direction`](../../PhilosophyLean/RelativityBooks.lean#L1139)

让证据和许可都限于读书时，知识则两时都有。证据蕴涵知识、证据与许可等价都满足，游戏中没有许可仍保留知识。

~~~text
∃(evidence, knows, permits : 𝔹 → Prop) . evidence(false) ∧ (∀(c : 𝔹) . evidence(c) ⟶ knows(c)) ∧ (∀(c : 𝔹) . evidence(c) ↔ permits(c)) ∧ ¬permits(true) ∧ knows(false) ∧ knows(true)
~~~

**范围**　第 100 页由此推兴趣相对性。若特指知识归属变化，尚须别的根据。

### 4162

概念与条件　[`supportRule`](../../PhilosophyLean/RelativityBooks.lean#L1155)

只准一张含实况的表，p 在全表都真，恰好等价于存在非空许可表能删尽 p 的反例。

~~~text
∀(s : Pair → Prop) . s(⟨true, true⟩) ⟶ (∀(p : Pair → Prop) . supportAt(s, p) ↔ permitsExclusion(λ(d : Pair → Prop) . d = s, p))
~~~

**范围**　实况保证非空，唯一许可域让两边的量词落在同一张表上。

### 4163

反例　[`evidenceGame`](../../PhilosophyLean/RelativityBooks.lean#L1165)

可安排知识、许可表与合理选择，使已知项在红蓝俱真的实际处全真。固定红真各列上恒真的命题都已知，且这些命题恰是某张非空许可表能只留下其真列的命题。许可表上的逐列最优项皆合理，固定红真时受弱支配者皆不合理。选红真合理、选蓝真不合理。蓝句为真（阿金库尔战役发生于 1415 年）已知，却未在固定红真各列上恒真。

~~~text
∃(k, d : (Pair → Prop) → Prop) (rat : Pair → Prop) . (∀(p : Pair → Prop) . k(p) ⟶ p(⟨true, true⟩)) ∧ k(blueFixed) ∧ (∀(p : Pair → Prop) . supportAt(redFixed, p) ⟶ k(p)) ∧ (∀(p : Pair → Prop) . supportAt(redFixed, p) ↔ permitsExclusion(d, p)) ∧ (∀(u : Pair → Prop) (a : Pair) . d(u) ⟶ Best(prize, u, a) ⟶ rat(a)) ∧ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rat(b)) ∧ rat(redTrue) ∧ ¬rat(blueTrue) ∧ ¬supportAt(redFixed, blueFixed)
~~~

**范围**　这里把固定红真各列上处处为真的条件当作证据。为举出实例，证明取实际真项一概已知，只许可固定红真的一张表。命题要求其中的知识符合事实，未要求实际的每个真项都已知。

## 根据知识删列再看蓝真

[§4.4 第 102–103 页，表 4.4](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=111>)

> Table 4.4

阿妮莎若把年份当作已定，蓝真在剩下每列都获最高奖。第 102 页还列算术句为假的情形，因而蓝真会有严格胜过红真的一列。要冲击蓝真不合理的判断，只须得到它可选。

### 4160

推论　[`loses_date`](../../PhilosophyLean/RelativityBooks.lean#L504)

若已知命题的整个真域都能作表，许可表上逐列最优的选项都合理，同时在固定红真的表上受弱支配的选项都不合理，就不能在局中知道蓝句为真。这里蓝句是「阿金库尔战役发生于 1415 年」。

~~~text
∀(knows, ok : (Pair → Prop) → Prop) (rational : Pair → Prop) . KAE(knows, ok) ⟶ (∀(d : Pair → Prop) (a : Pair) . ok(d) ⟶ Best(prize, d, a) ⟶ rational(a)) ⟶ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rational(b)) ⟶ ¬knows(blueFixed)
~~~

**范围**　这里把 KAE 的许可具体读成能用整个真域。两条规范分别施于许可表和原比较表。

### 4161

推论　[`loses_date_by_witness`](../../PhilosophyLean/RelativityBooks.lean#L1128)

若每一所知命题都有一张非空许可表只留它为真的列，在任一许可表上逐列最优的选项都合理，而在固定红真的表上受弱支配的选项都不合理，就不能在局中知道蓝句为真。这里蓝句说阿金库尔战役发生于 1415 年。

~~~text
∀(knows, allowed : (Pair → Prop) → Prop) (rational : Pair → Prop) . KAE(knows, permitsExclusion(allowed)) ⟶ (∀(d : Pair → Prop) (a : Pair) . allowed(d) ⟶ Best(prize, d, a) ⟶ rational(a)) ⟶ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rational(b)) ⟶ ¬knows(blueFixed)
~~~

**范围**　蓝真在任何只留年份正确的表上都逐列最优。算术错误列也删掉，推理仍成立。

### 4164

推论　[`game_refutes_fixed_boundary`](../../PhilosophyLean/RelativityBooks.lean#L513)

若在家读史时知道蓝色所定的年份，局中凡已知范围都可用，在任一许可范围处处最佳的行动都算理性，在红色固定的范围受弱支配的行动一律不理性，那么对两时共用的任何自然数把握值 c，都没有一个自然数下限 t，使两时各自知道该年份都恰等于 t ≤ c。

~~~text
∀(home, game, ok : (Pair → Prop) → Prop) (rational : Pair → Prop) . home(blueFixed) ⟶ KAE(game, ok) ⟶ (∀(d : Pair → Prop) (a : Pair) . ok(d) ⟶ Best(prize, d, a) ⟶ rational(a)) ⟶ (∀(a, b : Pair) . WeaklyBeats(prize, redFixed, a, b) ⟶ ¬rational(b)) ⟶ (∀(c : ℕ) . ¬(∃(t : ℕ) . (home(blueFixed) ↔ t ≤ c) ∧ (game(blueFixed) ↔ t ≤ c)))
~~~

**范围**　这里证明游戏一侧的失知。原先的知识和把握不变仍由案例提供。

## 艾达看见足球入网

[§4.5 第 108–111 页，注 10–11](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=118>)

> Ada

艾达由球入网且未判违规认定进球，进而断定在踢比赛。拍电影也能呈现眼前的一幕。若「进球」的认定已借助正在比赛，最后一步便不能独立证成比赛。书中由这类推理上的限制厘清对前提的批评。

### 4165

例证　[`adaPresupposition`](../../PhilosophyLean/RelativityBooks.lean#L1457)

按模型，有进球就有比赛，入网情节加比赛足以判进球。两种情形可有同一入网情节却只有一种算进球，单凭这一情节无法一贯辨出比赛。

~~~text
(∀(w : Pair) . adaGoal(w) ⟶ π₂(w) = true) ∧ (∀(w : Pair) . π₁(w) = true ⟶ π₂(w) = true ⟶ adaGoal(w)) ∧ (∃(u, v : Pair) . π₁(u) = true ∧ π₁(v) = true ∧ adaGoal(u) ∧ ¬adaGoal(v)) ∧ ¬(∃(read : 𝔹 → 𝔹) . ∀(w : Pair) . π₁(w) = true ⟶ read(π₁(w)) = π₂(w))
~~~

**范围**　可见情节压成一个标记，另有根据知道在比赛的可能性留着。

### 4348

推论　[`single_objection`](../../PhilosophyLean/RelativityBooks.lean#L547)

若知识必须在正在进行或应当进行的每项探究中免于「它可能是假」的批评，只须有一项这样的探究使 p 受到该批评，就不能知道 p。

~~~text
∀(Q, P : 𝒰) (i : Inquiry(Q, P)) (knows : P → Prop) . RespectsIRT(i, knows) ⟶ (∀(q : Q) (p : P) . Live(i, q) ⟶ risky(i, q, p) ⟶ ¬knows(p))
~~~

**范围**　批评指因可能出错而不宜作起点。艾达的推理可能有循环，单凭循环还不属此项。

## 玛吉特的同分与合取

[§4.6.1 第 113–116 页，参 §6.1](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=122>)

> Margit

玛吉特面对两个支持度相等的历史句。逐项预取会打破平局，合起来预取又是平局。原先得检查证据是否均衡，预取合取之后这步省去。书中据此考察对答复方式的要求同单前提闭包的关系。

### 4168

例证　[`margitSymmetry`](../../PhilosophyLean/RelativityBooks.lean#L1470)

两句同真权重 n，仅一句真各为 m，均正。起先各得 n+m，预取任一句便同 n 比而胜，预取两句则各得 n。两次平局的结果相同，方法标记不同。

~~~text
∀(n, m : ℕ) . 0 < n ⟶ 0 < m ⟶ ([red : ℕ ≔ n + m] [blue : ℕ ≔ n + m] red = blue ∧ n < red ∧ n < blue ∧ π₁(tieAnswer(compareRisk, red, n)) = false ∧ π₁(tieAnswer(compareRisk, n, blue)) = false ∧ π₁(tieAnswer(compareRisk, red, blue)) = π₁(tieAnswer(takeAsFixed, n, n)) ∧ tieAnswer(compareRisk, red, blue) ≠ tieAnswer(takeAsFixed, n, n) ∧ 0 < n)
~~~

**范围**　各次只在同一条件内省略公共分母。方法区别由比较风险和取为已定两种标记给出。

## 莫滕同时使用两条史实

[§§4.6.2–4.7 第 116–123 页，参第 111–112 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=126>)

> Morten

莫滕的蓝句合说两件史实，红句仍是算术。单用一条史实还要冒另一条出错的险。两条一起预取便能保证蓝真拿到最高奖。作者在此区分各自获准与合在一起获准。

### 4166

反例　[`individual_not_collective`](../../PhilosophyLean/RelativityBooks.lean#L525)

两项能够同真，各自的真域都获准用作表，却可以没有一张许可表同时固定二者。

~~~text
∃(ok : (Pair → Prop) → Prop) . ok(redFixed) ∧ ok(blueFixed) ∧ (∃(w : Pair) . redFixed(w) ∧ blueFixed(w)) ∧ ¬UsableTogether(ok, redFixed, blueFixed)
~~~

**范围**　只给两张表许可，各留着另一项的反例。实况相容仍不能替代共同许可。

### 4167

推论　[`shared_table_closed`](../../PhilosophyLean/RelativityBooks.lean#L535)

若已有一张许可表同时固定两项，二者逐列蕴涵的结论也在某张许可表上处处成立。

~~~text
∀(W : 𝒰) (ok : (W → Prop) → Prop) (p, q, r : W → Prop) . UsableTogether(ok, p, q) ⟶ (∀(w : W) . p(w) ⟶ q(w) ⟶ r(w)) ⟶ (∃(d : W → Prop) . ok(d) ∧ (∀(w : W) . d(w) ⟶ r(w)))
~~~

**范围**　直接复用原表。形式定义没有要求表非空，结论也只到表上成立。

### 4169

校读　[`mortenChoice`](../../PhilosophyLean/RelativityBooks.lean#L1491)

算术固定为真，单独预取任一史实，红真仍弱支配蓝真。两条都预取，蓝真和红真都逐列最优。

~~~text
WeaklyBeats(mortenPrize, redFixed, redTrue, blueTrue) ∧ WeaklyBeats(mortenPrize, blueFixed, redTrue, blueTrue) ∧ Best(mortenPrize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), blueTrue) ∧ Best(mortenPrize, λ(w : Pair) . redFixed(w) ∧ blueFixed(w), redTrue)
~~~

**范围**　第 118 页还提蓝真弱支配红真。要有严格胜出的一列，须像表 4.4 那样容纳算术出错。

### 4170

推论　[`mortenLimit`](../../PhilosophyLean/RelativityBooks.lean#L1512)

若两项都知道就获准合用，获准表上的逐列最优者都合理，且蓝真不合理，则不能两项都知道。

~~~text
∀(ok : (Pair → Prop) → Prop) (rat : Pair → Prop) (ka, kb : Prop) . (ka ⟶ kb ⟶ UsableTogether(ok, redFixed, blueFixed)) ⟶ (∀(d : Pair → Prop) (a : Pair) . ok(d) ⟶ Best(mortenPrize, d, a) ⟶ rat(a)) ⟶ ¬rat(blueTrue) ⟶ ¬(ka ∧ kb)
~~~

**范围**　这个否定未指定失去哪项。第 123 页还讨论了证据强弱、次序和归属未定的情况。

## 弗洛里安校秤与核对报纸

[§§5.1.1–5.1.2 第 129–131 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=138>)

> Florian

弗洛里安用备用秤复核主秤。即使对主秤较有把握，备用秤在主秤失准时也许会显出差异。由赛果和报纸一贯的准确程度推测报道，跟实际翻开那份报纸，也有类似区别。

### 4171

例证　[`checkingScales`](../../PhilosophyLean/RelativityBooks.lean#L2969)

主副秤在实况同读数，主秤出故障时读数相异。用主秤读数和自身比不能区分这两种情况，跟副秤比就能。

~~~text
∀(W : 𝒰) (main, backup : W → ℕ) (actual, fault : W) . main(actual) = backup(actual) ⟶ main(fault) ≠ backup(fault) ⟶ ¬Distinguishes(λ(w : W) . main(w) = main(w), actual, fault) ∧ Distinguishes(λ(w : W) . main(w) = backup(w), actual, fault)
~~~

**范围**　所给故障会让两秤分歧。两秤一起偏移时，读数相同未必能检错。

### 4172

推论　[`reportsDiverge`](../../PhilosophyLean/RelativityBooks.lean#L2977)

若《卫报》两次报道相同而《泰晤士报》报道不同，就没有单靠前者能在全部情形还原后者的函数。

~~~text
∀(W, A : 𝒰) (source, target : W → A) (actual, other : W) . source(actual) = source(other) ⟶ target(actual) ≠ target(other) ⟶ ¬(∃(inferFrom : A → A) . ∀(w : W) . inferFrom(source(w)) = target(w))
~~~

**范围**　只检验固定还原的限度。通常报道都准，仍可在眼下有很好的推断根据。

### 4173

推论　[`checkRule`](../../PhilosophyLean/RelativityBooks.lean#L2985)

每次都查锁比先筛选再查更省，恰在多做的那些检查合计比筛选费用低时。

~~~text
∀(avoidable, necessary, inspect, screening : ℕ) . (avoidable + necessary) · inspect < screening + necessary · inspect ↔ avoidable · inspect < screening
~~~

**范围**　假定筛选能准确挑出必要的检查，且两种办法给这些检查付的费用相同。

## 拿得出的理由和另收证据

[§§5.1.5–5.1.7 第 133–136 页，参 §9.6](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=143>)

> Strevens

斯特雷文斯讨论用经验证据说服同行，韦瑟森又联系公共辩护。即使已经知道结论，还可能要找合用的理由，或把原先靠推论知道的一项补成可继续归纳的证据。

### 4174

反例　[`privateAndPublic`](../../PhilosophyLean/RelativityBooks.lean#L2997)

两位听者各接受一种不同的理由，各有合意的根据，却没有同一理由能为双方接受。

~~~text
(∀(a : 𝔹) . ∃(r : 𝔹) . a = r) ∧ ¬PublicGround(λ(a, r : 𝔹) . a = r)
~~~

**范围**　此处把公共性读作共用一项理由。书中借用的政治哲学类比还容许别种解释。

### 4175

例证　[`gatheringKnown`](../../PhilosophyLean/RelativityBooks.lean#L3005)

观察到 r 可推到 r+1，这时还没观察到后者。若想从它再推到 r+2，原来的限制要到实际观察 r+1 后才解除。

~~~text
∀(r : ℕ) . infer(r, r + 1) ∧ ¬observed(r, r + 1) ∧ restricted(projection(r), r + 2, r + 1) ∧ ¬restricted(projection(r + 1), r + 2, r + 1)
~~~

**范围**　推得的一步算知识，是第九章这个模型的约定。举例要说明另收证据对下一步的作用。

### 4176

推论　[`checkingDilemma`](../../PhilosophyLean/RelativityBooks.lean#L3025)

若只为重获知识时复查不合理，另有所求时合理复查又不会因前提可能为假而受批评，则没有兼具合理与这种风险的复查。

~~~text
∀(sole, rational, risky : Prop) (inst : Decidable(sole)) . (sole ⟶ ¬rational) ⟶ (¬sole ⟶ rational ⟶ ¬risky) ⟶ ¬(rational ∧ risky)
~~~

**范围**　两支各有实质前提。第五章还逐项检查探究对象是否相同、是否原已知道等疑虑。

## 复核程序对已知前提的限制

[§5.2 第 136–138 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=146>)

> epistemically risky

独立复核要求换一种办法。原来的结论若直接拿来作根据，便达不到这次复核所求的敏感性。韦瑟森在此收窄「可以用所知」的含义。

### 4177

例证　[`independent_check`](../../PhilosophyLean/RelativityBooks.lean#L584)

正在做一次复核，唯一的命题已知，又被复核程序禁用。只要它免于因可能为假而受的批评，知识的必要条件就仍满足。

~~~text
RespectsIRT(recheck, λ(x : 𝟙) . ⊤) ∧ Live(recheck, ⋆) ∧ restricted(recheck, ⋆, ⋆)
~~~

**范围**　程序限制和出错风险分别赋值，给出相容的一种安排。

### 4178

概念与条件　[`criticismUnderKnowledge`](../../PhilosophyLean/RelativityBooks.lean#L3015)

对已知项和相关探究，按知识规范，程序受限或前提可能有误这两类异议中，能成立的恰是程序限制。

~~~text
∀(A, R : 𝒰) (i : Inquiry(A, R)) (knows : R → Prop) . RespectsIRT(i, knows) ⟶ (∀(q : A) (p : R) . Live(i, q) ⟶ knows(p) ⟶ (Challenge(i, q, p) ↔ restricted(i, q, p)))
~~~

**范围**　异议在这里仅取这两种。内容无关也可能妨碍使用，未列入定义。

## 同侪异议和术前再读病历

[§§5.3–5.4 第 138–144 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=149>)

> Efrosyni

同侪提出不同结果，值得换个办法重查。埃弗罗西尼在得知异议之前已经用另一种方法核算过。布朗的手术例把早上的记忆同病历核对，后来若只是再读同样的病历，所得要看是否还有新的出错机会。

### 4179

例证　[`localPeak`](../../PhilosophyLean/RelativityBooks.lean#L3038)

三个状态依次给 1、0、2 分。从首项只能向邻位挪动时，变动只会更坏，放宽到第三项便能改善。

~~~text
(∀(j : ℕ) . j ≤ 1 ⟶ j ≠ 0 ⟶ standing(j) < standing(0)) ∧ standing(0) < standing(2)
~~~

**范围**　例子展示局部稳定与更远处的改善可以同时出现。怎样找得到更好的办法还需说明。

### 4180

概念与条件　[`efrosyni`](../../PhilosophyLean/RelativityBooks.lean#L3049)

只有一种方法做过，不能给每种已做的方法另找一种已做的方法。两种都做过便能互指。

~~~text
¬CheckedByAnother(λ(m : 𝔹) . m = false) ∧ CheckedByAnother(λ(x : 𝔹) . ⊤)
~~~

**范围**　程序检验了方法有别。两种算法仍可能共享使它们一起错的假定。

### 4181

推论　[`sameChart`](../../PhilosophyLean/RelativityBooks.lean#L3067)

每次读出的内容由同一个确定函数给出，任意相同正次数的重读记录在两种情形下相同，恰在单次读数相同时。

~~~text
∀(W, A : 𝒰) (read : W → A) (x, y : W) (n : ℕ) . repeated(read, n + 1, x) = repeated(read, n + 1, y) ↔ read(x) = read(y)
~~~

**范围**　第一次用病历校正记忆有新的来源。后续偶发的误读也不符合恒定复制假设。

## 救援、浏览动态与应做的核查

[§5.5 第 144–147 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=155>)

> rescue operation

后果由别人承担，或决策时一时忘了灾难后果，都会让本该做的核查落空。原书接着比较核查会耽误正在进行的救援，和只会耽误浏览社交平台这两种情形。

### 4182

推论　[`required_inquiry`](../../PhilosophyLean/RelativityBooks.lean#L552)

只要有应当进行的探究，在其中预取 p 会因 p 可能有误而受批评，知识规范便排除知道 p。

~~~text
∀(Q, P : 𝒰) (i : Inquiry(Q, P)) (knows : P → Prop) . RespectsIRT(i, knows) ⟶ (∀(q : Q) (p : P) . required(i, q) ⟶ risky(i, q, p) ⟶ ¬knows(p))
~~~

**范围**　「应当」本身足以让探究进入检验，主体是否已经动手不影响这一步。

### 4183

例证　[`rescueAndFeed`](../../PhilosophyLean/RelativityBooks.lean#L3085)

实际都未核查，只有核查这道题会使前提受到风险批评。这时免于批评恰好等于没有核查义务。

~~~text
∀(mustCheck : Prop) . Immune(moralInquiry(mustCheck), ⋆) ↔ ¬mustCheck
~~~

**范围**　把救援视为免除义务只能通过这一关。作者作正面归知还借助反怀疑论的前提。

## 托丽同时做的历史研究和报告的听众

[§5.6 第 147–152 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=157>)

> Hastings

托丽在日常研究中沿用黑斯廷斯战役的通常纪年 1066，同时研究可能晚一年的异状。韦瑟森把知识归于某时的主体，再合看她各项探究。她向同行报告时还须看在场听众凭她的证据能否知道。

### 4184

概念与条件　[`allCurrent`](../../PhilosophyLean/RelativityBooks.lean#L3103)

合并两组探究后免于风险批评，恰当且仅当分别在两组中都免于该批评。

~~~text
∀(A, R : 𝒰) (i, j : Inquiry(A, R)) (p : R) . Immune(unite(i, j), p) ↔ Immune(i, p) ∧ Immune(j, p)
~~~

**范围**　合并时把每项风险限在该组实际从事或应从事的题目中。没有这样的题目时，检验自动通过。

### 4185

例证　[`tori_concurrent`](../../PhilosophyLean/RelativityBooks.lean#L565)

只做日常研究时通常纪年通过这项检验。并做纪年研究，原工作本身仍不引起异议，但知识规范使她不能再算知道这一纪年。

~~~text
Immune(historian(false), ⋆) ∧ ¬risky(historian(true), false, ⋆) ∧ (∀(k : 𝟙 → Prop) . RespectsIRT(historian(true), k) ⟶ ¬k(⋆))
~~~

**范围**　取重查年代在进行、且预取答案会有风险为设定。单是另有一个研究项目还不够。

### 4186

例证　[`toriTestimony`](../../PhilosophyLean/RelativityBooks.lean#L3132)

在托丽同时追查纪年的安排中，若凡所知都须经得起当前各项探究，她就不知道这一纪年。另把证据设为只对普通听众充足，则听者全是普通听众时人人够用，纳入同样追查异常者就不再够所有人用。

~~~text
∀(knows : 𝟙 → Prop) . RespectsIRT(historian(true), knows) ⟶ ¬knows(⋆) ∧ EnoughFor(λ(a : 𝔹) . a = false, λ(a : 𝔹) . a = false) ∧ ¬EnoughFor(λ(x : 𝔹) . ⊤, λ(a : 𝔹) . a = false)
~~~

**范围**　两类听者所得是否充分另行给定。说者自己失知并不决定各听者的证据状况。

### 4187

推论　[`oneMoreListener`](../../PhilosophyLean/RelativityBooks.lean#L3120)

若原听众逐位都已有足够根据，加入一位之后能否仍满足全体要求，恰看新来者是否有足够根据。

~~~text
∀(A : 𝒰) (audience, enough : A → Prop) (newcomer : A) . EnoughFor(audience, enough) ⟶ (EnoughFor(λ(a : A) . audience(a) ∨ a = newcomer, enough) ↔ enough(newcomer))
~~~

**范围**　把原听众的根据保持不变。说者不知听者另有赌注，可能影响是否可责。

## 弗兰基面前的钞票

[§§6.1–6.2 第 153–159 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=164>)

> Frankie Lee

若把通常的知识条件补上一条「预取所知不改变相关偏好」，各张钞票同样可能为真又相互独立时，预取全真保留平局，单取一张为真却打破平局。书中由此追究这种版本的知识论会怎样处理合取。

### 4188

例证　[`conjunctionGap`](../../PhilosophyLean/RelativityBooks.lean#L3153)

设两张钞票原先同值 v，通常条件已满足，预取一张真会使该张估值升到 h＞v。只查是否仍同分，预取两张都真能过关，只预取第一张真便过不了关。对合取再查答复途径，也过不了关。

~~~text
∀(base : Prop) (v, h : ℕ) . base ⟶ v < h ⟶ verdict(base, v, h, h) ∧ ¬verdict(base, v, h, v) ∧ ¬sameRoute(base, v, h, h)
~~~

**范围**　原先就是平局，故只记是否同分已能看出偏好改变。这是对指定偏好检验的检查。

### 4191

概念与条件　[`banknotes`](../../PhilosophyLean/RelativityBooks.lean#L598)

两张从同得 v 变成同得更高的 h，平局不变，从比较风险变成预取全真，答法就变了。单改第一张会破平，若两次都径取一张，两个平局的记录又相同。

~~~text
∀(v, h : ℕ) . v < h ⟶ π₁(tieAnswer(compareRisk, v, v)) = π₁(tieAnswer(takeAsFixed, h, h)) ∧ tieAnswer(compareRisk, v, v) ≠ tieAnswer(takeAsFixed, h, h) ∧ π₁(tieAnswer(compareRisk, v, v)) ≠ π₁(tieAnswer(compareRisk, h, v)) ∧ tieAnswer(pick, v, v) = tieAnswer(pick, h, h)
~~~

**范围**　记录只收同分与否和方法类别。径取时具体拿哪张没有记入。

### 4189

推论　[`reachReverses`](../../PhilosophyLean/RelativityBooks.lean#L3162)

近钞伸手成本 r 小于远钞的 s，去掉单张伪钞风险的收益 g 又大于 s。初始、只定近钞为真以及两张都定真时近钞占优，仅定远钞真时远钞反超。

~~~text
∀(v, g, r, s : ℕ) . r < s ⟶ s < g ⟶ netBetter(v, r, v, s) ∧ netBetter(v + g, s, v, r) ∧ netBetter(v + g, r, v, s) ∧ netBetter(v + g, r, v + g, s)
~~~

**范围**　预取一张不改变另一张估值。反超其实只须 g 大于两种成本之差。

### 4190

例证　[`plasticNote`](../../PhilosophyLean/RelativityBooks.lean#L3173)

塑料钞一概算真，真钞较佳，纸钞有正权重为伪，塑料钞便在加权总分上胜出。预取纸钞为真就打平。

~~~text
∀(good, bad, h, l : ℕ) . 0 < bad ⟶ l < h ⟶ good · h + bad · l < good · h + bad · h ∧ ¬(good · h + bad · h < good · h + bad · h)
~~~

**范围**　可以选塑料钞使规避风险有了实际办法。由此到不知纸钞真，还要偏好与知识间的原则。

## 顺手拿一罐与继续搜寻

[§6.5 第 162–166 页，参 §§6.3–6.4](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=173>)

> roughly equidistant

大卫买鹰嘴豆，包装轻微褪色、凹痕、拿取距离都可能影响期望效用。书中问能否明知好几罐都准买，又坚持每种获准的购买都恰好达到最高期望值。随后转向择优本身的代价。

### 4192

推论　[`equalWhenPermitted`](../../PhilosophyLean/RelativityBooks.lean#L3184)

若许可的每项都达到最高期望值，任意两项同时获准便须精确同分。

~~~text
∀(A : 𝒰) (allowed : A → Prop) (u : A → ℕ) (x, y : A) . OnlyMax(allowed, u) ⟶ allowed(x) ⟶ allowed(y) ⟶ u(x) = u(y)
~~~

**范围**　用两项分别达到最大值便得等式。现实中平局的概率大小还取决于效用分布。

### 4193

概念与条件　[`searchTradeoff`](../../PhilosophyLean/RelativityBooks.lean#L3190)

继续搜寻得到的商品增益小于执行成本与事后心理成本之和，恰好使直接拿取的净值严格更高。

~~~text
∀(v, gain, c, h : ℕ) . netBetter(v, 0, v + gain, c + h) ↔ gain < c + h
~~~

**范围**　把几类代价折成可相加的单位，暂不计评估这些代价本身所耗的资源。

### 4194

反例　[`groupGapNotTreatment`](../../PhilosophyLean/RelativityBooks.lean#L3200)

择优组实际满意度 2，另一组 3。若各自改换策略都只有 1，观察到的组间差距仍在，两组改换却都会更差。

~~~text
satisfaction(true, true) < satisfaction(false, false) ∧ satisfaction(true, false) < satisfaction(true, true) ∧ satisfaction(false, true) < satisfaction(false, false)
~~~

**范围**　数值用来检查由组间比较推出干预后果的步骤。书中提到的实证研究未提供这张反事实表。

## 计算代价、人类和火星人的出发点

[§6.6 第 167–175 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=180>)

> Martian economists

若先算出是否值得多算，每层又要求上一层计算，审议会无穷倒退。书中用人类和火星人思考两种限制加入的次序，人类先考虑信息不全，火星人先考虑计算能力有限。

### 4195

推论　[`noPriorCalculationAtEveryLevel`](../../PhilosophyLean/RelativityBooks.lean#L3209)

若完成次序用自然数编号，不可能对每一层都让高一层的计算更早完成。

~~~text
∀(rank : ℕ → ℕ) . ¬(∀(n : ℕ) . rank(n + 1) < rank(n))
~~~

**范围**　要求实际先算完每层才会引出此序列。倾向或做法符合计入成本的解，无须逐层算过。

### 4196

概念与条件　[`twoLimitations`](../../PhilosophyLean/RelativityBooks.lean#L3224)

候选集合固定，把信息和计算限制各写成可行条件，先筛哪一项都保留同样的候选。

~~~text
∀(A : 𝒰) (i, f, menu : A → Prop) (a : A) . constrain(i, constrain(f, menu), a) ↔ constrain(f, constrain(i, menu), a)
~~~

**范围**　两项条件都不依赖上轮筛选结果。若限制使估值或可用信息本身改变，还得另外论证换序。

### 4197

反例　[`orderRequiresArgument`](../../PhilosophyLean/RelativityBooks.lean#L3228)

分别把状态恒置为真和恒置为假，两种操作自身重复都等于做一次，但交换次序结果不同。

~~~text
∃(i, f : 𝔹 → 𝔹) . (∀(x : 𝔹) . i(i(x)) = i(x)) ∧ (∀(x : 𝔹) . f(f(x)) = f(x)) ∧ i(f(true)) ≠ f(i(true))
~~~

**范围**　仅据各自可免重复推不出可换序。此例只检验运算性质。

### 4198

例证　[`jacksonDifference`](../../PhilosophyLean/RelativityBooks.lean#L3241)

两个等权状态，猜对得 10，错得 0，稳取 6。每个状态都有猜法胜过 6，事先固定任一猜法总分却只有 10，低于稳取的 12。

~~~text
(∀(w : 𝔹) . jacksonPay(none, w) < jacksonPay(some(w), w)) ∧ (∀(guess : 𝔹) . total(some(guess)) < total(none))
~~~

**范围**　杰克逊式例子区分知道状态后可选的最好行动与信息有限时的期望排序。

## 检查罐头、鸡蛋和牛奶

[§§6.6–6.7 第 175–178 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=186>)

> egg carton

细看罐头小字费时，翻蛋盒盖检查裂纹却很容易。牛奶到期日或许醒目，远未到期却已变质就难查。简化购物模型只纳入值得追查的风险。第 177 页把 0.99999 写给伪造或污染，按第 176 页的罕见性和下文安全假定，这个高概率应给真钞或安全。

### 4199

推论　[`toyModel`](../../PhilosophyLean/RelativityBooks.lean#L3249)

简表中若每列已满足 p，再用 p 限制各列，任一选项是否逐列最优都不变。

~~~text
∀(A, W : 𝒰) (t : Table(A, W)) (domain, p : W → Prop) (a : A) . (∀(w : W) . domain(w) ⟶ p(w)) ⟶ (Best(t, domain, a) ↔ Best(t, λ(w : W) . domain(w) ∧ p(w), a))
~~~

**范围**　只检验这道选择题。作者归知罐头安全还借助事实安全及证据与事实有恰当联系。

### 4349

辅助引理　[`repeated_check`](../../PhilosophyLean/RelativityBooks.lean#L618)

每轮可免损失和检查成本固定且可相加，重复任意正次数后总收益严格超过总成本，恰在单次就严格超过时。

~~~text
∀(benefit, cost, n : ℕ) . 0 < n ⟶ (economical(benefit · n, cost · n) ↔ economical(benefit, cost))
~~~

**范围**　若连续检查同一物品，新增收益可能递减，便不符合恒定假设。

### 4200

例证　[`cans_and_eggs`](../../PhilosophyLean/RelativityBooks.lean#L622)

同一成本，查罐头可免的损失不超过成本，查蛋可免的损失超过。等量重复任意正次数，仍只有查蛋严格划算。

~~~text
∀(cans, eggs, cost, n : ℕ) . 0 < n ⟶ cans ≤ cost ⟶ cost < eggs ⟶ ¬economical(cans · n, cost · n) ∧ economical(eggs · n, cost · n)
~~~

**范围**　这里固定成本，让可免损失承担两件商品的差异。

### 4201

例证　[`sameRiskDifferentCosts`](../../PhilosophyLean/RelativityBooks.lean#L3256)

固定可免损失，较便宜的检查成本低于它，较昂贵的达到或超过它，重复任意正次数仍只有便宜的检查严格划算。

~~~text
∀(benefit, cheap, costly, n : ℕ) . 0 < n ⟶ cheap < benefit ⟶ benefit ≤ costly ⟶ economical(benefit · n, cheap · n) ∧ ¬economical(benefit · n, costly · n)
~~~

**范围**　对应原书对难易的强调。可免损失指能靠这次检查避免的期望损失。

## 同一证据与夏洛特所见的版本

[§§7.1–7.2 第 179–181、185–188 页，参 §§7.3–7.4 第 191–193 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=194>)

> Charlotte

赖特以证据相同而知识有别质疑兴趣相对论。夏洛特买到的那本史书印对了，若从书架另一头走来就会拿到印错的初印本。另一个版本让错的电子更新恰好没有送达，随后修正版送达。读到的句子没有随附近的出错机会改变。

### 4202

推论　[`evidenceIdentity`](../../PhilosophyLean/RelativityBooks.lean#L3270)

若每个场合下属证据恰好就是已知，两场合中 p 是否属证据相同，它是否已知也相同。

~~~text
∀(W, P : 𝒰) (e, k : W → P → Prop) . (∀(w : W) (p : P) . e(w, p) ↔ k(w, p)) ⟶ (∀(x, y : W) (p : P) . (e(x, p) ↔ e(y, p)) ⟶ (k(x, p) ↔ k(y, p)))
~~~

**范围**　用的是斯坦利接受的证据与知识同一说。只固定收到的信号和反应还没有固定该意义的证据。

### 4350

例证　[`charlotte`](../../PhilosophyLean/RelativityBooks.lean#L644)

后印本和电子本都正确。买纸本时附近还可能拿到错的初印本，只读电子本时所列近况全都正确。前一办法不安全，后一办法安全。

~~~text
accurate(corrected) ∧ accurate(digital) ∧ nearby(false, corrected) ∧ nearby(true, digital) ∧ ¬SafeMethod(false) ∧ SafeMethod(true)
~~~

**范围**　纸本和电子本各有哪些邻近情形，是按这个版本的书店故事指定的。

### 4203

推论　[`format_sensitive`](../../PhilosophyLean/RelativityBooks.lean#L663)

若只读电子书者知道，且知识要求取信方法安全，则买纸本者不知。

~~~text
∀(knows : 𝔹 → Prop) . knows(true) ⟶ (∀(b : 𝔹) . knows(b) ⟶ SafeMethod(b)) ⟶ knows(true) ∧ ¬knows(false)
~~~

**范围**　电子读者的知识单列为前提。方法安全只用于排除另一方的知识。

### 4204

例证　[`updateFailure`](../../PhilosophyLean/RelativityBooks.lean#L3282)

第一次漏收错更新，第二次收到修正版，显示结果相同。第一次若收到会错，第二次收不收都对。

~~~text
textAt(false, false) = textAt(true, true) ∧ ¬safeText(false) ∧ safeText(true)
~~~

**范围**　把送达与漏收都算近况。所见内容用正确与否的一个值表示。

### 4205

推论　[`cannotReadOffSignal`](../../PhilosophyLean/RelativityBooks.lean#L3290)

若知识须安全且修订日已有知识，单凭两次显示结果无法同时还原知识归属。

~~~text
∀(k : 𝔹 → Prop) . (∀(t : 𝔹) . k(t) ⟶ safeText(t)) ⟶ k(true) ⟶ ¬(∃(f : 𝔹 → Prop) . ∀(t : 𝔹) . k(t) ↔ f(textAt(t, t)))
~~~

**范围**　两次阅读间还可能有新证据。定理固定眼前信号，不含整段取证历史。

## 解释中列出的事实与背景变化

[§7.3 第 188–191 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=198>)

> giant asteroid

一颗小行星若撞上萨拉热窝，战争的开端可能改写。作者认为没挨这次撞击可以不列入战争起因的完整说明，并借贝内特关于构成的讨论考察知识与理性真信念。

### 4206

推论　[`contingentExplanation`](../../PhilosophyLean/RelativityBooks.lean#L3302)

若实况中有各项根据和结果，改换背景后根据保留而结果消失，那么实况二者同在，各项根据却不在所有情形都蕴涵结果。

~~~text
∀(W : 𝒰) (grounds, result : W → Prop) (actual, changed : W) . grounds(actual) ⟶ result(actual) ⟶ grounds(changed) ⟶ ¬result(changed) ⟶ (grounds(actual) ∧ result(actual)) ∧ ¬Entailing(grounds, result)
~~~

**范围**　说明项是否齐全、换背景时是否确实全都保留，要靠具体解释来定。

### 4207

例证　[`rtbBackground`](../../PhilosophyLean/RelativityBooks.lean#L3312)

模型把知识记为理性真信念且背景许可。两处都有理性真信念，只有一处背景许可，就只有那一处算知道，理性真信念普遍蕴涵知识也失败。

~~~text
∀(W : 𝒰) (rtb, permits : W → Prop) (good, bad : W) . rtb(good) ⟶ rtb(bad) ⟶ permits(good) ⟶ ¬permits(bad) ⟶ KnowledgeAt(rtb, permits, good) ∧ ¬KnowledgeAt(rtb, permits, bad) ∧ ¬Entailing(rtb, KnowledgeAt(rtb, permits))
~~~

**范围**　合取记录了归知条件。哪些事实构成知识，特别是关切还会影响理性时，不能靠合取符号决定。

## 容易进入的环境与取信安全

[§7.4 第 191–193 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=202>)

> safety or reliability

韦瑟森借达斯的论证指出，迁移去处、阅读媒介等兴趣会影响实际容易遭遇的环境。这会改变从何处检查取信方法是否容易出错。

### 4208

概念与条件　[`newEnvironment`](../../PhilosophyLean/RelativityBooks.lean#L3323)

原范围内方法处处正确，扩大后仍处处正确，恰在所加范围也处处正确时。

~~~text
∀(W : 𝒰) (here, extra, right : W → Prop) . AccurateAcross(here, right) ⟶ (AccurateAcross(λ(w : W) . here(w) ∨ extra(w), right) ↔ AccurateAcross(extra, right))
~~~

**范围**　只考察扩大范围。兴趣有变也可能没有增加任何易错情形。

### 4209

推论　[`environmentMatters`](../../PhilosophyLean/RelativityBooks.lean#L3329)

原先知道且方法安全，新增范围至少有一个方法出错的情形，若知识要求安全，扩大范围后就不能再归知。

~~~text
∀(W : 𝒰) (here, extra, right : W → Prop) . AccurateAcross(here, right) ⟶ (∃(w : W) . extra(w) ∧ ¬right(w)) ⟶ (∀(knows : (W → Prop) → Prop) . knows(here) ⟶ (∀(e : W → Prop) . knows(e) ⟶ AccurateAcross(e, right)) ⟶ knows(here) ∧ ¬knows(λ(w : W) . here(w) ∨ extra(w)))
~~~

**范围**　只消一处近错，是所用安全标准的特点。评估错误频率还要有相应的分布。

## 柯拉琳记得的年份与信封里的数目

[§8.1 第 195–198 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=205>)

> Coraline

柯拉琳相信可靠史书所载的年份，也相信押错只输十元。刚才纸上分明写着十亿。她把这一元看成白得，赌赢了。韦瑟森借这次不合理的下注追问，哪一个信念应当为此受责。

### 4210

推论　[`relevantDisagreement`](../../PhilosophyLean/RelativityBooks.lean#L4064)

若信 p 必须通过第三章的两项检验，任一关心的题目加 p 前后作答方式不同，便不能信 p。

~~~text
∀(Q, W, R : 𝒰) (d : Dispositions(Q, W, R)) (p : W → Prop) (b : Prop) . (b ⟶ BeliefConditions(d, p)) ⟶ (∀(q : Q) . interested(d, q) ⟶ plain(d, q) ≠ supposing(d, p, q) ⟶ ¬b)
~~~

**范围**　只用了其中的 RCQ。进入理性评价还要看这个差异或一致究竟从何而来。

### 4211

例证　[`coraline`](../../PhilosophyLean/RelativityBooks.lean#L671)

给押对与押错 w 比 1 的权重，10 小于 w 小于十亿，赢 1 输 10 的赌注严格划算，赢 1 输十亿的则不划算。

~~~text
∀(w : ℕ) . 10 < w ⟶ w < 1000000000 ⟶ worth(w, 1, 1, 10) ∧ ¬worth(w, 1, 1, 1000000000)
~~~

**范围**　w 是分析者给的一段取值。柯拉琳并没实际按两组数算账。

### 4212

例证　[`dispositionAndMerit`](../../PhilosophyLean/RelativityBooks.lean#L4027)

任取自然数 w 严格介于 10 与十亿之间。模型中年份已取为定，问是否接受时再加年份条件，答复仍相同，故两项信念条件成立。给押对与押错 w 比 1 的权重，赢 1 输 10 划算，赢 1 输十亿不划算。另有 10\<50\<十亿。

~~~text
∀(w : ℕ) . 10 < w ⟶ w < 1000000000 ⟶ BeliefConditions(betMind, λ(w′ : 𝔹) . w′ = true) ∧ worth(w, 1, 1, 10) ∧ ¬worth(w, 1, 1, 1000000000) ∧ 10 < 50 ∧ 50 < 1000000000
~~~

**范围**　后一组数字用于书中直接在信封与五十元间选择的变例，能避开关于年份的判断。

### 4213

例证　[`dateAndEnvelope`](../../PhilosophyLean/RelativityBooks.lean#L3999)

两项态度都参与最初下注，年份态度还参与另一次失当选择。可以把过失只归因到信封态度，仍评年份信念合理。

~~~text
∃(role, source : 𝔹 → 𝔹 → Prop) . Diagnosis(role, source, λ(x : 𝔹) . ⊤, λ(p : 𝔹) . p = false) ∧ role(false, true) ∧ role(true, true) ∧ role(false, false) ∧ Attributed(role, source, λ(x : 𝔹) . ⊤, true) ∧ ¬Attributed(role, source, λ(x : 𝔹) . ⊤, false)
~~~

**范围**　把「参与」和「解释错误」分别给定。第二次出错的根源可以另有所在。

### 4214

反例　[`diagnosisIsOneWay`](../../PhilosophyLean/RelativityBooks.lean#L4012)

若一项特征倾向失当且该失当归因于对 p 的态度，就判信 p 不合理。此规则与找不到这项归因、信念仍不合理相容。

~~~text
Diagnosis(λ(x, x′ : 𝟙) . ⊤, λ(x, x′ : 𝟙) . ⊥, λ(x : 𝟙) . ⊤, λ(x : 𝟙) . ⊥) ∧ ¬Attributed(λ(x, x′ : 𝟙) . ⊤, λ(x, x′ : 𝟙) . ⊥, λ(x : 𝟙) . ⊤, ⋆)
~~~

**范围**　原文在此提出的是足以诊断不合理的一种条件。

## 警觉失灵与未做的检查

[§8.1 第 198–200 页，参 §5.5 第 145–146 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=208>)

> distractor

柯拉琳也可能信对了金额却在听到十亿时分心。愿望、别的信念、计算本领和警觉都能左右行动。把理性判断落实到一个信念，需要追踪一批表现及其解释。

### 4215

例证　[`vigilanceFailure`](../../PhilosophyLean/RelativityBooks.lean#L4040)

在上述权重范围，误信金额而保持警觉，或信对金额而失去警觉，都会接受。两项都正常则拒绝。只看接不接受，无法总能辨出金额信念是否准确。

~~~text
∀(w : ℕ) . 10 < w ⟶ w < 1000000000 ⟶ takesBet(false, true, w) ∧ takesBet(true, false, w) ∧ ¬takesBet(true, true, w) ∧ ¬(∃(detect : Prop → 𝔹) . ∀(a, v : 𝔹) . detect(takesBet(a, v, w)) = a)
~~~

**范围**　模型让前两种情况都按十元算。原书还谈到改变目的也可能改变选择。

### 4216

例证　[`missedCheck`](../../PhilosophyLean/RelativityBooks.lean#L4052)

信年份、信得合理另作前提，模型中年份为真且答题倾向都合。核查虽未做却应做，在其中又不能冒错预取年份，便依知识规范得出不知。

~~~text
∀(knows : 𝟙 → Prop) . RespectsIRT(moralInquiry(⊤), knows) ⟶ (∀(believes, rational : Prop) . believes ⟶ rational ⟶ BeliefConditions(betMind, λ(w : 𝔹) . w = true) ∧ ¬active(moralInquiry(⊤), true) ∧ required(moralInquiry(⊤), true) ∧ (believes ∧ rational ∧ (λ(w : 𝔹) . w = true)(true)) ∧ ¬knows(⋆))
~~~

**范围**　信念倾向与应核查的情形由两个结构各自给定。故这是理性真信念仍可失知的一项条件重建。

## 第二次出现正面就停掷

[§8.2 第 201–202 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=210>)

> lands heads twice

公平硬币越掷越快，到第二次正面才停。A 说至少有一掷正面或反面，B 说至少有一掷正面，C 说首掷之后至少还有一掷正面。作者借威廉森的例子说明赋值为一和下注时可略去反例之间的距离。

### 4217

概念与条件　[`exceptionalSequence`](../../PhilosophyLean/RelativityBooks.lean#L4076)

B 真 C 假恰好是首掷为正、随后永远为反。这样的序列存在。

~~~text
∀(s : ℕ → 𝔹) . (ever(s) ∧ ¬later(s) ↔ s(0) = true ∧ (∀(n : ℕ) . s(n + 1) = false)) ∧ (∃(t : ℕ → 𝔹) . ever(t) ∧ ¬later(t))
~~~

**范围**　序列取自然数编号，首掷记 0。在这条例外序列上始终没有第二次正面。

### 4351

推论　[`weaker_coin_claim_dominates`](../../PhilosophyLean/RelativityBooks.lean#L687)

全表比较，押 B 从不比押 C 少得，只有首掷为正的情形下押 B 独胜。

~~~text
WeaklyBeats(headsBet, λ(x : Pair) . ⊤, false, true)
~~~

**范围**　每列只记首掷是否为正及以后是否还出现正面，已足以比较两个赌注。

### 4218

推论　[`probability_one_and_dominance`](../../PhilosophyLean/RelativityBooks.lean#L695)

B 与 C 的失败权重相等，前者两倍又等于后者，例外权重不大于后者，则三者都为零。全表上押 C 仍做不到逐列最优。

~~~text
∀(failB, failC, exception : ℕ) . failB = failC ⟶ failB + failB = failC ⟶ exception ≤ failC ⟶ failB = 0 ∧ failC = 0 ∧ exception = 0 ∧ ¬Best(headsBet, λ(x : Pair) . ⊤, true)
~~~

**范围**　相等与折半是引入的概率前提。这里只解整数关系，未在无限序列上构造概率测度。

### 4219

概念与条件　[`coinAgreement`](../../PhilosophyLean/RelativityBooks.lean#L4107)

任取保留列的范围，押 B 弱支配押 C 恰当且仅当还保留首掷独正的一列。

~~~text
∀(p : Pair → Prop) . WeaklyBeats(headsBet, p, false, true) ↔ p(⟨true, false⟩)
~~~

**范围**　这一列是唯一严格优势的来源。改权重本身不改留列范围。

## 预取 B 蕴涵 C 以后再比较

[§8.2 第 202 页，参第 83、215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=211>)

> Either B is false

作者先从 B 真 C 假仍可能，推到不信「B 假或 C 真」，并承认这步洛克派未必同意。改用第三章的检验，可直接比较预取该条件前后押 B 的理由。

### 4357

推论　[`coinBlocking`](../../PhilosophyLean/RelativityBooks.lean#L4120)

凡能排除首掷独正的条件，都会使「押 B 弱支配押 C」从成立变为不成立，因而通不过 RCQ。

~~~text
∀(p : Pair → Prop) . ¬p(⟨true, false⟩) ⟶ ¬RCQ(comparison, p)
~~~

**范围**　要把这项比较列为当前关切，并让加条件起删列作用。

### 4220

校读　[`coinGivenAndBlocked`](../../PhilosophyLean/RelativityBooks.lean#L4125)

无论取 B 蕴涵 C，还是取 C，本模型都满足 Given 却通不过 RCQ。

~~~text
(Given(comparison, implicationBC) ∧ ¬RCQ(comparison, implicationBC)) ∧ Given(comparison, blueFixed) ∧ ¬RCQ(comparison, blueFixed)
~~~

**范围**　程序只有一道题，给 Given 的列只含首掷正且以后也有正面的情形，原回答却在全表上比较。补证 coinTest 把给定条件的情形另列一题，每题依原表删列，RCQ 仍然失败。

### 4221

推论　[`coinThreshold`](../../PhilosophyLean/RelativityBooks.lean#L4143)

设总重为正，B 和 C 的失败权重相等，B 的失败权重加倍也等于 C 的失败权重，且 B 真 C 假的权重不超过 C 的失败权重。若信 B 蕴涵 C 须通过该项 RCQ，则总重为正，此蕴涵占满总重，却不能信，也没有一个不超过总重、达到就足以推出该信念的门槛。

~~~text
∀(total, failB, failC, exc : ℕ) . 0 < total ⟶ failB = failC ⟶ failB + failB = failC ⟶ exc ≤ failC ⟶ (∀(b : Prop) . (b ⟶ RCQ(comparison, implicationBC)) ⟶ 0 < total ∧ total ∸ exc = total ∧ ¬b ∧ ¬(∃(t : ℕ) . t ≤ total ∧ (t ≤ total ∸ exc ⟶ b)))
~~~

**范围**　要应用到理性信念，须另立权重和推理方法的合理性。第 201 页另谈由规范主张回到信念本性的步骤。

## 从决策表到大马士革博弈

[§8.3 第 203–206 页，表 8.1–8.3](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=214>)

> Death in Damascus

表 8.1 只有自己的收益。表 8.2 把两列当对方行动，附上对方的收益，便能从对方的选择理由判断该取哪行。表 8.3 用混合均衡说明斯塔尔内克所说对策略概率的认识论读法。

### 4222

推论　[`tableEightOne`](../../PhilosophyLean/RelativityBooks.lean#L4186)

两列权重 x、y，第一行得 4 或 0，第二行恒得 1。第一行较优恰在 y 小于 3x 时，第二行较优恰在 y 大于 3x 时。

~~~text
∀(x, y : ℕ) . (weighted(choiceValue, false, x, y) < weighted(choiceValue, true, x, y) ↔ y < 3 · x) ∧ (weighted(choiceValue, true, x, y) < weighted(choiceValue, false, x, y) ↔ 3 · x < y)
~~~

**范围**　等于 3x 时同分。恒得 1 的收益不依赖列的概率，行间偏好仍要看权重。

### 4223

例证　[`tableEightTwo`](../../PhilosophyLean/RelativityBooks.lean#L4195)

列方选第二列总比第一列多得，双方互为最佳回应的纯选择恰是第二行和第二列。

~~~text
∀(a, b : 𝔹) . (∀(x : 𝔹) . otherValue(x, true) < otherValue(x, false)) ∧ (mutualBest(choiceValue, otherValue, a, b) ↔ a = false ∧ b = false)
~~~

**范围**　由列方严格占优先确定它的选择。行方的收益数值仍跟上表相同。

### 4224

概念与条件　[`mixedDamascus`](../../PhilosophyLean/RelativityBooks.lean#L4209)

正分母 d 下，给第一行权重 r、第一列权重 c，只有最佳回应得正权重，恰在 2r=d 且 20c=11d 时。

~~~text
∀(d, r, c : ℕ) . 0 < d ⟶ (damascus(d, r, c) ↔ 2 · r = d ∧ 20 · c = 11 · d)
~~~

**范围**　行方各格先同加 1 消去负数，得到第一行概率二分之一、第一列二十分之十一。整数分母须能表示它们。

## 向上与向下的最佳回应

[§8.3 第 206–209 页，表 8.4](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=215>)

> arrow pointing up

A、B 各出一张箭头牌，只要有一张向上，双方各得一元，否则都得零。若确信对手向上，自己怎样出期望都一样。先把所有正权重的出牌都要使期望最大的条件算清。

### 4238

概念与条件　[`conditionalBest`](../../PhilosophyLean/RelativityBooks.lean#L6775)

依出牌时给对手向上、向下的权重 x、y，自己向上总能达到最大，向下也达到最大恰在 y 为零时。

~~~text
∀(x, y : ℕ) . bestArrow(true, x, y) ∧ (bestArrow(false, x, y) ↔ y = 0)
~~~

**范围**　两者都零仍有形式等式。把权重读成概率须总重为正，且取玩家决定时所据的估计。

### 4225

概念与条件　[`upDownEquilibria`](../../PhilosophyLean/RelativityBooks.lean#L4220)

对任意自然数 d、a、b，双方以总权重 d、向上权重各为 a、b 互为最佳回应的代数条件，恰在两项向上权重都不超过 d 且至少一项等于 d 时成立。

~~~text
∀(d, a, b : ℕ) . upDown(d, a, b) ↔ a ≤ d ∧ b ≤ d ∧ (a = d ∨ b = d)
~~~

**范围**　d 为零也满足某些代数关系。说有一方以概率一向上限于 d 为正。

### 4226

推论　[`symmetryStep`](../../PhilosophyLean/RelativityBooks.lean#L4225)

若双方用同一个向上权重 x，互为最佳回应就等价于 x=d。

~~~text
∀(d, x : ℕ) . upDown(d, x, x) ↔ x = d
~~~

**范围**　相同权重是这一步的前提。韦瑟森随后专门讨论能否免去相同证据只许一个理性概率的假设。

### 4231

例证　[`asymmetricReplies`](../../PhilosophyLean/RelativityBooks.lean#L4229)

取 a 小于 d，A 向上占 a，B 向上占满 d。A 的两项同分，B 严格偏好向上，仍互为最佳回应。两人都只占 a 则不行。

~~~text
∀(d, a : ℕ) . a < d ⟶ upDown(d, a, d) ∧ ¬upDown(d, a, a) ∧ weighted(arrow, false, d, 0) = weighted(arrow, true, d, 0) ∧ weighted(arrow, false, a, d ∸ a) < weighted(arrow, true, a, d ∸ a)
~~~

**范围**　例子容许同分时向下，对排除这种无差异的规范还要另作评价。

## 删去向下一列的后果

[§8.3 第 207–208 页，参 §8.5.2 第 215 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=217>)

> UP returns 1

若能凭理性确知 A 出向上，同样理由似乎也能让 A 排除 B 向下。这样一来能使向上严格胜出的那一列就消失了。韦瑟森还比较了对收益表与对他人理性所持的态度。

### 4228

概念与条件　[`gameDomain`](../../PhilosophyLean/RelativityBooks.lean#L4263)

自己向上弱支配向下恰在域内还有对手向下这一列时，自己向下能逐列最优则恰在这一列已删时。

~~~text
∀(domain : 𝔹 → Prop) . (WeaklyBeats(arrow, domain, true, false) ↔ domain(false)) ∧ (Best(arrow, domain, false) ↔ ¬domain(false))
~~~

**范围**　保留一列但给零权重，仍能提供严格支配差额。

### 4227

推论　[`notForcedUp`](../../PhilosophyLean/RelativityBooks.lean#L4297)

若有所说的知识就能排除对手向下，若自己向下在所留各列都最优便准许向下，而有所说的知识又要求一切获准出牌都向上，则不可能有此知识。

~~~text
∀(know : Prop) (domain, allowed : 𝔹 → Prop) . (know ⟶ ¬domain(false)) ⟶ (Best(arrow, domain, false) ⟶ allowed(false)) ⟶ (know ⟶ (∀(b : 𝔹) . allowed(b) ⟶ b = true)) ⟶ ¬know
~~~

**范围**　把论证能用于另一位玩家、同分时可选和唯一许可分列成三个前提。

### 4229

校读　[`bothRisks`](../../PhilosophyLean/RelativityBooks.lean#L4288)

添一列表示表本身出错，向上得零而向下得一，则全表中没有一方向另一方形成弱支配。

~~~text
¬WeaklyBeats(uncertainTable, λ(x : Option(𝔹)) . ⊤, true, false) ∧ ¬WeaklyBeats(uncertainTable, λ(x : Option(𝔹)) . ⊤, false, true)
~~~

**范围**　第 208 页说表内向上无一格得 1，按表应为无一格得 0。所添格只是呈现表误的一种办法。

### 4230

反例　[`selfDefeatingFilter`](../../PhilosophyLean/RelativityBooks.lean#L4312)

若保留向下一列的充要条件是按保留列比较时向下不受向上弱支配，没有一组列能满足这条规则。

~~~text
∀(live : 𝔹 → Prop) . (live(false) ↔ ¬WeaklyBeats(arrow, live, true, false)) ⟶ ⊥
~~~

**范围**　弱支配恰在该列保留时成立。这针对按同表反复筛选的要求，单看期望最大化不会产生这个条件。

## 观察者 C 对双方信念的推断

[§8.3 第 208–209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> credence ε

不再借助唯一理性概率时，作者考察 C 给 A 向下正概率 ε 会有什么后果。只在 A 认为 B 向上概率为一时，向下才能是期望最佳回应。接下来要分清 C 对 A 的判断、A 对 B 的判断和 B 对 A 的判断。

### 4233

推论　[`observerBound`](../../PhilosophyLean/RelativityBooks.lean#L6727)

C 的有限记录中，每项正权记录都让 A 作期望最佳回应，则 A 向下的总权重不大于 A 给 B 向下零权重的记录总重。

~~~text
∀(records : List(Report)) . (∀(r : Report) . r ∈ records ⟶ 0 < mass(r) ⟶ bestArrow(move(r), yes(r), no(r))) ⟶ tally(goesDown, records) ≤ tally(certainUp, records)
~~~

**范围**　逐项计入后求和，不要求 ε 全落在一个情形上。读成概率一须各自的总重为正。

### 4234

推论　[`oneEventOnly`](../../PhilosophyLean/RelativityBooks.lean#L6748)

设在 C 赋予正权重的每份记录中，A 的选择按该记录的权重都是最佳应对，而且只要 A 给 B 向下零权重，C 也给 B 向下零权重。若 C 给 A 向下的总权重大于零，则 C 给 B 向下零权重。

~~~text
∀(records : List(Report)) (cDownB : ℕ) . (∀(r : Report) . r ∈ records ⟶ 0 < mass(r) ⟶ bestArrow(move(r), yes(r), no(r))) ⟶ (∀(r : Report) . r ∈ records ⟶ 0 < mass(r) ⟶ no(r) = 0 ⟶ cDownB = 0) ⟶ 0 < tally(goesDown, records) ⟶ cDownB = 0
~~~

**范围**　传过去的是对 B 向下的看法。C 对 A 向下仍可保留原来的正权重。

### 4232

例证　[`sharedForecast`](../../PhilosophyLean/RelativityBooks.lean#L4244)

C 和 B 同给 A 向上 a/d，a 小于 d。A 确信 B 向上，A 任选都合期望准则，B 则应向上。C 可在两种实际行动下都预期 B 与自己同意。

~~~text
∀(d, a : ℕ) . a < d ⟶ 0 < d ∸ a ∧ upDown(d, a, d) ∧ (∀(actual : 𝔹) . bestArrow(actual, d, 0) ∧ bestArrow(true, a, d ∸ a)) ∧ (∃(cb : 𝔹 → ℕ) . (∀(actual : 𝔹) . cb(actual) = a) ∧ (if cb(true) = a then a else 0) + (if cb(false) = a then d ∸ a else 0) = d)
~~~

**范围**　这个预测把「B 也这样估 A」的总重算成 d。仅凭最佳回应，还推不到该项须为零。

## 共同权重下各层关于最佳回应的判断

[据 §8.3 第 209 页的同证据讨论另作检验](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=218>)

> same evidential situation

沿用 A 可出两种牌、B 总向上的安排。A 知道自己所出，B 与 C 看不出 A 选了哪张。依共同权重删去不合各人信息的情形，就能逐层检验上一例。

### 4340

例证　[`everyOrder`](../../PhilosophyLean/RelativityBooks.lean#L6457)

A 两种行动权重均正。在任何有限长度、任意人次的信念嵌套下，都保留双方的期望最佳回应、B 与 C 预测相同、C 给 A 向下正权以及各人未排除实况。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ 0 < b ⟶ (∀(chain : List(Person)) (w : 𝔹) . nested(a, b, facts(a, b), chain, w))
~~~

**范围**　这里每一层「信」按所有正权世界都真解释。没有把第三章的 Given 与 RCQ 直接拿来定义这些高阶态度。

### 4341

概念与条件　[`swap`](../../PhilosophyLean/RelativityBooks.lean#L6475)

此族联合权重在对调 A、B 后不变，恰在 A 向下权重为零时。

~~~text
∀(a, b : ℕ) . (∀(x, y : 𝔹) . joint(a, b, x, y) = joint(a, b, y, x)) ↔ b = 0
~~~

**范围**　收益表已对称。出牌分布也要对称是另加条件。

### 4342

反例　[`strictness`](../../PhilosophyLean/RelativityBooks.lean#L6484)

两种权重均正时，所有有限层的上述判断成立，C 却不确信 A 向上，联合分布也不对称。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ 0 < b ⟶ (∀(w : 𝔹) . (∀(chain : List(Person)) . nested(a, b, facts(a, b), chain, w)) ∧ ¬believes(a, b, C, λ(v : 𝔹) . v = true, w) ∧ ¬(∀(x, y : 𝔹) . joint(a, b, x, y) = joint(a, b, y, x)))
~~~

**范围**　若另采第 215 页排除无差异的理性标准，A 的行为便不再满足要求。

## 互换玩家与零概率判断

[§8.3 第 206、209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=215>)

> Up-Down is symmetric

韦瑟森不接受同一证据只许一个理性概率，却觉得一方判为零、另一方仍给正概率很可疑。下面分别试算对同一事件须同判为零和交换两人后仍属可接受预测的要求。

### 4235

例证　[`commonZerosWithoutUniqueness`](../../PhilosophyLean/RelativityBooks.lean#L6705)

两种结果各配 1、2 和 2、1 的权重。每个事件是否零权重两种配法都同意，其中一项的概率却分别是三分之一、三分之二。

~~~text
(∀(p : 𝔹 → 𝔹) . twoMass(1, 2, p) = 0 ↔ twoMass(2, 1, p) = 0) ∧ twoMass(1, 2, id) ≠ twoMass(2, 1, id)
~~~

**范围**　共享零事件的范围尚可容纳正权重间的差异。

### 4236

推论　[`swapAndNull`](../../PhilosophyLean/RelativityBooks.lean#L6660)

若每对获准预测都符合期望最佳回应且对调后仍获准，各预测对 A 向下是否零权意见一致，恰好等于每对都给双方向上满权重。

~~~text
∀(d : ℕ) (R : ℕ → ℕ → Prop) . (∀(a, b : ℕ) . R(a, b) ⟶ upDown(d, a, b)) ⟶ exchangeableSet(R) ⟶ (sameNull(d, R) ↔ (∀(a, b : ℕ) . R(a, b) ⟶ a = d ∧ b = d))
~~~

**范围**　只需对同一玩家的一个零事件比较。把每对预测都用于双方行动时的计算，是额外要求。

### 4237

反例　[`separateRequirements`](../../PhilosophyLean/RelativityBooks.lean#L6674)

设 A 向上不足满权、B 满权。连交换所得一起收下，能换位却不再同判零权。只留原来一对，便同判零权却不许换位。

~~~text
∀(d, a : ℕ) . a < d ⟶ (∃(R : ℕ → ℕ → Prop) . (∀(u, v : ℕ) . R(u, v) ⟶ upDown(d, u, v)) ∧ R(a, d) ∧ exchangeableSet(R) ∧ ¬sameNull(d, R)) ∧ (∃(R : ℕ → ℕ → Prop) . (∀(u, v : ℕ) . R(u, v) ⟶ upDown(d, u, v)) ∧ R(a, d) ∧ sameNull(d, R) ∧ ¬exchangeableSet(R))
~~~

**范围**　两套都满足最佳回应条件。可否交换得看两方证据是否真能这样换。

## 私人建议与旁观者的预测

[据 §8.3 第 205–206 页对混合策略的解释、第 209 页的推断另作检验](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=214>)

> epistemological interpretation

为检验何时可把旁观者的预测直接拿给玩家算期望，另设发送私人建议的变例。按四种出牌组合抽取一项，每位只获知自己那一格的建议。原书没有这道消息。

### 4239

概念与条件　[`fourCells`](../../PhilosophyLean/RelativityBooks.lean#L6791)

每个正权重的建议在收到后都是期望最佳回应，恰当且仅当建议双方都向下那格为零权重。

~~~text
∀(uu, ud, du, dd : ℕ) . obedient(uu, ud, du, dd) ↔ dd = 0
~~~

**范围**　各人按自己收到的建议，分别限于相应一行或一列作比较。

### 4240

例证　[`signalForecast`](../../PhilosophyLean/RelativityBooks.lean#L6802)

两种一上一下各重 m 且为正，都向上重 u，都向下为零。听从建议合乎条件期望，可是两人事前向上边际都为 u+m，低于总重 u+2m，不满足原来的互为最佳回应。

~~~text
∀(u, m : ℕ) . 0 < m ⟶ obedient(u, m, m, 0) ∧ u + m < (u + m) + m ∧ ¬upDown((u + m) + m, u + m, u + m)
~~~

**范围**　收到向下就能确定另一位向上，观察者事前看不到这一步。

### 4241

推论　[`independentForecast`](../../PhilosophyLean/RelativityBooks.lean#L6812)

若各自听从建议都合宜，四格还满足两条对角线乘积相等，则按事前边际也互为最佳回应。

~~~text
∀(uu, ud, du, dd : ℕ) . obedient(uu, ud, du, dd) ⟶ uu · dd = ud · du ⟶ upDown(((uu + ud) + du) + dd, uu + ud, uu + du)
~~~

**范围**　独立性使都向下权重为零时至少还有一个异向格为零。收益表自身没有规定独立。

### 4242

推论　[`fromNotKnowing`](../../PhilosophyLean/RelativityBooks.lean#L4304)

若已论证无法知道，且主体由此认清这一限制，而完全相信又不容同时认清该限制，便不能完全相信。

~~~text
∀(canKnow, knowsLimit, full : Prop) . ¬canKnow ⟶ (¬canKnow ⟶ knowsLimit) ⟶ (full ⟶ ¬knowsLimit) ⟶ ¬full
~~~

**范围**　后两项是书页 209 从不可知走到不信所用的认识前提，不能从四格计算读出。

## 置信门槛在行动解释中的作用

[§8.4.1 第 210–212 页，参第 27 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=219>)

> 0.98755

韦瑟森借相邻的两个置信值讨论信念归属所承担的解释作用。布莱斯只求孩子一瞬快乐，却可能押错年份招来灾难。高把握下拒赌照样可以很有理由。

### 4243

概念与条件　[`arbitraryLine`](../../PhilosophyLean/RelativityBooks.lean#L4325)

以十万分之一为单位，98755 位于 98750 和 98760 之间。要用达到即算的门槛只收较大者，门槛须大于 98750 且不大于 98760。

~~~text
98750 < 98755 ∧ 98755 < 98760 ∧ (∀(t : ℕ) . ¬(t ≤ 98750) ∧ t ≤ 98760 ↔ 98750 < t ∧ t ≤ 98760)
~~~

**范围**　这里只定位分界。作者还要求信念归属支持能经受情形变化的日常心理解释。

### 4244

例证　[`highChanceBadBet`](../../PhilosophyLean/RelativityBooks.lean#L4335)

任给 m/n 小于一，取胜负权重 m+1 与 n−m，胜率便严格高过原线。胜得 1、败失 m+2 时，加权损失仍较大。

~~~text
∀(m, n : ℕ) . m < n ⟶ (m + 1) · n > m · (n + 1) ∧ (n ∸ m) · (m + 2) > (m + 1) · 1 ∧ ¬worth(m + 1, n ∸ m, 1, m + 2)
~~~

**范围**　用有限数值模拟得失悬殊。书中没有替孩子的快乐或灾祸标明价格。

## 玛丽对千分之九百九十九的准确报告

[§§8.4.2–8.4.3 第 212–213 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=221>)

> Marie

玛丽知道客观机会，向助手说事件很可能发生，也承认有千分之一机会落空。事情果然没发生。韦瑟森一面断定她没有犯错，一面考察把相信 p 和承认可能非 p 都归给她会有什么后果。

### 4245

推论　[`marie`](../../PhilosophyLean/RelativityBooks.lean#L4345)

设门槛不超过 999，相信这项落空的预报就会犯错，玛丽没有犯错，且已承认预报可能落空。则达到门槛不能保证她相信预报。若仍假定达到门槛即相信，就会把相信预报和承认它可能落空一起归给她。

~~~text
∀(b, mistake, might : Prop) (threshold : ℕ) . threshold ≤ 999 ⟶ (b ⟶ mistake) ⟶ ¬mistake ⟶ might ⟶ ¬(threshold ≤ 999 ⟶ b) ∧ ((threshold ≤ 999 ⟶ b) ⟶ b ∧ might)
~~~

**范围**　后一合取用到了真诚承认例外的前提。把这种合说评为不理性另需论证。

### 4246

校读　[`forecastAndMistake`](../../PhilosophyLean/RelativityBooks.lean#L4353)

有这样的取值，机会和置信都取自然数 999，置信达到门槛 999，而事件没有发生。这里用千分数记数。

~~~text
∃(chance, credence : ℕ) (actual : 𝔹) . chance = 999 ∧ credence = chance ∧ actual = false ∧ 999 ≤ credence ∧ actual = false
~~~

**范围**　严格说这里算到达标且事假。还须采用门槛归信和错误标准，才得出她另有错误信念。预报准确与毫无错误要分别核实。

## 合取低过门槛的可能性与常见程度

[§8.4.4 第 213–214 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=223>)

> reflectively endorses

作者把两个合取项都信而不信合取的事例，同两项置信均过线而合取未过线的事例相照，要求保留主体对自己态度的自知和反思认可。他在意这种组合有多常见。

### 4247

例证　[`conjunctionAtAnyLine`](../../PhilosophyLean/RelativityBooks.lean#L4362)

对零与一之间的任意有理门槛 m/n，给同真、仅前真、仅后真、同假各 3m−1、2、2、3(n−m−1) 份。总共 3n 份，每一项各占 3m+1，合取却只有 3m−1。

~~~text
∀(m, n : ℕ) . 0 < m ⟶ m < n ⟶ (∃(both, first, second, neither : ℕ) . ((both + first) + second) + neither = 3 · n ∧ 3 · m < both + first ∧ 3 · m < both + second ∧ both < 3 · m)
~~~

**范围**　都严格离开门槛，达标含不含等号不影响这例。它只给出可构造性。

### 4248

推论　[`frequencyTransfer`](../../PhilosophyLean/RelativityBooks.lean#L4370)

若相信恰为达到同一门槛，且保留同一组资格条件，每位主体出现信两项却不信合取，恰在两项达标而合取不达标时。

~~~text
∀(S : 𝒰) (shared : S → Prop) (b : S → 𝔹 → 𝔹 → Prop) (c : S → 𝔹 → 𝔹 → ℕ) (t : ℕ) . (∀(s : S) (x, y : 𝔹) . b(s, x, y) ↔ t ≤ c(s, x, y)) ⟶ (∀(s : S) . shared(s) ∧ b(s, true, false) ∧ b(s, false, true) ∧ ¬b(s, true, true) ↔ shared(s) ∧ t ≤ c(s, true, false) ∧ t ≤ c(s, false, true) ∧ c(s, true, true) < t)
~~~

**范围**　形式上取含等号的达标，第 214 页列的是严格过线。频率能否由一边转给另一边要保持样本与标准一致。

## 第二掷以后还有正面的概率

[§8.5.1 第 215 页，对读 §8.2 第 201–202 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> after the second

第 215 页又把「第二掷以后有正面」列为概率一。照第 201 页的停掷规则，头两掷都正便不再掷，恰好挡去四分之一的开局。原来 C 问的是第一掷以后，头两掷都正已经满足 C。

### 4249

校读　[`stoppingMatters`](../../PhilosophyLean/RelativityBooks.lean#L4158)

四种开局各 n 份，n 为正，每种开局符合条件的份数至多 n，两正开局为零。合计至多 3n，低于总共的 4n。

~~~text
∀(afterTwo : Pair → ℕ) (n : ℕ) . 0 < n ⟶ (∀(i : Pair) . afterTwo(i) ≤ n) ⟶ (∀(i : Pair) . firstTwo(i) ⟶ afterTwo(i) = 0) ⟶ ([count : ℕ ≔ ((afterTwo(⟨true, true⟩) + afterTwo(⟨true, false⟩)) + afterTwo(⟨false, true⟩)) + afterTwo(⟨false, false⟩)] count ≤ 3 · n ∧ count < 4 · n)
~~~

**范围**　要把它读成四分之三的上界，须两掷独立公平。其余开局的尾部还没计入成功率。

### 4364

辅助引理　[`earliestHead`](../../PhilosophyLean/RelativityBooks.lean#L5476)

尾序列有正面，当且仅当其中有一次正面，在它之前的尾部投掷全为反面。

~~~text
∀(s : ℕ → 𝔹) . reachedHead(s) ↔ ever(s)
~~~

**范围**　用自然数的最早出现位置，找出停掷前实际能掷到的第一枚尾部正面。

### 4250

概念与条件　[`literalReading`](../../PhilosophyLean/RelativityBooks.lean#L5492)

把余下的结果预先备好，第二掷以后实际再有正面，恰在前两掷未同正且备用序列有正面时。前两掷同正则不可能。

~~~text
∀(i : Pair) (s : ℕ → 𝔹) . (afterSecond(i, s) ↔ ¬firstTwo(i) ∧ ever(s)) ∧ (afterSecond(⟨true, true⟩, s) ↔ ⊥)
~~~

**范围**　只要开头尚未停，到备用序列首次正面以前就不会停。未用到的结果不算实际掷出。

### 4251

推论　[`finiteCounts`](../../PhilosophyLean/RelativityBooks.lean#L6332)

再备 m 掷，三种未停开局共 3(2ᵐ−1) 种后续达成目标。若四种开局都继续，则有 4(2ᵐ−1) 种。

~~~text
∀(m : ℕ) . [hits : ℕ ≔ ((stoppedCount(⟨true, true⟩, m) + stoppedCount(⟨true, false⟩, m)) + stoppedCount(⟨false, true⟩, m)) + stoppedCount(⟨false, false⟩, m)] hits + 3 = 3 · 2 ^ m ∧ 4 · hitCount(m) + 4 = 4 · 2 ^ m
~~~

**范围**　分别把未用的位置任意补满。每个可继续的开局仅全反的尾串没有正面。

### 4365

辅助引理　[`finiteTailError`](../../PhilosophyLean/RelativityBooks.lean#L5512)

任给自然数 q，可选 m 使 3q 小于 4·2ᵐ，三个未停开局的成功串数加三正好是 3·2ᵐ。

~~~text
∀(q : ℕ) . ∃(m : ℕ) . 3 · (2 ^ m ∸ 1) + 3 = 3 · 2 ^ m ∧ 3 · q < 4 · 2 ^ m
~~~

**范围**　q 为正时，有限比例距四分之三可小于 1/q。计数仍保留那三条全反尾串。

### 4252

推论　[`exactThreeQuarters`](../../PhilosophyLean/RelativityBooks.lean#L5502)

各开局同重 n 且为正，沿用第 202 页对尾部失败权重相等又折半的前提，失败权重为零。照停掷规则成功重 3n，若都继续则为 4n。

~~~text
∀(n, a, b : ℕ) . 0 < n ⟶ a = b ⟶ a + a = b ⟶ ([stopped : ℕ ≔ ((n ∸ a) + (n ∸ a)) + (n ∸ a)] [continued : ℕ ≔ stopped + (n ∸ a)] stopped = 3 · n ∧ continued = 4 · n ∧ stopped < continued)
~~~

**范围**　四分之三与一的区别来自是否真掷出后续。无限尾部概率仍依赖所给关系。

## 给对手向上满权重以后

[§§8.5.2–8.5.3 第 215 页，参第 207–209 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>)

> irrational to be indifferent

作者回到第三章的作答条件。若信对手会向上，预取此事就应保留当前的作答方式。第 215 页把无差异判为不合理，这比只要求最大化期望多了一步。

### 4253

概念与条件　[`decidingColumn`](../../PhilosophyLean/RelativityBooks.lean#L6838)

另有一题已排除对手向下，可见 Given 成立。若当前关心向上是否弱支配向下，信念的两项条件都通过，恰在当前表本来已无对手向下时。

~~~text
∀(live : 𝔹 → Prop) . Given(comparison(live), otherUp) ∧ (BeliefConditions(comparison(live), otherUp) ↔ ¬live(false))
~~~

**范围**　此处加条件是在当前表内再删列。若原先留着向下，唯一能严格胜出的那一列就会丢掉。

### 4254

例证　[`sameForecastDifferentQuestions`](../../PhilosophyLean/RelativityBooks.lean#L6862)

双方给向上满权重时互为最佳回应，两种出牌期望相同。当前表仅留对手向上，两项信念检验都通过。全表都留着就不能都通过。

~~~text
∀(d : ℕ) . upDown(d, d, d) ∧ weighted(arrow, false, d, 0) = weighted(arrow, true, d, 0) ∧ BeliefConditions(comparison(otherUp), otherUp) ∧ ¬BeliefConditions(comparison(λ(x : 𝔹) . ⊤), otherUp)
~~~

**范围**　概率解释取正总重。两次计算只改变是否保留零权重列。

### 4255

推论　[`preferenceTransfer`](../../PhilosophyLean/RelativityBooks.lean#L4380)

若当前关心这项比较，p 通过两项信念检验，预取 p 时的肯定答复便也适用于直接作答。

~~~text
∀(Q, W : 𝒰) (d : Dispositions(Q, W, Prop)) (p : W → Prop) (q : Q) . interested(d, q) ⟶ BeliefConditions(d, p) ⟶ supposing(d, p, q) ⟶ plain(d, q)
~~~

**范围**　这里只用了 RCQ 传递答复。要据此谈向上优于向下，仍得说明为什么无差异不合宜。

## 使用前提的风险与行为失当的来由

[§8.5.4 第 216 页，参第 145–146、197 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=225>)

> seriously mistaken belief

柯拉琳的赌注说明可能需要同时说明两件事，预取年份为何可受批评，以及她为何会这么选。若她严重误解了所面对的选择，后者就要追到这项误解。

### 4256

推论　[`groundsOfCriticism`](../../PhilosophyLean/RelativityBooks.lean#L4385)

给定风险异议成立且能推出信念不合理或另有严重错误，再给定严重错误会排除以该风险解释行为失当，则保留信念合理性就须有严重错误，而失当若确由风险解释则信念不合理。

~~~text
∀(rational, riskObjection, serious, becauseRisk : Prop) . (riskObjection ⟶ ¬rational ∨ serious) ⟶ (serious ⟶ ¬becauseRisk) ⟶ riskObjection ⟶ (rational ⟶ serious) ∧ (becauseRisk ⟶ ¬rational)
~~~

**范围**　「应受批评」和「为什么行为失当」分作两个命题。这里用的是两条关于行为归因的前提。

## 帕尔温看见拉胡尔与两个期望值

[§§9.1–9.2 第 217–219 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=227>)

> average

平时看见拉胡尔在餐馆，帕尔温可以直接据此推理。进入游戏，这点能否仍作证据成了待定项 p。先只增加一道题，选项 o 的期望值是否至少为 x。作者试取仅凭背景 K 和再加 p 两种估值的平均，作为知识的必要检验。

### 4257

例证　[`manyAverages`](../../PhilosophyLean/RelativityBooks.lean#L4401)

若两次给蓝真估 45 和 50，等权平均只有 47.5。其实只要给 45 正权重，另一项给任意非负权重，均值都小于 50。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ a · 45 + b · 50 < (a + b) · 50 ∧ 45 + 50 < 2 · 50
~~~

**范围**　本例能排除蓝真，却没有独自挑出等权分法。原来的简单方案还只允许一个证据项待定。

## 把取盒和解释行为写成博弈

[§9.3 第 219–221 页，表 9.1、9.2](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=229>)

> The Interpretation Game

从哈珀写成博弈的纽科姆问题，韦瑟森引出一位理想解释者。行动者按实际拥有的证据最大化期望效用，解释者归给他一套证据，使已选行动合理。表 9.2 里，p 若未列入，只有九成把握，赌赢得 1，赌输失 100。

### 4258

例证　[`newcombGame`](../../PhilosophyLean/RelativityBooks.lean#L4411)

固定预测，取两盒都比只取一盒多得 1。预测者要猜准，双方互为最佳回应的纯选择只剩取两盒并预言取两盒。

~~~text
∀(one, prediction : 𝔹) . mutualBest(boxes, predictionScore, one, prediction) ↔ one = false ∧ prediction = false
~~~

**范围**　这是同时博弈的表内结论。预测和行动之间另有依赖关系时，须核对能否固定预测比较。

### 4259

校读　[`coordination`](../../PhilosophyLean/RelativityBooks.lean#L4418)

表 9.2 中拒赌能达到人的最大收益，恰在解释者未纳入 p 时。这也恰好是拒赌构成均衡的条件。

~~~text
∀(e : 𝔹) . ((∀(other : 𝔹) . human(other, e) ≤ human(false, e)) ↔ e = false) ∧ (Nash(false, e) ↔ e = false)
~~~

**范围**　第 220 页第二项协调也写了纳入 p，却让人只按 K 行动。按表 9.2 右下格应读作未纳入。

### 4358

辅助引理　[`binaryCases`](../../PhilosophyLean/RelativityBooks.lean#L4424)

一种性质对布尔域全体成立，恰在假、真两个输入上都成立。

~~~text
∀(p : 𝔹 → Prop) . (∀(b : 𝔹) . p(b)) ↔ p(false) ∧ p(true)
~~~

**范围**　把检查是否有利可图的单方改选展开到表中的两个选项。

### 4352

概念与条件　[`interpreter_equilibria`](../../PhilosophyLean/RelativityBooks.lean#L726)

人的接受与解释者的纳入两标记相同，恰为纯策略纳什均衡。

~~~text
∀(a, e : 𝔹) . Nash(a, e) ↔ a = e
~~~

**范围**　两种配合各自经得起单方改选，单凭均衡还选不出哪一种。

## 解释博弈的风险比较

[§§9.3–9.4 第 221–223 页，表 9.2、9.3](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=231>)

> risk-optimal

给对方两种选择同等权重，比较自己的总收益。下注若计入 p 得 1，不计入得负 9.1，拒赌都得零。解释者只要配合成功就得一。此处依第 222 页的表内条件检验风险优势。

### 4260

推论　[`pareto_and_risk`](../../PhilosophyLean/RelativityBooks.lean#L741)

两处配合都是均衡。接受并纳入使人得益更多、解释者得益相同，却过不了总收益检验。拒绝并排除能通过。

~~~text
Nash(true, true) ∧ Nash(false, false) ∧ human(true, true) > human(false, false) ∧ interpreter(true, true) = interpreter(false, false) ∧ ¬RiskTest(true, true) ∧ RiskTest(false, false)
~~~

**范围**　两种判定分别比较已协调的结果与面对两种可能应对的总分。

### 4353

推论　[`decline_selected`](../../PhilosophyLean/RelativityBooks.lean#L734)

同时要求纯均衡和双方各自的总分不低于改选，只有拒赌且不纳入 p 通过。

~~~text
∀(a, e : 𝔹) . Nash(a, e) ∧ RiskTest(a, e) ↔ a = false ∧ e = false
~~~

**范围**　解释者两种总分相同，排除另一均衡的严格差别来自人的总分。

### 4261

例证　[`stakes_and_evidence`](../../PhilosophyLean/RelativityBooks.lean#L766)

输额为 100 时，恰有拒赌且不纳入 p 这一种配合通过筛选，人的收益表在各格都与原表相同。输额为 11 时，恰有下注且纳入 p 这一种配合通过。

~~~text
(∀(a, e : 𝔹) . screened(100, a, e) ↔ a = false ∧ e = false) ∧ (∀(a, e : 𝔹) . screened(11, a, e) ↔ a = true ∧ e = true) ∧ (∀(a, e : 𝔹) . betReturn(100, a, e) = human(a, e))
~~~

**范围**　两表都把人的效用按十分之一为单位表示，解释者仍按配合与否计分。

### 4262

推论　[`doubleBest`](../../PhilosophyLean/RelativityBooks.lean#L4435)

输额 L 大于 9，纳入时下注得 10，不纳入得 9−L，拒赌都为零。双方互为最佳回应恰好就是配合成功。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ (∀(a, e : 𝔹) . (∀(b : 𝔹) . betReturn(loss, b, e) ≤ betReturn(loss, a, e)) ∧ (∀(f : 𝔹) . interpreter(a, f) ≤ interpreter(a, e)) ↔ a = e)
~~~

**范围**　这个范围只保证两处严格协调，风险筛选还有另一条分界。

### 4263

校读　[`stagRange`](../../PhilosophyLean/RelativityBooks.lean#L4473)

把表 9.3 下的八项大小关系代入表 9.2 的变式，它们同时成立恰在 L 大于 19 时。

~~~text
∀(loss : ℤ) . stag(betReturn(loss), interpreter) ↔ 19 < loss
~~~

**范围**　第 222 页第 5 项规定行方严格偏好左上，紧跟的文字却说无人偏好左上。数式和随后一句支持前一种读法。

### 4264

概念与条件　[`evidenceBoundary`](../../PhilosophyLean/RelativityBooks.lean#L4441)

L 大于 9 时，一项选择通过筛选，当且仅当接受并纳入且 L 不超过 19，或拒绝并排除且 L 不低于 19。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ (∀(a, e : 𝔹) . screened(loss, a, e) ↔ a = true ∧ e = true ∧ loss ≤ 19 ∨ a = false ∧ e = false ∧ 19 ≤ loss)
~~~

**范围**　等于 19 时两者均过，因为总分检验允许同分。表 9.3 第 7 项则用严格大于。

### 4270

校读　[`midpointAndScreen`](../../PhilosophyLean/RelativityBooks.lean#L4456)

在这个范围内，接受并纳入过关恰在两种下注估值之和非负，拒绝并排除过关则恰在总和非正。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ (screened(loss, true, true) ↔ 0 ≤ betReturn(loss, true, true) + betReturn(loss, true, false)) ∧ (screened(loss, false, false) ↔ betReturn(loss, true, true) + betReturn(loss, true, false) ≤ 0)
~~~

**范围**　第 226 页把满足第 218 页不等式连到排除。此例中至少达到退出值支持纳入，平局还同时支持排除。

## 餐馆例的收益有一格打平

[§9.4 第 226 页，对读第 44–45、217–221 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=235>)

> Parveen and Rahul

再把解释者的目标用回餐馆。蓝真在未纳入 p 时只值 45，纳入时值 50。红真始终值 50。若解释者只求使行动达到可得的最高期望值，红真对两种证据归属都不挑剔。

### 4271

校读　[`weakInsteadOfStrict`](../../PhilosophyLean/RelativityBooks.lean#L6359)

蓝真在两列都不高于红真，缺 p 时较低，有 p 时相等。表 9.3 的严格协调条件由此失效，解释者看到红真，给哪种证据都得 1。

~~~text
(∀(e : 𝔹) . value(true, e) ≤ value(false, e)) ∧ value(true, false) < value(false, false) ∧ value(true, true) = value(false, true) ∧ ¬stag(value, credit) ∧ credit(false, true) = 1 ∧ credit(false, false) = 1
~~~

**范围**　纳入后只有平局，缺少第 1 项要求的严格胜出。

### 4272

概念与条件　[`redDoesNotSettle`](../../PhilosophyLean/RelativityBooks.lean#L6366)

双方互为最佳回应，恰当且仅当选红真或纳入 p。四格中只有选蓝真且排除 p 不行。

~~~text
∀(blue, e : 𝔹) . (∀(i : 𝔹) . value(i, e) ≤ value(blue, e)) ∧ (∀(j : 𝔹) . credit(blue, j) ≤ credit(blue, e)) ↔ blue = false ∨ e = true
~~~

**范围**　由红真这次实际选择本身，不能反推出解释者会排除 p。

### 4273

推论　[`licenseNeeded`](../../PhilosophyLean/RelativityBooks.lean#L6373)

若一切获准选择只能是红真，且纳入 p 就许可该列中每个最优选项，则 p 不能纳入。

~~~text
∀(permitted : 𝔹 → Prop) (included : Prop) . (∀(i : 𝔹) . permitted(i) ⟶ i = false) ⟶ (included ⟶ (∀(i : 𝔹) . (∀(j : 𝔹) . value(j, true) ≤ value(i, true)) ⟶ permitted(i))) ⟶ ¬included
~~~

**范围**　关键是纳入会许可并列的蓝真。这里回用第二章的唯一许可判断，尚未从失去证据地位推出失知。

## 猎鹿的两个协调点和精确信息

[§9.4 第 223–226 页，表 9.4、9.5](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=233>)

> Table 9.5

取卢梭猎鹿的场面，双方都留下才各得 4，单独守候得零，追兔稳得 3。把 3 换成 x，并使双方各获关于 x 的信号。韦瑟森在第 225 页修正早年的看法，把都精确知道收益的情形单独处理。

### 4266

校读　[`stagTable`](../../PhilosophyLean/RelativityBooks.lean#L4486)

任取整数 d 和 x，取兔得 x，独自猎鹿得零，共同猎鹿各得 4d。此表满足表 9.3 的八项条件，当且仅当 2d\<x\<4d。

~~~text
∀(d, x : ℤ) . stag(row(d, x), λ(a, b : 𝔹) . row(d, x, b, a)) ↔ 2 · d < x ∧ x < 4 · d
~~~

**范围**　满足该不等式就有 d\>0，此时同除 d 还原为取兔得 x/d。书页 224 有一句把 Bb 称为帕累托最优。依表在这个区间双方都更喜欢 Aa，即一起猎鹿。

### 4267

推论　[`preciseSignals`](../../PhilosophyLean/RelativityBooks.lean#L4491)

兔收益用 x/d 表示，0\<x\<4d。在精确信息的表中，纯策略组合是均衡当且仅当双方选择相同。共同猎鹿时行方的收益严格高于共同取兔时。

~~~text
∀(d, x : ℤ) . 0 < x ⟶ x < 4 · d ⟶ (∀(a, b : 𝔹) . (completeGame(d, x, a, b) ↔ a = b) ∧ row(d, x, false, false) < row(d, x, true, true))
~~~

**范围**　即使每个正误差情形都有特定选择，也没有靠这项计算删去零误差时的另一个均衡。

### 4265

概念与条件　[`sameCutoff`](../../PhilosophyLean/RelativityBooks.lean#L6020)

表 9.2 中 L 大于 9 时，人的无差异点是纳入概率 (L−9)/(L+1)，解释者的是二分之一。若用表 9.5 同一个 x/(4d) 同时配准二者，恰须 L 等于 19。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ((∃(x, d : ℤ) . 0 < d ∧ (4 · d) · (loss − 9) = x · (loss + 1) ∧ 4 · d = x · 2) ↔ loss = 19)
~~~

**范围**　表 9.2 的原输额 100 不满足此式。将对称表的删除论证用于原表还要说明两边各自的界限。

### 4268

推论　[`imperfectInformation`](../../PhilosophyLean/RelativityBooks.lean#L4499)

若仍有两种可能情况且待估的值不同，就没有一个答案在所有可能情形都恰好报准。

~~~text
∀(W, V : 𝒰) (live : W → Prop) (price : W → V) (u, v : W) . live(u) ⟶ live(v) ⟶ price(u) ≠ price(v) ⟶ ¬(∃(answer : V) . ∀(w : W) . live(w) ⟶ answer = price(w))
~~~

**范围**　应用于人的证据反思有限时，要确认未分清的证据归属确会改变所问期望值。

### 4269

反例　[`irrelevantEvidence`](../../PhilosophyLean/RelativityBooks.lean#L4505)

可让 p 在一处属证据、另一处不属证据，行动收益却始终为零，统一答复仍正确。

~~~text
∃(e : 𝔹 → Prop) (value : 𝔹 → ℕ) . e(true) ∧ ¬e(false) ∧ (∃(answer : ℕ) . ∀(w : 𝔹) . answer = value(w))
~~~

**范围**　这是与收益无关的证据变动。表 9.2 的下注会受影响，影响幅度和信号分布仍须具体给定。

## 从信号反推兔收益的范围

[§9.4.1 第 226–227 页，表 9.5 在第 224 页，另见第 230 页注 4、5](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> posterior distribution

x 在负一至五间均匀。给定 x，两人的信号独立、均匀且至多偏离四分之一。以下取正整数 k，以 d=4k 为公分母，写 x、s 的整数分子。令 A 为猎鹿、B 为取兔，信号高过切换点便选 B，依第 227 页和收益表修正第 224 页的反向表述。

### 4366

概念与条件　[`posteriorSlice`](../../PhilosophyLean/RelativityBooks.lean#L5532)

x 落在端点 max(−4k,s−k)、min(20k,s+k) 之间，等价于它在先验范围内且它能发出信号 s。

~~~text
∀(k, s, x : ℤ) . left(k, s) ≤ x ∧ x ≤ right(k, s) ↔ (−4 · k ≤ x ∧ x ≤ 20 · k) ∧ x − k ≤ s ∧ s ≤ x + k
~~~

**范围**　这一步给相容范围。要在这个范围上取均匀后验，还用到了先验和误差的密度均匀。

### 4275

推论　[`interiorMean`](../../PhilosophyLean/RelativityBooks.lean#L5540)

当 −3k≤s≤19k，截面宽为 2k，右端平方减左端平方等于两倍 s 乘宽度。

~~~text
∀(k, s : ℤ) . −3 · k ≤ s ∧ s ≤ 19 · k ⟶ right(k, s) − left(k, s) = 2 · k ∧ right(k, s) · right(k, s) − left(k, s) · left(k, s) = (s + s) · (right(k, s) − left(k, s))
~~~

**范围**　对均匀截面按长度归一化才得条件均值 s。读作均值要求截面有正长度。

### 4276

推论　[`signalDensity`](../../PhilosophyLean/RelativityBooks.lean#L5928)

取正整数 k 和整数信号 s。截面宽在 \[−5k,−3k\] 是 s+5k，在 \[−3k,19k\] 是 2k，在 \[19k,21k\] 是 21k−s。任将 s 换成 16k−s，左右端点都反射到各自另一端关于 8k 的对称点。两块三角形与中间矩形的面积加倍合计 2(2k)² + 2(22k)(2k)，等于 2(24k)(2k)。

~~~text
∀(k, s : ℤ) . 0 < k ⟶ (−5 · k ≤ s ⟶ s ≤ −3 · k ⟶ right(k, s) − left(k, s) = s + 5 · k) ∧ (−3 · k ≤ s ⟶ s ≤ 19 · k ⟶ right(k, s) − left(k, s) = 2 · k) ∧ (19 · k ≤ s ⟶ s ≤ 21 · k ⟶ right(k, s) − left(k, s) = 21 · k − s) ∧ left(k, 16 · k − s) = 16 · k − right(k, s) ∧ right(k, 16 · k − s) = 16 · k − left(k, s) ∧ 2 · ((2 · k) · (2 · k)) + 2 · ((22 · k) · (2 · k)) = 2 · ((24 · k) · (2 · k))
~~~

**范围**　按原单位还原并归一化，中央信号密度为六分之一。两端的三角形区域不能直接沿用中央的条件均值。

### 4367

例证　[`truncatedEdge`](../../PhilosophyLean/RelativityBooks.lean#L5550)

取 k=4、s=80，即信号为 5，x 只在 76 到 80 之间。中点小于信号，最低也高于 64，即实际收益 4。

~~~text
left(4, 80) = 76 ∧ right(4, 80) = 80 ∧ left(4, 80) + right(4, 80) < 2 · 80 ∧ 4 · 16 < left(4, 80)
~~~

**范围**　第 230 页注 4 提到选 a，但此时精确方的 x 高过 4，依表应选 b。注 5 的行方也应取 B。

## 先剔除最外侧的切换点

[§9.4.1 第 227 页，参第 224 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> guaranteed to return

双方在收到信号之前选策略，书中先以切换点代表策略。信号高于切换点取兔，低于它猎鹿。把两个切换点之间改变了行动的整段收益合起来看，才能检验策略的事前优劣。

### 4274

推论　[`initialBounds`](../../PhilosophyLean/RelativityBooks.lean#L4523)

误差至多 k，若 s 大于 17k 则 x 大于 16k，若 s 小于 −k 则 x 小于零。

~~~text
∀(k, x, s : ℤ) . s − k ≤ x ∧ x ≤ s + k ⟶ (17 · k < s ⟶ 16 · k < x) ∧ (s < −k ⟶ x < 0)
~~~

**范围**　还原为 4.25 和负 0.25 两端。前一范围内猎鹿最多得 4，后一范围取兔连零也达不到。

### 4277

推论　[`startDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5942)

取 k\>0、b\>17k，令 c 为 b 和 19k 中较小者，则 17k\<c≤b，c≤19k，且 (c−17k)(c−15k)\>0。任给 s 和 x，若 s\>17k 且 x 不小于左端点，便有 x\>16k 和 16k−x\<0。若 s\<−k 且 x 不大于右端点，便有 x\<0。

~~~text
∀(k, b : ℤ) . 0 < k ⟶ 17 · k < b ⟶ ([c : ℤ ≔ min(b, 19 · k)] 17 · k < c ∧ c ≤ b ∧ c ≤ 19 · k ∧ 0 < (c − 17 · k) · (c − 15 · k) ∧ (∀(s, x : ℤ) . 17 · k < s ⟶ left(k, s) ≤ x ⟶ 16 · k < x ∧ 16 · k − x < 0) ∧ (∀(s, x : ℤ) . s < −k ⟶ x ≤ right(k, s) ⟶ x < 0))
~~~

**范围**　乘积对应把 s−16k 在这段积分后加倍。高端原动作至多得 4，书页 227 说保证得 4 过强。

## 双噪声下两人配合的面积

[§9.4.1 第 227–228 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=237>)

> slightly less than

给本方内段信号 s，记对方切换点为 y，间距 z=y−s。对方信号低于 y 才配合猎鹿，提高 y 会提高或保持配合机会。第 227 页一处写成切换点越低越好，紧接着取 y 作上界须按相反方向理解。

### 4279

概念与条件　[`squareSection`](../../PhilosophyLean/RelativityBooks.lean#L5558)

各数取整数。令 z=y−s，x=s−k+t，对方信号 x−k+u 低于 y 当且仅当 u \< 2k+z−t。若 0 ≤ z ≤ 2k 且 0 ≤ t ≤ 2k，则截线长在 t ≤ z 时为 2k，在 t \> z 时为 2k+z−t。

~~~text
∀(k, s, y, t, u : ℤ) . ((((s − k) + t) − k) + u < y ↔ u < (2 · k + (y − s)) − t) ∧ (0 ≤ y − s ⟶ y − s ≤ 2 · k ⟶ 0 ≤ t ⟶ t ≤ 2 · k ⟶ slice(2 · k, y − s, t) = (if t ≤ y − s then 2 · k else (2 · k + (y − s)) − t))
~~~

**范围**　两项平移后的坐标各在 0 至 2k 间。以面积计概率依赖均匀后验和给定 x 的条件独立。

### 4280

推论　[`sectionIntegral`](../../PhilosophyLean/RelativityBooks.lean#L5574)

对边长 w 的方形，0≤z≤w 时有利面积可拆成宽 z 的矩形和余下梯形。换成负 z 后只余直角三角形，两面积之和等于整方形。

~~~text
∀(w, z : ℤ) . 0 < w ⟶ 0 ≤ z ⟶ z ≤ w ⟶ squareMass(w, z) = z · (slice(w, z, 0) + slice(w, z, z)) + (w − z) · (slice(w, z, z) + slice(w, z, w)) ∧ squareMass(w, −z) = (w − z) · (slice(w, −z, 0) + slice(w, −z, w − z)) ∧ squareMass(w, z) + squareMass(w, −z) = 2 · (w · w)
~~~

**范围**　程序存两倍面积，故和为 2w²。截线端点的严格不等号不影响长度。

### 4368

辅助引理　[`supportEnds`](../../PhilosophyLean/RelativityBooks.lean#L5599)

偏移达到 w，任一截线都长 w，两倍面积为 2w²。偏移不高于负 w，各截线长和面积都为零。

~~~text
∀(w, z, t : ℤ) . 0 ≤ t ∧ t ≤ w ⟶ (w ≤ z ⟶ slice(w, z, t) = w ∧ squareMass(w, z) = 2 · (w · w)) ∧ (z ≤ −w ⟶ slice(w, z, t) = 0 ∧ squareMass(w, z) = 0)
~~~

**范围**　此处 w=2k，换算后偏离半个单位便到边界。

### 4278

辅助引理　[`twoTriangles`](../../PhilosophyLean/RelativityBooks.lean#L4528)

从整方形减去角上的三角形，收益分子 4d²−2(d−2z)² 可写成 2d²+8zd−8z²。

~~~text
∀(d, z : ℤ) . 4 · (d · d) − 2 · ((d − 2 · z) · (d − 2 · z)) = (2 · (d · d) + 8 · (z · d)) − 8 · (z · z)
~~~

**范围**　在 0≤z≤d/2 才用这项面积解释。除以 d² 再除以 4 得配合概率。

### 4281

概念与条件　[`fromSquare`](../../PhilosophyLean/RelativityBooks.lean#L5649)

双噪声模型中，取整数 k\>0，任给整数偏移 z。式 plusA(true,k,z) 等于边长 2k 的方形中两倍有利面积与整个方形面积的差乘以 8。

~~~text
∀(k, z : ℤ) . 0 < k ⟶ plusA(true, k, z) = 8 · (squareMass(2 · k, z) − (2 · k) · (2 · k))
~~~

**范围**　在奖金模型中以 d=4k，plusA 对应猎鹿收益减去 2 后再乘 d²。这一项计算两段 rise 的差。面积公式也包括越过边界后的常值。

## 表 9.6 的十轮上界

[§9.4.1 第 228–229 页，表 9.6](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=238>)

> Upper Bound on Threshold

把原上界、本方无差异的信号都减去基准 2，再以 d 为分母，分别记分子 h、t，取 z=h−t。由对方切换点不超过原上界，得到本方切换点也不超过新上界。第 228 页相连两处大于等于号应随此方向改读。

### 4282

概念与条件　[`atIndifference`](../../PhilosophyLean/RelativityBooks.lean#L4547)

当 h=t+z，等式 td=8zd−8z² 恰等价于 hd=9zd−8z²。

~~~text
∀(d, h, t, z : ℤ) . h = t + z ⟶ (t · d = excess(d, z) ↔ h · d = previous(d, z))
~~~

**范围**　前式使取兔与猎鹿同值，后式用旧界定位间距。趋近 2 的是切换点界限，实际收到的信号仍随机。

### 4359

辅助引理　[`triangleOrder`](../../PhilosophyLean/RelativityBooks.lean#L4539)

间距由 z 增至 t，若 0≤z\<t≤d/2，两条多项式 9zd−8z² 与 8zd−8z² 都严格上升。

~~~text
∀(d, z, t : ℤ) . 0 ≤ z ⟶ z < t ⟶ 2 · t ≤ d ⟶ previous(d, z) < previous(d, t) ∧ excess(d, z) < excess(d, t)
~~~

**范围**　在允许的间距内可据此夹逼根。超出半宽就不能再这样定位。

### 4283

校读　[`tenRounds`](../../PhilosophyLean/RelativityBooks.lean#L4568)

用一千万倍的整数区间逐轮夹住间距与新界。首两轮精确为 4.250、3.875，随后得到 3.599、3.378、3.195、3.041、2.910、2.798、2.701、2.617。

~~~text
4 · 22500000 = (9 : ℤ) · 10000000 ∧ certifiedRows(22500000, 22500000, ⟨3750000, ⟨3750000, ⟨18750000, ⟨18750000, 3875⟩⟩⟩⟩ ∷ ⟨2760889, ⟨2760891, ⟨15989105, ⟨15989113, 3599⟩⟩⟩⟩ ∷ ⟨2211168, ⟨2211171, ⟨13777932, ⟨13777947, 3378⟩⟩⟩⟩ ∷ ⟨1827868, ⟨1827871, ⟨11950062, ⟨11950079, 3195⟩⟩⟩⟩ ∷ ⟨1538063, ⟨1538067, ⟨10411993, ⟨10412016, 3041⟩⟩⟩⟩ ∷ ⟨1309257, ⟨1309261, ⟨9102732, ⟨9102757, 2910⟩⟩⟩⟩ ∷ ⟨1123643, ⟨1123648, ⟨7979085, ⟨7979117, 2798⟩⟩⟩⟩ ∷ ⟨970242, ⟨970247, ⟨7008840, ⟨7008873, 2701⟩⟩⟩⟩ ∷ ⟨841740, ⟨841745, ⟨6167099, ⟨6167133, 2617⟩⟩⟩⟩ ∷ []) = true
~~~

**范围**　核验的是每行界限和舍入区间。表列保留三位小数，书页 228 所称三位有效数字不合表格。

## 只有行方收到带误差信号

[§9.4.2 第 230–231 页，对读第 227 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=239>)

> Making One Signal Precise

列方精确看见 x。行方信号在 x 两侧各四分之一，且低于行方切换点 y 才猎鹿。列方若也猎鹿，按这段长度占比乘 4 算收益。这里把书页 231 的方向、概率、收益分别复算。

### 4369

概念与条件　[`uniformCdf`](../../PhilosophyLean/RelativityBooks.lean#L5621)

取 k\>0。偏移 z 不超过 −k 时，下段长度为零。在 −k≤z≤k 时长度为 k+z，z≥k 时为 2k。任意相反偏移处的两段长度相加都等于 2k。

~~~text
∀(k, z : ℤ) . 0 < k ⟶ (z ≤ −k ⟶ lengthBelow(k, z) = 0) ∧ (−k ≤ z ⟶ z ≤ k ⟶ lengthBelow(k, z) = k + z) ∧ (k ≤ z ⟶ lengthBelow(k, z) = 2 · k) ∧ lengthBelow(k, z) + lengthBelow(k, −z) = 2 · k
~~~

**范围**　若换由行方推列方的精确信号，要求行方的后验区间没有被先验边缘截短。

### 4284

校读　[`uniformLength`](../../PhilosophyLean/RelativityBooks.lean#L4585)

任给整数 k、z，4(k＋z) 乘 4k 等于 (2·4k＋8z) 乘 2k。

~~~text
∀(k, z : ℤ) . (4 · (k + z)) · (4 · k) = (2 · (4 · k) + 8 · z) · (2 · k)
~~~

**范围**　用在书页 231 的算例时，另取 k＞0、d＝4k、0≤z≤k。在相应的均匀区间中，配合概率是 (k＋z)/(2k)。交叉相乘的恒等式使四倍概率等于 2＋8z/d，书中把实际距离的一次项系数写成 4。

### 4370

概念与条件　[`fromLine`](../../PhilosophyLean/RelativityBooks.lean#L5680)

单噪声模型中，取整数 k\>0、d=4k。任给整数偏移 z，以切换点以下的长度减去半宽 k，再乘 8d，所得恰是 plusA(false,k,z)。

~~~text
∀(k, z : ℤ) . 0 < k ⟶ plusA(false, k, z) = 8 · ((lengthBelow(k, z) − k) · (4 · k))
~~~

**范围**　按整段长度 2k 归一化以后，可把 plusA 读作猎鹿收益减去 2 后再乘 d²。端点以外也适用截短后的长度。

### 4286

校读　[`threeReadings`](../../PhilosophyLean/RelativityBooks.lean#L5632)

取 x=22/8、y=23/8。高于 y 的概率为四分之一，印出的式子给八分之五，低于 y 的概率为四分之三。相应的猎鹿收益 1 和 2.5 都小于取兔收益 x，第三种收益 3 大于 x。此时还有 5x\>2+4y 和 9x\<2+8y。

~~~text
[low : ℤ ≔ lengthBelow(2, 23 − 22)] [high : ℤ ≔ 4 − low] [printed : ℤ ≔ 5] 2 · high = 2 ∧ 2 · low = 6 ∧ 4 · (2 · high) < 22 ∧ 4 · printed < 22 ∧ 22 < 4 · (2 · low) ∧ 5 · 22 > 2 · 8 + 4 · 23 ∧ 9 · 22 < 2 · 8 + 8 · 23
~~~

**范围**　只有依行方实际策略取低于 y 的长度才能超过取兔的 2.75。只改概率的比较方向仍要核对系数。

### 4285

反例　[`printedSlopeFails`](../../PhilosophyLean/RelativityBooks.lean#L4597)

同一组数满足间距严格介于零和四分之一。按印式得 20/8，按区间得 24/8，取兔的 22/8 在二者之间。

~~~text
[d : ℤ ≔ 8] [x : ℤ ≔ 22] [y : ℤ ≔ 23] 0 < y − x ∧ 4 · (y − x) < d ∧ 2 · d + 4 · (y − x) < x ∧ x < 2 · d + 8 · (y − x) ∧ 2 · d + 4 · y < 5 · x ∧ 9 · x < 2 · d + 8 · y
~~~

**范围**　两个公式的误差足以逆转严格偏好，连带改变应当删去的切换点。

### 4287

校读　[`preciseColumn`](../../PhilosophyLean/RelativityBooks.lean#L4591)

比较 x 与 2d+8(y−x)，无论哪边严格较大，等价于同方向比较 9x 与 2d+8y。

~~~text
∀(d, x, y : ℤ) . (x < 2 · d + 8 · (y − x) ↔ 9 · x < 2 · d + 8 · y) ∧ (2 · d + 8 · (y − x) < x ↔ 2 · d + 8 · y < 9 · x)
~~~

**范围**　还原实际单位，内段新上界为 (2+8y)/9。较印本 (2+4y)/5 收缩得慢，两者的不动点同为 2。

## 一次剔除所需的上界

[§§9.4.1–9.4.2 第 227–231 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>)

> zig-zag fashion

双噪声与单噪声两种计算可共用一个保守界。仍从 2 起量，以 d=4k 为分母写偏移。以下把猎鹿超出 2 的收益乘 d²，先确定一侧的界，再反射到另一侧。

### 4371

辅助引理　[`reflection`](../../PhilosophyLean/RelativityBooks.lean#L5688)

两种模型中偏移反号，猎鹿的有符号超额收益也恰好反号。

~~~text
∀(two : 𝔹) (k, z : ℤ) . plusA(two, k, −z) = −plusA(two, k, z)
~~~

**范围**　中点两侧的正部相减定义了这个量，前面的面积和长度互补式说明它的解释。

### 4380

辅助引理　[`saturation`](../../PhilosophyLean/RelativityBooks.lean#L5917)

设 k\>0、d=4k。单噪声下偏移 z≥k，或双噪声下偏移 z≥2k 时，超额收益的正部都是 2d²。

~~~text
∀(two : 𝔹) (k, z : ℤ) . 0 < k ⟶ radius(two, k) ≤ z ⟶ rise(two, k, z) = 2 · ((4 · k) · (4 · k))
~~~

**范围**　这对应猎鹿已稳得 4。继续增加对方的切换点不会再提高收益。

### 4372

概念与条件　[`upperFormula`](../../PhilosophyLean/RelativityBooks.lean#L5694)

在单、双噪声两种算法中，任给正的 k 和整数偏移 z，截出的正半边超额收益 rise 恰等于在分母 4k、偏移 z 处算出的分段上界 cap。

~~~text
∀(two : 𝔹) (k, z : ℤ) . 0 < k ⟶ rise(two, k, z) = cap(two, 4 · k, z)
~~~

**范围**　负偏移在这个上界内一律取零，真正的有符号超额却可能小于零。

### 4360

推论　[`capLinear`](../../PhilosophyLean/RelativityBooks.lean#L4613)

分母 d 和偏移 z 都为正时，单、双噪声两种模型的分段上界都不超过 8zd。

~~~text
∀(two : 𝔹) (d, z : ℤ) . 0 < d ⟶ 0 < z ⟶ cap(two, d, z) ≤ 8 · (z · d)
~~~

**范围**　双噪声内段要减去 8z²，达到上限以后线性界仍向上增长。

### 4288

推论　[`oneDeletion`](../../PhilosophyLean/RelativityBooks.lean#L4629)

在单、双噪声两种模型中，设分母 d 为正，对方切换点的上界偏移 h 非负。若本方信号 t 对应的取兔超额 td 不高于偏移 h−t 处的猎鹿上界，则 9t≤8h。

~~~text
∀(two : 𝔹) (d, h, t : ℤ) . 0 < d ⟶ 0 ≤ h ⟶ t · d ≤ cap(two, d, h − t) ⟶ 9 · t ≤ 8 · h
~~~

**范围**　这是仍能保留猎鹿选项的必要条件。双噪声下用直线替代二次式会放宽约束。

### 4289

推论　[`pointwiseDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5717)

单、双噪声均取整数 k、h、y、t，设 k\>0、h≥0、y≤h、9t\>8h。取兔的超额 t·(4k) 严格大于猎鹿的超额 plusA(two,k,y−t)。将 y 和 t 同时反号，取兔的超额 (−t)·(4k) 就严格小于猎鹿的超额 plusA(two,k,−y−(−t))。

~~~text
∀(two : 𝔹) (k, h, y, t : ℤ) . 0 < k ⟶ 0 ≤ h ⟶ y ≤ h ⟶ 8 · h < 9 · t ⟶ plusA(two, k, y − t) < t · (4 · k) ∧ −t · (4 · k) < plusA(two, k, −y − −t)
~~~

**范围**　证明比较各个信号上的得失，下一步才把信号出现的机会计入策略收益。

## 把一段信号上的收益差加起来

[§§9.4.1–9.4.2 第 227–231 页，特别是第 227 页对策略收益的规定](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=236>)

> strategy pair

原书以收到信号前的期望收益比较策略。补算的方法是取截段多项式的原函数，越过饱和点后按固定斜率延长。程序把正部积分乘 3 消去分母，切换点都取有理端点。

### 4373

辅助引理　[`cubicIdentity`](../../PhilosophyLean/RelativityBooks.lean#L5763)

一段的系数乘端点差，等于 12dv² 在两端的差。双噪声时还要减去 8v³ 在两端的差。

~~~text
∀(two : 𝔹) (d, u, v : ℤ) . curve(two, d, u, v) · (v − u) = (12 · ((v · v) · d) − (if two = true then 8 · ((v · v) · v) else 0)) − (12 · ((u · u) · d) − (if two = true then 8 · ((u · u) · u) else 0))
~~~

**范围**　v 在这里表示积分端点变量。三次项来自双噪声配合概率里的二次项。

### 4379

辅助引理　[`quadraticMean`](../../PhilosophyLean/RelativityBooks.lean#L5901)

在未饱和的非负区间，若中点能用当前整数单位表示，两端和中点的正部收益按 1、4、1 加权相加，等于该段系数的两倍。

~~~text
∀(two : 𝔹) (k, a, m, b : ℤ) . 0 ≤ a ⟶ 2 · m = a + b ⟶ a ≤ b ⟶ b ≤ radius(two, k) ⟶ 2 · curve(two, 4 · k, a, b) = (rise(two, k, a) + 4 · rise(two, k, m)) + rise(two, k, b)
~~~

**范围**　辛普森公式在这段至多二次的曲线上给精确值。若区间跨越饱和点须先分开。

### 4290

概念与条件　[`integralBands`](../../PhilosophyLean/RelativityBooks.lean#L5772)

两端原函数值之差，等于区间在变化段中的有向长度乘该段系数，另加超过饱和点的有向长度乘 6d²。

~~~text
∀(two : 𝔹) (k, a, b : ℤ) . primitive(two, k, b) − primitive(two, k, a) = curve(two, 4 · k, clip(two, k, a), clip(two, k, b)) · (clip(two, k, b) − clip(two, k, a)) + (6 · ((4 · k) · (4 · k))) · (tail(two, k, b) − tail(two, k, a))
~~~

**范围**　这是正半边的积分。负偏移的贡献在计算完整收益差时由反射补入。

### 4374

辅助引理　[`curveBounds`](../../PhilosophyLean/RelativityBooks.lean#L5781)

若 0≤u≤v≤d，变化段的系数介于零与 24vd 之间。

~~~text
∀(two : 𝔹) (d, u, v : ℤ) . 0 ≤ u ⟶ u ≤ v ⟶ v ≤ d ⟶ 0 ≤ curve(two, d, u, v) ∧ curve(two, d, u, v) ≤ 24 · (v · d)
~~~

**范围**　允许区间比实际变化段大，便于统一界定两种模型。

### 4375

推论　[`integralBounds`](../../PhilosophyLean/RelativityBooks.lean#L5795)

在单、双噪声两种模型中令 k\>0、d=4k。若 a≤b，q 非负且至少为 24b，正部原函数从 a 到 b 的增量就非负，且不超过 qd(b−a)。

~~~text
∀(two : 𝔹) (k, a, b, q : ℤ) . 0 < k ⟶ a ≤ b ⟶ 0 ≤ q ⟶ 24 · b ≤ q ⟶ 0 ≤ primitive(two, k, b) − primitive(two, k, a) ∧ primitive(two, k, b) − primitive(two, k, a) ≤ (q · (4 · k)) · (b − a)
~~~

**范围**　这个界已把饱和段算入。q 用来控制整段，未要求逐点恰取上确界。

## 从局部增益到事前严格支配

[§§9.4.1–9.4.2 第 227–231 页，注 3](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=238>)

> respond probabilistically

把己方切换点从偏移 b 移到 a，记对方偏移为 y。只在改变行动的那一段比较取兔和猎鹿。信号密度为六分之一时，程序中的 gain 是事前期望增益乘 36d³。

### 4376

辅助引理　[`splitGain`](../../PhilosophyLean/RelativityBooks.lean#L5840)

固定对手，连续两次调整的收益差相加等于直接调整。反向调整使增益反号，不调整为零，把双方偏移一同反号则增益不变。

~~~text
∀(two : 𝔹) (k, y, a, b, c : ℤ) . gain(two, k, y, a, b) + gain(two, k, y, b, c) = gain(two, k, y, a, c) ∧ gain(two, k, y, b, a) = −gain(two, k, y, a, b) ∧ gain(two, k, y, a, a) = 0 ∧ gain(two, k, −y, −a, −b) = gain(two, k, y, a, b)
~~~

**范围**　这些是有向差的等式。要作为期望差使用，还须在相应密度适用的范围内。

### 4377

辅助引理　[`squareGain`](../../PhilosophyLean/RelativityBooks.lean#L5850)

从 b²−a² 减去 2a(b−a) 得 (b−a)²，整体乘 3d 等式仍成立。

~~~text
∀(d, a, b : ℤ) . 3 · (d · (b · b − a · a)) − 2 · (((3 · a) · d) · (b − a)) = 3 · (d · ((b − a) · (b − a)))
~~~

**范围**　前一项来自取兔的线性收益积分，减去的项来自给猎鹿的上界。

### 4291

推论　[`exAnteBound`](../../PhilosophyLean/RelativityBooks.lean#L5858)

在单、双噪声两种算法中，设 k\>0，d=4k。若对方偏移 y 不超过非负的 h，8h≤9a 且 a≤b，由 b 改用 a 的增益分子至少为 3d(b−a)²。

~~~text
∀(two : 𝔹) (k, h, y, a, b : ℤ) . 0 < k ⟶ 0 ≤ h ⟶ y ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a ≤ b ⟶ 3 · ((4 · k) · ((b − a) · (b − a))) ≤ gain(two, k, y, a, b)
~~~

**范围**　在恒密度内，还原为实际期望至少增加 ((b−a)/d)² 除以 12。相同切换点只能得到零。

### 4292

推论　[`exAnteDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5874)

无论单噪声还是双噪声，整数 k \> 0、a \< b ≤ h ≤ 9k 且 8h ≤ 9a 时，有 −3k ≤ 8k−b 和 8k+b ≤ 19k。对手的整数偏移 y 只要在 −h 至 h 之间（含两端），己方从 b 改到 a 和从 −b 改到 −a 都严格获益。

~~~text
∀(two : 𝔹) (k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (−3 · k ≤ 8 · k − b ∧ 8 · k + b ≤ 19 · k) ∧ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(two, k, y, a, b) ∧ 0 < gain(two, k, y, −a, −b))
~~~

**范围**　第一轮界限离 2 至多 2.25，保证可用这段密度。这里比较的是切换点策略。

### 4378

推论　[`preciseSupport`](../../PhilosophyLean/RelativityBooks.lean#L5892)

一方信号精确，k\>0、a\<b≤h≤8k 且 8h≤9a 时，−4k≤8k−b 且 8k+b≤20k。任取对方在 −h 至 h 间的整数偏移 y（含两端），己方从 b 改到 a 和从 −b 改到 −a 都严格获益。

~~~text
∀(k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 8 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (−4 · k ≤ 8 · k − b ∧ 8 · k + b ≤ 20 · k) ∧ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(false, k, y, a, b) ∧ 0 < gain(false, k, y, −a, −b))
~~~

**范围**　精确方直接按 x 的密度计算，起始两端为 0 和 4。

### 4293

校读　[`positiveMix`](../../PhilosophyLean/RelativityBooks.lean#L5959)

在符合上述界限的正长区间移去正权重的劣势选法，加权增益严格为正。只在同一点变动，加权积分差为零。

~~~text
∀(two : 𝔹) (k, h, a, b, y, w : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ −h ≤ y ⟶ y ≤ h ⟶ 0 < w ⟶ 0 < w · gain(two, k, y, a, b) ∧ w · gain(two, k, y, b, b) = 0
~~~

**范围**　第 229 页注 3 只提在 2 处混合。按事前期望比较，其他孤立点也须按几乎处处相同合并，或另加逐点合理要求。

## 每一个偏离在有限轮内被排除

[§9.4.2 第 231 页末，参第 227–229 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>)

> purely finitary reasoning

每轮都可把保守界离 2 的距离缩至原来的九分之八。检验给定的有理偏离时，把共同分母逐轮乘 9，界限的分子乘 8，偏离的分子随分母乘 9。这样能找到它第一次越界的那一轮。

### 4361

辅助引理　[`growth`](../../PhilosophyLean/RelativityBooks.lean#L4646)

任意自然数 n 都有 (n+8)8ⁿ≤8·9ⁿ。

~~~text
∀(n : ℕ) . (n + 8) · 8 ^ n ≤ 8 · 9 ^ n
~~~

**范围**　除回正数，得到 (9/8)ⁿ 至少等于 1+n/8，可按轮数直接估计。

### 4362

推论　[`finiteExclusion`](../../PhilosophyLean/RelativityBooks.lean#L4658)

起始分子 a 为正，n 至少为 8b 时，a·9ⁿ 严格大于 b·8ⁿ。

~~~text
∀(a, b, n : ℕ) . 0 < a ⟶ 8 · b ≤ n ⟶ b · 8 ^ n < a · 9 ^ n
~~~

**范围**　这是足够的轮数，依赖一开始选的整数表示，未求最少几轮。

### 4363

推论　[`noPositiveSurvivor`](../../PhilosophyLean/RelativityBooks.lean#L4669)

数列每轮至多变成原来的八倍，若又逐轮不小于 a·9ⁿ，就只能有 a=0。

~~~text
∀(a : ℕ) (b : ℕ → ℕ) . (∀(n : ℕ) . b(n + 1) ≤ 8 · b(n)) ⟶ (∀(n : ℕ) . a · 9 ^ n ≤ b(n)) ⟶ a = 0
~~~

**范围**　这个版本允许上界每轮收得更紧，使用的是全轮数上的支配条件。

### 4294

推论　[`candidateFails`](../../PhilosophyLean/RelativityBooks.lean#L4686)

单、双噪声两种算法各自都有如下结果。给定正分母 d、正偏移分子 a 和非负原界分子 b，存在一轮 n，令 D=d·9ⁿ、H=b·8ⁿ、T=a·9ⁿ，则偏移 H−T 处按 D 算的猎鹿超额上界严格低于取兔超额 T·D。

~~~text
∀(two : 𝔹) (d, a, b : ℕ) . 0 < d ⟶ 0 < a ⟶ (∃(n : ℕ) . [D : ℤ ≔ cast(d · 9 ^ n)] [H : ℤ ≔ cast(b · 8 ^ n)] [T : ℤ ≔ cast(a · 9 ^ n)] cap(two, D, H − T) < T · D)
~~~

**范围**　处理给定有理数的逐点比较，尚须找到有正长度的获益区间来删策略。

### 4381

辅助引理　[`firstCrossing`](../../PhilosophyLean/RelativityBooks.lean#L5968)

若 0\<a≤b，有一轮 n 使 a·9ⁿ 尚不大于 b·8ⁿ，下一轮就严格超过。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ a ≤ b ⟶ (∃(n : ℕ) . a · 9 ^ n ≤ b · 8 ^ n ∧ b · 8 ^ (n + 1) < a · 9 ^ (n + 1))
~~~

**范围**　定位在仍属旧界、已越新界的一步，才便同上一段允许的策略比较。

### 4382

辅助引理　[`roundsBounded`](../../PhilosophyLean/RelativityBooks.lean#L5981)

若 b≤9k，任意 n 都有 b·8ⁿ≤9(k·9ⁿ)。

~~~text
∀(b, k, n : ℕ) . b ≤ 9 · k ⟶ b · 8 ^ n ≤ 9 · (k · 9 ^ n)
~~~

**范围**　反复改分母以后，界限仍处在可用恒密度的比例范围内。

### 4390

辅助引理　[`rescaleClip`](../../PhilosophyLean/RelativityBooks.lean#L6264)

把 k 和偏移同乘正整数 n，裁到变化段的长度与超出饱和点的长度都恰乘 n。

~~~text
∀(two : 𝔹) (k, z, n : ℤ) . 0 < n ⟶ clip(two, n · k, n · z) = n · clip(two, k, z) ∧ tail(two, n · k, n · z) = n · tail(two, k, z)
~~~

**范围**　正倍数保留与零及两个端点的相对次序。

### 4391

辅助引理　[`rescaleIntegral`](../../PhilosophyLean/RelativityBooks.lean#L6289)

同样换单位后，正部原函数值变为原来的 n³ 倍。

~~~text
∀(two : 𝔹) (k, z, n : ℤ) . 0 < n ⟶ primitive(two, n · k, n · z) = n · (n · (n · primitive(two, k, z)))
~~~

**范围**　变化段的二次项还带一倍尺度，饱和段的线性项带两倍尺度，因此整体齐次。

### 4295

推论　[`sameExpectation`](../../PhilosophyLean/RelativityBooks.lean#L6297)

无论单噪声还是双噪声，误差尺度、对手切换点和己方两次切换点按同一正整数 n 放大，增益分子恰放大 n³ 倍。

~~~text
∀(two : 𝔹) (k, y, a, b, n : ℤ) . 0 < n ⟶ gain(two, n · k, n · y, n · a, n · b) = n · (n · (n · gain(two, k, y, a, b)))
~~~

**范围**　分母 36d³ 也放大 n³ 倍。改用更细的有理单位不改变期望比较。

### 4296

推论　[`finiteStrategyDeletion`](../../PhilosophyLean/RelativityBooks.lean#L5989)

无论单噪声还是双噪声，取自然数 0 \< a ≤ b ≤ 9k，均有自然数 n，令 K = k·9^(n+1)、H = b·8^n、T = a·9^(n+1)，则 8H \< T ≤ 9H ≤ 9K。对手的整数偏移 y 在 −9H 到 9H 之间（含两端）时，尺度 K 下由 T 改为 8H、由 −T 改为 −8H 两项增益都严格为正。

~~~text
∀(two : 𝔹) (a, b, k : ℕ) . 0 < a ⟶ a ≤ b ⟶ b ≤ 9 · k ⟶ (∃(n : ℕ) . [K : ℤ ≔ cast(k · 9 ^ (n + 1))] [H : ℤ ≔ cast(b · 8 ^ n)] [T : ℤ ≔ cast(a · 9 ^ (n + 1))] 8 · H < T ∧ T ≤ 9 · H ∧ 9 · H ≤ 9 · K ∧ (∀(y : ℤ) . −(9 · H) ≤ y ⟶ y ≤ 9 · H ⟶ 0 < gain(two, K, y, 8 · H, T) ∧ 0 < gain(two, K, y, −(8 · H), −T)))
~~~

**范围**　这里 9H 和 8H 分别是同一尺度下的旧界与新界。轮数可随候选项变化。

### 4297

推论　[`centreReplies`](../../PhilosophyLean/RelativityBooks.lean#L6305)

无论单噪声还是双噪声，凡整数 k 为正、整数偏移 b 非零，对手偏移为零时，把自己的偏移 b 改回零，增益式 gain(two,k,0,0,b) 都严格为正。

~~~text
∀(two : 𝔹) (k, b : ℤ) . 0 < k ⟶ b ≠ 0 ⟶ 0 < gain(two, k, 0, 0, b)
~~~

**范围**　偏移从切换点 2 算起。在内段这是切换点 2 的最佳回应检验。对外段策略还须先用初始剔除，不能把恒密度延伸到任意信号。

## 高阶不确定与输十五的赌注

[§9.5 第 232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=241>)

> loses 15 utils

剔除要从某处已有一项严格占优开始。韦瑟森诉诸高阶知识的不完备来说明那些情形何以仍在考虑范围内。另一个异议把输额改成 15，检验知道 p 和拿 p 当证据的条件。

### 4298

例证　[`finiteAndCommon`](../../PhilosophyLean/RelativityBooks.lean#L4711)

给定 n，把第 i 步仍满足的范围截在 n，直到 n 的每层都成立，再多一层就失败，因而也不在所有层成立。

~~~text
∀(n : ℕ) . localDepth(n, n) ∧ ¬localDepth(n, n + 1) ∧ ¬(∀(k : ℕ) . localDepth(n, k))
~~~

**范围**　模型只用路径长度表示层次。帕尔温具体能通达到哪些收益状态，还需另给关系。

### 4299

例证　[`lossFifteen`](../../PhilosophyLean/RelativityBooks.lean#L4448)

每一格要通过筛选，双方的选择都须在固定对方选择时最优，各自在对方两种选择下所得分数的合计也须不低于改选后的合计。输 15 时，恰好只有接受并纳入 p 这一格通过。固定排除 p 时，接受赌注的收益按十分之一单位计为 −6，即 −0.6，严格低于拒赌。输 19 时，接受并纳入、拒赌并排除都通过。

~~~text
(∀(a, e : 𝔹) . screened(15, a, e) ↔ a = true ∧ e = true) ∧ betReturn(15, true, false) = −6 ∧ betReturn(15, true, false) < betReturn(15, false, false) ∧ screened(19, true, true) ∧ screened(19, false, false)
~~~

**范围**　15 是书中的改例，前文 11 是另取的数。两例都要区别固定排除与让解释者决定归属。

## 把实际赌注嵌入一族带误差的表

[据 §§9.3–9.5 第 220–226、230–232 页另构的模型](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=230>)

> Table 9.2

表 9.2 只给实际赌注。为检验高阶推理，另设一族表，让人看到有误差的信号，解释者看到精确 x。人的收益由表 9.5 平移，解释者在各处都只奖赏自己纳入 p 与人接受赌注相配合，或自己排除 p 与人拒绝相配合。

### 4383

概念与条件　[`rowFamily`](../../PhilosophyLean/RelativityBooks.lean#L6044)

以 4k 为尺度，猎鹿表中行方每格减去 x，得到退出为零的下注表。

~~~text
∀(k, x : ℤ) (a, e : 𝔹) . take(k, x, a, e) = row(4 · k, x, a, e) − x
~~~

**范围**　同一状态各格减去同一数，行动间的收益差保持。

### 4300

例证　[`realisedTable`](../../PhilosophyLean/RelativityBooks.lean#L6048)

若 L\>9，取 k=L+1、实际分子 x=16(L−9)，便有 0\<x\<16k。人的每格收益恰为原赌注以十分之一为单位所得数值的 16 倍。x\<8k 当且仅当 L\<19，x\>8k 当且仅当 L\>19。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] (0 < x ∧ x < 16 · k) ∧ (∀(a, e : 𝔹) . take(k, x, a, e) = 16 · betReturn(loss, a, e)) ∧ (x < 8 · k ↔ loss < 19) ∧ (8 · k < x ↔ 19 < loss))
~~~

**范围**　以 x/(4k) 读实际状态。只在此状态复原原赌注，其他状态下注收益随 x 变化，未处处规定纳入就稳赚一元。

### 4301

推论　[`matchingCut`](../../PhilosophyLean/RelativityBooks.lean#L6061)

取正整数 k，给定人的切换点 y。解释者的纳入得分是偏移 y−x 时取到的下段长度，排除得分是 2k 减此长度。纳入较高、排除较高、两者相等，分别当且仅当 x\<y、y\<x、x=y。

~~~text
∀(k, y, x : ℤ) . 0 < k ⟶ (lengthBelow(k, y − x) < 2 · k − lengthBelow(k, y − x) ↔ y < x) ∧ (2 · k − lengthBelow(k, y − x) < lengthBelow(k, y − x) ↔ x < y) ∧ (lengthBelow(k, y − x) = 2 · k − lengthBelow(k, y − x) ↔ x = y)
~~~

**范围**　按人在误差区间内下注的长度与其余长度计分，解释者自己的分界直接跟随 y。

### 4384

辅助引理　[`matchMargin`](../../PhilosophyLean/RelativityBooks.lean#L6072)

取 k\>0。写 t=x−y 且 t≥0，排除比纳入多得的配合长度为 2min(k,t)，累积面积在 t≤k 时为 t²，在 t≥k 时为 2tk−k²。

~~~text
∀(k, y, x : ℤ) . 0 < k ⟶ y ≤ x ⟶ (2 · k − lengthBelow(k, y − x)) − lengthBelow(k, y − x) = 2 · min(k, x − y) ∧ (x − y ≤ k ⟶ matchArea(k, x − y) = (x − y) · (x − y)) ∧ (k ≤ x − y ⟶ matchArea(k, x − y) = 2 · ((x − y) · k) − k · k)
~~~

**范围**　面积给整段的差，换成平均分需按信号区间的长度归一化。

### 4385

辅助引理　[`matchIncrease`](../../PhilosophyLean/RelativityBooks.lean#L6086)

k 为正，在非负半轴上，增加距分界的距离便严格增加累积配合面积。

~~~text
∀(k, u, v : ℤ) . 0 < k ⟶ 0 ≤ u ⟶ u < v ⟶ matchArea(k, u) < matchArea(k, v)
~~~

**范围**　单点配合优势饱和以后，累积量仍以正常数斜率增长。

### 4302

推论　[`alternating`](../../PhilosophyLean/RelativityBooks.lean#L6111)

在只有一方信号带噪声的模型中，取整数 k、h、a、b，令 k\>0、a\<b≤h≤9k 且 8h≤9a。对方偏移 y 位于 −h 到 h 之间时，人的切换点由 b 改到 a 和由 −b 改到 −a 都严格获益。若 y 位于 −a 到 a 之间，则配合差额的累积面积在 a−y 处小于 b−y 处，在 a+y 处也小于 b+y 处。偏移取整数，两个区间都含端点。

~~~text
∀(k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(false, k, y, a, b) ∧ 0 < gain(false, k, y, −a, −b)) ∧ (∀(y : ℤ) . −a ≤ y ⟶ y ≤ a ⟶ matchArea(k, a − y) < matchArea(k, b − y) ∧ matchArea(k, a + y) < matchArea(k, b + y))
~~~

**范围**　在此变式中，人先收界。解释者的面积量记离开最佳配合所失的分数，面积减小才是改进。原书第 231 页的猎鹿收益表把收界工作交给精确信号方。

## 两人用同一切换点时的实际配合

[据第 226 页的两种信号及第 221、232 页的赌注检验补充模型](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=235>)

> precise signal

即使切换点都是 2，人按信号 s 行动，解释者按状态 x 判断。临近 2 时两者未必落在同一边。

### 4303

概念与条件　[`robustCoordination`](../../PhilosophyLean/RelativityBooks.lean#L6125)

取整数输额 L \> 9，令 k=L+1、x=16(L−9)，信号 s 遍及 x−k 到 x+k 间的所有整数（含端点）。全部 s 均严格高于 8k 当且仅当 7L \> 153，全部 s 均严格低于 8k 当且仅当 9L \< 151。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] ((∀(s : ℤ) . x − k ≤ s ⟶ s ≤ x + k ⟶ 8 · k < s) ↔ 153 < 7 · loss) ∧ ((∀(s : ℤ) . x − k ≤ s ⟶ s ≤ x + k ⟶ s < 8 · k) ↔ 9 · loss < 151))
~~~

**范围**　把实际状态公式代入误差半宽四分之一的区间。端点碰到分界也不算全在严格一侧。

### 4304

例证　[`bookStakes`](../../PhilosophyLean/RelativityBooks.lean#L6143)

L 为 100 时实际状态为 364/101，信号全高过 2，总分筛选给拒赌和排除。L 为 15 时状态为 1.5，信号全低于 2，筛选给下注和纳入。

~~~text
(∀(s : ℤ) . 16 · 91 − 101 ≤ s ⟶ s ≤ 16 · 91 + 101 ⟶ 8 · 101 < s) ∧ (∀(s : ℤ) . 16 · 6 − 16 ≤ s ⟶ s ≤ 16 · 6 + 16 ⟶ s < 8 · 16) ∧ (∀(a, e : 𝔹) . screened(100, a, e) ↔ a = false ∧ e = false) ∧ (∀(a, e : 𝔹) . screened(15, a, e) ↔ a = true ∧ e = true)
~~~

**范围**　两例中信号规则与总分规则都给同一配合。这个检验限于补设的表族。

### 4305

反例　[`nearBoundary`](../../PhilosophyLean/RelativityBooks.lean#L6152)

L 为 20 时筛选给拒赌和排除，实际状态略高于 2。L 为 18 时相反。两种情况下，人的信号区间却都跨过 2。

~~~text
screened(20, false, false) ∧ ([k : ℤ ≔ 21] [x : ℤ ≔ 16 · 11] 8 · k < x ∧ x − k < 8 · k ∧ 8 · k < x + k) ∧ screened(18, true, true) ∧ ([k : ℤ ≔ 19] [x : ℤ ≔ 16 · 9] x < 8 · k ∧ x − k < 8 · k ∧ 8 · k < x + k)
~~~

**范围**　若按各自所见行动，落在相反一侧也有正长区间，实际配合就不再有保证。

## 合理化实际行动的计分办法

[回读 §9.3 第 220–221 页的解释者目标，参第 229–232 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=229>)

> Human actually chooses

保持人的收益与信号不动，把解释者的目标逐处读作让实选行动在所归证据下最优。这个读法在原赌注上给相同分数，到了用来启动剔除的远端，解释者会怎样评估两个归属就变得要紧。

### 4306

推论　[`localAgreement`](../../PhilosophyLean/RelativityBooks.lean#L6171)

当 0\<x\<16k，每一种行动与证据组合按合理性计分和按配合计分完全相同。

~~~text
∀(k, x : ℤ) . 0 < x ⟶ x < 16 · k ⟶ (∀(a, e : 𝔹) . rationalizes(k, x, a, e) = interpreter(a, e))
~~~

**范围**　这是原单位中状态在 0 与 4 之间的开区间，包含所有上述实际赌注。

### 4307

推论　[`differentTails`](../../PhilosophyLean/RelativityBooks.lean#L6175)

取 k\>0。当 x\<0 或 x\>16k 时，无论实际行动是哪项，按合理性计分两种归属都同分，按配合计分两种归属却不同分。

~~~text
∀(k, x : ℤ) . 0 < k ⟶ (∀(a : 𝔹) . x < 0 ∨ 16 · k < x ⟶ rationalizes(k, x, a, true) = rationalizes(k, x, a, false) ∧ interpreter(a, true) ≠ interpreter(a, false))
~~~

**范围**　远端已有一项行动不论归属都严格较好，给任意归属都能使它合理。

### 4386

推论　[`constantVerdict`](../../PhilosophyLean/RelativityBooks.lean#L6189)

对任一正整数 k 和各整数信号 s，解释者恒纳入时人以 16k 为切换点符合最优条件，解释者恒排除时以零为切换点也符合。

~~~text
∀(k, s : ℤ) . 0 < k ⟶ optimalForHuman(k, s, 16 · k, true) ∧ optimalForHuman(k, s, 0, false)
~~~

**范围**　还原为 4 和 0。比较使用后验两端的和，包含截短的后验，零密度端点沿用单点值。

### 4387

概念与条件　[`interiorScore`](../../PhilosophyLean/RelativityBooks.lean#L6200)

若 0\<x\<16k，则对任一整数切换点 r，纳入的加权分数恰为在 r−x 处算出的下段长度，排除得 2k 减去这一长度。

~~~text
∀(k, x, r : ℤ) . 0 < x ⟶ x < 16 · k ⟶ expectedScore(k, x, r, true) = lengthBelow(k, r − x) ∧ expectedScore(k, x, r, false) = 2 · k − lengthBelow(k, r − x)
~~~

**范围**　这是先用内段两种计分一致，再对人的两种可能行动加权。

### 4388

推论　[`exteriorScore`](../../PhilosophyLean/RelativityBooks.lean#L6205)

若 k\>0，且 x\<0 或 x\>16k 这两个外段条件有一个成立，则人的切换点任取，解释者纳入和排除的加权分数都相同。

~~~text
∀(k, x, r : ℤ) . 0 < k ⟶ x < 0 ∨ 16 · k < x ⟶ expectedScore(k, x, r, true) = expectedScore(k, x, r, false)
~~~

**范围**　两项实际行动分别给两种归属同分，因此怎样加权都不能使解释者严格偏向一边。

### 4389

辅助引理　[`endpointScores`](../../PhilosophyLean/RelativityBooks.lean#L6210)

给定正整数 k，在 x=0 或 x=16k 的端点，人的切换点若为 16k，解释者纳入的分数不低于排除。切换点若为零，排除的分数不低于纳入。

~~~text
∀(k, x : ℤ) . 0 < k ⟶ x = 0 ∨ x = 16 · k ⟶ expectedScore(k, x, 16 · k, false) ≤ expectedScore(k, x, 16 · k, true) ∧ expectedScore(k, x, 0, true) ≤ expectedScore(k, x, 0, false)
~~~

**范围**　端点上可能有并列最优的行动，须直接按合理性给分。

### 4308

推论　[`interpreterReplies`](../../PhilosophyLean/RelativityBooks.lean#L6224)

对任一正整数 k 和整数状态 x，切换点 16k 时纳入的期望得分不低于排除，切换点为零时排除的期望得分不低于纳入。

~~~text
∀(k, x : ℤ) . 0 < k ⟶ expectedScore(k, x, 16 · k, false) ≤ expectedScore(k, x, 16 · k, true) ∧ expectedScore(k, x, 0, true) ≤ expectedScore(k, x, 0, false)
~~~

**范围**　结论保留弱不等号，因此允许别的归属也得相同分。

### 4309

反例　[`twoSurvivingPairs`](../../PhilosophyLean/RelativityBooks.lean#L6246)

任给整数 L＞9，取 k＝L＋1、x＝16(L−9)。在这个 x 上，解释者逐格得分等于原表，人方逐格收益为下注表的十六倍。人的切换点 16k 与恒纳入、切换点 0 与恒排除，这两组在容许的信号和状态范围内都互为最佳回应。

~~~text
∀(loss : ℤ) . 9 < loss ⟶ ([k : ℤ ≔ loss + 1] [x : ℤ ≔ 16 · (loss − 9)] (∀(a, e : 𝔹) . rationalizes(k, x, a, e) = interpreter(a, e)) ∧ (∀(a, e : 𝔹) . take(k, x, a, e) = 16 · betReturn(loss, a, e)) ∧ mutualReplies(k, 16 · k, true) ∧ mutualReplies(k, 0, false))
~~~

**范围**　把横坐标除以 4k，两个切换点是 4、0。高阶不确定使远端状态也与判断有关，仍须说明远端按哪一种解释者目标计分。

## 证据、知识和证言推理中的切规则

[§9.6 第 233–234 页，参第 188 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=243>)

> Jack and Jill

韦瑟森保留证据皆属知识的方向，质疑每项已知都能作证据。他采用奈尔的记号。若凭 Γ 可推 A，凭 A 连同 Δ 可推 B，切规则容许直接用 Γ 与 Δ 推 B。先看两位朋友关于杰克、吉尔上山的证言。

### 4310

例证　[`sameEvidenceDifferentKnowledge`](../../PhilosophyLean/RelativityBooks.lean#L4724)

两次基本证据都只含同一项，均属已知，显示的句子相同。另一项知识因第二次取信才安全而改变。

~~~text
(∀(t, p : 𝔹) . basicAt(t, p) ⟶ knowsAt(t, p)) ∧ (∀(p : 𝔹) . basicAt(false, p) ↔ basicAt(true, p)) ∧ basicAt(false, false) ∧ ¬knowsAt(false, true) ∧ knowsAt(true, true) ∧ textAt(false, false) = textAt(true, true)
~~~

**范围**　这是相容性安排。夏洛特实际重读时还可能增添证据，两次证据全同须另外核实。

### 4312

概念与条件　[`hillWitnesses`](../../PhilosophyLean/RelativityBooks.lean#L1564)

第一份报告说杰克上山，第二份说吉尔做了杰克所做的事。只给这两份报告，模型能推出吉尔上山，恰好要两份都能采信。

~~~text
∀(f, s : Prop) . HillProof(f, s, λ(x : HillClaim) . x = firstReport ∨ x = secondReport, jill) ↔ f ∧ s
~~~

**范围**　推理规则限于直接引用、接受报告、把行动描述传给同伴。别的证人会改变必要方向。

### 4311

推论　[`testimonyCut`](../../PhilosophyLean/RelativityBooks.lean#L1544)

在这个证言片段中，固定两项采信条件。若从前提集 g 能推出 a，又从 a 和前提集 d 能推出 b，那么合并 g 和 d 也能推出 b。

~~~text
∀(f, s : Prop) (g, d : HillClaim → Prop) (a, b : HillClaim) . HillProof(f, s, g, a) ⟶ HillProof(f, s, λ(x : HillClaim) . x = a ∨ d(x), b) ⟶ HillProof(f, s, λ(x : HillClaim) . g(x) ∨ d(x), b)
~~~

**范围**　合并没有改变两位朋友各自的采信条件。这是此项代入能逐步进行的根据。

## 翠儿是企鹅与推断飞行的根据

[§9.6 第 234–235 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=244>)

> Tweety

从鸟通常能飞推到翠儿能飞，新知翠儿是企鹅会取消原来的根据。直接把能飞当作前提则仍可引用。此例切规则两步的结论相同，正可看出追加材料改变了什么。

### 4313

概念与条件　[`diagonalCut`](../../PhilosophyLean/RelativityBooks.lean#L1595)

凡允许直接引用前提的推理关系，把切规则限为中间结论与最终结论都是 A，并对全部背景量化，就等价于扩大前提不损失原结论。

~~~text
∀(C : 𝒰) (r : (C → Prop) → C → Prop) . (∀(p : C → Prop) (x : C) . p(x) ⟶ r(p, x)) ⟶ ((∀(g, d : C → Prop) (a : C) . r(g, a) ⟶ r(λ(x : C) . x = a ∨ d(x), a) ⟶ r(λ(x : C) . g(x) ∨ d(x), a)) ↔ (∀(g, d : C → Prop) (a : C) . r(g, a) ⟶ r(λ(x : C) . g(x) ∨ d(x), a)))
~~~

**范围**　换成第 235 页的一次应用，只须追踪该次追加的 Δ 是否保留 A。

### 4314

反例　[`tweetyDefeat`](../../PhilosophyLean/RelativityBooks.lean#L1606)

只知是鸟，按默认规则可推飞行。已给能飞再加企鹅也能得能飞。仅合并是鸟与企鹅却推不出飞行。

~~~text
[g : BirdClaim → Prop ≔ λ(x : BirdClaim) . x = bird] [d : BirdClaim → Prop ≔ λ(x : BirdClaim) . x = penguin] flightFrom(g) ∧ flightFrom(λ(x : BirdClaim) . x = flies ∨ d(x)) ∧ ¬flightFrom(λ(x : BirdClaim) . g(x) ∨ d(x))
~~~

**范围**　原先由鸟到能飞的第一步已被新材料击败。下文归纳例特意让这一步仍成立。

## 从三英里观察到五英里外推

[§9.6 第 235–237 页，参第 234 页切规则](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=245>)

> pigeon diets

鸽子的食性可能随地域缓慢改变。书中把可外推的余量暂定为一英里。Γ 与 Δ 都是三英里内的观察，A 是三至四英里的环带，B 是四至五英里的环带。第 236 页第三式印 A，依切规则和紧接的五英里释文应为 B。

### 4317

概念与条件　[`annulusJoin`](../../PhilosophyLean/RelativityBooks.lean#L1646)

半径 d 内处处合乎规律，并且大于 d 直到 d+m 的环带也处处合乎规律，恰等于半径 d+m 内处处如此。

~~~text
∀(d, m : ℕ) (g : ℕ → Prop) . (∀(i : ℕ) . i ≤ d ⟶ g(i)) ∧ (∀(i : ℕ) . d < i ⟶ i ≤ d + m ⟶ g(i)) ↔ (∀(i : ℕ) . i ≤ d + m ⟶ g(i))
~~~

**范围**　距离取整数，边界归内圈。A 和 Δ 一起才给出下一次归纳所需的整片覆盖。

### 4354

推论　[`monotone_margin`](../../PhilosophyLean/RelativityBooks.lean#L784)

观察半径扩大，一英里余量内原能支持的每个距离判断仍受支持。

~~~text
∀(r, s, a : ℕ) . r ≤ s ⟶ infer(r, a) ⟶ infer(s, a)
~~~

**范围**　给的是覆盖范围的扩大，补进的观察都合规律，没有引入反例。

### 4319

反例　[`inductive_cut_fails`](../../PhilosophyLean/RelativityBooks.lean#L787)

由 3 可推 4，给足 4 的覆盖再合 3 可推 5。两份 3 合起来仍能推 4，却不能推 5，因此切规则失败。

~~~text
infer(3, 4) ∧ infer(max(4, 3), 5) ∧ infer(max(3, 3), 4) ∧ ¬infer(max(3, 3), 5) ∧ ¬CutFor(infer)
~~~

**范围**　同心整片合并取较大半径。这是第一步未被追加材料推翻仍发生的失败。

### 4355

推论　[`new_observation`](../../PhilosophyLean/RelativityBooks.lean#L796)

观察到 r 便能推到 r+1，尚未观察到那里，也不能推到 r+2。实际观察到 r+1 后便可推到 r+2。

~~~text
∀(r : ℕ) . infer(r, r + 1) ∧ ¬observed(r, r + 1) ∧ ¬infer(r, r + 2) ∧ infer(r + 1, r + 2)
~~~

**范围**　增加的是观察依据。中间结论可以早已知道。

## 归纳余量固定或随距离增长

[§9.6 第 235 页注 6、第 236–237 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=244>)

> multiple of d

原文允许把距离换成相似程度，注 6 还提到按比例延长。下面分别用正的固定步长和整数倍数检验。迈阿密将来多少个圣诞节不下雪的例子则只给远近有别的判断。

### 4320

反例　[`marginBreaksCut`](../../PhilosophyLean/RelativityBooks.lean#L1191) · [C54](../../READINGS.md#c54)

任意起点 d 和正步长 m，两份 d 合并仍可推 d+m。把 d+m 当作覆盖并合入 d，可推 d+2m，原来两份 d 却办不到。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ suggests(m, d, d + m) ∧ suggests(m, max(d, d), d + m) ∧ suggests(m, max(d + m, d), (d + m) + m) ∧ ¬suggests(m, max(d, d), (d + m) + m)
~~~

**范围**　四项用同一正余量，特别要求起点外移后仍能走同样长的一步。

### 4321

推论　[`noRecycling`](../../PhilosophyLean/RelativityBooks.lean#L1199)

给正余量，不能一概从 d 可推 a、a 可推 b 就断言 d 可推 b。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ ¬(∀(a, b : ℕ) . suggests(m, d, a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b))
~~~

**范围**　取 a 与 b 分别为一步和两步尽头便得到反例，此处连额外的 Δ 也可省去。

### 4322

概念与条件　[`cutBoundary`](../../PhilosophyLean/RelativityBooks.lean#L1208) · [C55](../../READINGS.md#c55)

同心无缺口的固定余量模型中，四参数切规则成立恰在余量为零。

~~~text
∀(m : ℕ) . CutFor(suggests(m)) ↔ m = 0
~~~

**范围**　零时只准缩小范围，合并取最大半径即可传递。结论限于该族推断。

### 4315

反例　[`scaledJump`](../../PhilosophyLean/RelativityBooks.lean#L1620)

起点 d 为正、整数倍数 k 大于 1，第一步达到 dk，第二步以此为新覆盖可达 dk²。重复原始观察只到 dk。

~~~text
∀(d, k : ℕ) . 0 < d ⟶ 1 < k ⟶ scaledReach(k, d, d · k) ∧ scaledReach(k, max(d, d), d · k) ∧ scaledReach(k, max(d · k, d), (d · k) · k) ∧ ¬scaledReach(k, max(d, d), (d · k) · k)
~~~

**范围**　起点若为零，乘任何倍数都不前进，这个见证便不起作用。

### 4316

概念与条件　[`scaledCutBoundary`](../../PhilosophyLean/RelativityBooks.lean#L1632)

正整数倍数下，比例版切规则恰在倍数为 1 时成立。

~~~text
∀(k : ℕ) . 0 < k ⟶ (CutFor(scaledReach(k)) ↔ k = 1)
~~~

**范围**　倍数 1 等同零加法余量。分数倍与有缺口的地域分布未列入。

### 4318

反例　[`horizonAlone`](../../PhilosophyLean/RelativityBooks.lean#L1661)

设自然数步长 m\>0，准许的范围取现有覆盖与固定上限 d+m 中较远者。可从 d 推到 d+m，不能从 d 推到 d+2m，也不能从 d+m 推到 d+2m，且切规则成立。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ cappedForecast(d + m, d, d + m) ∧ ¬cappedForecast(d + m, d, (d + m) + m) ∧ ¬cappedForecast(d + m, d + m, (d + m) + m) ∧ CutFor(cappedForecast(d + m))
~~~

**范围**　即使实际覆盖推进至 d+m 也不能再推一步。这点使单有近可知、远不可知的天气比较不足以给出归纳反例。

## 现在可用的基本理由与已忘的来由

[§§9.6–9.7 第 237–241 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=247>)

> remembers B

伯德的例子让原先据 A 推出的 B 留在记忆里，A 却已忘。杰登也忘了史家 H 曾告诉他 p，因而听到对 H 的错误批评时没有动摇。韦瑟森按现在是否还需要别的支持说明何为基本，容许合理遗忘后所知转成基本理由。

### 4323

推论　[`inferredNotBasic`](../../PhilosophyLean/RelativityBooks.lean#L1672) · [C56](../../READINGS.md#c56)

任取自然数起点 d 与正的自然数余量 m。若已知 d+m，且从任一当前证据可外推的点从 d 也都能外推，那么并非所知都算证据，d+m 本身就不算。终点 d+m+m 不能从 d 推到，却能从 d+m 推到。

~~~text
∀(d, m : ℕ) . 0 < m ⟶ (∀(known, evidence : ℕ → Prop) . known(d + m) ⟶ (∀(a, b : ℕ) . evidence(a) ⟶ suggests(m, a, b) ⟶ suggests(m, d, b)) ⟶ ¬(∀(a : ℕ) . known(a) ⟶ evidence(a)) ∧ ¬evidence(d + m) ∧ ¬suggests(m, d, (d + m) + m) ∧ suggests(m, d + m, (d + m) + m))
~~~

**范围**　关键前提是现有证据不得借重启推断多走一步。是否仍属同一证据状况关系到结论的适用。

### 4324

例证　[`rememberedConclusion`](../../PhilosophyLean/RelativityBooks.lean#L4742)

若只看最初来路，A 能跟新来的 C 直接合用，B 不能。改按现时保有的基本项 B、C，能合用的便是 B，A 已不可用。

~~~text
[original : Report → Prop ≔ λ(p : Report) . p ≠ B] [present : Report → Prop ≔ λ(p : Report) . p ≠ A] combine(original, A) ∧ ¬combine(original, B) ∧ combine(present, B) ∧ ¬combine(present, A)
~~~

**范围**　只检验直接取两项合说。由别的前提间接重获 A 仍可能。

### 4325

概念与条件　[`forgottenOrigin`](../../PhilosophyLean/RelativityBooks.lean#L4755)

原来从 r 只能多推一步。按遗忘后的起点规则，能再到 r+2 恰在原推得项仍知且已成为基本理由时。

~~~text
∀(r : ℕ) (k, basic : Prop) (inst : Decidable(k)) (inst′ : Decidable(basic)) . infer(r, r + 1) ∧ ¬infer(r, r + 2) ∧ (infer(basisAfter(r, k, basic), r + 2) ↔ k ∧ basic)
~~~

**范围**　两个条件独立列出。只忘掉 H 的名字并没有给原来不可靠的来源补上可靠性。

### 4326

推论　[`repeatedPromotion`](../../PhilosophyLean/RelativityBooks.lean#L4768)

若每轮都把外推所得升作新依据，n 轮后半径达起点加 n，还能再推一步。只要 n 为正，那一步便超出最初许可。

~~~text
∀(start : ℕ) (radius : ℕ → ℕ) . radius(0) = start ⟶ (∀(n : ℕ) . radius(n + 1) = radius(n) + 1) ⟶ (∀(n : ℕ) . radius(n) = start + n ∧ infer(radius(n), (start + n) + 1) ∧ (0 < n ⟶ ¬infer(start, (start + n) + 1)))
~~~

**范围**　作者第 241 页允许合理遗忘后的一轮。能否无止境重复这种升格，要看每次是否仍合理、是否保有知识。

## 凯特路口所见的两块街牌

[§9.8 第 241–244 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=250>)

> Main Street

凯特急须找到 Main 街，State 街对她无关紧要。书中暂定应掏手机核查。即使可直接知道牌上写了什么，牌子能否直接提供所在街道，还涉及两块街牌的可靠性及她掌握的相关材料。

### 4327

推论　[`signsAsEvidence`](../../PhilosophyLean/RelativityBooks.lean#L4782)

若两个位置都入证据就可免查，实际上不能免查，且两项须同进同出，便两项都不直接入证据。

~~~text
∀(main, state, skip : Prop) . (main ∧ state ⟶ skip) ⟶ ¬skip ⟶ (main ↔ state) ⟶ ¬main ∧ ¬state
~~~

**范围**　同进同出另据两块牌同样可靠且关于可靠性的证据相同。仅凭核查义务只能排除同时纳入。

### 4328

推论　[`signsAsReasons`](../../PhilosophyLean/RelativityBooks.lean#L4789)

若要接受身在 State 街须信这组街牌或另有来源，信牌又会使她接受身在 Main 街，而后一项不能接受，则接受 State 须另有来源。没有别的来源时也不能接受 State。

~~~text
∀(main, state, trust, other : Prop) . (state ⟶ trust ∨ other) ⟶ (trust ⟶ main) ⟶ ¬main ⟶ (state ⟶ other) ∧ (¬other ⟶ ¬state)
~~~

**范围**　这里检验从牌上文字往位置推的途径，承认看清字样仍可作证据。

### 4329

例证　[`otherSources`](../../PhilosophyLean/RelativityBooks.lean#L4795)

若另有来源，可以接受 State 位置却不接受 Main，仍满足依赖这组街牌时须共同采信的约束。

~~~text
∃(main, state, trust, other : Prop) . (state ⟶ trust ∨ other) ∧ (trust ⟶ main) ∧ ¬main ∧ state ∧ other
~~~

**范围**　受挫的是特定路牌的推理。要推广到全部书面证言，需要另证所用方法和证据都相同。

## 把中间结论再当证据时的批评

[§9.9 第 244–246 页，参第 237–238 页、§7.3](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=255>)

> repealed

范特尔和麦格拉思用改变某一方面能否改变推论来解释阻碍。韦瑟森举法令未被废止一例，说明反事实条件与说明某行为为何违法的根据可以分开。第 245 页一处把知识和证据写颠倒，按前后文应是已有知识却未列入证据。

### 4330

例证　[`no_feedback`](../../PhilosophyLean/RelativityBooks.lean#L809)

用一步可推作知识，风险批评限于超出一步，便符合知识规范。把 r+1 当依据推 r+2 仍受限制，观察推进后该限制消失。

~~~text
∀(r : ℕ) . RespectsIRT(projection(r), infer(r)) ∧ restricted(projection(r), r + 2, r + 1) ∧ ¬restricted(projection(r + 1), r + 2, r + 1)
~~~

**范围**　规范相容性来自所给的风险定义。另项限制专门阻止重复利用同一材料扩大外推范围。

### 4331

推论　[`counterfactualAndGround`](../../PhilosophyLean/RelativityBooks.lean#L4803)

原先可推 r+1，却不能靠它再往外推，这一步确有异议而没有前提可能有误的风险批评。覆盖多一英里后异议消失。

~~~text
∀(r : ℕ) . infer(r, r + 1) ∧ Challenge(projection(r), r + 2, r + 1) ∧ ¬risky(projection(r), r + 2, r + 1) ∧ ¬Challenge(projection(r + 1), r + 2, r + 1)
~~~

**范围**　禁用的理由由程序限制承担。观察改变会使推理获准，并不指定先前的缺陷就是中间结论不够可信。

## 卢平有意解锁与唯一手段

[第十章第 247–248 页，注 1](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=256>)

> passcode

卢平不知道密码也能按出恰巧正确的数字。知道密码带来的能力，是可以有意而合理地把手机打开。作者由此回到正理派以理性行动为据的论式，并列出手段与目的原则。

### 4332

例证　[`deliberateChoice`](../../PhilosophyLean/RelativityBooks.lean#L4826)

两个状态各有对应的成功行动。若两者给同一信号，无法按信号总选对。能读出状态时便能选对。

~~~text
(∀(w : 𝔹) . ∃(a : 𝔹) . a = w) ∧ ¬canSelect(λ(x : 𝔹) . ⋆, Eq) ∧ canSelect(λ(w : 𝔹) . w, Eq)
~~~

**范围**　这里把有办法表示为有一个统一的选择函数。偶然做对只需某次状态与行动相配。

### 4333

推论　[`informationNeeded`](../../PhilosophyLean/RelativityBooks.lean#L4833)

每种状态下成功都只许匹配该状态的行动，且有据所收信号必成的方法，则给同一信号的两个状态必相同。

~~~text
∀(W, S : 𝒰) (signal : W → S) (success : W → W → Prop) . (∀(a, w : W) . success(a, w) ⟶ a = w) ⟶ canSelect(signal, success) ⟶ (∀(x, y : W) . signal(x) = signal(y) ⟶ x = y)
~~~

**范围**　若几种情况共用一种成功操作，就无需逐一辨认它们。信息可分辨也还不是知识的充分条件。

### 4334

推论　[`unique_means`](../../PhilosophyLean/RelativityBooks.lean#L824)

若两条前提可共同用于某表，前者保证成功手段只能是甲，后者保证甲成功，且许可表都非空，则有一张许可表上甲是唯一处处成功的计划。

~~~text
∀(W, Act : 𝒰) (a : Act) (success : Act → W → Prop) (ok : (W → Prop) → Prop) (p, q : W → Prop) . UsableTogether(ok, p, q) ⟶ (∀(w : W) . p(w) ⟶ (∀(b : Act) . success(b, w) ⟶ b = a)) ⟶ (∀(w : W) . q(w) ⟶ success(a, w)) ⟶ (∀(d : W → Prop) . ok(d) ⟶ (∃(w : W) . d(w))) ⟶ (∃(d : W → Prop) . ok(d) ∧ Achieves(success, d, a) ∧ (∀(b : Act) . Achieves(success, d, b) ⟶ b = a))
~~~

**范围**　非空使唯一性有实际见证。由此到应意图做甲，还须有追求目标的规范理由。

## 严格支配、冰淇淋车与迭代

[第十章第 248–249 页，注 2，参 §4.2 第 94–98 页](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=257>)

> Strict Dominance Reasoning

作者要求行动不改变所处格子、分格穷尽、每格甲都较好时偏好甲。博弈里会反复用到理性选择原则，因此每次推理允许的微小误差可能积累。

### 4335

推论　[`dominance_from_partition`](../../PhilosophyLean/RelativityBooks.lean#L837)

设两项前提可在同一张许可表上合用。若第一项保证情形的归属格在所列各格之中，第二项保证落入任一列出格的情形里甲都严格胜乙，则存在一张许可表，甲在表上逐列严格胜乙。

~~~text
∀(W, Act, I : 𝒰) (a, b : Act) (t : Table(Act, W)) (ok : (W → Prop) → Prop) (p, q : W → Prop) . UsableTogether(ok, p, q) ⟶ (∀(cell : W → I) (listed : I → Prop) . (∀(w : W) . p(w) ⟶ listed(cell(w))) ⟶ (∀(w : W) . q(w) ⟶ (∀(j : I) . listed(j) ⟶ cell(w) = j ⟶ t(b, w) < t(a, w))) ⟶ (∃(d : W → Prop) . ok(d) ∧ StrictlyBeats(t, d, a, b)))
~~~

**范围**　分格函数只读情形，两项行动共用它。表非空与实际应偏好哪项没有写进结论。

### 4336

推论　[`both_at_centre`](../../PhilosophyLean/RelativityBooks.lean#L849)

若凡已知的范围都获准使用，已知对手只在内侧，又准用全部位置，且两车的选址在每一许可范围内都不受严格支配，则两车都取中央，即书中第 3 位（Lean 编号 2）。

~~~text
∀(a, b : Spot) (knows, ok : (Spot → Prop) → Prop) . KAE(knows, ok) ⟶ knows(inner) ⟶ ok(λ(x : Spot) . ⊤) ⟶ (∀(d : Spot → Prop) . ok(d) ⟶ Undominated(sales, d, a) ∧ Undominated(sales, d, b)) ⟶ a = 2 ∧ b = 2
~~~

**范围**　程序让两车共用知识和许可条件。各自如何知道对方不取端点，须回看第四章的推理。

### 4338

例证　[`iterativeLoss`](../../PhilosophyLean/RelativityBooks.lean#L4851)

逐步都能由 i 推到 i+1，走到 n 大于 1 却不能从零一次推出 n。

~~~text
∀(n : ℕ) . 1 < n ⟶ (∀(i : ℕ) . infer(i, i + 1)) ∧ ¬infer(0, n)
~~~

**范围**　借用一英里余量示出逐步近似的累积风险。具体博弈是否累积还取决于所用的推断规则。

## 归知者的用途与当事人应做的探究

[第十章第 249–251 页，参 §§5.5–5.6](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=260>)

> evidential support

结尾重提证据强度同探究的关系。说话者的用途可以影响一句归知的话，行动者眼下要做和应当做的探究也会决定哪些起点合宜。

### 4337

例证　[`ascriberAndActor`](../../PhilosophyLean/RelativityBooks.lean#L4842)

证据强度达到旁观者要求却未达到当事人要求。按当事人标准归知能推出满足行动要求，按旁观者标准归知却推不出。

~~~text
∀(outsider, strength, self : ℕ) . outsider ≤ strength ⟶ strength < self ⟶ ([ascribe : ℕ → Prop ≔ λ(requirement : ℕ) . requirement ≤ strength] [act : Prop ≔ self ≤ strength] (ascribe(self) ⟶ act) ∧ ¬(ascribe(outsider) ⟶ act))
~~~

**范围**　自我归知与行动共用一条标准，本例中前件未满足。作者针对的是靠说话者用途解释行动许可的办法。

### 4339

推论　[`dutyAndKnowledge`](../../PhilosophyLean/RelativityBooks.lean#L4857)

原先免于风险批评，加入一项应否核查待定的探究，合并后仍免于批评恰在没有核查义务时。若确有义务，遵守知识规范就不能算知道。

~~~text
∀(i : Inquiry(𝔹, 𝟙)) . Immune(i, ⋆) ⟶ (∀(check : Prop) . (Immune(unite(i, moralInquiry(check)), ⋆) ↔ ¬check) ∧ (∀(k : 𝟙 → Prop) . RespectsIRT(unite(i, moralInquiry(check)), k) ⟶ check ⟶ ¬k(⋆)))
~~~

**范围**　新增核查按第五章设为预取待查项会冒错。免于此项批评只检验知识的一项必要条件。
