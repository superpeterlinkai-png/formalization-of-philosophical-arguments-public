# 马克思　逐项对读与反例

[回到本章](../Marx.md) · [总目](../README.md) · [定义与证明](../arguments/Marx.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 林木盗窃法辩论中的三种取木行为

### timber

[《关于林木盗窃法的辩论》，1842 年 10 月 25 日，MEW 1，111–112](<https://e-und-p.org/mlwerke.de/me/me01/me01_109.htm>) · [正文第 7 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L7) · [Lean 第 16 行](../arguments/Marx.lean#L16)

> Gefälltes Holz ist schon formiertes Holz

砍下的木材已经是加工成形的木材。

立法辩论中有人主张把捡枯枝并入盗窃。马克思另列长在树上的木、所有人砍伐的木材和自然脱落的枝条，考察带走它们各做了什么。

~~~lean
¬ ∃ f : Bool → Prop, ∀ x, f (detached x) ↔ takesProperty x
~~~

**回译**　按论辩中给定的分类，若只看木头在行为之前是否已经脱离树，就没有一条规则能逐案还原取走它是否侵害所有权的判断。

**范围**　三种情形及对所有权的判断写在定义里。马克思后面还以行为的内容和形式为标准辨别意图。这一步和对个案动机的查证都没有放进模型。

## 阶级的形成、交通与持久的组织

### plots

[《路易·波拿巴的雾月十八日》第七章，MEW 8，198](<https://e-und-p.org/mlwerke.de/me/me08/me08_194.htm>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L43) · [Lean 第 27 行](../arguments/Marx.lean#L27)

> nur lokaler Zusammenhang

仅有地方范围的联系。

描述分散的小农家庭时，马克思说，共同的经济处境使他们构成一个阶级。就他们之间只有地方联系、没有全国联系和政治组织而言，他们又不构成一个阶级，不能以自己的名义主张阶级利益。此式取后一处的地方局限。

~~~lean
∀ {X V : Type} (v : X → V) (R : X → X → Prop), (∀ x y, R x y → v x = v y) → ∀ a b, v a ≠ v b → ¬ Chain R a b ∧ ∃ f : X → Nat, (∀ i j, f i = f j) ∧ ¬ Chain R a b
~~~

**回译**　每条联系都只在村内时，两个不同村的家庭之间没有任意有限长的这种联系链。所有家庭都可取同一利益标号，而这条链仍不存在。

**范围**　把地方定为边界不重叠的村是强读。若有跨村报刊、组织者或迁徙，须改写前提。可达也不充分保证能共同作政治决定。

## 在别的商品身上表现自己的价值

### shares

[《资本论》第一卷第一章第四节，MEW 23，92–93](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>) · [正文第 71 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L71) · [Lean 第 179 行](../arguments/Marx.lean#L179)

> eine doppelte Rolle spielen

起双重作用。

设想共同生产，再为了同商品生产比较，另设各人的生活资料份额按其劳动时间确定。

~~~lean
∀ x y : Nat, x ≠ y → ∃ a b c d : Nat, a+b = 2*(x+y) ∧ c+d = a+b ∧ a = 2*x ∧ b = 2*y ∧ c = d ∧ a ≠ c
~~~

**回译**　两人时数不同，可取两份总额相同的分配表。第一张按工时各给两倍单位，第二张对分，第一人的所得会改变。

**范围**　两人各自的工时给定，可分总额取两人工时之和的两倍。对分是另加的安排。各项劳动的社会配比、总产品怎样形成、扣除项和需要结构均未建模。检验的是给定工时能否单独确定分配法。

## 一笔交易和一串支付

### pause

[《资本论》第一卷第三章第二节 a，MEW 23，127–128](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L77) · [Lean 第 189 行](../arguments/Marx.lean#L189)

> keiner braucht unmittelbar zu kaufen

谁也不必立即买。

甲把商品卖给乙，同时乙从甲手中买入。甲随后用所得货币买另一种商品，是可延后的另一次交易。

~~~lean
(∀ i j, sells i j ↔ buys j i) ∧ ∃ i j, sells i j ∧ ¬∃ k, buys i k
~~~

**回译**　在同一段时间，甲卖给乙恰好是乙向甲买。仍可有一个卖出者在这段时间内没有向任何人买入。

**范围**　取两个不同主体和一笔交易。限定同一时间片，后续买入悬置。没有将危机的可能改写成某次危机必然发生。

### currency

[《资本论》第一卷第三章第二节 b，MEW 23，133](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>) · [正文第 79 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L79) · [Lean 第 197 行](../arguments/Marx.lean#L197)

> eine Geldmasse von 8 Pfd.St.

八镑货币。

比较四笔各二镑的同时支付和同一笔货币接连转手四次。

~~~lean
∀ m : Nat, (4*2 ≤ m ↔ 8 ≤ m) ∧ (4*2 ≤ 4*m ↔ 2 ≤ m) ∧ (2 ≤ m ∧ m < 8 → 4*2 ≤ 4*m ∧ ¬4*2 ≤ m)
~~~

**回译**　现金同时够用须至少八镑。若能全额周转四次，总支付能力达到八镑只须备足二镑。二至不足八镑时只有后一不等式成立。

**范围**　每次金额相同，前一笔的收款人可马上接着付。若各笔互不衔接或另有余额的要求，合计支付能力还不能保证每一笔都付得出去。

### clear

[《资本论》第一卷第三章第三节 b，MEW 23，151–152](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L81) · [Lean 第 203 行](../arguments/Marx.lean#L203)

> Die Schuldforderungen von A an B

甲对乙的债权。

甲向乙、乙向丙、丙向甲各有一笔债权。对账时可相互抵销一部分。

~~~lean
∀ i j l k : Nat, k ≤ i → k ≤ j → k ≤ l → (i-k)+l = i+(l-k) ∧ (j-k)+i = j+(i-k) ∧ (l-k)+j = l+(j-k) ∧ (i-k + (j-k) + (l-k) = 0 ↔ i = k ∧ j = k ∧ l = k)
~~~

**回译**　三笔各减同一数且不超任一债额，三方各自应收与应付之差都保持。剩余总额为零当且仅当原来三笔全等于所减数。

**范围**　这里把净额相等写成交叉相加。抵销要求债权可比较且具备结算条件。没有假定一切债务都可抵销。

## 目的、价值的转移和「最后一小时」

### yarn

[《资本论》第一卷第五章第二节，MEW 23，205、208–209](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>) · [正文第 106 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L106) · [Lean 第 211 行](../arguments/Marx.lean#L211)

> zwei verschiedne Größen

两个不同的量。

工人一天的劳动力价值与实际使用所增加的价值可以不同。每六小时纺十磅，纱值十五先令，材料和磨损合十二。

~~~lean
∀ n : Int, 15*n-(12*n+3) = 3*(n-1) ∧ (15*n > 12*n+3 ↔ 1 < n) ∧ 15*1 = 12*1+3 ∧ 15*2 = 12*2+3+3
~~~

**回译**　按批数乘十五，扣每批十二和整日一次的三，差为批数减一的三倍。超过一批才有正差。一批恰偿支出，两批多三。

**范围**　有符号整数让差额可为负。批数的物理解释只取一批和两批，且用满原例的六或十二小时。买入价、耗费和售出条件均沿原例。

### remaining

[《资本论》第一卷第七章第二节，MEW 23，235–236，印刷页 236 首段](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band23.pdf#page=238>) · [正文第 108 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L108) · [Lean 第 218 行](../arguments/Marx.lean#L218)

> Umgekehrt stellen die übrigbleibenden

反过来，剩下的部分表示……

二十磅纱值三十先令。把整日新加六先令集中表现在一部分纱上。

~~~lean
∀ w : Nat, (30*w = 6*20 ↔ w = 4) ∧ (10*w = 2*20 ↔ w = 4) ∧ 10*16 = 8*20 ∧ 10*4 ≠ 8*20
~~~

**回译**　按全批单价代表六先令的恰为四磅，正占十分之二。十六磅才是十分之八，四磅不符。

**范围**　印页首行分子是二，德文网页此处作八。份额是价值构成的表现，不能用来划出哪些纱含有过去劳动。

### senior

[《资本论》第一卷第七章第三节，MEW 23，240–241](<https://e-und-p.org/mlwerke.de/me/me23/me23_226.htm>) · [正文第 110 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L110) · [Lean 第 223 行](../arguments/Marx.lean#L223)

> die überschüssigen

超出的那部分。

马克思答西尼尔，沿用原日长十一小时半，假定一半是必要劳动，按十五分钟一格复算。

~~~lean
∀ d : Nat, 23 ≤ d → (d-23 = 0 ↔ d = 23) ∧ 46-23 = 23 ∧ (52-23)*100 = 126*23 + 2 ∧ (42-23)*100 = 82*23 + 14 ∧ 52-23 < 2*(46-23) ∧ 0 < 42-23
~~~

**回译**　必要劳动固定二十三格。原日剩二十三格。延至五十二格，率为百分之一百二十六又二十三分之二，剩余劳动未加倍。缩为四十二格，率仍有百分之八十二又二十三分之十四。刚好二十三格才归零。

**范围**　只处理日长至少够补偿必要劳动的区间。不能由固定必要劳动的例题推算改变工作日后各厂的实际净利。

## 工作日、协作和机器的采用

### machine

[《资本论》第一卷第十三章第二节，MEW 23，413–414](<https://e-und-p.org/mlwerke.de/me/me23/me23_391.htm>) · [正文第 120 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L120) · [Lean 第 41 行](../arguments/Marx.lean#L41)

> Für das Kapital jedoch drückt sich diese Grenze enger aus

对资本来说，这个限度收得更窄。

马克思把机器的生产耗费同它所替代的总劳动比较，又同替代掉的劳动力价值比较。英镑例中机器费恰等于被替代者的工资。

~~~lean
∀ p u k : Nat, (k < p + u ∧ ¬ k < p ↔ p ≤ k ∧ k < p + u) ∧ ((∃ b, b < p + u ∧ ¬ b < p) ↔ 0 < u) ∧ (0 < u → p < p + u ∧ ¬ p < p)
~~~

**回译**　用同一尺度记已付部分、未付部分和机器耗费。省总劳动而不省工资成本的范围，从已付部分起，到两部分之和以前。恰在未付部分为正时这个范围非空，机器费等于工资即为一例。

**范围**　须按同等产出和可比期间折算，令工资反映劳动力价值。没有假定企业只据此作决定，未含维修、强度、售价和信贷条件。

## 家庭劳动、计时工资和计件工资

### family

[《资本论》第一卷第十三章第三节 a，MEW 23，417](<https://e-und-p.org/mlwerke.de/me/me23/me23_391.htm>) · [正文第 126 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L126) · [Lean 第 243 行](../arguments/Marx.lean#L243)

> kostet vielleicht mehr

也许花得更多。

雇主从只买一人的劳动力转到雇用一家四人，工作日的数目也改变。

~~~lean
∀ w : Nat, 0 < w → ∃ v, w < v ∧ v < 4*w
~~~

**回译**　对正的原工资，存在一种全家合计工资，高于原工资又低于其四倍。每人各给一天，四天合计的每工作日平均数便低于原来。

**范围**　这是一个相容的数例。四天均长是简化，平均支出不显示各人工资分布，也没有由此量出剩余劳动的实际增加。

### hourly

[《资本论》第一卷第十八章，MEW 23，566](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>) · [正文第 138 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L138) · [Lean 第 229 行](../arguments/Marx.lean#L229)

> Preis der Arbeitsstunde

一小时劳动的价格。

日工资三先令，工作日由十小时改至十二、十五小时。

~~~lean
∀ r s t : Nat, (10*r = 5*36 ∧ 12*s = 5*36 ∧ 15*t = 5*36 ↔ r = 18 ∧ s = 15 ∧ t = 12) ∧ 12 < 15 ∧ 15 < 18
~~~

**回译**　以五分之一便士为时价单位，时价取自然数。十、十二、十五小时的三个工作日各得三十六便士，当且仅当三种时价依次为十八、十五、十二个单位。后三个数逐次严格下降。

**范围**　原文的劳动价格按工资形式使用。恒定日工资与延长工时是这一行的比较条件。

### partDay

[《资本论》第一卷第十八章，MEW 23，567](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>) · [正文第 138 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L138) · [Lean 第 234 行](../arguments/Marx.lean#L234)

> nur 6 oder 8 Stunden

仅有六小时或八小时。

小时价三便士按十二小时的通常工作日算出，随后雇用时间变短。

~~~lean
∀ t : Nat, (3*t < 36 ↔ t < 12) ∧ 3*6 = 18 ∧ 3*8 = 24 ∧ 3*6 ≠ 24
~~~

**回译**　日收入低于三十六便士恰在工时不足十二时。六小时得十八便士，八小时得二十四便士。六小时所得达不到二十四便士。

**范围**　印页工时列六或八，钱数列二或一先令半。集合可对上，不能按出现顺序配对。这里按给定单价恢复对应关系。同页注 34 明说雇用不足的影响有别于普遍以法律缩短工作日。

### piece

[《资本论》第一卷第十九章，MEW 23，575、581](<https://e-und-p.org/mlwerke.de/me/me23/me23_574.htm>) · [正文第 140 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L140) · [Lean 第 238 行](../arguments/Marx.lean#L238)

> 48 Stück statt 24

四十八件替代二十四件。

一天工时不变，产量翻倍，日工资也保持原数，平摊到每件的工钱就只剩原来的一半。

~~~lean
∀ k : Nat, (24*6 = 48*k ↔ k = 3) ∧ 24*6 = 4*36 ∧ 48*6 = 4*72
~~~

**回译**　以四分之一便士计，原每件六单位。新价恰为三单位时，四十八件才同二十四件付得一样多，共三十六便士。若旧单价照付，则共七十二便士。

**范围**　算式区分生产率提高与计价规则。旧价照付仅用来辨别改变了哪项假设，不是另一项工资史记录。

### house

[《雇佣劳动与资本》，MEW 6，411](<https://e-und-p.org/mlwerke.de/me/me06/me06_397.htm>) · [正文第 142 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L142) · [Lean 第 162 行](../arguments/Marx.lean#L162)

> der benachbarte Palast

邻近的宫殿。

房屋比从前大，居住者拿来比较的邻居的房子也可能长得一样快或更快。

~~~lean
∀ s p : Nat, 0 < s → s < p → s < 2*s ∧ 2*s*p < s*(3*p) ∧ 2*s*p = s*(2*p)
~~~

**回译**　令小屋和宫殿高度分别为正数且后者较大。小屋加倍确实增高。若宫殿增至三倍，小屋同宫殿的高度比下降。若同增至两倍，比值不变。

**范围**　倍数自拟。作者在同比增长的情况下也谈不满加深，不能从比值相等推出感受不变，或把比值当成满足的定义。

### eight

[1865 年《工资、价格和利润》第一节，答韦斯顿](<https://www.marxists.org/archive/marx/works/1865/value-price-profit/ch01.htm#c1>) · [正文第 142 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L142) · [Lean 第 170 行](../arguments/Marx.lean#L170)

> the total amount remain eight

总数仍维持在八。

马克思先反对韦斯顿把国民生产总量当成定数，随后姑且让总量固定为八，调换工资与利润各自所占的份额。

~~~lean
2 + 6 = 8 ∧ 6 + 2 = 8 ∧ ¬∀ a b c d : Nat, a+b = 8 → c+d = 8 → a = c
~~~

**回译**　二加六与六加二都得八。两组的和都是八，不能保证各组的第一项相等。

**范围**　两项在两次分配中保持工资、利润的次序。这一步没有断定实际生产总额固定，也没有断言工会能选定分配比例。

## 劳动力同生产条件的分离再度出现

### combine

[《资本论》第一卷第二十三章第二节，MEW 23，654–655](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>) · [正文第 152 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L152) · [Lean 第 248 行](../arguments/Marx.lean#L248)

> bereits gebildeter Kapitale

已经形成的诸资本。

若原先独立的资本合在一处，个别资本的增大可以靠转移对已有生产条件的支配。

~~~lean
∀ x y : Nat, 0 < x → 0 < y → ∃ z, x < z ∧ y < z ∧ z = x + y
~~~

**回译**　任取两个正的自然数原额，均可合成一额，既比任一原额大，又恰等于原来两额之和。

**范围**　加法只隔离总量问题。企业兼并、竞争和信贷怎样促成集中，以及机器是否随之改造，须另作历史考察。

### seventh

[《资本论》第一卷第二十三章第三节，MEW 23，658 首段](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band23.pdf#page=660>) · [正文第 152 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L152) · [Lean 第 252 行](../arguments/Marx.lean#L252)

> in Arbeitskraft

投入劳动力。

取文中构成由一比一变成七比一的两端。比较可变部分的相对份额与绝对数。

~~~lean
∀ v w : Nat, 0 < v → 0 < w → (v < w ↔ 4*(v+v) < 7*w+w) ∧ 8*w = 7*w+w ∧ 5*w ≠ 7*w+w ∧ (∃ t : Nat, 0 < t ∧ v+v < 7*t+t ∧ ¬v < t)
~~~

**回译**　两期可变资本 v、w 都取正的自然数，旧总额 v+v，新总额 7w+w。w 大于 v 当且仅当新总额大于旧总额的四倍。新总额等于 8w，异于 5w。任给这样的 v，还能另取正整数 t，使 7t+t 超过旧总额而 t 不大于 v。

**范围**　印页末项占八分之一，网页一处作五分之一。总额增长速度和劳动力价格均需另给。此处没有用份额下降推断雇工绝对人数下降。

## 资本周转和社会总产品的补偿

### turns

[《资本论》第二卷第十六章第一节，MEW 24，296–299](<https://e-und-p.org/mlwerke.de/me/me24/me24_296.htm>) · [正文第 162 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L162) · [Lean 第 126 行](../arguments/Marx.lean#L126)

> Anzahl der Umschläge im Jahr

一年内的周转次数。

预付可变资本五百，每周转一次带来五百剩余价值。按五十周为一年，每五周周转一次。计算年率时把全年剩余价值的合计同这笔预付比较。

~~~lean
∀ s t : Nat, yearly s t = t * s ∧ yearly 500 10 = 5000 ∧ 100 * yearly 500 10 = 1000 * 500
~~~

**回译**　每轮取得同一量，做 t 轮的合计为 t 倍。每轮五百，十轮共五千，相对于五百预付额的年率为百分之一千。

**范围**　只算完整轮次，假定按期回流且能按原条件再次预付。没有从年率推断每一工作日的剩余劳动比率为百分之一千。

### transport

[《资本论》第二卷第六章第三节，MEW 24，150–151](<https://e-und-p.org/mlwerke.de/me/me24/me24_131.htm>) · [正文第 164 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L164) · [Lean 第 259 行](../arguments/Marx.lean#L259)

> der Eigentumstitel an der Sache

对该物的所有权凭证。

商品可原地多次易手，社会产品也可在没有买卖的条件下被运送。原文后例是作者对印加的描述。

~~~lean
∀ {E : Type} (travel deal : E → Prop), (∃ x, deal x ∧ ¬travel x) → (∃ x, travel x ∧ ¬deal x) → ¬(∀ x, deal x → travel x) ∧ ¬(∀ x, travel x → deal x)
~~~

**回译**　给定成交而未移位、移位而未成交的两个事例，两种全称蕴涵分别失败。

**范围**　事例作为前提。模型没有以逻辑证实印加经济史，也没有处理运输业所追加的价值。

### wear

[《资本论》第二卷第八章第一节，MEW 24，159](<https://e-und-p.org/mlwerke.de/me/me24/me24_158.htm>) · [正文第 166 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L166) · [Lean 第 267 行](../arguments/Marx.lean#L267)

> in gleichem Zeitraum doppelt soviel Wert

相等时间里给出两倍的价值。

两台同价机器分别用五年和十年。若每年均匀转移价值，在头五年中前一台转入产品的价值就是后一台的两倍。

~~~lean
∀ p u v : Nat, 5*u = p → 10*v = p → u = 2*v ∧ ∀ n : Nat, n ≤ 5 → n*u = 2*(n*v)
~~~

**回译**　若五份和十份的年转移量各合原值，前者每年给出的量为后者两倍。前五年内取同样年数累计亦然。

**范围**　年转移量不随年份变是另加的线性假设。乘积恒等式没有利用五年上界，机器仍在服役这一解释离不开上界。

### revolving

[《资本论》第二卷第十五章，MEW 24，260–262](<https://e-und-p.org/mlwerke.de/me/me24/me24_260.htm>) · [正文第 168 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L168) · [Lean 第 274 行](../arguments/Marx.lean#L274)

> ein zuschüssiges flüssiges Kapital

一笔追加的流动资本。

九周劳动期间，三周流通时间。要每周等额不中断地支出，比较压缩规模与增添预付两案。

~~~lean
∀ x y : Nat, (12*x ≤ 900 ↔ x ≤ 75) ∧ (12*100 ≤ 900+y ↔ 300 ≤ y) ∧ (9*100 = 900 ∧ 3*75 = 900-9*75)
~~~

**回译**　九百镑覆盖十二周，每周至多用七十五。每周仍用一百，至少要补三百。原规模九周用完九百，缩小后九周余钱刚好再用三周。

**范围**　只核对首笔资金回流前。各周所需相同，暂撇借贷、固定资本转移和剩余价值。生产规模能否缩小有技术条件。

### exchange

[《资本论》第二卷第二十章第二、三节，MEW 24，396–398](<https://e-und-p.org/mlwerke.de/me/me24/me24_391.htm>) · [正文第 177 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L177) · [Lean 第 60 行](../arguments/Marx.lean#L60)

> I (v+ m) gegen II c

第一部类的可变资本与剩余价值之和，同第二部类的不变资本相交换。

简单再生产图式分开生产资料和消费资料。两类产品各须既能按价值补偿，又能以所需实物形态替换或消费。

~~~lean
∀ c v m d w n : Nat, (bothMarkets c v m d w n ↔ v + m = d) ∧ (c+v+m)+(d+w+n) = (c+d)+((v+m)+(w+n)) ∧ bothMarkets 4000 1000 1000 2000 500 500 ∧ ¬ bothMarkets 4000 1000 1000 1900 600 500
~~~

**回译**　两类产品分项的供求都相等，恰好要求第一部类新增价值等于第二部类需补偿的不变部分。两边总数相等却无须这条件。原例分项都合，改动第二部类内部一百单位的构成，总数仍合，分项已不合。

**范围**　只保留两类产品的年度价值额，暂撇开尚未在年内作实物更新的固定资本磨损，全部剩余价值用于消费，排除积累和价格变动。类内的物品是否恰合需要、支付何时到位和固定资本的更新周期都没有保证。

### growth

[《资本论》第二卷第二十一章，图式 B，MEW 24，505–506](<https://e-und-p.org/mlwerke.de/me/me24/me24_485.htm>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L179) · [Lean 第 135 行](../arguments/Marx.lean#L135)

> 400 in konstantes Kapital zu verwandeln

其中四百要转为不变资本。

第一部类积累五百，原例分为四百新增不变资本和一百新增可变资本。第二部类从第一部类再买一百生产资料。

~~~lean
∀ a b x : Nat, a + b = 500 → (6000 = 4000 + a + 1500 + x ∧ 3000 = 1000 + b + 500 + (1500 - x) ∧ x ≤ 1500 ↔ x = b) ∧ (a = 400 → b = 100)
~~~

**回译**　第一部类新增生产资料 a 与新增工资 b 共 500。第二部类追加生产资料 x。生产资料 6000 恰好分作 4000、a、1500 和 x，消费资料 3000 恰好分作 1000、b、500 和 1500 减 x，且 x 不超过 1500，这三项合起来恰好要求 x 等于 b。若 a 为 400，则 b 为 100。

**范围**　第一部类原有工资和资本家消费共 1,500，恰好补足第二部类原有不变资本。到第 507 页下一轮，两数改为 1,650 和 1,600，两项追加额相等的结论就不适用。第二部类内部的追加工资计入其余消费资料之内，未决定它同资本家个人消费怎样分。没有推断积累率自动相同。

## 平均利润、信用和瀑布的地租

### capitals

[《资本论》第三卷第九章，MEW 25，166–167，两张数表及校注](<https://e-und-p.org/mlwerke.de/me/me25/me25_164.htm>) · [正文第 218 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L218) · [Lean 第 77 行](../arguments/Marx.lean#L77)

> Abweichung des Preises vom Wert

价格偏离价值的数额。

每笔预付一百。按实际消耗的不变资本和工资计算成本，剩余价值率取百分之百，平均分配利润。第四行依本页校注采用手稿的七十。

~~~lean
inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,70,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)
~~~

**回译**　五笔成本依次为 70、81、91、55、15，价值为 90、111、131、70、20，价格为 92、103、113、77、37。总剩余价值为 5 × 22，即 110。总价值和总价格各为 422。若把第四行的价值换回初版的 40，两项合计便不再相等。

**范围**　只验证这一表及异文影响。价格函数明确加二十二，平均率相同还依赖每笔预付相同。没有证明各部类一般地如何形成生产价格。

**试改**　将初版第四项四十作为从构成数据算出的结果保留下来。

~~~lean
inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,40,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)
~~~

[反例与反证](../arguments/Marx.lean#L301)　按该行算得七十。四十所在的那份表相加只有三百九十二，不能同时保留四百二十二的合计。

### costs

[《资本论》第三卷第九章，MEW 25，174–175](<https://e-und-p.org/mlwerke.de/me/me25/me25_164.htm>) · [正文第 222 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L222) · [Lean 第 88 行](../arguments/Marx.lean#L88)

> stets ein Irrtum möglich ist

这里始终可能出错。

一种商品以自己的生产价格卖出，又作为别的商品的投入被买进。若把买方所付成本直接等同于所耗生产资料的价值，就有可能漏掉差额。

~~~lean
∀ o n m p : Nat, p = m → (n + p = o + m ↔ n = o) ∧ (n + p < o + m ↔ n < o)
~~~

**回译**　给定总利润同总剩余价值相等，按两种成本口径算得的两种总额相等，恰好要求成本合计不变。后者成本较低也恰好使相应总额较低。

**范围**　只分离一个合计条件，既未给出新的投入价格，也未判定哪些均衡条件能保留这两个总量相等式。不同投入的升降仍可能相抵。

### offsets

[《资本论》第三卷第九章，MEW 25，166、174–175。以下改数是对表内合计条件的试验](<https://e-und-p.org/mlwerke.de/me/me25/me25_164.htm>) · [正文第 222 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L222) · [Lean 第 287 行](../arguments/Marx.lean#L287)

> Für das gesellschaftliche Gesamtkapital, wo Produktionspreis gleich Wert

就社会总资本而言，生产价格等于价值。

马克思在指出买进的生产资料按生产价格计入成本后，仍主张就社会总资本而言有此等式。这里将表中头两项成本作一增一减，检验总数相同是否要求每笔都沿用原数。

~~~lean
let revised := [71,80,91,55,15]; revised ≠ inputs.map cost ∧ total revised = total (inputs.map cost) ∧ revised.map (fun c => c + 22) = [93,102,113,77,37] ∧ total (revised.map (fun c => c + 22)) = total (inputs.map value) ∧ total ([71,81,91,55,15].map (fun c => c + 22)) = 423
~~~

**回译**　前两笔成本改为 71 和 80，五笔成本的列表改变，合计仍为 312。每笔都加 22，得到 93、102、113、77、37，合计等于原表总价值。若只把首笔加一，合计便是 423。

**范围**　两种改数都由本项目设定。计算仅用来分清逐笔相等与总计相等。各部门能否在相互购买中同时实现这些价格还须另查。

### rate

[《资本论》第三卷第十三章，MEW 25，232](<https://e-und-p.org/mlwerke.de/me/me25/me25_221.htm>) · [正文第 224 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L224) · [Lean 第 143 行](../arguments/Marx.lean#L143)

> so muß das Kapital sich verdoppeln

资本就必须加倍。

原例让利润率减半，总资本须加倍才保得住原来的利润量。资本超过这一倍数，利润量还能增加。

~~~lean
∀ a b r : Nat, 0 < r → (a * (2*r) = b * r ↔ b = 2*a) ∧ (a * (2*r) < b * r ↔ 2*a < b)
~~~

**回译**　后一利润率为正，原率是其二倍。两期利润相等恰须后期资本加倍。利润总量增加恰须后期资本超过原来的两倍。

**范围**　利润率用共同分母的分子表示。利润率减半取自例设。恒等式不证明历史上利润率必然下降，反作用因素见第十四章。

### paper

[《资本论》第三卷第二十九章，MEW 25，485](<https://e-und-p.org/mlwerke.de/me/me25/me25_481.htm>) · [正文第 228 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L228) · [Lean 第 280 行](../arguments/Marx.lean#L280)

> der kapitalisierte Ertrag

资本化的收益。

股份的年度收益增长可以抬高行情，年度收益不变而利率下降也能产生相同市价。

~~~lean
∀ k : Nat, (10*k = 200*10 ↔ k = 200) ∧ (5*k = 200*5 ↔ k = 200) ∧ (10*k = 200*5 ↔ k = 100)
~~~

**回译**　利率以半个百分点表示。年收十镑、利率百分之五与年收五镑、利率百分之二点五都给出二百镑。年收五镑按百分之五只值一百镑。

**范围**　每次只改变年收益或利率中的一项，假定收入可按预期取得。未计算市场恐慌时集中出售的影响。行情数值不唯一确定收益，更没有推出生产设备已经增加。

### waterfall

[《资本论》第三卷第三十八章，MEW 25，653–655、658–661](<https://e-und-p.org/mlwerke.de/me/me25/me25_653.htm>) · [正文第 230 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L230) · [Lean 第 152 行](../arguments/Marx.lean#L152)

> der Preis des Wasserfalls verschwände

瀑布的价格就随之消失。

水力厂以较低成本按同一市场价格卖出。若垄断瀑布的所有者取得全部超额利润，可把年度收入资本化。蒸汽厂技术改进又能使这项差额消失。

~~~lean
∀ s w r k : Nat, r = s - w → 5 * k = 100 * r → (s = 100 → w = 90 → r = 10 ∧ k = 200) ∧ (k = 0 ↔ s ≤ w) ∧ (115 - 90 = 25 ∧ (115 - 90) - (115 - 100) = 10)
~~~

**回译**　取两厂成本差的非负部分作年租，按百分之五资本化。成本一百和九十时租十，资本化为二百。蒸汽成本降到不高于水力厂，资本化额归零。假定售价一百一十五时水力厂利润二十五，比另一厂多十。

**范围**　模型沿用第 659、661 页按年租十镑计算的例子。第 655 页水力厂个别生产价格是一百零三镑半，同一般生产价格差十一镑半。第 659 页把所付地租计入厂主成本，计算利润的基数也随之改变。末句只算原表，未断言降本后价格还停在一百一十五，也未把价格消失说成水力不再有用。

## 公社、劳动时间和分配

### claims

[《哥达纲领批判》第一部分，MEW 19，20–21](<https://e-und-p.org/mlwerke.de/me/me19/me19_013.htm>) · [正文第 240 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L240) · [Lean 第 95 行](../arguments/Marx.lean#L95)

> einer hat mehr Kinder als der andre

一个人的孩子比另一个人多。

同量劳动扣除共同部分后分得同量消费资料，家庭情形却有差别。马克思用这类例子检查同一法权尺度怎样留下生活上的不等。

~~~lean
∀ g d : Nat, d < g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

**回译**　从同一正额中作相同且少于总额的扣除。剩余为 n，按二口和三口平均分的交叉乘积严格不等，也就没有一个相同的自然数份额可同时分尽两家所得。

**范围**　二人和三人的人数、家内均分是构造。严格不等用交叉乘法表示，不依赖整数除法舍去余数。没有把需要等同于人数或把人均最大化归给作者。

**试改**　容许扣除以后不剩分配额，仍断定按人口平均的两家份额严格不同。

~~~lean
∀ g d : Nat, d ≤ g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

[反例与反证](../arguments/Marx.lean#L308)　若等额扣尽，剩下的数是零，两口和三口都可恰好分尽，每口都是零。

## 英国的剥夺史和俄国村社的前途

### commune

[1881 年 3 月 8 日致维·伊·查苏利奇，法文复信，对读 MEW 19，242–243](<https://www.marxists.org/francais/marx/works/1881/03/km18810308.htm>) · [正文第 252 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L252) · [Lean 第 105 行](../arguments/Marx.lean#L105)

> expressément restreinte aux pays de l’Europe occidentale

明确限定于西欧各国。

复信先限缩所论历史运动的地域和所有制起点，随后另据专门研究断定公社是俄国社会新生的支点，并说明它要起到这一作用需要什么条件。

~~~lean
∀ {X : Type} (W T : X → Prop), (∀ x, W x → T x) → ∀ a, ¬ W a → (∃ p q : X → Prop, (∀ x, W x → ((p x ↔ T x) ∧ (q x ↔ T x))) ∧ p a ∧ ¬ q a) ∧ (∀ S P C : Prop, (S → P ∧ C) → (¬ P ∨ ¬ C) → ¬ S)
~~~

**回译**　只给一个地区内的过渡判断，可以有两种延伸，在该区完全相同，在区外指定的一例却相反。另若作为支点需要免于破坏并有正常发展条件，少一项就不足以担当这个角色。

**范围**　第一部分单取地域，略去所有权形式与必然性的模态，无法预言俄国。第二部分只保留两个必要条件，原信还有先消除破坏性影响、再保证正常发展条件的次序。原信还报告作者据专门研究形成的正面判断，不能把两个延伸都当作作者意见。
