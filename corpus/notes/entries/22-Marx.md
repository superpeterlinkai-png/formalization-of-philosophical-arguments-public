# 马克思　逐条核读

[著述与体系](../../systems/Marx.md) · [总目](../README.md) · [数据](../readings/22-Marx.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 空气、自用产品和无用劳动

[《资本论》第一卷第一章第 1 节，MEW 23，第 55 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Wer durch sein Produkt sein eignes Bedürfnis befriedigt

空气可以用而无须劳动生产，生产者也可以把自己的劳动产品直接用掉。若做出来的东西全无用处，花在其上的劳动也不算作形成价值的劳动。这三个例子各自用到一种必要条件。

### MRX-001

推论　[`use_boundary`](../../chapters/Marx.lean#L10) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-001)

若有价值之物必有用且耗费过劳动，商品必为别人生产，并且有不费劳动却有用之物、有费了劳动却无用之物，也有满足生产者自身需要而并非为别人生产的有用劳动产品，那么有的东西有用却无价值，有的耗费过劳动却无价值，还有满足生产者自身需要、有用且耗费过劳动的东西不成商品。

~~~text
∀ (X : 𝒰) (U V L C O N : X ⟶ Prop), (∀ x, V x ⟶ U x) ⟶ (∀ x, V x ⟶ L x) ⟶ (∀ x, C x ⟶ O x) ⟶ (∃ x, U x ∧ ¬ L x) ⟶ (∃ x, L x ∧ ¬ U x) ⟶ (∃ x, N x ∧ U x ∧ L x ∧ ¬ O x) ⟶ (∃ x, U x ∧ ¬ V x) ∧ (∃ x, L x ∧ ¬ V x) ∧ (∃ x, N x ∧ U x ∧ L x ∧ ¬ C x)
~~~

**范围**　自用例明确限于只供自己。怎样经交换转到别人手中，应连同此处恩格斯所加的说明来读。

## 动力织机进入英国以后

[第一章第 1 节，MEW 23，第 53–54 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Der englische Handweber

手织工把一定量的纱织成布仍花原来的时间，社会通行的生产条件却已改变，个人一小时的劳动产品约只代表原先一半的社会劳动。

### MRX-002

例证　[`handloom`](../../chapters/Marx.lean#L23) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-002)

原产量为正，若相同总时间内产量加倍且新的单位时间为正，原来每单位所需的时间就等于新时间的两倍，因而更长。

~~~text
∀ (q a b : ℕ), (0 < q) ⟶ (q * a = (q * 2) * b) ⟶ (0 < b) ⟶ a = 2 * b ∧ b < a
~~~

**范围**　这里把原文的约数取成整比。等式两边按社会必要时间折算，手织工自己的工时没有减半。

## 二十肘麻布等于一件上衣

[第一章第 3 节 A.1，MEW 23，第 63–64 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Pole desselben Wertausdrucks

麻布用上衣表现自身价值，上衣的自然形式成了表现材料。读表时从要表现价值的商品指向充当等价物的商品，排除用商品本身表现其价值。

### MRX-003

概念与条件　[`single_poles`](../../chapters/Marx.lean#L45) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-003)

整张表若只有甲指向乙，甲处相对价值形式，乙处等价形式，没有一种商品兼处两端。整表倒转后只有乙指向甲。

~~~text
∀ (G : 𝒰) (T : Table G) (a b : G), (Single T a b) ⟶ Relative T a ∧ Equivalent T b ∧ (∀ x, Relative T x ⟶ ¬ Equivalent T x) ∧ Single (transposeTable T) b a
~~~

**范围**　限于同一次简单价值表现。调换方向也就换了要表现哪种商品的价值，表中省去具体数量。

## 把展开式逐项倒转

[第一章第 3 节 B.3 至 C.1，MEW 23，第 79–80 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Jede dieser Gleichungen enthält aber rückbezüglich auch die identische Gleichung

麻布的价值逐一表现在上衣、茶等商品上。将这一系列等式全部倒转，才看得出各商品怎样共同用麻布表现自身价值。只留下成对出现的商品名，会丢失这一步所依赖的信息。

### MRX-004

概念与条件　[`reverse_total`](../../chapters/Marx.lean#L66) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-004)

一张表上只有一种商品表现自身的价值，它又以其余每一种商品表现价值，当且仅当把表中每一条价值表现倒转过来后，这一种商品就成了其余商品共同而唯一的等价物。两种情形下都须至少有一条价值表现。

~~~text
∀ (G : 𝒰) (T : Table G) (e : G), (Expanded T e ↔ General (transposeTable T) e)
~~~

**范围**　两式都要求至少有一条实际的价值表现，且「所有」依给定的商品种类而定。

### MRX-009

反例　[`pairing_insufficient`](../../chapters/Marx.lean#L137) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-009)

用麻布、上衣、金和小麦可以列出两张表，不计方向时各对商品完全相同。第一张以麻布为一般等价物。第二张只有麻布表现自身的价值，且分别用其余三种商品来表现，没有任何一种商品是一般等价物。

~~~text
∃ T U : Table Good, (∀ x y, Pairing T x y ↔ Pairing U x y) ∧ General T Good.linen ∧ Expanded U Good.linen ∧ ¬ ∃ e, General U e
~~~

**范围**　倒转后麻布分别指向上衣和金，已经足以排除等价端只有一种。这里比较价值表现的方向，未记录成交。

## 从共同的相对价值形式中排除麻布

[第一章第 3 节 C.2–3，MEW 23，第 82–83 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> mit einer einzigen Ausnahme

所有别的商品都在麻布上表现价值，麻布若也照样加入，就只剩麻布等于麻布。要表示麻布自己的相对价值，须反读这列式子。

### MRX-005

推论　[`excluded`](../../chapters/Marx.lean#L85) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-005)

在一般等价物已定的表中，一种商品处在相对端当且仅当它有别于该等价物，处在等价端当且仅当它就是该等价物。

~~~text
∀ (G : 𝒰) (T : Table G) (e : G), (General T e) ⟶ ((∀ x, Relative T x ↔ x ≠ e) ∧ (∀ x, Equivalent T x ↔ x = e))
~~~

**范围**　「排除」只关涉商品世界这里共有的相对价值形式。换表后麻布仍能有自己的价值表现。

### MRX-006

推论　[`unique_role`](../../chapters/Marx.lean#L100) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-006)

在同一张一般价值形式表里，若有两种商品各被认作一般等价物，它们必是同一种。

~~~text
∀ (G : 𝒰) (T : Table G) (e f : G), (General T e) ⟶ (General T f) ⟶ e = f
~~~

**范围**　定义已要求每条表现都指向同一种商品。取一条既有表现即可比对两个名称所指。

### MRX-008

例证　[`common_is_general`](../../chapters/Marx.lean#L129) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-008)

在麻布、上衣、金和小麦四种商品中任取一种，均可用它作一般等价物，让其余三种各自以它表现价值。

~~~text
∀ (e : Good), General (common e) e
~~~

**范围**　每换一种便另列一张表。要说明其中一种实际取得这种地位，还得追踪交换过程。

## 新出现的商品种类

[第一章第 3 节 C.1，MEW 23，第 80–81 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> jede neu auftretende Warenart muß das nachmachen

马克思用新商品也须照样表现价值，说明一般价值形式由商品世界共同形成。可以在旧表中选一条表现，看它进入扩大后的表时怎样约束新商品。

### MRX-007

推论　[`new_kind`](../../chapters/Marx.lean#L108) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-007)

设新旧两表都采用一般价值形式，且旧表上的每条表现经映射后在新表中仍成立。任取新表上的一种商品，若没有旧品种映到它，则新表的一般等价物就是旧等价物的像，这种商品也以它表现价值。

~~~text
∀ (G : 𝒰) (L : 𝒰) (T : Table G) (U : Table L) (e : G) (f : L) (embed : G ⟶ L), (General T e) ⟶ (General U f) ⟶ (∀ x y, T.shows x y ⟶ U.shows (embed x) (embed y)) ⟶ ∀ (z : L), (∀ x, z ≠ embed x) ⟶ f = embed e ∧ U.shows z (embed e)
~~~

**范围**　保留旧表现是所设条件。映射可以合并某些旧种类，新增者则须有别于全部旧种类的像。

## 商品所有者各以自己的商品为一般等价物

[第二章，MEW 23，第 101 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_099.htm>)

> nur die gesellschaftliche Tat

各自看来，别人的商品是自己商品的特殊等价物，自己的便算作一切别的商品的一般等价物。把这些价值表现原样放在一起，就会遇到能否合成一张共同表的限制。

### MRX-010

概念与条件　[`joint_iff`](../../chapters/Marx.lean#L153) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-010)

各表各有一般等价物，且指定一位所有者作参照。存在一张能保留每张表全部表现的一般价值形式表，当且仅当各表所选都同参照者一致。

~~~text
∀ (G : 𝒰) (I : 𝒰) (plans : I ⟶ Table G) (fav : I ⟶ G), (∀ i, General (plans i) (fav i)) ⟶ ∀ (base : I), (Joint plans ↔ ∀ i, fav i = fav base)
~~~

**范围**　参照者保证确有可取用的表。原样保留是此次检验的约束，交换中各方的做法还可能改变。

### MRX-011

反例　[`own_goods_conflict`](../../chapters/Marx.lean#L173) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-011)

麻布、上衣、金和小麦各自都能在以它为中心的表里充当一般等价物，却没有一张一般价值形式表能同时保留这四张表里的全部表现。

~~~text
(∀ i, General (common i) i) ∧ ¬ Joint common
~~~

**范围**　只取上衣和麻布各自担任这一角色的两表就会冲突。马克思接着谈的是实际的社会行动，其形成过程未化作投票。

## 一般等价形式与金相结合

[第一章第 3 节 C.3 至 D，MEW 23，第 83–84 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> durch gesellschaftliche Gewohnheit endgültig

由一般价值形式过渡到货币形式，金的特殊自然形式经社会习惯取得固定地位。先把「固定」严格读作过了某时便持续担任一般等价物，可以检查按期观察能支持哪些陈述。

### MRX-012

推论　[`fixed_unique`](../../chapters/Marx.lean#L183) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-012)

若同一历程中两种商品各从某期起始终担任一般等价物，它们就相同。

~~~text
∀ (G : 𝒰) (H : ℕ ⟶ Table G) (e f : G), (Fixed H e) ⟶ (Fixed H f) ⟶ e = f
~~~

**范围**　取两个起点中较晚的一期，问题便归到同表的唯一性。是否真有这样的一期仍须历史说明。

### MRX-013

反例　[`finite_window`](../../chapters/Marx.lean#L192) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-013)

任给一个观察截止期，可以有两段历程，在截止期及此前各期，价值表现表都逐期相同。第一段从头到尾固定以金为一般等价物。第二段每期都有一般等价物，却没有哪一种商品从某期起一直担任这个角色。

~~~text
∀ (n : ℕ), ∃ P Q : ℕ ⟶ Table Good, (∀ t, t ≤ n ⟶ P t = Q t) ∧ (∀ t, General (P t) Good.gold) ∧ (∀ t, ∃ e, General (Q t) e) ∧ Fixed P Good.gold ∧ ¬ ∃ e, Fixed Q e
~~~

**范围**　第二段在截止期后按奇偶改用麻布和金，专为检验有限观察而设。社会习惯怎样形成还要另查。

## 商品体显得自有的属性

[第一章第 4 节，MEW 23，第 86–87 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>)

> Fetischismus, der den Arbeitsprodukten anklebt

商品形式使劳动的社会性质表现为劳动产品自身的对象性特征。可拿金作一项局部检查，把它放回不同价值表现，看看只凭品名能认出哪些等价关系。

### MRX-014

反例　[`mediated_role`](../../chapters/Marx.lean#L213) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-014)

用麻布、上衣、金和小麦轮流作一般等价物，便有四张表。只按商品种类作同一种判别，无法在每张表里都认准哪些商品处于等价形式。

~~~text
¬ ∃ F : Good ⟶ Prop, ∀ e x, Equivalent (common e) x ↔ F x
~~~

**范围**　金在以金为等价物的表里被选中，在以麻布为等价物的表里落选。变换关系能显出地位的依存性，尚未解释这种地位何以显作物本身的性质。

## 一夸特小麦的报价

[第三章第 1 节，MEW 23，第 116–117 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>)

> zu 3 Pfd.St., oder zwingen sie, ihn zu 1 Pfd.St. zu notieren

表示一夸特小麦价值量的货币额取两镑，行情却可能容许报三镑，或迫使卖家报一镑。即使报价偏离价值量，小麦的价格仍以货币表示。

### MRX-015

例证　[`wheat_prices`](../../chapters/Marx.lean#L226) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-015)

若许可报价中有一镑和三镑，就存在一张以金为一般等价物的表，使小麦既可报价低于两镑，也可报价高于两镑。

~~~text
∀ (possible : ℕ ⟶ Prop), possible 1 ⟶ possible 3 ⟶ ∃ T, General T Good.gold ∧ (∃ p, Quote T possible p ∧ p < 2) ∧ (∃ p, Quote T possible p ∧ 2 < p)
~~~

**范围**　两种可能的行情由前提分别给出。价值表现的方向在两次报价中相同。

## 预付货币的回流

[第四章第 1 节，MEW 23，第 165 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> Dieses Inkrement oder den Überschuß über den ursprünglichen Wert

在货币、商品、更多货币这一运动中，首尾同为货币，可以直接相减。马克思把超过原预付价值的增量称为剩余价值。

### MRX-016

概念与条件　[`increment_iff`](../../chapters/Marx.lean#L236) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-016)

在同一货币单位下，回流额等于预付额加一笔正增量，当且仅当回流额大于预付额。

~~~text
∀ (a b : ℕ), (Increment a b ↔ a < b)
~~~

**范围**　金额按整单位计，反向取两额之差。货币经手何种商品、增量从何而来，都还要顺着购买和出售往下看。

## 四十镑的酒换五十镑的谷物

[第四章第 2 节，MEW 23，第 177–178 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> seine Verteilung zwischen A und B hat sich verändert

甲用酒换得乙的谷物，自己多得十镑价值，双方合计仍是九十镑。把这种重新分配反复进行，可逐步检查价值总额。

### MRX-017

推论　[`redistribution`](../../chapters/Marx.lean#L249) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-017)

在只准双方彼此划转的两个账户之间，任意有限次划转后，总额都等于原有两额之和。

~~~text
∀ (a b x y : ℕ), (Transfers a b x y) ⟶ a + b = x + y
~~~

**范围**　每一步都从一边扣去另一边增加的数额。零步也计入，且不容第三方转入或另有生产。

### MRX-018

推论　[`gain_and_loss`](../../chapters/Marx.lean#L256) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-018)

两个账户之间经过任意有限次的相互划转，合计都不会增加。甲的期末金额高于期初，当且仅当乙的期末金额低于期初。

~~~text
∀ (a b x y : ℕ), (Transfers a b x y) ⟶ (¬ Increment (a+b) (x+y) ∧ (Increment a x ↔ y < b))
~~~

**范围**　逐次交换的比价省去了，结论只比较首尾。九十镑的例子在其内，双方原有多少并不影响这层关系。

## 棉花和纱锭转入的价值

[第六章，MEW 23，第 223–224 页，参第七章第 1 节第 226–228 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_214.htm>)

> Er reproduziert sein eignes Äquivalent und einen Überschuß darüber

产品一面保存耗用掉的生产资料的价值，一面取得活劳动新加的价值。用同一小时所形成的价值折算必要劳动时间和剩余劳动时间，便能看出预付额从何处得到补偿。

### MRX-019

概念与条件　[`product_split`](../../chapters/Marx.lean#L278) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-019)

一日产品价值等于本期计入的预付额加剩余价值。预付额含耗去的生产资料价值和劳动力价值，剩余价值等于每小时新价值乘剩余工时。

~~~text
∀ (d : Day), product d = advance d + surplus d
~~~

**范围**　生产资料只计本期耗用部分。旧价值的转移和新价值的形成分别写入定义，等式靠乘法分配律整理而得。

## 纺纱超过补偿劳动力价值的时点

[第五章第 2 节，MEW 23，第 208–209 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>)

> Dauert der Wertbildungsprozeß über diesen Punkt hinaus

纺纱持续十二小时，棉花和纱锭耗费二十四先令，劳动力值三先令。二十磅纱仍按每磅一先令六便士算，合计三十先令。在六小时补回劳动力价值后，纺纱还在继续。

### MRX-020

推论　[`valorization`](../../chapters/Marx.lean#L282) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-020)

当每小时形成的价值为正、劳动力按价值支付时，产品价值超过预付额，当且仅当工作日长于必要劳动时间。

~~~text
∀ (d : Day), (Increment (advance d) (product d) ↔ d.n < hours d)
~~~

**范围**　这里把工作日分成必要和剩余两段，允许后一段为零。劳动能够延长的条件要到第八章才作专门讨论。

### MRX-021

例证　[`yarn_case`](../../chapters/Marx.lean#L292) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-021)

可以有一个十二小时的工作日。按半先令计，劳动力价值为 6，预付额为 54，二十磅纱每磅值 3，共值 60。产品价值超过了预付额。若另一账户起初和最后都为零，就不可能仅靠两账户之间的划转使这笔预付从 54 增至 60。

~~~text
∃ d : Day, hours d = 12 ∧ wage d = 6 ∧ advance d = 54 ∧ product d = 60 ∧ product d = 20 * 3 ∧ Increment (advance d) (product d) ∧ ¬ Transfers (advance d) 0 (product d) 0
~~~

**范围**　原例以先令计的差额是三。账户检验接回第四章的封闭划转条件，纱的数量与单价由原例给定。

## 必要劳动和剩余劳动的时间比

[第七章第 1 节，MEW 23，第 231–232 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_226.htm>)

> Diesen Teil des Arbeitstags nenne ich Surplusarbeitszeit

为补偿劳动力价值所做的劳动占一天的一段，此后耗费的劳动形成剩余价值。两段若以同一尺度折算，就可以在价值量和工时之间换算比率。

### MRX-022

推论　[`time_ratio`](../../chapters/Marx.lean#L304) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-022)

劳动力按价值所得的工资为正，剩余价值乘必要劳动时间等于工资乘剩余劳动时间，故剩余价值率等于剩余劳动时间与必要劳动时间之比。

~~~text
∀ (d : Day), 0 < wage d ∧ surplus d * d.n = wage d * d.s
~~~

**范围**　必要时间和小时新价值都严格为正，交叉相乘可保留分数的确切比值。

## 分母取整个工作日

[第十六章，MEW 23，第 553–554 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_553.htm>)

> Mehrarbeit /Arbeitstag

第十六章列出派生公式。剩余劳动占全部劳动的份额，以一天的两段之和作分母。剩余价值率在时间表示中只用必要劳动那一段作分母。

### MRX-023

推论　[`share_below_rate`](../../chapters/Marx.lean#L309) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-023)

若剩余劳动时间为正，它占全日的份额严格小于剩余价值与所付劳动力价值之比。

~~~text
∀ (d : Day), (0 < d.s) ⟶ wage d * d.s < surplus d * hours d
~~~

**范围**　在同一小时折算率下，差别全在分母。若剩余劳动为零，两数便同为零。

## 六小时必要劳动以后的三种延长

[第八章第 1 节，MEW 23，第 245–246、249 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_245.htm>)

> drei verschiedne Arbeitstage von 7, 9 und 12 Stunden

图上从 a 到 b 都是六小时，从 b 到 c 的延长线则分别为一、三、六小时。购买同样价值的劳动力，还留下确定工作日长度的问题。

### MRX-024

例证　[`open_day`](../../chapters/Marx.lean#L318) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-024)

可以有三个工作日，必要劳动都是六小时，工资相同，工作日分别为七、九、十二小时。三天的产品价值都超过各自的预付额，剩余价值依次严格增大。

~~~text
∃ a m b : Day, a.n = 6 ∧ m.n = 6 ∧ b.n = 6 ∧ wage a = wage m ∧ wage m = wage b ∧ hours a = 7 ∧ hours m = 9 ∧ hours b = 12 ∧ Increment (advance a) (product a) ∧ Increment (advance m) (product m) ∧ Increment (advance b) (product b) ∧ surplus a < surplus m ∧ surplus m < surplus b
~~~

**范围**　例中每小时都形成一个单位的新价值。关于工作日界限的生理条件和劳资争执，须接着读第八章。

## 雇佣人数减半时的剩余价值量

[第九章，MEW 23，第 321–322 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_321.htm>)

> ebenfalls einen Mehrwert von 50 Talern

必要劳动仍占六小时，把九小时日延至十二小时，每人剩余劳动从三小时增至六小时。马克思用同一笔五十塔勒的剩余价值核对总量。

### MRX-025

例证　[`mass_not_rate`](../../chapters/Marx.lean#L332) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-025)

可以有两个工作日，工资相同，必要劳动都是六小时，剩余劳动分别为三小时和六小时。后一日每人的剩余价值及其对工资之比都上升，五十人的剩余价值却恰好等于前一日一百人的总额。

~~~text
∃ a b : Day, a.n = 6 ∧ b.n = 6 ∧ a.s = 3 ∧ b.s = 6 ∧ wage a = wage b ∧ surplus a < surplus b ∧ surplus a * wage b < surplus b * wage a ∧ 50 * surplus b = 100 * surplus a
~~~

**范围**　按工时折算两边都是三百小时。工资以平均劳动力价值计，这个抵补幅度用到了给定的可延长工时。

## 工时变动的合并计算

[第十五章第 I、III–IV 节，MEW 23，第 543–544、547–552 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_542.htm>)

> Größe des Arbeitstags und Intensität der Arbeit konstant

马克思分别改变工作日、强度与生产力。先取每小时形成的价值保持相同的两天，比较总时数扣除必要劳动时间后各剩多少。

### MRX-026

推论　[`increase_test`](../../chapters/Marx.lean#L340) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-026)

若两日每小时新增的价值相同，则后一日的剩余价值较大，当且仅当后一日总工时加前一日必要工时，大于前一日总工时加后一日必要工时。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (surplus a < surplus b ↔ hours a + b.n < hours b + a.n)
~~~

**范围**　移项可避免自然数减法把负差截成零。强度若改变单位时间所加的价值，须重给系数。

## 绝对剩余价值所凭的延长

[第十四章，MEW 23，第 532–533 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_531.htm>)

> Produktion des absoluten Mehrwerts dreht sich nur um die Länge des Arbeitstags

在补偿劳动力价值所需的时间已定时，把工作日延长，新增的那段便落在剩余劳动时间内。

### MRX-027

推论　[`absolute_route`](../../chapters/Marx.lean#L351) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-027)

若两日每小时新增的价值和必要工时分别相同，则后一日的剩余价值较大，当且仅当后一日的总工时较长。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (a.n = b.n) ⟶ (surplus a < surplus b ↔ hours a < hours b)
~~~

**范围**　用必要时间不变这一条件抽出延长工作日的效果。两种剩余价值在生产中的历史联系还要读本章后文。

## 同一工作日内缩短必要劳动

[第十章，MEW 23，第 331–334 页，参第一章第 53–54 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> dieselbe Masse Lebensmittel, die früher in 10, jetzt in 9 Stunden produziert wird

原来生产同量生活资料需十小时，若改为九小时，在工作日终点不动时就可多出一小时剩余劳动。把其中一种资料单列，还能考察这项节省怎样传到劳动力价值。

### MRX-028

推论　[`relative_route`](../../chapters/Marx.lean#L356) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-028)

总工时和小时新价值各不变，剩余价值增加当且仅当必要劳动时间缩短。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ (surplus a < surplus b ↔ b.n < a.n)
~~~

**范围**　这一换算只用一天两段相加，尚须说明生活资料的生产为何省时。

### MRX-029

推论　[`basket_channel`](../../chapters/Marx.lean#L363) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-029)

设工作日长度和每小时新增价值不变。两次的必要劳动时间都由生产一单位某种生活资料的工时，加上其余生活资料不变的工时构成。若这种资料的原产量为正，相同时间内产量翻倍，新单位工时仍为正，则剩余价值增加，按劳动力价值支付的工资下降。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ∀ (q u v rest : ℕ), (0 < q) ⟶ (q * u = (q * 2) * v) ⟶ (0 < v) ⟶ (a.n = rest + u) ⟶ (b.n = rest + v) ⟶ surplus a < surplus b ∧ wage b < wage a
~~~

**范围**　把织布例的整倍数用于其中一项，并让这项节约全部进入必要时间。原文从十到九说的是整份生活资料。

## 十二小时的劳动显得全有报酬

[第十七章，MEW 23，第 561–562 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_557.htm>)

> Gesamtarbeitstags von 12 Stunden, welcher 6 unbezahlte Stunden enthält

六小时的劳动以三先令表现，这三先令却以整个十二小时工作日的价格出现。先将日工资和一整天形成的新价值分别算出，可以看见工资形式所掩盖的差额。

### MRX-030

推论　[`wage_appearance`](../../chapters/Marx.lean#L377) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-030)

在按价值支付劳动力的条件下，工资少于一天全部新价值，当且仅当产品价值超过计入的预付额。

~~~text
∀ (d : Day), (wage d < d.r * hours d ↔ Increment (advance d) (product d))
~~~

**范围**　两边同加耗去的生产资料价值即可互换。把劳动力的价格看作劳动的价格，是原文还要说明的表现过程。

## 从日工资折出小时工资

[第十八章，MEW 23，第 565–566 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>)

> Der so gefundene Preis der Arbeitsstunde dient als Einheitsmaß

三先令除以十二小时，每小时三便士。由日工资折出的价格可用来比较工作日不同的支付情况，先要查清所付总额和所用工时各怎样变。

### MRX-031

推论　[`time_wage`](../../chapters/Marx.lean#L384) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-031)

必要工时和每小时新增价值都不变，工作日延长时，日工资不变，每小时分得的工资下降，剩余价值增加。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (a.n = b.n) ⟶ (hours a < hours b) ⟶ wage a = wage b ∧ wage b * hours a < wage a * hours b ∧ surplus a < surplus b
~~~

**范围**　日工资等于必要劳动形成的价值，小时工资则除以全日工时。后一个商随总时数改变。

## 剩余价值在收入和积累之间的分配

[第二十二章第 3 节，MEW 23，第 617–618 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_605.htm>)

> ein andrer Teil als Kapital angewandt oder akkumuliert

在剩余价值总量已定时，资本家拿去消费的部分和再投为资本的部分此消彼长。把本期产品价值全部计入下期预付和本期消费两项，便可追踪预付额的变动。

### MRX-032

推论　[`division_of_surplus`](../../chapters/Marx.lean#L397) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-032)

若下期预付额与本期消费之和等于本期产品价值，则下期预付额等于本期预付额，当且仅当消费恰好用尽剩余价值。下期预付额增加，当且仅当消费少于剩余价值。

~~~text
∀ (d : Day) (spent next : ℕ), (Reinvest d spent next) ⟶ ((advance d = next ↔ spent = surplus d) ∧ (Increment (advance d) next ↔ spent < surplus d))
~~~

**范围**　结算式还容许动用原资本消费。所需生产资料能否如数补足，须查产品的实物构成。

## 每年消费二百镑

[第二十一章，MEW 23，第 592–595 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_589.htm>)

> Summe des verzehrten Mehrwerts

预付一千镑，每年形成二百镑剩余价值并全部消费。五年后，消费累计已抵原预付额，继续投入生产的资本却保持原来规模。重复的过程改变了考察现有资本从何而来的方式。

### MRX-033

推论　[`simple_reproduction`](../../chapters/Marx.lean#L405) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-033)

设初始存量等于预付额，每逢存量等于这笔预付额，就从产品价值中消费掉全部剩余价值，把余款转为下一期存量。若剩余劳动时间为正，则每一期存量都等于初始预付额，且总有一期累计消费达到或超过这笔预付额。

~~~text
∀ (d : Day) (k : ℕ ⟶ ℕ), (k 0 = advance d) ⟶ (∀ t, k t = advance d ⟶ Reinvest d (surplus d) (k (t+1))) ⟶ (0 < d.s) ⟶ (∀ t, k t = advance d) ∧ ∃ t, advance d ≤ t * surplus d
~~~

**范围**　一般证明只求存在某期，整除时可如原例恰好相等。价值尺度的重复计算没有逐件追踪实物。

## 把新增资本再投入纺纱

[第二十二章第 1 节，MEW 23，第 605–607 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_605.htm>)

> ein Fünftel im Ankauf neuer Spinnarbeiter

原例把新增资本的五分之四用来购进棉花等，五分之一用来增雇纺纱工。若剩余价值悉数资本化，可以先按价值量查明下期投入是否扩大。

### MRX-034

推论　[`expanded_reproduction`](../../chapters/Marx.lean#L417) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-034)

若本期产品的全部价值都转为下期预付，则下期预付增加，当且仅当本期工作日长于必要劳动时间。

~~~text
∀ (d : Day) (next : ℕ), (Reinvest d 0 next) ⟶ (Increment (advance d) next ↔ d.n < hours d)
~~~

**范围**　全额再投入预设产品价值已经实现。四比一的实物购买安排、追加工人和他们所需的生活资料尚须具备。

## 资本增加和可变部分所占比例

[第二十三章第 1–2 节，MEW 23，第 640–641、652 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>)

> die Zusammensetzung des Kapitals unverändert bleibt

先保持资本构成不变，考察积累怎样牵动用于购买劳动力的那一部分。到第二节，马克思把资本总额增至三倍，重新计算可变部分的比重和绝对量。

### MRX-035

推论　[`unchanged_composition`](../../chapters/Marx.lean#L425) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-035)

若起初的可变资本为正，总资本增加，且后期可变资本乘原总资本等于原可变资本乘后期总资本，即可变资本在总资本中的占比不变，那么可变资本的金额就增加。

~~~text
∀ (k l v w : ℕ), (0 < v) ⟶ (Increment k l) ⟶ (w * k = v * l) ⟶ v < w
~~~

**范围**　用两期金额交叉相乘记录比例。由金额推雇用人数还需每份劳动力的购买价格。

### MRX-036

例证　[`changing_composition`](../../chapters/Marx.lean#L431) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-036)

总资本由六千镑增为一万八千镑，可变部分从一半降到五分之一，金额却从三千增至三千六百镑。

~~~text
∃ k l v w : ℕ, k = 6000 ∧ l = 18000 ∧ 2 * v = k ∧ 5 * w = l ∧ Increment k l ∧ v < w ∧ w * k < v * l
~~~

**范围**　可变资本只增加五分之一。原文借此说明，在购买劳动力的条件给定时，同一劳动需求增幅可以要求更大的资本增长。

## 货币所有者在市场上遇见的工人

[第四章第 3 节，MEW 23，第 182–184 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_161.htm>)

> frei in dem Doppelsinn

工人能以自由人的身份处置自己的劳动力，同时缺少独立运用它所需的生产条件。两重规定须在出卖劳动力的工人身上相合。

### MRX-037

推论　[`double_freedom`](../../chapters/Marx.lean#L441) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-037)

若资本购买劳动力须有卖者，每个卖者都能处置劳动力又不能独立取得生产条件，购买就要求有一位兼具两项规定的卖者。若凡能处置劳动力者都有那些条件，便无这种购买。

~~~text
∀ (P : 𝒰) (L A seller : P ⟶ Prop) (C : Prop), (C ⟶ ∃ x, seller x) ⟶ (∀ x, seller x ⟶ L x) ⟶ (∀ x, seller x ⟶ ¬ A x) ⟶ (C ⟶ ∃ x, seller x ∧ L x ∧ ¬ A x) ∧ ((∀ x, L x ⟶ A x) ⟶ ¬ C)
~~~

**范围**　这里把卖者限在原段考察的雇佣关系内。劳动力只在一定期间内出让的规定未进入这两个谓词。

## 生产过程把分离再生产出来

[第二十一章，MEW 23，第 595–596、603 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_589.htm>)

> die Scheidung zwischen Arbeitskraft und Arbeitsbedingungen

工人消费生活资料使劳动力得以恢复，产品却归资本所有。再从下期看，劳动力和劳动条件的分离又成了继续生产的前提。

### MRX-038

推论　[`reproduced_separation`](../../chapters/Marx.lean#L455) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-038)

若起初有人可以处置自己的劳动力，却不能独立取得生产条件，且每逢有人处于这种地位，下一期就仍有人处于这种地位，那么每一期都至少有一人处于这种地位。

~~~text
∀ (P : 𝒰) (L A : ℕ ⟶ P ⟶ Prop), (Available (L 0) (A 0)) ⟶ (∀ t x, L t x ⟶ ¬ A t x ⟶ ∃ y, L (t+1) y ∧ ¬ A (t+1) y) ⟶ ∀ (t : ℕ), Available (L t) (A t)
~~~

**范围**　从本期到下期的再生产条件由前提给出。归纳只延续这一阶级位置，担任者可以更换。

## 原始积累中的历史分离

[第二十四章第 1 节，MEW 23，第 741–743 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_741.htm>)

> der historische Scheidungsprozeß von Produzent und Produktionsmittel

通常再生产以劳动者与生产资料的分离为前提，讲原始积累时则要说明这种分离怎样发生。选定起初皆可独立取得生产条件的比较情形，可以追踪已经发生过的变化。

### MRX-039

推论　[`prior_expropriation`](../../chapters/Marx.lean#L465) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-039)

设每次购买劳动力都要求有人能处置自己的劳动力，却不能独立取得生产条件，且每逢有人处于这种地位，下一期就仍有人处于这种地位。若起初人人都能独立取得生产条件，而某期已有购买，则起初没有这种购买，有人起初能独立取得生产条件，到该期却不能。从该期起，每期都有能处置劳动力而不能独立取得生产条件的人。

~~~text
∀ (P : 𝒰) (L A : ℕ ⟶ P ⟶ Prop) (C : ℕ ⟶ Prop), (∀ t, C t ⟶ Available (L t) (A t)) ⟶ (∀ x, A 0 x) ⟶ (∀ t x, L t x ⟶ ¬ A t x ⟶ ∃ y, L (t+1) y ∧ ¬ A (t+1) y) ⟶ ∀ (k : ℕ), (C k) ⟶ ¬ C 0 ∧ (∃ x, A 0 x ∧ ¬ A k x) ∧ (∀ n, Available (L (k+n)) (A (k+n)))
~~~

**范围**　前后共用固定人群，全体起初有条件是设定。要确定剥夺的年代和手段须另看历史叙述。

## 皮尔把货物和工人带到天鹅河

[第二十五章，MEW 23，第 793–794 页，扫描第 795–796 页](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band23.pdf#page=795>)

> blieb Herr Peel, ohne einen Diener

马克思转引威克菲尔德。皮尔运去五万英镑的生活资料和生产资料，还带去三千人，到达后竟无人替他铺床打水。保持货物和人员不动，单改能否独立取得生产条件，可以检查其中的雇佣依赖。

### MRX-040

例证　[`peel`](../../chapters/Marx.lean#L485) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-040)

设运走的货物数量为正，出发地有人能处置自己的劳动力却不能独立取得生产条件。若在殖民地凡能处置劳动力的都能独立取得生产条件，就至少有一位能处置劳动力的人在出发地不能、在殖民地却能独立取得生产条件。货物和这种雇佣依赖在出发地同时具备，在殖民地却不同时具备。

~~~text
∀ (P : 𝒰) (stock : ℕ) (L origin colony : P ⟶ Prop), 0 < stock ⟶ Available L origin ⟶ (∀ x, L x ⟶ colony x) ⟶ ∃ x, L x ∧ ¬ origin x ∧ colony x ∧ stockAndDependence stock L origin ∧ ¬ stockAndDependence stock L colony
~~~

**范围**　目的地的普遍可得性是用来检验依赖的加强假定。皮尔雇不到人的记述本身没有逐一交代三千人的去向。

## 新生产关系所需的物质条件

[《〈政治经济学批判〉序言》（1859），MEW 13，第 9 页](<https://e-und-p.org/mlwerke.de/me/me13/me13_007.htm>)

> die materiellen Existenzbedingungen derselben im Schoß der alten Gesellschaft

新的较高的生产关系要在自己的物质生存条件从旧社会内部成熟以后才会取代旧关系。把每个条件的成熟时间分列，可以检验「在此以前决不」约束了哪些时点。

### MRX-041

推论　[`material_bound`](../../chapters/Marx.lean#L499) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-041)

若发生替代意味着所有条件届时都已成熟，则在任一条件的成熟期以前，都不发生这一替代。

~~~text
∀ (I : 𝒰) (date : I ⟶ ℕ) (change : ℕ ⟶ Prop), (∀ t, change t ⟶ Ready date t) ⟶ ∀ (i : I) (t : ℕ), (t < date i) ⟶ ¬ change t
~~~

**范围**　以成熟时点标记此后可用，允许同一期成熟并发生替代。条件本身的孕育过程留给历史研究。

### MRX-042

反例　[`no_deadline`](../../chapters/Marx.lean#L504) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-042)

任给一个有限期限，都能举出一个只需一项物质条件的例子。该条件在起点已经成熟，替代只有在条件成熟时才会发生，也确实发生了，但从起点直到给定期限届满都没有发生。

~~~text
∀ (lag : ℕ), ∃ date : Unit ⟶ ℕ, ∃ change : ℕ ⟶ Prop, Ready date 0 ∧ (∀ t, change t ⟶ Ready date t) ∧ (∃ t, change t) ∧ (∀ t, t ≤ lag ⟶ ¬ change t)
~~~

**范围**　把替代放在期限的下一期即可。即使另许终会发生，这条必要条件仍没规定最晚日期。

## 十二件变成二十四件

[《资本论》第一卷第十章，MEW 23，第 335–336 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Der Wert der in jedem Stück vernutzten Produktionsmittel

十二小时原出十二件，每件转入生产资料价值六便士，另加六便士新价值。先按通常劳动折算同样工时产出的二十四件，逐件分摊时只有新加部分减半。

### MRX-043

推论　[`doubled_output`](../../chapters/Marx.lean#L514) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-043)

若产量从一个正数起翻倍，整批新增价值不变，翻倍后每件新增价值仍为正，每件转入的旧价值也不变且为正，那么原来每件新增价值等于现在的两倍。现在每件总价值低于原先，却严格高于原先的一半。

~~~text
∀ (q c u v : ℕ), (0 < q) ⟶ (0 < c) ⟶ (q * u = (q * 2) * v) ⟶ (0 < v) ⟶ u = 2 * v ∧ c + v < c + u ∧ c + u < 2 * (c + v)
~~~

**范围**　每件仍转入六便士，故十二便士降至九便士。若投入品也变便宜，须重算这个下界。

## 每件多得的一便士

[第十章，MEW 23，第 335–337 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> Extramehrwert von 1 d.

个别价值已降到九便士，社会价值仍为十二便士。以十便士售出全批时，每件多得一便士。先按通常小时尺度求整批个别价值，再从实际销售额看多出的部分如何分配。

### MRX-044

推论　[`extra_margin`](../../chapters/Marx.lean#L523) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-044)

设采用新方法者和通常生产者的总工时、日工资分别相同。采用新方法者售出 q 件产品，q 为正，每件的个别价值为 i，售价为 p。假定 q × i 等于耗用的生产资料价值加上总工时与通常每小时新增价值的乘积，q × p 等于采用新方法者的整批产品价值。任取非负整数差额 e，采用新方法者的剩余价值等于通常的剩余价值加 q × e，当且仅当 p = i + e。

~~~text
∀ (a x : Day) (q i p : ℕ), (0 < q) ⟶ (hours x = hours a) ⟶ (q * i = x.c + a.r * hours x) ⟶ (q * p = product x) ⟶ (wage x = wage a) ⟶ ∀ (e : ℕ), (surplus x = surplus a + q * e ↔ p = i + e)
~~~

**范围**　给定差额可为零，金额取整单位。要像原例那样低于社会价值，还须给出相应的上界。

### MRX-045

推论　[`exceptional_labour`](../../chapters/Marx.lean#L542) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-045)

若采用新方法者与通常生产者的工作日一样长，日工资相同，前者的剩余价值较大，那么前者每小时新增价值的货币表现较高，补回同一笔工资所需的时间也较短。

~~~text
∀ (a x : Day), (hours x = hours a) ⟶ (wage x = wage a) ⟶ (surplus a < surplus x) ⟶ a.r < x.r ∧ x.n < a.n
~~~

**范围**　证明从已经实现的优势回推。新技术怎样在竞争中暂时使个别劳动按倍加的劳动算，仍要看销售条件。

### MRX-046

例证　[`ten_pence`](../../chapters/Marx.lean#L558) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-046)

以便士和半小时计。通常一日为 24 段，每段新加 3 便士，日工资 60 便士。设采用新方法后工时、工资不变，每件转入 6 便士，原来 12 件各新加的 6 便士均摊到 24 件上，全批产品价值等于 24 件按每件 10 便士算出的销售额。售价就严格高于个别价值 9 便士，低于社会价值 12 便士。剩余价值比通常多 24 便士，每半小时的折算额提高，必要劳动缩短到 15 段，剩余劳动占 9 段。

~~~text
∀ (a x : Day) (v : ℕ), (24 * v = 12 * 6) ⟶ (a.r = 3) ⟶ (hours a = 24) ⟶ (wage a = 60) ⟶ (hours x = hours a) ⟶ (wage x = wage a) ⟶ (x.c = 24 * 6) ⟶ (24 * 10 = product x) ⟶ 6 + v < 10 ∧ 10 < 6 + 6 ∧ surplus x = surplus a + 24 ∧ a.r < x.r ∧ x.n < a.n ∧ x.n = 15 ∧ x.s = 9
~~~

**范围**　二十四件全部售出的 240 便士扣掉生产资料的 144，余 96，每半小时合 4。七个半小时与四个半小时正是原文的五比三。

## 新方法的普及、生活资料的价值与剩余价值率

[第十章，MEW 23，第 334–335、337–338 页](<https://e-und-p.org/mlwerke.de/me/me23/me23_331.htm>)

> der Wert eines Stiefels nicht nur durch die Schusterarbeit

皮靴的价值还包含皮革、沥青、金属丝等投入。新方法普及后，个别生产者的特殊优势消散。转看一般剩余价值率，得查变便宜的产品是否直接或间接进入再生产劳动力所需的生活资料。

### MRX-047

推论　[`general_rate`](../../chapters/Marx.lean#L582) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-047)

两次都按社会平均劳动折算且小时新价值、工作日长短相同。剩余价值率提高当且仅当按价值支付的工资降低，剩余价值量增大也恰在同一条件下。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ((surplus a * wage b < surplus b * wage a ↔ wage b < wage a) ∧ (surplus a < surplus b ↔ wage b < wage a))
~~~

**范围**　每日新增价值总额固定，工资和剩余价值的分配随之联动。技术的普及已体现在两次所用的平均尺度里。

### MRX-048

推论　[`basket_weight`](../../chapters/Marx.lean#L605) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-048)

若工作日长度和每小时新增价值不变，工资都按生活资料的费用计算，其中一种商品的单位价值降低，而它的用量和其余费用均不变，那么剩余价值率上升当且仅当这种商品的用量为正，必要劳动时间缩短也当且仅当它的用量为正。

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (hours a = hours b) ⟶ ∀ (k u v : ℕ), (Basket a b k u v) ⟶ (v < u) ⟶ ((surplus a * wage b < surplus b * wage a ↔ 0 < k) ∧ (b.n < a.n ↔ 0 < k))
~~~

**范围**　用量合计直接消费和生产资料的间接用量。生活资料的品种替换或别的费用变化会改变结果。

### MRX-049

例证　[`same_innovation`](../../chapters/Marx.lean#L624) · [分章原文与回译](../../../catalog/texts/Marx.md#mrx-049)

可以有四个工作日，各为 24 个半小时。旧法与率先改进者的日工资同为 60 便士。后者 24 件产品每件售 10 便士，剩余价值比前者多 24 便士。普及后的两个例子都恢复到原来每半小时的折算额，24 件产品每件值 9 便士。这种商品的单位价值从 12 便士降至 9 便士，其余生活资料的费用不变。一例所需用量为零，工资和剩余价值都与旧法相同，另一例需要一件，剩余价值率比旧法提高。

~~~text
∃ a x b d : Day, hours a = 24 ∧ hours x = hours a ∧ wage a = 60 ∧ wage x = wage a ∧ product x = 24 * 10 ∧ surplus x = surplus a + 24 ∧ hours b = hours a ∧ hours d = hours a ∧ b.r = a.r ∧ d.r = a.r ∧ product b = 24 * 9 ∧ product d = 24 * 9 ∧ Basket a b 0 12 9 ∧ Basket a d 1 12 9 ∧ surplus b = surplus a ∧ wage b = wage a ∧ surplus a * wage d < surplus d * wage a
~~~

**范围**　构造中所需一件由十二便士降至九便士，工资由六十降至五十七。两种后续结果共用同一段早期收益，差别来自生活资料的构成。
