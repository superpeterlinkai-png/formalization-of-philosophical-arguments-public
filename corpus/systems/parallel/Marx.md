# 马克思　逐项对读与反例

[回到本章](../Marx.md) · [总目](../README.md) · [定义与证明](../arguments/Marx.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 林木盗窃法辩论中的三种取木行为

### timber

[《关于林木盗窃法的辩论》，1842 年 10 月 25 日，MEW 1，111–112](<https://e-und-p.org/mlwerke.de/me/me01/me01_109.htm>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L17) · [Lean 第 16 行](../arguments/Marx.lean#L16)

> Gefälltes Holz ist schon formiertes Holz

砍下的木材已经是加工成形的木材。

议会要把捡拾落枝也归入盗窃。马克思逐一辨认三种取木行为和林木所有者的关系。青枝还长在树上，伐好的木材经过林主加工，落枝却在捡拾以前就已经由自然的力量同树分开。

~~~lean
¬ ∃ f : Bool → Prop, ∀ x, f (detached x) ↔ takesProperty x
~~~

**回译**　按马克思对三种行为所作的判断，只查拾取以前木头是否已离树，无法逐案辨出取走它是否侵害所有权。

**范围**　伐好的木材和落枝都已离树，取走前者和捡拾后者的判断却有别。这个单项比较由编者提出。三种判断从原文取入，马克思据行为的内容和形式辨别意图的论证另见正文。

## 《共产党宣言》的工人组织与《雾月十八日》的法国小农

### plots

[《路易·波拿巴的雾月十八日》第七章，MEW 8，198](<https://e-und-p.org/mlwerke.de/me/me08/me08_194.htm>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L87) · [Lean 第 27 行](../arguments/Marx.lean#L27)

> nur lokaler Zusammenhang

仅有地方范围的联系。

小农各家自己生产所消费的大部分东西，耕作很少需要同别人协作。使他们在经济处境上构成一个阶级的生产方式，也使他们彼此隔绝。家庭间只有地方联系，共同利益没有形成全国联系和政治组织，马克思就这一点说他们又不构成一个阶级。

~~~lean
∀ {X V : Type} (v : X → V) (R : X → X → Prop), (∀ x y, R x y → v x = v y) → ∀ a b, v a ≠ v b → ¬ Chain R a b ∧ ∃ f : X → Nat, (∀ i j, f i = f j) ∧ ¬ Chain R a b
~~~

**回译**　若每一条联系都只在同村各户之间，经过任意有限次传递也联系不到别村。即使另给所有家庭标上同一种利益，两个不同村的家庭仍无这样的联系链。

**范围**　本例把「地方」规定为互不重叠的村，每次联系都不能越界。利益标号可以恒取同一个数。原文从生产方式和交通条件解释政治组织的缺失，并未逐村作此规定。

## 商品的拜物教与联合起来的生产者

### shares

[《资本论》第一卷第一章第四节，MEW 23，92–93](<https://e-und-p.org/mlwerke.de/me/me23/me23_049.htm>) · [正文第 149 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L149) · [Lean 第 177 行](../arguments/Marx.lean#L177)

> eine doppelte Rolle spielen

起双重作用。

自由人联合体有计划地分配劳动时间，使各项劳动同各类需要相配合。为了同商品生产作比较，马克思又假定劳动时间也用来计量个人可领取的消费资料份额。

~~~lean
∀ x y : Nat, x ≠ y → ∃ a b c d : Nat, a+b = 2*(x+y) ∧ c+d = a+b ∧ a = 2*x ∧ b = 2*y ∧ c = d ∧ a ≠ c
~~~

**回译**　两人劳动时数不同，可列两份总额相同的分配表。一份给每个人相当于其工时两倍的单位，另一份让两人均分，两表中第一人的所得有差别。

**范围**　只取后一层个人份额。设一人工作三小时，另一人五小时，共十六份可分，按工时得六与十，均分则各得八。均分方案和总数由编者另设，式中的两个工时都记在人名下。

## 一笔交易和一串支付

### pause

[《资本论》第一卷第三章第二节 a，MEW 23，127–128](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L155) · [Lean 第 187 行](../arguments/Marx.lean#L187)

> keiner braucht unmittelbar zu kaufen

谁也不必立即买。

织工卖出麻布，买者同时把麻布买走。织工拿所得货币再去买书，却是另一笔可以推迟的交易。

~~~lean
(∀ i j, sells i j ↔ buys j i) ∧ ∃ i j, sells i j ∧ ¬∃ k, buys i k
~~~

**回译**　在同一段时间，甲卖给乙恰好是乙向甲买。仍可有一个卖出者在这段时间内没有向任何人买入。

**范围**　式中取两名当事人和一次成交。第 128 页接着讨论彼此依赖的流通环节怎样取得外在的独立性，危机的形式可能性由此出现。

### currency

[《资本论》第一卷第三章第二节 b，MEW 23，133](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L157) · [Lean 第 195 行](../arguments/Marx.lean#L195)

> eine Geldmasse von 8 Pfd.St.

八镑货币。

一夸特小麦、二十肘麻布、一本《圣经》和四加仑谷物烧酒各售两镑。四笔买卖可以在四处同时成交，也可以用同一笔钱接连完成。

~~~lean
∀ m : Nat, (4*2 ≤ m ↔ 8 ≤ m) ∧ (4*2 ≤ 4*m ↔ 2 ≤ m) ∧ (2 ≤ m ∧ m < 8 → 4*2 ≤ 4*m ∧ ¬4*2 ≤ m)
~~~

**回译**　同时付款须有八镑。让同一笔现金周转四次，备足两镑就能支付八镑。现金已有两镑却不到八镑时，只够后一种用法。

**范围**　每笔价钱相等，前一笔的收款人能把刚到手的钱全额付给下一位。各笔付款能否如此相接，要看交易的先后和当事人。

### clear

[《资本论》第一卷第三章第三节 b，MEW 23，151–152](<https://e-und-p.org/mlwerke.de/me/me23/me23_109.htm>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L159) · [Lean 第 201 行](../arguments/Marx.lean#L201)

> Die Schuldforderungen von A an B

甲对乙的债权。

甲对乙、乙对丙、丙对甲各有一笔债权。抵销时只需在账上用货币计量，到期要付的余额却须拿出现成的支付手段。

~~~lean
∀ i j l k : Nat, k ≤ i → k ≤ j → k ≤ l → (i-k)+l = i+(l-k) ∧ (j-k)+i = j+(i-k) ∧ (l-k)+j = l+(j-k) ∧ (i-k + (j-k) + (l-k) = 0 ↔ i = k ∧ j = k ∧ l = k)
~~~

**回译**　三笔各减同一数且不超任一债额，三方各自应收与应付之差都保持。剩余总额为零当且仅当原来三笔全等于所减数。

**范围**　把净额相等写成交叉相加。各项债权须能用同一单位计量，并且到了可相互结算的时候。

## 劳动过程、价值增殖和「最后一小时」

### yarn

[《资本论》第一卷第五章第二节，MEW 23，205、208–209](<https://e-und-p.org/mlwerke.de/me/me23/me23_192.htm>) · [正文第 183 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L183) · [Lean 第 209 行](../arguments/Marx.lean#L209)

> zwei verschiedne Größen

两个不同的量。

六小时纺出十磅纱，纱值十五先令，棉花和纱锭损耗合十二先令。再纺六小时，材料和损耗要加倍，一天劳动力的价钱却已经付过了。

~~~lean
∀ n : Int, 15*n-(12*n+3) = 3*(n-1) ∧ (15*n > 12*n+3 ↔ 1 < n) ∧ 15*1 = 12*1+3 ∧ 15*2 = 12*2+3+3
~~~

**回译**　每批十五先令，扣去每批的十二和整日只付一次的三，余额等于批数减一再乘三。超过一批才有正余额。一批恰好补回预付，两批多出三先令。

**范围**　式子用整数，允许算出负差。马克思实际比较的是一批和两批，分别用六小时和十二小时。

### remaining

[《资本论》第一卷第七章第二节，MEW 23，235–236，印刷页 236 首段](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band23.pdf#page=238>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L191) · [Lean 第 216 行](../arguments/Marx.lean#L216)

> Umgekehrt stellen die übrigbleibenden

反过来，剩下的部分表示……

二十磅纱值三十先令。马克思把全日新添的六先令集中表现在其中一部分纱上。

~~~lean
∀ w : Nat, (30*w = 6*20 ↔ w = 4) ∧ (10*w = 2*20 ↔ w = 4) ∧ 10*16 = 8*20 ∧ 10*4 ≠ 8*20
~~~

**回译**　照全批单价算，四磅恰好代表六先令，占全批十分之二。十六磅才是十分之八。

**范围**　印页首行分子为二，德文网页此处作八。每磅纱都消耗棉花，分开摆放只是为了把各份价值表现出来。

### senior

[《资本论》第一卷第七章第三节，MEW 23，240–241](<https://e-und-p.org/mlwerke.de/me/me23/me23_226.htm>) · [正文第 195 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L195) · [Lean 第 221 行](../arguments/Marx.lean#L221)

> die überschüssigen

超出的那部分。

西尼尔把最后一小时产出的纱值全算成纯利。马克思沿用原工作日十一小时半、必要劳动占一半的条件，分开纱里原有的价值和这一小时新加的价值。

~~~lean
∀ d : Nat, 23 ≤ d → (d-23 = 0 ↔ d = 23) ∧ 46-23 = 23 ∧ (52-23)*100 = 126*23 + 2 ∧ (42-23)*100 = 82*23 + 14 ∧ 52-23 < 2*(46-23) ∧ 0 < 42-23
~~~

**回译**　每格十五分钟，必要劳动固定二十三格。原工作日的剩余劳动为二十三格。延至五十二格，剩余劳动二十九格，剩余价值率为百分之一百二十六又二十三分之二。缩为四十二格，仍有十九格，率为百分之八十二又二十三分之十四。工作日只够二十三格时剩余劳动归零。

**范围**　比较的工作日都不短于必要劳动时间。延长以后剩余劳动没有加倍，缩短一小时以后也还有剩余劳动。单厂净收入另受实际费用和销售条件影响。

## 协作、工场手工业和机器

### machine

[《资本论》第一卷第十三章第二节，MEW 23，413–414](<https://e-und-p.org/mlwerke.de/me/me23/me23_391.htm>) · [正文第 232 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L232) · [Lean 第 41 行](../arguments/Marx.lean#L41)

> Für das Kapital jedoch drückt sich diese Grenze enger aus

对资本来说，这个限度收得更窄。

用机器节省多少劳动，要比较造机器所费的劳动和它所替代的劳动。厂主实际省下的开支却只包括被替代工人的工资。例中的三千镑代表制造机器的全部劳动，恰等于一百五十名工人一年所得的工资。

~~~lean
∀ p u k : Nat, (k < p + u ∧ ¬ k < p ↔ p ≤ k ∧ k < p + u) ∧ ((∃ b, b < p + u ∧ ¬ b < p) ↔ 0 < u) ∧ (0 < u → p < p + u ∧ ¬ p < p)
~~~

**回译**　用同一尺度记有酬劳动、无酬劳动和机器耗费。机器耗费至少等于有酬部分，又低于两部分之和时，用机器能省劳动，却省不了工资这笔开支。只要有无酬部分，就有这样的机价，等于工资的机价即为一例。反过来，有这样的机价就必有无酬部分。

**范围**　按相同产出和可比的使用期间折算，工资按劳动力价值计。机器每期有多少价值进入产品，还取决于磨损。

## 家庭劳动、土地和生产劳动

### family

[《资本论》第一卷第十三章第三节 a，MEW 23，417](<https://e-und-p.org/mlwerke.de/me/me23/me23_391.htm>) · [正文第 240 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L240) · [Lean 第 241 行](../arguments/Marx.lean#L241)

> kostet vielleicht mehr

也许花得更多。

原先维持一家生活的费用计入一家之主的劳动力价值。机器把全家带到市场上，买四份劳动力的总支出也许更高，厂主却能支配四个工作日。

~~~lean
∀ w : Nat, 0 < w → ∃ v, w < v ∧ v < 4*w
~~~

**回译**　原工资取正数。存在一种全家的合计工资，比原来多，又不到原来的四倍。按每人各做一天算，平均每个工作日的工资就低于原来的日额。

**范围**　原文用了「也许」。证明另取总数等于旧工资两倍为例，平均每个工作日是原来的一半。各人的工时、工资和剩余劳动量还要分开考察。

## 工资形式、工作时间和劳动强度

### hourly

[《资本论》第一卷第十八章，MEW 23，566](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>) · [正文第 266 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L266) · [Lean 第 227 行](../arguments/Marx.lean#L227)

> Preis der Arbeitsstunde

一小时劳动的价格。

日工资三先令，先按十小时折算，再把工作日延到十二小时和十五小时。

~~~lean
∀ r s t : Nat, (10*r = 5*36 ∧ 12*s = 5*36 ∧ 15*t = 5*36 ↔ r = 18 ∧ s = 15 ∧ t = 12) ∧ 12 < 15 ∧ 15 < 18
~~~

**回译**　以五分之一便士为时价单位，时价取自然数。十、十二、十五小时的三个工作日各得三十六便士，当且仅当三种时价依次为十八、十五、十二个单位。后三个数逐次严格下降。

**范围**　这里沿用工资形式中的「劳动价格」，让日额不变，比较每小时能领多少钱。

### partDay

[《资本论》第一卷第十八章，MEW 23，567](<https://e-und-p.org/mlwerke.de/me/me23/me23_565.htm>) · [正文第 266 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L266) · [Lean 第 232 行](../arguments/Marx.lean#L232)

> nur 6 oder 8 Stunden

仅有六小时或八小时。

按通常十二小时的工作日和三先令的日额，算得每小时三便士。雇主照此付钱，却只用工六小时或八小时。

~~~lean
∀ t : Nat, (3*t < 36 ↔ t < 12) ∧ 3*6 = 18 ∧ 3*8 = 24 ∧ 3*6 ≠ 24
~~~

**回译**　日收入低于三十六便士恰在工时不足十二时。六小时得十八便士，八小时得二十四便士。六小时所得达不到二十四便士。

**范围**　印页先列六或八小时，随后写二或一先令半。把约定的时价乘回去，六小时配一先令半，八小时配两先令。同页注 34 分开这种雇用不足和法律普遍缩短工作日。

### piece

[《资本论》第一卷第十九章，MEW 23，575、581](<https://e-und-p.org/mlwerke.de/me/me23/me23_574.htm>) · [正文第 270 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L270) · [Lean 第 236 行](../arguments/Marx.lean#L236)

> 48 Stück statt 24

四十八件替代二十四件。

计件工资从计时工资折出。工时、日工资不变，产量翻倍，摊到每件的工钱就减半。

~~~lean
∀ k : Nat, (24*6 = 48*k ↔ k = 3) ∧ 24*6 = 4*36 ∧ 48*6 = 4*72
~~~

**回译**　以四分之一便士计，原每件六单位。新价恰为三单位时，四十八件才同二十四件付得一样多，共三十六便士。若旧单价照付，则共七十二便士。

**范围**　末一项是编者另按旧单价试算，显示上述日额不变须怎样改定单价。

### house

[《雇佣劳动与资本》，MEW 6，411](<https://e-und-p.org/mlwerke.de/me/me06/me06_397.htm>) · [正文第 274 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L274) · [Lean 第 160 行](../arguments/Marx.lean#L160)

> der benachbarte Palast

邻近的宫殿。

周围房屋都小，一所小屋也能满足社会对住宅的要求。旁边立起宫殿，哪怕小屋也在长高，只要宫殿长得一样快或更快，马克思说，住户也会愈感局促。

~~~lean
∀ s p : Nat, 0 < s → s < p → s < 2*s ∧ 2*s*p < s*(3*p) ∧ 2*s*p = s*(2*p)
~~~

**回译**　令小屋和宫殿高度分别为正数且后者较大。小屋加倍确实增高。若宫殿增至三倍，小屋同宫殿的高度比下降。若同增至两倍，比值不变。

**范围**　高度和倍数是编者为比较相对大小而设。马克思着眼于共同生活改变了人对住宅的要求，连高度比不变的情形也容得下不满的加深。

### eight

[1865 年《工资、价格和利润》第一节，答韦斯顿](<https://www.marxists.org/archive/marx/works/1865/value-price-profit/ch01.htm#c1>) · [正文第 276 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L276) · [Lean 第 168 行](../arguments/Marx.lean#L168)

> the total amount remain eight

总数仍维持在八。

马克思先反对韦斯顿把国民生产总量说成定数，再姑且承认总量固定，试把分给工资的份额换一换。

~~~lean
2 + 6 = 8 ∧ 6 + 2 = 8 ∧ ¬∀ a b c d : Nat, a+b = 8 → c+d = 8 → a = c
~~~

**回译**　二加六与六加二都得八。两组分配的总数同为八，分给工资的第一项却可以不同。

**范围**　两项都按工资、利润的次序列出。这一步是对韦斯顿的让步，说明即使按他的总数，也还有争取提高工资的余地。

## 剩余价值转化为资本

### combine

[《资本论》第一卷第二十三章第二节，MEW 23，654–655](<https://e-und-p.org/mlwerke.de/me/me23/me23_640.htm>) · [正文第 296 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L296) · [Lean 第 246 行](../arguments/Marx.lean#L246)

> bereits gebildeter Kapitale

已经形成的诸资本。

已经存在的资本从许多人手中集中到少数人手中。即使社会总资本暂时不变，个别资本也可以因此迅速增大。

~~~lean
∀ x y : Nat, 0 < x → 0 < y → ∃ z, x < z ∧ y < z ∧ z = x + y
~~~

**回译**　任取两个正的自然数原额，均可合成一额，既比任一原额大，又恰等于原来两额之和。

**范围**　这里仅合并两笔，保留原有总额。马克思还以修筑铁路说明这种集中能缩短积累所需的等待时间。

### seventh

[《资本论》第一卷第二十三章第三节，MEW 23，658 首段](<https://marx-wirklich-studieren.net/wp-content/uploads/2012/11/mew_band23.pdf#page=660>) · [正文第 298 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L298) · [Lean 第 250 行](../arguments/Marx.lean#L250)

> in Arbeitskraft

投入劳动力。

原文列出不变资本和可变资本的几种比例。取一比一和七比一这两端，比较可变部分占总额的份额和它的绝对数。

~~~lean
∀ v w : Nat, 0 < v → 0 < w → (v < w ↔ 4*(v+v) < 7*w+w) ∧ 8*w = 7*w+w ∧ 5*w ≠ 7*w+w ∧ (∃ t : Nat, 0 < t ∧ v+v < 7*t+t ∧ ¬v < t)
~~~

**回译**　两期可变资本 v、w 都取正的自然数，旧总额 v+v，新总额 7w+w。w 大于 v 当且仅当新总额大于旧总额的四倍。新总额等于 8w，异于 5w。任给这样的 v，还能另取正整数 t，使 7t+t 超过旧总额而 t 不大于 v。

**范围**　印页末项的可变资本占八分之一，网页一处误作五分之一。把可变资本的金额换成雇工人数时，还得知道劳动力的价格和使用方式。

## 资本周转和社会总产品的补偿

### transport

[《资本论》第二卷第六章第三节，MEW 24，150–151](<https://e-und-p.org/mlwerke.de/me/me24/me24_131.htm>) · [正文第 312 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L312) · [Lean 第 257 行](../arguments/Marx.lean#L257)

> der Eigentumstitel an der Sache

对该物的所有权凭证。

货物留在原地，所有权凭证却可以几次转手。马克思又以印加帝国为例，写产品怎样不经商品买卖就得到运输。

~~~lean
∀ {E : Type} (travel deal : E → Prop), (∃ x, deal x ∧ ¬travel x) → (∃ x, travel x ∧ ¬deal x) → ¬(∀ x, deal x → travel x) ∧ ¬(∀ x, travel x → deal x)
~~~

**回译**　若有成交却未移位的货物，也有移位却未成交的货物，就既不能从成交推定货物已经运送，也不能从运送推定已经成交。

**范围**　两个事例作为前提，印加一例依马克思的叙述。第 151–153 页关于运输劳动还会新加价值的论证另见正文。

### wear

[《资本论》第二卷第八章第一节，MEW 24，159](<https://e-und-p.org/mlwerke.de/me/me24/me24_158.htm>) · [正文第 316 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L316) · [Lean 第 265 行](../arguments/Marx.lean#L265)

> in gleichem Zeitraum doppelt soviel Wert

相等时间里给出两倍的价值。

两部同价机器，一部用五年，另一部用十年。机器还在厂里使用，已经转入产品的那部分价值却能随产品的售出以货币形式回流。

~~~lean
∀ p u v : Nat, 5*u = p → 10*v = p → u = 2*v ∧ ∀ n : Nat, n ≤ 5 → n*u = 2*(n*v)
~~~

**回译**　若五份和十份的年转移量各合原值，前者每年给出的量为后者两倍。前五年内取同样年数累计亦然。

**范围**　这里假定各自每年均匀转移。乘法等式本身对任意年数成立，取头五年是因为两部机器在这段时间里都还在服役。

### revolving

[《资本论》第二卷第十五章，MEW 24，260–262](<https://e-und-p.org/mlwerke.de/me/me24/me24_260.htm>) · [正文第 318 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L318) · [Lean 第 272 行](../arguments/Marx.lean#L272)

> ein zuschüssiges flüssiges Kapital

一笔追加的流动资本。

一批货要做九周，流通还须三周。厂里要接着开第二批，既可试算九百镑够用多大的规模，也可照原规模算还要预付多少。

~~~lean
∀ x y : Nat, (12*x ≤ 900 ↔ x ≤ 75) ∧ (12*100 ≤ 900+y ↔ 300 ≤ y) ∧ (9*100 = 900 ∧ 3*75 = 900-9*75)
~~~

**回译**　九百镑覆盖十二周，每周至多用七十五。每周仍用一百，至少要补三百。原规模九周用完九百，缩小后九周余钱刚好再用三周。

**范围**　只算到首笔资金回流前，假定每周支出相同，暂撇借贷、固定资本转移和剩余价值。原有厂房和设备未必容许缩小规模。

### turns

[《资本论》第二卷第十六章第一节，MEW 24，296–299](<https://e-und-p.org/mlwerke.de/me/me24/me24_296.htm>) · [正文第 320 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L320) · [Lean 第 124 行](../arguments/Marx.lean#L124)

> Anzahl der Umschläge im Jahr

一年内的周转次数。

资本 A 原预付可变资本五百，每周使用一百，每五周转回五百，并得剩余价值五百。以五十周为一年，同一笔预付可用十轮。

~~~lean
∀ s t : Nat, yearly s t = t * s ∧ yearly 500 10 = 5000 ∧ 100 * yearly 500 10 = 1000 * 500
~~~

**回译**　每轮取得同一量，做 t 轮的合计为 t 倍。每轮五百，十轮共五千，相对于五百预付额的年率为百分之一千。

**范围**　各轮按期回流，按原来的条件重新预付。每轮剩余价值同该轮用去的可变资本之比仍是一比一。

## 生产资料与消费资料的补偿

### exchange

[《资本论》第二卷第二十章第二、三节，MEW 24，396–398](<https://e-und-p.org/mlwerke.de/me/me24/me24_391.htm>) · [正文第 331 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L331) · [Lean 第 60 行](../arguments/Marx.lean#L60)

> I (v+ m) gegen II c

第一部类的可变资本与剩余价值之和，同第二部类的不变资本相交换。

第一部类在自己内部补偿不变资本，余下的生产资料供第二部类使用。第一部类工人和资本家要的消费资料则由第二部类提供。

~~~lean
∀ c v m d w n : Nat, (bothMarkets c v m d w n ↔ v + m = d) ∧ (c+v+m)+(d+w+n) = (c+d)+((v+m)+(w+n)) ∧ bothMarkets 4000 1000 1000 2000 500 500 ∧ ¬ bothMarkets 4000 1000 1000 1900 600 500
~~~

**回译**　两类产品各自供求相等，恰好要求第一部类的可变资本与剩余价值之和等于第二部类要补偿的不变资本。把两类合并，只比总数，等式总能成立。原例两类分开算也都相等，另把第二部类不变资本减一百、可变资本增一百，分项就不再相等。

**范围**　假定剩余价值全用于个人消费，按年额算两类产品。改数后生产资料余一百、消费资料缺一百，第二部类剩余价值率也已改变。实物品种、固定资本更新和支付时间另有配合条件。

### growth

[《资本论》第二卷第二十一章，图式 B，MEW 24，505–506](<https://e-und-p.org/mlwerke.de/me/me24/me24_485.htm>) · [正文第 337 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L337) · [Lean 第 133 行](../arguments/Marx.lean#L133)

> 400 in konstantes Kapital zu verwandeln

其中四百要转为不变资本。

例一的图式 B 让第一部类积累五百，其中四百追加为不变资本，一百追加为可变资本。第二部类向第一部类再买一百生产资料。下式保留五百，让两项追加额的分法可变。

~~~lean
∀ a b x : Nat, a + b = 500 → (6000 = 4000 + a + 1500 + x ∧ 3000 = 1000 + b + 500 + (1500 - x) ∧ x ≤ 1500 ↔ x = b) ∧ (a = 400 → b = 100)
~~~

**回译**　第一部类新增生产资料 a 与新增工资 b 共 500。第二部类追加生产资料 x。生产资料 6000 恰好分作 4000、a、1500 和 x，消费资料 3000 恰好分作 1000、b、500 和 1500 减 x，且 x 不超过 1500，这三项合起来恰好要求 x 等于 b。若 a 为 400，则 b 为 100。

**范围**　第一部类原有工资和资本家消费共 1,500，恰好补足第二部类原有不变资本。第 507 页下一轮，两数变成 1,650 和 1,600。第二部类要追加的生产资料因而比第一部类追加的工资多 50。式中第二部类追加的工资还同本部类其余消费放在一起。

## 预付资本、成本价格和平均利润

### capitals

[《资本论》第三卷第九章，MEW 25，166–167，两张数表及校注](<https://e-und-p.org/mlwerke.de/me/me25/me25_164.htm>) · [正文第 380 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L380) · [Lean 第 77 行](../arguments/Marx.lean#L77)

> Abweichung des Preises vom Wert

价格偏离价值的数额。

五笔预付各一百，剩余价值率都是百分之百。成本只计耗去的不变资本和工资，平均利润则按各笔预付来分。第 166 页下表第四行依本页脚注采用手稿的七十。

~~~lean
inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,70,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)
~~~

**回译**　五笔成本依次为 70、81、91、55、15，价值为 90、111、131、70、20，价格为 92、103、113、77、37。总剩余价值为 5 × 22，即 110。总价值和总价格各为 422。若把第四行的价值换回初版的 40，两项合计便不再相等。

**范围**　平均利润率取总剩余价值 110 除以总预付 500。正因为每笔预付相等，这里各笔利润都能直接写成 22。预付数不同的情形见本章第 172 页。

**编者另设的条件检验**　将初版第四项四十作为从构成数据算出的结果保留下来。

~~~lean
inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,40,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)
~~~

[反例与反证](../arguments/Marx.lean#L299)　按该行算得七十。四十所在的那份表相加只有三百九十二，不能同时保留四百二十二的合计。

### costs

[《资本论》第三卷第九章，MEW 25，174–175](<https://e-und-p.org/mlwerke.de/me/me25/me25_164.htm>) · [正文第 388 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L388) · [Lean 第 88 行](../arguments/Marx.lean#L88)

> stets ein Irrtum möglich ist

这里始终可能出错。

一家厂的产品以生产价格售出，另一家厂买来作原料，按实际付出的价钱计入成本。把原料计入成本的价钱等同于原料的价值，可能漏掉这一差额。

~~~lean
∀ o n m p : Nat, p = m → (n + p = o + m ↔ n = o) ∧ (n + p < o + m ↔ n < o)
~~~

**回译**　假定总利润等于总剩余价值，则生产价格合计等于价值合计，恰好要求按两种办法算出的成本合计相同。生产价格合计低于价值合计，也恰好要求用来算生产价格的成本合计更低。

**范围**　这个等式列出合计要相等所需的条件。成本逐笔怎样随投入品价格而变，取决于各部门之间实际买了什么、买了多少。

### offsets

[《资本论》第三卷第九章，MEW 25，166、174–175。以下改数是对表内合计条件的试验](<https://e-und-p.org/mlwerke.de/me/me25/me25_164.htm>) · [正文第 388 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L388) · [Lean 第 285 行](../arguments/Marx.lean#L285)

> Für das gesellschaftliche Gesamtkapital, wo Produktionspreis gleich Wert

就社会总资本而言，生产价格等于价值。

马克思指出生产资料按生产价格买入，仍认为就社会总资本看生产价格等于价值。这里取原表头两笔成本作一增一减，把逐笔相等和总额相等分开。

~~~lean
let revised := [71,80,91,55,15]; revised ≠ inputs.map cost ∧ total revised = total (inputs.map cost) ∧ revised.map (fun c => c + 22) = [93,102,113,77,37] ∧ total (revised.map (fun c => c + 22)) = total (inputs.map value) ∧ total ([71,81,91,55,15].map (fun c => c + 22)) = 423
~~~

**回译**　前两笔成本改为 71 和 80，五笔成本的列表改变，合计仍为 312。每笔都加 22，得到 93、102、113、77、37，合计等于原表总价值。若只把首笔加一，合计便是 423。

**范围**　两组改数由编者设定。实际的重新计价会把哪些成本推高、哪些压低，还须知道各部门彼此供应的产品和数量。

### rate

[《资本论》第三卷第十三章，MEW 25，232](<https://e-und-p.org/mlwerke.de/me/me25/me25_221.htm>) · [正文第 392 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L392) · [Lean 第 141 行](../arguments/Marx.lean#L141)

> so muß das Kapital sich verdoppeln

资本就必须加倍。

马克思让利润率减半，考察总资本须增长到多少才保得住原有利润量。

~~~lean
∀ a b r : Nat, 0 < r → (a * (2*r) = b * r ↔ b = 2*a) ∧ (a * (2*r) < b * r ↔ 2*a < b)
~~~

**回译**　后一利润率为正，原率是其二倍。两期利润相等恰须后期资本加倍。利润总量增加恰须后期资本超过原来的两倍。

**范围**　两期利润率取共同分母，式中写各自的分子。利润率减半是本例条件，利润率为什么会下降、有哪些反作用，分见第十三、十四章。

## 信用、股份公司和合作工厂

### paper

[《资本论》第三卷第二十九章，MEW 25，485](<https://e-und-p.org/mlwerke.de/me/me25/me25_481.htm>) · [正文第 404 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L404) · [Lean 第 278 行](../arguments/Marx.lean#L278)

> der kapitalisierte Ertrag

资本化的收益。

股票的年收益增加，行情随之上涨。换作年收益不变的证券，利率下降也会抬高它的资本化价格。

~~~lean
∀ k : Nat, (10*k = 200*10 ↔ k = 200) ∧ (5*k = 200*5 ↔ k = 200) ∧ (10*k = 200*5 ↔ k = 100)
~~~

**回译**　利率以半个百分点表示。年收十镑、利率百分之五与年收五镑、利率百分之二点五都给出二百镑。年收五镑按百分之五只值一百镑。

**范围**　一次只改变年收益或利率中的一项，按收益可如期取得来算。两种证券市价可以相同，所代表的年收益却不同。

## 瀑布、超额利润和地租

### waterfall

[《资本论》第三卷第三十八章，MEW 25，653–655、658–661](<https://e-und-p.org/mlwerke.de/me/me25/me25_653.htm>) · [正文第 416 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L416) · [Lean 第 150 行](../arguments/Marx.lean#L150)

> der Preis des Wasserfalls verschwände

瀑布的价格就随之消失。

少数厂能用瀑布降低成本，仍按同一市场价格出售。土地所有者控制对瀑布的使用，能把这份超额利润收为地租。租额资本化以后，瀑布就有了一个价格。

~~~lean
∀ s w r k : Nat, r = s - w → 5 * k = 100 * r → (s = 100 → w = 90 → r = 10 ∧ k = 200) ∧ (k = 0 ↔ s ≤ w) ∧ (115 - 90 = 25 ∧ (115 - 90) - (115 - 100) = 10)
~~~

**回译**　取两厂成本差的非负部分作年租，按百分之五资本化。成本一百和九十时租十，资本化为二百。蒸汽成本降到不高于水力厂，资本化额归零。假定售价一百一十五时水力厂利润二十五，比另一厂多十。

**范围**　这里沿用第 659、661 页年租十镑的例子。第 655 页按九十的成本算个别生产价格，得一百零三镑半，同一般生产价格差十一镑半。第 659 页把十镑租金计入厂主成本，算利润的基数变为一百。末句的一百一十五是技术改进前的售价。

## 《哥达纲领批判》中的劳动所得和分配

### claims

[《哥达纲领批判》第一部分，MEW 19，20–21](<https://e-und-p.org/mlwerke.de/me/me19/me19_013.htm>) · [正文第 446 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L446) · [Lean 第 95 行](../arguments/Marx.lean#L95)

> einer hat mehr Kinder als der andre

一个人的孩子比另一个人多。

劳动者交出同量劳动，扣去公共部分后凭证上记的劳动量相同，能领回同量的消费资料。马克思随后让他们的家庭负担有别，说明平等的法权只把他们当劳动者看。

~~~lean
∀ g d : Nat, d < g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

**回译**　两名劳动者交付同量劳动，各作同样的扣除，扣除额小于原额。所余同为正数 n，按二口和三口均分，交叉相乘有 3n 大于 2n，也找不到一个相同的整数份额能让两户都恰好分尽。

**范围**　原文说结婚与否、子女多少。这里另取两口和三口，假定各自在家内均分。交叉相乘比较的是二分之一与三分之一的确切大小，即使消费资料能继续细分也有差别。

**编者另设的条件检验**　容许扣除以后不剩分配额，仍断定按人口平均的两家份额严格不同。

~~~lean
∀ g d : Nat, d ≤ g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

[反例与反证](../arguments/Marx.lean#L306)　若等额扣尽，剩下的数是零，两口和三口都可恰好分尽，每口都是零。

## 俄国村社的土地共有和分户经营

### commune

[1881 年 3 月 8 日致维·伊·查苏利奇，法文复信，参见 MEW 19，242–243](<https://www.marxists.org/francais/marx/works/1881/03/km18810308.htm>) · [正文第 486 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Marx.md?plain=1#L486) · [Lean 第 105 行](../arguments/Marx.lean#L105)

> la transformation d’une forme de propriété privée en une autre forme de propriété privée

从一种私有制转变为另一种私有制。

复信先说明《资本论》法文版所说的剥夺何以限于西欧。俄国农民那里起初是土地共有。马克思另据专门研究确信村社是俄国社会新生的支点，随后才说它能起这个作用所需的条件。

~~~lean
∀ {F T : Type} (P : F → Prop) (W : F → F → Prop), (∀ x y, W x y → P x) → ∀ a, ¬ P a → ∀ (B : T → T → Prop) (D N : T → Prop) (A : Prop), (A → ∃ i j, D i ∧ B i j ∧ N j) → (∀ y, ¬ W a y) ∧ (A → ∃ j, N j ∧ ∃ i, B i j ∧ D i)
~~~

**回译**　设所述西欧转变由私有制出发，农民共有的土地起初不属私有。又设村社要能起支点作用，须先消除破坏性影响，再保障自发发展的正常条件。于是，从这种共有出发，无论终点如何，都不属这里所述的那一步转变。村社若能起此作用，就须有一个保障条件的阶段，先前已有消除破坏性影响的阶段。

**范围**　W 只记信中说的那一步历史运动，排除这一归类仍给共有转成私有等变化留下余地。B 表示先于。支点作用的两项条件依原信顺序写进前提，重排量词时保留这个次序。马克思对村社前途的判断另有研究根据。
