# 维特根斯坦　逐项对读与反例

[回到本章](../Wittgenstein.md) · [总目](../README.md) · [定义与证明](../arguments/Wittgenstein.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 评科菲与《逻辑笔记》中的命题形式

### shelf

[评科菲《逻辑科学》，1913 年 3 月 6 日，举图书馆的段落](<https://books.wittgensteinproject.org/pdf/english/Review%20of%20P.%20Coffey%2C%20%E2%80%9CThe%20Science%20of%20Logic%E2%80%9D.pdf#page=6>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L17) · [Lean 第 162 行](../arguments/Wittgenstein.lean#L162)

> books become parts

书成为其中的部分

书评在分清个物与类之后，接着分清类与复合物。书彼此处在一定空间关系中，才成为图书馆的部分。

~~~lean
∃ l r : Bool → Nat, (∀ b, l b < 2 ↔ r b < 2) ∧ l true < l false ∧ r false < r true
~~~

**回译**　用小于二的格号表示在架上。两本书可以有两种摆法，每本书在不在架上，两次答案相同。第一种摆法甲在乙前，第二种乙在甲前。

**范围**　证明把两本书放在第零格和第一格，再对调位置。式中只要求两次在架的书目相同。哪一种空间关系足以构成图书馆，书评没有在这里规定。

### poles

[《逻辑笔记》1913，Wittgenstein Project 电子本 PDF 第 6 页](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=6>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L21) · [Lean 第 171 行](../arguments/Wittgenstein.lean#L171)

> two poles

两极

懂得一句话就知道它若真与若假各是怎样的情形。笔记把这两极所给的称为 sense，把实际对应的事实称为 meaning。

~~~lean
∀ {W : Type} (p : W → Bool) (v w : W), (distinction (fun t => !(p t)) v w ↔ distinction p v w) ∧ p v ≠ !(p v)
~~~

**回译**　任给两种情形，原句在其间取得不同真值，当且仅当否定句也取得不同真值。在每一种情形下，原句和否定句的真值相反。

**范围**　二值表表示极的对调。命题和它的否定据同一事实核对，这层联系取自笔记对 meaning 的说明。

### discriminate

[《逻辑笔记》，谈 a、b 记法，PDF 第 18 页](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=18>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L21) · [Lean 第 178 行](../arguments/Wittgenstein.lean#L178)

> generate new discriminations

产生新的区分

给 n 个命题各取一极，再给每组所取的极配上一个输出极，便能利用已有的区分形成新的区分。

~~~lean
∀ {I W : Type} (P : I → W → Bool) (F : (I → Bool) → Bool) (a b : W), distinction (fun w => F (fun i => P i w)) a b → ∃ i, distinction (P i) a b
~~~

**回译**　任取两种情形，复合命题若能用真假分开两者，至少有一个自项已经能这样分开它们。

**范围**　公式从有限列放宽到任意指标族，用经典逻辑取得见证。析取可以把不同的输入排列同归到真这一边。

## 用记号的重复与区别表示同一和差异

### shared

[《逻辑哲学论》5.5302](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L87) · [Lean 第 226 行](../arguments/Wittgenstein.lean#L226)

> alle Eigenschaften gemeinsam

一切性质都共同具有

5.5302 说，即使两个对象从未有过完全相同的性质，说两者有一切相同的性质也应有意义。这里把「一切」所及的范围写出来。

~~~lean
∀ {X : Type} (a b : X), a ≠ b → (∃ T : (X → Prop) → Prop, (∃ p, T p) ∧ ∀ p, T p → (p a ↔ p b)) ∧ ¬ (∀ p : X → Prop, p a ↔ p b)
~~~

**回译**　任给两个不同对象，能选一组非空的检验条件，使两者逐项相合。若让检验遍及所有 Lean 谓词，两者便无法逐项相合。

**范围**　第一组只取对所有对象都成立的条件。后一组还包括「与 a 相等」，已经用到等号。这里检验条件能否共同满足，原文另谈一句话有没有意义。

### diagonal

[《逻辑哲学论》5.532](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L89) · [Lean 第 192 行](../arguments/Wittgenstein.lean#L192)

> statt des Russell’schen

替换罗素的写法

5.532 的新写法让不同变项占不同对象的位置。原来容许两个变项同值的存在句，须把同一个变项用两次的情形也写出来。

~~~lean
∀ {X : Type} (F : X → X → Prop), (∃ a b, F a b) ↔ twoPlaces F ∨ ∃ c, F c c
~~~

**回译**　有两个可重复取值的位置满足关系 F，等价于有不同对象填满两处而满足 F，或有同一对象填满两处而满足 F。

**范围**　Lean 用不等号说明异名异值的约定，再以经典逻辑区分取值是否相同。所得等价适用于这里的二元存在句。

### onePlace

[《逻辑哲学论》5.532，括号内的补项](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L89) · [Lean 第 203 行](../arguments/Wittgenstein.lean#L203)

> f (x, x)

同一个变项占两处

书中给原来的存在句补上同一个变项占两处的分句。只用一个对象就能看出这一项的作用。

~~~lean
(∃ a b : Unit, a = b) ∧ ¬ twoPlaces (fun a b : Unit => a = b)
~~~

**回译**　在只有一个对象的论域里，存在一对相等的取值。若要求两次取值不同，便找不到这样的对。

**范围**　示范关系取相等。单对象域里，唯一的取值对就在对角线上。

### noneOrJust

[《逻辑哲学论》5.5321，前一改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L91) · [Lean 第 207 行](../arguments/Wittgenstein.lean#L207)

> (∃x) . fx. ⊃ .fa

若有满足条件的，a 就满足条件

5.5321 先改写「凡满足 f 的都是 a」。改写后的第一项是一个条件句。

~~~lean
∀ {X : Type} (P : X → Prop) (c : X), (∀ x, P x → x = c) ↔ (((∃ x, P x) → P c) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

**回译**　凡满足 P 的都是 c，恰好等于若有对象满足 P 则 c 满足 P，同时没有两个不同的对象都满足 P。

**范围**　当 P 的外延为空，两边都真。这里按原文点号划定条件句的范围，把「没有两个」另列为合取项。

### exactlyOne

[《逻辑哲学论》5.5321，后一改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L91) · [Lean 第 217 行](../arguments/Wittgenstein.lean#L217)

> nur Ein x

只有一个 x

5.5321 后一句直接断言存在满足者，再排除有两个不同的满足者。

~~~lean
∀ {X : Type} (P : X → Prop), (∃ c, P c ∧ ∀ z, P z → z = c) ↔ ((∃ x, P x) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

**回译**　恰有一个对象满足 P，等价于至少有一项满足 P，并且找不到两项不同的对象都满足 P。

**范围**　存在项使这一句在空外延上为假。从没有两个不同的满足者回到唯一性，此处借上一条用了经典反证。

## 四维空间里的手套

### glove

[《逻辑哲学论》6.36111，1922 年德文第 178 页，扫描 PDF 第 181 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=181>) · [正文第 135 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L135) · [Lean 第 368 行](../arguments/Wittgenstein.lean#L368)

> Den rechten Handschuh

右手套

维特根斯坦让两端有不同标志的线段离开一维空间再叠合。接着说，在四维空间翻转右手套，就能把它戴到左手上。

~~~lean
(∀ p q : Point4, distance4 (turn4 p) (turn4 q) = distance4 p q) ∧ (∀ x y z : Int, turn4 (turn4 (x,y,z,0)) = (x,y,-z,0) ∧ (z ≠ 0 → (turn4 (x,y,z,0)).2.2.2 ≠ 0))
~~~

**回译**　在第三和第四坐标构成的平面中转四分之一周，保持每对整点的距离平方。原空间中的点转两回便回到原空间，第三坐标变号。若它起初非零，转完第一回就离开了原空间。

**范围**　这里演算两次转动的端点，坐标取整数。原文的手套用来说明增加一维如何容许叠合。

## 伦理判断、世界的存在与信仰

### routes

[〈伦理学讲演〉英文本，往格兰切斯特的路，电子本 PDF 第 8 页](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=8>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L171) · [Lean 第 35 行](../arguments/Wittgenstein.lean#L35)

> in the shortest time

所花时间最短

说到往格兰切斯特该走哪条路，讲演补出了「想用最短时间到达」这个条件。规定一条路合于这项目的，意思是它到得了那里，用时也不多于任何一条能到那里的路。

~~~lean
∀ (R : Type) (D : R → Prop) (t : R → Nat) (r : R), quickestWay D t r ↔ D r ∧ ¬ ∃ q, D q ∧ t q < t r
~~~

**回译**　给定哪些路能到那里和各条路的用时。这条路合于赶在最短时间到达的目的，当且仅当它能到那里，没有另一条能到那里的路花的时间更少。

**范围**　用时按自然数计，可以并列。证明将讲演中的相对评价改写成关于路线与用时的陈述。第 10 页提到的「绝对正确的路」另有说明。

## 原子命题的形式与不同程度之间的排斥

### twice

[〈逻辑形式略论〉1929，167–168 页](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L187) · [Lean 第 6 行](../arguments/Wittgenstein.lean#L6)

> E(b) & E(b)

把同一句亮度断定合取两次

作者曾试把程度分析成若干单位的合取。用一单位亮度的断定重复两次，已经显示出这种分析的困难。

~~~lean
∀ m : Nat, 0 < m → (∀ t, (hasDegree m t ∧ hasDegree m t) ↔ hasDegree m t) ∧ (∃ t, hasDegree (2*m) t ∧ ¬ (hasDegree m t ∧ hasDegree m t)) ∧ (∃ t, hasDegree m t ∧ hasDegree m t ∧ ¬ hasDegree (2*m) t)
~~~

**回译**　任给正整数等级 m，对任何读数，重复合取「恰为 m」都等于原条件。读数为 2m 时仅二倍等级的断定成立，读数为 m 时仅重复的合取成立。

**范围**　正整数等级、读数和相等条件由演算给出。原文还试过给两个单位分别命名，随之会多出究竟具有哪一个单位的区别。

### rows

[〈逻辑形式略论〉169–171 页，RPT 与 BPT](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L191) · [Lean 第 19 行](../arguments/Wittgenstein.lean#L19)

> The true possibilities

真正容许的可能情形

原文由一个位置只能容纳一种颜色说明排斥。两真这一行须整个删去。若保留两真再给合取填假，表中仍多出一个输入组合。

~~~lean
∀ u v : Bool, (∃ c, row c = (u,v)) ↔ ¬ (u = true ∧ v = true)
~~~

**回译**　从红、蓝、其他三个标签能读出的红蓝真值对，恰好是红真蓝假、红假蓝真、两者都假。

**范围**　同一时刻、同一视野位置，R 和 B 在例中取红、蓝，其余各色合为一项。每个输入只含一个颜色标签，互斥性已在这种取值方式中。

## 《小学词典》的选词、排词和独立订正

### school

[《小学词典》序言稿 Ts-205，PDF 第 6–7 页](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=7>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L199) · [Lean 第 247 行](../arguments/Wittgenstein.lean#L247)

> gegenseitige Verbesserung

互相批改

教师想从甲的作文看出甲会怎样拼写。互改以后的卷子还会留下同伴的贡献。

~~~lean
∃ first peer : Bool → Bool → Bool, (∀ w i, (first w i || peer w (!i)) = true) ∧ (∀ i, first true i ≠ first false i) ∧ (∀ w i, peer w i = first w i)
~~~

**回译**　存在这样的两次互改，两次都人人交来正确的答案，初稿中写对的人却恰好互换。每一次，能改对的人正是自己能写对的人。

**范围**　取两名学生和一个词，会写者能改对，不会写者不改坏。两次初稿的班级平均相同，这个例子变动的是各人的成绩。

### dictionary

[《小学词典》序言稿 Ts-205，PDF 第 10–11 页，参 1926 年词表同一电子本第 20 页](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=11>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L205) · [Lean 第 238 行](../arguments/Wittgenstein.lean#L238)

> das Alter

年龄

序言权衡字母顺序、同族词的联系、查找难度和版面。这里取所举五词中的四个，再同实表核对。

~~~lean
indexA 1 = some 1 ∧ indexF 1 = some 2 ∧ indexF 2 = some 3 ∧ indexW 1 = some 2 ∧ indexW 2 = some 1 ∧ indexW 3 = some 3 ∧ ¬ ∃ o : Nat → Option Nat, o 1 = some 1 ∧ o 1 = some 2
~~~

**回译**　位置从零计。第二位按字母放 Altar，按词族或照实表摘录都放 Alter。纯按词族，第三位接 Altertum。实表摘录的第三、四位分别是 Altar 和 Altertum。第二位无法同时放两个不同编号。

**范围**　实表中 Altar 和 Altertum 之间还有 alterieren。这里只比较四个指定词的相对次序。

## 弗雷泽对仪式的解释和材料的排列

### rain

[《评弗雷泽〈金枝〉》第一部分，求雨段](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=8>) · [正文第 211 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L211) · [Lean 第 259 行](../arguments/Wittgenstein.lean#L259)

> ohnehin früher oder später regnet

横竖迟早会下雨

据维特根斯坦转述，弗雷泽用祈雨后迟早有雨解释错误何以难被发现。维特根斯坦反问，人们怎么没早些想到，横竖迟早要下雨？

~~~lean
∃ rainAt : Bool → Nat → Prop, (∀ t, ∃ s, t < s ∧ rainAt true s) ∧ (∀ s, rainAt true s ↔ rainAt false s) ∧ ¬ rainAt true 0
~~~

**回译**　可给出两份天气记录。第一份从任一时刻往后都能找到下雨的时候，第零时刻却没有雨。第二份在每个时刻都与第一份相同。

**范围**　演算取零时无雨、此后有雨的两份记录，分别代表施咒和未施咒。它查的是事后有雨这一项能否分开两份记录。

### intermediates

[《评弗雷泽〈金枝〉》第一部分，椭圆例。参《哲学研究》§122](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=17>) · [正文第 217 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L217) · [Lean 第 266 行](../arguments/Wittgenstein.lean#L266)

> Kreisform zur Ellipse

圆形和椭圆的关系

假设一个中间环节，可以让人注意两件事的联系。原例由椭圆渐变成圆，帮助读者看出形状的关系。

~~~lean
∀ n : Nat, 0 < n → ∃ d : Nat → Nat × Nat, d 0 = (1,1) ∧ d n = (n+1,1) ∧ (∀ i, (d (i+1)).1 = (d i).1 + 1) ∧ ∃ t : Bool → Nat → Nat, t true 0 < t true n ∧ t false n < t false 0
~~~

**回译**　对任一正整数 n，可以列出一串半轴数对。第零项为（1，1），第 n 项为（n＋1，1），每一步第一项的长度加一。另配两套年表，分别使第零项早于、晚于第 n 项。

**范围**　构造把第二项固定为一，定理只写明两端的第二项。逆读前 n 步就是从椭圆到圆。年表只约束首尾的先后。

## 意义的解释与指示的用法

### slabs

[《棕皮书》第一部，语言练习 2，Ts-310 规范化本 PDF 第 9 页](<https://books.wittgensteinproject.org/pdf/english/Brown%20Book.pdf#page=9>) · [正文第 225 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L225) · [Lean 第 50 行](../arguments/Wittgenstein.lean#L50)

> Five slabs!

五块板！

数词加入后，助手要学会背数列。接到命令，助手从一数到五，每说一个数词取一块板，再把板搬给建筑者。

~~~lean
∀ {X : Type} (k : Nat) (xs : List X), (∃ ys, pack k xs = some ys ∧ ys.length = k) ↔ k ≤ xs.length
~~~

**回译**　每次取余下库存的第一项。能成功取出恰好 k 项，当且仅当库存至少有 k 项。

**范围**　从五推广到任意自然数。清单只含所需的石板，一项一件。教数词时怎样指给人看，还须连同其他练习来读。

## 简单成分、命名和描述

### squares

[《哲学研究》§48，编号图与次页彩图](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=45>) · [正文第 241 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L241) · [Lean 第 70 行](../arguments/Wittgenstein.lean#L70)

> RRSGGGRWW

红红黑、绿绿绿、红白白

给单色方格起名，按图中写定的行序报告组合。德文的 S 指黑色 schwarz。

~~~lean
(List.range 3).map (fun r => (List.range 3).map (grid r)) = [[some Tile.R,some Tile.R,some Tile.S],[some Tile.G,some Tile.G,some Tile.G],[some Tile.R,some Tile.W,some Tile.W]] ∧ grid 0 1 ≠ grid 1 0
~~~

**回译**　从零起给行和列编号，依次读得红红黑、绿绿绿、红白白。第零行第一格为红，第一行第零格为绿，两格不同。

**范围**　按原文编号和次页彩图核对。行列交换会改变指定格子上的颜色。§49 另谈只剩一格时，说一声 R 在什么场合已是整句描述。

## 从给两格起名到游戏之间的亲缘

### family

[《哲学研究》§§66–67](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=59>) · [正文第 261 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L261) · [Lean 第 78 行](../arguments/Wittgenstein.lean#L78)

> die einander übergreifen und kreuzen

彼此交叠穿插

§66 从棋盘游戏、纸牌一直看到围圈游戏，技巧、竞争和逗乐等特征时现时隐。§67 把这类相似称作家族相似。

~~~lean
(∀ i j, ∃ k, feature i k ∧ feature j k) ∧ ¬ ∃ k, ∀ i, feature i k
~~~

**回译**　给三个对象各去掉同号特征。任选两个仍有一项共同特征，三者却没有一项所列特征全都具备。

**范围**　例中只列三种特征，还让任意两项都有共同特征。原文谈数的种类时也承认经别项联系起来的间接亲缘。

## 从接写数列到遵守规则

### pupil

[《哲学研究》§185，接写数列](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>) · [正文第 273 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L273) · [Lean 第 97 行](../arguments/Wittgenstein.lean#L97)

> 1000, 1004, 1008, 1012

一千、一千零四、一千零八、一千零一十二。

学生觉得自己一直按原来的方式接写。维特根斯坦另举一道分段加数的口令，说明学生怎样听懂「加二」或许可以同我们怎样听懂这条分段口令相比。

~~~lean
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2006
~~~

**回译**　从零开始，到第五百步为止，每步所得为步数的两倍。接下来二百五十步每次加四。到两千后第一步加六，得到两千零六。

**范围**　程序按当前数跨过的整千数选定增量。证明核对到第七百五十一步，原文写出的学生续答止于一千零一十二。

**编者另设的条件检验**　把一千以后接写的几步都加四，延长到两千后的一步仍加四。

~~~lean
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2004
~~~

[反例与反证](../arguments/Wittgenstein.lean#L386)　第七百五十步到两千。下一步按明列的分段规则加六，得到两千零六，改写得两千零四。

## 公式怎样决定下一步，计算怎样用于交易

### wood

[《数学基础研究札记》第一部 §§149–150，Ts-222 117[2]、118[1]、118[2]](<https://www.wittgensteinnachlass.com/w-rfm-1/>) · [正文第 289 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L289) · [Lean 第 138 行](../arguments/Wittgenstein.lean#L138)

> proportional der Grundfläche

与底面积成比例

买主接受计算作为付款的依据。现在把同一批木柴摊开，按占地面积收费的人或许会说，如今柴更多，理应付得更多。

~~~lean
∀ w h : Nat, 0 < w → 1 < h → w * h = (w * h) * 1 ∧ w < w * h
~~~

**回译**　正底面积、高度超过一的整齐柴堆铺成一层，体积未变，所占面积却更大。

**范围**　按等量的整格堆放，格间无空隙。摊开同一堆柴能否说服对方，要看交易中怎样用「多」和「少」。

### floorTiles

[《数学基础研究札记》第七部，Ms-124 113[3]–114[1]](<https://www.wittgensteinnachlass.com/w-rfm-7/>) · [正文第 293 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L293) · [Lean 第 147 行](../arguments/Wittgenstein.lean#L147)

> Bring 15 × 18 Platten

拿十五乘十八块板来

建筑者量过长宽后发令，助手照训练乘算、点数。整个过程中，等式本身未必说出口。

~~~lean
rect 15 18 = 270 ∧ rect 18 15 = 270 ∧ ∃ i j, rect i j = 270 ∧ i ≠ 15 ∧ i ≠ 18
~~~

**回译**　十五乘十八与十八乘十五都得二百七十。还能找到两个自然数相乘也得二百七十，其中第一个既非十五也非十八。

**范围**　证明另取十乘二十七。乘积确定总数，原先量到的长宽还得另记。

## 对角法所得的数与证明的可综观性

### escape

[《数学基础研究札记》第二部 §§7–9，Ms-117 100[4]–102[1]](<https://www.wittgensteinnachlass.com/w-rfm-2/>) · [正文第 307 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L307) · [Lean 第 277 行](../arguments/Wittgenstein.lean#L277)

> ausweichen

逐一避开

§8 把对角法说成教人在一次展开中依次避开给出的各个展开。这里用两个符号来写出所教的手续。

~~~lean
∀ A : Nat → Nat → Bool, ∀ i, evade A i ≠ A i i ∧ evade A ≠ A i
~~~

**回译**　给定整张表，取第 i 行第 i 格的反值作为新序列的第 i 项。任给一行，两者就在这一位不同，所以新序列也不同于该行。

**范围**　取符号序列，各行各位的值已经给定。原文还讨论得到的数可以拿去比较大小、作平方等数学用途。

### unfinished

[《数学基础研究札记》第二部 §9，Ms-117 101[3]–102[1]](<https://www.wittgensteinnachlass.com/w-rfm-2/>) · [正文第 311 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L311) · [Lean 第 285 行](../arguments/Wittgenstein.lean#L285)

> die Entwicklung der andern Reihen nie ein

始终追不上其余各列的展开

§9 设想先把原列再往后算几位，才能决定对角位该加一还是减一。这里另造一张表，检验读到一个有限开头时能否已经看出与每一行的差异。

~~~lean
∃ A : Nat → Nat → Bool, (∀ r, evade A ≠ A r) ∧ ∀ n, ∃ j, n ≤ j ∧ ∀ k, k < n → evade A k = A j k
~~~

**回译**　有一张表，对角改写所得的序列与每一行都不同。任给 n，总还有编号至少为 n 的一行与它前 n 位全同。

**范围**　构造让编号 i 的行恰好前 i 格填实。第 n 行在编号 n 的位置才与新序列不同。§9 延后取值的办法与这里考察共同开头的做法各有设定。

### visible

[《数学基础研究札记》第三部 §2，Ms-122 6v[3]–7v[2]，1939 年 10 月 27 日起](<https://www.wittgensteinnachlass.com/w-rfm-3/>) · [正文第 317 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L317) · [Lean 第 292 行](../arguments/Wittgenstein.lean#L292)

> Veränderung der Notation

改变记法

§1 说要能可靠重现证明中要紧的部分。§2 考虑一种改记法的情形，到图式能看清的时候才有了证明。

~~~lean
∀ {X Y : Type} (write : X → Y) (read : Y → X), (∀ x, read (write x) = x) → ∀ x z, write x = write z → x = z
~~~

**回译**　每份原稿改写后若都能依新写法复原，那么写成同一份新稿的两份原稿必定相同。

**范围**　证明只查能否复原。原样重抄也能复原，§2 还要看新记法能否让人看清整个证明，以及定义如何参与计算。

## 疼痛的表达与感觉记号的用法

### diary

[《哲学研究》§270，E 与压力计](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>) · [正文第 331 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L331) · [Lean 第 120 行](../arguments/Wittgenstein.lean#L120)

> daß mein Blutdruck steigt

我的血压上升

§260 说记录须有用途。§270 给 E 加上一种用处，凭它不用看仪表就能报告血压上升，继而看「认错了感觉」的假定在这里还起什么作用。

~~~lean
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∃ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

**回译**　至少记过一次，且每次记录都有血压上升。给这批记录另添一栏，每次标「认对」或每次标「认错」都保留了上升的结果，且至少有一次记录与上升同时出现。

**范围**　重认标记可以独立改动。可靠性只要求有记录时血压上升，血压上升时是否都有记录另当别论。

**编者另设的条件检验**　由记录总与血压上升相符，认定任何与记录相容的认对标记都只能是成功。

~~~lean
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∀ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

[反例与反证](../arguments/Wittgenstein.lean#L392)　只记一天，这天血压升高。认对标记可以取恒假，记录同血压仍旧相合。

### boxes

[《哲学研究》§293，盒中甲虫](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=170>) · [正文第 335 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L335) · [Lean 第 130 行](../arguments/Wittgenstein.lean#L130)

> die Schachtel könnte auch leer sein

盒子也可以是空的

把感觉的表达按物件和名称的关系来构造，盒中物却能在说明中约去。这里把盒内怎样改变都不影响所考察的玩法写成条件。

~~~lean
∀ {I B A Y : Type} (g : (I → Option B) → A → Y), (∀ u v a, g u a = g v a) → ∃ f : A → Y, (∀ u a, g u a = f a) ∧ ∀ h : A → Y, (∀ u a, g u a = h a) → ∀ a, h a = f a
~~~

**回译**　若任意改变各人盒中物都不改结果，就有一个函数只取余下的输入并给出同样的结果。任何其他满足这一要求的函数都与它逐项相同。

**范围**　取全空的安排作代表。原例也规定各人不能看别人的盒子，证明用到的是玩法对盒中变化保持不变。

## 说出思想、期待和意向

### signal

[《纸条集》§§53–57](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=20>) · [正文第 345 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L345) · [Lean 第 307 行](../arguments/Wittgenstein.lean#L307)

> Erwartung eines Signals

期待一个信号

§53 追问等爆炸、等一个信号、等一个很相近的信号时，究竟凭什么分清所等的是什么。口中说出的话也可以是期待的表达。

~~~lean
∃ symptom target : Bool → Bool, symptom true = symptom false ∧ target true ≠ target false ∧ ¬ ∃ test : Bool → Bool → Prop, ∀ w s, test (symptom w) s ↔ s = target w
~~~

**回译**　可以有这样两次期待，记录的症候相同，所等的信号却不同。没有一种只凭这个症候的检验，能在两次中都逐一判明哪个信号才算等到了。

**范围**　例中只记心神不宁，略去说的话和前后的反应。§57 还写到旁观者怎样从等候者见到来人后的变化推测他等的是谁。

## 听懂一段话和看出一个面相

### phrase

[《哲学研究》§§527、531–534](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=241>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L353) · [Lean 第 299 行](../arguments/Wittgenstein.lean#L299)

> in diesen Stellungen

在这些位置上

§531 说「理解」有时看能否换句话传达同一内容，有时恰好在于只有这些词按这个位置排列才能表达。§532 主张合看这些用法。

~~~lean
∃ sense : Bool → Nat, ∃ delivery : Bool → Bool, sense true = sense false ∧ delivery true ≠ delivery false ∧ ¬ ∃ f : Nat → Bool, ∀ a, f (sense a) = delivery a
~~~

**回译**　可以给两种说法记下同一消息和不同的诵读方式。在这个例子里，没有一个函数能单凭消息逐一还原两种说法各自的读法。

**范围**　消息和诵读是演算选取的记录。§533 还请读者看怎样引人听懂一个主题、读懂一首诗。

## 白色、透明和图中的亮度

### sky

[《关于颜色的札记》I §§1–2，参 III §§131–132](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=6>) · [正文第 367 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L367) · [Lean 第 320 行](../arguments/Wittgenstein.lean#L320)

> heller als

比它亮

「比它亮」能报告物体此刻的亮度关系，也能说明色调的明暗次序。白纸受蓝天照亮的画面与调色板给出不同的比较。

~~~lean
∃ rank seen : Paint → Nat, rank Paint.blue < rank Paint.white ∧ seen Paint.white < seen Paint.blue ∧ ¬ ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧ (∀ c, seen c = f (rank c))
~~~

**回译**　可以有两份数表，第一份蓝比白暗，第二份白比蓝暗。没有对所有数值都保序的换算，能从第一份得到第二份各色的数值。

**范围**　数表只表示次序。原文一处的关系随时间而定，另一处是内在关系。

### glass

[《关于颜色的札记》III §§136–138，参 I §§25、47](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=53>) · [正文第 373 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L373) · [Lean 第 336 行](../arguments/Wittgenstein.lean#L336)

> Töne von Grau

深浅不同的灰

按其他颜色的透明玻璃类推，透过白玻璃看黑白图案，图案应保持不变。作者又试想看起来像黑白照片的一种效果。

~~~lean
(∀ c : Paint, c = Paint.white ∨ c = Paint.black → wash c = c) ∧ (∀ c, wash c = Paint.white ∨ wash c = Paint.black ∨ wash c = Paint.grey) ∧ (∃ c, wash c ≠ c)
~~~

**回译**　一张四色表可保持白、黑两项不动，输出只有黑、白、灰，并且至少一色发生改变。

**范围**　表中蓝转灰。§137 仍问为什么要把这种玻璃叫作白玻璃，§138 接着问「透明的白色物体」和「正二边形」是否同类。

### contextLevels

[《关于颜色的札记》I §49](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=15>) · [正文第 375 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L375) · [Lean 第 345 行](../arguments/Wittgenstein.lean#L345)

> schlechter Beleuchtung

照明不佳

两处地方在一种意义下显得同色，放在各自环境里却可分别显成暗处的白和亮处的灰。

~~~lean
∀ n : Nat, 0 < n → ∃ w g light dim : Nat, g < w ∧ dim < light ∧ g * light = w * dim ∧ g = n ∧ 0 < dim
~~~

**回译**　任给正整数 n 作灰色表面的数值，能选更高的白色表面数值和一强一弱两档正照明，使灰乘强光与白乘弱光相等。

**范围**　表面数值和光照相乘是演算加的办法。§50 又以白漆桶说明有明暗变化而仍显出通体同色的情形。

## 确信、查证和门轴

### report

[《论确实性》§§341–345，问颜色](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=67>) · [正文第 387 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L387) · [Lean 第 153 行](../arguments/Wittgenstein.lean#L153)

> ob der Angeredete Deutsch versteht

对方是否懂德语

§345 说，若问别人眼下看到什么颜色，是为了获知那里的颜色，就得信得过对方懂自己的话，也信得过自己记得色名。

~~~lean
(∀ s : Bool → Bool, (∀ a b, s a = s b → a = b) → ∀ t a b, s a = t → s b = t → a = b) ∧ ∃ a b : Bool, id a = (!b) ∧ a ≠ b
~~~

**回译**　同一套能区分两色的编码下，同一答语只能对应一种颜色。改用恰好对调的编码，则能让不同颜色产生相同答语。

**范围**　以按编码如实作答为前提，取两色、两个答语。原文还提到诚实和自己对色名意义的记忆。

### sleeping

[《论确实性》§676，PDF 第 135–136 页](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=136>) · [正文第 395 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L395) · [Lean 第 351 行](../arguments/Wittgenstein.lean#L351)

> im Traum

在梦里

作者以梦中说「下雨了」而外面真下着雨，比梦中说「我在做梦」。两处都还谈不上说对了，纵使雨声确实引起了这个梦。

~~~lean
∃ wet says reports : Bool → Prop, (∀ w, wet w ↔ says w) ∧ wet true ∧ wet false ∧ reports true ∧ ¬ reports false ∧ ¬ ∃ judge : Prop → Prop → Prop, ∀ w, judge (wet w) (says w) ↔ reports w
~~~

**回译**　两次都下雨，也都发出了那句话，只把一次算作报告。可以作出这样的安排，使任何仅凭是否下雨和是否发声的检验都无法辨认哪次在报告天气。

**范围**　演算另配一次清醒时的报告。哪次是报告事先给定，天气与发声的记录没有包含这项分别。
