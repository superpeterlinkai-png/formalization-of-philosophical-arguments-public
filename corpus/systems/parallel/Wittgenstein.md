# 维特根斯坦　逐项对读与反例

[回到本章](../Wittgenstein.md) · [总目](../README.md) · [定义与证明](../arguments/Wittgenstein.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 把相同的书摆进图书馆

### shelf

[评科菲《逻辑科学》，1913 年 3 月 6 日，举图书馆的段落](<https://books.wittgensteinproject.org/pdf/english/Review%20of%20P.%20Coffey%2C%20%E2%80%9CThe%20Science%20of%20Logic%E2%80%9D.pdf#page=6>) · [正文第 13 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L13) · [Lean 第 161 行](../arguments/Wittgenstein.lean#L161)

> books become parts

书成为其中的部分

在评科菲的文字里，维特根斯坦把书所处的空间关系纳入图书馆的例子。这里用位置先后来检验一份书目能保留什么。

~~~lean
∃ l r : Bool → Nat, (∀ b, l b < 2 ↔ r b < 2) ∧ l true < l false ∧ r false < r true
~~~

**回译**　用小于二的格号表示在架上。两本书可以有两种摆法，每本书在不在架上，两次答案都相同。第一种摆法甲在乙前，第二种乙在甲前。

**范围**　证明把甲乙安在第零和第一格，再将它们对调。式中只要求两次在架的书目相同，证明选的例子恰好两书都在。怎样的空间关系才构成图书馆，仍须另作说明。

### poles

[《逻辑笔记》1913，Wittgenstein Project 电子本 PDF 第 6 页](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=6>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L17) · [Lean 第 170 行](../arguments/Wittgenstein.lean#L170)

> two poles

两极

考察把肯定换成否定时保住哪项区别。

~~~lean
∀ {W : Type} (p : W → Bool) (v w : W), (distinction (fun t => !(p t)) v w ↔ distinction p v w) ∧ p v ≠ !(p v)
~~~

**回译**　原句在两种情况给不同真值，否定句也给不同真值，反过来也一样。但每一处的真值恰好相反。

**范围**　用二值表模拟极的对调。这只解释一种相同之处，不能由此把早期笔记中的 meaning 和 sense 混译成一个词。

### discriminate

[《逻辑笔记》，谈 a、b 记法，PDF 第 18 页](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=18>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L17) · [Lean 第 177 行](../arguments/Wittgenstein.lean#L177)

> generate new discriminations

产生新的区分

复合判断按输入的诸极给出一个极。比较输入与输出各自能够区分的情形。

~~~lean
∀ {I W : Type} (P : I → W → Bool) (F : (I → Bool) → Bool) (a b : W), distinction (fun w => F (fun i => P i w)) a b → ∃ i, distinction (P i) a b
~~~

**回译**　只要复合判断分开两种情形，就至少有一项输入判断分开这两种情形。

**范围**　把有限列放宽到任意指标族，以经典逻辑取见证。区分可以重新组合，并未说某一句输入跟整句处处同值。

## 省去等号时的同名与异名

### shared

[《逻辑哲学论》5.5302](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L59) · [Lean 第 225 行](../arguments/Wittgenstein.lean#L225)

> alle Eigenschaften gemeinsam

一切性质都共同具有

维特根斯坦提出一句话要能说得通，即使它从未成立。检查 Lean 不经限制的谓词域会带进什么。

~~~lean
∀ {X : Type} (a b : X), a ≠ b → (∃ T : (X → Prop) → Prop, (∃ p, T p) ∧ ∀ p, T p → (p a ↔ p b)) ∧ ¬ (∀ p : X → Prop, p a ↔ p b)
~~~

**回译**　两异物可以在一个非空的测试族中项项相同，却不能对所有 Lean 谓词都如此。与 a 相等本身就能分开它们。

**范围**　第一项只给出一种受限语言的可能。第二项谈可满足性。原书恰要求区分有没有意义与是否曾真，不能拿第二项消除这一区分。

### diagonal

[《逻辑哲学论》5.532](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 61 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L61) · [Lean 第 191 行](../arguments/Wittgenstein.lean#L191)

> statt des Russell’schen

替换罗素的写法

按这段所提的规则，量化中不同符号取不同对象。要恢复原来的宽读须补一道析取。

~~~lean
∀ {X : Type} (F : X → X → Prop), (∃ a b, F a b) ↔ twoPlaces F ∨ ∃ c, F c c
~~~

**回译**　允许重复取值的存在断言相当于有异物成对满足条件，或有同一物独占两处满足条件。

**范围**　在解释记法的语言中用不等号刻画异位，分类用经典逻辑。对象语言中能否处处删去等号是更大问题。

### onePlace

[《逻辑哲学论》5.532，括号内的补项](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 61 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L61) · [Lean 第 202 行](../arguments/Wittgenstein.lean#L202)

> f (x, x)

同一个变项占两处

测试翻译时漏掉同一对象的危险。

~~~lean
(∃ a b : Unit, a = b) ∧ ¬ twoPlaces (fun a b : Unit => a = b)
~~~

**回译**　在单对象域上两处都填该对象就可满足相等，规定两处必须填异物则不能。

**范围**　把相等用作一条示范关系。任一在唯一对角位置为真的关系都会有同样结果。

### noneOrJust

[《逻辑哲学论》5.5321，前一改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 63 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L63) · [Lean 第 206 行](../arguments/Wittgenstein.lean#L206)

> (∃x) . fx. ⊃ .fa

若有满足条件的，a 就满足条件

原书先改写一个全称条件句，接着才谈有且仅有一个。

~~~lean
∀ {X : Type} (P : X → Prop) (c : X), (∀ x, P x → x = c) ↔ (((∃ x, P x) → P c) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

**回译**　凡合格的都是 c，等价于若有合格者则 c 合格，并且找不到两个不同的合格者。

**范围**　两边在空外延上都真。不可把「若有」省去。原文点号的分组在这里显写成括号。

### exactlyOne

[《逻辑哲学论》5.5321，后一改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 63 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L63) · [Lean 第 216 行](../arguments/Wittgenstein.lean#L216)

> nur Ein x

只有一个 x

相接的两句要保留断言存在的差别。

~~~lean
∀ {X : Type} (P : X → Prop), (∃ c, P c ∧ ∀ z, P z → z = c) ↔ ((∃ x, P x) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

**回译**　恰有一项合格，等于至少一项合格，另找不到不同的两项都合格。

**范围**　省去存在项就剩至多一个。由不能有异项回到相等，此处通过上一条用了经典反证。

## 四维空间里的手套

### glove

[《逻辑哲学论》6.36111，德文第 178 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=181>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L97) · [Lean 第 367 行](../arguments/Wittgenstein.lean#L367)

> Den rechten Handschuh

右手的手套。

线段的两端用圆圈和交叉标明。紧接着，作者请人设想在四维空间翻转手套。

~~~lean
(∀ p q : Point4, distance4 (turn4 p) (turn4 q) = distance4 p q) ∧ (∀ x y z : Int, turn4 (turn4 (x,y,z,0)) = (x,y,-z,0) ∧ (z ≠ 0 → (turn4 (x,y,z,0)).2.2.2 ≠ 0))
~~~

**回译**　在第三和第四坐标构成的平面中转四分之一周，保持每对整点的距离平方。原空间中的点转两回便回到原空间，第三坐标变号。若它起初非零，转完第一回时已经离开原空间。

**范围**　这里演算两次转动的端点。连续经过的中间角度和实物的变形均未放进整点模型。

## 讲演里的正路和绝对价值

### routes

[〈伦理学讲演〉英文本，往格兰切斯特的路，电子本 PDF 第 8 页](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=8>) · [正文第 117 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L117) · [Lean 第 33 行](../arguments/Wittgenstein.lean#L33)

> in the shortest time

所花时间最短

作者先给相对评价补齐目标与比较标准。

~~~lean
∀ t : Bool → Nat, (∃ r, shortest t r) ∧ ¬ ∃ r, ∀ f : Bool → Nat, shortest f r
~~~

**回译**　对每一种给两条路安排自然数用时的办法，总有一条路不慢于另一条。却没有哪条路在所有安排下都不慢于另一条。

**范围**　容许并列。任意换用时只检验相对标准的量词顺序。绝对伦理价值不被解释成对用时全称量化。

## 颜色的排斥与真值表的空位

### twice

[〈逻辑形式略论〉1929，167–168 页](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>) · [正文第 125 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L125) · [Lean 第 6 行](../arguments/Wittgenstein.lean#L6)

> E(b) & E(b)

把同一句亮度断定合取两次

作者检验把程度二分析成两个同样的程度一是否可行。

~~~lean
∀ m : Nat, 0 < m → (∀ t, (hasDegree m t ∧ hasDegree m t) ↔ hasDegree m t) ∧ (∃ t, hasDegree (2*m) t ∧ ¬ (hasDegree m t ∧ hasDegree m t)) ∧ (∃ t, hasDegree m t ∧ hasDegree m t ∧ ¬ hasDegree (2*m) t)
~~~

**回译**　正的整级读数上，合取同一等级条件两次只得原条件。二倍等级和这份合取各有成立而另一方不成立的场合。

**范围**　取恰好某等级，未读成至少。读数单位已给，不断定经验颜色必有这种等距刻度。

### rows

[〈逻辑形式略论〉169–171 页，RPT 与 BPT](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>) · [正文第 127 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L127) · [Lean 第 19 行](../arguments/Wittgenstein.lean#L19)

> The true possibilities

真正容许的可能情形

移去两种互斥颜色同时取真的一行，考察表的构成。

~~~lean
∀ u v : Bool, (∃ c, row c = (u,v)) ↔ ¬ (u = true ∧ v = true)
~~~

**回译**　用红、蓝、其他三个标签，能够读出的红蓝真值对恰好是除两真之外的三行。

**范围**　同地同时，同一方面。其余颜色合存一类。「不成一行」没有被改作合取的值为假。

## 一部给学生改错用的词典

### school

[《小学词典》序言稿 Ts-205，PDF 第 6–7 页](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=7>) · [正文第 135 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L135) · [Lean 第 246 行](../arguments/Wittgenstein.lean#L246)

> gegenseitige Verbesserung

互相批改

比较两名学生各自的拼写能力和互改以后呈交的卷子。

~~~lean
∃ first peer : Bool → Bool → Bool, (∀ w i, (first w i || peer w (!i)) = true) ∧ (∀ i, first true i ≠ first false i) ∧ (∀ w i, peer w i = first w i)
~~~

**回译**　两名学生只有一位会写，也恰是他会改。在两种班况下能写对的人互换，改后两张纸上却都对。

**范围**　只看一个词，假定会者能改对且不会者不改坏。两种班况平均分相同，所以本例只证看不出各人的初稿，未证关于全班的一切结论。

### dictionary

[Ts-205 排词示例，对照 1926 年词表，PDF 第 20 页](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=11>) · [正文第 137 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L137) · [Lean 第 237 行](../arguments/Wittgenstein.lean#L237)

> das Alter

年龄

把四个词按字母、按亲属关系、按词表投影的三种次序相对照。

~~~lean
indexA 1 = some 1 ∧ indexF 1 = some 2 ∧ indexF 2 = some 3 ∧ indexW 1 = some 2 ∧ indexW 2 = some 1 ∧ indexW 3 = some 3 ∧ ¬ ∃ o : Nat → Option Nat, o 1 = some 1 ∧ o 1 = some 2
~~~

**回译**　从零计位。第二位按字母放 Altar，按两种并族办法放 Alter。纯并族把 Altertum 接在它后面，实表抽样把 Altar 放在这两者之间。同一位置无法兼收两个不同编号。

**范围**　次序由转录的四项给定。这里没有字典排序算法，也没有从次序推出任何儿童学习效果。

## 祈雨、画像和中间环节

### rain

[《评弗雷泽〈金枝〉》第一部分，求雨段](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=8>) · [正文第 141 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L141) · [Lean 第 258 行](../arguments/Wittgenstein.lean#L258)

> ohnehin früher oder später regnet

横竖迟早会下雨

弗雷泽用求雨后迟早有雨解释巫术何以长存。维特根斯坦追问，人们怎么没早些想到，横竖迟早要下雨。

~~~lean
∃ rainAt : Bool → Nat → Prop, (∀ t, ∃ s, t < s ∧ rainAt true s) ∧ (∀ s, rainAt true s ↔ rainAt false s) ∧ ¬ rainAt true 0
~~~

**回译**　可以每次仪式后某时有雨，且举行和不举行在所有时刻的天气都一样，并有一时确实无雨。

**范围**　构造用零时干、此后有雨的两条相同历程。只查事后降雨是否足以区分干预，未赋给参与者某种因果理论。

### intermediates

[《评弗雷泽〈金枝〉》第一部分，椭圆例。参《哲学研究》§122](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=17>) · [正文第 145 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L145) · [Lean 第 265 行](../arguments/Wittgenstein.lean#L265)

> Kreisform zur Ellipse

圆形和椭圆的关系

插入中间形状可以显示关联。另给同一组形状排列先后，检查图形的过渡所能支持的历史推断。

~~~lean
∀ n : Nat, 0 < n → ∃ d : Nat → Nat × Nat, d 0 = (1,1) ∧ d n = (n+1,1) ∧ (∀ i, (d (i+1)).1 = (d i).1 + 1) ∧ ∃ t : Bool → Nat → Nat, t true 0 < t true n ∧ t false n < t false 0
~~~

**回译**　对任一正整数 n，能排出一列半轴长度。第 0 项为（1，1），第 n 项为（n＋1，1），沿序列每走一步第一项长度就加一。另可配上两套年表，一套把起点放在第 n 项之前，另一套把它放在第 n 项之后。

**范围**　只取前 n 步。配年表只约束两端，未假定哪个年代真有这些形状。反转排列即可同作者由椭圆到圆的方向一致。

## 他说了一个词，另一人搬来一块板

### slabs

[《棕皮书》第一部，语言练习 2，Ts-310 规范化本 PDF 第 9 页](<https://books.wittgensteinproject.org/pdf/english/Brown%20Book.pdf#page=9>) · [正文第 151 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L151) · [Lean 第 49 行](../arguments/Wittgenstein.lean#L49)

> Five slabs!

五块板！

助手从一数到五，每数一声取一块，再把取好的板搬给建筑者。

~~~lean
∀ {X : Type} (k : Nat) (xs : List X), (∃ ys, pack k xs = some ys ∧ ys.length = k) ↔ k ≤ xs.length
~~~

**回译**　按次取用余下库存的第一块时，恰能取足所报数量，当且仅当库存长度够。

**范围**　从原例五推广到自然数，假定库存已经分好类，一格一件。点数动作的成功不保证已理解其他数词用法。

## 单色方块和米原器

### squares

[《哲学研究》§48，编号图与次页彩图](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=45>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L159) · [Lean 第 69 行](../arguments/Wittgenstein.lean#L69)

> RRSGGGRWW

红红黑、绿绿绿、红白白

按原图行序检验字串。S 表黑色 schwarz。

~~~lean
(List.range 3).map (fun r => (List.range 3).map (grid r)) = [[some Tile.R,some Tile.R,some Tile.S],[some Tile.G,some Tile.G,some Tile.G],[some Tile.R,some Tile.W,some Tile.W]] ∧ grid 0 1 ≠ grid 1 0
~~~

**回译**　从零起编号，三行依次读得红红黑、绿绿绿、红白白。第 0 行第 1 格为红，第 1 行第 0 格为绿，两格不同。

**范围**　检验既定读序。把正方形用作这场游戏中最简单的项，未断言它不能按别的办法再分。

## 从给两格起名到游戏之间的亲缘

### family

[《哲学研究》§§66–67](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=59>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L175) · [Lean 第 77 行](../arguments/Wittgenstein.lean#L77)

> die einander übergreifen und kreuzen

彼此交叠穿插

作者请人遍看游戏的各种类似处。项目构造一个比逐段交叠要求更强的例子。

~~~lean
(∀ i j, ∃ k, feature i k ∧ feature j k) ∧ ¬ ∃ k, ∀ i, feature i k
~~~

**回译**　给三个对象各去掉同号特征，任意两项仍有共享特征，却没有一项所列特征贯穿全体。

**范围**　只有三种指定特征。新设析取、承认某种亲缘或换一种分类，答案可变。没有规定凡成家族的活动都须两两相似。

## 学生在一千以后写了一千零四

### pupil

[《哲学研究》§185，接写数列](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>) · [正文第 183 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L183) · [Lean 第 96 行](../arguments/Wittgenstein.lean#L96)

> 1000, 1004, 1008, 1012

一千、一千零四、一千零八、一千零一十二。

作者设想学生以为自己还是照样接写，另给分段命令作比。

~~~lean
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2006
~~~

**回译**　从零开始，至第五百步为二倍步数。接下来二百五十步每次加四，到两千后第一步加六。

**范围**　只核对这些步。程序对所有输入另有约定，文本没有说学生心里执行着一段特定程序，也没有断言任意续写同样正确。

**编者另设的条件检验**　把一千以后接写的几步都加四，延长到两千后的一步仍加四。

~~~lean
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2004
~~~

[反例与反证](../arguments/Wittgenstein.lean#L385)　第七百五十步到两千。下一步按明列的分段规则加六，得到两千零六，改写得两千零四。

## 木柴的堆法与交易的做法

### wood

[《数学基础研究札记》第一部 §§149–150，Ts-222 117[2]、118[1]、118[2]](<https://www.wittgensteinnachlass.com/w-rfm-1/>) · [正文第 195 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L195) · [Lean 第 137 行](../arguments/Wittgenstein.lean#L137)

> proportional der Grundfläche

与底面积成比例

设想交易双方以柴堆占地计价，重新摆同一批木柴。

~~~lean
∀ w h : Nat, 0 < w → 1 < h → w * h = (w * h) * 1 ∧ w < w * h
~~~

**回译**　正底面积、高度超过一的整齐柴堆铺成一层，体积未变，所占面积却更大。

**范围**　每一格等量且无空隙。等体积是否应付同价恰是需要了解的交易做法，未列为物理定律。

### floorTiles

[《数学基础研究札记》第七部，Ms-124 113[3]–114[1]](<https://www.wittgensteinnachlass.com/w-rfm-7/>) · [正文第 197 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L197) · [Lean 第 146 行](../arguments/Wittgenstein.lean#L146)

> Bring 15 × 18 Platten

拿十五乘十八块板来

一条命令可以引发乘算、点数，等式本身未必说出口。

~~~lean
rect 15 18 = 270 ∧ rect 18 15 = 270 ∧ ∃ i j, rect i j = 270 ∧ i ≠ 15 ∧ i ≠ 18
~~~

**回译**　两边相乘得二百七十，换序也如此，另有不同边长也给出同一数量。

**范围**　数量相同没有给出原地面形状，也不能担保现场量准、无损耗或铺得合适。

## 对角列的逐行差异与证明的可综观性

### escape

[《数学基础研究札记》第二部 §§7–9，Ms-117 100[4]–102[1]](<https://www.wittgensteinnachlass.com/w-rfm-2/>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L205) · [Lean 第 276 行](../arguments/Wittgenstein.lean#L276)

> ausweichen

逐一避开

本章用两种符号排一张表，拆开算法按哪一位避开哪一行。

~~~lean
∀ A : Nat → Nat → Bool, ∀ i, evade A i ≠ A i i ∧ evade A ≠ A i
~~~

**回译**　给定整张表，取第 i 行第 i 格的反值为新列的第 i 项。对任一指定行，就在这一位不合，整列也不等于该行。

**范围**　用符号序列免去实数小数展开的双重表示。已假定各行各位都有给定的值，不涉及如何教人辨认一条新算规。

### unfinished

[《数学基础研究札记》第二部 §9，Ms-117 101[3]–102[1]](<https://www.wittgensteinnachlass.com/w-rfm-2/>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L207) · [Lean 第 284 行](../arguments/Wittgenstein.lean#L284)

> nie ein

始终追不上

用一个例子查每逢给定一行就能避开，与在有限步内已见所有差异的距离。

~~~lean
∃ A : Nat → Nat → Bool, (∀ r, evade A ≠ A r) ∧ ∀ n, ∃ j, n ≤ j ∧ ∀ k, k < n → evade A k = A j k
~~~

**回译**　有一张表，对角改写的列不同于任何一行。每次只读有限开头，总还有一行前面这几位全同。

**范围**　两句由同一张表实现。把原例迟到的差异改成共同前缀，未把前缀不足误作对数学结论的否定。

### visible

[《数学基础研究札记》第三部 §2，Ms-122 6v[3]–7v[2]，1939 年 10 月 27 日起](<https://www.wittgensteinnachlass.com/w-rfm-3/>) · [正文第 209 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L209) · [Lean 第 291 行](../arguments/Wittgenstein.lean#L291)

> Veränderung der Notation

改变记法

比较改变记法后还能否按原样复得，以及人能否从头到尾看明白。

~~~lean
∀ {X Y : Type} (write : X → Y) (read : Y → X), (∀ x, read (write x) = x) → ∀ x z, write x = write z → x = z
~~~

**回译**　若依新写法都能照原样复得，两份不同的推演不会被写成同一份新稿。

**范围**　只保证无损，连表达变短也不担保。原段对可综观性的要求以及简写如何参加计算仍须另问。

## 痛、日记和盒子

### diary

[《哲学研究》§270，E 与压力计](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>) · [正文第 217 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L217) · [Lean 第 119 行](../arguments/Wittgenstein.lean#L119)

> daß mein Blutdruck steigt

我的血压上升

给先前日记增添实际用法，检验说自己认对感觉在此处起什么作用。

~~~lean
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∃ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

**回译**　至少记过一次，且每次记录都有血压上升。给这批记录另添一栏，次次标成「认对」或次次标成「认错」，血压上升的记录都还在。

**范围**　没有另给重认标记与血压的约束。没有由记录推出全部上升都被觉察，更没有判定记录者实际认错。

**编者另设的条件检验**　由记录总与血压上升相符，认定任何与记录相容的认对标记都只能是成功。

~~~lean
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∀ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

[反例与反证](../arguments/Wittgenstein.lean#L391)　只记一天，这天血压升高。认对标记可以取恒假，记录同血压仍旧相合。

### boxes

[《哲学研究》§293，盒中甲虫](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=170>) · [正文第 219 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L219) · [Lean 第 129 行](../arguments/Wittgenstein.lean#L129)

> die Schachtel könnte auch leer sein

盒子也可以是空的

假定盒中物无论怎样换，所查的游戏都不受影响。

~~~lean
∀ {I B A Y : Type} (g : (I → Option B) → A → Y), (∀ u v a, g u a = g v a) → ∃ f : A → Y, (∀ u a, g u a = f a) ∧ ∀ h : A → Y, (∀ u a, g u a = h a) → ∀ a, h a = f a
~~~

**回译**　若改变所有人的盒中物都不改玩法，就有唯一的逐项结果函数可以略去整栏盒内资料。

**范围**　不变性是前提。允许空盒只为了给出一个代表。不能反推人没有感觉，也不等于所有谈感觉的场合都满足前提。

## 等候、意向和看出图形的另一面

### signal

[《纸条集》§§53–57](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=20>) · [正文第 227 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L227) · [Lean 第 306 行](../arguments/Wittgenstein.lean#L306)

> Erwartung eines Signals

期待一个信号

把旁人所见的烦躁与所等的信号分开记录，检验只凭前一项辨认后一项的条件。

~~~lean
∃ symptom target : Bool → Bool, symptom true = symptom false ∧ target true ≠ target false ∧ ¬ ∃ test : Bool → Bool → Prop, ∀ w s, test (symptom w) s ↔ s = target w
~~~

**回译**　两次所记录的表现相同，所等的信号不同，便没有只看这种表现就能对每个信号判定是否所等的办法。

**范围**　表现特指抽掉说话、前史和反应后的一个症候。未推出期待必定是一件旁人看不到的事。

### phrase

[《哲学研究》§§527、531–534](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=241>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L229) · [Lean 第 298 行](../arguments/Wittgenstein.lean#L298)

> in diesen Stellungen

在这些位置上

传达同一消息可以换句话说。诗句的读法还涉及这些词的排列和声调。

~~~lean
∃ sense : Bool → Nat, ∃ delivery : Bool → Bool, sense true = sense false ∧ delivery true ≠ delivery false ∧ ¬ ∃ f : Nat → Bool, ∀ a, f (sense a) = delivery a
~~~

**回译**　可以给两种说法记下同一消息和不同的诵读方式。在这个例子里，没有一个函数能单凭消息逐一还原两种说法各自的读法。

**范围**　消息和诵读是本文挑的一对记录。§532 说，作者宁可把这些用法合看作「理解」的意义。

## 白色、透明和图中的亮度

### sky

[《关于颜色的札记》I §§1–2，参 III §§131–132](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=6>) · [正文第 237 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L237) · [Lean 第 319 行](../arguments/Wittgenstein.lean#L319)

> heller als

比它亮

调色板与画里天空、白纸之间的比较。

~~~lean
∃ rank seen : Paint → Nat, rank Paint.blue < rank Paint.white ∧ seen Paint.white < seen Paint.blue ∧ ¬ ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧ (∀ c, seen c = f (rank c))
~~~

**回译**　可有两套亮度次序，一套白比蓝亮，另一套蓝比白亮。没有一条保序的数值换算能从第一套得到第二套中每个颜色的亮度。

**范围**　以数表表现次序，未把句中用法差异化成某个测光仪的读数差。

### glass

[《关于颜色的札记》III §§136–138，参 I §§25、47](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=53>) · [正文第 241 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L241) · [Lean 第 335 行](../arguments/Wittgenstein.lean#L335)

> Töne von Grau

深浅不同的灰

设想透过一种介质，彩色消去，黑白图样不变。

~~~lean
(∀ c : Paint, c = Paint.white ∨ c = Paint.black → wash c = c) ∧ (∀ c, wash c = Paint.white ∨ wash c = Paint.black ∨ wash c = Paint.grey) ∧ (∃ c, wash c ≠ c)
~~~

**回译**　一张四色表可以保持纯白、纯黑两项不动，让所有输出都只剩黑白灰，并有一项真的改变。

**范围**　表中蓝转灰。满足这些要求尚不足以给滤片起名「透明的白」，也没有演示实际光路。

### contextLevels

[《关于颜色的札记》I §49](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=15>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L243) · [Lean 第 344 行](../arguments/Wittgenstein.lean#L344)

> schlechter Beleuchtung

照明不佳

换照明和换表面都可能留下一样的局部记录。

~~~lean
∀ n : Nat, 0 < n → ∃ w g light dim : Nat, g < w ∧ dim < light ∧ g * light = w * dim ∧ g = n ∧ 0 < dim
~~~

**回译**　给定一个正灰度，可选更高的白度与两档正照明，使灰乘强光与白乘弱光相等。

**范围**　用乘积是本文设的简化读数。段落所关心的是同色这个说法依上下文可以怎样变化。

## 确信、查证和门轴

### report

[《论确实性》§§341–345，问颜色](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=67>) · [正文第 249 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L249) · [Lean 第 152 行](../arguments/Wittgenstein.lean#L152)

> ob der Angeredete Deutsch versteht

对方是否懂德语

把为获知颜色而提问所暂且不疑的条件之一分出来。

~~~lean
(∀ s : Bool → Bool, (∀ a b, s a = s b → a = b) → ∀ t a b, s a = t → s b = t → a = b) ∧ ∃ a b : Bool, id a = (!b) ∧ a ≠ b
~~~

**回译**　用同一套一一可辨的二色报告规则，同一句答语只合一种颜色。若可换成对调编码，同句也能配不同色。

**范围**　共享词义只模拟一项条件，另假定作答照实。记忆、诚实及为何会查问这些条件没有化成永不变的公理。

### sleeping

[《论确实性》§676，PDF 第 135–136 页](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=136>) · [正文第 253 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L253) · [Lean 第 350 行](../arguments/Wittgenstein.lean#L350)

> im Traum

在梦里

把一句话发出了、外面正有此事，与说者作了一次报告分列。

~~~lean
∃ wet says reports : Bool → Prop, (∀ w, wet w ↔ says w) ∧ wet true ∧ wet false ∧ reports true ∧ ¬ reports false ∧ ¬ ∃ judge : Prop → Prop → Prop, ∀ w, judge (wet w) (says w) ↔ reports w
~~~

**回译**　两次都下雨也都发出了那句话，只把一次算作报告。存在这样的解释，使任何仅凭是否下雨和有无发声的检验都不能恢复报告之别。

**范围**　区分报告与梦呓是这个模型的设定。§676 以梦中说「下雨了」而恰好有雨来比梦中说「我在做梦」，认为两者同样谈不上说得对。另配一次清醒时的报告是本例的做法。
