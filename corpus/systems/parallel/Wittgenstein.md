# 维特根斯坦　逐项对读与反例

[回到本章](../Wittgenstein.md) · [总目](../README.md) · [定义与证明](../arguments/Wittgenstein.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 评科菲与《逻辑笔记》中的命题形式

### shelf

[1913 年 3 月 6 日评科菲《逻辑科学》，指原书第一卷第 48 页的一项，书评电子本 PDF 第 6 页](<https://books.wittgensteinproject.org/pdf/english/Review%20of%20P.%20Coffey%2C%20%E2%80%9CThe%20Science%20of%20Logic%E2%80%9D.pdf#page=6>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L17) · [Lean 第 266 行](../arguments/Wittgenstein.lean#L266)

> standing in certain spatial relations to one another

彼此处在一定的空间关系中

评科菲谈类与复合物。人之为人类中的一个成员，不取决于他与旁人怎样相处。书成为图书馆的部分却要彼此有一定空间关系。

~~~lean
∀ {Arrangement Book : Type} (has : Arrangement → Book → Prop) (library arranged : Arrangement → Prop), (∀ a, library a → arranged a) → ∀ (x y : Arrangement), (∀ b, has x b ↔ has y b) → library x → ¬ arranged y → (¬ library y ∧ ¬ ∃ f : (Book → Prop) → Prop, ∀ a, library a ↔ f (has a))
~~~

**回译**　设书保持某种空间关系是构成图书馆的必要条件。两处有完全相同的书，若第一处构成图书馆而第二处缺了这种关系，第二处便不构成图书馆。单凭有哪些书，也就无法判定这件事。

**范围**　两处的安排是把必要条件展开来读。书评只说需要一定的空间关系，未指明哪一种摆法能构成图书馆。

### poles

[《逻辑笔记》1913，PDF 第 6 页，参第 18 页的双重否定](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=6>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L21) · [Lean 第 286 行](../arguments/Wittgenstein.lean#L286)

> two poles

两极

《逻辑笔记》把命题为真、为假两种情形所构成的两极叫作命题的 sense。懂得它的 sense 时可以还不知道究竟哪一极合于实情。

~~~lean
∀ {W : Type} (p : W → Mark) (x y : W), (distinction (fun w => opposite (p w)) x y ↔ distinction p x y) ∧ p x ≠ opposite (p x) ∧ (fun w => opposite (opposite (p w))) = p
~~~

**回译**　任取两种情形，否定句能用真假分开它们，恰在原句也能分开它们时。就任一情形看，否定取得相反的一极。再否定一次，各处都回到原来的极。

**范围**　这里只演算真假两极的配属。笔记说 p 和非 p 有同一个 meaning，又在讲 a、b 记法时说明双重否定和 p 是同一符号。

### discriminate

[《逻辑笔记》，谈 a、b 记法，PDF 第 18 页](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=18>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L23) · [Lean 第 297 行](../arguments/Wittgenstein.lean#L297)

> generate new discriminations

产生新的区分

给定 n 个命题，每个命题取一极。每一种这样的搭配再配上一个输出极，便有了 a、b 记法所写的函数。

~~~lean
∀ {W : Type} (n : Nat) (p : Fin n → W → Mark) (x y : W), (∃ table : (Fin n → Mark) → Mark, distinction (fun w => table (fun i => p i w)) x y) ↔ ∃ i, distinction (p i) x y
~~~

**回译**　对两种给定的情形，能找到一个这样的函数把二者分开，当且仅当有一个自项已经能把它们分开。

**范围**　每个自项都同值，整行输入就相同。反过来，只取那一项的极作输出便已足够。这说明原有区分能否保留。析取等运算还可使不同的输入行得到同一输出。

## 用记号的重复与区别表示同一和差异

### shared

[《逻辑哲学论》5.5302，参《数学原理》第一卷第 176–177 页 ✸13·01、✸13·101](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L155) · [Lean 第 366 行](../arguments/Wittgenstein.lean#L366)

> alle Eigenschaften gemeinsam

一切性质都共同具有

5.5302 说，哪怕「两个对象具有一切相同的性质」从未说对，这句话仍有意义。这里依《数学原理》第一卷 ✸13·01 的传递条件读维特根斯坦对同一定义的批评。

~~~lean
∀ {A P H : Type} (pred : P → A → Prop) (higher : H → A → Prop) (a b : A), ((∀ p, pred p a ↔ pred p b) ↔ (PMEqual pred a b ∧ PMEqual pred b a)) ∧ (¬ PMEqual pred a b → ¬ ∀ p, pred p a ↔ pred p b) ∧ ((∀ q, ∃ p, ∀ x, higher q x ↔ pred p x) → PMEqual pred a b → ∀ q, higher q a → higher q b)
~~~

**回译**　在所取的谓词性函数范围内，a 和 b 逐项同具或同缺，恰好等于从 a 到 b 和从 b 到 a 的传递都成立。若用前一传递的否定表示相异，就不能又使它们逐项相合。若每一高阶性质都有外延相同的谓词性函数作代表，从 a 到 b 的传递也适用于这些高阶性质。

**范围**　前两步只用所列函数的范围。末步另加《数学原理》✸13·101 所用的可化归条件。能否同真与一句话是否有意义要分别看。

### diagonal

[《逻辑哲学论》5.532](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L157) · [Lean 第 315 行](../arguments/Wittgenstein.lean#L315)

> statt des Russell’schen

替换罗素的写法

5.532 的新记法让不同变项代表不同对象。括号里说，用新记法转写罗素容许两处同值的二元存在句，就得再写出同一个变项占两处的情形。

~~~lean
∀ {X : Type} (F : X → X → Prop), (∃ a b, F a b) ↔ twoPlaces F ∨ ∃ c, F c c
~~~

**回译**　有 x 和 y 满足关系 r，容许两处同值，恰好等于有两个不同的对象满足 r，或有某个对象同自身满足 r。

**范围**　用 Lean 的不等号标明新记法中不同变项的取值约定。证明按取值相同和不同分别处理，再把两种取值都交回原句。

### onePlace

[《逻辑哲学论》5.532，第一例及括号内的改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L157) · [Lean 第 326 行](../arguments/Wittgenstein.lean#L326)

> f (x, x)

同一个变项占两处

5.532 先把「有 x 和 y 满足关系 f 而且 x 等于 y」改写为只有一个存在量词的句子，随后又在括号内用到这个分句。

~~~lean
∀ {A : Type} (r : A → A → Prop), ((∃ x y, r x y ∧ x = y) ↔ ∃ x, r x x) ∧ (((∃ x y, r x y) ∧ ¬ twoPlaces r) ↔ ((∃ x, r x x) ∧ ¬ twoPlaces r))
~~~

**回译**　存在满足关系而取值相等的一对，等价于有一个对象同自身满足该关系。在没有互异的一对满足关系时，容许重复取值的存在句也恰好由这一项成立。

**范围**　第一步替换相等的取值。第二步沿用上一条给出的两个分句，排除异值的一项。没有规定一共只能有几个对象。

### noneOrJust

[《逻辑哲学论》5.5321，前一改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L159) · [Lean 第 341 行](../arguments/Wittgenstein.lean#L341)

> (∃x) . fx. ⊃ .fa

若有满足条件的，a 就满足条件

5.5321 先改写「凡满足 f 的都是 a」。按书中的点号，前一部分是条件句，排除两个不同满足者的分句与它合取。

~~~lean
∀ {X : Type} (P : X → Prop) (c : X), (∀ x, P x → x = c) ↔ (((∃ x, P x) → P c) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

**回译**　凡满足条件的都是 a，恰好等于若有满足者则 a 满足，而且没有两个不同的对象都满足。

**范围**　即使没有对象满足条件，两个分句也都成立。反向推导中，任一满足者的存在保证 a 也满足，若它有别于 a，便与后一分句冲突。

### exactlyOne

[《逻辑哲学论》5.5321，后一改写](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L159) · [Lean 第 351 行](../arguments/Wittgenstein.lean#L351)

> nur Ein x

只有一个 x

5.5321 紧接着写「只有一个 x 满足 f」。这回「有满足者」已经单独断言出来。

~~~lean
∀ {X : Type} (P : X → Prop), (∃ c, P c ∧ ∀ z, P z → z = c) ↔ ((∃ x, P x) ∧ ¬ twoPlaces (fun x y => P x ∧ P y))
~~~

**回译**　恰有一个对象满足条件，等价于至少有一个满足，而且找不到两个不同的满足者。

**范围**　取已经知道存在的满足者，借前一改写得到凡满足者都是它。空外延不能满足这次的存在条件。

## 四维空间里的手套

### glove

[《逻辑哲学论》6.36111，1922 年德文第 178 页，扫描 PDF 第 181 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=181>) · [正文第 285 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L285) · [Lean 第 667 行](../arguments/Wittgenstein.lean#L667)

> Den rechten Handschuh

右手套

给线段两端画上不同记号，离开直线到平面里转动就能把两端都对上。维特根斯坦接着说，要能在四维空间翻转右手套，就可以把它戴到左手上。

~~~lean
(∀ p q : Point4, distance4 (turn4 p) (turn4 q) = distance4 p q) ∧ (∀ x y z : Int, turn4 (turn4 (x,y,z,0)) = (x,y,-z,0) ∧ (z ≠ 0 → (turn4 (x,y,z,0)).2.2.2 ≠ 0))
~~~

**回译**　在第三、第四坐标构成的平面里转四分之一周，整点间的距离平方不变。原空间的点转两次回到原空间，第三个坐标变号。初始第三坐标非零的点转完第一回已在原空间之外。

**范围**　演算取整数坐标，核对两次转动的结果。增加一个维度使相应的标志可以重合，这是原文从线段转到手套时保留的联系。

## 伦理判断、世界的存在与信仰

### routes

[〈伦理学讲演〉英文本，往格兰切斯特的路，电子本 PDF 第 8 页](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=8>) · [正文第 327 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L327) · [Lean 第 51 行](../arguments/Wittgenstein.lean#L51)

> in the shortest time

所花时间最短

给出目的地，再加上想尽快到达这个条件，便能把「该走这条路」说成关于路程所需时间的陈述。

~~~lean
∀ {Road Time : Type} (leads : Road → Prop) (duration : Road → Time) (sooner : Time → Time → Prop), (∀ x y, x = y ∨ sooner x y ∨ sooner y x) → (∀ x y, sooner x y → ¬ sooner y x) → ∀ (r : Road), Quickest leads duration sooner r ↔ leads r ∧ ¬ ∃ q, leads q ∧ sooner (duration q) (duration r)
~~~

**回译**　设各条路的用时能分出长短或相等，短于的关系不能倒过来同时成立。那么一条路能到目的地且用时不多于其他可行路线，恰好等于这条路能到，且没有一条可行路线用时更少。

**范围**　可以并列最快。讲演只在相对的价值判断中作这样的改写。讲到绝对正确的路时，连人是否愿意走它也成了要说明的事。

## 原子命题的形式与不同程度之间的排斥

### twice

[〈逻辑形式略论〉1929，167–168 页](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L347) · [Lean 第 6 行](../arguments/Wittgenstein.lean#L6)

> E(b) & E(b)

把同一句亮度断定合取两次

原文先照口袋里钱和钥匙的清单试析程度。要从一个亮度单位得到两个，试把同一句 E(b) 写两次，又试把两个单位分别叫作 b′ 和 b″。

~~~lean
∀ {E : Type} (one two first second : E → Prop), (∀ e, two e → ¬ one e) → (∃ e, two e) → ((∀ e, (one e ∧ one e) ↔ one e) ∧ ¬ (∀ e, two e ↔ one e ∧ one e) ∧ ((∀ e, two e ↔ first e ∧ second e) → (∀ e, one e → first e ∨ second e) → ∀ e, one e → (first e ∧ ¬ second e) ∨ (second e ∧ ¬ first e)))
~~~

**回译**　若确有亮度为两个单位的情形，且此时不能恰为一个单位，则把一单位的断言同自身合取只得到原断言，无法表示两单位。若两单位改由 b′ 和 b″ 同在来表示，一单位时又须有其中之一，就得分成只有前者和只有后者两种情形。

**范围**　最后一项写出另起两个名字带来的分别。维特根斯坦认为，对一单位的亮度追问究竟具有哪一个单位很荒唐。

### rows

[〈逻辑形式略论〉168–171 页，RPT 与 BPT](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>) · [正文第 351 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L351) · [Lean 第 26 行](../arguments/Wittgenstein.lean#L26)

> The true possibilities

真正容许的可能情形

RPT 和 BPT 各在同一时刻 T 给视野中的同一位置 P 指派颜色。维特根斯坦先删去两者同真的整行，随后解释为什么把合取的值写成假还没有删去这项组合。

~~~lean
∀ {Case Colour : Type} (atPT : Case → Colour) (r b : Colour), r ≠ b → (∃ w, atPT w = r) → (∃ w, atPT w = b) → (∃ w, atPT w ≠ r ∧ atPT w ≠ b) → ∀ (u v : Mark), (∃ w, Answers u (atPT w = r) ∧ Answers v (atPT w = b)) ↔ (u = .T ∧ v = .F) ∨ (u = .F ∧ v = .T) ∨ (u = .F ∧ v = .F)
~~~

**回译**　设一处此刻只能取一种颜色，红和蓝有别，能有红、能有蓝、也能两色皆非。可实现的真假组合恰有红真蓝假、红假蓝真、红假蓝假三行。

**范围**　这里用红、蓝来读原文的 R 和 B。单一的颜色取值已含原文所谓只有一个空位这层意思。三项存在条件保证余下三行都能实现。RPT 里的 T 表时刻，真值表里的 T 表真。

## 《小学词典》的选词、排词和独立订正

### school

[《小学词典》序言稿 Ts-205，PDF 第 6–7 页，交换作业本](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=7>) · [正文第 361 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L361) · [Lean 第 409 行](../arguments/Wittgenstein.lean#L409)

> gegenseitige Verbesserung

互相批改

维特根斯坦希望学生自己查词典改作文。把本子互换以后，教师从 A 的作业中也会看到 B 的本领。接着他评论说，要由此看出全班水平，得让每个学生改其余所有人的作业。

~~~lean
∀ {P : Type} (checks : P → P → Prop) (a b : P), a ≠ b → checks b a → (¬ (∀ q, Contributors checks a q → q = a) ∧ (AllPeers checks ↔ ∀ p q, Contributors checks p q) ∧ ((∀ c, checks c a → c = b) → (∃ c, c ≠ a ∧ c ≠ b) → ¬ AllPeers checks))
~~~

**回译**　把作者和参与批改的同学都计入。B 参与了 A 的卷子，便不能说参加者只有 A。每人批改其余所有人的作业，恰好等于每份卷子都有全班参与。若 A 的卷子只交 B 批改，班里还有别的同学，就没有做到这一点。

**范围**　只追溯各份作业经手的人。全班互改是序言为那个说法提出的必要条件。作者随即说他关心每个孩子的拼写。

### dictionary

[《小学词典》序言稿 Ts-205，PDF 第 10–11 页。参同一电子本 PDF 第 20 页的词表](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=11>) · [正文第 369 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L369) · [Lean 第 392 行](../arguments/Wittgenstein.lean#L392)

> das Alter

年龄

严格按字母排，Altar 把 alt 和 Alter 隔开了。同族词若一概收入 alt 项，Altertum 和 altertümlich 就会越过 Altar。序言给出三组排法，可以和词典正文核对。

~~~lean
Selection = Proposed ∧ Selection.join ≠ Alphabetic ∧ Selection.join ≠ Together ∧ (∀ w, w ∈ Selection.join ↔ w ∈ Alphabetic)
~~~

**回译**　从原词表那几行摘出这五个词，留下三组。alt 和 Alter 同组，Altar 单列，Altertum 和 altertümlich 同组。顺次读下来的次序与纯按字母、纯按词族都不同，五个词和原来的字母表逐一相合。

**范围**　比较时略去冠词。实表在 Altar 和 Altertum 之间还列 alterieren，词条内也有屈折形式和其他派生词。先保留这些项目，再筛出序言的五词。

## 弗雷泽对仪式的解释和材料的排列

### rain

[《评弗雷泽〈金枝〉》第一部分，求雨段](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=8>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L379) · [Lean 第 429 行](../arguments/Wittgenstein.lean#L429)

> ohnehin früher oder später regnet

横竖迟早会下雨

按维特根斯坦的转述，弗雷泽以祈雨迟早显得灵验说明巫术中的错误何以难以发现。维特根斯坦反问，人们怎么没有早些想到，横竖迟早会下雨？

~~~lean
∀ {Time : Type} (later : Time → Time → Prop) (wet spell : Time → Prop), ((∀ t, ∃ u, later t u ∧ wet u) ↔ ∀ dates, FollowedByRain later wet dates) ∧ ((∀ t, ∃ u, later t u ∧ wet u) → FollowedByRain later wet spell)
~~~

**回译**　从任何时刻往后都能等到雨，等价于任取一组日子，从其中每一天往后都能等到雨。这样看来，专取施咒求雨的日子也会得到同一结果。

**范围**　正向把等待的起点换成选出的日子。反向可单取任何一天。这里没有限定多久之内要见雨。维特根斯坦还谈到在什么情况下，指出错误足以让人放弃一种习俗。

### intermediates

[《评弗雷泽〈金枝〉》第一部分，PDF 第 17 页，圆形与椭圆。参《哲学研究》§122](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=17>) · [正文第 385 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L385) · [Lean 第 443 行](../arguments/Wittgenstein.lean#L443)

> Kreisform zur Ellipse

圆形和椭圆的关系

把椭圆渐渐变成圆，使人看见两种形状的内在联系。维特根斯坦用它说明，补出一个假想的中间环节可以帮助人看出形式联系。

~~~lean
∀ {P L : Type} [_addition : Add L] [_order : LE L] (d : P → P → L), (∀ a b, d a b = d b a) → (∀ a b c, d a b ≤ d a c + d c b) → (∀ a b c : L, (a + b) + c = a + (b + c)) → (∀ a b c : L, b ≤ c → a + b ≤ a + c) → (∀ a b : L, a + a = b + b → a = b) → ∀ (f : P) (r : L), (∀ g x, Oval d f g r x → d x f + d x f ≤ (r + r) + d f g ∧ r + r ≤ (d x f + d x f) + d f g) ∧ (∀ x, Oval d f f r x ↔ d x f = r)
~~~

**回译**　取两个焦点。椭圆上每一点到两焦点的距离之和都是半长轴的两倍。到第一焦点的距离加倍后，与这个和相差至多一个焦距。焦点重合时，曲线上的点恰是到该点距离等于半长轴的点。

**范围**　焦点画法由这里补出。两个方向的界来自距离的对称和三角不等式。焦点合一用到倍加后相等即可消去倍加。这里只说明所画图形的关系，原文特意排除了对某个椭圆实际来历的断言。

## 意义的解释与指示的用法

### slabs

[《棕皮书》第一部，语言练习 2，Ts-310 规范化本 PDF 第 9 页](<https://books.wittgensteinproject.org/pdf/english/Brown%20Book.pdf#page=9>) · [正文第 397 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L397) · [Lean 第 91 行](../arguments/Wittgenstein.lean#L91)

> Five slabs!

五块板！

助手学会背诵从一到十的数词。接到「五块板！」的命令，助手到放板的地方，一边从一数到五，一边每说一个数词就取一块板。

~~~lean
∀ {Stone : Type} (slab : Stone → Prop) (n : Nat) (items : List Stone), CountOut slab n items → items.length = n ∧ (∀ s, s ∈ items → slab s) ∧ (∀ k, (SayAndTake k items).map Prod.fst = Numerals k n ∧ (SayAndTake k items).map Prod.snd = items ∧ NoDoubleCount (SayAndTake k items)) ∧ (n = 5 → (SayAndTake 1 items).map Prod.fst = [1,2,3,4,5])
~~~

**回译**　照每步另取一块板的办法点出 n 块，清单就有 n 项，每项都是板。按这份清单给每一项配上从指定起点接着说的数词，读出的是连续 n 个数，取物的次序也完整保留，同一块板不会配上两个不同的数词。五块从一数起正是一、二、三、四、五。

**范围**　推导沿取板的步骤进行。推导容许从任意数接续，便于交代中间各步。练习中实际背过的数词止于十。

## 简单成分、命名和描述

### squares

[《哲学研究》§48，PDF 第 45 页的编号和字母串、第 46 页的彩图及两种计数](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=45>) · [正文第 415 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L415) · [Lean 第 137 行](../arguments/Wittgenstein.lean#L137)

> RRSGGGRWW

红红黑、绿绿绿、红白白

§48 让人照编号描述九格图。说图有四个元素还是九个，随即引出对描述本身的同一追问。数的是字母的种类，还是一次次写下的字母？

~~~lean
ColourRows.join = Code ∧ Code.length = 9 ∧ Code.eraseDups = [Tile.R,Tile.S,Tile.G,Tile.W] ∧ Code.eraseDups.length = 4 ∧ (∀ t : Tile, t ∈ Code)
~~~

**回译**　依次连起三行，正得 RRSGGGRWW，共九个字母。每类只保留第一次出现，留下 R、S、G、W 四种。约定的四种字母在此句全都出现。

**范围**　R、S、G、W 依次代表红、黑、绿、白。这里数的是图中实际用到的记号。换到 §49 只报一格时，要看发话的场合才能分清命名和描述。

## 从给两格起名到游戏之间的亲缘

### family

[《哲学研究》§66 末至 §67，PDF 第 59–60 页](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=59>) · [正文第 435 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L435) · [Lean 第 152 行](../arguments/Wittgenstein.lean#L152)

> die einander übergreifen und kreuzen

彼此交叠穿插

从棋盘游戏看到纸牌、球戏和围圈游戏，取胜、技巧、逗乐等相似之处交叠穿插。§67 又借数的种类说出经由别项才发生的亲缘。

~~~lean
∀ {X F : Type} (shows : X → F → Prop) (a b : X), Related shows a b → Related shows b a ∧ (∀ c f, shows b f → shows c f → Related shows a c) ∧ (¬ (∃ f, shows a f ∧ shows b f) → ¬ ∃ f, ∀ x, Related shows a x → shows x f)
~~~

**回译**　两项因共享某一特征而直接相连，或经别项间接相连，便可以反向追溯。末项和新项又有相似，联系就能延伸。若已相连的两端没有一项共同特征，则与起点相连的项也不可能全具备同一特征。

**范围**　这里只把已看出的相似之处接续起来。两端没有共同特征是最后一步的条件。§67 还专门答复了把所有相似处的析取再叫作一项共同特征的说法。

## 从接写数列到遵守规则

### pupil

[《哲学研究》§185，接写数列](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>) · [正文第 451 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L451) · [Lean 第 174 行](../arguments/Wittgenstein.lean#L174)

> 1000, 1004, 1008, 1012

一千、一千零四、一千零八、一千零一十二。

练习和抽查都在一千以内。学生写出这一串数，觉得还在照老样子做。维特根斯坦说，可以把学生听懂「加二」的方式同我们听懂一条分段口令的方式相比。

~~~lean
∀ (step : Nat → Nat), (∀ n, n < 1000 → step n = n+2) → (∀ n, 1000 ≤ n → n < 2000 → step n = n+4) → (∀ k, 2*k ≤ 1000 → Run step k = 2*k) ∧ Run step 500 = 1000 ∧ Run step 501 = 1004 ∧ Run step 502 = 1008 ∧ Run step 503 = 1012 ∧ Run step 501 ≠ 1002
~~~

**回译**　照比较所用的口令，从零开始，一千以前每步加二，一千至不足两千时加四。两倍步数不超过一千时，所写的数总是步数的两倍。第五百步写一千，随后三步写一千零四、一千零八、一千零一十二。第一步续答便同通常应写的一千零二有别。

**范围**　按此口令算到书上实际列出的三个续答。作者还提到再往后加六。学生自己只说他以为就应当这样写。

**编者另设的条件检验**　把每步加二的核对范围延到一千零二，跨过练习止于一千的界线。

~~~lean
∀ (step : Nat → Nat), (∀ n, n < 1000 → step n = n+2) → (∀ n, 1000 ≤ n → n < 2000 → step n = n+4) → (∀ k, 2*k ≤ 1002 → Run step k = 2*k) ∧ Run step 500 = 1000 ∧ Run step 501 = 1004 ∧ Run step 502 = 1008 ∧ Run step 503 = 1012 ∧ Run step 501 ≠ 1002
~~~

[反例与反证](../arguments/Wittgenstein.lean#L686)　按维特根斯坦用来比较的分段口令，从零走五百步写到一千。下一步加四，写一千零四。「加二」通常要求的一千零二恰在此处落空。

## 公式怎样决定下一步，计算怎样用于交易

### wood

[《数学基础研究札记》第一部 §§149–150，Ts-222 117[2]、118[1]、118[2]](<https://www.wittgensteinnachlass.com/w-rfm-1/>) · [正文第 475 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L475) · [Lean 第 223 行](../arguments/Wittgenstein.lean#L223)

> proportional der Grundfläche

与底面积成比例

买主想用同一批柴的两种堆法让卖主看出差别。木柴摊开，照占地面积收费的人仍可说，如今柴多了，理当多付。

~~~lean
∀ {Stack Log : Type} (contains : Stack → Log → Prop) (wider dearer : Stack → Stack → Prop), (∀ x y, wider x y → dearer x y) → (∀ x y, dearer x y → ¬ dearer y x) → ∀ (before after : Stack), (∀ l, contains before l ↔ contains after l) → wider after before → (dearer after before ∧ ¬ dearer before after ∧ ¬ ∃ more : (Log → Prop) → (Log → Prop) → Prop, ∀ x y, dearer x y ↔ more (contains x) (contains y))
~~~

**回译**　若占地较广就较贵，较贵的一方不可能同时较便宜，把同一批柴摊得更开便要多付。前后较贵的次序不能倒过来。若只按两堆各有哪些柴来排价钱高低，两次输入相同，无法得到这个次序。

**范围**　书中按底面积成比例付钱，证明只用到面积增大时价钱也升高。每根柴各自计入，前后保留的是同一批实物。

### floorTiles

[《数学基础研究札记》第七部，Ms-124 113[3]–114[1]](<https://www.wittgensteinnachlass.com/w-rfm-7/>) · [正文第 477 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L477) · [Lean 第 243 行](../arguments/Wittgenstein.lean#L243)

> Bring 15 × 18 Platten

拿十五乘十八块板来

建筑者量过长宽，发出带乘号的命令。助手受过训练，依乘积逐块点出所需的板。手稿特意说「15 × 18 = 270」这句话可以一直没有说出口。

~~~lean
∀ {Stone : Type} (slab : Stone → Prop) (items : List Stone), CountOut slab (15 * 18) items → items.length = 270 ∧ (∀ s, s ∈ items → slab s)
~~~

**回译**　照十五乘十八所得的数目，每步另取一块板，点出的清单恰有二百七十项，每一项都是板。

**范围**　沿用《棕皮书》练习里每步取一块的部分。这里用的是点出的块数，口里是否报数、是否说出等式都未列作前提。

## 对角法所得的数与证明的可综观性

### escape

[《数学基础研究札记》第二部 §§7–9，Ms-117 100[4]–102[1]](<https://www.wittgensteinnachlass.com/w-rfm-2/>) · [正文第 495 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L495) · [Lean 第 468 行](../arguments/Wittgenstein.lean#L468)

> ausweichen

逐一避开

§8 把对角法说成教人在一次展开中逐一避开各行。§9 说在对角位上加一或减一。这里把这项操作写出来。

~~~lean
∀ (rows : Nat → Nat → Digit) (out : Nat → Digit), (∀ i, Change (rows i i) (out i)) → ∀ i, out i ≠ rows i i ∧ out ≠ rows i
~~~

**回译**　把每一位看成一个十进数字。若新列的第 i 位由第 i 行第 i 位加一或减一而来，则这一位和原位有别，因而新列不同于第 i 行。对每一行都如此。

**范围**　加减后须仍为十进数字。这里逐位比较的是展开式。断定两个展开式表示不同的数，还得处理同一个数有不同展开式的情形。

### unfinished

[《数学基础研究札记》第二部 §9，Ms-117 101[3]–102[1]，推迟加减的决定](<https://www.wittgensteinnachlass.com/w-rfm-2/>) · [正文第 499 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L499) · [Lean 第 483 行](../arguments/Wittgenstein.lean#L483)

> die Entwicklung der andern Reihen nie ein

始终追不上其余各列的展开

§9 设想，原来的行要再往后展开几位，才能决定对角位加一还是减一。对角列每碰到一行都能避开它，原列的展开却总还在前面。

~~~lean
∀ (rows : Nat → Nat → Digit) (out : Nat → Digit), (∀ i, Change (rows i i) (out i)) → ∀ (needs : Nat → Nat), (∀ i, i < needs i) → (∀ k, ∃ n, ∀ i, i ≤ k → Reached needs rows out n i) ∧ (∀ n, ∃ i, i ≤ n ∧ ¬ Reached needs rows out n i) ∧ (∀ i, out ≠ rows i)
~~~

**回译**　设每个对角位都有一个须等到的较后位置。任取开头有限多行，总有一步能把这些行的差别全部核出。可是任取算到的一步，当时已经排到的行中又有一行仍未到核对的时候。依给出的改位规则，新列仍和每一行有别。

**范围**　有限多行所须等到的位置可取其中最晚的。反过来，算到哪一位就看同号的行，它还需要后面的位。这里分别写出按规则推得的差别与逐位动手时已经查到的差别。

### visible

[《数学基础研究札记》第三部 §§1–2，Ms-122 5r[2]–7v[2]，1939 年 10 月 25 日、27 日](<https://www.wittgensteinnachlass.com/w-rfm-3/>) · [正文第 503 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L503) · [Lean 第 515 行](../arguments/Wittgenstein.lean#L515)

> was dem Beweise wesentlich ist

对证明来说要紧的部分

§1 允许证明换笔迹、换颜色重写。能可靠地认出两次写下的是同一证明，要看要紧的部分能否准确重现。§2 接着谈记法的变化如何才使证明图式可以综观。

~~~lean
∀ {Page Form Notation : Type} (essential : Page → Form) (record : Page → Notation) (replay : Notation → Page), (∀ p, essential (replay (record p)) = essential p) → (∀ p q, essential p = essential q → record p = record q) → ((∀ p q, record p = record q ↔ essential p = essential q) ∧ (∀ n p, essential (CopyAgain (fun q => replay (record q)) n p) = essential p))
~~~

**回译**　若依记录重写能还原证明的要点，具备相同要点的原稿又得到同一记录，那么两份记录相同恰在两稿要点相同时。按这个办法反复记录、重写任意有限次，要点不变。

**范围**　要点由读者已能认出的图式给出。这个推导只取能否重现一项。改写后是否已经容易综观，定义怎样参与计算，还要读 §§2–3 所举的长式子。

## 疼痛的表达与感觉记号的用法

### diary

[《哲学研究》§270，E 与压力计](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>) · [正文第 523 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L523) · [Lean 第 199 行](../arguments/Wittgenstein.lean#L199)

> daß mein Blutdruck steigt

我的血压上升

§270 接续 §258 的日记。压力计使记日记者发现一种对应，凭感觉就可以报告血压上升。维特根斯坦随即请读者假定，辨认感觉时每次都弄错了。

~~~lean
∀ {D : Type} (occasion entry rise announce : D → Prop), Reliable occasion rise → (∀ d, entry d ↔ occasion d) → (∀ d, announce d ↔ entry d) → (∃ d, entry d) → Reliable announce rise ∧ (∀ recognized : D → Prop, (∀ d, entry d → ¬ recognized d) → (∃ d, announce d ∧ rise d ∧ ¬ recognized d) ∧ ¬ Reliable announce recognized)
~~~

**回译**　把从仪表学到的对应沿用于报告。引起记号 E 的场合总有血压上升，写 E 和据此作报告又同在这些场合，报告就总能说中上升。若至少记过一回，即使每回都算认错，也有说中上升而未认对的一回，报告便不能保证认对了感觉。

**范围**　「认错」暂照原文的假定处理。是否认对在这项用途中毫无影响，作者由此回头说，先前假定的错误本身只是表象。这里把认作该记 E 的场合与认出同一种感觉分开。

**编者另设的条件检验**　把压力计所示的血压上升换成日记里照例写下 E。

~~~lean
∀ {D : Type} (occasion entry rise announce : D → Prop), Reliable occasion entry → (∀ d, entry d ↔ occasion d) → (∀ d, announce d ↔ entry d) → (∃ d, entry d) → Reliable announce rise ∧ (∀ recognized : D → Prop, (∀ d, entry d → ¬ recognized d) → (∃ d, announce d ∧ rise d ∧ ¬ recognized d) ∧ ¬ Reliable announce recognized)
~~~

[反例与反证](../arguments/Wittgenstein.lean#L696)　只留一笔 E。这笔记录和随之作出的报告都照约定发生，血压却没有上升。改动删去了仪表所示的关系，照例落笔这一点仍然满足。

### boxes

[《哲学研究》§293，盒中甲虫](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=170>) · [正文第 531 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L531) · [Lean 第 214 行](../arguments/Wittgenstein.lean#L214)

> die Schachtel könnte auch leer sein

盒子也可以是空的

各人只能看自己的盒子。里面可以各不相同，可以不断变化，盒子甚至可以空着。如果「甲虫」一词仍有用法，盒中那件东西在这里就不参加语言游戏。

~~~lean
∀ {I B A Y : Type} (g : (I → Option B) → A → Y), (∀ u v a, g u a = g v a) → ∃ f : A → Y, (∀ u a, g u a = f a) ∧ ∀ h : A → Y, (∀ u a, g u a = h a) → ∀ a, h a = f a
~~~

**回译**　给定一项玩法。若任意改动各人盒中的内容，余下条件相同时结果始终一样，就可以只从余下条件得到结果。任何这样给结果的办法都逐项相合。

**范围**　取所有盒子都空着的情形作代表。对盒中物的改变无动于衷是证明的前提。仅说各人不能看别人的盒子，还没有给出这个前提。

## 说出思想、期待和意向

### signal

[《纸条集》§§53–57，PDF 第 20–21 页](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=20>) · [正文第 551 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L551) · [Lean 第 559 行](../arguments/Wittgenstein.lean#L559)

> den Gegenstand der Erwartung anzeigt

指明期待的对象

§53 从等爆炸时看着书却读不进去，问到等待相近的信号。「我随时等着一声响」本身就能表达期待，像指针指明所等的事。§§54–56 再看期待与事实怎样相合。

~~~lean
∀ {E F D U : Type} (expected : E → D) (trueOf : F → D → Prop) (expresses : U → E → Prop) (indicates : U → D), (∀ u e, expresses u e → indicates u = expected e) → ((∀ u e f, expresses u e → (Fits expected trueOf e f ↔ trueOf f (indicates u))) ∧ (∀ u v e e', expresses u e → expresses v e' → (expected e ≠ expected e' → indicates u ≠ indicates v) ∧ (indicates u = indicates v → ∀ f, Fits expected trueOf e f ↔ Fits expected trueOf e' f)))
~~~

**回译**　若一句话确在表达这次期待，所指明的就是这次所等的事。事实符合期待，也就是这句话所指明的情形在事实中成立。所等的事有别，表达所指也有别。两次表达所指相同，能满足一次期待的事实也能满足另一次。

**范围**　这里容许同一事实有多种描述。前提是已经认出它是这次期待的表达。§57 的旁观者只看到踱步和后来平静下来的反应，他作的是推测。

## 听懂一段话和看出一个面相

### phrase

[《哲学研究》§§527、531–534](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=241>) · [正文第 559 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L559) · [Lean 第 540 行](../arguments/Wittgenstein.lean#L540)

> in diesen Stellungen

在这些位置上

§531 先说同一思想能换一句话表达，又说到读懂诗时这些词和位置之要紧。§532 把这样的用法合在一起说成自己的理解概念。

~~~lean
∀ {W : Type} (s poem : List W) (sameThought samePoem : List W → Prop), Replaceable sameThought s → (∀ t, samePoem t → ∀ i : Nat, AtWord t i = AtWord poem i) → (∃ t, sameThought t ∧ ∃ i : Nat, AtWord t i ≠ AtWord s i) ∧ ¬ Replaceable samePoem poem
~~~

**回译**　若同一个思想能换一句话说，就有另一种表达，至少有一处所用的词或有无这个词不同。若传达一首诗所表达的东西须合于原来每一处的用词，便找不出另一个词序列来替代。

**范围**　这里把各位置连同句子在哪里结束一并比较。§533 还追问如何引人读懂一首诗或听懂一段主题，§534 又写到断句、重音和听法。

## 白色、透明和图中的亮度

### sky

[《关于颜色的札记》I §§1–2，参 III §§131–132](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=6>) · [正文第 581 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L581) · [Lean 第 579 行](../arguments/Wittgenstein.lean#L579)

> heller als

比它亮

「X 比 Y 亮」可以用来报告物体此刻的明暗，也可以说色调间的关系。I §2 的白纸在画里由蓝天照亮，调色板上却是白色最亮。

~~~lean
∀ {Object Colour : Type} (brighter : Object → Object → Prop) (lighter : Colour → Colour → Prop) (colour : Object → Colour), (∀ x y, brighter x y → ¬ brighter y x) → (∀ x y, lighter x y → ¬ lighter y x) → ∀ (heaven paper : Object), brighter heaven paper → ∀ (blue white : Colour), blue ≠ white → colour heaven = blue → colour paper = white → (∀ c, c ≠ white → lighter white c) → (brighter heaven paper ∧ ¬ lighter (colour heaven) (colour paper)) ∧ (lighter (colour paper) (colour heaven) ∧ ¬ brighter paper heaven)
~~~

**回译**　画里的天是蓝的，纸是白的，天比纸亮。若在调色板上白色比其余各色都亮，白便比蓝亮。每种比较里的「较亮」各有方向，不能倒过来也成立，因此画中纸没有比天亮，蓝色也没有比白色亮。

**范围**　先依书中举的两种颜色，把白色在调色板上的位置用于这个例子。物体与色调各按各的关系比较。原文说前一种关系有时间性，后一种属内在关系。

### glass

[《关于颜色的札记》III §§136–138，参 I §§20、25–31、47](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=53>) · [正文第 589 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L589) · [Lean 第 600 行](../arguments/Wittgenstein.lean#L600)

> Töne von Grau

深浅不同的灰

III §136 从别种透明玻璃类推，隔着透明白玻璃看，黑仍黑，白仍白。§137 又请人设想一种使物体看起来像照片的玻璃。

~~~lean
∀ {Colour : Type} (white black : Colour) (grey : Colour → Prop) (view : Colour → Colour), view white = white → view black = black → (∀ c, c ≠ white → c ≠ black → grey (view c)) → (∀ {Spot : Type} (picture : Spot → Colour), Drawing white black picture → view ∘ picture = picture) ∧ (∀ {Spot : Type} (picture : Spot → Colour) x, view (picture x) = white ∨ view (picture x) = black ∨ grey (view (picture x)))
~~~

**回译**　若透过玻璃看，白与黑各自不变，其余颜色都呈某种灰色，那么任何黑白图案逐处都不变。任何图案透过它看，各处只呈白、黑或某种灰。

**范围**　证明把类比所需的不变性同照片的设想连在一起。对其余颜色分别变成哪一种灰没有规定。维特根斯坦接着追问，为什么要把这样的玻璃叫作白玻璃？

### contextLevels

[《关于颜色的札记》I §§49–50，PDF 第 15 页](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=15>) · [正文第 593 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L593) · [Lean 第 625 行](../arguments/Wittgenstein.lean#L625)

> schlechter Beleuchtung

照明不佳

I §49 谈两处同色的地方在各自环境里显成照明不足的白和照明良好的灰。§50 写白漆桶上显眼的高光和其余桶面。

~~~lean
∀ {Spot Patch Colour : Type} (patch : Spot → Patch) (surface : Spot → Colour) (brighter : Patch → Patch → Prop), (∀ p, ¬ brighter p p) → ∀ (white grey : Colour), white ≠ grey → ∀ (dim lit shine rest : Spot), patch dim = patch lit → surface dim = white → surface lit = grey → brighter (patch shine) (patch rest) → surface shine = surface rest → (∃ x y, patch x = patch y ∧ surface x ≠ surface y) ∧ (∃ x y, surface x = surface y ∧ patch x ≠ patch y)
~~~

**回译**　暗处与亮处按第一种看法同色，在各自环境里却一白一灰。白桶的高光和其余部分有明暗之别，桶面所显的颜色却相同。两种「相同」各有其用处，一种成立时，另一种未必成立。

**范围**　后一例以亮度有别作局部观感有别的根据。把两节接起来作这一比较是这里的读法。§50 特别强调，桶面看起来就没有变成另一种颜色。

## 确信、查证和门轴

### report

[《论确实性》§§341–345，问颜色](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=67>) · [正文第 605 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L605) · [Lean 第 252 行](../arguments/Wittgenstein.lean#L252)

> ob der Angeredete Deutsch versteht

对方是否懂德语

§345 的发问是为了知道那里此刻是什么颜色。维特根斯坦把对方懂德语、无意欺骗和自己还记得色名的意思列在一起。

~~~lean
∀ {Case Colour : Type} (live : Case → Prop) (seen intended : Case → Colour) (german remembered : Colour), (∀ c, live c → intended c = german) → (∀ c, live c → intended c = seen c) → remembered = german → (∀ c, live c → remembered = seen c) ∧ (∀ c d, live c → live d → seen c = seen d)
~~~

**回译**　把听到的答语固定下来。若对方使用该色名时所指的正是德语中它指的颜色，所报也是自己所见，我又没有记错词义，那么照此理解，所见颜色就与我记得的词义相符。满足这些条件的不同读法在这一点上相合。

**范围**　这里把听懂和如实作答各写成一次对应。原文谈的是拿这句话问颜色时哪些疑虑暂不发生。证明止于对方所见，眼前实物是否果然如此还牵涉知觉是否可靠。

### sleeping

[《论确实性》§676，PDF 第 135–136 页](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=136>) · [正文第 615 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Wittgenstein.md?plain=1#L615) · [Lean 第 648 行](../arguments/Wittgenstein.lean#L648)

> im Traum

在梦里

§676 先写麻醉夺去意识的情形，再说不能郑重地假定自己现在在做梦。梦中说「我在做梦」即使出声，与梦中说「下雨」又确实下雨一样，都谈不上说对。

~~~lean
∀ {S : Type} (dream wet : S → Prop) (says claims right : S → DreamWords → Prop), (∀ s w, right s w → claims s w) → (∀ s w, dream s → says s w → ¬ claims s w) → ∀ (d r : S), (dream d ∧ says d .dreaming) → (dream r ∧ says r .raining ∧ wet r) → (TrueHere dream wet d .dreaming ∧ ¬ right d .dreaming) ∧ (TrueHere dream wet r .raining ∧ ¬ right r .raining)
~~~

**回译**　把「说对」理解为得先确有相应的断言。就梦中所说的这两句话，若梦话尚不构成这种断言，则说「我在做梦」时确在梦中，说「下雨」时也确有雨，两次都合于实情，两次都还谈不上说对。

**范围**　「说对」与郑重作出断言的联系是对这里 im Ernst 和 recht haben 的读法。梦即便真和雨声有关，原文也保留这项判断。
