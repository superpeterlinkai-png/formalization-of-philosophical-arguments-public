# 弗雷格　逐项对读与反例

[回到本章](../Frege.md) · [总目](../README.md) · [定义与证明](../arguments/Frege.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 《论平面内虚形的一种几何表示》

### squareNonneg

[1873 年博士论文《论平面内虚形的一种几何表示》，印本第 6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN867938544/PPN867938544.pdf#page=7>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L11) · [Lean 第 111 行](../arguments/Frege.lean#L111)

> auf complexe Zahlen anwenden

应用到复数上。

原文在这句话中谈到大小比较。我们另取整数坐标，核验下一个算例须用的序性质。

~~~lean
∀ n : Int, 0 ≤ n*n
~~~

**回译**　任意整数与自身的积非负。

**范围**　整数平方非负，因而 x²＝−1 在整数中无解。要把类似推断移到其他数域，还得先查其中的序与乘法。

### imaginary

[1873 年博士论文，印本第 4–6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN867938544/PPN867938544.pdf#page=5>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L11) · [Lean 第 121 行](../arguments/Frege.lean#L121)

> mit ihr dieselben imaginären Punkte bestimmen

同它确定相同的虚点。

一族圆和一条直线可以共有两个虚交点。论文继而用两个平行平面之间的连线来表示虚点。

~~~lean
(∀ u : Int, (u*u+4 = 3 ↔ u*u+9 = 8) ∧ u*u+4 ≠ 3) ∧ squarePair 0 1 = (-1,0) ∧ squarePair 0 (-1) = (-1,0) ∧ (1 : Int) ≠ -1
~~~

**回译**　固定纵坐标二。两个圆对整数横坐标的条件等价且无解。改按实部、虚部算平方，正负两个虚数单位都给出负一，二者的虚部有别。

**范围**　项目选两个圆，令纵坐标为二。整数的无解证明同用整数对算两个复根是两步，实数平方非负在正文另用。

## 《概念文字》中的判断、内容同一与函数

### quadrature

[《概念文字》§5，1879 年，第 6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=17>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L23) · [Lean 第 131 行](../arguments/Frege.lean#L131)

> der Mond in Quadratur steht

月亮处于方照位置。

弗雷格把月亮在方照位置和呈半圆形写入同一条件句，可以暂不判定这两件事各自的真假。

~~~lean
(∃ a b : Prop, (a → b) ∧ a ∧ b) ∧ (∃ a b : Prop, (a → b) ∧ ¬a ∧ ¬b) ∧ (∃ a b : Prop, (a → b) ∧ ¬a ∧ b)
~~~

**回译**　条件式在前后件都真、都假、前假后真三种赋值下分别可成立。

**范围**　只排除前件真而后件假。这里列出同条件判断相容的三种赋值，例中作出这个判断另有天文学上的根据。

### cato

[《概念文字》1879，§9，印本 16 页，哥廷根馆藏影印](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=27>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L27) · [Lean 第 4 行](../arguments/Frege.lean#L4)

> dass Cato den Cato tödtete

加图杀死了加图

把前一个「加图」、后一个「加图」、或两处同时看成可以替换的部分，原句就能分出三种函数。

~~~lean
∃ S : Nat → Nat → Prop, S 0 0 ∧ (∃ a, S a 0 ∧ ¬ S 0 a ∧ ¬ S a a) ∧ ∃ b, S 0 b ∧ ¬ S b 0 ∧ ¬ S b b
~~~

**回译**　存在一个二元关系 S，使 S(0,0) 成立。另有一个试值只在单换第一处时使关系成立，还有一个只在单换第二处时使它成立。

**范围**　这里用数代记各项，关系由项目选定。三种分解用原名填回都得到同一内容，换项后才显出差别。

## 1882 年两篇文章中的概念文字与普遍性

### powers

[《论概念文字的目的》，1882 年，第 104–105 页](<https://www.fregesociety.org/media/archive/Frege1882-ZB/Frege1882-ZB.pdf#page=9>) · [正文第 37 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L37) · [Lean 第 141 行](../arguments/Frege.lean#L141)

> alle Quadratwurzeln aus 9 sind vierte Wurzeln aus 81

九的每一个平方根都是八十一的四次根。

弗雷格以条件式表达两个概念间的从属，并代入一，说明通式对非根的用法。

~~~lean
(∀ t : Int, t*t = 9 → fourth t = 81) ∧ ((1:Int)*1 ≠ 9 ∧ fourth 1 ≠ 81 ∧ (1*1 = (9:Int) → fourth 1 = 81))
~~~

**回译**　每个整数平方若为九，四次方就是八十一。一的平方与四次方都不符，条件式在一上仍成立。

**范围**　项目在整数上检验条件式。全称要求每次代入所得的条件式成立，取一时成立的根据是前件假。

### gothic

[遗稿〈布尔的逻辑演算和概念文字〉，英译本第 18–20 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=17>) · [正文第 44 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L44) · [Lean 第 148 行](../arguments/Frege.lean#L148)

> If every square root of 4 is a 4th root of m, then m must be 16

若四的每个平方根都是 m 的四次根，m 就一定是十六。

把前件里的全称移到整项判断外面，弗雷格取十七和三检验改句。

~~~lean
(∀ k : Int, (∀ z : Int, z*z = 4 → fourth z = k) → k = 16) ∧ ¬(∀ k z : Int, (z*z = 4 → fourth z = k) → k = 16) ∧ (((3:Int)*3 = 4 → fourth 3 = 17) ∧ (17:Int) ≠ 16)
~~~

**回译**　若四的一切平方根都是某数的四次根，该数须为十六。只让任意一个给定数满足内层条件式就推不出。取三和十七，内层条件式真，结论假。

**范围**　项目在整数上取二检验前句。三和十七是弗雷格为改句所取的反例。

### emptyRadical

[《论概念文字的目的》，1882 年，第 105 页](<https://www.fregesociety.org/media/archive/Frege1882-ZB/Frege1882-ZB.pdf#page=9>) · [正文第 46 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L46) · [Lean 第 158 行](../arguments/Frege.lean#L158)

> wenn jede Quadratwurzel aus x gleich x selber ist

若 x 的每一个平方根都等于 x 本身。

原文把表示根的字母放在凹口内，令 x 管整个判断。项目另在整数里检验原句。

~~~lean
(∀ n : Int, (∃ x, x*x = n) → (∀ y, y*y = n → y = n) → n = 0) ∧ ¬(∀ n : Int, (∀ y, y*y = n → y = n) → n = 0)
~~~

**回译**　整数有平方根且每个平方根都等于原数，原数必零。若略去存在条件，对所有整数就不成立。

**范围**　负一没有整数平方根，限制在整数中会使全称前件空真。引入整数域以及存在整数根的条件都属于本次检验。

## 数的客观性与计数单位

### divided

[《算术基础》§22，1884 年](<https://www.gutenberg.org/cache/epub/48312/pg48312.txt>) · [正文第 82 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L82) · [Lean 第 189 行](../arguments/Frege.lean#L189)

> die Ilias als Ein Gedicht, als 24 Gesänge

把《伊利亚特》看作一首诗、二十四歌。

同一部作品还可以逐行计数。提到这部作品以后，须说明按什么单位数。

~~~lean
(∃ f : Fin 24 → Fin 1, ∀ z, ∃ j, f j = z) ∧ ¬(∃ g : Fin 24 → Fin 1, ∀ i j, g i = g j → i = j)
~~~

**回译**　把二十四个歌号都配给同一诗号，能覆盖诗号，却无从使不同歌号仍配到不同诗号。

**范围**　按原文取一和二十四为两个指标集的大小。计数所用的概念在 §§46、54 才得到进一步解释。

## 存在与唯一是对概念所作的断定

### being

[遗稿〈与 Pünjer 谈存在〉及所附讨论，英译本第 60–67 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=39>) · [正文第 166 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L166) · [Lean 第 175 行](../arguments/Frege.lean#L175)

> Some birds cannot fly

有的鸟不会飞。

第 63 页弗雷格把特称判断改作「有不会飞的鸟」。第 67 页再考察给每一句「有 F」添上「存在着」有何效果。

~~~lean
∀ {T : Type} (b : T → Prop), ((∀ p : T → Prop, (∃ z, p z) ↔ ∃ z, b z ∧ p z) ↔ ∀ z, b z) ∧ (∀ p : T → Prop, (∃ z, p z) ↔ ∃ z, z = z ∧ p z)
~~~

**回译**　对每一个条件，若有满足者等价于有满足它又具备某种存在性质的对象，此性质就须遍及全域，反之亦然。以自同一作附加项永远不改变结果。

**范围**　量化所有谓词，便可取「同这个对象相等」逐一试出附加条件。Pünjer 先前谈到的可经验性须另行说明。

## 〈论概念与对象〉中的「是」与「落在……之下」

### roots

[《论概念与对象》1892，199–200 页](<https://de.wikisource.org/wiki/Ueber_Begriff_und_Gegenstand>) · [正文第 200 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L200) · [Lean 第 13 行](../arguments/Frege.lean#L13)

> es gibt mindestens eine Quadratwurzel aus 4

四至少有一个平方根

弗雷格说这句话断定一个概念有实例，又把同一思想改作关于「四的平方根这个概念」或关于四的陈述。

~~~lean
(∃ n : Int, n * n = 4) ∧ ¬ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

**回译**　在整数中二和负二都是四的平方根，因而有根且根不唯一。

**范围**　整数运算给出两个见证。原文用来说明思想可以有不同分解的三种句式，见第 199–201 页。

**编者另设的条件检验**　已有一个整数满足条件，便断定那个整数由条件唯一确定。

~~~lean
(∃ n : Int, n * n = 4) ∧ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

[反例与反证](../arguments/Frege.lean#L392)　二和负二都满足平方为四，两者不相等。

## 〈论涵义与指称〉从同一判断谈起

### morning

[《论涵义与指称》1892，27、32 页](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=1>) · [正文第 212 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L212) · [Lean 第 22 行](../arguments/Frege.lean#L22)

> die Bedeutung von "Abendstern" und "Morgenstern" dieselbe sein, aber nicht der Sinn

「暮星」和「晨星」的指称相同，涵义有别。

中线交点的两个名称给出了取点的两种办法。弗雷格再举晨星和暮星，接着比较换名后整句所表达的思想。

~~~lean
∀ {I X : Type} (denote : I → X) (a b : I), denote a = denote b → a ≠ b → (∀ p : X → Prop, p (denote a) ↔ p (denote b)) ∧ ∃ q : I → Prop, q a ∧ ¬ q b
~~~

**回译**　给定不同且同指的两种呈现，一切只查对象的性质对它们所指同判。却有检查呈现的条件只接受其一。

**范围**　先给定两种相异的呈现。检验呈现的条件可以只取「同第一项相同」。听者是否知道两名同指还要另查。

### odysseus

[《论涵义与指称》1892，32–33 页](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=4>) · [正文第 218 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L218) · [Lean 第 31 行](../arguments/Frege.lean#L31)

> "Odysseus wurde tief schlafend in Ithaka ans Land gesetzt" hat offenbar einen Sinn

「奥德修斯熟睡时被送上伊塔卡的海岸」显然有涵义。

弗雷格保留这个名字是否有所指的疑问，借认真查问诗句的真假来说明何时还要从涵义进到指称。

~~~lean
∀ {X : Type} (p : X → Bool) (n : Option X), (evaluate p n = none ↔ n = none) ∧ (evaluate p n = some false ↔ ∃ a, n = some a ∧ p a = false)
~~~

**回译**　对全定义的二值谓词，普通述谓缺值恰在名缺指称时，取假恰在名有所指且该对象不满足谓词时。

**范围**　把日常述谓简化为先取对象、再取真值。缺值记录第一步未完成，谓词本身总取真或假。

## 从句的指称与整句的思想

### copernicus

[《论涵义与指称》1892，37 页](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=7>) · [正文第 226 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L226) · [Lean 第 37 行](../arguments/Frege.lean#L37)

> Kopernikus glaubte, daß die Bahnen der Planeten Kreise seien

哥白尼相信行星轨道是圆的。

另一句说哥白尼相信太阳的视运动来自地球的实际运动。两条报告可以同真，两个被相信的思想却一假一真。

~~~lean
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ V p → V q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

**回译**　若人相信这两项，一项假一项真，则相信既不一律担保真也不一律担保假，两项有别。

**范围**　以两条报告及两个思想的真值为前提，推演检验从相信到真假的推论。原文还要求从句中的同指替换以间接指称为准。

**编者另设的条件检验**　拿掉一假一真的前提，只凭 p、q 都被相信，就断定所信并非全真也并非全假，且 p、q 有别。

~~~lean
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

[反例与反证](../arguments/Frege.lean#L400)　只有一个取值且所信都真时，重复把它作为两项输入，也满足删改后余下的前提。

## 《算术基本规律》卷一的记号、基本规律与算术证明

### horizontalLaw

[《算术基本规律》卷一 §§5–6，1893 年，第 9–10 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=46>) · [正文第 246 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L246) · [Lean 第 212 行](../arguments/Frege.lean#L212)

> Wenn Δ ein Wahrheitswerth ist

若 Δ 是真值。

横线单取真为真，其余为假。否定记号从这一规定起讲。取二作非真值的例子。

~~~lean
∀ t : Item, (horizontal t = t ↔ t = .yes ∨ t = .no) ∧ horizontal (horizontal t) = horizontal t ∧ stroke (stroke t) = horizontal t ∧ stroke (horizontal t) = stroke t ∧ stroke (stroke (.numeral 2)) ≠ .numeral 2
~~~

**回译**　横线恰保持两个真值。重复横线无变化。两次否定等于一次横线。在否定前先加横线也不改变结果。数二经两次否定并不回到二。

**范围**　论域含真、假和整数标签。横线在这里表示函数，表示断定的竖笔另有作用。

### rename

[《算术基本规律》卷一 §10，第 16–17 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=52>) · [正文第 250 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L250) · [Lean 第 220 行](../arguments/Frege.lean#L220)

> Kennzeichen zur Wiedererkennung

再次识别的判准。

§10 考察用另一套对象充任值程以后，先前规定的重认判准还能否保持。

~~~lean
∀ {D X : Type} (e : D → X) (r : X → X), (∀ a b, r a = r b → a = b) → (∃ d, r (e d) ≠ e d) → (∀ a b, r (e a) = r (e b) ↔ e a = e b) ∧ ¬(∀ a x, r (e a) = x ↔ e a = x)
~~~

**回译**　后接一个单射并实际移动至少一项，所有成对等式仍同真同假。再同外部指定的对象逐一比较就不可能全都保持。

**范围**　以原指派和移动了至少一项的单射为参数。发生改变的是值程与事先固定的对象相比的等式。

### singleton

[《算术基本规律》卷一 §10 注一，第 18 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=54>) · [正文第 252 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L252) · [Lean 第 230 行](../arguments/Frege.lean#L230)

> unsere Festsetzung so zu verallgemeinern, dass jeder Gegenstand

把我们的规定推广到每一个对象。

弗雷格把已作为值程给出的对象代进去，认出所假定的推广将迫使任取的概念恰好只有一个实例。

~~~lean
∀ {X : Type} (single : X → X) (z : X), (∀ x, single x ≠ z) → (∃ a, single a ≠ a) ∧ ¬(∀ a, single a = a)
~~~

**回译**　若各单件外延都异于空外延，至少在空外延这个对象上，把单件外延等同于其唯一成员的规定必失效。

**范围**　原注对任意已有的值程论证。项目只取空概念的外延，假定它同各单件外延相异。

### article

[《算术基本规律》卷一 §11，第 19 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=55>) · [正文第 254 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L254) · [Lean 第 241 行](../arguments/Frege.lean#L241)

> das Argument selbst der Werth der Function

以自变量本身作函数的值。

为定冠词的形式对应物明列两案。外延恰收一个对象时取该对象，其他情形把原输入交回。

~~~lean
∀ a b c : Int, Denotes (fun x => x + 3 = 5) a 2 ∧ Denotes (fun x => x*x = 1) b b ∧ Denotes (fun x => x ≠ x) c c
~~~

**回译**　加三得五的唯一整数是二。平方为一有两个解，与自己不同没有解。后两案各交回原本给定的输入。

**范围**　三个输入值由任给的整数代记，概念另给。原书另举「加三」这个函数的值程，它也原样返回。

### enlarged

[《算术基本规律》卷一 §31，第 49–50 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=85>) · [正文第 256 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L256) · [Lean 第 254 行](../arguments/Frege.lean#L254)

> im voraus zu allen, die etwa noch eingeführt werden mögen

也预先及于所有以后可能引进的。

引进值程记号同时造出一批可回填的对象名，弗雷格把以后可能引进的函数名也列入考虑。

~~~lean
∃ f : Bool → Option Bool, (∀ x, x = true → ∃ y, f x = some y) ∧ ¬(∀ x, ∃ y, f x = some y)
~~~

**回译**　存在一个在旧输入上总有返回值的运算，加进另一个输入后就不能保证处处有值。

**范围**　我们把检查范围缩到旧输入，观察新增一个输入时出现的缺口。原文对值程等式和真假的规定见 §§9–10。

## 《算术基本规律》卷二的实数与量域

### distances

[《算术基本规律》卷二，§§162–163，159–160 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 272 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L272) · [Lean 第 66 行](../arguments/Frege.lean#L66)

> die Umkehrung einer Abstandsrelation der Umkehrung der Richtung

有向距离关系求逆，对应方向的反转。

§163 用直线上的点说明，反转和合成距离关系怎样对应变号和相加。

~~~lean
∀ d e a c : Int, ((∃ b, shift d a b ∧ shift e b c) ↔ shift (d+e) a c) ∧ (shift d a c ↔ shift (-d) c a)
~~~

**回译**　从一点先移 d 再移 e 有一个中间点，恰好等于总共移 d 加 e。反向走原路的位移是原来的负数。

**范围**　整数轴足以演示这两步。书中对量域还要求能继续细分，并且满足关于界的条件。

## 卷二后记对基本规律 V 的重审

### collision

[《算术基本规律》卷二，1903，后记 253–256 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 290 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L290) · [Lean 第 43 行](../arguments/Frege.lean#L43)

> jeder unter den ersten Begriff fallende Gegenstand auch unter den zweiten falle

落在第一个概念下的每个对象也都落在第二个概念下。

后记第 253 页问，两个概念有同一外延时是否总能这样推？下页引入不属于自身的类的类。

~~~lean
∀ {D : Type} (e : (D → Prop) → D), ¬ ∀ F G, e F = e G → ∀ a, F a ↔ G a
~~~

**回译**　若给域上所有谓词在同域内各派一个外延，无法保证外延相同的两谓词在每点都符合。

**范围**　给论域上所有谓词在同一域中赋外延，用到其中一个概念 D。D 收下恰好那些是某个概念的外延却不落在该概念下的对象。

## 本项目对修订式 V′ 的检验

### direction

[《算术基本规律》卷二后记第 262 页，式 V′、Va](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 300 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L300) · [Lean 第 377 行](../arguments/Frege.lean#L377)

> Aus diesem Gesetze folgt (Va)

从这条规律推出 Va。

Va 由处处同判推出外延相同。印式 V′ 的一个方向还允许先排除两个外延。我们用常值指派检验这一方向。

~~~lean
∃ e : (Bool → Prop) → Bool, (∀ p q, (∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x)) → e p = e q) ∧ ¬(∀ p q, e p = e q → ∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x))
~~~

**回译**　有一种二元域指派，例外之外同判总能推出同一外延，同一外延却不能保证在其余点同判。

**范围**　此例的两个对象都可以作自变量，所有概念都取第一个对象作外延。只比较第二个对象，就能使反向的要求落空。

### displaced

[《算术基本规律》卷二，后记 262–263 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 302 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L302) · [Lean 第 53 行](../arguments/Frege.lean#L53)

> mit Ausnahme des Umfanges des ersten Begriffes

把第一个概念的外延本身除外

新规定准许同外延的概念在这个外延处不同。下列证明把后记第 254 页的检验移到别处。

~~~lean
∀ {D : Type} (f : D → D), (∀ x y, f x = f y → x = y) → (∀ x, f x ≠ x) → ∀ e : (D → Prop) → D, ¬ ∀ F G, e F = e G → ∀ a, a ≠ e F → (F a ↔ G a)
~~~

**回译**　若有无不动点的单射，则即使准许同外延谓词在其外延处不同，也无法为全部谓词安排这样的同域外延。

**范围**　项目另加一个单射，要求它把每个对象移开。由此可在移到的位置上重新使用同外延即同判的条件。

### movingCode

[《算术基本规律》卷二后记，1903 年，第 262 页，式 V′、V′b](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 310 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L310) · [Lean 第 311 行](../arguments/Frege.lean#L311)

> mit Ausnahme des Umfanges des ersten Begriffes

把第一个概念的外延本身除外。

项目推演。给两个不同对象和逐点相合即共外延的条件，检验同一外延以外仍须逐点相合会发生什么。

~~~lean
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, (∀ p q, (∀ t, p t ↔ q t) → e p = e q) → ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

**回译**　有两异物，若逐点同判的概念得到相同对象，就不能保证同一对象所代表的各概念只在该对象上才可能不同。

**范围**　可用域上全部谓词。在只收 x 的概念中，依条件添入全域的外延，便能从原指派造出把每个对象都移开的单射。

### bound

[《算术基本规律》卷二后记第 262 页，所显示的 V′](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 310 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L310) · [Lean 第 361 行](../arguments/Frege.lean#L361)

> im Allgemeinen übertragen, gelangen wir zu dem Grundgesetze

推广到一般情形，便得到这条基本规律。

只取取值为真与假的概念。按所印公式先分别排除两个值程，外延已相等时再合为一处。

~~~lean
∀ {X : Type} (e : (X → Prop) → X), revised e → ∀ x y : X, ¬ x ≠ y
~~~

**回译**　若全部概念的外延满足所写的双向判准，就不能有任意两个可区分的对象。

**范围**　先把印式限制于取真值的函数，再从双向判准中取出逐点同判即同外延的条件。结论保留为对不等的否定。

### oneObject

[《算术基本规律》卷二后记第 262 页，式 V′](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 312 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L312) · [Lean 第 369 行](../arguments/Frege.lean#L369)

> das Kriterium der Umfangsgleichheit

外延相等的判准。

项目把对象域缩到一个对象，用来检验上一个证明中两个相异对象的条件。

~~~lean
∃ f : (Unit → Prop) → Unit, revised f
~~~

**回译**　在只有一个对象的域中，可以给每个概念指派一个外延，使两个概念的外延相同当且仅当它们在各自外延以外的每个对象上同真同假。

**范围**　概念全指同一对象，例外以外已无其他对象。适用范围止于所列的双向条件，卷一还要求能区分真和假。

### twoObjects

[《算术基本规律》卷二后记第 262–263 页，式 V′b、V′c](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 312 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L312) · [Lean 第 352 行](../arguments/Frege.lean#L352)

> auch unter den zweiten Begriff fällt

也落在第二个概念下。

同外延时，原式的两处例外合在一处。此证仅把从外延相同推到其他各点同判的方向列为前提。

~~~lean
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

**回译**　同一对象域至少有两个不同对象。任取从全部谓词到本域的函数，外延相同不足以总保证在这个外延之外处处判得相同。

**范围**　在 Lean 中由命题外延性和函数外延性从逐点等价得到谓词相等，指派函数便给出同一对象。这是此证明另用的根据。

## 〈论几何学基础〉中的定义、公理与独立性

### rectangle

[〈论几何学基础〉1903 第一篇，322–323 页](<https://archive.org/download/bub_gb_LaUGAAAAYAAJ/bub_gb_LaUGAAAAYAAJ_djvu.txt>) · [正文第 330 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L330) · [Lean 第 79 行](../arguments/Frege.lean#L79)

> Alle Rechtecke sind Parallelogramme

一切矩形都是平行四边形

两句合起来才给矩形下定义，去掉第一句，会使第二句所用的「矩形」改变意义。

~~~lean
∀ {D : Type} (P Q : D → Prop), (∀ x, (P x ∧ Q x) ↔ Q x) ↔ (∀ x, Q x → P x)
~~~

**回译**　删去第一个标志后，逐点外延不变，当且仅当第二个标志已蕴涵第一个。

**范围**　这里在同一个对象域比较两个谓词的外延。原文还追问余句所表达的思想是否保持，以及肯定它的根据何在。

### thresholds

[〈论几何学基础〉1906 年第二篇，第 400–401 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN37721857X_0015/PPN37721857X_0015.pdf#page=407>) · [正文第 336 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L336) · [Lean 第 267 行](../arguments/Frege.lean#L267)

> wenn sie unter gewissen Umständen beide, unter anderen Umständen nicht beide bestehen

若在某些情形下两者都成立，在另一些情形下两者不都成立。

弗雷格引 Korselt 关于独立的措辞，再试大于一和大于零两条件。

~~~lean
(∃ x : Int, x > 1 ∧ x > 0) ∧ (∃ x : Int, ¬(x > 1 ∧ x > 0)) ∧ (∀ x : Int, x > 1 → x > 0) ∧ ¬(∀ x : Int, x > 0 → x > 1)
~~~

**回译**　有时两式都真，有时不都真。从大于一却仍能推出大于零，反推不成。

**范围**　取二使两式都真，取零使两式都假。要单独排除由大于零推出大于一，取一才得到所需的真前件和假后件。

## 〈思想〉中的真、思想与把握思想

### foliage

[《思想》1918–19，64、76 页](<https://www.odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Der_Gedanke.pdf#page=4>) · [正文第 356 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L356) · [Lean 第 85 行](../arguments/Frege.lean#L85)

> die Zeit des Sprechens Teil des Gedankenausdrucks

说话时间构成思想表达的一部分。

第 64 页说次日重述时要把「今天」改为「昨天」。第 76 页以树叶的季节变化说明，补足时间才有待判的完整思想。

~~~lean
∀ {T : Type} (p : T → Int → Prop) (x : T) (d : Int), (p x (indicated d 0) ↔ p x (indicated (d+1) (-1))) ∧ ¬ (∀ q : T → Int → Prop, q x (indicated d 0) ↔ q x (indicated (d+1) 0))
~~~

**回译**　同一棵树在当日的今天与次日的昨天就任何给定性质同判。若两天都说今天，不能对所有性质保证同判。

**范围**　固定树，用日为单位。前半只检验日期相同，后半用一个能分开两天的条件说明原词照读会漏掉什么。

## 〈否定〉中的假思想与否定判断

### berlin

[〈否定〉第 149、153–154 页](<https://www.fregesociety.org/media/archive/Frege1918-V/Frege1918V.pdf#page=7>) · [正文第 370 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L370) · [Lean 第 273 行](../arguments/Frege.lean#L273)

> Wenn der Angeklagte zur Zeit des Mordes nicht in Berlin geweſen iſt

若被告在谋杀案发时不在柏林。

案发时不在柏林与案发时在罗马，分别作两条条件前提的前件。检查两段推论中条件的使用。

~~~lean
∀ b r g : Prop, (¬b → ¬g) → (r → ¬g) → (¬b → ¬g) ∧ (r → ¬g) ∧ (¬b ∨ r → ¬g)
~~~

**回译**　若不在柏林就未犯这桩谋杀，若在罗马也未犯，则分别给出否定的、肯定的小前提都能以同一规则得结论。只知道两者至少一项成立也够。

**范围**　这里以原例所列两个条件句为前提。最后把两个小前提改作析取再分情况推理，是项目加的一步。

## 〈思想的组合〉中的复合思想与替换

### jury

[〈思想的组合〉1923 年，第 38–39 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=3>) · [正文第 380 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L380) · [Lean 第 282 行](../arguments/Frege.lean#L282)

> den Holzhaufen abſichtlich in Brand geſetzt und abſichtlich einen Waldbrand bewirkt

故意点燃木堆并故意引起森林大火。

问被告是否故意点燃木堆且故意引起森林火灾。假定陪审团只许对整个问句作一个答复。

~~~lean
∀ p q : Bool, (joint p q = false ↔ (p,q) = (false,false) ∨ (p,q) = (true,false) ∨ (p,q) = (false,true)) ∧ (joint p q = true ↔ p = true ∧ q = true)
~~~

**回译**　若合取为假，两件事可皆假或恰一真。合取为真才要求两件事皆真。

**范围**　把答复看作对整个合取真值的正确报告。故意点燃木堆而无意引起林火，就足以使整个合取为假。

### six

[〈思想的组合〉第 38–47 页，尤见第 43–45 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=8>) · [正文第 382 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L382) · [Lean 第 293 行](../arguments/Frege.lean#L293)

> ein Gefüge ſechſter Art des erſten Gedankens mit dem zweiten

第一个思想与第二个思想的第六种组合。

以原文次序排列六种组合。第六种把第一项当后件、第二项当前件。

~~~lean
∀ x y : Bool, compound x y = [x && y, !x || !y, !(x || y), x || y, y && !x, !y || x] ∧ (compound x y = compound y x ↔ x = y)
~~~

**回译**　六个真值依次为两者都真、至少一假、两者都假、至少一真、第二真而第一假、若第二真则第一真。交换后整列相等恰在两个输入同值时。

**范围**　输入取两个各自已有真值的思想。第 49–51 页再考察怎样用一种组合和否定构成其余组合。

### someone

[〈思想的组合〉第 46–47 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=12>) · [正文第 384 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L384) · [Lean 第 300 行](../arguments/Frege.lean#L300)

> „jemand“ und das „er“

「某人」和「他」。

若某人是杀人犯，他便是罪犯。两处词项互相指向。试将两半各自封成一句存在断言。

~~~lean
(∀ p q : Bool → Prop, (∀ x, p x → q x) → (∃ i, p i) → ∃ j, q j) ∧ ¬(∀ p q : Bool → Prop, ((∃ i, p i) → ∃ j, q j) → ∀ x, p x → q x)
~~~

**回译**　在两人域内，逐人蕴涵足以从有人满足前件推出有人满足后件。反向不保，因为两项可能分别由不同人满足。

**范围**　两项任意条件可分别取「等于甲」「等于乙」。反向失败显示，拆成两个存在句会丢掉同一个对象必须满足哪些条件的要求。

## 遗稿〈为算术奠基的新尝试〉中的几何认识来源

### basePlane

[遗稿〈为算术奠基的新尝试〉，编定 1924–25，Posthumous Writings 英译本 280–281 页，F.9–10](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=148>) · [正文第 398 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L398) · [Lean 第 100 行](../arguments/Frege.lean#L100)

> If the triangle OAC is similar to the triangle PQR

如果三角形 OAC 同三角形 PQR 相似。

F.10 说对应同一比的两个点应当重合，英译稿至此中止。我们另问，两个距离再加什么资料足以确定一个点。

~~~lean
(radii 0 1 = radii 0 (-1) ∧ (1 : Int) ≠ -1) ∧ ∀ i j r s : Int, radii i j = radii r s → signed i j = signed r s → i = r ∧ j = s
~~~

**回译**　固定原点、横轴单位点。上下两点到两端的平方距离各相同，纵坐标不同。若还保留有向面积的两倍，两个整数坐标都唯一。

**范围**　此处选有向面积作为额外资料。F.2–4 用两次反射说全等，按英译 F.6 检验平行条件的另一构造见正文。
