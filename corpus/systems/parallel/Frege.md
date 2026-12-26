# 弗雷格　逐项对读与反例

[回到本章](../Frege.md) · [总目](../README.md) · [定义与证明](../arguments/Frege.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 直线没有遇上圆的时候

### squareNonneg

[1873 年博士论文《论平面内虚形的一种几何表示》，印本第 6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN867938544/PPN867938544.pdf#page=7>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L11) · [Lean 第 111 行](../arguments/Frege.lean#L111)

> auf complexe Zahlen

用于复数。

弗雷格追问实数的运算与概念在何处还能沿用，专举大小比较为困难。项目先列出整数算例所用的序性质。

~~~lean
∀ n : Int, 0 ≤ n*n
~~~

**回译**　任意整数与自身的积非负。

**范围**　这是后面两个算例在整数范围使用的事实。论文没有提出这个整数引理，不能由它推出复变量上没有任何可定义的顺序。

### imaginary

[1873 年博士论文，印本第 4–6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN867938544/PPN867938544.pdf#page=5>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L11) · [Lean 第 121 行](../arguments/Frege.lean#L121)

> dieselben imaginären Punkte

相同的虚点。

一条直线不与一个圆实交，仍可借一对共轭的交点看出一族圆之间的关系。

~~~lean
(∀ u : Int, (u*u+4 = 3 ↔ u*u+9 = 8) ∧ u*u+4 ≠ 3) ∧ squarePair 0 1 = (-1,0) ∧ squarePair 0 (-1) = (-1,0) ∧ (1 : Int) ≠ -1
~~~

**回译**　固定纵坐标二。两个圆对整数横坐标的条件等价且无解。改按实部、虚部算平方，正负两个虚数单位都给出负一，二者的虚部有别。

**范围**　坐标和半径平方由项目选。这里仅验两根及整数无解，没有在 Lean 中排除一切实根或证明交数定理。

## 加图的名字写了两次

### cato

[《概念文字》1879，§9，印本 16 页，哥廷根馆藏影印](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=27>) · [正文第 15 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L15) · [Lean 第 4 行](../arguments/Frege.lean#L4)

> dass Cato den Cato tödtete

加图杀死了加图

例句。各空位单独开放，或同时开放而填同一个名。

~~~lean
∃ S : Nat → Nat → Prop, S 0 0 ∧ (∃ a, S a 0 ∧ ¬ S 0 a ∧ ¬ S a a) ∧ ∃ b, S 0 b ∧ ¬ S b 0 ∧ ¬ S b b
~~~

**回译**　某个二元关系在原来两处都填零时成立。还有两个试值，各使一种单换成立、另一种单换和同换失败。

**范围**　数码只作标签。三种分析可分，未声称任何关系都给出三个不同外延，更未增补加图的生平事实。

### quadrature

[《概念文字》§5，1879 年，第 6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=17>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L21) · [Lean 第 131 行](../arguments/Frege.lean#L131)

> der Mond in Quadratur steht

月亮处于方照位置。

弗雷格请人设想即使未对两个内容各下判断也能作条件判断。取月相为例。

~~~lean
(∃ a b : Prop, (a → b) ∧ a ∧ b) ∧ (∃ a b : Prop, (a → b) ∧ ¬a ∧ ¬b) ∧ (∃ a b : Prop, (a → b) ∧ ¬a ∧ b)
~~~

**回译**　条件式在前后件都真、都假、前假后真三种赋值下分别可成立。

**范围**　这里展示赋值的开放性。没有把三个赋值当成实际天象，也未从真值表推出人如何知道天文规律。

## 关系式中同一字母的约束范围

### powers

[《论概念文字的目的》，1882 年，第 104–105 页](<https://www.fregesociety.org/media/archive/Frege1882-ZB/Frege1882-ZB.pdf#page=9>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L29) · [Lean 第 141 行](../arguments/Frege.lean#L141)

> alle Quadratwurzeln aus 9

九的一切平方根。

弗雷格以条件式表达两个概念间的从属，并代入一，说明通式对非根的用法。

~~~lean
(∀ t : Int, t*t = 9 → fourth t = 81) ∧ ((1:Int)*1 ≠ 9 ∧ fourth 1 ≠ 81 ∧ (1*1 = (9:Int) → fourth 1 = 81))
~~~

**回译**　每个整数平方若为九，四次方就是八十一。一的平方与四次方都不符，条件式在一上仍成立。

**范围**　条件式与实际落在第一个概念下须分开。选整数作检验域，没有把原论限定为整数理论。

### gothic

[遗稿〈布尔的逻辑演算和概念文字〉，英译本第 18–20 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=17>) · [正文第 36 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L36) · [Lean 第 148 行](../arguments/Frege.lean#L148)

> every square root of 4

四的每一个平方根。

把前件里的全称移到整项判断外面，弗雷格取十七和三检验改句。

~~~lean
(∀ k : Int, (∀ z : Int, z*z = 4 → fourth z = k) → k = 16) ∧ ¬(∀ k z : Int, (z*z = 4 → fourth z = k) → k = 16) ∧ (((3:Int)*3 = 4 → fourth 3 = 17) ∧ (17:Int) ≠ 16)
~~~

**回译**　若四的一切平方根都是某数的四次根，该数须为十六。只让任意一个给定数满足内层条件式就推不出。取三和十七，内层条件式真，结论假。

**范围**　用二作第一步的见证，第二步按原作者反例。这里核的是约束范围，所用幂和整数另行给定。

### emptyRadical

[《论概念文字的目的》，1882 年，第 105 页](<https://www.fregesociety.org/media/archive/Frege1882-ZB/Frege1882-ZB.pdf#page=9>) · [正文第 38 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L38) · [Lean 第 158 行](../arguments/Frege.lean#L158)

> wenn jede Quadratwurzel aus x

如果 x 的每一个平方根……

演说用平方根例说明凹口里字母的辖域。换数域会让显示出来的条件缺少前提。

~~~lean
(∀ n : Int, (∃ x, x*x = n) → (∀ y, y*y = n → y = n) → n = 0) ∧ ¬(∀ n : Int, (∀ y, y*y = n → y = n) → n = 0)
~~~

**回译**　整数有平方根且每个平方根都等于原数，原数必零。若略去存在条件，对所有整数就不成立。

**范围**　负一没有整数平方根，前件因而空真。原段没有指定只谈整数，也没有显列存在前提。反例针对项目里换域的读法。

## 把括号补回去

### divided

[《算术基础》§22，1884 年](<https://www.gutenberg.org/cache/epub/48312/pg48312.txt>) · [正文第 68 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L68) · [Lean 第 189 行](../arguments/Frege.lean#L189)

> die Ilias als Ein Gedicht

把《伊利亚特》当作一首诗。

同一部作品可数作一首诗或二十四卷，作品无需改变。

~~~lean
(∃ f : Fin 24 → Fin 1, ∀ z, ∃ j, f j = z) ∧ ¬(∃ g : Fin 24 → Fin 1, ∀ i j, g i = g j → i = j)
~~~

**回译**　从二十四个卷号到一个诗号有覆盖全部诗号的对应，找不到将不同卷号都保留为不同诗号的对应。

**范围**　两个指标集的大小直接取自例子。未从逻辑推出史诗的分卷，亦不把二十四卷和一首诗说成两套文字。

## 存在和唯一性的判断

### being

[遗稿〈与 Pünjer 谈存在〉及所附讨论，英译本第 60–67 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=39>) · [正文第 118 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L118) · [Lean 第 175 行](../arguments/Frege.lean#L175)

> Some birds cannot fly

有的鸟不会飞。

弗雷格把特称判断改写为存在句。给每个存在句添上同一个条件，检验在何种情况下所有存在句的真值都保持不变。

~~~lean
∀ {T : Type} (b : T → Prop), ((∀ p : T → Prop, (∃ z, p z) ↔ ∃ z, b z ∧ p z) ↔ ∀ z, b z) ∧ (∀ p : T → Prop, (∃ z, p z) ↔ ∃ z, z = z ∧ p z)
~~~

**回译**　对每一个条件，若有满足者等价于有满足它又具备某种存在性质的对象，此性质就须遍及全域，反之亦然。以自同一作附加项永远不改变结果。

**范围**　这里量化所有谓词，可用恰好等于某物的条件来试。没有假定可经验与可作论域对象同义，也未让每个日常名字预先获得指称。

## 把函数的值扩展到真和假

### roots

[《论概念与对象》1892，199–200 页](<https://de.wikisource.org/wiki/Ueber_Begriff_und_Gegenstand>) · [正文第 142 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L142) · [Lean 第 13 行](../arguments/Frege.lean#L13)

> es gibt mindestens eine Quadratwurzel aus 4

四至少有一个平方根

以概念被满足来分析存在句，并讨论同一思想的另一分解。

~~~lean
(∃ n : Int, n * n = 4) ∧ ¬ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

**回译**　整数域里四的平方根概念有实例，任何一个实例都不能排尽其他实例。

**范围**　限整数。展示非空与唯一的距离，未从两个表达式同真推出思想同一。

**试改**　已有一个整数满足条件，便断定那个整数由条件唯一确定。

~~~lean
(∃ n : Int, n * n = 4) ∧ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

[反例与反证](../arguments/Frege.lean#L392)　二和负二都满足平方为四，两者不相等。

## 晨星、暮星与同一判断的认识价值

### morning

[《论涵义与指称》1892，27、32 页](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=1>) · [正文第 148 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L148) · [Lean 第 22 行](../arguments/Frege.lean#L22)

> dieselbe sein, aber nicht der Sinn

指称可以相同，涵义有别

晨星、暮星引出等式的认识价值问题。

~~~lean
∀ {I X : Type} (denote : I → X) (a b : I), denote a = denote b → a ≠ b → (∀ p : X → Prop, p (denote a) ↔ p (denote b)) ∧ ∃ q : I → Prop, q a ∧ ¬ q b
~~~

**回译**　给定不同且同指的两种呈现，一切只查对象的性质对它们所指同判。却有检查呈现的条件只接受其一。

**范围**　分开呈现是前提。存在可分条件未断言某人确实无知，亦未把涵义定义成心理状态。

### odysseus

[《论涵义与指称》1892，32–33 页](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=4>) · [正文第 152 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L152) · [Lean 第 31 行](../arguments/Frege.lean#L31)

> hat offenbar einen Sinn

显然有涵义

诗句引入对专名有无指称的疑问。作者保留该名可能有指称。

~~~lean
∀ {X : Type} (p : X → Bool) (n : Option X), (evaluate p n = none ↔ n = none) ∧ (evaluate p n = some false ↔ ∃ a, n = some a ∧ p a = false)
~~~

**回译**　对全定义的二值谓词，普通述谓缺值恰在名缺指称时，取假恰在名有所指且该对象不满足谓词时。

**范围**　仅给出一条局部求值规则。缺值不是第三个真值。诗的涵义、整体审美及预设投射未编码。

## 同一段话放到「相信」后面

### copernicus

[《论涵义与指称》1892，37 页](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=7>) · [正文第 156 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L156) · [Lean 第 37 行](../arguments/Frege.lean#L37)

> Kopernikus glaubte

哥白尼相信

比较两条可以同时成立的信念报告，其从句通常的真值不同。

~~~lean
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ V p → V q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

**回译**　若人相信这两项，一项假一项真，则相信既不一律担保真也不一律担保假，两项有别。

**范围**　以例中判断作输入。没有从这一对恰巧都能换入的从句推出一条普遍替换律。

**试改**　拿掉一假一真的前提，只凭 p、q 都被相信，就断定所信并非全真也并非全假，且 p、q 有别。

~~~lean
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

[反例与反证](../arguments/Frege.lean#L400)　只有一个取值且所信都真时，重复把它作为两项输入，也满足删改后余下的前提。

## 值程、概念外延和基本规律 V

### horizontalLaw

[《算术基本规律》卷一 §§5–6，1893 年，第 9–10 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=46>) · [正文第 170 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L170) · [Lean 第 212 行](../arguments/Frege.lean#L212)

> Wenn Δ ein Wahrheitswerth ist

若 Δ 是真值。

横线单取真为真，其余为假。否定记号从这一规定起讲。取二作非真值的例子。

~~~lean
∀ t : Item, (horizontal t = t ↔ t = .yes ∨ t = .no) ∧ horizontal (horizontal t) = horizontal t ∧ stroke (stroke t) = horizontal t ∧ stroke (horizontal t) = stroke t ∧ stroke (stroke (.numeral 2)) ≠ .numeral 2
~~~

**回译**　横线恰保持两个真值。重复横线无变化。两次否定等于一次横线。在否定前先加横线也不改变结果。数二经两次否定并不回到二。

**范围**　把两真值与整数标签分开作一个小对象域。横线的作用不等于断定。这里只计算指称，没有把两层否定的表述同原句逐字同一。

### rename

[《算术基本规律》卷一 §10，第 16–17 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=52>) · [正文第 174 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L174) · [Lean 第 220 行](../arguments/Frege.lean#L220)

> Kennzeichen zur Wiedererkennung

再次识别的判准。

用单射重新指派值程，分别记录值程之间的等式和它们与给定对象之间的等式。

~~~lean
∀ {D X : Type} (e : D → X) (r : X → X), (∀ a b, r a = r b → a = b) → (∃ d, r (e d) ≠ e d) → (∀ a b, r (e a) = r (e b) ↔ e a = e b) ∧ ¬(∀ a x, r (e a) = x ↔ e a = x)
~~~

**回译**　后接一个单射并实际移动至少一项，所有成对等式仍同真同假。再同外部指定的对象逐一比较就不可能全都保持。

**范围**　原指派当参数给，既不假定每个条件都已有值程，也不从等式真假相同推得同一涵义。

### singleton

[《算术基本规律》卷一 §10 注一，第 18 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=54>) · [正文第 174 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L174) · [Lean 第 230 行](../arguments/Frege.lean#L230)

> jeder Gegenstand

每一个对象。

把适用于真和假的规定推广到每一个对象，用空概念的外延作检验。

~~~lean
∀ {X : Type} (single : X → X) (z : X), (∀ x, single x ≠ z) → (∃ a, single a ≠ a) ∧ ¬(∀ a, single a = a)
~~~

**回译**　若各单件外延都异于空外延，至少在空外延这个对象上，把单件外延等同于其唯一成员的规定必失效。

**范围**　只需空概念和各单件的分离，未调用第五律的其余实例。用空概念是项目选的特例，原注谈一般值程。

### article

[《算术基本规律》卷一 §11，第 19 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=55>) · [正文第 176 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L176) · [Lean 第 241 行](../arguments/Frege.lean#L241)

> das Argument selbst

自变量自己。

为定冠词的形式对应物明列两案。外延恰收一个对象时取该对象，其他情形把原输入交回。

~~~lean
∀ a b c : Int, Denotes (fun x => x + 3 = 5) a 2 ∧ Denotes (fun x => x*x = 1) b b ∧ Denotes (fun x => x ≠ x) c c
~~~

**回译**　加三得五的唯一整数是二。平方为一有两个解，与自己不同没有解。后两案各交回原本给定的输入。

**范围**　三个整数只代指各次输入，谓词另给。这是对取值规则的局部演示，未给所有概念编制整数外延。日常语言中无指称的名字没有因此获得同样的默认处理。

### enlarged

[《算术基本规律》卷一 §31，第 49–50 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=85>) · [正文第 178 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L178) · [Lean 第 254 行](../arguments/Frege.lean#L254)

> im voraus zu allen

预先及于一切。

原文知道还须包括以后可能引进的函数名。项目问若只检查旧名字能有多少保障。

~~~lean
∃ f : Bool → Option Bool, (∀ x, x = true → ∃ y, f x = some y) ∧ ¬(∀ x, ∃ y, f x = some y)
~~~

**回译**　存在一个在旧输入上总有返回值的运算，加进另一个输入后就不能保证处处有值。

**范围**　这是对缩减检查的反例。它没有断定弗雷格只测了旧输入，也没有重建他对全部原始名字的论证。

### collision

[《算术基本规律》卷二，1903，后记 253–256 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 182 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L182) · [Lean 第 43 行](../arguments/Frege.lean#L43)

> jeder unter den ersten Begriff fallende Gegenstand

落在第一个概念下的每个对象

收到罗素来信后，重审从外延同一返回逐点符合的规则。

~~~lean
∀ {D : Type} (e : (D → Prop) → D), ¬ ∀ F G, e F = e G → ∀ a, F a ↔ G a
~~~

**回译**　若给域上所有谓词在同域内各派一个外延，无法保证外延相同的两谓词在每点都符合。

**范围**　只取第五律在概念上的一个方向。使用全体谓词和对角构造，没有推翻各自有界的外延表示。

### displaced

[《算术基本规律》卷二，后记 262–263 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 184 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L184) · [Lean 第 53 行](../arguments/Frege.lean#L53)

> mit Ausnahme des Umfanges des ersten Begriffes

把第一个概念的外延本身除外

弗雷格修订规则。下列移位检验由本项目另构。

~~~lean
∀ {D : Type} (f : D → D), (∀ x y, f x = f y → x = y) → (∀ x, f x ≠ x) → ∀ e : (D → Prop) → D, ¬ ∀ F G, e F = e G → ∀ a, a ≠ e F → (F a ↔ G a)
~~~

**回译**　若有无不动点的单射，则即使准许同外延谓词在其外延处不同，也无法为全部谓词安排这样的同域外延。

**范围**　用单射移动检查位置。未覆盖缺少该映射的情况。项目的二阶检验不冒充作者自己的后记结论。

## 基本规律 V′ 在概念外延上的限制

### direction

[《算术基本规律》卷二后记第 262 页，式 V′、Va](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 188 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L188) · [Lean 第 377 行](../arguments/Frege.lean#L377)

> Aus diesem Gesetze folgt

从这条规律推出。

按印出的 V′，把满足条件则值程相同这一向另列，检验一项常值指派。

~~~lean
∃ e : (Bool → Prop) → Bool, (∀ p q, (∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x)) → e p = e q) ∧ ¬(∀ p q, e p = e q → ∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x))
~~~

**回译**　有一种二元域指派，例外之外同判总能推出同一外延，同一外延却不能保证在其余点同判。

**范围**　常值指派满足第一个方向。此条件比单要求处处同判就同外延还强，不能将这条单向试验称作修订律的全部。

### movingCode

[《算术基本规律》卷二后记，1903 年，第 262 页，式 V′、V′b](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 196 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L196) · [Lean 第 311 行](../arguments/Frege.lean#L311)

> Ausnahme des Umfanges

把外延本身除外。

项目推演。给两个不同对象和逐点相合即共外延的条件，检验同一外延以外仍须逐点相合会发生什么。

~~~lean
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, (∀ p q, (∀ t, p t ↔ q t) → e p = e q) → ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

**回译**　有两异物，若逐点同判的概念得到相同对象，就不能保证同一对象所代表的各概念只在该对象上才可能不同。

**范围**　以全域概念的外延作记号，需要时往单件添加它。所造移动单射由给定指派推出。域上的所有谓词都可用，此条件须与受限概念系统分开。

### bound

[《算术基本规律》卷二后记第 262 页，所显示的 V′](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 196 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L196) · [Lean 第 361 行](../arguments/Frege.lean#L361)

> im Allgemeinen übertragen

推到一般的情形。

只取取值为真与假的概念。按所印公式先分别排除两个值程，外延已相等时再合为一处。

~~~lean
∀ {X : Type} (e : (X → Prop) → X), revised e → ∀ x y : X, ¬ x ≠ y
~~~

**回译**　若全部概念的外延满足所写的双向判准，就不能有任意两个可区分的对象。

**范围**　结论保持为对不等的否定。正向条件由双向判准本身给出，此证没有额外公理依赖。它只取概念这一段，不预设其他全体函数的一致解释。

### oneObject

[《算术基本规律》卷二后记第 262 页，式 V′](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 198 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L198) · [Lean 第 369 行](../arguments/Frege.lean#L369)

> das Kriterium der Umfangsgleichheit

外延相等的判准。

检验对象域大小条件能否继续减弱。

~~~lean
∃ f : (Unit → Prop) → Unit, revised f
~~~

**回译**　在只有一个对象的域中，可以给每个概念指派一个外延，使两个概念的外延相同当且仅当它们在各自外延以外的每个对象上同真同假。

**范围**　概念全指同一对象，例外之外已没有对象。这个域连相异的真和假都装不下，不能充作全书的解释。

### twoObjects

[《算术基本规律》卷二后记第 262–263 页，式 V′b、V′c](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 198 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L198) · [Lean 第 352 行](../arguments/Frege.lean#L352)

> unter den zweiten Begriff

落在第二个概念下。

只写出同外延推出例外以外逐点同判的一向，再把证明前一步所需的外延性追到 Lean 的依赖表。

~~~lean
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

**回译**　同一对象域至少有两个不同对象。任取从全部谓词到本域的函数，外延相同不足以总保证在这个外延之外处处判得相同。

**范围**　这里用命题与函数外延性使逐点等价的谓词相等，从而让函数给它们同一个值。依赖表有 propext 和 Quot.sound，不可把这一步归给原书。

## 从量到数，从定义到公理

### distances

[《算术基本规律》卷二，§§162–163，159–160 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 218 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L218) · [Lean 第 66 行](../arguments/Frege.lean#L66)

> Umkehrung der Richtung

方向反转

有向距离关系的逆与复合，被用来建立量域的实例。

~~~lean
∀ d e a c : Int, ((∃ b, shift d a b ∧ shift e b c) ↔ shift (d+e) a c) ∧ (shift d a c ↔ shift (-d) c a)
~~~

**回译**　从一点先移 d 再移 e 有一个中间点，恰好等于总共移 d 加 e。反向走原路的位移是原来的负数。

**范围**　以整数坐标演示合成和求逆。没有连续性，不能用它充当全体实数的构造。

## 定义抽走一句以后

### rectangle

[〈论几何学基础〉1903 第一篇，322–323 页](<https://archive.org/download/bub_gb_LaUGAAAAYAAJ/bub_gb_LaUGAAAAYAAJ_djvu.txt>) · [正文第 228 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L228) · [Lean 第 79 行](../arguments/Frege.lean#L79)

> Alle Rechtecke sind Parallelogramme

一切矩形都是平行四边形

弗雷格为追问定义中能否删一条，自己拟的矩形例。

~~~lean
∀ {D : Type} (P Q : D → Prop), (∀ x, (P x ∧ Q x) ↔ Q x) ↔ (∀ x, Q x → P x)
~~~

**回译**　删去第一个标志后，逐点外延不变，当且仅当第二个标志已蕴涵第一个。

**范围**　只查外延。对同一对象域的两种明确定义做比较，未替希尔伯特规定全部术语的解释。

### thresholds

[〈论几何学基础〉1906 年第二篇，第 400–401 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN37721857X_0015/PPN37721857X_0015.pdf#page=407>) · [正文第 232 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L232) · [Lean 第 267 行](../arguments/Frege.lean#L267)

> unter gewissen Umständen beide

在某些情形下两者都……

弗雷格引 Korselt 关于独立的措辞，再试大于一和大于零两条件。

~~~lean
(∃ x : Int, x > 1 ∧ x > 0) ∧ (∃ x : Int, ¬(x > 1 ∧ x > 0)) ∧ (∀ x : Int, x > 1 → x > 0) ∧ ¬(∀ x : Int, x > 0 → x > 1)
~~~

**回译**　有时两式都真，有时不都真。从大于一却仍能推出大于零，反推不成。

**范围**　二、零、一已足够。两式能否同时改变真假，不足以判断给定方向的蕴涵是否失败。没有从这个数例裁定全部几何公理的地位。

## 听见「我受伤了」的人

### foliage

[《思想》1918–19，64、76 页](<https://www.odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Der_Gedanke.pdf#page=4>) · [正文第 248 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L248) · [Lean 第 85 行](../arguments/Frege.lean#L85)

> die Zeit des Sprechens

说话时间

先讨论今天与昨天，后以树叶引出时间补足。

~~~lean
∀ {T : Type} (p : T → Int → Prop) (x : T) (d : Int), (p x (indicated d 0) ↔ p x (indicated (d+1) (-1))) ∧ ¬ (∀ q : T → Int → Prop, q x (indicated d 0) ↔ q x (indicated (d+1) 0))
~~~

**回译**　同一棵树在当日的今天与次日的昨天就任何给定性质同判。若两天都说今天，不能对所有性质保证同判。

**范围**　日作单位，树已指定。没有从同一日期推出整句思想同一，也不预言树叶次日就变色。

## 陪审团只许答一次

### berlin

[〈否定〉第 149、153–154 页](<https://www.fregesociety.org/media/archive/Frege1918-V/Frege1918V.pdf#page=7>) · [正文第 254 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L254) · [Lean 第 273 行](../arguments/Frege.lean#L273)

> nicht in Berlin

不在柏林。

案发时不在柏林与案发时在罗马，分别作两条条件前提的前件。检查两段推论中条件的使用。

~~~lean
∀ b r g : Prop, (¬b → ¬g) → (r → ¬g) → (¬b → ¬g) ∧ (r → ¬g) ∧ (¬b ∨ r → ¬g)
~~~

**回译**　若不在柏林就未犯这桩谋杀，若在罗马也未犯，则分别给出否定的、肯定的小前提都能以同一规则得结论。只知道两者至少一项成立也够。

**范围**　两个条件句都是原例设定，最后的分情况推理是项目增补。没有从地名推出无罪，也未把否定前件错当成否定条件式。

### jury

[〈思想的组合〉1923 年，第 38–39 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=3>) · [正文第 258 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L258) · [Lean 第 282 行](../arguments/Frege.lean#L282)

> den Holzhaufen

这堆木头。

问被告是否故意点燃木堆且故意引起森林火灾。假定陪审团只许对整个问句作一个答复。

~~~lean
∀ p q : Bool, (joint p q = false ↔ (p,q) = (false,false) ∨ (p,q) = (true,false) ∨ (p,q) = (false,true)) ∧ (joint p q = true ↔ p = true ∧ q = true)
~~~

**回译**　若合取为假，两件事可皆假或恰一真。合取为真才要求两件事皆真。

**范围**　把答复看作对合取真值的正确报告。合取假不等于两事均未发生，模型也没有区分事实和证据不足。

### six

[〈思想的组合〉第 38–47 页，尤见第 43–45 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=8>) · [正文第 260 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L260) · [Lean 第 293 行](../arguments/Frege.lean#L293)

> Gedankengefüge

思想的组合。

以原文次序排列六种组合。第六种把第一项当后件、第二项当前件。

~~~lean
∀ x y : Bool, compound x y = [x && y, !x || !y, !(x || y), x || y, y && !x, !y || x] ∧ (compound x y = compound y x ↔ x = y)
~~~

**回译**　六个真值依次为两者都真、至少一假、两者都假、至少一真、第二真而第一假、若第二真则第一真。交换后整列相等恰在两个输入同值时。

**范围**　只算两个本来就可独立判真的思想。结果相等不代表处处同义，六项也没有列尽所有二元真值函数。

### someone

[〈思想的组合〉第 46–47 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=12>) · [正文第 262 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L262) · [Lean 第 300 行](../arguments/Frege.lean#L300)

> „jemand“ und das „er“

「某人」和「他」。

若某人是杀人犯，他便是罪犯。两处词项互相指向。试将两半各自封成一句存在断言。

~~~lean
(∀ p q : Bool → Prop, (∀ x, p x → q x) → (∃ i, p i) → ∃ j, q j) ∧ ¬(∀ p q : Bool → Prop, ((∃ i, p i) → ∃ j, q j) → ∀ x, p x → q x)
~~~

**回译**　在两人域内，逐人蕴涵足以从有人满足前件推出有人满足后件。反向不保，因为两项可能分别由不同人满足。

**范围**　只取两个任意谓词来检验共指。反例不重定义原例的法律概念，也不分析表面结构相同的全部条件句。

## 重新翻开尚未写完的几何草稿

### basePlane

[遗稿〈为算术奠基的新尝试〉，编定 1924–25，Posthumous Writings 英译本 280–281 页，F.9–10](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=148>) · [正文第 270 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L270) · [Lean 第 100 行](../arguments/Frege.lean#L100)

> If the triangle OAC is similar

如果三角形 OAC 相似于所给的三角形

遗稿末尾要求在选定的基底上，表示同一比的点应唯一。项目检查一个弱化读法。

~~~lean
(radii 0 1 = radii 0 (-1) ∧ (1 : Int) ≠ -1) ∧ ∀ i j r s : Int, radii i j = radii r s → signed i j = signed r s → i = r ∧ j = s
~~~

**回译**　固定原点、横轴单位点。上下两点到两端的平方距离各相同，纵坐标不同。若还保留有向面积的两倍，两个整数坐标都唯一。

**范围**　额外取有向面积是项目的充分条件。未从手稿 F.1–9 证明 F.10，未把手稿的两次反射简化为普通边长相等。
