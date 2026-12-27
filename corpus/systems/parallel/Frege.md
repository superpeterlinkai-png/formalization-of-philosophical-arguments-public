# 弗雷格　逐项对读与反例

[回到本章](../Frege.md) · [总目](../README.md) · [定义与证明](../arguments/Frege.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 《论平面内虚形的一种几何表示》

### squareNonneg

[1873 年博士论文《论平面内虚形的一种几何表示》，印本第 6 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN867938544/PPN867938544.pdf#page=7>) · [正文第 11 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L11) · [Lean 第 246 行](../arguments/Frege.lean#L246)

> auf complexe Zahlen anwenden

应用到复数上。

弗雷格指出，比较大小的推论移到复数上要格外审查。把排除负平方所用的条件列出。每个数或其相反数非负，非负数的积非负，两个因子一起变号不改变平方。

~~~lean
∀ {K : Type} (mul : K → K → K) (neg : K → K) (nonneg : K → Prop), (∀ (x : K), nonneg x ∨ nonneg (neg x)) → (∀ (x y : K), nonneg x → nonneg y → nonneg (mul x y)) → (∀ (x : K), mul (neg x) (neg x) = mul x x) → (∀ (x : K), nonneg (mul x x)) ∧ ∀ (b : K), ¬nonneg b → ¬∃ (x : K), mul x x = b
~~~

**回译**　在这三项条件下，每个平方都非负。给定一个不属于非负数的值，就没有数以它为平方。

**范围**　这一步把大小关系在证明中起的作用分离出来。虚数单位的平方是负一，若仍把负一排除在非负数外，就无法保留这几项条件。

### imaginary

[1873 年博士论文，印本第 4–6 页及第 46–47 页图 10](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN867938544/PPN867938544.pdf#page=5>) · [正文第 15 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L15) · [Lean 第 288 行](../arguments/Frege.lean#L288)

> mit ihr dieselben imaginären Punkte bestimmen

同它确定相同的虚点。

取直线为横轴，圆心在 (0,h)，半径平方为 r，置 g＝r−h²。横坐标 a＋bi 满足 x²＝g，就要有 a²−b²＝g 和 ab＝0。

~~~lean
∀ {R : Type} (s : Components R) (d : R), (∀ (a b : R), onSection s (s.neg (squared s d)) a b ↔ a = s.zero ∧ (b = d ∨ b = s.neg d)) ∧ (∀ (a b : R), onSection s s.zero a b ↔ a = s.zero ∧ b = s.zero) ∧ (∀ (a b : R), onSection s (squared s d) a b ↔ b = s.zero ∧ (a = d ∨ a = s.neg d)) ∧ (d ≠ s.zero → d ≠ s.neg d ∧ ∀ (a : R), ¬onSection s (s.neg (squared s d)) a s.zero)
~~~

**回译**　g 为 −d² 时得 di、−di，为零时只得零，为 d² 时得 d、−d。d 非零时，第一种情形的两个交点不同，且无实交点。保持 g 不变，圆心和半径便可一起变而不移动交点。

**范围**　按图 10 的变化另写坐标证明。Components 列出分量上的乘法、减法和序的规律。给定 d 以后推导各式，实数中从正数取平方根、从 2ab＝0 得 ab＝0 两步另用实数的性质。

## 《概念文字》中的判断、内容同一与函数

### quadrature

[《概念文字》§5，1879 年，印本第 5–7 页，兼核布尔遗稿英译第 19 页注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=17>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L27) · [Lean 第 360 行](../arguments/Frege.lean#L360)

> der Mond in Quadratur steht

月亮处于方照位置。

§5 依次记上支 A、下支 B。月相例中，A 是月亮呈半圆形，B 是它处于方照位置。第 7 页又把这个条件式分别放在外层记号的上支和下支。

~~~lean
∀ (A B Γ : Prop), (B → A ↔ A ∧ B ∨ A ∧ ¬B ∨ ¬A ∧ ¬B) ∧ (¬(B → A) ↔ ¬A ∧ B) ∧ (¬(Γ → B → A) ↔ (¬A ∧ B) ∧ Γ) ∧ (¬((B → A) → Γ) ↔ ¬Γ ∧ (B → A)) ∧ (B ∧ ¬A ∧ ¬Γ → (B → A) → Γ)
~~~

**回译**　B→A 排除 A 假而 B 真。放在上支，外式排除 A 假而 B、Γ 都真。放在下支，外式排除 Γ 假而 B→A 真。第 7 页末说要排除的 B 真而 A、Γ 都假，反倒使后一式为真。

**范围**　最后一步依本节开头的规定复核第 7 页第二幅嵌套图的解释。比较布尔演算的遗稿英译本第 19 页注承认 §5 有误，注中未抄出出错的句子。

### cato

[《概念文字》1879，§9，印本第 16–17 页，哥廷根馆藏影印](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=27>) · [正文第 35 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L35) · [Lean 第 21 行](../arguments/Frege.lean#L21)

> dass Cato den Cato tödtete

加图杀死了加图

§9 将记号的某些出现看作可替换的位置，余处的原名保留。用一对位置记下先后，空位一律由同一个自变量填入。

~~~lean
∀ {A T : Type} (verb : A → A → T) (c : A), (subjectGap c ≠ objectGap c ∧ subjectGap c ≠ bothGaps A ∧ objectGap c ≠ bothGaps A) ∧ (∀ (x : A), fill verb (subjectGap c) x = verb x c ∧ fill verb (objectGap c) x = verb c x ∧ fill verb (bothGaps A) x = verb x x) ∧ fill verb (subjectGap c) c = verb c c ∧ fill verb (objectGap c) c = verb c c ∧ fill verb (bothGaps A) c = verb c c
~~~

**回译**　三种空位安排两两有别。填 x 依次得到 R(x,c)、R(c,x)、R(x,x)。以加图 c 自己填入，三次都还原 R(c,c)。

**范围**　分解之别见于哪些位置可以换。这里对任意内容都可作代入，没有指定句子是真是假。

## 1882 年两篇文章中的概念文字与普遍性

### powers

[《论概念文字的目的》，1882 年，第 104–105 页](<https://www.fregesociety.org/media/archive/Frege1882-ZB/Frege1882-ZB.pdf#page=9>) · [正文第 45 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L45) · [Lean 第 390 行](../arguments/Frege.lean#L390)

> alle Quadratwurzeln aus 9 sind vierte Wurzeln aus 81

九的每一个平方根都是八十一的四次根。

从条件式 x²＝9 → x⁴＝81 读出概念从属。拉丁字母管整个判断，原文随即代入一。

~~~lean
(∀ t : Int, t*t = 9 → fourth t = 81) ∧ ((1:Int)*1 ≠ 9 ∧ fourth 1 ≠ 81 ∧ (1*1 = (9:Int) → fourth 1 = 81))
~~~

**回译**　在整数中，凡平方是九的数，四次方就是八十一。一的平方不是九，四次方也不是八十一，条件判断在一上仍然成立。

**范围**　代一时排除前件真而后件假，用到的是一的平方不等于九。

### gothic

[遗稿〈布尔的逻辑演算和概念文字〉，英译本第 18–20 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=17>) · [正文第 52 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L52) · [Lean 第 397 行](../arguments/Frege.lean#L397)

> If every square root of 4 is a 4th root of m, then m must be 16

若四的每个平方根都是 m 的四次根，m 就一定是十六。

「四的每个平方根都是 m 的四次根」整个作前件。遗稿另把 x 的普遍性放到整个判断上，代 m＝17、x＝3 检查。

~~~lean
(∀ k : Int, (∀ z : Int, z*z = 4 → fourth z = k) → k = 16) ∧ ¬(∀ k z : Int, (z*z = 4 → fourth z = k) → k = 16) ∧ (((3:Int)*3 = 4 → fourth 3 = 17) ∧ (17:Int) ≠ 16)
~~~

**回译**　在整数上，前件若对每个 x 成立，由二就是四的平方根，可知 m 为十六。若把全称移到整个判断外，取三和十七，内层条件式成立，外层结论不成立。

**范围**　两个值来自遗稿。内层条件式之所以成立，靠的是三的平方不是四。

### emptyRadical

[《论概念文字的目的》，1882 年，印本第 105 页末两式和第 106 页首句](<https://www.fregesociety.org/media/archive/Frege1882-ZB/Frege1882-ZB.pdf#page=9>) · [正文第 56 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L56) · [Lean 第 408 行](../arguments/Frege.lean#L408)

> wenn jede Quadratwurzel aus x gleich x selber ist

若 x 的每一个平方根都等于 x 本身。

印页 105 末两式都让 x 管整个判断，区别在 a 的普遍性。按每个数都有平方根的数域解释，相反数同平方，只有零等于自身的相反数。

~~~lean
∀ {N : Type} (square neg : N → N) (zero : N), (∀ (x : N), ∃ (a : N), square a = x) → (∀ (a : N), square (neg a) = square a) → (∀ (a : N), neg a = a → a = zero) → (∃ (x : N), x ≠ zero) → (∀ (x : N), (∀ (a : N), square a = x → a = x) → x = zero) ∧ ¬∀ (x a : N), (square a = x → a = x) → x = zero
~~~

**回译**　若 x 的每一个平方根都等于 x，根 a 和 −a 便都等于 x，所以 x＝0。若将 a 的全称移到整句外，对任意非零 x 取 a＝x，内层条件式成立，外层结论却不成立。

**范围**　书页只给出两式和正误判断。这里取复数域所具的几项性质作前提，第二式的代入由我们补出。

## 数的客观性与计数单位

### divided

[《算术基础》§22，1884 年](<https://www.gutenberg.org/cache/epub/48312/pg48312.txt>) · [正文第 92 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L92) · [Lean 第 447 行](../arguments/Frege.lean#L447)

> die Ilias als Ein Gedicht, als 24 Gesänge

把《伊利亚特》看作一首诗、二十四歌。

把《伊利亚特》这个考察对象固定下来，分别按诗、按歌计数。弗雷格给出的数为一和二十四。

~~~lean
∀ {W U : Type} (count : W → U → Nat) (iliad : W) (poem song : U), count iliad poem = 1 → count iliad song = 24 → poem ≠ song ∧ ¬∃ (intrinsic : W → Nat), ∀ (unit : U), count iliad unit = intrinsic iliad
~~~

**回译**　这两种计数所依据的单位有别。只给作品本身配一个数，无法在按诗和按歌计数时都给出应得的数。

**范围**　数目取自 §22，证明用到它们不相等。以何种概念为计数根据及数的对象地位见 §§46、57。

## 存在与唯一是对概念所作的断定

### being

[遗稿〈与 Pünjer 谈存在〉续论，英译本第 63、65–67 页，尤见第 66 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=41>) · [正文第 176 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L176) · [Lean 第 427 行](../arguments/Frege.lean#L427)

> must be superordinate to every concept

必须是每个概念的上位概念。

谈话的续论把「有 F」改读成「有一个存在着的东西是 F」。弗雷格取「不具有存在」作 F，检查改读是否对一切 F 都通用。

~~~lean
∀ {A : Type} (hasBeing : A → Prop), ((∀ (f : A → Prop), (∃ (x : A), f x) ↔ ∃ (x : A), hasBeing x ∧ f x) ↔ ∀ (x : A), hasBeing x) ∧ ((∃ (x : A), ¬hasBeing x) → ¬((∃ (x : A), ¬hasBeing x) ↔ ∃ (x : A), hasBeing x ∧ ¬hasBeing x))
~~~

**回译**　改读对任一概念都保持原来存在判断的真假，当且仅当每个对象都具有附加的规定。若有对象不具备它，改读后的话要求有对象既具备又不具备它。

**范围**　Pünjer 曾以「可以经验」解释存在。这里依英译第 66 页选取概念，考察在原句中加上限定，是否仍能对一切 F 保持原来的真假。

## 〈论概念与对象〉中的「是」与「落在……之下」

### roots

[〈论概念与对象〉1892 年，印本第 199–200 页，四的平方根和三种分解](<https://de.wikisource.org/wiki/Ueber_Begriff_und_Gegenstand>) · [正文第 212 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L212) · [Lean 第 49 行](../arguments/Frege.lean#L49)

> es gibt mindestens eine Quadratwurzel aus 4

四至少有一个平方根

按原文分别标记概念词和带定冠词的完整名称。「至少有一个……」取概念词，「……有满足者」取完整名称。再以四为主词，谈它是某数的平方。

~~~lean
(∃ (x : Int), rootOf 4 x) ∧ (∀ (n : Int), thereIs (Wording.conceptWord (rootOf n)) = isFulfilled (Wording.conceptTitle (rootOf n)) ∧ ((∃ (x : Int), rootOf n x) ↔ isSquare n)) ∧ thereIs (Wording.conceptTitle (rootOf 4)) = none
~~~

**回译**　二是四的平方根。对整数 n，「有 n 的平方根」同「n 的平方根这个概念有满足者」有相同的成立条件，也等价于「n 是某数的平方」。把完整名称径放在第一句概念词的位置，得不到合式的判断。

**范围**　两种词组的句法角色按第 200 页写入定义。公式只检验三种分解的成立条件。原文还说它们表达同一思想。

**编者另设的条件检验**　把「四的平方根这个概念」直接放进「至少有一个……」的空位。

~~~lean
(∃ (x : Int), rootOf 4 x) ∧ (∀ (n : Int), thereIs (Wording.conceptWord (rootOf n)) = isFulfilled (Wording.conceptTitle (rootOf n)) ∧ ((∃ (x : Int), rootOf n x) ↔ isSquare n)) ∧ thereIs (Wording.conceptTitle (rootOf 4)) = some (∃ x, rootOf 4 x)
~~~

[反例与反证](../arguments/Frege.lean#L805)　第 200 页将这个完整名称留给「……有满足者」，前一句须填概念词。

## 〈论涵义与指称〉从同一判断谈起

### morning

[〈论涵义与指称〉1892 年，印本第 27、32 页，晨星与暮星](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=4>) · [正文第 226 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L226) · [Lean 第 61 行](../arguments/Frege.lean#L61)

> könnte den einen Gedanken für wahr, den anderen für falsch halten

可能把一个思想当真，把另一个当假。

晨星与暮星同指。弗雷格请读者设想，尚不知两名同指时，听者会把两句有关太阳照亮天体的话一句当真，一句当假。假定他对同一思想的这两种判断彼此排斥。

~~~lean
∀ {S A T : Type} (denote : S → A) (illumination : S → T) (morningName eveningName : S), denote morningName = denote eveningName → ∀ (accept reject : T → Prop), (∀ (t : T), accept t → ¬reject t) → accept (illumination morningName) → reject (illumination eveningName) → (∀ (p : A → Prop), p (denote morningName) ↔ p (denote eveningName)) ∧ illumination morningName ≠ illumination eveningName ∧ ¬∀ (x y : S), denote x = denote y → illumination x = illumination y
~~~

**回译**　只察看对象，任一性质对两名所指的判定都相同。若有上述听者，两句所表达的思想却须有别，同指替换因而不能总保持思想。

**范围**　听者的反应当作可能的情形。再加上同指替换应保持整句指称的要求，才有下文把思想放在涵义一边的理由。

### odysseus

[〈论涵义与指称〉1892 年，印本第 32–33 页，熟睡的奥德修斯](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=4>) · [正文第 230 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L230) · [Lean 第 79 行](../arguments/Frege.lean#L79)

> "Odysseus wurde tief schlafend in Ithaka ans Land gesetzt" hat offenbar einen Sinn

「奥德修斯熟睡时被送上伊塔卡的海岸」显然有涵义。

把诗句所表达的思想固定下来，另看从名字所指到谓词对这个对象成立与否的那一步。名字有没有指称仍未判定。

~~~lean
∀ {A T : Type} (thought : T) (p : A → Prop) (name : Option A), (ordinary thought p name).fst = (ordinary thought p none).fst ∧ ((ordinary thought p name).snd = none ↔ name = none) ∧ ((ordinary thought p name).snd = some True ↔ ∃ (x : A), name = some x ∧ p x) ∧ ((ordinary thought p name).snd = some False ↔ ∃ (x : A), name = some x ∧ ¬p x)
~~~

**回译**　名字有所指与否不改动这里保留的思想。若没有所指，述谓缺少真值。若有，所指满足谓词时句子为真，不满足时句子为假。

**范围**　按原文固定思想，将名字没有所指记为 none。原文只说奥德修斯一名有没有指称存疑，诗句的涵义明确。

## 从句的指称与整句的思想

### copernicus

[〈论涵义与指称〉1892 年，印本第 36–37 页，哥白尼的两个信念报告](<https://odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Ueber_Sinn_und_Bedeutung.pdf#page=7>) · [正文第 238 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L238) · [Lean 第 91 行](../arguments/Frege.lean#L91)

> Kopernikus glaubte, daß die Bahnen der Planeten Kreise seien

哥白尼相信行星轨道是圆的。

把相信的对象记作从句通常表达的思想。两条关于哥白尼的报告都真。按通常的天文学判断，圆轨道说为假，太阳视运动的解释为真。

~~~lean
∀ {C T : Type} (thought : C → T) (believes trueOf : T → Prop) (orbits motion : C), reported thought believes orbits → reported thought believes motion → ¬trueOf (thought orbits) → trueOf (thought motion) → (reported thought believes orbits ↔ reported thought believes motion) ∧ (¬∀ (r : C), reported thought believes r → trueOf (thought r)) ∧ (¬∀ (r : C), reported thought believes r → ¬trueOf (thought r)) ∧ ∀ (r s : C), thought r = thought s → (reported thought believes r ↔ reported thought believes s)
~~~

**回译**　两条报告同真，却既不能从报告真一概推出所信的思想真，也不能一概推出它假。若两个从句表达同一思想，互换它们便保持这类报告的真假。

**范围**　两条报告在这个例子里碰巧同真。保证替换不改动报告真值的条件，则取所报告的思想相同。

**编者另设的条件检验**　把信念报告的真转给它所报告的思想。

~~~lean
∀ {C T : Type} (thought : C → T) (believes trueOf : T → Prop) (orbits motion : C), reported thought believes orbits → reported thought believes motion → ¬trueOf (thought orbits) → trueOf (thought motion) → (reported thought believes orbits ↔ reported thought believes motion) ∧ (∀ (r : C), reported thought believes r → trueOf (thought r)) ∧ (¬∀ (r : C), reported thought believes r → ¬trueOf (thought r)) ∧ ∀ (r s : C), thought r = thought s → (reported thought believes r ↔ reported thought believes s)
~~~

[反例与反证](../arguments/Frege.lean#L812)　按第 36 至 37 页的例子，哥白尼确曾相信行星轨道是圆的，圆轨道说却是假的。

## 《算术基本规律》卷一的记号、基本规律与算术证明

### horizontalLaw

[《算术基本规律》卷一 §§5–6，1893 年，第 9–10 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=46>) · [正文第 258 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L258) · [Lean 第 461 行](../arguments/Frege.lean#L461)

> Wenn Δ ein Wahrheitswerth ist

若 Δ 是真值。

任一对象都能放在横线和否定记号后。横线遇真取真，其余取假。否定遇真取假，其余取真。

~~~lean
∀ {A : Type} [DecidableEq A] (t f x two : A), f ≠ t → two ≠ t → two ≠ f → (horizontal t f x = x ↔ x = t ∨ x = f) ∧ horizontal t f (horizontal t f x) = horizontal t f x ∧ stroke t f (stroke t f x) = horizontal t f x ∧ stroke t f (horizontal t f x) = stroke t f x ∧ horizontal t f two = f ∧ stroke t f two = t ∧ stroke t f (stroke t f two) ≠ two
~~~

**回译**　横线的值与原对象相等，恰好说明原对象是真或假。再加横线不变，两次否定合为一条横线，否定前的横线也可省去。输入数二依次得假、真，双重否定的值异于二。

**范围**　在对象域中指明真、假、数二互异，未给其余对象分类。辨认能否去掉两次否定时，须保留原输入是真值这一条件。

### rename

[《算术基本规律》卷一 §10，第 16–17 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=52>) · [正文第 262 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L262) · [Lean 第 478 行](../arguments/Frege.lean#L478)

> Kennzeichen zur Wiedererkennung

再次识别的判准。

第 16 页指出，若把原有的值程指派再接上一个单射，重认值程的判准仍然保存。第 17 页把选定的两个不同值程分别派给真和假。

~~~lean
∀ {F O : Type} [DecidableEq O] (e : F → O) (p q : F) (t f : O), e p ≠ e q → t ≠ f → ∃ (s : O → O), s (e p) = t ∧ s (e q) = f ∧ (∀ (u v : F), s (e u) = s (e v) ↔ e u = e v) ∧ (e p ≠ t → s (e p) ≠ e p)
~~~

**回译**　任给两个异值程及相异的真、假，可以重新指派，使前者依次指真和假，而所有值程间的等式仍同真同假。若第一项原来不指真，改派后便与原指称相异。

**范围**　证明先把第一项同真互换，再把第二项当时所指同假互换。这个写法也容纳原来两项中已有真值的情形。

### singleton

[《算术基本规律》卷一 §10 注一，第 18 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=54>) · [正文第 264 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L264) · [Lean 第 503 行](../arguments/Frege.lean#L503)

> unsere Festsetzung so zu verallgemeinern, dass jeder Gegenstand

把我们的规定推广到每一个对象。

依注一，把以值程方式给出的对象 a 也代入「每个对象都是只收它自己的概念的外延」。同一外延所对应的概念必须逐项一致。

~~~lean
∀ {A : Type} (rep : A → (A → Prop) → Prop), (∀ (a : A) (P Q : A → Prop), rep a P → rep a Q → ∀ (x : A), P x ↔ Q x) → ((∀ (a : A), rep a fun (x : A) => x = a) → ∀ (a : A) (P : A → Prop), rep a P → ∀ (x : A), P x ↔ x = a) ∧ ((∃ (a : A), ∃ (P : A → Prop), rep a P ∧ ¬∃ (b : A), ∀ (x : A), P x ↔ x = b) → ¬∀ (a : A), rep a fun (x : A) => x = a)
~~~

**回译**　若这项规定普遍成立，凡以 a 为外延的概念便恰好只收 a。只要已有一个外延所对应的概念并非恰收一项，普遍规定就不能成立。

**范围**　只就已有外延的概念使用第五律的一个方向。注中更一般地以任意给出值程的函数为起点。

### article

[《算术基本规律》卷一 §11，第 19 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=55>) · [正文第 266 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L266) · [Lean 第 527 行](../arguments/Frege.lean#L527)

> das Argument selbst der Werth der Function

以自变量本身作函数的值。

按第 19 页，若输入是只收一个对象的概念的外延，取出该对象。缺少这样的对象，取原输入本身。按这一规定逐项考察本页四个值程。

~~~lean
∀ {O : Type} (course : (Int → Output) → O) (num : Int → O) (theOf : O → O), (∀ (g : Int → Output) (a : Int), onlyAt g a → theOf (course g) = num a) → (∀ (g : Int → Output), (¬∃ (a : Int), onlyAt g a) → theOf (course g) = course g) → theOf (course plusThreeEqFive) = num 2 ∧ theOf (course squareEqOne) = course squareEqOne ∧ theOf (course unlikeItself) = course unlikeItself ∧ theOf (course addThree) = course addThree
~~~

**回译**　加三得五的唯一整数是二。平方等于一至少有一和负一两个解，不同于自身没有解。「加三」处处给数。后面三次所得都是原来的值程。

**范围**　在整数上核对四个函数的取值。各个值程和各个数如何指派给对象，均由参数给出。原文以加号已有适当规定为条件。

### enlarged

[《算术基本规律》卷一 §31，第 49–50 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=85>) · [正文第 268 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L268) · [Lean 第 561 行](../arguments/Frege.lean#L561)

> im voraus zu allen, die etwa noch eingeführt werden mögen

也预先及于所有以后可能引进的。

§31 逐一检查值程名填到等号、横线、否定和条件记号里以后的指称。等式依逐项相等判定。真、假按 §10 也已有各自对应的值程。

~~~lean
∀ {A : Type} [DecidableEq A] (rep : (A → A) → A → Prop), (∀ (F G : A → A) (u v : A), rep F u → rep G v → (u = v ↔ ∀ (x : A), F x = G x)) → ∀ (t f : A), f ≠ t → rep (equalsOne t f t) t → rep (equalsOne t f f) f → ∀ (F G : A → A) (u v : A), rep F u → rep G v → (u = v ↔ ∀ (x : A), F x = G x) ∧ (u = f ↔ ∀ (x : A), F x = equalsOne t f f x) ∧ (horizontal t f u = t ↔ ∀ (x : A), F x = equalsOne t f t x) ∧ (stroke t f u = t ↔ ¬∀ (x : A), F x = equalsOne t f t x) ∧ (conditional t f u v = t ↔ (∀ (x : A), G x = equalsOne t f t x) → ∀ (x : A), F x = equalsOne t f t x)
~~~

**回译**　两个值程相等归于两函数逐项同值。一个值程等于假，归于它的函数同「等于假」逐项同值。横线、否定及条件式的真，分别归于相应函数与「等于真」逐项同值、并非逐项同值、由下支的同值推出上支的同值。

**范围**　对已经给出值程的函数作这些归约。§31 还把以后可能引进的名字一起考虑，这几步没有为所有函数构造值程。

## 《算术基本规律》卷二的实数与量域

### distances

[《算术基本规律》卷二 §§162–164，第 160–161 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 286 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L286) · [Lean 第 135 行](../arguments/Frege.lean#L135)

> die Umkehrung einer Abstandsrelation der Umkehrung der Richtung

有向距离关系求逆，对应方向的反转。

§162 以关系同它的逆相接来说明零，§163 以直线上有向的距离为例，§164 说明为何还须考察合成关系有没有实例。

~~~lean
∀ {A : Type} (R S : A → A → Prop), (∀ (a c : A), converse (follow R S) c a ↔ follow (converse S) (converse R) c a) ∧ (inhabitedRel (follow R S) ↔ ∃ (b : A), (∃ (a : A), R a b) ∧ ∃ (c : A), S b c) ∧ (¬inhabitedRel R → ¬inhabitedRel (converse R) ∧ ¬inhabitedRel (follow R (converse R))) ∧ ((∀ (a c b : A), R a b → R c b → a = c) → ∀ (a c : A), follow R (converse R) a c ↔ a = c ∧ ∃ (b : A), R a b)
~~~

**回译**　逆转合成后的路程，可以倒换次序逐段逆转。合成有实例，恰在有一点既是前一段的终点又是后一段的起点。空关系求逆或同其逆合成仍为空。若终点能确定起点，关系同其逆相接恰在原来能出发的点上给出恒等关系。

**范围**　这里用有序对说明关系的外延。最后一步明确用到同一有向距离和终点只能定出一个起点，未假定给定的关系已经组成量域。

## 卷二后记对基本规律 V 的重审

### collision

[《算术基本规律》卷二，1903，后记 253–256 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 302 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L302) · [Lean 第 107 行](../arguments/Frege.lean#L107)

> jeder unter den ersten Begriff fallende Gegenstand auch unter den zweiten falle

落在第一个概念下的每个对象也都落在第二个概念下。

第 253 页问，从两个概念有同一外延，是否总能推出落在第一个概念下的对象也落在第二个概念下。第 254 页考察所有不属于自身的类的类。

~~~lean
∀ {A : Type} (ext : (A → Prop) → A), ¬∀ (P Q : A → Prop), ext P = ext Q → ∀ (x : A), P x → Q x
~~~

**回译**　若给全部谓词在原来的对象域里各取一个外延，从外延相同到第一个概念的每个实例也是第二个概念的实例，这一步不可能通行。

**范围**　证明取概念 D，收下是某个概念的外延却不落在那个概念下的对象。在 D 自己的外延处只须应用一次从前一个概念到后一个概念的推论。

## 本项目对修订式 V′ 的检验

### direction

[《算术基本规律》卷二后记，第 262 页 V′、Va、V′b、V′c 及第 263 页真值规定](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 312 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L312) · [Lean 第 785 行](../arguments/Frege.lean#L785)

> Aus diesem Gesetze folgt (Va)

从这条规律推出 Va。

只给一对概念和它们各自的外延，按第 262 页的印式 V′ 推出原文所列的 Va、V′b、V′c。再代入第 263 页保留的两个约定。

~~~lean
∀ {A : Type} (P Q : A → Prop) (p q : A), pairLaw P Q p q → ((∀ (x : A), P x ↔ Q x) → p = q) ∧ (p = q → ∀ (x : A), x ≠ p → (P x ↔ Q x)) ∧ (p = q → ∀ (x : A), x ≠ q → (P x ↔ Q x)) ∧ ((∀ (x : A), P x ↔ x = p) → (∀ (x : A), Q x ↔ x = q) → p = q)
~~~

**回译**　处处同判便有同一外延。若外延相同，除去第一个或除去第二个外延，余处都同判。若两个概念各只收自己的外延，印式还会要求两个外延相等。

**范围**　最后一步为项目推论。使真、假分别成为只收真、只收假的概念的外延，便会由此得到真等于假。这里用的是 V′ 印式从例外以外同判推到同外延的方向。

### displaced

[《算术基本规律》卷二，后记 262–263 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ_djvu.txt>) · [正文第 314 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L314) · [Lean 第 117 行](../arguments/Frege.lean#L117)

> mit Ausnahme des Umfanges des ersten Begriffes

把第一个概念的外延本身除外

第 262–263 页容许在同一外延本身这一点上出现例外。下面是项目沿第 254 页的推理所作的变动，另用一个把每个对象移开的单射。

~~~lean
∀ {A : Type} (s : A → A), (∀ (a b : A), s a = s b → a = b) → (∀ (a : A), s a ≠ a) → ∀ (ext : (A → Prop) → A), ¬∀ (P Q : A → Prop), ext P = ext Q → ∀ (x : A), x ≠ ext P → P x → Q x
~~~

**回译**　若有这样的单射，且每一谓词在本域中都有外延，即使除去了共同的外延，也不能通行地把第一个概念的其余实例都归入第二个概念。

**范围**　把 D 中的「是某个概念的外延」换成「是某个概念的外延经单射移到的位置」。单射性使两个外延相同，移动又使检查的点避开这个外延。

### movingCode

[《算术基本规律》卷二后记，第 262 页右栏，V′、Va、V′b](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 322 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L322) · [Lean 第 707 行](../arguments/Frege.lean#L707)

> mit Ausnahme des Umfanges des ersten Begriffes

把第一个概念的外延本身除外。

从 V′ 抽出 Va 及共同外延以外须同判的条件。以下是项目的推演，前提还包括域中有两个不同的对象，并能给每个谓词取外延。

~~~lean
∀ {X : Type} (i j : X), i ≠ j → ∀ e : (X → Prop) → X, (∀ p q, (∀ t, p t ↔ q t) → e p = e q) → ¬∀ p q, e p = e q → ∀ t, t ≠ e p → (p t ↔ q t)
~~~

**回译**　若处处同判的概念有同一外延，就不能再让同一外延的概念在这个外延之外都同判。

**范围**　令 a 为全域的外延，h(x) 为只收 x 的概念的外延。在 h(x) 等于 x 时给这个概念添进 a，所得各概念的外延构成上一步需要的单射。

### bound

[《算术基本规律》卷二后记第 262 页，所显示的 V′](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 322 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L322) · [Lean 第 764 行](../arguments/Frege.lean#L764)

> im Allgemeinen übertragen, gelangen wir zu dem Grundgesetze

推广到一般情形，便得到这条基本规律。

按印式 V′ 先分别排除两个值程，再检查两函数的值是否相同。项目把函数限于概念，以 revised 表示对域上全部谓词都采用这项双向判准。

~~~lean
∀ {X : Type} (e : (X → Prop) → X), revised e → ∀ x y : X, ¬ x ≠ y
~~~

**回译**　若有这样的外延指派，论域里便找不到两个不同对象。

**范围**　从印式右边推向左边得到 Va。反过来，两个外延已相同时，可把排除的两处合为一处。接上前面构造单射的推理，结论写成对不等的否定。

### twoObjects

[《算术基本规律》卷二后记第 262–263 页，式 V′b、V′c](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 324 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L324) · [Lean 第 749 行](../arguments/Frege.lean#L749)

> auch unter den zweiten Begriff fällt

也落在第二个概念下。

第 262 页把从一个概念到另一个概念的包含分两个次序陈述。以下是项目在两个对象相异且全部谓词都有外延的解释下所作的推演。

~~~lean
∀ {A : Type} (u v : A), u ≠ v → ∀ (ext : (A → Prop) → A), ¬∀ (P Q : A → Prop), ext P = ext Q → ∀ (x : A), x ≠ ext P → P x → Q x
~~~

**回译**　即使只规定同外延时第一个概念在这个外延以外的每个实例都在第二个概念之下，这项规定也不能通行。

**范围**　交换两个概念，便得相反的包含。其余各点于是同判。处处同判即同外延这一步另借 Lean 的命题外延性和函数外延性。

### oneObject

[《算术基本规律》卷二后记第 262 页，式 V′](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>) · [正文第 324 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L324) · [Lean 第 774 行](../arguments/Frege.lean#L774)

> das Kriterium der Umfangsgleichheit

外延相等的判准。

把上一步的结论同只有一件对象时的外延指派合起来，给出项目所读的概念部分满足 V′ 的条件。

~~~lean
∀ (A : Type), (∃ (e : (A → Prop) → A), revised e) ↔ ∃ (a : A), ∀ (b : A), b = a
~~~

**回译**　能给论域中一切谓词指派符合印式的外延，恰好在这个论域只有一个对象的情形。

**范围**　用全域的外延得出至少有一个对象，再由经典逻辑把不可能相异化为相等。反方向只要把每个外延都指派给唯一的对象。这个论域容不下相异的真、假。

## 〈论几何学基础〉中的定义、公理与独立性

### rectangle

[〈论几何学基础〉1903 第一篇，322–323 页](<https://archive.org/download/bub_gb_LaUGAAAAYAAJ/bub_gb_LaUGAAAAYAAJ_djvu.txt>) · [正文第 342 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L342) · [Lean 第 165 行](../arguments/Frege.lean#L165)

> Alle Rechtecke sind Parallelogramme

一切矩形都是平行四边形

第 322–323 页把矩形的定义分成两条。定义完成后，两条都能据定义断定。删去第一条，余句的主词已另有所指。

~~~lean
∀ {D : Type} (par right : D → Prop), obtained (Generalization.mk (fullRectangle par right) par) ∧ obtained (Generalization.mk (fullRectangle par right) right) ∧ obtained (Generalization.mk right right) ∧ ((∃ (x : D), right x ∧ ¬par x) → Generalization.mk (fullRectangle par right) right ≠ Generalization.mk right right)
~~~

**回译**　按两个标志合成的定义，矩形都是平行四边形，也都有一对相互垂直的边。只留后一标志后，第二句仍真。若有具备后一标志而欠缺前一标志的图形，两句虽同真，主词概念已不同。

**范围**　这里把一般句记为主词概念与所说标志的组合。以图形能否落在概念下区别两个主词。弗雷格由词义改变进一步论到余句表达的思想也改变。

### thresholds

[〈论几何学基础〉1906 年第二篇，第 400–401 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN37721857X_0015/PPN37721857X_0015.pdf#page=407>) · [正文第 348 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L348) · [Lean 第 584 行](../arguments/Frege.lean#L584)

> wenn sie unter gewissen Umständen beide, unter anderen Umständen nicht beide bestehen

若在某些情形下两者都成立，在另一些情形下两者不都成立。

第 400 页引 Korselt 对独立的说明。弗雷格先核对 a 大于一与 a 大于零，再换成 a 大于零与 a 小于一，分别追查概念间的从属。

~~~lean
∀ {A : Type} (less : A → A → Prop), (∀ (x : A), ¬less x x) → (∀ (x y z : A), less x y → less y z → less x z) → ∀ (zero one two three : A), less zero one → less one two → less two three → (less one two ∧ less zero two) ∧ (less one three ∧ less zero three) ∧ (¬less one one ∧ less zero one) ∧ (¬less one zero ∧ ¬less zero zero) ∧ subordinate (less one) (less zero) ∧ ¬subordinate (less zero) (less one) ∧ (¬subordinate (less zero) fun (x : A) => less x one) ∧ ¬subordinate (fun (x : A) => less x one) (less zero)
~~~

**回译**　在二和三上，头两个条件都真。在一上仅后一个真，在零上都假。大于一从属于大于零，反过来不成立。大于零与小于一则彼此都不从属，分别用一和零就能看出。

**范围**　四个数及两对条件都据原页。证明只用零、一、二、三的次序和小于关系的传递性、非自反性，适用于原例所在的数域。

## 〈思想〉中的真、思想与把握思想

### foliage

[《思想》1918–19，64、76 页](<https://www.odysseetheater.org/ftp/bibliothek/Philosophie/Frege/Frege_Der_Gedanke.pdf#page=4>) · [正文第 368 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L368) · [Lean 第 178 行](../arguments/Frege.lean#L178)

> die Zeit des Sprechens Teil des Gedankenausdrucks

说话时间构成思想表达的一部分。

第 64 页把说话时间列入思想的表达。次日重述时，「今天」须改成「昨天」。第 76 页以树叶半年后转变的情形说明怎样辨认所断定的思想。

~~~lean
∀ {Tree Day Thought : Type} (leafy : Tree → Day → Thought) (trueOf : Thought → Prop) (tree : Tree) (yesterday : Day → Day) (today tomorrow later : Day), yesterday tomorrow = today → trueOf (leafy tree today) → ¬trueOf (leafy tree later) → leafy tree (yesterday tomorrow) = leafy tree today ∧ trueOf (leafy tree (yesterday tomorrow)) ∧ leafy tree (yesterday tomorrow) ≠ leafy tree later
~~~

**回译**　次日的「昨天」指回今天，所重述的还是今天这棵树枝叶青绿的思想。若今天说这话为真，半年后照原样说那时的树却为假，两次所表达的思想就不同。

**范围**　把所说的树、所指的日期作为思想的两个参数。真假由思想本身确定。第 76 页的季节变化是作者取来答复异议的情形。

## 〈否定〉中的假思想与否定判断

### berlin

[〈否定〉1918–19 年，第 149 页，两段谋杀案推论](<https://www.fregesociety.org/media/archive/Frege1918-V/Frege1918V.pdf#page=7>) · [正文第 382 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L382) · [Lean 第 600 行](../arguments/Frege.lean#L600)

> Wenn der Angeklagte zur Zeit des Mordes nicht in Berlin geweſen iſt

若被告在谋杀案发时不在柏林。

第 149 页并排写出两段推论。第一段小前提说被告案发时不在柏林，第二段小前提说他当时在罗马。两段各有与自己小前提相应的条件句。

~~~lean
∀ (inBerlin inRome guilty : Prop), ((¬inBerlin → ¬guilty) ∧ ¬inBerlin → ¬guilty) ∧ ((inRome → ¬guilty) ∧ inRome → ¬guilty)
~~~

**回译**　在每一段里，断定条件句，又断定它的前件，便能推出被告没有犯这件谋杀案。两次应用同一个推理规则，前一次拿否定的思想作前件。

**范围**　证明分开写出每段自己的两个前提。并列这两段，是为了展示陈述推论规则时无需另分肯定前提和否定前提。

## 〈思想的组合〉中的复合思想与替换

### jury

[〈思想的组合〉1923 年，第 38、40–41 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=3>) · [正文第 392 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L392) · [Lean 第 610 行](../arguments/Frege.lean#L610)

> den Holzhaufen abſichtlich in Brand geſetzt und abſichtlich einen Waldbrand bewirkt

故意点燃木堆并故意引起森林大火。

第 38 页问陪审员，被告是否故意点燃木堆并故意引起森林大火。若只准回答一次，是非所及就是这个完整的合取。第 41 页另列从合取的否定和第一项真推到第二项假的规则。

~~~lean
∀ (intentWood intentForest : Prop), (intentWood ∧ ¬intentForest → ¬(intentWood ∧ intentForest)) ∧ (intentWood → (¬(intentWood ∧ intentForest) ↔ ¬intentForest)) ∧ (¬(intentWood ∧ intentForest) ↔ ¬intentWood ∨ ¬intentForest)
~~~

**回译**　故意点火而无意引起林火，就须对整个合取答否。若已经知道故意点火，合取为假恰好表明引起林火并非出于故意。只判整个合取为假，所得是至少有一项不真。

**范围**　两个成分各说一种意图。这里依据问句的成立条件推论，同一场火实际烧到了哪里另当别论。

### six

[〈思想的组合〉第 44 页第六种，第 48–49 页总表与相互推导，第 51 页替换](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=9>) · [正文第 394 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L394) · [Lean 第 663 行](../arguments/Frege.lean#L663)

> ein Gefüge ſechſter Art des erſten Gedankens mit dem zweiten

第一个思想与第二个思想的第六种组合。

第 44 页把第五种组合再否定，得到第六种。第 48–49 页说明，随便选六种中的哪一种，同否定合用都足以表达其余各式。第 51 页把同真值替换推广到反复组成的思想。

~~~lean
∀ {A : Type}, (∀ (p q : Prop), (joined Kind.fourth p q ↔ p ∨ q) ∧ (joined Kind.sixth p q ↔ q → p)) ∧ (∀ (k : Kind) (v : A → Prop) (t : Compound A Kind.first), holds v (express k t) ↔ holds v t) ∧ ∀ (k : Kind) (v w : A → Prop), (∀ (p : A), v p ↔ w p) → ∀ (t : Compound A k), holds v t ↔ holds w t
~~~

**回译**　第四种相当于包含同真的「或」，第六种相当于「若第二则第一」。把只用合取和否定写成的任意组合改用六种中的任一种及否定来写，真值不变。再把成分逐一换成同真值的思想，整个组合也保持真值。

**范围**　证明按组合的构成逐步推论。选第六种时，「若 B 则非 A」再加否定就得 A 与 B 同真。这里检验真值，原文还有关于涵义相同的判断。

### someone

[〈思想的组合〉第 46–47 页](<https://www.fregesociety.org/media/archive/Frege1923/Frege1923.pdf#page=12>) · [正文第 396 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L396) · [Lean 第 694 行](../arguments/Frege.lean#L694)

> „jemand“ und das „er“

「某人」和「他」。

「若某人是杀人犯，他就是罪犯」。第 46–47 页指出，「某人」和「他」彼此指引，只有整句表达一个思想。

~~~lean
∀ {A : Type} (murderer criminal : A → Prop), (linked murderer criminal ↔ ∀ (x : A), murderer x → criminal x) ∧ (linked murderer criminal ↔ ¬∃ (x : A), murderer x ∧ ¬criminal x)
~~~

**回译**　先让两处字眼同指一个待定对象，再把整句普遍化，所得是每个杀人犯都是罪犯，也就是不存在既为杀人犯又不是罪犯的人。

**范围**　把同一个变项同时填入两个概念。对指定对象按第六种组合的真值条件判断，再让变项通行。单独拿出来的两段还没有各自表达一个完整的思想。

## 遗稿〈为算术奠基的新尝试〉中的几何认识来源

### basePlane

[遗稿〈为算术奠基的新尝试〉，编者拟年 1924–25，Posthumous Writings 英译本第 280–281 页，F.1–10](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=148>) · [正文第 410 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Frege.md?plain=1#L410) · [Lean 第 216 行](../arguments/Frege.lean#L216)

> If the triangle OAC is similar to the triangle PQR

如果三角形 OAC 同三角形 PQR 相似。

F.8 图中令 M 为原点 O，固定 A、C、D 及直线 CD。项目依 F.1–9 追查，若 F.6 容许前两个辅助点重合，会怎样影响 F.10 的唯一性。

~~~lean
∀ {P L : Type} (mirror : L → P → P), (∀ (l : L) (x : P), mirror l (mirror l x) = x) → (∀ (x y : P), ∃ (l : L), onAxis mirror x l ∧ onAxis mirror y l) → ∀ (o a c d : P) (i j m : L), atCrossing mirror o i j → onAxis mirror a i → ¬onAxis mirror a j → atCrossing mirror c i m → atCrossing mirror d j m → o ≠ c → (∀ (b : P), onAxis mirror b j → ¬onAxis mirror b i → ratioAt mirror o a b o c d) ∧ ((∃ (b : P), ∃ (b' : P), onAxis mirror b j ∧ ¬onAxis mirror b i ∧ onAxis mirror b' j ∧ ¬onAxis mirror b' i ∧ b ≠ b') → ¬∀ (b b' : P), ratioAt mirror o a b o c d → ratioAt mirror o a b' o c d → b = b')
~~~

**回译**　A 在第一条线上而不在第二条线上。若容许上述重合，第二条线上凡不在第一条线上的 B，都能按图使 OAB 同 OCD 相似，从而对应 OC∶OD。只要有两个这样的 B，F.10 所说的唯一性就不能成立。

**范围**　按遗稿英译作条件推论，采用任两点共线、同轴反射两次还原。图中各交点条件见公式。辅助点得否重合须另辨，英译本没有写出 F.10 的证明。
