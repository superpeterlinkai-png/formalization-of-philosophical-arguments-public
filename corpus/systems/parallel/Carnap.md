# 卡尔纳普　逐项对读与反例

[回到本章](../Carnap.md) · [总目](../README.md) · [定义与证明](../arguments/Carnap.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 三维空间与一阶决定关系

### dimensions

[〈空间的三维性与因果性〉第四部分，原刊页 128–129，转写本 PDF 第 35–36 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=25>) · [正文第 47 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L47) · [Lean 第 335 行](../arguments/Carnap.lean#L335)

> mindestens gleich 4

至少等于四

取 g 上一点 E。g 是自由类，作者把它在 E 处的维数取作至少三。经过 E 的各自由类在该点的维数以 p 为最大，总维数 D 减 p 就是该点的决定度。

~~~lean
∀ (free : Nat → Prop) (g p D k : Nat), free g → 3 ≤ g → LargestFree free p → D = p+k → (3 ≤ p ∧ k+3 ≤ D ∧ (k = 1 → 4 ≤ D ∧ (D = 4 ↔ p = 3)))
~~~

**回译**　由 g 这一项就得 p 至少为三。若决定度为 k，则 D 至少为 k＋3。选定齐次一阶的决定关系，D 就至少为四，恰为四当且仅当 p 为三。

**范围**　原刊和转写本页图都作 p ≥ 3。这里从 g 为自由类及其维数下界推起。配属能否传递限制、邻近关系在什么区域内保留，都要靠前文另作论证。

### moreSpace

[〈空间的三维性与因果性〉第四部分末，原刊页 129–130，转写本 PDF 第 36 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=25>) · [正文第 49 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L49) · [Lean 第 342 行](../arguments/Carnap.lean#L342)

> nicht weniger als drei Dimensionen

不少于三个维度

论文末段把时间取为一维。一方面从所选的物理因果性推出空间维数的下界，另一方面从给空间的上界推出决定度的上界。

~~~lean
∀ (free : Nat → Prop) (g p space k : Nat), free g → 3 ≤ g → LargestFree free p → space+1 = p+k → (k = 1 → 3 ≤ space) ∧ (space ≤ 3 → k ≤ 1)
~~~

**回译**　在同一自由类和最大维数条件下，总维数为 s＋1，s 是空间维数。若决定度为一，s 至少为三。若 s 至多为三，决定度至多为一。

**范围**　第一句用一阶性，第二句用空间至多三维。保留一个时间维是原文另行说明的假定。

## 从相似圈到共同的质

### smallerSide

[《世界的逻辑构造》§112，德文页 153，构造式、释文与虚拟构造](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=44>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L95) · [Lean 第 5 行](../arguments/Carnap.lean#L5)

> einen beträchtlichen Teil (mindestens die Hälfte des einen)

共有相当一部分，至少占其中一圈的一半

虚拟构造把有相当部分重合的两圈分成交集和两块余部。定义中的第一条则先指定一个候选类 k，再看一个圈收进了 k 的几分之几。

~~~lean
∀ (c a b : Nat), (0 < c ∧ c < a ∧ c < b) → (((2*c ≥ a ∨ 2*c ≥ b) ↔ 2*c ≥ min a b) ∧ (((2*c ≥ a ∨ 2*c ≥ b) ∧ (2*c ≥ a → c = a)) ↔ b ≤ 2*c ∧ 2*c < a) ∧ (((2*c > a → c = a) ∧ ¬ (2*c ≥ a → c = a)) ↔ 2*c = a))
~~~

**回译**　两圈各有 a、b 项，共 c 项。若共有项和两块余部都非空，达到分割比例就等于 c 至少有较小圈的一半。以 a 圈为候选，既要分割又符合释文第一条在 b 圈上的要求，恰在 c 达到 b 的一半而不到 a 的一半时。构造式允许而释文不允许的临界情形正是 c 等于 a 的一半。

**范围**　只算这两个圈之间的关系。判断 k 是否为质类，还要逐圈核对第一条，另按第二条逐项排除类外的体验。

**编者另设的条件检验**　把虚拟构造「至少占其中一圈的一半」在以较小圈计算时收紧为「超过一半」。

~~~lean
∀ (c a b : Nat), (0 < c ∧ c < a ∧ c < b) → (((2*c ≥ a ∨ 2*c ≥ b) ↔ 2*c > min a b) ∧ (((2*c ≥ a ∨ 2*c ≥ b) ∧ (2*c ≥ a → c = a)) ↔ b ≤ 2*c ∧ 2*c < a) ∧ (((2*c > a → c = a) ∧ ¬ (2*c ≥ a → c = a)) ↔ 2*c = a))
~~~

[反例与反证](../arguments/Carnap.lean#L896)　反查取两圈各两项，共一项。交集正好占各圈的一半，落在虚拟构造要求分割的范围内。改用严格大于，结果会漏掉这一对。

### outsideTest

[《世界的逻辑构造》§81，德文页 115，参 §112 页 153](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=6>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L97) · [Lean 第 16 行](../arguments/Carnap.lean#L16)

> in dem k enthalten ist, zu dem x aber nicht gehört

该圈包含 k，x 却不属于它

§81 想从重叠中取得尽可能大的类。第二条规定，凡不在 k 内的体验，都要找得到一圈收进整个 k，却不收这一项。

~~~lean
∀ {A : Type} (C : (A → Prop) → Prop) (K : A → Prop), (∀ u, ¬ K u → ∃ d, C d ∧ (∀ z, K z → d z) ∧ ¬ d u) ↔ ∀ u, K u ↔ Envelope C K u
~~~

**回译**　按这条规定，每个类外项都落在某一个包住 k 的圈以外。反过来，若包住 k 的圈的交就是 k，也能给每个类外项找到这样的圈。

**范围**　用经典逻辑，交集相对于全部基本体验来取。若没有类外项，第二条本身不给出任何包围圈。极大性还须连同第一条和所给的体验结构来考察。

## 记录句、观察和检验的终点

### pendulum

[〈论记录句〉，方法 B 下的摆例，转写本 PDF 第 10–11 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1932-7.pdf#page=11>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L207) · [Lean 第 53 行](../arguments/Carnap.lean#L53)

> 20 Tb = 63

观测所得二十个周期共六十三秒

P₄ 记下五时三十七分四秒和五时三十八分七秒。两次读数之间摆动二十个周期。卡尔纳普把由此算出的数同按摆长和重力加速度所得的约数比较。

~~~lean
∀ (elapsed observed predicted : Nat), atClock 5 38 7 = atClock 5 37 4 + elapsed → 20*observed = 100*elapsed → predicted = 314 → elapsed = 63 ∧ observed = 315 ∧ observed = predicted + 1 ∧ 100*elapsed = 20*predicted + 20
~~~

**回译**　两次读数相隔六十三秒。每周期按百分之一秒计为 315，比文中算得的 314 多一个单位，二十个周期合计多五分之一秒。

**范围**　所链转写本叙述中写 980，根式中写 981。两值配上摆长 245.3 厘米，均可约取 3.14 秒。证明沿用这个约数，原文看装置的观测精度来评价差额。

### conflict

[〈真与经受检验〉页 20–21，第二步](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-5.pdf#page=4>) · [正文第 217 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L217) · [Lean 第 350 行](../arguments/Carnap.lean#L350)

> entweder der neue Satz oder mindestens einer der früheren schon anerkannten Sätze

新句或先前已接受的句子中的至少一句

第一步由所见提出「书桌上有一把钥匙」。第二步拿已经接受的句子同它核对。卡尔纳普把这一步称为辅助性的、通常起调节作用的工作。

~~~lean
∀ {S W : Type} (V : S → W → Prop) (before after : S → Prop) (n : S), (¬ ∃ w, V n w ∧ ∀ s, before s → V s w) → (∃ w, ∀ s, after s → V s w) → ¬ after n ∨ ∃ s, before s ∧ ¬ after s
~~~

**回译**　若新句与全部旧句没有共同成立的情形，而复查后保留的句子有，就必有新句未获保留，或至少一条旧句已被撤回。

**范围**　按有无共同模型理解相容。即使复查时补入别的句子，推论也成立。应当撤回哪一句，作者留给方法论规则处理。

## 物理定律在数学演算与物理演算中的位置

### closure

[《语义学笔记》1972 年刊本，页 6–7，V (1)–(8)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1972-1.pdf#page=5>) · [正文第 237 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L237) · [Lean 第 376 行](../arguments/Carnap.lean#L376)

> the closure of the union of Ki with the class of primitive sentences

前提类与初始句类之并的闭包

《语义学笔记》先逐行规定有限推导，再用封闭类的交说明可导句的全体。一步推理可以引用前面若干行。取前提为空便得到证明。

~~~lean
∀ {S : Type} (ax prem : S → Prop) (rule : List S → S → Prop) (q : S), Derivable ax prem rule q ↔ ∀ v : S → Prop, (∀ s, ax s → v s) → (∀ s, prem s → v s) → (∀ xs s, rule xs s → (∀ t, t ∈ xs → v t) → v s) → v q
~~~

**回译**　q 是某个有限推导的末句，当且仅当每个含初始句、含前提且对直接推理封闭的类都含 q。正向逐行推。反向把各输入句的有限推导前后接起来，补上新的一行，所有可导句就成了一个封闭类。

**范围**　为使添行方便，推导倒序存放，表头为最新一行。每步所据的前行用有限表列出，条数随规则而变。

### switchLaw

[《逻辑和数学的基础》§19 页 188，§23 页 201–202](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=61>) · [正文第 239 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L239) · [Lean 第 429 行](../arguments/Carnap.lean#L429)

> But here in D2 they belong to the axioms of the calculus

在 D₂，这些定律列入演算的公理

D₁ 把热胀定律和铁的膨胀系数定律同观测报告一起列作前提。D₂ 采用物理演算，把两条定律列作公理，前提只余单称报告。

~~~lean
∀ {S : Type} (math law data : S → Prop) (r : List S → S → Prop) (q : S), Derivable math (fun s => data s ∨ law s) r q ↔ Derivable (fun s => math s ∨ law s) data r q
~~~

**回译**　保持数学初始句、定律、报告和直接推理规则不变。无论把定律放在前提中还是初始句中，求闭包时都从同一批句子起步，所以能推出同样的结论。

**范围**　只比较演算内的可导性。按通常解释应用这个物理演算，物理公理本身仍然要经受经验检验。

### rod

[《逻辑和数学的基础》§23 页 201–202，D₂ (1)–(14)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=62>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L243) · [Lean 第 445 行](../arguments/Carnap.lean#L445)

> the increase in the length of c from 10:00 to 10:10 A.M. is 0.6 cm

c 从上午十时到十时十分增长零点六厘米

D₂ 的五条前提给出固体、铁、初温、末温和初长。由 A₂ 得膨胀系数，把它和测量结果代入 A₁ 给出的初末长度关系。

~~~lean
∀ {X : Type} (solid iron : X → Prop) (temp len : X → Nat → Int) (k : X → Int), expansion solid temp len k 0 600 → (∀ x, solid x → iron x → k x = 12) → ∀ (c : X), solid c → iron c → temp c 0 = 300 → temp c 600 = 350 → len c 0 = 10000 → k c = 12 ∧ len c 600 - len c 0 = 6
~~~

**回译**　以毫米计，初长一万，时刻零到六百秒，绝对温度由三百升到三百五十。铁棒的膨胀系数是百万分之十二，六百秒时比原长多六毫米，即零点六厘米。

**范围**　只用 A₁ 对这两个时刻从初长推末长的实例。系数乘一百万后按整数计算。作者提出另量末长，以便检验这个预测。

### withoutFive

[《逻辑和数学的基础》§23 页 201，D₂ (5)(9)(11)(12)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=61>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L243) · [Lean 第 455 行](../arguments/Carnap.lean#L455)

> lg (c, 0) = 1,000

时刻零，c 的长度是一千厘米

所链转写本第十二行旁印 (9)(11)(12)。第九行仍保留初长为变项，第十一行给出系数。第十二行右边的一千厘米见第五行。

~~~lean
∀ {X : Type} (solid iron : X → Prop) (temp len : X → Nat → Int) (k : X → Int), expansion solid temp len k 0 600 → (∀ x, solid x → iron x → k x = 12) → ∀ (c : X), solid c → iron c → temp c 0 = 300 → temp c 600 = 350 → (len c 600 - len c 0 = 6 ↔ len c 0 = 10000)
~~~

**回译**　照第九、十一行保留固态、铁和两次温度读数，伸长六毫米恰好等于要求初长一万毫米。由初长求增量用上一条推导，反向从同一个热胀式解回初长。

**范围**　这里按文中的线性公式和例中数值作精确演算。第十二行所需的引文据式意补读为 (5)(9)(11)，未据转写本推定初刊的印字。

## 用还原句引入倾向概念

### burnt

[〈可检验性与意义〉上，§7 页 440–441，§§8–9 页 442–445](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-10a.pdf#page=22>) · [正文第 249 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L249) · [Lean 第 71 行](../arguments/Carnap.lean#L71)

> a certain match which I completely burnt yesterday

我昨天已烧尽的一根火柴

一根木火柴昨天已烧完。用「凡浸水便溶解」定义可溶，就会把它列为可溶。R 把浸水移到双条件之外。§9 又从别的木块接回这根火柴。

~~~lean
∀ {X T S : Type} (dip dissolves : X → T → Prop) (mat : X → S) (stick : X), (∀ t, ¬ dip stick t) → ((∀ t, dip stick t → dissolves stick t) ∧ (∀ d : Prop, Trial (dip stick) (dissolves stick) d) ∧ (∀ soluble, Trials dip dissolves mat soluble → (∃ y t, mat y = mat stick ∧ dip y t ∧ ¬ dissolves y t) → ¬ soluble (mat stick)) ∧ ((∃ p, Trials dip dissolves mat p) → ∀ x, (∀ y, mat y = mat x → ∀ t, ¬ dip y t) ↔ ∀ d : Prop, ∃ p, Trials dip dissolves mat p ∧ (p (mat x) ↔ d)))
~~~

**回译**　火柴从未入水，定义 D 的右边便真，R 则容许可溶和不可溶两种解释。若同种材料的可溶性相同，且有同种木料入水而未溶，便能据 R 判火柴不可溶。只要这一套还原句和定律相容，一种材料仍容许两种解释，恰在它制成的物件从未有一件入过水时。

**范围**　§8 定义 10(c) 要求入水这种试验本身在逻辑上和物理上可能。§9 另加的经验定律，在这里写成给每种材料规定一种可溶性，只在试验过的材料上受到试验结果约束。

### linked

[〈可检验性与意义〉上，§9 页 444–445](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-10a.pdf#page=27>) · [正文第 257 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L257) · [Lean 第 102 行](../arguments/Carnap.lean#L102)

> the quantity of silver separated in one minute

一分钟内析出的银量

同一电流强度可由不同方法测得。各方法各有一条双向还原句。把磁针偏转和一分钟的析银量各自换算后，两条还原句就把这两项观察联系起来。

~~~lean
∀ {I V : Type}, Nonempty V → ∀ (run : I → Prop) (reading : I → V), ((∃ a, Gauges run reading a) ↔ ∀ i j, run i → run j → reading i = reading j) ∧ ((∃ i, run i) → ∀ a b, Gauges run reading a → Gauges run reading b → a = b)
~~~

**回译**　给定非空的量值范围。所有实际满足试验条件的方法都能用同一个电流值来解释，当且仅当这些方法换算出的读数两两相等。只要已有一项适用，这个值就至多有一个。

**范围**　按同一电流状态和准确换算来推。无一方法适用时，任何量值都符合这些条件句。换算关系要由具体的测量方法给出。

## 状态描述、内涵与意义公设

### jack

[〈意义公设〉页 65–70，例 (1)–(4)、(5c)、P₁、P₂、(6)、(10) 后的例子及 (11)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-5.pdf#page=1>) · [正文第 281 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L281) · [Lean 第 120 行](../arguments/Carnap.lean#L120)

> If Jack is a bachelor, then he is not married

如果杰克是单身汉，他就没有结婚

菲多是黑的或不是黑的，杰克若是单身汉就没有结婚。卡尔纳普用开篇这两句说明，语义系统中怎样把描述词间的意义联系也计入分析真。

~~~lean
∀ {X : Type} (fido jack : X), (∀ black : X → Prop, black fido ∨ ¬ black fido) ∧ ¬ (∀ b m : X → Prop, b jack → ¬ m jack) ∧ (∀ b m : X → Prop, (∀ x, b x → ¬ m x) → b jack → ¬ m jack) ∧ (∀ raven black : X → Prop, (∀ x, raven x → black x) → (raven fido → black fido) ∧ (raven fido ∧ black fido ↔ raven fido)) ∧ (∀ warmer : X → X → Prop, (∀ x y z, warmer x y → warmer y z → warmer x z) → (∀ x, ¬ warmer x x) → ∀ x y, warmer x y → ¬ warmer y x)
~~~

**回译**　任取「黑」的外延，菲多那句排中式都成立。任取 B、M 则可把杰克同时列入两者。采用 P₁ 就有杰克若 B 便非 M。采用 P₂，R a 蕴涵 Bl a，二者的合取同 R a 等价。若「比……暖」可传递且反自反，则甲比乙暖就排除乙比甲暖。

**范围**　按 (5c) 让描述词的解释变动。P₂ 是否列入，取决于构造系统时拟给「乌鸦」怎样的用法。式 (11) 的两项关系公设也会限制可取的状态描述。

## 编词典时的例证和反应倾向

### horse

[〈自然语言中的意义与同义〉页 38–39，词条 (1)–(4)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=6>) · [正文第 285 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L285) · [Lean 第 471 行](../arguments/Carnap.lean#L471)

> no response by Karl, affirmative or negative, with respect to any actual thing can make a difference

卡尔对任何实物作肯定或否定的回答，都不能区分两者

两位语言学家研究卡尔的德语。一部词典把 Pferd 译为「马」，另一部译为「马或独角兽」。后文又把 Einhorn 与 Kobold 的通常译名对换。

~~~lean
∀ {D : Type} (actual horseP unicorn goblin : D → Prop), (∀ x, actual x → ¬ unicorn x) → (∀ x, actual x → ¬ goblin x) → (∀ x, actual x → ∀ yes no : Prop, (supportsEntry yes no (horseP x) ↔ supportsEntry yes no (horseP x ∨ unicorn x)) ∧ (supportsEntry yes no (unicorn x) ↔ supportsEntry yes no (goblin x)))
~~~

**回译**　若实际没有独角兽和小妖精，对于每件实物，无论肯定还是否定，用「马」所得的应答依据同用「马或独角兽」一样。把「独角兽」与「小妖精」对调也不会改变任何这样的依据。

**范围**　按第 38 页的说法，预期适用而答肯定，或预期不适用而答否定，都给词典释义添一例支持。这里比的是对实物的逐次应答。

### drawings

[〈自然语言中的意义与同义〉页 38，(1)(2) 之后](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=6>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L287) · [Lean 第 479 行](../arguments/Carnap.lean#L479)

> a picture representing a unicorn

一幅画着独角兽的图

给卡尔看图，或用他熟悉的德语描述一种像马、额头正中长一只角的动物。语言学家请他说明，愿不愿意把 Pferd 用在这一类东西上。

~~~lean
∀ {D : Type} (actual horseP unicorn : D → Prop), (∀ x, actual x → ¬ unicorn x) → ∀ (pictured : D), unicorn pictured → ¬ horseP pictured → (¬ actual pictured ∧ ∀ yes no : Prop, (supportsEntry yes no (horseP pictured ∨ unicorn pictured) ↔ yes) ∧ (supportsEntry yes no (horseP pictured) ↔ no))
~~~

**回译**　以图中所设想的独角兽为例，按两项译义把它归在独角兽中而排除在马外。它不在上述实物范围里。肯定应答给「马或独角兽」添一例支持，否定应答给「马」添一例支持。

**范围**　答复符合词典的预期，就为这条释义添了一例支持。卡尔实际怎样答，原文没有指定。不作明确应答的情形还涉及词义的模糊性。

### vague

[〈自然语言中的意义与同义〉页 39、42，对内涵表述的补充](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=10>) · [正文第 291 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L291) · [Lean 第 490 行](../arguments/Carnap.lean#L490)

> the property of having neither F1 nor F2

既不具有 F₁ 也不具有 F₂ 的性质

当代人和动物的现成例子容易辨认，考察人类祖先和各种可能的中间形态，Mensch 的适用就可能犹疑。卡尔纳普分别说明什么引出肯定，什么引出否定。

~~~lean
∀ {X : Type} (Y N : X → Prop), (∀ x, Y x → ¬ N x) → ((∀ x, N x ↔ ¬ Y x) ↔ ¬ ∃ x, ¬ Y x ∧ ¬ N x)
~~~

**回译**　若两种反应倾向互斥，愿意否定的范围恰是不愿肯定的范围，当且仅当没有一种事例会同时落在两种倾向之外。

**范围**　取经典逻辑，另明列倾向互斥。原文限于一位说者在一定时间使用的、表示可观察性质的物谓词。一次未作答不能直接表明他没有相应的倾向。

### responses

[〈论信念句，答丘奇〉页 129–130，(iii)–(vi)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-1.pdf#page=3>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L297) · [Lean 第 135 行](../arguments/Carnap.lean#L135)

> one of his responses is non-indicative

他有一次应答未能表明所信

按梅茨的论证，(iii) 中后一个 D 换成同义的 D′ 便得 (iv)。两句也该同义，(iii) 却无可置疑，(iv) 则可能受到怀疑。丘奇提醒卡尔纳普重新考虑应答究竟能证明多少。

~~~lean
∀ {X S : Type} (syn : S → S → Prop) (believes yes no indicates : X → S → Prop), (∀ s t, syn s t → ∀ x, believes x s ↔ believes x t) → (∀ x s, yes x s → indicates x s → believes x s) → (∀ x s, no x s → indicates x s → ¬ believes x s) → ∀ (d e : S), syn d e → (∀ x, believes x d → believes x e) ∧ (∀ x, yes x d → no x e → ¬ indicates x d ∨ ¬ indicates x e)
~~~

**回译**　若按同义替换规则，凡相信 D 的也都相信 D′，这就给出 (iv)。若肯定答复足以判明相信 D，否定答复又足以判明不信 D′，会相互抵触。故这两次应答至少有一次不能这样表明所信。

**范围**　判明相信和不信是这里对两种应答足以表明所信的解释。卡尔纳普仍容许观察到的应答为信念假说提供一定程度的支持。

### allSamples

[《世界的逻辑构造》第二版序，署 1961 年 3 月，XXI–XXII 页](<https://assets.meiner.de/Medien-Dateien/9783787314645.pdf#page=18>) · [正文第 305 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L305) · [Lean 第 36 行](../arguments/Carnap.lean#L36)

> entweder auf Grund von logischen Regeln oder auf Grund von Naturgesetzen

根据逻辑规则或自然规律

再版序回顾用 B 重构 A 的要求。两概念同外延要有逻辑规则或自然规律作根据。举视觉为例，卡尔纳普诉诸生物学和心理学规律，要求结果不随观察者偶然走过的路线而变。

~~~lean
∀ {P H S : Type} (good : P → H → Prop) (vision : P → S) (dim : P → H → S → Nat), (∀ p h, good p h → ∀ s, dim p h s = 5 ↔ s = vision p) ↔ (∀ p h, good p h → dim p h (vision p) = 5) ∧ (∀ p h k, good p h → good p k → ∀ s t, dim p h s = 5 → dim p k t = 5 → s = t)
~~~

**回译**　让感官正常且无色盲的观察者走过世界，撇开特别不利的观察条件。每条路线上恰好只有视觉的质序是五维的，这等价于下面两项要求。每条路线上视觉的质序都是五维。任取两条路线，凭五维的质序认出的总是同一种感觉。

**范围**　分解的是例中规律的内容。第二项允许取同一条路线两次，因而也排除视觉以外另有一种感觉的质序同为五维。五维这个生物学和心理学判断仍待经验支持。

## 理论词的经验意义和理论的观察内容

### addsEvidence

[〈理论概念的方法论性质〉页 51，D1(c)–(e)，页 54–57，(1)–(6) 与 (i)–(iii)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1956-4.pdf#page=14>) · [正文第 323 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L323) · [Lean 第 161 行](../arguments/Carnap.lean#L161)

> SO is not logically implied by SK • T • C

只凭辅助句、理论公设和对应规则尚不能推出观察句

D1 在辅助句 Sₖ、理论公设 T、对应规则 C 的基础上添入只用 M 的假设 Sₘ，看能否新推出观察句 Sₒ。D2 再要求 Sₖ 只借用已经排在 M 前面的理论词。

~~~lean
∀ {W : Type} (bg m o : W → Prop), (Contributes bg m o ↔ (∀ w, bg w → m w → o w) ∧ ∃ u v, (bg u ∧ m u ∧ o u) ∧ (bg v ∧ ¬ m v ∧ ¬ o v)) ∧ (∀ a b : W → Prop, (∀ w, bg w ↔ a w ∧ b w) → Separate (fun w => m w ∧ b w) (fun w => a w → o w) → ¬ Contributes bg m o) ∧ (∀ m₁ m₂ m₂' : Int, ∀ s : Prop, m₂' = m₂+1 → (m₁ = 5 → s) → m₁ = m₂' → m₂ = 4 → s)
~~~

**回译**　D1(c)–(e) 要求添入 Sₘ 后能推出 Sₒ，且背景有两个模型，分别使这两句同真和同假。若背景能分作 a 和 b，且 Sₘ 与 b 的合取只有在自身逻辑假或「若 a 则 Sₒ」逻辑真时才蕴涵该条件句，便不可能满足这三条。若准将 M₁＝M′₂ 写入 Sₖ，则依 A₂、C₁，由 M₂＝4 即可推出 Sₒ。

**范围**　a 合写 Sₖ、T′₁、C，b 为 T′₂。Separate 是页 54 条件 (1) 在此处的一次应用，取决于词汇分属。末项按页 57 的三步推导，只证 D1(d)。

### project

[〈观察语言和理论语言〉页 245，式 (2)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=10>) · [正文第 343 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L343) · [Lean 第 194 行](../arguments/Carnap.lean#L194)

> Jeder Satz ohne T-Terme, der aus TC folgt, folgt auch aus R

不含理论词的句子，凡从 TC 推出的也都从 R 推出

把 TC 各处出现的每个理论词统一换成合适类型的变项，在整句前加存在量词。保留观察词的解释，便可比较两种写法各能推出什么。

~~~lean
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, Ramsey theory b → q b
~~~

**回译**　一句话的真假若只取决于观察解释，则从 TC 推出这句话，恰好等于从拉姆齐句 R 推出它。由 R 出发可取一组满足 TC 的解释。反向则用当前满足 TC 的整组解释来见证 R。

**范围**　理论解释的取值范围须收尽所许的扩充。量化这些解释仍可用到数、数的类等数学对象，参卡尔纳普答亨佩尔第 963 页。

**编者另设的条件检验**　把对理论词的存在量化改成全称量化，要求每一种理论解释都满足公设。

~~~lean
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, (∀ f, theory b f) → q b
~~~

[反例与反证](../arguments/Carnap.lean#L903)　只取 1956 年文第 56 页的 C₁。若 M₁ 在指定处为五，观察句就真。每种赋值都满足这条公设便可代入五，推出观察句。若只须有一种赋值满足，反查中另取 M₁ 为四，观察句就可以为假。

### rebuild

[〈观察语言和理论语言〉页 246，式 (3a)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=11>) · [正文第 345 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L345) · [Lean 第 198 行](../arguments/Carnap.lean#L198)

> Die Konjunktion R • AT ist L-äquivalent mit TC

R 与 A_T 的合取同 TC 逻辑等价

R 说至少有一组对象合乎 TC。卡尔纳普保留理论词，规定只要存在合乎要求的一组，这些词所指的整组对象就须合乎要求。这是分析公设 A_T。

~~~lean
∀ {B F : Type} (S : B → F → Prop) (b : B) (f : F), (Ramsey S b ∧ Bridge S b f) ↔ S b f
~~~

**回译**　在每一份观察解释和理论解释下，R 与条件句 R → TC 合取，恰与 TC 同真同假。正向用条件句，反向由当前解释给出合格的一组。

**范围**　这里只看给定的解释是否满足 TC。解释可以多于一组，ε 算子一文再谈怎样取到其中一组。

### conservative

[〈观察语言和理论语言〉页 246，式 (3b) 及 D3](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=11>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L347) · [Lean 第 202 行](../arguments/Carnap.lean#L202)

> Jeder Satz ohne T-Terme, der aus AT folgt, ist L-wahr

不含理论词的句子，凡从 A_T 推出的都是逻辑真的

暂时搁下 R，只取 A_T。若观察解释已有满足 TC 的扩充，拿这组扩充就能满足 A_T。若没有，A_T 的前件为假。

~~~lean
∀ {B F : Type} [Nonempty F] (S : B → F → Prop) (q : B → Prop), (∀ b f, Bridge S b f → q b) ↔ ∀ b, q b
~~~

**回译**　候选解释的范围非空时，每种观察解释都能扩成满足 A_T 的解释。所以，只从 A_T 能推出的不含理论词的句子，恰是对所有观察解释都真的那些句子。

**范围**　在所用解释范围内读逻辑蕴涵。第 246 页 D3 定义整个语言中的分析真，还要计入观察词的分析公设 A_B。

### crossed

[同文页 161–162，(15)–(19)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=6>) · [正文第 349 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L349) · [Lean 第 544 行](../arguments/Carnap.lean#L544)

> by (15) t is an n-tuple

按式 (15)，t 是一个 n 元组

式 (15) 先选取整组 t。式 (16) 对每个 i 再取 ε，条件规定所取的 x 等于 t 的第 i 个分量。这里各项恰有唯一的取法。

~~~lean
∀ {O : Type} {n : Nat} {V : Fin n → Type} (tc : O → (∀ i, V i) → Prop) (o : O) (eps : ((∀ i, V i) → Prop) → (∀ i, V i)), Selects eps → ∀ (get : ∀ i, (V i → Prop) → V i), (∀ i, Selects (get i)) → (components get (eps (tc o)) = eps (tc o) ∧ (Ramsey tc o ↔ tc o (components get (eps (tc o)))))
~~~

**回译**　按式 (16) 定义各项，再把各项合回去，所得仍是式 (15) 选取的那一组。有满足 TC 的整组对象，当且仅当这些分项合在一起满足 TC。

**范围**　直接把整组解释写作一个按位置取值的函数。不同位置可用不同类型。重组等式用第一条公理和分量的唯一性，恢复 TC 还要有拉姆齐句。

### selected

[〈希尔伯特 ε 算子在科学理论中的用法〉页 161–162，(15)(18)(19)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=7>) · [正文第 351 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L351) · [Lean 第 504 行](../arguments/Carnap.lean#L504)

> we have derived AT, which is R ⊃ TC

我们推出了 A_T，即若 R 则 TC

式 (15) 以 ε 代表定义 t。式 (18) 随即把第一公理用于整组理论项须满足的关系，得到式 (19) 的条件句 A_T。

~~~lean
∀ {O T : Type} (C : O → T → Prop) (e : (T → Prop) → T), Selects e → ∀ o, Ramsey C o ↔ C o (e (C o))
~~~

**回译**　给定观察解释，拉姆齐句说有整组对象满足 TC。这等价于按 ε 定义的那一组满足 TC。正向用第一公理，反向取该代表作见证。

**范围**　Selects 列了两项公理，这一步只用第一项。若没有满足条件的对象，代表本身也不能使 TC 成立。

### admissible

[同文页 156，公理 (1)(2)，参页 162–163](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=1>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L353) · [Lean 第 515 行](../arguments/Carnap.lean#L515)

> coextensive formulas have the same representative

同外延的公式具有同一代表

第一公理要求有满足条件的项时取得其中一项，第二公理要求同外延的条件取得同一代表。为说明第 163 页例中公理所留下的自由，这里给出一族选择函数。

~~~lean
∀ {T : Type} (a : T), Selects (pick a) ∧ ∀ p : T → Prop, p a → pick a p = a
~~~

**回译**　先任指域中一项 a。凡含 a 的外延就选 a。其余非空外延按经典选择各取一项，空外延返回 a。由此得到的函数满足两条公理，而且在所有含 a 的外延上都取 a。

**范围**　这个构造用来给出允许的解释。两条公理只要求空外延的代表一致，未指明是哪一个。

### room

[同文页 163 首段，三个自然数的例子](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=8>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L353) · [Lean 第 529 行](../arguments/Carnap.lean#L529)

> must be either 1, or 2, or 3

必为一、二、三中的一个

原文用 εx(x＝1 或 x＝2 或 x＝3) 说明，给定一种解释，代表是确定的，公理却给不同的解释留出余地。

~~~lean
∀ (n : Nat), (∃ eps : (Nat → Prop) → Nat, Selects eps ∧ eps oneTwoThree = n) ↔ n = 1 ∨ n = 2 ∨ n = 3
~~~

**回译**　一个自然数能在某种满足两项公理的解释中成为该外延的代表，当且仅当它等于一、二、三中的一个。正向用第一公理，反向把待取的数放在上条构造中优先的位置。

**范围**　这里变动 ε 的解释。在同一解释中，即使用不同的公式指明这三个数，所取的代表也相同。

## 样本比例、确证度与归纳方法

### pull

[《归纳方法的连续统》§8，式 (8–1)，§9，式 (9–8)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-1.pdf#page=33>) · [正文第 371 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L371) · [Lean 第 217 行](../arguments/Carnap.lean#L217)

> a weighted mean of the empirical factor

以经验因素为一项的加权平均

§8 的例子里，十项中有两项符合 M，而 M 占全部最细分类的一半。§9 给出式 (9–8)，样本比例 m/s 的权重为样本数 s，逻辑宽度所占的比例 w/K 的权重为 λ。

~~~lean
∀ (K w s m a b n d : Nat), 0 < K → 0 < s → 0 < b → weighted K w s m a b = (n,d) → (0 < d ∧ (m*d < s*n ↔ m*K < s*w ∧ 0 < a) ∧ (s*n < m*d ↔ s*w < m*K ∧ 0 < a) ∧ (K*n < w*d ↔ m*K < s*w) ∧ (w*d < K*n ↔ s*w < m*K))
~~~

**回译**　样本非空，取有限非负有理权重 λ＝a/b，式 (9–8) 所得 n/d 有正分母。若 m/s 与 w/K 不等，取正权重，结果严格居于两者之间。权重为零就回到样本比例。两项原已相等，结果也等于这个数。

**范围**　把分子分母同时乘 Kb 再交叉相乘。m 和 w 依书中用法分别是样本中符合者的数目和所占格数。书中还讨论实数权重和无穷的端点。

### analogy

[〈归纳逻辑中的多样性、类比与周期性〉§§2–3 式 (1)–(4) 及表，§4](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1963-2.pdf#page=4>) · [正文第 381 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L381) · [Lean 第 271 行](../arguments/Carnap.lean#L271)

> one with Q4 is somewhat more similar, and one with Q2 still more

具有 Q₄ 的较为相似，具有 Q₂ 的相似得更多

§3 在内格尔的金属例中固定先前资料，比较不同选样所得的确证度。§4 接着说明旧法遇到类比时的困难。Q₂、Q₄、Q₈ 和 Q₁ 共有的肯定特征逐次减少。

~~~lean
∀ (a b : Nat), 0 < b → ((∀ s t n d : Nat, 0 < d → (n * (factorial s * factorial t) = d * (factorial (s+1) * factorial (t+1)) ↔ n = d * ratio s t)) ∧ ratio 50 50 = 2601 ∧ ratio 100 0 = 101 ∧ ratio 100 0 < ratio 50 50 ∧ (∀ u r m, 0 < r → 0 < m → ratio (u+r+m) u < ratio (u+r) (u+m)) ∧ fewer q₈ q₄ ∧ fewer q₄ q₂ ∧ fewer q₂ q₁ ∧ 0 < 8*(b+a) ∧ ∀ q, (q = q₂ ∨ q = q₄ ∨ q = q₈) → predictQ₁ a b q = (a,8*(b+a)))
~~~

**回译**　取两类的 s!/(s＋1)! 的乘积再取倒数，约去阶乘，得到 (4)。P₂、P₃ 将原有确证度分别乘 2601、101。两类样本量从 u＋r＋m、u 改为 u＋r、u＋m，r 和 m 为正时乘数增大。再按旧 λ 公式，只看一个样本，属 Q₂、Q₄ 或 Q₈ 时，预测下一项属 Q₁ 的值同为 a/[8(b＋a)]，其中 λ＝a/b。

**范围**　由 (1)、(3) 起算。采用有限总体，无先前导电试验，各种金属与两种检验结果组合成的四项各占一格，依 §3 所说金属总宽度四及 (4) 读。后一式是据 §4 的分类代入《连续统》重算，限于有限非负有理权重。卡尔纳普把旧公式精确适用的范围限在同一族谓词内。

### firmness

[〈概率札记〉B 节，页 68–70，I 2b、II 1、II 2b–c](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1963-1.pdf#page=5>) · [正文第 391 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L391) · [Lean 第 321 行](../arguments/Carnap.lean#L321)

> the concept II 2b coincides with I 2b

II 2b 与 I 2b 相合

卡尔纳普暂以差值 D 表示新增的支持，指出只比较同一假设在两份新证据下的情形，I 2b 与 II 2b 恰好相合。

~~~lean
∀ (p x y p' : Int), (0 < x - p ↔ p < x) ∧ (x - p > y - p ↔ x > y) ∧ (x - p > y - p' ↔ x - y > p - p') ∧ (0 < p → (x*p > y*p ↔ x > y))
~~~

**回译**　先前概率为 p，后来为 x，增量为正恰在 x 大于 p 时。比较 x 与 y，若同减 p，次序不变。若各减 p 和 p′，前者增加得更多恰在 x－y 大于 p－p′ 时。以相同的正数 p 为分母比较两项比值，次序也不变。

**范围**　各概率按同一分母记整数分子。书中说，此项相合还取决于增量的量法。比较两个假设时，即便证据相同，先前概率也可能有别。

## 语义信息的内容与度量

### stronger

[卡尔纳普、巴尔希勒尔《语义信息理论纲要》1952 年报告，页 10，T4-2d](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=12>) · [正文第 399 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L399) · [Lean 第 562 行](../arguments/Carnap.lean#L562)

> Cont(i) includes Cont(j) iff i L-implies j

i 的内容包含 j 的内容，当且仅当 i 逻辑蕴涵 j

一份完整状态描述的否定是一个内容元。每句所含的内容元，逐一对应于这句话所排除的状态。

~~~lean
∀ {W : Type} (p q : W → Prop), (∀ w, p w → q w) ↔ ∀ w, excludes q w → excludes p w
~~~

**回译**　i 蕴涵 j，当且仅当 j 所排除的每种状态也都被 i 排除。因此 i 的内容包含 j 的内容。

**范围**　按经典语义在给定语言的状态空间内逐项比较。状态的划分取决于语言中能作的区分。

### added

[同报告页 11，D4-1，参页 16，T6-6](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=13>) · [正文第 401 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L401) · [Lean 第 567 行](../arguments/Carnap.lean#L567)

> Cont(j/i) =Df Cont(i . j) - Cont(i)

j 相对于 i 的内容，定义为合取的内容扣去 i 的内容

D4-1 从 i 与 j 的共同断言所排除的状态中，扣掉 i 单独已排除的。T6-6 把所增的内容量同实质条件句的内容量相联系。

~~~lean
∀ {W A : Type} (i j : W → Prop) (measure : (W → Prop) → A) (plus : A → A → A), (∀ p q : W → Prop, (∀ w, p w → ¬ q w) → measure (fun w => p w ∨ q w) = plus (measure p) (measure q)) → ((∀ w, (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔ excludes (fun x => i x → j x) w) ∧ measure (excludes (fun x => i x ∧ j x)) = plus (measure (excludes i)) (measure (excludes (fun x => i x → j x))))
~~~

**回译**　新增的恰是条件句「若 i 则 j」排除的状态。它们与 i 原来排除的状态没有重合。若度量对不相交的内容可加，合取的量就等于 i 的量加上这句条件句的量。

**范围**　这里写成和式，免去另定减法。取报告的 cont 就得到相应的差式。§7 的 inf 另有自己的可加条件。

### differentClaims

[同报告页 12，§5，R5-1、T5-1、T5-2](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=14>) · [正文第 403 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L403) · [Lean 第 876 行](../arguments/Carnap.lean#L876)

> If Cont(i) = Cont(j), then in(i) = in(j)

内容相同，则信息量相同

报告先提出计量要求 R5-1。i 所含的内容元若包括 j 的全部内容元，i 的量就不能较小。T5-1 和 T5-2 都可由此推出。

~~~lean
∀ {W S V : Type} (holds : S → W → Prop) (amount : S → V) (le : V → V → Prop), (∀ x y, le x y → le y x → x = y) → (∀ i j, (∀ w, excludes (holds j) w → excludes (holds i) w) → le (amount j) (amount i)) → ((∀ i j, (∀ w, excludes (holds i) w ↔ excludes (holds j) w) → amount i = amount j) ∧ (∀ i, (∀ w, ¬ holds i w) → ∀ j, le (amount j) (amount i)))
~~~

**回译**　若两个句子排除的状态逐一相同，各自的信息量就都不小于对方，故二者等量。逻辑假的句子排除所有状态，它的量也就不小于任何一句的量。

**范围**　只用 R5-1 和大小关系的反对称性。逻辑假取最大值这个结论以排除哪些状态来计量，和真消息的实际用途分属不同判断。

### tableFive

[1952 年 MIT 第 247 号报告 §9，页 30–31，表五及补充勘误第 4 条（PDF 第 53 页）](<https://courses.cs.tau.ac.il/0368-4341/shared/Papers/CARNAP-HILLEL.pdf#page=34>) · [正文第 407 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L407) · [Lean 第 599 行](../arguments/Carnap.lean#L599)

> by the same amount, namely, by 1/64

每次增加的量相同，即六十四分之一

六十四个状态等权。把内容元按发送顺序列出，每项排除一个新的状态。表五以前 m 项的合取 Cₘ 记已经收到的整份消息。

~~~lean
∀ (m : Nat), (1 ≤ m ∧ m ≤ 64) → (units 0 m 64 = m ∧ units (m-1) m 64 = 1 ∧ units m 64 64 = 64-m ∧ (units 0 m 64 = units (m-1) m 64 ↔ m = 1))
~~~

**回译**　第一步到第六十四步，把状态按排除顺序逐项计数。第 m 步累计排除 m 个，本步排除一个，仍有 64－m 个。两项排除数只有在第一步相等。

**范围**　两项排除数各除以六十四，得到 cont 的累计量和增加量。所附补充勘误第 4 条要求对调第二、三栏的数值。1964 年版同表两栏已与公式相合。

### lastUnit

[1952 年报告页 31，表五末行及紧接的讨论](<https://courses.cs.tau.ac.il/0368-4341/shared/Papers/CARNAP-HILLEL.pdf#page=35>) · [正文第 411 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L411) · [Lean 第 614 行](../arguments/Carnap.lean#L614)

> a state-description, a conjunction of 6 basic sentences, carries 6 units of information

一份由六个基本句合取而成的状态描述带有六个单位的信息

inf 以二为底，取所剩份额的倒数的对数。表五末几行显示，越往后，每次再排去一种所增加的信息量越多。

~~~lean
(∀ m, m+2 < 64 → 0 < units (m+2) 64 64 ∧ units m 64 64 * units (m+2) 64 64 + 1 = units (m+1) 64 64 * units (m+1) 64 64) ∧ units 60 64 64 = 4 ∧ units 61 64 64 = 3 ∧ 64 = 2^5 * units 62 64 64 ∧ 64 = 2^6 * units 63 64 64 ∧ units 64 64 64 = 0 ∧ ¬ ∃ n : Nat, 64 = 2^n * units 64 64 64
~~~

**回译**　连续两步后仍余 r 种时，(r＋1)² 比 (r＋2)r 多一，故第二步前后所余数目的比大于第一步的比。第六十到六十三步依次剩四种、三种、两种、一种。末两步所余份额的倒数恰为二的五次方、六次方。第六十四步剩零，乘二的任何自然数次幂也得不到六十四。

**范围**　证明比较两次缩小的比值。inf 增量的次序还用对数的单调性。两个整幂给出五和六个单位，表末的无穷大则没有用幂等式定义。

## 行动的效用与预测的精度

### conditionalAct

[〈归纳逻辑的目的〉式 (1)、(15) 附注，R3(b)，式 (18)，参 PDF 第 2、4、7、9、15–16 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1962-1.pdf#page=9>) · [正文第 435 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L435) · [Lean 第 824 行](../arguments/Carnap.lean#L824)

> the assumption of Am could possibly change the credence of Sn

假定实行 Aₘ 可能改变对于 Sₙ 的相信程度

按 R3(b)，以取得的观察为条件更新信度。式 (15) 用全部观察知识 K 下的信度给行动后果的效用加权。若假定实行 A 可能改变信度，就改用 K 与 A 的交。式 (18) 后回到押明早下雨的赌注。

~~~lean
∀ {W A S : Type} (states : List S) (utility : A → S → Int) (cred : S → (W → Prop) → Int) (knowledge : W → Prop) (act : A → W → Prop), (∀ p q r d f (e g : W → Prop), update p q d e → update q r f g → update p r f (fun w => e w ∧ g w)) ∧ (∀ a, actValue states utility cred (assumingAct knowledge act a) a - actValue states utility cred knowledge a = expectation (utility a) (fun s => cred s (assumingAct knowledge act a) - cred s knowledge) states) ∧ ((∀ a s, s ∈ states → cred s (assumingAct knowledge act a) = cred s knowledge) → ∀ a, (∀ b, actValue states utility cred (assumingAct knowledge act b) b ≤ actValue states utility cred (assumingAct knowledge act a) a) ↔ ∀ b, actValue states utility cred knowledge b ≤ actValue states utility cred knowledge a) ∧ (∀ u v : Nat, 0 < v → 0 < u+v ∧ (0 ≤ expectation (bet u v) forecastWeight [.rain,.dry] ↔ u ≤ 4*v) ∧ (u ≤ 4*v ↔ 5*u ≤ 4*(u+v)))
~~~

**回译**　用两份观察逐次更新，等于用两者的交一次更新。再假定实行某行动，这项行动的期望效用便按各状态概率的变化乘相应效用的和而改变。各项信度不变时，最优行动也不变。明早下雨的信度取五分之四，双方各出 u、v，v 为正，则押下雨的净得期望非负恰在 u 不超过 4v 时，亦即 u 占总赌注的比例不超过五分之四。

**范围**　更新时所据的证据须有正概率。状态有限、互斥、穷尽，各列一次。概率和效用分别用共同单位表示。赌注用净得失计效用，0.8 照式 (18) 取值。

### weather

[〈概率与内容度量〉页 253–254，表一及其后的几项比较](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=6>) · [正文第 447 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L447) · [Lean 第 653 行](../arguments/Carnap.lean#L653)

> Values for Four Hypotheses

四项假设的数值

表一把四个区间依次记作 h₁ 到 h₄。长度 l 以华氏度计，按初始等权得到内容度量 100/l。换用当前材料以后，同宽的区间可以有不同概率。

~~~lean
(width h₂ < width h₄ ∧ h₂.percent > h₄.percent) ∧ (width h₁ = width h₃ ∧ h₁.percent > h₃.percent) ∧ (width h₃ < width h₂ ∧ h₃.percent * width h₂ < h₂.percent * width h₃) ∧ (h₁.percent < h₄.percent ∧ h₄.percent * width h₁ < h₁.percent * width h₄)
~~~

**回译**　h₂ 比 h₄ 窄且概率较高。h₁ 与 h₃ 同宽，前者概率更高。按内容度量会在 h₂、h₃ 中取 h₃，按概率会在 h₁、h₄ 中取 h₄，这两次所取区间内的平均概率密度都较低。

**范围**　表中的概率是用中心附近的密度乘宽度得到的近似百分数。平均密度用区间概率除以宽度，以交叉乘积比较。

### rounding

[〈概率与内容度量〉页 253，表一后的说明，参页 255 表二首行](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=6>) · [正文第 451 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L451) · [Lean 第 662 行](../arguments/Carnap.lean#L662)

> a normal function with the mean 70 and the standard deviation 10

均值为七十、标准差为十的正态函数

原文假定均值七十、标准差十。表一在中心附近近似，表二则从给定概率查连续宽度，再取邻近的整度宽度。

~~~lean
∀ (u a b c d e : Nat), 0 < u → (39827*u ≤ a ∧ a ≤ 39828*u) → (119087*u ≤ b ∧ b ≤ 119088*u) → (10233*u ≤ c ∧ c ≤ 10234*u) → (52040*u ≤ d ∧ d ≤ 52041*u) → (483783*u ≤ e ∧ e ≤ 483784*u) → c < a ∧ a < d ∧ d < b ∧ 3*c < b ∧ d < 5*a ∧ 3*d < 5*b ∧ 2*e < 1000000*u
~~~

**回译**　令 a 到 d 依次对应表一四项，e 对应表二的 64–77。取共同分母为一百万乘 u 的有理近似。在列出的范围内恒有 c＜a＜d＜b，第三项的每度平均低于第二项，第四项的每度平均低于第一、第二项，表二第一行所取整度区间的概率低于一半。

**范围**　上下界来自 tools/carnap_tables.py 对未截断正态曲线的积分。这里由给定的有理范围推大小关系，未在 Lean 内演算积分。

### pairOfChoices

[同文页 254–255，同宽区间的选择、表二之后的说明](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=8>) · [正文第 457 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L457) · [Lean 第 701 行](../arguments/Carnap.lean#L701)

> both interval hypotheses have the same content measure

两个区间假设的内容度量相同

表二后以 69–72 和 68–71 比较。它们宽度相同，中点分居七十度两侧，各差半度。卡尔纳普用曲线的对称性说明两者有相同的当前概率。

~~~lean
∀ {V : Type} (t : Temperature V) (w : Nat), 0 < w → ((∀ l, best t (w:Int) l ↔ l = (window w).1 ∨ (w%2 = 1 ∧ l = (window w).1-1)) ∧ (w%2 = 1 → t.mass (window w).1 (window w).2 = t.mass ((window w).1-1) ((window w).2-1)))
~~~

**回译**　固定正整数宽度。端点取整度数，能取得最大概率的，恰是表二约定取的区间，另在宽度为奇数时还可以把两端都减一度。后一种情形下两区间概率相等。

**范围**　沿整条曲线计算，取概率可加、关于七十度对称、单位区间离中心越近概率越高等条件。证明使用同宽时的择取规则 (7b)。限定量程后，所说的取法还须落在量程内。

### nested

[〈概率与内容度量〉页 255–256，表二及其后的约定](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=8>) · [正文第 459 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L459) · [Lean 第 673 行](../arguments/Carnap.lean#L673)

> we make the arbitrary convention

我们任取这样一条约定

对奇数宽度，卡尔纳普约定把多出的一度放在七十度右边。这样，每个宽度只取一个区间。下一页据区间包含说明预测的蕴涵关系。

~~~lean
∀ (u v : Nat), u ≤ v → ((window u).2 - (window u).1 = (u : Int) ∧ (window v).1 ≤ (window u).1 ∧ (window u).2 ≤ (window v).2 ∧ ((0 ≤ (window v).1 ∧ (window v).2 ≤ 100) ↔ v ≤ 60))
~~~

**回译**　若 u 不大于 v，由约定算出的第一个区间端点差为 u，左端不低于第二个，右端不越过第二个。第二个区间两端都在零到一百度内，恰在 v 不超过六十度时。

**范围**　六十度的界限是由原先的总量程和择一公式合算出来的。表列的最大宽度是五十二度。端点包含给出蕴涵，概率随宽度改变还要用分布。

### fireCover

[〈概率与内容度量〉页 258，§5，火险例及 R4、R5](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=11>) · [正文第 463 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L463) · [Lean 第 787 行](../arguments/Carnap.lean#L787)

> the decision not to take out fire insurance

不投保火险的决定

卡尔纳普说，撇开效用考虑，接受来年房屋安然无恙的假设似乎更自然。若据此决定不投保，便漏掉了火灾损失在决定中应有的分量。

~~~lean
∀ (w v : Nat) (a b c d : Int), (w:Int)*a + (v:Int)*b > (w:Int)*c + (v:Int)*d ↔ (w:Int)*(a-c) > (v:Int)*(d-b)
~~~

**回译**　火灾、未失火的概率权重为 w、v，投保时两项效用为 a、b，不投保时为 c、d。投保的期望效用较高，当且仅当火灾时投保所增的效用乘 w，大于未失火时投保所减的效用乘 v。

**范围**　两行动共用火险概率，权重按同一正分母取分子，效用用同一单位计算。这里据同页的期望原则列式，原文没有给出个人损失、保费或赔偿额。
