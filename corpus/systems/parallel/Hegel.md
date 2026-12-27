# 黑格尔　逐项对读与反例

[回到本章](../Hegel.md) · [总目](../README.md) · [定义与证明](../arguments/Hegel.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 《精神现象学》中的整体和经验

### bud

[《精神现象学》序言 ¶2](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-2>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L21) · [Lean 第 112 行](../arguments/Hegel.lean#L112)

> Die Knospe verschwindet

花蕾消失。

黑格尔拿花蕾、花和果实比拟各体系的更替。以有机体为整体，彼此排斥的形态可在它的生命进程中各有其时。

~~~lean
(∀ s, ∃ t, bloom t = s) ∧ (∀ t u, bloom t = .bud → bloom u = .flower → t < u) ∧ (∀ t u, bloom t = .flower → bloom u = .fruit → t < u) ∧ ¬ (∃ t, ∀ s, bloom t = s)
~~~

**回译**　同一位置依次从蕾到花再到果，三种形态都有出现的时候，没有一个时刻同时是三者。

**范围**　只取一处的一次历程。时间错开并不能证明各形态同样必要，更不能自动推出哲学各体系的历史关系。

## 把「现在」写到纸上

### midnight

[《精神现象学》感性确定性，¶¶95–107](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L31) · [Lean 第 5 行](../arguments/Hegel.lean#L5)

> Wir schreiben diese Wahrheit auf

我们把这个真理写下来。

夜间写下「现在是夜」，中午再读。黑格尔考察把直接的现在当作真理，怎样在保存和指示它的时候失去原先的直接性。

~~~lean
∀ {T : Type} (N : T → Prop) (a b : T), N a → ¬ N b → (∃ R : T → Prop, (∀ t, R t ↔ N a) ∧ R b) ∧ ¬ ∃ p : Prop, (p ↔ N a) ∧ (p ↔ N b)
~~~

**回译**　若书写时是夜，重读时已非夜，就可以给出一份记录，它在任一时刻的真假都同书写时是否为夜相合，重读时也为真。同时没有一个命题既与书写时为夜等值，又与重读时为夜等值。

**范围**　两个解释都由重建者补上时间参数。这里没有证明作者误解指示语，也没有从真值变化推出普遍性。指示动作如何延续另见第 106–107 段。

## 思维的自由和理性在行动中的经验

### completed

[《精神现象学》理性，“精神的动物王国” ¶¶413–418](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-417>) · [正文第 113 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L113) · [Lean 第 133 行](../arguments/Hegel.lean#L133)

> sein Tun und Treiben

他自己做的事、忙的事。

旁人拿出自己已做成的成果，或赶来帮忙，才发现当事人关心的是自己的活动。赶来帮忙的也想显示自己出了力。这里另试双方都坚持自己独办的情形。

~~~lean
∃ E : Bool → Prop, ∃ I : Bool → Bool → Prop, (∀ x, E x ∧ I x x) ∧ (∀ x y, x ≠ y → ¬ I x y ∧ ¬ I y x) ∧ ¬ (∃ x, E x ∧ ∀ y, I y x)
~~~

**回译**　可以有这样的两人。由哪一个承办都能做成，承办者自己满意，另一位却不满意，两人互换仍然如此。因此无人能独自做成又使双方都满意。

**范围**　满足限于看见自己活动的一面。没有将一切帮忙都解释成争功，也没有排除合力完成。

## 伦理世界、教化与和解

### head

[《精神现象学》精神，绝对自由与恐怖 ¶¶584、588–590](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-589>) · [正文第 145 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L145) · [Lean 第 144 行](../arguments/Hegel.lean#L144)

> ein einzelnes Selbstbewußtsein an die Spitze stellen

把一个个别的自我意识放到首位。

直接参加普遍行动的要求落在每一次行动上。每人至少有一次自己行动的机会，仍可能每次都有别人的活动没有算进去。

~~~lean
∀ {P D : Type} (R : P → D → Prop) (h : D → P), (∀ p d, R p d → p = h d) → ∀ x y : P, x ≠ y → (∀ d, ¬ (∀ p, R p d)) ∧ (∃ r : Bool → Bool → Prop, (∀ p, ∃ d, r p d) ∧ (∀ d, ∃ p, r p d) ∧ ¬ (∃ d, ∀ p, r p d))
~~~

**回译**　每项行动有一位领头人，只有领头者才算在该行动中占全份。有两位不同的人，便没有一次行动人人都占全份。另有一例人人各有其事、每事各有人，仍无一次人人占全份。

**范围**　最强的条件是把全份限于领头者。它表达受检验的意志要求与分工的冲突，未由这一条件演绎恐怖政治必然发生。

## 宗教和绝对知识

### chronicle

[《精神现象学》绝对知识 ¶808](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L187) · [Lean 第 156 行](../arguments/Hegel.lean#L156)

> nach der Seite ihrer begriffenen Organisation

从其已被概念所把握的组织方面看。

最后一段把历史和显现着的知识的科学两面合读。先只保留发生次序试试。

~~~lean
∃ P Q : Nat → Nat → Prop, (∀ i j, P i j → i < j) ∧ (∀ i j, Q i j → i < j) ∧ (∀ j, 0 < j → (∃ i, P i j) ∧ (∃ i, Q i j)) ∧ P 1 2 ∧ ¬ Q 1 2 ∧ ¬ P 0 2 ∧ Q 0 2
~~~

**回译**　都让前项早于后项，每一非起始项都有来处。一种把二直接接到一，另一种把二直接接到零，对另一个接法各自拒绝。

**范围**　两种接法只是说明顺序的约束有多弱。没有要求概念次序必须沿时间正向，也没把回忆化成选择前驱。

## 定量、比和尺度

### ratio

[《逻辑学》存在论重写本，定量的无限性，附注一，TWA 5 286–287、303–304](<https://www.hegel-system.de/de/werke/05/05-01.htm#A573>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L203) · [Lean 第 173 行](../arguments/Hegel.lean#L173)

> 4 und 14 oder 6 und 21

四和十四，或六和二十一。

二和七可以用不同的量替换而维持比。讨论欧拉的零比零时须另查零是否能作同样的替身。

~~~lean
sameRatio 2 7 4 14 ∧ sameRatio 2 7 6 21 ∧ (∀ k, sameRatio 2 7 (2*k) (7*k)) ∧ (∀ a b, sameRatio a b 0 0) ∧ ¬ (∀ a b c d e f, sameRatio a b c d → sameRatio c d e f → sameRatio a b e f) ∧ (∀ a b c d e f, 0 < d → sameRatio a b c d → sameRatio c d e f → sameRatio a b e f)
~~~

**回译**　若按交叉乘积相等来判定同一比，二比七同四比十四、六比二十一相合，也同将二和七各乘任一自然数所得的一对相合。每一对都同零和零这一对相合，这个关系不传递。若中间一对的第二项为正，传递便成立。

**范围**　这里检验一种裸的乘积判准。没有把零比零定义为数。微分系数包含的变化关系还未进入这个判准。

### repeated

[《逻辑学》存在论重写本，微分计算的附注，TWA 5 343–345](<https://www.hegel-system.de/de/werke/05/05-01.htm#A645>) · [正文第 211 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L211) · [Lean 第 201 行](../arguments/Hegel.lean#L201)

> ob sie gleiche Wurzeln haben

它们有没有重根。

把一元二次式在某一点等于零，同导出的式子在该点也等于零放在一起看。

~~~lean
∀ a b x : Int, solves a b x → solves a b (a-x) ∧ (2*x-a = 0 ↔ x = a-x) ∧ (2*x-a = 0 ↔ ∀ t, solves a b t → t = x) ∧ (solves 3 4 4 ∧ 2*(4:Int)-3 ≠ 0) ∧ (solves 6 (-9) 3 ∧ 2*(3:Int)-6 = 0)
~~~

**回译**　取整数 a、b、x，若 x 解 x²−ax−b＝0，则 a−x 也为根。导式 2x−a 为零与 x＝a−x 等价，也与 x 是唯一整数根等价。另在 a＝3、b＝4 时，4 为根且导式非零，a＝6、b＝−9 时，3 为根且导式为零。

**范围**　这里只审查黑格尔所列首一二次式，且先有整数根。高次多项式有重根也可能有别的根，不能移用唯一性。

### feet

[《逻辑学》存在论重写本，定量的无限性，附注三，TWA 5 361](<https://www.hegel-system.de/de/werke/05/05-01.htm#A665>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L213) · [Lean 第 230 行](../arguments/Hegel.lean#L230)

> 12 Flächenfuße

十二平方尺。

三次四尺和三尺乘四尺，得数都是十二。另用十分之一尺及相应的面积单位换算，便可看出长度与面积的区别。

~~~lean
times ⟨3,0⟩ ⟨4,1⟩ = ⟨12,1⟩ ∧ times ⟨3,1⟩ ⟨4,1⟩ = ⟨12,2⟩ ∧ inTenths ⟨12,1⟩ = 120 ∧ inTenths ⟨12,2⟩ = 1200 ∧ ¬ (∃ f : Nat → Nat, ∀ x, f x.value = inTenths x)
~~~

**回译**　同时记数与长度量纲的次数。两次所得都是十二，换成十分之一尺及相应的面积单位后，一次是一百二十，另一次是一千二百。单靠原有数字没有通用的换算法。

**范围**　用现代量纲和十进换算说明差别。未据此证明三维是空间的最后界限，亦未规定历史上一英尺如何细分。

### grains

[《逻辑学》存在论重写本，尺度，TWA 5 397](<https://www.hegel-system.de/de/werke/05/05-01.htm#A729>) · [正文第 221 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L221) · [Lean 第 239 行](../arguments/Hegel.lean#L239)

> wenn ein Korn weggenommen wird

取走一粒的时候。

从谷堆里取走一粒的例子中，每一次应允都像无关紧要。把应允逐次用下去会到达零粒。

~~~lean
∀ H : Nat → Prop, ∀ n, ¬ H 0 → H n → (∃ k, k < n ∧ H (k+1) ∧ ¬ H k) ∧ ¬ (∀ k, k < n → H (k+1) → H k)
~~~

**回译**　用一个固定谓词判零粒不是堆、n 粒是堆，便存在一对相邻数，多的一边是堆，少一粒就不是。普遍的逐步保留条件不成立。

**范围**　经典判定固定、按粒数排、只查有限段。没有推出日常语言已指定唯一临界点，也没有声称阈值由数的定义给出。

## 形式根据、实在根据与条件

### relation

[《逻辑学》本质论，矛盾的附注](<https://www.hegel-system.de/de/werke/06/06-01.htm#A990>) · [正文第 239 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L239) · [Lean 第 260 行](../arguments/Hegel.lean#L260)

> Vater ist das Andere des Sohnes

父亲是儿子的他者。

黑格尔说，离了同儿子的关系，此人还可以是一个男子，作为父亲却离不开这层关系。这里另让同一人在两段关系中分别为父、为子。

~~~lean
∀ {P : Type} (R : P → P → Prop), ((∃ x, asFather R x) ↔ ∃ y, asSon R y) ∧ (∃ f : Nat → Nat → Prop, (∀ n, ¬ f n n) ∧ asFather f 1 ∧ asSon f 1 ∧ ¬ asFather (fun _ _ : Nat => False) 1)
~~~

**回译**　按父子关系的两端分别定义两个称谓，有此父位就有此子位，反之亦然。可无人为自己的儿子而有人在两段关系中兼两位，去掉关系则该人不再有这个父位。

**范围**　定义只取相对于儿子的父位，没对女儿作推断。异项关系里的兼任不能充当同一意义下断言又否认的根据，黑格尔的矛盾概念还涉及双方的自立。

### foundation

[《逻辑学》本质论，第一篇第三章，规定了的根据，实在根据，TWA 6 住房例](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1040>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L243) · [Lean 第 18 行](../arguments/Hegel.lean#L18)

> wohl Grundlage, aber nicht Grund derselben

诚然是基础，却并非那些规定的根据。

房基和房屋都由有重量的材料构成。黑格尔把重性既列为房屋能立住的根据，也列为石头下落的根据。从这种共同规定到房屋的用途和布置还须说明关联。和前文形式根据的批评合读。

~~~lean
∀ {X B P N : Type} (b : X → B) (p : X → P) (n : B → N), (∃ x y, b x = b y ∧ p x ≠ p y) → ¬ Fixes (fun x => n (b x)) p ∧ ∀ f : X → N, Fixes b f → ¬ Fixes f p
~~~

**回译**　只要有两种情形的基础记录相同而布置不同，给基础另起名称便不能决定布置。任何随基础相同而相同的指标也不能决定布置。

**范围**　以相同输入是否总有相同输出检验一种充分性。房屋例里的差异作为见证明列在前提中。可决定也未必能解释，重力对二者的具体作用还未建模。

### together

[《逻辑学》本质论，事情进入实存，TWA 6 122](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1062>) · [正文第 247 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L247) · [Lean 第 272 行](../arguments/Hegel.lean#L272)

> Wenn alle Bedingungen einer Sache vorhanden sind

当一件事的一切条件具备时。

诸条件都曾具备和它们在同一时刻齐备有时间差。这里另设具备以后能够保持，逐项检查齐备的范围。

~~~lean
∀ R : Nat → Nat → Prop, (∀ c t u, t ≤ u → R c t → R c u) → (∀ c, ∃ t, R c t) → (∀ n, ∃ t, ∀ c, c < n → R c t) ∧ (∃ F : Nat → Nat → Prop, (∀ c t u, t ≤ u → F c t → F c u) ∧ (∀ c, ∃ t, F c t) ∧ ¬ (∃ t, ∀ c, F c t))
~~~

**回译**　条件一经具备便保持，且每项终能具备，则任取有限初段总有同一时刻全部齐备。若扩及整个无穷表，即使仍然保持，也可能没有这种时刻。

**范围**　把具备临时放到时间序列中试读。黑格尔在说事情的内容怎样在条件的总体中已有，并追究根据与条件的关系。不能把实存论证缩作排期问题。

## 从判断到推论，中项的规定

### rose

[《逻辑学》概念论，否定判断与无限判断，TWA 6 322–325](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1437>) · [正文第 257 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L257) · [Lean 第 294 行](../arguments/Hegel.lean#L294)

> die allgemeine Sphäre, die Farbe, ist erhalten

一般范围即颜色仍然保留。

「这朵玫瑰不红」否定某一种颜色。黑格尔读这类否定判断时保留了颜色这一较大的范围。

~~~lean
∀ {X C : Type} (F : X → C → Prop) (r : C) (x : X), ¬ F x r → ((∃ c, F x c) ↔ ∃ c, c ≠ r ∧ F x c) ∧ (∃ G : Bool → C → Prop, (∀ z, ¬ G z r) ∧ ¬ (∃ c, G true c))
~~~

**回译**　排除红后，有颜色与有一种异于红的颜色等价。若不给有色这项条件，还能有任何东西都不红而其中一个根本没有颜色的解释。

**范围**　没有从单独的否定式推出另有颜色，也未指定另一色。另见 A1443 的“玫瑰非象”，黑格尔关心这样的正确句还能怎样联结主谓。

### paint

[《逻辑学》主观逻辑，第一篇第三章，定在推论第一格，TWA 6，360–361](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1513>) · [正文第 265 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L265) · [Lean 第 37 行](../arguments/Hegel.lean#L37)

> die Wand kann dieses Schlusses unerachtet grün sein

尽管作了这个推论，墙却可能是绿的。

黑格尔让蓝涂层和黄涂层分别充当中项，考察只凭一个规定断言整堵墙的颜色。

~~~lean
wall true false = Hue.blue ∧ wall false true = Hue.yellow ∧ wall true true = Hue.green ∧ (∀ read : Bool → Hue, (∃ b y, read b ≠ wall b y) ∧ (∃ b y, read y ≠ wall b y))
~~~

**回译**　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只据有无蓝漆判色的规则都有失误之处，只据有无黄漆也一样。

**范围**　给定一次得绿的合成作为例证，不作颜料学断言。由一个具体例子可揭出省略的条件，还不足以说明一切定在推论都必然陷入矛盾。

### doubled

[《哲学全书》1830，§185 附释](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-185>) · [正文第 269 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L269) · [Lean 第 54 行](../arguments/Hegel.lean#L54)

> sich immer verdoppelnde Forderung

这个要求一再加倍。

推论以中项居间，两个前提本身却直接给出。这里把每个前提都再交给一个同形推论证明，逐层数出待证位置。

~~~lean
∀ k n : Nat, Demand k n ↔ n = 2 ^ k
~~~

**回译**　从一个待证位置出发，每轮把每个位置展开为两个前提。经过 k 轮能得到 n 个待证位置，当且仅当 n 为二的 k 次方。

**范围**　计算的是出现次数。同一个命题多处出现也算多次，不包含共用根据、循环预设或中止追问。不能由此断言任何证明的成本必指数增长。

**编者另设的条件检验**　把第 k 轮的位置数改作轮数的两倍。

~~~lean
∀ k n : Nat, Demand k n ↔ n = 2 * k
~~~

[反例与反证](../arguments/Hegel.lean#L404)　第三轮有八个待证位置。改写为 2k，第三轮只得到六个。

## 目的的实现、生命与认识

### practical

[《逻辑学》概念论，善的理念，TWA 6 545–548](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1817>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L287) · [Lean 第 307 行](../arguments/Hegel.lean#L307)

> daß er sich von dem Erkennen trennt

由于意志把自己同认识分开。

目的要经手段实现。以下把所处情形分开，检验选择适合该情形的手段还须能从所见中分辨什么。

~~~lean
∀ {O : Type} (s : Bool → O), ((∃ f : O → Bool, ∀ i, achieves i (f (s i))) ↔ s true ≠ s false) ∧ (∀ i, ∃ a, achieves i a) ∧ ¬ (∃ a, ∀ i, achieves i a)
~~~

**回译**　两种情形各需相应做法。按所见行事而总能成功，当且仅当所见能分辨两种情形。每一情形有办法，却没有一个做法在两处都行。

**范围**　用能分辨的资料来表现认识的一种作用。善的内容、意志怎样改造给定世界和两种理念的统一仍在式外。

## 《哲学科学全书》的自然哲学

### ellipse

[《哲学全书》自然哲学 §270 附释，GW 20 268 起，关于开普勒第三定律的第一点](<https://www.hegel-system.de/de/werke/09/09-01.htm#A620>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L297) · [Lean 第 327 行](../arguments/Hegel.lean#L327)

> A³/T² das Konstante

A³/T² 是那个不变量。

黑格尔以 A/T² 表示重力。这里核对代数变形，另将轨道尺度 A 同天体在椭圆上各处到力心的距离相比较。

~~~lean
(∀ a t b u, kepler a t b u ↔ inverseScaling a t b u) ∧ kepler 1 1 4 8 ∧ (2+6 : Nat) = 4+4 ∧ ¬ (∃ f : Nat → Nat → Nat, ∀ r, (r = 2 ∨ r = 6) → f 4 8 * (r*r) = 36)
~~~

**回译**　交叉相乘后两种代数写法等价。尺度与周期一和一、四和八满足相同比例。二与六的均值是四。同一组四和八给出的固定数无法在距离二、六两处乘距离平方都得三十六。

**范围**　正尺度和正周期下才把等式读成比例。另以半长轴四、焦点离中心二来解读两端距离。只检验从整轨尺度到瞬时距离的替换，未求解运动方程。

## 主观精神中的身体、自我意识和意志

### sign

[《哲学全书》1830，§458 附释、§462](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-458>) · [正文第 315 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L315) · [Lean 第 70 行](../arguments/Hegel.lean#L70)

> die Pyramide, in welche eine fremde Seele versetzt und aufbewahrt ist

一座移入并保存了异己灵魂的金字塔。

这里用金字塔比喻记号容纳一个同直观自身内容全然不同的内容。循名字认出事物还要经历名字的学得和记忆。

~~~lean
∃ f g : Bool → Bool, (∀ x, f (f x) = x ∧ g (g x) = x ∧ f x ≠ g x) ∧ (∀ x y, f x = f y ↔ g x = g y)
~~~

**回译**　两个声音和两项所指用同一对编号。可以给出两种指派，每种按同一规则再转换都能还原，两种对于哪些声音同指也一致，却对每个声音所指为何都不同。

**范围**　只用两种恰能自逆的规则举证。记号能脱开自身内容指别的东西，并不使个人随意改动公共语言。没有把黑格尔的象征也规定成这种编码。

## 人格、所有权和契约

### hours

[《法哲学原理》§67](<https://www.hegel-system.de/de/werke/07/07-01.htm#P67>) · [正文第 345 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L345) · [Lean 第 342 行](../arguments/Hegel.lean#L342)

> einen in der Zeit beschränkten Gebrauch

在时间上有所限制的使用。

§67 把有时限的使用同经劳动具体化的全部时间及生产的总体相对照。这里按各项契约和它们合在一起所占的时间分别记账。

~~~lean
∃ R : Nat → Nat → Prop, (∀ i, ∃ n, ∀ t, R i t → t < n) ∧ (∀ i j t, R i t → R j t → i = j) ∧ (∀ t, ∃ i, R i t) ∧ ¬ (∃ i, ∀ t, R i t)
~~~

**回译**　每份约定只占有界时段，各份互不重叠。每个时段都能被占用，却没有一份占去所有时间。

**范围**　用无尽的逐期约定检查量词。能否拒签、是否预先让渡未来的处置权仍待查。不能由逐期实际劳动推到人格已经被转让。

### reprisal

[《法哲学原理》§§102–103，TWA 7，196–198](<https://www.hegel-system.de/de/werke/07/07-01.htm#P102>) · [正文第 349 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L349) · [Lean 第 81 行](../arguments/Hegel.lean#L81)

> eine neue Verletzung

一次新的侵害。

私人报复意在取消旧侵害，对方却又在其中遭到一个特殊意志的行动。要解释为什么要求摆脱私人利害和力量偶然性的正义。

~~~lean
∀ {X : Type} (I : X → Prop) (R : X → X → Prop), (∃ x, I x) → (∀ x, I x → ∃ y, R x y ∧ I y) → ¬ ∃ n : X → Nat, ∀ x y, I x → R x y → I y → n y < n x
~~~

**回译**　有初次侵害，而且每次侵害都至少有一种回应也算侵害，就不可能给事件编自然数，使每当这样从侵害到新的侵害时数字都严格减小。

**范围**　量化可接续的回应，不说人人事实上必复仇。证明没有排除偶然和解，也没有证明任一公权力的惩罚就能终止争端。

## 行为、归责和良心

### tools

[《法哲学原理》§127 附释](<https://www.hegel-system.de/de/werke/07/07-01.htm#A447>) · [正文第 355 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L355) · [Lean 第 353 行](../arguments/Hegel.lean#L353)

> daß einem Schuldner Handwerkszeuge

让一位债务人保有手艺工具。

清偿时须给债务人保留维持生活的手段。重构为两项要求画出能同时满足的数额范围。

~~~lean
∀ w r d : Nat, r ≤ w → (∀ p, p ≤ d ∧ p+r ≤ w ↔ p ≤ min d (w-r)) ∧ (d ≤ w-r ↔ d+r ≤ w) ∧ (r > 0 → ¬ (w+r ≤ w))
~~~

**回译**　财产足够留出预定部分时，能付的款不超过所欠与剩余财产中较小的一项，反向也成立。全额清偿须在留足后仍够用。须留正额就不能全数交出。

**范围**　模型把工具等折成可分的整单位。留多少才够维持与身份相应的生计，以及何以紧急状态能成一项法权，要读正文。

## 市民社会的相互依赖

### divided

[《法哲学原理》§198](<https://www.hegel-system.de/de/werke/07/07-01.htm#P198>) · [正文第 377 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L377) · [Lean 第 364 行](../arguments/Hegel.lean#L364)

> die Abhängigkeit und die Wechselbeziehung

依赖和相互关系。

黑格尔把分工伴随的产量增加同劳动者之间日益紧密的依赖联系起来。下表记录每种物品仍须由谁供给。

~~~lean
(∀ i, 1+1 < made i true + made i false) ∧ (∀ g, 1+1 < made true g + made false g) ∧ (∀ i, (∃ g, made i g = 0) ∧ ¬ (∀ g, 0 < made i g)) ∧ (∀ i g, made i g = 0 → made (!i) g = 3)
~~~

**回译**　原先每人每种各一件。新表里每人总数、每种总数都超过二。每人都少一种，缺的那种全由另一人生产三件。

**范围**　举例预设产量和仍需两种产品。没有证明分工普遍提高每种产量，也没有把总数当作福利。

### sentence

[《法哲学原理》§214 附释，TWA 7 366–367](<https://www.hegel-system.de/de/werke/07/07-01.htm#A682>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L379) · [Lean 第 373 行](../arguments/Hegel.lean#L373)

> ein Tag Gefängnis zuviel oder zuwenig

多坐一天或少坐一天牢。

概念只给出一般界限，具体刑期仍须由法律或法官定下。黑格尔举一年、三百六十四天、一年另加若干天等选择，又说一天之差也会造成不公。

~~~lean
∀ l h : Nat, l ≤ 364 → 365 ≤ h → (∃ a b, l ≤ a ∧ a ≤ h ∧ l ≤ b ∧ b ≤ h ∧ a+1 = b) ∧ (∀ t, l ≤ t → t ≤ h → ∃ s, l ≤ s ∧ s ≤ h ∧ t ≠ s) ∧ (∀ t : Nat, t+1 ≠ t)
~~~

**回译**　若三百六十四与三百六十五天都落在范围内，便有相邻的两种选择。范围内每一选择都另有不同选择。天数一旦固定，加一天就不同。

**范围**　年按三百六十五天举例。没有断言界内任一数都是正义的，也没有由数字不同直接推出实施了不法。

### relief

[《法哲学原理》§245，TWA 7，390–391](<https://www.hegel-system.de/de/werke/07/07-01.htm#P245>) · [正文第 383 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L383) · [Lean 第 99 行](../arguments/Hegel.lean#L99)

> die Menge der Produktionen vermehrt

生产出来的数量会增加。

黑格尔考察借提供劳动机会保障生计时，增加生产同相应的有生产活动的消费者不足之间的关系。此处试算超出购买量的部分。

~~~lean
∀ s d m b : Nat, d ≤ s → (s - d < (s + m) - (d + b) ↔ b < m) ∧ ((s + m) - (d + b) = 0 ↔ s - d + m ≤ b)
~~~

**回译**　若原有供应不小于购买量，未售量增多恰须新增购买少于新增产出。余量降至零恰须新增购买能吸收原有余量和新增产出。

**范围**　自然数减法最低为零。这里假定一种同质品、同一期间，购买量按可吸收的量计算，没有决定就业如何改变需求、价格或劳动者的荣誉感。

**编者另设的条件检验**　只要新增购买吸收了新增产品，就认为旧的滞销也消失。

~~~lean
∀ s d m b : Nat, d ≤ s → (s - d < (s + m) - (d + b) ↔ b < m) ∧ ((s + m) - (d + b) = 0 ↔ m ≤ b)
~~~

[反例与反证](../arguments/Hegel.lean#L410)　原有两件只卖一件，再产一件又卖一件，未售量仍为一件。

## 国家、行政和等级会议

### boroughs

[《论英国改革法案》1831，TWA 11 83–88](<https://www.hegel-system.de/de/werke/11/11-01.htm#A112>) · [正文第 407 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L407) · [Lean 第 385 行](../arguments/Hegel.lean#L385)

> nach der damaligen Bevölkerung

照当时的人口。

黑格尔说，各地今日的人口、财富和重要性已同旧选举权的分配不相称。这里另设两地的原有席位严格按原有人口成比例，考察人口变动的后果。

~~~lean
∀ a b c d m n : Nat, 0 < m → a*n = b*m → a*d ≠ b*c → c*n ≠ d*m
~~~

**回译**　甲地原有正数席位，原人口的交叉乘积同席位配比相合。两地新旧人口交叉相乘不等，则新人口无法继续合于原有席位配比。

**范围**　只取人口一项，比例解释另假定两地人口与席位都为正。原文也说地区的重要性、财富和利益，未把人口单独当作正当代表的尺度。
