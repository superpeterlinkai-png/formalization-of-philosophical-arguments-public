# 黑格尔　逐项对读与反例

[回到本章](../Hegel.md) · [总目](../README.md) · [定义与证明](../arguments/Hegel.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 《精神现象学》中的整体和经验

### bud

[《精神现象学》序言 ¶2](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-2>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L21) · [Lean 第 107 行](../arguments/Hegel.lean#L107)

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

[《精神现象学》感性确定性，¶¶95–107](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95>) · [正文第 39 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L39) · [Lean 第 5 行](../arguments/Hegel.lean#L5)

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

[《精神现象学》理性，“精神的动物王国” ¶¶413–418](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-417>) · [正文第 145 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L145) · [Lean 第 128 行](../arguments/Hegel.lean#L128)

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

[《精神现象学》精神，绝对自由与恐怖 ¶¶584、588–590](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-589>) · [正文第 177 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L177) · [Lean 第 139 行](../arguments/Hegel.lean#L139)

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

[《精神现象学》绝对知识 ¶808](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>) · [正文第 219 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L219) · [Lean 第 151 行](../arguments/Hegel.lean#L151)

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

[《逻辑学》存在论重写本，定量的无限性，附注一，TWA 5 286–287、303–304](<https://www.hegel-system.de/de/werke/05/05-01.htm#A573>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L235) · [Lean 第 168 行](../arguments/Hegel.lean#L168)

> 4 und 14 oder 6 und 21

四和十四，或六和二十一。

二和七可以用不同的量替换而维持比。讨论欧拉的零比零时须另查零是否能作同样的替身。

~~~lean
sameRatio 2 7 4 14 ∧ sameRatio 2 7 6 21 ∧ (∀ k, sameRatio 2 7 (2*k) (7*k)) ∧ (∀ a b, sameRatio a b 0 0) ∧ ¬ (∀ a b c d e f, sameRatio a b c d → sameRatio c d e f → sameRatio a b e f) ∧ (∀ a b c d e f, 0 < d → sameRatio a b c d → sameRatio c d e f → sameRatio a b e f)
~~~

**回译**　若按交叉乘积相等来判定同一比，二比七同四比十四、六比二十一相合，也同将二和七各乘任一自然数所得的一对相合。每一对都同零和零这一对相合，这个关系不传递。若中间一对的第二项为正，传递便成立。

**范围**　这里检验一种裸的乘积判准。没有把零比零定义为数。微分系数包含的变化关系还未进入这个判准。

### repeated

[《逻辑学》存在论重写本，微分计算的附注，TWA 5 343–345](<https://www.hegel-system.de/de/werke/05/05-01.htm#A645>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L243) · [Lean 第 196 行](../arguments/Hegel.lean#L196)

> ob sie gleiche Wurzeln haben

它们有没有重根。

把一元二次式在某一点等于零，同导出的式子在该点也等于零放在一起看。

~~~lean
∀ a b x : Int, solves a b x → solves a b (a-x) ∧ (2*x-a = 0 ↔ x = a-x) ∧ (2*x-a = 0 ↔ ∀ t, solves a b t → t = x) ∧ (solves 3 4 4 ∧ 2*(4:Int)-3 ≠ 0) ∧ (solves 6 (-9) 3 ∧ 2*(3:Int)-6 = 0)
~~~

**回译**　取整数 a、b、x，若 x 解 x²−ax−b＝0，则 a−x 也为根。导式 2x−a 为零与 x＝a−x 等价，也与 x 是唯一整数根等价。另在 a＝3、b＝4 时，4 为根且导式非零，a＝6、b＝−9 时，3 为根且导式为零。

**范围**　这里只审查黑格尔所列首一二次式，且先有整数根。高次多项式有重根也可能有别的根，不能移用唯一性。

### feet

[《逻辑学》存在论重写本，定量的无限性，附注三，TWA 5 361](<https://www.hegel-system.de/de/werke/05/05-01.htm#A665>) · [正文第 245 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L245) · [Lean 第 225 行](../arguments/Hegel.lean#L225)

> 12 Flächenfuße

十二平方尺。

三次四尺和三尺乘四尺，得数都是十二。另用十分之一尺及相应的面积单位换算，便可看出长度与面积的区别。

~~~lean
times ⟨3,0⟩ ⟨4,1⟩ = ⟨12,1⟩ ∧ times ⟨3,1⟩ ⟨4,1⟩ = ⟨12,2⟩ ∧ inTenths ⟨12,1⟩ = 120 ∧ inTenths ⟨12,2⟩ = 1200 ∧ ¬ (∃ f : Nat → Nat, ∀ x, f x.value = inTenths x)
~~~

**回译**　同时记数与长度量纲的次数。两次所得都是十二，换成十分之一尺及相应的面积单位后，一次是一百二十，另一次是一千二百。单靠原有数字没有通用的换算法。

**范围**　用现代量纲和十进换算说明差别。未据此证明三维是空间的最后界限，亦未规定历史上一英尺如何细分。

### grains

[《逻辑学》存在论重写本，尺度，TWA 5 397](<https://www.hegel-system.de/de/werke/05/05-01.htm#A729>) · [正文第 253 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L253) · [Lean 第 234 行](../arguments/Hegel.lean#L234)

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

[《逻辑学》本质论，矛盾的附注](<https://www.hegel-system.de/de/werke/06/06-01.htm#A990>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L271) · [Lean 第 255 行](../arguments/Hegel.lean#L255)

> Vater ist das Andere des Sohnes

父亲是儿子的他者。

黑格尔说，离了同儿子的关系，此人还可以是一个男子，作为父亲却离不开这层关系。这里另让同一人在两段关系中分别为父、为子。

~~~lean
∀ {P : Type} (R : P → P → Prop), ((∃ x, asFather R x) ↔ ∃ y, asSon R y) ∧ (∃ f : Nat → Nat → Prop, (∀ n, ¬ f n n) ∧ asFather f 1 ∧ asSon f 1 ∧ ¬ asFather (fun _ _ : Nat => False) 1)
~~~

**回译**　按父子关系的两端分别定义两个称谓，有此父位就有此子位，反之亦然。可无人为自己的儿子而有人在两段关系中兼两位，去掉关系则该人不再有这个父位。

**范围**　定义只取相对于儿子的父位，没对女儿作推断。异项关系里的兼任不能充当同一意义下断言又否认的根据，黑格尔的矛盾概念还涉及双方的自立。

### foundation

[《逻辑学》本质论，实在根据，GW 11，309 页](<https://hegel.idealismedition.com/text?work=gw-11#page-326>) · [正文第 275 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L275) · [Lean 第 15 行](../arguments/Hegel.lean#L15)

> wohl Grundlage, aber nicht Grund derselben

诚然是基础，却并非这些规定的根据。

以重性说明房屋的立稳。构成居室的特定安排还有其他内容，它同重性的关系是外在的。

~~~lean
∀ {D : Type} (supports explains externalToWeight : D → Prop) (standing arrangement : D), explains standing → supports arrangement → externalToWeight arrangement → (∀ d, externalToWeight d → ¬ explains d) → standing ≠ arrangement ∧ (∃ d, supports d ∧ ¬ explains d) ∧ ¬ (∀ d, supports d → explains d)
~~~

**回译**　若重性足以说明立稳，为居室的安排提供基础，安排本身却外在于重性，那么按外在于重性的规定不能单凭它来说明这一前提，立稳与安排有别，重性给某项规定提供基础也不足以说它说明了这项规定。

**范围**　supports 指提供物质基础，explains 指单凭重性为这项规定给出根据。两处都说同一个房屋。

### together

[《逻辑学》本质论，事情进入实存，GW 11，321 页](<https://hegel.idealismedition.com/text?work=gw-11#page-338>) · [正文第 279 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L279) · [Lean 第 268 行](../arguments/Hegel.lean#L268)

> Die ganze Sache muß in ihren Bedingungen da seyn

整个事情必须在它的条件中存在。

黑格尔说，事情在进入实存以前，已有其在条件中的定在。取出那些散见于条件中的内容，便可以同事情整体的内容相对读。

~~~lean
∀ {C D : Type} (condition present : C → Prop) (belongs : D → Prop) (inCondition : D → C → Prop), (∀ d, belongs d → ∃ c, condition c ∧ inCondition d c) → (∀ d c, condition c → inCondition d c → belongs d) → (∀ c, condition c → present c) → ∀ d, belongs d ↔ ∃ c, condition c ∧ present c ∧ inCondition d c
~~~

**回译**　若事情的每项规定都能在某项条件中找到，在条件中如此列入的内容也都属于这件事，则条件齐备时，属于这件事的规定恰是能在已具备的条件里找到的这些规定。

**范围**　inCondition 只记条件中就此事而取的那部分内容。原文还要从分散在诸条件中的多样性进到它们的统一。

## 从判断到推论，中项的规定

### rose

[《逻辑学》概念论，否定判断与无限判断，TWA 6 322–325](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1437>) · [正文第 289 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L289) · [Lean 第 283 行](../arguments/Hegel.lean#L283)

> die allgemeine Sphäre, die Farbe, ist erhalten

一般范围即颜色仍然保留。

「这朵玫瑰不红」否定某一种颜色。黑格尔读这类否定判断时保留了颜色这一较大的范围。

~~~lean
∀ {X C : Type} (F : X → C → Prop) (r : C) (x : X), ¬ F x r → ((∃ c, F x c) ↔ ∃ c, c ≠ r ∧ F x c) ∧ (∃ G : Bool → C → Prop, (∀ z, ¬ G z r) ∧ ¬ (∃ c, G true c))
~~~

**回译**　排除红后，有颜色与有一种异于红的颜色等价。若不给有色这项条件，还能有任何东西都不红而其中一个根本没有颜色的解释。

**范围**　没有从单独的否定式推出另有颜色，也未指定另一色。另见 A1443 的“玫瑰非象”，黑格尔关心这样的正确句还能怎样联结主谓。

### paint

[《逻辑学》主观逻辑，第一篇第三章，定在推论第一格，TWA 6，360–361](<https://www.hegel-system.de/de/werke/06/06-01.htm#A1513>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L297) · [Lean 第 37 行](../arguments/Hegel.lean#L37)

> die Wand kann dieses Schlusses unerachtet grün sein

尽管作了这个推论，墙却可能是绿的。

黑格尔让蓝涂层和黄涂层分别充当中项，考察只凭一个规定断言整堵墙的颜色。

~~~lean
wall true false = Hue.blue ∧ wall false true = Hue.yellow ∧ wall true true = Hue.green ∧ (∀ read : Bool → Hue, (∃ b y, read b ≠ wall b y) ∧ (∃ b y, read y ≠ wall b y))
~~~

**回译**　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只据有无蓝漆判色的规则都有失误之处，只据有无黄漆也一样。

**范围**　给定一次得绿的合成作为例证，不作颜料学断言。由一个具体例子可揭出省略的条件，还不足以说明一切定在推论都必然陷入矛盾。

### doubled

[《哲学全书》1830，§185 附释](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-185>) · [正文第 301 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L301) · [Lean 第 54 行](../arguments/Hegel.lean#L54)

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

[反例与反证](../arguments/Hegel.lean#L386)　第三轮有八个待证位置。改写为 2k，第三轮只得到六个。

## 目的的实现、生命与认识

### practical

[《逻辑学》主观逻辑，善的理念，GW 12，234–235 页](<https://hegel.idealismedition.com/text?work=gw-12#page-239>) · [正文第 323 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L323) · [Lean 第 295 行](../arguments/Hegel.lean#L295)

> Wiederhohlung der Voraussetzung des nicht ausgeführten Zweckes

重复那个目的尚未实行的预设。

目的已有实际的实行。若立刻又回到实行以前的预设，客观概念的主观态度便被保存下来，目的的实现也就只显为个别的一次。

~~~lean
∀ {A : Type} (realized repeats forgets appearsSingle reflects : A → Prop), (∀ a, realized a → repeats a → forgets a ∧ appearsSingle a) → (∀ a, reflects a → ¬ forgets a) → ∀ a, realized a → (repeats a → appearsSingle a) ∧ (reflects a → ¬ repeats a)
~~~

**回译**　若实行后仍重复原先的预设便忘却了已成的改变，使实行只显为一个个别行动，而反思这一实行就不会忘却该改变，那么在已经实行的条件下，重复预设使行动显为个别，反思实行则排除这一重复。

**范围**　第 234 页写预设的重复，第 235 页写对实行本身的反思。两项判断都以前述目的确已实行为限。

## 地点、落体与行星运动

### ellipse

[《哲学全书》自然哲学 §270 附释，GW 20 268 起，关于开普勒第三定律的第一点](<https://www.hegel-system.de/de/werke/09/09-01.htm#A620>) · [正文第 395 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L395) · [Lean 第 307 行](../arguments/Hegel.lean#L307)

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

[《哲学全书》1830，§458 附释、§462](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-458>) · [正文第 433 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L433) · [Lean 第 70 行](../arguments/Hegel.lean#L70)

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

[《法哲学原理》§§66–67，初印本 68–70 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P67>) · [正文第 487 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L487) · [Lean 第 323 行](../arguments/Hegel.lean#L323)

> ganzen durch die Arbeit konkreten Zeit

经由劳动而具体的全部时间。

第 67 节从个别产品和有时限的使用写到全部劳动时间与生产的总体。附释给出这一步的理由，一种力量的全部表现就是这力量本身。

~~~lean
∀ {G T P E : Type} (time : T → Prop) (product : P → Prop) (expression : E → Prop) (givesTime : G → T → Prop) (givesProduct : G → P → Prop) (givesExpression : G → E → Prop) (activity personality lawful : G → Prop), (∀ g, (∀ t, time t → givesTime g t) → (∀ p, product p → givesProduct g p) → ∀ e, expression e → givesExpression g e) → (∀ g, (∀ e, expression e → givesExpression g e) → activity g) → (∀ g, activity g → personality g) → (∀ g, lawful g → ¬personality g) → ∀ g, (∀ t, time t → givesTime g t) → (∀ p, product p → givesProduct g p) → activity g ∧ personality g ∧ ¬lawful g
~~~

**回译**　若将全部劳动时间和全部生产一并交出就涵盖活动能力的全部表现，交出全部表现也就交出了普遍活动本身，因而交出人格，而人格不可合法让与，那么这样交出时间和生产的总体，便让出了活动和人格，因而不合乎法。

**范围**　由劳动时间与生产涵盖活动能力的一切表现，是把第 67 节正文同附释连读时写明的解释。人格不可让与来自第 66 节。

## 不法、损害和刑罚

### reprisal

[《法哲学原理》§§102–103、220](<https://www.hegel-system.de/de/werke/07/07-01.htm#P102>) · [正文第 503 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L503) · [Lean 第 80 行](../arguments/Hegel.lean#L80)

> eine neue Verletzung

一次新的侵害。

第 102 节说复仇作为报偿有正当的内容。就出自私人意志的行动形式而言，受报复者又把它看成侵害。第 220 节回指这里，说明法院怎样接手追诉和处罚。

~~~lean
∀ {E : Type} (injury reprisal justContent privateAct : E → Prop) (answers : E → E → Prop), (∀ x y, injury x → answers x y → reprisal y → justContent y ∧ privateAct y) → (∀ y, reprisal y → privateAct y → injury y) → ∀ x y z, injury x → answers x y → reprisal y → answers y z → reprisal z → (justContent y ∧ injury y) ∧ (justContent z ∧ injury z)
~~~

**回译**　若对侵害作出的私人复仇在报偿内容上正当，在作为私人行动的形式上又成了侵害，那么当一次复仇再招来复仇，两次行动就各有这两项规定。

**范围**　取原段所说相继报复的情形。两次报复之间的联系在前提中写出。内容的正当性按原文限于报偿这一面。

## 行为、归责和良心

### tools

[《法哲学原理》§127 附释，初印本 123–124 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#A447>) · [正文第 521 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L521) · [Lean 第 337 行](../arguments/Hegel.lean#L337)

> daß einem Schuldner Handwerkszeuge

给债务人留下手工工具。

债务人的财物虽已计在债权人名下，仍须给他留下维持生计所需的部分。黑格尔列举手工工具、农具和衣物，补上甚至要使他能按自己的身份维持生活。

~~~lean
∀ {X : Type} (belongToCreditors : X → Prop) (sustains : (X → Prop) → Prop) (kept : X → Prop), (∀ x, kept x → belongToCreditors x) → sustains kept → ∀ x, (∀ r, (∀ y, r y → belongToCreditors y) → sustains r → r x) → kept x ∧ belongToCreditors x
~~~

**回译**　在属于债权人的货物中，留给债务人的一组物品须能维持相应的生计。若一件工具在每一种能维持这种生计的保留方案中都不可少，它就在留给债务人的物品中，也属原来计归债权人的那批财物。

**范围**　把能否维持相应生活当作对整组物品的判断。「每一种方案都不可少」是这里推出应留下某件特定物品所加的条件。原文列举物品的种类。

## 市民社会的相互依赖

### divided

[《法哲学原理》§§196–199，初印本 198–200 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P198>) · [正文第 561 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L561) · [Lean 第 346 行](../arguments/Hegel.lean#L346)

> die Abhängigkeit und die Wechselbeziehung

依赖与相互联系。

劳动专门化使个人从事的工作变得简单，产量和技能又能提高。黑格尔在同一节说到，为了满足其余需要，人们愈来愈依赖彼此的劳动。

~~~lean
∀ {W G : Type} (needs produces : W → G → Prop) (before after : W → Nat) (w : W), before w < after w → (∃ g, needs w g ∧ ¬produces w g) → (∀ g, needs w g → ∃ v, produces v g) → before w < after w ∧ ∃ g, needs w g ∧ (∃ v, v ≠ w ∧ produces v g) ∧ ∀ v, produces v g → v ≠ w
~~~

**回译**　若一位劳动者的产量提高，所需之物都有人生产，其中有一种他自己不生产，那么在产量提高的同时，他有一项需要对应的生产者确实存在，且任何生产这种物品的都是别人。

**范围**　产量按同一项产品计，提高作为已知条件。证明展开的是专门化时需要怎样依赖他人的劳动。能否凭自己的收入取得产品，还涉及第 200 节所说的条件。

## 法律、司法与公共照管

### sentence

[《法哲学原理》§214 附释，TWA 7 366–367](<https://www.hegel-system.de/de/werke/07/07-01.htm#A682>) · [正文第 571 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L571) · [Lean 第 360 行](../arguments/Hegel.lean#L360)

> ein Tag Gefängnis zuviel oder zuwenig

多坐一天或少坐一天牢。

概念只给出一般界限，具体刑期仍须由法律或法官定下。黑格尔举一年、三百六十四天、一年另加若干天等选择，又说一天之差也会造成不公。

~~~lean
∀ l h : Nat, l ≤ 364 → 365 ≤ h → (∃ a b, l ≤ a ∧ a ≤ h ∧ l ≤ b ∧ b ≤ h ∧ a+1 = b) ∧ (∀ t, l ≤ t → t ≤ h → ∃ s, l ≤ s ∧ s ≤ h ∧ t ≠ s) ∧ (∀ t : Nat, t+1 ≠ t)
~~~

**回译**　若三百六十四与三百六十五天都落在范围内，便有相邻的两种选择。范围内每一选择都另有不同选择。天数一旦固定，加一天就不同。

**范围**　年按三百六十五天举例。没有断言界内任一数都是正义的，也没有由数字不同直接推出实施了不法。

## 贫困、救济和同业团体

### relief

[《法哲学原理》§245，TWA 7，390–391](<https://www.hegel-system.de/de/werke/07/07-01.htm#P245>) · [正文第 591 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L591) · [Lean 第 94 行](../arguments/Hegel.lean#L94)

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

[反例与反证](../arguments/Hegel.lean#L392)　原有两件只卖一件，再产一件又卖一件，未售量仍为一件。

## 等级会议与舆论

### boroughs

[《论英国改革法案》1831，TWA 11，84–85 页](<https://www.hegel-system.de/de/werke/11/11-01.htm#A110>) · [正文第 651 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hegel.md?plain=1#L651) · [Lean 第 372 行](../arguments/Hegel.lean#L372)

> auf zwei bis drei Einwohner (und zwar Pächter) herabgekommene Flecken

居民已减至两三人的小镇，这些居民还是佃户。

黑格尔说，这样的小镇还保有推派议员的权利，后来兴盛起来的城市有的已达十万人以上却没有这项权利。下文谈这种选举权分布怎样使议席的支配集中到少数人手中。

~~~lean
∀ {B : Type} (population : B → Nat) (canReturn : B → Prop), (∃ b, (population b = 2 ∨ population b = 3) ∧ canReturn b) → (∃ b, 100000 ≤ population b ∧ ¬canReturn b) → ∃ b c, population b < population c ∧ canReturn b ∧ ¬canReturn c ∧ b ≠ c
~~~

**回译**　如果有仅剩两三个居民仍有推派权的小镇，又有至少十万人的城市缺少这项权利，就存在人口更少的地方有权推派议员，人口更多的另一地反而没有此权。

**范围**　人口与权利均依这篇文章开头的叙述列为前提。证明只说明文中所指的一种不相称。这里没有另查当时各镇的选举人册。
