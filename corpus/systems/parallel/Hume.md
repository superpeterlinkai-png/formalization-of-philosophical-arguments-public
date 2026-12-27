# 休谟　逐项对读与反例

[回到本章](../Hume.md) · [总目](../README.md) · [定义与证明](../arguments/Hume.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 一种从未见过的蓝

### recalled

[《人性论》T 1.1.7.8，SBN 21](<https://davidhume.org/texts/t/full>) · [正文第 25 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L25) · [Lean 第 73 行](../arguments/Hume.lean#L73)

> the three angles of a triangle are equal to each other

三角形的三个角彼此相等。

休谟让人先想到等边的一例，设想接着作出一句对这幅形象为真、对三角形一般却为假的断言，考察怎样想起别的实例。

~~~lean
triangle 60 60 60 ∧ (∀ a b c, triangle a b c → a = b → b = c → a = 60) ∧ triangle 50 60 70 ∧ ¬ (∀ a b c, triangle a b c → a = b ∧ b = c)
~~~

**回译**　正整数度数、三角之和一百八十度。相等时各为六十度。另有五十、六十、七十度的一例，足以排除所有三角形三角相等。

**范围**　50、60、70 度是这里另取的一例。合用三角形内角和与这一个实例，即可指出哪句话须改。别例怎样应需要而浮现，休谟诉诸用词的习惯。

## 墨点的远近和笛声的先后

### ink

[《人性论》T 1.2.1.4，SBN 27–28](<https://davidhume.org/texts/t/full>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L31) · [Lean 第 82 行](../arguments/Hume.lean#L82)

> a spot of ink upon paper

纸上的一个墨点。

纸上的墨点逐渐远去，休谟以消失前的最后印象说明目前的最小可辨单位。放大以后见到的各部分属于另一次印象。

~~~lean
∃ S M : Nat → Nat, (∀ n, S n = 1) ∧ (∀ n, S n < M n) ∧ (∀ n, M n < M (n+1)) ∧ ¬ (∃ f : Nat → Nat, ∀ n, f (S n) = M n)
~~~

**回译**　一系列样本可在远看时同为一个单位，放大时各自更多且递增。远看的数不足以恢复后一个数。

**范围**　比较不同样本。下一节将关于观念的结论推及对象要用充分表象的主张，此例只查两种观察。

### succession

[《人性论》T 1.2.3.10，SBN 36–37](<https://davidhume.org/texts/t/full>) · [正文第 33 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L33) · [Lean 第 94 行](../arguments/Hume.lean#L94)

> time be not a sixth impression

时间并非第六个印象。

五声笛音按次序传来，时间观念来自它们呈现的方式。只记录哪些声音出现过，会丢掉相继的次序。

~~~lean
∃ x y : List Nat, x.length = 5 ∧ y.length = 5 ∧ (∀ n, n ∈ x ↔ n ∈ y) ∧ x ≠ y
~~~

**回译**　两列各含五项，每一编号在一列中出现当且仅当它在另一列出现。两列仍可不同。

**范围**　这里每个编号在构造中只用一次。时间可否离开变化被想、无变化时怎样估计时长，均未由排列定理解决。

## 习惯、信念与必然联系

### otherSource

[《人类理解研究》VII，第二部，§60](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L59) · [Lean 第 6 行](../arguments/Hume.lean#L6)

> if the first object had not been, the second never had existed

如果前一个对象未曾出现，后一个也就从未存在。

休谟先说与前物相似者总有类似后物相随，再将“若无前物，后物也不会有”称作换一种说法。这里另外容许有别的途径带来后物，考察该改述所需的条件。

~~~lean
¬ (∀ A B : Bool → Prop, A true → B true → (∀ i, A i → B i) → (¬ A false → ¬ B false))
~~~

**回译**　原场合有甲且随后有乙，凡有甲的场合都跟着乙。单凭这些条件，不能一概推出在指定的另一个场合没有甲就没有乙。

**范围**　把另一个场合作为反事实相比较的情形，是演算的选择。乙的先后位置由 B 的读法给出。式中未指定何谓相关的相似情形。

**编者另设的条件检验**　在指定的另一个场合，把若无前者就无后者当作单向相随已经保证的结果。

~~~lean
(∀ A B : Bool → Prop, A true → B true → (∀ i, A i → B i) → (¬ A false → ¬ B false))
~~~

[反例与反证](../arguments/Hume.lean#L297)　让甲只在原场合出现，乙在两个场合都有，即可见这一步改写所需的条件。

### evidence

[1745 年《一位绅士致爱丁堡友人书》§26，回应第二项指控，第 426–427 页](<https://raw.githubusercontent.com/earlytexts/corpus/715f0cb3a15af3d965ba5ae52ae83a155802accd/data/works/hume/lg/1745.mit>) · [正文第 61 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L61) · [Lean 第 104 行](../arguments/Hume.lean#L104)

> supported by _moral Evidence_

有基于经验的事实证据支持。

辩护人说明他质疑“凡有开端皆有因”凭何种证据成立。原段还另列感官证据。这里的 moral 同行为善恶无关，靠它得到的确信可以同数学上的确信一样高。

~~~lean
∀ {J : Type} (A I D M : J → Prop) (m : J), A m → M m → ¬ I m → ¬ D m → (∃ j, M j ∧ A j ∧ ¬ I j ∧ ¬ D j) ∧ ¬ (∀ j, ¬ I j → ¬ D j → ¬ A j)
~~~

**回译**　设辩护者肯定命题 m，认为它有事实证据，却不归入直观或演证。那么确有由事实证据支持、得到他肯定而不属直观或演证的命题。断不能一概从后两类根据的缺席推出他不肯定这项命题。

**范围**　m 取“凡开始存在者皆有因”。A 记辩护者的肯定。结论关乎他在信中持何主张。下划线是所链校本的强调标记。

## 因果研究的八条规则

### heat

[《人性论》T 1.3.15.9，第七条，SBN 174](<https://davidhume.org/texts/t/full>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L73) · [Lean 第 128 行](../arguments/Hume.lean#L128)

> it degenerates into pain

它转而变为痛苦。

一定的热度使人愉快，调低热度，愉快也减少。若往上调，超过一定限度却会感到痛苦。原文由此限制随强度增减的推断。

~~~lean
∀ k : Nat, 0 < k → (∀ a b, a < b → b ≤ k → pleasant k a < pleasant k b) ∧ 0 < pleasant k k ∧ pleasant k (k+1) < 0 ∧ ¬ (∀ a b, a < b → pleasant k a < pleasant k b)
~~~

**回译**　可给任一正阈值配上反应曲线，阈内越热越愉快，阈值处仍为正，再加一级已为负。不能推出全程递增。

**范围**　正负只记感受方向及示意强弱。断崖式下降和具体温标都来自模型。

### assistance

[《人性论》T 1.3.15.10，第八条，SBN 174–175](<https://davidhume.org/texts/t/full>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L73) · [Lean 第 142 行](../arguments/Hume.lean#L142)

> is not the sole cause of that effect

它并非那个效果的唯一原因。

考察候选原因已齐备而一时未有效果，后来却见效果发生。

~~~lean
∀ {X Y : Type} (C : X → Nat) (A : X → Y) (E : X → Bool) (x y : X), C x = C y → E x = false → E y = true → (¬ ∃ f : Nat → Bool, ∀ u, f (C u) = E u) ∧ ((∃ g : Nat → Y → Bool, ∀ u, g (C u) (A u) = E u) → A x ≠ A y)
~~~

**回译**　同一项条件配过不同的紧接结果，单凭它的函数不够。若加另一条件就能确定结果，新条件在这两次必定不同。

**范围**　把 E 读作紧接的效果，是取自第八条的解释。函数表达完全相同的条件有相同的结果。时间先后和辅助原因是哪一物仍由原段说明。

## 骰面上的图样与史书的传抄

### faces

[《人性论》T 1.3.11.6、12–13，SBN 125–130](<https://davidhume.org/texts/t/full>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L77) · [Lean 第 113 行](../arguments/Hume.lean#L113)

> Four sides are suppos'd in the present case to have the same figure

假定其中四个面带有相同的图样。

休谟先把向上一面会出现的预期分到各面。考察将出现哪种图样时，通向同一图样的冲力合在一起，较小的力量按其所能抵去较大力量的一部分。

~~~lean
die.length = 6 ∧ (die.filter id).length = 4 ∧ (die.filter Bool.not).length = 2 ∧ ∀ w : Nat, 0 < w → (die.filter id).length * w - (die.filter Bool.not).length * w = 2*w ∧ 0 < 2*w
~~~

**回译**　骰子共六面。四面带同一图样，另两面带另一图样。每面若各有 w 份冲力，w 是正整数，按图样汇集再相抵，前者多出 2w 份，这个余量为正。

**范围**　用相同整数份额表示想象平分到六面的冲力，按原文取四面与两面。关于信念的活泼程度，休谟另有说明。

### editions

[《人性论》T 1.3.13.6，SBN 146](<https://davidhume.org/texts/t/full>) · [正文第 79 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L79) · [Lean 第 265 行](../arguments/Hume.lean#L265)

> the fidelity of Printers and Copists

印刷者和抄写者的忠实。

在原有证据已足的假设下，比较相同种类的传递与每次容许改动的记录。

~~~lean
∀ {X : Type} (v : Nat → X) (P : X → Prop), (∀ i, P (v i) ↔ P (v (i+1))) → (∀ n, P (v 0) ↔ P (v n)) ∧ (∀ n : Nat, 1 < n → ∃ d : Nat → Nat, (∀ i, d (i+1) = d i + 1) ∧ d n > d 0 + 1)
~~~

**回译**　每次若都保留同一断言，无论传几次它仍与首本相合。另设一项细节每次改一单位，过两次或以上便可多于一单位。

**范围**　精确保持强于把执笔者视为同样可信。后例另取一个数字序列，每次同向改动。式里没有规定这个数字取自前面的同一套抄本。两者都不从抄本数目推出原始证人的可靠性。

### diminishing

[《人性论》T 1.4.1.6，SBN 182–183](<https://davidhume.org/texts/t/full>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L81) · [Lean 第 158 行](../arguments/Hume.lean#L158)

> No finite object can subsist under a decrease repeated in infinitum

有限量承受无穷次减损便不能留存。

每次再评估自己的可靠程度，原先的确信都会受损。这里考察减损幅度对所余信念的影响。

~~~lean
(∀ n : Nat, 0 < 2*n+2 ∧ 2*n+2 < 2*(n+2)) ∧ (∀ n : Nat, (n+3)*(2*n+2) < (n+2)*(2*n+4))
~~~

**回译**　各项取 (n+2)/(2n+2)，分母皆正，数值始终大于二分之一，后一项又严格小于前一项。

**范围**　用交叉相乘避开取整。例子要求给出减损方式，未声称休谟采用这些分数，也没有把实际怀疑当成概率计算器。

## 知觉的中断、物体的持续与人格同一

### appendix

[《人性论》附录 20–21，SBN 635–636](<https://davidhume.org/texts/t/full>) · [正文第 99 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L99) · [Lean 第 17 行](../arguments/Hume.lean#L17)

> the mind never perceives any real connexion among distinct existences

心灵从未知觉到不同存在之间的任何真实联结。

同段另一条是相区别的知觉各为不同的存在。休谟承认无法满意地说明这些知觉如何在意识中连成一体。

~~~lean
∃ (p : Nat → Nat) (T M : Nat → Nat → Prop) (u v : Nat → Nat), (∀ i j, i ≠ j → p i ≠ p j) ∧ (∀ i j, p i ≠ p j → ¬ T i j) ∧ M 1 0 ∧ (∀ i j, M i j → u i = u j ∧ v i = v j) ∧ u 0 = u 2 ∧ v 0 ≠ v 2
~~~

**回译**　可以使各次知觉互异，任两次不同知觉间都觉察不到真实纽带，第 1 次记起第 0 次。两种归组 u、v 都将凡由记忆相连的两次归在同组。第 0 次与第 2 次在 u 中同组，在 v 中异组。

**范围**　两种分组都是另设的。记忆牵连会影响分组，未觉察真实纽带这一项没有参与分组。附录中的困难也及于已经互相联想的知觉怎样结合在同一意识中。

## 喜悲的混合与亲友的消息

### traces

[《论激情》P 1.10–12，Bea 4](<https://davidhume.org/texts/p/full>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L129) · [Lean 第 169 行](../arguments/Hume.lean#L169)

> the vibrations still retain some sound

振动仍保留一点余音。

想象比激情转得快，先前的感受在新的景象出现时还未退尽。

~~~lean
∀ r s : Nat, 0 < r → r < s → ∃ H F : Bool → Nat, (∀ i, 0 < H i ∧ 0 < F i) ∧ (∀ i, H i + F i = r+s) ∧ H true > F true ∧ F false > H false
~~~

**回译**　给两个正数 r < s，可以让两次的喜意与悲意都为正，合量同为 r+s。一次喜意较强，另一次悲意较强。

**范围**　H 与 F 分记喜意和悲意。构造只示意成分可以重叠，时间、余音和摇摆仍须回看弦声的比喻。

## 占有的稳定、约定和允诺

### rowers

[《人性论》III.ii.2，T 3.2.2.10，SBN 490](<https://davidhume.org/texts/t/full>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L159) · [Lean 第 33 行](../arguments/Hume.lean#L33)

> Two men, who pull the oars of a boat

两人各自操桨划同一条船。

双方能表示共同利益，彼此知道，然后依对另一方行动的预期行事。此例用来说明约定可以先于允诺。

~~~lean
∀ I S E P : Bool → Prop, (∀ p : Bool, I p → S (!p) → E p) → (∀ p, I p → E p → P p) → (∀ p, I p) → (∀ p, S p) → ∀ p, E p ∧ P p
~~~

**回译**　设各人在感到共同利益又得知对方也表示了这个意思时，便预期对方会划，在有这份利益意识和预期时便动桨。两人都感到有共同利益，也都向对方表明了这点且为对方所知，那么两人都预期对方会划，自己也划。

**范围**　p 表示划桨者，!p 是同船的另一位。S 包含对方已领会这次表示。两步条件句重构本段从共同利益的意识到行动的过程。下文还用多次经验来说明约定怎样渐渐有了力量。

**编者另设的条件检验**　去掉双方都已表明共同利益并为对方所知这一项。

~~~lean
∀ I S E P : Bool → Prop, (∀ p : Bool, I p → S (!p) → E p) → (∀ p, I p → E p → P p) → (∀ p, I p) → ∀ p, E p ∧ P p
~~~

[反例与反证](../arguments/Hume.lean#L302)　让两人都感觉到共同利益，却尚未相互表示，预期与行动也都未发生。余下的条件容许这种赋值。

## 正义规则的共同效用

### water

[《道德原则研究》M 3.4–6，SBN 184–185](<https://davidhume.org/texts/m/full>) · [正文第 169 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L169) · [Lean 第 181 行](../arguments/Hume.lean#L181)

> a property in water, none in land

水有产权，土地却没有。

水与地的用途及供应同人们所需的关系可以改变，各地未必对同样东西划定产权。

~~~lean
∃ N S : Bool → Bool → Nat, (∀ i, N i true = N i false) ∧ (∀ i g, S i g < N i g ↔ i = g) ∧ ¬ (∃ P : Bool → Prop, ∀ i g, P g ↔ S i g < N i g)
~~~

**回译**　两地都让两种物品的需要量一样，短缺的却恰为不同物品。只据物品类别无法判定各处是否短缺。

**范围**　只做短缺条件的比较。未规定稀缺便一定私有，也没有决定应如何分配。

## 福尔利的故事与风俗的差异

### rivers

[《道德原则研究》所附《对话》M D.26，SBN 333](<https://davidhume.org/texts/m/full>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L179) · [Lean 第 194 行](../arguments/Hume.lean#L194)

> the same principle of gravity

同一重力原则。

答帕拉米德斯时，叙述者以莱茵河与罗讷河的流向说明共同原则的作用。重力相同，各处地势却规定了不同的下行方向。

~~~lean
∃ h : Bool → Bool → Nat, (∀ b, ∃ s, h b s < h b (!s)) ∧ ¬ (∃ s, ∀ b, h b s < h b (!s))
~~~

**回译**　两处都可找到较低的一侧，却没有一个方向在两处都较低。

**范围**　比喻只说明差异可与共同根据相容。没有借水流替作者证明所有文明共享某套具体德目。

## 政府的起源和政治忠诚

### vessel

[《论原始契约》OC 24，Miller 475](<https://davidhume.org/texts/empl2/full>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L191) · [Lean 第 45 行](../arguments/Hume.lean#L45)

> by remaining in a vessel, freely consents

只因留在船上就算自由地表示了同意。

穷苦的农夫或工匠难以迁离。休谟以睡梦中被抬上船、离船就要葬身海中的旅客作比，质疑由继续居住推到自由同意。

~~~lean
∀ {P : Type} (S E C : P → Prop), (∀ x, C x → E x) → ∀ p, S p → ¬ E p → ¬ C p ∧ ¬ (∀ x, S x → C x)
~~~

**回译**　若要从留下本身构成自由同意，得有安全离开的选择。有人留船却无此选择，则他未以留下这一点表示自由同意，普遍推论也被反驳。

**范围**　安全退出作为必要条件是从譬喻抽出的解释。第 23 段还说，默许须以当事人相信自己可以选择为条件。没有排除另行明示同意，也不能从这里推出一切政治义务都不存在。

## 《理想共和国的构想》里的分地议事

### petition

[《理想共和国的构想》IPC 11–16，Mil 517](<https://davidhume.org/texts/empl2/full>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L199) · [Lean 第 207 行](../arguments/Hume.lean#L207)

> if five counties concur in the same order

若五郡同发一项指令。

元老院即使拒绝，十位元老坚持抗议，或五郡发出同一提案指令，都能使议案下送。五郡还能指定交郡行政官还是郡代表。

~~~lean
refer 10 0 ∧ refer 0 5 ∧ ¬ refer 9 4 ∧ (∀ a b c d, a ≤ c → b ≤ d → refer a b → refer c d)
~~~

**回译**　十与零、零与五分别达到送审条件，九与四凑在一起未达到。两个数都不减少时，达到过的条件仍然达到。

**范围**　只统计按各自手续就同一法案行事的两组人。未把达到送审条件译作法律通过，另有五名本郡代表要求全体审议的程序。

### counties

[同篇 IPC 7–11，Mil 516–517](<https://davidhume.org/texts/empl2/full>) · [正文第 201 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L201) · [Lean 第 223 行](../arguments/Hume.lean#L223)

> the greater number of counties deciding the question

由多数郡决定议题。

百郡各百代表。加设郡内每人一票、过半决定，构造不平票且两种合计有别的一次表决。

~~~lean
(∀ i, i < 100 → (50 < votes i ↔ i < 51)) ∧ tally (fun i => if 50 < votes i then 1 else 0) 100 = 51 ∧ tally votes 100 = 2601 ∧ 2601 < 100*100 - (2601 : Nat) ∧ (∀ a b : Nat, 50 < a → 50 < b → 2601 ≤ a*b)
~~~

**回译**　从零编号，前五十一郡各五十一票同意，其余都不同意。逐郡加得五十一郡同意，逐人加仅二千六百零一票，反对更多。两项都过五十时其乘积不小于这个数。

**范围**　只检验交全体代表的一次投票。各郡采用这种计票法是补设，选民、代表和郡并非同一单位。

## 货币流入、利息和贸易

### brokers

[《论贸易的猜忌》JT 6，Mil 330–331](<https://davidhume.org/texts/empl2/full>) · [正文第 209 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L209) · [Lean 第 235 行](../arguments/Hume.lean#L235)

> the brokers, and factors, and carriers of others

他人的经纪、代理和承运者。

一地的中介份额可能缩小，交易总量的扩张却可使它起初仍获益。

~~~lean
∀ n : Nat, 0 < n → 2*n < 3*n ∧ (3*n)*(4*n) < (2*n)*(8*n) ∧ (∃ k : Nat, 0 < k ∧ k < 2*n ∧ k < 3*n)
~~~

**回译**　总件数从四份增至八份，经手件数从二份增至三份，件数增加而占比下降。另可有后来连原先两份都达不到的正数。

**范围**　模型用交易件数。由件数到净收益还需给每笔报酬与成本，第三期只是容许，未当作荷兰史实。

## 细腻的趣味、批评的标准和偏见

### innocentPreferences

[《论趣味的标准》ST 28–30，Miller 243–244](<https://davidhume.org/texts/empl1/full>) · [正文第 217 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L217) · [Lean 第 55 行](../arguments/Hume.lean#L55)

> Such preferences are innocent and unavoidable

这类偏好无可责备，也难免出现。

先须排除偏见、练习不足等缺陷。休谟又容许人因年龄、性情而在几位都值得肯定的作者之间各有所好。

~~~lean
∃ V : Bool → Bool → Nat, (∀ c w, 1 ≤ V c w) ∧ V true true > V true false ∧ V false false > V false true ∧ ¬ ∃ w, ∀ c x, V c x ≤ V c w
~~~

**回译**　有两位评者和两部作品。每人都给每部至少一分，各人各自严格偏爱不同的一部，于是没有一部在所有评者那里都排在最前。

**范围**　分数线是对共同肯定的简写，未将读者资格定义为打分高，也没从分数推出偏好的正当性。是否仅由性情造成分歧，仍须检查评判经过。

## 奇迹的证言、众神的来历与自然秩序

### influence

[《人类理解研究》E 11.28，SBN 147](<https://davidhume.org/texts/e/full>) · [正文第 239 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L239) · [Lean 第 244 行](../arguments/Hume.lean#L244)

> ought to have no influence

按理不该有影响。

叙述者回应那位曾扮演伊壁鸠鲁的朋友，质疑从推论无根据到它不会影响生活的跨越。

~~~lean
∃ L B A : Bool → Prop, (∀ i, ¬ L i) ∧ (∀ i, B i ↔ A i) ∧ A true ∧ ¬ A false ∧ ¬ (∀ i, ¬ L i → ¬ A i)
~~~

**回译**　即使推论在两处都不获许可，也可让采信与据此行动同行。一处行动，一处没有。无根据推不出无人据以行动。

**范围**　这里把假说在推论上缺少根据和人们实际上受它影响分开记录。式中采信和行动相伴，未进一步写出心理起因。

## 关于灵魂不朽和生命长短的遗文

### clay

[《论灵魂不朽》IS 5，Mil 591–592](<https://davidhume.org/texts/is>) · [正文第 269 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L269) · [Lean 第 279 行](../arguments/Hume.lean#L279)

> a kind of paste or clay

仿佛一种糊料或黏土。

暂且承认有承载思想的精神实体，再问它的存续是否已保证原有意识系统的存续。

~~~lean
∃ S : Bool → Nat, ∃ H : Bool → Nat → Prop, S true = S false ∧ (∀ i, ∃ n, H i n) ∧ (∀ n, H true n → ¬ H false n) ∧ ¬ (∃ f : Nat → Nat → Prop, ∀ i n, H i n ↔ f (S i) n)
~~~

**回译**　同一底材可分配给两次各有记录、又无任何共同记录的生命。仅据底材无法恢复两份生命的记录。

**范围**　逻辑上允许不同形态。没有预先承认灵魂确实由一种材料构成，也没有把意识同一的充分必要条件化约为记得一事。

### dissolution

[《论灵魂不朽》IS 30–33，Mil 596](<https://davidhume.org/texts/is>) · [正文第 273 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Hume.md?plain=1#L273) · [Lean 第 254 行](../arguments/Hume.lean#L254)

> by all rules of analogy

依照一切类比的规则。

由身体变化与精神变化的伴随，休谟类推身体完全解体时的情形。另给两个在解体前完全相符的例子，标出类推须延伸到的边界。

~~~lean
∃ f g : Nat → Nat, (∀ n, 0 < n → f n = 2*n ∧ g n = 2*n) ∧ f 0 = 0 ∧ g 0 > 0 ∧ ¬ (∀ h : Nat → Nat, (∀ n, 0 < n → h n = 2*n) → h 0 = 0)
~~~

**回译**　让身体的正值都配两倍的心理量。在未观察的零点，一种延伸取零，另一种为正。正值上的规律未决定该点。

**范围**　正值和两倍的比例都是试算所加。零点留空说明最后一步有赖于把已观察到的规律延及解体时刻。休谟认为已有的类比根据很强。
