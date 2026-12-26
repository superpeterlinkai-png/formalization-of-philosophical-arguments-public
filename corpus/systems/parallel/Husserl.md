# 胡塞尔　逐项对读与反例

[回到本章](../Husserl.md) · [总目](../README.md) · [定义与证明](../arguments/Husserl.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 最后数到的那个苹果

### carry

[《算术哲学》1891，第十三章，309 页](<https://freidok.uni-freiburg.de/files/6159/n_8AJ6nXQxUIp6c0/Husserl_Philosophie_der_Arithmetik_1891.pdf#page=325>) · [正文第 15 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L15) · [Lean 第 18 行](../arguments/Husserl.lean#L18)

> strengen Parallelismus

严格的平行关系。

胡塞尔把计算中依规则从记号取得记号的做法，同数和数的关系一一对勘。论证的意图是说明机械计算何以能有逻辑的可靠性。

~~~lean
∀ l : List Nat, digits l → digits (addOne l) ∧ numeral (addOne l) = numeral l + 1
~~~

**回译**　对由合法十进数字组成的任意有限串，以低位在先写下。按逢九置零向高位进一的规则变换，所得仍是一串合法数字，所表示的数恰好增加一。

**范围**　小端次序、空串表示零及递归算法都是示例。通过进位证明检验一种记号操作，既没有给出数概念的心理起源，也没有检验全部算术。

## 计算装置的因果规律与逻辑根据

### norm

[《逻辑研究》第一卷，第二版，§14，42 页](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=64>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L23) · [Lean 第 39 行](../arguments/Husserl.lean#L39)

> die Leugnung einer Forderung nicht den Wert eines Verbotes hat

否定一项要求并不具有禁止的效力。

胡塞尔先以好战士的标准说明应当，继而区分否认要求和作出禁止。本例另取一种可有可无的性质。

~~~lean
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∃ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

**回译**　好例中有符合也有不符合某性质的，照好例必须全都具备来读，该性质既不必具备也不被禁止。若把范围缩到现实中的好例，可以把现实范围取空，使两项全称式一同成立。

**范围**　前两个见证在评价所许的例子中取。没有声称现实中已有好战士，更没有把勇敢说成可有可无。末项揭示用现实外延翻译规范的代价。

**试改**　把存在一种缩小范围的办法改成不管怎样限定现实范围，两条相反的规范全都成立。

~~~lean
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∀ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

[反例与反证](../arguments/Husserl.lean#L504)　若现实范围取为全体，两个好例恰好一有一无。此时第一个全称要求就不成立。

### species

[《逻辑研究》第一卷第二版，§36，第 117–119 页](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=139>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L29) · [Lean 第 154 行](../arguments/Husserl.lean#L154)

> derselbe Urteilsinhalt

同一个判断内容。

胡塞尔允许不同物种能认识的真理范围各异。若判断内容同一，「真」「假」仍照通常的意义说，他认为让它对人真、对另一物种假就违背了这些词的意义。

~~~lean
∀ {S C : Type} (J : S → C → Prop) (u v : S) (p : C), J u p → ¬J v p → ¬(∃ T : C → Prop, ∀ s q, J s q ↔ T q) ∧ ¬(J v p ∧ ¬J v p) ∧ u ≠ v
~~~

**回译**　同一项有一方承认而另一方不承认，就没有一张去掉判断者的承认记录能原样代表各方。第二方自己并未既承认又不承认。两方不同。

**范围**　不承认不自动表示已断定其假。模型排除无损删去指标，只凭分歧并未驳倒一切把评价位置写明的真理论。

## 表达、种属、部分与意向的充实

### letterI

[第一研究 §26，1913 年第二版，第 82–83 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=93>) · [正文第 35 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L35) · [Lean 第 164 行](../arguments/Husserl.lean#L164)

> Das Wort ich

「我」这个词。

纸上的「我」仍让读者懂得写者以此自称。认出这次自称所指，另须知道纸上的话是谁写下的。

~~~lean
∀ {E W X : Type} (sign : E → W) (who : E → X) (i j : E), sign i = sign j → who i ≠ who j → ¬(∃ r : W → X, ∀ e, r (sign e) = who e) ∧ (∃ f : W → E → X, ∀ e, f (sign e) e = who e)
~~~

**回译**　若两个场合字样相同、说者不同，就没有只按字样识别每个场合说者的函数。把场合也作为输入，便有一个函数能逐次给出说者。

**范围**　只测所指，没有将意义化约为说者的名字或「正在自称的说者」这段描述。后一种恢复直接借用说者资料，不是辨认笔迹的算法。

## 园中一只乌鸫

### cover

[第六研究 §§38–39，1921 年版第 121–124 页](<https://freidok.uni-freiburg.de/files/6158/qKt37Hjm98ZK_G98/Husserl_Logische_Untersuchungen_22_1921.pdf#page=135>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L51) · [Lean 第 196 行](../arguments/Husserl.lean#L196)

> die volle Übereinstimmung

完全的符合。

若起初只断定正面白，背面的颜色便在这项断定的范围之外。两张背面颜色不同的表都可以满足原来意指的全部内容。

~~~lean
∀ {I D : Type} (p : I → Option D) (x : I → D), confirms p x → ∀ i y, p i = none → y ≠ x i → ∀ [DecidableEq I], confirms p (amend x i y) ∧ x ≠ amend x i y ∧ (∀ a b : I → D, confirms (fun j => some (a j)) b → ∀ j, a j = b j)
~~~

**回译**　一个未提出要求的位置若可换值，改变那里仍满足全部原要求，所给的两份内容却不同。若每一位置都有指定值且全都满足，就有逐点相同的保证。

**范围**　将侧面当成独立栏位是简化。两栏表对齐没有包含亲自经历充实综合的条件，也不能把书中几个真理概念尽归于表格符合。

## 本质直观和「一切原则之原则」

### genus

[《观念》第一卷 §13，1913 年，第 26–27 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=40>) · [正文第 61 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L61) · [Lean 第 223 行](../arguments/Husserl.lean#L223)

> Dreieck

三角形。

从红到感性性质，从三角形到空间形状。再用同一空形式谈两者时，走过的路径改变了。

~~~lean
hue .red ∧ form .triangle ∧ ¬(∃ p : Kind → Prop, p .red ∧ p .triangle ∧ ((∀ x, p x → hue x) ∨ (∀ x, p x → form x))) ∧ (∃ q : Kind → Prop, ∀ x, q x)
~~~

**回译**　红落在颜色项，三角形落在形状项。只收颜色或只收形状的条件无法兼收二者。形式上全收的条件却写得出来。

**范围**　只列两种颜色和两种形状。颜色是感性性质中所取的一小类。全收的条件不能自行取得实质上的最高属地位。

## 悬搁世界的总设定与描述所见

### pole

[《观念》第一卷 §§130–132，第 269–273 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=285>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L73) · [Lean 第 266 行](../arguments/Husserl.lean#L266)

> das pure X

纯粹的 X。

区分被规定的同一个某物、给它的规定、规定被给予的方式。

~~~lean
∀ i : Nat, (side i true 0).1 = (side i false 1).1 ∧ (side i true 0).2.1 ≠ (side i false 1).2.1 ∧ (side i true 0).2.1 = (side i true 1).2.1 ∧ (side i true 0).2.2 ≠ (side i true 1).2.2 ∧ (side i true 0).1 ≠ (side (i+1) true 0).1
~~~

**回译**　例中可留同一对象记号改其规定，留同一规定改其给予方式，也可以同规定同方式配不同对象记号。

**范围**　三栏的可区别性由记法展示。第一栏只记在综合中被当成同一的那一极，不能把模型给的下标当作经验如何统一起来的说明。

## 一位挥手的女士和一张版画

### doll

[第五研究 §27，第二版第 442–444 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=454>) · [正文第 79 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L79) · [Lean 第 182 行](../arguments/Husserl.lean#L182)

> Wir sehen eine Dame

我们看见一位女士。

蜡像馆楼梯上的人形仍能显成女士。识破时把她当现场真人的信念已经变了。

~~~lean
stairs.lady = exposed.lady ∧ stairs.posited ≠ exposed.posited ∧ exposed.model = true ∧ exposed.depicts = false ∧ ¬(∃ f : Bool → Bool, ∀ x, (x = stairs ∨ x = exposed) → f x.lady = x.posited)
~~~

**回译**　两次可保留女士形象，对她在此的确信却不同。后一次认出人偶且不按某人的肖像使用。只凭女士形象在不在，无法重建两次的确信。

**范围**　形象的维持和肖像用途的缺席来自原例的描述。个案并未禁止同一玩偶在别的场合作为画像。

### engraving

[《观念》第一卷 §§111–112，第 226–227 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=240>) · [正文第 83 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L83) · [Lean 第 248 行](../arguments/Husserl.lean#L248)

> Ritter, Tod und Teufel

《骑士、死神与魔鬼》。

版画中的形象作为仿佛如此的形象呈现。另论对想象活动还能再作想象。

~~~lean
∀ {X : Type} (a : X) (k : Nat), (∀ p : Bool, suspend (some p) = some none ∧ (suspend (some p)).bind suspend = none) ∧ depth (nest a k) = k ∧ nest a (k+1) ≠ nest a k
~~~

**回译**　给定一次肯定或否定立场，可中性化，所得状态无立场再供同一操作。对同一材料逐层想象，第 k 层深度为 k，再加一层结构有变。

**范围**　外层没有结果是操作不再适用，内层没有立场仍是操作成功。以肯定或否定作输入是模型的约定，原文容许中性态度从一开始就有。内层空值略去了仿佛存在的显现方式。

## 同一个音的持续

### elapsed

[《巴黎讲演》，1929 年 2 月 23 日，论意向类型和旋律](<https://www.tha.de/~harsch/germanica/Chronologie/20Jh/Husserl/hus_par1.html>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L91) · [Lean 第 54 行](../arguments/Husserl.lean#L54)

> nicht mehr höre, aber noch im Bewußtseinsfeld habe

我已不再听到，却还留在意识场中。

正响的音刚刚过去时仍以滞留的方式被保持。日后回想这段旋律，又可重走其中的先后。编号只保留二者都涉及的时间次序。

~~~lean
∀ i w : Nat, 0 < w → ¬ still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

**回译**　取一段任意正长度的保留区间。刚出现的一项尚不算过去，下一刻留在区间，期后离开。可以另有一种回忆只对过去发生，下一刻没有回忆这一项，待区间过了却能再想起。

**范围**　定宽和整数计时用来举例。回忆的发生时间也特意挑选，未说二者永不并存，更没模拟一个过去相位的不断变样或内在时间流。

**试改**　把刚在当下出现也当成已过去而仍被留住。

~~~lean
∀ i w : Nat, 0 < w → still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

[反例与反证](../arguments/Husserl.lean#L498)　先取出现时刻为零，宽度为一。无论保留多长，严格先于当下的要求已经在零这个端点失败。

### stream

[《内时间意识现象学讲座》§39，1928 年刊本，第 434–436 页](<https://freidok.uni-freiburg.de/files/5974/2bmlJKvwRR9TH1Rz/Husserl_Vorlesungen_zur_Phaenomenologie_des_inneren_Zeitbewusstseins.pdf#page=74>) · [正文第 93 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L93) · [Lean 第 279 行](../arguments/Husserl.lean#L279)

> Längsintentionalität

纵向意向性。

同一段声音留在刚过去的方式中，关于它的先前意识也正以变化了的方式保持。

~~~lean
∀ {A : Type} (z : A) (i j : Nat), recede (recede (z,0) i) j = recede (z,0) (i+j) ∧ (recede (z,0) (i+1)).1 = (recede (z,0) i).1 ∧ recede (z,0) (i+1) ≠ recede (z,0) i
~~~

**回译**　已后退 i 步再后退 j 步，同合计的步数相合。多一步保留所指音相，带着退移方式一起看已不同。

**范围**　对象相位和对它的保持方式各记一栏。自然数步长只比先后，未把意识流的自身显现解释为另一个客观时钟。

## 红球、橱窗与否定的发生

### correction

[《经验与判断》§21a，布拉格 1939，94–98 页](<https://freidok.uni-freiburg.de/files/6004/59ZpAmmbsKAW4E-e/Husserl_Erfahrung_und_Urteil.pdf#page=118>) · [正文第 101 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L101) · [Lean 第 109 行](../arguments/Husserl.lean#L109)

> eine gleichmäßig rote Kugel

一个通体均匀红色的球。

原先的预期部分落空，正在看的东西仍能在变样中保持统一。原例还有凹陷，此处只试验一个局部颜色的改判。

~~~lean
∀ {I A : Type} [DecidableEq I] (s : I → A) (i k : I) (a : A), a ≠ s i → k ≠ i → (∀ j, amend s i a j ≠ s j ↔ j = i) ∧ amend s i a k = s k ∧ amend (amend s i a) i (s i) = s
~~~

**回译**　改换一个位置原有的预期，且新旧不同。只在该处预期被改写，另一个位置仍旧。若另存旧值，还可把原表恢复出来。

**范围**　模型固定了是同一对象，也假设各栏可分别更换。撤回旧颜色可能改变对材质、光线或整个对象的判断，规则没有规定真实经验能倒转。

### doubt

[《经验与判断》§21b–c，1939 年，第 99–108 页](<https://freidok.uni-freiburg.de/files/6004/59ZpAmmbsKAW4E-e/Husserl_Erfahrung_und_Urteil.pdf#page=123>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L105) · [Lean 第 295 行](../arguments/Husserl.lean#L295)

> Schwebezustand des Zweifels

疑惑悬而未决的状态。

未看的背面可以有不同颜色。橱窗里站着的是人或衣模，却可能是两种看法都各有理由。

~~~lean
∀ {D : Type} (p : D → Prop) (a b : D), p a → p b → a ≠ b → ∃ f g : Field D, f.possible = p ∧ g.possible = p ∧ (¬∃ i, f.urged i) ∧ ¬contends f ∧ contends g
~~~

**回译**　只要候选中至少有两个不同者，就能造出候选全同的两个状态。一处没有单项突出主张自己，两项也不争持。另一处有两项相争。

**范围**　另记每一候选是否得到眼前情形的积极支持。两项同获支持便算相争，是模型的简化。候选同一只作比较，没有说背面颜色与人偶是同一组选项。理由所具的分量与变化未量化。

## 从细看铜碗到作出判断

### beyond

[《经验与判断》论自由变更，第 410–412 页](<https://freidok.uni-freiburg.de/files/6004/59ZpAmmbsKAW4E-e/Husserl_Erfahrung_und_Urteil.pdf#page=435>) · [正文第 127 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L127) · [Lean 第 400 行](../arguments/Husserl.lean#L400)

> eine Invariante

一项不变者。

观察过的有限个例都带有一项特征，后来的变式仍可改变这一项。胡塞尔以自由变样中的恒常结构说明本质的把握。

~~~lean
∀ n : Nat, ∃ f g : Nat → Bool, (∀ j, j < n → f j = true ∧ g j = true) ∧ (∀ j, f j = true) ∧ g n = false
~~~

**回译**　给定任意有限长度，有两份列举在这以前处处都肯定。一份始终肯定，另一份到下一个位置就否定。

**范围**　任意续接的数列只反驳从有限共同项直接外推。某个变化是否还属同一类型、怎样直观到必然相联，仍是本质研究要说明的。

## 判断的形式、相容和确证

### definite

[《形式逻辑与先验逻辑》§31，1929 年，第 83–85 页](<https://freidok.uni-freiburg.de/files/6005/6eR9R6csuD39sjOF/Husserl_Formale_und_transzendentale_Logik.pdf#page=95>) · [正文第 135 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L135) · [Lean 第 385 行](../arguments/Husserl.lean#L385)

> definites Axiomensystem

定准的公理系统。

胡塞尔设想可由给定概念依纯逻辑语法构成的每一命题都能从公理推出或判作矛盾。模型把所有关于解释的谓词都纳入比较，考察容许的解释能否逐一同判。

~~~lean
∀ {M : Type} (p : M → Prop) (a : M), p a → (∀ f : M → Prop, f a ∨ ¬f a) → (resolves p ↔ ∀ b, p b → b = a)
~~~

**回译**　已给一个容许的解释，在它上对任一谓词取排中。若每个谓词都在全部容许解释间一致肯定或一致否认，其他容许解释就只能等于它，反过来也成立。

**范围**　正向要使用「恰好等于这一个解释」作句子。限定在给定语言后未必有此句。模型间同判、对象相同、可推出以及有判定算法必须分开。

## 先验自我、习性与他人的经验

### horizon

[《笛卡尔式沉思》第一沉思 §§6、9，法译本 PDF 23、29–30](<https://www.renaudiephilosophy.com/wp-content/uploads/2017/12/Me%CC%81ditations-carte%CC%81siennes.pdf#page=30>) · [正文第 147 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L147) · [Lean 第 372 行](../arguments/Husserl.lean#L372)

> un horizon ouvert

一个开放的视域。

反思中「我在」的不可怀疑性有其范围。经记忆才接近的往事还要逐一查验。

~~~lean
∃ c p : Bool → Prop, (∀ i, c i) ∧ (∃ i, p i) ∧ (∃ j, ¬p j) ∧ ¬(∀ q : Bool → Prop, (∃ i, c i ∧ q i) → ∀ i, q i)
~~~

**回译**　有两种描述可同保一项核心判断，却在一件过去的事上分开。不能把同这一核心相容的每一项内容都推作两份描述共有。

**范围**　以可相容的两份描述查范围。未证明我在的不可怀疑性，也未用所有描述都承认来定义明见。

### stance

[《巴黎讲演》，1929 年 2 月 25 日，论自我的习性](<https://www.tha.de/~harsch/germanica/Chronologie/20Jh/Husserl/hus_par2.html>) · [正文第 149 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L149) · [Lean 第 72 行](../arguments/Husserl.lean#L72)

> so vergeht dieser flüchtige Akt

这短暂的一次活动就过去了。

判断行为结束，作过决定的我仍以所持信念为自己的规定。随后又问自我的人格怎样在习性的变化中保持统一。

~~~lean
∀ b p : Bool, ∀ n : Nat, holding b (some p :: List.replicate n none) = p ∧ holding b (some p :: (List.replicate n none ++ [some (!p)])) ≠ p
~~~

**回译**　一次表态后，不管经历多少个未再表态的位置，按此记法所持仍为那次判断。接上一次相反的判断，原判断便不再是最后所持。

**范围**　只跟踪同一问题，以最近一次表态更新。未表态不等于真实的遗忘、犹豫或取消。证明保留一种持续性，没有证明个人同一性。

### other

[《笛卡尔式沉思》第五沉思 §§50–52，佩弗、列维纳斯法译本，PDF 102–107](<https://www.renaudiephilosophy.com/wp-content/uploads/2017/12/Me%CC%81ditations-carte%CC%81siennes.pdf#page=102>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L157) · [Lean 第 94 行](../arguments/Husserl.lean#L94)

> la sphère « originale » d’autrui

他人自己的原初领域。

眼前之物的背面可以成为正面。他人的亲历在我的经验里获得间接的共同呈现，却不能靠换位成为我自己的原初体验。

~~~lean
∀ {S X : Type} (M : S → S → Prop) (D C : S → X → Prop) (s : S) (b a : X), C s b → C s a → canPresent M D s b → (∀ t, M s t → ¬ D t a) → b ≠ a ∧ ¬ (∀ x, C s x → canPresent M D s x) ∧ ¬ (∀ x, C s x → ¬ canPresent M D s x)
~~~

**回译**　两项都随当前经验一同被意指。一项可以由本人换位亲见，另一项在任何这样的换位中都不能。两者有别，因而对全部共同意指的内容一律肯定或一律排除可亲见性，都不成立。

**范围**　亲见者固定为我。两种可能性差别作为前提借入，证明只检验一概类推的范围。配对怎样被唤起、他人举止怎样使经验不断得到验证还要另释。

## 触觉的双重定位与身体的定向中心

### touching

[《观念》第二卷，Hua IV，§§36–37，第 146–148 页](<https://link.springer.com/book/9789024702183>) · [正文第 165 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L165) · [Lean 第 326 行](../arguments/Husserl.lean#L326)

> Bei der Berührung von Hand mit Hand

一只手触到另一只手时。

手指摸玻璃时，触感可以定位在手指上。两手相触，则可在两边定位。每一处感觉又可按所摸之物或按自身身体来把握。

~~~lean
(∀ p, sites .left .glass p ↔ p = .left) ∧ (∀ p, sites .left .right p ↔ p = .left ∨ p = .right) ∧ (∀ p, sites .left .right p ↔ sites .right .left p)
~~~

**回译**　假定只有两手是此人的感觉部位。左手触玻璃，部位只有左手。两手相触，两处皆在内。交换触与被触的位置不改变这份名单。

**范围**　只查感觉定位的位置集，限于直接接触且触觉俱全。还没有从名单演绎同一压力怎样指向桌面又显在手掌中。

### orientation

[《观念》第二卷，Hua IV，§41a，第 158–159 页，参 §52 第 205 页](<https://link.springer.com/book/9789024702183>) · [正文第 167 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L167) · [Lean 第 335 行](../arguments/Husserl.lean#L335)

> Der Leib als Orientierungszentrum

身体作为定向的中心。

手边的桌子与我一起移动，相对位置可以不变。只移动我自己，桌子相对于身体这个定向中心的位置就变了。

~~~lean
∀ c d x k : Int, fromHere c c = 0 ∧ fromHere (c+k) (x+k) = fromHere c x ∧ (fromHere c x = fromHere d x ↔ c = d) ∧ (fromHere (c+k) x = fromHere c x ↔ k = 0)
~~~

**回译**　自身相对位置为零。中心与对象同移保持相对位置。对同一固定点，同轴读数相同恰须中心相同，单移中心保持读数恰须位移为零。

**范围**　先借同一空间轴与同一朝向，只试一个方向。相对坐标不能解释我如何有一个可自由活动、有定位感觉的身体，也没有从不同此处推出不同世界。

### colour

[《观念》第二卷，Hua IV，§18，第 62–67 页](<https://link.springer.com/book/9789024702183>) · [正文第 169 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L169) · [Lean 第 312 行](../arguments/Husserl.lean#L312)

> mit der kranken Hand

用有病的那只手。

服用山道年后整个视野变色。另以双手反复触摸同一物为例，考察不同感官所得怎样帮助确认变化出在感知条件上。

~~~lean
∀ t : Bool, appears (!t) false = appears t true ∧ appears (!t) false ≠ appears t false ∧ ¬(∀ x y a b, appears x a = appears y b → x = y)
~~~

**回译**　在这套简化对应中，换物的状态和换一个感官条件会给出同样的显现。保持另一感官条件不动，两种物态又可有别。跨条件的相同读数不足以认定物态相同。

**范围**　两种变动以翻转来代表，是自拟的歧义例。确定何者正常还要借多次协调经验，未给出有关视力或药物效果的经验规律。

## 让我开窗的理由

### response

[《观念》第二卷，Hua IV，§51，第 192–193 页](<https://link.springer.com/book/9789024702183>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L175) · [Lean 第 349 行](../arguments/Husserl.lean#L349)

> Zustimmung

赞同。

听者可以赞同、拒绝、反过来提出建议。对方听见这种回转又可作出反应。

~~~lean
answered (some .refuses) = true ∧ answered (some .counters) = true ∧ ¬(∀ a, answered a = true → a = some .accepts) ∧ ¬(∀ a, a ≠ some .accepts → answered a = false)
~~~

**回译**　拒绝和另提一案都算回应。有回应不足以推出赞同，未表赞同也未必没有回应。

**范围**　只给能相互领会的答复分类。偶然做了同一个动作或发出对方未能听懂的声音，都还没有记为这样的回应。

### piano

[《观念》第二卷，Hua IV，§58 末至 §59，第 253–254 页](<https://link.springer.com/book/9789024702183>) · [正文第 177 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L177) · [Lean 第 362 行](../arguments/Husserl.lean#L362)

> Ich kann Klavier spielen

我会弹钢琴。

胡塞尔谈练琴、久病和能力的改变。此刻没有琴声，既可能尚不会弹，也可能会弹而无意弹或没有合宜的条件。

~~~lean
performs true false true = performs false true true ∧ performs true true false = false ∧ performs true true true = true ∧ ¬(∀ u v a b c d, performs u a b = performs v c d → u = v)
~~~

**回译**　按具备技巧、有意愿、当时条件允许三项合取，能而不愿同愿而不会均没有演奏。前两项都有仍可受阻。三项都给时才按例约演奏。仅由表现相同不能推出技巧相同。

**范围**　这个小模型加上意愿和机会来隔离反推。将三者合取作为充分条件只在模型中适用，不等于对实践能力下了完整定义。

## 丈量、精确性与几何学的传承

### tolerance

[《欧洲科学的危机》§9a，Hua VI，第 22–26 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=48>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L187) · [Lean 第 410 行](../arguments/Husserl.lean#L410)

> nie zu erreichende Pole

永远达不到的极点。

工匠把直的做得更直，把平的做得更平。精度可依次提高，与某件实际器物已经达到理想形状各有不同条件。

~~~lean
(∀ k : Nat, 0 < k → ∃ i : Nat, ∀ j : Nat, i ≤ j → k < j+1) ∧ ¬(∃ i : Nat, ∀ k : Nat, 0 < k → k < i+1)
~~~

**回译**　令第 j 步误差为1/(j＋1)。对任何正整数 k，此误差终会小于 k 的倒数且此后保持。但没有一个固定步骤能一次低于所有正的这种界。

**范围**　证明用正分母反比比较。数列是便于查量词而取的数学例子，原文没有预报工匠实际能制出这种精度。

### qualities

[《危机》§9c，Hua VI，第 32–35 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=59>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L189) · [Lean 第 423 行](../arguments/Husserl.lean#L423)

> nicht a priori einzusehen

并非先天即可洞见。

形态与感性充实的变化各有规律。要以时空量间接规定颜色、冷热等感性性质，还需两者之间具体的依存关系。

~~~lean
(∀ b n, track b (n+1) = advance (track b n)) ∧ (∀ n, (track true n).1 = (track false n).1 ∧ (track true n).2 ≠ (track false n).2) ∧ ¬(∃ f : (Nat → Bool) → Bool, ∀ u, f (fun n => (track u n).1) = (track u 0).2)
~~~

**回译**　两份记录按同一确定规则延续，每时形态相同、质项有别。给出全部形态记录也找不到一个对两案都能恢复起始质项的函数。

**范围**　形态不动、质项翻转是项目构造。有确定的后继规则只试因果要求的一种弱化。不能据此否定具体的物理测量或心理物理研究。

### recover

[《几何学的起源》附文，D. Carr 英译，收入《Edmund Husserl’s Origin of Geometry》164–165 页](<https://web.english.upenn.edu/~cavitch/pdf-library/Derrida_Husserl_s_Origin_of_Geometry.pdf#page=86>) · [正文第 193 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L193) · [Lean 第 131 行](../arguments/Husserl.lean#L131)

> communication become virtual

交往成为一种随时可以再实现的可能。

文字使交流越过当面交谈和发明者的生命。熟悉的词义还可以被动唤起，重获明见却需要重新实行赋义的活动。

~~~lean
∀ {X : Type} (B I : X → Prop) (R : X → X → X → Prop), (∀ x, B x → I x) → (∀ x y z, I x → I y → R x y z → I z) → (∀ x, Build B R x → I x) ∧ (∃ K A : Bool → Prop, ∃ P Q : Bool → Bool → Bool → Prop, (∀ x, K x) ∧ A true ∧ ¬ A false ∧ Build A P false ∧ ¬ Build A Q false)
~~~

**回译**　若能明见起始项，且每一步从两个已明见的前提按所给联系都能重获明见，任何这样有限构成的结果也可取得。两个记号全留下、起点相同，读者掌握的步骤不同，仍可一人能重作后一项，一人不能。

**范围**　单列每步能重获明见为条件，二元生成树仅试一种传授情形。没有将形式推导的有效性等同于直观明见，也没有要求每个使用者实际重演全部几何史。

### finitude

[《危机》附文三《几何学的起源》，Hua VI，第 375–376 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=400>) · [正文第 195 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L195) · [Lean 第 448 行](../arguments/Husserl.lean#L448)

> Ketten von Jahrhunderten

绵延几个世纪的推演链。

原文追问个体以至共同体有没有能力在一次统一的实行中重做全部推演。

~~~lean
(∀ n, ∃ b, retrace b n) ∧ ¬(∃ b, ∀ n, retrace b n) ∧ (∀ a b, ∃ n, ¬retrace (a+b) n)
~~~

**回译**　每一给定的有限长度都有足够大的有限容量。没有一个固定有限容量足以包揽一切长度。任取两个有限容量相加，仍有超出的长度。

**范围**　把每步费用定为一且能力简单相加，只检查量词顺序。共同体怎样教学、留下记录和分次重获明见，要在这种简化之外说明。

## 生活世界的先天结构和世界地平线

### intervals

[《危机》§36，Hua VI，第 142–143 页，参 §34b 第 128–129 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=167>) · [正文第 201 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L201) · [Lean 第 462 行](../arguments/Husserl.lean#L462)

> Vorwissenschaftlich ist die Welt schon raumzeitliche Welt

在科学研究以前，世界就已经是时空世界。

研究者读量尺，要认得刻线和重合。胡塞尔在 §36 回头考察几何学所预设的时空结构，以及精确性如何经由理想化取得意义。

~~~lean
∀ k : Nat, (∀ i j, graduation k i = graduation k j ↔ i = j) ∧ (∀ i j, graduation k i < graduation k j ↔ i < j) ∧ (graduation k 1 - graduation k 0 = graduation k 2 - graduation k 1 ↔ k = 0)
~~~

**回译**　保留零点，把序号为正的刻线都向右移 k 个单位。重合和严格先后关系完全保留，头两段间距相等当且仅当 k 为零。

**范围**　项目用自然数标出位置，已经借用了精确的长度单位。检验只说明重合与先后的记录没有规定等距，量尺的制备和校准另有条件。

### shifting

[《危机》§§37–38，Hua VI，第 145–148 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=171>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L203) · [Lean 第 480 行](../arguments/Husserl.lean#L480)

> jeweils Einzeldinge gegeben sind

每次都有个别事物被给予。

世界作为地平线始终在先给出，个别事物在其中显现。处处都有个别事物被特别意识到，所注意的事物可随时更替。

~~~lean
∀ w : Nat, (∀ t, ∃ i, ∀ n, t ≤ n → n ≤ t+w → attended w n i) ∧ (∀ i, attended w i i ∧ ∀ n, i < n → ¬attended w n i) ∧ ¬ (∃ i, ∀ n, attended w n i)
~~~

**回译**　第 n 次注意第 n 到第 n＋w 项。任取从 t 到 t＋w 的连续各次，都有一项贯穿其间。每项在与自己同号的那次受到注意，随后退出。没有一项始终受注意。

**范围**　这份序列只列出被特别注意的对象，分别检查局部重叠和全程持续。世界的统一怎样在印证与修正中形成，须考察各次给予的关联。
