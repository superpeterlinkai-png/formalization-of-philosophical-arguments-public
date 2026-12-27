# 笛卡尔　逐项对读与反例

[回到本章](../Descartes.md) · [总目](../README.md) · [定义与证明](../arguments/Descartes.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 《音乐提要》中的感觉、时值与节拍

### sadAir

[1618 年《音乐提要》开篇，Cousin 编法译本，卷 V](<https://fr.wikisource.org/wiki/Abr%C3%A9g%C3%A9_de_la_musique>) · [正文第 9 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L9) · [Lean 第 75 行](../arguments/Descartes.lean#L75)

> on peut composer des airs qui seront tout ensemble tristes et agréables

可以写出既悲伤又悦人的曲调。

笛卡尔先说音乐以使人愉悦、唤起多种激情为目的，随即举出这样的曲调，又说挽歌和悲剧越是动人，越让我们喜欢。

~~~lean
∀ {A : Type} (C S P : A → Prop), (∃ x, C x ∧ S x ∧ P x) ↔ ∃ x : {a // C a ∧ S a}, P x.val
~~~

**回译**　有曲调可以写成，既悲伤又悦人。用限定了范围的说法来表达，便是可写成的悲伤曲调中有悦人的。两种写法指向同一支曲调。

**范围**　Lean 证明这两种量化方式等价。确有这样的创作可能，是笛卡尔在开头直接肯定的。

### grouping

[《音乐提要》论时间，二分、三分以及四段的记持](<https://fr.wikisource.org/wiki/Abr%C3%A9g%C3%A9_de_la_musique>) · [正文第 13 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L13) · [Lean 第 88 行](../arguments/Descartes.lean#L88)

> nous le joignons au troisième

我们把第四段和第三段并在一起。

第四段到来后，原先接在头两段后面的第三段转而同第四段成组，前两段组成的一组仍保留。

~~~lean
∀ {X : Type} (p q r s : X), ([[p,q],[r]] : List (List X)).join ++ [s] = (pairs p q r s).join ∧ ([[p,q],[r]] : List (List X)) ++ [[s]] ≠ pairs p q r s
~~~

**回译**　拆掉分组，先听三段再添一段，与听成两对次序相同。只在分组末尾添一个单段，得不到两对。

**范围**　保留顺序和成对方式。尚未表示听者把两对再合为一体，也没有把记持当作机械复制。

## 重审旧意见期间的生活准则

### lostTraveller

[《方法谈》第三部分，AT VI 24–25](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_(%C3%A9d._Cousin)/Troisi%C3%A8me_partie>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L27) · [Lean 第 5 行](../arguments/Descartes.lean#L5)

> et ne le changer point pour de foibles raisons

不要为了薄弱的理由改变方向。

第二条准则以迷路的旅人为喻。即使起初全凭偶然选了一个方向，也要尽量直走。用在意见上，笛卡尔限于这些意见涉及实践之处。

~~~lean
∀ {D : Type} (d : Nat → D) (g : Nat → Prop), (∀ k, ¬ g k → d (k+1) = d k) → ∀ n, (∀ k, k < n → ¬ g k) → d n = d 0
~~~

**回译**　旅人若在每次缺少充分改向理由时沿原方向走，而前 n 步都缺少这种理由，到第 n 步时便仍朝着起初的方向。

**范围**　方向指决定要往哪一边走。原文的“尽量直走”容许路途有曲折。式中逐步记录这项决定，走到哪里和处境改善的可能性留在比喻中。

## 山谷相随和卡特鲁斯所说的狮子

### valley

[《第五沉思》，1641 年版第 80 页，山谷](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L81) · [Lean 第 106 行](../arguments/Descartes.lean#L106)

> sive existant, sive non existant

无论它们存在与否。

笛卡尔承认山和谷无论存在与否都不可分。谈到至上完备者时，他还把必然存在本身列为一项完善性。

~~~lean
∀ b : Bool, ∃ M V : Nat → Prop, (∀ i, M i ↔ V i) ∧ ((∃ i, M i ∧ V i) ↔ b = true)
~~~

**回译**　有山谷和没有山谷两种情形，都能逐处满足有山就有谷、有谷就有山。

**范围**　处所代表共同出现的范围。双条件强于只从山说到谷的单向读法。此处没有把观念不可分完全还原为地貌共现。

### lion

[卡特鲁斯《第一反驳》末段，Cousin 编法译本](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/Premi%C3%A8res_objections,_faites_par_M._Caterus>) · [正文第 85 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L85) · [Lean 第 115 行](../arguments/Descartes.lean#L115)

> un lion existant

一头存在的狮子。

卡特鲁斯将狮子与存在合成一个概念，指出上帝即便从永恒就认识这个复合概念，也无须因此有任何实际存在的狮子。

~~~lean
∃ L E : Bool → Prop, (∃ x, L x) ∧ (∃ x, E x) ∧ (∀ x, L x ∧ E x → E x) ∧ ¬ (∃ x, L x ∧ E x)
~~~

**回译**　两个标志各有所指，复合后当然能分析出第二个标志，却可以没有兼含二者的对象。

**范围**　取两个可想的项目，存在谓词只选其中一个。量词域若预先限定为现实存在者，这一构造便换了题目。没有论及必然存在。

## 永恒真理与上帝的意愿

### fixedOrder

[《第六答辩》答第六组问题中关于自由及真善的质疑，三角形例](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/R%C3%A9ponses_aux_Sixi%C3%A8mes_objections>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L139) · [Lean 第 97 行](../arguments/Descartes.lean#L97)

> cela est maintenant vrai, et il ne peut pas être autrement

现在它为真，并且不能另有情形。

《第六答辩》用三角形内角和说明上帝所意愿的必然性。这里先固定一项规定检查所有时刻，再让规定本身也随量词变化。

~~~lean
∃ D P : Bool → Nat → Prop, (∀ d t, D d t ↔ P d t) ∧ (∀ t, P true t) ∧ ¬ (∀ d t, P d t)
~~~

**回译**　可令一项真值逐点符合规定，在这一规定下始终成立，仍不在所有规定下成立。

**范围**　双指标仅分开两种量化。符合关系不表达根据的方向，也不把上帝作另一规定变成对人可构想的几何。

## 碰撞后的方向和运动量

### fifthRule

[《哲学原理》II.50，第五条碰撞规则](<https://la.wikisource.org/wiki/Principia_philosophiae>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L155) · [Lean 第 133 行](../arguments/Descartes.lean#L133)

> transferret ipsi tertiam partem sui motus

会把自身运动量的三分之一传给它。

运动者体量二、静者一。按第五条规则，事后同速，再用总运动量求该速度。

~~~lean
∀ k u : Nat, 2 * (3*k) = 2*u + 1*u ↔ u = 2*k
~~~

**回译**　以合适单位取入速三份，若两物末速相同，守住原总量恰好要求它们各走两份。

**范围**　取非负速率。共同末速来自作者另给的碰撞规则，求和本身不产生这个条件。

### sixthRule

[《哲学原理》II.51，第六条碰撞规则](<https://la.wikisource.org/wiki/Principia_philosophiae>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L157) · [Lean 第 138 行](../arguments/Descartes.lean#L138)

> cum tribus residuis reflecteretur

带着剩下的三度速率反弹。

等大，第二物原静止。规定第一物反向，第二物向前，检验带方向与不带方向的和以及分配的唯一性。

~~~lean
3 + 1 = (4 : Nat) ∧ (-(3 : Int) + 1 ≠ 4) ∧ (∃ r s : Nat, 0 < s ∧ s < r ∧ r + s = 2*4 ∧ r ≠ 2*3 ∧ s ≠ 2*1)
~~~

**回译**　三加一为四，负三加一不为四。改用半度作单位，还能另找一对正数，总量不变且反弹方更快。

**范围**　另一对五个半度单位和三个半度单位是比较用的数。没有用当代碰撞力学替换作者的概念。

## 试验、视觉与虹的形成

### differingExperiment

[《方法谈》第六部分，AT VI 64–65](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_(%C3%A9d._Cousin)/Sixi%C3%A8me_partie>) · [正文第 169 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L169) · [Lean 第 18 行](../arguments/Descartes.lean#L18)

> que leur événement ne soit pas le même

让实验的结果随所取说明而不同。

由共同的一般原则可以用多种方式说明已见的效果，要找一个让两种说明预告不同结果的试验。

~~~lean
∀ {E R : Type} (A B : E → R) (old : E → Prop), (∀ e, old e → A e = B e) → ∀ x, A x ≠ B x → ¬ old x ∧ ∀ y, (A x = y ∨ B x = y) → ((A x = y ∧ B x ≠ y) ∨ (A x ≠ y ∧ B x = y))
~~~

**回译**　两种预言在旧试验中一致，在一项试验中不同。这一项不在旧试验里。若实测命中其一，就恰好只命中其一。

**范围**　每个方案给每项实验一个确定值。两者都错、另有第三种解释或有测量误差时，不能拿这条结论挑出唯一真因。

### bows

[《气象学》第八讲，HF 从 8000 到 9800 的细表及其下段](<https://fr.wikisource.org/wiki/Les_M%C3%A9t%C3%A9ores_(%C3%A9d._Cousin)>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L179) · [Lean 第 154 行](../arguments/Descartes.lean#L154)

> environ 17 minutes pour le demi-diamètre du soleil

太阳视半径按约十七角分计。

按印表把度分换成角分。投向两弧的界限各向空隙延展十七分。

~~~lean
41*60+30 ∈ onp ∧ (∀ a ∈ onp, a ≤ 41*60+30) ∧ 51*60+54 ∈ sqr ∧ (∀ b ∈ sqr, 51*60+54 ≤ b) ∧ (∀ a ∈ onp, ∀ b ∈ sqr, a+17+590 ≤ b-17)
~~~

**回译**　主弧列实取最大四十一度三十分，副弧列实取最小五十一度五十四分。按给定修正，任取一对仍隔至少五百九十角分。

**范围**　核算两列各十九个已列样本。没有在两行间连续求极值，也未把表中数值当成无误差的测量。

## 圣餐、接触界面与感官效果

### surfaces

[《第四答辩》论圣餐，接触界面的解释](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/R%C3%A9ponses_de_l%E2%80%99auteur_aux_quatri%C3%A8mes_objections>) · [正文第 193 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L193) · [Lean 第 124 行](../arguments/Descartes.lean#L124)

> rien n’est senti si ce n’est par contact

凡能感觉到的，都经过接触。

答辩诉诸微粒运动中的接触界面，还明确主张在同样条件下，同样的界面必以同样方式作用于感官。

~~~lean
∀ {T S E : Type} (f : T → S → E) (u v : T → S), (∀ t, u t = v t) → (fun t => f t (u t)) = (fun t => f t (v t)) ∧ ∀ t r, u t ≠ u r → v t ≠ v r
~~~

**回译**　逐时对齐原来将有的与实际有的界面，沿用同一反应规律，整段感觉结果相同。原界面随时间有变化时，新者同样变化。

**范围**　同一反应函数把其余相关条件也固定了。从“感觉须经接触”到同一反应，须用上述主张。证明限于感官效果，圣餐中实体的转变属于答辩所接受的教义。

## 心脏、园林机械和语言

### wordsAndOccasions

[《方法谈》第五部分，AT VI 56–57](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_(%C3%A9d._Cousin)/Cinqui%C3%A8me_partie>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L203) · [Lean 第 32 行](../arguments/Descartes.lean#L32)

> répondre au sens de tout ce qui se dira

回应所说的一切话的意思。

笛卡尔承认机器会发声并可对特定触碰作答。这里检验一类只按触发信号选话的机器。

~~~lean
∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), s u = s v → (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))
~~~

**回译**　若两个场合信号相同，每一场合都可答，适合第一个的任何回答又都不适合第二个，那么可以分别选出不同回答，单凭信号的固定答法却不能处处合适。

**范围**　把语境压成同一信号和可答集合不相交均为额外条件。结论没有覆盖能运用其他线索的系统，也不决定动物或机器有无思想。

**编者另设的条件检验**　删去两种场合给出的信号相同这项前提。

~~~lean
∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))
~~~

[反例与反证](../arguments/Descartes.lean#L204)　若信号已经指明是哪一种场合，照信号作答便可两次都合适，即使同一个回答不能两用。

## 激情怎样引起和维持动作

### pupil

[《论灵魂的激情》I，第 44 条](<https://fr.wikisource.org/wiki/Les_Passions_de_l%E2%80%99%C3%A2me/Premi%C3%A8re_partie>) · [正文第 221 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L221) · [Lean 第 46 行](../arguments/Descartes.lean#L46)

> si on pense seulement à élargir la prunelle

若只想着把瞳孔放大。

作者对比直接要瞳孔变大与想看远物，解释意愿和运动的联结如何受自然或习惯制约。

~~~lean
∀ {V : Type} (P : V → Prop) (u v : V), ¬ P u → P v → (∃ w, P w) ∧ u ≠ v ∧ ¬ ((∃ w, P w) → P u)
~~~

**回译**　直接愿望未引起扩大，看远的愿望引起了扩大。于是存在有效的意愿，两种意愿不同，不能从某种意愿有效推出直接愿望有效。

**范围**　这是依原文假设的生理关联。没有证明任何解剖学说，也没有把所有间接意愿都判作有效。

## 惊奇、习惯和意志的运用

### attention

[《论灵魂的激情》II.75，记住所遇新事物](<https://fr.wikisource.org/wiki/Les_Passions_de_l%E2%80%99%C3%A2me/Seconde_partie>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L229) · [Lean 第 168 行](../arguments/Descartes.lean#L168)

> nous n’avons que l’admiration pour celles qui paraissent seulement rares

对那些只显得罕见的事物，我们只有惊奇这一种激情。

第 75 条先说新遇之物的印象如何得到加强，随即分说各类激情使人留意什么。另一些激情会使人留意显得好或坏的东西。

~~~lean
∀ {T : Type} (K P A R W : T → Prop), (∀ t, K t → P t ∨ A t) → (∀ t, R t → P t → W t) → ∀ t, K t → R t → W t ∨ A t
~~~

**回译**　要记得新遇之物，印象须由激情或专注加强。对象若只显得罕见，此处起作用的激情便是惊奇。因此，凡只显得罕见又被记住的事物，其印象都经过惊奇或专注的加强。

**范围**　这里的专注含意志指引的注意和反省。P 和 W 都指有关激情在留下印象时起作用，式中容许它们与专注一同出现。

## 1645 年通信中达到满足的条件

### illness

[伊丽莎白致笛卡尔，1645 年 8 月 16 日，AT IV 268–270](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/%C3%89lisabeth_%C3%A0_Descartes_-_La_Haye,_16_ao%C3%BBt_1645>) · [正文第 245 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L245) · [Lean 第 53 行](../arguments/Descartes.lean#L53)

> le pouuoir de raiſonner, & par conſequent celuy de iouir d’vne ſatisſaction raisonnable

推理的能力，因而也就包括享有合理满足的能力。

伊丽莎白在这里说某些疾病会完全夺去这些能力。接着她另举使人力量减弱、难以遵循准则的疾病。

~~~lean
∀ {T : Type} (I R S : T → Prop), (∀ t, S t → R t) → (∃ t, I t ∧ ¬ R t) → ∃ t, I t ∧ ¬ R t ∧ ¬ S t
~~~

**回译**　若享有合理满足的能力以能推理为条件，又有患病时完全不能推理的情形，则就在这样的病况中，推理和享有合理满足的能力都已丧失。

**范围**　把因而（par conſequent）所据的条件明写出来。结论限于信中第一类病况，保留“有能力”这一层意思。

### revisedRange

[笛卡尔致伊丽莎白，1645 年 9 月 1 日，AT IV 280–287](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/Descartes_%C3%A0_%C3%89lisabeth_-_Egmond,_1er_septembre_1645>) · [正文第 247 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L247) · [Lean 第 63 行](../arguments/Descartes.lean#L63)

> ne doit eſtre entendu que de ceux qui ont l’vſage libre de leur raiſon

只应理解为那些能自由运用理性的人。

同一长句紧接着还要求知道达到幸福应循的道路。这封回信明示收窄先前关于所有人的说法。

~~~lean
∃ F K A : Nat → Prop, (∀ x, F x → K x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)
~~~

**回译**　可以构造这样一组例子。凡能自由运用理性又知道通往幸福的道路者，都有能力达到满足，且至少有一例兼具这两项。另有一例能自由运用理性却不能达到满足，还有一例知道道路也不能达到满足。

**范围**　把限定人群内的主张重构为能力条件句。例中恰把能力赋给两条件兼有者，这种赋值只检验删去任一条件会不会加强主张。没有断言现实中谁一定不能幸福。

**编者另设的条件检验**　把书信里的两项条件删去一项，单凭能自由使用理性就断定具备能力。

~~~lean
∃ F K A : Nat → Prop, (∀ x, F x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)
~~~

[反例与反证](../arguments/Descartes.lean#L212)　原式留下一个具备第一项、仍未获得所说能力的人。删去识得途径的条件，这个例子便不再可能。

## 读《君主论》时讨论的盟约和损失

### allies

[1646 年 9 月致伊丽莎白，AT IV 485–494，论盟友](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/Descartes_%C3%A0_%C3%89lisabeth_-_Egmond,_septembre_1646>) · [正文第 257 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L257) · [Lean 第 178 行](../arguments/Descartes.lean#L178)

> il ne peut acquerir cette reputation que par de telles occaſions, où il y va pour luy de quelque perte

他只有在自己要受些损失的场合才能赢得这样的名声。

笛卡尔说对盟友守信即使有损也值得。万民法在履行会使君主彻底覆亡时解除承诺的约束。

~~~lean
∀ {T : Type} (E L R O : T → Prop), (∀ t, E t → L t) → (∀ t, ¬ R t → O t) → (∀ t, R t → ¬ O t) → (∀ t, E t → ¬ R t → L t ∧ O t) ∧ (∀ t, R t → ¬ O t)
~~~

**回译**　若守信的名声只在履约有损时才能取得，对盟友的诺言除会导致彻底覆亡外均须履行，彻底覆亡时则免责，那么在赢得这份名声而履约不致覆亡的场合，君主既有损失又仍负有义务。覆亡时的免责条款一并保留。

**范围**　论域限于对盟友已经许诺的情形。损失和覆亡都指履约的后果。取得名声所需的场合、万民法的豁免是书信的前提。许诺以前须审慎权衡的劝告见正文。

## 霍恩豪森泉水的疗效报告

### spring

[1646 年 11 月致伊丽莎白，AT IV 528–533，谈泉水](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/Descartes_%C3%A0_%C3%89lisabeth_-_Novembre_1646>) · [正文第 267 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L267) · [Lean 第 188 行](../arguments/Descartes.lean#L188)

> on ne parle point des autres

其余人都没有被谈及。

即使有利的见证出自真心且符合事实，也可能听不到不见效者的经历。

~~~lean
∀ n : Nat, ∃ T B S : Nat → Prop, (∀ i, T i ↔ i ≤ n) ∧ (∀ i, S i ↔ i = 0) ∧ (∀ i, S i → T i ∧ B i) ∧ (∀ j, j < n → T (j+1) ∧ ¬ B (j+1) ∧ ¬ S (j+1))
~~~

**回译**　对任意数目，都可有这么多用过却没好转、也没被报道的人，同时保持唯一报道者用过且好转。

**范围**　在模型里给每个人编唯一号码，只有零号发声。证明报道未限住失败人数，未证明某种药物有效或无效。
