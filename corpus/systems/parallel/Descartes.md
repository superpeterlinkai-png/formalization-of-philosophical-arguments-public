# 笛卡尔　逐项对读与反例

[回到本章](../Descartes.md) · [总目](../README.md) · [定义与证明](../arguments/Descartes.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 乐曲中相继而来的第四段

### sadAir

[1618 年《音乐提要》开篇，Cousin 编法译本，卷 V](<https://fr.wikisource.org/wiki/Abr%C3%A9g%C3%A9_de_la_musique>) · [正文第 9 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L9) · [Lean 第 72 行](../arguments/Descartes.lean#L72)

> tout ensemble tristes et agréables

有些曲调可以既悲伤又悦人。

笛卡尔从乐曲引起的感受说到挽歌和悲剧，承认同一曲调可以既悲伤又悦人。

~~~lean
∀ {X : Type} (S P : X → Prop), (∃ x, S x ∧ P x) → ¬ (∀ x, S x → ¬ P x) ∧ ¬ (∀ x, P x → ¬ S x)
~~~

**回译**　若有一曲兼具两种效果，无论从哪一项出发，普遍排斥另一项的说法都不成立。

**范围**　原文先说可以写出。这里在容许的曲目中取见证，未统计现实中的作品，也未断定听者一律如此。

### grouping

[《音乐提要》论时间，二分、三分以及四段的记持](<https://fr.wikisource.org/wiki/Abr%C3%A9g%C3%A9_de_la_musique>) · [正文第 13 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L13) · [Lean 第 82 行](../arguments/Descartes.lean#L82)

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

[《方法谈》第三部分，AT VI 24–25](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_(%C3%A9d._Cousin)/Troisi%C3%A8me_partie>) · [正文第 25 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L25) · [Lean 第 5 行](../arguments/Descartes.lean#L5)

> en tant qu’elles se rapportent à la pratique

就这些意见与实践有关而言。

森林中的旅人比喻在不能延缓选择时如何行动。限定语收紧了把可疑意见当成确定意见的范围。

~~~lean
∃ r : Nat → Bool, (∀ t, r (t+1) = r t) ∧ (∃ e : Bool, r 0 = e) ∧ (∃ e : Bool, r 0 ≠ e)
~~~

**回译**　有一条始终不换方向的路线，给它配上一个目标方向可以相合，配上另一个则不合。

**范围**　重构把目的地方向当成未给定的参数。旅人不应轻易改向，即使目的地未如愿，到了别处境况也很可能好些。模型把方向设成始终不变。模型不含地形、到达时间和走出森林的概率。

## 山谷相随和卡特鲁斯所说的狮子

### valley

[《第五沉思》，1641 年版第 80 页，山谷](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L89) · [Lean 第 100 行](../arguments/Descartes.lean#L100)

> sive existant, sive non existant

无论它们存在与否。

笛卡尔承认山和谷无论存在与否都不可分。谈到至上完备者时，他还把必然存在本身列为一项完善性。

~~~lean
∀ b : Bool, ∃ M V : Nat → Prop, (∀ i, M i ↔ V i) ∧ ((∃ i, M i ∧ V i) ↔ b = true)
~~~

**回译**　有山谷和没有山谷两种情形，都能逐处满足有山就有谷、有谷就有山。

**范围**　处所代表共同出现的范围。双条件强于只从山说到谷的单向读法。此处没有把观念不可分完全还原为地貌共现。

### lion

[卡特鲁斯《第一反驳》末段，Cousin 编法译本](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/Premi%C3%A8res_objections,_faites_par_M._Caterus>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L91) · [Lean 第 109 行](../arguments/Descartes.lean#L109)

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

[《第六答辩》答第六组问题中关于自由及真善的质疑，三角形例](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/R%C3%A9ponses_aux_Sixi%C3%A8mes_objections>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L107) · [Lean 第 91 行](../arguments/Descartes.lean#L91)

> cela est maintenant vrai, et il ne peut pas être autrement

现在它为真，并且不能另有情形。

与编者系于 1630 年 5 月的致梅森信及一则残简合读。此处分别检验在既定安排中的不变与先于任何安排的约束。

~~~lean
∃ D P : Bool → Nat → Prop, (∀ d t, D d t ↔ P d t) ∧ (∀ t, P true t) ∧ ¬ (∀ d t, P d t)
~~~

**回译**　可令一项真值逐点符合规定，在这一规定下始终成立，仍不在所有规定下成立。

**范围**　双指标仅分开两种量化。符合关系不表达根据的方向，也不把上帝作另一规定变成对人可构想的几何。

## 碰撞后的方向和运动量

### fifthRule

[《哲学原理》II.50，第五条碰撞规则](<https://la.wikisource.org/wiki/Principia_philosophiae>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L121) · [Lean 第 127 行](../arguments/Descartes.lean#L127)

> transferret ipsi tertiam partem sui motus

会把自身运动量的三分之一传给它。

运动者体量二、静者一。按第五条规则，事后同速，再用总运动量求该速度。

~~~lean
∀ k u : Nat, 2 * (3*k) = 2*u + 1*u ↔ u = 2*k
~~~

**回译**　以合适单位取入速三份，若两物末速相同，守住原总量恰好要求它们各走两份。

**范围**　取非负速率。共同末速来自作者另给的碰撞规则，求和本身不产生这个条件。

### sixthRule

[《哲学原理》II.51，第六条碰撞规则](<https://la.wikisource.org/wiki/Principia_philosophiae>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L123) · [Lean 第 132 行](../arguments/Descartes.lean#L132)

> cum tribus residuis reflecteretur

带着剩下的三度速率反弹。

等大，第二物原静止。规定第一物反向，第二物向前，检验带方向与不带方向的和以及分配的唯一性。

~~~lean
3 + 1 = (4 : Nat) ∧ (-(3 : Int) + 1 ≠ 4) ∧ (∃ r s : Nat, 0 < s ∧ s < r ∧ r + s = 2*4 ∧ r ≠ 2*3 ∧ s ≠ 2*1)
~~~

**回译**　三加一为四，负三加一不为四。改用半度作单位，还能另找一对正数，总量不变且反弹方更快。

**范围**　另一对五个半度单位和三个半度单位是比较用的数。没有用当代碰撞力学替换作者的概念。

### differingExperiment

[《方法谈》第六部分，AT VI 64–65](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_(%C3%A9d._Cousin)/Sixi%C3%A8me_partie>) · [正文第 125 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L125) · [Lean 第 13 行](../arguments/Descartes.lean#L13)

> que leur événement ne soit pas le même

让实验的结果随所取说明而不同。

由共同的一般原则可以用多种方式说明已见的效果，要找一个让两种说明预告不同结果的试验。

~~~lean
∀ {E R : Type} (A B : E → R) (old : E → Prop), (∀ e, old e → A e = B e) → ∀ x, A x ≠ B x → ¬ old x ∧ ∀ y, (A x = y ∨ B x = y) → ((A x = y ∧ B x ≠ y) ∨ (A x ≠ y ∧ B x = y))
~~~

**回译**　两种预言在旧试验中一致，在一项试验中不同。这一项不在旧试验里。若实测命中其一，就恰好只命中其一。

**范围**　每个方案给每项实验一个确定值。两者都错、另有第三种解释或有测量误差时，不能拿这条结论挑出唯一真因。

### bows

[《气象学》第八讲，HF 从 8000 到 9800 的细表及其下段](<https://fr.wikisource.org/wiki/Les_M%C3%A9t%C3%A9ores_(%C3%A9d._Cousin)>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L129) · [Lean 第 148 行](../arguments/Descartes.lean#L148)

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

[《第四答辩》论圣餐，接触界面的解释](<https://fr.wikisource.org/wiki/M%C3%A9ditations_M%C3%A9taphysiques/R%C3%A9ponses_de_l%E2%80%99auteur_aux_quatri%C3%A8mes_objections>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L143) · [Lean 第 118 行](../arguments/Descartes.lean#L118)

> rien n’est senti si ce n’est par contact

凡能感觉到的，都经过接触。

答辩诉诸各微粒间运动中的界面及其感官效果。要另加同一条件下界面足以决定效果。

~~~lean
∀ {T S E : Type} (f : T → S → E) (u v : T → S), (∀ t, u t = v t) → (fun t => f t (u t)) = (fun t => f t (v t)) ∧ ∀ t r, u t ≠ u r → v t ≠ v r
~~~

**回译**　逐时对齐原来将有的与实际有的界面，沿用同一反应规律，整段感觉结果相同。原界面随时间有变化时，新者同样变化。

**范围**　同一反应函数规定了全部其他相关条件。由须经接触单独得不到这个函数，证明也不处理变体的神学事实。

## 心脏、园林机械和语言

### wordsAndOccasions

[《方法谈》第五部分，AT VI 56–57](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_(%C3%A9d._Cousin)/Cinqui%C3%A8me_partie>) · [正文第 151 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L151) · [Lean 第 27 行](../arguments/Descartes.lean#L27)

> répondre au sens de tout ce qui se dira

回应所说的一切话的意思。

笛卡尔承认机器会发声并可对特定触碰作答。这里检验一类只按触发信号选话的机器。

~~~lean
∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), s u = s v → (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))
~~~

**回译**　若两个场合信号相同，每一场合都可答，适合第一个的任何回答又都不适合第二个，那么可以分别选出不同回答，单凭信号的固定答法却不能处处合适。

**范围**　把语境压成同一信号和可答集合不相交均为额外条件。结论没有覆盖能运用其他线索的系统，也不决定动物或机器有无思想。

**试改**　删去两种场合给出的信号相同这项前提。

~~~lean
∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))
~~~

[反例与反证](../arguments/Descartes.lean#L197)　若信号已经指明是哪一种场合，照信号作答便可两次都合适，即使同一个回答不能两用。

## 伊丽莎白论运动方向，笛卡尔论心身联合

### pupil

[《论灵魂的激情》I，第 44 条](<https://fr.wikisource.org/wiki/Les_Passions_de_l%E2%80%99%C3%A2me/Premi%C3%A8re_partie>) · [正文第 161 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L161) · [Lean 第 41 行](../arguments/Descartes.lean#L41)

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

[《论灵魂的激情》II.75，记住所遇新事物](<https://fr.wikisource.org/wiki/Les_Passions_de_l%E2%80%99%C3%A2me/Seconde_partie>) · [正文第 167 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L167) · [Lean 第 162 行](../arguments/Descartes.lean#L162)

> ou bien aussi par l’application de notre entendement

也可以借知性的专注。

作者说保持新印象需要增强它，可经由某种激情，也可由意志引导注意。

~~~lean
∃ K P A : Bool → Prop, (∀ x, K x → P x ∨ A x) ∧ (∃ x, K x ∧ ¬ P x) ∧ (∃ x, A x ∧ ¬ K x)
~~~

**回译**　记住须有激情或专注这一条件，容许有人专注而未记住，也容许记住而未动情。

**范围**　取两次遇见新事物的场合。既未要求两途互斥，也未从必要条件反推专注保证记忆。

## 选路、观剧和内心的满足

### illness

[伊丽莎白致笛卡尔，1645 年 8 月 16 日，AT IV 268–270](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/%C3%89lisabeth_%C3%A0_Descartes_-_La_Haye,_16_ao%C3%BBt_1645>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L179) · [Lean 第 49 行](../arguments/Descartes.lean#L49)

> il y a des maladies

有一些疾病。

伊丽莎白针对 8 月 4 日信中由意志取得幸福的办法，指出有些疾病夺去推理能力，另一些使人无力照自己制定的准则行事。

~~~lean
∃ R F S : Bool → Prop, (∀ t, F t → R t) ∧ (∀ t, F t → S t) ∧ F true ∧ ¬ R false ∧ ¬ S false ∧ ¬ (∀ t, F t)
~~~

**回译**　可有两个场合，遵行准则以能推理为条件，遵行又足以有满足。一处确实遵行，另一处既不能推理也没有这种满足，因而并非处处遵行。

**范围**　这里的“遵行”指按全部要求行事。只凭式中的两个条件句，推不出欠缺推理时就没有满足。伊丽莎白在信中另有明确判断，失去推理能力也就失去享有合理满足的能力。

### revisedRange

[笛卡尔致伊丽莎白，1645 年 9 月 1 日，AT IV 280–287](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/Descartes_%C3%A0_%C3%89lisabeth_-_Egmond,_1er_septembre_1645>) · [正文第 181 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L181) · [Lean 第 60 行](../arguments/Descartes.lean#L60)

> ne doit eſtre entendu que de ceux qui ont l’vſage libre de leur raiſon

只应理解为那些能自由运用理性的人。

同一长句紧接着还要求知道达到幸福应循的道路。这封回信明示收窄先前关于所有人的说法。

~~~lean
∃ F K A : Nat → Prop, (∀ x, F x → K x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)
~~~

**回译**　可以构造这样一组例子。凡能自由运用理性又知道通往幸福的道路者，都有能力达到满足，且至少有一例兼具这两项。另有一例能自由运用理性却不能达到满足，还有一例知道道路也不能达到满足。

**范围**　把限定人群内的主张重构为能力条件句。例中恰把能力赋给两条件兼有者，这种赋值只检验删去任一条件会不会加强主张。没有断言现实中谁一定不能幸福。

**试改**　把书信里的两项条件删去一项，单凭能自由使用理性就断定具备能力。

~~~lean
∃ F K A : Nat → Prop, (∀ x, F x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)
~~~

[反例与反证](../arguments/Descartes.lean#L205)　原式留下一个具备第一项、仍未获得所说能力的人。删去识得途径的条件，这个例子便不再可能。

## 读《君主论》时讨论的盟约和损失

### allies

[1646 年 9 月致伊丽莎白，AT IV 485–494，论盟友](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/Descartes_%C3%A0_%C3%89lisabeth_-_Egmond,_septembre_1646>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L189) · [Lean 第 171 行](../arguments/Descartes.lean#L171)

> le droit des gens le diſpenſe de ſa promeſſe

万民法解除他的诺言之约束。

笛卡尔先主张即使有损也要对盟友守诺，另说若会彻底毁掉自己，可以免责。

~~~lean
∃ L R O K : Bool → Prop, (∀ i, L i) ∧ (∀ i, ¬ R i → O i) ∧ (∀ i, R i → ¬ O i) ∧ (∃ i, L i ∧ O i) ∧ (∃ i, R i ∧ K i)
~~~

**回译**　两次守约都有损。无毁灭危险时仍负义务，若会毁灭则免责。前者可以有损仍负约，后者仍可实际践约。

**范围**　两个案例都已向盟友许诺。损失指按约行事的代价。未把免责读成必须毁约，未据此评价对臣民或敌手的责任。

## 霍恩豪森泉水的疗效报告

### spring

[1646 年 11 月致伊丽莎白，AT IV 528–533，谈泉水](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/Descartes_%C3%A0_%C3%89lisabeth_-_Novembre_1646>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Descartes.md?plain=1#L199) · [Lean 第 181 行](../arguments/Descartes.lean#L181)

> on ne parle point des autres

其余人都没有被谈及。

即使有利的见证出自真心且符合事实，也可能听不到不见效者的经历。

~~~lean
∀ n : Nat, ∃ T B S : Nat → Prop, (∀ i, T i ↔ i ≤ n) ∧ (∀ i, S i ↔ i = 0) ∧ (∀ i, S i → T i ∧ B i) ∧ (∀ j, j < n → T (j+1) ∧ ¬ B (j+1) ∧ ¬ S (j+1))
~~~

**回译**　对任意数目，都可有这么多用过却没好转、也没被报道的人，同时保持唯一报道者用过且好转。

**范围**　在模型里给每个人编唯一号码，只有零号发声。证明报道未限住失败人数，未证明某种药物有效或无效。
