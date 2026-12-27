# 斯宾诺莎　逐项对读与反例

[回到本章](../Spinoza.md) · [总目](../README.md) · [定义与证明](../arguments/Spinoza.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 圆的性质、生成的定义与自然研究

### circle

[《知性改进论》§§95–96，圆的性质与近因](<https://la.wikisource.org/wiki/Tractatus_de_intellectus_emendatione,_et_de_via_qua_optime_in_veram_rerum_cognitionem_dirigitur>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L27) · [Lean 第 270 行](../arguments/Spinoza.lean#L270)

> cuius alia extremitas est fixa, alia mobilis

线段的一端固定，另一端可动。

斯宾诺莎把从中心到圆周的线全都相等看作应从定义引出的性质。这里以转动单位线段为例，考查生成的端点和满足等距条件的点的范围。

~~~lean
∀ d x y : Int, d ≠ 0 → (turnsTo d x y ↔ x*x + y*y = d*d)
~~~

**回译**　在坐标为 x/d、y/d 的有理点上，能由所取的方向参数转到该点，当且仅当其到原点的距离平方为一。

**范围**　用整数方向的倍角给转动配参数是这里的选法。证明没有处理连续运动。两种规定选出相同的点，仍可在定义是否表明近因上有别。

## 《简论》中的意见、真信与明晰认识

### union

[《简论》II.23，Janet 法译，1878 年第 114 页](<https://fr.wikisource.org/wiki/Court_Trait%C3%A9/Seconde_partie/Chapitre_XXIII>) · [正文第 37 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L37) · [Lean 第 95 行](../arguments/Spinoza.lean#L95)

> Quand l’âme n’est unie qu’avec le corps

当灵魂仅同身体结合时。

《简论》第二部第 23 章先说灵魂若仅与身体结合，身体一毁，灵魂也毁。第二项说灵魂若与不变的对象结合，便以不变的方式继续存在。

~~~lean
∃ B E P : Bool → Prop, (∀ i, B i → ¬ E i → P i) ∧ (∀ i, E i → ¬ P i) ∧ (∃ i, B i ∧ P i) ∧ (∃ i, B i ∧ E i) ∧ ¬ (∀ i, B i → P i)
~~~

**回译**　可让仅同身体结合的一例随身体消灭，另与不变者结合的一例不消灭。由同身体结合本身推不出两者同归于尽。

**范围**　模型只取两类结合，把身体消亡作为背景，两例都设灵魂与身体结合，另以是否还同不变者结合来表示「仅」的差别。未将此章的灵魂延续直接当作《伦理学》第五部的永恒。

## 笛卡尔的几何学证明与第六条碰撞规则

### rebound

[《依几何学方式证明的笛卡尔哲学原理》IIp30，G I 218](<https://www.iliesi.cnr.it/spinoza/principia/principia_xhtml.html#218>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L43) · [Lean 第 107 行](../arguments/Spinoza.lean#L107)

> neutrum horum casuum locum habeat

这两种情形都不能发生。

转述笛卡尔第六碰撞规则的证明把 A 全然不动、两物同向等速与部分传递并折回列成三种。

~~~lean
∀ S T R A B : Prop, S ∨ T ∨ R → (S → A) → (T → B) → (¬ A ∧ ¬ B) → R ∧ ¬ S ∧ ¬ T
~~~

**回译**　第一种须静者较强，第二种须来者较强。如二者皆不占优且三种情形穷尽，便只余第三种。

**范围**　由等大到谁也不更强、三分是否穷尽均须另审。这里不能推出传给静者的精确数值，也不能推出转述者接受整套物理学。

## 实体、属性与有限样态的原因

### boundedVariation

[致迈耶，通行第 12 信，所链拉丁本 XXIX §§12–13](<https://la.wikisource.org/wiki/Epistolae_(Benedictus_de_Spinoza)>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L59) · [Lean 第 118 行](../arguments/Spinoza.lean#L118)

> maximum nempe A B, minimum vero C D

最大为 AB，最小为 CD。

不同心的两个圆之间，间距变化不可用某个数穷尽，仍有上下限。

~~~lean
(∀ i : Nat, 0 < i+1 ∧ i+1 < i+2) ∧ (∀ i j : Nat, i < j ↔ (i+1)*(j+2) < (j+1)*(i+2))
~~~

**回译**　由自然数编出严格递增的分数，每项都在零一之间。交叉相乘正好保留编号的严格次序。

**范围**　比较序列加上零、一两端便有最小最大值。只演示有界容得下无穷多个不同量，未从圆的图形推得全体间距，更未把实体切成可数片段。

## 部分的更替、个体的形式与知觉

### replacement

[《伦理学》IIp13 后物理插论，引理 4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1895>) · [正文第 93 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L93) · [Lean 第 21 行](../arguments/Spinoza.lean#L21)

> quaedam corpora segregentur, et simul totidem alia ejusdem naturae eorum loco succedant

一些物体分离，同时由同数、同性质的另一些物体接替。

复合个体的形式由部分相结合的关系说明。先后替换两处，可以保留这种关系而逐步换尽起初的材料。

~~~lean
∃ (A B C : Bool → Nat) (R : Nat → Nat → Prop), A false ≠ B false ∧ A true = B true ∧ B false = C false ∧ B true ≠ C true ∧ (∀ i j, A i ≠ C j) ∧ R (A false) (A true) ∧ ¬ R (A true) (A false) ∧ (∀ i j, (R (A i) (A j) ↔ R (B i) (B j)) ∧ (R (B i) (B j) ↔ R (C i) (C j)))
~~~

**回译**　两个位置先换第一个、再换第二个，首尾没有同一件材料。初态有一条反向不成立的联系，逐步替换时每对位置间的联系都保留。

**范围**　位置和有向关系是为检验构造的。它们没有量出运动与静止的比例，也未充分表示“同性质”。从保存联系到保存个体的本性要读原引理的论证。

### blood

[致奥尔登堡，通行第 32 信，所链拉丁本 XV §§3–5](<https://la.wikisource.org/wiki/Epistolae_(Benedictus_de_Spinoza)>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L97) · [Lean 第 128 行](../arguments/Spinoza.lean#L128)

> vermiculum in sanguine vivere

设想有一条小虫生活在血液里。

即便看得出内部粒子交让运动，也要考察血液以外的原因。

~~~lean
∃ F : Nat → Nat → Nat → Nat × Nat, (∀ x y z, (F x y z).1 = y) ∧ (∀ x y, (F x y 0).1 + (F x y 0).2 = x+y) ∧ (∀ x y, (F x y 1).1 + (F x y 1).2 > x+y) ∧ ¬ (∃ g : Nat → Nat → Nat × Nat, ∀ x y z, g x y = F x y z)
~~~

**回译**　可以给出这样的变化规则。第一粒子总收取第二粒子原有的量。外部输入为零时两者的总量不变，输入为一时总量增加。没有只取两个原有量作输入的函数能在所有外部输入下重现两粒子变化后的量。

**范围**　玩具情形保留一条局部规律，算的是两粒子的量。没有把整个自然再当作处于另一外部环境中的血液。

## 飞马的想象、暂缓判断和意志的均衡

### child

[《伦理学》IIp49 附释，G II 134](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#134>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L105) · [Lean 第 143 行](../arguments/Spinoza.lean#L143)

> quamvis de eadem non sit certus

尽管他并不确信那匹马存在。

儿童只在想象有翼的马，未觉察任何排除其在场的事。

~~~lean
∃ P D C : Bool → Prop, (∀ i, C i → ¬ D i) ∧ (∃ i, P i ∧ ¬ D i ∧ ¬ C i) ∧ (∃ i, P i ∧ C i) ∧ ¬ (∀ i, ¬ D i → C i)
~~~

**回译**　在场表象可伴随确信，也可既不疑又不确信。虽有确信可免疑，由不疑倒推确信不成立。

**范围**　P 指看作在场。后一确信例只作比较。没有把脑中形象当成已经对外物取得的真知。

### ownJudgment

[《形而上学思想》II.12，G I 277–278，布里丹的驴](<https://www.iliesi.cnr.it/spinoza/cogitata/cogitata_xhtml.html#277>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L107) · [Lean 第 254 行](../arguments/Spinoza.lean#L254)

> exemplo asinae Buridani

借布里丹的母驴这个例子。

《形而上学思想》用思维者自身的本性说明肯定与否定。这里让外在条件完全均衡，仍容许内在条件有所区别。

~~~lean
∃ (O : Bool → Nat × Nat) (f : Bool → Bool), (∀ i, O i = (1,1)) ∧ (∀ i, f (!i) = !(f i)) ∧ ¬ ∃ g : Nat × Nat → Bool, ∀ i, f i = g (O i)
~~~

**回译**　外部呈现始终是均衡的一对，仍可让内在分别对调时选择也对调，选择便不能只是外部呈现的函数。

**范围**　内在分别是模型另给的参数。没有从外部条件不足证明自由意志，也没有将 1663 年的论证移给《伦理学》。

### balance

[《伦理学》IIp49 附释，答第四项质疑，G II 135](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#135>) · [正文第 109 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L109) · [Lean 第 154 行](../arguments/Spinoza.lean#L154)

> nihil aliud percipit, quam sitim, et famem, talem cibum, et talem potum

只觉察到渴、饿以及这样的食物和饮料。

斯宾诺莎在答复反驳时接受了一个后果。此人只觉察到饥、渴和与自己等距的食物、饮料。斯宾诺莎承认，若处在这样的均衡中，他会因饥渴而死。

~~~lean
∀ {X : Type} (σ : X → X) (x : X), σ x = x → (¬ ∃ f : X → Bool, ∀ u, f (σ u) = !(f u)) ∧ (∃ g : X → Option Bool, g x = none ∧ ∀ u, g (σ u) = (g u).map Bool.not)
~~~

**回译**　若交换两项不改状态，就不会有在每一状态都二选一并随交换而对调的函数。容许无选择，则有保持这种对称的答法。

**范围**　将均衡加强成交换不变，另要求决定规则对称。没有从等距推不行动，也没有给出一直均衡直至死亡的生理过程。

## 努力、欲望和别人带来的喜悲

### externalLimit

[《伦理学》IIIp8，Gebhardt II 147](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3459>) · [正文第 113 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L113) · [Lean 第 7 行](../arguments/Spinoza.lean#L7)

> nullum tempus finitum, sed indefinitum involvit

所包含的时长没有规定的有限期限，是不定的。

努力由该物的现实本质来说明，外来的原因仍能将它毁坏。用长短各异的持续记录考察这种不定性同时间的关系。

~~~lean
∃ L : Nat → Nat → Prop, (∀ n, ∃ x, L x n) ∧ (∀ x, L x 0 ∧ ∃ t, ∀ n, t ≤ n → ¬ L x n) ∧ ¬ ∃ x, ∀ n, L x n
~~~

**回译**　可作一族记录。每一时刻都有一物在。每一物在起点都在，后来各有一个时刻，自那时起它永久不在。没有一物从头到尾始终都在。

**范围**　证明所举的例子中每一物连续存在到自己的终点，公式本身还容许中间有空档。全族没有统一上限与某物本质中没有规定其消亡期限有别。外因的作用和第五部所说的永恒都须另查。

**编者另设的条件检验**　把每个时刻都有一物在，改成有一物在所有时刻都在。

~~~lean
∃ L : Nat → Nat → Prop, (∃ x, ∀ n, L x n) ∧ (∀ x, L x 0 ∧ ∃ t, ∀ n, t ≤ n → ¬ L x n) ∧ ¬ ∃ x, ∀ n, L x n
~~~

[反例与反证](../arguments/Spinoza.lean#L365)　每一物都有一个时刻，从那时起它就不在。若选同一物贯穿全部时刻，取它不再存在的起始时刻便得到矛盾。

### priorAffect

[《伦理学》IIIp27 及证明末句](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3884>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L119) · [Lean 第 167 行](../arguments/Spinoza.lean#L167)

> quam nullo affectu prosecuti sumus

我们先前对它未有任何情感。

斯宾诺莎在证明末句另论先前已有恨的场合。想象同自己相似者所感的喜悲，自己就这一关系起相反的情感。

~~~lean
∃ (P H : Bool → Prop) (O M : Bool → Bool), (∀ x, H x → P x) ∧ (∀ x, ¬ P x → M x = O x) ∧ (∀ x, H x → M x = !(O x)) ∧ (∃ x, ¬ P x) ∧ (∃ x, H x) ∧ ¬ (∀ x, M x = O x)
~~~

**回译**　可以给出两例。恨属于先前已有的情感。没有先行情感时喜悲同向，已有恨时反向，因而并非处处同向。

**范围**　相似只取喜悲方向。没有由例子把一切先行情感都归成恨，对其他或混合情感仍须逐项判断。

### privation

[答布莱恩贝赫，通行第 21 信，Saisset 法译 XVIII](<https://fr.wikisource.org/wiki/Lettres_(Spinoza)/XVIII._Spinoza_%C3%A0_Blyenbergh>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L123) · [Lean 第 186 行](../arguments/Spinoza.lean#L186)

> en comparant son état actuel avec son état passé

把他现在的状况同过去的相比。

答布莱恩贝赫时，斯宾诺莎用失明说明同从前相比的欠缺与就当下条件所说的否定。

~~~lean
∀ {X : Type} (V : X → Prop) (x y z : X), ¬ V x → V y → ¬ V z → deprived V y x ∧ ¬ deprived V z x ∧ ¬ ∃ P : X → Prop, ∀ s, P x ↔ deprived V s x
~~~

**回译**　现在看不见，过去看得见，石头也看不见。以过去与以石头作比较，对当下是否欠缺得到不同的判断。只标现在一项无法对齐所有比较。

**范围**　石头在信中用于说明单纯否定。模型把它移作比较项，只查更换参照会怎样。由比较进至断定视力本应属于此人的本性，还须读信中对欠缺的界说。

## 亚历山大的占卜与先知确信的根据

### propheticSigns

[《神学政治论》第二章，先知确信与记号的差异](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_II>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L143) · [Lean 第 333 行](../arguments/Spinoza.lean#L333)

> et ideo signa in unoquoque Propheta variabant

所以记号随各位先知而异。

斯宾诺莎说，足以使某位先知确信的记号，对另有成见的先知可能全无说服力。这里检验记号的效力依赖接受者这一条件。

~~~lean
∀ {P S : Type} (A : P → S → Prop) (p q : P) (s : S), A p s → ¬ A q s → (¬ ∃ F : S → Prop, ∀ i t, A i t ↔ F t) ∧ ∀ b : Bool, ∃ R : Bool → Bool → Prop, R false false ∧ ¬ R true false ∧ (∀ i, ∃ t, R i t) ∧ ((∃ t, ∀ i, R i t) ↔ b = true)
~~~

**回译**　同一记号使甲确信却不能使乙确信，就无法仅凭记号判定其效力。在两人各有使自己确信的记号时，保留上述差异，另一记号仍可以对双方都有效，也可以只对乙有效。

**范围**　两人、两种记号是新构造，保留原来的差异。式中让每人都有能说服他的记号。原章允许耶利米的预言既有律法和别的先知印证，就不另要记号。

## 奇迹记述中的风、日光与讲述者的判断

### miracle

[《神学政治论》VI，奇迹相对于人的意见](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VI>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L155) · [Lean 第 196 行](../arguments/Spinoza.lean#L196)

> respective ad hominum opiniones

相对于人的意见。

讲述者无法借熟悉的事例说明所见的事，就可能把它叫作奇迹。其他听者对自然原因的认识可以更详。

~~~lean
∃ (C : Nat → Prop) (E : Bool → Nat → Prop), (∃ c, C c) ∧ (∀ i c, E i c → C c) ∧ ¬ (∃ c, E false c) ∧ (∃ c, E true c)
~~~

**回译**　至少有一个自然原因。只把指出真因的说明算作解释时，一人给不出解释，另一人却能。

**范围**　把解释限为能指出自然原因的成功说明。原因存在是相容性检验所给的情形，未由无人解释推出。

## 经文的语言、受众和成书经过

### fire

[《神学政治论》第七章，摩西所说的火](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VII>) · [正文第 165 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L165) · [Lean 第 53 行](../arguments/Spinoza.lean#L53)

> De solo enim sensu orationum, non autem de earum veritate laboramus

此时考察的是语句的意思，其真伪暂不在考察之列。

摩西以火形容神。斯宾诺莎先核对其他经句有无抵触，再看希伯来文里「火」还能表达哪些意思。

~~~lean
(∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ a = false ∧ b = false)
~~~

**回译**　按本例的顺序，若有冲突且“火”另有用法，就改读这一处。冲突时若只有别处可另读，就改读别处。恰在有冲突又两边都无可用的另一读法时，悬搁判断。

**范围**　先检查能否少改字面、优先尝试这一处的规则已写进 compareTexts。证明没有独立裁定希伯来文词义，也没有给整部经书规定同一套消歧法。

**编者另设的条件检验**　将两边都找不到别的读法才悬置，改成只要有一边找不到就悬置。

~~~lean
(∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ (a = false ∨ b = false))
~~~

[反例与反证](../arguments/Spinoza.lean#L358)　固定冲突成立，“火”可另读而别处无从改读，按此程序改读“火”。连接词换成析取会要求同一处悬置。

## 「直到但」的地名与五经的编订

### dan

[《神学政治论》VIII，引《创世记》14:14 与《士师记》18:29](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VIII>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L171) · [Lean 第 205 行](../arguments/Spinoza.lean#L205)

> usque ad Dan

一直追到但。

用后出的地名为传世措辞断定年代下限。

~~~lean
∀ d n t : Nat, d < n → n ≤ t → d < t ∧ (∃ s : Nat, s ≤ d ∧ s < t) ∧ ¬ (∀ s, s ≤ t → d < s)
~~~

**回译**　设地名出现于摩西死后，现有措辞不早于命名，则措辞在摩西死后。仍有不晚于摩西死期的年代可供较早材料取用，不能把不晚于现有措辞的年代一律置于摩西死后。

**范围**　用递增的年代编号。地名确指同一城且晚出均待考。未据一个词推出全书首次成文年代或最后编订者。

### infinitive

[《希伯来语语法纲要》V，1677 年《遗著》单编页 17，影印第 714 页](<https://spinozaweb.org/uploads/op.pdf#page=714>) · [正文第 177 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L177) · [Lean 第 215 行](../arguments/Spinoza.lean#L215)

> Nomen est actionis

这是行动的名称。

以行走的不定式为例，作者认为单就这个行动名看没有时间规定。

~~~lean
∀ {A T : Type} (a : A) (t u : T), t ≠ u → (¬ ∃ f : A → T, ∀ i, f a = i) ∧ ∃ g : A × T → T, ∀ i, g (a,i) = i
~~~

**回译**　同一行动能配不同时间，故只凭这个行动名不能还原每次所配的时间。连同时间标记便能还原。

**范围**　多种搭配被当作给定。用成对输入代替具体句法，没有替作者证明整套词类系统。

## 公义、爱邻人和普遍信仰的七项信条

### deeds

[《神学政治论》第十四章，信仰与行为](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XIV>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L187) · [Lean 第 64 行](../arguments/Spinoza.lean#L64)

> quamvis dogmatibus ab aliis fidelibus dissentiat, fidelis tamen est

他虽在教义上与其他信者有别，仍是有信仰的人。

前文限定当事人的行为是好的，并把服从落实到公义和爱邻人。不同信者对共同信条可有不同解释。

~~~lean
∀ {P : Type} (W F D : P → Prop), (∀ p, W p → F p) → ∀ a b, W a → W b → D a → ¬ D b → F a ∧ F b ∧ ¬ (∀ p q, F p → F q → (D p ↔ D q))
~~~

**回译**　若此种善行足以认定信仰，两人具此行为但对一个解释分歧，则两人都可认定为信者，不能要求所有信者对此解释同意。

**范围**　只比较一个容许分歧的解释。两人确有善行且解释不同都是前提。这条单向规则并未取消作者在同章写下的基本信条。

## 提议废法而仍然守法的公民

### repeal

[《神学政治论》第二十章，提请废法的公民](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XX>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L203) · [Lean 第 74 行](../arguments/Spinoza.lean#L74)

> nihil interim contra illius legis praescriptum agit

在这期间，他不做违背该项法律规定的事。

提议废除某法和擅自使其失效有别。公民向有权机关陈述理由，等待裁决期间仍守法。

~~~lean
∀ (A C : Nat → Prop) (r d : Nat), r < d → A r → (∀ t, t < d → C t) → ¬ C d → (∃ t, A t ∧ C t) ∧ (∀ t, ¬ C t → d ≤ t) ∧ ¬ (∀ t, C t)
~~~

**回译**　设提议早于决定，决定前遵行旧规定，决定时已不照旧办。则有人提议时仍遵行旧规定，凡未遵行的时刻都不早于决定，也非永远照旧办。

**范围**　把 d 设为决定时刻，要求此前一向守法，到 d 时行为有变。后来获准废止是这个例子的背景，式中没有表示废法的谓词，作者也没有保证提议成功。没有把论证方式、动机和国家判断哪些言论有害的条件全写进来。

## 众人的力量、国家的自主与和平

### quiet

[《政治论》V.4，拉丁电子本](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L213) · [Lean 第 85 行](../arguments/Spinoza.lean#L85)

> Pax enim non belli privatio, sed virtus est

和平还要求一种德性，仅仅没有战争不足以叫作和平。

恐惧足以使臣民一时放下武器。斯宾诺莎把和平同坚毅以及执行共同决定的恒常意愿联系起来。

~~~lean
∃ A C : Bool → Bool → Prop, (∀ s, ¬ A s true ∧ C s true) ∧ (∀ t, C true t) ∧ ¬ C false false ∧ ¬ A false false
~~~

**回译**　可设两城，在威胁下都不拿武器并且遵行决定。一城去掉威胁仍遵行，另一城不再遵行却也没有拿起武器。

**范围**　用去掉威胁的假想试验检查遵行能否维持。仅凭未反抗或持续遵行的记录，都不能断定人已经有坚毅的德性。

## 君主的议事会与一族一票

### council

[《政治论》VI.25，参 VII.5、9，提呈君主的议案](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 237 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L237) · [Lean 第 301 行](../arguments/Spinoza.lean#L301)

> ea irrita habeatur, quae centum ad minimum suffragia non habuerit

未获至少一百票的意见视为无效。

一族合投一票，内部不能同意便弃权。逐案清点实投的票，够一百票的意见才送交君主。

~~~lean
∀ k n : Nat, (∃ tally : List Nat, tally.length = k ∧ votes tally = n ∧ ∀ m, m ∈ tally → m < 100) ↔ n ≤ 99*k
~~~

**回译**　有 k 项意见、共投 n 票，存在分票使各案全不到一百票，恰在 n 不超过 99k 时。

**范围**　允许一案得零票，只考察复议后最后一轮。总票数是实投票数。能这样分票没有说明议事者会这样做，也没有给原文添上重新表决的程序。

## 贵族政体中议事者和监督者的比例

### fifty

[《政治论》VIII.2，五千名贵族的估算](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 241 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L241) · [Lean 第 222 行](../arguments/Spinoza.lean#L222)

> ex quinquaginta

从五十人中。

斯宾诺莎先假定至少需要百名善于议事者，再假定每五十名谋得职位的人中总能遇到一名不逊于最优秀者。

~~~lean
∀ n : Nat, (∀ k : Nat, n / 50 ≤ k → 100 ≤ k) ↔ 5000 ≤ n
~~~

**回译**　总数 n 每满五十人算一组，余数舍去。任取一个不低于整组数的自然数作为合格人数，它必达一百，当且仅当 n 至少为五千。

**范围**　每满五十人计一名，人数较少时也可能已有一百位杰出者。式中未写合格者不超过总数，但取整组数作最小见证已经不超过总数。真实比例没有在这里得到验证。

### inspectors

[《政治论》VIII.13、22，贵族与监督者的数目](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L243) · [Lean 第 232 行](../arguments/Spinoza.lean#L232)

> ut horum numerus ad numerum multitudinis

如同贵族之数对众人之数。

两项比例各取每五十人至少一名。贵族的人数随民众人数增加，监督者的人数又随贵族人数增加。

~~~lean
∀ m p s : Nat, m ≤ 50*p → p ≤ 50*s → m ≤ 2500*s ∧ ¬ (∀ a b c : Nat, a ≤ 50*b → a ≤ 2500*c → b ≤ 50*c)
~~~

**回译**　若两层下限均满足，则每两千五百人至少有一监督者。总比例和第一层都合格仍不足以保证第二层处处合格。

**范围**　第 13 节说约为一比五十，所防的是贵族太少。第 22 节给监督官写明一比五十。这里将两层都按最低数检验。

## 残存的民主政体章与参与资格

### exclusion

[《政治论》XI.4，妇女能否共同执政](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 251 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L251) · [Lean 第 241 行](../arguments/Spinoza.lean#L241)

> num foeminae ex natura, an ex instituto

是由本性，还是出于制度。

斯宾诺莎从他认定的缺乏男女共同执政的实例，反推妇女的天然能力与权利。这个推论需要能力相当便总会有共同执政的地方。

~~~lean
∃ E : Bool → Prop, ∃ A R : Bool → Nat → Prop, (∀ i j, R i j ↔ E i ∧ A i j) ∧ (∀ i j, ¬ R i j) ∧ E true ∧ ¬ E false ∧ ¬ (∀ i, E i → ∃ j, R i j)
~~~

**回译**　可设两种情形。每一处有男女共同执政当且仅当能力相当且准许参与。两种情形都处处没有共同执政，其中一种能力相当，另一种不相当。能力相当不保证有某处共同执政。

**范围**　在能力相当那一例，各处都不准许参与就足以挡住共同执政。能力不相当那一例，式中没有限定准入。准入是这里另设的检验条件。关于各地历史与女性能力的普称判断仍是斯宾诺莎自己的主张。
