# 斯宾诺莎　逐项对读与反例

[回到本章](../Spinoza.md) · [总目](../README.md) · [定义与证明](../arguments/Spinoza.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 圆的性质、生成的定义与自然研究

### circle

[《知性改进论》§§95–96，圆的性质与近因](<https://la.wikisource.org/wiki/Tractatus_de_intellectus_emendatione,_et_de_via_qua_optime_in_veram_rerum_cognitionem_dirigitur>) · [正文第 33 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L33) · [Lean 第 270 行](../arguments/Spinoza.lean#L270)

> eum esse figuram, quae describitur a linea quacunque, cuius alia extremitas est fixa, alia mobilis

圆是由任一条线段描出的图形，线段一端固定，另一端可动。

斯宾诺莎要求受造之物的定义包括近因。线段一端固定，另一端转动描出圆，这就能说明从圆心到圆周的线段何以全都相等。

~~~lean
∀ d x y : Int, d ≠ 0 → (turnsTo d x y ↔ x*x + y*y = d*d)
~~~

**回译**　在坐标为 x/d、y/d 的有理点上，能由所取的方向参数转到该点，当且仅当其到原点的距离平方为一。

**范围**　这里用非零整数向量的倍角表示转动的方向。反过来，若点在圆上，一般取向量 (x+d,y)，在最左端改取 (0,d)。两种规定选出相同的有理点，定义能否说明所给的性质仍有差别。

## 《简论》中的意见、真信与明晰认识

### union

[《简论》II.23，Janet 法译，1878 年第 114 页](<https://fr.wikisource.org/wiki/Court_Trait%C3%A9/Seconde_partie/Chapitre_XXIII>) · [正文第 47 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L47) · [Lean 第 95 行](../arguments/Spinoza.lean#L95)

> Quand l’âme n’est unie qu’avec le corps et que ce corps vient à périr, elle doit périr elle-même

灵魂若仅同身体结合，这个身体一毁灭，灵魂自己也必毁灭。

身体是灵魂所爱的根据。第一项结论以「仅同身体结合」为条件，第二项又说，若灵魂同不变者结合，它便以不变的方式继续存在。

~~~lean
∃ B E P : Bool → Prop, (∀ i, B i → ¬ E i → P i) ∧ (∀ i, E i → ¬ P i) ∧ (∃ i, B i ∧ P i) ∧ (∃ i, B i ∧ E i) ∧ ¬ (∀ i, B i → P i)
~~~

**回译**　可让仅同身体结合的一例随身体消灭，另与不变者结合的一例不消灭。由同身体结合本身推不出两者同归于尽。

**范围**　两例都设灵魂同身体结合，都以身体消亡为背景。「仅」在这里用不曾同不变者结合来表示。《伦理学》第五部说明心灵中何者永恒，还要考察在永恒相下表达此身本质的观念。

## 《笛卡尔哲学原理》的证明次序与第六条碰撞规则

### rebound

[《依几何学方式证明的笛卡尔哲学原理》IIp30，G I 218](<https://www.iliesi.cnr.it/spinoza/principia/principia_xhtml.html#218>) · [正文第 57 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L57) · [Lean 第 107 行](../arguments/Spinoza.lean#L107)

> neutrum horum casuum locum habeat, continget ergo tertius, nempe quod B paulum impellet A, et ab A repelletur

这两种情形既都不能发生，便有第三种，即 B 稍稍推动 A，自己又被 A 弹回。

A 静止，B 向它运动，两物等大。证明先把 A 不动而 B 完全折回、两物同向等速前进列为两种等量的变化，再用较强的力量引起变化这条公理。

~~~lean
∀ S T R A B : Prop, S ∨ T ∨ R → (S → A) → (T → B) → (¬ A ∧ ¬ B) → R ∧ ¬ S ∧ ¬ T
~~~

**回译**　第一种须静者较强，第二种须来者较强。如二者皆不占优且三种情形穷尽，便只余第三种。

**范围**　三种结果已列尽、双方的力相等，都是这里的前提。由两物等大怎样比较运动物体的力与静止物体的抵抗力，还要另加说明。结论只说「稍稍」推动。

## 实体、属性与有限样态的原因

### boundedVariation

[致迈耶，通行第 12 信，所链拉丁本 XXIX §§12–13](<https://la.wikisource.org/wiki/Epistolae_(Benedictus_de_Spinoza)>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L81) · [Lean 第 118 行](../arguments/Spinoza.lean#L118)

> maximum nempe A B, minimum vero C D

最大为 AB，最小为 CD。

不同心的两圆之间，所夹空间有最宽处和最窄处。即使只考察其中很小的一段，宽窄的差别也无法用一个数穷尽。

~~~lean
(∀ i : Nat, 0 < i+1 ∧ i+1 < i+2) ∧ (∀ i j : Nat, i < j ↔ (i+1)*(j+2) < (j+1)*(i+2))
~~~

**回译**　取自然数 i，对应分数 (i+1)/(i+2)。各项都在零与一之间。两项交叉相乘，便看出编号较大的那项严格较大。

**范围**　给这一列分数加上零和一，便同时有最小值、最大值和无穷多个不同的量。分数是另举的例子。信中用来说明差别列不尽的根据，是两个异心圆所夹空间本身的性质。

## 部分的更替、个体的形式与知觉

### replacement

[《伦理学》IIp13 后物理插论，引理 4](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1895>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L123) · [Lean 第 21 行](../arguments/Spinoza.lean#L21)

> quaedam corpora segregentur, et simul totidem alia ejusdem naturae eorum loco succedant, retinebit Individuum suam naturam

有些物体分离，同时由同数、同性质的另一些物体接替，个体便保持自己的本性。

引理把复合个体的形式归于各部分的结合。新部分接替原有部分，结合的方式仍可以保存。接连用两次引理，就能考察起初的部分都换过的情形。

~~~lean
∃ (A B C : Bool → Nat) (R : Nat → Nat → Prop), A false ≠ B false ∧ A true = B true ∧ B false = C false ∧ B true ≠ C true ∧ (∀ i j, A i ≠ C j) ∧ R (A false) (A true) ∧ ¬ R (A true) (A false) ∧ (∀ i j, (R (A i) (A j) ↔ R (B i) (B j)) ∧ (R (B i) (B j) ↔ R (C i) (C j)))
~~~

**回译**　两个位置先换第一个、再换第二个，首尾没有同一件材料。初态有一条反向不成立的联系，逐步替换时每对位置间的联系都保留。

**范围**　这里以两个位置之间有方向的联系表示结合，原文讲的是各物体以一定方式相互传递运动。新旧物体同性质这一条件没有单列。

### blood

[致奥尔登堡，通行第 32 信，所链拉丁本 XV §§3–5](<https://la.wikisource.org/wiki/Epistolae_(Benedictus_de_Spinoza)>) · [正文第 127 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L127) · [Lean 第 128 行](../arguments/Spinoza.lean#L128)

> vermiculum in sanguine vivere

设想有一条小虫生活在血液里。

小虫能分辨血液中的微粒，看清它们相遇时怎样弹回、传递运动。血还从外面接受运动，也把运动传给外物。

~~~lean
∃ F : Nat → Nat → Nat → Nat × Nat, (∀ x y z, (F x y z).1 = y) ∧ (∀ x y, (F x y 0).1 + (F x y 0).2 = x+y) ∧ (∀ x y, (F x y 1).1 + (F x y 1).2 > x+y) ∧ ¬ (∃ g : Nat → Nat → Nat × Nat, ∀ x y z, g x y = F x y z)
~~~

**回译**　可以给出这样的变化规则。第一粒子总收取第二粒子原有的量。外部输入为零时两者的总量不变，输入为一时总量增加。没有只取两个原有量作输入的函数能在所有外部输入下重现两粒子变化后的量。

**范围**　这里另设两粒子的数值变化。小虫所见的内部传递保持不变，两个粒子的总量变化却还要看外部输入。信里正由血液同外物的联系说到血液本身也是部分。

## 飞马的想象、暂缓判断和意志的均衡

### child

[《伦理学》IIp49 附释，G II 134](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#134>) · [正文第 141 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L141) · [Lean 第 143 行](../arguments/Spinoza.lean#L143)

> nec de ejus existentia poterit dubitare, quamvis de eadem non sit certus

他无从怀疑那匹马存在，尽管他并不确信它存在。

孩子只想象着马，此外什么也没觉察，因而把马当作在场。所链电子本一开始便写有翼的马。1677 年《遗著》印页 90 初次说到孩子时只写马，后文才说到翅膀。

~~~lean
∃ P D C : Bool → Prop, (∀ i, C i → ¬ D i) ∧ (∃ i, P i ∧ ¬ D i ∧ ¬ C i) ∧ (∃ i, P i ∧ C i) ∧ ¬ (∀ i, ¬ D i → C i)
~~~

**回译**　可以让两例都把某物看作在场，一例确信，一例既未怀疑也未确信。即便确信总能排除怀疑，仍无法从没有怀疑推出确信。

**范围**　P 表示把某物看作在场。孩子给出了既未怀疑也未确信的那一例。另一例是为比较另设的。

### ownJudgment

[《形而上学思想》II.12，G I 277–278，布里丹的驴](<https://www.iliesi.cnr.it/spinoza/cogitata/cogitata_xhtml.html#277>) · [正文第 145 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L145) · [Lean 第 254 行](../arguments/Spinoza.lean#L254)

> exemplo asinae Buridani

借布里丹的母驴这个例子。

附书说，心灵凭自己思维的本性就能肯定和否定。若换上处于均衡中的人，竟也得出他会因饥渴而死的结论，附书便嘲讽说，该把他当成最不像样的驴。

~~~lean
∃ (O : Bool → Nat × Nat) (f : Bool → Bool), (∀ i, O i = (1,1)) ∧ (∀ i, f (!i) = !(f i)) ∧ ¬ ∃ g : Nat × Nat → Bool, ∀ i, f i = g (O i)
~~~

**回译**　外面的两项在两种情形下都一样。另给两种不同的内在条件，令它们对调时选择也对调。这样就无法只从外在两项推出所作的选择。

**范围**　内在差别是这里添的。附书说到意志，还要求这种思想活动单以心灵为原因。迈耶的序和斯宾诺莎第 21 信末段提醒读者，他本人对自由意志另有看法。

### balance

[《伦理学》IIp49 附释，答第四项质疑，G II 135](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#135>) · [正文第 147 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L147) · [Lean 第 154 行](../arguments/Spinoza.lean#L154)

> nihil aliud percipit, quam sitim, et famem, talem cibum, et talem potum, qui aeque ab eo distant

他只觉察到渴、饿以及与自己等距的这种食物和这种饮料。

回答第四项反驳时，斯宾诺莎接受了对方所说的后果。只觉察到这些东西、处在这样的均衡中，此人会因饥渴而死。

~~~lean
∀ {X : Type} (σ : X → X) (x : X), σ x = x → (¬ ∃ f : X → Bool, ∀ u, f (σ u) = !(f u)) ∧ (∃ g : X → Option Bool, g x = none ∧ ∀ u, g (σ u) = (g u).map Bool.not)
~~~

**回译**　若交换两项不改状态，就不会有在每一状态都二选一并随交换而对调的函数。容许无选择，则有保持这种对称的答法。

**范围**　这里把均衡理解为互换两项而整个状态不变，又要求选择随它们对调。食物和饮料同饥饿和口渴各有关系，等距还不足以说明能这样互换。例子也没有涉及均衡怎样持续到死亡。

## 努力、欲望和别人带来的喜悲

### externalLimit

[《伦理学》IIIp8，Gebhardt II 147](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3459>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L155) · [Lean 第 6 行](../arguments/Spinoza.lean#L6)

> Conatus, quo unaquaeque res in suo esse perseverare conatur, nullum tempus finitum, sed indefinitum involvit

每一物竭力保持自身存在的努力，所包含的时间没有规定的有限期限，是不定的。

若单凭使这件东西存在的力量就能定下它消亡的期限，那么到了那时，仅凭同一力量，这件东西就该毁灭。命题 4 已将毁灭一物的原因归于外因。

~~~lean
∀ A D : Nat → Prop, A 0 → (∀ t, A t → ¬ D t → A (t + 1)) → ∀ n, (∀ t, t < n → ¬ D t) → A n
~~~

**回译**　固定同一物。若它起初存在，在任一步存在而未遭外因毁灭就能延续到下一步，那么任给一步，只要在此以前没有一次遭外因毁灭，它在这一步就仍存在。

**范围**　按证明后半的 eadem potentia 读，同一力量维持同一物。用离散的步数表示所考察的时长。前半从假定内在期限推出自毁的反证见正文。

**编者另设的条件检验**　去掉在所考察的时段内没有外因毁灭此物这一项。

~~~lean
∀ A D : Nat → Prop, A 0 → (∀ t, A t → ¬ D t → A (t + 1)) → ∀ n, A n
~~~

[反例与反证](../arguments/Spinoza.lean#L365)　起初此物在，从起初到第一步之间有外因将它毁灭，此后一直不在。它仍满足每步的条件，删改后的结论到第一步就已不成立。

### priorAffect

[《伦理学》IIIp27 及证明末句](<https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3884>) · [正文第 163 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L163) · [Lean 第 167 行](../arguments/Spinoza.lean#L167)

> Ex eo, quod rem nobis similem, et quam nullo affectu prosecuti sumus, aliquo affectu affici imaginamur, eo ipso simili affectu afficimur

我们想象与自己相似、先前未对之有任何情感的事物受到某种情感的触动，自己就受到相似情感的触动。

命题 27 讲情感的模仿，证明末句回引命题 23。若先前已经恨对方，就这一关系而言，想象他的喜悲会使自己生起相反的情感。

~~~lean
∃ (P H : Bool → Prop) (O M : Bool → Bool), (∀ x, H x → P x) ∧ (∀ x, ¬ P x → M x = O x) ∧ (∀ x, H x → M x = !(O x)) ∧ (∃ x, ¬ P x) ∧ (∃ x, H x) ∧ ¬ (∀ x, M x = O x)
~~~

**回译**　可以给出两例。恨属于先前已有的情感。没有先行情感时喜悲同向，已有恨时反向，因而并非处处同向。

**范围**　这里只比较喜悲的方向。先前已有畏惧、妒忌或几种情感交织的情形，原命题中「未有任何情感」一语也已排除。

### privation

[答布莱恩贝赫，通行第 21 信，Saisset 法译 XVIII](<https://fr.wikisource.org/wiki/Lettres_(Spinoza)/XVIII._Spinoza_%C3%A0_Blyenbergh>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L171) · [Lean 第 186 行](../arguments/Spinoza.lean#L186)

> en comparant son état actuel avec son état passé

把他现在的状况同过去的相比。

失明者同看得见的旁人相比，或同从前的自己相比，我们便以为视力本属于他。若依当下神的决定，说他看不见就像说石头看不见，只表示否定。

~~~lean
∀ {X : Type} (V : X → Prop) (x y z : X), ¬ V x → V y → ¬ V z → deprived V y x ∧ ¬ deprived V z x ∧ ¬ ∃ P : X → Prop, ∀ s, P x ↔ deprived V s x
~~~

**回译**　失明者现在看不见，过去看得见，石头也看不见。把欠缺暂定为「所比者有、眼下没有」，同从前相比就有欠缺，同石头相比则没有。单凭现在的状况不能兼顾两次比较。

**范围**　石头在信中用于说明单纯否定，这里把它移作比较项。斯宾诺莎谈欠缺还有一步，比较使我们以为这种能力本应属于这件东西的本性。

## 迷信的由来和先知的确信

### propheticSigns

[《神学政治论》第二章，先知确信与记号的差异](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_II>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L199) · [Lean 第 333 行](../arguments/Spinoza.lean#L333)

> signum, quod unum Prophetam certum redderet de sua Prophetiâ, alium, qui aliis esset imbutus opinionibus, minime convincere posset

使一位先知确信自己预言的记号，可能全然说服不了另一位抱有不同见解的先知。

先知借记号所得的是道德的确信。记号要能说服这位先知，就须照顾他的见解和理解力。

~~~lean
∀ {P S : Type} (A : P → S → Prop) (p q : P) (s : S), A p s → ¬ A q s → (¬ ∃ F : S → Prop, ∀ i t, A i t ↔ F t) ∧ ∀ b : Bool, ∃ R : Bool → Bool → Prop, R false false ∧ ¬ R true false ∧ (∀ i, ∃ t, R i t) ∧ ((∃ t, ∀ i, R i t) ↔ b = true)
~~~

**回译**　若同一记号使甲确信却说服不了乙，就无法只凭记号判定效力。另造两组例子，每组两人、两种记号。第一种都只对甲有效。第二种可以只对乙有效，也可以对双方都有效。

**范围**　两组新例都给每人配了能说服他的记号。原章容许有时无须另求记号。耶利米预告耶路撒冷毁灭时，已有律法和别的先知为证。

## 奇迹的记述与自然的秩序

### miracle

[《神学政治论》VI，奇迹相对于人的意见](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VI>) · [正文第 215 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L215) · [Lean 第 196 行](../arguments/Spinoza.lean#L196)

> nomen miraculi non nisi respective ad hominum opiniones posse intelligi

奇迹这个名称只能就人的见解来理解。

我们无法借熟悉的事例说明某件事的自然原因，或至少记述、讲述此事的人做不到，就会把它叫作奇迹。

~~~lean
∃ (C : Nat → Prop) (E : Bool → Nat → Prop), (∃ c, C c) ∧ (∀ i c, E i c → C c) ∧ ¬ (∃ c, E false c) ∧ (∃ c, E true c)
~~~

**回译**　至少有一个自然原因。只把指出真因的说明算作解释时，一人给不出解释，另一人却能。

**范围**　这里另设有两位解释者，只把指出了真实自然原因的说明列为有效解释。原文特别说到用惯见的另一个事例来说明，式子略去了这层限定。

## 经文的语言、受众和成书经过

### fire

[《神学政治论》第七章，摩西所说的火](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VII>) · [正文第 225 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L225) · [Lean 第 53 行](../arguments/Spinoza.lean#L53)

> De solo enim sensu orationum, non autem de earum veritate laboramus

此时考察的是语句的意思，其真伪暂不在考察之列。

摩西又说神不同于任何可见物。斯宾诺莎于是查「火」在希伯来文中的用法，从《约伯记》31:12 找到根据，把它读作怒气或嫉妒。

~~~lean
(∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ a = false ∧ b = false)
~~~

**回译**　按本例的顺序，若有冲突且“火”另有用法，就改读这一处。冲突时若只有别处可另读，就改读别处。恰在有冲突又两边都无可用的另一读法时，悬搁判断。

**范围**　为了尽量少改字面，先看「火」能否另读。这项次序已写进 compareTexts。要从各种可能中选定摩西这几句的读法，仍须找到实际词例。

**编者另设的条件检验**　将两边都找不到别的读法才悬置，改成只要有一边找不到就悬置。

~~~lean
(∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ (a = false ∨ b = false))
~~~

[反例与反证](../arguments/Spinoza.lean#L358)　固定冲突成立，“火”可另读而别处无从改读，按此程序改读“火”。连接词换成析取会要求同一处悬置。

## 五经和史书的写作与编订

### dan

[《神学政治论》VIII，引《创世记》14:14 与《士师记》18:29](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_VIII>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L231) · [Lean 第 205 行](../arguments/Spinoza.lean#L205)

> Abrahamus persecutus est hostes usque ad Dan

亚伯拉罕追赶敌人，一直追到但。

斯宾诺莎据《士师记》18:29 说，这座城在约书亚死后很久才得此名。他用晚出的地名来判定《创世记》这一处措辞的年代。

~~~lean
∀ d n t : Nat, d < n → n ≤ t → d < t ∧ (∃ s : Nat, s ≤ d ∧ s < t) ∧ ¬ (∀ s, s ≤ t → d < s)
~~~

**回译**　设摩西去世在 d，命名在 n，现有措辞形成于 t。若 d 早于 n，t 又不早于 n，现有措辞便在摩西死后。较早材料的年代仍可以取 d 或更早。

**范围**　年代按先后递增。这里假定两处所指是同一城，命名确实在后。给较早的年代留有余地，不能证明此时已有一份写成的材料。

## 希伯来语的词类、使徒书信与经书的流传

### infinitive

[《希伯来语语法纲要》V，1677 年《遗著》单编页 17，影印第 714 页](<https://spinozaweb.org/uploads/op.pdf#page=714>) · [正文第 241 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L241) · [Lean 第 215 行](../arguments/Spinoza.lean#L215)

> ambulare Nomen est actionis, quæ nullam ad tempus relationem habet

「行走」是行动的名称，这行动同时间并无任何关联。

斯宾诺莎用拉丁语 ambulare 对译希伯来语的不定式。接着加上 hodie、cras，才分别说出是今天走、明天走。

~~~lean
∀ {A T : Type} (a : A) (t u : T), t ≠ u → (¬ ∃ f : A → T, ∀ i, f a = i) ∧ ∃ g : A × T → T, ∀ i, g (a,i) = i
~~~

**回译**　同一行动能配不同时间，故只凭这个行动名不能还原每次所配的时间。连同时间标记便能还原。

**范围**　可配两个不同的时间是这里的前提。把行动和时间成对列出，取出后一项就能读出时间。具体怎样修饰行动名，还得看作者紧接着举的副词。

## 公义、爱邻人和普遍信仰的七项信条

### deeds

[《神学政治论》第十四章，信仰与行为](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XIV>) · [正文第 255 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L255) · [Lean 第 64 行](../arguments/Spinoza.lean#L64)

> si opera bona sunt, quamvis dogmatibus ab aliis fidelibus dissentiat, fidelis tamen est

只要行为良善，即使在教义上同其他信者有分歧，仍是有信仰的人。

斯宾诺莎用公义、爱邻人的行为说明服从。譬如信者解释神怎样统摄万物，所持见解可以有别，条件是各人的解释仍容许他服从神。

~~~lean
∀ {P : Type} (W F D : P → Prop), (∀ p, W p → F p) → ∀ a b, W a → W b → D a → ¬ D b → F a ∧ F b ∧ ¬ (∀ p q, F p → F q → (D p ↔ D q))
~~~

**回译**　给定善行足以表明信仰，若两人都有善行，却只有一人接受某项解释，那么两人都有信仰，信者中也就有对这项解释意见不一的。

**范围**　所举两人的行为和分歧是前提。要看哪一种歧见同服从相容，仍要读同章列出的七项信条及各自的理由。

## 在自由的国家里说出自己的见解

### repeal

[《神学政治论》第二十章，提请废法的公民](<https://la.wikisource.org/wiki/Tractatus_theologico-politicus/Caput_XX>) · [正文第 275 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L275) · [Lean 第 74 行](../arguments/Spinoza.lean#L74)

> nihil interim contra illius legis praescriptum agit

在这期间，他不做违背该项法律规定的事。

公民论证某法违背健全理性，提议废止，交由最高权力裁决。在此期间，他做的事仍合乎这条法律。斯宾诺莎因此称他有功于国家。

~~~lean
∀ {T : Type} (A P C : T → Prop), (∃ t, A t ∧ P t) → (∀ t, P t → C t) → ∃ t, A t ∧ P t ∧ C t
~~~

**回译**　若公民在某一时刻提请废除一项法律，当时尚待裁决，而他在这段待决期间始终遵守这项法律，就有一个待决时刻，他提出废法意见，同时遵守该法。

**范围**　interim 所指期间在此包括提交意见之时。证明只取这两件事的并行。斯宾诺莎还论及陈述理由、交付裁决和公民的用意。

## 众人的力量、国家的自主与和平

### quiet

[《政治论》V.4，拉丁电子本](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L287) · [Lean 第 84 行](../arguments/Spinoza.lean#L84)

> Pax enim non belli privatio, sed virtus est, quae ex animi fortitudine oritur

和平不是没有战争，而是出于心灵坚毅的德性。

臣民吓得不敢拿起武器，斯宾诺莎只说那里没有战争。紧接着他又解释服从，始终愿意去做国家共同决定应当做的事。

~~~lean
∀ {C : Type} (W P F : C → Prop), (∀ c, P c → F c) → (∃ c, W c ∧ ¬ F c) → (∃ c, W c ∧ ¬ P c) ∧ ¬ (∀ c, W c → P c)
~~~

**回译**　若和平须出于心灵的坚毅，且有一城虽无战争却缺少这种坚毅，就有无战争而未得和平的城，也就不能从无战争一概推出和平。

**范围**　原段说民众因恐惧而未拿起武器，宜称其无战争。证明把缺少和平所需的坚毅单列为条件，单说害怕并没有给出这一项。

## 君主的议事会与一族一票

### council

[《政治论》VI.25，参 VII.5、9，提呈君主的议案](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 313 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L313) · [Lean 第 301 行](../arguments/Spinoza.lean#L301)

> ea irrita habeatur, quae centum ad minimum suffragia non habuerit

未获至少一百票的意见视为无效。

一族只有一票，族内未能议定就弃权。最后全体到齐计票，恰好一百票便可上呈。

~~~lean
∀ k n : Nat, (∃ tally : List Nat, tally.length = k ∧ votes tally = n ∧ ∀ m, m ∈ tally → m < 100) ↔ n ≤ 99*k
~~~

**回译**　有 k 项意见，共投 n 票。若各案全落选，最多合计 99k 票。反过来，只要不超过 99k，就能逐案至多分九十九票，分完后仍无一案入选。

**范围**　两案共一百九十八票，可以各得九十九。一百九十九票至少有一案能上呈。这里算的是已经投出的票，容许一案零票。族内能否议定和国王最终选择哪一案，还要看前后两步。

## 贵族政体中议事者和监督者的比例

### fifty

[《政治论》VIII.2，五千名贵族的估算](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 319 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L319) · [Lean 第 222 行](../arguments/Spinoza.lean#L222)

> ex quinquaginta, qui honores ambiunt, eosque adipiscuntur, unus semper reperiatur optimis non inferior

在五十个谋求并取得职位的人中，总能找到一个不逊于最优秀者。

先假定中等国家有一百位优秀议事者就够了。若只用一百人，又由他们补选继任者，儿子亲族相继得职，真正善于谋划者可能只剩两三人。为保有一百名能手，斯宾诺莎另作了上面这个假定。

~~~lean
∀ n : Nat, (∀ k : Nat, n / 50 ≤ k → 100 ≤ k) ↔ 5000 ≤ n
~~~

**回译**　总数 n 每满五十人算一组，余数舍去。任取一个不低于整组数的自然数作为合格人数，它必达一百，当且仅当 n 至少为五千。

**范围**　四千九百九十九人里也可能有一百名能手，按每满五十人至少有一名的保证却只能算到九十九名。这个算法所据的是每次都有的保证。若只知道长期平均比例，就不能这样推算一次选出的能手人数。

### inspectors

[《政治论》VIII.13、22，贵族与监督者的数目](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 321 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L321) · [Lean 第 232 行](../arguments/Spinoza.lean#L232)

> Syndicorum numerus ad Patriciorum numerum debet esse, ut horum numerus ad numerum multitudinis

监督官人数同贵族人数之比，应如贵族人数同民众人数之比。

第 13 节担心贵族人数太少，要求随民众人数增加而增额。第 22 节据此规定监督官应有多少人。

~~~lean
∀ m p s : Nat, m ≤ 50*p → p ≤ 50*s → m ≤ 2500*s ∧ ¬ (∀ a b c : Nat, a ≤ 50*b → a ≤ 2500*c → b ≤ 50*c)
~~~

**回译**　两层比例各取每五十人至少一名，合起来每两千五百名民众至少有一名监督官。若民众两千五百、贵族五十一、监督官一名，贵族对民众、监督官对民众的比例都够了，监督官对贵族的比例仍然不够。

**范围**　第 13 节说约一比五十，第 22 节写一比五十。按下限来算是这里的读法，所得总比例须以两层下限都满足为前提。

## 残存的民主政体章与参与资格

### exclusion

[《政治论》XI.4，妇女能否共同执政](<https://la.wikisource.org/wiki/Tractatus_Politicus>) · [正文第 335 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Spinoza.md?plain=1#L335) · [Lean 第 241 行](../arguments/Spinoza.lean#L241)

> num foeminae ex natura, an ex instituto sub potestate virorum sint?

妇女受男子支配，究竟出于自然还是制度？

斯宾诺莎认为，若两性在坚毅和才智上天生相当，在众多彼此相异的民族中，应有男女共治之例，也应有妇女治理男子、把男子教养得才智较弱的地方。

~~~lean
∃ E : Bool → Prop, ∃ A R : Bool → Nat → Prop, (∀ i j, R i j ↔ E i ∧ A i j) ∧ (∀ i j, ¬ R i j) ∧ E true ∧ ¬ E false ∧ ¬ (∀ i, E i → ∃ j, R i j)
~~~

**回译**　设某地出现男女共治恰须既有相当的能力又有参与机会。可举两例，处处都未共治，一例能力相当，一例能力不相当。由能力相当未必能推出总有一处共治。

**范围**　在能力相当的一例，让各地始终都缺少参与机会就够了。参与机会是这里另设的条件。这个例子只检验关于共治的一步，未处理教养对才智的影响和妇女治理男子的另一项预期。
