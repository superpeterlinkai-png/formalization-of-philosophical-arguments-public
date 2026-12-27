# 莱布尼茨　逐项对读与反例

[回到本章](../Leibniz.md) · [总目](../README.md) · [定义与证明](../arguments/Leibniz.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 从运动的证明到构成概念的条件

### wheel

[《论认识、真理和观念的沉思》，1684 年，轮子例](<https://la.wikisource.org/wiki/Meditationes_de_cognitione%2C_veritate_et_ideis>) · [正文第 39 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L39) · [Lean 第 5 行](../arguments/Leibniz.lean#L5)

> rotam aliquam celerrimo motu rotari

假定有一个轮子以最快的运动旋转。

莱布尼茨假定轮缘的一枚钉子已在作最快运动。把半径向外延长，转过同一圈，伸出的端点比钉子运动得更快。

~~~lean
∀ {M : Type} (R : M → M → Prop), (∀ x, ∃ y, R y x) → ¬ ∃ x, ∀ y, ¬ R y x
~~~

**回译**　若任取候选运动均能指出一个更快的运动，就不存在没有其他运动更快的候选。

**范围**　公式把总能延长而且更快写成前提。没有替轮子建立物理学模型，也没有否认在受限制的比较域中会有最大速度。

**编者另设的条件检验**　把每个候选都有更快的运动，读成存在一个运动比一切运动都快。

~~~lean
∀ {M : Type} (R : M → M → Prop), (∀ x, ∃ y, R y x) → ∃ y, ∀ x, R y x
~~~

[反例与反证](../arguments/Leibniz.lean#L287)　按自然数的严格大小关系记速度。任何值加一都超过原值。若有一个数超过全部候选，它还得超过自己。

### perfections

[1676 年《最完满者存在》，A VI.3，N.81，第 578–579 页](<https://www.uni-muenster.de/Leibniz/DatenVI3/A_VI_3.pdf#page=610>) · [正文第 41 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L41) · [Lean 第 91 行](../arguments/Leibniz.lean#L91)

> non posse demonstrari sine resolutione

不经分析便不能证明。

将两种完善性视作简单、绝对、肯定的性质以后，莱布尼茨分别检验它们的不相容能否自明或经分析而得。

~~~lean
∀ N S P R : Prop, (N → S ∨ P) → ¬ S → (P → R) → ¬ R → ¬ N
~~~

**回译**　不相容若必然，便自明或可证。若不自明、证明须分析且不能分析，便排除了这种必然性。

**范围**　自明或可证的穷尽性、证明须分析以及不可分析都须辩护。未从排除必然冲突直接得出有一个现实存在者。

### pairwise

[同篇第 578 页第 21–22 行，括注](<https://www.uni-muenster.de/Leibniz/DatenVI3/A_VI_3.pdf#page=610>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L43) · [Lean 第 97 行](../arguments/Leibniz.lean#L97)

> idemque est si plures assumantur simul

同时取多项也一样。

手稿括注要求把同一论证推广到同时选取多项。三种规定可以各与另一种相容，放在一处却没有共同实例。

~~~lean
∃ R : Fin 3 → Fin 3 → Prop, (∀ i j, ∃ a, R i a ∧ R j a) ∧ ¬ (∃ a, ∀ i, R i a)
~~~

**回译**　在三个对象上可有三条性质，每两条都有共同实例，却没有一物满足全部三条。

**范围**　所造性质各排除一个对象，并非作者定义的纯粹肯定的完善性。反例只针对把原论证缩成两两相容的读法。

## 特征数草稿上的几次改算

### rationalAnimal

[1679 年 4 月，《演算原理》收尾，A VI.4，N.57，第 205 页，数值参 N.56 第 182 页](<https://www.uni-muenster.de/Leibniz/DatenVI4/VI4a1.pdf#page=205>) · [正文第 53 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L53) · [Lean 第 68 行](../arguments/Leibniz.lean#L68)

> Imo est paralogismus

不，原来这里有个误推。

1679 年草稿以二写动物，三写有理性者，人取六。二和三能共同整除六，二者却不能彼此整除。

~~~lean
(2 : Nat) ∣ 6 ∧ (3 : Nat) ∣ 6 ∧ ¬ (2 : Nat) ∣ 3 ∧ ¬ (3 : Nat) ∣ 2 ∧ ¬ (∀ x y z : Nat, 0 < z → x ∣ z → y ∣ z → x ∣ y ∨ y ∣ x)
~~~

**回译**　二与三都整除六，却互不整除。即使有共同的正倍数，也推不出两数中的一个整除另一个。

**范围**　六所标志的人的概念在此充当共同实例的根据。随意写一个公倍数未必就有可实现的概念。

### signs

[《推论演算》，A VI.4，N.60，第 225–226 页](<https://www.uni-muenster.de/Leibniz/DatenVI4/VI4a1.pdf#page=225>) · [正文第 55 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L55) · [Lean 第 81 行](../arguments/Leibniz.lean#L81)

> scripsissemus absurdum

我们就会写出荒谬的东西。

同一数对先用于诊断相反标志的冲突，下一页又演示分别整除。必须同时核查两项。

~~~lean
contains (130,35) (13,5) ∧ contains (130,35) (10,7) ∧ clash (130,35) ∧ ¬ (∀ x y z, contains x y → contains x z → ¬ clash x)
~~~

**回译**　一百三十与三十五这对数，逐位可由给出的两对数整除，自身两侧却同有因子五。逐位包含不能保证没有冲突。

**范围**　第二坐标保存负标志的绝对值。五表示一个在一边被肯定而在另一边被否定的成分。不能据此把“人”本身判作不可能。

## 物体的运动与力的量度

### meeting

[《论动力学》第二篇，质量三、二的相遇例，GM VI 第 219 页](<https://fr.wikisource.org/wiki/Essay_de_dynamique_sur_les_lois_du_mouvement>) · [正文第 71 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L71) · [Lean 第 133 行](../arguments/Leibniz.lean#L133)

> A de masse 3 vistesse 2, et B de masse 2 vistesse 3

A 的质量三、速率二，B 的质量二、速率三。

作者让相向的两体在碰撞过程中彼此停住，再比较它们各能完成的外在效果。

~~~lean
3*2 = (2*3 : Nat) ∧ 3*2^2 = (12 : Nat) ∧ 2*3^2 = (18 : Nat) ∧ ¬ ∃ f : Nat → Nat, ∀ m v : Nat, f (m*v) = m*v^2
~~~

**回译**　质量乘速率相等，质量乘速率平方分别为十二与十八。不存在把前一个数单独作为输入就始终还原后一个数的函数。

**范围**　两式都只取大小。完整的弹性、停住的过程、力的转移和守恒需要其他条件。

### transport

[同篇，运送一百磅到一法里外的例子，GM VI 第 221 页](<https://fr.wikisource.org/wiki/Essay_de_dynamique_sur_les_lois_du_mouvement>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L73) · [Lean 第 143 行](../arguments/Leibniz.lean#L143)

> l’action du premier est double de celle du second

第一人的作用量是第二人的两倍。

运送同一负荷经同一段路，以一小时或两小时完成，作者要求计入完成的快慢。

~~~lean
∀ m d : Nat, m > 0 → d > 0 → action m d 2 = 2 * action m d 1 ∧ action m d 1 < action m d 2
~~~

**回译**　负荷和距离为正，以慢速为一、快速为二，按负荷乘距离再乘速率，快者恰为慢者两倍且严格较大。

**范围**　按匀速算所说的 action motrice。没有把这个译名直接等同于任一现行力学量。

## 磨坊、浪声与城的诸种面貌

### waves

[《人类理智新论》序，Janet 第一卷，海声](<https://fr.wikisource.org/wiki/%C5%92uvres_philosophiques_de_Leibniz,_Alcan,_1900/Nouveaux_essais_sur_l%E2%80%99entendement_humain/Pr%C3%A9face>) · [正文第 83 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L83) · [Lean 第 14 行](../arguments/Leibniz.lean#L14)

> cent mille riens ne sauraient faire quelque chose

十万个无也合不出一个有来。

作者要由海的轰鸣回到每一小浪所给的微弱知觉。“全部为零”和“其中一项为零”的推理力量不同。

~~~lean
∀ a b : Nat, 0 < a + b → (0 < a ∨ 0 < b) ∧ (a + b ≠ b → 0 < a) ∧ (a + b ≠ a → 0 < b) ∧ (∃ x y : Nat, 0 < x + y ∧ x = 0)
~~~

**回译**　两个非负整数之和为正，至少一个为正。若逐项撤掉时总和各有变化，就各自为正。仍有总和为正、其中一项为零的例子。

**范围**　只用两个可相加的量检验从总声到各个贡献的推理。人的知觉如何综合、每浪是否都影响了身体以及是否被注意，都不能从加法取得。

## 贝尔问，灵魂为何不一直快乐下去

### tendency

[答贝尔《历史批判辞典》第二版“罗拉里乌斯”条，比较原子和灵魂](<https://fr.wikisource.org/wiki/R%C3%A9plique_aux_r%C3%A9flexions_contenues_dans_la_seconde_%C3%A9dition_du_Dictionnaire_critique_de_M._Bayle,_article_Rorarius_sur_le_syst%C3%A8me_de_l%E2%80%99harmonie_pr%C3%A9%C3%A9tablie>) · [正文第 110 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L110) · [Lean 第 112 行](../arguments/Leibniz.lean#L112)

> une tendance composée

一种含有多重趋向的倾向。

贝尔以原子的惯性比拟心灵。莱布尼茨把当下的倾向说成复合的，眼前同样感到愉快，心灵的其余状态和趋向仍可不同。

~~~lean
∃ (F : Bool × Bool → Bool × Bool) (x y : Bool × Bool), x.1 = y.1 ∧ (F x).1 ≠ (F y).1 ∧ F (F x) = x ∧ F (F y) = y ∧ ¬ ∃ g : Bool → Bool, ∀ s, g s.1 = (F s).1
~~~

**回译**　两状态的显相相同，按同一规律推进一次后显相相反，再推进一次各自复原。只凭显相不能总预测下一显相。

**范围**　第二坐标代替未明说的趋向，两步复原是示例构造。没有把灵魂拆成部分，也没有证明前定和谐。

### bearers

[《论普遍精神的学说》，Janet 第一卷第 688–689 页，异议及其条件](<https://fr.wikisource.org/wiki/Consid%C3%A9rations_sur_la_doctrine_d%E2%80%99un_esprit_universel>) · [正文第 112 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L112) · [Lean 第 124 行](../arguments/Leibniz.lean#L124)

> tout le contraire dans un autre

在另一个人那里想的恰好相反。

莱布尼茨反问，若思想的实体只有一个，何以两人能持相反的信念。保留信念发生的场合后，便能检查把信念只归于所依实体所需的附加条件。

~~~lean
∃ (S : Bool → Nat) (B : Bool → Prop), S false = S true ∧ B true ∧ ¬ B false ∧ ¬ ∃ P : Nat → Prop, ∀ i, B i ↔ P (S i)
~~~

**回译**　两个位置可同属一个实体，只有一处持某信念。要从一个只看实体的谓词恢复这两处的信念就办不到。

**范围**　否定一处持有该信念弱于肯定其反面。保留个别样式的索引，是检查异议的答法，不能据此判定两位作者已经和解。

## 动物、物质和连续

### organism

[《单子论》§§64–67](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>) · [正文第 116 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L116) · [Lean 第 27 行](../arguments/Leibniz.lean#L27)

> sont encore machines dans leurs moindres parties jusqu’à l’infini

自然的机器在最细小的部分里仍是机器，如此直到无穷。

自然机器同人工机器的区别被用来说明有机体的内部构成。单子的无部分说的是另一种对象。

~~~lean
∀ {X : Type} (P : X → X → Prop) (L : X → Prop), (∀ u, L u → ∃ v, P v u ∧ L v) → ∀ x, L x → ∀ n : Nat, ∃ z, L z ∧ Descent P L x n z
~~~

**回译**　若每个有机体都有一个也是有机体的组成者，从一个给定的有机体可沿这关系走任意给定的有限步，终点仍是有机体。

**范围**　把部分中有机器收窄成可逐步选出一个继续下行的环节。Descent 本身容许重复经过同一对象，要排除循环还需真部分关系的条件。有限步归纳没有证明物质实际无穷分割的整套主张。

## 位置的同一与不可分辨者

### places

[致克拉克第五文 §47，1716 年](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/9>) · [正文第 126 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L126) · [Lean 第 53 行](../arguments/Leibniz.lean#L53)

> un certain ordre de coexistence

共存事物的一种秩序。

莱布尼茨以相对静止的物体作参照来认取同一位置。把整个布置一同平移，物体之间的有向位置差仍旧保持。

~~~lean
∀ {X : Type} (u v : X → Int) (a : X), (∀ x y, u x - u y = v x - v y) ↔ ∀ x, u x = v x + (u a - v a)
~~~

**回译**　在有一个指定物的整数直线上，所有有向位置差保持，恰好当每一物都平移了与指定物相同的量。

**范围**　有向差比普通距离保留更多信息。式中没有消除绝对位置的形而上学论证，也没有把镜面翻转误作同向平移。

**编者另设的条件检验**　把全部相对位置保存读成每一物的坐标不动。

~~~lean
∀ {X : Type} (u v : X → Int) (a : X), (∀ x y, u x - u y = v x - v y) ↔ ∀ x, u x = v x + (u a - u a)
~~~

[反例与反证](../arguments/Leibniz.lean#L294)　甲乙两处同时移动一格，全部有向差值都没变，甲的坐标已变。

### garden

[莱布尼茨致克拉克第四文 §4，海伦豪森花园](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/7>) · [正文第 128 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L128) · [Lean 第 235 行](../arguments/Leibniz.lean#L235)

> il courut longtemps en vain pour en chercher

他跑了很久，想找出两片完全相仿的叶子，结果徒劳。

海伦豪森散步时，没有找到两片完全相同的叶子。已查的每一对都能分辨，未查部分仍可有不同延伸。

~~~lean
∀ n : Nat, ∃ (f g : Nat → Nat), (∀ i, i ≤ n → f i = g i) ∧ (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) ∧ (∀ i j, f i = f j → i = j) ∧ (∃ i j, n < i ∧ n < j ∧ i ≠ j ∧ g i = g j)
~~~

**回译**　任给已查到的编号，可以有两张表，已查部分逐项相同，在那一段不同个体对应不同值。第一张处处如此，第二张却在已查部分之外给两个不同个体相同的值。

**范围**　此处比较的只是有限观察的力量。莱布尼茨还诉诸充足理由以及物体内部始终有别的运动，这两层要另查。

### naturalOrder

[莱布尼茨致克拉克第五文 §§21–26，尤其 §25](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/9>) · [正文第 132 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L132) · [Lean 第 218 行](../arguments/Leibniz.lean#L218)

> je ne dis point qu’il soit impossible absolument d’en poser

我没有说，设定这样的两个东西是绝对不可能的。

致克拉克第五文从事物秩序和神的智慧说明为何不取不可分辨者。把这一条件和不加限制的绝对不可能分开。

~~~lean
∃ (fits : Bool → Prop) (mark : Bool → Bool → Bool), fits true ∧ mark true false ≠ mark true true ∧ (∀ w x y, fits w → mark w x = mark w y → x = y) ∧ (∃ w x y, ¬ fits w ∧ x ≠ y ∧ mark w x = mark w y) ∧ ¬ (∀ w x y, mark w x = mark w y → x = y)
~~~

**回译**　能给出一项准入条件和一种标志，在符合条件的一例中两项有别，且凡符合的场合同标志必同项。另有不合条件的一例，两项虽异却同标志，因而不能无条件推广。

**范围**　两个场合只是控制量词的范围。落选的描述没有被证明为一个形而上学可能世界。单一标志也没有替代原书所说的全体内在规定。

## 偶数与全体数的对应，最大的数

### doubles

[为 Gallois 写的稿本，约 1672 年末，A II 1，第 109 号，第 349 页第 9–17 行](<https://www.uni-muenster.de/Leibniz/DatenII1/ii1c_tl2.pdf#page=13>) · [正文第 140 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L140) · [Lean 第 247 行](../arguments/Leibniz.lean#L247)

> quia pares sunt dupli numerorum simpliciter

因为偶数是各数的二倍。

给每个正整数配上它的二倍，前十个正整数须配到二十。若两边都截在十，偶数只剩五个。

~~~lean
(∀ i j : Nat, 2*i = 2*j → i = j) ∧ (∀ i : Nat, 0 < i → 2*i ≠ 1) ∧ (∀ n y : Nat, ((∃ i, 0 < i ∧ y = 2*i) ∧ y ≤ 2*n) ↔ ∃ i, 0 < i ∧ i ≤ n ∧ y = 2*i) ∧ ∀ n : Nat, 0 < n → n < 2*n
~~~

**回译**　加倍不会合并不同项，正数的二倍取不到一。到二倍 n 为止的正偶数恰是到 n 为止各正数的二倍，n 为正时这两个上界不同。

**范围**　前两项核对原推理。末两项另用有限截取说明，固定同一上界再计数会改动所比较的两列。

### squares

[《论最小与最大，论物体与心灵》，A VI 3，第 5 号，第 98 页](<https://www.uni-muenster.de/Leibniz/DatenVI3/A_VI_3.pdf#page=130>) · [正文第 140 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L140) · [Lean 第 264 行](../arguments/Leibniz.lean#L264)

> tot ergo sunt Numeri, quot Numeri quadrati

于是多少个数，就有多少个平方数。

此稿借开方把正平方数配回正整数。检验唯一性和确为真部两件事。

~~~lean
(∀ i j : Nat, i*i = j*j → i = j) ∧ (∀ i : Nat, 0 < i → 0 < i*i) ∧ ¬ ∃ i : Nat, 0 < i ∧ i*i = 2
~~~

**回译**　平方相等的两个自然数相等。正数的平方是正的，却没有任何正整数的平方等于二。

**范围**　取正平方数为平方映射的像，满射由此给出。把定义域放宽到负数后要重新检查第一句。

### wholeNumber

[为 Gallois 写的稿本，A II 1，第 352 页第 5–13 行，参第 349 页](<https://www.uni-muenster.de/Leibniz/DatenII1/ii1c_tl2.pdf#page=16>) · [正文第 142 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L142) · [Lean 第 258 行](../arguments/Leibniz.lean#L258)

> omne totum sua parte majus esse

每一整体都大于它的部分。

若正数全体能算作一个整体而有一个数，任何真部分都不能与它同数。再加入把倍数配尽可据以同数这一步。

~~~lean
∀ (M : (Nat → Prop) → Nat → Prop) (G : Nat → Prop), (∀ x, G x → 0 < x) → ¬ G 1 → (∀ n, M (fun x => 0 < x) n → M G n) → (∀ F n, (∀ x, F x → 0 < x) → (∃ x, 0 < x ∧ ¬ F x) → M (fun x => 0 < x) n → ¬ M F n) → ¬ ∃ n, M (fun x => 0 < x) n
~~~

**回译**　G 只含正数又缺一。设全体正数每有一个数量，G 也有同一个数量，又设任一真部不得同数。这两条合用，排除了全体正数取得数量。

**范围**　M 是可能不给出数值的关系，标签用自然数代号且用法任意。明列了同数的许可和禁令，没从一一关系单独推出无穷之不可能。

## 说误差小于任何给定量

### assignable

[1712 年《论比例及无穷小方法的真义》，GM V 387–389，原文第五段](<https://monadica.org/t/169-observatio-quod-rationes-sive-proportiones-non-habeant>) · [正文第 150 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L150) · [Lean 第 151 行](../arguments/Leibniz.lean#L151)

> dato quovis minorem

比任意给定的量小。

原文说误差若小于任给量，实际便是零。这里另取正整数倒数来比较。每给一个倒数界，可以另找更小的一项。若说有一项固定的正倒数能小于所有这些界，取它自己作界便可检验。

~~~lean
(∀ k : Nat, 0 < k → ∃ n : Nat, 0 < n ∧ 1*k < 1*n) ∧ ¬ (∃ n : Nat, 0 < n ∧ ∀ k : Nat, 0 < k → 1*k < 1*n)
~~~

**回译**　对每个正整数 k，可另找正整数 n 让 1/n 小于 1/k，却找不到同一个正整数 n 对所有这些界都奏效。

**范围**　乘开两个正分母书写严格比较。前式允许误差随要求改变，不能拿它证明固定量为零，也不裁定无穷小的存在方式。

## 估价、掷骰和抄本

### appraisers

[《人类理智新论》IV.xvi §9，A VI.6 第 465 页](<https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=510>) · [正文第 166 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L166) · [Lean 第 160 行](../arguments/Leibniz.lean#L160)

> trois bandes d’estimateurs

三组估价人。

德奥菲勒先设三项估价同样可取，然后求算术平均。附加第一项的抄件作比较。

~~~lean
∀ v : Nat, (3*v = 1000+1400+1500 ↔ v = 1300) ∧ (4*v = 1000+1400+1500+1000 → v ≠ 1300) ∧ (4*1225 = (1000+1400+1500+1000 : Nat))
~~~

**回译**　原三项等权平均恰为一千三百。把第一项再算一次，所得不可能仍是一千三百，一千二百二十五满足新等式。

**范围**　重复计算是编辑所加的试验。没有证明这三组意见事实上同样可靠或平均就等于土地真价。

### dice

[《人类理智新论》IV.xvi §9，A VI.6 第 466 页，参 Janet 版转录第 431 页](<https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=511>) · [正文第 168 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L168) · [Lean 第 172 行](../arguments/Leibniz.lean#L172)

> par 1 et 6, ou 2 et 5, ou 3 et 4

由一与六、二与五、三与四。

七点与九点各有若干种两骰组合。两数都是奇数，翻转每一对骰子的次序都能得到不同的有序结果。

~~~lean
throws.length = 36 ∧ unordered 7 = [(1,6),(2,5),(3,4)] ∧ unordered 9 = [(3,6),(4,5)] ∧ (hits 7).length = 6 ∧ (hits 9).length = 4 ∧ 3*(hits 9).length = 2*(hits 7).length ∧ (unordered 6).length = (unordered 7).length ∧ (hits 6).length = 5
~~~

**回译**　两骰共三十六个有序结果。七点的无序组合为（一，六）、（二，五）、（三，四），九点的为（三，六）、（四，五）。计次序则七点占六个，九点占四个，比例仍是三比二。六点的无序组合与七点同为三组，计次序只有五个。

**范围**　每个有序结果机会相等，计数比才是机会比。六点的比较用来检验换题后还能不能合并，不属原书的赌约。

### copies

[《人类理智新论》IV.xvi §11，A VI.6 第 469 页](<https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=514>) · [正文第 170 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L170) · [Lean 第 181 行](../arguments/Leibniz.lean#L181)

> tous ceux qui l’ont copié n’y adjoutent aucun poids

凡抄他的人，都没有给此事再加分量。

德奥菲勒说，若一事只有一位古作者作保，后来的人都抄他，证言仍回到同一来源。他另举不同民族的史书在不大可能互抄时相合的例子。

~~~lean
∀ {W : Type} (O : W → Bool) (C : Nat → W → Bool), (∀ i x, C i x = O x) → ∀ x y, O x = O y ↔ ∀ i, C i x = C i y
~~~

**回译**　每份抄件逐处同原件相符，则两种情形能否由全体抄件分辨，恰同能否由原件分辨。

**范围**　只比较所载事实。独立目击、抄本异文、鉴别某个原件曾怎样写，均须另给资料。

## 《神义论》中的最佳世界与对恶的容许

### reply

[《神义论》前置《论信仰与理性相合》§5，Janet 第二卷第 30 页](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>) · [正文第 176 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L176) · [Lean 第 206 行](../arguments/Leibniz.lean#L206)

> soutenir contre les objections

针对反驳作辩护。

《神义论》区分抵挡反驳与从理性证明所信之事。反驳失败时，原主张的真假仍可能有待证明。

~~~lean
∃ D O R : Nat → Prop, (∀ i, O i → ¬ D i) ∧ (∀ i, R i ↔ ¬ O i) ∧ (∃ i, R i ∧ D i) ∧ (∃ j, R j ∧ ¬ D j) ∧ (∃ k, O k)
~~~

**回译**　一条反驳若成立，所信为假。反驳不成立时，所信在一例中真、另一例中假。另有反驳实际成立的例子。

**范围**　把一次辩护的成功限为那条反驳不成立。没有处理所有可能反驳，也没有从例子断定某一宗教的真伪。

### connectedGoods

[《神义论》第一部 §9](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>) · [正文第 178 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L178) · [Lean 第 40 行](../arguments/Leibniz.lean#L40)

> tout est lié dans chacun des mondes possibles

在每一个可能世界内部，万物相联。

答辩针对“去掉罪恶和苦难，世界就会更好”。换一个局部时，其余情形能否原样保留，需要证明。

~~~lean
∃ (C : Nat → Nat → Prop) (u v : Nat), C u v ∧ (∀ x y, C x y → x+y ≤ u+v) ∧ (∃ x y, C x y ∧ u < x) ∧ (∀ x y, C x y → u < x → y < v)
~~~

**回译**　有一种可行组合的安排，使某对取到总和上界，第一项仍能改善，但凡改善第一项的可行组合，第二项都会变差。

**范围**　两项可相加、只有两个备选都由举例者规定。反例没有说明具体哪一件不幸为何必要，亦未给上帝设定实际使用的计分办法。

## 正义、救助与有理由的怨诉

### drum

[《论正义的一般概念》，A IV.10，N.2，第 32 页第 19–22 行](<https://leibniz-potsdam.bbaw.de/fileadmin/Webdateien/bilder/biv10text.pdf#page=32>) · [正文第 188 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L188) · [Lean 第 189 行](../arguments/Leibniz.lean#L189)

> battit le tambour qui arresta la beste

击鼓，使那头象停了下来。

旅行记中的邻人击鼓救下被象追赶的行人。莱布尼茨另设邻人听到呼救、举手可救却故意拒绝的情形。

~~~lean
∃ (H : Bool → Prop) (d : Bool), H false ∧ ¬ H true ∧ H d ∧ (H d ↔ H false) ∧ (∃ a, ¬ H a) ∧ d ≠ true
~~~

**回译**　不击鼓便遇害，击鼓则能避免。可安排邻人没有击鼓，遇害如旧，同时有一种做法足以避免。

**范围**　把改变结局设为确定。机会、能力、举手之劳以及怨言是否有理，均不能单凭因果差别证明。

### judge

[同篇第 35 页第 1–7 行，作者转述换位会导致赦免罪犯的质疑](<https://leibniz-potsdam.bbaw.de/fileadmin/Webdateien/bilder/biv10text.pdf#page=35>) · [正文第 190 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L190) · [Lean 第 197 行](../arguments/Leibniz.lean#L197)

> pas seulement dans la place du criminel

不能只把自己放到犯人的位置上。

犯人希望被赦免，关心罪行受惩者又有相反的愿望。法官换位时要考虑各方愿望的根据。

~~~lean
∃ (W : Bool → Bool → Prop) (a : Bool), W false a ∧ ¬ W true a ∧ (∀ i, ∃ x, W i x) ∧ ¬ ∃ x, ∀ i, W i x
~~~

**回译**　赦免合第一方的心愿却不合另一方。可让双方各有所愿，仍没有一项选择恰好人人都愿意。

**范围**　没有把全体赞同当作莱布尼茨的判准。作者还要求比较何者为重，包括较小的恶。
