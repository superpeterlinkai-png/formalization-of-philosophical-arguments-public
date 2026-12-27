# 莱布尼茨　逐项对读与反例

[回到本章](../Leibniz.md) · [总目](../README.md) · [定义与证明](../arguments/Leibniz.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 单纯实体的变化与知觉

### waves

[《人类理智新论》序，Janet 第一卷，海声](<https://fr.wikisource.org/wiki/%C5%92uvres_philosophiques_de_Leibniz,_Alcan,_1900/Nouveaux_essais_sur_l%E2%80%99entendement_humain/Pr%C3%A9face>) · [正文第 49 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L49) · [Lean 第 15 行](../arguments/Leibniz.lean#L15)

> cent mille riens ne sauraient faire quelque chose

十万个无也合不出一个有来。

独听一小浪，未必注意到它的响声。莱布尼茨认为，听见海的轰鸣时，每一浪都已经使我们多少受了影响，我们对每一声也都有一点知觉。

~~~lean
∀ {W : Type} (H : Prop) (A P : W → Prop), H → ((∀ w, ¬ P w) → ¬ H) → (∀ w, H → A w) → (∀ w, A w → P w) → ¬ (∀ w, ¬ P w) ∧ ∀ w, A w ∧ P w
~~~

**回译**　既听到轰鸣，且一浪都无所知觉便听不到轰鸣，就不能说一浪都无所知觉。又若听到轰鸣须逐浪受到影响，每一浪带来的这种影响又伴有相应的知觉，就能逐浪说两项都具备。

**范围**　W 只取构成这次轰鸣的诸浪。第一项写出“十万个无”的理由所及的范围。后两项前提把原文逐浪说的受影响及有知觉联起来。式中没有把混杂在一起的微知觉算作各自引起注意的声音。

## 《沉思》中的认识与定义

### wheel

[《论认识、真理和观念的沉思》，1684 年，轮子例](<https://la.wikisource.org/wiki/Meditationes_de_cognitione%2C_veritate_et_ideis>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L91) · [Lean 第 5 行](../arguments/Leibniz.lean#L5)

> ponamus enim rotam aliquam celerrimo motu rotari

且设有一个轮子以最快的运动旋转。

《沉思》讨论从定义推出存在时，先要确保各项规定能相容。说到“最快的运动”，莱布尼茨把轮缘的钉子同向外延长的半径末端作比。两者同时转完一圈，末端走得更远。

~~~lean
∀ (A : Nat → Prop) (v : Nat → Nat), (∀ r, A r → ∃ s, A s ∧ r < s) → (∀ r s, A r → A s → r < s → v r < v s) → ¬ ∃ r, A r ∧ ∀ s, A s → v s ≤ v r
~~~

**回译**　若每一可取的半径都能再延长，且在这些半径上越远的端点转得越快，就没有一个可取的半径让端点的速度达到最大。

**范围**　轮子转一圈的时间相同，所以更远的端点速度更大。式中取整数刻度，单列这个次序条件。莱布尼茨在假设已有最快运动的轮上，具体做的是把一条半径向外延长。

**编者另设的条件检验**　删去可以把每个可取的半径再向外延长这一项。

~~~lean
∀ (A : Nat → Prop) (v : Nat → Nat), (∀ r s, A r → A s → r < s → v r < v s) → ¬ ∃ r, A r ∧ ∀ s, A s → v s ≤ v r
~~~

[反例与反证](../arguments/Leibniz.lean#L316)　只取原来轮缘以内直到轮缘的点，令轮缘的半径为十。以半径记速度的次序，越远依旧越快，轮缘已经最快。

## 最完满者的可能性与存在

### perfections

[1676 年《最完满者存在》，A VI.3，N.81，第 578–579 页](<https://www.uni-muenster.de/Leibniz/DatenVI3/A_VI_3.pdf#page=610>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L97) · [Lean 第 102 行](../arguments/Leibniz.lean#L102)

> non posse demonstrari sine resolutione

不经分析便不能证明。

莱布尼茨假设 A 与 B 是两种简单、绝对、肯定的性质。他说，若证明二者不相容时完全用不到它们各自的本性，同样的证明就能施于任意两物。因此证明至少要分析一项。

~~~lean
∀ N S P R : Prop, (N → S ∨ P) → ¬ S → (P → R) → ¬ R → ¬ N
~~~

**回译**　若不相容是必然真理，它就得自明或可证。它并不自明，证明须分析，所取的性质却不可分析。由此可知，不相容并非必然真理。

**范围**　四个命题分别表示必然不相容、自明、可证、可分析。自明与可证能否穷尽必然真理，以及证明为何须分析，均写在前提中。第 579 页进一步论及全体完善性和存在。

### pairwise

[同篇第 578 页第 21–22 行，括注](<https://www.uni-muenster.de/Leibniz/DatenVI3/A_VI_3.pdf#page=610>) · [正文第 101 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L101) · [Lean 第 108 行](../arguments/Leibniz.lean#L108)

> idemque est si plures assumantur simul

同时取多项也一样。

取 A、B 时所用的理由，莱布尼茨说也适用于同时选取更多的完善性。下面另造三条性质来看，同时取多项比只考察每一对多要求什么。

~~~lean
∃ R : Fin 3 → Fin 3 → Prop, (∀ i j, ∃ a, R i a ∧ R j a) ∧ ¬ (∃ a, ∀ i, R i a)
~~~

**回译**　在三个对象上可以规定三条性质，每两条都有共同实例，没有一个对象满足全部三条。

**范围**　每条性质各排除一个不同的对象。取两条还剩一个，取全三条便一个也不剩。所造性质带有排除条件，不合手稿对纯粹肯定的完善性的规定。

## 用特征数表示概念的包含

### rationalAnimal

[1679 年 4 月，《演算原理》收尾，A VI.4，N.57，第 205 页，数值参 N.56 第 182 页](<https://www.uni-muenster.de/Leibniz/DatenVI4/VI4a1.pdf#page=205>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L119) · [Lean 第 79 行](../arguments/Leibniz.lean#L79)

> Imo est paralogismus, et simul cadunt multa quae hactenus diximus

不，这是个误推，前面说过的许多话也跟着站不住了。

莱布尼茨原想从两个属有共同的种推出其中一属包含另一属。人既是动物又有理性，动物和有理性者却没有这种包含关系。照前稿的配数，动物为二，有理性者为三，人为六。

~~~lean
(2 : Nat) ∣ 6 ∧ (3 : Nat) ∣ 6 ∧ ¬ (2 : Nat) ∣ 3 ∧ ¬ (3 : Nat) ∣ 2 ∧ ¬ (∀ x y z : Nat, 0 < z → x ∣ z → y ∣ z → x ∣ y ∨ y ∣ x)
~~~

**回译**　二和三都整除六，却互不整除。因此，两个数同有一个正倍数，不能据此推出一个数整除另一个数。

**范围**　第 183 页把一个数整除另一个数写作充分条件。第 205 页撤回的是将它当作必要条件的推论。这里先有人的概念作为两项相容的根据，才用六来表示这个共同的种。

### signs

[《推论演算》，A VI.4，N.60，第 225–226 页](<https://www.uni-muenster.de/Leibniz/DatenVI4/VI4a1.pdf#page=225>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L123) · [Lean 第 92 行](../arguments/Leibniz.lean#L92)

> scripsissemus absurdum. Nam notio quae significatur per +5, contradictoria est ejus quae significatur per −5.

这样写就荒谬了。因为正五所表示的概念，正同负五所表示的概念相矛盾。

第 225 页试配的有理性者的正数十含因子五，动物的负数五却排除了它。第 226 页又用这组数演示全称肯定句需要的四次整除。

~~~lean
contains (130,35) (13,5) ∧ contains (130,35) (10,7) ∧ clash (130,35) ∧ ¬ (∀ x y z, contains x y → contains x z → ¬ clash x)
~~~

**回译**　一百三十能被十三和十整除，三十五能被五和七整除。两侧还同有因子五。所以即使主词数对分别包含两组谓词数，组成主词的规定仍可能冲突。

**范围**　contains 逐侧检验是否整除，第二项只记负数的绝对值。clash 检验同一数对两侧是否有大于一的公因子。已知人能兼有动物和有理性这两项规定，莱布尼茨因此否决了这次配数。

## 物体的力与运动中守恒的量

### meeting

[《论动力学》第二篇，质量三、二的相遇例，GM VI 第 219 页](<https://fr.wikisource.org/wiki/Essay_de_dynamique_sur_les_lois_du_mouvement>) · [正文第 133 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L133) · [Lean 第 146 行](../arguments/Leibniz.lean#L146)

> A de masse 3 vistesse 2, et B de masse 2 vistesse 3

A 的质量三、速率二，B 的质量二、速率三。

两物体迎面相遇，虽能同时停住，各自却只能把一磅重物举到十二尺和十八尺。莱布尼茨分开每一瞬相抵的微小运动量和举重效果所量出的活力。

~~~lean
3*2 = (2*3 : Nat) ∧ 3*2^2 = (12 : Nat) ∧ 2*3^2 = (18 : Nat) ∧ ¬ ∃ f : Nat → Nat, ∀ m v : Nat, f (m*v) = m*v^2
~~~

**回译**　两物体质量乘速率的值同为六，质量乘速率平方的值却分别为十二和十八。没有一种算法可以只凭前一个值总是算出后一个值。

**范围**　两个乘积都只取大小。由六不能同时算出十二和十八，便足以得到最后一步。弹性部分受压及复原的过程和活力的守恒则有另行的物理论证。

### transport

[同篇，运送一百磅到一法里外的例子，GM VI 第 221 页](<https://fr.wikisource.org/wiki/Essay_de_dynamique_sur_les_lois_du_mouvement>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L139) · [Lean 第 156 行](../arguments/Leibniz.lean#L156)

> l’action du premier est double de celle du second

第一人的作用量是第二人的两倍。

把一百磅运到一法里外，形式效果相同。一趟用一小时，另一趟用两小时。莱布尼茨以质量、路程和速率的乘积衡量运动的作用量。

~~~lean
∀ m d : Nat, m > 0 → d > 0 → action m d 2 = 2 * action m d 1 ∧ action m d 1 < action m d 2
~~~

**回译**　对任意正的质量和路程，以慢者速率为一、快者速率为二，快者作用量等于慢者的两倍，因而严格较大。

**范围**　相等的倍比从乘法就能得出，严格较大还用到质量、路程都为正。作者假定连续匀速运动，后面才用路程等于速率乘时间来说明作用量同活力的联系。

## 贝尔问灵魂为何不一直快乐下去

### tendency

[答贝尔《历史批判辞典》第二版“罗拉里乌斯”条，比较原子和灵魂](<https://fr.wikisource.org/wiki/R%C3%A9plique_aux_r%C3%A9flexions_contenues_dans_la_seconde_%C3%A9dition_du_Dictionnaire_critique_de_M._Bayle,_article_Rorarius_sur_le_syst%C3%A8me_de_l%E2%80%99harmonie_pr%C3%A9%C3%A9tablie>) · [正文第 188 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L188) · [Lean 第 123 行](../arguments/Leibniz.lean#L123)

> une tendance composée, c’est-à-dire une multitude de pensées présentes, dont chacune tend à un changement particulier

一种复合的趋向，也就是当下的众多思想，每一项都趋向特定的变化。

贝尔以原子继续匀速直行比拟心灵继续感到快乐。莱布尼茨说，灵魂依其观点表达整个宇宙，当下各项思想的趋向远比原子多样。

~~~lean
∀ {T C U R : Type} (P : T → Prop) (D : T → C → Prop) (E : C → U → Prop) (I : R → C → Prop) (W : R → U → Prop), (∀ t, P t → ∃ c, D t c) → (∀ t c, P t → D t c → ∃ u, E c u) → (∀ c u, E c u → ∃ r, I r c ∧ W r u) → ∀ t, P t → ∃ c u r, D t c ∧ E c u ∧ I r c ∧ W r u
~~~

**回译**　若当下每项思想都趋向某一变化，这样的变化都表达宇宙中的某一变化，而彼此相应的变化有共同的理由，就可以从当下任一思想找出它所趋向的变化、相应的宇宙变化以及同时说明两者的理由。

**范围**　答文先谈每项思想依自身的内容趋向特定的变化，再说灵魂中思想变化的理由与所表象的宇宙中事物变化的理由相同。把这种表达关系逐项用于每一趋向，是这里接读两句所用的条件。

## 个别灵魂与普遍精神

### bearers

[《论普遍精神的学说》，Janet 第一卷第 688–689 页，异议及其条件](<https://fr.wikisource.org/wiki/Consid%C3%A9rations_sur_la_doctrine_d%E2%80%99un_esprit_universel>) · [正文第 198 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L198) · [Lean 第 139 行](../arguments/Leibniz.lean#L139)

> qui pense, croit et veut l’un en moi, mais qui pense, croit et veut tout le contraire dans un autre

在我这里想、信、愿这一件事，在另一个人那里却想、信、愿恰好相反的事。

这是莱布尼茨对斯宾诺莎等人的转述。他以相反的活动不能同属一个主体为理由，主张有许多个别的活动者。下面把“在我这里”和“在另一个人那里”分别记下。

~~~lean
∀ {S : Type} (P Q : S → Prop) (a b : S), P a → Q b → (∀ s, ¬ (P s ∧ Q s)) → a ≠ b
~~~

**回译**　甲相信这一内容，乙相信相反的内容。若两项信念不能同属一个主体，那么甲乙是不同的主体。

**范围**　P、Q 都记所信的内容。把两项活动视为同一主体不能兼有，是莱布尼茨所用的理由。式中的主体指信念所归的活动者，未规定这些活动者与实体、样式的关系。

## 有机身体的构造和动物的延续

### organism

[《单子论》§§64–68](<https://fr.wikisource.org/wiki/Monadologie_(%C3%89dition_Janet,_1900)>) · [正文第 204 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L204) · [Lean 第 35 行](../arguments/Leibniz.lean#L35)

> sont encore machines dans leurs moindres parties jusqu’à l’infini

自然的机器在最细小的部分里仍是机器，如此直到无穷。

黄铜轮齿再分下去，有些小片便看不出还对机器的功用有什么贡献。动物肢体中的每一滴体液却又像一口有鱼的池。第 65 节把物质实际分割至无穷同每份物质能表达整个宇宙联系起来。

~~~lean
∀ {X : Type} (P : X → X → Prop) (L : X → Prop), (∀ t, ¬ P t t) → (∀ a b c, P a b → P b c → P a c) → (∀ u, L u → ∃ v, P v u ∧ L v) → ∀ x, L x → ∀ n : Nat, ∃ y, L y ∧ Descent P L x (n+1) y ∧ P y x ∧ y ≠ x
~~~

**回译**　若部分关系有传递性，没有任何东西是自身的真部分，且每个有机体中都另有有机体为其真部分，那么从任一有机体向内取任意正数步，都可到达仍是有机体、属于起点而又有别于它的部分。

**范围**　Descent 的每一步取一个活的真部分。归纳只涉及任意给定的有限步数。原书还说到各部分自己的运动和每份物质与整个宇宙的关系。

## 空间与时间，位置的同一

### places

[致克拉克第五文 §47，1716 年](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/9>) · [正文第 222 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L222) · [Lean 第 64 行](../arguments/Leibniz.lean#L64)

> un certain ordre de coexistence

共存事物的一种秩序。

第五文第 47 节从共存的秩序说到固定的物体 C、E、F、G 等。B 后来对它们的关系恰如 A 先前对它们的关系，我们便说 B 占了 A 的位置。

~~~lean
∀ {X : Type} (u v : X → Int) (a b : X) (R : X → Prop), (∃ r, R r) → (∀ r, R r → v r = u r) → ((∀ r, R r → v b - v r = u a - u r) ↔ v b = u a)
~~~

**回译**　直线上有参照物，各参照物都留在原处。B 后来与它们的有向位置差逐一等于 A 先前与它们的有向位置差，当且仅当 B 后来的坐标等于 A 先前的坐标。

**范围**　u 是先前的布置，v 是后来的布置，R 选出参照物。坐标只用来表达两次关系的相合。信中还追究关系各有所属时，何以仍会想到一个同一的位置。

**编者另设的条件检验**　删去参照物仍在原处的条件。

~~~lean
∀ {X : Type} (u v : X → Int) (a b : X) (R : X → Prop), (∃ r, R r) → ((∀ r, R r → v b - v r = u a - u r) ↔ v b = u a)
~~~

[反例与反证](../arguments/Leibniz.lean#L323)　参照物从零移到一。A 先前在一，B 后来在二，两次都在参照物的右方一格，所占的坐标却不同。

## 不可分辨者的同一

### garden

[莱布尼茨致克拉克第四文 §4，海伦豪森花园](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/7>) · [正文第 226 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L226) · [Lean 第 252 行](../arguments/Leibniz.lean#L252)

> il courut longtemps en vain pour en chercher

他跑了很久，想找出两片完全相仿的叶子，结果徒劳。

海伦豪森花园里，一位男士应选侯夫人之请，想找出两片完全相似的叶子。第五文第 24 节把找不到实例称为反对不可分辨者的有力推定。

~~~lean
∀ n : Nat, ∃ (f g : Nat → Nat), (∀ i, i ≤ n → f i = g i) ∧ (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) ∧ (∀ i j, f i = f j → i = j) ∧ (∃ i j, n < i ∧ n < j ∧ i ≠ j ∧ g i = g j)
~~~

**回译**　无论已查到哪个编号，都可列两张表，在已查部分逐项相合且叶叶有别。第一张表在以后也一直如此，第二张却在未查部分给两片不同的叶子记下了相同的值。

**范围**　表格只表达在已查部分没有发现重样。莱布尼茨还从各份物质内部不同的运动和上帝须有区别对待的理由来论证。

### naturalOrder

[莱布尼茨致克拉克第五文 §§21–26，尤其 §25](<https://fr.wikisource.org/wiki/Recueil_des_lettres_entre_Lebniz_et_Clarke_(F%C3%A9lix_Alcan)/9>) · [正文第 232 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L232) · [Lean 第 235 行](../arguments/Leibniz.lean#L235)

> je ne dis point qu’il soit impossible absolument d’en poser

我没有说，设定这样的两个东西是绝对不可能的。

莱布尼茨认为，两滴完全相同的水同事物的秩序和神的智慧不相容，所以不会存在。他在第 25 节说清自己否定的范围。

~~~lean
∃ (fits : Bool → Prop) (mark : Bool → Bool → Bool), fits true ∧ mark true false ≠ mark true true ∧ (∀ w x y, fits w → mark w x = mark w y → x = y) ∧ (∃ w x y, ¬ fits w ∧ x ≠ y ∧ mark w x = mark w y) ∧ ¬ (∀ w x y, mark w x = mark w y → x = y)
~~~

**回译**　可给出两个场合。第一个符合所设条件，两个对象的标志有别。凡符合条件，标志相同的就是同一个对象。另一个场合不合条件，两个对象却有相同的标志，所以不能删掉条件。

**范围**　算例只说明限定范围怎样影响全称判断。一个标志只用来示范这一步。第二个场合是形式上构造的描述，它是否在形而上学上可能，公式没有判定。

## 整体、部分与最大的数

### doubles

[为 Gallois 写的稿本，约 1672 年末，A II 1，第 109 号，第 349 页第 9–17 行](<https://www.uni-muenster.de/Leibniz/DatenII1/ii1c_tl2.pdf#page=13>) · [正文第 242 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L242) · [Lean 第 264 行](../arguments/Leibniz.lean#L264)

> quia pares sunt dupli numerorum simpliciter

因为偶数是各数的二倍。

每个正整数都能配给它的二倍，每个正偶数都配到，奇数却留在外面。下面也截取有限的一段，看看两端怎样选才能保持这一配法。

~~~lean
(∀ i j : Nat, 2*i = 2*j → i = j) ∧ (∀ i : Nat, 0 < i → 2*i ≠ 1) ∧ (∀ n y : Nat, ((∃ i, 0 < i ∧ y = 2*i) ∧ y ≤ 2*n) ↔ ∃ i, 0 < i ∧ i ≤ n ∧ y = 2*i) ∧ ∀ n : Nat, 0 < n → n < 2*n
~~~

**回译**　加倍不会把不同的数变成同一个数，也取不到一。到 2n 为止的正偶数恰是到 n 为止各正整数的二倍。只要 n 为正，2n 就大于 n。

**范围**　到十为止的正整数若都要配上，偶数就得取到二十。若两边都截到十，正偶数只有五个。截断是为说明原来的对应而另加的办法。

### squares

[《论最小与最大，论物体与心灵》，A VI 3，第 5 号，第 98 页](<https://www.uni-muenster.de/Leibniz/DatenVI3/A_VI_3.pdf#page=130>) · [正文第 242 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L242) · [Lean 第 293 行](../arguments/Leibniz.lean#L293)

> tot ergo sunt Numeri, quot Numeri quadrati

于是多少个数，就有多少个平方数。

莱布尼茨按平方和开方来回配对。一个数不能是两个不同平方数的根，一个平方数也不能有两个不同的正整数根。

~~~lean
(∀ i j : Nat, i*i = j*j → i = j) ∧ (∀ i : Nat, 0 < i → 0 < i*i) ∧ ¬ ∃ i : Nat, 0 < i ∧ i*i = 2
~~~

**回译**　自然数若平方相等，原数就相等。正整数的平方仍是正整数，却没有正整数的平方等于二。

**范围**　把正平方数取作所有正整数平方所得的数，每个平方数便都有相应的正整数。二是落在配对以外的一例。全体同真部分能否同数，另见 wholeNumber。

### wholeNumber

[为 Gallois 写的稿本，A II 1，第 352 页第 5–13 行，参第 349 页](<https://www.uni-muenster.de/Leibniz/DatenII1/ii1c_tl2.pdf#page=16>) · [正文第 244 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L244) · [Lean 第 276 行](../arguments/Leibniz.lean#L276)

> omne totum sua parte majus esse

每一整体都大于它的部分。

莱布尼茨主张整体大于它的任何真部分。沿用偶数的例子，先把正偶数看成缺少一的正整数子集，再把配尽可据以同数写成一项前提。

~~~lean
∀ {N : Type} (M : (Nat → Prop) → N → Prop), (∀ (f : Nat → Nat) (n : N), (∀ i j, f i = f j → i = j) → M (fun x => 0 < x) n → M (fun y => ∃ i, 0 < i ∧ y = f i) n) → (∀ F n, (∀ x, F x → 0 < x) → (∃ x, 0 < x ∧ ¬ F x) → M (fun x => 0 < x) n → ¬ M F n) → ¬ ∃ n, M (fun x => 0 < x) n
~~~

**回译**　若用单射配得的像与全体正整数同数，而全体正整数的任何真部分都不能与全体同数，就没有一个数能在这两个条件下充当全体正整数的数目。

**范围**　M 表示具有某个数目。证明把每个正整数配给它的二倍。二倍各不相同，且一不在其中，这两项沿用 doubles 的证明。正整数用自然数表示，数目另取任意一类，未在开头就规定为有限数。

## 无穷小方法中的误差

### assignable

[1712 年《论比例及无穷小方法的真义》，GM V 387–389，原文第五段](<https://monadica.org/t/169-observatio-quod-rationes-sive-proportiones-non-habeant>) · [正文第 258 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L258) · [Lean 第 164 行](../arguments/Leibniz.lean#L164)

> dato quovis minorem

比任意给定的量小。

莱布尼茨说，误差若小于任何给定量，实际便为零。他还允许依比较的级次任意改变辅助量的大小。下面另用正整数的倒数来看界与所取的量怎样相依。

~~~lean
(∀ k : Nat, 0 < k → ∃ n : Nat, 0 < n ∧ 1*k < 1*n) ∧ ¬ (∃ n : Nat, 0 < n ∧ ∀ k : Nat, 0 < k → 1*k < 1*n)
~~~

**回译**　每给一个正整数 k，都找得到正整数 n 使 1/n 小于 1/k。却没有同一个正整数 n 能对所有正整数 k 满足这一要求。

**范围**　公式乘去两个正分母后作比较。每次可选 n 等于 k 加一。若先固定 n，取 k 等于 n 就不成立。要断定固定差额为零，还须证明同一差额受所有这些界限制。

## 或然的程度与证言的分量

### appraisers

[《人类理智新论》IV.xvi §9，A VI.6 第 465 页](<https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=510>) · [正文第 294 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L294) · [Lean 第 173 行](../arguments/Leibniz.lean#L173)

> trois bandes d’estimateurs

三组估价人。

德奥菲勒以乡间卖地的惯例说明，同样可取的假定该受同样看待。三组人各估一次，取总和的三分之一，和各取三分之一再相加，结果相同。

~~~lean
∀ v : Nat, (3*v = 1000+1400+1500 ↔ v = 1300) ∧ (4*v = 1000+1400+1500+1000 → v ≠ 1300) ∧ (4*1225 = (1000+1400+1500+1000 : Nat))
~~~

**回译**　三个估价为一千、一千四百和一千五百埃居，等权平均恰为一千三百。把第一项多计一次，新平均不会仍是一千三百，一千二百二十五满足新等式。

**范围**　重复第一项是另加的算例。即使只多得了一张抄件，若把四张纸同等看待，第一组的估价便占了一半。原书同等看待的是三组估价。

### dice

[《人类理智新论》IV.xvi §9，A VI.6 第 466 页，参 Janet 版转录第 431 页](<https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=511>) · [正文第 298 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L298) · [Lean 第 185 行](../arguments/Leibniz.lean#L185)

> par 1 et 6, ou 2 et 5, ou 3 et 4

由一与六、二与五、三与四。

两骰掷出七点或九点，双方获胜的机会之比是多少？德奥菲勒说七点有三种掷法，九点有两种。此处据学院版页图读一与六，Janet 版在线转录作四与六。

~~~lean
throws.length = 36 ∧ unordered 7 = [(1,6),(2,5),(3,4)] ∧ unordered 9 = [(3,6),(4,5)] ∧ (hits 7).length = 6 ∧ (hits 9).length = 4 ∧ 3*(hits 9).length = 2*(hits 7).length ∧ (unordered 6).length = (unordered 7).length ∧ (hits 6).length = 5
~~~

**回译**　两骰共三十六个有序结果。七点的三组为一与六、二与五、三与四，九点的两组为三与六、四与五。计次序则有六次和四次，比例仍是三比二。六点也有三组，计次序却只有五次。

**范围**　每个有序结果机会相等，计数比才是机会比。七和九都是奇数，每一组调换次序会得到新结果。六点是另作的比较，三与三这一组调换次序只算一次。

### copies

[《人类理智新论》IV.xvi §11，A VI.6 第 469 页](<https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=514>) · [正文第 302 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L302) · [Lean 第 194 行](../arguments/Leibniz.lean#L194)

> tous ceux qui l’ont copié n’y adjoutent aucun poids

凡抄他的人，都没有给此事再加分量。

若一件事只靠一位古代作者作保，后来的人都抄他，德奥菲勒便把这些记载按一次证言来算。若不同民族的史书不大可能互抄，它们的相合就有了佐证的分量。

~~~lean
∀ {W : Type} (O : W → Bool) (C : Nat → W → Bool), (∀ i x, C i x = O x) → ∀ x y, O x = O y ↔ ∀ i, C i x = C i y
~~~

**回译**　设每份抄件在每种情形下对所考事实的记载都同原件相符。原件不能分辨两种情形，当且仅当每一份抄件也都不能分辨它们。

**范围**　由右向左只须取其中一份抄件。这里记下的是同一来源反复传写而没有增加的信息。史书之间是否转抄、所据的古人是否可信，都仍须查考。

## 《神义论》中信仰与理性的相合

### reply

[《神义论》前置《论信仰与理性相合》§5，Janet 第二卷第 30 页](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>) · [正文第 308 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L308) · [Lean 第 223 行](../arguments/Leibniz.lean#L223)

> soutenir contre les objections

针对反驳作辩护。

莱布尼茨先说已有相信宗教为真的理由，再要求信仰者能答复反驳。他把这种答辩同凭纯粹理性证明所信之事分开。

~~~lean
∃ D O R : Nat → Prop, (∀ i, O i → ¬ D i) ∧ (∀ i, R i ↔ ¬ O i) ∧ (∃ i, R i ∧ D i) ∧ (∃ j, R j ∧ ¬ D j) ∧ (∃ k, O k)
~~~

**回译**　可以给出三种情形。一条反驳成立时，所反驳的主张为假。这条反驳落空时，所反驳的主张可以在一例中为真，在另一例中为假。

**范围**　O 只记某一条反驳是否成立，R 表示这一条反驳没有成立。原文所说信仰的正面根据和其他可能的反驳，都还要另行考察。

## 世界的选择和对恶的容许

### connectedGoods

[《神义论》第一部 §§9–10](<https://fr.wikisource.org/wiki/Essais_de_Th%C3%A9odic%C3%A9e/Texte_entier>) · [正文第 320 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L320) · [Lean 第 54 行](../arguments/Leibniz.lean#L54)

> tout est lié dans chacun des mondes possibles

在每一个可能世界内部，万物相联。

第九节说，抽去一项恶，便换了整个世界。第十节又举将领犯错反而赢得战役的事，说明有些善在少了某项恶时也会随之消失。

~~~lean
∀ {W : Type} (C E G : W → Prop) (a : W), E a → G a → (∀ w, C w → G w → E w) → ∀ w, C w → ¬ E w → w ≠ a ∧ G a ∧ ¬ G w
~~~

**回译**　某项恶和某项善都在现实世界出现。若在所考察的情形中，没有这项恶便得不到这项善，那么其中任何没有这项恶的世界都异于现实世界，也都缺少现实世界里这项善。

**范围**　第九节谈同一世界中哪怕最小的一项恶。第十节说有时一项善须借一项恶才达得到，式中只固定这样的一项关联。莱布尼茨另从上帝已经选取这个世界来论整体的完善。

## 有理由的怨诉与救助的义务

### drum

[《论正义的一般概念》，A IV.10，N.2，第 32 页第 19–22 行](<https://leibniz-potsdam.bbaw.de/fileadmin/Webdateien/bilder/biv10text.pdf#page=32>) · [正文第 362 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L362) · [Lean 第 202 行](../arguments/Leibniz.lean#L202)

> battit le tambour qui arresta la beste

击鼓，使那头象停了下来。

游记里的邻人击鼓救下了被象追赶的行人。莱布尼茨改动故事，设邻人听见了呼救，举手就能援救，纯因冷酷而不肯击鼓。

~~~lean
∃ (H : Bool → Prop) (d : Bool), H false ∧ ¬ H true ∧ H d ∧ (H d ↔ H false) ∧ (∃ a, ¬ H a) ∧ d ≠ true
~~~

**回译**　可以安排一个场合，不击鼓会遇害，击鼓则能避免。邻人实际没有击鼓，祸患照旧发生，另有一种做法足以使人免祸。

**范围**　H 只记两种做法对结局的影响。原文又写施救毫不费力、对方已经求助、拒绝出于冷酷。莱布尼茨把这些细节带进换位时的判断，才说怨言何以有理。

### judge

[同篇第 35 页第 1–7 行，作者转述换位会导致赦免罪犯的质疑](<https://leibniz-potsdam.bbaw.de/fileadmin/Webdateien/bilder/biv10text.pdf#page=35>) · [正文第 368 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Leibniz.md?plain=1#L368) · [Lean 第 211 行](../arguments/Leibniz.lean#L211)

> pas seulement dans la place du criminel

不能只把自己放到犯人的位置上。

异议说，法官若处在犯人的境地也会希望获赦。莱布尼茨请法官再站到关心罪行受惩者的位置。

~~~lean
∀ {I D : Type} (C : I → Prop) (T : D → I → Prop) (J B : D → Prop), (∀ d, J d → ∀ i, C i → T d i) → (∀ d, J d → B d) → ∀ a, (∃ i, C i ∧ i ≠ a) → ∀ d, J d → B d ∧ ∃ i, i ≠ a ∧ C i ∧ T d i
~~~

**回译**　若公正的裁断须顾及每一位利害相关者的处境，并由占优势的善来决定，且被告以外确有利害相关者，那么每个公正裁断都依据占优势的善作出，也都顾及了被告之外的相关者。

**范围**　将法官的换位和善的权衡分别列为裁断须满足的条件。占优势的善包括较小的恶。这一段并未裁断某一被告究竟应否获赦。
