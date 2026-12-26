# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　Enz

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Enz.lean)

## S1

`Recheck.Enz.fourthPlace`　[Lean 声明与证明](../checks/Enz.lean#L8) · [原条 0939](../entries/05-Enz.md#0939)

可以有全部三位且两项规定互斥，仍有第四项与起始位同类却不等于三位中任何一项。

**范围**　取二值的有序对。只按两项规定分类确实没有区分同类中多个成员的力量。

~~~text
∃ (outside : Bool × Bool → Prop), ∃ (returned : Bool × Bool → Prop), ∃ (l : Bool × Bool), ∃ (n : Bool × Bool), ∃ (s : Bool × Bool), ∃ (z : Bool × Bool), (¬outside l ∧ ¬returned l) ∧ outside n ∧ returned s ∧ (∀ (x : Bool × Bool), outside x → ¬returned x) ∧ PhilosophyLean.HegelEncyclopedia.Introduction.Profile outside returned z l ∧ z ≠ l ∧ z ≠ n ∧ z ≠ s
~~~

## S2

`Recheck.Enz.selfDependency`　[Lean 声明与证明](../checks/Enz.lean#L23) · [原条 0972](../entries/05-Enz.md#0972)

只说每一项都有条件，仍可每一项都只以自己为条件。

**范围**　“后退”若要求新项，就得约束关系。原证明所选后继例满足更强条件。

~~~text
∃ (r : Bool → Bool → Prop), (∀ (i : Bool), ∃ (j : Bool), r i j) ∧ (∀ (i j : Bool), r i j → i = j) ∧ ¬∃ (i : Bool), ∀ (j : Bool), ¬r i j
~~~

## S3

`Recheck.Enz.oneTrueOneFalse`　[Lean 声明与证明](../checks/Enz.lean#L29) · [原条 0980](../entries/05-Enz.md#0980)

可让在场的两项一真一假。从在场读数不能恢复其真假。

**范围**　增加的真例排除了一律为假的常值解释。

~~~text
∃ (p : Bool → Prop), ∃ (t : Bool → Prop), (∀ (i : Bool), p i) ∧ t true ∧ ¬t false ∧ ¬∃ (read : Prop → Prop), ∀ (i : Bool), read (p i) ↔ t i
~~~

## S4

`Recheck.Enz.deficientRecords`　[Lean 声明与证明](../checks/Enz.lean#L37) · [原条 0985](../entries/05-Enz.md#0985)

同值重复能留住首项并辨认输入，却不出现相反项。固定给出同一对则在相应输入上不能辨认起点。

**范围**　三项检验分别施于同一记录。有些失败联合发生，未断言三者相互独立。

~~~text
∀ (x : Bool), PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (i, i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.abstract ∧ ¬PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (i, i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.dialectical ∧ PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (i, i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.speculative ∧ ¬PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (x : Bool) => (false, true)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.speculative ∧ ¬PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (!i, !i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.abstract
~~~

## S5

`Recheck.Enz.recoverPair`　[Lean 声明与证明](../checks/Enz.lean#L50) · [原条 0987](../entries/05-Enz.md#0987)

若完全遵照原项和其反转成对的编码，仅给出第一项就能复原整对。任意配对上办不到。

**范围**　“由知性记录读不出结果”需留下不同的后续可能。当前二值例把后续固定了。

~~~text
(∃ (read : Bool → Bool × Bool), ∀ (x : Bool), read (PhilosophyLean.HegelEncyclopedia.LogicEntry.understandingOnly x) = PhilosophyLean.HegelEncyclopedia.LogicEntry.determinateResult x) ∧ ¬∃ (read : Bool → Bool × Bool), ∀ (p : Bool × Bool), read p.fst = p
~~~

## S6

`Recheck.Enz.separateDirections`　[Lean 声明与证明](../checks/Enz.lean#L59) · [原条 0989](../entries/05-Enz.md#0989)

可有一次外展而无相应内入，也可有一次内入而无相应外展，两方向还可同在。

**范围**　关系分别给定时三种组合都可构造，若从同一运动定义二者，需另查相互约束。

~~~text
∃ (out : Nat → Nat → Prop), ∃ (back : Nat → Nat → Prop), (out 0 1 ∧ ¬back 1 0) ∧ (back 2 1 ∧ ¬out 1 2) ∧ out 2 3 ∧ back 3 2
~~~

## S7

`Recheck.Enz.threeOnARoute`　[Lean 声明与证明](../checks/Enz.lean#L67) · [原条 0990](../entries/05-Enz.md#0990)

有三个不同位置且沿一步关系可从第一到第二再到第三，仍可没有从第三到第一的一步。

**范围**　原先的空关系见证可以替换为严格递增的实路。

~~~text
∃ (r : Nat → Nat → Prop), ∃ (a : Nat), ∃ (b : Nat), ∃ (c : Nat), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ r a b ∧ r b c ∧ ¬r c a
~~~

## S8

`Recheck.Enz.mediatedHasAPrior`　[Lean 声明与证明](../checks/Enz.lean#L74) · [原条 0991](../entries/05-Enz.md#0991)

若“第一”指没有先行项，则一段中介关系的终点不可能是第一项。反向的推断还需要每个有先行项者都有两步来路。

**范围**　先后只取一个给定关系。这里把是否有前驱和是否不同明确分开。

~~~text
∀ {X : Type} (precedes : X → X → Prop) (x : X), ((∃ (a : X), ∃ (b : X), precedes a b ∧ precedes b x) → ¬∀ (t : X), ¬precedes t x) ∧ (((¬∀ (t : X), ¬precedes t x) → ∃ (a : X), ∃ (b : X), precedes a b ∧ precedes b x) ↔ (∃ (t : X), precedes t x) → ∃ (a : X), ∃ (b : X), precedes a b ∧ precedes b x)
~~~

## S9

`Recheck.Enz.emptyHasNoArrow`　[Lean 声明与证明](../checks/Enz.lean#L89) · [原条 0995](../entries/05-Enz.md#0995)

若过渡仅依起点所具有的规定且没有到自己的过渡，则两个同样空的起点之间无论哪个方向都走不通。

**范围**　这标明了试图单凭空规定表给出有向过渡的代价。没有排除通过别的规定发生的运动。

~~~text
∀ {P X : Type} {d : P → X → Prop} {r : X → X → Prop} {x y : X}, (∀ (p : P), ¬d p x) → (∀ (p : P), ¬d p y) → (∀ (a b c : X), (∀ (p : P), d p a ↔ d p b) → r a c → r b c) → (∀ (a : X), ¬r a a) → ¬r x y ∧ ¬r y x
~~~

## S10

`Recheck.Enz.lowerAfterExpansion`　[Lean 声明与证明](../checks/Enz.lean#L98) · [原条 1058](../entries/05-Enz.md#1058)

正重量不变且初始体积为正时，严格扩张使新体积也为正，并使新比重严格较小。

**范围**　正分母时用交叉积比较新旧两个比值。这个推断没有假设加热必然使体积增大。

~~~text
∀ {w v z : Nat}, 0 < w → 0 < v → v < z → 0 < z ∧ w * v < w * z ∧ ¬PhilosophyLean.HegelEncyclopedia.EqualDensity w v w z
~~~

## S11

`Recheck.Enz.whoIsBound`　[Lean 声明与证明](../checks/Enz.lean#L103) · [原条 1076](../entries/05-Enz.md#1076)

即使我的每一项权利和别人的义务按同一事项相应，我仍可能只有这项权利而没有对任何人的同项义务。

**范围**　同一主体如何既享有这项权利又负有义务，需要另写主体与自由意志内容的关系。

~~~text
∃ (right : Bool → Bool → Unit → Prop), ∃ (duty : Bool → Bool → Unit → Prop), (∀ (a b : Bool) (i : Unit), right a b i ↔ duty b a i) ∧ right false true () ∧ (∀ (b : Bool), ¬duty false b ()) ∧ duty true false ()
~~~

## S12

`Recheck.Enz.unevenWelfare`　[Lean 声明与证明](../checks/Enz.lean#L111) · [原条 1086](../entries/05-Enz.md#1086)

可以两项权利同样有保障，福利却一项有一项缺。

**范围**　这个反例保留了有福利的正例，仍未给出福利怎样由制度提供。

~~~text
∃ (right : Bool → Prop), ∃ (welfare : Bool → Prop), (∀ (x : Bool), right x) ∧ welfare true ∧ ¬welfare false ∧ ¬PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.Determined right welfare
~~~

## S13

`Recheck.Enz.alongSquares`　[Lean 声明与证明](../checks/Enz.lean#L119) · [原条 1104](../entries/05-Enz.md#1104)

限定在非负整数时刻的同一条平方轨迹上，只给当前位置就可唯一确定下一位置。

**范围**　此时位置已足以恢复时刻。原反例允许同一位置配上不同步差，不在这条轨迹之内。

~~~text
∃ (move : Nat → Option Nat), ∀ (t : Nat), move (t * t) = some ((t + 1) * (t + 1))
~~~

## S14

`Recheck.Enz.originalFractions`　[Lean 声明与证明](../checks/Enz.lean#L134) · [原条 1132](../entries/05-Enz.md#1132)

同以一年若干等份计，能精确写出半、四分之三和五分之四时，份数必为二十的倍数，反之也成立。原例的四个年数在二十分格上依次为五十、五十五、五十六、六十。

**范围**　分格是为逐项复核原例所选的度量。把金额从年数中分开，未作罚金与刑期的换算。

~~~text
∀ (n : Nat), ((∃ (a : Nat), ∃ (b : Nat), ∃ (c : Nat), 2 * a = n ∧ 4 * b = 3 * n ∧ 5 * c = 4 * n) ↔ 20 ∣ n) ∧ 2 * 50 = (2 * 2 + 1) * 20 ∧ 4 * 55 = (4 * 2 + 3) * 20 ∧ 5 * 56 = (5 * 2 + 4) * 20 ∧ 60 = 3 * 20
~~~

## S15

`Recheck.Enz.middleUnderdetermined`　[Lean 声明与证明](../checks/Enz.lean#L146) · [原条 1132](../entries/05-Enz.md#1132)

同在原书给出的四个备选年数中取值，刑期随等级严格增加、最低最高两端又固定，中等刑期仍有两种不同选法。

**范围**　两种选法只差二十分之一年。轻、中、重三级为强于原例的附加约束。

~~~text
∃ (f : Fin 3 → Nat), ∃ (g : Fin 3 → Nat), (∀ (i : Fin 3), (f i = 50 ∨ f i = 55 ∨ f i = 56 ∨ f i = 60) ∧ (g i = 50 ∨ g i = 55 ∨ g i = 56 ∨ g i = 60)) ∧ (∀ (i j : Fin 3), i < j → f i < f j ∧ g i < g j) ∧ f 0 = g 0 ∧ f 2 = g 2 ∧ f 1 + 1 = g 1
~~~

## S16

`Recheck.Enz.whenSubjectCanBeOmitted`　[Lean 声明与证明](../checks/Enz.lean#L157) · [原条 1148](../entries/05-Enz.md#1148)

先让所说的内容可以随主项和谓项而定。恰当固定谓项、换主项总不改内容时，才可只凭谓项表达它。

**范围**　可取拥有这种内容的某个主项作存在判准，主项域为空也相容。是否可略去主项成了待验的条件。

~~~text
∀ {A P : Type} (c : A → P → Prop), (∃ (f : P → Prop), ∀ (a : A) (p : P), c a p ↔ f p) ↔ ∀ (p : P) (a b : A), c a p ↔ c b p
~~~

## S17

`Recheck.Enz.immediateLeaves`　[Lean 声明与证明](../checks/Enz.lean#L179) · [原条 1155](../entries/05-Enz.md#1155)

在这种双前提的有限根据树中，未再推证的直接前提出现次数总比推论次数多一。

**范围**　相同前提若在两支出现要数两次。若允许共享子证的图，应另行计算。

~~~text
∀ (t : PhilosophyLean.HegelSyllogism.Grounding), Recheck.Enz.unproved t = Recheck.Enz.inferences t + 1
~~~

## S18

`Recheck.Enz.Orbit.periodLaw`　[Lean 声明与证明](../checks/Enz.lean#L197) · [原条 1055](../entries/05-Enz.md#1055)

有两条正通径，短轴平方各等于长轴乘通径时，代入两椭圆的面积比，周期与长轴的关系可向两个方向换算。

**范围**　通径与面积速度的关系来自命题十四及等时扫过面积的比较。这里只算最后一步。

~~~text
∀ {x b l t y d m u : Nat}, 0 < l → 0 < m → b * b = x * l → d * d = y * m → (Recheck.Enz.Orbit.areaRelation x b l t y d m u ↔ x * x * x * (u * u) = y * y * y * (t * t))
~~~

## S19

`Recheck.Enz.Orbit.scale`　[Lean 声明与证明](../checks/Enz.lean#L213)

任给自然数 q、a、b，若 q 为正，则方程 au＋qv＝bu 有正整数解 u、v，当且仅当 a 小于 b。

**范围**　检验比例能否取正值。轨道的几何解释还要另外读所代入的量。

~~~text
∀ {q a b : Nat}, 0 < q → (Recheck.Enz.Orbit.solution q a b ↔ a < b)
~~~

## S20

`Recheck.Enz.Orbit.conics`　[Lean 声明与证明](../checks/Enz.lean#L225) · [原条 1055](../entries/05-Enz.md#1055)

让第二焦点到 P 的距离取正有理值。两个方向各有有限解的条件对应通径严格小于、大于临界值。等号时两式都无解。

**范围**　牛顿判定圆锥曲线种类还用焦点的位置以及极限图形。缺少有限解本身没有构造抛物线。

~~~text
∀ {p l c : Nat}, 0 < p → 0 < l → (Recheck.Enz.Orbit.solution (l * p) l c ↔ l < c) ∧ (Recheck.Enz.Orbit.solution (l * p) c l ↔ c < l) ∧ (¬Recheck.Enz.Orbit.solution (l * p) l c ∧ ¬Recheck.Enz.Orbit.solution (l * p) c l ↔ l = c)
~~~

## S21

`Recheck.Enz.Orbit.speed`　[Lean 声明与证明](../checks/Enz.lean#L234) · [原条 1055](../entries/05-Enz.md#1055)

在顶点以同半径的圆周速度作参照，通径小于四倍距离，恰好当给定速度的平方小于圆周速度平方的两倍。

**范围**　已假定推论二的速度比，取非零距离和非零参照速度。没有把平方律直接用于瞬时半径。

~~~text
∀ {p l w v : Nat}, 0 < p → 0 < w → l * (w * w) = 2 * p * (v * v) → (l < 4 * p ↔ v * v < 2 * (w * w)) ∧ (4 * p < l ↔ 2 * (w * w) < v * v)
~~~

## S22

`Recheck.Enz.Orbit.vertex`　[Lean 声明与证明](../checks/Enz.lean#L246) · [原条 1055](../entries/05-Enz.md#1055)

在圆周速度给出通径二倍于距离的情形，取正确的四倍，解的距离正等于原距离。若只取二倍就没有正的有限解。

**范围**　检验 1687 年初版第 60 页推论一第一行比例中的漏项。该页紧接着的顶点比例已用四倍。

~~~text
∀ {p : Nat}, 0 < p → Recheck.Enz.Orbit.solution (2 * p * p) (2 * p) (4 * p) ∧ ¬Recheck.Enz.Orbit.solution (2 * p * p) (2 * p) (2 * p) ∧ ∀ (u v : Nat), 2 * p * u + 2 * p * p * v = 4 * p * u → u = p * v
~~~

## S23

`Recheck.Enz.Orbit.threeSpeeds`　[Lean 声明与证明](../checks/Enz.lean#L261) · [原条 1055](../entries/05-Enz.md#1055)

固定距离为二，圆周速度为二，给定速度一、二、三各有通径一、四、九，三落在临界值的另一边。

**范围**　这三例只检验严格不等式。速度平方为圆周速度平方两倍时的等号由上式核对。

~~~text
(∀ (v : Nat), v * v * (2 * 2) = 2 * 2 * (v * v)) ∧ Recheck.Enz.Orbit.solution (1 * 2) 1 8 ∧ Recheck.Enz.Orbit.solution (4 * 2) 4 8 ∧ Recheck.Enz.Orbit.solution (9 * 2) 8 9 ∧ ¬Recheck.Enz.Orbit.solution (8 * 2) 8 8
~~~
