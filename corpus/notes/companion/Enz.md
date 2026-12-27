# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　Enz

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Enz.lean)

## S1

`Recheck.Enz.fourthPlace`　[Lean 声明与证明](../checks/Enz.lean#L8) · [原条 0939](../entries/05-Enz.md#0939)

可以有全部三位且两项规定互斥，仍有第四项与起始位同类却不等于三位中任何一项。

**范围**　取二值的有序对。只按两项规定分类确实没有区分同类中多个成员的力量。

~~~text
∃ (outside : Bool × Bool → Prop), ∃ (returned : Bool × Bool → Prop), ∃ (l : Bool × Bool), ∃ (n : Bool × Bool), ∃ (s : Bool × Bool), ∃ (z : Bool × Bool), (¬outside l ∧ ¬returned l) ∧ outside n ∧ returned s ∧ (∀ (x : Bool × Bool), outside x → ¬returned x) ∧ PhilosophyLean.HegelEncyclopedia.Introduction.Profile outside returned z l ∧ z ≠ l ∧ z ≠ n ∧ z ≠ s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Prod Bool Bool → Prop) fun (outside : Prod Bool Bool → Prop) => @Exists (Prod Bool Bool → Prop) fun (returned : Prod Bool Bool → Prop) => @Exists (Prod Bool Bool) fun (l : Prod Bool Bool) => @Exists (Prod Bool Bool) fun (n : Prod Bool Bool) => @Exists (Prod Bool Bool) fun (s : Prod Bool Bool) => @Exists (Prod Bool Bool) fun (z : Prod Bool Bool) => And (And (Not (outside l)) (Not (returned l))) (And (outside n) (And (returned s) (And (∀ (x : Prod Bool Bool), outside x → Not (returned x)) (And (@PhilosophyLean.HegelEncyclopedia.Introduction.Profile (Prod Bool Bool) outside returned z l) (And (@Ne (Prod Bool Bool) z l) (And (@Ne (Prod Bool Bool) z n) (@Ne (Prod Bool Bool) z s)))))))
~~~

</details>

## S2

`Recheck.Enz.selfDependency`　[Lean 声明与证明](../checks/Enz.lean#L23) · [原条 0972](../entries/05-Enz.md#0972)

只说每一项都有条件，仍可每一项都只以自己为条件。

**范围**　“后退”若要求新项，就得约束关系。原证明所选后继例满足更强条件。

~~~text
∃ (r : Bool → Bool → Prop), (∀ (i : Bool), ∃ (j : Bool), r i j) ∧ (∀ (i j : Bool), r i j → i = j) ∧ ¬∃ (i : Bool), ∀ (j : Bool), ¬r i j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (r : Bool → Bool → Prop) => And (∀ (i : Bool), @Exists Bool fun (j : Bool) => r i j) (And (∀ (i j : Bool), r i j → @Eq Bool i j) (Not (@Exists Bool fun (i : Bool) => ∀ (j : Bool), Not (r i j))))
~~~

</details>

## S3

`Recheck.Enz.oneTrueOneFalse`　[Lean 声明与证明](../checks/Enz.lean#L29) · [原条 0980](../entries/05-Enz.md#0980)

可让在场的两项一真一假。从在场读数不能恢复其真假。

**范围**　增加的真例排除了一律为假的常值解释。

~~~text
∃ (p : Bool → Prop), ∃ (t : Bool → Prop), (∀ (i : Bool), p i) ∧ t true ∧ ¬t false ∧ ¬∃ (read : Prop → Prop), ∀ (i : Bool), read (p i) ↔ t i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (p : Bool → Prop) => @Exists (Bool → Prop) fun (t : Bool → Prop) => And (∀ (i : Bool), p i) (And (t true) (And (Not (t false)) (Not (@Exists (Prop → Prop) fun (read : Prop → Prop) => ∀ (i : Bool), Iff (read (p i)) (t i)))))
~~~

</details>

## S4

`Recheck.Enz.deficientRecords`　[Lean 声明与证明](../checks/Enz.lean#L37) · [原条 0985](../entries/05-Enz.md#0985)

对每个布尔输入 x，重复写 x 的记录首位保留输入，第二位不与它相反，整对能辨认输入。固定写成 (假,真) 的记录不能据此认出 x，重复写 x 的反值则首位不保留 x。

**范围**　三项检验分别施于同一记录。有些失败联合发生，未断言三者相互独立。

~~~text
∀ (x : Bool), PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (i, i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.abstract ∧ ¬PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (i, i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.dialectical ∧ PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (i, i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.speculative ∧ ¬PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (x : Bool) => (false, true)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.speculative ∧ ¬PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => (!i, !i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.abstract
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Bool), And (PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => @Prod.mk Bool Bool i i) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.abstract) (And (Not (PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => @Prod.mk Bool Bool i i) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.dialectical)) (And (PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => @Prod.mk Bool Bool i i) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.speculative) (And (Not (PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (x : Bool) => @Prod.mk Bool Bool false true) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.speculative)) (Not (PhilosophyLean.HegelEncyclopedia.LogicEntry.sideIn (fun (i : Bool) => @Prod.mk Bool Bool (not i) (not i)) x PhilosophyLean.HegelEncyclopedia.LogicEntry.LogicalSide.abstract)))))
~~~

</details>

## S5

`Recheck.Enz.recoverPair`　[Lean 声明与证明](../checks/Enz.lean#L50) · [原条 0987](../entries/05-Enz.md#0987)

若完全遵照原项和其反转成对的编码，仅给出第一项就能复原整对。任意配对上办不到。

**范围**　“由知性记录读不出结果”需留下不同的后续可能。当前二值例把后续固定了。

~~~text
(∃ (read : Bool → Bool × Bool), ∀ (x : Bool), read (PhilosophyLean.HegelEncyclopedia.LogicEntry.understandingOnly x) = PhilosophyLean.HegelEncyclopedia.LogicEntry.determinateResult x) ∧ ¬∃ (read : Bool → Bool × Bool), ∀ (p : Bool × Bool), read p.fst = p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Exists (Bool → Prod Bool Bool) fun (read : Bool → Prod Bool Bool) => ∀ (x : Bool), @Eq (Prod Bool Bool) (read (PhilosophyLean.HegelEncyclopedia.LogicEntry.understandingOnly x)) (PhilosophyLean.HegelEncyclopedia.LogicEntry.determinateResult x)) (Not (@Exists (Bool → Prod Bool Bool) fun (read : Bool → Prod Bool Bool) => ∀ (p : Prod Bool Bool), @Eq (Prod Bool Bool) (read (@Prod.fst Bool Bool p)) p))
~~~

</details>

## S6

`Recheck.Enz.separateDirections`　[Lean 声明与证明](../checks/Enz.lean#L59) · [原条 0989](../entries/05-Enz.md#0989)

可有一次外展而无相应内入，也可有一次内入而无相应外展，两方向还可同在。

**范围**　关系分别给定时三种组合都可构造，若从同一运动定义二者，需另查相互约束。

~~~text
∃ (out : Nat → Nat → Prop), ∃ (back : Nat → Nat → Prop), (out 0 1 ∧ ¬back 1 0) ∧ (back 2 1 ∧ ¬out 1 2) ∧ out 2 3 ∧ back 3 2
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (out : Nat → Nat → Prop) => @Exists (Nat → Nat → Prop) fun (back : Nat → Nat → Prop) => And (And (out 0 1) (Not (back 1 0))) (And (And (back 2 1) (Not (out 1 2))) (And (out 2 3) (back 3 2)))
~~~

</details>

## S7

`Recheck.Enz.threeOnARoute`　[Lean 声明与证明](../checks/Enz.lean#L67) · [原条 0990](../entries/05-Enz.md#0990)

有三个不同位置且沿一步关系可从第一到第二再到第三，仍可没有从第三到第一的一步。

**范围**　原先的空关系见证可以替换为严格递增的实路。

~~~text
∃ (r : Nat → Nat → Prop), ∃ (a : Nat), ∃ (b : Nat), ∃ (c : Nat), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ r a b ∧ r b c ∧ ¬r c a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (r : Nat → Nat → Prop) => @Exists Nat fun (a : Nat) => @Exists Nat fun (b : Nat) => @Exists Nat fun (c : Nat) => And (@Ne Nat a b) (And (@Ne Nat b c) (And (@Ne Nat a c) (And (r a b) (And (r b c) (Not (r c a))))))
~~~

</details>

## S8

`Recheck.Enz.mediatedHasAPrior`　[Lean 声明与证明](../checks/Enz.lean#L74) · [原条 0991](../entries/05-Enz.md#0991)

任给先后关系和 x，若有两步通到 x，就不能说没有任何项先于 x。「若不能说没有任何项先于 x，就有两步通到 x」成立，当且仅当「若确有一项先于 x，就有两步通到 x」成立。

**范围**　先后只取一个给定关系。这里把是否有前驱和是否不同明确分开。

~~~text
∀ {X : Type} (precedes : X → X → Prop) (x : X), ((∃ (a : X), ∃ (b : X), precedes a b ∧ precedes b x) → ¬∀ (t : X), ¬precedes t x) ∧ (((¬∀ (t : X), ¬precedes t x) → ∃ (a : X), ∃ (b : X), precedes a b ∧ precedes b x) ↔ (∃ (t : X), precedes t x) → ∃ (a : X), ∃ (b : X), precedes a b ∧ precedes b x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (precedes : X → X → Prop) (x : X), And ((@Exists X fun (a : X) => @Exists X fun (b : X) => And (precedes a b) (precedes b x)) → Not (∀ (t : X), Not (precedes t x))) (Iff (Not (∀ (t : X), Not (precedes t x)) → @Exists X fun (a : X) => @Exists X fun (b : X) => And (precedes a b) (precedes b x)) ((@Exists X fun (t : X) => precedes t x) → @Exists X fun (a : X) => @Exists X fun (b : X) => And (precedes a b) (precedes b x)))
~~~

</details>

## S9

`Recheck.Enz.emptyHasNoArrow`　[Lean 声明与证明](../checks/Enz.lean#L89) · [原条 0995](../entries/05-Enz.md#0995)

若过渡仅依起点所具有的规定且没有到自己的过渡，则两个同样空的起点之间无论哪个方向都走不通。

**范围**　这标明了试图单凭空规定表给出有向过渡的代价。没有排除通过别的规定发生的运动。

~~~text
∀ {P X : Type} {d : P → X → Prop} {r : X → X → Prop} {x y : X}, (∀ (p : P), ¬d p x) → (∀ (p : P), ¬d p y) → (∀ (a b c : X), (∀ (p : P), d p a ↔ d p b) → r a c → r b c) → (∀ (a : X), ¬r a a) → ¬r x y ∧ ¬r y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P X : Type} {d : P → X → Prop} {r : X → X → Prop} {x y : X}, (∀ (p : P), Not (d p x)) → (∀ (p : P), Not (d p y)) → (∀ (a b c : X), (∀ (p : P), Iff (d p a) (d p b)) → r a c → r b c) → (∀ (a : X), Not (r a a)) → And (Not (r x y)) (Not (r y x))
~~~

</details>

## S10

`Recheck.Enz.lowerAfterExpansion`　[Lean 声明与证明](../checks/Enz.lean#L98) · [原条 1058](../entries/05-Enz.md#1058)

正重量不变且初始体积为正时，严格扩张使新体积也为正，并使新比重严格较小。

**范围**　正分母时用交叉积比较新旧两个比值。这个推断没有假设加热必然使体积增大。

~~~text
∀ {w v z : Nat}, 0 < w → 0 < v → v < z → 0 < z ∧ w * v < w * z ∧ ¬PhilosophyLean.HegelEncyclopedia.EqualDensity w v w z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {w v z : Nat}, @LT.lt Nat instLTNat 0 w → @LT.lt Nat instLTNat 0 v → @LT.lt Nat instLTNat v z → And (@LT.lt Nat instLTNat 0 z) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w z)) (Not (PhilosophyLean.HegelEncyclopedia.EqualDensity w v w z)))
~~~

</details>

## S11

`Recheck.Enz.whoIsBound`　[Lean 声明与证明](../checks/Enz.lean#L103) · [原条 1076](../entries/05-Enz.md#1076)

就两个人和一件事可以安排权利与义务，使任意一方对另一方有权利当且仅当对方对他负有同项义务。甲（false）对乙（true）有此权利，乙对甲负有此义务，甲却不对任何人负同项义务。

**范围**　同一主体如何既享有这项权利又负有义务，需要另写主体与自由意志内容的关系。

~~~text
∃ (right : Bool → Bool → Unit → Prop), ∃ (duty : Bool → Bool → Unit → Prop), (∀ (a b : Bool) (i : Unit), right a b i ↔ duty b a i) ∧ right false true () ∧ (∀ (b : Bool), ¬duty false b ()) ∧ duty true false ()
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Unit → Prop) fun (right : Bool → Bool → Unit → Prop) => @Exists (Bool → Bool → Unit → Prop) fun (duty : Bool → Bool → Unit → Prop) => And (∀ (a b : Bool) (i : Unit), Iff (right a b i) (duty b a i)) (And (right false true Unit.unit) (And (∀ (b : Bool), Not (duty false b Unit.unit)) (duty true false Unit.unit)))
~~~

</details>

## S12

`Recheck.Enz.unevenWelfare`　[Lean 声明与证明](../checks/Enz.lean#L111) · [原条 1086](../entries/05-Enz.md#1086)

可以两项权利同样有保障，福利却一项有一项缺。

**范围**　这个反例保留了有福利的正例，仍未给出福利怎样由制度提供。

~~~text
∃ (right : Bool → Prop), ∃ (welfare : Bool → Prop), (∀ (x : Bool), right x) ∧ welfare true ∧ ¬welfare false ∧ ¬PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.Determined right welfare
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (right : Bool → Prop) => @Exists (Bool → Prop) fun (welfare : Bool → Prop) => And (∀ (x : Bool), right x) (And (welfare true) (And (Not (welfare false)) (Not (@PhilosophyLean.HegelEncyclopedia.ThroughTheSystem.Determined Bool Prop right welfare))))
~~~

</details>

## S13

`Recheck.Enz.alongSquares`　[Lean 声明与证明](../checks/Enz.lean#L119) · [原条 1104](../entries/05-Enz.md#1104)

限定在非负整数时刻的同一条平方轨迹上，只给当前位置就可唯一确定下一位置。

**范围**　此时位置已足以恢复时刻。原反例允许同一位置配上不同步差，不在这条轨迹之内。

~~~text
∃ (move : Nat → Option Nat), ∀ (t : Nat), move (t * t) = some ((t + 1) * (t + 1))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Option Nat) fun (move : Nat → Option Nat) => ∀ (t : Nat), @Eq (Option Nat) (move (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) t t)) (@some Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) t 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) t 1)))
~~~

</details>

## S14

`Recheck.Enz.originalFractions`　[Lean 声明与证明](../checks/Enz.lean#L134) · [原条 1132](../entries/05-Enz.md#1132)

同以一年若干等份计，能精确写出半、四分之三和五分之四时，份数必为二十的倍数，反之也成立。原例的四个年数在二十分格上依次为五十、五十五、五十六、六十。

**范围**　分格是为逐项复核原例所选的度量。把金额从年数中分开，未作罚金与刑期的换算。

~~~text
∀ (n : Nat), ((∃ (a : Nat), ∃ (b : Nat), ∃ (c : Nat), 2 * a = n ∧ 4 * b = 3 * n ∧ 5 * c = 4 * n) ↔ 20 ∣ n) ∧ 2 * 50 = (2 * 2 + 1) * 20 ∧ 4 * 55 = (4 * 2 + 3) * 20 ∧ 5 * 56 = (5 * 2 + 4) * 20 ∧ 60 = 3 * 20
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), And (Iff (@Exists Nat fun (a : Nat) => @Exists Nat fun (b : Nat) => @Exists Nat fun (c : Nat) => And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 a) n) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 b) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 n)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 5 c) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 n)))) (@Dvd.dvd Nat Nat.instDvd 20 n)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 50) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 2) 1) 20)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 55) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 2) 3) 20)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 5 56) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 5 2) 4) 20)) (@Eq Nat 60 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 20)))))
~~~

</details>

## S15

`Recheck.Enz.middleUnderdetermined`　[Lean 声明与证明](../checks/Enz.lean#L146) · [原条 1132](../entries/05-Enz.md#1132)

同在原书给出的四个备选年数中取值，刑期随等级严格增加、最低最高两端又固定，中等刑期仍有两种不同选法。

**范围**　两种选法只差二十分之一年。轻、中、重三级为强于原例的附加约束。

~~~text
∃ (f : Fin 3 → Nat), ∃ (g : Fin 3 → Nat), (∀ (i : Fin 3), (f i = 50 ∨ f i = 55 ∨ f i = 56 ∨ f i = 60) ∧ (g i = 50 ∨ g i = 55 ∨ g i = 56 ∨ g i = 60)) ∧ (∀ (i j : Fin 3), i < j → f i < f j ∧ g i < g j) ∧ f 0 = g 0 ∧ f 2 = g 2 ∧ f 1 + 1 = g 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Fin 3 → Nat) fun (f : Fin 3 → Nat) => @Exists (Fin 3 → Nat) fun (g : Fin 3 → Nat) => And (∀ (i : Fin 3), And (Or (@Eq Nat (f i) 50) (Or (@Eq Nat (f i) 55) (Or (@Eq Nat (f i) 56) (@Eq Nat (f i) 60)))) (Or (@Eq Nat (g i) 50) (Or (@Eq Nat (g i) 55) (Or (@Eq Nat (g i) 56) (@Eq Nat (g i) 60))))) (And (∀ (i j : Fin 3), @LT.lt (Fin 3) (@instLTFin 3) i j → And (@LT.lt Nat instLTNat (f i) (f j)) (@LT.lt Nat instLTNat (g i) (g j))) (And (@Eq Nat (f 0) (g 0)) (And (@Eq Nat (f 2) (g 2)) (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (f 1) 1) (g 1)))))
~~~

</details>

## S16

`Recheck.Enz.whenSubjectCanBeOmitted`　[Lean 声明与证明](../checks/Enz.lean#L157) · [原条 1148](../entries/05-Enz.md#1148)

先让所说的内容可以随主项和谓项而定。恰当固定谓项、换主项总不改内容时，才可只凭谓项表达它。

**范围**　可取拥有这种内容的某个主项作存在判准，主项域为空也相容。是否可略去主项成了待验的条件。

~~~text
∀ {A P : Type} (c : A → P → Prop), (∃ (f : P → Prop), ∀ (a : A) (p : P), c a p ↔ f p) ↔ ∀ (p : P) (a b : A), c a p ↔ c b p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A P : Type} (c : A → P → Prop), Iff (@Exists (P → Prop) fun (f : P → Prop) => ∀ (a : A) (p : P), Iff (c a p) (f p)) (∀ (p : P) (a b : A), Iff (c a p) (c b p))
~~~

</details>

## S17

`Recheck.Enz.immediateLeaves`　[Lean 声明与证明](../checks/Enz.lean#L179) · [原条 1155](../entries/05-Enz.md#1155)

在这种双前提的有限根据树中，未再推证的直接前提出现次数总比推论次数多一。

**范围**　相同前提若在两支出现要数两次。若允许共享子证的图，应另行计算。

~~~text
∀ (t : PhilosophyLean.HegelSyllogism.Grounding), Recheck.Enz.unproved t = Recheck.Enz.inferences t + 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (t : PhilosophyLean.HegelSyllogism.Grounding), @Eq Nat (Recheck.Enz.unproved t) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Recheck.Enz.inferences t) 1)
~~~

</details>

## S18

`Recheck.Enz.Orbit.periodLaw`　[Lean 声明与证明](../checks/Enz.lean#L197) · [原条 1055](../entries/05-Enz.md#1055)

两椭圆的长轴、短轴、通径、周期分别以自然数 x、b、l、t 和 y、d、m、u 表示。若 l、m 为正且 b²=xl、d²=ym，则面积比例式 (xb)²mu²=(yd)²lt² 等价于 x³u²=y³t²。

**范围**　通径与面积速度的关系来自命题十四及等时扫过面积的比较。这里只算最后一步。

~~~text
∀ {x b l t y d m u : Nat}, 0 < l → 0 < m → b * b = x * l → d * d = y * m → (Recheck.Enz.Orbit.areaRelation x b l t y d m u ↔ x * x * x * (u * u) = y * y * y * (t * t))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x b l t y d m u : Nat}, @LT.lt Nat instLTNat 0 l → @LT.lt Nat instLTNat 0 m → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b b) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x l) → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) y m) → Iff (Recheck.Enz.Orbit.areaRelation x b l t y d m u) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x x) x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) u u)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) y y) y) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) t t)))
~~~

</details>

## S19

`Recheck.Enz.Orbit.scale`　[Lean 声明与证明](../checks/Enz.lean#L213)

任给自然数 q、a、b，若 q 为正，则方程 au＋qv＝bu 有正整数解 u、v，当且仅当 a 小于 b。

**范围**　检验比例能否取正值。轨道的几何解释还要另外读所代入的量。

~~~text
∀ {q a b : Nat}, 0 < q → (Recheck.Enz.Orbit.solution q a b ↔ a < b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {q a b : Nat}, @LT.lt Nat instLTNat 0 q → Iff (Recheck.Enz.Orbit.solution q a b) (@LT.lt Nat instLTNat a b)
~~~

</details>

## S20

`Recheck.Enz.Orbit.conics`　[Lean 声明与证明](../checks/Enz.lean#L225) · [原条 1055](../entries/05-Enz.md#1055)

设自然数 p、l 均为正，令通径为 l，临界值为 c。方程 lu+lpv=cu 有正整数解当且仅当 l\<c，方程 cu+lpv=lu 有正整数解当且仅当 c\<l。两式都无正整数解当且仅当 l=c。

**范围**　牛顿判定圆锥曲线种类还用焦点的位置以及极限图形。缺少有限解本身没有构造抛物线。

~~~text
∀ {p l c : Nat}, 0 < p → 0 < l → (Recheck.Enz.Orbit.solution (l * p) l c ↔ l < c) ∧ (Recheck.Enz.Orbit.solution (l * p) c l ↔ c < l) ∧ (¬Recheck.Enz.Orbit.solution (l * p) l c ∧ ¬Recheck.Enz.Orbit.solution (l * p) c l ↔ l = c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p l c : Nat}, @LT.lt Nat instLTNat 0 p → @LT.lt Nat instLTNat 0 l → And (Iff (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) l c) (@LT.lt Nat instLTNat l c)) (And (Iff (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) c l) (@LT.lt Nat instLTNat c l)) (Iff (And (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) l c)) (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) c l))) (@Eq Nat l c)))
~~~

</details>

## S21

`Recheck.Enz.Orbit.speed`　[Lean 声明与证明](../checks/Enz.lean#L234) · [原条 1055](../entries/05-Enz.md#1055)

设自然数 p、w 为正，通径 l 满足 lw²=2pv²。则 l 小于 4p 当且仅当 v² 小于 2w²，l 大于 4p 当且仅当 v² 大于 2w²。

**范围**　已假定推论二的速度比，取非零距离和非零参照速度。没有把平方律直接用于瞬时半径。

~~~text
∀ {p l w v : Nat}, 0 < p → 0 < w → l * (w * w) = 2 * p * (v * v) → (l < 4 * p ↔ v * v < 2 * (w * w)) ∧ (4 * p < l ↔ 2 * (w * w) < v * v)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p l w v : Nat}, @LT.lt Nat instLTNat 0 p → @LT.lt Nat instLTNat 0 w → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w w)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v)) → And (Iff (@LT.lt Nat instLTNat l (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p)) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w w)))) (Iff (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p) l) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w w)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v)))
~~~

</details>

## S22

`Recheck.Enz.Orbit.vertex`　[Lean 声明与证明](../checks/Enz.lean#L246) · [原条 1055](../entries/05-Enz.md#1055)

在圆周速度给出通径二倍于距离的情形，取正确的四倍，解的距离正等于原距离。若只取二倍就没有正的有限解。

**范围**　检验 1687 年初版第 60 页推论一第一行比例中的漏项。该页紧接着的顶点比例已用四倍。

~~~text
∀ {p : Nat}, 0 < p → Recheck.Enz.Orbit.solution (2 * p * p) (2 * p) (4 * p) ∧ ¬Recheck.Enz.Orbit.solution (2 * p * p) (2 * p) (2 * p) ∧ ∀ (u v : Nat), 2 * p * u + 2 * p * p * v = 4 * p * u → u = p * v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p : Nat}, @LT.lt Nat instLTNat 0 p → And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p)) (And (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p))) (∀ (u v : Nat), @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) u) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) p) v)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p) u) → @Eq Nat u (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p v)))
~~~

</details>

## S23

`Recheck.Enz.Orbit.threeSpeeds`　[Lean 声明与证明](../checks/Enz.lean#L261) · [原条 1055](../entries/05-Enz.md#1055)

任给自然数 v，有 v²×2²=2×2×v²。另对方程 au+qw=bu，取 (q,a,b) 为 (2,1,8)、(8,4,8)、(18,8,9) 时各有正整数解 (u,w)，取 (16,8,8) 时无正整数解。

**范围**　这三例只检验严格不等式。速度平方为圆周速度平方两倍时的等号由上式核对。

~~~text
(∀ (v : Nat), v * v * (2 * 2) = 2 * 2 * (v * v)) ∧ Recheck.Enz.Orbit.solution (1 * 2) 1 8 ∧ Recheck.Enz.Orbit.solution (4 * 2) 4 8 ∧ Recheck.Enz.Orbit.solution (9 * 2) 8 9 ∧ ¬Recheck.Enz.Orbit.solution (8 * 2) 8 8
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (v : Nat), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 2)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 2) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v))) (And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 1 2) 1 8) (And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 2) 4 8) (And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 9 2) 8 9) (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 2) 8 8)))))
~~~

</details>
