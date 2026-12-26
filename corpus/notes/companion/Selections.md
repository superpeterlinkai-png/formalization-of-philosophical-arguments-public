# 从有限子类到无穷进列的两次选择　·　Selections

[校记与原典位置](../Selections.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Selections.lean)

## S1

`Recheck.Selections.cancellationAlone`　[Lean 声明与证明](../checks/Selections.lean#L16) · [原条 2498](../entries/09-Russell.md#2498)

单元素域的恒等后继有消去性，却有不动点。

**范围**　罗素第 78 页所谓 n−1 在零处还需另外处理。此域不满足零不是后继。

~~~text
(PhilosophyLean.Russell.Book.Infinite.Inj fun (x : Unit) => x) ∧ ∃ (x : Unit), id x = x
~~~

## S2

`Recheck.Selections.nowhereFixed`　[Lean 声明与证明](../checks/Selections.lean#L20) · [原条 2498](../entries/09-Russell.md#2498)

从没有前驱的起点沿单射走有限步，每个到达的点都不等于它的后继。

**范围**　每步只消去一次后继。首步直接用起点条件，未用减法。

~~~text
∀ {A : Type u_1} (f : A → A), PhilosophyLean.Russell.Book.Infinite.Inj f → ∀ (z : A), (∀ (x : A), f x ≠ z) → ∀ (x : A), PhilosophyLean.Russell.Book.Posterity z f x → f x ≠ x
~~~

## S3

`Recheck.Selections.witness`　[Lean 声明与证明](../checks/Selections.lean#L25) · [原条 2499](../entries/09-Russell.md#2499)

明列排中律后，不动点禁令使每个归纳数都有成员类。

**范围**　若类束没有成员，其后继也没有。这里按外延认束，毋须给全部归纳数一同挑代表。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Infinite.Practical A → ∀ {N : PhilosophyLean.Russell.Book.Bundle A}, PhilosophyLean.Russell.Book.InductiveNumber N → ∃ (D : A → Prop), N D
~~~

## S4

`Recheck.Selections.flipDiagonal`　[Lean 声明与证明](../checks/Selections.lean#L35) · [原条 2523](../entries/09-Russell.md#2523)

翻转二值表的对角项所得的行，跟每一行在该行自己的位置有别。

**范围**　康托尔第 77 页用区间。此处指标可任意，甚至可以为空。

~~~text
∀ {A : Type u_1} (f : A → A → Bool) (x : A), (fun (t : A) => !f t t) x ≠ f x x
~~~

## S5

`Recheck.Selections.flipClass`　[Lean 声明与证明](../checks/Selections.lean#L41) · [原条 2523](../entries/09-Russell.md#2523)

取值为真的地方所成的类，在翻转对角值后恰好给出罗素漏配的子类。

**范围**　从二值表读出谓词不必先替任意命题判真值。

~~~text
∀ {A : Type u_1} (f : A → A → Bool) (x : A), (!f x x) = true ↔ ¬f x x = true
~~~

## S6

`Recheck.Selections.uniformData`　[Lean 声明与证明](../checks/Selections.lean#L46) · [原条 2522](../entries/09-Russell.md#2522)

给每个命题配一个判定项，等价于给命题域上的每个谓词配一张二值表。

**范围**　说的是整个配法所成的类型有项。没有给出可执行的通用程序。

~~~text
Nonempty ((p : Prop) → Decidable p) ↔ Nonempty ((P : Prop → Prop) → { f : Prop → Bool // ∀ (x : Prop), f x = true ↔ P x })
~~~

## S7

`Recheck.Selections.truthRelation`　[Lean 声明与证明](../checks/Selections.lean#L65) · [原条 2522](../entries/09-Russell.md#2522)

只用关系给命题配真值，处处有且仅有一个配值等价于排中律。

**范围**　从关系提取一个以任意命题为输入的布尔函数另有要求。未断言这样的函数能由程序实际计算。

~~~text
Recheck.Selections.EM ↔ ∀ (p : Prop), ∃ (b : Bool), (b = true ↔ p) ∧ ∀ (c : Bool), (c = true ↔ p) → c = b
~~~

## S8

`Recheck.Selections.peel`　[Lean 声明与证明](../checks/Selections.lean#L83) · [原条 2650](../entries/09-Russell.md#2650)

若一一配对中的两个成员相配，一并删去后仍然配尽两边。

**范围**　沿原关系限制论域。证明确保任取的一项各有对应者，无须先抽出整体函数。

~~~text
∀ {A : Type u_1} {F G : A → Prop} (m : PhilosophyLean.Frege.Matching (Subtype F) (Subtype G)) (x : Subtype F) (y : Subtype G), m.relates x y → PhilosophyLean.Frege.Equinumerous (PhilosophyLean.Frege.Book.without F x.val) (PhilosophyLean.Frege.Book.without G y.val)
~~~

## S9

`Recheck.Selections.extendPair`　[Lean 声明与证明](../checks/Selections.lean#L102) · [原条 2650](../entries/09-Russell.md#2650)

假定排中律。若 a 属于 F、b 属于 G，且 F 去掉 a 后与 G 去掉 b 后等势，则 F 与 G 等势。

**范围**　在新的一对和旧的关系之间作析取。要说明没有落单的项，用一次局部分类。

~~~text
∀ {A : Type u_1} {F G : A → Prop} {a b : A}, Recheck.Selections.EM → F a → G b → PhilosophyLean.Frege.Equinumerous (PhilosophyLean.Frege.Book.without F a) (PhilosophyLean.Frege.Book.without G b) → PhilosophyLean.Frege.Equinumerous F G
~~~

## S10

`Recheck.Selections.carry`　[Lean 声明与证明](../checks/Selections.lean#L132) · [原条 2650](../entries/09-Russell.md#2650)

按删去一项来数，能同数完的类配尽的类也能按同样的步数数完。

**范围**　到后继步才局部取得被删点的配偶。

~~~text
∀ {A : Type u_1} {F G : A → Prop} {n : Nat}, PhilosophyLean.Russell.Book.numeral A n F → PhilosophyLean.Frege.Equinumerous F G → PhilosophyLean.Russell.Book.numeral A n G
~~~

## S11

`Recheck.Selections.compareSize`　[Lean 声明与证明](../checks/Selections.lean#L147) · [原条 2650](../entries/09-Russell.md#2650)

在排中律下，若 F 和 G 都恰有 n 项，则二者等势。

**范围**　零步配两个空类。后继步逐次把一对放回。

~~~text
∀ {A : Type u_1} {F G : A → Prop} {n : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral A n F → PhilosophyLean.Russell.Book.numeral A n G → PhilosophyLean.Frege.Equinumerous F G
~~~

## S12

`Recheck.Selections.numbered`　[Lean 声明与证明](../checks/Selections.lean#L159) · [原条 2650](../entries/09-Russell.md#2650)

一个类的数是归纳数，当且仅当某个有限步数能数完该类。

**范围**　用后裔定义把归纳条件换成存在一个步数，在有代表的类束上解读。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → (PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F) ↔ ∃ (k : Nat), PhilosophyLean.Russell.Book.numeral A k F)
~~~

## S13

`Recheck.Selections.erase`　[Lean 声明与证明](../checks/Selections.lean#L173) · [原条 2651](../entries/09-Russell.md#2651)

从有 n＋1 项的类里任去一项，余下 n 项。

**范围**　用换序删除，不需要预先给出全类向有限序数的函数。

~~~text
∀ {A : Type u_1} {F : A → Prop} {a : A} {n : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral A (n + 1) F → F a → PhilosophyLean.Russell.Book.numeral A n (PhilosophyLean.Frege.Book.without F a)
~~~

## S14

`Recheck.Selections.noRoom`　[Lean 声明与证明](../checks/Selections.lean#L190) · [原条 2536](../entries/09-Russell.md#2536)

假定排中律。若 G 包含于 F，且 F、G 各有 n 项，则 F 也包含于 G。

**范围**　给出一方的删点次序，在另一方照删。

~~~text
∀ {A : Type u_1} {F G : A → Prop} {n : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Included G F → PhilosophyLean.Russell.Book.numeral A n F → PhilosophyLean.Russell.Book.numeral A n G → PhilosophyLean.Russell.Book.Included F G
~~~

## S15

`Recheck.Selections.noFinite`　[Lean 声明与证明](../checks/Selections.lean#L202) · [原条 2536](../entries/09-Russell.md#2536)

类与真部分配尽，便没有归纳数那么多项。

**范围**　这一方向只列出排中律。由对子类的有限归纳得出矛盾。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Infinite.Reflects F → ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F)
~~~

## S16

`Recheck.Selections.finitePart`　[Lean 声明与证明](../checks/Selections.lean#L209) · [原条 2650](../entries/09-Russell.md#2650)

假定排中律。若 F 的基数不是归纳数，则任给自然数 n，F 中都有一个恰含 n 项的子类。

**范围**　每次删去一个见证后剩余仍非归纳。量词只许一次给一个步数。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → ∀ (n : Nat), ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F) → ∃ (D : A → Prop), PhilosophyLean.Russell.Book.numeral A n D ∧ PhilosophyLean.Russell.Book.Included D F
~~~

## S17

`Recheck.Selections.unionCap`　[Lean 声明与证明](../checks/Selections.lean#L230) · [原条 2651](../entries/09-Russell.md#2651)

假定排中律。若 F 至多有 b 项而 G 恰有 n 项，则并集至多有 b+n 项。

**范围**　只约束并集中数得完的子类。给定项数的类可以跟先前的类重叠。

~~~text
∀ {A : Type u_1} {F G : A → Prop} {n : Nat}, Recheck.Selections.EM → ∀ {b : Nat}, PhilosophyLean.Russell.Book.Selections.AtMost F b → PhilosophyLean.Russell.Book.numeral A n G → PhilosophyLean.Russell.Book.Selections.AtMost (fun (x : A) => F x ∨ G x) (b + n)
~~~

## S18

`Recheck.Selections.budget`　[Lean 声明与证明](../checks/Selections.lean#L250) · [原条 2652](../entries/09-Russell.md#2652)

已选的前 n 类至多容下 1 到 n 的和那么多项。

**范围**　下标从零起。前零类的并为空。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → ∀ (D : Nat → A → Prop), (∀ (i : Nat), PhilosophyLean.Russell.Book.numeral A (i + 1) (D i)) → ∀ (n : Nat), PhilosophyLean.Russell.Book.Selections.AtMost (PhilosophyLean.Russell.Book.Selections.seenBefore D n) (PhilosophyLean.Russell.Book.Selections.total n)
~~~

## S19

`Recheck.Selections.earliest`　[Lean 声明与证明](../checks/Selections.lean#L274) · [原条 2653](../entries/09-Russell.md#2653)

在排中律下，若有不小于 k 的合格位置，就有最小的一个不小于 k 的合格位置。

**范围**　存在量词留在命题里。没有从一族存在证明中提取函数。

~~~text
Recheck.Selections.EM → ∀ (P : Nat → Prop) (k : Nat), (∃ (i : Nat), k ≤ i ∧ P i) → ∃ (i : Nat), Recheck.Selections.First P k i
~~~

## S20

`Recheck.Selections.byThen`　[Lean 声明与证明](../checks/Selections.lean#L284) · [原条 2653](../entries/09-Russell.md#2653)

假定排中律。若从零起编号的每个第 i 号类恰有 i+1 项，则任给 n，都有 n 至 total(n) 之间的一个编号 i（含两端），使某项在第 i 号类中首次出现。

**范围**　不能指定恰在该上界出现。保留首次时刻的关系形式。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → ∀ (D : Nat → A → Prop), (∀ (i : Nat), PhilosophyLean.Russell.Book.numeral A (i + 1) (D i)) → ∀ (n : Nat), ∃ (i : Nat), n ≤ i ∧ i ≤ PhilosophyLean.Russell.Book.Selections.total n ∧ ∃ (a : A), PhilosophyLean.Russell.Book.Selections.Fresh D i a
~~~

## S21

`Recheck.Selections.stageExists`　[Lean 声明与证明](../checks/Selections.lean#L305) · [原条 2654](../entries/09-Russell.md#2654)

任意晚仍有合格位置，因而筛后的每个位次有原位置。

**范围**　逐个证明有位置，未调用一般选取算子。

~~~text
∀ {P : Nat → Prop}, Recheck.Selections.EM → (∀ (n : Nat), ∃ (t : Nat), n ≤ t ∧ P t) → ∀ (k : Nat), ∃ (i : Nat), Recheck.Selections.Stage P k i
~~~

## S22

`Recheck.Selections.qualifies`　[Lean 声明与证明](../checks/Selections.lean#L315) · [原条 2654](../entries/09-Russell.md#2654)

筛后的位置一定合格。

**范围**　零和后继两种定位法都保留原谓词。

~~~text
∀ {P : Nat → Prop} {k i : Nat}, Recheck.Selections.Stage P k i → P i
~~~

## S23

`Recheck.Selections.oneIndex`　[Lean 声明与证明](../checks/Selections.lean#L323) · [原条 2654](../entries/09-Russell.md#2654)

同一筛后位次不可能有两个原位置。

**范围**　只用最早的位置相互比较。

~~~text
∀ {P : Nat → Prop} {k i j : Nat}, Recheck.Selections.Stage P k i → Recheck.Selections.Stage P k j → i = j
~~~

## S24

`Recheck.Selections.stageLT`　[Lean 声明与证明](../checks/Selections.lean#L334) · [原条 2654](../entries/09-Russell.md#2654)

筛后位次严格上升时，原位置也严格上升。

**范围**　各位次从既有位置后一个数起找，因而跳过的只能是筛去的位置。

~~~text
∀ {n : Nat} {P : Nat → Prop} {k i j : Nat}, k < n → Recheck.Selections.Stage P k i → Recheck.Selections.Stage P n j → i < j
~~~

## S25

`Recheck.Selections.everyIndex`　[Lean 声明与证明](../checks/Selections.lean#L344) · [原条 2654](../entries/09-Russell.md#2654)

在排中律下，若每个自然数 n 都有不小于它的合格位置 t，则对每个合格的原位置 i，存在一个阶段 k 在筛后的列中取到 i。

**范围**　在它以前若还有合格位置，就从最早那个位置向后推进。

~~~text
∀ {P : Nat → Prop} {i : Nat}, Recheck.Selections.EM → (∀ (n : Nat), ∃ (t : Nat), n ≤ t ∧ P t) → P i → ∃ (k : Nat), Recheck.Selections.Stage P k i
~~~

## S26

`Recheck.Selections.shift`　[Lean 声明与证明](../checks/Selections.lean#L367) · [原条 2537](../entries/09-Russell.md#2537)

从类里一列互异项得到全类同删掉列首之类的配对。

**范围**　列上的项各进一位，列外原位配对。关系定义无需把列中各项反查成下标函数。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → ∀ (f : Nat → A), (∀ (n : Nat), F (f n)) → PhilosophyLean.Russell.Book.Infinite.Inj f → PhilosophyLean.Frege.Equinumerous F (PhilosophyLean.Frege.Book.without F (f 0))
~~~

## S27

`Recheck.Selections.blocks`　[Lean 声明与证明](../checks/Selections.lean#L396) · [原条 2654](../entries/09-Russell.md#2654)

假定排中律，且域 A 的所有子类所成的域上，每个以自然数为指标的逐项非空族都可同时选取。若 F 的基数不是归纳数，则有一列 F 的子类，第 i 号恰有 i+1 项。

**范围**　这条定理的选择前提只作用于子类族，尚未取出其中的成员。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Multiplicative Nat (A → Prop) → ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F) → ∃ (D : Nat → A → Prop), ∀ (i : Nat), PhilosophyLean.Russell.Book.numeral A (i + 1) (D i) ∧ PhilosophyLean.Russell.Book.Included (D i) F
~~~

## S28

`Recheck.Selections.newGroups`　[Lean 声明与证明](../checks/Selections.lean#L406) · [原条 2654](../entries/09-Russell.md#2654)

保留有新项的各类，取其中的新项所成的类就得到一列两两不相交的非空类。

**范围**　从首次出现的定义得到互斥，尚未取代表。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → ∀ (D : Nat → A → Prop), (∀ (i : Nat), PhilosophyLean.Russell.Book.numeral A (i + 1) (D i)) → (∀ (k : Nat), ∃ (x : A), Recheck.Selections.NewAt D k x) ∧ PhilosophyLean.Russell.Book.Selections.Apart (Recheck.Selections.NewAt D)
~~~

## S29

`Recheck.Selections.points`　[Lean 声明与证明](../checks/Selections.lean#L424) · [原条 2654](../entries/09-Russell.md#2654)

第二次从各个非空的新项类中选取一项，所得列没有重复。

**范围**　这次的选择只作用于对象。所给子类要全都位于原类之内。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Multiplicative Nat A → ∀ (D : Nat → A → Prop), (∀ (i : Nat), PhilosophyLean.Russell.Book.numeral A (i + 1) (D i) ∧ PhilosophyLean.Russell.Book.Included (D i) F) → ∃ (f : Nat → A), (∀ (n : Nat), F (f n)) ∧ PhilosophyLean.Russell.Book.Infinite.Inj f
~~~

## S30

`Recheck.Selections.twice`　[Lean 声明与证明](../checks/Selections.lean#L436) · [原条 2654](../entries/09-Russell.md#2654)

在排中律和两项明列的可数选择条件下，类同某真部分配尽恰好等价于它的数非归纳。

**范围**　选择只用于反向。沿罗素第 127–130 页选子类、筛去无新项者、选成员。内核无隐用的选择公理。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Multiplicative Nat (A → Prop) → PhilosophyLean.Russell.Book.Multiplicative Nat A → (PhilosophyLean.Russell.Book.Infinite.Reflects F ↔ ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F))
~~~

## S31

`Recheck.Selections.bounded`　[Lean 声明与证明](../checks/Selections.lean#L446) · [原条 2650](../entries/09-Russell.md#2650)

有 n 项的类内任何数得完的子类都至多有 n 项。

**范围**　从空类的界开始使用并集上界。

~~~text
∀ {A : Type u_1} {F : A → Prop} {n : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral A n F → PhilosophyLean.Russell.Book.Selections.AtMost F n
~~~

## S32

`Recheck.Selections.sizeUnique`　[Lean 声明与证明](../checks/Selections.lean#L458) · [原条 2650](../entries/09-Russell.md#2650)

一个类数得完，其步数唯一。

**范围**　这使不同步数对应的子类族互斥。对无代表的数束不能援引。

~~~text
∀ {A : Type u_1} {F : A → Prop} {n k : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral A n F → PhilosophyLean.Russell.Book.numeral A k F → n = k
~~~

## S33

`Recheck.Selections.higher`　[Lean 声明与证明](../checks/Selections.lean#L464) · [原条 2650](../entries/09-Russell.md#2650)

在排中律下，若 F 的基数不是归纳数，则以 F 的子类为成员的所有类族所成的域与它的某个真子类等势。

**范围**　每个步数指向一个子类族，零对应只收空类的族。这里只给了排中律。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F) → PhilosophyLean.Russell.Book.Infinite.Reflects fun (C : (A → Prop) → Prop) => ∀ (D : A → Prop), C D → PhilosophyLean.Russell.Book.Included D F
~~~

## S34

`Recheck.Selections.middle`　[Lean 声明与证明](../checks/Selections.lean#L477) · [原条 2654](../entries/09-Russell.md#2654)

第一次选择后，原类的幂类能同真部分配尽。

**范围**　各子类大小互异即足够，尚未使用新项的互斥性。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Multiplicative Nat (A → Prop) → ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension F) → PhilosophyLean.Russell.Book.Infinite.Reflects fun (D : A → Prop) => PhilosophyLean.Russell.Book.Included D F
~~~

## S35

`Recheck.Selections.extract`　[Lean 声明与证明](../checks/Selections.lean#L500) · [原条 2537](../entries/09-Russell.md#2537)

从真部分遗漏的一项出发，沿配对关系反复走，每个位次都有唯一一项，位次互不相撞。

**范围**　见证只作关系，未借选择把整条关系强制转成函数。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Infinite.Reflects F → ∃ (T : Nat → A → Prop), Recheck.Selections.Listed F T
~~~

## S36

`Recheck.Selections.relationTest`　[Lean 声明与证明](../checks/Selections.lean#L547) · [原条 2537](../entries/09-Russell.md#2537)

类同真部配尽，恰好相当于类中有一列逐项唯一、互不重复的成员。

**范围**　两边均用一一关系，不把函数抽取藏入等价式。为辨别列内列外明列排中律。

~~~text
∀ {A : Type u_1} {F : A → Prop}, Recheck.Selections.EM → (PhilosophyLean.Russell.Book.Infinite.Reflects F ↔ ∃ (T : Nat → A → Prop), Recheck.Selections.Listed F T)
~~~

## S37

`Recheck.Selections.allCodes`　[Lean 声明与证明](../checks/Selections.lean#L594) · [原条 2646](../entries/09-Russell.md#2646)

每个自然数都记着某一双及这双中的一个位置。

**范围**　偶数在先，奇数随后。尚未把袜子安排进位置。

~~~text
∀ (n : Nat), ∃ (i : Nat), ∃ (b : Bool), Recheck.Selections.code i b = n
~~~

## S38

`Recheck.Selections.uniqueCode`　[Lean 声明与证明](../checks/Selections.lean#L604) · [原条 2646](../entries/09-Russell.md#2646)

先后两个位置及双号由总编号唯一确定。

**范围**　本步只对自然数作消去。

~~~text
∀ {i k : Nat} {b c : Bool}, Recheck.Selections.code i b = Recheck.Selections.code k c → i = k ∧ b = c
~~~

## S39

`Recheck.Selections.onePlace`　[Lean 声明与证明](../checks/Selections.lean#L627) · [原条 2646](../entries/09-Russell.md#2646)

给定选择关系后，同双中占同一位置的袜子相同。

**范围**　选中者的唯一性靠关系，余者的唯一性另靠每双恰有两项。

~~~text
∀ {A : Type u_1} {i : Nat} {D : Nat → A → Prop} {R : A → Nat → Prop}, PhilosophyLean.Russell.Book.Selections.Two (D i) → PhilosophyLean.Russell.Book.Selections.Represents D R → ∀ {x y : A}, D i x → D i y → (R x i ↔ R y i) → x = y
~~~

## S40

`Recheck.Selections.occupied`　[Lean 声明与证明](../checks/Selections.lean#L643) · [原条 2646](../entries/09-Russell.md#2646)

有代表关系时每双两个位置都有袜子。

**范围**　从未选中的另一只取得局部见证，无需把各双另一只组成一个选择函数。

~~~text
∀ {A : Type u_1} {i : Nat} {D : Nat → A → Prop} {R : A → Nat → Prop}, PhilosophyLean.Russell.Book.Selections.Two (D i) → PhilosophyLean.Russell.Book.Selections.Represents D R → ∀ (b : Bool), ∃ (x : A), D i x ∧ Recheck.Selections.Flag R x i b
~~~

## S41

`Recheck.Selections.countSocks`　[Lean 声明与证明](../checks/Selections.lean#L664) · [原条 2646](../entries/09-Russell.md#2646)

假定排中律。各双恰有两只且各双分离，R 在每双中指定一只。将第 i 双选中的排在 2i，另一只排在 2i+1，就按自然数逐只列尽了这些袜子且无重复。

**范围**　到证明每只恰好在某一处时，明列排中律。双号从零起。

~~~text
∀ {A : Type u_1} {D : Nat → A → Prop} {R : A → Nat → Prop}, Recheck.Selections.EM → (∀ (i : Nat), PhilosophyLean.Russell.Book.Selections.Two (D i)) → PhilosophyLean.Russell.Book.Selections.Apart D → PhilosophyLean.Russell.Book.Selections.Represents D R → Recheck.Selections.Counted D (Recheck.Selections.Row D R)
~~~

## S42

`Recheck.Selections.selectSocks`　[Lean 声明与证明](../checks/Selections.lean#L693) · [原条 2646](../entries/09-Russell.md#2646)

反过来，有全体袜子的一一编号，每双中编号较小者给出选择关系。

**范围**　局部比较两个编号即可，既不用排中律也不要求双与双分离。

~~~text
∀ {A : Type u_1} {D : Nat → A → Prop}, (∀ (i : Nat), PhilosophyLean.Russell.Book.Selections.Two (D i)) → ∀ {T : Nat → A → Prop}, Recheck.Selections.Counted D T → PhilosophyLean.Russell.Book.Selections.Represents D (Recheck.Selections.EarlierMember D T)
~~~

## S43

`Recheck.Selections.socks`　[Lean 声明与证明](../checks/Selections.lean#L714) · [原条 2646](../entries/09-Russell.md#2646)

在排中律下，给定可列多双互不相交的袜子，存在逐双的选择关系恰当存在逐只的一一编号关系。

**范围**　定理比较两种存在要求。未先假设其中任何一个存在。

~~~text
∀ {A : Type u_1} {D : Nat → A → Prop}, Recheck.Selections.EM → (∀ (i : Nat), PhilosophyLean.Russell.Book.Selections.Two (D i)) → PhilosophyLean.Russell.Book.Selections.Apart D → ((∃ (R : A → Nat → Prop), PhilosophyLean.Russell.Book.Selections.Represents D R) ↔ ∃ (T : Nat → A → Prop), Recheck.Selections.Counted D T)
~~~

## S44

`Recheck.Selections.rises`　[Lean 声明与证明](../checks/Selections.lean#L722) · [原条 2508](../entries/09-Russell.md#2508)

起点不低于 k，且从 k 起每次至少加一，则任一这类起点迭代 n 次的结果都不小于起点加 n。

**范围**　单射和漏项本身不给这个下界。

~~~text
∀ {k : Nat} (f : Nat → Nat), (∀ (x : Nat), k ≤ x → x + 1 ≤ f x) → ∀ (n x : Nat), k ≤ x → x + n ≤ PhilosophyLean.Russell.Book.Infinite.iter f n x
~~~

## S45

`Recheck.Selections.successorMisses`　[Lean 声明与证明](../checks/Selections.lean#L733) · [原条 2508](../entries/09-Russell.md#2508)

加一生成的每层地图里，没有共同的一项。

**范围**　取比拟保留的数还深一层即可。每层单独都非空。

~~~text
∀ (y : Nat), ¬Recheck.Selections.AllMaps Nat.succ y
~~~

## S46

`Recheck.Selections.doubleKeeps`　[Lean 声明与证明](../checks/Selections.lean#L740) · [原条 2508](../entries/09-Russell.md#2508)

从零开始按加倍叠图，每层都保留的项恰好是零。

**范围**　罗伊斯说的是给定投影下的极限点。这里谈自然数上的交集，没有给它设距离。

~~~text
∀ (y : Nat), Recheck.Selections.AllMaps (fun (x : Nat) => 2 * x) y ↔ y = 0
~~~

## S47

`Recheck.Selections.steps`　[Lean 声明与证明](../checks/Selections.lean#L764) · [原条 2706](../entries/09-Russell.md#2706)

任一归纳束都由某个自然数步数给出。

**范围**　第 131 页。以外部步数说明归纳数的范围，尚不保证不同步数给不同的束。

~~~text
∀ {A : Type u_1} {N : PhilosophyLean.Russell.Book.Bundle A}, PhilosophyLean.Russell.Book.InductiveNumber N → ∃ (k : Nat), PhilosophyLean.Russell.Book.numeral A k = N
~~~

## S48

`Recheck.Selections.allSizes`　[Lean 声明与证明](../checks/Selections.lean#L769) · [原条 2706](../entries/09-Russell.md#2706)

每一归纳束有代表，恰当固定个体域能满足每一项有限的计数要求。

**范围**　第 131 页无穷公理的两种量词写法。并未把各个代表收成一个函数。

~~~text
∀ {A : Type u_1}, Recheck.Selections.Infinity A ↔ ∀ (k : Nat), ∃ (F : A → Prop), PhilosophyLean.Russell.Book.numeral A k F
~~~

## S49

`Recheck.Selections.world`　[Lean 声明与证明](../checks/Selections.lean#L776) · [原条 2706](../entries/09-Russell.md#2706)

无穷公理恰在全体个体的数不是归纳数时成立。

**范围**　第 131 页。由逐个有代表排除全域的任何有限上界，反向用第 127 页的逐个子类，不调用两次选择。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → (Recheck.Selections.Infinity A ↔ ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension fun (x : A) => True))
~~~

## S50

`Recheck.Selections.practical`　[Lean 声明与证明](../checks/Selections.lean#L788) · [原条 2706](../entries/09-Russell.md#2706)

在排中律下，无穷公理成立，当且仅当域上的每个归纳数都与它的后继不同。

**范围**　第 132 页。一旦有代表，步数唯一便排除自后继。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → (Recheck.Selections.Infinity A ↔ PhilosophyLean.Russell.Book.Infinite.Practical A)
~~~

## S51

`Recheck.Selections.distinct`　[Lean 声明与证明](../checks/Selections.lean#L798) · [原条 2656](../entries/09-Russell.md#2656)

若每束都有代表，按有限步数得到的束两两不同，反过来也够。

**范围**　第 131–132 页。比较发生在束上，排出来的一列没有直接选取一列个体。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → (Recheck.Selections.Infinity A ↔ PhilosophyLean.Russell.Book.Infinite.Inj (PhilosophyLean.Russell.Book.numeral A))
~~~

## S52

`Recheck.Selections.cancel`　[Lean 声明与证明](../checks/Selections.lean#L810) · [原条 2656](../entries/09-Russell.md#2656)

对这一定义的归纳数束，后继可消去等价于无穷公理。

**范围**　第 131 页。反向须用零的代表排除零作后继。单有一般函数的可消去性并不够。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → (Recheck.Selections.Infinity A ↔ PhilosophyLean.Russell.Book.CancelLaw A)
~~~

## S53

`Recheck.Selections.omissions`　[Lean 声明与证明](../checks/Selections.lean#L832) · [原条 2706](../entries/09-Russell.md#2706)

只要有一个含 n＋1 项的类，从它删去不同的一项，就得到彼此不同的 n 项子类。

**范围**　第 131 页。删去者在所给类内。n 为零时这种删法只有一种结果。

~~~text
∀ {A : Type u_1} {F : A → Prop} {n : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral A (n + 1) F → (∀ (x : Subtype F), Recheck.Selections.Family F n (PhilosophyLean.Frege.Book.without F x.val)) ∧ PhilosophyLean.Russell.Book.Infinite.Inj fun (x : Subtype F) => PhilosophyLean.Frege.Book.without F x.val
~~~

## S54

`Recheck.Selections.many`　[Lean 声明与证明](../checks/Selections.lean#L844) · [原条 2706](../entries/09-Russell.md#2706)

有无穷公理时，数为 n 的不同子类至少有两个，恰好在 n 不是零时成立。

**范围**　第 131 页的 many 对零例外。零只收空类。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → Recheck.Selections.Infinity A → ∀ (n : Nat), (∃ (F : A → Prop), ∃ (G : A → Prop), PhilosophyLean.Russell.Book.numeral A n F ∧ PhilosophyLean.Russell.Book.numeral A n G ∧ F ≠ G) ↔ n ≠ 0
~~~

## S55

`Recheck.Selections.back`　[Lean 声明与证明](../checks/Selections.lean#L873) · [原条 2886](../entries/09-Russell.md#2886)

有限的两段可按先后标出位置。

**范围**　第 133 页的计数。第二段先扣除第一段的长度。

~~~text
∀ {m : Nat} (i : Fin (m + m)), Recheck.Selections.put m (Recheck.Selections.separate i) = i
~~~

## S56

`Recheck.Selections.forth`　[Lean 声明与证明](../checks/Selections.lean#L884) · [原条 2886](../entries/09-Russell.md#2886)

给一段和段内位置，能精确还原它们。

**范围**　即使段长为零也成立，此时没有可输入的位置。

~~~text
∀ {m : Nat} (p : Bool × Fin m), Recheck.Selections.separate (Recheck.Selections.put m p) = p
~~~

## S57

`Recheck.Selections.double`　[Lean 声明与证明](../checks/Selections.lean#L893) · [原条 2886](../entries/09-Russell.md#2886)

双倍长度的编号可以配给一个真假位及一个原编号。

**范围**　不需要从有限域上的关系中抽出逆函数。

~~~text
∀ (m : Nat), PhilosophyLean.Russell.Book.Infinite.Same (Fin (m + m)) (Bool × Fin m)
~~~

## S58

`Recheck.Selections.finitePower`　[Lean 声明与证明](../checks/Selections.lean#L901) · [原条 2886](../entries/09-Russell.md#2886)

在排中律下，对任意自然数 n，大小为 2 的 n 次方的编号域与 n 个位置上的所有子类之间存在双射。

**范围**　第 133 页。每添一个位置，把编号分为收它与不收它两段。只对给定子类逐步用排中律。

~~~text
Recheck.Selections.EM → ∀ (n : Nat), PhilosophyLean.Russell.Book.Infinite.Same (Fin (2 ^ n)) (Fin n → Prop)
~~~

## S59

`Recheck.Selections.powers`　[Lean 声明与证明](../checks/Selections.lean#L937) · [原条 2497](../entries/09-Russell.md#2497)

若两个域间有双射，两域各自的所有子类之间也有双射。

**范围**　按原像的存在来判断像中的成员，不需要给每个点另选逆像。

~~~text
∀ {A : Type u_1} {B : Type u_2}, PhilosophyLean.Russell.Book.Infinite.Same A B → PhilosophyLean.Russell.Book.Infinite.Same (A → Prop) (B → Prop)
~~~

## S60

`Recheck.Selections.capacityExact`　[Lean 声明与证明](../checks/Selections.lean#L955) · [原条 2497](../entries/09-Russell.md#2497)

有限个体域的第 i 层能精确配给从底数起反复取二的幂所得的容量。

**范围**　第 133–134 页。每升一级取上一域所有谓词，有限步数在外部给定。

~~~text
Recheck.Selections.EM → ∀ (b i : Nat), PhilosophyLean.Russell.Book.Infinite.Same (Fin (PhilosophyLean.Russell.Book.Conclusion.capacity b i)) (Recheck.Selections.Layer b i)
~~~

## S61

`Recheck.Selections.rangeSize`　[Lean 声明与证明](../checks/Selections.lean#L964) · [原条 2707](../entries/09-Russell.md#2707)

一列 n 项互异的对象，它们所成的类落在第 n 束。

**范围**　依次删掉列首。后继一步的存在断言不需要从承诺存在的各个对象中作选择。

~~~text
∀ {A : Type u_1} {n : Nat} {f : Fin n → A}, PhilosophyLean.Russell.Book.Infinite.Inj f → PhilosophyLean.Russell.Book.numeral A n (Recheck.Selections.lists f)
~~~

## S62

`Recheck.Selections.atCapacity`　[Lean 声明与证明](../checks/Selections.lean#L984) · [原条 2497](../entries/09-Russell.md#2497)

在排中律下，对任意自然数 b、i，从 b 项起算的第 i 层的全域恰有该层容量那么多项。

**范围**　把枚举的结论落到罗素的删项数束。

~~~text
Recheck.Selections.EM → ∀ (b i : Nat), PhilosophyLean.Russell.Book.numeral (Recheck.Selections.Layer b i) (PhilosophyLean.Russell.Book.Conclusion.capacity b i) fun (x : Recheck.Selections.Layer b i) => True
~~~

## S63

`Recheck.Selections.tall`　[Lean 声明与证明](../checks/Selections.lean#L990) · [原条 2886](../entries/09-Russell.md#2886)

从任一有限底数起，第 n 层已经装得下 n 项。

**范围**　第 134 页。只用自然数的加法和归纳，显式给出可用的层号。

~~~text
∀ (b n : Nat), n ≤ PhilosophyLean.Russell.Book.Conclusion.capacity b n
~~~

## S64

`Recheck.Selections.reach`　[Lean 声明与证明](../checks/Selections.lean#L1002) · [原条 2497](../entries/09-Russell.md#2497)

假定排中律。任给自然数 b 和 n，从 b 项的个体域起，能找到一层和该层的一个子类，使这个子类恰有 n 项。

**范围**　第 134 页。先由层号给出容量界，再做出被计的类。

~~~text
Recheck.Selections.EM → ∀ (b n : Nat), ∃ (i : Nat), ∃ (F : Recheck.Selections.Layer b i → Prop), PhilosophyLean.Russell.Book.numeral (Recheck.Selections.Layer b i) n F
~~~

## S65

`Recheck.Selections.emptyStart`　[Lean 声明与证明](../checks/Selections.lean#L1011) · [原条 2497](../entries/09-Russell.md#2497)

容量从零起按取二的幂递推，第一至第五层的容量依次为一、二、四、十六和六万五千五百三十六。

**范围**　第 134 页。零个个体和一个空类相容。

~~~text
PhilosophyLean.Russell.Book.Conclusion.capacity 0 1 = 1 ∧ PhilosophyLean.Russell.Book.Conclusion.capacity 0 2 = 2 ∧ PhilosophyLean.Russell.Book.Conclusion.capacity 0 3 = 4 ∧ PhilosophyLean.Russell.Book.Conclusion.capacity 0 4 = 16 ∧ PhilosophyLean.Russell.Book.Conclusion.capacity 0 5 = 65536
~~~

## S66

`Recheck.Selections.digits`　[Lean 声明与证明](../checks/Selections.lean#L1015) · [原条 2657](../entries/09-Russell.md#2657)

九个个体之上有五百一十二个类，再上一层的项数用十进制写有一百五十五位。

**范围**　第 133 页印本说约一百五十三位。用十的连续两个幂夹住二的五百一十二次幂。

~~~text
PhilosophyLean.Russell.Book.Conclusion.capacity 9 1 = 512 ∧ PhilosophyLean.Russell.Book.Conclusion.capacity 9 2 = 2 ^ 512 ∧ 10 ^ 154 ≤ PhilosophyLean.Russell.Book.Conclusion.capacity 9 2 ∧ PhilosophyLean.Russell.Book.Conclusion.capacity 9 2 < 10 ^ 155
~~~

## S67

`Recheck.Selections.exactLimit`　[Lean 声明与证明](../checks/Selections.lean#L1019) · [原条 2497](../entries/09-Russell.md#2497)

第 i 层有 n 项子类，恰好当 n 不超过该层容量。

**范围**　第 133–134 页。固定层上界和按需求取子类都用该层本身的谓词类型。

~~~text
Recheck.Selections.EM → ∀ (b i n : Nat), (∃ (F : Recheck.Selections.Layer b i → Prop), PhilosophyLean.Russell.Book.numeral (Recheck.Selections.Layer b i) n F) ↔ n ≤ PhilosophyLean.Russell.Book.Conclusion.capacity b i
~~~

## S68

`Recheck.Selections.noSingleLevel`　[Lean 声明与证明](../checks/Selections.lean#L1031) · [原条 2497](../entries/09-Russell.md#2497)

从任何有限底域起步，每一有限要求都能在某层实现，无一层能满足无穷公理。

**范围**　第 134–135 页。第二个结论要求先固定层次。并未把各层的成员合成一个可计数的类。

~~~text
Recheck.Selections.EM → ∀ (b : Nat), (∀ (n : Nat), ∃ (i : Nat), ∃ (F : Recheck.Selections.Layer b i → Prop), PhilosophyLean.Russell.Book.numeral (Recheck.Selections.Layer b i) n F) ∧ ¬∃ (i : Nat), Recheck.Selections.Infinity (Recheck.Selections.Layer b i)
~~~

## S69

`Recheck.Selections.byTenThousands`　[Lean 声明与证明](../checks/Selections.lean#L1039) · [原条 2657](../entries/09-Russell.md#2657)

对任意自然数 n、k、q、a、b，若 10000k ≤ n ≤ 10000q 且 a ≤ 3010k、3011q \< b，则 10 的 a 次方不超过 2 的 n 次方，而 2 的 n 次方严格小于 10 的 b 次方。

**范围**　为第 133 页的下一层位数提供上下界，不需展开该层的项数。

~~~text
∀ (n k q a b : Nat), 10000 * k ≤ n → n ≤ 10000 * q → a ≤ 3010 * k → 3011 * q < b → 10 ^ a ≤ 2 ^ n ∧ 2 ^ n < 10 ^ b
~~~

## S70

`Recheck.Selections.paper`　[Lean 声明与证明](../checks/Selections.lean#L1054) · [原条 2657](../entries/09-Russell.md#2657)

再升一层，项数的十进制位数大于 4.035×10¹⁵³，至多 4.038×10¹⁵³。

**范围**　第 133 页估计约 3×10¹⁵²。这里比较的是十的幂，所以读位数时左开右闭。

~~~text
∀ (n a b : Nat), n = 2 ^ 512 → a = 4035 * 10 ^ 150 → b = 4038 * 10 ^ 150 → 10 ^ a ≤ 2 ^ n ∧ 2 ^ n < 10 ^ b
~~~

## S71

`Recheck.Selections.lost`　[Lean 声明与证明](../checks/Selections.lean#L1065) · [原条 2708](../entries/09-Russell.md#2708)

在排中律下，对任意自然数 n，域 A 上的第 n 个归纳数束跟它的后继数束相等，当且仅当第 n 个数束没有代表类。

**范围**　有限域用完后，空的是类束，跟把一个新项添给一个已给的无穷类有别。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → ∀ (n : Nat), PhilosophyLean.Russell.Book.numeral A n = PhilosophyLean.Russell.Book.numeral A (n + 1) ↔ ¬∃ (F : A → Prop), PhilosophyLean.Russell.Book.numeral A n F
~~~

## S72

`Recheck.Selections.smaller`　[Lean 声明与证明](../checks/Selections.lean#L1075) · [原条 2708](../entries/09-Russell.md#2708)

若大小 n 有代表，较小的每一种大小也有代表。

**范围**　可以逐次删点。这里没有把全体代表收成一个选取函数。

~~~text
∀ {A : Type u_1} {F : A → Prop} {n k : Nat}, PhilosophyLean.Russell.Book.numeral A n F → k ≤ n → ∃ (D : A → Prop), PhilosophyLean.Russell.Book.numeral A k D
~~~

## S73

`Recheck.Selections.prefixTest`　[Lean 声明与证明](../checks/Selections.lean#L1085) · [原条 2656](../entries/09-Russell.md#2656)

在排中律下，任给自然数 n，从第零束到第 n 束彼此不同，当且仅当对每个小于 n 的自然数 i，域内都存在恰有 i 项的子类。

**范围**　第 138 页。末项本身可恰好是第一个空束，末项与再下一项的差别尚未用到。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → ∀ (n : Nat), PhilosophyLean.Russell.Book.Infinite.Inj (Recheck.Selections.prefixList A n) ↔ ∀ (i : Nat), i < n → ∃ (F : A → Prop), PhilosophyLean.Russell.Book.numeral A i F
~~~

## S74

`Recheck.Selections.eleven`　[Lean 声明与证明](../checks/Selections.lean#L1104) · [原条 2657](../entries/09-Russell.md#2657)

假定排中律。以九个个体为底域，从零至十的数束所成的类恰有十一项，第十和第十一号数束却相等。

**范围**　数十一项时改在束的类型上取谓词，结论没有给个体域增添两项。

~~~text
Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral (PhilosophyLean.Russell.Book.Bundle (Fin 9)) 11 (Recheck.Selections.lists (Recheck.Selections.prefixList (Fin 9) 10)) ∧ PhilosophyLean.Russell.Book.numeral (Fin 9) 10 = PhilosophyLean.Russell.Book.numeral (Fin 9) 11
~~~

## S75

`Recheck.Selections.depthTest`　[Lean 声明与证明](../checks/Selections.lean#L1130) · [原条 2706](../entries/09-Russell.md#2706)

从一项开始，每加一次断真，深度恰好增加一。

**范围**　这里只存「关于什么」这一层结构。这个构造依赖一项内容与关于它的断真可以区分。

~~~text
∀ (n : Nat), Recheck.Selections.depth (Recheck.Selections.deepen n) = n
~~~

## S76

`Recheck.Selections.surplus`　[Lean 声明与证明](../checks/Selections.lean#L1136) · [原条 2706](../entries/09-Russell.md#2706)

从同一真内容起步，随便给定一个有限数目，都有这么多互异真内容，且还剩一项在外。

**范围**　对应波尔查诺第 13 节的余项。内容按内部结构认，所有项的真值相同。

~~~text
∀ {p : Prop}, p → ∀ (n : Nat), ∃ (F : Recheck.Selections.Content → Prop), PhilosophyLean.Russell.Book.numeral Recheck.Selections.Content n F ∧ PhilosophyLean.Russell.Book.Included F (Recheck.Selections.affirmed p) ∧ ∃ (a : Recheck.Selections.Content), Recheck.Selections.affirmed p a ∧ ¬F a
~~~

## S77

`Recheck.Selections.truthAlone`　[Lean 声明与证明](../checks/Selections.lean#L1153) · [原条 2706](../entries/09-Russell.md#2706)

在 Lean 自己的 Prop 里，所有为真的命题只给出一个元素。

**范围**　命题外延规则把相互蕴涵的两项等同。不能拿这个域直接表示波尔查诺所谓真理自身的个体差异。

~~~text
PhilosophyLean.Russell.Book.numeral Prop 1 fun (p : Prop) => p
~~~

## S78

`Recheck.Selections.noCollapse`　[Lean 声明与证明](../checks/Selections.lean#L1158) · [原条 2706](../entries/09-Russell.md#2706)

保真且区分所有真内容的译法不能只落在 Prop 中。

**范围**　两个已足够，第一项跟它的第一次断真。这里考察的是保存同一性条件的困难。

~~~text
∀ {p : Prop}, p → ∀ (T : Recheck.Selections.Content → Prop), PhilosophyLean.Russell.Book.Included (Recheck.Selections.affirmed p) T → ¬PhilosophyLean.Russell.Book.Infinite.Inj T
~~~

## S79

`Recheck.Selections.properImage`　[Lean 声明与证明](../checks/Selections.lean#L1166) · [原条 2656](../entries/09-Russell.md#2656)

在同一系统里给每一项配一个互异的像，另有本系统的一项不在像中，便与自己的真部分配尽。

**范围**　戴德金第 66 条。把定义域和值域都限制到可作我思想对象的东西。三个前提在这里都要交代。

~~~text
∀ {A : Type u_1} {F : A → Prop} (f : Subtype F → Subtype F), PhilosophyLean.Russell.Book.Infinite.Inj f → ∀ (z : Subtype F), (∀ (x : Subtype F), f x ≠ z) → PhilosophyLean.Russell.Book.Infinite.Reflects F
~~~

## S80

`Recheck.Selections.fixedYetMissing`　[Lean 声明与证明](../checks/Selections.lean#L1186) · [原条 2656](../entries/09-Russell.md#2656)

自然数上的映射 leaveZero 是单射，把零留在原位，且没有一个数的像是一。

**范围**　第 139 页。这里不动的是零，漏掉的是一。此例可见，证明像是真部分并不要求逐项相异。

~~~text
PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Selections.leaveZero ∧ Recheck.Selections.leaveZero 0 = 0 ∧ ∀ (n : Nat), Recheck.Selections.leaveZero n ≠ 1
~~~

## S81

`Recheck.Selections.exchanged`　[Lean 声明与证明](../checks/Selections.lean#L1195) · [原条 2656](../entries/09-Russell.md#2656)

两项互换，没有一项送到自己，所有项仍然都被送到。

**范围**　第 139 页。逐项相异不蕴含真部分，和上一例合读。

~~~text
PhilosophyLean.Russell.Book.Infinite.Inj Bool.not ∧ (∀ (b : Bool), (!b) ≠ b) ∧ ∀ (b : Bool), ∃ (a : Bool), (!a) = b
~~~

## S82

`Recheck.Selections.listing`　[Lean 声明与证明](../checks/Selections.lean#L1202) · [原条 2707](../entries/09-Russell.md#2707)

由一个 n 项类可以得到一列恰好列尽它而不重复的 n 项。

**范围**　每给一个有限类只作有限次存在消去，不交付同时列举所有有限类的规则。

~~~text
∀ {A : Type u_1} {F : A → Prop} {n : Nat}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.numeral A n F → ∃ (f : Fin n → A), PhilosophyLean.Russell.Book.Infinite.Inj f ∧ Recheck.Selections.lists f = F
~~~

## S83

`Recheck.Selections.liftTest`　[Lean 声明与证明](../checks/Selections.lean#L1233) · [原条 2497](../entries/09-Russell.md#2497)

在排中律下，域 A 上的无穷公理成立，当且仅当以 A 的所有子类为域时无穷公理也成立。

**范围**　第 142–143 页。上推把每一项送到它的单元类，下推排除有限域的幂类有无限多项。未假定世界必有最后的个体层。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → (Recheck.Selections.Infinity A ↔ Recheck.Selections.Infinity (A → Prop))
~~~

## S84

`Recheck.Selections.hierarchy`　[Lean 声明与证明](../checks/Selections.lean#L1258) · [原条 2497](../entries/09-Russell.md#2497)

假定排中律。对任意底域 A 和自然数 k，无穷公理在 A 上成立，当且仅当它在 A 上方第 k 层成立。

**范围**　每层可看作一个独立的类型，层号留在外面。没有给所有层求并。

~~~text
∀ {A : Type u_1}, Recheck.Selections.EM → ∀ (k : Nat), Recheck.Selections.Infinity A ↔ Recheck.Selections.Infinity (Recheck.Selections.tier A k)
~~~

## S85

`Recheck.Selections.betweenMany`　[Lean 声明与证明](../checks/Selections.lean#L1266) · [原条 2497](../entries/09-Russell.md#2497)

一列中只要任意先后两项之间都还有一项，给定两个有先后的端点和任意有限数，就有这么多项落在开区间里。

**范围**　第 134 页。每次只取当前两端之间的一项。未把无限次选点当作既有的序列。

~~~text
∀ {A : Type u_1} {a b : A} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Infinite.Dense P → P a b → ∀ (n : Nat), ∃ (F : A → Prop), PhilosophyLean.Russell.Book.numeral A n F ∧ ∀ (x : A), F x → P a x ∧ P x b
~~~

## S86

`Recheck.Selections.denseInfinity`　[Lean 声明与证明](../checks/Selections.lean#L1286) · [原条 2497](../entries/09-Russell.md#2497)

有先后两项的稠密序，其项域满足无穷公理。

**范围**　第 134 页。若不保证有一对先后项，空列也会满足每对之间还有项。

~~~text
∀ {A : Type u_1} {a b : A} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Infinite.Dense P → P a b → Recheck.Selections.Infinity A
~~~

## S87

`Recheck.Selections.neighbors`　[Lean 声明与证明](../checks/Selections.lean#L1293) · [原条 2497](../entries/09-Russell.md#2497)

在排中律下，若全域的基数是归纳数，且严格全序中有两个不同的项，则有一对先后相接、中间没有其他项的项。

**范围**　第 134 页。用排中律从不稠密返回有相邻项的见证。

~~~text
∀ {A : Type u_1} {a b : A} {P : A → A → Prop}, Recheck.Selections.EM → PhilosophyLean.Russell.Book.Serial P → a ≠ b → PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension fun (x : A) => True) → ∃ (x : A), ∃ (y : A), P x y ∧ ¬∃ (z : A), P x z ∧ P z y
~~~
