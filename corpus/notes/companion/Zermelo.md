# 齐美洛的良序证明与罗素的乘法公理　·　Zermelo

[校记与原典位置](../WellOrder.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Zermelo.lean)

## S1

`Recheck.Zermelo.everyFamily`　[Lean 声明与证明](../checks/Zermelo.lean#L22) · [原条 2644](../entries/09-Russell.md#2644)

存在同一个选择关系为 A 的每一非空子类各选定唯一成员，当且仅当对任意同层指标域 I 及其索引的任意逐项非空子类族，都存在一个为该族每个指标各指定唯一成员的代表关系。

**范围**　第 122–123 页。先确定整个关系，成员在左，每类恰取一员，容许各类共用。

~~~text
∀ {A : Type u_1}, (∃ (γ : Recheck.Zermelo.Mark A), Recheck.Zermelo.Choice γ) ↔ ∀ (I : Type u_1) (F : I → A → Prop), (∀ (i : I), ∃ (a : A), F i a) → ∃ (S : A → I → Prop), PhilosophyLean.Russell.Book.Selections.Represents F S
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Iff (@Exists (Recheck.Zermelo.Mark A) fun (γ : Recheck.Zermelo.Mark A) => @Recheck.Zermelo.Choice A γ) (∀ (I : Type u_1) (F : I → A → Prop), (∀ (i : I), @Exists A fun (a : A) => F i a) → @Exists (A → I → Prop) fun (S : A → I → Prop) => @PhilosophyLean.Russell.Book.Selections.Represents A I F S)
~~~

</details>

## S2

`Recheck.Zermelo.ofPick`　[Lean 声明与证明](../checks/Zermelo.lean#L40) · [原条 2644](../entries/09-Russell.md#2644)

对非空子类所成的一个指标域有乘法公理，就有代表关系。

**范围**　由给定函数取图。对空子类没有代表。

~~~text
∀ {A : Type u_1}, PhilosophyLean.Russell.Book.Multiplicative (PhilosophyLean.Russell.Book.Selections.Live A) A → ∃ (γ : Recheck.Zermelo.Mark A), Recheck.Zermelo.Choice γ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, PhilosophyLean.Russell.Book.Multiplicative (PhilosophyLean.Russell.Book.Selections.Live A) A → @Exists (Recheck.Zermelo.Mark A) fun (γ : Recheck.Zermelo.Mark A) => @Recheck.Zermelo.Choice A γ
~~~

</details>

## S3

`Recheck.Zermelo.compareChains`　[Lean 声明与证明](../checks/Zermelo.lean#L68) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律，且 γ 对每一非空类恰好选出一个成员。同一 γ 下的任意两条合规良序，总有一条是另一条的初段，容许相等。

**范围**　1904 年第 514–515 页第 5 步。取第一处分歧，再取另一序在共同前段之后的第一项，免去先比序型的引理。

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → Recheck.Zermelo.Choice γ → ∀ (C D : Recheck.Zermelo.Chain γ), Recheck.Zermelo.Initial C D ∨ Recheck.Zermelo.Initial D C
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → @Recheck.Zermelo.Choice A γ → ∀ (C D : @Recheck.Zermelo.Chain A γ), Or (@Recheck.Zermelo.Initial A γ C D) (@Recheck.Zermelo.Initial A γ D C)
~~~

</details>

## S4

`Recheck.Zermelo.agrees`　[Lean 声明与证明](../checks/Zermelo.lean#L99) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，设 γ 在每个非空类中恰选一个成员。若 x 出现在一条 γ 序里，则对每个 y，y 在这条序中先于 x，当且仅当有一条 γ 序让 y 先于 x。

**范围**　第 515 页第 6 步。只在同一个 γ 下取并。

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → Recheck.Zermelo.Choice γ → ∀ (C : Recheck.Zermelo.Chain γ) {x : A}, C.mem x → ∀ (y : A), C.less y x ↔ Recheck.Zermelo.Earlier γ y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → @Recheck.Zermelo.Choice A γ → ∀ (C : @Recheck.Zermelo.Chain A γ) {x : A}, @Recheck.Zermelo.Chain.mem A γ C x → ∀ (y : A), Iff (@Recheck.Zermelo.Chain.less A γ C y x) (@Recheck.Zermelo.Earlier A γ y x)
~~~

</details>

## S5

`Recheck.Zermelo.exhausts`　[Lean 声明与证明](../checks/Zermelo.lean#L193) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，若 γ 为每一非空类选出唯一的类内成员，每一项都出现在某个依 γ 形成的序中。

**范围**　若漏掉任何项，从并的余部依 γ 只取一次。新序一旦成立，新项便已经在并中。

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → Recheck.Zermelo.Choice γ → ∀ (x : A), Recheck.Zermelo.Occurs γ x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → @Recheck.Zermelo.Choice A γ → ∀ (x : A), @Recheck.Zermelo.Occurs A γ x
~~~

</details>

## S6

`Recheck.Zermelo.wellOrder`　[Lean 声明与证明](../checks/Zermelo.lean#L204) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，若 γ 为每个非空类恰选定一个成员，则由所有合规 γ 序的先后取并所得的 Earlier γ 本身是良序，并且每项 x 都是 γ 从所有不先于 x 的项中选出的成员。

**范围**　罗素第 123 页的“直至取完”现在由并与添一项证明。A 可以为空，序的各点也可以有无穷多前项。

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → Recheck.Zermelo.Choice γ → Recheck.Zermelo.Follows γ (Recheck.Zermelo.Earlier γ)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → @Recheck.Zermelo.Choice A γ → @Recheck.Zermelo.Follows A γ (@Recheck.Zermelo.Earlier A γ)
~~~

</details>

## S7

`Recheck.Zermelo.determined`　[Lean 声明与证明](../checks/Zermelo.lean#L226) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律，且 γ 为每个非空类恰选定一个成员。原域上每个依 γ 逐项取出的良序 R 都等于所有合规 γ 序先后关系的并 Earlier γ。

**范围**　第 516 页。良序只询问各初段的补，γ 还要在其余非空子类上有值。

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → Recheck.Zermelo.Choice γ → ∀ {R : A → A → Prop}, Recheck.Zermelo.Follows γ R → R = Recheck.Zermelo.Earlier γ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {γ : Recheck.Zermelo.Mark A}, Recheck.Zermelo.EM → @Recheck.Zermelo.Choice A γ → ∀ {R : A → A → Prop}, @Recheck.Zermelo.Follows A γ R → @Eq (A → A → Prop) R (@Recheck.Zermelo.Earlier A γ)
~~~

</details>

## S8

`Recheck.Zermelo.fromOrder`　[Lean 声明与证明](../checks/Zermelo.lean#L234) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。给定良序 R，取各非空子类的首项可得一个选择关系，且 R 确实依此关系逐项取出。

**范围**　首项的存在来自良序，唯一来自可比性。第 123 页的等价在关系层成立。

~~~text
∀ {A : Type u_1}, Recheck.Zermelo.EM → ∀ {R : A → A → Prop}, PhilosophyLean.Russell.Book.WellOrdered R → Recheck.Zermelo.Choice (Recheck.Zermelo.minimum R) ∧ Recheck.Zermelo.Follows (Recheck.Zermelo.minimum R) R
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Zermelo.EM → ∀ {R : A → A → Prop}, @PhilosophyLean.Russell.Book.WellOrdered A R → And (@Recheck.Zermelo.Choice A (@Recheck.Zermelo.minimum A R)) (@Recheck.Zermelo.Follows A (@Recheck.Zermelo.minimum A R) R)
~~~

</details>

## S9

`Recheck.Zermelo.zermelo`　[Lean 声明与证明](../checks/Zermelo.lean#L243) · [原条 2644](../entries/09-Russell.md#2644)

用显式排中律，非空子类的代表关系存在等价于全域可良序。

**范围**　第 123 页。没有为代表关系另作函数抽取。

~~~text
∀ {A : Type u_1}, Recheck.Zermelo.EM → ((∃ (γ : Recheck.Zermelo.Mark A), Recheck.Zermelo.Choice γ) ↔ ∃ (R : A → A → Prop), PhilosophyLean.Russell.Book.WellOrdered R)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Zermelo.EM → Iff (@Exists (Recheck.Zermelo.Mark A) fun (γ : Recheck.Zermelo.Mark A) => @Recheck.Zermelo.Choice A γ) (@Exists (A → A → Prop) fun (R : A → A → Prop) => @PhilosophyLean.Russell.Book.WellOrdered A R)
~~~

</details>

## S10

`Recheck.Zermelo.three`　[Lean 声明与证明](../checks/Zermelo.lean#L261) · [原条 2644](../entries/09-Russell.md#2644)

在排中律下，三个位置上的指定关系 lt 是良序。

**范围**　显式讨论非空部类是否含头两项，不需要给所有部类预设判定函数。

~~~text
Recheck.Zermelo.EM → PhilosophyLean.Russell.Book.WellOrdered Recheck.Zermelo.lt
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Zermelo.EM → @PhilosophyLean.Russell.Book.WellOrdered Recheck.Zermelo.Place Recheck.Zermelo.lt
~~~

</details>

## S11

`Recheck.Zermelo.sameOrder`　[Lean 声明与证明](../checks/Zermelo.lean#L293) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。在给定三项序中，取首项的关系和 track 都是选择关系，二者不同，但按各自合规的序取得的先后关系都恰是原序 lt。

**范围**　此处三个余部分别是全域、末两项、末项。原文没有指定这个例子。

~~~text
Recheck.Zermelo.EM → Recheck.Zermelo.Choice (Recheck.Zermelo.minimum Recheck.Zermelo.lt) ∧ Recheck.Zermelo.Choice Recheck.Zermelo.track ∧ Recheck.Zermelo.minimum Recheck.Zermelo.lt ≠ Recheck.Zermelo.track ∧ Recheck.Zermelo.Earlier (Recheck.Zermelo.minimum Recheck.Zermelo.lt) = Recheck.Zermelo.lt ∧ Recheck.Zermelo.Earlier Recheck.Zermelo.track = Recheck.Zermelo.lt
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Zermelo.EM → And (@Recheck.Zermelo.Choice Recheck.Zermelo.Place (@Recheck.Zermelo.minimum Recheck.Zermelo.Place Recheck.Zermelo.lt)) (And (@Recheck.Zermelo.Choice Recheck.Zermelo.Place Recheck.Zermelo.track) (And (@Ne (Recheck.Zermelo.Mark Recheck.Zermelo.Place) (@Recheck.Zermelo.minimum Recheck.Zermelo.Place Recheck.Zermelo.lt) Recheck.Zermelo.track) (And (@Eq (Recheck.Zermelo.Place → Recheck.Zermelo.Place → Prop) (@Recheck.Zermelo.Earlier Recheck.Zermelo.Place (@Recheck.Zermelo.minimum Recheck.Zermelo.Place Recheck.Zermelo.lt)) Recheck.Zermelo.lt) (@Eq (Recheck.Zermelo.Place → Recheck.Zermelo.Place → Prop) (@Recheck.Zermelo.Earlier Recheck.Zermelo.Place Recheck.Zermelo.track) Recheck.Zermelo.lt))))
~~~

</details>

## S12

`Recheck.Zermelo.power`　[Lean 声明与证明](../checks/Zermelo.lean#L326) · [原条 2642](../entries/09-Russell.md#2642)

假定排中律。按任意指标集 I 给同一域 A 的各份副本加标记，能同时从每份取出一员，当且仅当对于每个指标 A 都非空。

**范围**　第 121 页。若有指标，只用一个元素。空指标时函数由空消去给出，底域也可以空。

~~~text
Recheck.Zermelo.EM → ∀ (I : Type u_2) (A : Type u_1), PhilosophyLean.Russell.Book.ProductNonzero (PhilosophyLean.Russell.Book.Selections.tagged fun (x : I) (x : A) => True) ↔ I → Nonempty A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Zermelo.EM → ∀ (I : Type u_2) (A : Type u_1), Iff (@PhilosophyLean.Russell.Book.ProductNonzero I (Prod A I) (@PhilosophyLean.Russell.Book.Selections.tagged A I fun (x : I) (x : A) => True)) (I → Nonempty A)
~~~

</details>

## S13

`Recheck.Zermelo.emptyCopies`　[Lean 声明与证明](../checks/Zermelo.lean#L339) · [原条 2642](../entries/09-Russell.md#2642)

空底域哪怕贴上不同指标，每个带标的类仍等于空类。

**范围**　“复制品两两没有共同项”不蕴含它们作为类互异，非空才排除此情形。

~~~text
∀ {I : Type u_1} (i j : I), PhilosophyLean.Russell.Book.Selections.tagged (fun (x : I) (x : Empty) => True) i = PhilosophyLean.Russell.Book.Selections.tagged (fun (x : I) (x : Empty) => True) j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type u_1} (i j : I), @Eq (Prod Empty I → Prop) (@PhilosophyLean.Russell.Book.Selections.tagged Empty I (fun (x : I) (x : Empty) => True) i) (@PhilosophyLean.Russell.Book.Selections.tagged Empty I (fun (x : I) (x : Empty) => True) j)
~~~

</details>

## S14

`Recheck.Zermelo.choosePairs`　[Lean 声明与证明](../checks/Zermelo.lean#L350) · [原条 2645](../entries/09-Russell.md#2645)

只给定每对类之间各有双射，用以所有带标双射为候选的乘法公理，可统一选好逐项双射。

**范围**　第 124 页手稿所说的选取。双方的类已经先按指标配好对，尚未要求有整体的双射。

~~~text
∀ {I : Type u_2} {D : I → Type u_1} {E : I → Type u_3}, PhilosophyLean.Russell.Book.Multiplicative I (Sigma (Recheck.Zermelo.BijAt D E)) → (∀ (i : I), PhilosophyLean.Russell.Book.Infinite.Same (D i) (E i)) → ∃ (f : (i : I) → D i → E i), ∀ (i : I), PhilosophyLean.Russell.Book.Infinite.Inj (f i) ∧ PhilosophyLean.Russell.Book.Infinite.Onto (f i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type u_2} {D : I → Type u_1} {E : I → Type u_3}, PhilosophyLean.Russell.Book.Multiplicative I (@Sigma I (@Recheck.Zermelo.BijAt I D E)) → (∀ (i : I), PhilosophyLean.Russell.Book.Infinite.Same (D i) (E i)) → @Exists ((i : I) → D i → E i) fun (f : (i : I) → D i → E i) => ∀ (i : I), And (@PhilosophyLean.Russell.Book.Infinite.Inj (D i) (E i) (f i)) (@PhilosophyLean.Russell.Book.Infinite.Onto (D i) (E i) (f i))
~~~

</details>

## S15

`Recheck.Zermelo.together`　[Lean 声明与证明](../checks/Zermelo.lean#L361) · [原条 2645](../entries/09-Russell.md#2645)

以各对域之间的双射加上指标所得的总集为域。若其中任意一个按 I 索引、逐项非空的类族都能同时选取，且每个指标处的两域间都有双射，则两边带指标的总和之间也有双射。

**范围**　第 124–125 页。选取完成后用原有的 assemble 逐项粘合。只给这条充分路线。

~~~text
∀ {I : Type u_2} {D : I → Type u_1} {E : I → Type u_3}, PhilosophyLean.Russell.Book.Multiplicative I (Sigma (Recheck.Zermelo.BijAt D E)) → (∀ (i : I), PhilosophyLean.Russell.Book.Infinite.Same (D i) (E i)) → PhilosophyLean.Russell.Book.Infinite.Same (Sigma D) (Sigma E)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type u_2} {D : I → Type u_1} {E : I → Type u_3}, PhilosophyLean.Russell.Book.Multiplicative I (@Sigma I (@Recheck.Zermelo.BijAt I D E)) → (∀ (i : I), PhilosophyLean.Russell.Book.Infinite.Same (D i) (E i)) → PhilosophyLean.Russell.Book.Infinite.Same (@Sigma I D) (@Sigma I E)
~~~

</details>

## S16

`Recheck.Zermelo.finiteSum`　[Lean 声明与证明](../checks/Zermelo.lean#L367) · [原条 2645](../entries/09-Russell.md#2645)

有限多对类各能配尽，带标总和可以配尽。

**范围**　第 124 页。把指标取作 Fin n，原有的有限乘法引理足够。

~~~text
∀ {n : Nat} {B : Fin n → Type u_1} {C : Fin n → Type u_2}, (∀ (i : Fin n), PhilosophyLean.Russell.Book.Infinite.Same (B i) (C i)) → PhilosophyLean.Russell.Book.Infinite.Same (Sigma B) (Sigma C)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {n : Nat} {B : Fin n → Type u_1} {C : Fin n → Type u_2}, (∀ (i : Fin n), PhilosophyLean.Russell.Book.Infinite.Same (B i) (C i)) → PhilosophyLean.Russell.Book.Infinite.Same (@Sigma (Fin n) B) (@Sigma (Fin n) C)
~~~

</details>

## S17

`Recheck.Zermelo.removeOutsiders`　[Lean 声明与证明](../checks/Zermelo.lean#L377) · [原条 2639](../entries/09-Russell.md#2639)

一个类同每区恰交于一员，截到全体选区之并，就只含这些代表。

**范围**　第 122 页乘法公理的存在句没有必要另禁外人。对这个类本身是否等于代表全体，两种说法仍有别。

~~~text
∀ {A : Type u_1} {I : Type u_2} {F : I → A → Prop} {D : A → Prop}, Recheck.Zermelo.OneInEach F D → PhilosophyLean.Russell.Book.Selections.Seats F fun (a : A) => D a ∧ ∃ (i : I), F i a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {I : Type u_2} {F : I → A → Prop} {D : A → Prop}, @Recheck.Zermelo.OneInEach A I F D → @PhilosophyLean.Russell.Book.Selections.Seats A I F fun (a : A) => And (D a) (@Exists I fun (i : I) => F i a)
~~~

</details>

## S18

`Recheck.Zermelo.disjointize`　[Lean 声明与证明](../checks/Zermelo.lean#L385) · [原条 2641](../entries/09-Russell.md#2641)

对任意族，存在代表关系等价于存在一个类，同每个带标的分支都恰有一个共同项。

**范围**　《数学原理》卷一第 558–559 页及《导论》第 122 页。只问存在，没有先选代表函数。

~~~text
∀ {A : Type u_1} {I : Type u_2} (F : I → A → Prop), (∃ (R : A → I → Prop), PhilosophyLean.Russell.Book.Selections.Represents F R) ↔ ∃ (D : A × I → Prop), Recheck.Zermelo.OneInEach (PhilosophyLean.Russell.Book.Selections.tagged F) D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {I : Type u_2} (F : I → A → Prop), Iff (@Exists (A → I → Prop) fun (R : A → I → Prop) => @PhilosophyLean.Russell.Book.Selections.Represents A I F R) (@Exists (Prod A I → Prop) fun (D : Prod A I → Prop) => @Recheck.Zermelo.OneInEach (Prod A I) I (@PhilosophyLean.Russell.Book.Selections.tagged A I F) D)
~~~

</details>

## S19

`Recheck.Zermelo.exclusiveForm`　[Lean 声明与证明](../checks/Zermelo.lean#L420) · [原条 2644](../entries/09-Russell.md#2644)

每一互斥非空族有横截类，等价于每个域的非空子类有代表关系。

**范围**　《数学原理》卷一第 564–565 页。逆推需要把成员域换成带指标的积域，故外面全称量化到域。

~~~text
Recheck.Zermelo.Exclusive ↔ ∀ (A : Type u_1), ∃ (γ : Recheck.Zermelo.Mark A), Recheck.Zermelo.Choice γ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Iff Recheck.Zermelo.Exclusive (∀ (A : Type u_1), @Exists (Recheck.Zermelo.Mark A) fun (γ : Recheck.Zermelo.Mark A) => @Recheck.Zermelo.Choice A γ)
~~~

</details>

## S20

`Recheck.Zermelo.subrelation`　[Lean 声明与证明](../checks/Zermelo.lean#L440) · [原条 2644](../entries/09-Russell.md#2644)

每个关系都能在任意指定的右域子类上截出恰有一个左项的子关系，等价于每一域都能给出非空子类的代表。

**范围**　第 122 页。右域只能是原右域的子类。保留右域相等，排除额外的配对。

~~~text
Recheck.Zermelo.Restricted ↔ ∀ (A : Type u_1), ∃ (γ : Recheck.Zermelo.Mark A), Recheck.Zermelo.Choice γ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Iff Recheck.Zermelo.Restricted (∀ (A : Type u_1), @Exists (Recheck.Zermelo.Mark A) fun (γ : Recheck.Zermelo.Mark A) => @Recheck.Zermelo.Choice A γ)
~~~

</details>

## S21

`Recheck.Zermelo.allOrders`　[Lean 声明与证明](../checks/Zermelo.lean#L458) · [原条 2644](../entries/09-Russell.md#2644)

假定排中律。每个成员类都非空的两两互斥族都可取一个在各类中恰含一项的横截类，当且仅当每个域上都存在良序。

**范围**　加上显式排中律。此处不预设任何已经良序的全集。

~~~text
Recheck.Zermelo.EM → (Recheck.Zermelo.Exclusive ↔ ∀ (A : Type u_1), ∃ (R : A → A → Prop), PhilosophyLean.Russell.Book.WellOrdered R)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Zermelo.EM → Iff Recheck.Zermelo.Exclusive (∀ (A : Type u_1), @Exists (A → A → Prop) fun (R : A → A → Prop) => @PhilosophyLean.Russell.Book.WellOrdered A R)
~~~

</details>

## S22

`Recheck.Zermelo.glue`　[Lean 声明与证明](../checks/Zermelo.lean#L476) · [原条 2645](../entries/09-Russell.md#2645)

每边的类各自两两不交，若已有一个同时选定逐对双射关系的关系，所有入选的二元关系之并配尽两边的并。

**范围**　卷二第 70 页的 ω 和关系之和。互斥性分别保证正向和反向唯一。

~~~text
∀ {A B J : Type u_1} {F : J → A → Prop} {G : J → B → Prop}, PhilosophyLean.Russell.Book.Selections.Apart F → PhilosophyLean.Russell.Book.Selections.Apart G → ∀ {T : (A → B → Prop) → J → Prop}, PhilosophyLean.Russell.Book.Selections.Represents (fun (i : J) => Recheck.Zermelo.Pairs (F i) (G i)) T → Recheck.Zermelo.Pairs (Recheck.Zermelo.members F) (Recheck.Zermelo.members G) (Recheck.Zermelo.bundle T)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B J : Type u_1} {F : J → A → Prop} {G : J → B → Prop}, @PhilosophyLean.Russell.Book.Selections.Apart A J F → @PhilosophyLean.Russell.Book.Selections.Apart B J G → ∀ {T : (A → B → Prop) → J → Prop}, @PhilosophyLean.Russell.Book.Selections.Represents (A → B → Prop) J (fun (i : J) => @Recheck.Zermelo.Pairs A B (F i) (G i)) T → @Recheck.Zermelo.Pairs A B (@Recheck.Zermelo.members A J F) (@Recheck.Zermelo.members B J G) (@Recheck.Zermelo.bundle A B J T)
~~~

</details>

## S23

`Recheck.Zermelo.logicalSum`　[Lean 声明与证明](../checks/Zermelo.lean#L506) · [原条 2645](../entries/09-Russell.md#2645)

互斥族已按指标配好，各对都有双射关系。给定互斥族的乘法公理，两并之间有双射关系。

**范围**　第 124 页。两组的成员可以处在不同类型。此处直接处理裸的并，不把标签留给成员。

~~~text
∀ {A B J : Type u_1}, Recheck.Zermelo.Exclusive → ∀ {F : J → A → Prop} {G : J → B → Prop}, PhilosophyLean.Russell.Book.Selections.Apart F → PhilosophyLean.Russell.Book.Selections.Apart G → (∀ (i : J), ∃ (R : A → B → Prop), Recheck.Zermelo.Pairs (F i) (G i) R) → ∃ (S : A → B → Prop), Recheck.Zermelo.Pairs (Recheck.Zermelo.members F) (Recheck.Zermelo.members G) S
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B J : Type u_1}, Recheck.Zermelo.Exclusive → ∀ {F : J → A → Prop} {G : J → B → Prop}, @PhilosophyLean.Russell.Book.Selections.Apart A J F → @PhilosophyLean.Russell.Book.Selections.Apart B J G → (∀ (i : J), @Exists (A → B → Prop) fun (R : A → B → Prop) => @Recheck.Zermelo.Pairs A B (F i) (G i) R) → @Exists (A → B → Prop) fun (S : A → B → Prop) => @Recheck.Zermelo.Pairs A B (@Recheck.Zermelo.members A J F) (@Recheck.Zermelo.members B J G) S
~~~

</details>

## S24

`Recheck.Zermelo.twoDistricts`　[Lean 声明与证明](../checks/Zermelo.lean#L516) · [原条 2640](../entries/09-Russell.md#2640)

在排中律下，恰有两个选区时，两套不同的逐区人选能给出同一名单，当且仅当至少有两名相异的选民同时属于两个选区。

**范围**　第 120 页。每区必选且只选一人。若一个位置变了，原来那人只能在另一位置重现。

~~~text
∀ {A : Type u_1}, Recheck.Zermelo.EM → ∀ (F : Bool → A → Prop), (∃ (s : Bool → A), ∃ (t : Bool → A), PhilosophyLean.Russell.Book.Selector F s ∧ PhilosophyLean.Russell.Book.Selector F t ∧ s ≠ t ∧ Recheck.Zermelo.SameList s t) ↔ ∃ (a : A), ∃ (b : A), a ≠ b ∧ (∀ (i : Bool), F i a) ∧ ∀ (i : Bool), F i b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Zermelo.EM → ∀ (F : Bool → A → Prop), Iff (@Exists (Bool → A) fun (s : Bool → A) => @Exists (Bool → A) fun (t : Bool → A) => And (@PhilosophyLean.Russell.Book.Selector Bool A F s) (And (@PhilosophyLean.Russell.Book.Selector Bool A F t) (And (@Ne (Bool → A) s t) (@Recheck.Zermelo.SameList A Bool s t)))) (@Exists A fun (a : A) => @Exists A fun (b : A) => And (@Ne A a b) (And (∀ (i : Bool), F i a) (∀ (i : Bool), F i b)))
~~~

</details>

## S25

`Recheck.Zermelo.circuit`　[Lean 声明与证明](../checks/Zermelo.lean#L563) · [原条 2640](../entries/09-Russell.md#2640)

有三个选区时，即便任意两区至多共有一员，逐区人选仍可能变化而总名单不变。

**范围**　各区候选为本位与下一位，改选下一位后总名单仍为三人。这是对上一定理指标范围的检验。

~~~text
∃ (F : Recheck.Zermelo.Place → Recheck.Zermelo.Place → Prop), ∃ (s : Recheck.Zermelo.Place → Recheck.Zermelo.Place), ∃ (t : Recheck.Zermelo.Place → Recheck.Zermelo.Place), (∀ (i j x y : Recheck.Zermelo.Place), i ≠ j → F i x → F j x → F i y → F j y → x = y) ∧ PhilosophyLean.Russell.Book.Selector F s ∧ PhilosophyLean.Russell.Book.Selector F t ∧ s ≠ t ∧ Recheck.Zermelo.SameList s t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Recheck.Zermelo.Place → Recheck.Zermelo.Place → Prop) fun (F : Recheck.Zermelo.Place → Recheck.Zermelo.Place → Prop) => @Exists (Recheck.Zermelo.Place → Recheck.Zermelo.Place) fun (s : Recheck.Zermelo.Place → Recheck.Zermelo.Place) => @Exists (Recheck.Zermelo.Place → Recheck.Zermelo.Place) fun (t : Recheck.Zermelo.Place → Recheck.Zermelo.Place) => And (∀ (i j x y : Recheck.Zermelo.Place), @Ne Recheck.Zermelo.Place i j → F i x → F j x → F i y → F j y → @Eq Recheck.Zermelo.Place x y) (And (@PhilosophyLean.Russell.Book.Selector Recheck.Zermelo.Place Recheck.Zermelo.Place F s) (And (@PhilosophyLean.Russell.Book.Selector Recheck.Zermelo.Place Recheck.Zermelo.Place F t) (And (@Ne (Recheck.Zermelo.Place → Recheck.Zermelo.Place) s t) (@Recheck.Zermelo.SameList Recheck.Zermelo.Place Recheck.Zermelo.Place s t))))
~~~

</details>

## S26

`Recheck.Zermelo.empty`　[Lean 声明与证明](../checks/Zermelo.lean#L583) · [原条 2655](../entries/09-Russell.md#2655)

假定排中律。指标域 I 与个体域 A 的乘法公理成立，当且仅当对 A 上每个以 I 为指标的类族都成立如下等价式，乘积为空当且仅当至少一个因子为空。

**范围**　第 122 页的函数写法。另列排中律，检验没有用内置的选择来证明等价。

~~~text
∀ {A : Type u_1} {I : Type u_2}, Recheck.Zermelo.EM → (PhilosophyLean.Russell.Book.Multiplicative I A ↔ ∀ (F : I → A → Prop), ¬PhilosophyLean.Russell.Book.ProductNonzero F ↔ ∃ (i : I), ∀ (a : A), ¬F i a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {I : Type u_2}, Recheck.Zermelo.EM → Iff (PhilosophyLean.Russell.Book.Multiplicative I A) (∀ (F : I → A → Prop), Iff (Not (@PhilosophyLean.Russell.Book.ProductNonzero I A F)) (@Exists I fun (i : I) => ∀ (a : A), Not (F i a)))
~~~

</details>
