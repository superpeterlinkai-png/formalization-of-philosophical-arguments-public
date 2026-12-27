# 亚里士多德　虹的弧、锯的材料与呼吸的条件　·　Aristotle

[校记与原典位置](../Aristotle.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Aristotle.lean)

## S1

`Recheck.AristotleStudy.wallAndBreath`　[Lean 声明与证明](../checks/Aristotle.lean#L6)

若凡呼吸者都是动物，墙都不是动物，且有呼吸者也有不呼吸的动物，则墙都不呼吸，动物并不全都呼吸，也没有一个仅取“是动物”这一命题为输入的判据能对每一项判准它是否呼吸。

**范围**　墙的结论单从前两项得到。另加两项存在条件才能用动物内部的差别检验判据。

~~~text
∀ {X : Type} (animal breath wall : X → Prop), (∀ (x : X), breath x → animal x) → (∀ (x : X), wall x → ¬animal x) → (∃ (x : X), breath x) → (∃ (y : X), animal y ∧ ¬breath y) → (∀ (x : X), wall x → ¬breath x) ∧ (¬∀ (x : X), animal x → breath x) ∧ ¬∃ (f : Prop → Prop), ∀ (x : X), f (animal x) ↔ breath x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (animal breath wall : X → Prop), (∀ (x : X), breath x → animal x) → (∀ (x : X), wall x → Not (animal x)) → (@Exists X fun (x : X) => breath x) → (@Exists X fun (y : X) => And (animal y) (Not (breath y))) → And (∀ (x : X), wall x → Not (breath x)) (And (Not (∀ (x : X), animal x → breath x)) (Not (@Exists (Prop → Prop) fun (f : Prop → Prop) => ∀ (x : X), Iff (f (animal x)) (breath x))))
~~~

</details>

## S2

`Recheck.AristotleStudy.horizon`　[Lean 声明与证明](../checks/Aristotle.lean#L26)

设每对对径点的有向高度和为圆心高度的两倍，且有点与圆心等高。圆心高度为零时，一端非负恰好在另一端非正时。圆心低于地平面时，凡一端非负则另一端为负，且有一对两端都为负。每对至少一端非负，当且仅当圆心高度非负。

**范围**　高度取整数。两端的对应及和式已给定，只核地平面截取的结果。

~~~text
∀ {X : Type} (height : X → Int) (opposite : X → X) (center : Int), (∀ (x : X), height x + height (opposite x) = 2 * center) → (∃ (x : X), height x = center) → (center = 0 → ∀ (x : X), 0 ≤ height x ↔ height (opposite x) ≤ 0) ∧ (center < 0 → (∀ (x : X), 0 ≤ height x → height (opposite x) < 0) ∧ ∃ (x : X), height x < 0 ∧ height (opposite x) < 0) ∧ ((∀ (x : X), 0 ≤ height x ∨ 0 ≤ height (opposite x)) ↔ 0 ≤ center)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (height : X → Int) (opposite : X → X) (center : Int), (∀ (x : X), @Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (height x) (height (opposite x))) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 center)) → (@Exists X fun (x : X) => @Eq Int (height x) center) → And (@Eq Int center 0 → ∀ (x : X), Iff (@LE.le Int Int.instLEInt 0 (height x)) (@LE.le Int Int.instLEInt (height (opposite x)) 0)) (And (@LT.lt Int Int.instLTInt center 0 → And (∀ (x : X), @LE.le Int Int.instLEInt 0 (height x) → @LT.lt Int Int.instLTInt (height (opposite x)) 0) (@Exists X fun (x : X) => And (@LT.lt Int Int.instLTInt (height x) 0) (@LT.lt Int Int.instLTInt (height (opposite x)) 0))) (Iff (∀ (x : X), Or (@LE.le Int Int.instLEInt 0 (height x)) (@LE.le Int Int.instLEInt 0 (height (opposite x)))) (@LE.le Int Int.instLEInt 0 center)))
~~~

</details>

## S3

`Recheck.AristotleStudy.saw`　[Lean 声明与证明](../checks/Aristotle.lean#L53)

若能锯开就须有锯齿，有锯齿又须用铁，则不用铁就不能锯开。凡用铁的都能锯开，当且仅当凡用铁的都有锯齿且凡有锯齿的都能锯开。只要有用铁而无锯齿的，便不能说用铁的都能锯开。

**范围**　把选定的制作要求逐项作为必要条件。铁和齿的关系只就这个模型而言。

~~~text
∀ {X : Type} (cuts teeth iron : X → Prop), (∀ (x : X), cuts x → teeth x) → (∀ (x : X), teeth x → iron x) → (∀ (x : X), ¬iron x → ¬cuts x) ∧ ((∀ (x : X), iron x → cuts x) ↔ (∀ (x : X), iron x → teeth x) ∧ ∀ (x : X), teeth x → cuts x) ∧ ((∃ (x : X), iron x ∧ ¬teeth x) → ¬∀ (x : X), iron x → cuts x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (cuts teeth iron : X → Prop), (∀ (x : X), cuts x → teeth x) → (∀ (x : X), teeth x → iron x) → And (∀ (x : X), Not (iron x) → Not (cuts x)) (And (Iff (∀ (x : X), iron x → cuts x) (And (∀ (x : X), iron x → teeth x) (∀ (x : X), teeth x → cuts x))) ((@Exists X fun (x : X) => And (iron x) (Not (teeth x))) → Not (∀ (x : X), iron x → cuts x)))
~~~

</details>

## S4

`Recheck.AristotleStudy.Drama.consistent`　[Lean 声明与证明](../checks/Aristotle.lean#L103)

所列次序满足三项比较，既不容两种安排相互更好，也满足传递律。

**范围**　本段把四种情节逐一排出高下。这里只按本段次序给出一个可行的比较关系。

~~~text
Recheck.AristotleStudy.Drama.Comparisons Recheck.AristotleStudy.Drama.order ∧ (∀ (x y : Recheck.AristotleStudy.Drama.Plot), Recheck.AristotleStudy.Drama.order x y → ¬Recheck.AristotleStudy.Drama.order y x) ∧ ∀ (x y z : Recheck.AristotleStudy.Drama.Plot), Recheck.AristotleStudy.Drama.order x y → Recheck.AristotleStudy.Drama.order y z → Recheck.AristotleStudy.Drama.order x z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.AristotleStudy.Drama.Comparisons Recheck.AristotleStudy.Drama.order) (And (∀ (x y : Recheck.AristotleStudy.Drama.Plot), Recheck.AristotleStudy.Drama.order x y → Not (Recheck.AristotleStudy.Drama.order y x)) (∀ (x y z : Recheck.AristotleStudy.Drama.Plot), Recheck.AristotleStudy.Drama.order x y → Recheck.AristotleStudy.Drama.order y z → Recheck.AristotleStudy.Drama.order x z))
~~~

</details>

## S5

`Recheck.AristotleStudy.Drama.switches`　[Lean 声明与证明](../checks/Aristotle.lean#L111)

取任一不对称的「较好」关系，假定三项比较成立。知情在先时，动手优于停手，反过来不成立。原来不知情时，临事认出而未下手优于事后认出，反过来也不成立。

**范围**　下手前才认出和起初已知亲属关系，二者在这里记作不同的情形。

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), (∀ (x y : Recheck.AristotleStudy.Drama.Plot), better x y → ¬better y x) → Recheck.AristotleStudy.Drama.Comparisons better → better Recheck.AristotleStudy.Drama.Plot.knowsActs Recheck.AristotleStudy.Drama.Plot.knowsStops ∧ ¬better Recheck.AristotleStudy.Drama.Plot.learnsAfter Recheck.AristotleStudy.Drama.Plot.learnsInTime ∧ better Recheck.AristotleStudy.Drama.Plot.learnsInTime Recheck.AristotleStudy.Drama.Plot.learnsAfter ∧ ¬better Recheck.AristotleStudy.Drama.Plot.knowsStops Recheck.AristotleStudy.Drama.Plot.knowsActs
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), (∀ (x y : Recheck.AristotleStudy.Drama.Plot), better x y → Not (better y x)) → Recheck.AristotleStudy.Drama.Comparisons better → And (better Recheck.AristotleStudy.Drama.Plot.knowsActs Recheck.AristotleStudy.Drama.Plot.knowsStops) (And (Not (better Recheck.AristotleStudy.Drama.Plot.learnsAfter Recheck.AristotleStudy.Drama.Plot.learnsInTime)) (And (better Recheck.AristotleStudy.Drama.Plot.learnsInTime Recheck.AristotleStudy.Drama.Plot.learnsAfter) (Not (better Recheck.AristotleStudy.Drama.Plot.knowsStops Recheck.AristotleStudy.Drama.Plot.knowsActs))))
~~~

</details>

## S6

`Recheck.AristotleStudy.Drama.omission`　[Lean 声明与证明](../checks/Aristotle.lean#L120)

若「较好」关系不对称且满足三项比较，就不存在只按两段情节各自动手与否来比较的关系，能在一切起初知情状况相同的情节对上准确复现「较好」。

**范围**　若两段情节都是起初知情，或都起初不知，才要求复现。两类比较共用一个规则。

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), (∀ (x y : Recheck.AristotleStudy.Drama.Plot), better x y → ¬better y x) → Recheck.AristotleStudy.Drama.Comparisons better → ¬∃ (compare : Bool → Bool → Prop), ∀ (p q : Recheck.AristotleStudy.Drama.Plot), Recheck.AristotleStudy.Drama.knew p = Recheck.AristotleStudy.Drama.knew q → (better p q ↔ compare (Recheck.AristotleStudy.Drama.did p) (Recheck.AristotleStudy.Drama.did q))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), (∀ (x y : Recheck.AristotleStudy.Drama.Plot), better x y → Not (better y x)) → Recheck.AristotleStudy.Drama.Comparisons better → Not (@Exists (Bool → Bool → Prop) fun (compare : Bool → Bool → Prop) => ∀ (p q : Recheck.AristotleStudy.Drama.Plot), @Eq Bool (Recheck.AristotleStudy.Drama.knew p) (Recheck.AristotleStudy.Drama.knew q) → Iff (better p q) (compare (Recheck.AristotleStudy.Drama.did p) (Recheck.AristotleStudy.Drama.did q)))
~~~

</details>

## S7

`Recheck.AristotleStudy.Drama.knowledgeAlone`　[Lean 声明与证明](../checks/Aristotle.lean#L131)

若「较好」关系不对称且满足三项比较，就不能只凭两段情节各自起初是否知情，准确复现四种情节之间的所有高下判断。

**范围**　明知而动手与明知却停手，起初知情相同，仍有高下之别。

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), (∀ (x y : Recheck.AristotleStudy.Drama.Plot), better x y → ¬better y x) → Recheck.AristotleStudy.Drama.Comparisons better → ¬∃ (compare : Bool → Bool → Prop), ∀ (p q : Recheck.AristotleStudy.Drama.Plot), better p q ↔ compare (Recheck.AristotleStudy.Drama.knew p) (Recheck.AristotleStudy.Drama.knew q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), (∀ (x y : Recheck.AristotleStudy.Drama.Plot), better x y → Not (better y x)) → Recheck.AristotleStudy.Drama.Comparisons better → Not (@Exists (Bool → Bool → Prop) fun (compare : Bool → Bool → Prop) => ∀ (p q : Recheck.AristotleStudy.Drama.Plot), Iff (better p q) (compare (Recheck.AristotleStudy.Drama.knew p) (Recheck.AristotleStudy.Drama.knew q)))
~~~

</details>

## S8

`Recheck.AristotleStudy.Drama.recover`　[Lean 声明与证明](../checks/Aristotle.lean#L146)

由每种情节的起初知情与否、实际动手与否，可以依表还原该情节。反过来，任取两项是非值，所还原的情节也恰有这两项记录。

**范围**　两项合用能辨别此处列出的四种安排。临事认出以外的其他停手原因未列在表内。

~~~text
(∀ (p : Recheck.AristotleStudy.Drama.Plot), Recheck.AristotleStudy.Drama.reconstruct (Recheck.AristotleStudy.Drama.knew p) (Recheck.AristotleStudy.Drama.did p) = p) ∧ ∀ (k d : Bool), Recheck.AristotleStudy.Drama.knew (Recheck.AristotleStudy.Drama.reconstruct k d) = k ∧ Recheck.AristotleStudy.Drama.did (Recheck.AristotleStudy.Drama.reconstruct k d) = d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (p : Recheck.AristotleStudy.Drama.Plot), @Eq Recheck.AristotleStudy.Drama.Plot (Recheck.AristotleStudy.Drama.reconstruct (Recheck.AristotleStudy.Drama.knew p) (Recheck.AristotleStudy.Drama.did p)) p) (∀ (k d : Bool), And (@Eq Bool (Recheck.AristotleStudy.Drama.knew (Recheck.AristotleStudy.Drama.reconstruct k d)) k) (@Eq Bool (Recheck.AristotleStudy.Drama.did (Recheck.AristotleStudy.Drama.reconstruct k d)) d))
~~~

</details>

## S9

`Recheck.AristotleStudy.Drama.preserves`　[Lean 声明与证明](../checks/Aristotle.lean#L153)

任取四种情节之间的一种比较关系，总有一个以两份记录为输入的比较关系，使对任意两种情节的判断与对其记录的判断等值。每份记录包括起初知情与否、实际动手与否。

**范围**　这里甚至不要求原比较满足本段的三项判断。四种情节都能由记录复原，因而可以沿用原先的比较。

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), ∃ (compare : Bool × Bool → Bool × Bool → Prop), ∀ (p q : Recheck.AristotleStudy.Drama.Plot), better p q ↔ compare (Recheck.AristotleStudy.Drama.knew p, Recheck.AristotleStudy.Drama.did p) (Recheck.AristotleStudy.Drama.knew q, Recheck.AristotleStudy.Drama.did q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (better : Recheck.AristotleStudy.Drama.Plot → Recheck.AristotleStudy.Drama.Plot → Prop), @Exists (Prod Bool Bool → Prod Bool Bool → Prop) fun (compare : Prod Bool Bool → Prod Bool Bool → Prop) => ∀ (p q : Recheck.AristotleStudy.Drama.Plot), Iff (better p q) (compare (@Prod.mk Bool Bool (Recheck.AristotleStudy.Drama.knew p) (Recheck.AristotleStudy.Drama.did p)) (@Prod.mk Bool Bool (Recheck.AristotleStudy.Drama.knew q) (Recheck.AristotleStudy.Drama.did q)))
~~~

</details>
