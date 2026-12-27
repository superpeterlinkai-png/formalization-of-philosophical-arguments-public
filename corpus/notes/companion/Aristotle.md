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
