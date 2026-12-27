# 莱布尼茨　睡者的状态与两栏的相应　·　Leibniz

[校记与原典位置](../Leibniz.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Leibniz.lean)

## S1

`Recheck.LeibnizStudy.throughBody`　[Lean 声明与证明](../checks/Leibniz.lean#L5)

若每一运动都传到身体，每项身体变化都有相应的知觉，且这样的知觉也表达传来这种影响的运动，那么对每一运动都可指出它所引起的身体变化和相应的知觉，后者表达这一运动。

**范围**　答阿尔诺第 594–596 页。把经身体而表达运动这一步列为条件，未要求这些知觉都清楚分明。

~~~text
∀ {U B M : Type} (reaches : U → B → Prop) (corresponds : B → M → Prop) (expresses : M → U → Prop), (∀ (u : U), ∃ (b : B), reaches u b) → (∀ (b : B), ∃ (m : M), corresponds b m) → (∀ (u : U) (b : B) (m : M), reaches u b → corresponds b m → expresses m u) → ∀ (u : U), ∃ (b : B), ∃ (m : M), reaches u b ∧ corresponds b m ∧ expresses m u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {U B M : Type} (reaches : U → B → Prop) (corresponds : B → M → Prop) (expresses : M → U → Prop), (∀ (u : U), @Exists B fun (b : B) => reaches u b) → (∀ (b : B), @Exists M fun (m : M) => corresponds b m) → (∀ (u : U) (b : B) (m : M), reaches u b → corresponds b m → expresses m u) → ∀ (u : U), @Exists B fun (b : B) => @Exists M fun (m : M) => And (reaches u b) (And (corresponds b m) (expresses m u))
~~~

</details>

## S2

`Recheck.LeibnizStudy.prickAtB`　[Lean 声明与证明](../checks/Leibniz.lean#L18)

若 A 时灵魂表达物体的状态，两列各循本身规律变化时保持相应，B 时身体受针刺，且灵魂对这次针刺的表达便是痛感，则 B 时的灵魂表达同时的物体状态并感到痛。

**范围**　答阿尔诺第 596 页。两个函数各给同一列的后继。表达的保持是前提，痛限于这里的一次针刺。

~~~text
∀ {B S : Type} (b : B) (s : S) (motion : B → B) (succession : S → S) (expr : S → B → Prop) (prick : B → Prop) (pain : S → Prop), expr s b → (∀ (x : B) (y : S), expr y x → expr (succession y) (motion x)) → prick (motion b) → (∀ (y : S), expr y (motion b) → prick (motion b) → pain y) → expr (succession s) (motion b) ∧ pain (succession s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B S : Type} (b : B) (s : S) (motion : B → B) (succession : S → S) (expr : S → B → Prop) (prick : B → Prop) (pain : S → Prop), expr s b → (∀ (x : B) (y : S), expr y x → expr (succession y) (motion x)) → prick (motion b) → (∀ (y : S), expr y (motion b) → prick (motion b) → pain y) → And (expr (succession s) (motion b)) (pain (succession s))
~~~

</details>

## S3

`Recheck.LeibnizStudy.beforeThePrick`　[Lean 声明与证明](../checks/Leibniz.lean#L31)

若曾有先受针的运动影响而未分明觉察的状态，这种影响伴有对针刺诸原因的表象，且此表象为后来痛感的一个原因，那么在某先前状态中已有这一表象，仍未分明觉察它，后来痛感的原因却已在其中。

**范围**　第 596–597 页。这里的表象和分明觉察都针对针刺诸原因。

~~~text
∀ {S : Type} (affected represented distinct ground : S → Prop), (∃ (s : S), affected s ∧ ¬distinct s) → (∀ (s : S), affected s → represented s) → (∀ (s : S), represented s → ground s) → ∃ (s : S), represented s ∧ ¬distinct s ∧ ground s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (affected represented distinct ground : S → Prop), (@Exists S fun (s : S) => And (affected s) (Not (distinct s))) → (∀ (s : S), affected s → represented s) → (∀ (s : S), represented s → ground s) → @Exists S fun (s : S) => And (represented s) (And (Not (distinct s)) (ground s))
~~~

</details>

## S4

`Recheck.LeibnizStudy.bestWithRestFixed`　[Lean 声明与证明](../checks/Leibniz.lean#L42)

若安排 (a,b) 获准且没有更优的许可整体，固定 b 后每一获准的局部改进又都会改善整体，那么 (a,b) 获准且在 b 不变时没有更好的许可局部。任何局部优于 a 的许可安排都必须改变 b。

**范围**　“更好”分别用于局部和整体，假定二者在其余安排不变时的联系。

~~~text
∀ {X Y : Type} (allowed : X → Y → Prop) (betterPart : X → X → Prop) (betterWhole : X → Y → X → Y → Prop) (a : X) (b : Y), allowed a b → (∀ (x : X) (y : Y), allowed x y → ¬betterWhole x y a b) → (∀ (x : X), allowed x b → betterPart x a → betterWhole x b a b) → (allowed a b ∧ ∀ (x : X), allowed x b → ¬betterPart x a) ∧ ∀ (x : X) (y : Y), allowed x y → betterPart x a → y ≠ b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X Y : Type} (allowed : X → Y → Prop) (betterPart : X → X → Prop) (betterWhole : X → Y → X → Y → Prop) (a : X) (b : Y), allowed a b → (∀ (x : X) (y : Y), allowed x y → Not (betterWhole x y a b)) → (∀ (x : X), allowed x b → betterPart x a → betterWhole x b a b) → And (And (allowed a b) (∀ (x : X), allowed x b → Not (betterPart x a))) (∀ (x : X) (y : Y), allowed x y → betterPart x a → @Ne Y y b)
~~~

</details>

## S5

`Recheck.LeibnizStudy.fromTheChoice`　[Lean 声明与证明](../checks/Leibniz.lean#L57)

设凡受造的世界都至少与每个候选者同样好。选择它而舍别一世界须有理由，而若两者彼此都不逊于对方就没有这样的理由。给定已受造的世界，那么相对于每个不同的世界，它都不逊于后者，后者却达不到它的程度。

**范围**　读《神义论》第一部第 10 节的从结果判断，理由的限制来自《单子论》§§53–55。没有给出优越的程度。

~~~text
∀ {W : Type} (made : W → Prop) (asGood ground : W → W → Prop), (∀ (x : W), made x → ∀ (y : W), asGood x y) → (∀ (x : W), made x → ∀ (y : W), y ≠ x → ground x y) → (∀ (x y : W), asGood x y → asGood y x → ¬ground x y) → ∀ (a : W), made a → ∀ (y : W), y ≠ a → asGood a y ∧ ¬asGood y a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (made : W → Prop) (asGood ground : W → W → Prop), (∀ (x : W), made x → ∀ (y : W), asGood x y) → (∀ (x : W), made x → ∀ (y : W), @Ne W y x → ground x y) → (∀ (x y : W), asGood x y → asGood y x → Not (ground x y)) → ∀ (a : W), made a → ∀ (y : W), @Ne W y a → And (asGood a y) (Not (asGood y a))
~~~

</details>
