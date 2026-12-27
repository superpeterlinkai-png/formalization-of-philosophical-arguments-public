# 莱布尼茨　睡者的状态与两栏的相应　·　Leibniz

[校记与原典位置](../Leibniz.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Leibniz.lean)

## S1

`Recheck.LeibnizStudy.needleCriterion`　[Lean 声明与证明](../checks/Leibniz.lean#L7)

能在后继心灵状态上标出痛，使每一许可的初始身心配对在各自变化后有痛恰在有针刺时，当且仅当任意两组许可配对只要后继心灵状态相同，后继身体有无针刺就相同。

**范围**　只核某种痛的有无。身体与心灵各以自己的方式从 A 时进到 B 时。

~~~text
∀ {BodyA MindA BodyB MindB : Type} (allowed : BodyA → MindA → Prop) (move : BodyA → BodyB) (perceive : MindA → MindB) (prick : BodyB → Prop), (∃ (pain : MindB → Prop), ∀ (b : BodyA) (s : MindA), allowed b s → (pain (perceive s) ↔ prick (move b))) ↔ ∀ (b : BodyA) (s : MindA) (c : BodyA) (t : MindA), allowed b s → allowed c t → perceive s = perceive t → (prick (move b) ↔ prick (move c))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {BodyA MindA BodyB MindB : Type} (allowed : BodyA → MindA → Prop) (move : BodyA → BodyB) (perceive : MindA → MindB) (prick : BodyB → Prop), Iff (@Exists (MindB → Prop) fun (pain : MindB → Prop) => ∀ (b : BodyA) (s : MindA), allowed b s → Iff (pain (perceive s)) (prick (move b))) (∀ (b : BodyA) (s : MindA) (c : BodyA) (t : MindA), allowed b s → allowed c t → @Eq MindB (perceive s) (perceive t) → Iff (prick (move b)) (prick (move c)))
~~~

</details>

## S2

`Recheck.LeibnizStudy.antecedentDifference`　[Lean 声明与证明](../checks/Leibniz.lean#L26)

若初始的许可配对在变化后痛与针刺逐项相应，两组许可配对起初察觉到的内容相同，后来一组有针刺而另一组没有，则两组的初始心灵状态不同，后继心灵状态也不同。只据起初察觉到的内容，不能判准一切心灵状态后来是否痛。

**范围**　原先没有分明察觉的差别仍可在后来产生影响。

~~~text
∀ {BodyA MindA BodyB MindB Notice : Type} (allowed : BodyA → MindA → Prop) (move : BodyA → BodyB) (perceive : MindA → MindB) (prick : BodyB → Prop) (pain : MindB → Prop) (noticed : MindA → Notice), (∀ (b : BodyA) (s : MindA), allowed b s → (pain (perceive s) ↔ prick (move b))) → ∀ (b c : BodyA) (s t : MindA), allowed b s → allowed c t → noticed s = noticed t → prick (move b) → ¬prick (move c) → s ≠ t ∧ perceive s ≠ perceive t ∧ ¬∃ (forecast : Notice → Prop), ∀ (u : MindA), pain (perceive u) ↔ forecast (noticed u)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {BodyA MindA BodyB MindB Notice : Type} (allowed : BodyA → MindA → Prop) (move : BodyA → BodyB) (perceive : MindA → MindB) (prick : BodyB → Prop) (pain : MindB → Prop) (noticed : MindA → Notice), (∀ (b : BodyA) (s : MindA), allowed b s → Iff (pain (perceive s)) (prick (move b))) → ∀ (b c : BodyA) (s t : MindA), allowed b s → allowed c t → @Eq Notice (noticed s) (noticed t) → prick (move b) → Not (prick (move c)) → And (@Ne MindA s t) (And (@Ne MindB (perceive s) (perceive t)) (Not (@Exists (Notice → Prop) fun (forecast : Notice → Prop) => ∀ (u : MindA), Iff (pain (perceive u)) (forecast (noticed u)))))
~~~

</details>

## S3

`Recheck.LeibnizStudy.sleepingCases`　[Lean 声明与证明](../checks/Leibniz.lean#L45)

可令真配真、假配假都获准，两种初始心灵状态的觉察都为假。身体从真出发有针刺，从假出发没有。对所有许可配对都能使后继的痛与针刺相应，却没有任何痛的标法能在任意搭配下保持这种相应。

**范围**　为检验针刺例特取两值。把配对全部放开，变化规则照旧。

~~~text
∃ (allowed : Bool → Bool → Prop), ∃ (move : Bool → Bool), ∃ (perceive : Bool → Bool), ∃ (prick : Bool → Prop), ∃ (pain : Bool → Prop), ∃ (noticed : Bool → Bool), allowed true true ∧ allowed false false ∧ noticed true = false ∧ noticed false = false ∧ prick (move true) ∧ ¬prick (move false) ∧ (∀ (b s : Bool), allowed b s → (pain (perceive s) ↔ prick (move b))) ∧ ¬∃ (p : Bool → Prop), ∀ (b s : Bool), p (perceive s) ↔ prick (move b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (allowed : Bool → Bool → Prop) => @Exists (Bool → Bool) fun (move : Bool → Bool) => @Exists (Bool → Bool) fun (perceive : Bool → Bool) => @Exists (Bool → Prop) fun (prick : Bool → Prop) => @Exists (Bool → Prop) fun (pain : Bool → Prop) => @Exists (Bool → Bool) fun (noticed : Bool → Bool) => And (allowed true true) (And (allowed false false) (And (@Eq Bool (noticed true) false) (And (@Eq Bool (noticed false) false) (And (prick (move true)) (And (Not (prick (move false))) (And (∀ (b s : Bool), allowed b s → Iff (pain (perceive s)) (prick (move b))) (Not (@Exists (Bool → Prop) fun (p : Bool → Prop) => ∀ (b s : Bool), Iff (p (perceive s)) (prick (move b))))))))))
~~~

</details>

## S4

`Recheck.LeibnizStudy.bestWithRestFixed`　[Lean 声明与证明](../checks/Leibniz.lean#L62)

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

`Recheck.LeibnizStudy.jointImprovement`　[Lean 声明与证明](../checks/Leibniz.lean#L77)

可令 (3,3) 获准，任意固定其一为 3 的许可安排都使另一项不超过 3。同时准许 (2,5)，它的和大于 3＋3，且没有许可组合的和超过它，(3,5) 却不获准。

**范围**　比较单改某项与两项一起改动能得到的结果。

~~~text
∃ (allowed : Nat → Nat → Prop), allowed 3 3 ∧ (∀ (x : Nat), allowed x 3 → x ≤ 3) ∧ (∀ (y : Nat), allowed 3 y → y ≤ 3) ∧ allowed 2 5 ∧ 3 + 3 < 2 + 5 ∧ (∀ (x y : Nat), allowed x y → x + y ≤ 2 + 5) ∧ ¬allowed 3 5
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (allowed : Nat → Nat → Prop) => And (allowed 3 3) (And (∀ (x : Nat), allowed x 3 → @LE.le Nat instLENat x 3) (And (∀ (y : Nat), allowed 3 y → @LE.le Nat instLENat y 3) (And (allowed 2 5) (And (@LT.lt Nat instLTNat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 3 3) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 2 5)) (And (∀ (x y : Nat), allowed x y → @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x y) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 2 5)) (Not (allowed 3 5)))))))
~~~

</details>
