# 卡尔纳普　从物理条件到感觉、从测量到推论　·　CarnapExamples

[校记与原典位置](../CarnapExamples.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/CarnapExamples.lean)

## S1

`Recheck.CarnapStudy.sensoryDetermination`　[Lean 声明与证明](../checks/CarnapExamples.lean#L9)

任一起始感觉至多接上一种结果感觉，当且仅当凡按 z 配到同一起始感觉的两个物理条件，经 p 求结果、再经 r 配感觉，所得都相同。

**范围**　要接上两种感觉，须有物理条件同时给出起点和经 p、r 所得的终点。这里容许某些起始感觉没有对应项。

~~~text
∀ {I J X Y : Type} (z : I → X) (p : I → J) (r : J → Y), (∀ (a : X) (b c : Y), Recheck.CarnapStudy.sensoryLink z p r a b → Recheck.CarnapStudy.sensoryLink z p r a c → b = c) ↔ ∀ (i j : I), z i = z j → r (p i) = r (p j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I J X Y : Type} (z : I → X) (p : I → J) (r : J → Y), Iff (∀ (a : X) (b c : Y), @Recheck.CarnapStudy.sensoryLink I J X Y z p r a b → @Recheck.CarnapStudy.sensoryLink I J X Y z p r a c → @Eq Y b c) (∀ (i j : I), @Eq X (z i) (z j) → @Eq Y (r (p i)) (r (p j)))
~~~

</details>

## S2

`Recheck.CarnapStudy.sameAssignment`　[Lean 声明与证明](../checks/CarnapExamples.lean#L20)

用布尔对作条件与结果，感觉都读第一位。存在不同条件给出同一感觉。翻转首位的 p 和交换两位的 q 都做两次就复原。经 p 配属的结果感觉恰为起始感觉的反值，经 q 则任意两感觉都能接上。

**范围**　同一配属下，可以逐一检查四个条件。q 的第二位进入第一位，起始感觉没有指定它。

~~~text
let z := Prod.fst; let p := fun (x : Bool × Bool) => (!x.fst, x.snd); let q := fun (x : Bool × Bool) => (x.snd, x.fst); (∃ (i : Bool × Bool), ∃ (j : Bool × Bool), i ≠ j ∧ z i = z j) ∧ (∀ (i : Bool × Bool), p (p i) = i ∧ q (q i) = i) ∧ (∀ (a b : Bool), Recheck.CarnapStudy.sensoryLink z p z a b ↔ b = !a) ∧ ∀ (a b : Bool), Recheck.CarnapStudy.sensoryLink z q z a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let z := @Prod.fst Bool Bool; let p := fun (x : Prod Bool Bool) => @Prod.mk Bool Bool (not (@Prod.fst Bool Bool x)) (@Prod.snd Bool Bool x); let q := fun (x : Prod Bool Bool) => @Prod.mk Bool Bool (@Prod.snd Bool Bool x) (@Prod.fst Bool Bool x); And (@Exists (Prod Bool Bool) fun (i : Prod Bool Bool) => @Exists (Prod Bool Bool) fun (j : Prod Bool Bool) => And (@Ne (Prod Bool Bool) i j) (@Eq Bool (z i) (z j))) (And (∀ (i : Prod Bool Bool), And (@Eq (Prod Bool Bool) (p (p i)) i) (@Eq (Prod Bool Bool) (q (q i)) i)) (And (∀ (a b : Bool), Iff (@Recheck.CarnapStudy.sensoryLink (Prod Bool Bool) (Prod Bool Bool) Bool Bool z p z a b) (@Eq Bool b (not a))) (∀ (a b : Bool), @Recheck.CarnapStudy.sensoryLink (Prod Bool Bool) (Prod Bool Bool) Bool Bool z q z a b)))
~~~

</details>

## S3

`Recheck.CarnapStudy.massAndWeight`　[Lean 声明与证明](../checks/CarnapExamples.lean#L45)

从「掂来甲重于乙」推出「甲质量较大」。有满足这条规则而质量未较大的情形，此时也必非掂来较重，单凭规则却不能一概排除掂来较重。任给两项各自可满足的质量假设，没有一项只读掂量结果的判断能在规则下由前者保证为真、后者保证为假。

**范围**　两个假设各可选自己的质量值，观察格都填假就仍合于这条单向规则。

~~~text
((∃ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w ∧ w.snd ≠ true) ∧ (∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → w.snd ≠ true → w.fst ≠ true) ∧ ¬∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → w.fst ≠ true) ∧ ∀ (a b : Bool → Prop), (∃ (m : Bool), a m) → (∃ (m : Bool), b m) → ¬∃ (o : Bool → Prop), (∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → a w.snd → o w.fst) ∧ ∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → b w.snd → ¬o w.fst
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (And (@Exists (Prod Bool Bool) fun (w : Prod Bool Bool) => And (Recheck.CarnapStudy.weightComparison w) (@Ne Bool (@Prod.snd Bool Bool w) true)) (And (∀ (w : Prod Bool Bool), Recheck.CarnapStudy.weightComparison w → @Ne Bool (@Prod.snd Bool Bool w) true → @Ne Bool (@Prod.fst Bool Bool w) true) (Not (∀ (w : Prod Bool Bool), Recheck.CarnapStudy.weightComparison w → @Ne Bool (@Prod.fst Bool Bool w) true)))) (∀ (a b : Bool → Prop), (@Exists Bool fun (m : Bool) => a m) → (@Exists Bool fun (m : Bool) => b m) → Not (@Exists (Bool → Prop) fun (o : Bool → Prop) => And (∀ (w : Prod Bool Bool), Recheck.CarnapStudy.weightComparison w → a (@Prod.snd Bool Bool w) → o (@Prod.fst Bool Bool w)) (∀ (w : Prod Bool Bool), Recheck.CarnapStudy.weightComparison w → b (@Prod.snd Bool Bool w) → Not (o (@Prod.fst Bool Bool w)))))
~~~

</details>

## S4

`Recheck.CarnapStudy.chicagoEstimate`　[Lean 声明与证明](../checks/CarnapExamples.lean#L62)

总人数 n 大于 80 时，把已知的 60 人和按 0.73 估算的余下 n−80 人合并，以 100n 为共同分母，分子 6000+73(n−80) 等于 73n+160，严格介于 73n 和 75n 之间。

**范围**　预测值 0.73 取自芝加哥例。这里复算合并结果，已调查的八十人仍按已知数计。

~~~text
∀ (n : Nat), 80 < n → let all := 100 * 60 + 73 * (n - 80); all = 73 * n + 160 ∧ 73 * n < all ∧ all < 75 * n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), @LT.lt Nat instLTNat 80 n → let all := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 60) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 73 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n 80)); And (@Eq Nat all (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 73 n) 160)) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 73 n) all) (@LT.lt Nat instLTNat all (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 75 n)))
~~~

</details>
