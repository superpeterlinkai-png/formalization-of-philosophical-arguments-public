# 卡尔纳普　从物理条件到感觉、从测量到推论　·　CarnapExamples

[校记与原典位置](../CarnapExamples.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/CarnapExamples.lean)

## S1

`Recheck.CarnapStudy.sensoryDetermination`　[Lean 声明与证明](../checks/CarnapExamples.lean#L9)

任一起始感觉至多接上一种结果感觉，当且仅当凡按 z 配到同一起始感觉的两个物理条件，经 p 求结果、再经 r 配感觉，所得都相同。

**范围**　要接上两种感觉，须有物理条件同时给出起点和经 p、r 所得的终点。这里容许某些起始感觉没有对应项。

~~~text
∀ {I J X Y : Type} (z : I → X) (p : I → J) (r : J → Y), (∀ (a : X) (b c : Y), Recheck.CarnapStudy.sensoryLink z p r a b → Recheck.CarnapStudy.sensoryLink z p r a c → b = c) ↔ ∀ (i j : I), z i = z j → r (p i) = r (p j)
~~~

## S2

`Recheck.CarnapStudy.sameAssignment`　[Lean 声明与证明](../checks/CarnapExamples.lean#L20)

用布尔对作条件与结果，感觉都读第一位。存在不同条件给出同一感觉。翻转首位的 p 和交换两位的 q 都做两次就复原。经 p 配属的结果感觉恰为起始感觉的反值，经 q 则任意两感觉都能接上。

**范围**　同一配属下，可以逐一检查四个条件。q 的第二位进入第一位，起始感觉没有指定它。

~~~text
let z := Prod.fst; let p := fun (x : Bool × Bool) => (!x.fst, x.snd); let q := fun (x : Bool × Bool) => (x.snd, x.fst); (∃ (i : Bool × Bool), ∃ (j : Bool × Bool), i ≠ j ∧ z i = z j) ∧ (∀ (i : Bool × Bool), p (p i) = i ∧ q (q i) = i) ∧ (∀ (a b : Bool), Recheck.CarnapStudy.sensoryLink z p z a b ↔ b = !a) ∧ ∀ (a b : Bool), Recheck.CarnapStudy.sensoryLink z q z a b
~~~

## S3

`Recheck.CarnapStudy.massAndWeight`　[Lean 声明与证明](../checks/CarnapExamples.lean#L45)

从「掂来甲重于乙」推出「甲质量较大」。有满足这条规则而质量未较大的情形，此时也必非掂来较重，单凭规则却不能一概排除掂来较重。任给两项各自可满足的质量假设，没有一项只读掂量结果的判断能在规则下由前者保证为真、后者保证为假。

**范围**　两个假设各可选自己的质量值，观察格都填假就仍合于这条单向规则。

~~~text
((∃ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w ∧ w.snd ≠ true) ∧ (∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → w.snd ≠ true → w.fst ≠ true) ∧ ¬∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → w.fst ≠ true) ∧ ∀ (a b : Bool → Prop), (∃ (m : Bool), a m) → (∃ (m : Bool), b m) → ¬∃ (o : Bool → Prop), (∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → a w.snd → o w.fst) ∧ ∀ (w : Bool × Bool), Recheck.CarnapStudy.weightComparison w → b w.snd → ¬o w.fst
~~~

## S4

`Recheck.CarnapStudy.chicagoEstimate`　[Lean 声明与证明](../checks/CarnapExamples.lean#L62)

总人数 n 大于 80 时，把已知的 60 人和按 0.73 估算的余下 n−80 人合并，以 100n 为共同分母，分子 6000+73(n−80) 等于 73n+160，严格介于 73n 和 75n 之间。

**范围**　预测值 0.73 取自芝加哥例。这里复算合并结果，已调查的八十人仍按已知数计。

~~~text
∀ (n : Nat), 80 < n → let all := 100 * 60 + 73 * (n - 80); all = 73 * n + 160 ∧ 73 * n < all ∧ all < 75 * n
~~~
