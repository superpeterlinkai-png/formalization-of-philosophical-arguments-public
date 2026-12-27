# 笛卡尔　两道虹弧的细表与内接三角形　·　Descartes

[校记与原典位置](../Descartes.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Descartes.lean)

## S1

`Recheck.DescartesStudy.printedResiduals`　[Lean 声明与证明](../checks/Descartes.lean#L40)

表中 HF 从 8000 到 9800 相隔 100，内弧重算与 ONP 列逐项相同。外弧 SQR 表值减重算值的非零项依次在 8100、8300、8400、8500 行，差数为 10′、60′、60′、60′。

**范围**　按十九行印数核算，保留差数方向。

~~~text
List.map Recheck.DescartesStudy.Ray.hf Recheck.DescartesStudy.grid = List.map (fun (j : Nat) => 8000 + 100 * j) (List.range 19) ∧ List.map Recheck.DescartesStudy.Ray.inner Recheck.DescartesStudy.grid = List.map Recheck.DescartesStudy.Ray.onp Recheck.DescartesStudy.grid ∧ List.filterMap (fun (x : Recheck.DescartesStudy.Ray) => if x.sqr = x.outer then none else some (x.hf, x.sqr - x.outer)) Recheck.DescartesStudy.grid = [(8100, 10), (8300, 60), (8400, 60), (8500, 60)]
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq (List Nat) (@List.map Recheck.DescartesStudy.Ray Nat Recheck.DescartesStudy.Ray.hf Recheck.DescartesStudy.grid) (@List.map Nat Nat (fun (j : Nat) => @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 8000 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 100 j)) (List.range 19))) (And (@Eq (List Int) (@List.map Recheck.DescartesStudy.Ray Int Recheck.DescartesStudy.Ray.inner Recheck.DescartesStudy.grid) (@List.map Recheck.DescartesStudy.Ray Int Recheck.DescartesStudy.Ray.onp Recheck.DescartesStudy.grid)) (@Eq (List (Prod Nat Int)) (@List.filterMap Recheck.DescartesStudy.Ray (Prod Nat Int) (fun (x : Recheck.DescartesStudy.Ray) => @ite (Option (Prod Nat Int)) (@Eq Int x.sqr x.outer) (x.sqr.instDecidableEq x.outer) (@none (Prod Nat Int)) (@some (Prod Nat Int) (@Prod.mk Nat Int x.hf (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) x.sqr x.outer)))) Recheck.DescartesStudy.grid) (@List.cons (Prod Nat Int) (@Prod.mk Nat Int 8100 10) (@List.cons (Prod Nat Int) (@Prod.mk Nat Int 8300 60) (@List.cons (Prod Nat Int) (@Prod.mk Nat Int 8400 60) (@List.cons (Prod Nat Int) (@Prod.mk Nat Int 8500 60) (@List.nil (Prod Nat Int))))))))
~~~

</details>

## S2

`Recheck.DescartesStudy.fadedEntry`　[Lean 声明与证明](../checks/Descartes.lean#L49)

任取整数角分 u，u 等于 36°24′ 加 180° 减去两倍 89°26′，当且仅当 u 为 37°32′。同样，89°26′ 减 u 等于 51°54′，当且仅当 u 为 37°32′。

**范围**　9500 行的 ONP 可从两边分别复算，另有印本可核。

~~~text
∀ (u : Int), (u = Recheck.DescartesStudy.dm 36 24 + 180 * 60 - 2 * Recheck.DescartesStudy.dm 89 26 ↔ u = Recheck.DescartesStudy.dm 37 32) ∧ (Recheck.DescartesStudy.dm 89 26 - u = Recheck.DescartesStudy.dm 51 54 ↔ u = Recheck.DescartesStudy.dm 37 32)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (u : Int), And (Iff (@Eq Int u (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Recheck.DescartesStudy.dm 36 24) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 180 60)) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 (Recheck.DescartesStudy.dm 89 26)))) (@Eq Int u (Recheck.DescartesStudy.dm 37 32))) (Iff (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Recheck.DescartesStudy.dm 89 26) u) (Recheck.DescartesStudy.dm 51 54)) (@Eq Int u (Recheck.DescartesStudy.dm 37 32)))
~~~

</details>

## S3

`Recheck.DescartesStudy.endpoints`　[Lean 声明与证明](../checks/Descartes.lean#L59)

表中每一行，ONP 至多为 2490′，SQR 表值和复算值都至少为 3114′。

**范围**　这里核两列的界，达到这些界的具体行由间距证明另取。

~~~text
∀ (x : Recheck.DescartesStudy.Ray), x ∈ Recheck.DescartesStudy.grid → x.onp ≤ 2490 ∧ 3114 ≤ x.sqr ∧ 3114 ≤ x.outer
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) x Recheck.DescartesStudy.grid → And (@LE.le Int Int.instLEInt x.onp 2490) (And (@LE.le Int Int.instLEInt 3114 x.sqr) (@LE.le Int Int.instLEInt 3114 x.outer))
~~~

</details>

## S4

`Recheck.DescartesStudy.gapCriterion`　[Lean 声明与证明](../checks/Descartes.lean#L67)

按 HF 逐行任选外弧表值或复算值。任取非负整数角分 r、g，所有内弧和外弧行对各向间隙内移 r 后仍至少相隔 g，当且仅当 2r＋g 不超过 624。

**范围**　同一外弧行在整次比较中沿用选定的读数。

~~~text
∀ (recompute : Nat → Bool) (r g : Nat), (∀ (x : Recheck.DescartesStudy.Ray), x ∈ Recheck.DescartesStudy.grid → ∀ (y : Recheck.DescartesStudy.Ray), y ∈ Recheck.DescartesStudy.grid → x.onp + ↑r + ↑g ≤ Recheck.DescartesStudy.outerAt recompute y - ↑r) ↔ 2 * r + g ≤ 624
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (recompute : Nat → Bool) (r g : Nat), Iff (∀ (x : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) x Recheck.DescartesStudy.grid → ∀ (y : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) y Recheck.DescartesStudy.grid → @LE.le Int Int.instLEInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) x.onp ↑r) ↑g) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Recheck.DescartesStudy.outerAt recompute y) ↑r)) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 r) g) 624)
~~~

</details>

## S5

`Recheck.DescartesStudy.sharpGap`　[Lean 声明与证明](../checks/Descartes.lean#L89)

按 HF 逐行任选外弧表值或复算值，两弧各向内移 17′ 后，每一行对至少相隔 590′，但不能说每一行对至少相隔 591′。

**范围**　这里的最小间隔只从十九行中取。

~~~text
∀ (recompute : Nat → Bool), (∀ (x : Recheck.DescartesStudy.Ray), x ∈ Recheck.DescartesStudy.grid → ∀ (y : Recheck.DescartesStudy.Ray), y ∈ Recheck.DescartesStudy.grid → x.onp + 17 + 590 ≤ Recheck.DescartesStudy.outerAt recompute y - 17) ∧ ¬∀ (x : Recheck.DescartesStudy.Ray), x ∈ Recheck.DescartesStudy.grid → ∀ (y : Recheck.DescartesStudy.Ray), y ∈ Recheck.DescartesStudy.grid → x.onp + 17 + 591 ≤ Recheck.DescartesStudy.outerAt recompute y - 17
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (recompute : Nat → Bool), And (∀ (x : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) x Recheck.DescartesStudy.grid → ∀ (y : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) y Recheck.DescartesStudy.grid → @LE.le Int Int.instLEInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) x.onp 17) 590) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Recheck.DescartesStudy.outerAt recompute y) 17)) (Not (∀ (x : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) x Recheck.DescartesStudy.grid → ∀ (y : Recheck.DescartesStudy.Ray), @Membership.mem Recheck.DescartesStudy.Ray (List Recheck.DescartesStudy.Ray) (@List.instMembership Recheck.DescartesStudy.Ray) y Recheck.DescartesStudy.grid → @LE.le Int Int.instLEInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) x.onp 17) 591) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Recheck.DescartesStudy.outerAt recompute y) 17)))
~~~

</details>

## S6

`Recheck.DescartesStudy.inscribedTriangle`　[Lean 声明与证明](../checks/Descartes.lean#L102)

设 p、q 是非负的相邻横距，和不超过 n，三个纵坐标 a、b、c 都在 0 与 n 之间，含端点。所有量取整数。则两倍有向面积 p(c−b)＋q(a−b) 介于 −n² 与 n² 之间，含两端。

**范围**　边长和三点在方形中的位置只取计算所需的范围。

~~~text
∀ (n p q a b c : Int), 0 ≤ p → 0 ≤ q → p + q ≤ n → 0 ≤ a ∧ a ≤ n → 0 ≤ b ∧ b ≤ n → 0 ≤ c ∧ c ≤ n → -(n * n) ≤ Recheck.DescartesStudy.twiceArea p q a b c ∧ Recheck.DescartesStudy.twiceArea p q a b c ≤ n * n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n p q a b c : Int), @LE.le Int Int.instLEInt 0 p → @LE.le Int Int.instLEInt 0 q → @LE.le Int Int.instLEInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) p q) n → And (@LE.le Int Int.instLEInt 0 a) (@LE.le Int Int.instLEInt a n) → And (@LE.le Int Int.instLEInt 0 b) (@LE.le Int Int.instLEInt b n) → And (@LE.le Int Int.instLEInt 0 c) (@LE.le Int Int.instLEInt c n) → And (@LE.le Int Int.instLEInt (@Neg.neg Int Int.instNegInt (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) n n)) (Recheck.DescartesStudy.twiceArea p q a b c)) (@LE.le Int Int.instLEInt (Recheck.DescartesStudy.twiceArea p q a b c) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) n n))
~~~

</details>

## S7

`Recheck.DescartesStudy.cornerTriangle`　[Lean 声明与证明](../checks/Descartes.lean#L118)

任取整数 n，两横距依次取 n 和 0，纵坐标依次取 0、0、n，则两倍有向面积为 n²。

**范围**　取 n 为正边长时，三点正好可放在方形的三个角。

~~~text
∀ (n : Int), Recheck.DescartesStudy.twiceArea n 0 0 0 n = n * n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Int), @Eq Int (Recheck.DescartesStudy.twiceArea n 0 0 0 n) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) n n)
~~~

</details>
