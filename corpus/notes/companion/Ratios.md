# 直线上缺一点，数里缺一个根　·　Ratios

[校记与原典位置](../Cuts.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Ratios.lean)

## S1

`Recheck.Ratios.fixedOnce`　[Lean 声明与证明](../checks/Ratios.lean#L13) · [原条 2458](../entries/09-Russell.md#2458)

一类同它的某个真部等势，当且仅当加一关系把它的数送回自身。

**范围**　只对确有代表的数作断言，逐项使用去掉一项的定义。

~~~text
∀ {A : Type u_1} (F : A → Prop), PhilosophyLean.Russell.Book.Infinite.Reflects F ↔ PhilosophyLean.Russell.Book.Expansion.forward 1 (PhilosophyLean.Frege.numberExtension F) (PhilosophyLean.Frege.numberExtension F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (F : A → Prop), Iff (@PhilosophyLean.Russell.Book.Infinite.Reflects A F) (@PhilosophyLean.Russell.Book.Expansion.forward A 1 (@PhilosophyLean.Frege.numberExtension A F) (@PhilosophyLean.Frege.numberExtension A F))
~~~

</details>

## S2

`Recheck.Ratios.fixedAll`　[Lean 声明与证明](../checks/Ratios.lean#L27) · [原条 2458](../entries/09-Russell.md#2458)

同真部等势恰好让每个有限的正向步数都能走完且终值就是起值。

**范围**　把「有该终值」和「没有别的终值」一起写出。底域不必预先给出无穷余项。

~~~text
∀ {A : Type u_1} (F : A → Prop), PhilosophyLean.Russell.Book.Infinite.Reflects F ↔ ∀ (k : Nat) (y : PhilosophyLean.Russell.Book.Bundle A), PhilosophyLean.Russell.Book.Expansion.forward k y (PhilosophyLean.Frege.numberExtension F) ↔ y = PhilosophyLean.Frege.numberExtension F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (F : A → Prop), Iff (@PhilosophyLean.Russell.Book.Infinite.Reflects A F) (∀ (k : Nat) (y : PhilosophyLean.Russell.Book.Bundle A), Iff (@PhilosophyLean.Russell.Book.Expansion.forward A k y (@PhilosophyLean.Frege.numberExtension A F)) (@Eq (PhilosophyLean.Russell.Book.Bundle A) y (@PhilosophyLean.Frege.numberExtension A F)))
~~~

</details>

## S3

`Recheck.Ratios.common`　[Lean 声明与证明](../checks/Ratios.lean#L52) · [原条 2465](../entries/09-Russell.md#2465)

两数的最大公因数是一，恰好表示共同因子只能是一。

**范围**　把 \*302·01 的互素条件转成交给自然数库计算的形式。零未被预先删去。

~~~text
∀ {m n : Nat}, m.gcd n = 1 ↔ ∀ (t : Nat), t ∣ m → t ∣ n → t = 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m n : Nat}, Iff (@Eq Nat (m.gcd n) 1) (∀ (t : Nat), @Dvd.dvd Nat Nat.instDvd t m → @Dvd.dvd Nat Nat.instDvd t n → @Eq Nat t 1)
~~~

</details>

## S4

`Recheck.Ratios.factor`　[Lean 声明与证明](../checks/Ratios.lean#L57) · [原条 2465](../entries/09-Russell.md#2465)

从互素对和正因子还原原数，因子必为原数的最大公因数。

**范围**　用到非零因子，因此零零没有最简项。

~~~text
∀ {m n p q : Nat}, Recheck.Ratios.Reduced p q m n → 0 < m.gcd n ∧ m = m.gcd n * p ∧ n = m.gcd n * q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m n p q : Nat}, Recheck.Ratios.Reduced p q m n → And (@LT.lt Nat instLTNat 0 (m.gcd n)) (And (@Eq Nat m (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (m.gcd n) p)) (@Eq Nat n (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (m.gcd n) q)))
~~~

</details>

## S5

`Recheck.Ratios.reducible`　[Lean 声明与证明](../checks/Ratios.lean#L64) · [原条 2465](../entries/09-Russell.md#2465)

存在最简项，当且仅当原来至少有一个数为正。

**范围**　只一项为零可以约成零比一或一比零。

~~~text
∀ {m n : Nat}, (∃ (p : Nat), ∃ (q : Nat), Recheck.Ratios.Reduced p q m n) ↔ PhilosophyLean.Russell.Book.Expansion.Valid m n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m n : Nat}, Iff (@Exists Nat fun (p : Nat) => @Exists Nat fun (q : Nat) => Recheck.Ratios.Reduced p q m n) (PhilosophyLean.Russell.Book.Expansion.Valid m n)
~~~

</details>

## S6

`Recheck.Ratios.only`　[Lean 声明与证明](../checks/Ratios.lean#L79) · [原条 2465](../entries/09-Russell.md#2465)

同一原数对的任意两个最简项逐项相同。

**范围**　取公共因子再消去它，不用给「约分」指定算法。

~~~text
∀ {a b m n p q : Nat}, Recheck.Ratios.Reduced p q m n → Recheck.Ratios.Reduced a b m n → p = a ∧ q = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a b m n p q : Nat}, Recheck.Ratios.Reduced p q m n → Recheck.Ratios.Reduced a b m n → And (@Eq Nat p a) (@Eq Nat q b)
~~~

</details>

## S7

`Recheck.Ratios.empty`　[Lean 声明与证明](../checks/Ratios.lean#L85) · [原条 2463](../entries/09-Russell.md#2463)

按卷三的约分条款，零比零不联系任何两个关系。

**范围**　这与把第七章的整数等式用于零零所得的全关系分别成立。

~~~text
∀ {A : Type u_1} (R S : A → A → Prop), ¬Recheck.Ratios.measures 0 0 R S
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (R S : A → A → Prop), Not (@Recheck.Ratios.measures A 0 0 R S)
~~~

</details>

## S8

`Recheck.Ratios.bySteps`　[Lean 声明与证明](../checks/Ratios.lean#L90) · [原条 2465](../entries/09-Russell.md#2465)

已给一个最简项后，只需检验两种幂是否有一个共同的有序对。

**范围**　保留某一对即可的存在量词。分母数左边关系的步数。

~~~text
∀ {A : Type u_1} {m n p q : Nat}, Recheck.Ratios.Reduced p q m n → ∀ (R S : A → A → Prop), Recheck.Ratios.measures m n R S ↔ ∃ (x : A), ∃ (y : A), Recheck.Ratios.power R q x y ∧ Recheck.Ratios.power S p x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {m n p q : Nat}, Recheck.Ratios.Reduced p q m n → ∀ (R S : A → A → Prop), Iff (@Recheck.Ratios.measures A m n R S) (@Exists A fun (x : A) => @Exists A fun (y : A) => And (@Recheck.Ratios.power A R q x y) (@Recheck.Ratios.power A S p x y))
~~~

</details>

## S9

`Recheck.Ratios.repeatMove`　[Lean 声明与证明](../checks/Ratios.lean#L101) · [原条 2465](../entries/09-Russell.md#2465)

每步加 t，在任一起点走 i 步就多出 i 乘 t。

**范围**　以自然数作单向轨道，包括步长为零。所有点都在关系的场中。

~~~text
∀ (t i x y : Nat), Recheck.Ratios.power (Recheck.Ratios.move t) i x y ↔ y = x + i * t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (t i x y : Nat), Iff (@Recheck.Ratios.power Nat (Recheck.Ratios.move t) i x y) (@Eq Nat y (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) i t)))
~~~

</details>

## S10

`Recheck.Ratios.measured`　[Lean 声明与证明](../checks/Ratios.lean#L114) · [原条 2465](../entries/09-Russell.md#2465)

固定两种步长时，卷三的测量关系恰好等于先剔除零零再用《导论》的整数等式。

**范围**　本例只看自然数上反复加定数。无需假定所有关系都可以这样度量。

~~~text
∀ (m n a b : Nat), Recheck.Ratios.measures m n (Recheck.Ratios.move a) (Recheck.Ratios.move b) ↔ PhilosophyLean.Russell.Book.Expansion.Valid m n ∧ PhilosophyLean.Russell.Book.ratio m n a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (m n a b : Nat), Iff (@Recheck.Ratios.measures Nat m n (Recheck.Ratios.move a) (Recheck.Ratios.move b)) (And (PhilosophyLean.Russell.Book.Expansion.Valid m n) (PhilosophyLean.Russell.Book.ratio m n a b))
~~~

</details>

## S11

`Recheck.Ratios.scale`　[Lean 声明与证明](../checks/Ratios.lean#L132) · [原条 2465](../entries/09-Russell.md#2465)

把原来两数同乘一个正数，原有最简项仍是最简项。

**范围**　只用正数，不能借乘零把任意两对变成同一对。

~~~text
∀ {m n p q : Nat}, Recheck.Ratios.Reduced p q m n → ∀ {k : Nat}, 0 < k → Recheck.Ratios.Reduced p q (k * m) (k * n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m n p q : Nat}, Recheck.Ratios.Reduced p q m n → ∀ {k : Nat}, @LT.lt Nat instLTNat 0 k → Recheck.Ratios.Reduced p q (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k n)
~~~

</details>

## S12

`Recheck.Ratios.transfer`　[Lean 声明与证明](../checks/Ratios.lean#L138) · [原条 2465](../entries/09-Russell.md#2465)

有效的两对若交叉积相同，一对的最简项也可用于另一对。

**范围**　先放大成完全相同的数对再用唯一性。单零的情形也包括在内。

~~~text
∀ {a b c d p q : Nat}, Recheck.Ratios.Reduced p q a b → PhilosophyLean.Russell.Book.Expansion.Valid c d → a * d = c * b → Recheck.Ratios.Reduced p q c d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a b c d p q : Nat}, Recheck.Ratios.Reduced p q a b → PhilosophyLean.Russell.Book.Expansion.Valid c d → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c b) → Recheck.Ratios.Reduced p q c d
~~~

</details>

## S13

`Recheck.Ratios.measuredSame`　[Lean 声明与证明](../checks/Ratios.lean#L169) · [原条 2465](../entries/09-Russell.md#2465)

设自然数对 (a,b)、(c,d) 各至少有一个正项。以自然数为关系的载体，两对数所定的测量比谓词相等，当且仅当 ad=cb。

**范围**　Lean 原声明的 measures (A := Nat) 固定了关系的载体。必要方向使用自然数平移作试验，充分方向另有适用于任意载体的证明。

~~~text
∀ {a b c d : Nat}, PhilosophyLean.Russell.Book.Expansion.Valid a b → PhilosophyLean.Russell.Book.Expansion.Valid c d → (Recheck.Ratios.measures a b = Recheck.Ratios.measures c d ↔ a * d = c * b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a b c d : Nat}, PhilosophyLean.Russell.Book.Expansion.Valid a b → PhilosophyLean.Russell.Book.Expansion.Valid c d → Iff (@Eq ((Nat → Nat → Prop) → (Nat → Nat → Prop) → Prop) (@Recheck.Ratios.measures Nat a b) (@Recheck.Ratios.measures Nat c d)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c b))
~~~

</details>

## S14

`Recheck.Ratios.completeTest`　[Lean 声明与证明](../checks/Ratios.lean#L185) · [原条 2465](../entries/09-Russell.md#2465)

《导论》的等式对任意两对原数给同一关系，当且仅当交叉积相等且两对在是否同为零上相合。

**范围**　一对双零时只验交叉积会把所有关系误合在一起。

~~~text
∀ (a b c d : Nat), PhilosophyLean.Russell.Book.ratio a b = PhilosophyLean.Russell.Book.ratio c d ↔ a * d = c * b ∧ (PhilosophyLean.Russell.Book.Expansion.Valid a b ↔ PhilosophyLean.Russell.Book.Expansion.Valid c d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b c d : Nat), Iff (@Eq (Nat → Nat → Prop) (PhilosophyLean.Russell.Book.ratio a b) (PhilosophyLean.Russell.Book.ratio c d)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c b)) (Iff (PhilosophyLean.Russell.Book.Expansion.Valid a b) (PhilosophyLean.Russell.Book.Expansion.Valid c d)))
~~~

</details>

## S15

`Recheck.Ratios.sumValid`　[Lean 声明与证明](../checks/Ratios.lean#L203) · [原条 2471](../entries/09-Russell.md#2471)

两个有效比通分求和，所得数对有效恰当至少一个分母为正。

**范围**　这给出双无穷这一算式失败的全部条件。只谈原来的公式。

~~~text
∀ {a b c d : Nat}, PhilosophyLean.Russell.Book.Expansion.Valid a b → PhilosophyLean.Russell.Book.Expansion.Valid c d → (PhilosophyLean.Russell.Book.Expansion.Valid (a * d + c * b) (b * d) ↔ 0 < b ∨ 0 < d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a b c d : Nat}, PhilosophyLean.Russell.Book.Expansion.Valid a b → PhilosophyLean.Russell.Book.Expansion.Valid c d → Iff (PhilosophyLean.Russell.Book.Expansion.Valid (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c b)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b d)) (Or (@LT.lt Nat instLTNat 0 b) (@LT.lt Nat instLTNat 0 d))
~~~

</details>

## S16

`Recheck.Ratios.addingTop`　[Lean 声明与证明](../checks/Ratios.lean#L215) · [原条 2471](../entries/09-Russell.md#2471)

给分母正的任何比加上一个无穷比，照通分式所得关系总是同一个无穷比。

**范围**　连零和一的和也无法区分，故以无穷比作增量不保单射。

~~~text
∀ {a b c : Nat}, 0 < b → 0 < c → PhilosophyLean.Russell.Book.ratio (a * 0 + c * b) (b * 0) = PhilosophyLean.Russell.Book.ratio 1 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a b c : Nat}, @LT.lt Nat instLTNat 0 b → @LT.lt Nat instLTNat 0 c → @Eq (Nat → Nat → Prop) (PhilosophyLean.Russell.Book.ratio (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a 0) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c b)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b 0)) (PhilosophyLean.Russell.Book.ratio 1 0)
~~~

</details>

## S17

`Recheck.Ratios.Crossings.along`　[Lean 声明与证明](../checks/Ratios.lean#L227) · [原条 2465](../entries/09-Russell.md#2465)

沿无重复序列的相邻关系走 k 步，首尾恰在下标相差 k 的两处。

**范围**　零步也只联系场中各项和它自身。取 0 作第 1 项的下标。

~~~text
∀ {A : Type u_1} (f : Nat → A), (∀ {i j : Nat}, f i = f j → i = j) → ∀ (k : Nat) (x y : A), Recheck.Ratios.power (Recheck.Ratios.Crossings.next f) k x y ↔ ∃ (i : Nat), f i = x ∧ f (i + k) = y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (f : Nat → A), (∀ {i j : Nat}, @Eq A (f i) (f j) → @Eq Nat i j) → ∀ (k : Nat) (x y : A), Iff (@Recheck.Ratios.power A (@Recheck.Ratios.Crossings.next A f) k x y) (@Exists Nat fun (i : Nat) => And (@Eq A (f i) x) (@Eq A (f (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i k)) y))
~~~

</details>

## S18

`Recheck.Ratios.Crossings.injQ`　[Lean 声明与证明](../checks/Ratios.lean#L256) · [原条 2465](../entries/09-Russell.md#2465)

第二条序列的不同位置都有不同的项。

**范围**　把非公共项标成 1，公共项标成 0。

~~~text
∀ {i j : Nat}, Recheck.Ratios.Crossings.Q i = Recheck.Ratios.Crossings.Q j → i = j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {i j : Nat}, @Eq (Prod Nat Nat) (Recheck.Ratios.Crossings.Q i) (Recheck.Ratios.Crossings.Q j) → @Eq Nat i j
~~~

</details>

## S19

`Recheck.Ratios.Crossings.shared`　[Lean 声明与证明](../checks/Ratios.lean#L262) · [原条 2465](../entries/09-Russell.md#2465)

依卷三第 261 页，两序列恰在各自第 (1,1)、(5,6)、(11,9)、(13,25) 项会合。

**范围**　式子里的两个下标都从 0 数起，故每一坐标比印数少一。

~~~text
∀ (i j : Nat), Recheck.Ratios.Crossings.P i = Recheck.Ratios.Crossings.Q j ↔ i = 0 ∧ j = 0 ∨ i = 4 ∧ j = 5 ∨ i = 10 ∧ j = 8 ∨ i = 12 ∧ j = 24
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i j : Nat), Iff (@Eq (Prod Nat Nat) (Recheck.Ratios.Crossings.P i) (Recheck.Ratios.Crossings.Q j)) (Or (And (@Eq Nat i 0) (@Eq Nat j 0)) (Or (And (@Eq Nat i 4) (@Eq Nat j 5)) (Or (And (@Eq Nat i 10) (@Eq Nat j 8)) (And (@Eq Nat i 12) (@Eq Nat j 24)))))
~~~

</details>

## S20

`Recheck.Ratios.Crossings.gaps`　[Lean 声明与证明](../checks/Ratios.lean#L272) · [原条 2465](../entries/09-Russell.md#2465)

从同一项出发又落在同一项，两列的步数 (p,q) 恰有以下可能，(0,0)、(5,4)、(8,10)、(24,12)、(3,6)、(19,8)、(16,2)。

**范围**　各组先写第二条序列的步数。尚未要求互素。

~~~text
∀ (p q : Nat), Recheck.Ratios.Crossings.Gap p q ↔ p = 0 ∧ q = 0 ∨ p = 5 ∧ q = 4 ∨ p = 8 ∧ q = 10 ∨ p = 24 ∧ q = 12 ∨ p = 3 ∧ q = 6 ∨ p = 19 ∧ q = 8 ∨ p = 16 ∧ q = 2
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Nat), Iff (Recheck.Ratios.Crossings.Gap p q) (Or (And (@Eq Nat p 0) (@Eq Nat q 0)) (Or (And (@Eq Nat p 5) (@Eq Nat q 4)) (Or (And (@Eq Nat p 8) (@Eq Nat q 10)) (Or (And (@Eq Nat p 24) (@Eq Nat q 12)) (Or (And (@Eq Nat p 3) (@Eq Nat q 6)) (Or (And (@Eq Nat p 19) (@Eq Nat q 8)) (And (@Eq Nat p 16) (@Eq Nat q 2))))))))
~~~

</details>

## S21

`Recheck.Ratios.Crossings.primeGaps`　[Lean 声明与证明](../checks/Ratios.lean#L303) · [原条 2465](../entries/09-Russell.md#2465)

逐一检验交点，互素步数只有五比四与十九比八两组。

**范围**　后一组从第一条序列的第 5 项走到第 13 项，第二条从第 6 项走到第 25 项。

~~~text
∀ (p q : Nat), p.gcd q = 1 ∧ Recheck.Ratios.Crossings.Gap p q ↔ p = 5 ∧ q = 4 ∨ p = 19 ∧ q = 8
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Nat), Iff (And (@Eq Nat (p.gcd q) 1) (Recheck.Ratios.Crossings.Gap p q)) (Or (And (@Eq Nat p 5) (@Eq Nat q 4)) (And (@Eq Nat p 19) (@Eq Nat q 8)))
~~~

</details>

## S22

`Recheck.Ratios.Crossings.printed`　[Lean 声明与证明](../checks/Ratios.lean#L312) · [原条 2465](../entries/09-Russell.md#2465)

这个交点模型确能同时给出五比四与十九比八。八步对十步和二十四步对十二步虽能会合，按 \*303·01 约分检验都失败。

**范围**　重查卷三第 261–262 页的例子。保留「有多个比」这一论点。

~~~text
let R := Recheck.Ratios.Crossings.next Recheck.Ratios.Crossings.P; let S := Recheck.Ratios.Crossings.next Recheck.Ratios.Crossings.Q; Recheck.Ratios.measures 5 4 R S ∧ Recheck.Ratios.measures 19 8 R S ∧ (Recheck.Ratios.Crossings.Gap 8 10 ∧ ¬Recheck.Ratios.measures 8 10 R S) ∧ Recheck.Ratios.Crossings.Gap 24 12 ∧ ¬Recheck.Ratios.measures 24 12 R S
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let R := @Recheck.Ratios.Crossings.next (Prod Nat Nat) Recheck.Ratios.Crossings.P; let S := @Recheck.Ratios.Crossings.next (Prod Nat Nat) Recheck.Ratios.Crossings.Q; And (@Recheck.Ratios.measures (Prod Nat Nat) 5 4 R S) (And (@Recheck.Ratios.measures (Prod Nat Nat) 19 8 R S) (And (And (Recheck.Ratios.Crossings.Gap 8 10) (Not (@Recheck.Ratios.measures (Prod Nat Nat) 8 10 R S))) (And (Recheck.Ratios.Crossings.Gap 24 12) (Not (@Recheck.Ratios.measures (Prod Nat Nat) 24 12 R S)))))
~~~

</details>

## S23

`Recheck.Ratios.Marked.present`　[Lean 声明与证明](../checks/Ratios.lean#L359) · [原条 2488](../entries/09-Russell.md#2488)

空段的标记只有一项，即零比。每段至少有一个可写出的标记项。

**范围**　一元类在空段的位置上使用。正数保留原先的正比，没有添零。

~~~text
∀ (X : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), (∀ (z : Option PhilosophyLean.Russell.Book.Expansion.Point), Recheck.Ratios.Marked.mark PhilosophyLean.Russell.Book.Expansion.emptyCut z ↔ z = none) ∧ ∃ (a : Option PhilosophyLean.Russell.Book.Expansion.Pos), Recheck.Ratios.Marked.mark X (Recheck.Ratios.Marked.value a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), And (∀ (z : Option PhilosophyLean.Russell.Book.Expansion.Point), Iff (Recheck.Ratios.Marked.mark PhilosophyLean.Russell.Book.Expansion.emptyCut z) (@Eq (Option PhilosophyLean.Russell.Book.Expansion.Point) z (@none PhilosophyLean.Russell.Book.Expansion.Point))) (@Exists (Option PhilosophyLean.Russell.Book.Expansion.Pos) fun (a : Option PhilosophyLean.Russell.Book.Expansion.Pos) => Recheck.Ratios.Marked.mark X (Recheck.Ratios.Marked.value a))
~~~

</details>

## S24

`Recheck.Ratios.Marked.faithful`　[Lean 声明与证明](../checks/Ratios.lean#L372) · [原条 2488](../entries/09-Russell.md#2488)

标记后的集合相同恰当两个下段相同。

**范围**　从正比部分即可读回原段，明写的零仅用来参加算术。

~~~text
∀ (X Y : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), Recheck.Ratios.Marked.mark X = Recheck.Ratios.Marked.mark Y ↔ X = Y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X Y : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), Iff (@Eq (Option PhilosophyLean.Russell.Book.Expansion.Point → Prop) (Recheck.Ratios.Marked.mark X) (Recheck.Ratios.Marked.mark Y)) (@Eq (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) X Y)
~~~

</details>

## S25

`Recheck.Ratios.Marked.signs`　[Lean 声明与证明](../checks/Ratios.lean#L379) · [原条 2488](../entries/09-Russell.md#2488)

和段有正比恰当至少一个原段有正比。积段有正比恰当两个原段都有正比。

**范围**　这里取扩充到零的两种非负数运算。

~~~text
∀ (X Y : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), (Recheck.Ratios.Marked.Live (PhilosophyLean.Frege.Book.Signed.sumCut X Y) ↔ Recheck.Ratios.Marked.Live X ∨ Recheck.Ratios.Marked.Live Y) ∧ (Recheck.Ratios.Marked.Live (PhilosophyLean.Frege.Book.Signed.prodCut X Y) ↔ Recheck.Ratios.Marked.Live X ∧ Recheck.Ratios.Marked.Live Y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X Y : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), And (Iff (Recheck.Ratios.Marked.Live (PhilosophyLean.Frege.Book.Signed.sumCut X Y)) (Or (Recheck.Ratios.Marked.Live X) (Recheck.Ratios.Marked.Live Y))) (Iff (Recheck.Ratios.Marked.Live (PhilosophyLean.Frege.Book.Signed.prodCut X Y)) (And (Recheck.Ratios.Marked.Live X) (Recheck.Ratios.Marked.Live Y)))
~~~

</details>

## S26

`Recheck.Ratios.Marked.addition`　[Lean 声明与证明](../checks/Ratios.lean#L398) · [原条 2488](../entries/09-Russell.md#2488)

用一元类作零，所有标记逐对相加，所得集合恰为另一种表示的和段加上应有的标记。

**范围**　原段非空时只取各自的正比。某项为零时靠零比给出另一项，包括零加零。

~~~text
∀ (X Y : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), Recheck.Ratios.Marked.paired Recheck.Ratios.Marked.add X Y = Recheck.Ratios.Marked.mark (PhilosophyLean.Frege.Book.Signed.sumCut X Y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X Y : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), @Eq (Option PhilosophyLean.Russell.Book.Expansion.Point → Prop) (Recheck.Ratios.Marked.paired Recheck.Ratios.Marked.add X Y) (Recheck.Ratios.Marked.mark (PhilosophyLean.Frege.Book.Signed.sumCut X Y))
~~~

</details>

## S27

`Recheck.Ratios.Marked.multiplication`　[Lean 声明与证明](../checks/Ratios.lean#L432) · [原条 2488](../entries/09-Russell.md#2488)

用一元类作零，逐对相乘也给出另一种表示的积段加上应有的标记。

**范围**　有零因子便只有零比，不能把这句话误读为没有项。

~~~text
∀ (X Y : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), Recheck.Ratios.Marked.paired Recheck.Ratios.Marked.mul X Y = Recheck.Ratios.Marked.mark (PhilosophyLean.Frege.Book.Signed.prodCut X Y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X Y : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), @Eq (Option PhilosophyLean.Russell.Book.Expansion.Point → Prop) (Recheck.Ratios.Marked.paired Recheck.Ratios.Marked.mul X Y) (Recheck.Ratios.Marked.mark (PhilosophyLean.Frege.Book.Signed.prodCut X Y))
~~~

</details>

## S28

`Recheck.Ratios.alsoPositive`　[Lean 声明与证明](../checks/Ratios.lean#L457) · [原条 2521](../entries/09-Russell.md#2521)

正整数对若约成互素的一对，约后两数仍为正，且所得比不变。

**范围**　复用卷三 \*302 的约分标准，作为解释第 84 页排法的旁证。

~~~text
∀ {p q : Nat} (x : PhilosophyLean.Russell.Book.Expansion.Pos), Recheck.Ratios.Reduced p q x.m x.n → ∃ (y : PhilosophyLean.Russell.Book.Expansion.Pos), y.m = p ∧ y.n = q ∧ PhilosophyLean.Russell.Book.Expansion.atRatio x = PhilosophyLean.Russell.Book.Expansion.atRatio y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p q : Nat} (x : PhilosophyLean.Russell.Book.Expansion.Pos), Recheck.Ratios.Reduced p q x.m x.n → @Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (y : PhilosophyLean.Russell.Book.Expansion.Pos) => And (@Eq Nat y.m p) (And (@Eq Nat y.n q) (@Eq PhilosophyLean.Russell.Book.Expansion.Point (PhilosophyLean.Russell.Book.Expansion.atRatio x) (PhilosophyLean.Russell.Book.Expansion.atRatio y)))
~~~

</details>

## S29

`Recheck.Ratios.reducedCode`　[Lean 声明与证明](../checks/Ratios.lean#L473) · [原条 2521](../entries/09-Russell.md#2521)

每个正比的第一次出现恰为分子分母互素的写法。

**范围**　用较小的分子分母和优先，其次分子小者优先。不再需要另外假定每个比只写一次。

~~~text
∀ (x : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Russell.Book.Infinite.rank (PhilosophyLean.Russell.Book.Expansion.atRatio x) = PhilosophyLean.Russell.Book.Infinite.pairCode x.m x.n ↔ x.m.gcd x.n = 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Russell.Book.Expansion.Pos), Iff (@Eq Nat (PhilosophyLean.Russell.Book.Infinite.rank (PhilosophyLean.Russell.Book.Expansion.atRatio x)) (PhilosophyLean.Russell.Book.Infinite.pairCode x.m x.n)) (@Eq Nat (x.m.gcd x.n) 1)
~~~

</details>

## S30

`Recheck.Ratios.duplicateOne`　[Lean 声明与证明](../checks/Ratios.lean#L502) · [原条 2521](../entries/09-Russell.md#2521)

一比一与二比二的首见码都是五，二比二自己的码却是十八。

**范围**　这是带空档的序码，五也不是罗素数列中的第五个位置。

~~~text
let x := { m := 1, n := 1, pm := ⋯, pn := ⋯ }; let y := { m := 2, n := 2, pm := ⋯, pn := ⋯ }; PhilosophyLean.Russell.Book.Infinite.rank (PhilosophyLean.Russell.Book.Expansion.atRatio x) = 5 ∧ PhilosophyLean.Russell.Book.Infinite.rank (PhilosophyLean.Russell.Book.Expansion.atRatio y) = 5 ∧ PhilosophyLean.Russell.Book.Infinite.pairCode 2 2 = 18
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let x := PhilosophyLean.Russell.Book.Expansion.Pos.mk 1 1 ⋯ ⋯; let y := PhilosophyLean.Russell.Book.Expansion.Pos.mk 2 2 ⋯ ⋯; And (@Eq Nat (PhilosophyLean.Russell.Book.Infinite.rank (PhilosophyLean.Russell.Book.Expansion.atRatio x)) 5) (And (@Eq Nat (PhilosophyLean.Russell.Book.Infinite.rank (PhilosophyLean.Russell.Book.Expansion.atRatio y)) 5) (@Eq Nat (PhilosophyLean.Russell.Book.Infinite.pairCode 2 2) 18))
~~~

</details>

⋯ 为 Lean 略写的证明项，展开见源文件。
