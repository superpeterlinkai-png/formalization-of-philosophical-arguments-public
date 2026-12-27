# 两列正整数的排列与序数运算　·　Decimals

[校记与原典位置](../Powers.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Decimals.lean)

## S1

`Recheck.Decimals.splitCode`　[Lean 声明与证明](../checks/Decimals.lean#L25) · [原条 2561](../entries/09-Russell.md#2561)

在正整数后添若干零，若原来末位非零，所得数能唯一确定原数和零的个数。

**范围**　两边还保留着零就一起去掉。只剩一边有零与末位条件矛盾。

~~~text
∀ {m n i j : Nat}, m % 10 ≠ 0 → n % 10 ≠ 0 → m * 10 ^ i = n * 10 ^ j → m = n ∧ i = j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m n i j : Nat}, @Ne Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) m 10) 0 → @Ne Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) n 10) 0 → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 i)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 j)) → And (@Eq Nat m n) (@Eq Nat i j)
~~~

</details>

## S2

`Recheck.Decimals.strip`　[Lean 声明与证明](../checks/Decimals.lean#L45) · [原条 2561](../entries/09-Russell.md#2561)

每个正整数都能分为一个末位非零的数和若干个尾零。

**范围**　零单独留下。它不能以这条规则还原成正小数。

~~~text
∀ {n : Nat}, 0 < n → ∃ (m : Nat), ∃ (z : Nat), m % 10 ≠ 0 ∧ m * 10 ^ z = n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {n : Nat}, @LT.lt Nat instLTNat 0 n → @Exists Nat fun (m : Nat) => @Exists Nat fun (z : Nat) => And (@Ne Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) m 10) 0) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 z)) n)
~~~

</details>

## S3

`Recheck.Decimals.rangeExists`　[Lean 声明与证明](../checks/Decimals.lean#L56) · [原条 2561](../entries/09-Russell.md#2561)

末位非零的自然数能放入某一十进位范围（低端含，高端不含）。

**范围**　这里证明存在性。界定有效数字的总位数要把 d 加一。

~~~text
∀ {m : Nat}, m % 10 ≠ 0 → ∃ (d : Nat), 10 ^ d ≤ m ∧ m < 10 ^ (d + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m : Nat}, @Ne Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) m 10) 0 → @Exists Nat fun (d : Nat) => And (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 d) m) (@LT.lt Nat instLTNat m (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d 1)))
~~~

</details>

## S4

`Recheck.Decimals.sameRange`　[Lean 声明与证明](../checks/Decimals.lean#L69) · [原条 2561](../entries/09-Russell.md#2561)

若有限小数 a 的有效部分 m 小于十的 k+1 次方，则记录的有效位数减一所得的 d 至多为 k。

**范围**　保留「距小数点几位」这个参数，不能只看删掉前导零以后的整数。

~~~text
∀ {k : Nat} (a : Recheck.Decimals.Decimal), a.m < 10 ^ (k + 1) → a.d ≤ k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {k : Nat} (a : Recheck.Decimals.Decimal), @LT.lt Nat instLTNat a.m (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1)) → @LE.le Nat instLENat a.d k
~~~

</details>

## S5

`Recheck.Decimals.equal`　[Lean 声明与证明](../checks/Decimals.lean#L75) · [原条 2561](../entries/09-Russell.md#2561)

有效部分与开头零的个数相同就给出同一小数记录。

**范围**　先用范围的唯一性消去位数这项冗余资料。

~~~text
∀ (a b : Recheck.Decimals.Decimal), a.m = b.m → a.z = b.z → a = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b : Recheck.Decimals.Decimal), @Eq Nat a.m b.m → @Eq Nat a.z b.z → @Eq Recheck.Decimals.Decimal a b
~~~

</details>

## S6

`Recheck.Decimals.assigned`　[Lean 声明与证明](../checks/Decimals.lean#L83) · [原条 2561](../entries/09-Russell.md#2561)

将开头的零移到末尾给出无重复的整数编号，且编号全为正数。

**范围**　末位非零排除了 .12 和 .120 被当成两项的可能。

~~~text
PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Decimals.code ∧ ∀ (a : Recheck.Decimals.Decimal), 0 < Recheck.Decimals.code a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Decimals.Decimal Nat Recheck.Decimals.code) (∀ (a : Recheck.Decimals.Decimal), @LT.lt Nat instLTNat 0 (Recheck.Decimals.code a))
~~~

</details>

## S7

`Recheck.Decimals.both`　[Lean 声明与证明](../checks/Decimals.lean#L95) · [原条 2561](../entries/09-Russell.md#2561)

删点并转移前导零后恰好把所有正整数都编号一次。

**范围**　正数 n 的尾零要全部移回开头，再把小数点写到最前面。

~~~text
PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Decimals.place ∧ PhilosophyLean.Russell.Book.Infinite.Onto Recheck.Decimals.place
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Decimals.Decimal Recheck.Decimals.Positive Recheck.Decimals.place) (@PhilosophyLean.Russell.Book.Infinite.Onto Recheck.Decimals.Decimal Recheck.Decimals.Positive Recheck.Decimals.place)
~~~

</details>

## S8

`Recheck.Decimals.restricted`　[Lean 声明与证明](../checks/Decimals.lean#L103) · [原条 2561](../entries/09-Russell.md#2561)

前导零个数为零的这类有限小数，和除以十余数非零的自然数之间存在双射。

**范围**　下界是 .1，上界不含 1。先做这一步才能看清原文后来增加了什么。

~~~text
PhilosophyLean.Russell.Book.Infinite.Same { a : Recheck.Decimals.Decimal // a.z = 0 } { n : Nat // n % 10 ≠ 0 }
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
PhilosophyLean.Russell.Book.Infinite.Same (@Subtype Recheck.Decimals.Decimal fun (a : Recheck.Decimals.Decimal) => @Eq Nat a.z 0) (@Subtype Nat fun (n : Nat) => @Ne Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) n 10) 0)
~~~

</details>

## S9

`Recheck.Decimals.below`　[Lean 声明与证明](../checks/Decimals.lean#L112) · [原条 2561](../entries/09-Russell.md#2561)

所有记录都代表严格小于一的数。

**范围**　用有效位数加前导零数得到分母的指数。

~~~text
∀ (x : Recheck.Decimals.Decimal), x.m < 10 ^ Recheck.Decimals.width x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Decimals.Decimal), @LT.lt Nat instLTNat x.m (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 (Recheck.Decimals.width x))
~~~

</details>

## S10

`Recheck.Decimals.writeAt`　[Lean 声明与证明](../checks/Decimals.lean#L116) · [原条 2561](../entries/09-Russell.md#2561)

末位非零且小于分母的正整数分子，可在指定小数位数写成记录。

**范围**　给定分母为十的幂。有效位数以外的位置都补在前面。

~~~text
∀ {m k : Nat}, m % 10 ≠ 0 → m < 10 ^ k → ∃ (x : Recheck.Decimals.Decimal), x.m = m ∧ Recheck.Decimals.width x = k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m k : Nat}, @Ne Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) m 10) 0 → @LT.lt Nat instLTNat m (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 k) → @Exists Recheck.Decimals.Decimal fun (x : Recheck.Decimals.Decimal) => And (@Eq Nat x.m m) (@Eq Nat (Recheck.Decimals.width x) k)
~~~

</details>

## S11

`Recheck.Decimals.ordered`　[Lean 声明与证明](../checks/Decimals.lean#L124) · [原条 2561](../entries/09-Russell.md#2561)

以大小比较这些小数，得到一个严格全序。

**范围**　两个值相等时，共同分母下分子的尾零个数相等，因而小数位数也相等。

~~~text
PhilosophyLean.Russell.Book.Serial Recheck.Decimals.sooner
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Russell.Book.Serial Recheck.Decimals.Decimal Recheck.Decimals.sooner
~~~

</details>

## S12

`Recheck.Decimals.between`　[Lean 声明与证明](../checks/Decimals.lean#L145) · [原条 2562](../entries/09-Russell.md#2562)

任取两个大小不同的记录，能在其间写出另一个记录。

**范围**　通分到十的幂，再细分一位，所得新分子特意不以零收尾。

~~~text
PhilosophyLean.Russell.Book.Infinite.Dense Recheck.Decimals.sooner
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Russell.Book.Infinite.Dense Recheck.Decimals.Decimal Recheck.Decimals.sooner
~~~

</details>

## S13

`Recheck.Decimals.original`　[Lean 声明与证明](../checks/Decimals.lean#L169) · [原条 2562](../entries/09-Russell.md#2562)

这些有限小数和正整数间存在双射。按数值先后排列小数，得到稠密的严格全序，且此序不是良序。

**范围**　不借另一条用所有正比来数的证明。取 .1 和 .2 已足以排除良序。

~~~text
PhilosophyLean.Russell.Book.Infinite.Same Recheck.Decimals.Decimal { n : Nat // 0 < n } ∧ PhilosophyLean.Russell.Book.Serial Recheck.Decimals.sooner ∧ PhilosophyLean.Russell.Book.Infinite.Dense Recheck.Decimals.sooner ∧ ¬PhilosophyLean.Russell.Book.WellOrdered Recheck.Decimals.sooner
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (PhilosophyLean.Russell.Book.Infinite.Same Recheck.Decimals.Decimal (@Subtype Nat fun (n : Nat) => @LT.lt Nat instLTNat 0 n)) (And (@PhilosophyLean.Russell.Book.Serial Recheck.Decimals.Decimal Recheck.Decimals.sooner) (And (@PhilosophyLean.Russell.Book.Infinite.Dense Recheck.Decimals.Decimal Recheck.Decimals.sooner) (Not (@PhilosophyLean.Russell.Book.WellOrdered Recheck.Decimals.Decimal Recheck.Decimals.sooner))))
~~~

</details>

## S14

`Recheck.Decimals.endpoint`　[Lean 声明与证明](../checks/Decimals.lean#L175) · [原条 2561](../entries/09-Russell.md#2561)

小数至少是十分之一恰好是没有前导零的情形。

**范围**　左端可以取到。删去小数点以后，原来的位值次序不随整数自身的大小决定。

~~~text
∀ (x : Recheck.Decimals.Decimal), 10 ^ Recheck.Decimals.width x ≤ x.m * 10 ↔ x.z = 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Decimals.Decimal), Iff (@LE.le Nat instLENat (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 10 (Recheck.Decimals.width x)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x.m 10)) (@Eq Nat x.z 0)
~~~

</details>

## S15

`Recheck.Decimals.exampleOrder`　[Lean 声明与证明](../checks/Decimals.lean#L191) · [原条 2561](../entries/09-Russell.md#2561)

.0012 配给 1200，.12 配给 12，.2 配给 2，小数按这个次序递增。

**范围**　若删点后照所得整数的普通大小来排，三项的顺序恰好倒转。

~~~text
let x := { m := 12, d := 1, z := 2, short := ⋯, long := ⋯, trimmed := ⋯ }; let y := { m := 12, d := 1, z := 0, short := ⋯, long := ⋯, trimmed := ⋯ }; let z := { m := 2, d := 0, z := 0, short := ⋯, long := ⋯, trimmed := ⋯ }; Recheck.Decimals.code x = 1200 ∧ Recheck.Decimals.code y = 12 ∧ Recheck.Decimals.code z = 2 ∧ Recheck.Decimals.sooner x y ∧ Recheck.Decimals.sooner y z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let x := Recheck.Decimals.Decimal.mk 12 1 2 ⋯ ⋯ ⋯; let y := Recheck.Decimals.Decimal.mk 12 1 0 ⋯ ⋯ ⋯; let z := Recheck.Decimals.Decimal.mk 2 0 0 ⋯ ⋯ ⋯; And (@Eq Nat (Recheck.Decimals.code x) 1200) (And (@Eq Nat (Recheck.Decimals.code y) 12) (And (@Eq Nat (Recheck.Decimals.code z) 2) (And (Recheck.Decimals.sooner x y) (Recheck.Decimals.sooner y z))))
~~~

</details>

⋯ 为 Lean 略写的证明项，展开见源文件。

## S16

`Recheck.Decimals.infinitelyBetween`　[Lean 声明与证明](../checks/Decimals.lean#L200) · [原条 2562](../entries/09-Russell.md#2562)

在任意两个不同的小数之间可写出一条严格上升的无穷进列。

**范围**　一次插入不能直接当作无穷多项。逐次保留右端，以上回插入点作新的左端。

~~~text
∀ (a b : Recheck.Decimals.Decimal), Recheck.Decimals.sooner a b → ∃ (f : Nat → Recheck.Decimals.Decimal), PhilosophyLean.Russell.Book.Infinite.Inj f ∧ (∀ (n : Nat), Recheck.Decimals.sooner a (f n) ∧ Recheck.Decimals.sooner (f n) b) ∧ ∀ (i j : Nat), i < j → Recheck.Decimals.sooner (f i) (f j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b : Recheck.Decimals.Decimal), Recheck.Decimals.sooner a b → @Exists (Nat → Recheck.Decimals.Decimal) fun (f : Nat → Recheck.Decimals.Decimal) => And (@PhilosophyLean.Russell.Book.Infinite.Inj Nat Recheck.Decimals.Decimal f) (And (∀ (n : Nat), And (Recheck.Decimals.sooner a (f n)) (Recheck.Decimals.sooner (f n) b)) (∀ (i j : Nat), @LT.lt Nat instLTNat i j → Recheck.Decimals.sooner (f i) (f j)))
~~~

</details>

## S17

`Recheck.Decimals.onNumbers`　[Lean 声明与证明](../checks/Decimals.lean#L239) · [原条 2562](../entries/09-Russell.md#2562)

所有正整数按其原来的正小数比较，成稠密的严格全序，且没有良序。

**范围**　关系直接定义在整数上。用无尾零的小数回填，所引入的先后关系因唯一性而确定。

~~~text
PhilosophyLean.Russell.Book.Serial Recheck.Decimals.precedes ∧ PhilosophyLean.Russell.Book.Infinite.Dense Recheck.Decimals.precedes ∧ ¬PhilosophyLean.Russell.Book.WellOrdered Recheck.Decimals.precedes
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Serial Recheck.Decimals.Positive Recheck.Decimals.precedes) (And (@PhilosophyLean.Russell.Book.Infinite.Dense Recheck.Decimals.Positive Recheck.Decimals.precedes) (Not (@PhilosophyLean.Russell.Book.WellOrdered Recheck.Decimals.Positive Recheck.Decimals.precedes)))
~~~

</details>
