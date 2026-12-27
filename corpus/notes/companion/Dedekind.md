# 直线上缺一点，数里缺一个根　·　Dedekind

[校记与原典位置](../Cuts.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Dedekind.lean)

## S1

`Recheck.Dedekind.Roots.bracketNat`　[Lean 声明与证明](../checks/Dedekind.lean#L17) · [原条 2473](../entries/09-Russell.md#2473)

每个自然数 D 都落在相邻两平方之间，可与左边相等。

**范围**　用归纳找到戴德金第 13 页的整数 λ，未先定义实数的平方根。

~~~text
∀ (D : Nat), ∃ (k : Nat), k * k ≤ D ∧ D < (k + 1) * (k + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat), @Exists Nat fun (k : Nat) => And (@LE.le Nat instLENat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k k) D) (@LT.lt Nat instLTNat D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1)))
~~~

</details>

## S2

`Recheck.Dedekind.Roots.shorter`　[Lean 声明与证明](../checks/Dedekind.lean#L31) · [原条 2473](../entries/09-Russell.md#2473)

若自然数 D 严格介于 l² 和 (l+1)² 之间，且自然数 t、u 满足 u\>0、t²=Du²，令 v=t−lu、s=Du−lt，则 0\<v\<u、s\>0、tv=us 且 s²=Dv²。

**范围**　沿用原式 t′ = Du − λt 与 u′ = t − λu。用无减法的交叉积核对数值不变。

~~~text
∀ {D l t u : Nat}, l * l < D → D < (l + 1) * (l + 1) → 0 < u → t * t = D * (u * u) → let v := t - l * u; let s := D * u - l * t; 0 < v ∧ v < u ∧ 0 < s ∧ t * v = u * s ∧ s * s = D * (v * v)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D l t u : Nat}, @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l l) D → @LT.lt Nat instLTNat D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) l 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) l 1)) → @LT.lt Nat instLTNat 0 u → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) t t) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) u u)) → let v := @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) t (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l u); let s := @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D u) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l t); And (@LT.lt Nat instLTNat 0 v) (And (@LT.lt Nat instLTNat v u) (And (@LT.lt Nat instLTNat 0 s) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) t v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) u s)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) s s) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v))))))
~~~

</details>

## S3

`Recheck.Dedekind.Roots.rationalIntegral`　[Lean 声明与证明](../checks/Dedekind.lean#L68) · [原条 2473](../entries/09-Russell.md#2473)

正分母的有理数的平方若是自然数 D，D 本身就有自然数平方根。

**范围**　在分母上作强归纳，与原文先取最小分母的反证对应。

~~~text
∀ {D t u : Nat}, 0 < u → t * t = D * (u * u) → ∃ (l : Nat), l * l = D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D t u : Nat}, @LT.lt Nat instLTNat 0 u → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) t t) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) u u)) → @Exists Nat fun (l : Nat) => @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l l) D
~~~

</details>

## S4

`Recheck.Dedekind.Roots.squareCriterion`　[Lean 声明与证明](../checks/Dedekind.lean#L79) · [原条 2473](../entries/09-Russell.md#2473)

自然数 D 能写成两个正整数之比的平方，恰当它是正整数的平方。

**范围**　正数的域内，D 为零的一种边界情形也没有漏掉。

~~~text
∀ (D : Nat), (∃ (p : PhilosophyLean.Russell.Book.Expansion.Pos), p.m * p.m = D * (p.n * p.n)) ↔ ∃ (k : Nat), 0 < k ∧ k * k = D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat), Iff (@Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (p : PhilosophyLean.Russell.Book.Expansion.Pos) => @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n))) (@Exists Nat fun (k : Nat) => And (@LT.lt Nat instLTNat 0 k) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k k) D))
~~~

</details>

## S5

`Recheck.Dedekind.Roots.cube`　[Lean 声明与证明](../checks/Dedekind.lean#L96) · [原条 2476](../entries/09-Russell.md#2476)

清去分母后，变换前两平方相关的两个整数相差 d，变换后恰差 d 的立方。

**范围**　第 14 页第三个分式，先以较大者在右写出无负号恒等式。交换 a、b 也可用。

~~~text
∀ (a b d : Nat), b = a + d → b * (Recheck.Dedekind.Roots.weight b a * Recheck.Dedekind.Roots.weight b a) = a * (Recheck.Dedekind.Roots.weight a b * Recheck.Dedekind.Roots.weight a b) + d * d * d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b d : Nat), @Eq Nat b (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a d) → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Recheck.Dedekind.Roots.weight b a) (Recheck.Dedekind.Roots.weight b a))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Recheck.Dedekind.Roots.weight a b) (Recheck.Dedekind.Roots.weight a b))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d) d))
~~~

</details>

## S6

`Recheck.Dedekind.Roots.preserve`　[Lean 声明与证明](../checks/Dedekind.lean#L103) · [原条 2476](../entries/09-Russell.md#2476)

严格大小在清分母后的这对新数上保留。

**范围**　误差为正时它的立方仍为正。

~~~text
∀ {a b : Nat}, a < b → a * (Recheck.Dedekind.Roots.weight a b * Recheck.Dedekind.Roots.weight a b) < b * (Recheck.Dedekind.Roots.weight b a * Recheck.Dedekind.Roots.weight b a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a b : Nat}, @LT.lt Nat instLTNat a b → @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Recheck.Dedekind.Roots.weight a b) (Recheck.Dedekind.Roots.weight a b))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Recheck.Dedekind.Roots.weight b a) (Recheck.Dedekind.Roots.weight b a)))
~~~

</details>

## S7

`Recheck.Dedekind.Roots.direction`　[Lean 声明与证明](../checks/Dedekind.lean#L118) · [原条 2476](../entries/09-Russell.md#2476)

将戴德金的分式作用于一个正比，向上走恰当原来平方小于 D，向下走恰当原来平方大于 D。

**范围**　只比较方向，尚未说会不会跨过分界。

~~~text
∀ (D : Nat) (p : PhilosophyLean.Russell.Book.Expansion.Pos), (PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio p) (PhilosophyLean.Russell.Book.Expansion.atRatio (Recheck.Dedekind.Roots.jump D p)) ↔ p.m * p.m < D * (p.n * p.n)) ∧ (PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio (Recheck.Dedekind.Roots.jump D p)) (PhilosophyLean.Russell.Book.Expansion.atRatio p) ↔ D * (p.n * p.n) < p.m * p.m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat) (p : PhilosophyLean.Russell.Book.Expansion.Pos), And (Iff (PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio p) (PhilosophyLean.Russell.Book.Expansion.atRatio (Recheck.Dedekind.Roots.jump D p))) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n)))) (Iff (PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio (Recheck.Dedekind.Roots.jump D p)) (PhilosophyLean.Russell.Book.Expansion.atRatio p)) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m)))
~~~

</details>

## S8

`Recheck.Dedekind.Roots.stays`　[Lean 声明与证明](../checks/Dedekind.lean#L133) · [原条 2476](../entries/09-Russell.md#2476)

变换在原来分界的哪一边，就仍留在哪一边。

**范围**　不预设 D 的平方根已经是一个数。这一条对完全平方数的两侧也能用。

~~~text
∀ (D : Nat) (p : PhilosophyLean.Russell.Book.Expansion.Pos), let x := p.m * p.m; let y := D * (p.n * p.n); let q := Recheck.Dedekind.Roots.jump D p; (x < y → q.m * q.m < D * (q.n * q.n)) ∧ (y < x → D * (q.n * q.n) < q.m * q.m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat) (p : PhilosophyLean.Russell.Book.Expansion.Pos), let x := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m; let y := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n); let q := Recheck.Dedekind.Roots.jump D p; And (@LT.lt Nat instLTNat x y → @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.m q.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.n q.n))) (@LT.lt Nat instLTNat y x → @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.n q.n)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.m q.m))
~~~

</details>

## S9

`Recheck.Dedekind.Roots.down`　[Lean 声明与证明](../checks/Dedekind.lean#L147) · [原条 2476](../entries/09-Russell.md#2476)

正比的平方小于 D，换成更小或相等的正比后仍小于 D。

**范围**　只把正数乘到不等式两边。这里的输入还是两种分数写法。

~~~text
∀ {D : Nat} {p q : PhilosophyLean.Russell.Book.Expansion.Pos}, p.m * q.n ≤ q.m * p.n → q.m * q.m < D * (q.n * q.n) → p.m * p.m < D * (p.n * p.n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Nat} {p q : PhilosophyLean.Russell.Book.Expansion.Pos}, @LE.le Nat instLENat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m q.n) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.m p.n) → @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.m q.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q.n q.n)) → @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n))
~~~

</details>

## S10

`Recheck.Dedekind.Roots.check`　[Lean 声明与证明](../checks/Dedekind.lean#L158) · [原条 2476](../entries/09-Russell.md#2476)

平方条件与给定正比的表示无关。

**范围**　允许同一点有无数种分数写法。

~~~text
∀ {D : Nat} {p : PhilosophyLean.Russell.Book.Expansion.Pos}, Recheck.Dedekind.Roots.below D (PhilosophyLean.Russell.Book.Expansion.atRatio p) ↔ p.m * p.m < D * (p.n * p.n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Nat} {p : PhilosophyLean.Russell.Book.Expansion.Pos}, Iff (Recheck.Dedekind.Roots.below D (PhilosophyLean.Russell.Book.Expansion.atRatio p)) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n)))
~~~

</details>

## S11

`Recheck.Dedekind.Roots.segment`　[Lean 声明与证明](../checks/Dedekind.lean#L162) · [原条 2476](../entries/09-Russell.md#2476)

对任何自然数 D，平方小于 D 的正比组成无最大项的下段。

**范围**　D 是零也成立，这时下段为空。要得戴德金两边都有项的切分还须排除它。

~~~text
∀ (D : Nat), PhilosophyLean.Russell.Book.Segment PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat), @PhilosophyLean.Russell.Book.Segment PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D)
~~~

</details>

## S12

`Recheck.Dedekind.Roots.gap`　[Lean 声明与证明](../checks/Dedekind.lean#L176) · [原条 2480](../entries/09-Russell.md#2480)

若 D 并非自然数平方，分界在正比的序列中两向都没有界点。

**范围**　戴德金将负数与零放入下类。这里只把正的部分同罗素的两侧比照。

~~~text
∀ {D : Nat}, (¬∃ (k : Nat), k * k = D) → (¬∃ (z : PhilosophyLean.Russell.Book.Expansion.Point), PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D) z) ∧ ¬∃ (z : PhilosophyLean.Russell.Book.Expansion.Point), PhilosophyLean.Russell.Book.Boundary (PhilosophyLean.Russell.Book.Kinds.rev PhilosophyLean.Russell.Book.Expansion.lt) (fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => ¬Recheck.Dedekind.Roots.below D x) z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Nat}, Not (@Exists Nat fun (k : Nat) => @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k k) D) → And (Not (@Exists PhilosophyLean.Russell.Book.Expansion.Point fun (z : PhilosophyLean.Russell.Book.Expansion.Point) => @PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D) z)) (Not (@Exists PhilosophyLean.Russell.Book.Expansion.Point fun (z : PhilosophyLean.Russell.Book.Expansion.Point) => @PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.Point (@PhilosophyLean.Russell.Book.Kinds.rev PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) (fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => Not (Recheck.Dedekind.Roots.below D x)) z))
~~~

</details>

## S13

`Recheck.Dedekind.Roots.boundary`　[Lean 声明与证明](../checks/Dedekind.lean#L194) · [原条 2480](../entries/09-Russell.md#2480)

界点恰是平方等于 D 的正比。

**范围**　反查必要性同时检验分界左右，D 为零时正比中仍无界点。

~~~text
∀ (D : Nat) (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D) (PhilosophyLean.Russell.Book.Expansion.atRatio p) ↔ p.m * p.m = D * (p.n * p.n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat) (p : PhilosophyLean.Russell.Book.Expansion.Pos), Iff (@PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D) (PhilosophyLean.Russell.Book.Expansion.atRatio p)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n)))
~~~

</details>

## S14

`Recheck.Dedekind.Roots.grid`　[Lean 声明与证明](../checks/Dedekind.lean#L216) · [原条 2487](../entries/09-Russell.md#2487)

设正比 z 的分子小于自然数 D 乘以 z 的分母。只要自然数 n 大于 z 的分母乘以 (2D+1)，都存在以 n 为分母的正比 p，使 z 小于 p 的平方且 p 的平方小于 D。

**范围**　这是补出的网格估计。平方差的分子至多是两个相邻平方之差。

~~~text
∀ {D : Nat} (z : PhilosophyLean.Russell.Book.Expansion.Pos), z.m < D * z.n → ∀ {n : Nat}, (D + D + 1) * z.n < n → ∃ (p : PhilosophyLean.Russell.Book.Expansion.Pos), p.n = n ∧ p.m * p.m < D * (p.n * p.n) ∧ z.m * (p.n * p.n) < p.m * p.m * z.n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Nat} (z : PhilosophyLean.Russell.Book.Expansion.Pos), @LT.lt Nat instLTNat z.m (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D z.n) → ∀ {n : Nat}, @LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) D D) 1) z.n) n → @Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (p : PhilosophyLean.Russell.Book.Expansion.Pos) => And (@Eq Nat p.n n) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n))) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) z.m (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.n p.n)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p.m p.m) z.n)))
~~~

</details>

## S15

`Recheck.Dedekind.Roots.reconstructed`　[Lean 声明与证明](../checks/Dedekind.lean#L246) · [原条 2487](../entries/09-Russell.md#2487)

以平方小于 D 的正比作开下段。和自身逐对相乘，恰得所有小于 D 的正比。

**范围**　先构造下段再证明乘积，D 不限于二。这里未曾把实数域或开根函数当作前提。

~~~text
∀ (D : Nat), PhilosophyLean.Russell.Book.Expansion.values PhilosophyLean.Russell.Book.Expansion.times (Recheck.Dedekind.Roots.root D) (Recheck.Dedekind.Roots.root D) = fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => ∃ (z : PhilosophyLean.Russell.Book.Expansion.Pos), x = PhilosophyLean.Russell.Book.Expansion.atRatio z ∧ z.m < D * z.n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat), @Eq (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (PhilosophyLean.Russell.Book.Expansion.values PhilosophyLean.Russell.Book.Expansion.times (Recheck.Dedekind.Roots.root D) (Recheck.Dedekind.Roots.root D)) fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => @Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (z : PhilosophyLean.Russell.Book.Expansion.Pos) => And (@Eq PhilosophyLean.Russell.Book.Expansion.Point x (PhilosophyLean.Russell.Book.Expansion.atRatio z)) (@LT.lt Nat instLTNat z.m (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D z.n))
~~~

</details>

## S16

`Recheck.Dedekind.Sections.openSide`　[Lean 声明与证明](../checks/Dedekind.lean#L294) · [原条 2478](../entries/09-Russell.md#2478)

设 R 是无端点的稠密严格全序，F 向下封闭且内外都有项。取所有严格先于某个 F 成员的项，所得下类也向下封闭、内外都有项，且没有最大项。

**范围**　在两头都无端点的稠密序上，原下类即便有最大项也能这样处理。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F : A → Prop}, Recheck.Dedekind.Sections.Line R → Recheck.Dedekind.Sections.Proper R F → Recheck.Dedekind.Sections.Proper R (Recheck.Dedekind.Sections.inner R F) ∧ PhilosophyLean.Russell.Book.Segment R (Recheck.Dedekind.Sections.inner R F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F : A → Prop}, @Recheck.Dedekind.Sections.Line A R → @Recheck.Dedekind.Sections.Proper A R F → And (@Recheck.Dedekind.Sections.Proper A R (@Recheck.Dedekind.Sections.inner A R F)) (@PhilosophyLean.Russell.Book.Segment A R (@Recheck.Dedekind.Sections.inner A R F))
~~~

</details>

## S17

`Recheck.Dedekind.Sections.identify`　[Lean 声明与证明](../checks/Dedekind.lean#L307) · [原条 2478](../entries/09-Russell.md#2478)

设底序稠密、两端开放且为严格全序。若 F、G 各向下封闭且内外都有项，则二者严格内部相同，当且仅当 F 与 G 至多在一项上不同。

**范围**　第 15–16 页同一个有理数产生两种切分的统一判准。稠密性用在反向，保证不同的两项之间还有一项。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F G : A → Prop}, Recheck.Dedekind.Sections.Line R → Recheck.Dedekind.Sections.Proper R F → Recheck.Dedekind.Sections.Proper R G → (Recheck.Dedekind.Sections.inner R F = Recheck.Dedekind.Sections.inner R G ↔ Recheck.Dedekind.Sections.onePlace F G)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F G : A → Prop}, @Recheck.Dedekind.Sections.Line A R → @Recheck.Dedekind.Sections.Proper A R F → @Recheck.Dedekind.Sections.Proper A R G → Iff (@Eq (A → Prop) (@Recheck.Dedekind.Sections.inner A R F) (@Recheck.Dedekind.Sections.inner A R G)) (@Recheck.Dedekind.Sections.onePlace A F G)
~~~

</details>

## S18

`Recheck.Dedekind.Sections.baseOrder`　[Lean 声明与证明](../checks/Dedekind.lean#L354) · [原条 2482](../entries/09-Russell.md#2482)

若底序 R 是无端点的稠密严格全序，则由 x 构成的下段先于由 y 构成的下段，当且仅当 x 在 R 中先于 y。

**范围**　这里把空段与全段都排除了。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : Recheck.Dedekind.Sections.Line R) {x y : A}, Recheck.Dedekind.Sections.earlier (Recheck.Dedekind.Sections.base l x) (Recheck.Dedekind.Sections.base l y) ↔ R x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : @Recheck.Dedekind.Sections.Line A R) {x y : A}, Iff (@Recheck.Dedekind.Sections.earlier A R (@Recheck.Dedekind.Sections.base A R l x) (@Recheck.Dedekind.Sections.base A R l y)) (R x y)
~~~

</details>

## S19

`Recheck.Dedekind.Sections.member`　[Lean 声明与证明](../checks/Dedekind.lean#L362) · [原条 2482](../entries/09-Russell.md#2482)

一个原项落在某个下段中，恰当它代表的数严格先于该下段。

**范围**　从右向左用真包含给出的差异项。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : Recheck.Dedekind.Sections.Line R) (x : A) (X : Recheck.Dedekind.Sections.RealOf R), Recheck.Dedekind.Sections.earlier (Recheck.Dedekind.Sections.base l x) X ↔ X.val.val x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : @Recheck.Dedekind.Sections.Line A R) (x : A) (X : @Recheck.Dedekind.Sections.RealOf A R), Iff (@Recheck.Dedekind.Sections.earlier A R (@Recheck.Dedekind.Sections.base A R l x) X) (@Subtype.val (A → Prop) (fun (F : A → Prop) => @PhilosophyLean.Russell.Book.Segment A R F) (@Subtype.val (@PhilosophyLean.Russell.Book.Expansion.Cut A R) (fun (X : @PhilosophyLean.Russell.Book.Expansion.Cut A R) => @Recheck.Dedekind.Sections.Proper A R (@Subtype.val (A → Prop) (fun (F : A → Prop) => @PhilosophyLean.Russell.Book.Segment A R F) X)) X) x)
~~~

</details>

## S20

`Recheck.Dedekind.Sections.interpolate`　[Lean 声明与证明](../checks/Dedekind.lean#L375) · [原条 2483](../entries/09-Russell.md#2483)

任意两个不同且有先后的数之间还有一个由原项代表的数。

**范围**　在较大段取一个不属较小段的项，再在较大段里前进一步。后一项能严格分开两数。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : Recheck.Dedekind.Sections.Line R) {X Y : Recheck.Dedekind.Sections.RealOf R}, Recheck.Dedekind.Sections.earlier X Y → ∃ (x : A), Recheck.Dedekind.Sections.earlier X (Recheck.Dedekind.Sections.base l x) ∧ Recheck.Dedekind.Sections.earlier (Recheck.Dedekind.Sections.base l x) Y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : @Recheck.Dedekind.Sections.Line A R) {X Y : @Recheck.Dedekind.Sections.RealOf A R}, @Recheck.Dedekind.Sections.earlier A R X Y → @Exists A fun (x : A) => And (@Recheck.Dedekind.Sections.earlier A R X (@Recheck.Dedekind.Sections.base A R l x)) (@Recheck.Dedekind.Sections.earlier A R (@Recheck.Dedekind.Sections.base A R l x) Y)
~~~

</details>

## S21

`Recheck.Dedekind.Sections.completion`　[Lean 声明与证明](../checks/Dedekind.lean#L387) · [原条 2483](../entries/09-Russell.md#2483)

不收空段和全段，所得严格序仍然稠密且两头没有端点。

**范围**　更小或更大的数总可从原序列取得，稠密性也有原项作见证。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, Recheck.Dedekind.Sections.Line R → Recheck.Dedekind.Sections.Line Recheck.Dedekind.Sections.earlier
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @Recheck.Dedekind.Sections.Line A R → @Recheck.Dedekind.Sections.Line (@Recheck.Dedekind.Sections.RealOf A R) (@Recheck.Dedekind.Sections.earlier A R)
~~~

</details>

## S22

`Recheck.Dedekind.Sections.onBase`　[Lean 声明与证明](../checks/Dedekind.lean#L408) · [原条 2483](../entries/09-Russell.md#2483)

设原序为无端点的稠密严格全序。若在其上构成的实数中，H 向下封闭且内外都有项，则沿原序的嵌入限制 H，所得下类仍向下封闭且内外都有项。

**范围**　下侧取一个原项，上侧从不在某段里的原项出发。没有预设上下两类已有共同边界。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : Recheck.Dedekind.Sections.Line R) {H : Recheck.Dedekind.Sections.RealOf R → Prop}, Recheck.Dedekind.Sections.Proper Recheck.Dedekind.Sections.earlier H → Recheck.Dedekind.Sections.Proper R (Recheck.Dedekind.Sections.trace l H)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : @Recheck.Dedekind.Sections.Line A R) {H : @Recheck.Dedekind.Sections.RealOf A R → Prop}, @Recheck.Dedekind.Sections.Proper (@Recheck.Dedekind.Sections.RealOf A R) (@Recheck.Dedekind.Sections.earlier A R) H → @Recheck.Dedekind.Sections.Proper A R (@Recheck.Dedekind.Sections.trace A R l H)
~~~

</details>

## S23

`Recheck.Dedekind.Sections.fourth`　[Lean 声明与证明](../checks/Dedekind.lean#L424) · [原条 2483](../entries/09-Russell.md#2483)

戴德金第 18–19 页的构造。取回原项上的切分，再按它造出数 α。比 α 小的数全落下侧，比它大的全落上侧。

**范围**　两次都在待查的数与 α 之间取原项。α 自己落哪一侧，由原有切分决定。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : Recheck.Dedekind.Sections.Line R) {H : Recheck.Dedekind.Sections.RealOf R → Prop} (p : Recheck.Dedekind.Sections.Proper Recheck.Dedekind.Sections.earlier H), let B := Recheck.Dedekind.Sections.normalized l ⋯; (∀ (X : Recheck.Dedekind.Sections.RealOf R), Recheck.Dedekind.Sections.earlier X B → H X) ∧ ∀ (X : Recheck.Dedekind.Sections.RealOf R), Recheck.Dedekind.Sections.earlier B X → ¬H X
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} (l : @Recheck.Dedekind.Sections.Line A R) {H : @Recheck.Dedekind.Sections.RealOf A R → Prop} (p : @Recheck.Dedekind.Sections.Proper (@Recheck.Dedekind.Sections.RealOf A R) (@Recheck.Dedekind.Sections.earlier A R) H), let B := @Recheck.Dedekind.Sections.normalized A R (@Recheck.Dedekind.Sections.trace A R l H) l ⋯; And (∀ (X : @Recheck.Dedekind.Sections.RealOf A R), @Recheck.Dedekind.Sections.earlier A R X B → H X) (∀ (X : @Recheck.Dedekind.Sections.RealOf A R), @Recheck.Dedekind.Sections.earlier A R B X → Not (H X))
~~~

</details>

⋯ 为 Lean 略写的证明项，展开见源文件。

## S24

`Recheck.Dedekind.Sections.uniqueSeparator`　[Lean 声明与证明](../checks/Dedekind.lean#L441) · [原条 2483](../entries/09-Russell.md#2483)

若底序是两端开放的稠密严格全序，在其上构成的数域中，每一个向下封闭且内外都有数的下类恰有一个边界数。

**范围**　把分隔的两句话同项目按严格前项定义的 Boundary 接合，唯一性只用序的性质。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, Recheck.Dedekind.Sections.Line R → ∀ {H : Recheck.Dedekind.Sections.RealOf R → Prop}, Recheck.Dedekind.Sections.Proper Recheck.Dedekind.Sections.earlier H → ∃ (B : Recheck.Dedekind.Sections.RealOf R), PhilosophyLean.Russell.Book.Boundary Recheck.Dedekind.Sections.earlier H B ∧ ∀ (C : Recheck.Dedekind.Sections.RealOf R), PhilosophyLean.Russell.Book.Boundary Recheck.Dedekind.Sections.earlier H C → C = B
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @Recheck.Dedekind.Sections.Line A R → ∀ {H : @Recheck.Dedekind.Sections.RealOf A R → Prop}, @Recheck.Dedekind.Sections.Proper (@Recheck.Dedekind.Sections.RealOf A R) (@Recheck.Dedekind.Sections.earlier A R) H → @Exists (@Recheck.Dedekind.Sections.RealOf A R) fun (B : @Recheck.Dedekind.Sections.RealOf A R) => And (@PhilosophyLean.Russell.Book.Boundary (@Recheck.Dedekind.Sections.RealOf A R) (@Recheck.Dedekind.Sections.earlier A R) H B) (∀ (C : @Recheck.Dedekind.Sections.RealOf A R), @PhilosophyLean.Russell.Book.Boundary (@Recheck.Dedekind.Sections.RealOf A R) (@Recheck.Dedekind.Sections.earlier A R) H C → @Eq (@Recheck.Dedekind.Sections.RealOf A R) C B)
~~~

</details>

## S25

`Recheck.Dedekind.Sections.twoLocations`　[Lean 声明与证明](../checks/Dedekind.lean#L462) · [原条 2481](../entries/09-Russell.md#2481)

任给正比 r，取全体严格小于 r 的项作为下类，或再加入 r 本身，两种下类的严格内部都恰为全体严格小于 r 的项。

**范围**　只对正比操作，不把原文含负数、零的有理数域偷换成正比全体。

~~~text
∀ (r : PhilosophyLean.Russell.Book.Expansion.Point), (Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.lt fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => PhilosophyLean.Russell.Book.Expansion.lt x r ∨ x = r) = (PhilosophyLean.Russell.Book.Expansion.rationalCut r).val ∧ (Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.lt fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => PhilosophyLean.Russell.Book.Expansion.lt x r) = (PhilosophyLean.Russell.Book.Expansion.rationalCut r).val
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (r : PhilosophyLean.Russell.Book.Expansion.Point), And (@Eq (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (@Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => Or (PhilosophyLean.Russell.Book.Expansion.lt x r) (@Eq PhilosophyLean.Russell.Book.Expansion.Point x r)) (@Subtype.val (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (fun (F : PhilosophyLean.Russell.Book.Expansion.Point → Prop) => @PhilosophyLean.Russell.Book.Segment PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt F) (PhilosophyLean.Russell.Book.Expansion.rationalCut r))) (@Eq (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (@Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => PhilosophyLean.Russell.Book.Expansion.lt x r) (@Subtype.val (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (fun (F : PhilosophyLean.Russell.Book.Expansion.Point → Prop) => @PhilosophyLean.Russell.Book.Segment PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt F) (PhilosophyLean.Russell.Book.Expansion.rationalCut r)))
~~~

</details>

## S26

`Recheck.Dedekind.Sections.splitBoth`　[Lean 声明与证明](../checks/Dedekind.lean#L490) · [原条 2485](../entries/09-Russell.md#2485)

只要 z 比两个正比之和小，就能把两项都严格缩小，还使新和恰等于 z。

**范围**　原库所述允许第二项不变。这里用同一个缩小倍数，核对两项都不取端点。

~~~text
∀ (p q z : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio z) (PhilosophyLean.Russell.Book.Expansion.atRatio (PhilosophyLean.Russell.Book.Expansion.plus p q)) → ∃ (u : PhilosophyLean.Russell.Book.Expansion.Pos), ∃ (v : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio u) (PhilosophyLean.Russell.Book.Expansion.atRatio p) ∧ PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio v) (PhilosophyLean.Russell.Book.Expansion.atRatio q) ∧ PhilosophyLean.Russell.Book.Expansion.atRatio z = PhilosophyLean.Russell.Book.Expansion.atRatio (PhilosophyLean.Russell.Book.Expansion.plus u v)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q z : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio z) (PhilosophyLean.Russell.Book.Expansion.atRatio (PhilosophyLean.Russell.Book.Expansion.plus p q)) → @Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (u : PhilosophyLean.Russell.Book.Expansion.Pos) => @Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (v : PhilosophyLean.Russell.Book.Expansion.Pos) => And (PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio u) (PhilosophyLean.Russell.Book.Expansion.atRatio p)) (And (PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio v) (PhilosophyLean.Russell.Book.Expansion.atRatio q)) (@Eq PhilosophyLean.Russell.Book.Expansion.Point (PhilosophyLean.Russell.Book.Expansion.atRatio z) (PhilosophyLean.Russell.Book.Expansion.atRatio (PhilosophyLean.Russell.Book.Expansion.plus u v))))
~~~

</details>

## S27

`Recheck.Dedekind.Sections.sumComparison`　[Lean 声明与证明](../checks/Dedekind.lean#L497) · [原条 2486](../entries/09-Russell.md#2486)

依戴德金第 19 页先收小于等于某个两项和的数，再只留严格内部，与先将两下类都取严格内部再按罗素的规则逐对求和，结果一致。

**范围**　比较限于正比。两边的输入各容许端点在下侧，等号只在约好端点的处理方式后给出。

~~~text
∀ {L M : PhilosophyLean.Russell.Book.Expansion.Point → Prop} (l : Recheck.Dedekind.Sections.Proper PhilosophyLean.Russell.Book.Expansion.lt L) (m : Recheck.Dedekind.Sections.Proper PhilosophyLean.Russell.Book.Expansion.lt M), Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Sections.weakSum L M) = PhilosophyLean.Russell.Book.Expansion.values PhilosophyLean.Russell.Book.Expansion.plus (Recheck.Dedekind.Sections.openCut l) (Recheck.Dedekind.Sections.openCut m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {L M : PhilosophyLean.Russell.Book.Expansion.Point → Prop} (l : @Recheck.Dedekind.Sections.Proper PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt L) (m : @Recheck.Dedekind.Sections.Proper PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt M), @Eq (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (@Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Sections.weakSum L M)) (PhilosophyLean.Russell.Book.Expansion.values PhilosophyLean.Russell.Book.Expansion.plus (@Recheck.Dedekind.Sections.openCut L l) (@Recheck.Dedekind.Sections.openCut M m))
~~~

</details>

## S28

`Recheck.Dedekind.Sections.closedEndpoint`　[Lean 声明与证明](../checks/Dedekind.lean#L516) · [原条 2486](../entries/09-Russell.md#2486)

令两个下类都恰由所有不大于一的正比组成，则二属于按弱和规则形成的和类，却不属于这个和类的严格内部。

**范围**　这一项的差别会被前条的正规化消除，不能提前把两个结果当作同一集合。

~~~text
let L := fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => PhilosophyLean.Russell.Book.Expansion.lt x PhilosophyLean.Russell.Book.Expansion.unity ∨ x = PhilosophyLean.Russell.Book.Expansion.unity; let two := PhilosophyLean.Russell.Book.Expansion.atRatio (PhilosophyLean.Russell.Book.Expansion.plus PhilosophyLean.Russell.Book.Expansion.onePos PhilosophyLean.Russell.Book.Expansion.onePos); Recheck.Dedekind.Sections.weakSum L L two ∧ ¬Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Sections.weakSum L L) two
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let L := fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => Or (PhilosophyLean.Russell.Book.Expansion.lt x PhilosophyLean.Russell.Book.Expansion.unity) (@Eq PhilosophyLean.Russell.Book.Expansion.Point x PhilosophyLean.Russell.Book.Expansion.unity); let two := PhilosophyLean.Russell.Book.Expansion.atRatio (PhilosophyLean.Russell.Book.Expansion.plus PhilosophyLean.Russell.Book.Expansion.onePos PhilosophyLean.Russell.Book.Expansion.onePos); And (Recheck.Dedekind.Sections.weakSum L L two) (Not (@Recheck.Dedekind.Sections.inner PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Sections.weakSum L L) two))
~~~

</details>

## S29

`Recheck.Dedekind.Product.test`　[Lean 声明与证明](../checks/Dedekind.lean#L543) · [原条 2487](../entries/09-Russell.md#2487)

非负有界段里，p 在该段中，恰当 p 的平方在该段的平方中。

**范围**　若 p 不在段中，段中任何两个数都严格小于 p，相乘也就不可能恰是它的平方。

~~~text
∀ (X : PhilosophyLean.Frege.Book.Signed.M) (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Frege.Book.Signed.has (X * X) (PhilosophyLean.Russell.Book.Expansion.times p p) ↔ PhilosophyLean.Frege.Book.Signed.has X p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X : PhilosophyLean.Frege.Book.Signed.M) (p : PhilosophyLean.Russell.Book.Expansion.Pos), Iff (PhilosophyLean.Frege.Book.Signed.has (@HMul.hMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instMulM) X X) (PhilosophyLean.Russell.Book.Expansion.times p p)) (PhilosophyLean.Frege.Book.Signed.has X p)
~~~

</details>

## S30

`Recheck.Dedekind.Product.injective`　[Lean 声明与证明](../checks/Dedekind.lean#L555) · [原条 2487](../entries/09-Russell.md#2487)

两个非负有界段的平方相等，则两段相同。

**范围**　不用于全体带符号数。

~~~text
∀ {X Y : PhilosophyLean.Frege.Book.Signed.M}, X * X = Y * Y → X = Y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X Y : PhilosophyLean.Frege.Book.Signed.M}, @Eq PhilosophyLean.Frege.Book.Signed.M (@HMul.hMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instMulM) X X) (@HMul.hMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instMulM) Y Y) → @Eq PhilosophyLean.Frege.Book.Signed.M X Y
~~~

</details>

## S31

`Recheck.Dedekind.Product.recovers`　[Lean 声明与证明](../checks/Dedekind.lean#L574) · [原条 2487](../entries/09-Russell.md#2487)

给自然数 D 取上述根段再平方，得到由项目的非负整数嵌入给出的 D。

**范围**　空段表示零。正整数用分母一的有理下段。

~~~text
∀ (D : Nat), Recheck.Dedekind.Product.radical D * Recheck.Dedekind.Product.radical D = PhilosophyLean.Frege.Book.Signed.whole D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D : Nat), @Eq PhilosophyLean.Frege.Book.Signed.M (@HMul.hMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instMulM) (Recheck.Dedekind.Product.radical D) (Recheck.Dedekind.Product.radical D)) (PhilosophyLean.Frege.Book.Signed.whole D)
~~~

</details>

## S32

`Recheck.Dedekind.Product.combine`　[Lean 声明与证明](../checks/Dedekind.lean#L597) · [原条 2487](../entries/09-Russell.md#2487)

任意两个自然数的非负根之积是两数之积的非负根。

**范围**　用乘法结合、交换和本节的平方单射性，未调用实数开方库。

~~~text
∀ (D E : Nat), Recheck.Dedekind.Product.radical D * Recheck.Dedekind.Product.radical E = Recheck.Dedekind.Product.radical (D * E)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (D E : Nat), @Eq PhilosophyLean.Frege.Book.Signed.M (@HMul.hMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instMulM) (Recheck.Dedekind.Product.radical D) (Recheck.Dedekind.Product.radical E)) (Recheck.Dedekind.Product.radical (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) D E))
~~~

</details>

## S33

`Recheck.Dedekind.Product.exampleOnPageTwenty`　[Lean 声明与证明](../checks/Dedekind.lean#L603) · [原条 2487](../entries/09-Russell.md#2487)

在下段算术中，√2 × √3 = √6。对 2、3、6 中每一个 D，由平方小于 D 的正比组成的下段在正比中都没有边界点。

**范围**　书中举例提出证明的需要。这里给出一份现代推导。

~~~text
Recheck.Dedekind.Product.radical 2 * Recheck.Dedekind.Product.radical 3 = Recheck.Dedekind.Product.radical 6 ∧ ∀ (D : Nat), D = 2 ∨ D = 3 ∨ D = 6 → ¬∃ (x : PhilosophyLean.Russell.Book.Expansion.Point), PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D) x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq PhilosophyLean.Frege.Book.Signed.M (@HMul.hMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHMul PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instMulM) (Recheck.Dedekind.Product.radical 2) (Recheck.Dedekind.Product.radical 3)) (Recheck.Dedekind.Product.radical 6)) (∀ (D : Nat), Or (@Eq Nat D 2) (Or (@Eq Nat D 3) (@Eq Nat D 6)) → Not (@Exists PhilosophyLean.Russell.Book.Expansion.Point fun (x : PhilosophyLean.Russell.Book.Expansion.Point) => @PhilosophyLean.Russell.Book.Boundary PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt (Recheck.Dedekind.Roots.below D) x))
~~~

</details>

## S34

`Recheck.Dedekind.Missing.room`　[Lean 声明与证明](../checks/Dedekind.lean#L630) · [原条 2482](../entries/09-Russell.md#2482)

从非空真段中去掉平方小于二的那一段，任意有先后的两个剩余项之间仍可插进一个有理项。

**范围**　去掉的段不由正比产生，因此所有正比原有的代表都留着。

~~~text
∀ {x y : Recheck.Dedekind.Missing.Term}, Recheck.Dedekind.Missing.rel x y → ∃ (p : PhilosophyLean.Russell.Book.Expansion.Point), Recheck.Dedekind.Missing.rel x (Recheck.Dedekind.Missing.point p) ∧ Recheck.Dedekind.Missing.rel (Recheck.Dedekind.Missing.point p) y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y : Recheck.Dedekind.Missing.Term}, Recheck.Dedekind.Missing.rel x y → @Exists PhilosophyLean.Russell.Book.Expansion.Point fun (p : PhilosophyLean.Russell.Book.Expansion.Point) => And (Recheck.Dedekind.Missing.rel x (Recheck.Dedekind.Missing.point p)) (Recheck.Dedekind.Missing.rel (Recheck.Dedekind.Missing.point p) y)
~~~

</details>

## S35

`Recheck.Dedekind.Missing.line`　[Lean 声明与证明](../checks/Dedekind.lean#L634) · [原条 2482](../entries/09-Russell.md#2482)

去掉这一项后，在剩余的序中仍无端点且稠密。

**范围**　在原序中先找一个更早或更迟的项，再向内插入一个有理项，保证没有取到被删项。

~~~text
Recheck.Dedekind.Sections.Line Recheck.Dedekind.Missing.rel
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Dedekind.Sections.Line Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel
~~~

</details>

## S36

`Recheck.Dedekind.Missing.missing`　[Lean 声明与证明](../checks/Dedekind.lean#L651) · [原条 2482](../entries/09-Russell.md#2482)

删去的那一处确实成为分界。两侧有项，下方无最大项，上方无最小项。

**范围**　不仅仅是空段或全段在原来的域中找不到端点。

~~~text
Recheck.Dedekind.Sections.Proper Recheck.Dedekind.Missing.rel Recheck.Dedekind.Missing.gap ∧ PhilosophyLean.Russell.Book.Segment Recheck.Dedekind.Missing.rel Recheck.Dedekind.Missing.gap ∧ ∀ (x : Recheck.Dedekind.Missing.Term), ¬Recheck.Dedekind.Missing.gap x → ∃ (y : Recheck.Dedekind.Missing.Term), ¬Recheck.Dedekind.Missing.gap y ∧ Recheck.Dedekind.Missing.rel y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Dedekind.Sections.Proper Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel Recheck.Dedekind.Missing.gap) (And (@PhilosophyLean.Russell.Book.Segment Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel Recheck.Dedekind.Missing.gap) (∀ (x : Recheck.Dedekind.Missing.Term), Not (Recheck.Dedekind.Missing.gap x) → @Exists Recheck.Dedekind.Missing.Term fun (y : Recheck.Dedekind.Missing.Term) => And (Not (Recheck.Dedekind.Missing.gap y)) (Recheck.Dedekind.Missing.rel y x)))
~~~

</details>

## S37

`Recheck.Dedekind.Missing.naturalMap`　[Lean 声明与证明](../checks/Dedekind.lean#L678) · [原条 2482](../entries/09-Russell.md#2482)

把每项配给它严格下方的段所成的映射 lowerOf 是单射，且不是满射。

**范围**　非满射特指这一次配法。

~~~text
PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Dedekind.Missing.lowerOf ∧ ¬PhilosophyLean.Russell.Book.Infinite.Onto Recheck.Dedekind.Missing.lowerOf
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Dedekind.Missing.Term (@PhilosophyLean.Russell.Book.Expansion.Cut Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel) Recheck.Dedekind.Missing.lowerOf) (Not (@PhilosophyLean.Russell.Book.Infinite.Onto Recheck.Dedekind.Missing.Term (@PhilosophyLean.Russell.Book.Expansion.Cut Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel) Recheck.Dedekind.Missing.lowerOf))
~~~

</details>

## S38

`Recheck.Dedekind.Missing.traceInj`　[Lean 声明与证明](../checks/Dedekind.lean#L703) · [原条 2482](../entries/09-Russell.md#2482)

每个剩余序列的段，由落在其中的有理项完全确定。

**范围**　下段无最大项，因而收进任何一项时，仍有更大的有理项在段内。

~~~text
PhilosophyLean.Russell.Book.Infinite.Inj Recheck.Dedekind.Missing.restriction
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Russell.Book.Infinite.Inj (@PhilosophyLean.Russell.Book.Expansion.Cut Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel) (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) Recheck.Dedekind.Missing.restriction
~~~

</details>

## S39

`Recheck.Dedekind.Missing.equallyMany`　[Lean 声明与证明](../checks/Dedekind.lean#L714) · [原条 2482](../entries/09-Russell.md#2482)

删去一项的序列和它的全体开下段却可以另作双射。

**范围**　正比二以上的一小段已能容下全部二值序列。反向只需数出一个下段所含的有理项。故有额外段与基数严格增加必须分说。

~~~text
PhilosophyLean.Russell.Book.Infinite.Same Recheck.Dedekind.Missing.Term (PhilosophyLean.Russell.Book.Expansion.Cut Recheck.Dedekind.Missing.rel)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
PhilosophyLean.Russell.Book.Infinite.Same Recheck.Dedekind.Missing.Term (@PhilosophyLean.Russell.Book.Expansion.Cut Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel)
~~~

</details>

## S40

`Recheck.Dedekind.Missing.sameProper`　[Lean 声明与证明](../checks/Dedekind.lean#L741) · [原条 2482](../entries/09-Russell.md#2482)

即使只比较非空、非全的开下段，删点序列也与它们等势。

**范围**　从全体段的双射取逆向注入。正向仍用每个项给出它的严格下段。

~~~text
PhilosophyLean.Russell.Book.Infinite.Same Recheck.Dedekind.Missing.Term (Recheck.Dedekind.Sections.RealOf Recheck.Dedekind.Missing.rel)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
PhilosophyLean.Russell.Book.Infinite.Same Recheck.Dedekind.Missing.Term (@Recheck.Dedekind.Sections.RealOf Recheck.Dedekind.Missing.Term Recheck.Dedekind.Missing.rel)
~~~

</details>
