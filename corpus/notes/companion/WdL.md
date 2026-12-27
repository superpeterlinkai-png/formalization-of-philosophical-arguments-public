# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　WdL

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/WdL.lean)

## S1

`Recheck.WdL.retainingExactly`　[Lean 声明与证明](../checks/WdL.lean#L10) · [原条 1446](../entries/07-WdL.md#1446)

能取一种读法逐项恢复来源，且读法不分辨等内容结果，恰在凡否定结果逐项相同则来源也逐项相同时。

**范围**　反向把所有相符来源的规定汇集起来。可逆性因而要求不许合并任何两个有差别的来源，强于仅仅留下痕迹。

~~~text
∀ {F I : Type} (neg : (F → Prop) → I → Prop), (∃ (read : (I → Prop) → F → Prop), PhilosophyLean.HegelLogic.RetainsSource neg read) ↔ ∀ (p q : F → Prop), PhilosophyLean.HegelLogic.SameContent (neg p) (neg q) → PhilosophyLean.HegelLogic.SameContent p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {F I : Type} (neg : (F → Prop) → I → Prop), Iff (@Exists ((I → Prop) → F → Prop) fun (read : (I → Prop) → F → Prop) => @PhilosophyLean.HegelLogic.RetainsSource F I neg read) (∀ (p q : F → Prop), @PhilosophyLean.HegelLogic.SameContent I (neg p) (neg q) → @PhilosophyLean.HegelLogic.SameContent F p q)
~~~

</details>

## S2

`Recheck.WdL.twoCompletions`　[Lean 声明与证明](../checks/WdL.lean#L31) · [原条 1452](../entries/07-WdL.md#1452)

若有与无在已列规定上相同，则可作两幅图。两图都使每个出发项恰有一个去处，每一步都保全已列规定，其中一图让有与无双向互过，另一图不满足双向互过。

**范围**　对给定的任何两组等内容成立。若另禁止自返，只有两个位置时，反向去处已被强制，参 RevisitHegel.twoPositions。

~~~text
∀ {F : Type} (v : PhilosophyLean.HegelLogic.Pole → F → Prop), PhilosophyLean.HegelLogic.SameContent (v PhilosophyLean.HegelLogic.Pole.being) (v PhilosophyLean.HegelLogic.Pole.nothing) → let ok := fun (r : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop) => (∀ (x : PhilosophyLean.HegelLogic.Pole), ∃ (y : PhilosophyLean.HegelLogic.Pole), r x y ∧ ∀ (z : PhilosophyLean.HegelLogic.Pole), r x z → z = y) ∧ ∀ (x y : PhilosophyLean.HegelLogic.Pole), r x y → PhilosophyLean.HegelLogic.SameContent (v x) (v y); ∃ (r : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop), ∃ (s : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop), ok r ∧ ok s ∧ PhilosophyLean.HegelLogic.BothWays r ∧ ¬PhilosophyLean.HegelLogic.BothWays s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {F : Type} (v : PhilosophyLean.HegelLogic.Pole → F → Prop), @PhilosophyLean.HegelLogic.SameContent F (v PhilosophyLean.HegelLogic.Pole.being) (v PhilosophyLean.HegelLogic.Pole.nothing) → let ok := fun (r : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop) => And (∀ (x : PhilosophyLean.HegelLogic.Pole), @Exists PhilosophyLean.HegelLogic.Pole fun (y : PhilosophyLean.HegelLogic.Pole) => And (r x y) (∀ (z : PhilosophyLean.HegelLogic.Pole), r x z → @Eq PhilosophyLean.HegelLogic.Pole z y)) (∀ (x y : PhilosophyLean.HegelLogic.Pole), r x y → @PhilosophyLean.HegelLogic.SameContent F (v x) (v y)); @Exists (PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop) fun (r : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop) => @Exists (PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop) fun (s : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop) => And (ok r) (And (ok s) (And (PhilosophyLean.HegelLogic.BothWays r) (Not (PhilosophyLean.HegelLogic.BothWays s))))
~~~

</details>

## S3

`Recheck.WdL.survives`　[Lean 声明与证明](../checks/WdL.lean#L54) · [原条 1469](../entries/07-WdL.md#1469)

锁定发生和消逝这两个方向，能从保留下来的环节回读一项判断，恰在换一个方向不改变判断时。

**范围**　判断只须在确为方向的有序对上读对。刻画去掉方向的代价，未从环节集合中推出定有。

~~~text
∀ {r : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop}, PhilosophyLean.HegelLogic.BothWays r → ∀ (p : PhilosophyLean.HegelLogic.Pole × PhilosophyLean.HegelLogic.Pole → Prop), (∃ (read : (PhilosophyLean.HegelLogic.Pole → Prop) → Prop), ∀ (d : PhilosophyLean.HegelLogic.Pole × PhilosophyLean.HegelLogic.Pole), PhilosophyLean.HegelLogic.IsDirection r d → (read (PhilosophyLean.HegelLogic.MomentsOf d) ↔ p d)) ↔ (p (PhilosophyLean.HegelLogic.Pole.being, PhilosophyLean.HegelLogic.Pole.nothing) ↔ p (PhilosophyLean.HegelLogic.Pole.nothing, PhilosophyLean.HegelLogic.Pole.being))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {r : PhilosophyLean.HegelLogic.Pole → PhilosophyLean.HegelLogic.Pole → Prop}, PhilosophyLean.HegelLogic.BothWays r → ∀ (p : Prod PhilosophyLean.HegelLogic.Pole PhilosophyLean.HegelLogic.Pole → Prop), Iff (@Exists ((PhilosophyLean.HegelLogic.Pole → Prop) → Prop) fun (read : (PhilosophyLean.HegelLogic.Pole → Prop) → Prop) => ∀ (d : Prod PhilosophyLean.HegelLogic.Pole PhilosophyLean.HegelLogic.Pole), PhilosophyLean.HegelLogic.IsDirection r d → Iff (read (PhilosophyLean.HegelLogic.MomentsOf d)) (p d)) (Iff (p (@Prod.mk PhilosophyLean.HegelLogic.Pole PhilosophyLean.HegelLogic.Pole PhilosophyLean.HegelLogic.Pole.being PhilosophyLean.HegelLogic.Pole.nothing)) (p (@Prod.mk PhilosophyLean.HegelLogic.Pole PhilosophyLean.HegelLogic.Pole PhilosophyLean.HegelLogic.Pole.nothing PhilosophyLean.HegelLogic.Pole.being)))
~~~

</details>

## S4

`Recheck.WdL.silenceAtAnyDepth`　[Lean 声明与证明](../checks/WdL.lean#L77) · [原条 1517](../entries/07-WdL.md#1517)

若一个判断在给定全无标记的历程上正确地判为处处无标记，无论查到第几项，它都不能仅根据这份有限记录保证对所有相同记录的历程判对。

**范围**　这里的全无标记不是关于一切可能直观的模态断定。反例只让一个未检查的位置出现标记。

~~~text
∀ (x : PhilosophyLean.HegelLogic.PureQuantity.Trace), (∀ (i : Nat), x i = false) → ∀ (n : Nat), ∃ (y : PhilosophyLean.HegelLogic.PureQuantity.Trace), PhilosophyLean.HegelLogic.PureQuantity.record n y = PhilosophyLean.HegelLogic.PureQuantity.record n x ∧ (∃ (j : Nat), y j = true) ∧ ¬∀ (z : PhilosophyLean.HegelLogic.PureQuantity.Trace), PhilosophyLean.HegelLogic.PureQuantity.record n z = PhilosophyLean.HegelLogic.PureQuantity.record n x → ∀ (j : Nat), z j = false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.HegelLogic.PureQuantity.Trace), (∀ (i : Nat), @Eq Bool (x i) false) → ∀ (n : Nat), @Exists PhilosophyLean.HegelLogic.PureQuantity.Trace fun (y : PhilosophyLean.HegelLogic.PureQuantity.Trace) => And (@Eq (List Bool) (PhilosophyLean.HegelLogic.PureQuantity.record n y) (PhilosophyLean.HegelLogic.PureQuantity.record n x)) (And (@Exists Nat fun (j : Nat) => @Eq Bool (y j) true) (Not (∀ (z : PhilosophyLean.HegelLogic.PureQuantity.Trace), @Eq (List Bool) (PhilosophyLean.HegelLogic.PureQuantity.record n z) (PhilosophyLean.HegelLogic.PureQuantity.record n x) → ∀ (j : Nat), @Eq Bool (z j) false)))
~~~

</details>

## S5

`Recheck.WdL.anyAlphabet`　[Lean 声明与证明](../checks/WdL.lean#L85) · [原条 1526](../entries/07-WdL.md#1526)

任取一组标志，固定一份已有记录，对每个标志都有仍在原支内且以它为下一项的延续。两条这样的延续到下一层仍同支，恰在下一项相同。

**范围**　分支数由标志类型给出。这里将二分推广到任意标志，每个标志均能使用仍是模型的许可。

~~~text
∀ {A : Type} (x : Nat → A) (n : Nat), let agree := fun (m : Nat) (u v : Nat → A) => ∀ (i : Nat), i < m → u i = v i; (∀ (a : A), ∃ (y : Nat → A), agree n y x ∧ y n = a) ∧ ∀ (y z : Nat → A), agree n y x → agree n z x → (agree (n + 1) y z ↔ y n = z n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (x : Nat → A) (n : Nat), let agree := fun (m : Nat) (u v : Nat → A) => ∀ (i : Nat), @LT.lt Nat instLTNat i m → @Eq A (u i) (v i); And (∀ (a : A), @Exists (Nat → A) fun (y : Nat → A) => And (agree n y x) (@Eq A (y n) a)) (∀ (y z : Nat → A), agree n y x → agree n z x → Iff (agree (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) y z) (@Eq A (y n) (z n)))
~~~

</details>

## S6

`Recheck.WdL.normalizedScale`　[Lean 声明与证明](../checks/WdL.lean#L102) · [原条 1535](../entries/07-WdL.md#1535)

若第一套自然数读数 d 取遍所有自然数，每个在 d 下成立的加法关系在读数 e 下也成立，且有一项在两套读数中同为一，则两套读数逐项相等。

**范围**　这里只要求和式沿一个方向保持，不需另给单射性。充足的可实现量和共同的单位都另行说明。

~~~text
∀ {X : Type} (d e : X → Nat), (∀ (n : Nat), ∃ (x : X), d x = n) → (∀ (x y z : X), d z = d x + d y → e z = e x + e y) → ∀ (u : X), d u = 1 → e u = 1 → ∀ (x : X), d x = e x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (d e : X → Nat), (∀ (n : Nat), @Exists X fun (x : X) => @Eq Nat (d x) n) → (∀ (x y z : X), @Eq Nat (d z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (d x) (d y)) → @Eq Nat (e z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (e x) (e y))) → ∀ (u : X), @Eq Nat (d u) 1 → @Eq Nat (e u) 1 → ∀ (x : X), @Eq Nat (d x) (e x)
~~~

</details>

## S7

`Recheck.WdL.finiteOrOpenRank`　[Lean 声明与证明](../checks/WdL.lean#L121) · [原条 1542](../entries/07-WdL.md#1542)

两种编号的严格比较一致，且每个已有的正编号之前都有紧邻的前一级，便逐处同号。

**范围**　不要求无穷多个等级，也不预设每级只有一个对象。补上每一个已有正编号的前一级才保证从零起不跳级。

~~~text
∀ {X : Type} (i j : X → Nat), (∀ (a b : X), i a < i b ↔ j a < j b) → (∀ (x : X) (n : Nat), i x = n + 1 → ∃ (y : X), i y = n) → (∀ (x : X) (n : Nat), j x = n + 1 → ∃ (y : X), j y = n) → ∀ (x : X), i x = j x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (i j : X → Nat), (∀ (a b : X), Iff (@LT.lt Nat instLTNat (i a) (i b)) (@LT.lt Nat instLTNat (j a) (j b))) → (∀ (x : X) (n : Nat), @Eq Nat (i x) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) → @Exists X fun (y : X) => @Eq Nat (i y) n) → (∀ (x : X) (n : Nat), @Eq Nat (j x) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) → @Exists X fun (y : X) => @Eq Nat (j y) n) → ∀ (x : X), @Eq Nat (i x) (j x)
~~~

</details>

## S8

`Recheck.WdL.checkingNeighbours`　[Lean 声明与证明](../checks/WdL.lean#L141) · [原条 1549](../entries/07-WdL.md#1549)

指标随自然数度数不减时，相邻两度的读数总不同，等价于较低和较高度数读数总不同。

**范围**　单调性用在从相邻比较到跨级比较的方向。若用奇偶交替的指标，相邻可分而隔一级便相同。

~~~text
∀ (read : Nat → Nat), (∀ (n : Nat), read n ≤ read (n + 1)) → ((∀ (n : Nat), read n ≠ read (n + 1)) ↔ ∀ (a b : Nat), a < b → read a ≠ read b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (read : Nat → Nat), (∀ (n : Nat), @LE.le Nat instLENat (read n) (read (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) → Iff (∀ (n : Nat), @Ne Nat (read n) (read (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) (∀ (a b : Nat), @LT.lt Nat instLTNat a b → @Ne Nat (read a) (read b))
~~~

</details>

## S9

`Recheck.WdL.leastReturn`　[Lean 声明与证明](../checks/WdL.lean#L161) · [原条 1579](../entries/07-WdL.md#1579)

七分之二的除法余数每六步复原，并且一至五步都不能使所有余数复原。

**范围**　后一断定只需看初始余数。这里求的是余数序列的最小正周期。

~~~text
(∀ (n : Nat), PhilosophyLean.HegelLogic.InfiniteMath.rest (n + 6) = PhilosophyLean.HegelLogic.InfiniteMath.rest n) ∧ ∀ (k : Nat), 0 < k → (∀ (n : Nat), PhilosophyLean.HegelLogic.InfiniteMath.rest (n + k) = PhilosophyLean.HegelLogic.InfiniteMath.rest n) → 6 ≤ k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (n : Nat), @Eq Nat (PhilosophyLean.HegelLogic.InfiniteMath.rest (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 6)) (PhilosophyLean.HegelLogic.InfiniteMath.rest n)) (∀ (k : Nat), @LT.lt Nat instLTNat 0 k → (∀ (n : Nat), @Eq Nat (PhilosophyLean.HegelLogic.InfiniteMath.rest (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n k)) (PhilosophyLean.HegelLogic.InfiniteMath.rest n)) → @LE.le Nat instLENat 6 k)
~~~

</details>

## S10

`Recheck.WdL.middleDenominator`　[Lean 声明与证明](../checks/WdL.lean#L171) · [原条 1594](../entries/07-WdL.md#1594)

只要中间比的分母为正，交叉相乘的相等就能沿它传递。

**范围**　把零对放在中间时，这个消去步骤失去前提。两端也需正分母才能普遍作分数比较。

~~~text
∀ {p q r : Nat × Nat}, 0 < q.snd → PhilosophyLean.HegelLogic.Quantum.sameRatio p q → PhilosophyLean.HegelLogic.Quantum.sameRatio q r → PhilosophyLean.HegelLogic.Quantum.sameRatio p r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p q r : Prod Nat Nat}, @LT.lt Nat instLTNat 0 (@Prod.snd Nat Nat q) → PhilosophyLean.HegelLogic.Quantum.sameRatio p q → PhilosophyLean.HegelLogic.Quantum.sameRatio q r → PhilosophyLean.HegelLogic.Quantum.sameRatio p r
~~~

</details>

## S11

`Recheck.WdL.sameEndpoints`　[Lean 声明与证明](../checks/WdL.lean#L183) · [原条 1600](../entries/07-WdL.md#1600)

如以同一对端点计算，把中点写作起点加半个增量，则对称差与从起点向前所取的差恒等。

**范围**　两倍中点为 2x+a、2y+b，等式同乘四避免取整。原反例在同一字母下改用了不同端点。

~~~text
∀ (x y a b : Int), let X := 2 * x + a; let Y := 2 * y + b; (X + a) * (Y + b) - (X - a) * (Y - b) = 4 * ((x + a) * (y + b) - x * y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y a b : Int), let X := @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 x) a; let Y := @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 y) b; @Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) X a) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) Y b)) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) X a) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) Y b))) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 4 (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) x a) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) y b)) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) x y)))
~~~

</details>

## S12

`Recheck.WdL.widthBounds`　[Lean 声明与证明](../checks/WdL.lean#L202) · [原条 1585](../entries/07-WdL.md#1585)

对满足 d\>0、x²+y²=8xd 的自然数 x、y、d，有 12xd ≤ x²+y²+36d²，且去分母后的距离平方 x²+y²+36d²−12xd 介于 4d² 与 36d² 之间，含两端。(0,0,1) 和 (8,0,1) 都满足外圆条件，距离平方分别为 36、4。

**范围**　坐标原点向左平移过。Lean 验证去分母后距离平方的双侧界和取到这两个界的点。沿射线的解释与扣去半径的步骤在图解中列出。

~~~text
(∀ (x y d : Nat), Recheck.WdL.outer x y d → 12 * x * d ≤ x * x + y * y + 36 * (d * d) ∧ 4 * (d * d) ≤ Recheck.WdL.distance2 x y d ∧ Recheck.WdL.distance2 x y d ≤ 36 * (d * d)) ∧ Recheck.WdL.outer 0 0 1 ∧ Recheck.WdL.outer 8 0 1 ∧ Recheck.WdL.distance2 0 0 1 = 36 ∧ Recheck.WdL.distance2 8 0 1 = 4
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x y d : Nat), Recheck.WdL.outer x y d → And (@LE.le Nat instLENat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 12 x) d) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) y y)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 36 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d)))) (And (@LE.le Nat instLENat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d)) (Recheck.WdL.distance2 x y d)) (@LE.le Nat instLENat (Recheck.WdL.distance2 x y d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 36 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d))))) (And (Recheck.WdL.outer 0 0 1) (And (Recheck.WdL.outer 8 0 1) (And (@Eq Nat (Recheck.WdL.distance2 0 0 1) 36) (@Eq Nat (Recheck.WdL.distance2 8 0 1) 4))))
~~~

</details>

## S13

`Recheck.WdL.outerFamily`　[Lean 声明与证明](../checks/WdL.lean#L225) · [原条 1585](../entries/07-WdL.md#1585)

任给自然数 n，分母取 n²+1，两个坐标的分子取 8n² 和 8n，便在外圆上，并且到内圆心的距离平方为 4+32/(n²+1)。

**范围**　直接用圆方程，补上原来只检验内圆点到外圆心读数的部分。此族不必走遍圆周。

~~~text
∀ (n : Nat), let d := n * n + 1; let x := 8 * (n * n); let y := 8 * n; Recheck.WdL.outer x y d ∧ Recheck.WdL.distance2 x y d = (4 * d + 32) * d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), let d := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n) 1; let x := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n); let y := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 n; And (Recheck.WdL.outer x y d) (@Eq Nat (Recheck.WdL.distance2 x y d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 d) 32) d))
~~~

</details>

## S14

`Recheck.WdL.separateWidths`　[Lean 声明与证明](../checks/WdL.lean#L253) · [原条 1586](../entries/07-WdL.md#1586)

任意 m 小于 n，第 m 条射线上的间距严格超过某个正有理数，第 n 条不超过同一数。

**范围**　直接给分界值 1+8/(m²+3)，用平方比较。即使只保留从任意序号开始的尾段，仍有无穷多种不同间距。

~~~text
∀ {m n : Nat}, m < n → ∃ (p : Nat), ∃ (q : Nat), 0 < p ∧ 0 < q ∧ Recheck.WdL.widerThan m p q ∧ ¬Recheck.WdL.widerThan n p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {m n : Nat}, @LT.lt Nat instLTNat m n → @Exists Nat fun (p : Nat) => @Exists Nat fun (q : Nat) => And (@LT.lt Nat instLTNat 0 p) (And (@LT.lt Nat instLTNat 0 q) (And (Recheck.WdL.widerThan m p q) (Not (Recheck.WdL.widerThan n p q))))
~~~

</details>

## S15

`Recheck.WdL.widthTest`　[Lean 声明与证明](../checks/WdL.lean#L283) · [原条 1586](../entries/07-WdL.md#1586)

任取自然数 n、p、q，令 d=n²+1。则 (p+q)²d² 严格小于 distance2(8n²,8n,d) 乘 q²，当且仅当判据 widerThan(n,p,q) 成立。

**范围**　按去分母后的不等式比较，q 取零时仍有意义。要把 p/q 当作宽度试值还须 q 为正。

~~~text
∀ (n p q : Nat), let d := n * n + 1; (p + q) * (p + q) * (d * d) < Recheck.WdL.distance2 (8 * (n * n)) (8 * n) d * (q * q) ↔ Recheck.WdL.widerThan n p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n p q : Nat), let d := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n) 1; Iff (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p q)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (Recheck.WdL.distance2 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 n) d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q q))) (Recheck.WdL.widerThan n p q)
~~~

</details>

## S16

`Recheck.WdL.nearNarrowEnd`　[Lean 声明与证明](../checks/WdL.lean#L293) · [原条 1586](../entries/07-WdL.md#1586)

任给自然数 k，都可取 N，使对每一对 N ≤ m \< n，m²+1 和 n²+1 都大于 64k，且有正整数 p、q，使第 m 条射线的间距大于 p/q，第 n 条的间距却不大于它。

**范围**　取 k 为正时，以外圆周端点到 (8,0) 的距离平方小于 1/k 为邻近条件。只断言任意小的这一段内有无穷多种，不声称枚举了连续统。

~~~text
∀ (k : Nat), ∃ (N : Nat), ∀ (m n : Nat), N ≤ m → m < n → 64 * k < m * m + 1 ∧ 64 * k < n * n + 1 ∧ ∃ (p : Nat), ∃ (q : Nat), 0 < p ∧ 0 < q ∧ Recheck.WdL.widerThan m p q ∧ ¬Recheck.WdL.widerThan n p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (k : Nat), @Exists Nat fun (N : Nat) => ∀ (m n : Nat), @LE.le Nat instLENat N m → @LT.lt Nat instLTNat m n → And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 64 k) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m m) 1)) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 64 k) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n) 1)) (@Exists Nat fun (p : Nat) => @Exists Nat fun (q : Nat) => And (@LT.lt Nat instLTNat 0 p) (And (@LT.lt Nat instLTNat 0 q) (And (Recheck.WdL.widerThan m p q) (Not (Recheck.WdL.widerThan n p q))))))
~~~

</details>

## S17

`Recheck.WdL.endDistance`　[Lean 声明与证明](../checks/WdL.lean#L308) · [原条 1586](../entries/07-WdL.md#1586)

任取自然数 n，令 d=n²+1、x=8n²、y=8n，则 x ≤ 8d 且 (8d−x)²+y²=64d。

**范围**　把等式除以 d² 得第 n 点到 (8,0) 的距离平方为 64/(n²+1)。前一不等式保证自然数的减法没有截去负值。

~~~text
∀ (n : Nat), let d := n * n + 1; let x := 8 * (n * n); let y := 8 * n; x ≤ 8 * d ∧ (8 * d - x) * (8 * d - x) + y * y = 64 * d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), let d := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n) 1; let x := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n n); let y := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 n; And (@LE.le Nat instLENat x (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 d)) (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 d) x) (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 d) x)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) y y)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 64 d))
~~~

</details>

## S18

`Recheck.WdL.productBoundary`　[Lean 声明与证明](../checks/WdL.lean#L320) · [原条 1612](../entries/07-WdL.md#1612)

任取自然数 a、b、c、d、k、m。若 c、b、d、k 为正且 acm=kbd，则 a、m 也为正。此时 am 小于 kb 等价于 d 小于 c，am 等于 kb 等价于 c=d，am 大于 kb 等价于 c 小于 d。

**范围**　把第二版的积、极大和零都暂按数值来读。与乘积相等的条件并不要求第二项归零。

~~~text
∀ (a b c d k m : Nat), 0 < c → 0 < b → 0 < d → 0 < k → a * c * m = k * b * d → 0 < a ∧ 0 < m ∧ (a * m < k * b ↔ d < c) ∧ (a * m = k * b ↔ c = d) ∧ (k * b < a * m ↔ c < d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b c d k m : Nat), @LT.lt Nat instLTNat 0 c → @LT.lt Nat instLTNat 0 b → @LT.lt Nat instLTNat 0 d → @LT.lt Nat instLTNat 0 k → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a c) m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k b) d) → And (@LT.lt Nat instLTNat 0 a) (And (@LT.lt Nat instLTNat 0 m) (And (Iff (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k b)) (@LT.lt Nat instLTNat d c)) (And (Iff (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k b)) (@Eq Nat c d)) (Iff (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k b) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a m)) (@LT.lt Nat instLTNat c d)))))
~~~

</details>

## S19

`Recheck.WdL.noProductCeiling`　[Lean 声明与证明](../checks/WdL.lean#L340) · [原条 1615](../entries/07-WdL.md#1615)

对任何正整数积 q 和任意自然数上界 n，一边可取 q(n+2)，另一边取 1/(n+2)，前者同时大于 n 和 q。

**范围**　分母为正，并用交叉相乘检验定积。要以积作上界，必须限制容许的因数。

~~~text
∀ (q n : Nat), 0 < q → ∃ (a : Nat), ∃ (b : Nat), ∃ (c : Nat), ∃ (d : Nat), 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a * c = q * b * d ∧ n * b < a ∧ q * b < a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (q n : Nat), @LT.lt Nat instLTNat 0 q → @Exists Nat fun (a : Nat) => @Exists Nat fun (b : Nat) => @Exists Nat fun (c : Nat) => @Exists Nat fun (d : Nat) => And (@LT.lt Nat instLTNat 0 a) (And (@LT.lt Nat instLTNat 0 b) (And (@LT.lt Nat instLTNat 0 c) (And (@LT.lt Nat instLTNat 0 d) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a c) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q b) d)) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n b) a) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q b) a))))))
~~~

</details>

## S20

`Recheck.WdL.differentRemainders`　[Lean 声明与证明](../checks/WdL.lean#L348) · [原条 1615](../entries/07-WdL.md#1615)

任给正自然数 q。对每个自然数 n，取第一项 q(n+1)/(n+2)，它小于 q，与 q/(n+2) 相加得 q，与 (n+2)/(n+1) 相乘也得 q。这里 n+2 等于 (n+1)+1，对每个给定正分数都有一道界，往后所有 n 的 1/(n+1) 都小于它。

**范围**　两种补足方法对任意正整数 q 可逐项并列。第一项与定和余项的逼近见原检验。

~~~text
∀ (q : Nat), 0 < q → (∀ (n : Nat), q * (n + 1) + q = q * (n + 2) ∧ q * (n + 1) * (n + 2) = q * (n + 2) * (n + 1) ∧ q * (n + 1) * (n + 1) < q * (n + 2) * (n + 1) ∧ n + 2 = n + 1 + 1) ∧ ∀ (e : Nat × Nat), PhilosophyLean.HegelLogic.Quantum.proper e → ∃ (N : Nat), ∀ (n : Nat), N ≤ n → PhilosophyLean.HegelLogic.Quantum.below (1, n + 1) e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (q : Nat), @LT.lt Nat instLTNat 0 q → And (∀ (n : Nat), And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) q) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2))) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) 1))))) (∀ (e : Prod Nat Nat), PhilosophyLean.HegelLogic.Quantum.proper e → @Exists Nat fun (N : Nat) => ∀ (n : Nat), @LE.le Nat instLENat N n → PhilosophyLean.HegelLogic.Quantum.below (@Prod.mk Nat Nat 1 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) e)
~~~

</details>

## S21

`Recheck.WdL.propagateRatio`　[Lean 声明与证明](../checks/WdL.lean#L374) · [原条 1642](../entries/07-WdL.md#1642)

给定两行自然数 f、g，且 g 各列为正。若沿每条允许比较的边保持的判断在所有列都相同，且沿每条边 f 与 g 的比例相同，则任意两列上 f 与 g 的比例相同。

**范围**　固定一列作参照，问其余各列能否给出同一比例。用中间列消去一个正因数。

~~~text
∀ {B : Type} (f g : B → Nat), (∀ (j : B), 0 < g j) → ∀ (R : B → B → Prop), Recheck.WdL.spanning R → (∀ (j l : B), R j l → f j * g l = f l * g j) → ∀ (j l : B), f j * g l = f l * g j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type} (f g : B → Nat), (∀ (j : B), @LT.lt Nat instLTNat 0 (g j)) → ∀ (R : B → B → Prop), @Recheck.WdL.spanning B R → (∀ (j l : B), R j l → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f j) (g l)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f l) (g j))) → ∀ (j l : B), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f j) (g l)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f l) (g j))
~~~

</details>

## S22

`Recheck.WdL.linkedTests`　[Lean 声明与证明](../checks/WdL.lean#L388) · [原条 1642](../entries/07-WdL.md#1642)

表中各格为正。可比较的列对连通，每个这样的列对所能比较的行对也连通。只在这些交叉上作全量交换检验，已经等价于全表有共同的比例。

**范围**　各列对可借不同的行接起来。量词仍要求每个选中交叉对所有满足第一份中和的正用量都有效。

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), 0 < t i j) → ∀ (cols : B → B → Prop) (rows : B → B → A → A → Prop), Recheck.WdL.spanning cols → (∀ (j l : B), cols j l → Recheck.WdL.spanning (rows j l)) → ((∀ (j l : B), cols j l → ∀ (i k : A), rows j l i k → PhilosophyLean.HegelLogic.RealMeasure.exchangeAt t i k j l) ↔ PhilosophyLean.HegelLogic.RealMeasure.commonSeries t)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), @LT.lt Nat instLTNat 0 (t i j)) → ∀ (cols : B → B → Prop) (rows : B → B → A → A → Prop), @Recheck.WdL.spanning B cols → (∀ (j l : B), cols j l → @Recheck.WdL.spanning A (rows j l)) → Iff (∀ (j l : B), cols j l → ∀ (i k : A), rows j l i k → @PhilosophyLean.HegelLogic.RealMeasure.exchangeAt A B t i k j l) (@PhilosophyLean.HegelLogic.RealMeasure.commonSeries A B t)
~~~

</details>

## S23

`Recheck.WdL.exactlyEnough`　[Lean 声明与证明](../checks/WdL.lean#L407) · [原条 1643](../entries/07-WdL.md#1643)

若每个列对一旦入选便比较全部行，那么列的连通性也是必要的。它恰等价于所有两行正表只要通过已选检验便全表成比例。

**范围**　若存在沿边不变却分出两块的判断，取一行为一，另一行在两块取二和三。便得到一张能通过现有检查的反例表。

~~~text
∀ {B : Type} (R : B → B → Prop), Recheck.WdL.spanning R ↔ ∀ (t : Bool → B → Nat), (∀ (i : Bool) (j : B), 0 < t i j) → (∀ (j l : B), R j l → ∀ (i k : Bool), PhilosophyLean.HegelLogic.RealMeasure.exchangeAt t i k j l) → PhilosophyLean.HegelLogic.RealMeasure.commonSeries t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type} (R : B → B → Prop), Iff (@Recheck.WdL.spanning B R) (∀ (t : Bool → B → Nat), (∀ (i : Bool) (j : B), @LT.lt Nat instLTNat 0 (t i j)) → (∀ (j l : B), R j l → ∀ (i k : Bool), @PhilosophyLean.HegelLogic.RealMeasure.exchangeAt Bool B t i k j l) → @PhilosophyLean.HegelLogic.RealMeasure.commonSeries Bool B t)
~~~

</details>

## S24

`Recheck.WdL.oneBalance`　[Lean 声明与证明](../checks/WdL.lean#L427) · [原条 1642](../entries/07-WdL.md#1642)

若系数表各项都是正自然数，则固定任意两行两列，该交叉满足交换的全称条件，当且仅当能找到同一对正自然数用量，使两行各自配平。

**范围**　用同一格值乘任意份数，另用精确相等而无舍入，才可由一次配平推广。没有从一次有误差的读数推出普遍性。

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), 0 < t i j) → ∀ (i k : A) (j l : B), PhilosophyLean.HegelLogic.RealMeasure.exchangeAt t i k j l ↔ ∃ (u : Nat), ∃ (v : Nat), 0 < u ∧ 0 < v ∧ t i j * u = t i l * v ∧ t k l * v = t k j * u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), @LT.lt Nat instLTNat 0 (t i j)) → ∀ (i k : A) (j l : B), Iff (@PhilosophyLean.HegelLogic.RealMeasure.exchangeAt A B t i k j l) (@Exists Nat fun (u : Nat) => @Exists Nat fun (v : Nat) => And (@LT.lt Nat instLTNat 0 u) (And (@LT.lt Nat instLTNat 0 v) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t i j) u) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t i l) v)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t k l) v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t k j) u)))))
~~~

</details>

## S25

`Recheck.WdL.spanningChains`　[Lean 声明与证明](../checks/WdL.lean#L448) · [原条 1643](../entries/07-WdL.md#1643)

一切沿可比对保持的判断处处一致，恰在从任一点都可以正向或反向沿这些对走有限步到任一点时。

**范围**　把表的覆盖条件落实为能否接出比较链。单独一点用零步。

~~~text
∀ {B : Type} (R : B → B → Prop), Recheck.WdL.spanning R ↔ ∀ (x y : B), Recheck.WdL.Chain R x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type} (R : B → B → Prop), Iff (@Recheck.WdL.spanning B R) (∀ (x y : B), @Recheck.WdL.Chain B R x y)
~~~

</details>

## S26

`Recheck.WdL.reversedPair`　[Lean 声明与证明](../checks/WdL.lean#L462) · [原条 1642](../entries/07-WdL.md#1642)

在给定的正数表内，同一交叉把两列颠倒来验，与原来的检验等价。

**范围**　只交换正份数的次序。费舍尔还有一个经验性的主张，反过来作比较总是可行。这个等价式没有断定可行性。

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), 0 < t i j) → ∀ (i k : A) (j l : B), PhilosophyLean.HegelLogic.RealMeasure.exchangeAt t i k j l ↔ PhilosophyLean.HegelLogic.RealMeasure.exchangeAt t i k l j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), @LT.lt Nat instLTNat 0 (t i j)) → ∀ (i k : A) (j l : B), Iff (@PhilosophyLean.HegelLogic.RealMeasure.exchangeAt A B t i k j l) (@PhilosophyLean.HegelLogic.RealMeasure.exchangeAt A B t i k l j)
~~~

</details>

## S27

`Recheck.WdL.twoLists`　[Lean 声明与证明](../checks/WdL.lean#L469) · [原条 1639](../entries/07-WdL.md#1639)

有基准行列的正整数表处处成比例，恰在可以给每行一个正数、每列一个正数和一个公共正倍数，让每格乘该倍数等于相应行列两数相乘时。

**范围**　两串数可同时带有单位选择，表示不保证唯一。由两串数重算出来的表依构造便满足比例，不能拿来独立证实规则。

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), 0 < t i j) → A → B → (PhilosophyLean.HegelLogic.RealMeasure.commonSeries t ↔ ∃ (r : A → Nat), ∃ (c : B → Nat), ∃ (m : Nat), 0 < m ∧ (∀ (i : A), 0 < r i) ∧ (∀ (j : B), 0 < c j) ∧ ∀ (i : A) (j : B), t i j * m = r i * c j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), @LT.lt Nat instLTNat 0 (t i j)) → A → B → Iff (@PhilosophyLean.HegelLogic.RealMeasure.commonSeries A B t) (@Exists (A → Nat) fun (r : A → Nat) => @Exists (B → Nat) fun (c : B → Nat) => @Exists Nat fun (m : Nat) => And (@LT.lt Nat instLTNat 0 m) (And (∀ (i : A), @LT.lt Nat instLTNat 0 (r i)) (And (∀ (j : B), @LT.lt Nat instLTNat 0 (c j)) (∀ (i : A) (j : B), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t i j) m) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (r i) (c j))))))
~~~

</details>

## S28

`Recheck.WdL.fourthEntry`　[Lean 声明与证明](../checks/WdL.lean#L486) · [原条 1642](../entries/07-WdL.md#1642)

任给正自然数 a、b、c，(bc,a) 表示正比。自然数对 (d,e) 与它等比当且仅当 ad=bce。存在自然数 d 使 ad=bc，当且仅当 a 整除 bc，且任意两个满足此式的自然数都相等。

**范围**　表的排列为第一行 a、b，第二行 c、所求。交叉相乘使分数和任意同值表示都能检验。

~~~text
∀ (a b c : Nat), 0 < a → 0 < b → 0 < c → PhilosophyLean.HegelLogic.Quantum.proper (b * c, a) ∧ (∀ (d e : Nat), PhilosophyLean.HegelLogic.Quantum.sameRatio (d, e) (b * c, a) ↔ a * d = b * c * e) ∧ ((∃ (d : Nat), a * d = b * c) ↔ a ∣ b * c) ∧ ∀ (d f : Nat), a * d = b * c → a * f = b * c → d = f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b c : Nat), @LT.lt Nat instLTNat 0 a → @LT.lt Nat instLTNat 0 b → @LT.lt Nat instLTNat 0 c → And (PhilosophyLean.HegelLogic.Quantum.proper (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c) a)) (And (∀ (d e : Nat), Iff (PhilosophyLean.HegelLogic.Quantum.sameRatio (@Prod.mk Nat Nat d e) (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c) a)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c) e))) (And (Iff (@Exists Nat fun (d : Nat) => @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c)) (@Dvd.dvd Nat Nat.instDvd a (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c))) (∀ (d f : Nat), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c) → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a f) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c) → @Eq Nat d f)))
~~~

</details>

## S29

`Recheck.WdL.entriesDiffer`　[Lean 声明与证明](../checks/WdL.lean#L501) · [原条 1639](../entries/07-WdL.md#1639)

碱列八项，德本和法本的酸列各十三项，三列各项皆为正。两份酸列前十一项相同，第十二项德本为 1583、法本为 1683，其余项相同。

**范围**　这里验证的是抄入的数字。两处字形和栏题须另查影印。没有把两版本中的一个指定为正确测量。

~~~text
Recheck.WdL.baseColumn.length = 8 ∧ Recheck.WdL.germanColumn.length = 13 ∧ Recheck.WdL.frenchColumn.length = 13 ∧ ((Recheck.WdL.baseColumn ++ Recheck.WdL.germanColumn ++ Recheck.WdL.frenchColumn).all fun (x : Nat) => decide (0 < x)) = true ∧ List.take 11 Recheck.WdL.germanColumn = List.take 11 Recheck.WdL.frenchColumn ∧ List.drop 12 Recheck.WdL.germanColumn = List.drop 12 Recheck.WdL.frenchColumn ∧ Recheck.WdL.germanColumn.get? 11 = some 1583 ∧ Recheck.WdL.frenchColumn.get? 11 = some 1683
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq Nat (@List.length Nat Recheck.WdL.baseColumn) 8) (And (@Eq Nat (@List.length Nat Recheck.WdL.germanColumn) 13) (And (@Eq Nat (@List.length Nat Recheck.WdL.frenchColumn) 13) (And (@Eq Bool (@List.all Nat (@HAppend.hAppend (List Nat) (List Nat) (List Nat) (@instHAppendOfAppend (List Nat) (@List.instAppend Nat)) (@HAppend.hAppend (List Nat) (List Nat) (List Nat) (@instHAppendOfAppend (List Nat) (@List.instAppend Nat)) Recheck.WdL.baseColumn Recheck.WdL.germanColumn) Recheck.WdL.frenchColumn) fun (x : Nat) => @decide (@LT.lt Nat instLTNat 0 x) (Nat.decLt 0 x)) true) (And (@Eq (List Nat) (@List.take Nat 11 Recheck.WdL.germanColumn) (@List.take Nat 11 Recheck.WdL.frenchColumn)) (And (@Eq (List Nat) (@List.drop Nat 12 Recheck.WdL.germanColumn) (@List.drop Nat 12 Recheck.WdL.frenchColumn)) (And (@Eq (Option Nat) (@List.get? Nat Recheck.WdL.germanColumn 11) (@some Nat 1583)) (@Eq (Option Nat) (@List.get? Nat Recheck.WdL.frenchColumn 11) (@some Nat 1683))))))))
~~~

</details>

## S30

`Recheck.WdL.columnRatio`　[Lean 声明与证明](../checks/WdL.lean#L510) · [原条 1639](../entries/07-WdL.md#1639)

对任意正自然数 a、b、c、d，(ad)/(ba) 和 (cd)/(bc) 都是正比，二者相等，且前一个等于 d/b。

**范围**　把两个正分数相除写成分子分母交叉相乘。比为 d 比 b，次序与表中选出的 b、d 相反。

~~~text
∀ (a b c d : Nat), 0 < a → 0 < b → 0 < c → 0 < d → PhilosophyLean.HegelLogic.Quantum.proper (a * d, b * a) ∧ PhilosophyLean.HegelLogic.Quantum.proper (c * d, b * c) ∧ PhilosophyLean.HegelLogic.Quantum.sameRatio (a * d, b * a) (c * d, b * c) ∧ PhilosophyLean.HegelLogic.Quantum.sameRatio (a * d, b * a) (d, b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b c d : Nat), @LT.lt Nat instLTNat 0 a → @LT.lt Nat instLTNat 0 b → @LT.lt Nat instLTNat 0 c → @LT.lt Nat instLTNat 0 d → And (PhilosophyLean.HegelLogic.Quantum.proper (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b a))) (And (PhilosophyLean.HegelLogic.Quantum.proper (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c))) (And (PhilosophyLean.HegelLogic.Quantum.sameRatio (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b a)) (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c))) (PhilosophyLean.HegelLogic.Quantum.sameRatio (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b a)) (@Prod.mk Nat Nat d b))))
~~~

</details>

## S31

`Recheck.WdL.sameCheckDistinctReadings`　[Lean 声明与证明](../checks/WdL.lean#L518) · [原条 1639](../entries/07-WdL.md#1639)

两个版本都能给出 859 比 1605。逐格比较时，任何正的碱列数为分母，1583 与 1683 所给的值都不同，法文本的读数较大。

**范围**　校勘可以检出一项数值差异，内部同比例检验并不检测这种变化。

~~~text
(∀ (n : Nat), n = 1583 ∨ n = 1683 → PhilosophyLean.HegelLogic.Quantum.sameRatio (n * 859, 1605 * n) (859, 1605)) ∧ ∀ (b : Nat), 0 < b → PhilosophyLean.HegelLogic.Quantum.below (1583, b) (1683, b) ∧ ¬PhilosophyLean.HegelLogic.Quantum.sameRatio (1583, b) (1683, b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (n : Nat), Or (@Eq Nat n 1583) (@Eq Nat n 1683) → PhilosophyLean.HegelLogic.Quantum.sameRatio (@Prod.mk Nat Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) n 859) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 1605 n)) (@Prod.mk Nat Nat 859 1605)) (∀ (b : Nat), @LT.lt Nat instLTNat 0 b → And (PhilosophyLean.HegelLogic.Quantum.below (@Prod.mk Nat Nat 1583 b) (@Prod.mk Nat Nat 1683 b)) (Not (PhilosophyLean.HegelLogic.Quantum.sameRatio (@Prod.mk Nat Nat 1583 b) (@Prod.mk Nat Nat 1683 b))))
~~~

</details>

## S32

`Recheck.WdL.otherEndpoint`　[Lean 声明与证明](../checks/WdL.lean#L529) · [原条 1683](../entries/07-WdL.md#1683)

若 p 恰由经 r 通到 q 的项组成，q 恰由 p 经 r 通到的项组成，且两类相斥，则对每个属于 q 的 y，都有异于 y 的 x 属于 p 且 r(x,y) 成立。

**范围**　用定义的另一半，保留有向次序，不要求关系可以倒转。

~~~text
∀ {X : Type} {r : X → X → Prop} {p q : X → Prop}, PhilosophyLean.HegelLogic.Relational r p q → PhilosophyLean.HegelLogic.Excludes p q → ∀ (y : X), q y → ∃ (x : X), p x ∧ x ≠ y ∧ r x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} {r : X → X → Prop} {p q : X → Prop}, @PhilosophyLean.HegelLogic.Relational X r p q → @PhilosophyLean.HegelLogic.Excludes X p q → ∀ (y : X), q y → @Exists X fun (x : X) => And (p x) (And (@Ne X x y) (r x y))
~~~

</details>

## S33

`Recheck.WdL.selectedLinks`　[Lean 声明与证明](../checks/WdL.lean#L536) · [原条 1683](../entries/07-WdL.md#1683)

两端各由与另一端相联来规定，恰在所取第一端都有出边、第二端都有入边，并且沿每条边，起点入选第一端与终点入选第二端等价。

**范围**　这样写能看清，定义没有要求每一条边的两端都入选。

~~~text
∀ {X : Type} (r : X → X → Prop) (p q : X → Prop), PhilosophyLean.HegelLogic.Relational r p q ↔ (∀ (x : X), p x → ∃ (y : X), r x y) ∧ (∀ (y : X), q y → ∃ (x : X), r x y) ∧ ∀ (x y : X), r x y → (p x ↔ q y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (p q : X → Prop), Iff (@PhilosophyLean.HegelLogic.Relational X r p q) (And (∀ (x : X), p x → @Exists X fun (y : X) => r x y) (And (∀ (y : X), q y → @Exists X fun (x : X) => r x y) (∀ (x y : X), r x y → Iff (p x) (q y))))
~~~

</details>

## S34

`Recheck.WdL.someFamilies`　[Lean 声明与证明](../checks/WdL.lean#L555) · [原条 1684](../entries/07-WdL.md#1684)

还可以固定全部配对，改变两端入选的范围。每个编号从左端指向同号的右端，任意选一批编号，两端同时只取它们，定义与相斥都成立。

**范围**　既可取一个编号也可全取，甚至可全不取。要由给定关系唯一取回两端，还需说明应收进全部端点或有其他选择条件。

~~~text
∀ {X : Type} (take : X → Prop), let r := fun (x y : X × Bool) => x.snd = false ∧ y.snd = true ∧ x.fst = y.fst; let p := fun (x : X × Bool) => x.snd = false ∧ take x.fst; let q := fun (y : X × Bool) => y.snd = true ∧ take y.fst; PhilosophyLean.HegelLogic.Relational r p q ∧ PhilosophyLean.HegelLogic.Excludes p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (take : X → Prop), let r := fun (x y : Prod X Bool) => And (@Eq Bool (@Prod.snd X Bool x) false) (And (@Eq Bool (@Prod.snd X Bool y) true) (@Eq X (@Prod.fst X Bool x) (@Prod.fst X Bool y))); let p := fun (x : Prod X Bool) => And (@Eq Bool (@Prod.snd X Bool x) false) (take (@Prod.fst X Bool x)); let q := fun (y : Prod X Bool) => And (@Eq Bool (@Prod.snd X Bool y) true) (take (@Prod.fst X Bool y)); And (@PhilosophyLean.HegelLogic.Relational (Prod X Bool) r p q) (@PhilosophyLean.HegelLogic.Excludes (Prod X Bool) p q)
~~~

</details>

## S35

`Recheck.WdL.noFailure`　[Lean 声明与证明](../checks/WdL.lean#L571) · [原条 1709](../entries/07-WdL.md#1709)

若手段满足四个既定条件，则每个合格起点至少有一条两步路，并且从那里出发的每一条两步路都达标。

**范围**　原命题只陈述一条成功路，实际前提还排除了所列关系内的一切失败路。若要讨论工具误用，需要放松后两段中的全称条件。

~~~text
∀ {X : Type} {r s : X → X → Prop} {p m g : X → Prop}, PhilosophyLean.HegelLogic.Means r s p m g → ∀ (x : X), p x → (∃ (z : X), PhilosophyLean.HegelLogic.Through r s x z) ∧ ∀ (z : X), PhilosophyLean.HegelLogic.Through r s x z → g z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} {r s : X → X → Prop} {p m g : X → Prop}, @PhilosophyLean.HegelLogic.Means X r s p m g → ∀ (x : X), p x → And (@Exists X fun (z : X) => @PhilosophyLean.HegelLogic.Through X X X r s x z) (∀ (z : X), @PhilosophyLean.HegelLogic.Through X X X r s x z → g z)
~~~

</details>

## S36

`Recheck.WdL.fallibleUse`　[Lean 声明与证明](../checks/WdL.lean#L578) · [原条 1709](../entries/07-WdL.md#1709)

在两个值上可选取两步关系及起点、合用中项和目标条件，使每个起点都能迈出第一步，所得中项都合用，每个合用中项都能继续。每个起点都有一条经合用中项到目标的路，却有一个起点能经同一个合用中项既到达目标又走到目标之外，因而不满足手段的全部条件。

**范围**　即使两条路径取同一中项、每个中项都能行动也如此。成功与不成功只在末项分开。

~~~text
∃ (r : Bool → Bool → Prop), ∃ (s : Bool → Bool → Prop), ∃ (p : Bool → Prop), ∃ (m : Bool → Prop), ∃ (g : Bool → Prop), PhilosophyLean.HegelLogic.Enabled r p ∧ PhilosophyLean.HegelLogic.Carries r p m ∧ PhilosophyLean.HegelLogic.Enabled s m ∧ (∀ (x : Bool), p x → ∃ (y : Bool), ∃ (z : Bool), r x y ∧ m y ∧ s y z ∧ g z) ∧ (∃ (x : Bool), ∃ (y : Bool), ∃ (z : Bool), ∃ (u : Bool), p x ∧ r x y ∧ m y ∧ s y z ∧ s y u ∧ g z ∧ ¬g u) ∧ ¬PhilosophyLean.HegelLogic.Means r s p m g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (r : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (s : Bool → Bool → Prop) => @Exists (Bool → Prop) fun (p : Bool → Prop) => @Exists (Bool → Prop) fun (m : Bool → Prop) => @Exists (Bool → Prop) fun (g : Bool → Prop) => And (@PhilosophyLean.HegelLogic.Enabled Bool r p) (And (@PhilosophyLean.HegelLogic.Carries Bool r p m) (And (@PhilosophyLean.HegelLogic.Enabled Bool s m) (And (∀ (x : Bool), p x → @Exists Bool fun (y : Bool) => @Exists Bool fun (z : Bool) => And (r x y) (And (m y) (And (s y z) (g z)))) (And (@Exists Bool fun (x : Bool) => @Exists Bool fun (y : Bool) => @Exists Bool fun (z : Bool) => @Exists Bool fun (u : Bool) => And (p x) (And (r x y) (And (m y) (And (s y z) (And (s y u) (And (g z) (Not (g u)))))))) (Not (@PhilosophyLean.HegelLogic.Means Bool r s p m g))))))
~~~

</details>

## S37

`Recheck.WdL.standstill`　[Lean 声明与证明](../checks/WdL.lean#L591) · [原条 1710](../entries/07-WdL.md#1710)

满足原手段条件且以原规定为目标，所有从合格处开始的有限路径都在合格处结束。即便每次只在原地停留，所有先决条件也能成立。

**范围**　任意轮数的可继续性及其对全部路径的保证都不充分刻画生物繁殖。末句单列静止模型。

~~~text
∀ {X : Type} {r s : X → X → Prop} {p m : X → Prop}, PhilosophyLean.HegelLogic.Means r s p m p → (∀ (n : Nat) (x y : X), p x → PhilosophyLean.HegelLogic.Rounds (PhilosophyLean.HegelLogic.Through r s) n x y → p y) ∧ PhilosophyLean.HegelLogic.Means Eq Eq p p p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} {r s : X → X → Prop} {p m : X → Prop}, @PhilosophyLean.HegelLogic.Means X r s p m p → And (∀ (n : Nat) (x y : X), p x → @PhilosophyLean.HegelLogic.Rounds X (@PhilosophyLean.HegelLogic.Through X X X r s) n x y → p y) (@PhilosophyLean.HegelLogic.Means X (@Eq X) (@Eq X) p p p)
~~~

</details>

## S38

`Recheck.WdL.countedWear`　[Lean 声明与证明](../checks/WdL.lean#L609) · [原条 1710](../entries/07-WdL.md#1710)

把工具尚可使用的次数记在状态中。一次使用耗去一次机会，则经过 n 次由 a 到 b，恰须 a 等于 b 加 n。

**范围**　把耗损作等量计数，既无维修也未换新。这个额外假设只用于检查使用后仍留下工具与可无限再用的区别。

~~~text
∀ (n a b : Nat), PhilosophyLean.HegelLogic.Rounds Recheck.WdL.useOnce n a b ↔ a = b + n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n a b : Nat), Iff (@PhilosophyLean.HegelLogic.Rounds Nat Recheck.WdL.useOnce n a b) (@Eq Nat a (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) b n))
~~~

</details>

## S39

`Recheck.WdL.laterExhaustion`　[Lean 声明与证明](../checks/WdL.lean#L623) · [原条 1710](../entries/07-WdL.md#1710)

即使一件工具起初能用多次，第一次用完还可再用，末一次也可成功，沿这条使用关系却不能再走一步。

**范围**　列出仍能继续和最后停下的两个具体场合。若加上修复或更换，须另给相应关系。

~~~text
∀ (a : Nat), 1 < a → (∃ (b : Nat), ∃ (c : Nat), Recheck.WdL.useOnce a b ∧ Recheck.WdL.useOnce b c) ∧ PhilosophyLean.HegelLogic.Rounds Recheck.WdL.useOnce a a 0 ∧ ¬∃ (c : Nat), PhilosophyLean.HegelLogic.Rounds Recheck.WdL.useOnce (a + 1) a c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a : Nat), @LT.lt Nat instLTNat 1 a → And (@Exists Nat fun (b : Nat) => @Exists Nat fun (c : Nat) => And (Recheck.WdL.useOnce a b) (Recheck.WdL.useOnce b c)) (And (@PhilosophyLean.HegelLogic.Rounds Nat Recheck.WdL.useOnce a a 0) (Not (@Exists Nat fun (c : Nat) => @PhilosophyLean.HegelLogic.Rounds Nat Recheck.WdL.useOnce (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a 1) a c)))
~~~

</details>

## S40

`Recheck.WdL.properSome`　[Lean 声明与证明](../checks/WdL.lean#L633) · [原条 1742](../entries/07-WdL.md#1742)

仍把「人」限定在原来的论域内。既有幸福者又有不幸福者，恰等于有人幸福且并非人人都幸福。

**范围**　从「并非人人」得到一人不幸福用经典反证。已有一位幸福者并不能承担这一步。两式都不把人以外的项算作反例。

~~~text
∀ {X : Type} (person happy : X → Prop), ((∃ (x : X), person x ∧ happy x) ∧ ∃ (y : X), person y ∧ ¬happy y) ↔ (∃ (x : X), person x ∧ happy x) ∧ ¬∀ (y : X), person y → happy y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (person happy : X → Prop), Iff (And (@Exists X fun (x : X) => And (person x) (happy x)) (@Exists X fun (y : X) => And (person y) (Not (happy y)))) (And (@Exists X fun (x : X) => And (person x) (happy x)) (Not (∀ (y : X), person y → happy y)))
~~~

</details>

## S41

`Recheck.WdL.twoSubjects`　[Lean 声明与证明](../checks/WdL.lean#L644) · [原条 1742](../entries/07-WdL.md#1742)

给定一位幸福者，存在一位不幸福的人恰在能够列出他和另一位有别于他的、不幸福的人时。

**范围**　对两位不作大小、比例和人数多寡的要求。幸福之外的谓词没有被赋给第二个人。

~~~text
∀ {X : Type} (person happy : X → Prop) (x : X), person x → happy x → ((∃ (y : X), person y ∧ ¬happy y) ↔ ∃ (y : X), x ≠ y ∧ person x ∧ person y ∧ happy x ∧ ¬happy y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (person happy : X → Prop) (x : X), person x → happy x → Iff (@Exists X fun (y : X) => And (person y) (Not (happy y))) (@Exists X fun (y : X) => And (@Ne X x y) (And (person x) (And (person y) (And (happy x) (Not (happy y))))))
~~~

</details>

## S42

`Recheck.WdL.qualification`　[Lean 声明与证明](../checks/WdL.lean#L651) · [原条 1749](../entries/07-WdL.md#1749)

若小类全在人中，另一类与小类不交，则属于小类等价于是人且在小类中。对后一类逐项由不属「在小类中的人」推得不是人，当且仅当后一类本已与人不交。

**范围**　删去谓词内的范围条件，需要把待证的排除加到前提中。第一项还检查了原来的限定谓词确实等于小类。

~~~text
∀ {X : Type} (group person other : X → Prop), (∀ (x : X), group x → person x) → (∀ (x : X), other x → ¬group x) → (∀ (x : X), group x ↔ person x ∧ group x) ∧ ((∀ (x : X), other x → ¬(person x ∧ group x) → ¬person x) ↔ ∀ (x : X), other x → ¬person x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (group person other : X → Prop), (∀ (x : X), group x → person x) → (∀ (x : X), other x → Not (group x)) → And (∀ (x : X), Iff (group x) (And (person x) (group x))) (Iff (∀ (x : X), other x → Not (And (person x) (group x)) → Not (person x)) (∀ (x : X), other x → Not (person x)))
~~~

</details>

## S43

`Recheck.WdL.firstMissing`　[Lean 声明与证明](../checks/WdL.lean#L660) · [原条 1742](../entries/07-WdL.md#1742)

人按零起编号排好，每人是否符合都可判定。若前 n 位并非人人都符合，就能找到在这 n 人中第一位不符合者。

**范围**　归纳检查到每一个编号，只用给出的可判定性，没有对无限人群作穷举。

~~~text
∀ (p : Nat → Prop) [inst : DecidablePred p] (n : Nat), (¬∀ (i : Nat), i < n → p i) → ∃ (k : Nat), k < n ∧ ¬p k ∧ ∀ (j : Nat), j < k → p j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Nat → Prop) [inst : @DecidablePred Nat p] (n : Nat), Not (∀ (i : Nat), @LT.lt Nat instLTNat i n → p i) → @Exists Nat fun (k : Nat) => And (@LT.lt Nat instLTNat k n) (And (Not (p k)) (∀ (j : Nat), @LT.lt Nat instLTNat j k → p j))
~~~

</details>

## S44

`Recheck.WdL.strengthOfWitness`　[Lean 声明与证明](../checks/WdL.lean#L681) · [原条 1742](../entries/07-WdL.md#1742)

若对任意两项的任意谓词都可由否定全称举出反例，就能对任一命题给出「其否定或其双重否定」。

**范围**　取第一项为该命题、第二项为其否定。这一步只说明不加判定条件的取见证规则已有怎样的逻辑强度。

~~~text
(∀ (p : Bool → Prop), (¬∀ (i : Bool), p i) → ∃ (j : Bool), ¬p j) → ∀ (q : Prop), ¬q ∨ ¬¬q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
(∀ (p : Bool → Prop), Not (∀ (i : Bool), p i) → @Exists Bool fun (j : Bool) => Not (p j)) → ∀ (q : Prop), Or (Not q) (Not (Not q))
~~~

</details>

## S45

`Recheck.WdL.arbitraryLengths`　[Lean 声明与证明](../checks/WdL.lean#L699) · [原条 1781](../entries/07-WdL.md#1781)

每种有限长度都有实例，却有一个走一步即可到达、此后无路可走的终点。

**范围**　这张图反驳「每个可达点都可再走」是任意长路径的必要条件。初次选择每次可不同。

~~~text
(∀ (n : Nat), ∃ (y : Option Nat), PhilosophyLean.HegelLogic.Rounds Recheck.WdL.countdown n none y ∧ PhilosophyLean.HegelLogic.Mediation.Arises Recheck.WdL.countdown none y) ∧ ∃ (y : Option Nat), PhilosophyLean.HegelLogic.Mediation.Arises Recheck.WdL.countdown none y ∧ ¬∃ (z : Option Nat), Recheck.WdL.countdown y z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (n : Nat), @Exists (Option Nat) fun (y : Option Nat) => And (@PhilosophyLean.HegelLogic.Rounds (Option Nat) Recheck.WdL.countdown n (@none Nat) y) (@PhilosophyLean.HegelLogic.Mediation.Arises (Option Nat) Recheck.WdL.countdown (@none Nat) y)) (@Exists (Option Nat) fun (y : Option Nat) => And (@PhilosophyLean.HegelLogic.Mediation.Arises (Option Nat) Recheck.WdL.countdown (@none Nat) y) (Not (@Exists (Option Nat) fun (z : Option Nat) => Recheck.WdL.countdown y z)))
~~~

</details>

## S46

`Recheck.WdL.noEndlessRoute`　[Lean 声明与证明](../checks/WdL.lean#L718) · [原条 1781](../entries/07-WdL.md#1781)

同一倒数图上没有从起点出发的无穷路径。

**范围**　第一次选出的数已经给了这一条路的上界。任给长度再选一路，同先选定一路再走任给长度，次序不同。

~~~text
¬∃ (f : Nat → Option Nat), f 0 = none ∧ ∀ (n : Nat), Recheck.WdL.countdown (f n) (f (n + 1))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@Exists (Nat → Option Nat) fun (f : Nat → Option Nat) => And (@Eq (Option Nat) (f 0) (@none Nat)) (∀ (n : Nat), Recheck.WdL.countdown (f n) (f (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))))
~~~

</details>

## S47

`Recheck.WdL.restartEverywhere`　[Lean 声明与证明](../checks/WdL.lean#L744) · [原条 1781](../entries/07-WdL.md#1781)

若每个可达状态都准许再走一步，借助选择，可从任何可达状态选定一条能一直走下去的路。反过来，这样的路在每个可达状态都有，自然也各有第一步。

**范围**　这才是与原前提等强的一种表述。无穷路的构造用经典选择，未给出计算下一步的算法。

~~~text
∀ {X : Type} (r : X → X → Prop) (x : X), (∀ (y : X), PhilosophyLean.HegelLogic.Mediation.Arises r x y → ∃ (z : X), r y z) ↔ ∀ (y : X), PhilosophyLean.HegelLogic.Mediation.Arises r x y → ∃ (f : Nat → X), f 0 = y ∧ (∀ (n : Nat), PhilosophyLean.HegelLogic.Mediation.Arises r x (f n)) ∧ ∀ (n : Nat), r (f n) (f (n + 1))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (x : X), Iff (∀ (y : X), @PhilosophyLean.HegelLogic.Mediation.Arises X r x y → @Exists X fun (z : X) => r y z) (∀ (y : X), @PhilosophyLean.HegelLogic.Mediation.Arises X r x y → @Exists (Nat → X) fun (f : Nat → X) => And (@Eq X (f 0) y) (And (∀ (n : Nat), @PhilosophyLean.HegelLogic.Mediation.Arises X r x (f n)) (∀ (n : Nat), r (f n) (f (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)))))
~~~

</details>

## S48

`Recheck.WdL.constantAtDoubleRoot`　[Lean 声明与证明](../checks/WdL.lean#L767)

给定整数 a、b、x，设 2x−a＝0。此时 x²＝ax＋b 等价于 b＝−x²。若 b＝−x²，则对每个整数 t，t²＝at＋b 当且仅当 t＝x。

**范围**　导式的零点先给定。这里只求这一类整系数二次方程的整数根。

~~~text
∀ (a b x : Int), 2 * x - a = 0 → (x * x = a * x + b ↔ b = -(x * x)) ∧ (b = -(x * x) → ∀ (t : Int), t * t = a * t + b ↔ t = x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b x : Int), @Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 x) a) 0 → And (Iff (@Eq Int (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) x x) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) a x) b)) (@Eq Int b (@Neg.neg Int Int.instNegInt (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) x x)))) (@Eq Int b (@Neg.neg Int Int.instNegInt (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) x x)) → ∀ (t : Int), Iff (@Eq Int (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) t t) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) a t) b)) (@Eq Int t x))
~~~

</details>

## S49

`Recheck.WdL.constantExample`　[Lean 声明与证明](../checks/WdL.lean#L786)

对每个整数 t，t²＝6t−9 恰当 t＝3，t²＝6t−8 恰当 t＝2 或 t＝4。2×3−6＝0，3² 却不等于 6×3−8。

**范围**　按《逻辑学》A646 论省去常数所补算的数值。两式在左边减右边后都有导式 2t−6。

~~~text
(∀ (t : Int), t * t = 6 * t - 9 ↔ t = 3) ∧ (∀ (t : Int), t * t = 6 * t - 8 ↔ t = 2 ∨ t = 4) ∧ 2 * 3 - 6 = 0 ∧ 3 * 3 ≠ 6 * 3 - 8
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (t : Int), Iff (@Eq Int (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) t t) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 6 t) 9)) (@Eq Int t 3)) (And (∀ (t : Int), Iff (@Eq Int (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) t t) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 6 t) 8)) (Or (@Eq Int t 2) (@Eq Int t 4))) (And (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 3) 6) 0) (@Ne Int (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 3 3) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 6 3) 8))))
~~~

</details>
