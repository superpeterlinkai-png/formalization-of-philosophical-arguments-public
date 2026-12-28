# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　WdL

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/WdL.lean)

## S1

`Recheck.WdL.theOppositeIncludedInTheRicherConcept`　[Lean 声明与证明](../checks/WdL.lean#L10) · [原条 1446](../entries/07-WdL.md#1446)

若规定的否定含有所否定的规定及其对立面，而原先的规定尚不包含这一对立面，就有一项规定只在较丰富的结果中作为环节出现。

**范围**　第 25 页说新概念比先前的多出其否定或对立面。这里把多出解释为从前尚未列作环节。

~~~text
∀ {X : Type} (contains : X → X → Prop) (first opposite result : X), contains result first → contains result opposite → ¬contains first opposite → contains result first ∧ result ≠ first ∧ ∃ (d : X), contains result d ∧ ¬contains first d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (contains : X → X → Prop) (first opposite result : X), contains result first → contains result opposite → Not (contains first opposite) → And (contains result first) (And (@Ne X result first) (@Exists X fun (d : X) => And (contains result d) (Not (contains first d))))
~~~

</details>

## S2

`Recheck.WdL.vanishingInTheOther`　[Lean 声明与证明](../checks/WdL.lean#L18) · [原条 1452](../entries/07-WdL.md#1452)

给定纯有与纯无彼此有别，各自都没有规定，又都已消逝在对方之中。从任一项出发，都有一个与它有别的对方，它已消逝在其中，双方的内容同样空无规定。

**范围**　第 44 页分别给出双方的无规定性和彼此消逝。证明从两句共同出发，保留「对方」所含的区别。

~~~text
∀ {X F : Type} (v : X → F → Prop) (vanishesIn : X → X → Prop) (being nothing : X), being ≠ nothing → PhilosophyLean.HegelLogic.EmptyContent (v being) → PhilosophyLean.HegelLogic.EmptyContent (v nothing) → vanishesIn being nothing → vanishesIn nothing being → ∀ (x : X), x = being ∨ x = nothing → ∃ (y : X), x ≠ y ∧ vanishesIn x y ∧ PhilosophyLean.HegelLogic.EmptyContent (v y) ∧ PhilosophyLean.HegelLogic.SameContent (v x) (v y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (v : X → F → Prop) (vanishesIn : X → X → Prop) (being nothing : X), @Ne X being nothing → @PhilosophyLean.HegelLogic.EmptyContent F (v being) → @PhilosophyLean.HegelLogic.EmptyContent F (v nothing) → vanishesIn being nothing → vanishesIn nothing being → ∀ (x : X), Or (@Eq X x being) (@Eq X x nothing) → @Exists X fun (y : X) => And (@Ne X x y) (And (vanishesIn x y) (And (@PhilosophyLean.HegelLogic.EmptyContent F (v y)) (@PhilosophyLean.HegelLogic.SameContent F (v x) (v y))))
~~~

</details>

## S3

`Recheck.WdL.immediacyOfTheUnity`　[Lean 声明与证明](../checks/WdL.lean#L30) · [原条 1469](../entries/07-WdL.md#1469)

若扬弃使环节失去其原有的直接性而保存它，有、无又一同被扬弃，且所得的统一本身具有直接性，则这一统一既有直接性，又保存两个环节，而两环节各自原有的独立直接性都已失去。

**范围**　按第 57 页末和第 58 页附注，把结果的直接性系于统一，把曾经独立的直接性系于各个环节。

~~~text
∀ {X : Type} (keptIn sublatedIn : X → X → Prop) (immediateOnItsOwn immediateUnity : X → Prop) (being nothing result : X), (∀ (m r : X), sublatedIn m r → keptIn m r ∧ ¬immediateOnItsOwn m) → sublatedIn being result → sublatedIn nothing result → immediateUnity result → immediateUnity result ∧ keptIn being result ∧ keptIn nothing result ∧ ¬(immediateOnItsOwn being ∨ immediateOnItsOwn nothing)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (keptIn sublatedIn : X → X → Prop) (immediateOnItsOwn immediateUnity : X → Prop) (being nothing result : X), (∀ (m r : X), sublatedIn m r → And (keptIn m r) (Not (immediateOnItsOwn m))) → sublatedIn being result → sublatedIn nothing result → immediateUnity result → And (immediateUnity result) (And (keptIn being result) (And (keptIn nothing result) (Not (Or (immediateOnItsOwn being) (immediateOnItsOwn nothing)))))
~~~

</details>

## S4

`Recheck.WdL.manifoldInAnyAdmissibleIntuition`　[Lean 声明与证明](../checks/WdL.lean#L43) · [原条 1517](../entries/07-WdL.md#1517)

若能据某一知觉判定绝对单纯，就须排除对象在任何可能直观中的杂多。若还有一种直观容许杂多，眼前一次未意识到杂多便不能承担该判定。

**范围**　从康德反题第二句补出所说的「不可能」所及的范围，见 AA III 303，第 3–22 行。

~~~text
∀ {X I : Type} (perceptionOf possibleIntuitionOf : I → X → Prop) (manifold awareOfManifold certifies : I → Prop), (∀ (p : I) (x : X), perceptionOf p x → certifies p → ∀ (i : I), possibleIntuitionOf i x → ¬manifold i) → ∀ (p : I) (x : X), perceptionOf p x → ¬awareOfManifold p → (∃ (i : I), possibleIntuitionOf i x ∧ manifold i) → ¬awareOfManifold p ∧ ¬certifies p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X I : Type} (perceptionOf possibleIntuitionOf : I → X → Prop) (manifold awareOfManifold certifies : I → Prop), (∀ (p : I) (x : X), perceptionOf p x → certifies p → ∀ (i : I), possibleIntuitionOf i x → Not (manifold i)) → ∀ (p : I) (x : X), perceptionOf p x → Not (awareOfManifold p) → (@Exists I fun (i : I) => And (possibleIntuitionOf i x) (manifold i)) → And (Not (awareOfManifold p)) (Not (certifies p))
~~~

</details>

## S5

`Recheck.WdL.oneNumberAndItsUnits`　[Lean 声明与证明](../checks/WdL.lean#L55) · [原条 1526](../entries/07-WdL.md#1526)

令同一个一重复 n 次。再把这一整个数作为一个单位时，外层只数一次。展开这一个单位，所得的一仍为 n 个。

**范围**　以两层有限列举分别写第 126 页「一个十」中的一个整体和十个一。

~~~text
∀ {X : Type} (u : X) (n : Nat), let units := List.replicate n u; [units].length = 1 ∧ [units].join.length = n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (u : X) (n : Nat), let units := @List.replicate X n u; And (@Eq Nat (@List.length (List X) (@List.cons (List X) units (@List.nil (List X)))) 1) (@Eq Nat (@List.length X (@List.join X (@List.cons (List X) units (@List.nil (List X))))) n)
~~~

</details>

## S6

`Recheck.WdL.equidistanceWhenTheUnitChanges`　[Lean 声明与证明](../checks/WdL.lean#L62) · [原条 1535](../entries/07-WdL.md#1535)

只要各圆周点离中心等距，把所有距离同乘一个正整数后仍等距。若再从所得的等距回读，正倍数可以约去。

**范围**　第 128 页先举圆的等距，再讲边数。这里计算等距在共同换单位时的保持。

~~~text
∀ {X : Type} (onCircle : X → Prop) (distanceFromCentre : X → Nat) (k : Nat), 0 < k → ((∀ (x y : X), onCircle x → onCircle y → k * distanceFromCentre x = k * distanceFromCentre y) ↔ ∀ (x y : X), onCircle x → onCircle y → distanceFromCentre x = distanceFromCentre y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (onCircle : X → Prop) (distanceFromCentre : X → Nat) (k : Nat), @LT.lt Nat instLTNat 0 k → Iff (∀ (x y : X), onCircle x → onCircle y → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k (distanceFromCentre x)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) k (distanceFromCentre y))) (∀ (x y : X), onCircle x → onCircle y → @Eq Nat (distanceFromCentre x) (distanceFromCentre y))
~~~

</details>

## S7

`Recheck.WdL.namingADegreeAndCountingItsUnits`　[Lean 声明与证明](../checks/WdL.lean#L71) · [原条 1542](../entries/07-WdL.md#1542)

第十度、第二十度各是一个度。若把十和二十写成相应个数的单位，列出的单位总数各不同于指明一个度时所数的项数。

**范围**　第 133 页以第十度和第二十度说明怎样用数指明一个度。此处先任取一个度，分别数单项表和单位表中的项数。阶次与该度的对应由读法给定。

~~~text
∀ {X F : Type} (degree : X) (u : F) (n : Nat), n = 10 ∨ n = 20 → [degree].length = 1 ∧ (List.replicate n u).length = n ∧ [degree].length < (List.replicate n u).length
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (degree : X) (u : F) (n : Nat), Or (@Eq Nat n 10) (@Eq Nat n 20) → And (@Eq Nat (@List.length X (@List.cons X degree (@List.nil X))) 1) (And (@Eq Nat (@List.length F (@List.replicate F n u)) n) (@LT.lt Nat instLTNat (@List.length X (@List.cons X degree (@List.nil X))) (@List.length F (@List.replicate F n u))))
~~~

</details>

## S8

`Recheck.WdL.pitchAndLoudness`　[Lean 声明与证明](../checks/WdL.lean#L79) · [原条 1549](../entries/07-WdL.md#1549)

原文接着分别说高音有更多振动，响声能传到更远处。按前一关系，振动次数相同排除音高严格较高。按后一关系，可听范围相同排除严格较响。

**范围**　取第 137 页的两个比较，各用各的外延表现。次数按同长时段计。

~~~text
∀ {X : Type} (higher louder : X → X → Prop) (vibrations range : X → Nat), (∀ (a b : X), higher a b → vibrations b < vibrations a) → (∀ (a b : X), louder a b → range b < range a) → ∀ (a b : X), (vibrations a = vibrations b → ¬higher a b) ∧ (range a = range b → ¬louder a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (higher louder : X → X → Prop) (vibrations range : X → Nat), (∀ (a b : X), higher a b → @LT.lt Nat instLTNat (vibrations b) (vibrations a)) → (∀ (a b : X), louder a b → @LT.lt Nat instLTNat (range b) (range a)) → ∀ (a b : X), And (@Eq Nat (vibrations a) (vibrations b) → Not (higher a b)) (@Eq Nat (range a) (range b) → Not (louder a b))
~~~

</details>

## S9

`Recheck.WdL.leastReturn`　[Lean 声明与证明](../checks/WdL.lean#L91) · [原条 1579](../entries/07-WdL.md#1579)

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

`Recheck.WdL.middleDenominator`　[Lean 声明与证明](../checks/WdL.lean#L101) · [原条 1594](../entries/07-WdL.md#1594)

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

`Recheck.WdL.sameEndpoints`　[Lean 声明与证明](../checks/WdL.lean#L113) · [原条 1600](../entries/07-WdL.md#1600)

如以同一对端点计算，把中点写作起点加半个增量，则对称差与从起点向前所取的差恒等。

**范围**　两倍中点为 2x+a、2y+b，等式同乘四避免取整。第 172–173 页所质疑的等式在同一字母下改用了不同端点。

~~~text
∀ (x y a b : Int), let X := 2 * x + a; let Y := 2 * y + b; (X + a) * (Y + b) - (X - a) * (Y - b) = 4 * ((x + a) * (y + b) - x * y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y a b : Int), let X := @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 x) a; let Y := @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 2 y) b; @Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) X a) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) Y b)) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) X a) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) Y b))) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) 4 (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) x a) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) y b)) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) x y)))
~~~

</details>

## S12

`Recheck.WdL.widthBounds`　[Lean 声明与证明](../checks/WdL.lean#L132) · [原条 1585](../entries/07-WdL.md#1585)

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

`Recheck.WdL.outerFamily`　[Lean 声明与证明](../checks/WdL.lean#L155) · [原条 1585](../entries/07-WdL.md#1585)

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

`Recheck.WdL.separateWidths`　[Lean 声明与证明](../checks/WdL.lean#L183) · [原条 1586](../entries/07-WdL.md#1586)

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

`Recheck.WdL.widthTest`　[Lean 声明与证明](../checks/WdL.lean#L213) · [原条 1586](../entries/07-WdL.md#1586)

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

`Recheck.WdL.nearNarrowEnd`　[Lean 声明与证明](../checks/WdL.lean#L223) · [原条 1586](../entries/07-WdL.md#1586)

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

`Recheck.WdL.endDistance`　[Lean 声明与证明](../checks/WdL.lean#L238) · [原条 1586](../entries/07-WdL.md#1586)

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

`Recheck.WdL.productBoundary`　[Lean 声明与证明](../checks/WdL.lean#L250) · [原条 1612](../entries/07-WdL.md#1612)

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

`Recheck.WdL.noProductCeiling`　[Lean 声明与证明](../checks/WdL.lean#L270) · [原条 1615](../entries/07-WdL.md#1615)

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

`Recheck.WdL.differentRemainders`　[Lean 声明与证明](../checks/WdL.lean#L278) · [原条 1615](../entries/07-WdL.md#1615)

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

`Recheck.WdL.propagateRatio`　[Lean 声明与证明](../checks/WdL.lean#L304) · [原条 1642](../entries/07-WdL.md#1642)

给定两行自然数 f、g，且 g 各列为正。若沿每条允许比较的边保持的判断在所有列都相同，且沿每条边 f 与 g 的比例相同，则任意两列上 f 与 g 的比例相同。

**范围**　固定一列作参照，用中间列消去一个正因数，把比例传递到其余各列。

~~~text
∀ {B : Type} (f g : B → Nat), (∀ (j : B), 0 < g j) → ∀ (R : B → B → Prop), Recheck.WdL.spanning R → (∀ (j l : B), R j l → f j * g l = f l * g j) → ∀ (j l : B), f j * g l = f l * g j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type} (f g : B → Nat), (∀ (j : B), @LT.lt Nat instLTNat 0 (g j)) → ∀ (R : B → B → Prop), @Recheck.WdL.spanning B R → (∀ (j l : B), R j l → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f j) (g l)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f l) (g j))) → ∀ (j l : B), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f j) (g l)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (f l) (g j))
~~~

</details>

## S22

`Recheck.WdL.linkedTests`　[Lean 声明与证明](../checks/WdL.lean#L318) · [原条 1642](../entries/07-WdL.md#1642)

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

`Recheck.WdL.exactlyEnough`　[Lean 声明与证明](../checks/WdL.lean#L337) · [原条 1643](../entries/07-WdL.md#1643)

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

`Recheck.WdL.oneBalance`　[Lean 声明与证明](../checks/WdL.lean#L357) · [原条 1642](../entries/07-WdL.md#1642)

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

`Recheck.WdL.spanningChains`　[Lean 声明与证明](../checks/WdL.lean#L378) · [原条 1643](../entries/07-WdL.md#1643)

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

`Recheck.WdL.commonSeriesThroughActualSeparations`　[Lean 声明与证明](../checks/WdL.lean#L392) · [原条 1643](../entries/07-WdL.md#1643)

取若干可以把各列接起来的列对。每一对上若任意不同的两行都有一次以正量发生的分离，且各次都给出完全换配的两条中和等式，正数表的任两行就在全体列上成比例。

**范围**　第 213 页原有「若发生分离」的限制。同一行与自身的比例由乘法等式直接给出。此处把不同行实际分离的范围列作条件，先用同一次分离推出比例，再经共同列传递。

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), 0 < t i j) → ∀ (cols : B → B → Prop), Recheck.WdL.spanning cols → ∀ (separates : A → A → B → B → Nat → Nat → Prop), (∀ (i k : A) (j l : B) (u v : Nat), separates i k j l u v → t i j * u = t i l * v ∧ t k l * v = t k j * u) → (∀ (j l : B), cols j l → ∀ (i k : A), i ≠ k → ∃ (u : Nat), ∃ (v : Nat), 0 < u ∧ 0 < v ∧ separates i k j l u v) → PhilosophyLean.HegelLogic.RealMeasure.commonSeries t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (t : A → B → Nat), (∀ (i : A) (j : B), @LT.lt Nat instLTNat 0 (t i j)) → ∀ (cols : B → B → Prop), @Recheck.WdL.spanning B cols → ∀ (separates : A → A → B → B → Nat → Nat → Prop), (∀ (i k : A) (j l : B) (u v : Nat), separates i k j l u v → And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t i j) u) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t i l) v)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t k l) v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (t k j) u))) → (∀ (j l : B), cols j l → ∀ (i k : A), @Ne A i k → @Exists Nat fun (u : Nat) => @Exists Nat fun (v : Nat) => And (@LT.lt Nat instLTNat 0 u) (And (@LT.lt Nat instLTNat 0 v) (separates i k j l u v))) → @PhilosophyLean.HegelLogic.RealMeasure.commonSeries A B t
~~~

</details>

## S27

`Recheck.WdL.twoLists`　[Lean 声明与证明](../checks/WdL.lean#L412) · [原条 1639](../entries/07-WdL.md#1639)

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

`Recheck.WdL.fourthEntry`　[Lean 声明与证明](../checks/WdL.lean#L429) · [原条 1642](../entries/07-WdL.md#1642)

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

`Recheck.WdL.entriesDiffer`　[Lean 声明与证明](../checks/WdL.lean#L444) · [原条 1639](../entries/07-WdL.md#1639)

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

`Recheck.WdL.columnRatio`　[Lean 声明与证明](../checks/WdL.lean#L453) · [原条 1639](../entries/07-WdL.md#1639)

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

`Recheck.WdL.sameCheckDistinctReadings`　[Lean 声明与证明](../checks/WdL.lean#L461) · [原条 1639](../entries/07-WdL.md#1639)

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

`Recheck.WdL.theNegativeItPositsAndSublates`　[Lean 声明与证明](../checks/WdL.lean#L472) · [原条 1683](../entries/07-WdL.md#1683)

给定发生排除的反思。若它在排除中总设定某个否定者，又扬弃所设的这个否定者，且这样的设定和扬弃使它返回自身，则能指出同一规定既被设定又被扬弃，并得出这一反思返回自身。

**范围**　取 GW 11 第 281 页「它设定自己为否定者」与「这个否定者正是它所扬弃的」两处的同一指称。模型只跟踪这两项关系中的同一规定。

~~~text
∀ {X F : Type} (excluding : X → Prop) (positsAsNegative cancels : X → F → Prop) (returns : X → Prop), (∀ (x : X), excluding x → ∃ (d : F), positsAsNegative x d) → (∀ (x : X) (d : F), excluding x → positsAsNegative x d → cancels x d) → (∀ (x : X) (d : F), positsAsNegative x d → cancels x d → returns x) → ∀ (x : X), excluding x → (∃ (d : F), positsAsNegative x d ∧ cancels x d) ∧ returns x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (excluding : X → Prop) (positsAsNegative cancels : X → F → Prop) (returns : X → Prop), (∀ (x : X), excluding x → @Exists F fun (d : F) => positsAsNegative x d) → (∀ (x : X) (d : F), excluding x → positsAsNegative x d → cancels x d) → (∀ (x : X) (d : F), positsAsNegative x d → cancels x d → returns x) → ∀ (x : X), excluding x → And (@Exists F fun (d : F) => And (positsAsNegative x d) (cancels x d)) (returns x)
~~~

</details>

## S33

`Recheck.WdL.bothDeterminationsInTheReturnToGround`　[Lean 声明与证明](../checks/WdL.lean#L485) · [原条 1683](../entries/07-WdL.md#1683)

若对立的两项在反思中都降为被设定的规定，彼此分离的独立性也就各自失效。若这种回到自身的统一是根据，便有同一个根据以这两项为被扬弃的环节。

**范围**　第 282 页先分别说肯定者和否定者，继而把恢复了的本质称为根据。环节归属仍予保留。

~~~text
∀ {X F : Type} (opposition : X → F → F → Prop) (posited independent : X → F → Prop) (ground : X → Prop), (∀ (x : X) (a b : F), opposition x a b → posited x a ∧ posited x b) → (∀ (x : X) (d : F), posited x d → ¬independent x d) → (∀ (x : X) (a b : F), opposition x a b → posited x a → posited x b → ground x) → ∀ (x : X) (a b : F), opposition x a b → ground x ∧ (posited x a ∧ ¬independent x a) ∧ posited x b ∧ ¬independent x b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (opposition : X → F → F → Prop) (posited independent : X → F → Prop) (ground : X → Prop), (∀ (x : X) (a b : F), opposition x a b → And (posited x a) (posited x b)) → (∀ (x : X) (d : F), posited x d → Not (independent x d)) → (∀ (x : X) (a b : F), opposition x a b → posited x a → posited x b → ground x) → ∀ (x : X) (a b : F), opposition x a b → And (ground x) (And (And (posited x a) (Not (independent x a))) (And (posited x b) (Not (independent x b))))
~~~

</details>

## S34

`Recheck.WdL.aboveAndBelowInOneRelation`　[Lean 声明与证明](../checks/WdL.lean#L497) · [原条 1684](../entries/07-WdL.md#1684)

设上与下互为逆关系，且一项在另一项之上就排除反向也在上。从上位可得一个与它有别的下位，后者不在前者之上。从下位也可得一个与它有别的上位，后者不在前者之下。

**范围**　第 288 页先说上与下，继而说父与子。各项先作为一个位置出现，角色在关系中定出。

~~~text
∀ {X : Type} (above below : X → X → Prop), (∀ (x y : X), above x y ↔ below y x) → (∀ (x y : X), above x y → ¬above y x) → (∀ (x : X), (∃ (y : X), above x y) → ∃ (y : X), x ≠ y ∧ below y x ∧ ¬above y x) ∧ ∀ (y : X), (∃ (x : X), below y x) → ∃ (x : X), y ≠ x ∧ above x y ∧ ¬below x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (above below : X → X → Prop), (∀ (x y : X), Iff (above x y) (below y x)) → (∀ (x y : X), above x y → Not (above y x)) → And (∀ (x : X), (@Exists X fun (y : X) => above x y) → @Exists X fun (y : X) => And (@Ne X x y) (And (below y x) (Not (above y x)))) (∀ (y : X), (@Exists X fun (x : X) => below y x) → @Exists X fun (x : X) => And (@Ne X y x) (And (above x y) (Not (below x y))))
~~~

</details>

## S35

`Recheck.WdL.theImplementBearsTheMechanicalAction`　[Lean 声明与证明](../checks/WdL.lean#L511) · [原条 1709](../entries/07-WdL.md#1709)

目的在自己与对象之间置入工具，工具据此进入机械过程，目的本身免于直接承受机械的作用。若工具一经工作就承受磨损，则目的不直接受力，并有同一工具被置入、工作且承受磨损。

**范围**　GW 12 第 166 页的「机巧」先涉及谁进入机械过程。此处按这次劳动分别标出目的和客体的位置。

~~~text
∀ {X F : Type} (interposed : X → F → Prop) (directlyExposed : X → Prop) (works enduresWear : F → Prop), (∀ (p : X) (m : F), interposed p m → works m ∧ ¬directlyExposed p) → (∀ (m : F), works m → enduresWear m) → ∀ (p : X), (∃ (m : F), interposed p m) → ¬directlyExposed p ∧ ∃ (m : F), interposed p m ∧ works m ∧ enduresWear m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (interposed : X → F → Prop) (directlyExposed : X → Prop) (works enduresWear : F → Prop), (∀ (p : X) (m : F), interposed p m → And (works m) (Not (directlyExposed p))) → (∀ (m : F), works m → enduresWear m) → ∀ (p : X), (@Exists F fun (m : F) => interposed p m) → And (Not (directlyExposed p)) (@Exists F fun (m : F) => And (interposed p m) (And (works m) (enduresWear m)))
~~~

</details>

## S36

`Recheck.WdL.finishedPurposeServingAFurtherPurpose`　[Lean 声明与证明](../checks/WdL.lean#L523) · [原条 1709](../entries/07-WdL.md#1709)

给定为某一目的制成且实现了自身规定的成品。若它只有经使用和磨损才实现规定，使用又把它作为手段，则可以指出同一成品为某一目的制成，已实现规定，且在使用中既承受磨损又充当手段。

**范围**　据第 168–169 页，分开工具所针对的制作和成品的使用。黑格尔举房屋和钟表，写到石料、梁木、轮轴所受的压力或摩擦。式中分别记制作所向和使用所向，未要求两者相异。

~~~text
∀ {X F : Type} (producedFor usedFor meansFor : X → F → Prop) (fulfils wearsDown : X → Prop), (∀ (x : X), fulfils x → ∃ (q : F), usedFor x q ∧ wearsDown x) → (∀ (x : X) (q : F), usedFor x q → meansFor x q) → ∀ (p : F), (∃ (x : X), producedFor x p ∧ fulfils x) → ∃ (x : X), ∃ (q : F), producedFor x p ∧ fulfils x ∧ usedFor x q ∧ wearsDown x ∧ meansFor x q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (producedFor usedFor meansFor : X → F → Prop) (fulfils wearsDown : X → Prop), (∀ (x : X), fulfils x → @Exists F fun (q : F) => And (usedFor x q) (wearsDown x)) → (∀ (x : X) (q : F), usedFor x q → meansFor x q) → ∀ (p : F), (@Exists X fun (x : X) => And (producedFor x p) (fulfils x)) → @Exists X fun (x : X) => @Exists F fun (q : F) => And (producedFor x p) (And (fulfils x) (And (usedFor x q) (And (wearsDown x) (meansFor x q))))
~~~

</details>

## S37

`Recheck.WdL.appropriationTransformsTheObject`　[Lean 声明与证明](../checks/WdL.lean#L535) · [原条 1710](../entries/07-WdL.md#1710)

若活物占有外物就把它同化、用作手段，同化又使外物失去原有的特殊规定，则活物占有一件原有这类规定的外物时，既同化它又用它作手段，并能指出它失去的一项规定。

**范围**　第 189 页关于占有和同化的同一主词与宾词。特取外物在此过程中丧失的规定。

~~~text
∀ {X F I : Type} (appropriates assimilates uses : X → F → Prop) (former : F → I → Prop) (remains : X → F → I → Prop), (∀ (l : X) (o : F), appropriates l o → assimilates l o ∧ uses l o) → (∀ (l : X) (o : F) (d : I), assimilates l o → former o d → ¬remains l o d) → ∀ (l : X) (o : F), appropriates l o → (∃ (d : I), former o d) → uses l o ∧ assimilates l o ∧ ∃ (d : I), former o d ∧ ¬remains l o d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F I : Type} (appropriates assimilates uses : X → F → Prop) (former : F → I → Prop) (remains : X → F → I → Prop), (∀ (l : X) (o : F), appropriates l o → And (assimilates l o) (uses l o)) → (∀ (l : X) (o : F) (d : I), assimilates l o → former o d → Not (remains l o d)) → ∀ (l : X) (o : F), appropriates l o → (@Exists I fun (d : I) => former o d) → And (uses l o) (And (assimilates l o) (@Exists I fun (d : I) => And (former o d) (Not (remains l o d))))
~~~

</details>

## S38

`Recheck.WdL.externalConflictInTheInternalProcess`　[Lean 声明与证明](../checks/WdL.lean#L547) · [原条 1710](../entries/07-WdL.md#1710)

设有机体与外物的作用进入它的内部过程，这次作用的产物由该个体规定，凡由它这样规定的产物都维持这个体。给定这种作用及其产物，即可指出有机体同外物发生作用、规定此次作用的产物并借之维持自身。

**范围**　第 189 页把肢体与外物的冲突称为再生产的客观环节，把产物系于起初活动的个体。由规定产物达到维持自身，在式中另列为前提。

~~~text
∀ {X F I : Type} (interacts incorporates : X → F → Prop) (productOf : X → F → I → Prop) (determines maintains : X → I → Prop), (∀ (l : X) (o : F), interacts l o → incorporates l o) → (∀ (l : X) (o : F) (p : I), incorporates l o → productOf l o p → determines l p) → (∀ (l : X) (p : I), determines l p → maintains l p) → ∀ (l : X), (∃ (o : F), ∃ (p : I), interacts l o ∧ productOf l o p) → ∃ (o : F), ∃ (p : I), interacts l o ∧ productOf l o p ∧ determines l p ∧ maintains l p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F I : Type} (interacts incorporates : X → F → Prop) (productOf : X → F → I → Prop) (determines maintains : X → I → Prop), (∀ (l : X) (o : F), interacts l o → incorporates l o) → (∀ (l : X) (o : F) (p : I), incorporates l o → productOf l o p → determines l p) → (∀ (l : X) (p : I), determines l p → maintains l p) → ∀ (l : X), (@Exists F fun (o : F) => @Exists I fun (p : I) => And (interacts l o) (productOf l o p)) → @Exists F fun (o : F) => @Exists I fun (p : I) => And (interacts l o) (And (productOf l o p) (And (determines l p) (maintains l p)))
~~~

</details>

## S39

`Recheck.WdL.anotherLivingIndividualAsObject`　[Lean 声明与证明](../checks/WdL.lean#L560) · [原条 1710](../entries/07-WdL.md#1710)

若作对方的个体同属一类，独立于某个体又要求与它有别，那么给定一个独立于这个体的对方，就有一个与它有别、与它同类且独立于它的对方。

**范围**　据第 189–190 页，从自我维持接到类的关系。这里只写对方独立于该个体这一方向。第 190 页所说在另一独立个体中与自己相联系，尚未在此表达。

~~~text
∀ {X F : Type} (kind : X → F) (other independentOf : X → X → Prop), (∀ (x y : X), other x y → kind y = kind x) → (∀ (x y : X), independentOf y x → y ≠ x) → ∀ (x : X), (∃ (y : X), other x y ∧ independentOf y x) → ∃ (y : X), y ≠ x ∧ kind y = kind x ∧ other x y ∧ independentOf y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (kind : X → F) (other independentOf : X → X → Prop), (∀ (x y : X), other x y → @Eq F (kind y) (kind x)) → (∀ (x y : X), independentOf y x → @Ne X y x) → ∀ (x : X), (@Exists X fun (y : X) => And (other x y) (independentOf y x)) → @Exists X fun (y : X) => And (@Ne X y x) (And (@Eq F (kind y) (kind x)) (And (other x y) (independentOf y x)))
~~~

</details>

## S40

`Recheck.WdL.properSome`　[Lean 声明与证明](../checks/WdL.lean#L570) · [原条 1742](../entries/07-WdL.md#1742)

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

`Recheck.WdL.twoSubjects`　[Lean 声明与证明](../checks/WdL.lean#L581) · [原条 1742](../entries/07-WdL.md#1742)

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

`Recheck.WdL.qualification`　[Lean 声明与证明](../checks/WdL.lean#L588) · [原条 1749](../entries/07-WdL.md#1749)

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

`Recheck.WdL.firstMissing`　[Lean 声明与证明](../checks/WdL.lean#L597) · [原条 1742](../entries/07-WdL.md#1742)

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

`Recheck.WdL.strengthOfWitness`　[Lean 声明与证明](../checks/WdL.lean#L618) · [原条 1742](../entries/07-WdL.md#1742)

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

`Recheck.WdL.theRestOfTheNeutralProduct`　[Lean 声明与证明](../checks/WdL.lean#L628) · [原条 1781](../entries/07-WdL.md#1781)

化学过程消失在中性产物中。若中性产物的静止只表示过程中尚缺的一环，过程在其中保存自身的静止又须包含这一环，就不能把产物的静止直接当作过程的自我维持。

**范围**　附稿第 273 页把静止的两处用法接在一起。这里以是否具有那项返回自身的规定来说明区别。

~~~text
∀ {X : Type} (neutralProduct bearsReturn maintainsProcess : X → Prop), (∀ (x : X), neutralProduct x → ¬bearsReturn x) → (∀ (x : X), maintainsProcess x → bearsReturn x) → ∀ (x : X), neutralProduct x → ¬maintainsProcess x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (neutralProduct bearsReturn maintainsProcess : X → Prop), (∀ (x : X), neutralProduct x → Not (bearsReturn x)) → (∀ (x : X), maintainsProcess x → bearsReturn x) → ∀ (x : X), neutralProduct x → Not (maintainsProcess x)
~~~

</details>

## S46

`Recheck.WdL.oppositionPreservedInRest`　[Lean 声明与证明](../checks/WdL.lean#L636) · [原条 1781](../entries/07-WdL.md#1781)

若过程中的规定在静止中仍被保存，并保有相互对立的力量，那么同一个规定既被保存又仍能参与运动。

**范围**　第 273 页写到这种静止中各规定并未失去对立的力量。这里沿用原文中同一组规定作为两个谓词的对象。

~~~text
∀ {X F : Type} (inProcess kept activeOpposition : X → F → Prop), (∀ (x : X) (d : F), inProcess x d → kept x d) → (∀ (x : X) (d : F), inProcess x d → kept x d → activeOpposition x d) → ∀ (x : X), (∃ (d : F), inProcess x d) → ∃ (d : F), inProcess x d ∧ kept x d ∧ activeOpposition x d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X F : Type} (inProcess kept activeOpposition : X → F → Prop), (∀ (x : X) (d : F), inProcess x d → kept x d) → (∀ (x : X) (d : F), inProcess x d → kept x d → activeOpposition x d) → ∀ (x : X), (@Exists F fun (d : F) => inProcess x d) → @Exists F fun (d : F) => And (inProcess x d) (And (kept x d) (activeOpposition x d))
~~~

</details>

## S47

`Recheck.WdL.returnWithinTheOrganicShape`　[Lean 声明与证明](../checks/WdL.lean#L647) · [原条 1781](../entries/07-WdL.md#1781)

当有机体向外的活动包含机械和化学过程，而它同这些过程的关系又是返回自身时，便有一种自我维持的活动包含这些过程。

**范围**　附稿第 274–275 页从过程的重新开始进到有机形态。同一活动兼有机械、化学的环节，这些环节在有机体中的地位由后两项前提给出。

~~~text
∀ {X : Type} (outward mechanical chemical returns maintains : X → Prop), (∀ (x : X), outward x → mechanical x ∧ chemical x) → (∀ (x : X), outward x → returns x) → (∀ (x : X), returns x → maintains x) → (∃ (x : X), outward x) → ∃ (x : X), mechanical x ∧ chemical x ∧ returns x ∧ maintains x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (outward mechanical chemical returns maintains : X → Prop), (∀ (x : X), outward x → And (mechanical x) (chemical x)) → (∀ (x : X), outward x → returns x) → (∀ (x : X), returns x → maintains x) → (@Exists X fun (x : X) => outward x) → @Exists X fun (x : X) => And (mechanical x) (And (chemical x) (And (returns x) (maintains x)))
~~~

</details>

## S48

`Recheck.WdL.constantAtDoubleRoot`　[Lean 声明与证明](../checks/WdL.lean#L662)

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

`Recheck.WdL.constantExample`　[Lean 声明与证明](../checks/WdL.lean#L681)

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
