# 《算术基础》引文校读　加法、数列和复数的相等　·　Frege

[校记与原典位置](../Frege-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Frege.lean)

## S1

`Recheck.Frege.fromInitialTruths`　[Lean 声明与证明](../checks/Frege.lean#L9) · [原条 1788](../entries/08-Frege.md#1788)

一份证明的每个起点都真，推理和按定义转写都保持真，结论就真。

**范围**　《算术基础》§3 的追溯从已成立的推理出发。这里将保真列作前提。转写时还须给出定义本身所需的根据。

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P} (holds : P → Prop), (∀ (b w a : P), S.introduces b w a → holds b → holds w → holds a) → (∀ (b c a : P), S.combines b c a → holds b → holds c → holds a) → ∀ (t : PhilosophyLean.Frege.Book.ProofTree S p), PhilosophyLean.Frege.Book.restsOn holds t → holds p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P} (holds : P → Prop), (∀ (b w a : P), @PhilosophyLean.Frege.Book.Calculus.introduces P S b w a → holds b → holds w → holds a) → (∀ (b c a : P), @PhilosophyLean.Frege.Book.Calculus.combines P S b c a → holds b → holds c → holds a) → ∀ (t : @PhilosophyLean.Frege.Book.ProofTree P S p), @PhilosophyLean.Frege.Book.restsOn P S holds p t → holds p
~~~

</details>

## S2

`Recheck.Frege.factInTrace`　[Lean 声明与证明](../checks/Frege.lean#L26) · [原条 1789](../entries/08-Frege.md#1789)

沿一份证明的支路回查，至少有一条能查到个别事实，恰好就是所引的初始真理中至少有一项记作个别事实。

**范围**　由末步回查时，用以说明一项定义可以成立的证明也有一条支路。

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P} (t : PhilosophyLean.Frege.Book.ProofTree S p), Recheck.Frege.hasFact t ↔ ∃ (q : P), PhilosophyLean.Frege.Book.cited t q ∧ S.initial q = some PhilosophyLean.Frege.Book.Origin.fact
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P} (t : @PhilosophyLean.Frege.Book.ProofTree P S p), Iff (@Recheck.Frege.hasFact P S p t) (@Exists P fun (q : P) => And (@PhilosophyLean.Frege.Book.cited P S p t q) (@Eq (Option PhilosophyLean.Frege.Book.Origin) (@PhilosophyLean.Frege.Book.Calculus.initial P S q) (@some PhilosophyLean.Frege.Book.Origin PhilosophyLean.Frege.Book.Origin.fact)))
~~~

</details>

## S3

`Recheck.Frege.factsOnEachRoute`　[Lean 声明与证明](../checks/Frege.lean#L36) · [原条 1789](../entries/08-Frege.md#1789)

按这里所记的分类，一个判断是后天真理，恰好在它有证明且每一份证明都能沿某条支路查到个别事实时。

**范围**　§3 第 3–4 页所说「不能」不用个别事实，涉及这个判断可有的各个证明。不同证明所用的个别事实可以不同。

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P}, PhilosophyLean.Frege.Book.Aposteriori S p ↔ Nonempty (PhilosophyLean.Frege.Book.ProofTree S p) ∧ ∀ (t : PhilosophyLean.Frege.Book.ProofTree S p), Recheck.Frege.hasFact t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P}, Iff (@PhilosophyLean.Frege.Book.Aposteriori P S p) (And (Nonempty (@PhilosophyLean.Frege.Book.ProofTree P S p)) (∀ (t : @PhilosophyLean.Frege.Book.ProofTree P S p), @Recheck.Frege.hasFact P S p t))
~~~

</details>

## S4

`Recheck.Frege.translation`　[Lean 声明与证明](../checks/Frege.lean#L46) · [原条 1795](../entries/08-Frege.md#1795)

双向整数列上，单取递推式恰把每一行限制成平移。平移量为该行在 1 处的值减 1。

**范围**　对右参数在零的两边分别归纳。此时尚未用到第 8 条。

~~~text
∀ (f : Int → Int → Int), Recheck.Frege.moves f ↔ ∀ (a b : Int), f a b = f a 1 + b - 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Int → Int → Int), Iff (Recheck.Frege.moves f) (∀ (a b : Int), @Eq Int (f a b) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (f a 1) b) 1))
~~~

</details>

## S5

`Recheck.Frege.unitFixes`　[Lean 声明与证明](../checks/Frege.lean#L78) · [原条 1796](../entries/08-Frege.md#1796)

整数上的二元运算 f 逐项等于整数加法，当且仅当任意 a、b 都满足 f(a,b+1)=f(a,b)+1，且任意 a 都有 f(a,1)=a+1。

**范围**　以标准整数列作模型，给出存在性与唯一性。第 3 页在「8–9. Erklärung」下列式 (8) b＝a＋e，规定加正单位就是取紧邻后项。第 15 条用前进一个单位给出一般加法的递推式。这里令 e 表示 1。存在和唯一是这里补的证明。

~~~text
∀ (f : Int → Int → Int), (Recheck.Frege.moves f ∧ ∀ (a : Int), f a 1 = a + 1) ↔ f = fun (a b : Int) => a + b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Int → Int → Int), Iff (And (Recheck.Frege.moves f) (∀ (a : Int), @Eq Int (f a 1) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) a 1))) (@Eq (Int → Int → Int) f fun (a b : Int) => @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) a b)
~~~

</details>

## S6

`Recheck.Frege.bothDirections`　[Lean 声明与证明](../checks/Frege.lean#L90) · [原条 1796](../entries/08-Frege.md#1796)

若整数运算满足 f(a,b+1)=f(a,b)+1，且 f(a,1)=a+1，则对任意整数 a 有 f(a,0)=a 和 f(a,−1)=a−1。对任意自然数 a、b，把正整数写成下标加一，就有 f(a+1,b+1)=(a+1+b)+1。

**范围**　此处的 0 是整数零，正文正数段中的下标 0 对应正单位。

~~~text
∀ (f : Int → Int → Int), Recheck.Frege.moves f → (∀ (a : Int), f a 1 = a + 1) → (∀ (a : Int), f a 0 = a ∧ f a (-1) = a - 1) ∧ ∀ (a b : Nat), f (↑a + 1) (↑b + 1) = ↑(a + 1 + b) + 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Int → Int → Int), Recheck.Frege.moves f → (∀ (a : Int), @Eq Int (f a 1) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) a 1)) → And (∀ (a : Int), And (@Eq Int (f a 0) a) (@Eq Int (f a (-1)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) a 1))) (∀ (a b : Nat), @Eq Int (f (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (↑a) 1) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (↑b) 1)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (↑(@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a 1) b)) 1))
~~~

</details>

## S7

`Recheck.Frege.lineUnique`　[Lean 声明与证明](../checks/Frege.lean#L101) · [原条 1796](../entries/08-Frege.md#1796)

后继单射且整列由一个单位向两边生成时，同意单位条款和递推的两个运算相等。

**范围**　只证唯一性。证明沿列传播各行相同这一性质，无需先规定整数加法。

~~~text
∀ {A : Type u_1} {s : A → A} {e : A}, Recheck.Frege.oneLine s e → (∀ (x y : A), s x = s y → x = y) → ∀ {f g : A → A → A}, (∀ (x : A), f x e = s x) → (∀ (x : A), g x e = s x) → (∀ (x y : A), f x (s y) = s (f x y)) → (∀ (x y : A), g x (s y) = s (g x y)) → f = g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {s : A → A} {e : A}, @Recheck.Frege.oneLine A s e → (∀ (x y : A), @Eq A (s x) (s y) → @Eq A x y) → ∀ {f g : A → A → A}, (∀ (x : A), @Eq A (f x e) (s x)) → (∀ (x : A), @Eq A (g x e) (s x)) → (∀ (x y : A), @Eq A (f x (s y)) (s (f x y))) → (∀ (x y : A), @Eq A (g x (s y)) (s (g x y))) → @Eq (A → A → A) f g
~~~

</details>

## S8

`Recheck.Frege.addingNegativeUnit`　[Lean 声明与证明](../checks/Frege.lean#L115) · [原条 1796](../entries/08-Frege.md#1796)

前进后退两步彼此抵消。若给第二个加项加正单位，同给和加正单位所得相同，那么给第二个加项加负单位，也同给和加负单位所得相同。

**范围**　格拉斯曼 1861 年本第 5 页第 17 条。先照第 13 条在和后添前进一步和后退一步，再用第 15 条把前进的一步移入第二加项，最后用第 14 条。

~~~text
∀ {A : Type u_1} (next prev : A → A) (add : A → A → A), (∀ (x : A), prev (next x) = x) → (∀ (x : A), next (prev x) = x) → (∀ (a b : A), add a (next b) = next (add a b)) → ∀ (a b : A), add a (prev b) = prev (add a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (next prev : A → A) (add : A → A → A), (∀ (x : A), @Eq A (prev (next x)) x) → (∀ (x : A), @Eq A (next (prev x)) x) → (∀ (a b : A), @Eq A (add a (next b)) (next (add a b))) → ∀ (a b : A), @Eq A (add a (prev b)) (prev (add a b))
~~~

</details>

## S9

`Recheck.Frege.thousand`　[Lean 声明与证明](../checks/Frege.lean#L128) · [原条 1833](../entries/08-Frege.md#1833)

比较一千项需列四十九万九千五百个不重复对。

**范围**　从总公式取值，对应原书第 57 页分数式。

~~~text
PhilosophyLean.Frege.Book.Concepts.pairChecks 1000 = 499500
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Eq Nat (PhilosophyLean.Frege.Book.Concepts.pairChecks 1000) 499500
~~~

</details>

## S10

`Recheck.Frege.recoverPairs`　[Lean 声明与证明](../checks/Frege.lean#L136) · [原条 1834](../entries/08-Frege.md#1834)

若已知至少有两项，给出全部有名的不同对便足以恢复原概念的实例范围。

**范围**　把差异事实两端所指的对象保留下来才有这一结论。若只剩抽象差别的形式，输入已经改变。

~~~text
∀ {A : Type u_1} {F : A → Prop} {a b : A}, F a → F b → a ≠ b → (fun (x : A) => ∃ (y : A), PhilosophyLean.Frege.Book.Concepts.distinctPairs F x y) = F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : A → Prop} {a b : A}, F a → F b → @Ne A a b → @Eq (A → Prop) (fun (x : A) => @Exists A fun (y : A) => @PhilosophyLean.Frege.Book.Concepts.distinctPairs A F x y) F
~~~

</details>

## S11

`Recheck.Frege.straight`　[Lean 声明与证明](../checks/Frege.lean#L149) · [原条 1841](../entries/08-Frege.md#1841)

在给定的计数规则下，设平面三角形的三角和为 180 度，平面等边三角形的三个角都相等。则平面等边三角形中至少有一个角为 90 度的个数是零。

**范围**　角和定理与等边推出等角是明列前提。这里用整度数验算。

~~~text
∀ {A B : Type u_1} (C : PhilosophyLean.Frege.Book.Counting A B) (plane equilateral : A → Prop) (p q r : A → Nat), (∀ (x : A), plane x → p x + q x + r x = 180) → (∀ (x : A), plane x → equilateral x → p x = q x ∧ q x = r x) → (C.count fun (x : A) => plane x ∧ equilateral x ∧ (p x = 90 ∨ q x = 90 ∨ r x = 90)) = C.zero
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} (C : PhilosophyLean.Frege.Book.Counting A B) (plane equilateral : A → Prop) (p q r : A → Nat), (∀ (x : A), plane x → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (p x) (q x)) (r x)) 180) → (∀ (x : A), plane x → equilateral x → And (@Eq Nat (p x) (q x)) (@Eq Nat (q x) (r x))) → @Eq B (@PhilosophyLean.Frege.Book.Counting.count A B C fun (x : A) => And (plane x) (And (equilateral x) (Or (@Eq Nat (p x) 90) (Or (@Eq Nat (q x) 90) (@Eq Nat (r x) 90))))) (@PhilosophyLean.Frege.Book.Counting.zero A B C)
~~~

</details>

## S12

`Recheck.Frege.rightAngleAndZero`　[Lean 声明与证明](../checks/Frege.lean#L161) · [原条 1841](../entries/08-Frege.md#1841)

落在「直角三角形」概念下的每个三角形都是直角的。「直角、直线边、等边三角形」这整个概念所得为零，恰当每个直线边的等边三角形都没有直角。

**范围**　§53 第 64 页先举直角为标志，随即把零述说于合起来的概念。此式展开所说的两件事。上一式另列了使后一句成立的几何根据。

~~~text
∀ {A B : Type u_1} (C : PhilosophyLean.Frege.Book.Counting A B) (triangle right straightSides equilateral : A → Prop), (∀ (x : A), triangle x ∧ right x → right x) ∧ ((C.count fun (x : A) => triangle x ∧ right x ∧ straightSides x ∧ equilateral x) = C.zero ↔ ∀ (x : A), triangle x → straightSides x → equilateral x → ¬right x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type u_1} (C : PhilosophyLean.Frege.Book.Counting A B) (triangle right straightSides equilateral : A → Prop), And (∀ (x : A), And (triangle x) (right x) → right x) (Iff (@Eq B (@PhilosophyLean.Frege.Book.Counting.count A B C fun (x : A) => And (triangle x) (And (right x) (And (straightSides x) (equilateral x)))) (@PhilosophyLean.Frege.Book.Counting.zero A B C)) (∀ (x : A), triangle x → straightSides x → equilateral x → Not (right x)))
~~~

</details>

## S13

`Recheck.Frege.fourMarks`　[Lean 声明与证明](../checks/Frege.lean#L174) · [原条 1846](../entries/08-Frege.md#1846)

把 Zahl 的四个字母位置各自成组，依次删去所指的四组，按第 55 节的整句规则能说四。

**范围**　§54 第 66 页用词与字母说明所数的单位。这里按四个位置逐一给出只含该处的一组。

~~~text
PhilosophyLean.Frege.Book.Context.says 4 Recheck.Frege.marks
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Frege.Book.Context.says (Fin 4 → Prop) 4 Recheck.Frege.marks
~~~

</details>

## S14

`Recheck.Frege.goldAndFourPips`　[Lean 声明与证明](../checks/Frege.lean#L192) · [原条 1856](../entries/08-Frege.md#1856)

「Gold」的字母数是四，骰子有四点的一面上每一点都能和一个字母配对，每个字母也恰有一点相配。

**范围**　§58 第 70 页把这两个例子接连举出。这里用 §72 所讲的对应把它们联起来，依次取 G、o、l、d，四个字形在这个词里各出现一次。

~~~text
PhilosophyLean.Frege.Book.Context.says 4 (PhilosophyLean.Frege.Book.Concepts.entries "Gold".toList) ∧ ∃ (letter : Fin 4 → Char), (∀ (i j : Fin 4), letter i = letter j → i = j) ∧ ∀ (c : Char), PhilosophyLean.Frege.Book.Concepts.entries "Gold".toList c ↔ ∃ (i : Fin 4), letter i = c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Frege.Book.Context.says Char 4 (@PhilosophyLean.Frege.Book.Concepts.entries Char "Gold".toList)) (@Exists (Fin 4 → Char) fun (letter : Fin 4 → Char) => And (∀ (i j : Fin 4), @Eq Char (letter i) (letter j) → @Eq (Fin 4) i j) (∀ (c : Char), Iff (@PhilosophyLean.Frege.Book.Concepts.entries Char "Gold".toList c) (@Exists (Fin 4) fun (i : Fin 4) => @Eq Char (letter i) c)))
~~~

</details>

## S15

`Recheck.Frege.allBelowOne`　[Lean 声明与证明](../checks/Frege.lean#L215) · [原条 1890](../entries/08-Frege.md#1890)

把条件放宽到正分母、任意整数分子，只要分数小于一，就能找出仍小于一而更大的分数。

**范围**　分子分母各加一，比较按交叉相乘。连零和负数也准许代入。

~~~text
∀ (a b : Int), 0 < b → a < b → ∃ (c : Int), ∃ (d : Int), 0 < d ∧ c < d ∧ a * d < c * b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b : Int), @LT.lt Int Int.instLTInt 0 b → @LT.lt Int Int.instLTInt a b → @Exists Int fun (c : Int) => @Exists Int fun (d : Int) => And (@LT.lt Int Int.instLTInt 0 d) (And (@LT.lt Int Int.instLTInt c d) (@LT.lt Int Int.instLTInt (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) a d) (@HMul.hMul Int Int Int (@instHMul Int Int.instMul) c b)))
~~~

</details>

## S16

`Recheck.Frege.noEnumeration`　[Lean 声明与证明](../checks/Frege.lean#L222) · [原条 1915](../entries/08-Frege.md#1915)

从 k（零或一）起，取开头两数中的偶数 t。所有不小于 k 的数按奇数在前、偶数在后、同类按大小排列。没有从自然数到自然数的函数既列尽这些数，又使指标的严格先后和相应函数值的新次序双向相符。

**范围**　下界可为零或一。若首个偶数出现在某一编号，它既不能是首项，也不可能有编号所给的直接前项。

~~~text
∀ (k t : Nat), k ≤ 1 → k ≤ t → t % 2 = 0 → t ≤ k + 1 → ¬∃ (f : Nat → Nat), (∀ (x : Nat), k ≤ x → ∃ (i : Nat), f i = x) ∧ ∀ (i j : Nat), i < j ↔ PhilosophyLean.Frege.Book.Series.oddFirst k (f i) (f j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (k t : Nat), @LE.le Nat instLENat k 1 → @LE.le Nat instLENat k t → @Eq Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) t 2) 0 → @LE.le Nat instLENat t (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1) → Not (@Exists (Nat → Nat) fun (f : Nat → Nat) => And (∀ (x : Nat), @LE.le Nat instLENat k x → @Exists Nat fun (i : Nat) => @Eq Nat (f i) x) (∀ (i j : Nat), Iff (@LT.lt Nat instLTNat i j) (PhilosophyLean.Frege.Book.Series.oddFirst k (f i) (f j))))
~~~

</details>

## S17

`Recheck.Frege.labelConvention`　[Lean 声明与证明](../checks/Frege.lean#L248) · [原条 1915](../entries/08-Frege.md#1915)

罗素第九章的 i 号指 i＋1。换回正整数后，先列奇数再列偶数的两份定义逐对相合。

**范围**　罗素表中偶数下标指奇数，移到末尾的是奇数下标。这里和弗雷格例子的正整数读法比较。

~~~text
∀ (i j : Nat), PhilosophyLean.Russell.Book.Infinite.oddBlock i j ↔ PhilosophyLean.Frege.Book.Series.oddFirst 1 (i + 1) (j + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i j : Nat), Iff (PhilosophyLean.Russell.Book.Infinite.oddBlock i j) (PhilosophyLean.Frege.Book.Series.oddFirst 1 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1))
~~~

</details>

## S18

`Recheck.Frege.detachedLabel`　[Lean 声明与证明](../checks/Frege.lean#L254) · [原条 2540](../entries/09-Russell.md#2540)

从零起编号时，第 n 步把第 i 号对象移到末段，当且仅当它的标号 i+1 为偶数且不超过 2n。

**范围**　本式逐个还原被移走的数，不从序型相同推断标签相同。

~~~text
∀ (n i : Nat), PhilosophyLean.Russell.Book.Infinite.detached n i ↔ (i + 1) % 2 = 0 ∧ i + 1 ≤ 2 * n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n i : Nat), Iff (PhilosophyLean.Russell.Book.Infinite.detached n i) (And (@Eq Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) 2) 0) (@LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 n)))
~~~

</details>

## S19

`Recheck.Frege.agreementAfter`　[Lean 声明与证明](../checks/Frege.lean#L260) · [原条 2828](../entries/09-Russell.md#2828)

两个正数都不超过 2n 时，第 n 步的相对次序已同奇数在前的次序一致。

**范围**　使用从零起的下标比较。每一对各有足够的阶段，不保证存在一个全体通用的阶段。

~~~text
∀ (i j n : Nat), i + 1 ≤ 2 * n → j + 1 ≤ 2 * n → (PhilosophyLean.Russell.Book.Infinite.moved n i j ↔ PhilosophyLean.Frege.Book.Series.oddFirst 1 (i + 1) (j + 1))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i j n : Nat), @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 n) → @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 n) → Iff (PhilosophyLean.Russell.Book.Infinite.moved n i j) (PhilosophyLean.Frege.Book.Series.oddFirst 1 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1))
~~~

</details>

## S20

`Recheck.Frege.noFinalStage`　[Lean 声明与证明](../checks/Frege.lean#L265) · [原条 2828](../entries/09-Russell.md#2828)

每一个有限阶段里，仍有一对数的次序与最终排列相反。

**范围**　取还没移走的下一偶数和紧随它的奇数，两个见证随 n 改变。

~~~text
∀ (n : Nat), ∃ (i : Nat), ∃ (j : Nat), PhilosophyLean.Russell.Book.Infinite.moved n i j ∧ ¬PhilosophyLean.Frege.Book.Series.oddFirst 1 (i + 1) (j + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), @Exists Nat fun (i : Nat) => @Exists Nat fun (j : Nat) => And (PhilosophyLean.Russell.Book.Infinite.moved n i j) (Not (PhilosophyLean.Frege.Book.Series.oddFirst 1 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1)))
~~~

</details>

## S21

`Recheck.Frege.afterAny`　[Lean 声明与证明](../checks/Frege.lean#L272) · [原条 2549](../entries/09-Russell.md#2549)

这个次序是良序。给定任意一批位置，只要有排在这一批全体之后的位置，就有最靠前的这种位置。

**范围**　用第九章两列相接的证明，核康托尔 1883 年第 548–549 页所说对任意选集的条件。

~~~text
PhilosophyLean.Russell.Book.WellOrdered PhilosophyLean.Russell.Book.Infinite.oddBlock ∧ ∀ (D : Nat → Prop), (∃ (z : Nat), PhilosophyLean.Russell.Book.Infinite.After PhilosophyLean.Russell.Book.Infinite.oddBlock D z) → ∃ (z : Nat), PhilosophyLean.Russell.Book.Infinite.Immediately PhilosophyLean.Russell.Book.Infinite.oddBlock D z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.WellOrdered Nat PhilosophyLean.Russell.Book.Infinite.oddBlock) (∀ (D : Nat → Prop), (@Exists Nat fun (z : Nat) => @PhilosophyLean.Russell.Book.Infinite.After Nat PhilosophyLean.Russell.Book.Infinite.oddBlock D z) → @Exists Nat fun (z : Nat) => @PhilosophyLean.Russell.Book.Infinite.Immediately Nat PhilosophyLean.Russell.Book.Infinite.oddBlock D z)
~~~

</details>

## S22

`Recheck.Frege.afterTheOdds`　[Lean 声明与证明](../checks/Frege.lean#L280) · [原条 1915](../entries/08-Frege.md#1915)

在含零的读法下，零是全体奇数之后的第一项，却不是任意单个奇数的直接后项。

**范围**　一整类后面的第一项未必直接挨着类中哪一项，这正是两种问题的差别。

~~~text
PhilosophyLean.Russell.Book.Infinite.Immediately (PhilosophyLean.Frege.Book.Series.oddFirst 0) (fun (i : Nat) => i % 2 = 1) 0 ∧ ∀ (x : Nat), ¬PhilosophyLean.Frege.Book.Series.adjacent (PhilosophyLean.Frege.Book.Series.oddFirst 0) x 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Infinite.Immediately Nat (PhilosophyLean.Frege.Book.Series.oddFirst 0) (fun (i : Nat) => @Eq Nat (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) i 2) 1) 0) (∀ (x : Nat), Not (@PhilosophyLean.Frege.Book.Series.adjacent Nat (PhilosophyLean.Frege.Book.Series.oddFirst 0) x 0))
~~~

</details>

## S23

`Recheck.Frege.wellOrderedDifference`　[Lean 声明与证明](../checks/Frege.lean#L293) · [原条 1915](../entries/08-Frege.md#1915)

常序与含零的奇数在前之序具有同一批项，二者都良序，却不能保序一一配对。

**范围**　恒等映射足以保持个数。康托尔 1883 年比较良序集合所用的还包括次序。

~~~text
PhilosophyLean.Russell.Book.WellOrdered PhilosophyLean.Russell.Book.usual ∧ PhilosophyLean.Russell.Book.WellOrdered (PhilosophyLean.Frege.Book.Series.oddFirst 0) ∧ (PhilosophyLean.Frege.Equinumerous (fun (x : Nat) => True) fun (x : Nat) => True) ∧ ¬Nonempty (PhilosophyLean.Russell.Book.Correlator PhilosophyLean.Russell.Book.usual (PhilosophyLean.Frege.Book.Series.oddFirst 0))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.WellOrdered Nat PhilosophyLean.Russell.Book.usual) (And (@PhilosophyLean.Russell.Book.WellOrdered Nat (PhilosophyLean.Frege.Book.Series.oddFirst 0)) (And (@PhilosophyLean.Frege.Equinumerous Nat (fun (x : Nat) => True) fun (x : Nat) => True) (Not (Nonempty (@PhilosophyLean.Russell.Book.Correlator Nat Nat PhilosophyLean.Russell.Book.usual (PhilosophyLean.Frege.Book.Series.oddFirst 0))))))
~~~

</details>

## S24

`Recheck.Frege.extensionalShortcut`　[Lean 声明与证明](../checks/Frege.lean#L320) · [原条 1931](../entries/08-Frege.md#1931)

以命题为参数的 D 若容许从外部用命题外延性改写，就有 D p 与 p 等价。

**范围**　由结论的类型本身读不出推演历史。另见 Replay.lean 以构式逐行重演。

~~~text
∀ (p : Prop), PhilosophyLean.Frege.Book.Original133.D p ↔ p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Prop), Iff (PhilosophyLean.Frege.Book.Original133.D p) p
~~~

</details>

## S25

`Recheck.Frege.scopeOf75`　[Lean 声明与证明](../checks/Frege.lean#L333) · [原条 2165](../entries/08-Frege.md#2165)

一种性质 q 沿 r 遗传，恰当对每个已有 q 的 d，从 d 经一步 r 所到的每个 a 也有 q。

**范围**　初印第 60 页第 75 式的两处凹口印作外 a、内 d，据第 69 式读为外 d、内 a。由遗传性到任给的 d 用第 70 式，反过来用校读的第 75 式。

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop), PhilosophyLean.Frege.Book.Original133.H r q ↔ ∀ (d : X), q d → ∀ (a : X), r d a → q a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop), Iff (@PhilosophyLean.Frege.Book.Original133.H X r q) (∀ (d : X), q d → ∀ (a : X), r d a → q a)
~~~

</details>

## S26

`Recheck.Frege.closeBoth`　[Lean 声明与证明](../checks/Frege.lean#L338) · [原条 2165](../entries/08-Frege.md#2165)

若把两个全称移到句首，仍让两处 d 受同一全称约束，所得判断同第 69 式规定的遗传性等价。

**范围**　将上式改写为全称在前的形式，所以在这里可以先取 a，再取 d。初印凹处的位置见上式。

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop), (∀ (a d : X), q d → r d a → q a) ↔ PhilosophyLean.Frege.Book.Original133.H r q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop), Iff (∀ (a d : X), q d → r d a → q a) (@PhilosophyLean.Frege.Book.Original133.H X r q)
~~~

</details>

## S27

`Recheck.Frege.generalizing74`　[Lean 声明与证明](../checks/Frege.lean#L343) · [原条 2171](../entries/08-Frege.md#2171)

第 74 式给定 x、q(x) 和遗传性后，直接接在 x 后的每一项都有 q。用这一结果补足第 80 式所需的条件，得到第 81 式，跟随 x 的每个 y 都有 q。

**范围**　第 81 式初见于第 63 页下端。第 64 页首行的小图说明怎样概括第 74 式中的 y。图中终项印作 F(x)，对照第 60 页读作 F(y)，同 f(x,y) 中的 y 一起换成受约束的字母。

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop) (x : X), (q x → PhilosophyLean.Frege.Book.Original133.H r q → PhilosophyLean.Frege.Book.Original133.Y r x q) ∧ ∀ (y : X), q x → PhilosophyLean.Frege.Book.Original133.H r q → PhilosophyLean.Frege.Book.Original133.S r x y → q y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop) (x : X), And (q x → @PhilosophyLean.Frege.Book.Original133.H X r q → @PhilosophyLean.Frege.Book.Original133.Y X r x q) (∀ (y : X), q x → @PhilosophyLean.Frege.Book.Original133.H X r q → @PhilosophyLean.Frege.Book.Original133.S X r x y → q y)
~~~

</details>

## S28

`Recheck.Frege.endpointOf107`　[Lean 声明与证明](../checks/Frege.lean#L349) · [原条 2195](../entries/08-Frege.md#2195)

若 v 跟随 z，v 就属于始于 z 的系列。若 y 已属于这个系列，r 又把 y 一步引到 v，则 v 跟随 z，也属于这个系列。

**范围**　第 74 页将第 106 式换字后，上下两支都须落在 v。第 107 式以第 102 式的判断为条件，y 仍作中间一项。

~~~text
∀ {X : Type} (r : X → X → Prop) (z y v : X), (PhilosophyLean.Frege.Book.Original133.S r z v → PhilosophyLean.Frege.Book.Original133.W r z v) ∧ (PhilosophyLean.Frege.Book.Original133.W r z y → r y v → PhilosophyLean.Frege.Book.Original133.S r z v ∧ PhilosophyLean.Frege.Book.Original133.W r z v)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (z y v : X), And (@PhilosophyLean.Frege.Book.Original133.S X r z v → @PhilosophyLean.Frege.Book.Original133.W X r z v) (@PhilosophyLean.Frege.Book.Original133.W X r z y → r y v → And (@PhilosophyLean.Frege.Book.Original133.S X r z v) (@PhilosophyLean.Frege.Book.Original133.W X r z v))
~~~

</details>

## S29

`Recheck.Frege.cycleThroughNext`　[Lean 声明与证明](../checks/Frege.lean#L354) · [原条 1941](../entries/08-Frege.md#1941)

在单值关系中，若 x 一步到 y 且两者不同，x 跟随自身恰好在 y 跟随 x 而且 x 也跟随 y 时成立。

**范围**　初印第 62 页注把成环回转列入系列的可能情形。这里取有一条从 x 到另一项的边，以第 124 式将环上起点移至 y，再用第 98 式合接两段。

~~~text
∀ {X : Type} (r : X → X → Prop) (x y : X), PhilosophyLean.Frege.Book.Original133.U r → r x y → x ≠ y → (PhilosophyLean.Frege.Book.Original133.S r x x ↔ PhilosophyLean.Frege.Book.Original133.S r x y ∧ PhilosophyLean.Frege.Book.Original133.S r y x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (x y : X), @PhilosophyLean.Frege.Book.Original133.U X r → r x y → @Ne X x y → Iff (@PhilosophyLean.Frege.Book.Original133.S X r x x) (And (@PhilosophyLean.Frege.Book.Original133.S X r x y) (@PhilosophyLean.Frege.Book.Original133.S X r y x))
~~~

</details>

## S30

`Recheck.Frege.noFirstStep`　[Lean 声明与证明](../checks/Frege.lean#L362) · [原条 2202](../entries/08-Frege.md#2202)

任给关系 r，若从 x 出发连一步都走不出，便没有任何项跟随 x，反过来也成立。

**范围**　第 115 式的单值性只比较给出的两项结果。这里直用第 76 式的定义和第 91 式。没有第一步时，「没有对象满足」的性质既遗传又及于全部直接后项。

~~~text
∀ {X : Type} (r : X → X → Prop) (x : X), (¬∃ (y : X), r x y) ↔ ¬∃ (y : X), PhilosophyLean.Frege.Book.Original133.S r x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (x : X), Iff (Not (@Exists X fun (y : X) => r x y)) (Not (@Exists X fun (y : X) => @PhilosophyLean.Frege.Book.Original133.S X r x y))
~~~

</details>

## S31

`Recheck.Frege.Hankel.solutionOfLambda`　[Lean 声明与证明](../checks/Frege.lean#L379) · [原条 1959](../entries/08-Frege.md#1959)

设 Θ(λ(x,b),b)=x。固定 b，由 λ(a,b)=λ(c,b) 可得 a=c。方程 λ(x,b)=a 的每个解都等于 Θ(a,b)，故这方程有解当且仅当 λ(Θ(a,b),b)=a。

**范围**　汉克尔第 19 页按第 1 式解方程。把唯一可能的值代回方程成立，恰好说该方程有解。末项把这一条件同第 2 式的关系写明。

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (x b : A), t (l x b) b = x) → (∀ (a c b : A), l a b = l c b → a = c) ∧ (∀ (x a b : A), l x b = a → x = t a b) ∧ ∀ (a b : A), (∃ (x : A), l x b = a) ↔ l (t a b) b = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (x b : A), @Eq A (t (l x b) b) x) → And (∀ (a c b : A), @Eq A (l a b) (l c b) → @Eq A a c) (And (∀ (x a b : A), @Eq A (l x b) a → @Eq A x (t a b)) (∀ (a b : A), Iff (@Exists A fun (x : A) => @Eq A (l x b) a) (@Eq A (l (t a b) b) a)))
~~~

</details>

## S32

`Recheck.Frege.Hankel.secondLaw`　[Lean 声明与证明](../checks/Frege.lean#L391) · [原条 1959](../entries/08-Frege.md#1959)

已有第一式，第二式恰好等价于固定第二项时正运算对第一项单射。

**范围**　补上的是逆问题的唯一性，不能只说选定的一张逆运算表给出一个答案。

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), t (l a b) b = a) → ((∀ (a b : A), l (t a b) b = a) ↔ ∀ (a c b : A), t a b = t c b → a = c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), @Eq A (t (l a b) b) a) → Iff (∀ (a b : A), @Eq A (l (t a b) b) a) (∀ (a c b : A), @Eq A (t a b) (t c b) → @Eq A a c)
~~~

</details>

## S33

`Recheck.Frege.Hankel.modulus`　[Lean 声明与证明](../checks/Frege.lean#L401) · [原条 1959](../entries/08-Frege.md#1959)

给定 a。若对任意 x、b 有 t(l(x,b),b)=x 和 l(t(x,b),b)=x，且 t 可结合，固定第一项时可由结果确定第二项，则 l(a,a) 是双侧单位元，对每个 b 都有 l(b,b)=l(a,a)，每个右单位也都等于 l(a,a)。

**范围**　汉克尔 23 页另设一个单位。这里用前文的两式、结合律和「完全单义」补出存在和唯一。给定 a 保证域非空。

~~~text
∀ {A : Type u_1} (a : A) (t l : A → A → A), (∀ (x b : A), t (l x b) b = x) → (∀ (x b : A), l (t x b) b = x) → (∀ (x y z : A), t (t x y) z = t x (t y z)) → (∀ (x y z : A), t x y = t x z → y = z) → Recheck.Frege.Hankel.neutral t (l a a) ∧ (∀ (b : A), l b b = l a a) ∧ ∀ (n : A), (∀ (x : A), t x n = x) → n = l a a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a : A) (t l : A → A → A), (∀ (x b : A), @Eq A (t (l x b) b) x) → (∀ (x b : A), @Eq A (l (t x b) b) x) → (∀ (x y z : A), @Eq A (t (t x y) z) (t x (t y z))) → (∀ (x y z : A), @Eq A (t x y) (t x z) → @Eq A y z) → And (@Recheck.Frege.Hankel.neutral A t (l a a)) (And (∀ (b : A), @Eq A (l b b) (l a a)) (∀ (n : A), (∀ (x : A), @Eq A (t x n) x) → @Eq A n (l a a)))
~~~

</details>

## S34

`Recheck.Frege.Hankel.consequencesOfModulus`　[Lean 声明与证明](../checks/Frege.lean#L417) · [原条 1959](../entries/08-Frege.md#1959)

承认第 1–3 式，且 Θ 固定第一项时可消去它。若对每个 a 都有 Θ(a,n)=a，则每个 c 都满足 Θ(n,c)=c、λ(c,n)=c、λ(c,c)=n。

**范围**　第 23 页第 7–10 式。这里由作者所设的右单位出发。第 29 页用加减重写时，n 就写成 0。

~~~text
∀ {A : Type u_1} (t l : A → A → A) (n : A), (∀ (a b : A), t (l a b) b = a) → (∀ (a b : A), l (t a b) b = a) → (∀ (a b c : A), t a (t b c) = t (t a b) c) → (∀ (a b c : A), t a b = t a c → b = c) → (∀ (a : A), t a n = a) → ∀ (c : A), t n c = c ∧ l c n = c ∧ l c c = n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (t l : A → A → A) (n : A), (∀ (a b : A), @Eq A (t (l a b) b) a) → (∀ (a b : A), @Eq A (l (t a b) b) a) → (∀ (a b c : A), @Eq A (t a (t b c)) (t (t a b) c)) → (∀ (a b c : A), @Eq A (t a b) (t a c) → @Eq A b c) → (∀ (a : A), @Eq A (t a n) a) → ∀ (c : A), And (@Eq A (t n c) c) (And (@Eq A (l c n) c) (@Eq A (l c c) n))
~~~

</details>

## S35

`Recheck.Frege.Hankel.zeroMultiplier`　[Lean 声明与证明](../checks/Frege.lean#L429) · [原条 1959](../entries/08-Frege.md#1959)

乘零总得零，故若有一个数 u 不为零，便没有能给所有乘积解出第一因子的全域逆运算。积为 u 时无解，积为零时每个数都是解。

**范围**　第 20 页从乘法的这个例外说明逆求的单义性何时失效。这里把存在和唯一分开验算。

~~~text
∀ {A : Type u_1} (times : A → A → A) (z u : A), u ≠ z → (∀ (a : A), times a z = z) → (¬∃ (l : A → A → A), ∀ (a b : A), times (l a b) b = a) ∧ (¬∃ (a : A), times a z = u) ∧ (∀ (a : A), times a z = z) ∧ ∃ (a : A), ∃ (b : A), a ≠ b ∧ times a z = times b z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (times : A → A → A) (z u : A), @Ne A u z → (∀ (a : A), @Eq A (times a z) z) → And (Not (@Exists (A → A → A) fun (l : A → A → A) => ∀ (a b : A), @Eq A (times (l a b) b) a)) (And (Not (@Exists A fun (a : A) => @Eq A (times a z) u)) (And (∀ (a : A), @Eq A (times a z) z) (@Exists A fun (a : A) => @Exists A fun (b : A) => And (@Ne A a b) (@Eq A (times a z) (times b z)))))
~~~

</details>

## S36

`Recheck.Frege.Hankel.addDifference`　[Lean 声明与证明](../checks/Frege.lean#L441)

运算 Θ、λ 遵守第 1、2 式的互逆条件，Θ 可结合，则 Θ(a,λ(b,c))＝λ(Θ(a,b),c)。

**范围**　第 29 页用加减记号写成 a＋(b−c)＝(a＋b)−c。把两边各与 c 合起来，依互逆条件复原。

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), t (l a b) b = a) → (∀ (a b : A), l (t a b) b = a) → (∀ (a b c : A), t a (t b c) = t (t a b) c) → ∀ (a b c : A), t a (l b c) = l (t a b) c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), @Eq A (t (l a b) b) a) → (∀ (a b : A), @Eq A (l (t a b) b) a) → (∀ (a b c : A), @Eq A (t a (t b c)) (t (t a b) c)) → ∀ (a b c : A), @Eq A (t a (l b c)) (l (t a b) c)
~~~

</details>

## S37

`Recheck.Frege.Hankel.successiveDifferences`　[Lean 声明与证明](../checks/Frege.lean#L450)

运算 Θ、λ 遵守第 1、2 式的互逆条件，Θ 可结合，则 λ(λ(a,b),c)＝λ(a,Θ(c,b))。

**范围**　第 29 页写成 (a−b)−c＝a−(c＋b)。逆着两次减去的次序，先加回 c，再加回 b，此时还没有引入交换律。

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), t (l a b) b = a) → (∀ (a b : A), l (t a b) b = a) → (∀ (a b c : A), t a (t b c) = t (t a b) c) → ∀ (a b c : A), l (l a b) c = l a (t c b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), @Eq A (t (l a b) b) a) → (∀ (a b : A), @Eq A (l (t a b) b) a) → (∀ (a b c : A), @Eq A (t a (t b c)) (t (t a b) c)) → ∀ (a b c : A), @Eq A (l (l a b) c) (l a (t c b))
~~~

</details>

## S38

`Recheck.Frege.Hankel.subtractDifference`　[Lean 声明与证明](../checks/Frege.lean#L459) · [原条 1959](../entries/08-Frege.md#1959)

承认两式互逆且 Θ 可结合，所得第 6 式用加减号写就是 a−(b−c)=(a+c)−b。

**范围**　第 22 页先取右边的值，依次用第 1、2、4 式得出它与 b−c 合起来得 a。再用第 2 式。第 29 页沿用原编号，未调换任何因子的次序。

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), t (l a b) b = a) → (∀ (a b : A), l (t a b) b = a) → (∀ (a b c : A), t a (t b c) = t (t a b) c) → ∀ (a b c : A), l a (l b c) = l (t a c) b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (t l : A → A → A), (∀ (a b : A), @Eq A (t (l a b) b) a) → (∀ (a b : A), @Eq A (l (t a b) b) a) → (∀ (a b c : A), @Eq A (t a (t b c)) (t (t a b) c)) → ∀ (a b c : A), @Eq A (l a (l b c)) (l (t a c) b)
~~~

</details>

## S39

`Recheck.Frege.Kossak.swap`　[Lean 声明与证明](../checks/Frege.lean#L476) · [原条 1960](../entries/08-Frege.md#1960)

整数对上的反射 reflect 连做两次回到原项，固定每个 (a,0)，保持加法与复数乘法。它把 (0,1) 和 (0,−1) 相互交换，这两项各自的平方都是负一。

**范围**　对应科萨克 27 页改变转向的自由。这里用整坐标格检验，未把格点当成除法总能做的数域。

~~~text
(∀ (p : Recheck.Frege.Kossak.Grid), Recheck.Frege.Kossak.reflect (Recheck.Frege.Kossak.reflect p) = p) ∧ (∀ (a : Int), Recheck.Frege.Kossak.reflect (a, 0) = (a, 0)) ∧ (∀ (p q : Recheck.Frege.Kossak.Grid), Recheck.Frege.Kossak.reflect (Recheck.Frege.Kossak.plus p q) = Recheck.Frege.Kossak.plus (Recheck.Frege.Kossak.reflect p) (Recheck.Frege.Kossak.reflect q)) ∧ (∀ (p q : Int × Int), Recheck.Frege.Kossak.reflect (PhilosophyLean.Frege.Book.complexTimes p q) = PhilosophyLean.Frege.Book.complexTimes (Recheck.Frege.Kossak.reflect p) (Recheck.Frege.Kossak.reflect q)) ∧ Recheck.Frege.Kossak.reflect (0, 1) = (0, -1) ∧ Recheck.Frege.Kossak.reflect (0, -1) = (0, 1) ∧ PhilosophyLean.Frege.Book.rootMinusOne (0, 1) ∧ PhilosophyLean.Frege.Book.rootMinusOne (0, -1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (p : Recheck.Frege.Kossak.Grid), @Eq Recheck.Frege.Kossak.Grid (Recheck.Frege.Kossak.reflect (Recheck.Frege.Kossak.reflect p)) p) (And (∀ (a : Int), @Eq Recheck.Frege.Kossak.Grid (Recheck.Frege.Kossak.reflect (@Prod.mk Int Int a 0)) (@Prod.mk Int Int a 0)) (And (∀ (p q : Recheck.Frege.Kossak.Grid), @Eq Recheck.Frege.Kossak.Grid (Recheck.Frege.Kossak.reflect (Recheck.Frege.Kossak.plus p q)) (Recheck.Frege.Kossak.plus (Recheck.Frege.Kossak.reflect p) (Recheck.Frege.Kossak.reflect q))) (And (∀ (p q : Prod Int Int), @Eq Recheck.Frege.Kossak.Grid (Recheck.Frege.Kossak.reflect (PhilosophyLean.Frege.Book.complexTimes p q)) (PhilosophyLean.Frege.Book.complexTimes (Recheck.Frege.Kossak.reflect p) (Recheck.Frege.Kossak.reflect q))) (And (@Eq Recheck.Frege.Kossak.Grid (Recheck.Frege.Kossak.reflect (@Prod.mk Int Int 0 1)) (@Prod.mk Int Int 0 (-1))) (And (@Eq Recheck.Frege.Kossak.Grid (Recheck.Frege.Kossak.reflect (@Prod.mk Int Int 0 (-1))) (@Prod.mk Int Int 0 1)) (And (PhilosophyLean.Frege.Book.rootMinusOne (@Prod.mk Int Int 0 1)) (PhilosophyLean.Frege.Book.rootMinusOne (@Prod.mk Int Int 0 (-1)))))))))
~~~

</details>

## S40

`Recheck.Frege.Kossak.noChoice`　[Lean 声明与证明](../checks/Frege.lean#L490) · [原条 1958](../entries/08-Frege.md#1958)

只要挑选条件随共轭保留，就不可能在根中挑出唯一的一个。

**范围**　保留性在这里是明列的条件。若另加「在指定正半轴一边」，条件已经变了。

~~~text
∀ (P : Recheck.Frege.Kossak.Grid → Prop), (∀ (x : Recheck.Frege.Kossak.Grid), P x → P (Recheck.Frege.Kossak.reflect x)) → ¬∃ (x : Int × Int), PhilosophyLean.Frege.Book.rootMinusOne x ∧ P x ∧ ∀ (y : Int × Int), PhilosophyLean.Frege.Book.rootMinusOne y → P y → y = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (P : Recheck.Frege.Kossak.Grid → Prop), (∀ (x : Recheck.Frege.Kossak.Grid), P x → P (Recheck.Frege.Kossak.reflect x)) → Not (@Exists (Prod Int Int) fun (x : Prod Int Int) => And (PhilosophyLean.Frege.Book.rootMinusOne x) (And (P x) (∀ (y : Prod Int Int), PhilosophyLean.Frege.Book.rootMinusOne y → P y → @Eq (Prod Int Int) y x)))
~~~

</details>

## S41

`Recheck.Frege.Kossak.compareCodes`　[Lean 声明与证明](../checks/Frege.lean#L509) · [原条 1961](../entries/08-Frege.md#1961)

在整格中，若编码区分任意两个实整数，保留加法、乘法，它就区分任意两个点。

**范围**　以下直接把两个不同虚部的等值假设化成两个不同实整数的等值。并不要求目标是环。

~~~text
∀ {B : Type} (f : Recheck.Frege.Kossak.Grid → B) (s m : B → B → B), (∀ (x y : Recheck.Frege.Kossak.Grid), f (Recheck.Frege.Kossak.plus x y) = s (f x) (f y)) → (∀ (x y : Int × Int), f (PhilosophyLean.Frege.Book.complexTimes x y) = m (f x) (f y)) → (∀ (a b : Int), f (a, 0) = f (b, 0) → a = b) → ∀ (p q : Recheck.Frege.Kossak.Grid), f p = f q → p = q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type} (f : Recheck.Frege.Kossak.Grid → B) (s m : B → B → B), (∀ (x y : Recheck.Frege.Kossak.Grid), @Eq B (f (Recheck.Frege.Kossak.plus x y)) (s (f x) (f y))) → (∀ (x y : Prod Int Int), @Eq B (f (PhilosophyLean.Frege.Book.complexTimes x y)) (m (f x) (f y))) → (∀ (a b : Int), @Eq B (f (@Prod.mk Int Int a 0)) (f (@Prod.mk Int Int b 0)) → @Eq Int a b) → ∀ (p q : Recheck.Frege.Kossak.Grid), @Eq B (f p) (f q) → @Eq Recheck.Frege.Kossak.Grid p q
~~~

</details>

## S42

`Recheck.Frege.CrossTerms.orderTest`　[Lean 声明与证明](../checks/Frege.lean#L549) · [原条 1961](../entries/08-Frege.md#1961)

在所列标量运算规则下，若零是加法左单位，则两种有序对乘积对任意输入都相等，当且仅当标量乘法可交换。

**范围**　由两式相等推出交换律，取纯虚数乘纯实数，需用加法左单位。由交换律推出两式相等时只须调换两个因子。

~~~text
∀ {A : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (a : A), D.add D.zero a = a) → ((∀ (p q : A × A), PhilosophyLean.Frege.Book.NewNumbers.fregeProduct D p q = PhilosophyLean.Russell.Book.Expansion.pairProduct D p q) ↔ ∀ (a b : A), D.mul a b = D.mul b a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (a : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.add A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) a) a) → Iff (∀ (p q : Prod A A), @Eq (Prod A A) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct A D p q) (@PhilosophyLean.Russell.Book.Expansion.pairProduct A D p q)) (∀ (a b : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D a b) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D b a))
~~~

</details>

## S43

`Recheck.Frege.CrossTerms.russellOrder`　[Lean 声明与证明](../checks/Frege.lean#L560) · [原条 1961](../entries/08-Frege.md#1961)

给定标量规则，另设右乘单位元不变，且连续两次用零减去所得数可复原。若编码 f 把有序对的乘积送到两码的运算结果，且同码的第一坐标相同，则同码当且仅当两坐标都相同，并且 p 与实数副本 a 同码当且仅当 p 的第一坐标是 a、第二坐标为零。

**范围**　改依罗素的次序，右乘 i 后的第一项仍为零减去原来的虚部。两种写法的差异只出现在第二项。

~~~text
∀ {A B : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (x : A), D.mul x D.unit = x) → (∀ (x : A), D.sub D.zero (D.sub D.zero x) = x) → ∀ (f : A × A → B) (m : B → B → B), (∀ (x y : A × A), f (PhilosophyLean.Russell.Book.Expansion.pairProduct D x y) = m (f x) (f y)) → (∀ (x y : A × A), f x = f y → x.fst = y.fst) → (∀ (x y : A × A), f x = f y ↔ x = y) ∧ ∀ (p : A × A) (a : A), f p = f (PhilosophyLean.Russell.Book.Expansion.realCopy D a) ↔ p.fst = a ∧ p.snd = D.zero
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (x : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D x (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.unit A D)) x) → (∀ (x : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) x)) x) → ∀ (f : Prod A A → B) (m : B → B → B), (∀ (x y : Prod A A), @Eq B (f (@PhilosophyLean.Russell.Book.Expansion.pairProduct A D x y)) (m (f x) (f y))) → (∀ (x y : Prod A A), @Eq B (f x) (f y) → @Eq A (@Prod.fst A A x) (@Prod.fst A A y)) → And (∀ (x y : Prod A A), Iff (@Eq B (f x) (f y)) (@Eq (Prod A A) x y)) (∀ (p : Prod A A) (a : A), Iff (@Eq B (f p) (f (@PhilosophyLean.Russell.Book.Expansion.realCopy A D a))) (And (@Eq A (@Prod.fst A A p) a) (@Eq A (@Prod.snd A A p) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D))))
~~~

</details>

## S44

`Recheck.Frege.CrossTerms.twoImaginaryFactors`　[Lean 声明与证明](../checks/Frege.lean#L577) · [原条 1961](../entries/08-Frege.md#1961)

取两纯虚数相乘，按弗雷格和罗素各自的次序，结果都在实轴上，坐标为 (0−bd,0)。

**范围**　《算术基础》§100 第 111 页与《数学哲学导论》第七章第 75 页。第二坐标中的两项各有一个零因子。这次代入只用零的运算律。

~~~text
∀ {A : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A) (b d : A), PhilosophyLean.Frege.Book.NewNumbers.fregeProduct D (PhilosophyLean.Russell.Book.Expansion.imagCopy D b) (PhilosophyLean.Russell.Book.Expansion.imagCopy D d) = PhilosophyLean.Russell.Book.Expansion.realCopy D (D.sub D.zero (D.mul b d)) ∧ PhilosophyLean.Russell.Book.Expansion.pairProduct D (PhilosophyLean.Russell.Book.Expansion.imagCopy D b) (PhilosophyLean.Russell.Book.Expansion.imagCopy D d) = PhilosophyLean.Russell.Book.Expansion.realCopy D (D.sub D.zero (D.mul b d))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A) (b d : A), And (@Eq (Prod A A) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct A D (@PhilosophyLean.Russell.Book.Expansion.imagCopy A D b) (@PhilosophyLean.Russell.Book.Expansion.imagCopy A D d)) (@PhilosophyLean.Russell.Book.Expansion.realCopy A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D b d)))) (@Eq (Prod A A) (@PhilosophyLean.Russell.Book.Expansion.pairProduct A D (@PhilosophyLean.Russell.Book.Expansion.imagCopy A D b) (@PhilosophyLean.Russell.Book.Expansion.imagCopy A D d)) (@PhilosophyLean.Russell.Book.Expansion.realCopy A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D b d))))
~~~

</details>

## S45

`Recheck.Frege.Cuts.boundNeeded`　[Lean 声明与证明](../checks/Frege.lean#L593) · [原条 1973](../entries/08-Frege.md#1973)

若去掉上界，全体正有理数也是开下段。给空段和全段各加一次全段，结果相同，两项自己却不同。

**范围**　和中计入原来的两段。被消去的共同一项若没有界，正有理增量永远也走不出去。

~~~text
PhilosophyLean.Frege.Book.Signed.sumCut PhilosophyLean.Russell.Book.Expansion.emptyCut Recheck.Frege.Cuts.everything = PhilosophyLean.Frege.Book.Signed.sumCut Recheck.Frege.Cuts.everything Recheck.Frege.Cuts.everything ∧ PhilosophyLean.Russell.Book.Expansion.emptyCut ≠ Recheck.Frege.Cuts.everything ∧ ¬∃ (p : PhilosophyLean.Russell.Book.Expansion.Pos), ∀ (a : PhilosophyLean.Russell.Book.Expansion.Pos), Recheck.Frege.Cuts.everything.val (PhilosophyLean.Russell.Book.Expansion.atRatio a) → PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio a) (PhilosophyLean.Russell.Book.Expansion.atRatio p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) (PhilosophyLean.Frege.Book.Signed.sumCut PhilosophyLean.Russell.Book.Expansion.emptyCut Recheck.Frege.Cuts.everything) (PhilosophyLean.Frege.Book.Signed.sumCut Recheck.Frege.Cuts.everything Recheck.Frege.Cuts.everything)) (And (@Ne (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) PhilosophyLean.Russell.Book.Expansion.emptyCut Recheck.Frege.Cuts.everything) (Not (@Exists PhilosophyLean.Russell.Book.Expansion.Pos fun (p : PhilosophyLean.Russell.Book.Expansion.Pos) => ∀ (a : PhilosophyLean.Russell.Book.Expansion.Pos), @Subtype.val (PhilosophyLean.Russell.Book.Expansion.Point → Prop) (fun (F : PhilosophyLean.Russell.Book.Expansion.Point → Prop) => @PhilosophyLean.Russell.Book.Segment PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt F) Recheck.Frege.Cuts.everything (PhilosophyLean.Russell.Book.Expansion.atRatio a) → PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Expansion.atRatio a) (PhilosophyLean.Russell.Book.Expansion.atRatio p))))
~~~

</details>

## S46

`Recheck.Frege.Cuts.agree`　[Lean 声明与证明](../checks/Frege.lean#L606) · [原条 1984](../entries/08-Frege.md#1984)

在由有界下段的差做成的标量上，两书的乘积给同一对坐标。

**范围**　此处调用已证的乘法交换律。这样可以使用共用的求逆证明。

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.Complex), PhilosophyLean.Frege.Book.NewNumbers.fregeProduct PhilosophyLean.Frege.Book.Signed.rules x y = PhilosophyLean.Russell.Book.Expansion.pairProduct PhilosophyLean.Frege.Book.Signed.rules x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.Complex), @Eq (Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.rules x y) (@PhilosophyLean.Russell.Book.Expansion.pairProduct PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.rules x y)
~~~

</details>

## S47

`Recheck.Frege.Cuts.directed`　[Lean 声明与证明](../checks/Frege.lean#L610) · [原条 2009](../entries/08-Frege.md#2009)

改用弗雷格的第二项次序，任一非零复数对给定的积仍有且仅有一个商。

**范围**　换序的根据在上一行，未由抽象标量参数直接获得。

~~~text
∀ (b c : PhilosophyLean.Frege.Book.Signed.Complex), b ≠ PhilosophyLean.Frege.Book.Signed.real 0 → ∃ (q : PhilosophyLean.Frege.Book.Signed.S × PhilosophyLean.Frege.Book.Signed.S), PhilosophyLean.Frege.Book.NewNumbers.fregeProduct PhilosophyLean.Frege.Book.Signed.rules b q = c ∧ ∀ (p : PhilosophyLean.Frege.Book.Signed.S × PhilosophyLean.Frege.Book.Signed.S), PhilosophyLean.Frege.Book.NewNumbers.fregeProduct PhilosophyLean.Frege.Book.Signed.rules b p = c → p = q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (b c : PhilosophyLean.Frege.Book.Signed.Complex), @Ne PhilosophyLean.Frege.Book.Signed.Complex b (PhilosophyLean.Frege.Book.Signed.real 0) → @Exists (Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S) fun (q : Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S) => And (@Eq (Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.rules b q) c) (∀ (p : Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S), @Eq (Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.rules b p) c → @Eq (Prod PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S) p q)
~~~

</details>

## S48

`Recheck.Frege.TwoSums.whenEqual`　[Lean 声明与证明](../checks/Frege.lean#L625) · [原条 2250](../entries/08-Frege.md#2250)

将成员逐对相加，和另收两原段的做法，所得下段相同恰在两段同为空或同为非空时。

**范围**　量化到所有开下段。罗素第 73 页的逐对定义若直接带进含零的表示，恰少掉一个加数是空段时的情形。

~~~text
∀ (X Y : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), Recheck.Frege.TwoSums.pairs X Y = PhilosophyLean.Frege.Book.Signed.sumCut X Y ↔ (Recheck.Frege.TwoSums.live X ↔ Recheck.Frege.TwoSums.live Y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X Y : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), Iff (@Eq (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) (Recheck.Frege.TwoSums.pairs X Y) (PhilosophyLean.Frege.Book.Signed.sumCut X Y)) (Iff (Recheck.Frege.TwoSums.live X) (Recheck.Frege.TwoSums.live Y))
~~~

</details>

## S49

`Recheck.Frege.TwoSums.zeroTest`　[Lean 声明与证明](../checks/Frege.lean#L656) · [原条 2260](../entries/08-Frege.md#2260)

与空段逐对相加永远得到空段，另收两原段则得到原来的左段。

**范围**　同一个空段在前一条规则下吸收整个加法，在后一条规则下才作零元。这与比值列是否含有零这个点还要分开。

~~~text
∀ (X : PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.lt), Recheck.Frege.TwoSums.pairs X PhilosophyLean.Russell.Book.Expansion.emptyCut = PhilosophyLean.Russell.Book.Expansion.emptyCut ∧ PhilosophyLean.Frege.Book.Signed.sumCut X PhilosophyLean.Russell.Book.Expansion.emptyCut = X
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X : @PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt), And (@Eq (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) (Recheck.Frege.TwoSums.pairs X PhilosophyLean.Russell.Book.Expansion.emptyCut) PhilosophyLean.Russell.Book.Expansion.emptyCut) (@Eq (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) (PhilosophyLean.Frege.Book.Signed.sumCut X PhilosophyLean.Russell.Book.Expansion.emptyCut) X)
~~~

</details>

## S50

`Recheck.Frege.NoReciprocal.unboundedAtZero`　[Lean 声明与证明](../checks/Frege.lean#L675) · [原条 2315](../entries/08-Frege.md#2315)

把倒数段的入段条件直接用于零，所有正比都通过，没有一个有上界的段与此条件相符。

**范围**　单给下闭和无最大点两条，可能做出过大的段。非零输入为倒数提供一个上界。

~~~text
(∀ (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Frege.Book.Signed.inverseEntry 0 p) ∧ ¬∃ (Y : PhilosophyLean.Frege.Book.Signed.M), ∀ (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Frege.Book.Signed.has Y p ↔ PhilosophyLean.Frege.Book.Signed.inverseEntry 0 p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Frege.Book.Signed.inverseEntry 0 p) (Not (@Exists PhilosophyLean.Frege.Book.Signed.M fun (Y : PhilosophyLean.Frege.Book.Signed.M) => ∀ (p : PhilosophyLean.Russell.Book.Expansion.Pos), Iff (PhilosophyLean.Frege.Book.Signed.has Y p) (PhilosophyLean.Frege.Book.Signed.inverseEntry 0 p)))
~~~

</details>

## S51

`Recheck.Frege.NoReciprocal.truncated`　[Lean 声明与证明](../checks/Frege.lean#L687) · [原条 2308](../entries/08-Frege.md#2308)

余段为空恰当 X 包含在 Y 内。因此若 Y 严格大于 X，从这个定义也读不出负差。

**范围**　在非负段里求解 Y 加 Z 等于 X 要求包含方向倒转。负数用段对的平衡类另造。

~~~text
∀ (X Y : PhilosophyLean.Frege.Book.Signed.M), PhilosophyLean.Frege.Book.Signed.residue X Y = 0 ↔ ∀ (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Frege.Book.Signed.has X p → PhilosophyLean.Frege.Book.Signed.has Y p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X Y : PhilosophyLean.Frege.Book.Signed.M), Iff (@Eq PhilosophyLean.Frege.Book.Signed.M (PhilosophyLean.Frege.Book.Signed.residue X Y) 0) (∀ (p : PhilosophyLean.Russell.Book.Expansion.Pos), PhilosophyLean.Frege.Book.Signed.has X p → PhilosophyLean.Frege.Book.Signed.has Y p)
~~~

</details>
