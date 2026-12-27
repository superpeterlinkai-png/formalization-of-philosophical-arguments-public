# 《算术基础》引文校读　加法、数列和复数的相等　·　Frege

[校记与原典位置](../Frege-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Frege.lean)

## S1

`Recheck.Frege.unchecked`　[Lean 声明与证明](../checks/Frege.lean#L11) · [原条 1788](../entries/08-Frege.md#1788)

只在旧演算增许从第一判断转写成第二判断，第二判断就获得分析证明，原演算里没有。

**范围**　两处的逻辑原理、专门律和事实表都相同。此处专门用一条未经审查的许可试探分类。

~~~text
PhilosophyLean.Frege.Book.Analytic Recheck.Frege.permissive false ∧ ¬PhilosophyLean.Frege.Book.Analytic PhilosophyLean.Frege.Book.Admission.twoSources false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Frege.Book.Analytic Bool Recheck.Frege.permissive false) (Not (@PhilosophyLean.Frege.Book.Analytic Bool PhilosophyLean.Frege.Book.Admission.twoSources false))
~~~

</details>

## S2

`Recheck.Frege.factTest`　[Lean 声明与证明](../checks/Frege.lean#L25) · [原条 1789](../entries/08-Frege.md#1789)

一棵证明树可作先天证明，恰好当它的所有支路都不含个别事实叶。

**范围**　旧演算以外的许可理由须先写进证明树，才会接受这项检查。

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P} (t : PhilosophyLean.Frege.Book.ProofTree S p), PhilosophyLean.Frege.Book.GeneralProof false t ↔ ¬Recheck.Frege.hasFact t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P} (t : @PhilosophyLean.Frege.Book.ProofTree P S p), Iff (@PhilosophyLean.Frege.Book.GeneralProof P S false p t) (Not (@Recheck.Frege.hasFact P S p t))
~~~

</details>

## S3

`Recheck.Frege.factRequired`　[Lean 声明与证明](../checks/Frege.lean#L32) · [原条 1789](../entries/08-Frege.md#1789)

对已有证明的判断，先天性失败恰好要求每一棵证明树用到个别事实。

**范围**　从双重否定回到肯定用了经典逻辑。有证明的限制用于避免把无证明者误读成后天真理。

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P}, PhilosophyLean.Frege.Book.ProofTree S p → (¬PhilosophyLean.Frege.Book.Apriori S p ↔ ∀ (t : PhilosophyLean.Frege.Book.ProofTree S p), Recheck.Frege.hasFact t)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type u_1} {S : PhilosophyLean.Frege.Book.Calculus P} {p : P}, @PhilosophyLean.Frege.Book.ProofTree P S p → Iff (Not (@PhilosophyLean.Frege.Book.Apriori P S p)) (∀ (t : @PhilosophyLean.Frege.Book.ProofTree P S p), @Recheck.Frege.hasFact P S p t)
~~~

</details>

## S4

`Recheck.Frege.translation`　[Lean 声明与证明](../checks/Frege.lean#L45) · [原条 1795](../entries/08-Frege.md#1795)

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

`Recheck.Frege.unitFixes`　[Lean 声明与证明](../checks/Frege.lean#L77) · [原条 1796](../entries/08-Frege.md#1796)

整数上的二元运算 f 逐项等于整数加法，当且仅当任意 a、b 都满足 f(a,b+1)=f(a,b)+1，且任意 a 都有 f(a,1)=a+1。

**范围**　以标准整数列作模型，给出存在性与唯一性。从这一重建不能断定作者在第 15 条已经写下证明。

~~~text
∀ (f : Int → Int → Int), (Recheck.Frege.moves f ∧ ∀ (a : Int), f a 1 = a + 1) ↔ f = fun (a b : Int) => a + b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Int → Int → Int), Iff (And (Recheck.Frege.moves f) (∀ (a : Int), @Eq Int (f a 1) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) a 1))) (@Eq (Int → Int → Int) f fun (a b : Int) => @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) a b)
~~~

</details>

## S6

`Recheck.Frege.bothDirections`　[Lean 声明与证明](../checks/Frege.lean#L89) · [原条 1796](../entries/08-Frege.md#1796)

若整数运算满足 f(a,b+1)=f(a,b)+1，且 f(a,1)=a+1，则对任意整数 a 有 f(a,0)=a 和 f(a,−1)=a−1。对任意自然数 a、b，把正整数写成下标加一，就有 f(a+1,b+1)=(a+1+b)+1。

**范围**　此处的 0 是整数零，旧式中的下标 0 对应正单位。

~~~text
∀ (f : Int → Int → Int), Recheck.Frege.moves f → (∀ (a : Int), f a 1 = a + 1) → (∀ (a : Int), f a 0 = a ∧ f a (-1) = a - 1) ∧ ∀ (a b : Nat), f (↑a + 1) (↑b + 1) = ↑(a + 1 + b) + 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Int → Int → Int), Recheck.Frege.moves f → (∀ (a : Int), @Eq Int (f a 1) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) a 1)) → And (∀ (a : Int), And (@Eq Int (f a 0) a) (@Eq Int (f a (-1)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) a 1))) (∀ (a b : Nat), @Eq Int (f (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (↑a) 1) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (↑b) 1)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (↑(@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a 1) b)) 1))
~~~

</details>

## S7

`Recheck.Frege.lineUnique`　[Lean 声明与证明](../checks/Frege.lean#L100) · [原条 1796](../entries/08-Frege.md#1796)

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

`Recheck.Frege.extraLine`　[Lean 声明与证明](../checks/Frege.lean#L114) · [原条 1796](../entries/08-Frege.md#1796)

两列并排，各自向前向后都无尽头。两种运算同意单位、后继和递推，在另一列上可以不同。

**范围**　这一改动撤去从一个单位生成全列的条件。格拉斯曼第 7 条按生成过程只取一列。

~~~text
let s := fun (x : Bool × Int) => (x.fst, x.snd + 1); let e := (true, 1); (∀ (x y : Bool × Int), s x = s y → x = y) ∧ (∀ (x : Bool × Int), ∃ (y : Bool × Int), s y = x) ∧ ∃ (f : Bool × Int → Bool × Int → Bool × Int), ∃ (g : Bool × Int → Bool × Int → Bool × Int), (∀ (x : Bool × Int), f x e = s x) ∧ (∀ (x : Bool × Int), g x e = s x) ∧ (∀ (x y : Bool × Int), f x (s y) = s (f x y)) ∧ (∀ (x y : Bool × Int), g x (s y) = s (g x y)) ∧ f ≠ g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let s := fun (x : Prod Bool Int) => @Prod.mk Bool Int (@Prod.fst Bool Int x) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Prod.snd Bool Int x) 1); let e := @Prod.mk Bool Int true 1; And (∀ (x y : Prod Bool Int), @Eq (Prod Bool Int) (s x) (s y) → @Eq (Prod Bool Int) x y) (And (∀ (x : Prod Bool Int), @Exists (Prod Bool Int) fun (y : Prod Bool Int) => @Eq (Prod Bool Int) (s y) x) (@Exists (Prod Bool Int → Prod Bool Int → Prod Bool Int) fun (f : Prod Bool Int → Prod Bool Int → Prod Bool Int) => @Exists (Prod Bool Int → Prod Bool Int → Prod Bool Int) fun (g : Prod Bool Int → Prod Bool Int → Prod Bool Int) => And (∀ (x : Prod Bool Int), @Eq (Prod Bool Int) (f x e) (s x)) (And (∀ (x : Prod Bool Int), @Eq (Prod Bool Int) (g x e) (s x)) (And (∀ (x y : Prod Bool Int), @Eq (Prod Bool Int) (f x (s y)) (s (f x y))) (And (∀ (x y : Prod Bool Int), @Eq (Prod Bool Int) (g x (s y)) (s (g x y))) (@Ne (Prod Bool Int → Prod Bool Int → Prod Bool Int) f g))))))
~~~

</details>

## S9

`Recheck.Frege.thousand`　[Lean 声明与证明](../checks/Frege.lean#L140) · [原条 1833](../entries/08-Frege.md#1833)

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

`Recheck.Frege.recoverPairs`　[Lean 声明与证明](../checks/Frege.lean#L148) · [原条 1834](../entries/08-Frege.md#1834)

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

`Recheck.Frege.straight`　[Lean 声明与证明](../checks/Frege.lean#L161) · [原条 1841](../entries/08-Frege.md#1841)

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

`Recheck.Frege.noBridge`　[Lean 声明与证明](../checks/Frege.lean#L173) · [原条 1841](../entries/08-Frege.md#1841)

只给角和而不给等边与等角的关系，给一例贴上等边标签仍可令三角为九十、六十、三十度。

**范围**　反例只试孤立谓词的效力，不把这些角的三角形当作欧氏等边三角形。

~~~text
∃ (E : Unit → Prop), ∃ (p : Unit → Nat), ∃ (q : Unit → Nat), ∃ (r : Unit → Nat), (∀ (x : Unit), p x + q x + r x = 180) ∧ ∃ (x : Unit), E x ∧ p x = 90 ∧ p x ≠ q x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Prop) fun (E : Unit → Prop) => @Exists (Unit → Nat) fun (p : Unit → Nat) => @Exists (Unit → Nat) fun (q : Unit → Nat) => @Exists (Unit → Nat) fun (r : Unit → Nat) => And (∀ (x : Unit), @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (p x) (q x)) (r x)) 180) (@Exists Unit fun (x : Unit) => And (E x) (And (@Eq Nat (p x) 90) (@Ne Nat (p x) (q x))))
~~~

</details>

## S13

`Recheck.Frege.fourMarks`　[Lean 声明与证明](../checks/Frege.lean#L182) · [原条 1846](../entries/08-Frege.md#1846)

把 Zahl 的四个字母位置各自成组，依次删去所指的四组，按第 55 节的整句规则能说四。

**范围**　在已有「两个划分都覆盖全词而字母组不数为一」之外，明确给出四个不同的见证。没有假定字形等同于位置。

~~~text
PhilosophyLean.Frege.Book.Context.says 4 Recheck.Frege.marks
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Frege.Book.Context.says (Fin 4 → Prop) 4 Recheck.Frege.marks
~~~

</details>

## S14

`Recheck.Frege.threePictures`　[Lean 声明与证明](../checks/Frege.lean#L200) · [原条 1857](../entries/08-Frege.md#1857)

第一组名字以自然数为标记且各指自身，第二组只有一个名字，指零。若改让两组名字都只在两个布尔值中取所指，则无论分别怎样取，都不能保持每一个句子的原有真值。

**范围**　证明只用第一组里零、一、二的相等句，第二组的赋值任意。

~~~text
∀ (i : Nat → Bool) (j : Unit → Bool), ¬∀ (p : PhilosophyLean.Frege.Book.Context.Sentence Nat Unit), PhilosophyLean.Frege.Book.Context.truth id (fun (x : Unit) => 0) p ↔ PhilosophyLean.Frege.Book.Context.truth i j p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i : Nat → Bool) (j : Unit → Bool), Not (∀ (p : PhilosophyLean.Frege.Book.Context.Sentence Nat Unit), Iff (@PhilosophyLean.Frege.Book.Context.truth Nat Nat Unit (@id Nat) (fun (x : Unit) => 0) p) (@PhilosophyLean.Frege.Book.Context.truth Nat Bool Unit i j p))
~~~

</details>

## S15

`Recheck.Frege.allBelowOne`　[Lean 声明与证明](../checks/Frege.lean#L210) · [原条 1890](../entries/08-Frege.md#1890)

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

`Recheck.Frege.noEnumeration`　[Lean 声明与证明](../checks/Frege.lean#L217) · [原条 1915](../entries/08-Frege.md#1915)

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

`Recheck.Frege.labelConvention`　[Lean 声明与证明](../checks/Frege.lean#L243) · [原条 1915](../entries/08-Frege.md#1915)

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

`Recheck.Frege.detachedLabel`　[Lean 声明与证明](../checks/Frege.lean#L249) · [原条 2540](../entries/09-Russell.md#2540)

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

`Recheck.Frege.agreementAfter`　[Lean 声明与证明](../checks/Frege.lean#L255) · [原条 2828](../entries/09-Russell.md#2828)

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

`Recheck.Frege.noFinalStage`　[Lean 声明与证明](../checks/Frege.lean#L260) · [原条 2828](../entries/09-Russell.md#2828)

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

`Recheck.Frege.afterAny`　[Lean 声明与证明](../checks/Frege.lean#L267) · [原条 2549](../entries/09-Russell.md#2549)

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

`Recheck.Frege.afterTheOdds`　[Lean 声明与证明](../checks/Frege.lean#L275) · [原条 1915](../entries/08-Frege.md#1915)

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

`Recheck.Frege.wellOrderedDifference`　[Lean 声明与证明](../checks/Frege.lean#L288) · [原条 1915](../entries/08-Frege.md#1915)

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

`Recheck.Frege.extensionalShortcut`　[Lean 声明与证明](../checks/Frege.lean#L315) · [原条 1931](../entries/08-Frege.md#1931)

旧的 D 标在 Lean 命题上。允许从外部用命题外延性改写时，D p 与 p 等价。

**范围**　这不说明书中各式用了这条捷径，只说明由结论的类型本身读不出推演历史。另见 Replay.lean 逐行重演。

~~~text
∀ (p : Prop), PhilosophyLean.Frege.Book.Original133.D p ↔ p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Prop), Iff (PhilosophyLean.Frege.Book.Original133.D p) p
~~~

</details>

## S25

`Recheck.Frege.outsideHollow`　[Lean 声明与证明](../checks/Frege.lean#L332) · [原条 2165](../entries/08-Frege.md#2165)

若硬把外置的 d 当作另给的参数，75 印本条件可以成立，而遗传性失败。

**范围**　原来的德文字母离开辖域本无此用法。这里用二元小模型检查把它另当参数的后果。

~~~text
∃ (t : Bool), (∀ (a : Bool), Recheck.Frege.painted t → ∀ (d : Bool), Recheck.Frege.wipe d a → Recheck.Frege.painted a) ∧ ¬PhilosophyLean.Frege.Book.Original133.H Recheck.Frege.wipe Recheck.Frege.painted
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists Bool fun (t : Bool) => And (∀ (a : Bool), Recheck.Frege.painted t → ∀ (d : Bool), Recheck.Frege.wipe d a → Recheck.Frege.painted a) (Not (@PhilosophyLean.Frege.Book.Original133.H Bool Recheck.Frege.wipe Recheck.Frege.painted))
~~~

</details>

## S26

`Recheck.Frege.closeBoth`　[Lean 声明与证明](../checks/Frege.lean#L341) · [原条 2165](../entries/08-Frege.md#2165)

把两个全称全移到前面、又把两处 d 一起约束，所得判断和第 69 式规定的遗传性等价。

**范围**　这是带有辖域改动的另一种修补。不能凭全称交换解释原图中游离的 d。

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop), (∀ (a d : X), q d → r d a → q a) ↔ PhilosophyLean.Frege.Book.Original133.H r q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (r : X → X → Prop) (q : X → Prop), Iff (∀ (a d : X), q d → r d a → q a) (@PhilosophyLean.Frege.Book.Original133.H X r q)
~~~

</details>

## S27

`Recheck.Frege.wrongArgument`　[Lean 声明与证明](../checks/Frege.lean#L346) · [原条 2171](../entries/08-Frege.md#2171)

若把 74 的末项误抄为 F(x)，只取末一段概括，所得断定可真而第一层不满足 F。

**范围**　这里单独检查 64 页正文所指的子式。前面完整判断另有遗传性条件。

~~~text
(∀ (y : Bool), Recheck.Frege.wipe true y → Recheck.Frege.painted true) ∧ ¬PhilosophyLean.Frege.Book.Original133.Y Recheck.Frege.wipe true Recheck.Frege.painted
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (y : Bool), Recheck.Frege.wipe true y → Recheck.Frege.painted true) (Not (@PhilosophyLean.Frege.Book.Original133.Y Bool Recheck.Frege.wipe true Recheck.Frege.painted))
~~~

</details>

## S28

`Recheck.Frege.mismatchedEndpoint`　[Lean 声明与证明](../checks/Frege.lean#L351) · [原条 2195](../entries/08-Frege.md#2195)

若 106 的换字实例上支用 v 下支用 y，y 跟随 z 无法保证 v 属于始于 z 的系列。

**范围**　取只有从假回到假的一条边。印本 74 页旁注的换字和 107 所用的条件都要求这两处同为 v。

~~~text
PhilosophyLean.Frege.Book.Original133.S Recheck.Frege.dot false false ∧ ¬PhilosophyLean.Frege.Book.Original133.W Recheck.Frege.dot false true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Frege.Book.Original133.S Bool Recheck.Frege.dot false false) (Not (@PhilosophyLean.Frege.Book.Original133.W Bool Recheck.Frege.dot false true))
~~~

</details>

## S29

`Recheck.Frege.twoWays`　[Lean 声明与证明](../checks/Frege.lean#L364) · [原条 1941](../entries/08-Frege.md#1941)

真与假互换的关系是单值的。真跟随假，假跟随自身，也跟随真。真与假有别，并满足如下条件，若彼此均不跟随对方，假就等于真。

**范围**　末一条件 C 在这里由已经成立的跟随关系保证。由单值性推到严格的先后次序，仍需排除这类环。

~~~text
PhilosophyLean.Frege.Book.Original133.U Recheck.Frege.flip ∧ PhilosophyLean.Frege.Book.Original133.S Recheck.Frege.flip false true ∧ PhilosophyLean.Frege.Book.Original133.S Recheck.Frege.flip false false ∧ PhilosophyLean.Frege.Book.Original133.S Recheck.Frege.flip true false ∧ true ≠ false ∧ PhilosophyLean.Frege.Book.Original133.C Recheck.Frege.flip true false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Frege.Book.Original133.U Bool Recheck.Frege.flip) (And (@PhilosophyLean.Frege.Book.Original133.S Bool Recheck.Frege.flip false true) (And (@PhilosophyLean.Frege.Book.Original133.S Bool Recheck.Frege.flip false false) (And (@PhilosophyLean.Frege.Book.Original133.S Bool Recheck.Frege.flip true false) (And (@Ne Bool true false) (@PhilosophyLean.Frege.Book.Original133.C Bool Recheck.Frege.flip true false)))))
~~~

</details>

## S30

`Recheck.Frege.noneOut`　[Lean 声明与证明](../checks/Frege.lean#L374) · [原条 2202](../entries/08-Frege.md#2202)

在两个布尔值上恒假的关系 r 是单值的。每个输入都没有输出，且任意 x、y 都不满足由 r 定义的严格后继关系 S。

**范围**　同时给出没有一步可走就没有任何跟随者的证明。全称式 115 没有给出总性。

~~~text
let r := fun (x x : Bool) => False; PhilosophyLean.Frege.Book.Original133.U r ∧ (∀ (x : Bool), ¬∃ (y : Bool), r x y) ∧ ∀ (x y : Bool), ¬PhilosophyLean.Frege.Book.Original133.S r x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let r := fun (x x : Bool) => False; And (@PhilosophyLean.Frege.Book.Original133.U Bool r) (And (∀ (x : Bool), Not (@Exists Bool fun (y : Bool) => r x y)) (∀ (x y : Bool), Not (@PhilosophyLean.Frege.Book.Original133.S Bool r x y)))
~~~

</details>

## S31

`Recheck.Frege.Hankel.twoTables`　[Lean 声明与证明](../checks/Frege.lean#L389) · [原条 1959](../entries/08-Frege.md#1959)

表一给自变量加一，表二取前驱。先作表一再作表二处处还原，颠倒次序就在零处失败。

**范围**　这里单看汉克尔式 (1) 加上全域单值。若「单义」已指每道逆问题恰有一解，就得改用紧接的加强读法。

~~~text
(∀ (a : Nat), Nat → a.succ.pred = a) ∧ ¬∀ (a : Nat), Nat → a.pred.succ = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (a : Nat), Nat → @Eq Nat a.succ.pred a) (Not (∀ (a : Nat), Nat → @Eq Nat a.pred.succ a))
~~~

</details>

## S32

`Recheck.Frege.Hankel.secondLaw`　[Lean 声明与证明](../checks/Frege.lean#L395) · [原条 1959](../entries/08-Frege.md#1959)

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

`Recheck.Frege.Hankel.modulus`　[Lean 声明与证明](../checks/Frege.lean#L405) · [原条 1959](../entries/08-Frege.md#1959)

给定 a。若对任意 x、b 有 t(l(x,b),b)=x 和 l(t(x,b),b)=x，且 t 可结合，固定第一项时可由结果确定第二项，则 l(a,a) 是双侧单位元，对每个 b 都有 l(b,b)=l(a,a)，每个右单位也都等于 l(a,a)。

**范围**　汉克尔 23 页另设一个单位。这里从更早给出的两式与「完全单义」读法补出存在和唯一，完全没有用交换律。

~~~text
∀ {A : Type u_1} (a : A) (t l : A → A → A), (∀ (x b : A), t (l x b) b = x) → (∀ (x b : A), l (t x b) b = x) → (∀ (x y z : A), t (t x y) z = t x (t y z)) → (∀ (x y z : A), t x y = t x z → y = z) → Recheck.Frege.Hankel.neutral t (l a a) ∧ (∀ (b : A), l b b = l a a) ∧ ∀ (n : A), (∀ (x : A), t x n = x) → n = l a a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a : A) (t l : A → A → A), (∀ (x b : A), @Eq A (t (l x b) b) x) → (∀ (x b : A), @Eq A (l (t x b) b) x) → (∀ (x y z : A), @Eq A (t (t x y) z) (t x (t y z))) → (∀ (x y z : A), @Eq A (t x y) (t x z) → @Eq A y z) → And (@Recheck.Frege.Hankel.neutral A t (l a a)) (And (∀ (b : A), @Eq A (l b b) (l a a)) (∀ (n : A), (∀ (x : A), @Eq A (t x n) x) → @Eq A n (l a a)))
~~~

</details>

## S34

`Recheck.Frege.Hankel.empty`　[Lean 声明与证明](../checks/Frege.lean#L421) · [原条 1959](../entries/08-Frege.md#1959)

在空域令 t(x,b)=x。则 t(t(x,b),b)=x 普遍成立，t 可结合，同一第一参数下可消去它来确定第二参数，且没有双侧单位元。

**范围**　上条至少取出一个 a 确有用处。

~~~text
let t := fun (x x_1 : Empty) => x; (∀ (x b : Empty), t (t x b) b = x) ∧ (∀ (x y z : Empty), t (t x y) z = t x (t y z)) ∧ (∀ (x y z : Empty), t x y = t x z → y = z) ∧ ¬∃ (n : Empty), Recheck.Frege.Hankel.neutral t n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let t := fun (x x_1 : Empty) => x; And (∀ (x b : Empty), @Eq Empty (t (t x b) b) x) (And (∀ (x y z : Empty), @Eq Empty (t (t x y) z) (t x (t y z))) (And (∀ (x y z : Empty), @Eq Empty (t x y) (t x z) → @Eq Empty y z) (Not (@Exists Empty fun (n : Empty) => @Recheck.Frege.Hankel.neutral Empty t n))))
~~~

</details>

## S35

`Recheck.Frege.Hankel.lopsided`　[Lean 声明与证明](../checks/Frege.lean#L428) · [原条 1959](../entries/08-Frege.md#1959)

在布尔域取 t(x,b)=x。则 t(t(x,b),b)=x，t 可结合，每项都是右单位，但没有双侧单位元。

**范围**　少了汉克尔 22–23 页对第二位置的要求，不能直接从第一位置移过去。

~~~text
let t := fun (x x_1 : Bool) => x; (∀ (x b : Bool), t (t x b) b = x) ∧ (∀ (x y z : Bool), t (t x y) z = t x (t y z)) ∧ (∀ (n x : Bool), t x n = x) ∧ ¬∃ (n : Bool), Recheck.Frege.Hankel.neutral t n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let t := fun (x x_1 : Bool) => x; And (∀ (x b : Bool), @Eq Bool (t (t x b) b) x) (And (∀ (x y z : Bool), @Eq Bool (t (t x y) z) (t x (t y z))) (And (∀ (n x : Bool), @Eq Bool (t x n) x) (Not (@Exists Bool fun (n : Bool) => @Recheck.Frege.Hankel.neutral Bool t n))))
~~~

</details>

## S36

`Recheck.Frege.Hankel.twice`　[Lean 声明与证明](../checks/Frege.lean#L436)

任取整数 n，把 5 和 6 对调而其余数不动，连续做两次仍得 n。

**范围**　这一对调的逆就是它自身。

~~~text
∀ (n : Int), Recheck.Frege.Hankel.swap56 (Recheck.Frege.Hankel.swap56 n) = n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Int), @Eq Int (Recheck.Frege.Hankel.swap56 (Recheck.Frege.Hankel.swap56 n)) n
~~~

</details>

## S37

`Recheck.Frege.Hankel.law`　[Lean 声明与证明](../checks/Frege.lean#L443)

对任意整数 x、y，用改变后的加法算得结果再对调 5 和 6，等于先对两个输入分别对调 5 和 6，再作普通加法。

**范围**　通过对调整张表给旧运算换一种记号，结果仍可由旧表算出。

~~~text
∀ (x y : Int), Recheck.Frege.Hankel.swap56 (Recheck.Frege.Hankel.changed x y) = Recheck.Frege.Hankel.swap56 x + Recheck.Frege.Hankel.swap56 y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : Int), @Eq Int (Recheck.Frege.Hankel.swap56 (Recheck.Frege.Hankel.changed x y)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Recheck.Frege.Hankel.swap56 x) (Recheck.Frege.Hankel.swap56 y))
~~~

</details>

## S38

`Recheck.Frege.Hankel.sharedZero`　[Lean 声明与证明](../checks/Frege.lean#L446) · [原条 1959](../entries/08-Frege.md#1959)

通常的整数加法和改过的运算 changed 都可结合、可交换、能唯一逆求第一项，都以零为双侧单位元。按 changed 算，1 加 1 得 2，1 加 2 得 3，2 加 3 得 6，4 加 1 不等于 5。按通常加法 2 加 3 得 5。

**范围**　第二张表由对调 5、6 搬运而来。若要求每项加一都给旧后继，这张表就不合格。

~~~text
PhilosophyLean.Frege.Book.Other.additionTest Int.add ∧ PhilosophyLean.Frege.Book.Other.additionTest Recheck.Frege.Hankel.changed ∧ Recheck.Frege.Hankel.neutral Int.add 0 ∧ Recheck.Frege.Hankel.neutral Recheck.Frege.Hankel.changed 0 ∧ Recheck.Frege.Hankel.changed 1 1 = 2 ∧ Recheck.Frege.Hankel.changed 1 2 = 3 ∧ Int.add 2 3 = 5 ∧ Recheck.Frege.Hankel.changed 2 3 = 6 ∧ Recheck.Frege.Hankel.changed 4 1 ≠ 5
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (PhilosophyLean.Frege.Book.Other.additionTest Int.add) (And (PhilosophyLean.Frege.Book.Other.additionTest Recheck.Frege.Hankel.changed) (And (@Recheck.Frege.Hankel.neutral Int Int.add 0) (And (@Recheck.Frege.Hankel.neutral Int Recheck.Frege.Hankel.changed 0) (And (@Eq Int (Recheck.Frege.Hankel.changed 1 1) 2) (And (@Eq Int (Recheck.Frege.Hankel.changed 1 2) 3) (And (@Eq Int (Int.add 2 3) 5) (And (@Eq Int (Recheck.Frege.Hankel.changed 2 3) 6) (@Ne Int (Recheck.Frege.Hankel.changed 4 1) 5))))))))
~~~

</details>

## S39

`Recheck.Frege.Kossak.swap`　[Lean 声明与证明](../checks/Frege.lean#L480) · [原条 1960](../entries/08-Frege.md#1960)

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

`Recheck.Frege.Kossak.noChoice`　[Lean 声明与证明](../checks/Frege.lean#L494) · [原条 1958](../entries/08-Frege.md#1958)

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

`Recheck.Frege.Kossak.compareCodes`　[Lean 声明与证明](../checks/Frege.lean#L513) · [原条 1961](../entries/08-Frege.md#1961)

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

`Recheck.Frege.CrossTerms.orderTest`　[Lean 声明与证明](../checks/Frege.lean#L553) · [原条 1961](../entries/08-Frege.md#1961)

在所列标量运算规则下，若零是加法左单位，则两种有序对乘积对任意输入都相等，当且仅当标量乘法可交换。

**范围**　前一方向不要求这个额外的加法条件。后一方向取纯虚数乘纯实数。

~~~text
∀ {A : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (a : A), D.add D.zero a = a) → ((∀ (p q : A × A), PhilosophyLean.Frege.Book.NewNumbers.fregeProduct D p q = PhilosophyLean.Russell.Book.Expansion.pairProduct D p q) ↔ ∀ (a b : A), D.mul a b = D.mul b a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (a : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.add A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) a) a) → Iff (∀ (p q : Prod A A), @Eq (Prod A A) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct A D p q) (@PhilosophyLean.Russell.Book.Expansion.pairProduct A D p q)) (∀ (a b : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D a b) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D b a))
~~~

</details>

## S43

`Recheck.Frege.CrossTerms.russellOrder`　[Lean 声明与证明](../checks/Frege.lean#L564) · [原条 1961](../entries/08-Frege.md#1961)

给定标量规则，另设右乘单位元不变，且连续两次用零减去所得数可复原。若编码 f 把有序对的乘积送到两码的运算结果，且同码的第一坐标相同，则同码当且仅当两坐标都相同，并且 p 与实数副本 a 同码当且仅当 p 的第一坐标是 a、第二坐标为零。

**范围**　验证保留旧证的条件。证明只取右乘 i 后的第一项，不能由此声称两种乘法在任意这类标量上一样。

~~~text
∀ {A B : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (x : A), D.mul x D.unit = x) → (∀ (x : A), D.sub D.zero (D.sub D.zero x) = x) → ∀ (f : A × A → B) (m : B → B → B), (∀ (x y : A × A), f (PhilosophyLean.Russell.Book.Expansion.pairProduct D x y) = m (f x) (f y)) → (∀ (x y : A × A), f x = f y → x.fst = y.fst) → (∀ (x y : A × A), f x = f y ↔ x = y) ∧ ∀ (p : A × A) (a : A), f p = f (PhilosophyLean.Russell.Book.Expansion.realCopy D a) ↔ p.fst = a ∧ p.snd = D.zero
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (D : PhilosophyLean.Russell.Book.Expansion.ScalarRules A), (∀ (x : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul A D x (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.unit A D)) x) → (∀ (x : A), @Eq A (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub A D (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D) x)) x) → ∀ (f : Prod A A → B) (m : B → B → B), (∀ (x y : Prod A A), @Eq B (f (@PhilosophyLean.Russell.Book.Expansion.pairProduct A D x y)) (m (f x) (f y))) → (∀ (x y : Prod A A), @Eq B (f x) (f y) → @Eq A (@Prod.fst A A x) (@Prod.fst A A y)) → And (∀ (x y : Prod A A), Iff (@Eq B (f x) (f y)) (@Eq (Prod A A) x y)) (∀ (p : Prod A A) (a : A), Iff (@Eq B (f p) (f (@PhilosophyLean.Russell.Book.Expansion.realCopy A D a))) (And (@Eq A (@Prod.fst A A p) a) (@Eq A (@Prod.snd A A p) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero A D))))
~~~

</details>

## S44

`Recheck.Frege.CrossTerms.orderMatters`　[Lean 声明与证明](../checks/Frege.lean#L593) · [原条 1961](../entries/08-Frege.md#1961)

即便再有右单位、负负还原和乘法结合律，(0,2) 乘 (3,0) 在两式下也能分别算出 (0,2) 和 (0,3)。

**范围**　乘法在第二项非零时只取第一项。模型用来检查未要求交换的抽象版本。两位作者实际使用的实数都不会这样算。

~~~text
(∀ (x : Int), Recheck.Frege.CrossTerms.skew.mul x Recheck.Frege.CrossTerms.skew.unit = x) ∧ (∀ (x : Int), Recheck.Frege.CrossTerms.skew.sub Recheck.Frege.CrossTerms.skew.zero (Recheck.Frege.CrossTerms.skew.sub Recheck.Frege.CrossTerms.skew.zero x) = x) ∧ (∀ (x y z : Int), Recheck.Frege.CrossTerms.skew.mul (Recheck.Frege.CrossTerms.skew.mul x y) z = Recheck.Frege.CrossTerms.skew.mul x (Recheck.Frege.CrossTerms.skew.mul y z)) ∧ PhilosophyLean.Frege.Book.NewNumbers.fregeProduct Recheck.Frege.CrossTerms.skew (0, 2) (3, 0) = (0, 2) ∧ PhilosophyLean.Russell.Book.Expansion.pairProduct Recheck.Frege.CrossTerms.skew (0, 2) (3, 0) = (0, 3)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x : Int), @Eq Int (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul Int Recheck.Frege.CrossTerms.skew x (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.unit Int Recheck.Frege.CrossTerms.skew)) x) (And (∀ (x : Int), @Eq Int (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub Int Recheck.Frege.CrossTerms.skew (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero Int Recheck.Frege.CrossTerms.skew) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.sub Int Recheck.Frege.CrossTerms.skew (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.zero Int Recheck.Frege.CrossTerms.skew) x)) x) (And (∀ (x y z : Int), @Eq Int (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul Int Recheck.Frege.CrossTerms.skew (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul Int Recheck.Frege.CrossTerms.skew x y) z) (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul Int Recheck.Frege.CrossTerms.skew x (@PhilosophyLean.Russell.Book.Expansion.ScalarRules.mul Int Recheck.Frege.CrossTerms.skew y z))) (And (@Eq (Prod Int Int) (@PhilosophyLean.Frege.Book.NewNumbers.fregeProduct Int Recheck.Frege.CrossTerms.skew (@Prod.mk Int Int 0 2) (@Prod.mk Int Int 3 0)) (@Prod.mk Int Int 0 2)) (@Eq (Prod Int Int) (@PhilosophyLean.Russell.Book.Expansion.pairProduct Int Recheck.Frege.CrossTerms.skew (@Prod.mk Int Int 0 2) (@Prod.mk Int Int 3 0)) (@Prod.mk Int Int 0 3)))))
~~~

</details>

## S45

`Recheck.Frege.Cuts.boundNeeded`　[Lean 声明与证明](../checks/Frege.lean#L612) · [原条 1973](../entries/08-Frege.md#1973)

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

`Recheck.Frege.Cuts.agree`　[Lean 声明与证明](../checks/Frege.lean#L625) · [原条 1984](../entries/08-Frege.md#1984)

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

`Recheck.Frege.Cuts.directed`　[Lean 声明与证明](../checks/Frege.lean#L629) · [原条 2009](../entries/08-Frege.md#2009)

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

`Recheck.Frege.TwoSums.whenEqual`　[Lean 声明与证明](../checks/Frege.lean#L644) · [原条 2250](../entries/08-Frege.md#2250)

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

`Recheck.Frege.TwoSums.zeroTest`　[Lean 声明与证明](../checks/Frege.lean#L675) · [原条 2260](../entries/08-Frege.md#2260)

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

`Recheck.Frege.NoReciprocal.unboundedAtZero`　[Lean 声明与证明](../checks/Frege.lean#L694) · [原条 2315](../entries/08-Frege.md#2315)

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

`Recheck.Frege.NoReciprocal.truncated`　[Lean 声明与证明](../checks/Frege.lean#L706) · [原条 2308](../entries/08-Frege.md#2308)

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
