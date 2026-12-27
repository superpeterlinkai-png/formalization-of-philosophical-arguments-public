# 罗素《数学哲学导论》与所引原书的公式校读　·　Russell

[校记与原典位置](../Russell-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Russell.lean)

## S1

`Recheck.Russell.Peano.inductionScope`　[Lean 声明与证明](../checks/Russell.lean#L19) · [原条 2365](../entries/09-Russell.md#2365)

首项属于数域、数域对后继封闭时，两种归纳条款等值。

**范围**　在较宽的传递条款上取数域与测试类的交。证明可直接构造。

~~~text
∀ {A : Type u_1} (N : A → Prop) (z : A) (s : A → A), N z → (∀ (x : A), N x → N (s x)) → (Recheck.Russell.Peano.classInd N z s ↔ Recheck.Russell.Peano.onNumbers N z s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (N : A → Prop) (z : A) (s : A → A), N z → (∀ (x : A), N x → N (s x)) → Iff (@Recheck.Russell.Peano.classInd A N z s) (@Recheck.Russell.Peano.onNumbers A N z s)
~~~

</details>

## S2

`Recheck.Russell.Peano.omitZero`　[Lean 声明与证明](../checks/Russell.lean#L30) · [原条 2365](../entries/09-Russell.md#2365)

删去零，仍令后继为加一。按测试类中每一项来传递，除零属于数域外其余四条成立。只对数传递则归纳也失效。

**范围**　皮亚诺 1908 年第 28 页第五个试验。测试类只收零即能看出差别。

~~~text
let N := fun (n : Nat) => 0 < n; ¬N 0 ∧ (∀ (n : Nat), N n → N (n + 1)) ∧ (∀ (n m : Nat), N n → N m → n + 1 = m + 1 → n = m) ∧ (∀ (n : Nat), N n → n + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ ¬Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (n : Nat) => @LT.lt Nat instLTNat 0 n; And (Not (N 0)) (And (∀ (n : Nat), N n → N (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (And (∀ (n m : Nat), N n → N m → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) m 1) → @Eq Nat n m) (And (∀ (n : Nat), N n → @Ne Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) 0) (And (@Recheck.Russell.Peano.classInd Nat N 0 Nat.succ) (Not (@Recheck.Russell.Peano.onNumbers Nat N 0 Nat.succ))))))
~~~

</details>

## S3

`Recheck.Russell.Peano.missingThree`　[Lean 声明与证明](../checks/Russell.lean#L44) · [原条 2365](../entries/09-Russell.md#2365)

零、一、二的域保留起点、后继单射、首项不在像中和两种归纳。只有后继封闭失败。

**范围**　令二的后继仍取域外的三，故环境不能只用三元型。

~~~text
let N := fun (n : Nat) => n < 3; N 0 ∧ (¬∀ (n : Nat), N n → N (n + 1)) ∧ (∀ (n m : Nat), N n → N m → n + 1 = m + 1 → n = m) ∧ (∀ (n : Nat), N n → n + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (n : Nat) => @LT.lt Nat instLTNat n 3; And (N 0) (And (Not (∀ (n : Nat), N n → N (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) (And (∀ (n m : Nat), N n → N m → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) m 1) → @Eq Nat n m) (And (∀ (n : Nat), N n → @Ne Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) 0) (And (@Recheck.Russell.Peano.classInd Nat N 0 Nat.succ) (@Recheck.Russell.Peano.onNumbers Nat N 0 Nat.succ)))))
~~~

</details>

## S4

`Recheck.Russell.Peano.addedCopy`　[Lean 声明与证明](../checks/Russell.lean#L63) · [原条 2365](../entries/09-Russell.md#2365)

并排放两条自然进列，给定第一列的零。前四条成立，归纳失败。

**范围**　1898 年所举 N₀ 与 i＋N₀。只用到两列不交和逐列取后继。

~~~text
let N := fun (x : Bool × Nat) => True; let z := (false, 0); N z ∧ (∀ (x : Bool × Nat), N x → N (Recheck.Russell.Peano.next x)) ∧ (∀ (x y : Bool × Nat), N x → N y → Recheck.Russell.Peano.next x = Recheck.Russell.Peano.next y → x = y) ∧ (∀ (x : Bool × Nat), N x → Recheck.Russell.Peano.next x ≠ z) ∧ ¬Recheck.Russell.Peano.classInd N z Recheck.Russell.Peano.next
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (x : Prod Bool Nat) => True; let z := @Prod.mk Bool Nat false 0; And (N z) (And (∀ (x : Prod Bool Nat), N x → N (Recheck.Russell.Peano.next x)) (And (∀ (x y : Prod Bool Nat), N x → N y → @Eq (Prod Bool Nat) (Recheck.Russell.Peano.next x) (Recheck.Russell.Peano.next y) → @Eq (Prod Bool Nat) x y) (And (∀ (x : Prod Bool Nat), N x → @Ne (Prod Bool Nat) (Recheck.Russell.Peano.next x) z) (Not (@Recheck.Russell.Peano.classInd (Prod Bool Nat) N z Recheck.Russell.Peano.next)))))
~~~

</details>

## S5

`Recheck.Russell.Peano.repeats`　[Lean 声明与证明](../checks/Russell.lean#L80) · [原条 2365](../entries/09-Russell.md#2365)

零、一、一、……用两项和常值后继实现。起点、封闭、不回到零、归纳均保留，后继不能消去。

**范围**　把两次出现的一算同一项。若每个位置另算一项就失去这个反例。

~~~text
let N := fun (x : Bool) => True; N false ∧ (∀ (x : Bool), N x → N (Recheck.Russell.Peano.one x)) ∧ (¬∀ (x y : Bool), N x → N y → Recheck.Russell.Peano.one x = Recheck.Russell.Peano.one y → x = y) ∧ (∀ (x : Bool), N x → Recheck.Russell.Peano.one x ≠ false) ∧ Recheck.Russell.Peano.classInd N false Recheck.Russell.Peano.one
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (x : Bool) => True; And (N false) (And (∀ (x : Bool), N x → N (Recheck.Russell.Peano.one x)) (And (Not (∀ (x y : Bool), N x → N y → @Eq Bool (Recheck.Russell.Peano.one x) (Recheck.Russell.Peano.one y) → @Eq Bool x y)) (And (∀ (x : Bool), N x → @Ne Bool (Recheck.Russell.Peano.one x) false) (@Recheck.Russell.Peano.classInd Bool N false Recheck.Russell.Peano.one))))
~~~

</details>

## S6

`Recheck.Russell.Peano.clock`　[Lean 声明与证明](../checks/Russell.lean#L97) · [原条 2365](../entries/09-Russell.md#2365)

二十四小时按钟面循环，只破坏零不是后继这一条。

**范围**　证明归纳时只走到给定时刻，未把钟面拉成一条不重复的无尽序列。

~~~text
let N := fun (n : Nat) => n < 24; N 0 ∧ (∀ (x : Nat), N x → N (Recheck.Russell.Peano.tick x)) ∧ (∀ (x y : Nat), N x → N y → Recheck.Russell.Peano.tick x = Recheck.Russell.Peano.tick y → x = y) ∧ (¬∀ (x : Nat), N x → Recheck.Russell.Peano.tick x ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Recheck.Russell.Peano.tick
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (n : Nat) => @LT.lt Nat instLTNat n 24; And (N 0) (And (∀ (x : Nat), N x → N (Recheck.Russell.Peano.tick x)) (And (∀ (x y : Nat), N x → N y → @Eq Nat (Recheck.Russell.Peano.tick x) (Recheck.Russell.Peano.tick y) → @Eq Nat x y) (And (Not (∀ (x : Nat), N x → @Ne Nat (Recheck.Russell.Peano.tick x) 0)) (@Recheck.Russell.Peano.classInd Nat N 0 Recheck.Russell.Peano.tick))))
~~~

</details>

## S7

`Recheck.Russell.Peano.skipOne`　[Lean 声明与证明](../checks/Russell.lean#L119) · [原条 2365](../entries/09-Russell.md#2365)

数域只取零和二，后继仍为加一。零是数，数的后继相同便是同一个数，且数的后继不会是零。从零出发并要求性质在全域随取后继保持，能推出所有数都有该性质。若只要求以数为起点时保持，这条归纳就不成立。

**范围**　这个反例保留零和后继的两条不相混条件，缺少数域的封闭。与删去零的例子分开。

~~~text
let N := fun (n : Nat) => n = 0 ∨ n = 2; N 0 ∧ (∀ (n m : Nat), N n → N m → n + 1 = m + 1 → n = m) ∧ (∀ (n : Nat), N n → n + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ ¬Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (n : Nat) => Or (@Eq Nat n 0) (@Eq Nat n 2); And (N 0) (And (∀ (n m : Nat), N n → N m → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) m 1) → @Eq Nat n m) (And (∀ (n : Nat), N n → @Ne Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1) 0) (And (@Recheck.Russell.Peano.classInd Nat N 0 Nat.succ) (Not (@Recheck.Russell.Peano.onNumbers Nat N 0 Nat.succ)))))
~~~

</details>

## S8

`Recheck.Russell.Peano.half`　[Lean 声明与证明](../checks/Russell.lean#L135) · [原条 2365](../entries/09-Russell.md#2365)

用非负有理数和加一，只有归纳失败。

**范围**　皮亚诺 1908 年第三例。在开下段模型里按值辨认分数，测试类收所有自然数的像，漏掉二分之一。

~~~text
Recheck.Russell.Peano.nonnegativeRat 0 ∧ (∀ (x : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → Recheck.Russell.Peano.nonnegativeRat (x + 1)) ∧ (∀ (x y : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → Recheck.Russell.Peano.nonnegativeRat y → x + 1 = y + 1 → x = y) ∧ (∀ (x : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → x + 1 ≠ 0) ∧ ¬Recheck.Russell.Peano.classInd Recheck.Russell.Peano.nonnegativeRat 0 fun (x : PhilosophyLean.Frege.Book.Signed.M) => x + 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.Russell.Peano.nonnegativeRat 0) (And (∀ (x : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → Recheck.Russell.Peano.nonnegativeRat (@HAdd.hAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instAddM) x 1)) (And (∀ (x y : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → Recheck.Russell.Peano.nonnegativeRat y → @Eq PhilosophyLean.Frege.Book.Signed.M (@HAdd.hAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instAddM) x 1) (@HAdd.hAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instAddM) y 1) → @Eq PhilosophyLean.Frege.Book.Signed.M x y) (And (∀ (x : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → @Ne PhilosophyLean.Frege.Book.Signed.M (@HAdd.hAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instAddM) x 1) 0) (Not (@Recheck.Russell.Peano.classInd PhilosophyLean.Frege.Book.Signed.M Recheck.Russell.Peano.nonnegativeRat 0 fun (x : PhilosophyLean.Frege.Book.Signed.M) => @HAdd.hAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.M (@instHAdd PhilosophyLean.Frege.Book.Signed.M PhilosophyLean.Frege.Book.Signed.instAddM) x 1)))))
~~~

</details>

## S9

`Recheck.Russell.Peano.omittedClass`　[Lean 声明与证明](../checks/Russell.lean#L161) · [原条 2365](../entries/09-Russell.md#2365)

把偶自然数当作数，后继取加二。偶数谓词本身不在所列类中。零是数，数的后继是数，数的后继相同则原数相同，且后继不为零。凡列出的类，若含零并对加二封闭，就含全部这样的数，且确有列出的类含零并对加二封闭。

**范围**　第六例。这里改变「类」这个谓词，保留「是数」的解释。若论理系统已规定每个谓词都给一类，便不可照搬。

~~~text
¬Recheck.Russell.Peano.listed Recheck.Russell.Peano.evenSlot ∧ Recheck.Russell.Peano.evenSlot 0 ∧ (∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → Recheck.Russell.Peano.evenSlot (x + 2)) ∧ (∀ (P : Nat → Prop), Recheck.Russell.Peano.listed P → P 0 → (∀ (x : Nat), P x → P (x + 2)) → ∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → P x) ∧ (∀ (x y : Nat), Recheck.Russell.Peano.evenSlot x → Recheck.Russell.Peano.evenSlot y → x + 2 = y + 2 → x = y) ∧ (∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → x + 2 ≠ 0) ∧ ∃ (P : Nat → Prop), Recheck.Russell.Peano.listed P ∧ P 0 ∧ ∀ (x : Nat), P x → P (x + 2)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Not (Recheck.Russell.Peano.listed Recheck.Russell.Peano.evenSlot)) (And (Recheck.Russell.Peano.evenSlot 0) (And (∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → Recheck.Russell.Peano.evenSlot (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 2)) (And (∀ (P : Nat → Prop), Recheck.Russell.Peano.listed P → P 0 → (∀ (x : Nat), P x → P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 2)) → ∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → P x) (And (∀ (x y : Nat), Recheck.Russell.Peano.evenSlot x → Recheck.Russell.Peano.evenSlot y → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 2) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) y 2) → @Eq Nat x y) (And (∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → @Ne Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 2) 0) (@Exists (Nat → Prop) fun (P : Nat → Prop) => And (Recheck.Russell.Peano.listed P) (And (P 0) (∀ (x : Nat), P x → P (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 2)))))))))
~~~

</details>

## S10

`Recheck.Russell.Peano.mustBeEmpty`　[Lean 声明与证明](../checks/Russell.lean#L184) · [原条 2365](../entries/09-Russell.md#2365)

在只从数传递的归纳下，若零不是数，数域只能是空的。反过来空数域满足这条归纳。

**范围**　与罗素《数学的原理》§§120–121 对读。零外置时用单元素测试类，未用其他三条。

~~~text
∀ {A : Type u_1} (N : A → Prop) (z : A) (s : A → A), ¬N z → (Recheck.Russell.Peano.onNumbers N z s ↔ ∀ (x : A), ¬N x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (N : A → Prop) (z : A) (s : A → A), Not (N z) → Iff (@Recheck.Russell.Peano.onNumbers A N z s) (∀ (x : A), Not (N x))
~~~

</details>

## S11

`Recheck.Russell.Peano.shortList`　[Lean 声明与证明](../checks/Russell.lean#L194) · [原条 2365](../entries/09-Russell.md#2365)

任取正整数 k，只以小于 k 者作数域，后继仍加一，则恰好丢掉封闭。

**范围**　皮亚诺 1899 年第二例 k＝10，罗素 §121 允许换界。须留意 k＝0 会连首项也排掉。

~~~text
∀ (k : Nat), 0 < k → let N := fun (x : Nat) => x < k; N 0 ∧ (¬∀ (x : Nat), N x → N (x + 1)) ∧ (∀ (x y : Nat), N x → N y → x + 1 = y + 1 → x = y) ∧ (∀ (x : Nat), N x → x + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (k : Nat), @LT.lt Nat instLTNat 0 k → let N := fun (x : Nat) => @LT.lt Nat instLTNat x k; And (N 0) (And (Not (∀ (x : Nat), N x → N (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 1))) (And (∀ (x y : Nat), N x → N y → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 1) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) y 1) → @Eq Nat x y) (And (∀ (x : Nat), N x → @Ne Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x 1) 0) (And (@Recheck.Russell.Peano.classInd Nat N 0 Nat.succ) (@Recheck.Russell.Peano.onNumbers Nat N 0 Nat.succ)))))
~~~

</details>

## S12

`Recheck.Russell.Peano.stepTwo`　[Lean 声明与证明](../checks/Russell.lean#L212) · [原条 2365](../entries/09-Russell.md#2365)

保留从零起的全体自然数，每次加二，则归纳失效，其余条件全成立。

**范围**　1899 年第五例。若连数域也换成偶数，主库的步幅二进列说明五条一同恢复。

~~~text
let N := fun (x : Nat) => True; let s := fun (n : Nat) => n + 2; N 0 ∧ (∀ (n : Nat), N n → N (s n)) ∧ (∀ (n m : Nat), N n → N m → s n = s m → n = m) ∧ (∀ (n : Nat), N n → s n ≠ 0) ∧ ¬Recheck.Russell.Peano.classInd N 0 s ∧ ¬Recheck.Russell.Peano.onNumbers N 0 s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let N := fun (x : Nat) => True; let s := fun (n : Nat) => @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2; And (N 0) (And (∀ (n : Nat), N n → N (s n)) (And (∀ (n m : Nat), N n → N m → @Eq Nat (s n) (s m) → @Eq Nat n m) (And (∀ (n : Nat), N n → @Ne Nat (s n) 0) (And (Not (@Recheck.Russell.Peano.classInd Nat N 0 s)) (Not (@Recheck.Russell.Peano.onNumbers Nat N 0 s))))))
~~~

</details>

## S13

`Recheck.Russell.Peano.dropOne`　[Lean 声明与证明](../checks/Russell.lean#L251) · [原条 2365](../entries/09-Russell.md#2365)

任一进列去掉首项，保留后继，用下一项作新首项，又得到满足五条的系统。

**范围**　罗素《数学的原理》§122 的做法。只删掉零而不改零的解释，结果不同。

~~~text
∀ {A : Type u_1} (H : PhilosophyLean.Russell.Book.Arithmetic A) (x : A), (Recheck.Russell.Peano.shift H 1).numbers x ↔ H.numbers x ∧ x ≠ H.first
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (H : PhilosophyLean.Russell.Book.Arithmetic A) (x : A), Iff (@PhilosophyLean.Russell.Book.Arithmetic.numbers A (@Recheck.Russell.Peano.shift A H 1) x) (And (@PhilosophyLean.Russell.Book.Arithmetic.numbers A H x) (@Ne A x (@PhilosophyLean.Russell.Book.Arithmetic.first A H)))
~~~

</details>

## S14

`Recheck.Russell.Peano.many`　[Lean 声明与证明](../checks/Russell.lean#L265) · [原条 2365](../entries/09-Russell.md#2365)

只要给一个进列，背景里就能找出一列首项互异的进列，后继函数保持原样。

**范围**　索引在现代自然数里。罗素自己指出，在要说明数的意义时仍得把「无穷多个」改写。

~~~text
∀ {A : Type u_1} (H : PhilosophyLean.Russell.Book.Arithmetic A), ∃ (f : Nat → PhilosophyLean.Russell.Book.Arithmetic A), (∀ (i : Nat), (f i).succ = H.succ) ∧ ∀ (i j : Nat), (f i).first = (f j).first → i = j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (H : PhilosophyLean.Russell.Book.Arithmetic A), @Exists (Nat → PhilosophyLean.Russell.Book.Arithmetic A) fun (f : Nat → PhilosophyLean.Russell.Book.Arithmetic A) => And (∀ (i : Nat), @Eq (A → A) (@PhilosophyLean.Russell.Book.Arithmetic.succ A (f i)) (@PhilosophyLean.Russell.Book.Arithmetic.succ A H)) (∀ (i j : Nat), @Eq A (@PhilosophyLean.Russell.Book.Arithmetic.first A (f i)) (@PhilosophyLean.Russell.Book.Arithmetic.first A (f j)) → @Eq Nat i j)
~~~

</details>

## S15

`Recheck.Russell.Heredity.emended`　[Lean 声明与证明](../checks/Russell.lean#L278) · [原条 2373](../entries/09-Russell.md#2373)

补回校订本所记的不小于一千，该例对后继封闭。

**范围**　只判断该实例，未据此认定概括句等值。

~~~text
Recheck.Russell.Heredity.closed fun (n : Nat) => 1000 ≤ n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Recheck.Russell.Heredity.closed fun (n : Nat) => @LE.le Nat instLENat 1000 n
~~~

</details>

## S16

`Recheck.Russell.Heredity.loose`　[Lean 声明与证明](../checks/Russell.lean#L282) · [原条 2373](../entries/09-Russell.md#2373)

把「等于零或至少为一百」看作自然数的性质。零有此性质，某一项起的整个尾段也有此性质，它却不随取后继而保持。

**范围**　令它在零以及一百起的全体上成立。在零到一这一步断掉。

~~~text
let P := fun (n : Nat) => n = 0 ∨ 100 ≤ n; P 0 ∧ Recheck.Russell.Heredity.containsTail P ∧ ¬Recheck.Russell.Heredity.closed P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let P := fun (n : Nat) => Or (@Eq Nat n 0) (@LE.le Nat instLENat 100 n); And (P 0) (And (Recheck.Russell.Heredity.containsTail P) (Not (Recheck.Russell.Heredity.closed P)))
~~~

</details>

## S17

`Recheck.Russell.Heredity.tails`　[Lean 声明与证明](../checks/Russell.lean#L289) · [原条 2373](../entries/09-Russell.md#2373)

自然数性质遗传，当且仅当它处处不成立或它的外延恰为一个含首项的尾段。

**范围**　现代补足。把「恰为」改成「包含」或去掉空项都会失效。对任意后继系统不能径用自然数的序。

~~~text
∀ (P : Nat → Prop), Recheck.Russell.Heredity.closed P ↔ (∀ (n : Nat), ¬P n) ∨ ∃ (k : Nat), ∀ (n : Nat), P n ↔ k ≤ n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (P : Nat → Prop), Iff (Recheck.Russell.Heredity.closed P) (Or (∀ (n : Nat), Not (P n)) (@Exists Nat fun (k : Nat) => ∀ (n : Nat), Iff (P n) (@LE.le Nat instLENat k n)))
~~~

</details>

## S18

`Recheck.Russell.Dyadic.reversePrint`　[Lean 声明与证明](../checks/Russell.lean#L317) · [原条 2377](../entries/09-Russell.md#2377)

按印本，正八分之一也到不了负八分之一。

**范围**　与主库的正向不达合用，得到两个方向都分开。

~~~text
¬PhilosophyLean.Russell.Book.ancestorOf PhilosophyLean.Russell.Book.dyadicStep (true, 3) (false, 3)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@PhilosophyLean.Russell.Book.ancestorOf (Prod Bool Nat) PhilosophyLean.Russell.Book.dyadicStep (@Prod.mk Bool Nat true 3) (@Prod.mk Bool Nat false 3))
~~~

</details>

## S19

`Recheck.Russell.Dyadic.sameAnswer`　[Lean 声明与证明](../checks/Russell.lean#L325) · [原条 2377](../entries/09-Russell.md#2377)

若照漏负号的电子本并按数值合并两个一，负八分之一仍到不了正八分之一。

**范围**　负数且指数为正这一性质沿边保留。若按位置读，根本无需合并。

~~~text
¬PhilosophyLean.Russell.Book.ancestorOf Recheck.Russell.Dyadic.viaValues (false, 3) (true, 3)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@PhilosophyLean.Russell.Book.ancestorOf Recheck.Russell.Dyadic.Point Recheck.Russell.Dyadic.viaValues (@Prod.mk Bool Nat false 3) (@Prod.mk Bool Nat true 3))
~~~

</details>

## S20

`Recheck.Russell.Dyadic.changedConverse`　[Lean 声明与证明](../checks/Russell.lean#L339) · [原条 2377](../entries/09-Russell.md#2377)

按这一数值合并读法，正八分之一反倒能到负八分之一。

**范围**　六步穿过同一个正一。原书提出的单向试题不能识别这个转录错误。

~~~text
PhilosophyLean.Russell.Book.ancestorOf Recheck.Russell.Dyadic.viaValues (true, 3) (false, 3)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Russell.Book.ancestorOf Recheck.Russell.Dyadic.Point Recheck.Russell.Dyadic.viaValues (@Prod.mk Bool Nat true 3) (@Prod.mk Bool Nat false 3)
~~~

</details>

## S21

`Recheck.Russell.Line.tighten`　[Lean 声明与证明](../checks/Russell.lean#L356) · [原条 2392](../entries/09-Russell.md#2392)

若居间关系 B 满足所列六条公理，c 在 a 与 d 之间，b 在 a 与 c 之间，则 c 在 b 与 d 之间。

**范围**　皮亚诺 1894 年第 59 页的推论。用中段比较排掉另两种情形。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c d : A}, PhilosophyLean.Russell.Book.Orders.SixLaws B → B a c d → B a b c → B b c d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c d : A}, @PhilosophyLean.Russell.Book.Orders.SixLaws A B → B a c d → B a b c → B b c d
~~~

</details>

## S22

`Recheck.Russell.Line.splice`　[Lean 声明与证明](../checks/Russell.lean#L363) · [原条 2399](../entries/09-Russell.md#2399)

设介于关系满足所列各律。若 b 介于 a 和 c 之间，c 介于 b 和 d 之间，则 b 和 c 各自介于 a 和 d 之间。

**范围**　用到第 5 条。这里不要求点间另有新点。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c d : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → B a b c → B b c d → B a b d ∧ B a c d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c d : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → B a b c → B b c d → And (B a b d) (B a c d)
~~~

</details>

## S23

`Recheck.Russell.Line.swapAnchors`　[Lean 声明与证明](../checks/Russell.lean#L367) · [原条 2401](../entries/09-Russell.md#2401)

若居间关系 B 在交换两端时保持，则任取两点 a 和 b，按 B 定义的直线不因交换 a 和 b 而改变。

**范围**　只要求介于关系允许交换两端，所生的方向尚未比较。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop}, (∀ {r s t : A}, B r s t → B t s r) → ∀ (a b : A), PhilosophyLean.Russell.Book.Orders.line B a b = PhilosophyLean.Russell.Book.Orders.line B b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop}, (∀ {r s t : A}, B r s t → B t s r) → ∀ (a b : A), @Eq (A → Prop) (@PhilosophyLean.Russell.Book.Orders.line A B a b) (@PhilosophyLean.Russell.Book.Orders.line A B b a)
~~~

</details>

## S24

`Recheck.Russell.Line.shorter`　[Lean 声明与证明](../checks/Russell.lean#L380) · [原条 2401](../entries/09-Russell.md#2401)

两点之间若有第三点，可以用这个中间点替换第二点，整条线不变。

**范围**　皮亚诺 1894 年第 61 页。由分段及相邻三项的接合证明，仍未假定一定能找到中间点。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → B a b c → PhilosophyLean.Russell.Book.Orders.line B a c = PhilosophyLean.Russell.Book.Orders.line B a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → B a b c → @Eq (A → Prop) (@PhilosophyLean.Russell.Book.Orders.line A B a c) (@PhilosophyLean.Russell.Book.Orders.line A B a b)
~~~

</details>

## S25

`Recheck.Russell.Line.slide`　[Lean 声明与证明](../checks/Russell.lean#L408) · [原条 2401](../entries/09-Russell.md#2401)

若 B 满足居间公理，x 在由 a、b 定出的直线上且 x 不同于 a，则 a、b 和 a、x 所定出的直线相同。

**范围**　两点在原来线上的相对方向没有限制。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → a ≠ x → PhilosophyLean.Russell.Book.Orders.line B a b x → PhilosophyLean.Russell.Book.Orders.line B a b = PhilosophyLean.Russell.Book.Orders.line B a x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → @Ne A a x → @PhilosophyLean.Russell.Book.Orders.line A B a b x → @Eq (A → Prop) (@PhilosophyLean.Russell.Book.Orders.line A B a b) (@PhilosophyLean.Russell.Book.Orders.line A B a x)
~~~

</details>

## S26

`Recheck.Russell.Line.anyPair`　[Lean 声明与证明](../checks/Russell.lean#L421) · [原条 2401](../entries/09-Russell.md#2401)

只用七条，直线上任意一对相异点都能重新定出整条线。

**范围**　复原皮亚诺 1894 年第 61 页的断言。若去掉第 5 条，主库四点例表明这一步不再稳妥。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x y : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → PhilosophyLean.Russell.Book.Orders.line B a b x → PhilosophyLean.Russell.Book.Orders.line B a b y → x ≠ y → PhilosophyLean.Russell.Book.Orders.line B a b = PhilosophyLean.Russell.Book.Orders.line B x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x y : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → @PhilosophyLean.Russell.Book.Orders.line A B a b x → @PhilosophyLean.Russell.Book.Orders.line A B a b y → @Ne A x y → @Eq (A → Prop) (@PhilosophyLean.Russell.Book.Orders.line A B a b) (@PhilosophyLean.Russell.Book.Orders.line A B x y)
~~~

</details>

## S27

`Recheck.Russell.Line.relativeTo`　[Lean 声明与证明](../checks/Russell.lean#L436) · [原条 2398](../entries/09-Russell.md#2398)

若 B 满足居间公理，x、y 按同一对基点 a、b 分别在第 i、j 区，且 i\<j 或同区内 x 居左，则 j=0 时 y 在 x 与 a 之间，i≥2 时 x 在 a 与 y 之间，i=0 且 j≥2 时 a 在 x 与 y 之间。

**范围**　按五区的原定义逐区推出。a 本身为所取一点时三项条件均不触发。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x y : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → ∀ {i j : Nat}, PhilosophyLean.Russell.Book.Orders.Zone B a b x i → PhilosophyLean.Russell.Book.Orders.Zone B a b y j → i < j ∨ i = j ∧ PhilosophyLean.Russell.Book.Orders.localLeft B a b i x y → Recheck.Russell.Line.Relative B a x y i j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x y : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → ∀ {i j : Nat}, @PhilosophyLean.Russell.Book.Orders.Zone A B a b x i → @PhilosophyLean.Russell.Book.Orders.Zone A B a b y j → Or (@LT.lt Nat instLTNat i j) (And (@Eq Nat i j) (@PhilosophyLean.Russell.Book.Orders.localLeft A B a b i x y)) → @Recheck.Russell.Line.Relative A B a x y i j
~~~

</details>

## S28

`Recheck.Russell.Line.orderedTriple`　[Lean 声明与证明](../checks/Russell.lean#L464) · [原条 2398](../entries/09-Russell.md#2398)

若 B 满足居间公理，且定线的两点 a、b 不同，在这条线上 l 在 m 左边、m 在 r 左边，就有 m 在 l 和 r 之间。

**范围**　将两对点相对 a 的位置拼接。第五条用于跨段。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → a ≠ b → ∀ {l m r : Subtype (PhilosophyLean.Russell.Book.Orders.line B a b)}, PhilosophyLean.Russell.Book.Orders.leftOf B a b l m → PhilosophyLean.Russell.Book.Orders.leftOf B a b m r → B l.val m.val r.val
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → @Ne A a b → ∀ {l m r : @Subtype A (@PhilosophyLean.Russell.Book.Orders.line A B a b)}, @PhilosophyLean.Russell.Book.Orders.leftOf A B a b l m → @PhilosophyLean.Russell.Book.Orders.leftOf A B a b m r → B (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) l) (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) m) (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) r)
~~~

</details>

## S29

`Recheck.Russell.Line.recoverAll`　[Lean 声明与证明](../checks/Russell.lean#L506) · [原条 2398](../entries/09-Russell.md#2398)

对任意三个线上点，介于关系恰好是所生次序中先后夹住的两种方向。

**范围**　一边由相邻位置推出。另一边排掉把 x 或 z 放在中间的排列。与只收回两起始点之间的开段有别。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → a ≠ b → ∀ (l m r : Subtype (PhilosophyLean.Russell.Book.Orders.line B a b)), B l.val m.val r.val ↔ PhilosophyLean.Russell.Book.Orders.leftOf B a b l m ∧ PhilosophyLean.Russell.Book.Orders.leftOf B a b m r ∨ PhilosophyLean.Russell.Book.Orders.leftOf B a b r m ∧ PhilosophyLean.Russell.Book.Orders.leftOf B a b m l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b : A}, @PhilosophyLean.Russell.Book.Orders.BetweenLaws A B → @Ne A a b → ∀ (l m r : @Subtype A (@PhilosophyLean.Russell.Book.Orders.line A B a b)), Iff (B (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) l) (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) m) (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) r)) (Or (And (@PhilosophyLean.Russell.Book.Orders.leftOf A B a b l m) (@PhilosophyLean.Russell.Book.Orders.leftOf A B a b m r)) (And (@PhilosophyLean.Russell.Book.Orders.leftOf A B a b r m) (@PhilosophyLean.Russell.Book.Orders.leftOf A B a b m l)))
~~~

</details>

## S30

`Recheck.Russell.Line.fifthExactly`　[Lean 声明与证明](../checks/Russell.lean#L537) · [原条 2400](../entries/09-Russell.md#2400)

在六条之上，要求每次定向后，线上按序的任意三点都能读回原介于关系，正好等于补上第 5 条。

**范围**　来回的必要性只需试取最外各一点和其中一个初始点。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop}, PhilosophyLean.Russell.Book.Orders.SixLaws B → (PhilosophyLean.Russell.Book.Orders.BetweenLaws B ↔ ∀ (a b : A), a ≠ b → ∀ (l m r : Subtype (PhilosophyLean.Russell.Book.Orders.line B a b)), PhilosophyLean.Russell.Book.Orders.leftOf B a b l m → PhilosophyLean.Russell.Book.Orders.leftOf B a b m r → B l.val m.val r.val)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop}, @PhilosophyLean.Russell.Book.Orders.SixLaws A B → Iff (@PhilosophyLean.Russell.Book.Orders.BetweenLaws A B) (∀ (a b : A), @Ne A a b → ∀ (l m r : @Subtype A (@PhilosophyLean.Russell.Book.Orders.line A B a b)), @PhilosophyLean.Russell.Book.Orders.leftOf A B a b l m → @PhilosophyLean.Russell.Book.Orders.leftOf A B a b m r → B (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) l) (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) m) (@Subtype.val A (@PhilosophyLean.Russell.Book.Orders.line A B a b) r))
~~~

</details>

## S31

`Recheck.Russell.Circle.Laws.rot`　[Lean 声明与证明](../checks/Russell.lean#L572) · [原条 2395](../entries/09-Russell.md#2395)

分隔的四个点可将第一点转到末尾。

**范围**　把交换两对与倒向各用一次。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → S b c d a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, @Recheck.Russell.Circle.Laws A S → S a b c d → S b c d a
~~~

</details>

## S32

`Recheck.Russell.Circle.Laws.back`　[Lean 声明与证明](../checks/Russell.lean#L575) · [原条 2395](../entries/09-Russell.md#2395)

分隔的四个点可将末点转到开头。

**范围**　上述两步交换次序。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → S d a b c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, @Recheck.Russell.Circle.Laws A S → S a b c d → S d a b c
~~~

</details>

## S33

`Recheck.Russell.Circle.Laws.half`　[Lean 声明与证明](../checks/Russell.lean#L578) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理且 S(a,b,c,d) 成立，则 S(c,d,a,b) 也成立。

**范围**　保留的仍是第一、三项与第二、四项分隔。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → S c d a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, @Recheck.Russell.Circle.Laws A S → S a b c d → S c d a b
~~~

</details>

## S34

`Recheck.Russell.Circle.Laws.near`　[Lean 声明与证明](../checks/Russell.lean#L581) · [原条 2395](../entries/09-Russell.md#2395)

分隔式里相邻的两点也必须相异。

**范围**　若重合，第 3 条会把同一判断排掉。对角两点相异另有明文假设。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → b ≠ c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, @Recheck.Russell.Circle.Laws A S → S a b c d → @Ne A b c
~~~

</details>

## S35

`Recheck.Russell.Circle.Laws.omit`　[Lean 声明与证明](../checks/Russell.lean#L586) · [原条 2395](../entries/09-Russell.md#2395)

设 S 满足分隔公理。若 a、b、c、d 以及 a、c、d、e 各成分隔式，则 a、b、d、e 和 a、b、c、e 以及 b、c、d、e 也各成分隔式。

**范围**　§204 省去的中间推演。保留原排列，五种分别由两前提和三个结论给出。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d e : A}, Recheck.Russell.Circle.Laws S → S a b c d → S a c d e → S a b d e ∧ S a b c e ∧ S b c d e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d e : A}, @Recheck.Russell.Circle.Laws A S → S a b c d → S a c d e → And (S a b d e) (And (S a b c e) (S b c d e))
~~~

</details>

## S36

`Recheck.Russell.Circle.three`　[Lean 声明与证明](../checks/Russell.lean#L597) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理，固定一点 p 后，对 p 以外任意三个相异点 x、y、z，切开所得的三项关系至少在 (x,y,z)、(y,z,x)、(z,x,y) 之一成立。

**范围**　这条先给出至少一种，排他性由紧接的推演取得。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A}, Recheck.Russell.Circle.Laws S → ∀ {x y z : Recheck.Russell.Circle.Rest p}, x ≠ y → x ≠ z → y ≠ z → Recheck.Russell.Circle.cut S p x y z ∨ Recheck.Russell.Circle.cut S p y z x ∨ Recheck.Russell.Circle.cut S p z x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A}, @Recheck.Russell.Circle.Laws A S → ∀ {x y z : @Recheck.Russell.Circle.Rest A p}, @Ne (@Recheck.Russell.Circle.Rest A p) x y → @Ne (@Recheck.Russell.Circle.Rest A p) x z → @Ne (@Recheck.Russell.Circle.Rest A p) y z → Or (@Recheck.Russell.Circle.cut A S p x y z) (Or (@Recheck.Russell.Circle.cut A S p y z x) (@Recheck.Russell.Circle.cut A S p z x y))
~~~

</details>

## S37

`Recheck.Russell.Circle.openAt`　[Lean 声明与证明](../checks/Russell.lean#L603) · [原条 2395](../entries/09-Russell.md#2395)

从分隔式固定第一点，剩下三点的中项关系满足罗素七条。

**范围**　这是一个剪开圆周的办法。区分点对内部相异与另外五条公理。尚未选定方向。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, Recheck.Russell.Circle.Laws S → ∀ (p : A), PhilosophyLean.Russell.Book.Orders.BetweenLaws (Recheck.Russell.Circle.cut S p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, @Recheck.Russell.Circle.Laws A S → ∀ (p : A), @PhilosophyLean.Russell.Book.Orders.BetweenLaws (@Recheck.Russell.Circle.Rest A p) (@Recheck.Russell.Circle.cut A S p)
~~~

</details>

## S38

`Recheck.Russell.Circle.rotate`　[Lean 声明与证明](../checks/Russell.lean#L641) · [原条 2395](../entries/09-Russell.md#2395)

只按四点从小到大、轮转及逆向来认的分隔不受起读位置影响。

**范围**　把序列写下后，循环移动一次，八种排列只是改换所在格。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, Recheck.Russell.Circle.round4 R j k l i → Recheck.Russell.Circle.round4 R i j k l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, @Recheck.Russell.Circle.round4 D R j k l i → @Recheck.Russell.Circle.round4 D R i j k l
~~~

</details>

## S39

`Recheck.Russell.Circle.earliest`　[Lean 声明与证明](../checks/Russell.lean#L656) · [原条 2395](../entries/09-Russell.md#2395)

严格全序中任取四个互异的点，其中必有一个点先于其余三个。

**范围**　逐对比较，未使用良序或选择。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → Recheck.Russell.Circle.front R i j k l ∨ Recheck.Russell.Circle.front R j k l i ∨ Recheck.Russell.Circle.front R k l i j ∨ Recheck.Russell.Circle.front R l i j k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, @PhilosophyLean.Russell.Book.Serial D R → @Ne D i j → @Ne D i k → @Ne D i l → @Ne D j k → @Ne D j l → @Ne D k l → Or (@Recheck.Russell.Circle.front D R i j k l) (Or (@Recheck.Russell.Circle.front D R j k l i) (Or (@Recheck.Russell.Circle.front D R k l i j) (@Recheck.Russell.Circle.front D R l i j k)))
~~~

</details>

## S40

`Recheck.Russell.Circle.fromFront`　[Lean 声明与证明](../checks/Russell.lean#L677) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理、R 是严格全序且每组严格递增四项的像满足 S，给定四项 i、j、k、l 的像满足 S 且 i 最早，则四项按 R 构成圆周交错排列。

**范围**　选定起点后，第三项必须在第二、第四项之间，否则与分隔的排他性冲突。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {D : Type u_1} {R : D → D → Prop} {i j k l : D} (f : D → A), Recheck.Russell.Circle.Laws S → PhilosophyLean.Russell.Book.Serial R → (∀ (a b c d : D), Recheck.Russell.Circle.order4 R a b c d → S (f a) (f b) (f c) (f d)) → S (f i) (f j) (f k) (f l) → Recheck.Russell.Circle.front R i j k l → Recheck.Russell.Circle.round4 R i j k l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {D : Type u_1} {R : D → D → Prop} {i j k l : D} (f : D → A), @Recheck.Russell.Circle.Laws A S → @PhilosophyLean.Russell.Book.Serial D R → (∀ (a b c d : D), @Recheck.Russell.Circle.order4 D R a b c d → S (f a) (f b) (f c) (f d)) → S (f i) (f j) (f k) (f l) → @Recheck.Russell.Circle.front D R i j k l → @Recheck.Russell.Circle.round4 D R i j k l
~~~

</details>

## S41

`Recheck.Russell.Circle.exactOn`　[Lean 声明与证明](../checks/Russell.lean#L696) · [原条 2395](../entries/09-Russell.md#2395)

设 S 满足分隔公理，R 是严格全序。若每组严格递增的四项经 f 映到满足 S 的四项，则任意四项的像满足 S，当且仅当原四项具备由 R 定出的八种圆周排列之一。

**范围**　译回分隔式要准许转动次序和反过来读。单向兼容配上排他及对称条件才有这里的等价。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {D : Type u_1} {R : D → D → Prop} (f : D → A), Recheck.Russell.Circle.Laws S → PhilosophyLean.Russell.Book.Serial R → (∀ (a b c d : D), Recheck.Russell.Circle.order4 R a b c d → S (f a) (f b) (f c) (f d)) → ∀ (i j k l : D), S (f i) (f j) (f k) (f l) ↔ Recheck.Russell.Circle.round4 R i j k l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {D : Type u_1} {R : D → D → Prop} (f : D → A), @Recheck.Russell.Circle.Laws A S → @PhilosophyLean.Russell.Book.Serial D R → (∀ (a b c d : D), @Recheck.Russell.Circle.order4 D R a b c d → S (f a) (f b) (f c) (f d)) → ∀ (i j k l : D), Iff (S (f i) (f j) (f k) (f l)) (@Recheck.Russell.Circle.round4 D R i j k l)
~~~

</details>

## S42

`Recheck.Russell.Circle.covers`　[Lean 声明与证明](../checks/Russell.lean#L725) · [原条 2395](../entries/09-Russell.md#2395)

若分隔关系满足所列各律，固定起点 p，在其余各点中取两个异点，沿 p 切开后由这两个点生成的直线就含 p 以外的每一点。

**范围**　一般直线七条未必使别处的点也在线上，此处还用了分隔三分。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → ∀ (x : Recheck.Russell.Circle.Rest p), PhilosophyLean.Russell.Book.Orders.line (Recheck.Russell.Circle.cut S p) b₀ c₀ x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : @Recheck.Russell.Circle.Rest A p}, @Recheck.Russell.Circle.Laws A S → @Ne (@Recheck.Russell.Circle.Rest A p) b₀ c₀ → ∀ (x : @Recheck.Russell.Circle.Rest A p), @PhilosophyLean.Russell.Book.Orders.line (@Recheck.Russell.Circle.Rest A p) (@Recheck.Russell.Circle.cut A S p) b₀ c₀ x
~~~

</details>

## S43

`Recheck.Russell.Circle.faithful`　[Lean 声明与证明](../checks/Russell.lean#L752) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理，且在切点 p 之外另取两点 b₀、c₀ 彼此不同，则从剪开并将 p 放回开头所得的域读回原域的映射是单射也是满射。

**范围**　用空位编码起点，其余编码只取与它相异的点。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → (∀ (x y : Recheck.Russell.Circle.View S p b₀ c₀), Recheck.Russell.Circle.read x = Recheck.Russell.Circle.read y → x = y) ∧ ∀ (a : A), ∃ (x : Recheck.Russell.Circle.View S p b₀ c₀), Recheck.Russell.Circle.read x = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : @Recheck.Russell.Circle.Rest A p}, @Recheck.Russell.Circle.Laws A S → @Ne (@Recheck.Russell.Circle.Rest A p) b₀ c₀ → And (∀ (x y : @Recheck.Russell.Circle.View A S p b₀ c₀), @Eq A (@Recheck.Russell.Circle.read A S p b₀ c₀ x) (@Recheck.Russell.Circle.read A S p b₀ c₀ y) → @Eq (@Recheck.Russell.Circle.View A S p b₀ c₀) x y) (∀ (a : A), @Exists (@Recheck.Russell.Circle.View A S p b₀ c₀) fun (x : @Recheck.Russell.Circle.View A S p b₀ c₀) => @Eq A (@Recheck.Russell.Circle.read A S p b₀ c₀ x) a)
~~~

</details>

## S44

`Recheck.Russell.Circle.ordered`　[Lean 声明与证明](../checks/Russell.lean#L767) · [原条 2395](../entries/09-Russell.md#2395)

设分隔关系满足所列各律。固定起点 p，在余下各点中取两个异点定向，依五区的规则排序，把 p 放在最前，所得先后关系是严格全序。

**范围**　三点必须预先指定。后两点的位置只规定其相对方向，不要求紧邻。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → PhilosophyLean.Russell.Book.Serial Recheck.Russell.Circle.before
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : @Recheck.Russell.Circle.Rest A p}, @Recheck.Russell.Circle.Laws A S → @Ne (@Recheck.Russell.Circle.Rest A p) b₀ c₀ → @PhilosophyLean.Russell.Book.Serial (@Recheck.Russell.Circle.View A S p b₀ c₀) (@Recheck.Russell.Circle.before A S p b₀ c₀)
~~~

</details>

## S45

`Recheck.Russell.Circle.recover`　[Lean 声明与证明](../checks/Russell.lean#L783) · [原条 2395](../entries/09-Russell.md#2395)

任取四个位置，原分隔关系恰好等于三参照点所生的序给出的交错。

**范围**　含起点时用三点介于，不含时用五项删一。复原分隔不依赖哪一处被指定为起点或哪个方向被选中。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → ∀ (i j k l : Recheck.Russell.Circle.View S p b₀ c₀), S (Recheck.Russell.Circle.read i) (Recheck.Russell.Circle.read j) (Recheck.Russell.Circle.read k) (Recheck.Russell.Circle.read l) ↔ Recheck.Russell.Circle.round4 Recheck.Russell.Circle.before i j k l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : @Recheck.Russell.Circle.Rest A p}, @Recheck.Russell.Circle.Laws A S → @Ne (@Recheck.Russell.Circle.Rest A p) b₀ c₀ → ∀ (i j k l : @Recheck.Russell.Circle.View A S p b₀ c₀), Iff (S (@Recheck.Russell.Circle.read A S p b₀ c₀ i) (@Recheck.Russell.Circle.read A S p b₀ c₀ j) (@Recheck.Russell.Circle.read A S p b₀ c₀ k) (@Recheck.Russell.Circle.read A S p b₀ c₀ l)) (@Recheck.Russell.Circle.round4 (@Recheck.Russell.Circle.View A S p b₀ c₀) (@Recheck.Russell.Circle.before A S p b₀ c₀) i j k l)
~~~

</details>

## S46

`Recheck.Russell.Circle.coincident`　[Lean 声明与证明](../checks/Russell.lean#L805) · [原条 2395](../entries/09-Russell.md#2395)

若不区别重合，把三分条件也套到四个同一点，立即同排他条件抵牾。

**范围**　以有一点为前提。四点相异是解释公式时须标出的限定。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, Recheck.Russell.Circle.Laws S → ∀ (x : A), ¬(S x x x x ∨ S x x x x ∨ S x x x x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, @Recheck.Russell.Circle.Laws A S → ∀ (x : A), Not (Or (S x x x x) (Or (S x x x x) (S x x x x)))
~~~

</details>

## S47

`Recheck.Russell.Circle.together`　[Lean 声明与证明](../checks/Russell.lean#L816) · [原条 2395](../entries/09-Russell.md#2395)

设 R 为严格全序。从 i 看依次见到 j、k，同时从 i 看也依次见到 k、l，当且仅当 i、j、k、l 按 R 形成同向的四种轮转之一。

**范围**　起点落在原序的哪一段不固定。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → (Recheck.Russell.Circle.sees R i j k ∧ Recheck.Russell.Circle.sees R i k l ↔ Recheck.Russell.Circle.direct R i j k l)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, @PhilosophyLean.Russell.Book.Serial D R → Iff (And (@Recheck.Russell.Circle.sees D R i j k) (@Recheck.Russell.Circle.sees D R i k l)) (@Recheck.Russell.Circle.direct D R i j k l)
~~~

</details>

## S48

`Recheck.Russell.Circle.onward`　[Lean 声明与证明](../checks/Russell.lean#L836) · [原条 2395](../entries/09-Russell.md#2395)

从固定起点沿同一方向的先后关系可传递。

**范围**　分四种起读位置检查。起点不需要是原序中的最小项。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → Recheck.Russell.Circle.sees R i j k → Recheck.Russell.Circle.sees R i k l → Recheck.Russell.Circle.sees R i j l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, @PhilosophyLean.Russell.Book.Serial D R → @Recheck.Russell.Circle.sees D R i j k → @Recheck.Russell.Circle.sees D R i k l → @Recheck.Russell.Circle.sees D R i j l
~~~

</details>

## S49

`Recheck.Russell.Circle.cannot`　[Lean 声明与证明](../checks/Russell.lean#L845) · [原条 2395](../entries/09-Russell.md#2395)

已选方向时，固定起点后不能同时先见 j 后见 k 和先见 k 后见 j。

**范围**　这里的方向来自给定严格序。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k : D}, PhilosophyLean.Russell.Book.Serial R → Recheck.Russell.Circle.sees R i j k → Recheck.Russell.Circle.sees R i k j → False
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k : D}, @PhilosophyLean.Russell.Book.Serial D R → @Recheck.Russell.Circle.sees D R i j k → @Recheck.Russell.Circle.sees D R i k j → False
~~~

</details>

## S50

`Recheck.Russell.Circle.oneWay`　[Lean 声明与证明](../checks/Russell.lean#L852) · [原条 2395](../entries/09-Russell.md#2395)

若 R 是严格全序且三点 i、j、k 两两相异，则从 i 出发按给定的循环方向看，或先见 j 再见 k，或先见 k 再见 j。

**范围**　六种线性排列归成两种定向。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k : D}, PhilosophyLean.Russell.Book.Serial R → i ≠ j → i ≠ k → j ≠ k → Recheck.Russell.Circle.sees R i j k ∨ Recheck.Russell.Circle.sees R i k j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k : D}, @PhilosophyLean.Russell.Book.Serial D R → @Ne D i j → @Ne D i k → @Ne D j k → Or (@Recheck.Russell.Circle.sees D R i j k) (@Recheck.Russell.Circle.sees D R i k j)
~~~

</details>

## S51

`Recheck.Russell.Circle.eitherWay`　[Lean 声明与证明](../checks/Russell.lean#L865) · [原条 2395](../entries/09-Russell.md#2395)

若 R 是严格全序，则 i、j、k、l 满足四项分隔，当且仅当从 i 看依次见到 j、k 且见到 k、l，或依次见到 l、k 且见到 k、j。

**范围**　可沿两个方向读，合起来是八种排列。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → (Recheck.Russell.Circle.round4 R i j k l ↔ Recheck.Russell.Circle.sees R i j k ∧ Recheck.Russell.Circle.sees R i k l ∨ Recheck.Russell.Circle.sees R i l k ∧ Recheck.Russell.Circle.sees R i k j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, @PhilosophyLean.Russell.Book.Serial D R → Iff (@Recheck.Russell.Circle.round4 D R i j k l) (Or (And (@Recheck.Russell.Circle.sees D R i j k) (@Recheck.Russell.Circle.sees D R i k l)) (And (@Recheck.Russell.Circle.sees D R i l k) (@Recheck.Russell.Circle.sees D R i k j)))
~~~

</details>

## S52

`Recheck.Russell.Circle.produces`　[Lean 声明与证明](../checks/Russell.lean#L872) · [原条 2395](../entries/09-Russell.md#2395)

若 R 是严格全序，则由此序的四项交错排列所定义的圆周关系满足全部分隔公理。

**范围**　§§203–204 的一个充分条件。若点少于四个，三分条件没有实例可试。

~~~text
∀ {D : Type u_1} {R : D → D → Prop}, PhilosophyLean.Russell.Book.Serial R → Recheck.Russell.Circle.Laws (Recheck.Russell.Circle.round4 R)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} {R : D → D → Prop}, @PhilosophyLean.Russell.Book.Serial D R → @Recheck.Russell.Circle.Laws D (@Recheck.Russell.Circle.round4 D R)
~~~

</details>

## S53

`Recheck.Russell.Circle.letterOrder`　[Lean 声明与证明](../checks/Russell.lean#L918) · [原条 2395](../entries/09-Russell.md#2395)

把成对记法送回交错记法，两处的第五条在反转条件下等值。

**范围**　§194 的 ab 与 cd 分隔，在 §203 须写成 acbd。按四个字母照抄会换掉配对。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, (∀ (a b c d : A), S a b c d → S a d c b) → ((∀ (a b c d e : A), Recheck.Russell.Circle.sep S a b c d → Recheck.Russell.Circle.sep S a c b e → Recheck.Russell.Circle.sep S a c d e) ↔ ∀ (a b c d e : A), S a b c d → S a c d e → S a b d e)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, (∀ (a b c d : A), S a b c d → S a d c b) → Iff (∀ (a b c d e : A), @Recheck.Russell.Circle.sep A S a b c d → @Recheck.Russell.Circle.sep A S a c b e → @Recheck.Russell.Circle.sep A S a c d e) (∀ (a b c d e : A), S a b c d → S a c d e → S a b d e)
~~~

</details>

## S54

`Recheck.Russell.Circle.reversed`　[Lean 声明与证明](../checks/Russell.lean#L925) · [原条 2395](../entries/09-Russell.md#2395)

把给定次序整个倒过来，四项交错完全不变。

**范围**　只由所选读法推出，不用严格序前提。

~~~text
∀ {D : Type u_1} (R : D → D → Prop) (i j k l : D), Recheck.Russell.Circle.round4 (fun (a b : D) => R b a) i j k l ↔ Recheck.Russell.Circle.round4 R i j k l
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type u_1} (R : D → D → Prop) (i j k l : D), Iff (@Recheck.Russell.Circle.round4 D (fun (a b : D) => R b a) i j k l) (@Recheck.Russell.Circle.round4 D R i j k l)
~~~

</details>

## S55

`Recheck.Russell.Circle.journey`　[Lean 声明与证明](../checks/Russell.lean#L931) · [原条 2395](../entries/09-Russell.md#2395)

令 0 到 3 依次为英国、苏伊士、新西兰、旧金山。按自然数顺序，英国与新西兰由另两地分隔，英国与苏伊士却不由另两地分隔。反序下前一分隔仍成立。从英国依次见到苏伊士、旧金山，在原序成立，在反序不成立。

**范围**　用四个位置标记一次周游。反方向保持这一分隔，却改变从英国先到哪里。

~~~text
let R := fun (i j : Nat) => i < j; let Q := fun (i j : Nat) => j < i; Recheck.Russell.Circle.sep (Recheck.Russell.Circle.round4 R) 0 2 1 3 ∧ ¬Recheck.Russell.Circle.sep (Recheck.Russell.Circle.round4 R) 0 1 2 3 ∧ Recheck.Russell.Circle.sep (Recheck.Russell.Circle.round4 Q) 0 2 1 3 ∧ Recheck.Russell.Circle.sees R 0 1 3 ∧ ¬Recheck.Russell.Circle.sees Q 0 1 3
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let R := fun (i j : Nat) => @LT.lt Nat instLTNat i j; let Q := fun (i j : Nat) => @LT.lt Nat instLTNat j i; And (@Recheck.Russell.Circle.sep Nat (@Recheck.Russell.Circle.round4 Nat R) 0 2 1 3) (And (Not (@Recheck.Russell.Circle.sep Nat (@Recheck.Russell.Circle.round4 Nat R) 0 1 2 3)) (And (@Recheck.Russell.Circle.sep Nat (@Recheck.Russell.Circle.round4 Nat Q) 0 2 1 3) (And (@Recheck.Russell.Circle.sees Nat R 0 1 3) (Not (@Recheck.Russell.Circle.sees Nat Q 0 1 3)))))
~~~

</details>

## S56

`Recheck.Russell.Predicates.allSymmetric`　[Lean 声明与证明](../checks/Russell.lean#L948) · [原条 2408](../entries/09-Russell.md#2408)

对域 A 上任意对称且无自环的关系 R，都可给每个 x 配一个在 A×A 上的谓词 P(x)，使 (x,x) 满足 P(x)，并使 R(x,y) 成立当且仅当 P(x)、P(y) 没有共同实例。

**范围**　把任意相容的一对作为一个可能的承载者。这里只按外延解释不相容。

~~~text
∀ {A : Type u_1} (R : A → A → Prop), (∀ (x y : A), R x y → R y x) → (∀ (x : A), ¬R x x) → ∃ (P : A → A × A → Prop), (∀ (x : A), P x (x, x)) ∧ ∀ (x y : A), R x y ↔ Recheck.Russell.Predicates.apart P x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (R : A → A → Prop), (∀ (x y : A), R x y → R y x) → (∀ (x : A), Not (R x x)) → @Exists (A → Prod A A → Prop) fun (P : A → Prod A A → Prop) => And (∀ (x : A), P x (@Prod.mk A A x x)) (∀ (x y : A), Iff (R x y) (@Recheck.Russell.Predicates.apart A (Prod A A) P x y))
~~~

</details>

## S57

`Recheck.Russell.Predicates.noDirection`　[Lean 声明与证明](../checks/Russell.lean#L965) · [原条 2409](../entries/09-Russell.md#2409)

只由两谓词不能在同一项上成立来判断关系，必然得到对称关系。

**范围**　即使任意扩展实例域也不能靠这一项判据表达有边的非对称关系。

~~~text
∀ {A D : Type u_1} (P : A → D → Prop) (x y : A), Recheck.Russell.Predicates.apart P x y ↔ Recheck.Russell.Predicates.apart P y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A D : Type u_1} (P : A → D → Prop) (x y : A), Iff (@Recheck.Russell.Predicates.apart A D P x y) (@Recheck.Russell.Predicates.apart A D P y x)
~~~

</details>

## S58

`Recheck.Russell.Predicates.coverFinite`　[Lean 声明与证明](../checks/Russell.lean#L970) · [原条 2408](../entries/09-Russell.md#2408)

有限域全体到自身的单射满射。

**范围**　复用主库归纳数的严格部分不等数性质。下条用来计算所需实例数目。

~~~text
∀ {k : Nat} (f : Fin k → Fin k), (∀ (x y : Fin k), f x = f y → x = y) → ∀ (z : Fin k), ∃ (i : Fin k), f i = z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {k : Nat} (f : Fin k → Fin k), (∀ (x y : Fin k), @Eq (Fin k) (f x) (f y) → @Eq (Fin k) x y) → ∀ (z : Fin k), @Exists (Fin k) fun (i : Fin k) => @Eq (Fin k) (f i) z
~~~

</details>

## S59

`Recheck.Russell.Predicates.fiveObjects`　[Lean 声明与证明](../checks/Russell.lean#L990) · [原条 2408](../entries/09-Russell.md#2408)

指定的五点冲突关系对称且无自环。若实例也限于这五点，就无法给各点配上谓词，使任意两点冲突恰好等于两谓词没有共同实例。

**范围**　两组各二点、三点，组内异点不相容。跨组的六种相容各需不同见证。此处甚至没有要求每点满足分给自己的谓词。

~~~text
(∀ (x y : Fin 5), Recheck.Russell.Predicates.conflict x y → Recheck.Russell.Predicates.conflict y x) ∧ (∀ (x : Fin 5), ¬Recheck.Russell.Predicates.conflict x x) ∧ ¬∃ (P : Fin 5 → Fin 5 → Prop), ∀ (x y : Fin 5), Recheck.Russell.Predicates.conflict x y ↔ Recheck.Russell.Predicates.apart P x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x y : Fin 5), Recheck.Russell.Predicates.conflict x y → Recheck.Russell.Predicates.conflict y x) (And (∀ (x : Fin 5), Not (Recheck.Russell.Predicates.conflict x x)) (Not (@Exists (Fin 5 → Fin 5 → Prop) fun (P : Fin 5 → Fin 5 → Prop) => ∀ (x y : Fin 5), Iff (Recheck.Russell.Predicates.conflict x y) (@Recheck.Russell.Predicates.apart (Fin 5) (Fin 5) P x y))))
~~~

</details>

## S60

`Recheck.Russell.Predicates.family`　[Lean 声明与证明](../checks/Russell.lean#L1025) · [原条 2417](../entries/09-Russell.md#2417)

如果兄弟关系总把给定亲子关系带到另一个孩子身上，先亲子后兄弟所得恰是亲子关系的充要条件是每个孩子都有同一亲长的兄弟作见证。

**范围**　换正第 48 页的次序后仍缺存在条件。这里「兄弟」从兄弟指向其同胞。

~~~text
∀ {A : Type u_1} (parent brother : A → A → Prop), (∀ (x y z : A), parent x y → brother y z → parent x z) → (PhilosophyLean.Russell.Book.Kinds.product parent brother = parent ↔ ∀ (x z : A), parent x z → ∃ (y : A), parent x y ∧ brother y z)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (parent brother : A → A → Prop), (∀ (x y z : A), parent x y → brother y z → parent x z) → Iff (@Eq (A → A → Prop) (@PhilosophyLean.Russell.Book.Kinds.product A A A parent brother) parent) (∀ (x z : A), parent x z → @Exists A fun (y : A) => And (parent x y) (brother y z))
~~~

</details>

## S61

`Recheck.Russell.Predicates.onlyChild`　[Lean 声明与证明](../checks/Russell.lean#L1038) · [原条 2417](../entries/09-Russell.md#2417)

若只给一个亲子对，没有兄弟边，两种次序的积都空，亲子关系却不空。

**范围**　只把两个亲属名对调还不能使关于亲子关系的等式普遍成立。

~~~text
let p := fun (x y : Bool) => x = false ∧ y = true; let b := fun (x x : Bool) => False; PhilosophyLean.Russell.Book.Kinds.product p b = b ∧ PhilosophyLean.Russell.Book.Kinds.product b p = b ∧ p ≠ b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let p := fun (x y : Bool) => And (@Eq Bool x false) (@Eq Bool y true); let b := fun (x x : Bool) => False; And (@Eq (Bool → Bool → Prop) (@PhilosophyLean.Russell.Book.Kinds.product Bool Bool Bool p b) b) (And (@Eq (Bool → Bool → Prop) (@PhilosophyLean.Russell.Book.Kinds.product Bool Bool Bool b p) b) (@Ne (Bool → Bool → Prop) p b))
~~~

</details>

## S62

`Recheck.Russell.Maps.allFormulas`　[Lean 声明与证明](../checks/Russell.lean#L1063) · [原条 2436](../entries/09-Russell.md#2436)

对固定的满射，所有带赋值的式子都向前保真，当且仅当映射单射且逐对保持和反映关系。

**范围**　必要方向只用关系原子、它的否定和不等式。未从无自由变元的句子推出同构。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), PhilosophyLean.Russell.Book.Infinite.Onto f → (Recheck.Russell.Maps.Carries P Q f ↔ PhilosophyLean.Russell.Book.Infinite.Inj f ∧ ∀ (i j : A), P i j ↔ Q (f i) (f j))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), @PhilosophyLean.Russell.Book.Infinite.Onto A B f → Iff (@Recheck.Russell.Maps.Carries A B P Q f) (And (@PhilosophyLean.Russell.Book.Infinite.Inj A B f) (∀ (i j : A), Iff (P i j) (Q (f i) (f j))))
~~~

</details>

## S63

`Recheck.Russell.Maps.freeRelation`　[Lean 声明与证明](../checks/Russell.lean#L1080) · [原条 2454](../entries/09-Russell.md#2454)

已给左边的关系，右边的关系可随意挑选。能使两个全底域同构，恰须底域等势。

**范围**　构造取左边各有向对的像。若右边已有待考察的物理关系，这个量词次序不适用。

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), (∃ (Q : B → B → Prop), Nonempty (PhilosophyLean.Russell.Book.Correlator P Q)) ↔ PhilosophyLean.Russell.Book.Infinite.Same A B
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), Iff (@Exists (B → B → Prop) fun (Q : B → B → Prop) => Nonempty (@PhilosophyLean.Russell.Book.Correlator A B P Q)) (PhilosophyLean.Russell.Book.Infinite.Same A B)
~~~

</details>

## S64

`Recheck.Russell.Maps.freeField`　[Lean 声明与证明](../checks/Russell.lean#L1096) · [原条 2454](../entries/09-Russell.md#2454)

只要求罗素意义下的相似时，右边有地方单射地容下左边每个参关系项便够了，反过来也必要。

**范围**　允许右边未被用到的项保持孤立。左边的关系域也可以为空。

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), (∃ (Q : B → B → Prop), PhilosophyLean.Russell.Book.Likeness.Like P Q) ↔ ∃ (f : Subtype (PhilosophyLean.Russell.Book.inField P) → B), PhilosophyLean.Russell.Book.Infinite.Inj f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), Iff (@Exists (B → B → Prop) fun (Q : B → B → Prop) => @PhilosophyLean.Russell.Book.Likeness.Like A B P Q) (@Exists (@Subtype A (@PhilosophyLean.Russell.Book.inField A P) → B) fun (f : @Subtype A (@PhilosophyLean.Russell.Book.inField A P) → B) => @PhilosophyLean.Russell.Book.Infinite.Inj (@Subtype A (@PhilosophyLean.Russell.Book.inField A P)) B f)
~~~

</details>

## S65

`Recheck.Russell.Maps.fieldSum`　[Lean 声明与证明](../checks/Russell.lean#L1131) · [原条 2445](../entries/09-Russell.md#2445)

两对相似关系先分别限到实际关系域，再作有向和，两和有全底域同构。

**范围**　两边类型可不同。和中允许保留因另一块为空而没有跨块箭头的情形。

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {D : Type u_4} {P : A → A → Prop} {Q : B → B → Prop} {R : C → C → Prop} {S : D → D → Prop}, PhilosophyLean.Russell.Book.Likeness.Like P R → PhilosophyLean.Russell.Book.Likeness.Like Q S → Nonempty (PhilosophyLean.Russell.Book.Correlator (PhilosophyLean.Russell.Book.Likeness.join True (PhilosophyLean.Russell.Book.Likeness.onField P) (PhilosophyLean.Russell.Book.Likeness.onField Q)) (PhilosophyLean.Russell.Book.Likeness.join True (PhilosophyLean.Russell.Book.Likeness.onField R) (PhilosophyLean.Russell.Book.Likeness.onField S)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {D : Type u_4} {P : A → A → Prop} {Q : B → B → Prop} {R : C → C → Prop} {S : D → D → Prop}, @PhilosophyLean.Russell.Book.Likeness.Like A C P R → @PhilosophyLean.Russell.Book.Likeness.Like B D Q S → Nonempty (@PhilosophyLean.Russell.Book.Correlator (Sum (@Subtype A (@PhilosophyLean.Russell.Book.inField A P)) (@Subtype B (@PhilosophyLean.Russell.Book.inField B Q))) (Sum (@Subtype C (@PhilosophyLean.Russell.Book.inField C R)) (@Subtype D (@PhilosophyLean.Russell.Book.inField D S))) (@PhilosophyLean.Russell.Book.Likeness.join (@Subtype A (@PhilosophyLean.Russell.Book.inField A P)) (@Subtype B (@PhilosophyLean.Russell.Book.inField B Q)) True (@PhilosophyLean.Russell.Book.Likeness.onField A P) (@PhilosophyLean.Russell.Book.Likeness.onField B Q)) (@PhilosophyLean.Russell.Book.Likeness.join (@Subtype C (@PhilosophyLean.Russell.Book.inField C R)) (@Subtype D (@PhilosophyLean.Russell.Book.inField D S)) True (@PhilosophyLean.Russell.Book.Likeness.onField C R) (@PhilosophyLean.Russell.Book.Likeness.onField D S)))
~~~

</details>

## S66

`Recheck.Russell.Maps.noSingleton`　[Lean 声明与证明](../checks/Russell.lean#L1140) · [原条 2441](../entries/09-Russell.md#2441)

若关系 P 无自环，则对每个属于 P 的关系场的 i，都还有一个也在该场内且异于 i 的 j。

**范围**　这解释了单项系列为什么需要指定载体。只使用非自返性。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (i : A), ¬P i i) → ∀ {i : A}, PhilosophyLean.Russell.Book.inField P i → ∃ (j : A), PhilosophyLean.Russell.Book.inField P j ∧ j ≠ i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (i : A), Not (P i i)) → ∀ {i : A}, @PhilosophyLean.Russell.Book.inField A P i → @Exists A fun (j : A) => And (@PhilosophyLean.Russell.Book.inField A P j) (@Ne A j i)
~~~

</details>

## S67

`Recheck.Russell.Maps.joiningIsolated`　[Lean 声明与证明](../checks/Russell.lean#L1149) · [原条 2445](../entries/09-Russell.md#2445)

若把新箭头从整个背景连到另一块，左块的一项和两项空关系本来相似，各加一项后却不再相似。

**范围**　随意保留旧孤立点会使它们参与关系，不能照搬按关系域给的加法。

~~~text
PhilosophyLean.Russell.Book.Likeness.Like (Recheck.Russell.Maps.blank Unit) (Recheck.Russell.Maps.blank Bool) ∧ ¬PhilosophyLean.Russell.Book.Likeness.Like (PhilosophyLean.Russell.Book.Likeness.join True (Recheck.Russell.Maps.blank Unit) (Recheck.Russell.Maps.blank Unit)) (PhilosophyLean.Russell.Book.Likeness.join True (Recheck.Russell.Maps.blank Bool) (Recheck.Russell.Maps.blank Unit))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Likeness.Like Unit Bool (Recheck.Russell.Maps.blank Unit) (Recheck.Russell.Maps.blank Bool)) (Not (@PhilosophyLean.Russell.Book.Likeness.Like (Sum Unit Unit) (Sum Bool Unit) (@PhilosophyLean.Russell.Book.Likeness.join Unit Unit True (Recheck.Russell.Maps.blank Unit) (Recheck.Russell.Maps.blank Unit)) (@PhilosophyLean.Russell.Book.Likeness.join Bool Unit True (Recheck.Russell.Maps.blank Bool) (Recheck.Russell.Maps.blank Unit))))
~~~

</details>

## S68

`Recheck.Russell.Maps.withRecord`　[Lean 声明与证明](../checks/Russell.lean#L1167) · [原条 2454](../entries/09-Russell.md#2454)

若指定一批有序对 U 的真值，存在满足记录又同构的关系，恰当存在一套双射在这些位置上已符合记录。

**范围**　其余对仍可依同构填写。只固定观测范围，未解答人怎样认识外界。

~~~text
∀ {A : Type u_1} {B : Type u_2} (P : A → A → Prop) (U R : B → B → Prop), (∃ (Q : B → B → Prop), Recheck.Russell.Maps.Agrees U R Q ∧ Nonempty (PhilosophyLean.Russell.Book.Correlator P Q)) ↔ ∃ (f : A → B), PhilosophyLean.Russell.Book.Infinite.Inj f ∧ PhilosophyLean.Russell.Book.Infinite.Onto f ∧ ∀ (i j : A), U (f i) (f j) → (R (f i) (f j) ↔ P i j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} (P : A → A → Prop) (U R : B → B → Prop), Iff (@Exists (B → B → Prop) fun (Q : B → B → Prop) => And (@Recheck.Russell.Maps.Agrees B U R Q) (Nonempty (@PhilosophyLean.Russell.Book.Correlator A B P Q))) (@Exists (A → B) fun (f : A → B) => And (@PhilosophyLean.Russell.Book.Infinite.Inj A B f) (And (@PhilosophyLean.Russell.Book.Infinite.Onto A B f) (∀ (i j : A), U (f i) (f j) → Iff (R (f i) (f j)) (P i j))))
~~~

</details>

## S69

`Recheck.Russell.Maps.twoAlphabets`　[Lean 声明与证明](../checks/Russell.lean#L1196) · [原条 2454](../entries/09-Russell.md#2454)

纽曼的四个名字中，异字母表恰好给出星形图的无向边。若照式一只从 a 连出去，纵使改名也不可能同构。

**范围**　1928 年论文第 145–146 页。图一没有箭头，式一却指定两端的次序。保留两种读法。

~~~text
(∀ (a b : Fin 4), Recheck.Russell.Maps.different a b ↔ Recheck.Russell.Maps.star a b ∨ Recheck.Russell.Maps.star b a) ∧ ¬PhilosophyLean.Russell.Book.Likeness.Like Recheck.Russell.Maps.star Recheck.Russell.Maps.different
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (a b : Fin 4), Iff (Recheck.Russell.Maps.different a b) (Or (Recheck.Russell.Maps.star a b) (Recheck.Russell.Maps.star b a))) (Not (@PhilosophyLean.Russell.Book.Likeness.Like (Fin 4) (Fin 4) Recheck.Russell.Maps.star Recheck.Russell.Maps.different))
~~~

</details>

## S70

`Recheck.Russell.Maps.wholeField`　[Lean 声明与证明](../checks/Russell.lean#L1215) · [原条 2454](../entries/09-Russell.md#2454)

要求目标全体恰为关系域，能赋予它与 P 相似的关系，当且仅当它同 P 的实际关系域等势。

**范围**　纽曼第 140 页明写 with A as field。这里验一个二元谓词，容许按配对指定关系的外延。

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), (∃ (Q : B → B → Prop), (∀ (b : B), PhilosophyLean.Russell.Book.inField Q b) ∧ PhilosophyLean.Russell.Book.Likeness.Like P Q) ↔ PhilosophyLean.Russell.Book.Infinite.Same (Subtype (PhilosophyLean.Russell.Book.inField P)) B
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), Iff (@Exists (B → B → Prop) fun (Q : B → B → Prop) => And (∀ (b : B), @PhilosophyLean.Russell.Book.inField B Q b) (@PhilosophyLean.Russell.Book.Likeness.Like A B P Q)) (PhilosophyLean.Russell.Book.Infinite.Same (@Subtype A (@PhilosophyLean.Russell.Book.inField A P)) B)
~~~

</details>

## S71

`Recheck.Russell.Maps.descends`　[Lean 声明与证明](../checks/Russell.lean#L1245) · [原条 2454](../entries/09-Russell.md#2454)

要在记录 f 上读回关系 P，恰须两端各自记录相同的两对，总给出同一判断。

**范围**　f 可把多项合一。目标域中未实际取得的记录不受限制。

~~~text
∀ {A : Type u_1} {B : Type u_2} (P : A → A → Prop) (f : A → B), (∃ (Q : B → B → Prop), ∀ (a b : A), P a b ↔ Q (f a) (f b)) ↔ Recheck.Russell.Maps.Stable P f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} (P : A → A → Prop) (f : A → B), Iff (@Exists (B → B → Prop) fun (Q : B → B → Prop) => ∀ (a b : A), Iff (P a b) (Q (f a) (f b))) (@Recheck.Russell.Maps.Stable A B P f)
~~~

</details>

## S72

`Recheck.Russell.Maps.coarseTranslation`　[Lean 声明与证明](../checks/Russell.lean#L1259) · [原条 2454](../entries/09-Russell.md#2454)

把各项映到全部实际取得的记录，假定关系实例双向相合。未写同一号的每个式子，按相应赋值保真也保假。

**范围**　这是一种具体的半相似读法，正反都用到关系条件，量词用到满射。未说任一观测都有这一性质。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), PhilosophyLean.Russell.Book.Infinite.Onto f → (∀ (i j : A), P i j ↔ Q (f i) (f j)) → ∀ (p : PhilosophyLean.Russell.Book.Likeness.SentencePart), Recheck.Russell.Maps.withoutSame p → ∀ (e : Nat → A), PhilosophyLean.Russell.Book.Likeness.readAs P e p ↔ PhilosophyLean.Russell.Book.Likeness.readAs Q (f ∘ e) p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), @PhilosophyLean.Russell.Book.Infinite.Onto A B f → (∀ (i j : A), Iff (P i j) (Q (f i) (f j))) → ∀ (p : PhilosophyLean.Russell.Book.Likeness.SentencePart), Recheck.Russell.Maps.withoutSame p → ∀ (e : Nat → A), Iff (@PhilosophyLean.Russell.Book.Likeness.readAs A P e p) (@PhilosophyLean.Russell.Book.Likeness.readAs B Q (@Function.comp Nat A B f e) p)
~~~

</details>

## S73

`Recheck.Russell.Maps.withoutEquality`　[Lean 声明与证明](../checks/Russell.lean#L1280) · [原条 2454](../entries/09-Russell.md#2454)

对满射，所有不含同一号的式子能向前传，恰当关系在各对上双向一致。

**范围**　必要性只需检验关系原子及否定。允许全称量词与自由变量，仍不强迫单射。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), PhilosophyLean.Russell.Book.Infinite.Onto f → ((∀ (p : PhilosophyLean.Russell.Book.Likeness.SentencePart), Recheck.Russell.Maps.withoutSame p → ∀ (e : Nat → A), PhilosophyLean.Russell.Book.Likeness.readAs P e p → PhilosophyLean.Russell.Book.Likeness.readAs Q (f ∘ e) p) ↔ ∀ (i j : A), P i j ↔ Q (f i) (f j))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), @PhilosophyLean.Russell.Book.Infinite.Onto A B f → Iff (∀ (p : PhilosophyLean.Russell.Book.Likeness.SentencePart), Recheck.Russell.Maps.withoutSame p → ∀ (e : Nat → A), @PhilosophyLean.Russell.Book.Likeness.readAs A P e p → @PhilosophyLean.Russell.Book.Likeness.readAs B Q (@Function.comp Nat A B f e) p) (∀ (i j : A), Iff (P i j) (Q (f i) (f j)))
~~~

</details>

## S74

`Recheck.Russell.Maps.collapsed`　[Lean 声明与证明](../checks/Russell.lean#L1293) · [原条 2454](../entries/09-Russell.md#2454)

把两项都映到唯一项。即使所有有序对的关系都成立，闭句「至多一项」在两边仍有不同的真值。

**范围**　原子关系及其否定在两边一致。结论只保证这套语言里确有受损的式子。

~~~text
let P := fun (x x : Bool) => True; let Q := fun (x x : Unit) => True; let f := fun (x : Bool) => (); PhilosophyLean.Russell.Book.Infinite.Onto f ∧ (∀ (i j : Bool), P i j ↔ Q (f i) (f j)) ∧ ∀ (e : Nat → Bool), ¬PhilosophyLean.Russell.Book.Likeness.readAs P e Recheck.Russell.Maps.atMostOne ∧ PhilosophyLean.Russell.Book.Likeness.readAs Q (f ∘ e) Recheck.Russell.Maps.atMostOne
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let P := fun (x x : Bool) => True; let Q := fun (x x : Unit) => True; let f := fun (x : Bool) => Unit.unit; And (@PhilosophyLean.Russell.Book.Infinite.Onto Bool Unit f) (And (∀ (i j : Bool), Iff (P i j) (Q (f i) (f j))) (∀ (e : Nat → Bool), And (Not (@PhilosophyLean.Russell.Book.Likeness.readAs Bool P e Recheck.Russell.Maps.atMostOne)) (@PhilosophyLean.Russell.Book.Likeness.readAs Unit Q (@Function.comp Nat Bool Unit f e) Recheck.Russell.Maps.atMostOne)))
~~~

</details>
