# 罗素的函数极限和连续性　·　Limits

[校记与原典位置](../Limits.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Limits.lean)

## S1

`Recheck.Limits.failure`　[Lean 声明与证明](../checks/Limits.lean#L18) · [原条 2605](../entries/09-Russell.md#2605)

若 N 和 M 分别构成输入次序 Q 与输出次序 P 的区间邻域基，则 f 在 a 不连续，当且仅当存在围绕 f(a) 的一档输出容差，使 a 的每个输入邻域中都有一点，其函数值超出这档容差。

**范围**　只假定两套邻域各与它那一列的开区间互相细化。否定整个全称，得到一个容差见证。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop}, PhilosophyLean.Russell.Book.Oscillation.Basis Q N → PhilosophyLean.Russell.Book.Oscillation.Basis P M → (¬PhilosophyLean.Russell.Book.ContinuousAt Q P f a ↔ ∃ (σ : J), ∀ (ε : I), ∃ (t : A), N ε a t ∧ ¬M σ (f a) (f t))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop}, @PhilosophyLean.Russell.Book.Oscillation.Basis A I Q N → @PhilosophyLean.Russell.Book.Oscillation.Basis B J P M → Iff (Not (@PhilosophyLean.Russell.Book.ContinuousAt A B Q P f a)) (@Exists J fun (σ : J) => ∀ (ε : I), @Exists A fun (t : A) => And (N ε a t) (Not (M σ (f a) (f t))))
~~~

</details>

## S2

`Recheck.Limits.wide`　[Lean 声明与证明](../checks/Limits.lean#L40) · [原条 2605](../entries/09-Russell.md#2605)

若输入邻域的档位域非空，且围绕 f(a) 的某一输出容差 s 容纳每个 f(t)，则并非对每一输出容差和每一输入档位都能在 a 的相应邻域里找到超出该容差的例子。

**范围**　只需存在一个输入邻域。原文的有界函数可选足够大的正容差。

~~~text
∀ {A : Type u_1} {B : Type u_2} {a : A} {f : A → B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop} [inst : Nonempty I] (s : J), (∀ (t : A), M s (f a) (f t)) → ¬∀ (σ : J) (ε : I), ∃ (t : A), N ε a t ∧ ¬M σ (f a) (f t)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {a : A} {f : A → B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop} [inst : Nonempty I] (s : J), (∀ (t : A), M s (f a) (f t)) → Not (∀ (σ : J) (ε : I), @Exists A fun (t : A) => And (N ε a t) (Not (M σ (f a) (f t))))
~~~

</details>

## S3

`Recheck.Limits.closedInput`　[Lean 声明与证明](../checks/Limits.lean#L53) · [原条 2622](../entries/09-Russell.md#2622)

设输入带严格全序。若函数 f 在 a 的左右两侧均以 f(a) 为极限，则每个包住 f(a) 的开区间都包含某个包住 a 的闭区间上的全部函数值。

**范围**　两边各有两个起点，分别并到较近的那个起点。比较《数学原理》第 728、741 页。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Both Q P f a (f a) → Recheck.Limits.Whole Q P f a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Oscillation.Both A B Q P f a (f a) → @Recheck.Limits.Whole A B Q P f a
~~~

</details>

## S4

`Recheck.Limits.four`　[Lean 声明与证明](../checks/Limits.lean#L65) · [原条 2623](../entries/09-Russell.md#2623)

设输入带严格全序 Q，函数值 f(a) 在 P 中有前项和后项。若每个包住 f(a) 的开区间都包含某个包住 a 的闭区间的全部像，则 f 在 a 处两侧都以 f(a) 为极限。

**范围**　无需在自变量列中另外找靠近端点的新项。带端点的原区间已经给出半开尾段的起点。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → Recheck.Limits.Whole Q P f a → PhilosophyLean.Russell.Book.Oscillation.Both Q P f a (f a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Oscillation.Interior B P (f a) → @Recheck.Limits.Whole A B Q P f a → @PhilosophyLean.Russell.Book.Oscillation.Both A B Q P f a (f a)
~~~

</details>

## S5

`Recheck.Limits.choices`　[Lean 声明与证明](../checks/Limits.lean#L89) · [原条 2623](../entries/09-Russell.md#2623)

设输入为严格全序，a 每一侧的项与 a 之间都还有项，且 f(a) 是值域内点。则 f 在 a 连续，当且仅当包含 f(a) 的每个开区间都含有某个包住 a 的闭区间的全部像。

**范围**　输入开区间按《导论》第 115 页，输入闭区间按卷二第 728 页。仍假定自变量排成严格全序。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (PhilosophyLean.Russell.Book.ContinuousAt Q P f a ↔ Recheck.Limits.Whole Q P f a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Oscillation.Approached A Q a → @PhilosophyLean.Russell.Book.Oscillation.Approached A (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) a → @PhilosophyLean.Russell.Book.Oscillation.Interior B P (f a) → Iff (@PhilosophyLean.Russell.Book.ContinuousAt A B Q P f a) (@Recheck.Limits.Whole A B Q P f a)
~~~

</details>

## S6

`Recheck.Limits.closedFails`　[Lean 声明与证明](../checks/Limits.lean#L95) · [原条 2632](../entries/09-Russell.md#2632)

自然数上的恒等函数在一处通过开输入测试，却未通过含端点的输入测试。

**范围**　开区间可以只剩一，含端点还得看零。一作自变量时有紧邻项，作函数值时也有。

~~~text
PhilosophyLean.Russell.Book.ContinuousAt PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual id 1 ∧ ¬Recheck.Limits.Whole PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual id 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.ContinuousAt Nat Nat PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (@id Nat) 1) (Not (@Recheck.Limits.Whole Nat Nat PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (@id Nat) 1))
~~~

</details>

## S7

`Recheck.Limits.tighten`　[Lean 声明与证明](../checks/Limits.lean#L107) · [原条 2636](../entries/09-Russell.md#2636)

若值序 P 是严格全序且 b 两侧均无紧邻项，则对 f 在 a 处以 b 为候选值的单侧检验，输出阈值留等号与取严格不等号等价。

**范围**　从卷二第 725 页式 C 的带等号条件走到其下一行。须越过的界点给定后，另选一个更近的。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial P → Recheck.Limits.Free P b → (Recheck.Limits.Loose Q P f a b ↔ PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, @PhilosophyLean.Russell.Book.Serial B P → @Recheck.Limits.Free B P b → Iff (@Recheck.Limits.Loose A B Q P f a b) (@PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b)
~~~

</details>

## S8

`Recheck.Limits.looseOnly`　[Lean 声明与证明](../checks/Limits.lean#L130) · [原条 2636](../entries/09-Russell.md#2636)

以输入、值域上的自然数通常次序为准，在输入点一把一当作候选极限，常零函数通过非严格的单侧检验，却通不过严格检验。

**范围**　当给定阈值恰为零，恒达到和终于严格超过有区别。这里输入和输出都取自然数。

~~~text
Recheck.Limits.Loose PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (fun (x : Nat) => 0) 1 1 ∧ ¬PhilosophyLean.Russell.Book.Oscillation.Side PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (fun (x : Nat) => 0) 1 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Limits.Loose Nat Nat PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (fun (x : Nat) => 0) 1 1) (Not (@PhilosophyLean.Russell.Book.Oscillation.Side Nat Nat PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (fun (x : Nat) => 0) 1 1))
~~~

</details>

## S9

`Recheck.Limits.localEdge`　[Lean 声明与证明](../checks/Limits.lean#L144) · [原条 2617](../entries/09-Russell.md#2617)

若输入和值域各成严格全序，且 f 在 a 处沿指定一侧以 b 为极限，则 b 是该侧最终下截段的上边界。

**范围**　若 b 已在该段中，就用 b 作证。否则一段内值都严格低于 b，再从同一段找高于指定值的项。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b → PhilosophyLean.Russell.Book.Boundary P (PhilosophyLean.Russell.Book.Oscillation.Ultimate Q P f a) b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b → @PhilosophyLean.Russell.Book.Boundary B P (@PhilosophyLean.Russell.Book.Oscillation.Ultimate A B Q P f a) b
~~~

</details>

## S10

`Recheck.Limits.edges`　[Lean 声明与证明](../checks/Limits.lean#L161) · [原条 2617](../entries/09-Russell.md#2617)

在两列都是严格全序时，严格的单侧条件恰好给出两条最终截段的同一边界。

**范围**　补强正文 sameEdges。这里既没有假定所有极限都存在，也没有删掉卷二对连续点另列的限制。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → (PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b ↔ PhilosophyLean.Russell.Book.Oscillation.TwoEdges Q P f a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → Iff (@PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b) (@PhilosophyLean.Russell.Book.Oscillation.TwoEdges A B Q P f a b)
~~~

</details>

## S11

`Recheck.Limits.fourAt`　[Lean 声明与证明](../checks/Limits.lean#L168) · [原条 2636](../entries/09-Russell.md#2636)

若输入与值域各成严格全序，f(a) 为值域内点，则每个包住 f(a) 的开区间都包含某个包住 a 的闭区间的全部像，当且仅当在输入正序和反序两侧分别取出的上下两界都是 f(a)。

**范围**　用闭输入区间和严格的输出阈值。此处专门把两种端点条件分离，未把值无紧邻项写入定义。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (Recheck.Limits.Whole Q P f a ↔ PhilosophyLean.Russell.Book.Oscillation.TwoEdges Q P f a (f a) ∧ PhilosophyLean.Russell.Book.Oscillation.TwoEdges (PhilosophyLean.Russell.Book.Kinds.rev Q) P f a (f a))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Oscillation.Interior B P (f a) → Iff (@Recheck.Limits.Whole A B Q P f a) (And (@PhilosophyLean.Russell.Book.Oscillation.TwoEdges A B Q P f a (f a)) (@PhilosophyLean.Russell.Book.Oscillation.TwoEdges A B (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) P f a (f a)))
~~~

</details>

## S12

`Recheck.Limits.openFour`　[Lean 声明与证明](../checks/Limits.lean#L174) · [原条 2636](../entries/09-Russell.md#2636)

若输入、值域各成严格全序，a 的任一前项或后项与 a 之间都还有项，且 f(a) 是值序内点，则 f 在 a 连续，当且仅当从左右分别取得的上下四个界都是 f(a)。

**范围**　这是补强正文 fourEdges 的结果。不能从这里删去自变量的条件，见 closedFails。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (PhilosophyLean.Russell.Book.ContinuousAt Q P f a ↔ PhilosophyLean.Russell.Book.Oscillation.TwoEdges Q P f a (f a) ∧ PhilosophyLean.Russell.Book.Oscillation.TwoEdges (PhilosophyLean.Russell.Book.Kinds.rev Q) P f a (f a))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Oscillation.Approached A Q a → @PhilosophyLean.Russell.Book.Oscillation.Approached A (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) a → @PhilosophyLean.Russell.Book.Oscillation.Interior B P (f a) → Iff (@PhilosophyLean.Russell.Book.ContinuousAt A B Q P f a) (And (@PhilosophyLean.Russell.Book.Oscillation.TwoEdges A B Q P f a (f a)) (@PhilosophyLean.Russell.Book.Oscillation.TwoEdges A B (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) P f a (f a)))
~~~

</details>

## S13

`Recheck.Limits.common`　[Lean 声明与证明](../checks/Limits.lean#L185) · [原条 2606](../entries/09-Russell.md#2606)

取所有从某处起容纳全部值的类，对相应下截段求交，恰好得到逐个尾段求出的最终下截段。

**范围**　反向直接用一个尾段的值域作容纳类，不要求知道什么叫极限或有任何界。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} (z : B), Recheck.Limits.ThroughClasses Q P f a z ↔ PhilosophyLean.Russell.Book.Oscillation.Ultimate Q P f a z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} (z : B), Iff (@Recheck.Limits.ThroughClasses A B Q P f a z) (@PhilosophyLean.Russell.Book.Oscillation.Ultimate A B Q P f a z)
~~~

</details>

## S14

`Recheck.Limits.allClasses`　[Lean 声明与证明](../checks/Limits.lean#L196) · [原条 2614](../entries/09-Russell.md#2614)

设值域带完备的严格全序 P。函数 f 在 a 处沿 Q 这一侧有极限值 b，当且仅当该侧的最终振荡类至多有一项。

**范围**　从全称取界直接取得最终下截段的界，空和全的情形也算。与对有界非空子类才要求完备的 swingTest 分开。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Infinite.Complete P → ((∃ (b : B), PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b) ↔ PhilosophyLean.Russell.Book.Oscillation.AtMostOne (PhilosophyLean.Russell.Book.Oscillation.Swing Q P f a))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Infinite.Complete B P → Iff (@Exists B fun (b : B) => @PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b) (@PhilosophyLean.Russell.Book.Oscillation.AtMostOne B (@PhilosophyLean.Russell.Book.Oscillation.Swing A B Q P f a))
~~~

</details>

## S15

`Recheck.Limits.limited`　[Lean 声明与证明](../checks/Limits.lean#L205) · [原条 2614](../entries/09-Russell.md#2614)

设输入、值域都带严格全序，值域有界完备，点 a 有前项，且有上下两界夹住函数的全部取值，允许取到界。则函数沿输入次序在 a 处有单侧极限，当且仅当该侧的最终振荡类至多含一项。

**范围**　取 a 以前任一项作起点即可得到所需局部有界性。这里还用到 a 确有前项。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.BoundedComplete P → (∃ (y : A), Q y a) → (∃ (l : B), ∃ (r : B), ∀ (t : A), PhilosophyLean.Russell.Book.Oscillation.Weak P l (f t) ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P (f t) r) → ((∃ (b : B), PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b) ↔ PhilosophyLean.Russell.Book.Oscillation.AtMostOne (PhilosophyLean.Russell.Book.Oscillation.Swing Q P f a))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Oscillation.BoundedComplete B P → (@Exists A fun (y : A) => Q y a) → (@Exists B fun (l : B) => @Exists B fun (r : B) => ∀ (t : A), And (@PhilosophyLean.Russell.Book.Oscillation.Weak B P l (f t)) (@PhilosophyLean.Russell.Book.Oscillation.Weak B P (f t) r)) → Iff (@Exists B fun (b : B) => @PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b) (@PhilosophyLean.Russell.Book.Oscillation.AtMostOne B (@PhilosophyLean.Russell.Book.Oscillation.Swing A B Q P f a))
~~~

</details>

## S16

`Recheck.Limits.only`　[Lean 声明与证明](../checks/Limits.lean#L215) · [原条 2620](../entries/09-Russell.md#2620)

若输入和值域各成严格全序，且 b 和 c 都是 f 在 a 处同一侧的严格单侧极限，则 b=c。

**范围**　两列是严格全序即可。本条另由最终下截段的边界唯一性给出，去掉原证明的全局稠密条件。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → ∀ {c : B}, PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b → PhilosophyLean.Russell.Book.Oscillation.Side Q P f a c → b = c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → ∀ {c : B}, @PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b → @PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a c → @Eq B b c
~~~

</details>

## S17

`Recheck.Limits.repair`　[Lean 声明与证明](../checks/Limits.lean#L223) · [原条 2620](../entries/09-Russell.md#2620)

设输入带严格全序，a 的任一前项、后项与 a 之间都各有一项，且 b 在值序中有前项和后项。那么只把 f 在 a 处的值改为 b 后函数在 a 连续，当且仅当原函数在 a 两侧都趋于 b。

**范围**　两侧须能向 a 逼近。左右极限都不用 a 处的值，区间连续要用该值。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P b → (PhilosophyLean.Russell.Book.ContinuousAt Q P (Recheck.Limits.setAt f a b) a ↔ PhilosophyLean.Russell.Book.Oscillation.Both Q P f a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Oscillation.Approached A Q a → @PhilosophyLean.Russell.Book.Oscillation.Approached A (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) a → @PhilosophyLean.Russell.Book.Oscillation.Interior B P b → Iff (@PhilosophyLean.Russell.Book.ContinuousAt A B Q P (@Recheck.Limits.setAt A B f a b) a) (@PhilosophyLean.Russell.Book.Oscillation.Both A B Q P f a b)
~~~

</details>

## S18

`Recheck.Limits.positionWithLeftLimit`　[Lean 声明与证明](../checks/Limits.lean#L237) · [原条 2624](../entries/09-Russell.md#2624)

时间、位置各成严格全序，时刻 a 两侧均无紧邻项，f 从左趋于 b，位置 c 是内点。只把 a 时的位置改定为 c，所得函数在 a 连续，当且仅当 c 等于 b 且 f 从右也趋于 b。

**范围**　每侧的条件都是，若有这一侧的项，则它和 a 之间还有一项。该侧为空时条件也成立。给定左极限就能限定当时可取的位置。另有相同的右极限，才足以使给定的位置恢复连续。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → ∀ {c : B}, PhilosophyLean.Russell.Book.Oscillation.Interior P c → PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b → (PhilosophyLean.Russell.Book.ContinuousAt Q P (Recheck.Limits.setAt f a c) a ↔ c = b ∧ PhilosophyLean.Russell.Book.Oscillation.Side (PhilosophyLean.Russell.Book.Kinds.rev Q) P f a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Oscillation.Approached A Q a → @PhilosophyLean.Russell.Book.Oscillation.Approached A (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) a → ∀ {c : B}, @PhilosophyLean.Russell.Book.Oscillation.Interior B P c → @PhilosophyLean.Russell.Book.Oscillation.Side A B Q P f a b → Iff (@PhilosophyLean.Russell.Book.ContinuousAt A B Q P (@Recheck.Limits.setAt A B f a c) a) (And (@Eq B c b) (@PhilosophyLean.Russell.Book.Oscillation.Side A B (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) P f a b))
~~~

</details>

## S19

`Recheck.Limits.scale`　[Lean 声明与证明](../checks/Limits.lean#L251) · [原条 2602](../entries/09-Russell.md#2602)

所取半直线由负侧到零成严格全序。

**范围**　以正比初段的真包含倒转次序。二分之 π 的缩放只用于给坐标作解释。

~~~text
PhilosophyLean.Russell.Book.Serial Recheck.Limits.earlier
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Russell.Book.Serial Recheck.Limits.Half Recheck.Limits.earlier
~~~

</details>

## S20

`Recheck.Limits.up`　[Lean 声明与证明](../checks/Limits.lean#L256) · [原条 2602](../entries/09-Russell.md#2602)

正奇数的倒数给出零以前的一条严格上升点列。

**范围**　原来坐标是负的二除以奇数与 π 的乘积，随号增加向右走。

~~~text
PhilosophyLean.Russell.Book.Infinite.Ascends Recheck.Limits.earlier Recheck.Limits.peak ∧ ∀ (n : Nat), Recheck.Limits.earlier (Recheck.Limits.peak n) Recheck.Limits.zero
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Infinite.Ascends Recheck.Limits.Half Recheck.Limits.earlier Recheck.Limits.peak) (∀ (n : Nat), Recheck.Limits.earlier (Recheck.Limits.peak n) Recheck.Limits.zero)
~~~

</details>

## S21

`Recheck.Limits.arrive`　[Lean 声明与证明](../checks/Limits.lean#L268) · [原条 2602](../entries/09-Russell.md#2602)

每个从负侧通向零的尾段最终会包含上述列的所有余项。

**范围**　选一个落在给定正下段里的比，用其分母作起始号码。任意实数下段均可如此，未把邻域只限于有理点。

~~~text
∀ (y : Recheck.Limits.Half), Recheck.Limits.earlier y Recheck.Limits.zero → ∃ (n : Nat), ∀ (m : Nat), n ≤ m → PhilosophyLean.Russell.Book.Oscillation.Tail Recheck.Limits.earlier Recheck.Limits.zero y (Recheck.Limits.peak m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (y : Recheck.Limits.Half), Recheck.Limits.earlier y Recheck.Limits.zero → @Exists Nat fun (n : Nat) => ∀ (m : Nat), @LE.le Nat instLENat n m → @PhilosophyLean.Russell.Book.Oscillation.Tail Recheck.Limits.Half Recheck.Limits.earlier Recheck.Limits.zero y (Recheck.Limits.peak m)
~~~

</details>

## S22

`Recheck.Limits.phases`　[Lean 声明与证明](../checks/Limits.lean#L285) · [原条 2602](../entries/09-Russell.md#2602)

若首个负侧峰点取下端值，每过一个半周期交换两端，且负侧值有此上下界，最终振荡就是闭区间而没有左极限。

**范围**　此处将正弦的值界、初相与半周期反号明列为外部条件。趋近和交替步骤已证明，未在库内定义三角函数。

~~~text
∀ {B : Type u_1} {P : B → B → Prop} {b : B} {g : Recheck.Limits.Half → B} {c : B}, PhilosophyLean.Russell.Book.Serial P → P b c → (∀ (t : Recheck.Limits.Half), Recheck.Limits.earlier t Recheck.Limits.zero → PhilosophyLean.Russell.Book.Oscillation.Weak P b (g t) ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P (g t) c) → g (Recheck.Limits.peak 0) = b → ∀ (swap : B → B), swap b = c → swap c = b → (∀ (n : Nat), g (Recheck.Limits.peak (n + 1)) = swap (g (Recheck.Limits.peak n))) → (∀ (z : B), PhilosophyLean.Russell.Book.Oscillation.Swing Recheck.Limits.earlier P g Recheck.Limits.zero z ↔ PhilosophyLean.Russell.Book.Oscillation.Weak P b z ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P z c) ∧ ¬∃ (z : B), PhilosophyLean.Russell.Book.Oscillation.Side Recheck.Limits.earlier P g Recheck.Limits.zero z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type u_1} {P : B → B → Prop} {b : B} {g : Recheck.Limits.Half → B} {c : B}, @PhilosophyLean.Russell.Book.Serial B P → P b c → (∀ (t : Recheck.Limits.Half), Recheck.Limits.earlier t Recheck.Limits.zero → And (@PhilosophyLean.Russell.Book.Oscillation.Weak B P b (g t)) (@PhilosophyLean.Russell.Book.Oscillation.Weak B P (g t) c)) → @Eq B (g (Recheck.Limits.peak 0)) b → ∀ (swap : B → B), @Eq B (swap b) c → @Eq B (swap c) b → (∀ (n : Nat), @Eq B (g (Recheck.Limits.peak (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) (swap (g (Recheck.Limits.peak n)))) → And (∀ (z : B), Iff (@PhilosophyLean.Russell.Book.Oscillation.Swing Recheck.Limits.Half B Recheck.Limits.earlier P g Recheck.Limits.zero z) (And (@PhilosophyLean.Russell.Book.Oscillation.Weak B P b z) (@PhilosophyLean.Russell.Book.Oscillation.Weak B P z c))) (Not (@Exists B fun (z : B) => @PhilosophyLean.Russell.Book.Oscillation.Side Recheck.Limits.Half B Recheck.Limits.earlier P g Recheck.Limits.zero z))
~~~

</details>

## S23

`Recheck.Limits.twoOnly`　[Lean 声明与证明](../checks/Limits.lean#L301) · [原条 2608](../entries/09-Russell.md#2608)

设值域带严格全序且 b 先于 c。可在所给半直线上取一个值仅限于 b 和 c 的函数，使它在零处的单侧最终振荡类恰为从 b 到 c 的整个闭区间，且它在这一侧没有极限。

**范围**　第三个阈值若在两者之间，虽也在最终振荡中，却根本不是函数值。第 111 页的定义不要求取遍区间。

~~~text
∀ {B : Type u_1} {P : B → B → Prop} {b c : B}, PhilosophyLean.Russell.Book.Serial P → P b c → ∃ (g : Recheck.Limits.Half → B), (∀ (x : Recheck.Limits.Half), g x = b ∨ g x = c) ∧ (∀ (z : B), PhilosophyLean.Russell.Book.Oscillation.Swing Recheck.Limits.earlier P g Recheck.Limits.zero z ↔ PhilosophyLean.Russell.Book.Oscillation.Weak P b z ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P z c) ∧ ¬∃ (z : B), PhilosophyLean.Russell.Book.Oscillation.Side Recheck.Limits.earlier P g Recheck.Limits.zero z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type u_1} {P : B → B → Prop} {b c : B}, @PhilosophyLean.Russell.Book.Serial B P → P b c → @Exists (Recheck.Limits.Half → B) fun (g : Recheck.Limits.Half → B) => And (∀ (x : Recheck.Limits.Half), Or (@Eq B (g x) b) (@Eq B (g x) c)) (And (∀ (z : B), Iff (@PhilosophyLean.Russell.Book.Oscillation.Swing Recheck.Limits.Half B Recheck.Limits.earlier P g Recheck.Limits.zero z) (And (@PhilosophyLean.Russell.Book.Oscillation.Weak B P b z) (@PhilosophyLean.Russell.Book.Oscillation.Weak B P z c))) (Not (@Exists B fun (z : B) => @PhilosophyLean.Russell.Book.Oscillation.Side Recheck.Limits.Half B Recheck.Limits.earlier P g Recheck.Limits.zero z)))
~~~

</details>

## S24

`Recheck.Limits.imageTest`　[Lean 声明与证明](../checks/Limits.lean#L335) · [原条 2625](../entries/09-Russell.md#2625)

对每项都有值且单值的图，闭输入区间上的像包含，等价于逐项控制同一区间的函数值。

**范围**　R 的值写在左边，变元写在右边。这里还没有加上卷二对连续点所要求的值无紧邻项。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {R : B → A → Prop}, PhilosophyLean.Russell.Book.OneMany R → (∀ (x : A), R (f x) x) → (Recheck.Limits.ImageAt Q P R a (f a) ↔ Recheck.Limits.Whole Q P f a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {R : B → A → Prop}, @PhilosophyLean.Russell.Book.OneMany B A R → (∀ (x : A), R (f x) x) → Iff (@Recheck.Limits.ImageAt A B Q P R a (f a)) (@Recheck.Limits.Whole A B Q P f a)
~~~

</details>

## S25

`Recheck.Limits.compareGraphs`　[Lean 声明与证明](../checks/Limits.lean#L348) · [原条 2625](../entries/09-Russell.md#2625)

设输入为严格全序，R 单值且对每个 x 都有 R(f(x),x)，a 的任一前项或后项与 a 之间都有项，f(a) 是值序内点。则在 a、f(a) 处，R 的开输入区间逐点有值检验与闭输入区间像包含检验等价。

**范围**　卷二与第 115 页的两种写法。若要加上值无紧邻项，两边都须加。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {R : B → A → Prop}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.OneMany R → (∀ (x : A), R (f x) x) → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (PhilosophyLean.Russell.Book.Oscillation.GraphAt Q P R a (f a) ↔ Recheck.Limits.ImageAt Q P R a (f a))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {R : B → A → Prop}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.OneMany B A R → (∀ (x : A), R (f x) x) → @PhilosophyLean.Russell.Book.Oscillation.Approached A Q a → @PhilosophyLean.Russell.Book.Oscillation.Approached A (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) a → @PhilosophyLean.Russell.Book.Oscillation.Interior B P (f a) → Iff (@PhilosophyLean.Russell.Book.Oscillation.GraphAt A B Q P R a (f a)) (@Recheck.Limits.ImageAt A B Q P R a (f a))
~~~

</details>

## S26

`Recheck.Limits.partialMap`　[Lean 声明与证明](../checks/Limits.lean#L354) · [原条 2625](../entries/09-Russell.md#2625)

若输入带稠密严格全序 Q，a 在 Q 中有前项和后项，b 在 P 中也有前项和后项，则存在一个在 a 取值 b 的单值关系。给定 b 的任意开区间，可找包住 a 且端点有值的闭区间，使其全部已有的像落在给定区间。但不能对 b 的每个开区间都找到包住 a 的开区间，使其中每一点都有值落在给定区间。

**范围**　自变量取稠密列，中间那一项就是考察处。差异只来自有无定义的量词，输出值也可取稠密列内点。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Infinite.Dense Q → PhilosophyLean.Russell.Book.Oscillation.Interior Q a → PhilosophyLean.Russell.Book.Oscillation.Interior P b → ∃ (R : B → A → Prop), PhilosophyLean.Russell.Book.OneMany R ∧ Recheck.Limits.ImageAt Q P R a b ∧ ¬PhilosophyLean.Russell.Book.Oscillation.GraphAt Q P R a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Infinite.Dense A Q → @PhilosophyLean.Russell.Book.Oscillation.Interior A Q a → @PhilosophyLean.Russell.Book.Oscillation.Interior B P b → @Exists (B → A → Prop) fun (R : B → A → Prop) => And (@PhilosophyLean.Russell.Book.OneMany B A R) (And (@Recheck.Limits.ImageAt A B Q P R a b) (Not (@PhilosophyLean.Russell.Book.Oscillation.GraphAt A B Q P R a b)))
~~~

</details>

## S27

`Recheck.Limits.oneBad`　[Lean 声明与证明](../checks/Limits.lean#L380) · [原条 2605](../entries/09-Russell.md#2605)

设输入、输出各成严格全序，a 两侧都有项且任一侧的项与 a 之间都有项，c 两侧也有项，b 先于 c，邻域系 N、M 分别构成相应的基。若 c 处的容差 s 容下 b、c，把常值 b 只在 a 改成 c 后，就有某一输出容差，使每个输入邻域都含超差点，又有一个输入邻域使全部值都合乎 s。

**范围**　把德译本第 51 页的否定范围拆开。额外要求邻域系有一档能同时容下两个值，如通常正半径。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop} {c : B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior Q a → PhilosophyLean.Russell.Book.Oscillation.Interior P c → P b c → PhilosophyLean.Russell.Book.Oscillation.Basis Q N → PhilosophyLean.Russell.Book.Oscillation.Basis P M → ∀ (s : J), M s c b → M s c c → let g := Recheck.Limits.setAt (fun (x : A) => b) a c; (∃ (σ : J), ∀ (ε : I), ∃ (x : A), N ε a x ∧ ¬M σ (g a) (g x)) ∧ ∃ (ε : I), ∀ (x : A), N ε a x → M s (g a) (g x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop} {c : B}, @PhilosophyLean.Russell.Book.Serial A Q → @PhilosophyLean.Russell.Book.Serial B P → @PhilosophyLean.Russell.Book.Oscillation.Approached A Q a → @PhilosophyLean.Russell.Book.Oscillation.Approached A (@PhilosophyLean.Russell.Book.Kinds.rev A A Q) a → @PhilosophyLean.Russell.Book.Oscillation.Interior A Q a → @PhilosophyLean.Russell.Book.Oscillation.Interior B P c → P b c → @PhilosophyLean.Russell.Book.Oscillation.Basis A I Q N → @PhilosophyLean.Russell.Book.Oscillation.Basis B J P M → ∀ (s : J), M s c b → M s c c → let g := @Recheck.Limits.setAt A B (fun (x : A) => b) a c; And (@Exists J fun (σ : J) => ∀ (ε : I), @Exists A fun (x : A) => And (N ε a x) (Not (M σ (g a) (g x)))) (@Exists I fun (ε : I) => ∀ (x : A), N ε a x → M s (g a) (g x))
~~~

</details>
