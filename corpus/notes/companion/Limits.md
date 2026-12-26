# 罗素的函数极限和连续性　·　Limits

[校记与原典位置](../Limits.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Limits.lean)

## S1

`Recheck.Limits.failure`　[Lean 声明与证明](../checks/Limits.lean#L18) · [原条 2605](../entries/09-Russell.md#2605)

不连续当且仅当有一种输出容差，使每个输入邻域中都能找出一个超出要求的点。

**范围**　只假定两套邻域各与它那一列的开区间互相细化。否定整个全称，得到一个容差见证。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop}, PhilosophyLean.Russell.Book.Oscillation.Basis Q N → PhilosophyLean.Russell.Book.Oscillation.Basis P M → (¬PhilosophyLean.Russell.Book.ContinuousAt Q P f a ↔ ∃ (σ : J), ∀ (ε : I), ∃ (t : A), N ε a t ∧ ¬M σ (f a) (f t))
~~~

## S2

`Recheck.Limits.wide`　[Lean 声明与证明](../checks/Limits.lean#L40) · [原条 2605](../entries/09-Russell.md#2605)

若有一档宽容差已经覆盖所有值，便不可能每一档容差都失败。

**范围**　只需存在一个输入邻域。原文的有界函数可选足够大的正容差。

~~~text
∀ {A : Type u_1} {B : Type u_2} {a : A} {f : A → B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop} [inst : Nonempty I] (s : J), (∀ (t : A), M s (f a) (f t)) → ¬∀ (σ : J) (ε : I), ∃ (t : A), N ε a t ∧ ¬M σ (f a) (f t)
~~~

## S3

`Recheck.Limits.closedInput`　[Lean 声明与证明](../checks/Limits.lean#L53) · [原条 2622](../entries/09-Russell.md#2622)

给定点的左右四项条件，能把输入区间的两端一同包括进来。

**范围**　两边各有两个起点，分别并到较近的那个起点。比较《数学原理》第 728、741 页。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Both Q P f a (f a) → Recheck.Limits.Whole Q P f a
~~~

## S4

`Recheck.Limits.four`　[Lean 声明与证明](../checks/Limits.lean#L65) · [原条 2623](../entries/09-Russell.md#2623)

设输入带严格全序 Q，函数值 f(a) 在 P 中有前项和后项。若每个包住 f(a) 的开区间都包含某个包住 a 的闭区间的全部像，则 f 在 a 处两侧都以 f(a) 为极限。

**范围**　无需在自变量列中另外找靠近端点的新项。带端点的原区间已经给出半开尾段的起点。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → Recheck.Limits.Whole Q P f a → PhilosophyLean.Russell.Book.Oscillation.Both Q P f a (f a)
~~~

## S5

`Recheck.Limits.choices`　[Lean 声明与证明](../checks/Limits.lean#L89) · [原条 2623](../entries/09-Russell.md#2623)

当两侧都可继续向 a 插点且输出为内点，两种输入范围可以互换。

**范围**　输入开区间按《导论》第 115 页，输入闭区间按卷二第 728 页。仍假定自变量排成严格全序。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (PhilosophyLean.Russell.Book.ContinuousAt Q P f a ↔ Recheck.Limits.Whole Q P f a)
~~~

## S6

`Recheck.Limits.closedFails`　[Lean 声明与证明](../checks/Limits.lean#L95) · [原条 2632](../entries/09-Russell.md#2632)

自然数上的恒等函数在一处通过开输入测试，却未通过含端点的输入测试。

**范围**　开区间可以只剩一，含端点还得看零。一作自变量时有紧邻项，作函数值时也有。

~~~text
PhilosophyLean.Russell.Book.ContinuousAt PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual id 1 ∧ ¬Recheck.Limits.Whole PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual id 1
~~~

## S7

`Recheck.Limits.tighten`　[Lean 声明与证明](../checks/Limits.lean#L107) · [原条 2636](../entries/09-Russell.md#2636)

若界点两边都没有紧邻项，输出侧的阈值从严或留等号等效。

**范围**　从卷二第 725 页式 C 的带等号条件走到其下一行。须越过的界点给定后，另选一个更近的。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial P → Recheck.Limits.Free P b → (Recheck.Limits.Loose Q P f a b ↔ PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b)
~~~

## S8

`Recheck.Limits.looseOnly`　[Lean 声明与证明](../checks/Limits.lean#L130) · [原条 2636](../entries/09-Russell.md#2636)

若值列有紧邻项，则即使恒取零也可通过对一的非严格单侧检验，却通不过严格检验。

**范围**　当给定阈值恰为零，恒达到和终于严格超过有区别。这里输入和输出都取自然数。

~~~text
Recheck.Limits.Loose PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (fun (x : Nat) => 0) 1 1 ∧ ¬PhilosophyLean.Russell.Book.Oscillation.Side PhilosophyLean.Russell.Book.usual PhilosophyLean.Russell.Book.usual (fun (x : Nat) => 0) 1 1
~~~

## S9

`Recheck.Limits.localEdge`　[Lean 声明与证明](../checks/Limits.lean#L144) · [原条 2617](../entries/09-Russell.md#2617)

一旦使用严格的单侧条件，极限就是最终下截段的上边界，无须在整条值列假定稠密。

**范围**　若 b 已在该段中，就用 b 作证。否则一段内值都严格低于 b，再从同一段找高于指定值的项。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b → PhilosophyLean.Russell.Book.Boundary P (PhilosophyLean.Russell.Book.Oscillation.Ultimate Q P f a) b
~~~

## S10

`Recheck.Limits.edges`　[Lean 声明与证明](../checks/Limits.lean#L161) · [原条 2617](../entries/09-Russell.md#2617)

在两列都是严格全序时，严格的单侧条件恰好给出两条最终截段的同一边界。

**范围**　补强正文 sameEdges。这里既没有假定所有极限都存在，也没有删掉卷二对连续点另列的限制。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → (PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b ↔ PhilosophyLean.Russell.Book.Oscillation.TwoEdges Q P f a b)
~~~

## S11

`Recheck.Limits.fourAt`　[Lean 声明与证明](../checks/Limits.lean#L168) · [原条 2636](../entries/09-Russell.md#2636)

输入含端点时，只要值为内点，两条严格全序就够比较四个界与该点的值。

**范围**　用闭输入区间和严格的输出阈值。此处专门把两种端点条件分离，未把值无紧邻项写入定义。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (Recheck.Limits.Whole Q P f a ↔ PhilosophyLean.Russell.Book.Oscillation.TwoEdges Q P f a (f a) ∧ PhilosophyLean.Russell.Book.Oscillation.TwoEdges (PhilosophyLean.Russell.Book.Kinds.rev Q) P f a (f a))
~~~

## S12

`Recheck.Limits.openFour`　[Lean 声明与证明](../checks/Limits.lean#L174) · [原条 2636](../entries/09-Russell.md#2636)

对于开输入区间，还原四个界时可去掉值列稠密，只要求自变量两边能逼近，值为内点。

**范围**　这是补强正文 fourEdges 的结果。不能从这里删去自变量的条件，见 closedFails。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (PhilosophyLean.Russell.Book.ContinuousAt Q P f a ↔ PhilosophyLean.Russell.Book.Oscillation.TwoEdges Q P f a (f a) ∧ PhilosophyLean.Russell.Book.Oscillation.TwoEdges (PhilosophyLean.Russell.Book.Kinds.rev Q) P f a (f a))
~~~

## S13

`Recheck.Limits.common`　[Lean 声明与证明](../checks/Limits.lean#L185) · [原条 2606](../entries/09-Russell.md#2606)

取所有从某处起容纳全部值的类，对相应下截段求交，恰好得到逐个尾段求出的最终下截段。

**范围**　反向直接用一个尾段的值域作容纳类，不要求知道什么叫极限或有任何界。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} (z : B), Recheck.Limits.ThroughClasses Q P f a z ↔ PhilosophyLean.Russell.Book.Oscillation.Ultimate Q P f a z
~~~

## S14

`Recheck.Limits.allClasses`　[Lean 声明与证明](../checks/Limits.lean#L196) · [原条 2614](../entries/09-Russell.md#2614)

设值域带完备的严格全序 P。函数 f 在 a 处沿 Q 这一侧有极限值 b，当且仅当该侧的最终振荡类至多有一项。

**范围**　从全称取界直接取得最终下截段的界，空和全的情形也算。与对有界非空子类才要求完备的 swingTest 分开。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Infinite.Complete P → ((∃ (b : B), PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b) ↔ PhilosophyLean.Russell.Book.Oscillation.AtMostOne (PhilosophyLean.Russell.Book.Oscillation.Swing Q P f a))
~~~

## S15

`Recheck.Limits.limited`　[Lean 声明与证明](../checks/Limits.lean#L205) · [原条 2614](../entries/09-Russell.md#2614)

狄尼给定整段值的上下界，在有界完备的值列中，最终振荡至多含一项也恰好等于有单侧极限。

**范围**　取 a 以前任一项作起点即可得到所需局部有界性。这里还用到 a 确有前项。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.BoundedComplete P → (∃ (y : A), Q y a) → (∃ (l : B), ∃ (r : B), ∀ (t : A), PhilosophyLean.Russell.Book.Oscillation.Weak P l (f t) ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P (f t) r) → ((∃ (b : B), PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b) ↔ PhilosophyLean.Russell.Book.Oscillation.AtMostOne (PhilosophyLean.Russell.Book.Oscillation.Swing Q P f a))
~~~

## S16

`Recheck.Limits.only`　[Lean 声明与证明](../checks/Limits.lean#L215) · [原条 2620](../entries/09-Russell.md#2620)

严格阈值读法下单侧极限若有就唯一。

**范围**　两列是严格全序即可。本条另由最终下截段的边界唯一性给出，去掉原证明的全局稠密条件。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → ∀ {c : B}, PhilosophyLean.Russell.Book.Oscillation.Side Q P f a b → PhilosophyLean.Russell.Book.Oscillation.Side Q P f a c → b = c
~~~

## S17

`Recheck.Limits.repair`　[Lean 声明与证明](../checks/Limits.lean#L223) · [原条 2620](../entries/09-Russell.md#2620)

狄尼第 38 页提出的单点修补，对值列的内点 b 成功当且仅当原来两侧都趋于 b。

**范围**　两侧须能向 a 逼近。左右极限都不用 a 处的值，区间连续要用该值。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P b → (PhilosophyLean.Russell.Book.ContinuousAt Q P (Recheck.Limits.setAt f a b) a ↔ PhilosophyLean.Russell.Book.Oscillation.Both Q P f a b)
~~~

## S18

`Recheck.Limits.onlyRepair`　[Lean 声明与证明](../checks/Limits.lean#L237) · [原条 2620](../entries/09-Russell.md#2620)

若只改 a 一处就能恢复连续，并且候选值为内点，则改法唯一。

**范围**　左侧极限唯一已够。若两侧所给的答案不同，前条连一次修补都不允许。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {f : A → B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → ∀ {c : B}, PhilosophyLean.Russell.Book.Oscillation.Interior P b → PhilosophyLean.Russell.Book.Oscillation.Interior P c → PhilosophyLean.Russell.Book.ContinuousAt Q P (Recheck.Limits.setAt f a b) a → PhilosophyLean.Russell.Book.ContinuousAt Q P (Recheck.Limits.setAt f a c) a → b = c
~~~

## S19

`Recheck.Limits.scale`　[Lean 声明与证明](../checks/Limits.lean#L251) · [原条 2602](../entries/09-Russell.md#2602)

所取半直线由负侧到零成严格全序。

**范围**　以正比初段的真包含倒转次序。二分之 π 的缩放只用于给坐标作解释。

~~~text
PhilosophyLean.Russell.Book.Serial Recheck.Limits.earlier
~~~

## S20

`Recheck.Limits.up`　[Lean 声明与证明](../checks/Limits.lean#L256) · [原条 2602](../entries/09-Russell.md#2602)

正奇数的倒数给出零以前的一条严格上升点列。

**范围**　原来坐标是负的二除以奇数与 π 的乘积，随号增加向右走。

~~~text
PhilosophyLean.Russell.Book.Infinite.Ascends Recheck.Limits.earlier Recheck.Limits.peak ∧ ∀ (n : Nat), Recheck.Limits.earlier (Recheck.Limits.peak n) Recheck.Limits.zero
~~~

## S21

`Recheck.Limits.arrive`　[Lean 声明与证明](../checks/Limits.lean#L268) · [原条 2602](../entries/09-Russell.md#2602)

每个从负侧通向零的尾段最终会包含上述列的所有余项。

**范围**　选一个落在给定正下段里的比，用其分母作起始号码。任意实数下段均可如此，未把邻域只限于有理点。

~~~text
∀ (y : Recheck.Limits.Half), Recheck.Limits.earlier y Recheck.Limits.zero → ∃ (n : Nat), ∀ (m : Nat), n ≤ m → PhilosophyLean.Russell.Book.Oscillation.Tail Recheck.Limits.earlier Recheck.Limits.zero y (Recheck.Limits.peak m)
~~~

## S22

`Recheck.Limits.phases`　[Lean 声明与证明](../checks/Limits.lean#L285) · [原条 2602](../entries/09-Russell.md#2602)

若首个负侧峰点取下端值，每过一个半周期交换两端，且负侧值有此上下界，最终振荡就是闭区间而没有左极限。

**范围**　此处将正弦的值界、初相与半周期反号明列为外部条件。趋近和交替步骤已证明，未在库内定义三角函数。

~~~text
∀ {B : Type u_1} {P : B → B → Prop} {b : B} {g : Recheck.Limits.Half → B} {c : B}, PhilosophyLean.Russell.Book.Serial P → P b c → (∀ (t : Recheck.Limits.Half), Recheck.Limits.earlier t Recheck.Limits.zero → PhilosophyLean.Russell.Book.Oscillation.Weak P b (g t) ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P (g t) c) → g (Recheck.Limits.peak 0) = b → ∀ (swap : B → B), swap b = c → swap c = b → (∀ (n : Nat), g (Recheck.Limits.peak (n + 1)) = swap (g (Recheck.Limits.peak n))) → (∀ (z : B), PhilosophyLean.Russell.Book.Oscillation.Swing Recheck.Limits.earlier P g Recheck.Limits.zero z ↔ PhilosophyLean.Russell.Book.Oscillation.Weak P b z ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P z c) ∧ ¬∃ (z : B), PhilosophyLean.Russell.Book.Oscillation.Side Recheck.Limits.earlier P g Recheck.Limits.zero z
~~~

## S23

`Recheck.Limits.twoOnly`　[Lean 声明与证明](../checks/Limits.lean#L301) · [原条 2608](../entries/09-Russell.md#2608)

在同一半直线上只跳两个值，也可有整段最终振荡。

**范围**　第三个阈值若在两者之间，虽也在最终振荡中，却根本不是函数值。第 111 页的定义不要求取遍区间。

~~~text
∀ {B : Type u_1} {P : B → B → Prop} {b c : B}, PhilosophyLean.Russell.Book.Serial P → P b c → ∃ (g : Recheck.Limits.Half → B), (∀ (x : Recheck.Limits.Half), g x = b ∨ g x = c) ∧ (∀ (z : B), PhilosophyLean.Russell.Book.Oscillation.Swing Recheck.Limits.earlier P g Recheck.Limits.zero z ↔ PhilosophyLean.Russell.Book.Oscillation.Weak P b z ∧ PhilosophyLean.Russell.Book.Oscillation.Weak P z c) ∧ ¬∃ (z : B), PhilosophyLean.Russell.Book.Oscillation.Side Recheck.Limits.earlier P g Recheck.Limits.zero z
~~~

## S24

`Recheck.Limits.imageTest`　[Lean 声明与证明](../checks/Limits.lean#L335) · [原条 2625](../entries/09-Russell.md#2625)

对每项都有值且单值的图，闭输入区间上的像包含，等价于逐项控制同一区间的函数值。

**范围**　R 的值写在左边，变元写在右边。这里还没有加上卷二对连续点所要求的值无紧邻项。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {R : B → A → Prop}, PhilosophyLean.Russell.Book.OneMany R → (∀ (x : A), R (f x) x) → (Recheck.Limits.ImageAt Q P R a (f a) ↔ Recheck.Limits.Whole Q P f a)
~~~

## S25

`Recheck.Limits.compareGraphs`　[Lean 声明与证明](../checks/Limits.lean#L348) · [原条 2625](../entries/09-Russell.md#2625)

在没有空缺的全函数上，若输入两边均可逼近、输出为内点，闭输入像包含与开区间逐点有值相合。

**范围**　卷二与第 115 页的两种写法。若要加上值无紧邻项，两边都须加。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {f : A → B} {R : B → A → Prop}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.OneMany R → (∀ (x : A), R (f x) x) → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior P (f a) → (PhilosophyLean.Russell.Book.Oscillation.GraphAt Q P R a (f a) ↔ Recheck.Limits.ImageAt Q P R a (f a))
~~~

## S26

`Recheck.Limits.partialMap`　[Lean 声明与证明](../checks/Limits.lean#L354) · [原条 2625](../entries/09-Russell.md#2625)

若输入带稠密严格全序 Q，a 在 Q 中有前项和后项，b 在 P 中也有前项和后项，则存在一个在 a 取值 b 的单值关系。给定 b 的任意开区间，可找包住 a 且端点有值的闭区间，使其全部已有的像落在给定区间。但不能对 b 的每个开区间都找到包住 a 的开区间，使其中每一点都有值落在给定区间。

**范围**　自变量取稠密列，中间那一项就是考察处。差异只来自有无定义的量词，输出值也可取稠密列内点。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Infinite.Dense Q → PhilosophyLean.Russell.Book.Oscillation.Interior Q a → PhilosophyLean.Russell.Book.Oscillation.Interior P b → ∃ (R : B → A → Prop), PhilosophyLean.Russell.Book.OneMany R ∧ Recheck.Limits.ImageAt Q P R a b ∧ ¬PhilosophyLean.Russell.Book.Oscillation.GraphAt Q P R a b
~~~

## S27

`Recheck.Limits.oneBad`　[Lean 声明与证明](../checks/Limits.lean#L380) · [原条 2605](../entries/09-Russell.md#2605)

只把常值函数在一点改成较大值，会有一档容差使所有输入邻域都不合格，但另有一档容差处处合格。

**范围**　把德译本第 51 页的否定范围拆开。额外要求邻域系有一档能同时容下两个值，如通常正半径。

~~~text
∀ {A : Type u_1} {B : Type u_2} {Q : A → A → Prop} {P : B → B → Prop} {a : A} {b : B} {I : Type u_3} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop} {c : B}, PhilosophyLean.Russell.Book.Serial Q → PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Oscillation.Approached Q a → PhilosophyLean.Russell.Book.Oscillation.Approached (PhilosophyLean.Russell.Book.Kinds.rev Q) a → PhilosophyLean.Russell.Book.Oscillation.Interior Q a → PhilosophyLean.Russell.Book.Oscillation.Interior P c → P b c → PhilosophyLean.Russell.Book.Oscillation.Basis Q N → PhilosophyLean.Russell.Book.Oscillation.Basis P M → ∀ (s : J), M s c b → M s c c → let g := Recheck.Limits.setAt (fun (x : A) => b) a c; (∃ (σ : J), ∀ (ε : I), ∃ (x : A), N ε a x ∧ ¬M σ (g a) (g x)) ∧ ∃ (ε : I), ∀ (x : A), N ε a x → M s (g a) (g x)
~~~
