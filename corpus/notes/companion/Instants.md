# 说到“三”时一道闪电　·　Instants

[校记与原典位置](../Instants.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Instants.lean)

## S1

`Recheck.Instants.eliminate`　[Lean 声明与证明](../checks/Instants.lean#L18) · [原条 2595](../entries/09-Russell.md#2595)

若重叠对称，完全在先排除重叠，不重叠的两项必有一个完全在先，重叠恰好等于两边均无箭头。

**范围**　第四讲注 17 第一组条件加正文中的对称性。这里只消去重叠这个原语。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A} (U : A → A → Prop), (∀ (x y : A), U x y → U y x) → (∀ (x y : A), P x y → ¬U x y) → (∀ (x y : A), ¬U x y → P x y ∨ P y x) → (U x y ↔ Recheck.Instants.O P x y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A} (U : A → A → Prop), (∀ (x y : A), U x y → U y x) → (∀ (x y : A), P x y → Not (U x y)) → (∀ (x y : A), Not (U x y) → Or (P x y) (P y x)) → Iff (U x y) (@Recheck.Instants.O A P x y)
~~~

</details>

## S2

`Recheck.Instants.crossing`　[Lean 声明与证明](../checks/Instants.lean#L27) · [原条 2595](../entries/09-Russell.md#2595)

在无自环、传递的条件下，维纳式传递等价于任两条箭头中至少有一条交叉箭头。

**范围**　有向线段的终点与另一段起点若可比，用普通传递性或直接取已有箭头。此处允许全部事件进入论域。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, Recheck.Instants.OrderFacts P → (Recheck.Instants.W P ↔ ∀ (a b c d : A), P a b → P c d → P a d ∨ P c b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @Recheck.Instants.OrderFacts A P → Iff (@Recheck.Instants.W A P) (∀ (a b c d : A), P a b → P c d → Or (P a d) (P c b))
~~~

</details>

## S3

`Recheck.Instants.inhabitedClass`　[Lean 声明与证明](../checks/Instants.lean#L46) · [原条 2595](../entries/09-Russell.md#2595)

事件域有项时，满足罗素等式的类至少有一项。

**范围**　空事件域单独会产生空的不动类。本节所有有限反例都有事件。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} (I : Recheck.Instants.Instant P), A → ∃ (y : A), I.val y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} (I : @Recheck.Instants.Instant A P), A → @Exists A fun (y : A) => @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I y
~~~

</details>

## S4

`Recheck.Instants.pair`　[Lean 声明与证明](../checks/Instants.lean#L52) · [原条 2595](../entries/09-Russell.md#2595)

一个瞬间的任意两个成员都重叠。

**范围**　同属一个固定瞬间与同属某瞬间有不同的量词位置。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A} {I : Recheck.Instants.Instant P}, I.val x → I.val y → Recheck.Instants.O P x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A} {I : @Recheck.Instants.Instant A P}, @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I x → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I y → @Recheck.Instants.O A P x y
~~~

</details>

## S5

`Recheck.Instants.noSelf`　[Lean 声明与证明](../checks/Instants.lean#L56) · [原条 2595](../entries/09-Russell.md#2595)

一个瞬间不先于自身。

**范围**　只需同一类中的事件两两重叠。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} (I : Recheck.Instants.Instant P), ¬Recheck.Instants.Before I I
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} (I : @Recheck.Instants.Instant A P), Not (@Recheck.Instants.Before A P I I)
~~~

</details>

## S6

`Recheck.Instants.includeWhen`　[Lean 声明与证明](../checks/Instants.lean#L61) · [原条 2595](../entries/09-Russell.md#2595)

两瞬间互不在先时，前一个的成员全在后一个中。

**范围**　用后者的极大性。两个方向的箭头都要排除。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x : A} {I J : Recheck.Instants.Instant P}, ¬Recheck.Instants.Before I J → ¬Recheck.Instants.Before J I → I.val x → J.val x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x : A} {I J : @Recheck.Instants.Instant A P}, Not (@Recheck.Instants.Before A P I J) → Not (@Recheck.Instants.Before A P J I) → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I x → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) J x
~~~

</details>

## S7

`Recheck.Instants.connects`　[Lean 声明与证明](../checks/Instants.lean#L65) · [原条 2595](../entries/09-Russell.md#2595)

不同的瞬间总有一个在另一个之前。

**范围**　这是含容的“或”，还未排除两个方向同时有箭头。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} (I J : Recheck.Instants.Instant P), I ≠ J → Recheck.Instants.Before I J ∨ Recheck.Instants.Before J I
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} (I J : @Recheck.Instants.Instant A P), @Ne (@Recheck.Instants.Instant A P) I J → Or (@Recheck.Instants.Before A P I J) (@Recheck.Instants.Before A P J I)
~~~

</details>

## S8

`Recheck.Instants.series`　[Lean 声明与证明](../checks/Instants.lean#L73) · [原条 2595](../entries/09-Russell.md#2595)

加入维纳式传递后，瞬间的在先关系是严格全序。

**范围**　两条比较使用的中间事件可以不同。同处中间瞬间保证它们重叠，恰好够用。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, Recheck.Instants.W P → PhilosophyLean.Russell.Book.Serial Recheck.Instants.Before
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @Recheck.Instants.W A P → @PhilosophyLean.Russell.Book.Serial (@Recheck.Instants.Instant A P) (@Recheck.Instants.Before A P)
~~~

</details>

## S9

`Recheck.Instants.necessary`　[Lean 声明与证明](../checks/Instants.lean#L82) · [原条 2595](../entries/09-Russell.md#2595)

设事件的先后关系传递且无自环，每对重叠事件同处某个瞬间。若瞬间的先后构成严格全序，则事件的先后关系须满足维纳式传递。

**范围**　两条交叉箭头都缺失时，两对交叉端点各能放进一个瞬间。两瞬间会互相在先。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, Recheck.Instants.OrderFacts P → Recheck.Instants.Covered P → PhilosophyLean.Russell.Book.Serial Recheck.Instants.Before → Recheck.Instants.W P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @Recheck.Instants.OrderFacts A P → @Recheck.Instants.Covered A P → @PhilosophyLean.Russell.Book.Serial (@Recheck.Instants.Instant A P) (@Recheck.Instants.Before A P) → @Recheck.Instants.W A P
~~~

</details>

## S10

`Recheck.Instants.itself`　[Lean 声明与证明](../checks/Instants.lean#L101) · [原条 2595](../entries/09-Russell.md#2595)

若没有事件先于自身，每件事都算它自己的一个最初同时者。

**范围**　“最初”相对于与它重叠的事件来取。它不必是全域的极小元。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), ¬P x x) → ∀ (d : A), Recheck.Instants.Initial P d d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), Not (P x x)) → ∀ (d : A), @Recheck.Instants.Initial A P d d
~~~

</details>

## S11

`Recheck.Instants.fixed`　[Lean 声明与证明](../checks/Instants.lean#L105) · [原条 2595](../entries/09-Russell.md#2595)

无自环并满足第四讲的条件 e 时，一个事件的最初同时者恰好构成一个瞬间。

**范围**　不要求传递性。维纳第 448 页也把这一点从整组假设中分了出来。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), ¬P x x) → Recheck.Instants.L P → ∀ (d : A), Recheck.Instants.Fixed P (Recheck.Instants.Initial P d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.L A P → ∀ (d : A), @Recheck.Instants.Fixed A P (@Recheck.Instants.Initial A P d)
~~~

</details>

## S12

`Recheck.Instants.first`　[Lean 声明与证明](../checks/Instants.lean#L120) · [原条 2595](../entries/09-Russell.md#2595)

设先后关系无自环且满足条件 L。若瞬间 I 含 d，I 就不先于由 d 的最初同时者组成的瞬间。

**范围**　若另有成列定理，这就给出了含 d 的首个瞬间。只看“不在它之前”仍然容许其他位置上的环路。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {d : A} {I : Recheck.Instants.Instant P} (i : ∀ (x : A), ¬P x x) (l : Recheck.Instants.L P), I.val d → ¬Recheck.Instants.Before I (Recheck.Instants.start i ⋯ d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {d : A} {I : @Recheck.Instants.Instant A P} (i : ∀ (x : A), Not (P x x)) (l : @Recheck.Instants.L A P), @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I d → Not (@Recheck.Instants.Before A P I (@Recheck.Instants.start A P i ⋯ d))
~~~

</details>

⋯ 为 Lean 略写的证明项，展开见源文件。

## S13

`Recheck.Instants.oneInitial`　[Lean 声明与证明](../checks/Instants.lean#L125) · [原条 2595](../entries/09-Russell.md#2595)

维纳式传递保证两件重叠的事件中，至少有一个是另一个的最初同时者。

**范围**　若两边都失败，将有两项分别先于它们又与对方重叠，违反交叉性质。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A}, Recheck.Instants.W P → Recheck.Instants.O P x y → Recheck.Instants.Initial P x y ∨ Recheck.Instants.Initial P y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A}, @Recheck.Instants.W A P → @Recheck.Instants.O A P x y → Or (@Recheck.Instants.Initial A P x y) (@Recheck.Instants.Initial A P y x)
~~~

</details>

## S14

`Recheck.Instants.covers`　[Lean 声明与证明](../checks/Instants.lean#L134) · [原条 2595](../entries/09-Russell.md#2595)

设无事件先于自身，且满足维纳式传递。再设 x 与 d 重叠且 x 先于 y 时，总有 d 的一个最初同时者先于 y。则每对重叠事件都同处某个瞬间。

**范围**　可以直接取其中之一的开始，无需在任意相容族上选择极大扩张。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), ¬P x x) → Recheck.Instants.W P → Recheck.Instants.L P → Recheck.Instants.Covered P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.W A P → @Recheck.Instants.L A P → @Recheck.Instants.Covered A P
~~~

</details>

## S15

`Recheck.Instants.recovers`　[Lean 声明与证明](../checks/Instants.lean#L141) · [原条 2595](../entries/09-Russell.md#2595)

在上述条件下，事件完全在先恰好意味着第一个的每个瞬间都在第二个的每个瞬间之前。

**范围**　反向分重叠和逆序两种可能。前者给同一瞬间，后者产生来回两条箭头。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A}, (∀ (x : A), ¬P x x) → Recheck.Instants.W P → Recheck.Instants.L P → (P x y ↔ ∀ (I J : Recheck.Instants.Instant P), I.val x → J.val y → Recheck.Instants.Before I J)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.W A P → @Recheck.Instants.L A P → Iff (P x y) (∀ (I J : @Recheck.Instants.Instant A P), @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I x → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) J y → @Recheck.Instants.Before A P I J)
~~~

</details>

## S16

`Recheck.Instants.interval`　[Lean 声明与证明](../checks/Instants.lean#L153) · [原条 2595](../entries/09-Russell.md#2595)

同一事件占据的瞬间在列中没有断口。

**范围**　若中间瞬间有成员与该事件分离，一条反向箭头就会破坏成列性。这里直接从瞬间的严格全序出发。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x : A} {I J K : Recheck.Instants.Instant P}, PhilosophyLean.Russell.Book.Serial Recheck.Instants.Before → I.val x → K.val x → Recheck.Instants.Before I J → Recheck.Instants.Before J K → J.val x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x : A} {I J K : @Recheck.Instants.Instant A P}, @PhilosophyLean.Russell.Book.Serial (@Recheck.Instants.Instant A P) (@Recheck.Instants.Before A P) → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) I x → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) K x → @Recheck.Instants.Before A P I J → @Recheck.Instants.Before A P J K → @Subtype.val (A → Prop) (fun (I : A → Prop) => @Recheck.Instants.Fixed A P I) J x
~~~

</details>

## S17

`Recheck.Instants.fills`　[Lean 声明与证明](../checks/Instants.lean#L162) · [原条 2595](../entries/09-Russell.md#2595)

设无事件先于自身。若 x 与 d 重叠且 x 先于 y，总有 d 的一个最初同时者先于 y。又设每当 x 先于 y，便有相互重叠的 u、v 使 x 先于 u 且 v 先于 y。在这些条件下，前后两瞬间之间总还有一个瞬间。

**范围**　用 e 把第二件过渡事件换成第一件的最初同时者。这个存在式不单独保证成列，成列要另证。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {I J : Recheck.Instants.Instant P}, (∀ (x : A), ¬P x x) → Recheck.Instants.L P → Recheck.Instants.Filling P → Recheck.Instants.Before I J → ∃ (K : Recheck.Instants.Instant P), Recheck.Instants.Before I K ∧ Recheck.Instants.Before K J
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {I J : @Recheck.Instants.Instant A P}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.L A P → @Recheck.Instants.Filling A P → @Recheck.Instants.Before A P I J → @Exists (@Recheck.Instants.Instant A P) fun (K : @Recheck.Instants.Instant A P) => And (@Recheck.Instants.Before A P I K) (@Recheck.Instants.Before A P K J)
~~~

</details>

## S18

`Recheck.Instants.earlyInitial`　[Lean 声明与证明](../checks/Instants.lean#L177) · [原条 2595](../entries/09-Russell.md#2595)

若无事件先于自身，且 x 是 d 的早期部分，则 x 是 d 的一个最初同时者。

**范围**　“一切与它重叠的也和原事件重叠”作用在它自己上。第二分句给出极小性。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x d : A}, (∀ (x : A), ¬P x x) → Recheck.Instants.Early P x d → Recheck.Instants.Initial P d x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x d : A}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.Early A P x d → @Recheck.Instants.Initial A P d x
~~~

</details>

## S19

`Recheck.Instants.precursors`　[Lean 声明与证明](../checks/Instants.lean#L181) · [原条 2595](../entries/09-Russell.md#2595)

若事件的先后关系传递且无自环，且 x 是 d 的早期部分，则任一事件 z 先于 d 当且仅当 z 先于 x。

**范围**　还使用完全在先的传递性。由此看到“早期”限制了哪一个端点。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x z d : A}, Recheck.Instants.OrderFacts P → Recheck.Instants.Early P x d → (P z d ↔ P z x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x z d : A}, @Recheck.Instants.OrderFacts A P → @Recheck.Instants.Early A P x d → Iff (P z d) (P z x)
~~~

</details>

## S20

`Recheck.Instants.impliesL`　[Lean 声明与证明](../checks/Instants.lean#L190) · [原条 2595](../entries/09-Russell.md#2595)

设无事件先于自身。若每当 x 与 d 重叠而 x 先于 y 时，都有 d 的一个早期部分先于 y，那么在同样条件下也总有 d 的一个最初同时者先于 y。

**范围**　同一见证够用。从最初同时者回推早期部分另有障碍。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), ¬P x x) → Recheck.Instants.M P → Recheck.Instants.L P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.M A P → @Recheck.Instants.L A P
~~~

</details>

## S21

`Recheck.Instants.impliesW`　[Lean 声明与证明](../checks/Instants.lean#L196) · [原条 2595](../entries/09-Russell.md#2595)

在无自环、传递和早期部分假定下，维纳式传递也成立。

**范围**　若头尾相交，取尾项的早期部分先于第二项。它继承尾项的前件，迫使第三项先于第二项。用到了罗素在声称成列之后才加的条件。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, Recheck.Instants.OrderFacts P → Recheck.Instants.M P → Recheck.Instants.W P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @Recheck.Instants.OrderFacts A P → @Recheck.Instants.M A P → @Recheck.Instants.W A P
~~~

</details>

## S22

`Recheck.Instants.coincidences`　[Lean 声明与证明](../checks/Instants.lean#L205) · [原条 2595](../entries/09-Russell.md#2595)

若无事件先于自身，且每当 x 与 d 重叠而 x 先于 y 时都有 d 的某个早期部分先于 y，则每个事件的开始恰是它的最初同时者全体。

**范围**　定义“开始”量化到一切早期部分。原事件本身也算自己的早期部分。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {d : A}, (∀ (x : A), ¬P x x) → Recheck.Instants.M P → Recheck.Instants.Beginning P d = Recheck.Instants.Initial P d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {d : A}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.M A P → @Eq (A → Prop) (@Recheck.Instants.Beginning A P d) (@Recheck.Instants.Initial A P d)
~~~

</details>

## S23

`Recheck.Instants.result`　[Lean 声明与证明](../checks/Instants.lean#L219) · [原条 2595](../entries/09-Russell.md#2595)

设事件的先后关系传递且无自环，又若 x 与 d 重叠且 x 先于 y，就有 d 的早期部分先于 y。则瞬间构成严格全序，每对重叠事件同处某一瞬间，每个事件的开始都是瞬间且包含该事件。

**范围**　最后的经验判断、记忆和“现在”的界限仍依原文处理。这个合取没有宣称瞬间稠密。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, Recheck.Instants.OrderFacts P → Recheck.Instants.M P → PhilosophyLean.Russell.Book.Serial Recheck.Instants.Before ∧ Recheck.Instants.Covered P ∧ ∀ (d : A), Recheck.Instants.Fixed P (Recheck.Instants.Beginning P d) ∧ Recheck.Instants.Beginning P d d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @Recheck.Instants.OrderFacts A P → @Recheck.Instants.M A P → And (@PhilosophyLean.Russell.Book.Serial (@Recheck.Instants.Instant A P) (@Recheck.Instants.Before A P)) (And (@Recheck.Instants.Covered A P) (∀ (d : A), And (@Recheck.Instants.Fixed A P (@Recheck.Instants.Beginning A P d)) (@Recheck.Instants.Beginning A P d d)))
~~~

</details>

## S24

`Recheck.Instants.basic`　[Lean 声明与证明](../checks/Instants.lean#L233) · [原条 2595](../entries/09-Russell.md#2595)

将同一个严格全序复制两份，列内沿用原序，列间一概重叠，则合起来的先后关系仍传递且无自环。

**范围**　以第一个坐标标明属于哪一列。在此关系中，重叠自动对称，每个事件与自己重叠。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → Recheck.Instants.OrderFacts (Recheck.Instants.Copies P)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A P → @Recheck.Instants.OrderFacts (Prod Bool A) (@Recheck.Instants.Copies A P)
~~~

</details>

## S25

`Recheck.Instants.transversal`　[Lean 声明与证明](../checks/Instants.lean#L239) · [原条 2595](../entries/09-Russell.md#2595)

把同一严格全序复制两份，列间一概重叠。从两列各任选一项，所得的事件组就构成一个瞬间。

**范围**　若添加别的事件，必和自己同列的已选项分离。证明固定点等式的两个方向。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → ∀ (a : Bool → A), Recheck.Instants.Fixed (Recheck.Instants.Copies P) (Recheck.Instants.Across a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A P → ∀ (a : Bool → A), @Recheck.Instants.Fixed (Prod Bool A) (@Recheck.Instants.Copies A P) (@Recheck.Instants.Across A a)
~~~

</details>

## S26

`Recheck.Instants.both`　[Lean 声明与证明](../checks/Instants.lean#L254) · [原条 2595](../entries/09-Russell.md#2595)

把同一严格全序复制成两列，只保留各列内部的先后关系。如此得到的事件中，任一对重叠者都能同处某一瞬间。

**范围**　同列时这两个事件相等。异列时各取给定的一个。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → Recheck.Instants.Covered (Recheck.Instants.Copies P)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A P → @Recheck.Instants.Covered (Prod Bool A) (@Recheck.Instants.Copies A P)
~~~

</details>

## S27

`Recheck.Instants.starts`　[Lean 声明与证明](../checks/Instants.lean#L266) · [原条 2595](../entries/09-Russell.md#2595)

把有首项 d 的同一严格全序复制两份，列间一概重叠。则每当 x 与某事件 e 重叠且 x 先于 y，就有 e 的一个最初同时者先于 y。

**范围**　同列且重叠时取给定事件自己，异列时取较早事件所在列的首项。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {d : A}, PhilosophyLean.Russell.Book.Serial P → (∀ (z : A), ¬P z d) → Recheck.Instants.L (Recheck.Instants.Copies P)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {d : A}, @PhilosophyLean.Russell.Book.Serial A P → (∀ (z : A), Not (P z d)) → @Recheck.Instants.L (Prod Bool A) (@Recheck.Instants.Copies A P)
~~~

</details>

## S28

`Recheck.Instants.cycle`　[Lean 声明与证明](../checks/Instants.lean#L279) · [原条 2595](../entries/09-Russell.md#2595)

只要原列有一对先后项，两份副本就有两个瞬间互相在先。

**范围**　第一个瞬间选第一列早项及第二列晚项，第二个把早晚交换。两箭头分别来自各自的列。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A}, PhilosophyLean.Russell.Book.Serial P → P x y → ∃ (I : Recheck.Instants.Instant (Recheck.Instants.Copies P)), ∃ (J : Recheck.Instants.Instant (Recheck.Instants.Copies P)), Recheck.Instants.Before I J ∧ Recheck.Instants.Before J I
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y : A}, @PhilosophyLean.Russell.Book.Serial A P → P x y → @Exists (@Recheck.Instants.Instant (Prod Bool A) (@Recheck.Instants.Copies A P)) fun (I : @Recheck.Instants.Instant (Prod Bool A) (@Recheck.Instants.Copies A P)) => @Exists (@Recheck.Instants.Instant (Prod Bool A) (@Recheck.Instants.Copies A P)) fun (J : @Recheck.Instants.Instant (Prod Bool A) (@Recheck.Instants.Copies A P)) => And (@Recheck.Instants.Before (Prod Bool A) (@Recheck.Instants.Copies A P) I J) (@Recheck.Instants.Before (Prod Bool A) (@Recheck.Instants.Copies A P) J I)
~~~

</details>

## S29

`Recheck.Instants.four`　[Lean 声明与证明](../checks/Instants.lean#L287) · [原条 2595](../entries/09-Russell.md#2595)

复制两份假在前真在后的两项序，列间一概重叠。先后关系传递且无自环，若 x 与 d 重叠而 x 先于 y，总可取 d 的最初同时者先于 y。每对重叠事件共处某个瞬间，瞬间的先后却不构成严格全序。

**范围**　缺少维纳式传递。这里检验的是原来的公设清单，不假定事件已经是同一根数轴上的区间。

~~~text
let P := Recheck.Instants.Copies fun (a b : Bool) => a = false ∧ b = true; Recheck.Instants.OrderFacts P ∧ Recheck.Instants.L P ∧ Recheck.Instants.Covered P ∧ ¬PhilosophyLean.Russell.Book.Serial Recheck.Instants.Before
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let P := @Recheck.Instants.Copies Bool fun (a b : Bool) => And (@Eq Bool a false) (@Eq Bool b true); And (@Recheck.Instants.OrderFacts (Prod Bool Bool) P) (And (@Recheck.Instants.L (Prod Bool Bool) P) (And (@Recheck.Instants.Covered (Prod Bool Bool) P) (Not (@PhilosophyLean.Russell.Book.Serial (@Recheck.Instants.Instant (Prod Bool Bool) P) (@Recheck.Instants.Before (Prod Bool Bool) P)))))
~~~

</details>

## S30

`Recheck.Instants.copiesDense`　[Lean 声明与证明](../checks/Instants.lean#L299) · [原条 2595](../entries/09-Russell.md#2595)

把同一稠密严格全序复制两份，列间一概重叠。在所得关系中，每当 x 先于 y，都有相互重叠的 u、v，使 x 先于 u 且 v 先于 y。

**范围**　在同一列用一个中项同时担任两个角色，事件与自己重叠。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.Infinite.Dense P → Recheck.Instants.Filling (Recheck.Instants.Copies P)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A P → @PhilosophyLean.Russell.Book.Infinite.Dense A P → @Recheck.Instants.Filling (Prod Bool A) (@Recheck.Instants.Copies A P)
~~~

</details>

## S31

`Recheck.Instants.allThree`　[Lean 声明与证明](../checks/Instants.lean#L306) · [原条 2595](../entries/09-Russell.md#2595)

取两份依 before 排列的序，列间一概重叠。先后关系传递且无自环，若 x 与 d 重叠而 x 先于 y，便有 d 的一个最初同时者先于 y。每当 x 先于 y 都有重叠的 u、v 使 x 先于 u、v 先于 y。每对重叠事件共处某一瞬间，瞬间的先后却不构成严格全序。

**范围**　取两份包括端点的实数段列。每份内部稠密。两份之间保持重叠，最小反例里的环依然存在。

~~~text
let P := Recheck.Instants.Copies PhilosophyLean.Russell.Book.Infinite.before; Recheck.Instants.OrderFacts P ∧ Recheck.Instants.L P ∧ Recheck.Instants.Filling P ∧ Recheck.Instants.Covered P ∧ ¬PhilosophyLean.Russell.Book.Serial Recheck.Instants.Before
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let P := @Recheck.Instants.Copies (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) PhilosophyLean.Russell.Book.Infinite.before; And (@Recheck.Instants.OrderFacts (Prod Bool (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt)) P) (And (@Recheck.Instants.L (Prod Bool (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt)) P) (And (@Recheck.Instants.Filling (Prod Bool (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt)) P) (And (@Recheck.Instants.Covered (Prod Bool (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt)) P) (Not (@PhilosophyLean.Russell.Book.Serial (@Recheck.Instants.Instant (Prod Bool (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt)) P) (@Recheck.Instants.Before (Prod Bool (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt)) P))))))
~~~

</details>

## S32

`Recheck.Instants.unequal`　[Lean 声明与证明](../checks/Instants.lean#L322) · [原条 2595](../entries/09-Russell.md#2595)

在首尾相接的四个闭区间上，以前一区间的右端点严格小于后一区间的左端点为在先。这一关系无自环且传递，满足维纳式传递和条件 L，却不满足早期部分假定 M。

**范围**　四个首尾相接的闭区间。第 1 项与第 2 项重叠且先于第 3 项，能作最初同时者，但第 0 项与它重叠而不与第 2 项重叠。

~~~text
Recheck.Instants.OrderFacts Recheck.Instants.Chain ∧ Recheck.Instants.W Recheck.Instants.Chain ∧ Recheck.Instants.L Recheck.Instants.Chain ∧ ¬Recheck.Instants.M Recheck.Instants.Chain
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Instants.OrderFacts (Fin 4) Recheck.Instants.Chain) (And (@Recheck.Instants.W (Fin 4) Recheck.Instants.Chain) (And (@Recheck.Instants.L (Fin 4) Recheck.Instants.Chain) (Not (@Recheck.Instants.M (Fin 4) Recheck.Instants.Chain))))
~~~

</details>

## S33

`Recheck.Instants.notBeginning`　[Lean 声明与证明](../checks/Instants.lean#L351) · [原条 2595](../entries/09-Russell.md#2595)

上例中，第 2 项的最初同时者组成瞬间，“与一切早期部分重叠者”却不构成瞬间。

**范围**　第 2 项的早期部分只有它自己。第 1 项和第 3 项都与它重叠，却彼此分离。

~~~text
Recheck.Instants.Fixed Recheck.Instants.Chain (Recheck.Instants.Initial Recheck.Instants.Chain 2) ∧ ¬Recheck.Instants.Fixed Recheck.Instants.Chain (Recheck.Instants.Beginning Recheck.Instants.Chain 2)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Instants.Fixed (Fin 4) Recheck.Instants.Chain (@Recheck.Instants.Initial (Fin 4) Recheck.Instants.Chain 2)) (Not (@Recheck.Instants.Fixed (Fin 4) Recheck.Instants.Chain (@Recheck.Instants.Beginning (Fin 4) Recheck.Instants.Chain 2)))
~~~

</details>

## S34

`Recheck.Instants.window`　[Lean 声明与证明](../checks/Instants.lean#L364) · [原条 2595](../entries/09-Russell.md#2595)

在五声模型里，连续三声组成的每一组都是极大的合听组。

**范围**　第 218 页。“能一起经验”取为相差至多两个位置。这里不把合听解释成物理同时。

~~~text
∀ (j : Fin 3), Recheck.Instants.Fixed Recheck.Instants.Gap (Recheck.Instants.Window j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (j : Fin 3), @Recheck.Instants.Fixed (Fin 5) Recheck.Instants.Gap (Recheck.Instants.Window j)
~~~

</details>

## S35

`Recheck.Instants.maximal`　[Lean 声明与证明](../checks/Instants.lean#L379) · [原条 2595](../entries/09-Russell.md#2595)

一个不动类包含在两两相容的一组中时，它已经是这一整组。

**范围**　由定义中的反方向得到，无需计数。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {U V : A → Prop}, Recheck.Instants.Fixed P U → (∀ (x : A), U x → V x) → (∀ (x y : A), V x → V y → Recheck.Instants.O P x y) → U = V
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {U V : A → Prop}, @Recheck.Instants.Fixed A P U → (∀ (x : A), U x → V x) → (∀ (x y : A), V x → V y → @Recheck.Instants.O A P x y) → @Eq (A → Prop) U V
~~~

</details>

## S36

`Recheck.Instants.five`　[Lean 声明与证明](../checks/Instants.lean#L384) · [原条 2595](../entries/09-Russell.md#2595)

在五声模型中，任意一组 U 是极大合听组，当且仅当它是三个连续三声窗口之一且包含第三声。

**范围**　按第一声、末一声是否在组里分情形。只算完这五个位置及所定宽度，并未测定感觉时长。

~~~text
∀ {U : Fin 5 → Prop}, Recheck.Instants.Fixed Recheck.Instants.Gap U ↔ (∃ (j : Fin 3), U = Recheck.Instants.Window j) ∧ U 2
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {U : Fin 5 → Prop}, Iff (@Recheck.Instants.Fixed (Fin 5) Recheck.Instants.Gap U) (And (@Exists (Fin 3) fun (j : Fin 3) => @Eq (Fin 5 → Prop) U (Recheck.Instants.Window j)) (U 2))
~~~

</details>

## S37

`Recheck.Instants.specific`　[Lean 声明与证明](../checks/Instants.lean#L422) · [原条 2595](../entries/09-Russell.md#2595)

同在指定的一组之内是传递的。

**范围**　任一固定组都成立。两次使用同一组这一点不能省略。

~~~text
∀ {A : Type u_1} {x y z : A} {t : A → Prop}, Recheck.Instants.At t x y → Recheck.Instants.At t y z → Recheck.Instants.At t x z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {x y z : A} {t : A → Prop}, @Recheck.Instants.At A t x y → @Recheck.Instants.At A t y z → @Recheck.Instants.At A t x z
~~~

</details>

## S38

`Recheck.Instants.someGroup`　[Lean 声明与证明](../checks/Instants.lean#L425) · [原条 2595](../entries/09-Russell.md#2595)

能同在某一组之内可以不传递。

**范围**　第一、三声合听，第三、五声合听。首末两声不合听。相同量词位置也适用于第 229 页关于物理同时的讨论。

~~~text
Recheck.Instants.Together Recheck.Instants.Gap 0 2 ∧ Recheck.Instants.Together Recheck.Instants.Gap 2 4 ∧ ¬Recheck.Instants.Together Recheck.Instants.Gap 0 4
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Instants.Together (Fin 5) Recheck.Instants.Gap 0 2) (And (@Recheck.Instants.Together (Fin 5) Recheck.Instants.Gap 2 4) (Not (@Recheck.Instants.Together (Fin 5) Recheck.Instants.Gap 0 4)))
~~~

</details>

## S39

`Recheck.Instants.persists`　[Lean 声明与证明](../checks/Instants.lean#L432) · [原条 2595](../entries/09-Russell.md#2595)

若先后关系传递且无自环，d 与 x 和 z 分别重叠，且 x 先于 y、y 先于 z，则 d 也与 y 重叠。

**范围**　第 231 页连续存在的一个受限读法。原文还使用可以伴有重叠的较早关系，两者不能随意替换。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y z d : A}, Recheck.Instants.OrderFacts P → Recheck.Instants.O P d x → Recheck.Instants.O P d z → P x y → P y z → Recheck.Instants.O P d y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {x y z d : A}, @Recheck.Instants.OrderFacts A P → @Recheck.Instants.O A P d x → @Recheck.Instants.O A P d z → P x y → P y z → @Recheck.Instants.O A P d y
~~~

</details>

## S40

`Recheck.Instants.distinct`　[Lean 声明与证明](../checks/Instants.lean#L443) · [原条 2595](../entries/09-Russell.md#2595)

若先后关系无自环，满足维纳式传递及最初同时者条件 L，则对不同瞬间 I、J，I 中每个事件相对 J 中每个事件都可找到所占瞬间来见证较早，当且仅当 I 先于 J。

**范围**　把第四讲想要恢复的较早关系代入第 229 页。若瞬间反序，第 232 页的见证会排除一对事件的较早关系。

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {I J : Recheck.Instants.Instant P}, (∀ (x : A), ¬P x x) → Recheck.Instants.W P → Recheck.Instants.L P → I ≠ J → (Recheck.Instants.EveryEarlier I J ↔ Recheck.Instants.Before I J)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop} {I J : @Recheck.Instants.Instant A P}, (∀ (x : A), Not (P x x)) → @Recheck.Instants.W A P → @Recheck.Instants.L A P → @Ne (@Recheck.Instants.Instant A P) I J → Iff (@Recheck.Instants.EveryEarlier A P I J) (@Recheck.Instants.Before A P I J)
~~~

</details>

## S41

`Recheck.Instants.longFacts`　[Lean 声明与证明](../checks/Instants.lean#L458) · [原条 2595](../entries/09-Russell.md#2595)

长短两类事件的例子满足普通条件和早期部分假定。

**范围**　要找给定事件的早期部分，就取同号的短事件。

~~~text
Recheck.Instants.OrderFacts Recheck.Instants.Lasting ∧ Recheck.Instants.M Recheck.Instants.Lasting
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Instants.OrderFacts (Prod Bool Nat) Recheck.Instants.Lasting) (@Recheck.Instants.M (Prod Bool Nat) Recheck.Instants.Lasting)
~~~

</details>

## S42

`Recheck.Instants.limitFixed`　[Lean 声明与证明](../checks/Instants.lean#L468) · [原条 2595](../entries/09-Russell.md#2595)

全部长事件恰好构成一个瞬间。

**范围**　每个短事件都先于下一个号的长事件，所以没有哪一个短事件能加进来。

~~~text
Recheck.Instants.Fixed Recheck.Instants.Lasting fun (x : Bool × Nat) => x.fst = true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Instants.Fixed (Prod Bool Nat) Recheck.Instants.Lasting fun (x : Prod Bool Nat) => @Eq Bool (@Prod.fst Bool Nat x) true
~~~

</details>

## S43

`Recheck.Instants.selfTest`　[Lean 声明与证明](../checks/Instants.lean#L480) · [原条 2595](../entries/09-Russell.md#2595)

在这个瞬间上，用“一切成员都较早”的读法会得到自先，用“至少一对完全分开”不会。

**范围**　每个长事件都占据一个更早的瞬间。只检验第 229 页一度考虑的办法和第四讲的较早关系合用时的效果。

~~~text
∃ (I : Recheck.Instants.Instant Recheck.Instants.Lasting), Recheck.Instants.EveryEarlier I I ∧ ¬Recheck.Instants.Before I I
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (@Recheck.Instants.Instant (Prod Bool Nat) Recheck.Instants.Lasting) fun (I : @Recheck.Instants.Instant (Prod Bool Nat) Recheck.Instants.Lasting) => And (@Recheck.Instants.EveryEarlier (Prod Bool Nat) Recheck.Instants.Lasting I I) (Not (@Recheck.Instants.Before (Prod Bool Nat) Recheck.Instants.Lasting I I))
~~~

</details>
