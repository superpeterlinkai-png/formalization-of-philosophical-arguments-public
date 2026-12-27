# 韦瑟森　内在性质的组合与真度的次序　·　WeathersonStudy

[校记与原典位置](../WeathersonStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/WeathersonStudy.lean)

## S1

`Recheck.WeathersonStudy.literal`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L20)

在符合封闭和配对要求的性质组中，给定其中一项 p 和任一物 x，都能找出组内一项 t，使 x 有 t，并使凡有 t 的物在 p 上都与 x 同值。

**范围**　可从 p 和非 p 中选出 x 所有的那一项。这里只需这些性质的一部分封闭条件。

~~~text
∀ {X : Type} {R : X → X → Prop} {I : (X → Bool) → Prop}, Recheck.WeathersonStudy.Family R I → ∀ (p : X → Bool), I p → ∀ (x : X), ∃ (t : X → Bool), I t ∧ t x = true ∧ ∀ (a : X), t a = true → p a = p x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} {R : X → X → Prop} {I : (X → Bool) → Prop}, @Recheck.WeathersonStudy.Family X R I → ∀ (p : X → Bool), I p → ∀ (x : X), @Exists (X → Bool) fun (t : X → Bool) => And (I t) (And (@Eq Bool (t x) true) (∀ (a : X), @Eq Bool (t a) true → @Eq Bool (p a) (p x)))
~~~

</details>

## S2

`Recheck.WeathersonStudy.criterion`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L32)

p、q 可以同属一组，当且仅当任取 x、y，都有符合 R 的 a、b，a 在 p、q 上分别与 x 同值，b 在这两项上分别与 y 同值。

**范围**　同组须对否定、合取、析取封闭，且任取两项有实例的性质应能分别在 R 配对上实现。

~~~text
∀ {X : Type} (R : X → X → Prop) (p q : X → Bool), Recheck.WeathersonStudy.Together R p q ↔ ∀ (x y : X), ∃ (a : X), ∃ (b : X), R a b ∧ Recheck.WeathersonStudy.Same p q a x ∧ Recheck.WeathersonStudy.Same p q b y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (R : X → X → Prop) (p q : X → Bool), Iff (@Recheck.WeathersonStudy.Together X R p q) (∀ (x y : X), @Exists X fun (a : X) => @Exists X fun (b : X) => And (R a b) (And (@Recheck.WeathersonStudy.Same X p q a x) (@Recheck.WeathersonStudy.Same X p q b y)))
~~~

</details>

## S3

`Recheck.WeathersonStudy.uniform`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L68)

若每一 R 对的两端在 p 上同值，又有 x 使 p 真、y 使 p 假，则 p 连单独列入一个合格性质组也做不到。

**范围**　对 p 和它的否定各作一次取样，就会要求一对异值的两端。

~~~text
∀ {X : Type} (R : X → X → Prop) (p : X → Bool), (∀ (a b : X), R a b → p a = p b) → ∀ (x y : X), p x = true → p y = false → ¬Recheck.WeathersonStudy.Together R p p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (R : X → X → Prop) (p : X → Bool), (∀ (a b : X), R a b → @Eq Bool (p a) (p b)) → ∀ (x y : X), @Eq Bool (p x) true → @Eq Bool (p y) false → Not (@Recheck.WeathersonStudy.Together X R p p)
~~~

</details>

## S4

`Recheck.WeathersonStudy.agreement`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L78)

若每一 R 对的首项在 p、q 上同值，且 p、q 能同属一个合格组，则任一物在 p、q 上都同值。

**范围**　要把首项上的一致推到任取的样本，使用的是两项共同入选的条件。

~~~text
∀ {X : Type} (R : X → X → Prop) (p q : X → Bool), (∀ (a b : X), R a b → p a = q a) → Recheck.WeathersonStudy.Together R p q → ∀ (x : X), p x = q x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (R : X → X → Prop) (p q : X → Bool), (∀ (a b : X), R a b → @Eq Bool (p a) (q a)) → @Recheck.WeathersonStudy.Together X R p q → ∀ (x : X), @Eq Bool (p x) (q x)
~~~

</details>

## S5

`Recheck.WeathersonStudy.readings`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L89)

网页排式下，任取四个布尔值，LCS 为真就一定是立方体。独处的简单球体在文字读法下有 LCS，在排式下没有。独处的简单立方体在排式下也没有 LCS。

**范围**　第二支按文字是 L、M、H 合取，按排式是 L、C、H 合取。两处分别代值。

~~~text
(∀ (c l m h : Bool), Recheck.WeathersonStudy.displayed c l m h = true → c = true) ∧ Recheck.WeathersonStudy.prose false true true true = true ∧ Recheck.WeathersonStudy.displayed false true true true = false ∧ Recheck.WeathersonStudy.displayed true true true false = false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (c l m h : Bool), @Eq Bool (Recheck.WeathersonStudy.displayed c l m h) true → @Eq Bool c true) (And (@Eq Bool (Recheck.WeathersonStudy.prose false true true true) true) (And (@Eq Bool (Recheck.WeathersonStudy.displayed false true true true) false) (@Eq Bool (Recheck.WeathersonStudy.displayed true true true false) false)))
~~~

</details>

## S6

`Recheck.WeathersonStudy.aloneAllowed`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L120)

若 p 对每组配对物的左项取其左边的形状值，对右项取右边的形状值，则有满足要求的组可以收 p。

**范围**　每组形状搭配均有实例，p 对独处者怎样取值在此未限定。

~~~text
∀ (p : Recheck.WeathersonStudy.Item → Bool), (∀ (l r : Bool), p (Recheck.WeathersonStudy.Item.left l r) = l) → (∀ (l r : Bool), p (Recheck.WeathersonStudy.Item.right l r) = r) → Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates p p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Recheck.WeathersonStudy.Item → Bool), (∀ (l r : Bool), @Eq Bool (p (Recheck.WeathersonStudy.Item.left l r)) l) → (∀ (l r : Bool), @Eq Bool (p (Recheck.WeathersonStudy.Item.right l r)) r) → @Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates p p
~~~

</details>

## S7

`Recheck.WeathersonStudy.jointTest`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L130)

若 p 在成对时分别取左右两端自己的形状值，那么 p 能与立方体性质同组，当且仅当它在两种独处物上也各取该物的形状值。

**范围**　合组检验要求同一见证同时复现两项性质的取值。

~~~text
∀ (p : Recheck.WeathersonStudy.Item → Bool), (∀ (l r : Bool), p (Recheck.WeathersonStudy.Item.left l r) = l) → (∀ (l r : Bool), p (Recheck.WeathersonStudy.Item.right l r) = r) → (Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates p Recheck.WeathersonStudy.shape ↔ ∀ (c : Bool), p (Recheck.WeathersonStudy.Item.single c) = c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Recheck.WeathersonStudy.Item → Bool), (∀ (l r : Bool), @Eq Bool (p (Recheck.WeathersonStudy.Item.left l r)) l) → (∀ (l r : Bool), @Eq Bool (p (Recheck.WeathersonStudy.Item.right l r)) r) → Iff (@Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates p Recheck.WeathersonStudy.shape) (∀ (c : Bool), @Eq Bool (p (Recheck.WeathersonStudy.Item.single c)) c)
~~~

</details>

## S8

`Recheck.WeathersonStudy.blocking`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L154)

在这份配对模型里，立方体、按文字定义的 LCS、按排式定义的 LCS 各自都可进入某一合格组。两种 LCS 都无法与立方体性质同组。

**范围**　取简单物，独处球体和独处立方体分别检出两种读法的差异。合格组只检验原书要求中选取的几条。

~~~text
Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates Recheck.WeathersonStudy.shape Recheck.WeathersonStudy.shape ∧ Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.prose) (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.prose) ∧ Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.displayed) (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.displayed) ∧ ¬Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.prose) Recheck.WeathersonStudy.shape ∧ ¬Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.displayed) Recheck.WeathersonStudy.shape
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates Recheck.WeathersonStudy.shape Recheck.WeathersonStudy.shape) (And (@Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.prose) (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.prose)) (And (@Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.displayed) (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.displayed)) (And (Not (@Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.prose) Recheck.WeathersonStudy.shape)) (Not (@Recheck.WeathersonStudy.Together Recheck.WeathersonStudy.Item Recheck.WeathersonStudy.mates (Recheck.WeathersonStudy.applyRule Recheck.WeathersonStudy.displayed) Recheck.WeathersonStudy.shape)))))
~~~

</details>

## S9

`Recheck.WeathersonStudy.asPrinted`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L181)

设「至少同样真」自反、可传递，且任意 c 至少与 a、b 的合项同样真就有 c 至少与 a 同样真、b 至少与 c 同样真。于是任意 b 都至少与任意 a 同样真。

**范围**　逐字保留网页 A3 末行右侧第二项的方向。把 c 取成合项即可接上两段比较。

~~~text
∀ {X : Type} (ge : X → X → Prop) (join : X → X → X), (∀ (a : X), ge a a) → (∀ (a b c : X), ge a b → ge b c → ge a c) → (∀ (a b c : X), ge c (join a b) → ge c a ∧ ge b c) → ∀ (a b : X), ge b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (ge : X → X → Prop) (join : X → X → X), (∀ (a : X), ge a a) → (∀ (a b c : X), ge a b → ge b c → ge a c) → (∀ (a b c : X), ge c (join a b) → And (ge c a) (ge b c)) → ∀ (a b : X), ge b a
~~~

</details>

## S10

`Recheck.WeathersonStudy.fromFirst`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L189)

设 ≥ 自反、传递，且 J(a,b)≥c 当且仅当 a、b 的每个共同上界都 ≥c。则 c≥J(a,b) 当且仅当 c≥a 且 c≥b。

**范围**　用 A3 首行取得合项为共同上界及其最小性，第二个分量的比较方向由此确定。

~~~text
∀ {X : Type} (ge : X → X → Prop) (join : X → X → X), (∀ (a : X), ge a a) → (∀ (a b c : X), ge a b → ge b c → ge a c) → Recheck.WeathersonStudy.First ge join → ∀ (a b c : X), ge c (join a b) ↔ ge c a ∧ ge c b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (ge : X → X → Prop) (join : X → X → X), (∀ (a : X), ge a a) → (∀ (a b c : X), ge a b → ge b c → ge a c) → @Recheck.WeathersonStudy.First X ge join → ∀ (a b c : X), Iff (ge c (join a b)) (And (ge c a) (ge c b))
~~~

</details>

## S11

`Recheck.WeathersonStudy.twoLines`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L206)

在任意世界集上，以逐点真值包含定义 ≥，以逐点析取作合项。任一析取至少与 r 同样真，恰当两个析取项的每个共同上界都至少与 r 同样真。r 至少与析取同样真，也恰当 r 至少与两项分别同样真。

**范围**　p≥q 读作每个使 q 真的世界都使 p 真。在这份解释中，两个方向的上界式可一并核对。

~~~text
∀ (W : Type), Recheck.WeathersonStudy.First Recheck.WeathersonStudy.above Recheck.WeathersonStudy.either ∧ ∀ (p q r : W → Bool), Recheck.WeathersonStudy.above r (Recheck.WeathersonStudy.either p q) ↔ Recheck.WeathersonStudy.above r p ∧ Recheck.WeathersonStudy.above r q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (W : Type), And (@Recheck.WeathersonStudy.First (W → Bool) (@Recheck.WeathersonStudy.above W) (@Recheck.WeathersonStudy.either W)) (∀ (p q r : W → Bool), Iff (@Recheck.WeathersonStudy.above W r (@Recheck.WeathersonStudy.either W p q)) (And (@Recheck.WeathersonStudy.above W r p) (@Recheck.WeathersonStudy.above W r q)))
~~~

</details>

## S12

`Recheck.WeathersonStudy.incomparable`　[Lean 声明与证明](../checks/WeathersonStudy.lean#L229)

让两个世界分别为假、真，p 在各世界取该世界的布尔值。按逐点真值包含来比，p 未至少与非 p 同样真，非 p 也未至少与 p 同样真。

**范围**　两个世界各有一边真而另一边假，两个包含方向分别受阻。

~~~text
¬Recheck.WeathersonStudy.above (fun (b : Bool) => b) (Recheck.WeathersonStudy.opposite fun (b : Bool) => b) ∧ ¬Recheck.WeathersonStudy.above (Recheck.WeathersonStudy.opposite fun (b : Bool) => b) fun (b : Bool) => b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Not (@Recheck.WeathersonStudy.above Bool (fun (b : Bool) => b) (@Recheck.WeathersonStudy.opposite Bool fun (b : Bool) => b))) (Not (@Recheck.WeathersonStudy.above Bool (@Recheck.WeathersonStudy.opposite Bool fun (b : Bool) => b) fun (b : Bool) => b))
~~~

</details>
