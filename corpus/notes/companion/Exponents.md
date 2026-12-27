# 两列正整数的排列与序数运算　·　Exponents

[校记与原典位置](../Powers.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Exponents.lean)

## S1

`Recheck.Exponents.ordered`　[Lean 声明与证明](../checks/Exponents.lean#L19) · [原条 2565](../entries/09-Russell.md#2565)

若指标良序，取值按严格全序比大小，首异位比较也给出严格全序。

**范围**　只证明排得成序。没有推出函数也良序。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop}, PhilosophyLean.Russell.Book.Serial P → PhilosophyLean.Russell.Book.WellOrdered Q → PhilosophyLean.Russell.Book.Serial (Recheck.Exponents.Exp P Q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop}, @PhilosophyLean.Russell.Book.Serial A P → @PhilosophyLean.Russell.Book.WellOrdered B Q → @PhilosophyLean.Russell.Book.Serial (B → A) (@Recheck.Exponents.Exp A B P Q)
~~~

</details>

## S2

`Recheck.Exponents.outerFirst`　[Lean 声明与证明](../checks/Exponents.lean#L43) · [原条 2565](../entries/09-Russell.md#2565)

若外层关系 R 无自环，则任意 f、g 满足先按 Q 再按 R 取幂所得的关系，当且仅当把两表展开为以外层指标在前、内层指标在后的有序对作参数后，满足按 R、Q 的字典序积取幂所得的关系。

**范围**　对应 \*176·57。外层关系不自连。内层关系即使有回边也须保留异位限制。

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {P : A → A → Prop} {Q : B → B → Prop} {R : C → C → Prop}, (∀ (c : C), ¬R c c) → ∀ (f g : C → B → A), Recheck.Exponents.Exp (Recheck.Exponents.Exp P Q) R f g ↔ Recheck.Exponents.Exp P (PhilosophyLean.Russell.Book.Infinite.lex R Q) (fun (p : C × B) => f p.fst p.snd) fun (p : C × B) => g p.fst p.snd
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {P : A → A → Prop} {Q : B → B → Prop} {R : C → C → Prop}, (∀ (c : C), Not (R c c)) → ∀ (f g : C → B → A), Iff (@Recheck.Exponents.Exp (B → A) C (@Recheck.Exponents.Exp A B P Q) R f g) (@Recheck.Exponents.Exp A (Prod C B) P (@PhilosophyLean.Russell.Book.Infinite.lex C B R Q) (fun (p : Prod C B) => f (@Prod.fst C B p) (@Prod.snd C B p)) fun (p : Prod C B) => g (@Prod.fst C B p) (@Prod.snd C B p))
~~~

</details>

## S3

`Recheck.Exponents.powerPower`　[Lean 声明与证明](../checks/Exponents.lean#L61) · [原条 2565](../entries/09-Russell.md#2565)

给定 P、Q，若 R 无自环，则 (P 的 Q 次幂) 的 R 次幂与 P 的字典序积 R 乘 Q 次幂之间存在保持并反映关系的双射。

**范围**　在带有给定载集的关系上给出保序的双射。未交换到 Q 乘 R。

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {R : C → C → Prop} (P : A → A → Prop) (Q : B → B → Prop), (∀ (c : C), ¬R c c) → Nonempty (PhilosophyLean.Russell.Book.Correlator (Recheck.Exponents.Exp (Recheck.Exponents.Exp P Q) R) (Recheck.Exponents.Exp P (PhilosophyLean.Russell.Book.Infinite.lex R Q)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {R : C → C → Prop} (P : A → A → Prop) (Q : B → B → Prop), (∀ (c : C), Not (R c c)) → Nonempty (@PhilosophyLean.Russell.Book.Correlator (C → B → A) (Prod C B → A) (@Recheck.Exponents.Exp (B → A) C (@Recheck.Exponents.Exp A B P Q) R) (@Recheck.Exponents.Exp A (Prod C B) P (@PhilosophyLean.Russell.Book.Infinite.lex C B R Q)))
~~~

</details>

## S4

`Recheck.Exponents.powerSum`　[Lean 声明与证明](../checks/Exponents.lean#L68) · [原条 2565](../entries/09-Russell.md#2565)

任给三种关系 P、Q、R，把指标按先 Q 后 R 拼接，取以 P 为底的幂，所得关系与两个幂按先比 Q 表、相等再比 R 表组成的关系之间，有保持并反映关系的双射。

**范围**　幂的比较要求某一位上有 P 关系，而先于它的其余各位对应相等。P 无自环时，作比较的那一位才一定有异。

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} (P : A → A → Prop) (Q : B → B → Prop) (R : C → C → Prop), Nonempty (PhilosophyLean.Russell.Book.Correlator (Recheck.Exponents.Exp P (PhilosophyLean.Russell.Book.Likeness.join True Q R)) (PhilosophyLean.Russell.Book.Infinite.lex (Recheck.Exponents.Exp P Q) (Recheck.Exponents.Exp P R)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} (P : A → A → Prop) (Q : B → B → Prop) (R : C → C → Prop), Nonempty (@PhilosophyLean.Russell.Book.Correlator (Sum B C → A) (Prod (B → A) (C → A)) (@Recheck.Exponents.Exp A (Sum B C) P (@PhilosophyLean.Russell.Book.Likeness.join B C True Q R)) (@PhilosophyLean.Russell.Book.Infinite.lex (B → A) (C → A) (@Recheck.Exponents.Exp A B P Q) (@Recheck.Exponents.Exp A C P R)))
~~~

</details>

## S5

`Recheck.Exponents.two`　[Lean 声明与证明](../checks/Exponents.lean#L101) · [原条 2565](../entries/09-Russell.md#2565)

两个比特按假在前真在后的次序良序排列。

**范围**　取两位是为保证关系的场确有两项。

~~~text
PhilosophyLean.Russell.Book.WellOrdered Recheck.Exponents.bit
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Russell.Book.WellOrdered Bool Recheck.Exponents.bit
~~~

</details>

## S6

`Recheck.Exponents.areOrders`　[Lean 声明与证明](../checks/Exponents.lean#L115) · [原条 2565](../entries/09-Russell.md#2565)

按通常自然数次序作指标的比特表、两比特的字典序积、两张比特表的字典序积，以及以两比特的积为值并按自然数作指标的表，所定的四种关系全是严格全序。

**范围**　一边先比第一整列，另一边逐行比两个格子。两边各自任给两张不同的表都能比。

~~~text
PhilosophyLean.Russell.Book.Serial Recheck.Exponents.bits ∧ PhilosophyLean.Russell.Book.Serial Recheck.Exponents.square ∧ PhilosophyLean.Russell.Book.Serial Recheck.Exponents.blocks ∧ PhilosophyLean.Russell.Book.Serial Recheck.Exponents.stream
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Serial (Nat → Bool) Recheck.Exponents.bits) (And (@PhilosophyLean.Russell.Book.Serial (Prod Bool Bool) Recheck.Exponents.square) (And (@PhilosophyLean.Russell.Book.Serial (Prod (Nat → Bool) (Nat → Bool)) Recheck.Exponents.blocks) (@PhilosophyLean.Russell.Book.Serial (Nat → Prod Bool Bool) Recheck.Exponents.stream)))
~~~

</details>

## S7

`Recheck.Exponents.twoPlaces`　[Lean 声明与证明](../checks/Exponents.lean#L121) · [原条 2565](../entries/09-Russell.md#2565)

任给关系 P，以两项为指标的关系幂与用 P 作两层的字典序积之间，存在既保持又反映关系的双射。

**范围**　此处以 false、true 指第一和第二位。

~~~text
∀ {A : Type u_1} (P : A → A → Prop), Nonempty (PhilosophyLean.Russell.Book.Correlator (Recheck.Exponents.Exp P Recheck.Exponents.bit) (PhilosophyLean.Russell.Book.Infinite.lex P P))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : A → A → Prop), Nonempty (@PhilosophyLean.Russell.Book.Correlator (Bool → A) (Prod A A) (@Recheck.Exponents.Exp A Bool P Recheck.Exponents.bit) (@PhilosophyLean.Russell.Book.Infinite.lex A A P P))
~~~

</details>

## S8

`Recheck.Exponents.onValues`　[Lean 声明与证明](../checks/Exponents.lean#L144) · [原条 2565](../entries/09-Russell.md#2565)

若 P 和 Q 之间给定保持并反映关系的双射，则任取指标关系 R，在 P 的 R 次幂与 Q 的 R 次幂之间也存在保持并反映关系的双射。

**范围**　指标关系保持原样。仅从目标表反查原像时取逆。

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {P : A → A → Prop} {Q : B → B → Prop}, PhilosophyLean.Russell.Book.Correlator P Q → ∀ (R : C → C → Prop), Nonempty (PhilosophyLean.Russell.Book.Correlator (Recheck.Exponents.Exp P R) (Recheck.Exponents.Exp Q R))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {P : A → A → Prop} {Q : B → B → Prop}, @PhilosophyLean.Russell.Book.Correlator A B P Q → ∀ (R : C → C → Prop), Nonempty (@PhilosophyLean.Russell.Book.Correlator (C → A) (C → B) (@Recheck.Exponents.Exp A C P R) (@Recheck.Exponents.Exp B C Q R))
~~~

</details>

## S9

`Recheck.Exponents.decode`　[Lean 声明与证明](../checks/Exponents.lean#L162) · [原条 2565](../entries/09-Russell.md#2565)

两张逐行的表有相同的前 n 行码，则 n 以前每一行相同。

**范围**　前缀长度另存。这里每行仅有四种可能。

~~~text
∀ {x y : Nat → Bool × Bool} {n : Nat}, Recheck.Exponents.headCode x n = Recheck.Exponents.headCode y n → ∀ (i : Nat), i < n → x i = y i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y : Nat → Prod Bool Bool} {n : Nat}, @Eq Nat (Recheck.Exponents.headCode x n) (Recheck.Exponents.headCode y n) → ∀ (i : Nat), @LT.lt Nat instLTNat i n → @Eq (Prod Bool Bool) (x i) (y i)
~~~

</details>

## S10

`Recheck.Exponents.before`　[Lean 声明与证明](../checks/Exponents.lean#L181) · [原条 2565](../entries/09-Russell.md#2565)

如果 x 与 y 在第 k 行分出先后，而 z 与 x 连第 k 行在内都相同，则 z 也先于 y。

**范围**　所以隔开的许多区间不能共用同一份下端前缀。

~~~text
∀ {x y z : Nat → Bool × Bool} {k : Nat}, Recheck.Exponents.Breaks x y k → Recheck.Exponents.headCode x (k + 1) = Recheck.Exponents.headCode z (k + 1) → Recheck.Exponents.stream z y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y z : Nat → Prod Bool Bool} {k : Nat}, Recheck.Exponents.Breaks x y k → @Eq Nat (Recheck.Exponents.headCode x (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1)) (Recheck.Exponents.headCode z (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1)) → Recheck.Exponents.stream z y
~~~

</details>

## S11

`Recheck.Exponents.manyRows`　[Lean 声明与证明](../checks/Exponents.lean#L188) · [原条 2565](../entries/09-Russell.md#2565)

无穷二值列没有到自然数的单射。

**范围**　若有，结合谓词与二值列的配尽、单元子类的单射及双单射定理，会得到与对角论证冲突的配尽。

~~~text
¬∃ (f : (Nat → Bool) → Nat), PhilosophyLean.Russell.Book.Infinite.Inj f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@Exists ((Nat → Bool) → Nat) fun (f : (Nat → Bool) → Nat) => @PhilosophyLean.Russell.Book.Infinite.Inj (Nat → Bool) Nat f)
~~~

</details>

## S12

`Recheck.Exponents.noEmbedding`　[Lean 声明与证明](../checks/Exponents.lean#L198) · [原条 2565](../entries/09-Russell.md#2565)

按列先后比较的表，不能保序嵌入按行比较的表。

**范围**　每个第一列值都划出一个非退化区间。若有嵌入，每段会得到互异的有限前缀码，迫使二值列可数。

~~~text
¬PhilosophyLean.Russell.Book.Infinite.Embeds Recheck.Exponents.blocks Recheck.Exponents.stream
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@PhilosophyLean.Russell.Book.Infinite.Embeds (Prod (Nat → Bool) (Nat → Bool)) (Nat → Prod Bool Bool) Recheck.Exponents.blocks Recheck.Exponents.stream)
~~~

</details>

## S13

`Recheck.Exponents.unequal`　[Lean 声明与证明](../checks/Exponents.lean#L220) · [原条 2565](../entries/09-Russell.md#2565)

两列无穷二值串与一列无穷二值对等多，按首异位比较却不同序。

**范围**　同一反例也检验第 95 页所说不普遍成立的「同指数的两个幂相乘」。

~~~text
PhilosophyLean.Russell.Book.Infinite.Same ((Nat → Bool) × (Nat → Bool)) (Nat → Bool × Bool) ∧ ¬Nonempty (PhilosophyLean.Russell.Book.Correlator (PhilosophyLean.Russell.Book.Infinite.lex (Recheck.Exponents.Exp Recheck.Exponents.bit PhilosophyLean.Russell.Book.usual) (Recheck.Exponents.Exp Recheck.Exponents.bit PhilosophyLean.Russell.Book.usual)) (Recheck.Exponents.Exp (PhilosophyLean.Russell.Book.Infinite.lex Recheck.Exponents.bit Recheck.Exponents.bit) PhilosophyLean.Russell.Book.usual))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (PhilosophyLean.Russell.Book.Infinite.Same (Prod (Nat → Bool) (Nat → Bool)) (Nat → Prod Bool Bool)) (Not (Nonempty (@PhilosophyLean.Russell.Book.Correlator (Prod (Nat → Bool) (Nat → Bool)) (Nat → Prod Bool Bool) (@PhilosophyLean.Russell.Book.Infinite.lex (Nat → Bool) (Nat → Bool) (@Recheck.Exponents.Exp Bool Nat Recheck.Exponents.bit PhilosophyLean.Russell.Book.usual) (@Recheck.Exponents.Exp Bool Nat Recheck.Exponents.bit PhilosophyLean.Russell.Book.usual)) (@Recheck.Exponents.Exp (Prod Bool Bool) Nat (@PhilosophyLean.Russell.Book.Infinite.lex Bool Bool Recheck.Exponents.bit Recheck.Exponents.bit) PhilosophyLean.Russell.Book.usual))))
~~~

</details>

## S14

`Recheck.Exponents.printedFails`　[Lean 声明与证明](../checks/Exponents.lean#L231) · [原条 2565](../entries/09-Russell.md#2565)

以二项序作底、ω 作内指数、二项序作外指数，照《导论》第 95 页次序相乘，关系幂律失效。

**范围**　右侧改按卷二 \*176·57 调换指标积，前面的 powerPower 给出保序双射。本例连任意换一种配法也不能挽回原次序。

~~~text
¬Nonempty (PhilosophyLean.Russell.Book.Correlator (Recheck.Exponents.Exp (Recheck.Exponents.Exp Recheck.Exponents.bit PhilosophyLean.Russell.Book.usual) Recheck.Exponents.bit) (Recheck.Exponents.Exp Recheck.Exponents.bit (PhilosophyLean.Russell.Book.Infinite.lex PhilosophyLean.Russell.Book.usual Recheck.Exponents.bit)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (Nonempty (@PhilosophyLean.Russell.Book.Correlator (Bool → Nat → Bool) (Prod Nat Bool → Bool) (@Recheck.Exponents.Exp (Nat → Bool) Bool (@Recheck.Exponents.Exp Bool Nat Recheck.Exponents.bit PhilosophyLean.Russell.Book.usual) Recheck.Exponents.bit) (@Recheck.Exponents.Exp Bool (Prod Nat Bool) Recheck.Exponents.bit (@PhilosophyLean.Russell.Book.Infinite.lex Nat Bool PhilosophyLean.Russell.Book.usual Recheck.Exponents.bit))))
~~~

</details>

## S15

`Recheck.Exponents.notWell`　[Lean 声明与证明](../checks/Exponents.lean#L243) · [原条 2565](../entries/09-Russell.md#2565)

无穷二值串上的次序 bits 不是良序。

**范围**　证明选取只在一位写真的那些串，给出一个非空而没有首项的子类。

~~~text
¬PhilosophyLean.Russell.Book.WellOrdered Recheck.Exponents.bits
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@PhilosophyLean.Russell.Book.WellOrdered (Nat → Bool) Recheck.Exponents.bits)
~~~

</details>

## S16

`Recheck.Exponents.inheritWell`　[Lean 声明与证明](../checks/Exponents.lean#L256) · [原条 2556](../entries/09-Russell.md#2556)

能嵌入某一良序的关系本身良序。

**范围**　取任一非空子类的像。它的首项有原像。这里的嵌入两向保真。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop}, PhilosophyLean.Russell.Book.WellOrdered Q → PhilosophyLean.Russell.Book.Infinite.Embeds P Q → PhilosophyLean.Russell.Book.WellOrdered P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop}, @PhilosophyLean.Russell.Book.WellOrdered B Q → @PhilosophyLean.Russell.Book.Infinite.Embeds A B P Q → @PhilosophyLean.Russell.Book.WellOrdered A P
~~~

</details>

## S17

`Recheck.Exponents.opposed`　[Lean 声明与证明](../checks/Exponents.lean#L268) · [原条 2556](../entries/09-Russell.md#2556)

通常次序的进列与倒排的进列皆成序列，按第 90 页的比较法两边都无法嵌入对方。

**范围**　二者项数相同。将第 89 页的「最小」扩到一切无穷序列会碰到本例。

~~~text
PhilosophyLean.Russell.Book.Serial PhilosophyLean.Russell.Book.usual ∧ PhilosophyLean.Russell.Book.Serial (PhilosophyLean.Russell.Book.Kinds.rev PhilosophyLean.Russell.Book.usual) ∧ ¬PhilosophyLean.Russell.Book.Infinite.Embeds (PhilosophyLean.Russell.Book.Kinds.rev PhilosophyLean.Russell.Book.usual) PhilosophyLean.Russell.Book.usual ∧ ¬PhilosophyLean.Russell.Book.Infinite.Embeds PhilosophyLean.Russell.Book.usual (PhilosophyLean.Russell.Book.Kinds.rev PhilosophyLean.Russell.Book.usual)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Serial Nat PhilosophyLean.Russell.Book.usual) (And (@PhilosophyLean.Russell.Book.Serial Nat (@PhilosophyLean.Russell.Book.Kinds.rev Nat Nat PhilosophyLean.Russell.Book.usual)) (And (Not (@PhilosophyLean.Russell.Book.Infinite.Embeds Nat Nat (@PhilosophyLean.Russell.Book.Kinds.rev Nat Nat PhilosophyLean.Russell.Book.usual) PhilosophyLean.Russell.Book.usual)) (Not (@PhilosophyLean.Russell.Book.Infinite.Embeds Nat Nat PhilosophyLean.Russell.Book.usual (@PhilosophyLean.Russell.Book.Kinds.rev Nat Nat PhilosophyLean.Russell.Book.usual)))))
~~~

</details>

## S18

`Recheck.Exponents.leastOrdinal`　[Lean 声明与证明](../checks/Exponents.lean#L277) · [原条 2556](../entries/09-Russell.md#2556)

当载集的数走有限次后继不能得到时，任意良序或与通常进列同序，或严格大于它。

**范围**　逐一删去剩余部分的首项。Lean 用经典选取写出每一步唯一确定的首项。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.WellOrdered P → ¬PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension fun (x : A) => True) → Nonempty (PhilosophyLean.Russell.Book.Correlator PhilosophyLean.Russell.Book.usual P) ∨ PhilosophyLean.Russell.Book.Infinite.Smaller PhilosophyLean.Russell.Book.usual P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.WellOrdered A P → Not (@PhilosophyLean.Russell.Book.InductiveNumber A (@PhilosophyLean.Frege.numberExtension A fun (x : A) => True)) → Or (Nonempty (@PhilosophyLean.Russell.Book.Correlator Nat A PhilosophyLean.Russell.Book.usual P)) (@PhilosophyLean.Russell.Book.Infinite.Smaller Nat A PhilosophyLean.Russell.Book.usual P)
~~~

</details>

## S19

`Recheck.Exponents.wellBySelection`　[Lean 声明与证明](../checks/Exponents.lean#L322) · [原条 2557](../entries/09-Russell.md#2557)

严格全序上，每个尚有严格上界的选集都有紧接它的项，当且仅当每个非空子类有首项。

**范围**　把空选集也列入左边。非空载集的首项正是紧接空集的项。康托尔 §12 先列首项，再由 A、B 联系两种表述。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → ((∀ (D : A → Prop), (∃ (x : A), PhilosophyLean.Russell.Book.Infinite.After P D x) → ∃ (x : A), PhilosophyLean.Russell.Book.Infinite.Immediately P D x) ↔ PhilosophyLean.Russell.Book.WellOrdered P)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A P → Iff (∀ (D : A → Prop), (@Exists A fun (x : A) => @PhilosophyLean.Russell.Book.Infinite.After A P D x) → @Exists A fun (x : A) => @PhilosophyLean.Russell.Book.Infinite.Immediately A P D x) (@PhilosophyLean.Russell.Book.WellOrdered A P)
~~~

</details>

## S20

`Recheck.Exponents.minimal`　[Lean 声明与证明](../checks/Exponents.lean#L338) · [原条 2556](../entries/09-Russell.md#2556)

任一严格小于普通进列的序，其载集只有归纳数那么多项。

**范围**　故把第 89 页的「最小」弱读为无更小的无穷序型时，可以保留。反向进列与普通进列还可互不可比。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Infinite.Smaller P PhilosophyLean.Russell.Book.usual → PhilosophyLean.Russell.Book.InductiveNumber (PhilosophyLean.Frege.numberExtension fun (x : A) => True)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Infinite.Smaller A Nat P PhilosophyLean.Russell.Book.usual → @PhilosophyLean.Russell.Book.InductiveNumber A (@PhilosophyLean.Frege.numberExtension A fun (x : A) => True)
~~~

</details>

## S21

`Recheck.Exponents.firstAndNext`　[Lean 声明与证明](../checks/Exponents.lean#L351) · [原条 2557](../entries/09-Russell.md#2557)

一条进列接一条倒排进列再接一条进列，所得是严格全序，第一段的零在最前，每一项都有紧邻后项。第一段之后确有项，却没有紧接第一段的首项，且全序不是良序。

**范围**　这是项目为检验定义设计的例子。只查首项和逐项的后继会漏掉整段。

~~~text
PhilosophyLean.Russell.Book.Serial Recheck.Exponents.three ∧ (∀ (y : Recheck.Exponents.Three), ¬Recheck.Exponents.three y (Sum.inl 0)) ∧ (∀ (x : Recheck.Exponents.Three), ∃ (y : Recheck.Exponents.Three), Recheck.Exponents.three x y ∧ ¬∃ (z : Recheck.Exponents.Three), Recheck.Exponents.three x z ∧ Recheck.Exponents.three z y) ∧ (∃ (y : Recheck.Exponents.Three), PhilosophyLean.Russell.Book.Infinite.After Recheck.Exponents.three Recheck.Exponents.segment y) ∧ (¬∃ (y : Recheck.Exponents.Three), PhilosophyLean.Russell.Book.Infinite.Immediately Recheck.Exponents.three Recheck.Exponents.segment y) ∧ ¬PhilosophyLean.Russell.Book.WellOrdered Recheck.Exponents.three
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Russell.Book.Serial Recheck.Exponents.Three Recheck.Exponents.three) (And (∀ (y : Recheck.Exponents.Three), Not (Recheck.Exponents.three y (@Sum.inl Nat (Sum Nat Nat) 0))) (And (∀ (x : Recheck.Exponents.Three), @Exists Recheck.Exponents.Three fun (y : Recheck.Exponents.Three) => And (Recheck.Exponents.three x y) (Not (@Exists Recheck.Exponents.Three fun (z : Recheck.Exponents.Three) => And (Recheck.Exponents.three x z) (Recheck.Exponents.three z y)))) (And (@Exists Recheck.Exponents.Three fun (y : Recheck.Exponents.Three) => @PhilosophyLean.Russell.Book.Infinite.After Recheck.Exponents.Three Recheck.Exponents.three Recheck.Exponents.segment y) (And (Not (@Exists Recheck.Exponents.Three fun (y : Recheck.Exponents.Three) => @PhilosophyLean.Russell.Book.Infinite.Immediately Recheck.Exponents.Three Recheck.Exponents.three Recheck.Exponents.segment y)) (Not (@PhilosophyLean.Russell.Book.WellOrdered Recheck.Exponents.Three Recheck.Exponents.three))))))
~~~

</details>

## S22

`Recheck.Exponents.byInduction`　[Lean 声明与证明](../checks/Exponents.lean#L385) · [原条 2558](../entries/09-Russell.md#2558)

严格全序允许对一切性质从首项和任意非空选集后的紧接项进行归纳，恰好当它是良序。

**范围**　逆向为补证。假如非空的 F 没有首项，试验性质取「排在 F 的一切项以前」。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, PhilosophyLean.Russell.Book.Serial P → (PhilosophyLean.Russell.Book.WellOrdered P ↔ ∀ (D : A → Prop), (∀ (x : A), (∀ (y : A), ¬P y x) → D x) → (∀ (H : A → Prop), (∃ (y : A), H y) → PhilosophyLean.Russell.Book.Included H D → ∀ (x : A), PhilosophyLean.Russell.Book.Infinite.Immediately P H x → D x) → ∀ (x : A), D x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A P → Iff (@PhilosophyLean.Russell.Book.WellOrdered A P) (∀ (D : A → Prop), (∀ (x : A), (∀ (y : A), Not (P y x)) → D x) → (∀ (H : A → Prop), (@Exists A fun (y : A) => H y) → @PhilosophyLean.Russell.Book.Included A H D → ∀ (x : A), @PhilosophyLean.Russell.Book.Infinite.Immediately A P H x → D x) → ∀ (x : A), D x)
~~~

</details>
