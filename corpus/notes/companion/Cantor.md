# 给两个稠密的表配号　·　Cantor

[校记与原典位置](../Continuity.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Cantor.lean)

## S1

`Recheck.Cantor.samples`　[Lean 声明与证明](../checks/Cantor.lean#L22) · [原条 2595](../entries/09-Russell.md#2595)

在严格全序中，若有可列的中介类，就能找到一张按自然数列举且只列内点的表，每一对先后项之间都有表上某项。

**范围**　康托尔第 511 页先删掉中介类可能含有的端点。这里改以同一内点补空格，允许重号，保持原来的列举位置。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Infinite.CountedMedian R → ∃ (a : Nat → A), Recheck.Cantor.Samples R a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Infinite.CountedMedian A R → @Exists (Nat → A) fun (a : Nat → A) => @Recheck.Cantor.Samples A R a
~~~

</details>

## S2

`Recheck.Cantor.left`　[Lean 声明与证明](../checks/Cantor.lean#L47) · [原条 2595](../entries/09-Russell.md#2595)

在严格全序中，若 y 不先于 x，且 y 先于 z，则 x 先于 z。

**范围**　在有限表里选最大下邻时容许同值项。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → ∀ {x y z : A}, ¬R y x → R y z → R x z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → ∀ {x y z : A}, Not (R y x) → R y z → R x z
~~~

</details>

## S3

`Recheck.Cantor.right`　[Lean 声明与证明](../checks/Cantor.lean#L53) · [原条 2595](../entries/09-Russell.md#2595)

在严格全序里，若 x 先于 y 且 z 不先于 y，则 x 先于 z。

**范围**　反转上一步即可供上邻使用。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → ∀ {x y z : A}, R x y → ¬R z y → R x z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → ∀ {x y z : A}, R x y → Not (R z y) → R x z
~~~

</details>

## S4

`Recheck.Cantor.lastFinite`　[Lean 声明与证明](../checks/Cantor.lean#L57) · [原条 2595](../entries/09-Russell.md#2595)

若 R 是严格全序，且表 a 的前 n 个位置有满足 P 的位置，则能选出其中一个满足 P 的位置 i，使前 n 个位置中由合格位置给出的值没有一个按 R 排在 a(i) 之后。

**范围**　比较用表项的次序。取号小的规则留到找出空位以后才用。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {n : Nat}, PhilosophyLean.Russell.Book.Serial R → ∀ (a : Nat → A) (P : Nat → Prop), (∃ (i : Nat), i < n ∧ P i) → ∃ (i : Nat), i < n ∧ P i ∧ ∀ (j : Nat), j < n → P j → ¬R (a i) (a j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {n : Nat}, @PhilosophyLean.Russell.Book.Serial A R → ∀ (a : Nat → A) (P : Nat → Prop), (@Exists Nat fun (i : Nat) => And (@LT.lt Nat instLTNat i n) (P i)) → @Exists Nat fun (i : Nat) => And (@LT.lt Nat instLTNat i n) (And (P i) (∀ (j : Nat), @LT.lt Nat instLTNat j n → P j → Not (R (a i) (a j))))
~~~

</details>

## S5

`Recheck.Cantor.room`　[Lean 声明与证明](../checks/Cantor.lean#L87) · [原条 2595](../entries/09-Russell.md#2595)

设右边是严格全序，表 b 的各项都有前项和后项，且每一对先后项之间都有表中项。序列 y 的前 n 项也都有前项和后项。给这些位置指定两组 L、U，若每个 L 项都先于每个 U 项，就能在表 b 中找到一项，后于所有 L 项且先于所有 U 项。

**范围**　一批为空时利用另一批最外一点仍为内部点。两批都空可直接取表首。

~~~text
∀ {B : Type u_1} {S : B → B → Prop} {b : Nat → B} {n : Nat}, PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples S b → ∀ (y : Nat → B), (∀ (i : Nat), i < n → (∃ (x : B), S x (y i)) ∧ ∃ (z : B), S (y i) z) → ∀ (L U : Nat → Prop), (∀ (i j : Nat), i < n → j < n → L i → U j → S (y i) (y j)) → ∃ (j : Nat), (∀ (i : Nat), i < n → L i → S (y i) (b j)) ∧ ∀ (i : Nat), i < n → U i → S (b j) (y i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B : Type u_1} {S : B → B → Prop} {b : Nat → B} {n : Nat}, @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples B S b → ∀ (y : Nat → B), (∀ (i : Nat), @LT.lt Nat instLTNat i n → And (@Exists B fun (x : B) => S x (y i)) (@Exists B fun (z : B) => S (y i) z)) → ∀ (L U : Nat → Prop), (∀ (i j : Nat), @LT.lt Nat instLTNat i n → @LT.lt Nat instLTNat j n → L i → U j → S (y i) (y j)) → @Exists Nat fun (j : Nat) => And (∀ (i : Nat), @LT.lt Nat instLTNat i n → L i → S (y i) (b j)) (∀ (i : Nat), @LT.lt Nat instLTNat i n → U i → S (b j) (y i))
~~~

</details>

## S6

`Recheck.Cantor.available`　[Lean 声明与证明](../checks/Cantor.lean#L118) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序，右表由内点组成且在每一对先后项之间都有表中项。若前 n 对保持并反映先后关系，且已配的每个右项都出现在右表中，则任给左项 x，都有一个右表号码使它与 x 在这 n 对面前相合。

**范围**　若新项同旧项相等，照用原像。否则在已配项之间插入。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {b : Nat → B} {n : Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples S b → ∀ {u : Nat → A} {v : Nat → B}, Recheck.Cantor.Agrees R S u v n → (∀ (i : Nat), i < n → ∃ (j : Nat), b j = v i) → ∀ (x : A), ∃ (j : Nat), Recheck.Cantor.Fits R S u v n x (b j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {b : Nat → B} {n : Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples B S b → ∀ {u : Nat → A} {v : Nat → B}, @Recheck.Cantor.Agrees A B R S u v n → (∀ (i : Nat), @LT.lt Nat instLTNat i n → @Exists Nat fun (j : Nat) => @Eq B (b j) (v i)) → ∀ (x : A), @Exists Nat fun (j : Nat) => @Recheck.Cantor.Fits A B R S u v n x (b j)
~~~

</details>

## S7

`Recheck.Cantor.samePast`　[Lean 声明与证明](../checks/Cantor.lean#L147) · [原条 2595](../entries/09-Russell.md#2595)

遴选第 n 个号码时，只要前 n 个号码都相同，整张表的其余部分怎样填都不影响判断。

**范围**　这是把逐步构造的局部条件用于最后一列的依据。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {n : Nat} {h k : Nat → Nat}, (∀ (i : Nat), i < n → h i = k i) → ∀ (x : A) (y : B), Recheck.Cantor.Fits R S a (b ∘ h) n x y ↔ Recheck.Cantor.Fits R S a (b ∘ k) n x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {n : Nat} {h k : Nat → Nat}, (∀ (i : Nat), @LT.lt Nat instLTNat i n → @Eq Nat (h i) (k i)) → ∀ (x : A) (y : B), Iff (@Recheck.Cantor.Fits A B R S a (@Function.comp Nat Nat B b h) n x y) (@Recheck.Cantor.Fits A B R S a (@Function.comp Nat Nat B b k) n x y)
~~~

</details>

## S8

`Recheck.Cantor.makeGreedy`　[Lean 声明与证明](../checks/Cantor.lean#L152) · [原条 2595](../entries/09-Russell.md#2595)

给定两边的严格全序及左表。若右表中每一项都有前项和后项，且右侧任意两项一先一后就有表中某项介于其间，则存在逐步取右表最小合格号码的配法。

**范围**　这里只需右表在每个间隔有项且每项都有左右余地。以号码的自然顺序选第一项，尚待检查右表是否配尽。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {b : Nat → B}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → ∀ (a : Nat → A), Recheck.Cantor.Samples S b → ∃ (h : Nat → Nat), Recheck.Cantor.Greedy R S a b h
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {b : Nat → B}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → ∀ (a : Nat → A), @Recheck.Cantor.Samples B S b → @Exists (Nat → Nat) fun (h : Nat → Nat) => @Recheck.Cantor.Greedy A B R S a b h
~~~

</details>

## S9

`Recheck.Cantor.agrees`　[Lean 声明与证明](../checks/Cantor.lean#L198) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序，h 按最小合格号码逐步配对。则左表第 i 项先于第 j 项，当且仅当右表第 h(i) 项先于第 h(j) 项。

**范围**　两号码不同时，查看较晚填写的那一行。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Greedy R S a b h → ∀ (i j : Nat), R (a i) (a j) ↔ S (b (h i)) (b (h j))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Greedy A B R S a b h → ∀ (i j : Nat), Iff (R (a i) (a j)) (S (b (h i)) (b (h j)))
~~~

</details>

## S10

`Recheck.Cantor.slide`　[Lean 声明与证明](../checks/Cantor.lean#L206) · [原条 2595](../entries/09-Russell.md#2595)

设 R、S 各为严格全序，同一阶段 x 合于 y，t 合于 z。若在左边 t 不先于 x，且在右边 y 不先于 z，则 x 也合于 z。

**范围**　只比较同一批旧项。某一旧项若能把两项隔开，这种倒置便不会出现。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {n : Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → ∀ {x t : A} {y z : B}, Recheck.Cantor.Fits R S a b n x y → Recheck.Cantor.Fits R S a b n t z → ¬R t x → ¬S y z → Recheck.Cantor.Fits R S a b n x z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {n : Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → ∀ {x t : A} {y z : B}, @Recheck.Cantor.Fits A B R S a b n x y → @Recheck.Cantor.Fits A B R S a b n t z → Not (R t x) → Not (S y z) → @Recheck.Cantor.Fits A B R S a b n x z
~~~

</details>

## S11

`Recheck.Cantor.separated`　[Lean 声明与证明](../checks/Cantor.lean#L216) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序。若在同一配对阶段 x 合于 y、t 合于 z，且 x 不合于 z，那么 x 先于 t 当且仅当 y 先于 z，t 先于 x 当且仅当 z 先于 y。

**范围**　两个方向分别检验，包含同值的边界情形。这里的「早出」专指编号。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {n : Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → ∀ {x t : A} {y z : B}, Recheck.Cantor.Fits R S a b n x y → Recheck.Cantor.Fits R S a b n t z → ¬Recheck.Cantor.Fits R S a b n x z → (R x t ↔ S y z) ∧ (R t x ↔ S z y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {n : Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → ∀ {x t : A} {y z : B}, @Recheck.Cantor.Fits A B R S a b n x y → @Recheck.Cantor.Fits A B R S a b n t z → Not (@Recheck.Cantor.Fits A B R S a b n x z) → And (Iff (R x t) (S y z)) (Iff (R t x) (S z y))
~~~

</details>

## S12

`Recheck.Cantor.getsTurn`　[Lean 声明与证明](../checks/Cantor.lean#L230) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序，左表各项都有前项和后项且表中有项介于每一对先后项之间。若按最小合格号码逐步配对，且右表第 j 号以前每一项的值都已在前 n 步配到，则某一步会配到右表第 j 号的值。

**范围**　按康托尔第 506 页，在左表中取与这时空位相合的最小号码，检查直到轮到它，旧位置都不会挡路。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples R a → Recheck.Cantor.Greedy R S a b h → ∀ (n j : Nat), (∀ (k : Nat), k < j → ∃ (i : Nat), i < n ∧ b (h i) = b k) → ∃ (i : Nat), b (h i) = b j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples A R a → @Recheck.Cantor.Greedy A B R S a b h → ∀ (n j : Nat), (∀ (k : Nat), @LT.lt Nat instLTNat k j → @Exists Nat fun (i : Nat) => And (@LT.lt Nat instLTNat i n) (@Eq B (b (h i)) (b k))) → @Exists Nat fun (i : Nat) => @Eq B (b (h i)) (b j)
~~~

</details>

## S13

`Recheck.Cantor.covers`　[Lean 声明与证明](../checks/Cantor.lean#L262) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序，左表所列均为内点，每一对先后项之间都有左表所列的一项。若按右表最小合格号码逐次配入，则右表每个位置上的值都在配成的列中出现。

**范围**　此处列满是按值说。若列举无重号，即得到康托尔的号码置换。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples R a → Recheck.Cantor.Greedy R S a b h → ∀ (j : Nat), ∃ (i : Nat), b (h i) = b j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples A R a → @Recheck.Cantor.Greedy A B R S a b h → ∀ (j : Nat), @Exists Nat fun (i : Nat) => @Eq B (b (h i)) (b j)
~~~

</details>

## S14

`Recheck.Cantor.permutation`　[Lean 声明与证明](../checks/Cantor.lean#L280) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序，左表只列内点，每一对先后项之间都有左表所列的一项。若两表各自无重复且 h 逐次取右表最小合格号码，则 h 是自然数到自然数的双射。

**范围**　保序使左表不同值不会用到相同的号。满射另用第 506 页的归纳。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples R a → Recheck.Cantor.Greedy R S a b h → PhilosophyLean.Russell.Book.Infinite.Inj a → PhilosophyLean.Russell.Book.Infinite.Inj b → PhilosophyLean.Russell.Book.Infinite.Inj h ∧ PhilosophyLean.Russell.Book.Infinite.Onto h
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples A R a → @Recheck.Cantor.Greedy A B R S a b h → @PhilosophyLean.Russell.Book.Infinite.Inj Nat A a → @PhilosophyLean.Russell.Book.Infinite.Inj Nat B b → And (@PhilosophyLean.Russell.Book.Infinite.Inj Nat Nat h) (@PhilosophyLean.Russell.Book.Infinite.Onto Nat Nat h)
~~~

</details>

## S15

`Recheck.Cantor.deterministic`　[Lean 声明与证明](../checks/Cantor.lean#L299) · [原条 2595](../entries/09-Russell.md#2595)

对于固定的两边次序和两张列举表，若 h 和 k 都逐步按规则取最小可用号码，那么 h 与 k 是同一个函数。

**范围**　这规定了选取的方式。改动列举后所得同序配法可以随之改变。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h k : Nat → Nat}, Recheck.Cantor.Greedy R S a b h → Recheck.Cantor.Greedy R S a b k → h = k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h k : Nat → Nat}, @Recheck.Cantor.Greedy A B R S a b h → @Recheck.Cantor.Greedy A B R S a b k → @Eq (Nat → Nat) h k
~~~

</details>

## S16

`Recheck.Cantor.reindex`　[Lean 声明与证明](../checks/Cantor.lean#L312) · [原条 2595](../entries/09-Russell.md#2595)

设两边是严格全序，两表各只列内点，且每侧每一对先后项之间都有该侧表中项。若 h 逐步取合格的最小号码，则按 h 改写后的右表仍只列内点，且右侧每一对先后项之间都有改写后的表中项。

**范围**　用到配尽，单有保序不能保证这一步。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples R a → Recheck.Cantor.Samples S b → Recheck.Cantor.Greedy R S a b h → Recheck.Cantor.Samples S (b ∘ h)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {h : Nat → Nat}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples A R a → @Recheck.Cantor.Samples B S b → @Recheck.Cantor.Greedy A B R S a b h → @Recheck.Cantor.Samples B S (@Function.comp Nat Nat B b h)
~~~

</details>

## S17

`Recheck.Cantor.test`　[Lean 声明与证明](../checks/Cantor.lean#L321) · [原条 2595](../entries/09-Russell.md#2595)

在严格全序中，设表 a 的各项都是内点且任意两先后项之间都有表中项。则 x 先于 y 当且仅当表上有一项先于 y 却不先于 x。

**范围**　表中不必直接列出这两个点，首末两项也不例外。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {a : Nat → A}, PhilosophyLean.Russell.Book.Serial R → Recheck.Cantor.Samples R a → ∀ (x y : A), R x y ↔ ∃ (i : Nat), R (a i) y ∧ ¬R (a i) x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {a : Nat → A}, @PhilosophyLean.Russell.Book.Serial A R → @Recheck.Cantor.Samples A R a → ∀ (x y : A), Iff (R x y) (@Exists Nat fun (i : Nat) => And (R (a i) y) (Not (R (a i) x)))
~~~

</details>

## S18

`Recheck.Cantor.compare`　[Lean 声明与证明](../checks/Cantor.lean#L331) · [原条 2595](../entries/09-Russell.md#2595)

设两边都是严格全序，两表各只列内点，且在每一对先后项之间都有表中项。若 x 与 y、z 与 w 各自有相同的前方表项编号，则 x 先于 z 当且仅当 y 先于 w。

**范围**　这里先假定对应点有着落，下条才用完备性使它落在给定的序列内。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples R a → Recheck.Cantor.Samples S b → ∀ {x z : A} {y w : B}, Recheck.Cantor.Position R S a b x y → Recheck.Cantor.Position R S a b z w → (R x z ↔ S y w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples A R a → @Recheck.Cantor.Samples B S b → ∀ {x z : A} {y w : B}, @Recheck.Cantor.Position A B R S a b x y → @Recheck.Cantor.Position A B R S a b z w → Iff (R x z) (S y w)
~~~

</details>

## S19

`Recheck.Cantor.extendOne`　[Lean 声明与证明](../checks/Cantor.lean#L338) · [原条 2595](../entries/09-Russell.md#2595)

若左边成严格全序，左表所列均为内点且任意两先后项之间都有表中项，右侧每个子类都有边界，两表各编号间的先后双向相符，则任给左项 x 都存在右项 y，使左表先于 x 的编号恰是右表先于 y 的编号。

**范围**　左边表项可以空，也可全取。用稠密性保证对严格以前的判定不会把其中最后一项误删。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B}, PhilosophyLean.Russell.Book.Serial R → Recheck.Cantor.Samples R a → PhilosophyLean.Russell.Book.Infinite.Complete S → (∀ (i j : Nat), R (a i) (a j) ↔ S (b i) (b j)) → ∀ (x : A), ∃ (y : B), Recheck.Cantor.Position R S a b x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B}, @PhilosophyLean.Russell.Book.Serial A R → @Recheck.Cantor.Samples A R a → @PhilosophyLean.Russell.Book.Infinite.Complete B S → (∀ (i j : Nat), Iff (R (a i) (a j)) (S (b i) (b j))) → ∀ (x : A), @Exists B fun (y : B) => @Recheck.Cantor.Position A B R S a b x y
~~~

</details>

## S20

`Recheck.Cantor.only`　[Lean 声明与证明](../checks/Cantor.lean#L353) · [原条 2595](../entries/09-Russell.md#2595)

设右侧为严格全序，右表 b 每项有前项和后项，且每一对先后项之间都有表中项。若左表中先于 x 的那些编号，既恰是右表中先于 y 的编号，又恰是右表中先于 z 的编号，则 y 等于 z。

**范围**　两个右点若不同，夹在它们之间的表项会暴露分歧。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {x : A} {y z : B}, PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples S b → Recheck.Cantor.Position R S a b x y → Recheck.Cantor.Position R S a b x z → y = z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B} {x : A} {y z : B}, @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples B S b → @Recheck.Cantor.Position A B R S a b x y → @Recheck.Cantor.Position A B R S a b x z → @Eq B y z
~~~

</details>

## S21

`Recheck.Cantor.extend`　[Lean 声明与证明](../checks/Cantor.lean#L364) · [原条 2595](../entries/09-Russell.md#2595)

设两个严格全序中每个子类都有边界，两表各只列内点且在各自任意两先后项间都有表中项。若任意两个编号在两表的先后双向相符，则有一个保持并反映次序的双射把左表每项送到右表同号项，任意两个这样的映射相等。

**范围**　先分别证明任一点的像和原像存在，再由位置唯一性得单值与满射。唯一性相对于指定的两张表。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → Recheck.Cantor.Samples R a → Recheck.Cantor.Samples S b → PhilosophyLean.Russell.Book.Infinite.Complete R → PhilosophyLean.Russell.Book.Infinite.Complete S → (∀ (i j : Nat), R (a i) (a j) ↔ S (b i) (b j)) → ∃ (k : PhilosophyLean.Russell.Book.Correlator R S), (∀ (n : Nat), k.map (a n) = b n) ∧ ∀ (d : PhilosophyLean.Russell.Book.Correlator R S), (∀ (n : Nat), d.map (a n) = b n) → d.map = k.map
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop} {a : Nat → A} {b : Nat → B}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @Recheck.Cantor.Samples A R a → @Recheck.Cantor.Samples B S b → @PhilosophyLean.Russell.Book.Infinite.Complete A R → @PhilosophyLean.Russell.Book.Infinite.Complete B S → (∀ (i j : Nat), Iff (R (a i) (a j)) (S (b i) (b j))) → @Exists (@PhilosophyLean.Russell.Book.Correlator A B R S) fun (k : @PhilosophyLean.Russell.Book.Correlator A B R S) => And (∀ (n : Nat), @Eq B (@PhilosophyLean.Russell.Book.Correlator.map A B R S k (a n)) (b n)) (∀ (d : @PhilosophyLean.Russell.Book.Correlator A B R S), (∀ (n : Nat), @Eq B (@PhilosophyLean.Russell.Book.Correlator.map A B R S d (a n)) (b n)) → @Eq (A → B) (@PhilosophyLean.Russell.Book.Correlator.map A B R S d) (@PhilosophyLean.Russell.Book.Correlator.map A B R S k))
~~~

</details>

## S22

`Recheck.Cantor.allSimilar`　[Lean 声明与证明](../checks/Cantor.lean#L387) · [原条 2595](../entries/09-Russell.md#2595)

任意两个按第 104 页定义连续的严格全序都有保持且反映先后的双射。

**范围**　补足「所有这类序列相似」。用到可列中介类和每一子类都有边界，包含空类、全类。指明顺序关系，没有要求两个载集来自同一类型层级。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Serial S → PhilosophyLean.Russell.Book.Infinite.Cantorian R → PhilosophyLean.Russell.Book.Infinite.Cantorian S → Nonempty (PhilosophyLean.Russell.Book.Correlator R S)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Serial B S → @PhilosophyLean.Russell.Book.Infinite.Cantorian A R → @PhilosophyLean.Russell.Book.Infinite.Cantorian B S → Nonempty (@PhilosophyLean.Russell.Book.Correlator A B R S)
~~~

</details>

## S23

`Recheck.Cantor.asCuts`　[Lean 声明与证明](../checks/Cantor.lean#L397) · [原条 2591](../entries/09-Russell.md#2591)

具有第 104 页两条件的任一严格全序都与本项目的全部有理下段同序。

**范围**　这里包括空段和全段。去掉它们后另说。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Infinite.Cantorian R → Nonempty (PhilosophyLean.Russell.Book.Correlator R PhilosophyLean.Russell.Book.Infinite.before)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Infinite.Cantorian A R → Nonempty (@PhilosophyLean.Russell.Book.Correlator A (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) R PhilosophyLean.Russell.Book.Infinite.before)
~~~

</details>

## S24

`Recheck.Cantor.transfer`　[Lean 声明与证明](../checks/Cantor.lean#L401) · [原条 2591](../entries/09-Russell.md#2591)

完备性和可列中介类随同序配对一起传过去。

**范围**　将每个待取界的子类拉回原域。中介类则沿配对直接送过去。

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop}, PhilosophyLean.Russell.Book.Correlator R S → PhilosophyLean.Russell.Book.Infinite.Cantorian R → PhilosophyLean.Russell.Book.Infinite.Cantorian S
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} {R : A → A → Prop} {S : B → B → Prop}, @PhilosophyLean.Russell.Book.Correlator A B R S → @PhilosophyLean.Russell.Book.Infinite.Cantorian A R → @PhilosophyLean.Russell.Book.Infinite.Cantorian B S
~~~

</details>

## S25

`Recheck.Cantor.exactly`　[Lean 声明与证明](../checks/Cantor.lean#L427) · [原条 2595](../entries/09-Russell.md#2595)

罗素此处的连续性连同成序，恰好从全部有理下段中刻画出一个序型。

**范围**　卷三 \*275·32 的一项重构。代表序使用正比，含首末两端。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R ∧ PhilosophyLean.Russell.Book.Infinite.Cantorian R ↔ Nonempty (PhilosophyLean.Russell.Book.Correlator R PhilosophyLean.Russell.Book.Infinite.before)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, Iff (And (@PhilosophyLean.Russell.Book.Serial A R) (@PhilosophyLean.Russell.Book.Infinite.Cantorian A R)) (Nonempty (@PhilosophyLean.Russell.Book.Correlator A (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) R PhilosophyLean.Russell.Book.Infinite.before))
~~~

</details>

## S26

`Recheck.Cantor.ends`　[Lean 声明与证明](../checks/Cantor.lean#L432) · [原条 2591](../entries/09-Russell.md#2591)

若严格全序中每个子类都有边界，则存在没有前项的首项，也存在没有后项的末项。

**范围**　空类要求首项，全类要求末项。普通无界实直线不满足这个条件。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → PhilosophyLean.Russell.Book.Infinite.Complete R → (∃ (x : A), ∀ (y : A), ¬R y x) ∧ ∃ (x : A), ∀ (y : A), ¬R x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → @PhilosophyLean.Russell.Book.Infinite.Complete A R → And (@Exists A fun (x : A) => ∀ (y : A), Not (R y x)) (@Exists A fun (x : A) => ∀ (y : A), Not (R x y))
~~~

</details>

## S27

`Recheck.Cantor.endpointTest`　[Lean 声明与证明](../checks/Cantor.lean#L440) · [原条 2586](../entries/09-Russell.md#2586)

在严格全序里，对全体子类要求有界点，恰是对非空有界子类作要求再加上两端。

**范围**　给定良序总能为有上界的子类取界。全称读法还要检查两个端点。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (PhilosophyLean.Russell.Book.Infinite.Complete R ↔ PhilosophyLean.Russell.Book.Oscillation.BoundedComplete R ∧ (∃ (x : A), ∀ (y : A), ¬R y x) ∧ ∃ (x : A), ∀ (y : A), ¬R x y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → Iff (@PhilosophyLean.Russell.Book.Infinite.Complete A R) (And (@PhilosophyLean.Russell.Book.Oscillation.BoundedComplete A R) (And (@Exists A fun (x : A) => ∀ (y : A), Not (R y x)) (@Exists A fun (x : A) => ∀ (y : A), Not (R x y))))
~~~

</details>

## S28

`Recheck.Cantor.top`　[Lean 声明与证明](../checks/Cantor.lean#L451) · [原条 2586](../entries/09-Russell.md#2586)

设 R 是良序。所有子类都有边界，当且仅当有一项在 R 中没有后项。

**范围**　有末项已经保证非空。原书第 101 页宽说的良序需保留这一条件或改为只问有界子类。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.WellOrdered R → (PhilosophyLean.Russell.Book.Infinite.Complete R ↔ ∃ (x : A), ∀ (y : A), ¬R x y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.WellOrdered A R → Iff (@PhilosophyLean.Russell.Book.Infinite.Complete A R) (@Exists A fun (x : A) => ∀ (y : A), Not (R x y))
~~~

</details>

## S29

`Recheck.Cantor.empty`　[Lean 声明与证明](../checks/Cantor.lean#L457) · [原条 2583](../entries/09-Russell.md#2583)

若 R 是严格全序且每项都属于它的关系场，则 x 满足空类的上极限判准，当且仅当 x 没有前项。

**范围**　对偶地末项是空类的下极限。这里保留第 98 页的场条件。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → ∀ (x : A), PhilosophyLean.Russell.Book.Infinite.upper R (fun (x : A) => False) x ↔ ∀ (y : A), ¬R y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → ∀ (x : A), Iff (@PhilosophyLean.Russell.Book.Infinite.upper A R (fun (x : A) => False) x) (∀ (y : A), Not (R y x))
~~~

</details>

## S30

`Recheck.Cantor.edges`　[Lean 声明与证明](../checks/Cantor.lean#L464) · [原条 2583](../entries/09-Russell.md#2583)

两项良序的首项是全体的上极限点，末项是全体的下极限点。

**范围**　见证子类两次均为空。若排除空类，须两端同时改。

~~~text
let R := PhilosophyLean.Russell.Book.Infinite.finOrder 2; PhilosophyLean.Russell.Book.WellOrdered R ∧ PhilosophyLean.Russell.Book.Infinite.derived R (fun (x : Fin 2) => True) 0 ∧ PhilosophyLean.Russell.Book.Infinite.derived (PhilosophyLean.Russell.Book.Kinds.rev R) (fun (x : Fin 2) => True) 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let R := PhilosophyLean.Russell.Book.Infinite.finOrder 2; And (@PhilosophyLean.Russell.Book.WellOrdered (Fin 2) R) (And (@PhilosophyLean.Russell.Book.Infinite.derived (Fin 2) R (fun (x : Fin 2) => True) 0) (@PhilosophyLean.Russell.Book.Infinite.derived (Fin 2) (@PhilosophyLean.Russell.Book.Kinds.rev (Fin 2) (Fin 2) R) (fun (x : Fin 2) => True) 1))
~~~

</details>

## S31

`Recheck.Cantor.witness`　[Lean 声明与证明](../checks/Cantor.lean#L483) · [原条 2583](../entries/09-Russell.md#2583)

设 R 是严格全序，每项都在它的关系场内。给定子类 D 和点 x，有非空见证的上极限点判准成立，当且仅当 x 通过 D 的原上极限点判准且确有前项。

**范围**　区分无前项与有前项却没有紧邻前项。换为逆序可判断下极限点。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → ∀ (D : A → Prop) (x : A), Recheck.Cantor.Actual R D x ↔ PhilosophyLean.Russell.Book.Infinite.derived R D x ∧ ∃ (y : A), R y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → ∀ (D : A → Prop) (x : A), Iff (@Recheck.Cantor.Actual A R D x) (And (@PhilosophyLean.Russell.Book.Infinite.derived A R D x) (@Exists A fun (y : A) => R y x))
~~~

</details>

## S32

`Recheck.Cantor.noLower`　[Lean 声明与证明](../checks/Cantor.lean#L493) · [原条 2583](../entries/09-Russell.md#2583)

若 R 是良序且每项都属于它的关系场，则在全域中没有一点是由非空子类见证的下极限点。

**范围**　第 100 页文句若照这个约定读，那一页用数列首项作上极限点的地方也须修改。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.WellOrdered R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → ∀ (x : A), ¬Recheck.Cantor.Actual (PhilosophyLean.Russell.Book.Kinds.rev R) (fun (x : A) => True) x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.WellOrdered A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → ∀ (x : A), Not (@Recheck.Cantor.Actual A (@PhilosophyLean.Russell.Book.Kinds.rev A A R) (fun (x : A) => True) x)
~~~

</details>

## S33

`Recheck.Cantor.agreesWithLimit`　[Lean 声明与证明](../checks/Cantor.lean#L503) · [原条 2589](../entries/09-Russell.md#2589)

设 R 是严格全序，每项都在它的关系场内，a 是一条严格上升列。任给 x，该列依康托尔的判准以 x 为极限，当且仅当它的值域依罗素的判准以 x 为上极限。

**范围**　以任意早于 x 的 y 为准，须给一个号码，从该号起的每一项都越过 y。下行列照逆序读。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {a : Nat → A}, PhilosophyLean.Russell.Book.Serial R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → PhilosophyLean.Russell.Book.Infinite.Ascends R a → ∀ (x : A), Recheck.Cantor.Limit R a x ↔ PhilosophyLean.Russell.Book.Infinite.upper R (PhilosophyLean.Russell.Book.Infinite.values a) x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {a : Nat → A}, @PhilosophyLean.Russell.Book.Serial A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → @PhilosophyLean.Russell.Book.Infinite.Ascends A R a → ∀ (x : A), Iff (@Recheck.Cantor.Limit A R a x) (@PhilosophyLean.Russell.Book.Infinite.upper A R (@PhilosophyLean.Russell.Book.Infinite.values A a) x)
~~~

</details>

## S34

`Recheck.Cantor.notLeast`　[Lean 声明与证明](../checks/Cantor.lean#L524) · [原条 2595](../entries/09-Russell.md#2595)

可以在一列和前后拼接的两列上各取一张无重复的表，使各自任意两先后项之间都有表中项。给左表逐项配上右表号码，虽每一步都与先前各对的两个方向的比较相合，仍可能把右边的后一整列漏掉。

**范围**　以正比为左表，把右表取作前后两份正比，始终只填第一份。两张表仍无端点且在开间隔内都有项。

~~~text
∃ (a : Nat → PhilosophyLean.Russell.Book.Expansion.Point), ∃ (b : Nat → PhilosophyLean.Russell.Book.Expansion.Point ⊕ PhilosophyLean.Russell.Book.Expansion.Point), ∃ (h : Nat → Nat), Recheck.Cantor.Samples PhilosophyLean.Russell.Book.Expansion.lt a ∧ Recheck.Cantor.Samples (PhilosophyLean.Russell.Book.Likeness.join True PhilosophyLean.Russell.Book.Expansion.lt PhilosophyLean.Russell.Book.Expansion.lt) b ∧ PhilosophyLean.Russell.Book.Infinite.Inj a ∧ PhilosophyLean.Russell.Book.Infinite.Inj b ∧ (∀ (n : Nat), Recheck.Cantor.Fits PhilosophyLean.Russell.Book.Expansion.lt (PhilosophyLean.Russell.Book.Likeness.join True PhilosophyLean.Russell.Book.Expansion.lt PhilosophyLean.Russell.Book.Expansion.lt) a (b ∘ h) n (a n) (b (h n))) ∧ ∀ (z : PhilosophyLean.Russell.Book.Expansion.Point), ¬∃ (n : Nat), b (h n) = Sum.inr z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → PhilosophyLean.Russell.Book.Expansion.Point) fun (a : Nat → PhilosophyLean.Russell.Book.Expansion.Point) => @Exists (Nat → Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) fun (b : Nat → Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) => @Exists (Nat → Nat) fun (h : Nat → Nat) => And (@Recheck.Cantor.Samples PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt a) (And (@Recheck.Cantor.Samples (Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) (@PhilosophyLean.Russell.Book.Likeness.join PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point True PhilosophyLean.Russell.Book.Expansion.lt PhilosophyLean.Russell.Book.Expansion.lt) b) (And (@PhilosophyLean.Russell.Book.Infinite.Inj Nat PhilosophyLean.Russell.Book.Expansion.Point a) (And (@PhilosophyLean.Russell.Book.Infinite.Inj Nat (Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) b) (And (∀ (n : Nat), @Recheck.Cantor.Fits PhilosophyLean.Russell.Book.Expansion.Point (Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) PhilosophyLean.Russell.Book.Expansion.lt (@PhilosophyLean.Russell.Book.Likeness.join PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point True PhilosophyLean.Russell.Book.Expansion.lt PhilosophyLean.Russell.Book.Expansion.lt) a (@Function.comp Nat Nat (Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) b h) n (a n) (b (h n))) (∀ (z : PhilosophyLean.Russell.Book.Expansion.Point), Not (@Exists Nat fun (n : Nat) => @Eq (Sum PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point) (b (h n)) (@Sum.inr PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.Point z)))))))
~~~

</details>

## S35

`Recheck.Cantor.principal`　[Lean 声明与证明](../checks/Cantor.lean#L594) · [原条 2589](../entries/09-Russell.md#2589)

有序列中每一点都在关系的域内时，康托尔一阶基本列所定的主元素就是罗素所用的进列极限。

**范围**　只检查上行，逆序调用即为下行。量词中的号码从零起。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → ∀ (x : A), Recheck.Cantor.Principal R x ↔ PhilosophyLean.Russell.Book.Infinite.SeqLimit R x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → ∀ (x : A), Iff (@Recheck.Cantor.Principal A R x) (@PhilosophyLean.Russell.Book.Infinite.SeqLimit A R x)
~~~

</details>

## S36

`Recheck.Cantor.closure`　[Lean 声明与证明](../checks/Cantor.lean#L600) · [原条 2589](../entries/09-Russell.md#2589)

若 R 是严格全序且每项都属于关系场，则每一条上升的一阶基本列都有极限元素，当且仅当进列的单侧封闭条件成立。

**范围**　前后都从列本身取极限，未把它嵌入一个更大的有序集合。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → (Recheck.Cantor.AllLimits R ↔ PhilosophyLean.Russell.Book.Infinite.ClosedSide R)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → Iff (@Recheck.Cantor.AllLimits A R) (@PhilosophyLean.Russell.Book.Infinite.ClosedSide A R)
~~~

</details>

## S37

`Recheck.Cantor.perfectMatch`　[Lean 声明与证明](../checks/Cantor.lean#L611) · [原条 2595](../entries/09-Russell.md#2595)

若 R 是严格全序，且每一项都在它的关系场内，按 1895 年的两侧条件取得的完美性 Perfect1895 与按进列和退列所定的完美性 Perfect 等价。

**范围**　上行或下行有一边逼近即可。封闭则要逐边对所有这样的基本列检查。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (∀ (x : A), PhilosophyLean.Russell.Book.inField R x) → (Recheck.Cantor.Perfect1895 R ↔ PhilosophyLean.Russell.Book.Infinite.Perfect R)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → (∀ (x : A), @PhilosophyLean.Russell.Book.inField A R x) → Iff (@Recheck.Cantor.Perfect1895 A R) (@PhilosophyLean.Russell.Book.Infinite.Perfect A R)
~~~

</details>

## S38

`Recheck.Cantor.sectionEleven`　[Lean 声明与证明](../checks/Cantor.lean#L618) · [原条 2595](../entries/09-Russell.md#2595)

对于严格全序，康托尔第 511 页的完美性和可列中介类合在一起，等价于和全部正比下段同序。

**范围**　第 104 页两种读法之间的等价由正文 cantorTest 给出。这里从德文极限元素的条件接上去，再做序型刻画。

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, PhilosophyLean.Russell.Book.Serial R → (Recheck.Cantor.Perfect1895 R ∧ PhilosophyLean.Russell.Book.Infinite.CountedMedian R ↔ Nonempty (PhilosophyLean.Russell.Book.Correlator R PhilosophyLean.Russell.Book.Infinite.before))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop}, @PhilosophyLean.Russell.Book.Serial A R → Iff (And (@Recheck.Cantor.Perfect1895 A R) (@PhilosophyLean.Russell.Book.Infinite.CountedMedian A R)) (Nonempty (@PhilosophyLean.Russell.Book.Correlator A (@PhilosophyLean.Russell.Book.Expansion.Cut PhilosophyLean.Russell.Book.Expansion.Point PhilosophyLean.Russell.Book.Expansion.lt) R PhilosophyLean.Russell.Book.Infinite.before))
~~~

</details>

## S39

`Recheck.Cantor.earlier`　[Lean 声明与证明](../checks/Cantor.lean#L631) · [原条 2573](../entries/09-Russell.md#2573)

第七章的三个条件再给候选项在关系场中，便能推出第十章的极小后项条件，只须没有双向的边。

**范围**　若 F 中有一项在场，候选项自然在场。另有反例检查空情形。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F : A → Prop} {z : A}, (∀ (x y : A), R x y → ¬R y x) → PhilosophyLean.Russell.Book.inField R z → PhilosophyLean.Russell.Book.Expansion.upperLimit R F z → PhilosophyLean.Russell.Book.Infinite.upper R F z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F : A → Prop} {z : A}, (∀ (x y : A), R x y → Not (R y x)) → @PhilosophyLean.Russell.Book.inField A R z → @PhilosophyLean.Russell.Book.Expansion.upperLimit A R F z → @PhilosophyLean.Russell.Book.Infinite.upper A R F z
~~~

</details>

## S40

`Recheck.Cantor.later`　[Lean 声明与证明](../checks/Cantor.lean#L639) · [原条 2573](../entries/09-Russell.md#2573)

假定排中律，且 z 前任意两个相异的项可比。若 F 无末项，z 又是它的极小后项，则 z 是 F 的上极限。

**范围**　用排中律找出那一个被选中而在 x 以后的项。z 以后的分支怎样伸展不影响结论。

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F : A → Prop} {z : A}, (∀ (p : Prop), p ∨ ¬p) → (∀ (x y : A), R x z → R y z → x ≠ y → R x y ∨ R y x) → PhilosophyLean.Russell.Book.Infinite.upper R F z → PhilosophyLean.Russell.Book.Expansion.upperLimit R F z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {R : A → A → Prop} {F : A → Prop} {z : A}, (∀ (p : Prop), Or p (Not p)) → (∀ (x y : A), R x z → R y z → @Ne A x y → Or (R x y) (R y x)) → @PhilosophyLean.Russell.Book.Infinite.upper A R F z → @PhilosophyLean.Russell.Book.Expansion.upperLimit A R F z
~~~

</details>

## S41

`Recheck.Cantor.isolated`　[Lean 声明与证明](../checks/Cantor.lean#L655) · [原条 2573](../entries/09-Russell.md#2573)

在只有一个孤立点的底域，空类以它为第七章字面三条件的上极限，却没有第十章意义的上极限。

**范围**　底域取一个点而关系没有任何一对。若「项」已限于场内，这个例子就不适用。

~~~text
let E := fun (x x : Unit) => False; let P := fun (x : Unit) => False; PhilosophyLean.Russell.Book.Serial E ∧ PhilosophyLean.Russell.Book.Expansion.upperLimit E P () ∧ ¬PhilosophyLean.Russell.Book.Infinite.upper E P ()
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let E := fun (x x : Unit) => False; let P := fun (x : Unit) => False; And (@PhilosophyLean.Russell.Book.Serial Unit E) (And (@PhilosophyLean.Russell.Book.Expansion.upperLimit Unit E P Unit.unit) (Not (@PhilosophyLean.Russell.Book.Infinite.upper Unit E P Unit.unit)))
~~~

</details>

## S42

`Recheck.Cantor.branched`　[Lean 声明与证明](../checks/Cantor.lean#L680) · [原条 2573](../entries/09-Russell.md#2573)

一列自然数同另一点各自早于顶点。关系传递、无自环，各项都在场。

**范围**　第十章允许用这样的偏序，另一个点同自然数之间不加边。

~~~text
(∀ (x : Recheck.Cantor.Branch), ¬Recheck.Cantor.joins x x) ∧ (∀ (x y z : Recheck.Cantor.Branch), Recheck.Cantor.joins x y → Recheck.Cantor.joins y z → Recheck.Cantor.joins x z) ∧ (∀ (x : Recheck.Cantor.Branch), PhilosophyLean.Russell.Book.inField Recheck.Cantor.joins x) ∧ ∃ (x : Recheck.Cantor.Branch), Recheck.Cantor.trunk x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x : Recheck.Cantor.Branch), Not (Recheck.Cantor.joins x x)) (And (∀ (x y z : Recheck.Cantor.Branch), Recheck.Cantor.joins x y → Recheck.Cantor.joins y z → Recheck.Cantor.joins x z) (And (∀ (x : Recheck.Cantor.Branch), @PhilosophyLean.Russell.Book.inField Recheck.Cantor.Branch Recheck.Cantor.joins x) (@Exists Recheck.Cantor.Branch fun (x : Recheck.Cantor.Branch) => Recheck.Cantor.trunk x)))
~~~

</details>

## S43

`Recheck.Cantor.fork`　[Lean 声明与证明](../checks/Cantor.lean#L693) · [原条 2573](../entries/09-Russell.md#2573)

顶点是自然数这部分的唯一极小共同后项，却不合第七章的逼近条件。

**范围**　旁支上的那一点也早于顶点，却不早于任何自然数。这次排除了空类和孤立项两种解释。

~~~text
(∀ (x : Recheck.Cantor.Branch), PhilosophyLean.Russell.Book.Infinite.upper Recheck.Cantor.joins Recheck.Cantor.trunk x ↔ x = Recheck.Cantor.Branch.cap) ∧ ¬PhilosophyLean.Russell.Book.Expansion.upperLimit Recheck.Cantor.joins Recheck.Cantor.trunk Recheck.Cantor.Branch.cap
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x : Recheck.Cantor.Branch), Iff (@PhilosophyLean.Russell.Book.Infinite.upper Recheck.Cantor.Branch Recheck.Cantor.joins Recheck.Cantor.trunk x) (@Eq Recheck.Cantor.Branch x Recheck.Cantor.Branch.cap)) (Not (@PhilosophyLean.Russell.Book.Expansion.upperLimit Recheck.Cantor.Branch Recheck.Cantor.joins Recheck.Cantor.trunk Recheck.Cantor.Branch.cap))
~~~

</details>
