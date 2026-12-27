# 维勒曼的交往条件与韦瑟森的决策表　·　Inquiry

[校记与原典位置](../Inquiry.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Inquiry.lean)

## S1

`Recheck.Inquiry.Scope.localUse`　[Lean 声明与证明](../checks/Inquiry.lean#L23)

当发言地点和所谈的地点相同时，两条规则在任意地点、任意语言上的判定函数相等。身在 Podunk 谈 Quintopino 的西班牙语时，standing 成立，inForceAt 不成立。

**范围**　说话处所与所谈地点分列，判断沿用两处各有一种当地语言的例子。

~~~text
Recheck.Inquiry.Scope.here Recheck.Inquiry.Scope.standing = Recheck.Inquiry.Scope.here PhilosophyLean.Velleman.AristotleInBali.inForceAt ∧ Recheck.Inquiry.Scope.standing PhilosophyLean.Velleman.AristotleInBali.Place.podunk PhilosophyLean.Velleman.AristotleInBali.Place.quintopino PhilosophyLean.Velleman.AristotleInBali.Language.spanish ∧ ¬PhilosophyLean.Velleman.AristotleInBali.inForceAt PhilosophyLean.Velleman.AristotleInBali.Place.podunk PhilosophyLean.Velleman.AristotleInBali.Place.quintopino PhilosophyLean.Velleman.AristotleInBali.Language.spanish
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq (PhilosophyLean.Velleman.AristotleInBali.Place → PhilosophyLean.Velleman.AristotleInBali.Language → Prop) (Recheck.Inquiry.Scope.here Recheck.Inquiry.Scope.standing) (Recheck.Inquiry.Scope.here PhilosophyLean.Velleman.AristotleInBali.inForceAt)) (And (Recheck.Inquiry.Scope.standing PhilosophyLean.Velleman.AristotleInBali.Place.podunk PhilosophyLean.Velleman.AristotleInBali.Place.quintopino PhilosophyLean.Velleman.AristotleInBali.Language.spanish) (Not (PhilosophyLean.Velleman.AristotleInBali.inForceAt PhilosophyLean.Velleman.AristotleInBali.Place.podunk PhilosophyLean.Velleman.AristotleInBali.Place.quintopino PhilosophyLean.Velleman.AristotleInBali.Language.spanish)))
~~~

</details>

## S2

`Recheck.Inquiry.Translation.back`　[Lean 声明与证明](../checks/Inquiry.lean#L42)

若两套图式都能读回自己的行动，且甲的每种表现乙也能作出，那么只要往返两译各按接收者的读法进行，甲方任一行动经乙再回到甲都还原。

**范围**　只要求甲方的表现范围包含于乙方的表现范围。

~~~text
∀ {A B S : Type} (s : PhilosophyLean.Velleman.Schema A S) (t : PhilosophyLean.Velleman.Schema B S), PhilosophyLean.Velleman.Coordinated s → PhilosophyLean.Velleman.Coordinated t → (∀ (a : A), ∃ (b : B), t.perform b = s.perform a) → ∀ (f : A → B) (g : B → A), PhilosophyLean.Velleman.Doables.readsAcross s t f → PhilosophyLean.Velleman.Doables.readsAcross t s g → ∀ (a : A), g (f a) = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B S : Type} (s : PhilosophyLean.Velleman.Schema A S) (t : PhilosophyLean.Velleman.Schema B S), @PhilosophyLean.Velleman.Coordinated A S s → @PhilosophyLean.Velleman.Coordinated B S t → (∀ (a : A), @Exists B fun (b : B) => @Eq S (@PhilosophyLean.Velleman.Schema.perform B S t b) (@PhilosophyLean.Velleman.Schema.perform A S s a)) → ∀ (f : A → B) (g : B → A), @PhilosophyLean.Velleman.Doables.readsAcross A B S s t f → @PhilosophyLean.Velleman.Doables.readsAcross B A S t s g → ∀ (a : A), @Eq A (g (f a)) a
~~~

</details>

## S3

`Recheck.Inquiry.Translation.both`　[Lean 声明与证明](../checks/Inquiry.lean#L52)

若双方都能读回自己的行动，各自能作出的表现范围相同，则任取依对方解读而得的两向翻译，双方任一行动往返后都能还原。

**范围**　表现范围相同使前一方向的条件也能反过来使用。

~~~text
∀ {A B S : Type} (s : PhilosophyLean.Velleman.Schema A S) (t : PhilosophyLean.Velleman.Schema B S), PhilosophyLean.Velleman.Coordinated s → PhilosophyLean.Velleman.Coordinated t → (∀ (z : S), (∃ (a : A), s.perform a = z) ↔ ∃ (b : B), t.perform b = z) → ∀ (f : A → B) (g : B → A), PhilosophyLean.Velleman.Doables.readsAcross s t f → PhilosophyLean.Velleman.Doables.readsAcross t s g → (∀ (a : A), g (f a) = a) ∧ ∀ (b : B), f (g b) = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B S : Type} (s : PhilosophyLean.Velleman.Schema A S) (t : PhilosophyLean.Velleman.Schema B S), @PhilosophyLean.Velleman.Coordinated A S s → @PhilosophyLean.Velleman.Coordinated B S t → (∀ (z : S), Iff (@Exists A fun (a : A) => @Eq S (@PhilosophyLean.Velleman.Schema.perform A S s a) z) (@Exists B fun (b : B) => @Eq S (@PhilosophyLean.Velleman.Schema.perform B S t b) z)) → ∀ (f : A → B) (g : B → A), @PhilosophyLean.Velleman.Doables.readsAcross A B S s t f → @PhilosophyLean.Velleman.Doables.readsAcross B A S t s g → And (∀ (a : A), @Eq A (g (f a)) a) (∀ (b : B), @Eq B (f (g b)) b)
~~~

</details>

## S4

`Recheck.Inquiry.Translation.movesButLoses`　[Lean 声明与证明](../checks/Inquiry.lean#L75)

两组代码各自协调，双向跨组解读都按三种标记循环移一位。没有标记在一步后不变，也并非每个标记走两步都还原。

**范围**　本组表现带有组别标签，内部按原样解读。

~~~text
PhilosophyLean.Velleman.Coordinated (Recheck.Inquiry.Translation.code false) ∧ PhilosophyLean.Velleman.Coordinated (Recheck.Inquiry.Translation.code true) ∧ PhilosophyLean.Velleman.Doables.readsAcross (Recheck.Inquiry.Translation.code false) (Recheck.Inquiry.Translation.code true) Recheck.Inquiry.Translation.rotate ∧ PhilosophyLean.Velleman.Doables.readsAcross (Recheck.Inquiry.Translation.code true) (Recheck.Inquiry.Translation.code false) Recheck.Inquiry.Translation.rotate ∧ (∀ (x : Recheck.Inquiry.Translation.Mark), Recheck.Inquiry.Translation.rotate x ≠ x) ∧ ¬∀ (x : Recheck.Inquiry.Translation.Mark), Recheck.Inquiry.Translation.rotate (Recheck.Inquiry.Translation.rotate x) = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Velleman.Coordinated Recheck.Inquiry.Translation.Mark (Prod Bool Recheck.Inquiry.Translation.Mark) (Recheck.Inquiry.Translation.code false)) (And (@PhilosophyLean.Velleman.Coordinated Recheck.Inquiry.Translation.Mark (Prod Bool Recheck.Inquiry.Translation.Mark) (Recheck.Inquiry.Translation.code true)) (And (@PhilosophyLean.Velleman.Doables.readsAcross Recheck.Inquiry.Translation.Mark Recheck.Inquiry.Translation.Mark (Prod Bool Recheck.Inquiry.Translation.Mark) (Recheck.Inquiry.Translation.code false) (Recheck.Inquiry.Translation.code true) Recheck.Inquiry.Translation.rotate) (And (@PhilosophyLean.Velleman.Doables.readsAcross Recheck.Inquiry.Translation.Mark Recheck.Inquiry.Translation.Mark (Prod Bool Recheck.Inquiry.Translation.Mark) (Recheck.Inquiry.Translation.code true) (Recheck.Inquiry.Translation.code false) Recheck.Inquiry.Translation.rotate) (And (∀ (x : Recheck.Inquiry.Translation.Mark), @Ne Recheck.Inquiry.Translation.Mark (Recheck.Inquiry.Translation.rotate x) x) (Not (∀ (x : Recheck.Inquiry.Translation.Mark), @Eq Recheck.Inquiry.Translation.Mark (Recheck.Inquiry.Translation.rotate (Recheck.Inquiry.Translation.rotate x)) x))))))
~~~

</details>

## S5

`Recheck.Inquiry.Assurance.fixedWeights`　[Lean 声明与证明](../checks/Inquiry.lean#L96)

对每个给定的正整数权数 d，都有一个大于 1 的赔率门槛 k 使街上第二层信心失败，因而不能说任一大于 1 的门槛下每一层都成立。

**范围**　门槛的选择可以随固定的 d 而变。

~~~text
∀ (d : Nat), 0 < d → (∃ (k : Nat), 1 < k ∧ ¬PhilosophyLean.Velleman.Confidence.layer k d 2 PhilosophyLean.Velleman.Doables.Scene.street) ∧ ¬∀ (k : Nat), 1 < k → ∀ (n : Nat), PhilosophyLean.Velleman.Confidence.layer k d n PhilosophyLean.Velleman.Doables.Scene.street
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (d : Nat), @LT.lt Nat instLTNat 0 d → And (@Exists Nat fun (k : Nat) => And (@LT.lt Nat instLTNat 1 k) (Not (PhilosophyLean.Velleman.Confidence.layer k d 2 PhilosophyLean.Velleman.Doables.Scene.street))) (Not (∀ (k : Nat), @LT.lt Nat instLTNat 1 k → ∀ (n : Nat), PhilosophyLean.Velleman.Confidence.layer k d n PhilosophyLean.Velleman.Doables.Scene.street))
~~~

</details>

## S6

`Recheck.Inquiry.Assurance.depthFromOdds`　[Lean 声明与证明](../checks/Inquiry.lean#L125)

给定符合要求的权重、命题 p、层数 n 和位置 x，若无论下限多高，都有不低于它的门槛使 x 通过第 n 层信心检验，则 p 在 x 满足按可达关系定义的第 n 层条件。

**范围**　每个观察者在每处的权重有上界，反例权重为零恰在没有可达反例时成立。

~~~text
∀ {W : Type} {r : Bool → W → W → Prop} (m : Recheck.Inquiry.Assurance.Weights r) (p : W → Prop) (n : Nat) (x : W), (∀ (lower : Nat), ∃ (k : Nat), lower ≤ k ∧ Recheck.Inquiry.Assurance.stage m p k n x) → PhilosophyLean.Velleman.Sociality.depth r p n x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} {r : Bool → W → W → Prop} (m : @Recheck.Inquiry.Assurance.Weights W r) (p : W → Prop) (n : Nat) (x : W), (∀ (lower : Nat), @Exists Nat fun (k : Nat) => And (@LE.le Nat instLENat lower k) (@Recheck.Inquiry.Assurance.stage W r m p k n x)) → @PhilosophyLean.Velleman.Sociality.depth W r p n x
~~~

</details>

## S7

`Recheck.Inquiry.Assurance.atAllOdds`　[Lean 声明与证明](../checks/Inquiry.lean#L150)

在给定的权重结构中，位置 x 在每个大于 1 的赔率门槛下都通过关于 p 的每一层信心检验，当且仅当从 x 可达的每处都满足 p。

**范围**　各层、各门槛使用同一份权重。

~~~text
∀ {W : Type} {r : Bool → W → W → Prop} (m : Recheck.Inquiry.Assurance.Weights r) (p : W → Prop) (x : W), (∀ (k : Nat), 1 < k → ∀ (n : Nat), Recheck.Inquiry.Assurance.stage m p k n x) ↔ PhilosophyLean.Velleman.Doables.common r x p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} {r : Bool → W → W → Prop} (m : @Recheck.Inquiry.Assurance.Weights W r) (p : W → Prop) (x : W), Iff (∀ (k : Nat), @LT.lt Nat instLTNat 1 k → ∀ (n : Nat), @Recheck.Inquiry.Assurance.stage W r m p k n x) (@PhilosophyLean.Velleman.Doables.common W r x p)
~~~

</details>

## S8

`Recheck.Inquiry.Assurance.sameLayers`　[Lean 声明与证明](../checks/Inquiry.lean#L193)

对任意门槛 k、正整数 d 及层数 n，给三场景配上街景权重后，关于 shared 的一般分层检验与原先的 layer k d n 是同一个谓词。

**范围**　按步骤展开，在每个场景上核对两个定义。

~~~text
∀ (k d : Nat) (pos : 0 < d) (n : Nat), Recheck.Inquiry.Assurance.stage (Recheck.Inquiry.Assurance.streetWeights d pos) PhilosophyLean.Velleman.Confidence.shared k n = PhilosophyLean.Velleman.Confidence.layer k d n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (k d : Nat) (pos : @LT.lt Nat instLTNat 0 d) (n : Nat), @Eq (PhilosophyLean.Velleman.Doables.Scene → Prop) (@Recheck.Inquiry.Assurance.stage PhilosophyLean.Velleman.Doables.Scene PhilosophyLean.Velleman.Doables.indistinguishable (Recheck.Inquiry.Assurance.streetWeights d pos) PhilosophyLean.Velleman.Confidence.shared k n) (PhilosophyLean.Velleman.Confidence.layer k d n)
~~~

</details>

## S9

`Recheck.Inquiry.Assurance.commonAtThreeScenes`　[Lean 声明与证明](../checks/Inquiry.lean#L202)

任定正整数 d 和三个场景中的一处，在每个大于 1 的门槛下每一层信心都成立，当且仅当沿不可分辨关系可达的每个场景都满足 shared。

**范围**　这是将固定权重下的判准用于三场景模型。

~~~text
∀ (d : Nat), 0 < d → ∀ (x : PhilosophyLean.Velleman.Doables.Scene), (∀ (k : Nat), 1 < k → ∀ (n : Nat), PhilosophyLean.Velleman.Confidence.layer k d n x) ↔ PhilosophyLean.Velleman.Doables.common PhilosophyLean.Velleman.Doables.indistinguishable x PhilosophyLean.Velleman.Confidence.shared
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (d : Nat), @LT.lt Nat instLTNat 0 d → ∀ (x : PhilosophyLean.Velleman.Doables.Scene), Iff (∀ (k : Nat), @LT.lt Nat instLTNat 1 k → ∀ (n : Nat), PhilosophyLean.Velleman.Confidence.layer k d n x) (@PhilosophyLean.Velleman.Doables.common PhilosophyLean.Velleman.Doables.Scene PhilosophyLean.Velleman.Doables.indistinguishable x PhilosophyLean.Velleman.Confidence.shared)
~~~

</details>

## S10

`Recheck.Inquiry.Questions.keepsTable`　[Lean 声明与证明](../checks/Inquiry.lean#L229)

若表 d 中每一列都满足 p，把这张表再限于满足 p 的列后，仍得到原表。

**范围**　把假定 p 写成对当前题的表取交集。

~~~text
∀ {W : Type} (d p : W → Prop), (∀ (w : W), d w → p w) → Recheck.Inquiry.Questions.restrictTo d p = d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (d p : W → Prop), (∀ (w : W), d w → p w) → @Eq (W → Prop) (@Recheck.Inquiry.Questions.restrictTo W d p) d
~~~

</details>

## S11

`Recheck.Inquiry.Questions.singleQuestion`　[Lean 声明与证明](../checks/Inquiry.lean#L234)

只有一道可能的题且按列取交集重算答复时，任意 p 只要满足 Given 就满足 RCQ。

**范围**　Given 要求某道采用支配关系且非空的表已给定 p。RCQ 只查关心的题。

~~~text
∀ {W R : Type} (table : Unit → W → Prop) (uses concerns : Unit → Prop) (answer : Unit → (W → Prop) → R) (p : W → Prop), PhilosophyLean.Weatherson.Given (Recheck.Inquiry.Questions.onColumns table uses concerns answer) p → PhilosophyLean.Weatherson.RCQ (Recheck.Inquiry.Questions.onColumns table uses concerns answer) p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W R : Type} (table : Unit → W → Prop) (uses concerns : Unit → Prop) (answer : Unit → (W → Prop) → R) (p : W → Prop), @PhilosophyLean.Weatherson.Given Unit W R (@Recheck.Inquiry.Questions.onColumns Unit W R table uses concerns answer) p → @PhilosophyLean.Weatherson.RCQ Unit W R (@Recheck.Inquiry.Questions.onColumns Unit W R table uses concerns answer) p
~~~

</details>

## S12

`Recheck.Inquiry.Questions.advantageous`　[Lean 声明与证明](../checks/Inquiry.lean#L247)

若事件有实例，则在只保留该事件成立的各列时，押它发生的选择弱支配押它不发生的选择。

**范围**　按事先给出的二值赌注计算，非空保证至少一列严格胜出。

~~~text
∀ {W : Type} (event : W → Prop), (∃ (w : W), event w) → PhilosophyLean.Weatherson.WeaklyBeats (Recheck.Inquiry.Questions.bet event) event true false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (event : W → Prop), (@Exists W fun (w : W) => event w) → @PhilosophyLean.Weatherson.WeaklyBeats W Bool (@Recheck.Inquiry.Questions.bet W event) event true false
~~~

</details>

## S13

`Recheck.Inquiry.Questions.twoQuestions`　[Lean 声明与证明](../checks/Inquiry.lean#L262)

若事件有实例且成立时总有 p，则在这套双题安排里，第一题的原答复成立，p 满足 Given。p 满足 RCQ 恰在当前题原表的答复与将它限于 p 后的答复等价时。

**范围**　用第一张表提供 Given 的见证，当前关心的题另有自己的表。

~~~text
∀ {W : Type} (event active p : W → Prop) (reply : (W → Prop) → Prop), (∃ (w : W), event w) → (∀ (w : W), event w → p w) → let d := Recheck.Inquiry.Questions.paired event active reply; d.plain false ∧ PhilosophyLean.Weatherson.Given d p ∧ (PhilosophyLean.Weatherson.RCQ d p ↔ (reply active ↔ reply (Recheck.Inquiry.Questions.restrictTo active p)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (event active p : W → Prop) (reply : (W → Prop) → Prop), (@Exists W fun (w : W) => event w) → (∀ (w : W), event w → p w) → let d := @Recheck.Inquiry.Questions.paired W event active reply; And (@PhilosophyLean.Weatherson.Dispositions.plain Bool W Prop d false) (And (@PhilosophyLean.Weatherson.Given Bool W Prop d p) (Iff (@PhilosophyLean.Weatherson.RCQ Bool W Prop d p) (Iff (reply active) (reply (@Recheck.Inquiry.Questions.restrictTo W active p)))))
~~~

</details>

## S14

`Recheck.Inquiry.Questions.anisaIntersection`　[Lean 声明与证明](../checks/Inquiry.lean#L278)

把蓝真列作为给定题的表，以红真列为当前题的表，询问报蓝真是否逐列最优。蓝真满足 Given，却不满足 RCQ。把当前表限于蓝真列后，报蓝真逐列最优。

**范围**　加进日期正确时保留红句为真的原有限定。

~~~text
let d := Recheck.Inquiry.Questions.paired PhilosophyLean.Weatherson.blueFixed PhilosophyLean.Weatherson.redFixed fun (u : PhilosophyLean.Weatherson.Pair → Prop) => PhilosophyLean.Weatherson.Best PhilosophyLean.Weatherson.prize u PhilosophyLean.Weatherson.blueTrue; PhilosophyLean.Weatherson.Given d PhilosophyLean.Weatherson.blueFixed ∧ ¬PhilosophyLean.Weatherson.RCQ d PhilosophyLean.Weatherson.blueFixed ∧ PhilosophyLean.Weatherson.Best PhilosophyLean.Weatherson.prize (Recheck.Inquiry.Questions.restrictTo PhilosophyLean.Weatherson.redFixed PhilosophyLean.Weatherson.blueFixed) PhilosophyLean.Weatherson.blueTrue
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let d := @Recheck.Inquiry.Questions.paired PhilosophyLean.Weatherson.Pair PhilosophyLean.Weatherson.blueFixed PhilosophyLean.Weatherson.redFixed fun (u : PhilosophyLean.Weatherson.Pair → Prop) => @PhilosophyLean.Weatherson.Best PhilosophyLean.Weatherson.Pair PhilosophyLean.Weatherson.Pair PhilosophyLean.Weatherson.prize u PhilosophyLean.Weatherson.blueTrue; And (@PhilosophyLean.Weatherson.Given Bool PhilosophyLean.Weatherson.Pair Prop d PhilosophyLean.Weatherson.blueFixed) (And (Not (@PhilosophyLean.Weatherson.RCQ Bool PhilosophyLean.Weatherson.Pair Prop d PhilosophyLean.Weatherson.blueFixed)) (@PhilosophyLean.Weatherson.Best PhilosophyLean.Weatherson.Pair PhilosophyLean.Weatherson.Pair PhilosophyLean.Weatherson.prize (@Recheck.Inquiry.Questions.restrictTo PhilosophyLean.Weatherson.Pair PhilosophyLean.Weatherson.redFixed PhilosophyLean.Weatherson.blueFixed) PhilosophyLean.Weatherson.blueTrue))
~~~

</details>

## S15

`Recheck.Inquiry.Questions.strictColumn`　[Lean 声明与证明](../checks/Inquiry.lean#L293)

若甲在当前表上弱支配乙，则把表限于满足 p 的列后甲仍弱支配乙，当且仅当原表中有一列满足 p 且甲的收益严格高于乙。

**范围**　原表已逐列不差，删列后只须另查严格胜出的一列是否留下。

~~~text
∀ {W A : Type} (t : PhilosophyLean.Weatherson.Table A W) (a b : A) (active p : W → Prop), PhilosophyLean.Weatherson.WeaklyBeats t active a b → (PhilosophyLean.Weatherson.WeaklyBeats t (Recheck.Inquiry.Questions.restrictTo active p) a b ↔ ∃ (w : W), active w ∧ p w ∧ t b w < t a w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W A : Type} (t : PhilosophyLean.Weatherson.Table A W) (a b : A) (active p : W → Prop), @PhilosophyLean.Weatherson.WeaklyBeats W A t active a b → Iff (@PhilosophyLean.Weatherson.WeaklyBeats W A t (@Recheck.Inquiry.Questions.restrictTo W active p) a b) (@Exists W fun (w : W) => And (active w) (And (p w) (@LT.lt Nat instLTNat (t b w) (t a w))))
~~~

</details>

## S16

`Recheck.Inquiry.Questions.survives`　[Lean 声明与证明](../checks/Inquiry.lean#L303)

若事件有实例且都使 p 成立，甲又在当前表上弱支配乙，则把两者的弱支配比较作为当前答复时，p 满足 Given。p 满足 RCQ 恰在原表有一列满足 p 且甲严格胜乙时。

**范围**　第一道题给出 Given，当前这道题的答复能否保持取决于保留的列。

~~~text
∀ {W A : Type} (t : PhilosophyLean.Weatherson.Table A W) (a b : A) (event active p : W → Prop), (∃ (w : W), event w) → (∀ (w : W), event w → p w) → PhilosophyLean.Weatherson.WeaklyBeats t active a b → let d := Recheck.Inquiry.Questions.paired event active (Recheck.Inquiry.Questions.comparisonOf t a b); PhilosophyLean.Weatherson.Given d p ∧ (PhilosophyLean.Weatherson.RCQ d p ↔ ∃ (w : W), active w ∧ p w ∧ t b w < t a w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W A : Type} (t : PhilosophyLean.Weatherson.Table A W) (a b : A) (event active p : W → Prop), (@Exists W fun (w : W) => event w) → (∀ (w : W), event w → p w) → @PhilosophyLean.Weatherson.WeaklyBeats W A t active a b → let d := @Recheck.Inquiry.Questions.paired W event active (@Recheck.Inquiry.Questions.comparisonOf W A t a b); And (@PhilosophyLean.Weatherson.Given Bool W Prop d p) (Iff (@PhilosophyLean.Weatherson.RCQ Bool W Prop d p) (@Exists W fun (w : W) => And (active w) (And (p w) (@LT.lt Nat instLTNat (t b w) (t a w)))))
~~~

</details>

## S17

`Recheck.Inquiry.Questions.whenTied`　[Lean 声明与证明](../checks/Inquiry.lean#L315)

若当前表既有 p 列又有非 q 列，表中 p 蕴涵 q，所有 q 列上甲乙同奖，其余列上甲严格胜乙，那么以 p 限定原表作给定题，以原表比较弱支配作当前题，p 满足 Given 却不满足 RCQ。

**范围**　p 无须取遍所有 q 列。只要留下的是同奖的列，严格占优的见证便失去。

~~~text
∀ {W A : Type} (t : PhilosophyLean.Weatherson.Table A W) (a b : A) (active p q : W → Prop), (∃ (w : W), active w ∧ p w) → (∃ (w : W), active w ∧ ¬q w) → (∀ (w : W), active w → p w → q w) → (∀ (w : W), active w → q w → t a w = t b w) → (∀ (w : W), active w → ¬q w → t b w < t a w) → let d := Recheck.Inquiry.Questions.paired (Recheck.Inquiry.Questions.restrictTo active p) active (Recheck.Inquiry.Questions.comparisonOf t a b); PhilosophyLean.Weatherson.Given d p ∧ ¬PhilosophyLean.Weatherson.RCQ d p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W A : Type} (t : PhilosophyLean.Weatherson.Table A W) (a b : A) (active p q : W → Prop), (@Exists W fun (w : W) => And (active w) (p w)) → (@Exists W fun (w : W) => And (active w) (Not (q w))) → (∀ (w : W), active w → p w → q w) → (∀ (w : W), active w → q w → @Eq Nat (t a w) (t b w)) → (∀ (w : W), active w → Not (q w) → @LT.lt Nat instLTNat (t b w) (t a w)) → let d := @Recheck.Inquiry.Questions.paired W (@Recheck.Inquiry.Questions.restrictTo W active p) active (@Recheck.Inquiry.Questions.comparisonOf W A t a b); And (@PhilosophyLean.Weatherson.Given Bool W Prop d p) (Not (@PhilosophyLean.Weatherson.RCQ Bool W Prop d p))
~~~

</details>

## S18

`Recheck.Inquiry.Questions.fullWeight`　[Lean 声明与证明](../checks/Inquiry.lean#L335)

令 p 只取真列，给定题取 p，当前题在全表上比较 modalPrize 中真、假两个选项。两者的零权计分相同，而 p 满足 Given 却不满足 RCQ。

**范围**　一个权重为零的情形仍可以是弱支配所需的严格比较列。

~~~text
let p := fun (w : Bool) => w = true; let d := Recheck.Inquiry.Questions.paired (Recheck.Inquiry.Questions.restrictTo (fun (x : Bool) => True) p) (fun (x : Bool) => True) (Recheck.Inquiry.Questions.comparisonOf PhilosophyLean.Weatherson.ConditionalInquiry.modalPrize true false); PhilosophyLean.Weatherson.ConditionalInquiry.zeroWeightScore true = PhilosophyLean.Weatherson.ConditionalInquiry.zeroWeightScore false ∧ PhilosophyLean.Weatherson.Given d p ∧ ¬PhilosophyLean.Weatherson.RCQ d p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let p := fun (w : Bool) => @Eq Bool w true; let d := @Recheck.Inquiry.Questions.paired Bool (@Recheck.Inquiry.Questions.restrictTo Bool (fun (x : Bool) => True) p) (fun (x : Bool) => True) (@Recheck.Inquiry.Questions.comparisonOf Bool Bool PhilosophyLean.Weatherson.ConditionalInquiry.modalPrize true false); And (@Eq Nat (PhilosophyLean.Weatherson.ConditionalInquiry.zeroWeightScore true) (PhilosophyLean.Weatherson.ConditionalInquiry.zeroWeightScore false)) (And (@PhilosophyLean.Weatherson.Given Bool Bool Prop d p) (Not (@PhilosophyLean.Weatherson.RCQ Bool Bool Prop d p)))
~~~

</details>

## S19

`Recheck.Inquiry.Questions.coinTest`　[Lean 声明与证明](../checks/Inquiry.lean#L356)

在掷币双题中，若 p 在首掷正面且以后也有正面时成立，则 p 满足 Given。它满足 RCQ 当且仅当它在首掷正面、以后没有正面时也成立。

**范围**　第二种情形是押注有严格差别的那一列。

~~~text
∀ (p : PhilosophyLean.Weatherson.Pair → Prop), p (true, true) → PhilosophyLean.Weatherson.Given Recheck.Inquiry.Questions.coinTables p ∧ (PhilosophyLean.Weatherson.RCQ Recheck.Inquiry.Questions.coinTables p ↔ p (true, false))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : PhilosophyLean.Weatherson.Pair → Prop), p (@Prod.mk Bool Bool true true) → And (@PhilosophyLean.Weatherson.Given Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables p) (Iff (@PhilosophyLean.Weatherson.RCQ Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables p) (p (@Prod.mk Bool Bool true false)))
~~~

</details>

## S20

`Recheck.Inquiry.Questions.coinCases`　[Lean 声明与证明](../checks/Inquiry.lean#L369)

在给定的掷币表上，B 蕴涵 C 这件事满足 Given 却不满足 RCQ，C 本身也满足 Given 却不满足 RCQ。

**范围**　B 指至少一次正面，C 指首掷以后至少一次正面。

~~~text
(PhilosophyLean.Weatherson.Given Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC ∧ ¬PhilosophyLean.Weatherson.RCQ Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC) ∧ PhilosophyLean.Weatherson.Given Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed ∧ ¬PhilosophyLean.Weatherson.RCQ Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (And (@PhilosophyLean.Weatherson.Given Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC) (Not (@PhilosophyLean.Weatherson.RCQ Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC))) (And (@PhilosophyLean.Weatherson.Given Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed) (Not (@PhilosophyLean.Weatherson.RCQ Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed)))
~~~

</details>

## S21

`Recheck.Inquiry.Questions.fullWeightCoin`　[Lean 声明与证明](../checks/Inquiry.lean#L380)

若总重为正，B 和 C 的失败权重相等，B 的失败权重加倍又等于 C 的失败权重，例外权重不超过 C 的失败权重，则总重为正，B 蕴涵 C 和 C 本身都占满总重，两者各自都满足 Given 而不满足 RCQ。

**范围**　B 真 C 假的权重作例外权重。分量为零的列仍保留在表中。

~~~text
∀ (total failB failC exc : Nat), 0 < total → failB = failC → failB + failB = failC → exc ≤ failC → 0 < total ∧ (total - exc = total ∧ PhilosophyLean.Weatherson.Given Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC ∧ ¬PhilosophyLean.Weatherson.RCQ Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC) ∧ total - failC = total ∧ PhilosophyLean.Weatherson.Given Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed ∧ ¬PhilosophyLean.Weatherson.RCQ Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (total failB failC exc : Nat), @LT.lt Nat instLTNat 0 total → @Eq Nat failB failC → @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) failB failB) failC → @LE.le Nat instLENat exc failC → And (@LT.lt Nat instLTNat 0 total) (And (And (@Eq Nat (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) total exc) total) (And (@PhilosophyLean.Weatherson.Given Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC) (Not (@PhilosophyLean.Weatherson.RCQ Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.Rationality.implicationBC)))) (And (@Eq Nat (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) total failC) total) (And (@PhilosophyLean.Weatherson.Given Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed) (Not (@PhilosophyLean.Weatherson.RCQ Bool PhilosophyLean.Weatherson.Pair Prop Recheck.Inquiry.Questions.coinTables PhilosophyLean.Weatherson.blueFixed)))))
~~~

</details>

## S22

`Recheck.Inquiry.Speech.reversed`　[Lean 声明与证明](../checks/Inquiry.lean#L398)

规定投入记录 p 和第一种识别记录都只在时刻 1 成立，第二种只在时刻 0 成立。投入和第二种识别各自出现过，二者不重叠，投入和第一种却有重叠。每次第二种识别都早于每次第一种。

**范围**　名称 later 在此没有带来时间先后的规定。

~~~text
let p := fun (t : Nat) => t = 1; let first := fun (t : Nat) => t = 1; let later := fun (t : Nat) => t = 0; (∃ (t : Nat), p t) ∧ (∃ (t : Nat), later t) ∧ ¬PhilosophyLean.Velleman.Seriousness.collision p later ∧ PhilosophyLean.Velleman.Seriousness.collision p first ∧ ∀ (i j : Nat), first i → later j → j < i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let p := fun (t : Nat) => @Eq Nat t 1; let first := fun (t : Nat) => @Eq Nat t 1; let later := fun (t : Nat) => @Eq Nat t 0; And (@Exists Nat fun (t : Nat) => p t) (And (@Exists Nat fun (t : Nat) => later t) (And (Not (PhilosophyLean.Velleman.Seriousness.collision p later)) (And (PhilosophyLean.Velleman.Seriousness.collision p first) (∀ (i j : Nat), first i → later j → @LT.lt Nat instLTNat j i))))
~~~

</details>

## S23

`Recheck.Inquiry.Speech.overlap`　[Lean 声明与证明](../checks/Inquiry.lean#L417)

发言同已知消息的时间有重叠，恰在得知时刻不晚于末句时刻时。

**范围**　从零开始一直发言，得知后消息一直有效。

~~~text
∀ (last learn : Nat), PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking last) (Recheck.Inquiry.Speech.aware learn) ↔ learn ≤ last
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (last learn : Nat), Iff (PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking last) (Recheck.Inquiry.Speech.aware learn)) (@LE.le Nat instLENat learn last)
~~~

</details>

## S24

`Recheck.Inquiry.Speech.after`　[Lean 声明与证明](../checks/Inquiry.lean#L427)

得知后还有发言，恰在得知的时刻严格早于末句时。

**范围**　只把严格在得知以后说出的话记作继续。

~~~text
∀ (last learn : Nat), Recheck.Inquiry.Speech.continues last learn ↔ learn < last
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (last learn : Nat), Iff (Recheck.Inquiry.Speech.continues last learn) (@LT.lt Nat instLTNat learn last)
~~~

</details>

## S25

`Recheck.Inquiry.Speech.lastWord`　[Lean 声明与证明](../checks/Inquiry.lean#L434)

若得知消息与末句同一时刻，发言和已知消息有重叠，得知后却没有继续发言。

**范围**　两个条件在共同端点处分开。

~~~text
∀ (t : Nat), PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking t) (Recheck.Inquiry.Speech.aware t) ∧ ¬Recheck.Inquiry.Speech.continues t t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (t : Nat), And (PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking t) (Recheck.Inquiry.Speech.aware t)) (Not (Recheck.Inquiry.Speech.continues t t))
~~~

</details>

## S26

`Recheck.Inquiry.Speech.sameSpeech`　[Lean 声明与证明](../checks/Inquiry.lean#L439)

任给通过时刻，把发言结束定在两步以后。若当即得知，后来还有发言。另可取两个不早于通过的得知时刻 a、b，使在 a 得知后仍继续，在 b 得知后不继续且发言与已知消息也无重叠。

**范围**　固定事件和末句的时刻，只改变听到消息的时刻。

~~~text
∀ (passed : Nat), let last := passed + 2; Recheck.Inquiry.Speech.continues last passed ∧ ∃ (a : Nat), ∃ (b : Nat), passed ≤ a ∧ passed ≤ b ∧ Recheck.Inquiry.Speech.continues last a ∧ ¬Recheck.Inquiry.Speech.continues last b ∧ ¬PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking last) (Recheck.Inquiry.Speech.aware b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (passed : Nat), let last := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) passed 2; And (Recheck.Inquiry.Speech.continues last passed) (@Exists Nat fun (a : Nat) => @Exists Nat fun (b : Nat) => And (@LE.le Nat instLENat passed a) (And (@LE.le Nat instLENat passed b) (And (Recheck.Inquiry.Speech.continues last a) (And (Not (Recheck.Inquiry.Speech.continues last b)) (Not (PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking last) (Recheck.Inquiry.Speech.aware b)))))))
~~~

</details>
