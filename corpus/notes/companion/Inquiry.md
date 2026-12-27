# 维勒曼的交往条件与韦瑟森的决策表　·　Inquiry

[校记与原典位置](../Inquiry.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Inquiry.lean)

## S1

`Recheck.Inquiry.Scope.speakingThere`　[Lean 声明与证明](../checks/Inquiry.lean#L17)

设说准某地说哪种语言与报告地点无关，而在金托皮诺说西班牙语的要求只在金托皮诺生效。当地只说西班牙语，交谈又须按听者的语言才让人听懂。于是在波登克能如实说出金托皮诺的语言，却不受这项要求约束。到了当地，为让听者听懂便须讲西班牙语。

**范围**　报告中的地名与要求的适用地点分别入式。最后一项以让当地听者听懂为目的，采用第 40 页简化的交谈条件。

~~~text
∀ {P L : Type} (speech : P → L → Prop) (podunk quintopino : P) (spanish : L), podunk ≠ quintopino → speech quintopino spanish → ∀ (fact : P → P → L → Prop), (∀ (x y : P) (l : L), fact x y l ↔ speech y l) → ∀ (force : P → P → L → Prop), (∀ (x : P), force x quintopino spanish → x = quintopino) → ∀ (goal : Prop), (∀ (l : L), goal → speech quintopino l → force quintopino quintopino l) → fact podunk quintopino spanish ∧ ¬force podunk quintopino spanish ∧ (goal → force quintopino quintopino spanish)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P L : Type} (speech : P → L → Prop) (podunk quintopino : P) (spanish : L), @Ne P podunk quintopino → speech quintopino spanish → ∀ (fact : P → P → L → Prop), (∀ (x y : P) (l : L), Iff (fact x y l) (speech y l)) → ∀ (force : P → P → L → Prop), (∀ (x : P), force x quintopino spanish → @Eq P x quintopino) → ∀ (goal : Prop), (∀ (l : L), goal → speech quintopino l → force quintopino quintopino l) → And (fact podunk quintopino spanish) (And (Not (force podunk quintopino spanish)) (goal → force quintopino quintopino spanish))
~~~

</details>

## S2

`Recheck.Inquiry.Uptake.direction`　[Lean 声明与证明](../checks/Inquiry.lean#L41)

假定行动者能按自己的读法认出自己做的事，且对所用表现，预想的解读与对方实际的解读相合。另有两种不同的行动，其目光朝向相同。则对方能认出每种行动，且无从单凭朝向把这些读法一一给出。

**范围**　联用第 3982、3994 项。对预期的准确性和辨识范围所作的限定是推演的条件。

~~~text
∀ {A S W : Type} (s t : PhilosophyLean.Velleman.Schema A S) (line : S → W), PhilosophyLean.Velleman.Coordinated s → (∀ (a : A), s.interpret (s.perform a) = t.interpret (s.perform a)) → ∀ (a b : A), a ≠ b → line (s.perform a) = line (s.perform b) → (∀ (x : A), t.interpret (s.perform x) = x) ∧ ¬∃ (read : W → A), ∀ (x : A), read (line (s.perform x)) = t.interpret (s.perform x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A S W : Type} (s t : PhilosophyLean.Velleman.Schema A S) (line : S → W), @PhilosophyLean.Velleman.Coordinated A S s → (∀ (a : A), @Eq A (@PhilosophyLean.Velleman.Schema.interpret A S s (@PhilosophyLean.Velleman.Schema.perform A S s a)) (@PhilosophyLean.Velleman.Schema.interpret A S t (@PhilosophyLean.Velleman.Schema.perform A S s a))) → ∀ (a b : A), @Ne A a b → @Eq W (line (@PhilosophyLean.Velleman.Schema.perform A S s a)) (line (@PhilosophyLean.Velleman.Schema.perform A S s b)) → And (∀ (x : A), @Eq A (@PhilosophyLean.Velleman.Schema.interpret A S t (@PhilosophyLean.Velleman.Schema.perform A S s x)) x) (Not (@Exists (W → A) fun (read : W → A) => ∀ (x : A), @Eq A (read (line (@PhilosophyLean.Velleman.Schema.perform A S s x))) (@PhilosophyLean.Velleman.Schema.interpret A S t (@PhilosophyLean.Velleman.Schema.perform A S s x))))
~~~

</details>

## S3

`Recheck.Inquiry.Uptake.firstNotice`　[Lean 声明与证明](../checks/Inquiry.lean#L55)

看出对方把我的目光当成盯视，或确在盯着他看，都要求已注意到他。若在 n 才第一次注意到他，当时就看出他的这种理解，那么我在 n 也是第一次看出这一点，此前从未盯着他看。

**范围**　自然数只记这次相遇的先后。第 69 页写的是当事人想要传达的经过。目光曾落在这个位置仍可早于 n。

~~~text
∀ (notice seesConcern stare : Nat → Prop) (n : Nat), (∀ (i : Nat), seesConcern i → notice i) → (∀ (i : Nat), stare i → notice i) → Recheck.Inquiry.Uptake.firstAt notice n → seesConcern n → Recheck.Inquiry.Uptake.firstAt seesConcern n ∧ ∀ (i : Nat), i < n → ¬stare i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (notice seesConcern stare : Nat → Prop) (n : Nat), (∀ (i : Nat), seesConcern i → notice i) → (∀ (i : Nat), stare i → notice i) → Recheck.Inquiry.Uptake.firstAt notice n → seesConcern n → And (Recheck.Inquiry.Uptake.firstAt seesConcern n) (∀ (i : Nat), @LT.lt Nat instLTNat i n → Not (stare i))
~~~

</details>

## S4

`Recheck.Inquiry.Uptake.invited`　[Lean 声明与证明](../checks/Inquiry.lean#L66)

若应邀看去有别于盯视，且尚未排除的解释中有应邀看去的情形，就有一种尚未排除的解释，在其中这一眼应邀而来，因而不算盯视。

**范围**　第 69 页先说当事人可能觉得自己仿佛曾主动求得注意。将应邀看去保留为可能是这里明说的条件。

~~~text
∀ {S : Type} (openCase invitedGaze stare : S → Prop), (∀ (s : S), invitedGaze s → ¬stare s) → (∃ (s : S), openCase s ∧ invitedGaze s) → ∃ (s : S), openCase s ∧ invitedGaze s ∧ ¬stare s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (openCase invitedGaze stare : S → Prop), (∀ (s : S), invitedGaze s → Not (stare s)) → (@Exists S fun (s : S) => And (openCase s) (invitedGaze s)) → @Exists S fun (s : S) => And (openCase s) (And (invitedGaze s) (Not (stare s)))
~~~

</details>

## S5

`Recheck.Inquiry.Assurance.eachDependsOnTheOther`　[Lean 声明与证明](../checks/Inquiry.lean#L86)

双方意在互不打扰，各以对方有另一份意向为条件。从任一份意向出发，它所指向的意向也指向一份意向，这一份正是出发时的那份。

**范围**　回指的是意向本身。原文的 similarly contingent 要求对方也有这样一份带条件的意向。

~~~text
∀ {I : Type} (aim : I → Prop) (condition : I → I → Prop) (a b : I), aim a → aim b → condition a b → condition b a → ∀ (i : I), i = a ∨ i = b → ∃ (j : I), aim j ∧ condition i j ∧ ∃ (k : I), k = i ∧ condition j k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (aim : I → Prop) (condition : I → I → Prop) (a b : I), aim a → aim b → condition a b → condition b a → ∀ (i : I), Or (@Eq I i a) (@Eq I i b) → @Exists I fun (j : I) => And (aim j) (And (condition i j) (@Exists I fun (k : I) => And (@Eq I k i) (condition j k)))
~~~

</details>

## S6

`Recheck.Inquiry.Assurance.eachIntention`　[Lean 声明与证明](../checks/Inquiry.lean#L96)

两份意向合在一起为共同知识，当且仅当两份分别都是共同知识。

**范围**　各处仍是同一对参与者，所知的意向可以分别说出。

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p q : W → Prop) (x : W), (PhilosophyLean.Velleman.Doables.common r x fun (y : W) => p y ∧ q y) ↔ PhilosophyLean.Velleman.Doables.common r x p ∧ PhilosophyLean.Velleman.Doables.common r x q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p q : W → Prop) (x : W), Iff (@PhilosophyLean.Velleman.Doables.common W r x fun (y : W) => And (p y) (q y)) (And (@PhilosophyLean.Velleman.Doables.common W r x p) (@PhilosophyLean.Velleman.Doables.common W r x q))
~~~

</details>

## S7

`Recheck.Inquiry.Assurance.knownAlongTheWay`　[Lean 声明与证明](../checks/Inquiry.lean#L103)

若一项内容是共同知识，那么它是共同知识这一点也为共同知识。

**范围**　对原段的 and so on 采用沿双方认为可能的处境作有限次推移的读法。从已经到达的处境继续推移，合起来仍是有限次。

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p : W → Prop) (x : W), PhilosophyLean.Velleman.Doables.common r x p → PhilosophyLean.Velleman.Doables.common r x fun (y : W) => PhilosophyLean.Velleman.Doables.common r y p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p : W → Prop) (x : W), @PhilosophyLean.Velleman.Doables.common W r x p → @PhilosophyLean.Velleman.Doables.common W r x fun (y : W) => @PhilosophyLean.Velleman.Doables.common W r y p
~~~

</details>

## S8

`Recheck.Inquiry.Assurance.seeingTheOtherKnows`　[Lean 声明与证明](../checks/Inquiry.lean#L112)

若两份意向分别是共同知识，双方知道双方知道这两份意向这件事也是共同知识。

**范围**　先合并两份意向，再将相互知晓展开两层。

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p q : W → Prop) (x : W), PhilosophyLean.Velleman.Doables.common r x p → PhilosophyLean.Velleman.Doables.common r x q → PhilosophyLean.Velleman.Doables.common r x fun (y : W) => PhilosophyLean.Velleman.Doables.everyone r y fun (z : W) => PhilosophyLean.Velleman.Doables.everyone r z fun (t : W) => p t ∧ q t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p q : W → Prop) (x : W), @PhilosophyLean.Velleman.Doables.common W r x p → @PhilosophyLean.Velleman.Doables.common W r x q → @PhilosophyLean.Velleman.Doables.common W r x fun (y : W) => @PhilosophyLean.Velleman.Doables.everyone W r y fun (z : W) => @PhilosophyLean.Velleman.Doables.everyone W r z fun (t : W) => And (p t) (q t)
~~~

</details>

## S9

`Recheck.Inquiry.Assurance.pedestriansOnTheStreet`　[Lean 声明与证明](../checks/Inquiry.lean#L121)

若双方有根据的信心得到印证便构成对彼此意向的共同知识，而这样相互理解意向须共用行动分类，那么在这份信心得到印证时，双方各自的意向及共用的分类都成为共同知识，双方也知道双方知道共用这套分类。

**范围**　两项前提都限于原段写的街头交往。信心的根据和事情的印证由事例给出。

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p q shared grounded vindicated : W → Prop) (x : W), (∀ (y : W), grounded y → vindicated y → PhilosophyLean.Velleman.Doables.common r y fun (z : W) => p z ∧ q z) → (∀ (y : W), p y ∧ q y → shared y) → grounded x → vindicated x → PhilosophyLean.Velleman.Doables.common r x p ∧ PhilosophyLean.Velleman.Doables.common r x q ∧ PhilosophyLean.Velleman.Doables.common r x shared ∧ PhilosophyLean.Velleman.Doables.everyone r x fun (y : W) => PhilosophyLean.Velleman.Doables.everyone r y shared
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (r : Bool → W → W → Prop) (p q shared grounded vindicated : W → Prop) (x : W), (∀ (y : W), grounded y → vindicated y → @PhilosophyLean.Velleman.Doables.common W r y fun (z : W) => And (p z) (q z)) → (∀ (y : W), And (p y) (q y) → shared y) → grounded x → vindicated x → And (@PhilosophyLean.Velleman.Doables.common W r x p) (And (@PhilosophyLean.Velleman.Doables.common W r x q) (And (@PhilosophyLean.Velleman.Doables.common W r x shared) (@PhilosophyLean.Velleman.Doables.everyone W r x fun (y : W) => @PhilosophyLean.Velleman.Doables.everyone W r y shared)))
~~~

</details>

## S10

`Recheck.Inquiry.Questions.keepsTable`　[Lean 声明与证明](../checks/Inquiry.lean#L156)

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

`Recheck.Inquiry.Questions.singleQuestion`　[Lean 声明与证明](../checks/Inquiry.lean#L161)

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

`Recheck.Inquiry.Questions.advantageous`　[Lean 声明与证明](../checks/Inquiry.lean#L174)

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

`Recheck.Inquiry.Questions.twoQuestions`　[Lean 声明与证明](../checks/Inquiry.lean#L189)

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

`Recheck.Inquiry.Questions.anisaIntersection`　[Lean 声明与证明](../checks/Inquiry.lean#L205)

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

`Recheck.Inquiry.Questions.strictColumn`　[Lean 声明与证明](../checks/Inquiry.lean#L220)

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

`Recheck.Inquiry.Questions.survives`　[Lean 声明与证明](../checks/Inquiry.lean#L230)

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

`Recheck.Inquiry.Questions.whenTied`　[Lean 声明与证明](../checks/Inquiry.lean#L242)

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

`Recheck.Inquiry.Questions.fullWeight`　[Lean 声明与证明](../checks/Inquiry.lean#L262)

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

`Recheck.Inquiry.Questions.coinTest`　[Lean 声明与证明](../checks/Inquiry.lean#L283)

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

`Recheck.Inquiry.Questions.coinCases`　[Lean 声明与证明](../checks/Inquiry.lean#L296)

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

`Recheck.Inquiry.Questions.fullWeightCoin`　[Lean 声明与证明](../checks/Inquiry.lean#L307)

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

`Recheck.Inquiry.Speech.awareInTheSpeech`　[Lean 声明与证明](../checks/Inquiry.lean#L325)

若发言者得知议案已经通过，一直记得这一点，得知后还继续为议案发言，那么他在发言中有知道结果的时刻。

**范围**　沿用第 4071 项，只取同时发言与知情。时刻仍按同一段发言中的先后来记。

~~~text
∀ (says knows : Nat → Prop) (learn : Nat), knows learn → (∀ (t u : Nat), t < u → knows t → knows u) → (∃ (t : Nat), learn < t ∧ says t) → PhilosophyLean.Velleman.Seriousness.collision says knows
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (says knows : Nat → Prop) (learn : Nat), knows learn → (∀ (t u : Nat), @LT.lt Nat instLTNat t u → knows t → knows u) → (@Exists Nat fun (t : Nat) => And (@LT.lt Nat instLTNat learn t) (says t)) → PhilosophyLean.Velleman.Seriousness.collision says knows
~~~

</details>

## S23

`Recheck.Inquiry.Speech.overlap`　[Lean 声明与证明](../checks/Inquiry.lean#L336)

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

`Recheck.Inquiry.Speech.after`　[Lean 声明与证明](../checks/Inquiry.lean#L346)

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

`Recheck.Inquiry.Speech.lastWord`　[Lean 声明与证明](../checks/Inquiry.lean#L353)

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

`Recheck.Inquiry.Speech.passedAndLearned`　[Lean 声明与证明](../checks/Inquiry.lean#L359)

若发言人得知议案通过的时刻不早于表决，得知后又有发言，那么议案通过后仍有发言，且发言与知情在时间上有重合。

**范围**　在末句以前一直发言，得知以后一直知道。表决和知情的顺序由得知的内容给出。

~~~text
∀ (last learn passed : Nat), passed ≤ learn → Recheck.Inquiry.Speech.continues last learn → Recheck.Inquiry.Speech.continues last passed ∧ PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking last) (Recheck.Inquiry.Speech.aware learn)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (last learn passed : Nat), @LE.le Nat instLENat passed learn → Recheck.Inquiry.Speech.continues last learn → And (Recheck.Inquiry.Speech.continues last passed) (PhilosophyLean.Velleman.Seriousness.collision (Recheck.Inquiry.Speech.speaking last) (Recheck.Inquiry.Speech.aware learn))
~~~

</details>
