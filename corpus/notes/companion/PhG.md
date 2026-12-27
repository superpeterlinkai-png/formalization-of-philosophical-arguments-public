# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　PhG

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/PhG.lean)

## S1

`Recheck.PhG.differentRoutes`　[Lean 声明与证明](../checks/PhG.lean#L15) · [原条 0741](../entries/04-PhG.md#0741)

只许沿同一发展关系由同一开端出发，若有两条合法历程末项相同，所保留的内容仍可有别。这里以经过或跳过一个中间项为例。

**范围**　四个阶段沿用作图的名称，边另设为能直达或经中间项。没有把任意列表当作合格的生成记录。

~~~text
∃ (n : PhilosophyLean.Spirit.Exposition.Phase → PhilosophyLean.Spirit.Exposition.Phase → Prop), ∃ (u : PhilosophyLean.Spirit.History PhilosophyLean.Spirit.Exposition.Phase), ∃ (v : PhilosophyLean.Spirit.History PhilosophyLean.Spirit.Exposition.Phase), Recheck.PhG.Route n PhilosophyLean.Spirit.Exposition.Phase.problem u ∧ Recheck.PhG.Route n PhilosophyLean.Spirit.Exposition.Phase.problem v ∧ u.result = v.result ∧ PhilosophyLean.Spirit.Retains (fun (z : PhilosophyLean.Spirit.Exposition.Phase) => z = PhilosophyLean.Spirit.Exposition.Phase.foot) u ∧ ¬PhilosophyLean.Spirit.Retains (fun (z : PhilosophyLean.Spirit.Exposition.Phase) => z = PhilosophyLean.Spirit.Exposition.Phase.foot) v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.Spirit.Exposition.Phase → PhilosophyLean.Spirit.Exposition.Phase → Prop) fun (n : PhilosophyLean.Spirit.Exposition.Phase → PhilosophyLean.Spirit.Exposition.Phase → Prop) => @Exists (PhilosophyLean.Spirit.History PhilosophyLean.Spirit.Exposition.Phase) fun (u : PhilosophyLean.Spirit.History PhilosophyLean.Spirit.Exposition.Phase) => @Exists (PhilosophyLean.Spirit.History PhilosophyLean.Spirit.Exposition.Phase) fun (v : PhilosophyLean.Spirit.History PhilosophyLean.Spirit.Exposition.Phase) => And (@Recheck.PhG.Route PhilosophyLean.Spirit.Exposition.Phase n PhilosophyLean.Spirit.Exposition.Phase.problem u) (And (@Recheck.PhG.Route PhilosophyLean.Spirit.Exposition.Phase n PhilosophyLean.Spirit.Exposition.Phase.problem v) (And (@Eq PhilosophyLean.Spirit.Exposition.Phase (@PhilosophyLean.Spirit.History.result PhilosophyLean.Spirit.Exposition.Phase u) (@PhilosophyLean.Spirit.History.result PhilosophyLean.Spirit.Exposition.Phase v)) (And (@PhilosophyLean.Spirit.Retains PhilosophyLean.Spirit.Exposition.Phase (fun (z : PhilosophyLean.Spirit.Exposition.Phase) => @Eq PhilosophyLean.Spirit.Exposition.Phase z PhilosophyLean.Spirit.Exposition.Phase.foot) u) (Not (@PhilosophyLean.Spirit.Retains PhilosophyLean.Spirit.Exposition.Phase (fun (z : PhilosophyLean.Spirit.Exposition.Phase) => @Eq PhilosophyLean.Spirit.Exposition.Phase z PhilosophyLean.Spirit.Exposition.Phase.foot) v)))))
~~~

</details>

## S2

`Recheck.PhG.throughStage`　[Lean 声明与证明](../checks/PhG.lean#L33) · [原条 0742](../entries/04-PhG.md#0742)

若终点确实能达到，且凡避开指定环节的路都到不了终点，就能到这个环节，也能从它继续到终点。

**范围**　增加可达前提以排除根本未成的历程。若指定环节恰为终点，后半允许零步。

~~~text
∀ {X : Type} {n : X → X → Prop} {a b c : X}, PhilosophyLean.Spirit.Develops n a c → ¬PhilosophyLean.Spirit.Develops (PhilosophyLean.Spirit.Immanent.Avoid n b) a c → PhilosophyLean.Spirit.Develops n a b ∧ PhilosophyLean.Spirit.Develops n b c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} {n : X → X → Prop} {a b c : X}, @PhilosophyLean.Spirit.Develops X n a c → Not (@PhilosophyLean.Spirit.Develops X (@PhilosophyLean.Spirit.Immanent.Avoid X n b) a c) → And (@PhilosophyLean.Spirit.Develops X n a b) (@PhilosophyLean.Spirit.Develops X n b c)
~~~

</details>

## S3

`Recheck.PhG.unreachable`　[Lean 声明与证明](../checks/PhG.lean#L46) · [原条 0742](../entries/04-PhG.md#0742)

在四个阶段上可给出一种关系，起点 problem 直接通到 foot，却无法到达 result。任取阶段 b，删去所有进入 b 的步子后，仍无法从 problem 到达 result。

**范围**　反例的起点有一步可走，走完却仍到不了指定终点。这里不靠整个关系为空。

~~~text
∃ (n : PhilosophyLean.Spirit.Exposition.Phase → PhilosophyLean.Spirit.Exposition.Phase → Prop), n PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.foot ∧ ¬PhilosophyLean.Spirit.Develops n PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result ∧ ∀ (b : PhilosophyLean.Spirit.Exposition.Phase), ¬PhilosophyLean.Spirit.Develops (PhilosophyLean.Spirit.Immanent.Avoid n b) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.Spirit.Exposition.Phase → PhilosophyLean.Spirit.Exposition.Phase → Prop) fun (n : PhilosophyLean.Spirit.Exposition.Phase → PhilosophyLean.Spirit.Exposition.Phase → Prop) => And (n PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.foot) (And (Not (@PhilosophyLean.Spirit.Develops PhilosophyLean.Spirit.Exposition.Phase n PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result)) (∀ (b : PhilosophyLean.Spirit.Exposition.Phase), Not (@PhilosophyLean.Spirit.Develops PhilosophyLean.Spirit.Exposition.Phase (@PhilosophyLean.Spirit.Immanent.Avoid PhilosophyLean.Spirit.Exposition.Phase n b) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result)))
~~~

</details>

## S4

`Recheck.PhG.jointOmission`　[Lean 声明与证明](../checks/PhG.lean#L59) · [原条 0762](../entries/04-PhG.md#0762)

在这份作图模型中，可以单独绕开垂足，也可以单独绕开拼方，却不能把两者都绕开。

**范围**　只对 Pass 所列边量化。任意第三种几何证法若加入，末句便需重验。

~~~text
PhilosophyLean.Spirit.Develops (PhilosophyLean.Spirit.Immanent.Avoid (PhilosophyLean.Spirit.Exposition.Pass 15 20 25) PhilosophyLean.Spirit.Exposition.Phase.foot) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result ∧ PhilosophyLean.Spirit.Develops (PhilosophyLean.Spirit.Immanent.Avoid (PhilosophyLean.Spirit.Exposition.Pass 15 20 25) PhilosophyLean.Spirit.Exposition.Phase.square) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result ∧ ¬PhilosophyLean.Spirit.Develops (PhilosophyLean.Spirit.Immanent.Avoid (PhilosophyLean.Spirit.Immanent.Avoid (PhilosophyLean.Spirit.Exposition.Pass 15 20 25) PhilosophyLean.Spirit.Exposition.Phase.foot) PhilosophyLean.Spirit.Exposition.Phase.square) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.Spirit.Develops PhilosophyLean.Spirit.Exposition.Phase (@PhilosophyLean.Spirit.Immanent.Avoid PhilosophyLean.Spirit.Exposition.Phase (PhilosophyLean.Spirit.Exposition.Pass 15 20 25) PhilosophyLean.Spirit.Exposition.Phase.foot) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result) (And (@PhilosophyLean.Spirit.Develops PhilosophyLean.Spirit.Exposition.Phase (@PhilosophyLean.Spirit.Immanent.Avoid PhilosophyLean.Spirit.Exposition.Phase (PhilosophyLean.Spirit.Exposition.Pass 15 20 25) PhilosophyLean.Spirit.Exposition.Phase.square) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result) (Not (@PhilosophyLean.Spirit.Develops PhilosophyLean.Spirit.Exposition.Phase (@PhilosophyLean.Spirit.Immanent.Avoid PhilosophyLean.Spirit.Exposition.Phase (@PhilosophyLean.Spirit.Immanent.Avoid PhilosophyLean.Spirit.Exposition.Phase (PhilosophyLean.Spirit.Exposition.Pass 15 20 25) PhilosophyLean.Spirit.Exposition.Phase.foot) PhilosophyLean.Spirit.Exposition.Phase.square) PhilosophyLean.Spirit.Exposition.Phase.problem PhilosophyLean.Spirit.Exposition.Phase.result)))
~~~

</details>

## S5

`Recheck.PhG.oppositeSides`　[Lean 声明与证明](../checks/PhG.lean#L78) · [原条 0801](../entries/04-PhG.md#0801)

即使要求反转后必换世界标记，每处都有相反项，仍能有两种不相同的标记法。再固定一处的标记就只剩一种。

**范围**　这回世界参数真正限制了计算。它只显示一个标签怎样传到另一端，两个实体世界的存在仍没有从中推出。

~~~text
(∃ (p : Bool → Bool), ∃ (q : Bool → Bool), (∀ (i : Bool), p (PhilosophyLean.Spirit.InvertedWorld.opposite i) = !p i) ∧ (∀ (i : Bool), q (PhilosophyLean.Spirit.InvertedWorld.opposite i) = !q i) ∧ ∀ (i : Bool), p i ≠ q i) ∧ ∀ (p q : Bool → Bool), (∀ (i : Bool), p (PhilosophyLean.Spirit.InvertedWorld.opposite i) = !p i) → (∀ (i : Bool), q (PhilosophyLean.Spirit.InvertedWorld.opposite i) = !q i) → p false = q false → p = q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Exists (Bool → Bool) fun (p : Bool → Bool) => @Exists (Bool → Bool) fun (q : Bool → Bool) => And (∀ (i : Bool), @Eq Bool (p (PhilosophyLean.Spirit.InvertedWorld.opposite i)) (not (p i))) (And (∀ (i : Bool), @Eq Bool (q (PhilosophyLean.Spirit.InvertedWorld.opposite i)) (not (q i))) (∀ (i : Bool), @Ne Bool (p i) (q i)))) (∀ (p q : Bool → Bool), (∀ (i : Bool), @Eq Bool (p (PhilosophyLean.Spirit.InvertedWorld.opposite i)) (not (p i))) → (∀ (i : Bool), @Eq Bool (q (PhilosophyLean.Spirit.InvertedWorld.opposite i)) (not (q i))) → @Eq Bool (p false) (q false) → @Eq (Bool → Bool) p q)
~~~

</details>

## S6

`Recheck.PhG.cyclesWithoutReversal`　[Lean 声明与证明](../checks/PhG.lean#L94) · [原条 0809](../entries/04-PhG.md#0809)

在四个布尔对上可给出成形和消解两种关系，每项在两种关系中都有来路与去向，两种关系都无自环，且任一成形边的反向都不属于消解。

**范围**　成形只变第一位，消解只变第二位。四项中没有空项或自环，显示第 809 项的量词没有把两种变化的对象配在一起。

~~~text
∃ (f : Bool × Bool → Bool × Bool → Prop), ∃ (g : Bool × Bool → Bool × Bool → Prop), PhilosophyLean.Spirit.SelfConsciousness.LifeCycle f g ∧ (∀ (x : Bool × Bool), (∃ (y : Bool × Bool), f x y) ∧ ∃ (y : Bool × Bool), g x y) ∧ (∀ (x : Bool × Bool), ¬f x x ∧ ¬g x x) ∧ ∀ (x y : Bool × Bool), f x y → ¬g y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Prod Bool Bool → Prod Bool Bool → Prop) fun (f : Prod Bool Bool → Prod Bool Bool → Prop) => @Exists (Prod Bool Bool → Prod Bool Bool → Prop) fun (g : Prod Bool Bool → Prod Bool Bool → Prop) => And (@PhilosophyLean.Spirit.SelfConsciousness.LifeCycle (Prod Bool Bool) f g) (And (∀ (x : Prod Bool Bool), And (@Exists (Prod Bool Bool) fun (y : Prod Bool Bool) => f x y) (@Exists (Prod Bool Bool) fun (y : Prod Bool Bool) => g x y)) (And (∀ (x : Prod Bool Bool), And (Not (f x x)) (Not (g x x))) (∀ (x y : Prod Bool Bool), f x y → Not (g y x))))
~~~

</details>

## S7

`Recheck.PhG.mutualUnseen`　[Lean 声明与证明](../checks/PhG.lean#L120) · [原条 0814](../entries/04-PhG.md#0814)

双方确实各承认对方，而且双方对自己看见的回应没有误判，仍能只有一方看见对方的回应。

**范围**　perceives 仅指见到承认的回报。可靠不等于全能看见。由双向到双方都知道双向还需一项条件。

~~~text
∃ (r : Bool → Bool → Prop), ∃ (p : Bool → Bool → Prop), PhilosophyLean.Spirit.SelfConsciousness.MutualRecognition r true false ∧ (∀ (a b : Bool), p a b → r b a) ∧ p true false ∧ ¬p false true ∧ ¬Recheck.PhG.awarePair r p true false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (r : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (p : Bool → Bool → Prop) => And (@PhilosophyLean.Spirit.SelfConsciousness.MutualRecognition Bool r true false) (And (∀ (a b : Bool), p a b → r b a) (And (p true false) (And (Not (p false true)) (Not (@Recheck.PhG.awarePair Bool r p true false)))))
~~~

</details>

## S8

`Recheck.PhG.noticeEach`　[Lean 声明与证明](../checks/PhG.lean#L128) · [原条 0814](../entries/04-PhG.md#0814)

只要求对每一对已经双向承认的人都能相互看出回应，恰好等于在每一对中双向承认足以推出一方看见回应。

**范围**　后一条件仍对所有有序对量化，换位就得到另一方。若只取主人作第一人，换位这一步便不能用。

~~~text
∀ {A : Type} (r p : A → A → Prop), (∀ (a b : A), PhilosophyLean.Spirit.SelfConsciousness.MutualRecognition r a b → Recheck.PhG.awarePair r p a b) ↔ ∀ (a b : A), PhilosophyLean.Spirit.SelfConsciousness.MutualRecognition r a b → p a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (r p : A → A → Prop), Iff (∀ (a b : A), @PhilosophyLean.Spirit.SelfConsciousness.MutualRecognition A r a b → @Recheck.PhG.awarePair A r p a b) (∀ (a b : A), @PhilosophyLean.Spirit.SelfConsciousness.MutualRecognition A r a b → p a b)
~~~

</details>

## S9

`Recheck.PhG.workAsMiddle`　[Lean 声明与证明](../checks/PhG.lean#L137) · [原条 0817](../entries/04-PhG.md#0817)

只看服役者加工而主人不加工时的享用，两种解释都符合记录。若拿掉服役者的加工，只有一种会失去主人享用这一结果。

**范围**　真假下标改变有无加工，保留主人的不加工。原句的一次并存还没有给出这种依赖。

~~~text
∃ (worker : Bool → Prop), ∃ (lord : Bool → Prop), ∃ (f : Bool → Prop), ∃ (g : Bool → Prop), (∀ (w : Bool), worker w ↔ w = true) ∧ (∀ (w : Bool), ¬lord w) ∧ (worker true ∧ ¬lord true ∧ f true ∧ g true) ∧ Recheck.PhG.throughWork f ∧ ¬Recheck.PhG.throughWork g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (worker : Bool → Prop) => @Exists (Bool → Prop) fun (lord : Bool → Prop) => @Exists (Bool → Prop) fun (f : Bool → Prop) => @Exists (Bool → Prop) fun (g : Bool → Prop) => And (∀ (w : Bool), Iff (worker w) (@Eq Bool w true)) (And (∀ (w : Bool), Not (lord w)) (And (And (worker true) (And (Not (lord true)) (And (f true) (g true)))) (And (Recheck.PhG.throughWork f) (Not (Recheck.PhG.throughWork g)))))
~~~

</details>

## S10

`Recheck.PhG.workedObject`　[Lean 声明与证明](../checks/PhG.lean#L146) · [原条 0817](../entries/04-PhG.md#0817)

若主人享用须有已经加工的物，加工只能出于二者之一，而主人不加工，那么每次享用都以服役者加工为条件。两场合只在第一场有劳动且第一场有享用，便满足依赖检验。

**范围**　“只有这两人能加工”显式排除了现成存货和第三人等解释。这里给必要条件，尚未证明加工总能带来享用。

~~~text
∀ (serves lord formed enjoy : Bool → Prop), (∀ (w : Bool), enjoy w → formed w) → (∀ (w : Bool), formed w → serves w ∨ lord w) → (∀ (w : Bool), ¬lord w) → ¬serves false → enjoy true → (∀ (w : Bool), enjoy w → serves w) ∧ serves true ∧ Recheck.PhG.throughWork enjoy
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (serves lord formed enjoy : Bool → Prop), (∀ (w : Bool), enjoy w → formed w) → (∀ (w : Bool), formed w → Or (serves w) (lord w)) → (∀ (w : Bool), Not (lord w)) → Not (serves false) → enjoy true → And (∀ (w : Bool), enjoy w → serves w) (And (serves true) (Recheck.PhG.throughWork enjoy))
~~~

</details>

## S11

`Recheck.PhG.opposedAndIdentified`　[Lean 声明与证明](../checks/PhG.lean#L155) · [原条 0838](../entries/04-PhG.md#0838)

可在两种情形中安排两个当事人与一个形象。只有标为 true 的当事人处于对立中，且唯一的形象确实出现。每种情形中它都只属于一人，在情形 true 中属于当事人 true，在情形 false 中不属于 true 而属于 false。

**范围**　以归属试读认同，补上排中律没有提供的两份见证。每个安排里恰有一人同这形象相属，对立条件固定且确有不对立者。

~~~text
∃ (opposed : Bool → Prop), ∃ (shape : Unit → Prop), ∃ (belongs : Bool → Unit → Bool → Prop), opposed true ∧ ¬opposed false ∧ shape () ∧ (∀ (w : Bool), ∃ (a : Bool), belongs w () a ∧ ∀ (b : Bool), belongs w () b → b = a) ∧ belongs true () true ∧ ¬belongs false () true ∧ belongs false () false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (opposed : Bool → Prop) => @Exists (Unit → Prop) fun (shape : Unit → Prop) => @Exists (Bool → Unit → Bool → Prop) fun (belongs : Bool → Unit → Bool → Prop) => And (opposed true) (And (Not (opposed false)) (And (shape Unit.unit) (And (∀ (w : Bool), @Exists Bool fun (a : Bool) => And (belongs w Unit.unit a) (∀ (b : Bool), belongs w Unit.unit b → @Eq Bool b a)) (And (belongs true Unit.unit true) (And (Not (belongs false Unit.unit true)) (belongs false Unit.unit false))))))
~~~

</details>

## S12

`Recheck.PhG.withholdingAnError`　[Lean 声明与证明](../checks/PhG.lean#L165) · [原条 0855](../entries/04-PhG.md#0855)

可以有一件自己确信却不真的事，仍有人只说自己相信的，确实说了一件事，而且所说全真。

**范围**　他没有说出所信的另一件事。去掉“相信的全说”后，原反例前提没有保证说出错误。

~~~text
∃ (trueOf : Bool → Prop), ∃ (convinced : Bool → Prop), ∃ (says : Bool → Prop), (∀ (x : Bool), says x → convinced x) ∧ (∃ (x : Bool), convinced x ∧ ¬trueOf x ∧ ¬says x) ∧ (∃ (y : Bool), says y) ∧ ∀ (z : Bool), says z → trueOf z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (trueOf : Bool → Prop) => @Exists (Bool → Prop) fun (convinced : Bool → Prop) => @Exists (Bool → Prop) fun (says : Bool → Prop) => And (∀ (x : Bool), says x → convinced x) (And (@Exists Bool fun (x : Bool) => And (convinced x) (And (Not (trueOf x)) (Not (says x)))) (And (@Exists Bool fun (y : Bool) => says y) (∀ (z : Bool), says z → trueOf z)))
~~~

</details>

## S13

`Recheck.PhG.errorsKeptBack`　[Lean 声明与证明](../checks/PhG.lean#L173) · [原条 0855](../entries/04-PhG.md#0855)

只说自己相信的话时，说出的全是真的，当且仅当一切误信之事都没有说出。

**范围**　所述事情的真假按通常经典逻辑。无需假定每件确信之事都说了，关注的是误信与开口有无相交。

~~~text
∀ {X : Type} (trueOf convinced says : X → Prop), (∀ (x : X), says x → convinced x) → ((∀ (x : X), says x → trueOf x) ↔ ∀ (x : X), convinced x → ¬trueOf x → ¬says x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (trueOf convinced says : X → Prop), (∀ (x : X), says x → convinced x) → Iff (∀ (x : X), says x → trueOf x) (∀ (x : X), convinced x → Not (trueOf x) → Not (says x))
~~~

</details>

## S14

`Recheck.PhG.conflictInOneAct`　[Lean 声明与证明](../checks/PhG.lean#L180) · [原条 0857](../entries/04-PhG.md#0857)

若人法对这次行动作肯定判断而神法否定，就没有与这两法逐项都等值的判准。另可在两个布尔项上安排两法，使它们对 true 分别肯定和否定，对 false 则都肯定。

**范围**　后半直接构造局部冲突与别处相合，撤销第 857 项把一切合人的法者都排除于神的法之外的要求。没有论证冲突怎样发生。

~~~text
∀ {X : Type} (human divine : X → Prop) (act : X), human act → ¬divine act → (¬∃ (law : X → Prop), PhilosophyLean.Spirit.Embodies (fun (i : Bool) => if i = true then human else divine) law) ∧ ∃ (h : Bool → Prop), ∃ (d : Bool → Prop), h true ∧ ¬d true ∧ h false ∧ d false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (human divine : X → Prop) (act : X), human act → Not (divine act) → And (Not (@Exists (X → Prop) fun (law : X → Prop) => @PhilosophyLean.Spirit.Embodies X Bool (fun (i : Bool) => @ite (X → Prop) (@Eq Bool i true) (instDecidableEqBool i true) human divine) law)) (@Exists (Bool → Prop) fun (h : Bool → Prop) => @Exists (Bool → Prop) fun (d : Bool → Prop) => And (h true) (And (Not (d true)) (And (h false) (d false))))
~~~

</details>

## S15

`Recheck.PhG.enoughForEach`　[Lean 声明与证明](../checks/PhG.lean#L190) · [原条 0879](../entries/04-PhG.md#0879)

任给两人的自然数需求量，都有一项分配使两人所得相等且各自所得不少于所需。两人所需不同时，按各自所需原数分配就不构成等分。

**范围**　取两人需要的总和作每一份，没有预算约束。它让“正好给所需”在第 879 项里所起的作用显出。

~~~text
∀ (need : Bool → Nat), (∃ (allocation : Bool → Nat), PhilosophyLean.Spirit.Passage.EqualShares allocation ∧ ∀ (a : Bool), need a ≤ allocation a) ∧ (need true ≠ need false → ¬PhilosophyLean.Spirit.Passage.EqualShares need)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (need : Bool → Nat), And (@Exists (Bool → Nat) fun (allocation : Bool → Nat) => And (@PhilosophyLean.Spirit.Passage.EqualShares Bool allocation) (∀ (a : Bool), @LE.le Nat instLENat (need a) (allocation a))) (@Ne Nat (need true) (need false) → Not (@PhilosophyLean.Spirit.Passage.EqualShares Bool need))
~~~

</details>

## S16

`Recheck.PhG.shapeAndOwner`　[Lean 声明与证明](../checks/PhG.lean#L202) · [原条 0933](../entries/04-PhG.md#0933)

可设唯一一个形象确实出现，每种情形给它指定一个所属者。在情形 true 中它属于 true，在情形 false 中不属于 true，因而没有仅凭该形象就能判断它是否属于 true 的读法。

**范围**　第 838 项补证所用的见证在这里改作对第 933 项合取的非空检验，归属并未由形象自身给出。

~~~text
∃ (shape : Unit → Prop), ∃ (owner : Bool → Unit → Bool), shape () ∧ owner true () = true ∧ owner false () ≠ true ∧ ¬PhilosophyLean.Spirit.Expresses (fun (x : Bool) => ()) fun (w : Bool) => owner w () = true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Prop) fun (shape : Unit → Prop) => @Exists (Bool → Unit → Bool) fun (owner : Bool → Unit → Bool) => And (shape Unit.unit) (And (@Eq Bool (owner true Unit.unit) true) (And (@Ne Bool (owner false Unit.unit) true) (Not (@PhilosophyLean.Spirit.Expresses Bool Unit (fun (x : Bool) => Unit.unit) fun (w : Bool) => @Eq Bool (owner w Unit.unit) true))))
~~~

</details>

## S17

`Recheck.PhG.discipline`　[Lean 声明与证明](../checks/PhG.lean#L215) · [原条 0820](../entries/04-PhG.md#0820)

在已经同时服役和塑形的范围，至少有一项真正做成时，每一项都达到三者结合的标准，恰好要求全局的震动。若只取局部成功，仍不能推出所有范围都已受这种训练。

**范围**　把对全体存在的震动写作一个条件，服役和塑形随工作而变。三者相联的解释在这里仍按定义，另行证明的是实际发生和范围。

~~~text
∀ {X : Type} (shaken : Prop) (service forms : X → Prop), (∃ (x : X), service x ∧ forms x) → ((∀ (x : X), service x → forms x → Recheck.PhG.transformed shaken service forms x) ↔ shaken) ∧ ∃ (s : Bool → Prop), ∃ (f : Bool → Prop), Recheck.PhG.transformed True s f true ∧ ¬Recheck.PhG.transformed True s f false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (shaken : Prop) (service forms : X → Prop), (@Exists X fun (x : X) => And (service x) (forms x)) → And (Iff (∀ (x : X), service x → forms x → @Recheck.PhG.transformed X shaken service forms x) shaken) (@Exists (Bool → Prop) fun (s : Bool → Prop) => @Exists (Bool → Prop) fun (f : Bool → Prop) => And (@Recheck.PhG.transformed Bool True s f true) (Not (@Recheck.PhG.transformed Bool True s f false)))
~~~

</details>

## S18

`Recheck.PhG.enduringAndRecognized`　[Lean 声明与证明](../checks/PhG.lean#L232) · [原条 0819](../entries/04-PhG.md#0819)

若一人把每件交给他的物都塑形，且至少留下一件，则存在塑形后仍在的物。另有一例，即使规定只能认出留存的成品，实际也未认出自己留下的作品。

**范围**　后半构造固定一人一物仍未认出的例子。存留是重认的条件，“在所成形的东西中看到自己”还须独立说明。

~~~text
∀ {X A : Type} (m : Recheck.PhG.Making A X) (a : A), (∀ (x : X), m.ready x → m.shapes a x) → (∃ (x : X), m.ready x ∧ m.survives x) → PhilosophyLean.Spirit.SelfConsciousness.LastingForm m.survives (m.shapes a) ∧ ∃ (d : Recheck.PhG.Making Unit Unit), d.ready () ∧ d.shapes () () ∧ d.survives () ∧ (∀ (i x : Unit), d.recognizes i x → d.shapes i x ∧ d.survives x) ∧ ¬d.recognizes () ()
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X A : Type} (m : Recheck.PhG.Making A X) (a : A), (∀ (x : X), @Recheck.PhG.Making.ready A X m x → @Recheck.PhG.Making.shapes A X m a x) → (@Exists X fun (x : X) => And (@Recheck.PhG.Making.ready A X m x) (@Recheck.PhG.Making.survives A X m x)) → And (@PhilosophyLean.Spirit.SelfConsciousness.LastingForm X (@Recheck.PhG.Making.survives A X m) (@Recheck.PhG.Making.shapes A X m a)) (@Exists (Recheck.PhG.Making Unit Unit) fun (d : Recheck.PhG.Making Unit Unit) => And (@Recheck.PhG.Making.ready Unit Unit d Unit.unit) (And (@Recheck.PhG.Making.shapes Unit Unit d Unit.unit Unit.unit) (And (@Recheck.PhG.Making.survives Unit Unit d Unit.unit) (And (∀ (i x : Unit), @Recheck.PhG.Making.recognizes Unit Unit d i x → And (@Recheck.PhG.Making.shapes Unit Unit d i x) (@Recheck.PhG.Making.survives Unit Unit d x)) (Not (@Recheck.PhG.Making.recognizes Unit Unit d Unit.unit Unit.unit))))))
~~~

</details>
