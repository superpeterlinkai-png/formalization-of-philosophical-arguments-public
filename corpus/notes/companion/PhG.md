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

`Recheck.PhG.reflectedUnity`　[Lean 声明与证明](../checks/PhG.lean#L94) · [原条 0809](../entries/04-PhG.md#0809)

若生命在维持个体时消解其赖以自立的对立，又在分化中形成个体，而返回的统一把经历了消解的形态保存为已扬弃的环节，最初直接的统一还没有这种保存，那么两种统一的规定有别。

**范围**　第 172 段称返回的统一为反思的统一。区别在于它把经历过的环节保存在自身中。这里的相异指两个阶段，黑格尔把经历这些阶段的生命写作同一个整体。

~~~text
∀ {P F U : Type} (maintains consumesOther dissolves takesShape : P → F → Prop) (divides : P → Prop) (p : P) (initial result : U) (asSublated : U → F → Prop), (∃ (f : F), maintains p f) → (∀ (f : F), maintains p f → consumesOther p f) → (∀ (f : F), consumesOther p f → dissolves p f) → (∀ (f : F), dissolves p f → divides p) → (∀ (q : P), divides q → ∃ (g : F), takesShape q g) → (∀ (f g : F), maintains p f → dissolves p f → takesShape p g → asSublated result f) → (∀ (f : F), ¬asSublated initial f) → (∃ (f : F), maintains p f ∧ asSublated result f) ∧ initial ≠ result
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P F U : Type} (maintains consumesOther dissolves takesShape : P → F → Prop) (divides : P → Prop) (p : P) (initial result : U) (asSublated : U → F → Prop), (@Exists F fun (f : F) => maintains p f) → (∀ (f : F), maintains p f → consumesOther p f) → (∀ (f : F), consumesOther p f → dissolves p f) → (∀ (f : F), dissolves p f → divides p) → (∀ (q : P), divides q → @Exists F fun (g : F) => takesShape q g) → (∀ (f g : F), maintains p f → dissolves p f → takesShape p g → asSublated result f) → (∀ (f : F), Not (asSublated initial f)) → And (@Exists F fun (f : F) => And (maintains p f) (asSublated result f)) (@Ne U initial result)
~~~

</details>

## S7

`Recheck.PhG.eachSeesTheOther`　[Lean 声明与证明](../checks/PhG.lean#L114) · [原条 0814](../entries/04-PhG.md#0814)

甲对乙有所要求，乙对甲也有所要求。承认的运动在两方实现时，两项要求都由双方实行，双方也各自看见对方在做自己所做的事。

**范围**　第 182 段反复说「每一方」。把两方所提的要求分别记下，既可落在同一项上，也可各有所指。这里只涉及这场行动中的相互看见。

~~~text
∀ {A D : Type} (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop), (∀ (x y : A) (d : D), enacted x y → asks x y d → does x d) → (∀ (x y : A) (d : D), enacted x y → does x d → sees x y d) → (∀ (x y : A) (d : D), sees x y d → does y d) → ∀ {a b : A}, enacted a b → enacted b a → ∀ {d e : D}, asks a b d → asks b a e → (does a d ∧ does b d ∧ sees a b d ∧ sees b a d) ∧ does b e ∧ does a e ∧ sees b a e ∧ sees a b e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A D : Type} (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop), (∀ (x y : A) (d : D), enacted x y → asks x y d → does x d) → (∀ (x y : A) (d : D), enacted x y → does x d → sees x y d) → (∀ (x y : A) (d : D), sees x y d → does y d) → ∀ {a b : A}, enacted a b → enacted b a → ∀ {d e : D}, asks a b d → asks b a e → And (And (does a d) (And (does b d) (And (sees a b d) (sees b a d)))) (And (does b e) (And (does a e) (And (sees b a e) (sees a b e))))
~~~

</details>

## S8

`Recheck.PhG.whatEachDoesOnItself`　[Lean 声明与证明](../checks/PhG.lean#L130) · [原条 0814](../entries/04-PhG.md#0814)

若独立的一方须自己对自己做另一方想在它身上做到的事，双方都独立，且各自都在对方身上实现了一项活动，那么双方也都亲自对自己实行了对方针对自己的那项活动。

**范围**　第 182 段从对方也独立来解释同一件事既是这一方的行动又是对方的行动。把在对方身上实现同单向提出要求分开，后一项不在这里预先算作实现。

~~~text
∀ {A D : Type} (independent : A → Prop) (accomplishes : A → A → D → Prop), (∀ (x y : A) (d : D), independent y → accomplishes x y d → accomplishes y y d) → ∀ {a b : A}, independent a → independent b → (∃ (d : D), accomplishes a b d) → (∃ (e : D), accomplishes b a e) → (∃ (d : D), accomplishes a b d ∧ accomplishes b b d) ∧ ∃ (e : D), accomplishes b a e ∧ accomplishes a a e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A D : Type} (independent : A → Prop) (accomplishes : A → A → D → Prop), (∀ (x y : A) (d : D), independent y → accomplishes x y d → accomplishes y y d) → ∀ {a b : A}, independent a → independent b → (@Exists D fun (d : D) => accomplishes a b d) → (@Exists D fun (e : D) => accomplishes b a e) → And (@Exists D fun (d : D) => And (accomplishes a b d) (accomplishes b b d)) (@Exists D fun (e : D) => And (accomplishes b a e) (accomplishes a a e))
~~~

</details>

## S9

`Recheck.PhG.workAsMiddle`　[Lean 声明与证明](../checks/PhG.lean#L145) · [原条 0817](../entries/04-PhG.md#0817)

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

`Recheck.PhG.workedObject`　[Lean 声明与证明](../checks/PhG.lean#L154) · [原条 0817](../entries/04-PhG.md#0817)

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

`Recheck.PhG.feelingOnReturn`　[Lean 声明与证明](../checks/PhG.lean#L163) · [原条 0838](../entries/04-PhG.md#0838)

若虔敬中意识的对象作为所感受到的东西进入意识，却还未被它用概念把握，因而对它仍是异己的，而这个对象自在地正是它自身，那么就有同一对象，对它仍异己，对我们却是它自己。

**范围**　第 217 段从对象未经概念把握说到它的异己性，第 218 段从纯粹心情返回自身说到自我感受。用两个关系分别记对它和对我们所呈现的东西。

~~~text
∀ {A O : Type} (felt grasped alienFor selfForUs : A → O → Prop) (a : A), (∃ (o : O), felt a o ∧ ¬grasped a o) → (∀ (o : O), felt a o → ¬grasped a o → alienFor a o) → (∀ (o : O), felt a o → selfForUs a o) → ∃ (o : O), felt a o ∧ alienFor a o ∧ selfForUs a o
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A O : Type} (felt grasped alienFor selfForUs : A → O → Prop) (a : A), (@Exists O fun (o : O) => And (felt a o) (Not (grasped a o))) → (∀ (o : O), felt a o → Not (grasped a o) → alienFor a o) → (∀ (o : O), felt a o → selfForUs a o) → @Exists O fun (o : O) => And (felt a o) (And (alienFor a o) (selfForUs a o))
~~~

</details>

## S12

`Recheck.PhG.withholdingAnError`　[Lean 声明与证明](../checks/PhG.lean#L173) · [原条 0855](../entries/04-PhG.md#0855)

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

`Recheck.PhG.errorsKeptBack`　[Lean 声明与证明](../checks/PhG.lean#L181) · [原条 0855](../entries/04-PhG.md#0855)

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

`Recheck.PhG.conflictInOneAct`　[Lean 声明与证明](../checks/PhG.lean#L188) · [原条 0857](../entries/04-PhG.md#0857)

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

`Recheck.PhG.enoughForEach`　[Lean 声明与证明](../checks/PhG.lean#L198) · [原条 0879](../entries/04-PhG.md#0879)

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

`Recheck.PhG.individualAndGrave`　[Lean 声明与证明](../checks/PhG.lean#L210) · [原条 0933](../entries/04-PhG.md#0933)

设所寻的个别者曾经出现，已在时间中消逝，仍远在别处，而坟墓本身在眼下可以找到，那么坟墓同所寻的个别者有别。若这种现实不能让人长久占有，那么能见到坟墓也不等于可以保有它。

**范围**　接读第 212 段与第 217 段。个别者的时间与空间规定沿用第 839 项。坟墓的可见与能否长久保有分开记。

~~~text
∀ {O T : Type} (sought : O → Prop) (appeared vanished remote presentHere presentNow : O → T → Prop) (before : T → T → Prop) (now : T) (actual lasting : O → Prop), (∀ (x : O), sought x → ∃ (t : T), before t now ∧ appeared x t ∧ remote x t) → (∀ (x : O) (t : T), sought x → before t now → appeared x t → vanished x now) → (∀ (x : O) (t : T), sought x → before t now → remote x t → remote x now) → (∀ (x : O), presentHere x now → ¬remote x now) → (∀ (x : O), presentNow x now → ¬vanished x now) → ∀ {x grave : O}, sought x → presentHere grave now → actual grave → (∀ (g : O), actual g → ¬lasting g) → (∃ (t : T), before t now ∧ appeared x t) ∧ ¬presentNow x now ∧ grave ≠ x ∧ presentHere grave now ∧ ¬lasting grave
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {O T : Type} (sought : O → Prop) (appeared vanished remote presentHere presentNow : O → T → Prop) (before : T → T → Prop) (now : T) (actual lasting : O → Prop), (∀ (x : O), sought x → @Exists T fun (t : T) => And (before t now) (And (appeared x t) (remote x t))) → (∀ (x : O) (t : T), sought x → before t now → appeared x t → vanished x now) → (∀ (x : O) (t : T), sought x → before t now → remote x t → remote x now) → (∀ (x : O), presentHere x now → Not (remote x now)) → (∀ (x : O), presentNow x now → Not (vanished x now)) → ∀ {x grave : O}, sought x → presentHere grave now → actual grave → (∀ (g : O), actual g → Not (lasting g)) → And (@Exists T fun (t : T) => And (before t now) (appeared x t)) (And (Not (presentNow x now)) (And (@Ne O grave x) (And (presentHere grave now) (Not (lasting grave)))))
~~~

</details>

## S17

`Recheck.PhG.discipline`　[Lean 声明与证明](../checks/PhG.lean#L233) · [原条 0820](../entries/04-PhG.md#0820)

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

`Recheck.PhG.formAndRemoval`　[Lean 声明与证明](../checks/PhG.lean#L243) · [原条 0819](../entries/04-PhG.md#0819)

若劳动者通过否定给物以持久的形式，能在这形式中认出自己，并且每次赋形也取消原先同他相对的形状，那么能就同一件物说出留下的是何种形式、从中认出谁的活动、取消的又是哪一个形状。

**范围**　第 195 段通过物对劳动者的独立性说明形式的持存。第 196 段把认出自己的活动同取消对立的形状连起来。两处都以正在加工的这件物为准。

~~~text
∀ {A O F : Type} (a : A) (works negates stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O → F → Prop) (recognizes removes : A → O → F → Prop) (opposed : O → F → Prop), (∃ (o : O), works a o) → (∀ (o : O), works a o → negates a o ∧ stands a o) → (∀ (o : O), negates a o → stands a o → ∃ (f : F), gives a o f) → (∀ (o : O) (f : F), stands a o → gives a o f → lasts o f) → (∀ (o : O) (f : F), gives a o f → lasts o f → recognizes a o f) → (∀ (o : O) (f : F), gives a o f → ∃ (g : F), opposed o g ∧ removes a o g) → ∃ (o : O), ∃ (f : F), ∃ (g : F), works a o ∧ gives a o f ∧ lasts o f ∧ recognizes a o f ∧ opposed o g ∧ removes a o g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A O F : Type} (a : A) (works negates stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O → F → Prop) (recognizes removes : A → O → F → Prop) (opposed : O → F → Prop), (@Exists O fun (o : O) => works a o) → (∀ (o : O), works a o → And (negates a o) (stands a o)) → (∀ (o : O), negates a o → stands a o → @Exists F fun (f : F) => gives a o f) → (∀ (o : O) (f : F), stands a o → gives a o f → lasts o f) → (∀ (o : O) (f : F), gives a o f → lasts o f → recognizes a o f) → (∀ (o : O) (f : F), gives a o f → @Exists F fun (g : F) => And (opposed o g) (removes a o g)) → @Exists O fun (o : O) => @Exists F fun (f : F) => @Exists F fun (g : F) => And (works a o) (And (gives a o f) (And (lasts o f) (And (recognizes a o f) (And (opposed o g) (removes a o g)))))
~~~

</details>
