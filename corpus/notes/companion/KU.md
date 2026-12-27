# 康德的版本异文、转录与推理条件　·　KU

[校记与原典位置](../Kant-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/KU.lean)

## S1

`Recheck.KU.matchedPleasures`　[Lean 声明与证明](../checks/KU.lean#L19) · [原条 0536](../entries/03-KU.md#0536)

两种解释可以对有无利害时的愉快作出完全相同的肯定报告，一种两次都只靠形式，另一种却在有利害时仅靠获益。

**范围**　固定整套反应记录，改变其根据。第一项在两次都要求形式成立且获益无效，比只检查是否满意更强。

~~~text
∃ (p : Recheck.KU.Pleasure), ∃ (q : Recheck.KU.Pleasure), (∀ (i : Bool), p.occurs i ↔ q.occurs i) ∧ Recheck.KU.unchanged p ∧ Recheck.KU.unchanged q ∧ Recheck.KU.formAlone p ∧ q.gain true ∧ ¬q.form true ∧ ¬Recheck.KU.formAlone q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists Recheck.KU.Pleasure fun (p : Recheck.KU.Pleasure) => @Exists Recheck.KU.Pleasure fun (q : Recheck.KU.Pleasure) => And (∀ (i : Bool), Iff (p.occurs i) (q.occurs i)) (And (Recheck.KU.unchanged p) (And (Recheck.KU.unchanged q) (And (Recheck.KU.formAlone p) (And (q.gain true) (And (Not (q.form true)) (Not (Recheck.KU.formAlone q)))))))
~~~

</details>

## S2

`Recheck.KU.mixedInterest`　[Lean 声明与证明](../checks/KU.lean#L33) · [原条 0536](../entries/03-KU.md#0536)

若无利害时有愉快，且无利害时形式起作用就意味着有利害时形式仍起作用，则两种情形下愉快的有无相同。此时，两次均只靠形式，当且仅当有利害时也没有获益参与。

**范围**　即使形式的作用不变也须排除混合动机。模型只有两种可能根据，且任何获益参与只发生在有利害时。

~~~text
∀ (p : Recheck.KU.Pleasure), p.occurs false → (p.form false → p.form true) → Recheck.KU.unchanged p ∧ (Recheck.KU.formAlone p ↔ ¬p.gain true)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Recheck.KU.Pleasure), p.occurs false → (p.form false → p.form true) → And (Recheck.KU.unchanged p) (Iff (Recheck.KU.formAlone p) (Not (p.gain true)))
~~~

</details>

## S3

`Recheck.KU.sampleSize`　[Lean 声明与证明](../checks/KU.lean#L46) · [原条 0568](../entries/03-KU.md#0568)

给定两种高度，凡频数和为正，均值等式至多有一个自然数解。频数都为零则任意数都满足。

**范围**　唯一性不保证存在整数解。交叉相乘的空样本必须排除，才可以由方程读出测量的均数。

~~~text
∀ (lo hi m n : Nat), ((∀ (a b : Nat), PhilosophyLean.KantCritiques.KU.Finality.MechanicalMean lo hi m n a → PhilosophyLean.KantCritiques.KU.Finality.MechanicalMean lo hi m n b → a = b) ↔ 0 < m + n) ∧ ∀ (a : Nat), PhilosophyLean.KantCritiques.KU.Finality.MechanicalMean lo hi 0 0 a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (lo hi m n : Nat), And (Iff (∀ (a b : Nat), PhilosophyLean.KantCritiques.KU.Finality.MechanicalMean lo hi m n a → PhilosophyLean.KantCritiques.KU.Finality.MechanicalMean lo hi m n b → @Eq Nat a b) (@LT.lt Nat instLTNat 0 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) m n))) (∀ (a : Nat), PhilosophyLean.KantCritiques.KU.Finality.MechanicalMean lo hi 0 0 a)
~~~

</details>

## S4

`Recheck.KU.differentHearers`　[Lean 声明与证明](../checks/KU.lean#L63) · [原条 0581](../entries/03-KU.md#0581)

可给两个可行比例同一套排序，使 true 是唯一的最优项。又可安排两人的感受，使每人对任意两项最优比例的感受相符，而对 true 这一比例，标为 true 的人有该感受，标为 false 的人没有。

**范围**　在同一最优比例上改变两人的感受，排除了用并列最佳来说明分歧。两个比例的等级也都固定。

~~~text
∃ (rank : Bool → Nat), ∃ (felt : Bool → Bool → Prop), (∀ (p : Bool), PhilosophyLean.KantCritiques.KU.Proportion.Best (fun (x : Bool) => True) rank p ↔ p = true) ∧ (∀ (a p q : Bool), PhilosophyLean.KantCritiques.KU.Proportion.Best (fun (x : Bool) => True) rank p → PhilosophyLean.KantCritiques.KU.Proportion.Best (fun (x : Bool) => True) rank q → (felt a p ↔ felt a q)) ∧ felt true true ∧ ¬felt false true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Nat) fun (rank : Bool → Nat) => @Exists (Bool → Bool → Prop) fun (felt : Bool → Bool → Prop) => And (∀ (p : Bool), Iff (@PhilosophyLean.KantCritiques.KU.Proportion.Best Bool (fun (x : Bool) => True) rank p) (@Eq Bool p true)) (And (∀ (a p q : Bool), @PhilosophyLean.KantCritiques.KU.Proportion.Best Bool (fun (x : Bool) => True) rank p → @PhilosophyLean.KantCritiques.KU.Proportion.Best Bool (fun (x : Bool) => True) rank q → Iff (felt a p) (felt a q)) (And (felt true true) (Not (felt false true))))
~~~

</details>

## S5

`Recheck.KU.comparisonAtOnePoint`　[Lean 声明与证明](../checks/KU.lean#L84) · [原条 0581](../entries/03-KU.md#0581)

若有一个人人最优的配合，且对每个人来说各自所有最优项都给他相同感受，那么所选最优项上的人际一致，恰好取决于那一个共同最优项上的人际一致。

**范围**　只在一个共同位置比较人与人，允许别处各人感受不同。共同最优可用第 583 项的次序条件取得。

~~~text
∀ {S A : Type} (fit : A → S → Prop) (rank : A → S → Nat) (felt : A → S → Prop) (chosen : A → S) (common : S), (∀ (a : A), PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) (chosen a)) → (∀ (a : A), PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) common) → (∀ (a : A) (p q : S), PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) p → PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) q → (felt a p ↔ felt a q)) → ((∀ (a b : A), felt a (chosen a) ↔ felt b (chosen b)) ↔ ∀ (a b : A), felt a common ↔ felt b common)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S A : Type} (fit : A → S → Prop) (rank : A → S → Nat) (felt : A → S → Prop) (chosen : A → S) (common : S), (∀ (a : A), @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) (chosen a)) → (∀ (a : A), @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) common) → (∀ (a : A) (p q : S), @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) p → @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) q → Iff (felt a p) (felt a q)) → Iff (∀ (a b : A), Iff (felt a (chosen a)) (felt b (chosen b))) (∀ (a b : A), Iff (felt a common) (felt b common))
~~~

</details>

## S6

`Recheck.KU.fixedCapacity`　[Lean 声明与证明](../checks/KU.lean#L98) · [原条 0614](../entries/03-KU.md#0614)

任给自然数容量，都可令两种情形的容量同为此数。每处都以不能一次统摄所有大小为不快的充要条件，以不快并承认法则为愉快的充要条件。两处均有不快，真值为真的一处承认法则且有愉快，另一处两者皆无。

**范围**　补上原结论缺少的参数等式。把愉快与不快及承认法则相联系是一种读法，仍无从靠容量选择版本异文。

~~~text
∀ (s : Nat), ∃ (cap : Bool → Nat), ∃ (pain : Bool → Prop), ∃ (law : Bool → Prop), ∃ (joy : Bool → Prop), (∀ (w : Bool), cap w = s ∧ (pain w ↔ PhilosophyLean.KantCritiques.KU.Discord.Inadequate (PhilosophyLean.KantCritiques.KU.Estimate.Together (cap w))) ∧ (joy w ↔ pain w ∧ law w) ∧ pain w) ∧ law true ∧ ¬law false ∧ joy true ∧ ¬joy false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s : Nat), @Exists (Bool → Nat) fun (cap : Bool → Nat) => @Exists (Bool → Prop) fun (pain : Bool → Prop) => @Exists (Bool → Prop) fun (law : Bool → Prop) => @Exists (Bool → Prop) fun (joy : Bool → Prop) => And (∀ (w : Bool), And (@Eq Nat (cap w) s) (And (Iff (pain w) (PhilosophyLean.KantCritiques.KU.Discord.Inadequate (PhilosophyLean.KantCritiques.KU.Estimate.Together (cap w)))) (And (Iff (joy w) (And (pain w) (law w))) (pain w)))) (And (law true) (And (Not (law false)) (And (joy true) (Not (joy false)))))
~~~

</details>

## S7

`Recheck.KU.possibleClarification`　[Lean 声明与证明](../checks/KU.lean#L109) · [原条 0672](../entries/03-KU.md#0672)

可以在三个相关域各有一项的鉴赏模型中同时满足共同条件、纯鉴赏、四项解说和示范性的要求。示范性要求蕴涵有根据，凡可规定者都能在某一情形下澄清，且根据若在当前情形 false 中澄清，便会有概念参与。唯一的候选项在情形 true 中能澄清，且没有哪个根据不可规定。

**范围**　只排除当前的概念规定，放开“别处澄清就已规定当前判断”。这时连有根据也不保证有不可规定的根据。

~~~text
∃ (t : PhilosophyLean.KantCritiques.KU.Taste Unit Unit Unit), ∃ (g : Unit → Prop), ∃ (spec : Unit → Prop), ∃ (clear : Unit → Bool → Prop), PhilosophyLean.KantCritiques.KU.Common t ∧ PhilosophyLean.KantCritiques.KU.Pure t () () ∧ PhilosophyLean.KantCritiques.KU.Accounted t () () ∧ PhilosophyLean.KantCritiques.KU.Exemplary t () ∧ (PhilosophyLean.KantCritiques.KU.Exemplary t () → ∃ (x : Unit), g x) ∧ (∀ (x : Unit), spec x → ∃ (w : Bool), clear x w) ∧ (∀ (x : Unit), g x → clear x false → t.concept () ()) ∧ clear () true ∧ ¬∃ (x : Unit), g x ∧ ¬spec x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.KantCritiques.KU.Taste Unit Unit Unit) fun (t : PhilosophyLean.KantCritiques.KU.Taste Unit Unit Unit) => @Exists (Unit → Prop) fun (g : Unit → Prop) => @Exists (Unit → Prop) fun (spec : Unit → Prop) => @Exists (Unit → Bool → Prop) fun (clear : Unit → Bool → Prop) => And (@PhilosophyLean.KantCritiques.KU.Common Unit Unit Unit t) (And (@PhilosophyLean.KantCritiques.KU.Pure Unit Unit Unit t Unit.unit Unit.unit) (And (@PhilosophyLean.KantCritiques.KU.Accounted Unit Unit Unit t Unit.unit Unit.unit) (And (@PhilosophyLean.KantCritiques.KU.Exemplary Unit Unit Unit t Unit.unit) (And (@PhilosophyLean.KantCritiques.KU.Exemplary Unit Unit Unit t Unit.unit → @Exists Unit fun (x : Unit) => g x) (And (∀ (x : Unit), spec x → @Exists Bool fun (w : Bool) => clear x w) (And (∀ (x : Unit), g x → clear x false → @PhilosophyLean.KantCritiques.KU.Taste.concept Unit Unit Unit t Unit.unit Unit.unit) (And (clear Unit.unit true) (Not (@Exists Unit fun (x : Unit) => And (g x) (Not (spec x)))))))))))
~~~

</details>

## S8

`Recheck.KU.connectedParts`　[Lean 声明与证明](../checks/KU.lean#L124) · [原条 0712](../entries/03-KU.md#0712)

所有不同部分彼此有正长形成路径，恰好当没有一个非空又不含全部部分的集合能对形成关系封闭。

**范围**　逆向从一部分出发收集所有能到达的部分。与服务整体、彼此产生具体如何发生等条件分开检验。

~~~text
∀ {X : Type} (p : PhilosophyLean.KantCritiques.KU.Product X), PhilosophyLean.KantCritiques.KU.Teleology.Together p ↔ ∀ (U : X → Prop), (∃ (x : X), U x) → (∃ (y : X), ¬U y) → ¬∀ (a b : X), U a → p.forms a b → U b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (p : PhilosophyLean.KantCritiques.KU.Product X), Iff (@PhilosophyLean.KantCritiques.KU.Teleology.Together X p) (∀ (U : X → Prop), (@Exists X fun (x : X) => U x) → (@Exists X fun (y : X) => Not (U y)) → Not (∀ (a b : X), U a → @PhilosophyLean.KantCritiques.KU.Product.forms X p a b → U b))
~~~

</details>

## S9

`Recheck.KU.examplesOfUnity`　[Lean 声明与证明](../checks/KU.lean#L145) · [原条 0712](../entries/03-KU.md#0712)

两部分彼此形成的例子符合这个整体连通条件。钟不符合。即使旧的组织条件成立，两对分离的部分也构成一个直接反例。

**范围**　在旧定义自己的例子上同时检验新旧要求。没有把路径连通当作生命的充分条件。

~~~text
PhilosophyLean.KantCritiques.KU.Teleology.Together PhilosophyLean.KantCritiques.KU.reciprocalParts ∧ ¬PhilosophyLean.KantCritiques.KU.Teleology.Together PhilosophyLean.KantCritiques.KU.watch ∧ PhilosophyLean.KantCritiques.KU.Organized PhilosophyLean.KantCritiques.KU.Teleology.pairs ∧ ¬PhilosophyLean.KantCritiques.KU.Teleology.Together PhilosophyLean.KantCritiques.KU.Teleology.pairs
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.KantCritiques.KU.Teleology.Together Bool PhilosophyLean.KantCritiques.KU.reciprocalParts) (And (Not (@PhilosophyLean.KantCritiques.KU.Teleology.Together Bool PhilosophyLean.KantCritiques.KU.watch)) (And (@PhilosophyLean.KantCritiques.KU.Organized (Prod Bool Bool) PhilosophyLean.KantCritiques.KU.Teleology.pairs) (Not (@PhilosophyLean.KantCritiques.KU.Teleology.Together (Prod Bool Bool) PhilosophyLean.KantCritiques.KU.Teleology.pairs))))
~~~

</details>

## S10

`Recheck.KU.honestAndUncertain`　[Lean 声明与证明](../checks/KU.lean#L165) · [原条 0729](../entries/03-KU.md#0729)

可取一项合规、有道德价值且不以幸福为动机的行动，并在两个情形上作如下安排。所考虑的情形都排除神和来世，有的有局部帮助，有的没有。按两种读法，在任何情形下，终极目的实现都须有局部帮助。第一种（true）在所考虑的情形中有实现的例子，第二种（false）没有。

**范围**　《判断力批判》§87。若要从局部助益的不可靠推到终极目的的不可能，须检查两种读法的具体条件。这里记录所考虑的可能性。

~~~text
∃ (d : PhilosophyLean.KantCritiques.KpV.Deed), ∃ (openTo : Bool → Prop), ∃ (author : Bool → Prop), ∃ (laterLife : Bool → Prop), ∃ (help : Bool → Prop), ∃ (fulfillment : Bool → Bool → Prop), d.conforms ∧ PhilosophyLean.KantCritiques.KpV.Worth d ∧ ¬PhilosophyLean.KantCritiques.KpV.HappinessMotive d ∧ Recheck.KU.excludes openTo author laterLife ∧ (∃ (w : Bool), openTo w ∧ help w) ∧ (∃ (w : Bool), openTo w ∧ ¬help w) ∧ (∀ (reading w : Bool), fulfillment reading w → help w) ∧ (∃ (w : Bool), openTo w ∧ fulfillment true w) ∧ ¬∃ (w : Bool), openTo w ∧ fulfillment false w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists PhilosophyLean.KantCritiques.KpV.Deed fun (d : PhilosophyLean.KantCritiques.KpV.Deed) => @Exists (Bool → Prop) fun (openTo : Bool → Prop) => @Exists (Bool → Prop) fun (author : Bool → Prop) => @Exists (Bool → Prop) fun (laterLife : Bool → Prop) => @Exists (Bool → Prop) fun (help : Bool → Prop) => @Exists (Bool → Bool → Prop) fun (fulfillment : Bool → Bool → Prop) => And d.conforms (And (PhilosophyLean.KantCritiques.KpV.Worth d) (And (Not (PhilosophyLean.KantCritiques.KpV.HappinessMotive d)) (And (@Recheck.KU.excludes Bool openTo author laterLife) (And (@Exists Bool fun (w : Bool) => And (openTo w) (help w)) (And (@Exists Bool fun (w : Bool) => And (openTo w) (Not (help w))) (And (∀ (reading w : Bool), fulfillment reading w → help w) (And (@Exists Bool fun (w : Bool) => And (openTo w) (fulfillment true w)) (Not (@Exists Bool fun (w : Bool) => And (openTo w) (fulfillment false w))))))))))
~~~

</details>

## S11

`Recheck.KU.hopeAndOrder`　[Lean 声明与证明](../checks/KU.lean#L181) · [原条 0729](../entries/03-KU.md#0729)

若在考虑范围内，终极目的实现须有规律的配合，而这种配合又须有道德世界原因，则有以下两项结论。只要所考虑的情形非空且其中处处排除神与来世，就没有一种这样的情形能实现终极目的。若范围内有实现情形，便至少有一种实现情形也容许这个原因。

**范围**　第二步的因果要求比偶尔受惠强。证明没有使用排除来世这一半，所需条件可从证明体看出。后一句是另起的条件句，不要求同时维持矛盾信念。

~~~text
∀ {W : Type} (openTo author laterLife fulfills regular : W → Prop), (∀ (w : W), openTo w → fulfills w → regular w) → (∀ (w : W), openTo w → regular w → author w) → (Recheck.KU.excludes openTo author laterLife → ¬∃ (w : W), openTo w ∧ fulfills w) ∧ ((∃ (w : W), openTo w ∧ fulfills w) → ∃ (w : W), openTo w ∧ fulfills w ∧ author w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (openTo author laterLife fulfills regular : W → Prop), (∀ (w : W), openTo w → fulfills w → regular w) → (∀ (w : W), openTo w → regular w → author w) → And (@Recheck.KU.excludes W openTo author laterLife → Not (@Exists W fun (w : W) => And (openTo w) (fulfills w))) ((@Exists W fun (w : W) => And (openTo w) (fulfills w)) → @Exists W fun (w : W) => And (openTo w) (And (fulfills w) (author w)))
~~~

</details>

## S12

`Recheck.KU.rootlessReport`　[Lean 声明与证明](../checks/KU.lean#L191) · [原条 0733](../entries/03-KU.md#0733)

即使确有一条非空传报链，亲见者均会报告，传报也不漏，仍可人人有报告而无人亲见。

**范围**　在无人亲见时第一条空真。要把报告追溯到有经验来源的见证，须限制报告怎样生成。

~~~text
∃ (first : Bool → Prop), ∃ (reports : Bool → Prop), ∃ (relays : Bool → Bool → Prop), (∀ (x : Bool), first x → reports x) ∧ (∀ (x y : Bool), relays x y → reports x → reports y) ∧ relays false true ∧ (∀ (x : Bool), reports x) ∧ ¬∃ (x : Bool), first x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (first : Bool → Prop) => @Exists (Bool → Prop) fun (reports : Bool → Prop) => @Exists (Bool → Bool → Prop) fun (relays : Bool → Bool → Prop) => And (∀ (x : Bool), first x → reports x) (And (∀ (x y : Bool), relays x y → reports x → reports y) (And (relays false true) (And (∀ (x : Bool), reports x) (Not (@Exists Bool fun (x : Bool) => first x)))))
~~~

</details>

## S13

`Recheck.KU.testimony`　[Lean 声明与证明](../checks/KU.lean#L203) · [原条 0733](../entries/03-KU.md#0733)

若报告只由亲见和有限转述生成，某人有这种报告恰好当有一名亲见者经若干次转述通到他。

**范围**　承认亲见者本人可作零次传递。生成方式防止无根的互传，但真伪仍须另查。

~~~text
∀ {S : Type} (first : S → Prop) (relays : S → S → Prop) (y : S), Recheck.KU.Passed first relays y ↔ ∃ (x : S), ∃ (n : Nat), first x ∧ PhilosophyLean.KantCritiques.KrV.Steps relays x n y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (first : S → Prop) (relays : S → S → Prop) (y : S), Iff (@Recheck.KU.Passed S first relays y) (@Exists S fun (x : S) => @Exists Nat fun (n : Nat) => And (first x) (@PhilosophyLean.KantCritiques.KrV.Steps S relays x n y))
~~~

</details>
