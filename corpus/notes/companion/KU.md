# 康德的版本异文、转录与推理条件　·　KU

[校记与原典位置](../Kant-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/KU.lean)

## S1

`Recheck.KU.palaceAndPossession`　[Lean 声明与证明](../checks/KU.lean#L9) · [原条 0536](../entries/03-KU.md#0536)

若观看者对宫殿的表象满意而无意得到它，便不能从他的满意推出他想得到宫殿。

**范围**　AA V 204–205。康德论及对象存在与否，取得宫殿只取这一例中的一面。此处的观看者既满意又无意获得宫殿，两项均列作条件。

~~~text
∀ (delighted seeksPossession : Prop), delighted → ¬seeksPossession → ¬(delighted → seeksPossession)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (delighted seeksPossession : Prop), delighted → Not seeksPossession → Not (delighted → seeksPossession)
~~~

</details>

## S2

`Recheck.KU.impartialAppraisal`　[Lean 声明与证明](../checks/KU.lean#L14) · [原条 0536](../entries/03-KU.md#0536)

若任何掺入利害的美的判断都偏私，偏私就排除纯粹性，那么纯粹的美的判断不掺入利害。

**范围**　AA V 205。指利害参与规定这次判断。

~~~text
∀ {J : Type} (interested partiality pure : J → Prop), (∀ (j : J), interested j → partiality j) → (∀ (j : J), partiality j → ¬pure j) → ∀ (j : J), pure j → ¬interested j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {J : Type} (interested partiality pure : J → Prop), (∀ (j : J), interested j → partiality j) → (∀ (j : J), partiality j → Not (pure j)) → ∀ (j : J), pure j → Not (interested j)
~~~

</details>

## S3

`Recheck.KU.sampleSize`　[Lean 声明与证明](../checks/KU.lean#L20) · [原条 0568](../entries/03-KU.md#0568)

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

`Recheck.KU.attunementByFeeling`　[Lean 声明与证明](../checks/KU.lean#L37) · [原条 0581](../entries/03-KU.md#0581)

若有一种最有利于一般认识的调谐，每种这样的调谐又只能由感受确定，就有一种能由感受确定的最有利的调谐。

**范围**　AA V 238–239。byFeeling 在这里指只由感受、无须借助概念来确定。康德断定有这种调谐。下项另以等级重建最适条件。

~~~text
∀ {S : Type} (optimal byFeeling : S → Prop), (∃ (s : S), optimal s) → (∀ (s : S), optimal s → byFeeling s) → ∃ (s : S), optimal s ∧ byFeeling s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (optimal byFeeling : S → Prop), (@Exists S fun (s : S) => optimal s) → (∀ (s : S), optimal s → byFeeling s) → @Exists S fun (s : S) => And (optimal s) (byFeeling s)
~~~

</details>

## S5

`Recheck.KU.comparisonAtOnePoint`　[Lean 声明与证明](../checks/KU.lean#L44) · [原条 0581](../entries/03-KU.md#0581)

若有一个人人最优的配合，且对每个人来说各自所有最优项都给他相同感受，那么所选最优项上的人际一致，恰好取决于那一个共同最优项上的人际一致。

**范围**　这里只比较各人是否有指定的感受。只在一个共同位置比较人与人，允许别处各人感受不同。共同最优可用第 579 项的次序条件取得。

~~~text
∀ {S A : Type} (fit : A → S → Prop) (rank : A → S → Nat) (felt : A → S → Prop) (chosen : A → S) (common : S), (∀ (a : A), PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) (chosen a)) → (∀ (a : A), PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) common) → (∀ (a : A) (p q : S), PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) p → PhilosophyLean.KantCritiques.KU.Proportion.Best (fit a) (rank a) q → (felt a p ↔ felt a q)) → ((∀ (a b : A), felt a (chosen a) ↔ felt b (chosen b)) ↔ ∀ (a b : A), felt a common ↔ felt b common)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S A : Type} (fit : A → S → Prop) (rank : A → S → Nat) (felt : A → S → Prop) (chosen : A → S) (common : S), (∀ (a : A), @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) (chosen a)) → (∀ (a : A), @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) common) → (∀ (a : A) (p q : S), @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) p → @PhilosophyLean.KantCritiques.KU.Proportion.Best S (fit a) (rank a) q → Iff (felt a p) (felt a q)) → Iff (∀ (a b : A), Iff (felt a (chosen a)) (felt b (chosen b))) (∀ (a b : A), Iff (felt a common) (felt b common))
~~~

</details>

## S6

`Recheck.KU.vocationAndPleasure`　[Lean 声明与证明](../checks/KU.lean#L56) · [原条 0614](../entries/03-KU.md#0614)

若觉察感性尺度不足引起不快，这种不快唤起超感性使命之感，而据此觉察不足又合目的而令人愉快，则在已觉察这种不足时，既有不快也有愉快。

**范围**　AA V 258 第 4–9 行。不快与愉快所据关系各有前提。

~~~text
∀ (seen discomfort vocation pleasure : Prop), (seen → discomfort) → (discomfort → vocation) → (seen → vocation → pleasure) → seen → discomfort ∧ pleasure
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (seen discomfort vocation pleasure : Prop), (seen → discomfort) → (discomfort → vocation) → (seen → vocation → pleasure) → seen → And discomfort pleasure
~~~

</details>

## S7

`Recheck.KU.correspondenceToIntuition`　[Lean 声明与证明](../checks/KU.lean#L63) · [原条 0672](../entries/03-KU.md#0672)

若概念根据能有相应的直观就可以由直观规定，可这样规定的概念根据又会使证明成为可能，则排除证明的可能也排除了有相应直观的概念根据。

**范围**　AA V 339–340。把感性直观是否相应列为条件，不涉及对当前判断的心理澄清。

~~~text
∀ {C I : Type} (grounds determinable : C → Prop) (corresponds : I → C → Prop) (possibleProof : Prop), (∀ (i : I) (c : C), corresponds i c → determinable c) → (∀ (c : C), grounds c → determinable c → possibleProof) → ¬possibleProof → ¬∃ (c : C), ∃ (i : I), grounds c ∧ corresponds i c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C I : Type} (grounds determinable : C → Prop) (corresponds : I → C → Prop) (possibleProof : Prop), (∀ (i : I) (c : C), corresponds i c → determinable c) → (∀ (c : C), grounds c → determinable c → possibleProof) → Not possibleProof → Not (@Exists C fun (c : C) => @Exists I fun (i : I) => And (grounds c) (corresponds i c))
~~~

</details>

## S8

`Recheck.KU.connectedParts`　[Lean 声明与证明](../checks/KU.lean#L73) · [原条 0712](../entries/03-KU.md#0712)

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

`Recheck.KU.examplesOfUnity`　[Lean 声明与证明](../checks/KU.lean#L94) · [原条 0712](../entries/03-KU.md#0712)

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

`Recheck.KU.moralResolve`　[Lean 声明与证明](../checks/KU.lean#L113) · [原条 0729](../entries/03-KU.md#0729)

若这位正直者排除神与来世，仍愿促成善且不求个人好处，那么无此信念而愿意无私地为善者确实在康德的设想中出现。

**范围**　AA V 452。同一个行动者同时承担当下的信念和意向。

~~~text
∀ {A : Type} (deniesGod deniesFuture intendsGood seeksGain : A → Prop) (a : A), deniesGod a ∧ deniesFuture a → intendsGood a ∧ ¬seeksGain a → ∃ (x : A), deniesGod x ∧ deniesFuture x ∧ intendsGood x ∧ ¬seeksGain x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (deniesGod deniesFuture intendsGood seeksGain : A → Prop) (a : A), And (deniesGod a) (deniesFuture a) → And (intendsGood a) (Not (seeksGain a)) → @Exists A fun (x : A) => And (deniesGod x) (And (deniesFuture x) (And (intendsGood x) (Not (seeksGain x))))
~~~

</details>

## S11

`Recheck.KU.hopeAndOrder`　[Lean 声明与证明](../checks/KU.lean#L120) · [原条 0729](../entries/03-KU.md#0729)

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

`Recheck.KU.rootlessReport`　[Lean 声明与证明](../checks/KU.lean#L130) · [原条 0733](../entries/03-KU.md#0733)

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

`Recheck.KU.testimony`　[Lean 声明与证明](../checks/KU.lean#L142) · [原条 0733](../entries/03-KU.md#0733)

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
