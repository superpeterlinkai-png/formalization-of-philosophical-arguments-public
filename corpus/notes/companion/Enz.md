# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　Enz

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Enz.lean)

## S1

`Recheck.Enz.aScienceAndTheTransitionInItsOwnContent`　[Lean 声明与证明](../checks/Enz.lean#L8) · [原条 0939](../entries/05-Enz.md#0939)

若每一门特殊科学的内容都是同一理念在本领域的一个规定，认识该规定也要在它自身中认识越出这一领域的过渡，那么有关该内容的认识同时指向本门的对象和它向更高领域的过渡。

**范围**　第 18 节附释所说「流动的环节」是两步的联系。higher 指原文的更高领域。

~~~text
∀ {I F : Type} (content flowing : I → F → Prop) (higher transition : F → F → Prop) (inContent : I → F → F → Prop), (∀ (i : I) (f : F), content i f → flowing i f) → (∀ (i : I) (f : F), flowing i f → ∃ (g : F), higher f g ∧ inContent i f g) → (∀ (i : I) (f g : F), inContent i f g → transition f g) → ∀ (i : I) (f : F), content i f → ∃ (g : F), content i f ∧ higher f g ∧ transition f g ∧ inContent i f g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I F : Type} (content flowing : I → F → Prop) (higher transition : F → F → Prop) (inContent : I → F → F → Prop), (∀ (i : I) (f : F), content i f → flowing i f) → (∀ (i : I) (f : F), flowing i f → @Exists F fun (g : F) => And (higher f g) (inContent i f g)) → (∀ (i : I) (f g : F), inContent i f g → transition f g) → ∀ (i : I) (f : F), content i f → @Exists F fun (g : F) => And (content i f) (And (higher f g) (And (transition f g) (inContent i f g)))
~~~

</details>

## S2

`Recheck.Enz.explainingTheCondition`　[Lean 声明与证明](../checks/Enz.lean#L20) · [原条 0972](../entries/05-Enz.md#0972)

若对每个有条件者都继续用同一种解释，那么所举的条件本身又须由另一项来说明。在相接的两次说明中，两项条件都还是有条件者。

**范围**　按第 62 节说明所述雅可比的立场。「继续解释」另列为前提。相邻两项各有别，未要求前后所有项互异。

~~~text
∀ {X : Type} (explained conditioned unconditioned : X → Prop) (conditionOf : X → X → Prop), (∀ (x : X), explained x → ∃ (y : X), conditionOf y x ∧ y ≠ x) → (∀ (x y : X), conditionOf y x → conditioned y) → (∀ (y : X), unconditioned y → ¬conditioned y) → (∀ (y : X), conditioned y → explained y) → ∀ (x : X), explained x → ∃ (y : X), ∃ (z : X), conditionOf y x ∧ y ≠ x ∧ conditioned y ∧ conditionOf z y ∧ z ≠ y ∧ conditioned z ∧ ¬unconditioned z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (explained conditioned unconditioned : X → Prop) (conditionOf : X → X → Prop), (∀ (x : X), explained x → @Exists X fun (y : X) => And (conditionOf y x) (@Ne X y x)) → (∀ (x y : X), conditionOf y x → conditioned y) → (∀ (y : X), unconditioned y → Not (conditioned y)) → (∀ (y : X), conditioned y → explained y) → ∀ (x : X), explained x → @Exists X fun (y : X) => @Exists X fun (z : X) => And (conditionOf y x) (And (@Ne X y x) (And (conditioned y) (And (conditionOf z y) (And (@Ne X z y) (And (conditioned z) (Not (unconditioned z)))))))
~~~

</details>

## S3

`Recheck.Enz.inseparabilityAndContingentExistence`　[Lean 声明与证明](../checks/Enz.lean#L37) · [原条 0980](../entries/05-Enz.md#0980)

在第 76 节所述的两种立场中，神的表象同存在不可分，外在感性事物的存在却可同其本质分开。在此前提下，同一项不能同时按这两种规定来取。

**范围**　这里对读黑格尔概括的第 2、3 点。关于神的条件取自他对直接知识和笛卡尔哲学的转述。

~~~text
∀ {X : Type} (divine externalThing contingent separable necessary : X → Prop), (∀ (x : X), divine x → necessary x) → (∀ (x : X), externalThing x → contingent x) → (∀ (x : X), contingent x → separable x) → (∀ (x : X), necessary x → ¬separable x) → ∀ (x : X), divine x → ¬externalThing x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (divine externalThing contingent separable necessary : X → Prop), (∀ (x : X), divine x → necessary x) → (∀ (x : X), externalThing x → contingent x) → (∀ (x : X), contingent x → separable x) → (∀ (x : X), necessary x → Not (separable x)) → ∀ (x : X), divine x → Not (externalThing x)
~~~

</details>

## S4

`Recheck.Enz.retainingOnlyTheUnderstanding`　[Lean 声明与证明](../checks/Enz.lean#L49) · [原条 0985](../entries/05-Enz.md#0985)

若知性逻辑是从思辨逻辑中略去辩证和积极理性的方面所得，那么在每一个逻辑内容上，略去的都有原来属于它的规定，保留下来的也仍是它的一面。

**范围**　第 79 节规定三面同属各个逻辑实项。第 82 节说明第三点写出省略的内容。

~~~text
∀ {C D : Type} (logical : C → Prop) (contains retained : C → D → Prop) (understanding dialectic speculative : D), (∀ (c : C), logical c → contains c understanding ∧ contains c dialectic ∧ contains c speculative) → (∀ (c : C), logical c → retained c understanding) → (∀ (c : C), logical c → ¬retained c dialectic ∧ ¬retained c speculative) → ∀ (c : C), logical c → (∃ (d : D), contains c d ∧ retained c d) ∧ (contains c dialectic ∧ ¬retained c dialectic) ∧ contains c speculative ∧ ¬retained c speculative
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C D : Type} (logical : C → Prop) (contains retained : C → D → Prop) (understanding dialectic speculative : D), (∀ (c : C), logical c → And (contains c understanding) (And (contains c dialectic) (contains c speculative))) → (∀ (c : C), logical c → retained c understanding) → (∀ (c : C), logical c → And (Not (retained c dialectic)) (Not (retained c speculative))) → ∀ (c : C), logical c → And (@Exists D fun (d : D) => And (contains c d) (retained c d)) (And (And (contains c dialectic) (Not (retained c dialectic))) (And (contains c speculative) (Not (retained c speculative))))
~~~

</details>

## S5

`Recheck.Enz.concreteUnityOfDistinctDeterminations`　[Lean 声明与证明](../checks/Enz.lean#L65) · [原条 0987](../entries/05-Enz.md#0987)

若否定彼此对立规定的结果包含它们，而不同规定在同一个统一中使它成为具体的，这一结果的统一就是具体的。

**范围**　把第 82 节说明第一点所说结果中的保留，用在第二点所说的具体思想上。对立规定有别是明确条件。

~~~text
∀ {R D : Type} (negates contains : R → D → Prop) (opposed : D → D → Prop) (concrete : R → Prop), (∀ (r : R) (d : D), negates r d → contains r d) → (∀ (d e : D), opposed d e → d ≠ e) → (∀ (r : R), (∃ (d : D), ∃ (e : D), contains r d ∧ contains r e ∧ d ≠ e) → concrete r) → ∀ (r : R) (a b : D), opposed a b → negates r a → negates r b → contains r a ∧ contains r b ∧ concrete r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {R D : Type} (negates contains : R → D → Prop) (opposed : D → D → Prop) (concrete : R → Prop), (∀ (r : R) (d : D), negates r d → contains r d) → (∀ (d e : D), opposed d e → @Ne D d e) → (∀ (r : R), (@Exists D fun (d : D) => @Exists D fun (e : D) => And (contains r d) (And (contains r e) (@Ne D d e))) → concrete r) → ∀ (r : R) (a b : D), opposed a b → negates r a → negates r b → And (contains r a) (And (contains r b) (concrete r))
~~~

</details>

## S6

`Recheck.Enz.theDeepeningOfBeingAtTheEndOfMeasure`　[Lean 声明与证明](../checks/Enz.lean#L78) · [原条 0989](../entries/05-Enz.md#0989)

当有的展开达到总体时，直接性被扬弃。若质和量的统一在自己的否定中恢复，以这样的恢复和直接性的扬弃为自我中介的条件，则这一统一既表现了有的深入，也有了本质的规定。

**范围**　合读第 84 节的预告和第 110、111 节的过渡。恢复、达到总体两项分别列明。

~~~text
∀ {S : Type} (advance unfolds deepens totality sublated restored mediated essence : S → Prop), (∀ (s : S), advance s → unfolds s ∧ deepens s) → (∀ (s : S), unfolds s → totality s → sublated s) → (∀ (s : S), restored s → sublated s → mediated s) → (∀ (s : S), mediated s → essence s) → ∀ (s : S), advance s → totality s → restored s → deepens s ∧ sublated s ∧ mediated s ∧ essence s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (advance unfolds deepens totality sublated restored mediated essence : S → Prop), (∀ (s : S), advance s → And (unfolds s) (deepens s)) → (∀ (s : S), unfolds s → totality s → sublated s) → (∀ (s : S), restored s → sublated s → mediated s) → (∀ (s : S), mediated s → essence s) → ∀ (s : S), advance s → totality s → restored s → And (deepens s) (And (sublated s) (And (mediated s) (essence s)))
~~~

</details>

## S7

`Recheck.Enz.theDifferenceFromWhichTheThirdReturns`　[Lean 声明与证明](../checks/Enz.lean#L92) · [原条 0990](../entries/05-Enz.md#0990)

若首项本身是单纯的自身关系，第三项从差别返回这种关系，两者便都适合充当绝对者的定义。还能指出第三项从哪一差别返回。

**范围**　第 85 节的「返回」在这里另以差别为其出发点。第 87 节说明另有「第二个定义」的说法。

~~~text
∀ {D : Type} (simple definesAbsolute : D → Prop) (returnsFrom : D → D → Prop) (inDifference : D → Prop), (∀ (d m : D), returnsFrom d m → simple d ∧ inDifference m) → (∀ (d : D), simple d → definesAbsolute d) → ∀ (first third : D), simple first → (∃ (m : D), returnsFrom third m) → definesAbsolute first ∧ definesAbsolute third ∧ ∃ (m : D), inDifference m ∧ returnsFrom third m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} (simple definesAbsolute : D → Prop) (returnsFrom : D → D → Prop) (inDifference : D → Prop), (∀ (d m : D), returnsFrom d m → And (simple d) (inDifference m)) → (∀ (d : D), simple d → definesAbsolute d) → ∀ (first third : D), simple first → (@Exists D fun (m : D) => returnsFrom third m) → And (definesAbsolute first) (And (definesAbsolute third) (@Exists D fun (m : D) => And (inDifference m) (returnsFrom third m)))
~~~

</details>

## S8

`Recheck.Enz.twoExpressionsTakenImmediately`　[Lean 声明与证明](../checks/Enz.lean#L105) · [原条 0991](../entries/05-Enz.md#0991)

对「我等于我」和「理智直观」分别施用第 86 节的条件。若它们各按含有中介或纯粹直接来取，而且各要作为第一开端，那么两者都得按直接的有来取。

**范围**　结论说纯粹直接的读法。把这两种形式当作第一开端是文中讨论的提议。

~~~text
∀ {F : Type} (mediated beginning immediate pureBeing : F → Prop) (presupposes : F → F → Prop), (∀ (f : F), mediated f → ∃ (a : F), presupposes f a) → (∀ (f : F), beginning f → ∀ (a : F), ¬presupposes f a) → (∀ (f : F), immediate f → pureBeing f) → ∀ (identity intellectualIntuition : F), mediated identity ∨ immediate identity → mediated intellectualIntuition ∨ immediate intellectualIntuition → beginning identity → beginning intellectualIntuition → (immediate identity ∧ pureBeing identity) ∧ immediate intellectualIntuition ∧ pureBeing intellectualIntuition
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {F : Type} (mediated beginning immediate pureBeing : F → Prop) (presupposes : F → F → Prop), (∀ (f : F), mediated f → @Exists F fun (a : F) => presupposes f a) → (∀ (f : F), beginning f → ∀ (a : F), Not (presupposes f a)) → (∀ (f : F), immediate f → pureBeing f) → ∀ (identity intellectualIntuition : F), Or (mediated identity) (immediate identity) → Or (mediated intellectualIntuition) (immediate intellectualIntuition) → beginning identity → beginning intellectualIntuition → And (And (immediate identity) (pureBeing identity)) (And (immediate intellectualIntuition) (pureBeing intellectualIntuition))
~~~

</details>

## S9

`Recheck.Enz.anExplicatedDeterminationBelongsToBoth`　[Lean 声明与证明](../checks/Enz.lean#L124) · [原条 0995](../entries/05-Enz.md#0995)

若同一结果分别从有和无中分析出来，而某项规定在它的明示内容之内，那么该规定为两端共有，不能充任一端独具的区别。

**范围**　第 88 节说明第一点把「包含」同「已设定」区分开。结论只论这一项明示的规定。

~~~text
∀ {C D : Type} (contains explicit : C → D → Prop) (step : C → C → Prop), (∀ (c r : C) (d : D), step c r → explicit r d → contains c d) → ∀ (being nothing result : C), step being result → step nothing result → ∀ (d : D), explicit result d → (contains being d ∧ contains nothing d) ∧ ¬(contains being d ∧ ¬contains nothing d ∨ contains nothing d ∧ ¬contains being d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C D : Type} (contains explicit : C → D → Prop) (step : C → C → Prop), (∀ (c r : C) (d : D), step c r → explicit r d → contains c d) → ∀ (being nothing result : C), step being result → step nothing result → ∀ (d : D), explicit result d → And (And (contains being d) (contains nothing d)) (Not (Or (And (contains being d) (Not (contains nothing d))) (And (contains nothing d) (Not (contains being d)))))
~~~

</details>

## S10

`Recheck.Enz.lowerAfterExpansion`　[Lean 声明与证明](../checks/Enz.lean#L139) · [原条 1058](../entries/05-Enz.md#1058)

正重量不变且初始体积为正时，严格扩张使新体积也为正，并使新比重严格较小。

**范围**　正分母时用交叉积比较新旧两个比值。这个推断没有假设加热必然使体积增大。

~~~text
∀ {w v z : Nat}, 0 < w → 0 < v → v < z → 0 < z ∧ w * v < w * z ∧ ¬PhilosophyLean.HegelEncyclopedia.EqualDensity w v w z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {w v z : Nat}, @LT.lt Nat instLTNat 0 w → @LT.lt Nat instLTNat 0 v → @LT.lt Nat instLTNat v z → And (@LT.lt Nat instLTNat 0 z) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w z)) (Not (PhilosophyLean.HegelEncyclopedia.EqualDensity w v w z)))
~~~

</details>

## S11

`Recheck.Enz.theRightToAnEducation`　[Lean 声明与证明](../checks/Enz.lean#L144) · [原条 1076](../entries/05-Enz.md#1076)

若子女的服从以成为自由的人所需的教养为内容，这内容既是其义务也是其权利。父母一方与此相应的教养义务随之有了具体对象。

**范围**　第 486 节附释以子女的服从和受教养的权利为例。父母须提供教养，是把这里的权利放回家庭关系时补出的条件。

~~~text
∀ {P C : Type} (right duty freedomIn : P → C → Prop) (parentOf mustEducate : P → P → Prop), (∀ (p : P) (c : C), right p c ↔ freedomIn p c) → (∀ (p : P) (c : C), duty p c ↔ freedomIn p c) → ∀ (education : C) (child : P), duty child education → (∀ (p c : P), parentOf p c → right c education → mustEducate p c) → right child education ∧ ∀ (p : P), parentOf p child → mustEducate p child
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P C : Type} (right duty freedomIn : P → C → Prop) (parentOf mustEducate : P → P → Prop), (∀ (p : P) (c : C), Iff (right p c) (freedomIn p c)) → (∀ (p : P) (c : C), Iff (duty p c) (freedomIn p c)) → ∀ (education : C) (child : P), duty child education → (∀ (p c : P), parentOf p c → right c education → mustEducate p c) → And (right child education) (∀ (p : P), parentOf p child → mustEducate p child)
~~~

</details>

## S12

`Recheck.Enz.theAbilityToAcquireFromCommonWealth`　[Lean 声明与证明](../checks/Enz.lean#L157) · [原条 1086](../entries/05-Enz.md#1086)

若有个人所需的一项物品在社会上可得，个人却没有取得它的能力，而满足这项需要必须取得此物，那么这个人没有得到所需之物，需要也未获满足。

**范围**　第 533 节所列的偶然因素包括需要的变化、地理环境和与其他民族的联系。这里单取它最后一项，个人从普遍财富中为自己取得财物的能力有条件。

~~~text
∀ {P G : Type} (available : G → Prop) (needs canAcquire obtains : P → G → Prop) (satisfaction : P → Prop), (∀ (p : P) (g : G), needs p g → satisfaction p → obtains p g) → (∀ (p : P) (g : G), obtains p g → canAcquire p g) → (∃ (p : P), ∃ (g : G), available g ∧ needs p g ∧ ¬canAcquire p g) → ∃ (p : P), ∃ (g : G), available g ∧ needs p g ∧ ¬obtains p g ∧ ¬satisfaction p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P G : Type} (available : G → Prop) (needs canAcquire obtains : P → G → Prop) (satisfaction : P → Prop), (∀ (p : P) (g : G), needs p g → satisfaction p → obtains p g) → (∀ (p : P) (g : G), obtains p g → canAcquire p g) → (@Exists P fun (p : P) => @Exists G fun (g : G) => And (available g) (And (needs p g) (Not (canAcquire p g)))) → @Exists P fun (p : P) => @Exists G fun (g : G) => And (available g) (And (needs p g) (And (Not (obtains p g)) (Not (satisfaction p))))
~~~

</details>

## S13

`Recheck.Enz.lifeInTheActivityOfIntellect`　[Lean 声明与证明](../checks/Enz.lean#L169) · [原条 1104](../entries/05-Enz.md#1104)

若理智的现实活动是生命，而神就是这种活动，且这种活动自身就是永恒的生命，那么神具有生命，且这生命永恒。

**范围**　此处读第 577 节之后另页所引亚里士多德希腊文末段。1830 年本第 600 页与 GW 20 第 572 页题 XI. 7，通行本卷次为《形而上学》Λ 7，即 XII. 7。

~~~text
∀ {X : Type} (activityOfIntellect life eternalLife : X → Prop), (∀ (x : X), activityOfIntellect x → life x) → (∀ (x : X), activityOfIntellect x → life x → eternalLife x) → ∀ (god activity : X), activityOfIntellect activity → god = activity → life god ∧ eternalLife god
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (activityOfIntellect life eternalLife : X → Prop), (∀ (x : X), activityOfIntellect x → life x) → (∀ (x : X), activityOfIntellect x → life x → eternalLife x) → ∀ (god activity : X), activityOfIntellect activity → @Eq X god activity → And (life god) (eternalLife god)
~~~

</details>

## S14

`Recheck.Enz.originalFractions`　[Lean 声明与证明](../checks/Enz.lean#L181) · [原条 1132](../entries/05-Enz.md#1132)

同以一年若干等份计，能精确写出半、四分之三和五分之四时，份数必为二十的倍数，反之也成立。原例的四个年数在二十分格上依次为五十、五十五、五十六、六十。

**范围**　分格是为逐项复核原例所选的度量。把金额从年数中分开，未作罚金与刑期的换算。

~~~text
∀ (n : Nat), ((∃ (a : Nat), ∃ (b : Nat), ∃ (c : Nat), 2 * a = n ∧ 4 * b = 3 * n ∧ 5 * c = 4 * n) ↔ 20 ∣ n) ∧ 2 * 50 = (2 * 2 + 1) * 20 ∧ 4 * 55 = (4 * 2 + 3) * 20 ∧ 5 * 56 = (5 * 2 + 4) * 20 ∧ 60 = 3 * 20
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), And (Iff (@Exists Nat fun (a : Nat) => @Exists Nat fun (b : Nat) => @Exists Nat fun (c : Nat) => And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 a) n) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 b) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 n)) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 5 c) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 n)))) (@Dvd.dvd Nat Nat.instDvd 20 n)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 50) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 2) 1) 20)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 55) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 2) 3) 20)) (And (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 5 56) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 5 2) 4) 20)) (@Eq Nat 60 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 20)))))
~~~

</details>

## S15

`Recheck.Enz.theThreeTermsAndFurtherDistinctions`　[Lean 声明与证明](../checks/Enz.lean#L193) · [原条 1132](../entries/05-Enz.md#1132)

第 529 节所列二年半、二年又四分之三、二年又五分之四都可在其上与三年之间再细分。任给一个低于三年的年数，还能在它和三年之间按递增次序接连取出两个年数。

**范围**　以有理数为可细分的年数。这里引入分母不同的两个分数，以交叉积严格比较。立法结束细分，仍须决定究竟取哪个数。

~~~text
(0 < 2 ∧ 5 < 3 * 2) ∧ (0 < 4 ∧ 11 < 3 * 4) ∧ (0 < 5 ∧ 14 < 3 * 5) ∧ ∀ (a b : Nat), 0 < b → a < 3 * b → ∃ (c : Nat), ∃ (d : Nat), ∃ (e : Nat), ∃ (f : Nat), 0 < d ∧ 0 < f ∧ a * d < c * b ∧ c * f < e * d ∧ e < 3 * f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (And (@LT.lt Nat instLTNat 0 2) (@LT.lt Nat instLTNat 5 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 2))) (And (And (@LT.lt Nat instLTNat 0 4) (@LT.lt Nat instLTNat 11 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 4))) (And (And (@LT.lt Nat instLTNat 0 5) (@LT.lt Nat instLTNat 14 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 5))) (∀ (a b : Nat), @LT.lt Nat instLTNat 0 b → @LT.lt Nat instLTNat a (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 b) → @Exists Nat fun (c : Nat) => @Exists Nat fun (d : Nat) => @Exists Nat fun (e : Nat) => @Exists Nat fun (f : Nat) => And (@LT.lt Nat instLTNat 0 d) (And (@LT.lt Nat instLTNat 0 f) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c b)) (And (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) c f) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) e d)) (@LT.lt Nat instLTNat e (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 3 f))))))))
~~~

</details>

## S16

`Recheck.Enz.theSubstrateOfAMetaphysicalDefinition`　[Lean 声明与证明](../checks/Enz.lean#L205) · [原条 1148](../entries/05-Enz.md#1148)

若「绝对者」和神作为定义中的主词都还只是未规定的基底，同一谓词加到这两个主词上，说出的思想规定相同。

**范围**　依第 85 节把绝对者取作思想形式中的神。限定在这种形而上学定义，不把这一结论推广到主词已有规定的全部判断。

~~~text
∀ {S P D : Type} (subject : S → D → Prop) (predicate : P → D → Prop) (statement : S → P → D → Prop) (indeterminate : S → Prop), (∀ (s : S) (p : P) (d : D), statement s p d ↔ subject s d ∨ predicate p d) → (∀ (s : S), indeterminate s → ∀ (d : D), ¬subject s d) → ∀ (absolute god : S), indeterminate absolute → indeterminate god → ∀ (p : P) (d : D), statement absolute p d ↔ statement god p d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S P D : Type} (subject : S → D → Prop) (predicate : P → D → Prop) (statement : S → P → D → Prop) (indeterminate : S → Prop), (∀ (s : S) (p : P) (d : D), Iff (statement s p d) (Or (subject s d) (predicate p d))) → (∀ (s : S), indeterminate s → ∀ (d : D), Not (subject s d)) → ∀ (absolute god : S), indeterminate absolute → indeterminate god → ∀ (p : P) (d : D), Iff (statement absolute p d) (statement god p d)
~~~

</details>

## S17

`Recheck.Enz.immediatePremisesAndInferences`　[Lean 声明与证明](../checks/Enz.lean#L223) · [原条 1155](../entries/05-Enz.md#1155)

在这种双前提的有限根据树中，未再推证的直接前提出现次数总比推论次数多一。

**范围**　相同前提若在两支出现要数两次。若允许共享子证的图，应另行计算。

~~~text
∀ (t : PhilosophyLean.HegelSyllogism.Grounding), PhilosophyLean.HegelSyllogism.outstanding t = Recheck.Enz.inferences t + 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (t : PhilosophyLean.HegelSyllogism.Grounding), @Eq Nat (PhilosophyLean.HegelSyllogism.outstanding t) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (Recheck.Enz.inferences t) 1)
~~~

</details>

## S18

`Recheck.Enz.Orbit.periodLaw`　[Lean 声明与证明](../checks/Enz.lean#L241) · [原条 1055](../entries/05-Enz.md#1055)

两椭圆的长轴、短轴、通径、周期分别以自然数 x、b、l、t 和 y、d、m、u 表示。若 l、m 为正且 b²=xl、d²=ym，则面积比例式 (xb)²mu²=(yd)²lt² 等价于 x³u²=y³t²。

**范围**　通径与面积速度的关系来自命题十四及等时扫过面积的比较。这里只算最后一步。

~~~text
∀ {x b l t y d m u : Nat}, 0 < l → 0 < m → b * b = x * l → d * d = y * m → (Recheck.Enz.Orbit.areaRelation x b l t y d m u ↔ x * x * x * (u * u) = y * y * y * (t * t))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x b l t y d m u : Nat}, @LT.lt Nat instLTNat 0 l → @LT.lt Nat instLTNat 0 m → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b b) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x l) → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) d d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) y m) → Iff (Recheck.Enz.Orbit.areaRelation x b l t y d m u) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x x) x) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) u u)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) y y) y) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) t t)))
~~~

</details>

## S19

`Recheck.Enz.Orbit.scale`　[Lean 声明与证明](../checks/Enz.lean#L257)

任给自然数 q、a、b，若 q 为正，则方程 au＋qv＝bu 有正整数解 u、v，当且仅当 a 小于 b。

**范围**　检验比例能否取正值。轨道的几何解释还要另外读所代入的量。

~~~text
∀ {q a b : Nat}, 0 < q → (Recheck.Enz.Orbit.solution q a b ↔ a < b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {q a b : Nat}, @LT.lt Nat instLTNat 0 q → Iff (Recheck.Enz.Orbit.solution q a b) (@LT.lt Nat instLTNat a b)
~~~

</details>

## S20

`Recheck.Enz.Orbit.conics`　[Lean 声明与证明](../checks/Enz.lean#L269) · [原条 1055](../entries/05-Enz.md#1055)

设自然数 p、l 均为正，令通径为 l，临界值为 c。方程 lu+lpv=cu 有正整数解当且仅当 l\<c，方程 cu+lpv=lu 有正整数解当且仅当 c\<l。两式都无正整数解当且仅当 l=c。

**范围**　牛顿判定圆锥曲线种类还用焦点的位置以及极限图形。缺少有限解本身没有构造抛物线。

~~~text
∀ {p l c : Nat}, 0 < p → 0 < l → (Recheck.Enz.Orbit.solution (l * p) l c ↔ l < c) ∧ (Recheck.Enz.Orbit.solution (l * p) c l ↔ c < l) ∧ (¬Recheck.Enz.Orbit.solution (l * p) l c ∧ ¬Recheck.Enz.Orbit.solution (l * p) c l ↔ l = c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p l c : Nat}, @LT.lt Nat instLTNat 0 p → @LT.lt Nat instLTNat 0 l → And (Iff (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) l c) (@LT.lt Nat instLTNat l c)) (And (Iff (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) c l) (@LT.lt Nat instLTNat c l)) (Iff (And (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) l c)) (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l p) c l))) (@Eq Nat l c)))
~~~

</details>

## S21

`Recheck.Enz.Orbit.speed`　[Lean 声明与证明](../checks/Enz.lean#L278) · [原条 1055](../entries/05-Enz.md#1055)

设自然数 p、w 为正，通径 l 满足 lw²=2pv²。则 l 小于 4p 当且仅当 v² 小于 2w²，l 大于 4p 当且仅当 v² 大于 2w²。

**范围**　已假定推论二的速度比，取非零距离和非零参照速度。没有把平方律直接用于瞬时半径。

~~~text
∀ {p l w v : Nat}, 0 < p → 0 < w → l * (w * w) = 2 * p * (v * v) → (l < 4 * p ↔ v * v < 2 * (w * w)) ∧ (4 * p < l ↔ 2 * (w * w) < v * v)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p l w v : Nat}, @LT.lt Nat instLTNat 0 p → @LT.lt Nat instLTNat 0 w → @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) l (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w w)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v)) → And (Iff (@LT.lt Nat instLTNat l (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p)) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w w)))) (Iff (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p) l) (@LT.lt Nat instLTNat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) w w)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v)))
~~~

</details>

## S22

`Recheck.Enz.Orbit.vertex`　[Lean 声明与证明](../checks/Enz.lean#L290) · [原条 1055](../entries/05-Enz.md#1055)

在圆周速度给出通径二倍于距离的情形，取正确的四倍，解的距离正等于原距离。若只取二倍就没有正的有限解。

**范围**　检验 1687 年初版第 60 页推论一第一行比例中的漏项。该页紧接着的顶点比例已用四倍。

~~~text
∀ {p : Nat}, 0 < p → Recheck.Enz.Orbit.solution (2 * p * p) (2 * p) (4 * p) ∧ ¬Recheck.Enz.Orbit.solution (2 * p * p) (2 * p) (2 * p) ∧ ∀ (u v : Nat), 2 * p * u + 2 * p * p * v = 4 * p * u → u = p * v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p : Nat}, @LT.lt Nat instLTNat 0 p → And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p)) (And (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p))) (∀ (u v : Nat), @Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) u) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 p) p) v)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 p) u) → @Eq Nat u (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p v)))
~~~

</details>

## S23

`Recheck.Enz.Orbit.threeSpeeds`　[Lean 声明与证明](../checks/Enz.lean#L305) · [原条 1055](../entries/05-Enz.md#1055)

任给自然数 v，有 v²×2²=2×2×v²。另对方程 au+qw=bu，取 (q,a,b) 为 (2,1,8)、(8,4,8)、(18,8,9) 时各有正整数解 (u,w)，取 (16,8,8) 时无正整数解。

**范围**　这三例只检验严格不等式。速度平方为圆周速度平方两倍时的等号由上式核对。

~~~text
(∀ (v : Nat), v * v * (2 * 2) = 2 * 2 * (v * v)) ∧ Recheck.Enz.Orbit.solution (1 * 2) 1 8 ∧ Recheck.Enz.Orbit.solution (4 * 2) 4 8 ∧ Recheck.Enz.Orbit.solution (9 * 2) 8 9 ∧ ¬Recheck.Enz.Orbit.solution (8 * 2) 8 8
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (v : Nat), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 2)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 2) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) v v))) (And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 1 2) 1 8) (And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 4 2) 4 8) (And (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 9 2) 8 9) (Not (Recheck.Enz.Orbit.solution (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 8 2) 8 8)))))
~~~

</details>
