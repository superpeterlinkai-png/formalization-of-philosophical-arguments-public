# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　GPR

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/GPR.lean)

## S1

`Recheck.GPR.theDeterminationThroughWhichWillReturns`　[Lean 声明与证明](../checks/GPR.lean#L8) · [原条 1163](../entries/06-GPR.md#1163)

意志设下一项规定又将其扬弃，知道自己所设的是自己的规定，并能从中抽离。若经这样设定和扬弃而返回自身，能抽离又表明不受其束缚，便是同一规定既属于这个意志、又不束缚它，意志也正经由它返回自身。

**范围**　第 7 节正文说规定是自己的，附释末说意志就是这种返回自身的活动。式中每个环节都涉及同一规定。

~~~text
∀ {W C : Type} (will : W → Prop) (sets lifts owns canWithdraw binds returnsThrough : W → C → Prop), (∀ (w : W), will w → ∃ (c : C), sets w c ∧ lifts w c) → (∀ (w : W) (c : C), will w → sets w c → owns w c ∧ canWithdraw w c) → (∀ (w : W) (c : C), canWithdraw w c → ¬binds w c) → (∀ (w : W) (c : C), will w → sets w c → lifts w c → returnsThrough w c) → ∀ (w : W), will w → ∃ (c : C), sets w c ∧ lifts w c ∧ owns w c ∧ ¬binds w c ∧ returnsThrough w c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W C : Type} (will : W → Prop) (sets lifts owns canWithdraw binds returnsThrough : W → C → Prop), (∀ (w : W), will w → @Exists C fun (c : C) => And (sets w c) (lifts w c)) → (∀ (w : W) (c : C), will w → sets w c → And (owns w c) (canWithdraw w c)) → (∀ (w : W) (c : C), canWithdraw w c → Not (binds w c)) → (∀ (w : W) (c : C), will w → sets w c → lifts w c → returnsThrough w c) → ∀ (w : W), will w → @Exists C fun (c : C) => And (sets w c) (And (lifts w c) (And (owns w c) (And (Not (binds w c)) (returnsThrough w c))))
~~~

</details>

## S2

`Recheck.GPR.thePartyToTheContract`　[Lean 声明与证明](../checks/GPR.lean#L21) · [原条 1202](../entries/06-GPR.md#1202)

设合乎法的契约要求双方彼此承认为人格和所有人，又不能使一方交出人格。若把一方全部劳动时间和全部生产交给另一方便会交出人格，那么在这样的契约中，双方有上述相互承认，且任何一方都不能把这两项一并交给另一方。

**范围**　合读第 66、67、71、75 节。让与的限制来自人格的不可让与。第 71 节附释另把相互承认列为契约的前提。

~~~text
∀ {P : Type} (contract asPerson asOwner allTime allProducts personality : P → P → Prop), (∀ (a b : P), contract a b → asPerson a b ∧ asPerson b a) → (∀ (a b : P), contract a b → asOwner a b ∧ asOwner b a) → (∀ (a b : P), allTime a b → allProducts a b → personality a b) → (∀ (a b : P), contract a b → ¬personality a b ∧ ¬personality b a) → ∀ (a b : P), contract a b → (asPerson a b ∧ asOwner a b ∧ ¬(allTime a b ∧ allProducts a b)) ∧ asPerson b a ∧ asOwner b a ∧ ¬(allTime b a ∧ allProducts b a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type} (contract asPerson asOwner allTime allProducts personality : P → P → Prop), (∀ (a b : P), contract a b → And (asPerson a b) (asPerson b a)) → (∀ (a b : P), contract a b → And (asOwner a b) (asOwner b a)) → (∀ (a b : P), allTime a b → allProducts a b → personality a b) → (∀ (a b : P), contract a b → And (Not (personality a b)) (Not (personality b a))) → ∀ (a b : P), contract a b → And (And (asPerson a b) (And (asOwner a b) (Not (And (allTime a b) (allProducts a b))))) (And (asPerson b a) (And (asOwner b a) (Not (And (allTime b a) (allProducts b a)))))
~~~

</details>

## S3

`Recheck.GPR.purposeInTheAction`　[Lean 声明与证明](../checks/GPR.lean#L37) · [原条 1240](../entries/06-GPR.md#1240)

设主体的一个目的已经实行，每次这样的实行保留目的内容，算作这位主体的行动。若主体知道自己的行动，行动又有应然的规定且同他人的意志相关，就有一次实行，这几项规定都属于它，目的的内容在其中也保留下来。

**范围**　将第 109–110 节的「我的」与第 113 节行动的三项规定连在一起。只考察属于行动的目的实现，外在附加的后果另见第 118 节。

~~~text
∀ {W I E C : Type} (inner : I → C) (outer : E → C) (purpose : W → I → Prop) (realizes : E → I → Prop) (action own others : W → E → Prop) (ought : E → Prop), (∀ (e : E) (i : I), realizes e i → outer e = inner i) → (∀ (w : W) (i : I) (e : E), purpose w i → realizes e i → action w e) → (∀ (w : W) (e : E), action w e → own w e ∧ ought e) → (∀ (w : W) (e : E), action w e → others w e) → ∀ (w : W) (i : I), purpose w i → (∃ (e : E), realizes e i) → ∃ (e : E), realizes e i ∧ inner i = outer e ∧ action w e ∧ own w e ∧ ought e ∧ others w e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W I E C : Type} (inner : I → C) (outer : E → C) (purpose : W → I → Prop) (realizes : E → I → Prop) (action own others : W → E → Prop) (ought : E → Prop), (∀ (e : E) (i : I), realizes e i → @Eq C (outer e) (inner i)) → (∀ (w : W) (i : I) (e : E), purpose w i → realizes e i → action w e) → (∀ (w : W) (e : E), action w e → And (own w e) (ought e)) → (∀ (w : W) (e : E), action w e → others w e) → ∀ (w : W) (i : I), purpose w i → (@Exists E fun (e : E) => realizes e i) → @Exists E fun (e : E) => And (realizes e i) (And (@Eq C (inner i) (outer e)) (And (action w e) (And (own w e) (And (ought e) (others w e)))))
~~~

</details>

## S4

`Recheck.GPR.securityOnAProbableGround`　[Lean 声明与证明](../checks/GPR.lean#L53) · [原条 1267](../entries/06-GPR.md#1267)

依这里转述的或然论，知道一个支持行动的好理由便可获准并且安心。若该理由只提供或然性，而且主体知道另有相左的理由，那么在这套说法中获准和安心仍同知道这两项理由、支持该行动的理由只给出或然性相容。

**范围**　第 140 页把理由所给的或然性同良心所得的安稳连说。onlyProbable 修饰理由对行动的支持，不把良心的安稳换算成概率。

~~~text
∀ {A G : Type} (known favours onlyProbable : A → G → Prop) (opposed : G → G → Prop) (allowed secure : A → Prop), (∀ (a : A), (∃ (g : G), known a g ∧ favours a g) → allowed a ∧ secure a) → ∀ (a : A), (∃ (g : G), ∃ (h : G), known a g ∧ favours a g ∧ onlyProbable a g ∧ known a h ∧ opposed g h) → allowed a ∧ secure a ∧ ∃ (g : G), ∃ (h : G), known a g ∧ favours a g ∧ onlyProbable a g ∧ known a h ∧ opposed g h
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A G : Type} (known favours onlyProbable : A → G → Prop) (opposed : G → G → Prop) (allowed secure : A → Prop), (∀ (a : A), (@Exists G fun (g : G) => And (known a g) (favours a g)) → And (allowed a) (secure a)) → ∀ (a : A), (@Exists G fun (g : G) => @Exists G fun (h : G) => And (known a g) (And (favours a g) (And (onlyProbable a g) (And (known a h) (opposed g h))))) → And (allowed a) (And (secure a) (@Exists G fun (g : G) => @Exists G fun (h : G) => And (known a g) (And (favours a g) (And (onlyProbable a g) (And (known a h) (opposed g h))))))
~~~

</details>

## S5

`Recheck.GPR.whatIsGivenOutAsDecisive`　[Lean 声明与证明](../checks/GPR.lean#L65) · [原条 1267](../entries/06-GPR.md#1267)

若已知的好理由中有相反者，由主体作决断，而主体并不明说自己作决断是原则，仍把采纳的一个理由说成决定性的，那么依黑格尔在该段的归类，这种做法仍属伪善，而且能指出被如此提出的理由。

**范围**　把主体作决断和主体怎样表述这项决断分别写出。归入伪善是黑格尔在 c 末尾作的判断，另列为归类的条件。

~~~text
∀ {A G : Type} (knownGood used presented : A → G → Prop) (opposed : G → G → Prop) (subjectDecides avowed hypocrisy : A → Prop), (∀ (a : A) (g h : G), knownGood a g → knownGood a h → opposed g h → subjectDecides a) → (∀ (a : A), subjectDecides a → ¬avowed a → ∃ (g : G), used a g ∧ presented a g) → (∀ (a : A) (g : G), subjectDecides a → ¬avowed a → used a g → presented a g → hypocrisy a) → ∀ (a : A), (∃ (g : G), ∃ (h : G), knownGood a g ∧ knownGood a h ∧ opposed g h) → ¬avowed a → subjectDecides a ∧ (∃ (g : G), used a g ∧ presented a g) ∧ hypocrisy a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A G : Type} (knownGood used presented : A → G → Prop) (opposed : G → G → Prop) (subjectDecides avowed hypocrisy : A → Prop), (∀ (a : A) (g h : G), knownGood a g → knownGood a h → opposed g h → subjectDecides a) → (∀ (a : A), subjectDecides a → Not (avowed a) → @Exists G fun (g : G) => And (used a g) (presented a g)) → (∀ (a : A) (g : G), subjectDecides a → Not (avowed a) → used a g → presented a g → hypocrisy a) → ∀ (a : A), (@Exists G fun (g : G) => @Exists G fun (h : G) => And (knownGood a g) (And (knownGood a h) (opposed g h))) → Not (avowed a) → And (subjectDecides a) (And (@Exists G fun (g : G) => And (used a g) (presented a g)) (hypocrisy a))
~~~

</details>

## S6

`Recheck.GPR.theCommunityAndItsTeaching`　[Lean 声明与证明](../checks/GPR.lean#L80) · [原条 1382](../entries/06-GPR.md#1382)

设教会团体进入世俗关系就受国家法律约束。团体的教导是一种表达，涉及客观伦理原则时进入国家的领域。若一个处在世俗关系中的团体作了这类教导，那么受法律约束的是这个团体，进入国家领域的表达正是它的这项教导。

**范围**　第 270 节附释分别从财产等外部关系和教义作为教导的内容说起。此处明列团体与这次教导的关系，所指限于涉及相应内容的教导。

~~~text
∀ {C T : Type} (worldly governed : C → Prop) (teaches : C → T → Prop) (expressed ethical concernsState : T → Prop), (∀ (c : C), worldly c → governed c) → (∀ (t : T), (∃ (c : C), teaches c t) → expressed t) → (∀ (t : T), (∃ (c : C), teaches c t) → expressed t → ethical t → concernsState t) → ∀ (c : C), worldly c → (∃ (t : T), teaches c t ∧ ethical t) → governed c ∧ ∃ (t : T), teaches c t ∧ ethical t ∧ expressed t ∧ concernsState t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {C T : Type} (worldly governed : C → Prop) (teaches : C → T → Prop) (expressed ethical concernsState : T → Prop), (∀ (c : C), worldly c → governed c) → (∀ (t : T), (@Exists C fun (c : C) => teaches c t) → expressed t) → (∀ (t : T), (@Exists C fun (c : C) => teaches c t) → expressed t → ethical t → concernsState t) → ∀ (c : C), worldly c → (@Exists T fun (t : T) => And (teaches c t) (ethical t)) → And (governed c) (@Exists T fun (t : T) => And (teaches c t) (And (ethical t) (And (expressed t) (concernsState t))))
~~~

</details>

## S7

`Recheck.GPR.humanStandingAndCivilRights`　[Lean 声明与证明](../checks/GPR.lean#L92) · [原条 1385](../entries/06-GPR.md#1385)

按第 209 节，人因其为人而作为普遍人格受到看待。若脚注所说的犹太人首先是人，已经给予的市民权利又能使受领者自觉作为法权人格而有效，进而促成心志的调和，那么每位在此获得权利的人都同时有这三项规定。

**范围**　前一判断只用人之为人。后两项依赖黑格尔关于给予权利所起作用的论断。脚注明引第 209 节附释。

~~~text
∀ {I : Type} (inTheNote human countsAsPerson granted senseOfLegalPersonality accord : I → Prop), (∀ (i : I), inTheNote i → human i) → (∀ (i : I), human i → countsAsPerson i) → (∀ (i : I), inTheNote i → granted i → senseOfLegalPersonality i) → (∀ (i : I), inTheNote i → senseOfLegalPersonality i → accord i) → ∀ (i : I), inTheNote i → countsAsPerson i ∧ (granted i → senseOfLegalPersonality i ∧ accord i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (inTheNote human countsAsPerson granted senseOfLegalPersonality accord : I → Prop), (∀ (i : I), inTheNote i → human i) → (∀ (i : I), human i → countsAsPerson i) → (∀ (i : I), inTheNote i → granted i → senseOfLegalPersonality i) → (∀ (i : I), inTheNote i → senseOfLegalPersonality i → accord i) → ∀ (i : I), inTheNote i → And (countsAsPerson i) (granted i → And (senseOfLegalPersonality i) (accord i))
~~~

</details>

## S8

`Recheck.GPR.theEffectOfExclusion`　[Lean 声明与证明](../checks/GPR.lean#L105) · [原条 1385](../entries/06-GPR.md#1385)

在脚注所设想的排斥情形中，若排斥会使受到指责的分离延续，且国家因轻视自己的客观制度及其力量而须为这样的延续负责，那么实施排斥的同一国家也正是须为这项后果负责的国家。

**范围**　依脚注 hätte 和 wäre 所表示的反事实，变量限于这种设想下的国家与群体。这里记录黑格尔对这种排斥的批评。

~~~text
∀ {S I : Type} (excludes persists answerable : S → I → Prop) (misjudgesItsInstitutions : S → Prop), (∀ (s : S) (i : I), excludes s i → persists s i) → (∀ (s : S) (i : I), excludes s i → misjudgesItsInstitutions s) → (∀ (s : S) (i : I), excludes s i → persists s i → misjudgesItsInstitutions s → answerable s i) → ∀ (s : S), (∃ (i : I), excludes s i) → ∃ (i : I), excludes s i ∧ persists s i ∧ answerable s i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S I : Type} (excludes persists answerable : S → I → Prop) (misjudgesItsInstitutions : S → Prop), (∀ (s : S) (i : I), excludes s i → persists s i) → (∀ (s : S) (i : I), excludes s i → misjudgesItsInstitutions s) → (∀ (s : S) (i : I), excludes s i → persists s i → misjudgesItsInstitutions s → answerable s i) → ∀ (s : S), (@Exists I fun (i : I) => excludes s i) → @Exists I fun (i : I) => And (excludes s i) (And (persists s i) (answerable s i))
~~~

</details>

## S9

`Recheck.GPR.warIfDecided`　[Lean 声明与证明](../checks/GPR.lean#L116) · [原条 1411](../entries/06-GPR.md#1411)

若每桩未达协议却得到裁决的争执都诉诸战争，且争执全未达成协议，那么只要有一桩得到裁决，就有一桩既得到裁决又诉诸战争。

**范围**　以争执为单位对齐条件。没有从未达协议单独推出得到裁决，也未从战争反推一定能裁决。

~~~text
∀ {D : Type} (agree decide war : D → Prop), (∀ (d : D), ¬agree d → decide d → war d) → (∀ (d : D), ¬agree d) → (∃ (d : D), decide d) → ∃ (d : D), decide d ∧ war d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} (agree decide war : D → Prop), (∀ (d : D), Not (agree d) → decide d → war d) → (∀ (d : D), Not (agree d)) → (@Exists D fun (d : D) => decide d) → @Exists D fun (d : D) => And (decide d) (war d)
~~~

</details>

## S10

`Recheck.GPR.arbitrationAndSettlement`　[Lean 声明与证明](../checks/GPR.lean#L124) · [原条 1411](../entries/06-GPR.md#1411)

若仲裁人能介入这桩争执须有当事国同意，而在未能协议时能够裁决它的途径只有战争，那么各国既不同意仲裁又未能协议时，每一种能裁决这桩争执的途径都经战争，且没有仲裁人能够介入。

**范围**　第 333 节附释说仲裁人和调停人取决于特殊意志。第 334 节的「未能协议」另指争执本身。式中将这两个条件限于同一桩争执。

~~~text
∀ {D J R : Type} (canArbitrate consents : D → J → Prop) (agreement : D → Prop) (couldSettle byWar : D → R → Prop), (∀ (d : D) (j : J), canArbitrate d j → consents d j) → (∀ (d : D) (r : R), ¬agreement d → couldSettle d r → byWar d r) → ∀ (d : D), (¬∃ (j : J), consents d j) → ¬agreement d → (∀ (r : R), couldSettle d r → byWar d r) ∧ ¬∃ (j : J), canArbitrate d j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D J R : Type} (canArbitrate consents : D → J → Prop) (agreement : D → Prop) (couldSettle byWar : D → R → Prop), (∀ (d : D) (j : J), canArbitrate d j → consents d j) → (∀ (d : D) (r : R), Not (agreement d) → couldSettle d r → byWar d r) → ∀ (d : D), Not (@Exists J fun (j : J) => consents d j) → Not (agreement d) → And (∀ (r : R), couldSettle d r → byWar d r) (Not (@Exists J fun (j : J) => canArbitrate d j))
~~~

</details>

## S11

`Recheck.GPR.whenTheMediatingPartConcurs`　[Lean 声明与证明](../checks/GPR.lean#L134) · [原条 1429](../entries/06-GPR.md#1429)

若等级中担负中介的部分须单独存在，因而分为两院，分院给审议成熟以更大保障，又若中介部分赞同另一部分时能使其意见显得较少偏私，因而更有分量，那么这里既有审议的保障，也有在该项赞同时增加的分量。

**范围**　把第 312 节的分院理由和第 313 节先后说到的效果连起来。后一个效果只在中介部分站到第二部分一边的条件下成立。

~~~text
∀ {A : Type} (mediates separate divided deliberation concurs appearsImpartial stronger : A → Prop), (∀ (a : A), mediates a → separate a) → (∀ (a : A), separate a → divided a) → (∀ (a : A), divided a → deliberation a) → (∀ (a : A), divided a → concurs a → appearsImpartial a) → (∀ (a : A), appearsImpartial a → stronger a) → ∀ (a : A), mediates a → divided a ∧ deliberation a ∧ (concurs a → appearsImpartial a ∧ stronger a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (mediates separate divided deliberation concurs appearsImpartial stronger : A → Prop), (∀ (a : A), mediates a → separate a) → (∀ (a : A), separate a → divided a) → (∀ (a : A), divided a → deliberation a) → (∀ (a : A), divided a → concurs a → appearsImpartial a) → (∀ (a : A), appearsImpartial a → stronger a) → ∀ (a : A), mediates a → And (divided a) (And (deliberation a) (concurs a → And (appearsImpartial a) (stronger a)))
~~~

</details>

## S12

`Recheck.GPR.needsAndJudgmentsAboutMeasures`　[Lean 声明与证明](../checks/GPR.lean#L148) · [原条 1433](../entries/06-GPR.md#1433)

若一项舆论含有现实的需要，而议论具体措施时又有一项错误判断，那么它确有现实的需要作为内容，同时也含有一项不能当成正确判断的意见。

**范围**　第 317 节连说现实的需要和对具体事件、措施的错误认识。意见所属的舆论相同。需要、措施和对措施的判断分属不同的变量。

~~~text
∀ {P N M J : Type} (need : P → N → Prop) (realNeed : N → Prop) (judgment : P → M → J → Prop) (mistaken correct : M → J → Prop), (∀ (m : M) (j : J), mistaken m j → ¬correct m j) → ∀ (p : P), (∃ (n : N), need p n ∧ realNeed n) → (∃ (m : M), ∃ (j : J), judgment p m j ∧ mistaken m j) → ∃ (n : N), ∃ (m : M), ∃ (j : J), need p n ∧ realNeed n ∧ judgment p m j ∧ ¬correct m j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P N M J : Type} (need : P → N → Prop) (realNeed : N → Prop) (judgment : P → M → J → Prop) (mistaken correct : M → J → Prop), (∀ (m : M) (j : J), mistaken m j → Not (correct m j)) → ∀ (p : P), (@Exists N fun (n : N) => And (need p n) (realNeed n)) → (@Exists M fun (m : M) => @Exists J fun (j : J) => And (judgment p m j) (mistaken m j)) → @Exists N fun (n : N) => @Exists M fun (m : M) => @Exists J fun (j : J) => And (need p n) (And (realNeed n) (And (judgment p m j) (Not (correct m j))))
~~~

</details>

## S13

`Recheck.GPR.feelingAndRepresentation`　[Lean 声明与证明](../checks/GPR.lean#L160) · [原条 1439](../entries/06-GPR.md#1439)

若自我意识在国家中找到一项真理的现实，在宗教中感受并表象的就是这项真理，又在科学中以概念认识它，便有同一项真理具有上述四个谓述。

**范围**　把末句宗教处的「感受和表象」逐项保留。四个谓述共用同一项真理，三处的自我意识也相同。

~~~text
∀ {I T : Type} (actualInState feltInReligion representedInReligion knownInScience : I → T → Prop) (i : I) (t : T), actualInState i t → feltInReligion i t → representedInReligion i t → knownInScience i t → ∃ (u : T), actualInState i u ∧ (feltInReligion i u ∧ representedInReligion i u) ∧ knownInScience i u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I T : Type} (actualInState feltInReligion representedInReligion knownInScience : I → T → Prop) (i : I) (t : T), actualInState i t → feltInReligion i t → representedInReligion i t → knownInScience i t → @Exists T fun (u : T) => And (actualInState i u) (And (And (feltInReligion i u) (representedInReligion i u)) (knownInScience i u))
~~~

</details>

## S14

`Recheck.GPR.manifestationsOfTheVerySameTruth`　[Lean 声明与证明](../checks/GPR.lean#L169) · [原条 1439](../entries/06-GPR.md#1439)

若有同一项真理在国家中为现实、在宗教中为感受和表象、在科学中为概念认识的对象，且科学这样认识它是就其在国家、自然和观念世界的表现而言，那么这三项表现所关乎的正是自我意识在前三处找到的那项真理。

**范围**　原句在科学处继续使用「这一真理」。以同一项真理贯穿全句，分别以谓词写把握方式、以关系写表现。结论也记录这两列各自所指。

~~~text
∀ {T M : Type} (actual feltAndRepresented comprehended : T → Prop) (shows : M → T → Prop) (state nature idealWorld : M), (∃ (t : T), actual t ∧ feltAndRepresented t ∧ comprehended t) → (∀ (t : T), comprehended t → shows state t ∧ shows nature t ∧ shows idealWorld t) → ∃ (t : T), actual t ∧ feltAndRepresented t ∧ comprehended t ∧ shows state t ∧ shows nature t ∧ shows idealWorld t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T M : Type} (actual feltAndRepresented comprehended : T → Prop) (shows : M → T → Prop) (state nature idealWorld : M), (@Exists T fun (t : T) => And (actual t) (And (feltAndRepresented t) (comprehended t))) → (∀ (t : T), comprehended t → And (shows state t) (And (shows nature t) (shows idealWorld t))) → @Exists T fun (t : T) => And (actual t) (And (feltAndRepresented t) (And (comprehended t) (And (shows state t) (And (shows nature t) (shows idealWorld t)))))
~~~

</details>

## S15

`Recheck.GPR.Grounds.aGoodGround`　[Lean 声明与证明](../checks/GPR.lean#L192) · [原条 1267](../entries/06-GPR.md#1267)

能找到一个好理由，恰好可以从已知的理由中单独指出一个支持该行动的好理由。

**范围**　表述的是「能找到」的存在条件。是否实际把这个理由说成决定性的，另由 putForward 记录。

~~~text
∀ {A G : Type} (known goodFor : A → G → Prop) (a : A), Recheck.GPR.Grounds.available known goodFor a ↔ ∃ (g : G), Recheck.GPR.Grounds.cited known goodFor (fun (x : A) (h : G) => h = g) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A G : Type} (known goodFor : A → G → Prop) (a : A), Iff (@Recheck.GPR.Grounds.available A G known goodFor a) (@Exists G fun (g : G) => @Recheck.GPR.Grounds.cited A G known goodFor (fun (x : A) (h : G) => @Eq G h g) a)
~~~

</details>

## S16

`Recheck.GPR.Grounds.opposedGrounds`　[Lean 声明与证明](../checks/GPR.lean#L201) · [原条 1267](../entries/06-GPR.md#1267)

给定所提出的好理由及另一项已知且与之相反的好理由。若相反的理由不能是同一项，那么提出了一项好理由，同时也知道另一项不同的好理由。

**范围**　两项理由都限于本段所说的好理由。它们的相反关系是原文所述情形的一部分。主体以何者为据取决于它自己。

~~~text
∀ {A G : Type} (known goodFor putForward : A → G → Prop) (opposed : G → G → Prop), (∀ (g : G), ¬opposed g g) → ∀ (a : A), (∃ (g : G), ∃ (h : G), known a g ∧ goodFor a g ∧ putForward a g ∧ known a h ∧ goodFor a h ∧ opposed g h) → Recheck.GPR.Grounds.cited known goodFor putForward a ∧ ∃ (g : G), ∃ (h : G), known a g ∧ goodFor a g ∧ putForward a g ∧ known a h ∧ goodFor a h ∧ g ≠ h
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A G : Type} (known goodFor putForward : A → G → Prop) (opposed : G → G → Prop), (∀ (g : G), Not (opposed g g)) → ∀ (a : A), (@Exists G fun (g : G) => @Exists G fun (h : G) => And (known a g) (And (goodFor a g) (And (putForward a g) (And (known a h) (And (goodFor a h) (opposed g h)))))) → And (@Recheck.GPR.Grounds.cited A G known goodFor putForward a) (@Exists G fun (g : G) => @Exists G fun (h : G) => And (known a g) (And (goodFor a g) (And (putForward a g) (And (known a h) (And (goodFor a h) (@Ne G g h))))))
~~~

</details>

## S17

`Recheck.GPR.Grounds.requirementOfAGround`　[Lean 声明与证明](../checks/GPR.lean#L211) · [原条 1267](../entries/06-GPR.md#1267)

若没有一项已知理由可以支持这次行动，则即使主体提出某项理由，也不能就此说已经提出了一个已知且能支持行动的理由。

**范围**　第 140 页说，仍要求由一个理由来决定，便留有客观性的痕迹。此式只展开这一要求对所举理由的限制。

~~~text
∀ {A G : Type} (known goodFor putForward : A → G → Prop) (a : A), ¬Recheck.GPR.Grounds.available known goodFor a → ¬Recheck.GPR.Grounds.cited known goodFor putForward a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A G : Type} (known goodFor putForward : A → G → Prop) (a : A), Not (@Recheck.GPR.Grounds.available A G known goodFor a) → Not (@Recheck.GPR.Grounds.cited A G known goodFor putForward a)
~~~

</details>

## S18

`Recheck.GPR.Interstate.dutyToPreservePeace`　[Lean 声明与证明](../checks/GPR.lean#L228) · [原条 1411](../entries/06-GPR.md#1411)

若彼此承认的国家即使在交战时仍保持这种联系，这项联系使战争应当过去，而这又要求保留和平的可能，那么交战而仍承认对方的国家有这项要求，并且战争被规定为应当过去。

**范围**　第 338 节的 Vorübergehensollendes 保留了应当。所推出的是应维持和平的可能这一国际法规定。

~~~text
∀ {S : Type} (war recognition bond oughtToPass mustKeepPeacePossible : S → Prop), (∀ (s : S), war s → recognition s → bond s) → (∀ (s : S), war s → bond s → oughtToPass s) → (∀ (s : S), war s → oughtToPass s → mustKeepPeacePossible s) → ∀ (s : S), war s → recognition s → bond s ∧ oughtToPass s ∧ mustKeepPeacePossible s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (war recognition bond oughtToPass mustKeepPeacePossible : S → Prop), (∀ (s : S), war s → recognition s → bond s) → (∀ (s : S), war s → bond s → oughtToPass s) → (∀ (s : S), war s → oughtToPass s → mustKeepPeacePossible s) → ∀ (s : S), war s → recognition s → And (bond s) (And (oughtToPass s) (mustKeepPeacePossible s))
~~~

</details>

## S19

`Recheck.GPR.Interstate.protectionsInWar`　[Lean 声明与证明](../checks/GPR.lean#L239) · [原条 1411](../entries/06-GPR.md#1411)

若维持和平可能的要求包含尊重使节，也要求不得以内部制度、和平的家庭和私人生活以及私人为战争对象，那么这几项限制都适用于同一场须保留和平可能的战争。

**范围**　「因此，例如」之后先列使节，接着从一般方面列出不得针对的对象。式中的 mustRespect 和 mustProtect 都表示对行为的要求。

~~~text
∀ {S X : Type} (preserve mustRespect : S → Prop) (mustProtect : S → X → Prop) (institutions peacefulFamilyLife privateLife privatePersons : X), (∀ (s : S), preserve s → mustRespect s) → (∀ (s : S) (x : X), preserve s → x = institutions ∨ x = peacefulFamilyLife ∨ x = privateLife ∨ x = privatePersons → mustProtect s x) → ∀ (s : S), preserve s → mustRespect s ∧ mustProtect s institutions ∧ mustProtect s peacefulFamilyLife ∧ mustProtect s privateLife ∧ mustProtect s privatePersons
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S X : Type} (preserve mustRespect : S → Prop) (mustProtect : S → X → Prop) (institutions peacefulFamilyLife privateLife privatePersons : X), (∀ (s : S), preserve s → mustRespect s) → (∀ (s : S) (x : X), preserve s → Or (@Eq X x institutions) (Or (@Eq X x peacefulFamilyLife) (Or (@Eq X x privateLife) (@Eq X x privatePersons))) → mustProtect s x) → ∀ (s : S), preserve s → And (mustRespect s) (And (mustProtect s institutions) (And (mustProtect s peacefulFamilyLife) (And (mustProtect s privateLife) (mustProtect s privatePersons))))
~~~

</details>

## S20

`Recheck.GPR.Interstate.aProspectWhenTheRequirementIsMet`　[Lean 声明与证明](../checks/GPR.lean#L250) · [原条 1411](../entries/06-GPR.md#1411)

把和平的可能解释为还有一个可达的和平后续。若某次交战有保持这种可能的要求，且这一要求获得履行，就有一个从该次交战可达的和平后续。

**范围**　从规范到履行还需「实际遵守」这一前提。后续关系的存在是对可能的解释，时间与结果的实际发生都未指定。

~~~text
∀ {S : Type} (required complied peace : S → Prop) (admissible : S → S → Prop), (∀ (s : S), required s → complied s → Recheck.GPR.Interstate.prospect admissible peace s) → (∃ (s : S), required s ∧ complied s) → ∃ (s : S), ∃ (t : S), required s ∧ complied s ∧ admissible s t ∧ peace t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (required complied peace : S → Prop) (admissible : S → S → Prop), (∀ (s : S), required s → complied s → @Recheck.GPR.Interstate.prospect S admissible peace s) → (@Exists S fun (s : S) => And (required s) (complied s)) → @Exists S fun (s : S) => @Exists S fun (t : S) => And (required s) (And (complied s) (And (admissible s t) (peace t)))
~~~

</details>

## S21

`Recheck.GPR.Interstate.customsOfTheNations`　[Lean 声明与证明](../checks/GPR.lean#L260) · [原条 1411](../entries/06-GPR.md#1411)

若交战时的彼此行为及和平时期授予他国国民的私人交往权主要依据民族习俗，俘获敌军人员属于前者，那么俘获和给予这种交往权都各有主要依凭的习俗。

**范围**　第 339 节用 vornehmlich 限定习俗的作用。存在量词各取相关习俗，分别保留 im Kriege 和 im Frieden 的位置。

~~~text
∀ {A C : Type} (wartime capture privateDealingsInPeace : A → Prop) (chieflyRestsOn : A → C → Prop), (∀ (a : A), capture a → wartime a) → (∀ (a : A), wartime a ∨ privateDealingsInPeace a → ∃ (c : C), chieflyRestsOn a c) → ∀ (a b : A), capture a → privateDealingsInPeace b → ∃ (c : C), ∃ (d : C), chieflyRestsOn a c ∧ chieflyRestsOn b d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A C : Type} (wartime capture privateDealingsInPeace : A → Prop) (chieflyRestsOn : A → C → Prop), (∀ (a : A), capture a → wartime a) → (∀ (a : A), Or (wartime a) (privateDealingsInPeace a) → @Exists C fun (c : C) => chieflyRestsOn a c) → ∀ (a b : A), capture a → privateDealingsInPeace b → @Exists C fun (c : C) => @Exists C fun (d : C) => And (chieflyRestsOn a c) (chieflyRestsOn b d)
~~~

</details>

## S22

`Recheck.GPR.Interstate.possibility`　[Lean 声明与证明](../checks/GPR.lean#L276) · [原条 1411](../entries/06-GPR.md#1411)

若每一种允许的结局中，未达协议而了结争执都须经战争，且允许的结局一概未达协议，那么存在允许的已决结局，当且仅当存在允许的、既已决又经战争的结局。

**范围**　只谈同一桩争执，遍历其可能结局。反向取同一见证。这里没有说一定实际出现其中哪一种。

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), Recheck.GPR.Interstate.viaWar admissible settled agree war → (∀ (s : S), admissible s → ¬agree s) → ((∃ (s : S), admissible s ∧ settled s) ↔ ∃ (s : S), admissible s ∧ settled s ∧ war s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), @Recheck.GPR.Interstate.viaWar S admissible settled agree war → (∀ (s : S), admissible s → Not (agree s)) → Iff (@Exists S fun (s : S) => And (admissible s) (settled s)) (@Exists S fun (s : S) => And (admissible s) (And (settled s) (war s)))
~~~

</details>

## S23

`Recheck.GPR.Interstate.noException`　[Lean 声明与证明](../checks/GPR.lean#L283) · [原条 1411](../entries/06-GPR.md#1411)

所有允许的结局都要求未达协议而已决须经战争，这等价于不存在既允许、又未达协议且已决、却未经战争的结局。这里假定对每个结局都能判定是否经战争。

**范围**　在给定结局集上分别检查必要条件和对例外的排除。反推时只用关于战争这一谓词的逐项排中。

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), (∀ (s : S), war s ∨ ¬war s) → (Recheck.GPR.Interstate.viaWar admissible settled agree war ↔ ¬∃ (s : S), admissible s ∧ ¬agree s ∧ settled s ∧ ¬war s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), (∀ (s : S), Or (war s) (Not (war s))) → Iff (@Recheck.GPR.Interstate.viaWar S admissible settled agree war) (Not (@Exists S fun (s : S) => And (admissible s) (And (Not (agree s)) (And (settled s) (Not (war s))))))
~~~

</details>
