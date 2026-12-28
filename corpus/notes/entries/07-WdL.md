# 黑格尔《逻辑学》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/07-WdL.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 逻辑学须在自身内说明它所用的思维形式

[GW 11，7–8、15–16 页](<https://hegel.idealismedition.com/text?work=gw-11#page-26>)

> sie machen einen Theil ihres Inhalts aus

别的科学可在开头借用定义、论证等现成形式。逻辑学考察思维，定义所用的思维规定也在考察之列。连科学本身的概念都要到末尾才有根据。第 7–8 页因而要求从内容自身的活动说方法。

### 1444

推论　[`theMethodIsPartOfWhatLogicMustGround`](../../PhilosophyLean/HegelLogicSystem.lean#L25)

思维的形式和科学的方法都属于逻辑学的内容。若属于这一内容的每一项都须在逻辑学内部取得根据，而凡有待如此奠基的都不能预先认作已有根据，那么上述形式与方法都须在逻辑学中得到说明，不能把它们的效力当作现成的前提。

~~~text
∀(F : 𝒰) (formOfThought, methodOfScience, contentOfLogic, needsGroundingWithin, presupposedAsValid : F → Prop) . (∀(f : F) . formOfThought(f) ∨ methodOfScience(f) ⟶ contentOfLogic(f)) ⟶ (∀(f : F) . contentOfLogic(f) ⟶ needsGroundingWithin(f)) ⟶ (∀(f : F) . needsGroundingWithin(f) ⟶ ¬presupposedAsValid(f)) ⟶ (∀(f : F) . formOfThought(f) ∨ methodOfScience(f) ⟶ needsGroundingWithin(f) ∧ ¬presupposedAsValid(f))
~~~

**范围**　限制的是把规则预先当作论证的根据。黑格尔在序言中还正面要求从内容自己的活动来说明方法。

## 纯知消失在自己的统一中，留下纯有

[GW 11，20–21、33–36 页](<https://hegel.idealismedition.com/text?work=gw-11#page-50>)

> hat keinen Unterschied von ihr

第 33 页回顾《精神现象学》而说纯有的来历。第 36 页把知同它的内容合在一起来讲。知已经消失在它同对象的统一中，便不再站在这统一之外给它加上规定。

### 1445

推论　[`pureKnowledgeAndTheImmediacyOfItsContent`](../../PhilosophyLean/HegelLogicSystem.lean#L37)

若纯知由意识的进程而来，作为结果的内容也经过这一中介，而知在与对象的统一中已不再同内容相区别，这一内容就是单纯直接性。按单纯直接性即纯有、另加规定须有与内容相对的知这两项前提，同一内容有其来历，以纯有为开端时却没有再从知得到一项规定。

~~~text
∀(K, C : 𝒰) (resultOfConsciousness, pureKnowledge : K → Prop) (itsContent, standsApart, addsADetermination : K → C → Prop) (simpleImmediacy, pureBeing, mediatedAsResult : C → Prop) . (∀(k : K) . resultOfConsciousness(k) ⟶ pureKnowledge(k) ⟶ (∃(c : C) . itsContent(k,c) ∧ mediatedAsResult(c))) ⟶ (∀(k : K) (c : C) . pureKnowledge(k) ⟶ itsContent(k,c) ⟶ simpleImmediacy(c) ∧ ¬standsApart(k,c)) ⟶ (∀(k : K) (c : C) . addsADetermination(k,c) ⟶ standsApart(k,c)) ⟶ (∀(c : C) . simpleImmediacy(c) ⟶ pureBeing(c)) ⟶ (∀(k : K) . resultOfConsciousness(k) ⟶ pureKnowledge(k) ⟶ (∃(c : C) . itsContent(k,c) ∧ mediatedAsResult(c) ∧ pureBeing(c) ∧ ¬addsADetermination(k,c)))
~~~

**范围**　mediatedAsResult 说回顾纯知的生成时所见的中介。simpleImmediacy 说这同一统一作为逻辑学的开端。

## 规定的否定把所否定的这一内容保留在结果中

[GW 11，24–25 页](<https://hegel.idealismedition.com/text?work=gw-11#page-37>)

> die Negation der bestimmten Sache

回看意识的各个形态，形态的实现同时是它自己的解体。否定因它所否定的这一特定内容而有规定。黑格尔又从「结果」一词说明保存。若同所从来毫无关系，所得就只是直接者。

### 1446

推论　[`theNegationOfThisParticularContent`](../../PhilosophyLean/HegelLogicSystem.lean#L54)

若一项规定解体时所得的是它自身的否定，凡结果都含有所从来，而抽象的无不含任何内容，则可以指出一个结果，它否定这一规定，又含有作为其来源的同一规定，因而有别于抽象的无。

~~~text
∀(C : 𝒰) (dissolves, emptyNothing : C → Prop) (resultsFrom, negates, contains : C → C → Prop) . (∀(x : C) . dissolves(x) ⟶ (∃(r : C) . resultsFrom(r,x) ∧ negates(r,x))) ⟶ (∀(r, x : C) . resultsFrom(r,x) ⟶ contains(r,x)) ⟶ (∀(r : C) . emptyNothing(r) ⟶ (∀(x : C) . ¬contains(r,x))) ⟶ (∀(x : C) . dissolves(x) ⟶ (∃(r : C) . resultsFrom(r,x) ∧ negates(r,x) ∧ contains(r,x) ∧ ¬emptyNothing(r)))
~~~

**范围**　同一个 x 在三处出现，分别是结果的来源、所否定者和结果中保存的环节。结果包含来源，依此页对「结果」一词的解释。

**相关校读证明**　[WdL.theOppositeIncludedInTheRicherConcept](../companion/WdL.md#s1)

## 第一开端不能含有已经中介的区别

[GW 11，33、36–38 页](<https://hegel.idealismedition.com/text?work=gw-11#page-46>)

> noch einen Grund haben

第 33 页先从纯知说到纯有，再反过来考察绝对开端。对外的规定须同别的东西相区别，内部的规定也带进不同者的联系。黑格尔把这种联系叫作中介，开端既不预设别的东西，也就排除了这样的中介。

### 1447

推论　[`unmediatedBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L93) · [C22](../../READINGS.md#c22)

若每项已有规定都作出对外或内部的区分，区分又须有相应中介，则两种中介都没有时，内容中无一项规定成立。

~~~text
∀(F : 𝒰) (p : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ EmptyContent(p)
~~~

**范围**　两类穷尽写入分析结构。补读 RevisitHegel 的开放分类版本可见，关键在每一区分都要中介。

## 分析开端的表象已把要说明的联系当作已知

[GW 11，36–38 页](<https://hegel.idealismedition.com/text?work=gw-11#page-51>)

> durch die eigene Bewegung der Momente

「已经开始」和「还未有」在开端的表象里同在。分析这表象可以把两个环节列出来。若两者的统一有其必然性，就要由它们自己的运动产生。作为这一运动的结果，它已不适合直接放在开头。

### 1448

推论　[`theMovementThatMakesAConcreteUnityNecessary`](../../PhilosophyLean/HegelLogicSystem.lean#L104)

若具体统一的必然性须由各环节自己的运动产生，由这样的运动产生的统一又是一个结果，而绝对开端不能先有这样的结果，那么有必然联系的具体统一已是结果，不能充当绝对开端。

~~~text
∀(U, M : 𝒰) (concrete, necessaryUnity, result, absoluteBeginning : U → Prop) (formedBy : U → M → Prop) (motionOfMoments : M → Prop) . (∀(u : U) . concrete(u) ⟶ necessaryUnity(u) ⟶ (∃(m : M) . motionOfMoments(m) ∧ formedBy(u,m))) ⟶ (∀(u : U) (m : M) . motionOfMoments(m) ⟶ formedBy(u,m) ⟶ result(u)) ⟶ (∀(u : U) . absoluteBeginning(u) ⟶ ¬result(u)) ⟶ (∀(u : U) . concrete(u) ⟶ necessaryUnity(u) ⟶ result(u) ∧ ¬absoluteBeginning(u))
~~~

**范围**　这里的结果须由正在开始的这门科学本身来说明。第 36 页回顾纯知的来历时所说的中介见 1445。

## 同样空的思维与两项内容的外延

[GW 11，43–44 页](<https://hegel.idealismedition.com/text?work=gw-11#page-58>)

> eben so wenig etwas in ihm zu denken

从纯有中找不出可思的某一内容。纯无段另从思维某物同什么也不思的区别说起，最后把无说成同纯有一样的空思维。下式只取两段各自说到的空。

### 1449

辅助引理　[`noCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L118)

若纯有和纯无都没有所列范围中的任何一项规定，则对每一项规定，两者都没有它，因而找不到纯有具有而纯无没有的规定。

~~~text
∀(F : 𝒰) (being, nothing : F → Prop) . EmptyContent(being) ⟶ EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(being, nothing)
~~~

**范围**　这里把两段分别说出的无规定性列成两个前提，按逐项相符来读相同。1450、1452 都用到这一步。

## 纯无一节从思维和直观无说到同一无规定性

[GW 11，33、43–44 页](<https://hegel.idealismedition.com/text?work=gw-11#page-58>)

> das leere Anschauen und Denken selbst

纯有段说，其中没有什么可供直观、思维。纯无段说，直观或思维无也有意义，随后把这种直观或思维说成同纯有一样的空。下式用 1447 得到开端这一面的空，另从纯无段取另一面的空。

### 1450

推论　[`fromOpeningToSameness`](../../PhilosophyLean/HegelLogicSystem.lean#L129) · [C23](../../READINGS.md#c23)

由开端分析和纯有不含中介，另给纯无内容为空，可得两者逐项相同，找不到只属于纯无的规定。

~~~text
∀(F : 𝒰) (being, nothing : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶ EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(nothing, being)
~~~

**范围**　此处证明纯有为空。纯无为空单独来自对纯无的解释，前一项没有产生后一项。

## 纯无、某物的无和非有

[GW 11，44–45 页](<https://hegel.idealismedition.com/text?work=gw-11#page-59>)

> das Nichts von irgend Etwas

这里的纯无取其未规定的单纯性。说到某物的无，所对的某物已有规定。说非有时，同有的关系也已经说出。黑格尔把后一种无放在变中。

### 1451

推论　[`nothingOfSomethingAndNonbeing`](../../PhilosophyLean/HegelLogicSystem.lean#L137)

某物有规定，某物的无因此也是有规定的无。非有已把同有的关系说了出来，按原段属于变中的无。若纯无单就其未规定、尚未说出这层关系来取，则某物的无和非有都各有一点超出此处的纯无。

~~~text
∀(N, X : 𝒰) (pure, determinateNothing, nonbeing, relatedToBeing, inBecoming : N → Prop) (nothingOf : N → X → Prop) (determinateSomething : X → Prop) . (∀(n : N) (x : X) . nothingOf(n,x) ⟶ determinateSomething(x) ⟶ determinateNothing(n)) ⟶ (∀(n : N) . nonbeing(n) ⟶ relatedToBeing(n)) ⟶ (∀(n : N) . nonbeing(n) ⟶ relatedToBeing(n) ⟶ inBecoming(n)) ⟶ (∀(n : N) . pure(n) ⟶ ¬determinateNothing(n) ∧ ¬relatedToBeing(n)) ⟶ (∀(n : N) (x : X) . nothingOf(n,x) ⟶ determinateSomething(x) ⟶ ¬pure(n)) ∧ (∀(n : N) . nonbeing(n) ⟶ inBecoming(n) ∧ ¬pure(n))
~~~

**范围**　pure 限于附释一开头所取的抽象规定。relatedToBeing 指「非有」一词已经把同有的关系说出。

## 「已经过渡」和各自立即消逝在对方中

[GW 11，44、49–51 页](<https://hegel.idealismedition.com/text?work=gw-11#page-58>)

> nicht übergeht, – sondern übergegangen ist

第 44 页把「过渡」改作「已经过渡」，接着说各自立即在自己的对方中消逝。第 49–51 页从命题的表达和反思的开端继续解释这种消逝。此案把两个名称和规定表固定下来，另给两种关系。关于原段怎样把握差别和消逝，见 1453–1458 与 1466–1469。

### 1452

例证　[`transitionUnderdetermined`](../../PhilosophyLean/HegelLogicSystem.lean#L161) · [C24](../../READINGS.md#c24)

可以给有、无两处逐项相同的内容，并有一种关系两向都通，另一种关系没有同时两向通。

~~~text
∃(v : Pole → 𝔹 → Prop) . SameContent(v(being), v(nothing)) ∧ (∃(r, s : Pole → Pole → Prop) . BothWays(r) ∧ ¬BothWays(s))
~~~

**范围**　量化的关系没有受内容约束。见证才用两个空内容，分别连异位和同位。它查明静态资料的不足，未重演原句的「已经」。

**相关校读证明**　[WdL.vanishingInTheOther](../companion/WdL.md#s2)

## 「有与无相同」这句话里说出的两项

[GW 11，48–49 页](<https://hegel.idealismedition.com/text?work=gw-11#page-63>)

> der Satz spricht die beyden Bestimmungen

句子明说相同，说话时却还把有和无分列为两项。黑格尔说外在反思能在这个命题里认出它自身消解的运动，随后指出判断形式把主词与谓词说成同一，思辨内容中两者的不相同也同样重要。

### 1453

推论　[`twoDeterminationsInOneJudgment`](../../PhilosophyLean/HegelLogicSystem.lean#L174)

若说出两个名称已把区别带入句中，而只断言同一、略去区别就不足以表达两者的运动，那么「有与无相同」这样说的时候，区别虽在命题里，命题的断言仍不足以表达两者的运动。

~~~text
∀(J : 𝒰) (saysIdentity, namesBoth, containsDistinction, omitsDistinction, adequateToMovement : J → Prop) . (∀(j : J) . namesBoth(j) ⟶ containsDistinction(j)) ⟶ (∀(j : J) . saysIdentity(j) ⟶ omitsDistinction(j) ⟶ ¬adequateToMovement(j)) ⟶ (∀(j : J) . saysIdentity(j) ⟶ namesBoth(j) ⟶ omitsDistinction(j) ⟶ containsDistinction(j) ∧ ¬adequateToMovement(j))
~~~

**范围**　containsDistinction 指两项分别说出。omitsDistinction 指没有在所断言的关系中明说两项有别。这两点在第 49 页分开说。

## 反思说出无规定性自身的规定

[GW 11，43、50–51 页](<https://hegel.idealismedition.com/text?work=gw-11#page-65>)

> diese Unbestimmtheit ist das

有在开头就其直接性说，尚无进一步规定。反思把无规定性与规定性相对。按此种相对关系，无规定性本身已有了否定的规定。黑格尔说把有等同于无的反思正是说出了这一点。

### 1454

推论　[`theDeterminationOfIndeterminacy`](../../PhilosophyLean/HegelLogicSystem.lean#L185)

若反思把直接者的无规定性同规定性相对，而这样对立着的东西便因对立而有规定，且是一个否定者，那么对起初还无规定的直接者，可以指出其无规定性本身因对立而有规定，是否定的。

~~~text
∀(X, D : 𝒰) (indeterminate : X → Prop) (absenceOfDetermination : D → X → Prop) (opposedToDetermination, determinedByOpposition, negative : D → Prop) . (∀(x : X) . indeterminate(x) ⟶ (∃(d : D) . absenceOfDetermination(d,x) ∧ opposedToDetermination(d))) ⟶ (∀(d : D) . opposedToDetermination(d) ⟶ determinedByOpposition(d)) ⟶ (∀(d : D) . determinedByOpposition(d) ⟶ negative(d)) ⟶ (∀(x : X) . indeterminate(x) ⟶ (∃(d : D) . absenceOfDetermination(d,x) ∧ determinedByOpposition(d) ∧ negative(d)))
~~~

**范围**　x 是起初所取的直接者。d 是反思说到的这项无规定性。把它同规定性相对是第一项前提所取的反思步骤。

## 反思这个新开端仍同第一个开端相关

[GW 11，34–35、50–51 页](<https://hegel.idealismedition.com/text?work=gw-11#page-65>)

> denn er bezieht sich auf den ersten

若只守住毫无规定的有，看不出还凭什么往前走，开头也就成了终点。黑格尔承认，把有等同于无的反思作为新开端出现。不过这个新开端所反思的恰是第一个。

### 1455

推论　[`theNewBeginningRefersToTheFirst`](../../PhilosophyLean/HegelLogicSystem.lean#L200)

若反思虽然是新开端，反思第一开端就已经涉及它并以它为前提，而绝对开端不能先有这种关系，那么反思作为新开端仍以第一开端为所预设者，不能独自成为绝对开端。

~~~text
∀(B : 𝒰) (newBeginning, absolute, presupposed : B → Prop) (reflectsOn, refersTo : B → B → Prop) (first, reflection : B) . newBeginning(reflection) ⟶ reflectsOn(reflection,first) ⟶ (∀(x, y : B) . reflectsOn(x,y) ⟶ refersTo(x,y)) ⟶ (∀(x, y : B) . refersTo(x,y) ⟶ presupposed(y)) ⟶ (∀(x : B) . absolute(x) ⟶ (∀(y : B) . ¬refersTo(x,y))) ⟶ newBeginning(reflection) ∧ presupposed(first) ∧ ¬absolute(reflection)
~~~

**范围**　presupposed 表示已被预设，作出预设的这一反思由前提指定。refersTo 限于反思在开始时就有的关系。第 51 页先承认新开端，随即用这层关系限定它。

## 从「有是绝对者」到只说一个「有」字

[GW 11，52–53 页](<https://hegel.idealismedition.com/text?work=gw-11#page-66>)

> ein Sagen, das ein Nichts-Sagen ist

若绝对者是有以外的别一规定，联系已经出现。若把两词当作同义，便成了「有是有」。再删掉谓词和不起作用的「是」，剩下的感叹仍是某个主体说出来的一句话。

### 1456

推论　[`retainingTheAssertionOfBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L213)

在这几种表达里，若不同的谓词使有同他者发生关系，重言式又没有说出内容，那么要避开这层关系又不作空说，只剩下单说「有」。若说出的词属于主体，因而已有经验实存，这个「有」也已经有了这样的实存。

~~~text
∀(E : 𝒰) (assertion, differentPredicate, relatedToOther, tautology, saysNothing, bareUtterance, spokenBySubject, empiricalExistence : E → Prop) . (∀(e : E) . assertion(e) ⟶ differentPredicate(e) ∨ tautology(e) ∨ bareUtterance(e)) ⟶ (∀(e : E) . differentPredicate(e) ⟶ relatedToOther(e)) ⟶ (∀(e : E) . tautology(e) ⟶ saysNothing(e)) ⟶ (∀(e : E) . bareUtterance(e) ⟶ spokenBySubject(e)) ⟶ (∀(e : E) . spokenBySubject(e) ⟶ empiricalExistence(e)) ⟶ (∀(e : E) . assertion(e) ⟶ ¬relatedToOther(e) ⟶ ¬saysNothing(e) ⟶ bareUtterance(e) ∧ empiricalExistence(e))
~~~

**范围**　第一项只分原文依次讨论的表达。「有是」居间，要看「是」有没有多说一层内容。说出的词同其中意指的有须分开。

## 思维无时，所思的无同思维的有相联系

[GW 11，53 页](<https://hegel.idealismedition.com/text?work=gw-11#page-67>)

> daß das Nichts in Beziehung auf ein Seyn steht

一说无被思维，因此有，异议便指出，有的是思维或表象。黑格尔接受二者有别，随即说被思的无由此还同某个有相关。关系本身包含统一的环节。

### 1457

推论　[`nothingAsAnObjectOfThinking`](../../PhilosophyLean/HegelLogicSystem.lean#L231)

若确有一次思维无的活动，承认所思的无不同于这次活动，再取所思同思维活动的有相关、关系包含统一的环节这两项前提，那么无同这次思维有别，同时同思维的有相联，因而已有关系中的统一。

~~~text
∀(A, O : 𝒰) (occurs : A → Prop) (thinks : A → O → Prop) (relatedToBeingOf, distinguishedFrom, unityInRelation : O → A → Prop) (nothing : O) . (∀(a : A) (x : O) . occurs(a) ⟶ thinks(a,x) ⟶ relatedToBeingOf(x,a)) ⟶ (∀(x : O) (a : A) . relatedToBeingOf(x,a) ⟶ unityInRelation(x,a)) ⟶ (∀(a : A) . occurs(a) ⟶ thinks(a,nothing) ⟶ distinguishedFrom(nothing,a) ⟶ distinguishedFrom(nothing,a) ∧ relatedToBeingOf(nothing,a) ∧ unityInRelation(nothing,a))
~~~

**范围**　occurs 说思维活动存在。无是这次思维所思的内容。把关系本身理解成已含统一的环节，采用黑格尔回答异议时的判断。

## 补上有与无相异的命题，仍须把所说的合在一起

[GW 11，49、54 页](<https://hegel.idealismedition.com/text?work=gw-11#page-68>)

> wie es zusammengefaßt werden soll

「有是无」「无是有」要补以「有不是无」「无不是有」，区别才明说出来。黑格尔承认这几句说全了应说的东西，却又把各自说出和在变中合为一个运动区别开来。

### 1458

概念与条件　[`whatTheTwoPairsOfSentencesExpress`](../../PhilosophyLean/HegelLogicSystem.lean#L244)

第一对命题只明说同一，第二对补说区别。以两项都明说为说全的标准，第一对还没有说全，两对合起来已经说全。若两对并列仍没有表达两项的共同运动，而变表达了这运动，则并列四句同说出变在这点上有别。

~~~text
∀(E : 𝒰) (saysIdentity, saysDifference, expressesBoth, expressesTheirMovement : E → Prop) (firstPair, bothPairs, becoming : E) . saysIdentity(firstPair) ⟶ ¬saysDifference(firstPair) ⟶ saysIdentity(bothPairs) ⟶ saysDifference(bothPairs) ⟶ ¬expressesTheirMovement(bothPairs) ⟶ expressesTheirMovement(becoming) ⟶ (∀(e : E) . expressesBoth(e) ↔ saysIdentity(e) ∧ saysDifference(e)) ⟶ (saysIdentity(firstPair) ∧ ¬expressesBoth(firstPair)) ∧ expressesBoth(bothPairs) ∧ ¬expressesTheirMovement(bothPairs) ∧ bothPairs ≠ becoming
~~~

**范围**　这里只辨明四句话各表达了什么。两对并列仍没有表达运动，取自第 54 页的评语。

## 纯粹的光和纯粹的夜中都辨不出什么

[GW 11，50 页](<https://hegel.idealismedition.com/text?work=gw-11#page-64>)

> Reines Licht und reine Finsterniß

用纯光和纯夜来比喻有和无，原意是拿熟悉的感性差异把二者分开。黑格尔却转而说在其中能看见什么。须有暗的光、明的暗，才看得出差别。

### 1459

例证　[`whatCanBeSeenInLightAndDarkness`](../../PhilosophyLean/HegelLogicSystem.lean#L1797)

若要辨出事物，光须带暗或暗须带明，纯光和纯暗又都排除了这两种情形，那么在纯光中和在纯暗中同样辨不出事物。

~~~text
∀(V, O : 𝒰) (pureLight, pureDarkness, determinedLight, determinedDarkness : V → Prop) (distinguishes : V → O → Prop) . (∀(v : V) (o : O) . distinguishes(v,o) ⟶ determinedLight(v) ∨ determinedDarkness(v)) ⟶ (∀(v : V) . pureLight(v) ∨ pureDarkness(v) ⟶ ¬determinedLight(v) ∧ ¬determinedDarkness(v)) ⟶ (∀(a, b : V) . pureLight(a) ⟶ pureDarkness(b) ⟶ ¬(∃(o : O) . distinguishes(a,o)) ∧ ¬(∃(o : O) . distinguishes(b,o)))
~~~

**范围**　这里随第 50 页考察这个比方中所设想的观看。determinedLight、determinedDarkness 各有对方在自身中作规定。

## 直观无和思维无仍各有意义

[GW 11，43–44 页](<https://hegel.idealismedition.com/text?work=gw-11#page-58>)

> Nichts Anschauen oder Denken hat also eine Bedeutung

说到直观和思维，黑格尔承认其中有东西和没有东西是有别的。随即改口，从无在我们的直观或思维中，说到无就是空的直观或思维本身。由此回到纯有段已经说过的空。

### 1460

推论　[`theSameEmptyIntuition`](../../PhilosophyLean/HegelLogicSystem.lean#L1813)

设确有直观或思维无的活动。若直观或思维无就是空的直观或思维，而同一空的直观或思维也表达纯有，又以同在这空的活动中得到表达为无规定性相同的根据，就可以指明同一项活动，在此意义上纯有和纯无具有同一无规定性。

~~~text
∀(A, C : 𝒰) (intuitsOrThinks : A → C → Prop) (emptyAct : A → Prop) (expressedBy : C → A → Prop) (sameIndeterminacy : C → C → Prop) (being, nothing : C) . (∃(a : A) . intuitsOrThinks(a,nothing)) ⟶ (∀(a : A) . intuitsOrThinks(a,nothing) ⟶ emptyAct(a) ∧ expressedBy(nothing,a)) ⟶ (∀(a : A) . emptyAct(a) ⟶ expressedBy(being,a)) ⟶ (∀(x, y : C) (a : A) . emptyAct(a) ⟶ expressedBy(x,a) ⟶ expressedBy(y,a) ⟶ sameIndeterminacy(x,y)) ⟶ (∃(a : A) . emptyAct(a) ∧ expressedBy(being,a) ∧ expressedBy(nothing,a)) ∧ sameIndeterminacy(being,nothing)
~~~

**范围**　原文承认直观或思维无有其意义。这里另以存在前提给出一次这样的活动 a。第二、三项前提记下原段把无、纯有同这种空的活动联系起来的两处判断，末一项限定相同的方面。

## 说明具体事物的发生须有它的内容规定

[GW 11，54 页](<https://hegel.idealismedition.com/text?work=gw-11#page-68>)

> die vollständige Bestimmtheit des Inhalts

把「有是无」改说成「有的东西因为有而归于无」，已经引入根据关系。若这里指的是经验事物，说明这种事物就要保留它的具体内容。单说有无两项或它们的空关系，都还没有这些内容。

### 1461

推论　[`theGroundOfAConcreteThing`](../../PhilosophyLean/HegelLogicSystem.lean#L1828)

若具体事物至少有一项内容规定，要由根据认识这件事物就须在根据中有它的全部内容规定，那么有、非有或二者的关系若只按空的抽象来取，就不能独自充当这件事物的根据。

~~~text
∀(G, X, D : 𝒰) (concrete : X → Prop) (grounds : G → X → Prop) (determinationOf : D → X → Prop) (contains : G → D → Prop) (bareAbstraction : G → Prop) . (∀(x : X) . concrete(x) ⟶ (∃(d : D) . determinationOf(d,x))) ⟶ (∀(g : G) (x : X) (d : D) . grounds(g,x) ⟶ determinationOf(d,x) ⟶ contains(g,d)) ⟶ (∀(g : G) . bareAbstraction(g) ⟶ (∀(d : D) . ¬contains(g,d))) ⟶ (∀(g : G) (x : X) . bareAbstraction(g) ⟶ concrete(x) ⟶ ¬grounds(g,x))
~~~

**范围**　这里随附释把「某物」取作具体的经验事物。根据须包含完整的内容规定，取自该页的明确要求。

## 承认开始和终止时已经承认有无的统一

[GW 11，55–56 页](<https://hegel.idealismedition.com/text?work=gw-11#page-69>)

> die absolute Geschiedenheit des Seyns vom Nichts

反对开始的论证说，已经有的东西用不着再开始，还没有的东西也不能开始。黑格尔指出，论证先把有与无绝对分开。通常的表象又承认有开始和终止，因而在它所承认的事情中已接受了两者的统一。

### 1462

推论　[`presupposingAbsoluteSeparation`](../../PhilosophyLean/HegelLogicSystem.lean#L1840)

若开始和终止都包含有与无的统一，绝对分离却排除任何这样的统一，那么只要承认有开始或有终止，便也承认至少有这种统一，不能再把有与无绝对分离当作前提。

~~~text
∀(E : 𝒰) (beginning, cessation, unityOfBeingAndNothing : E → Prop) (absoluteSeparation : Prop) . (∀(e : E) . beginning(e) ∨ cessation(e) ⟶ unityOfBeingAndNothing(e)) ⟶ (absoluteSeparation ⟶ (∀(e : E) . ¬unityOfBeingAndNothing(e))) ⟶ (∃(e : E) . beginning(e) ∨ cessation(e)) ⟶ (∃(e : E) . unityOfBeingAndNothing(e)) ∧ ¬absoluteSeparation
~~~

**范围**　第一项根据前面对开始和终止的解释。第三项是黑格尔说通常的表象在实际判断中已经承认的事情。

## 设定的反思在返回中才有所从出

[GW 11，250–252 页](<https://hegel.idealismedition.com/text?work=gw-11#page-268>)

> erst darin das ist, das anfängt oder das zurückkehrt

本质论回看「直接」一词。反思似乎由一个直接者开始。这个直接者却只是负者同自身合到一起，因而只在返回中才成为所从出者。

### 1463

推论　[`theImmediatePresupposedOnlyInReturning`](../../PhilosophyLean/HegelLogicSystem.lean#L2317)

反思从某个直接者返回。若返回才设定这一直接者，在设定中又扬弃自己的设定，直接者亦不外在于返回而自存，那么依在设定中扬弃设定即为预设，这同一个直接者既是预设的又是设定的，离开返回不能自立。

~~~text
∀(R, I : 𝒰) (returnsFrom, posits, suspendsItsPositingOf, presupposes, independentOf : R → I → Prop) . (∀(r : R) (i : I) . returnsFrom(r,i) ⟶ posits(r,i)) ⟶ (∀(r : R) (i : I) . posits(r,i) ⟶ suspendsItsPositingOf(r,i) ∧ ¬independentOf(r,i)) ⟶ (∀(r : R) (i : I) . posits(r,i) ⟶ suspendsItsPositingOf(r,i) ⟶ presupposes(r,i)) ⟶ (∀(r : R) (i : I) . returnsFrom(r,i) ⟶ presupposes(r,i) ∧ posits(r,i) ∧ ¬independentOf(r,i))
~~~

**范围**　论域是本质论这里的设定反思。独立与否只就所从出者同这次返回的关系说。

## 越过直接者正是回到这一直接者

[GW 11，251–252 页](<https://hegel.idealismedition.com/text?work=gw-11#page-269>)

> das Hinausgehen über das Unmittelbare ist das Ankommen bey demselben

原文说，被发现的东西在离开它时才形成。这个已被扬弃的直接性又是本质归到自身，所以离开与到达在这里指向同一项。

### 1464

推论　[`goingBeyondWhatReflectionFinds`](../../PhilosophyLean/HegelLogicSystem.lean#L2330)

反思越过它所发现的直接者。若被发现者就在离开它时才形成，这一已被扬弃的直接性即为抵达，则凡有所发现的反思，都可就同一项说它发现了它、离开了它并抵达了它。

~~~text
∀(R, I : 𝒰) (finds, leaves, arisesInLeaving, arrivesAt : R → I → Prop) . (∀(r : R) (x : I) . finds(r,x) ⟶ leaves(r,x)) ⟶ (∀(r : R) (x : I) . finds(r,x) ⟶ leaves(r,x) ⟶ arisesInLeaving(r,x)) ⟶ (∀(r : R) (x : I) . arisesInLeaving(r,x) ⟶ arrivesAt(r,x)) ⟶ (∀(r : R) . (∃(x : I) . finds(r,x)) ⟶ (∃(x : I) . finds(r,x) ∧ leaves(r,x) ∧ arrivesAt(r,x)))
~~~

**范围**　原文说绝对的反冲。证明始终用最初被发现的那一项作见证，「形成」说的是预设在反思中成立。

## 外在反思的中项是有规定的直接者

[GW 11，252–253 页](<https://hegel.idealismedition.com/text?work=gw-11#page-270>)

> die Mitte desselben ist die Beziehung beyder, das bestimmte Unmittelbare

外在反思从当作原有的东西开始。黑格尔用推论来叙述它。中项的直接性分属直接的一端，规定性或否定分属反思的一端。

### 1465

概念与条件　[`theMiddleInExternalReflection`](../../PhilosophyLean/HegelLogicSystem.lean#L2344)

只看直接性与规定性这两面。若起初各端各有一面，另一面不归它，而两面的关系把两者合在一起，那么中项既有直接性又有规定性，同单独看的任一端有别。

~~~text
∀(X, F : 𝒰) (has : X → F → Prop) (given, reflection, middle : X) (immediacy, determination : F) . has(given,immediacy) ⟶ ¬has(given,determination) ⟶ has(reflection,determination) ⟶ ¬has(reflection,immediacy) ⟶ (∀(f : F) . has(given,f) ∨ has(reflection,f) ⟶ has(middle,f)) ⟶ (has(middle,immediacy) ∧ has(middle,determination)) ∧ middle ≠ given ∧ middle ≠ reflection
~~~

**范围**　这是把反思当作外在于直接者时的分派。下文重新考察反思在预设中所做的事，分派也随之改变。

## 有和无在变中只作为消逝的环节

[GW 11，56–57 页](<https://hegel.idealismedition.com/text?work=gw-11#page-70>)

> von der Selbstständigkeit zu Momenten

变是有和无的规定了的统一。说两者都在其中，须接着说各怎样在其中。各在与自己的他者的统一中失去独立。

### 1466

推论　[`howBothBelongToBecoming`](../../PhilosophyLean/HegelLogicSystem.lean#L258)

有在同无的统一中，无也在同有的统一中。若各由此属于变而失去单独的自立性，且以这样属于变的为环节，那么有和无都是变的环节，没有一个能独立自存。

~~~text
∀(X : 𝒰) (inUnityWith : X → X → Prop) (belongs, subsistsAlone, moment : X → Prop) (being, nothing : X) . inUnityWith(being,nothing) ⟶ inUnityWith(nothing,being) ⟶ (∀(x, y : X) . inUnityWith(x,y) ⟶ belongs(x) ∧ ¬subsistsAlone(x)) ⟶ (∀(x : X) . moment(x) ↔ belongs(x) ∧ ¬subsistsAlone(x)) ⟶ moment(being) ∧ moment(nothing) ∧ ¬(subsistsAlone(being) ∨ subsistsAlone(nothing))
~~~

**范围**　以「属于这个统一而不再独立」说明此处的环节。各在其中消逝，是作这一步的根据。

## 消逝到无，正到发生的开头

[GW 11，56–57 页](<https://hegel.idealismedition.com/text?work=gw-11#page-71>)

> jedes hebt sich an sich selbst auf

有过渡到无是消逝，所到的无本身却是向有过渡。发生所到的有也自行消逝。原文从每个方向本身说到它的反面。

### 1467

推论　[`eachDirectionContainsItsOwnReversal`](../../PhilosophyLean/HegelLogicSystem.lean#L272)

有过渡到无，无过渡到有。若作过渡的这一项本身就是向另一项的过渡，那么消逝所到的就是向有过渡，发生所到的就是向无过渡。

~~~text
∀(X : 𝒰) (passesInto, isItselfTransitionTo : X → X → Prop) (being, nothing : X) . passesInto(being,nothing) ⟶ passesInto(nothing,being) ⟶ (∀(x, y : X) . passesInto(x,y) ⟶ isItselfTransitionTo(x,y)) ⟶ (∃(x : X) . passesInto(being,x) ∧ isItselfTransitionTo(x,being)) ∧ (∃(x : X) . passesInto(nothing,x) ∧ isItselfTransitionTo(x,nothing))
~~~

**范围**　各方向都是原文所给。证明还用到「无本身就是向有过渡」及相应地对有所说的一句。两次各用到达的一项承担反向的过渡。

## 变所依的区别消逝，变本身随之消逝

[GW 11，57 页](<https://hegel.idealismedition.com/text?work=gw-11#page-71>)

> Verschwinden des Verschwindens selbst

变是有和无的消逝。变之所以仍是变，又靠有和无相区别。所依的区别消逝，变就归到静止的统一。

### 1468

推论　[`theVanishingOfVanishing`](../../PhilosophyLean/HegelLogicSystem.lean#L2356)

若变的结果仍是有和无的统一，而两者原有的区别已经消逝，变作为变又有赖于这一区别，那么变本身也不再继续。把变已经止息的统一叫作静止的统一，便得这一结果的规定。

~~~text
∀(R : 𝒰) (resultOfBecoming, differencePersists, becomingPersists, unity, quietUnity : R → Prop) . (∀(r : R) . resultOfBecoming(r) ⟶ unity(r) ∧ ¬differencePersists(r)) ⟶ (∀(r : R) . becomingPersists(r) ⟶ differencePersists(r)) ⟶ (∀(r : R) . unity(r) ⟶ ¬becomingPersists(r) ⟶ quietUnity(r)) ⟶ (∀(r : R) . resultOfBecoming(r) ⟶ ¬becomingPersists(r) ∧ quietUnity(r))
~~~

**范围**　「变不能继续」只需用到区别的消逝和变的所依。原文还保留了统一，才可说到结果是什么。

## 一同保存的两项在定有中另有规定

[GW 11，57–58 页](<https://hegel.idealismedition.com/text?work=gw-11#page-71>)

> die Gestalt der unmittelbaren Einheit dieser Momente hat

结果若只是无，便退回到一个已被扬弃的规定。变中互相消逝的两个环节一起保存在一个有的、直接的统一中，这就是定有。附释说明扬弃一词兼有止息和保存两义。

### 1469

概念与条件　[`theImmediacyOfDeterminateBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L2369)

若有和无都保存在所得的直接统一中，依此处定有的命名，它就是定有。可以指出保存在其中的环节，因而排除本无所保存的抽象的无。

~~~text
∀(X : 𝒰) (keptIn : X → X → Prop) (immediateUnity, determinateBeing, abstractNothing : X → Prop) (being, nothing, result : X) . keptIn(being,result) ⟶ keptIn(nothing,result) ⟶ immediateUnity(result) ⟶ (∀(x : X) . abstractNothing(x) ⟶ (∀(m : X) . ¬keptIn(m,x))) ⟶ (∀(x : X) . immediateUnity(x) ⟶ keptIn(being,x) ⟶ keptIn(nothing,x) ⟶ determinateBeing(x)) ⟶ determinateBeing(result) ∧ ¬abstractNothing(result) ∧ (∃(m : X) . keptIn(m,result))
~~~

**范围**　直接的是新的统一。第 58 页说明，各环节所丧失的却是它们原先各自的直接性。

**相关校读证明**　[WdL.immediacyOfTheUnity](../companion/WdL.md#s3)

## 他物自己也是某物，界限也把原来的某物排除在外

[GW 11，67–68 页](<https://hegel.idealismedition.com/text?work=gw-11#page-82>)

> das Andre ist selbst ein Etwas

起先某物有界限，所止息的只是他物。把他物本身也看成某物，它便同样以这道界限挡住原来的某物。两者都在这一界限上止息。

### 1470

推论　[`theOtherIsItselfSomething`](../../PhilosophyLean/HegelLogicSystem.lean#L282)

若某物对他物所立的界限使他物在这里止息，而他物本身作为某物又能以这道界限对待原来的某物，则两者都在同一界限上止息。

~~~text
∀(X, L : 𝒰) (something : X → Prop) (against : L → X → X → Prop) (endsAt : X → L → Prop) . (∀(l : L) (x, y : X) . against(l,x,y) ⟶ something(y) ⟶ against(l,y,x)) ⟶ (∀(l : L) (x, y : X) . against(l,x,y) ⟶ endsAt(y,l)) ⟶ (∀(l : L) (x, y : X) . against(l,x,y) ⟶ something(y) ⟶ endsAt(y,l) ∧ endsAt(x,l))
~~~

**范围**　交换的是某物和他物的地位。黑格尔在第二步沿用原有的界限，才可对换位后的他物再用第一步。

## 离开界限只剩一般的定有

[GW 11，68–69 页](<https://hegel.idealismedition.com/text?work=gw-11#page-83>)

> Etwas ist, was es ist, nur in seiner Grenze

在界限之外，各方都可叫作某物，也都可叫作他物。要说出这个某物何以是它自身，须用到在其中止息的他有。

### 1471

推论　[`beingThisSomethingRequiresItsLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L2380)

某物之所以是这一个有赖于内在的有。若内在的有须有他者在其中止息，而他者在其中止息便有对它的界限，那么这个某物必有一个他者在其中止息，且有正对这个他者的界限。

~~~text
∀(X, L : 𝒰) (isThis, beingWithinSelf : X → Prop) (otherCeasesIn : X → X → Prop) (limitAgainst : L → X → X → Prop) . (∀(x : X) . isThis(x) ⟶ beingWithinSelf(x)) ⟶ (∀(x : X) . beingWithinSelf(x) ⟶ (∃(y : X) . otherCeasesIn(y,x))) ⟶ (∀(x, y : X) . otherCeasesIn(y,x) ⟶ (∃(l : L) . limitAgainst(l,x,y))) ⟶ (∀(x : X) . isThis(x) ⟶ (∃(y : X) (l : L) . otherCeasesIn(y,x) ∧ limitAgainst(l,x,y)))
~~~

**范围**　第 67 至 68 页以他有在某物中止息来说明内在的有。证明给出对这个他者的一道界限，尚未指定某种具体的质。

## 点既是线止息处，又是线的开端

[GW 11，68–69 页](<https://hegel.idealismedition.com/text?work=gw-11#page-83>)

> im Punkte fängt die Linie auch an

空间表象把线放在端点之外。黑格尔接着以点对线、线对面、面对体说明，界限也是它所限者的原理。第一百个一既限住一百，又是其中的一个一。

### 1472

例证　[`thePointWhereTheLineBegins`](../../PhilosophyLean/HegelLogicSystem.lean#L2394)

在点、线、面、体的次序中，若界限既是所限者的止处又是它的要素，线又在点上开始，则线在点上止息也在点上开始。以点为要素、止于点的这条线又作为面的要素，面作为体的要素。

~~~text
∀(X : 𝒰) (boundaryOf, endsAt, beginsAt, elementOf : X → X → Prop) (point, line, surface, solid : X) . boundaryOf(point,line) ⟶ boundaryOf(line,surface) ⟶ boundaryOf(surface,solid) ⟶ (∀(x, y : X) . boundaryOf(x,y) ⟶ endsAt(y,x) ∧ elementOf(x,y)) ⟶ beginsAt(line,point) ⟶ (endsAt(line,point) ∧ beginsAt(line,point)) ∧ (elementOf(point,line) ∧ elementOf(line,surface)) ∧ elementOf(surface,solid)
~~~

**范围**　由第 69 页抽出原理在三处的应用。要素指构成的原理，文中还以一百中的第一百个一作比。

## 性状在外在关系中显出，也属于某物本身

[GW 11，70–72 页](<https://hegel.idealismedition.com/text?work=gw-11#page-85>)

> mit seiner Beschaffenheit ändert sich Etwas

界限收回到自身是本有的规定，作为为他之有则是性状。黑格尔先分别说二者，接着把在性状中显出的界限认作规定本身所含的界限，由此说明性状改变时事物也改变。

### 1473

推论　[`constitutionAlsoBelongsToTheThing`](../../PhilosophyLean/HegelLogicSystem.lean#L2407)

限于本段作为质来看的规定。若性状所显的规定同事物自身在这些方面所具的规定相合，且本性不变会保留原有的规定，那么性状上原有一项后来丧失，事物在相应方面也有改变。

~~~text
∀(X, Q : 𝒰) (constitution, belongsToNature : X → Q → Prop) (sameNature : X → X → Prop) . (∀(x : X) (q : Q) . constitution(x,q) ↔ belongsToNature(x,q)) ⟶ (∀(x, y : X) . sameNature(x,y) ⟶ (∀(q : Q) . belongsToNature(x,q) ⟶ belongsToNature(y,q))) ⟶ (∀(x, y : X) (q : Q) . constitution(x,q) ⟶ ¬constitution(y,q) ⟶ ¬sameNature(x,y))
~~~

**范围**　首项用了两个方向。由原来具有的性状推到本性所具，再依第 72 页「性状如何，事物也就如何」把相应的本性规定落实到后来的性状。

## 草药的特性在同他物的关系中表现

[GW 11，71 页](<https://hegel.idealismedition.com/text?work=gw-11#page-85>)

> Eigenschaften z. B. von Kräutern

外来的作用发生在草药身上，草药以自身特有的方式承受它。黑格尔从这种在同他物交往时显出的内在规定谈性质。

### 1474

概念与条件　[`aPlantsPropertyInRelationToOtherThings`](../../PhilosophyLean/HegelLogicSystem.lean#L2417)

按草药的例子，把性质解作事物本有而又在同他物的关系中显出的规定。这样，一物有某种性质，当且仅当可以指出它本有的一项规定和一个他物，前者在同后者的关系中显出。

~~~text
∀(X, Q : 𝒰) (characteristicOf : Q → X → Prop) (manifestInRelation : Q → X → X → Prop) (propertyOf : Q → X → Prop) . (∀(q : Q) (x : X) . propertyOf(q,x) ↔ characteristicOf(q,x) ∧ (∃(y : X) . manifestInRelation(q,x,y))) ⟶ (∀(x : X) . (∃(q : Q) (y : X) . characteristicOf(q,x) ∧ manifestInRelation(q,x,y)) ↔ (∃(q : Q) . propertyOf(q,x)))
~~~

**范围**　两处都要用同一个规定。在外来作用中显出的正是这味草药自身的特点。

## 应当所缺的正是某物自己的规定

[GW 11，74–75 页](<https://hegel.idealismedition.com/text?work=gw-11#page-88>)

> seine eigene Bestimmung ist auch seine Schranke

一般界限还没有成为限制。某物须把自己的界限当作非有并已越出它，才以此为限制。应当把同一规定既作为自在的规定又作为非有包含在自身。

### 1475

推论　[`theSameDeterminationInOughtAndRestriction`](../../PhilosophyLean/HegelLogicSystem.lean#L2433)

若应当把一项规定既作为某物自己的规定又作为非有来把握，并已越出这个界限，依限制的含义，凡有应当，就有某物自己的一个规定同时是它的限制和它已越出者。

~~~text
∀(X, Q : 𝒰) (ought, ownDetermination, presentAsNonBeing, beyond, restriction : X → Q → Prop) . (∀(x : X) (q : Q) . ought(x,q) ⟶ ownDetermination(x,q) ∧ presentAsNonBeing(x,q)) ⟶ (∀(x : X) (q : Q) . ought(x,q) ⟶ beyond(x,q)) ⟶ (∀(x : X) (q : Q) . ownDetermination(x,q) ⟶ presentAsNonBeing(x,q) ⟶ beyond(x,q) ⟶ restriction(x,q)) ⟶ (∀(x : X) . (∃(q : Q) . ought(x,q)) ⟶ (∃(q : Q) . ownDetermination(x,q) ∧ restriction(x,q) ∧ beyond(x,q)))
~~~

**范围**　原文强调「在同一方面」是又不是。式中始终指向同一项规定，却把「本有的规定」和「作为非有」分作两个谓词，只处理两种说法同有所指这一层。

## 「你能，因为你应当」与「你不能，正因为你应当」

[GW 11，75 页](<https://hegel.idealismedition.com/text?work=gw-11#page-89>)

> Du kannst nicht, eben weil du sollst

附释先从应当越出限制说「能」，随即又从限制在应当中仍是限制说「不能」。下一段将这两面的不完全同一引向无穷进展。

### 1476

概念与条件　[`theTwoSayingsAboutAbility`](../../PhilosophyLean/HegelLogicSystem.lean#L2448)

若同一限制在应当中已被越出，又仍作为限制存在，前一面给出说「能」的根据，后一面给出说「不能」的根据，那么同一个应当使两句话各有所据。

~~~text
∀(X, Q : 𝒰) (ought, beyond, remainsRestriction : X → Q → Prop) (groundForCan, groundForCannot : X → Prop) . (∀(x : X) (q : Q) . ought(x,q) ⟶ beyond(x,q) ∧ remainsRestriction(x,q)) ⟶ (∀(x : X) . (∃(q : Q) . beyond(x,q)) ⟶ groundForCan(x)) ⟶ (∀(x : X) . (∃(q : Q) . remainsRestriction(x,q)) ⟶ groundForCannot(x)) ⟶ (∀(x : X) . (∃(q : Q) . ought(x,q)) ⟶ groundForCan(x) ∧ groundForCannot(x))
~~~

**范围**　式中以两句话各自的根据为结论。对于应做的事最终能否实行，此处没有另立可能性条件。

## 保留诸实在的规定也就保留诸否定

[GW 11，65、76 页](<https://hegel.idealismedition.com/text?work=gw-11#page-90>)

> Inbegriff aller Negationen

黑格尔回顾实在总和一说。撤去界限，实在随规定一同消失。若保留有规定的实在，又须连同每项实在赖以成立的否定一起保留。

### 1477

推论　[`theSumOfDeterminateRealities`](../../PhilosophyLean/HegelLogicSystem.lean#L2474)

保留一切有规定的实在。若每项都凭界限成立，保留它也就收入作为否定的界限，则每项都有随它一道收入的否定。凡构成其中任一实在的界限，都在所收入的否定之列。

~~~text
∀(R, L : 𝒰) (retained, determinateReality : R → Prop) (limitOf : L → R → Prop) (includedNegation : L → Prop) . (∀(r : R) . determinateReality(r) ⟶ retained(r)) ⟶ (∀(r : R) . determinateReality(r) ⟶ (∃(l : L) . limitOf(l,r))) ⟶ (∀(l : L) (r : R) . retained(r) ⟶ limitOf(l,r) ⟶ includedNegation(l)) ⟶ (∀(r : R) . determinateReality(r) ⟶ (∃(l : L) . limitOf(l,r) ∧ includedNegation(l))) ∧ (∀(l : L) . (∃(r : R) . determinateReality(r) ∧ limitOf(l,r)) ⟶ includedNegation(l))
~~~

**范围**　全称的范围是这些实在的界限。由界限说到否定，依黑格尔在这里对斯宾诺莎命题的解释。

## 相互限定的个体与实体的一

[GW 11，68、76–77 页](<https://hegel.idealismedition.com/text?work=gw-11#page-90>)

> diese Grenzen sind damit auch Grenzen seiner selbst

黑格尔从规定即否定说到斯宾诺莎的唯一实体。随后的个体一段补出关键环节。个体给他物所立的界限也限住它自身，因而它同他物的关系已经进入它的定有。

### 1478

推论　[`boundedIndividualsAndOneSubstance`](../../PhilosophyLean/HegelLogicSystem.lean#L2462)

若实体须凭自身而存，两个不同实体须彼此划界，而给他物划界使立界者的定有也有赖于他物，因而不能凭自身而存，那么两者同为实体与两者有别就不相容。

~~~text
∀(X, L : 𝒰) (substance, subsistsThroughItself : X → Prop) (setsLimit : X → X → L → Prop) (dependsOn : X → X → Prop) . (∀(x : X) . substance(x) ⟶ subsistsThroughItself(x)) ⟶ (∀(x, y : X) . substance(x) ⟶ substance(y) ⟶ x ≠ y ⟶ (∃(l : L) . setsLimit(x,y,l))) ⟶ (∀(x, y : X) (l : L) . setsLimit(x,y,l) ⟶ dependsOn(x,y)) ⟶ (∀(x, y : X) . dependsOn(x,y) ⟶ ¬subsistsThroughItself(x)) ⟶ (∀(x, y : X) . substance(x) ⟶ substance(y) ⟶ ¬(x ≠ y))
~~~

**范围**　由个体一段补出划界的后果。还要承认凡作不同实体者也须这样相限。证明只排除复数，实体的存在另有所据。

## 越出界限后出现的新界限又当越出

[GW 11，80–81 页](<https://hegel.idealismedition.com/text?work=gw-11#page-94>)

> Diese neue Grenze aber ist selbst nur ein solches

把无穷定作彼岸，就把有限留在此岸。无穷由此也被限住。到达空的彼岸，又有界限出现，于是越出有限的动作又有了起点。

### 1479

推论　[`theNewLimitAgainToBeSurpassed`](../../PhilosophyLean/HegelLogicSystem.lean#L2492)

从一个界限出发。若每一界限都可越到彼岸，每到彼岸又有界限出现，把这一往复计作一次，则任意有限次往复之后，仍有界限可越，又可到彼岸。

~~~text
∀(X : 𝒰) (limit, beyond : X → Prop) (crosses, yields : X → X → Prop) (after : ℕ → X → Prop) . (∀(x : X) . limit(x) ⟶ (∃(y : X) . crosses(x,y) ∧ beyond(y))) ⟶ (∀(y : X) . beyond(y) ⟶ (∃(x : X) . yields(y,x) ∧ limit(x))) ⟶ (∃(x : X) . after(0,x) ∧ limit(x)) ⟶ (∀(n : ℕ) (x, y, z : X) . after(n,x) ⟶ crosses(x,y) ⟶ yields(y,z) ⟶ after(n+1,z)) ⟶ (∀(n : ℕ) . (∃(x, y : X) . after(n,x) ∧ limit(x) ∧ crosses(x,y) ∧ beyond(y)))
~~~

**范围**　计数只用于往复次数。「新」指再次出现，原文着重其规定仍旧相同。

## 有限自身越出自身，无限之越出以有限为所越者

[GW 11，81–82 页](<https://hegel.idealismedition.com/text?work=gw-11#page-96>)

> Die Endlichkeit ist nur als Hinausgehen über sich

无限进展反复把两项放在彼此外面。第 82 页回看越出本身。有限只作为自行越出者而是有限，无限也只有就所越出的有限而言才有意义。

### 1480

概念与条件　[`howEachContainsItsOther`](../../PhilosophyLean/HegelLogicSystem.lean#L2513)

若有限自身就含有越出它的无限，无限又须联系到它所越出的有限，把同一越出看作两者各自规定中的环节，那么从任一项出发，都可指明它所包含的另一项，后者反过来也把它包含在自身中。

~~~text
∀(X : 𝒰) (finite, infinite : X → Prop) (goesBeyond, contains : X → X → Prop) . (∀(f : X) . finite(f) ⟶ (∃(i : X) . infinite(i) ∧ goesBeyond(i,f))) ⟶ (∀(i : X) . infinite(i) ⟶ (∃(f : X) . finite(f) ∧ goesBeyond(i,f))) ⟶ (∀(i, f : X) . goesBeyond(i,f) ⟶ contains(f,i) ∧ contains(i,f)) ⟶ (∀(f : X) . finite(f) ⟶ (∃(i : X) . infinite(i) ∧ contains(f,i) ∧ contains(i,f))) ∧ (∀(i : X) . infinite(i) ⟶ (∃(f : X) . finite(f) ∧ contains(i,f) ∧ contains(f,i)))
~~~

**范围**　「含有」说的是另一项已进入这一项的规定。原文继而把越出他有理解为否定之否定，才说到返回自身。

## 问这是怎样的东西，所为的「一」仍是这个东西

[GW 11，87–88 页](<https://hegel.idealismedition.com/text?work=gw-11#page-102>)

> was ist diß für ein Ding

黑格尔借德语 was für ein 说明为一而有。问这件东西是怎样的，所说的规定又收回到这件东西本身。原文明确把这个问法同问 A 对 B 是什么区分开。

### 1481

例证　[`whatKindOfThing`](../../PhilosophyLean/HegelLogicSystem.lean#L2537)

按黑格尔对德语问法的解释，所问的质是这件东西的规定，又是为这件东西而有的。因而给定所问的东西，便可就同一项规定同时指明这两层关系的所指。

~~~text
∀(X, Q : 𝒰) (asksFor, determinationOf, forOne : Q → X → Prop) . (∀(q : Q) (x : X) . asksFor(q,x) ⟶ determinationOf(q,x)) ⟶ (∀(q : Q) (x : X) . asksFor(q,x) ⟶ forOne(q,x)) ⟶ (∀(x : X) . (∃(q : Q) . asksFor(q,x)) ⟶ (∃(q : Q) . determinationOf(q,x) ∧ forOne(q,x)))
~~~

**范围**　两个位置都由原来所问的东西承担。这是原文对问法的哲学解释。

## 他者若另有定有，就会构成界限

[GW 11，88、90 页](<https://hegel.idealismedition.com/text?work=gw-11#page-102>)

> Hätte das Andere ein Daseyn

他者在自为之有里只作为已被扬弃者。若把它当作自立的某物，就会使无限有界限。第 90 页据此说，自为而有者在自己的他者中所关涉的仍是自身。

### 1482

推论　[`noIndependentOtherForTheInfinite`](../../PhilosophyLean/HegelLogicSystem.lean#L2547)

若他者自有定有就会给无限划界，而无限无此界限，则为无限而有的他者不能另自成立。再依此处对他者在无限中如何存在的说明，它只作为已被扬弃者在其中。

~~~text
∀(X : 𝒰) (infinite, independentExistence : X → Prop) (otherFor, limits, sublatedIn : X → X → Prop) . (∀(x, y : X) . otherFor(y,x) ⟶ independentExistence(y) ⟶ limits(y,x)) ⟶ (∀(x : X) . infinite(x) ⟶ (∀(y : X) . ¬limits(y,x))) ⟶ (∀(x, y : X) . otherFor(y,x) ⟶ ¬independentExistence(y) ⟶ sublatedIn(y,x)) ⟶ (∀(x, y : X) . infinite(x) ⟶ otherFor(y,x) ⟶ ¬independentExistence(y) ∧ sublatedIn(y,x))
~~~

**范围**　排除他者独立的定有用反证。以扬弃说明它在其中的存在方式，还须原文的正面规定。

## 一和空以同一个否定为规定

[GW 11，91–92 页](<https://hegel.idealismedition.com/text?work=gw-11#page-106>)

> dieselbe Negation, als Nichtseyn

自为之有的环节归入简单的自同一而取得直接性的形式。一是这个否定作为有，空是它作为非有。一同空发生关系，所关涉的还是自身的否定。

### 1483

概念与条件　[`oneAndVoidAsTheSameNegation`](../../PhilosophyLean/HegelLogicSystem.lean#L2559)

若同一个否定在一这里作为有，在空这里作为非有，两种形式都使承担它的项以这个否定为规定，那么可指明一和空共有的规定，并同时保留各自的形式。

~~~text
∀(X, N : 𝒰) (asBeing, asNonBeing, hasNegation : X → N → Prop) (one, void : X) . (∃(n : N) . asBeing(one,n) ∧ asNonBeing(void,n)) ⟶ (∀(x : X) (n : N) . asBeing(x,n) ∨ asNonBeing(x,n) ⟶ hasNegation(x,n)) ⟶ (∃(n : N) . hasNegation(one,n) ∧ hasNegation(void,n) ∧ asBeing(one,n) ∧ asNonBeing(void,n))
~~~

**范围**　两者所共有的是同一个否定。第 92 页以一已经是纯粹界限来说明这一点，式中以此为前提。

## 莱布尼茨的单子各自在内展开变化

[GW 11，95–96 页](<https://hegel.idealismedition.com/text?work=gw-11#page-109>)

> ein unabhängiges nur simultanes Werden

在黑格尔的叙述中，单子所表象的多样内容都在它自身。各自的变化可同时发生，多数却只被当作给定的。黑格尔由此指出，单子对自己的关系何以已包含多数，这里还没有说出。

### 1484

概念与条件　[`simultaneousChangesOfMonads`](../../PhilosophyLean/HegelLogicSystem.lean#L2857)

依黑格尔对单子论的叙述，单子的变化都在自身展开，因而不发源于别的单子。两个不同的单子在同一时刻变化，双方的变化就都不以对方为来源。

~~~text
∀(M, T : 𝒰) (changes, developsWithin : M → T → Prop) (arisesFromAnother : M → M → T → Prop) . (∀(m : M) (t : T) . changes(m,t) ⟶ developsWithin(m,t)) ⟶ (∀(m : M) (t : T) . developsWithin(m,t) ⟶ (∀(k : M) . k ≠ m ⟶ ¬arisesFromAnother(m,k,t))) ⟶ (∀(x, y : M) (t : T) . x ≠ y ⟶ changes(x,t) ⟶ changes(y,t) ⟶ ¬arisesFromAnother(x,y,t) ∧ ¬arisesFromAnother(y,x,t))
~~~

**范围**　独立性取自他对单子内部变化的说明。同一时间只标示原文说的「同时」。

## 空作为运动的源泉

[GW 11，93 页](<https://hegel.idealismedition.com/text?work=gw-11#page-107>)

> das Leere als der Quell der Bewegung

说某物只能移入空处，已经把运动当作现成的事。黑格尔看重原子论把空称为运动的源泉，在这句话中读出否定性是自行运动的根据。

### 1485

概念与条件　[`theVoidAsSourceOfMotion`](../../PhilosophyLean/HegelLogicSystem.lean#L2570)

若以一次已经发生的移动为据，凭「所入处须空」可指出一个空处。若这种解释已预设了运动，而追究此运动的根据须避免把它当作既成的事实，这一步就还没有追到根据。

~~~text
∀(A, S : 𝒰) (movesInto : A → S → Prop) (empty : S → Prop) (motionPresupposed, accountsForOrigin : A → Prop) . (∀(a : A) (s : S) . movesInto(a,s) ⟶ empty(s)) ⟶ (∀(a : A) . (∃(s : S) . movesInto(a,s)) ⟶ motionPresupposed(a)) ⟶ (∀(a : A) . accountsForOrigin(a) ⟶ ¬motionPresupposed(a)) ⟶ (∀(a : A) . (∃(s : S) . movesInto(a,s)) ⟶ (∃(s : S) . empty(s) ∧ movesInto(a,s)) ∧ ¬accountsForOrigin(a))
~~~

**范围**　最后一项要求依本段对这句话的批评。把空作为运动的源泉进一步解释成否定性，是黑格尔所看重的原子论思想。

## 一排斥自身，所排出的仍是一

[GW 11，92、94 页](<https://hegel.idealismedition.com/text?work=gw-11#page-108>)

> Hier hingegen wird Eins nur zu Eins

第 92 页把空和一说成同一个否定的两种形式。到第 94 页，一越出自身所向的他者就仍是一。黑格尔据此在「成为许多一」之后限定「成为」一词。

### 1486

推论　[`whatIsRepelledIsAgainOne`](../../PhilosophyLean/HegelLogicSystem.lean#L2582)

若一从自己排出的仍是一，因而在「一」这一规定上同它相同，过渡到相反规定又要求在此有别，那么所排出的仍是一，这一运动也就有别于开篇的过渡到对立项。

~~~text
∀(X : 𝒰) (one : X → Prop) (repelsFromItself, hasSameDetermination, passesIntoOpposite : X → X → Prop) . (∀(x, y : X) . one(x) ⟶ repelsFromItself(x,y) ⟶ one(y)) ⟶ (∀(x, y : X) . one(x) ⟶ one(y) ⟶ hasSameDetermination(x,y)) ⟶ (∀(x, y : X) . passesIntoOpposite(x,y) ⟶ ¬hasSameDetermination(x,y)) ⟶ (∀(x, y : X) . one(x) ⟶ repelsFromItself(x,y) ⟶ one(y) ∧ ¬passesIntoOpposite(x,y))
~~~

**范围**　相同限于「一」这个规定。这里保留了许多一的说法。

## 多数出自一自身，又外在于每一个直接的一

[GW 11，94–95 页](<https://hegel.idealismedition.com/text?work=gw-11#page-109>)

> die Vielheit des Eins ist das eigene Setzen des Eins

从排斥说，多数就是一自己的设定。从每一个直接的一说，它同别的一之间起先只有空。黑格尔把这两句一并留在排斥的规定里。

### 1487

推论　[`pluralityInSelfRepulsion`](../../PhilosophyLean/HegelLogicSystem.lean#L2594)

若多数由一自己的排斥而来，各一就其直接性说又没有为他之有，而彼此划界会使它们有为他之有，则一自身产生多数，作为直接的一又不受另一个一限定。

~~~text
∀(X : 𝒰) (one, generatesPlurality : X → Prop) (otherImmediateOne, limits, isForAnother : X → X → Prop) . (∀(x : X) . one(x) ⟶ generatesPlurality(x)) ⟶ (∀(x, y : X) . otherImmediateOne(y,x) ⟶ ¬isForAnother(x,y)) ⟶ (∀(x, y : X) . limits(y,x) ⟶ isForAnother(x,y)) ⟶ (∀(x : X) . one(x) ⟶ generatesPlurality(x) ∧ (∀(y : X) . otherImmediateOne(y,x) ⟶ ¬limits(y,x)))
~~~

**范围**　「没有为他之有」只限于这里分别看的直接的一。下文在相互排斥中写出它们自己的分别。

## 所排出的一取得另一个一的地位

[GW 11，96 页](<https://hegel.idealismedition.com/text?work=gw-11#page-110>)

> das Abgestossene ist einerseits zwar es selbst

在一同自身的关系中被排出的仍是一。它作为直接的一，又带着原来那一的非有这个规定。现在从自我排斥走到一对另一个一的排斥。

### 1488

推论　[`theRepelledOneAsOther`](../../PhilosophyLean/HegelLogicSystem.lean#L2604)

若从自身排出的是直接的一，又是原来的一的非有，兼具两项便是对原来的一而言的另一个一，那么从自身有所排出，就有一个直接的一作为另一个一而受它排斥。

~~~text
∀(X : 𝒰) (immediateOne : X → Prop) (repelsFromItself, isNonBeingOf, otherOne, excludes : X → X → Prop) . (∀(x, y : X) . repelsFromItself(x,y) ⟶ immediateOne(y) ∧ isNonBeingOf(y,x)) ⟶ (∀(x, y : X) . immediateOne(y) ⟶ isNonBeingOf(y,x) ⟶ otherOne(y,x)) ⟶ (∀(x, y : X) . repelsFromItself(x,y) ⟶ otherOne(y,x) ⟶ excludes(x,y)) ⟶ (∀(x : X) . (∃(y : X) . repelsFromItself(x,y)) ⟶ (∃(y : X) . immediateOne(y) ∧ otherOne(y,x) ∧ excludes(x,y)))
~~~

**范围**　末步以黑格尔把对这个他者的排斥说成排除为据。两个规定须落在同一个被排出者上。

## 每一个一在别的一那里都是为他而有

[GW 11，96–97 页](<https://hegel.idealismedition.com/text?work=gw-11#page-111>)

> Jedes wird von dem Andern repellirt

排斥成为相互的排除。每一个一都把他者降作只为一而有者，因此每一个一也都在另一个一那里得到这个规定。

### 1489

推论　[`howEachOneBecomesForAnother`](../../PhilosophyLean/HegelLogicSystem.lean#L2618)

若排除是相互的，每个一又把所排除者置为只对自己而有，那么只要这两个一处在这种排除中，每一个都在对方那里有了为他之有的规定。

~~~text
∀(X : 𝒰) (excludes, forAnother : X → X → Prop) . (∀(x, y : X) . excludes(x,y) ⟶ excludes(y,x)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ forAnother(y,x)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ forAnother(x,y) ∧ forAnother(y,x))
~~~

**范围**　第二项前提把所排除者放到「为他」关系的首位，因此要用相互排除才能说到双方。

## 为他之有在他者那里成立，在自己这里又被扬弃

[GW 11，97 页](<https://hegel.idealismedition.com/text?work=gw-11#page-111>)

> in verschiedener Rücksicht gesetzt und aufgehoben

黑格尔在第三步分明说出两个关系。作为受他者排斥者，一在别的一那里是为他而有的。作为对自身的关系，它又排斥这种为他而有。

### 1490

推论　[`forAnotherInTheOtherAndSublatedAtHome`](../../PhilosophyLean/HegelLogicSystem.lean#L2627)

依相互排除，每一个一都在另一个一那里是为他而有的。再依每个一在同自身的关系中排斥它从对方所得的为他之有，双方所得的也都在自己这里被扬弃。

~~~text
∀(X : 𝒰) (excludes, forAnother, cancelsInItself : X → X → Prop) . (∀(x, y : X) . excludes(x,y) ⟶ excludes(y,x)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ forAnother(y,x)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ forAnother(x,y) ⟶ cancelsInItself(x,y)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ (forAnother(x,y) ∧ cancelsInItself(x,y)) ∧ (forAnother(y,x) ∧ cancelsInItself(y,x)))
~~~

**范围**　第三项前提所说的扬弃仍指向从对方所得的那个规定。这一步要用到一同自身的关系。

## 排斥自己的为他之有，排斥转为吸引

[GW 11，97–98、100 页](<https://hegel.idealismedition.com/text?work=gw-11#page-112>)

> Diese Repulsion der Repulsion ist somit, als sich selbst aufhebend, Attraction

许多一在相互排斥中各成了为他而有者。实施排斥的本来就是这些一，它们作为对自身的无限关系又排斥从相互排斥中所得的规定。

### 1491

推论　[`repulsionOfRepulsion`](../../PhilosophyLean/HegelLogicSystem.lean#L2638)

若将在自己这里排斥所得的为他之有称作吸引，那么在相互排除中，每一个一都从另一个一那里受此规定，又自行扬弃它。由此两个一都对对方发生吸引。

~~~text
∀(X : 𝒰) (excludes, forAnother, cancelsInItself, attracts : X → X → Prop) . (∀(x, y : X) . excludes(x,y) ⟶ excludes(y,x)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ forAnother(y,x)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ forAnother(x,y) ⟶ cancelsInItself(x,y)) ⟶ (∀(x, y : X) . forAnother(x,y) ⟶ cancelsInItself(x,y) ⟶ attracts(x,y)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ attracts(x,y) ∧ attracts(y,x))
~~~

**范围**　最后一项依「排斥的排斥」给吸引命名。第 98 页先看一个一排斥自身所得的规定。把这一步推广到每一个一，参第 100 页对彼此间原无直接差别的说明。

## 吸引的一从多数返回自身

[GW 11，99–100 页](<https://hegel.idealismedition.com/text?work=gw-11#page-113>)

> das Eins, das aus seiner Zerstreuung, aus der Vielheit in sich zurückkehrt

第 99 页把直接的一同返回自身的一分开说。后者以被吸引的许多一作自己的环节。到第 100 页，同自身合在一起的一已有了连续性。

### 1492

推论　[`theOneThatReturnsFromMany`](../../PhilosophyLean/HegelLogicSystem.lean#L2650)

若吸引的一从多数返回，这样返回便以原来的直接的一为自己的环节，并由合而为一取得连续性，那么它有连续性，且有被扬弃的一作为环节，和原来只具直接性的一有别。

~~~text
∀(X : 𝒰) (returnsFromMany, attractingOne, immediateOnly, continuous : X → Prop) (momentIn : X → X → Prop) . (∀(x : X) . attractingOne(x) ⟶ returnsFromMany(x)) ⟶ (∀(x : X) . returnsFromMany(x) ⟶ (∃(y : X) . momentIn(y,x))) ⟶ (∀(x : X) . immediateOnly(x) ⟶ (∀(y : X) . ¬momentIn(y,x))) ⟶ (∀(x : X) . returnsFromMany(x) ⟶ continuous(x)) ⟶ (∀(x : X) . attractingOne(x) ⟶ continuous(x) ∧ ¬immediateOnly(x) ∧ (∃(y : X) . momentIn(y,x)))
~~~

**范围**　环节专指从多数返回时保存在其中的直接的一。「连续性」依第 100 页对这种合一的说明。

## 各一同样吸引

[GW 11，100、102 页](<https://hegel.idealismedition.com/text?work=gw-11#page-114>)

> Es sind daher alle gleich attrahirend

起初似乎只有吸引的一能扬弃自己的为他之有，其余的保留这规定。若真如此，各一就须原已有直接的区别。第 102 页重申，每一个在排除其余各一上同它们相同。

### 1493

推论　[`allOnesEquallyAttract`](../../PhilosophyLean/HegelLogicSystem.lean#L2664)

若一者吸引、一者不吸引须以原有的直接区别为据，而各一之间并没有这种区别，那么既已有吸引的一，就可断定各一都吸引。

~~~text
∀(X : 𝒰) (one, attracts : X → Prop) (immediateDifference : X → X → Prop) . (∀(x, y : X) . one(x) ⟶ one(y) ⟶ attracts(x) ⟶ ¬attracts(y) ⟶ immediateDifference(x,y)) ⟶ (∀(x, y : X) . one(x) ⟶ one(y) ⟶ ¬immediateDifference(x,y)) ⟶ (∃(x : X) . one(x) ∧ attracts(x)) ⟶ (∀(y : X) . one(y) ⟶ attracts(y))
~~~

**范围**　「直接区别」指在吸引关系形成之前已有的区别。由不能有不吸引的一推到每个一都吸引，用了经典反证。

## 许多一在吸引中得到保存

[GW 11，100–101 页](<https://hegel.idealismedition.com/text?work=gw-11#page-115>)

> Aber die Erhaltung der Vielen heißt nichts anderes

若只剩孤零零的一个一，就退回到一和空。从多数返回的一仍以多数为它所排除者。第 101 页又把多数的保存解释为它们自身也在吸引。

### 1494

推论　[`howTheManyArePreserved`](../../PhilosophyLean/HegelLogicSystem.lean#L2675)

承接各一之间没有原先差别的论证。若至少有一个一已经吸引，而一个一自己也在吸引就使它保存在这一运动中，那么每一个一都吸引，也都得到保存。

~~~text
∀(X : 𝒰) (one, attracts, preserved : X → Prop) (immediateDifference : X → X → Prop) . (∀(x, y : X) . one(x) ⟶ one(y) ⟶ attracts(x) ⟶ ¬attracts(y) ⟶ immediateDifference(x,y)) ⟶ (∀(x, y : X) . one(x) ⟶ one(y) ⟶ ¬immediateDifference(x,y)) ⟶ (∃(x : X) . one(x) ∧ attracts(x)) ⟶ (∀(x : X) . one(x) ⟶ attracts(x) ⟶ preserved(x)) ⟶ (∀(x : X) . one(x) ⟶ attracts(x) ∧ preserved(x))
~~~

**范围**　原段从多数返回的一提供存在前提，式中只用到有一个一吸引。「保存」依第 101 页紧接着的解释，指许多一自身也扬弃自己的为他之有。

## 排斥以排除他者来保持自己

[GW 11，101 页](<https://hegel.idealismedition.com/text?work=gw-11#page-115>)

> diß Ausschliessen ist Setzen derselben als Seyender-für-Andere

第 101 页分两次把排斥和吸引放在一起考察。先看别的一。排除它们就把它们置为为他而有者。吸引的一保存自身，也正对别的一做这件事。

### 1495

推论　[`whatExclusionDoes`](../../PhilosophyLean/HegelLogicSystem.lean#L2687)

若排斥是排除他者，吸引的一则对他者保持自身，且这两种关系各自都把他者置为为他而有者，那么无论从排斥还是从吸引说，都可得到对他者所作的这一规定。

~~~text
∀(X : 𝒰) (repels, attracts, excludes, preservesItselfAgainst, setsAsBeingForAnother : X → X → Prop) . (∀(x, y : X) . repels(x,y) ⟶ excludes(x,y)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ setsAsBeingForAnother(x,y)) ⟶ (∀(x, y : X) . attracts(x,y) ⟶ preservesItselfAgainst(x,y)) ⟶ (∀(x, y : X) . preservesItselfAgainst(x,y) ⟶ setsAsBeingForAnother(x,y)) ⟶ (∀(x, y : X) . repels(x,y) ∨ attracts(x,y) ⟶ setsAsBeingForAnother(x,y))
~~~

**范围**　这是第 101 页先就他者说的共同规定。下一步还要看作排斥者自己所得的为他之有。

## 一以扬弃自己的被否定而保持自身

[GW 11，101 页](<https://hegel.idealismedition.com/text?work=gw-11#page-115>)

> indem es sein Negirtwerden aufhebt

排斥还有反过来的一面。它排斥自己从他者所得的为他之有。就此而言，排斥同吸引再次有同一规定。

### 1496

推论　[`whatTheOneCancelsInItself`](../../PhilosophyLean/HegelLogicSystem.lean#L2698)

沿用排除他者与对他者保持自己这两条说明。若排斥和吸引又都扬弃一自己所得的为他之有，那么从任一关系都能说出两项，一方面给他者以为他之有的规定，一方面扬弃自己所得的这一规定。

~~~text
∀(X : 𝒰) (repels, attracts, excludes, preservesItselfAgainst, setsAsBeingForAnother, cancelsItsOwnBeingForAnother : X → X → Prop) . (∀(x, y : X) . repels(x,y) ⟶ excludes(x,y)) ⟶ (∀(x, y : X) . excludes(x,y) ⟶ setsAsBeingForAnother(x,y)) ⟶ (∀(x, y : X) . attracts(x,y) ⟶ preservesItselfAgainst(x,y)) ⟶ (∀(x, y : X) . preservesItselfAgainst(x,y) ⟶ setsAsBeingForAnother(x,y)) ⟶ (∀(x, y : X) . repels(x,y) ⟶ cancelsItsOwnBeingForAnother(x,y)) ⟶ (∀(x, y : X) . attracts(x,y) ⟶ cancelsItsOwnBeingForAnother(x,y)) ⟶ (∀(x, y : X) . repels(x,y) ∨ attracts(x,y) ⟶ setsAsBeingForAnother(x,y) ∧ cancelsItsOwnBeingForAnother(x,y))
~~~

**范围**　前后两项所说的承担者有别。把他者置为为他而有，扬弃的则是自己由此所得的为他之有。

## 吸引所要成为的那一个一也在被扬弃者之中

[GW 11，101 页](<https://hegel.idealismedition.com/text?work=gw-11#page-115>)

> unter den vielen Eins, die aufgehoben werden sollen, sind alle Eins begriffen

吸引把许多一置为观念性的，成为一个自立的一。黑格尔接着指出，这里的许多一包括一切一，因而也包括吸引所要成为的那一个一。

### 1497

推论　[`theOneIncludedAmongTheMany`](../../PhilosophyLean/HegelLogicSystem.lean#L2713)

若吸引所要成为的是一个一，凡一都在许多一中，而这许多一都是被扬弃者，那么所要成为的那一个一也在其中，不能留下一个免于扬弃的结果。

~~~text
∀(X : 𝒰) (one, amongMany, sublated, resultOfAttraction : X → Prop) . (∀(x : X) . resultOfAttraction(x) ⟶ one(x)) ⟶ (∀(x : X) . one(x) ⟶ amongMany(x)) ⟶ (∀(x : X) . amongMany(x) ⟶ sublated(x)) ⟶ (∀(x : X) . resultOfAttraction(x) ⟶ amongMany(x) ∧ sublated(x)) ∧ ¬(∃(x : X) . resultOfAttraction(x) ∧ ¬sublated(x))
~~~

**范围**　中项是原文明确说的「一切一」。被扬弃的仍是这个一原有的直接性。

## 扬弃为他之有也就扬弃置它于此的活动

[GW 11，101–102 页](<https://hegel.idealismedition.com/text?work=gw-11#page-115>)

> so hebt sie eben so sehr das Setzen

第 101 页接着从活动一面重述。吸引把诸一置为为他而有者，又要扬弃一的为他之有。它由此连造成这一规定的设定本身也扬弃了。

### 1498

推论　[`howAttractionSublatesItsOwnAct`](../../PhilosophyLean/HegelLogicSystem.lean#L2727)

吸引把一置为为他而有者，又扬弃这一为他之有。若扬弃这个规定也扬弃把它设定起来的活动，那么吸引便扬弃了自己的设定。

~~~text
∀(A, Q : 𝒰) (attraction : A → Prop) (posits, sublates : A → Q → Prop) (sublatesAct : A → A → Prop) . (∀(a : A) . attraction(a) ⟶ (∃(q : Q) . posits(a,q) ∧ sublates(a,q))) ⟶ (∀(a, b : A) (q : Q) . sublates(a,q) ⟶ posits(b,q) ⟶ sublatesAct(a,b)) ⟶ (∀(a : A) . attraction(a) ⟶ sublatesAct(a,a))
~~~

**范围**　由规定推到设定这一规定的活动，依第 101 页末段的说法。q 限于这次为他之有，b 限于设定这一规定的活动。

## 从已给的物质推到二力

[GW 11，102–104 页](<https://hegel.idealismedition.com/text?work=gw-11#page-117>)

> Er setzt die Vorstellung der Materie voraus

按黑格尔的复述，康德从触觉所给的不可入性说到斥力。只有斥力又不能有我们所表象的物质，所以须加上引力。黑格尔指出两步都已经用了物质的表象。

### 1499

推论　[`inferringTheForcesFromGivenMatter`](../../PhilosophyLean/HegelLogicSystem.lean#L2739)

若已给的物质不可入，由不可入性得斥力，而只有斥力没有引力就不会有这样的物质，那么从已给的物质可推出它兼具斥力和引力。

~~~text
∀(X : 𝒰) (matter, impenetrable, repulsion, attraction : X → Prop) . (∀(x : X) . matter(x) ⟶ impenetrable(x)) ⟶ (∀(x : X) . impenetrable(x) ⟶ repulsion(x)) ⟶ (∀(x : X) . repulsion(x) ⟶ ¬attraction(x) ⟶ ¬matter(x)) ⟶ (∀(x : X) . matter(x) ⟶ repulsion(x) ∧ attraction(x))
~~~

**范围**　这是黑格尔复述的康德推论。肯定引力用了经典反证，反证所据仍是已有这种物质。

## 感知到物质的广延和凝聚，也可从中说到引力

[GW 11，104 页](<https://hegel.idealismedition.com/text?work=gw-11#page-118>)

> räumliche Ausdehnung und Zusammenhalt

若从感觉给出的不可入性便可认取斥力，那么在感知到的广延和凝聚里也有根据认取引力。黑格尔在这一步说明他为何只承认这种构造有分析的功绩。

### 1500

推论　[`extensionAndCohesionAlsoPerceived`](../../PhilosophyLean/HegelLogicSystem.lean#L2749)

若感知物质时既感到不可入性，也感到广延和凝聚，且反思能从前者认取斥力，从后两者认取引力，则以所感知的物质为据，两种力都可得出。

~~~text
∀(X : 𝒰) (perceivedMatter, perceivedImpenetrability, perceivedExtension, perceivedCohesion, repulsion, attraction : X → Prop) . (∀(x : X) . perceivedMatter(x) ⟶ perceivedImpenetrability(x) ∧ perceivedExtension(x) ∧ perceivedCohesion(x)) ⟶ (∀(x : X) . perceivedImpenetrability(x) ⟶ repulsion(x)) ⟶ (∀(x : X) . perceivedExtension(x) ⟶ perceivedCohesion(x) ⟶ attraction(x)) ⟶ (∀(x : X) . perceivedMatter(x) ⟶ repulsion(x) ∧ attraction(x))
~~~

**范围**　两种力的谓词都指凭所感知的规定能认取的力。由广延、凝聚说到引力是黑格尔自己提出的一步，承接他对康德如何取得斥力的复述。

## 相吸的各部分仍分立，吸引范围内就有排斥

[GW 11，105–106 页](<https://hegel.idealismedition.com/text?work=gw-11#page-120>)

> innerhalb jener Sphäre der Attraction

把吸引理解为接近一点，排斥理解为远离一点。若被吸引者只受吸引，便消失在吸引点。既还说有彼此接触的不同部分，就已把它们看成也被保持在彼此外面。

### 1501

推论　[`distinctPartsWithinTheSphereOfAttraction`](../../PhilosophyLean/HegelLogicSystem.lean#L2763)

若只受吸引而不受排斥的部分会归入吸引点，且还有一个受吸引的部分与该点分立，则这同一个部分也受排斥。

~~~text
∀(X, P : 𝒰) (attracted, repelled : X → Prop) (place : X → P) (centre : P) . (∀(x : X) . attracted(x) ⟶ ¬repelled(x) ⟶ place(x) = centre) ⟶ (∃(x : X) . attracted(x) ∧ place(x) ≠ centre) ⟶ (∃(x : X) . attracted(x) ∧ place(x) ≠ centre ∧ repelled(x))
~~~

**范围**　归入吸引点是原文讨论这种空间表象时所取的前提。由不能不受排斥推到受排斥，用了经典反证。

## 隔着空处发生关系与填满空处

[GW 11，106–107 页](<https://hegel.idealismedition.com/text?work=gw-11#page-120>)

> sie erhält die Atome in einer negativen Beziehung auf einander

把隔空作用归给引力，等于让它保持诸一的否定关系，先前这正是排斥的规定。又说斥力填满空间，则斥力撤掉空处，也就撤掉这一否定关系。

### 1502

推论　[`actingAcrossEmptySpace`](../../PhilosophyLean/HegelLogicSystem.lean#L2773)

若依所论说法，引力让间隔的空间空着，斥力填满空间，又按先前诸一的关系把留空解作保持否定关系，把填满解作撤去这关系，那么引力保持了原先归给排斥的规定，斥力却撤去了它。

~~~text
∀(X : 𝒰) (attraction, repulsion, leavesSpaceEmpty, fillsSpace, maintainsNegativeRelation, removesNegativeRelation : X → Prop) . (∀(x : X) . attraction(x) ⟶ leavesSpaceEmpty(x)) ⟶ (∀(x : X) . repulsion(x) ⟶ fillsSpace(x)) ⟶ (∀(x : X) . leavesSpaceEmpty(x) ⟶ maintainsNegativeRelation(x)) ⟶ (∀(x : X) . fillsSpace(x) ⟶ removesNegativeRelation(x)) ⟶ (∀(x : X) . attraction(x) ⟶ maintainsNegativeRelation(x)) ∧ (∀(x : X) . repulsion(x) ⟶ removesNegativeRelation(x))
~~~

**范围**　前两步复述所批评的说法，后两步用黑格尔先论一和空时的「否定关系」来解释空间。

## 行星沿轨道速度不等时，两力增减的解释

[GW 11，107 页](<https://hegel.idealismedition.com/text?work=gw-11#page-121>)

> die Größen derselben auseinander zu bringen

黑格尔说，用向心力和离心力的一增一减来解释行星速度不等，原说在减的力同样可以说成在增。他在这里没有写出轨道方程。

### 1503

概念与条件　[`contraryAssignmentsOfTheIncreasingForce`](../../PhilosophyLean/HegelLogicSystem.lean#L2785)

依黑格尔所说，同一速度不等现象容许两种说明，一种取向心力增、离心力减，另一种恰好相反。若同一力在同一说明中不能既增又减，那么无论指定哪一力增加，都有说明不这样说。两种说明有别，两力在说明中的位置也有别。

~~~text
∀(E, F : 𝒰) (explainsUnequalSpeed : E → Prop) (increases, decreases : E → F → Prop) (a, b : E) (centripetal, centrifugal : F) . (∀(e : E) (f : F) . increases(e,f) ⟶ ¬decreases(e,f)) ⟶ explainsUnequalSpeed(a) ⟶ explainsUnequalSpeed(b) ⟶ increases(a,centripetal) ⟶ decreases(a,centrifugal) ⟶ increases(b,centrifugal) ⟶ decreases(b,centripetal) ⟶ ¬(∀(e : E) . explainsUnequalSpeed(e) ⟶ increases(e,centripetal)) ∧ ¬(∀(e : E) . explainsUnequalSpeed(e) ⟶ increases(e,centrifugal)) ∧ a ≠ b ∧ centripetal ≠ centrifugal
~~~

**范围**　两种说明同样说得通是这里沿用的判断。原文没有给出足以证成这项判断的天体运动方程。

## 田地改了大小仍是田地

[GW 11，109–110 页](<https://hegel.idealismedition.com/text?work=gw-11#page-124>)

> so bleibt er Acker vor wie nach

质的界限使某物成为这个某物。量的界限可变而所限者仍在。黑格尔先举一块田，改动它的大小仍是田，若改掉使它成为田的规定，它就成了草地、树林等。

### 1504

例证　[`theFieldAfterItsBoundaryIsMoved`](../../PhilosophyLean/HegelLogicSystem.lean#L2797)

若只改田地的大小仍是田地，而例中变成草地或树林就已不再是田地，则从田地到草地或树林的变化不能只是大小改变。

~~~text
∀(X : 𝒰) (field, meadow, forest : X → Prop) (altersExtentOnly : X → X → Prop) . (∀(x, y : X) . field(x) ⟶ altersExtentOnly(x,y) ⟶ field(y)) ⟶ (∀(y : X) . meadow(y) ∨ forest(y) ⟶ ¬field(y)) ⟶ (∀(x, y : X) . field(x) ⟶ meadow(y) ∨ forest(y) ⟶ ¬altersExtentOnly(x,y))
~~~

**范围**　三种称呼按例中这块地前后的用途来取，排除田地仅就已经改成草地或树林说。

## 红有强弱，变为蓝则红已止息

[GW 11，110 页](<https://hegel.idealismedition.com/text?work=gw-11#page-124>)

> Ein Roth, das intensiver oder schwächer ist, ist immer Roth

紧接着田地的例子，原文说强一些或弱一些仍是红。若质有改变则不再红，例如变成蓝。量的规定这样可变，因为有在变化中保持的东西。

### 1505

例证　[`aRedThatVariesInIntensity`](../../PhilosophyLean/HegelLogicSystem.lean#L2806)

从给定的红出发。若例中的强弱变化仍保持红，而变为蓝就不再红，那么增强或减弱后的颜色仍红，尚未变为蓝。

~~~text
∀(X : 𝒰) (red, blue : X → Prop) (strongerRed, weakerRed : X → X → Prop) (sample : X) . red(sample) ⟶ (∀(x, y : X) . red(x) ⟶ strongerRed(x,y) ∨ weakerRed(x,y) ⟶ red(y)) ⟶ (∀(x : X) . blue(x) ⟶ ¬red(x)) ⟶ (∀(y : X) . strongerRed(sample,y) ∨ weakerRed(sample,y) ⟶ red(y) ∧ ¬blue(y))
~~~

**范围**　强弱只取原文所说「较强或较弱的红」的范围。原文没有给这段范围规定数值。

## 以可增可减来定义大小已经用到大小

[GW 11，110 页](<https://hegel.idealismedition.com/text?work=gw-11#page-124>)

> mehr groß, vermindern weniger groß machen

增大解作使之更大，减小解作使之较小。由此可见大小这一规定已在定义中。黑格尔同时保留其中有用的一点，即同一事物对于自己的多些少些无所关切。

### 1506

推论　[`greaterAndLessAlreadyUseMagnitude`](../../PhilosophyLean/HegelLogicSystem.lean#L2817)

若大小的定义至少用到增减之一，增减用到更大或更小，而更大更小都已用到大小，则沿用解释中的前提，增和减各自都预设了大小，用到其中一项的定义也就预设了大小。

~~~text
∀(D : 𝒰) (uses, presupposes : D → D → Prop) (definition, increase, decrease, greater, less, magnitude : D) . (uses(definition,increase) ∨ uses(definition,decrease)) ⟶ uses(increase,greater) ⟶ uses(decrease,less) ⟶ uses(greater,magnitude) ⟶ uses(less,magnitude) ⟶ (∀(x, y : D) . uses(x,y) ⟶ presupposes(x,y)) ⟶ (∀(x, y, z : D) . uses(x,y) ⟶ presupposes(y,z) ⟶ presupposes(x,z)) ⟶ (presupposes(increase,magnitude) ∧ presupposes(decrease,magnitude)) ∧ presupposes(definition,magnitude)
~~~

**范围**　最后两项说明怎样把释词所用的规定逐层带回定义。

## 吸引在量中成为连续性的环节

[GW 11，108–109、111 页](<https://hegel.idealismedition.com/text?work=gw-11#page-125>)

> Die Attraction ist auf diese Weise das Moment der Continuität

互相排斥的诸一已经合而为一。吸引使一同自身关联，排斥又使它同作为他者的自身关联。这样扩展开的统一中，互相外在的诸一仍有同一规定。

### 1507

推论　[`attractionAsContinuityInQuantity`](../../PhilosophyLean/HegelLogicSystem.lean#L2998)

若互相排斥的诸一合成的统一仍含有多数，诸一在其中相同又不被界限隔断，那么依此处对连续性的说明，这个统一既连续又含有多数。

~~~text
∀(X : 𝒰) (joined, many, selfEqual, uninterrupted, continuous : X → Prop) . (∀(x : X) . joined(x) ⟶ many(x) ∧ selfEqual(x)) ⟶ (∀(x : X) . joined(x) ⟶ uninterrupted(x)) ⟶ (∀(x : X) . many(x) ⟶ selfEqual(x) ⟶ uninterrupted(x) ⟶ continuous(x)) ⟶ (∀(x : X) . joined(x) ⟶ continuous(x) ∧ many(x))
~~~

**范围**　「合成的统一」承前文吸引所得。连续性在此指互相外在的诸一的自同性。

## 离散留下可区别性，诸一之间没有空隙

[GW 11，111–112 页](<https://hegel.idealismedition.com/text?work=gw-11#page-126>)

> nur als Unterscheidbarkeit vorhanden

排斥使自同一展开为多数。这里诸一已经连续，空不再充当它们的关系。黑格尔因而将这种离散说成彼此汇流的离散。

### 1508

推论　[`discretionAsDistinguishability`](../../PhilosophyLean/HegelLogicSystem.lean#L3010)

纯量中的离散既使诸一可以区别，又保持连续不断。若由空把诸一分开就会打断连续性，则这里既有可区别性，又无把诸一分开的空。

~~~text
∀(X : 𝒰) (discreteMoment, distinguishable, separatedByVoid, interrupted : X → Prop) . (∀(x : X) . discreteMoment(x) ⟶ distinguishable(x) ∧ ¬interrupted(x)) ⟶ (∀(x : X) . separatedByVoid(x) ⟶ interrupted(x)) ⟶ (∀(x : X) . discreteMoment(x) ⟶ distinguishable(x) ∧ ¬separatedByVoid(x))
~~~

**范围**　第一项专指量中的离散。前文讨论原子时曾把诸一设想为彼此隔着空。

## 空间的彼此外在与时间的消逝

[GW 11，113 页](<https://hegel.idealismedition.com/text?work=gw-11#page-127>)

> ein Zunichtewerden, das stätig wieder das Zunichtewerden dieses Vergehens ist

空间处处在自身之外而连续不绝。时间是消逝，这一消逝又不断地消逝。黑格尔借此说明，量的外在化仍是自身的产生。

### 1509

例证　[`spaceAndTimeAsExamplesOfPureQuantity`](../../PhilosophyLean/HegelLogicSystem.lean#L2986)

空间在彼此外在中连续不绝。时间也外在于自身，其中消逝本身又消逝。若后者使时间不断自行产生，以这种外在而连续的状态说明纯量，则空间和时间都显出纯量这一面。

~~~text
∀(X : 𝒰) (externalToItself, uninterrupted, vanishingOfVanishing, renewsItself, exhibitsPureQuantity : X → Prop) (space, time : X) . externalToItself(space) ⟶ uninterrupted(space) ⟶ externalToItself(time) ⟶ vanishingOfVanishing(time) ⟶ (∀(x : X) . vanishingOfVanishing(x) ⟶ renewsItself(x)) ⟶ (∀(x : X) . renewsItself(x) ⟶ uninterrupted(x)) ⟶ (∀(x : X) . externalToItself(x) ⟶ uninterrupted(x) ⟶ exhibitsPureQuantity(x)) ⟶ exhibitsPureQuantity(space) ∧ exhibitsPureQuantity(time)
~~~

**范围**　「消逝又消逝」如何成为不断的自身产生，依原文对此例的解释。结论只说两者作为纯量例子的一面。

## 引斯宾诺莎论量在想象和理智中的两种考察

[GW 11，112–113 页](<https://hegel.idealismedition.com/text?work=gw-11#page-127>)

> infinita, unica et indivisibilis reperietur

黑格尔引《伦理学》第一部命题十五附释。量在想象中有限、可分、由部分组成。理智把量作为实体来把握，所得是无限、唯一、不可分。

### 1510

概念与条件　[`quantityInImaginationAndIntellect`](../../PhilosophyLean/HegelLogicSystem.lean#L3022)

依黑格尔所引拉丁文，同一个量在想象中有限、可分而且复合，作为实体来把握则无限、唯一而不可分。若不可分排除可分，这两种考察便有别，有限与复合、无限与唯一各归其位。

~~~text
∀(M : 𝒰) (finite, divisible, composite, infinite, unique, indivisible : M → Prop) (inImagination, asSubstance : M) . finite(inImagination) ⟶ divisible(inImagination) ⟶ composite(inImagination) ⟶ infinite(asSubstance) ⟶ unique(asSubstance) ⟶ indivisible(asSubstance) ⟶ (∀(m : M) . indivisible(m) ⟶ ¬divisible(m)) ⟶ (finite(inImagination) ∧ composite(inImagination)) ∧ (infinite(asSubstance) ∧ unique(asSubstance)) ∧ inImagination ≠ asSubstance
~~~

**范围**　M 指考察同一量的方式。引文据本页黑格尔的转引。

## 莱布尼茨论物质与量，黑格尔接着说明同一规定的存在方式

[GW 11，113 页](<https://hegel.idealismedition.com/text?work=gw-11#page-127>)

> Non omnino improbabile est

引文只说物质与量实在相同也未必就不大可能。接下来「事实上」一句才是黑格尔自己的判断，量为纯粹思想规定，物质则是同一规定在外在实存中。

### 1511

概念与条件　[`matterAsQuantityInExternalExistence`](../../PhilosophyLean/HegelLogicSystem.lean#L3034)

若量作为纯粹思想规定，同物质在外在实存中所呈现的是同一规定，那么可以就同一项说它是量的规定、物质的规定，并在物质中有外在实存。

~~~text
∀(F, X : 𝒰) (thoughtDetermination, inExternalExistence : F → X → Prop) (determinationOf : F → X → Prop) (quantity, matter : X) . (∃(d : F) . thoughtDetermination(d,quantity) ∧ inExternalExistence(d,matter)) ⟶ (∀(d : F) (x : X) . thoughtDetermination(d,x) ∨ inExternalExistence(d,x) ⟶ determinationOf(d,x)) ⟶ (∃(d : F) . determinationOf(d,quantity) ∧ determinationOf(d,matter) ∧ inExternalExistence(d,matter))
~~~

**范围**　同一项作见证所据的是黑格尔自己的断语。所引莱布尼茨原句的口气较为审慎。

## 问墨水由什么构成，仍答墨水

[GW 11，115–116 页](<https://hegel.idealismedition.com/text?work=gw-11#page-130>)

> daß die Dinte aus Dinte bestehe

黑格尔把说出某一个复合物的成分，同解释复合作为复合区分开来。若把所求的单纯者只当作相对单纯、仍是复合的东西，原来关于复合的提问就重现了。

### 1512

概念与条件　[`whatTheInkAnswerRepeats`](../../PhilosophyLean/HegelLogicSystem.lean#L3046)

若复合者都还有待说明它由什么构成，而能从根本上说明复合的成分应当不再留下这个问题，那么为一个复合物指出另一复合物作成分时，这一问在两处都还成立，给出的成分没有说明复合本身。

~~~text
∀(X : 𝒰) (composite, callsForExplanation, settlesCompositionAsSuch : X → Prop) (proposedAsConstituent : X → X → Prop) . (∀(x : X) . composite(x) ⟶ callsForExplanation(x)) ⟶ (∀(x, y : X) . proposedAsConstituent(y,x) ⟶ settlesCompositionAsSuch(y) ⟶ ¬callsForExplanation(y)) ⟶ (∀(x, y : X) . composite(x) ⟶ proposedAsConstituent(y,x) ⟶ composite(y) ⟶ callsForExplanation(x) ∧ callsForExplanation(y) ∧ ¬settlesCompositionAsSuch(y))
~~~

**范围**　按第 116 页，分析某种具体混合物时尽可指出仍然复合的成分。第二项要求只用于原文所说的「复合本身」。

## 正题证明中括号里的理由

[GW 11，116–117 页](<https://hegel.idealismedition.com/text?work=gw-11#page-131>)

> die Zusammensetzung nur zufällige Relation

康德在括号里说，组合对实体只是偶然的关系，实体须能离开它而持存。黑格尔把这句移到推论开头，由此考察在思想中撤去一切组合后所余的东西。

### 1513

推论　[`whatRemainsWhenCompositionIsRemoved`](../../PhilosophyLean/HegelLogicSystem.lean#L3060)

若可在思想中撤去一切组合，仍有实体性的东西留下，留下的又不再是复合物，那么按实体性的东西无组合便单纯，可得有一个单纯的实体性余项。

~~~text
∀(X, S : 𝒰) (stripped : S → Prop) (substantial, simple, composite : X → Prop) (remains : S → X → Prop) . (∃(s : S) . stripped(s)) ⟶ (∀(s : S) . stripped(s) ⟶ (∃(x : X) . substantial(x) ∧ remains(s,x))) ⟶ (∀(s : S) (x : X) . stripped(s) ⟶ remains(s,x) ⟶ ¬composite(x)) ⟶ (∀(x : X) . substantial(x) ⟶ ¬composite(x) ⟶ simple(x)) ⟶ (∃(s : S) (x : X) . stripped(s) ∧ substantial(x) ∧ remains(s,x) ∧ simple(x))
~~~

**范围**　康德括号内所言参《纯粹理性批判》AA III 302 第 2 至 4 行。这里推出有所余且所余单纯。正题还说每个复合实体都由单纯部分构成。

## 在结论中重现的组合偶然性

[GW 11，117–118 页](<https://hegel.idealismedition.com/text?work=gw-11#page-131>)

> die Zufälligkeit der Zusammensetzung als Folge aufgeführt

黑格尔将括号内「组合只是偶然关系」同末句「组合只是一种外在状态」连读。它在撤去一切组合时已经派上用场，末句又列为结果。

### 1514

概念与条件　[`theClaimUsedAgainInTheConclusion`](../../PhilosophyLean/HegelLogicSystem.lean#L3074)

末句凭单纯性而立，单纯性的证明要能撤去组合，能撤去组合又用了组合是偶然关系这一点。若论证沿用其根据的前提，则证明单纯性和最后下结论时都已用到组合的偶然性。

~~~text
∀(P : 𝒰) (presupposes : P → P → Prop) (conclusion, simplicity, removal, contingency : P) . presupposes(conclusion,simplicity) ⟶ presupposes(simplicity,removal) ⟶ presupposes(removal,contingency) ⟶ (∀(a, b, c : P) . presupposes(a,b) ⟶ presupposes(b,c) ⟶ presupposes(a,c)) ⟶ presupposes(simplicity,contingency) ∧ presupposes(conclusion,contingency)
~~~

**范围**　依黑格尔把前后措辞读作同一要求。可同康德 AA III 302 第 2 至 9 行对读。

## 反题把单纯的实体性部分放进空间

[GW 11，118–119 页](<https://hegel.idealismedition.com/text?work=gw-11#page-132>)

> Also nimmt das Einfache einen Raum ein

依所引反题证明，每一部分占有一段空间。凡实在地占有空间者都含有彼此外在的杂多，因而复合。若先说第一部分是单纯的，就会对同一部分说它既单纯又复合。

### 1515

推论　[`anAllegedlySimplePartOccupyingSpace`](../../PhilosophyLean/HegelLogicSystem.lean#L3086)

若每一个实体性部分都占有空间，凡实在地占有空间者自身都含有彼此外在的杂多，因而复合，单纯者又排除复合，那么这些实体性部分没有一个单纯。

~~~text
∀(X : 𝒰) (substantialPart, occupiesSpace, manifold, composite, simple : X → Prop) . (∀(x : X) . substantialPart(x) ⟶ occupiesSpace(x)) ⟶ (∀(x : X) . occupiesSpace(x) ⟶ manifold(x)) ⟶ (∀(x : X) . manifold(x) ⟶ composite(x)) ⟶ (∀(x : X) . simple(x) ⟶ ¬composite(x)) ⟶ (∀(x : X) . substantialPart(x) ⟶ ¬simple(x))
~~~

**范围**　论域取这段论证所说的实在者。「占有空间者自身含有杂多」依所引反题的明文，参康德 AA III 301、303。

## 若组合是外在关系，空间性也随之成了外在关系

[GW 11，118–119 页](<https://hegel.idealismedition.com/text?work=gw-11#page-132>)

> die Räumlichkeit, als in der allein die Zusammensetzung möglich seyn soll

黑格尔追问前提的用法。反题先把组合称为外在关系，再从这关系只在空间中可能，推到实体自身的组成。按他对「外在」的理解，空间关系便还触不到实体的本性。

### 1516

概念与条件　[`whatIsExternalToTheSubstances`](../../PhilosophyLean/HegelLogicSystem.lean#L3096)

若组合对实体外在，空间性是这种组合的条件，又依黑格尔的读法把这一外在性也归给它的空间条件，那么空间性同样对实体外在，因而没有规定实体的本性。

~~~text
∀(R : 𝒰) (externalToSubstance, determinesNature : R → Prop) (conditionOf : R → R → Prop) (composition, spatiality : R) . externalToSubstance(composition) ⟶ conditionOf(spatiality,composition) ⟶ (∀(r : R) . conditionOf(r,composition) ⟶ externalToSubstance(composition) ⟶ externalToSubstance(r)) ⟶ (∀(r : R) . externalToSubstance(r) ⟶ ¬determinesNature(r)) ⟶ externalToSubstance(spatiality) ∧ ¬determinesNature(spatiality)
~~~

**范围**　把外在性从组合移到空间条件是黑格尔批评中的一步。康德 AA III 305 所论的限定是现象及其可能条件。

## 黑格尔所说的显微镜与康德反题第二句

[康德 AA III 303，第 3 至 22 行。对读 GW 11，119 页](<https://www.korpora.org/Kant/aa03/303.html>)

> von dem Nichtbewußtsein eines solchen Mannigfaltigen

黑格尔用显微镜和细刀至今未遇单纯者来概述反题。康德另论反题第二句时要求说明，任何可能直观中都不可能有杂多。没有意识到杂多并不足以给出这项证明。

### 1517

概念与条件　[`whatWouldCertifyAbsoluteSimplicity`](../../PhilosophyLean/HegelLogicSystem.lean#L3145)

若证成绝对单纯须证成在对象的任何直观中都不可能有杂多，而单凭没有意识到杂多不能证成这种不可能，那么单凭这一知觉也不能证成绝对单纯。

~~~text
∀(P : 𝒰) (noManifoldNoticed, showsImpossibilityOfManifold, certifiesSimplicity : P → Prop) . (∀(p : P) . certifiesSimplicity(p) ⟶ showsImpossibilityOfManifold(p)) ⟶ (∀(p : P) . noManifoldNoticed(p) ⟶ ¬showsImpossibilityOfManifold(p)) ⟶ (∀(p : P) . noManifoldNoticed(p) ⟶ ¬certifiesSimplicity(p))
~~~

**范围**　依康德 AA III 303 第 3 至 22 行，结论关乎知觉足以证明什么。黑格尔引显微镜和细刀时说的是感官未遇单纯者，见 GW 11 第 119 页。

**相关校读证明**　[WdL.manifoldInAnyAdmissibleIntuition](../companion/WdL.md#s4)

## 正题所留下的实体与反题中的空间部分

[GW 11，116–120 页](<https://hegel.idealismedition.com/text?work=gw-11#page-133>)

> die Trennung und directe Behauptung

黑格尔指出，正题把组合的偶然性放进证明，反题把实体放进连续的空间。合看两段推论，须另标明正题留下的东西是否也受反题对空间中实在者的规定。

### 1518

推论　[`whatItTakesToApplyBothArgumentsToTheSameThing`](../../PhilosophyLean/HegelLogicSystem.lean#L3109)

按正题的条件，撤去一切组合仍有单纯的实体性东西留下。按反题的空间条件，空间中的这些部分都不能单纯。两边若沿用同一对单纯、复合规定，就有一个正题所得的单纯者不在反题所论的空间部分之列。

~~~text
∀(X, S : 𝒰) (stripped : S → Prop) (substantial, simple, composite : X → Prop) (remains : S → X → Prop) (spatialPart, occupiesSpace, manifold : X → Prop) . (∃(s : S) . stripped(s)) ⟶ (∀(s : S) . stripped(s) ⟶ (∃(x : X) . substantial(x) ∧ remains(s,x))) ⟶ (∀(s : S) (x : X) . stripped(s) ⟶ remains(s,x) ⟶ ¬composite(x)) ⟶ (∀(x : X) . substantial(x) ⟶ ¬composite(x) ⟶ simple(x)) ⟶ (∀(x : X) . spatialPart(x) ⟶ occupiesSpace(x)) ⟶ (∀(x : X) . occupiesSpace(x) ⟶ manifold(x)) ⟶ (∀(x : X) . manifold(x) ⟶ composite(x)) ⟶ (∀(x : X) . simple(x) ⟶ ¬composite(x)) ⟶ (∃(x : X) . substantial(x) ∧ simple(x) ∧ ¬spatialPart(x))
~~~

**范围**　两段的共同用语使这一推断成立。论域的分别可同康德 AA III 304 至 305 页给正题、反题所加的说明对读。

## 分割仍是可分，所到之处还有分割的可能

[GW 11，119–120 页](<https://hegel.idealismedition.com/text?work=gw-11#page-134>)

> das Theilen bleibt Theilbarkeit

按连续性说，作为单个的一只是被扬弃的环节。分割没有实际达到原子。按离散性说，诸一又全都相等，这种相等已经含有连续性。

### 1519

推论　[`divisionWithoutAnUltimateAtom`](../../PhilosophyLean/HegelLogicSystem.lean#L3155)

若连续量的每一段都可能再分出仍属连续量的一段，而不可分者没有可能的真部分，那么随取一段，都可指出一个可能分出的部分，它本身仍非不可分。

~~~text
∀(X : 𝒰) (withinContinuum, indivisible : X → Prop) (possiblePart : X → X → Prop) . (∀(x : X) . withinContinuum(x) ⟶ (∃(y : X) . possiblePart(y,x) ∧ withinContinuum(y))) ⟶ (∀(x : X) . indivisible(x) ⟶ (∀(y : X) . ¬possiblePart(y,x))) ⟶ (∀(x : X) . withinContinuum(x) ⟶ (∃(y : X) . possiblePart(y,x) ∧ ¬indivisible(y)))
~~~

**范围**　关系表示可以分出真部分。对所得者再用一次可分的前提，两次都保留可能的语气。

## 连续量和离散量各有两个环节

[GW 11，121–122 页](<https://hegel.idealismedition.com/text?work=gw-11#page-136>)

> jede dieser Größen beyde Momente

两种量的分别在于哪个环节作根本规定。连续量在自身之外展开，保留了一的可能。离散量的许多一有相同的单位，连续性正在其中。

### 1520

推论　[`bothMagnitudesContainBothMoments`](../../PhilosophyLean/HegelLogicSystem.lean#L3178)

若连续量在连续中有立一的可能，离散量在离散中有共同单位，前者的可能性给出离散环节，后者的共同单位给出连续环节，那么任一类量都有连续和离散两项。

~~~text
∀(X : 𝒰) (continuousMagnitude, discreteMagnitude, hasContinuity, hasDiscretion, hasCommonUnit, makesOnePossible : X → Prop) . (∀(x : X) . continuousMagnitude(x) ⟶ hasContinuity(x) ∧ makesOnePossible(x)) ⟶ (∀(x : X) . discreteMagnitude(x) ⟶ hasDiscretion(x) ∧ hasCommonUnit(x)) ⟶ (∀(x : X) . makesOnePossible(x) ⟶ hasDiscretion(x)) ⟶ (∀(x : X) . hasCommonUnit(x) ⟶ hasContinuity(x)) ⟶ (∀(x : X) . continuousMagnitude(x) ∨ discreteMagnitude(x) ⟶ hasContinuity(x) ∧ hasDiscretion(x))
~~~

**范围**　前后两个推论各有自己的根据，分别用到一的可能和诸一的相等。

## 空间中处处可立一

[GW 11，112、122 页](<https://hegel.idealismedition.com/text?work=gw-11#page-136>)

> daß das Eins allenthalben an ihnen gesetzt werde

这并非泛说此处也可有他物，例如石头所在处可以有一棵树。能处处立一，在于一的原则已经保存在连续量自身。

### 1521

概念与条件　[`onePossibleThroughoutTheContinuum`](../../PhilosophyLean/HegelLogicSystem.lean#L3167)

若连续量保留一的原则，有此原则便能在其中任一处立一，那么连续量中没有一处可从这种可能中除去。

~~~text
∀(X, P : 𝒰) (continuous, retainsPrincipleOfOne : X → Prop) (placeIn, canSetOneAt : P → X → Prop) . (∀(x : X) . continuous(x) ⟶ retainsPrincipleOfOne(x)) ⟶ (∀(x : X) . retainsPrincipleOfOne(x) ⟶ (∀(p : P) . placeIn(p,x) ⟶ canSetOneAt(p,x))) ⟶ (∀(x : X) . continuous(x) ⟶ ¬(∃(p : P) . placeIn(p,x) ∧ ¬canSetOneAt(p,x)))
~~~

**范围**　以位置写出「处处」的范围。这里谈的是可立一，连续量并未预先分成许多个一。

## 一在诸一的统一上成为界限

[GW 11，122–123 页](<https://hegel.idealismedition.com/text?work=gw-11#page-137>)

> das Eins wird an der Einheit zur Grenze

许多一若只合而为一，便仍是连续量。离散量还有否定这一面。这时一就成为统一上的界限，圈定的正是有共同单位的许多一。

### 1522

推论　[`aLimitOnTheContinuityOfTheMany`](../../PhilosophyLean/HegelLogicSystem.lean#L3205)

若离散量以一为原则，一又是落在统一上的否定，依此处对界限的说明，则对每个离散量都能指出这个一，它也就是统一上的界限。

~~~text
∀(X, L : 𝒰) (discrete : X → Prop) (itsOne, negatesAtUnity, isLimitOn : L → X → Prop) . (∀(x : X) . discrete(x) ⟶ (∃(l : L) . itsOne(l,x))) ⟶ (∀(l : L) (x : X) . itsOne(l,x) ⟶ negatesAtUnity(l,x)) ⟶ (∀(l : L) (x : X) . itsOne(l,x) ⟶ negatesAtUnity(l,x) ⟶ isLimitOn(l,x)) ⟶ (∀(x : X) . discrete(x) ⟶ (∃(l : L) . itsOne(l,x) ∧ isLimitOn(l,x)))
~~~

**范围**　第二项说到的是用一来规定诸一的连续性这一步。界限的所依仍是这种连续性。

## 界限把诸一包括在内，连续性又越出界限

[GW 11，123–125 页](<https://hegel.idealismedition.com/text?work=gw-11#page-137>)

> die über die Grenze und diß Eins hinausgeht

界限本身作为一而同自身发生关系，因而可以围住诸一。所限的有作为连续性仍通到这个一之外。下面将由一所围住的许多一说成数目。

### 1523

概念与条件　[`continuityExtendsBeyondAnEnclosingLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L3216)

若一界限圈住的量中有一项属于这连续性，越出它仍有一项属于同一连续性，且越出者不在所圈之内，则有相异的内外两项同属这一个连续性。

~~~text
∀(X, L, U : 𝒰) (limitOn : L → X → Prop) (encloses, beyond : L → U → Prop) (belongsToContinuity : U → X → Prop) . (∀(l : L) (x : X) . limitOn(l,x) ⟶ (∃(i : U) . encloses(l,i) ∧ belongsToContinuity(i,x))) ⟶ (∀(l : L) (x : X) . limitOn(l,x) ⟶ (∃(j : U) . beyond(l,j) ∧ belongsToContinuity(j,x))) ⟶ (∀(l : L) (i : U) . beyond(l,i) ⟶ ¬encloses(l,i)) ⟶ (∀(l : L) (x : X) . limitOn(l,x) ⟶ (∃(i, j : U) . encloses(l,i) ∧ ¬encloses(l,j) ∧ belongsToContinuity(i,x) ∧ belongsToContinuity(j,x) ∧ i ≠ j))
~~~

**范围**　取有所圈定的量，用内外两项说明原文所说「包括」和「越出」的关系。

## 诸一共有的单位

[GW 11，121、125–126 页](<https://hegel.idealismedition.com/text?work=gw-11#page-139>)

> dieselbe Einheit haben

离散量的连续性见于每一份都是同一个单位。数中的一既是单位，也扩展成多数。单位相同才可把这些份合起来说有多少。

### 1524

辅助引理　[`theSameUnitInTheMany`](../../PhilosophyLean/HegelLogicSystem.lean#L292)

若每一份都以同一个一为单位，那么任取其中两份，它们的单位相同。

~~~text
∀(U, I : 𝒰) (unitOf : I → U) (u : U) . (∀(i : I) . unitOf(i) = u) ⟶ (∀(i, j : I) . unitOf(i) = unitOf(j))
~~~

**范围**　单位相同是离散量中连续的一面。份和作为单位的一分开来写。

## 量有了界限就是定量

[GW 11，123–124 页](<https://hegel.idealismedition.com/text?work=gw-11#page-138>)

> an der continuirlichen ist die Grenze als Grenze der Continuität

连续量的界限在其连续性上，离散量的界限则是在原先无差别的多数上的否定。两者到了成为定量这一步，都由量内在的一来规定。

### 1525

概念与条件　[`howEachMagnitudeBecomesAQuantum`](../../PhilosophyLean/HegelLogicSystem.lean#L3362)

若界定连续性和界定多数都使量有界限，依有界限的量即定量，给定这两种界限中的任何一种都得到定量。

~~~text
∀(X, L : 𝒰) (limitsContinuity, limitsMany, limitOn : L → X → Prop) (quantum : X → Prop) . (∀(l : L) (x : X) . limitsContinuity(l,x) ∨ limitsMany(l,x) ⟶ limitOn(l,x)) ⟶ (∀(x : X) . quantum(x) ↔ (∃(l : L) . limitOn(l,x))) ⟶ (∀(x : X) . (∃(l : L) . limitsContinuity(l,x)) ∨ (∃(l : L) . limitsMany(l,x)) ⟶ quantum(x))
~~~

**范围**　对应第 124 页初说定量的两种情况。到定量有了充分的规定，才说它是数。

## 被包括的许多一构成数目，数目本身又划定这个数

[GW 11，125–126 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> die Anzahl macht selbst diese Begrenzung aus

数以一为单位。数目是这样的单位有多少。说一个十、一个百时，许多一既在界限之内，又正构成这一界限。

### 1526

辅助引理　[`theManyAreTheBoundaryOfTheNumber`](../../PhilosophyLean/HegelLogicSystem.lean#L3375)

以同一单位重复若干份来表示数。以内含的份数为数目，那么两份列举的数目相同，当且仅当重复的次数相同。

~~~text
∀(U : 𝒰) (unit : U) (m, n : ℕ) . len(List.replicate(m,unit)) = len(List.replicate(n,unit)) ↔ m = n
~~~

**范围**　有限列举以长度表示数目，下文还要把这样所得的整个数当作一个单位。

**相关校读证明**　[WdL.oneNumberAndItsUnits](../companion/WdL.md#s5)

## 一个十与十个一

[GW 11，126 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> Die Zahl hat also zu ihren Momenten die Einheit und die Anzahl

说「一个十」时，把内含十个一的数再当作一。展开这个一，数目又是十。这样可在一次计数中分辨 Einheit 与 Anzahl。

### 1527

例证　[`oneTenAndTenOnes`](../../PhilosophyLean/HegelLogicSystem.lean#L3395)

把十个一合计为一个十，按十来计只有一份，把这份展开按原来的单位计则有十份。

~~~text
∀(U : 𝒰) (u : U) . len(List.replicate(1,List.replicate(10,u))) = 1 ∧ len(List.join(List.replicate(1,List.replicate(10,u)))) = 10
~~~

**范围**　前后用的单位不同，合看见出「一个十」的两层说法。

## 数目使一个十和一个百有别

[GW 11，126–127 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> die Unterscheidung der Zahl von andern

十和百都可说是一个。数自身包含单位与数目的区别。十和百各有确定的数目，两数之别见于将它们相比较的外在反思。

### 1528

例证　[`theDeterminateCountWithinTheNumber`](../../PhilosophyLean/HegelLogicSystem.lean#L3434)

一个十和一个百各作为整体来数，份数相同。按它们内部同样的单位来数，份数有别。

~~~text
∀(U : 𝒰) (u : U) . len(List.replicate(1,List.replicate(10,u))) = len(List.replicate(1,List.replicate(100,u))) ∧ len(List.replicate(10,u)) ≠ len(List.replicate(100,u))
~~~

**范围**　用原文的两个数作例。这里相同的是把一个整体计作一份。

## 十个十合为一个百

[GW 11，126 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> im Zehen, im Hundert

同一确定的数目可按先前的一来计，也可以十为单位计。两个数目在一个百中合到一起。

### 1529

例证　[`aHundredAsTenTens`](../../PhilosophyLean/HegelLogicSystem.lean#L3403)

十个十展开后同一百个一的数目相等，按十为单位数则只有十份。

~~~text
∀(U : 𝒰) (u : U) . len(List.join(List.replicate(10,List.replicate(10,u)))) = len(List.replicate(100,u)) ∧ len(List.replicate(10,List.replicate(10,u))) = 10
~~~

**范围**　以十、百两例作一次换算，说明把一个数作单位时数目的变化。

## 用同一个单位计两组数目

[GW 11，126、131–132 页](<https://hegel.idealismedition.com/text?work=gw-11#page-146>)

> als Anzahl einer und derselben Einheit

外延量的界限本身就是许多一。计入前后各一组时，两组的一相同，合在一起的数目可由两次数目相加而得。

### 1530

辅助引理　[`joiningNumbersOfOneUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L3412)

把同一单位的 m 份和 n 份顺次列在一起，所得正是以这一单位列出的 m 加 n 份。

~~~text
∀(U : 𝒰) (u : U) (m, n : ℕ) . List.replicate(m,u) ++ List.replicate(n,u) = List.replicate(m+n,u)
~~~

**范围**　两组同用一个单位。这里相加的是份数。

## 单位既定时，内含的数目定出外延量

[GW 11，126、131–132 页](<https://hegel.idealismedition.com/text?work=gw-11#page-145>)

> Das Quantum hat seine Bestimmtheit als Grenze in der Anzahl

取共同的单位，外延量的界限落在这样的单位有多少。把一个较大的单位还原成原先的若干个一，可以具体说明何时两次数目必相同。

### 1531

推论　[`whichCountIsFixedByTheUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L3424)

若大单位固定含有正数个原单位，那么两批按原单位展开的总份数相等，恰在所含大单位数目相等时。

~~~text
∀(U : 𝒰) (u : U) (m, a, b : ℕ) . 0 < m ⟶ (len(List.join(List.replicate(a,List.replicate(m,u)))) = len(List.join(List.replicate(b,List.replicate(m,u)))) ↔ a = b)
~~~

**范围**　大单位含正数份是乘法消去的条件。式中只计有限多份。

## 同一量按不同单位来数

[GW 11，126、180–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-194>)

> der Unterschied der Einheit und der Anzahl

单位与数目本是数自身的两个环节。到直接比，两者可以分别由比的两边承担。这里先把若干个旧单位合成一个新单位，写出相应的数目。

### 1532

推论　[`increasingTheUnitChangesTheCount`](../../PhilosophyLean/HegelLogicSystem.lean#L3448)

以 k 个旧单位作一个新单位，取 n 个新单位同取 k 乘 n 个旧单位所得相等。若 k 大于一且 n 为正，则用旧单位计的份数严格更多。

~~~text
∀(u, k, n : ℕ) . measured(u · k,n) = measured(u,k · n) ∧ (1 < k ⟶ 0 < n ⟶ n < k · n)
~~~

**范围**　合并单位是数例中的做法。两个大小条件只用于严格比较份数。

## 同一单位下分计与合计

[GW 11，126、131–132、180–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> eine Anzahl solcher Einheiten

数目是同一单位有多少。度量时若每一份计同一个值，分开计再相加同合计相符。

### 1533

辅助引理　[`sameUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L304)

同一单位乘两个数目的和，等于分别乘两个数目后相加。

~~~text
∀(u, a, b : ℕ) . measured(u, a + b) = measured(u, a) + measured(u, b)
~~~

**范围**　自然数的分配律。下文换算比中的单位时还要用到。

## 用圆周各点与中心等距来规定圆

[GW 11，127–128 页](<https://hegel.idealismedition.com/text?work=gw-11#page-142>)

> auf der Gleichheit der Entfernung

几何学比较距离、边和角。黑格尔举圆为例，只要各点离中心相等，就已给出这里所需的规定，无须先写一个半径数值。

### 1534

推论　[`theCircleWithoutANumericalRadius`](../../PhilosophyLean/HegelLogicSystem.lean#L3459)

若圆周上有一点，则任取圆周两点都离中心等远，恰在有同一个距离为各点所共有时。

~~~text
∀(P, D : 𝒰) (onCircle : P → Prop) (distanceFromCentre : P → D) . (∃(p : P) . onCircle(p)) ⟶ ((∀(p, q : P) . onCircle(p) ⟶ onCircle(q) ⟶ distanceFromCentre(p) = distanceFromCentre(q)) ↔ (∃(r : D) . (∀(p : P) . onCircle(p) ⟶ distanceFromCentre(p) = r)))
~~~

**范围**　取一点的距离即可给出这个共同量，只用相等关系。式中单取等距这项规定，没有把圆周定义为全部等距点。

## 三角形与四边形的边数

[GW 11，128 页](<https://hegel.idealismedition.com/text?work=gw-11#page-142>)

> Dreyeck, Viereck, ist die Zahl erforderlich

等边、等角、等距都是比较。接着圆的例子，黑格尔又举三角形、四边形，指出规定这些图形还要用到数。

### 1535

例证　[`triangleAndQuadrilateralRequireANumber`](../../PhilosophyLean/HegelLogicSystem.lean#L3473)

若三角形的边数是三，四边形的边数是四，则三角形的边数较少，两种图形可由此区别。

~~~text
∀(S, E : 𝒰) (sides : S → List(E)) (triangle, quadrilateral : S → Prop) . (∀(x : S) . triangle(x) ⟶ len(sides(x)) = 3) ⟶ (∀(x : S) . quadrilateral(x) ⟶ len(sides(x)) = 4) ⟶ (∀(x, y : S) . triangle(x) ⟶ quadrilateral(y) ⟶ len(sides(x)) < len(sides(y)) ∧ x ≠ y)
~~~

**范围**　每边计一次。原文举例是为指出规定图形时用到的数。

**相关校读证明**　[WdL.equidistanceWhenTheUnitChanges](../companion/WdL.md#s6)

## 计算所用的联系从何而来

[GW 11，128–129 页](<https://hegel.idealismedition.com/text?work=gw-11#page-143>)

> durch die Reflexion selbst in ihn hineingelegt

在数的单位看来，和哪些单位联结以及怎样联结都在它以外。黑格尔以此说明算术的分析性质，计算处理的是反思放入数中的规定。

### 1536

概念与条件　[`theRelationsUsedInCalculation`](../../PhilosophyLean/HegelLogicSystem.lean#L3487)

若计算处理的数的联系由反思放入，而作为数的单位对这种联结漠然，则在计算所用的联系中，没有一种由这些单位自身要求这样联结。

~~~text
∀(R, C : 𝒰) (uses : C → R → Prop) (calculation : C → Prop) (numericalRelation, introducedByReflection, requiredByUnits : R → Prop) . (∀(c : C) (r : R) . calculation(c) ⟶ uses(c,r) ⟶ numericalRelation(r)) ⟶ (∀(r : R) . numericalRelation(r) ⟶ introducedByReflection(r)) ⟶ (∀(r : R) . introducedByReflection(r) ⟶ ¬requiredByUnits(r)) ⟶ (∀(c : C) . calculation(c) ⟶ ¬(∃(r : R) . uses(c,r) ∧ requiredByUnits(r)))
~~~

**范围**　这里所论的是联结的选取。第三项取黑格尔对数的一的说明，计算既定后结果如何另当别论。

## 若计算是这样一种思维，读写也是

[GW 11，130 页](<https://hegel.idealismedition.com/text?work=gw-11#page-144>)

> Aber Lesen, Schreiben u.s.f. ist eben so sehr Denken

黑格尔引述把计算说成用同一性规定相对的多数。他承认按这个理由计算可算思维，并指出读与写也符合这条理由。

### 1537

概念与条件　[`calculationReadingAndWriting`](../../PhilosophyLean/HegelLogicSystem.lean#L3499)

若用同一性规定相对的多数就算思维，计算、读和写又都做了这件事，那么三者都算思维。

~~~text
∀(A : 𝒰) (determinesMultiplicityByIdentity, thinking : A → Prop) (calculation, reading, writing : A) . (∀(a : A) . determinesMultiplicityByIdentity(a) ⟶ thinking(a)) ⟶ determinesMultiplicityByIdentity(calculation) ⟶ determinesMultiplicityByIdentity(reading) ⟶ determinesMultiplicityByIdentity(writing) ⟶ thinking(calculation) ∧ thinking(reading) ∧ thinking(writing)
~~~

**范围**　首项取黑格尔在这里暂予承认的理由。读、写两项是他自己接着说的。

## 数的一个一没有显示它向三过渡的根据

[GW 11，129–130 页](<https://hegel.idealismedition.com/text?work=gw-11#page-144>)

> Eins Drey, und Drey Eins ist

一、二、三、四还接近简单概念。到了要把一是三、三是一作为思想的运动来理解时，数的一本身却排斥那种由自身通到对方的联系。

### 1538

概念与条件　[`whyOneAndThreeResistTheTransition`](../../PhilosophyLean/HegelLogicSystem.lean#L3510)

若数的一对于相异者本不含内在的联系，而自行显示向他者的过渡须有这联系，那么用相异的数一和三来说这过渡，一本身就没有显示它何以通向三。

~~~text
∀(N : 𝒰) (numericalOne : N → Prop) (internalRelation, showsTransitionTo : N → N → Prop) (one, three : N) . numericalOne(one) ⟶ one ≠ three ⟶ (∀(x, y : N) . numericalOne(x) ⟶ x ≠ y ⟶ ¬internalRelation(x,y)) ⟶ (∀(x, y : N) . showsTransitionTo(x,y) ⟶ internalRelation(x,y)) ⟶ ¬showsTransitionTo(one,three)
~~~

**范围**　以数的一的无关系性为理由，依第 130 页。本段的困难在于以数表现思想怎样运动。

## 同一单位的逐份累计

[GW 11，126、131–132 页](<https://hegel.idealismedition.com/text?work=gw-11#page-146>)

> als Anzahl einer und derselben Einheit

外延量以同一单位的数目为规定。把每份同值和合并时相加这两个条件写出，可以由逐份累计得到总量。

### 1539

辅助引理　[`repeatedCounting`](../../PhilosophyLean/HegelLogicSystem.lean#L3526)

若前后两段合并时数值相加，每份又都同值，那么任意多份的读数等于逐份累计，也等于一份的值乘份数。

~~~text
∀(X : 𝒰) (u : ℕ) (v : List(X) → ℕ) . (∀(a, b : List(X)) . v(a ++ b) = v(a) + v(b)) ⟶ (∀(x : X) . v(x ∷ []) = u) ⟶ (∀(xs : List(X)) . v(xs) = repeatUnit(u, xs) ∧ repeatUnit(u, xs) = measured(u, len(xs)))
~~~

**范围**　把外延量的一种计量写成有限次相加，可加性也使零份读作零。

## 外延量的界限本身含有多数

[GW 11，131–132 页](<https://hegel.idealismedition.com/text?work=gw-11#page-145>)

> Das Quantum hat seine Bestimmtheit als Grenze in der Anzahl

一个单位和有多少个单位分别承担连续与离散两个环节。作为外延量，数目就在量自身之中。逐份加入同一单位，可以在每一步看见数目的改变。

### 1540

推论　[`theAmountInAnExtensiveQuantum`](../../PhilosophyLean/HegelLogicSystem.lean#L3541)

若每一份同值而且值为正，前后两段合并时数值相加，那么外延量读数相同，恰在所含份数相同时。

~~~text
∀(X : 𝒰) (u : ℕ) (v : List(X) → ℕ) . (∀(a, b : List(X)) . v(a ++ b) = v(a) + v(b)) ⟶ (∀(x : X) . v(x ∷ []) = u) ⟶ 0 < u ⟶ (∀(a, b : List(X)) . v(a) = v(b) ↔ len(a) = len(b))
~~~

**范围**　先以逐份累计化为单位乘数目。用到正值的是由读数相同反推份数相同的一步。

## 从量内的许多一到简单的度

[GW 11，132–133 页](<https://hegel.idealismedition.com/text?work=gw-11#page-146>)

> die Grenze oder Bestimmtheit als solche, die vorher als Anzahl war

原先在量内彼此外在的诸一，现在就数自身的统一来说，合到一个简单规定中。这个规定仍然以数表示。第 133 页以第十、第二十说明。

### 1541

推论　[`gatheringTheManyIntoOneDegree`](../../PhilosophyLean/HegelLogicSystem.lean#L3554)

若把原来在量内的许多一合为一个度，度所表示的数仍是原来的份数，则同一个度必有同一份数，添入一份便改变度。

~~~text
∀(X, D : 𝒰) (asDegree : List(X) → D) (numberOf : D → ℕ) . (∀(a : List(X)) . numberOf(asDegree(a)) = len(a)) ⟶ (∀(a, b : List(X)) . asDegree(a) = asDegree(b) ⟶ len(a) = len(b)) ∧ (∀(x : X) (a : List(X)) . asDegree(x ∷ a) ≠ asDegree(a))
~~~

**范围**　从外延量到度的转移已由函数承担。度中仍有原来那个数的规定，依第 133 页对第十度、第二十度的说明。

## 第十度、第二十度

[GW 11，133–134 页](<https://hegel.idealismedition.com/text?work=gw-11#page-147>)

> nur Einer, der zehente, zwanzigste Grad

第十度是一个度，第二十度也是一个度。被收拢在简单规定中的十和二十仍旧有别。这个数在度的尺度中给出它同别的度的关系。

### 1542

例证　[`theTenthAndTheTwentieth`](../../PhilosophyLean/HegelLogicSystem.lean#L3567)

以数十、二十分别表示第十度和第二十度。两次各只说一个度，所表示的数有大小之别，两个度也就有别。

~~~text
∀(D : 𝒰) (expressedNumber : D → ℕ) (tenth, twentieth : D) . expressedNumber(tenth) = 10 ⟶ expressedNumber(twentieth) = 20 ⟶ (len(tenth ∷ []) = len(twentieth ∷ [])) ∧ expressedNumber(tenth) < expressedNumber(twentieth) ∧ tenth ≠ twentieth
~~~

**范围**　每次只列出一个度。度的数值说出的是它在诸度中的规定。

**相关校读证明**　[WdL.namingADegreeAndCountingItsUnits](../companion/WdL.md#s7)

## 度在同别的强度的连续关系中才有规定

[GW 11，133–135 页](<https://hegel.idealismedition.com/text?work=gw-11#page-148>)

> jede in dieser Continuität mit den andern ihre Bestimmtheit hat

原本在外延量内部的许多一不再列在度内。度既简单又有确定数值，所依的多数便在它以外，以诸度相互的关系出现。

### 1543

推论　[`theDegreeDeterminedAmongOtherDegrees`](../../PhilosophyLean/HegelLogicSystem.lean#L3599)

若数值确定的度有所依的他项，他项或作为部分在内，或在诸度的关系中起作用，而度的简单性排除在内的部分，则必有另一项在同这一度的关系中规定它的数值，并不列作它的部分。

~~~text
∀(D : 𝒰) (determinate, simple : D → Prop) (dependsForNumberOn, insideAsPart, inRelationTo : D → D → Prop) . (∀(d : D) . determinate(d) ⟶ (∃(e : D) . e ≠ d ∧ dependsForNumberOn(d,e))) ⟶ (∀(d, e : D) . dependsForNumberOn(d,e) ⟶ insideAsPart(e,d) ∨ inRelationTo(d,e)) ⟶ (∀(d : D) . simple(d) ⟶ (∀(e : D) . ¬insideAsPart(e,d))) ⟶ (∀(d : D) . simple(d) ⟶ determinate(d) ⟶ (∃(e : D) . e ≠ d ∧ dependsForNumberOn(d,e) ∧ inRelationTo(d,e) ∧ ¬insideAsPart(e,d)))
~~~

**范围**　原文所说的多数在内、在外，是从外延量到度的论述次序。这里把居于关系中的一项单列出来。

## 第二十度自身含有二十

[GW 11，134–135 页](<https://hegel.idealismedition.com/text?work=gw-11#page-149>)

> Der zwanzigste Grad enthält die zwanzig an sich selbst

第二十度通过第十九、第二十一等度来规定，所含的二十又是它自己的数目。因而强度量也有外延量的一面。

### 1544

例证　[`theTwentiethHasTwentyOfItsOwn`](../../PhilosophyLean/HegelLogicSystem.lean#L3612)

若三度各有十九、二十、二十一的数值，而各度作外延量看时所含的份数就是它自己的数，那么第二十度在第十九度和第二十一度之间，作外延量看又恰有二十份。

~~~text
∀(D, U : 𝒰) (number : D → ℕ) (asAmount : D → List(U)) (nineteenth, twentieth, twentyFirst : D) . number(nineteenth) = 19 ⟶ number(twentieth) = 20 ⟶ number(twentyFirst) = 21 ⟶ (∀(d : D) . len(asAmount(d)) = number(d)) ⟶ number(nineteenth) < number(twentieth) ∧ number(twentieth) < number(twentyFirst) ∧ len(asAmount(twentieth)) = 20
~~~

**范围**　同邻度比较只用三个数值。二十是它自己的份数，还用了黑格尔在此承认的外延规定。

## 第十个数就是十

[GW 11，135–136 页](<https://hegel.idealismedition.com/text?work=gw-11#page-150>)

> die zehente Zahl im Zahlensystem ist Zehen

「十」是数目，也能作「一个十」。说「第十」则用它在诸数中的位置来规定。第 136 页把十和第十、百和第一百直接并举。

### 1545

推论　[`theTenthNumberIsTen`](../../PhilosophyLean/HegelLogicSystem.lean#L3580)

从一开始数，每进一位就加一，那么每个正序位上的数值都与序位相符。第十个数是十，第一百个数是一百。

~~~text
∀(valueAt : ℕ → ℕ) . valueAt(1) = 1 ⟶ (∀(n : ℕ) . 0 < n ⟶ valueAt(n+1) = valueAt(n)+1) ⟶ (∀(n : ℕ) . 0 < n ⟶ valueAt(n) = n) ∧ valueAt(10) = 10 ∧ valueAt(100) = 100
~~~

**范围**　始于一、逐一计入是这里依原例所取的数序。物理量的强度尺度另有所据。

## 圆周的一度是计弧的单位

[GW 11，136 页](<https://hegel.idealismedition.com/text?work=gw-11#page-150>)

> Ein Quantum selbst vom Kreise ist ein Bogen

在圆周上，一度本身要从这样的一有多少才得到规定。某一段弧的大小却是这样的度有若干个。黑格尔特意将「度」这个量的单位同前面的强度量分开来讲。

### 1546

例证　[`theDegreeOfACircleAsUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L3623)

以圆周的一度为单位。若弧长相接时所含度数相加，那么再接一度就使原弧的度数增加一，所得弧长与先前有别。

~~~text
∀(A : 𝒰) (numberOfDegrees : A → ℕ) (joinArcs : A → A → A) (oneDegree : A) . numberOfDegrees(oneDegree) = 1 ⟶ (∀(a, b : A) . numberOfDegrees(joinArcs(a,b)) = numberOfDegrees(a)+numberOfDegrees(b)) ⟶ (∀(a : A) . numberOfDegrees(joinArcs(a,oneDegree)) = numberOfDegrees(a)+1 ∧ joinArcs(a,oneDegree) ≠ a)
~~~

**范围**　只计整度的弧长。把弧长连续相加，不按绕回同一点计算。

## 物质的部分与力的表现

[GW 11，135–136 页](<https://hegel.idealismedition.com/text?work=gw-11#page-150>)

> die quantitative Bestimmtheit, die dabey vorkommt

谈密度，有人说一定空间内有多少部分，有人说充满空间的力有何程度。黑格尔把整体和部分、力和表现的关系留到后面。此处先看两种说法中都有的量的规定。

### 1547

概念与条件　[`quantityInAccountsOfTheFillingOfSpace`](../../PhilosophyLean/HegelLogicSystem.lean#L3636)

若以部分的数目说量时先给出外延形式，以充满空间的力的程度说量时先给出强度形式，而同一量的规定可以两种形式出现，那么任一说法中的量都能在两面得到规定。

~~~text
∀(Q : 𝒰) (countOfParts, degreeOfForce, extensive, intensive : Q → Prop) . (∀(q : Q) . countOfParts(q) ⟶ extensive(q)) ⟶ (∀(q : Q) . degreeOfForce(q) ⟶ intensive(q)) ⟶ (∀(q : Q) . extensive(q) ↔ intensive(q)) ⟶ (∀(q : Q) . countOfParts(q) ∨ degreeOfForce(q) ⟶ extensive(q) ∧ intensive(q))
~~~

**范围**　末项承接第 135 页。结论只及所说的量。整体与部分和力与表现各指何种关系，原文另留后论。

## 温度较高，水银柱较长，陶土柱较细

[GW 11，137 页](<https://hegel.idealismedition.com/text?work=gw-11#page-151>)

> als eine längere Quecksilbersäule, oder als ein schmälerer Thoncylinder

热的程度是简单感受，也在水银、空气、陶土等的伸展中呈现。黑格尔并列两件仪器所显示的量，一件须看柱长，一件须看粗细。

### 1548

例证　[`mercuryAndClayAtHigherTemperature`](../../PhilosophyLean/HegelLogicSystem.lean#L3650)

依原例，温度较高时水银柱较长而陶土柱较细。若没有一物比自己更长或更细，那么这两种外延量各自都能把这两次温度区别开。

~~~text
∀(T, L, W : 𝒰) (hotter : T → T → Prop) (longer : L → L → Prop) (narrower : W → W → Prop) (length : T → L) (width : T → W) . (∀(u : L) . ¬longer(u,u)) ⟶ (∀(v : W) . ¬narrower(v,v)) ⟶ (∀(a, b : T) . hotter(a,b) ⟶ longer(length(a),length(b)) ∧ narrower(width(a),width(b))) ⟶ (∀(a, b : T) . hotter(a,b) ⟶ length(a) ≠ length(b) ∧ width(a) ≠ width(b))
~~~

**范围**　柱长和粗细的变化方向取自本页，按历史上的例子读。推论只用严格的长短、粗细比较。

## 磅数、压力的程度与能移动的重量

[GW 11，137 页](<https://hegel.idealismedition.com/text?work=gw-11#page-151>)

> eine gewisse Anzahl von Pfunden

质量作重量看，可用若干磅表示，施加的压力则有一定的度。反过来，施加这一压力者能移动若干磅，因而也可据此度量。

### 1549

例证　[`weightPressureAndDisplacement`](../../PhilosophyLean/HegelLogicSystem.lean#L3667)

按给定的非负整数磅数计一物的重量。若它施加一定程度的压力，施加这一压力者又能移动某一重量，则对这同一物可指明压力的度和所能移动的磅数。

~~~text
∀(M, D : 𝒰) (weighs, canMove : M → ℕ → Prop) (exerts : M → D → Prop) . (∀(m : M) . (∃(p : ℕ) . weighs(m,p)) ⟶ (∃(d : D) . exerts(m,d))) ⟶ (∀(m : M) (d : D) . exerts(m,d) ⟶ (∃(q : ℕ) . canMove(m,q))) ⟶ (∀(m : M) (p : ℕ) . weighs(m,p) ⟶ (∃(d : D) (q : ℕ) . exerts(m,d) ∧ canMove(m,q)))
~~~

**范围**　原重量同所能移动的重量分列。原文说后者可作度量，没有给出两数间的换算律。

**相关校读证明**　[WdL.pitchAndLoudness](../companion/WdL.md#s8)

## 度从自己这一规定过渡到别的量

[GW 11，137–138 页](<https://hegel.idealismedition.com/text?work=gw-11#page-152>)

> sie muß sich verändern

度自身是简单规定，却须在别的量中有它的规定。黑格尔从这里说到规定本身外在于自身，因而必须改变，称量为正在成为的界限。

### 1550

推论　[`theDegreeAsABecomingLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L3680)

若度在别的量中才有它的规定，这使规定外在于自身，且这种自身外在性使它过渡到另一量，那么度外在于自身，并有它所过渡到的别的量。

~~~text
∀(Q : 𝒰) (degree, externalToItself : Q → Prop) (isDeterminedIn, passesInto : Q → Q → Prop) . (∀(q : Q) . degree(q) ⟶ (∃(r : Q) . q ≠ r ∧ isDeterminedIn(q,r))) ⟶ (∀(q, r : Q) . q ≠ r ⟶ isDeterminedIn(q,r) ⟶ externalToItself(q)) ⟶ (∀(q : Q) . externalToItself(q) ⟶ (∃(r : Q) . q ≠ r ∧ passesInto(q,r))) ⟶ (∀(q : Q) . degree(q) ⟶ externalToItself(q) ∧ (∃(r : Q) . q ≠ r ∧ passesInto(q,r)))
~~~

**范围**　原文的「必须改变」在此只取每一这样的规定都有过渡这一层，式中未引入模态。从在他项中才有规定到自身过渡，还用到黑格尔对这种外在性的理解。

## 越出的结果仍是定量

[GW 11，138–139 页](<https://hegel.idealismedition.com/text?work=gw-11#page-153>)

> diß Andre, zu dem es wird, ist zunächst selbst ein Quantum

一个定量增大或减小，所得的量起初又是定量。它既有界限，本身就仍是会越出自身的界限。这里从一个定量的变化说到了定量本身。

### 1551

推论　[`theChangedLimitIsAQuantumAgain`](../../PhilosophyLean/HegelLogicSystem.lean#L3694)

若定量会过渡到与自己相异的量，过渡所得又仍是定量，那么无论从哪次这样的改变看，所到的都是定量，并还有它自己将过渡到的另一不同定量。

~~~text
∀(Q : 𝒰) (quantum : Q → Prop) (becomes : Q → Q → Prop) . (∀(q : Q) . quantum(q) ⟶ (∃(r : Q) . becomes(q,r) ∧ q ≠ r)) ⟶ (∀(q, r : Q) . quantum(q) ⟶ becomes(q,r) ⟶ quantum(r)) ⟶ (∀(q, r : Q) . quantum(q) ⟶ becomes(q,r) ⟶ quantum(r) ∧ (∃(s : Q) . becomes(r,s) ∧ r ≠ s ∧ quantum(s)))
~~~

**范围**　变化包含增大和减小。第二次只说不同于刚刚所到的量。

## 量的界限接续到它的彼岸

[GW 11，139–141 页](<https://hegel.idealismedition.com/text?work=gw-11#page-154>)

> im Quantitativen sich die Grenze an ihr selbst in ihr Jenseits fortsetzt

质的有限和无限起先相对，二者的统一内在地构成根据。到量，越出一个界限已经又有定量。第 140 页说，无穷进展表达了这一矛盾。

### 1552

推论　[`theQuantitativeBeyondContinuesTheLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L3706)

若每个定量都有界限并有彼岸，而定量的彼岸仍是定量，那么每个定量都有这样一个彼岸，它仍有界限，也仍有自己的彼岸。

~~~text
∀(Q : 𝒰) (quantum, limited : Q → Prop) (beyond : Q → Q → Prop) . (∀(q : Q) . quantum(q) ⟶ limited(q) ∧ (∃(r : Q) . beyond(r,q))) ⟶ (∀(q, r : Q) . quantum(q) ⟶ beyond(r,q) ⟶ quantum(r)) ⟶ (∀(q : Q) . quantum(q) ⟶ (∃(r : Q) . beyond(r,q) ∧ limited(r) ∧ (∃(s : Q) . beyond(s,r))))
~~~

**范围**　由彼岸再得到定量，用的是界限延续到所越出者这一规定。

## 重设的仍是定量的界限

[GW 11，140–142 页](<https://hegel.idealismedition.com/text?work=gw-11#page-156>)

> Setzen, Aufheben, und Wiedersetzen und Wiederaufheben

第 141 页把越出后的彼岸称作已经成了此岸的东西。增大一个量尚未减小它同无限之间那个质的差别。每次重新立下的界限都重有一个彼岸。

### 1553

推论　[`whyProgressRepeatsTheDetermination`](../../PhilosophyLean/HegelLogicSystem.lean#L3718)

从定量开始，若每一步都越往前一步的彼岸，所到的又仍是定量，那么任取有限步，所得仍是定量，且还能指出在它以外的定量。

~~~text
∀(Q : 𝒰) (quantum : Q → Prop) (beyond : Q → Q → Prop) (stage : ℕ → Q) . quantum(stage(0)) ⟶ (∀(n : ℕ) . beyond(stage(n+1),stage(n))) ⟶ (∀(q, r : Q) . quantum(q) ⟶ beyond(r,q) ⟶ quantum(r)) ⟶ (∀(n : ℕ) . quantum(stage(n)) ∧ (∃(r : Q) . quantum(r) ∧ beyond(r,stage(n))))
~~~

**范围**　步数只计越出的次数。反复出现的是「仍为定量」这个规定。

## 把无限大或无限小当作一个量

[GW 11，141–142 页](<https://hegel.idealismedition.com/text?work=gw-11#page-155>)

> ein Unendlichgroßes oder Unendlichkleines

只要还是定量，所谓无限大、无限小就仍有越出它的量。取正整数之比作算例。把分子添一，或把分母添一，就分别得到更大和更小的正量。

### 1554

例证　[`neitherExtreme`](../../PhilosophyLean/HegelLogicSystem.lean#L3742)

每个正整数之比都有严格更小和严格更大的正整数之比。

~~~text
∀(x : ℕ × ℕ) . proper(x) ⟶ (∃(a, b : ℕ × ℕ) . proper(a) ∧ proper(b) ∧ below(a, x) ∧ below(x, b))
~~~

**范围**　用交叉乘积比较，只及正的分数。取更小者时增大分母，取更大者时增大分子。

## 每一个小量仍可越过

[GW 11，141–142 页](<https://hegel.idealismedition.com/text?work=gw-11#page-155>)

> als Kleines ein Quantum

把分子固定为一、逐次增大分母，可以把「有更小者」与「对任一给定的量终将更小」分别写出。黑格尔在这里强调，增减定量并未改变它作为定量的规定。

### 1555

例证　[`everSmaller`](../../PhilosophyLean/HegelLogicSystem.lean#L3750)

以一、二、三等依次作分母的单位分数，每一项都有更小的正比。任给一个正比，从某项起这列分数始终小于它。

~~~text
(∀(n : ℕ) . ∃(a : ℕ × ℕ) . proper(a) ∧ below(a, ⟨1, n + 1⟩)) ∧ (∀(b : ℕ × ℕ) . proper(b) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨1, n + 1⟩, b)))
~~~

**范围**　可从给定比的分母取起算位置，所取位置随给定的比而定。

## 天文学所认识的度量关系与规律

[GW 11，143–144 页](<https://hegel.idealismedition.com/text?work=gw-11#page-158>)

> um der Maaßverhältnisse und der Gesetze willen

从一个星球到另一个星球，无止境地增加知识，给人崇高感。黑格尔把天文学值得赞美之处落在理性已经认识的度量关系和规律上。

### 1556

概念与条件　[`lawsAndMeasuresInAstronomy`](../../PhilosophyLean/HegelLogicSystem.lean#L3764)

若度量关系和规律属于理性关系，而认识到对象中的理性关系便使这门科学显出理性的无限，那么天文学只要已有这样的发现，就有了黑格尔所举的理由。

~~~text
∀(S, L : 𝒰) (discovers : S → L → Prop) (measureOrLaw, rationalRelation : L → Prop) (exhibitsRationalInfinite : S → Prop) . (∀(l : L) . measureOrLaw(l) ⟶ rationalRelation(l)) ⟶ (∀(s : S) . (∃(l : L) . discovers(s,l) ∧ rationalRelation(l)) ⟶ exhibitsRationalInfinite(s)) ⟶ (∀(s : S) . (∃(l : L) . discovers(s,l) ∧ measureOrLaw(l)) ⟶ exhibitsRationalInfinite(s))
~~~

**范围**　这是对第 144 页评价所举理由的展开，所据的是在对象上发现的关系。

## 规定感性的意志自身也受感性所限

[GW 11，144–146 页](<https://hegel.idealismedition.com/text?work=gw-11#page-159>)

> begrenzt den Willen eben so sehr, als er sie begrenzt

意志同道德法则的完全相合被移往无穷进展。黑格尔回到意志规定感性的动作本身。感性作为自立的规律系统，在受限制中还保持自己，反过来又限制意志。

### 1557

推论　[`willingAgainstSensibility`](../../PhilosophyLean/HegelLogicSystem.lean#L3776)

若意志规定感性就是对感性加以限制，感性作为自立的规律系统在受限中仍保持自己，且正因此反过来限制意志，那么在这同一规定活动中，意志既限感性，又受仍旧自立的感性所限。

~~~text
∀(W, N : 𝒰) (determines, limitsNature : W → N → Prop) (independent, persists : N → Prop) (limitsWill : N → W → Prop) . (∀(w : W) (n : N) . determines(w,n) ⟶ limitsNature(w,n)) ⟶ (∀(w : W) (n : N) . limitsNature(w,n) ⟶ independent(n) ⟶ persists(n)) ⟶ (∀(w : W) (n : N) . determines(w,n) ⟶ persists(n) ⟶ limitsWill(n,w)) ⟶ (∀(w : W) (n : N) . determines(w,n) ⟶ independent(n) ⟶ limitsNature(w,n) ∧ persists(n) ∧ limitsWill(n,w))
~~~

**范围**　前提取自黑格尔对这一道德进展说的分析。把两次限制系于同一活动是一项解释约定。

## 两个因素各占优势时所预设的区别

[GW 11，146 页](<https://hegel.idealismedition.com/text?work=gw-11#page-160>)

> nur daß auf der einen Seite der eine Factor, auf der andern der andre überwiegend ist

把对立降作量的差别时，两面都含两个因素，各有一项占优。黑格尔说，若先给不同的材料或活动，再比较孰多孰少，这些因素的区别已经被预设了。

### 1558

概念与条件　[`predominancePresupposesTheTwoFactors`](../../PhilosophyLean/HegelLogicSystem.lean#L3790)

若在一面甲的数量大于乙，在另一面乙的数量大于甲，那么甲乙有别，两面也有别。

~~~text
∀(S, F : 𝒰) (amount : S → F → ℕ) (left, right : S) (a, b : F) . amount(left,b) < amount(left,a) ⟶ amount(right,a) < amount(right,b) ⟶ a ≠ b ∧ left ≠ right
~~~

**范围**　用数量大小解释占优，依原文所说的一种用法。这里给出数量叙述所预设的分别，黑格尔接着还论两因素的统一本身。

## 第一二律背反的正题怎样从已经流逝推到开端

[GW 11，147 页](<https://hegel.idealismedition.com/text?work=gw-11#page-161>)

> durch successive Synthesis niemals vollendet seyn kann

按黑格尔所引正题，若世界没有开端，到给定时点就已有无穷系列流逝。随后的反证把业已流逝的系列看作已经完成，无穷系列却不能靠相继综合而完成。

### 1559

推论　[`aBeginningAndAnElapsedWorldSeries`](../../PhilosophyLean/HegelLogicSystem.lean#L3804)

若到给定时点已有一段过去流逝，流逝完毕就算相继综合已经完成，而无穷系列不能这样完成，则假定世界没有开端会在同一时点得出无穷系列已经完成的矛盾。由此推出有开端。

~~~text
∀(T : 𝒰) (given, pastElapsed, infinitePast, synthesisCompleted : T → Prop) (hasBeginning : Prop) . (∃(t : T) . given(t)) ⟶ (∀(t : T) . given(t) ⟶ pastElapsed(t)) ⟶ (∀(t : T) . ¬hasBeginning ⟶ given(t) ⟶ infinitePast(t)) ⟶ (∀(t : T) . pastElapsed(t) ⟶ synthesisCompleted(t)) ⟶ (∀(t : T) . infinitePast(t) ⟶ ¬synthesisCompleted(t)) ⟶ hasBeginning
~~~

**范围**　把「已经流逝」用于「综合已经完成」是写明的前提。肯定有开端用了经典反证。

## 现在联结过去和未来时，系列仍在继续

[GW 11，148–149 页](<https://hegel.idealismedition.com/text?work=gw-11#page-162>)

> an sich ist jeder Zeitpunkt die Beziehung der Vergangenheit und der Zukunft

黑格尔把证明中所取的时点再看作未来的开头。若它真是某一过去的未来，两段时间即通过此刻相联，时间仍在流逝。正题所取的「完成」却要求在这里截断时间。

### 1560

推论　[`aNowThatRelatesPastAndFuture`](../../PhilosophyLean/HegelLogicSystem.lean#L3816)

若现在把未来同过去相联，时间系列便继续流逝。依黑格尔的解释，原证明所谓完成却须有一个使时间不再延续的质的终点。那么这个现在既非这样的终点，系列也没有在此意义上完成。

~~~text
∀(T : 𝒰) (relatesPastToFuture, continues, completedAt, qualitativeEnd : T → Prop) . (∀(t : T) . relatesPastToFuture(t) ⟶ continues(t)) ⟶ (∀(t : T) . completedAt(t) ⟶ qualitativeEnd(t)) ⟶ (∀(t : T) . qualitativeEnd(t) ⟶ ¬continues(t)) ⟶ (∀(t : T) . relatesPastToFuture(t) ⟶ ¬qualitativeEnd(t) ∧ ¬completedAt(t))
~~~

**范围**　把完成读作时间在此截断是黑格尔批评康德时的解释。

## 反过来，截断过去也就给出一个绝对开头

[GW 11，148 页](<https://hegel.idealismedition.com/text?work=gw-11#page-162>)

> und zwar ist er absoluter Anfang für dieselbe

若把现在取作过去完全截止的地方，就撤去了此刻以后那段时间同过去的联系。黑格尔说，这样它也不再只是相对于过去而言的未来，开头便是绝对的。

### 1561

推论　[`aQualitativeEndAlreadyPositsABeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L3827)

若完成过去意味着截断连续性，截断又使以后的时间同过去不再相联，且这样无所承接的时间有绝对开头，那么所取的同一时点既被当作过去的终点，也已是以后这段时间的绝对开头。

~~~text
∀(T : 𝒰) (given, completesPast, breaksContinuity, futureIndependentOfPast, absoluteBeginning : T → Prop) . (∃(t : T) . given(t) ∧ completesPast(t)) ⟶ (∀(t : T) . completesPast(t) ⟶ breaksContinuity(t)) ⟶ (∀(t : T) . breaksContinuity(t) ⟶ futureIndependentOfPast(t)) ⟶ (∀(t : T) . futureIndependentOfPast(t) ⟶ absoluteBeginning(t)) ⟶ (∃(t : T) . given(t) ∧ completesPast(t) ∧ absoluteBeginning(t))
~~~

**范围**　最后一步依黑格尔对「未来」失去同过去的关系后只剩时间本身的说明。

## 空间的正题借用了时间的证明

[GW 11，147–148 页](<https://hegel.idealismedition.com/text?work=gw-11#page-162>)

> Das Zusammenfassen der Theile einer im Raume unendlichen Welt

要把空间中无穷世界的部分合到一起，需要无穷时间。若这个世界被当作已完成的整体而给出，这段时间也须算作已经过去，于是又用到时间论证。

### 1562

推论　[`howTheSpatialThesisUsesTime`](../../PhilosophyLean/HegelLogicSystem.lean#L3839)

若合拢空间上无限的世界要无穷综合，又把作为完成整体而给出的世界所需的综合当作已经历过的时间，那么沿用无穷时间不能已经流逝完毕的前提，这样给出的世界就不能在空间上无限。

~~~text
∀(W : 𝒰) (spatiallyInfinite, givenAsComplete, requiresInfiniteSynthesis, infiniteTimeElapsed : W → Prop) . (∀(w : W) . spatiallyInfinite(w) ⟶ requiresInfiniteSynthesis(w)) ⟶ (∀(w : W) . givenAsComplete(w) ⟶ requiresInfiniteSynthesis(w) ⟶ infiniteTimeElapsed(w)) ⟶ (∀(w : W) . ¬infiniteTimeElapsed(w)) ⟶ (∀(w : W) . givenAsComplete(w) ⟶ ¬spatiallyInfinite(w))
~~~

**范围**　从整体的给出推到相继综合所需的时间已经过去，正是此处借用时间论证的一步。

## 空时间中没有使这一部分先于别处发生的条件

[GW 11，149 页](<https://hegel.idealismedition.com/text?work=gw-11#page-163>)

> kein Theil einer solchen Zeit vor einem andern

反题先把开端解释成在它之前有一段此物还不存在的时间。说世界有开端，就须取一段空时间。任何一部分都没有比其余部分更能说明存在的条件。

### 1563

推论　[`aBeginningInEmptyTime`](../../PhilosophyLean/HegelLogicSystem.lean#L3850)

若世界开始须先有一段空时间，开始又须在先前时间中有使存在有别于不存在的条件，而空时间中没有这样的条件，那么世界就不能这样开始。

~~~text
∀(T : 𝒰) (emptyTime, distinguishesExistence, beginningThere : T → Prop) (worldBegins : Prop) . (worldBegins ⟶ (∃(t : T) . emptyTime(t) ∧ beginningThere(t))) ⟶ (∀(t : T) . beginningThere(t) ⟶ distinguishesExistence(t)) ⟶ (∀(t : T) . emptyTime(t) ⟶ ¬distinguishesExistence(t)) ⟶ ¬worldBegins
~~~

**范围**　「先有条件」是黑格尔在所引反题后特别提出的前提。时间变量指假定开端之前的时间。

## 同世界相联系的空空间

[GW 11，149–150 页](<https://hegel.idealismedition.com/text?work=gw-11#page-164>)

> der Raum zugleich als leer und zugleich als erfüllt

反题在有限世界以外设无界的空空间，又说世界同它发生关系。黑格尔把这关系读作世界接续到彼处，在彼处有世界的定有。这样先说是空的地方又须说是充实的。

### 1564

推论　[`theWorldInRelationToEmptySpace`](../../PhilosophyLean/HegelLogicSystem.lean#L3861)

若世界彼岸的空间既空又同世界相关，同世界相关又依黑格尔的读法使这空间为世界的定有所充实，而空排除充实，那么就没有同时合乎这些规定的彼岸空间。

~~~text
∀(S : 𝒰) (beyondWorld, empty, relatedToWorld, occupied : S → Prop) . (∀(s : S) . beyondWorld(s) ⟶ empty(s) ∧ relatedToWorld(s)) ⟶ (∀(s : S) . relatedToWorld(s) ⟶ occupied(s)) ⟶ (∀(s : S) . empty(s) ⟶ ¬occupied(s)) ⟶ ¬(∃(s : S) . beyondWorld(s))
~~~

**范围**　由相关推到世界在其中延续，特取黑格尔第 150 页的解释。所排除的是兼有这些规定的空间。

## 知觉与经验回溯的界限

[康德 AA III 352，第 22 至 30 行。对读 GW 11，150 页](<https://www.korpora.org/Kant/aa03/352.html>)

> zu dieser Bedingung weiter fortsetzen und so fortan

第 150 页概括先验的解决，把矛盾归到进行直观的意识。康德论经验回溯时则分别考虑两种情形。若没有一项知觉能限定整个回溯，尚无从认定完成。若有，它又处在已回溯的系列之外，还得回溯到它。

### 1565

推论　[`aPerceptionThatWouldBoundTheRegress`](../../PhilosophyLean/HegelLogicSystem.lean#L3872)

若可把一段回溯算作完成，就须有能限定它的知觉。若这项知觉尚在已回溯者之外，又是回溯所须达到的条件，而完成要求一切这样的条件都已达到，便不能把这段回溯算作完成。

~~~text
∀(S, P : 𝒰) (bounds, covered, mustReach : P → S → Prop) (mayCountComplete : S → Prop) . (∀(s : S) . mayCountComplete(s) ⟶ (∃(p : P) . bounds(p,s))) ⟶ (∀(p : P) (s : S) . bounds(p,s) ⟶ ¬covered(p,s) ∧ mustReach(p,s)) ⟶ (∀(s : S) . mayCountComplete(s) ⟶ (∀(p : P) . mustReach(p,s) ⟶ covered(p,s))) ⟶ (∀(s : S) . ¬mayCountComplete(s))
~~~

**范围**　康德 AA III 352 第 22 至 30 行讨论应否把回溯看作完成。这里说的是继续回溯的要求。

## 直接比中变的是两个量，保持的是比

[GW 11，153、179–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-167>)

> die Beziehung auf das andere Quantum

第 153 页把同另一量的关系说成定量自己的规定。到直接比章，比的指数保持时两边都能变。先按正整数之比给出同比扩大的例子。

### 1566

例证　[`proportionalReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L3886)

任取两个正整数，同乘大于一的整数，两项都变大，所得两项仍为正，原比保持。

~~~text
∀(x : ℕ × ℕ) . proper(x) ⟶ (∀(k : ℕ) . 1 < k ⟶ proper(enlarge(k, x)) ∧ π₁(x) < π₁(enlarge(k, x)) ∧ π₂(x) < π₂(enlarge(k, x)) ∧ sameRatio(x, enlarge(k, x)))
~~~

**范围**　用交叉乘积比较比值。同比扩大取自直接比的算例，变化方式在这里已经给定。

## 两比相等时可以同到一对数

[GW 11，153、179–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-195>)

> ohne die Bestimmtheit des Verhältnisses zu ändern

固定比的规定，两边具体取什么数仍有余地。两个正整数对若表示同一比，分别取适当倍数，可以使两项一起相合。

### 1567

辅助引理　[`commonExpansion`](../../PhilosophyLean/HegelLogicSystem.lean#L3900)

两对正整数比值相同，当且仅当各取某个正整数倍后两对逐项相等。

~~~text
∀(a, b : ℕ × ℕ) . proper(a) ⟶ proper(b) ⟶ (sameRatio(a, b) ↔ (∃(k, l : ℕ) . 0 < k ∧ 0 < l ∧ enlarge(k, a) = enlarge(l, b)))
~~~

**范围**　倍数可以不同，可以为一。正向取对方的分母作倍数。

## 重新立下的界限扬弃了彼岸

[GW 11，150–152 页](<https://hegel.idealismedition.com/text?work=gw-11#page-165>)

> die Negation dieser Negation

越出一个定量，是这个量的否定。所到的彼岸本身成了定量就又有界限，因而也被否定。这次重复在第 151 页有了新的意思，连彼岸也被扬弃。

### 1568

推论　[`howTheBeyondItselfIsNegated`](../../PhilosophyLean/HegelLogicSystem.lean#L3919)

若定量有一个彼岸，彼岸否定原定量又受到新的限定，而新立的界限否定这个彼岸并给出定量，那么从定量出发可见到对它的否定和对这否定的再否定，所得又是定量。

~~~text
∀(X : 𝒰) (quantum : X → Prop) (beyond, negates, newLimitOf : X → X → Prop) . (∀(x : X) . quantum(x) ⟶ (∃(y : X) . beyond(y,x))) ⟶ (∀(x, y : X) . beyond(y,x) ⟶ negates(y,x) ∧ (∃(z : X) . newLimitOf(z,y) ∧ quantum(z))) ⟶ (∀(y, z : X) . newLimitOf(z,y) ⟶ negates(z,y)) ⟶ (∀(x : X) . quantum(x) ⟶ (∃(y, z : X) . negates(y,x) ∧ negates(z,y) ∧ quantum(z)))
~~~

**范围**　用同一个彼岸接起两次否定。恢复的是定量的规定。

## 量同另一量的关系成为它自己的质的规定

[GW 11，152–153 页](<https://hegel.idealismedition.com/text?work=gw-11#page-167>)

> Das Quantum aber, das als gleichgültige Grenze aufgehoben und qualitativ bestimmt ist, ist das quantitative Verhältniß

越出自身原来像是定量的外在性。现在表明这个越出本身就属于定量，定量不再漠然于其外在关系。黑格尔由此说到质的恢复，把有这种规定的量叫作量比。

### 1569

推论　[`theQualitativeDeterminationOfRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L3932)

若同另一量的关系已构成此量本身的规定，它便不再漠然于这关系。若在这一点上恢复质的规定，依本节对量比的说明，这样的量就既有质的规定又处在量比中。

~~~text
∀(X : 𝒰) (determinateThroughOther, indifferentToOther : X → X → Prop) (qualitativelyDetermined, inRatio : X → Prop) . (∀(x, y : X) . determinateThroughOther(x,y) ⟶ ¬indifferentToOther(x,y)) ⟶ (∀(x, y : X) . determinateThroughOther(x,y) ⟶ ¬indifferentToOther(x,y) ⟶ qualitativelyDetermined(x)) ⟶ (∀(x : X) . qualitativelyDetermined(x) ⟶ inRatio(x)) ⟶ (∀(x : X) . (∃(y : X) . determinateThroughOther(x,y)) ⟶ qualitativelyDetermined(x) ∧ inRatio(x))
~~~

**范围**　论域取量的无限性一节末尾说的定量。这里初得比的一般规定，具体的比各有下文。

## 固定比和一项，另一项随之规定

[GW 11，153、179–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-195>)

> Wenn das eine bestimmt ist, ist auch das andere durch den Exponenten bestimmt

对直接比而言，已给比的指数和一项，另一项就不能任意改变。把前项固定或把后项固定，可以分别作一次消去。

### 1570

推论　[`otherTermMatters`](../../PhilosophyLean/HegelLogicSystem.lean#L3946)

原来两项都正。固定前项而换后项，比不变当且仅当后项未变。固定后项换前项也如此。

~~~text
∀(a, b, c : ℕ) . 0 < a ⟶ 0 < b ⟶ (sameRatio(⟨a, b⟩, ⟨a, c⟩) ↔ b = c) ∧ (sameRatio(⟨a, b⟩, ⟨c, b⟩) ↔ a = c)
~~~

**范围**　新换入的后项为零时，sameRatio 只表示交叉乘积相等。分母为正时，比相等以交叉乘积相等来写，作消去时用到固定项为正。

## 比的一项取作数的一

[GW 11，180–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-195>)

> als numerisches Eins ausgedrückt ist

在直接比中，一项作单位，另一项作数目。若把作单位者写成数的一，另一项就是指数自身。以任意正整数作单位可据此恢复相应的数目一侧。

### 1571

推论　[`theExponentWhenTheUnitIsOne`](../../PhilosophyLean/HegelLogicSystem.lean#L3958)

若一边为正，且比可写成一个整数对一的比，那么原来另一边等于这个指数乘所取的单位，反过来也成立。对同一原比写出的两个这样的指数相同。

~~~text
∀(unit, amount, exponent : ℕ) . 0 < unit ⟶ (sameRatio(⟨amount,unit⟩,⟨exponent,1⟩) ↔ amount = measured(exponent,unit)) ∧ (sameRatio(⟨amount,unit⟩,⟨exponent,1⟩) ⟶ (∀(b : ℕ) . sameRatio(⟨amount,unit⟩,⟨b,1⟩) ⟶ exponent = b))
~~~

**范围**　此处限于指数可用自然数表示的直接比。单位为正用于确定指数的唯一性。

## 数的一与直接比的乘法规则

[GW 11，180–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-194>)

> der Unterschied der Einheit und der Anzahl

用自然数说明一边为单位、另一边为数目的关系时，可以把按同一倍数变换同计数时的可加性联系起来。

### 1572

辅助引理　[`additiveRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L3970)

自然数函数保持加法，当且仅当它在每个输入的值都等于它在一的值乘这一输入。

~~~text
∀(f : ℕ → ℕ) . (∀(a, b : ℕ) . f(a + b) = f(a) + f(b)) ↔ (∀(n : ℕ) . f(n) = measured(f(1), n))
~~~

**范围**　可加性是算术条件。函数在一的值可为零，若要用作正的比值还要另给正值。

## 新方法要得到通常方法还不能给出的结果

[GW 11，153–155 页](<https://hegel.idealismedition.com/text?work=gw-11#page-169>)

> zu Resultaten zu gelangen, die durch diesen nicht geleistet werden können

从另外的途径证实无穷计算所得的结果，是对结果的外部佐证。黑格尔指出，使用新方法的目的还包括通常途径不能达到的结果。对这一部分，这种佐证就没有着落。

### 1573

推论　[`resultsThatTheOrdinaryMethodCannotSupply`](../../PhilosophyLean/HegelLogicSystem.lean#L4135)

若引入无穷计算还要取得至少一项通常方法不能给出的结果，而按两种答案相符来佐证需要通常方法也能给出该结果，则有一项所求结果无此佐证，因而这办法不能遍及所求的结果。

~~~text
∀(R : 𝒰) (sought, obtainableByOrdinaryMethod, checkedByAgreement : R → Prop) . (∃(r : R) . sought(r) ∧ ¬obtainableByOrdinaryMethod(r)) ⟶ (∀(r : R) . checkedByAgreement(r) ⟶ obtainableByOrdinaryMethod(r)) ⟶ (∃(r : R) . sought(r) ∧ ¬checkedByAgreement(r)) ∧ ¬(∀(r : R) . sought(r) ⟶ checkedByAgreement(r))
~~~

**范围**　存在前提依第 155 页所说的目的。已经有两种算法相符时，能否说明算法本身的根据还在下文。

## 在一次运算中保留增量，又在另一步略去它

[GW 11，154–155 页](<https://hegel.idealismedition.com/text?work=gw-11#page-169>)

> nicht gleich Null, aber so unbeträchtlich

原文指出，运算中有时添上无穷小量，有时又把其中一部分略去，所得答案却要求完全精确。只要仍把略去的看作非零的加项，就须另外说明如何得到这项精确性。

### 1574

推论　[`theApparentInexactnessOfDroppingATerm`](../../PhilosophyLean/HegelLogicSystem.lean#L4147)

若所添的仍是通常的加项，添零不变，同一首项又可消去，那么略去所添的一项而在这一步仍严格相等，当且仅当该项是零。

~~~text
∀(Q : 𝒰) (add : Q → Q → Q) (zero : Q) . (∀(x : Q) . add(x,zero) = x) ⟶ (∀(x, y, z : Q) . add(x,y) = add(x,z) ⟶ y = z) ⟶ (∀(x, h : Q) . add(x,h) = x ↔ h = zero)
~~~

**范围**　把增量当作通常的量来加，是这一推论的条件。后文还要转看在消逝中起作用的比。

## 改变计量单位，仍无最大的整数倍

[GW 11，155–157 页](<https://hegel.idealismedition.com/text?work=gw-11#page-170>)

> sein Verhältniß zu einer beliebig anzunehmenden Einheit

黑格尔引康德把无穷整体同可任选的单位联系起来。先限于正整数单位，比较两种单位所能量出的有限总值。

### 1575

例证　[`exchangeUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L4160)

正比值没有最大或最小。任给两种正整数单位，一方任一有限总值都能被另一方的某个总值超过，反向亦然。第一方的全体总值没有统一上界。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ 0 < v ⟶ (∀(x : ℕ × ℕ) . proper(x) ⟶ ¬((∀(y : ℕ × ℕ) . proper(y) ⟶ ¬below(x, y)) ∨ (∀(y : ℕ × ℕ) . proper(y) ⟶ ¬below(y, x)))) ∧ (∀(n : ℕ) . ∃(m : ℕ) . measured(u, n) < measured(v, m)) ∧ (∀(m : ℕ) . ∃(n : ℕ) . measured(v, m) < measured(u, n)) ∧ ¬(∃(k : ℕ) . ∀(n : ℕ) . measured(u, n) ≤ k)
~~~

**范围**　只算正整数单位的有限倍和正的整数比。康德所说的无穷整体没有作为其中一项放进来。

## 计数中每次给出的量都还能被超过

[GW 11，156–157 页](<https://hegel.idealismedition.com/text?work=gw-11#page-170>)

> größer ist, als alle Zahl

第 156 页引文用「大于一切数」说明相对于单位的关系。在通常计数范围内，随给定的项找到更大数，同有一个数超过所有项，量词的位置有别。

### 1576

概念与条件　[`scopeOfCounting`](../../PhilosophyLean/HegelLogicSystem.lean#L4178)

以正整数为单位，每一个给定份数的总值都还有更大的数，却没有一个数大于所有份数的总值。

~~~text
∀(u : ℕ) . 0 < u ⟶ (∀(n : ℕ) . ∃(i : ℕ) . measured(u, n) < i) ∧ ¬(∃(i : ℕ) . ∀(n : ℕ) . measured(u, n) < i)
~~~

**范围**　量词都在自然数上。「再大一些」各随给定的数而取。

## 二和七在分数中作为互相规定的两项

[GW 11，158、163 页](<https://hegel.idealismedition.com/text?work=gw-11#page-172>)

> 4 und 14, oder 6 und 21

写成七分之二、十四分之四、二十一分之六，单看每一个数已经不同。作为分数的两项，它们的相互规定仍是原来那一个。原文还指出，离开这个比，二和七各自仍有通常的数值。

### 1577

推论　[`seventhRepresentatives`](../../PhilosophyLean/HegelLogicSystem.lean#L4187)

分母为正的自然数之比与七分之二相等，当且仅当分子分母分别为二和七的同一个正整数倍。

~~~text
∀(a, b : ℕ) . 0 < b ⟶ (sameRatio(⟨a, b⟩, ⟨2, 7⟩) ↔ (∃(k : ℕ) . 0 < k ∧ a = 2 · k ∧ b = 7 · k))
~~~

**范围**　由七倍分子等于二倍分母，先得分子必是偶数，再定出相应分母。

## 随时可以换入更大的两项

[GW 11，158、163 页](<https://hegel.idealismedition.com/text?work=gw-11#page-172>)

> Es können unendlich viele andere an ihre Stelle gesetzt werden

固定七分之二这个分数，可作替换的整数对没有末项。写作字母 a、b 时即便不指定数值，两项仍各可表示一个有限的量。

### 1578

例证　[`theExamplesFourFourteenthsAndSixTwentyFirsts`](../../PhilosophyLean/HegelLogicSystem.lean#L4198)

十四分之四、二十一分之六都同七分之二相等。任给一个数，还可取分子分母都大于它的另一个分数表示同一值。

~~~text
∀(n : ℕ) . sameRatio(⟨4,14⟩,⟨2,7⟩) ∧ sameRatio(⟨6,21⟩,⟨2,7⟩) ∧ (∃(a, b : ℕ) . n < a ∧ n < b ∧ sameRatio(⟨a,b⟩,⟨2,7⟩))
~~~

**范围**　分别取给定数加一之后的二倍、七倍。离开比来看，所取两数各有自己的量值。

## 七分之二的小数写到第六位

[1812 年初印本 215 页，GW 11，159–160 页](<https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=255>)

> 0,285714

黑格尔先写出六位小数，后接省略号。依除法把每次留下的余数带入下一步，可以同时说明这里的数字和此后的重复。

### 1579

推论　[`decimalCycle`](../../PhilosophyLean/HegelLogicSystem.lean#L4212)

七分之二的小数前六位是 285714。任一位置再移六位，余数复原。新数字串的整数值等于旧值乘一百万，再加一百万乘原余数除以七所得的整数商。

~~~text
∀(n : ℕ) . digits(6) = 285714 ∧ rest(n + 6) = rest(n) ∧ digits(n + 6) = 1000000 · digits(n) + (1000000 · rest(n)) / 7
~~~

**范围**　附证另由最初余数排除一至五步的共同周期。除法用来取十进制数字。

**相关校读证明**　[WdL.leastReturn](../companion/WdL.md#s9)

## 在已有的位数上还少多少

[GW 11，159–161 页](<https://hegel.idealismedition.com/text?work=gw-11#page-173>)

> fehlt immer etwas

把小数看作已经逐项加起来的若干份，就可在每一步指出同原分数相比还缺的确数。位数的规则来自原分数和十进制写法两者。

### 1580

推论　[`decimalShortfall`](../../PhilosophyLean/HegelLogicSystem.lean#L4229)

若 D 为七分之二小数前 n 位连写的整数，r 为余数，则 7D 加 r 等于 2 乘 10 的 n 次方。余数严格介于零和七之间，每次有限截取都小于七分之二。

~~~text
∀(n : ℕ) . 7 · digits(n) + rest(n) = 2 · 10 ^ n ∧ 0 < rest(n) ∧ rest(n) < 7 ∧ below(⟨digits(n), 10 ^ n⟩, ⟨2, 7⟩)
~~~

**范围**　按原位值还原，所缺正是 r 除以七倍的 10 的 n 次方。

## 可以续写到所需精度

[GW 11，159–160 页](<https://hegel.idealismedition.com/text?work=gw-11#page-174>)

> so genau gemacht werden, als man nöthig hat

每次有限截取有余项，并不妨碍把误差压到事先给定的范围内。这两句话在第 160 页相连，随后才说这种不精确同微分运算中表面的不精确有别。

### 1581

推论　[`decimalPrecision`](../../PhilosophyLean/HegelLogicSystem.lean#L4250)

任给正有理容差，从某一位起所有截取的误差都小于它，同时每一次截取都不等于七分之二。

~~~text
∀(e : ℕ × ℕ) . proper(e) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨rest(n), 7 · 10 ^ n⟩, e)) ∧ (∀(n : ℕ) . ¬sameRatio(⟨digits(n), 10 ^ n⟩, ⟨2, 7⟩))
~~~

**范围**　用上一条的精确余数式。原文对「应当」的说明还要看按项列举与作为比的分数各给出了什么。

## 把每一次有限截取给出的范围合起来

[GW 11，159–161 页](<https://hegel.idealismedition.com/text?work=gw-11#page-174>)

> Das Gesetz des Fortgangs ist bekannt

按原分数继续，每一位的取法已经给定。还可反过来检验这些取法合起来定出哪个数。取所有截取区间是这里加上的数学步骤。

### 1582

辅助引理　[`allDigits`](../../PhilosophyLean/HegelLogicSystem.lean#L4269)

自然数分子、正整数分母所给的分数，落在所有前缀确定的左闭右开区间内，恰当且仅当它等于七分之二。

~~~text
∀(a, b : ℕ) . 0 < b ⟶ (fitsDigits(a, b) ↔ sameRatio(⟨a, b⟩, ⟨2, 7⟩))
~~~

**范围**　这是把所有位数的条件共同使用。任给分母 b，取 10 的 n 次方大于 7b，便能由整数间隔推出相等。

## 几何级数的有限恒等式

[GW 11，159–161 页](<https://hegel.idealismedition.com/text?work=gw-11#page-173>)

> als 1 + a + a²

紧接七分之二，黑格尔又把 1 除以一减 a 同几何级数并列。从常数项起取 n 项，乘以 1−a 得 1−aⁿ。以下移项后保留余项。

### 1583

辅助引理　[`finitePowers`](../../PhilosophyLean/HegelLogicSystem.lean#L4318)

从零次幂起取 n 项之和 S，则 S 加 a 的 n 次方等于一加 a 乘 S。

~~~text
∀(a, n : ℕ) . partialPowers(a, n) + a ^ n = 1 + a · partialPowers(a, n)
~~~

**范围**　以自然数作代数计算。式中保留末项，未对公比作收敛假设。

## 部分和加上所缺者恰等于分式

[GW 11，159–161 页](<https://hegel.idealismedition.com/text?work=gw-11#page-175>)

> zusammen mit dem was ihr fehlt

在原式中取公比二分之一，写到二分之一的 n 次幂为止。同乘 2 的 n 次方以后，从末项往前看，分子就是一、二、四等的和，离二所对应的分子恰差一。

### 1584

例证　[`theRemainingPartOfTheHalvingSeries`](../../PhilosophyLean/HegelLogicSystem.lean#L4327)

几何级数公比取二分之一，写到 n 次幂。以 2 的 n 次方为分母，分子就是从一到 2 的 n 次方各个二的幂之和，比分式值二所对应的分子少一。任给正整数 b，若 n 不小于 b，误差就小于 b 分之一。

~~~text
∀(n : ℕ) . partialPowers(2,n+1) + 1 = 2 · 2 ^ n ∧ partialPowers(2,n+1) < 2 · 2 ^ n ∧ (∀(b : ℕ) . 0 < b ⟶ b ≤ n ⟶ below(⟨1,2 ^ n⟩,⟨1,b⟩))
~~~

**范围**　取公比二分之一是算例。逆序写出通分后的分子，用上一条的有限和恒等式。

## 两个不等的偏心圆之间

[GW 11，161–163 页](<https://hegel.idealismedition.com/text?work=gw-11#page-176>)

> zwischen zwey ungleichen Kreisen

黑格尔转引斯宾诺莎的两圆例。圆间空间大小确定，内部可能的差别却不能用有限数目穷尽。下面给出一族内圆上的点。补证另从内圆心作射线量两圆间的宽度。

### 1585

例证　[`twoCircles`](../../PhilosophyLean/HegelLogicSystem.lean#L4351)

外圆心在原点，半径四。内圆心在 (2,0)，半径一。按式取的有理点都在内圆上，到外圆心的距离平方等于 (n²+9)/(n²+1)，严格介于一和十六之间。

~~~text
∀(n : ℕ) . [x : ℕ ≔ n · n + 3] [y : ℕ ≔ 2 · n] [d : ℕ ≔ n · n + 1] innerPoint(x, y, d) ∧ sameRatio(⟨x · x + y · y, d · d⟩, radial(n)) ∧ below(⟨1, 1⟩, radial(n)) ∧ below(radial(n), ⟨16, 1⟩)
~~~

**范围**　两圆位置、半径和取点法均为算例。这里计算的是内圆点到外圆心的距离平方。

**相关校读证明**　[WdL.widthBounds](../companion/WdL.md#s12) · [WdL.outerFamily](../companion/WdL.md#s13)

## 在既定界内有无穷多种差别

[GW 11，162–163 页](<https://hegel.idealismedition.com/text?work=gw-11#page-176>)

> seine Größe ist bestimmt und begrenzt

沿用前一族点。随序号增加，距离平方逐次严格变小。所有值都在同一有界区间里，这给出黑格尔所引例子的一项数学说明。

### 1586

推论　[`unequalRadii`](../../PhilosophyLean/HegelLogicSystem.lean#L4374)

若自然数 m 小于 n，序号 n 的内圆点到外圆心的距离平方严格小于序号 m 的距离平方。

~~~text
∀(m, n : ℕ) . m < n ⟶ below(radial(n), radial(m))
~~~

**范围**　这一族已足以在界内给出无穷多个不同值。原信另说任取很小的部分，参版本对读与射线量法的补证。

**相关校读证明**　[WdL.separateWidths](../companion/WdL.md#s14) · [WdL.widthTest](../companion/WdL.md#s15) · [WdL.nearNarrowEnd](../companion/WdL.md#s16) · [WdL.endDistance](../companion/WdL.md#s17)

## 平方与横坐标的比固定，两坐标的直接比却可变

[GW 11，163–164 页](<https://hegel.idealismedition.com/text?work=gw-11#page-177>)

> y²/x = p

二与七换成四与十四，作为分数的值不变。到曲线例，受规定的是 y 的平方同 x 的比。若两点的 x 与 y 之比也相等，消去之后两点便重合。

### 1587

推论　[`changingRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L4387)

同一参数下满足 y² = px 的两组正整数解，横纵坐标的直接比相等，当且仅当两组坐标相同。

~~~text
∀(p : ℕ) (a, b : ℕ × ℕ) . proper(a) ⟶ proper(b) ⟶ parabola(p, a) ⟶ parabola(p, b) ⟶ (sameRatio(a, b) ↔ a = b)
~~~

**范围**　反推坐标相同要用正值作消去。

## 给定横坐标时纵坐标的取值

[GW 11，163–164 页](<https://hegel.idealismedition.com/text?work=gw-11#page-178>)

> Wenn dem x ein bestimmter Werth gegeben wird

原文说给定 x，y 也取得定值。取 y² = px 为例，须看所给的 x 是否容许解，并说明取哪一支。

### 1588

例证　[`branchCondition`](../../PhilosophyLean/HegelLogicSystem.lean#L4407)

正整数 p、n 给出正解 (pn²,pn)。在自然数中给定 x 至多有一个 y，但 p 为一、x 为二时没有。在整数中却有两个不同的数平方等于四。

~~~text
∀(p : ℕ) . 0 < p ⟶ (∀(n : ℕ) . 0 < n ⟶ proper(⟨p · (n · n), p · n⟩) ∧ parabola(p, ⟨p · (n · n), p · n⟩)) ∧ (∀(x, y, z : ℕ) . parabola(p, ⟨x, y⟩) ⟶ parabola(p, ⟨x, z⟩) ⟶ y = z) ∧ ¬(∃(y : ℕ) . parabola(1, ⟨2, y⟩)) ∧ (∃(y, z : ℤ) . y ≠ z ∧ y · y = 4 ∧ z · z = 4)
~~~

**范围**　数域和分支影响此处「取得定值」的含义。后两例分别显出存在与唯一所需的条件。

## 直线和抛物线中的比

[GW 11，163–164 页](<https://hegel.idealismedition.com/text?work=gw-11#page-178>)

> In der Function der geraden Linie y = a x

黑格尔接着写出直线。在直线上，横纵坐标的商本身固定。在抛物线上，给定的参数却规定一个量同另一个量的平方之比。

### 1589

推论　[`lineAndParabolaAtTwoAbscissae`](../../PhilosophyLean/HegelLogicSystem.lean#L4434)

在同一抛物线上取两个横坐标不同的正整数点。用这两个横坐标代入直线 y = ax，所得纵横比相同，原来两点的直接比却不同。

~~~text
∀(a, p : ℕ) (u, v : ℕ × ℕ) . proper(u) ⟶ proper(v) ⟶ parabola(p,u) ⟶ parabola(p,v) ⟶ π₁(u) ≠ π₁(v) ⟶ sameRatio(⟨a · π₁(u),π₁(u)⟩,⟨a · π₁(v),π₁(v)⟩) ∧ ¬sameRatio(u,v)
~~~

**范围**　从已给的曲线点取横坐标，分母都正。直线和抛物线的比较沿用第 164 页的两式。

## 牛顿所说的「藉以消逝的比」

[GW 11，165–167 页](<https://hegel.idealismedition.com/text?work=gw-11#page-180>)

> quacum evanescunt

黑格尔转述牛顿，把最后比说成两量消逝时所循的比。沿用曲线例取 x = y²，令 y 增加正分数 1/d。先求两项增量尚在时的差商。

### 1590

推论　[`squareSecant`](../../PhilosophyLean/HegelLogicSystem.lean#L4454)

取 d 为 n 加一。先将平方差同乘 d²，所得为 2yd 加一。再除以原增量得差商 (2yd+1)/d，它严格大于 2y 且逐次减小。

~~~text
∀(y, n : ℕ) . [d : ℕ ≔ n + 1] (y · d + 1) · (y · d + 1) = (y · d) · (y · d) + π₁(secant(y, n)) ∧ sameRatio(⟨π₁(secant(y, n)) · d, d · d⟩, secant(y, n)) ∧ below(⟨2 · y, 1⟩, secant(y, n)) ∧ below(secant(y, n + 1), secant(y, n))
~~~

**范围**　特取正的单侧增量。除以增量写成消去分母后的乘积等式。

## 两项增量同趋于零，差商趋于确定值

[GW 11，166–167 页](<https://hegel.idealismedition.com/text?work=gw-11#page-181>)

> die Grenzen des Verhältnisses

原文转述牛顿，最后的比没有要求最后的、不可再分的量。就平方差商来看，两个增量可一同任意小，差商的目标仍旧明确。

### 1591

推论　[`disappearingPair`](../../PhilosophyLean/HegelLogicSystem.lean#L4471)

给定正有理界，从某一步起两项增量都小于它。差商则从上方趋于 2y。

~~~text
∀(y : ℕ) . upperApproach(secant(y), ⟨2 · y, 1⟩) ∧ (∀(b : ℕ × ℕ) . proper(b) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨1, n + 1⟩, b) ∧ below(⟨π₁(secant(y, n)), (n + 1) · (n + 1)⟩, b)))
~~~

**范围**　从上方趋近的条件在这里按正有理误差写出。是对「最后比」所作的数学解释。

## 这项终比的唯一性

[GW 11，166–167 页](<https://hegel.idealismedition.com/text?work=gw-11#page-181>)

> letzte Verhältniße der verschwindenden Größen

就所选的上侧趋近说明，一个差商序列不可能在同样的意义下趋向两个不同的比值。不同的分子分母仍可以写出同一个比。

### 1592

辅助引理　[`uniqueApproach`](../../PhilosophyLean/HegelLogicSystem.lean#L4490)

同一列数对若按这里从上方趋近的条件趋向两个目标比，这两个目标的交叉乘积相等。

~~~text
∀(r : ℕ → ℕ × ℕ) (p, q : ℕ × ℕ) . upperApproach(r, p) ⟶ upperApproach(r, q) ⟶ sameRatio(p, q)
~~~

**范围**　目标分母为正。上方趋近允许误差为零，即允许取到目标值。唯一的是所表示的值。

## 沃尔夫量山高的例子

[GW 11，168–169 页](<https://hegel.idealismedition.com/text?work=gw-11#page-182>)

> ein Sandkörnchen von der Spitze weggeweht

风从山顶吹掉一粒沙，量山高的人仍可说量得同样准确。黑格尔指出，地面实测可以容许这样的误差，数学等式的精确性另有要求。

### 1593

例证　[`wolffsGrainOfSand`](../../PhilosophyLean/HegelLogicSystem.lean#L4530)

把测量容许的误差同高度都化成某一单位的整数倍。若吹掉的高度为正，且不超过原高度和容差，那么新高度加上容差仍不低于旧高度，新高度本身却已较低。

~~~text
∀(height, grain, tolerance : ℕ) . 0 < grain ⟶ grain ≤ height ⟶ grain ≤ tolerance ⟶ (height ∸ grain) + tolerance ≥ height ∧ height ∸ grain < height
~~~

**范围**　误差限是为说明沃尔夫例中实测准确的含义而加的。黑格尔随即回到数学运算所须的严格证明。

## 消逝的两项单作量看都成了零

[GW 11，165、169–170 页](<https://hegel.idealismedition.com/text?work=gw-11#page-184>)

> nur Nullen wären

黑格尔论欧拉和拉格朗日时重申，两项当作量已经消逝，仍须作为比的环节来理解。取平方在一和二处的差商。都只写零和零，两个不同的终比就无从表现。

### 1594

概念与条件　[`whatIsLostWhenBothTermsAreWrittenAsZero`](../../PhilosophyLean/HegelLogicSystem.lean#L4518)

零对 (0,0) 与任一数对都满足交叉乘积等式，平方在一和二处的差商却不可能从上方趋向同一个目标比。

~~~text
(∀(p : ℕ × ℕ) . sameRatio(⟨0,0⟩,p)) ∧ ¬(∃(q : ℕ × ℕ) . upperApproach(secant(1),q) ∧ upperApproach(secant(2),q))
~~~

**范围**　前一句只看乘积等式。后一句把终比写成有正分母的数对，应用刚刚所得的唯一性。

**相关校读证明**　[WdL.middleDenominator](../companion/WdL.md#s10)

## 用幂展开的一次项确定系数

[GW 11，171、174 页](<https://hegel.idealismedition.com/text?work=gw-11#page-188>)

> durch das erste Glied der Reihe

第 174 页以幂展开后同增量的一次项相应的部分说明微分。这里用自然数多项式的代数条件来取这一项，先证这样取出的系数唯一。

### 1595

辅助引理　[`firstUnique`](../../PhilosophyLean/HegelLogicSystem.lean#L4543)

若在同一点，每个自然数步长 h 的增量都可以写成 h 乘 d 再加 h² 的自然数倍，这个 d 至多有一个。

~~~text
∀(f : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(f, x, e) ⟶ d = e
~~~

**范围**　这是为无负系数多项式所设的代数条件。它要求所有自然数步长的精确分解。

## 先取两个不同值，再令它们相等

[GW 11，171、175 页](<https://hegel.idealismedition.com/text?work=gw-11#page-185>)

> zuerst verschiedene Werthe der veränderlichen Größen einführe

拉格朗日谈兰登的方法，先用不同的变量值，随后令两值相等。以平方差为例，先作因式分解并除去共同增量，得到两值之和，再将两值取成相同。

### 1596

例证　[`equatingTheArgumentsAfterDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L4594)

平方差分解为步长 h 乘两自变量之和。h 正时，乘回去给出同一平方差的商只能是这个和。在所得的和中再置 h 为零，得原变量的两倍。

~~~text
∀(x, h : ℕ) . (x+h) · (x+h) = x · x + h · ((x+h)+x) ∧ (0 < h ⟶ (∀(d : ℕ) . (x+h) · (x+h) = x · x + h · d ⟶ d = (x+h)+x)) ∧ (x+0)+x = 2 · x
~~~

**范围**　最后代入零是在约去步长以后的式子里。兰登的步骤据黑格尔所述拉格朗日的报告。

## 两个展开式相加

[GW 11，171–174 页](<https://hegel.idealismedition.com/text?work=gw-11#page-188>)

> die übrigen Glieder nicht berücksichtigt werden

为读懂从展开式中取一次项的做法，先把两个增量精确相加。两个都含 h² 因子的余项相加仍然含 h²。

### 1597

辅助引理　[`firstSum`](../../PhilosophyLean/HegelLogicSystem.lean#L4558)

若两函数在同一点各有上述一阶系数，则和函数也有，一阶系数为两系数之和。

~~~text
∀(f, g : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(g, x, e) ⟶ first(λ(u : ℕ) . f(u) + g(u), x, d + e)
~~~

**范围**　逐项相加后把两个余项一同收进 h² 的倍数中。

## 乘积微分中保留的两项

[GW 11，172–174 页](<https://hegel.idealismedition.com/text?work=gw-11#page-186>)

> das Differential des Products

乘积中有两个一次项，分别来自一个因子的增量乘另一个因子的原值。其余贡献都有 h² 作因子。由此可在同一个代数条件下看乘积法则。

### 1598

推论　[`firstProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L4570)

若 f、g 在 x 处的一阶系数分别为 d、e，积函数在 x 处的一阶系数为 g(x) 乘 d 加 f(x) 乘 e。

~~~text
∀(f, g : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(g, x, e) ⟶ first(λ(u : ℕ) . f(u) · g(u), x, g(x) · d + f(x) · e)
~~~

**范围**　用精确展开收集 h² 的倍数，所说的一阶系数仍依自然数步长的条件。

## 从乘积的微分到平方

[GW 11，172、174 页](<https://hegel.idealismedition.com/text?work=gw-11#page-186>)

> die Differentialien der Quotienten, Potenzen

黑格尔在牛顿的乘积计算前说，由此容易取得幂的微分。把两因子同取为自变量，刚才的两项在平方这里合为两倍的自变量。

### 1599

推论　[`theSquareFromTheProductRule`](../../PhilosophyLean/HegelLogicSystem.lean#L4583)

两因子都取自变量，乘积的一阶系数就是原变量的两倍。

~~~text
∀(x : ℕ) . first(λ(u : ℕ) . u · u,x,2 · x)
~~~

**范围**　自变量自身的一阶系数为一，余项为零，因而可在乘积公式中直接代入。

## 牛顿的长方形和黑格尔质疑的等式

[1812 年初印本 237–238 页，GW 11，172–173 页](<https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=277>)

> Aber es ist unrichtig

初印本第 237 页末的否定管到下一页首。两边从中点各向前后取半个增量，乘积差中的交叉项相消。若把同一字母改作起点，向前取整个增量，算的已是另一对端点。

### 1600

推论　[`centeredProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L4608)

以 x、y 为中点，各加减半个增量，乘积差同乘四得 4(ya+xb)。若以 x、y 为起点向前各增 a、b，所得差同乘四多出 4ab。两差相等恰在至少一个增量为零时。

~~~text
∀(x, y, a, b : ℤ) . [mid : ℤ ≔ (2 · x + a) · (2 · y + b) − (2 · x − a) · (2 · y − b)] [forward : ℤ ≔ (x + a) · (y + b) − x · y] mid = 4 · (y · a + x · b) ∧ 4 · forward = mid + 4 · (a · b) ∧ (mid = 4 · forward ↔ a = 0 ∨ b = 0)
~~~

**范围**　按整数作有限差验算。补证把中点移到同一对端点之间。第 238 页首把两种差写成相等的式子是黑格尔提出异议时所列，参牛顿《原理》第二卷引理二例一。

**相关校读证明**　[WdL.sameEndpoints](../companion/WdL.md#s11)

## 前向乘积差中的一次项

[GW 11，172–174 页](<https://hegel.idealismedition.com/text?work=gw-11#page-186>)

> der Ueberschuß

在同一对增量前加公因子 h，把乘积按 h 展开，一次项和两增量相乘的项便可分别看出。算有限差和取微分在此各用到哪几项，也随之明白。

### 1601

推论　[`sameLinearPart`](../../PhilosophyLean/HegelLogicSystem.lean#L4621)

增量取 ha、hb，新乘积等于原积加 h(ya+xb) 再加 h²ab。新乘积和只取 h(ya+xb) 的函数在零处有同一阶系数。

~~~text
∀(x, y, a, b : ℕ) . [k : ℕ ≔ y · a + x · b] first(λ(h : ℕ) . (x + h · a) · (y + h · b), 0, k) ∧ first(λ(h : ℕ) . h · k, 0, k) ∧ (∀(h : ℕ) . (x + h · a) · (y + h · b) = (x · y + h · k) + (h · h) · (a · b))
~~~

**范围**　按自然数多项式的展开取系数，仍保留整个乘积差的精确等式。

## 运动展开式的项各有其物理意义

[GW 11，173 页](<https://hegel.idealismedition.com/text?work=gw-11#page-187>)

> das erste Glied, oder die Erste Function

据黑格尔所举力学例，第一项关系到速度，第二项关系到加速的力，第三项关系到力的阻抗。若所求恰由高次项给出，略去它便略去了所需的规定。

### 1602

例证　[`whichTermMattersForTheMotion`](../../PhilosophyLean/HegelLogicSystem.lean#L4635)

在 x+tv+t²a 中，零处一次项系数为 v。给定 x 和 v 后，任一正时刻的值还定出二次项系数。a 正时，去掉这一项就在每一正时刻都少算了一部分。

~~~text
∀(x, v, a : ℕ) . first(λ(t : ℕ) . x + t · v + t · t · a,0,v) ∧ (∀(t : ℕ) . 0 < t ⟶ (∀(b : ℕ) . x + t · v + t · t · a = x + t · v + t · t · b ⟶ a = b)) ∧ (0 < a ⟶ (∀(t : ℕ) . 0 < t ⟶ x + t · v < x + t · v + t · t · a))
~~~

**范围**　二次式是据此所作的例子。a 记二次项系数，依通常力学记法加速度为它的两倍。

## 正整数次幂的微分

[GW 11，172–174 页](<https://hegel.idealismedition.com/text?work=gw-11#page-188>)

> das Differential von xⁿ

由乘积的一次项逐次得到正整数次幂的一次项。第 174 页回到略去其余项的理由，指出所求的比已经在第一项中得到。

### 1603

推论　[`powerCoefficient`](../../PhilosophyLean/HegelLogicSystem.lean#L4651)

任一正整数次幂在 x 处满足代数条件的一阶系数，恰为指数乘 x 的前一次幂。

~~~text
∀(n, x, d : ℕ) . first(λ(u : ℕ) . u ^ (n + 1), x, d) ↔ d = (n + 1) · x ^ n
~~~

**范围**　存在用乘积公式归纳得到，必要性用系数唯一。指数限于正整数。

## 幂展开中一次项的有无

[GW 11，173–175 页](<https://hegel.idealismedition.com/text?work=gw-11#page-188>)

> nicht von ihrer relativen Kleinheit

平方在一和零两处展开，二次项相同，一次项却在零处消失。高次项相对较小的说法，须连同展开点一道考虑。

### 1604

例证　[`dominantTerm`](../../PhilosophyLean/HegelLogicSystem.lean#L4668)

k 大于一时，1/k² 严格介于零和 2/k 之间。平方在一处的一阶系数为二，在零处为零。

~~~text
∀(k : ℕ) . 1 < k ⟶ ([h2 : ℕ × ℕ ≔ ⟨1, k · k⟩] below(h2, ⟨2, k⟩) ∧ below(⟨0, k⟩, h2) ∧ first(λ(u : ℕ) . u ^ 2, 1, 2) ∧ first(λ(u : ℕ) . u ^ 2, 0, 0))
~~~

**范围**　先以分数比较一处展开两项的大小，再用自然数步长的条件分别取两处系数。

## 弧的元素和切线的元素所保持的角

[GW 11，175–177 页](<https://hegel.idealismedition.com/text?work=gw-11#page-190>)

> als Hypotenuse in einem rechtwinklichten Dreyecke

把弧的元素看作切线的元素，所据的是它同横纵坐标元素的关系保持。第 177 页说，构成这关系的角相同。给一条抛物线和一条直线，可以把一次项的比同弦的比分开算。

### 1605

例证　[`tangentAndChord`](../../PhilosophyLean/HegelLogicSystem.lean#L4685)

曲线 (3t,4t+t²) 和直线 (3t,4t) 在零处的一阶系数都是三、四。每个正整数参数所得的弦都没有恰好三比四的方向。两系数的平方和为二十五，交换两者又会改变比。

~~~text
[x : ℕ → ℕ ≔ λ(t : ℕ) . 3 · t] [y : ℕ → ℕ ≔ λ(t : ℕ) . 4 · t + t · t] [tangentY : ℕ → ℕ ≔ λ(t : ℕ) . 4 · t] first(x, 0, 3) ∧ first(y, 0, 4) ∧ first(tangentY, 0, 4) ∧ (∀(t : ℕ) . 0 < t ⟶ ¬sameRatio(⟨x(t), y(t)⟩, ⟨3, 4⟩)) ∧ (∀(a, b : ℕ) . first(x, 0, a) ⟶ first(y, 0, b) ⟶ a · a + b · b = 5 · 5 ∧ ¬sameRatio(⟨a, b⟩, ⟨b, a⟩))
~~~

**范围**　曲线和三、四、五这些数是为说明原文所说角的关系而取的。计算比较一次项和弦的方向。

## 彼此接近的是两条纵坐标，横纵坐标仍各有位置

[GW 11，175–177 页](<https://hegel.idealismedition.com/text?work=gw-11#page-189>)

> Es geht wesentlich nicht die Ordinate in die Abscisse

原文一面允许把弧的元素按切线的方向处理，一面反对把横坐标的元素同纵坐标的元素任意互换。就正分量而言，交换后二者的比仍相同有很窄的条件。

### 1606

推论　[`exchangingAbscissaAndOrdinate`](../../PhilosophyLean/HegelLogicSystem.lean#L4708)

取方向的两个正整数分量。互换横纵分量后比值相同，当且仅当两个分量本来就相等。

~~~text
∀(x, y : ℕ) . 0 < x ⟶ 0 < y ⟶ (sameRatio(⟨x,y⟩,⟨y,x⟩) ↔ x = y)
~~~

**范围**　能交换的特殊情形由两分量相等给出。第 175 页说消逝的是前后两条纵坐标或前后两条横坐标的有限差。

## 物理定律的质的根据在数学证明中作前提

[GW 11，177–178 页](<https://hegel.idealismedition.com/text?work=gw-11#page-192>)

> lemmatischerweise aus der Erfahrung aufgenommen

黑格尔论牛顿与开普勒时，把量的推导追溯到关系项的质的本性。他认为数学本身不提供这层根据，在应用中须把从经验取得的规定当作先用的引理。

### 1607

概念与条件　[`thePhysicalDeterminationsInAMathematicalProof`](../../PhilosophyLean/HegelLogicSystem.lean#L4726)

若这里的物理定律须有关于关系项的质的规定，数学推导中所用的这种规定或取自经验或出自数学本身，而黑格尔排除后一来源，那么可以指出一项所需的规定已作为经验前提被采用。

~~~text
∀(L, Q : 𝒰) (physicalLaw : L → Prop) (requires, assumesEmpirically : L → Q → Prop) (derivedFromMathematics : Q → Prop) . (∀(l : L) . physicalLaw(l) ⟶ (∃(q : Q) . requires(l,q))) ⟶ (∀(l : L) (q : Q) . requires(l,q) ⟶ assumesEmpirically(l,q) ∨ derivedFromMathematics(q)) ⟶ (∀(q : Q) . ¬derivedFromMathematics(q)) ⟶ (∀(l : L) . physicalLaw(l) ⟶ (∃(q : Q) . requires(l,q) ∧ assumesEmpirically(l,q)))
~~~

**范围**　Q 只指这段所说的物理关系的质的根据。两种来源依黑格尔对应用数学的说明，他对牛顿证明的历史评价另须对读。

## 两项共有的规定是比的指数

[GW 11，179–180 页](<https://hegel.idealismedition.com/text?work=gw-11#page-194>)

> Eine gemeinschaftliche Bestimmtheit

孤立看两个量，各有自己的规定。在直接比中，两项共有一个指数。固定指数，充当单位的量可变，另一量随它而变。

### 1608

推论　[`oneExponentForBothTerms`](../../PhilosophyLean/HegelLogicSystem.lean#L4738)

取两个正整数作单位。两者乘同一倍数，所得与各自单位的比相等。反过来，若所得与各自单位的比相等，两个倍数也必相同。

~~~text
∀(u, v, m : ℕ) . 0 < u ⟶ 0 < v ⟶ sameRatio(⟨measured(m,u),u⟩,⟨measured(m,v),v⟩) ∧ (∀(n : ℕ) . sameRatio(⟨measured(m,u),u⟩,⟨measured(n,v),v⟩) ⟶ m = n)
~~~

**范围**　用自然数乘数实现共同的指数。反向须消去两个正的单位。

## 单位的反复计入与直接比

[GW 11，180–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-194>)

> der Unterschied der Einheit und der Anzahl

比的两面在这里取单位和数目的规定。按自然数逐次计入单位，可以把直接比同这种计数的可加性联系起来。

### 1609

辅助引理　[`directLaw`](../../PhilosophyLean/HegelLogicSystem.lean#L4751)

自然数函数保持加法，当且仅当零给零且每一正输入处的函数值同输入之比相同。

~~~text
∀(f : ℕ → ℕ) . (∀(a, b : ℕ) . f(a + b) = f(a) + f(b)) ↔ f(0) = 0 ∧ (∀(a, b : ℕ) . 0 < a ⟶ 0 < b ⟶ sameRatio(⟨f(a), a⟩, ⟨f(b), b⟩))
~~~

**范围**　反复加一决定乘数。零处不能用正分母的比来表示，须单列。

## 取数的一为单位时的分数

[GW 11，158、181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-195>)

> als numerisches Eins ausgedrückt ist

作单位的量取一，另一项就是指数。对七分之二要这样写，另一项须容许分数。若只取自然数，分母所受的限制很清楚。

### 1610

例证　[`numericalOne`](../../PhilosophyLean/HegelLogicSystem.lean#L4769)

分母取一而值为 m 的分数，分子只能是 m。若要以自然数分子表示七分之二，正分母恰须是七的倍数，取一就不成。

~~~text
∀(m : ℕ) . (∀(a : ℕ) . sameRatio(⟨a, 1⟩, ⟨m, 1⟩) ↔ a = m) ∧ (∀(b : ℕ) . 0 < b ⟶ ((∃(a : ℕ) . sameRatio(⟨a, b⟩, ⟨2, 7⟩)) ↔ (∃(k : ℕ) . 0 < k ∧ b = 7 · k))) ∧ ¬(∃(a : ℕ) . sameRatio(⟨a, 1⟩, ⟨2, 7⟩))
~~~

**范围**　后一限制来自这里对分子取值的规定。

## 直接比中两边如何同变

[GW 11，181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-195>)

> um eben so viel vermehrt oder vermindert

说单位变了，另一边也随之增减，随即要读原文「这就是说」之后的限定，数目作为比的指数保持。先写定乘数，便能分清同比变和两边加同一个数。

### 1611

推论　[`proportionalChange`](../../PhilosophyLean/HegelLogicSystem.lean#L4788)

乘数 m 固定，单位 u 增加正量 k，乘得的量的变化量为 km。恰在 m 为一时两边同加 k。正单位同乘正倍数时比不变。

~~~text
∀(u, m, k, t : ℕ) . 0 < k ⟶ measured(u + k, m) = measured(u, m) + k · m ∧ (measured(u + k, m) = measured(u, m) + k ↔ m = 1) ∧ (0 < u ⟶ 0 < t ⟶ sameRatio(⟨measured(t · u, m), t · u⟩, ⟨measured(u, m), u⟩))
~~~

**范围**　两边以相同倍数改变，绝对增量可以不同。

## 初版的等量增减，次版的倍数增减

[GW 11，182–184 页](<https://hegel.idealismedition.com/text?work=gw-11#page-196>)

> Um so viel die eine zunimmt, um so viel nimmt die andere ab

1812 年本第 182 页说一方增多少另一方减多少，第 184 页指明两项之和。第二版 GW 21 第 313、315 页改说积和倍数。先用定积为六的情形说明，增减方向相反时，总和还会有变化。

### 1612

例证　[`reverseOrder`](../../PhilosophyLean/HegelLogicSystem.lean#L4809)

积为六，交换两项仍合条件。给定第一项，第二项至多有一个。第一项增加时第二项严格减少，仍能找到总和不同的两对。

~~~text
[r : ℕ → ℕ → Prop ≔ λ(a, b : ℕ) . a · b = 6] (∀(a, b : ℕ) . r(a, b) ⟶ r(b, a)) ∧ (∀(a, b, c : ℕ) . r(a, b) ⟶ r(a, c) ⟶ b = c) ∧ (∀(a, b, c, d : ℕ) . r(a, b) ⟶ r(c, d) ⟶ a < c ⟶ d < b) ∧ (∃(a, b, c, d : ℕ) . r(a, b) ∧ r(c, d) ∧ a < c ∧ a + b ≠ c + d)
~~~

**范围**　取定积为例是为同次版对读。初版本段的等量增减另按总和计算。

**相关校读证明**　[WdL.productBoundary](../companion/WdL.md#s18)

## 一方所得恰是另一方所失

[GW 11，182–184 页](<https://hegel.idealismedition.com/text?work=gw-11#page-196>)

> jede ist so groß als der andern abgeht

依初版所说的增减，移给这一边多少，另一边就失去多少。按自然数计，这种移动保全两项的总和，反过来总和相同的两对也能这样相接。

### 1613

推论　[`conservedSum`](../../PhilosophyLean/HegelLogicSystem.lean#L4832)

两对自然数之和相同，当且仅当可以从其中一对出发，把第二项中的一定数量移给第一项而得到另一对。

~~~text
∀(a, b, c, d : ℕ) . a + b = c + d ↔ transfer(a, b, c, d) ∨ transfer(c, d, a, b)
~~~

**范围**　起点可依第一项的大小选定，两对相同时所移为零。

## 全体作为和规定每一次增减

[GW 11，182–184 页](<https://hegel.idealismedition.com/text?work=gw-11#page-198>)

> die Summe der beyden Seiten

初版把两面作为有的量时，全体就是和。由这一共同界限可以逐项写出，第一个量增加多少，另一个量就减少多少。

### 1614

推论　[`theExtentOfReciprocalIncreaseAndDecrease`](../../PhilosophyLean/HegelLogicSystem.lean#L4843)

若 a+b 和 c+d 表示同一全体，那么 c 比 a 多 k 恰在 b 比 d 多 k 时。第一项增与第二项减、第一项不变与第二项不变也分别相当。

~~~text
∀(a, b, c, d, k : ℕ) . a+b = c+d ⟶ (c = a+k ↔ b = d+k) ∧ (a < c ↔ d < b) ∧ (a = c ↔ b = d)
~~~

**范围**　这里依 1812 年本第 184 页明说的和，解释第 182 页的增减语句。

## 一项趋近全体时另一项还剩多少

[GW 11，183–184 页](<https://hegel.idealismedition.com/text?work=gw-11#page-197>)

> dem sie sich unendlich nähern

总和固定时，这一项要达到全体，另一项就得为零。若保持另一项仍为正，是否可以无限接近还取决于容许什么量。补证另列次版用积时的结果。

### 1615

例证　[`wholeAndApproach`](../../PhilosophyLean/HegelLogicSystem.lean#L4852)

全体为正整数 q。另一项若是正整数，这一项至少还差一。若取 q(n+1)/(n+2) 并以 q/(n+2) 补足，前项严格递增而小于 q，所缺终于小于任给正分数。容许零则能取到 q。

~~~text
∀(q : ℕ) . 0 < q ⟶ (∀(a, b : ℕ) . 0 < b ⟶ a + b = q ⟶ a + 1 ≤ q) ∧ (∀(n : ℕ) . q · (n + 1) + q = q · (n + 2) ∧ below(⟨q · (n + 1), n + 2⟩, ⟨q, 1⟩) ∧ below(⟨q · (n + 1), n + 2⟩, ⟨q · (n + 2), n + 3⟩)) ∧ (∀(e : ℕ × ℕ) . proper(e) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨q, n + 2⟩, e))) ∧ (∃(a, b : ℕ) . a + b = q ∧ a = q)
~~~

**范围**　按初版的和来算。由整数转到分数使任意接近成为可能，是否允许取到则要看另一项可否为零。

**相关校读证明**　[WdL.noProductCeiling](../companion/WdL.md#s19) · [WdL.differentRemainders](../companion/WdL.md#s20)

## 双方互为所缺

[GW 11，183–184 页](<https://hegel.idealismedition.com/text?work=gw-11#page-198>)

> jede ist so groß, als der andern fehlt

每一面都以另一面为自己的非有。这句话在全体作和时有很直接的算法。给出全体和一边，另一边恰补它所缺，反过来亦然。

### 1616

推论　[`eachSideAsWhatTheOtherLacks`](../../PhilosophyLean/HegelLogicSystem.lean#L4875)

若 a 小于给定的全体 q，所缺的 q 减 a 为正，是使两项合为 q 的唯一补数。以 q 为全体再取补数就回到 a。

~~~text
∀(q, a : ℕ) . a < q ⟶ 0 < q ∸ a ∧ a+(q ∸ a) = q ∧ (∀(b : ℕ) . a+b = q ⟶ b = q ∸ a) ∧ q ∸ (q ∸ a) = a
~~~

**范围**　两次补足都用同一个全体。严格小于使所缺之量保持为正。

## 一边消失的量在另一边仍在

[GW 11，184–185 页](<https://hegel.idealismedition.com/text?work=gw-11#page-198>)

> was von der andern verschwindet, wächst ihr zu

一边的非有正是另一边所有的。增减的分别归于全体，作为根据的整个范围在这种变动中保存下来。下文还要把作数目的量规定为作单位的量本身。

### 1617

推论　[`restoringTheWholeThroughTheOtherSide`](../../PhilosophyLean/HegelLogicSystem.lean#L4883)

两项合为一个全体。取不超过第二项的 k 转给第一项，新两项的和仍是原全体，各自又都等于全体减去另一项。

~~~text
∀(whole, a, b, k : ℕ) . a+b = whole ⟶ k ≤ b ⟶ (a+k)+(b ∸ k) = whole ∧ whole ∸ (a+k) = b ∸ k ∧ whole ∸ (b ∸ k) = a+k
~~~

**范围**　这里说的是转移后仍然互为所缺。幂比中的单位和数目同由一个量来充当，是下一步的规定。

## 同一个量作单位也作数目

[GW 11，185–186 页](<https://hegel.idealismedition.com/text?work=gw-11#page-199>)

> daß die Anzahl die Einheit selbst

在幂比中，这个量既是单位，又规定有多少个这样的单位。先把放大一个位置的做法同放大两个位置的做法分别算出，后者才出现平方因子。

### 1618

推论　[`ratios`](../../PhilosophyLean/HegelLogicSystem.lean#L311)

把倍数并进单位和并进数目，所得相同。若同一个量同时作单位和数目，放大它就使所得按放大倍数的平方变化。

~~~text
∀(u, n, k : ℕ) . measured(u · k, n) = measured(u, k · n) ∧ measured(u · k, u · k) = measured(u, u) · (k · k)
~~~

**范围**　前式用乘法结合律，后式要把来自两个位置的倍数合在一起。

## 每一份都有全体所取的这个数目

[GW 11，185 页](<https://hegel.idealismedition.com/text?work=gw-11#page-199>)

> die Potenz ist eine Menge, von der jedes diese Menge selbst ist

以平方说明这里的幂。若单位含 u 个一，数目又正是 u，就有 u 份各含 u 个一。按指定的正单位来分解平方，也能找回原来那个数目。

### 1619

例证　[`whenTheCountIsTheUnitItself`](../../PhilosophyLean/HegelLogicSystem.lean#L4891)

以正整数 u 为单位，取 n 份，所得等于 u 的平方，当且仅当数目 n 也是 u。

~~~text
∀(u, n : ℕ) . 0 < u ⟶ (measured(u,n) = u ^ 2 ↔ n = u)
~~~

**范围**　以平方说明本段。反推数目已给定单位，且要用单位为正。

## 作了别的量时仍在两个位置上同自己相合

[GW 11，185–186 页](<https://hegel.idealismedition.com/text?work=gw-11#page-199>)

> die Einheit, welche Anzahl an ihr selbst ist

幂比的一项不再从外面指定另一数作自己的数目。把这个量扩大以后，新单位所对应的数目仍是这个量本身。

### 1620

推论　[`scalingTheSameUnitAndCount`](../../PhilosophyLean/HegelLogicSystem.lean#L4900)

单位 u 和倍数 k 均正。以 uk 为新单位，要使所得等于原来 u 份 u 的 k² 倍，恰须把数目也取作 uk。

~~~text
∀(u, k, n : ℕ) . 0 < u ⟶ 0 < k ⟶ (measured(u · k,n) = measured(u,u) · (k · k) ↔ n = u · k)
~~~

**范围**　原来两个位置已同取 u。先用平方的放大式，再以正的新单位作消去。

## 以头三次幂标记概念的环节

[GW 11，187–188 页](<https://hegel.idealismedition.com/text?work=gw-11#page-201>)

> nicht der Unterschied des Begriffs selbst

附释说，直接性、差别和返回自身曾依次叫作第一、第二、第三次幂。黑格尔指出，幂所表现的规定是量自身的区别。数目和单位的分别何以同属一量，前面已经说明。

### 1621

概念与条件　[`whatPowersExpressAboutQuantity`](../../PhilosophyLean/HegelLogicSystem.lean#L4908)

若幂所表达的单位和数目的区别属于量的规定，这种区别又还没有概念特有的否定性，而表达概念本身的区别须有这种否定性，那么这项规定表达了量的区别，却不足以表达概念本身的区别。

~~~text
∀(D : 𝒰) (expressesUnitAndCount, determinationOfQuantity, expressesConceptAsSuch, containsProperNegativity : D → Prop) . (∀(d : D) . expressesUnitAndCount(d) ⟶ determinationOfQuantity(d)) ⟶ (∀(d : D) . determinationOfQuantity(d) ⟶ ¬containsProperNegativity(d)) ⟶ (∀(d : D) . expressesConceptAsSuch(d) ⟶ containsProperNegativity(d)) ⟶ (∀(d : D) . expressesUnitAndCount(d) ⟶ determinationOfQuantity(d) ∧ ¬expressesConceptAsSuch(d))
~~~

**范围**　第二项取本页对量中否定性的判断。用幂作符号，仍须另由概念说明各环节。

## 量作为某物自身的规定

[GW 11，190、192–193 页](<https://hegel.idealismedition.com/text?work=gw-11#page-206>)

> wenn sie geändert würde

量已经属于这个事物的规定。黑格尔说增加或减少到越出其度，这个东西便毁灭。能增减的量与这个事物还容许的增减有了区别。

### 1622

推论　[`qualityBoundToItsMeasure`](../../PhilosophyLean/HegelLogicSystem.lean#L4921)

若越出此度的过与不及都会毁掉某质，则保存此质的状态既无过也无不及。另有状态越出任一端，它就失去此质，也异于先前状态。

~~~text
∀(X : 𝒰) (hasQuality, excess, deficiency : X → Prop) . (∀(x : X) . excess(x) ⟶ ¬hasQuality(x)) ⟶ (∀(x : X) . deficiency(x) ⟶ ¬hasQuality(x)) ⟶ (∀(x : X) . hasQuality(x) ⟶ ¬excess(x) ∧ ¬deficiency(x)) ∧ (∀(x, y : X) . hasQuality(x) ⟶ (excess(y) ∨ deficiency(y)) ⟶ x ≠ y ∧ ¬hasQuality(y))
~~~

**范围**　过与不及指越出这个事物的度。原文没有说每次数量增减都会毁掉这种质。

## 摆长用作量尺时所取的分数

[GW 11，193 页](<https://hegel.idealismedition.com/text?work=gw-11#page-207>)

> den wievielsten Theil des Erddurchmessers oder der Pendellänge

地径或摆长有其自身的量。用它量别物，还得选取它的几分之一。即使摆长固定，等分数仍随选择而异。

### 1623

例证　[`choosingAPartOfThePendulum`](../../PhilosophyLean/HegelLogicSystem.lean#L4933)

正长度分别作 m 等分和 n 等分，各取足原来的份数，同得原长。两种单位相等恰在等分数相同，等分数较大的一种单位较小。

~~~text
∀(length, m, n : ℕ) . 0 < length ⟶ 0 < m ⟶ 0 < n ⟶ sameRatio(⟨length · m, m⟩, ⟨length, 1⟩) ∧ sameRatio(⟨length · n, n⟩, ⟨length, 1⟩) ∧ (sameRatio(⟨length, m⟩, ⟨length, n⟩) ↔ m = n) ∧ (below(⟨length, m⟩, ⟨length, n⟩) ↔ n < m)
~~~

**范围**　固定取摆长的地点和摆长。以正分母的数对表示分数单位。

## 换尺后的外在比较

[GW 11，193 页](<https://hegel.idealismedition.com/text?work=gw-11#page-207>)

> für die äusserliche Vergleichung

量尺要对所比的各物共用。地径也好，摆长也好，换一个单位，读数随之改变，两个量的大小次序依旧。

### 1624

推论　[`measuringStick`](../../PhilosophyLean/HegelLogicSystem.lean#L4946)

共用一把尺来比较 a、b 两量，换另一把尺，小于和相等的判断都不变。若 a 为正，a 的两次读数相等恰在两尺的单位相等时。

~~~text
∀(a, b, u, v : ℕ) . 0 < u ⟶ 0 < v ⟶ (below(⟨a, u⟩, ⟨b, u⟩) ↔ below(⟨a, v⟩, ⟨b, v⟩)) ∧ (sameRatio(⟨a, u⟩, ⟨b, u⟩) ↔ sameRatio(⟨a, v⟩, ⟨b, v⟩)) ∧ (0 < a ⟶ (sameRatio(⟨a, u⟩, ⟨a, v⟩) ↔ u = v))
~~~

**范围**　两尺的单位都取正数。a 若为零，在两尺上的读数都为零。

## 外在量的算术级数

[GW 11，194–195 页](<https://hegel.idealismedition.com/text?work=gw-11#page-209>)

> in arithmetischer Progression

黑格尔从逐个添一写起。每步加同一个数时，给定初值与步长就可写出任一步的量。

### 1625

推论　[`equalSteps`](../../PhilosophyLean/HegelLogicSystem.lean#L4958)

每走一步函数值加 v，恰在任意 n 步后为初值加 n 个 v 时。

~~~text
∀(f : ℕ → ℕ) (v : ℕ) . (∀(n : ℕ) . f(n + 1) = f(n) + v) ↔ (∀(n : ℕ) . f(n) = f(0) + measured(v, n))
~~~

**范围**　原文从每次添一说起。把一步所加的量写成固定的 v，容许不同初值和步长。

## 外在量增一时平方数列的变化

[GW 11，194–195、199 页](<https://hegel.idealismedition.com/text?work=gw-11#page-213>)

> die entsprechenden Quadrate

同一外来增量，按这个量自身的幂来规定，才有另一列数。以黑格尔接着举的平方为例，增量随原数而定。

### 1626

例证　[`specifiedSteps`](../../PhilosophyLean/HegelLogicSystem.lean#L4971)

平方数相邻之差为两倍序号加一，相邻两差又相差二。没有固定步长，也没有把序号乘以某个定数就总能得到平方的办法。

~~~text
∀(n : ℕ) . (n + 1) ^ 2 = n ^ 2 + (2 · n + 1) ∧ (n + 2) ^ 2 + n ^ 2 = ((n + 1) ^ 2 + (n + 1) ^ 2) + 2 ∧ ¬(∃(v : ℕ) . ∀(i : ℕ) . (i + 1) ^ 2 = i ^ 2 + v) ∧ ¬(∃(k : ℕ) . ∀(i : ℕ) . i ^ 2 = measured(k, i))
~~~

**范围**　用整数平方列写出一条增量随位置改变的规则。这里不涉及两个数值的不可通约性。

## 比热随温度变化

[GW 11，197 页](<https://hegel.idealismedition.com/text?work=gw-11#page-211>)

> Aber die Capacitäten der Körper ändern sich in verschiedenen Temperaturen

黑格尔先在同一温度比较各物体所得的比数，再让温度变化。若两个温度下的比数已经不同，这两个物体之间就用不上贯穿各温度的固定比数。

### 1627

推论　[`capacitiesAtDifferentTemperatures`](../../PhilosophyLean/HegelLogicSystem.lean#L4993)

两种物体在两个温度下的热量比不同，且两次作分母的量均为正，就没有一个固定分数可表示所有分母为正时的热量比。

~~~text
∀(heatA, heatB : ℕ → ℕ) (s, t : ℕ) . 0 < heatB(s) ⟶ 0 < heatB(t) ⟶ ¬sameRatio(⟨heatA(s), heatB(s)⟩, ⟨heatA(t), heatB(t)⟩) ⟶ ¬(∃(p, q : ℕ) . 0 < q ∧ (∀(u : ℕ) . 0 < heatB(u) ⟶ sameRatio(⟨heatA(u), heatB(u)⟩, ⟨p, q⟩)))
~~~

**范围**　比数有变取自对原例的理解。公式只推到固定比数不能沿用，没有给出比热随温度变化的定律。

## 横坐标均匀增加时的曲线

[GW 11，197 页](<https://hegel.idealismedition.com/text?work=gw-11#page-211>)

> eine krumme Linie beschrieben werden

上文比较两个物体，此处将外界温度当作横坐标，以物体方面的温度作纵坐标。黑格尔说横坐标等步增加会画出曲线。

### 1628

推论　[`curvatureUnderEqualIncrements`](../../PhilosophyLean/HegelLogicSystem.lean#L5009)

外界温度等步增加，若物体温度在其中两步的增量不等，整列物体温度便不能由初值按同一自然数步长累加得到。

~~~text
∀(body : ℕ → ℕ) (s, t : ℕ) . body(s+1)+body(t) ≠ body(t+1)+body(s) ⟶ ¬(∃(v : ℕ) . ∀(i : ℕ) . body(i) = body(0) + measured(v, i))
~~~

**范围**　横坐标按等步编号。用交叉相加表示增量不等，曲线只取偏离等差数列这一点。

## 空气也有自己的特定温度

[GW 11，197–198 页](<https://hegel.idealismedition.com/text?work=gw-11#page-211>)

> Temperatur der Luft

先前算作外在温度的一方，本身就是空气或别的物体的温度。两边都有特定的度，彼此的比例还要看双方怎样变化。

### 1629

例证　[`airItselfHasASpecificTemperature`](../../PhilosophyLean/HegelLogicSystem.lean#L5020)

物体温度同空气温度之比在两种情形下不变，恰在物体温度变化的倍数同空气温度变化的倍数相同。

~~~text
∀(air, body : ℕ → ℕ) (s, t : ℕ) . 0 < air(s) ⟶ 0 < air(t) ⟶ 0 < body(s) ⟶ (sameRatio(⟨body(s), air(s)⟩, ⟨body(t), air(t)⟩) ↔ sameRatio(⟨body(t), body(s)⟩, ⟨air(t), air(s)⟩))
~~~

**范围**　双方的数值都可以变化。选定数值标度，各处分母取正，温标的零点由这次计算预先给定。

## 取根或取平方作等步增加的一方

[GW 11，199 页](<https://hegel.idealismedition.com/text?work=gw-11#page-213>)

> die entsprechenden Wurzeln

只就量看，可以让根成等差数列，另一边列出相应的平方。也可以叫平方那一边等步增加，另一边就得按根来取数。

### 1630

例证　[`choosingTheRootOrTheSquare`](../../PhilosophyLean/HegelLogicSystem.lean#L5031)

三个根以同一正步长 d 递增。平方列的二次差为二倍的 d²，所以平方列不能同时等步递增。

~~~text
∀(a, b, c, d : ℕ) . 0 < d ⟶ b = a+d ⟶ c = b+d ⟶ a ^ 2 + c ^ 2 = b ^ 2 + b ^ 2 + 2 · (d ^ 2) ∧ a ^ 2 + c ^ 2 ≠ b ^ 2 + b ^ 2
~~~

**范围**　只取三个非负整数根。反过来，若其平方数列等步增加，根就不能按同一正步长增加。

## 以时间为单位，以路程为数目

[GW 11，199–200 页](<https://hegel.idealismedition.com/text?work=gw-11#page-214>)

> Zeit als Nenner

速度是路程和经过的时间之比。把时间放在分母，路程放在分子，给定速度时路程就按时间的倍数改变。

### 1631

推论　[`velocityAsDistancePerTime`](../../PhilosophyLean/HegelLogicSystem.lean#L5045)

时间为正，乘正倍数 k。路程也乘 k，恰能使路程对时间之比不变。原路程为正且 k 大于一，这个结果就小于按 k² 放大的路程。

~~~text
∀(s, t, k, d : ℕ) . 0 < t ⟶ 0 < k ⟶ (sameRatio(⟨s, t⟩, ⟨d, t · k⟩) ↔ d = s · k) ∧ (0 < s ⟶ 1 < k ⟶ s · k < s · (k · k))
~~~

**范围**　时间取作分母。等比和平方两种变化都可计算，黑格尔以时间作单位的质的理由仍在原文中。

## 落体的时间与路程，天体的周期与距离

[GW 11，200–201 页](<https://hegel.idealismedition.com/text?work=gw-11#page-214>)

> jene als Quadrat, diese als Kubus

落体以时间为根，路程取平方。天体运动则使周期的平方与距离的立方成比。黑格尔在下一页分说了测得经验数、将数立为法则、从质的规定证明法则这几步。

### 1632

推论　[`twoLaws`](../../PhilosophyLean/HegelLogicSystem.lean#L5059)

设落体路程为常数乘时间平方，天体距离的立方为 b 倍周期的平方。前者时间乘 k 时，路程乘 k²。后者周期乘 k³、距离乘 k²，仍合原式。正周期、正距离时，立方同平方之比为正，即 b。它等于倒比恰在 b 为一时。

~~~text
∀(s : ℕ → ℕ) (a, b, d, t, k : ℕ) . (∀(n : ℕ) . s(n) = a · (n · n)) ⟶ (d · d) · d = b · (t · t) ⟶ s(t · k) = s(t) · (k · k) ∧ ((d · (k · k)) · (d · (k · k))) · (d · (k · k)) = b · ((t · ((k · k) · k)) · (t · ((k · k) · k))) ∧ (0 < t ⟶ 0 < d ⟶ 0 < b ∧ sameRatio(⟨(d · d) · d, t · t⟩, ⟨b, 1⟩) ∧ (sameRatio(⟨(d · d) · d, t · t⟩, ⟨1, b⟩) ↔ b = 1))
~~~

**范围**　两条规律已当前提。黑格尔在这里要求从时间、空间及其关系的概念证明这些幂次，等式的换算只用到已经选定的幂次。

## 变动的两个数目与不变的单位

[GW 11，202–203 页](<https://hegel.idealismedition.com/text?work=gw-11#page-217>)

> die Einheiten, bestimmt gegen einander

时间依次计数，路程的数目则随时间的平方改变。单位之间的比例一直保留在这些不同的数目里。

### 1633

例证　[`countAndUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L5090)

取正的单位 u、v，两量记为 un² 和 vn。正 n 时，第一量同第二量平方之比为 u 比 v²。两次计数所得普通比相等恰须计数相同。从一次到两次，第一量没有仅仅加倍。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ 0 < v ⟶ (∀(n : ℕ) . 0 < n ⟶ sameRatio(⟨π₁(pairOfMeasures(u, v, n)), π₂(pairOfMeasures(u, v, n)) ^ 2⟩, ⟨u, v · v⟩)) ∧ (∀(m, n : ℕ) . 0 < m ⟶ 0 < n ⟶ (sameRatio(pairOfMeasures(u, v, m), pairOfMeasures(u, v, n)) ↔ m = n)) ∧ π₁(pairOfMeasures(u, v, 2)) ≠ π₁(pairOfMeasures(u, v, 1)) · 2
~~~

**范围**　单位值固定。取平方落在整个第二量上，也就包括它的单位。末一项只写出与两倍不等。

## 一个时间单位所对应的空间

[GW 11，202–203 页](<https://hegel.idealismedition.com/text?work=gw-11#page-217>)

> einer Zeiteinheit entspricht

最初这一段路程，此后仍拿来作路程的单位。究竟有多少个这样的单位，须按运动的规律来取。

### 1634

例证　[`oneTimeUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L5115)

计数为一时，二量恰为各一单位。计数超过一，按平方计的路程就严格大于按第一单位匀速累加的路程。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ pairOfMeasures(u, v, 1) = ⟨measured(u, 1), measured(v, 1)⟩ ∧ (∀(n : ℕ) . 1 < n ⟶ measured(u, n) < π₁(pairOfMeasures(u, v, n)))
~~~

**范围**　把路程单位取为正数。这个不等式只比较路程，不用时间单位为正。

## 数目变动时单位留在直接比中

[GW 11，203–204 页](<https://hegel.idealismedition.com/text?work=gw-11#page-217>)

> die Einheiten

第一时间单位所对应的路程仍作第二、第三等时段的计量单位。每段的路程有多少个这样的单位，要按计数平方的变化来定。

### 1635

推论　[`unitPersistsThroughTheSeries`](../../PhilosophyLean/HegelLogicSystem.lean#L5125)

路程按平方计，时间按一次计。每加一个时间单位 v，就添上二倍原计数加一那么多个路程单位 u。

~~~text
∀(u, v, n : ℕ) . π₁(pairOfMeasures(u,v,n+1)) = π₁(pairOfMeasures(u,v,n)) + measured(u,2 · n + 1) ∧ π₂(pairOfMeasures(u,v,n+1)) = π₂(pairOfMeasures(u,v,n)) + v
~~~

**范围**　每段路程的单位仍是 u，各段所含单位数则成奇数列。

## 比重与混合后的体积

[GW 11，206–207、214–215 页](<https://hegel.idealismedition.com/text?work=gw-11#page-229>)

> nicht von gleicher Größe mit der Summe des Volumens

比重先是物体自身的重量和体积之比。黑格尔说即使互不起化学反应的液体相混，混合后的体积也会不同于原来两体积之和。

### 1636

例证　[`combinedWeight`](../../PhilosophyLean/HegelLogicSystem.lean#L5576)

两物各取正体积，单位体积的重量一小一大。两项重量与两项体积各自相加，算出的比重严格居中。合重不变，另取一个正的总体积，比重仍同原来算出的相等，恰在总体积等于两体积之和时。

~~~text
∀(a, b, u, v : ℕ) . a < b ⟶ 0 < u ⟶ 0 < v ⟶ ([w : ℕ ≔ a · u + b · v] sameRatio(⟨a · u, u⟩, ⟨a, 1⟩) ∧ sameRatio(⟨b · v, v⟩, ⟨b, 1⟩) ∧ below(⟨a, 1⟩, ⟨w, u + v⟩) ∧ below(⟨w, u + v⟩, ⟨b, 1⟩) ∧ (∀(d : ℕ) . 0 < d ⟶ (sameRatio(⟨w, d⟩, ⟨w, u + v⟩) ↔ d = u + v)))
~~~

**范围**　把体积之和取作比较的基数。原文正说混合后的实测体积会与它不同。

## 合重不变，体积相异

[GW 11，214–215 页](<https://hegel.idealismedition.com/text?work=gw-11#page-229>)

> eine Verhältnißzahl, die verrückbar

以相加的体积先算出比重。再看混合物，若总体积比相加得的小，比重就会比先前算得的大。反向变化亦然。

### 1637

推论　[`densityOfTheMixture`](../../PhilosophyLean/HegelLogicSystem.lean#L5593)

合重 w 为正且保持不变，混合后体积 d 小于两体积之和等价于比重较高，大于两体积之和等价于比重较低。只要体积不同，比重就不同。

~~~text
∀(w, u, v, d : ℕ) . 0 < w ⟶ 0 < u ⟶ 0 < v ⟶ 0 < d ⟶ (d < u+v ↔ below(⟨w,u+v⟩,⟨w,d⟩)) ∧ (u+v < d ↔ below(⟨w,d⟩,⟨w,u+v⟩)) ∧ (d ≠ u+v ⟶ ¬sameRatio(⟨w,d⟩,⟨w,u+v⟩))
~~~

**范围**　原文写体积有别。大小两种方向是以同一合重所作的推算。

## 以同一物作单位的中和数列

[GW 11，207–208、212–213 页](<https://hegel.idealismedition.com/text?work=gw-11#page-222>)

> eine Reihe von specifischem Verhalten zu andern

同一种酸可以分别同几种碱中和。以这种酸为单位，另一边的数目随与之结合的碱而异。每一个数都要连同相应的中和关系来看。

### 1638

推论　[`oneSubstanceAndItsSeries`](../../PhilosophyLean/HegelLogicSystem.lean#L5605)

一单位的酸与各碱各有一个恰好中和的量，若数列中两项不同，便有两种不同的碱分别同这份单位的酸中和。没有一个量可通用于全列。

~~~text
∀(B : 𝒰) (neutral : B → ℕ → Prop) (amount : B → ℕ) . (∀(b : B) . neutral(b,amount(b))) ⟶ (∀(b : B) (m, n : ℕ) . neutral(b,m) ⟶ neutral(b,n) ⟶ m = n) ⟶ (∃(b, c : B) . amount(b) ≠ amount(c)) ⟶ (∃(b, c : B) . b ≠ c ∧ neutral(b,amount(b)) ∧ neutral(c,amount(c))) ∧ ¬(∃(n : ℕ) . ∀(b : B) . neutral(b,n))
~~~

**范围**　沿用黑格尔所说的多种中和及有别的比数。量的唯一性限定在一种酸和与它结合的一种碱之间。

## 两列数的共同单位

[GW 11，208–209、213 页](<https://hegel.idealismedition.com/text?work=gw-11#page-222>)

> ihre gemeinschaftliche Einheit

要拿两种酸互比，把它们各自同一列碱的中和量列出。若这一列内部各项的比对两种酸都一样，这列数就成了它们的共同单位。碱对酸亦然。

### 1639

推论　[`referenceSeries`](../../PhilosophyLean/HegelLogicSystem.lean#L5664)

正数表任定一行一列为参照。凡与这行这列配成的交叉都满足交换条件，等价于列间之比处处与行无关，也等价于每格与参照格之积等于另两角的积。行列互换仍有共同比。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) . (∀(i : A) (j : B) . 0 < t(i, j)) ⟶ (∀(a : A) (b : B) . ((∀(i : A) (j : B) . exchangeAt(t, i, a, j, b)) ↔ commonSeries(t)) ∧ (commonSeries(t) ⟶ commonSeries(λ(j : B) (i : A) . t(i, j))) ∧ (commonSeries(t) ↔ (∀(i : A) (j : B) . t(i, j) · t(a, b) = t(a, j) · t(i, b))))
~~~

**范围**　这里每格记中和一单位碱所需的酸量。若改记一单位酸所需的碱量，就要两处同取倒比。交换条件见下文第 1642 项。

**相关校读证明**　[WdL.twoLists](../companion/WdL.md#s27) · [WdL.entriesDiffer](../companion/WdL.md#s29) · [WdL.columnRatio](../companion/WdL.md#s30) · [WdL.sameCheckDistinctReadings](../companion/WdL.md#s31)

## 一方的中和数就是另一方的比较数

[GW 11，208–209 页](<https://hegel.idealismedition.com/text?work=gw-11#page-223>)

> die Vergleichungszahlen jener

以同一种碱作单位可比较两种酸的用量。有了共同的比例数列，换另一种碱，两个数值可以都变，比较所得的比却不变。

### 1640

推论　[`compareRows`](../../PhilosophyLean/HegelLogicSystem.lean#L5689)

正数表有共同的列间比。指定一列，两行在这一列相等或前者较小，分别等价于所有列都如此。两行数值之比也不随列改变。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) . (∀(i : A) (j : B) . 0 < t(i, j)) ⟶ commonSeries(t) ⟶ (∀(i, k : A) (b : B) . (t(i, b) = t(k, b) ↔ (∀(j : B) . t(i, j) = t(k, j))) ∧ (t(i, b) < t(k, b) ↔ (∀(j : B) . t(i, j) < t(k, j))) ∧ (∀(j, l : B) . sameRatio(⟨t(i, j), t(k, j)⟩, ⟨t(i, l), t(k, l)⟩)))
~~~

**范围**　两行都以同一种碱为单位，且每格都是正数。由一个比较数的等或不等推广到各列，用到了共同的比。

## 选择亲和性所要求的量

[GW 11，210–211、213 页](<https://hegel.idealismedition.com/text?work=gw-11#page-227>)

> auch in dem Quantum vorhanden ist

黑格尔说明选择亲和性时说，较强的酸若已有足量能使这份碱饱和，它就独自同碱化合。这里要一并看亲和性与足量两个规定。

### 1641

推论　[`strongerAcidAndSufficientAmount`](../../PhilosophyLean/HegelLogicSystem.lean#L5708)

依照这里转述的选择亲和性说法，较强的酸足量时它起作用，较弱的酸不发生作用。仍照此说法，若较弱者起了作用，就能推出较强者未足量。

~~~text
∀(A : 𝒰) (closer : A → A → Prop) (available, needed : A → ℕ) (acts, excluded : A → Prop) . (∀(a, b : A) . closer(a,b) ⟶ needed(a) ≤ available(a) ⟶ acts(a) ∧ excluded(b)) ⟶ (∀(b : A) . excluded(b) ⟶ ¬acts(b)) ⟶ (∀(a, b : A) . closer(a,b) ⟶ (needed(a) ≤ available(a) ⟶ acts(a) ∧ ¬acts(b)) ∧ (acts(b) ⟶ available(a) < needed(a)))
~~~

**范围**　足量以使眼前这一份碱饱和为准。下一页贝托莱的解释会改变排他这一条件。

## 中性溶液混合而发生分离时

[GW 11，213 页](<https://hegel.idealismedition.com/text?work=gw-11#page-227>)

> und dadurch eine Scheidung entsteht

黑格尔转述里希特和居伊通所发现的规律，两种中性溶液混合，若由此发生分离，产物也中性。他随即推到两种碱同不同酸中和所需数量之比保持不变。

### 1642

概念与条件　[`exchangeTest`](../../PhilosophyLean/HegelLogicSystem.lean#L5629)

各格为正。任取两行两列和两份正的碱量，若第一行原有的酸恰能中和另一份碱，第二行原有的酸也恰能中和第一份。这个全称条件等价于列间之比与行无关。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) . (∀(i : A) (j : B) . 0 < t(i, j)) ⟶ ((∀(i, k : A) (j, l : B) . exchangeAt(t, i, k, j, l)) ↔ commonSeries(t))
~~~

**范围**　形式化假定两份酸碱可以全数交叉换配，把条件遍及每一组行列和用量。原文有「发生分离」的条件，适用范围另见下一项。

**相关校读证明**　[WdL.propagateRatio](../companion/WdL.md#s21) · [WdL.linkedTests](../companion/WdL.md#s22) · [WdL.oneBalance](../companion/WdL.md#s24) · [WdL.fourthEntry](../companion/WdL.md#s28)

## 由发生分离的一组用量推出比例

[GW 11，213 页](<https://hegel.idealismedition.com/text?work=gw-11#page-227>)

> die Produkte gleichfalls neutral sind

从一组实际发生分离的中性溶液出发。若两份原料各自全数换配，两种产物又都中性，分别写出两个等式，消去两份用量，就得到这一组的比例。

### 1643

概念与条件　[`separationAndBothProducts`](../../PhilosophyLean/HegelLogicSystem.lean#L5647)

若每次发生分离都有完全换配下的两条中和等式，对指定的两种酸与两种碱，只要有一组正用量实际发生这样的分离，这一组对应的交叉积就相等。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) (separates : A → A → B → B → ℕ → ℕ → Prop) . (∀(i, k : A) (j, l : B) (u, v : ℕ) . separates(i,k,j,l,u,v) ⟶ t(i,j) · u = t(i,l) · v ∧ t(k,l) · v = t(k,j) · u) ⟶ (∀(i, k : A) (j, l : B) . (∃(u, v : ℕ) . 0 < u ∧ 0 < v ∧ separates(i,k,j,l,u,v)) ⟶ sameRatio(⟨t(i,j), t(i,l)⟩,⟨t(k,j), t(k,l)⟩))
~~~

**范围**　用两式解释中性产物还加了完全换配的条件。要推到全表，另须相应各组都有实例，或能经由已经比较过的各组相连。

**相关校读证明**　[WdL.exactlyEnough](../companion/WdL.md#s23) · [WdL.spanningChains](../companion/WdL.md#s25) · [WdL.commonSeriesThroughActualSeparations](../companion/WdL.md#s26)

## 贝托莱论可用量和饱和能力

[GW 11，213–214 页](<https://hegel.idealismedition.com/text?work=gw-11#page-228>)

> ihrer vorhandenen Menge und ihrer Sättigungsfähigkeit

贝托莱把两酸的可用量也计入效力之比。设每一方都以量乘饱和能力来计效力，便可以写出两种能力和两种用量互相补偿的关系。

### 1644

概念与条件　[`massAndSaturatingPower`](../../PhilosophyLean/HegelLogicSystem.lean#L5720)

两种能力 a、b 和用量 x、y 均为正，效力 ax、by 也为正。两者相等，恰在 a 比 b 等于 y 比 x。前者效力较大，恰在能力之比大于用量的倒比。两者效力相等时，能力大的用量较小。

~~~text
∀(a, b, x, y : ℕ) . 0 < a ⟶ 0 < b ⟶ 0 < x ⟶ 0 < y ⟶ proper(⟨a · x,b · y⟩) ∧ (a · x = b · y ↔ sameRatio(⟨a,b⟩,⟨y,x⟩)) ∧ (b · y < a · x ↔ below(⟨y,x⟩,⟨a,b⟩)) ∧ (b < a ⟶ a · x = b · y ⟶ x < y)
~~~

**范围**　依照贝托莱的说法，把合成的比写成能力之比与用量之比相乘。还得排除下文所说的阻碍。

## 温度可使妨碍共同作用的条件失效

[GW 11，214 页](<https://hegel.idealismedition.com/text?work=gw-11#page-228>)

> die Temperatur in ihrer Wirkung aufgehoben werden können

有的盐不溶于水，或凝聚力起作用，会出现一种酸把另一种酸排除的情形。黑格尔转述贝托莱说，这类条件的作用还可能因温度等情况消除。

### 1645

推论　[`removalOfTheObstacle`](../../PhilosophyLean/HegelLogicSystem.lean#L5738)

固定这两种酸和用量。若阻碍有效时较弱的酸不起作用，阻碍消除它就能起作用，那么前有阻碍、后已消除时，较弱者先不起作用而后起作用。两种情形有别，排除也就不能通用于一切情形。

~~~text
∀(C : 𝒰) (obstructs, weakerActs : C → Prop) (before, after : C) . (∀(c : C) . obstructs(c) ⟶ ¬weakerActs(c)) ⟶ (∀(c : C) . ¬obstructs(c) ⟶ weakerActs(c)) ⟶ obstructs(before) ⟶ ¬obstructs(after) ⟶ ¬weakerActs(before) ∧ weakerActs(after) ∧ before ≠ after ∧ ¬(∀(c : C) . ¬weakerActs(c))
~~~

**范围**　无阻碍须理解为相关阻碍都已消除。温度只是黑格尔举的一种可能因素。

## 一物容许量变而不失其质的幅度

[GW 11，216–217 页](<https://hegel.idealismedition.com/text?work=gw-11#page-230>)

> Es hat eine Weite

外来情形可以改变事物的量，它在一定幅度内保持原质。到一个点，量的关系成了另一种度，就有了新的质。先在有限多项记载上看原质的失去。

### 1646

概念与条件　[`aKnot`](../../PhilosophyLean/HegelLogicSystem.lean#L328)

逐项可判定的性状在零处成立，在第 n 处不成立，就有小于 n 的 k，使 k 处仍有此性状，紧接的 k 加一处已无。

~~~text
∀(q : ℕ → Prop) (inst : DecidablePred(q)) . q(0) ⟶ (∀(n : ℕ) . ¬q(n) ⟶ (∃(k : ℕ) . k < n ∧ Knot(q, k)))
~~~

**范围**　有限次取样中必有这样一步。两次取样之间发生的过程和新质的内容另当别论。

## 原质持续到第一次失去

[GW 11，216–217 页](<https://hegel.idealismedition.com/text?work=gw-11#page-230>)

> innerhalb deren es gegen diese Veränderung gleichgültig bleibt

从起初保持原质的那段变化说起，到第一次失去为止。这个幅度只取相继记录的开头一段。

### 1647

概念与条件　[`firstDepartureFromARange`](../../PhilosophyLean/HegelLogicSystem.lean#L5750)

每项可判定，原质在零处有而在第 n 项已无。则存在小于 n 的 k，从零到 k 各项都有原质，下一项已无，而且任何从有到无的相邻变化都不会比这一步更早。

~~~text
∀(q : ℕ → Prop) (_inst : DecidablePred(q)) (n : ℕ) . q(0) ⟶ ¬q(n) ⟶ (∃(k : ℕ) . k < n ∧ (∀(i : ℕ) . i ≤ k ⟶ q(i)) ∧ Knot(q,k) ∧ (∀(j : ℕ) . Knot(q,j) ⟶ k ≤ j))
~~~

**范围**　只求第一段的终点。后面可以再有别的变化。

## 渐次接近与质的更改

[GW 11，217 页](<https://hegel.idealismedition.com/text?work=gw-11#page-231>)

> das dem folgenden unendlich nahe ist

按多少来比，可以越来越近。黑格尔仍说在节点前极近的量的关系还是另一现实。分数可以示范这里的接近。

### 1648

例证　[`closeToBoundary`](../../PhilosophyLean/HegelLogicSystem.lean#L5775)

任给正分数界，可在一的两侧取 n/(n+1)、(n+2)/(n+1)，使二者间距小于此界。任一小于一的正分数与一之间还可插入正分数。

~~~text
(∀(e : ℕ × ℕ) . proper(e) ⟶ (∃(n : ℕ) . 0 < n ∧ below(⟨n, n + 1⟩, ⟨1, 1⟩) ∧ below(⟨1, 1⟩, ⟨n + 2, n + 1⟩) ∧ below(⟨2, n + 1⟩, e))) ∧ (∀(x : ℕ × ℕ) . proper(x) ⟶ below(x, ⟨1, 1⟩) ⟶ (∃(z : ℕ × ℕ) . proper(z) ∧ below(x, z) ∧ below(z, ⟨1, 1⟩)))
~~~

**范围**　把界取作一，以正分数说明可无限接近。这个计算没有给出两侧各有什么质。

## 等步加一时出现倍数和幂的关系

[GW 11，217–218 页](<https://hegel.idealismedition.com/text?work=gw-11#page-232>)

> oder Potenz oder Wurzel zu seyn

自然数与相邻数相差一。此外，一个数还可与隔了好几项的另一个数有倍数、幂或根的关系。平方数的间隔正可说明后一点。

### 1649

例证　[`squareGaps`](../../PhilosophyLean/HegelLogicSystem.lean#L5795)

从 n² 到下一平方增加 2n+1，严格在两数之间的自然数都不是平方。还有二的倍数无法写成平方。

~~~text
∀(n : ℕ) . (n + 1) ^ 2 = (n ^ 2 + 2 · n) + 1 ∧ (∀(i : ℕ) . n ^ 2 < i ⟶ i < (n + 1) ^ 2 ⟶ ¬(∃(r : ℕ) . i = r ^ 2)) ∧ (∃(i : ℕ) . (∃(k : ℕ) . i = 2 · k) ∧ ¬(∃(r : ℕ) . i = r ^ 2))
~~~

**范围**　倍数和幂都是原文举出的特定关系。选取平方列和二的倍数作例。

## 铅的氧化物与一定的配比

[GW 11，218 页](<https://hegel.idealismedition.com/text?work=gw-11#page-232>)

> die Bleyoxide

黑格尔说，铅在一定氧化比例才生成颜色等性质各异的产物。落在相邻两种比例之间，按这个例子的说法，便没有这样一种特定化合物。

### 1650

概念与条件　[`productsAtDefiniteProportions`](../../PhilosophyLean/HegelLogicSystem.lean#L5809)

两种产物各在自己的特定比例生成，且两比例一小一大，则二者有别，不能在对方的比例生成。若本组产物的特定比例都不落在两者之间，中间各处就没有本组的产物生成。

~~~text
∀(P : 𝒰) (forms : P → ℕ → Prop) (ratio : P → ℕ) (a, b : P) . (∀(p : P) (n : ℕ) . forms(p,n) ⟶ n = ratio(p)) ⟶ forms(a,ratio(a)) ⟶ forms(b,ratio(b)) ⟶ ratio(a) < ratio(b) ⟶ (∀(p : P) . ratio(p) ≤ ratio(a) ∨ ratio(b) ≤ ratio(p)) ⟶ a ≠ b ∧ forms(a,ratio(a)) ∧ ¬forms(b,ratio(a)) ∧ forms(b,ratio(b)) ∧ ¬forms(a,ratio(b)) ∧ (∀(n : ℕ) . ratio(a) < n ⟶ n < ratio(b) ⟶ ¬(∃(p : P) . forms(p,n)))
~~~

**范围**　比例只按次序编号。各产物限于固定比例，取自黑格尔对这一组化合物的叙述。

## 冰点时静置的水与轻微震动

[GW 11，219 页](<https://hegel.idealismedition.com/text?work=gw-11#page-233>)

> eine geringe Erschütterung

黑格尔说水已冷到冰点，静置着仍完全流动，轻微震动便使它凝固。他用这个经过说明从流动转为坚硬的那一步。

### 1651

概念与条件　[`waterAtTheIcePoint`](../../PhilosophyLean/HegelLogicSystem.lean#L5826)

给定例中这样一个状态，若静置的水已到冰点仍完全流动，稍受震动就变硬，且硬与完全流动不相容，便有先流动而未硬、后变硬而不再完全流动的两个不同状态。

~~~text
∀(S : 𝒰) (atIcePoint, still, liquid, hard : S → Prop) (jar : S → S) . (∀(s : S) . atIcePoint(s) ⟶ still(s) ⟶ liquid(s)) ⟶ (∀(s : S) . atIcePoint(s) ⟶ still(s) ⟶ liquid(s) ⟶ hard(jar(s))) ⟶ (∀(s : S) . hard(s) ⟶ ¬liquid(s)) ⟶ (∀(s : S) . atIcePoint(s) ⟶ still(s) ⟶ liquid(s) ∧ ¬hard(s) ∧ hard(jar(s)) ∧ ¬liquid(jar(s)) ∧ s ≠ jar(s))
~~~

**范围**　只规定这一次震动前后的情形，未另设震动后的温度，也不推广为水在所有条件下的规律。

## 尚小而未觉察的东西已经在那里

[GW 11，219 页](<https://hegel.idealismedition.com/text?work=gw-11#page-233>)

> nur wegen seiner Kleinheit noch nicht wahrnehmbar

把发生说成原已实有的东西由小变大，起先小到觉察不出，后来才觉察得到，发生本身就从这种说明中消失了。黑格尔在这里把自在地包含着与已有定在分开。

### 1652

概念与条件　[`smallAlreadyExistingAndComingToBe`](../../PhilosophyLean/HegelLogicSystem.lean#L5839)

若先前小到觉察不到的东西已有定在，后来觉察得到的东西也有定在，前后便是从不可觉察到可觉察。两时都有定在，说不出从尚无定在到有定在。

~~~text
∀(S : 𝒰) (existsThere, perceptible, tooSmall : S → Prop) (before, after : S) . (∀(s : S) . tooSmall(s) ⟶ existsThere(s) ∧ ¬perceptible(s)) ⟶ (∀(s : S) . perceptible(s) ⟶ existsThere(s)) ⟶ tooSmall(before) ⟶ perceptible(after) ⟶ (¬perceptible(before) ∧ perceptible(after)) ∧ (existsThere(before) ∧ existsThere(after)) ∧ ¬(¬existsThere(before) ∧ existsThere(after))
~~~

**范围**　推论的关键是把「太小」解释为已有定在。黑格尔另说的自在地包含在先前之物中，没有这个前提。

## 同一政制下国家规模的扩大

[GW 11，219–220 页](<https://hegel.idealismedition.com/text?work=gw-11#page-234>)

> unter derselben Verfassung

其余情形取作相同，国家的地域、人口扩大到一定程度，原使它强盛的政制仍在，国家却会失去维系。黑格尔把这个例子接在出生、死亡和水的变化之后。

### 1653

概念与条件　[`sameConstitutionAtAnotherExtent`](../../PhilosophyLean/HegelLogicSystem.lean#L340)

其余情形相同，若在原政制下超出国家规模的度会瓦解，而瓦解与强盛不相容，那么强盛之时还没有越出这个度。后来在同一政制下扩大到越出此度，国家便瓦解，强盛不再，前后两种情形有别。

~~~text
∀(S, C : 𝒰) (constitution : S → C) (beyond, strong, disintegrates : S → Prop) (earlier, enlarged : S) . (∀(s : S) . constitution(s) = constitution(earlier) ⟶ beyond(s) ⟶ disintegrates(s)) ⟶ (∀(s : S) . disintegrates(s) ⟶ ¬strong(s)) ⟶ strong(earlier) ⟶ constitution(enlarged) = constitution(earlier) ⟶ beyond(enlarged) ⟶ ¬beyond(earlier) ∧ disintegrates(enlarged) ∧ ¬strong(enlarged) ∧ earlier ≠ enlarged
~~~

**范围**　以黑格尔的政治例子为条件。这里没有设定人口或地域的具体界值，也不比较政制的优劣。

## 度转入无度，量的关系又取得规定

[GW 11，217、220 页](<https://hegel.idealismedition.com/text?work=gw-11#page-234>)

> das maaßlose quantitative Verhältniß selbst wieder zu einem specifischen wird

越出此度，先见到量的关系。它又成为规定着质的关系。就这种越出与复得一再相续而言，黑格尔先称之为坏的无限。

### 1654

概念与条件　[`renewedMeasureAfterTheMeasureless`](../../PhilosophyLean/HegelLogicSystem.lean#L5851)

开头已有特定的度。若每个这样的关系后来都转入单纯量的关系，后者又总会取得特定的度，那么任给一个序号，从它或更后的某处还可依次遇到度、无度和再成的度。

~~~text
∀(specific : ℕ → Prop) . specific(0) ⟶ (∀(i : ℕ) . specific(i) ⟶ (∃(j : ℕ) . i < j ∧ ¬specific(j))) ⟶ (∀(j : ℕ) . ¬specific(j) ⟶ (∃(k : ℕ) . j < k ∧ specific(k))) ⟶ (∀(n : ℕ) . ∃(i, j, k : ℕ) . n ≤ i ∧ specific(i) ∧ i < j ∧ ¬specific(j) ∧ j < k ∧ specific(k))
~~~

**范围**　序号只记先后。这一项取原文先说的坏的无限。下文还要否定这种量的进展本身。

## 无度也消去它自己

[GW 11，220–222 页](<https://hegel.idealismedition.com/text?work=gw-11#page-235>)

> Keins von beyden ist also absolutes Bestimmtseyn

度转入量的关系而失去特性。可这单纯量的关系本身又成为特定的度。黑格尔说双方都还不是绝对的规定。

### 1655

概念与条件　[`neitherSideSubsistsByItself`](../../PhilosophyLean/HegelLogicSystem.lean#L5871)

特定的度转入单纯量的关系，单纯量的关系又成为特定的度。若孤立取一项作绝对规定就不能再过渡到有别的一项，这两项便都不能单独作绝对规定。

~~~text
∀(D : 𝒰) (specific, merelyQuantitative, absolute : D → Prop) (passes : D → D → Prop) . (∀(x : D) . specific(x) ⟶ ¬merelyQuantitative(x)) ⟶ (∀(x : D) . specific(x) ⟶ (∃(y : D) . passes(x,y) ∧ merelyQuantitative(y))) ⟶ (∀(x : D) . merelyQuantitative(x) ⟶ (∃(y : D) . passes(x,y) ∧ specific(y))) ⟶ (∀(x, y : D) . absolute(x) ⟶ passes(x,y) ⟶ x = y) ⟶ (∀(x : D) . (specific(x) ∨ merelyQuantitative(x)) ⟶ ¬absolute(x))
~~~

**范围**　特定与「仅仅是量」在这段过渡中相区别。下文要说的绝对统一，不能原样归给其中某项。

## 先前独立的度降为状态

[GW 11，222–223 页](<https://hegel.idealismedition.com/text?work=gw-11#page-236>)

> die Veränderung ist nur Aenderung eines Zustandes

质与量各在向对方的过渡中与自己相合。这样看，改变的便是状态，经历这番变化的东西自在地还是同一的。

### 1656

概念与条件　[`whatChangesIsAState`](../../PhilosophyLean/HegelLogicSystem.lean#L5886)

若过渡时经历变化的东西同一，原来的一种质却失去了，便有了同一承受者的两种不同状态。这种原来的质并不见于它的所有状态。

~~~text
∀(S, X : 𝒰) (bearer : S → X) (transition : S → S → Prop) (quality : S → Prop) . (∀(a, b : S) . transition(a,b) ⟶ bearer(a) = bearer(b)) ⟶ (∀(a, b : S) . transition(a,b) ⟶ quality(a) ⟶ ¬quality(b) ⟶ a ≠ b ∧ (∃(x : X) . bearer(a) = x ∧ bearer(b) = x) ∧ ¬(∀(s : S) . bearer(s) = bearer(a) ⟶ quality(s)))
~~~

**范围**　黑格尔由相互过渡说到同一性。这里把这一步作为前提，区分状态与处于该状态的东西。

## 无差别还把差别留在对面

[GW 11，224–225 页](<https://hegel.idealismedition.com/text?work=gw-11#page-238>)

> noch nicht die für-sich-seyende Selbstständigkeit

无差别从质与量的运动中得出，却还将这运动留在背后。两者的差别仍同它相对，这个统一本身还缺少否定性。

### 1657

推论　[`indifferenceStillHasTheDifferenceOverAgainstIt`](../../PhilosophyLean/HegelLogicSystem.lean#L5897)

无差别若还把差别留在自己对面，就缺少绝对独立性所要求的内在否定性。于是这种无差别仍有与它相对的差别，尚未达到绝对独立性。

~~~text
∀(U : 𝒰) (indifferent, differenceOutside, containsNegativity, absolute : U → Prop) . (∀(x : U) . indifferent(x) ⟶ differenceOutside(x)) ⟶ (∀(x : U) . differenceOutside(x) ⟶ ¬containsNegativity(x)) ⟶ (∀(x : U) . absolute(x) ⟶ containsNegativity(x)) ⟶ (∀(x : U) . indifferent(x) ⟶ differenceOutside(x) ∧ ¬absolute(x))
~~~

**范围**　限于这一节开始时的无差别。把双方重新作为它自身的环节，正要改变这里的规定。

## 双方只及对方所及

[GW 11，226–228 页](<https://hegel.idealismedition.com/text?work=gw-11#page-241>)

> so reicht jede nur so weit, als die andere

一方若比另一方多，多出来的部分在另一方就没有与之相应的东西。若双方就其质而言仅在彼此关系中才有意义，这种多出来的部分便无从成立。

### 1658

概念与条件　[`noExcessOutsideTheRelation`](../../PhilosophyLean/HegelLogicSystem.lean#L5907)

若任一方多出的部分都会失去与对方的关系，而双方都不能有这种余量，则两者等量。另有一对也等量且总和相同，前后两对就逐项相等。

~~~text
∀(a, b : ℕ) (outsideA, outsideB : Prop) . (b < a ⟶ outsideA) ⟶ (a < b ⟶ outsideB) ⟶ ¬outsideA ⟶ ¬outsideB ⟶ a = b ∧ (∀(c, d : ℕ) . c = d ⟶ a+b = c+d ⟶ a = c ∧ b = d)
~~~

**范围**　这里要把相互依存落实到每一部分，尤其落实到多出的那部分。原文在第 228 页借力的例子明说了这一步。

## 总数和两个因素的比例

[GW 11，226–227 页](<https://hegel.idealismedition.com/text?work=gw-11#page-241>)

> in demselben Verhältnisse zu- oder abnähme

就量看，全体先取作两因素之和。若还要求双方照同一比例增减，使彼此的比不变，这两项要求合用就把双方的数量都固定了。

### 1659

推论　[`sumAndProportion`](../../PhilosophyLean/HegelLogicSystem.lean#L5917)

两对数总和相同，第一对的第二项为正。两对交叉积相等，恰在对应两项都相等时。

~~~text
∀(a, b, c, d : ℕ) . 0 < b ⟶ a + b = c + d ⟶ (sameRatio(⟨a, b⟩, ⟨c, d⟩) ↔ a = c ∧ b = d)
~~~

**范围**　这里把同比例增减写成两项之比不变。交叉相乘只须有一项为正即可消去总和，不要求两处分母都非零。

## 一方占了优势后独取全体

[GW 11，227 页](<https://hegel.idealismedition.com/text?work=gw-11#page-241>)

> zum einzigen Selbstständigen macht

黑格尔另从一方已经较大说起。若这方取得的全来自另一方，较弱的一方又继续减少，强的一方将独得全体，原来作为因素的区别也就失效。

### 1660

概念与条件　[`predominanceAndAbsorption`](../../PhilosophyLean/HegelLogicSystem.lean#L5933)

两自然数之和不变，起初第一项较大。若第二项只要为正且居劣势就继续减小，那么至迟经过第二项初值那么多步，它便归零，第一项独得全和。在此之前第一项一直较大，每步一增一减。

~~~text
∀(a, b : ℕ → ℕ) . b(0) < a(0) ⟶ (∀(i : ℕ) . a(i)+b(i) = a(0)+b(0)) ⟶ (∀(i : ℕ) . b(i) < a(i) ⟶ 0 < b(i) ⟶ b(i+1) < b(i)) ⟶ (∃(k : ℕ) . k ≤ b(0) ∧ b(k) = 0 ∧ a(k) = a(0)+b(0) ∧ (∀(j : ℕ) . j < k ⟶ b(j) < a(j) ∧ b(j+1) < b(j) ∧ a(j) < a(j+1)))
~~~

**范围**　劣势方继续减小是另取的前提。有限步归零依靠自然数的下界和离散性。原文还说到加速减小，这里没有规定速度。

## 近日点附近的折返与假定的两种力

[GW 11，228–229 页](<https://hegel.idealismedition.com/text?work=gw-11#page-243>)

> eine fremde Kraft wäre

黑格尔转述一种两力消长的说明。若向心力占优后还照原样增加，离心力相应减少，它们原有的优势关系就不能倒过来。原书由此说到还得借助外来的力。

### 1661

概念与条件　[`reversalNearPerihelion`](../../PhilosophyLean/HegelLogicSystem.lean#L5964)

向心力起初占优。若在无外力而仍占优时它不减、离心力不增，那么到某一步它已不占优，就能推出此前有一步另有力介入。

~~~text
∀(inward, outward : ℕ → ℕ) (external : ℕ → Prop) (n : ℕ) . outward(0) < inward(0) ⟶ (∀(i : ℕ) . ¬external(i) ⟶ outward(i) < inward(i) ⟶ inward(i) ≤ inward(i+1) ∧ outward(i+1) ≤ outward(i)) ⟶ inward(n) ≤ outward(n) ⟶ (∃(j : ℕ) . j < n ∧ external(j))
~~~

**范围**　关键在无外力时原有消长方向会持续。按黑格尔所批评的说明把这个条件明列出来。椭圆轨道本身并没有从这里推出。

## 否定另一因素也取消自己作为因素的独立性

[GW 11，226–227、230 页](<https://hegel.idealismedition.com/text?work=gw-11#page-244>)

> Negation der eignen specifischen Selbstständigkeit

双方各自只在同对方的关系中是这个特定的因素。把另一方取消，胜出的一方虽占了全体，却也失去了凭对方成立的那一种独立性。

### 1662

推论　[`negationOfTheOtherFactor`](../../PhilosophyLean/HegelLogicSystem.lean#L5984)

若对立的两因素各凭对方才有其特定的独立性，这种依存又要求对方仍在，那么任一方消失都会使另一方失去这种独立性。

~~~text
∀(F : 𝒰) (opposed, depends : F → F → Prop) (remains, specific : F → Prop) . (∀(x, y : F) . opposed(x,y) ⟶ depends(x,y) ∧ depends(y,x)) ⟶ (∀(x, y : F) . depends(x,y) ⟶ specific(x) ⟶ remains(y)) ⟶ (∀(x, y : F) . opposed(x,y) ⟶ (¬remains(y) ⟶ ¬specific(x)) ∧ (¬remains(x) ⟶ ¬specific(y)))
~~~

**范围**　所失的是「作为与另一方相对的这个因素」的地位。第 227 页说取得全体的一方仍在，已经不再是原来的那个因素。

## 取消直接性何以成为否定之否定

[GW 11，230–231 页](<https://hegel.idealismedition.com/text?work=gw-11#page-245>)

> derselben als Negation

自在的独立性起初是直接的。直接性本身已有规定，是无差别的否定。因而取消这个最初的直接性，也就是把本已是否定的一项作为否定来取消。

### 1663

概念与条件　[`firstImmediacyAsANegation`](../../PhilosophyLean/HegelLogicSystem.lean#L5996)

若这里最初的直接性本身是规定，作为规定又是对无差别的否定，则结果所扬弃的东西可以指明为同一项，即既直接、又有规定、又是否定的这一项。

~~~text
∀(D : 𝒰) (immediate, determinate : D → Prop) (negationOf, sublates : D → D → Prop) (first, indifference, result : D) . (∀(x : D) . immediate(x) ⟶ determinate(x)) ⟶ (∀(x : D) . immediate(x) ⟶ determinate(x) ⟶ negationOf(x,indifference)) ⟶ immediate(first) ⟶ sublates(result,first) ⟶ (∃(x : D) . immediate(x) ∧ determinate(x) ∧ negationOf(x,indifference) ∧ sublates(result,x))
~~~

**范围**　把否定、扬弃分别写成规定之间的关系。只说明「否定之否定」中作为对象的那一否定由哪一项担任。

## 作为有自身的运动的回忆

[GW 11，231–232、241 页](<https://hegel.idealismedition.com/text?work=gw-11#page-257>)

> dieser Gang ist die Bewegung des Seyns selbst

《存在论》末句把回到自身的有称为本质。《本质论》开头又从认识说起，认识须从有出发才达到本质。黑格尔随即把这段行程归给有自身。

### 1664

概念与条件　[`theMovementOfBeingItself`](../../PhilosophyLean/HegelLogicSystem.lean#L6023)

若这里认识所走的路就是有回到自身的运动，而这一运动属于有，从有到本质，那么同一段从有到本质的行程既是认识的路又属于有。

~~~text
∀(M, D : 𝒰) (starts, endsAt, belongsTo : M → D → Prop) (returnIntoSelf, wayOfKnowing : M → Prop) (being, essence : D) . (∀(m : M) . returnIntoSelf(m) ⟶ starts(m,being) ∧ endsAt(m,essence)) ⟶ (∀(m : M) . returnIntoSelf(m) ⟶ belongsTo(m,being)) ⟶ (∃(m : M) . wayOfKnowing(m) ∧ returnIntoSelf(m)) ⟶ (∃(m : M) . wayOfKnowing(m) ∧ starts(m,being) ∧ endsAt(m,essence) ∧ belongsTo(m,being))
~~~

**范围**　同一运动的认定取自两卷的接合处。原文把本质称作无时间地过去了的有，这里的先后只取论证次序。

## 抽象只把规定从剩下的统一中拿走

[GW 11，241–242 页](<https://hegel.idealismedition.com/text?work=gw-11#page-259>)

> nur an einen andern Ort

从有抽去一切有限规定，留下无规定的统一。黑格尔说如此拿掉的规定仍作为有者同这个统一相对，只是相对于这个统一才被扬弃。

### 1665

推论　[`abstractionRemovesOnlyRelatively`](../../PhilosophyLean/HegelLogicSystem.lean#L6037)

把原有规定全从剩下的统一中拿掉，这个统一里便不再有原先的规定。若如此抽去仍让所抽去的规定作为有者存在，原先又确有规定，就有规定仍存在而不在这个统一里。

~~~text
∀(D : 𝒰) (given, removed, retainedInUnity, stillIs : D → Prop) . (∀(d : D) . given(d) ⟶ removed(d)) ⟶ (∀(d : D) . removed(d) ⟶ ¬retainedInUnity(d) ∧ stillIs(d)) ⟶ (∃(d : D) . given(d)) ⟶ ¬(∃(d : D) . given(d) ∧ retainedInUnity(d)) ∧ (∃(d : D) . given(d) ∧ stillIs(d) ∧ ¬retainedInUnity(d))
~~~

**范围**　「拿走」只表示相对这个统一而被取消。存在结论还用到起初确有规定。

## 抽象的产物仍是通过另一者而有

[GW 11，242 页](<https://hegel.idealismedition.com/text?work=gw-11#page-259>)

> nur Product, ein gemachtes

抽象把规定安放在外面，所余的本质却得凭这种外来的反思才能成立。那些还在它对面的有者，又正是它所对的另一方。

### 1666

概念与条件　[`anEssenceMadeByAbstraction`](../../PhilosophyLean/HegelLogicSystem.lean#L6009)

抽象后所余的本质若凭外来的抽象活动才有，又仅为对面的有者而有，那么依这两条限定，它既非自在也非自为。

~~~text
∀(X : 𝒰) (throughAnotherAlone, merelyForAnother, facesExternally : X → X → Prop) (inItself, forItself : X → Prop) (remainder, abstraction, other : X) . (∀(x, y : X) . throughAnotherAlone(x,y) ⟶ x ≠ y ⟶ ¬inItself(x)) ⟶ (∀(x, y : X) . facesExternally(x,y) ⟶ merelyForAnother(x,y)) ⟶ (∀(x, y : X) . merelyForAnother(x,y) ⟶ x ≠ y ⟶ ¬forItself(x)) ⟶ throughAnotherAlone(remainder,abstraction) ⟶ remainder ≠ abstraction ⟶ facesExternally(remainder,other) ⟶ remainder ≠ other ⟶ ¬inItself(remainder) ∧ merelyForAnother(remainder,other) ∧ ¬forItself(remainder)
~~~

**范围**　这里的「通过」与「为他」都取外在依赖的意义。黑格尔评说的是抽象所制成的本质。

## 本质把自在地包含的规定设定在自身内

[GW 11，242–243 页](<https://hegel.idealismedition.com/text?work=gw-11#page-260>)

> durch das Wesen selbst gesetzt

从有回到自身的本质，先自在地包含诸规定。它自己把这些规定区别开，规定也只在同本质的统一的关系中成立。这就是反思规定的来处。

### 1667

概念与条件　[`determinationsPositedByEssence`](../../PhilosophyLean/HegelLogicSystem.lean#L6050)

本质把自在地包含的规定区别开并加以设定，而这些规定只在同本质统一的关系中成立。于是起初自在地包含的规定经过这番区别而被设定，仍同本质的统一相关，不能离它而独立。

~~~text
∀(D : 𝒰) (implicit, distinguished, posited, relatedToUnity, independent : D → Prop) . (∀(d : D) . implicit(d) ⟶ distinguished(d)) ⟶ (∀(d : D) . distinguished(d) ⟶ posited(d)) ⟶ (∀(d : D) . posited(d) ⟶ relatedToUnity(d) ∧ ¬independent(d)) ⟶ (∀(d : D) . implicit(d) ⟶ posited(d) ∧ relatedToUnity(d) ∧ ¬independent(d))
~~~

**范围**　条件依论述展开的次序相接。起初自在地包含着，不等于起初便已明白设定。

## 在一定关系中区分本质的与非本质的

[GW 11，244–245 页](<https://hegel.idealismedition.com/text?work=gw-11#page-262>)

> derselbe Inhalt deswegen bald als wesentlich, bald als unwesentlich

若把本质也当作直接有者，就又回到两个定在彼此相对。一项何以算本质的，须待外加的考察方面而定。同一内容由此可时而算作本质的，时而算作非本质的。

### 1668

推论　[`essentialInAGivenRespect`](../../PhilosophyLean/HegelLogicSystem.lean#L6062)

同一内容在某一方面算本质的，在另一方面算非本质的。若同一方面不能兼有这两种判定，则这两方面有别，而且没有一个只取内容的谓词可在所有方面表达这种「本质的」。

~~~text
∀(C, R : 𝒰) (essential, inessential : C → R → Prop) . (∀(c : C) (r : R) . inessential(c,r) ⟶ ¬essential(c,r)) ⟶ (∃(c : C) (r, s : R) . essential(c,r) ∧ inessential(c,s)) ⟶ (∃(c : C) (r, s : R) . r ≠ s ∧ essential(c,r) ∧ ¬essential(c,s)) ∧ ¬(∃(p : C → Prop) . ∀(c : C) (r : R) . essential(c,r) ↔ p(c))
~~~

**范围**　同一内容有不同归属是本段的前提。结论只及于从定在外面作的这一划分。

## 怀疑论将原有的丰富内容移入假象

[GW 11，246–247 页](<https://hegel.idealismedition.com/text?work=gw-11#page-264>)

> nur aus dem Seyn in den Schein übersetzt worden

按黑格尔对怀疑论的叙述，怀疑论不肯说「它是」，却让世界的丰富内容全进入假象。给出什么内容，假象便有什么内容。规定彼此的直接区别也随之保留。

### 1669

概念与条件　[`scepticalSeemingRetainsItsContent`](../../PhilosophyLean/HegelLogicSystem.lean#L6077)

假象若接受所给的一切规定，又是直接就有它们，原来所给内容里互为他者的两项，便仍以这种区别直接同在假象之内。

~~~text
∀(D : 𝒰) (given, inSeeming, immediatelyThere : D → Prop) (other : D → D → Prop) . (∀(x : D) . given(x) ⟶ inSeeming(x)) ⟶ (∀(x : D) . inSeeming(x) ⟶ immediatelyThere(x)) ⟶ (∃(x, y : D) . given(x) ∧ given(y) ∧ other(x,y)) ⟶ (∃(x, y : D) . inSeeming(x) ∧ inSeeming(y) ∧ immediatelyThere(x) ∧ immediatelyThere(y) ∧ other(x,y))
~~~

**范围**　依黑格尔对怀疑论的叙述，用同一批规定表示移入假象的内容。「不肯说它是」没有写成断定它不存在。

## 假象用以区别自身的规定也是本质的规定

[GW 11，247–248 页](<https://hegel.idealismedition.com/text?work=gw-11#page-265>)

> die Momente des Wesens selbst

有已经整个回到本质。还待说明的是假象的两个环节。它的虚无性即本质自身的否定性，它的直接性则是本质同自身相等的直接性。

### 1670

推论　[`theTwoMomentsOfSeeming`](../../PhilosophyLean/HegelLogicSystem.lean#L6090)

若假象的环节尽于虚无性和反思的直接性，前者即本质的否定性，后者即本质的自身相等，那么假象的每一环节都是本质自身的规定。

~~~text
∀(D : 𝒰) (momentOfSeeming, ofEssence : D → Prop) (nullity, immediacy, negativity, equalityWithSelf : D) . (∀(d : D) . momentOfSeeming(d) ⟶ d = nullity ∨ d = immediacy) ⟶ nullity = negativity ⟶ immediacy = equalityWithSelf ⟶ ofEssence(negativity) ⟶ ofEssence(equalityWithSelf) ⟶ (∀(d : D) . momentOfSeeming(d) ⟶ ofEssence(d))
~~~

**范围**　两个等同各取自原文。论域中的项是规定，直接性在这里已是经过中介的直接性。

## 反思在返回中才预设它从之返回的直接者

[GW 11，249–252 页](<https://hegel.idealismedition.com/text?work=gw-11#page-269>)

> die Voraussetzung der Rückkehr in sich

反思像是已经找到了一个直接者，从那里返回。但直接者作为出发处的地位，正是这番返回自己给它的。设定在自身内扬弃设定，成为预设。

### 1671

概念与条件　[`positingThatPresupposes`](../../PhilosophyLean/HegelLogicSystem.lean#L6102)

反思在返回中设定它从之返回的直接者，又扬弃自己的设定。若这在设定中扬弃设定就是预设，那么反思所预设的这个直接者也正由它设定。

~~~text
∀(M, D : 𝒰) (returnsFrom, posits, suspendsItsPositing, presupposes : M → D → Prop) . (∀(m : M) (d : D) . returnsFrom(m,d) ⟶ posits(m,d)) ⟶ (∀(m : M) (d : D) . returnsFrom(m,d) ⟶ suspendsItsPositing(m,d)) ⟶ (∀(m : M) (d : D) . posits(m,d) ⟶ suspendsItsPositing(m,d) ⟶ presupposes(m,d)) ⟶ (∀(m : M) (d : D) . returnsFrom(m,d) ⟶ presupposes(m,d) ∧ posits(m,d))
~~~

**范围**　「扬弃其设定」另作一个关系写出。它规定设定的方式，不能直译成「没有设定」。

## 外在反思也设定自己的直接起点

[GW 11，252–254 页](<https://hegel.idealismedition.com/text?work=gw-11#page-271>)

> immanente Reflexion der Unmittelbarkeit selbst

外在反思把直接有当作现成的前提。细看其活动，把直接者规定为反思的他者，又否定这一规定，直接者才在这个开端中成为它的开端。

### 1672

概念与条件　[`externalReflectionAndItsBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L2832)

若外在反思把起点设为它的他者，又否定这个设定，由此同这个直接者相合，而这种相合表明反思内在于直接者自身，那么它正是在这个起点上相合并成为内在的反思。

~~~text
∀(M, D : 𝒰) (beginsFrom, positsAsOther, negatesThisPositing, coincidesWith, immanentIn : M → D → Prop) . (∀(m : M) (d : D) . beginsFrom(m,d) ⟶ positsAsOther(m,d) ∧ negatesThisPositing(m,d)) ⟶ (∀(m : M) (d : D) . positsAsOther(m,d) ⟶ negatesThisPositing(m,d) ⟶ coincidesWith(m,d)) ⟶ (∀(m : M) (d : D) . coincidesWith(m,d) ⟶ immanentIn(m,d)) ⟶ (∀(m : M) (d : D) . beginsFrom(m,d) ⟶ coincidesWith(m,d) ∧ immanentIn(m,d))
~~~

**范围**　由否定自己的设定到相合，取原文的一步为前提。康德的反思判断力是在随后的附释中说的。

## 被设定与反思到自身

[GW 11，255–257 页](<https://hegel.idealismedition.com/text?work=gw-11#page-274>)

> ihr Gesetztseyn ist vielmehr ihr Aufgehobenseyn

反思规定有两面。就被设定说，它是被扬弃的。就反思到自身说，它得到持存。合起来看，它同他在的关系就在它自身。

### 1673

概念与条件　[`theTwoSidesOfReflectedDetermination`](../../PhilosophyLean/HegelLogicSystem.lean#L2845)

同一个反思规定既被设定，又反思到自身。依前者说它被扬弃，依后者说它持存，合二者而说它自身包含同他在的关系。

~~~text
∀(D : 𝒰) (reflected, posited, reflectedIntoSelf, sublated, subsists, hasOthernessWithin : D → Prop) . (∀(d : D) . reflected(d) ⟶ posited(d) ∧ reflectedIntoSelf(d)) ⟶ (∀(d : D) . posited(d) ⟶ sublated(d)) ⟶ (∀(d : D) . reflectedIntoSelf(d) ⟶ subsists(d)) ⟶ (∀(d : D) . posited(d) ⟶ reflectedIntoSelf(d) ⟶ hasOthernessWithin(d)) ⟶ (∀(d : D) . reflected(d) ⟶ sublated(d) ∧ subsists(d) ∧ hasOthernessWithin(d))
~~~

**范围**　「被扬弃」和「持存」分别接在原文所说的两方面之下，没有把二者写成逻辑上的互相否定。

## 在自身中建立起来的同一

[GW 11，241–242、260–261 页](<https://hegel.idealismedition.com/text?work=gw-11#page-277>)

> aus und in sich selbst

《本质论》先说「同一」是反思的直接性。规定在自身中扬弃，才回到这种自身相等。外在抽象把有差别者留在同一之外，留下的只是抽象的同一。

### 1674

概念与条件　[`identityProducedWithinReflection`](../../PhilosophyLean/HegelLogicSystem.lean#L7915)

外在抽象拿走一切给定的规定，却让它们独立留在统一之外。若在自身中扬弃便不再如此存留，原先又确有规定，那么就有仍独立在外、未在自身中扬弃的规定。这种抽象就做不到让一切规定在自身中扬弃。

~~~text
∀(D : 𝒰) (given, removed, retainedInUnity, standsOutside, sublatesItself : D → Prop) . (∀(d : D) . given(d) ⟶ removed(d)) ⟶ (∀(d : D) . removed(d) ⟶ ¬retainedInUnity(d) ∧ standsOutside(d)) ⟶ (∃(d : D) . given(d)) ⟶ (∀(d : D) . sublatesItself(d) ⟶ ¬standsOutside(d)) ⟶ (∃(d : D) . given(d) ∧ standsOutside(d) ∧ ¬sublatesItself(d)) ∧ ¬(∀(d : D) . given(d) ⟶ sublatesItself(d))
~~~

**范围**　调用前文对抽象的解释。这里说的是作为有者留在外面，仍须同作为环节而保存区别开。

## 区别在发生中消逝

[GW 11，261–262 页](<https://hegel.idealismedition.com/text?work=gw-11#page-278>)

> Aufheben des Andern, und somit des Unterscheidens selbst

作区别把他者的非有设定出来。正因这是他者的非有，他者本身被扬弃，区别也失去那个使它能保持为区别的他者。

### 1675

概念与条件　[`distinguishingCancelsItself`](../../PhilosophyLean/HegelLogicSystem.lean#L7953)

若这里所说的区别设定他者的非有，因而扬弃该他者，且这一区别要保持下来就还得有那个他者，那么它扬弃他者，也就不能自身保持为这样一个区别。

~~~text
∀(D : 𝒰) (distinguishes, positsNonbeingOf, sublatesOther : D → D → Prop) (remainsAsDifference : D → Prop) . (∀(m, x : D) . distinguishes(m,x) ⟶ positsNonbeingOf(m,x)) ⟶ (∀(m, x : D) . positsNonbeingOf(m,x) ⟶ sublatesOther(m,x)) ⟶ (∀(m, x : D) . distinguishes(m,x) ⟶ remainsAsDifference(m) ⟶ ¬sublatesOther(m,x)) ⟶ (∀(m, x : D) . distinguishes(m,x) ⟶ sublatesOther(m,x) ∧ ¬remainsAsDifference(m))
~~~

**范围**　限于原文所说同一内部的区别活动。把「因而」所赖的关系补作条件，即这一区别须以所区别的他者为依托。

## 同一既是全体又把自己设为环节

[GW 11，262、266 页](<https://hegel.idealismedition.com/text?work=gw-11#page-279>)

> als ihr eigenes Moment

同一先指整个反思。反思把自身设为环节，同一才作为同区别相对的规定出现。黑格尔到「区别」一节又将全体与环节这一关系用于区别自身。

### 1676

概念与条件　[`identityAsWholeAndMoment`](../../PhilosophyLean/HegelLogicSystem.lean#L7938)

同一和区别各作为反思而为全体，各把自己设为环节，又各以对方为另一环节。于是同一作为全体有同一与区别两个环节，区别作为全体也有区别与同一两个环节。

~~~text
∀(D : 𝒰) (reflects, whole : D → Prop) (momentOf, otherMoment : D → D → Prop) (identity, difference : D) . (∀(x : D) . reflects(x) ⟶ whole(x) ∧ momentOf(x,x)) ⟶ (∀(x, y : D) . whole(x) ⟶ otherMoment(x,y) ⟶ momentOf(y,x)) ⟶ reflects(identity) ⟶ reflects(difference) ⟶ otherMoment(identity,difference) ⟶ otherMoment(difference,identity) ⟶ (whole(identity) ∧ momentOf(identity,identity) ∧ momentOf(difference,identity)) ∧ (whole(difference) ∧ momentOf(difference,difference) ∧ momentOf(identity,difference))
~~~

**范围**　合读第 262、266 页。环节表示一项在反思中所处的地位，和一个整体的真部分意思不同。

## 「植物是……植物」

[GW 11，264 页](<https://hegel.idealismedition.com/text?work=gw-11#page-281>)

> eine Pflanze ist – eine Pflanze

黑格尔自己问「什么是植物？」答句说到「植物是……」，在场的人等着一个仍未说出的规定。结尾只把植物重复了一次，听者承认这话真，也同意它什么也没说。

### 1677

概念与条件　[`thePlantIsAPlant`](../../PhilosophyLean/HegelLogicSystem.lean#L7966)

「植物是植物」成立。任取另一规定，能凭重复两次的「是植物」而推出它，恰在原来一次「是植物」已经足以推出它时。

~~~text
∀(X : 𝒰) (plant, further : X → Prop) . (∀(x : X) . plant(x) ⟶ plant(x)) ∧ ((∀(x : X) . plant(x) ∧ plant(x) ⟶ further(x)) ↔ (∀(x : X) . plant(x) ⟶ further(x)))
~~~

**范围**　重复以同一谓词自合取来表示。这只说明重复没有增添规定。句子开头引起的期待与落空，仍须从原文的句式去看。

## 同一律的否定说法

[GW 11，265–266 页](<https://hegel.idealismedition.com/text?work=gw-11#page-282>)

> A kann nicht zugleich A und Nicht-A seyn

作否定说法时，A 与非 A 都说了出来。黑格尔特别指出，两者回指同一个 A。区别的根据是这一规定自身的否定。

### 1678

概念与条件　[`theNegationRefersToTheSameA`](../../PhilosophyLean/HegelLogicSystem.lean#L7974)

同一个对象不能既有规定 A 又没有规定 A。有 A 就排除非 A。若一项有 A 而另一项没有 A，两项便有别。

~~~text
∀(X : 𝒰) (a : X → Prop) . (∀(x : X) . ¬(a(x) ∧ ¬a(x))) ∧ (∀(x : X) . a(x) ⟶ ¬¬a(x)) ∧ (∀(x, y : X) . a(x) ⟶ ¬a(y) ⟶ x ≠ y)
~~~

**范围**　前两式只读出否定的作用，末式补明「同一个」这个条件。原文还由句式说到反思的运动。

## 相等与不等所依的方面

[GW 11，268–269 页](<https://hegel.idealismedition.com/text?work=gw-11#page-286>)

> nach der einen Seite einander gleich

比较同样的两件东西，说它们在此方面相等、彼方面不等。「就此而言」把两项判定分开，却已经将它们用在同一对对象上。

### 1679

推论　[`aspectsInOneComparison`](../../PhilosophyLean/HegelLogicSystem.lean#L7983)

同一对事物在某方面相等，在某方面不等，则这两件事物有别，并且各自给出相等与不等的两个方面也有别。

~~~text
∀(A, I, B : 𝒰) (f : I → A → B) (x, y : A) . (∃(i : I) . f(i,x) = f(i,y)) ⟶ (∃(j : I) . f(j,x) ≠ f(j,y)) ⟶ x ≠ y ∧ (∃(i, j : I) . i ≠ j ∧ f(i,x) = f(i,y) ∧ f(j,x) ≠ f(j,y))
~~~

**范围**　固定比较对象的一对，分列两个方面。这是外在反思先作的区别，下一步还要说明相等、不等两规定的联系。

## 莱布尼茨寻叶逸事中的「完全相等」

[GW 11，270–271 页](<https://hegel.idealismedition.com/text?work=gw-11#page-287>)

> nicht zwey Dinge, die einander vollkommen gleich sind

「有两件东西」只给出数的多数。说没有两件东西完全相等，还须给出规定上的区别。黑格尔借传闻中莱布尼茨在宫廷引人寻叶的故事说明这句话多说了一层。

### 1680

概念与条件　[`noTwoThingsCompletelyAlike`](../../PhilosophyLean/HegelLogicSystem.lean#L7994)

若完全相等指在所有给定方面都相等，那么「没有两件不同的东西完全相等」就等于说，每两件不同的东西至少在某个方面有规定的差别。

~~~text
∀(A, I, B : 𝒰) (f : I → A → B) . (∀(x, y : A) . x ≠ y ⟶ ¬(∀(i : I) . f(i,x) = f(i,y))) ↔ (∀(x, y : A) . x ≠ y ⟶ (∃(i : I) . f(i,x) ≠ f(i,y)))
~~~

**范围**　由并非处处相等找出一处差别，用经典反证。这是把所需证明的内容展开，还没有证明所有事物都符合这条原则。

## 每一件都是一个东西

[GW 11，271–272 页](<https://hegel.idealismedition.com/text?work=gw-11#page-288>)

> jedes ist ein Ding und ein Eins

两物已经在「都是东西、各是一个」这点上相同。不完全相等则是前一句给出的假定。两个方面由同一次比较联结起来。

### 1681

推论　[`bothThingsAreOneEach`](../../PhilosophyLean/HegelLogicSystem.lean#L8009)

若每件东西都算作一，另假定没有两件不同的东西完全相等，那么两件不同的东西在「各是一」这点相同，另有一点与此有别，使两者不相等。

~~~text
∀(A, I, B : 𝒰) (f : I → A → B) (thing : A → Prop) (asOne : I) (one : B) (x, y : A) . (∀(z : A) . thing(z) ⟶ f(asOne,z) = one) ⟶ thing(x) ⟶ thing(y) ⟶ x ≠ y ⟶ (∀(a, b : A) . a ≠ b ⟶ ¬(∀(i : I) . f(i,a) = f(i,b))) ⟶ (∃(i : I) . i ≠ asOne ∧ f(asOne,x) = f(asOne,y) ∧ f(i,x) ≠ f(i,y))
~~~

**范围**　相同由「各是一」取得，不等之处则要调用上项所展开的命题。单有数的多数还缺这一步。

## 对立项排除自己的独立性

[GW 11，279–281 页](<https://hegel.idealismedition.com/text?work=gw-11#page-296>)

> in derselben Rüksicht, als sie die andere enthält

每一项把另一项包括在自己内，才成为完整而独立的对立关系。可是它又在同一方面排除另一项。它所排除的也就包括自己的独立性赖以成立的条件。

### 1682

概念与条件　[`exclusionOfItsOwnIndependence`](../../PhilosophyLean/HegelLogicSystem.lean#L354)

对立中的一项若要独立自立，既须包含另一项，又须在同一方面排除它。若在这方面排除便不能在这方面包含，这一项如此理解的独立性就不能成立。

~~~text
∀(D, R : 𝒰) (opposed : D → D → Prop) (fixedAlone : D → R → Prop) (includes, excludes : D → D → R → Prop) . (∀(x, y : D) (r : R) . opposed(x,y) ⟶ fixedAlone(x,r) ⟶ includes(x,y,r)) ⟶ (∀(x, y : D) (r : R) . opposed(x,y) ⟶ fixedAlone(x,r) ⟶ excludes(x,y,r)) ⟶ (∀(x, y : D) (r : R) . excludes(x,y,r) ⟶ ¬includes(x,y,r)) ⟶ (∀(x, y : D) (r : R) . opposed(x,y) ⟶ ¬fixedAlone(x,r))
~~~

**范围**　两个条件用同一对关系项和同一方面。这里失效的是把对立项各自固定为独立的那种规定。

## 对立回到根据

[GW 11，281–282、291 页](<https://hegel.idealismedition.com/text?work=gw-11#page-299>)

> in seinen Grund zurückgegangen

消去的是正负双方被设为独立的那种地位。排除的反思自己造成被设定性，还扬弃它所造成的被设定性。否定归于自身，本质由此取得根据的规定。

### 1683

概念与条件　[`oppositionReturnsIntoGround`](../../PhilosophyLean/HegelLogicSystem.lean#L366)

排除的反思若把要扬弃的否定规定设为自己的规定，又加以扬弃，就由此回到自身。若这种排除的反思回到自身的统一就是根据，所得便是作为根据的本质。

~~~text
∀(E, D : 𝒰) (excludes, positsAsItsOwn, sublates : E → D → Prop) (returnsToItself, ground : E → Prop) . (∀(e : E) (d : D) . excludes(e,d) ⟶ positsAsItsOwn(e,d) ∧ sublates(e,d)) ⟶ (∀(e : E) (d : D) . positsAsItsOwn(e,d) ⟶ sublates(e,d) ⟶ returnsToItself(e)) ⟶ (∀(e : E) . returnsToItself(e) ⟶ (∃(d : D) . excludes(e,d)) ⟶ ground(e)) ⟶ (∀(e : E) (d : D) . excludes(e,d) ⟶ returnsToItself(e) ∧ ground(e))
~~~

**范围**　所涉的否定规定是对立项被设为独立的那种规定。由扬弃自己的被设定性到返回自身、由此到根据，都各有原文的前提。

**相关校读证明**　[WdL.theNegativeItPositsAndSublates](../companion/WdL.md#s32) · [WdL.bothDeterminationsInTheReturnToGround](../companion/WdL.md#s33)

## 父之为父在同子的关系中

[GW 11，288 页](<https://hegel.idealismedition.com/text?work=gw-11#page-305>)

> sondern ein Mann überhaupt

黑格尔的例子把父亲和男人分开说。撇开同子的关系，他还是一个男人。而父亲这个规定则须有他所相对的儿子。

### 1684

概念与条件　[`fatherInRelationToSon`](../../PhilosophyLean/HegelLogicSystem.lean#L6994)

就父子这一关系说，若父指有相应儿子的男人，而没有人是自己的父亲，那么父本身是男人，且有异于他的子与他相对。若在这一关系中找不到相应的子，就没有这层父的规定。

~~~text
∀(P : 𝒰) (man, father, son : P → Prop) (fatherOf : P → P → Prop) . (∀(x : P) . father(x) ↔ man(x) ∧ (∃(y : P) . fatherOf(x,y) ∧ son(y))) ⟶ (∀(x : P) . ¬fatherOf(x,x)) ⟶ (∀(x : P) . father(x) ⟶ man(x) ∧ (∃(y : P) . y ≠ x ∧ fatherOf(x,y) ∧ son(y))) ∧ (∀(x : P) . man(x) ⟶ ¬(∃(y : P) . fatherOf(x,y) ∧ son(y)) ⟶ ¬father(x))
~~~

**范围**　限于这个例子里相对于子的父。一个男人在另一关系中也可以是子。未把父与子划成互斥的两群人。

**相关校读证明**　[WdL.aboveAndBelowInOneRelation](../companion/WdL.md#s34)

## 以相吸的力说明地球绕日

[GW 11，304–305 页](<https://hegel.idealismedition.com/text?work=gw-11#page-321>)

> die identische Grundlage des Grundes und des Begründeten

黑格尔自己举例，先用地球和太阳相吸的力解释运动，问到这是什么力，答说是使地球绕太阳运转的力。这样的答复把已经给出的内容换成根据的形式。

### 1685

概念与条件　[`attractiveForceWithTheContentOfMotion`](../../PhilosophyLean/HegelLogicSystem.lean#L380)

若这个答复把运动的内容全放到吸引力中，又没有别的内容，那么适用于前者一切内容的判断也适用于后者的一切内容，反之亦然。找不到独属于所举根据的规定。

~~~text
∀(D : 𝒰) (motion, attraction : D → Prop) . (∀(d : D) . motion(d) ⟶ attraction(d)) ⟶ (∀(d : D) . attraction(d) ⟶ motion(d)) ⟶ (∀(p : D → Prop) . (∀(d : D) . motion(d) ⟶ p(d)) ↔ (∀(d : D) . attraction(d) ⟶ p(d))) ∧ ¬(∃(d : D) . attraction(d) ∧ ¬motion(d))
~~~

**范围**　内容相同是黑格尔对这种答话的分析。由此可交换的是同一内容的两种说法，不能由此倒转根据与所根据者的地位。

## 事物的内容散在现成条件中

[GW 11，317–320 页](<https://hegel.idealismedition.com/text?work=gw-11#page-336>)

> vermischt mit Ausserwesentlichem

同事物的根据相对，条件呈为外在的杂多。黑格尔说事物的全部内容在这里都有了，却还同不属于这件事的其他情状混在一起。

### 1686

概念与条件　[`contentDispersedAmongConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L391)

若事物的每个内容规定都见于某个条件并与此事相关，反过来条件中与此事有关的规定又都属于其内容，那么合起来正好得到事物的全部内容。凡不属于这一内容的规定，即使在某些条件里见到，也与此事无关。

~~~text
∀(C, D : 𝒰) (condition : C → Prop) (contains, relevant : C → D → Prop) (content : D → Prop) . (∀(d : D) . content(d) ⟶ (∃(c : C) . condition(c) ∧ contains(c,d) ∧ relevant(c,d))) ⟶ (∀(c : C) (d : D) . condition(c) ⟶ contains(c,d) ⟶ relevant(c,d) ⟶ content(d)) ⟶ (∀(d : D) . content(d) ↔ (∃(c : C) . condition(c) ∧ contains(c,d) ∧ relevant(c,d))) ∧ (∀(d : D) . ¬content(d) ⟶ (∀(c : C) . condition(c) ⟶ contains(c,d) ⟶ ¬relevant(c,d)))
~~~

**范围**　前提分列内容齐备与相关性。这只是内容一面的对应。黑格尔另从根据一面说明事物的形式。

## 现象中同规律共有的内容与形式的运动

[GW 11，345–346 页](<https://hegel.idealismedition.com/text?work=gw-11#page-363>)

> das Moment der sich selbst bewegenden Form

规律是现象自身的环节。现象有规律所含的规定，同时还在变换、转入对立面、返回统一。黑格尔在此用「静止的内容」说规律，将形式本身的运动留在现象一边。

### 1687

概念与条件　[`lawWithinAppearance`](../../PhilosophyLean/HegelLogicSystem.lean#L404)

若现象包含规律，又包含此时规律所没有的形式运动，且确有这种运动，就有现象所有而规律所无的规定。凡适用于现象全部规定的判断，也适用于规律中的规定。

~~~text
∀(D : 𝒰) (law, appearance, movement : D → Prop) . (∀(d : D) . law(d) ⟶ appearance(d)) ⟶ (∀(d : D) . movement(d) ⟶ appearance(d) ∧ ¬law(d)) ⟶ (∃(d : D) . movement(d)) ⟶ (∃(d : D) . appearance(d) ∧ ¬law(d)) ∧ (∀(p : D → Prop) . (∀(d : D) . appearance(d) ⟶ p(d)) ⟶ (∀(d : D) . law(d) ⟶ p(d)))
~~~

**范围**　这里只就规律初被说成静止内容的地方立论。所多出的是形式的运动，不能只当作几条尚未收集的资料。

## 全体与部分互为条件

[GW 11，355–357 页](<https://hegel.idealismedition.com/text?work=gw-11#page-373>)

> ohne Ganzes gibt es keine Theile

全体以那些部分为自己的持存，部分之为部分又须有全体。说全体等于部分，已经是把这些部分合起来说。这个「合在一起」正用上了它们的统一。

### 1688

概念与条件　[`wholeAndPartsConditionEachOther`](../../PhilosophyLean/HegelLogicSystem.lean#L416)

作为此全体的部分与全体互为条件，则有全体恰在有其部分时。再假定全体和合起来的诸部分所含相同，而合起来即就统一而言，那么与全体内容相等的是诸部分的统一。

~~~text
∀(P, D : 𝒰) (part : P → Prop) (whole : Prop) (inWhole, inPartsTogether, inUnity : D → Prop) . (whole ⟶ (∃(p : P) . part(p))) ⟶ (∀(p : P) . part(p) ⟶ whole) ⟶ (∀(d : D) . inWhole(d) ⟶ inPartsTogether(d)) ⟶ (∀(d : D) . inPartsTogether(d) ⟶ inWhole(d)) ⟶ (∀(d : D) . inPartsTogether(d) ↔ inUnity(d)) ⟶ (whole ↔ (∃(p : P) . part(p))) ∧ (∀(d : D) . inWhole(d) ↔ inUnity(d))
~~~

**范围**　相互依存本身还没有给出两边的内容相合。后一式调用两向的内容关系，点出「合在一起」已预用的统一。

## 全体与部分的统一起初还只是内在的

[GW 11，366–368 页](<https://hegel.idealismedition.com/text?work=gw-11#page-384>)

> das Verhältniß des Ganzen und der Theile

黑格尔举正在论述的本质关系为例。还没有经过力的中介时，全体与部分的统一只在概念中，双方因而各自直接存在，显为外在的关系。

### 1689

概念与条件　[`theRelationAtItsBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L429)

全体与部分这初始的关系未曾经过力的中介，若因此统一只在内部，而这样的统一使双方仍彼此外在，则同一个关系的统一还只是内在的，双方却以外在方式存立。

~~~text
∀(R : 𝒰) (initial, mediatedByForce, unityInnerOnly, sidesExternal : R → Prop) . (∀(r : R) . initial(r) ⟶ ¬mediatedByForce(r)) ⟶ (∀(r : R) . initial(r) ⟶ ¬mediatedByForce(r) ⟶ unityInnerOnly(r)) ⟶ (∀(r : R) . unityInnerOnly(r) ⟶ sidesExternal(r)) ⟶ (∀(r : R) . initial(r) ⟶ unityInnerOnly(r) ∧ sidesExternal(r))
~~~

**范围**　内在说的是统一，外在说的是双方存立的方式。这是附释回看本质关系的开头，此后才说内外两种同一属于一个总体。

## 方式作为绝对者自己的运动

[GW 11，374–375 页](<https://hegel.idealismedition.com/text?work=gw-11#page-392>)

> die reflectirende eigene Bewegung des Absoluten

从绝对的同一到属性再到方式，看似把外来规定收回。黑格尔说开头那个静止的同一本身已是规定了的绝对者，亦即属性。到了方式，绝对者所示的便是它自己的活动。

### 1690

推论　[`theModeAsTheAbsolutesOwnMovement`](../../PhilosophyLean/HegelLogicSystem.lean#L7123)

若展开之初所取尚未反思的绝对同一本身就是属性，而属性又是绝对者自己的规定，那么展开一开始便已有来自绝对者自身的规定。不能把出发的规定都算作外来。

~~~text
∀(D : 𝒰) (stationaryIdentity, isAttribute, determinedWithin, startingPoint : D → Prop) . (∀(d : D) . stationaryIdentity(d) ⟶ isAttribute(d)) ⟶ (∀(d : D) . isAttribute(d) ⟶ determinedWithin(d)) ⟶ (∃(d : D) . startingPoint(d) ∧ stationaryIdentity(d)) ⟶ (∃(d : D) . startingPoint(d) ∧ isAttribute(d) ∧ determinedWithin(d)) ∧ ¬(∀(d : D) . startingPoint(d) ⟶ ¬determinedWithin(d))
~~~

**范围**　取第 375 页第三层理由，说明开头的规定来自哪里。后面说方式是自身的显示，还用到前文对方式的分析。

## 实在可能性已有现实的条件

[GW 11，386–388 页](<https://hegel.idealismedition.com/text?work=gw-11#page-404>)

> Wenn alle Bedingungen einer Sache vollständig vorhanden sind

就实在可能性说，呈在眼前的是同这件事相关的实际情状。若所需条件已经齐备，事情就进入现实。黑格尔说在这些条件之下不能另有别的结果。

### 1691

概念与条件　[`actualityOfTheFullConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L441)

若所需条件齐备就使事情成为现实，且这里已经齐备，那么事情在这里成为现实。在所需条件的有无与这里相同的任何场合，它也成为现实。

~~~text
∀(I, X : 𝒰) (condition : I → Prop) (present : X → I → Prop) (actual : X → Prop) (here : X) . (∀(x : X) . (∀(i : I) . condition(i) ⟶ present(x,i)) ⟶ actual(x)) ⟶ (∀(i : I) . condition(i) ⟶ present(here,i)) ⟶ actual(here) ∧ (∀(y : X) . (∀(i : I) . condition(i) ⟶ (present(here,i) ↔ present(y,i))) ⟶ actual(y))
~~~

**范围**　「条件齐备则成为现实」是本段前提。只固定此事的条件，混杂其间的别种情状可以改变。

## 实在必然性从偶然者出发

[GW 11，388–389 页](<https://hegel.idealismedition.com/text?work=gw-11#page-405>)

> sie hat an dem Zufälligen ihren Ausgangspunkt

在这些条件下必然的事，仍从尚未由它自身设定的现成情状出发。黑格尔称这种必然性为相对的，又说它在另一种关系中仍是偶然的。

### 1692

概念与条件　[`contingentPointOfDeparture`](../../PhilosophyLean/HegelLogicSystem.lean#L452)

条件齐备足以使事情成为现实，眼前的条件也已齐备。若其中一个不可少的条件在另一处可以没有，则保持同样条件之处必有此事，而另有不同的情形并无此事。

~~~text
∀(I, X : 𝒰) (condition : I → Prop) (present : X → I → Prop) (actual : X → Prop) (here : X) . (∀(x : X) . (∀(i : I) . condition(i) ⟶ present(x,i)) ⟶ actual(x)) ⟶ (∀(i : I) . condition(i) ⟶ present(here,i)) ⟶ (∃(i : I) . condition(i) ∧ (∀(x : X) . actual(x) ⟶ present(x,i)) ∧ (∃(z : X) . ¬present(z,i))) ⟶ (∀(y : X) . (∀(i : I) . condition(i) ⟶ (present(here,i) ↔ present(y,i))) ⟶ actual(y)) ∧ (∃(z : X) . ¬actual(z) ∧ z ≠ here)
~~~

**范围**　X 取容许的可能情形，另有一项指域内见证。把出发点的偶然性具体读成一个必要条件容许缺失。这个变动另有前提，原文「另一种关系」的含义宽于这个情形。

## 雨与湿所说的是同一水

[GW 11，398–399 页](<https://hegel.idealismedition.com/text?work=gw-11#page-416>)

> dasselbe Wasser

黑格尔先说原因只有发生作用才是原因。再取有限因果关系，雨是原因，湿是结果。同一水作为雨是独立的一物，作为湿则成了别物的规定。

### 1693

概念与条件　[`theSameWaterAsRainAndWetness`](../../PhilosophyLean/HegelLogicSystem.lean#L466)

雨作为一物独立存在，湿作为别物的规定。若这两种形式相异而所说的是同一水，则雨与湿有别，二者却有同一水为内容。只就这个水所作的判断在两种形式下相合。

~~~text
∀(W, F : 𝒰) (water : F → W) (independent, propertyOfAnother : F → Prop) (rain, wetness : F) . water(rain) = water(wetness) ⟶ independent(rain) ⟶ propertyOfAnother(wetness) ⟶ (∀(f : F) . propertyOfAnother(f) ⟶ ¬independent(f)) ⟶ rain ≠ wetness ∧ (∃(w : W) . water(rain) = w ∧ water(wetness) = w) ∧ (∀(p : W → Prop) . p(water(rain)) ↔ p(water(wetness)))
~~~

**范围**　分开水与说水的形式。同一内容是黑格尔对这个例子的解释。

## 反作用恰好针对先前的原因

[GW 11，406–407 页](<https://hegel.idealismedition.com/text?work=gw-11#page-423>)

> gegen die erste wirkende Ursache

受作用的实体成为原因。它在自己内扬弃的，正是最先那个原因的作用。因而反作用又及于那一个原因，使先前主动的一方成了受作用的一方。

### 1694

概念与条件　[`reactionAgainstTheFirstCause`](../../PhilosophyLean/HegelLogicSystem.lean#L477)

若受作用的一方在自身中扬弃先前原因所生的那个作用，这又构成对该原因的反作用，那么受作用者也成为原因，最先施加作用的实体又是反作用的承受者。

~~~text
∀(S, E : 𝒰) (acts : S → S → E → Prop) (cancels : S → E → Prop) (reacts : S → S → Prop) (cause, passive : S → Prop) . (∀(a, b : S) (e : E) . acts(a,b,e) ⟶ passive(b) ∧ cancels(b,e)) ⟶ (∀(a, b : S) (e : E) . acts(a,b,e) ⟶ cancels(b,e) ⟶ reacts(b,a)) ⟶ (∀(b, a : S) . reacts(b,a) ⟶ cause(b) ∧ passive(a)) ⟶ (∀(a, b : S) (e : E) . acts(a,b,e) ⟶ passive(b) ∧ cause(b) ∧ reacts(b,a) ∧ passive(a))
~~~

**范围**　两次都指同一个作用。由扬弃它到反作用针对原来的原因，取有条件的因果关系这一段的说明为前提。

## 相互作用中必然性的显露

[GW 11，407–409 页](<https://hegel.idealismedition.com/text?work=gw-11#page-426>)

> daß nur ihre noch innre Identität manifestirt wird

两个实体不再各守原来的主动或被动地位。相互作用把原因在作用中同自身的关系表现出来。黑格尔说必然性那还在内部的同一至此才显露出来，它正是在这里成为自由。

### 1695

概念与条件　[`necessityRevealedInReciprocity`](../../PhilosophyLean/HegelLogicSystem.lean#L7165)

若相互作用使原因在作用中同自己相联系，并扬弃双方单纯外在的存立，由此显露必然性内部的同一，而这种显露就是必然性成为自由，那么在相互作用中便有这种自身关系、同一的显露和自由。

~~~text
∀(R : 𝒰) (reciprocal, causeRelatesToSelf, merelyExternal, innerIdentityManifest, free : R → Prop) . (∀(r : R) . reciprocal(r) ⟶ causeRelatesToSelf(r) ∧ ¬merelyExternal(r)) ⟶ (∀(r : R) . causeRelatesToSelf(r) ⟶ ¬merelyExternal(r) ⟶ innerIdentityManifest(r)) ⟶ (∀(r : R) . innerIdentityManifest(r) ⟶ free(r)) ⟶ (∀(r : R) . reciprocal(r) ⟶ causeRelatesToSelf(r) ∧ innerIdentityManifest(r) ∧ free(r))
~~~

**范围**　把必然性的显露读作自由，取自向概念过渡的原句。这里的自由专指这一环节。

## 选言判断中各个种彼此排斥并穷尽全属

[GW 12，37–38、80–83 页](<https://hegel.idealismedition.com/text?work=gw-12#page-86>)

> Entweder Oder schließt jede weitere aus

已发现的种彼此排斥，还须说明不会再有别的种，才能说「非此即彼」。黑格尔又从属自身的区别原则说明这种完整性。

### 1696

推论　[`uniqueSpecies`](../../PhilosophyLean/HegelLogicSystem.lean#L505)

若属内各项都有所归的种，各种只在属内且彼此排他，则每个属内个体恰归入一个种。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(x : X) . genus(x) ⟶ (∃(s : S) . species(s, x) ∧ (∀(t : S) . species(t, x) ⟶ t = s)))
~~~

**范围**　证明用到穷尽和排他。原文区别已经发现的种和出于属自身原则的划分，这里将穷尽另列为前提。

## 民事争讼与犯罪中的否定

[GW 12，68–70 页](<https://hegel.idealismedition.com/text?work=gw-12#page-75>)

> die allgemeine Sphäre, das Recht

民事争讼中，否认的是此物归对方所有，争的一方仍承认对方若有权利，这东西便应归他。犯罪的例子中，被否定的还包括法本身。

### 1697

概念与条件　[`denialOfATitleAndOfRight`](../../PhilosophyLean/HegelLogicSystem.lean#L512)

民事争讼与犯罪这两例都否定了一项具体权利主张。若否定法本身就排除对法的承认，则前者仍承认法，后者不承认，两种行为有别。

~~~text
∀(A : 𝒰) (civilDispute, crime, deniesClaim, acknowledgesRight, deniesRight : A → Prop) . (∀(a : A) . civilDispute(a) ⟶ deniesClaim(a) ∧ acknowledgesRight(a)) ⟶ (∀(a : A) . crime(a) ⟶ deniesClaim(a) ∧ deniesRight(a)) ⟶ (∀(a : A) . deniesRight(a) ⟶ ¬acknowledgesRight(a)) ⟶ (∀(a, b : A) . civilDispute(a) ⟶ crime(b) ⟶ deniesClaim(a) ∧ deniesClaim(b) ∧ acknowledgesRight(a) ∧ ¬acknowledgesRight(b) ∧ a ≠ b)
~~~

**范围**　这里限于黑格尔用来说明否定判断和否定的无限判断的两例。「法」译这两例所共指的一般领域 Recht。

## 从「这个」到「一些人」

[GW 12，72–74 页](<https://hegel.idealismedition.com/text?work=gw-12#page-78>)

> Einige Caji

从单称判断过渡到特称，主词由「这个」扩大到「一些」。盖乌斯这个专名只指这一个人，因而「一些」还得有「人」一类的普遍内容。

### 1698

概念与条件　[`notSeveralCaiuses`](../../PhilosophyLean/HegelLogicSystem.lean#L527)

人中若有一组含两个相异的项，其中至少有一人不是盖乌斯。两个相异的个体不能都是盖乌斯本人。

~~~text
∀(X : 𝒰) (person : X → Prop) (caius : X) . (∀(group : X → Prop) . (∀(x : X) . group(x) ⟶ person(x)) ⟶ (∃(x, y : X) . group(x) ∧ group(y) ∧ x ≠ y) ⟶ (∃(z : X) . group(z) ∧ person(z) ∧ z ≠ caius)) ∧ ¬(∃(x, y : X) . x = caius ∧ y = caius ∧ x ≠ y)
~~~

**范围**　专名只指原文这一个人。这里把「一些这些」按原文的复数来读，未规定通常逻辑的特称量词至少要有几个实例。

## 如此构造的房子与它所应是的样子

[GW 12，85–88 页](<https://hegel.idealismedition.com/text?work=gw-12#page-92>)

> das Haus so und so beschaffen ist gut

开头只断言「这座房子不好」。要断定房子好不好，还须看它究竟怎样构造。到了必然判断（apodiktisches Urteil），主词同时指明它应当是什么和实有何种性状，后者给评断以根据。

### 1699

概念与条件　[`theHouseAsItOughtToBe`](../../PhilosophyLean/HegelLogicSystem.lean#L544)

若把「好」读作实际性状具备一切应有规定，那么说房子不合这一评断，就等于有某项应有规定在它身上缺少。

~~~text
∀(H, D : 𝒰) (ought, actual : H → D → Prop) (good : H → Prop) . (∀(h : H) . good(h) ↔ (∀(d : D) . ought(h,d) ⟶ actual(h,d))) ⟶ (∀(h : H) . (¬good(h) ↔ (∃(d : D) . ought(h,d) ∧ ¬actual(h,d))))
~~~

**范围**　把合乎概念具体读成应有的规定逐项得到满足，是这里采用的解释。从并不全备到指出有一项欠缺，用了经典反证。

## 第一格中的人、盖乌斯和有死

[GW 12，93–95 页](<https://hegel.idealismedition.com/text?work=gw-12#page-100>)

> Cajus ist ein Mensch

一切人都有死，盖乌斯是人，所以盖乌斯有死。「人」在一处被述说，在另一处承受谓词。黑格尔还说，事物的理性不会自己先排出两个分立的前提，再添上第三句话。

### 1700

推论　[`firstFigure`](../../PhilosophyLean/HegelLogicSystem.lean#L558)

若 x 在某种内，且该种的每一项都满足 q，则 x 满足 q。

~~~text
∀(X, S : 𝒰) (species : S → X → Prop) (x : X) (s : S) (q : X → Prop) . species(s, x) ⟶ Requires(species(s), q) ⟶ q(x)
~~~

**范围**　取原文分句写出的形式。以人为中项的这次推论直接使用全称大前提，尚未说明这种联系的必然性。

## 个别者作中项所得的特称结论

[GW 12，99–102 页](<https://hegel.idealismedition.com/text?work=gw-12#page-106>)

> der Medius Terminus ist daher beydemal subsumirt

黑格尔所称第二格，照通常次序列作第三格。个别者两次受涵摄，同一主词承受两个谓词。把这种联系倒过来用，结论只能限于特称。

### 1701

概念与条件　[`oneIndividualMediatesAParticularConclusion`](../../PhilosophyLean/HegelLogicSystem.lean#L563)

同一个别者受 B 和 A 涵摄，便有某个 B 是 A，也有某个 A 是 B。不能说凡 B 都不是 A。

~~~text
∀(X : 𝒰) (b, a : X → Prop) (e : X) . b(e) ⟶ a(e) ⟶ (∃(x : X) . b(x) ∧ a(x)) ∧ (∃(x : X) . a(x) ∧ b(x)) ∧ ¬(∀(x : X) . b(x) ⟶ ¬a(x))
~~~

**范围**　这里只取特称结论肯定的一面。若按第 73 页的说法另含并非一切，仍须说明那一否定从哪里来。

## 数学推论中同一个第三项

[GW 12，104–105 页](<https://hegel.idealismedition.com/text?work=gw-12#page-109>)

> Wenn zwey Dinge oder Bestimmungen einem Dritten gleich sind

两物或两规定各与同一个第三项相等，它们也彼此相等。黑格尔说这里抽去了质的差别。用三角形和正方形相等举例，相等说的是大小。

### 1702

推论　[`quantityOnly`](../../PhilosophyLean/HegelLogicSystem.lean#L571)

两项的量各等于同一中项的量，则两项的量相等。

~~~text
∀(X : 𝒰) (size : X → ℕ) (x, y, m : X) . size(x) = size(m) ⟶ size(y) = size(m) ⟶ size(x) = size(y)
~~~

**范围**　以自然数记量，结论只及于大小。第 105 页的三角形、正方形各自的形状保留区别。

## 归纳中的全体仍待完成

[GW 12，113–115 页](<https://hegel.idealismedition.com/text?work=gw-12#page-119>)

> die Wahrnehmung zugestandenermaßen nicht vollendet ist

逐个知觉归拢为经验时，中项本该包括全体。黑格尔说知觉尚未完成却承认这种经验有效，已预先相信不会遇到相反的例子。

### 1703

概念与条件　[`inductionAndTheRemainingCases`](../../PhilosophyLean/HegelLogicSystem.lean#L576)

若已知觉到的属内个体都有这项标志，那么说全属都有它，便等于说未被知觉到的属内个体中没有缺少它的。

~~~text
∀(X : 𝒰) (genus, perceived, mark : X → Prop) . (∀(x : X) . genus(x) ⟶ perceived(x) ⟶ mark(x)) ⟶ ((∀(x : X) . genus(x) ⟶ mark(x)) ↔ ¬(∃(x : X) . genus(x) ∧ ¬perceived(x) ∧ ¬mark(x)))
~~~

**范围**　固定这个属和这项标志。由没有反例到全称结论用经典反证。式中写出对尚未见到的场合所负担的断言。

## 地球作为这个天体和作为天体一般

[GW 12，115–117 页](<https://hegel.idealismedition.com/text?work=gw-12#page-122>)

> die Erde als Weltkörper überhaupt

类比推论以有居民的地球为中项，又说月球也是一个这样的地球。黑格尔追究地球有居民这一规定究竟出于天体一般的本性，还是出于这个天体的特殊性。

### 1704

概念与条件　[`theEarthAsIndividualAndAsGenus`](../../PhilosophyLean/HegelLogicSystem.lean#L590)

地球有居民，地球和月球同属。若能从地球有居民追到属上的一个规定，而凡属具此规定的个体便有居民，那么月球以及同属的任何个体都有居民。

~~~text
∀(X, G : 𝒰) (kind : X → G) (inhabited : X → Prop) (earth, moon : X) . inhabited(earth) ⟶ kind(earth) = kind(moon) ⟶ (∃(ground : G → Prop) . (inhabited(earth) ⟶ ground(kind(earth))) ∧ (∀(x : X) . ground(kind(x)) ⟶ inhabited(x))) ⟶ inhabited(moon) ∧ (∀(x : X) . kind(x) = kind(earth) ⟶ inhabited(x))
~~~

**范围**　第三个前提写出这次类比要成立所需的属的根据。式中并未独立辨认此根据，ground 仍可取与地球同属。黑格尔说，这个前提在类比中尚未确定。

## 选言推论从排除其他种到肯定这一种

[GW 12，81、124–125 页](<https://hegel.idealismedition.com/text?work=gw-12#page-129>)

> Also ist es B

A 或为 B 或为 C 或为 D。若 A 不是 C 也不是 D，它就是 B。原文还反过来，从 A 是 B 推出 A 既不是 C 也不是 D。

### 1705

推论　[`disjunctive`](../../PhilosophyLean/HegelLogicSystem.lean#L603)

给定完整划分且种的同一可以判定。属内一项若不落入指定种以外的种，就属于指定种，并具备由这一种普遍断定的性质。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(x : X) (s : S) (inst : DecidableEq(S)) . genus(x) ⟶ (∀(t : S) . t ≠ s ⟶ ¬species(t, x)) ⟶ (∀(q : X → Prop) . Requires(species(s), q) ⟶ species(s, x) ∧ q(x)))
~~~

**范围**　第一步用到至少有一种适用。末一步再把所得种别用作第一格的中项，是同前面推论的衔接。

## 从作为中认识活的神

[GW 12，127–129 页](<https://hegel.idealismedition.com/text?work=gw-12#page-133>)

> nur in seinem Thun erkannt

说从神的概念到它的有，黑格尔先说明在判断中仅以名称和谓词规定对象所达到的程度。接着说，从神的作为中才引出所谓属性，其中也包含它的有。

### 1706

概念与条件　[`knowingTheLivingGodInHisWorks`](../../PhilosophyLean/HegelLogicSystem.lean#L7394)

若称为神的属性的规定各从所考察的诸作为中显出，而作为中又包含神的有，则对每项这样的属性，都有一组作为同时显出该属性并包含神的有。

~~~text
∀(W, D : 𝒰) (work : W → Prop) (revealedIn : D → W → Prop) (divineAttribute : D → Prop) (beingIn : W → Prop) . (∀(d : D) . divineAttribute(d) ⟶ (∃(w : W) . work(w) ∧ revealedIn(d,w))) ⟶ (∀(w : W) . work(w) ⟶ beingIn(w)) ⟶ (∀(d : D) . divineAttribute(d) ⟶ (∃(w : W) . work(w) ∧ revealedIn(d,w) ∧ beingIn(w)))
~~~

**范围**　w 表示合在一起考察的诸作为。把第 128 页关于从作为中认识的说法列作前提。下一页所说按外在感觉经验取有，另有特定含义。

## 传达的同一规定在客体中分殊

[GW 12，137–139 页](<https://hegel.idealismedition.com/text?work=gw-12#page-144>)

> die Particularisation derselben

法律、习俗可以通行于许多人，运动、热等也可以传给各物。就传达说，一物的规定取得普遍形式。就分配说，原来独占这规定的一物自身也成为一种特殊的承受者。

### 1707

概念与条件　[`communicationAndParticularization`](../../PhilosophyLean/HegelLogicSystem.lean#L617)

若传出者有这一规定，接受者得到普遍形式与之相同的规定，则有同一普遍者分别在双方的规定中表现出来。

~~~text
∀(X, D, U : 𝒰) (bears : X → D → Prop) (form : D → U) (communicated : X → X → D → Prop) . (∀(x, y : X) (d : D) . communicated(x,y,d) ⟶ bears(x,d)) ⟶ (∀(x, y : X) (d : D) . communicated(x,y,d) ⟶ (∃(e : D) . bears(y,e) ∧ form(e) = form(d))) ⟶ (∀(x, y : X) (d : D) . communicated(x,y,d) ⟶ (∃(u : U) . (∃(e : D) . bears(x,e) ∧ form(e) = u) ∧ (∃(f : D) . bears(y,f) ∧ form(f) = u)))
~~~

**范围**　把各物承受的特殊规定与规定的普遍形式分开。传达中普遍形式保持同一，是这一读法所用的前提。

## 中性产物中成分的性质与能力

[GW 12，149–151 页](<https://hegel.idealismedition.com/text?work=gw-12#page-155>)

> die Fähigkeit ihrer vorigen Selbstständigkeit und Spannung

化学过程中相互补足的双方在产物中失去张力，随之失去仅在张力中才有的性质。各成分仍保有恢复先前独立性和张力的能力。这一点使中性产物能成为第二个过程的中项。

### 1708

推论　[`theIngredientsOfANeutralProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L629)

若中性产物的成分不再处于张力中而仍能恢复它，凡特属于张力状态的性质又以现实的张力为条件，那么各成分虽有恢复的能力，却已失去所有这类性质。

~~~text
∀(I, P, D : 𝒰) (ingredient, tense, canRecover : I → P → Prop) (neutral : P → Prop) (characteristic : D → Prop) (exhibits : I → P → D → Prop) . (∀(p : P) (i : I) . neutral(p) ⟶ ingredient(i,p) ⟶ ¬tense(i,p) ∧ canRecover(i,p)) ⟶ (∀(i : I) (p : P) (d : D) . characteristic(d) ⟶ exhibits(i,p,d) ⟶ tense(i,p)) ⟶ (∀(p : P) (i : I) . neutral(p) ⟶ ingredient(i,p) ⟶ canRecover(i,p) ∧ (∀(d : D) . characteristic(d) ⟶ ¬exhibits(i,p,d)))
~~~

**范围**　依原文「作为处在张力中的成分」的限制，只论这种状态所特有的性质。

## 有限目的把另一客体置于自己和对象之间

[GW 12，162–166 页](<https://hegel.idealismedition.com/text?work=gw-12#page-171>)

> zwischen sich und dasselbe ein anderes Object einschiebt

目的取一客体作手段，由这客体代它承受机械的作用和消磨。黑格尔把目的在这种外在活动中保存自己称为理性的机巧，又说目的正是这一过程的规定。

### 1709

推论　[`theObjectInterposedAsAMeans`](../../PhilosophyLean/HegelLogicSystem.lean#L641)

若有限目的在这类劳动中借助有别于所作用对象的另一客体作手段，手段受目的规定又作用于对象，这类外在作用又使施力者经受消磨，就有同一客体承受目的的规定、作用于对象且经受消磨。

~~~text
∀(P, O : 𝒰) (actsThrough : P → O → O → Prop) (determines : P → O → Prop) (actsOn : O → O → Prop) (exposed : O → Prop) (finiteWork : P → O → Prop) . (∀(p : P) (o : O) . finiteWork(p,o) ⟶ (∃(m : O) . m ≠ o ∧ actsThrough(p,m,o))) ⟶ (∀(p : P) (m, o : O) . actsThrough(p,m,o) ⟶ determines(p,m) ∧ actsOn(m,o)) ⟶ (∀(m, o : O) . actsOn(m,o) ⟶ exposed(m)) ⟶ (∀(p : P) (o : O) . finiteWork(p,o) ⟶ (∃(m : O) . m ≠ o ∧ determines(p,m) ∧ actsOn(m,o) ∧ exposed(m)))
~~~

**范围**　依据第 166 页的外在劳动来读作用。经受消磨仍容许工具在一次享受过去后保存下来。

**相关校读证明**　[WdL.theImplementBearsTheMechanicalAction](../companion/WdL.md#s35) · [WdL.finishedPurposeServingAFurtherPurpose](../companion/WdL.md#s36)

## 同化和个体的再生产

[GW 12，187–189 页](<https://hegel.idealismedition.com/text?work=gw-12#page-194>)

> Diese Assimilation tritt damit in eins zusammen

个体占有外物，使它失去原有的特殊性而成为自己的手段。机械和化学过程的产物转入活的个体自身，生产就在这个意义上成为再生产。

### 1710

概念与条件　[`assimilationAndSelfReproduction`](../../PhilosophyLean/HegelLogicSystem.lean#L656)

若个体占有外物时把它同化为自己的手段，同化所得又是这一个体本身，那么有这种占有的地方便能指出一份成为手段的外物，借它产生的仍是占有它的个体。

~~~text
∀(L, O : 𝒰) (appropriates, assimilates, uses : L → O → Prop) (produces : L → O → L → Prop) . (∀(l : L) (o : O) . appropriates(l,o) ⟶ assimilates(l,o) ∧ uses(l,o)) ⟶ (∀(l : L) (o : O) . assimilates(l,o) ⟶ produces(l,o,l)) ⟶ (∀(l : L) . (∃(o : O) . appropriates(l,o)) ⟶ (∃(o : O) . appropriates(l,o) ∧ uses(l,o) ∧ produces(l,o,l)))
~~~

**范围**　在生产关系的两处写入同一个体，表示第 189 页再生产中的自身同一。

**相关校读证明**　[WdL.appropriationTransformsTheObject](../companion/WdL.md#s37) · [WdL.externalConflictInTheInternalProcess](../companion/WdL.md#s38) · [WdL.anotherLivingIndividualAsObject](../companion/WdL.md#s39)

## 在另一活的个体中与自己相联系

[GW 12，189–190 页](<https://hegel.idealismedition.com/text?work=gw-12#page-195>)

> die Verdopplung des Individuums

在类的关系里，外在于个体的东西本身就是一个活的整体。个体在对方继续独立存在时才有自身的确信。直接出现于它面前的还是另一个体，关系于是相互的。

### 1711

概念与条件　[`theGenusInAnotherLivingIndividual`](../../PhilosophyLean/HegelLogicSystem.lean#L668)

若类的关系发生在同类而有别的个体间并且相互，则对处在这种关系中的个体，能指出同一类在它和另一独立个体身上的体现以及双方相互的关系。

~~~text
∀(X, G : 𝒰) (kind : X → G) (related : X → X → Prop) . (∀(x, y : X) . related(x,y) ⟶ kind(x) = kind(y) ∧ x ≠ y) ⟶ (∀(x, y : X) . related(x,y) ⟶ related(y,x)) ⟶ (∀(x : X) . (∃(y : X) . related(x,y)) ⟶ (∃(g : G) (y : X) . kind(x) = g ∧ kind(y) = g ∧ x ≠ y ∧ related(x,y) ∧ related(y,x)))
~~~

**范围**　X 限于仍独立生活的个体。只写直接的类关系中的双重化和相互性。在这里，个体的对象还是另一个活的个体。

## 概念以概念本身为对象

[GW 12，191–192 页](<https://hegel.idealismedition.com/text?work=gw-12#page-197>)

> der Gegenstand des Begriffes der Begriff selbst ist

类的过程又使各个分离的个别性消逝。类在这个否定的统一中回到自身，它的现实本身取得普遍形式。认识一章起首据此说，概念的对象是概念自己。

### 1712

概念与条件　[`theConceptAsItsOwnObject`](../../PhilosophyLean/HegelLogicSystem.lean#L7566)

若认识中的概念在自己之内区别出一个有普遍形式的环节，这个环节又是作为对象的概念自己，那么概念以自己为对象，自身具有普遍形式，并在所区别的环节中以这种形式成为对象。

~~~text
∀(C : 𝒰) (distinguished, objectOf : C → C → Prop) (knowing, universal : C → Prop) . (∀(c : C) . knowing(c) ⟶ (∃(d : C) . distinguished(c,d) ∧ universal(d))) ⟶ (∀(c, d : C) . knowing(c) ⟶ distinguished(c,d) ⟶ universal(d) ⟶ objectOf(c,d) ∧ d = c) ⟶ (∀(c : C) . knowing(c) ⟶ objectOf(c,c) ∧ universal(c) ∧ (∃(d : C) . distinguished(c,d) ∧ objectOf(c,d) ∧ universal(d)))
~~~

**范围**　第二前提取认识一章起首所作的认同。内在的区别由关系表示，在这里与概念的自身同一并存。

## 划分中种的列举与属的范围

[GW 12，215、217–219 页](<https://hegel.idealismedition.com/text?work=gw-12#page-223>)

> alle Arten vollständig aufgeführt werden sollen

原文说即使在六十七种鹦鹉之外再发现十二种，发现的数目也无从说明是否穷尽了属。若先有完整划分，就能在属与种之间传递全称判断。

### 1713

概念与条件　[`byDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L680)

若已有属的完整划分，属中每一项都有某规定，当且仅当各种之内的每一项都有它。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(p : X → Prop) . Requires(genus, p) ↔ (∀(s : S) . Requires(species(s), p)))
~~~

**范围**　从属到种用到每一种都在属内，从各种到属用到穷尽。这个前提正是经验上继续发现若干种还不能提供的。

## 善的实行所遇到的阻碍

[GW 12，231–233 页](<https://hegel.idealismedition.com/text?work=gw-12#page-238>)

> die Ausführung des Guten Hindernissen

善已在主观目的中有效，实行所给的是外在的定在。若固定善的有限性，所预设的客观世界又自行其是，阻力就可能使这个目的无从实行，善停在应当。

### 1714

概念与条件　[`theGoodAndTheWorldItPresupposes`](../../PhilosophyLean/HegelLogicSystem.lean#L691)

若足以阻断实行的障碍使目的在该情境中不能实现，而一项已有效的善的目的在某次尝试中遇到这样的障碍，则有一次它虽有效却未实现，也就并非每次尝试都实现了它。

~~~text
∀(P, W : 𝒰) (valid : P → Prop) (attempt, blocked, carriedOut : P → W → Prop) . (∀(p : P) (w : W) . blocked(p,w) ⟶ ¬carriedOut(p,w)) ⟶ (∀(p : P) . valid(p) ⟶ (∃(w : W) . attempt(p,w) ∧ blocked(p,w)) ⟶ (∃(w : W) . attempt(p,w) ∧ valid(p) ∧ ¬carriedOut(p,w)) ∧ ¬(∀(w : W) . attempt(p,w) ⟶ carriedOut(p,w)))
~~~

**范围**　取第 233 页说的极端情形，即实行已不可能。判断限于把世界预设为独立于目的的这一阶段。

## 行动结果中认识与实践理念的结合

[GW 12，233–236 页](<https://hegel.idealismedition.com/text?work=gw-12#page-240>)

> das Erkennen hergestellt, und mit der praktischen Idee vereinigt

理论认识以现实为所与，实践理念把它看成应受规定的东西。目的改变现实，也就改变了实践起先对现实的规定。结果中所见的现实正是目的实行所得，认识由此同实践理念结合起来。

### 1715

概念与条件　[`cognitionRestoredInTheResultOfAction`](../../PhilosophyLean/HegelLogicSystem.lean#L703)

若这种行动改变现实，在其中实现目的又使现实被设定为自身实有，而认识在这样的现实中把握已实行的目的，那么便有同一现实既是目的实现之处，也是认识把握这目的之处。

~~~text
∀(P, W : 𝒰) (changes, achievedIn, knownIn : P → W → Prop) (objective : W → Prop) . (∀(p : P) (w : W) . changes(p,w) ⟶ achievedIn(p,w) ∧ objective(w)) ⟶ (∀(p : P) (w : W) . objective(w) ⟶ achievedIn(p,w) ⟶ knownIn(p,w)) ⟶ (∀(p : P) . (∃(w : W) . changes(p,w)) ⟶ (∃(w : W) . objective(w) ∧ achievedIn(p,w) ∧ knownIn(p,w)))
~~~

**范围**　第一前提取第 235 页对行动结果的反思，第二前提取认识在这个结果中的恢复。两项都限定在这里的中介已经完成之处。

## 结果包含开端又添一个规定

[GW 12，249–250 页](<https://hegel.idealismedition.com/text?work=gw-12#page-255>)

> das Resultat enthält seinen Anfang

结果含有自己的开端。过程还使它添得一个规定，结果就借这个规定有别于先前的起点。黑格尔把这一面称为内容的扩展，接着又谈每个新规定都是向自身的反思。

### 1716

概念与条件　[`enrichmentOfTheBeginningInItsResult`](../../PhilosophyLean/HegelLogicSystem.lean#L717)

若结果保存自己的开端，并取得一个开端中尚未显出的规定，所得规定又是结果中显出的内容，那么结果虽保存开端，却有别于开端，且有一个在开端处尚未显出的规定。

~~~text
∀(X, D : 𝒰) (result : X → X → Prop) (content, acquired : X → D → Prop) (retains : X → X → Prop) . (∀(a, r : X) . result(a,r) ⟶ retains(r,a)) ⟶ (∀(a, r : X) . result(a,r) ⟶ (∃(d : D) . acquired(r,d) ∧ ¬content(a,d))) ⟶ (∀(r : X) (d : D) . acquired(r,d) ⟶ content(r,d)) ⟶ (∀(a, r : X) . result(a,r) ⟶ retains(r,a) ∧ r ≠ a ∧ (∃(d : D) . content(r,d) ∧ ¬content(a,d)))
~~~

**范围**　把保存开端写成结果对它所含环节的关系。「新」就已经显出的内容而言。

## 向前规定同回溯奠基相合

[GW 12，250–252 页](<https://hegel.idealismedition.com/text?work=gw-12#page-256>)

> das rückwarts gehende Begründen des Anfangs

每一个更进一步的规定也是向自身的反思。开端借从它出发的中介得到根据。黑格尔随即说明，在时间中展开的叙述开头还不能把开端已经推导出来这件事提前说出。

### 1717

概念与条件　[`furtherDeterminationAndGroundingTheBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L730)

若每一个进一步规定都是向自身的反思，这种反思又参与对开端的奠基，那么凡有进一步规定，便可指出同一规定既从开端向前展开，又通过反思给这个开端以根据。

~~~text
∀(X, D : 𝒰) (advance : X → D → Prop) (reflects : D → Prop) (grounds : D → X → Prop) . (∀(a : X) (d : D) . advance(a,d) ⟶ reflects(d)) ⟶ (∀(a : X) (d : D) . advance(a,d) ⟶ reflects(d) ⟶ grounds(d,a)) ⟶ (∀(a : X) . (∃(d : D) . advance(a,d)) ⟶ (∃(d : D) . advance(a,d) ∧ reflects(d) ∧ grounds(d,a)))
~~~

**范围**　回指开端说的是展示它的根据。证明用到第 251 页赋予反思的这一作用。

## 纯粹理念自由地放出自身

[GW 12，252–253 页](<https://hegel.idealismedition.com/text?work=gw-12#page-258>)

> die Idee sich selbst frey entläßt

逻辑学的展开仍在纯粹思想中。理念收回到有的直接性，作为这一形式中的总体就是自然。黑格尔称这种规定为自由地放出自身，随即把规定的自由形式说成空间和时间的外在性。

### 1718

概念与条件　[`natureAsTheFreelyReleasedIdea`](../../PhilosophyLean/HegelLogicSystem.lean#L7740)

若绝对理念是自由的总体，总体在有的直接形式中就是自然，而自由在自然中使规定取得空间和时间的外在形式，那么绝对理念在有的直接形式中既是自然，仍是总体，又有时空的外在形式。

~~~text
∀(I : 𝒰) (absoluteIdea, free, inImmediateBeing, totality, nature, externalInSpaceAndTime : I → Prop) . (∀(i : I) . absoluteIdea(i) ⟶ free(i) ∧ totality(i)) ⟶ (∀(i : I) . totality(i) ⟶ inImmediateBeing(i) ⟶ nature(i)) ⟶ (∀(i : I) . free(i) ⟶ nature(i) ⟶ externalInSpaceAndTime(i)) ⟶ (∀(i : I) . absoluteIdea(i) ⟶ inImmediateBeing(i) ⟶ nature(i) ∧ totality(i) ∧ externalInSpaceAndTime(i))
~~~

**范围**　由自由到这种外在形式的联系明列为第 253 页的前提。黑格尔在此把自由放出自身同先前主观概念向客观性的过渡区分开来。

## 同一律与差异律被各自孤立时

[GW 11，258–260、270 页](<https://hegel.idealismedition.com/text?work=gw-11#page-277>)

> Wenn Alles identisch mit sich ist, so ist es nicht verschieden

黑格尔批评把思维规律逐条开列，各自当作绝对的。依他在这里所说的那种孤立读法，同一就排除差异，于是同一律同承认有差异的另一命题相抵触。

### 1719

概念与条件　[`theReadingThatSeparatesTheLaws`](../../PhilosophyLean/HegelLogicSystem.lean#L6936)

若把自身同一解作排除与任何他物的差异，再说每一项与自身同一，便连有一对有差异的东西也不能承认。

~~~text
∀(A : 𝒰) (selfIdentical : A → Prop) (differs : A → A → Prop) . (∀(x, y : A) . selfIdentical(x) ⟶ ¬differs(x,y)) ⟶ (∀(x : A) . selfIdentical(x)) ⟶ ¬(∃(x, y : A) . differs(x,y))
~~~

**范围**　第一条正是此处所批评的读法。单凭等号的自反性得不到这条排除。

## 经验里的同一伴随差异

[GW 11，263–264 页](<https://hegel.idealismedition.com/text?work=gw-11#page-280>)

> die Erfahrung nicht gelassen wie sie ist

黑格尔考察以经验担保同一律的说法。从具体判断中分析出简单同一时，经验中同时存在的差异已被抽去，原有内容也就有所改变。

### 1720

概念与条件　[`experienceAndAbstractIdentity`](../../PhilosophyLean/HegelLogicSystem.lean#L6944)

若分析所保留的规定都来自经验，分析又将差异抽去，而原来经验中确有差异，就有原先存在、后来不再保留的规定。两边所含不再全同，留下来的仍是原有规定中排除了差异的部分。

~~~text
∀(D : 𝒰) (inExperience, retained, difference : D → Prop) . (∀(d : D) . retained(d) ⟶ inExperience(d)) ⟶ (∀(d : D) . difference(d) ⟶ ¬retained(d)) ⟶ (∃(d : D) . inExperience(d) ∧ difference(d)) ⟶ (∃(d : D) . inExperience(d) ∧ ¬retained(d)) ∧ ¬(∀(d : D) . inExperience(d) ↔ retained(d)) ∧ (∀(d : D) . retained(d) ⟶ inExperience(d) ∧ ¬difference(d))
~~~

**范围**　按原文这一种从具体应用中抽出同一的分析方式立式。经验同时含有差异是黑格尔在这里所持的看法。

## 向东一小时，向西一小时

[GW 11，276–277 页](<https://hegel.idealismedition.com/text?work=gw-11#page-293>)

> Eine Stunde Wegs nach Osten

向东走了一段路再原路返回，朝东走出的那段位移就抵消了。所走的是同一段路。若数两次所费的功夫或时间，则有两份。

### 1721

例证　[`oneRoad`](../../PhilosophyLean/HegelLogicSystem.lean#L6958)

正长 d 减去自身得零，加到自身得两倍。零小于 d，d 又小于两倍。

~~~text
∀(d : ℕ) . 0 < d ⟶ d ∸ d = 0 ∧ d + d = 2 · d ∧ d ∸ d < d ∧ d < d + d
~~~

**范围**　用等长的往返路段分计位移、同一段路和两次行程。功夫和时间是原文另举的两次支出。

## 负数乘正数与正数乘负数

[GW 11，277–278 页](<https://hegel.idealismedition.com/text?work=gw-11#page-295>)

> die bestimmtere Bedeutung von Positivem und Negativem

若只说正负互为对方，颠倒数目和单位的位置就容易推错符号。黑格尔写出两种次序，指出负号使所取的量变号，正号没有这个作用。

### 1722

例证　[`signsInMultiplication`](../../PhilosophyLean/HegelLogicSystem.lean#L6963)

a 为正整数时，负 a 乘 a 与 a 乘负 a 都得负的 a²。后一式不能算成正的 a²。两个负 a 相乘则为正的 a²。

~~~text
∀(a : ℤ) . 0 < a ⟶ (−a) · a = −(a · a) ∧ a · (−a) = −(a · a) ∧ a · (−a) ≠ a · a ∧ (−a) · (−a) = a · a
~~~

**范围**　用整数乘法核算第 278 页明举的两种次序及其错误推论。原文对数目、单位和正负规定的解释另有一步。

## 上下、左右的关系规定

[GW 11，288 页](<https://hegel.idealismedition.com/text?work=gw-11#page-305>)

> Oben ist bestimmt nur diß, nicht Unten zu seyn

说某处是上，它与下面有别，同时只有对着一个下面才成其为上。拿去这个关系，余下的还可以是地点，却失去了上、下的规定。

### 1723

概念与条件　[`aboveAndBelowInOneRelation`](../../PhilosophyLean/HegelLogicSystem.lean#L6972)

若上、下各由同一个「在……上方」关系中的位置规定，且没有地点在自身上方，那么给一个上，就有与它有别并同它相对的下。给一个下也就有相对的上。

~~~text
∀(P : 𝒰) (above : P → P → Prop) (upper, lower : P → Prop) . (∀(x : P) . upper(x) ↔ (∃(y : P) . above(x,y))) ⟶ (∀(y : P) . lower(y) ↔ (∃(x : P) . above(x,y))) ⟶ (∀(x : P) . ¬above(x,x)) ⟶ (∀(x : P) . upper(x) ⟶ (∃(y : P) . lower(y) ∧ x ≠ y ∧ above(x,y))) ∧ (∀(y : P) . lower(y) ⟶ (∃(x : P) . upper(x) ∧ x ≠ y ∧ above(x,y)))
~~~

**范围**　区别限在同一次关系中。一处地点可以对这处在上、对另一处在下。

## 无辜者也可缺少德性

[GW 11，284 页](<https://hegel.idealismedition.com/text?work=gw-11#page-301>)

> auch die Unschuld ist dieser Mangel

原文说德性包含同恶的斗争。恶习又有主动同善相抗的规定。只取缺少德性这一点，无辜也有此缺少。

### 1724

推论　[`lackIsNotVice`](../../PhilosophyLean/HegelLogicSystem.lean#L6988)

若有一例既无德性也无恶习，则由无德性不能普遍推出有恶习。

~~~text
∀(X : 𝒰) (virtue, vice : X → Prop) (x : X) . ¬virtue(x) ∧ ¬vice(x) ⟶ ¬Requires(λ(y : X) . ¬virtue(y), vice)
~~~

**范围**　原文以无辜举例。这个推论只取缺少这一层，恶习积极同善相抗的规定还须另说。

## 所见所触是一定的质料

[GW 11，297–299 页](<https://hegel.idealismedition.com/text?work=gw-11#page-314>)

> eine Einheit der Materie und der Form

抽去一个东西的一切形式，留下无规定的质料。黑格尔接着说，能看见、触到的已是一定的质料，因而已有形式。随后他才说形式自身怎样归入这个基础。

### 1725

推论　[`seeingDeterminateMatter`](../../PhilosophyLean/HegelLogicSystem.lean#L7009)

若可见或可触的都是一定的质料，而一定的质料已有形式，那么可见或可触的质料都有形式。抽掉一切形式后所余的质料本身便不能看见，也不能触到。

~~~text
∀(M, F : 𝒰) (seen, felt, determinate, abstractMatter : M → Prop) (hasForm : M → F → Prop) . (∀(m : M) . seen(m) ∨ felt(m) ⟶ determinate(m)) ⟶ (∀(m : M) . determinate(m) ⟶ (∃(f : F) . hasForm(m,f))) ⟶ (∀(m : M) . abstractMatter(m) ⟶ ¬(∃(f : F) . hasForm(m,f))) ⟶ (∀(m : M) . seen(m) ∨ felt(m) ⟶ (∃(f : F) . hasForm(m,f)) ∧ ¬abstractMatter(m)) ∧ (∀(m : M) . abstractMatter(m) ⟶ ¬seen(m) ∧ ¬felt(m))
~~~

**范围**　两个谓词都表示感知的可能。取第 297 页括号中的说明。后文还要说明形式和质料相互预设以及彼此规定的运动。

## 房屋的地基与下落的石头

[GW 11，309 页](<https://hegel.idealismedition.com/text?work=gw-11#page-326>)

> Grund, daß ein Haus steht

房屋立在基础上，石头向下落，二者都以重为根据。重自身并未规定房屋怎样安排才成为居室，也未规定石头先前在什么位置。

### 1726

概念与条件　[`theWeightOfHouseAndStone`](../../PhilosophyLean/HegelLogicSystem.lean#L7022)

房屋与石头都有重。居室的那种安排见于房屋而不见于这块石头。若仅凭重就有根据的规定须见于一切重物，那么二者有别，居室安排虽与重同见于房屋，单凭重仍不能给它以根据。

~~~text
∀(X, D : 𝒰) (heavy : X → Prop) (has : X → D → Prop) (groundedInWeight : D → Prop) (house, stone : X) (arrangement : D) . heavy(house) ⟶ heavy(stone) ⟶ has(house,arrangement) ⟶ ¬has(stone,arrangement) ⟶ (∀(d : D) . groundedInWeight(d) ⟶ (∀(x : X) . heavy(x) ⟶ has(x,d))) ⟶ house ≠ stone ∧ ¬groundedInWeight(arrangement) ∧ (∃(x : X) . heavy(x) ∧ has(x,arrangement) ∧ ¬groundedInWeight(arrangement))
~~~

**范围**　用同页的房屋和石头说明「单凭重」这个条件。把居室的安排限于房屋，把充分根据读成在一切具此根据者上成立。

## 刑罚的报偿、警戒与改善

[GW 11，310–311 页](<https://hegel.idealismedition.com/text?work=gw-11#page-327>)

> Die Strafe z. B. hat die mannichfaltigen Bestimmungen

刑罚有报偿、警戒、使犯罪者改过等规定。取其中一项作根据时，其他规定仍同它联结在刑罚这一整体中。黑格尔说，另几项并不就有了以这一项为根据的关系。

### 1727

概念与条件　[`severalGroundsOfPunishment`](../../PhilosophyLean/HegelLogicSystem.lean#L7035)

取报偿作刑罚的根据。若与它联结的其他规定并不以它为根据，而警戒正是一项这样的规定，就有了同属刑罚、又不能由所取根据说明的一项内容。因此单凭报偿未能说明刑罚的一切规定。

~~~text
∀(D : 𝒰) (inPunishment, takenAsGround : D → Prop) (grounds : D → D → Prop) (retribution, deterrence : D) . inPunishment(retribution) ⟶ inPunishment(deterrence) ⟶ retribution ≠ deterrence ⟶ takenAsGround(retribution) ⟶ (∀(d : D) . inPunishment(d) ⟶ d ≠ retribution ⟶ ¬grounds(retribution,d)) ⟶ (∃(g, d : D) . takenAsGround(g) ∧ inPunishment(g) ∧ inPunishment(d) ∧ ¬grounds(g,d)) ∧ ¬(∀(d : D) . inPunishment(d) ⟶ grounds(retribution,d))
~~~

**范围**　选取报偿只是顺着原文列举的几项之一。未以它为根据这一点也取自原文，不能只凭规定有别就推出。

## 性质须在相应的他物上表现

[GW 11，330–331 页](<https://hegel.idealismedition.com/text?work=gw-11#page-347>)

> unter der Bedingung einer entsprechenden Beschaffenheit

物以特有的方式在别物上发生作用，只有别物也具备相应的情状，这项性质才表现出来。性质在这样的为他关系中仍是物自己的规定。

### 1728

推论　[`propertyInRelationToAnotherThing`](../../PhilosophyLean/HegelLogicSystem.lean#L7047)

若性质表现时，物本身具有该性质，他物也具备相应情状，那么他物的情状不相应时便没有这次表现。若确有表现，则物本身有这项性质，也有具相应情状的他物。

~~~text
∀(X, P : 𝒰) (shows : X → P → X → Prop) (possesses, suited : X → P → Prop) . (∀(x, y : X) (p : P) . shows(x,p,y) ⟶ x ≠ y ∧ possesses(x,p) ∧ suited(y,p)) ⟶ (∀(x, y : X) (p : P) . ¬suited(y,p) ⟶ ¬shows(x,p,y)) ∧ (∀(x : X) (p : P) . (∃(y : X) . shows(x,p,y)) ⟶ possesses(x,p) ∧ (∃(y : X) . x ≠ y ∧ suited(y,p)))
~~~

**范围**　他物与此物相异并具相应情状是必要条件。没有把「只在这种条件下」译成「一有这种条件就」。

## 一种质料贯入另一种质料时也被贯入

[GW 11，338–339 页](<https://hegel.idealismedition.com/text?work=gw-11#page-356>)

> das Durchdringende in demselben Puncte auch durchdrungen ist

黑格尔先谈孔隙和微粒，继而提到水汽在空气里的扩散。他把论点推进到同一点，若两种质料各自连续，又在同一处，贯入者在这里也成了被贯入者。

### 1729

概念与条件　[`matterAtTheSamePoint`](../../PhilosophyLean/HegelLogicSystem.lean#L7058)

若相异的质料同在一点就算一方贯入另一方，且这两种质料确有共有的一点，那么在同一点上二者彼此贯入，所占的位置不可能处处相离。

~~~text
∀(M, P : 𝒰) (occupies : M → P → Prop) (penetrates : M → M → P → Prop) (a, b : M) . a ≠ b ⟶ (∀(x, y : M) (p : P) . x ≠ y ⟶ occupies(x,p) ⟶ occupies(y,p) ⟶ penetrates(x,y,p)) ⟶ (∃(p : P) . occupies(a,p) ∧ occupies(b,p)) ⟶ (∃(p : P) . penetrates(a,b,p) ∧ penetrates(b,a,p)) ∧ ¬(∀(p : P) . occupies(a,p) ⟶ ¬occupies(b,p))
~~~

**范围**　同一点是原文对物的进一步规定，比在同一容积中扩散更强。水汽与空气的例子本身只说到后一层。

## 规律中路程与时间的联系

[GW 11，346–347 页](<https://hegel.idealismedition.com/text?work=gw-11#page-363>)

> die durchloffenen Räume verhalten sich wie die Quadrate der verflossenen Zeiten

黑格尔再取落体举例。时间、路程作为运动的两项都在这里。走过的路程何以按时间的平方成比，他说从经验知道这个规律之后还须证明。

### 1730

概念与条件　[`theProportionInTheLawOfFall`](../../PhilosophyLean/HegelLogicSystem.lean#L7070)

正整数时间上，路程如时间的平方成比，按交叉相乘来读，等价于任一时刻所走路程为单位时间所走路程乘这个时刻计数的平方。

~~~text
∀(s : ℕ → ℕ) . (∀(t, u : ℕ) . 0 < t ⟶ 0 < u ⟶ s(t) · u ^ 2 = s(u) · t ^ 2) ↔ (∀(t : ℕ) . 0 < t ⟶ s(t) = s(1) · t ^ 2)
~~~

**范围**　用一作比较的时间就定出了系数。这是改写已知的规律。黑格尔在这里说，规律自身还没有给出它何以必然的证明。

## 颠倒的世界仍有现象的形式

[GW 11，350–352 页](<https://hegel.idealismedition.com/text?work=gw-11#page-368>)

> selbst erscheinende Welt

黑格尔先举磁极、电性为例，把现象世界中的正与自在自为世界中的负相应。再看这种相应，自在自为世界也只在同它的另一方的关系中成立，从而本身带有现象的形式。

### 1731

概念与条件　[`theInversionOfTheTwoWorlds`](../../PhilosophyLean/HegelLogicSystem.lean#L7083)

若两世界各凭另一方而持存，凭另一方持存呈现出现象的形式，而经由同样依存于自己的另一方返回就取得本质性，那么两边都各有现象与本质的规定。

~~~text
∀(W : 𝒰) (standsThrough : W → W → Prop) (appearing, essential : W → Prop) (manifest, inverted : W) . (∀(w, v : W) . standsThrough(w,v) ⟶ appearing(w)) ⟶ (∀(w, v : W) . standsThrough(w,v) ⟶ standsThrough(v,w) ⟶ essential(w)) ⟶ standsThrough(manifest,inverted) ⟶ standsThrough(inverted,manifest) ⟶ (appearing(manifest) ∧ essential(manifest)) ∧ (essential(inverted) ∧ appearing(inverted))
~~~

**范围**　把通过同样依赖自身的对方而返回读作本质性，是第 351 页的论证环节。磁极、电性的颠倒只是开头的例子。

## 部分被看作独立者时又成了全体

[GW 11，358–359 页](<https://hegel.idealismedition.com/text?work=gw-11#page-376>)

> Der Theil aber so für sich

部分唯有对全体才是部分。若把它独自拿出来，正要抛开这层关系。黑格尔说，在只许有全体或部分两种规定的这个考察中，它就又被当作全体，于是又有部分。

### 1732

概念与条件　[`aPartTakenOnItsOwnBecomesWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L7095)

若部分之为部分须有对全体的关系，把一个成分独立来看却撇去这层关系，而且在此只许全体、部分两种规定，那么原先的成分在这一考察下已不再是部分，只能是全体。若全体总有部分，它就又有部分。

~~~text
∀(X : 𝒰) (whole, part, onItsOwn, relatedToWhole : X → Prop) (hasPart : X → X → Prop) . (∀(x : X) . part(x) ⟶ relatedToWhole(x)) ⟶ (∀(x : X) . onItsOwn(x) ⟶ ¬relatedToWhole(x) ∧ (whole(x) ∨ part(x))) ⟶ (∀(x : X) . whole(x) ⟶ (∃(y : X) . hasPart(x,y))) ⟶ (∀(x, y : X) . hasPart(x,y) ⟶ onItsOwn(y) ⟶ ¬part(y) ∧ whole(y) ∧ (∃(z : X) . hasPart(y,z)))
~~~

**范围**　先前所属的全体与独立考察时的地位分别写出。只留两种规定是黑格尔解释这个进展时明列的条件。

## 每一力都引起它所受到的激发

[GW 11，362–364 页](<https://hegel.idealismedition.com/text?work=gw-11#page-380>)

> der Anstoß, den sie erhält, ist von ihr selbst sollicitirt

一力似乎只给出刺激，另一力只承受。黑格尔说前一力只有在自身被激发时才激发另一力。后者又正以这种激发为自己的活动。

### 1733

推论　[`eachForceSolicitsItsSolicitation`](../../PhilosophyLean/HegelLogicSystem.lean#L7108)

若一力只有受对方激发才激发对方，这种既激发又被激发的关系就是力通过对方而活动，那么从一方激发另一方出发，可推出双方都激发、都受激发，也都通过对方而活动。

~~~text
∀(F : 𝒰) (solicits, solicitedBy, actsThrough : F → F → Prop) . (∀(x, y : F) . solicits(x,y) ⟶ solicitedBy(x,y)) ⟶ (∀(x, y : F) . solicitedBy(x,y) ⟶ solicits(y,x)) ⟶ (∀(x, y : F) . solicits(x,y) ⟶ solicitedBy(x,y) ⟶ actsThrough(x,y)) ⟶ (∀(x, y : F) . solicits(x,y) ⟶ solicitedBy(x,y) ∧ solicits(y,x) ∧ solicitedBy(y,x) ∧ actsThrough(x,y) ∧ actsThrough(y,x))
~~~

**范围**　互相激发限在同一对力上。第 363 页以此说明每一力所受刺激同自身表现的联系。

## 实在必然性已在形式中包含偶然性

[GW 11，388–389 页](<https://hegel.idealismedition.com/text?work=gw-11#page-406>)

> auch in der Form der realen Nothwendigkeit ist die Zufälligkeit enthalten

实在必然性所预设的现实，正以另一件事的可能性的地位出现。这样，现实与可能彼此外在的关系也进到了必然性的形式中。

### 1734

概念与条件　[`contingencyWithinRealNecessity`](../../PhilosophyLean/HegelLogicSystem.lean#L7138)

若实在必然性预设了一种同时又是他物之可能性的现实，而这种现实具有偶然性，那么实在必然性就有一个偶然的前提。若这样的预设使偶然性也进入形式，实在必然性的形式中便已含有偶然性。

~~~text
∀(N, C : 𝒰) (realNecessity, contingencyInForm : N → Prop) (presupposes : N → C → Prop) (actual, possibilityOfAnother, contingent : C → Prop) . (∀(n : N) . realNecessity(n) ⟶ (∃(c : C) . presupposes(n,c) ∧ actual(c) ∧ possibilityOfAnother(c))) ⟶ (∀(c : C) . actual(c) ⟶ possibilityOfAnother(c) ⟶ contingent(c)) ⟶ (∀(n : N) (c : C) . presupposes(n,c) ⟶ contingent(c) ⟶ contingencyInForm(n)) ⟶ (∀(n : N) . realNecessity(n) ⟶ (∃(c : C) . presupposes(n,c) ∧ contingent(c)) ∧ contingencyInForm(n))
~~~

**范围**　区别地列出从现实兼为他物的可能性到偶然性，以及偶然的前提进入形式这两步。原文还另说内容本身有限制。

## 有限的原因本身也是结果

[GW 11，402–403 页](<https://hegel.idealismedition.com/text?work=gw-11#page-420>)

> Warum hat die Ursache wieder eine Ursache

黑格尔在这里问，原因何以又有原因。刚才作为原因的那一方本身是有限的规定，因而有被设定性。作为结果，便须回溯它的原因。

### 1735

推论　[`finiteCauseInTurnAnEffect`](../../PhilosophyLean/HegelLogicSystem.lean#L7152)

若在有限因果关系中原因都是有限规定，因而是被设定的，又就这点成了结果，而结果又各有原因，那么先取的原因本身是结果，还有一个以它为结果的原因。后者也仍是结果。

~~~text
∀(X : 𝒰) (causes : X → X → Prop) (finite, posited, effect : X → Prop) . (∀(x, y : X) . causes(x,y) ⟶ finite(x)) ⟶ (∀(x : X) . finite(x) ⟶ posited(x)) ⟶ (∀(x : X) . posited(x) ⟶ effect(x)) ⟶ (∀(x : X) . effect(x) ⟶ (∃(z : X) . causes(z,x))) ⟶ (∀(x, y : X) . causes(x,y) ⟶ effect(x) ∧ (∃(z : X) . causes(z,x) ∧ effect(z)))
~~~

**范围**　从有限到被设定、再到结果，是书中说明何以还要追溯原因的两步。未加上各个原因必须互异的要求。

## 实体向概念的过渡与对斯宾诺莎的反驳

[GW 12，12–15 页](<https://hegel.idealismedition.com/text?work=gw-12#page-20>)

> in den Umkreis seiner Stärke

实体关系从本质的运动中产生。它自身的必然性显露出来，概念便作为实体的真理出现。黑格尔说，这样先承认实体立场的必然性、再由它自身上升，才是对斯宾诺莎的反驳。

### 1736

概念与条件　[`substanceInTheGenesisOfTheConcept`](../../PhilosophyLean/HegelLogicSystem.lean#L7186)

若实体立场有其本质性和必然性，且能由自身发展到更高的概念立场，那么依黑格尔所说的条件，实体立场既有本质性和必然性，又在这种发展中得到了内在的反驳。

~~~text
∀(S : 𝒰) (essential, necessary, higher, refutedFromWithin : S → Prop) (developsInto : S → S → Prop) (substance, concept : S) . essential(substance) ⟶ necessary(substance) ⟶ developsInto(substance,concept) ⟶ higher(concept) ⟶ (∀(s : S) . essential(s) ⟶ necessary(s) ⟶ (∃(t : S) . developsInto(s,t) ∧ higher(t)) ⟶ refutedFromWithin(s)) ⟶ essential(substance) ∧ necessary(substance) ∧ refutedFromWithin(substance)
~~~

**范围**　developsInto 专指内在发展，higher 相对于实体立场而言。实体自身向概念的过渡取自《本质论》末尾。本项说明黑格尔给「反驳」的具体意义。

## 符合须有两项

[GW 12，26–27 页](<https://hegel.idealismedition.com/text?work=gw-12#page-32>)

> da zur Uebereinstimmung wesentlich Zwey gehören

黑格尔引康德关于真理的名义解释和一般标志的讨论，接着将符合这一点用于形式本身。倘若形式抽掉所有内容，连对象也没有，它就缺少符合所需的另一项。

### 1737

概念与条件　[`emptyFormAndAgreement`](../../PhilosophyLean/HegelLogicSystem.lean#L7198)

若真理要求知识同对象相合，符合又须有知识的对象，那么撇去一切对象的空形式便无从有所符合，也无从在这个意义上为真。

~~~text
∀(K, O : 𝒰) (trueKnowledge, emptyForm : K → Prop) (hasObject, agrees : K → O → Prop) . (∀(k : K) . trueKnowledge(k) ⟶ (∃(o : O) . agrees(k,o))) ⟶ (∀(k : K) (o : O) . agrees(k,o) ⟶ hasObject(k,o)) ⟶ (∀(k : K) . emptyForm(k) ⟶ ¬(∃(o : O) . hasObject(k,o))) ⟶ (∀(k : K) . emptyForm(k) ⟶ ¬(∃(o : O) . agrees(k,o)) ∧ ¬trueKnowledge(k))
~~~

**范围**　这里推的是黑格尔对空形式的判断。康德原文分别讨论内容方面的普遍标志和形式方面的必要条件，见《纯粹理性批判》AA III 79–80 页。

## 同一属在它的诸种中

[GW 12，37–38 页](<https://hegel.idealismedition.com/text?work=gw-12#page-42>)

> die Gattung ist unverändert in ihren Arten

特殊者包含构成它的普遍性。一个种同另一个种有别，属却贯穿这些种。黑格尔接着还要区别种的简单齐全同普遍者自身的规定。

### 1738

概念与条件　[`theSameGenusInItsSpecies`](../../PhilosophyLean/HegelLogicSystem.lean#L7209)

若各种都在同一属内，不同的种又互相排斥，那么分属两种的两个个体都在这个属内，却各不属于对方的种。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . (∀(s : S) (x : X) . species(s,x) ⟶ genus(x)) ⟶ (∀(s, t : S) (x : X) . species(s,x) ⟶ species(t,x) ⟶ s = t) ⟶ (∀(s, t : S) (x, y : X) . s ≠ t ⟶ species(s,x) ⟶ species(t,y) ⟶ genus(x) ∧ genus(y) ∧ ¬species(t,x) ∧ ¬species(s,y))
~~~

**范围**　这里只推已经划分后的外延关系。第 38 页还须从普遍者本身说出差别怎样产生。

## 图形的外在关系与概念的规定

[GW 12，47–48 页](<https://hegel.idealismedition.com/text?work=gw-12#page-52>)

> die unterschiedene Bestimmtheit der einen Seite

黑格尔提到欧拉、朗贝尔用线和图形表示概念。他说概念一方的有别规定也内在于另一方，线与线的规定却彼此外在。图示遇到的困难由此而来。

### 1739

概念与条件　[`whatTheDiagramLeavesExternal`](../../PhilosophyLean/HegelLogicSystem.lean#L7220)

若一方概念环节所具有的规定也内在于另一方，而它对图中的另一方仍是外在的，则后一概念环节有此内在规定，图示却未能保存全部这类规定。

~~~text
∀(C, F, D : 𝒰) (internal : C → D → Prop) (intrinsicToFigure : F → D → Prop) (draw : C → F) (x, y : C) (d : D) . internal(x,d) ⟶ (internal(x,d) ⟶ internal(y,d)) ⟶ ¬intrinsicToFigure(draw(y),d) ⟶ internal(y,d) ∧ ¬(∀(z : C) (p : D) . internal(z,p) ⟶ intrinsicToFigure(draw(z),p))
~~~

**范围**　把规定外在于图形这一点列作前提，取自黑格尔对这里所讨论的表示法的判断。结论限定于具有此种情形的图示。

## 「玫瑰是香的」

[GW 12，61–62 页](<https://hegel.idealismedition.com/text?work=gw-12#page-67>)

> die Rose ist wohlriechend

香只是玫瑰许多性质中的一种。拿来作谓词，把它从同主词长在一起的许多规定中抽出来。而在这句判断里，香又正是这朵玫瑰的香。

### 1740

推论　[`fragranceOfTheRose`](../../PhilosophyLean/HegelLogicSystem.lean#L7231)

若香是玫瑰的一个规定，这个谓词只说出香，而玫瑰还有别的性质，那么谓词所说出的确属玫瑰，却还有玫瑰的规定未被它说出。

~~~text
∀(D : 𝒰) (ofRose, expressed : D → Prop) (fragrance : D) . ofRose(fragrance) ⟶ (∀(d : D) . expressed(d) ↔ d = fragrance) ⟶ (∃(d : D) . ofRose(d) ∧ d ≠ fragrance) ⟶ (∀(d : D) . expressed(d) ⟶ ofRose(d)) ∧ (∃(d : D) . ofRose(d) ∧ ¬expressed(d)) ∧ expressed(fragrance)
~~~

**范围**　论域取具体事物的规定。以谓词只说出其中一项表达黑格尔所说的个别化。

## 玫瑰不红时保留了颜色的领域

[GW 12，68–70 页](<https://hegel.idealismedition.com/text?work=gw-12#page-73>)

> die allgemeine Sphäre, die Farbe, ist erhalten

在「玫瑰不红」中，黑格尔明说已经假定玫瑰有颜色。否定了红，仍留下某种颜色。说「玫瑰不是象」时连谓词的一般领域也未保留。

### 1741

推论　[`anotherColourOfTheRose`](../../PhilosophyLean/HegelLogicSystem.lean#L7242)

已经假定玫瑰有一种颜色。若它不红，就有异于红的颜色属于它。

~~~text
∀(C : 𝒰) (hasColour : C → Prop) (red : C) . (∃(c : C) . hasColour(c)) ⟶ ¬hasColour(red) ⟶ (∃(c : C) . c ≠ red ∧ hasColour(c))
~~~

**范围**　颜色存在是原文明说的预设。没有列举一套完整色表，也没有限定只能有一种颜色。

## 「一些人幸福」的特称限制

[GW 12，73 页](<https://hegel.idealismedition.com/text?work=gw-12#page-78>)

> einige Menschen sind nicht glückseelig

黑格尔从「一些人幸福」说到紧接着的「一些人不幸福」。他说这种判断同时有肯定与否定。「一些」在这里带着没有遍及全体的限制。

### 1742

概念与条件　[`particularJudgementIncludesItsRestriction`](../../PhilosophyLean/HegelLogicSystem.lean#L7252)

若有人幸福而又并非人人幸福，就有两位相异的人，一位幸福，一位不幸福。

~~~text
∀(X : 𝒰) (person, happy : X → Prop) . (∃(x : X) . person(x) ∧ happy(x)) ⟶ ¬(∀(x : X) . person(x) ⟶ happy(x)) ⟶ (∃(x, y : X) . person(x) ∧ person(y) ∧ happy(x) ∧ ¬happy(y) ∧ x ≠ y)
~~~

**范围**　把这里特称所含的「没有遍及全体」明列为另一个前提。从并非人人到有人不，用经典反证。

**相关校读证明**　[WdL.properSome](../companion/WdL.md#s40) · [WdL.twoSubjects](../companion/WdL.md#s41) · [WdL.firstMissing](../companion/WdL.md#s43) · [WdL.strengthOfWitness](../companion/WdL.md#s44)

## 从二项式到多项式，重复使用同一条规则

[GW 12，74–75 页](<https://hegel.idealismedition.com/text?work=gw-12#page-80>)

> eine und dieselbe Function zu Grunde liegen bleibt

黑格尔把「凡」与项数的增加分开。若每次从前项得到下一项都用同一条规则，那么二项间已经说明的方法，继续展开时只是重复运用。

### 1743

例证　[`theSameRuleForFurtherTerms`](../../PhilosophyLean/HegelLogicSystem.lean#L7266)

若同一变换 f 使两种逐项规则相合，两边的首项也相合，以后每步都照各自的同一规则从前项得到后项，那么两列各项经 f 逐项相合。

~~~text
∀(A, B : 𝒰) (step : A → A) (next : B → B) (f : A → B) (a : ℕ → A) (b : ℕ → B) . (∀(x : A) . f(step(x)) = next(f(x))) ⟶ f(a(0)) = b(0) ⟶ (∀(n : ℕ) . a(n+1) = step(a(n))) ⟶ (∀(n : ℕ) . b(n+1) = next(b(n))) ⟶ (∀(n : ℕ) . f(a(n)) = b(n))
~~~

**范围**　以递推写出原文限定的情形，即一项依赖另一项的关系始终相同。每步用到规则的一般性。这里未展开某个特定多项式。

## 假言判断设定两端之间的联系

[GW 12，79、121–122 页](<https://hegel.idealismedition.com/text?work=gw-12#page-84>)

> nur der Zusammenhang der Extreme ist gesetzt

「若 A 有，B 就有。」黑格尔说这里肯定了联系，还没有断定 A 有或 B 有。到假言推论时，A 有被另作一项前提提出来。

### 1744

概念与条件　[`whatTheHypotheticalJudgementPosits`](../../PhilosophyLean/HegelLogicSystem.lean#L7279)

给定「若 A 则 B」，再肯定 A 并保留这个联系，就等于 A 与 B 都成立。若 B 不成立，A 也不能成立。

~~~text
∀(P, Q : Prop) . (P ⟶ Q) ⟶ ((P ∧ (P ⟶ Q)) ↔ (P ∧ Q)) ∧ (¬Q ⟶ ¬P)
~~~

**范围**　联系先按蕴涵读。前件的成立须另外给出，正如后文假言推论的小前提。联系的必然性没有由此得到证明。

## 主词的性状给评断以根据

[GW 12，86–89 页](<https://hegel.idealismedition.com/text?work=gw-12#page-92>)

> enthält den Grund

前一句只把评断联到主词上。主词再展开为这件事物的应当与性状，性状怎样合乎所应有的规定，才把主词和谓词联接起来。

### 1745

概念与条件　[`theGroundInTheSubjectsConstitution`](../../PhilosophyLean/HegelLogicSystem.lean#L7286)

按性状合乎一切应有规定来读「好」，符合便可给肯定判断以根据。若此物好而彼物不合这项评断，且彼物应有的规定此物也都应有，则有一项彼物应有的规定，此物有而彼物没有。

~~~text
∀(X, D : 𝒰) (ought, constitution : X → D → Prop) (good : X → Prop) (x : X) . (∀(a : X) . good(a) ↔ (∀(d : D) . ought(a,d) ⟶ constitution(a,d))) ⟶ ((∀(d : D) . ought(x,d) ⟶ constitution(x,d)) ⟶ good(x)) ∧ (∀(y : X) . good(x) ⟶ ¬good(y) ⟶ (∀(d : D) . ought(y,d) ⟶ ought(x,d)) ⟶ (∃(d : D) . ought(y,d) ∧ constitution(x,d) ∧ ¬constitution(y,d)))
~~~

**范围**　借前面的房屋例把性状之别具体写出。两物所应具备的规定之间的包含关系是比较时另需的条件。

## 涂蓝又涂黄的墙

[GW 12，95–96 页](<https://hegel.idealismedition.com/text?work=gw-12#page-101>)

> eine Wand blau angestrichen worden

这堵墙曾漆成蓝色，以此为中项，单独看会推出蓝色。墙上若又涂过黄漆，单取这个中项会推出黄色。墙却可能显为绿色。质的规定有许多，取哪一种居中还带着偶然性。

### 1746

概念与条件　[`theRepaintedWall`](../../PhilosophyLean/HegelLogicSystem.lean#L7301)

若同一堵墙涂过蓝漆又涂过黄漆，现呈绿色，且绿与蓝、黄各异，则由涂过蓝漆一概推出现呈蓝色、由涂过黄漆一概推出现呈黄色，都有反例。

~~~text
∀(X, C : 𝒰) (painted : X → C → Prop) (appears : X → C) (w : X) (blue, yellow, green : C) . painted(w,blue) ⟶ painted(w,yellow) ⟶ appears(w) = green ⟶ green ≠ blue ⟶ green ≠ yellow ⟶ ¬(∀(x : X) . painted(x,blue) ⟶ appears(x) = blue) ∧ ¬(∀(x : X) . painted(x,yellow) ⟶ appears(x) = yellow)
~~~

**范围**　原文说墙可能为绿。证明只在这一情形下考察分别取两个中项的推论。

## 第三格中的否定前提和否定结论

[GW 12，102–104 页](<https://hegel.idealismedition.com/text?work=gw-12#page-108>)

> aber die Conclusion nothwendig negativ

以普遍者为中项，一端受它涵摄，另一端与它相斥。黑格尔说明，否定判断中交换主词和谓词不影响排斥，因此在此格里也能交换两端。

### 1747

推论　[`negativeConclusionOfTheThirdFigure`](../../PhilosophyLean/HegelLogicSystem.lean#L7311)

凡 E 都是 A，凡 B 都不是 A，于是凡 E 都不是 B，凡 B 都不是 E。

~~~text
∀(X : 𝒰) (e, a, b : X → Prop) . (∀(x : X) . e(x) ⟶ a(x)) ⟶ (∀(x : X) . b(x) ⟶ ¬a(x)) ⟶ (∀(x : X) . e(x) ⟶ ¬b(x)) ∧ (∀(x : X) . b(x) ⟶ ¬e(x))
~~~

**范围**　用个体所属的范围解释涵摄，写出否定关系的换位。

## 三角形和正方形相等

[GW 12，104–105 页](<https://hegel.idealismedition.com/text?work=gw-12#page-110>)

> ein Dreyeck wird einem Quadrate gleich gesetzt

数学推论保留量的相等或不等，抽去了形的区别。黑格尔举三角形同正方形相等为例，说明这个看似直接的推论已经预先作了抽象。

### 1748

概念与条件　[`triangleAndSquareEqualInMagnitude`](../../PhilosophyLean/HegelLogicSystem.lean#L7319)

三角形和正方形的量各等于同一个第三项的量，且形不同，则它们量相等而仍为有别的图形。

~~~text
∀(X, S : 𝒰) (size : X → ℕ) (shape : X → S) (triangle, square, middle : X) . size(triangle) = size(middle) ⟶ size(square) = size(middle) ⟶ shape(triangle) ≠ shape(square) ⟶ size(triangle) = size(square) ∧ triangle ≠ square
~~~

**范围**　形异由例子给出。以自然数记录比较的量，沿用前面数学推论的结果。

## 普卢凯演算中「人」所受的限定

[GW 12，110 页](<https://hegel.idealismedition.com/text?work=gw-12#page-115>)

> nur diejenigen Menschen bedeuten, welche Christen sind

黑格尔转述普卢凯把「所有基督徒都是人」中的谓词限于那些是基督徒的人。他在结论后加上括注，把所否定的范围明写出来。这种限制使演算只重复了原先对主词的规定。

### 1749

概念与条件　[`humanityRestrictedByTheSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L7328)

按所引例子的两个前提，基督徒都是人，例中犹太人不属基督徒。于是「既是人又是基督徒」与「是基督徒」同范围。例中对犹太人否定的是这个受限谓词。

~~~text
∀(X : 𝒰) (christian, human, jewish : X → Prop) . (∀(x : X) . christian(x) ⟶ human(x)) ⟶ (∀(x : X) . jewish(x) ⟶ ¬christian(x)) ⟶ (∀(x : X) . christian(x) ↔ human(x) ∧ christian(x)) ∧ (∀(x : X) . jewish(x) ⟶ ¬(human(x) ∧ christian(x)))
~~~

**范围**　第二个前提属于黑格尔所述的演算例。结论照录括注所限的范围。

**相关校读证明**　[WdL.qualification](../companion/WdL.md#s42)

## 全称大前提中已含盖乌斯的有死

[GW 12，111–113 页](<https://hegel.idealismedition.com/text?work=gw-12#page-117>)

> Alle Menschen sind sterblich

「凡人皆有死」若以一切个别者的汇集为其根据，盖乌斯的有死已经包含在内。黑格尔随即以归纳说明，所给出的个别者怎样还要成为全体。

### 1750

概念与条件　[`caseInMajor`](../../PhilosophyLean/HegelLogicSystem.lean#L7337)

若盖乌斯是人，则人皆有死当且仅当盖乌斯有死并且其余每一个人都有死。

~~~text
∀(X : 𝒰) (human, mortal : X → Prop) (c : X) . human(c) ⟶ ((∀(x : X) . human(x) ⟶ mortal(x)) ↔ mortal(c) ∧ (∀(x : X) . x ≠ c ⟶ human(x) ⟶ mortal(x)))
~~~

**范围**　把全称判断按这个人与其余人分开，表示以个体汇集成全体时，大前提如何已经包含结论。

## 类比中前提本身要求中介

[GW 12，117–118 页](<https://hegel.idealismedition.com/text?work=gw-12#page-122>)

> auch jene Prämisse ein solcher sey

「地球有居民」同结论「月球有居民」一样，都把一个规定说到个别者身上。前提本身也要求中介。黑格尔把从个别者的直接性中解脱出来的属留作中项。

### 1751

概念与条件　[`predicateMediatedThroughTheGenus`](../../PhilosophyLean/HegelLogicSystem.lean#L7347)

性质可由任一项传到同属的任一项，等价于有一个关于属的条件，凡有该性质的个体都给出这个条件，而这个条件又使属中每项都有该性质。

~~~text
∀(X, G : 𝒰) (kind : X → G) (p : X → Prop) . (∀(x, y : X) . kind(x) = kind(y) ⟶ p(x) ⟶ p(y)) ↔ (∃(inKind : G → Prop) . (∀(x : X) . p(x) ⟶ inKind(kind(x))) ∧ (∀(x : X) . inKind(kind(x)) ⟶ p(x)))
~~~

**范围**　证明从各个体的一致性回构条件时，只用到属内有一项具此性质。这样所得的是范围上的一致，原文所说的属的本性另有内容。

## 假言推论中条件的全体与现实

[GW 12，121–123 页](<https://hegel.idealismedition.com/text?work=gw-12#page-127>)

> Totalität der Bedingungen

「若 A 则 B」只写必然联系。小前提「现在 A 是」把 A 的有加进来。以条件和有条件者来读，A 作为条件之全体，又作使 B 成为现实的中项。

### 1752

推论　[`actualConditionsOfTheHypotheticalSyllogism`](../../PhilosophyLean/HegelLogicSystem.lean#L7360)

给定若 A 则 B，且 A 所说的是所需条件全都具备。再给出这些条件果真具备，便得到 A 并由此得到 B。

~~~text
∀(I : 𝒰) (required, holds : I → Prop) (a, b : Prop) . (a ⟶ b) ⟶ (a ↔ (∀(i : I) . required(i) ⟶ holds(i))) ⟶ (∀(i : I) . required(i) ⟶ holds(i)) ⟶ a ∧ b
~~~

**范围**　明确分写假言判断、A 作为条件全体的解释和小前提所加的有。

## 选言推论肯定一种和排除其余各式

[GW 12，123–125 页](<https://hegel.idealismedition.com/text?work=gw-12#page-129>)

> Also ist A nicht C noch D

A 或为 B，或为 C，或为 D。已知 A 是 B，便排除 C、D。反过来，从排除 C、D 能肯定 B，须用到属已分尽为这些种。

### 1753

推论　[`disjunctiveMiddle`](../../PhilosophyLean/HegelLogicSystem.lean#L7369)

各分支至少一项成立且至多一项成立时，任取一项，它成立恰在其他各项都不成立时。

~~~text
∀(I : 𝒰) (p : I → Prop) . (∃(i : I) . p(i)) ⟶ (∀(i, j : I) . p(i) ⟶ p(j) ⟶ i = j) ⟶ (∀(i : I) . p(i) ↔ (∀(j : I) . j ≠ i ⟶ ¬p(j)))
~~~

**范围**　从肯定到排除用互斥，从排除到肯定还用穷尽。

## 被中介的规定中已有作中项的属

[GW 12，124–126 页](<https://hegel.idealismedition.com/text?work=gw-12#page-130>)

> wesentliches Moment seines Vermittelnden

选言推论中同一 A 既是属，又已分尽为自己的种，还作为这个确定者出现。被中介的东西原已是中介者的环节。到客观性的过渡处，黑格尔称所得为经过扬弃中介而来的直接性。

### 1754

概念与条件　[`theGenusPresentInTheMediatedDetermination`](../../PhilosophyLean/HegelLogicSystem.lean#L7381)

若各个种穷尽全属，种仅在属内且互斥，则属于某一种恰等于属于这个作中项的属且排除其余各种。

~~~text
∀(X, I : 𝒰) (genus : X → Prop) (species : I → X → Prop) . (∀(x : X) . genus(x) ⟶ (∃(i : I) . species(i,x))) ⟶ (∀(i : I) (x : X) . species(i,x) ⟶ genus(x)) ⟶ (∀(i, j : I) (x : X) . species(i,x) ⟶ species(j,x) ⟶ i = j) ⟶ (∀(i : I) (x : X) . species(i,x) ↔ genus(x) ∧ (∀(j : I) . j ≠ i ⟶ ¬species(j,x)))
~~~

**范围**　从确定的种属关系中再读出作中项的属。原文第 126 页还由中介本身的扬弃说明所得的直接性。

## 反作用与各客体所分得的特殊份额

[GW 12，138–139 页](<https://hegel.idealismedition.com/text?work=gw-12#page-144>)

> jedes Object gibt daher nicht die ganze Action nur zurück

反作用起初显为把所受的冲击还给对方。考虑传来的规定怎样在各物中分殊，各物就都有自己的份额。原文随后又说，客体排除他物在自己身上的设定，作用归于静止。

### 1755

概念与条件　[`reactionAndTheSpecificShare`](../../PhilosophyLean/HegelLogicSystem.lean#L7413)

若所受作用在接受者的特殊份额中保有传来的普遍形式，接受者又以这份额反作用，则两物所分得的规定同具最初传来的普遍形式。

~~~text
∀(X, D, U : 𝒰) (share : X → D) (form : D → U) (action : X → X → D → Prop) . (∀(x, y : X) (d : D) . action(x,y,d) ⟶ form(share(y)) = form(d)) ⟶ (∀(x, y : X) (d : D) . action(x,y,d) ⟶ action(y,x,share(y))) ⟶ (∀(x, y : X) (d : D) . action(x,y,d) ⟶ action(y,x,share(y)) ∧ form(share(x)) = form(share(y)) ∧ form(share(x)) = form(d))
~~~

**范围**　把第 139 页所说的第二层写成条件，份额只表示规定在各物中的特殊化。

## 抵抗以能接受所传之物为条件

[GW 12，140–141 页](<https://hegel.idealismedition.com/text?work=gw-12#page-146>)

> Wenn sie sich nicht in Einer Sphäre befänden

抵抗开始于把传来的普遍者特殊化为自己的规定。双方若全然不同域，传达无从发生，因而也谈不上这种抵抗。

### 1756

推论　[`resistance`](../../PhilosophyLean/HegelLogicSystem.lean#L7425)

若传达要求同一领域，而抵抗又以传达为条件，则不同域的双方既无此种抵抗，也没有传达。

~~~text
∀(X, A : 𝒰) (domain : X → A) (send, resist : X → X → Prop) . (∀(x, y : X) . send(x, y) ⟶ domain(x) = domain(y)) ⟶ (∀(x, y : X) . resist(x, y) ⟶ send(x, y)) ⟶ (∀(x, y : X) . domain(x) ≠ domain(y) ⟶ ¬resist(x, y) ∧ ¬send(x, y))
~~~

**范围**　每物只取一个相关领域。用同域表示原文的必要条件，抵抗取对传来之物加以特殊化的意思。

## 既受涵摄又涵摄他物的相对中心

[GW 12，143–145 页](<https://hegel.idealismedition.com/text?work=gw-12#page-149>)

> Die relativen Centralindividuen

在关于中心的第二个推论里，相对中心之上有绝对中心，它自身又是非独立客体的中心。第三个推论再从这些客体看相对中心怎样在外在性中趋向绝对中心。

### 1757

推论　[`relativeCentresMediateDependentObjects`](../../PhilosophyLean/HegelLogicSystem.lean#L7433)

相对中心受绝对中心涵摄。非独立客体各受一个相对中心涵摄。因而对每个这样的客体，能指出居中的相对中心和它向两端的两重联系。

~~~text
∀(X : 𝒰) (relative, dependent : X → Prop) (under : X → X → Prop) (centre : X) . (∀(r : X) . relative(r) ⟶ under(r,centre)) ⟶ (∀(x : X) . dependent(x) ⟶ (∃(r : X) . relative(r) ∧ under(x,r))) ⟶ (∀(x : X) . dependent(x) ⟶ (∃(r : X) . relative(r) ∧ under(x,r) ∧ under(r,centre)))
~~~

**范围**　取第 144 页第二个推论。保留两重涵摄，以显出居中的个体。

## 趋向特定的对方

[GW 12，146–148 页](<https://hegel.idealismedition.com/text?work=gw-12#page-152>)

> ein Streben nach dem bestimmt ihm entgegengesetzten Object

中心的法则原是内在的，差别还只在法则自身之中。这个内在差别规定了客体的定在时，趋向中心就取得了确定的对方。黑格尔从这里转到化学性。

### 1758

概念与条件　[`theOpposedObjectOfStriving`](../../PhilosophyLean/HegelLogicSystem.lean#L7444)

若每一已具现的规定都有具现于另一客体的相反规定，又以规定的这种对立指引趋求，那么原客体便趋求另一个持有相反规定的客体。

~~~text
∀(X, D : 𝒰) (bears : X → D → Prop) (opposed : D → D → Prop) (seeks : X → X → Prop) . (∀(x : X) (d : D) . bears(x,d) ⟶ (∃(e : D) . opposed(d,e) ∧ (∃(y : X) . y ≠ x ∧ bears(y,e)))) ⟶ (∀(x, y : X) (d, e : D) . bears(x,d) ⟶ opposed(d,e) ⟶ bears(y,e) ⟶ y ≠ x ⟶ seeks(x,y)) ⟶ (∀(x : X) (d : D) . bears(x,d) ⟶ (∃(y : X) (e : D) . y ≠ x ∧ seeks(x,y) ∧ bears(y,e) ∧ opposed(d,e)))
~~~

**范围**　分别列出法则的差别已见于客体和这种差别决定趋向两个前提。按这种读法，中间的环节是对立获得了客观存在。

## 中性产物再分化的外在条件

[GW 12，150–153 页](<https://hegel.idealismedition.com/text?work=gw-12#page-157>)

> eine äusserlich hinzukommende Differentiirung

在以差别为前提的第一个过程中，差别已随中和消失。中性产物要再走到分化，还须另有活动加到它身上。黑格尔区分了形式中性、现实中性在两个过程里所居的位置。

### 1759

推论　[`redifferentiationOfTheNeutralProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L7456)

若这种产物的再分化要有外来的活动加到它身上，则在一切作用于它的活动都不具这种外来性质时，不能发生再分化。

~~~text
∀(P, A : 𝒰) (product, divides : P → Prop) (worksOn : A → P → Prop) (external : A → Prop) . (∀(p : P) . product(p) ⟶ divides(p) ⟶ (∃(a : A) . worksOn(a,p) ∧ external(a))) ⟶ (∀(p : P) . product(p) ⟶ (∀(a : A) . worksOn(a,p) ⟶ ¬external(a)) ⟶ ¬divides(p))
~~~

**范围**　限于以差别为前提、随中和而止的过程。第三个推论谈到客体自己产生所需的前提。

## 客体自己生成结合所需的条件

[GW 12，151–153 页](<https://hegel.idealismedition.com/text?work=gw-12#page-157>)

> eine höhere Oxydation

黑格尔举一种化学变化为例。物体的一部分氧化程度提高，另一部分的氧化程度随之降低。后者到这时才适于同外加的物体中和。以此说明过程怎样给自己产生一个中项。

### 1760

概念与条件　[`differentiatedDegreesOfOxidation`](../../PhilosophyLean/HegelLogicSystem.lean#L7466)

若同一物体的一部分氧化程度提高，随之有另一个部分氧化程度降低，且降低使后者从不能结合变成可以结合，则能在该物体内指出两处相应的改变和新获得的结合条件。

~~~text
∀(B, P, D : 𝒰) (part : P → B → Prop) (higher, lower : P → Prop) (readyAtFirst, readyAfter : P → D → Prop) (body : B) (other : D) . (∃(p : P) . part(p,body) ∧ higher(p)) ⟶ (∀(p : P) . part(p,body) ⟶ higher(p) ⟶ (∃(q : P) . part(q,body) ∧ q ≠ p ∧ lower(q))) ⟶ (∀(q : P) . part(q,body) ⟶ lower(q) ⟶ ¬readyAtFirst(q,other) ∧ readyAfter(q,other)) ⟶ (∃(p, q : P) . part(p,body) ∧ part(q,body) ∧ p ≠ q ∧ higher(p) ∧ lower(q) ∧ ¬readyAtFirst(q,other) ∧ readyAfter(q,other))
~~~

**范围**　量化只取例中的两部分，所遇的另一物体也固定。降低的发生及由此获得的感受性取自这个例子的叙述。

## 机械解释和目的解释的两条准则

[GW 12，157–159 页](<https://hegel.idealismedition.com/text?work=gw-12#page-163>)

> nach dem Princip des blossen Naturmechanismus reflectiren

黑格尔先转述两个涉及产生之可能性的命题，再转述康德关于反思的两条准则。康德在《判断力批判》§70 说，某些自然形式还须依终因来考察。黑格尔接着追问把对立移入反思准则是否触及原则自身的真理。

### 1761

概念与条件　[`objectivePrinciplesAndReflectiveMaxims`](../../PhilosophyLean/HegelLogicSystem.lean#L7480)

把两项都读成关于产生之可能性的断言，则凡是物质的都可由机械规律产生，同有些不能这样产生相抵触。按反思准则读，若一切都应探求机制，有些还应探求终因，则有些形式须同时作这两种考察。

~~~text
∀(X : 𝒰) (material, mechanicallyPossible, seekMechanism, seekEnds : X → Prop) . ¬((∀(x : X) . material(x) ⟶ mechanicallyPossible(x)) ∧ (∃(x : X) . material(x) ∧ ¬mechanicallyPossible(x))) ∧ (((∀(x : X) . material(x) ⟶ seekMechanism(x)) ∧ (∃(x : X) . material(x) ∧ seekEnds(x))) ⟶ (∃(x : X) . material(x) ∧ seekMechanism(x) ∧ seekEnds(x)))
~~~

**范围**　seek 指应尽力探求。第二层照《判断力批判》AA V，387–388 页的说明读。这里只推出两项要求落在同一对象上。黑格尔所追问的原则之真理仍须另论。

## 犁和由它预备的享受

[GW 12，166 页](<https://hegel.idealismedition.com/text?work=gw-12#page-171>)

> der Pflug ist ehrenvoller

犁替人预备直接的享受。享受过去，工具却还能存留。黑格尔从工具说明，人即使在有限目的上受自然支配，也能借工具获得作用于外在自然的力量。

### 1762

概念与条件　[`thePloughAndTheEnjoymentItPrepares`](../../PhilosophyLean/HegelLogicSystem.lean#L7495)

若犁是工具，又确为某次直接享受作了准备，且例中享受过去时工具还在，就能指出这样一次享受，它已过去，犁仍在，两者有别。

~~~text
∀(X : 𝒰) (prepares : X → X → Prop) (implement, enjoyment, remains : X → Prop) (plough : X) . implement(plough) ⟶ (∃(x : X) . enjoyment(x) ∧ prepares(plough,x)) ⟶ (∀(m, x : X) . implement(m) ⟶ enjoyment(x) ⟶ prepares(m,x) ⟶ remains(m) ∧ ¬remains(x)) ⟶ (∃(x : X) . enjoyment(x) ∧ prepares(plough,x) ∧ remains(plough) ∧ ¬remains(x) ∧ plough ≠ x)
~~~

**范围**　只写原文采用的存留时间之别。手段何以更高，还要从理性在外在性中保存自身来说明。

## 房屋和钟表还在使用与磨损中实现目的

[GW 12，168–169 页](<https://hegel.idealismedition.com/text?work=gw-12#page-174>)

> durch ihren Gebrauch und Abnutzung

房屋和钟表相对于制作它们的工具，显为已经达到的目的。石料、梁木、轮和轴还要承受压力、风化或摩擦，才在使用中实现规定。成品又以这种方式充作手段。

### 1763

概念与条件　[`theUseAndWearOfTheFinishedObject`](../../PhilosophyLean/HegelLogicSystem.lean#L7507)

若成品的使用要有部件发挥功用，而所说部件只在经受磨损时才能发挥功用，那么成品使用中有部件既发挥功用又经受磨损，不能所有部件都免于磨损。

~~~text
∀(O, C : 𝒰) (part : C → O → Prop) (serves, worn : C → Prop) (inUse : O → Prop) . (∀(x : O) . inUse(x) ⟶ (∃(c : C) . part(c,x) ∧ serves(c))) ⟶ (∀(c : C) . serves(c) ⟶ worn(c)) ⟶ (∀(x : O) . inUse(x) ⟶ (∃(c : C) . part(c,x) ∧ serves(c) ∧ worn(c)) ∧ ¬(∀(c : C) . part(c,x) ⟶ ¬worn(c)))
~~~

**范围**　第二个前提限于例中工作的部件。这里已从制作成品进到使用成品。

## 最坏的国家仍然存在之时

[GW 12，175–176 页](<https://hegel.idealismedition.com/text?work=gw-12#page-181>)

> schlechteste Staat

若国家的现实和它的概念全然分离，现实所含的自觉个体便散开，国家也就消亡。黑格尔以仍然存在的最坏国家为例，说个人在其中仍服从一个有力量的概念。

### 1764

推论　[`theWorstStateWhileItStillExists`](../../PhilosophyLean/HegelLogicSystem.lean#L7519)

若全无相应便会使国家散为个体，且这种离散会使国家不复存在，那么仍存在的国家尚未如此离散，其现实同概念仍有某种相应。

~~~text
∀(S : 𝒰) (subsists, someCorrespondence, disintegrates : S → Prop) . (∀(s : S) . ¬someCorrespondence(s) ⟶ disintegrates(s)) ⟶ (∀(s : S) . disintegrates(s) ⟶ ¬subsists(s)) ⟶ (∀(s : S) . subsists(s) ⟶ ¬disintegrates(s) ∧ someCorrespondence(s))
~~~

**范围**　最坏的国家用于说明仍然存在这一限制。证明由排除全不相应得到某种相应，用经典反证。

## 肢体分离后复归机械和化学关系

[GW 12，183–184 页](<https://hegel.idealismedition.com/text?work=gw-12#page-189>)

> nur in der Individualität bestehen

肢体作为肢体存在于活的个体之中。就其外在性说，可以把它分离出来。一经分离，它就回到通常客观性的机械关系和化学关系之下。

### 1765

推论　[`aLimbSeparatedFromTheLivingIndividual`](../../PhilosophyLean/HegelLogicSystem.lean#L7529)

若作为肢体须在这个活的个体中，而分离使它脱离个体并复归通常的机械、化学关系，那么分离后它已不再是这个个体的活肢体，仍处在上述两类关系之下。

~~~text
∀(L, O : 𝒰) (limbOf, within, separatedFrom : L → O → Prop) (mechanical, chemical : L → Prop) . (∀(l : L) (o : O) . limbOf(l,o) ⟶ within(l,o)) ⟶ (∀(l : L) (o : O) . separatedFrom(l,o) ⟶ ¬within(l,o) ∧ mechanical(l) ∧ chemical(l)) ⟶ (∀(l : L) (o : O) . separatedFrom(l,o) ⟶ ¬limbOf(l,o) ∧ mechanical(l) ∧ chemical(l))
~~~

**范围**　分离所取消的是这一部分同活的个体的联系，结论限于这个联系。

## 活物感到自己的分裂

[GW 12，187–188 页](<https://hegel.idealismedition.com/text?work=gw-12#page-192>)

> das Gefühl dieses Widerspruchs, welches der Schmerz ist

活物在需要中把自己置于否定之下，又在这种失去自己的处境中维持自身。分裂为同一个活物所感，黑格尔称之为痛。下一页说，需要和冲动由痛开始。

### 1766

概念与条件　[`painAsFeltDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L7540)

若活物维持自身并感到自己的分裂就是痛，而冲动从痛开始，那么凡在分裂中维持自己又感到这种分裂的活物，便在所维持的同一个自身中有痛和冲动。

~~~text
∀(L, D : 𝒰) (division, endures, feels, pain : L → D → Prop) (impulse : L → Prop) . (∀(l : L) (d : D) . division(l,d) ⟶ endures(l,d) ⟶ feels(l,d) ⟶ pain(l,d)) ⟶ (∀(l : L) (d : D) . pain(l,d) ⟶ impulse(l)) ⟶ (∀(l : L) . (∃(d : D) . division(l,d) ∧ endures(l,d) ∧ feels(l,d)) ⟶ (∃(d : D) . division(l,d) ∧ endures(l,d) ∧ pain(l,d)) ∧ impulse(l))
~~~

**范围**　分裂、在分裂中维持自己、感到这分裂，均系于同一活物。借这几种关系写出原文所称的矛盾。

## 胚芽与个体直接性的重现

[GW 12，190–191 页](<https://hegel.idealismedition.com/text?work=gw-12#page-196>)

> der Keim ist so das ganze Lebendige

胚芽中个体的差别尚未展开，活物的整体已以内在形式存在。类经繁殖取得现实，也就在这个方面又回到个别性。黑格尔说从这一面看仍有重复和无穷进展。

### 1767

概念与条件　[`generationAndTheReturnToImmediacy`](../../PhilosophyLean/HegelLogicSystem.lean#L7552)

若类所产生的胚芽是本类一个个体的胚芽，胚芽中的个体性又取直接形式，那么经这样的产生，类便重新在一个直接的个体中取得现实。

~~~text
∀(G, S, L : 𝒰) (generates : G → S → Prop) (germOf : S → L → Prop) (member : L → G → Prop) (immediate : L → Prop) . (∀(g : G) (s : S) . generates(g,s) ⟶ (∃(l : L) . germOf(s,l) ∧ member(l,g))) ⟶ (∀(s : S) (l : L) . germOf(s,l) ⟶ immediate(l)) ⟶ (∀(g : G) . (∃(s : S) . generates(g,s)) ⟶ (∃(l : L) . member(l,g) ∧ immediate(l) ∧ (∃(s : S) . generates(g,s) ∧ germOf(s,l))))
~~~

**范围**　个体性取胚芽中尚未展开的形式。这里只写第 191 页从繁殖来看的这一面。

## 分析所得规定的抽象形式和对象中的根据

[GW 12，202–204 页](<https://hegel.idealismedition.com/text?work=gw-12#page-209>)

> beyde Momente sind nicht zu trennen

分析从给定的具体对象中提出概念规定。规定属于对象，分析将其提出时的抽象形式却只在认识中具有。黑格尔在这里谈到设定怎样同时又是预设。

### 1768

概念与条件　[`theTwoMomentsOfAnalysis`](../../PhilosophyLean/HegelLogicSystem.lean#L7586)

若分析提出对象本有的规定并赋予它抽象形式，而这种形式在认识中才有，那么每个分析所得的规定都属于对象，也都有一个由认识给出的形式。

~~~text
∀(O, D, F : 𝒰) (analysis : O → D → F → Prop) (belongs : D → O → Prop) (abstracted : D → F → Prop) (inKnowing : F → Prop) . (∀(o : O) (d : D) (f : F) . analysis(o,d,f) ⟶ belongs(d,o) ∧ abstracted(d,f)) ⟶ (∀(d : D) (f : F) . abstracted(d,f) ⟶ inKnowing(f)) ⟶ (∀(o : O) (d : D) . (∃(f : F) . analysis(o,d,f)) ⟶ belongs(d,o) ∧ (∃(f : F) . analysis(o,d,f) ∧ inKnowing(f)))
~~~

**范围**　按第 203–204 页分别写规定所属和形式所在。两个归属落在同一分析结果的不同方面。

## 从五再数七个一

[GW 12，205–207 页](<https://hegel.idealismedition.com/text?work=gw-12#page-211>)

> 5+7 und 12 sind durchaus ganz derselbe Inhalt

黑格尔说，五本是把一个个一数到这里停下所得。五加七要求再以同样的操作往下数七个一。十二写成一个数，原来的两个数和操作写在等式另一边。

### 1769

推论　[`countContinuously`](../../PhilosophyLean/HegelLogicSystem.lean#L7603)

从自然数 x 开始续数 n 个一，所得为 x 加 n。特别地，从五续数七个一便得到十二。

~~~text
(∀(x, n : ℕ) . countOn(x, n) = x + n) ∧ countOn(5, 7) = 12
~~~

**范围**　续数和加法都按后继递归。这里核对原文所指的操作，康德关于数的给予和直观的论述另有前提。

## 定义中的区别标志与耳垂之例

[GW 12，212–213 页](<https://hegel.idealismedition.com/text?work=gw-12#page-218>)

> das Ohrläppchen

黑格尔转述布卢门巴赫关于耳垂的说法。让这个特征为人所共有又为别的动物所无，便可用来区别，但具体整体所要求的本质规定还要从整体的构成说明。

### 1770

概念与条件　[`aDistinctiveMarkInTheDefinitionOfMan`](../../PhilosophyLean/HegelLogicSystem.lean#L7613)

若人是具有某标志的动物，而其他动物都没有这一标志，则是人恰与是有这标志的动物范围相合。

~~~text
∀(X : 𝒰) (animal, human, mark : X → Prop) . (∀(x : X) . human(x) ⟶ animal(x) ∧ mark(x)) ⟶ (∀(x : X) . animal(x) ⟶ ¬human(x) ⟶ ¬mark(x)) ⟶ (∀(x : X) . human(x) ↔ animal(x) ∧ mark(x))
~~~

**范围**　标志取黑格尔转述布卢门巴赫时所举的耳垂。逆向用经典反证。由整体构成说明本质，是原文对定义另加的要求。

## 新发现的种不合原定属征

[GW 12，218–219 页](<https://hegel.idealismedition.com/text?work=gw-12#page-223>)

> In solchem Falle müßte die Gattung geändert

按整体样态想归在一起的种，可能不具有明定为属征的那个标志。黑格尔逐项说明，收入这材料就得改定属，保留原有的规定便要把它排除在外。

### 1771

概念与条件　[`aNewSpeciesAndTheEarlierGenericMark`](../../PhilosophyLean/HegelLogicSystem.lean#L7622)

若归入原属的种都具旧标志，新见的一种却没有，则它不在原属。若改定的属收入它，旧标志便不再是必要条件，前后两属的范围也有别。

~~~text
∀(X : 𝒰) (oldGenus, revisedGenus, mark : X → Prop) (s : X) . (∀(x : X) . oldGenus(x) ⟶ mark(x)) ⟶ ¬mark(s) ⟶ ¬oldGenus(s) ∧ (revisedGenus(s) ⟶ ¬(∀(x : X) . revisedGenus(x) ⟶ mark(x)) ∧ ¬(∀(x : X) . revisedGenus(x) ↔ oldGenus(x)))
~~~

**范围**　以种为归类对象，只处理依经验标志划分时原文所述的情形。

## 三角形的两边及其夹角

[GW 12，222–224 页](<https://hegel.idealismedition.com/text?work=gw-12#page-228>)

> die zwey Seiten und der eingeschlossene Winkel

黑格尔把重合的操作回读为规定关系。两边及夹角给定，对知性来说整个三角形就已规定。图形的现实里还呈现第三边和其余两角。

### 1772

概念与条件　[`theDeterminingPartsOfTheTriangle`](../../PhilosophyLean/HegelLogicSystem.lean#L7632)

若两边及其夹角相应相等便全等，而全等三角形其余对应部分也相等，那么这两边及夹角就规定了第三边和其余两角。

~~~text
∀(T, L, A : 𝒰) (sideOne, sideTwo, base : T → L) (included, left, right : T → A) (congruent : T → T → Prop) . (∀(x, y : T) . sideOne(x) = sideOne(y) ⟶ sideTwo(x) = sideTwo(y) ⟶ included(x) = included(y) ⟶ congruent(x,y)) ⟶ (∀(x, y : T) . congruent(x,y) ⟶ base(x) = base(y) ∧ left(x) = left(y) ∧ right(x) = right(y)) ⟶ (∀(x, y : T) . sideOne(x) = sideOne(y) ⟶ sideTwo(x) = sideTwo(y) ⟶ included(x) = included(y) ⟶ base(x) = base(y) ∧ left(x) = left(y) ∧ right(x) = right(y))
~~~

**范围**　把几何学的全等判据及其对对应部分的意义列作前提，写出黑格尔从重合读出的规定关系。

## 从具体经验中只取合于理论的一面

[GW 12，227–228 页](<https://hegel.idealismedition.com/text?work=gw-12#page-232>)

> nach der für die Hypothesen und Theorie brauchbaren Seite

黑格尔说，把知觉先按假设来取舍，再把取出的材料当作例证，原来由经验支持的前提就显得像是经验本身的根据。他要把这个次序倒转回来，核查由知觉到思想的改造。

### 1773

概念与条件　[`theSideOfExperienceAdmittedByTheTheory`](../../PhilosophyLean/HegelLogicSystem.lean#L7644)

若所展示的各面都合于理论，而某次经验中有不相合的一面，则这一面没有被展示，这次经验的全部内容也没有得到展示。

~~~text
∀(E, D : 𝒰) (belongs, shown : E → D → Prop) (fits : D → Prop) . (∀(e : E) (d : D) . shown(e,d) ⟶ fits(d)) ⟶ (∀(e : E) . (∃(d : D) . belongs(e,d) ∧ ¬fits(d)) ⟶ (∃(d : D) . belongs(e,d) ∧ ¬shown(e,d) ∧ ¬fits(d)) ∧ ¬(∀(d : D) . belongs(e,d) ⟶ shown(e,d)))
~~~

**范围**　依原文把取舍放在同一具体经验的不同方面。有不相合的一面作为条件提出。

## 各种善自身的冲突

[GW 12，232–233 页](<https://hegel.idealismedition.com/text?work=gw-12#page-237>)

> durch die Collision und den Widerstreit des Guten selbst

善被固定在有限的内容中，便有多种特殊的善。一个已经存在的善除了遭受外在偶然性和恶的损害，还可能因另一个善而受损。

### 1774

概念与条件　[`collisionAmongParticularGoods`](../../PhilosophyLean/HegelLogicSystem.lean#L7655)

若两个特殊的善有这样的冲突，实现后者便排除前者，而后者确已实现，则有善已实现而另一个善未实现的场合，也没有全部善同在其中实现的场合。

~~~text
∀(P, W : 𝒰) (good : P → Prop) (realized : P → W → Prop) (conflicts : P → P → Prop) . (∀(p, q : P) (w : W) . conflicts(p,q) ⟶ realized(q,w) ⟶ ¬realized(p,w)) ⟶ (∀(p, q : P) . good(p) ⟶ good(q) ⟶ conflicts(p,q) ⟶ (∃(w : W) . realized(q,w)) ⟶ (∃(w : W) . realized(q,w) ∧ ¬realized(p,w)) ∧ ¬(∃(w : W) . ∀(r : P) . good(r) ⟶ realized(r,w)))
~~~

**范围**　取冲突造成互不相容的强情形。原文所说的可能性在式中列为条件。

## 实行之后重作尚未实行的预设

[GW 12，234–235 页](<https://hegel.idealismedition.com/text?work=gw-12#page-239>)

> nach der wirklichen Ausführung des Zweckes

黑格尔在这里说的是目的实际已经实行。若忘了对抽象现实的扬弃，便把目的尚未实行的预设又带回结果，行动就仍然只显为一次孤立的行动。

### 1775

概念与条件　[`repeatingThePresuppositionAfterAction`](../../PhilosophyLean/HegelLogicSystem.lean#L7666)

若目的已实行，此后再把它看成尚未实行，就既遗忘了发生的改变，又让行动显为孤立的一次。若还保持对改变的认识，便排除了这种回复原先预设的看法。

~~~text
∀(P : 𝒰) (executed, initialView, forgottenChange, appearsIsolated : P → Prop) . (∀(p : P) . executed(p) ⟶ initialView(p) ⟶ forgottenChange(p)) ⟶ (∀(p : P) . executed(p) ⟶ initialView(p) ⟶ appearsIsolated(p)) ⟶ (∀(p : P) . executed(p) ⟶ (initialView(p) ⟶ forgottenChange(p) ∧ appearsIsolated(p)) ∧ (¬forgottenChange(p) ⟶ ¬initialView(p)))
~~~

**范围**　把重新看作未实行写成主体的看法。这里和第 233 页所说的实行受阻相隔着行动已经完成这一条件。

## 开始的普遍者在自身中给出进一步规定

[GW 12，241–242 页](<https://hegel.idealismedition.com/text?work=gw-12#page-247>)

> ihres anfänglichen Allgemeinen ganz allein in ihm findet

方法在开始的普遍者自身中找到进一步规定，黑格尔从这一点说方法是分析的。正是凭着本有的规定，这一简单的普遍者显出为他者，方法又是综合的。

### 1776

概念与条件　[`theFurtherDeterminationOfTheInitialUniversal`](../../PhilosophyLean/HegelLogicSystem.lean#L7677)

若开头的普遍者有进一步规定，规定在它自身中找到，又正使它显为他者，那么能指出同一个规定既内在于原来的普遍者，又是它显为他者的根据。

~~~text
∀(U, D : 𝒰) (initial : U → Prop) (further, immanent : U → D → Prop) (appearsOtherThrough : U → D → Prop) . (∀(u : U) . initial(u) ⟶ (∃(d : D) . further(u,d))) ⟶ (∀(u : U) (d : D) . further(u,d) ⟶ immanent(u,d)) ⟶ (∀(u : U) (d : D) . further(u,d) ⟶ immanent(u,d) ⟶ appearsOtherThrough(u,d)) ⟶ (∀(u : U) . initial(u) ⟶ (∃(d : D) . further(u,d) ∧ immanent(u,d) ∧ appearsOtherThrough(u,d)))
~~~

**范围**　把进一步规定的出现和作用列作前提。两处使用同一规定，表示这里分析和综合的联系。

## 第二项是第一项的他者

[GW 12，244–245 页](<https://hegel.idealismedition.com/text?work=gw-12#page-250>)

> das Andere des Ersten

最初的直接者在第二项中消逝，第二项却是这个直接者的否定，因此是中介了的，并把第一项的规定包含在内。黑格尔说在结果中保持前提的内容是理性认识最重要的事。

### 1777

概念与条件　[`theOtherOfThisFirstDetermination`](../../PhilosophyLean/HegelLogicSystem.lean#L7690)

若此项是第一项的他者，因而是中介的，并保存第一项的规定，那么只要第一项确有规定，结果里就有从第一项保存来的内容，不能说所保存的全空。

~~~text
∀(X, D : 𝒰) (otherOf : X → X → Prop) (determination, retained : X → D → Prop) (mediated : X → Prop) . (∀(x, y : X) . otherOf(y,x) ⟶ mediated(y)) ⟶ (∀(x, y : X) (d : D) . otherOf(y,x) ⟶ determination(x,d) ⟶ retained(y,d)) ⟶ (∀(x, y : X) . otherOf(y,x) ⟶ (∃(d : D) . determination(x,d)) ⟶ mediated(y) ∧ (∃(d : D) . determination(x,d) ∧ retained(y,d)) ∧ ¬(∀(d : D) . ¬retained(y,d)))
~~~

**范围**　保存本身是黑格尔在第 245 页提出的实质判断。把保存在结果中与起初作为直接规定分别表示。

## 第二次否定所得的直接性

[GW 12，245–248 页](<https://hegel.idealismedition.com/text?work=gw-12#page-252>)

> die Einheit des ersten und zweyten Moments

第一步使直接者中所含的区别显出。第二项已是区别或关系，现在要把其中所含的统一设定出来。经过自身否定的否定性恢复简单普遍性，所得直接性统一着直接者和中介者。

### 1778

概念与条件　[`theSecondNegationAndTheTwoMoments`](../../PhilosophyLean/HegelLogicSystem.lean#L7703)

若第一否定起中介作用，对这中介者的否定恢复直接性，且这次否定把前两项统一起来，那么结果就兼具直接性以及把开头和中介者统一于自身的两重关系。

~~~text
∀(X : 𝒰) (negativeOf, unifies : X → X → Prop) (mediating, immediate : X → Prop) . (∀(m, a : X) . negativeOf(m,a) ⟶ mediating(m)) ⟶ (∀(r, m : X) . negativeOf(r,m) ⟶ mediating(m) ⟶ immediate(r)) ⟶ (∀(a, m, r : X) . negativeOf(m,a) ⟶ negativeOf(r,m) ⟶ unifies(r,a) ∧ unifies(r,m)) ⟶ (∀(a, m, r : X) . negativeOf(m,a) ⟶ negativeOf(r,m) ⟶ immediate(r) ∧ unifies(r,a) ∧ unifies(r,m))
~~~

**范围**　以结果对两环节的关系写统一。恢复直接性和两环节在统一中出现均为原文在此所作的判断。

## 又作开端的结果已有推导出的内容

[GW 12，248–250 页](<https://hegel.idealismedition.com/text?work=gw-12#page-254>)

> ihre Unmittelbarkeit ist nur Form

结果以简单的自身关系重得直接形式，因而可以重新开始。作为新基础，它原是结果，内容已经推导和证明。这时方法借内容的环节扩展为体系。

### 1779

概念与条件　[`aDerivedContentAsANewBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L7714)

若结果具有简单形式和推导所得的内容，而这种简单形式容许它重新开始，便有同一结果既能作新开端，又在简单形式中具有推导所得的内容。

~~~text
∀(X : 𝒰) (resultOf : X → X → Prop) (simple, canBegin, derived : X → Prop) . (∀(r, a : X) . resultOf(r,a) ⟶ simple(r) ∧ derived(r)) ⟶ (∀(r : X) . simple(r) ⟶ canBegin(r)) ⟶ (∀(a : X) . (∃(r : X) . resultOf(r,a)) ⟶ (∃(r : X) . resultOf(r,a) ∧ canBegin(r) ∧ simple(r) ∧ derived(r)))
~~~

**范围**　第二前提所说的简单是方法在结果中所得的简单自身关系。「可以作开端」照第 248 页保留可能的语气。

## 各门科学在自己的结尾显示后续

[GW 12，251–253 页](<https://hegel.idealismedition.com/text?work=gw-12#page-257>)

> in ihrem Schlusse selbst ihr Nach zeigt

黑格尔以「圆圈的圆圈」说明各环节。一个环节返回自身的开端，同时成为新环节的开始。接着便以逻辑学为例，说明结尾的简单统一是经由中介而充实了的有。

### 1780

概念与条件　[`eachScienceShowsItsSuccessorInItsConclusion`](../../PhilosophyLean/HegelLogicSystem.lean#L7726)

若一门科学的结尾返回它自己的开端，又在这一返回中开出另一环节，那么能指出同一内容既收束这一门、回到它的开端，又构成另一门科学的开端。

~~~text
∀(S, C : 𝒰) (conclusion, beginning : S → C → Prop) (returnsToStart : C → S → Prop) . (∀(s : S) (c : C) . conclusion(s,c) ⟶ returnsToStart(c,s)) ⟶ (∀(s : S) (c : C) . conclusion(s,c) ⟶ returnsToStart(c,s) ⟶ (∃(t : S) . t ≠ s ∧ beginning(t,c))) ⟶ (∀(s : S) . (∃(c : C) . conclusion(s,c)) ⟶ (∃(c : C) (t : S) . t ≠ s ∧ conclusion(s,c) ∧ returnsToStart(c,s) ∧ beginning(t,c)))
~~~

**范围**　式中指明两门有别，以同一内容兼具结尾和开端两种作用来解释接续。把结尾和开端分别系于科学和它的内容。两者共用的内容取自第 252 页对体系环节的说明。

## 附稿中过程保存自身的静止

[GW 12 附稿，273–274 页](<https://hegel.idealismedition.com/text?work=gw-12#page-281>)

> unmittelbares Wiederbeginnen des Processes

《论机械性、化学性、有机体和认识》附稿先说，化学过程消失在中性产物中。再说到能保存自己的过程，它向外运动即是自我维持，静止本身就是过程立即重新开始。

### 1781

概念与条件　[`theRestInWhichTheProcessMaintainsItself`](../../PhilosophyLean/HegelLogicSystem.lean#L7763)

若所说有机活动的向外运动就是自我维持，在自身中是本质性的静止，这种静止又是立即重新开始，则同一活动兼有自我维持、静止、重新开始三项规定。

~~~text
∀(X : 𝒰) (organic, outward, selfMaintenance, essentialRest, recommencement : X → Prop) . (∀(x : X) . organic(x) ⟶ outward(x) ⟶ selfMaintenance(x) ∧ essentialRest(x)) ⟶ (∀(x : X) . essentialRest(x) ⟶ recommencement(x)) ⟶ (∀(x : X) . organic(x) ⟶ outward(x) ⟶ selfMaintenance(x) ∧ essentialRest(x) ∧ recommencement(x))
~~~

**范围**　据 GW 12 第 259–298 页所收附稿。这里「静止」限于过程在其中保存自己的那一种。

**相关校读证明**　[WdL.theRestOfTheNeutralProduct](../companion/WdL.md#s45) · [WdL.oppositionPreservedInRest](../companion/WdL.md#s46) · [WdL.returnWithinTheOrganicShape](../companion/WdL.md#s47)

## 附稿中玫瑰的红和颜色

[GW 12 附稿，299–300、309 页](<https://hegel.idealismedition.com/text?work=gw-12#page-306>)

> Die Rose ist roth

《论推论》附稿以红为中项。红是颜色，玫瑰是红的，玫瑰因而有颜色。结论里的普遍者经过红这一规定而受限。第 309 页另取一颗彗星的返回来说明个别者怎样在普遍意义上作中项。

### 1782

推论　[`theRoseAndTheDeterminationOfColour`](../../PhilosophyLean/HegelLogicSystem.lean#L7775)

就例中所指的玫瑰说，若它是红的，红的又有颜色，就可说它有颜色。把谓词限于例中主词及所经的红，这一范围与主词相合。若确有实例，还可换位说有的有色者是玫瑰。

~~~text
∀(X : 𝒰) (rose, red, coloured : X → Prop) . (∀(x : X) . rose(x) ⟶ red(x)) ⟶ (∀(x : X) . red(x) ⟶ coloured(x)) ⟶ (∀(x : X) . rose(x) ⟶ coloured(x)) ∧ (∀(x : X) . rose(x) ↔ rose(x) ∧ red(x) ∧ coloured(x)) ∧ ((∃(x : X) . rose(x)) ⟶ (∃(x : X) . coloured(x) ∧ rose(x)))
~~~

**范围**　只取这例中的玫瑰。特称换位补出存在条件。第 309 页的彗星例说明个别者以普遍的意义作中项。

## 合成物的成分与空间的部分

[康德 AA III 304，第 3 至 11 行。对读 GW 11，117–119 页](<https://www.korpora.org/Kant/aa03/304.html>)

> weil die Theile desselben nur im Ganzen

黑格尔要求在组合的名目下认真考虑连续性。康德给正题的说明已区分实体性的合成物与空间这个整体。前者的成分可以分开给出，后者的部分只有在整体中才可能。

### 1783

概念与条件　[`compositionAndThePartsOfSpace`](../../PhilosophyLean/HegelLogicSystem.lean#L3124)

若合成物的成分至少在思想中可先于这个整体分开给出，而空间的部分只有在空间整体中才可能，那么空间的部分不能照这种意义当作先给的成分。

~~~text
∀(X : 𝒰) (constituentOfComposite, spatialPart, separatelyGiven, possibleOnlyWithinWhole : X → Prop) . (∀(x : X) . constituentOfComposite(x) ⟶ separatelyGiven(x)) ⟶ (∀(x : X) . spatialPart(x) ⟶ possibleOnlyWithinWhole(x)) ⟶ (∀(x : X) . possibleOnlyWithinWhole(x) ⟶ ¬separatelyGiven(x)) ⟶ (∀(x : X) . spatialPart(x) ⟶ ¬constituentOfComposite(x))
~~~

**范围**　依康德 AA III 304 第 3 至 11 行，独立与否是就这一整体而言。与黑格尔第 117 页对组合和连续性的评论对读。

## 去掉空间的组合，连点也不留下

[康德 AA III 304，第 12 至 16 行。对读 GW 11，118–119 页](<https://www.korpora.org/Kant/aa03/304.html>)

> auch nicht einmal der Punkt

康德在正题的说明里举点为例。点只作为空间的界限才可能。若把空间中的一切组合撤去，就不能把点当作仍旧留下的单纯部分。

### 1784

概念与条件　[`thePointRequiresASpace`](../../PhilosophyLean/HegelLogicSystem.lean#L3134)

若留下一个点就须留有以它为界限的空间，而撤去空间中的一切组合已不留下空间，那么也不会留下一个点。

~~~text
∀(P, S : 𝒰) (pointRemains : P → Prop) (spaceRemains : S → Prop) (boundaryOf : P → S → Prop) . (∀(p : P) . pointRemains(p) ⟶ (∃(s : S) . spaceRemains(s) ∧ boundaryOf(p,s))) ⟶ ¬(∃(s : S) . spaceRemains(s)) ⟶ ¬(∃(p : P) . pointRemains(p))
~~~

**范围**　点依空间才可能和撤去组合不再留下空间，两项都用康德给正题的说明，见 AA III 304 第 12 至 16 行。

## 康德把空间条件限于现象

[康德 AA III 305，第 24 至 34 行。对读 GW 11，119 页](<https://www.korpora.org/Kant/aa03/305.html>)

> daß es in dieser Frage nur um Erscheinungen

黑格尔也提到康德在反题说明中所加的限定。若所说的实体只是作为现象的物体，那么所论就是感官所知觉的物体。康德由此限制数学论证的适用处。

### 1785

概念与条件　[`whatTheSpatialConditionAppliesTo`](../../PhilosophyLean/HegelLogicSystem.lean#L3195)

就经验直观所给的整体而论，若给出单纯部分还须有单纯者的直观，而按感性条件无此直观，那么即使有单纯者的概念，也未给出这样的部分。

~~~text
∀(X : 𝒰) (empiricalWhole, conceptOfSimple, intuitionOfSimple, simplePartGiven : X → Prop) . (∀(x : X) . empiricalWhole(x) ⟶ simplePartGiven(x) ⟶ intuitionOfSimple(x)) ⟶ (∀(x : X) . empiricalWhole(x) ⟶ ¬intuitionOfSimple(x)) ⟶ (∀(x : X) . empiricalWhole(x) ⟶ conceptOfSimple(x) ⟶ conceptOfSimple(x) ∧ ¬simplePartGiven(x))
~~~

**范围**　依康德 AA III 305 第 24 至 34 行，所缺的是直观。暂许有相应概念，结论只及经验整体的部分。

## 把若干份共作一个单位再计数

[GW 11，126、131 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> Ein Zwey, Ein Zehen, Ein Hundert

原文说一个二、一个十、一个百。每个数自己是一个，又包含它的数目。把一个这样的数用作单位，逐份展开便能回到先前的单位来计数。

### 1786

辅助引理　[`countingSeveralEqualGroups`](../../PhilosophyLean/HegelLogicSystem.lean#L3383)

把 m 个一合成一个单位，取 n 个这样的单位，再展开来数原先的一，共有 m 乘 n 个。

~~~text
∀(U : 𝒰) (unit : U) (m, n : ℕ) . len(List.join(List.replicate(n,List.replicate(m,unit)))) = m · n
~~~

**范围**　以相同的份组成每一组。分组计数用来说明一个数既有自己的数目，又可整个当作一。

## 区别所据的同一方面

[GW 11，266 页](<https://hegel.idealismedition.com/text?work=gw-11#page-283>)

> in einer und derselben Rücksicht

黑格尔说，指出两物「在这一点上」有区别，已经说到共同的规定根据。将同一个规定分别用于两物，可把这一层关系写出。

### 1787

概念与条件　[`differenceInACommonRespect`](../../PhilosophyLean/HegelLogicSystem.lean#L7929)

若有一项规定为此物所有、为彼物所无，则两物有别，并且有同一项规定用到两物时结果不合。

~~~text
∀(X, R : 𝒰) (has : X → R → Prop) (x, y : X) . (∃(r : R) . has(x,r) ∧ ¬has(y,r)) ⟶ x ≠ y ∧ (∃(r : R) . ¬(has(x,r) ↔ has(y,r)))
~~~

**范围**　用一个方面的有无举例。原文以共同的规定根据解释「在这一点上」，绝对区别的全部含义并不止于比较。
