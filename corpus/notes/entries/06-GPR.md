# 黑格尔《法哲学原理》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/06-GPR.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 哲学在黄昏到来

[《法哲学原理》序，初印本 XXIII–XXIV 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#A24>)

> die Eule der Minerva

黑格尔先说现实的形成过程已告完成，思想才把握这个世界，继而说哲学以灰色描画灰色时，一种生活形态已经衰老。末句的密涅瓦之鸮就在这个时刻起飞。

### 1156

推论　[`thoughtOfTheMatureWorld`](../../PhilosophyLean/HegelSpiritRight.lean#L728)

哲学在 t 把握这个世界。设这种把握总在它所把握的世界形成完毕之后，且以思想把握这样成熟了的生活形态不能使它返老还童。于是这个世界先已形成，眼下的把握不能使它重获青春。

~~~text
∀(W, T : 𝒰) (completed, comprehended, rejuvenatedByThought : W → T → Prop) (earlier : T → T → Prop) (world : W) (t : T) . comprehended(world,t) ⟶ (∀(x : W) (v : T) . comprehended(x,v) ⟶ (∃(u : T) . earlier(u,v) ∧ completed(x,u))) ⟶ (∀(x : W) (u, v : T) . earlier(u,v) ⟶ completed(x,u) ⟶ comprehended(x,v) ⟶ ¬rejuvenatedByThought(x,v)) ⟶ (∃(u : T) . earlier(u,t) ∧ completed(world,u)) ∧ ¬rejuvenatedByThought(world,t)
~~~

**范围**　序言末尾说的是同一个世界。思想来得晚与灰色画不出青春是原段相接的两层意思，第二层另作前提。

## 法的理念包含概念及其实现

[§§1–2，初印本 3–4 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P1>)

> Die Gestaltung, welche sich der Begriff in seiner Verwirklichung gibt

第 1 节把法的理念规定为这门科学的对象。概念在实现中给自己的形态也关系到我们怎样认识概念。第 2 节交代这门科学从哪里讲起，法的概念在前面的哲学研究中已经得出。

### 1158

推论　[`shapeOfTheRealizedConcept`](../../PhilosophyLean/HegelSpiritRight.lean#L741)

设概念在实现中给自己的形态有别于仅仅作为概念的形式，认识概念又须顾及它在实现中给自己的形态。于是每当认识了概念，所顾及的就有这样一种有别的形态，不会只及于前一种形式。

~~~text
∀(F, K : 𝒰) (asConcept : F) (takesShape : F → Prop) (takesAccount : K → F → Prop) (knowsConcept : K → Prop) . (∃(f : F) . takesShape(f) ∧ f ≠ asConcept) ⟶ (∀(k : K) (f : F) . knowsConcept(k) ⟶ takesShape(f) ⟶ takesAccount(k,f)) ⟶ ∀(k : K) . knowsConcept(k) ⟶ (∃(f : F) . takesShape(f) ∧ takesAccount(k,f) ∧ f ≠ asConcept) ∧ ¬(∀(f : F) . takesAccount(k,f) ⟶ f = asConcept)
~~~

**范围**　第 1 节附释末句的「另一必要环节」是就认识概念本身说的。第 2 节另交代法概念的演绎放在前面的学科。

## 修院旧日的功用与环境改变后的存续理由

[导论 §§1–3，尤 §3 说明，初印本 8–9 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P3>)

> für Aufrechthaltung der Klöster

开垦荒地、安置人口、传抄和教学是修院曾有的功绩。若把这些功绩当作修院继续存在的根据，黑格尔指出，环境完全改变后，恰可在这些方面得出修院已属多余的结论。

### 1157

推论　[`serviceInChangedConditions`](../../PhilosophyLean/HegelSpiritRight.lean#L1459)

设修院做过的事中有当时需要修院做的，情势改变后这些事都已无须修院来做，而凭某项功绩主张维持修院还须眼下有这项需要。于是确有一项以往所需的功用如今已无此需要，旧日功绩中也没有一项能据此说明该保留修院。

~~~text
∀(S : 𝒰) (served, neededThen, neededNow, supportsContinuance : S → Prop) . (∃(s : S) . served(s) ∧ neededThen(s)) ⟶ (∀(s : S) . served(s) ⟶ ¬neededNow(s)) ⟶ (∀(s : S) . supportsContinuance(s) ⟶ neededNow(s)) ⟶ (∃(s : S) . served(s) ∧ neededThen(s) ∧ ¬neededNow(s)) ∧ ¬(∃(s : S) . served(s) ∧ supportsContinuance(s))
~~~

**范围**　原文列举垦荒、安置人口、教学和传抄。「至少就此而言」把结论限制在据这些功绩提出的理由上。neededNow 指还需要修院承担该事。

## 抽去一切规定的能力

[§5 及附释，初印本 16–17 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P5>)

> die Flucht aus allem Inhalte als einer Schranke

意志能抽去欲望、需要乃至自己规定的目的。附释写到只愿停留在这种抽象中的意志。它说要普遍平等，一旦落实便有具体的安排和个人，恰恰又要把这种规定性消灭。

### 1159

推论　[`abstractingFromAPositedEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L755)

凡我在自己这里遇到的规定，或我自己设下的规定，我都能抽去。若已有一项自己设下的规定，则一切已遇的规定都能抽去，自己设下的也确有一项能抽去。

~~~text
∀(C : 𝒰) (found, posited, canAbstract : C → Prop) . (∀(x : C) . found(x) ∨ posited(x) ⟶ canAbstract(x)) ⟶ (∃(x : C) . posited(x)) ⟶ (∀(x : C) . found(x) ⟶ canAbstract(x)) ∧ (∃(x : C) . posited(x) ∧ canAbstract(x))
~~~

**范围**　canAbstract 表示能力。第 5 节附释随后考察把这种能力单独当作自由的情况。

### 1160

推论　[`negativeFreedomAndInstitutions`](../../PhilosophyLean/HegelSpiritRight.lean#L1474)

一般平等要成为现实，设它所需的秩序中有一项包含具体分殊。若要这种现实就也要它所需的秩序，而消极意志排斥一切这样的分殊，那么它排斥了所需的秩序中的一项，也就没有意愿这种平等成为现实。

~~~text
∀(O : 𝒰) (required, differentiated, willed : O → Prop) (willsEqualityAsActual : Prop) . (∃(o : O) . required(o) ∧ differentiated(o)) ⟶ (willsEqualityAsActual ⟶ ∀(o : O) . required(o) ⟶ willed(o)) ⟶ (∀(o : O) . differentiated(o) ⟶ ¬willed(o)) ⟶ (∃(o : O) . required(o) ∧ ¬willed(o)) ∧ ¬willsEqualityAsActual
~~~

**范围**　第 5 节附释以普遍平等和普遍的宗教生活为例，具体说到制度与个人的分殊。意愿一种现实也意愿其必要条件，是把这段推论写全时明列的前提。

## 意志在给自己的规定中仍与自身同在

[§§6–7，初印本 17–19 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P6>)

> die Abstraktion von aller Bestimmtheit

第 6 节说，单把抽象当成一个环节，它就已经有了特定的性质。第 7 节的个别性包含了自我在规定中同自身的关系。它知道这项规定是自己所立，自己也能从中退回。

### 1161

推论　[`abstractionTakenByItself`](../../PhilosophyLean/HegelSpiritRight.lean#L766)

把抽去一切规定这个环节单独提出。设这样就有了片面性，单取这一面的抽象性本身就算它的一个规定，片面的环节又是有限的。于是这个环节是有限的，能举出属于它的规定，不能说它全无规定。

~~~text
∀(M, D : 𝒰) (abstractsAlone, oneSided, finiteMoment : M → Prop) (determination : M → D → Prop) (beingAbstract : D) (m : M) . abstractsAlone(m) ⟶ (∀(x : M) . abstractsAlone(x) ⟶ oneSided(x)) ⟶ (∀(x : M) . oneSided(x) ⟶ abstractsAlone(x) ⟶ determination(x,beingAbstract)) ⟶ (∀(x : M) . oneSided(x) ⟶ finiteMoment(x)) ⟶ finiteMoment(m) ∧ (∃(d : D) . determination(m,d)) ∧ ¬(∀(d : D) . ¬determination(m,d))
~~~

**范围**　第 6 节附释谈抽象这个环节自身的规定。充当见证的是它的抽象性。第 5 节说被抽去的是意志里的种种确定内容。

### 1162

推论　[`stayingWithOneselfInThisDetermination`](../../PhilosophyLean/HegelSpiritRight.lean#L780)

自我规定包含设下一项规定，也包含知道自己所设的规定是自己的，并能抽去它。若能抽去它就没有被它束缚，那么在这次自我规定中，有一项规定是自己设下的，自己知道它属于自己，也没有被它束缚。

~~~text
∀(A, C : 𝒰) (posits, knowsAsOwn, tied, canAbstract : A → C → Prop) (selfDetermines : A → Prop) (a : A) . selfDetermines(a) ⟶ (∀(i : A) . selfDetermines(i) ⟶ (∃(c : C) . posits(i,c))) ⟶ (∀(i : A) (c : C) . selfDetermines(i) ⟶ posits(i,c) ⟶ knowsAsOwn(i,c) ∧ canAbstract(i,c)) ⟶ (∀(i : A) (c : C) . canAbstract(i,c) ⟶ ¬tied(i,c)) ⟶ (∃(c : C) . posits(a,c) ∧ knowsAsOwn(a,c) ∧ ¬tied(a,c))
~~~

**范围**　第 7 节说这个规定只是一种可能。三个判断都落在同一项规定上。这里把自我规定的内容展开为前提。

## 用意志作主语的困难

[§7 附释，初印本 19–20 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P7>)

> Tätigkeit und Rückkehr in sich

说「意志规定自身」时，语法容易让意志看起来在规定以前就已现成。黑格尔把规定、扬弃规定、返回自身这一活动写进了什么叫作意志。

### 1163

推论　[`willAsMediatingActivity`](../../PhilosophyLean/HegelSpiritRight.lean#L794)

若意志必有设下规定又扬弃这项规定的活动，并通过这种活动返回自身，那么对任何意志，都不能说它没有通过任何一项所设的规定返回自身。

~~~text
∀(W, C : 𝒰) (will : W → Prop) (posits, sublates, returnsThrough : W → C → Prop) . (∀(w : W) . will(w) ⟶ (∃(c : C) . posits(w,c) ∧ sublates(w,c))) ⟶ (∀(w : W) (c : C) . will(w) ⟶ posits(w,c) ⟶ sublates(w,c) ⟶ returnsThrough(w,c)) ⟶ ∀(w : W) . will(w) ⟶ ¬(∀(c : C) . posits(w,c) ⟶ ¬returnsThrough(w,c))
~~~

**范围**　第 7 节附释末说，语句把意志当作主词说出来，容易把意志说成在规定活动以前便已现成的东西。这里的同一 w 指整个活动，各环节没有排成先后时刻。

**相关校读证明**　[GPR.theDeterminationThroughWhichWillReturns](../companion/GPR.md#s1)

## 意志在所遇的世界中实现目的

[§8，初印本 20–21 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P8>)

> durch die Vermittlung der Tätigkeit und eines Mittels

就意志以自我意识面对外部世界而言，目的起初是主观的。第 8 节在这里写入活动与手段。第 28 节回到此处，进一步讲目的的内容本身怎样展开。

### 1164

概念与条件　[`mediationOfASubjectiveEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L1487)

在第 8 节所说的形式意志这里，设每一项转入客观性的主观目的，都经由以它为目的的活动和该活动所用的手段。于是对每一项这样实现的目的，都有服务于它的手段，且能指出为这一目的使用它的活动。

~~~text
∀(E, A, M : 𝒰) (translated : E → Prop) (activity : E → A → Prop) (uses : A → M → Prop) (serves : M → E → Prop) . (∀(e : E) . translated(e) ⟶ (∃(a : A) (m : M) . activity(e,a) ∧ uses(a,m) ∧ serves(m,e))) ⟶ ∀(e : E) . translated(e) ⟶ (∃(m : M) . serves(m,e) ∧ (∃(a : A) . activity(e,a) ∧ uses(a,m)))
~~~

**范围**　译式调整了见证的次序。活动和手段的存在来自原段对这种转化的说明。

## 作为内容的意志规定

[§§8–9，初印本 20–21 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P9>)

> verwirklichter, ausgeführter Zweck

意志自己的规定构成它的内容。依第 8 节所述的形式，这个内容作为目的既可在表象中，也可经过活动在外部得到实行。

### 1166

推论　[`meansUsedToExecuteThisEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L1511)

已有一项内在目的，而且它已执行。若每项已执行的目的都经由为此目的的活动和该活动使用的手段，就有服务于这项内在目的的手段，也有为此目的使用它的活动。

~~~text
∀(C, A, M : 𝒰) (inner, executed : C → Prop) (act : C → A → Prop) (uses : A → M → Prop) (serves : M → C → Prop) (c : C) . inner(c) ⟶ executed(c) ⟶ (∀(e : C) . executed(e) ⟶ (∃(a : A) (m : M) . act(e,a) ∧ uses(a,m) ∧ serves(m,e))) ⟶ (∃(m : M) . serves(m,c) ∧ inner(c) ∧ (∃(a : A) . act(c,a) ∧ uses(a,m)))
~~~

**范围**　第 9 节明引第 8 节，证明据此调用第 1164 项。已执行写在前提中，未从怀有目的推出执行成功。

## 自在的规定已有存在的形态

[§10 附释，初印本 21–22 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P10>)

> eine eigene Gestalt des Gegenstandes

附释用空间与时间说明同一对象的自在和自为可以有不同的存在形态。接下来的自然意志更直接地展示了这种有限性。

### 1165

概念与条件　[`existenceOfTheFirstShape`](../../PhilosophyLean/HegelSpiritRight.lean#L1499)

若一次认识只到达对象自在地是什么，而这自在的规定也有它自己的存在形态，只到达此处又还没有把握对象的真理，那么这次认识停留的确是一种已有的形态，却还没有把握对象的真理。

~~~text
∀(F, K : 𝒰) (firstShape, existsAsShape : F → Prop) (stopsAt : K → F → Prop) (knowsInTruth : K → Prop) (k : K) . (∃(f : F) . firstShape(f) ∧ stopsAt(k,f)) ⟶ (∀(f : F) . firstShape(f) ⟶ existsAsShape(f)) ⟶ (∀(j : K) (f : F) . firstShape(f) ⟶ stopsAt(j,f) ⟶ ¬knowsInTruth(j)) ⟶ (∃(f : F) . existsAsShape(f) ∧ stopsAt(k,f)) ∧ ¬knowsInTruth(k)
~~~

**范围**　第 10 节附释连说两点，并预告自然意志和形式法的情形。stopsAt 表示止于此处，已经谈到这一规定的认识未必止于它。

## 自然意志怎样有了内容

[§§10–11，初印本 21–22 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P11>)

> Triebe, Begierden, Neigungen

冲动、欲望和倾向是意志发现自己本来就有的内容。黑格尔把这种内容的来源追溯到意志的合理性，又把它眼下被给予的方式称作直接性。

### 1167

推论　[`immediacyOfNaturalWill`](../../PhilosophyLean/HegelSpiritRight.lean#L1523)

设有自然冲动，且这时自然冲动的内容自在地合乎理性，尚未取得合乎理性的形式。于是确有这样的内容，单从内容自在地合理还推不出形式也已合理。

~~~text
∀(C : 𝒰) (naturalDrive, rationalInItself, rationalInForm : C → Prop) . (∃(x : C) . naturalDrive(x)) ⟶ (∀(x : C) . naturalDrive(x) ⟶ rationalInItself(x) ∧ ¬rationalInForm(x)) ⟶ (∃(x : C) . rationalInItself(x) ∧ ¬rationalInForm(x)) ∧ ¬(∀(x : C) . rationalInItself(x) ⟶ rationalInForm(x))
~~~

**范围**　第 10 节把所论意志限定为起初自在地自由的意志。第 11 节所指还有欲求和偏好，形式说的是它们在这个阶段呈现为直接给定。

## 决断怎样规定满足的对象和方式

[§§12–13，初印本 23–24 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P12>)

> vielerlei Gegenstände und Weisen der Befriedigung

许多冲动并存，每一种又都容许多种对象和满足方式。决断使意志在这两重未定中取得个别性。第 13 节说意志藉此成为某一个体的意志。

### 1168

推论　[`resolvingTheDoubleIndeterminacy`](../../PhilosophyLean/HegelSpiritRight.lean#L2020)

设现实的意志必有决断，决断从诸冲动中确定一项，并就它选定对象和方式，选定的又是可能满足这项冲动的对象和方式。于是对每次这样的现实意愿，都能给出所取的冲动和就它选定的可能满足。

~~~text
∀(W, D, O, M : 𝒰) (actualWill, resolves : W → Prop) (takesUp : W → D → Prop) (settles : W → D → O → M → Prop) (satisfies : D → O → M → Prop) . (∀(w : W) . actualWill(w) ⟶ resolves(w)) ⟶ (∀(w : W) . resolves(w) ⟶ (∃(d : D) . takesUp(w,d) ∧ (∃(o : O) (m : M) . settles(w,d,o,m)))) ⟶ (∀(w : W) (d : D) (o : O) (m : M) . settles(w,d,o,m) ⟶ satisfies(d,o,m)) ⟶ ∀(w : W) . actualWill(w) ⟶ (∃(d : D) (o : O) (m : M) . takesUp(w,d) ∧ satisfies(d,o,m) ∧ settles(w,d,o,m))
~~~

**范围**　第 12 节所说的双重未定涉及并列的许多冲动以及各自多样的对象和满足方式。satisfies 只表示一种可能的满足。决断的内容在第 13 节还只是形式地属于这个个体。

## 任意选择所依赖的内容

[§§14–15，初印本 24–26 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P15>)

> die Abhängigkeit von dem innerlich oder äußerlich gegebenen Inhalte

反思使意志能够从一个既有的内容退回自身，再把另一项当作可能的目的。黑格尔称这样规定的自由为任意。能选择的自觉还留下一个环节，即意志究竟以什么为自己的目的。

### 1170

推论　[`dependenceInChoosing`](../../PhilosophyLean/HegelSpiritRight.lean#L2050)

设每次这样的决断都选择了给定的内容，而每一给定的内容都可舍弃。于是就每次决断而言，能指出一项所选的给定内容是可舍弃的，同时不能说所选的全都无须给定。

~~~text
∀(D, C : 𝒰) (decision : D → Prop) (chooses : D → C → Prop) (given, mayRelinquish : C → Prop) . (∀(d : D) . decision(d) ⟶ (∃(x : C) . chooses(d,x) ∧ given(x))) ⟶ (∀(x : C) . given(x) ⟶ mayRelinquish(x)) ⟶ ∀(d : D) . decision(d) ⟶ (∃(x : C) . chooses(d,x) ∧ given(x) ∧ mayRelinquish(x)) ∧ ¬(∀(x : C) . chooses(d,x) ⟶ ¬given(x))
~~~

**范围**　第 14 节说我仍依赖内容，却不系于这一项或那一项。给定可来自内部冲动或外部现实。mayRelinquish 说能放下，故与眼下作此选择相容。

### 1171

推论　[`abstractCertaintyOfFreedom`](../../PhilosophyLean/HegelSpiritRight.lean#L806)

设处在任意选择阶段的意志确信自己自由，尚未以自由自身为目的，而自由的真理须有这项目的。于是这时的意志已有这种确信，还未达到这样的自由。光有这种确信并不够。

~~~text
∀(W : 𝒰) (arbitraryChoice, certainOfFreedom, freedomAsEnd, freedomInTruth : W → Prop) (w : W) . arbitraryChoice(w) ⟶ (∀(u : W) . arbitraryChoice(u) ⟶ certainOfFreedom(u) ∧ ¬freedomAsEnd(u)) ⟶ (∀(u : W) . freedomInTruth(u) ⟶ freedomAsEnd(u)) ⟶ certainOfFreedom(w) ∧ ¬freedomInTruth(w) ∧ ¬(∀(u : W) . certainOfFreedom(u) ⟶ freedomInTruth(u))
~~~

**范围**　第 15 节附释从反思说到抽象的确定性，又说反思还没有以自身为内容和目的。第 21 节再说以自由自身为内容、对象和目的。

## 重新选择与意志的有限性

[§16，初印本 26 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P16>)

> Das im Entschluß Gewählte

放弃已经选定的内容，用另一项代替，这件事可以无穷重复。每次新选的内容依然有别于选择的形式。未决本身也只是意志的一个抽象环节。

### 1169

推论　[`replacingAnyChosenContent`](../../PhilosophyLean/HegelSpiritRight.lean#L2034)

设初次选择的内容是给定的，以后各次都换上一项内容。若由这种更换所得的内容仍是与选择形式有别的给定内容，而这样的内容是有限的，则任取第几次，内容仍然这样给定，仍是有限的。

~~~text
∀(C : 𝒰) (given, finiteContent : C → Prop) (replaces : C → C → Prop) (chosen : ℕ → C) . given(chosen(0)) ⟶ (∀(n : ℕ) . replaces(chosen(n),chosen(n + 1))) ⟶ (∀(x, y : C) . given(x) ⟶ replaces(x,y) ⟶ given(y)) ⟶ (∀(x : C) . given(x) ⟶ finiteContent(x)) ⟶ ∀(n : ℕ) . given(chosen(n)) ∧ finiteContent(chosen(n))
~~~

**范围**　第 16 节说可一直这样越出原先的内容。归纳只说明每一次更换。given 在这里取与形式相分离这一层意思。原文末句还说，退回犹疑无定也只是另一个片面环节。

## 冲动相互妨碍时的取舍

[§17，初印本 26–27 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P17>)

> das Maß somit nicht in sich selbst hat

一种冲动要得到满足，另一种便须退让或牺牲。每种冲动都朝自己的方向去，本身并不含有衡量取舍的尺度。这里黑格尔也说到盘算哪一种满足更大。

### 1172

推论　[`interferenceOfDrives`](../../PhilosophyLean/HegelSpiritRight.lean#L2062)

若在所论情形中，满足这一冲动就得牺牲另一冲动的满足，而作此牺牲就不能满足后者，便没有同时满足这两项的情形。

~~~text
∀(D, S : 𝒰) (satisfied, yields : D → S → Prop) (x, y : D) . (∀(s : S) . satisfied(x,s) ⟶ yields(y,s)) ⟶ (∀(s : S) . yields(y,s) ⟶ ¬satisfied(y,s)) ⟶ ¬(∃(s : S) . satisfied(x,s) ∧ satisfied(y,s))
~~~

**范围**　第 17 节并列从属与牺牲，证明取牺牲。黑格尔接下去说，冲动只有它自己规定的方向，尺度不在冲动自己之内。

## 反思把个别的满足放进幸福的整体

[§§19–20，初印本 27–28 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P20>)

> mit einem Ganzen der Befriedigung

把冲动放在一起比较，再联系手段、后果及满足的整体，冲动就成了思想加工的材料。第 20 节把这种形式的普遍性同教养联系起来，后面第 187 节再谈它在市民社会里的作用。

### 1173

推论　[`reflectionAndPurification`](../../PhilosophyLean/HegelSpiritRight.lean#L2073)

若这里的反思把冲动与整个满足即幸福相比较，在这种比较中把形式的普遍性带给冲动，又以此使它脱去粗野，那么进入这种反思的冲动就同幸福整体相联系，具有了形式的普遍性，也经过了这种陶冶。

~~~text
∀(D, H : 𝒰) (reflected, formallyUniversal, refined : D → Prop) (comparesWith : D → H → Prop) (happiness : H) . (∀(d : D) . reflected(d) ⟶ comparesWith(d,happiness)) ⟶ (∀(d : D) . reflected(d) ⟶ comparesWith(d,happiness) ⟶ formallyUniversal(d)) ⟶ (∀(d : D) . formallyUniversal(d) ⟶ refined(d)) ⟶ ∀(d : D) . reflected(d) ⟶ comparesWith(d,happiness) ∧ formallyUniversal(d) ∧ refined(d)
~~~

**范围**　第 19 节说要从概念把握意志规定的合理体系。第 20 节还提到把冲动互相比较，比较手段、后果等。此处 refined 只记这种外在比较的作用。

## 自由本身成为意志的对象

[§§21、27–29，初印本 28–29、33–34 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P27>)

> der freie Wille, der den freien Willen will

第 21 节把普遍性写进意志的内容和目的。第 27 节接着说明，以自由为对象，也就要求自由取得合理的系统并具有直接的现实。第 29 节由自由意志的定在说到法。

### 1174

推论　[`rightAsExistenceOfFreeWill`](../../PhilosophyLean/HegelSpiritRight.lean#L2087)

给定自由意志与它的合理体系。若自由意志要求这样的体系成为现实，又凡自由意志的定在就是法，则这项意志要求这个体系成为现实。若这个体系给了它定在，便是它所实现的法。

~~~text
∀(W, S : 𝒰) (free : W → Prop) (systemOf, aimsAtActuality, existenceOf, rightOf : W → S → Prop) (w : W) (s : S) . free(w) ⟶ systemOf(w,s) ⟶ (∀(u : W) (x : S) . free(u) ⟶ systemOf(u,x) ⟶ aimsAtActuality(u,x)) ⟶ (∀(u : W) (x : S) . free(u) ⟶ existenceOf(u,x) ⟶ rightOf(u,x)) ⟶ aimsAtActuality(w,s) ∧ (existenceOf(w,s) ⟶ rightOf(w,s))
~~~

**范围**　第 27 节谈以自由为对象，客观性兼指自由的合理体系及这个体系的直接现实。后半句依第 29 节，保留取得定在的条件。

## 概念的展开和各环节取得独立形态的时间

[§32 及附释，初印本 37–38 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P32>)

> aber nicht in der zeitlichen Entwicklung

家庭的论述以前面财产权、契约和道德的概念规定为前提。黑格尔提醒，历史上要等到教养发展到较高程度，这些规定才各自形成独立的形态。

### 1175

推论　[`familyAndItsPresuppositions`](../../PhilosophyLean/HegelSpiritRight.lean#L2099)

若家庭的一项概念前提作为独立形态没有在时间上先于家庭，而这些前提在概念展开中都先于家庭，则有一项在概念上先行而作为独立形态没有在时间上先行。从前一种先行不能一概推到后一种。

~~~text
∀(F : 𝒰) (presupposes : F → F → Prop) (priorInConcept, earlierAsShape : F → F → Prop) (family : F) . (∃(x : F) . presupposes(family,x) ∧ ¬earlierAsShape(x,family)) ⟶ (∀(x : F) . presupposes(family,x) ⟶ priorInConcept(x,family)) ⟶ (∃(x : F) . priorInConcept(x,family) ∧ ¬earlierAsShape(x,family)) ∧ ¬(∀(x : F) . priorInConcept(x,family) ⟶ earlierAsShape(x,family))
~~~

**范围**　第 32 节附释明举所有权、契约和道德，谈到较高的教化才让这些环节有各自的独立形态。时间关系是所据的原文判断。

## 人格、权利能力与尊重他人

[§§35–36，初印本 41–42 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P36>)

> sei eine Person und respektiere die anderen als Personen

在内心和外在存在上受到各种具体规定的我，仍能知道自己是自由的。黑格尔以人格为形式法的基础，从中说到权利能力，接着用命令的形式写出这种关系怎样及于他人。

### 1177

推论　[`personInFinitude`](../../PhilosophyLean/HegelSpiritRight.lean#L2133)

设一个有限的个人把自己知道为抽象而自由的我，以这样的自我关系成为人格，且人格包含权利能力。那么正是这个有限的个人，在其有限性中是人格，具有权利能力。

~~~text
∀(A : 𝒰) (finiteIndividual, knowsAsFreeI, person, capacityForRight : A → Prop) (a : A) . finiteIndividual(a) ⟶ knowsAsFreeI(a) ⟶ (∀(i : A) . knowsAsFreeI(i) ⟶ person(i)) ⟶ (∀(i : A) . person(i) ⟶ capacityForRight(i)) ⟶ finiteIndividual(a) ∧ person(a) ∧ capacityForRight(a)
~~~

**范围**　第 35 节正文及附释所说的自知有特定内容，knowsAsFreeI 取其作为抽象、自由的我的规定。权利能力取第 36 节首句。

### 1178

推论　[`respectForOtherPersons`](../../PhilosophyLean/HegelSpiritRight.lean#L2145)

若遵行法的命令就是自己成为人格并尊重每一位他人为人格，那么任取两位相异而都遵行这项命令的人，就有双方各自对另一位的尊重。

~~~text
∀(A : 𝒰) (person, complies : A → Prop) (respectsAsPerson : A → A → Prop) . (∀(x : A) . complies(x) ⟶ person(x) ∧ (∀(y : A) . person(y) ⟶ y ≠ x ⟶ respectsAsPerson(x,y))) ⟶ ∀(a, b : A) . a ≠ b ⟶ complies(a) ⟶ complies(b) ⟶ respectsAsPerson(a,b) ∧ respectsAsPerson(b,a)
~~~

**范围**　第 36 节用单数命令式。这里分别假定两人都遵行，才各自得到另一方的尊重。respectsAsPerson 只指作为人格受到尊重。

## 个人的特殊目的在抽象法中的位置

[§§34–35、37，初印本 41–43 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P37>)

> Die Besonderheit des Willens

欲望、需要和利益都属于意志的整个意识。抽象人格取意志作为个别者对自身的普遍关系，所以判断形式法权时，尚用不到我的利益和福祉。

### 1176

推论　[`particularityOfTheIndividual`](../../PhilosophyLean/HegelSpiritRight.lean#L2118)

个人有特殊目的。设这样的目的在整个意志意识中占有位置，尚未包含在抽象人格本身里面。于是能指出一项在意志意识中而不在抽象人格这一规定中的内容，后者没有包尽前者。

~~~text
∀(A, C : 𝒰) (purpose, inConsciousness, inAbstractPersonality : A → C → Prop) (a : A) . (∃(x : C) . purpose(a,x)) ⟶ (∀(i : A) (x : C) . purpose(i,x) ⟶ inConsciousness(i,x)) ⟶ (∀(i : A) (x : C) . purpose(i,x) ⟶ ¬inAbstractPersonality(i,x)) ⟶ (∃(x : C) . inConsciousness(a,x) ∧ ¬inAbstractPersonality(a,x)) ∧ ¬(∀(x : C) . inConsciousness(a,x) ⟶ inAbstractPersonality(a,x))
~~~

**范围**　第 34 节说到确定的目的。第 37 节据特殊性在这里的位置，说明特殊利益、福利、动机和意图在形式法中的地位。

## 对具体行动的许可和不得侵犯人格的要求

[§§37–38，初印本 43 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P38>)

> eine Erlaubnis oder Befugnis

把抽象法放回内容更丰富的道德和伦理关系，它给具体行动的规定还只是许可。它要求必须做到的事集中在不侵犯人格及由此产生的权利。采用肯定措辞的命令也要这样理解。

### 1179

推论　[`prohibitionUnderlyingACommand`](../../PhilosophyLean/HegelSpiritRight.lean#L2158)

设每项以肯定形式说出的法的命令都根据一项禁令，凡遵行这项命令的行动都满足该禁令的要求。满足禁令的要求就不触犯它。于是对每项这样的命令，都有一项在其下的禁令，凡触犯它的行动都没有遵行这项命令。

~~~text
∀(C, P, A : 𝒰) (command : C → Prop) (grounds : P → C → Prop) (requires, violates : P → A → Prop) (follows : C → A → Prop) . (∀(c : C) . command(c) ⟶ (∃(p : P) . grounds(p,c) ∧ (∀(a : A) . follows(c,a) ⟶ requires(p,a)))) ⟶ (∀(p : P) (a : A) . requires(p,a) ⟶ ¬violates(p,a)) ⟶ ∀(c : C) . command(c) ⟶ (∃(p : P) . grounds(p,c) ∧ (∀(a : A) . violates(p,a) ⟶ ¬follows(c,a)))
~~~

**范围**　第 38 节把这里的必要性限定在不侵犯人格及由人格而来者。先就命令确定所据的禁令，再看一个个行动。requires 表示行动满足该禁令的要求。

### 1180

推论　[`permissionInRelationToConcreteAction`](../../PhilosophyLean/HegelSpiritRight.lean#L2172)

把抽象法所强制的限在消极的不侵犯，把许可的限在不侵犯人格者。就具体行动多出来的肯定内容而言，若准许这样做，那么抽象法没有要求非得作出这项具体行动，作出它也不侵犯人格。

~~~text
∀(A : 𝒰) (positiveAction, permitted, violatesPersonality, requiredByAbstractRight : A → Prop) . (∀(a : A) . requiredByAbstractRight(a) ⟶ ¬positiveAction(a)) ⟶ (∀(a : A) . permitted(a) ⟶ ¬violatesPersonality(a)) ⟶ ∀(a : A) . positiveAction(a) ⟶ permitted(a) ⟶ ¬requiredByAbstractRight(a) ∧ ¬violatesPersonality(a)
~~~

**范围**　第 38 节说到具体行动以及道德和伦理关系里更为丰富的内容。positiveAction 表示这里多出的确定内容，须与同节末所说命令的肯定表述区别开。

## 具体行动中行使权利的余地

[§38，初印本 43 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P38>)

> eine Erlaubnis oder Befugnis

第 38 节把法在具体行动中的规定说成许可，并把不得侵犯人格及其权利写为抽象法提出的必然要求。以下分别列出行使权利、暂不行使和侵害行为所受的限制。

### 1441

推论　[`optional_exercise`](../../PhilosophyLean/HegelRight.lean#L24)

若有合乎法的做法行使此权，也有合乎法的做法不行使，则行使被许可且并非必需。

~~~text
∀(Course : 𝒰) (lawful, exercise : Course → Prop) . Permitted(lawful, exercise) ⟶ Permitted(lawful, λ(choice : Course) . ¬exercise(choice)) ⟶ Permitted(lawful, exercise) ∧ ¬Required(lawful, exercise)
~~~

**范围**　合法途径有两个不同见证。对这次是否另负伦理义务不下断言。

### 1442

例证　[`exercise_optional_and_violation_excluded`](../../PhilosophyLean/HegelRight.lean#L43)

给定行使、暂不行使和侵犯他人权利三种选择，前两种合法时，在只排除第三种的规定下，行使可选，侵犯不获许可。

~~~text
(Permitted(lawfulHere, exerciseHere) ∧ ¬Required(lawfulHere, exerciseHere)) ∧ ¬Permitted(lawfulHere, λ(choice : Course) . choice = violateAnothersRight)
~~~

**范围**　把抽象法的限制写入合法路径，再检查限定内的自由。禁止侵犯是输入。

## 从所有权到契约以及契约中的特殊意志

[§§40、71、74–75、81，初印本 44、75–76、78、86–87 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P40>)

> haben beide nur als Eigentümer füreinander Dasein

第 40 节先给出展开的次序。所有人在让与中同另一所有人发生关系，两人以共同意志规定财产的去向。各自的意志还能同这项共同规定相背，后文由此转入不法。

### 1182

推论　[`theCommonWillInTransfer`](../../PhilosophyLean/HegelSpiritRight.lean#L2195)

在契约关系内，若转让必有让与方定下让出的意愿，而且这份意愿只有在另一方也愿意接受时才定下来，那么只要两人之间确有转让，就有同一项财产，一方决意让出而另一方愿意接受。

~~~text
∀(A, X : 𝒰) (transfer, givesUp, accepts : A → A → X → Prop) . (∀(a, b : A) (x : X) . transfer(a,b,x) ⟶ givesUp(a,b,x)) ⟶ (∀(a, b : A) (x : X) . givesUp(a,b,x) ⟶ accepts(b,a,x)) ⟶ ∀(a, b : A) . (∃(x : X) . transfer(a,b,x)) ⟶ (∃(x : X) . transfer(a,b,x) ∧ givesUp(a,b,x) ∧ accepts(b,a,x))
~~~

**范围**　第 40 节先提共同意志，第 74 节明说一方的愿意要在另一方的愿意存在时才达到决断。givesUp 只取契约中的这种决意。

### 1183

推论　[`commonWillAndParticularWill`](../../PhilosophyLean/HegelSpiritRight.lean#L2208)

设有契约中的意志，它由双方共同设立，仍有其特殊性，尚未因此就是自在自为的普遍意志。于是确有共同设立而仍特殊、并非自在自为地普遍的意志，单凭共同设立还得不到这种普遍性。

~~~text
∀(W : 𝒰) (contractual, positedTogether, universalInItself, particular : W → Prop) . (∃(w : W) . contractual(w)) ⟶ (∀(w : W) . contractual(w) ⟶ positedTogether(w) ∧ particular(w)) ⟶ (∀(w : W) . contractual(w) ⟶ ¬universalInItself(w)) ⟶ (∃(w : W) . positedTogether(w) ∧ particular(w) ∧ ¬universalInItself(w)) ∧ ¬(∀(w : W) . positedTogether(w) ⟶ universalInItself(w))
~~~

**范围**　依第 75 节对契约中同一意志的限定和第 81 节对双方特殊意志的说明。这里把这一点用回第 40 节从契约到不法的划分。

## 以契约取得的请求所及何物

[§40 附释，初印本 45–46 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P40>)

> das persönliche Recht wesentlich Sachenrecht ist

附释批评把法律材料分成人法和物法时混入家庭、身份等规定。契约权利要由对方履行，却以特定给付为内容。这要求说清另一方究竟让出了什么。

### 1184

推论　[`performanceDueUnderAContract`](../../PhilosophyLean/HegelSpiritRight.lean#L2223)

若甲依契约应给乙的正是乙的权利所及、甲所能让出的东西，而甲能让出的东西不会是甲这个人格本身，那么只要甲确有应给乙的东西，就能指出一项属于该权利对象的给付，它有别于甲本身。

~~~text
∀(A, X : 𝒰) (owes : A → A → X → Prop) (objectOfClaim : A → X → Prop) (alienableBy : X → A → Prop) (personOf : X → A → Prop) . (∀(a, b : A) (x : X) . owes(a,b,x) ⟶ objectOfClaim(b,x) ∧ alienableBy(x,a)) ⟶ (∀(x : X) (a : A) . alienableBy(x,a) ⟶ ¬personOf(x,a)) ⟶ ∀(a, b : A) . (∃(x : X) . owes(a,b,x)) ⟶ (∃(x : X) . owes(a,b,x) ∧ objectOfClaim(b,x) ∧ ¬personOf(x,a))
~~~

**范围**　第 40 节附释批评法权的分类。甲和乙各以人格参与，证明依原文结尾追踪权利所指向的东西。人本身不可让渡这一步在第 66 节再说。

## 人格给自己的外在领域

[§§39、41–42，初印本 43–44、47 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P41>)

> eine äußere Sphäre ihrer Freiheit

人格首先在自身中同自身相关，又发现自己面前已有一个自然世界。第 41 节把外在领域写成它取得现实的条件，第 42 节将与自由直接有别的外物称为物。

### 1181

推论　[`externalRealityOfPersonality`](../../PhilosophyLean/HegelSpiritRight.lean#L2183)

人格要作为理念须有自由的领域。若在眼下这个直接的规定中，构成这领域的是与人格可分离的外在者，那么每个取得这种现实的人格都有这样的领域，它是外在的，又能与这个人格分离。

~~~text
∀(A, X : 𝒰) (realized : A → Prop) (sphere, separable : A → X → Prop) (external : X → Prop) . (∀(a : A) . realized(a) ⟶ (∃(x : X) . sphere(a,x))) ⟶ (∀(a : A) (x : X) . sphere(a,x) ⟶ separable(a,x) ∧ external(x)) ⟶ ∀(a : A) . realized(a) ⟶ (∃(x : X) . sphere(a,x) ∧ separable(a,x) ∧ external(x))
~~~

**范围**　第 39 节说人格给自己以现实。第 41 节从人格最初的抽象规定去说明这个领域的规定，论域限于这一步。

## 在抽象法范围内作为物的东西

[§§41–43，初印本 47–48 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P42>)

> Das von dem freien Geiste unmittelbar Verschiedene

第 42 节从自由精神的外在者说起。第 43 节随即限定这一处讨论的范围，另在附释中交代精神活动的成果怎样也能取得外在形态。

### 1185

推论　[`thingsAsExternalToThePerson`](../../PhilosophyLean/HegelSpiritRight.lean#L2242)

若这里直接外在于自由精神的就是物，物没有人格也不是权利主体，那么凡有人格或是权利主体的，就不属这种直接外在者。

~~~text
∀(X : 𝒰) (immediatelyExternal, thing, personal, bearerOfRight : X → Prop) . (∀(x : X) . immediatelyExternal(x) ⟶ thing(x)) ⟶ (∀(x : X) . thing(x) ⟶ ¬personal(x) ∧ ¬bearerOfRight(x)) ⟶ ∀(x : X) . personal(x) ∨ bearerOfRight(x) ⟶ ¬immediatelyExternal(x)
~~~

**范围**　第 41 节说与人格直接相异且可分离。第 42 节给物以无人身性、无权利的规定。第 43 节又论经由意志才获得外在性的情形。

## 知识和才能的表现何以可以让与

[§§40、43、67，初印本 46、48–49、69–70 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P43>)

> durch die Äußerung ein äußerliches Dasein geben

讲道、发明、艺术作品可以成为交易的对象。黑格尔追踪的是精神怎样把内在的东西表现出来，使它取得可以同自己分离的存在。第 67 节再把这层意思用于个别产品及限时的使用。

### 1186

推论　[`externalExpressionOfAnAbility`](../../PhilosophyLean/HegelSpiritRight.lean#L2253)

设有一项内在能力，已有可让与的表现。若这种表现给内在能力以外在定在，而获得外在定在又可让与者可按物来对待，则这项能力有一种表现，它既外在又可让与，因而可按物来对待。

~~~text
∀(C, X : 𝒰) (inner : C → Prop) (expression : C → X → Prop) (external, alienable, treatedAsThing : X → Prop) (c : C) . inner(c) ⟶ (∃(x : X) . expression(c,x) ∧ alienable(x)) ⟶ (∀(a : C) (x : X) . inner(a) ⟶ expression(a,x) ⟶ external(x)) ⟶ (∀(x : X) . external(x) ⟶ alienable(x) ⟶ treatedAsThing(x)) ⟶ (∃(x : X) . expression(c,x) ∧ external(x) ∧ alienable(x) ∧ treatedAsThing(x))
~~~

**范围**　第 43 节附释举出技艺、学问、讲道、发明。内在能力和它的表现分属两个变量，意在保留从内在者到可以订约的东西的中介。

### 1187

推论　[`particularProductOfSkill`](../../PhilosophyLean/HegelSpiritRight.lean#L2268)

若甲有一项劳动产物是依约应给乙的，应给的东西归乙请求、可由甲让出，而甲本人不可让与，则乙有权请求的一项劳动产物有别于甲本人。

~~~text
∀(A, X : 𝒰) (product, objectOfClaim : A → X → Prop) (alienable, personOf : X → A → Prop) (owes : A → A → X → Prop) (a, b : A) . (∃(x : X) . product(a,x) ∧ owes(a,b,x)) ⟶ (∀(i, j : A) (x : X) . owes(i,j,x) ⟶ objectOfClaim(j,x) ∧ alienable(x,i)) ⟶ (∀(x : X) (i : A) . alienable(x,i) ⟶ ¬personOf(x,i)) ⟶ (∃(x : X) . product(a,x) ∧ objectOfClaim(b,x) ∧ ¬personOf(x,a))
~~~

**范围**　第 43 节附释把向外在性的过渡留到让与一节说明。第 67 节说到个别产物，另用第 40 节附释末的契约权利所指，约定义务在此作为前提。

## 罗马法中父亲对子女的占有

[§§43 附释、175，初印本 49、179 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P43>)

> die Kinder Sachen für den Vater

黑格尔指出，父亲在法律上占有子女，伦理上又同子女处在爱的关系中。他认为这种占有本身不法，也必定削弱爱。第 175 节从子女自在地自由说起，另行规定他们在家庭中的地位。

### 1188

推论　[`childrenAndTheFathersPossession`](../../PhilosophyLean/HegelSpiritRight.lean#L2282)

设在黑格尔所述的制度中，子女被当作父亲的所有物。若子女自在地自由，因而父亲无权把子女当作自己的财产，那么这里被当作父亲所有物的子女自在地自由，父亲对他并无这种所有权。

~~~text
∀(A : 𝒰) (childOf, treatedAsOwned : A → A → Prop) (freeInItself : A → Prop) (mayBeOwned : A → A → Prop) (c, f : A) . childOf(c,f) ⟶ treatedAsOwned(c,f) ⟶ (∀(x, y : A) . childOf(x,y) ⟶ freeInItself(x)) ⟶ (∀(x, y : A) . childOf(x,y) ⟶ freeInItself(x) ⟶ ¬mayBeOwned(x,y)) ⟶ treatedAsOwned(c,f) ∧ freeInItself(c) ∧ ¬mayBeOwned(c,f)
~~~

**范围**　第 43 节附释的罗马法描述据黑格尔本人的叙述。对这种处置的评价见同段，第 175 节才给出这里所用的说明。

## 可分别占有的共有财产

[§46 及附释，初印本 51–52 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P46>)

> einer an sich auflösbaren Gemeinschaft

共有之物若依其性质可以由各人分别占有，黑格尔便把这种共有看作原则上可以解散的关系。是否把自己的份额留在其中，取决于个人的意愿。

### 1190

推论　[`dissolubleCommunityOfProperty`](../../PhilosophyLean/HegelSpiritRight.lean#L2305)

若共有物按本性可各自占有，这种共有关系原则上就可以解散。若在这种可解散的共有关系中，留下自己的份额可以由自己决定，则凡属上述情形的共有关系原则上可解散，每个有份者也都能决定是否把自己的份额留在里面。

~~~text
∀(A, X : 𝒰) (common, canBeHeldSeparately, dissoluble : X → Prop) (hasShare, freeToLeaveShareInCommon : A → X → Prop) . (∀(x : X) . common(x) ⟶ canBeHeldSeparately(x) ⟶ dissoluble(x)) ⟶ (∀(i : A) (x : X) . dissoluble(x) ⟶ hasShare(i,x) ⟶ freeToLeaveShareInCommon(i,x)) ⟶ ∀(x : X) . common(x) ⟶ canBeHeldSeparately(x) ⟶ dissoluble(x) ∧ (∀(i : A) . hasShare(i,x) ⟶ freeToLeaveShareInCommon(i,x))
~~~

**范围**　第 46 节正文的条件是按本性可各自占有。附释一开头便说，自然元素的使用按本性不能分为各自的私人占有。

## 身体是活着的我在他人面前的存在

[§§47–48，初印本 52–53 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P48>)

> dieser ist das Dasein der Freiheit

我能够在锁链中退回自身，身体仍是我在他人面前的直接存在。附释以在身体中感到的伤害说明，受暴力的正是活着的我。

### 1191

推论　[`violenceDoneToTheBody`](../../PhilosophyLean/HegelSpiritRight.lean#L2318)

我活在这个身体里，即使身陷锁链还能退回自己，旁人对这个身体施暴。若别人对我这个活的身体施暴就是对我施暴，那么我仍有这种退回自己的能力，他的暴力也已伤及我。

~~~text
∀(A, B : 𝒰) (embodiedIn : A → B → Prop) (canWithdrawInChains : A → Prop) (violenceToBody : A → B → Prop) (violenceToPerson : A → A → Prop) (a, b : A) (body : B) . embodiedIn(a,body) ⟶ canWithdrawInChains(a) ⟶ violenceToBody(b,body) ⟶ (∀(x, y : A) (z : B) . embodiedIn(x,z) ⟶ violenceToBody(y,z) ⟶ violenceToPerson(y,x)) ⟶ canWithdrawInChains(a) ∧ violenceToPerson(b,a)
~~~

**范围**　第 48 节附释说，退回自己是我的意志。对他人说来，我就在我的身体里。前一句保留可能的语气，后一句写已受到的暴力。

## 占有某种财物的具体条件

[§§45、49，初印本 50–51、54–55 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P49>)

> Was und wieviel Ich besitze

占有的动作还可以从需要和意愿来说明。作为所有权，意志在物中有了自己的定在。到第 49 节，才能、目的和外界情势仍在决定所占有的东西及其多寡。

### 1189

推论　[`whatAndHowMuchIsPossessed`](../../PhilosophyLean/HegelSpiritRight.lean#L2294)

设占有什么和多少所依赖的因素中，至少一项没有包含在抽象人格里。若抽象人格要独自定下这些占有，就须包含这些决定因素，便不能只由抽象人格定下我占有什么和多少。

~~~text
∀(D : 𝒰) (determinesHolding, includedInPersonality : D → Prop) (fixedByAbstractRight : Prop) . (∃(d : D) . determinesHolding(d) ∧ ¬includedInPersonality(d)) ⟶ (fixedByAbstractRight ⟶ ∀(d : D) . determinesHolding(d) ⟶ includedInPersonality(d)) ⟶ ¬fixedByAbstractRight
~~~

**范围**　第 49 节列出目的、需要、任意、才能、外在环境，称具体占有为法权上的偶然。第二个前提说明本项怎样理解「单凭抽象人格就能确定」。所论限于抽象人格这一阶段。

## 先占何以无须另立时间优先的规定

[§§50–51，初印本 55 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P50>)

> was bereits Eigentum eines anderen ist

第 50 节说先来者在时间上碰巧在先，又说另行规定时间优先是多余的。第 51 节把根据写出，能以这种方式取得的物须尚且无主。已有所有人，后来所做的就缺少这一条件。

### 1229

推论　[`priorOwnershipExcludesATaking`](../../PhilosophyLean/HegelSpiritRight.lean#L819)

若可初占的物须无主，无主意味着无人有其所有权，那么只要已有物主，初占这件物的条件就不再具备。

~~~text
∀(A, X : 𝒰) (owner, openToFirstTaking : A → X → Prop) (ownerless : X → Prop) . (∀(i : A) (x : X) . openToFirstTaking(i,x) ⟶ ownerless(x)) ⟶ (∀(x : X) . ownerless(x) ⟶ ¬(∃(j : A) . owner(j,x))) ⟶ ∀(x : X) . (∃(a : A) . owner(a,x)) ⟶ ¬(∃(b : A) . openToFirstTaking(b,x))
~~~

**范围**　第 50 节说，既已成为他人的所有物，第二人就不能再行取占。第 51 节随即把无主称为取占的消极条件。这里只排除初占这一种取得方式。

## 取得占有的外在表示

[§§50–51，初印本 55 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P51>)

> die Erkennbarkeit für andere

第 50 节讲先占，下一节再说明无主这一消极条件。意志还得通过实际取得占有，获得一种别人也能辨认的存在。

### 1192

推论　[`outwardActOfTakingPossession`](../../PhilosophyLean/HegelSpiritRight.lean#L2330)

原始取得须有取得占有的行动。若这样的取占须有可辨认的意志表现，物又须无主，那么这次取得使他人可以辨认取占者的意志，先前也没有谁已是这件物的所有人。

~~~text
∀(A, X : 𝒰) (takes, acquires, recognizable, alreadyOwnedBy : A → X → Prop) . (∀(a : A) (x : X) . acquires(a,x) ⟶ takes(a,x)) ⟶ (∀(a : A) (x : X) . takes(a,x) ⟶ recognizable(a,x) ∧ ¬(∃(b : A) . alreadyOwnedBy(b,x))) ⟶ ∀(a : A) (x : X) . acquires(a,x) ⟶ recognizable(a,x) ∧ (∀(b : A) . ¬alreadyOwnedBy(b,x))
~~~

**范围**　第 50 节以已经属于另一人便不能再这样取得说明何以先占者得之。第 51 节又说仅在心里想要它还不够。takes 限于这里说的取占。

## 加工怎样留下占有的表示

[§§54–56，初印本 57–59 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P56>)

> eine für sich bestehende Äußerlichkeit

直接用身体拿住一件东西，受力量和在场的限制。加工把形式赋予物本身，我已离开那个地点，物上仍留着它是我的这一规定。

### 1193

例证　[`givingFormToAnObject`](../../PhilosophyLean/HegelSpiritRight.lean#L2342)

设一物经我加工，且凡这样加工的物，都有我不在场而「这是我的」这一规定仍持续的情形。那么就这件物而言，这一规定持续的时刻不限于我在场的时候。

~~~text
∀(X, T : 𝒰) (formed : X → Prop) (persists, present : X → T → Prop) (x : X) . formed(x) ⟶ (∀(y : X) . formed(y) ⟶ (∃(t : T) . persists(y,t) ∧ ¬present(y,t))) ⟶ ¬(∀(t : T) . persists(x,t) ⟶ present(x,t))
~~~

**范围**　第 56 节说这种规定已有独立的外在性。这里取一处实际不在场的情形把时间关系写出。具体的加工包括耕作、培植和驯养。

## 人取得对自身的占有

[§§48、57，初印本 53、59–60 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P57>)

> die Ausbildung seines eigenen Körpers und Geistes

第 48 节说到意志逐渐支配身体。第 57 节从身体和精神的养成讲到自我意识把自己理解为自由的。这一取得对自身的占有的过程也使人在概念上所是的取得现实。

### 1194

推论　[`takingPossessionOfOneself`](../../PhilosophyLean/HegelSpiritRight.lean#L2353)

设身体与精神已经养成，且自知为自由。若由此取得对自己的占有，而这种占有又使原来作为潜能的规定得到实现，那么本人已取得对自己的占有，也能指出一项原来作为潜能、如今已实现的规定。

~~~text
∀(A, C : 𝒰) (cultivated, knowsAsFree, selfPossession : A → Prop) (potential, actualized : A → C → Prop) (a : A) . cultivated(a) ⟶ knowsAsFree(a) ⟶ (∀(i : A) . cultivated(i) ⟶ knowsAsFree(i) ⟶ selfPossession(i)) ⟶ (∀(i : A) . selfPossession(i) ⟶ (∃(c : C) . potential(i,c) ∧ actualized(i,c))) ⟶ selfPossession(a) ∧ (∃(c : C) . potential(a,c) ∧ actualized(a,c))
~~~

**范围**　第 48 节说使身体成为听命于自己的器官须取得对它的占有，明引第 57 节。这里把第 57 节「反过来」说的内容写在第二个条件里。

## 奴隶制的辩护所取的人的规定

[§57 附释，初印本 60–61 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P57>)

> Die behauptete Berechtigung der Sklaverei

战俘、保全生命、养育乃至当事人同意都列在附释开头。黑格尔逐项归到把人当作自然存在的立场。主张奴役绝对不法的一方把握到了自由的概念，黑格尔还要求说明这种自由怎样取得与之相称的现实。附释后段明引《精神现象学》和《百科全书》。

### 1195

推论　[`theStandpointOfClaimsForSlavery`](../../PhilosophyLean/HegelSpiritRight.lean#L2366)

黑格尔把本人同意也列入这里所说的为奴隶制申辩的理由。若这些理由都只按人的自然实存看人，而这一立足点给不出法的根据，那么本人同意给不出这个根据，所举的这一类申辩中也没有一项能给出它。

~~~text
∀(R : 𝒰) (plea, treatsAsNaturalOnly, givesGroundInRight : R → Prop) (consent : R) . plea(consent) ⟶ (∀(r : R) . plea(r) ⟶ treatsAsNaturalOnly(r)) ⟶ (∀(r : R) . treatsAsNaturalOnly(r) ⟶ ¬givesGroundInRight(r)) ⟶ ¬givesGroundInRight(consent) ∧ ¬(∃(r : R) . plea(r) ∧ givesGroundInRight(r))
~~~

**范围**　第 57 节附释把任意也列在这种实存以内。此处的范围是黑格尔所述这一类申辩。他回指《精神现象学》和《哲学全书》来说明在何种立足点上出现了承认的斗争与主奴关系。

## 取用再生产物怎样表示占有其基础

[§§58–60，初印本 61–63 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P60>)

> wiederholte Benutzung eines sich erneuernden Erzeugnisses

第 58 节说标记，第 60 节又说取用本身可以起标记的作用。需要持续存在，取用反复发生，连同其他情形，个别取用就可表示更一般的占有。

### 1196

推论　[`aSignOfTakingTheUnderlyingSource`](../../PhilosophyLean/HegelSpiritRight.lean#L2378)

为持续的需要反复取用能再生的产物。若连同其他有关情形，个别取用由此成了一般取占的标志，且这种表示及于产物的基础，那么在确有这项基础时，这次取用表示一般的取占，也表示占有它的基础。

~~~text
∀(U, X : 𝒰) (continuingNeed, repeatedUse, circumstances, signOfGeneralTaking : U → Prop) (source, signifiesTaking : U → X → Prop) (u : U) . continuingNeed(u) ⟶ repeatedUse(u) ⟶ circumstances(u) ⟶ (∀(v : U) . continuingNeed(v) ⟶ repeatedUse(v) ⟶ circumstances(v) ⟶ signOfGeneralTaking(v)) ⟶ (∀(v : U) (x : X) . signOfGeneralTaking(v) ⟶ source(v,x) ⟶ signifiesTaking(v,x)) ⟶ (∃(x : X) . source(u,x)) ⟶ signOfGeneralTaking(u) ∧ (∃(x : X) . source(u,x) ∧ signifiesTaking(u,x))
~~~

**范围**　第 60 节只说也许还会为保持再生有所节制。circumstances 留下原段所说的其他情形，未把节制列成必备条件。结论取这个举动所表示的意思。

## 全部使用包含的每一项使用

[§§59–62，初印本 62–65 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P61>)

> die Sache in ihrem ganzen Umfange

第 61 节从物在使用中的现实说到全部使用。这里单取包括范围来读，使用是否排他和由此能否认定所有权须分别列出条件。

### 1230

推论　[`all_use`](../../PhilosophyLean/HegelSpiritRight.lean#L829)

若使用逐项排他，一人拥有全部使用而另一被指称者至少有一项使用，则两称呼必指同一人。

~~~text
∀(A, X : 𝒰) (entitled : A → X → Prop) (a, b : A) . (∀(i, j : A) (x : X) . entitled(i, x) ⟶ entitled(j, x) ⟶ i = j) ⟶ (∀(x : X) . entitled(a, x)) ⟶ (∃(x : X) . entitled(b, x)) ⟶ a = b
~~~

**范围**　比上一条全用与权属的推断所用条件少。这里没有权属谓词，结论只辨认使用者。

## 物的全部用途与抽象所有权

[§§61–62，初印本 63–65 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P62>)

> der ganze Umfang des Gebrauches

第 61 节说，物在全部使用中展现它的整个范围。下一节据此讨论把所有权同全部使用分归不同的人所生的矛盾。部分使用和限时使用仍可同所有权区分。

### 1197

推论　[`entire_use`](../../PhilosophyLean/HegelSpiritRight.lean#L2393)

若使用逐项排他且全归甲，所有人必有至少一项使用，且确有所有人，那么恰好甲是所有人。

~~~text
∀(A, X : 𝒰) (right : A → X → Prop) (title : A → Prop) (a : A) . (∀(i, j : A) (x : X) . right(i, x) ⟶ right(j, x) ⟶ i = j) ⟶ (∀(x : X) . right(a, x)) ⟶ (∀(i : A) . title(i) ⟶ (∃(x : X) . right(i, x))) ⟶ (∃(i : A) . title(i)) ⟶ (∀(b : A) . title(b) ↔ b = a)
~~~

**范围**　最后两条堵住空名和根本没有权属的情形。单说全用没有这些保证。

### 1198

推论　[`theEmptyWillOfAnother`](../../PhilosophyLean/HegelSpiritRight.lean#L2406)

设这件物的全部用途归甲，甲乙有别。若全部用途使甲的意志在物中得到客观存在，而此时还给乙保留一项空名所有权便要否定甲的意志在物中的客观存在，那么甲的意志在物中得到客观存在，乙不能保有这项空名权属。

~~~text
∀(A, X : 𝒰) (allUse, abstractTitle, objectivelyPresent : A → X → Prop) (a, b : A) (x : X) . a ≠ b ⟶ allUse(a,x) ⟶ (∀(i : A) (y : X) . allUse(i,y) ⟶ objectivelyPresent(i,y)) ⟶ (∀(i, j : A) (y : X) . i ≠ j ⟶ allUse(i,y) ⟶ abstractTitle(j,y) ⟶ ¬objectivelyPresent(i,y)) ⟶ objectivelyPresent(a,x) ∧ ¬abstractTitle(b,x)
~~~

**范围**　第 62 节说另一个人的空意志在物中还留下我的意志无法贯通的东西。否定这项客观存在的推论写作前提。前半节允许部分或有期的使用同所有权有别。

## 物的用处与价值

[§63，初印本 66 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P63>)

> ein spezifisches Bedürfnis

物有质和量的规定，用来满足一种特定的需要。就同类用处可以计量这一点，物可彼此比较。各种需要又都是需要，比较因而能及于用处不同的物。

### 1199

推论　[`comparingThingsThroughNeeds`](../../PhilosophyLean/HegelSpiritRight.lean#L2418)

甲乙两物各有所用，所服务的需要不同，而这两种需要可以比较。若从需要可比能推到供这些需要的物也可比，那么这两种不同而可比的需要就能说明这两物为什么也可以比较。

~~~text
∀(X, N : 𝒰) (useful : X → N → Prop) (needsComparable : N → N → Prop) (thingsComparable : X → X → Prop) (x, y : X) (m, n : N) . useful(x,m) ⟶ useful(y,n) ⟶ m ≠ n ⟶ needsComparable(m,n) ⟶ (∀(a, b : X) (i, j : N) . useful(a,i) ⟶ useful(b,j) ⟶ needsComparable(i,j) ⟶ thingsComparable(a,b)) ⟶ (∃(i, j : N) . i ≠ j ∧ useful(x,i) ∧ useful(y,j) ∧ needsComparable(i,j)) ∧ thingsComparable(x,y)
~~~

**范围**　第 63 节先说同一用途下的数量比较，继而说特殊需要也是一般的需要，遂能移至供不同需要的物。黑格尔把抽去特定性质的这种普遍性称作物的价值。

## 意志继续表现与时效

[§64 及附释，初印本 66–67 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P64>)

> die Fortdauer dieses Äußerns

留在物上的形式和标记本身也是外在的东西。标记继续表示占有，有赖于意志在时间中继续以使用或别的方式表现出来。第 66 节另说构成人格的规定不受时效限制。

### 1200

推论　[`continuedExpressionOfTheWill`](../../PhilosophyLean/HegelSpiritRight.lean#L2431)

标记还在，意志在所论期间却已全无表现。若这表示意志和占有实际上已离开了物，而这样被遗弃的东西成为无主物，那么这件物还留有标记，却已无主。

~~~text
∀(X, T : 𝒰) (marked, abandoned, ownerless : X → Prop) (expression : X → T → Prop) . (∀(x : X) . ¬(∃(t : T) . expression(x,t)) ⟶ abandoned(x)) ⟶ (∀(x : X) . abandoned(x) ⟶ ownerless(x)) ⟶ ∀(x : X) . marked(x) ⟶ ¬(∃(t : T) . expression(x,t)) ⟶ marked(x) ∧ ownerless(x)
~~~

**范围**　第 64 节把使用以及意志的其他表现都算进来。这里考察表现停止而旧标记留下的情形。时间域限于所论期间，期限有多长未在这条里给定。

## 可以让与的物与构成我的人格的规定

[§§65–66，初印本 67–69 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P66>)

> meine allgemeine Willensfreiheit

对所有物，我能撤回意志，让别人占有。第 65 节把让与限于本性上能外在于我的东西。第 66 节随即列出人格、意志的一般自由、伦理和宗教，并说对它们的权利也不会因时效而消灭。

### 1201

推论　[`whatCanBeAlienated`](../../PhilosophyLean/HegelSpiritRight.lean#L2441)

凡能让出的东西，依本性必须是外在的。若构成我本人之为本人的各项规定都不具有这种外在性，这些规定就都不能让出。

~~~text
∀(X : 𝒰) (alienable, externalByNature, constitutesPerson : X → Prop) . (∀(x : X) . alienable(x) ⟶ externalByNature(x)) ⟶ (∀(x : X) . constitutesPerson(x) ⟶ ¬externalByNature(x)) ⟶ ∀(x : X) . constitutesPerson(x) ⟶ ¬alienable(x)
~~~

**范围**　第 65 节的让出包括弃置和交给他人。第 66 节举人格、意志的普遍自由、伦理和宗教。第二个条件把这两节之间的推论根据写了出来。

## 对自己能力的个别使用和全部表现

[§§66–67，初印本 68–70 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P67>)

> einen in der Zeit beschränkten Gebrauch

第 67 节把个别产品和一段时间的使用列入可让与的范围。把整个具体的劳动时间和全部生产都让出，我的活动本身也就属于他人。附释回到第 61 节，说明能力的全部表现同能力本身的关系。

### 1202

推论　[`allOfOnesWorkingTime`](../../PhilosophyLean/HegelSpiritRight.lean#L2451)

若交出全部由劳动具体化的时间和全部生产就会把人格本身也交给他人，而合乎法的让与不能把人格交给他人，那么一项交出这两者的安排会让出人格，也就不能是合乎法的让与。

~~~text
∀(G : 𝒰) (allWorkingTime, allProducts, conveysPersonality, rightfulGrant : G → Prop) . (∀(g : G) . allWorkingTime(g) ⟶ allProducts(g) ⟶ conveysPersonality(g)) ⟶ (∀(g : G) . rightfulGrant(g) ⟶ ¬conveysPersonality(g)) ⟶ ∀(g : G) . allWorkingTime(g) ⟶ allProducts(g) ⟶ conveysPersonality(g) ∧ ¬rightfulGrant(g)
~~~

**范围**　第 67 节把一般活动和现实性说成这些表现的实体。时间和生产两项都依原句保留，人格不可让与依第 66 节。

**相关校读证明**　[GPR.thePartyToTheContract](../companion/GPR.md#s2)

### 1203

推论　[`aLimitedUseOfMyPowers`](../../PhilosophyLean/HegelSpiritRight.lean#L2463)

若能让出的使用须有别于能力本身，而只有量上受限的使用才与能力本身有别，那么量上全无限制的使用便不能让出。

~~~text
∀(U : 𝒰) (alienableUse, distinctFromPower, quantitativelyLimited : U → Prop) . (∀(x : U) . alienableUse(x) ⟶ distinctFromPower(x)) ⟶ (∀(x : U) . distinctFromPower(x) ⟶ quantitativelyLimited(x)) ⟶ ∀(x : U) . ¬quantitativelyLimited(x) ⟶ ¬alienableUse(x)
~~~

**范围**　第 67 节附释明引第 61 节关于物和全部使用的论述。这里说的是人的能力，黑格尔的理由是，一项力量的表现的全体就是这项力量本身。

## 保留下来的活动与让与范围

[§§65–67，初印本 67–70 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P67>)

> einzelne Produktionen

第 67 节从个别产品和限时使用说到全部劳动时间及生产。下面只取「全部」一词的范围，指出要排除全部让与，可以具体指出仍保有的活动。

### 1231

推论　[`limited_service`](../../PhilosophyLean/HegelSpiritRight.lean#L837)

若有一项属人的活动而没有让出，就不能说该范围的一切都已让出。

~~~text
∀(X : 𝒰) (sold, person : X → Prop) . (∃(x : X) . person(x) ∧ ¬sold(x)) ⟶ ¬(∀(x : X) . person(x) ⟶ sold(x))
~~~

**范围**　先得给出留存的活动。没有从约定写着某个期限便断定这点。

## 购得的单册与作者保留的复制方式

[§§68–69，初印本 70–72 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P69>)

> an dem Exemplar als einzelnem

文字和技术装置使思想或发明取得别人也能再生产的形态。取得一册书的人可以享有这册书全部的使用和价值。作者在交出这一本时，还可以保留复制这类产品的一般方式。

### 1204

推论　[`copyAndModeOfReproduction`](../../PhilosophyLean/HegelSpiritRight.lean#L2474)

就获得这种产品的情形，设读者有了这册书的完整使用和价值，作者保留了复制方式。若前者使读者拥有这册书，并随之掌握它的复制方式，而保留复制方式使作者仍是该方式的所有人，那么这册书归读者所有，读者所掌握的复制方式仍归作者所有。

~~~text
∀(A, X, M : 𝒰) (fullUseAndValue, ownsCopy : A → X → Prop) (modeOf : M → X → Prop) (possessesMode, reserves, ownsMode : A → M → Prop) (reader, author : A) (copy : X) (mode : M) . modeOf(mode,copy) ⟶ fullUseAndValue(reader,copy) ⟶ reserves(author,mode) ⟶ (∀(i : A) (x : X) . fullUseAndValue(i,x) ⟶ ownsCopy(i,x)) ⟶ (∀(i : A) (x : X) (m : M) . fullUseAndValue(i,x) ⟶ modeOf(m,x) ⟶ possessesMode(i,m)) ⟶ (∀(i : A) (m : M) . reserves(i,m) ⟶ ownsMode(i,m)) ⟶ ownsCopy(reader,copy) ∧ possessesMode(reader,mode) ∧ ownsMode(author,mode)
~~~

**范围**　第 68 节用 Besitz 说购得者也掌握了再生产这种东西的方式。第 69 节用 Eigentümer 说作者仍可保有它。作者保留这一项在这里是一项条件。

## 学习中对所读思想的再思

[§69 附释，初印本 72–74 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P69>)

> dies Nachdenken ist auch Lernen

黑格尔说到，领会书中的思想还须自己去想。学到的东西再由学习者说出来，就很容易带上个人的形式。附释下文据此讲精神产品再传时判定剽窃的困难。

### 1205

推论　[`thinkingThroughWhatOneLearns`](../../PhilosophyLean/HegelSpiritRight.lean#L2487)

领会别人的思想须自己思考，而这样的再思也属于学习。于是凡领会了别人思想的，都自己思考了这项思想，也学习了它。

~~~text
∀(A, T : 𝒰) (graspsAnothersThought, thinksItThrough, learns : A → T → Prop) . (∀(a : A) (t : T) . graspsAnothersThought(a,t) ⟶ thinksItThrough(a,t)) ⟶ (∀(a : A) (t : T) . thinksItThrough(a,t) ⟶ learns(a,t)) ⟶ ∀(a : A) (t : T) . graspsAnothersThought(a,t) ⟶ thinksItThrough(a,t) ∧ learns(a,t)
~~~

**范围**　第 69 节附释在说精神产品要为别人所领会时插入这层说明。下文才谈人们把所得再说出来时很容易带上自己的形式。

## 彼此承认为人格和所有人

[§§71 及附释、72，初印本 75–77 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P71>)

> als Personen und Eigentümer anerkennen

我对物的所有权通过别人的意志得到中介，契约由此成为自由在他人意志中的存在。第 71 节附释把相互承认写成订约的前提，明引第 35 节和第 57 节附释。

### 1206

概念与条件　[`recognitionPriorToTheContract`](../../PhilosophyLean/HegelSpiritRight.lean#L2499)

若契约以双方彼此承认为人格、又彼此承认为所有人为前提，那么对每份契约，任何一方都已把对方既看作人格又看作所有人。

~~~text
∀(P : 𝒰) (contract, asPerson, asOwner : P → P → Prop) . (∀(a, b : P) . contract(a,b) ⟶ asPerson(a,b) ∧ asPerson(b,a)) ⟶ (∀(a, b : P) . contract(a,b) ⟶ asOwner(a,b) ∧ asOwner(b,a)) ⟶ ∀(a, b : P) . contract(a,b) ⟶ (asPerson(a,b) ∧ asOwner(a,b)) ∧ (asPerson(b,a) ∧ asOwner(b,a))
~~~

**范围**　第 71 节附释末说承认在契约里已经预设，明引第 35 节和第 57 节附释。这里把两项相互的关系按当事人重排。

### 1207

推论　[`mediationThroughTheWillOfAnother`](../../PhilosophyLean/HegelSpiritRight.lean#L2637)

若经由契约取得的所有权以另一人的意志为中介，借这种中介而在共同意志中取得，那么就有另一人，他的意志既是这次取得的中介，又参与关于这件物的共同意志。

~~~text
∀(A, X : 𝒰) (propertyByContract : A → X → Prop) (mediatedBy, willInCommon : A → X → A → Prop) . (∀(a : A) (x : X) . propertyByContract(a,x) ⟶ (∃(b : A) . b ≠ a ∧ mediatedBy(a,x,b))) ⟶ (∀(a, b : A) (x : X) . propertyByContract(a,x) ⟶ mediatedBy(a,x,b) ⟶ willInCommon(a,x,b)) ⟶ ∀(a : A) (x : X) . propertyByContract(a,x) ⟶ (∃(b : A) . b ≠ a ∧ mediatedBy(a,x,b) ∧ willInCommon(a,x,b))
~~~

**范围**　第 71 节从所有权作为意志的定在又是为另一意志而有说起。式中在共同意志里仍保留充当中介的那个人。

## 共同意志的成立与契约的对象

[§§65–67、72–75，初印本 67–70、77–78 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P75>)

> nur ein durch sie gesetzter

订约的双方作为各自独立的人格相对。第 75 节依次写契约出于各自的任意，共同意志是他们所设立的，对象限于可以让与的个别外物。附释据此批评用契约规定婚姻和国家。

### 1208

概念与条件　[`theTwoWillsInTheAgreement`](../../PhilosophyLean/HegelSpiritRight.lean#L2650)

双方就这次转让订约。若订约双方共同意愿这一转让，又各自仍是有别的意志，就能指出双方所共同意愿的内容，同时两意志有别。

~~~text
∀(W, X : 𝒰) (relates : W → W → X → Prop) (intends : W → X → Prop) (a, b : W) (x : X) . relates(a,b,x) ⟶ (∀(i, j : W) (e : X) . relates(i,j,e) ⟶ intends(i,e) ∧ intends(j,e)) ⟶ (∀(i, j : W) (e : X) . relates(i,j,e) ⟶ i ≠ j) ⟶ (∃(e : X) . intends(a,e) ∧ intends(b,e)) ∧ a ≠ b
~~~

**范围**　第 73 节说在这种同一中各自仍有自己的意志。共同项 e 是这一次转让。第 74 节把让出和接受写成这次转让里相互关联的活动。

### 1209

推论　[`alienabilityOfTheContractualObject`](../../PhilosophyLean/HegelSpiritRight.lean#L2661)

契约的对象须是当事人可以让出的东西。若能让出的限于依本性外在的东西，而构成人格的规定不属于这样的外在者，那么构成人格的规定不能是契约的对象。

~~~text
∀(X : 𝒰) (mayBeContracted, alienable, externalByNature, constitutesPerson : X → Prop) . (∀(x : X) . mayBeContracted(x) ⟶ alienable(x)) ⟶ (∀(x : X) . alienable(x) ⟶ externalByNature(x)) ⟶ (∀(x : X) . constitutesPerson(x) ⟶ ¬externalByNature(x)) ⟶ ∀(x : X) . constitutesPerson(x) ⟶ ¬mayBeContracted(x)
~~~

**范围**　第 75 节在规定契约对象时明引第 65 节以下，故在这里调用第 1201 项。

## 交换中的每一方也都在让与

[§§75–76，初印本 78–79 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P76>)

> jeder der beiden kontrahierenden Willen

赠与中，让与和接受分在两方。第 76 节所说的实在契约中，每一方的意志都经历让出与接受。第 77 节据此再谈物虽改变仍能保有的价值。

### 1232

概念与条件　[`alienatingAndReceivingInExchange`](../../PhilosophyLean/HegelSpiritRight.lean#L846)

若一项转让含有一方的让与和另一方的接受，而且双方各有一物转让给对方，则可指明这两件物，使每方都让出其中一件、接受对方让出的那件。

~~~text
∀(A, X : 𝒰) (cedes, receives : A → X → Prop) (passesTo : A → A → X → Prop) (a, b : A) . (∀(i, j : A) (x : X) . passesTo(i,j,x) ⟶ cedes(i,x) ∧ receives(j,x)) ⟶ (∃(x : X) . passesTo(a,b,x)) ⟶ (∃(y : X) . passesTo(b,a,y)) ⟶ ∃(x, y : X) . (cedes(a,x) ∧ receives(a,y)) ∧ (cedes(b,y) ∧ receives(b,x))
~~~

**范围**　第 76 节先就赠与把组成共同意志的两项同意分列于双方，再就交换说每方都包括这两个环节。公式按物把让与和接受接起来。第 77 节再从价值说各人在交换中保有的东西。

## 交换中保留的价值和损失超过一半的情形

[§§76–77，初印本 79–81 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P77>)

> die Hälfte des Werts übersteigt

交换时双方都让出特定物，同时保持自己是所有人。第 77 节把得以保持同一的东西说成价值。附释再说到损失超过一半的规定，说明仅有价值差别和损失达到这一步的法律后果。

### 1210

概念与条件　[`theValueRetainedInExchange`](../../PhilosophyLean/HegelSpiritRight.lean#L2673)

若以整单位计值并相加，双方其余财产的价值各自不变，那么交换两物后双方财产总值都保持不变，恰好当这两物等值。

~~~text
∀(v, w, a, b : ℕ) . (a + v = a + w ∧ b + w = b + v) ↔ v = w
~~~

**范围**　第 77 节把交换中保持同一的东西称作价值。v、w 是所换两物的价值，a、b 是各方其余财产的价值。计量与相加是这里检验「保持」所取的办法。

### 1211

概念与条件　[`loss_boundary`](../../PhilosophyLean/HegelSpiritRight.lean#L2686)

让出和所得都以自然数计，损失超过让出价值一半，恰好当所得的两倍还小于让出值。若所得为正，恰好让出所得的两倍时双方已不等值，损失却未越界。这时再多让出一单位就越界。

~~~text
∀(v, w, n : ℕ) . (BeyondHalf(v, w) ↔ w + w < v) ∧ (¬BeyondHalf(2 · (n + 1), n + 1) ∧ 2 · (n + 1) ≠ n + 1) ∧ BeyondHalf(2 · (n + 1) + 1, n + 1)
~~~

**范围**　用严格不等式，恰好一半不计入。§77 另论不可让与之物，不能归入这个数值门槛。

## 订约的表示何时已有约束力

[§§78–79，初印本 81–83 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P79>)

> unmittelbar zur Leistung rechtlich verbunden

约定与给付可以相隔一段时间。约定已经让意志的决断取得外在存在。在给付完成以前，原主仍然占有物，却已经负有给付的义务。附释正是在这里检讨费希特关于履约开端的说法。

### 1212

推论　[`obligationUponStipulation`](../../PhilosophyLean/HegelSpiritRight.lean#L2696)

设这份契约已作出约定，给付尚未履行完毕。若约定当即使让与者负有给付义务，且他已放弃对这件物的任意处分，就有在此时已受约束且不能任意处分的情形，负有给付义务也就不以完成给付为必要条件。

~~~text
∀(C, T : 𝒰) (stipulated, completed, bound, noDiscretion : C → T → Prop) (c : C) (t : T) . stipulated(c,t) ⟶ ¬completed(c,t) ⟶ (∀(k : C) (s : T) . stipulated(k,s) ⟶ bound(k,s) ∧ noDiscretion(k,s)) ⟶ bound(c,t) ∧ noDiscretion(c,t) ∧ ¬(∀(s : T) . bound(c,s) ⟶ completed(c,s))
~~~

**范围**　第 79 节附释先区别仍可改意的允诺和已经表达共同意志的约定。这里取正文通常情形，附释末另说可以约定给付的次序和条件。

### 1213

推论　[`theBeginningOfPerformance`](../../PhilosophyLean/HegelSpiritRight.lean#L2709)

若说定即有法律上的约束，且有一份已经说定而对方还没有开始给付的契约，那么对方已经开始给付就不是这里一切法律约束的必要条件。

~~~text
∀(C : 𝒰) (stipulated, otherHasBegun, legallyBound : C → Prop) . (∀(c : C) . stipulated(c) ⟶ legallyBound(c)) ⟶ (∃(c : C) . stipulated(c) ∧ ¬otherHasBegun(c)) ⟶ ¬(∀(c : C) . legallyBound(c) ⟶ otherHasBegun(c))
~~~

**范围**　第 79 节附释将后一项必要条件归于费希特。黑格尔的理由是共同意志在订约的表示中已有定在。这里取说定后尚未给付的情形，限于黑格尔在这里考察的约束。

## 给付前仍保有的占有

[§§78–79，初印本 81–83 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P79>)

> noch bestehende Besitz

订约双方的意志有了表示以后，原有的占有还可继续一段时间。第 79 节把这段期间的占有放在已成立的约定之下来理解，所有权已有了新的归属。

### 1233

推论　[`ownershipWhilePossessionRemainsWithTheOther`](../../PhilosophyLean/HegelSpiritRight.lean#L861)

若一项让与的约定使这件物不再属于让与人而已经属于受让人，那么物还在让与人手中时，受让人已有所有权，两人有别，且有占有此物而无其所有权的人。

~~~text
∀(A, X : 𝒰) (stipulated : A → A → X → Prop) (holds, owns : A → X → Prop) . (∀(a, b : A) (x : X) . stipulated(a,b,x) ⟶ ¬owns(a,x) ∧ owns(b,x)) ⟶ ∀(a, b : A) (x : X) . stipulated(a,b,x) ⟶ holds(a,x) ⟶ owns(b,x) ∧ a ≠ b ∧ (∃(i : A) . holds(i,x) ∧ ¬owns(i,x))
~~~

**范围**　第 79 节把给付前还在的占有同已经说定的共同意志联系起来。这里的 stipulation 限于已藉此让与这件物的约定。

## 质物的特性、担保的价值与超出部分

[§80 C，初印本 86 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P80>)

> nach ihrer spezifischen Beschaffenheit und Mehrwerte

若交付并不同时发生，所有权和占有可能分离。质物使有权者能够实际握有相应价值。黑格尔把出质写在契约的补足部分，质物自身的特殊性质和超出应给付的价值仍归出质者。

### 1214

推论　[`valueSecuredByAPledge`](../../PhilosophyLean/HegelSpiritRight.lean#L2720)

就质物的价值逐份说。若质权人所及恰限于应给的价值，超过的部分由出质人保有，且确有超过之处，那么质物中有一份价值归出质人保有，不在这项担保给质权人的权利范围内。

~~~text
∀(V : 𝒰) (partOfPledge, withinDebt, secured, retained : V → Prop) . (∀(v : V) . partOfPledge(v) ⟶ (secured(v) ↔ withinDebt(v))) ⟶ (∀(v : V) . partOfPledge(v) ⟶ ¬withinDebt(v) ⟶ retained(v)) ⟶ (∃(v : V) . partOfPledge(v) ∧ ¬withinDebt(v)) ⟶ (∃(v : V) . partOfPledge(v) ∧ retained(v) ∧ ¬secured(v))
~~~

**范围**　第 80 节 C 说出质人还保有质物的特定性质和超出的价值。这里取超过的那部分。secured 只记担保所及。

## 从契约到不法

[§§81–82，初印本 86–88 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P81>)

> ob ihr besonderer Wille

共同意志已有当事人共同设立的存在。它又只能在各人的特殊意志中实现。这一特殊意志可以同法本身相背，第 82 节由此说到法的显现怎样成了假象。

### 1215

推论　[`aParticularWillInConflictWithRight`](../../PhilosophyLean/HegelSpiritRight.lean#L2736)

给定进入契约关系的意志。若它作为特殊意志仍可能同法相抵触，而这种抵触就是不法，那么对这个意志来说不法仍有可能，并没有在一切可能情形下排除抵触。

~~~text
∀(W, S : 𝒰) (positedInContract : W → Prop) (possible : W → S → Prop) (opposesRight, wrong : W → S → Prop) (w : W) . positedInContract(w) ⟶ (∀(v : W) . positedInContract(v) ⟶ (∃(s : S) . possible(v,s) ∧ opposesRight(v,s))) ⟶ (∀(v : W) (s : S) . opposesRight(v,s) ⟶ wrong(v,s)) ⟶ (∃(s : S) . possible(w,s) ∧ wrong(w,s)) ∧ ¬(∀(s : S) . possible(w,s) ⟶ ¬opposesRight(w,s))
~~~

**范围**　第 81 节说特殊意志与自在的意志是否相合还是偶然的，这里取相抵触仍有可能这一面。第 82 节写到不法。公式只推出可能。

## 民事争执中各自的法权根据

[§§84–86，初印本 89–90 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P84>)

> Rechtsgründe

取得占有和订立契约都可以是法权根据。第 84 节说，同一件东西可以有分属不同当事人的多项根据。争执时双方都在援引法，他们争的是把这件东西归到哪一方意志之下。

### 1216

推论　[`differentGroundsForOneThing`](../../PhilosophyLean/HegelSpiritRight.lean#L2749)

不同的人对同一件物各有不同的法权根据，若他们各依自己的根据主张物为己有，就有两位相异的当事人依不同的根据主张这同一件物。

~~~text
∀(A, X, G : 𝒰) (ground, claimsOn : A → X → G → Prop) (a, b : A) (x : X) . a ≠ b ⟶ (∃(g, h : G) . g ≠ h ∧ ground(a,x,g) ∧ ground(b,x,h)) ⟶ (∀(i : A) (y : X) (g : G) . ground(i,y,g) ⟶ claimsOn(i,y,g)) ⟶ ∃(i, j : A) (g, h : G) . i ≠ j ∧ g ≠ h ∧ claimsOn(i,x,g) ∧ claimsOn(j,x,h)
~~~

**范围**　第 84 节说取占与契约都可成为法权根据，这些根据可能分属不同的人。第 85 节的争执涉及物的归属。这里随每一主张记下它的根据，归属尚待判明。

### 1217

推论　[`whatIsContestedInACivilDispute`](../../PhilosophyLean/HegelSpiritRight.lean#L2761)

甲乙是两位不同的主张人，都说这一物归自己，又都承认应归有权者。若这里所争的是只能归一人的所有权，则双方仍承认这个准则，却不能凡有主张者就都有该权利。

~~~text
∀(A, X : 𝒰) (claims, entitled : A → X → Prop) (acceptsCriterion : A → Prop) (a, b : A) (x : X) . a ≠ b ⟶ claims(a,x) ⟶ claims(b,x) ⟶ acceptsCriterion(a) ⟶ acceptsCriterion(b) ⟶ (∀(i, j : A) . entitled(i,x) ⟶ entitled(j,x) ⟶ i = j) ⟶ acceptsCriterion(a) ∧ acceptsCriterion(b) ∧ ¬(∀(i : A) . claims(i,x) ⟶ entitled(i,x))
~~~

**范围**　第 85 节说争执在具体的归属。公式把「归这一方或另一方」限定为所争的是单独所有。第 86 节说当事人的特殊见解和利益仍彼此相反。

## 民事争执留下的要求

[§86，初印本 89–90 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P86>)

> als ein Sollen

各方都承认法，可各方都带着自己的利益与见解。第 86 节说法本身已经作为要求出现，尚待有一种能以普遍意志为目的的意志来实现它。

### 1234

概念与条件　[`rightAsAnOughtForTheParties`](../../PhilosophyLean/HegelSpiritRight.lean#L873)

设在此要使法超出应当，须有摆脱利益的直接性而以普遍意志为目的的特殊意志。在已经提出法的要求、尚无这样的意志时，法虽受要求，仍停在应当。

~~~text
∀(D, W : 𝒰) (presentIn : W → D → Prop) (freeOfImmediateInterest, aimsAtUniversalWill : W → Prop) (rightDemanded, rightBeyondOught : D → Prop) . (∀(d : D) . rightBeyondOught(d) ⟶ (∃(w : W) . presentIn(w,d) ∧ freeOfImmediateInterest(w) ∧ aimsAtUniversalWill(w))) ⟶ ∀(d : D) . rightDemanded(d) ⟶ (∀(w : W) . presentIn(w,d) ⟶ freeOfImmediateInterest(w) ⟶ ¬aimsAtUniversalWill(w)) ⟶ rightDemanded(d) ∧ ¬rightBeyondOught(d)
~~~

**范围**　第 86 节用这个意志尚未出现来说明「首先只是一种应当」。式中所缺的是兼备这两项规定的意志。本节还说到一种得到承认的现实性，当事人在它面前本须放弃特殊见解和利益。

## 欺诈中得到同意的那件物

[§§87–89，初印本 90–91 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P88>)

> ein falscher Schein

议定交换某件物，既涉及眼前这件物的特殊性质，也涉及它的价值和对方对它的所有权。黑格尔把欺诈写在这层联系里。双方对交换这件物的同意可以是真的，呈现出来的价值或权属却可能有假。

### 1218

推论　[`theFalseAppearanceInExchange`](../../PhilosophyLean/HegelSpiritRight.lean#L2772)

设双方都自愿同意交换眼前这件物，但所呈现的价值或权属有一项是虚假的。若普遍方面的要求包括价值和权属都与所呈现的一致，那么对个别物的交换确有双方同意，普遍方面的要求仍未满足。

~~~text
∀(C : 𝒰) (consent, apparentValue, apparentTitle, fairValue, validTitle, fullRight : C → Prop) (c : C) . consent(c) ⟶ ((apparentValue(c) ∧ ¬fairValue(c)) ∨ (apparentTitle(c) ∧ ¬validTitle(c))) ⟶ (∀(k : C) . fullRight(k) ⟶ fairValue(k) ∧ validTitle(k)) ⟶ consent(c) ∧ ¬fullRight(c)
~~~

**范围**　第 88 节分别说到价值和物原属对方。fairValue 只记这里显出的价值合乎实情，validTitle 只记所说的权属属实。第 89 节把价值的可辨认性和法的有效性列为要求。

## 使价值可辨、使法有效

[§§88–89，初印本 90–91 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P89>)

> als Wert erkennbar

仅按眼前的这件物达成同意，仍可能发生欺诈。第 89 节逐一写出由此提出的要求。判断价值需要能够认识它，主张权利需要法得到实行，违背法的任意也须被消除。

### 1235

概念与条件　[`recognizableValueAndEffectiveRight`](../../PhilosophyLean/HegelSpiritRight.lean#L888)

若欺诈性的交换引出价值应能辨认、法应得到贯彻以及违反法的任意应当消除这几项要求，那么给定一次这样的交换，三项要求都关乎这同一次交换。

~~~text
∀(X : 𝒰) (fraud, demandForRecognizableValue, demandForEffectiveRight, demandToRemoveArbitrariness : X → Prop) . (∀(x : X) . fraud(x) ⟶ demandForRecognizableValue(x) ∧ demandForEffectiveRight(x)) ⟶ (∀(x : X) . fraud(x) ⟶ demandToRemoveArbitrariness(x)) ⟶ (∃(x : X) . fraud(x)) ⟶ (∃(x : X) . fraud(x) ∧ demandForRecognizableValue(x) ∧ demandForEffectiveRight(x) ∧ demandToRemoveArbitrariness(x))
~~~

**范围**　第 88 节说对具体这一物的交换确有同意，价值或权属方面却可能有假象。第 89 节末明说此时这些还只是要求。谓词都保留「应当」的意思。

## 强制所及的身体与意志退回自身的能力

[§§90–91，初印本 91–92 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P91>)

> seine physische und sonst äußerliche Seite

所有物是意志放在外面的定在，可以受外力支配。第 91 节从身体受制回指第 5、7 节，说明强制能使意志有所作为，还有赖于意志仍把自己系在那一外在存在或它的表象上。

### 1219

推论　[`coercionAndWithdrawal`](../../PhilosophyLean/HegelSpiritRight.lean#L2787)

设身体已处在他人暴力之下，意志却从它受到牵制的那个外在定在或其表象退回。若意志受到强制须以没有这样退回为条件，则此时身体受制，意志却没有在这一意义上被强制。

~~~text
∀(C : 𝒰) (physicalSubjection, withdraws, willCoerced : C → Prop) (c : C) . physicalSubjection(c) ⟶ withdraws(c) ⟶ (∀(s : C) . willCoerced(s) ⟶ ¬withdraws(s)) ⟶ physicalSubjection(c) ∧ ¬willCoerced(c)
~~~

**范围**　第 91 节明引第 5 和第 7 节。这里假定实际退回，适用范围比能够退回窄。第 48 节对他人施加的暴力所作的判断仍然成立。

## 消除原先强制的强制

[§§92–94，初印本 92–93 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P93>)

> ein Aufheben eines ersten Zwanges

强制直接毁坏了自由的意志给自己的定在。黑格尔把第二次强制的法权根据放在它对第一次强制的消除上，随后从这种限定说明抽象法何以也称为强制法。

### 1220

推论　[`theSecondCoercion`](../../PhilosophyLean/HegelSpiritRight.lean#L2798)

若针对最初强制而维护自由在外物中的定在，本身就是消除这次强制的外在强制，又若消除最初强制的第二次强制就此而言是必要的，那么这项维护就是外在行动，消除这次强制，并在这个意义上有必要。

~~~text
∀(A, X : 𝒰) (first : A → X → Prop) (preserves : A → X → A → Prop) (force, external : A → Prop) (cancels, necessaryAgainst : A → A → Prop) . (∀(b : A) (x : X) (a : A) . first(a,x) ⟶ preserves(b,x,a) ⟶ external(b) ∧ force(b) ∧ cancels(b,a)) ⟶ (∀(b, a : A) (x : X) . first(a,x) ⟶ force(b) ⟶ cancels(b,a) ⟶ necessaryAgainst(b,a)) ⟶ ∀(a, b : A) (x : X) . first(a,x) ⟶ preserves(b,x,a) ⟶ external(b) ∧ cancels(b,a) ∧ necessaryAgainst(b,a)
~~~

**范围**　第 92 节从抽象地看的强制谈起。第 93 节给出「必要」的限定。到第 94 节，原来的强制针对自由在一件外物中的定在，维护它的举动也取外在行动的形式。公式把两次行动所关涉的对象和第二次行动要消除的那次侵害固定下来。

## 犯罪作为否定的无限判断

[§§85、95–96，初印本 89、93–95 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P95>)

> ein negativ-unendliches Urteil

第 95 节回指第 85 节，又明引《逻辑学》第二卷第 99 页。那一页用民事争执说明一般的法仍得到承认。犯罪所否定的还及于法本身。第 95 节说得更具体，写到了权利能力。

### 1221

推论　[`denialOfCapacityInCrime`](../../PhilosophyLean/HegelSpiritRight.lean#L2825)

设第 95 节的犯罪既侵犯具体的权利又否定权利能力，而第 85 节所述仅争某物归属的民事争执不否定权利能力。那么这种犯罪涉及具体权利和权利能力，不属于只争该物归属的情形。

~~~text
∀(A : 𝒰) (crime, civilDispute, contestsParticular, deniesCapacity : A → Prop) . (∀(x : A) . crime(x) ⟶ contestsParticular(x) ∧ deniesCapacity(x)) ⟶ (∀(x : A) . civilDispute(x) ⟶ ¬deniesCapacity(x)) ⟶ ∀(x : A) . crime(x) ⟶ contestsParticular(x) ∧ deniesCapacity(x) ∧ ¬civilDispute(x)
~~~

**范围**　第 95 节明引第 85 节。civilDispute 专指后一节所限定的争执。第 96 节转向受侵害的定在的量和质的范围。

## 受侵害的意志定在的范围和性质

[§96，初印本 93–95 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P96>)

> die Sphäre eines quantitativen Umfangs

意志取得定在时已经有质和量的规定。受侵害的是这一存在的全部还是一部分，受到侵害的又是哪一种规定，都影响黑格尔所说犯罪的客观方面。

### 1236

概念与条件　[`extentAndKindOfInjury`](../../PhilosophyLean/HegelSpiritRight.lean#L903)

若犯罪在这里所说的客观规定上相同，须有受侵害的定在所涉范围相同、所涉的质的规定也相同，那么其中任何一项有别，犯罪在这一面就有别。

~~~text
∀(A, E, Q, O : 𝒰) (extent : A → E) (kind : A → Q) (objectiveDetermination : A → O) . (∀(x, y : A) . objectiveDetermination(x) = objectiveDetermination(y) ⟶ extent(x) = extent(y) ∧ kind(x) = kind(y)) ⟶ ∀(x, y : A) . (extent(x) ≠ extent(y) ∨ kind(x) ≠ kind(y)) ⟶ objectiveDetermination(x) ≠ objectiveDetermination(y)
~~~

**范围**　第 96 节先说意志只有在其定在中才会受侵害，接着分辨所及是全部还是一部分，又及于哪种质的规定。所举及于全部的例子有谋杀、奴役、宗教强制。这里尚未涉及刑量。

## 侵害的消除也须实际发生

[§97，初印本 95 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P97>)

> die ebenso in die Existenz tretende Vernichtung

侵害就法而言本身无效，可它已在外部发生。黑格尔要求把这份无效也表现出来。法经过对这次侵害的实际消除才显示出它的现实性。

### 1222

推论　[`manifestationOfTheNullityOfAnInjury`](../../PhilosophyLean/HegelSpiritRight.lean#L2811)

一项侵害已实际发生而自在地无效，并已有行动消除它。若消除这种侵害就是显出它的无效，这样又恢复了法，那么有同一项行动消除这次侵害，显出它的无效并恢复法。

~~~text
∀(I, A : 𝒰) (actualInjury, nullInItself : I → Prop) (removes, manifestsNullity, restoresRight : A → I → Prop) (i : I) . actualInjury(i) ⟶ nullInItself(i) ⟶ (∃(a : A) . removes(a,i)) ⟶ (∀(a : A) (j : I) . actualInjury(j) ⟶ nullInItself(j) ⟶ removes(a,j) ⟶ manifestsNullity(a,j)) ⟶ (∀(a : A) (j : I) . manifestsNullity(a,j) ⟶ restoresRight(a,j)) ⟶ (∃(a : A) . removes(a,i) ∧ manifestsNullity(a,i) ∧ restoresRight(a,i))
~~~

**范围**　第 97 节先说侵害有外在的实存，又说侵害的消除也进入实存。这里把已有消除行动单列。第 98 节才具体说损害赔偿。

## 作为财产损失的侵害和赔偿

[§98 及附释，初印本 95–96 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P98>)

> die zivile Genugtuung als Ersatz

从占有方面看，侵害造成损失，民事上的满足在于赔偿。原物不能恢复时，同一损失还可以从价值方面来补偿。第 99 节再转入侵害法本身的一面。

### 1223

推论　[`replacementByValue`](../../PhilosophyLean/HegelSpiritRight.lean#L2837)

就外在财物的损害说，若民事补救采取赔偿的形式，不能恢复原状时又须以价值补偿，那么对无法复原而仍有这种民事补救的损害，便有按价值作出的补偿。

~~~text
∀(D, R : 𝒰) (irreparableInKind : D → Prop) (civilRedress, compensates, replacesByValue : R → D → Prop) . (∀(r : R) (d : D) . civilRedress(r,d) ⟶ compensates(r,d)) ⟶ (∀(r : R) (d : D) . compensates(r,d) ⟶ irreparableInKind(d) ⟶ replacesByValue(r,d)) ⟶ ∀(d : D) . irreparableInKind(d) ⟶ (∃(r : R) . civilRedress(r,d)) ⟶ (∃(r : R) . civilRedress(r,d) ∧ replacesByValue(r,d))
~~~

**范围**　第 98 节保留「只要这样的赔偿还可能」的条件，附释又说毁坏及一般不能复原的情况。故结论以确有民事补救为条件。

## 犯罪者自己的意志与刑罚的根据

[§§99–100，初印本 96、98 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P99>)

> dem an sich seienden Willen

就法本身受侵害而言，受侵害者、犯罪者以及所有人的意志都牵涉在内。侵害的现实存在却落在犯罪者的特殊意志中。第 100 节又从犯罪者作为理性者在行动中所立的普遍规定说明刑罚何以也是他自己的法。

### 1224

推论　[`existenceOfTheWrongInTheOffendersWill`](../../PhilosophyLean/HegelSpiritRight.lean#L2850)

若侵害有肯定的存在，且只在犯罪者的特殊意志中有这种存在，便有犯罪者的特殊意志，侵害在其中取得肯定的存在。若就这有定在的意志消除犯罪是法的恢复，那么按此意义消除它就恢复了法。

~~~text
∀(C, W : 𝒰) (infringementHasExistence, offendersParticularWill : C → W → Prop) (removal, rightRestored : C → Prop) (c : C) . (∃(w : W) . infringementHasExistence(c,w)) ⟶ (∀(w : W) . infringementHasExistence(c,w) ⟶ offendersParticularWill(c,w)) ⟶ (∀(w : W) . infringementHasExistence(c,w) ⟶ offendersParticularWill(c,w) ⟶ removal(c) ⟶ rightRestored(c)) ⟶ (∃(w : W) . offendersParticularWill(c,w) ∧ infringementHasExistence(c,w)) ∧ (removal(c) ⟶ rightRestored(c))
~~~

**范围**　第 99 节分别说自在的意志、受侵害者及旁人的特殊意志、犯罪者的特殊意志。removal 只取在第三处所说的消除。侵害有定在与法的恢复还隔着这一行动。

### 1225

推论　[`lawAcknowledgedInTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L2865)

就犯罪者作为有理性者的行动说，若他在这次行动中立下一条为自己所承认的法则，而他为自己承认的法则可以适用于他，那么就有同一条法则，在他的行动中立下、为自己承认，并可用来把他归入其下。

~~~text
∀(A, D, L : 𝒰) (deedAsRational : A → D → Prop) (laysDown : D → L → Prop) (acknowledgesForSelf, mayBeSubsumed : A → L → Prop) (a : A) (d : D) . deedAsRational(a,d) ⟶ (∀(i : A) (x : D) . deedAsRational(i,x) ⟶ (∃(l : L) . laysDown(x,l) ∧ acknowledgesForSelf(i,l))) ⟶ (∀(i : A) (l : L) . acknowledgesForSelf(i,l) ⟶ mayBeSubsumed(i,l)) ⟶ (∃(l : L) . laysDown(d,l) ∧ acknowledgesForSelf(a,l) ∧ mayBeSubsumed(a,l))
~~~

**范围**　第 100 节把承认放在行动中。本项明列从这样承认到可以归摄这一步，mayBeSubsumed 表示许可。附释另谈贝卡里亚关于同意的说法。

## 报偿中的价值与刑罚的具体形态

[§101 及附释，初印本 99–101 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P101>)

> Verletzung der Verletzung

侵害在实际发生时有一定的质和量，它的消除也有一定的范围。附释把盗窃、抢劫、罚金和监禁放在一起看，取它们共有的侵害性质说明何以能比较价值，再把求得近似相等的工作交给知性。

### 1226

例证　[`comparabilityInRespectOfInjury`](../../PhilosophyLean/HegelSpiritRight.lean#L2878)

把盗窃和罚金都就侵害这一点来看。两者的具体形态不同。若作为侵害就可以在价值上比较，那么盗窃与罚金在价值上可比，形态上仍不同。

~~~text
∀(A : 𝒰) (injury : A → Prop) (sameSpecificForm, comparableInValue : A → A → Prop) (theft, fine : A) . injury(theft) ⟶ injury(fine) ⟶ ¬sameSpecificForm(theft,fine) ⟶ (∀(a, b : A) . injury(a) ⟶ injury(b) ⟶ comparableInValue(a,b)) ⟶ comparableInValue(theft,fine) ∧ ¬sameSpecificForm(theft,fine)
~~~

**范围**　第 101 节附释列举盗窃、抢劫、罚金和监禁。比较的根据是它们作为侵害的一般性质。找出近似相等的价值仍是原文交给知性的工作。

## 复仇作为私人行动又产生侵害

[§102，初印本 101–102 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P102>)

> dem Inhalte nach gerecht

复仇就其报偿内容说有正当性。受害者却能把自己的全部人格放进每一次损害中。由这个特殊意志出发的报复，在对方那里又成为一次侵害，因而会引起新的复仇。

### 1227

推论　[`revengeAsANewInjury`](../../PhilosophyLean/HegelSpiritRight.lean#L2889)

若报偿就内容而言正当，而复仇作为特殊意志的肯定行动会成为一次新的侵害，那么这次具有报偿内容的复仇，既在内容上正当，又造成一次新的侵害。

~~~text
∀(I, A : 𝒰) (revengeFor : A → I → Prop) (retributive, justInContent, privateAct : A → Prop) (newInjury : A → I → Prop) . (∀(a : A) . retributive(a) ⟶ justInContent(a)) ⟶ (∀(a : A) (i : I) . revengeFor(a,i) ⟶ privateAct(a)) ⟶ (∀(a : A) (i : I) . revengeFor(a,i) ⟶ privateAct(a) ⟶ (∃(j : I) . newInjury(a,j))) ⟶ ∀(a : A) (i : I) . revengeFor(a,i) ⟶ retributive(a) ⟶ justInContent(a) ∧ (∃(j : I) . newInjury(a,j))
~~~

**范围**　第 102 节在消除不法的方式中写出这一矛盾。newInjury 把这次复仇本身记为又一次侵害。接下来有人再报复还须有行动发生。

## 复仇的延续

[§102，初印本 101–102 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P102>)

> die Handlung eines subjektiven Willens

黑格尔从受害的主观意志写到报复递及后代。把这段话逐次展开，每一次引起下一次复仇的侵害，都有新一次的私人行动作为根据。

### 1237

推论　[`continuationOfRevenge`](../../PhilosophyLean/HegelSpiritRight.lean#L915)

从一项侵害开始。若每次复仇都是私人行动，作为私人行动的复仇又构成侵害，并且序列中每一侵害都在下一步受到报复，那么在任意一步都有一项侵害，下一步的行动正是为此复仇。

~~~text
∀(A : 𝒰) (injury, privateAct : A → Prop) (revengeFor : A → A → Prop) (act : ℕ → A) . injury(act(0)) ⟶ (∀(a, b : A) . revengeFor(b,a) ⟶ privateAct(b)) ⟶ (∀(a, b : A) . injury(a) ⟶ revengeFor(b,a) ⟶ privateAct(b) ⟶ injury(b)) ⟶ (∀(n : ℕ) . injury(act(n)) ⟶ revengeFor(act(n + 1),act(n))) ⟶ ∀(n : ℕ) . injury(act(n)) ∧ revengeFor(act(n + 1),act(n))
~~~

**范围**　第 102 节末写复仇绵延到后代。归纳证明另列「每次都有人继续复仇」这一条件。引起下一次报复的是复仇者做出的新行动。

## 从惩罚的公正到意志以自身为对象

[§§103–105，初印本 102–105 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P104>)

> die rächende Gerechtigkeit

第 103 节要求刑罚摆脱私人利益和力量的偶然性，因而需要一个以普遍者为意愿的特殊意志。第 104 节回顾在法与不法中展开的意志，写出意志怎样把自己原先所是的人格当成自己的对象。

### 1228

推论　[`thePersonalityOfTheWillAsItsObject`](../../PhilosophyLean/HegelSpiritRight.lean#L2902)

设反思回自身的意志有人格，以自己的人格为对象，并在这样的反思中成为主体。那么这个意志是主体，又有它自己的人格是它的对象。

~~~text
∀(W, P : 𝒰) (personalityOf, takesAsObject : W → P → Prop) (reflected, subject : W → Prop) . (∀(w : W) . reflected(w) ⟶ (∃(p : P) . personalityOf(w,p))) ⟶ (∀(w : W) (p : P) . reflected(w) ⟶ personalityOf(w,p) ⟶ takesAsObject(w,p)) ⟶ (∀(w : W) (p : P) . reflected(w) ⟶ personalityOf(w,p) ⟶ takesAsObject(w,p) ⟶ subject(w)) ⟶ ∀(w : W) . reflected(w) ⟶ subject(w) ∧ (∃(p : P) . personalityOf(w,p) ∧ takesAsObject(w,p))
~~~

**范围**　第 104 节回溯意志在抽象法中所是的人格，第 105 节说这种反思把人格规定为主体。形式化只保留同一意志如何以它自己的人格为对象，反思的产生另见第 103–104 节。

## 主观意志是自由取得现实的所在

[§§105–106，初印本 105–106 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P106>)

> das Dasein des Begriffs

意志把自己当作对象，先前的人格便有了主体的规定。第 106 节接着说明，概念在这里的定在就是主体作为个别者的意志。自由只能在这样主观的意志中成为现实。

### 1238

推论　[`actualityInSubjectiveWill`](../../PhilosophyLean/HegelSpiritRight.lean#L3093)

若自由只有在主观意志中才能是现实的，且意志的这种主观性包含意志与它自身的关系，那么每当自由是现实的，就有一个与自身相关的意志，自由在其中具有现实。

~~~text
∀(F, W : 𝒰) (actual : F → Prop) (inWill : F → W → Prop) (subjective, selfRelated : W → Prop) . (∀(f : F) . actual(f) ⟶ (∃(w : W) . inWill(f,w) ∧ subjective(w))) ⟶ (∀(w : W) . subjective(w) ⟶ selfRelated(w)) ⟶ ∀(f : F) . actual(f) ⟶ (∃(w : W) . inWill(f,w) ∧ selfRelated(w))
~~~

**范围**　第 105 节写人格经意志反思回自身而成为主体。第 106 节末的「只有在」限定自由在哪里才可能是现实的。这里保留那个意志，把前一节所说的自身关系归于它。

## 主观意志的权利

[§§107–108，初印本 106–107 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P107>)

> das Recht des subjektiven Willens

意志的自我规定原本就在意志的概念中。现在意志承认某一内容，要能够在其中认出自己。第 108 节接着说明，这样的主观意志仍有其有限性，同自在的意志相符还只是一个要求。

### 1239

概念与条件　[`whatTheWillAcknowledgesAsItsOwn`](../../PhilosophyLean/HegelSpiritRight.lean#L3106)

若按主观意志的权利，意志只就一项内容是自己的而承认它，又若意志在属于它的这一内容中认出自身，那么在一项内容中认不出自身时，它就不能按这项权利承认该内容。

~~~text
∀(W, C : 𝒰) (acknowledges, itsOwn, findsItselfIn : W → C → Prop) . (∀(w : W) (c : C) . acknowledges(w,c) ⟶ itsOwn(w,c)) ⟶ (∀(w : W) (c : C) . itsOwn(w,c) ⟶ findsItselfIn(w,c)) ⟶ ∀(w : W) (c : C) . ¬findsItselfIn(w,c) ⟶ ¬acknowledges(w,c)
~~~

**范围**　第 107 节末用意志在其中自知为主观者说明「自己的」。这里照此理解承认。第 108 节接着说，主观意志与意志的概念相合，此时仍是要求。

## 实现了的目的仍为我所有

[§§109–110，初印本 107–108 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P110>)

> Diese Identität des Inhalts

意志消除主观与客观的对立时，目的在外部取得了存在。就道德的立场看，这里有一项具体的要求。目的在我心里是我的，在外部实现之后也仍须让我认出是我的。

### 1240

推论　[`theSameContentAsInnerAndExecutedPurpose`](../../PhilosophyLean/HegelSpiritRight.lean#L3117)

若实行目的时内容保留下来，我在实行了的目的中仍认出这是我的目的，则就每一已经实行的我的目的，都有一次实行，在其中我仍认出目的为我所有，且内在目的与这一实现的内容相同。

~~~text
∀(W, I, E, C : 𝒰) (inner : I → C) (outer : E → C) (purposeOf : W → I → Prop) (executes : E → I → Prop) (mineInExecution : W → E → Prop) . (∀(e : E) (i : I) . executes(e,i) ⟶ outer(e) = inner(i)) ⟶ (∀(w : W) (i : I) (e : E) . purposeOf(w,i) ⟶ executes(e,i) ⟶ mineInExecution(w,e)) ⟶ ∀(w : W) (i : I) . purposeOf(w,i) ⟶ (∃(e : E) . executes(e,i)) ⟶ (∃(e : E) . executes(e,i) ∧ mineInExecution(w,e) ∧ inner(i) = outer(e))
~~~

**范围**　第 109 节把在主观规定和直接定在中保持同一的内容叫作目的。第 110 节补出目的取得外在客观性时对我仍为我的。这里只就已经实现的目的而言。第 118 节还要辨别随之发生的后果。

**相关校读证明**　[GPR.purposeInTheAction](../companion/GPR.md#s3)

## 目的内容所应符合的规定

[§§108、111，初印本 107–109 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P111>)

> dem an sich seienden Willen angemessen zu sein

目的有其特殊内容。作为回到自身的普遍意志的内容，它又应当符合自在的意志。第 111 节让这种符合取得应然的形式，仍容许具体内容同这一要求相背。

### 1241

概念与条件　[`adequacyAsADemand`](../../PhilosophyLean/HegelSpiritRight.lean#L3130)

若还停留在形式规定的主观意志，其内容应当符合意志的概念，同时仍可能不相符合，那么对同一内容有这一要求，却不能说在一切可能情形中都符合。

~~~text
∀(C, S : 𝒰) (contentOfFormalWill, oughtToConform : C → Prop) (possible, conforms : C → S → Prop) . (∀(c : C) . contentOfFormalWill(c) ⟶ oughtToConform(c)) ⟶ (∀(c : C) . contentOfFormalWill(c) ⟶ (∃(s : S) . possible(c,s) ∧ ¬conforms(c,s))) ⟶ ∀(c : C) . contentOfFormalWill(c) ⟶ oughtToConform(c) ∧ ¬(∀(s : S) . possible(c,s) ⟶ conforms(c,s))
~~~

**范围**　第 111 节把后一规定追溯到第 108 节说的形式性。公式只用一个仍然可能的情形表达此处的可能，并未断言已经发生了不符合的事。

## 行动的外在存在和他人的意志

[§§110–113，初印本 108–110 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P113>)

> Die Äußerung des Willens als subjektiven oder moralischen ist Handlung

主观意志表现为行动。第 113 节把前文的规定汇在一起。我在外部知道它是自己的行动，行动关联着概念所提出的应然，也关联别人的意志。

### 1242

概念与条件　[`actionKnownAsMineAndRelatedToOtherWills`](../../PhilosophyLean/HegelSpiritRight.lean#L3143)

若主体的行动在外在表现中为他所知为自己的，带有与概念的应当关系，并且与他人的意志相关，那么给出这个主体的一项行动，就能指出由这同一行动同时具有的三项规定。

~~~text
∀(W, A : 𝒰) (actionOf, knownAsMine, relatedToOthers : W → A → Prop) (hasOught : A → Prop) . (∀(w : W) (a : A) . actionOf(w,a) ⟶ knownAsMine(w,a) ∧ hasOught(a)) ⟶ (∀(w : W) (a : A) . actionOf(w,a) ⟶ relatedToOthers(w,a)) ⟶ ∀(w : W) . (∃(a : A) . actionOf(w,a)) ⟶ (∃(a : A) . actionOf(w,a) ∧ knownAsMine(w,a) ∧ hasOught(a) ∧ relatedToOthers(w,a))
~~~

**范围**　第 112 节在我把目的实行出来时说到他人的意志。目的所取得的定在已经超出我的直接个别性。第 113 节把这一关系同前两项一道写进「行动」的规定。公式把三项归在同一行动上，保留他人意志的具体内容待后文展开。

## 事件的诸种条件与责任的最初含义

[§115 及附释，初印本 112–113 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P115>)

> mit mannigfaltigen Umständen

行动在已有情境中引起变化。第 115 节附释用法国革命说明，在一件情状繁多的事中起了条件、根据或原因的作用，已经可以说在此事上有份。接下来几节才逐步规定其中可归给意志的部分。

### 1243

推论　[`circumstancesOfAnEvent`](../../PhilosophyLean/HegelSpiritRight.lean#L3155)

若对同一事件的情状有所贡献便算在事件中有份，且有两个不同的因素各有所贡献，那么说到在这件事中有份的因素，就不能只归给唯一一项。

~~~text
∀(E, C, M : 𝒰) (circumstanceOf : C → E → Prop) (contributesTo : M → C → Prop) (hasAShare : M → E → Prop) (e : E) . (∀(m : M) (c : C) . circumstanceOf(c,e) ⟶ contributesTo(m,c) ⟶ hasAShare(m,e)) ⟶ (∃(m, n : M) (c, d : C) . m ≠ n ∧ circumstanceOf(c,e) ∧ circumstanceOf(d,e) ∧ contributesTo(m,c) ∧ contributesTo(n,d)) ⟶ ¬(∃(m : M) . ∀(n : M) . hasAShare(n,e) ⟶ n = m)
~~~

**范围**　第 115 节附释以法国革命说明情状繁多的事件。一个环节只要对其中一项情状起了条件、根据或原因的作用，就可说在其中有份。这是此处 Schuld 最初的宽泛用法。

## 所有物造成的损害

[§116，初印本 113 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P116>)

> Dinge, deren Eigentümer ich bin

物处在外部的多重关联中，也按它自己的性质起作用。它给别人造成的损害要在多大程度上由我承担，与这件物在多大程度上受我支配和照管有关。

### 1244

概念与条件　[`harmCausedByMyThings`](../../PhilosophyLean/HegelSpiritRight.lean#L3169)

考察物在自身外部关联中造成的损害。若这类损害并非所有人自己的所为，又若负担随所有人对物的支配范围而定，那么给出这样的损害，就能指出造成损害的这件所有物，并按对此物的支配范围说明这笔负担，尽管损害并非物主自己的所为。

~~~text
∀(A, X, H, D : 𝒰) (owner : A → X → Prop) (causedBy : H → X → Prop) (myOwnDeed : A → H → Prop) (scopeOfControl : A → X → D) (chargedInViewOf : A → H → D → Prop) . (∀(a : A) (x : X) (h : H) . owner(a,x) ⟶ causedBy(h,x) ⟶ ¬myOwnDeed(a,h)) ⟶ (∀(a : A) (x : X) (h : H) . owner(a,x) ⟶ causedBy(h,x) ⟶ chargedInViewOf(a,h,scopeOfControl(a,x))) ⟶ ∀(a : A) (h : H) . (∃(x : X) . owner(a,x) ∧ causedBy(h,x)) ⟶ ¬myOwnDeed(a,h) ∧ (∃(x : X) . owner(a,x) ∧ causedBy(h,x) ∧ chargedInViewOf(a,h,scopeOfControl(a,x)))
~~~

**范围**　第 116 节指出物按自身性质或多或少受我的支配和照管。公式保存造成损害的物同支配范围之间的联系，具体要负担多少仍待确定。

## 预定所为与已知的情状

[§117，初印本 113 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P117>)

> die Vorstellung der Umstände

意志在目的中已有对外在情状的表象。事情本身却可能另有一些情形。黑格尔在这里提出知的权利，把所为中可以归到意志身上的部分同意志自己知道的前提连在一起。

### 1245

推论　[`knowledgeOfThePresuppositions`](../../PhilosophyLean/HegelSpiritRight.lean#L3183)

若归给意志的只限于预定所为中包含的部分，其中涉及的前提又须是行动者在目的中所知的，那么某一部分只要以行动者在目的中不知的事情为前提，就不能照这一规定归给他的意志。

~~~text
∀(A, D, C : 𝒰) (imputed, withinPurpose : A → D → Prop) (presupposes : D → C → Prop) (knownInPurpose : A → C → Prop) . (∀(a : A) (d : D) . imputed(a,d) ⟶ withinPurpose(a,d)) ⟶ (∀(a : A) (d : D) (c : C) . withinPurpose(a,d) ⟶ presupposes(d,c) ⟶ knownInPurpose(a,c)) ⟶ ∀(a : A) (d : D) . (∃(c : C) . presupposes(d,c) ∧ ¬knownInPurpose(a,c)) ⟶ ¬imputed(a,d)
~~~

**范围**　第 117 节从客观情状可以超出行为人的表象说起。d 指所做之事中正在谈的那一部分。所不知的须是按这一规定归责所涉的前提，结论也只及这一部分。

## 俄狄浦斯所承担的事

[§§117–118，初印本 113–115 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P118>)

> Das heroische Selbstbewußtsein

附释末尾说到古代悲剧。依黑格尔的读法，俄狄浦斯的英雄自我意识将所为整个承当下来。第 117 节讨论归责时已把外部发生的事同预定所为及对情状的了解分别考察。

### 1246

推论　[`theWholeDeedInHeroicSelfConsciousness`](../../PhilosophyLean/HegelSpiritRight.lean#L3196)

若英雄的自我意识承担全部所为，依知的权利来归责则只及预定所为的范围，那么只要所做的事有一项超出这一范围，便有一项是他自己承担而依知的权利不可归责于他的。

~~~text
∀(A, D, C : 𝒰) (heroic : A → Prop) (deedOf : D → A → Prop) (belongsTo : C → D → Prop) (takesOn, withinPurpose, imputedUnderRightOfKnowledge : A → C → Prop) . (∀(a : A) (d : D) . heroic(a) ⟶ deedOf(d,a) ⟶ (∀(c : C) . belongsTo(c,d) ⟶ takesOn(a,c))) ⟶ (∀(a : A) (c : C) . imputedUnderRightOfKnowledge(a,c) ⟶ withinPurpose(a,c)) ⟶ ∀(a : A) (d : D) . heroic(a) ⟶ deedOf(d,a) ⟶ (∃(c : C) . belongsTo(c,d) ∧ ¬withinPurpose(a,c)) ⟶ (∃(c : C) . takesOn(a,c) ∧ ¬imputedUnderRightOfKnowledge(a,c))
~~~

**范围**　第 118 节附释末举俄狄浦斯。依黑格尔在此的读法，英雄的自我意识还没有反思到整件所为同按预定所为及对情状的了解来考察的行动之间的分别。这里把第 117 节的规定同这一读法合看，明列超出预定所为的条件。

## 后果中表现行动本性的部分

[§118 及附释，初印本 113–114 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P118>)

> die eigene immanente Gestaltung der Handlung

目的实现后会卷入各种外在关联。有些后果让人看出行动本身具有什么性质，另一些则由别的力量介入才出现。两种情形都表现为个别事物的相互作用，附释一开头就说明判别的困难。

### 1247

推论　[`consequencesAndExternalForces`](../../PhilosophyLean/HegelSpiritRight.lean#L3211)

若外力附加的异己后果是事后发生而不属于行动自身展开的后果，且意志只须承担属于行动本身的后果，那么只要有这种外力所附加的后果，全部后果里就有一项超出所负范围。

~~~text
∀(A, C : 𝒰) (consequence, itsOwn, addedFromOutside, chargeable : A → C → Prop) . (∀(a : A) (c : C) . addedFromOutside(a,c) ⟶ consequence(a,c) ∧ ¬itsOwn(a,c)) ⟶ (∀(a : A) (c : C) . chargeable(a,c) ⟶ itsOwn(a,c)) ⟶ ∀(a : A) . (∃(c : C) . addedFromOutside(a,c)) ⟶ (∃(c : C) . consequence(a,c) ∧ ¬chargeable(a,c))
~~~

**范围**　第 118 节刚说完遥远的异己后果，附释便说明在有限事物中区分必然后果与偶然后果有不确定之处。这里以已能辨明一项后果纯属外加为条件。

### 1248

推论　[`consequencesManifestingTheAction`](../../PhilosophyLean/HegelSpiritRight.lean#L3224)

若由行动自身展开的后果表现它的本性，而表现这种本性的后果不可略去，那么只要行动有这种后果，就不能把这类后果全部略去。

~~~text
∀(A, C : 𝒰) (unfolds, manifests, mayDisregard : A → C → Prop) . (∀(a : A) (c : C) . unfolds(a,c) ⟶ manifests(a,c)) ⟶ (∀(a : A) (c : C) . manifests(a,c) ⟶ ¬mayDisregard(a,c)) ⟶ ∀(a : A) . (∃(c : C) . unfolds(a,c)) ⟶ ¬(∀(c : C) . unfolds(a,c) ⟶ mayDisregard(a,c))
~~~

**范围**　第 118 节附释评论轻视行动后果的原则。理由在于，行动在自己内在形成的后果中显明其本性。

## 犯罪的后果实际展开到哪一步

[§118 附释，初印本 114–115 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P118>)

> wenn seine Handlung weniger schlimme Folgen hat

行动把自己交给有限事物的必然与偶然。黑格尔写到，后果较轻对犯罪者有利，从这项犯罪更充分发展出来的后果又归在它身上。这句话仍须同上文对外部介入的分析合读。

### 1249

推论　[`theEffectOfWhatActuallyFollows`](../../PhilosophyLean/HegelSpiritRight.lean#L932)

若犯罪自身实际展开的后果都归给这次犯罪，能归给它的又只及它自己的后果，而纯粹外加的后果不属它本身，那么这里所说的展开的后果都归给这次犯罪，且均不属于纯粹外加的后果。

~~~text
∀(A, C : 𝒰) (crime : A → Prop) (developed, merelyAttached, ownEffect, fallsTo : A → C → Prop) . (∀(a : A) (c : C) . crime(a) ⟶ developed(a,c) ⟶ fallsTo(a,c)) ⟶ (∀(a : A) (c : C) . fallsTo(a,c) ⟶ ownEffect(a,c)) ⟶ (∀(a : A) (c : C) . merelyAttached(a,c) ⟶ ¬ownEffect(a,c)) ⟶ ∀(a : A) . crime(a) ⟶ ∀(c : C) . developed(a,c) ⟶ fallsTo(a,c) ∧ ¬merelyAttached(a,c)
~~~

**范围**　第 118 节附释说，后果较轻对犯罪者有利，发展得较充分的后果又要由这次犯罪负担。把后半句同本节开头的归责范围合读，便得到对「发展」一词的这个限制。在个案中怎样划分，附释已指出困难。

## 对行动作判断时的一般谓词

[§119 附释，初印本 116–117 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P119>)

> einen kleinen Punkt des Holzes

说纵火首先触及木材的一小点，只叙述了实际最初触及之处。黑格尔把它同称行动为纵火的判断放在一起，写到这点本身的延展。换到杀人，受伤的是活物的器官，生命就在其中。

### 1250

推论　[`thePointOfWoodOnFire`](../../PhilosophyLean/HegelSpiritRight.lean#L3240)

在本节的纵火情形中，若最初点着一处木头，该处有火势可蔓延的性质，而这一性质进入对行动的说明，那么就有一处，既是最初点着的地方，又是说明这一行动时要计及火势可从那里蔓延的地方。

~~~text
∀(A, X : 𝒰) (arson : A → Prop) (ignites, includesSpread : A → X → Prop) (wood, capableOfSpreading : X → Prop) . (∀(a : A) . arson(a) ⟶ (∃(x : X) . wood(x) ∧ ignites(a,x))) ⟶ (∀(x : X) . wood(x) ⟶ capableOfSpreading(x)) ⟶ (∀(a : A) (x : X) . arson(a) ⟶ ignites(a,x) ⟶ capableOfSpreading(x) ⟶ includesSpread(a,x)) ⟶ ∀(a : A) . arson(a) ⟶ (∃(x : X) . ignites(a,x) ∧ includesSpread(a,x))
~~~

**范围**　第 119 节附释先说只触到一小点木头，接着把这一点的普遍性质带进行动的规定。这是他从一个陈述转到给所为以普遍谓词的判断时所举的事例。实际烧到哪里另看后果。

### 1251

推论　[`injuryToLifeInTheOrgan`](../../PhilosophyLean/HegelSpiritRight.lean#L3253)

就杀人这一行动，若有所伤的器官，生命就在其器官中，且在这种行动中通过伤及器官而伤及在其中的生命，那么就能同指所伤的器官和所属的生命，二者所受的伤出自这同一行动。

~~~text
∀(A, X, L : 𝒰) (murder : A → Prop) (injures : A → X → Prop) (organOf, lifePresentIn : X → L → Prop) (injuresLife : A → L → Prop) . (∀(a : A) . murder(a) ⟶ (∃(x : X) (l : L) . injures(a,x) ∧ organOf(x,l))) ⟶ (∀(x : X) (l : L) . organOf(x,l) ⟶ lifePresentIn(x,l)) ⟶ (∀(a : A) (x : X) (l : L) . murder(a) ⟶ injures(a,x) ⟶ lifePresentIn(x,l) ⟶ injuresLife(a,l)) ⟶ ∀(a : A) . murder(a) ⟶ (∃(x : X) (l : L) . injures(a,x) ∧ organOf(x,l) ∧ injuresLife(a,l))
~~~

**范围**　第 119 节附释从木头转到活物，个别者在这里是器官，生命作为普遍者直接在其中。关于伤及生命的那一步仍限定在黑格尔所说的杀人行动中。

## 意图所含的知与行动者的思维能力

[§§119–120，初印本 116–118 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P120>)

> das Recht der Objektivität der Handlung

预定所为的一般方面是意图。意图的权利要求行动的一般性质已为行为人所知。就行动的客观性而言，又可把这种性质算作思维主体所知所欲的。附释由此说到可归责能力的减低和缺失。

### 1252

概念与条件　[`theGeneralQualityInTheAgentsWill`](../../PhilosophyLean/HegelSpiritRight.lean#L945)

若按行动的客观性的权利，行动的一般性质应算作作为思维主体行动的人所知所欲的，又若这样的性质已经在主观意志中，那么就这一主体的行动而言，同一一般性质既算作他所知所欲的，又已在他的意志中。

~~~text
∀(A, D, Q : 𝒰) (actsAsThinking : A → D → Prop) (quality : D → Q → Prop) (knownAndWilled, alreadyInWill : A → D → Q → Prop) . (∀(a : A) (d : D) (q : Q) . actsAsThinking(a,d) ⟶ quality(d,q) ⟶ knownAndWilled(a,d,q)) ⟶ (∀(a : A) (d : D) (q : Q) . knownAndWilled(a,d,q) ⟶ alreadyInWill(a,d,q)) ⟶ ∀(a : A) (d : D) . actsAsThinking(a,d) ⟶ ∀(q : Q) . quality(d,q) ⟶ knownAndWilled(a,d,q) ∧ alreadyInWill(a,d,q)
~~~

**范围**　第 119 节称预定所为的一般方面为意图。第 120 节把意图的权利和行动的客观性的权利连说。「作为思维者」是后者的条件。附释接着讨论儿童等情形下可归责能力的减低或缺失。

## 行动对主体的价值与意图的延伸

[§§121–123，初印本 118–119 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P122>)

> zum Mittel für eine weitere Absicht

具体目的使行动对我有了意义，行动最先呈现的内容也就成了手段。目的若是有限的，还可继续作下一意图的手段。第 123 节接着从主体的特殊需要说到福利。

### 1253

推论　[`finitePurposesAsMeans`](../../PhilosophyLean/HegelSpiritRight.lean#L3267)

若每个有限目的都能再成为一个有限目的的手段，则从给定的有限目的出发，任取一个有限步数，都可逐步把目的用作下一目的的手段，末项仍是有限目的。

~~~text
∀(P : 𝒰) (finiteEnd : P → Prop) (canServe : P → P → Prop) (p : P) . finiteEnd(p) ⟶ (∀(q : P) . finiteEnd(q) ⟶ (∃(r : P) . finiteEnd(r) ∧ canServe(q,r))) ⟶ ∀(n : ℕ) . ∃(f : ℕ → P) . f(0) = p ∧ finiteEnd(f(n)) ∧ (∀(i : ℕ) . i < n ⟶ canServe(f(i),f(i + 1)))
~~~

**范围**　第 122 节说目的只要有限，就可再降为进一步意图的手段，如此以至无穷。归纳按所给步数接长一段，其中没有给目的排高低。第 123 节再说这些目的的具体内容。

## 主体在所做的事中得到满足

[§124 及附释，初印本 119–121 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P124>)

> die subjektive Befriedigung des Individuums

黑格尔批评从行动带给人的满足倒推出行动的唯一用意就是寻求满足。实现本身有效的目的，做事者也会得到满足。附释把主体的这一权利同近代的主观自由联系起来。

### 1254

推论　[`satisfactionInAValidPurpose`](../../PhilosophyLean/HegelSpiritRight.lean#L3296)

若在实行自在自为有效的目的时，行动者也有自己的满足，那么只要他实行过这种目的，就不能说他实行的目的凡有自己的满足在内便都失去这种效力。

~~~text
∀(A, E : 𝒰) (valid : E → Prop) (executes, satisfiedIn : A → E → Prop) . (∀(a : A) (e : E) . executes(a,e) ⟶ valid(e) ⟶ satisfiedIn(a,e)) ⟶ ∀(a : A) . (∃(e : E) . executes(a,e) ∧ valid(e)) ⟶ ¬(∀(e : E) . executes(a,e) ⟶ satisfiedIn(a,e) ⟶ ¬valid(e))
~~~

**范围**　第 124 节明说，把客观目的和主观目的看成在意愿中互相排斥是空洞的。随后还批评从确有满足推到客观目的只是取得满足的手段。公式先处理前一判断。

## 关心他人福利的意图

[§§125–126，初印本 121–123 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P126>)

> eine Absicht meines Wohls sowie des Wohls anderer

第 125 节把他人的福利也纳入主体的目的。自己和他人的特殊利益之所以有权利，根基在于人是自由的。第 126 节据此限制以谋福利为由给不法行为作的辩解。

### 1255

推论　[`welfareAsAnIntention`](../../PhilosophyLean/HegelSpiritRight.lean#L3307)

若为自己或他人谋福利都算谋福利的意图，且这种意图不能使不法行为成为正当，那么对已经属于不法的行为，找不到一种为自己或他人谋福利的意图可据以证明它正当。

~~~text
∀(A, I : 𝒰) (intentionOf : I → A → Prop) (ownWelfare, othersWelfare, welfare : I → Prop) (wrong : A → Prop) (justifies : I → A → Prop) . (∀(i : I) . ownWelfare(i) ∨ othersWelfare(i) ⟶ welfare(i)) ⟶ (∀(a : A) (i : I) . wrong(a) ⟶ intentionOf(i,a) ⟶ welfare(i) ⟶ ¬justifies(i,a)) ⟶ ∀(a : A) . wrong(a) ⟶ ¬(∃(i : I) . intentionOf(i,a) ∧ (ownWelfare(i) ∨ othersWelfare(i)) ∧ justifies(i,a))
~~~

**范围**　第 125 节把他人的福利也列为主观性的目的。第 126 节把自己和他人一并写进限制，附释说明这里考察的是形式的法与特殊的福利。

## 紧急权与仍受承认的权利能力

[§§95、127，初印本 93–94、123 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P127>)

> die Rechtsfähigkeit des nur in diesem Eigentum Verletzten

生命陷于最后的危险时，同它冲突的是别人某一项合法财产。失去生命使一切权利都失去存在的可能。损及这一项所有权时，法本身和物主的权利能力仍受承认。这里所用的「权利能力」可回看第 95 节。

### 1256

推论　[`theClaimOfLifeInExtremeDanger`](../../PhilosophyLean/HegelSpiritRight.lean#L3321)

若生命在极端危险中面临的是全部权利的丧失，且在这种危险中，全部丧失与对他人一项财产的有限侵害相冲突时有紧急权，那么给出这样一项冲突，就有正是在这一冲突中可主张的紧急权。

~~~text
∀(L, P : 𝒰) (inExtremity, totalLoss : L → Prop) (propertyOfAnother, limitedInjury : P → Prop) (collision, rightOfNecessity : L → P → Prop) . (∀(l : L) . inExtremity(l) ⟶ totalLoss(l)) ⟶ (∀(l : L) (p : P) . inExtremity(l) ⟶ propertyOfAnother(p) ⟶ collision(l,p) ⟶ totalLoss(l) ⟶ limitedInjury(p) ⟶ rightOfNecessity(l,p)) ⟶ ∀(l : L) . inExtremity(l) ⟶ (∃(p : P) . propertyOfAnother(p) ∧ collision(l,p) ∧ limitedInjury(p)) ⟶ (∃(p : P) . collision(l,p) ∧ rightOfNecessity(l,p))
~~~

**范围**　第 127 节开头把自然意志的特殊利益总括为作为生命的个人定在，随即说到失去它意味着完全失去权利。后一个前提保留黑格尔在这项冲突中关于权利的判断。

### 1257

概念与条件　[`recognitionOfTheInjuredOwner`](../../PhilosophyLean/HegelSpiritRight.lean#L3335)

若在紧急权所说的情形中，受损物主的权利能力仍受承认，承认又排除在同一关系上否认这一能力，那么一有受损的物主，就有同一人财产受损而权利能力受到承认、没有遭到否认。

~~~text
∀(C, A : 𝒰) (necessity : C → Prop) (ownerInjured, capacityRecognized, capacityDenied : C → A → Prop) . (∀(c : C) (a : A) . necessity(c) ⟶ ownerInjured(c,a) ⟶ capacityRecognized(c,a)) ⟶ (∀(c : C) (a : A) . capacityRecognized(c,a) ⟶ ¬capacityDenied(c,a)) ⟶ ∀(c : C) . necessity(c) ⟶ (∃(a : A) . ownerInjured(c,a)) ⟶ (∃(a : A) . ownerInjured(c,a) ∧ capacityRecognized(c,a) ∧ ¬capacityDenied(c,a))
~~~

**范围**　第 127 节末明确说，受损只在这项财产，物主的权利能力仍受承认。把这一句同第 95 节关于犯罪的规定相参，可以就权利能力这一点说明受损范围。

## 债务人赖以维生的物品

[§127 附释，初印本 123–124 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P127>)

> Handwerkszeuge, Ackergeräte, Kleider

黑格尔把债务人的这项利益从紧急权引出。财产已属债权人，仍须给债务人留下维持生计所需的部分。原段提到手工工具、农具和衣物，还说到合乎身份的生计。

### 1258

推论　[`retainingTheMeansOfLivelihood`](../../PhilosophyLean/HegelSpiritRight.lean#L3349)

若债务人财产中被认为维持生计所需的东西要留给他，留下的东西便不收走，那么只要财产里有这一类东西，就不能把财产全部收走。

~~~text
∀(D, X : 𝒰) (inEstate, neededForLivelihood, leftToDebtor, collected : D → X → Prop) . (∀(d : D) (x : X) . inEstate(d,x) ⟶ neededForLivelihood(d,x) ⟶ leftToDebtor(d,x)) ⟶ (∀(d : D) (x : X) . leftToDebtor(d,x) ⟶ ¬collected(d,x)) ⟶ ∀(d : D) . (∃(x : X) . inEstate(d,x) ∧ neededForLivelihood(d,x)) ⟶ ¬(∀(x : X) . inEstate(d,x) ⟶ collected(d,x))
~~~

**范围**　第 127 节附释列手工业工具、农具、衣物，还把合乎其身份的生计算在内。哪些物件须留下来是这里所用的条件。证明只据保留这些东西推出不能全取。

## 个人的生命与法权的有限性

[§§106、127–128，初印本 105–106、123–124 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P128>)

> ohne daß es als Existenz der besonderen Person ist

第 106 节已把主观意志写成自由的定在。面临危难，抽象法尚未把这种定在作为特殊个人的存在包括进来，个人福利又缺少法的普遍性。第 128 节借此回看前面各自独立的规定。

### 1259

推论　[`theExistenceOfFreedomInThePerson`](../../PhilosophyLean/HegelSpiritRight.lean#L959)

若个人生命总括自然意志的特殊利益，主观性在这一总括的特殊性中又是自由的定在，那么就一个具有这样生命的特殊意志而言，这一生命既总括其利益，又是自由的定在。

~~~text
∀(S, L : 𝒰) (particularWill : S → Prop) (lifeOf, totalityOfInterests : L → S → Prop) (existenceOfFreedom : L → Prop) . (∀(l : L) (s : S) . lifeOf(l,s) ⟶ totalityOfInterests(l,s)) ⟶ (∀(l : L) (s : S) . particularWill(s) ⟶ totalityOfInterests(l,s) ⟶ existenceOfFreedom(l)) ⟶ ∀(s : S) . particularWill(s) ⟶ (∃(l : L) . lifeOf(l,s)) ⟶ (∃(l : L) . lifeOf(l,s) ∧ totalityOfInterests(l,s) ∧ existenceOfFreedom(l))
~~~

**范围**　第 128 节自己指回第 106 和第 127 节。紧急情形显出的特殊利益的整体，在这里也用来说明自由的定在。善与良心的规定接在这一步之后。

## 善中保存的法与福利

[§§128–130，初印本 124–126 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P129>)

> ihrem Wesen nach darin enthalten und erhalten

黑格尔将善称为意志的概念同特殊意志的统一。在这里，抽象法和福利都失去各自独立的地位，其中的实质内容仍被保存。第 130 节进一步将福利规定为按照自由的普遍福利。

### 1260

概念与条件　[`whatIsPreservedInTheGood`](../../PhilosophyLean/HegelSpiritRight.lean#L3366)

若善中包含法，也包含福利，那么只有福利而欠缺法，或者只有法而欠缺福利，都不成其为善。

~~~text
∀(G : 𝒰) (good, includesRight, includesWelfare : G → Prop) . (∀(g : G) . good(g) ⟶ includesRight(g)) ⟶ (∀(g : G) . good(g) ⟶ includesWelfare(g)) ⟶ ∀(g : G) . (includesWelfare(g) ∧ ¬includesRight(g)) ∨ (includesRight(g) ∧ ¬includesWelfare(g)) ⟶ ¬good(g)
~~~

**范围**　第 129 节说这些环节各自独立的地位被扬弃，同时其本质保留在善之中。第 130 节把两种欠缺一一说出，又将福利规定为按自由而普遍的福利。这里只写出两项必要条件。

## 善借主观意志取得现实

[§§129–131，初印本 125–126 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P131>)

> der subjektive Wille

主观意志应当以善为目的并使它完成。从善这方面看，正是经过这种主观意志，善才进入现实。第 131 节的最后一句把这两处说的意志联系起来。

### 1261

推论　[`theWillThroughWhichTheGoodIsActual`](../../PhilosophyLean/HegelSpiritRight.lean#L3379)

若善只经由主观意志才成为现实，而这样的意志应把善作为目的并使它完成，那么就现实的善而言，便有一个意志，善经它而实现，把善作为目的并完成它的要求也向它提出。

~~~text
∀(G, W : 𝒰) (actualGood : G → Prop) (mediatedBy : G → W → Prop) (subjective : W → Prop) (oughtToAimAt, oughtToAccomplish : W → G → Prop) . (∀(g : G) . actualGood(g) ⟶ (∃(w : W) . subjective(w) ∧ mediatedBy(g,w))) ⟶ (∀(g : G) (w : W) . subjective(w) ⟶ mediatedBy(g,w) ⟶ oughtToAimAt(w,g) ∧ oughtToAccomplish(w,g)) ⟶ ∀(g : G) . actualGood(g) ⟶ (∃(w : W) . mediatedBy(g,w) ∧ oughtToAimAt(w,g) ∧ oughtToAccomplish(w,g))
~~~

**范围**　第 131 节先从主观意志说它应当以善为目的并完成善，末句转从善说它借什么成为现实。式中实现所经的意志正是负有这一要求的意志。

## 认识善与司法归责所涉的知

[§132 及附释，初印本 126–129 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P132>)

> als gut eingesehen werde

第 132 节从主观意志应当认识到自己承认的东西是善的说起。附释回到第 117 节，辨明所知的对象。说到司法归责，黑格尔写的是对有约束力的现行法的熟悉，并提到法律的公布和共同习俗。

### 1262

概念与条件　[`knowledgeOfLawInJudicialImputation`](../../PhilosophyLean/HegelSpiritRight.lean#L3393)

若在司法归责时，知的权利涉及对适用于此事的现行法的了解，这里的了解取熟悉之义，那么只要有一项这样的法，所涉及的就有行为人对这项法的熟悉。

~~~text
∀(A, D, L : 𝒰) (judicial : A → D → Prop) (lawInForceFor : L → D → Prop) (knowledgeAtIssue, familiarityAtIssue : A → L → Prop) . (∀(a : A) (d : D) (l : L) . judicial(a,d) ⟶ lawInForceFor(l,d) ⟶ knowledgeAtIssue(a,l)) ⟶ (∀(a : A) (l : L) . knowledgeAtIssue(a,l) ⟶ familiarityAtIssue(a,l)) ⟶ ∀(a : A) (d : D) . judicial(a,d) ⟶ (∃(l : L) . lawInForceFor(l,d)) ⟶ (∃(l : L) . lawInForceFor(l,d) ∧ familiarityAtIssue(a,l))
~~~

**范围**　第 132 节附释先区别对善的认识和第 117 节就行动本身所说的知。转到司法归责，它说的是熟悉有约束力的现行法，随即说到法律的公布和共同习俗。式中限定所谈的知，未断言行为人事实上已熟悉法律。

## 行动需要的确定内容

[§§133–135，初印本 129–131 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P134>)

> was ist Pflicht

第 134 节明问「什么是义务」。行动需要具体内容和目的，义务的抽象规定还没有给出这些内容。起初能说的，是做合乎法的事并关心自己和他人的福利。第 135 节追溯这些规定的来源。

### 1263

推论　[`theDeterminatePurposeOfAnAct`](../../PhilosophyLean/HegelSpiritRight.lean#L3407)

若行动须有特殊内容，而抽象的义务本身还没有给出这种内容，那么对每一行动，其特殊内容都不能尽由义务这项抽象规定给出。

~~~text
∀(A, C : 𝒰) (action : A → Prop) (specificContent : A → C → Prop) (givenByDutyAlone : C → Prop) . (∀(a : A) . action(a) ⟶ (∃(c : C) . specificContent(a,c))) ⟶ (∀(a : A) (c : C) . action(a) ⟶ specificContent(a,c) ⟶ ¬givenByDutyAlone(c)) ⟶ ∀(a : A) . action(a) ⟶ ¬(∀(c : C) . specificContent(a,c) ⟶ givenByDutyAlone(c))
~~~

**范围**　第 134 节明问「什么是义务」。最先列出的规定是做合乎法的事，关心自己的福利与他人的福利。接到第 135 节首句，还须辨明这些规定从何而来。

## 盗窃与已经假定的财产规定

[§135 附释，初印本 130–132 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P135>)

> in der Bestimmung der Pflicht selbst

附释先肯定康德关于意志自律的思想，再以财产为例检讨如何从无矛盾这一形式取得确定的义务。盗窃之所以构成矛盾，黑格尔说，是因为已经把财产应当存在并受尊重当作前提。

### 1265

推论　[`contradictionWithAPresupposedContent`](../../PhilosophyLean/HegelSpiritRight.lean#L974)

若盗窃违反应当尊重财产的规定，而违反一项已经作为前提的原则就同它相矛盾，那么在应当尊重财产这一规定已作前提时，每一盗窃行为都有与之相矛盾的确定原则。

~~~text
∀(A, P : 𝒰) (theft : A → Prop) (respectForProperty : P) (violates, conflictsWith : A → P → Prop) (presupposed : P → Prop) . (∀(a : A) . theft(a) ⟶ violates(a,respectForProperty)) ⟶ (∀(a : A) (p : P) . presupposed(p) ⟶ violates(a,p) ⟶ conflictsWith(a,p)) ⟶ presupposed(respectForProperty) ⟶ ∀(a : A) . theft(a) ⟶ (∃(p : P) . presupposed(p) ∧ conflictsWith(a,p))
~~~

**范围**　第 135 节附释评论康德的公式。黑格尔说，先定下财产应当存在并且应受尊重，盗窃才同这个内容相矛盾。证明列出这一先行规定，重建的是黑格尔的这一步批评。

## 良心的确定原则与主观的确信

[§§136–139，初印本 132–135 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P137>)

> Das wahrhafte Gewissen

第 136 节从主体的自我确信说到良心作出规定和决断。下一节说真实的良心意欲自在自为的善，因而有确定的客观原则。把这份确信单独抽出来看，它也可能以自己的特殊性为原则。

### 1264

推论　[`conscienceAndDeterminatePrinciples`](../../PhilosophyLean/HegelSpiritRight.lean#L3419)

若真实的良心具有确定的原则，其确定原则又是客观规定，那么没有任何这样的客观原则时，就不具备真实良心的条件。

~~~text
∀(S, P : 𝒰) (trueConscience : S → Prop) (fixedPrincipleOf : P → S → Prop) (objective : P → Prop) . (∀(s : S) . trueConscience(s) ⟶ (∃(p : P) . fixedPrincipleOf(p,s))) ⟶ (∀(s : S) (p : P) . trueConscience(s) ⟶ fixedPrincipleOf(p,s) ⟶ objective(p)) ⟶ ∀(s : S) . ¬(∃(p : P) . fixedPrincipleOf(p,s) ∧ objective(p)) ⟶ ¬trueConscience(s)
~~~

**范围**　第 136 节从自我确信说到作规定和决定的良心。第 137 节以意欲自在自为的善的心志说明真实的良心。客观原则和义务的体系如何同主观的知结合，黑格尔留到伦理生活再说。

## 明知所行属恶又在他人面前装作是善

[§§140 及附释 a–b，初印本 137–140 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P140>)

> Heuchelei

附释 a 列出知道普遍规定、意欲相反的特殊内容、把二者放在一起比较。这样主体自己知道其所欲为恶。b 再加上对他人的伪饰。黑格尔把这后一种情形叫作伪善。

### 1266

概念与条件　[`badConscienceAndTheAppearanceOfGoodness`](../../PhilosophyLean/HegelSpiritRight.lean#L3432)

若知道普遍规定、意欲与之相违的特殊内容并比较二者合起来刻画坏良心，怀着坏良心又向别人把这件事说成善合起来刻画伪善，那么伪善恰好包含这三项及向别人作此伪饰。

~~~text
∀(A, D : 𝒰) (knowsTheUniversal, willsWhatOpposesIt, compares, badConscience, presentsAsGoodToOthers, hypocrisy : A → D → Prop) . (∀(a : A) (d : D) . badConscience(a,d) ↔ knowsTheUniversal(a,d) ∧ willsWhatOpposesIt(a,d) ∧ compares(a,d)) ⟶ (∀(a : A) (d : D) . hypocrisy(a,d) ↔ badConscience(a,d) ∧ presentsAsGoodToOthers(a,d)) ⟶ ∀(a : A) (d : D) . hypocrisy(a,d) ↔ (knowsTheUniversal(a,d) ∧ willsWhatOpposesIt(a,d) ∧ compares(a,d)) ∧ presentsAsGoodToOthers(a,d)
~~~

**范围**　第 140 节附释 a 以比较说明主体怎样自己知道所欲为恶，b 另加对别人的虚假表现。这里把本段列举的规定合读为刻画这两种行为的充要条件，最后一项包含伪饰的意思。

## 或然论中的理由与主体的决断

[§140 附释 c，初印本 140–141 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#A490>)

> irgendeinen guten Grund

据黑格尔转述，只要能为行动找到一个好理由，便可安心去做。他写到同时知道有别的理由与之相反，接着说从这些理由中选取某一个作决定性的根据，已经包含主体自己的决断。

### 1267

推论　[`aGroundInTheAccountOfProbabilism`](../../PhilosophyLean/HegelSpiritRight.lean#L3446)

按黑格尔转述的或然论，能找到一个支持行动的好理由就可说行动获准、良心得安。那么，即使同时知道一项与之相左的理由，按此说仍可获准、安心，那些相左的理由也仍为主体所知。

~~~text
∀(A, G : 𝒰) (available, inFavour : A → G → Prop) (atOdds : G → G → Prop) (permitted, conscienceAtRest : A → Prop) . (∀(a : A) . (∃(g : G) . available(a,g) ∧ inFavour(a,g)) ⟶ permitted(a) ∧ conscienceAtRest(a)) ⟶ ∀(a : A) . (∃(g, h : G) . available(a,g) ∧ inFavour(a,g) ∧ available(a,h) ∧ atOdds(g,h)) ⟶ permitted(a) ∧ conscienceAtRest(a) ∧ (∃(g, h : G) . available(a,g) ∧ available(a,h) ∧ atOdds(g,h))
~~~

**范围**　第 140 节附释 c 举的是知道神学家意见有异，仍能援引其中一位。第一项前提是黑格尔正要考察的主张。下页他才说到，取某一理由作决定性根据已有主体的选择在内。

**相关校读证明**　[GPR.securityOnAProbableGround](../companion/GPR.md#s4) · [GPR.whatIsGivenOutAsDecisive](../companion/GPR.md#s5) · [GPR.Grounds.aGoodGround](../companion/GPR.md#s15) · [GPR.Grounds.opposedGrounds](../companion/GPR.md#s16) · [GPR.Grounds.requirementOfAGround](../companion/GPR.md#s17)

## 用肯定的意图说明整个行动

[§140 附释 d，初印本 141–145 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#A490>)

> der Zweck heiligt die Mittel

黑格尔用偷窃去救济穷人说明这种辩解怎样进行。先从行动中抽出可取的一面，称它为自己的意图，再据此把整个行动说成善。随后他检讨目的给手段以价值这句话能用于什么地方。

### 1268

推论　[`stealingToGiveToThePoor`](../../PhilosophyLean/HegelSpiritRight.lean#L3460)

若济贫之意算作肯定的意图，有这样的意图就能把行动说成善，那么有为济贫而偷盗之事，就有一件偷盗被说成了善行。

~~~text
∀(A : 𝒰) (steals, intendsAlms, positiveIntention, countedAsGood : A → Prop) . (∀(a : A) . intendsAlms(a) ⟶ positiveIntention(a)) ⟶ (∀(a : A) . positiveIntention(a) ⟶ countedAsGood(a)) ⟶ (∃(a : A) . steals(a) ∧ intendsAlms(a)) ⟶ (∃(a : A) . steals(a) ∧ countedAsGood(a))
~~~

**范围**　第 140 节附释 d 明举为济贫而偷盗。把行动的一项肯定内容当作自己的意图，进而就据此规定整个行动为善，正是黑格尔在这里批评的推论。

### 1269

推论　[`aCrimeAsAMeans`](../../PhilosophyLean/HegelSpiritRight.lean#L3473)

若纯为手段者只从目的取得价值，犯罪则已有自身确定的性质、不会只从使用它的目的取得价值，那么一旦有犯罪被用来达到某一目的，就不能把用来达到该目的的一切都归入纯为手段的范围。

~~~text
∀(A, E : 𝒰) (crime : A → Prop) (usedFor, mereMeansTo, hasItsValueOnlyFrom : A → E → Prop) . (∀(a : A) (e : E) . mereMeansTo(a,e) ⟶ hasItsValueOnlyFrom(a,e)) ⟶ (∀(a : A) (e : E) . crime(a) ⟶ ¬hasItsValueOnlyFrom(a,e)) ⟶ ∀(e : E) . (∃(a : A) . crime(a) ∧ usedFor(a,e)) ⟶ ¬(∀(a : A) . usedFor(a,e) ⟶ mereMeansTo(a,e))
~~~

**范围**　第 140 节附释 d 先说明何时手段的价值系于目的，再说有所侵犯的犯罪已经具有确定的客观界限。第二个前提是据这句对「纯为手段」所作的限制。

## 以确信为根据的两个推论

[§140 附释 e，初印本 145–149 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P140>)

> Überzeugung

附释先从确信可能出错追溯衡量这项确信的法则。末尾再将同一原则用于别人对我的行为所作的判断。旁人也可以诉诸自己的确信，把我的行为当作犯罪来处置。

### 1270

推论　[`lawAndThePossibilityOfError`](../../PhilosophyLean/HegelSpiritRight.lean#L3485)

若承认一项确信可能有误就预设一项本身有效、可据以衡量这项确信的法则，那么只要承认有出错的可能，就不能对一切用作尺度的法则都否认这种效力。

~~~text
∀(C, L : 𝒰) (canErr : C → Prop) (standardFor : L → C → Prop) (independent : L → Prop) . (∀(c : C) . canErr(c) ⟶ (∃(l : L) . standardFor(l,c) ∧ independent(l))) ⟶ (∃(c : C) . canErr(c)) ⟶ ¬(∀(l : L) (c : C) . standardFor(l,c) ⟶ ¬independent(l))
~~~

**范围**　第 140 节附释 e 从承认可能犯错说到已经预设的法则。接着黑格尔说，若法则全凭我将它纳入自己的确信才有约束力，它作衡量行动的尺度又会落空。

### 1271

推论　[`applyingTheAppealToConvictionToOthers`](../../PhilosophyLean/HegelSpiritRight.lean#L3498)

若凭自己的确信把一项行为当作犯罪来对待就有正当根据，那么旁人也这样凭确信把我的行动当作犯罪来对待时，照这条原则，旁人的这种做法也有正当根据。

~~~text
∀(A, D : 𝒰) (actOf : D → A → Prop) (convincedOfCrime, treatsAsCrime, justifiedInTreatment : A → D → Prop) . (∀(i : A) (d : D) . convincedOfCrime(i,d) ⟶ treatsAsCrime(i,d) ⟶ justifiedInTreatment(i,d)) ⟶ ∀(a : A) (d : D) . actOf(d,a) ⟶ (∃(b : A) . b ≠ a ∧ convincedOfCrime(b,d) ∧ treatsAsCrime(b,d)) ⟶ (∃(b : A) . b ≠ a ∧ actOf(d,a) ∧ treatsAsCrime(b,d) ∧ justifiedInTreatment(b,d))
~~~

**范围**　第 140 节附释 e 末把所论原则用回旁人对我行动所采取的态度。同一行动在式中始终是我的行动。黑格尔随后说，在这种关系里，正义在我面前就只显得是旁人的确信和外在强力。

## 第 140 节末的反讽

[§140 附释 f，初印本 149–153 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P140>)

> Ironie

附释 f 开头讲苏格拉底同别人谈话时的反讽。到下文黑格尔写一种对自己的欣赏，主体明知法律，却自以为随时能站在法律之上，也能把已经作出的决定再换掉。

### 1272

概念与条件　[`knowingTheLawAndHoldingItAtADistance`](../../PhilosophyLean/HegelSpiritRight.lean#L3512)

若这里说的反讽主体知道法律，又自以为就已作的决定仍可另作决定，那么给出他已经作出的决定，就有他所知的这项法律、对此作出的决定以及他自以为还能作出的另一决定。

~~~text
∀(S, L, D : 𝒰) (ironicStance, knowsLaw : S → L → Prop) (decides : S → L → D → Prop) (takesItselfFreeToDecide : S → L → D → Prop) . (∀(s : S) (l : L) . ironicStance(s,l) ⟶ knowsLaw(s,l)) ⟶ (∀(s : S) (l : L) (d : D) . ironicStance(s,l) ⟶ decides(s,l,d) ⟶ (∃(e : D) . d ≠ e ∧ takesItselfFreeToDecide(s,l,e))) ⟶ ∀(s : S) (l : L) . ironicStance(s,l) ⟶ (∃(d : D) . decides(s,l,d)) ⟶ knowsLaw(s,l) ∧ (∃(d, e : D) . decides(s,l,d) ∧ d ≠ e ∧ takesItselfFreeToDecide(s,l,e))
~~~

**范围**　附释 f 开头专门解释黑格尔所理解的苏格拉底谈话中的反讽。到第 152 页他写的是主体自赏于凌驾法律的地位。式中只取后面这层意思里主体对自己能另作决定的理解。

## 善和良心各自所要求的规定

[§141 及附释，初印本 153–155 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P141>)

> das substantielle Allgemeine der Freiheit

抽象的善要求内容及规定内容的原则。良心能够作出规定，又要求这些规定本身有普遍性和客观性。第 141 节把善和主观意志的具体同一称为伦理生活。

### 1273

概念与条件　[`determinationsOfTheGoodAndOfConscience`](../../PhilosophyLean/HegelSpiritRight.lean#L3528)

若善所要求的规定须出自善本身，良心的规定要满足普遍性和客观性的要求，那么给出同时满足两方面要求的规定，就有一项出自善本身又普遍有效且客观的规定。

~~~text
∀(D : 𝒰) (determinationOfGood, fromTheGoodItself, determinationOfConscience, universallyValid, objective : D → Prop) . (∀(d : D) . determinationOfGood(d) ⟶ fromTheGoodItself(d)) ⟶ (∀(d : D) . determinationOfConscience(d) ⟶ universallyValid(d) ∧ objective(d)) ⟶ (∃(d : D) . determinationOfGood(d) ∧ determinationOfConscience(d)) ⟶ (∃(d : D) . fromTheGoodItself(d) ∧ universallyValid(d) ∧ objective(d))
~~~

**范围**　第 141 节先交代两边各自所要求的规定，继而把善和主观意志的具体同一称为伦理生活。式中把确有共同规定另列为前提。过渡本身怎样成立，附释指向逻辑学。

## 活的善与自我意识的活动

[§§142–143，初印本 156 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P142>)

> als das lebendige Gute

善在自我意识中有了知和意愿，并经由自我意识的行动成为现实。对这个自我意识来说，它在其中生活的伦理存在又是它的根据和推动它的目的。这是第 142 节同一句话写下的关联。

### 1274

概念与条件　[`theLivingGoodInSelfConsciousness`](../../PhilosophyLean/HegelSpiritRight.lean#L3541)

若活的善在活动着的自我意识中得到知和意欲，又经由这一自我意识的行动取得现实，那么就有同一个自我意识知它、意欲它并实行它。

~~~text
∀(G, S : 𝒰) (livingGood : G → Prop) (activeIn, knows, wills, realizes : S → G → Prop) . (∀(g : G) . livingGood(g) ⟶ (∃(s : S) . activeIn(s,g))) ⟶ (∀(s : S) (g : G) . activeIn(s,g) ⟶ knows(s,g) ∧ wills(s,g)) ⟶ (∀(s : S) (g : G) . activeIn(s,g) ⟶ realizes(s,g)) ⟶ ∀(g : G) . livingGood(g) ⟶ (∃(s : S) . knows(s,g) ∧ wills(s,g) ∧ realizes(s,g))
~~~

**范围**　第 142 节说「通过它的行动」时，dessen 指回前面的自我意识。量词让这里的行动和知、意欲都归于同一自我意识。

### 1275

概念与条件　[`ethicalBeingAsGroundAndEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L986)

若自我意识在其身处的伦理存在中有自己的根据，这一伦理存在又是推动它的目的，那么就有同一伦理存在既是它的根据又是推动它的目的。

~~~text
∀(S, E : 𝒰) (ethicalBeing : E → Prop) (livesIn, groundedIn, movedBy : S → E → Prop) . (∀(s : S) (e : E) . ethicalBeing(e) ⟶ livesIn(s,e) ⟶ groundedIn(s,e)) ⟶ (∀(s : S) (e : E) . ethicalBeing(e) ⟶ livesIn(s,e) ⟶ movedBy(s,e)) ⟶ ∀(s : S) . (∃(e : E) . ethicalBeing(e) ∧ livesIn(s,e)) ⟶ (∃(e : E) . ethicalBeing(e) ∧ groundedIn(s,e) ∧ movedBy(s,e))
~~~

**范围**　第 142 节后半把句子的主词换回自我意识，接着用同一伦理存在说明根据和目的。第 143 节从这种统一为人所知说起。

## 法律和制度中的伦理内容

[§§144–145，初印本 156–157 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P144>)

> Das objektive Sittliche

伦理实体把自身规定为有区别的内容，这些规定成为自身有效的法律和制度。第 145 节把它们叫作伦理力量，又把它们的现实存在放在由这些力量支配的个人生活中。

### 1276

推论　[`theDeterminateContentOfEthicalLife`](../../PhilosophyLean/HegelSpiritRight.lean#L3823)

若具体的伦理实体在自身中设定由概念规定的差别，这些差别使它有以法律和制度呈现的确定内容，那么就有一项由概念规定的确定内容在其中表现为法律或制度。

~~~text
∀(S, D : 𝒰) (concrete : S → Prop) (distinguishes, lawOrInstitution : S → D → Prop) (determinedByConcept, fixedContent : D → Prop) . (∀(s : S) . concrete(s) ⟶ (∃(d : D) . distinguishes(s,d) ∧ determinedByConcept(d))) ⟶ (∀(s : S) (d : D) . distinguishes(s,d) ⟶ determinedByConcept(d) ⟶ fixedContent(d) ∧ lawOrInstitution(s,d)) ⟶ ∀(s : S) . concrete(s) ⟶ (∃(d : D) . determinedByConcept(d) ∧ fixedContent(d) ∧ lawOrInstitution(s,d))
~~~

**范围**　第 144 节说的是由概念规定的差别。第 145 节把这些规定所成的体系叫作伦理性的合理性。公式的前提保留了这一规定的来源。

### 1277

概念与条件　[`ethicalPowersInTheLivesOfIndividuals`](../../PhilosophyLean/HegelSpiritRight.lean#L3836)

若伦理力量在其所支配的个人生活中有自己的表现和现实，那么一有它所支配的生活，就有一个人，生活受它支配，它又在这个人那里表现出来并取得现实。

~~~text
∀(E, I : 𝒰) (ethicalPower : E → Prop) (governs, appearsIn, actualIn : E → I → Prop) . (∀(e : E) (i : I) . ethicalPower(e) ⟶ governs(e,i) ⟶ appearsIn(e,i) ∧ actualIn(e,i)) ⟶ ∀(e : E) . ethicalPower(e) ⟶ (∃(i : I) . governs(e,i)) ⟶ (∃(i : I) . governs(e,i) ∧ appearsIn(e,i) ∧ actualIn(e,i))
~~~

**范围**　第 145 节称伦理力量为必然性范围内的环节。下半句说这些力量在个人那里获得表现形态和现实，所指仍是上半句谈到的那些个人。

## 个人在伦理规定中感到自己的本质

[§§146–147，初印本 157–158 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P147>)

> das Zeugnis des Geistes

法律和制度对个人有独立的存在。第 147 节接着描述个人怎样生活于其中。这些规定正是他感到自身所在的要素，这种直接的关系甚至比信任更为切近。

### 1278

概念与条件　[`theSubjectsOwnEthicalBeing`](../../PhilosophyLean/HegelSpiritRight.lean#L3848)

若主体所知的伦理规定对它有自立的地位，主体又以之为自己的本质，并因而在其中像在自身的要素中一样生活，那么这些向它自立的规定也正是它置身其中的要素。

~~~text
∀(S, D : 𝒰) (knownAsEthical, selfStandingFor, ownEssenceFor, atHomeIn : S → D → Prop) . (∀(s : S) (d : D) . knownAsEthical(s,d) ⟶ selfStandingFor(s,d) ∧ ownEssenceFor(s,d)) ⟶ (∀(s : S) (d : D) . knownAsEthical(s,d) ⟶ ownEssenceFor(s,d) ⟶ atHomeIn(s,d)) ⟶ ∀(s : S) (d : D) . knownAsEthical(s,d) ⟶ selfStandingFor(s,d) ∧ atHomeIn(s,d)
~~~

**范围**　第 147 节开头的代词承接第 146 节的伦理实体、法律和力量。黑格尔用主体在其中感到自己来说明这种关系，还说它比信任更直接。

## 从伦理关系展开义务

[§148 及附释，初印本 158–159 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P148>)

> Die ethische Pflichtenlehre

对个人来说，构成其生活的伦理规定就是义务。附释把义务论放在本篇接下去的展开中，说明各项必要关系如何生成，便能说明处在这些关系中的人的义务。

### 1279

推论　[`dutiesOfEthicalRelations`](../../PhilosophyLean/HegelSpiritRight.lean#L3861)

若个人所处的必要伦理关系给出对他具有实体性的规定，这样的规定又作为义务约束他的意志，那么从他所处的这种关系中得出的规定就对他有约束力。

~~~text
∀(I, R, D : 𝒰) (standsIn : I → R → Prop) (determines : R → D → Prop) (substantialFor, bindingDuty : I → D → Prop) . (∀(i : I) (r : R) (d : D) . standsIn(i,r) ⟶ determines(r,d) ⟶ substantialFor(i,d)) ⟶ (∀(i : I) (d : D) . substantialFor(i,d) ⟶ bindingDuty(i,d)) ⟶ ∀(i : I) (d : D) . (∃(r : R) . standsIn(i,r) ∧ determines(r,d)) ⟶ bindingDuty(i,d)
~~~

**范围**　第 148 节附释说明后文的写法。把必要的伦理关系依次展开，就可在每处省去「所以这项规定是人的义务」那句结语。第一个前提写出这样做所用的联系。

## 义务使人获得的自由

[§149，初印本 159–160 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P149>)

> Als Beschränkung kann die bindende Pflicht

同任意选择或自然冲动相比，义务表现为约束。依黑格尔的说明，这种约束使个人摆脱对单纯冲动的依赖，也使他脱离在抽象的应然中反复盘算的困境。

### 1280

推论　[`freedomInDuty`](../../PhilosophyLean/HegelSpiritRight.lean#L3874)

若履行义务使个人摆脱对单纯自然冲动的依赖和停留在无规定状态的主观性，并且个人在这项解放中实现实体性的自由，那么就有他所履行的这项义务，他在其中取得这种自由。

~~~text
∀(I, D : 𝒰) (actsInDuty, freedFromDependence, freedFromIndeterminacy, substantiveFreedom : I → D → Prop) . (∀(i : I) (d : D) . actsInDuty(i,d) ⟶ freedFromDependence(i,d) ∧ freedFromIndeterminacy(i,d)) ⟶ (∀(i : I) (d : D) . actsInDuty(i,d) ⟶ freedFromDependence(i,d) ⟶ freedFromIndeterminacy(i,d) ⟶ substantiveFreedom(i,d)) ⟶ ∀(i : I) . (∃(d : D) . actsInDuty(i,d)) ⟶ (∃(d : D) . actsInDuty(i,d) ∧ substantiveFreedom(i,d))
~~~

**范围**　第 149 节先说义务的约束在何种关系下显得是限制。谈到从什么中解放出来时，还提到反复思量应当做什么、可以做什么给人带来的压抑。这里取冲动的依赖和陷于无规定性两项。

## 德性、正直与个人所处的关系

[§150 及附释，初印本 160–162 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P150>)

> die Pflichten der Verhältnisse

伦理性表现在个人的自然性格上是德性。就个人符合自己所属关系中的义务而言，黑格尔称之为正直。附释从一个已有秩序的共同体中的日常职分说明这一点。

### 1281

概念与条件　[`rectitudeInOnesRelations`](../../PhilosophyLean/HegelSpiritRight.lean#L3888)

若把正直理解为个人符合自己所属的各项关系中的义务，那么逐一就这些关系看他是否符合其中的义务，等于逐一就凡在他所属的某项关系中出现的义务看他是否符合。

~~~text
∀(I, R, D : 𝒰) (belongs : I → R → Prop) (dutyOf : R → D → Prop) (meets : I → D → Prop) (rectitude : I → Prop) . (∀(i : I) . rectitude(i) ↔ (∀(r : R) (d : D) . belongs(i,r) ⟶ dutyOf(r,d) ⟶ meets(i,d))) ⟶ ∀(i : I) . rectitude(i) ↔ (∀(d : D) . (∃(r : R) . belongs(i,r) ∧ dutyOf(r,d)) ⟶ meets(i,d))
~~~

**范围**　第 150 节用 Rechtschaffenheit 称这种单纯的符合。两种写法都限于这个人所属的关系。附释接着把非常情形和关系的实际冲突列入德性的讨论。

## 共同的做法在习惯中成为第二天性

[§151，初印本 162 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P151>)

> als eine zweite Natur

第 151 节把风俗说成个人共同的行动方式。在习惯中，这种做法代替最初单纯自然的意志，成为个人日常生活的第二天性。

### 1282

推论　[`customAndSecondNature`](../../PhilosophyLean/HegelSpiritRight.lean#L3905)

若伦理性作为共同的行动方式表现为习俗，而对这种习俗养成的习惯成为第二天性，那么个人一旦习惯于这样的行动方式，就有同一做法既是习俗又已成为他的第二天性。

~~~text
∀(I, M : 𝒰) (ethical, commonWayOfActing, custom : M → Prop) (habitualFor, secondNatureFor : M → I → Prop) . (∀(m : M) . ethical(m) ⟶ commonWayOfActing(m) ⟶ custom(m)) ⟶ (∀(m : M) (i : I) . custom(m) ⟶ habitualFor(m,i) ⟶ secondNatureFor(m,i)) ⟶ ∀(i : I) . (∃(m : M) . ethical(m) ∧ commonWayOfActing(m) ∧ habitualFor(m,i)) ⟶ (∃(m : M) . custom(m) ∧ secondNatureFor(m,i))
~~~

**范围**　第 151 节先说共同的行动方式即 Sitte，再说对它的习惯即 Gewohnheit，作为第二天性取代最初单纯自然的意志。养成习惯这一步在式中另列。

## 个人目的怎样获得持久的根据

[§152，初印本 162–163 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P152>)

> Die sittliche Substantialität

个人在普遍者中找到自己持久的利益和目的。原先仿佛只属于个人的特殊目的也在其中有了可以维持下去的根据。第 153 节再说个人主观自由的权利如何实现。

### 1283

推论　[`theEndsOfEthicalCharacter`](../../PhilosophyLean/HegelSpiritRight.lean#L3919)

若有伦理品格的主体知道推动它的目的是普遍者，自己的特殊目的都以它为持存的根据，那么任取这个主体的两项特殊目的，都可指出它知道为推动自己的目的的同一普遍者，二者的持存都以它为据。

~~~text
∀(S, P, U : 𝒰) (ethicalCharacter : S → Prop) (particularEnd : S → P → Prop) (knowsAsMovingEnd : S → U → Prop) (grounded : P → U → Prop) . (∀(s : S) . ethicalCharacter(s) ⟶ (∃(u : U) . knowsAsMovingEnd(s,u) ∧ (∀(p : P) . particularEnd(s,p) ⟶ grounded(p,u)))) ⟶ ∀(s : S) . ethicalCharacter(s) ⟶ ∀(p, q : P) . particularEnd(s,p) ⟶ particularEnd(s,q) ⟶ (∃(u : U) . knowsAsMovingEnd(s,u) ∧ grounded(p,u) ∧ grounded(q,u))
~~~

**范围**　第 152 节说到一切特殊目的的持存。公式让同一普遍者先于各个特殊目的给出，借任取其中两项表明这一共同根据的范围。

## 作为公民的伦理教育

[§153 及附释，初印本 163 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P153>)

> zum Bürger eines Staats von guten Gesetzen

附释记下一位父亲请教儿子的教育。回答要他让儿子成为法律良好的国家的公民。黑格尔把这句话记在一位毕达哥拉斯学派的人名下，也注明另有归属。

### 1284

推论　[`citizenshipAndEthicalEducation`](../../PhilosophyLean/HegelSpiritRight.lean#L3932)

若成为法律良好之国家的公民使个人属于伦理的现实，属于这种现实又使个人就主观方面所享的自由权得到实现，那么照答语所说取得这种公民身份，个人的这项权利就得到实现。

~~~text
∀(I, S : 𝒰) (citizenOf : I → S → Prop) (goodLaws : S → Prop) (belongsToEthicalActuality, freedomFulfilled : I → Prop) . (∀(i : I) (s : S) . citizenOf(i,s) ⟶ goodLaws(s) ⟶ belongsToEthicalActuality(i)) ⟶ (∀(i : I) . belongsToEthicalActuality(i) ⟶ freedomFulfilled(i)) ⟶ ∀(i : I) . (∃(s : S) . citizenOf(i,s) ∧ goodLaws(s)) ⟶ freedomFulfilled(i)
~~~

**范围**　第 153 节附释转述一位父亲询问怎样教育儿子。黑格尔把答语记在一位毕达哥拉斯学派的人名下，特意补说也有归给别人的。第一项前提写出将答语和节文连读的解释。

## 伦理性就在个人的特殊生活中出现

[§§153–154，初印本 163 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P154>)

> die äußerlich erscheinende Weise

个人享有主观自由的权利，实际属于伦理生活时这项权利才得到实现。第 154 节说个人的特殊性也有其权利，给出的理由正是伦理性以这种方式显现在外。

### 1285

推论　[`individualityInEthicalSubstance`](../../PhilosophyLean/HegelSpiritRight.lean#L998)

若伦理性在其成员的特殊性中显现，因而包含成员对自身特殊性的权利，那么凡属于这种伦理现实的个人，就在他所属的伦理现实中有这项权利。

~~~text
∀(I, E : 𝒰) (belongsTo, appearsInParticularityOf, rightToParticularityIn : I → E → Prop) . (∀(i : I) (e : E) . belongsTo(i,e) ⟶ appearsInParticularityOf(i,e)) ⟶ (∀(i : I) (e : E) . belongsTo(i,e) ⟶ appearsInParticularityOf(i,e) ⟶ rightToParticularityIn(i,e)) ⟶ ∀(i : I) . (∃(e : E) . belongsTo(i,e)) ⟶ (∃(e : E) . belongsTo(i,e) ∧ rightToParticularityIn(i,e))
~~~

**范围**　第 153 节以属于伦理现实说明个人主观自由的实现。第 154 节接着说个人对自己的特殊性也有权利，所给的理由关乎伦理性本身的显现方式。

## 同一成员的权利与义务

[§155，初印本 164 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P155>)

> Pflicht und Recht in Eins

在抽象法中，我有权利，另一人相应负有义务。第 155 节写到伦理生活中的人，就其负有义务而言享有权利，就其享有权利而言负有义务。两句话的主语都指这个人。

### 1286

概念与条件　[`rightsAndDutiesInEthicalLife`](../../PhilosophyLean/HegelSpiritRight.lean#L3945)

若在伦理生活中个人有义务就有权利，有权利也就负义务，那么对同一成员而言，有某项权利与负某项义务互相蕴含。

~~~text
∀(I, R, D : 𝒰) (ethicalMember : I → Prop) (hasRight : I → R → Prop) (hasDuty : I → D → Prop) . (∀(i : I) (d : D) . ethicalMember(i) ⟶ hasDuty(i,d) ⟶ (∃(r : R) . hasRight(i,r))) ⟶ (∀(i : I) (r : R) . ethicalMember(i) ⟶ hasRight(i,r) ⟶ (∃(d : D) . hasDuty(i,d))) ⟶ ∀(i : I) . ethicalMember(i) ⟶ ((∃(r : R) . hasRight(i,r)) ↔ (∃(d : D) . hasDuty(i,d)))
~~~

**范围**　第 155 节在普遍意志和特殊意志的同一中说到义务和权利。两次「就……而言」都就同一人说。式中分别量化这人的权利和义务，具体有哪几项未定。

### 1287

概念与条件　[`theOtherPersonsDutyInAbstractRight`](../../PhilosophyLean/HegelSpiritRight.lean#L3962)

若在本节所回顾的抽象法中，对我享有的权利另有人负有相应义务，那么只要我享有一项这样的权利，就有另一人和我的一项权利，他正是对这一项负有义务。

~~~text
∀(I, R : 𝒰) (abstractRightOf, owesRespectFor : I → R → Prop) . (∀(i : I) (r : R) . abstractRightOf(i,r) ⟶ (∃(j : I) . j ≠ i ∧ owesRespectFor(j,r))) ⟶ ∀(i : I) . (∃(r : R) . abstractRightOf(i,r)) ⟶ (∃(j : I) (r : R) . j ≠ i ∧ abstractRightOf(i,r) ∧ owesRespectFor(j,r))
~~~

**范围**　本节中段说，在抽象法中我有权利，他人对它负有义务。式中把「对它」指回同一权利，同时保留承担者由我换成他人。

## 伦理生活展开为家庭、市民社会和国家

[§§156–157，初印本 164–165 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P157>)

> der unmittelbare oder natürliche sittliche Geist

作为精神，伦理理念要在自身的各环节中成为现实。家庭是直接的伦理统一。家庭的各成员取得独立性之后，需要、法制和共同利益又把独立的个人联系起来。第 157 节在这里列出市民社会的规定，随后转入国家。

### 1288

概念与条件　[`needsAndLegalRelationsInCivilSociety`](../../PhilosophyLean/HegelSpiritRight.lean#L3976)

若市民社会的成员是独立的个人，又经由需要和法制彼此结合，那么只要有一名成员，就有同一人既有这种独立性又在这两种关系中同他人结合。

~~~text
∀(S, I : 𝒰) (civilSociety : S → Prop) (memberOf, independent, joinedByNeeds, joinedByLaw : I → S → Prop) . (∀(s : S) (i : I) . civilSociety(s) ⟶ memberOf(i,s) ⟶ independent(i,s)) ⟶ (∀(s : S) (i : I) . civilSociety(s) ⟶ memberOf(i,s) ⟶ joinedByNeeds(i,s) ∧ joinedByLaw(i,s)) ⟶ ∀(s : S) . civilSociety(s) ⟶ (∃(i : I) . memberOf(i,s)) ⟶ (∃(i : I) . memberOf(i,s) ∧ independent(i,s) ∧ joinedByNeeds(i,s) ∧ joinedByLaw(i,s))
~~~

**范围**　第 156 节提到家庭和民族的现实精神。第 157 节列出家庭、市民社会和国家的展开。这里取其中市民社会一项。原文还写了照顾特殊利益和共同利益的外在秩序。

## 家庭成员的权利怎样成为可以单独主张的请求

[§§158–160，初印本 166–167 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P159>)

> auf dem Grund der Familieneinheit

第 158 节把爱说成精神对自己统一的感受。成员的权利首先就在共同生活本身。家庭开始解体，原先包含在这种生活中的抚养、教育和财产才显出可以由个别成员主张的一面。

### 1289

概念与条件　[`theOutwardClaimOfASeparatingMember`](../../PhilosophyLean/HegelSpiritRight.lean#L3994)

若成员因家庭统一而有的权利，须在家庭走向解体、成员成为独立人格且所涉为外在方面时才取得单独请求的形式，那么一有这样的请求，家庭便已走向解体，该成员已独立，并有一项及于外在方面的家庭权利。

~~~text
∀(F, I, R : 𝒰) (familyRight, separateClaim : I → F → R → Prop) (enteringDissolution : F → Prop) (independentPerson : I → F → Prop) (outward : R → Prop) . (∀(i : I) (f : F) (r : R) . familyRight(i,f,r) ⟶ separateClaim(i,f,r) ⟶ enteringDissolution(f) ∧ independentPerson(i,f) ∧ outward(r)) ⟶ ∀(i : I) (f : F) . (∃(r : R) . familyRight(i,f,r) ∧ separateClaim(i,f,r)) ⟶ enteringDissolution(f) ∧ independentPerson(i,f) ∧ (∃(r : R) . familyRight(i,f,r) ∧ outward(r))
~~~

**范围**　第 158 节从爱这种被感受到的统一说成员在其中的生活。第 159 节列家产、赡养、教育费用等可单独取得的方面。「走向解体」并不要求分家已经完成。

## 婚姻的同意与共同生活的目的

[§§161–163，初印本 168–170 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P162>)

> die freie Einwilligung

第 162 节说到两人的情感和父母的安排，继而把双方自由同意成为一个人格规定为婚姻的客观起点。下一节把对这种统一的自觉写成双方的实体性目的。

### 1290

概念与条件　[`theContentOfConsentInMarriage`](../../PhilosophyLean/HegelSpiritRight.lean#L4010)

就此处所说的伦理婚姻而言，设配偶自由同意共同构成一个人格，以这一统一为实体性的目的，而以此为目的又包含生活的共同性。那么在这种婚姻中，有配偶就有既同意这一统一又共同生活的配偶。

~~~text
∀(M, I : 𝒰) (marriage : M → Prop) (spouse, consentsFreelyToUnity, treatsUnityAsEnd, sharesLife : I → M → Prop) . (∀(m : M) (i : I) . marriage(m) ⟶ spouse(i,m) ⟶ consentsFreelyToUnity(i,m) ∧ treatsUnityAsEnd(i,m)) ⟶ (∀(m : M) (i : I) . spouse(i,m) ⟶ treatsUnityAsEnd(i,m) ⟶ sharesLife(i,m)) ⟶ ∀(m : M) . marriage(m) ⟶ (∃(i : I) . spouse(i,m)) ⟶ (∃(i : I) . spouse(i,m) ∧ consentsFreelyToUnity(i,m) ∧ sharesLife(i,m))
~~~

**范围**　第 161 节从自然的生命关系说到自觉的爱。第 162 节说明同意的内容。第 163 节把对这一统一作为目的的自觉展开为爱、信任和整个个人生活的共同性。

## 婚礼中以语言完成的事

[§164，初印本 170–171 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P164>)

> die feierliche Erklärung der Einwilligung

这里黑格尔明引第 79 节约定的表示。婚礼中双方庄严地表示同意，家庭和共同体承认并确认他们的结合。黑格尔把语言这一符号的作用写入婚姻的实际缔结。

### 1291

推论　[`theDeclarationInTheMarriageCeremony`](../../PhilosophyLean/HegelSpiritRight.lean#L4025)

若婚姻在伦理上的成立须以这场仪式为先，而仪式包括庄严声明同意及家庭和共同体的确认，那么成立的这桩婚姻有同一场仪式，其中具备声明和这两方面的确认。

~~~text
∀(M, C : 𝒰) (constituted : M → Prop) (priorCeremony, solemnDeclaration, confirmedByFamily, confirmedByCommunity : C → M → Prop) . (∀(m : M) . constituted(m) ⟶ (∃(c : C) . priorCeremony(c,m))) ⟶ (∀(c : C) (m : M) . priorCeremony(c,m) ⟶ solemnDeclaration(c,m) ∧ confirmedByFamily(c,m) ∧ confirmedByCommunity(c,m)) ⟶ ∀(m : M) . constituted(m) ⟶ (∃(c : C) . solemnDeclaration(c,m) ∧ confirmedByFamily(c,m) ∧ confirmedByCommunity(c,m))
~~~

**范围**　黑格尔引第 78、79 节说明以符号即语言所做成的事。婚姻的正式缔结就在声明及相应承认、确认之中。第 163 节附释已回指第 75 节，说明把婚姻比作契约所能说到的范围。

## 黑格尔对家庭职分的性别分派

[§§165–166 及附释，初印本 172–174 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P166>)

> die für sich seiende persönliche Selbständigkeit

黑格尔把国家、科学和面向外部的劳动分派给男子，把家庭规定为妇女的实体性使命。附释又把他在这里称为敬爱的伦理心境联系到索福克勒斯的《安提戈涅》，并指向《精神现象学》的两段论述。

### 1292

概念与条件　[`theWomanAndPietyInHegelsAccount`](../../PhilosophyLean/HegelSpiritRight.lean#L4039)

依黑格尔在此给妇女的规定，她在家庭中有其实体性的使命，随之有敬爱之心。若这里的敬爱是在该家庭中感受到伦理统一的心境，便是就同一家庭而说这种使命和这种心境。

~~~text
∀(I, F : 𝒰) (assignedToFamily, dispositionOfPiety, feelingOfEthicalUnity : I → F → Prop) . (∀(i : I) (f : F) . assignedToFamily(i,f) ⟶ dispositionOfPiety(i,f)) ⟶ (∀(i : I) (f : F) . dispositionOfPiety(i,f) ⟶ feelingOfEthicalUnity(i,f)) ⟶ ∀(i : I) . (∃(f : F) . assignedToFamily(i,f)) ⟶ (∃(f : F) . assignedToFamily(i,f) ∧ feelingOfEthicalUnity(i,f))
~~~

**范围**　第 166 节将国家、科学、外部世界的劳动等列入男子的生活，把家庭说成妇女的实体性规定。附释随即以这种敬爱读索福克勒斯的《安提戈涅》。式中各项都在转述黑格尔的分派。

## 由人格的委身论一夫一妻

[§167，初印本 174 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P167>)

> Die Ehe ist wesentlich Monogamie

在这一论证中，交付自身的是各自不可分割的人格。黑格尔从这种相互委身的性质说明婚姻的专一性，也将这种关系说成人格在对方那里取得它自身。

### 1293

推论　[`undividedDevotionOfThePerson`](../../PhilosophyLean/HegelSpiritRight.lean#L4051)

依第 167 节，婚姻要求双方将自己的人格不分割地交给对方。若这样的委身就作出委身者而言有排他性，便可推出，同一时刻与某人有这种关系的配偶是唯一的，无论在关系的哪一端提到此人。

~~~text
∀(I : 𝒰) (marriedTo, givesSelfUndividedlyTo : I → I → Prop) . (∀(i, j : I) . marriedTo(i,j) ⟶ givesSelfUndividedlyTo(i,j) ∧ givesSelfUndividedlyTo(j,i)) ⟶ (∀(i, j, k : I) . givesSelfUndividedlyTo(i,j) ⟶ givesSelfUndividedlyTo(i,k) ⟶ j = k) ⟶ ∀(i, j, k : I) . marriedTo(i,j) ⟶ (marriedTo(i,k) ∨ marriedTo(k,i)) ⟶ j = k
~~~

**范围**　原文把人格说成「排他的个别性」。第二项前提给这种说法一个明确读法，说明推出唯一性所需的排他性从何而来。式中固定时刻。

## 婚姻双方原有的独立性

[§168，初印本 174–175 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P168>)

> aus deren freier Hingebung die Ehe hervorgeht

婚姻的统一要由原先各自独立的人格自由委身而来。第 168 节据此排除已经因血亲而自然相属、彼此熟悉至每一个别方面的圈子。

### 1294

推论　[`theFamiliarCircleAndFreeDevotion`](../../PhilosophyLean/HegelSpiritRight.lean#L4063)

按黑格尔对彼此早已熟悉的近亲圈的描述，若其中一方在另一方面前还没有自己独立的人格，而婚姻作为自由行动要求双方各具这样的人格，那么在这一圈内，无论先说哪一方，婚姻都不能按这个意义成立。

~~~text
∀(I : 𝒰) (alreadyOneCircle, ownPersonBefore, marriageAsFreeAct : I → I → Prop) . (∀(i, j : I) . alreadyOneCircle(i,j) ⟶ ¬ownPersonBefore(i,j)) ⟶ (∀(i, j : I) . marriageAsFreeAct(i,j) ⟶ ownPersonBefore(i,j) ∧ ownPersonBefore(j,i)) ⟶ ∀(i, j : I) . alreadyOneCircle(i,j) ⟶ ¬marriageAsFreeAct(i,j) ∧ ¬marriageAsFreeAct(j,i)
~~~

**范围**　第 168 节说到自然上已经同一、对彼此的一切个别情形都已熟悉的圈子。把这一描述用在血亲身上，是黑格尔作的判断。文中没有划定亲等。

## 家庭作为持续存在的人格而需要家产

[§§169–170，初印本 175–176 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P170>)

> eines bleibenden und sicheren Besitzes

家庭须在外部世界中有自己的存在。家庭作为持续存在的普遍人格，需要一份稳定而有保障的财产。第 170 节由此把共同生活的需要和取得财产的活动联系起来。

### 1295

推论　[`theContinuingPersonAndItsMeans`](../../PhilosophyLean/HegelSpiritRight.lean#L4075)

若家庭是持续存在的人格，其实体性人格只有在家产中取得外在现实，而这里所说的家产指为共同生活保有的稳定财产，那么家庭一旦有了这样的外在现实，就有稳定供其共同生活之用的财产。

~~~text
∀(F, G : 𝒰) (family, continuingPerson : F → Prop) (externalRealityIn, estateOf, securedForCommonUse : F → G → Prop) . (∀(f : F) . family(f) ⟶ continuingPerson(f)) ⟶ (∀(f : F) (g : G) . continuingPerson(f) ⟶ externalRealityIn(f,g) ⟶ estateOf(f,g)) ⟶ (∀(f : F) (g : G) . estateOf(f,g) ⟶ securedForCommonUse(f,g)) ⟶ ∀(f : F) . family(f) ⟶ (∃(g : G) . externalRealityIn(f,g)) ⟶ (∃(g : G) . externalRealityIn(f,g) ∧ securedForCommonUse(f,g))
~~~

**范围**　第 169 节说的是家庭人格在何种财产中有其定在。第 170 节讲持久而有保障的占有之需要，以及取得财物如何成了对共同生活的操心。这里保留家庭已经具备这种条件的假设。

## 丈夫的管理处分与成员对家产的权利

[§171，初印本 176 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P171>)

> die Disposition und Verwaltung des Familienvermögens

黑格尔指定丈夫以家长身份代表家庭，主要由他负责对外谋生、照料需要和管理处分家产。家产为全家共有，每个成员对共同财产都有权利。本节末句说这种权利会同家长的处分发生冲突。

### 1297

推论　[`administrationOfTheCommonEstate`](../../PhilosophyLean/HegelSpiritRight.lean#L1012)

若家长是家庭成员，负责管理家产，且每名成员对共同财产都有权利而无个人所有权，那么家长管理这份财产，也作为成员对它有权利，却没有把这份家产据为个人所有的权利。

~~~text
∀(F, I, G : 𝒰) (head, member : I → F → Prop) (estate : F → G → Prop) (administers, rightInCommon, personalProperty : I → G → Prop) . (∀(i : I) (f : F) . head(i,f) ⟶ member(i,f)) ⟶ (∀(i : I) (f : F) (g : G) . head(i,f) ⟶ estate(f,g) ⟶ administers(i,g)) ⟶ (∀(i : I) (f : F) (g : G) . member(i,f) ⟶ estate(f,g) ⟶ rightInCommon(i,g) ∧ ¬personalProperty(i,g)) ⟶ ∀(i : I) (f : F) (g : G) . head(i,f) ⟶ estate(f,g) ⟶ administers(i,g) ∧ rightInCommon(i,g) ∧ ¬personalProperty(i,g)
~~~

**范围**　黑格尔在此说丈夫作为家长对外代表家庭，取得、处分和管理家产等事主要归他。随后关于共同财产的规定及于每一成员，末句又指出处分与成员权利有发生冲突的可能。

## 新家庭与原有家族

[§172，初印本 177 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P172>)

> Durch eine Ehe konstituiert sich eine neue Familie

婚姻建立起一个对原有家庭具有独立地位的家庭。血亲联系仍有其自然的根据，眼下共同生活的重心却已经移到新家庭。第 177 节再由子女成年接续这段论述。

### 1296

概念与条件　[`theNewFamilyAndTheHousesOfOrigin`](../../PhilosophyLean/HegelSpiritRight.lean#L4088)

若新成立的家庭独立于其所自出的各家，又与原来的家有血亲联系，那么只要有这样的原家，就有同一家，新家庭既独立于它又同它有血亲联系。

~~~text
∀(F, M : 𝒰) (foundedBy : F → M → Prop) (houseOfOrigin, independentOf, bloodTie : F → F → Prop) . (∀(f, h : F) (m : M) . foundedBy(f,m) ⟶ houseOfOrigin(h,f) ⟶ independentOf(f,h)) ⟶ (∀(f, h : F) . houseOfOrigin(h,f) ⟶ bloodTie(f,h)) ⟶ ∀(f : F) (m : M) . foundedBy(f,m) ⟶ (∃(h : F) . houseOfOrigin(h,f)) ⟶ (∃(h : F) . independentOf(f,h) ∧ bloodTie(f,h))
~~~

**范围**　第 172 节把同原家联系的根据称为自然血亲，把新家庭的根据称为伦理的爱。由此接着论个人的财产首先同他的婚姻有本质联系，同原有家族的联系较远。

## 夫妇在子女身上看见自己的统一

[§173，初印本 178 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P173>)

> In den Kindern wird die Einheit der Ehe

婚姻的统一作为心境存在于两个主体中。在子女身上，这种统一本身有了自己的存在。夫妇以它为爱的对象，在其中看见自己的爱。

### 1298

概念与条件　[`theUnityOfMarriageAsAnObjectOfLove`](../../PhilosophyLean/HegelSpiritRight.lean#L4101)

按黑格尔的说法，婚姻的统一在孩子身上取得存在，夫妇也就把孩子当作自己的统一来爱。依此，有孩子的夫妇便有一个孩子，婚姻的统一在他身上存在，他们也在他身上爱这一统一。

~~~text
∀(M, C, U : 𝒰) (childOf : C → M → Prop) (unity : M → U) (embodies : C → U → Prop) (lovedAsTheirUnity : M → C → Prop) . (∀(c : C) (m : M) . childOf(c,m) ⟶ embodies(c,unity(m))) ⟶ (∀(c : C) (m : M) . childOf(c,m) ⟶ embodies(c,unity(m)) ⟶ lovedAsTheirUnity(m,c)) ⟶ ∀(m : M) . (∃(c : C) . childOf(c,m)) ⟶ (∃(c : C) . childOf(c,m) ∧ embodies(c,unity(m)) ∧ lovedAsTheirUnity(m,c))
~~~

**范围**　原文先说婚姻的统一作为情意是内在的，在两个主体那里各自存在。现在统一本身成为他们的对象。式中把这一统一系于这段婚姻。本节后半另从自然方面论代代相生。

## 子女的养育与父母能要求的劳务

[§§171、174，初印本 176、178 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P174>)

> das Gemeinsame der Familiensorge

子女有权从家产得到抚养和教育。父母要求子女承担家务，依据是家庭共同的照料。这一根据同时规定了父母能要求哪些劳务。

### 1299

推论　[`aChildsClaimOnTheCommonEstate`](../../PhilosophyLean/HegelSpiritRight.lean#L4115)

若孩子是家庭成员，成员没有对共同家产的个人所有权，而孩子有从中得到抚养和教育的权利，那么家庭有共同财产时，这两项权利都及于同一家产，孩子也没有对它的个人所有权。

~~~text
∀(I, F, G : 𝒰) (child, member : I → F → Prop) (commonEstate : F → G → Prop) (entitledToSupport, entitledToEducation, individuallyOwns : I → G → Prop) . (∀(c : I) (f : F) . child(c,f) ⟶ member(c,f)) ⟶ (∀(i : I) (f : F) (g : G) . member(i,f) ⟶ commonEstate(f,g) ⟶ ¬individuallyOwns(i,g)) ⟶ (∀(c : I) (f : F) (g : G) . child(c,f) ⟶ commonEstate(f,g) ⟶ entitledToSupport(c,g) ∧ entitledToEducation(c,g)) ⟶ ∀(c : I) (f : F) . child(c,f) ⟶ (∃(g : G) . commonEstate(f,g)) ⟶ (∃(g : G) . commonEstate(f,g) ∧ entitledToSupport(c,g) ∧ entitledToEducation(c,g) ∧ ¬individuallyOwns(c,g))
~~~

**范围**　第 174 节用「从共同家产中」把这两项权利系于第 171 节所说的财产。这里说应得的抚养和教育，实际所得及费用多少还须另有材料。

### 1300

推论　[`theLimitOnChildrensServices`](../../PhilosophyLean/HegelSpiritRight.lean#L4131)

若父母就子女劳务所享的权利限于共同的家庭照料，那么对不属这种照料的劳务，家中没有哪名子女仅凭这一亲子关系就负有提供它的义务。

~~~text
∀(I, F, S : 𝒰) (childOf : I → F → Prop) (owedBy : S → I → F → Prop) (commonCare : S → F → Prop) . (∀(s : S) (i : I) (f : F) . childOf(i,f) ⟶ owedBy(s,i,f) ⟶ commonCare(s,f)) ⟶ ∀(s : S) (f : F) . ¬commonCare(s,f) ⟶ ¬(∃(i : I) . childOf(i,f) ∧ owedBy(s,i,f))
~~~

**范围**　第 174 节以家庭照料同时说明这项权利的根据和限度。随后说父母约束子女任性的权利以管教为目的，又说惩罚要使普遍者进入孩子的意识和意志。

## 从家中的爱与信任到能够独立生活

[§175 及附释，初印本 179–180 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P175>)

> Die Kinder sind an sich Freie

子女自在地自由，父母不能把他们当作物来占有。教育要让子女在爱、信任和服从中感受到伦理生活，又要使他们超出家庭的自然直接性，成为能离开家庭的独立人格。

### 1301

推论　[`childhoodAndTheEndOfEducation`](../../PhilosophyLean/HegelSpiritRight.lean#L4143)

若儿童自在地自由，因而不能被当作物来占有，而教育达到自由人格之目的就带来独立，并使孩子能够离家，那么孩子在童年已不能被当作物占有，教育达到所说的目的时也就能够离开家庭。

~~~text
∀(I : 𝒰) (child, freeInItself, ownedAsThing, educatedToFreedom, independent, ableToLeave : I → Prop) . (∀(i : I) . child(i) ⟶ freeInItself(i)) ⟶ (∀(i : I) . freeInItself(i) ⟶ ¬ownedAsThing(i)) ⟶ (∀(i : I) . educatedToFreedom(i) ⟶ independent(i)) ⟶ (∀(i : I) . independent(i) ⟶ ableToLeave(i)) ⟶ ∀(i : I) . child(i) ⟶ ¬ownedAsThing(i) ∧ (educatedToFreedom(i) ⟶ ableToLeave(i))
~~~

**范围**　本节说孩子的生命就是这种自由的直接定在。教育起初使伦理生活成为爱、信任、服从中的直接感受，继而使孩子获得独立。式中把第二项结论限定为离开的能力。

## 准许离婚时须查明的疏离

[§176，初印本 180 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P176>)

> eine dritte sittliche Autorität

婚姻的现实系于双方内在的心境。一旦心境和行为转为敌对，单靠实定的法权纽带也留不住婚姻。黑格尔在这里明说须有第三方伦理权威，交给它的工作包括辨别一时情绪和完全疏离。

### 1302

推论　[`findingOfCompleteEstrangement`](../../PhilosophyLean/HegelSpiritRight.lean#L4155)

若准予离婚须由第三方伦理权威查明完全疏离，查明的是完全疏离就排除了仅有一时情绪的情形，那么仅有一时情绪时不能据此准予离婚。

~~~text
∀(M, T : 𝒰) (mayDissolve : M → Prop) (temporaryOnly : M → Prop) (thirdEthicalParty : T → Prop) (establishesEstrangement : T → M → Prop) . (∀(m : M) . mayDissolve(m) ⟶ (∃(t : T) . thirdEthicalParty(t) ∧ establishesEstrangement(t,m))) ⟶ (∀(m : M) (t : T) . thirdEthicalParty(t) ⟶ establishesEstrangement(t,m) ⟶ ¬temporaryOnly(m)) ⟶ ∀(m : M) . temporaryOnly(m) ⟶ ¬mayDissolve(m)
~~~

**范围**　第 176 节原有「第三方伦理权威」一语，任务是区分一时的情绪与完全疏离，查明后者。式中用查明确指所言属实，原文未给观察期限。

## 成年、财产与另立家庭

[§§172、175、177，初印本 177、179–181 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P177>)

> als rechtliche Personen

孩子受教育而具备独立人格，在成年时得到法律上的承认。他们能够有自己的自由财产和创立自己的家庭。对这样成立的新家庭而言，最初的家庭退居出发点。

### 1303

概念与条件　[`majorityAndTheCapacityToFoundAFamily`](../../PhilosophyLean/HegelSpiritRight.lean#L4169)

设教育达到了自由人格的目的便能离家，这样长成的子女又在成年时被承认为法律人格，能够拥有自由财产和自立家庭。那么子女受教育达此目的时便有离家的能力，在被承认为成年时也取得上述法律地位和两项能力。

~~~text
∀(I : 𝒰) (raisedToFreedom, ableToLeave, majorityRecognized, legalPerson, capableOfProperty, capableOfFoundingFamily : I → Prop) . (∀(i : I) . raisedToFreedom(i) ⟶ ableToLeave(i)) ⟶ (∀(i : I) . raisedToFreedom(i) ⟶ majorityRecognized(i) ⟶ legalPerson(i) ∧ capableOfProperty(i) ∧ capableOfFoundingFamily(i)) ⟶ ∀(i : I) . raisedToFreedom(i) ⟶ ableToLeave(i) ∧ (majorityRecognized(i) ⟶ legalPerson(i) ∧ capableOfProperty(i) ∧ capableOfFoundingFamily(i))
~~~

**范围**　黑格尔在家庭的伦理解体下说到这种承认。说到自立家庭，原文给儿子的位置是家长，给女儿的位置是妻子。式中只取两者在本节都具有的能力，另列成年得到承认这一条件。

### 1304

推论　[`theFirstFamilyAsPointOfDeparture`](../../PhilosophyLean/HegelSpiritRight.lean#L1026)

若成年子女新立的家庭独立于其原来的家庭，子女在新家有了自己的实体性规定，最初的家庭则退居出发点，那么实际自立家庭后，原家是其出发点，另有一独立于原家的家庭是其实体性规定所在。

~~~text
∀(I, F : 𝒰) (firstFamily, foundsNew, substantialVocationIn, pointOfDeparture : I → F → Prop) (independentOf : F → F → Prop) . (∀(i : I) (f, g : F) . firstFamily(i,f) ⟶ foundsNew(i,g) ⟶ independentOf(g,f)) ⟶ (∀(i : I) (f, g : F) . firstFamily(i,f) ⟶ foundsNew(i,g) ⟶ substantialVocationIn(i,g) ∧ pointOfDeparture(i,f)) ⟶ ∀(i : I) (f : F) . firstFamily(i,f) ⟶ (∃(g : F) . foundsNew(i,g)) ⟶ pointOfDeparture(i,f) ∧ (∃(g : F) . independentOf(g,f) ∧ substantialVocationIn(i,g))
~~~

**范围**　第 172 节已说到新家的独立。第 177 节循子女成年再说一次。这里以新家已经成立为条件，原先的家庭退居最初的根据和出发点。

## 继承人进入原已共同的财产

[§178 及附释，初印本 181 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P178>)

> des an sich gemeinsamen Vermögens

父母死亡是家庭自然解体的情形。第 178 节把继承放回家庭财产原有的共同性中，又写到各家庭日益分立、亲属渐相疏远对继承的影响。

### 1305

推论　[`inheritanceOfAnEstateAlreadyCommon`](../../PhilosophyLean/HegelSpiritRight.lean#L4183)

按第 178 节，继承人进入的是本已共同的家产。若这种共同性排除了继承时财产无主，而按无主物取得又须该物确实无主，那么在这种继承中，谁也不能在该时刻按无主物先占来取得这份家产。

~~~text
∀(I, G : 𝒰) (entersByInheritance, alreadyCommonTo, takesAsOwnerless : I → G → Prop) (ownerless : G → Prop) . (∀(i : I) (g : G) . entersByInheritance(i,g) ⟶ alreadyCommonTo(i,g)) ⟶ (∀(i : I) (g : G) . alreadyCommonTo(i,g) ⟶ ¬ownerless(g)) ⟶ (∀(i : I) (g : G) . takesAsOwnerless(i,g) ⟶ ownerless(g)) ⟶ ∀(g : G) . (∃(i : I) . entersByInheritance(i,g)) ⟶ ¬(∃(j : I) . takesAsOwnerless(j,g))
~~~

**范围**　附释所论的说法是死亡使财产无主，亲属因通常在近旁而容易先占。黑格尔说这种说明忽略了家庭关系。第二项前提明写我们从共同性读出的含义。

## 在遗嘱中把亲友看作家庭

[§§178–179，初印本 181–182 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P179>)

> einen Kreis von Freunden

家庭分散以后，个人依照自己的意见和目的处分财产的余地增加。遗嘱可以把朋友和相识者组成的圈子看作自己的家庭，让这层关系在继承上产生后果。

### 1306

概念与条件　[`friendsNamedInAWill`](../../PhilosophyLean/HegelSpiritRight.lean#L4198)

若此处所说的遗嘱声明把某个亲友圈视同家庭并指定它继承，而这样的指定在遗嘱中作出了继承安排，那么被视同家庭的正是遗嘱为其安排继承的那个圈子。

~~~text
∀(I, C, T : 𝒰) (treatsAsFamily : I → C → Prop) (makesDeclaration, designates : T → I → C → Prop) (providesForSuccession : T → C → Prop) . (∀(t : T) (i : I) (c : C) . makesDeclaration(t,i,c) ⟶ treatsAsFamily(i,c) ∧ designates(t,i,c)) ⟶ (∀(t : T) (i : I) (c : C) . designates(t,i,c) ⟶ providesForSuccession(t,c)) ⟶ ∀(i : I) (c : C) . (∃(t : T) . makesDeclaration(t,i,c)) ⟶ treatsAsFamily(i,c) ∧ (∃(t : T) . designates(t,i,c) ∧ providesForSuccession(t,c))
~~~

**范围**　第 178 节已说到亲属疏远和家庭分立。第 179 节说可以在遗嘱里这样安排朋友、熟人等。附释特别留意，对遗嘱的期待还会影响这个圈子本身怎样结成。式中只说遗嘱如何安排。

## 自然继承人之间允许作的分别

[§180 及附释，初印本 182 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P180>)

> unter den natürlichen Erben

家庭成员要成为独立的法律人格。依黑格尔的论证，这使个人在家庭内部也有一定余地对继承人作不同安排。但这项余地很小，不能损害家庭的基本关系。

### 1307

推论　[`discretionWithinTheFamily`](../../PhilosophyLean/HegelSpiritRight.lean#L4213)

若自然继承人之间作分别只许可到不损害家庭基本关系的地步，那么有损于这一关系的分别一经出现，便有在此原则下不能允许的分别。

~~~text
∀(W, F : 𝒰) (distinguishesHeirs, admissible, impairsFamilyRelation : W → F → Prop) . (∀(w : W) (f : F) . distinguishesHeirs(w,f) ⟶ admissible(w,f) ⟶ ¬impairsFamilyRelation(w,f)) ⟶ ∀(f : F) . (∃(w : W) . distinguishesHeirs(w,f) ∧ impairsFamilyRelation(w,f)) ⟶ (∃(w : W) . distinguishesHeirs(w,f) ∧ ¬admissible(w,f))
~~~

**范围**　第 180 节回指第 177 节。家庭成员成为独立的法律人格，由此才有一定的裁量余地。这里把不损害家庭关系写成允许这类分别的必要条件。

## 为保存门第而排除子女继承

[§180 附释，初印本 184–185 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P180>)

> die Töchter zugunsten der Söhne

第 180 节附释说到由儿子继承而排除女儿，或由长子继承而排除其余子女。为延续门第作此安排，会损伤现实家庭成员的关系和财产的自由。这里黑格尔特地回指第 62、172、177 节。

### 1308

概念与条件　[`theHouseAndTheExistingFamily`](../../PhilosophyLean/HegelSpiritRight.lean#L4225)

依附释列举的两项判断，为维持门第而让儿子继承、排除女儿，或让长子继承、排除其余子女，凡属这两种安排中任一种，均损害财产自由。

~~~text
∀(W : 𝒰) (excludesDaughtersForSons, excludesOthersForEldest, preservesHouse, injuresFreedomOfProperty : W → Prop) . (∀(w : W) . preservesHouse(w) ⟶ excludesDaughtersForSons(w) ⟶ injuresFreedomOfProperty(w)) ⟶ (∀(w : W) . preservesHouse(w) ⟶ excludesOthersForEldest(w) ⟶ injuresFreedomOfProperty(w)) ⟶ ∀(w : W) . preservesHouse(w) ⟶ (excludesDaughtersForSons(w) ∨ excludesOthersForEldest(w)) ⟶ injuresFreedomOfProperty(w)
~~~

**范围**　附释在这里引第 62 节，又引第 172、177 节说明婚姻所建立的现实家庭，指出爱指向现实在场的个人。末句另把由政治地位引出的长子继承指往第 306 节。

## 各家作为独立的具体人格

[§§172、181，初印本 177、185–186 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P181>)

> in eine Vielheit von Familien

子女成为独立的人格，组成新的家庭。这种分化呈现为众多家庭相互外在地存在。第 181 节由此引出独立的个人怎样同普遍者发生关系。

### 1310

推论　[`theMultiplicityOfIndependentFamilies`](../../PhilosophyLean/HegelSpiritRight.lean#L4255)

在第 181 节所说由家庭分出的许多家庭中，若各家都作为独立的具体人格而存在，不同的这种人格相互外在，那么只要有不同的家庭，便有相互外在的两家。

~~~text
∀(F : 𝒰) (family, independentPerson : F → Prop) (externalTo : F → F → Prop) . (∀(f : F) . family(f) ⟶ independentPerson(f)) ⟶ (∀(f, g : F) . independentPerson(f) ⟶ independentPerson(g) ⟶ f ≠ g ⟶ externalTo(f,g)) ⟶ (∃(f, g : F) . family(f) ∧ family(g) ∧ f ≠ g) ⟶ (∃(f, g : F) . family(f) ∧ family(g) ∧ externalTo(f,g) ∧ externalTo(g,f))
~~~

**范围**　这里的复数从人格原则而来。本节继而写特殊性如何同仍在内的普遍性相关，把这个阶段说成伦理生活的现象世界，即市民社会。

## 各人谋生时形成的普遍依赖

[§§182–183，初印本 187–188 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P183>)

> ein System allseitiger Abhängigkeit

具体个人以满足自己的需要为目的，却只能通过别人及普遍的联系达到目的。第 183 节于是把个人的生活资料、福利和法权上的存在同所有其他人的生活、福利和权利联系起来。

### 1311

概念与条件　[`subsistenceWithinTheSystemOfDependence`](../../PhilosophyLean/HegelSpiritRight.lean#L4271)

若个人生计、福利和法权存在的保障有赖于它们同所有人的生计、福利和权利相联系，而这种联系包含他人的中介，那么有这种保障的个人既处在全体的联系中，又须经过他人的中介。

~~~text
∀(I : 𝒰) (securedInCivilSociety, boundUpWithAll, mediatedByOthers : I → Prop) . (∀(i : I) . securedInCivilSociety(i) ⟶ boundUpWithAll(i)) ⟶ (∀(i : I) . boundUpWithAll(i) ⟶ mediatedByOthers(i)) ⟶ ∀(i : I) . securedInCivilSociety(i) ⟶ boundUpWithAll(i) ∧ mediatedByOthers(i)
~~~

**范围**　第 182 节写具体个人把自己作为目的，经由他人和普遍性的形式获得满足。第 183 节把三项合说为在这种联系中才有现实和保障。这里的依赖指向这个体系。

## 需要的满足仍受偶然情势影响

[§§184–185，初印本 188 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P185>)

> die Befriedigung des notwendigen wie des zufälligen Bedürfnisses

特殊性可以不断扩张自己的享受，实现需要所凭的手段却受外部偶然条件制约。黑格尔特意写到，连必需的需要能否得到满足也受到这种制约。

### 1312

概念与条件　[`contingencyEvenOfNecessaryNeeds`](../../PhilosophyLean/HegelSpiritRight.lean#L4283)

若必需的需要能否得到满足也依赖外在偶然性，而这意味着有可能遇到它得不到满足的情形，那么一种需要即使是必需的，也没有在所有可能情形中都能得到满足的保证。

~~~text
∀(N, C : 𝒰) (necessaryNeed, dependentOnContingency : N → Prop) (possibleFor, satisfied : N → C → Prop) . (∀(n : N) . necessaryNeed(n) ⟶ dependentOnContingency(n)) ⟶ (∀(n : N) . dependentOnContingency(n) ⟶ (∃(c : C) . possibleFor(n,c) ∧ ¬satisfied(n,c))) ⟶ ∀(n : N) . necessaryNeed(n) ⟶ ¬(∀(c : C) . possibleFor(n,c) ⟶ satisfied(n,c))
~~~

**范围**　第 185 节把「偶然」用于需要的满足，也包括必需的需要。式中取可能得不到满足这一层意思。要说明哪些需要事实上未获满足，另须经验材料。

## 私人谋生过程中的教养

[§§186–187，初印本 190–191 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P187>)

> Privatpersonen, welche ihr eigenes Interesse zu ihrem Zwecke haben

各人追求自己的利益，起初把普遍的联系当作手段。要用得上这种手段，他们的知识、意愿和行动就须采取普遍的方式。第 187 节把这种形成过程称为教养。

### 1313

推论　[`theEducationOfPrivatePersons`](../../PhilosophyLean/HegelSpiritRight.lean#L4296)

若私人须把自己的知识、意愿和行动规定成普遍的方式，成为这一联系中的一环，才能达到自己的目的，且知识和意愿的这种形式普遍性就是这里所取的教养，那么目的实现时，便有这样的教养、成员关系和相应的行动。

~~~text
∀(I : 𝒰) (attainsInterest, memberOfChain, universalKnowing, universalWilling, universalActing, formallyEducated : I → Prop) . (∀(i : I) . attainsInterest(i) ⟶ memberOfChain(i) ∧ universalKnowing(i) ∧ universalWilling(i) ∧ universalActing(i)) ⟶ (∀(i : I) . universalKnowing(i) ⟶ universalWilling(i) ⟶ formallyEducated(i)) ⟶ ∀(i : I) . attainsInterest(i) ⟶ formallyEducated(i) ∧ memberOfChain(i) ∧ universalActing(i)
~~~

**范围**　第 187 节先说私人眼里普遍者是手段，接着说理念在这一过程中的利益。黑格尔明说，后一层并没有出现在市民社会成员作为这种成员的意识里。

## 满足需要的手段成为相对目的

[§§190–191，初印本 195–196 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P191>)

> relative Zwecke

人把一种需要分成许多较具体的需要。相应的手段也随之增多，取得和占有这些手段又成为个人追求的目的。第 191 节把这一过程称为精细化。

### 1315

概念与条件　[`meansThatBecomeFurtherNeeds`](../../PhilosophyLean/HegelSpiritRight.lean#L4322)

若满足已分化的需要的手段又成为相对目的和抽象需要，那么有这种手段时，就有一项东西，既是满足该需要的手段，自身也成了目的和需要。

~~~text
∀(N : 𝒰) (particularNeed, relativeEnd, abstractNeed : N → Prop) (meansFor : N → N → Prop) . (∀(n, m : N) . particularNeed(n) ⟶ meansFor(m,n) ⟶ relativeEnd(m) ∧ abstractNeed(m)) ⟶ ∀(n : N) . particularNeed(n) ⟶ (∃(m : N) . meansFor(m,n)) ⟶ (∃(m : N) . meansFor(m,n) ∧ relativeEnd(m) ∧ abstractNeed(m))
~~~

**范围**　第 190 节先把具体需要分出不同方面。第 191 节说手段与满足方式也分化、增多，复成目的和需要。这里取其中一次转变，保留同一手段。原文继而说到辨别手段是否合目的。

## 效仿和表现自己的特点怎样使需要增多

[§§192–193，初印本 196 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P193>)

> die Forderung der Gleichheit mit den anderen

手段和满足方式本身取得了社会的意义。希望同别人一样会引起效仿，想让自己的特点显出来又推动人求新。第 193 节将这两种动因都写进需要的繁衍和传播中。

### 1314

概念与条件　[`socialNeedsAndTheirDiffusion`](../../PhilosophyLean/HegelSpiritRight.lean#L4310)

依第 193 节两项说法，凡效仿别人或想使自己的特点显出来的要求，都可以成为需要增多和传播的来源。

~~~text
∀(N : 𝒰) (imitation, distinction, sourceOfMultiplication, sourceOfDiffusion : N → Prop) . (∀(n : N) . imitation(n) ⟶ sourceOfMultiplication(n) ∧ sourceOfDiffusion(n)) ⟶ (∀(n : N) . distinction(n) ⟶ sourceOfMultiplication(n) ∧ sourceOfDiffusion(n)) ⟶ ∀(n : N) . (imitation(n) ∨ distinction(n)) ⟶ sourceOfMultiplication(n) ∧ sourceOfDiffusion(n)
~~~

**范围**　第 192 节先说个人的相互关系中得到承认这一环节。第 193 节把它落实到手段、占有和满足需要的方式。式中的「或」容许两种要求并存。

## 按需要加工自然材料的劳动

[§§189、196–197，初印本 194、198 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P196>)

> das von der Natur unmittelbar gelieferte Material

需要愈具体，满足它的手段也愈具体。将自然供给的材料加工成合用的形态，取得这些手段，正是第 196 节所说的劳动。接下去黑格尔转到劳动者在此过程中形成的知识和习惯。

### 1316

概念与条件　[`theMeansFashionedByLabour`](../../PhilosophyLean/HegelSpiritRight.lean#L4335)

若将材料加工成满足某项需要的手段的劳动，赋予这手段价值和合目的性，那么有了这样的手段和加工，便有适合这一需要的手段，其价值由加工它的这项劳动赋予。

~~~text
∀(N, M, W : 𝒰) (forNeed : M → N → Prop) (formedBy : M → W → Prop) (valueByLabour : M → W → Prop) (suited : M → N → Prop) . (∀(m : M) (w : W) (n : N) . formedBy(m,w) ⟶ forNeed(m,n) ⟶ valueByLabour(m,w) ∧ suited(m,n)) ⟶ ∀(n : N) . (∃(m : M) (w : W) . formedBy(m,w) ∧ forNeed(m,n)) ⟶ (∃(m : M) . suited(m,n) ∧ (∃(w : W) . formedBy(m,w) ∧ valueByLabour(m,w)))
~~~

**范围**　第 189 节称劳动为中介。第 196 节细说自然直接给出的材料怎样经过加工而适合各种目的。第 197 节转到劳动者在顺应材料、尤其顺应他人意愿中受到的实际教养。

## 分工和机器代劳的可能

[§198，初印本 199 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P198>)

> die Teilung der Arbeiten

生产随需要和手段的分化而专门化，个人的工作变得简单，技能和产量可以提高。劳动使人的活动愈来愈机械化，黑格尔由此写到机器可以接替人。

### 1317

推论　[`thePossibilityOfMachineWork`](../../PhilosophyLean/HegelSpiritRight.lean#L4349)

若生产的抽象化使劳动愈来愈机械，这一发展到头来又使机器能够接手，那么这样抽象化的劳动就既趋于机械，又终于可以交给机器。

~~~text
∀(W : 𝒰) (abstractedProduction, increasinglyMechanical, replaceableByMachine : W → Prop) . (∀(w : W) . abstractedProduction(w) ⟶ increasinglyMechanical(w)) ⟶ (∀(w : W) . increasinglyMechanical(w) ⟶ replaceableByMachine(w)) ⟶ ∀(w : W) . abstractedProduction(w) ⟶ increasinglyMechanical(w) ∧ replaceableByMachine(w)
~~~

**范围**　第 198 节末句用「能够」说人可退出这项操作、机器可以代劳。谓词保留这一发展到末了的可能性。

## 各自专门生产所产生的依赖

[§§182–183、198–199，初印本 187–188、199–200 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P198>)

> die Abhängigkeit und die Wechselbeziehung

分工把个人的生产限制在一定范围，同时使不同劳动相互依赖。就个人的一项需要看，这种依赖在他无法自己生产而所需产品须由劳动取得时最为分明。

### 1318

推论　[`division_of_labour`](../../PhilosophyLean/HegelSpiritRight.lean#L1042)

某人有所需而不能自己生产，若所需各项都有生产者，就有一个别人生产他所需的至少一项。

~~~text
∀(A, X : 𝒰) (needs, makes : A → X → Prop) (a : A) . (∃(x : X) . needs(a, x) ∧ ¬makes(a, x)) ⟶ Supplied(needs, makes, a) ⟶ (∃(b : A) . b ≠ a ∧ (∃(x : X) . needs(a, x) ∧ makes(b, x)))
~~~

**范围**　生产者可以不止一个，结论也没有说双方已经交换。

## 个人的生产和取得怎样维持普遍财富

[§199，初印本 199–200 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P199>)

> der Arbeit und der Befriedigung der Bedürfnisse

在相互依赖中，个人为自己谋取、生产和享用，同时也在为别人的需要作贡献。大家可以藉劳动和技能从中取得一份的普遍财富，就在这种中介中维持和增长。

### 1319

概念与条件　[`privateAcquisitionAndCommonResources`](../../PhilosophyLean/HegelSpiritRight.lean#L4362)

在第 199 节所说的相互依赖中，若个人靠劳动为自己取得时就对他人的需要有所贡献，且以劳动为中介的取得又维持并增加普遍财富，那么只要有这样的劳动，同一项劳动便有这两方面的作用。

~~~text
∀(I, W : 𝒰) (acquiresByWork, contributesToOthers, maintainsAndIncreasesResources : I → W → Prop) (inReciprocalDependence : I → Prop) . (∀(i : I) (w : W) . inReciprocalDependence(i) ⟶ acquiresByWork(i,w) ⟶ contributesToOthers(i,w)) ⟶ (∀(i : I) (w : W) . inReciprocalDependence(i) ⟶ acquiresByWork(i,w) ⟶ maintainsAndIncreasesResources(i,w)) ⟶ ∀(i : I) . inReciprocalDependence(i) ⟶ (∃(w : W) . acquiresByWork(i,w)) ⟶ (∃(w : W) . acquiresByWork(i,w) ∧ contributesToOthers(i,w) ∧ maintainsAndIncreasesResources(i,w))
~~~

**范围**　首句说个人正是在为自己取得、生产和享用时为他人生产和取得。次句说普遍而持久的财富时回指第 170 节，又说个人以劳动为中介的取得使这一财富得以维持、增长。

## 参与普遍财富所需的资本和技能

[§§199–200，初印本 199–200 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P200>)

> Die Möglichkeit der Teilnahme

从普遍财富中取得自己的一份，需要某种已有的基础即资本，也需要技能。第 200 节还写到技能本身受到资本影响。各人能够参与的程度因此同原有的差异连在一起。

### 1320

概念与条件　[`theConditionsOfParticipation`](../../PhilosophyLean/HegelSpiritRight.lean#L4376)

对体系中的个人，若他分享普遍财富的可能性受资本与技能制约，技能又受资本和偶然情形制约，那么资本同时制约参与的可能和技能，技能制约参与的可能而自己也受情形制约。

~~~text
∀(I : 𝒰) (capitalConditionsParticipation, skillConditionsParticipation, capitalConditionsSkill, circumstancesConditionSkill, participatesInSystem : I → Prop) . (∀(i : I) . participatesInSystem(i) ⟶ capitalConditionsParticipation(i) ∧ skillConditionsParticipation(i)) ⟶ (∀(i : I) . participatesInSystem(i) ⟶ capitalConditionsSkill(i) ∧ circumstancesConditionSkill(i)) ⟶ ∀(i : I) . participatesInSystem(i) ⟶ (capitalConditionsParticipation(i) ∧ capitalConditionsSkill(i)) ∧ (skillConditionsParticipation(i) ∧ circumstancesConditionSkill(i))
~~~

**范围**　第 200 节的 jenes 回指刚说的资本。这里逐一写出「取决于」的方向。后文把体力、心智的自然禀赋已有的差异同禀赋发展中的差异都算在内。

## 手工业、制造业和商业所处的劳动联系

[§§201–204，初印本 201–203 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P204>)

> Der Stand des Gewerbes

相互依赖的需要、劳动、教育和生活方式形成若干领域。黑格尔在产业等级里依次讨论应个人之需而作的手工业、面向较普遍需要的制造业和中介产品交换的商业。

### 1321

推论　[`theSubsistenceOfTheCommercialEstate`](../../PhilosophyLean/HegelSpiritRight.lean#L4392)

若手工业者、制造业者和商人都属于工商等级，这一等级的生计又须经过他人的需要和劳动的中介，那么这三种职业中任一种的生计都须经过这种中介。

~~~text
∀(I : 𝒰) (craft, manufacture, trade, industrialEstate, livelihoodMediatedByOthers : I → Prop) . (∀(i : I) . craft(i) ⟶ industrialEstate(i)) ⟶ (∀(i : I) . manufacture(i) ⟶ industrialEstate(i)) ⟶ (∀(i : I) . trade(i) ⟶ industrialEstate(i)) ⟶ (∀(i : I) . industrialEstate(i) ⟶ livelihoodMediatedByOthers(i)) ⟶ ∀(i : I) . (craft(i) ∨ manufacture(i) ∨ trade(i)) ⟶ livelihoodMediatedByOthers(i)
~~~

**范围**　第 201 节把需要、手段、劳动和教养等聚成不同系统，由此分出等级。第 204 节在工商等级内区分按个人要求制作、为较普遍的需求生产和主要借货币交换三种业务。

## 从事普遍事务的人的生计

[§205，初印本 203 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P205>)

> Der allgemeine Stand

黑格尔把社会的普遍利益规定为普遍等级的业务。要让这一等级专门从事这些事务，就得使其成员免于直接为满足需要而劳动。私有财产或国家给付都可以承担这种供养。

### 1322

推论　[`provisionForTheUniversalEstate`](../../PhilosophyLean/HegelSpiritRight.lean#L4405)

若办理社会普遍事务的人应当免于直接为需要而劳动，所凭借的是私人财产或国家应给的补偿，那么普遍等级中没有这种私人财产的成员应由国家补偿。

~~~text
∀(I : 𝒰) (universalEstate, toBeReleasedFromDirectWork, privateMeans, stateCompensationDue : I → Prop) . (∀(i : I) . universalEstate(i) ⟶ toBeReleasedFromDirectWork(i)) ⟶ (∀(i : I) . toBeReleasedFromDirectWork(i) ⟶ (privateMeans(i) ∨ stateCompensationDue(i))) ⟶ ∀(i : I) . universalEstate(i) ⟶ ¬privateMeans(i) ⟶ stateCompensationDue(i)
~~~

**范围**　第 205 节自己列出这两途。黑格尔说要求他从事这种工作的国家应予补偿，使他的私人利益在为普遍者工作中得到满足。结论说应予补偿。

## 等级的形成和个人的选择

[§§201–202、206，初印本 201、204–205 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P206>)

> Naturell, Geburt und Umstände

从需要和劳动领域的分化能说明等级怎样构成。至于个人进入哪个等级，禀性、出身和环境有影响。黑格尔把最后的决定归给主观意见和个人选择。

### 1323

概念与条件　[`anIndividualsMembershipOfAnEstate`](../../PhilosophyLean/HegelSpiritRight.lean#L4417)

按第 206 节，若归入特定等级经过个人选择的中介，又因此在个人意识中显为自己意志的作品，那么一个有所归属的人便有同一等级，他属于这一等级，归属经其选择，也被他看作出于自己意志。

~~~text
∀(I, S : 𝒰) (belongs, mediatedByChoice, appearsAsOwnWork : I → S → Prop) . (∀(i : I) (s : S) . belongs(i,s) ⟶ mediatedByChoice(i,s)) ⟶ (∀(i : I) (s : S) . belongs(i,s) ⟶ mediatedByChoice(i,s) ⟶ appearsAsOwnWork(i,s)) ⟶ ∀(i : I) . (∃(s : S) . belongs(i,s)) ⟶ (∃(s : S) . belongs(i,s) ∧ mediatedByChoice(i,s) ∧ appearsAsOwnWork(i,s))
~~~

**范围**　黑格尔先从概念说等级怎样划分，随后说个人归入哪一等级。秉性、出身和境况也有影响。式末一项限定在主观意识中呈现的形态。

## 以本业取得自己的地位和荣誉

[§207，初印本 205 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P207>)

> auf eine der besonderen Sphären des Bedürfnisses

个体把自己的活动限定在一个特殊领域，以勤勉和技能维持生计，也在共同的联系中为别人做事。黑格尔把这份具体归属同正直及等级荣誉联系在一起。

### 1324

概念与条件　[`standingThroughOnesOccupation`](../../PhilosophyLean/HegelSpiritRight.lean#L4430)

按第 207 节对正直和等级荣誉的完整描述，具备这种荣誉便意味着在某一等级中以劳动、勤勉和技能维持成员资格，在自己和他人眼里都作为这个等级中从事这种活动的成员得到承认。

~~~text
∀(I, S : 𝒰) (occupationalHonour, sustainsMembership, recognizedBySelf, recognizedByOthers : I → S → Prop) . (∀(i : I) (s : S) . occupationalHonour(i,s) ⟶ sustainsMembership(i,s) ∧ recognizedBySelf(i,s) ∧ recognizedByOthers(i,s)) ⟶ ∀(i : I) . (∃(s : S) . occupationalHonour(i,s)) ⟶ (∃(s : S) . sustainsMembership(i,s) ∧ recognizedBySelf(i,s) ∧ recognizedByOthers(i,s))
~~~

**范围**　这里指黑格尔所说的伦理心境。原文还强调出于自己的决定，并且只经过同普遍者的这种中介来照顾自己。

## 财产权通过司法取得现实

[§§188、208–210，初印本 192–193、206–207 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P208>)

> Das Prinzip dieses Systems der Bedürfnisse

在需要的联系中，知识和意愿经过教养取得普遍形式。自由的定在作为人格和财产权得到普遍承认。第 210 节继而要求法能为人所知，并在个案中现实地有效。

### 1325

推论　[`theProtectionOfProperty`](../../PhilosophyLean/HegelSpiritRight.lean#L4444)

若这里所说的财产权在司法对财产的保护中有其现实性，而法的客观现实性又包含作为普遍有效者为人所知，那么这种财产权既受到司法保护，又作为有效者为人所知。

~~~text
∀(R : 𝒰) (propertyRightHere, protectedByJustice, objectivelyActual, knownAsValid : R → Prop) . (∀(r : R) . propertyRightHere(r) ⟶ protectedByJustice(r) ∧ objectivelyActual(r)) ⟶ (∀(r : R) . objectivelyActual(r) ⟶ knownAsValid(r)) ⟶ ∀(r : R) . propertyRightHere(r) ⟶ protectedByJustice(r) ∧ knownAsValid(r)
~~~

**范围**　第 188 节列举市民社会的三个环节时，已把司法接在需要的体系之后。第 208 节接续此处，随后两节讲到法普遍地为人承认、知晓和意愿，并具有现实的力量。

## 作为普遍人格受到看待

[§209 及附释，初印本 207 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P209>)

> Der Mensch gilt so, weil er Mensch ist

附释说人在这里因自己是人而受到看待。黑格尔列举犹太人、天主教徒、新教徒、德国人和意大利人，把能想到他们共有的人格归于教养。末句还说到这种意识同具体国家生活的关系。

### 1326

概念与条件　[`regardedAsAPersonInVirtueOfBeingHuman`](../../PhilosophyLean/HegelSpiritRight.lean#L4461)

依黑格尔在此所说，人因其为人而作为普遍人格受到看待。那么原文所列犹太人、天主教徒、新教徒、德国人、意大利人中的任何一项描述适用于某人时，单凭他是人就可作上述推断。

~~~text
∀(I : 𝒰) (human, regardedAsPerson, jewish, catholic, protestant, german, italian : I → Prop) . (∀(i : I) . human(i) ⟶ regardedAsPerson(i)) ⟶ ∀(p : I → Prop) . (p = jewish ∨ p = catholic ∨ p = protestant ∨ p = german ∨ p = italian) ⟶ ∀(i : I) . human(i) ∧ p(i) ⟶ regardedAsPerson(i)
~~~

**范围**　证明只取「是人」这一项，列出的称谓在推断中不起根据的作用。附释末尾又说到把这种意识固定为同具体国家生活相对的世界主义时会有的缺陷。

## 习惯法写成文字之后

[§211 附释，初印本 208–209 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P211>)

> Gewohnheitsrechte

法成为法律，取得普遍形式，也取得明确的规定。附释追溯习惯法怎样先由少数人掌握，再被收集、整理和公布。这种整理仍然表达着这个民族的习惯。

### 1327

推论　[`customaryRightAndItsWrittenCollection`](../../PhilosophyLean/HegelSpiritRight.lean#L4472)

若一个民族通行的法律写下来并汇集后仍是这个民族的习惯，那么只要已有这样的法律写下并汇集，就有既写成文字又是该民族习惯的法律。

~~~text
∀(L, P : 𝒰) (lawInForce, isCustomOf, writtenAndCollected : L → P → Prop) . (∀(l : L) (p : P) . lawInForce(l,p) ⟶ writtenAndCollected(l,p) ⟶ isCustomOf(l,p)) ⟶ ∀(p : P) . (∃(l : L) . lawInForce(l,p) ∧ writtenAndCollected(l,p)) ⟶ (∃(l : L) . writtenAndCollected(l,p) ∧ isCustomOf(l,p))
~~~

**范围**　黑格尔在此评论以「进入生活」为习惯法特有长处的说法。随后又区别单把习惯法汇集在一起和把法的原则在其普遍性与确定性中把握、表述出来的法典。

## 法律的约束力及其内容

[§212，初印本 210 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P212>)

> was Gesetz ist

法取得在社会中有效的形态，作为法律才有约束力。制定过程中也能夹入个人意志及其他偶然内容。第 212 节因而保留实定法律同自在的法在内容上相异的可能。

### 1328

推论　[`anEnactedRuleCanDifferInContent`](../../PhilosophyLean/HegelSpiritRight.lean#L1054)

若在某种可能情形中，有规定成为法律而其内容并非自在的法，那么「凡是法律就在内容上合于自在的法」不在所有可能情形中成立。

~~~text
∀(L, S : 𝒰) (possible : S → Prop) (isLaw, rightInItself : S → L → Prop) . (∃(s : S) (l : L) . possible(s) ∧ isLaw(s,l) ∧ ¬rightInItself(s,l)) ⟶ ¬(∀(s : S) (l : L) . possible(s) ⟶ isLaw(s,l) ⟶ rightInItself(s,l))
~~~

**范围**　第 212 节说特殊意志的偶然性等可以进入法的设定。这里把「可以」保留在情形变量上。首句另就约束力说，只有成为法律者才有此约束力。

## 爱与信任中的法权关系

[§§159、213，初印本 166–167、211 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P213>)

> Liebe und Zutrauen

法律适用于多种财产和契约关系。以爱和信任为基础的伦理关系，其中包含抽象法的方面也可以进入法律。第 213 节在此回指第 159 节论家庭成员的请求。

### 1330

推论　[`theLegalSideOfFamilyRelations`](../../PhilosophyLean/HegelSpiritRight.lean#L4485)

若以爱为根据的关系只有在含有抽象法的方面才进入立法，纯属意志内在道德性的方面又不属实定立法，那么这样的关系一有进入立法的方面，就有既属抽象法又非纯属道德性的方面。

~~~text
∀(R, D : 𝒰) (foundedOnLove : R → Prop) (aspectOf, subjectToLegislation, abstractRightIn, purelyMoral : D → R → Prop) . (∀(r : R) (d : D) . foundedOnLove(r) ⟶ aspectOf(d,r) ⟶ subjectToLegislation(d,r) ⟶ abstractRightIn(d,r)) ⟶ (∀(r : R) (d : D) . purelyMoral(d,r) ⟶ ¬subjectToLegislation(d,r)) ⟶ ∀(r : R) . foundedOnLove(r) ⟶ (∃(d : D) . aspectOf(d,r) ∧ subjectToLegislation(d,r)) ⟶ (∃(d : D) . aspectOf(d,r) ∧ abstractRightIn(d,r) ∧ ¬purelyMoral(d,r))
~~~

**范围**　第 213 节明引第 159 节，后者提到赡养、教育费用等在分离之际可单独取得的方面。这里区分同一关系中的不同规定。

## 法律在个案中须定下的数量

[§214 及附释，初印本 211–213 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P214>)

> eine allgemeine Grenze

概念只能给出一个大致范围，实际执行又须在其中定下一项数量。附释并列相邻的刑量，说明在这个范围里，最后定到哪一个数仍有赖于决定。

### 1331

推论　[`theLastQuantitativeDecision`](../../PhilosophyLean/HegelSpiritRight.lean#L4500)

若一般界限之内尚有不同数量可选，实际决定又只能定下一项，那么对每个已定下的量，界内都还有同它不同而未被选定的量。

~~~text
∀(Q : 𝒰) (withinLimit, decided : Q → Prop) . (∃(x, y : Q) . withinLimit(x) ∧ withinLimit(y) ∧ x ≠ y) ⟶ (∀(x, y : Q) . decided(x) ⟶ decided(y) ⟶ x = y) ⟶ ∀(x : Q) . decided(x) ⟶ (∃(y : Q) . withinLimit(y) ∧ y ≠ x ∧ ¬decided(y))
~~~

**范围**　附释的例子包括三十九下与四十下、一年监禁与三百六十四天监禁。这里取界内有余地、实际决定须告一段落两层意思。唯一性限于同一项具体决定。

## 法律有约束力所要求的公布

[§§212、215 及附释，初印本 210、213–214 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P215>)

> die Gesetze allgemein bekannt gemacht seien

法要求所有人遵守，所有人也有权知道它。第 215 节附释评论把法律放在无人读得到的高处，以及把它埋在非经专门学习便无法理解的材料中。

### 1329

推论　[`thePublicKnowledgeRequiredByObligation`](../../PhilosophyLean/HegelSpiritRight.lean#L1080)

若有法的约束力的规定须已成为法律，并且须普遍公布，履行这一要求须使公民能接触法律，那么有约束力而公民无法读到的规定虽已成法，仍应公布，公布的要求尚未满足。

~~~text
∀(L : 𝒰) (legallyBinding, enacted, mustBeMadeKnown, dutyOfPublicationMet, accessibleToCitizens : L → Prop) . (∀(l : L) . legallyBinding(l) ⟶ enacted(l)) ⟶ (∀(l : L) . legallyBinding(l) ⟶ mustBeMadeKnown(l)) ⟶ (∀(l : L) . mustBeMadeKnown(l) ⟶ dutyOfPublicationMet(l) ⟶ accessibleToCitizens(l)) ⟶ ∀(l : L) . legallyBinding(l) ⟶ ¬accessibleToCitizens(l) ⟶ enacted(l) ∧ mustBeMadeKnown(l) ∧ ¬dutyOfPublicationMet(l)
~~~

**范围**　第 215 节回指第 132 节自我意识的权利。附释写到法律挂得太高谁也读不到，又写到有效的法埋在大量用外语写成的专门材料之中。这里判定的是公布这一要求的履行情况。

## 法典编成以后不断产生的新规定

[§216 及附释，初印本 214–215 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P216>)

> endlose Fortbestimmung

公开的法典须成为完整的整体，所处理的事情却会不断产生新规定的需要。第 216 节把不断细化放在普遍原则的具体适用中，因而仍肯定可以编成法典。

### 1332

概念与条件　[`generalPrinciplesAndFurtherSpecification`](../../PhilosophyLean/HegelSpiritRight.lean#L4516)

若成编的法典仍可进一步规定，而进一步规定可以在保留某项一般原则时把它具体化，那么已有的法典中就有可以保持并进一步规定的原则。

~~~text
∀(C, P, D : 𝒰) (code, admitsFurtherSpecification : C → Prop) (principleIn : P → C → Prop) (furtherDetail : D → C → Prop) (specifiesWithoutReplacing : D → P → Prop) . (∀(c : C) . code(c) ⟶ admitsFurtherSpecification(c)) ⟶ (∀(c : C) . admitsFurtherSpecification(c) ⟶ (∃(p : P) (d : D) . principleIn(p,c) ∧ furtherDetail(d,c) ∧ specifiesWithoutReplacing(d,p))) ⟶ ∀(c : C) . code(c) ⟶ (∃(p : P) . principleIn(p,c) ∧ (∃(d : D) . furtherDetail(d,c) ∧ specifiesWithoutReplacing(d,p)))
~~~

**范围**　第 216 节把不断产生的新规定之需放在一般原则的特殊化上。这里所取的是可以增添的具体规定。黑格尔说得到成编法典的权利仍然完整。

## 取得财产时的手续

[§217 及附释，初印本 215–216 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P217>)

> des Beweises fähig und rechtskräftig

第 217 节把个人权利放在普遍意志和共同知识中考察。关于财产的取得和处分要有相应形式。黑格尔从这一点解释契约以及使权利可证明、发生法律效力的手续。

### 1333

概念与条件　[`proofAndLegalEfficacyOfAcquisition`](../../PhilosophyLean/HegelSpiritRight.lean#L4530)

若依法定形式取得财产须具备相应的一套手续，而这些手续使权利有据可证、发生法律效力，那么这种取得有同一套手续兼具这两种作用。

~~~text
∀(A, F : 𝒰) (acquisitionInDueForm : A → Prop) (formalityOf, makesProvable, givesLegalForce : F → A → Prop) . (∀(a : A) . acquisitionInDueForm(a) ⟶ (∃(f : F) . formalityOf(f,a))) ⟶ (∀(f : F) (a : A) . formalityOf(f,a) ⟶ makesProvable(f,a) ∧ givesLegalForce(f,a)) ⟶ ∀(a : A) . acquisitionInDueForm(a) ⟶ (∃(f : F) . formalityOf(f,a) ∧ makesProvable(f,a) ∧ givesLegalForce(f,a))
~~~

**范围**　第 217 节从个别权利在普遍意志与知识中得到承认说起。末句并列契约与手续。式中一项手续变量指该次取得所需的手续全体。

## 犯罪对社会的危险与刑罚的轻重

[§218 及附释，初印本 216–217 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P218>)

> der Gefährlichkeit der Handlung für die Gesellschaft

人格和所有权得到法律承认，犯罪也伤及公共事务，判断轻重时要计入这种危险。社会若对自己的力量已有把握，同样的侵害在外部的分量又会降低。黑格尔由此说明刑罚趋向缓和的条件。

### 1334

推论　[`thePublicAspectOfAnOffence`](../../PhilosophyLean/HegelSpiritRight.lean#L4544)

依第 218 节，犯罪也侵害公共事务。若社会力量对自身已有把握会降低这项侵害在外部的重要性，进而使处罚趋于宽缓，那么在这样的社会状况下，犯罪既伤及公共事务，又会得到较宽的处罚。

~~~text
∀(A, S : 𝒰) (crimeIn, injuresGeneralConcern, reducedExternalWeight, mitigatedPunishment : A → S → Prop) (secureInItself : S → Prop) . (∀(a : A) (s : S) . crimeIn(a,s) ⟶ injuresGeneralConcern(a,s)) ⟶ (∀(a : A) (s : S) . crimeIn(a,s) ⟶ secureInItself(s) ⟶ reducedExternalWeight(a,s)) ⟶ (∀(a : A) (s : S) . reducedExternalWeight(a,s) ⟶ mitigatedPunishment(a,s)) ⟶ ∀(a : A) (s : S) . crimeIn(a,s) ⟶ secureInItself(s) ⟶ injuresGeneralConcern(a,s) ∧ mitigatedPunishment(a,s)
~~~

**范围**　附释回指第 96 节所说按侵害的定在估量它的规定。行为对市民社会的危险也随社会状况而变。「较宽」保留原文所说的方向。

## 由法院追诉犯罪和施行处罚

[§§102、219–220，初印本 101–102、217–219 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P220>)

> Statt der verletzten Partei tritt das verletzte Allgemeine auf

第 102 节的复仇由受害的私人来做。第 220 节回到这处论述，把追诉和处罚交给被侵害的普遍者在法院中的活动。这样，处罚所实行的法律也是犯罪者自己的法律，也给他保护。

### 1335

推论　[`prosecutionByTheInjuredUniversal`](../../PhilosophyLean/HegelSpiritRight.lean#L4558)

若在法院中接过追诉与惩处的是受到侵犯的普遍者，而在这种形式下报偿便成为刑罚并摆脱私人复仇的形式，那么这种司法上的追究就是刑罚，已不再是私人复仇。

~~~text
∀(A : 𝒰) (pursuedByCourt, pursuedByInjuredUniversal, punishment, privateRevenge : A → Prop) . (∀(a : A) . pursuedByCourt(a) ⟶ pursuedByInjuredUniversal(a)) ⟶ (∀(a : A) . pursuedByInjuredUniversal(a) ⟶ punishment(a) ∧ ¬privateRevenge(a)) ⟶ ∀(a : A) . pursuedByCourt(a) ⟶ punishment(a) ∧ ¬privateRevenge(a)
~~~

**范围**　第 220 节回指第 102 节。法院在这里是受到侵害的普遍者取得现实性的地方。原文随后从法律和犯罪者两面说明法同自身的和解。

### 1336

概念与条件　[`theLawOfTheOffender`](../../PhilosophyLean/HegelSpiritRight.lean#L1066)

在第 220 节所说的刑罚中，若法律施用于犯罪者便使法律得到恢复，施于他的法律又为他所知、对他有效并保护他，那么有法律这样施用于他时，得到恢复的正是他所知、对他有效并保护他的法律。

~~~text
∀(I, L : 𝒰) (executesAgainst, knownTo, protects, bindingFor, restoredInApplication : L → I → Prop) . (∀(l : L) (i : I) . executesAgainst(l,i) ⟶ restoredInApplication(l,i)) ⟶ (∀(l : L) (i : I) . executesAgainst(l,i) ⟶ knownTo(l,i) ∧ bindingFor(l,i) ∧ protects(l,i)) ⟶ ∀(i : I) . (∃(l : L) . executesAgainst(l,i)) ⟶ (∃(l : L) . restoredInApplication(l,i) ∧ knownTo(l,i) ∧ bindingFor(l,i) ∧ protects(l,i))
~~~

**范围**　黑格尔先就法律自身的恢复、再就犯罪者同法律的关系说和解。形式上所取的是这里的「法律」所指相同。末尾所谓正义的满足仍须从原文理解。

## 社会成员到法院主张权利

[§221，初印本 219 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P221>)

> im Gericht zu stehen

第 221 节把出现在法庭上说成市民社会成员的权利。同一位成员也有到庭的义务，而且在权利发生争执时须从法院取得对这项权利的裁断。

### 1337

概念与条件　[`rightAndDutyToAppear`](../../PhilosophyLean/HegelSpiritRight.lean#L4569)

依第 221 节，市民社会的成员有权在法院出庭也有义务出庭，且其有争议的权利只能从法院取得。合起来，对同一成员，出庭的权利和义务与每一项有争议的权利应从何处取得都有了规定。

~~~text
∀(I, R : 𝒰) (member, rightToAppear, dutyToAppear : I → Prop) (inDispute, toObtainOnlyFromCourt : I → R → Prop) . (∀(i : I) . member(i) ⟶ rightToAppear(i) ∧ dutyToAppear(i)) ⟶ (∀(i : I) (r : R) . member(i) ⟶ inDispute(i,r) ⟶ toObtainOnlyFromCourt(i,r)) ⟶ ∀(i : I) . member(i) ⟶ rightToAppear(i) ∧ dutyToAppear(i) ∧ (∀(r : R) . inDispute(i,r) ⟶ toObtainOnlyFromCourt(i,r))
~~~

**范围**　原文「只」字用在取得有争议的权利一处。式中的争议条件也只加在这一项上。

## 举证与陈述根据的步骤也是权利

[§§222、226，初印本 219、221 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P222>)

> Diese Schritte sind selbst Rechte

法在法院中必须能得到证明。诉讼程序使当事人可以举证和提出根据，使法官能够了解案情。正因为这些步骤本身就是权利，进行的方式也须由法律规定。

### 1338

推论　[`proceduralActsAsRights`](../../PhilosophyLean/HegelSpiritRight.lean#L4582)

若当事人提出证据和陈述法权根据的程序步骤本身都是权利，而这类步骤的进行须由法律规定，那么提出证据或陈述根据，任一步骤都是权利，其进行都须依法规定。

~~~text
∀(A : 𝒰) (presentingEvidence, givingLegalGrounds, proceduralRight, mustBeRegulated : A → Prop) . (∀(a : A) . presentingEvidence(a) ⟶ proceduralRight(a)) ⟶ (∀(a : A) . givingLegalGrounds(a) ⟶ proceduralRight(a)) ⟶ (∀(a : A) . proceduralRight(a) ⟶ mustBeRegulated(a)) ⟶ ∀(a : A) . (presentingEvidence(a) ∨ givingLegalGrounds(a)) ⟶ proceduralRight(a) ∧ mustBeRegulated(a)
~~~

**范围**　第 222 节还说这些步骤使法官能够了解案情。第 226 节说明法律专业法官主持程序时回指这里当事人的权利。

## 诉讼的细分和先行和解

[§§222–223，初印本 219–220 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P223>)

> Durch die Zersplitterung dieser Handlungen

行使一种程序权利的行为还可以再分成许多行为，各有自己的权利。细分没有内在的终点，程序就可能脱离它的目的，甚至被用作不法的工具。第 223 节在这一处写到进入繁复程序以前的和解尝试。

### 1339

概念与条件　[`theFragmentationOfProcedure`](../../PhilosophyLean/HegelSpiritRight.lean#L4596)

若程序中的行为及其相应权利细分到第 223 节所说的地步，程序作为手段便外在于目的，这种形式主义也可能被用作不法的工具。因而一有这种细分，就有既外在于目的又有受滥用之虞的程序。

~~~text
∀(P : 𝒰) (fragmentedCourse, meansExternalToEnd, liableToAbuse : P → Prop) . (∀(p : P) . fragmentedCourse(p) ⟶ meansExternalToEnd(p)) ⟶ (∀(p : P) . fragmentedCourse(p) ⟶ liableToAbuse(p)) ⟶ (∃(p : P) . fragmentedCourse(p)) ⟶ (∃(p : P) . meansExternalToEnd(p) ∧ liableToAbuse(p))
~~~

**范围**　上节把程序步骤说成当事人的权利。此处正是这些步骤和权利还能继续细分。原文说可能被用作不法的工具，接下来才提出应先走的程序。

### 1340

推论　[`theAttemptAtSettlement`](../../PhilosophyLean/HegelSpiritRight.lean#L4608)

若进入繁复程序以前须先经过简易法庭并试行和解，那么此前尚未尝试和解的当事人还不能径入该程序。

~~~text
∀(P, T : 𝒰) (mayProceed : P → T → Prop) (submitsToSimpleCourt, attemptsSettlement : P → T → Prop) (earlier : T → T → Prop) . (∀(p : P) (t : T) . mayProceed(p,t) ⟶ (∃(s : T) . earlier(s,t) ∧ submitsToSimpleCourt(p,s) ∧ attemptsSettlement(p,s))) ⟶ ∀(p : P) (t : T) . (∀(s : T) . earlier(s,t) ⟶ ¬attemptsSettlement(p,s)) ⟶ ¬mayProceed(p,t)
~~~

**范围**　第 223 节提到仲裁法庭、调解法庭。前一阶段合记交付简易法庭和试行和解两项。和解是否达成尚无规定。

## 从法律公布到诉讼公开

[§§215、224，初印本 213、220 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P224>)

> die Verwirklichung des Gesetzes im besonderen Falle

第 224 节明引前面说到的知法权利。现在要知道的是法律怎样在个案中实现。因此所依据的理由以及程序中外部可见的行动，都在公开所及的范围内。

### 1341

推论　[`publicityOfTheParticularProceeding`](../../PhilosophyLean/HegelSpiritRight.lean#L4621)

若个案中的法及其判定关系到所有人的利益，这一点又使人有权了解该案法律实施中的行为过程和法权根据，那么法律在个案中实现时，这两项都属应能知悉的范围。

~~~text
∀(C : 𝒰) (applicationOfLaw, generalInterest, rightToKnowCourse, rightToKnowGrounds : C → Prop) . (∀(c : C) . applicationOfLaw(c) ⟶ generalInterest(c)) ⟶ (∀(c : C) . applicationOfLaw(c) ⟶ generalInterest(c) ⟶ rightToKnowCourse(c) ∧ rightToKnowGrounds(c)) ⟶ ∀(c : C) . applicationOfLaw(c) ⟶ rightToKnowCourse(c) ∧ rightToKnowGrounds(c)
~~~

**范围**　第 224 节回指第 215 节。案件特殊的内容关涉当事人，其中的法及其判定却关涉所有人。公开说的是能够了解这一过程。

## 事实、案件定性和法律适用

[§§225–226，初印本 220–221 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P225>)

> Anwendung des Gesetzes auf den einzelnen Fall

查明具体发生的事和判定它属于哪种行动，都归在对案件的认识中。案件经过这样的准备，才能交给熟悉法律的法官归入法条，作出相应的法律决定。

### 1342

概念与条件　[`factsAndSubsumptionInTheJudgment`](../../PhilosophyLean/HegelSpiritRight.lean#L4632)

按第 225 节，判案包括查明事实、给案件定性和把案件归摄到法律之下。若前后两方面的决定分属不同职能，那么一案判定之时已有定性，也有查明事实与归摄于法律这两项不同职能作用于同一案。

~~~text
∀(C, F : 𝒰) (judged, qualified : C → Prop) (establishesFacts, subsumes : F → C → Prop) . (∀(c : C) . judged(c) ⟶ (∃(f : F) . establishesFacts(f,c) ∧ qualified(c)) ∧ (∃(g : F) . subsumes(g,c))) ⟶ (∀(c : C) (f, g : F) . establishesFacts(f,c) ⟶ subsumes(g,c) ⟶ f ≠ g) ⟶ ∀(c : C) . judged(c) ⟶ qualified(c) ∧ (∃(f, g : F) . f ≠ g ∧ establishesFacts(f,c) ∧ subsumes(g,c))
~~~

**范围**　式中区分的是职能。第一方面还包括刑事行为的犯罪性质。附释说到罗马审理中裁判官和受指定查明案情的审判员所做的不同工作。

### 1343

推论　[`preparingTheCaseForSubsumption`](../../PhilosophyLean/HegelSpiritRight.lean#L4645)

若法律专业法官的归摄以案件已可适用法律为前提，而作好这种准备要求事实已被确认、案件已有一般定性，那么已有这种归摄之处，事实和定性两项都须具备。

~~~text
∀(C, J : 𝒰) (subsumptionBy : J → C → Prop) (readyForApplication, establishedFact, generallyQualified : C → Prop) . (∀(j : J) (c : C) . subsumptionBy(j,c) ⟶ readyForApplication(c)) ⟶ (∀(c : C) . readyForApplication(c) ⟶ establishedFact(c) ∧ generallyQualified(c)) ⟶ ∀(c : C) . (∃(j : J) . subsumptionBy(j,c)) ⟶ establishedFact(c) ∧ generallyQualified(c)
~~~

**范围**　第 226 节将上节所说后一项职能交给法律专业法官。案件在交付这种处理时，须已由经验所见的形态提升为得到承认的事实并取得一般定性。

## 罗马裁判官所下的有条件的决定

[§225 附释，初印本 221 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P225>)

> daß der Prätor seine Entscheidung gab

按黑格尔所举的罗马审判程序，裁判官先说事实如此便应如何决定，再指定审判员查明事实。他用这个先后次序说明前面区别的职能可以分开承担。

### 1344

推论　[`aConditionalDecisionByThePraetor`](../../PhilosophyLean/HegelSpiritRight.lean#L4658)

按黑格尔所举的罗马情形，裁判官给出案情如此时当如何的决定。若受派审查的审判员查明条件成立，案情就符合所列条件，该决定也就适用。

~~~text
∀(C, J : 𝒰) (decisionApplies, factsAsSpecified : C → Prop) (investigates, establishesCondition : J → C → Prop) . (∀(c : C) . factsAsSpecified(c) ⟶ decisionApplies(c)) ⟶ (∀(j : J) (c : C) . investigates(j,c) ⟶ establishesCondition(j,c) ⟶ factsAsSpecified(c)) ⟶ ∀(c : C) . (∃(j : J) . investigates(j,c) ∧ establishesCondition(j,c)) ⟶ factsAsSpecified(c) ∧ decisionApplies(c)
~~~

**范围**　裁判官给出带条件的决定，又指定一名审判员调查案情。证明用到调查所得与条件相合这一项。这是附释用来说明职能划分的例子。

## 查明个别事实所凭的经验材料

[§227 及附释，初印本 222–223 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P227>)

> die Erkenntnis des Falles in seiner unmittelbaren Einzelheit

事实判断要由诸种细节、证言和陈述而来。行动者的见识和意图也可能要考虑进去。黑格尔追踪这些材料怎样相互印证，最后仍写到判断者的主观确信。

### 1345

概念与条件　[`empiricalEvidenceAndConviction`](../../PhilosophyLean/HegelSpiritRight.lean#L4673)

若事实判断根据具体的经验材料作出，而依黑格尔的说法，从这些材料判定事实到最后还涉及主观确信，那么这样的判断既有所据，又有确信参与。

~~~text
∀(C, E : 𝒰) (factualDecision : C → Prop) (basedOn, empiricalMaterialOf : E → C → Prop) (involvesConviction : C → Prop) . (∀(c : C) . factualDecision(c) ⟶ (∃(e : E) . basedOn(e,c) ∧ empiricalMaterialOf(e,c))) ⟶ (∀(c : C) (e : E) . factualDecision(c) ⟶ basedOn(e,c) ⟶ empiricalMaterialOf(e,c) ⟶ involvesConviction(c)) ⟶ ∀(c : C) . factualDecision(c) ⟶ (∃(e : E) . basedOn(e,c)) ∧ involvesConviction(c)
~~~

**范围**　附释明说还要从陈述、证言、情形等推论和组合。「最后在于主观确信和良心」是作者自己的断语，已列入第二项前提。宣誓一层专就根据他人的陈述与保证而来的证明说。

## 当事人在判决中得到保障的条件

[§228 及附释，初印本 223–224 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P228>)

> Das Recht des Selbstbewußtseins der Partei

当事人知道法律，诉讼公开，可据以了解法官怎样适用它。判断具体事实时，黑格尔另谈当事人对裁断者的信任，特别指出同一等级等方面的共同性。

### 1346

概念与条件　[`thePartysRightInTheJudgment`](../../PhilosophyLean/HegelSpiritRight.lean#L4686)

依第 228 节的三项说明，当事人知悉法律、诉讼程序公开、当事人信任裁断事实者时，他的自我意识的权利便在法律、归摄、具体案情三方面分别得到保障。

~~~text
∀(C : 𝒰) (lawKnown, proceedingPublic, trustInDeciders, rightAsToLaw, rightAsToApplication, rightAsToFacts : C → Prop) . (∀(c : C) . lawKnown(c) ⟶ rightAsToLaw(c)) ⟶ (∀(c : C) . proceedingPublic(c) ⟶ rightAsToApplication(c)) ⟶ (∀(c : C) . trustInDeciders(c) ⟶ rightAsToFacts(c)) ⟶ ∀(c : C) . lawKnown(c) ⟶ proceedingPublic(c) ⟶ trustInDeciders(c) ⟶ rightAsToLaw(c) ∧ rightAsToApplication(c) ∧ rightAsToFacts(c)
~~~

**范围**　前两项都涉及已定性的案件归于法律。第三项回指第 225 节第一方面。黑格尔说这种信任主要基于当事人同裁断者在等级等特殊方面的相同。

## 从司法到生计和福利的现实保障

[§§229–230，初印本 225–226 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P230>)

> die Subsistenz und das Wohl jedes Einzelnen

司法消除对人格和财产的侵害。个人取得生活资料，却仍受自身条件和需要体系影响。第 230 节把对权利的要求进一步放到个人的特殊生活中，由此转入公共照管和同业团体。

### 1347

推论　[`securityOfPersonAndOfSubsistence`](../../PhilosophyLean/HegelSpiritRight.lean#L4699)

若法在特殊生活中的现实性包含人身和财产安全、生计有保障、把特殊福利当作权利，那么生计没有保障时，法还没有达到这里说的现实性。

~~~text
∀(I : 𝒰) (rightActualInParticularLife, personAndPropertySecure, livelihoodSecure, welfareTreatedAsRight : I → Prop) . (∀(i : I) . rightActualInParticularLife(i) ⟶ personAndPropertySecure(i) ∧ livelihoodSecure(i) ∧ welfareTreatedAsRight(i)) ⟶ ∀(i : I) . ¬livelihoodSecure(i) ⟶ ¬rightActualInParticularLife(i)
~~~

**范围**　第 229 节说司法所实现的统一还限于个案和抽象法。第 230 节转而说在特殊性中现实的法包含哪些规定。此处用到其中的生计一项。

## 原本许可的财产使用和可能造成的损害

[§§231–233，初印本 226–227 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P232>)

> des Privatgebrauchs des Eigentums

使用财产会影响别人和公共事务，这些影响可以超出当事人的控制。黑格尔指出在这样的关系里，造成损害和恰好没有造成损害都可能是偶然的，并从这里说明预防性规管的根据。

### 1348

概念与条件　[`theExternalRelationsOfPrivateActs`](../../PhilosophyLean/HegelSpiritRight.lean#L4937)

依第 232 节，私人使用财产本可允许。若这种使用同别人发生文中所说的外部联系，影响便可能超出自己的控制，给同它有这种联系的人带来损害。

~~~text
∀(A, I : 𝒰) (permittedInItself : A → Prop) (hasExternalRelationTo, possiblyHarms : A → I → Prop) (effectBeyondControl : A → Prop) . (∀(a : A) (i : I) . permittedInItself(a) ⟶ hasExternalRelationTo(a,i) ⟶ effectBeyondControl(a) ∧ possiblyHarms(a,i)) ⟶ ∀(a : A) . permittedInItself(a) ⟶ (∃(i : I) . hasExternalRelationTo(a,i)) ⟶ effectBeyondControl(a) ∧ (∃(i : I) . hasExternalRelationTo(a,i) ∧ possiblyHarms(a,i))
~~~

**范围**　原文还提到服务于共同目的的公共设施。式中只取涉及其他个人的一类联系，且限于影响已不在自己力量之内的情形。损害保留为可能发生。

### 1349

概念与条件　[`theContingencyOfAbsenceOfHarm`](../../PhilosophyLean/HegelSpiritRight.lean#L4951)

就同一行为，若既可能有损害也可能无损害，就既没有在一切可能情形中都无损害的保证，也没有在一切可能情形中都发生损害的必然性。

~~~text
∀(A, C : 𝒰) (possibleFor, harmful : C → A → Prop) . ∀(a : A) . (∃(c : C) . possibleFor(c,a) ∧ harmful(c,a)) ⟶ (∃(c : C) . possibleFor(c,a) ∧ ¬harmful(c,a)) ⟶ ¬(∀(c : C) . possibleFor(c,a) ⟶ ¬harmful(c,a)) ∧ ¬(∀(c : C) . possibleFor(c,a) ⟶ harmful(c,a))
~~~

**范围**　第 233 节说，没有损害也同样是偶然的。式中用可能的情形展开这一层意思。黑格尔由此说到警察处罚的根据。

## 监督和禁止如何定界

[§234，初印本 227 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P234>)

> Die Beziehungen des äußerlichen Daseins

外部关系可以不断延展。要把可疑和应受监督的情形具体划定，黑格尔把当地习俗、宪制的精神、当下的状况和危险都列入判断。

### 1350

推论　[`theCircumstancesOfSupervision`](../../PhilosophyLean/HegelSpiritRight.lean#L4963)

若同一种行动在一种相关情境中应受监督，在另一情境中应免于监督，那么只用行动种类作依据的规则就不能在全部相关情境中都给出相应规定。

~~~text
∀(A, C : 𝒰) (conditionsApply, toSupervise : A → C → Prop) . (∃(a : A) (c, d : C) . conditionsApply(a,c) ∧ conditionsApply(a,d) ∧ toSupervise(a,c) ∧ ¬toSupervise(a,d)) ⟶ ¬(∃(rule : A → Prop) . ∀(a : A) (c : C) . conditionsApply(a,c) ⟶ (rule(a) ↔ toSupervise(a,c)))
~~~

**范围**　第 234 节列举习俗、其余宪制的精神、当时的状况和眼前的危险等。证明把同类行动在这些情境下所需规定确有变化单列为条件。

## 日常供给和交换中的共同事务

[§235，初印本 227–228 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P235>)

> Verschränkung der täglichen Bedürfnisse

需要彼此交织，每个人平日都指望满足需要的手段能顺利运来并得到交换。备办这些共同的便利、缩短检查和交涉，也就成为公共力量所要经办的事务。

### 1351

推论　[`sharedProvisionForDailyNeeds`](../../PhilosophyLean/HegelSpiritRight.lean#L4976)

若日常供给中由一人替众人经办的事属于共同事务，这里的共同事务又要求公共力量监督和照料，那么一件事虽由一人为众人经办，也有公共监督和照料的要求。

~~~text
∀(B, I : 𝒰) (handlesForAll : I → B → Prop) (commonBusiness, publicOversightDue, publicProvisionDue : B → Prop) . (∀(i : I) (b : B) . handlesForAll(i,b) ⟶ commonBusiness(b)) ⟶ (∀(b : B) . commonBusiness(b) ⟶ publicOversightDue(b) ∧ publicProvisionDue(b)) ⟶ ∀(b : B) . (∃(i : I) . handlesForAll(i,b)) ⟶ publicOversightDue(b) ∧ publicProvisionDue(b)
~~~

**范围**　第 235 节提到调运、交换生活资料以及尽可能缩短查问和商议。众人要办的事可以由一人经办，另有可供大家共用的设施。

## 向公众陈售日用品与商品查验

[§236，初印本 228 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P236>)

> dem Publikum angeboten

第 236 节先说生产者和消费者的利益会有冲突。日用品公开出售时，接受供货的是公众。使公众免受欺骗，查验面向公众出售的货物，都可以由公共力量代办。

### 1352

推论　[`publiclyOfferedGoodsOfDailyUse`](../../PhilosophyLean/HegelSpiritRight.lean#L4988)

若把普遍日用的货物公开陈售就是向公众供货，而这样向公众供货可以由公共力量代为查验，那么公开陈售的日用品就既是向公众供货，又可为公众查验。

~~~text
∀(G : 𝒰) (dailyUse, publiclyDisplayedForSale, offeredToPublic, mayBeInspectedForPublic : G → Prop) . (∀(g : G) . dailyUse(g) ⟶ publiclyDisplayedForSale(g) ⟶ offeredToPublic(g)) ⟶ (∀(g : G) . dailyUse(g) ⟶ offeredToPublic(g) ⟶ mayBeInspectedForPublic(g)) ⟶ ∀(g : G) . dailyUse(g) ⟶ publiclyDisplayedForSale(g) ⟶ offeredToPublic(g) ∧ mayBeInspectedForPublic(g)
~~~

**范围**　这里的根据是公众有不受欺骗的权利，查验商品可以成为共同事务。第 236 节还举最普通的生活必需品的定价。式中取的是查验的许可。

## 有机会参与普遍财富还须具备的条件

[§§200、237，初印本 200、229 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P237>)

> die Möglichkeit der Teilnahme an dem allgemeinen Vermögen

公共力量能保障人们取得生计的机会。这种保障仍有限度，机会愈有赖于技能、健康和资本，个人能否凭此维生就愈受这些具体条件的偶然性影响。

### 1353

推论　[`generalSecurityAndTheConditionsOfParticipation`](../../PhilosophyLean/HegelSpiritRight.lean#L5001)

若公共力量所保障的参与机会仍受个人方面偶然情形的制约，这些情形又足以影响实际参与，那么机会有这种保障时，实际参与仍不能免于这些条件的影响。

~~~text
∀(I : 𝒰) (opportunitySecured, subjectToContingency, assuredRegardlessOfCircumstances : I → Prop) . (∀(i : I) . opportunitySecured(i) ⟶ subjectToContingency(i)) ⟶ (∀(i : I) . subjectToContingency(i) ⟶ ¬assuredRegardlessOfCircumstances(i)) ⟶ ∀(i : I) . opportunitySecured(i) ⟶ ¬assuredRegardlessOfCircumstances(i)
~~~

**范围**　第 237 节回到分享普遍财富的可能，列出技能、健康、资本等条件；公共保障本身也仍不完全。第 200 节已说明技能也受偶然情形影响。

## 市民社会承担的家庭照料

[§238，初印本 229–230 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P238>)

> Zunächst ist die Familie

最初由家庭为个人备办谋生的手段、使他养成技能，失去能力时也由家庭供养他。市民社会把个人从家庭纽带中引出，家庭的生活又有赖于它。个人因而对市民社会有自己的请求。

### 1354

推论　[`theIndividualAsAChildOfCivilSociety`](../../PhilosophyLean/HegelSpiritRight.lean#L5013)

若在第 238 节所说的变动中，家庭的依赖使成员成为黑格尔所说的市民社会之子，而处于这种地位的个人对社会有权利，社会对他有要求，那么在这种依赖中的家庭成员便同时处于这两种关系中。

~~~text
∀(I, F : 𝒰) (memberOf : I → F → Prop) (familyDepends : F → Prop) (childOfSociety, hasRightsAgainstSociety, societyHasClaimsOn : I → Prop) . (∀(i : I) (f : F) . memberOf(i,f) ⟶ familyDepends(f) ⟶ childOfSociety(i)) ⟶ (∀(i : I) . childOfSociety(i) ⟶ hasRightsAgainstSociety(i) ∧ societyHasClaimsOn(i)) ⟶ ∀(i : I) . (∃(f : F) . memberOf(i,f) ∧ familyDepends(f)) ⟶ hasRightsAgainstSociety(i) ∧ societyHasClaimsOn(i)
~~~

**范围**　家庭原来负责谋生能力和不能谋生时的供养。第一项前提压缩了后文的经过，市民社会使各成员成为独立人格，又以自身的生活条件取代原有条件，使全家的生计也依赖它。

## 公共照管所及的教育

[§239，初印本 230 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P239>)

> die Fähigkeit, Mitglied der Gesellschaft zu werden

教育使孩子具备成为社会成员的能力。就此而言，市民社会有权也有义务监督教育。黑格尔特别写到，孩子的教育还有一部分须由父母之外的人来完成。

### 1355

概念与条件　[`theEducationalTaskOfCivilSociety`](../../PhilosophyLean/HegelSpiritRight.lean#L5026)

若教育关涉成为社会成员的能力便要求公共监督，且在能作共同安排时社会有义务安排，那么在这一教育范围中有监督的要求，作出共同安排的义务还带有可行的条件。

~~~text
∀(E : 𝒰) (qualifiesForMembership, commonProvisionPossible, oversightDue, commonProvisionDue : E → Prop) . (∀(e : E) . qualifiesForMembership(e) ⟶ oversightDue(e)) ⟶ (∀(e : E) . qualifiesForMembership(e) ⟶ commonProvisionPossible(e) ⟶ commonProvisionDue(e)) ⟶ ∀(e : E) . qualifiesForMembership(e) ⟶ oversightDue(e) ∧ (commonProvisionPossible(e) ⟶ commonProvisionDue(e))
~~~

**范围**　第 239 节说市民社会作为普遍家庭有这种权利也有这种义务。黑格尔特别提出由父母以外的人完成教育的情形。

## 挥霍严重危及家计时的监护

[§240，初印本 230 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P240>)

> durch Verschwendung

第 240 节所说的挥霍，已经毁掉本人和家庭维生的保障。黑格尔说市民社会在这个条件下有权也有义务接手监护，代当事人实现社会的目的和当事人自己的目的。

### 1356

概念与条件　[`dissipationAndGuardianship`](../../PhilosophyLean/HegelSpiritRight.lean#L5038)

按第 240 节，因挥霍毁掉本人及家人生活保障时，市民社会有权也有义务将此人置于监护之下。若这项义务还要求代他行事，就同时有这项权利、义务和代为行事的职责。

~~~text
∀(I, F : 𝒰) (member, dissipatesSecurityOfBoth : I → F → Prop) (rightToPlaceUnderGuardianship, dutyToPlaceUnderGuardianship, toActInTheirStead : I → Prop) . (∀(i : I) (f : F) . member(i,f) ⟶ dissipatesSecurityOfBoth(i,f) ⟶ rightToPlaceUnderGuardianship(i) ∧ dutyToPlaceUnderGuardianship(i)) ⟶ (∀(i : I) . dutyToPlaceUnderGuardianship(i) ⟶ toActInTheirStead(i)) ⟶ ∀(i : I) . (∃(f : F) . member(i,f) ∧ dissipatesSecurityOfBoth(i,f)) ⟶ rightToPlaceUnderGuardianship(i) ∧ dutyToPlaceUnderGuardianship(i) ∧ toActInTheirStead(i)
~~~

**范围**　原文给出的条件包含因挥霍而毁掉生活保障。代为实现的既有社会的目的，也有当事人的目的。

## 贫困中仍在的需要和失去的谋生条件

[§241，初印本 230–231 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P241>)

> Individuen zur Armut herunterbringen

身体及外在处境的偶变能使人陷入贫困。社会生活形成的需要仍在，从社会取得的技能、教养、司法和健康照料等利益却可能随之丧失。这里又提到天然谋生手段受到限制、较广的家族纽带消解。

### 1357

推论　[`needsThatPersistInPoverty`](../../PhilosophyLean/HegelSpiritRight.lean#L5055)

若第 241 节所说的贫困使个人仍有市民社会的需要，却在不同程度上失去社会给的好处，那么出现这样的贫困时，便有人仍有这些需要，而取得至少一项社会利益受到妨碍。

~~~text
∀(I, B : 𝒰) (inPoverty, retainsSocialNeeds : I → Prop) (socialBenefit : B → Prop) (accessImpaired : I → B → Prop) . (∀(i : I) . inPoverty(i) ⟶ retainsSocialNeeds(i)) ⟶ (∀(i : I) . inPoverty(i) ⟶ (∃(b : B) . socialBenefit(b) ∧ accessImpaired(i,b))) ⟶ (∃(i : I) . inPoverty(i)) ⟶ (∃(i : I) (b : B) . retainsSocialNeeds(i) ∧ socialBenefit(b) ∧ accessImpaired(i,b))
~~~

**范围**　所列有取得技能和教养、司法、医疗，往往甚至还有宗教安慰。存在量词只取「或多或少」所含的一项后果。说到家族纽带，初印本作第 281 节，依上下文与电子本读作第 181 节。

## 由个人救助到共同办理的救济

[§242 及附释，初印本 231 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P242>)

> in der Notdurft und ihrer Abhilfe das Allgemeine herauszufinden

困境有各人的情状，需要照顾其感受，出自个人的爱仍有用武之地。黑格尔又说到从需要和补救办法中找出共同的东西，使救助较少依赖偶然的意愿和知识。

### 1358

概念与条件　[`generalProvisionAndPersonalAssistance`](../../PhilosophyLean/HegelSpiritRight.lean#L5070)

若困境的个别方面要求个人相助，在一般安排之下这种需要仍给个别帮助留下用处，那么有这种困境已被纳入一般安排时，便有一般安排和个人相助都能起作用的场合。

~~~text
∀(D : 𝒰) (particularDistress, callsForPersonalHelp, hasGeneralProvision, helpStillHasAPlace : D → Prop) . (∀(d : D) . particularDistress(d) ⟶ callsForPersonalHelp(d)) ⟶ (∀(d : D) . hasGeneralProvision(d) ⟶ callsForPersonalHelp(d) ⟶ helpStillHasAPlace(d)) ⟶ (∃(d : D) . particularDistress(d) ∧ hasGeneralProvision(d)) ⟶ (∃(d : D) . hasGeneralProvision(d) ∧ helpStillHasAPlace(d))
~~~

**范围**　个别情形、心情和爱在前半段占一席。又因这类帮助及其效果有偶然性，社会才力求找出困境和救济中的共同之处来办理，减少对这类帮助的依赖。附释提到济贫机构、医院和街道照明。

## 社会形成的生活水准和靠劳动自立的荣誉感

[§§243–244，初印本 232 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P244>)

> das Maß einer gewissen Subsistenzweise

第 243 节把财富积聚写在劳动日益片面、从业者日益依赖他人的过程中。第 244 节说大批人跌至社会自身形成的必要生活水准以下，随之失去权利感、正直感和靠自身劳动维生的荣誉感。黑格尔在此使用 Pöbel 一词。

### 1359

概念与条件　[`theFormationHegelCallsPoebel`](../../PhilosophyLean/HegelSpiritRight.lean#L5084)

依第 244 节，大批人跌到社会中形成的必要生活水准以下，并随之失去权利感、正直感和靠自己劳动维生的荣誉感，这样就产生了黑格尔所谓的 Pöbel。若这一形成又使财富更容易聚集在少数人手里，便有原文相连的两项后果。

~~~text
∀(S : 𝒰) (massBelowUsualSubsistence, lossOfSenseOfRightAndHonour, formationOfPoebel, easierConcentration : S → Prop) . (∀(s : S) . massBelowUsualSubsistence(s) ⟶ lossOfSenseOfRightAndHonour(s) ⟶ formationOfPoebel(s)) ⟶ (∀(s : S) . formationOfPoebel(s) ⟶ easierConcentration(s)) ⟶ ∀(s : S) . massBelowUsualSubsistence(s) ⟶ lossOfSenseOfRightAndHonour(s) ⟶ formationOfPoebel(s) ∧ easierConcentration(s)
~~~

**范围**　第 243 节先写劳动日趋局限以及随之加深的依赖和困苦。第 244 节以 und damit 把生活下坠和感受的丧失连起来。式中两项合用，变量指社会情形。

## 以直接供养维持生活

[§245，初印本 232–233 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P245>)

> ohne durch die Arbeit vermittelt zu sein

让富有者承担或由公共财产支给，缺乏生计的人就能获得生活资料。黑格尔随后指出，生计这样得到了保证，却没有经过劳动的中介，同市民社会所要求的独立与荣誉发生冲突。

### 1360

推论　[`provisionWithoutWork`](../../PhilosophyLean/HegelSpiritRight.lean#L1094)

依黑格尔在第 245 节的判断，由较富阶层直接负担或以公共财产直接供养，若足以维持原有生活，生计便有保障却未经劳动中介。这就同时有了生计保障和同这里所说的自立原则、感受的冲突。

~~~text
∀(P : 𝒰) (directChargeOnWealthy, publicFunds, adequate, subsistenceSecured, mediatedByWork, conflictsWithIndependence : P → Prop) . (∀(p : P) . (directChargeOnWealthy(p) ∨ publicFunds(p)) ⟶ adequate(p) ⟶ subsistenceSecured(p) ∧ ¬mediatedByWork(p)) ⟶ (∀(p : P) . subsistenceSecured(p) ⟶ ¬mediatedByWork(p) ⟶ conflictsWithIndependence(p)) ⟶ ∀(p : P) . (directChargeOnWealthy(p) ∨ publicFunds(p)) ⟶ adequate(p) ⟶ subsistenceSecured(p) ∧ conflictsWithIndependence(p)
~~~

**范围**　这里取本节先说的一种救济。他提到财力充裕的医院、基金和修道院。由缺少劳动中介说到同独立和荣誉的感受相抵触，所用的是他的评价。

## 提供劳动又会增加已经过剩的产品

[§245，初印本 232–233 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P245>)

> Mangel der verhältnismäßigen selbst produktiven Konsumenten

接着黑格尔考虑让缺乏生计的人通过劳动取得生活资料。他说劳动会使生产增加，而这里的问题正是产品过多，自己也从事生产的消费者相对不足。以下的算式把产品增加和新被吸收的部分分别计量，用以说明多出多少取决于哪些条件。

### 1361

推论　[`excess_grows`](../../PhilosophyLean/HegelSpiritRight.lean#L5096) · [C19](../../READINGS.md#c19)

若起初产出不少于需求，则加入新产出和新吸收量后，余量增大恰好当吸收增量小于产出增量。

~~~text
∀(output, demand : ℕ) . demand ≤ output ⟶ (∀(extra, absorbed : ℕ) . output ∸ demand < (output + extra) ∸ (demand + absorbed) ↔ absorbed < extra)
~~~

**范围**　相等时余量不增。对需求的变动没有先取零，也未由就业本身给出新的消费数。

## 市民社会特有的财力

[§245，初印本 232–233 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P245>)

> an dem ihr eigentümlichen Vermögen

黑格尔把直接供养、提供工作两项所遇的困难放在一起，说财富过多时市民社会仍不够富足。他随即说明这里的「不够」。市民社会特有的财力不足以抵御过度的贫困和 Pöbel 的产生。下面的证明止于他先行分述的两项。

### 1362

推论　[`provisionAndItsConsequences`](../../PhilosophyLean/HegelSpiritRight.lean#L5105) · [C20](../../READINGS.md#c20)

按第 245 节的两种设想，足额直接供养能保障生计，生计未经劳动中介就同自立与荣誉的感受相冲突。靠提供工作来维持生计会使产量增加，在这里所说的情形下增产又会加重困难。于是，凡属这两种办法的，就有直接供养保住生计而有上述冲突，或由工作增产而加重困难。

~~~text
∀(M : 𝒰) (direct, byWork, secured, withoutWork, conflicts, moreGoods, worsens : M → Prop) . (∀(m : M) . direct(m) ⟶ secured(m) ∧ withoutWork(m)) ⟶ (∀(m : M) . secured(m) ⟶ withoutWork(m) ⟶ conflicts(m)) ⟶ (∀(m : M) . byWork(m) ⟶ moreGoods(m)) ⟶ (∀(m : M) . byWork(m) ⟶ moreGoods(m) ⟶ worsens(m)) ⟶ ∀(m : M) . direct(m) ∨ byWork(m) ⟶ (direct(m) ∧ secured(m) ∧ conflicts(m)) ∨ (byWork(m) ∧ moreGoods(m) ∧ worsens(m))
~~~

**范围**　每一项后果都跟同一种办法相连。由增产到困难加重，用到黑格尔对既有产品过剩而自己也生产的消费者相对不足的判断。量词只及这里所谈的办法。

## 在外寻找消费者的去向

[§246，初印本 233–234 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P246>)

> an den Mitteln, woran sie Überfluß hat

第 246 节开头先说市民社会，随即收窄到「这一特定的」市民社会。它到别的民族那里去找消费者。所缺和所余都以这一市民社会为参照，第一层比较具体到同一种资料。

### 1363

概念与条件　[`thePeoplesAmongWhomConsumersAreSought`](../../PhilosophyLean/HegelSpiritRight.lean#L5122) · [C21](../../READINGS.md#c21)

就这一市民社会而言，它到别的民族中去寻找消费者，所往之处或在本地过剩的某种资料上较为缺乏，或在工艺上总体较为落后。等价地说，或有一个所往的民族和一种这里过剩而那里较少的资料，或有所往的民族在工艺上较为落后。

~~~text
∀(P, G : 𝒰) (seeksAmong, lessIndustry : P → Prop) (inSurplus : G → Prop) (lessOf : P → G → Prop) . (∃(p : P) . seeksAmong(p) ∧ ((∃(g : G) . inSurplus(g) ∧ lessOf(p,g)) ∨ lessIndustry(p))) ↔ (∃(p : P) (g : G) . seeksAmong(p) ∧ inSurplus(g) ∧ lessOf(p,g)) ∨ (∃(p : P) . seeksAmong(p) ∧ lessIndustry(p))
~~~

**范围**　黑格尔在这里所作的比较限定了寻找的去向。两地说的是同一种资料。后一个分句改说一般的工艺，未指明一件特定产品。两种描述可以同时适用。句末用的是 suchen。

## 向外寻找消费者与海上贸易

[§§246–247，初印本 233–234 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P246>)

> über sich hinausgetrieben

生产超过本地消费，市民社会转向那些缺少相应产品或工业的地方，既寻找消费者也寻求生活资料。第 247 节把海写成让遥远各地进入交往的自然要素。

### 1364

概念与条件　[`theSearchForConsumersAbroad`](../../PhilosophyLean/HegelSpiritRight.lean#L5140)

若向外给过剩产品找消费者也就是借贸易寻找生活资料，那么确实在别的民族那里为这类产品寻找消费者时，两项目的都指向所联系的民族。

~~~text
∀(S, P, G : 𝒰) (hasSurplus : S → G → Prop) (seeksConsumers, seeksSubsistenceByTrade : S → P → G → Prop) (abroad : S → P → Prop) . (∀(s : S) (p : P) (g : G) . hasSurplus(s,g) ⟶ abroad(s,p) ⟶ seeksConsumers(s,p,g) ⟶ seeksSubsistenceByTrade(s,p,g)) ⟶ ∀(s : S) (g : G) . hasSurplus(s,g) ⟶ (∃(p : P) . abroad(s,p) ∧ seeksConsumers(s,p,g)) ⟶ (∃(p : P) . abroad(s,p) ∧ seeksConsumers(s,p,g) ∧ seeksSubsistenceByTrade(s,p,g))
~~~

**范围**　第 246 节说的是寻找，所写对象是黑格尔认为在有关资料或技艺上较为缺乏的民族。第 247 节转到海、风险和远方各地经由契约而有的交往。式中保留为寻求。

## 黑格尔论殖民的段落

[§248，初印本 235 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P248>)

> das Mittel der Kolonisation

在黑格尔的叙述里，对外联系为零星或有计划的殖民提供手段。一部分人口到了新的土地上，得以回到家庭原则。原有社会为其产业获得新的需要和活动场所。这一段叙述取的是移出人口及其原属社会的立场。

### 1365

概念与条件　[`colonizationAsDescribedInTheText`](../../PhilosophyLean/HegelSpiritRight.lean#L5157)

依第 248 节的描述，发生殖民时便有一处土地，本社会的一部分人口在那里回到家庭原则，本社会也由此有了新的需求和活动场所。

~~~text
∀(S, L, I : 𝒰) (colonizes, newDemandAndField : S → L → Prop) (partOfPopulation : I → S → Prop) (returnsToFamilyPrinciple : I → L → Prop) . (∀(s : S) (l : L) . colonizes(s,l) ⟶ (∃(i : I) . partOfPopulation(i,s) ∧ returnsToFamilyPrinciple(i,l))) ⟶ (∀(s : S) (l : L) . colonizes(s,l) ⟶ newDemandAndField(s,l)) ⟶ ∀(s : S) . (∃(l : L) . colonizes(s,l)) ⟶ (∃(l : L) (i : I) . partOfPopulation(i,s) ∧ returnsToFamilyPrinciple(i,l) ∧ newDemandAndField(s,l))
~~~

**范围**　第一个后果说迁出的一部分人口，第二个后果的主语是原先那个已发展的市民社会。原文还分散在的殖民和有系统的殖民。式中只转述本节提到的后果及其所及者。

## 行业中共有的事情成为自觉的目的

[§§249–251，初印本 235–236 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P251>)

> Das Arbeitswesen

劳动因自身性质分为不同部门。同行本来已有相同的特殊利益，一旦这种共同性在团体中有了自己的存在，各人为自己行事时也能有意识地办理同行的公共事务。

### 1366

推论　[`theCommonEndWithinABranch`](../../PhilosophyLean/HegelSpiritRight.lean#L5172)

若同业团体的成员把团体的共同目的作为自己的目的，而这个目的的范围就在本行业，那么团体一有这样的目的，其成员就有一项在本行业中追求的共同目的。

~~~text
∀(I, C, E : 𝒰) (member : I → C → Prop) (commonEnd : C → E → Prop) (pursues : I → E → Prop) (withinTrade : C → E → Prop) . (∀(i : I) (c : C) (e : E) . member(i,c) ⟶ commonEnd(c,e) ⟶ pursues(i,e)) ⟶ (∀(c : C) (e : E) . commonEnd(c,e) ⟶ withinTrade(c,e)) ⟶ ∀(i : I) (c : C) . member(i,c) ⟶ (∃(e : E) . commonEnd(c,e)) ⟶ (∃(e : E) . commonEnd(c,e) ∧ pursues(i,e) ∧ withinTrade(c,e))
~~~

**范围**　第 249 节写特殊利益本身所含的普遍者如何成为意志的目的。第 250 节主要把团体放在工商等级。第 251 节说行业中原本相同的方面由结社成为共同的东西。

## 同业团体接纳成员

[§252，初印本 236–237 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P252>)

> unter der Aufsicht der öffentlichen Macht

团体在公共力量的监督下办理本行业的事务。接纳成员要看技能和正直，接纳多少人又受行业与整个社会的联系规定。第 252 节接下去还列出照料成员和培养新人的职分。

### 1367

概念与条件　[`theConditionsOfAdmission`](../../PhilosophyLean/HegelSpiritRight.lean#L5186)

若团体依第 252 节所说的权利接收会员须按技能和正直这两项客观条件，并须遵守由整体联系决定的人数，那么有这样的接收时，团体遵守人数规定，且有被接收者同时具备这两项条件。

~~~text
∀(C, I : 𝒰) (admissionUnderRule, competent, upright : C → I → Prop) (numberWithinLimit : C → Prop) . (∀(c : C) (i : I) . admissionUnderRule(c,i) ⟶ competent(c,i) ∧ upright(c,i)) ⟶ (∀(c : C) (i : I) . admissionUnderRule(c,i) ⟶ numberWithinLimit(c)) ⟶ ∀(c : C) . (∃(i : I) . admissionUnderRule(c,i)) ⟶ numberWithinLimit(c) ∧ (∃(i : I) . admissionUnderRule(c,i) ∧ competent(c,i) ∧ upright(c,i))
~~~

**范围**　黑格尔将团体置于公共力量的监督下。这里取接收会员一项。文中另有照顾成员、培养入会能力等职能。人数随整体联系而定。

## 同业团体作为第二个家庭

[§§252–253 及附释，初印本 236–238 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P253>)

> das Mitglied einer Korporation

成员遇到意外有团体照料，赖以谋生的本领和正常生计也得到公认。他无须时时另用外在的标志来证明自己的地位。第 253 节将这种承认同本业的荣誉联系起来。

### 1368

推论　[`aSecondFamilyAndRecognition`](../../PhilosophyLean/HegelSpiritRight.lean#L1109)

若同业团体的成员在遭遇偶然情形时有照顾，本领和正常谋生也得到承认，而这种承认使另行显示成就成为多余，那么成员既有照顾，也无须另拿外在标志来显示身份。

~~~text
∀(C, I : 𝒰) (member, protectedInContingency, recognizedStanding, needsFurtherDisplay : I → C → Prop) . (∀(i : I) (c : C) . member(i,c) ⟶ protectedInContingency(i,c) ∧ recognizedStanding(i,c)) ⟶ (∀(i : I) (c : C) . recognizedStanding(i,c) ⟶ ¬needsFurtherDisplay(i,c)) ⟶ ∀(i : I) (c : C) . member(i,c) ⟶ protectedInContingency(i,c) ∧ ¬needsFurtherDisplay(i,c)
~~~

**范围**　第 252 节把团体称为第二个家庭。第 253 节论有保障的家产时回指第 170 节。这里所取的是成员有了被承认的位置，毋须再以外在排场来显示。

## 职业技能成为有意识的共同活动

[§§254–255，初印本 238–239 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P254>)

> zur bewußten Tätigkeit für einen gemeinsamen Zweck

第 254 节说同业团体对个人运用技能有所限制，随后说明技能也由此得到承认、获得保障，并用于共同目的。第 255 节把同业团体同家庭并列，称为国家扎根于市民社会中的伦理基础。

### 1369

概念与条件　[`exercisingSkillForACommonEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L5199)

按第 254、255 节的论述，成员在团体中运用技能时，就在这同一团体中得到承认和保障，有意识地为共同目的工作，其特殊福利也作为权利得到实现。

~~~text
∀(I, C : 𝒰) (exerciseInCorporation, recognizedAndSecure, worksForCommonEnd, welfareAsRight : I → C → Prop) . (∀(i : I) (c : C) . exerciseInCorporation(i,c) ⟶ recognizedAndSecure(i,c) ∧ worksForCommonEnd(i,c)) ⟶ (∀(i : I) (c : C) . exerciseInCorporation(i,c) ⟶ welfareAsRight(i,c)) ⟶ ∀(i : I) . (∃(c : C) . exerciseInCorporation(i,c)) ⟶ (∃(c : C) . recognizedAndSecure(i,c) ∧ worksForCommonEnd(i,c) ∧ welfareAsRight(i,c))
~~~

**范围**　第 254 节说明团体在哪个意义上限制运用技能谋生的自然权利。第 255 节称团体是继家庭之后国家的第二个伦理根基，把特殊福利作为权利的实现放在这种结合中。

## 国家在这一展开中作为结果和根据

[§256 及附释，初印本 239–240 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P256>)

> Der Zweck der Korporation

同业团体的目的有特定范围，公共照管也有外在性。到国家，这些目的在自在自为的普遍目的中得到根据。附释回顾叙述次序，指出最后显为结果的国家，实际是家庭和市民社会赖以成立的根据。

### 1370

概念与条件　[`theStateAsResultAndGround`](../../PhilosophyLean/HegelSpiritRight.lean#L5214)

若在这里的概念展开中作为结果出现的国家显示为根据，而家庭在这个国家中发展成市民社会就以这一根据为前提，那么有这种发展时，前面作为结果出现的国家就是作为根据显明并在发展中被预设的国家。

~~~text
∀(S, F, C : 𝒰) (appearsAsResult, shownAsGround : S → Prop) (developmentWithin : F → C → S → Prop) (presupposedBy : S → F → C → Prop) . (∀(s : S) . appearsAsResult(s) ⟶ shownAsGround(s)) ⟶ (∀(s : S) (f : F) (c : C) . shownAsGround(s) ⟶ developmentWithin(f,c,s) ⟶ presupposedBy(s,f,c)) ⟶ ∀(s : S) . appearsAsResult(s) ⟶ (∃(f : F) (c : C) . developmentWithin(f,c,s)) ⟶ shownAsGround(s) ∧ (∃(f : F) (c : C) . developmentWithin(f,c,s) ∧ presupposedBy(s,f,c))
~~~

**范围**　附释明说在科学概念的进程中和在现实中。第一项前提限于从直接的伦理生活经市民社会的分化到国家的这一展开。国家在其中显为根据是黑格尔所说的结果。

## 国家在习俗和个人自觉活动中的存在

[§257，初印本 241 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P257>)

> Der Staat ist die Wirklichkeit der sittlichen Idee

黑格尔在国家的规定中写进意志对自己的认识以及照此实行的活动。国家在习俗中有直接的存在，经由个人的自我意识、知识和活动又有中介的存在。

### 1371

概念与条件　[`customAndTheActivityOfIndividuals`](../../PhilosophyLean/HegelSpiritRight.lean#L5263)

按第 257 节对国家的规定，国家在习俗中有直接存在，在成员自觉的知识和活动中有中介的存在，成员又以其心志在国家中有实体性的自由。若有这样的成员，这些规定所说的就是同一国家。

~~~text
∀(S, I : 𝒰) (ethicalState, immediateExistenceInCustom : S → Prop) (memberOf, mediatesByKnowingAndActing, findsSubstantialFreedomIn : I → S → Prop) . (∀(s : S) . ethicalState(s) ⟶ immediateExistenceInCustom(s)) ⟶ (∀(s : S) (i : I) . ethicalState(s) ⟶ memberOf(i,s) ⟶ mediatesByKnowingAndActing(i,s) ∧ findsSubstantialFreedomIn(i,s)) ⟶ ∀(s : S) . ethicalState(s) ⟶ (∃(i : I) . memberOf(i,s)) ⟶ immediateExistenceInCustom(s) ∧ (∃(i : I) . mediatesByKnowingAndActing(i,s) ∧ findsSubstantialFreedomIn(i,s))
~~~

**范围**　黑格尔把国家写作伦理理念的现实，又称它是个人活动的本质、目的和产物。式中「有实体性的自由」一项包括原文所说的心志。

## 以保护财产和个人自由规定国家所得的推论

[§258 及附释，初印本 241–242 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P258>)

> Wenn der Staat mit der bürgerlichen Gesellschaft verwechselt

附释开头检讨一种规定。若把保障财产和人身自由当成国家的目的，个人利益就是联合的终点，是否成为国家成员也就听凭个人选择。黑格尔在节文中把成为国家成员列为个人最高的义务。

### 1372

推论　[`theInferenceAboutOptionalMembership`](../../PhilosophyLean/HegelSpiritRight.lean#L5277)

按黑格尔在附释中批评的国家观，若把国家的规定归结为对财产和个人自由的保护，个人本身的利益便成了最后目的。若以这种利益为最后目的又使加入国家成为随意之事，前面的规定就带来这一后果。

~~~text
∀(S : 𝒰) (reducesStateToProtection, privateInterestFinal, membershipOptional : S → Prop) . (∀(s : S) . reducesStateToProtection(s) ⟶ privateInterestFinal(s)) ⟶ (∀(s : S) . privateInterestFinal(s) ⟶ membershipOptional(s)) ⟶ ∀(s : S) . reducesStateToProtection(s) ⟶ privateInterestFinal(s) ∧ membershipOptional(s)
~~~

**范围**　变量指这里所议的国家观。附释把上述归结放在国家同市民社会混同的情形下说。本节正文刚把成为国家成员称为个人的最高义务。

## 黑格尔论卢梭的意志原则

[§258 附释，初印本 243 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P258>)

> Rousseau

黑格尔肯定卢梭把意志立为国家原则。接下来他批评由单个意志出发来理解普遍意志，认为这样便只得到从各人有意识的意志产生的共同意志。这里重建黑格尔的评述。

### 1373

推论　[`hegelOnTheGeneralWillInRousseau`](../../PhilosophyLean/HegelSpiritRight.lean#L5289)

按黑格尔在这里对卢梭的解读，若以意志为原则又把普遍意志理解成个别意志中的共同之处便使联合成为契约，而契约以同意为根据，那么这样理解的联合便具有契约形式且有赖于同意。

~~~text
∀(T : 𝒰) (takesWillAsPrinciple, commonElementOfIndividualWills, contractualUnion, dependsOnConsent : T → Prop) . (∀(t : T) . takesWillAsPrinciple(t) ⟶ commonElementOfIndividualWills(t) ⟶ contractualUnion(t)) ⟶ (∀(t : T) . contractualUnion(t) ⟶ dependsOnConsent(t)) ⟶ ∀(t : T) . takesWillAsPrinciple(t) ⟶ commonElementOfIndividualWills(t) ⟶ contractualUnion(t) ∧ dependsOnConsent(t)
~~~

**范围**　黑格尔先肯定卢梭把意志立为国家原则，再就如何规定普遍意志提出批评。这里的卢梭是第 258 节附释中的卢梭，式中只重建这一评价所用的推论。

## 国家作为具体自由的现实

[§260，初印本 251 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P260>)

> die Wirklichkeit der konkreten Freiheit

个人和特殊利益在家庭与市民社会中获得充分发展及其权利的承认。个人又知道并意欲普遍者，以它为自己的目的而行动。黑格尔逐面说明这两个环节怎样同时进入普遍目的的实行。

### 1374

概念与条件　[`theDevelopmentOfParticularInterests`](../../PhilosophyLean/HegelSpiritRight.lean#L5234)

按第 260 节，在具体自由实现的国家中，有成员便有同一个人，特殊利益得到发展、权利得到承认，也自觉地为普遍目的行动。

~~~text
∀(I, S : 𝒰) (concreteFreedom : S → Prop) (member, particularInterestsDevelop, rightAcknowledged, knowinglyActsForWhole : I → S → Prop) . (∀(s : S) (i : I) . concreteFreedom(s) ⟶ member(i,s) ⟶ particularInterestsDevelop(i,s) ∧ rightAcknowledged(i,s)) ⟶ (∀(s : S) (i : I) . concreteFreedom(s) ⟶ member(i,s) ⟶ knowinglyActsForWhole(i,s)) ⟶ ∀(s : S) . concreteFreedom(s) ⟶ (∃(i : I) . member(i,s)) ⟶ (∃(i : I) . particularInterestsDevelop(i,s) ∧ rightAcknowledged(i,s) ∧ knowinglyActsForWhole(i,s))
~~~

**范围**　前一层明确点出家庭和市民社会。后文说过渡到普遍利益，认识到它就是自己的实体性精神，并意愿它、为之活动。取同一成员以保留前后的主语。

### 1375

概念与条件　[`theParticularInTheActualityOfTheUniversal`](../../PhilosophyLean/HegelSpiritRight.lean#L5250)

若普遍者得以实行至少须有人带着特殊利益、知识和意愿参与，而在参与者中有前两项的都没有相应意愿，那么这里所说的实行便没有发生。

~~~text
∀(S, I : 𝒰) (universalCarriedOut : S → Prop) (contributes, interested, knows, wills : I → S → Prop) . (∀(s : S) . universalCarriedOut(s) ⟶ (∃(i : I) . contributes(i,s) ∧ interested(i,s) ∧ knows(i,s) ∧ wills(i,s))) ⟶ ∀(s : S) . (∀(i : I) . contributes(i,s) ⟶ interested(i,s) ⟶ knows(i,s) ⟶ ¬wills(i,s)) ⟶ ¬universalCarriedOut(s)
~~~

**范围**　本节明说普遍者不能离开特殊的利益、知识与意愿而有效并得到实行。式中只取有这样的参与者这一最低要求。末句才由此说近代国家原则的力量与深度。

## 个人在同一关系中对国家有权利和义务

[§§155、261 及附释，初印本 164、251–253 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P261>)

> daß sie insofern Pflichten gegen ihn haben

第 261 节回指第 155 节。国家的力量在普遍目的与个人特殊利益的统一。成员对国家负有义务时也有权利，附释在下文用父子及公民的关系落实这项规定。

### 1376

概念与条件　[`theSameRelationOfDutyAndRight`](../../PhilosophyLean/HegelSpiritRight.lean#L1122)

若个人对国家负有义务时在这一关系中同时有权利，那么只要在某项关系中负有义务，就有义务的内容和权利的内容，都属于这一关系中的这个人。

~~~text
∀(I, R, D : 𝒰) (dutyIn, rightIn : I → R → D → Prop) . (∀(i : I) (r : R) (d : D) . dutyIn(i,r,d) ⟶ (∃(e : D) . rightIn(i,r,e))) ⟶ ∀(i : I) (r : R) . (∃(d : D) . dutyIn(i,r,d)) ⟶ (∃(d, e : D) . dutyIn(i,r,d) ∧ rightIn(i,r,e))
~~~

**范围**　第 261 节回指第 155 节。附释用「同一关系」说明统一，接着谈内容上的不同。式中固定人和关系，义务与权利的内容分别取值。

## 附释论奴隶的句子所限的范围

[§261 附释，初印本 253 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P261>)

> Sklaven haben deswegen keine Pflichten

在以人身自由为权利和义务的一个共同原则之后，黑格尔才说奴隶没有权利，也就没有这里所说的义务。这句另有括注，明说此处没有谈宗教上的义务。

### 1377

推论　[`theRestrictionOnTheSentenceAboutSlaves`](../../PhilosophyLean/HegelSpiritRight.lean#L5303)

依这段论证，若照黑格尔这里的说法，奴隶没有权利，而有本段所说的义务就须有权利，那么就没有一项本段范围内的义务可归给奴隶。

~~~text
∀(I, D : 𝒰) (slave, enjoysRights : I → Prop) (duty : I → D → Prop) (inScope : D → Prop) . (∀(i : I) . slave(i) ⟶ ¬enjoysRights(i)) ⟶ (∀(i : I) (d : D) . inScope(d) ⟶ duty(i,d) ⟶ enjoysRights(i)) ⟶ ∀(i : I) . slave(i) ⟶ ¬(∃(d : D) . inScope(d) ∧ duty(i,d))
~~~

**范围**　原文先说人身自由是权利和义务的一个原则，随即写出这句话并注明此处不谈宗教义务。这里所说义务的范围由这句附带说明限定。实际强加的劳动另属事实层面。

## 儿子与公民各自所得和所负

[§261 附释，初印本 252–254 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P261>)

> in der Familie hat der Sohn

在一个具体关系中，权利与义务可以分属不同的内容。黑格尔从儿子对父亲的义务写到公民履行职分时所得的保护，又把个人作为全体一员的自觉和国家依靠这种活动维持自身连在一起。

### 1378

概念与条件　[`differentContentsWithinOneRelation`](../../PhilosophyLean/HegelSpiritRight.lean#L5315)

在同一关系中，若有一项义务的内容并非这名当事人的权利内容，而他在此关系中又确有权利，那么便有内容相异的义务和权利。

~~~text
∀(I, R, D : 𝒰) (dutyIn, rightIn : I → R → D → Prop) . ∀(i : I) (r : R) . (∃(d : D) . dutyIn(i,r,d) ∧ ¬rightIn(i,r,d)) ⟶ (∃(e : D) . rightIn(i,r,e)) ⟶ (∃(d, e : D) . dutyIn(i,r,d) ∧ rightIn(i,r,e) ∧ d ≠ e)
~~~

**范围**　黑格尔举儿子对父亲、公民对君主和政府为例。式中把内容有别取作有一项义务的内容不属于当事人的权利内容。其余各项怎样相应，式中留开。

### 1379

概念与条件　[`theCitizenInTheFulfilmentOfDuty`](../../PhilosophyLean/HegelSpiritRight.lean#L5327)

若依第 261 节附释，个人在履行对国家的义务时也作为公民得到保护、意识到自己的成员资格，而国家又靠这样的活动维持，那么有这样的履行时，得到保护并有这种自觉的个人也参与维持这个国家。

~~~text
∀(I, S : 𝒰) (performsDuty, protectedAsCitizen, awareOfMembership, helpsMaintain : I → S → Prop) . (∀(i : I) (s : S) . performsDuty(i,s) ⟶ protectedAsCitizen(i,s) ∧ awareOfMembership(i,s)) ⟶ (∀(i : I) (s : S) . performsDuty(i,s) ⟶ helpsMaintain(i,s)) ⟶ ∀(s : S) . (∃(i : I) . performsDuty(i,s)) ⟶ (∃(i : I) . protectedAsCitizen(i,s) ∧ awareOfMembership(i,s) ∧ helpsMaintain(i,s))
~~~

**范围**　这里取附释结尾为国家承担的给付与事务。所受保护及于人身和财产。原文还谈到对特殊福利的照顾以及个人感觉自己是这个整体的一员。

## 政治信任在家庭和市民社会中的制度基础

[§§262–265，初印本 254–255 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P265>)

> die feste Basis des Staats

个人在家庭和市民社会的许多关系中谋求自己的特殊利益，也在其中办理共同的事务。这些制度使特殊自由获得现实。第 265 节正据此说到国家的基础、个人的信任与公共自由。

### 1380

推论　[`institutionsAndPoliticalConfidence`](../../PhilosophyLean/HegelSpiritRight.lean#L5341)

依第 265 节，若前文所述制度使特殊自由合理地实现，由此成为个人信任国家的基础和公共自由的支柱，那么有这样的制度时，特殊自由的实现、信任的基础和公共自由的支柱就在同一些制度中。

~~~text
∀(S, B : 𝒰) (institutionsOf, realizeParticularFreedom, basisOfTrust, pillarsOfPublicFreedom : B → S → Prop) . (∀(b : B) (s : S) . institutionsOf(b,s) ⟶ realizeParticularFreedom(b,s)) ⟶ (∀(b : B) (s : S) . institutionsOf(b,s) ⟶ realizeParticularFreedom(b,s) ⟶ basisOfTrust(b,s) ∧ pillarsOfPublicFreedom(b,s)) ⟶ ∀(s : S) . (∃(b : B) . institutionsOf(b,s)) ⟶ (∃(b : B) . realizeParticularFreedom(b,s) ∧ basisOfTrust(b,s) ∧ pillarsOfPublicFreedom(b,s))
~~~

**范围**　第 262 至 264 节说的是家庭与市民社会两领域中的制度。个人在制度中有本质的自我意识，又在同业团体中有面向共同目的的活动。这里承接「这些制度」一语。

## 爱国心在日常关系中成为习惯

[§§267–269，初印本 255–257 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P268>)

> das zur Gewohnheit gewordene Wollen

个人知道自己的根本利益和特殊利益保存在国家的目的里。黑格尔把这种信任、成为习惯的意愿叫作政治心志，指出它从现有制度和人们合乎这些制度的行动中产生。

### 1381

推论　[`patriotismInOrdinaryLife`](../../PhilosophyLean/HegelSpiritRight.lean#L5356)

若政治心志以制度为根据，表现为日常关系中习以为常的信任，这种日常心志又使人愿意在非常时刻尽力，那么具备这种政治心志就有上述制度根据和非常时刻尽力的意愿。

~~~text
∀(I, S : 𝒰) (politicalDisposition, groundedInInstitutions, habitualTrust, readinessForExceptionalEffort : I → S → Prop) . (∀(i : I) (s : S) . politicalDisposition(i,s) ⟶ groundedInInstitutions(i,s) ∧ habitualTrust(i,s)) ⟶ (∀(i : I) (s : S) . habitualTrust(i,s) ⟶ readinessForExceptionalEffort(i,s)) ⟶ ∀(i : I) (s : S) . politicalDisposition(i,s) ⟶ groundedInInstitutions(i,s) ∧ readinessForExceptionalEffort(i,s)
~~~

**范围**　信任指意识到自身的实体性利益和特殊利益都保存在国家目的之中。附释循日常生活中的习惯说到非常努力的意愿。末项保留为意愿。

## 国家行动所据的目的、原则和情形

[§§269–270，初印本 257–258 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> der bestimmten Kenntnis derselben

第 269 节展开不同职能和权力。第 270 节回到国家的普遍目的及其分化，继而说国家知道自己意欲什么。行动涉及现有情形和关系，还须对这些情形和关系有确定的认识。

### 1382

概念与条件　[`theStatesKnowledgeOfCircumstances`](../../PhilosophyLean/HegelSpiritRight.lean#L5374)

依第 270 节，国家按照知晓的目的、原则和法律行动。又因涉及现实情形时要有对这些情形的确定认识，所以对同一行动，既有前述目的和法律的根据，也有对它所涉及的每项情形的了解。

~~~text
∀(S, A, C : 𝒰) (actionOf, byKnownEndsAndLaws : A → S → Prop) (concerns : A → C → Prop) (knowsCircumstances : S → C → Prop) . (∀(a : A) (s : S) . actionOf(a,s) ⟶ byKnownEndsAndLaws(a,s)) ⟶ (∀(a : A) (s : S) (c : C) . actionOf(a,s) ⟶ concerns(a,c) ⟶ knowsCircumstances(s,c)) ⟶ ∀(a : A) (s : S) . actionOf(a,s) ⟶ byKnownEndsAndLaws(a,s) ∧ (∀(c : C) . concerns(a,c) ⟶ knowsCircumstances(s,c))
~~~

**范围**　第 269 节说到不同权力及其职能。第 270 节从国家目的和权力的分化写到知道并意欲自身的精神。末项用「就其行为涉及现有的情形和关系而言」限定。

**相关校读证明**　[GPR.theCommunityAndItsTeaching](../companion/GPR.md#s6)

## 法律和义务在宗教意识中的根据

[§270 附释，初印本 259–261 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> die höchste Bewährung

附释在谈宗教为基础时，先写宗教意识怎样把国家、法律和义务联系到上帝这一绝对的根据，因而获得最高的确证和约束力。紧接着黑格尔转到国家的存在和组织怎样取得具体规定。

### 1383

概念与条件　[`lawsAndDutiesInReligiousConsciousness`](../../PhilosophyLean/HegelSpiritRight.lean#L5387)

就黑格尔此处描述的宗教关系说，法律和义务都联系到绝对根据，在这样的关系中对意识才有最高的确证和约束力。依此，法律或义务在这种意识中便有这两项规定。

~~~text
∀(X : 𝒰) (law, duty, relatedToAbsolute, highestConfirmation, highestBindingForce : X → Prop) . (∀(x : X) . (law(x) ∨ duty(x)) ⟶ relatedToAbsolute(x)) ⟶ (∀(x : X) . (law(x) ∨ duty(x)) ⟶ relatedToAbsolute(x) ⟶ highestConfirmation(x) ∧ highestBindingForce(x)) ⟶ ∀(x : X) . (law(x) ∨ duty(x)) ⟶ highestConfirmation(x) ∧ highestBindingForce(x)
~~~

**范围**　此处的主词还包括国家。公式取法律和义务两项，范围限于把一切联系到上帝这一无条件的根据来把握的意识。下文接着说明基础一词的范围，写国家及其组织怎样取得确定的存在。

## 归属一个教会团体和在内心信什么

[§270 附释，初印本 263 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> zu einer Kirchengemeinde

在说到国家应当给宗教共同体以保护之后，黑格尔写到国家可以要求成员归属某个教会团体。他随即限定，这一要求所及的是加入团体，在内心表象中相信什么留给本人。

### 1388

概念与条件　[`belongingToACommunityAndInnerBelief`](../../PhilosophyLean/HegelSpiritRight.lean#L5450)

若履行黑格尔这里所说的要求意味着归属某个教会团体，国家又不能过问所信内容中属于内在表象的方面，那么满足这一要求的国家成员有所属的团体，国家对他所信的内在内容仍受上述限制。

~~~text
∀(I, C : 𝒰) (memberOfState, fulfilsAffiliation : I → Prop) (belongsTo, stateMayDetermineInnerContent : I → C → Prop) . (∀(i : I) . memberOfState(i) ⟶ fulfilsAffiliation(i) ⟶ (∃(c : C) . belongsTo(i,c))) ⟶ (∀(i : I) (c : C) . memberOfState(i) ⟶ belongsTo(i,c) ⟶ ¬stateMayDetermineInnerContent(i,c)) ⟶ ∀(i : I) . memberOfState(i) ⟶ fulfilsAffiliation(i) ⟶ (∃(c : C) . belongsTo(i,c) ∧ ¬stateMayDetermineInnerContent(i,c))
~~~

**范围**　原文在要求国家成员归属教会团体之后补了「任一团体」。式中先说履行了这项要求，才推出实际有所归属。接下来黑格尔说有组织而强大的国家可以宽容的情形。

## 教会团体进入世俗关系

[§270 附释，初印本 263–265 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> die kirchliche Gemeinde Eigentum besitzt

教会团体有财产，举行礼拜，也有人为团体服务。黑格尔逐项指出，团体在这些方面进入世俗关系，因而处于国家法律之下。内在的信念和教义作为教导的问题在下文另论。

### 1386

推论　[`theCommunitysPropertyAndItsOutwardActs`](../../PhilosophyLean/HegelSpiritRight.lean#L5424)

若教会团体因占有财产、从事礼拜活动、有人为团体服务而进入世俗关系，这些关系又属国家法律所及，那么具备这些情形的团体就在这些方面进入世俗关系、受国家法律管辖。

~~~text
∀(C : 𝒰) (holdsProperty, conductsWorship, hasMinisters, worldlyRelations, underStateLaw : C → Prop) . (∀(c : C) . holdsProperty(c) ⟶ conductsWorship(c) ⟶ hasMinisters(c) ⟶ worldlyRelations(c)) ⟶ (∀(c : C) . worldlyRelations(c) ⟶ underStateLaw(c)) ⟶ ∀(c : C) . holdsProperty(c) ⟶ conductsWorship(c) ⟶ hasMinisters(c) ⟶ worldlyRelations(c) ∧ underStateLaw(c)
~~~

**范围**　初印本这句话从第 263 页末跨过长脚注到第 265 页。适用法律只就所列外在关系说。关于内在表象的内容，第 263 页上文已说明限制。

## 贵格会、再洗礼派的宣誓和服役

[§270 附释脚注，初印本 263–264 页](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=288>)

> Tausch gegen andere Leistung

黑格尔先谈贵格会、再洗礼派等在私人交往中获免宣誓，再谈保卫国家的直接义务可以怎样由另一种给付替代。脚注把能容纳这种例外同团体的人数及国家的力量联系起来。

### 1384

概念与条件　[`substitutionForDirectService`](../../PhilosophyLean/HegelSpiritRight.lean#L5398)

若为某项直接义务而作的一项认可的替代给付算作间接履行，那么确有为这项义务而作的替代给付时，就有该义务的间接履行。

~~~text
∀(I, D, P : 𝒰) (directDuty : D → Prop) (substitutesFor : P → D → Prop) (renders : I → P → Prop) (fulfilsIndirectly : I → D → Prop) . (∀(i : I) (p : P) (d : D) . directDuty(d) ⟶ substitutesFor(p,d) ⟶ renders(i,p) ⟶ fulfilsIndirectly(i,d)) ⟶ ∀(i : I) (d : D) . directDuty(d) ⟶ (∃(p : P) . substitutesFor(p,d) ∧ renders(i,p)) ⟶ fulfilsIndirectly(i,d)
~~~

**范围**　第 270 节的脚注说到贵格会、再洗礼派等。先谈私人交往中获免宣誓，再谈保卫国家的义务以其他给付相抵。式中只取后一层，给付可否相抵作为条件。

## 承认犹太人的市民权利与法权人格的自觉

[§270 脚注，初印本 264–265 页，参 §209](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=289>)

> zuallererst Menschen sind

黑格尔反对以犹太人遭指责的分离状态为拒绝其市民权利的理由。他从人之为人谈起，接着写权利获承认如何促成人自觉地把自己看作市民社会中的法权人格。排除本身可能延续被指责的分离。

### 1385

概念与条件　[`civilRightsAndTheSenseOfBeingALegalPerson`](../../PhilosophyLean/HegelSpiritRight.lean#L5411)

按黑格尔在论犹太人市民权利的脚注中所作的推论，若已给予的权利使人自觉作为法权人格在市民社会中有效，而这种自觉又带来思想方式和心志上的调和，那么给予权利就经由这种自觉而达到他所期待的调和。

~~~text
∀(I : 𝒰) (civilRightsGranted, feelsRecognizedAsLegalPerson, accordInDisposition : I → Prop) . (∀(i : I) . civilRightsGranted(i) ⟶ feelsRecognizedAsLegalPerson(i)) ⟶ (∀(i : I) . feelsRecognizedAsLegalPerson(i) ⟶ accordInDisposition(i)) ⟶ ∀(i : I) . civilRightsGranted(i) ⟶ feelsRecognizedAsLegalPerson(i) ∧ accordInDisposition(i)
~~~

**范围**　脚注明引第 209 节「首先是人」，又说对其他每个公民也有这种调和的要求。式中把他预期的两层作用写成条件。前项是已经给予的市民权利。

**相关校读证明**　[GPR.humanStandingAndCivilRights](../companion/GPR.md#s7) · [GPR.theEffectOfExclusion](../companion/GPR.md#s8)

## 教义作为公开的教导

[§270 附释，初印本 265–266、268–269 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> als Lehre vielmehr Äußerung

黑格尔先把良心和内心的确信放在国家管辖之外，又指出教义作为教导已经取得表达。涉及伦理和理性的客观原则时，教会的教导因其内容同国家的规定发生联系。

### 1387

推论　[`teachingAsAnExpression`](../../PhilosophyLean/HegelSpiritRight.lean#L5437)

若教义作为教导就是一种表达，且教会在表达涉及伦理和理性的客观原则时便进入国家的领域，那么涉及这些原则的教导就是既有表达又进入这一领域。

~~~text
∀(T : 𝒰) (churchTeaching, expression, concernsEthicalPrinciples, entersSphereOfState : T → Prop) . (∀(t : T) . churchTeaching(t) ⟶ expression(t)) ⟶ (∀(t : T) . churchTeaching(t) ⟶ expression(t) ⟶ concernsEthicalPrinciples(t) ⟶ entersSphereOfState(t)) ⟶ ∀(t : T) . churchTeaching(t) ⟶ concernsEthicalPrinciples(t) ⟶ expression(t) ∧ entersSphereOfState(t)
~~~

**范围**　第 268 页还提到有些教会只有礼拜，有些以礼拜为主而教导居次。式中保留已经从事教导和所教内容涉及这些原则两项条件。

## 教会自身的分立与国家取得自己的形式

[§270 附释，初印本 272–273 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P270>)

> die kirchliche Seite in sich selbst zur Trennung kommt

附释末尾追述，国家要作为自知的伦理现实出现，须能同信仰和权威的形式区别开。黑格尔在这里把教会自身发生的分立看作这种区别得以显现的条件。

### 1389

推论　[`theDivisionWithinTheEcclesiasticalSphere`](../../PhilosophyLean/HegelSpiritRight.lean#L5463)

若国家要成为自知的伦理现实，须区别于权威和信仰的形式，而这种区别又只有教会方面自身发生分立才显出，那么依黑格尔这两项判断，成为这里所说的国家就以这种分立为必要条件。

~~~text
∀(S : 𝒰) (stateAsSelfKnowingEthicalActuality, distinctFromFormOfBelief, ecclesiasticalDivision : S → Prop) . (∀(s : S) . stateAsSelfKnowingEthicalActuality(s) ⟶ distinctFromFormOfBelief(s)) ⟶ (∀(s : S) . distinctFromFormOfBelief(s) ⟶ ecclesiasticalDivision(s)) ⟶ ∀(s : S) . stateAsSelfKnowingEthicalActuality(s) ⟶ ecclesiasticalDivision(s)
~~~

**范围**　取第 270 节附释结尾的两个必要条件。第二项按「只有……才」的方向写。黑格尔接着说，正是越出各特殊教会，国家才取得并实现思想的普遍性。

## 每一项国家权力内其余环节的作用

[§§271–272、275，初印本 273–274、282 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P272>)

> die anderen Momente in sich wirksam

第 272 节说，合理的宪制使国家的活动依概念分化，每一权力内部又有另外那些环节的活动。第 275 节讲君权时，随即在君权之内写出法律、商议和最后决定。

### 1390

概念与条件　[`theOtherMomentsWithinAPower`](../../PhilosophyLean/HegelSpiritRight.lean#L5481)

就第 272 节所说的合理宪制中的权力而言，若每项权力都含有其余环节在其中活动，那么只要有别于这项权力所特有的环节，就有这样的环节在该权力内部起作用。

~~~text
∀(P, M : 𝒰) (power : P → Prop) (constitutionalMoment : M → Prop) (properTo, operativeWithin : M → P → Prop) . (∀(p : P) (m : M) . power(p) ⟶ constitutionalMoment(m) ⟶ ¬properTo(m,p) ⟶ operativeWithin(m,p)) ⟶ ∀(p : P) . power(p) ⟶ (∃(m : M) . constitutionalMoment(m) ∧ ¬properTo(m,p)) ⟶ (∃(m : M) . constitutionalMoment(m) ∧ ¬properTo(m,p) ∧ operativeWithin(m,p))
~~~

**范围**　原文在这个意义上说每一项权力自身都是全体。第 275 节明引此处，在君权内部列出宪制和法律的普遍性、商议与最后决定。

## 各项权力取得绝对独立时的后果

[§272 附释，初印本 275–276 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P272>)

> Selbständigkeit der Gewalten

附释肯定权力有确定的区别，接着分析把它们理解为各自绝对独立的结果。黑格尔追述这些权力怎样相互抵触，以及国家的统一在这种条件下只能怎样维持或重建。

### 1391

推论　[`absoluteIndependenceOfThePowers`](../../PhilosophyLean/HegelSpiritRight.lean#L5518)

依第 272 节附释所列后果，各项权力彼此绝对独立便会有国家破碎或一种权力使另一种从属于自己的斗争。在国家仍维持存在的条件下，就剩下后一个后果。

~~~text
∀(S : 𝒰) (powersAbsolutelyIndependent, stateDestroyed, stateContinues, struggleForSubordination : S → Prop) . (∀(s : S) . powersAbsolutelyIndependent(s) ⟶ (stateDestroyed(s) ∨ struggleForSubordination(s))) ⟶ (∀(s : S) . stateContinues(s) ⟶ ¬stateDestroyed(s)) ⟶ ∀(s : S) . powersAbsolutelyIndependent(s) ⟶ stateContinues(s) ⟶ struggleForSubordination(s)
~~~

**范围**　黑格尔先肯定权力划分所含的区别，再批评把区别理解成绝对独立。他自己以行政权和立法权为例。第一项前提转述附释末尾的判断。

## 已有宪制的变更与民族自我意识的教养

[§§273 附释、274，初印本 280–281 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P274>)

> Bildung des Selbstbewußtseins

问及制定宪制，黑格尔先考察已经有一个国家和一种宪制的情形。这里所谓制定就是变更，变更又须在宪制所定的途径中进行。第 274 节补入这种宪制在民族自我意识中的根基。

### 1392

推论　[`constitutionalChangeInAnExistingState`](../../PhilosophyLean/HegelSpiritRight.lean#L5531)

若对已有宪制的民族说制定宪制指的是变更现有宪制，而这种变更须循合宪途径，那么在此前提下所谓制定就是变更，也须合于宪制。

~~~text
∀(P, A : 𝒰) (hasConstitution : P → Prop) (makingConstitution, altersExisting, mustFollowConstitution : A → P → Prop) . (∀(p : P) (a : A) . hasConstitution(p) ⟶ makingConstitution(a,p) ⟶ altersExisting(a,p)) ⟶ (∀(p : P) (a : A) . hasConstitution(p) ⟶ altersExisting(a,p) ⟶ mustFollowConstitution(a,p)) ⟶ ∀(p : P) (a : A) . hasConstitution(p) ⟶ makingConstitution(a,p) ⟶ altersExisting(a,p) ∧ mustFollowConstitution(a,p)
~~~

**范围**　谁来制定宪制是黑格尔在第 273 节附释中明写的问法。这里取他接着处理的已有宪制这一情形。第 274 节把具体宪制的现实性系于该民族自我意识的形态与教养。

## 君权所含的法律、商议和最后决定

[§§273、275，初印本 276–277、282 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P275>)

> das Moment der letzten Entscheidung

第 273 节列出立法、行政和君权。到第 275 节，君权本身又含有宪制与法律的普遍性、商议把特殊同普遍联系起来的活动，以及作为自我决定的最后裁断。

### 1393

概念与条件　[`theThreeMomentsOfPrincelyPower`](../../PhilosophyLean/HegelSpiritRight.lean#L1135)

依第 273、275 节，若有此处所说的君权，那么同一君权中有宪制和法律的普遍性，有把特殊关联于普遍的商议，也有最后决定。

~~~text
∀(P, S : 𝒰) (princelyPowerOf, containsUniversalLaw, containsDeliberation, containsFinalDecision : P → S → Prop) . (∀(p : P) (s : S) . princelyPowerOf(p,s) ⟶ containsUniversalLaw(p,s) ∧ containsDeliberation(p,s)) ⟶ (∀(p : P) (s : S) . princelyPowerOf(p,s) ⟶ containsFinalDecision(p,s)) ⟶ ∀(s : S) . (∃(p : P) . princelyPowerOf(p,s)) ⟶ (∃(p : P) . princelyPowerOf(p,s) ∧ containsUniversalLaw(p,s) ∧ containsDeliberation(p,s) ∧ containsFinalDecision(p,s))
~~~

**范围**　第 273 节分出立法权、行政权和君权。第 275 节既把最后决定说成君权特有的原则，又把它列作君权内部的三个环节之一。这里取后一层。

## 国家的职务与履行职务的人

[§§276–278，初印本 282–283 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P277>)

> allgemeinen und objektiven Qualitäten

第 276 节先从国家统一说明各项职能的关系。国家的职务要由个人执行，联系职务与这个人的却是一般的客观素质。这一点在第 278 节同国家职能的最后根据连在一起。

### 1394

概念与条件　[`publicBusinessAndTheOfficeHolder`](../../PhilosophyLean/HegelSpiritRight.lean#L5545)

若办理国家职务的个人凭其普遍、客观的素质与职务相联系，国家职务又不能成为私有财产，那么确有人办这项公务时，就有以这种素质同职务相联而不私人占有职务的承办者。

~~~text
∀(I, O : 𝒰) (publicBusiness : O → Prop) (conducts, linkedByObjectiveQualities, privatelyOwns : I → O → Prop) . (∀(i : I) (o : O) . publicBusiness(o) ⟶ conducts(i,o) ⟶ linkedByObjectiveQualities(i,o)) ⟶ (∀(o : O) . publicBusiness(o) ⟶ ∀(i : I) . ¬privatelyOwns(i,o)) ⟶ ∀(o : O) . publicBusiness(o) ⟶ (∃(i : I) . conducts(i,o)) ⟶ (∃(i : I) . conducts(i,o) ∧ linkedByObjectiveQualities(i,o) ∧ ¬privatelyOwns(i,o))
~~~

**范围**　第 276 节从国家的统一说各项职能。第 277 节把职务本身归于国家，再说它同经办人的联系。排除私有是本节末句的判断，作为第二项前提保留。

## 对内主权、君主的个人形态与继承

[§§278–281 及附释，初印本 283–293 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P279>)

> das Letzte der Entscheidung

§278 把各项职能追到国家的统一，§279 从最后决定的主体性说到君主个人。由此人被指定为君主到出生与世袭，黑格尔用直接性与自然性的过渡来说明。§281 的附释还交代防止派系争夺在这段论证中的位置。

### 1395

概念与条件　[`public_functions`](../../PhilosophyLean/HegelSpiritRight.lean#L5563)

按 §278 的两项限定，国家职能逐项都不独立自存，也都不以个人的特殊意志为最后根据，等价于对全部职能分别作出这两项限定。

~~~text
∀(A : 𝒰) (office, independent, privateWill : A → Prop) . InternalSovereignty(office, independent, privateWill) ↔ (∀(i : A) . office(i) ⟶ ¬independent(i)) ∧ (∀(i : A) . office(i) ⟶ ¬privateWill(i))
~~~

**范围**　黑格尔把各项职能的最终根源放在国家的统一中。式中只展开「既不……也不……」所及的范围。

### 1396

推论　[`decisive_subject`](../../PhilosophyLean/HegelSpiritRight.lean#L5579)

若有最后决定这一环节，凡起最后决定作用的环节都具有人格形式，而具有人格形式的环节都体现于一个人，那么便有一个人体现了具有人格形式的最后决定环节。

~~~text
∀(A, X : 𝒰) (decisive, personal : X → Prop) (embodies : A → X → Prop) . (∃(m : X) . decisive(m)) ⟶ (∀(m : X) . decisive(m) ⟶ personal(m)) ⟶ (∀(m : X) . personal(m) ⟶ (∃(a : A) . embodies(a, m))) ⟶ (∃(a : A) (m : X) . decisive(m) ∧ personal(m) ∧ embodies(a, m))
~~~

**范围**　§279 还说，宪制的各环节都有自己的独立形态。这里只写从人格到具体的人的存在条件，人数的唯一性另须说明。

### 1397

推论　[`birth`](../../PhilosophyLean/HegelSpiritRight.lean#L5593)

就国家意志最后的自我而言，若君主是直接的个体，这一直接性带有自然的规定，这里的自然规定又落实为出生，那么君主因出生而被指定。

~~~text
∀(A : 𝒰) (monarch, immediate, natural, byBirth : A → Prop) . (∀(a : A) . monarch(a) ⟶ immediate(a)) ⟶ (∀(a : A) . immediate(a) ⟶ natural(a)) ⟶ (∀(a : A) . natural(a) ⟶ byBirth(a)) ⟶ (∀(a : A) . monarch(a) ⟶ byBirth(a))
~~~

**范围**　§280 把从纯粹自决到存在的直接性和自然性的过渡称为思辨性质的过渡。式中各步均列作前提。

### 1398

推论　[`vacancy`](../../PhilosophyLean/HegelSpiritRight.lean#L5607)

若每逢王位空缺，继承次序都已确定，且这种确定能使各派免于争夺空缺的王位，则没有一次空缺伴有派系争位。

~~~text
∀(X : 𝒰) (vacant, fixed, rivalry : X → Prop) . (∀(x : X) . vacant(x) ⟶ fixed(x)) ⟶ (∀(x : X) . vacant(x) ⟶ fixed(x) ⟶ ¬rivalry(x)) ⟶ ¬(∃(x : X) . vacant(x) ∧ rivalry(x))
~~~

**范围**　第二个条件是黑格尔对这种安排的效果所作的判断。他在 §281 附释把防止争位列作后果。

### 1399

推论　[`different_consequences`](../../PhilosophyLean/HegelSpiritRight.lean#L5622)

把可从人民福祉经某个可用中项引出的判断称为这里的结论。若世袭可以这样推出，又有可用的中项引出不同的判断，世袭便是可得的结论之一，结论并不唯一。

~~~text
∀(A, X : 𝒰) (admissible : X → Prop) (yields : X → A → Prop) (heredity : A) . Consequence(admissible, yields, heredity) ⟶ (∃(m : X) (a : A) . admissible(m) ∧ yields(m, a) ∧ a ≠ heredity) ⟶ Consequence(admissible, yields, heredity) ∧ ¬(∀(a : A) . Consequence(admissible, yields, a) ⟶ a = heredity)
~~~

**范围**　§281 附释明确说还容许别的中项和后果。式中保留此项条件。末段另有黑格尔对选举君主制的讨论。

## 主权所包含的赦免权

[§282，初印本 293–294 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P282>)

> das Geschehene ungeschehen zu machen

黑格尔从主权说到赦免权，用「使既成之事归于未成」、宽恕和遗忘来讲精神的力量。

### 1400

推论　[`right_of_pardon`](../../PhilosophyLean/HegelSpiritRight.lean#L5637)

设主权者能实现黑格尔所说使已发生之事归于未发生的精神力量，由此有赦免权，而且这种实现能力专属于主权者。于是主权者有赦免权，非主权者没有上述实现能力。

~~~text
∀(A : 𝒰) (sovereign, undo, pardon : A → Prop) . (∀(a : A) . sovereign(a) ⟶ undo(a)) ⟶ (∀(a : A) . undo(a) ⟶ pardon(a)) ⟶ (∀(a : A) . undo(a) ⟶ sovereign(a)) ⟶ (∀(a : A) . sovereign(a) ⟶ pardon(a)) ∧ (∀(a : A) . ¬sovereign(a) ⟶ ¬undo(a))
~~~

**范围**　§282 以宽恕与遗忘说明这种力量。式子所记的是能力和权利的归属。

## 商议的根据与责任

[§§283–285，初印本 294–295 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P284>)

> des Beweises der Objektivität

商议机关和人员把案情、法律及根据呈交君主。黑格尔认为能就决断的客观方面提出证明，由此把责任系于商议者。

### 1401

推论　[`advice`](../../PhilosophyLean/HegelSpiritRight.lean#L5653)

设呈请裁断某一事务的商议者都要提出该事的客观根据，提出根据者须就此负责。凡经呈请的事务，都有一位商议者既呈请此事，又提出根据并为此负责。

~~~text
∀(A, X : 𝒰) (submitted, objective, accountable : A → X → Prop) . (∀(a : A) (x : X) . submitted(a, x) ⟶ objective(a, x)) ⟶ (∀(a : A) (x : X) . objective(a, x) ⟶ accountable(a, x)) ⟶ (∀(x : X) . (∃(a : A) . submitted(a, x)) ⟶ (∃(a : A) . submitted(a, x) ∧ objective(a, x) ∧ accountable(a, x)))
~~~

**范围**　依 §283，商议者可以是机关或个人。§284 把能就客观性提出证明同应负责任联系起来。

### 1402

推论　[`final_capacity`](../../PhilosophyLean/HegelSpiritRight.lean#L5668)

若就政府行为负此责任的只有商议职分，而作最后决断这一职分有别于商议职分，那么最后决断这一职分不负此责，凡负此责的职分都与之有别。

~~~text
∀(A : 𝒰) (advisory, accountable : A → Prop) (finalRole : A) . (∀(a : A) . accountable(a) ⟶ advisory(a)) ⟶ ¬advisory(finalRole) ⟶ ¬accountable(finalRole) ∧ (∀(a : A) . accountable(a) ⟶ a ≠ finalRole)
~~~

**范围**　按 §284，黑格尔据此把作为最后决断主体的君主置于这种责任之外。这里只在他所分的职分上量化。

## 君权和王位承继的客观保证

[§286 及附释，初印本 295–297 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P286>)

> jedes Glied, indem es sich für sich erhält

黑格尔把这种保证放在各环节能够各自保持其特有的权利和义务上。各自依照自己的规定而活动，同时也维持其余环节，这说明他为何在论君权的末节重提宪制的整体。

### 1403

推论　[`preservationByFulfillingOnesOwnFunction`](../../PhilosophyLean/HegelSpiritRight.lean#L5494)

依第 286 节，在有机关系中每一成员尽自己的职分就维持其他成员。于是其中不同的两项各尽其职时便彼此维持。

~~~text
∀(O : 𝒰) (member, fulfilsSphere : O → Prop) (preserves : O → O → Prop) . (∀(x, y : O) . member(x) ⟶ member(y) ⟶ x ≠ y ⟶ fulfilsSphere(x) ⟶ preserves(x,y)) ⟶ ∀(x, y : O) . member(x) ⟶ member(y) ⟶ x ≠ y ⟶ fulfilsSphere(x) ⟶ fulfilsSphere(y) ⟶ preserves(x,y) ∧ preserves(y,x)
~~~

**范围**　本节由君权的客观保证说到其余各项也有本职的权利和义务。附释用 Glied 说在完成本职时同时维持他项的成员，说明这里用「有机」的意思。

## 执行、应用和维持已有决定

[§§273、287，初印本 276–277、298 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P287>)

> Subsumtion

第 273 节先说把特殊领域和个案归入普遍者。第 287 节在这项活动中列出执行与应用君主的决定，落实和维持已有决定、法律和制度，接着交代司法权和警察权也在行政权之内。

### 1443

推论　[`carryingOutWhatHasBeenDecided`](../../PhilosophyLean/HegelSpiritRight.lean#L1151)

若执行决定和维持现有法律、制度都属于第 287 节所说的归摄工作，而这类工作属于行政权，那么这两种活动中任一种都在行政权的职分内。

~~~text
∀(A : 𝒰) (executesDecision, maintainsLawOrInstitution, subsumption, workOfGovernment : A → Prop) . (∀(a : A) . executesDecision(a) ⟶ subsumption(a)) ⟶ (∀(a : A) . maintainsLawOrInstitution(a) ⟶ subsumption(a)) ⟶ (∀(a : A) . subsumption(a) ⟶ workOfGovernment(a)) ⟶ ∀(a : A) . (executesDecision(a) ∨ maintainsLawOrInstitution(a)) ⟶ workOfGovernment(a)
~~~

**范围**　第 273 节说的是将特殊领域和个案归入普遍者。第 287 节把延续、维持已决定的事项也列入这项工作，接着把司法权和警察权包括在行政权下。执行在这里以已有决定为前提。

## 地方和行业的选举与上级确认

[§§288–289，初印本 298–299 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P288>)

> Die gemeinschaftlichen besonderen Interessen

市镇和同业团体管理自己的事务，也须照顾国家的较高利益。黑格尔把职务的委派写成成员选举同上级确认的结合。第 289 节说明政府怎样在这些事务中维护普遍利益。

### 1415

概念与条件　[`fillingOfficesOfLocalBodies`](../../PhilosophyLean/HegelSpiritRight.lean#L6565)

依第 288 节所说的一般安排，照管某一团体切身利益这一面有当事人的选举，从属于国家较高利益这一面有上级确认。兼具这两项的职务在配备时便有选举和上级确认共同参与。

~~~text
∀(O : 𝒰) (concernsParticularInterests, subordinateToState, electionInvolved, higherConfirmationInvolved : O → Prop) . (∀(o : O) . concernsParticularInterests(o) ⟶ electionInvolved(o)) ⟶ (∀(o : O) . subordinateToState(o) ⟶ higherConfirmationInvolved(o)) ⟶ ∀(o : O) . concernsParticularInterests(o) ⟶ subordinateToState(o) ⟶ electionInvolved(o) ∧ higherConfirmationInvolved(o)
~~~

**范围**　黑格尔先讲同业者或市民的信任，继而写这些团体与国家的关系。原文限定为一般而言，并列出共同选举和更高一级的确认、决定。

## 行政部门的分工和具体事务的总览

[§§198、289–290，初印本 199、299–300 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P290>)

> die Teilung der Arbeit

第 290 节明引第 198 节的分工。社会生活在地方上是具体的，政府的工作要按抽象部门来分，分开的工作还须在各级机关中重新汇成具体的总览。

### 1404

概念与条件　[`divisionOfAdministrativeWork`](../../PhilosophyLean/HegelSpiritRight.lean#L5505)

若政府分工后的各部门分别有机关办理其事，各机关的活动又须在基层和最高行政权两处汇入具体的总览，那么每一部门都有办理机关，其活动同时进入两处总览。

~~~text
∀(B, A : 𝒰) (branch : B → Prop) (handles : A → B → Prop) (inLocalOverview, inHighestOverview : A → B → Prop) . (∀(b : B) . branch(b) ⟶ (∃(a : A) . handles(a,b))) ⟶ (∀(a : A) (b : B) . handles(a,b) ⟶ inLocalOverview(a,b) ∧ inHighestOverview(a,b)) ⟶ ∀(b : B) . branch(b) ⟶ (∃(a : A) . handles(a,b) ∧ inLocalOverview(a,b) ∧ inHighestOverview(a,b))
~~~

**范围**　第 290 节明引第 198 节的分工。此处把在具体生活中治理、分门办理和再汇合说成组织行政机关的一项困难任务。公式按实现这一任务的条件来写。

## 从胜任的证明到任命

[§§291–292，初印本 300–301 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P292>)

> unter denen der Vorzug nichts absolut Bestimmbares ist

个人同特定职务的客观联系取决于对能力的了解和证明。一项职务可以有多人证明胜任。黑格尔在这里写入君主对这个人的选定和授权。

### 1405

概念与条件　[`theProofOfCapacityForOffice`](../../PhilosophyLean/HegelSpiritRight.lean#L6288)

若证明能胜任某项公务便有担任的可能，任命又要求有这一证明，那么这一职位有人获任时，便有同一个人得到任命、已证明能胜任并具备担任的资格。

~~~text
∀(I, O : 𝒰) (provedCapacity, eligible, appointed : I → O → Prop) . (∀(i : I) (o : O) . provedCapacity(i,o) ⟶ eligible(i,o)) ⟶ (∀(i : I) (o : O) . appointed(i,o) ⟶ provedCapacity(i,o)) ⟶ ∀(o : O) . (∃(i : I) . appointed(i,o)) ⟶ (∃(i : I) . appointed(i,o) ∧ provedCapacity(i,o) ∧ eligible(i,o))
~~~

**范围**　第 291 节从公务本身已有客观规定说起，把对能力的认识和证明称为客观条件，每个公民由此有进入普遍等级的可能。第 292 节才说到把这个个人同职位联系起来。

## 多人都证明具备能力时的选任

[§§291–292，初印本 300–301 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P292>)

> Die subjektive Seite

能力的证明给出可任职的范围。多人都已具备相应的条件，仍须有一项决定把特定的个人同这个职位联系起来。第 292 节从这里说明选任的主观方面。

### 1416

推论　[`appointmentAmongSeveralCapablePeople`](../../PhilosophyLean/HegelSpiritRight.lean#L6603)

就同一时间只任命一人的这一个职位说，若有几个人能够胜任，且已经作出任命，便有能胜任而没有被任到这一职位上的人。

~~~text
∀(I, O : 𝒰) (capable, appointed : I → O → Prop) . (∀(i, j : I) (o : O) . appointed(i,o) ⟶ appointed(j,o) ⟶ i = j) ⟶ ∀(o : O) . (∃(i, j : I) . capable(i,o) ∧ capable(j,o) ∧ i ≠ j) ⟶ (∃(i : I) . appointed(i,o)) ⟶ (∃(j : I) . capable(j,o) ∧ ¬appointed(j,o))
~~~

**范围**　第 292 节说从多人中选出、任命这个人，孰优并无绝对的规定。证明只取多人可任和这次任命一人，不给候选人排次序。

## 受托办理公务的义务和权利

[§§293–294，初印本 301–302 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P293>)

> Die besonderen Staatsgeschäfte

国家把具体事务交给机关办理，它的活动就是履行义务，办理这项事务也是机关的权利。第 294 节转到受任的个人，说明履行职分同保障个人生活的联系。

### 1406

概念与条件　[`theDutiesAndRightsOfOffice`](../../PhilosophyLean/HegelSpiritRight.lean#L6302)

依第 293、294 节，对处在有效任职关系中的人，有一项公务，其办理是义务，所任之事也是权利，并且在这种关系中有生活的保障。

~~~text
∀(I, O : 𝒰) (entrusted, performanceIsDuty, officeIsRight, sustenanceSecured : I → O → Prop) . (∀(i : I) (o : O) . entrusted(i,o) ⟶ performanceIsDuty(i,o) ∧ officeIsRight(i,o)) ⟶ (∀(i : I) (o : O) . entrusted(i,o) ⟶ sustenanceSecured(i,o)) ⟶ ∀(i : I) . (∃(o : O) . entrusted(i,o)) ⟶ (∃(o : O) . performanceIsDuty(i,o) ∧ officeIsRight(i,o) ∧ sustenanceSecured(i,o))
~~~

**范围**　第 293 节先说受托办理公务的机关。下节说个人同职务的联系以履行义务为条件，又由此得到特殊需要的保障，免于其他主观依附的影响。式中的任职指保持这种联系。

## 不履行公务所损及的普遍事务

[§294 附释，初印本 302–303 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P294>)

> Vertragsverhältnis

第 294 节附释把公务员同国家的关系放回它的实质内容中去看。公务员所承担的是本身具有普遍性的事务。没有尽职，受到损害的也就是这一普遍的内容。

### 1407

推论　[`failureToPerformAPublicDuty`](../../PhilosophyLean/HegelSpiritRight.lean#L6316)

若不履行公务和积极违反公务都属违背职务的行为，这种行为又侵害公务的普遍内容本身，那么这两种情况中任一种都涉及这一侵害。

~~~text
∀(A : 𝒰) (nonperformance, contraryAct, breachOfOffice, injuresUniversalContent : A → Prop) . (∀(a : A) . nonperformance(a) ⟶ breachOfOffice(a)) ⟶ (∀(a : A) . contraryAct(a) ⟶ breachOfOffice(a)) ⟶ (∀(a : A) . breachOfOffice(a) ⟶ injuresUniversalContent(a)) ⟶ ∀(a : A) . (nonperformance(a) ∨ contraryAct(a)) ⟶ injuresUniversalContent(a)
~~~

**范围**　附释明说不履行和积极侵犯都属违背职务的行为。其根据在他对公务本身的价值的理解。此处先后回指第 75、77、95 节。

## 地方的权利怎样补充上级监督

[§295，初印本 303–304 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P295>)

> von unten ergänzt

职务有隶属次序，官员向上负责。黑格尔又指出，有的细节会避开上级的监督，市镇和同业团体所享的权利使来自下方的检查也能及于这些细处。

### 1417

推论　[`supplementingSupervisionFromAbove`](../../PhilosophyLean/HegelSpiritRight.lean#L6578)

对地方权利能补充监督的那部分个别行为，若上级监督所不及的行为在市镇和同业团体权利所及的范围内，而这些权利可以牵制任意用权，那么上级监督所不及的这些行为仍有这种牵制。

~~~text
∀(A : 𝒰) (individualAct, reachedFromAbove, coveredByLocalRights, restraintOnArbitrariness : A → Prop) . (∀(a : A) . individualAct(a) ⟶ ¬reachedFromAbove(a) ⟶ coveredByLocalRights(a)) ⟶ (∀(a : A) . coveredByLocalRights(a) ⟶ restraintOnArbitrariness(a)) ⟶ ∀(a : A) . individualAct(a) ⟶ ¬reachedFromAbove(a) ⟶ restraintOnArbitrariness(a)
~~~

**范围**　本节写层级关系和责任，也写市镇、同业团体的权利。前提把范围限于后一项补充得到的行为，结论说任意用权受到牵制。

## 办事的习惯与中间等级

[§§296–297，初印本 304–305 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P297>)

> den Hauptteil des Mittelstandes

第 296 节从思想与伦理的教养、经办事务的练习写到公务中不偏激、正直和温和的习惯。第 297 节把官员放到中间等级里，接着讨论怎样避免这个等级闭锁为贵族集团。

### 1418

概念与条件　[`theFormationOfOfficialConduct`](../../PhilosophyLean/HegelSpiritRight.lean#L6590)

依第 296 节，官员在大国从事广泛的公共事务会养成办理公共事务的习惯。若他又属于第 297 节所说的中间等级，所列制度也起作用，那么对他而言，既有这种习惯，其所属等级的孤立化也受到限制。

~~~text
∀(I : 𝒰) (worksOnGeneralConcerns, habitOfPublicBusiness, belongsToMiddleEstate, institutionsInForce, checkedAgainstIsolation : I → Prop) . (∀(i : I) . worksOnGeneralConcerns(i) ⟶ habitOfPublicBusiness(i)) ⟶ (∀(i : I) . belongsToMiddleEstate(i) ⟶ institutionsInForce(i) ⟶ checkedAgainstIsolation(i)) ⟶ ∀(i : I) . worksOnGeneralConcerns(i) ⟶ belongsToMiddleEstate(i) ⟶ institutionsInForce(i) ⟶ habitOfPublicBusiness(i) ∧ checkedAgainstIsolation(i)
~~~

**范围**　第 296 节还讲伦理和思想教养。第 297 节说政府成员和官员构成中间等级的主要部分。主权制度与团体权利所防止的是这一等级成为孤立的贵族集团。

## 立法权所预设的宪制

[§298，初印本 306 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P298>)

> Diese Gewalt ist selbst ein Teil der Verfassung

立法权在宪制之内活动，所涉及的是需要进一步规定的法律和普遍的内部事务。黑格尔又写到，法律的进一步形成和普遍事务的推进也使这部宪制继续发展。

### 1419

推论　[`theConstitutionPresupposedByLegislation`](../../PhilosophyLean/HegelSpiritRight.lean#L1163)

若立法权所从属的宪制为立法权所预设，且随法律的发展而发展，预设的宪制就此而言又在直接规定之外，那么在这一点上立法权不能直接规定宪制，宪制仍随法律发展。

~~~text
∀(L, C : 𝒰) (partOf, presupposes, directlyDetermines, developsThroughLegislation : L → C → Prop) . (∀(l : L) (c : C) . partOf(l,c) ⟶ presupposes(l,c) ∧ developsThroughLegislation(l,c)) ⟶ (∀(l : L) (c : C) . presupposes(l,c) ⟶ ¬directlyDetermines(l,c)) ⟶ ∀(l : L) (c : C) . partOf(l,c) ⟶ ¬directlyDetermines(l,c) ∧ developsThroughLegislation(l,c)
~~~

**范围**　第 298 节把「就此而言」用于直接规定这一层。末句还提到普遍行政事务的进展。式中把立法权和它所属的这一宪制始终联系起来。

## 公民给付的货币形式

[§299 及附释，初印本 306–308 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P299>)

> was durch den Staat ihnen zugute kommt

立法既规定国家给公民带来的利益，也规定他们应作的给付。把公民应承担的部分表示为货币价值，个人仍能自行选择以什么具体活动来取得这笔钱。

### 1420

概念与条件　[`reducingPublicContributionsToMoney`](../../PhilosophyLean/HegelSpiritRight.lean#L6617)

若要同时做到公正地规定给付、让具体劳动经由个人选择的中介，就须以货币表示给付，那么不取这种价值形式时，依这段论述便不能兼得这两项要求。

~~~text
∀(P : 𝒰) (justlyDetermined, mediatedByChoice, expressedInMoney : P → Prop) . (∀(p : P) . justlyDetermined(p) ⟶ mediatedByChoice(p) ⟶ expressedInMoney(p)) ⟶ ∀(p : P) . ¬expressedInMoney(p) ⟶ ¬(justlyDetermined(p) ∧ mediatedByChoice(p))
~~~

**范围**　第 299 节把货币说成物和给付的一般价值的现实存在。依「只有」写作必要条件。附释将保卫国家的义务留到后面一部分。

## 等级会议在政府和各社会领域之间的中介作用

[§§300–302 及附释，初印本 308–312 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P302>)

> Als vermittelndes Organ

等级在立法中使许多人的知识、意见和意愿获得存在。第 302 节把它写在政府与分成各领域和个人的人民之间，并说明它同官员一道在两个方面起的中介作用。

### 1421

推论　[`theEstatesAsAMediatingOrgan`](../../PhilosophyLean/HegelSpiritRight.lean#L6628)

若等级这一环节经由中介职能而成为立法的有机组成，而执行这项职能既须关切国家和政府事务，又须关切各特殊领域和个人的利益，那么等级作为立法机关中的这一环节便有两方面的要求。

~~~text
∀(B : 𝒰) (organInLegislation, mediates, attendsToGeneralBusiness, attendsToSpecialInterests : B → Prop) . (∀(b : B) . organInLegislation(b) ⟶ mediates(b)) ⟶ (∀(b : B) . mediates(b) ⟶ attendsToGeneralBusiness(b) ∧ attendsToSpecialInterests(b)) ⟶ ∀(b : B) . organInLegislation(b) ⟶ attendsToGeneralBusiness(b) ∧ attendsToSpecialInterests(b)
~~~

**范围**　第 300 节还在立法中列出君主的决定与政府的商议。第 301 节说到主观的形式自由。第 302 节把等级放在政府和已分为各领域与个人的人民之间。

## 世袭地产在政治职分下受到的限制

[§§180 附释、305–306，初印本 185、314–315 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P306>)

> Gunst der Regierungsgewalt

第 180 节末把有政治根据的例外留到后文。第 306 节要求承担这种职分的土地等级成员在财产上保持独立，遂为这项世袭地产规定长子继承，也使财产所有者丧失任意处分它的一部分权利。

### 1309

推论　[`thePoliticalQualificationOfPrimogeniture`](../../PhilosophyLean/HegelSpiritRight.lean#L4239)

若土地等级中负有第 306 节所说政治职分的成员，其世袭地产受长子继承制约束，因而不能全部自由处分，那么有这种地产的成员便有同一地产既受长子继承制约束，又不能全部自由处分。

~~~text
∀(I, G : 𝒰) (calledToPoliticalPosition : I → Prop) (estate, freelyDisposableInFull, boundByPrimogeniture : I → G → Prop) . (∀(i : I) (g : G) . calledToPoliticalPosition(i) ⟶ estate(i,g) ⟶ boundByPrimogeniture(i,g)) ⟶ (∀(i : I) (g : G) . boundByPrimogeniture(i,g) ⟶ ¬freelyDisposableInFull(i,g)) ⟶ ∀(i : I) . calledToPoliticalPosition(i) ⟶ (∃(g : G) . estate(i,g)) ⟶ (∃(g : G) . estate(i,g) ∧ boundByPrimogeniture(i,g) ∧ ¬freelyDisposableInFull(i,g))
~~~

**范围**　第 180 节附释末句明指第 306 节。这里黑格尔要使这种财产连对持有者自身的任意意志也独立。他把处分和传给子女这两方面的限制都系于承担这一特定政治职分的成员。

## 土地等级所承担的政治职分

[§§304–307，初印本 314–316 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P306>)

> Gunst der Regierungsgewalt

这一等级要在政治上有独立地位，其财产须免受经营风险、占有变动和政府或民众的恩惠所左右。黑格尔还把限制所有者自己让与地产的权利和长子继承列入这些条件。

### 1422

概念与条件　[`theLandedEstateAndItsPoliticalFunction`](../../PhilosophyLean/HegelSpiritRight.lean#L6648)

依此处所说，土地等级中担负这一职分的成员，其世袭地产不可出让，又因出生而承担这一职分，居于中介的位置。这几项落实在等级中的同一部分人。

~~~text
∀(I : 𝒰) (belongsToDesignatedPart, estateInalienable, calledByBirth, providesMediation : I → Prop) . (∀(i : I) . belongsToDesignatedPart(i) ⟶ estateInalienable(i)) ⟶ (∀(i : I) . belongsToDesignatedPart(i) ⟶ calledByBirth(i) ∧ providesMediation(i)) ⟶ ∀(i : I) . belongsToDesignatedPart(i) ⟶ estateInalienable(i) ∧ calledByBirth(i) ∧ providesMediation(i)
~~~

**范围**　第 304 节说等级一边也须有一个环节作中项。随后谈土地、家庭以及政治地位所带来的处分限制。范围限于被赋予这种职分的那部分人。

## 通过已经组织起来的团体派出代表

[§§303、308，初印本 312–313、316–317 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P308>)

> Abgeordnete

市民社会中从事流动产业的方面以代表参加立法。第 308 节写到，一个个已有组织的社会领域、团体和市镇正是派出这些代表的地方。

### 1423

概念与条件　[`deputationThroughExistingAssociations`](../../PhilosophyLean/HegelSpiritRight.lean#L6661)

若市民社会中已有的团体因派出代表而获得政治联系，那么从这些团体派出代表时，便有同一个已有团体既派出自己的代表也取得这种政治联系。

~~~text
∀(B, R : 𝒰) (constitutedBody, gainsPoliticalConnection : B → Prop) (deputedBy : R → B → Prop) . (∀(b : B) (r : R) . constitutedBody(b) ⟶ deputedBy(r,b) ⟶ gainsPoliticalConnection(b)) ⟶ (∃(r : R) (b : B) . constitutedBody(b) ∧ deputedBy(r,b)) ⟶ (∃(b : B) . constitutedBody(b) ∧ gainsPoliticalConnection(b) ∧ (∃(r : R) . deputedBy(r,b)))
~~~

**范围**　第 303 节说私人等级在立法中取得政治意义。第 308 节说市民社会流动的一面经代表参加，派遣出自已经组成的社团、市镇和同业团体。

## 受托参与共同商议和决定

[§§309、311，初印本 318–320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P309>)

> zur Beratung und Beschließung

代表从具体的社会领域而来，所议的是普遍事务。人们信任他能作出判断，他又要在会上同其他代表互通情况、彼此说服。第 309 节从会议的这些活动说明他所受委托的性质。

### 1425

推论　[`deliberationAndInstructions`](../../PhilosophyLean/HegelSpiritRight.lean#L6687)

若代表受派参与共同商议，这一职分又排除了只替人转达指令，那么有代表参加的会议就有应当商议而不能只照传指令行事的成员。

~~~text
∀(I, A : 𝒰) (servesAsDeputy, calledToDeliberate, merelyCarriesInstructions : I → A → Prop) . (∀(i : I) (a : A) . servesAsDeputy(i,a) ⟶ calledToDeliberate(i,a)) ⟶ (∀(i : I) (a : A) . calledToDeliberate(i,a) ⟶ ¬merelyCarriesInstructions(i,a)) ⟶ ∀(a : A) . (∃(i : I) . servesAsDeputy(i,a)) ⟶ (∃(i : I) . calledToDeliberate(i,a) ∧ ¬merelyCarriesInstructions(i,a))
~~~

**范围**　第 309 节自己提到带着指令前来的受托人。会议的规定包含彼此告知、说服和共同商议。这里说代表的职分。

### 1426

推论　[`theInterestRepresentedInDeliberation`](../../PhilosophyLean/HegelSpiritRight.lean#L6701)

若从行业派出的代表使本行业的利益在场，又受托商议公共事务，那么行业派出代表时，该行业的利益就体现在一名负有这种公共职责的人身上。

~~~text
∀(I, B : 𝒰) (sentFrom, bringsInterestOf : I → B → Prop) (chargedWithCommonAffairs : I → Prop) . (∀(i : I) (b : B) . sentFrom(i,b) ⟶ bringsInterestOf(i,b)) ⟶ (∀(i : I) (b : B) . sentFrom(i,b) ⟶ chargedWithCommonAffairs(i)) ⟶ ∀(b : B) . (∃(i : I) . sentFrom(i,b)) ⟶ (∃(i : I) . bringsInterestOf(i,b) ∧ chargedWithCommonAffairs(i))
~~~

**范围**　第 309 节先说明派遣为了商议、决定公共事务，第 311 节再从代表所属的行业来说明。这里据两节规定同一职分。

## 代表的选派与受托商议

[§§309–311，初印本 318–320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P309>)

> eine lebendige, sich gegenseitig unterrichtende und überzeugende, gemeinsam beratende Versammlung

代表出自具体社会领域，切身了解行业的需要和障碍。选派出于信任，议员须和其他代表相互告知、说服，商议公共事务。

### 1408

推论　[`deputy`](../../PhilosophyLean/HegelSpiritRight.lean#L6326)

若每个部门都派出代表，凡获派者都熟悉本部门的需要，也都负有商议公共利益的职责，那么各部门都派出了兼具这份见识和职责的代表。

~~~text
∀(S, A : 𝒰) (sent, familiar : S → A → Prop) (common : A → Prop) . (∀(s : S) . ∃(a : A) . sent(s, a)) ⟶ (∀(s : S) (a : A) . sent(s, a) ⟶ familiar(s, a)) ⟶ (∀(s : S) (a : A) . sent(s, a) ⟶ common(a)) ⟶ (∀(s : S) . ∃(a : A) . sent(s, a) ∧ familiar(s, a) ∧ common(a))
~~~

**范围**　§309 交代所议事务，§311 说明切身的了解从何而来。这里按两节说的选派目的列条件，表决结果留待商议。

## 代表的知识、见解和政治心志

[§310 及附释，初印本 318–319 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P310>)

> durch wirkliche Geschäftsführung

经办团体事务和担任公职，既能培养处理普遍事务的能力，也能让其他人了解这种能力。黑格尔从已有的实务经验追溯选派代表时信任的根据。

### 1427

概念与条件　[`experienceOfActualAdministration`](../../PhilosophyLean/HegelSpiritRight.lean#L6713)

若在实际办理事务中获得的素质，包括对制度的了解，在任职中也经受了检验，而这正可作为适任的保证，那么有这种履历和表现者既了解制度，也有适任的根据。

~~~text
∀(I, A : 𝒰) (testedInOffice, acquiredInBusiness : I → A → Prop) (knowledgeOfInstitutions, evidenceOfFitness : I → Prop) . (∀(i : I) (a : A) . testedInOffice(i,a) ⟶ acquiredInBusiness(i,a) ⟶ knowledgeOfInstitutions(i) ∧ evidenceOfFitness(i)) ⟶ ∀(i : I) . (∃(a : A) . testedInOffice(i,a) ∧ acquiredInBusiness(i,a)) ⟶ knowledgeOfInstitutions(i) ∧ evidenceOfFitness(i)
~~~

**范围**　第 310 节列心志、技能以及对国家和市民社会制度与利益的了解。所说的是等级会议中来自市民社会流动部分的代表。「主要」一词保留了这种保证的分量。

## 行业利益在代表身上取得现实的在场

[§311 及附释，初印本 319–320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P311>)

> speziellen Bedürfnissen, Hindernissen, besonderen Interessen

派出代表的目的之一，是使各部门的特殊需要、困难和利益为商议者所知。代表自己就在这个领域中生活和办事，因而这些利益在他身上就已经在场。

### 1424

概念与条件　[`representationOfABranch`](../../PhilosophyLean/HegelSpiritRight.lean#L6674)

依第 311 节附释所谓有机的代表关系，一个行业有这样的代表，就有属于这个行业、知道其需要而使其利益在自己身上现实在场的代表。

~~~text
∀(R, B : 𝒰) (represents, belongsTo, knowsNeedsOf, interestPresentIn : R → B → Prop) . (∀(r : R) (b : B) . represents(r,b) ⟶ belongsTo(r,b) ∧ knowsNeedsOf(r,b)) ⟶ (∀(r : R) (b : B) . represents(r,b) ⟶ interestPresentIn(r,b)) ⟶ ∀(b : B) . (∃(r : R) . represents(r,b)) ⟶ (∃(r : R) . belongsTo(r,b) ∧ knowsNeedsOf(r,b) ∧ interestPresentIn(r,b))
~~~

**范围**　黑格尔举贸易和制造业，说各大部门都有受代表的同等权利。式中要有实际的代表关系才作上述推断。

## 选举中个人一票的分量与弃投

[§311 附释，初印本 320 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P311>)

> Gleichgültigkeit gegen das Geben seiner Stimme

投票人数很多，每一票的作用就显得微小。黑格尔顺着这种感受写到人们不愿投票，再写到选举因而落入少数人、某个集团以及特殊利益的支配。

### 1428

概念与条件　[`abstentionInALargeElectorate`](../../PhilosophyLean/HegelSpiritRight.lean#L6726)

按第 311 节附释末句的推论，若一票影响微小使人漠视投票，这又造成大批选民不到场，以致选举落到少数人手里，那么由一票影响微小就会经弃投而有这一结果。

~~~text
∀(E : 𝒰) (individualVoteOfLittleEffect, indifferenceToVoting, widespreadAbstention, choiceFallsToFew : E → Prop) . (∀(e : E) . individualVoteOfLittleEffect(e) ⟶ indifferenceToVoting(e)) ⟶ (∀(e : E) . indifferenceToVoting(e) ⟶ widespreadAbstention(e)) ⟶ (∀(e : E) . widespreadAbstention(e) ⟶ choiceFallsToFew(e)) ⟶ ∀(e : E) . individualVoteOfLittleEffect(e) ⟶ widespreadAbstention(e) ∧ choiceFallsToFew(e)
~~~

**范围**　黑格尔说许多个别的人投票时会有这一经过，特别提到大国。各步都是他在此所作的判断。「大批」按他所说的后果来读，原文没有给出弃投的比例。

## 等级内部的中介职能和分为两院的理由

[§§312–313，初印本 321 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P312>)

> die eigentümliche Funktion der Vermittlung

第 312 节回指第 305、308 节的两个方面，由其中一个方面在等级内部承担的中介职能说明它须有单独的存在。第 313 节再谈分院对决定的成熟以及等级会议与政府的关系的影响。

### 1429

概念与条件　[`theMediatingMomentAndTheTwoChambers`](../../PhilosophyLean/HegelSpiritRight.lean#L6739)

就第 312 节已有两个方面的等级会议说，若特有的中介职能要求有关环节单独存在，由此分为两院，经过多层商议又给决定的成熟以更大保障，那么这一职能便经由两院的分立带来这种保障。

~~~text
∀(A : 𝒰) (distinctMediatingMoment, separateExistence, twoChambers, greaterSecurityOfDeliberation : A → Prop) . (∀(a : A) . distinctMediatingMoment(a) ⟶ separateExistence(a)) ⟶ (∀(a : A) . separateExistence(a) ⟶ twoChambers(a)) ⟶ (∀(a : A) . twoChambers(a) ⟶ greaterSecurityOfDeliberation(a)) ⟶ ∀(a : A) . distinctMediatingMoment(a) ⟶ twoChambers(a) ∧ greaterSecurityOfDeliberation(a)
~~~

**范围**　第 312 节回指第 305、308 节。第 313 节先说决定的成熟更有保障，接着把较大分量放在等级同政府的关系如何变化上。末项取的是作者所说的一个效果。

**相关校读证明**　[GPR.whenTheMediatingPartConcurs](../companion/GPR.md#s11)

## 担负中介职能的一方表示赞同时

[§§302、313，初印本 311–312、321 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P313>)

> Reife der Entschließung

两院各自存在，等级会议较少直接同政府相对。若起中介作用的部分也同另一部分站在一起，黑格尔说这项意见便显得更不偏私，因而面对政府也更有分量。

### 1432

推论　[`theConditionsOfTheMediatingFunction`](../../PhilosophyLean/HegelSpiritRight.lean#L6778)

依第 313 节所限的情形，若分为两院后中介环节也站到第二部分一边，使这一方的意见显得较少偏私，而这种观感又增加意见的分量，那么在这种情形下这项意见就显得更公允也更有分量。

~~~text
∀(A : 𝒰) (divisionOfChambers, mediatorJoinsSecond, appearsLessPartial, viewHasGreaterWeight : A → Prop) . (∀(a : A) . divisionOfChambers(a) ⟶ mediatorJoinsSecond(a) ⟶ appearsLessPartial(a)) ⟶ (∀(a : A) . appearsLessPartial(a) ⟶ viewHasGreaterWeight(a)) ⟶ ∀(a : A) . divisionOfChambers(a) ⟶ mediatorJoinsSecond(a) ⟶ appearsLessPartial(a) ∧ viewHasGreaterWeight(a)
~~~

**范围**　第 302 节说明中介的职能。此处限定为中介环节同第二部分站在一起的情形。按原文 erscheint 保留「显得」，意见的分量指面对政府时的分量。

## 会议公开使更多的人能够了解和判断政务

[§§301、314–315，初印本 308–309、321–322 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P315>)

> zur Einsicht in den Zustand und Begriff des Staates

第 301 节说到等级使公共事务进入许多人的知识和判断。公开会议使这种参与超出到会的成员。第 315 节再从公众知道政务及官员的本领，说到他们逐渐能够作出有根据的判断。

### 1430

概念与条件　[`publicKnowledgeOfTheProceedings`](../../PhilosophyLean/HegelSpiritRight.lean#L6752)

按黑格尔的说法，在议事公开、等级参与知悉、商议和决定公共事务时，公开扩大了人们知悉政务的范围，这样的参与则使形式自由的环节取得应有地位。

~~~text
∀(A : 𝒰) (publicProceedings, extendsKnowledge, participationInCommonAffairs, givesFormToFreedom : A → Prop) . (∀(a : A) . publicProceedings(a) ⟶ extendsKnowledge(a)) ⟶ (∀(a : A) . participationInCommonAffairs(a) ⟶ givesFormToFreedom(a)) ⟶ ∀(a : A) . publicProceedings(a) ⟶ participationInCommonAffairs(a) ⟶ extendsKnowledge(a) ∧ givesFormToFreedom(a)
~~~

**范围**　第 314 节回指第 301 节。所说的是并不参加政府的市民社会成员在公共事务中的参与。式中分列了公开的效果和参与所实现的规定。

### 1431

推论　[`learningToJudgePublicAffairs`](../../PhilosophyLean/HegelSpiritRight.lean#L6764)

若会议公开给公众的了解机会使舆论得以认识国家和政务，也使公众知道官员在做的事，而这种对政务的认识又带来作合理判断的能力，那么便有这项能力和对官员工作的了解。

~~~text
∀(A : 𝒰) (opportunityForKnowledge, insightIntoPublicAffairs, capacityForJudgment, knowledgeOfOfficialsWork : A → Prop) . (∀(a : A) . opportunityForKnowledge(a) ⟶ insightIntoPublicAffairs(a) ∧ knowledgeOfOfficialsWork(a)) ⟶ (∀(a : A) . insightIntoPublicAffairs(a) ⟶ capacityForJudgment(a)) ⟶ ∀(a : A) . opportunityForKnowledge(a) ⟶ capacityForJudgment(a) ∧ knowledgeOfOfficialsWork(a)
~~~

**范围**　第 315 节把这些作用归于公开。判断的能力限于所说的政务。本节也说到官员的才干由此有了发展和表现的场所。

## 舆论中显出的需要和对具体事件的意见

[§§316–318，初印本 322–325 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P317>)

> Die öffentliche Meinung enthält

舆论里有正义的原则、宪制的内容与现实的需要。这些内容在个人的意见中表达出来，对个别事件和措施的推论又夹杂无知和错误。第 318 节分别说明尊重和蔑视舆论各指向什么。

### 1433

概念与条件　[`publicOpinionAndItsModesOfExpression`](../../PhilosophyLean/HegelSpiritRight.lean#L6792)

若舆论在自身中有实体性根据，也有偶然的表达，而就其根据值得尊重、就其表达值得蔑视，那么第 318 节的两种评价便分别落在同一舆论的这两个方面。

~~~text
∀(P : 𝒰) (publicOpinion, hasSubstantialBasis, contingentExpression, respectedForBasis, disdainedForExpression : P → Prop) . (∀(p : P) . publicOpinion(p) ⟶ hasSubstantialBasis(p) ∧ contingentExpression(p)) ⟶ (∀(p : P) . hasSubstantialBasis(p) ⟶ respectedForBasis(p)) ⟶ (∀(p : P) . contingentExpression(p) ⟶ disdainedForExpression(p)) ⟶ ∀(p : P) . publicOpinion(p) ⟶ respectedForBasis(p) ∧ disdainedForExpression(p)
~~~

**范围**　依第 316 节，这里取许多个别意见在一起的舆论。第 317 节说到正义的原则和现实的需要，又说对事件和措施的具体推论中有错误。第 318 节自己点明两种评价各指哪一面。

**相关校读证明**　[GPR.needsAndJudgmentsAboutMeasures](../companion/GPR.md#s12)

## 公开发表言论的危险

[§319 附释，初印本 328 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P319>)

> wie ein Funke auf einen Pulverhaufen

第 319 节附释回引第 218 节。黑格尔以火星落处说明判断言论的危险要考虑言论在怎样的环境里发生作用。

### 1409

推论　[`spark`](../../PhilosophyLean/HegelSpiritRight.lean#L6336)

就同一火星说，若落在火药堆上和落在坚实地上所生的危险有别，就没有一种危险程度适用于所有落处。

~~~text
∀(G, D : 𝒰) (danger : G → D) (powder, earth : G) . danger(powder) ≠ danger(earth) ⟶ ¬(∃(d : D) . ∀(g : G) . danger(g) = d)
~~~

**范围**　这是 §319 附释的比喻。黑格尔用它说明言论的危险同接收它的情境有关。式中没有给危险定量。

## 公开表达的自由及其间接保障

[§319，初印本 325 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P319>)

> Die Freiheit der öffentlichen Mitteilung

黑格尔写到法律和规章对表达过当的防止和惩治，继而说到制度的稳定和公开商议带来的间接保障。公开议事让公众能听到有根据的议论，改变了其他言论实际发生作用的条件。

### 1434

推论　[`indirectSecurityOfPublicCommunication`](../../PhilosophyLean/HegelSpiritRight.lean#L6805)

若按第 319 节的论述，宪制合理、政府稳固且有见识的议论能在公开会议上表达，这些条件能使公开言说无害，而无害性是公开交流自由的间接保障，那么就有这样一种保障。

~~~text
∀(S : 𝒰) (rationalConstitution, governmentFirm, informedDeliberationsPublic, expressionHarmless, indirectSecurity : S → Prop) . (∀(s : S) . rationalConstitution(s) ⟶ governmentFirm(s) ⟶ informedDeliberationsPublic(s) ⟶ expressionHarmless(s)) ⟶ (∀(s : S) . expressionHarmless(s) ⟶ indirectSecurity(s)) ⟶ ∀(s : S) . rationalConstitution(s) ⟶ governmentFirm(s) ⟶ informedDeliberationsPublic(s) ⟶ indirectSecurity(s)
~~~

**范围**　第一项前提把公开会议中见识的分量也算入。黑格尔另把法律和警察条例称为直接保障。附释再联系听者已有的见解和原则来谈表达的危险。

## 舆论末尾回到君权

[§320，初印本 329 页，参 §279，初印本 285 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P320>)

> Subjektivität als identisch mit dem substantiellen Willen

§320 从舆论中各自发表意见的主体性回到同实体性意志合一的主体性。黑格尔由此重提君权。

### 1435

推论　[`princely_power`](../../PhilosophyLean/HegelSpiritRight.lean#L6816)

若有与实体性意志同一的主体性环节，这种主体性具有人格形式，而人格形式又体现于具体的人，则有人体现这种同实体性意志合一的主体性。

~~~text
∀(X, A : 𝒰) (united, personal : X → Prop) (embodies : A → X → Prop) . (∃(m : X) . united(m)) ⟶ (∀(m : X) . united(m) ⟶ personal(m)) ⟶ (∀(m : X) . personal(m) ⟶ (∃(a : A) . embodies(a, m))) ⟶ (∃(a : A) (m : X) . embodies(a, m) ∧ united(m))
~~~

**范围**　§320 在舆论之后重提君权的概念。从主体性到个人这一步据 §279 补入，证明调用第 1396 条。

## 保全和牺牲生命财产

[§324 及附释，初印本 332–333 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P324>)

> Aufopferung ihres Eigentums und Lebens

黑格尔以维持国家的独立和主权来说明公民冒生命和财产危险的义务。附释批评一种计算，它把国家的终极目的限定在保障个人生命和财产上。

### 1410

推论　[`sacrifice`](../../PhilosophyLean/HegelSpiritRight.lean#L6342)

若实际牺牲掉的东西就没有保住，而本要保全的生命或财产中确有一项被牺牲，便没有把原要保全的每一项都保住。

~~~text
∀(A : 𝒰) (atStake, taken, kept : A → Prop) . (∀(x : A) . taken(x) ⟶ ¬kept(x)) ⟶ (∃(x : A) . atStake(x) ∧ taken(x)) ⟶ ¬(∀(x : A) . atStake(x) ⟶ kept(x))
~~~

**范围**　§324 附释针对把保护个人生命财产当作国家唯一终极目的的算法。这里按同一项来核算。正文以维持国家的独立与主权来说明义务。

## 国家间的条约与履行

[§333，初印本 338–339 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P333>)

> gehalten werden sollen

黑格尔将国际法的一般原则同个别条约的特定内容分开。一般原则是条约应当遵守。权利的现实仍取决于各国的特殊意志。

### 1436

概念与条件　[`treaty`](../../PhilosophyLean/HegelSpiritRight.lean#L1174)

设「条约应当遵守」在一切场合都成立，国家之间先前的关系符合条约，后来不再符合。那么这项原则先前有效，后来关系不再符合条约时也仍有效。

~~~text
∀(X : 𝒰) (ought, conforms : X → Prop) (before, after : X) . (∀(x : X) . ought(x)) ⟶ conforms(before) ⟶ ¬conforms(after) ⟶ (ought(before) ∧ conforms(before)) ∧ ought(after) ∧ ¬conforms(after)
~~~

**范围**　这里前后沿用的是国际法的一般原则。某一条约后来是否仍有效，须看这项条约本身。

## 国家间未达协议时的争议裁决

[§§333–334，初印本 338–340 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P334>)

> nur durch Krieg entschieden

条约应当遵守，主权国家之间却没有一个已经设立并强制裁判的共同意志。§334 在特殊意志未达协议的条件下谈战争裁决。

### 1411

推论　[`means_of_decision`](../../PhilosophyLean/HegelSpiritRight.lean#L6350)

设仲裁须得同意，而有关国家没有同意仲裁。再设在各可能结局中，若未达协议而争执得以裁决，就只能诉诸战争。若确有未达协议而得以裁决的可能结局，那么仲裁行不通，并且有一种可能结局是在未达协议时经战争裁决。

~~~text
∀(O : 𝒰) (openTo, agreed, decided, war : O → Prop) (consent, arbitration : Prop) . (arbitration ⟶ consent) ⟶ ¬consent ⟶ (∀(o : O) . openTo(o) ⟶ ¬agreed(o) ⟶ decided(o) ⟶ war(o)) ⟶ (∃(o : O) . openTo(o) ∧ ¬agreed(o) ∧ decided(o)) ⟶ ¬arbitration ∧ (∃(o : O) . openTo(o) ∧ ¬agreed(o) ∧ decided(o) ∧ war(o))
~~~

**范围**　§333 所说的同意仲裁和 §334 所说的达成协议分开记。这里只说一种可能结局，实际是否发生战争仍未定。

**相关校读证明**　[GPR.warIfDecided](../companion/GPR.md#s9) · [GPR.arbitrationAndSettlement](../companion/GPR.md#s10) · [GPR.Interstate.dutyToPreservePeace](../companion/GPR.md#s18) · [GPR.Interstate.protectionsInWar](../companion/GPR.md#s19) · [GPR.Interstate.aProspectWhenTheRequirementIsMet](../companion/GPR.md#s20) · [GPR.Interstate.customsOfTheNations](../companion/GPR.md#s21) · [GPR.Interstate.possibility](../companion/GPR.md#s22) · [GPR.Interstate.noException](../companion/GPR.md#s23)

## 精神重新把握自己已经有的把握

[§§342–343，初印本 344–345 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P343>)

> von neuem dies Erfassen erfassende

第 343 节把世界历史写成精神自己的活动。精神在工作中完成了对自己的把握，这一完成了的把握又成为它的对象，重新把握这次把握构成一个新的发展阶段。

### 1438

推论　[`grasping_anew`](../../PhilosophyLean/HegelSpiritRight.lean#L1192)

若每次完成的自我把握又成为下一次把握的对象，而且这次再把握相对于它所把握的那一次处在更高阶段，则每次完成的自我把握，都有一次以它为对象且处在更高阶段的把握。

~~~text
∀(X : 𝒰) (completed : X → Prop) (grasps, higher : X → X → Prop) . (∀(x : X) . completed(x) ⟶ (∃(y : X) . grasps(y, x))) ⟶ (∀(y, x : X) . grasps(y, x) ⟶ higher(y, x)) ⟶ (∀(x : X) . completed(x) ⟶ (∃(y : X) . grasps(y, x) ∧ higher(y, x)))
~~~

**范围**　§343 用「再把握这一把握」说明精神同前一阶段的联系。每次都发生再把握，是对过渡的条件性读法。

## 一个民族在世界历史中的使命

[§§346–347，初印本 346–347 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P347>)

> nur einmal Epoche machen

第 346 节把原则的诸发展阶段落实到具体的民族。第 347 节说担负当下阶段的民族在这一时期居于支配地位，并说一个民族在世界历史上只能有一次开创时代的地位。

### 1412

推论　[`once_in_history`](../../PhilosophyLean/HegelSpiritRight.lean#L6360)

若同一民族所担负的时代使命总属同一原则，又以原则相同为同一时代的充分条件，则一个民族至多能担负一个时代的使命。

~~~text
∀(N, E, P : 𝒰) (carries : N → E → Prop) (p : E → P) . (∀(n : N) (i, j : E) . carries(n, i) ⟶ carries(n, j) ⟶ p(i) = p(j)) ⟶ (∀(i, j : E) . p(i) = p(j) ⟶ i = j) ⟶ (∀(n : N) (i, j : E) . carries(n, i) ⟶ carries(n, j) ⟶ i = j)
~~~

**范围**　「在世界历史中开创时代」在这里限于充当一个发展阶段的承担者。§347 回指 §346。由同一原则辨认同一时代，是本次读法补明的条件。

## 一个历史阶段的承担者

[§§346–347，初印本 346–347 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P347>)

> nur einmal Epoche machen

第 347 节把实现当下原则的使命交给一个民族，说其余民族的精神对这项绝对权利而言是无权的。这一说法规定同一阶段的归属。第 1412 条另取本节对同一民族的限定。

### 1437

推论　[`stage_bearer`](../../PhilosophyLean/HegelSpiritRight.lean#L1182)

固定当下的发展阶段。若其承担者享有黑格尔所称的这项权利，又若某民族一旦承担此阶段，其他民族就都无此权利，那么本阶段至多有一个承担民族。

~~~text
∀(A : 𝒰) (carries, entitled : A → Prop) . (∀(a : A) . carries(a) ⟶ entitled(a)) ⟶ (∀(a : A) . carries(a) ⟶ (∀(b : A) . b ≠ a ⟶ ¬entitled(b))) ⟶ (∀(a, b : A) . carries(a) ⟶ carries(b) ⟶ b = a)
~~~

**范围**　§347 原文有 rechtlos。排他性是黑格尔赋予这一地位的规定。第 1412 条所计的则是一个民族能担负几个时代的使命。

## 四项原则和四个世界历史领域

[§§352–354，初印本 349–350 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P354>)

> der welthistorischen Reiche die viere

第 352 节先说原则有四项。第 353 节依次说到实体性的统一、伦理的个体性、抽象普遍性和精神的和解。第 354 节据此列出东方、希腊、罗马、日耳曼四个世界历史领域。这是黑格尔在本书所作的划分。

### 1413

概念与条件　[`fourth_principle`](../../PhilosophyLean/HegelSpiritRight.lean#L6367)

把第四种形态写成包含一次返回，把这里的返回限定为从无限对立中返回。若 x 属第四种形态，便有一种以无限对立为特征的形态，x 是从它返回的。

~~~text
∀(S : 𝒰) (fourth : S → Prop) (returns : S → S → Prop) (opposition : S → Prop) (x : S) . (∀(s : S) . fourth(s) ⟶ (∃(t : S) . returns(s, t))) ⟶ (∀(s, t : S) . returns(s, t) ⟶ opposition(t)) ⟶ fourth(x) ⟶ (∃(t : S) . opposition(t) ∧ returns(x, t))
~~~

**范围**　§353 第四项说精神经由无限对立而返回最初的实体性。式中保留了「从何处返回」，四项的数目在 §352 已经提出。

## 世俗领域和宗教领域的和解

[§§359–360，初印本 354–355 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P360>)

> die wahrhafte Versöhnung

第 359 节说到两个领域的形成和对立。第 360 节说，世俗领域发展到法和法律的合理性，精神领域进入现世的实际生活。黑格尔在此写出已经成为客观的和解。

### 1440

推论　[`reconciliation`](../../PhilosophyLean/HegelSpiritRight.lean#L1217)

设宗教领域进入世俗生活、世俗领域发展到法和法律的合理性，二者合在一起使和解成为客观的。再设这种和解使国家成为理性的现实。若上述两种变化发生，便有客观的和解，国家也成为理性的现实。

~~~text
∀(X : 𝒰) (worldly, lawful, reconciled, actual : X → Prop) . (∀(x : X) . worldly(x) ⟶ lawful(x) ⟶ reconciled(x)) ⟶ (∀(x : X) . reconciled(x) ⟶ actual(x)) ⟶ (∀(x : X) . worldly(x) ⟶ lawful(x) ⟶ reconciled(x) ∧ actual(x))
~~~

**范围**　§§359–360 所说的变化还包含两者的冲突及其共同根源。这里抽出 §360 末句中先后用到的两重判断。

## 自我意识在国家、宗教和科学中所把握的真理

[§360，初印本 354–355 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P360>)

> die freie begriffene Erkenntnis

末句在国家中写出真理的现实，在宗教中写出对此真理的感受和表象，在科学中写出自由的概念认识。三处都回指同一真理。句末再列出的相互补充的表现另见第 1439 条。

### 1414

概念与条件　[`forms_of_truth`](../../PhilosophyLean/HegelSpiritRight.lean#L6376)

给定同一真理 t，自我意识在国家中见到它的现实，在宗教中有对它的感受和表象，在科学中有对它的概念认识。由此可以说，有一项真理在这三种形式中呈现。

~~~text
∀(T : 𝒰) (actual, represented, understood : T → Prop) (t : T) . actual(t) ⟶ represented(t) ⟶ understood(t) ⟶ (∃(u : T) . actual(u) ∧ represented(u) ∧ understood(u))
~~~

**范围**　§360 末句连续回指「这一真理」。同一性按原句写在三个前提里。此式只标明指代关系。

## 同一真理在国家、自然和观念世界中的表现

[§360，初印本 354–355 页](<https://www.hegel-system.de/de/werke/07/07-01.htm#P360>)

> in ihren sich ergänzenden Manifestationen

读到最后一句的科学，黑格尔说自我意识在其中找到对于这一真理的自由的概念认识。接下去「同一」说的还是真理，它相互补充的表现依次是国家、自然、观念世界。

### 1439

概念与条件　[`complementaryManifestationsInScience`](../../PhilosophyLean/HegelSpiritRight.lean#L1204)

若第 360 节末所说科学中自由地凭概念认识的真理以国家、自然和观念世界为其表现，那么有这样的认识时，便有同一真理在这三者中表现。

~~~text
∀(T, M : 𝒰) (comprehendedInScience : T → Prop) (manifestationOf : M → T → Prop) (state, nature, idealWorld : M) . (∀(t : T) . comprehendedInScience(t) ⟶ manifestationOf(state,t) ∧ manifestationOf(nature,t) ∧ manifestationOf(idealWorld,t)) ⟶ (∃(t : T) . comprehendedInScience(t)) ⟶ (∃(t : T) . manifestationOf(state,t) ∧ manifestationOf(nature,t) ∧ manifestationOf(idealWorld,t))
~~~

**范围**　原文先说自我意识在国家、宗教、科学中各找到什么。末尾「在其相互补充的表现中」接的是国家、自然、观念世界。这里固定后一列中所表现的真理。

**相关校读证明**　[GPR.feelingAndRepresentation](../companion/GPR.md#s13) · [GPR.manifestationsOfTheVerySameTruth](../companion/GPR.md#s14)
