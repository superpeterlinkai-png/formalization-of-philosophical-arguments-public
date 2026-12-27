# 黑格尔《精神现象学》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/04-PhG.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 序言交代的结果与事情本身的展开

[序言 ¶¶1–3，GW 9，9–11 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-3>)

> es zusammen mit seinem Werden

通常在序言里交代目的、写作因由和所得的结果。哲学本来就以普遍者为要旨，仿佛这样说过，事情本身便已明白。黑格尔把目的称作尚无生命的普遍者，把脱离了生成的结果比作尸体。

### 0741

概念与条件　[`theResultTogetherWithItsBecoming`](../../PhilosophyLean/HegelSpiritRight.lean#L40)

依第 3 段，要把现实的整体呈现出来，就得把结果连同它的生成一道呈现出来。只说出结果，略去这个结果的生成，便还没有给出现实的整体。说出这个结果，又展示它怎样生成，才合乎此处对整体的说明。

~~~text
∀(P, R, G : 𝒰) (states : P → R → Prop) (presents : P → G → Prop) (becomes : G → R → Prop) (whole : P → R → Prop) . (∀(p : P) (r : R) . whole(p,r) ↔ states(p,r) ∧ (∃(g : G) . becomes(g,r) ∧ presents(p,g))) ⟶ (∀(p : P) (r : R) . states(p,r) ⟶ (∀(g : G) . becomes(g,r) ⟶ ¬presents(p,g)) ⟶ ¬whole(p,r)) ∧ (∀(p : P) (r : R) (g : G) . states(p,r) ⟶ becomes(g,r) ⟶ presents(p,g) ⟶ whole(p,r))
~~~

**范围**　第 1 段从哲学序言的惯例说起。第 3 段容许交代目的和结果作为认识的开端。becomes 把所展示的生成连到这个结果，whole 指按这句话呈现了整体。

**相关校读证明**　[PhG.announcingPurposeAndResult](../companion/PhG.md#s1)

## 花蕾消逝在开花中

[序言 ¶2，GW 9，10 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-2>)

> das Leben des Ganzen

论及哲学体系之间的差异，黑格尔用花蕾、花、果实接续出现的情形打比方。单看前一形态让位给后一形态，似乎可以说前者受到了驳斥。把过渡也看进去，三者同等必要才构成植物的生命。

### 0742

推论　[`budBlossomAndFruit`](../../PhilosophyLean/HegelSpiritRight.lean#L1352)

花取代花蕾，果实取代花。若这种取代表明前后两种形态相互排斥，花蕾过渡到花、花过渡到果实的流动性又使它们同属植物有机统一中的环节，在这统一中每一环都必要，那么花蕾和花、花和果实各自作为形态相互排斥，作为同一生命的环节，三者又都必要。

~~~text
∀(F : 𝒰) (displaces, incompatible, passesInto : F → F → Prop) (moment, necessary : F → Prop) (bud, blossom, fruit : F) . displaces(blossom,bud) ⟶ displaces(fruit,blossom) ⟶ passesInto(bud,blossom) ⟶ passesInto(blossom,fruit) ⟶ (∀(x, y : F) . displaces(y,x) ⟶ incompatible(x,y)) ⟶ (∀(x, y : F) . passesInto(x,y) ⟶ moment(x) ∧ moment(y)) ⟶ (∀(x : F) . moment(x) ⟶ necessary(x)) ⟶ incompatible(bud,blossom) ∧ incompatible(blossom,fruit) ∧ necessary(bud) ∧ necessary(blossom) ∧ necessary(fruit)
~~~

**范围**　第 2 段先说可以把开花说成对花蕾的驳斥，接着说同等必要性才构成整体的生命。moment 和 necessary 都就这株植物的有机统一而言。把各家体系也读成这样的环节，还须在各自的内容上说明。

**相关校读证明**　[PhG.theLifeOfTheWhole](../companion/PhG.md#s2) · [PhG.theAdvanceInAnObjection](../companion/PhG.md#s3)

## 从橡实到长成的橡树

[序言 ¶¶12–14，GW 9，15–16 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-12>)

> in ihrem neuen Elemente

想看一株枝叶繁茂的橡树，此时递过来的却是橡实。科学初次出现就像这颗橡实，里面已有先前长期教养的成果。那些已经缩成环节的形态还要在新要素里从头生长，才有新世界的现实。

### 0743

推论　[`aNewScienceAtItsFirstAppearance`](../../PhilosophyLean/HegelSpiritRight.lean#L1236)

设新科学初次出现，已经有了整体的概念，形式尚未充分展开。若要成为完全的现实，先前已化为环节的诸形态都须在新要素中重新发展，又若人人能够理解这门科学有赖于形式的展开，那么只要还有这样的环节未展开，开头虽已有整体的概念，整体却还没有完全现实化，科学也还没有达到普遍可理解的地步。

~~~text
∀(S, F : 𝒰) (firstAppearance, conceptOfWhole, fullyActual, formed, openToAll : S → Prop) (earlierShape, developedAnew : S → F → Prop) . (∀(s : S) . firstAppearance(s) ⟶ conceptOfWhole(s) ∧ ¬formed(s)) ⟶ (∀(s : S) . fullyActual(s) ⟶ (∀(f : F) . earlierShape(s,f) ⟶ developedAnew(s,f))) ⟶ (∀(s : S) . openToAll(s) ⟶ formed(s)) ⟶ (∀(s : S) . firstAppearance(s) ⟶ (∃(f : F) . earlierShape(s,f) ∧ ¬developedAnew(s,f)) ⟶ conceptOfWhole(s) ∧ ¬fullyActual(s) ∧ ¬openToAll(s))
~~~

**范围**　第 12 段说初生的精神本身已经是长期教养的产物。earlierShape 只取归入这一新开端、已经成为环节的旧形态。第 13 段把形式的展开同人人可以学会联系起来。

## 现成材料供给同一公式以差别

[序言 ¶¶15–16，GW 9，16–18 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-15>)

> schon bereitet und bekannt

把同一形式套在现成材料上，陈列起来可以极其丰富。黑格尔沿着这些差别的来历追下去。材料早已经过整理，认识者每次带给它的还是那同一个静止的形式。

### 0744

推论　[`repetitionOfTheOneFormula`](../../PhilosophyLean/HegelSpiritRight.lean#L1336)

设同一公式只是在现成材料上反复套用，显出的各项差别都来自材料，未从理念自身生出。若理念展开至少要显出一项从它自身生出的差别，那么这种套用即使已经陈列了差别，也只是呈现了材料本有的差别，理念仍停留在开头。

~~~text
∀(I, D : 𝒰) (repeatFormula, developed : I → Prop) (apparent, alreadyInMaterial, fromIdea : I → D → Prop) . (∀(i : I) (d : D) . repeatFormula(i) ⟶ apparent(i,d) ⟶ alreadyInMaterial(i,d) ∧ ¬fromIdea(i,d)) ⟶ (∀(i : I) . developed(i) ⟶ (∃(d : D) . apparent(i,d) ∧ fromIdea(i,d))) ⟶ (∀(i : I) . repeatFormula(i) ⟶ (∃(d : D) . apparent(i,d)) ⟶ (∃(d : D) . apparent(i,d) ∧ alreadyInMaterial(i,d)) ∧ ¬developed(i))
~~~

**范围**　第 15 段容许理念本身是真的。repeatFormula 专指黑格尔在这里批评的那种重复，认识者把同一个静止的形式从外面用到已经整理好的材料上。

## 从起点可达的范围与封闭集合

项目辅助引理，第 745–746 项

以下两项说明有限步可达性的性质。先用归纳给出最小的封闭集合，再利用第 914 项拼接路径。这些运算的含义由项目定义。

### 0745

辅助引理　[`execution_and_purpose`](../../PhilosophyLean/HegelSpiritRight.lean#L68)

给定关系及起点，从起点经零步或有限多步能到达某项，恰好当每个包含起点并且对这个关系封闭的集合都含有这一项。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) . Develops(n, a, b) ↔ ImpliedByPurpose(n, a, b)
~~~

**范围**　Develops 表示自反传递闭包，ImpliedByPurpose 是这个项目对右侧条件所用的名称。法哲学部分若干证明需要这一等价式。

### 0746

辅助引理　[`reflection_iff`](../../PhilosophyLean/HegelSpiritRight.lean#L83)

若从甲可到乙，那么由这两处出发能到达的范围相同，恰好当乙也能到甲。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) . Develops(n, a, b) ⟶ ((∀(c : X) . Develops(n, a, c) ↔ Develops(n, b, c)) ↔ Develops(n, b, a))
~~~

**范围**　取甲自己为终点便得到返回条件。反向用第 914 项接起两段路径。第 1161、1163 项在意志模型中使用这个引理。

## 活的实体是自我设定的运动

[序言 ¶¶17–18，GW 9，18 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-18>)

> die Vermittlung des Sichanderswerdens mit sich selbst

说活的实体是主体，黑格尔把重音落在它「现实地」是什么上。它使单纯者分裂，也正是这一分裂否定了两端彼此漠不相关的状态及其对立。实体是在自己成为他者之中同自己中介的。

### 0747

推论　[`livingSubstanceAsSubject`](../../PhilosophyLean/HegelSpiritRight.lean#L97)

设活的实体作为现实的主体是自我设定的运动，也是单纯的否定性。若这种否定性使单纯者分化，又否定两端彼此漠不相关的状态及其对立，自我设定就在这个过程中成为在他在中返回自身的反思，那么主体由自己作出的分化，正是它在其中扬弃两端的漠不相关及其对立、反思回自身的那一分化。

~~~text
∀(S, D : 𝒰) (actualSubject, selfPositing, simpleNegativity : S → Prop) (differentiates, overcomesIndifference, overcomesOpposition, reflectedIn : S → D → Prop) . (∀(s : S) . actualSubject(s) ⟶ selfPositing(s) ∧ simpleNegativity(s)) ⟶ (∀(s : S) . simpleNegativity(s) ⟶ (∃(d : D) . differentiates(s,d) ∧ overcomesIndifference(s,d) ∧ overcomesOpposition(s,d))) ⟶ (∀(s : S) (d : D) . selfPositing(s) ⟶ differentiates(s,d) ⟶ overcomesIndifference(s,d) ⟶ overcomesOpposition(s,d) ⟶ reflectedIn(s,d)) ⟶ (∀(s : S) . actualSubject(s) ⟶ (∃(d : D) . differentiates(s,d) ∧ overcomesIndifference(s,d) ∧ overcomesOpposition(s,d) ∧ reflectedIn(s,d)))
~~~

**范围**　第 18 段把「单纯的否定性」说成单纯者的分裂，又说这一分裂是否定那种彼此外在的差异及其对立。d 在分化、否定和反思中始终指同一次分化。

## 神的生命与形式的展开

[序言 ¶19，GW 9，18–19 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-19>)

> ein Spielen der Liebe mit sich selbst

把神的生命说成爱同自己的游戏，若略去异化与克服异化的劳作，这个说法就会流于空泛。形式同本质相等也有同一层意思。既然形式也属于本质，就得把本质作为已经展开的形式表现出来。

### 0748

推论　[`formBelongsToTheEssence`](../../PhilosophyLean/HegelSpiritRight.lean#L115)

若只说直观中直接给出的本质会省去本质自己的一项形式，而要把本质表述为现实的，就得把属于它的形式发挥出来，那么停在直接直观上，便有一项同样属于本质的形式没有展开，本质也还没有作为现实的东西得到表述。

~~~text
∀(E, F : 𝒰) (presentation, essenceAlone : E → Prop) (belongs, developed, omitted : E → F → Prop) . (∀(e : E) . essenceAlone(e) ⟶ (∃(f : F) . belongs(e,f) ∧ omitted(e,f))) ⟶ (∀(e : E) (f : F) . presentation(e) ⟶ belongs(e,f) ⟶ developed(e,f)) ⟶ (∀(e : E) (f : F) . omitted(e,f) ⟶ ¬developed(e,f)) ⟶ (∀(e : E) . essenceAlone(e) ⟶ (∃(f : F) . belongs(e,f) ∧ ¬developed(e,f)) ∧ ¬presentation(e))
~~~

**范围**　第 19 段从把神的生命说作爱同自己的游戏谈起。若略去异化和克服异化的严肃与劳作，这个说法就失了内容。presentation 专指把本质作为现实的东西表现出来。

## 通过发展而完成的本质

[序言 ¶¶12–13，20，GW 9，15–16，19 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-20>)

> das durch seine Entwicklung sich vollendende Wesen

「真理是整体」的下一句给整体加上了时间和活动的规定。序言先前说到的新科学恰好表明，有了整体的概念，还须使那些已经归入其中的内容取得新的形态。

### 0749

推论　[`theWholeThroughItsDevelopment`](../../PhilosophyLean/HegelSpiritRight.lean#L1320)

沿用第 743 项对新科学初次出现的说明。若真理作为整体要求本质在自己的发展中成为现实，那么在开端已经得到整体的概念、先前的环节还未充分展开之时，已有的这个概念还没有给出作为整体的真理，科学也还没有达到普遍可理解的地步。

~~~text
∀(S, F : 𝒰) (firstAppearance, conceptOfWhole, fullyActual, formed, openToAll, truthAsWhole : S → Prop) (earlierShape, developedAnew : S → F → Prop) . (∀(s : S) . firstAppearance(s) ⟶ conceptOfWhole(s) ∧ ¬formed(s)) ⟶ (∀(s : S) . fullyActual(s) ⟶ (∀(f : F) . earlierShape(s,f) ⟶ developedAnew(s,f))) ⟶ (∀(s : S) . openToAll(s) ⟶ formed(s)) ⟶ (∀(s : S) . truthAsWhole(s) ⟶ fullyActual(s)) ⟶ (∀(s : S) . firstAppearance(s) ⟶ (∃(f : F) . earlierShape(s,f) ∧ ¬developedAnew(s,f)) ⟶ conceptOfWhole(s) ∧ ¬truthAsWhole(s) ∧ ¬openToAll(s))
~~~

**范围**　第 20 段在「真理是整体」之后马上给了限定，整体只是通过自身的发展而完成的本质。这里用第 12 段的橡实与橡树、第 13 段所说的形式展开来读这句限定。

## 「一切动物」和一门动物学

[序言 ¶20，GW 9，19 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-20>)

> alle Tiere

说出「绝对者」或「永恒者」，就像说出「一切动物」，还没有说出这几个字所包含的丰富内容。哪怕只由这一个词过渡到一句话，也已经越出了开头的直接性。

### 0750

推论　[`fromAWordToAProposition`](../../PhilosophyLean/HegelSpiritRight.lean#L1268)

若直接称说普遍者的一个词还没有说出其中的内容，从这个词过渡到一句话就已经含有成为他者，而这已是一种中介，那么单独这个词尚未说出它包含的内容，哪怕只向一句话走出一步，也已经有了成为他者和中介。

~~~text
∀(W, P : 𝒰) (immediateWord, expressesContents : W → Prop) (passesTo, involvesOtherness, mediates : W → P → Prop) . (∀(w : W) . immediateWord(w) ⟶ ¬expressesContents(w)) ⟶ (∀(w : W) (p : P) . passesTo(w,p) ⟶ involvesOtherness(w,p)) ⟶ (∀(w : W) (p : P) . involvesOtherness(w,p) ⟶ mediates(w,p)) ⟶ (∀(w : W) (p : P) . immediateWord(w) ⟶ passesTo(w,p) ⟶ ¬expressesContents(w) ∧ involvesOtherness(w,p) ∧ mediates(w,p))
~~~

**范围**　第 20 段举「一切动物」，说这几个字还抵不上一门动物学。immediateWord 限于这样直接称说普遍者的词。黑格尔接着说成为他者还须收回，第 23 段再看「上帝是永恒者」一类命题。

## 彻底的反驳从原则自身引出

[序言 ¶24，GW 9，21–22 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-24>)

> die Ergänzung seiner Mangelhaftigkeit

原则只作为开端，本有它的欠缺。若由它自己引出欠缺所在，就已把原先未展开的部分展开。反驳者可能只顾及自己的否定活动，忽略自己已经在推进论证。

### 0751

推论　[`refutationFromThePrincipleItself`](../../PhilosophyLean/HegelSpiritRight.lean#L1282)

若一项原则单作为开端还有欠缺，彻底的反驳须从原则自身指出它的欠缺，这样指出欠缺已经在发展原则，而这种发展补足原则的欠缺，那么同一次反驳在指出欠缺的同时，也就已经展开原则并补足了它的欠缺。

~~~text
∀(P, M : 𝒰) (principleOnly, deficient : P → Prop) (thoroughRefutation, showsDefect, fromWithin, develops, suppliesWhatLacks : M → P → Prop) . (∀(p : P) . principleOnly(p) ⟶ deficient(p)) ⟶ (∀(m : M) (p : P) . thoroughRefutation(m,p) ⟶ showsDefect(m,p) ∧ fromWithin(m,p)) ⟶ (∀(m : M) (p : P) . showsDefect(m,p) ⟶ fromWithin(m,p) ⟶ develops(m,p)) ⟶ (∀(m : M) (p : P) . develops(m,p) ⟶ deficient(p) ⟶ suppliesWhatLacks(m,p)) ⟶ (∀(m : M) (p : P) . principleOnly(p) ⟶ thoroughRefutation(m,p) ⟶ showsDefect(m,p) ∧ develops(m,p) ∧ suppliesWhatLacks(m,p))
~~~

**范围**　第 24 段说反驳可能只留意自己的否定活动，没有意识到进展和结果的积极方面。suppliesWhatLacks 说的是这一步在论证中已经做了什么。

## 精神的自我产生成为它的对象性要素

[序言 ¶25，GW 9，22 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-25>)

> für uns

精神产生自己的精神内容，它在我们看来已是自为的。它若对它自己也是自为的，这一自我产生便是它实存于其中的对象性要素。知道自己是这样发展起来的精神，黑格尔把它叫作科学。

### 0752

推论　[`spiritKnowsItsOwnProduction`](../../PhilosophyLean/HegelSpiritRight.lean#L1299)

精神自己产生它的精神内容，在我们看来，它已经是自为的。若它对自己也已是自为的，这同一次自我产生便成为它实存于其中的对象性要素。若它由此在自己的实存中成为反思回自身的对象，并这样知道自己是精神，就有了黑格尔所称的科学。

~~~text
∀(S, G, C : 𝒰) (produces : S → G → C → Prop) (objectiveElement, reflectedInExistence : S → G → Prop) (forUs, forItself, knowsItselfAsSpirit, science : S → Prop) . (∀(s : S) (g : G) (c : C) . produces(s,g,c) ⟶ forUs(s)) ⟶ (∀(s : S) (g : G) (c : C) . produces(s,g,c) ⟶ forItself(s) ⟶ objectiveElement(s,g)) ⟶ (∀(s : S) (g : G) . objectiveElement(s,g) ⟶ reflectedInExistence(s,g)) ⟶ (∀(s : S) (g : G) . reflectedInExistence(s,g) ⟶ knowsItselfAsSpirit(s)) ⟶ (∀(s : S) . knowsItselfAsSpirit(s) ⟶ science(s)) ⟶ (∀(s : S) (g : G) (c : C) . produces(s,g,c) ⟶ forUs(s) ∧ (forItself(s) ⟶ objectiveElement(s,g) ∧ reflectedInExistence(s,g) ∧ knowsItselfAsSpirit(s) ∧ science(s)))
~~~

**范围**　第 25 段从「只对我们」是自为的进到精神为它自己而自为。c 是精神的内容，g 是精神产生这一内容的活动。成为对象性要素的是这个活动，黑格尔也称它为纯概念。forItself 是作此规定另需的前提。

## 在他在中恢复的同一

[序言 ¶¶18，21，GW 9，18–20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-18>)

> die Reflexion im Anderssein in sich selbst

现在可以回头读第 18 段关于同一的话。主体所恢复的同一已经经过分化，黑格尔紧接着用「在他在中反思回自身」说明它，以此区别于开头直接给出的统一。

### 0753

推论　[`equalityRestoredInOtherness`](../../PhilosophyLean/HegelSpiritRight.lean#L130)

依第 747 项，活的实体作为主体在自己作出的分化中反思回自身。若这反思就是恢复起来的同一，而只当作原初统一来看的东西尚没有分化，那么主体恢复的正是它在自己这一分化中的同一，单以原初统一还不能说出它。

~~~text
∀(S, D : 𝒰) (actualSubject, selfPositing, simpleNegativity : S → Prop) (differentiates, overcomesIndifference, overcomesOpposition, reflectedIn, restoredEquality : S → D → Prop) (merelyOriginal : S → Prop) . (∀(s : S) . actualSubject(s) ⟶ selfPositing(s) ∧ simpleNegativity(s)) ⟶ (∀(s : S) . simpleNegativity(s) ⟶ (∃(d : D) . differentiates(s,d) ∧ overcomesIndifference(s,d) ∧ overcomesOpposition(s,d))) ⟶ (∀(s : S) (d : D) . selfPositing(s) ⟶ differentiates(s,d) ⟶ overcomesIndifference(s,d) ⟶ overcomesOpposition(s,d) ⟶ reflectedIn(s,d)) ⟶ (∀(s : S) (d : D) . reflectedIn(s,d) ⟶ restoredEquality(s,d)) ⟶ (∀(s : S) (d : D) . merelyOriginal(s) ⟶ ¬differentiates(s,d)) ⟶ (∀(s : S) . actualSubject(s) ⟶ (∃(d : D) . differentiates(s,d) ∧ reflectedIn(s,d) ∧ restoredEquality(s,d)) ∧ ¬merelyOriginal(s))
~~~

**范围**　第 18 段把「自己恢复起来的同一」同「在他在中反思回自身」连在一起。第 21 段接着说反思使真理成为结果，这个结果又回复到单纯性。merelyOriginal 只取最初的直接统一本身。

## 胚胎自在地是人

[序言 ¶21，GW 9，19–20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-21>)

> als gebildete Vernunft

胚胎自在地是人。黑格尔接着把自为地是人说成经过教养的理性自己造就了自己。到这一地步，理性安于自身的单纯性已经包含了同对立的和解。

### 0754

推论　[`theEmbryoAndEducatedReason`](../../PhilosophyLean/HegelSpiritRight.lean#L177)

胚胎自在地是人，尚不具备教养成形的理性。若自为地是人须有这种教养，理性在教养中把自己造就成它自在地所是的，才自为地是人，而这才是这里所谓的现实性，那么胚胎虽自在地是人，还未自为地是人，还未有这种现实性。经过教养而使自己成为其自在所是的理性，则有这种自为存在和现实性。

~~~text
∀(F : 𝒰) (humanInItself, humanForItself, formedReason, madeItself, actual : F → Prop) (embryo : F) . humanInItself(embryo) ⟶ ¬formedReason(embryo) ⟶ (∀(f : F) . humanForItself(f) ⟶ formedReason(f)) ⟶ (∀(f : F) . formedReason(f) ⟶ madeItself(f) ⟶ humanForItself(f)) ⟶ (∀(f : F) . actual(f) ↔ humanForItself(f)) ⟶ (humanInItself(embryo) ∧ ¬humanForItself(embryo) ∧ ¬actual(embryo)) ∧ (∀(f : F) . formedReason(f) ⟶ madeItself(f) ⟶ humanForItself(f) ∧ actual(f))
~~~

**范围**　第 21 段用胚胎说明从自在到自为。actual 限于黑格尔在这个比喻里所说的理性经过自身教养而有的现实性。

## 以自己的终点为目的和开端的圆圈

[序言 ¶¶18，22，GW 9，18，20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-18>)

> sein Ende als seinen Zweck voraussetzt

圆圈预设自己的终点，因而终点以目的的方式已经在开端。到目的得到实行，它才现实。第 22 段以此说明开端和结果的同一。

### 0755

推论　[`theBeginningAsTheEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L195)

若这个圆圈只有实行自己预先设定的目的才现实，它以所预设的目的为开端，实行了的目的又是它的结果，那么在现实的圆圈中，同一个目的既在开端，又得到了实行而成为结果。若开头设定的目的全都没有实行，圆圈也就还不现实。

~~~text
∀(C, E : 𝒰) (beginsWith, presupposes, realizes, resultsIn : C → E → Prop) (actual : C → Prop) . (∀(c : C) . actual(c) ⟶ (∃(e : E) . presupposes(c,e) ∧ realizes(c,e))) ⟶ (∀(c : C) (e : E) . presupposes(c,e) ⟶ beginsWith(c,e)) ⟶ (∀(c : C) (e : E) . realizes(c,e) ⟶ resultsIn(c,e)) ⟶ (∀(c : C) . actual(c) ⟶ (∃(e : E) . beginsWith(c,e) ∧ realizes(c,e) ∧ resultsIn(c,e))) ∧ (∀(c : C) . (∀(e : E) . beginsWith(c,e) ⟶ ¬realizes(c,e)) ⟶ ¬actual(c))
~~~

**范围**　第 18 段说圆圈预设自己的终点为目的，并以之为开端。第 22 段说结果所以同开端相同，在于开端就是目的。e 指这次实行的目的。

## 「上帝是永恒者」中的名字和谓词

[序言 ¶23，GW 9，20–21 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-23>)

> Gott ist das Ewige

名字「上帝」表示这里要说的是一个主体。等到谓词说出这个名字是什么意思，认识者却已把主词固定在原处，由自己把谓词接上去。原来要说的主体的运动反而无法在这种接法中显出来。

### 0756

推论　[`theFixedSubjectOfAPredication`](../../PhilosophyLean/HegelSpiritRight.lean#L215)

「上帝是永恒者」中，谓词说出开头那个空名的含义。若先把主词安放在固定点上，认识者给它系上谓词的活动便都外在于它。又若把内容表现为主体，至少要使向一个谓词的运动属于它自己，那么谓词虽给了名字含义，这个固定点的前提却使主体的自我运动无从表现。

~~~text
∀(S, P : 𝒰) (bareName, fixedPoint, presentedAsSubject : S → Prop) (attachedByKnower, givesMeaning, external, ownMovement : S → P → Prop) . (∀(s : S) (p : P) . bareName(s) ⟶ attachedByKnower(s,p) ⟶ givesMeaning(s,p)) ⟶ (∀(s : S) (p : P) . fixedPoint(s) ⟶ attachedByKnower(s,p) ⟶ external(s,p)) ⟶ (∀(s : S) (p : P) . external(s,p) ⟶ ¬ownMovement(s,p)) ⟶ (∀(s : S) . presentedAsSubject(s) ⟶ (∃(p : P) . attachedByKnower(s,p) ∧ ownMovement(s,p))) ⟶ (∀(s : S) (p : P) . bareName(s) ⟶ fixedPoint(s) ⟶ attachedByKnower(s,p) ⟶ givesMeaning(s,p) ∧ external(s,p) ∧ ¬presentedAsSubject(s))
~~~

**范围**　第 23 段还说这个名字标明要说的是主体。presentedAsSubject 取把内容作为主体表现出来，须在这一表述所用的谓词中见出它本身的运动。

## 积极发挥原则也否定它的片面形式

[序言 ¶24，GW 9，21–22 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-24>)

> Die eigentliche positive Ausführung des Anfangs

前面已说从原则内部作出的反驳有积极的一面。第 24 段又倒过来考察积极的发挥。把原则充分展开，也就改变了它起初仅仅作为直接者、作为目的而有的形式。

### 0757

推论　[`carryingOutTheBeginning`](../../PhilosophyLean/HegelSpiritRight.lean#L1438)

若积极发挥原则使起初直接的东西得到中介，中介又改变了它仅仅是直接的这一形式，而体系的根据得到这样的发挥就显出它在体系中的位置，那么同一次发挥既中介了这项原则，否定它的片面形式，也表明这个根据本身只是体系的开端。

~~~text
∀(P, M : 𝒰) (ground, immediate : P → Prop) (worksOut, mediates, leavesImmediate, showsAsBeginning : M → P → Prop) . (∀(m : M) (p : P) . worksOut(m,p) ⟶ mediates(m,p)) ⟶ (∀(m : M) (p : P) . immediate(p) ⟶ mediates(m,p) ⟶ ¬leavesImmediate(m,p)) ⟶ (∀(m : M) (p : P) . ground(p) ⟶ worksOut(m,p) ⟶ ¬leavesImmediate(m,p) ⟶ showsAsBeginning(m,p)) ⟶ (∀(p : P) . ground(p) ⟶ immediate(p) ⟶ (∃(m : M) . worksOut(m,p)) ⟶ (∃(m : M) . worksOut(m,p) ∧ mediates(m,p) ∧ ¬leavesImmediate(m,p) ∧ showsAsBeginning(m,p)))
~~~

**范围**　第 24 段先说彻底的反驳会发展原则，随即倒过来看积极的发挥所含的否定。leavesImmediate 专指把原则留在直接性或仅仅是目的的形式里。showsAsBeginning 取该段最后一句。

## 意识中的不相等与实体自己的活动

[序言 ¶37，GW 9，29–30 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-37>)

> die Ungleichheit der Substanz zu sich selbst

我同作为对象的实体不相等。这个看似双方都有的缺陷推动着双方。黑格尔又把同一个不相等说成实体同自身的不相等，于是原来看来发生在实体之外的事就成了它自己的活动。

### 0758

推论　[`inequalityAsTheMovementOfSubstance`](../../PhilosophyLean/HegelSpiritRight.lean#L1371)

若意识中我同对象的不相等推动两者，又是作为对象的实体同它自身的不相等，因而这个运动就是实体自己的活动，而在自己的活动中实体显出自己是主体，那么起先横在我和对象之间的那一差别，就在实体自己作为主体的活动之内。

~~~text
∀(S, D : 𝒰) (betweenSelfAndObject, internalInequality, moves, ownDoing : S → D → Prop) (showsItselfSubject : S → Prop) . (∀(s : S) (d : D) . betweenSelfAndObject(s,d) ⟶ moves(s,d) ∧ internalInequality(s,d)) ⟶ (∀(s : S) (d : D) . internalInequality(s,d) ⟶ moves(s,d) ⟶ ownDoing(s,d)) ⟶ (∀(s : S) (d : D) . ownDoing(s,d) ⟶ showsItselfSubject(s)) ⟶ (∀(s : S) . (∃(d : D) . betweenSelfAndObject(s,d)) ⟶ (∃(d : D) . betweenSelfAndObject(s,d) ∧ internalInequality(s,d) ∧ ownDoing(s,d)) ∧ showsItselfSubject(s))
~~~

**范围**　第 37 段说貌似双方缺陷的东西实为双方的灵魂。把我的对象认作实体，又把这同一不相等读作实体同自身的不相等，是黑格尔在这一段给出的前提。

## 从区别中产生的相等

[序言 ¶¶38–39，GW 9，30–31 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-39>)

> Gleichheit ist die Wahrheit

从精神的经验过渡到科学，仿佛可以省掉意识知得不真的那一段。黑格尔承认确实有知得不真的情形。知同实体的不相等已包含区别的活动，从这样的区别中生成的相等才是真理。

### 0759

推论　[`equalityThatHasComeToBe`](../../PhilosophyLean/HegelSpiritRight.lean#L1388)

若知得不真意味着知同实体不相等，这一不相等本身已是区别活动，而在这里，相等确实从这同一区别中产生，那么依黑格尔对「生成了的相等」的说明，所得便是真理，起初那一不相等所含的区别活动也作为否定者保留在真理中。

~~~text
∀(K, D : 𝒰) (trueAsResult : K → Prop) (knowsFalsely, inequality, distinguishing, equalityFrom, retainedAsNegative : K → D → Prop) . (∀(k : K) (d : D) . knowsFalsely(k,d) ⟶ inequality(k,d)) ⟶ (∀(k : K) (d : D) . inequality(k,d) ⟶ distinguishing(k,d)) ⟶ (∀(k : K) (d : D) . distinguishing(k,d) ⟶ equalityFrom(k,d) ⟶ trueAsResult(k) ∧ retainedAsNegative(k,d)) ⟶ (∀(k : K) . (∃(d : D) . knowsFalsely(k,d) ∧ equalityFrom(k,d)) ⟶ trueAsResult(k) ∧ (∃(d : D) . inequality(k,d) ∧ distinguishing(k,d) ∧ equalityFrom(k,d) ∧ retainedAsNegative(k,d)))
~~~

**范围**　第 39 段承认「可以知得不真」，又用冶炼中丢弃矿渣作比。k 记同一认识历程，d 记其中这一次区别。由这一区别产生相等在此列为条件。

## 虚假之为虚假与留在真理中的否定

[序言 ¶39，GW 9，30–31 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-39>)

> wie Öl und Wasser

黑格尔相继用了两个比喻。不相等作为否定者留在真理之中，熔炼时丢弃矿渣的比喻在这里失效。再说到「每一虚假里都有些真实」，油水相混的比喻显出这句话仍把两者当作各自独立的东西。

### 0760

推论　[`theFalseAsFalse`](../../PhilosophyLean/HegelSpiritRight.lean#L1407)

若「虚假之为虚假」意味着同真理完全外在，把两者想成油和水混在一起也预设它们各自分立，那么在不相等作为否定者留在真理中、这种外在性已经扬弃的地方，留下的这个否定者就不能再称作虚假之为虚假，也不能把它同真理的关系想成油水外在相混。

~~~text
∀(D : 𝒰) (retainedAsNegative, othernessSublated, remainsAsFalse, standsApart, merelyMixed : D → Prop) . (∀(d : D) . remainsAsFalse(d) ⟶ standsApart(d)) ⟶ (∀(d : D) . merelyMixed(d) ⟶ standsApart(d)) ⟶ (∀(d : D) . othernessSublated(d) ⟶ ¬standsApart(d)) ⟶ (∀(d : D) . retainedAsNegative(d) ⟶ othernessSublated(d) ⟶ retainedAsNegative(d) ∧ ¬remainsAsFalse(d) ∧ ¬merelyMixed(d))
~~~

**范围**　第 39 段解释了这些词为什么在统一中不再适用。它们原来说的恰是两者各自在统一以外所是的。standsApart 指这种彼此完全外在的状态。

## 定理的证明和懂得它的几何学家

[序言 ¶42，GW 9，31–32 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-42>)

> die Theoreme Euklids auswendig

背熟欧几里得的定理，或量了许多直角三角形，仍欠缺对证明的理解。懂得证明之后，定理就成了被看出是真的定理。黑格尔把这个增添的规定归给定理同认识者的关系。

### 0761

推论　[`theProofAndTheGeometer`](../../PhilosophyLean/HegelSpiritRight.lean#L1543)

若几何学上的知要求懂得定理的证明，懂得证明就能看出定理为真，而证明的运动又已从所得定理的内容里消失，那么几何学家既看出定理为真，又懂得一个没有成为定理内容之环节的证明。若一个证明也不懂，便还没有这种知。

~~~text
∀(G, T, P : 𝒰) (knowsAsGeometer, seesAsTrue : G → T → Prop) (understands : G → P → Prop) (proofOf, isMomentOfContent : P → T → Prop) . (∀(g : G) (t : T) . knowsAsGeometer(g,t) ⟶ (∃(p : P) . proofOf(p,t) ∧ understands(g,p))) ⟶ (∀(g : G) (t : T) (p : P) . proofOf(p,t) ⟶ understands(g,p) ⟶ seesAsTrue(g,t)) ⟶ (∀(p : P) (t : T) . proofOf(p,t) ⟶ ¬isMomentOfContent(p,t)) ⟶ (∀(g : G) (t : T) . knowsAsGeometer(g,t) ⟶ seesAsTrue(g,t) ∧ (∃(p : P) . proofOf(p,t) ∧ understands(g,p) ∧ ¬isMomentOfContent(p,t))) ∧ (∀(g : G) (t : T) . (∀(p : P) . proofOf(p,t) ⟶ ¬understands(g,p)) ⟶ ¬knowsAsGeometer(g,t))
~~~

**范围**　第 42 段举背熟欧几里得定理和量过许多直角三角形的例子。seesAsTrue 是认识者同定理的关系，isMomentOfContent 则用于作为结果的定理本身的内容。此处沿用黑格尔对数学证明的判断。

## 作图暂时拆开直角三角形

[序言 ¶¶42–44，GW 9，31–33 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-43>)

> Das Dreieck wird in dem obigen Beispiele zerrissen

证明进行时，直角三角形的各部分分属别的图形，它本身直到最后才重新出现。接着黑格尔说，起初照着吩咐画下这些线段，要等证明走过去，才看出它们各有什么用处。

### 0762

推论　[`theTriangleInTheConstruction`](../../PhilosophyLean/HegelSpiritRight.lean#L1563)

就这里所说的作图，若直角三角形被拆开，最后才恢复，拆开时它的部分归入作图产生的别的图形，而作图的用处在证明中才显明，作图本身并不从定理的概念中得出，那么在原形恢复以前，确有别的整体容纳了这些部分。证明后来显出的合目的性也还带着作图时未从定理概念引出的规定。

~~~text
∀(T, C, F : 𝒰) (usedFor, splits, restoredAtEnd, followsFromConcept, aptInProof : C → T → Prop) (otherFigure : F → T → Prop) (assignsPiecesTo : C → F → Prop) . (∀(c : C) (t : T) . usedFor(c,t) ⟶ splits(c,t) ∧ restoredAtEnd(c,t)) ⟶ (∀(c : C) (t : T) . splits(c,t) ⟶ (∃(f : F) . otherFigure(f,t) ∧ assignsPiecesTo(c,f))) ⟶ (∀(c : C) (t : T) . usedFor(c,t) ⟶ ¬followsFromConcept(c,t) ∧ aptInProof(c,t)) ⟶ (∀(c : C) (t : T) . usedFor(c,t) ⟶ (∃(f : F) . otherFigure(f,t) ∧ assignsPiecesTo(c,f)) ∧ restoredAtEnd(c,t) ∧ ¬followsFromConcept(c,t) ∧ aptInProof(c,t))
~~~

**范围**　第 42 段说直角三角形本性上不会自行如此分解。第 43 段写各部分暂归别的整体，第 44 段追问作图的必然性。usedFor 限于这里描述的作图。

**相关校读证明**　[PhG.theFitnessSeenAfterwards](../companion/PhG.md#s4)

## 意识自己提供尺度

[导论 ¶¶81–85，GW 9，58–60 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-84>)

> Das Bewußtsein gibt seinen Maßstab an ihm selbst

科学刚一出现，还没有证成自己可以作尺度。受考察的意识已经知道一个对象，把它当作自在者，又把这对象同自己对它的知区别开。原来看似须由我们从外面带去的两项都已在场。

### 0763

推论　[`consciousnessSuppliesTheMeasure`](../../PhilosophyLean/HegelSpiritRight.lean#L235)

若意识知道对象时既意识到自己的知，又把这个知所关涉的对象当作自在者，而它认作自在者的东西就是它的尺度，两项都呈现在意识中也就有了比较，那么同一意识既提供这个知自己的对象为尺度，又自己把知同它比较。

~~~text
∀(C, K, O : 𝒰) (knows, awareOfKnowing : C → K → Prop) (declaresInItself, measure : C → O → Prop) (knowingOf : K → O → Prop) (compares : C → K → O → Prop) . (∀(c : C) (k : K) . knows(c,k) ⟶ awareOfKnowing(c,k) ∧ (∃(o : O) . knowingOf(k,o) ∧ declaresInItself(c,o))) ⟶ (∀(c : C) (o : O) . declaresInItself(c,o) ⟶ measure(c,o)) ⟶ (∀(c : C) (k : K) (o : O) . awareOfKnowing(c,k) ⟶ knowingOf(k,o) ⟶ declaresInItself(c,o) ⟶ compares(c,k,o)) ⟶ (∀(c : C) (k : K) . knows(c,k) ⟶ (∃(o : O) . knowingOf(k,o) ∧ measure(c,o) ∧ compares(c,k,o)))
~~~

**范围**　第 81 段说初次出现的科学还未表明自己可以充当尺度。第 84 段把知、对象及其区分都放回受考察的意识中。第 85 段还把比较本身归给意识。declaresInItself 取意识自己所认的自在者。

## 意识检验它用作尺度的对象

[导论 ¶¶85–86，GW 9，59–60 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-85>)

> der Maßstab der Prüfung ändert sich

知经不住检验，看来只须改知。这里曾经作为尺度的那个对象本属于这一特定的知，知改变时，它对意识也变了。原来算作自在者的东西显出只对这种知才是自在者。

### 0764

推论　[`theMeasureChangesInTheExamination`](../../PhilosophyLean/HegelSpiritRight.lean#L250)

设知同对象不符，因而知发生改变。若这个对象本属于这一特定的知，知一变，对象对意识也随之变化，原先以为自在的东西显出只是对它而言才自在。既然意识原来就用这个对象作尺度，那么这一次改变同时及于知、对它而言的对象和它检验自己的尺度。

~~~text
∀(K, O : 𝒰) (fails, essentiallyOf, takenAsMeasure, objectChanges, onlyForConsciousness, measureChanges : K → O → Prop) (knowledgeChanges : K → Prop) . (∀(k : K) (o : O) . fails(k,o) ⟶ knowledgeChanges(k)) ⟶ (∀(k : K) (o : O) . essentiallyOf(k,o) ⟶ knowledgeChanges(k) ⟶ objectChanges(k,o)) ⟶ (∀(k : K) (o : O) . objectChanges(k,o) ⟶ onlyForConsciousness(k,o)) ⟶ (∀(k : K) (o : O) . takenAsMeasure(k,o) ⟶ onlyForConsciousness(k,o) ⟶ measureChanges(k,o)) ⟶ (∀(k : K) (o : O) . essentiallyOf(k,o) ⟶ takenAsMeasure(k,o) ⟶ fails(k,o) ⟶ knowledgeChanges(k) ∧ objectChanges(k,o) ∧ onlyForConsciousness(k,o) ∧ measureChanges(k,o))
~~~

**范围**　第 85 段先说看来只需改变知，随即给出对象也随之改变的根据。essentiallyOf 包括对象原属此知这一面。onlyForConsciousness 指原先的自在者如今显出只是对这一意识才自在。

## 这种知的无仍有规定

[导论 ¶¶78–79，87，GW 9，56–57，60–61 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-79>)

> als bestimmte Negation

意识失去自己原来奉为真理的东西，亲历这条路时甚至感到绝望。到第 87 段，黑格尔重新说起第 79 段的「规定的否定」，指出结果还含有先前的知中真实的内容。

### 0765

推论　[`theNothingOfThisKnowing`](../../PhilosophyLean/HegelSpiritRight.lean#L1580)

若把经验的结果把握为它所从出的那一种知的无，这种规定的否定既保有先前的知中真实的内容，又产生一个新的意识形态，那么先前的知中若有真实的规定，就有来自先前那一种知的规定留在结果中，新形态也正从这个结果中出现。

~~~text
∀(S, R, D : 𝒰) (resultOf : R → S → Prop) (trueIn : S → D → Prop) (nothingOf : R → S → Prop) (retains : R → D → Prop) (newShape : R → S → Prop) . (∀(r : R) (s : S) . resultOf(r,s) ⟶ nothingOf(r,s)) ⟶ (∀(r : R) (s : S) (d : D) . nothingOf(r,s) ⟶ trueIn(s,d) ⟶ retains(r,d)) ⟶ (∀(r : R) (s : S) . nothingOf(r,s) ⟶ (∃(t : S) . newShape(r,t))) ⟶ (∀(s : S) (r : R) . resultOf(r,s) ⟶ (∃(d : D) . trueIn(s,d)) ⟶ (∃(d : D) . trueIn(s,d) ∧ retains(r,d)) ∧ (∃(t : S) . newShape(r,t)))
~~~

**范围**　第 78 段从自然意识丧失自己的真理说起。第 79 段明确把从否定到新形态的过渡归于规定的否定，第 87 段补明结果包含先前的知中真实的东西。newShape 是每次过渡所须给出的实质前提。

## 意识的经验和「我们的补充」

[导论 ¶¶86–88，GW 9，60–61 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-87>)

> Diese Betrachtung der Sache ist unsere Zutat

第一个对象降成关于它的知，原以为只是自己对所知的反省，如今就成了新的对象。正在经历变化的意识面前已经有了这个对象。我们在叙述中还能把握它从何而来，过渡的必然性正在这里。

### 0766

推论　[`theNewObjectAndItsComingToBe`](../../PhilosophyLean/HegelSpiritRight.lean#L1596)

在第 86 段的经验中，第一个对象降为关于它的知。若它的为意识存在成为新对象，含有第一个对象的无效，而新内容作为对象显给意识，这一生成的必然性只显给我们，那么呈给意识的、由我们把握其生成的，正是这同一个含有第一个对象之否定的新对象。

~~~text
∀(O : 𝒰) (firstObject, reducedToKnowing, givenAsObject : O → Prop) (beingForConsciousness, newObject, containsNegation, genesisForUs, genesisForIt : O → O → Prop) . (∀(x : O) . firstObject(x) ⟶ reducedToKnowing(x) ∧ (∃(y : O) . beingForConsciousness(x,y))) ⟶ (∀(x, y : O) . reducedToKnowing(x) ⟶ beingForConsciousness(x,y) ⟶ newObject(x,y) ∧ containsNegation(x,y)) ⟶ (∀(x, y : O) . newObject(x,y) ⟶ givenAsObject(y) ∧ genesisForUs(x,y) ∧ ¬genesisForIt(x,y)) ⟶ (∀(x : O) . firstObject(x) ⟶ (∃(y : O) . beingForConsciousness(x,y) ∧ newObject(x,y) ∧ containsNegation(x,y) ∧ givenAsObject(y) ∧ genesisForUs(x,y) ∧ ¬genesisForIt(x,y)))
~~~

**范围**　第 87 段把对生成的考察称为「我们的补充」。firstObject 限于第一个对象经不住检验而改变的这次经验。genesisForIt 所否定的是这一过渡的必然性也呈给了正在经历它的意识。

## 「这个」我和「这个」对象

[感性确定性 ¶¶90–94，GW 9，63–64 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-92>)

> Ich habe die Gewißheit durch ein Anderes

感性确定性说出的只是「它是」。我们看一次具体的确定性，就已看见我通过事情才有确定性，事情也通过我才在这确定性里。黑格尔随即让我们依照意识自己所作的区分，先看它当作直接本质的对象。

### 0767

推论　[`theTwoThisesOfSenseCertainty`](../../PhilosophyLean/HegelSpiritRight.lean#L270)

就一次实际的感性确定性，我们看出我通过对象才有确定性，对象也通过我才在这确定性中。若这种确定性自己先把对象当作直接的本质，把通过对象才有的知看作依存于对象，那么我们看来经由我才在场的那个对象，恰是它当作直接的本质、把知看作依存于它的对象。

~~~text
∀(I, O : 𝒰) (actualCertainty, certainThroughObject, objectGivenThroughI, immediatelyEssential, knowingDepends : I → O → Prop) . (∀(i : I) (o : O) . actualCertainty(i,o) ⟶ certainThroughObject(i,o) ∧ objectGivenThroughI(i,o)) ⟶ (∀(i : I) (o : O) . actualCertainty(i,o) ⟶ immediatelyEssential(i,o)) ⟶ (∀(i : I) (o : O) . immediatelyEssential(i,o) ⟶ certainThroughObject(i,o) ⟶ knowingDepends(i,o)) ⟶ (∀(i : I) (o : O) . actualCertainty(i,o) ⟶ objectGivenThroughI(i,o) ∧ immediatelyEssential(i,o) ∧ knowingDepends(i,o))
~~~

**范围**　第 92 段写我们反思时看见的两种中介，第 93 段要求按这种确定性自己的方式承接这个区别。objectGivenThroughI 限于对象怎样在这次确定性中出现，immediatelyEssential 指意识给它的地位。

## 这里是树，转过身来是房屋

[感性确定性 ¶¶98–100，GW 9，65–66 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-98>)

> Das Hier selbst verschwindet nicht

「现在」已经在昼夜消逝中保存自己。另一种「这个」也有同样的经历。转身以后原先那句「这里是树」消失了，眼前所见成了房屋，留下来的是「这里」。

### 0768

推论　[`theHereOfTreeAndHouse`](../../PhilosophyLean/HegelSpiritRight.lean#L286)

这里本是树，转身后已不是树而是房屋，「这里」却保留下来。若在原来规定的消失中保持自身就是经过中介，而这样一个既可以是树又可以是房屋的单纯者是普遍者，那么树和房屋是不同的规定，先前「这里是树」的规定消失了，「这里」则是经过中介的普遍者。

~~~text
∀(H, D : 𝒰) (beforeTurn, afterTurn, vanishes : H → D → Prop) (persists, mediated, universal : H → Prop) (h : H) (tree, house : D) . beforeTurn(h,tree) ⟶ ¬afterTurn(h,tree) ⟶ afterTurn(h,house) ⟶ persists(h) ⟶ (∀(x : H) (d : D) . beforeTurn(x,d) ⟶ ¬afterTurn(x,d) ⟶ vanishes(x,d)) ⟶ (∀(x : H) (d : D) . persists(x) ⟶ vanishes(x,d) ⟶ mediated(x)) ⟶ (∀(x : H) . mediated(x) ⟶ beforeTurn(x,tree) ⟶ afterTurn(x,house) ⟶ universal(x)) ⟶ tree ≠ house ∧ vanishes(h,tree) ∧ mediated(h) ∧ universal(h)
~~~

**范围**　第 98 段把「这个」的另一形式「这里」同「现在」对读。vanishes 说「这里是树」这一规定的消失，persists 指「这里」本身的保存。后两条前提写出黑格尔从保存到普遍性的读法。

## 两个「我」各自所见的「这里」

[感性确定性 ¶¶100–103，GW 9，66–67 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-101>)

> Beide Wahrheiten haben dieselbe Beglaubigung

当对象显出普遍性，感性确定性退到我眼前的这个对象上来。第一个我保证自己看见树，另一个我同样保证自己看见房屋。后一句明说「这里不是树」，用作凭据的直接看见却在两边同样具备。

### 0769

推论　[`theSameAssuranceOfSeeing`](../../PhilosophyLean/HegelSpiritRight.lean#L1613)

这个我亲见树，另一个我亲见房屋，各自保证这里就是自己所见的东西。若两句断言都以直接看见为凭，而「这里是房屋」又否定「这里是树」，那么两句虽同样具备这种凭据，单凭它却不能使所担保的每一句都成为「这里」的真理。

~~~text
∀(I, D : 𝒰) (seesHere, assures : I → D → Prop) (warrantedBySight, holdsAsHere : D → Prop) (tree, house : D) . (∃(i : I) . seesHere(i,tree) ∧ assures(i,tree)) ⟶ (∃(j : I) . seesHere(j,house) ∧ assures(j,house)) ⟶ (∀(i : I) (d : D) . seesHere(i,d) ⟶ assures(i,d) ⟶ warrantedBySight(d)) ⟶ (holdsAsHere(house) ⟶ ¬holdsAsHere(tree)) ⟶ warrantedBySight(tree) ∧ warrantedBySight(house) ∧ ¬(∀(d : D) . warrantedBySight(d) ⟶ holdsAsHere(d))
~~~

**范围**　第 101 段中后一个我明说「这里不是树，而是房屋」。holdsAsHere 取这两句相互排斥的断言各自所要求的地位。第 102 段接下来说两次看见中留下的是普遍的「我」。

## 指出现在时它已经过去

[感性确定性 ¶¶103–107，GW 9，66–68 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-107>)

> ich zeige es aber als Gewesenes

只守住我同眼前事物的整个关系，不转身也不听别人说，便须当场指出「现在」。第一句「现在是」让位给「曾是」，可是曾是者已不在。返回「现在是」时，指示已把这两重否定都经历过了。

### 0770

推论　[`theNowAsShownAndAsHavingBeen`](../../PhilosophyLean/HegelSpiritRight.lean#L1629)

指出现在，说的是它「是」，指出来的却是它「曾是」，这就取消了第一句断言。曾是的东西已经不在，因而「曾是」也不能充当所要指出的那个「是」。若这样否定刚才的否定使指示回到「现在是」，而经历这一番取消才回来的现在已是反思回自身的现在，那么指示中就先后有这两重否定，也有向现在的这一返回。

~~~text
∀(A : 𝒰) (pointsToNow, claimsBeing, showsAsPast, cancelsFirst, deniesPastAsBeing, returnsToNow, reflected : A → Prop) . (∀(a : A) . pointsToNow(a) ⟶ claimsBeing(a) ∧ showsAsPast(a)) ⟶ (∀(a : A) . claimsBeing(a) ⟶ showsAsPast(a) ⟶ cancelsFirst(a)) ⟶ (∀(a : A) . showsAsPast(a) ⟶ deniesPastAsBeing(a)) ⟶ (∀(a : A) . cancelsFirst(a) ⟶ deniesPastAsBeing(a) ⟶ returnsToNow(a)) ⟶ (∀(a : A) . returnsToNow(a) ⟶ cancelsFirst(a) ⟶ reflected(a)) ⟶ (∀(a : A) . pointsToNow(a) ⟶ showsAsPast(a) ∧ cancelsFirst(a) ∧ deniesPastAsBeing(a) ∧ returnsToNow(a) ∧ reflected(a))
~~~

**范围**　第 105 段让我们进入同一时间或空间。第 107 段分三步说指示中的运动。returnsToNow 记黑格尔所说重新回到第一句断言的这一步，须由原文单独给出。

## 一个现在中的许多现在

[感性确定性 ¶107，GW 9，68 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-107>)

> das Jetzt als einfacher Tag

经历了指示的运动，返回来的现在已经含有许多现在。黑格尔以日、小时、分钟接续说明，先在一天中看到的那种多，可以再在这一天中的一小时里看到。

### 0771

概念与条件　[`theManyNowsWithinTheDay`](../../PhilosophyLean/HegelSpiritRight.lean#L1662)

一天之内有不同的小时，每个小时之内又有不同的分钟。若包含在这个小时内的分钟也包含在它所属的那一天内，就能在同一天中指出两个不同的小时，再在其中一小时内指出两个不同的分钟，这两个分钟也都属于这一天。

~~~text
∀(N : 𝒰) (within : N → N → Prop) (hour, minute : N → Prop) (day : N) . (∃(h, k : N) . hour(h) ∧ hour(k) ∧ h ≠ k ∧ within(h,day) ∧ within(k,day)) ⟶ (∀(h : N) . hour(h) ⟶ (∃(m, n : N) . minute(m) ∧ minute(n) ∧ m ≠ n ∧ within(m,h) ∧ within(n,h))) ⟶ (∀(m, h : N) . within(m,h) ⟶ within(h,day) ⟶ within(m,day)) ⟶ (∃(h, k : N) . hour(h) ∧ hour(k) ∧ h ≠ k ∧ within(h,day) ∧ within(k,day) ∧ (∃(m, n : N) . minute(m) ∧ minute(n) ∧ m ≠ n ∧ within(m,h) ∧ within(n,h) ∧ within(m,day) ∧ within(n,day)))
~~~

**范围**　第 107 段从日说到小时，再说到分钟。每层取两个不同者来表出「多」。within 是时间上的包含，最后一条前提把两层包含接在一起。这里具体展开「一个现在是许多现在」的例子。

## 说出并指出这张纸

[感性确定性 ¶¶108–110，GW 9，68–70 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-110>)

> dieses Stück Papier

写到眼前这张纸时，黑格尔把「我在上面写」改口成「我在上面写过」。他又指出这里的纸同上面的已很不同。想用手指弥补「这张纸」几个字的笼统，指示又展开为许多这里，章节末句由此转入知觉。

### 0772

推论　[`sayingAndShowingThisSheetOfPaper`](../../PhilosophyLean/HegelSpiritRight.lean#L1677)

这里的纸和先前的纸各是一张纸而彼此有别，每张纸又都可以说是「这张纸」，因而这几个字同样适用于两张纸，不能只凭它们限定为头一张。若指出所意指的纸便显出一个包含诸多这里的这里，这个统一是普遍的这里，而这样领受它就叫作知觉，那么指出这张纸时，所指的就是一个普遍的这里，这张纸也已成为知觉的对象。

~~~text
∀(P, H : 𝒰) (paper, calledThisSheet, perceived : P → Prop) (shownHere : P → H → Prop) (contains : H → H → Prop) (universalHere : H → Prop) (first, second : P) . paper(first) ⟶ paper(second) ⟶ first ≠ second ⟶ (∀(p : P) . paper(p) ⟶ calledThisSheet(p)) ⟶ (∀(p : P) (h : H) . shownHere(p,h) ⟶ (∃(x, y : H) . x ≠ y ∧ contains(h,x) ∧ contains(h,y))) ⟶ (∀(h, x, y : H) . x ≠ y ⟶ contains(h,x) ⟶ contains(h,y) ⟶ universalHere(h)) ⟶ (∀(p : P) (h : H) . shownHere(p,h) ⟶ universalHere(h) ⟶ perceived(p)) ⟶ (∃(h : H) . shownHere(first,h)) ⟶ calledThisSheet(first) ∧ calledThisSheet(second) ∧ ¬(∀(p : P) . calledThisSheet(p) ⟶ p = first) ∧ (∃(h : H) . shownHere(first,h) ∧ universalHere(h)) ∧ perceived(first)
~~~

**范围**　第 110 段特意说眼前这张同先前那张不同。calledThisSheet 只取黑格尔所论词语说出的内容。指示中的「这里」按第 108 段来读。把这样领受对象说成知觉，取末句的「nehme ich wahr」。

## 展开的运动与聚合为一的对象

[知觉 ¶111，GW 9，71 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-111>)

> er das Zusammengefaßtsein derselben

感性确定性所意指的是这个，指示时产生的普遍者却成了知觉的原则。沿着同一次指示看，展开各环节是知觉活动，同一批环节聚合在一起就是它的对象。

### 0773

概念与条件　[`theMomentsOfPerceivingAndItsObject`](../../PhilosophyLean/HegelSpiritRight.lean#L1703)

若知觉活动所展开的是指示运动中的那些环节，知觉的对象则把同一次指示运动中的环节集合起来，那么就各环节而言，知觉所展开的恰是它的对象所聚合的。

~~~text
∀(A, O, M : 𝒰) (objectOf : A → O → Prop) (shown, unfolds : A → M → Prop) (collected : O → M → Prop) . (∀(a : A) (m : M) . unfolds(a,m) ↔ shown(a,m)) ⟶ (∀(a : A) (o : O) . objectOf(a,o) ⟶ (∀(m : M) . collected(o,m) ↔ shown(a,m))) ⟶ (∀(a : A) (o : O) . objectOf(a,o) ⟶ (∀(m : M) . unfolds(a,m) ↔ collected(o,m)))
~~~

**范围**　第 111 段从指示的运动回看知觉及其对象的共同来历。shown 限于这次指示中出现的环节。这里从展开和聚合两种说法中取出黑格尔所说的内容同一。

## 「这个」的无保有感性内容

[知觉 ¶¶112–113，GW 9，71–72 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-113>)

> ein Negieren und ein Aufbewahren zugleich

知觉里仍有感性内容，原先只在感性确定性旁边伴随出现的丰富性在这里才取得位置。被扬弃的是这个感性个别者，否定它所得到的「无」仍有它的内容，保留了直接性。

### 0774

概念与条件　[`theSensibleInTheSublatedThis`](../../PhilosophyLean/HegelSpiritRight.lean#L1715)

若扬弃「这个」既否定原先所意指的个别性，又保存感性的直接性，这样经由否定而保存的直接性正是感性普遍性，那么扬弃所得之中，同一个感性内容还保有直接性，已失去原先所意指的个别形式，成为感性普遍者。

~~~text
∀(S, R : 𝒰) (negatesThis, preservesImmediacy, preservesAsSingular, sensibleUniversal : R → S → Prop) (sublation : R → S → Prop) . (∀(r : R) (s : S) . sublation(r,s) ⟶ negatesThis(r,s) ∧ preservesImmediacy(r,s)) ⟶ (∀(r : R) (s : S) . negatesThis(r,s) ⟶ ¬preservesAsSingular(r,s)) ⟶ (∀(r : R) (s : S) . preservesImmediacy(r,s) ⟶ negatesThis(r,s) ⟶ sensibleUniversal(r,s)) ⟶ (∀(r : R) . (∃(s : S) . sublation(r,s)) ⟶ (∃(s : S) . preservesImmediacy(r,s) ∧ ¬preservesAsSingular(r,s) ∧ sensibleUniversal(r,s)))
~~~

**范围**　第 113 段以「这个」的无说明扬弃兼有否定和保存两义。黑格尔在此预告这个感性普遍者将规定为性质，到第 115 段再以「一」和「也」的区分说明性质怎样完成。

## 这块盐的性质就在同一个这里

[知觉 ¶113，GW 9，72 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-113>)

> jede ist allenthalben

白、辛、立方形和一定的重量被一个又一个「也」串起来。它们相互贯通，白并不改变立方形，两者又都不改变辛。黑格尔还特地说，任何一项都没有另一个「这里」。

### 0775

概念与条件　[`thePropertiesThroughoutThisSalt`](../../PhilosophyLean/HegelSpiritRight.lean#L1730)

白、辛、立方形和一定的重量是这块盐的性质。若每一性质都遍在同一个这里，那么在这块盐的这个这里之内，随处都有白、辛、立方形和一定的重量这四项同在。

~~~text
∀(H, P : 𝒰) (withinSalt : H → Prop) (atHere : H → P → Prop) (propertyOfSalt : P → Prop) (white, sharp, cubic, weight : P) . propertyOfSalt(white) ⟶ propertyOfSalt(sharp) ⟶ propertyOfSalt(cubic) ⟶ propertyOfSalt(weight) ⟶ (∀(p : P) . propertyOfSalt(p) ⟶ (∀(h : H) . withinSalt(h) ⟶ atHere(h,p))) ⟶ (∀(h : H) . withinSalt(h) ⟶ atHere(h,white) ∧ atHere(h,sharp) ∧ atHere(h,cubic) ∧ atHere(h,weight))
~~~

**范围**　第 113 段说没有一项性质另有一个这里，每一项都遍在别项所在的那同一个这里。atHere 按这段话表示性质在同一个这里相互贯通。立方形和重量也按黑格尔在此处的列举来取。

## 白同辛一起出现，规定为白又须同黑相对

[知觉 ¶¶113–115，120，GW 9，72–73，76 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-120>)

> das Weiße ist nur in Entgegensetzung gegen das Schwarze

到第 120 段，黑格尔用白同黑的对立说明白本身的规定性。把这句话接到先前的盐上，白同辛、白同黑这两种关系就把第 115 段所说性质兼有的两个方面显出在同一个物中。

### 0776

推论　[`whitenessSharpnessAndTheExclusionOfBlack`](../../PhilosophyLean/HegelSpiritRight.lean#L1743)

依第 775 项，盐的白、辛、立方形和一定的重量在同一个这里处处同在。又若同一物在同一方面排斥相反的性质，白和黑相反，那么在这个这里的每一处，白都同辛等性质并存，白与辛并不处于这种排斥的关系，黑则被排除。

~~~text
∀(H, P : 𝒰) (withinSalt : H → Prop) (atHere : H → P → Prop) (propertyOfSalt : P → Prop) (opposed : P → P → Prop) (white, sharp, cubic, weight, black : P) . propertyOfSalt(white) ⟶ propertyOfSalt(sharp) ⟶ propertyOfSalt(cubic) ⟶ propertyOfSalt(weight) ⟶ (∀(p : P) . propertyOfSalt(p) ⟶ (∀(h : H) . withinSalt(h) ⟶ atHere(h,p))) ⟶ (∀(h : H) (p, q : P) . withinSalt(h) ⟶ atHere(h,p) ⟶ opposed(p,q) ⟶ ¬atHere(h,q)) ⟶ opposed(white,black) ⟶ (∀(h : H) . withinSalt(h) ⟶ atHere(h,white) ∧ atHere(h,sharp) ∧ atHere(h,cubic) ∧ atHere(h,weight) ∧ ¬opposed(white,sharp) ∧ ¬atHere(h,black))
~~~

**范围**　白和辛的并列见第 113 段。第 114–115 段说「一」排斥对立的性质。第 120 段明举白和黑。这里把第 777 项的排斥条件用于同一块盐的同一方面。

## 性质把「也」同「一」联在一起

[知觉 ¶¶114–115，GW 9，72–73 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-115>)

> das Ausschließen entgegengesetzter Eigenschaften

同一个物给多项性质以共同的媒介，这一面叫作「也」。每项又有它的规定性，同被排在这个媒介之外的性质相对立，这一面落实在排斥的「一」。性质本身把两者联系起来。

### 0777

推论　[`theAlsoAndTheExcludingOne`](../../PhilosophyLean/HegelSpiritRight.lean#L302)

若一物在同一方面具备某性质便排斥同它对立的性质，那么同这项性质并存于「也」中的另一性质并不同它对立，对立的那一项则不在这个物中。

~~~text
∀(P : 𝒰) (belongs : P → Prop) (opposed : P → P → Prop) (p, q, r : P) . (∀(a, b : P) . belongs(a) ⟶ opposed(a,b) ⟶ ¬belongs(b)) ⟶ belongs(p) ⟶ belongs(q) ⟶ opposed(p,r) ⟶ ¬opposed(p,q) ∧ ¬belongs(r)
~~~

**范围**　第 114 段说性质之所以有规定，在于同别的性质相对立。第 115 段明说对立的性质已被排除在这个「也」之外。belongs 限于一个物在同一方面所具有的性质。

## 眼、舌和触觉分担不同的性质

[知觉 ¶¶118–119，GW 9，75–76 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-119>)

> an unser Auge gebracht

知觉者起初只想照实领受对象。经历了不断纠正的循环，他发觉自己的反思总要参与进来。为了保住物是一，他先把性质的分散接过来，分到眼、舌和触觉上。

### 0778

推论　[`eyeTongueAndTouch`](../../PhilosophyLean/HegelSpiritRight.lean#L1759)

物在眼前白，接触舌头时辛，摸来呈立方形。若知觉者把这几项的分开归到自己不同的感官上，因而凡这几项都在他这里分开，他便成了它们分立的媒介，物也就能守住它的一，那么眼、舌和触觉的区别使知觉者得以把自己当作白、辛、立方形的共同媒介，同时仍把物当作一。

~~~text
∀(S, P : 𝒰) (presentTo : P → S → Prop) (separatedInPerceiver : P → P → Prop) (perceiverAsMedium, thingKeptOne : P → P → P → Prop) (eye, tongue, touch : S) (white, sharp, cubic : P) . presentTo(white,eye) ⟶ presentTo(sharp,tongue) ⟶ presentTo(cubic,touch) ⟶ eye ≠ tongue ⟶ eye ≠ touch ⟶ tongue ≠ touch ⟶ (∀(p, q : P) (s, t : S) . presentTo(p,s) ⟶ presentTo(q,t) ⟶ s ≠ t ⟶ separatedInPerceiver(p,q)) ⟶ (∀(p, q, r : P) . separatedInPerceiver(p,q) ⟶ separatedInPerceiver(p,r) ⟶ separatedInPerceiver(q,r) ⟶ perceiverAsMedium(p,q,r)) ⟶ (∀(p, q, r : P) . perceiverAsMedium(p,q,r) ⟶ thingKeptOne(p,q,r)) ⟶ perceiverAsMedium(white,sharp,cubic) ∧ thingKeptOne(white,sharp,cubic)
~~~

**范围**　第 119 段要保住物的一，把各项的分散归给知觉者。thingKeptOne 表示意识借此仍然认定物是一。第 120 段马上追究每一项自身的规定性。

## 物以它自己的规定性区别于别物

[知觉 ¶¶120–122，GW 9，76–77 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-120>)

> durch die Bestimmtheit

若把多样性都归给感官，物留下来的「一」却同别的物所具有的「一」无异。它要排斥他物，便须有它自己的规定。于是多项不同的性质又回到这一个物里，意识转而替物承当统一。

### 0779

推论　[`theThingExcludesThroughItsDeterminacy`](../../PhilosophyLean/HegelSpiritRight.lean#L1779)

诸物都同样是「一」。若一物排斥别物须凭它自己的一个规定，而物本有的性质只有作为多个相互区分的性质才是确定的，那么相互区别的两物都各自是一，排斥别物的这一物本身也已有多项不同的性质，其中有它用来区别于别物的规定。

~~~text
∀(T, P : 𝒰) (one : T → Prop) (excludes : T → T → Prop) (own : T → P → Prop) (distinguishes : P → T → T → Prop) . (∀(t : T) . one(t)) ⟶ (∀(x, y : T) . excludes(x,y) ⟶ (∃(p : P) . own(x,p) ∧ distinguishes(p,x,y))) ⟶ (∀(x : T) (p : P) . own(x,p) ⟶ (∃(q : P) . own(x,q) ∧ q ≠ p)) ⟶ (∀(x, y : T) . excludes(x,y) ⟶ one(x) ∧ one(y) ∧ (∃(p, q : P) . own(x,p) ∧ own(x,q) ∧ p ≠ q ∧ distinguishes(p,x,y)))
~~~

**范围**　第 120 段把多样性归还给物。存在另一个不同的自有性质，取自该段关于规定性的要求。第 121 段意识转而把统一归在自己这里，用「就……而言」分开各项。

## 物从自己的本质特性上失去独立性

[知觉 ¶¶123–126，GW 9，77–78 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-125>)

> durch seine wesentliche Eigenschaft zugrunde

把冲突分摊给不同的物，每个物就得有一项使它区别于别物的特性。这项特性使它同他物相对立，也因此把它同他物联系起来。想把独立性寄托在这项特性上，困难恰从这里发生。

### 0780

推论　[`thePropertyOnWhichIndependenceFounders`](../../PhilosophyLean/HegelSpiritRight.lean#L1794)

若一物的本质特性使它同另一物对立，这种对立本身就是对别物的关系，而独立自存的「一」又须排除这种关系，那么正是使它区别于他物的那项特性，使它同这一他物发生关系，它也就保不住这样理解的独立性。

~~~text
∀(T, P : 𝒰) (character : T → P → Prop) (opposesBy, relatesBy : T → T → P → Prop) (independent : T → Prop) . (∀(x : T) (p : P) . character(x,p) ⟶ (∃(y : T) . x ≠ y ∧ opposesBy(x,y,p))) ⟶ (∀(x, y : T) (p : P) . opposesBy(x,y,p) ⟶ relatesBy(x,y,p)) ⟶ (∀(x, y : T) (p : P) . independent(x) ⟶ x ≠ y ⟶ ¬relatesBy(x,y,p)) ⟶ (∀(x : T) (p : P) . character(x,p) ⟶ (∃(y : T) . x ≠ y ∧ opposesBy(x,y,p) ∧ relatesBy(x,y,p)) ∧ ¬independent(x))
~~~

**范围**　第 123 段试把冲突分派给不同的物。第 124 段追出各物本有的区别性格。第 125 段把同他物的联系看作这种自为存在的终止。independent 限于这一严格的独立性。

## 本质特性与必要的多样性

[知觉 ¶¶124，127–128，GW 9，77–79 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-127>)

> nur noch in den Worten

意识让使物区别于他物的规定成为本质，把其余多样性看成次要的规定，却又承认它不能从物中缺去。第 127 段说这一区别只在字面上还保留着，原先据此分开的两个方面也就合到了一处。

### 0781

推论　[`theNecessaryButInessentialManifold`](../../PhilosophyLean/HegelSpiritRight.lean#L1809)

物的其余多样性被称为非本质的，却也是必要的，不能从物中缺去。若黑格尔由此判断这项多样性同本质特性的区分已只在言辞中成立，而自为和为他的最后一层分派有赖于这种区分，那么这里称为非本质的多样性既不可缺去，又只在言辞中同本质特性分开，把自为和为他分到不同方面的做法也就失去了根据。

~~~text
∀(T, D : 𝒰) (furtherManifold, necessary, calledInessential, canBeAbsent, merelyVerbal : T → D → Prop) (lastQualification : T → Prop) . (∀(t : T) (d : D) . furtherManifold(t,d) ⟶ necessary(t,d) ∧ calledInessential(t,d)) ⟶ (∀(t : T) (d : D) . necessary(t,d) ⟶ ¬canBeAbsent(t,d)) ⟶ (∀(t : T) (d : D) . furtherManifold(t,d) ⟶ calledInessential(t,d) ⟶ necessary(t,d) ⟶ merelyVerbal(t,d)) ⟶ (∀(t : T) (d : D) . merelyVerbal(t,d) ⟶ ¬lastQualification(t)) ⟶ (∀(t : T) . (∃(d : D) . furtherManifold(t,d)) ⟶ (∃(d : D) . calledInessential(t,d) ∧ ¬canBeAbsent(t,d) ∧ merelyVerbal(t,d)) ∧ ¬lastQualification(t))
~~~

**范围**　第 124 段保留了价值不等的两个「就……而言」。把必要而非本质的规定同本质特性的区分判为仅存于言辞，是第 127 段的判断，在此直接列为前提。lastQualification 取第 128 段所说的最后一个「就……而言」。

## 物恰在同一方面自为又为他

[知觉 ¶¶128–130，GW 9，79–80 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-128>)

> in einer und derselben Rücksicht das Gegenteil seiner selbst

「就……而言」本来用来把物的不同规定分开。第 128 段反复使用这个说法，恰在物为他之处它才自为，恰在它自为之处它又为他。这种统一把知觉带到知性的开头。

### 0782

推论　[`forItselfInBeingForAnother`](../../PhilosophyLean/HegelSpiritRight.lean#L1827)

若物恰在它自为的同一方面也为他，而在它为他的同一方面又自为，且两者在同一方面相属意味着它们有本质的统一，这种统一给出无条件的普遍性，那么从自为或为他中的任何一项出发，在这一方面都会同时有两项及其统一，进而得到无条件的普遍性。

~~~text
∀(T, R : 𝒰) (forItself, forAnother : T → R → Prop) (inUnity, unconditioned : T → Prop) . (∀(t : T) (r : R) . forItself(t,r) ⟶ forAnother(t,r)) ⟶ (∀(t : T) (r : R) . forAnother(t,r) ⟶ forItself(t,r)) ⟶ (∀(t : T) (r : R) . forItself(t,r) ⟶ forAnother(t,r) ⟶ inUnity(t)) ⟶ (∀(t : T) . inUnity(t) ⟶ unconditioned(t)) ⟶ (∀(t : T) (r : R) . forItself(t,r) ∨ forAnother(t,r) ⟶ forItself(t,r) ∧ forAnother(t,r) ∧ inUnity(t) ∧ unconditioned(t))
~~~

**范围**　第 128 段说最后一个「就……而言」消失了。r 从头至尾指同一方面。由这种统一进入无条件的普遍性，是第 129 段给出的另一项前提。

## 自为和为他的统一也规定内容

[力与知性 ¶¶132–134，GW 9，82–83 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-134>)

> eine bestimmte Weise, für sich zu sein

知性先把无条件的普遍者看成对象，我们则要看上一章所得已经含有什么。即使设想另有一种特殊内容，它的特殊性也仍是自为并且同他物相关的一种方式，刚才说到的统一也就在这内容自身之中。

### 0783

推论　[`theUnconditionedUniversalAsContent`](../../PhilosophyLean/HegelSpiritRight.lean#L1851)

若任何特殊的内容本身都是自为并同他物相关的一种特定方式，而这种方式的真实规定在于自为和为他的统一，内容通过这一统一回到无条件的普遍性，那么每一项这样的内容都回到这一普遍性，不能另有一项凭其特殊性逃开这种回归。

~~~text
∀(C, F : 𝒰) (content : C → Prop) (particularMode : C → F → Prop) (beingForSelf, beingForAnother, united : F → Prop) (returnsToUniversal : C → Prop) . (∀(c : C) . content(c) ⟶ (∃(f : F) . particularMode(c,f) ∧ beingForSelf(f) ∧ beingForAnother(f))) ⟶ (∀(f : F) . beingForSelf(f) ⟶ beingForAnother(f) ⟶ united(f)) ⟶ (∀(c : C) (f : F) . particularMode(c,f) ⟶ united(f) ⟶ returnsToUniversal(c)) ⟶ (∀(c : C) . content(c) ⟶ returnsToUniversal(c)) ∧ ¬(∃(c : C) . content(c) ∧ ¬returnsToUniversal(c))
~~~

**范围**　第 132–133 段说明知性此时先把结果看成对象。第 134 段先说这种统一似乎只涉及形式，随即明说即使另有特殊内容，也仍是这样一种自为和同他物相关的方式。content 限于这一论域。

## 诸质的展开与收摄

[力与知性 ¶¶135–136，GW 9，83–85 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-136>)

> ihre Einheit unmittelbar in die Entfaltung

在知觉中说到的「也」和「一」，如今表现为独立诸质的普遍媒介和反思回自身的统一。诸质在同一媒介中相互贯通，独立性收入统一，统一又展开为诸质。黑格尔把这一运动叫作力。

### 0784

推论　[`theMediumAndTheReflectedOne`](../../PhilosophyLean/HegelSpiritRight.lean#L1870)

媒介既是诸质的展开，又同诸质的统一不可分，后者使诸质的独立性收回。若这统一本身作为诸质赖以存在的媒介又过渡到展开，展开复归于收摄，那么两次过渡所关涉的就是同一个多。黑格尔把这种从统一到展开、又从展开回到统一的运动叫作力。

~~~text
∀(F, M : 𝒰) (mediumOf, spreadOf, broughtIntoOne, reducedToUnity : F → M → Prop) (issuesIn, returnsTo : F → M → Prop) (movementOfForce : F → Prop) . (∀(f : F) (m : M) . mediumOf(f,m) ⟶ spreadOf(f,m) ∧ broughtIntoOne(f,m)) ⟶ (∀(f : F) (m : M) . spreadOf(f,m) ⟶ broughtIntoOne(f,m) ⟶ reducedToUnity(f,m)) ⟶ (∀(f : F) (m : M) . reducedToUnity(f,m) ⟶ mediumOf(f,m) ⟶ issuesIn(f,m)) ⟶ (∀(f : F) (m : M) . spreadOf(f,m) ⟶ reducedToUnity(f,m) ⟶ returnsTo(f,m)) ⟶ (∀(f : F) (m : M) . issuesIn(f,m) ⟶ returnsTo(f,m) ⟶ movementOfForce(f)) ⟶ (∀(f : F) . (∃(m : M) . mediumOf(f,m)) ⟶ (∃(m : M) . spreadOf(f,m) ∧ reducedToUnity(f,m) ∧ issuesIn(f,m) ∧ returnsTo(f,m)) ∧ movementOfForce(f))
~~~

**范围**　第 136 段接续知觉中的「也」与「一」。m 指展开的诸质。issuesIn 记统一过渡到展开，returnsTo 记展开回到收摄，两个方向都按这段话列作前提。

## 退回自身的力在表现中仍是自身内的力

[力与知性 ¶136，GW 9，83–85 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-136>)

> die in sich zurückgedrängte Kraft muß sich äußern

诸质的展开叫作力的表现，收回则叫作本来的力。说完这一区别，黑格尔紧接着加了两句，退回自身的力必须表现自己，力在表现中同样是自身内的力。

### 0785

推论　[`forceInItsExpression`](../../PhilosophyLean/HegelSpiritRight.lean#L1891)

若退回自身的力必然表现自己，在表现中诸质展开，力又仍是自身内的力，那么就有属于这一力的表现，诸质在其中展开，力也在其中保持自身。由前一项要求可见，退回自身的力不能全无表现。

~~~text
∀(F, E : 𝒰) (withdrawn : F → Prop) (expressionOf, remainsWithin, spreadingOfMatters : E → F → Prop) . (∀(f : F) . withdrawn(f) ⟶ (∃(e : E) . expressionOf(e,f))) ⟶ (∀(e : E) (f : F) . expressionOf(e,f) ⟶ spreadingOfMatters(e,f) ∧ remainsWithin(e,f)) ⟶ (∀(f : F) . withdrawn(f) ⟶ (∃(e : E) . expressionOf(e,f) ∧ spreadingOfMatters(e,f) ∧ remainsWithin(e,f))) ∧ ¬(∃(f : F) . withdrawn(f) ∧ (∀(e : E) . ¬expressionOf(e,f)))
~~~

**范围**　第 136 段先把表现同所谓本来的力分开，再明列这两层规定。withdrawn 取退回自身的力，remainsWithin 指它在表现中仍是自身内的力。这里说到的还是力的概念。

## 力两次受到激发

[力与知性 ¶137，GW 9，85 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-137>)

> sollizitiert sie zur Reflexion in sich selbst

把力先当作排斥的「一」，诸质的展开就像从外面来激发它。等到力表现自己，它自己就是诸质的媒介。现在倒是「一」像从外面来，激发它返回自身。

### 0786

推论　[`theTwoSolicitations`](../../PhilosophyLean/HegelSpiritRight.lean#L1909)

力先被设为「一」，诸质的媒介显作他者。力本身必须表现自己，前来激发它的媒介正是它表现出来所成为的东西。力作为媒介又必须是一，此时「一」反而显作前来激发它返回自身的他者。依这两层规定，同一力受激发表现为媒介，又受激发而返回自身。

~~~text
∀(F : 𝒰) (initiallyOne, mediumAppearsOther, mustExpress, solicitedToExpress, becomesMedium, oneAppearsOther, mustBeOne, solicitedToReturn, returnsWithin : F → Prop) . (∀(f : F) . initiallyOne(f) ⟶ mediumAppearsOther(f) ∧ mustExpress(f)) ⟶ (∀(f : F) . mediumAppearsOther(f) ⟶ mustExpress(f) ⟶ solicitedToExpress(f) ∧ becomesMedium(f)) ⟶ (∀(f : F) . becomesMedium(f) ⟶ oneAppearsOther(f) ∧ mustBeOne(f)) ⟶ (∀(f : F) . oneAppearsOther(f) ⟶ mustBeOne(f) ⟶ solicitedToReturn(f) ∧ returnsWithin(f)) ⟶ (∀(f : F) . initiallyOne(f) ⟶ solicitedToExpress(f) ∧ becomesMedium(f) ∧ oneAppearsOther(f) ∧ solicitedToReturn(f) ∧ returnsWithin(f))
~~~

**范围**　第 137 段把两次显为外来的东西逐一收回到力自身。mediumAppearsOther 与 oneAppearsOther 只记什么显为他者，mustExpress 和 mustBeOne 才说到力自身的必然性。

## 激发者本身也是力

[力与知性 ¶¶137–138，GW 9，85–86 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-138>)

> ist, wie sich unmittelbar ergibt, selbst Kraft

考察这个先后激发力表现和返回的他者，在它那里媒介和一同样各是消逝的环节。凭着这个理由，黑格尔才说这里有两个力，它们的概念相同。

### 0787

推论　[`theOtherIsItselfForce`](../../PhilosophyLean/HegelSpiritRight.lean#L1928)

激发力表现的他者显为媒介，激发它返回自身的他者显为一。若这是同一他者的两种形态，二者都只是消逝的环节，而这正是力的规定，那么激发者自己也是力。它既已同原来的力区分开来，就有了概念相同的两个力。

~~~text
∀(F : 𝒰) (solicitsExpression, solicitsReturn : F → F → Prop) (asMedium, asOne, formsPass, force : F → Prop) . (∀(x, y : F) . solicitsExpression(y,x) ⟶ asMedium(y)) ⟶ (∀(x, y : F) . solicitsReturn(y,x) ⟶ asOne(y)) ⟶ (∀(y : F) . asMedium(y) ⟶ asOne(y) ⟶ formsPass(y) ⟶ force(y)) ⟶ (∀(x, y : F) . force(x) ⟶ x ≠ y ⟶ solicitsExpression(y,x) ⟶ solicitsReturn(y,x) ⟶ formsPass(y) ⟶ force(y) ∧ (∃(a, b : F) . a ≠ b ∧ force(a) ∧ force(b)))
~~~

**范围**　第 138 段明列他者也是力的理由。formsPass 说两种形态在它那里都只是消逝的环节。x ≠ y 指这一阶段已区分的两力，它们能否各自独立要看接下来的相互作用。

## 力由对方激发才成为激发者

[力与知性 ¶¶138–139，GW 9，85–86 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-139>)

> sollizitiert wird, sollizitierend zu sein

一力作为媒介出现，激发另一退回自身的力表现出来。但它本身要靠对方退回自身才成得了媒介，因而正是对方使它能够激发。两力的职分在相互规定中已经换过。

### 0788

推论　[`solicitedToSolicit`](../../PhilosophyLean/HegelSpiritRight.lean#L1942)

若激发者由被它激发的力才取得这一职分，而由对方取得激发者的职分就是受到对方激发，那么起初的激发者自己也是受另一力激发的，另一力反过来作激发者，也由头一个力才有这一职分。

~~~text
∀(F : 𝒰) (solicits, givenRoleBy : F → F → Prop) . (∀(x, y : F) . solicits(x,y) ⟶ givenRoleBy(x,y)) ⟶ (∀(x, y : F) . givenRoleBy(x,y) ⟶ solicits(y,x)) ⟶ (∀(x, y : F) . solicits(x,y) ⟶ givenRoleBy(x,y) ∧ solicits(y,x) ∧ givenRoleBy(y,x))
~~~

**范围**　第 139 段举普遍媒介和退回自身的力。前者由后者才成为媒介，后者正因此也在激发它。givenRoleBy 专指由对方取得激发者这一规定。

## 两种差别的联系

[力与知性 ¶¶139–140，148，GW 9，86–87，90–91 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-140>)

> als Unterschiede des Inhalts und der Form

看内容，有退回自身的力和诸质的媒介。看职分，有激发者和被激发者。黑格尔先说意识亲眼见到的交换，再说我们在其中看出的对应，主动同退回自身相应，被动同媒介相应。

### 0789

推论　[`formAndContentInThePlayOfForces`](../../PhilosophyLean/HegelSpiritRight.lean#L1955)

依第 788 项，两力交换激发者和被激发者的职分。若激发就形式说是主动，被激发是被动，而就内容说主动对应退回自身的力，被动对应普遍媒介，那么沿两个激发方向各看一次，退回自身的力和媒介这两项内容规定也就随之换位。

~~~text
∀(F : 𝒰) (solicits, givenRoleBy : F → F → Prop) (active, passive, withdrawn, medium : F → F → Prop) . (∀(x, y : F) . solicits(x,y) ⟶ givenRoleBy(x,y)) ⟶ (∀(x, y : F) . givenRoleBy(x,y) ⟶ solicits(y,x)) ⟶ (∀(x, y : F) . solicits(x,y) ⟶ active(x,y) ∧ passive(y,x)) ⟶ (∀(x, y : F) . active(x,y) ⟶ withdrawn(x,y)) ⟶ (∀(x, y : F) . passive(x,y) ⟶ medium(x,y)) ⟶ (∀(x, y : F) . solicits(x,y) ⟶ (withdrawn(x,y) ∧ medium(y,x)) ∧ (withdrawn(y,x) ∧ medium(x,y)))
~~~

**范围**　第 139 段开头恰让激发者显作媒介。第 140 段随后说在我们看来形式差别和内容差别归于同一，第 148 段重述这一点。各关系都就交换中的相应职分而言，随职分转移。

## 两力在中间和接触中才有其所是

[力与知性 ¶¶139–141，GW 9，86–87 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-141>)

> nur in dieser Mitte und Berührung

两端起初像是各有稳定的本性，只派出一项外在属性到中间相接触。黑格尔从双方所得规定的来历说到两力自身，双方各自从对方取得的规定立刻就转到了对方那里。

### 0790

推论　[`theForcesAreWhatTheyAreInContact`](../../PhilosophyLean/HegelSpiritRight.lean#L1971)

依第 788 项，两个力都由对方取得激发的职分。若每个力之所是也全由它同对方的接触而有，而由这种接触才有的规定不能脱离它而独自保持，那么两力之中任何一力都没有一项本质规定能在接触之外固定地保留给自己。

~~~text
∀(F, D : 𝒰) (solicits, givenRoleBy : F → F → Prop) (essential, heldApart : F → D → Prop) (through : F → F → D → Prop) . (∀(x, y : F) . solicits(x,y) ⟶ givenRoleBy(x,y)) ⟶ (∀(x, y : F) . givenRoleBy(x,y) ⟶ solicits(y,x)) ⟶ (∀(x, y : F) (d : D) . givenRoleBy(x,y) ⟶ essential(x,d) ⟶ through(x,y,d)) ⟶ (∀(x, y : F) (d : D) . through(x,y,d) ⟶ ¬heldApart(x,d)) ⟶ (∀(x, y : F) . solicits(x,y) ⟶ ¬(∃(d : D) . essential(x,d) ∧ heldApart(x,d)) ∧ ¬(∃(d : D) . essential(y,d) ∧ heldApart(y,d)))
~~~

**范围**　第 141 段把职分的相互依赖推及两力本身之所是，明说两端并非各自固定而只把一种外在属性送到中间。这里单列这项推广，heldApart 指离开这种中介仍可独自持有。

## 空的彼岸

[力与知性 ¶¶144–146，GW 9，89–90 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-146>)

> im Leeren nichts erkannt wird

内在起初只是现象的无，积极地说是简单的普遍者。知性还没有在这个空的彼岸认出自己。盲人面前即使有丰富的世界，同有眼者身处一片黑暗一样无所见。这里的空先得从内在本身的规定说起。

### 0791

推论　[`theEmptyBeyond`](../../PhilosophyLean/HegelSpiritRight.lean#L1988)

若只取作彼岸的内在是空的，空的内在没有确定的内容，而要从中认识到什么就须有确定的内容，那么只这样规定内在时，确实没有什么可在其中认识。

~~~text
∀(I, D : 𝒰) (mereBeyond, empty : I → Prop) (determinateContent, knownIn : I → D → Prop) . (∀(i : I) . mereBeyond(i) ⟶ empty(i)) ⟶ (∀(i : I) (d : D) . empty(i) ⟶ ¬determinateContent(i,d)) ⟶ (∀(i : I) (d : D) . knownIn(i,d) ⟶ determinateContent(i,d)) ⟶ (∀(i : I) . mereBeyond(i) ⟶ ¬(∃(d : D) . knownIn(i,d)))
~~~

**范围**　第 146 段说，有眼者处在纯粹黑暗中或只有光的纯粹光明中也同样无所见。此处的根据在于把内在规定成了空的。黑格尔明说关于理性有无这种局限，此时还一无所知。

## 现象自身给内在以内容

[力与知性 ¶¶143–148，GW 9，88–91 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-147>)

> die Erscheinung als Erscheinung

知性经过力的游戏看到事物的内在。力的规定变动不居，整个游戏作为现象居间联结了知性和内在。黑格尔随后从这个彼岸的生成说起，现象也是它的充实。

### 0792

推论　[`appearanceFillsTheInner`](../../PhilosophyLean/HegelSpiritRight.lean#L2001)

若内在从现象而来，以它所从出的现象为中介，而这个现象就其为现象说也正给内在以内容，那么使内在得以产生的、居间中介的和充实内在的，便是同一现象。

~~~text
∀(I, A : 𝒰) (inner : I → Prop) (arisesFrom, mediatedBy, filledBy : I → A → Prop) (appearanceAsAppearance : A → Prop) . (∀(i : I) . inner(i) ⟶ (∃(a : A) . arisesFrom(i,a) ∧ appearanceAsAppearance(a))) ⟶ (∀(i : I) (a : A) . arisesFrom(i,a) ⟶ mediatedBy(i,a)) ⟶ (∀(i : I) (a : A) . mediatedBy(i,a) ⟶ appearanceAsAppearance(a) ⟶ filledBy(i,a)) ⟶ (∀(i : I) . inner(i) ⟶ (∃(a : A) . appearanceAsAppearance(a) ∧ arisesFrom(i,a) ∧ mediatedBy(i,a) ∧ filledBy(i,a)))
~~~

**范围**　第 143、145 段说力的游戏处在知性同内在之间。第 147 段说超感性者是「现象之为现象」，这里指感性世界和所知觉的世界已被扬弃、按其真相来看的情形。最后一项前提取这一理解。

## 普遍差别在规律中得到表达

[力与知性 ¶¶148–149，GW 9，90–91 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-148>)

> das Gesetz der Kraft

形式上的对立和内容上的对立在交换中归于同一，特殊的力相互区分原来也只凭这些规定。知性在不断变换的现象中把握住差别本身。变换收入内在，成了持久而同自身相等的差别。

### 0793

推论　[`theUniversalDifferenceAsLaw`](../../PhilosophyLean/HegelSpiritRight.lean#L313)

激发与被激发的形式差别、媒介与反思的统一的内容差别，归到同一差别。若特殊的力之间的差别只依这两者而立，因而也归到这一差别，就得到了汇合这三种对立的普遍差别。它在内在中成为变动现象的持久映象，并由此表现为规律。

~~~text
∀(D : 𝒰) (form, content, forces : D) (reducesTo : D → D → Prop) (universalDifference, abidingImage, law : D → Prop) . (∃(d : D) . reducesTo(form,d) ∧ reducesTo(content,d)) ⟶ (∀(d : D) . reducesTo(form,d) ⟶ reducesTo(content,d) ⟶ reducesTo(forces,d)) ⟶ (∀(d : D) . reducesTo(form,d) ⟶ reducesTo(content,d) ⟶ reducesTo(forces,d) ⟶ universalDifference(d)) ⟶ (∀(d : D) . universalDifference(d) ⟶ abidingImage(d)) ⟶ (∀(d : D) . universalDifference(d) ⟶ abidingImage(d) ⟶ law(d)) ⟶ (∃(d : D) . reducesTo(form,d) ∧ reducesTo(content,d) ∧ reducesTo(forces,d) ∧ abidingImage(d) ∧ law(d))
~~~

**范围**　第 148 段在归并两项差别之后才给出两力自身的差别随之归并的理由。第 149 段说普遍差别在规律中得到表达。reducesTo 取这种归并，law 指作为规律得到表达。

## 规律在现象中而未穷尽现象

[力与知性 ¶150，GW 9，91–92 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-150>)

> unter immer anderen Umständen

规律王国把变化中的持久差别留下来。同一规律在不同的情形中又有不同的现实性。黑格尔从这里说现象还留有一面未进入内在，并接着到规律本身去找这项欠缺。

### 0794

推论　[`aLawAmidChangingCircumstances`](../../PhilosophyLean/HegelSpiritRight.lean#L2519)

规律已经在现象之中，它的现实情形还随环境而异。若这种变化使现象仍有一面没有收入内在，而把现象整个充实起来就须没有这样的余留，那么在规律随情形而有不同现实性的地方，就有还留在内在以外的一面，此时的规律尚未穷尽它所出现于其中的现象。

~~~text
∀(L, E, C : 𝒰) (presentIn, exhausts : L → E → Prop) (circumstanceOf : C → E → Prop) (variesWith, outsideInner : L → C → Prop) . (∀(l : L) (e : E) (c : C) . presentIn(l,e) ⟶ circumstanceOf(c,e) ⟶ variesWith(l,c) ⟶ outsideInner(l,c)) ⟶ (∀(l : L) (e : E) . exhausts(l,e) ⟶ (∀(c : C) . circumstanceOf(c,e) ⟶ ¬outsideInner(l,c))) ⟶ (∀(l : L) (e : E) . presentIn(l,e) ⟶ (∃(c : C) . circumstanceOf(c,e) ∧ variesWith(l,c)) ⟶ (∃(c : C) . circumstanceOf(c,e) ∧ outsideInner(l,c)) ∧ ¬exhausts(l,e))
~~~

**范围**　第 150 段称静止的规律王国为知性的第一个真理。outsideInner 取黑格尔从现实情形的变化推到现象还有一面在内在之外的判断。exhausts 说穷尽现象的整个当前存在。

## 石头下落和天体运行的规律归并为一

[力与知性 ¶¶150–151，GW 9，91–93 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-150>)

> Die allgemeine Attraktion

规律有了规定性便有了许多条，知性要把许多条归到一条。黑格尔从石头下落和天体运行说到普遍吸引。特定的内容在归并中丢了，一切现实都有规律这一层却被说出来了。

### 0795

推论　[`fallingBodiesAndCelestialMotion`](../../PhilosophyLean/HegelSpiritRight.lean#L2535)

若要表出一条特定的规律，就得表出它所需的各项规定，而归并后的普遍规律对落体和天体运动都各略去了一项所需的规定，那么它就没有把这两条规律各自作为特定规律表出。另一方面，普遍吸引说一切事物同他物有持久的差别，若说出这种差别就是表明合规律性，那么普遍吸引确已说出一切现实本身都合乎规律。

~~~text
∀(L, D, A : 𝒰) (expressesLaw : L → L → Prop) (requires, expresses : L → D → Prop) (statesDifference : L → A → A → Prop) (statesLawfulness : L → A → Prop) (general, falling, celestial : L) . (∀(l : L) . expressesLaw(general,l) ⟶ (∀(d : D) . requires(l,d) ⟶ expresses(general,d))) ⟶ (∃(d : D) . requires(falling,d) ∧ ¬expresses(general,d)) ⟶ (∃(d : D) . requires(celestial,d) ∧ ¬expresses(general,d)) ⟶ (∀(a : A) . (∃(b : A) . a ≠ b ∧ statesDifference(general,a,b))) ⟶ (∀(l : L) (a, b : A) . a ≠ b ⟶ statesDifference(l,a,b) ⟶ statesLawfulness(l,a)) ⟶ ¬expressesLaw(general,falling) ∧ ¬expressesLaw(general,celestial) ∧ (∀(a : A) . statesLawfulness(general,a))
~~~

**范围**　第 150 段先说石头下落和天体运行，再说把一切规律归并为普遍吸引。两项遗漏是黑格尔对这一归并的判断，列作前提。statesDifference 专指说出与另一事物的持久差别，A 以现实事物为范围。

## 正电在同负电的关系中才是正电

[力与知性 ¶152，GW 9，93–94 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-152>)

> Wenn freilich positive Elektrizität gesetzt ist

先把电当作单纯的力，再由规律说出其中的差别，正电与负电便在规律里相对而立。一旦说出正电，按正的含义已经涉及负电。黑格尔特意把这一步的必然性安在已被设定的正电上。

### 0796

推论　[`positiveElectricityInRelationToNegative`](../../PhilosophyLean/HegelSpiritRight.lean#L2557)

若正电之为正只能在对负电的关系中成立，负电之为负也只能在对正电的关系中成立，那么在这一对规定中，设定一方也就设定了另一方。已设定正电，就有同它相对的负电，因而给出了有这种关系的一对。

~~~text
∀(E : 𝒰) (positive, negative : E → Prop) (opposedTo : E → E → Prop) . (∀(p : E) . positive(p) ⟶ (∃(n : E) . negative(n) ∧ opposedTo(p,n))) ⟶ (∀(n : E) . negative(n) ⟶ (∃(p : E) . positive(p) ∧ opposedTo(p,n))) ⟶ ((∃(p : E) . positive(p)) ↔ (∃(n : E) . negative(n))) ∧ ((∃(p : E) . positive(p)) ⟶ (∃(p, n : E) . positive(p) ∧ negative(n) ∧ opposedTo(p,n)))
~~~

**范围**　第 152 段在「若已设定正电」之后才说负电也有必然性。量词的范围是已经设定的电的规定。至于单纯的力「电」本身为什么要如此分化，黑格尔紧接着明说这一步没有得到说明。

## 把正负列入电的定义之后

[力与知性 ¶152，GW 9，93–94 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-152>)

> die Notwendigkeit ihrer Existenz

若正负本来就在定义里，刚才的「电是正电和负电」说出的便是它的概念。谈存在的必然性，此时说的是电的实存。黑格尔分别看只凭发现它和由其他力说明它的情形。

### 0797

推论　[`theExistenceOfElectricityAndItsDefinition`](../../PhilosophyLean/HegelSpiritRight.lean#L2579)

若把正负两种规定写入电的定义，按黑格尔的判断，这一定义仍不包含电之存在的必然性。他接着考虑两种说明。若只因发现了电而说它存在，照这种说明它的存在就没有必然性。若以别的力说明它的存在，所得的必然性便来自外面，论证也就回到了多条特定规律。

~~~text
∀(E, F : 𝒰) (definedByPolarity, merelyFound, necessaryByDefinition, necessaryExistence, externalNecessity, returnsToManyLaws : E → Prop) (throughOtherForce : E → F → Prop) . (∀(e : E) . definedByPolarity(e) ⟶ ¬necessaryByDefinition(e)) ⟶ (∀(e : E) . merelyFound(e) ⟶ ¬necessaryExistence(e)) ⟶ (∀(e : E) (f : F) . throughOtherForce(e,f) ⟶ externalNecessity(e)) ⟶ (∀(e : E) . externalNecessity(e) ⟶ returnsToManyLaws(e)) ⟶ (∀(e : E) . definedByPolarity(e) ⟶ merelyFound(e) ∨ (∃(f : F) . throughOtherForce(e,f)) ⟶ ¬necessaryByDefinition(e) ∧ (¬necessaryExistence(e) ∨ (externalNecessity(e) ∧ returnsToManyLaws(e))))
~~~

**范围**　第 152 段把「存在」改取为电的实存。merelyFound 指以发现电为唯一根据，黑格尔在这一支明说「全无必然性」。necessaryExistence 限于这样的说明所能给出的必然性。

## 运动的划分与时间、空间自身的关系

[力与知性 ¶153，GW 9，94 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-153>)

> die Entfernung wenigstens ohne die Geschwindigkeit

若运动已被说成时间同空间的关系，划分看来当然必要。时间和空间各自却都能离开对方来设想。说到距离和速度，黑格尔特意添了「至少」，明说的是距离可以离开速度来想。

### 0798

推论　[`timeSpaceAndThePartsOfMotion`](../../PhilosophyLean/HegelSpiritRight.lean#L2600)

若空间可以离开时间来设想，时间也可以离开空间来设想，至少距离可以离开速度来设想，而若两项按其本性相互要求，就不能这样分开设想，那么空间对时间、时间对空间、距离对速度，都没有在这个意义上显示出对另一项的内在需要。

~~~text
∀(M : 𝒰) (conceivableWithout, intrinsicallyRequires : M → M → Prop) (time, space, distance, speed : M) . conceivableWithout(space,time) ⟶ conceivableWithout(time,space) ⟶ conceivableWithout(distance,speed) ⟶ (∀(x, y : M) . intrinsicallyRequires(x,y) ⟶ ¬conceivableWithout(x,y)) ⟶ ¬intrinsicallyRequires(space,time) ∧ ¬intrinsicallyRequires(time,space) ∧ ¬intrinsicallyRequires(distance,speed)
~~~

**范围**　第 153 段区别运动本身的划分同各部分彼此的必然性。intrinsicallyRequires 取正与负那样按本性相互关联的意义，从表象能否分开来读这一关系是论证前提。距离和速度只按原句给的方向取。

## 说明闪电时规律和力的内容

[力与知性 ¶¶154–155，GW 9，94–95 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-154>)

> Die einzelne Begebenheit des Blitzes

从一次闪电说到电的规律，知性再给规律安放一个根据，叫作力。等到说这力怎样表现，相反的电出现又相互消失，恰是原先规律的内容。知性方才作出的区分又由它自己收回。

### 0799

推论　[`lightningInTheExplanation`](../../PhilosophyLean/HegelSpiritRight.lean#L2615)

说明闪电时，知性先把规律和作为根据的力分开。若它赋予力的内容就是力在表现中显出的内容，而这个表现又恰好重述了规律，那么力与规律的内容相同，从力这里找不出一项超出原来规律的内容。若这样说出内容上的同一就取消了先前所作的区分，那么知性自己又把它收回了。

~~~text
∀(A, C : 𝒰) (content : A → C → Prop) (distinguishes, cancelsDifference : A → A → Prop) (law, force, expression : A) . distinguishes(law,force) ⟶ (∀(c : C) . content(force,c) ↔ content(expression,c)) ⟶ (∀(c : C) . content(expression,c) ↔ content(law,c)) ⟶ (∀(x, y : A) . distinguishes(x,y) ⟶ (∀(c : C) . content(x,c) ↔ content(y,c)) ⟶ cancelsDifference(x,y)) ⟶ (∀(c : C) . content(law,c) ↔ content(force,c)) ∧ ¬(∃(c : C) . content(force,c) ∧ ¬content(law,c)) ∧ cancelsDifference(law,force)
~~~

**范围**　第 154 段举相反的电出现又相互消失，这是规律所说的，也是说明中描述力的方式。content 只取这一说明说出的内容。第 155 段由此转向知性作出区别又取消区别的运动。

## 第二条规律与变动本身的持久性

[力与知性 ¶¶156–157，GW 9，96–97 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-156>)

> eine Beständigkeit der Unbeständigkeit

第一条规律把变动中的差别当作一个持久的差别。第二条规律说出来的却是同者如何变为不同、不同者如何变为相同。它也有规律的恒常性，恒常的恰是这一变换。

### 0800

推论　[`theConstancyOfInconstancy`](../../PhilosophyLean/HegelSpiritRight.lean#L2953)

第一条规律说差别持久地同自身相等，第二条则说同者变得不同、不同者变得相同。若后一内容颠倒了前一内容，而第二条作为规律本身又是恒常的，那么它颠倒了第一条规律，自己所保持的恒常性恰是这种变换本身的恒常性。

~~~text
∀(L : 𝒰) (law, constant, fixedDifference, likeBecomesUnlike, unlikeBecomesLike, constancyOfChange : L → Prop) (reverses : L → L → Prop) (first, second : L) . law(second) ⟶ fixedDifference(first) ⟶ likeBecomesUnlike(second) ⟶ unlikeBecomesLike(second) ⟶ (∀(l : L) . law(l) ⟶ constant(l)) ⟶ (∀(l : L) . constant(l) ⟶ likeBecomesUnlike(l) ⟶ unlikeBecomesLike(l) ⟶ constancyOfChange(l)) ⟶ (∀(x, y : L) . fixedDifference(x) ⟶ likeBecomesUnlike(y) ⟶ unlikeBecomesLike(y) ⟶ reverses(y,x)) ⟶ reverses(second,first) ∧ constant(second) ∧ constancyOfChange(second)
~~~

**范围**　第 156 段把它叫作「不恒常的恒常」。第 157 段说明最初的规律王国把变化留给了知觉世界，颠倒的世界才把变化的原则收进内在。constant 取规律作为规律的持久性。

## 在同一磁体和同一电堆上寻找对极

[力与知性 ¶¶158–159，GW 9，97–98 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-159>)

> demselben Magnete vorhandene Nordpol

前一段把甜与酸、黑与白、南北两极接连放在两个世界中说。这一段重新看磁体和电堆。与南极相对的北极就在这个磁体上，氢极的对极也在这同一个电堆上。

### 0801

概念与条件　[`oppositePolesOnTheSameMagnet`](../../PhilosophyLean/HegelSpiritRight.lean#L2969)

磁体上有南极，它的对极北极就在这同一磁体上。电堆上有氢极，它的对极氧极也就在这同一电堆上。因此就两例中所举的每一极，都能在带有它的那一个物体上指出它的对极。

~~~text
∀(B, P : 𝒰) (onBody : B → P → Prop) (opposite : P → P → Prop) (magnet, column : B) (north, south, oxygen, hydrogen : P) . onBody(magnet,south) ⟶ onBody(magnet,north) ⟶ opposite(south,north) ⟶ onBody(column,hydrogen) ⟶ onBody(column,oxygen) ⟶ opposite(hydrogen,oxygen) ⟶ (∀(p : P) . (p = south ∨ p = hydrogen) ⟶ (∃(b : B) (q : P) . onBody(b,p) ∧ opposite(p,q) ∧ onBody(b,q)))
~~~

**范围**　第 158 段先列颠倒的例子，第 159 段才特说「同一磁体」和「同一电堆」。onBody 的同一个 b 保留了这一限定。氧极和氢极沿用原文的称呼。

**相关校读证明**　[PhG.theSecondWorldAsRepresented](../companion/PhG.md#s5)

## 刑罚使法律同现实重新和解

[力与知性 ¶¶158–159，GW 9，97–98 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-159>)

> die Aussöhnung des Gesetzes

讲复仇时，受伤害的个体要靠毁灭对方来恢复自己，这种恢复却颠倒为自我毁灭。转到已发生的罪行，黑格尔把颠倒落实到现实的刑罚上，法律作为刑罚发生作用，这一作用又由自己结束。

### 0802

推论　[`actualPunishmentAndTheRestoredLaw`](../../PhilosophyLean/HegelSpiritRight.lean#L2984)

若现实的刑罚使法律同在犯罪中反对它的现实重新和解，这种和解使法律实现，也使个体这一次反对法律的运动止息，而法律这样实现自己便取消了它作为刑罚的活动，重新成为静止而有效的法律，那么在使所犯之法实现自身的那一刑罚中，个体对法律和法律对个体的相向运动都终止了。

~~~text
∀(C, P, L : 𝒰) (violates : C → L → Prop) (punishes : P → C → Prop) (reconciles, realizesLaw, punitiveActivityEnds, individualOppositionEnds, lawAtRest : P → L → Prop) . (∀(c : C) (p : P) (l : L) . violates(c,l) ⟶ punishes(p,c) ⟶ reconciles(p,l)) ⟶ (∀(p : P) (l : L) . reconciles(p,l) ⟶ realizesLaw(p,l) ∧ individualOppositionEnds(p,l)) ⟶ (∀(p : P) (l : L) . realizesLaw(p,l) ⟶ punitiveActivityEnds(p,l)) ⟶ (∀(p : P) (l : L) . realizesLaw(p,l) ⟶ punitiveActivityEnds(p,l) ⟶ lawAtRest(p,l)) ⟶ (∀(c : C) (l : L) . violates(c,l) ⟶ (∃(p : P) . punishes(p,c)) ⟶ (∃(p : P) . punishes(p,c) ∧ reconciles(p,l) ∧ realizesLaw(p,l) ∧ punitiveActivityEnds(p,l) ∧ individualOppositionEnds(p,l) ∧ lawAtRest(p,l)))
~~~

**范围**　第 158 段先后说复仇、自我毁灭和赦免。这里取第 159 段转而说明的现实刑罚自身的颠倒。realizesLaw 限于法律借这次和解而实现，个体反对法律、法律惩罚个体这两项活动的终止都限于这一次冲突。

## 一个对立者就是另一对立者的对立者

[力与知性 ¶¶160–161，GW 9，98–99 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-160>)

> das Entgegengesetzte eines Entgegengesetzten

若只把两项各自放在一处，每项便只是一个存在者。称它为对立者，已经说到了它所对立的那一项。黑格尔由此说他者已在其中，进而把内在差别说成无限性。

### 0803

推论　[`theOppositeHasItsOtherInIt`](../../PhilosophyLean/HegelSpiritRight.lean#L3004)

在内在差别中，对立者是一个对立者的对立者。若处在这种对立关系中意味着自身包含它的他者，双方各自在自身包含对方就构成一个统一，那么就任一对立者都可说，在它自身中有它所对立的那一项，在那一项中又有它自身，两项同在一个统一中。

~~~text
∀(T : 𝒰) (oppositeTerm : T → Prop) (opposed, hasOtherWithin, unitedWith : T → T → Prop) . (∀(x : T) . oppositeTerm(x) ⟶ (∃(y : T) . opposed(x,y) ∧ opposed(y,x))) ⟶ (∀(x, y : T) . opposed(x,y) ⟶ hasOtherWithin(x,y)) ⟶ (∀(x, y : T) . hasOtherWithin(x,y) ⟶ hasOtherWithin(y,x) ⟶ unitedWith(x,y)) ⟶ (∀(x : T) . oppositeTerm(x) ⟶ (∃(y : T) . opposed(x,y) ∧ hasOtherWithin(x,y) ∧ hasOtherWithin(y,x) ∧ unitedWith(x,y)))
~~~

**范围**　第 160 段要求去掉把差别固定在不同存在要素中的感性表象。由对立进到自身包含对方，是黑格尔对「内在差别」的说明。第 161 段末由各有其他者说到统一。

## 被排除的差别已经站到了统一旁边

[力与知性 ¶162，GW 9，99–100 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-162>)

> die Abstraktion der Einfachheit

若先说纯粹的自同一完全没有差别，接着问差别怎么从中出来，排除差别的那一步已经让统一同差别相对。所谓纯粹的统一就已经成了分裂出来的一端。

### 0804

推论　[`unitySetBesideDifference`](../../PhilosophyLean/HegelSpiritRight.lean#L3019)

若把差别从所谓纯粹的统一排出去，便是把差别安放在它旁边，而同差别并列的统一就成为与差别相对的一端，那么这个排斥差别的统一已经是分裂出来的一端，不能充当原先所说的绝对本质。

~~~text
∀(U, D : 𝒰) (excludes, setsBeside, oneSide : U → D → Prop) (alreadyDivided, absoluteEssence : U → Prop) . (∀(u : U) (d : D) . excludes(u,d) ⟶ setsBeside(u,d)) ⟶ (∀(u : U) (d : D) . setsBeside(u,d) ⟶ oneSide(u,d)) ⟶ (∀(u : U) (d : D) . oneSide(u,d) ⟶ alreadyDivided(u) ∧ ¬absoluteEssence(u)) ⟶ (∀(u : U) . (∃(d : D) . excludes(u,d)) ⟶ (∃(d : D) . excludes(u,d) ∧ oneSide(u,d)) ∧ alreadyDivided(u) ∧ ¬absoluteEssence(u))
~~~

**范围**　第 162 段确实提到「差别怎么从纯粹本质里出来」这一问法。黑格尔从问法预设的排除着手。oneSide 指同差别相对的单纯性抽象，alreadyDivided 指分裂在这里已发生。

## 知性作说明时的对象

[力与知性 ¶¶154–155，163–164，GW 9，94–95，100–102 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-163>)

> Das Erklären des Verstandes

说明中才把规律里的差别归到力的统一，就已经作出了力和规律的新区别。知性又说力同规律有同样的内容。从这一运动已可以读出自我意识的活动，知性自己当作对象的却仍是正负电、距离和速度等。

### 0805

推论　[`theMovementOfExplanationAndItsObject`](../../PhilosophyLean/HegelSpiritRight.lean#L3054)

依第 799 项，知性说明闪电时区分力和规律，又因两者的内容相同而取消这个区别。若这种作出区别又取消区别的运动已描述了自我意识的活动，而知性此时把规律里的具体内容当作对象，尚未把这运动本身当作对象，那么眼前这个对象同时也是力的内容，知性自己所做的却已是那番描述自我意识的运动。

~~~text
∀(A, C : 𝒰) (content : A → C → Prop) (distinguishes, cancelsDifference, describesSelfConsciousness, movementAsObject : A → A → Prop) (takesAsObject : C → Prop) (law, force, expression : A) . distinguishes(law,force) ⟶ (∀(c : C) . content(force,c) ↔ content(expression,c)) ⟶ (∀(c : C) . content(expression,c) ↔ content(law,c)) ⟶ (∀(x, y : A) . distinguishes(x,y) ⟶ (∀(c : C) . content(x,c) ↔ content(y,c)) ⟶ cancelsDifference(x,y)) ⟶ (∀(x, y : A) . distinguishes(x,y) ⟶ cancelsDifference(x,y) ⟶ describesSelfConsciousness(x,y)) ⟶ (∃(c : C) . content(law,c) ∧ takesAsObject(c)) ⟶ ¬movementAsObject(law,force) ⟶ describesSelfConsciousness(law,force) ∧ (∃(c : C) . content(law,c) ∧ content(force,c) ∧ takesAsObject(c)) ∧ ¬movementAsObject(law,force)
~~~

**范围**　第 163 段举正负电、距离、速度、吸引力等。这里沿第 154 段闪电的例子推下去。¬movementAsObject 是第 163 段明说的限定，第 164 段接着区分我们所把握的无限性同知性仍带着感性外衣的对象。

## 「我区别我自己」

[力与知性 ¶¶163–165，GW 9，100–102 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-164>)

> Ich unterscheide mich von mir selbst

成为意识对象的如今是这样一种差别，意识作出它就立刻知道它已被扬弃。黑格尔转到第一人称来说「我」。第 165 段借揭开帷幕说，观看内在的和被看的内在已合到一起。

### 0806

推论　[`distinguishingMyselfFromMyself`](../../PhilosophyLean/HegelSpiritRight.lean#L3072)

若无限性本身成为意识的对象时，我区别我自己，也立即知道这样区别出来的同我没有分离，而这就在他在中反思回了自身，那么我恰在自己作出的这一区别中知道自己，这便是自我意识。

~~~text
∀(I, D : 𝒰) (infinityAsObject, selfConscious : I → Prop) (distinguishesItself, knowsNoSeparation, reflectionInOtherness : I → D → Prop) . (∀(i : I) . infinityAsObject(i) ⟶ (∃(d : D) . distinguishesItself(i,d) ∧ knowsNoSeparation(i,d))) ⟶ (∀(i : I) (d : D) . distinguishesItself(i,d) ⟶ knowsNoSeparation(i,d) ⟶ reflectionInOtherness(i,d)) ⟶ (∀(i : I) (d : D) . reflectionInOtherness(i,d) ⟶ selfConscious(i)) ⟶ (∀(i : I) . infinityAsObject(i) ⟶ (∃(d : D) . distinguishesItself(i,d) ∧ knowsNoSeparation(i,d) ∧ reflectionInOtherness(i,d)) ∧ selfConscious(i))
~~~

**范围**　第 164 段转用「我」说这一运动。knowsNoSeparation 指所作的区别立刻作为已扬弃的区别呈给我。新形态的意识本身还没有在先前诸形态中认出自己的本质，那一层此时只对我们成立。

## 从他在返回的自我意识与有生命的对象

[自我意识 ¶¶166–168，GW 9，103–105 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-167>)

> Tautologie des: Ich bin Ich

「我就是我」里，差别一经作出便已消失。要有从他在返回自身的运动，差别对意识还得有存在的形态。意识把眼前的对象看作有待取消的东西。黑格尔接着写，这个对象自在地也已经返回自身，因而是有生命的。

### 0807

推论　[`returnFromOtherness`](../../PhilosophyLean/HegelSpiritRight.lean#L3568)

若自我意识是从他在返回自身的运动，这种返回又要求意识区分出来的某个差别对它也具有存在的形态，那么每个差别都一经区分便失去这种形态的场合，既没有这种返回，也还没有自我意识。

~~~text
∀(S, D : 𝒰) (selfAware, returns : S → Prop) (distinguishes, subsists : S → D → Prop) (s : S) . (∀(x : S) . selfAware(x) ⟶ returns(x)) ⟶ (∀(x : S) . returns(x) ⟶ (∃(d : D) . distinguishes(x,d) ∧ subsists(x,d))) ⟶ (∀(d : D) . distinguishes(s,d) ⟶ ¬subsists(s,d)) ⟶ ¬returns(s) ∧ ¬selfAware(s)
~~~

**范围**　S 取意识的形态，D 取它所作的区别。第 167 段把一经区分就已取消的情形称作静止的同语反复。这里的存续只要求差别对意识也有存在的形态。

### 0808

推论　[`objectOfDesireIsLiving`](../../PhilosophyLean/HegelSpiritRight.lean#L3594)

设欲望已有直接对象。若每个这样的对象对自我意识都带着否定的标记，而自在地又已反思回自身，这种反思使它成为有生命的东西，作为有生命的东西它又有独立性，那么有同一直接对象对欲望带着否定的标记，又有生命和独立性。

~~~text
∀(A, O : 𝒰) (immediate, negativeFor : A → O → Prop) (reflects, living, independent : O → Prop) (a : A) . (∃(o : O) . immediate(a,o)) ⟶ (∀(o : O) . immediate(a,o) ⟶ negativeFor(a,o) ∧ reflects(o)) ⟶ (∀(o : O) . reflects(o) ⟶ living(o)) ⟶ (∀(o : O) . living(o) ⟶ independent(o)) ⟶ (∃(o : O) . immediate(a,o) ∧ negativeFor(a,o) ∧ living(o) ∧ independent(o))
~~~

**范围**　第 167 段先说有双重对象，第二个是自我意识自己。这里接读第 168 段对第一个对象的说明。自在的独立性先是对我们而言，欲望在满足中才经验到它。

## 个体在耗用他物中维持自身

[自我意识 ¶¶169–173，GW 9，105–107 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-171>)

> das Aufheben des individuellen Bestehens

个体形态从普遍的生命中分出，靠耗用与它相对的东西来维持自己。恰在这样做时，它也消解了赖以自立的对立。生命在消解中又分出形态。返回的统一把这些环节都包含在自身中。

### 0809

推论　[`lifeArticulatesItself`](../../PhilosophyLean/HegelSpiritRight.lean#L3610)

在同一生命过程中，设有个体形态维持自身。若这种维持要耗用与之相对的他物，由此也就消解了它赖以自立的对立，而这种消解又使生命本身分化，分化便有形态产生，则在维持某一形态、消解其独立对立的这个过程中也有形态生成。

~~~text
∀(P, F : 𝒰) (maintains, consumesOther, dissolves, takesShape : P → F → Prop) (divides : P → Prop) (p : P) . (∃(f : F) . maintains(p,f)) ⟶ (∀(f : F) . maintains(p,f) ⟶ consumesOther(p,f)) ⟶ (∀(f : F) . consumesOther(p,f) ⟶ dissolves(p,f)) ⟶ (∀(f : F) . dissolves(p,f) ⟶ divides(p)) ⟶ (∀(q : P) . divides(q) ⟶ (∃(g : F) . takesShape(q,g))) ⟶ (∃(f, g : F) . maintains(p,f) ∧ dissolves(p,f) ∧ takesShape(p,g))
~~~

**范围**　第 171 段把前一层转折放在耗用他物的活动里，再从同一生命实体的分化说明后一层转折。两个形态各有一个量词，所要求的是过程相同。没有预定重新出现的就是原有的个体。

**相关校读证明**　[PhG.reflectedUnity](../companion/PhG.md#s6)

## 欲望的对象须在场

[自我意识 ¶¶174–175，GW 9，107–108 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-174>)

> daß dies Aufheben sei

自我意识以取消独立的对象来取得自身的确定性。要取消它，须先有这个对象。满足使这一依赖关系显现出来。

### 0810

推论　[`desire_depends_on_its_object`](../../PhilosophyLean/HegelSpiritRight.lean#L3626)

若取消一个对象总要有这个对象，则满足恰好在确有一个对象被取消时发生。这里以取消一个在场对象来表示欲望的满足。

~~~text
∀(O : 𝒰) (present, cancelled : O → Prop) . (∀(o : O) . cancelled(o) ⟶ present(o)) ⟶ (Satisfaction(present, cancelled) ↔ (∃(o : O) . cancelled(o)))
~~~

**范围**　第 175 段用「要有这种取消，就得有这个他物」说明满足对对象的依赖。定义只取这里的满足。

## 欲望在满足中经验到对象的独立

[自我意识 ¶¶175–177，GW 9，107–109 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-175>)

> Selbständigkeit seines Gegenstandes

自我意识在取消对象之后重新产生对象和欲望。要得到满足，对象自身须实施否定，又能在否定中保持独立。到此处黑格尔才说，自我意识只在另一个自我意识中得到满足。

### 0811

推论　[`independent_object_regenerates`](../../PhilosophyLean/HegelSpiritRight.lean#L3632)

设欲望由取消在场的对象得到满足，并且每次取消之后欲望又生，也又有对象。于是欲望复起，先前有对象在场并被取消，后来又有对象。

~~~text
∀(O : 𝒰) (present, cancelled, later : O → Prop) (desire : Prop) . Satisfaction(present, cancelled) ⟶ (∀(o : O) . cancelled(o) ⟶ desire ∧ (∃(y : O) . later(y))) ⟶ desire ∧ (∃(x, y : O) . present(x) ∧ cancelled(x) ∧ later(y))
~~~

**范围**　再生产对象和欲望是第 175 段给出的条件。先后的对象各有一个量词，原句没有规定两者在数上同一。

## 在自行否定中仍独立的对象

[自我意识 ¶¶175–177，GW 9，107–109 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-176>)

> Die unterschiedene, nur lebendige Gestalt

生命形态在生命的过程中也自行取消独立性，随它的差别而消失。要让欲望得到所求的满足，对象须在自行否定中仍独立。黑格尔从这一规定说到有生命的自我意识。

### 0812

推论　[`satisfactionInAnotherSelf`](../../PhilosophyLean/HegelSpiritRight.lean#L3658)

若自我意识要在某一他物中达到满足，须由这个他物自己实行否定，并且它在这一否定中仍独立，而能自行否定又在其中独立的对象是自我意识，那么自我意识只能在一个对它为他者的自我意识中得到这种满足。

~~~text
∀(A : 𝒰) (satisfiedIn, otherFor : A → A → Prop) (negatesItself, independentInNegation, selfConscious : A → Prop) (a : A) . (∀(x : A) . satisfiedIn(a,x) ⟶ otherFor(a,x) ∧ negatesItself(x)) ⟶ (∀(x : A) . satisfiedIn(a,x) ⟶ negatesItself(x) ⟶ independentInNegation(x)) ⟶ (∀(x : A) . negatesItself(x) ⟶ independentInNegation(x) ⟶ selfConscious(x)) ⟶ (∀(x : A) . satisfiedIn(a,x) ⟶ otherFor(a,x) ∧ selfConscious(x))
~~~

**范围**　取欲望已经经验到自己依赖对象之后的要求。otherFor 指对象相对于这一自我意识的他在。第 176 段把保持独立的自行否定同生命形态的消解分开。到第 177 段，另一个自我意识正是对象。

### 0813

推论　[`disappearanceOfTheLivingShape`](../../PhilosophyLean/HegelSpiritRight.lean#L3643)

设有仅仅有生命的形态在生命过程中取消自己的独立性，且这种形态随其差别的取消便不再是原来那个独立形态。若这里要求的对象须自行取消差别而在其中仍独立，就既有自行取消差别而不能保持独立的实例，又可知凡满足这一要求的对象都超出了仅仅有生命的形态。

~~~text
∀(O : 𝒰) (merelyLiving, cancels, remains, adequate : O → Prop) . (∀(x : O) . merelyLiving(x) ⟶ cancels(x) ⟶ ¬remains(x)) ⟶ (∀(x : O) . adequate(x) ⟶ cancels(x) ∧ remains(x)) ⟶ (∃(x : O) . merelyLiving(x) ∧ cancels(x)) ⟶ (∃(x : O) . cancels(x) ∧ ¬remains(x)) ∧ (∀(x : O) . adequate(x) ⟶ ¬merelyLiving(x))
~~~

**范围**　第 176 段让生命形态也有自己的否定。remains 所指是在否定中保持这一独立性。这里比较的是两种自行否定，前者也有能动的一面。

## 各自做出向对方所要求的事

[自我意识 A，¶¶178–184，GW 9，109–110 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-178>)

> für ein Anderes an und für sich

自我意识要为另一个自我意识所承认。到第 182 段，双方各自做出向对方要求的事，都能看见对方也在做。第 184 段回指力的游戏，先前只对我们显出的活动，现在双方自己也看到了。

### 0814

推论　[`actionAskedOfTheOther`](../../PhilosophyLean/HegelSpiritRight.lean#L3671)

在承认的运动实现时，若每一方自己都做它要求对方做的事，又看见对方也做自己做的事，而这里的看见要求对方确实这样做了，那么就每一项这样的要求而言，双方都做了所要求的事，提出要求的一方也看见了对方这样做。

~~~text
∀(A, D : 𝒰) (enacted : A → A → Prop) (asks, sees : A → A → D → Prop) (does : A → D → Prop) . (∀(x, y : A) (d : D) . enacted(x,y) ⟶ asks(x,y,d) ⟶ does(x,d)) ⟶ (∀(x, y : A) (d : D) . enacted(x,y) ⟶ does(x,d) ⟶ sees(x,y,d)) ⟶ (∀(x, y : A) (d : D) . sees(x,y,d) ⟶ does(y,d)) ⟶ (∀(a, b : A) (d : D) . enacted(a,b) ⟶ asks(a,b,d) ⟶ does(a,d) ∧ does(b,d) ∧ sees(a,b,d))
~~~

**范围**　D 记所做的事的内容。两方的活动各归各自，内容同一。第 182 段用「每一方」逐句回指两者。第 184 段又说，先前在力的游戏中对我们才有的东西，在这里对两端自身也有了。

**相关校读证明**　[PhG.eachSeesTheOther](../companion/PhG.md#s7) · [PhG.whatEachDoesOnItself](../companion/PhG.md#s8)

## 双方的活动与各自所见

[自我意识 A，¶¶182–184，GW 9，110 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-182>)

> Jedes sieht das Andere dasselbe tun

每一方只在对方也做同一件事时才做成，各自又都看见对方这样做。第 184 段说，先前在力的游戏中对我们才有的东西，现在也为两端自身而有。

### 0821

推论　[`actingAndSeeing`](../../PhilosophyLean/HegelSpiritRight.lean#L342) · [C13](../../READINGS.md#c13)

在承认的运动中，若每一方都只在对方也做同一件事时才做成这件事，且各自在做时都看见对方也这样做，那么只要有一方做成了，双方就都做成了，各自也都看见了对方这样做。

~~~text
∀(A, D : 𝒰) (acts : A → D → Prop) (sees : A → A → D → Prop) (a, b : A) (d : D) . (acts(a, d) ⟶ acts(b, d)) ⟶ (acts(b, d) ⟶ acts(a, d)) ⟶ (acts(a, d) ⟶ sees(a, b, d)) ⟶ (acts(b, d) ⟶ sees(b, a, d)) ⟶ acts(a, d) ∨ acts(b, d) ⟶ acts(a, d) ∧ acts(b, d) ∧ sees(a, b, d) ∧ sees(b, a, d)
~~~

**范围**　第 182 段说所要发生的事只有通过双方才得以实现。acts 限于这里实现了的活动。d 记同一内容，两方各自的活动和所见分别记下。第 184 段还要说明各自怎样通过对方回到自己。

## 彼此相遇时各自的确定性

[自我意识 A，¶¶185–186，GW 9，110–111 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-186>)

> Gewißheit von sich noch keine Wahrheit

第 185 段预告承认者和被承认者将各居一端。第 186 段从两者最初怎样见到对方写起。双方各自确信自己，出现在对方眼前却还只是沉浸于生命中的独立形体。

### 0815

推论　[`certaintyBeforeTheTest`](../../PhilosophyLean/HegelSpiritRight.lean#L3711)

设双方各自确信自己，彼此却都还只以寻常对象的样子出现。若在这种直接相遇中各自还没有向对方显出纯粹的自为存在，而每一方的确定性取得真理又须对方向它这样显示自己，那么双方虽各自确信自己，各自的确定性却都还没有取得这种真理。

~~~text
∀(A : 𝒰) (certain : A → Prop) (appearsAsThing, showsIndependence, verified : A → A → Prop) (a, b : A) . certain(a) ⟶ certain(b) ⟶ appearsAsThing(a,b) ⟶ appearsAsThing(b,a) ⟶ (∀(x, y : A) . appearsAsThing(x,y) ⟶ ¬showsIndependence(x,y)) ⟶ (∀(x, y : A) . verified(x,y) ⟶ showsIndependence(y,x)) ⟶ (certain(a) ∧ ¬verified(a,b)) ∧ (certain(b) ∧ ¬verified(b,a))
~~~

**范围**　第 185 段先提示承认将显出不平等的一面。到第 186 段写最初相遇，双方还处在同样的情形。showsIndependence 的前项是作出显示的一方，后项是向谁显示。

## 死亡所取消的确证

[自我意识 A，¶¶187–189，GW 9，111–112 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-188>)

> Bewährung aber durch den Tod

双方拿生命作担保，要向彼此表明自己能超出直接的生命。真的死了，也就中断了借对方回到自己的活动。这场经验使意识看出，生命同纯粹的自我意识一样是它的本质环节。

### 0816

推论　[`deathEndsTheExchange`](../../PhilosophyLean/HegelSpiritRight.lean#L3723)

若争斗中死亡的一方不能存续，而各自经对方回到自身须双方都经受住这次否定继续存在，所求的承认又须有这种返回，那么任一方在争斗中死去，两方都不能再经对方回到自己，也都得不到这次考验所求的承认。

~~~text
∀(A : 𝒰) (falls, survives : A → Prop) (returnsThrough, achieved : A → A → Prop) (a, b : A) . (∀(x : A) . falls(x) ⟶ ¬survives(x)) ⟶ (∀(x, y : A) . returnsThrough(x,y) ⟶ survives(x) ∧ survives(y)) ⟶ (∀(x, y : A) . achieved(x,y) ⟶ returnsThrough(x,y)) ⟶ (falls(a) ∨ falls(b)) ⟶ ¬returnsThrough(a,b) ∧ ¬returnsThrough(b,a) ∧ ¬achieved(a,b) ∧ ¬achieved(b,a)
~~~

**范围**　第 188 段说双方不能再通过意识把自己交还给对方并从对方收回自身。这里把每一方向的返回都需两端存续作为前提。所考察的是这次争斗能否成就承认。

## 冒生命之险所得到的确定性

[自我意识 A，¶188，GW 9，112 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-188>)

> geben und empfangen sich nicht gegenseitig

双方都冒过生命的危险。这件事由死亡得到确定。紧接着黑格尔把参与争斗者写进来，他们已经不能再通过意识相互交还和收回自身。

### 0823

推论　[`certaintyInTheTrial`](../../PhilosophyLean/HegelSpiritRight.lean#L376) · [C15](../../READINGS.md#c15)

争斗以死亡告终。若死亡使双方曾冒生命之险、轻视自己和对方的生命成为确定的事，也使参战的各方都不能再通过意识从对方收回自己，而各方要在这次考验中获得上述确定性又都须有这样的返回，那么这件事虽已确定，参战的各方却都未能由此取得这份确定性。

~~~text
∀(P : 𝒰) (fought, receivesBack, certainFor : P → Prop) (death, riskEvident : Prop) . death ⟶ (death ⟶ riskEvident) ⟶ (∀(x : P) . fought(x) ⟶ death ⟶ ¬receivesBack(x)) ⟶ (∀(x : P) . fought(x) ⟶ certainFor(x) ⟶ receivesBack(x)) ⟶ riskEvident ∧ (∀(x : P) . fought(x) ⟶ ¬certainFor(x))
~~~

**范围**　第 188 段先说确定了什么，紧接着说这份确定性没有为参与争斗者而成立。把后文所说的相互交还和收回读成取得这份确定性的必要条件，是这里补出的推理。

## 主人、服役者与物的中介

[自我意识 A，¶¶190–193，GW 9，112–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-190>)

> Der Herr ist das für sich seiende Bewußtsein

主人借服役者与物发生关系，物的独立一面留给后者去加工，他自己得到享用。给他确证的意识又恰好被他当作不独立者，所得承认因而同主人要求的独立性不相称。

### 0817

推论　[`mediated_enjoyment`](../../PhilosophyLean/HegelSpiritRight.lean#L3766)

设主人享用某物，所享用的都经过服役者的加工，物在加工中对服役者仍有独立性。于是就此次享用，可以指出经他加工、为这次享用作中介而对他仍有独立性的物。

~~~text
∀(O : 𝒰) (enjoys, works, resists : O → Prop) (via : O → O → Prop) (o : O) . enjoys(o) ⟶ (∀(x : O) . enjoys(x) ⟶ (∃(y : O) . via(x, y) ∧ works(y))) ⟶ (∀(y : O) . works(y) ⟶ resists(y)) ⟶ (∃(y : O) . via(o, y) ∧ works(y) ∧ resists(y))
~~~

**范围**　第 190 段还说主人也通过物与服役者发生关系。此式只写通过服役者而及于物的这一重中介。via 连接物在享用和加工中的两个规定。

**相关校读证明**　[PhG.workAsMiddle](../companion/PhG.md#s9) · [PhG.workedObject](../companion/PhG.md#s10)

## 服役者对自己所做的事

[自我意识 A，¶191，GW 9，113 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-191>)

> zum eigentlichen Anerkennen fehlt das Moment

服役者把自己当作非本质的。主人对他所做的，他对自己也做了。主人由此得到承认。黑格尔在段末说明其中还欠缺的环节，分别写到主人对自己、服役者对主人。

### 0822

推论　[`acknowledgementInService`](../../PhilosophyLean/HegelSpiritRight.lean#L359) · [C14](../../READINGS.md#c14)

服役者加工物，又依附于一定的定在。若他在这两方面扬弃了自己的自为存在，主人由此得到承认，而主人也对他这样做，那么在主人对自己、服役者对主人这两项做法没有一同具备时，只要真正的承认要求前者把对服役者的做法用于自己、后者把对自己的做法用于主人，主人就得到了承认，服役者也扬弃了自己的自为存在，真正的承认却尚未实现。

~~~text
∀(A : 𝒰) (setsAside : A → A → Prop) (lord, servant : A) (works, bound, acknowledged, full : Prop) . works ⟶ bound ⟶ (works ⟶ bound ⟶ setsAside(servant, servant)) ⟶ (setsAside(servant, servant) ⟶ acknowledged) ⟶ setsAside(lord, servant) ⟶ ¬(setsAside(lord, lord) ∧ setsAside(servant, lord)) ⟶ (full ⟶ (setsAside(lord, servant) ⟶ setsAside(lord, lord)) ∧ (setsAside(servant, servant) ⟶ setsAside(servant, lord))) ⟶ acknowledged ∧ setsAside(servant, servant) ∧ ¬full
~~~

**范围**　setsAside 的第一项是行动者，第二项指明谁的自为存在被扬弃。acknowledged 专指第 191 段开头对主人而言的被承认。段末说一个环节欠缺，式中把该环节的两个分句合起来否定。

## 主人所得确证的来源

[自我意识 A，¶192，GW 9，114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-192>)

> Das unwesentliche Bewußtsein

主人对自己的确信得到了客观形态。黑格尔回看那使它取得客观形态的意识及其活动，主人自己恰把这个意识看作不独立的。

### 0818

推论　[`dependent_confirmation`](../../PhilosophyLean/HegelSpiritRight.lean#L3776)

在这段主奴关系内，若主人确实得到确证，而作出这份确证的意识都不独立，则确有不独立的意识给他确证，这份确证没有来自独立的意识。

~~~text
∀(A : 𝒰) (confirms, independent : A → Prop) . (∃(s : A) . confirms(s)) ⟶ (∀(s : A) . confirms(s) ⟶ ¬independent(s)) ⟶ (∃(s : A) . confirms(s) ∧ ¬independent(s)) ∧ ¬(∃(s : A) . confirms(s) ∧ independent(s))
~~~

**范围**　量词只及第 192 段所述关系中的确证。给出这种确证的意识如何成了不独立的意识，要回看争斗和服役的过程。

## 物对劳动者的独立性与形式的持存

[自我意识 A，¶¶190、195–196，GW 9，112–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-195>)

> gehemmte Begierde, aufgehaltenes Verschwinden

服役者加工的物对他仍有独立性。主人因此能把加工留给他，自己获得享用。黑格尔转过来写服役者，这时正因为物仍独立，他对物的否定才能作为物的形式留在眼前。赋形也取消原先同他相对的形状。

### 0819

推论　[`labourHoldsBackDisappearance`](../../PhilosophyLean/HegelSpiritRight.lean#L3785)

设劳动者确有加工的物。他否定自己加工的物，物对他却仍有独立性。若这种否定在物仍独立时赋予它形式，物的独立性又使所赋形式得以留存，就有同一件物，受劳动者加工和否定，对他仍独立，承受并保有他赋予的形式。

~~~text
∀(A, O, F : 𝒰) (works, negates, stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O → F → Prop) (a : A) . (∃(o : O) . works(a,o)) ⟶ (∀(o : O) . works(a,o) ⟶ negates(a,o) ∧ stands(a,o)) ⟶ (∀(o : O) . negates(a,o) ⟶ stands(a,o) ⟶ (∃(f : F) . gives(a,o,f))) ⟶ (∀(o : O) (f : F) . stands(a,o) ⟶ gives(a,o,f) ⟶ lasts(o,f)) ⟶ (∃(o : O) (f : F) . works(a,o) ∧ negates(a,o) ∧ stands(a,o) ∧ gives(a,o,f) ∧ lasts(o,f))
~~~

**范围**　第 190 段说主人把物独立的一面留给服役者。第 195 段恰以这一面说明否定何以在对象中持存。第 824 项再写劳动者怎样在形式中认出自己的活动。

**相关校读证明**　[PhG.formAndRemoval](../companion/PhG.md#s18)

### 0820

推论　[`fear_service_formation_are_jointly_required`](../../PhilosophyLean/HegelSpiritRight.lean#L3800)

设在自己的活动中重新找到自己，需要为整个存在而恐惧，需要这种震动贯彻到现实生活，还需要自身的活动向自己显现。若贯彻到生活需要服役，活动显现需要赋形，则这种反思需要恐惧、服役和赋形。

~~~text
∀(reflection, fear, service, forming, lived, visible : Prop) . (reflection ⟶ fear) ⟶ (reflection ⟶ lived) ⟶ (reflection ⟶ visible) ⟶ (lived ⟶ service) ⟶ (visible ⟶ forming) ⟶ reflection ⟶ fear ∧ service ∧ forming
~~~

**范围**　第 196 段明说必要。此处把服役和赋形各自的作用列成条件，未给出充分性。

**相关校读证明**　[PhG.discipline](../companion/PhG.md#s17)

## 在作品中认出自己的形式

[自我意识 A 末，¶¶194–196，GW 9，114–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-196>)

> Ohne die Zucht des Dienstes

成形的物使劳动者能在自身以外认出自己的活动。若恐惧只震动一部分存在，黑格尔说，这种本领仍只支配某些东西。下文分别检验认出形式和本领所及的范围。

### 0824

推论　[`labour_preserves_form`](../../PhilosophyLean/HegelSpiritRight.lean#L386)

设劳动者赋予物以形式 x，由他赋予的形式能保存下来，而他能在这样保存下来的形式中认出自己的活动。则有一个形式，既由他赋予，又持续存在，并且为他认作自己的活动。

~~~text
∀(X, A : 𝒰) (gives : A → X → Prop) (remains : X → Prop) (own : A → X → Prop) (a : A) (x : X) . gives(a, x) ⟶ (∀(y : X) . gives(a, y) ⟶ remains(y)) ⟶ (∀(y : X) . gives(a, y) ⟶ remains(y) ⟶ own(a, y)) ⟶ (∃(y : X) . gives(a, y) ∧ remains(y) ∧ own(a, y))
~~~

**范围**　量词所指是这里劳动给予物的形式。能在成形的物中认出自己已作前提。第 196 段还写到，赋形也取消了原来同自己相对的形状。

### 0825

推论　[`skill_over_some_is_not_universal`](../../PhilosophyLean/HegelSpiritRight.lean#L4719)

若确有 a 能够驾驭的东西，也有 a 不能驾驭的东西，就可找出相异的两项，一项能驾驭，一项不能，因而这本领未及全部。

~~~text
∀(A, O : 𝒰) (masters : A → O → Prop) (a : A) . (∃(o : O) . masters(a, o)) ⟶ (∃(o : O) . ¬masters(a, o)) ⟶ (∃(x, y : O) . masters(a, x) ∧ ¬masters(a, y) ∧ x ≠ y) ∧ ¬(∀(o : O) . masters(a, o))
~~~

**范围**　第 196 段末所说的技能有其所能，也有其所限。用对象范围表示这层限制。

### 0826

推论　[`partial_fear`](../../PhilosophyLean/HegelSpiritRight.lean#L4728)

设为整个存在而恐惧时，意识中一切原先固定的规定都动摇。若 a 有些固定的规定已动摇，有些仍未动摇，则 a 确有固定的规定动摇了，恐惧尚未触及他的整个存在。

~~~text
∀(A, D : 𝒰) (fixed, shaken : A → D → Prop) (a : A) (whole : A → Prop) . (∀(p : A) . whole(p) ⟶ (∀(d : D) . fixed(p, d) ⟶ shaken(p, d))) ⟶ (∃(d : D) . fixed(a, d) ∧ shaken(a, d)) ⟶ (∃(d : D) . fixed(a, d) ∧ ¬shaken(a, d)) ⟶ (∃(d : D) . fixed(a, d) ∧ shaken(a, d)) ∧ ¬whole(a)
~~~

**范围**　第 194 段说为整个存在而恐惧。全称量词管的是意识中原先固定的规定。第 196 段说，尚有未动摇之处便仍依附于特定存在。

## 从成形的物到思维中的自由

[自我意识 B，¶¶197–201，GW 9，116–119 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-197>)

> Dem selbständigen Selbstbewußtsein

服役的意识在物中见到自己赋予的形式，在主人身上见到作为意识的自为存在。在概念里，把握对象的思想又是我自己的活动。斯多亚主义由此说人在王座上和锁链中都能自由。要说出何者真实、何者善，到了第 200 段还须看思维对内容能作出哪些规定。

### 0827

推论　[`form_for_us`](../../PhilosophyLean/HegelSpiritRight.lean#L4739)

设形式见于成形的物，自为存在见于主人。若形式和自为存在是同一的，便有同一内容两处都能见到，对这两者应用任一谓词也会得到同样的真值。

~~~text
∀(C : 𝒰) (form, self : C) (inThing, inLord : C → Prop) . inThing(form) ⟶ inLord(self) ⟶ form = self ⟶ (∃(c : C) . inThing(c) ∧ inLord(c)) ∧ (∀(description : C → Prop) . description(form) ↔ description(self))
~~~

**范围**　同一是第 197 段「对我们或自在地」给出的前提。形式化采用相等代换。服役意识此时仍把两者分开。

### 0828

推论　[`atHomeInTheConcept`](../../PhilosophyLean/HegelSpiritRight.lean#L4750)

若思维一个对象时把握它的确定内容，所把握的概念又直接就是自己的概念，因而在对象中仍与自己同在，且这样思维就是自由的，那么每当这样思维时，意识都是自由的，并有同一个确定内容，既是对象的内容，又被把握且直接被意识为自己的。

~~~text
∀(A, O, C : 𝒰) (thinks, atHome, freeIn : A → O → Prop) (content : O → C → Prop) (grasps, immediatelyOwn : A → C → Prop) . (∀(a : A) (o : O) . thinks(a,o) ⟶ (∃(c : C) . content(o,c) ∧ grasps(a,c))) ⟶ (∀(a : A) (c : C) . grasps(a,c) ⟶ immediatelyOwn(a,c)) ⟶ (∀(a : A) (o : O) (c : C) . content(o,c) ⟶ immediatelyOwn(a,c) ⟶ atHome(a,o)) ⟶ (∀(a : A) (o : O) . thinks(a,o) ⟶ atHome(a,o) ⟶ freeIn(a,o)) ⟶ (∀(a : A) (o : O) . thinks(a,o) ⟶ freeIn(a,o) ∧ (∃(c : C) . content(o,c) ∧ grasps(a,c) ∧ immediatelyOwn(a,c)))
~~~

**范围**　第 197 段的「我的概念」有直接性。若是表象，意识还须另行想起这是自己的表象。这里以概念活动中仍与自己同在为自由的根据。

### 0829

推论　[`stoic_freedom`](../../PhilosophyLean/HegelSpiritRight.lean#L394)

设 a 身在服役的依附处境，b 不在此处境，二者都在思维中行使自由。于是思维中的自由在这两种处境中都有，仅从它的行使推不出处境上已经脱离依附。

~~~text
∀(A : 𝒰) (thinking, dependent : A → Prop) (a, b : A) . dependent(a) ⟶ ¬dependent(b) ⟶ thinking(a) ⟶ thinking(b) ⟶ (∃(x : A) . thinking(x) ∧ dependent(x)) ∧ (∃(x : A) . thinking(x) ∧ ¬dependent(x)) ∧ ¬(∀(x : A) . thinking(x) ⟶ ¬dependent(x))
~~~

**范围**　第 199 段说「在王座上如同在锁链中」。dependent 只记后者的依附处境，thinking 取这里退回思想的自由活动之义。

## 斯多亚主义论行动的善和思想的真

[自我意识 B，¶¶200–201，GW 9，118–119 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-200>)

> Kriterium der Wahrheit überhaupt

把内容纳入思想，内容便不再以异己存在的面目出现。到要说明某一思想的具体内容，思维却还得接受给定的规定。黑格尔由此说明，拿思维同自身的一致回答何者为真、何者为善，斯多亚主义会遇到困难。

### 0830

推论　[`contentForActionAndThought`](../../PhilosophyLean/HegelSpiritRight.lean#L4766)

若要单凭思维指导行动，须从思维自身得出善的内容，要把握活的世界为思想体系，须从思维自身得出真的内容，而这里涉及的善或真的内容都从外部得到，其规定性又都未从思维自身产生，那么单凭这种抽象思维，两项要求都无法满足。

~~~text
∀(C : 𝒰) (suppliedByThought, givenFromOutside, good, trueContent : C → Prop) (guidesAction, graspsWorld : Prop) . (guidesAction ⟶ (∃(c : C) . good(c) ∧ suppliedByThought(c))) ⟶ (graspsWorld ⟶ (∃(c : C) . trueContent(c) ∧ suppliedByThought(c))) ⟶ (∀(c : C) . good(c) ∨ trueContent(c) ⟶ givenFromOutside(c)) ⟶ (∀(c : C) . givenFromOutside(c) ⟶ ¬suppliedByThought(c)) ⟶ ¬guidesAction ∧ ¬graspsWorld
~~~

**范围**　第 200 段先分别列出行动者和思维者的要求。说抽象思维的内容是给定的，指它脱离事物的多样性以后，自身只有思维的形式。结论限于用这个形式单独回答何者为善、何者为真。

### 0831

推论　[`determinacyOfTheGivenConcept`](../../PhilosophyLean/HegelSpiritRight.lean#L4785)

设这里涉及的善与真的内容都已纳入思维。内容一经思维就不再作为异己存在同意识相对，概念却总有规定性，且规定性仍是给定的。若规定性从外面取得，内容便不能单由思维产生。按第 830 项对行动和思想的要求，所思内容虽已失去异己存在的地位，却仍带有给定的规定，单凭抽象思维仍不能指导行动、把握活的世界。

~~~text
∀(C, D : 𝒰) (thought, alienBeing, good, trueContent, suppliedByThought : C → Prop) (determinedBy : C → D → Prop) (given : D → Prop) (guidesAction, graspsWorld : Prop) . (∀(c : C) . good(c) ∨ trueContent(c) ⟶ thought(c)) ⟶ (∀(c : C) . thought(c) ⟶ ¬alienBeing(c)) ⟶ (∀(c : C) . thought(c) ⟶ (∃(d : D) . determinedBy(c,d))) ⟶ (∀(c : C) (d : D) . thought(c) ⟶ determinedBy(c,d) ⟶ given(d)) ⟶ (∀(c : C) (d : D) . determinedBy(c,d) ⟶ given(d) ⟶ ¬suppliedByThought(c)) ⟶ (guidesAction ⟶ (∃(c : C) . good(c) ∧ suppliedByThought(c))) ⟶ (graspsWorld ⟶ (∃(c : C) . trueContent(c) ∧ suppliedByThought(c))) ⟶ (∀(c : C) . thought(c) ⟶ ¬alienBeing(c) ∧ (∃(d : D) . determinedBy(c,d) ∧ given(d))) ∧ ¬guidesAction ∧ ¬graspsWorld
~~~

**范围**　第 200 段先说在思维中消除内容作为异己存在的地位，再把异己性归到概念本身所带的规定性上。C 记所思内容，D 记规定性。这里从给定的规定性说明第 830 项中内容的来历。第 201 段据此说否定他在尚未完成。

## 怀疑者对自己的知觉和确信所作的否定

[自我意识 B，¶¶202–204，GW 9，119–120 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-204>)

> sein eigenes Verhalten zu ihm

怀疑者亲自使那些自称实在的东西消失。它也否定自己的知觉，否定自己为保住所信为真之物而作的诡辩。怀疑者由这样的活动亲自取得了自由的确信。

### 0832

推论　[`negatingHowTheObjectCounts`](../../PhilosophyLean/HegelSpiritRight.lean#L4810)

若怀疑者所否定的每个对象都有一种由他自己使之算作实在的方式，而怀疑的否定也及于使这个对象有效的方式，那么就每个这样的对象，都有怀疑者自己对待它的一种方式也被他否定。

~~~text
∀(A, O, R : 𝒰) (questions : A → O → Prop) (takesAsReal : A → O → R → Prop) (setsAside : A → R → Prop) (a : A) . (∀(o : O) . questions(a,o) ⟶ (∃(r : R) . takesAsReal(a,o,r))) ⟶ (∀(o : O) (r : R) . questions(a,o) ⟶ takesAsReal(a,o,r) ⟶ setsAside(a,r)) ⟶ (∀(o : O) . questions(a,o) ⟶ (∃(r : R) . takesAsReal(a,o,r) ∧ setsAside(a,r)))
~~~

**范围**　第 204 段列出自己的知觉和对行将失去的真理的固守。takesAsReal 将主体、对象和使对象算作实在的活动连在一起。取曾以这种方式对待它的对象来考察。

## 怀疑意识在自己的言行中往复

[自我意识 B，¶¶204–206，GW 9，119–121 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-205>)

> das Aussprechen ist

怀疑者说出绝对的消逝，这句发言本身却存在。它说看和听虚妄，自己还在看、在听。它在否定一切固定规定中自觉自由，恰在这种否定中又不断和偶然的个别事物打交道。黑格尔还写到它怎样应答别人的话。

### 0833

推论　[`speakingAndSeeing`](../../PhilosophyLean/HegelSpiritRight.lean#L4822)

设怀疑者说出绝对的消逝，说出这话是他自己的活动，凡他做的事都确实发生。他又把看和听都说成虚妄，自己却在看也在听。由此可见，说出绝对消逝这件事本身就发生了。就看和听分别说来，他都亲自在做那件被他说成虚妄的事。

~~~text
∀(A, E, K : 𝒰) (proclaimsVanishing : A → E → Prop) (declaresNull : A → K → Prop) (engages : A → K → Prop) (does : A → E → Prop) (occurs : E → Prop) (a : A) (seeing, hearing : K) . (∃(e : E) . proclaimsVanishing(a,e)) ⟶ (∀(e : E) . proclaimsVanishing(a,e) ⟶ does(a,e)) ⟶ (∀(e : E) . does(a,e) ⟶ occurs(e)) ⟶ (declaresNull(a,seeing) ∧ declaresNull(a,hearing)) ⟶ (engages(a,seeing) ∧ engages(a,hearing)) ⟶ (∃(e : E) . proclaimsVanishing(a,e) ∧ does(a,e) ∧ occurs(e)) ∧ (∀(k : K) . k = seeing ∨ k = hearing ⟶ declaresNull(a,k) ∧ engages(a,k))
~~~

**范围**　第 205 段从「说出这件事存在」接着举出看和听。occurs 说发言这件事发生，declaresNull 说怀疑者如何评断所说到的活动。两句的主语都是这个正在活动的意识。

### 0834

推论　[`tranquillityInNegation`](../../PhilosophyLean/HegelSpiritRight.lean#L4842)

若怀疑者得以维持自由的确信，是由于他在否定某种偶然的个别规定，而否定某个规定本身就得同它打交道，那么在这种确信中就能指出一项偶然规定，怀疑者正以否定它的活动同它打交道。

~~~text
∀(A, D : 𝒰) (assured : A → Prop) (negates, occupiedWith : A → D → Prop) (contingent : D → Prop) . (∀(a : A) . assured(a) ⟶ (∃(d : D) . contingent(d) ∧ negates(a,d))) ⟶ (∀(a : A) (d : D) . negates(a,d) ⟶ occupiedWith(a,d)) ⟶ (∀(a : A) . assured(a) ⟶ (∃(d : D) . contingent(d) ∧ negates(a,d) ∧ occupiedWith(a,d)))
~~~

**范围**　第 205 段的安静是思维自己的安静。黑格尔说明，由此又会落回偶然性，因为活动着的否定性所周旋的总是个别的东西。

### 0835

推论　[`answeringWhatWasJustSaid`](../../PhilosophyLean/HegelSpiritRight.lean#L4854)

有人向怀疑者指出相等。设他听到这样的话便指出不相等，他用以作答的那句不相等又被人摆到他面前，遇到这样的质问他便指出相等。这样就有先后两次回答，头一次指出不相等，第二次恰好针对自己刚才说出的那句不相等又指出相等。

~~~text
∀(U : 𝒰) (equalClaim, unequalClaim, putToSceptic : U → Prop) (answer : U → U → Prop) (u : U) . equalClaim(u) ⟶ putToSceptic(u) ⟶ (∀(x : U) . equalClaim(x) ⟶ putToSceptic(x) ⟶ (∃(y : U) . answer(y,x) ∧ unequalClaim(y))) ⟶ (∀(y : U) . answer(y,u) ⟶ unequalClaim(y) ⟶ putToSceptic(y)) ⟶ (∀(y : U) . unequalClaim(y) ⟶ putToSceptic(y) ⟶ (∃(z : U) . answer(z,y) ∧ equalClaim(z))) ⟶ (∃(v, w : U) . answer(v,u) ∧ unequalClaim(v) ∧ putToSceptic(v) ∧ answer(w,v) ∧ equalClaim(w))
~~~

**范围**　第 205 段用「它刚才说出的」连接两次答话。answer 的前项是回答，后项是对方拿来质问的话。把头一次回答再摆到他面前，才有第二次回答。

### 0836

推论　[`whatMovesTheSceptic`](../../PhilosophyLean/HegelSpiritRight.lean#L404)

若怀疑者所说的某个虚妄的伦理规定恰在支配他的一项行动，而言行相合要求不把自己奉行的规定宣布为虚妄，那么他在这里言行不合。

~~~text
∀(A, D, E : 𝒰) (denies : A → D → Prop) (acts : A → E → Prop) (moves : D → E → Prop) (inAccord : A → Prop) (a : A) . (∃(e : E) (d : D) . acts(a,e) ∧ moves(d,e) ∧ denies(a,d)) ⟶ (∀(x : A) (e : E) (d : D) . inAccord(x) ⟶ acts(x,e) ⟶ moves(d,e) ⟶ ¬denies(x,d)) ⟶ ¬inAccord(a)
~~~

**范围**　第 205 段写怀疑者自己把宣布为虚妄的伦理规定当作行动的力量。第二项前提说明这里怎样从这种实践关系读出言行相抵。同一项规定既是他说到的，也是他自己奉行的。

## 不幸意识向不变者上升

[自我意识 B，¶¶206–209，GW 9，121–123 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-209>)

> ein Kampf gegen einen Feind

在怀疑意识那里轮番出现的两种意识，如今在一个意识里彼此对立。它把自己看作变易而无关本质的个别者，把本质安置在不变者一边。想要超出这种个别性，向不变者上升的却仍是它自己。

### 0837

推论　[`individualityInTheAscent`](../../PhilosophyLean/HegelSpiritRight.lean#L4871)

若这个意识向不变者上升时仍意识到自己，此时它所意识到的自己又正是同不变者相对的个别者，且不变者在这里正是经这样的上升向它呈现，那么只要确有这种呈现，就有一次不变者与它自己的个别性一道呈现，没有一次不变者呈现而个别性消失。

~~~text
∀(A, E : 𝒰) (rises, consciousOfSelf : A → E → Prop) (presentTo, asIndividual : A → E → Prop) (a : A) . (∀(e : E) . rises(a,e) ⟶ consciousOfSelf(a,e)) ⟶ (∀(e : E) . rises(a,e) ⟶ consciousOfSelf(a,e) ⟶ asIndividual(a,e)) ⟶ (∀(e : E) . presentTo(a,e) ⟶ rises(a,e)) ⟶ (∃(e : E) . presentTo(a,e)) ⟶ (∃(e : E) . presentTo(a,e) ∧ asIndividual(a,e)) ∧ ¬(∃(e : E) . presentTo(a,e) ∧ ¬asIndividual(a,e))
~~~

**范围**　第 209 段把「胜利倒是失败」落在上升的活动上。E 只取这里的不幸意识在上升中的经验。presentTo 记不变者向它呈现，asIndividual 记它意识到自己是这个个别者。

## 个别性在不变者身上出现

[自我意识 B，¶¶210–212，GW 9，123–124 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-210>)

> Gestalt des Unwandelbaren

第 210 段列出三种关系。个别者最初同不变者相对，继而在不变者身上也见到个别形象，最后才在其中认出自己。黑格尔接着细写第二种关系，那个形象一旦作为感性现实出现，便有了时间和空间上的距离。

### 0838

推论　[`thisIndividualInTheUnchangeable`](../../PhilosophyLean/HegelSpiritRight.lean#L4887)

设在一种经验中，不变者身上已有个别性呈现，所见还不是寻求者自己的个别性。在另一种经验中，寻求者已在不变者中找到自己。若找到自己便在其中见到自己的个别性并意识到和解，那么前一种经验中出现的是另一个个别者，寻求者还没有在那里找到自己。两种经验有别，后一种才具有这里所说的自我发现与和解意识。

~~~text
∀(A, E : 𝒰) (appearsIn : E → A → Prop) (findsSelf, reconciled : A → E → Prop) (a : A) (u, v : E) . (∃(b : A) . appearsIn(u,b)) ⟶ ¬appearsIn(u,a) ⟶ findsSelf(a,v) ⟶ (∀(x : A) (e : E) . findsSelf(x,e) ⟶ appearsIn(e,x) ∧ reconciled(x,e)) ⟶ (∃(b : A) . b ≠ a ∧ appearsIn(u,b)) ∧ ¬findsSelf(a,u) ∧ u ≠ v ∧ appearsIn(v,a) ∧ reconciled(a,v)
~~~

**范围**　第 210 段分说三种关系，取其中后两种。把第二种的「像它自己一样」读作仍是另一个个别者，依据第 211 段「自己成为个别者而同另一个个别者相对」。各项都记分裂的意识如何经验不变者。

**相关校读证明**　[PhG.feelingOnReturn](../companion/PhG.md#s11)

### 0839

推论　[`distanceOfTheSensibleIndividual`](../../PhilosophyLean/HegelSpiritRight.lean#L4915)

设这里所寻的感性个别者曾在早先某时出现，那时就在远方。若曾经出现的这位个别者如今已消逝，原先的距离也一直保持到现在，而在此要求不在远处，当下呈现要求尚未消逝，那么同一位个别者确曾出现，如今已经消逝且仍在远方，于此地找不到，于此刻也已无从把握。

~~~text
∀(O, T : 𝒰) (sensible : O → Prop) (appeared, vanished, remote, presentHere, presentNow : O → T → Prop) (before : T → T → Prop) (now : T) . (∀(x : O) . sensible(x) ⟶ (∃(t : T) . before(t,now) ∧ appeared(x,t) ∧ remote(x,t))) ⟶ (∀(x : O) (t : T) . sensible(x) ⟶ before(t,now) ⟶ appeared(x,t) ⟶ vanished(x,now)) ⟶ (∀(x : O) (t : T) . sensible(x) ⟶ before(t,now) ⟶ remote(x,t) ⟶ remote(x,now)) ⟶ (∀(x : O) . presentHere(x,now) ⟶ ¬remote(x,now)) ⟶ (∀(x : O) . presentNow(x,now) ⟶ ¬vanished(x,now)) ⟶ (∀(x : O) . sensible(x) ⟶ (∃(t : T) . before(t,now) ∧ appeared(x,t)) ∧ vanished(x,now) ∧ remote(x,now) ∧ ¬presentHere(x,now) ∧ ¬presentNow(x,now))
~~~

**范围**　第 212 段末分别说它在时间中消逝，在空间中曾经遥远且一直遥远。这里限于意识想要亲自把握的不变者的感性形象。时间上的消逝与空间上的距离各自都有原文依据。

## 生命的坟墓

[自我意识 B，¶¶215–218，GW 9，124–127 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-217>)

> das Grab seines Lebens

虔敬的渴望要把握作为个别者的不变者。若寻求的是感性确定性里的这个个别者，来到眼前的只能是他生命的坟墓。连坟墓也不能为意识长久保有。经历这番丧失，意识才放弃循此寻找已消逝的个别者。

### 0840

推论　[`relinquishingTheGrave`](../../PhilosophyLean/HegelSpiritRight.lean#L6391)

设生命的坟墓确实在场，坟墓本身又是感性的现实，这种现实不能让意识长久占有。若经历坟墓虽在却不能长久占有的落空，使意识放弃按这种方式寻找和执守个别者，这次放弃使它有能力找到作为普遍者的个别性，那么坟墓虽能呈现却无法长久占有，意识也由放弃这种追寻而获得了这种能力。

~~~text
∀(O : 𝒰) (present, sensible, lasting : O → Prop) (grave : O) (relinquishes, canFindUniversal : Prop) . present(grave) ⟶ sensible(grave) ⟶ (∀(x : O) . sensible(x) ⟶ ¬lasting(x)) ⟶ (present(grave) ⟶ ¬lasting(grave) ⟶ relinquishes) ⟶ (relinquishes ⟶ canFindUniversal) ⟶ (present(grave) ∧ ¬lasting(grave)) ∧ relinquishes ∧ canFindUniversal
~~~

**范围**　第 217 段的 relinquishes 包括放弃寻求现实的那个个别者和放弃执守已经消逝的他。把「这样它才有能力」读作这次经验使它获得了能力，所说到的止于能找到。

## 劳动中所受的两项赐予

[自我意识 B，¶¶218–221，GW 9，126–128 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-220>)

> die Fähigkeiten und Kräfte, eine fremde Gabe

在不幸意识看来，眼前现实也是不变者的形态。它能改变现实、享用劳动所得，须由不变者先把这现实让给它。动手改变的是它自己，用来工作的能力和力量又是不变者交给它使用的。

### 0841

推论　[`powersAndWorldAsGifts`](../../PhilosophyLean/HegelSpiritRight.lean#L6405)

若个别意识能改变某物，须不变者把这物交给它，而改变这物又用到一种力量，所用的力量在它看来也都是赐予的，那么每当它改变一物，便既有不变者交给它的这件物，又有一种由不变者赐予而实际用于改变这件物的力量。

~~~text
∀(A, O, K : 𝒰) (changes : A → O → Prop) (uses : A → O → K → Prop) (relinquished : O → Prop) (granted : A → K → Prop) (a : A) . (∀(x : O) . changes(a,x) ⟶ relinquished(x)) ⟶ (∀(x : O) . changes(a,x) ⟶ (∃(k : K) . uses(a,x,k))) ⟶ (∀(x : O) (k : K) . uses(a,x,k) ⟶ granted(a,k)) ⟶ (∀(x : O) . changes(a,x) ⟶ relinquished(x) ∧ (∃(k : K) . uses(a,x,k) ∧ granted(a,k)))
~~~

**范围**　第 219 段说世界也有神圣的一面。第 220 段把改变归给个别意识，把能力和力量归给不变者。两项赐予都按这个意识的理解来写。

## 对付身体活动时同不变者的联系

[自我意识 B，¶¶224–226，GW 9，129 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-225>)

> Gegenstand des ernstlichen Bemühens

意识在身体活动中察觉到自己就是这个现实的个别者。它一心想摆脱这样的自己，反复盯着要克服的事，倒使这些事对自己变得最要紧。下一段把这种努力同它对不变者的思想联系起来。

### 0842

推论　[`absorbedInCombatingItself`](../../PhilosophyLean/HegelSpiritRight.lean#L6419)

不幸意识在某种身体活动中看到它要克服的那个个别的自己，因而竭力对付这项活动。设这种努力把心思钉在所要对付的事上，又须经由对不变者的思想才能进行。若这样牵住它心思的事便变得要紧，而想到不变者也就同它发生了关系，那么在对付同一项身体活动的努力中，这项活动占住了意识的心思，成了要紧的事，意识也同不变者发生了关系。

~~~text
∀(F : 𝒰) (bodily, seesEnemy, combats, dwellsOn, important, thinksOfUnchangeable, related : F → Prop) . (∃(f : F) . bodily(f) ∧ seesEnemy(f)) ⟶ (∀(f : F) . bodily(f) ⟶ seesEnemy(f) ⟶ combats(f)) ⟶ (∀(f : F) . combats(f) ⟶ dwellsOn(f) ∧ thinksOfUnchangeable(f)) ⟶ (∀(f : F) . dwellsOn(f) ⟶ important(f)) ⟶ (∀(f : F) . thinksOfUnchangeable(f) ⟶ related(f)) ⟶ (∃(f : F) . bodily(f) ∧ combats(f) ∧ dwellsOn(f) ∧ important(f) ∧ related(f))
~~~

**范围**　第 225 段说「敌人」在身体活动中现身。第 226 段说企图直接消灭自己现实存在的努力以不变者的思想为中介。related 记意识在这次努力中与不变者的联系，黑格尔把这联系称作自在地积极的。

## 从交出决定到实际牺牲

[自我意识 B，¶¶228–229，GW 9，130 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-228>)

> die Frucht seiner Arbeit und der Genuß

听从中介者的决定，改变了行动中属于意愿的一面。劳动所得和享用却还留在自己手里。黑格尔接着列出让出一部分所得、禁食苦行，也列出积极去做自己不理解的事。

### 0843

推论　[`renouncingMoreThanDecision`](../../PhilosophyLean/HegelSpiritRight.lean#L6435)

设听从别人的决定便交出了自己的决定，保留全部所得就还没有让出财物。若要证实已放弃自己，必须实际作出牺牲，其中包括交出决定、让出财物、放弃享用和从事自己不理解的事，那么只要劳动所得仍全数保留，听命行事虽已交出决定，却还没有证实放弃了自己。凡已证实的放弃，四个环节都在其中。

~~~text
∀(E : 𝒰) (obeys, yieldsDecision, keepsFruit, yieldsPossession, forgoesEnjoyment, unfamiliarWork, complete, relinquished : E → Prop) . (∀(e : E) . obeys(e) ⟶ yieldsDecision(e)) ⟶ (∀(e : E) . keepsFruit(e) ⟶ ¬yieldsPossession(e)) ⟶ (∀(e : E) . complete(e) ⟶ yieldsDecision(e) ∧ yieldsPossession(e) ∧ forgoesEnjoyment(e) ∧ unfamiliarWork(e)) ⟶ (∀(e : E) . relinquished(e) ⟶ complete(e)) ⟶ (∀(e : E) . obeys(e) ⟶ keepsFruit(e) ⟶ yieldsDecision(e) ∧ ¬relinquished(e)) ∧ (∀(e : E) . relinquished(e) ⟶ yieldsDecision(e) ∧ yieldsPossession(e) ∧ forgoesEnjoyment(e) ∧ unfamiliarWork(e))
~~~

**范围**　第 228 段说从所得中让出一些，并提到禁食。keepsFruit 指依然全数保留。第 229 段还列出从事自己不懂的事这个积极环节。这里取四项必要条件，relinquished 专指已经得到证实的放弃。

## 理性开头回看的中项

[自我意识 B 末至理性，¶¶227、230–231，GW 9，129–132 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-231>)

> die beide unmittelbar wissende und sie beziehende Einheit

在不幸意识看来，两端要靠第三者才能相接。理性开头回看这段经过。那个向不变者说明个别意识已放弃自己、又向个别意识传达和解的中项，自己知道两端，也使两端相互联系。

### 0844

推论　[`whatTheMiddleSaysToEach`](../../PhilosophyLean/HegelSpiritRight.lean#L6450)

若两端有一个中项相接，中项向不变者说出个别意识已放弃自己，向个别意识说出不变者已与它和解，并直接知道它所面对的每一端，那么有同一中项，把两端联系起来，分别向两端说出这两件事，也直接知道两端。

~~~text
∀(A, C : 𝒰) (speaksTo : A → A → C → Prop) (knows : A → A → Prop) (mediates : A → A → A → Prop) (i, u : A) (renunciation, reconciliation : C) . (∃(m : A) . mediates(m,i,u)) ⟶ (∀(m : A) . mediates(m,i,u) ⟶ speaksTo(m,u,renunciation) ∧ speaksTo(m,i,reconciliation)) ⟶ (∀(m, a : A) (c : C) . mediates(m,i,u) ⟶ speaksTo(m,a,c) ⟶ knows(m,a)) ⟶ (∃(m : A) . mediates(m,i,u) ∧ speaksTo(m,u,renunciation) ∧ speaksTo(m,i,reconciliation) ∧ knows(m,i) ∧ knows(m,u))
~~~

**范围**　第 227 段说中项在这一方那里替另一方服务。第 231 段在理性开头写明向各方说出的内容，并把直接知道两端而使它们发生关系的统一置于中项。knows 的后项是它所知道的那一端。

## 以直接的自我意识为根据

[理性 ¶¶233–234，GW 9，133–134 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-234>)

> Mit gleichem Rechte

理性把「我是一切实在」当作已经到手的确信。黑格尔让它回头看自己成为理性的经过。开头那种只知对象的意识也曾同样直接地确信，对象在它之外。

### 0845

推论　[`immediacyOfTheTwoAssurances`](../../PhilosophyLean/HegelSpiritRight.lean#L6466)

「我的对象和本质是我」同「另一个东西是我的对象和本质」是两份有别的直接确信。若直接性足以给确信提供根据，那么这两份确信就都有了根据，不能只许第一份有这样的根据。

~~~text
∀(C : 𝒰) (immediate, warranted : C → Prop) (i, other : C) . i ≠ other ⟶ immediate(i) ⟶ immediate(other) ⟶ (∀(c : C) . immediate(c) ⟶ warranted(c)) ⟶ warranted(i) ∧ warranted(other) ∧ ¬(∀(c : C) . warranted(c) ⟶ c = i)
~~~

**范围**　第 234 段说，理性诉诸每个意识的自我意识，同时也就认可了另一份确信。warranted 只说在这种诉诸中有同等理由提出。第 233 段先回顾了理性作为结果所经过的路。

## 「我的」与感受的多样内容

[理性 ¶¶238–239，GW 9，136–137 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-239>)

> das leere Mein zu erfüllen

各种感受和表象都可以说成「我的」。若只靠这一点来说明它们，仍得从外来的刺激接过一个个不同的内容。理性于是走向观察，去求自己这份确信的真理。

### 0846

推论　[`contentOfTheEmptyMine`](../../PhilosophyLean/HegelSpiritRight.lean#L6478)

设已有分化的内容，而这种内容每一项都须有对于抽象的「我」而言异己的刺激。若单从这个「我」得出的内容无须异己的刺激，那么就能指出一项内容及其所需的异己刺激，这项内容无法单从「我」得出。因而也不能单凭这个「我」推出一切差别。

~~~text
∀(C, S : 𝒰) (differentiated, derivesFromI : C → Prop) (requires : C → S → Prop) (foreign : S → Prop) . (∃(c : C) . differentiated(c)) ⟶ (∀(c : C) . differentiated(c) ⟶ (∃(s : S) . requires(c,s) ∧ foreign(s))) ⟶ (∀(c : C) (s : S) . derivesFromI(c) ⟶ requires(c,s) ⟶ ¬foreign(s)) ⟶ (∃(c : C) (s : S) . differentiated(c) ∧ requires(c,s) ∧ foreign(s) ∧ ¬derivesFromI(c)) ∧ ¬(∀(c : C) . differentiated(c) ⟶ derivesFromI(c))
~~~

**范围**　第 238 段把感受与表象的多样性放在刺激一边。这里的 derivesFromI 特指由「都是我的」这一抽象规定本身取得内容。黑格尔据内容的来历说这种唯心主义也必是绝对经验主义。

## 自然界中标志的过渡

[观察自然 ¶¶246–248，GW 9，140–142 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-247>)

> was das Tier, die Pflanze

描述追求能把事物本身分开的标志。观察愈深入动植物的不同种类，愈会遇到原来以为分开的标志相互过渡，原来以为相随的标志分开出现。

### 0847

推论　[`transitionsAmongMarks`](../../PhilosophyLean/HegelSpiritRight.lean#L6494)

观察在事物中看到，原判为相互排斥的标志可以同现，原归在一起的标志又可以只见其一。若要坚持这番划分固定有效，就得在各事物上保持所定的相斥和相随。两项要求已各有反证，原来的划分也就不能这样维持。

~~~text
∀(M, O : 𝒰) (separated, grouped : M → M → Prop) (bears : O → M → Prop) (fixed : Prop) . (∃(a, b : M) (x : O) . separated(a,b) ∧ bears(x,a) ∧ bears(x,b)) ⟶ (∃(c, d : M) (y : O) . grouped(c,d) ∧ bears(y,c) ∧ ¬bears(y,d)) ⟶ (fixed ⟶ (∀(a, b : M) (x : O) . separated(a,b) ⟶ bears(x,a) ⟶ ¬bears(x,b)) ∧ (∀(c, d : M) (y : O) . grouped(c,d) ⟶ bears(y,c) ⟶ bears(y,d))) ⟶ ¬(∀(a, b : M) (x : O) . separated(a,b) ⟶ bears(x,a) ⟶ ¬bears(x,b)) ∧ ¬(∀(c, d : M) (y : O) . grouped(c,d) ⟶ bears(y,c) ⟶ bears(y,d)) ∧ ¬fixed
~~~

**范围**　第 246 段要找事物自身据以区别的标志。第 247 段以动植物为例写出过渡。separated 记原判为绝对分开的标志，grouped 记原来以为相随的标志，后者只取从前项到后项这一方向。

## 石头下落的规律

[观察自然 ¶¶249–250，GW 9，142–143 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-250>)

> das Sein des Gesetzes

观察者说自己只凭经验。谈到石头落向地面，他并没有等每块石头都试过才承认规律。由此黑格尔反观他在承认为规律时已经承认的普遍性。

### 0848

推论　[`validityOfTheLawOfFalling`](../../PhilosophyLean/HegelSpiritRight.lean#L417)

设观察者已把石头举起后放手就会下落当作规律接受，仍有石头没有拿来试过。若规律的有效性包含它在现象中呈现和它自在地是概念这两方面，而仅仅或然的根据还缺后者，那么这条规律有这两个方面，不能归结为或然性。观察者既承认它，也没有因此就已试过所有石头。

~~~text
∀(O : 𝒰) (stone, tried : O → Prop) (accepted, appears, concept, probabilityAlone : Prop) . accepted ⟶ (∃(x : O) . stone(x) ∧ ¬tried(x)) ⟶ (accepted ⟶ appears ∧ concept) ⟶ (probabilityAlone ⟶ ¬concept) ⟶ appears ∧ concept ∧ ¬probabilityAlone ∧ ¬(accepted ⟶ (∀(x : O) . stone(x) ⟶ tried(x)))
~~~

**范围**　第 250 段把观察者实际承认规律为真，同诉诸类比时只能说极为可能的辩解连起来。accepted 取按规律承认为真。概念的规定取自段末，观察者自己还未洞见这种必然性。

## 玻璃电和树脂电

[观察自然 ¶251，GW 9，143–144 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-251>)

> als Glaselektrizität

实验改变带电物及其所处的情形。电性的区别起初仿佛就在玻璃、树脂这些特定物体上，实验越过这种结合，才显出两种电性彼此的规定。

### 0849

推论　[`electricityReleasedFromItsMaterial`](../../PhilosophyLean/HegelSpiritRight.lean#L6512)

正电、负电是规律的两个环节，起初分别作为玻璃电、树脂电出现。若实验能把规律的各环节提纯，解开它们同特定种类物体的固定联系，那么正电虽先见于玻璃却不专属玻璃，负电虽先见于树脂却不专属树脂，也没有哪一种物体独占这两种电的任何一种。

~~~text
∀(P, K : 𝒰) (moment, purified : P → Prop) (firstAppearsIn, tiedTo : P → K → Prop) (positive, negative : P) (glass, resin : K) . moment(positive) ⟶ moment(negative) ⟶ firstAppearsIn(positive,glass) ⟶ firstAppearsIn(negative,resin) ⟶ (∀(p : P) . moment(p) ⟶ purified(p)) ⟶ (∀(p : P) (k : K) . purified(p) ⟶ ¬tiedTo(p,k)) ⟶ (firstAppearsIn(positive,glass) ∧ ¬tiedTo(positive,glass)) ∧ (firstAppearsIn(negative,resin) ∧ ¬tiedTo(negative,resin)) ∧ ¬(∃(k : K) . tiedTo(positive,k) ∨ tiedTo(negative,k))
~~~

**范围**　第 251 段先说实验察看不同情形下会发生什么，随即指出这样做的内在意义是求得规律的纯粹条件。tiedTo 指某一电性专属某类物体。

## 有机体所产生的已经在那里

[观察自然 ¶¶254–257，GW 9，145–147 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-256>)

> Das Organische bringt nicht etwas hervor

有机物同环境相接，经历变化。活动的结果是维持这个有机物本身。黑格尔据此把发端、结果和目的连在一起。

### 0850

推论　[`organismAsItsOwnEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L6530)

若有机体在与他物发生关系的活动中维持自身，维持自身就意味着发动这场运动的有机体也正是运动的结果，而同一个有机体既是开端又是结果，就实现了作为目的的自己，那么有机体在这样的活动中自己发动运动，以自身为结果，也实现自己这个目的。

~~~text
∀(O, E : 𝒰) (organic : O → Prop) (acts, maintains, begins, results, realizesItself : O → E → Prop) . (∀(x : O) (e : E) . organic(x) ⟶ acts(x,e) ⟶ maintains(x,e)) ⟶ (∀(x : O) (e : E) . maintains(x,e) ⟶ begins(x,e) ∧ results(x,e)) ⟶ (∀(x : O) (e : E) . begins(x,e) ⟶ results(x,e) ⟶ realizesItself(x,e)) ⟶ (∀(x : O) (e : E) . organic(x) ⟶ acts(x,e) ⟶ begins(x,e) ∧ results(x,e) ∧ realizesItself(x,e))
~~~

**范围**　第 254 段把有机体向他物敞开的各项规定归到有机的统一中。第 256 段说它所产生的已经在那里。E 只取有机体在这里同他物发生关系的活动。

## 观察者眼中的有机目的

[观察自然 ¶¶258–260，GW 9，147–149 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-259>)

> zwischen dem Zweckbegriffe und dem Fürsichsein

观察者看见有机物在活动中保持自己，却把目的放在另一知性里。这样，活动同它所达到的结果便显得只有偶然的关系。

### 0851

推论　[`purposeInWhatIsObserved`](../../PhilosophyLean/HegelSpiritRight.lean#L6544)

沿用第 850 项对有机体活动的说明。设观察意识看见有机体在活动中维持自己，却把目的安放在另一个知性那里，因而没有在这活动本身中认出目的。那么有机体实现自身目的的这次活动，观察者确实看到了其中的自我维持，还没有在其中认出目的。

~~~text
∀(O, E : 𝒰) (organic : O → Prop) (acts, maintains, begins, results, realizesItself, observesMaintenance, putsEndOutside, graspsEndWithin : O → E → Prop) . (∀(x : O) (e : E) . organic(x) ⟶ acts(x,e) ⟶ maintains(x,e)) ⟶ (∀(x : O) (e : E) . maintains(x,e) ⟶ begins(x,e) ∧ results(x,e)) ⟶ (∀(x : O) (e : E) . begins(x,e) ⟶ results(x,e) ⟶ realizesItself(x,e)) ⟶ (∀(x : O) (e : E) . observesMaintenance(x,e) ⟶ putsEndOutside(x,e)) ⟶ (∀(x : O) (e : E) . putsEndOutside(x,e) ⟶ ¬graspsEndWithin(x,e)) ⟶ (∃(x : O) (e : E) . organic(x) ∧ acts(x,e) ∧ observesMaintenance(x,e)) ⟶ (∃(x : O) (e : E) . observesMaintenance(x,e) ∧ realizesItself(x,e) ∧ ¬graspsEndWithin(x,e))
~~~

**范围**　第 258 段说目的落在另一知性中。第 259 段明说有机体返回自身是感性地在场、可以观察的。putsEndOutside 只记这段观察意识对自己所见的理解。

## 从相面转到所做的事

[观察个体与外在现实的关系 ¶322，GW 9，178–179 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-322>)

> vielmehr seine Tat

利希滕贝格把相面者依相貌而下的判断，放到当事人当面作出的反应中去。黑格尔顺此转向行动。谋杀、盗窃、善举和勇敢的行动都给个体以公开而可说出的规定。

### 0852

推论　[`actualityInTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L431)

设个体已做成一件事。若个体在做成的事中才有这里所说的现实性，所做的事又有确定的普遍规定，因而能说出它是什么，那么可以指出同一件已经做成的事，个体在其中获得现实性，它有确定的规定，可以说出是什么，越出了意谓中那种不可言说性。

~~~text
∀(A, D, K : 𝒰) (done, actualIn : A → D → Prop) (isKind : D → K → Prop) (sayable, ineffable : D → Prop) (a : A) . (∃(d : D) . done(a,d)) ⟶ (∀(d : D) . done(a,d) ⟶ actualIn(a,d) ∧ (∃(k : K) . isKind(d,k))) ⟶ (∀(d : D) (k : K) . isKind(d,k) ⟶ sayable(d)) ⟶ (∀(d : D) . sayable(d) ⟶ ¬ineffable(d)) ⟶ (∃(d : D) (k : K) . done(a,d) ∧ actualIn(a,d) ∧ isKind(d,k) ∧ sayable(d) ∧ ¬ineffable(d))
~~~

**范围**　第 322 段引利希滕贝格论相面的话，随即举谋杀、偷窃、善举和勇敢的行动。K 记这样能说出的规定。黑格尔说行动是事情本身，个体就在其中实际存在。

## 心的法则取得公共的现实

[心的法则与自大之狂 ¶¶373–374，GW 9，204–205 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-373>)

> jedes Herz sich selbst erkennen muß

相信心的法则的人要使每颗心都能在法则中认出自己。等他把自己的法则实行出来，别的心看见的是他这个个体的心。先前推动他实行的要求也推动别人反对。

### 0853

推论　[`oppositionOfTheOtherHearts`](../../PhilosophyLean/HegelSpiritRight.lean#L446)

甲实行了自己心中的法则，只有甲在这次实现中见到自己的心。若普遍法则须让每颗心都能在其中认出自己，而见不到自己的心就会起来反对，那么同甲有别的乙在这项法则中见不到自己的心，也就反对它。这项法则没有达到自己所要求的普遍性。

~~~text
∀(A, L : 𝒰) (enacts, findsOwn, resists : A → L → Prop) (universal : L → Prop) (a, b : A) (l : L) . a ≠ b ⟶ enacts(a,l) ⟶ (∀(x : A) . enacts(a,l) ⟶ findsOwn(x,l) ⟶ x = a) ⟶ (universal(l) ⟶ (∀(x : A) . findsOwn(x,l))) ⟶ (∀(x : A) . ¬findsOwn(x,l) ⟶ resists(x,l)) ⟶ ¬findsOwn(b,l) ∧ resists(b,l) ∧ ¬universal(l)
~~~

**范围**　第 373 段说，成为法律的应是每颗心都能在法律中认出自己这一思想。别人的反对正循着这个普遍要求而来。resists 依本段对其他人的说明取义。

## 德性在世道的个别活动中遇见自己的手段

[德性与世道，¶386 及下文，GW 9，211–213 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-386>)

> das tugendhafte Bewußtsein

德性要排去个别性造成的颠倒，好让善自己显现。在斗争中它却发现，所要维护的能力已在个别者的活动中起作用。下例检验撤去个别活动对善的实现有何影响。

### 0854

推论　[`virtue_and_world`](../../PhilosophyLean/HegelSpiritRight.lean#L457)

若善的实现须至少一个个体活动，而无一个体活动，则善没有实现。

~~~text
∀(A : 𝒰) (active : A → Prop) (good : Prop) . (good ⟶ (∃(i : A) . active(i))) ⟶ (∀(i : A) . ¬active(i)) ⟶ ¬good
~~~

**范围**　“须有个体活动”已写成条件，未说明哪些个体行为会实现善，更没有宣布世道凡事都好。

## 说真话的命令及其宣布

[立法的理性 ¶424，GW 9，229–230 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-424>)

> Jeder soll die Wahrheit sprechen

宣布这条命令的健全理性补充说，它原本就是指照各人所知所信说话。这番补充使黑格尔把命令用回宣布命令时的那一句话。

### 0855

推论　[`truthfulnessOfTheCommand`](../../PhilosophyLean/HegelSpiritRight.lean#L467)

说出「人人都应当讲真话」时，原意已有「依他当时所知和所信」这一条件。若带条件和不带条件的命令内容有别，说真话又要求说出的正是原意，而服从这道命令就应当说真话，那么就连这次宣布命令也没有说真话，已经违背了自己所宣布的命令。

~~~text
∀(U, C : 𝒰) (utters : U → C → Prop) (intends : U → C → Prop) (speaksTruly, conforms : U → Prop) (u : U) (unqualified, qualified : C) . unqualified ≠ qualified ⟶ utters(u,unqualified) ⟶ intends(u,qualified) ⟶ (∀(x : U) (c, d : C) . speaksTruly(x) ⟶ utters(x,c) ⟶ intends(x,d) ⟶ c = d) ⟶ (∀(x : U) . conforms(x) ⟶ speaksTruly(x)) ⟶ ¬speaksTruly(u) ∧ ¬conforms(u)
~~~

**范围**　第 424 段先让健全理性答称，原意已经带有这一条件。黑格尔抓住这句话，把说真话的要求用在宣布命令这次发言上。这里取的是他说「说的与想的不同」的判断。

**相关校读证明**　[PhG.speakingAccordingToConviction](../companion/PhG.md#s12) · [PhG.knowledgeAddedToTheCommand](../companion/PhG.md#s13)

## 把财产制度及其取消分别作无矛盾检验

[审核法律的理性 ¶430，GW 9，233–234 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-430>)

> daß Eigentum sei

黑格尔让财产制度和它的取消各自单独受检。若两种规定孤立来看都可以无矛盾地设想，这项检查就没有给出应当实行其一的根据。

### 0856

例证　[`law_test_underdetermines`](../../PhilosophyLean/HegelSpiritRight.lean#L481)

有人有物时，可给所有东西各配一名所有人，也能另配成样样无主，但没有同一份分配能兼合这两条全称规则。

~~~text
∀(X, A : 𝒰) (person : A) (thing : X) . (∃(title : X → Option(A)) . Private(title)) ∧ (∃(title : X → Option(A)) . Ownerless(title)) ∧ ¬(∃(title : X → Option(A)) . Private(title) ∧ Ownerless(title))
~~~

**范围**　每物至多一主来自函数表示。无主与全体共同所有不能直接互换，例子未处理共同使用的制度。

## 行动唤起受侵犯的一方

[伦理行动 ¶¶468–469，GW 9，253–255 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-469>)

> die von ihm verletzte und feindlich erregte Macht

行动者把自己所奉行的法当作整个伦理本质。事情做成，显出来的还有与这项法相联、在行动中受了侵犯的另一项法。它已经在行动者本人的行为之中。

### 0857

推论　[`theOtherLawRousedByTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L496)

两项法则在伦理实体中相连。设这次行动是针对另一项法则去实行一项法则，因而履行前者、侵犯后者。若正由于两者相连，履行一方而侵犯另一方会把受侵犯者唤起，那么同一次行动便既履行了一项法则，又侵犯了另一项，还使后者作为受侵犯的力量起来反对它。

~~~text
∀(D, L : 𝒰) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils, injures, rouses : D → L → Prop) (d : D) (l, m : L) . united(l,m) ⟶ executesAgainst(d,l,m) ⟶ (∀(x : D) (a, b : L) . executesAgainst(x,a,b) ⟶ fulfils(x,a) ∧ injures(x,b)) ⟶ (∀(x : D) (a, b : L) . united(a,b) ⟶ fulfils(x,a) ⟶ injures(x,b) ⟶ rouses(x,b)) ⟶ fulfils(d,l) ∧ injures(d,m) ∧ rouses(d,m)
~~~

**范围**　第 469 段说无论奉行神法还是人法，行动者都从做成的事上有这种经验。executesAgainst 取这里以一方反对另一方的行动，rouses 指被侵犯的一方作为索取报偿的力量出现。

**相关校读证明**　[PhG.theHiddenPowerAfterTheDeed](../companion/PhG.md#s14)

## 人格与占有的财物

[法权状态 ¶¶477–480，GW 9，260–262 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-480>)

> die der Zufall und die Willkür ist

法权状态承认每个人都有人格。财物已经有人占有，法权给这种占有以所有权的普遍形式。至于各人所占的是些什么，法权在这里碰到它所没有规定的内容。

### 0858

推论　[`possessionInTheWorldOfPersons`](../../PhilosophyLean/HegelSpiritRight.lean#L510)

若人人都作为人格而有效，法权又给各人已有的占有加上普遍形式，使占有成为所有，那么各人的占有便取得了所有权的地位。设已有的占有究竟含有什么，并不由这一形式规定，又因此付诸偶然。那么这些已取得所有权地位的占有，其实际内容仍然没有由法权形式规定，仍取决于偶然。

~~~text
∀(A, O : 𝒰) (member, person : A → Prop) (possesses, givenContent, receivesForm, property, determinedByForm, contingent : A → O → Prop) . (∀(a : A) . member(a) ⟶ person(a)) ⟶ (∀(a : A) (x : O) . person(a) ⟶ possesses(a,x) ⟶ givenContent(a,x) ∧ receivesForm(a,x)) ⟶ (∀(a : A) (x : O) . possesses(a,x) ⟶ receivesForm(a,x) ⟶ property(a,x)) ⟶ (∀(a : A) (x : O) . givenContent(a,x) ⟶ ¬determinedByForm(a,x)) ⟶ (∀(a : A) (x : O) . possesses(a,x) ⟶ ¬determinedByForm(a,x) ⟶ contingent(a,x)) ⟶ (∀(a : A) . member(a) ⟶ person(a) ∧ (∀(x : O) . possesses(a,x) ⟶ property(a,x) ∧ ¬determinedByForm(a,x) ∧ contingent(a,x)))
~~~

**范围**　第 477 段说所有人都作为人格有效。第 480 段把占有（Besitz）同加上普遍形式而称为所有（Eigentum）的关系连起来。contingent 据段末所说，内容落在偶然和任性的力量之下，限于这里描写的法权状态。

## 敬拜中的形象与木石

[启蒙与迷信的斗争 ¶¶552–553，GW 9，299–300 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-552>)

> ein Steinstück, ein Holzblock

启蒙把敬拜的对象指给信仰者看，说这只是石头、木块。信仰者也知道它是木石。黑格尔顺着「也是」说下去，把信仰者对材料的认识放在敬拜之外。

### 0859

推论　[`theMaterialOutsideWorship`](../../PhilosophyLean/HegelSpiritRight.lean#L530)

取启蒙所举的木石等物。设信仰者也知道眼前之物是木石，这一考虑在敬拜活动之外。启蒙却把敬拜这材料本身的看法归给了他。若真以材料本身为敬拜对象，这一考虑就会进入敬拜。那么信仰者确实知道材料是什么，启蒙归给他的看法却不合他的敬拜，不能把这一归说当成信仰者自己的看法。

~~~text
∀(O : 𝒰) (material, knowsMaterial, outsideWorship, adorersView, ascribedView : O → Prop) (o : O) . material(o) ⟶ (∀(x : O) . material(x) ⟶ knowsMaterial(x) ∧ outsideWorship(x)) ⟶ (∀(x : O) . material(x) ⟶ ascribedView(x)) ⟶ (∀(x : O) . adorersView(x) ⟶ ¬outsideWorship(x)) ⟶ knowsMaterial(o) ∧ ascribedView(o) ∧ ¬adorersView(o) ∧ ¬(∀(x : O) . ascribedView(x) ⟶ adorersView(x))
~~~

**范围**　第 552 段列举石头、木块和面团。第 553 段承认信仰者也知道这个「也」，随即说它在敬拜之外。outsideWorship 专记后一层。ascribedView 和 adorersView 分别记启蒙的归说与信仰者是否把这一感性事物本身当作所敬奉者。

## 普遍意志集中于一项行动

[绝对自由与恐怖 ¶¶584–589，GW 9，317–319 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-589>)

> von dem Ganzen dieser Tat ausgeschlossen

每个人都要在整个行动中直接认出自己的意志。黑格尔先写有职分之别的制度容不下这个要求，又设想全体一同决定的一项行动，追到决断和实行落在一处的时候。

### 0860

推论　[`theUniversalWillInAParticularDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L545)

若要完成一件积极的事，普遍意志须集中于一个居首的个体。设总还有别的成员，居首者一经确定，其他成员对这次行动的参与便受限制，只做一部分也就没有亲自实行这整件事。若绝对自由要求整体的行动是每个成员直接实行的整个行动，那么每次这样的积极行动都有参与受限的成员，达不到绝对自由的这项要求。

~~~text
∀(A, D : 𝒰) (member : A → Prop) (positive, whole : D → Prop) (heads, restricted, actsEntirely : A → D → Prop) . (∀(d : D) . positive(d) ⟶ (∃(a : A) . member(a) ∧ heads(a,d))) ⟶ (∀(a : A) . member(a) ⟶ (∃(b : A) . member(b) ∧ b ≠ a)) ⟶ (∀(a, b : A) (d : D) . heads(a,d) ⟶ member(b) ⟶ b ≠ a ⟶ restricted(b,d)) ⟶ (∀(b : A) (d : D) . restricted(b,d) ⟶ ¬actsEntirely(b,d)) ⟶ (∀(d : D) (a : A) . whole(d) ⟶ member(a) ⟶ actsEntirely(a,d)) ⟶ (∀(d : D) . positive(d) ⟶ (∃(b : A) . member(b) ∧ restricted(b,d)) ∧ ¬whole(d))
~~~

**范围**　第 584 段把普遍意志说成每个个体的意志。第 589 段说其余个体只有受限制的一份。restricted 记这种参与。whole 只取绝对自由据以要求行动属于全体的意义。

## 道德意识对自身提出的任务

[道德世界观 ¶603，GW 9，326–328 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-603>)

> Die Vollendung derselben aber ist ins Unendliche hinauszuschieben

道德意识要求自身的感性合乎纯粹义务。它有这项任务，正在于二者还没有达到和谐。完成的要求和它把完成推到无限远处的做法，就从这同一项任务中生出。

### 0861

推论　[`harmonyAndMoralConsciousness`](../../PhilosophyLean/HegelSpiritRight.lean#L561)

若道德意识在感性与纯粹义务的对立中存在，同时要求自己使二者和谐，而一旦完善便达到和谐、取消对立，那么这种道德意识存在时，完善仍是它的任务，尚未实现。若完善实现，这种形态的道德意识也就消失了。

~~~text
∀(A : 𝒰) (moralConsciousness, opposition, harmony, required, completed : A → Prop) . (∀(a : A) . moralConsciousness(a) ⟶ opposition(a) ∧ required(a)) ⟶ (∀(a : A) . harmony(a) ⟶ ¬opposition(a)) ⟶ (∀(a : A) . completed(a) ⟶ harmony(a)) ⟶ (∀(a : A) . moralConsciousness(a) ⟶ required(a) ∧ ¬completed(a)) ∧ (∀(a : A) . completed(a) ⟶ ¬moralConsciousness(a))
~~~

**范围**　第 603 段说的是行动者自身的感性同纯粹意识的和谐。required 记它自己有达成这一和谐的任务。完善被推到无限远处，黑格尔紧接着说任务的内容又必须实现。

## 宽恕与相互承认

[恶及其宽恕 ¶¶669–671，GW 9，360–362 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-670>)

> Die Verzeihung

说出过错的意识放下了对自己这一次行动的坚持。评判者由此在它身上认出自己，放下自己对那次行动所作的确定判断。双方的放弃在和解的话里得到共同的表达。

### 0862

推论　[`theWordOfReconciliation`](../../PhilosophyLean/HegelSpiritRight.lean#L575)

若行动者在坦白中放下自己对行动的片面规定，评判者在宽恕中放下自己所作的规定性判断，这两种放弃在和解的话语中构成相互承认，那么甲向乙坦白、乙宽恕甲时，甲放下对行动的片面规定，乙放下判断，两者彼此承认。

~~~text
∀(A : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes : A → A → Prop) . (∀(a, b : A) . confesses(a,b) ⟶ givesUpDeed(a,b)) ⟶ (∀(b, a : A) . pardons(b,a) ⟶ givesUpJudgment(b,a)) ⟶ (∀(a, b : A) . givesUpDeed(a,b) ⟶ givesUpJudgment(b,a) ⟶ recognizes(a,b) ∧ recognizes(b,a)) ⟶ (∀(a, b : A) . confesses(a,b) ⟶ pardons(b,a) ⟶ givesUpDeed(a,b) ∧ givesUpJudgment(b,a) ∧ recognizes(a,b) ∧ recognizes(b,a))
~~~

**范围**　第 669 段把硬心的破裂同坦白者的运动连起来。第 670 段说评判者承认对方是善的，紧接着修正为放下这个确定的区分和判断。这里把相互承认的根据放在双方各自放弃了什么上。

## 现实成为表象的衣裳

[宗教导论 ¶¶678–679，GW 9，364–366 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-678>)

> das Kleid seiner Vorstellung

精神生活在现实世界里，又在宗教中把自己的本质当作对象。它把现实借来表现自己时，现实还只给表象作衣裳。黑格尔由此规定精神在对象中认识自己所要达到的形态。

### 0863

推论　[`actualityAsTheGarmentOfRepresentation`](../../PhilosophyLean/HegelSpiritRight.lean#L590)

设精神已有表象自己的形态，其中的现实还只是表象的衣裳，尚无独立自由的实存。若形态要表达自觉的精神本身就须有自由的现实，宗教的完成又要求这样表达精神，那么当下这形态虽已有精神的自我表象，却还没有自由的现实，未能充分表达精神自身，宗教也尚未完成。

~~~text
∀(F : 𝒰) (represents, garmentOnly, freeActuality, expressesSpirit, complete : F → Prop) . (∃(f : F) . represents(f) ∧ garmentOnly(f)) ⟶ (∀(f : F) . garmentOnly(f) ⟶ ¬freeActuality(f)) ⟶ (∀(f : F) . expressesSpirit(f) ⟶ freeActuality(f)) ⟶ (∀(f : F) . complete(f) ⟶ expressesSpirit(f)) ⟶ (∃(f : F) . represents(f) ∧ ¬freeActuality(f) ∧ ¬expressesSpirit(f) ∧ ¬complete(f))
~~~

**范围**　第 678 段先说处在现实世界中的精神与在宗教中自知为精神的精神，对我们说来是同一精神。expressesSpirit 指形态已表达精神本身，精神以自由的现实为对象，在其中也仍自知。

## 日光使石像发声

[自然宗教，工匠 ¶¶695–697，GW 9，374–375 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-695>)

> des Strahls der aufgehenden Sonne bedarf

工匠雕成了完整的人形，声音却要等日光照来才发出。作品的外形、它发出的声音和它自己说出意义之间还有一段距离。

### 0864

推论　[`theSoundOfTheStatue`](../../PhilosophyLean/HegelSpiritRight.lean#L605)

人形雕像须借初升的日光才发声。设它已经发声，这样产生的声响来自外面，还没有把作品的内在意义从自身说出，而语言要求这种内在的表达。那么这件作品有人的形象，也有外力唤起的声响，却还没有语言。

~~~text
∀(W : 𝒰) (humanShape, needsSun, sounds, externalSound, speaks, innerVoice : W → Prop) . (∃(w : W) . humanShape(w) ∧ needsSun(w) ∧ sounds(w)) ⟶ (∀(w : W) . needsSun(w) ⟶ sounds(w) ⟶ externalSound(w)) ⟶ (∀(w : W) . externalSound(w) ⟶ ¬innerVoice(w)) ⟶ (∀(w : W) . speaks(w) ⟶ innerVoice(w)) ⟶ (∃(w : W) . humanShape(w) ∧ sounds(w) ∧ externalSound(w) ∧ ¬speaks(w))
~~~

**范围**　第 695 段说，形象即使已全然脱去动物形态，仍要靠日光才有声音。innerVoice 指作品自己说出所含的意义，第 697 段据此说这尊人形雕像的灵魂还没有从内部出来。

## 悲剧英雄在观众眼前的分开

[艺术宗教，精神的艺术作品 ¶¶742–743，GW 9，397 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-742>)

> in seine Maske und in den Schauspieler

观众在舞台上看见的是悲剧英雄。演出同时把英雄分作面具所示的人物和扮演他的现实自我。对台下的观众，神圣生活还在面前上演，激起恐惧和怜悯。

### 0865

推论　[`theTragicHeroOnStage`](../../PhilosophyLean/HegelSpiritRight.lean#L619)

设悲剧中的现实自我意识还同实体和命运分开。若这种分离使观众怀有恐惧或不参与行动的怜悯，使演员与角色只从外面结合，而这种结合又使台上的英雄分作面具和演员，那么在这场演出中，感到恐惧或怜悯的观众就在所见的英雄身上同时看到面具和扮演角色的演员。

~~~text
∀(S, A, R : 𝒰) (stillDivided : Prop) (spectator, fears, pities : S → Prop) (watches : S → R → Prop) (plays, joinedOutwardly : A → R → Prop) (seesActor : S → A → Prop) (seesMask : S → R → Prop) . stillDivided ⟶ (∃(s : S) (a : A) (r : R) . spectator(s) ∧ watches(s,r) ∧ plays(a,r)) ⟶ (∀(s : S) . stillDivided ⟶ spectator(s) ⟶ fears(s) ∨ pities(s)) ⟶ (∀(a : A) (r : R) . stillDivided ⟶ plays(a,r) ⟶ joinedOutwardly(a,r)) ⟶ (∀(s : S) (a : A) (r : R) . watches(s,r) ⟶ joinedOutwardly(a,r) ⟶ seesActor(s,a) ∧ seesMask(s,r)) ⟶ (∃(s : S) (a : A) (r : R) . (fears(s) ∨ pities(s)) ∧ plays(a,r) ∧ joinedOutwardly(a,r) ∧ seesActor(s,a) ∧ seesMask(s,r))
~~~

**范围**　第 742 段从现实自我意识尚与实体和命运分开，分别说到观看和出演。joinedOutwardly 取这里尚属外在的结合。第 743 段进一步要求英雄的自我意识从面具中走出来。

## 中介者之死在共同体中的意义

[启示宗教 ¶¶784–785，GW 9，418–419 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-785>)

> die reine Subjektivität der Substanz

这一个人的死亡，在共同体中取得了精神的意义。黑格尔又把死亡说到神圣本质本身上，连同它作为抽象的彼岸那一面也在这里死去。

### 0866

推论　[`theDeathOfTheMediator`](../../PhilosophyLean/HegelSpiritRight.lean#L651)

设共同体在精神的自我意识中把握中介者之死。若这次死亡既扬弃了特殊的自为存在，也使神圣本质的抽象性消亡，前一面由共同体把握便成为普遍的自我意识，普遍的自我意识在神圣本质的抽象性消亡时又使精神成为现实，那么两种消亡和这两方面的结果就同属共同体所把握的这次死亡。

~~~text
∀(E, C : 𝒰) (death, endsSeparateSelf, endsAbstractEssence : E → Prop) (grasps, universalSelf, actualityOfSpirit : C → E → Prop) (c : C) (e : E) . death(e) ⟶ grasps(c,e) ⟶ (∀(x : E) . death(x) ⟶ grasps(c,x) ⟶ endsSeparateSelf(x) ∧ endsAbstractEssence(x)) ⟶ (∀(x : E) . grasps(c,x) ⟶ endsSeparateSelf(x) ⟶ universalSelf(c,x)) ⟶ (∀(x : E) . universalSelf(c,x) ⟶ endsAbstractEssence(x) ⟶ actualityOfSpirit(c,x)) ⟶ endsSeparateSelf(e) ∧ endsAbstractEssence(e) ∧ universalSelf(c,e) ∧ actualityOfSpirit(c,e)
~~~

**范围**　第 784 段先说死亡直接意味着这一个人不再存在，再说它在共同体的精神生活中取得的意义。第 785 段又说神圣本质的抽象性也死去。grasps 取共同体在精神上把握这个表象。

## 完整的内容取得自我的形式

[绝对知识 ¶¶794–798，GW 9，425–428 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-798>)

> die Form des Selbsts gibt

黑格尔回看宗教里表象出来的和解和意识自己实行的和解。前者已有完整的内容，后者使意识在自己的行动中知道自己。在绝对知识中取得自我形式的正是这同一内容。

### 0867

推论　[`theContentInTheFormOfTheSelf`](../../PhilosophyLean/HegelSpiritRight.lean#L668)

沿用第 862 项，设甲向乙坦白，乙宽恕甲。设宗教中有作为他者来表象的完整内容，概念使人认出这内容就是双方相互承认中自我本身的活动。若这样取得的自我形式使完整内容成为概念所知的内容，那么在宗教中作为他者表象出来的，正是在这次和解中作为自我活动而得到概念把握的同一内容。

~~~text
∀(A, C : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes : A → A → Prop) (religiousContent, representedAsOther, formOfSelf, conceptuallyKnown : C → Prop) (ownActivity : A → A → C → Prop) (a, b : A) . (∀(x, y : A) . confesses(x,y) ⟶ givesUpDeed(x,y)) ⟶ (∀(y, x : A) . pardons(y,x) ⟶ givesUpJudgment(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ recognizes(x,y) ∧ recognizes(y,x)) ⟶ confesses(a,b) ⟶ pardons(b,a) ⟶ (∃(c : C) . religiousContent(c) ∧ representedAsOther(c)) ⟶ (∀(c : C) . religiousContent(c) ⟶ representedAsOther(c) ⟶ recognizes(a,b) ⟶ recognizes(b,a) ⟶ ownActivity(a,b,c)) ⟶ (∀(c : C) . ownActivity(a,b,c) ⟶ formOfSelf(c)) ⟶ (∀(c : C) . religiousContent(c) ⟶ formOfSelf(c) ⟶ conceptuallyKnown(c)) ⟶ (∃(c : C) . religiousContent(c) ∧ representedAsOther(c) ∧ ownActivity(a,b,c) ∧ formOfSelf(c) ∧ conceptuallyKnown(c))
~~~

**范围**　第 794 段以自在和自为区分和解的两面。第 796 段复述坦白和放下坚执的普遍性的运动。把第 670 段的相互承认同宗教内容联系起来，另据第 797 段列为前提。第 798 段把真实完整的内容取得自我的形式称为绝对知识。

## 消逝的实存在回忆中保存

[绝对知识 ¶808，GW 9，433 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> Nacht seines Selbstbewußtseins

一个精神形态完成了对自己的认识，便离开了它的直接实存。接下来的形态可以重新从头开始，黑格尔却在新开端的深处写出先前实存的保存。

### 0868

推论　[`theVanishedExistencePreserved`](../../PhilosophyLean/HegelSpiritRight.lean#L690)

若精神充分知道自己的实体就是返回自身，在这一返回中它离开原先的实存，把自己的形态交给回忆，而交给回忆的形态在其中得到保存，那么精神充分知道自己的实体时，离开的是自己原先所在的形态，保存的也是这一形态。

~~~text
∀(S, F : 𝒰) (knowsSubstance, returns : S → Prop) (inhabits, leaves, entrusts, preserved : S → F → Prop) . (∀(s : S) . knowsSubstance(s) ⟶ returns(s)) ⟶ (∀(s : S) (f : F) . returns(s) ⟶ inhabits(s,f) ⟶ leaves(s,f) ∧ entrusts(s,f)) ⟶ (∀(s : S) (f : F) . entrusts(s,f) ⟶ preserved(s,f)) ⟶ (∀(s : S) (f : F) . knowsSubstance(s) ⟶ inhabits(s,f) ⟶ leaves(s,f) ∧ preserved(s,f))
~~~

**范围**　第 808 段说精神沉入自我意识的夜里，已消逝的实存在其中保存。leaves 记离开这形态的直接实存，preserved 记这一实存作为已扬弃的实存而被保存。

## 被把握了的历史

[绝对知识 ¶808，GW 9，433–434 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> beide zusammen, die begriffene Geschichte

末段以两种说法说明对诸精神的保存。显现在时间里的自由实存有偶然的形式，显现着的知识的科学则把握诸形态的组织。黑格尔合说二者时，仍说的是这些精神的回忆。

### 0869

推论　[`historyAndTheScienceOfAppearingKnowledge`](../../PhilosophyLean/HegelSpiritRight.lean#L704)

对诸精神的保存，就它们以偶然形式显现的自由实存而言是历史，就其已由概念把握的组织而言是显现着的知识的科学。若两面合起来构成被把握了的历史，从而构成绝对精神的回忆，那么一一保存这些精神的实存及其在组织中的位置，也就同时有了历史和科学，二者合起来构成被把握了的历史和回忆。

~~~text
∀(S, R : 𝒰) (spirit : S → Prop) (preserves, contingentExistence, conceptualOrganization : R → S → Prop) (history, science, comprehendedHistory, recollection : R → Prop) . (∀(r : R) . (∀(s : S) . spirit(s) ⟶ preserves(r,s) ∧ contingentExistence(r,s)) ⟶ history(r)) ⟶ (∀(r : R) . (∀(s : S) . spirit(s) ⟶ preserves(r,s) ∧ conceptualOrganization(r,s)) ⟶ science(r)) ⟶ (∀(r : R) . history(r) ⟶ science(r) ⟶ comprehendedHistory(r)) ⟶ (∀(r : R) . comprehendedHistory(r) ⟶ recollection(r)) ⟶ (∀(r : R) . (∀(s : S) . spirit(s) ⟶ preserves(r,s) ∧ contingentExistence(r,s) ∧ conceptualOrganization(r,s)) ⟶ history(r) ∧ science(r) ∧ comprehendedHistory(r) ∧ recollection(r))
~~~

**范围**　第 808 段末用两次「就……一面而言」说明对诸精神的保存。R 记保存，S 记为后继者留下一个世界的诸精神。两次说明始终说到同一批精神。末项「合起来」取黑格尔本人的说法，另见第 906 项关于新开端的说明。

## 归功于不变者的致谢也是自己的事

[自我意识 B，¶¶222–223，GW 9，128–129 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-222>)

> Sein Danken ebenso

不变者让出自己的形象，个别意识也以感谢把行动的本质归给不变者。它已经意愿、劳动和享用过，连说出感谢也是自己的活动。它在感谢中又感到自己这个个别者。

### 0870

推论　[`givingThanksIsAnAct`](../../PhilosophyLean/HegelSpiritRight.lean#L5688)

设个别意识为自己完成的事向不变者致谢。若致谢时它把功劳归给不变者，而致谢本身又由它自己实行，并且它能在所做的事中感到自己的活动，那么就有一件事由它完成，功劳归于不变者，连为这件事致谢也是它自己做的，它也在致谢中感到自己的活动。

~~~text
∀(A, E : 𝒰) (thanksFor : A → A → E → E → Prop) (performed, credited, feelsOwnActivity : A → E → Prop) (a, u : A) . (∀(e, t : E) . thanksFor(a,u,e,t) ⟶ credited(u,e) ∧ performed(a,t)) ⟶ (∀(e : E) . performed(a,e) ⟶ feelsOwnActivity(a,e)) ⟶ (∃(e, t : E) . performed(a,e) ∧ thanksFor(a,u,e,t)) ⟶ (∃(e, t : E) . performed(a,e) ∧ credited(u,e) ∧ thanksFor(a,u,e,t) ∧ performed(a,t) ∧ feelsOwnActivity(a,t))
~~~

**范围**　第 222 段说它已经意愿、劳动、享用，连感谢也是自己的作为。thanksFor 的末两项分别是所谢的事和为此而谢的活动。感到自己的活动限于这段说明的情形。

## 听从劝告与放弃自己的意志

[自我意识 B 末至理性，¶¶227–231，GW 9，129–132 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-228>)

> Dieser Vermittler

个别意识把决定连同行动之责交给中介者。放弃这个个别意志，按概念说就已设定了普遍意志。不幸意识自己还只从另一端领受这个意志，听到的是由中介者传来的劝告。

### 0871

推论　[`decisionAndResponsibility`](../../PhilosophyLean/HegelSpiritRight.lean#L5702)

若个别意识在这里听从中介者的指示便把决定交给中介者，交出决定也就不再自己拿主意，并把这次行动的罪责推给他，那么每次这样听命行事，个别意识都不再为此事自行作主，它听命于谁也就把罪责推给谁。

~~~text
∀(A, E : 𝒰) (follows, entrusts, shiftsGuilt : A → A → E → Prop) (decidesForItself : A → E → Prop) (i : A) . (∀(m : A) (e : E) . follows(i,m,e) ⟶ entrusts(i,m,e)) ⟶ (∀(m : A) (e : E) . entrusts(i,m,e) ⟶ ¬decidesForItself(i,e) ∧ shiftsGuilt(i,m,e)) ⟶ (∀(e : E) . (∃(m : A) . follows(i,m,e)) ⟶ ¬decidesForItself(i,e) ∧ (∃(m : A) . follows(i,m,e) ∧ shiftsGuilt(i,m,e)))
~~~

**范围**　第 228 段说交出决定的自由，并且把行动的罪责也推给中介者。这里按不幸意识的理解记下这种转移。劳动的果实和享用是行动的对象性一面，第 843 项另写对此的舍弃。

### 0872

推论　[`universalWillAsCounsel`](../../PhilosophyLean/HegelSpiritRight.lean#L5717)

若完成牺牲时放弃了自己的个别意志，这一放弃自在地就是设定普遍意志，而在当事意识看来却是另一个意志，须由中介者以劝告传来，也还没有被它认作自己的作为，那么就同一次牺牲而言，普遍意志已自在地得到设定，意识却仍未认出这是自己的作为，得到的是中介者的劝告。

~~~text
∀(E, M : 𝒰) (sacrifices, givesUpWill, universalInItself, takenAsAnothers, seesAsOwn : E → Prop) (advises : M → E → Prop) . (∀(e : E) . sacrifices(e) ⟶ givesUpWill(e)) ⟶ (∀(e : E) . givesUpWill(e) ⟶ universalInItself(e) ∧ takenAsAnothers(e)) ⟶ (∀(e : E) . takenAsAnothers(e) ⟶ ¬seesAsOwn(e) ∧ (∃(m : M) . advises(m,e))) ⟶ (∀(e : E) . sacrifices(e) ⟶ universalInItself(e) ∧ ¬seesAsOwn(e) ∧ (∃(m : M) . advises(m,e)))
~~~

**范围**　第 230 段说放弃自身意志按概念有积极意义。takenAsAnothers 记不幸意识把这积极意义归于另一端。这里的普遍性依黑格尔对放弃的解释取得。

## 酸和碱在过程中的规定

[观察自然 ¶¶251–252，GW 9，143–144 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-251>)

> das Verhältnis von Säure

酸和碱起初像两种现成的物体。黑格尔却要追到它们彼此发生作用而过渡到中性产物时，才从这个过程里说出酸与碱各自的规定。

### 0873

推论　[`acidAndBaseInTheProcess`](../../PhilosophyLean/HegelSpiritRight.lean#L5730)

取黑格尔所说的酸与碱这对相对的规定。若这两项进入同一过程而生成中性产物，进入这种生成的各项都在其中失去原来分立的存在，那么可以指明同一过程，酸与碱都进入其中，都随中性产物的生成而失去那种分立的存在。

~~~text
∀(M, P : 𝒰) (opposed : M → M → Prop) (enters : M → P → Prop) (neutralProduct : P → Prop) (remainsSeparate : M → P → Prop) (acid, base : M) . opposed(acid,base) ⟶ (∀(a, b : M) . opposed(a,b) ⟶ (∃(p : P) . enters(a,p) ∧ enters(b,p) ∧ neutralProduct(p))) ⟶ (∀(x : M) (p : P) . enters(x,p) ⟶ neutralProduct(p) ⟶ ¬remainsSeparate(x,p)) ⟶ (∃(p : P) . enters(acid,p) ∧ enters(base,p) ∧ neutralProduct(p) ∧ ¬remainsSeparate(acid,p) ∧ ¬remainsSeparate(base,p))
~~~

**范围**　第 251 段在玻璃电、树脂电之后举酸与碱。黑格尔把过渡到中性产物说成它们的本质。所述限于这段化学例证中规定的意义。

## 感受性和激惹性

[观察自然 ¶¶267–271，GW 9，151–153 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-270>)

> ebensosehr irritabel

在有机活动中，感受已经含有反应，反应也含有返回自身的反思。正当观察想把两项特性分开来量的时候，黑格尔先指出两者各须以同一有机活动为条件。

### 0874

推论　[`reflectionAndReaction`](../../PhilosophyLean/HegelSpiritRight.lean#L5745)

若感受性与激惹性都要求反思和反应结合，两者的结合构成有机活动，又若从感受性和激惹性两面所量的分别就是这同一活动的大小，那么无论从哪一面描述这一活动，两项大小都相等。对前后两次有机活动，就感受性而言有增长，当且仅当就激惹性而言有增长。

~~~text
∀(E, M : 𝒰) (sensitive, irritable, reflects, reacts, organic : E → Prop) (sensitivity, irritability, magnitude : E → M) (grows : M → M → Prop) . (∀(e : E) . sensitive(e) ⟶ reflects(e) ∧ reacts(e)) ⟶ (∀(e : E) . irritable(e) ⟶ reacts(e) ∧ reflects(e)) ⟶ (∀(e : E) . reflects(e) ⟶ reacts(e) ⟶ organic(e)) ⟶ (∀(e : E) . organic(e) ⟶ sensitivity(e) = magnitude(e)) ⟶ (∀(e : E) . organic(e) ⟶ irritability(e) = magnitude(e)) ⟶ (∀(e : E) . sensitive(e) ∨ irritable(e) ⟶ organic(e) ∧ sensitivity(e) = irritability(e)) ∧ (∀(e, f : E) . organic(e) ⟶ organic(f) ⟶ (grows(sensitivity(e),sensitivity(f)) ↔ grows(irritability(e),irritability(f))))
~~~

**范围**　第 270 段论反思与反应相互包含。第 271 段用洞的扩大与取出填充物的增多打比方。两种大小都取自同一现实的同一个量，是这里从环节的不可分走到数量结论时另外写出的前提。grows 记前后两量的增长关系。

## 据同现把性情配给头骨部位

[观察个体与外在现实的关系 ¶335，GW 9，185–186 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-335>)

> eine Menge ruhender Schädelstellen

颅相观察面对头骨上许多静止的部位，又从现实生活中得知许多性情。单凭它们出现于同一个人身上，一处凸起所能配给的性情和一种性情所能配给的部位都还很多。

### 0875

推论　[`freedomOfPairingSitesAndTraits`](../../PhilosophyLean/HegelSpiritRight.lean#L5769)

被观察的行凶者身上有两处不同的骨相，除杀人的性情外也有别的性情。若仅凭同见于此人身上便可把性情同骨相配在一起，那么就杀人的性情而言，可配的不限于选定的那一处。就这处骨相而言，可配的也不限于这一种性情。

~~~text
∀(A, S, T : 𝒰) (hasSite : A → S → Prop) (hasTrait : A → T → Prop) (eligible : T → S → Prop) (a : A) (s, r : S) (murderous, other : T) . s ≠ r ⟶ murderous ≠ other ⟶ hasSite(a,s) ⟶ hasSite(a,r) ⟶ hasTrait(a,murderous) ⟶ hasTrait(a,other) ⟶ (∀(t : T) (p : S) . hasTrait(a,t) ⟶ hasSite(a,p) ⟶ eligible(t,p)) ⟶ ¬(∀(p : S) . eligible(murderous,p) ⟶ p = s) ∧ ¬(∀(t : T) . eligible(t,s) ⟶ t = murderous)
~~~

**范围**　第 335 段一面说杀人的性情可以配到哪一个突起或凹陷上，另一面又由突起或凹陷说回各项性情。eligible 只记在同现这个根据下可供挑选，并不表示两者已有必然联系。

## 用尚未实现的禀赋解释反例

[观察个体与外在现实的关系 ¶¶337–338，GW 9，186–187 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-338>)

> durch diesen Knochen irgend etwas angedeutet

观察者从实际表现出来的性情立下规律。遇到性情没有表现的情形，他把骨形改说成只标出一种可能。黑格尔随即把同一辩解用回原来的观察。

### 0876

推论　[`unfulfilledDispositionAndTheLaw`](../../PhilosophyLean/HegelSpiritRight.lean#L5783)

颅相观察者凭实际见到的性情和某种骨相立下规律，随后又见到有这种骨相而没有这种性情的情形。设他对后一种情形都诉诸尚未发展的禀赋。那么同一种骨相在两人身上，一次配着实际的性情，一次配着所谓未发展的禀赋，所说的性情并不存在。凭这种骨相一律推出现实性情的原说仍不成立。

~~~text
∀(A, M : 𝒰) (marked : A → M → Prop) (actual, disposition, undeveloped : A → Prop) (m : M) . (∃(a : A) . marked(a,m) ∧ actual(a)) ⟶ (∃(a : A) . marked(a,m) ∧ ¬actual(a)) ⟶ (∀(a : A) . marked(a,m) ⟶ ¬actual(a) ⟶ disposition(a) ∧ undeveloped(a)) ⟶ (∃(a, b : A) . a ≠ b ∧ marked(a,m) ∧ marked(b,m) ∧ actual(a) ∧ disposition(b) ∧ undeveloped(b) ∧ ¬actual(b)) ∧ ¬(∀(a : A) . marked(a,m) ⟶ actual(a))
~~~

**范围**　第 337 段把立下规律所据的现实性情同反例出现后所说的空洞可能性连在一起。第 338 段说这番辩解反过来可以用来反驳所要维护的说法。m 是两次观察认定的同种骨相，disposition 属于观察者的辩解。

## 享乐中的目的及其实现

[享乐与必然性 ¶¶362–363，GW 9，199–200 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-362>)

> Einheit beider

个体要在另一个独立的自我意识里享有自己。达到了这个目的，他所看见的已是两个自我意识的统一。目的就在其实现中改变了起初那种孤立的形式。

### 0877

推论　[`theEndAttainedInEnjoyment`](../../PhilosophyLean/HegelSpiritRight.lean#L5799)

若个体在享乐中于另一个独立的自我意识里实现自己，眼前呈现的是双方的统一，而在这统一中它把自己看作普遍者，不再只是孤立的这个个别者，那么这次享乐既让它实现了自己，也使它不再以起初所求的孤立个别者的样子成为自己的对象。

~~~text
∀(A, E : 𝒰) (enjoysWith, united : A → A → E → Prop) (realized, appearsAlone, universal : A → E → Prop) . (∀(a, b : A) (e : E) . enjoysWith(a,b,e) ⟶ realized(a,e) ∧ united(a,b,e)) ⟶ (∀(a, b : A) (e : E) . united(a,b,e) ⟶ ¬appearsAlone(a,e) ∧ universal(a,e)) ⟶ (∀(a, b : A) (e : E) . enjoysWith(a,b,e) ⟶ realized(a,e) ∧ ¬appearsAlone(a,e) ∧ universal(a,e))
~~~

**范围**　第 362 段用「目的的实现本身就是目的的扬弃」说明这次经验。realized 记在他者中实现自己，appearsAlone 记只把自己作为这个独立个别者当成对象，两个谓词分承原文的两个方面。

## 作品消失时仍然得到的满足

[精神的动物王国 ¶¶413–414，GW 9，224–225 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-413>)

> in der Ohrfeige

个体做成的作品被别人毁掉。只要他还能说是自己招来了这次毁坏，消失这件事也能算在自己头上。「事情本身」又从做成的东西移到了引起毁坏的活动上。

### 0878

推论　[`satisfactionInTheVanishingWork`](../../PhilosophyLean/HegelSpiritRight.lean#L5812)

设个体做成的作品被毁，毁掉它的那些人又是个体自己惹来的。若正因为是自己招来的，作品的消失也被它算作自己的行动，并因此使自己感到满意，那么就有同一件作品，自己做成，后来毁掉，它连作品的消失也算作自己的行动，并从中得到满足。

~~~text
∀(A, W : 𝒰) (produces, provokesOthers, countsAsOwn, satisfied : A → W → Prop) (destroyed : W → Prop) (a : A) . (∃(w : W) . produces(a,w) ∧ destroyed(w) ∧ provokesOthers(a,w)) ⟶ (∀(w : W) . destroyed(w) ⟶ provokesOthers(a,w) ⟶ countsAsOwn(a,w)) ⟶ (∀(w : W) . countsAsOwn(a,w) ⟶ satisfied(a,w)) ⟶ (∃(w : W) . produces(a,w) ∧ destroyed(w) ∧ countsAsOwn(a,w) ∧ satisfied(a,w))
~~~

**范围**　第 413 段说个体挑起他人毁掉作品，在作品消失中仍能感到满意。黑格尔把这种满足比作淘气的孩子挨了耳光，觉得这一巴掌毕竟是自己招来的。countsAsOwn 的宾语是作品的消失。

## 为整个生活作准备与公有财物的分取

[审核法律的理性 ¶430，GW 9，233 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-430>)

> jedem nach seinem Bedürfnisse

黑格尔先沿着「无所有权」来想。东西无人占有，便就一时的需要拿来用。有意识者还要为整个生活打算。财物若为大家共有，就得分取。按需和均分这两种安排也就都进入了审查。

### 0879

推论　[`divisionInTheCommunityOfGoods`](../../PhilosophyLean/HegelSpiritRight.lean#L5827)

设甲乙所需各异，没有同一份额能正合两人的所需。若每人都按所需分取，甲乙分到的就不相等。若让甲乙均分，就不能使分给每人的都正合所需。

~~~text
∀(A, S : 𝒰) (fits : A → S → Prop) (share : A → S) (a, b : A) . (∀(s : S) . fits(a,s) ⟶ ¬fits(b,s)) ⟶ ((∀(x : A) . fits(x,share(x))) ⟶ share(a) ≠ share(b)) ∧ (share(a) = share(b) ⟶ ¬(∀(x : A) . fits(x,share(x))))
~~~

**范围**　第 430 段先说有意识者要为整个生活作打算，再在财物公有的设想下讨论分取。fits 取「恰如其所需」。要从按需分取推出黑格尔所说的不平等，须有甲乙所需份额不同这一条件。

**相关校读证明**　[PhG.provisionForTheWholeOfLife](../companion/PhG.md#s15)

## 所有权所含的承认和排除

[审核法律的理性 ¶431，GW 9，233–234 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-431>)

> meine Gleichheit mit allen

审查法则的理性已经把无所有权展开为需要、持久的财物和分取。黑格尔照样展开所有权，写出所有者彼此承认的关系，以及别人承认这东西归我、也就把自己排除在这东西之外的关系。

### 0880

推论　[`recognitionAndExclusionInProperty`](../../PhilosophyLean/HegelSpiritRight.lean#L5842)

甲所有的一件物，别人承认它属于甲，同时把自己排除在这件物之外。若这种承认蕴含甲同承认者的平等，那么有别于甲的乙便同甲平等，又把自己排除在物之外。若把这里的平等理解成不容这种排除，两项规定便相抵。

~~~text
∀(A, O : 𝒰) (owns, excluded : A → O → Prop) (acknowledges : A → A → O → Prop) (equalStanding : A → A → Prop) (a, b : A) (o : O) . a ≠ b ⟶ owns(a,o) ⟶ (∀(x : A) . x ≠ a ⟶ owns(a,o) ⟶ acknowledges(x,a,o) ∧ excluded(x,o)) ⟶ (∀(x : A) . acknowledges(x,a,o) ⟶ equalStanding(a,x)) ⟶ (equalStanding(a,b) ∧ excluded(b,o)) ∧ ((∀(x : A) . equalStanding(a,x) ⟶ ¬excluded(x,o)) ⟶ False)
~~~

**范围**　第 431 段把我受到承认所包含的平等称为排除的反面。式中 equalStanding 所说的平等在人与人之间，excluded 所说的排除涉及这一件物。末项把使两层规定相抵的读法单列出来。

## 寄存物与看法的改变

[审核法律的理性 ¶437，GW 9，236–237 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-437>)

> ein Depositum bei mir gemacht

把自己的东西送给别人，原先看作自己的也就改看作别人的。黑格尔说，看法这样变动本身并无矛盾，反过来改也一样。寄存却已经以东西属于别人为根据。把这项归属也交给看法来决定，连寄存本身也就动摇了。

### 0881

推论　[`changeOfViewAboutADeposit`](../../PhilosophyLean/HegelSpiritRight.lean#L5857)

寄存物原属他人。设保管者已不把它看作别人的，因而据为己有同他改过的看法相合，但扣下别人的财物归自己却违背原有的归属。在这次寄存中，物原属他人，扣下它同新看法相合，仍然违背所有关系。可见同自己的看法相合不足以保证尊重这项归属。

~~~text
∀(D : 𝒰) (deposit, belongsToOther, treatsAsOthers, keeps, consistentWithView, respectsTitle : D → Prop) . (∀(x : D) . deposit(x) ⟶ belongsToOther(x)) ⟶ (∀(x : D) . keeps(x) ⟶ ¬treatsAsOthers(x) ⟶ consistentWithView(x)) ⟶ (∀(x : D) . belongsToOther(x) ⟶ keeps(x) ⟶ ¬respectsTitle(x)) ⟶ (∃(x : D) . deposit(x) ∧ keeps(x) ∧ ¬treatsAsOthers(x)) ⟶ (∃(x : D) . belongsToOther(x) ∧ consistentWithView(x) ∧ ¬respectsTitle(x)) ∧ ¬(∀(x : D) . consistentWithView(x) ⟶ respectsTitle(x))
~~~

**范围**　第 437 段举把自己的东西送给别人的例子，说明改换看法本身没有矛盾，接着说他人的所有是这里既有的根据。keeps 指保管者据为己有，consistentWithView 只就他改换以后的看法说。

## 安葬使亲属承担死者身上的最后行动

[伦理世界 ¶¶452–453，GW 9，244–245 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-452>)

> das reine Sein, der Tod

死亡是个体为共同体所能作的最后一件事，又会作为自然事件发生在他身上。亲属在这里接手，亲自去做原要由自然的力量完成的事情。

### 0882

推论　[`theFamilyTakesOverTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L5875)

死者自然终结，形体的毁坏不可免。设亲属为他安葬，因毁坏不可免便自己承担了这一行动，从而在死者的终局中加入有意识的活动。若这样承担使死者上升为普遍的个体，那么同一终局既是死者的自然终结，也由亲属自觉承担，死者由此上升为普遍的个体。

~~~text
∀(A, E : 𝒰) (kin : A → A → Prop) (naturalEnd, necessaryDissolution, raised : A → E → Prop) (buries, takesOver : A → A → E → Prop) (consciousAct : A → E → Prop) (r, d : A) (e : E) . kin(r,d) ⟶ naturalEnd(d,e) ⟶ necessaryDissolution(d,e) ⟶ buries(r,d,e) ⟶ (∀(x, y : A) (t : E) . kin(x,y) ⟶ buries(x,y,t) ⟶ necessaryDissolution(y,t) ⟶ takesOver(x,y,t)) ⟶ (∀(x, y : A) (t : E) . takesOver(x,y,t) ⟶ consciousAct(x,t)) ⟶ (∀(x, y : A) (t : E) . naturalEnd(y,t) ⟶ takesOver(x,y,t) ⟶ consciousAct(x,t) ⟶ raised(y,t)) ⟶ naturalEnd(d,e) ∧ takesOver(r,d,e) ∧ consciousAct(r,e) ∧ raised(d,e)
~~~

**范围**　第 452 段先说亲属把死者从毁坏中夺回，随即用「或者说得更好些」改成亲属自己承担毁坏的行动。e 指死者归于纯粹存在这一过程，亲属所做的是安葬。

## 从已做成的事承认过错

[伦理行动 ¶¶469–471，GW 9，255–256 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-470>)

> es muß seine Schuld anerkennen

儿子杀了侮辱他的人，事后才认出那是父亲。安提戈涅事前已经知道禁令。黑格尔仍写她从所受的痛苦承认犯过。承认在这里涉及对方的法也有其现实的效力。

### 0883

推论　[`acknowledgingTheInjuredLaw`](../../PhilosophyLean/HegelSpiritRight.lean#L5892)

行动者事先知道对立的法，却把它看作强力。设她所做的事侵犯这项法，也由此显出它的现实力量。若行动者必须承认行动所显出的这项法也是自己的法，侵犯自己的法又须承认自己的过错，那么她事先知道而曾看作强力的那项法，正是事后所承认的法。她也须承认自己在这件事上的过错。

~~~text
∀(A, L, D : 𝒰) (knowsBefore, regardsAsForce, ownsAsLaw : A → L → Prop) (does, acknowledgesGuilt : A → D → Prop) (injures, revealsPower : D → L → Prop) (a : A) (l : L) (d : D) . knowsBefore(a,l) ⟶ regardsAsForce(a,l) ⟶ does(a,d) ⟶ injures(d,l) ⟶ (∀(x : D) (m : L) . injures(x,m) ⟶ revealsPower(x,m)) ⟶ (∀(b : A) (x : D) (m : L) . does(b,x) ⟶ revealsPower(x,m) ⟶ ownsAsLaw(b,m)) ⟶ (∀(b : A) (x : D) (m : L) . does(b,x) ⟶ injures(x,m) ⟶ ownsAsLaw(b,m) ⟶ acknowledgesGuilt(b,x)) ⟶ knowsBefore(a,l) ∧ regardsAsForce(a,l) ∧ ownsAsLaw(a,l) ∧ acknowledgesGuilt(a,d)
~~~

**范围**　第 469 段先举儿子杀死侮辱他的人，却不知对方是父亲。第 470 段转到安提戈涅，她已经知道自己将违反的禁令。knowsBefore 指预先知道，ownsAsLaw 指在行动做成之后承认对立面也属于自身的伦理本质。

## 兄弟对同一执掌权的要求

[伦理行动 ¶473，GW 9，256–257 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-473>)

> zweier Brüder

兄弟离开家庭，同样有资格进入共同体的生活。民族精神的政府要由一个个体来体现，这就使两个同有根据的要求无法一同实现。

### 0884

推论　[`equalRightOfTheBrothers`](../../PhilosophyLean/HegelSpiritRight.lean#L5908)

兄弟二人出生有先后，兄长有理由要求执政。若先后使二人有别，在他们进入伦理生活时却不给任何一人优先的权利，因而兄长有理由提出的要求，弟弟也同样有理由提出，而政府的执掌者只能有一人，那么弟弟也有同等权利要求执政，两人的要求却不能都成为现实。

~~~text
∀(A : 𝒰) (brothers, earlier, equalRight : A → A → Prop) (claims, governs : A → Prop) (a, b : A) . brothers(a,b) ⟶ earlier(a,b) ⟶ claims(a) ⟶ (∀(x, y : A) . earlier(x,y) ⟶ x ≠ y) ⟶ (∀(x, y : A) . brothers(x,y) ⟶ earlier(x,y) ⟶ equalRight(x,y)) ⟶ (∀(x, y : A) . equalRight(x,y) ⟶ claims(x) ⟶ claims(y)) ⟶ (∀(x, y : A) . governs(x) ⟶ governs(y) ⟶ x = y) ⟶ equalRight(a,b) ∧ claims(b) ∧ ¬(∀(x : A) . claims(x) ⟶ governs(x))
~~~

**范围**　第 473 段说政府是民族精神单一的自我，容不下双重的个体性。这里把这一点明列为条件。claims 指有根据的要求，governs 指现实执掌。

## 拒绝安葬损及城邦的力量

[伦理行动 ¶¶473–474，GW 9，257–258 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-474>)

> die Pietät der Familie

政府以保卫和攻打城邦来区别两兄弟。它不肯把最后的敬礼给其中一人，恰好毁伤了给自己以力量的家庭敬爱。未归入地下的死者也在地上找到报复的力量。

### 0885

推论　[`denialOfTheLastHonour`](../../PhilosophyLean/HegelSpiritRight.lean#L5923)

在两兄弟互相毁灭以后，共同体以其中一人曾进攻自己为由，拒绝给他最后的荣誉。若这样做侵犯了家族对死者的敬奉，而共同体的力量恰以这种敬奉为根基，那么政府拒绝给进攻者最后的荣誉，便在侵犯家族义务的同时损伤了自己力量的根基。

~~~text
∀(C, A : 𝒰) (attacks : A → C → Prop) (deniesHonour, violatesPiety : C → A → Prop) (restsOnPiety, underminesItself : C → Prop) (city : C) (brother : A) . attacks(brother,city) ⟶ restsOnPiety(city) ⟶ (∀(a : A) . attacks(a,city) ⟶ deniesHonour(city,a)) ⟶ (∀(a : A) . deniesHonour(city,a) ⟶ violatesPiety(city,a)) ⟶ (∀(a : A) . restsOnPiety(city) ⟶ violatesPiety(city,a) ⟶ underminesItself(city)) ⟶ deniesHonour(city,brother) ∧ violatesPiety(city,brother) ∧ underminesItself(city)
~~~

**范围**　第 473 段从人法一面交代政府对两人的不同处置。第 474 段转到公开的精神如何失去自己的根基。deniesHonour 只取这次拒绝安葬的处罚，后文另述遭尸骸玷污祭坛的其他共同体起而报复。

## 对国家权力与财富先后作出的判断

[教化及其现实王国 ¶¶496–498，GW 9，271–272 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-497>)

> in der Staatsmacht

意识从自己能否作为个别者享用和活动来看，又从使众人工作得以维系的普遍性来看。对国家权力和财富的好坏判断，都随它取作尺度的那个方面而变。

### 0886

推论　[`twoJudgmentsOfStateAndWealth`](../../PhilosophyLean/HegelSpiritRight.lean#L5939)

从个别的自为存在看，国家权力使个别行动服从，财富让自己得到享用，意识在前者看到自己的反面，在后者找到自己。从普遍本质看，意识在国家权力中找到自己，在财富的享用中看到自己的反面。若凡从中找到自己的便判为善，看到自己反面的便判为恶，那么前一次判国家权力为恶、财富为善，后一次判国家权力为善、财富为恶。

~~~text
∀(P, S : 𝒰) (findsSelf, findsOpposite, good, bad : S → P → Prop) (individual, substantial : S) (state, wealth : P) . findsOpposite(individual,state) ⟶ findsSelf(individual,wealth) ⟶ findsSelf(substantial,state) ⟶ findsOpposite(substantial,wealth) ⟶ (∀(s : S) (p : P) . findsSelf(s,p) ⟶ good(s,p)) ⟶ (∀(s : S) (p : P) . findsOpposite(s,p) ⟶ bad(s,p)) ⟶ (bad(individual,state) ∧ good(individual,wealth)) ∧ (good(substantial,state) ∧ bad(substantial,wealth))
~~~

**范围**　第 496 段先说出判断的根据。第 497–498 段分别交代从服从和享用、从公共活动的组织与个别享用的短暂性所得的判断。S 指意识取自己的哪一方面作尺度。

## 从所评之物转到评判者的行动

[教化及其现实王国 ¶¶499–501，GW 9，272–273 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-500>)

> als Wohltäter anerkennt

现实的自我意识既有自己的个别生活，又有普遍的本质。黑格尔接着看它在国家权力与财富里是否认出自身。这时服役、感恩、憎恨与轻视都成了判断的内容。

### 0887

推论　[`judgingTheRelationItself`](../../PhilosophyLean/HegelSpiritRight.lean#L5954)

高贵意识在国家权力和财富中都找到自身，卑贱意识则坚持两者都同自己不相等。若从公共权力中找到自己便服役，从财富中找到自己便感到应当致谢，在公共权力中看到自己的反面便憎恨它，在财富中看到自己的反面便轻视它，那么高贵意识服役并感恩，卑贱意识憎恨统治权力并轻视自己所享用的财富。

~~~text
∀(A, P : 𝒰) (findsSelf, findsOpposite, serves, thanks, hates, despises : A → P → Prop) (noble, base : A → Prop) (state, wealth : P) . (∀(a : A) . noble(a) ⟶ findsSelf(a,state) ∧ findsSelf(a,wealth)) ⟶ (∀(a : A) . base(a) ⟶ findsOpposite(a,state) ∧ findsOpposite(a,wealth)) ⟶ (∀(a : A) . findsSelf(a,state) ⟶ serves(a,state)) ⟶ (∀(a : A) . findsSelf(a,wealth) ⟶ thanks(a,wealth)) ⟶ (∀(a : A) . findsOpposite(a,state) ⟶ hates(a,state)) ⟶ (∀(a : A) . findsOpposite(a,wealth) ⟶ despises(a,wealth)) ⟶ (∀(a : A) . noble(a) ⟶ serves(a,state) ∧ thanks(a,wealth)) ∧ (∀(a : A) . base(a) ⟶ hates(a,state) ∧ despises(a,wealth))
~~~

**范围**　第 499 段转而判断意识自身与这两种力量的关系，实际意识兼有自为存在和普遍本质这两个环节。第 500 段的 thanks 指向施惠者致谢。第 501 段还说卑贱意识爱财富又轻视它。

## 信仰中的共同体及其活动

[启蒙与迷信的斗争 ¶549，GW 9，297–298 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-549>)

> der Geist der Gemeinde

启蒙说信仰所朝向的本质出于意识自己的活动。黑格尔在这一说法中认出了共同体的活动，又特意改写了它同信仰的对象之间的关系。

### 0888

推论　[`activityOfTheCommunity`](../../PhilosophyLean/HegelSpiritRight.lean#L5975)

若绝对本质作为共同体的精神，包含由共同体的意识产生出来这一面，同时又是自在自为的，而产生这一面须有共同体的活动，自在自为又使共同体的活动不能成为唯一根据，那么这种精神必有共同体的活动参与，活动却并非它的唯一根据。若缺少共同体的活动，也就说不上是共同体的精神。

~~~text
∀(E, A : 𝒰) (asSpirit : E → Prop) (produces, acts, soleGround : A → E → Prop) (alsoInItself : E → Prop) (community : A) . (∀(e : E) . asSpirit(e) ⟶ produces(community,e) ∧ alsoInItself(e)) ⟶ (∀(e : E) . produces(community,e) ⟶ acts(community,e)) ⟶ (∀(e : E) . alsoInItself(e) ⟶ ¬soleGround(community,e)) ⟶ (∀(e : E) . asSpirit(e) ⟶ acts(community,e) ∧ ¬soleGround(community,e)) ∧ (∀(e : E) . ¬acts(community,e) ⟶ ¬asSpirit(e))
~~~

**范围**　第 549 段先写「只通过」意识的产生，随即改口说「或者毋宁说，不能没有」这种产生。soleGround 取本段所说的唯一根据。产生所涉及的是本质作为共同体的精神这一规定。

## 禁食、意向与实际的舍弃

[启蒙与迷信的斗争 ¶¶569–571，GW 9，308–310 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-570>)

> es ist zu naiv zu fasten

启蒙指出，少吃一顿饭还达不到从一切享用中独立出来的目的。黑格尔接着转向启蒙自己所推重的内在意向，指出只留意向，恰好省去了把它做出来这一步。

### 0889

推论　[`theScopeOfRenunciation`](../../PhilosophyLean/HegelSpiritRight.lean#L5990)

设要表明已经摆脱享用的支配，须解除依恋，也须实际实行这种解脱。若舍弃一次享用仍留下根深蒂固的欲求，那么虽有这个目的，禁食这件事还没有表明已达到所求的自由。若只看内在意向又省去了实际实行这一步，那么即使意向如此，也还没有表明已达到自由。

~~~text
∀(A, E : 𝒰) (renounces, merelyParticular : A → E → Prop) (aims, remainsAttached, showsFreedom, intentionAlone, carriedOut : A → Prop) . (∀(a : A) (e : E) . renounces(a,e) ⟶ merelyParticular(a,e) ⟶ remainsAttached(a)) ⟶ (∀(a : A) . showsFreedom(a) ⟶ ¬remainsAttached(a) ∧ carriedOut(a)) ⟶ (∀(a : A) . intentionAlone(a) ⟶ ¬carriedOut(a)) ⟶ (∀(a : A) (e : E) . aims(a) ⟶ renounces(a,e) ⟶ merelyParticular(a,e) ⟶ aims(a) ∧ remainsAttached(a) ∧ ¬showsFreedom(a)) ∧ (∀(a : A) . aims(a) ⟶ intentionAlone(a) ⟶ aims(a) ∧ ¬carriedOut(a) ∧ ¬showsFreedom(a))
~~~

**范围**　第 570 段是启蒙批评信仰者禁食的手段与目的不相称。第 571 段是黑格尔指出启蒙突出意向，反而省去实际的解脱。这里把两段放回「表明自己已自由」这同一目的来读。merelyParticular 限定舍弃只及于个别享用。

## 获胜的一派与怀疑的效力

[绝对自由与恐怖 ¶591，GW 9，320 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-591>)

> Verdächtigwerden

政府所意愿和实行的事情有确定的内容。绝对自由原来把政府当作普遍意志集中处，它在行动中却显为获胜的一派。对它的反对还只在意图里，政府的反应已经落在这个人的实存上。

### 0890

推论　[`governmentAsTheVictoriousFaction`](../../PhilosophyLean/HegelSpiritRight.lean#L6012)

若政府必实行一项确定的安排，因而排除其余个体，显出特定意志，这两面使它显为一派，就能指出使它显为一派的那次行动。再设同它对立的意志还只有意图，未见外在的罪证，而在这种情形下执政的一派使怀疑发生判罪的效力，那么受怀疑的反对者虽没有外在罪证，也已经受到有罪的处置。

~~~text
∀(G, D, A : 𝒰) (governs, faction : G → Prop) (orders, excludes, particularWill : G → D → Prop) (opposes, intentionOnly, outwardGround, suspected, treatedAsGuilty : G → A → Prop) . (∀(g : G) . governs(g) ⟶ (∃(d : D) . orders(g,d))) ⟶ (∀(g : G) (d : D) . orders(g,d) ⟶ excludes(g,d) ∧ particularWill(g,d)) ⟶ (∀(g : G) (d : D) . excludes(g,d) ⟶ particularWill(g,d) ⟶ faction(g)) ⟶ (∀(g : G) (a : A) . governs(g) ⟶ opposes(g,a) ⟶ intentionOnly(g,a)) ⟶ (∀(g : G) (a : A) . intentionOnly(g,a) ⟶ ¬outwardGround(g,a)) ⟶ (∀(g : G) (a : A) . faction(g) ⟶ opposes(g,a) ⟶ ¬outwardGround(g,a) ⟶ suspected(g,a) ⟶ treatedAsGuilty(g,a)) ⟶ (∀(g : G) . governs(g) ⟶ faction(g) ∧ (∃(d : D) . orders(g,d) ∧ excludes(g,d) ∧ particularWill(g,d)) ∧ (∀(a : A) . opposes(g,a) ⟶ suspected(g,a) ⟶ ¬outwardGround(g,a) ∧ treatedAsGuilty(g,a)))
~~~

**范围**　第 591 段说政府已有现实行动，面对的反对意志却还只在意图里。怀疑取得判罪的效力，是黑格尔在绝对自由这一节进一步写出的关系。这里把它单列为前提。treatedAsGuilty 只说实际处置。

## 完善的道德被放到现实之外

[道德世界观 ¶¶612–615，GW 9，331–332 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-614>)

> als die vollendete Moralität

道德意识先从自己现实存在出发，按纯粹义务来衡量现实，又只肯把完善的道德承认为道德现实。它由此走到一个在现实之外却应当是现实的对象。

### 0891

推论　[`actualityAndTheDemandForPerfection`](../../PhilosophyLean/HegelSpiritRight.lean#L6036)

设现实的自我意识还处在义务与现实的不和谐之中，而完善就要求和谐，那么没有完善的现实自我意识。再加上只有完善才算道德这一条件，就连现实的道德自我意识也没有了，同起初所说有现实的道德自我意识相抵。

~~~text
∀(A : 𝒰) (actual, moral, perfect, harmonious : A → Prop) . (∀(a : A) . actual(a) ⟶ ¬harmonious(a)) ⟶ (∀(a : A) . perfect(a) ⟶ harmonious(a)) ⟶ ¬(∃(a : A) . actual(a) ∧ perfect(a)) ∧ ((∀(a : A) . moral(a) ⟶ perfect(a)) ⟶ ¬(∃(a : A) . actual(a) ∧ moral(a)))
~~~

**范围**　第 612 段先给出起点。第 613 段以纯粹义务为准才从没有完善推到没有道德的现实。第 615 段恢复起点时加上了「只在表象中」这一限定。

## 个别行动与至善

[移置 ¶¶618–621，GW 9，333–335 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-620>)

> der absolute Zweck

个别行动做成了，就把道德目的带进现实。若已实现的至善使自然全都合乎道德法则，改变现状的那种道德行动也就失去了必要的条件。

### 0892

推论　[`actionAndTheHighestGood`](../../PhilosophyLean/HegelSpiritRight.lean#L6051)

已有一项道德行动完成，完成的行动使这项目的同现实的和谐当下呈现。若道德行动须有违背道德法则的东西有待改变，而至善实现时自然已经合乎道德法则，那么在个别行动中已有当下的和谐，在至善实现的状态中却不再有这种道德行动。

~~~text
∀(D, S : 𝒰) (accomplished, presentHarmony : D → Prop) (highestGood, requiresChange, moralAction : S → Prop) . (∃(d : D) . accomplished(d)) ⟶ (∀(d : D) . accomplished(d) ⟶ presentHarmony(d)) ⟶ (∀(s : S) . moralAction(s) ⟶ requiresChange(s)) ⟶ (∀(s : S) . highestGood(s) ⟶ ¬requiresChange(s)) ⟶ (∃(d : D) . accomplished(d) ∧ presentHarmony(d)) ∧ (∀(s : S) . highestGood(s) ⟶ ¬moralAction(s))
~~~

**范围**　第 618 段从已完成的行动说目的和现实的统一。第 620 段说若自然本已合乎道德法则，再扬弃现有的东西反会破坏法则。D 指个别行动，S 指世界的状态，两处和谐所及的范围有别。

## 道德侍从看见的动机

[恶及其宽恕 ¶¶665–666，GW 9，358–359 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-665>)

> Helden für den Kammerdiener

行动也给行动者带来名声，给他以自己的感受。评判者取出行动里总有的这个个别方面，便把它说成行动的动机。黑格尔把这种眼光称作道德侍从的眼光。

### 0893

推论　[`theValetOfMorality`](../../PhilosophyLean/HegelSpiritRight.lean#L6065)

若每个具体行动都有可以当作义务来看的方面，也有行动者个人参与的一面，个人在自己做的事情中享有自我感受，那么评判者只要把这种享受一概说成求自己的幸福，便能给每个行动安上这种动机，哪怕它也可从义务一面来看。若他还从名声说到好名，那么遇到伴有名声的行动，便又会说它出于好名。

~~~text
∀(D, A : 𝒰) (acts : A → D → Prop) (dutyAspect, particular, selfEnjoyment, fame, ascribedHappiness, ascribedAmbition : D → Prop) . (∀(a : A) (d : D) . acts(a,d) ⟶ dutyAspect(d) ∧ particular(d)) ⟶ (∀(a : A) (d : D) . acts(a,d) ⟶ particular(d) ⟶ selfEnjoyment(d)) ⟶ (∀(d : D) . selfEnjoyment(d) ⟶ ascribedHappiness(d)) ⟶ (∀(d : D) . particular(d) ⟶ fame(d) ⟶ ascribedAmbition(d)) ⟶ (∀(a : A) (d : D) . acts(a,d) ⟶ dutyAspect(d) ∧ selfEnjoyment(d) ∧ ascribedHappiness(d) ∧ (fame(d) ⟶ ascribedAmbition(d)))
~~~

**范围**　第 665 段先说评判者不能否认行动可以从义务来看，接着举出名声和自我感受的例子。dutyAspect 记行动可从义务一面来考察，ascribedHappiness 和 ascribedAmbition 记道德侍从的归因。行动者真实的动机留在这里的判断之外。

## 硬心拒绝回应坦白

[恶及其宽恕 ¶¶666–667，GW 9，359–360 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-667>)

> in der Rede seines Urteils

评判者以自己的话说出内心对义务的确信，却只按对方已经做成的事来定他，拒绝听取对方从行动返回自身的那句话。两人之间还剩下的不平等在这里产生。

### 0894

推论　[`refusalOfTheConfession`](../../PhilosophyLean/HegelSpiritRight.lean#L6080)

甲说出坦白，乙作出评判。乙承认自己的判断之辞能表明内在确信，却不承认甲已在言辞中作出放弃。若坦白确已放下行动者孤立的自为存在，而且一贯看待这两次发言就应当也承认坦白成就的放弃，那么甲虽已放弃，乙仍拒绝承认，乙对这两次发言的看待也就不一致。

~~~text
∀(A, U : 𝒰) (confession, judgment : A → U → Prop) (acknowledges : A → U → Prop) (relinquishes : A → U → Prop) (sameMeasure : A → Prop) (a, b : A) (u, v : U) . confession(a,u) ⟶ judgment(b,v) ⟶ acknowledges(b,v) ⟶ ¬acknowledges(b,u) ⟶ (∀(x : A) (w : U) . confession(x,w) ⟶ relinquishes(x,w)) ⟶ (∀(x, y : A) (w, z : U) . sameMeasure(y) ⟶ judgment(y,z) ⟶ acknowledges(y,z) ⟶ relinquishes(x,w) ⟶ acknowledges(y,w)) ⟶ relinquishes(a,u) ∧ ¬acknowledges(b,u) ∧ ¬sameMeasure(b)
~~~

**范围**　第 667 段写评判者拒绝作出相应的坦白。sameMeasure 限于这两次发言体现各自内在态度的效力。这里把黑格尔据以判定硬心自相矛盾的要求明列出来。

## 评判者在坦白者身上看见自己

[恶及其宽恕 ¶¶669–670，GW 9，360–361 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-669>)

> durch die Anschauung seiner selbst im Anderen

行动者已经放下自己对那一次行动的坚持，作为普遍者站在评判者面前。黑格尔由普遍的意识在对方身上认出自己，说明它怎样也能放下自己作出的那个判断。

### 0895

推论　[`theJudgeRecognizesItself`](../../PhilosophyLean/HegelSpiritRight.lean#L6095)

沿用第 862 项写和解的条件。若行动者放下对自己行动的片面坚持，评判者便在他身上认出自己，因而宽恕他，那么甲向乙坦白后，乙就在甲身上认出自己，宽恕甲，放下自己的判断。两人由此彼此承认。

~~~text
∀(A : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes, seesSelfIn : A → A → Prop) (a, b : A) . (∀(x, y : A) . confesses(x,y) ⟶ givesUpDeed(x,y)) ⟶ (∀(y, x : A) . pardons(y,x) ⟶ givesUpJudgment(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ recognizes(x,y) ∧ recognizes(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ seesSelfIn(y,x)) ⟶ (∀(y, x : A) . seesSelfIn(y,x) ⟶ pardons(y,x)) ⟶ confesses(a,b) ⟶ seesSelfIn(b,a) ∧ pardons(b,a) ∧ givesUpJudgment(b,a) ∧ recognizes(a,b) ∧ recognizes(b,a)
~~~

**范围**　第 670 段说，行动者放下自己特殊的现实性，把自己呈现为普遍者，普遍的意识因而在这里认出自己。这里取硬心破裂这一步。第 667 段的拒绝尚未经过这种自我认识。

## 一种表象成为宗教规定的条件

[宗教导论与自然宗教 ¶¶681–684，GW 9，366–370 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-681>)

> welche Bestimmtheit

读者回看各种宗教形态，可以在一种宗教里找到另一种的表象。黑格尔要进一步看，精神自己借哪一种形态认识自己的本质，又在怎样的现实生活中证实它。

### 0896

推论　[`religionAndItsDeterminingShape`](../../PhilosophyLean/HegelSpiritRight.lean#L6112)

若一种形态要成为某一宗教的原则，须经它的现实精神证实，现实精神本身也就须具有这种规定，那么只要在某一宗教里有一项表象出现，而相应的规定并未在现实精神中实现，就有在这宗教中出现却未得到证实、也未成为其原则的表象。可见仅仅出现还不足以成为原则。

~~~text
∀(R, F : 𝒰) (occurs, enacted, principle, borneOut : R → F → Prop) . (∀(r : R) (f : F) . principle(r,f) ⟶ borneOut(r,f)) ⟶ (∀(r : R) (f : F) . borneOut(r,f) ⟶ enacted(r,f)) ⟶ (∃(r : R) (f : F) . occurs(r,f) ∧ ¬enacted(r,f)) ⟶ (∃(r : R) (f : F) . occurs(r,f) ∧ ¬borneOut(r,f) ∧ ¬principle(r,f)) ∧ ¬(∀(r : R) (f : F) . occurs(r,f) ⟶ principle(r,f))
~~~

**范围**　第 681 段把对我们而言所含的各形态同精神自己据以知道本质的形态分开。第 684 段举他所谓「东方宗教」中的神成为人为例，认为相应的和解尚未实现。存在前提依黑格尔的说法列出，这个史实判断没有在这里得到独立论证。

## 工匠制作会说话的形象

[从工匠到艺术宗教 ¶¶696–699，GW 9，375–376 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-698>)

> Der Geist ist Künstler

工匠把自然形态与自我意识的形态结合起来。作品一度说出艰深的智慧，内在意义同表达它的外形还彼此为谜。等到精神从自己给自己以相应的形态，工匠就走到了艺术家的位置。

### 0897

推论　[`theArtificerMeetsAnExpressiveInterior`](../../PhilosophyLean/HegelSpiritRight.lean#L6127)

设工匠在这件作品中结合自然形态与自觉的形态。若这样结合的形象开始自己说出内在的意义，制作者在自己所做的作品中便遇到一个也有自我意识的内心，而这一相遇使工匠成为艺术家，那么工匠就在自己的制作中遇到了能自行表达的内心，由此成为艺术家。

~~~text
∀(A, W : 𝒰) (makes, encounters : A → W → Prop) (combines, expressesItself : W → Prop) (artist : A → Prop) (a : A) . (∃(w : W) . makes(a,w) ∧ combines(w)) ⟶ (∀(w : W) . combines(w) ⟶ expressesItself(w)) ⟶ (∀(x : A) (w : W) . makes(x,w) ⟶ expressesItself(w) ⟶ encounters(x,w)) ⟶ (∀(x : A) (w : W) . encounters(x,w) ⟶ artist(x)) ⟶ artist(a) ∧ (∃(w : W) . makes(a,w) ∧ expressesItself(w) ∧ encounters(a,w))
~~~

**范围**　第 697 段说混合的形象道出艰深的智慧，第 698 段称这一相遇为精神遇到精神。combines 限于黑格尔接合第 695–696 段两种呈现方式所得的作品。

## 祭品与共同的宴饮

[艺术宗教，抽象艺术作品 ¶¶717–718，GW 9，383–384 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-718>)

> zum Mahle

祭献要把财物献给神。黑格尔从作祭品的牲畜、果实说到神的自我给予，又顺着备餐的细节，写出祭献者在舍弃自己财物之际所享用的东西。

### 0898

推论　[`offeringAndTheSacrificialMeal`](../../PhilosophyLean/HegelSpiritRight.lean#L6143)

在为宴饮作准备的献祭中，祭献者献出财物，放下对它的占有要求，神圣本质也已经在这份祭品里给了自己一个实存。若把祭品备作餐食而加以享用，使祭献者在享用中意识到自己同本质的统一，那么同一祭品既经过献出和舍弃，又被享用，祭献者在其中自知同本质相合。

~~~text
∀(A, O : 𝒰) (offers, relinquishes, prepares, enjoys, knowsUnity : A → O → Prop) (embodied : O → Prop) (a : A) . (∃(x : O) . offers(a,x) ∧ prepares(a,x)) ⟶ (∀(x : O) . offers(a,x) ⟶ relinquishes(a,x) ∧ embodied(x)) ⟶ (∀(x : O) . prepares(a,x) ⟶ enjoys(a,x)) ⟶ (∀(x : O) . embodied(x) ⟶ enjoys(a,x) ⟶ knowsUnity(a,x)) ⟶ (∃(x : O) . offers(a,x) ∧ relinquishes(a,x) ∧ embodied(x) ∧ enjoys(a,x) ∧ knowsUnity(a,x))
~~~

**范围**　第 718 段先从牲畜、果实说神圣本质已经作出献身。黑格尔另说地下的抽象本质所得的祭物会整个交出。这里取把可用部分留下来备餐的另一种祭献，enjoys 只取对该部分的享用。

## 史诗复述神与人的同一行动

[艺术宗教，精神的艺术作品 ¶¶729–731，GW 9，389–391 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-730>)

> die Handlung überflüssigerweise

神以个体的面貌进入史诗，便也有主动作为。于是英雄自己所做的事又由神来做。黑格尔在同一行动的两次叙述里看到两边都能独立行动，又各自显得多余。

### 0899

推论　[`oneDeedOfGodsAndMortals`](../../PhilosophyLean/HegelSpiritRight.lean#L6159)

史诗把同一行动既写作凡人承担的事业，又写作神的支配，双方都显得完全从自己出发而行动。若从人的主动看，神的干预显为多余，从神的主动看，人的辛劳又显为白费，那么史诗在说人神都作了同一件事时，也就让双方的努力分别在另一种叙述中显得多余。

~~~text
∀(D : 𝒰) (epic, undertakenByMortals, directedByGods, ownHumanAct, ownDivineAct, humanEffortRedundant, divineEffortRedundant : D → Prop) . (∀(d : D) . epic(d) ⟶ undertakenByMortals(d) ∧ directedByGods(d)) ⟶ (∀(d : D) . undertakenByMortals(d) ⟶ ownHumanAct(d)) ⟶ (∀(d : D) . directedByGods(d) ⟶ ownDivineAct(d)) ⟶ (∀(d : D) . ownHumanAct(d) ⟶ divineEffortRedundant(d)) ⟶ (∀(d : D) . ownDivineAct(d) ⟶ humanEffortRedundant(d)) ⟶ (∀(d : D) . epic(d) ⟶ ownHumanAct(d) ∧ ownDivineAct(d) ∧ divineEffortRedundant(d) ∧ humanEffortRedundant(d))
~~~

**范围**　第 730 段先说普遍的力量取得个体形态，由此也有了行动的原则。ownHumanAct 与 ownDivineAct 记两边各以主动者的面貌出现。多余是黑格尔对史诗分派同一行动方式的评语。

## 悲剧行动中显露的另一方

[艺术宗教，精神的艺术作品 ¶¶736–738，GW 9，393–395 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-737>)

> dem Wissen nach

从行动的内容看，是家庭和国家各自的力量。从行动者所知来看，又有显露和隐蔽的区别。行动实行其中一方，便把另一方也唤醒，使它从隐蔽处显现。

### 0900

推论　[`disclosureInTragicAction`](../../PhilosophyLean/HegelSpiritRight.lean#L6177)

沿用第 857 项中两项法则相连而行动履行一方、侵犯另一方的说明。设悲剧人物按自己的性格只知道其中一种力量，另一种原来隐而不见，而受侵犯的力量一经唤起便会显出。那么人物所知的法在行动中得以实行，原先隐而不见的力量又在同一次行动中受侵犯，由此显出自己。

~~~text
∀(D, L : 𝒰) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils, injures, rouses, known, hidden, revealed : D → L → Prop) (d : D) (l, m : L) . united(l,m) ⟶ executesAgainst(d,l,m) ⟶ (∀(x : D) (a, b : L) . executesAgainst(x,a,b) ⟶ fulfils(x,a) ∧ injures(x,b)) ⟶ (∀(x : D) (a, b : L) . united(a,b) ⟶ fulfils(x,a) ⟶ injures(x,b) ⟶ rouses(x,b)) ⟶ known(d,l) ⟶ hidden(d,m) ⟶ (∀(x : D) (b : L) . rouses(x,b) ⟶ revealed(x,b)) ⟶ (known(d,l) ∧ fulfils(d,l)) ∧ (hidden(d,m) ∧ injures(d,m) ∧ revealed(d,m))
~~~

**范围**　第 736 段明说回到伦理实体的内容，指家庭和国家的两种力量。第 737 段再就知识说显露和隐蔽。第 738 段在行动中写出转变。hidden 取行动前，revealed 取行动唤起另一方之时。

## 神的初次显现与共同体的精神生活

[启示宗教 ¶¶763–766，GW 9，407–409 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-765>)

> der wahre Inhalt

黑格尔回顾神显现为一个现实的人。这一个人的直接显现消逝了，共同体在自己的活动中才把它知道为精神。若只追溯初次显现时的话，恰把后来展开的生活拆掉了。

### 0901

推论　[`theFirstAppearanceAndTheLifeOfSpirit`](../../PhilosophyLean/HegelSpiritRight.lean#L6192)

若把精神的生活还原为起初的直接显现就抽去了共同体对自己表象的活动，而理解这种生活须保留这一活动，把握精神的概念又须理解这种生活，那么这样的还原既没有把握共同体中精神的生活，也没有把握精神的概念。

~~~text
∀(A : 𝒰) (reducesToOrigin, retainsCommunityActivity, graspsLife, graspsConcept : A → Prop) . (∀(a : A) . reducesToOrigin(a) ⟶ ¬retainsCommunityActivity(a)) ⟶ (∀(a : A) . graspsLife(a) ⟶ retainsCommunityActivity(a)) ⟶ (∀(a : A) . graspsConcept(a) ⟶ graspsLife(a)) ⟶ (∀(a : A) . reducesToOrigin(a) ⟶ ¬graspsLife(a) ∧ ¬graspsConcept(a))
~~~

**范围**　第 766 段说，把共同体丰富的生活拆回最初的一根线，追到早期共同体的表象甚至那位现实的人所说的话，是把初次显现的直接起源同概念的单纯性混在一起。reducesToOrigin 专指抽去了后来活动的还原。

## 从恶的表象到自我意识知道恶

[启示宗教 ¶¶777，782–783，GW 9，413–418 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-777>)

> Insichgehen des natürlichen Daseins

表象把内返说成恶，自我意识则把自己的自然实存知道为恶，正由此离开自然的直接性。在这一步中产生的是恶的思想，进一步的变化还要展开。

### 0902

推论　[`knowingEvilAsTheFirstMoment`](../../PhilosophyLean/HegelSpiritRight.lean#L6205)

在自我意识这一环节里，若内返是认识到自然的直接存在为恶，在这种认识中内返便离开了这种直接性，由此向罪而死，而这正是和解的第一个环节，那么这一次内返既是对恶的认识，也是向罪而死和和解的开始。

~~~text
∀(E : 𝒰) (turnsInward, knowsNaturalAsEvil, leavesImmediacy, dyingToSin, firstMoment : E → Prop) . (∀(e : E) . turnsInward(e) ⟶ knowsNaturalAsEvil(e)) ⟶ (∀(e : E) . turnsInward(e) ⟶ knowsNaturalAsEvil(e) ⟶ leavesImmediacy(e)) ⟶ (∀(e : E) . leavesImmediacy(e) ⟶ dyingToSin(e)) ⟶ (∀(e : E) . dyingToSin(e) ⟶ firstMoment(e)) ⟶ (∀(e : E) . turnsInward(e) ⟶ knowsNaturalAsEvil(e) ∧ dyingToSin(e) ∧ firstMoment(e))
~~~

**范围**　第 777 段在表象中把精神的自然实存的内返说成恶。第 783 段转到自我意识，强调在这里产生的是恶的思想。leavesImmediacy 特指离开已被认识为恶的自然实存这一直接状态。

## 共同体把和解表象为遥远的事

[启示宗教 ¶787，GW 9，420–421 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-787>)

> ein Fernes der Zukunft

和解已经在共同体心里。它把和解说出来，却说成另一个自我过去所做的事和自己将来要达到的事。当下现实在它的意识中还没有精神的形态。

### 0903

推论　[`reconciliationAsDistant`](../../PhilosophyLean/HegelSpiritRight.lean#L6219)

设共同体自在地已同本质和解，却把和解的积极意义归给另一个自我过去所做的事，在自己的活动中没有认出这层意义。若因此把自己的和解看成尚在将来，眼前的世界对它便还没有精神的形态。那么另一自我的和解在它看来远在过去，它自己的和解远在将来，眼前世界仍有待转化。

~~~text
∀(C : 𝒰) (reconciledInItself, ascribesToOther, recognizesInOwnAct, otherInPast, ownInFuture, presentAsSpirit : C → Prop) . (∀(c : C) . ascribesToOther(c) ⟶ ¬recognizesInOwnAct(c) ∧ otherInPast(c)) ⟶ (∀(c : C) . reconciledInItself(c) ⟶ ¬recognizesInOwnAct(c) ⟶ ownInFuture(c)) ⟶ (∀(c : C) . ownInFuture(c) ⟶ ¬presentAsSpirit(c)) ⟶ (∀(c : C) . reconciledInItself(c) ⟶ ascribesToOther(c) ⟶ otherInPast(c) ∧ ownInFuture(c) ∧ ¬presentAsSpirit(c))
~~~

**范围**　第 787 段同时说和解在共同体心里。这里两处远近都说和解怎样进入它的意识。presentAsSpirit 指当下现实对这个自我意识已具有精神的形态。

## 宽恕中重新出现的各个环节

[绝对知识 ¶¶789–793，GW 9，422–425 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-793>)

> In der Verzeihung sahen wir

黑格尔依次回顾观察、教化、有用性、道德和良心。他从宽恕中读出个别的自我与普遍的知识怎样在相互承认中相遇，并把这最后的环节看成先前诸环节的统一。

### 0904

推论　[`forgivenessAndTheUnityOfTheMoments`](../../PhilosophyLean/HegelSpiritRight.lean#L6234)

沿用第 862 项，设甲坦白，乙宽恕。若双方的放弃使直接实存在这里有了纯粹知识的意义，相互承认使每一方在另一方那里知道这个个别自我，而彼此这样知道又使普遍本质对每一方都作为知识而有效，那么这同一次和解就同时显出三个环节。直接实存有知识的意义，彼此的关系是对个别自我的知，双方都把普遍本质知道为知识。

~~~text
∀(A : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes, knowsSelf, knowsUniversal, existenceAsKnowing : A → A → Prop) (a, b : A) . (∀(x, y : A) . confesses(x,y) ⟶ givesUpDeed(x,y)) ⟶ (∀(y, x : A) . pardons(y,x) ⟶ givesUpJudgment(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ recognizes(x,y) ∧ recognizes(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ existenceAsKnowing(x,y)) ⟶ (∀(x, y : A) . recognizes(x,y) ⟶ knowsSelf(x,y)) ⟶ (∀(x, y : A) . knowsSelf(x,y) ⟶ knowsSelf(y,x) ⟶ knowsUniversal(x,y)) ⟶ confesses(a,b) ⟶ pardons(b,a) ⟶ existenceAsKnowing(a,b) ∧ (knowsSelf(a,b) ∧ knowsSelf(b,a)) ∧ (knowsUniversal(a,b) ∧ knowsUniversal(b,a))
~~~

**范围**　第 789 段分说物、关系与本质。第 790–792 段依观察、有用性和道德意识回顾这些环节。第 793 段把三者重新读进宽恕。由相互承认到彼此知道个别自我、再到普遍者对双方的意义，是这里据第 793 段末尾另列的两步。

## 科学的环节与显现着的精神形态

[绝对知识 ¶¶805–806，GW 9，431–433 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-805>)

> eine Gestalt des erscheinenden Geistes

科学在概念中陈述自己的内容。黑格尔说，每一个抽象环节又同显现着的精神的一种形态相应。到下一段，他循着概念走回最初的感性意识。

### 0905

推论　[`aShapeForEachMomentOfScience`](../../PhilosophyLean/HegelSpiritRight.lean#L6253)

若科学中每一抽象环节都有显现着的精神的一种形态与之相应，这一环节的内容又在相应形态中表现出来，那么凡属科学某个环节的内容，都能在显现着的精神的一种形态中见到。

~~~text
∀(M, F, C : 𝒰) (moment : M → Prop) (corresponds : M → F → Prop) (content : M → C → Prop) (appears : F → C → Prop) . (∀(m : M) . moment(m) ⟶ (∃(f : F) . corresponds(m,f))) ⟶ (∀(m : M) (f : F) (c : C) . corresponds(m,f) ⟶ content(m,c) ⟶ appears(f,c)) ⟶ (∀(c : C) . (∃(m : M) . moment(m) ∧ content(m,c)) ⟶ (∃(f : F) . appears(f,c)))
~~~

**范围**　第 805 段说实存着的精神在内容上同科学一样丰富，这里取从科学的抽象环节到精神形态的方向。corresponds 只记相应，第 806 段再由纯概念向意识的过渡说到原先的感性意识。

## 在更高的阶段重新开始

[绝对知识 ¶808，GW 9，433–434 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> auf einer höheren Stufe

新形态尚须从自己的直接性开始，仿佛没有从过去的精神那里学到什么。回忆保存了那些经验，使新精神得以接过先前的世界。重头开始因而有了更高的起点。

### 0906

推论　[`beginningAnewInRecollection`](../../PhilosophyLean/HegelSpiritRight.lean#L6267)

沿用第 868 项对回忆所保存的形态的说明。设新的精神接替前一个精神时，前一精神离开而仍保存在回忆中的形态使后继者接过原有世界，同时从自己眼前的直接性重新开始。若带着这份承继重新开始，就在较高的阶段开始，那么后继的精神便既接过前一精神的世界，又从头开始，且这开端已在较高的阶段。

~~~text
∀(S, F : 𝒰) (knowsSubstance, returns : S → Prop) (inhabits, leaves, entrusts, preserved : S → F → Prop) (succeeds, inherits : S → S → Prop) (startsAnew, higher : S → Prop) . (∀(s : S) . knowsSubstance(s) ⟶ returns(s)) ⟶ (∀(s : S) (f : F) . returns(s) ⟶ inhabits(s,f) ⟶ leaves(s,f) ∧ entrusts(s,f)) ⟶ (∀(s : S) (f : F) . entrusts(s,f) ⟶ preserved(s,f)) ⟶ (∀(s, t : S) (f : F) . succeeds(t,s) ⟶ leaves(s,f) ⟶ preserved(s,f) ⟶ inherits(t,s) ∧ startsAnew(t)) ⟶ (∀(s, t : S) . inherits(t,s) ⟶ startsAnew(t) ⟶ higher(t)) ⟶ (∀(s, t : S) (f : F) . knowsSubstance(s) ⟶ inhabits(s,f) ⟶ succeeds(t,s) ⟶ inherits(t,s) ∧ startsAnew(t) ∧ higher(t))
~~~

**范围**　第 808 段说旧的实存从知识中重生，成为新的世界和精神形态。succeeds 的前项是后继者。higher 依据黑格尔把回忆说成实体的内部和更高形式，所指是开端已包含以往的教养。

## 把「现在是夜」写下来

[感性确定性 ¶95，GW 9，64 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95>)

> Wir schreiben diese Wahrheit auf

黑格尔先问「这个是什么」，继而问「现在是什么」，举出「现在是夜」这个回答。既然当作真理给出来，原句就应经得起书写和保存。这是他把话写下来的理由。

### 0907

推论　[`keepingTheWrittenTruth`](../../PhilosophyLean/Hegel.lean#L18)

若感性确定性的真理不会因写下来而失效，已经写下的这一真理也不会因存放而失效，那么用来回答「现在是什么」的那句话，假如确实说出了这种真理，写下后再保存起来，在写下和保存以后就都应成立。

~~~text
∀(S : 𝒰) (truthOfCertainty, written, kept, holdsWhenWritten, holdsWhenKept : S → Prop) . (∀(s : S) . truthOfCertainty(s) ⟶ written(s) ⟶ holdsWhenWritten(s)) ⟶ (∀(s : S) . truthOfCertainty(s) ⟶ holdsWhenWritten(s) ⟶ kept(s) ⟶ holdsWhenKept(s)) ⟶ (∀(s : S) . truthOfCertainty(s) ⟶ written(s) ⟶ kept(s) ⟶ holdsWhenWritten(s) ∧ holdsWhenKept(s))
~~~

**范围**　第 95 段明说真理不会因书写和保存而有损失。truthOfCertainty 限于被当作这种感性确定性的真理来保存的回答，指示词「现在」的含义正待考察。

## 正午重看这句话

[感性确定性 ¶95，GW 9，64 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95>)

> daß sie schal geworden ist

现在已经到了中午。原先写下来的那句话，按黑格尔的说法已经变味。这一步仍把它当作对「现在是什么」的回答来读。那句话所说的夜已经过去，接下来黑格尔去看「现在」自身受到的影响。

### 0908

推论　[`theAnswerHasGoneStaleAtMidday`](../../PhilosophyLean/Hegel.lean#L30)

沿用第 907 项的保存条件。「现在是夜」写下并留到了正午。若此时再看，它已不能如实回答「现在是什么」，那么把现在直接说成夜便没有给出这种感性确定性的真理。

~~~text
∀(S : 𝒰) (truthOfCertainty, written, kept, holdsWhenWritten, holdsWhenKept : S → Prop) (nightAnswer : S) . (∀(s : S) . truthOfCertainty(s) ⟶ written(s) ⟶ holdsWhenWritten(s)) ⟶ (∀(s : S) . truthOfCertainty(s) ⟶ holdsWhenWritten(s) ⟶ kept(s) ⟶ holdsWhenKept(s)) ⟶ written(nightAnswer) ⟶ kept(nightAnswer) ⟶ ¬holdsWhenKept(nightAnswer) ⟶ ¬truthOfCertainty(nightAnswer)
~~~

**范围**　第 95 段说这句话到正午已「变味」（链接本作 schal，GW 9 第 64 页作 schaal）。把它读成原来那句回答现在已不能说出「现在」自身是什么，是这一推论所用的解释前提。

## 保存下来的「现在」

[感性确定性 ¶96，GW 9，65 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-96>)

> das nicht Nacht ist

被当作存在者保存下来的夜已经不在。「现在」却保留下来，作为非夜而存在。接着黑格尔说，即使面对眼下这个白日，「现在」同样作为非日而保留。

### 0909

推论　[`theNowPersistsAgainstNightAndDay`](../../PhilosophyLean/Hegel.lean#L44)

现在可以是夜，又作为非夜而保留。现在也可以是日，又对日作为非日而保留。若一项规定就是现在的存在，便不能这样作为该规定的否定而保留，那么夜、日都不是现在的存在本身。若这样保持自身就是通过那项规定的否定而得到规定，那么同一现在既由夜的否定、也由日的否定而得到规定。

~~~text
∀(N, D : 𝒰) (canBe, persistsAsNot, constitutesBeing, determinedByNegation : N → D → Prop) (n : N) (night, day : D) . canBe(n,night) ⟶ persistsAsNot(n,night) ⟶ canBe(n,day) ⟶ persistsAsNot(n,day) ⟶ (∀(x : N) (d : D) . constitutesBeing(x,d) ⟶ ¬persistsAsNot(x,d)) ⟶ (∀(x : N) (d : D) . canBe(x,d) ⟶ persistsAsNot(x,d) ⟶ determinedByNegation(x,d)) ⟶ ¬constitutesBeing(n,night) ∧ ¬constitutesBeing(n,day) ∧ determinedByNegation(n,night) ∧ determinedByNegation(n,day)
~~~

**范围**　第 96 段特意说「它现在所是的日」。在正午，黑格尔把对夜的保持同样说到了日上。canBe 说现在可以取到的规定，constitutesBeing 说这项规定本身就是现在的存在，persistsAsNot 说对应于每一项的否定。

## 「现在」自身的单纯与中介

[感性确定性 ¶96，GW 9，65 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-96>)

> Ein solches Einfaches, das durch Negation ist

日和夜都不是「现在」的存在本身，它又同样可以是日，可以是夜。把这两层意思连在一起，黑格尔给出了普遍者的含义。

### 0910

推论　[`theNowAsAMediatedUniversal`](../../PhilosophyLean/Hegel.lean#L58)

依第 909 项，日和夜都不构成「现在」的存在本身，「现在」却同样可以是夜或日。若由这两项的否定得到规定就是经过中介，而如此经过中介、仍然单纯、既非这项又非那项却同样可以是这项或那项的东西就叫作普遍者，那么只要「现在」保持这份单纯性，它便是经过中介的普遍者。

~~~text
∀(N, D : 𝒰) (canBe, persistsAsNot, constitutesBeing, determinedByNegation : N → D → Prop) (simple, mediated, universal : N → Prop) (n : N) (night, day : D) . canBe(n,night) ⟶ persistsAsNot(n,night) ⟶ canBe(n,day) ⟶ persistsAsNot(n,day) ⟶ (∀(x : N) (d : D) . constitutesBeing(x,d) ⟶ ¬persistsAsNot(x,d)) ⟶ (∀(x : N) (d : D) . canBe(x,d) ⟶ persistsAsNot(x,d) ⟶ determinedByNegation(x,d)) ⟶ simple(n) ⟶ (∀(x : N) . determinedByNegation(x,night) ⟶ determinedByNegation(x,day) ⟶ mediated(x)) ⟶ (∀(x : N) . simple(x) ⟶ mediated(x) ⟶ ¬constitutesBeing(x,night) ⟶ ¬constitutesBeing(x,day) ⟶ canBe(x,night) ⟶ canBe(x,day) ⟶ universal(x)) ⟶ mediated(n) ∧ universal(n)
~~~

**范围**　第 96 段用「既非这个也非那个」和「同样可以是这个也可以是那个」合说普遍者。最后一项前提将这两层含义用于本段所说的夜和日。

## 语言说出的「这个」

[感性确定性 ¶97，GW 9，65 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-97>)

> wir sprechen das Allgemeine aus

说「这个」或「它是」，按黑格尔的读法已经说出了普遍的这个、一般的存在。语言说出的东西正合于上段显出的普遍者，感性确定性本来意指的却是这一个。

### 0911

推论　[`sayingThisAndMeaningTheSingular`](../../PhilosophyLean/Hegel.lean#L75)

若「这个」「它是」所说出的都是普遍者，而我们在这里意指的纯粹感性个别者就其被意指的方式说并非普遍者，那么如此意指、又确实说出了某种内容时，说出的便是一个有别于所意指者的普遍者，所意指的这个纯粹个别者本身没有按原意说出来。

~~~text
∀(U, C : 𝒰) (says, means : U → C → Prop) (universal, singularAsMeant : C → Prop) . (∀(u : U) (c : C) . says(u,c) ⟶ universal(c)) ⟶ (∀(u : U) (c : C) . means(u,c) ⟶ singularAsMeant(c) ⟶ ¬universal(c)) ⟶ (∀(u : U) (c : C) . means(u,c) ⟶ singularAsMeant(c) ⟶ (∃(d : C) . says(u,d)) ⟶ ¬says(u,c) ∧ (∃(d : C) . says(u,d) ∧ universal(d) ∧ d ≠ c))
~~~

**范围**　第 97 段说我们说出的是普遍的「这个」和一般的存在。says 限于这里的说法，singularAsMeant 限于按这种感性确定性所意指的纯粹个别性来取的内容。

## 从映射的值读出一个命题

项目辅助引理，第 912–913 项

Expresses 是本库使用的关系。把材料映为某个值以后，若存在一个只用这个值就能给出原来命题真假的谓词，就称这个映射能表达该项内容。

### 0912

辅助引理　[`expresses_iff`](../../PhilosophyLean/HegelSpiritRight.lean#L20)

给定映射和命题，能由映射的值判定这项命题，恰好当映射值相同的两例中，命题在一例成立就也在另一例成立。

~~~text
∀(X, Y : 𝒰) (s : X → Y) (p : X → Prop) . Expresses(s, p) ↔ (∀(x, y : X) . s(x) = s(y) ⟶ p(x) ⟶ p(y))
~~~

**范围**　从取值构造的判定条件是存在这一取值的原像且命题在那里成立。这里说判定条件存在。

### 0913

辅助引理　[`lost_distinction`](../../PhilosophyLean/HegelSpiritRight.lean#L32)

映射在两例上的值相同，而命题在一例成立、在另一例不成立，就不能由这个值判定这一命题。

~~~text
∀(X, Y : 𝒰) (s : X → Y) (p : X → Prop) (a, b : X) . s(a) = s(b) ⟶ p(a) ⟶ ¬p(b) ⟶ ¬Expresses(s, p)
~~~

**范围**　取第 912 项从左到右的方向，代入这两例。具体引用时要另给出这两例及其相同的取值。

## 接合两段路径

项目辅助引理，第 914 项

本项证明可达关系的传递性。第 746 项用它说明两个起点的可达范围何时相同。

### 0914

辅助引理　[`follow_path`](../../PhilosophyLean/HegelSpiritRight.lean#L78)

若甲可到乙，乙又可到丙，那么甲可到丙。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b, c : X) . Develops(n, a, b) ⟶ Develops(n, b, c) ⟶ Develops(n, a, c)
~~~

**范围**　两段都依同一个给定的关系。第 745 项里的封闭集合可以取为从甲可到达的全部项。

## 反思和结果的单纯性

[序言 ¶21，GW 9，19–20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-21>)

> die sich bewegende Sichselbstgleichheit

黑格尔以「运动着的自同一」说明中介，又把它叫作反思。反思一面使真理成为结果，一面用生成自身的单纯性说明结果同生成的对立如何解除。

### 0915

推论　[`reflectionMakesTheTrueAResult`](../../PhilosophyLean/HegelSpiritRight.lean#L148)

设反思使真理成为结果，而这种中介本身又是单纯的生成。若结果显为单纯的，生成的单纯性同结果的单纯性使二者在形式上的对立得以扬弃，那么反思在使真理成为结果的同时，也就使结果在形式上不再同它的生成相对立。

~~~text
∀(T, B : 𝒰) (reflected, result, simpleResult : T → Prop) (becoming, simpleBecoming, opposedInForm : T → B → Prop) . (∀(t : T) . reflected(t) ⟶ result(t) ∧ (∃(b : B) . becoming(t,b) ∧ simpleBecoming(t,b))) ⟶ (∀(t : T) . result(t) ⟶ simpleResult(t)) ⟶ (∀(t : T) (b : B) . simpleResult(t) ⟶ simpleBecoming(t,b) ⟶ ¬opposedInForm(t,b)) ⟶ (∀(t : T) . reflected(t) ⟶ result(t) ∧ (∃(b : B) . becoming(t,b) ∧ ¬opposedInForm(t,b)))
~~~

**范围**　第 21 段明确给了后一层的理由，生成同样是单纯的。opposedInForm 只涉及结果作为单纯者显现的形式。

## 理性是合目的的活动

[序言 ¶22，GW 9，20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-22>)

> wie auch Aristoteles die Natur als das zweckmäßige Tun bestimmt

排除外在目的性的做法，连目的这一形式也带累了。黑格尔援引亚里士多德，先看目的本身作为开端所具有的推动力量，再去看它实行出来的运动。

### 0916

推论　[`purposeItselfMoves`](../../PhilosophyLean/HegelSpiritRight.lean#L161)

若目的在开端是静止的而自己又能推动，正因此是主体，实行了的目的则是展开的生成，其中的不安息就是自我，那么目的作为开端有主体的性质，它一旦实行，就在展开的生成中显出这个自我。

~~~text
∀(E : 𝒰) (purpose, atRest, moves, subject, executed, unfoldedBecoming, self : E → Prop) . (∀(e : E) . purpose(e) ⟶ atRest(e) ∧ moves(e)) ⟶ (∀(e : E) . atRest(e) ⟶ moves(e) ⟶ subject(e)) ⟶ (∀(e : E) . purpose(e) ⟶ executed(e) ⟶ unfoldedBecoming(e)) ⟶ (∀(e : E) . unfoldedBecoming(e) ⟶ self(e)) ⟶ (∀(e : E) . purpose(e) ⟶ subject(e) ∧ (executed(e) ⟶ unfoldedBecoming(e) ∧ self(e)))
~~~

**范围**　第 22 段援引亚里士多德，把自然说成合目的的活动。GW 9 第 20 页作「das Ruhende, welches selbst bewegend, oder Subject ist」，链接本多「das Unbewegte」等字。atRest 依 GW 9 取静止之意。

## 双向关系的换序

项目辅助引理，第 917–918 项

Recoverability.lean 讨论有序对的记录。这里用 Mutual 记一个关系在两个方向都成立的情形，换序引理用于这项数学讨论。

### 0917

辅助引理　[`survives_exchange`](../../PhilosophyLean/HegelSpiritRight.lean#L332)

一对中从前项到后项、从后项到前项的关系都成立，恰好当交换两项的位置后这两个方向仍都成立。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (q : A × A) . r(π₁(q), π₂(q)) ∧ r(π₂(q), π₁(q)) ↔ r(π₁(flip(q)), π₂(flip(q))) ∧ r(π₂(flip(q)), π₁(flip(q)))
~~~

**范围**　flip 交换有序对的两个分量，合取里的两项随之换序。

### 0918

辅助引理　[`mutual_exchange`](../../PhilosophyLean/HegelSpiritRight.lean#L352)

Mutual 表示一个关系在两个方向都成立。按这个定义，甲和乙有这种相互关系，恰好当乙和甲也有这种相互关系。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (a, b : A) . Mutual(r, a, b) ↔ Mutual(r, b, a)
~~~

**范围**　把第 917 项的有序对取为甲和乙。这一引理还用于 Recoverability.lean 中的证明。

## 喜剧中演员摆弄自己的面具

[艺术宗教，精神的艺术作品 ¶¶744–747，GW 9，397–400 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-744>)

> und läßt die Maske fallen

喜剧演员自己戴上角色的面具，又把它放下，以日常的样子走出来。观众接着看到，神圣力量在戏里失去独立地位，能扮演这些力量的自我却在这场消失中保存了自己。

### 0919

推论　[`theSelfPlaysWithTheMask`](../../PhilosophyLean/HegelSpiritRight.lean#L636)

喜剧的自我戴上一副面具，面具所代表的力量自称能独立存在。若自我戴着面具就能说出这种自命不凡的可笑，随后又在游戏中放下面具，使那种力量失去独立的外观，而自我在这场消解中仍保持自己，那么这同一副面具既由它戴上，又由它加以嘲弄，角色的独立外观消失，扮演的自我仍在。

~~~text
∀(A, M : 𝒰) (assumes, laysAside, outlives, mocks : A → M → Prop) (claimsIndependence, losesIndependence : M → Prop) (a : A) . (∃(m : M) . assumes(a,m) ∧ claimsIndependence(m) ∧ laysAside(a,m)) ⟶ (∀(m : M) . assumes(a,m) ⟶ claimsIndependence(m) ⟶ mocks(a,m)) ⟶ (∀(m : M) . mocks(a,m) ⟶ laysAside(a,m) ⟶ losesIndependence(m) ∧ outlives(a,m)) ⟶ (∃(m : M) . assumes(a,m) ∧ mocks(a,m) ∧ losesIndependence(m) ∧ outlives(a,m))
~~~

**范围**　第 744 段写演员戴上面具又在自己的寻常样子里走出来。第 747 段把神的消失同个别自我在这种消失中的自我保持连起来。outlives 记自我在这场表演中仍然存在。

## 儿童的练习和精神已经走过的路

[序言 ¶¶27–29，GW 9，24–26 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-28>)

> als vom Geiste schon abgelegte Gestalten

往昔耗尽成人心力的学问，后来成为儿童的练习和游戏。个人还须就内容重历普遍精神的教养阶段，已经走过的那些形态却已缩成个人可以重新取得的简单思想规定。

### 0920

推论　[`theIndividualTravelsAnAlreadyWorkedPath`](../../PhilosophyLean/HegelSpiritRight.lean#L1252)

若普遍精神教养的这些阶段都已是精神的过去，个人按内容仍须经历，而过去的形态已经成为精神的所有，缩成了简单的思想规定，那么个人要取得的每一项都是已经取得并缩短了的形态。若取得这样的内容就是让已被回忆的自在者转入自为存在，个人每取得一项，也就使这一项有了自为的形式。

~~~text
∀(F : 𝒰) (stage, pastForSpirit, alreadyAcquired, requiredOfIndividual, abbreviated, hasAppropriated, madeForItself : F → Prop) . (∀(f : F) . stage(f) ⟶ pastForSpirit(f) ∧ requiredOfIndividual(f)) ⟶ (∀(f : F) . pastForSpirit(f) ⟶ alreadyAcquired(f) ∧ abbreviated(f)) ⟶ (∀(f : F) . alreadyAcquired(f) ⟶ abbreviated(f) ⟶ hasAppropriated(f) ⟶ madeForItself(f)) ⟶ (∀(f : F) . stage(f) ⟶ alreadyAcquired(f) ∧ abbreviated(f) ∧ requiredOfIndividual(f) ∧ (hasAppropriated(f) ⟶ madeForItself(f)))
~~~

**范围**　第 28 段举从前耗费成人心力的学问后来成为儿童练习和游戏的例子。alreadyAcquired 说普遍精神的所得，hasAppropriated 说个人把现成内容变为自己的所有。第 29 段由此说明个人何以能省力。

## 把熟悉的表象分解为环节

[序言 ¶¶31–32，GW 9，26–28 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-32>)

> Die Tätigkeit des Scheidens

主体、客体、自然这些熟词可以一径作为议论往返的固定点。分析分解表象，分出的思想规定本身也常是熟的。黑格尔仍看重知性在这里所做的工作，原来只能在联系中现实的东西借分离取得独立的存在。

### 0921

推论　[`analysisOfTheFamiliar`](../../PhilosophyLean/HegelSpiritRight.lean#L1421)

设通常的分析从表象中分离出一个原先依存于整体联系、现在已不具原来表象形式的环节。由这种分析分出的思想规定本身仍旧固定。若知性的分离工作能使原先依存于联系的环节独立存在，那么这个形式已经改变而本身仍旧固定的环节，也就在思维中取得了独立性。

~~~text
∀(R, M : 𝒰) (analysed : R → Prop) (separatedOut, sameForm, fixedThought, dependentInWhole, standsOnItsOwn, workOfUnderstanding : R → M → Prop) . (∀(r : R) . analysed(r) ⟶ (∃(m : M) . separatedOut(r,m) ∧ dependentInWhole(r,m) ∧ ¬sameForm(r,m))) ⟶ (∀(r : R) (m : M) . separatedOut(r,m) ⟶ fixedThought(r,m) ∧ workOfUnderstanding(r,m)) ⟶ (∀(r : R) (m : M) . dependentInWhole(r,m) ⟶ workOfUnderstanding(r,m) ⟶ standsOnItsOwn(r,m)) ⟶ (∀(r : R) . analysed(r) ⟶ (∃(m : M) . dependentInWhole(r,m) ∧ ¬sameForm(r,m) ∧ fixedThought(r,m) ∧ standsOnItsOwn(r,m)))
~~~

**范围**　第 31 段说主体、客体等熟词被当作出发和返回的固定点。第 32 段肯定知性的分离工作。这里取所分的环节原先只有在联系中才现实这一情形，以后文论「分离的自由」的句子来读它。

## 从所意指的点到包含其他这里的这里

[感性确定性 ¶108，GW 9，68 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-108>)

> Das Oben ist selbst ebenso dieses vielfache Anderssein

手指要在眼前指定一点，执定下来的这里却有前后、上下、左右。再执定其中的上面，上下又在这个上面中出现。黑格尔说「这里」同「现在」一样，也是多的单纯统一。

### 0922

概念与条件　[`theHereContainsOtherHeres`](../../PhilosophyLean/HegelSpiritRight.lean#L1647)

若所指而执定的这里包含不同的上面和下面，而上面本身又能这样执定，那么就能在这个这里之中指出不同的这里，再在刚才那个上面之中指出不同的这里。

~~~text
∀(H : 𝒰) (upper, lower, contains : H → H → Prop) (held : H → Prop) (h : H) . held(h) ⟶ (∀(a : H) . held(a) ⟶ (∃(u, d : H) . upper(a,u) ∧ lower(a,d) ∧ u ≠ d)) ⟶ (∀(a, u : H) . upper(a,u) ⟶ contains(a,u) ∧ held(u)) ⟶ (∀(a, d : H) . lower(a,d) ⟶ contains(a,d)) ⟶ (∃(u, d : H) . u ≠ d ∧ contains(h,u) ∧ contains(h,d) ∧ (∃(p, q : H) . p ≠ q ∧ contains(u,p) ∧ contains(u,q)))
~~~

**范围**　第 108 段列出前后、上下、左右，又特意在「上面」中说出上下。held 记在指示中把一处执定为「这里」。这里沿着「上面」展开到第二层。

## 纯粹的变换进入内在

[力与知性 ¶¶155–156，GW 9，95–96 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-156>)

> dieser Wechsel als Gesetz des Innern

说明时变的是知性自己的活动，内容仍相同，变换本身因而显出来了。把这活动同前面的力的游戏对读，都是作出差别又把它取消。第 156 段再由知性的概念同事物内在的同一，说这变换成了内在的规律。

### 0923

推论　[`theChangeInExplanationBecomesALaw`](../../PhilosophyLean/HegelSpiritRight.lean#L2922)

若知性在说明中作出一个差别又取消它，两端的内容却相同，这种运动就是纯粹的变换。若又因知性的概念同事物的内在相同，知性中的这种纯粹变换也属于内在，而在内在中的纯粹变换就成为内在的规律，那么说明时发生的这个变换本身便取得了规律的地位。

~~~text
∀(M, D : 𝒰) (makes, cancels, sameContent : M → D → Prop) (pureChange, inUnderstanding, inInner, lawOfInner : M → Prop) . (∀(m : M) (d : D) . makes(m,d) ⟶ cancels(m,d) ⟶ sameContent(m,d) ⟶ pureChange(m)) ⟶ (∀(m : M) . inUnderstanding(m) ⟶ pureChange(m) ⟶ inInner(m)) ⟶ (∀(m : M) . inInner(m) ⟶ pureChange(m) ⟶ lawOfInner(m)) ⟶ (∀(m : M) . inUnderstanding(m) ⟶ (∃(d : D) . makes(m,d) ∧ cancels(m,d) ∧ sameContent(m,d)) ⟶ pureChange(m) ∧ inInner(m) ∧ lawOfInner(m))
~~~

**范围**　第 155 段说变化原先只在现象方面，说明把它带入了超感性者。第 156 段说知性概念同事物内在相同，这是从 inUnderstanding 进到 inInner 所依的前提。

## 从同名者的自我排斥到相吸

[力与知性 ¶156，GW 9，96 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-156>)

> das Gleichnamige, was sich von sich selbst abstößt

回到力的游戏，同一力分为看来各自独立的两端。正因为分开的是同一个东西，黑格尔说所排出的两端又相吸引，因而在分开中所立的差别自己取消了。

### 0924

推论　[`theLikeRepelsItself`](../../PhilosophyLean/HegelSpiritRight.lean#L2938)

同名者排斥自身，分化出的差别起初显得独立。若被排斥的在本质上仍是这个同名者，因而分开的两端相吸，这相吸又取消了所立的差别，那么经由相吸而消失的，正是自我分化时显得独立的那个差别。

~~~text
∀(U, D : 𝒰) (divides, appearsIndependent, sameInEssence, attracts, cancelled : U → D → Prop) . (∀(u : U) (d : D) . divides(u,d) ⟶ appearsIndependent(u,d) ∧ sameInEssence(u,d)) ⟶ (∀(u : U) (d : D) . sameInEssence(u,d) ⟶ attracts(u,d)) ⟶ (∀(u : U) (d : D) . divides(u,d) ⟶ attracts(u,d) ⟶ cancelled(u,d)) ⟶ (∀(u : U) . (∃(d : D) . divides(u,d)) ⟶ (∃(d : D) . divides(u,d) ∧ appearsIndependent(u,d) ∧ attracts(u,d) ∧ cancelled(u,d)))
~~~

**范围**　第 156 段末回到力的游戏，说明所排斥者相吸的理由就在于它仍是那同一个东西。sameInEssence 记这个理由，appearsIndependent 记差别起初的样子。

## 分裂和恢复同一各自所含的运动

[力与知性 ¶162，GW 9，99–100 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-162>)

> Das Sichselbstgleichwerden ist ebenso ein Entzweien

从已经同差别相对的统一出发，再说它分裂，便是说它扬弃这已分裂的状态。反过来考察恢复自同一，恢复自同一又立刻同分裂相对而站到了一边。

### 0925

推论　[`divisionAndTheReturnToEquality`](../../PhilosophyLean/HegelSpiritRight.lean#L3033)

依第 804 项，把差别排除在外的统一已是分裂的一端。若这样的统一再分裂便扬弃它已有的规定，也就是扬弃其已分裂的状态，那么它的分裂同时就是扬弃分裂。反过来，若恢复自同一就使自己站到分裂的对面，那么恢复同一也使自己成了分裂的一端。

~~~text
∀(U, D : 𝒰) (excludes, setsBeside, oneSide : U → D → Prop) (alreadyDivided, absoluteEssence, dividesItself, cancelsDivision, becomesEqual : U → Prop) . (∀(u : U) (d : D) . excludes(u,d) ⟶ setsBeside(u,d)) ⟶ (∀(u : U) (d : D) . setsBeside(u,d) ⟶ oneSide(u,d)) ⟶ (∀(u : U) (d : D) . oneSide(u,d) ⟶ alreadyDivided(u) ∧ ¬absoluteEssence(u)) ⟶ (∀(u : U) . dividesItself(u) ⟶ alreadyDivided(u) ⟶ cancelsDivision(u)) ⟶ (∀(u : U) . becomesEqual(u) ⟶ (∃(d : D) . setsBeside(u,d))) ⟶ (∀(u : U) . dividesItself(u) ⟶ (∃(d : D) . excludes(u,d)) ⟶ cancelsDivision(u)) ∧ (∀(u : U) . becomesEqual(u) ⟶ alreadyDivided(u))
~~~

**范围**　第 162 段末先说分裂，后说成为自同一。cancelsDivision 是对已经分裂的状态的扬弃。后一方向从恢复同一时立刻同分裂相对立说起。

## 先前的规定作为环节留在自我意识中

[自我意识 ¶167，GW 9，103–104 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-167>)

> seine Momente haben sich zugleich ebenso aufbewahrt

意谓的存在、知觉的个别性和普遍性、知性的内在，都还留在自我意识中。黑格尔逐项列出这些规定，说它们失去的是各自独立充当本质的地位。随后才写差别对意识仍须有存在的形态。

### 0926

推论　[`preservedAsMoments`](../../PhilosophyLean/HegelSpiritRight.lean#L3583)

若前几种意识形态的规定在自我意识中保存下来，保存下来便作为它的环节，而作为这种环节的规定已经不再独立地充当本质，那么这些规定一一得到保存，同时又失去了原有的本质地位。

~~~text
∀(D : 𝒰) (earlier, retained, moment, essential : D → Prop) . (∀(d : D) . earlier(d) ⟶ retained(d)) ⟶ (∀(d : D) . earlier(d) ⟶ retained(d) ⟶ moment(d)) ⟶ (∀(d : D) . moment(d) ⟶ ¬essential(d)) ⟶ (∀(d : D) . earlier(d) ⟶ retained(d) ∧ ¬essential(d))
~~~

**范围**　第 167 段列出意谓的存在、知觉的个别性及与之对立的普遍性、知性的空洞内在。这里的 essential 指这些规定各自独立地充当本质。第 168 段转而说明生命作为对象的独立性。

## 各自回到自身又使对方自由

[自我意识 A，¶¶179–184，GW 9，109–110 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-183>)

> Das Tun ist also

自我意识在他者身上发现自己。它扬弃自己在他者中的存在，就把自己收回，也让他者自由。这样的活动还得由对方亲自实行。第 183 段把对自己和对对方的行动都写成双方的事。

### 0927

推论　[`onePartyCannotPerformForBoth`](../../PhilosophyLean/HegelSpiritRight.lean#L3685)

按第 814 项的三个条件，若甲已做了自己要求乙做的事，乙却没有做，那么承认的运动未能实现，甲也没有看见乙照所要求的那样做。

~~~text
∀(A, D : 𝒰) (enacted : A → A → Prop) (asks, sees : A → A → D → Prop) (does : A → D → Prop) (a, b : A) (d : D) . (∀(x, y : A) (u : D) . enacted(x,y) ⟶ asks(x,y,u) ⟶ does(x,u)) ⟶ (∀(x, y : A) (u : D) . enacted(x,y) ⟶ does(x,u) ⟶ sees(x,y,u)) ⟶ (∀(x, y : A) (u : D) . sees(x,y,u) ⟶ does(y,u)) ⟶ asks(a,b,d) ⟶ does(a,d) ⟶ ¬does(b,d) ⟶ does(a,d) ∧ ¬enacted(a,b) ∧ ¬sees(a,b,d)
~~~

**范围**　第 182 段称单方面的行动徒劳，因为对方作为独立的一方，还须自己去做。这里保留甲已经做了这件事，所缺的是乙自己的活动。

### 0928

推论　[`returnAlsoReleasesTheOther`](../../PhilosophyLean/HegelSpiritRight.lean#L3698)

设甲在乙身上发现自己，因而甲扬弃自己的他在也就是扬弃自己在乙中的存在。若扬弃他在使甲经乙回到自身，扬弃自己在乙中的存在又使乙得到自由，那么甲这一次扬弃既使自己经乙回到自身，也把乙放还给乙自己。

~~~text
∀(A : 𝒰) (findsSelfIn, cancelsOtherness, cancelsBeingIn, returnsThrough, releases : A → A → Prop) . (∀(x, y : A) . findsSelfIn(x,y) ⟶ cancelsOtherness(x,y) ⟶ cancelsBeingIn(x,y)) ⟶ (∀(x, y : A) . cancelsOtherness(x,y) ⟶ returnsThrough(x,y)) ⟶ (∀(x, y : A) . cancelsBeingIn(x,y) ⟶ releases(x,y)) ⟶ (∀(a, b : A) . findsSelfIn(a,b) ⟶ cancelsOtherness(a,b) ⟶ returnsThrough(a,b) ∧ releases(a,b))
~~~

**范围**　第 181 段从一方写出返回的双重意义。第 182 段继而说这也是对方自己的活动，第 184 段才说彼此都为对方充当中项。

## 作为人格受到承认的限度

[自我意识 A，¶¶186–188，GW 9，110–112 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-187>)

> kann wohl als Person anerkannt werden

黑格尔承认，未经生命的冒险也可以作为人格得到承认。他把冒险的必要性放在这里所求的确证上。要显出独立的自为存在，须向自己和对方表明，自由能超出对直接生命的依恋。

### 0929

推论　[`riskingLifeAndBeingRecognizedAsAPerson`](../../PhilosophyLean/HegelSpiritRight.lean#L3739)

若取得作为独立自我意识而被承认的真理须证实自由，证实自由又须冒生命之险，那么只要容许有未经这种冒险而作为人格得到承认的情形，就有作为人格被承认却未取得这种真理的情形。凡取得这种真理者，都曾冒生命之险。

~~~text
∀(A : 𝒰) (asPerson, asIndependent, provedFreedom, risked : A → Prop) . (∀(x : A) . asIndependent(x) ⟶ provedFreedom(x)) ⟶ (∀(x : A) . provedFreedom(x) ⟶ risked(x)) ⟶ (∃(x : A) . asPerson(x) ∧ ¬risked(x)) ⟶ (∃(x : A) . asPerson(x) ∧ ¬asIndependent(x)) ∧ (∀(x : A) . asIndependent(x) ⟶ risked(x))
~~~

**范围**　第 187 段用「可以作为人格得到承认」限定冒险的必要性。量词容纳这项可能情形。第 188 段才考察争斗真的以死亡告终会怎样。

## 主人所得的片面承认

[自我意识 A，¶¶190–192，GW 9，112–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-191>)

> dies Moment des Anerkennens

服役者把自己当作无关本质的，做了主人对他做的事。黑格尔随后写出真正的承认所要求的一个环节。主人得对自己做他对服役者做的事，服役者得对主人做他对自己做的事。

### 0930

推论　[`unequalActionInLordship`](../../PhilosophyLean/HegelSpiritRight.lean#L3753)

设主人取消服役者的独立自为，服役者也这样对待自己。若严格意义的承认要求各方对自己和对方都作相应的事，它便要求主人也这样对自己、服役者也这样对主人。这两步少了哪一步，都还没有成就严格意义的承认。

~~~text
∀(A : 𝒰) (setsAside, proper : A → A → Prop) (lord, servant : A) . setsAside(lord,servant) ⟶ setsAside(servant,servant) ⟶ (∀(x, y : A) . proper(x,y) ⟶ setsAside(x,y) ⟶ setsAside(x,x)) ⟶ (∀(x, y : A) . proper(x,y) ⟶ setsAside(y,y) ⟶ setsAside(y,x)) ⟶ (proper(lord,servant) ⟶ setsAside(lord,lord) ∧ setsAside(servant,lord)) ∧ (¬setsAside(lord,lord) ∨ ¬setsAside(servant,lord) ⟶ ¬proper(lord,servant))
~~~

**范围**　setsAside 的前项是行动者，后项是他所对待的一方。第 191 段的段末把两项写在同一个欠缺的环节里。这里分开推论，每次只取其中一项欠缺，分别得出它对承认的影响。

## 恐惧怎样贯彻到生活并向意识显现

[自我意识 A 末 ¶196，GW 9，115–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-196>)

> Ohne die Zucht des Dienstes

没有服役和服从的约束，恐惧停在形式上。没有赋形，恐惧停在内心，缄默无声。两处都说恐惧已有，分别指出它还缺少什么。

### 0931

推论　[`fear_alone_is_formal`](../../PhilosophyLean/HegelSpiritRight.lean#L3808)

若确有恐惧，恐惧贯彻到现实生活中需要服役的约束，而此种约束缺失，就有恐惧却没有贯彻到现实生活中。

~~~text
∀(fear, service, lived : Prop) . fear ⟶ (lived ⟶ service) ⟶ ¬service ⟶ fear ∧ ¬lived
~~~

**范围**　第 196 段用「停留在形式上」写这种情形。此式取紧接着说的未能遍及有意识的现实生活。

### 0932

推论　[`fear_without_formation`](../../PhilosophyLean/HegelSpiritRight.lean#L3812)

若确有恐惧，自己的活动要向自己显现需要给物赋形，而赋形缺失，就有恐惧却没有这种显现。

~~~text
∀(fear, forming, visible : Prop) . fear ⟶ (visible ⟶ forming) ⟶ ¬forming ⟶ fear ∧ ¬visible
~~~

**范围**　第 196 段称这时的恐惧「停在内心而无声」。visible 指自为存在在成形的物中作为意识自己的活动向它显现。

## 给合一以希望的形象

[自我意识 B，¶¶210–213，GW 9，123–124 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-212>)

> die Hoffnung, mit ihm eins zu werden

不变者也有了个别形象，似乎离个别意识近了。这个形象给合一以希望。作为感性现实，它又带有偶然性。横在希望和当下实现之间的正是形象本身带有的这种偶然性。

### 0933

推论　[`hopeAndDistanceInOneShape`](../../PhilosophyLean/HegelSpiritRight.lean#L4902)

设不变者已有个别的形象。若这样的形象既给同它合一的希望以根据，又带着感性现实的偶然性，而这种偶然性阻隔所盼的当下实现，那么有同一形象，既寄托希望又不能使希望实现。循着这种形象去求，也找不到能这样实现希望的形象。

~~~text
∀(F : 𝒰) (shape, groundsHope, contingent, fulfils : F → Prop) . (∃(f : F) . shape(f)) ⟶ (∀(f : F) . shape(f) ⟶ groundsHope(f) ∧ contingent(f)) ⟶ (∀(f : F) . contingent(f) ⟶ ¬fulfils(f)) ⟶ (∃(f : F) . shape(f) ∧ groundsHope(f) ∧ ¬fulfils(f)) ∧ ¬(∃(f : F) . shape(f) ∧ fulfils(f))
~~~

**范围**　第 212 段把横在希望与实现之间的偶然性放在给希望以根据的形象之中。这里只取把感性个别者当下握在手里的实现方式。第 213 段接着要求改变自己同这个形象的关系。

**相关校读证明**　[PhG.individualAndGrave](../companion/PhG.md#s16)
