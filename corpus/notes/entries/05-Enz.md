# 黑格尔《哲学科学全书》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/05-Enz.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 神的实体性统一中恶已被排除

[第三版所收第二版序，GW 20，11–12 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#A14>)

> jene substantielle Einheit ist das Gute selbst

黑格尔讨论把斯宾诺莎的哲学称为「同一体系」时常有的一项指责。有人说善恶的区别在这种哲学里「其实」并不成立。他先追问「其实」所指，再就神的本性和人身上各自发生的情形作答。

### 0934

推论　[`evilOnlyInDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L1685)

若神的实体性统一是善本身，其中没有分裂，恶又只在分裂中，那么神中就排除了恶。说善与恶在神中同一，或说神的本性中有善恶之别，都得先把恶放在神中，因而这两种说法都不成立。到人身上，善恶有别之处就有恶，也有分裂。

~~~text
∀(X : 𝒰) (unity, goodItself, divided, evilPresent, distinction, identityOfGoodAndEvil : X → Prop) (god, human : X) . unity(god) ⟶ distinction(human) ⟶ (∀(x : X) . unity(x) ⟶ goodItself(x) ∧ ¬divided(x)) ⟶ (∀(x : X) . evilPresent(x) ⟶ divided(x)) ⟶ (∀(x : X) . distinction(x) ⟶ evilPresent(x)) ⟶ (∀(x : X) . identityOfGoodAndEvil(x) ⟶ evilPresent(x)) ⟶ goodItself(god) ∧ ¬evilPresent(god) ∧ ¬identityOfGoodAndEvil(god) ∧ ¬distinction(god) ∧ evilPresent(human) ∧ divided(human)
~~~

**范围**　这里依黑格尔对斯宾诺莎的解释。distinction 指善恶在其中各有位置的区别。把恶置于神中是「善恶同一」这项指责所含的意思，按本段答辩另列为前提。

## 经验所及与感官所及

[§8，GW 20，48–49 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-8>)

> was im Bewußtsein überhaupt ist, wird erfahren

自由、精神和神不在经验科学原先处理的那个范围内。黑格尔把意识中出现过的都算作经验过的，转而以这几项内容一开始就显为无限说明它们的特殊地位。

### 0935

推论　[`experienceWider`](../../PhilosophyLean/HegelLogicSystem.lean#L755)

若凡进入意识的都属经验，且确有进入意识而非感性的内容，就有经验而非感性的内容。

~~~text
∀(X : 𝒰) (conscious, experienced, sensible : X → Prop) . Requires(conscious, experienced) ⟶ (∃(x : X) . conscious(x) ∧ ¬sensible(x)) ⟶ Difference(experienced, sensible)
~~~

**范围**　原段举自由等为例。证明只取其中一例赖以成立的条件，内容的无限性尚待考察。

## 认识力的考察本身已经是认识

[§10，GW 20，50–51 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-10>)

> die Untersuchung des Erkennens kann nicht anders als erkennend geschehen

为了知道认识力能否胜任，有人主张先像检查工具那样检查它。黑格尔承认哲学思维的能力需要辩明，随即把检查这种工具时实际在做的事说了出来。

### 0936

推论　[`examiningCognitionIsKnowing`](../../PhilosophyLean/HegelLogicSystem.lean#L1701)

若辩明认识力须考察认识，考察认识本身就是在认识，而先于一切认识的活动还没有在认识，那么每一次这样的辩明都已在认识，因而不能先于一切认识。

~~~text
∀(A : 𝒰) (justifiesCapacity, investigatesCognition, knows, beforeAllKnowing : A → Prop) . (∀(a : A) . justifiesCapacity(a) ⟶ investigatesCognition(a)) ⟶ (∀(a : A) . investigatesCognition(a) ⟶ knows(a)) ⟶ (∀(a : A) . beforeAllKnowing(a) ⟶ ¬knows(a)) ⟶ (∀(a : A) . justifiesCapacity(a) ⟶ knows(a) ∧ ¬beforeAllKnowing(a))
~~~

**范围**　第 10 节正文要求在哲学之内说明思维的认识能力。beforeAllKnowing 取附释中「还没有认识以前就要认识」所要求的那种在先。

## 具体真理怎样在自身中展开

[§14，GW 20，56 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-14>)

> sich in sich entfaltend

哲学史呈现的思维发展，哲学自身把它放在思维的要素中来呈现。黑格尔把自由而真实的思想称为具体的。第 14 节由此说明科学何以有体系的形式。各项差别怎样在整体中获得规定，也关系到整体的自由。

### 0937

概念与条件　[`determinationsOfTheConcrete`](../../PhilosophyLean/HegelLogicSystem.lean#L764)

若具体的真理在自身中展开并把自身统摄在一起，又若这展开使自身的各项差别得到规定，那么凡这样的真理既维持着自身的统一，它自己的每一项差别也都得到规定。

~~~text
∀(T, D : 𝒰) (concreteTruth, unfolds, holdsTogether : T → Prop) (difference, determined : T → D → Prop) . (∀(t : T) . concreteTruth(t) ⟶ unfolds(t) ∧ holdsTogether(t)) ⟶ (∀(t : T) . unfolds(t) ⟶ (∀(d : D) . difference(t, d) ⟶ determined(t, d))) ⟶ ∀(t : T) . concreteTruth(t) ⟶ holdsTogether(t) ∧ (∀(d : D) . difference(t, d) ⟶ determined(t, d))
~~~

**范围**　第 14 节下半句由区别并规定差别说到差别的必然性和整体的自由。这里把规定自己的差别读作展开所含的工作，只取这一步。

## 哲学的每一部分自成整体，又奠定更广的领域

[§§14–15，GW 20，56 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-15>)

> ein Kreis von Kreisen

第 14 节把真理的具体性说成整体自身的分化和统摄。第 15 节把这种整体性也赋予哲学的每一部分。于是那个在自己特有的要素中闭合起来的圆圈，还要突破这要素的限制。

### 0938

推论　[`theCircleOfCircles`](../../PhilosophyLean/HegelLogicSystem.lean#L1713)

若哲学的每一部分都是处在一种特有要素中的整体，又是体系的必要环节，而部分正因自成整体才突破这要素的限制并由此奠定更广的领域，那么每一部分既自成整体，又是必要环节，并且恰就它在其中成为整体的那个要素而言，它还要越出限制而奠定更广的领域。

~~~text
∀(S, E : 𝒰) (part, whole, necessaryMoment : S → Prop) (inElement, exceeds : S → E → Prop) (groundsWider : S → S → Prop) . (∀(s : S) . part(s) ⟶ whole(s) ∧ (∃(e : E) . inElement(s,e))) ⟶ (∀(s : S) (e : E) . whole(s) ⟶ inElement(s,e) ⟶ exceeds(s,e)) ⟶ (∀(s : S) (e : E) . exceeds(s,e) ⟶ (∃(t : S) . groundsWider(s,t))) ⟶ (∀(s : S) . part(s) ⟶ necessaryMoment(s)) ⟶ (∀(s : S) . part(s) ⟶ whole(s) ∧ necessaryMoment(s) ∧ (∃(e : E) (t : S) . inElement(s,e) ∧ exceeds(s,e) ∧ groundsWider(s,t)))
~~~

**范围**　第 15 节用「因为它自身是总体」说明超出限制的根据。necessaryMoment 取该节末尾说的每个圆圈在全体中的地位，另列为前提。

## 从起初采取的立场到科学最后的结果

[§§17、574，GW 20，59、569 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-17>)

> innerhalb der Wissenschaft sich zum Resultate

思维以自己为对象。对决意从事哲学的主体来说，有采取这个立场的开端。第 17 节还要求科学本身在终点掌握自己的概念。第 574 节说到这个开端时，逻辑的东西已经在具体内容中证实了其普遍性。

### 1097

推论　[`theStandpointRecoveredInScience`](../../PhilosophyLean/HegelLogicSystem.lean#L1634) · [C16](../../READINGS.md#c16)

若哲学开头所取的立场起初显为直接的，且在科学中成为最后的结果，又若作为结果的这一立场的普遍性已在具体内容中得到证实，那么就开头的同一立场，便能指出它起初显出的直接性、它作为结果的地位和证实其普遍性的内容。

~~~text
∀(P, C : 𝒰) (opening, immediateAtFirst, lastResult : P → Prop) (confirmedIn : P → C → Prop) . (∀(p : P) . opening(p) ⟶ immediateAtFirst(p) ∧ lastResult(p)) ⟶ (∀(p : P) . opening(p) ⟶ lastResult(p) ⟶ (∃(c : C) . confirmedIn(p, c))) ⟶ ∀(p : P) . opening(p) ⟶ (∃(c : C) . immediateAtFirst(p) ∧ lastResult(p) ∧ confirmedIn(p, c))
~~~

**范围**　第 17 节所说的立场是思维以自身为对象。这里把第 574 节所说逻辑的东西读成这一要求的实现。起初直接和终点得到证实各有其时。

## 开头列出的三分须从理念的完整展示来理解

[§§17–18，GW 20，59–60 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-18>)

> nur das Ganze der Wissenschaft ist die Darstellung der Idee

逻辑学讲自在自为的理念，自然哲学讲在他在中的理念，精神哲学讲从他在返回自身的理念。黑格尔在列举前已说，分部同理念的概说一样带有预示的性质。

### 0939

推论　[`theDivisionAsAnticipated`](../../PhilosophyLean/HegelLogicSystem.lean#L1729)

若理解科学的分部须从理念的展示中取得，而只有科学全体才是理念的展示，那么懂得这分部的根据就须凭科学全体。开头给的概说既还没有展现科学全体，就还不能使这分部得到这样的理解。

~~~text
∀(W, I : 𝒰) (givesDivision, exhibitsIdea : W → I → Prop) (wholeScience, preliminary : W → Prop) . (∀(w : W) (i : I) . givesDivision(w,i) ⟶ exhibitsIdea(w,i)) ⟶ (∀(w : W) (i : I) . exhibitsIdea(w,i) ⟶ wholeScience(w)) ⟶ (∀(w : W) . preliminary(w) ⟶ ¬wholeScience(w)) ⟶ (∀(w : W) (i : I) . givesDivision(w,i) ⟶ wholeScience(w)) ∧ (∀(w : W) (i : I) . preliminary(w) ⟶ ¬givesDivision(w,i))
~~~

**范围**　第 17 节已要求开头的立场在科学内部成为最后的结果。givesDivision 指从理念把分部领会出来。第 18 节末接着说，把几个部门并列起来的表象会遮住各自的过渡。

**相关校读证明**　[Enz.aScienceAndTheTransitionInItsOwnContent](../companion/Enz.md#s1)

## 表象把上帝的诸规定用一个「也」字连起来

[§20，GW 20，62–65 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-20>)

> durch das bloße Auch

造物主、全智、全能各说出一项规定。表象把它们系在上帝这同一个主词上，规定彼此仍然外在。附释接着举出普遍与特殊、原因与结果，说明知性怎样把必然的联系带进来。

### 0940

推论　[`connectedByTheBareAlso`](../../PhilosophyLean/HegelLogicSystem.lean#L1858)

造物主、全智、全能都用来说上帝。若表象只是依次加上这些规定，所加的规定彼此外在，那么造物主和全智、全智和全能虽都连在同一主词上，在这种表象里仍未由内容本身联结起来。

~~~text
∀(P, S : 𝒰) (ascribed : S → P → Prop) (merelyAdded, shareSubject, standApart, internallyConnected : P → P → Prop) (god : S) (creator, wise, powerful : P) . ascribed(god,creator) ⟶ ascribed(god,wise) ⟶ ascribed(god,powerful) ⟶ merelyAdded(creator,wise) ⟶ merelyAdded(wise,powerful) ⟶ (∀(s : S) (p, q : P) . ascribed(s,p) ⟶ ascribed(s,q) ⟶ shareSubject(p,q)) ⟶ (∀(p, q : P) . merelyAdded(p,q) ⟶ standApart(p,q)) ⟶ (∀(p, q : P) . standApart(p,q) ⟶ ¬internallyConnected(p,q)) ⟶ shareSubject(creator,wise) ∧ shareSubject(wise,powerful) ∧ ¬internallyConnected(creator,wise) ∧ ¬internallyConnected(wise,powerful)
~~~

**范围**　第 20 节附释说的是列举规定时表象的方式。internallyConnected 指表象已把内容的必然联系说了出来。

## 说「我」时意指的这个我和每个人都说的我

[§20，GW 20，62–65 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-20>)

> was ich sage, Ich, ist eben jeder

附释把「我」接在「这个」「这里」「现在」之后。我所指的是排除一切他人的这个我，可是每一个别人说「我」也都这样排除他人。黑格尔随后还从这种共同性说到抽去一切特殊规定的自我关系。

### 0941

推论　[`theUniversalityOfSayingI`](../../PhilosophyLean/HegelLogicSystem.lean#L1872)

若说「我」各自意指自身而排除他人，说「我」的又无一不是我，那么不同的两人说「我」时，各自意指自己，排除了对方，而两人都在所说的「我」之内。

~~~text
∀(S : 𝒰) (saysI : S → Prop) (means : S → S → Prop) (fallsUnderI : S → Prop) . (∀(s : S) . saysI(s) ⟶ means(s,s) ∧ (∀(u : S) . u ≠ s ⟶ ¬means(s,u))) ⟶ (∀(s : S) . saysI(s) ⟶ fallsUnderI(s)) ⟶ (∀(a, b : S) . saysI(a) ⟶ saysI(b) ⟶ a ≠ b ⟶ means(a,a) ∧ ¬means(a,b) ∧ means(b,b) ∧ ¬means(b,a) ∧ fallsUnderI(a) ∧ fallsUnderI(b))
~~~

**范围**　第 20 节附释区分意指和说出。fallsUnderI 只取人人共有的这一面。黑格尔称共同性是普遍性的一种外在形式。

## 反思改变内容在感觉、直观和表象中原有的方式

[§§21–22，GW 20，65–66 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-22>)

> nur vermittels einer Veränderung

反思的产物是普遍者。第 21 节说其中有事情的本质，第 22 节便从反思在最初的呈现方式上作出的改变，说明事情的真实本性怎样进入意识。

### 0942

推论　[`reflectionChangesTheInitialForm`](../../PhilosophyLean/HegelLogicSystem.lean#L1885)

若事物的真实本性进入意识须经过反思，反思要改变内容最初呈现的方式，那么在真实本性显现时，至少有一种原有的呈现方式已被改变。若各种原有的方式全都保持不动，便还没有这种显现。

~~~text
∀(O, F : 𝒰) (initial, alteredByReflection : O → F → Prop) (natureAppears, reflected : O → Prop) . (∀(x : O) . natureAppears(x) ⟶ reflected(x)) ⟶ (∀(x : O) . reflected(x) ⟶ (∃(f : F) . initial(x,f) ∧ alteredByReflection(x,f))) ⟶ (∀(x : O) . natureAppears(x) ⟶ (∃(f : F) . initial(x,f) ∧ alteredByReflection(x,f))) ∧ (∀(x : O) . (∀(f : F) . initial(x,f) ⟶ ¬alteredByReflection(x,f)) ⟶ ¬natureAppears(x))
~~~

**范围**　第 22 节特说改变的是内容最初在感觉、直观和表象中存在的方式。natureAppears 取本性进入意识，改变这种方式的必要性来自黑格尔对反思的说明。

## 反思所显的真实本性也是我的思维活动的产物

[§§21–24，GW 20，65–68 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-23>)

> das Erzeugnis meines Geistes

第 23 节把「我的活动」和「真实本性显出来」连在同一次反思上。附释说就形式而言我放下自己的特殊意见，就内容而言我深入事情本身。第 24 节便能称这类思想为客观思想。

### 0943

推论　[`myThinkingAndTheNatureOfTheThing`](../../PhilosophyLean/HegelLogicSystem.lean#L1901)

设反思一件事会产生说出事情本性的思想。若这一反思是我作为思维主体的自由活动，它的产物就是我的思维的产物，那么恰是这个产物说出了事情的本性。照第 24 节给的说明，它就可称为客观思想。

~~~text
∀(A, O, T : 𝒰) (reflectionOn : A → O → Prop) (produces : A → T → Prop) (expressesNature : T → O → Prop) (mine, freeActivity : A → Prop) (productOfMyThinking, objectiveThought : T → Prop) . (∀(a : A) (x : O) . reflectionOn(a,x) ⟶ (∃(t : T) . produces(a,t) ∧ expressesNature(t,x))) ⟶ (∀(a : A) . mine(a) ⟶ freeActivity(a)) ⟶ (∀(a : A) (t : T) . freeActivity(a) ⟶ produces(a,t) ⟶ productOfMyThinking(t)) ⟶ (∀(t : T) (x : O) . productOfMyThinking(t) ⟶ expressesNature(t,x) ⟶ objectiveThought(t)) ⟶ (∀(a : A) (x : O) . reflectionOn(a,x) ⟶ mine(a) ⟶ (∃(t : T) . productOfMyThinking(t) ∧ expressesNature(t,x) ∧ objectiveThought(t)))
~~~

**范围**　mine 限于第 23 节所说处在单纯普遍性中的我自己的思维活动。它的自由在附释里同放下个人成见、让事情在自己里面起作用相联。

## 思想囿于有限规定时真理不能进入思维

[§25，GW 20，68–69 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-25>)

> mit einem festen Gegensatze behaftet

第 25 节从「客观思想」中听出了对立。思想的规定若同客观者永远对峙，或因内容有限而彼此对峙又同绝对者对峙，对立都已经固定下来。黑格尔把只活动在这类规定中的思维叫作知性。

### 0944

推论　[`thoughtConfinedToFiniteDeterminations`](../../PhilosophyLean/HegelLogicSystem.lean#L1918)

若思想规定只停留在主观方面或因内容受限而固守对立，这样固定在对立中的规定都不适合真理，而真理进入思维总要有适合它的规定，那么只在这两种有限规定中活动的思维就容纳不了真理。

~~~text
∀(T, D : 𝒰) (uses : T → D → Prop) (subjectiveOnly, limitedContent, fixedOpposition, adequateToTruth : D → Prop) (truthEnters : T → Prop) . (∀(d : D) . subjectiveOnly(d) ∨ limitedContent(d) ⟶ fixedOpposition(d)) ⟶ (∀(d : D) . fixedOpposition(d) ⟶ ¬adequateToTruth(d)) ⟶ (∀(t : T) . truthEnters(t) ⟶ (∃(d : D) . uses(t,d) ∧ adequateToTruth(d))) ⟶ (∀(t : T) . (∀(d : D) . uses(t,d) ⟶ subjectiveOnly(d) ∨ limitedContent(d)) ⟶ ¬truthEnters(t))
~~~

**范围**　subjectiveOnly 与 limitedContent 分别取第 25 节末列举的两种有限性，都含有同对方保持对立的意思。至少有一项规定须适合真理，是对原文推理条件的展开。

## 有限谓词已经说不尽表象的丰富内容

[§§28–29，GW 20，70–71 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-29>)

> der Fülle der Vorstellung

旧形而上学以思维规定为事物的基本规定，又直接把抽象的思维规定当作真理的谓词。第 29 节先拿人们关于上帝、自然和精神的表象来比，指出每一谓词内容的局限。

### 0945

推论　[`theLimitedContentOfAPredicate`](../../PhilosophyLean/HegelLogicSystem.lean#L775)

若一个有限谓词总会遗漏这个主词的表象中已有的某项规定，而说尽表象的内容就须把其中各项都说出来，那么这样的谓词独自一个便说不尽这表象。

~~~text
∀(S, P, D : 𝒰) (finitePredicate, exhausts : P → S → Prop) (inRepresentation : S → D → Prop) (expresses : P → D → Prop) . (∀(p : P) (s : S) . finitePredicate(p,s) ⟶ (∃(d : D) . inRepresentation(s,d) ∧ ¬expresses(p,d))) ⟶ (∀(p : P) (s : S) . exhausts(p,s) ⟶ (∀(d : D) . inRepresentation(s,d) ⟶ expresses(p,d))) ⟶ (∀(p : P) (s : S) . finitePredicate(p,s) ⟶ ¬exhausts(p,s))
~~~

**范围**　第 29 节的比较先限于表象已经有的丰富内容。用至少有一项说不出来具体解释谓词在这里的有限性。

## 列举许多神名仍沿用同一个主词来连结诸规定

[§§20、29，GW 20，62–65、71 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-29>)

> die vielen Namen

第 29 节的附释说到用许多神名补救第一个缺点，又说名字应有无限之多。正文还指出另一层困难。名下各项内容相异，共同归属于一主词才把它们连在一起。

### 0946

推论　[`manyNamesOfTheSameSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L1932)

设列举的神名只靠说同一个主词才联系起来。若以这种方式并列的不同内容仍彼此外在，那么列出的神名只要有两个说的内容不同，就能指出两项规定，既靠同一个主词联在一起，就其内容说又还彼此外在。

~~~text
∀(S, P : 𝒰) (nameOf : P → S → Prop) (differsInContent, linkedBySubject, takenExternally : P → P → Prop) . (∀(s : S) (p, q : P) . nameOf(p,s) ⟶ nameOf(q,s) ⟶ linkedBySubject(p,q)) ⟶ (∀(p, q : P) . linkedBySubject(p,q) ⟶ differsInContent(p,q) ⟶ takenExternally(p,q)) ⟶ (∀(s : S) . (∃(p, q : P) . nameOf(p,s) ∧ nameOf(q,s) ∧ differsInContent(p,q)) ⟶ (∃(p, q : P) . nameOf(p,s) ∧ nameOf(q,s) ∧ linkedBySubject(p,q) ∧ takenExternally(p,q)))
~~~

**范围**　linkedBySubject 指所给的联系只在共同主词上。这里取黑格尔关于列举方式的判断。第 29 节附释把许多神名的用法归给他所谓的「东方人」。

## 拿表象作尺度时主词的内容尚待谓词规定

[§§30–31，GW 20，71–72 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-31>)

> erst das Prädikat sagt aus

旧形而上学用关于灵魂、世界和上帝的现成表象衡量谓词是否合适。说「上帝是永恒的」，开头已经说出上帝这个名字，要说上帝是什么却正有待于后面的谓词。

### 0947

推论　[`theSubjectDeterminedByItsPredicate`](../../PhilosophyLean/HegelLogicSystem.lean#L1946)

把开头的表象当作判断谓词是否合适的尺度。若谓词才说出这个主词是什么，因而表象本身还得借思维来确定，那么拿来当尺度的恰是本身还须经思维确定、并未预先确定的那个表象。

~~~text
∀(S, P : 𝒰) (measures, suppliesDetermination : S → P → Prop) (fixedBefore, needsThought : S → Prop) . (∀(s : S) (p : P) . suppliesDetermination(s,p) ⟶ needsThought(s)) ⟶ (∀(s : S) . needsThought(s) ⟶ ¬fixedBefore(s)) ⟶ (∀(s : S) (p : P) . measures(s,p) ⟶ suppliesDetermination(s,p) ⟶ measures(s,p) ∧ needsThought(s) ∧ ¬fixedBefore(s))
~~~

**范围**　suppliesDetermination 说这一个主词由相应的谓词得到规定。fixedBefore 说表象在作这种规定之前已经给了确切内容。

## 把有限属性无限提高到只剩下一个名字

[§36，GW 20，74 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-36>)

> ihr bloß ein Name gelassen

理性神学把正义、善良、能力、智慧等说成神相对于有限处境的属性，又要求它们是无限的。第 36 节附释追究单靠量的提高来化解这个矛盾的后果。

### 0948

推论　[`divineAttributesRaisedBeyondDetermination`](../../PhilosophyLean/HegelLogicSystem.lean#L1958)

若神相对于有限处境的属性本身也属有限，而对它的无限性要求在这种神学里只好靠量的提高来满足，提高到无规定就使属性丧失原有内容而只留下名字，那么这种有限而又被要求为无限的属性，照此处理便只余其名。

~~~text
∀(P : 𝒰) (relatesToFinite, finiteInKind, requiredInfinite, raisedWithoutLimit, indeterminate, keepsItsContent, nameRemains : P → Prop) . (∀(p : P) . relatesToFinite(p) ⟶ finiteInKind(p)) ⟶ (∀(p : P) . finiteInKind(p) ⟶ requiredInfinite(p) ⟶ raisedWithoutLimit(p)) ⟶ (∀(p : P) . raisedWithoutLimit(p) ⟶ indeterminate(p)) ⟶ (∀(p : P) . indeterminate(p) ⟶ ¬keepsItsContent(p) ∧ nameRemains(p)) ⟶ (∀(p : P) . relatesToFinite(p) ⟶ requiredInfinite(p) ⟶ finiteInKind(p) ∧ ¬keepsItsContent(p) ∧ nameRemains(p))
~~~

**范围**　第 36 节附释 c 说的是知性形而上学在这里能采用的做法。由提高到无规定，再由无规定到属性消失，都是黑格尔对这种做法的判断。

## 许多相同知觉与经验的普遍性和必然性

[§§38–39，GW 20，75–77 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-39>)

> aber nicht einen Zusammenhang der Notwendigkeit

经验主义把知觉、感觉和直观的内容提升为一般表象、命题和规律。第 39 节分两次说出其中的困难。许多相同的知觉呈给我们的是数量，看到变化前后相继也还没有看到必然联系。

### 0949

推论　[`repeatedPerceptionsAndNecessity`](../../PhilosophyLean/HegelLogicSystem.lean#L788)

若单凭许多相同知觉还得不到普遍性的根据，单凭前后相继的知觉也还得不到必然联系的根据，而要使一条规律成立须具备这两种根据，那么只诉诸知觉的重复，或只诉诸知觉到的相继，都还不足以给这条规律以根据。

~~~text
∀(P : 𝒰) (manyAlike, observedSequence, warrantsUniversality, warrantsNecessity, warrantsLaw : P → Prop) . (∀(p : P) . manyAlike(p) ⟶ ¬warrantsUniversality(p)) ⟶ (∀(p : P) . observedSequence(p) ⟶ ¬warrantsNecessity(p)) ⟶ (∀(p : P) . warrantsLaw(p) ⟶ warrantsUniversality(p) ∧ warrantsNecessity(p)) ⟶ (∀(p : P) . manyAlike(p) ∨ observedSequence(p) ⟶ ¬warrantsLaw(p))
~~~

**范围**　manyAlike 和 observedSequence 各指单独诉诸相应知觉的论据。普遍性和必然性在这里同属经验的形式。第 39 节分别说明这两项规定同知觉材料的差别。

## 以知觉为真理根据时，规律的普遍性成为习惯

[§39，GW 20，76–77 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-39>)

> eine bloße Gewohnheit

第 39 节把方才所说的经验分析放回经验主义的原则中，普遍性和必然性便成了主观偶然性。附释说到这一立场对于法、伦理和宗教内容的后果，又把休谟的怀疑主义同古代怀疑主义区别开来。

### 0950

推论　[`lawsReducedToHabit`](../../PhilosophyLean/HegelLogicSystem.lean#L1972)

若只以知觉为真理的根据，普遍规律的普遍性又不在知觉中，那么按这一原则规律就没有这样的根据。若留下来的联系遂被看成单纯习惯，而习惯只具有主观偶然性，那么在这种解释下规律也就失去客观性。

~~~text
∀(L : 𝒰) (universalLaw, justifiedInPerception, validOnThisBasis, merelyHabitual, objectiveOnThisBasis : L → Prop) . (∀(l : L) . universalLaw(l) ⟶ ¬justifiedInPerception(l)) ⟶ (∀(l : L) . validOnThisBasis(l) ⟶ justifiedInPerception(l)) ⟶ (∀(l : L) . universalLaw(l) ⟶ ¬validOnThisBasis(l) ⟶ merelyHabitual(l)) ⟶ (∀(l : L) . merelyHabitual(l) ⟶ ¬objectiveOnThisBasis(l)) ⟶ (∀(l : L) . universalLaw(l) ⟶ ¬validOnThisBasis(l) ∧ merelyHabitual(l) ∧ ¬objectiveOnThisBasis(l))
~~~

**范围**　由知觉不能给出这种根据到只剩习惯，另取黑格尔所述的休谟式立场为前提。第 39 节附释把丧失客观性的后果说到了法和伦理的规定及规律。

## 经验中的普遍和必然关系归于思维的自发性

[§§39–41，GW 20，76–79 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-40>)

> der Spontaneität des Denkens

进入批判哲学，同一经验分析中的另一项事实得到坚持。经验中确实有普遍性和必然性，它们同感性材料一样必不可少。第 41 节把这种在经验内部的客观性同经验整体面对物自身时的位置区别开来。

### 0951

推论　[`spontaneityAndTheFormOfExperience`](../../PhilosophyLean/HegelLogicSystem.lean#L2005)

经验中不可少的普遍和必然关系并不来自知觉本身。若依黑格尔所述的批判哲学把这种形式归给思维的自发性，并以它为经验认识的客观方面，而相对于物自身又把整个经验归入主观方面，那么同一形式出自思维的自发性，在经验以内是客观的，相对于物自身又属主观。

~~~text
∀(D : 𝒰) (formOfExperience, fromPerception, fromSpontaneity, objectiveWithinExperience, subjectiveAgainstThingInItself : D → Prop) . (∀(d : D) . formOfExperience(d) ⟶ ¬fromPerception(d)) ⟶ (∀(d : D) . formOfExperience(d) ⟶ ¬fromPerception(d) ⟶ fromSpontaneity(d)) ⟶ (∀(d : D) . formOfExperience(d) ⟶ fromSpontaneity(d) ⟶ objectiveWithinExperience(d)) ⟶ (∀(d : D) . formOfExperience(d) ⟶ subjectiveAgainstThingInItself(d)) ⟶ (∀(d : D) . formOfExperience(d) ⟶ fromSpontaneity(d) ∧ objectiveWithinExperience(d) ∧ subjectiveAgainstThingInItself(d))
~~~

**范围**　formOfExperience 取经验中普遍和必然的关系。由未出自知觉到属于自发性依据第 40 节。第 41 节扩大主观与客观的对立所指的范围，后两项判断各有自己的范围。

## 自我把感性杂多联结在一个意识之内

[§42，GW 20，79–80 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-42>)

> in eine ursprüngliche Verbindung

第 42 节先在内容与时空形式上说明感性杂多，再说我把它同自己联系起来，在一个意识中统一它。范畴在这个叙述里就是这样联系的确定方式。

### 0952

推论　[`formsOfOriginalCombination`](../../PhilosophyLean/HegelLogicSystem.lean#L1990)

若我把感性杂多统一在一个意识中就使它有了原初的联系，而这种联系有其确定的方式，确定的联系方式就是范畴，那么在这个意识中统一起来的杂多就有了原初联系，且存在一种范畴是它的联系方式。

~~~text
∀(M, C, W : 𝒰) (manifold : M → Prop) (unifies : C → M → Prop) (modeOf : W → C → M → Prop) (originalConnection : C → M → Prop) (category : W → Prop) . (∀(c : C) (m : M) . manifold(m) ⟶ unifies(c,m) ⟶ originalConnection(c,m)) ⟶ (∀(c : C) (m : M) . originalConnection(c,m) ⟶ (∃(w : W) . modeOf(w,c,m))) ⟶ (∀(w : W) (c : C) (m : M) . modeOf(w,c,m) ⟶ category(w)) ⟶ (∀(m : M) (c : C) . manifold(m) ⟶ unifies(c,m) ⟶ originalConnection(c,m) ∧ (∃(w : W) . modeOf(w,c,m) ∧ category(w)))
~~~

**范围**　c 指一个意识，m 指它所统一的感性杂多，modeOf 取第 42 节末所谓联系的确定方式。各个范畴如何找到，另见该节附释。

## 从现成判断形式取得的范畴与思维规定的必然性

[§42，GW 20，79–80 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-42>)

> aus dem Denken selbst abgeleitet

说过纯粹统觉以后，黑格尔在附释中问，从全然抽象的我怎样达到它的规定即范畴。他把康德取得判断种类的途径说成经验的列举，又肯定费希特要求从思维本身推演这些规定。

### 0953

推论　[`categoriesAndTheGivenFormsOfJudgment`](../../PhilosophyLean/HegelLogicSystem.lean#L2020)

若一范畴只从现成列出的某种判断形式中取得，所得就还只是一项经验的列举，未曾从思维自身推演出来。而若要显示思维规定的必然性须有这样的推演，那么这样取得的范畴还没有由此显示其必然性。

~~~text
∀(C, J : 𝒰) (borrowedFrom : C → J → Prop) (listed : J → Prop) (enumeratedOnly, deducedFromThinking, shownNecessary : C → Prop) . (∀(c : C) (j : J) . borrowedFrom(c,j) ⟶ listed(j) ⟶ enumeratedOnly(c)) ⟶ (∀(c : C) . enumeratedOnly(c) ⟶ ¬deducedFromThinking(c)) ⟶ (∀(c : C) . shownNecessary(c) ⟶ deducedFromThinking(c)) ⟶ (∀(c : C) . (∃(j : J) . borrowedFrom(c,j) ∧ listed(j)) ⟶ enumeratedOnly(c) ∧ ¬shownNecessary(c))
~~~

**范围**　borrowedFrom 指仅依所列判断类型取出相应规定。「经验地列出」是黑格尔在第 42 节附释中对康德做法的判断。

## 知觉经范畴成为经验，范畴的运用又有赖于所给材料

[§§43–44，GW 20，80–81 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-43>)

> durch den gegebenen Stoff bedingt

按黑格尔所述，范畴使单纯知觉具有客观性，单独取来却是空的。第 44 节用「绝对者并不在知觉中给出」接续这个限制。

### 0954

推论　[`theLimitOfTheUseOfCategories`](../../PhilosophyLean/HegelLogicSystem.lean#L802)

若范畴的规定作用须有知觉所给的材料，运用于所给的材料就使知觉上升为经验，而绝对者并没有在知觉中给出，那么每个范畴虽使它所规定的知觉内容上升为经验，却不能如此规定绝对者。

~~~text
∀(C, O : 𝒰) (category : C → Prop) (determines, raisesToExperience : C → O → Prop) (givenInPerception : O → Prop) (absolute : O) . (∀(c : C) (x : O) . category(c) ⟶ determines(c,x) ⟶ givenInPerception(x)) ⟶ (∀(c : C) (x : O) . category(c) ⟶ givenInPerception(x) ⟶ determines(c,x) ⟶ raisesToExperience(c,x)) ⟶ ¬givenInPerception(absolute) ⟶ (∀(c : C) . category(c) ⟶ (∀(x : O) . determines(c,x) ⟶ raisesToExperience(c,x)) ∧ ¬determines(c,absolute))
~~~

**范围**　determines 限于第 43 节所述范畴的认识作用。第 44 节明列绝对者未在知觉中给出这一前提。

## 空的彼岸本身是思维抽象的产物

[§§44–46，GW 20，80–82 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-44>)

> das Produkt des Denkens

说物自身时把它对意识所是的一切抽去，包括一切感觉规定和确定的思想。第 44 节附释叫人回看把它留成一个彼岸的这次抽象。第 46 节再说，认识对象须知其确定的内容。

### 0955

推论　[`theBeyondAsAProductOfAbstraction`](../../PhilosophyLean/HegelLogicSystem.lean#L2035)

若抽去对象对意识所具有的一切感觉规定和确定思想，这一抽象又是思维自己的活动，那么它的产物按第 44 节的解释可以认作那个空的彼岸。若认识确定内容须有一项这样的内容规定留下，单就这个抽象结果便还没有对确定内容的认识。

~~~text
∀(O, D : 𝒰) (retains : O → D → Prop) (abstractedFromAll, productOfThought, knownAsBeyond, knownInContent : O → Prop) . (∀(x : O) . abstractedFromAll(x) ⟶ (∀(d : D) . ¬retains(x,d))) ⟶ (∀(x : O) . abstractedFromAll(x) ⟶ productOfThought(x)) ⟶ (∀(x : O) . productOfThought(x) ⟶ (∀(d : D) . ¬retains(x,d)) ⟶ knownAsBeyond(x)) ⟶ (∀(x : O) . knownInContent(x) ⟶ (∃(d : D) . retains(x,d))) ⟶ (∀(x : O) . abstractedFromAll(x) ⟶ productOfThought(x) ∧ knownAsBeyond(x) ∧ ¬knownInContent(x))
~~~

**范围**　knownAsBeyond 指知道这个抽象物是只有否定规定的彼岸。第 46 节说认识是知道对象的确定内容。D 只取已被抽去的各项内容规定。

## 从自我的同一到灵魂的同一，经验规定与思维规定的差别

[§47，GW 20，82–84 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-47>)

> numerisch-identisch

黑格尔在这里重述对旧心理学的批判。第三项从我在意识杂多中是同一个，换成灵魂在不同时间数目上同一。附释又指出，经验本身恰要把知觉的规定转成思维规定。

### 0956

推论　[`theChangeOfDeterminationsInPsychologyAndExperience`](../../PhilosophyLean/HegelLogicSystem.lean#L2053)

旧心理学把我在意识杂多中的同一换成灵魂在不同时间的数的同一。若经验规定与思维规定有别，而取得经验也须把知觉的规定转成思维规定，那么在旧心理学的替换中前后两项确有区别，形成经验时也有这种前后两项有别的转换。

~~~text
∀(D : 𝒰) (empirical, thoughtDetermination : D → Prop) (substitutes, experience, converts : D → D → Prop) (sameI, numericalIdentity : D) . empirical(sameI) ⟶ thoughtDetermination(numericalIdentity) ⟶ substitutes(sameI,numericalIdentity) ⟶ (∀(p, q : D) . empirical(p) ⟶ thoughtDetermination(q) ⟶ p ≠ q) ⟶ (∀(p, q : D) . experience(p,q) ⟶ empirical(p) ∧ thoughtDetermination(q) ∧ converts(p,q)) ⟶ (∃(p, q : D) . experience(p,q)) ⟶ (substitutes(sameI,numericalIdentity) ∧ sameI ≠ numericalIdentity) ∧ (∃(p, q : D) . experience(p,q) ∧ converts(p,q) ∧ p ≠ q)
~~~

**范围**　第 47 节正文转述对旧心理学的批评，附释再把批评所据的差异放回康德论经验的语境。这里依黑格尔的重述，指出两处共有的差异，尚未据此认定从自我的同一到灵魂的同一这一步成立。

## 把二律背反归到范畴的运用上

[§§46、48，GW 20，82、84–85 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-48>)

> dieses Anwenden sei notwendig

两项相反的命题都须以同等的必然性加以断言。黑格尔重视这个发现。对「理性只因使用范畴才陷入矛盾」的说法，他紧接着指出，认识的理性在这里根本没有别的规定可用。

### 0957

推论　[`reasonAndNecessaryAntinomy`](../../PhilosophyLean/HegelLogicSystem.lean#L2069)

若理性要认识世界的无条件者只能使用范畴，而这样使用范畴就得对同一对象断言两个相反的命题，那么理性作这种认识就得作这两项断言。放弃范畴的运用，也就放弃了这里所说的认识。

~~~text
∀(A, J : 𝒰) (thinksWorld, usesCategories : A → Prop) (mustAssert : A → J → Prop) (opposed : J → J → Prop) . (∀(a : A) . thinksWorld(a) ⟶ usesCategories(a)) ⟶ (∀(a : A) . thinksWorld(a) ⟶ usesCategories(a) ⟶ (∃(p, q : J) . opposed(p,q) ∧ mustAssert(a,p) ∧ mustAssert(a,q))) ⟶ (∀(a : A) . thinksWorld(a) ⟶ (∃(p, q : J) . opposed(p,q) ∧ mustAssert(a,p) ∧ mustAssert(a,q))) ∧ (∀(a : A) . ¬usesCategories(a) ⟶ ¬thinksWorld(a))
~~~

**范围**　第 48 节附释接续第 46 节所说理性无别的规定可用。mustAssert 指不得不作某种断言。两个命题说的是同一对象，证明没有把相反的内容各自断为真。

## 从世界上升到神时中介本身的扬弃

[§§49–50，GW 20，86–89 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-50>)

> das Moment der Negation

思考眼前的世界使它的经验形式发生变化。黑格尔从「世界是偶然的」中读出世界自身的虚无性，认为以推论表述这一上升时，正是这层否定容易隐去。

### 0958

推论　[`theMediationOfTheAscent`](../../PhilosophyLean/HegelLogicSystem.lean#L2081)

世界有存在，又作为偶然者成为上升的出发点。若它的偶然性表明这还不是真实的存在，而这样的出发点只作为消逝者起中介作用，因而中介也随之扬弃，那么上升中既承认世界有存在，又否定它是真实的存在，世界作为中介也就在这一中介中消逝。

~~~text
∀(W : 𝒰) (startingPoint, contingent, hasBeing, trueBeing, mediatesAsVanishing, mediationCancelled : W → Prop) . (∀(w : W) . contingent(w) ⟶ ¬trueBeing(w)) ⟶ (∀(w : W) . startingPoint(w) ⟶ hasBeing(w) ⟶ ¬trueBeing(w) ⟶ mediatesAsVanishing(w)) ⟶ (∀(w : W) . mediatesAsVanishing(w) ⟶ mediationCancelled(w)) ⟶ (∀(w : W) . startingPoint(w) ⟶ hasBeing(w) ⟶ contingent(w) ⟶ hasBeing(w) ∧ ¬trueBeing(w) ∧ mediatesAsVanishing(w) ∧ mediationCancelled(w))
~~~

**范围**　第 50 节附释第一点批评把上升说成从一个保留不动的存在者推到另一个。mediationCancelled 说世界作为神的固定根据的地位被取消。

## 概念中的直接自我关系与最贫乏的规定「有」

[§51，GW 20，90–92 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-51>)

> unmittelbare Beziehung auf sich selbst

百塔勒的例子说的是有限东西的实存可以同它的概念分开。黑格尔接下来的正面理由落在他所谓最贫乏的一项规定上。他把概念就其最抽象的意义说成扬弃中介而来的直接自我关系。

### 0959

推论　[`theConceptAndThePoorestDetermination`](../../PhilosophyLean/HegelLogicSystem.lean#L2096)

若概念至少包含一项从中介的扬弃中产生的自我关系，这种关系因而是直接的自我关系，而这样的规定就叫作最抽象的「有」，那么概念即使取最抽象的意思，也已经包含「有」这一规定。

~~~text
∀(C, D : 𝒰) (concept : C → Prop) (contains : C → D → Prop) (throughSublatedMediation, immediateSelfRelation : D → Prop) (being : D) . (∀(c : C) . concept(c) ⟶ (∃(d : D) . contains(c,d) ∧ throughSublatedMediation(d))) ⟶ (∀(d : D) . throughSublatedMediation(d) ⟶ immediateSelfRelation(d)) ⟶ (∀(d : D) . immediateSelfRelation(d) ⟶ d = being) ⟶ (∀(c : C) . concept(c) ⟶ contains(c,being))
~~~

**范围**　第 51 节附释明说这还是形式的规定。being 按「有就只是这个」取直接自我关系的意义。黑格尔在此特意区别了眼前纸张那样的感性实存。

## 实践理性要求善在世界中有实存

[§§53–54，GW 20，92–93 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-54>)

> daß das Gute weltliches Dasein

第 53 节说到自由的客观法则，第 54 节先说规定自身的准则仍是不矛盾，随即转入实践理性之所以是实践的那项要求。善还应当有外在的客观性。

### 0960

推论　[`practicalReasonDemandsTheGoodInTheWorld`](../../PhilosophyLean/HegelLogicSystem.lean#L2143)

若理性在严格的实践意义上既设定善，又要求善在世界中有实存，而这后一要求就是要求善有客观性，那么实践理性设定善并要求它有客观性，便不止于在自身之内设定善。

~~~text
∀(A : 𝒰) (practical, setsGood, demandsExternalExistence, demandsObjectivity, merelyInward : A → Prop) . (∀(a : A) . practical(a) ⟶ setsGood(a) ∧ demandsExternalExistence(a)) ⟶ (∀(a : A) . demandsExternalExistence(a) ⟶ demandsObjectivity(a)) ⟶ (∀(a : A) . merelyInward(a) ⟶ ¬demandsObjectivity(a)) ⟶ (∀(a : A) . practical(a) ⟶ setsGood(a) ∧ demandsObjectivity(a) ∧ ¬merelyInward(a))
~~~

**范围**　第 54 节把这项要求称为实践理性的悬设。demandsObjectivity 说的是要求有客观性。善在世界中的实现要到第 59–60 节再论。

## 直观的知性中普遍者自己规定特殊者

[§§55–56，GW 20，93–95 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-55>)

> durch dies Allgemeine selbst bestimmt

第 55 节把反思判断力的原则说成一种直观的知性。在艺术作品和有机自然中，特殊者同普遍者有了内在的关系。附释由此说到自身具体的普遍者。

### 0961

推论　[`theParticularInAnIntuitiveUnderstanding`](../../PhilosophyLean/HegelLogicSystem.lean#L2157)

就艺术作品或有机自然中经验到的这种统一说，若普遍者自己规定特殊者，而抽象同一不能规定特殊者，能这样规定特殊者的普遍者又是自身具体的，那么这里的普遍者是自身具体的，不能只当作抽象同一。

~~~text
∀(U, P : 𝒰) (experiencedInArtOrLife : U → P → Prop) (determinesParticular : U → P → Prop) (abstractIdentity, concreteUniversal : U → Prop) . (∀(u : U) (p : P) . experiencedInArtOrLife(u,p) ⟶ determinesParticular(u,p)) ⟶ (∀(u : U) (p : P) . abstractIdentity(u) ⟶ ¬determinesParticular(u,p)) ⟶ (∀(u : U) (p : P) . determinesParticular(u,p) ⟶ concreteUniversal(u)) ⟶ (∀(u : U) . (∃(p : P) . experiencedInArtOrLife(u,p)) ⟶ concreteUniversal(u) ∧ ¬abstractIdentity(u))
~~~

**范围**　experiencedInArtOrLife 限于第 55 节指明的这种统一。第 56 节还说，指出它在有限现象中存在，尚未把它认作真理本身。

## 天才所产生的表象使人思想

[§56，GW 20，94–95 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-56>)

> zu denken geben

第 56 节先从主体方面举出对这种统一的经验。天才产生审美理念，自由想象力的表象服务于理念，使人思想，内容又不能在一个概念中表达出来。接下来论鉴赏判断才说到自由的表象与知性的合规律性相合。

### 0962

推论　[`theGeniusAndTheAestheticIdea`](../../PhilosophyLean/HegelLogicSystem.lean#L2172)

若天才在发挥这种能力时产生审美理念，而审美理念是服务于理念、使人思想、其内容不能由一个概念表达的表象，那么在这样的创作中，恰有同一表象既服务于理念、使人思想，又没有一个概念能把它的内容表达出来。

~~~text
∀(G, R, C : 𝒰) (exercisesGenius : G → Prop) (produces : G → R → Prop) (aestheticIdea, servesIdea, givesThought : R → Prop) (expressesContent : C → R → Prop) . (∀(g : G) . exercisesGenius(g) ⟶ (∃(r : R) . produces(g,r) ∧ aestheticIdea(r))) ⟶ (∀(r : R) . aestheticIdea(r) ⟶ servesIdea(r) ∧ givesThought(r) ∧ (∀(c : C) . ¬expressesContent(c,r))) ⟶ (∀(g : G) . exercisesGenius(g) ⟶ (∃(r : R) . produces(g,r) ∧ servesIdea(r) ∧ givesThought(r) ∧ ¬(∃(c : C) . expressesContent(c,r))))
~~~

**范围**　exercisesGenius 指天才确实在产生审美理念的这次活动。把这种能力的发挥列作条件，才可说有这样一个作品中的表象。

## 生命体的各个肢体相互作为手段和目的

[§§57–58，GW 20，95 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-57>)

> alle Glieder ebenso sich gegenseitig Mittel als Zweck

外在合目的性中，目的只是手段和材料外面的一种形式。在生命体中，目的却在材料自身中起作用。由此说到肢体之间各自对于对方的关系。

### 0963

推论　[`theMembersOfALivingWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L2187)

若目的在生命体的材料之中起作用，各肢体因而互为手段，而为某一肢体作手段就以它为目的，那么对同一生命体中不同的两个肢体，各是对方的手段，也各是对方的目的。这里的目的已不能只看作外来的形式。

~~~text
∀(L, M : 𝒰) (living, immanentPurpose, externalFormOnly : L → Prop) (memberOf : M → L → Prop) (meansFor, endFor : M → M → Prop) . (∀(l : L) . living(l) ⟶ immanentPurpose(l)) ⟶ (∀(l : L) . externalFormOnly(l) ⟶ ¬immanentPurpose(l)) ⟶ (∀(l : L) (x, y : M) . immanentPurpose(l) ⟶ memberOf(x,l) ⟶ memberOf(y,l) ⟶ x ≠ y ⟶ meansFor(x,y)) ⟶ (∀(x, y : M) . meansFor(x,y) ⟶ endFor(y,x)) ⟶ (∀(l : L) (x, y : M) . living(l) ⟶ memberOf(x,l) ⟶ memberOf(y,l) ⟶ x ≠ y ⟶ ¬externalFormOnly(l) ∧ meansFor(x,y) ∧ endFor(x,y) ∧ meansFor(y,x) ∧ endFor(y,x))
~~~

**范围**　相互作为手段这一层直接取第 57 节对于内在合目的性的说明。第 58 节接着指出，把目的只归给判断者的表象同这种内在性有冲突。

## 设定终极目的的力量也在世界中实现这个目的

[§§54、59，GW 20，93、96 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-59>)

> die diesen Endzweck selbst setzende

第 54 节说实践理性要求善有世界中的实存。第 59 节用条件式说，照这一原则取理念的完整意义，终极目的即善将由一个第三者在世界中实现。黑格尔把既设定又实现这一目的的力量称为上帝。

### 0964

推论　[`thePowerThatSetsAndRealizesTheEnd`](../../PhilosophyLean/HegelLogicSystem.lean#L2203)

按第 59 节对完整理念的说明，设定终极目的的神圣力量也在世界中实现这一目的。若实现使目的具有外在客观性，那么在这个设想之下，善就具有实践理性所要求的客观性，设定善和实现善的也是同一力量。

~~~text
∀(A, E, W : 𝒰) (onTheUnrestrictedIdea : E → W → Prop) (sets : A → E → Prop) (realizes : A → E → W → Prop) (objectiveIn : E → W → Prop) (divinePower : A → Prop) . (∀(e : E) (w : W) . onTheUnrestrictedIdea(e,w) ⟶ (∃(a : A) . divinePower(a) ∧ sets(a,e) ∧ realizes(a,e,w))) ⟶ (∀(a : A) (e : E) (w : W) . realizes(a,e,w) ⟶ objectiveIn(e,w)) ⟶ (∀(e : E) (w : W) . onTheUnrestrictedIdea(e,w) ⟶ objectiveIn(e,w) ∧ (∃(a : A) . divinePower(a) ∧ sets(a,e) ∧ realizes(a,e,w)))
~~~

**范围**　onTheUnrestrictedIdea 保留原句的条件式。两项活动属于同一力量是这一理念的内容，力量的实际存在没有另在这里得到证明。

## 黑格尔所引康德对终极目的之用途的限定

[§60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> lediglich für die praktische Vernunft

第 60 节的脚注引康德《判断力批判》。「终极目的」只可用于依道德法则活动的实践理性。引文随后把创造的终极目的说成同纯粹实践理性的终极目的相符的那种世界状况。

### 0965

推论　[`thePracticalUseOfFinalEnd`](../../PhilosophyLean/HegelLogicSystem.lean#L2217)

若终极目的这一概念只可用于依道德法则活动的实践理性，而单为理论地评判自然不属于此种用途，那么便没有一种合乎这里限定的用法是把它单用于自然的理论评判。

~~~text
∀(U, E : 𝒰) (useOf : U → E → Prop) (finalEnd : E → Prop) (moralUse, theoreticalJudgmentOfNature : U → Prop) . (∀(u : U) (e : E) . finalEnd(e) ⟶ useOf(u,e) ⟶ moralUse(u)) ⟶ (∀(u : U) . theoreticalJudgmentOfNature(u) ⟶ ¬moralUse(u)) ⟶ (∀(e : E) . finalEnd(e) ⟶ ¬(∃(u : U) . useOf(u,e) ∧ theoreticalJudgmentOfNature(u)))
~~~

**范围**　useOf 取合乎限定的运用。这里是黑格尔转引的康德语句。1830 年本第 69 页脚注标《判断力批判》第 427 页，对读该书第 88 节，学院版第五卷 454 页 34 行至 455 页 4 行。

## 终极目的限为我们的善时，和谐的内容也随之受限

[§§59–60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> Übereinstimmung des Weltzustands

第 59 节说的是理念在全部广度上的统一。第 60 节随即把「善」具体读成我们的实践理性的道德法则，因而和谐所指也限在世界的状况与事件合乎我们的道德这一点上。

### 0966

概念与条件　[`conformityToOurMorality`](../../PhilosophyLean/HegelLogicSystem.lean#L2229)

若善限于我们的道德上的善，这里的和谐意指世界状况和其中发生的事都同这善相符，那么在这样的和谐中，世界状况符合这善，也没有一件发生在其中的事同这善不符。

~~~text
∀(E, W, V : 𝒰) (ourGood : E → Prop) (inHarmonyWith, stateConforms : W → E → Prop) (eventIn : V → W → Prop) (eventConforms : V → E → Prop) . (∀(w : W) (e : E) . ourGood(e) ⟶ (inHarmonyWith(w,e) ↔ stateConforms(w,e) ∧ (∀(v : V) . eventIn(v,w) ⟶ eventConforms(v,e)))) ⟶ (∀(w : W) (e : E) . ourGood(e) ⟶ inHarmonyWith(w,e) ⟶ stateConforms(w,e) ∧ ¬(∃(v : V) . eventIn(v,w) ∧ ¬eventConforms(v,e)))
~~~

**范围**　按第 60 节首句解释 inHarmonyWith。对这个世界中的各件事逐一量化，是对「世界的事件」这一复数说法的展开。是否已有这种和谐，此处仍是条件。

## 只当作应然和信念的和谐

[§60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> nur subjektive Gewißheit

说到和谐的内容，主观与客观的对立原已失去独立性。和谐再被规定为只具有主观的确信时，这个对立又在对和谐的说明中恢复了。

### 0967

推论　[`theHarmonyAsAnOught`](../../PhilosophyLean/HegelLogicSystem.lean#L2296)

若和谐的内容已克服主观与客观的对立，这和谐本身却只被当作应然和信念，因而只有主观确信，缺少相应的客观性，那么依黑格尔的判断，这样规定和谐的地位又恢复了它在内容上克服的那个对立。

~~~text
∀(H : 𝒰) (overcomesOpposition, merelyOught, merelyBelieved, certainty, objective, oppositionReinstated : H → Prop) . (∀(h : H) . merelyOught(h) ⟶ ¬objective(h)) ⟶ (∀(h : H) . merelyBelieved(h) ⟶ certainty(h)) ⟶ (∀(h : H) . certainty(h) ⟶ ¬objective(h) ⟶ oppositionReinstated(h)) ⟶ (∀(h : H) . overcomesOpposition(h) ⟶ merelyOught(h) ⟶ merelyBelieved(h) ⟶ overcomesOpposition(h) ∧ certainty(h) ∧ ¬objective(h) ∧ oppositionReinstated(h))
~~~

**范围**　overcomesOpposition 就和谐的内容说，oppositionReinstated 就赋予这和谐的地位说。第 60 节说缺少实在性时有「只是应当」的限制。

## 把理念的实现移到将来

[§60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> der unendliche Progreß

为化解应然同实在性的冲突，人们把理念的实现推到将来。黑格尔把时间称为感性的条件。若用无限进展来理解这个将来，原有的冲突便被持久地设定下来。

### 0968

推论　[`postponingTheHarmony`](../../PhilosophyLean/HegelLogicSystem.lean#L2242)

把实现一再推到将来。若在这无限进展的每一步，和谐都仍属应然，尚未实现，并且还有这样理解的后一步，而应当实现却尚未实现构成这里的冲突，那么在任一步中都有冲突，还能指出后一步也有这个冲突。

~~~text
∀(S : 𝒰) (stage, stillOught, fulfilled, tension : S → Prop) (later : S → S → Prop) . (∀(s : S) . stage(s) ⟶ stillOught(s) ∧ ¬fulfilled(s) ∧ (∃(t : S) . later(s,t) ∧ stage(t))) ⟶ (∀(s : S) . stillOught(s) ⟶ ¬fulfilled(s) ⟶ tension(s)) ⟶ (∀(s : S) . stage(s) ⟶ tension(s) ∧ (∃(t : S) . later(s,t) ∧ tension(t)))
~~~

**范围**　第 60 节把无限进展说成持久地设定下来的矛盾。stage 限于按这一说法一再推延的进展，各步仍有待实现正是所取的条件。

## 痛感中同一主体的生命感与否定它的个别规定

[§60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> die Allgemeinheit seines Lebensgefühls

黑格尔在讨论认识的界限时举出痛感。活物在否定它的规定中仍维持自己，因而能把这一规定感为自己的欠缺。普遍的生命感同否定它的个别规定都在同一主体中。

### 0969

推论　[`painInTheLivingSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L2280)

痛感中，若活物感到某项个别规定否定自己，自己又维持在其中，而这种维持有赖于普遍的生命感，那么感到痛的这个主体既有普遍的生命感，又有一项否定它的个别规定。这两者的冲突正在它维持自身的这个规定中。

~~~text
∀(S, D : 𝒰) (pain, negativeParticular, persistsIn : S → D → Prop) (senseOfLife : S → Prop) (tensionWithin : S → D → Prop) . (∀(s : S) (d : D) . pain(s,d) ⟶ negativeParticular(s,d) ∧ persistsIn(s,d)) ⟶ (∀(s : S) (d : D) . persistsIn(s,d) ⟶ senseOfLife(s)) ⟶ (∀(s : S) (d : D) . senseOfLife(s) ⟶ negativeParticular(s,d) ⟶ tensionWithin(s,d)) ⟶ (∀(s : S) . (∃(d : D) . pain(s,d)) ⟶ senseOfLife(s) ∧ (∃(d : D) . persistsIn(s,d) ∧ negativeParticular(s,d) ∧ tensionWithin(s,d)))
~~~

**范围**　第 60 节附释特别指出两项都在同一主体里。persistsIn 只取活物在所感受到的否定中维持自身的情形。

## 认识到界限时完整者的理念已经在意识中

[§60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> die Vergleichung mit der vorhandenen Idee

黑格尔说，一种自然规定可以只对我们是界限。把认识上的欠缺知道为欠缺，已经在拿有限者同普遍者、整体和完成者的理念作比较。由这种比较，他说到无限者在意识中的在场。

### 0970

推论　[`knowingALimitationAsSuch`](../../PhilosophyLean/HegelLogicSystem.lean#L2255)

认识的限度要被知道为限度，若须同完整者的理念比较，参加比较的东西又须在意识中，而同完整者相比就已超出这个限度，那么认识限度的当下，意识中已有一个完整者的理念用来比较，意识也已在这一层意义上超出限度。

~~~text
∀(C, L, I : 𝒰) (knowsLimit : C → L → Prop) (comparesWith : C → L → I → Prop) (ideaOfWhole : I → Prop) (present : C → I → Prop) (beyondLimit : C → L → Prop) . (∀(c : C) (l : L) . knowsLimit(c,l) ⟶ (∃(i : I) . comparesWith(c,l,i) ∧ ideaOfWhole(i))) ⟶ (∀(c : C) (l : L) (i : I) . comparesWith(c,l,i) ⟶ present(c,i)) ⟶ (∀(c : C) (l : L) (i : I) . comparesWith(c,l,i) ⟶ ideaOfWhole(i) ⟶ beyondLimit(c,l)) ⟶ (∀(c : C) (l : L) . knowsLimit(c,l) ⟶ (∃(i : I) . ideaOfWhole(i) ∧ present(c,i) ∧ comparesWith(c,l,i)) ∧ beyondLimit(c,l))
~~~

**范围**　第 60 节附释说到「知道界限」时要求无限者已在意识这一边。beyondLimit 专说比较所及。knowsLimit 指主体自己认出了界限。

## 理性的独立性与抽象的内在性

[§60，GW 20，96–99 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> Das Prinzip der Unabhängigkeit der Vernunft

第 60 节附释末尾衡量康德哲学的影响。它使人意识到理性的绝对内在性。黑格尔接着并说两项规定，抽象的内在性无从自己产生确定内容，却又拒绝让具有外在性质的东西在自己里面有效。

### 0971

推论　[`theIndependenceOfReason`](../../PhilosophyLean/HegelLogicSystem.lean#L2269)

若抽象的理性自身不能产生确定的知识或道德法则，而独立的理性又拒绝让外在的东西对自己有效，那么一种知识或道德法则若能为它接受，就既非抽象的理性所能产生，也不能带有这种外在的性质。

~~~text
∀(D : 𝒰) (knowledge, moralLaw, producedByAbstractReason, external, acceptedByReason : D → Prop) . (∀(d : D) . knowledge(d) ∨ moralLaw(d) ⟶ ¬producedByAbstractReason(d)) ⟶ (∀(d : D) . external(d) ⟶ ¬acceptedByReason(d)) ⟶ (∀(d : D) . knowledge(d) ∨ moralLaw(d) ⟶ acceptedByReason(d) ⟶ ¬producedByAbstractReason(d) ∧ ¬external(d))
~~~

**范围**　第 60 节附释末尾一面说这一内在性仍属抽象，一面说理性独立已成普遍原则。证明保留「若为理性接受」这一条件。

## 每一个条件本身又是有条件者

[§§61–62，GW 20，100–102 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-62>)

> durch bedingte Bedingungen

黑格尔把雅可比论战中的认识方式写成从有条件者沿着一系列条件前行。说明一物就是指出使它得到中介的另一物。这一物倘若也只以同样方式得到说明，解释里给出的条件就仍然是有限者。

### 0972

推论　[`conditionedConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L2873)

若在这种解释里说明一物就是指出中介它的另一物，且充当条件的每一项本身又有条件，那么每次解释都能指出另一项有条件者为条件，在这些条件之中找不到无条件者。

~~~text
∀(X : 𝒰) (explained, conditioned, unconditioned : X → Prop) (conditionOf : X → X → Prop) . (∀(x : X) . explained(x) ⟶ (∃(y : X) . conditionOf(y,x) ∧ y ≠ x)) ⟶ (∀(x, y : X) . conditionOf(y,x) ⟶ conditioned(y)) ⟶ (∀(y : X) . unconditioned(y) ⟶ ¬conditioned(y)) ⟶ (∀(x : X) . explained(x) ⟶ (∃(y : X) . conditionOf(y,x) ∧ y ≠ x ∧ conditioned(y)) ∧ ¬(∃(z : X) . conditionOf(z,x) ∧ unconditioned(z)))
~~~

**范围**　第 62 节附释说的是黑格尔所述雅可比论战中所取的认识。conditionOf 限于这种由另一物来中介的关系。y ≠ x 对应「由另一物」。

**相关校读证明**　[Enz.explainingTheCondition](../companion/Enz.md#s2)

## 把理性称为信仰时已经称它为一种知

[§§62–63，GW 20，100–103 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-63>)

> die Vernunft unmittelbares Wissen

这种立场一方面把有中介的知限在有限内容以内，另一方面仍说精神知道上帝。于是在它看来，理性是直接的知，是信仰。第 63 节附释点出「信仰是直接的知」这一定义自身所含的意思。

### 0973

推论　[`faithAsImmediateKnowledge`](../../PhilosophyLean/HegelLogicSystem.lean#L2886)

若有中介的知只有有限的内容，关于神的知却没有这样的有限内容，那么按这里的分类，关于神的知便没有中介，属直接的知。这种知称为信仰时，信仰在这个意义上已被认作一种知。

~~~text
∀(K : 𝒰) (knowsGod, finiteContent, mediated, immediate, faith, knowledge : K → Prop) . (∀(k : K) . mediated(k) ⟶ finiteContent(k)) ⟶ (∀(k : K) . knowsGod(k) ⟶ knowledge(k) ∧ ¬finiteContent(k)) ⟶ (∀(k : K) . knowledge(k) ⟶ ¬mediated(k) ⟶ immediate(k)) ⟶ (∀(k : K) . knowsGod(k) ⟶ immediate(k) ⟶ faith(k)) ⟶ (∀(k : K) . knowsGod(k) ⟶ ¬mediated(k) ∧ immediate(k) ∧ faith(k) ∧ knowledge(k))
~~~

**范围**　这里把无中介就归入直接的知作为所述立场的分类。黑格尔随后考察的恰是把中介排除在直接的知以外这一步。

## 数学家眼前已有的解答从复杂分析而来

[§66，GW 20，107–108 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-66>)

> zu denen eine sehr verwickelte Analysis geführt hat

第 66 节没有把解答当下呈现的样子同它的来历割开。数学家已经熟悉的解答当下就有，而同一解答恰由复杂分析得出。

### 0974

推论　[`theMathematiciansReadySolution`](../../PhilosophyLean/HegelLogicSystem.lean#L2900)

设有第 66 节所举的那种熟习的解答，它当下便在数学家眼前，同时又出自复杂分析。若这样的分析是有中介的活动，则依第 984 项，恰有这一解答既当下呈现又经中介获得，直接呈现就不能一概排除中介。

~~~text
∀(K, A : 𝒰) (readilyPresent, acquiredThroughMediation, familiarSolution : K → Prop) (resultsFrom : K → A → Prop) (analysis, mediatedActivity : A → Prop) . (∀(k : K) (a : A) . resultsFrom(k,a) ⟶ mediatedActivity(a) ⟶ acquiredThroughMediation(k)) ⟶ (∀(k : K) . familiarSolution(k) ⟶ readilyPresent(k) ∧ (∃(a : A) . resultsFrom(k,a) ∧ analysis(a))) ⟶ (∀(a : A) . analysis(a) ⟶ mediatedActivity(a)) ⟶ (∃(k : K) . familiarSolution(k)) ⟶ (∃(k : K) . familiarSolution(k) ∧ readilyPresent(k) ∧ acquiredThroughMediation(k)) ∧ ¬(∀(x : K) . readilyPresent(x) ⟶ ¬acquiredThroughMediation(x))
~~~

**范围**　familiarSolution 限于原段明说由复杂分析得出的熟习解答。前提中有一项这样的解答，才有用来说明两者联系的实例。

## 直接的知本身是有中介的知的结果

[§§65–66，GW 20，106–108 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-66>)

> Produkt und Resultat des vermittelten Wissens

把直接的知当作一项事实来考察，便来到经验领域。黑格尔列举熟练的学术知识、技艺和肢体动作，从这些例子中指出有中介的活动如何产生当下的直接性。

### 0984

推论　[`immediacyAsTheResultOfMediation`](../../PhilosophyLean/HegelLogicSystem.lean#L815)

若一项当下就呈现的知是有中介的活动的结果，这项知就既直接在场，又经中介而获得，因而不能说凡直接在场的知都排除了取得它的中介。

~~~text
∀(K, A : 𝒰) (readilyPresent, acquiredThroughMediation : K → Prop) (resultsFrom : K → A → Prop) (mediatedActivity : A → Prop) . (∀(k : K) (a : A) . resultsFrom(k,a) ⟶ mediatedActivity(a) ⟶ acquiredThroughMediation(k)) ⟶ (∀(k : K) . readilyPresent(k) ⟶ (∃(a : A) . resultsFrom(k,a) ∧ mediatedActivity(a)) ⟶ readilyPresent(k) ∧ acquiredThroughMediation(k) ∧ ¬(∀(x : K) . readilyPresent(x) ⟶ ¬acquiredThroughMediation(x)))
~~~

**范围**　readilyPresent 指当下便有这项知，resultsFrom 把这同一项知接回产生它的活动。第 66 节的结论正落在这种产生关系上。

## 宗教和伦理内容成为自觉的知须有教育

[§§67–68，GW 20，108–110 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-67>)

> Verpflichtung einer christlichen Erziehung

谈到关于神、法和伦理的直接知识，黑格尔举出基督教的洗礼。领洗虽是圣礼，还包含继续接受基督教教育的义务。第 68 节又从信仰本身回看它所由产生的提升过程。

### 0975

推论　[`educationAndImmediateConviction`](../../PhilosophyLean/HegelLogicSystem.lean#L2917)

若宗教和伦理的内容成为自觉的知须有一种教养，这种教养又是中介，那么这样的知即使是直接的，也有一种教养既是它所必需的条件又是它的中介。

~~~text
∀(K, E : 𝒰) (religiousOrEthical, conscious, immediate : K → Prop) (requiresFormation, mediatedBy : K → E → Prop) . (∀(k : K) . religiousOrEthical(k) ⟶ conscious(k) ⟶ (∃(e : E) . requiresFormation(k,e))) ⟶ (∀(k : K) (e : E) . requiresFormation(k,e) ⟶ mediatedBy(k,e)) ⟶ (∀(k : K) . religiousOrEthical(k) ⟶ conscious(k) ⟶ immediate(k) ⟶ immediate(k) ∧ (∃(e : E) . requiresFormation(k,e) ∧ mediatedBy(k,e)))
~~~

**范围**　requiresFormation 取第 67 节所列的教育、发展和教养。把它看作使这类内容进入意识的必要条件，依该节所称的普遍经验。

## 理念由存在而为真，存在由理念而为真

[§§64、69–70，GW 20，104–106、110–111 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-70>)

> die Idee nur vermittels des Seins

第 64 节先把这一立场的要旨说成，关于神的表象同对它的存在的确信不可分。第 69–70 节就这种统一的内容指出其中的中介。只作为主观思想的理念和只取自身的存在都还不是真理。

### 0976

推论　[`theIdeaAndBeingThroughOneAnother`](../../PhilosophyLean/HegelLogicSystem.lean#L2930)

若理念同存在在统一中为真，单取任何一项却都还不真，而在这个统一中，理念因而要由存在才为真，存在也要由理念才为真，那么按黑格尔所说的中介，理念以存在为中介，存在又以理念为中介。

~~~text
∀(D : 𝒰) (trueInUnity, trueAlone : D → Prop) (needsOther, mediatedThrough : D → D → Prop) (idea, being : D) . trueInUnity(idea) ⟶ trueInUnity(being) ⟶ ¬trueAlone(idea) ⟶ ¬trueAlone(being) ⟶ (trueInUnity(idea) ⟶ ¬trueAlone(idea) ⟶ needsOther(idea,being)) ⟶ (trueInUnity(being) ⟶ ¬trueAlone(being) ⟶ needsOther(being,idea)) ⟶ (∀(x, y : D) . needsOther(x,y) ⟶ mediatedThrough(x,y)) ⟶ mediatedThrough(idea,being) ∧ mediatedThrough(being,idea)
~~~

**范围**　由单独不真到各以对方为真的条件，限于第 70 节所论这一统一。needsOther 的两个方向都列为解释前提，用来说明直接的知本身的内容。

## 众人同意与内容的必然性

[§71，GW 20，111–113 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-71>)

> der consensus gentium allerdings nicht genügend

从「我在意识中发现」进到「人人都在意识中发现」，还要进到「属于意识的本性」。黑格尔在附释里承认众人同意的分量，又说须从意识中析出个别的、偶然的东西，才能认出自在自为的普遍者。

### 0977

推论　[`consensusAndNecessity`](../../PhilosophyLean/HegelLogicSystem.lean#L2942)

假定人人都在意识中发现这一内容。若这种同意使人有根据推想它属于意识的本性，而知道它的必然性须先把偶然成分分离出来，那么在这项反思还没有做的时候，已有这样的推想，却还没有对必然性的认识。

~~~text
∀(P, C : 𝒰) (finds : P → C → Prop) (agreement, presumption, separatesContingent, knowsNecessary : C → Prop) . (∀(c : C) . (∀(p : P) . finds(p,c)) ⟶ agreement(c)) ⟶ (∀(c : C) . agreement(c) ⟶ presumption(c)) ⟶ (∀(c : C) . knowsNecessary(c) ⟶ separatesContingent(c)) ⟶ (∀(c : C) . (∀(p : P) . finds(p,c)) ⟶ ¬separatesContingent(c) ⟶ presumption(c) ∧ ¬knowsNecessary(c))
~~~

**范围**　第 71 节附释把众人一致的意见称为可以重视的一项预断。这里把人人同意作为条件，另取黑格尔关于分离偶然成分的要求。

## 从只知神存在到把神知道为精神

[§§73–74，GW 20，113–114 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-74>)

> das Wissen von Gott als Geist

把关于神的直接知识限于「神存在」，就还没有说神是什么。黑格尔随即指出，把神称为精神须把神知道为自身同自己中介的，这样的知已含有中介。

### 0978

推论　[`knowingGodAsSpirit`](../../PhilosophyLean/HegelLogicSystem.lean#L2954)

若要把神知道为精神，就须知道神自身同自己中介，而这样的知也就包含中介，那么知道神是精神必然包含中介。只知神存在并以此排除中介的知，便还没有把神知道为精神。

~~~text
∀(K : 𝒰) (knowsAsSpirit, knowsSelfMediation, includesMediation, knowsOnlyThatGodIs : K → Prop) . (∀(k : K) . knowsAsSpirit(k) ⟶ knowsSelfMediation(k)) ⟶ (∀(k : K) . knowsSelfMediation(k) ⟶ includesMediation(k)) ⟶ (∀(k : K) . knowsOnlyThatGodIs(k) ⟶ ¬includesMediation(k)) ⟶ (∀(k : K) . knowsAsSpirit(k) ⟶ includesMediation(k)) ∧ (∀(k : K) . knowsOnlyThatGodIs(k) ⟶ ¬knowsAsSpirit(k))
~~~

**范围**　knowsOnlyThatGodIs 取第 73 节的限制，凡涉及神是什么的有中介的认识都被排除。第 74 节从精神这一规定说到中介。

## 自身中介也是对自身的直接关系

[§§74–75，GW 20，114–115 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-74>)

> unmittelbare Beziehung auf sich selbst

第 74 节末说，真的内容既然不是有限的，就不以别的东西为中介，而是自身同自己中介。第 75 节回顾论证时把逻辑学和整个哲学举作这种认识的例子。

### 0979

推论　[`mediationThatSublatesItself`](../../PhilosophyLean/HegelLogicSystem.lean#L2967)

若真的内容不是有限者，靠别的东西来中介的则是有限者，那么真的内容就不靠别的东西来中介。若它由此而自身中介，自身中介又是对自身的直接关系，那么在这内容上便同时有自身中介和对自身的直接关系。

~~~text
∀(C : 𝒰) (trueContent, finite, mediatedByAnother, selfMediating, immediateSelfRelation : C → Prop) . (∀(c : C) . trueContent(c) ⟶ ¬finite(c)) ⟶ (∀(c : C) . mediatedByAnother(c) ⟶ finite(c)) ⟶ (∀(c : C) . trueContent(c) ⟶ ¬mediatedByAnother(c) ⟶ selfMediating(c)) ⟶ (∀(c : C) . selfMediating(c) ⟶ immediateSelfRelation(c)) ⟶ (∀(c : C) . trueContent(c) ⟶ ¬mediatedByAnother(c) ∧ selfMediating(c) ∧ immediateSelfRelation(c))
~~~

**范围**　从不靠他物中介到自身中介是第 74 节末的进一步规定，须另列为前提。第 75 节回顾时把这一步说成中介在中介中扬弃自身。

## 外在事物的实存可以同它的概念分开

[§76，GW 20，115–116 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-76>)

> von ihrem Begriff, Wesen trennbar

在思维者的思维与存在、神的表象与存在这两项之后，第 76 节第三点说到感性意识。按黑格尔的判断，感性直接把握的外物转瞬即过，这些外物只有可以同其本质分离的实存。

### 0980

推论　[`theContingentExistenceOfExternalThings`](../../PhilosophyLean/HegelLogicSystem.lean#L3236)

若感性外物的存在是偶然的，偶然的实存可以同它的概念分开，而必然的实存须同概念不可分，那么这样的外物只有偶然的、同概念可分的实存，没有这里所说的必然的实存。

~~~text
∀(X : 𝒰) (externalThing, contingentExistence, separableFromConcept, necessaryExistence : X → Prop) . (∀(x : X) . externalThing(x) ⟶ contingentExistence(x)) ⟶ (∀(x : X) . contingentExistence(x) ⟶ separableFromConcept(x)) ⟶ (∀(x : X) . necessaryExistence(x) ⟶ ¬separableFromConcept(x)) ⟶ (∀(x : X) . externalThing(x) ⟶ contingentExistence(x) ∧ separableFromConcept(x) ∧ ¬necessaryExistence(x))
~~~

**范围**　前两项规定取第 76 节第三点。necessaryExistence 的条件依同节第二点所说存在同概念不可分来读。

**相关校读证明**　[Enz.inseparabilityAndContingentExistence](../companion/Enz.md#s3)

## 笛卡尔的开端与直接知识所定的界限

[§§76–77，GW 20，115–117 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-77>)

> fort zu weiterer entwickelter Erkenntnis

第 76 节把直接知识的原则同笛卡尔的开端对读。到第 77 节第一点，比较落在从这样的开端继续怎样做。黑格尔把笛卡尔的推进同近代直接知识对神的认识所设的限制分别写出。

### 0981

推论　[`fromImmediateBeginningToFurtherKnowledge`](../../PhilosophyLean/HegelLogicSystem.lean#L3250)

按第 76 节所说的直接性，两个立场有共同的开端。笛卡尔的哲学由此继续展开认识。近代直接知识的立场则认为循有限中介所得的知只及有限者。若以此要求关于神的意识停在抽象信仰上，那么在它规定的这个范围里，关于神的知就停在开端，不再继续展开。

~~~text
∀(P, S : 𝒰) (startsFrom, developsBeyond, remainsAt : P → S → Prop) (restrictsMediationToFinite : P → Prop) (cartesian, modern : P) (start : S) . startsFrom(cartesian,start) ⟶ startsFrom(modern,start) ⟶ developsBeyond(cartesian,start) ⟶ restrictsMediationToFinite(modern) ⟶ (∀(p : P) . startsFrom(p,start) ⟶ restrictsMediationToFinite(p) ⟶ remainsAt(p,start)) ⟶ (∀(p : P) . remainsAt(p,start) ⟶ ¬developsBeyond(p,start)) ⟶ startsFrom(cartesian,start) ∧ startsFrom(modern,start) ∧ developsBeyond(cartesian,start) ∧ remainsAt(modern,start) ∧ ¬developsBeyond(modern,start)
~~~

**范围**　由循有限中介之知的限度说到关于神的意识须停在抽象信仰上，取自第 77 节第一点所述立场。同节第二点明说，对经验和有限事物的科学认识还照旧继续。

## 只承认一种认识方法时，排除这种方法的后果

[§77，GW 20，116–117 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-77>)

> weil er keine andere kennt

近代直接知识的立场继续用笛卡尔开创的方法研究有限事物，到了内容无限的知又拒绝这个方法。黑格尔说明它为什么在这里连同一切方法都拒绝了。

### 0982

推论　[`theOnlyMethodKnown`](../../PhilosophyLean/HegelLogicSystem.lean#L3265)

这一立场把寻常的科学方法用于有限内容，却拒绝把它用于无限内容。若所承认的方法得是它知道的，它又只知道这一种方法，那么在有限内容上它还使用方法，对无限内容的知却不再承认任何方法。

~~~text
∀(M : 𝒰) (known, usedForFinite, admittedForInfinite : M → Prop) (ordinary : M) . usedForFinite(ordinary) ⟶ ¬admittedForInfinite(ordinary) ⟶ (∀(m : M) . admittedForInfinite(m) ⟶ known(m)) ⟶ (∀(m : M) . known(m) ⟶ m = ordinary) ⟶ (∃(m : M) . usedForFinite(m)) ∧ ¬(∃(m : M) . admittedForInfinite(m))
~~~

**范围**　第 77 节第二点有「因为它不知道别的方法」的限定。known 和 admittedForInfinite 都就黑格尔讨论的这个立场说。

## 进入科学时搁下直接性同中介相斥这一预设

[§§65、78，GW 20，106–107、117–118 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-78>)

> eine bloße Voraussetzung und beliebige Versicherung

直接性和中介各自独立，因而彼此不相容。这一断言在第 65 节已经出现。到第 78 节，黑格尔说明考察这些规定及其对立本属科学内部的工作。

### 0983

推论　[`settingAsideThePresupposedOpposition`](../../PhilosophyLean/HegelLogicSystem.lean#L3278)

若直接性同中介各自独立、互不相容这一断言还是预设，而预设须在科学内部接受考察，不能在开头便当作已有定论，那么这项断言也还须考察，进入科学时要先搁下它。

~~~text
∀(P : 𝒰) (assumption, mustBeExamined, settledAtEntry, setAside : P → Prop) (incompatibility : P) . assumption(incompatibility) ⟶ (∀(p : P) . assumption(p) ⟶ mustBeExamined(p)) ⟶ (∀(p : P) . mustBeExamined(p) ⟶ ¬settledAtEntry(p)) ⟶ (∀(p : P) . assumption(p) ⟶ ¬settledAtEntry(p) ⟶ setAside(p)) ⟶ mustBeExamined(incompatibility) ∧ ¬settledAtEntry(incompatibility) ∧ setAside(incompatibility)
~~~

**范围**　第 78 节先点明这一项，才把要求推广到由表象或思想得来的一切预设。setAside 说它在进入科学时不能先作定论。

## 投身纯思的决心实现对前提的抽离

[§78，GW 20，117–118 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-78>)

> in dem Entschluß, rein denken zu wollen

若以为须先作通盘怀疑，有限的认识形式便得先从经验里搜集来。黑格尔把辩证环节放回科学自身。进入科学时放下预断，则诉诸纯思的自由。

### 1146

推论　[`settingAsideAssumptionsAtEntry`](../../PhilosophyLean/HegelLogicSystem.lean#L3292)

设凡预先假定的规定都有待科学考察。若决心纯思就能把这些预设放下，放下的又不再作为定论，那么作此决断时，每一预设的规定都还要考察，都不先当成定论。

~~~text
∀(D : 𝒰) (assumed, mustExamine, setAside, heldAsSettled : D → Prop) (resolvesToThinkPurely : Prop) . (∀(d : D) . assumed(d) ⟶ mustExamine(d)) ⟶ (resolvesToThinkPurely ⟶ (∀(d : D) . assumed(d) ⟶ setAside(d))) ⟶ (∀(d : D) . setAside(d) ⟶ ¬heldAsSettled(d)) ⟶ resolvesToThinkPurely ⟶ (∀(d : D) . assumed(d) ⟶ mustExamine(d) ∧ ¬heldAsSettled(d))
~~~

**范围**　预设包括那条把独立的直接性同独立的中介断为不相容的主张。决断何以能放下预设，第 78 节诉诸思维抽离一切的自由。

## 逻辑的三面见于每个概念，分部则依思想自身的规定

[§§79–83，GW 20，118–120 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-79>)

> Momente jedes Logisch-Reellen

逻辑学分有、本质、概念与理念三部。在任一部之内，都可就一项真实的思想规定辨出知性、辩证和思辨三面。这里先列出这个区分，到有过渡为无，才见它怎样用在一处。

### 0985

推论　[`theMomentsAcrossTheDivisions`](../../PhilosophyLean/HegelLogicSystem.lean#L3315)

若处在直接性、中介或返回自身中的思想都是逻辑的内容，每一逻辑内容都有知性、辩证、思辨三面，则在这三部所及的任何有内容的领域之内，都有同一项内容兼具这三面。

~~~text
∀(C : 𝒰) (immediate, mediated, returned, logical, understanding, dialectical, speculative : C → Prop) . (∀(c : C) . immediate(c) ∨ mediated(c) ∨ returned(c) ⟶ logical(c)) ⟶ (∀(c : C) . logical(c) ⟶ understanding(c) ∧ dialectical(c) ∧ speculative(c)) ⟶ (∀(sphere : C → Prop) . (∀(c : C) . sphere(c) ⟶ immediate(c) ∨ mediated(c) ∨ returned(c)) ⟶ (∃(c : C) . sphere(c)) ⟶ (∃(c : C) . sphere(c) ∧ understanding(c) ∧ dialectical(c) ∧ speculative(c)))
~~~

**范围**　取一部中任一项已有的内容，就可在该项上用第 79 节的断语。三面普遍适用是黑格尔在开头预先提出的断语。

**相关校读证明**　[Enz.retainingOnlyTheUnderstanding](../companion/Enz.md#s4)

## 有限规定自身的片面性显为它的否定

[§§80–81，GW 20，118–119 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-81>)

> dies immanente Hinausgehen

反思也会越过孤立的规定，把它同别的规定联系起来，同时还承认它独立有效。辩证的进展从这规定自身的局限里显出它的否定。

### 0986

推论　[`theLimitAsTheDeterminationsOwnNegation`](../../PhilosophyLean/HegelLogicSystem.lean#L3303)

若有限规定都有限制，这限制就是该规定自身的否定，而自我否定使它过渡到一个对立规定，那么任一有限规定都会否定自身，并由此过渡到与它对立的一项规定。

~~~text
∀(D : 𝒰) (finite, limited, selfNegating : D → Prop) (passesInto, opposed : D → D → Prop) . (∀(d : D) . finite(d) ⟶ limited(d)) ⟶ (∀(d : D) . limited(d) ⟶ selfNegating(d)) ⟶ (∀(d : D) . selfNegating(d) ⟶ (∃(e : D) . opposed(d,e) ∧ passesInto(d,e))) ⟶ (∀(d : D) . finite(d) ⟶ selfNegating(d) ∧ (∃(e : D) . opposed(d,e) ∧ passesInto(d,e)))
~~~

**范围**　limited 指知性规定本身的片面性。把片面性认作该规定的否定，是第 81 节说明内在过渡的关键一步。各次过渡的内容还须分处考察。

## 辩证环节被知性孤立时只剩下否定

[§§79–82，GW 20，118–120 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-81>)

> die bloße Negation als Resultat des Dialektischen

知性把一个有限的抽象规定看成独立存在，连逻辑的三面也能被这样分隔。第 81 节拿怀疑论说明，孤立辩证环节会怎样改变对结果的理解。

### 1147

推论　[`isolatingTheDialecticalMoment`](../../PhilosophyLean/HegelLogicSystem.lean#L3344)

若把辩证环节孤立起来就只见否定，因而看不到结果的特定内容，领会结果肯定的一面又须认出这个内容，那么孤立地取辩证环节就不能领会这肯定的一面，凡领会了它的，也就越出了这种孤立看法。

~~~text
∀(R : 𝒰) (isolatedDialectic, merelyNegativeReading, acknowledgesContent, positiveResult : R → Prop) . (∀(r : R) . isolatedDialectic(r) ⟶ merelyNegativeReading(r)) ⟶ (∀(r : R) . merelyNegativeReading(r) ⟶ ¬acknowledgesContent(r)) ⟶ (∀(r : R) . positiveResult(r) ⟶ acknowledgesContent(r)) ⟶ (∀(r : R) . isolatedDialectic(r) ⟶ ¬positiveResult(r)) ∧ (∀(r : R) . positiveResult(r) ⟶ ¬isolatedDialectic(r))
~~~

**范围**　诸谓词说的是对结果的理解。positiveResult 指把握到结果的肯定内容。怀疑论对结果的取舍属于第 81 节的说明。

## 辩证的结果含有被它否定的规定

[§§81–82，GW 20，119–120 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-82>)

> die Negation von gewissen Bestimmungen

把辩证的一面抽出来，怀疑论看见的是单纯的否定。思辨的理解还要指明这究竟是哪一些规定的否定。规定留在结果中，结果因而有内容。

### 0987

推论　[`whatRemainsInDeterminateNegation`](../../PhilosophyLean/HegelLogicSystem.lean#L3329)

辩证的结果总是对一定规定的否定。若结果中还含有它所否定的规定，含有规定即有内容，那么在每一这样的结果中，都能指明一项被否定而仍包含在内的规定，结果因而有内容，不能是空无。

~~~text
∀(R, D : 𝒰) (result, emptyNothing, hasContent : R → Prop) (negates, contains : R → D → Prop) . (∀(r : R) . result(r) ⟶ (∃(d : D) . negates(r,d))) ⟶ (∀(r : R) (d : D) . result(r) ⟶ negates(r,d) ⟶ contains(r,d)) ⟶ (∀(r : R) (d : D) . contains(r,d) ⟶ hasContent(r)) ⟶ (∀(r : R) . emptyNothing(r) ⟶ ¬hasContent(r)) ⟶ (∀(r : R) . result(r) ⟶ (∃(d : D) . negates(r,d) ∧ contains(r,d)) ∧ hasContent(r) ∧ ¬emptyNothing(r))
~~~

**范围**　第 82 节从「结果」一词着眼，所否定的规定留在结果里。保留这种内容同承认原规定仍可孤立有效有别。

**相关校读证明**　[Enz.concreteUnityOfDistinctDeterminations](../companion/Enz.md#s5)

## 在有的领域，进一步规定采取过渡到他者的形式

[§§81、84，GW 20，119、121 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-84>)

> ein Übergehen in Anderes

第 81 节说有限规定向它的对方过渡。到了有论，两项都还有「有」的形式，在区别中彼此为他者。这给辩证运动以特定的形式。

### 0988

推论　[`theFormOfFurtherDeterminationInBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L3991)

若辩证的进一步规定就是过渡到对立的规定，在有的领域中这样的规定又彼此为他者，那么从其中一项过渡到另一项时，所到者是出发者的他者，出发者对所到者也是他者。

~~~text
∀(D : 𝒰) (inBeing : D → Prop) (unfoldsInto, opposed, other, passesInto : D → D → Prop) . (∀(d, e : D) . unfoldsInto(d,e) ⟶ opposed(d,e) ∧ passesInto(d,e)) ⟶ (∀(d, e : D) . inBeing(d) ⟶ inBeing(e) ⟶ opposed(d,e) ⟶ other(d,e) ∧ other(e,d)) ⟶ (∀(d, e : D) . inBeing(d) ⟶ inBeing(e) ⟶ unfoldsInto(d,e) ⟶ passesInto(d,e) ∧ other(d,e) ∧ other(e,d))
~~~

**范围**　unfoldsInto 限于辩证的进一步规定。彼此为他者说的是两项的区别，过渡的方向仍从前一项到后一项。

## 概念的展开也就是有的深入

[§84，GW 20，121 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-84>)

> zugleich das Insichgehen des Seins

有是自在的概念。写出一次过渡，就是把自在概念所含的规定展开来。有因这次过渡获得更深的规定。这个进展达到总体时，有的直接形式也就被扬弃。

### 0989

推论　[`oneAdvanceDevelopsTheConceptAndDeepensBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L4002)

若有的进一步规定使自在的概念显出来，同时使有深入自身，而使概念显出来也就展开了概念，那么展开概念和有的深入发生在同一次进展中。依第 84 节末句，这一展开达到有的总体时，有的直接性也就被扬弃了。

~~~text
∀(S : 𝒰) (advanceInBeing, explicitConcept, unfoldsConcept, deepensBeing, totality, immediacySublated : S → Prop) . (∀(s : S) . advanceInBeing(s) ⟶ explicitConcept(s) ∧ deepensBeing(s)) ⟶ (∀(s : S) . explicitConcept(s) ⟶ unfoldsConcept(s)) ⟶ (∀(s : S) . unfoldsConcept(s) ⟶ totality(s) ⟶ immediacySublated(s)) ⟶ (∀(s : S) . advanceInBeing(s) ⟶ unfoldsConcept(s) ∧ deepensBeing(s) ∧ (totality(s) ⟶ immediacySublated(s)))
~~~

**范围**　s 指同一次进展。末句的总体条件预告第 110、111 节的过渡，直接性在此专指有作为有的形式。

**相关校读证明**　[Enz.theDeepeningOfBeingAtTheEndOfMeasure](../companion/Enz.md#s6)

## 一个领域中首项的单纯性与第三项的返回

[§85，GW 20，121–122 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-85>)

> die Rückkehr aus der Differenz zur einfachen Beziehung auf sich

逻辑规定可以用来作绝对者的形而上学定义。黑格尔随即限缩这句话。第二项说出领域中的差别，第三项则从差别返回到单纯的自身关系。

### 0990

推论　[`theReturnToSimpleSelfRelation`](../../PhilosophyLean/HegelLogicSystem.lean#L4016)

若首项有单纯的自身关系，第三项由差别返回这样的关系，第二项则是处在差别中的领域，按单纯自身关系可用来规定绝对者、差别中的领域用来规定有限者这一读法，首项和第三项都可作绝对者的定义，第二项则规定有限者。

~~~text
∀(D : 𝒰) (first, second, third, simpleRelation, returnsFromDifference, sphereInDifference, definesAbsolute, definesFinite : D → Prop) . (∀(d : D) . first(d) ⟶ simpleRelation(d)) ⟶ (∀(d : D) . third(d) ⟶ returnsFromDifference(d)) ⟶ (∀(d : D) . returnsFromDifference(d) ⟶ simpleRelation(d)) ⟶ (∀(d : D) . second(d) ⟶ sphereInDifference(d)) ⟶ (∀(d : D) . simpleRelation(d) ⟶ definesAbsolute(d)) ⟶ (∀(d : D) . sphereInDifference(d) ⟶ definesFinite(d)) ⟶ (∀(d : D) . first(d) ∨ third(d) ⟶ definesAbsolute(d)) ∧ (∀(d : D) . second(d) ⟶ definesFinite(d))
~~~

**范围**　把首项的单纯性同第三项返回的单纯自身关系合起来读，是据本节解释所作的概括。首、次、三项都在一个逻辑领域内说。

**相关校读证明**　[Enz.theDifferenceFromWhichTheThirdReturns](../companion/Enz.md#s7)

## 绝对者的定义中，思想的规定落在谓词上

[§§31、85，GW 20，71–72、121–122 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-85>)

> nur im Prädikate enthalten

「绝对者是有」以「绝对者」作主词。若主词还只是心里意指的基底，要说出的规定便全在谓词中。第 31 节谈旧形而上学时已指出这种主词所带的预设。

### 1148

概念与条件　[`thePredicateExpressesTheMetaphysicalDefinition`](../../PhilosophyLean/HegelLogicSystem.lean#L4032)

设定义中说出的规定恰由主词或谓词提供。若这里只被意指的基底自身尚未规定，不能提供这些规定中的任何一种，那么整个定义说出的规定恰是谓词说出的规定。

~~~text
∀(S, P, D : 𝒰) (subjectContributes : S → D → Prop) (predicateExpresses : P → D → Prop) (judgmentExpresses : S → P → D → Prop) (indeterminate : S → Prop) . (∀(s : S) (p : P) (d : D) . judgmentExpresses(s,p,d) ↔ subjectContributes(s,d) ∨ predicateExpresses(p,d)) ⟶ (∀(s : S) . indeterminate(s) ⟶ (∀(d : D) . ¬subjectContributes(s,d))) ⟶ (∀(s : S) . indeterminate(s) ⟶ (∀(p : P) (d : D) . judgmentExpresses(s,p,d) ↔ predicateExpresses(p,d)))
~~~

**范围**　把定义所说出的内容按主词、谓词两处来找，是对本节所举形而上学定义的分析。主词已有规定时，第二个前提就须重审。

**相关校读证明**　[Enz.theSubstrateOfAMetaphysicalDefinition](../companion/Enz.md#s16)

## 「我等于我」作为有中介的形式已含一个在先者

[§86，GW 20，122–123 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-86>)

> die Vermittlung ist ein Hinausgegangensein aus einem Ersten zu einem Zweiten

要求以「我等于我」或理智直观开端，取的是它们的确定性。黑格尔看其中已含的中介。若只取其纯粹直接性，余下的就是有。

### 0991

推论　[`whyMediatedFormsPresupposeABeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L4045)

有中介的形式总已预设一个出发点，第一开端又不能预设任何出发点，所以含有中介的形式不能充当第一开端。若所提形式或带着中介，或只按直接性来取，而按纯粹直接性取就只是有，那么在这两种读法中，能作第一开端的就只是有。

~~~text
∀(F : 𝒰) (mediated, firstBeginning, takenImmediately, pureBeing : F → Prop) (presupposes : F → F → Prop) . (∀(f : F) . mediated(f) ⟶ (∃(a : F) . presupposes(f,a))) ⟶ (∀(f : F) . firstBeginning(f) ⟶ (∀(a : F) . ¬presupposes(f,a))) ⟶ (∀(f : F) . takenImmediately(f) ⟶ pureBeing(f)) ⟶ (∀(f : F) . mediated(f) ⟶ ¬firstBeginning(f)) ∧ (∀(f : F) . (mediated(f) ∨ takenImmediately(f)) ⟶ firstBeginning(f) ⟶ pureBeing(f))
~~~

**范围**　两种读法限于此处所说的「我等于我」和理智直观等形式。按纯粹直接性来取就只是有，采用黑格尔在附释中的判断。

**相关校读证明**　[Enz.twoExpressionsTakenImmediately](../companion/Enz.md#s8)

## 借持存者或质料来固定有便已添入规定

[§§86–87，GW 20，122–124 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-87>)

> die unendlich bestimmbare Materie

为了阻止有过渡到无，反思把有说成一切变化中的持存者，或可无限规定的质料。两种说法都使有获得了开端处还没有的规定。

### 0992

推论　[`fixingBeingChangesTheBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L4061)

若把有理解为变化中的持存者，或理解为可无限规定的质料，都已经添入某项规定，而开端的「纯有」还不带任何进一步规定，那么这两种理解都已越过开端的纯有。

~~~text
∀(X, D : 𝒰) (constantInChange, determinableMatter, firstBeing : X → Prop) (further : X → D → Prop) . (∀(x : X) . constantInChange(x) ⟶ (∃(d : D) . further(x,d))) ⟶ (∀(x : X) . determinableMatter(x) ⟶ (∃(d : D) . further(x,d))) ⟶ (∀(x : X) . firstBeing(x) ⟶ (∀(d : D) . ¬further(x,d))) ⟶ (∀(x : X) . constantInChange(x) ∨ determinableMatter(x) ⟶ ¬firstBeing(x))
~~~

**范围**　质料虽还可以有无限多种规定，称它为可规定的质料已经给了它一种规定。这里所排除的是拿这种规定来固定开端的有。

## 纯有作为纯抽象是绝对否定的东西

[§§87–88，GW 20，123–124 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-87>)

> die reine Abstraktion, damit das Absolut-Negative

黑格尔从纯有说到无，中间用「纯抽象」和「绝对否定的东西」两句。反过来，作为直接的、同自身相等的无，又是有。两个方向各有它着眼的规定。

### 1149

推论　[`pureAbstractionAsImmediateNegativity`](../../PhilosophyLean/HegelLogicSystem.lean#L4074)

就开端的抽象而言，纯有是纯抽象，又是直接的。若纯抽象是绝对否定的东西，而绝对否定的东西直接取来就是无，便可由有说到无。若无是直接而同自身相等的，这又给出有的规定，便也可由无说到有。

~~~text
∀(D : 𝒰) (being, abstraction, absoluteNegative, immediate, selfEqual, nothing : D → Prop) . (∀(d : D) . being(d) ⟶ abstraction(d) ∧ immediate(d)) ⟶ (∀(d : D) . abstraction(d) ⟶ absoluteNegative(d)) ⟶ (∀(d : D) . absoluteNegative(d) ⟶ immediate(d) ⟶ nothing(d)) ⟶ (∀(d : D) . nothing(d) ⟶ immediate(d) ∧ selfEqual(d)) ⟶ (∀(d : D) . immediate(d) ⟶ selfEqual(d) ⟶ being(d)) ⟶ (∀(d : D) . being(d) ↔ nothing(d))
~~~

**范围**　两个方向分用第 87、88 节明说的规定。相互蕴涵写出这种分析所及的同一面。原文随即还要表达有与无的差异和变易。

## 有和无的差别还没有获得规定

[§§87–88，GW 20，123–125 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> der Unterschied hier sich noch nicht bestimmt hat

说「有和无是同一个」，第 88 节马上补说两者绝对有别。差别还没有一种可以用来说出它的规定，因而仍是意谓。

### 0993

推论　[`anUnexpressedDifferenceAtTheBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L4092)

若有与无处在对立中，开端处已有的规定却都为两者共有，而说出差别要有一方独有的规定，那么对立虽被说到，这里还没有一项规定能说出差别所在。

~~~text
∀(P : 𝒰) (marksBeing, marksNothing, expressesDifference : P → Prop) (opposed : Prop) . opposed ⟶ (∀(p : P) . marksBeing(p) ↔ marksNothing(p)) ⟶ (∀(p : P) . expressesDifference(p) ⟶ (marksBeing(p) ∧ ¬marksNothing(p)) ∨ (marksNothing(p) ∧ ¬marksBeing(p))) ⟶ opposed ∧ ¬(∃(p : P) . expressesDifference(p))
~~~

**范围**　opposed 取第 88 节附释一所说的对立。量化只及开端处可用的规定。把后来出现的具体规定移来，所说的有和无也就变了。

## 说到房屋的有无，已带入同别的存在和目的的联系

[§88，GW 20，125–126 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> ein Zusammenhang mit anderen Existenzen, Zwecken

第 88 节附释二举出我的房屋、财产和呼吸的空气。「对我有无分别」依赖已经承认的目的。随后提到法、精神、神，论点转到抽象的有无不足以表达这些对象的内容。

### 0994

推论　[`thePresupposedEndsOfAConcreteContent`](../../PhilosophyLean/HegelLogicSystem.lean#L4107)

若一物的有无在用处上有分别，就要以某个相关目的为有效。若开端的抽象不依赖这种目的，用处上的分别便已越出那种抽象。所有相关目的都不予承认时，这项用处上的分别也就失去根据。

~~~text
∀(O, E : 𝒰) (useMatters, purelyAbstract : O → Prop) (dependsOn : O → E → Prop) (presupposed : E → Prop) . (∀(o : O) . useMatters(o) ⟶ (∃(e : E) . dependsOn(o,e) ∧ presupposed(e))) ⟶ (∀(o : O) . purelyAbstract(o) ⟶ (∀(e : E) . presupposed(e) ⟶ ¬dependsOn(o,e))) ⟶ (∀(o : O) . useMatters(o) ⟶ ¬purelyAbstract(o)) ∧ (∀(o : O) . (∀(e : E) . dependsOn(o,e) ⟶ ¬presupposed(e)) ⟶ ¬useMatters(o))
~~~

**范围**　本式取房屋等例所涉及的「对我有用」。接着谈自身即属本质的目的和理念时，黑格尔从内容本身的丰富转说有无这对抽象的贫乏。

## 有无统一的分析从已含的规定说起

[§§87–88，GW 20，123、125–126 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> das Setzen desjenigen, was in einem Begriffe schon enthalten ist

黑格尔称这里的推演为分析的推演。那项两者共有的规定已经含在概念里，进展在于把它明白设定出来。附释随即把这一点推广到有方法的、必然的进程。

### 0995

推论　[`puttingWhatTheConceptContains`](../../PhilosophyLean/HegelLogicSystem.lean#L5141)

若必然的阐明只把概念中已经含有的规定设定出来，那么从两端都能这样阐明的同一结果，所明示的规定必为两端共有。若有一项明示的规定原来未含在出发的概念中，这一步就不符合此处所说的必然进展。

~~~text
∀(C, D : 𝒰) (contains, makesExplicit : C → D → Prop) (necessaryStep : C → C → Prop) . (∀(c, e : C) (d : D) . necessaryStep(c,e) ⟶ makesExplicit(e,d) ⟶ contains(c,d)) ⟶ (∀(a, b, r : C) . necessaryStep(a,r) ⟶ necessaryStep(b,r) ⟶ (∀(d : D) . makesExplicit(r,d) ⟶ contains(a,d) ∧ contains(b,d))) ∧ (∀(a, r : C) . (∃(d : D) . makesExplicit(r,d) ∧ ¬contains(a,d)) ⟶ ¬necessaryStep(a,r))
~~~

**范围**　就有与无而言，取两者中相同的那个规定。necessaryStep 的条件来自第 88 节附释一谈方法的一句，只沿「必然阐明」到「原已含有」这个方向使用。

**相关校读证明**　[Enz.anExplicatedDeterminationBelongsToBoth](../companion/Enz.md#s9)

## 变易的表象已经把有和无放在一起

[§88，GW 20，126–127 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> in dieser einen Vorstellung

听到「不能表象有无的统一」，黑格尔请读者分析自己已有的变易表象。持有这样的表象和认出它正是概念的一例，原可相隔一步。

### 0996

推论　[`beingAndNothingInTheRepresentationOfBecoming`](../../PhilosophyLean/HegelLogicSystem.lean#L5154)

设已有变易的表象，分析这个表象可以发现有与无都包含在其中而且不相分离。若这两个规定在同一表象中不可分离就已表象了它们的统一，那么手头就有这样的表象，不能说完全没有。

~~~text
∀(P : 𝒰) (possessed, becoming, containsBeing, containsNothing, undivided, presentsUnity : P → Prop) . (∃(p : P) . possessed(p) ∧ becoming(p)) ⟶ (∀(p : P) . becoming(p) ⟶ containsBeing(p) ∧ containsNothing(p) ∧ undivided(p)) ⟶ (∀(p : P) . containsBeing(p) ⟶ containsNothing(p) ⟶ undivided(p) ⟶ presentsUnity(p)) ⟶ (∃(p : P) . possessed(p) ∧ presentsUnity(p)) ∧ ¬(∀(p : P) . possessed(p) ⟶ ¬presentsUnity(p))
~~~

**范围**　第 88 节附释三回应「不能表象有无的统一」的说法。黑格尔把这句话解释为，还没能在已有的表象中认出这统一的例子。

## 事情在开端中尚未是它自己，已有它的有在其中

[§88，GW 20，127 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> die Sache ist noch nicht in ihrem Anfang

开端是附释三的第二个例子。事情尚未形成，已经开端却也使开端有别于事情的纯无。称它为开端，还带有向前继续的意思。

### 0997

推论　[`beginningAlreadyContainsBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L5169)

若事情在自己的开端中尚未形成，开端中已有它的有，又指向继续进展，而这件事的纯无不含它的有，那么开端既不能说是这件事已然形成，也不能说只是它的无。它已经含有这件事的有，并指向事情的继续展开。

~~~text
∀(B, X : 𝒰) (begins, alreadyContainsBeing, fullyThere, merelyNothingOf, pointsBeyond : B → X → Prop) . (∀(b : B) (x : X) . begins(b,x) ⟶ ¬fullyThere(b,x) ∧ alreadyContainsBeing(b,x) ∧ pointsBeyond(b,x)) ⟶ (∀(b : B) (x : X) . merelyNothingOf(b,x) ⟶ ¬alreadyContainsBeing(b,x)) ⟶ (∀(b : B) (x : X) . begins(b,x) ⟶ ¬(fullyThere(b,x) ∨ merelyNothingOf(b,x)) ∧ alreadyContainsBeing(b,x) ∧ pointsBeyond(b,x))
~~~

**范围**　「尚未」指事情本身，「已有」说开端中已含它的有。指向继续进展是黑格尔说开端也是变易时特地补上的规定。

## 「变易」把统一中的差别也说了出来

[§88，GW 20，127–128 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> die Unruhe in sich

说「有和无是同一个」把统一提到前面，差别只隐含在说出的两个词中。黑格尔以「变易」表达这个结果，取其自身含有相反方向的运动。

### 0998

推论　[`theExpressionBecoming`](../../PhilosophyLean/HegelLogicSystem.lean#L5182)

若表达这项结果须同时说出统一与差别，单说「同一个」虽说出统一，却没有明说差别。「变易」若既说出统一，又以自身的不安说出差别，便符合要求。单说统一因而还不够。

~~~text
∀(E : 𝒰) (expressesUnity, expressesDifference, unrest, adequate : E → Prop) (sameness, becoming : E) . expressesUnity(sameness) ⟶ ¬expressesDifference(sameness) ⟶ expressesUnity(becoming) ⟶ unrest(becoming) ⟶ (∀(e : E) . unrest(e) ⟶ expressesDifference(e)) ⟶ (∀(e : E) . adequate(e) ↔ expressesUnity(e) ∧ expressesDifference(e)) ⟶ ¬adequate(sameness) ∧ adequate(becoming) ∧ ¬(∀(e : E) . expressesUnity(e) ⟶ adequate(e))
~~~

**范围**　expressesDifference 取把差别明说并予以承认。黑格尔承认统一句里已经含有差别，另取「变易」是为使它也在表达中显出来。

## 「仅从某物生成」与「从某物只生成某物」的方向

[§88，GW 20，128 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> etwas wird nur aus etwas

附释五先用「某物仅从某物生成」，末尾又说「从某物只生成某物」。前一句回溯来源，后一句限制所成者。读出两句「只」的位置，才看得出哪些说法分别排除发生和消灭。

### 0999

概念与条件　[`theTwoDirectionsExcludedByPersistence`](../../PhilosophyLean/HegelLogicSystem.lean#L5195)

若在这些格言里「无」排除「某物」，「从无只生无」和「某物只从某物生成」各自都排除从无到某物的发生。再加上「从某物只生某物」，从某物到无的消灭也被排除了。

~~~text
∀(X : 𝒰) (isSomething, isNothing : X → Prop) (becomes : X → X → Prop) . (∀(x : X) . isNothing(x) ⟶ ¬isSomething(x)) ⟶ ((∀(x, y : X) . becomes(x,y) ⟶ isNothing(x) ⟶ isNothing(y)) ∨ (∀(x, y : X) . becomes(x,y) ⟶ isSomething(y) ⟶ isSomething(x))) ⟶ (∀(x, y : X) . becomes(x,y) ⟶ isSomething(x) ⟶ isSomething(y)) ⟶ (∀(x, y : X) . becomes(x,y) ⟶ ¬((isNothing(x) ∧ isSomething(y)) ∨ (isSomething(x) ∧ isNothing(y))))
~~~

**范围**　前两句都能阻止发生，阻止消灭另用了末尾的表述。isNothing 和 isSomething 只取这些格言把来源与所成者各自固定下来的用法。

## 有与无的直接对立消逝，两者在定在中成为环节

[§§82、88–89，GW 20，120、124、128–129 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-89>)

> in der sie nur noch Momente sind

第 89 节把第 82 节读辩证结果的办法用于第一个例子。有和无各自的直接性消失，变易的结果却含有双方，取有的形式而有否定在其中。

### 1000

推论　[`whatBecomingLeavesInDeterminateBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L5211)

取第 82 节的说明，辩证结果含有它所否定的规定，因而有内容，空无则没有内容。定在是变易的结果，扬弃了有和无各自的直接性，因而把两者都作为环节含在自身之中，所得不能是空无。

~~~text
∀(R, D : 𝒰) (result, emptyNothing, hasContent : R → Prop) (negates, contains : R → D → Prop) (being, nothing : D) (determinate : R) . (∀(r : R) . result(r) ⟶ (∃(d : D) . negates(r,d))) ⟶ (∀(r : R) (d : D) . result(r) ⟶ negates(r,d) ⟶ contains(r,d)) ⟶ (∀(r : R) (d : D) . contains(r,d) ⟶ hasContent(r)) ⟶ (∀(r : R) . emptyNothing(r) ⟶ ¬hasContent(r)) ⟶ result(determinate) ⟶ negates(determinate,being) ⟶ negates(determinate,nothing) ⟶ contains(determinate,being) ∧ contains(determinate,nothing) ∧ ¬emptyNothing(determinate)
~~~

**范围**　negates 在这一例取直接性的消逝，contains 取作为环节保留。第 89 节附释还要说出结果采取的是有的形式，详见下条。

## 定在中的直接规定性就是质

[§§89–90，GW 20，128–130 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-90>)

> als unmittelbare oder seiende Bestimmtheit

变易的结果有了有的形式，否定在其中成为规定性。第 90 节把这种直接的规定性称作质，定在在自己的规定性中反映到自身，就是某物。

### 1001

推论　[`theQualityOfDeterminateBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L829)

若定在总有一种直接的规定性，这种规定性就是质，定在在自己的质中反映到自身就成为某物，那么每一定在都有这样一种质，在这同一个规定中反映到自身时便是某物。

~~~text
∀(X, D : 𝒰) (determinateBeing, something : X → Prop) (hasImmediateDetermination, quality, reflectedIn : X → D → Prop) . (∀(x : X) . determinateBeing(x) ⟶ (∃(d : D) . hasImmediateDetermination(x,d))) ⟶ (∀(x : X) (d : D) . hasImmediateDetermination(x,d) ⟶ quality(x,d)) ⟶ (∀(x : X) (d : D) . determinateBeing(x) ⟶ quality(x,d) ⟶ reflectedIn(x,d) ⟶ something(x)) ⟶ (∀(x : X) . determinateBeing(x) ⟶ (∃(d : D) . hasImmediateDetermination(x,d) ∧ quality(x,d) ∧ (reflectedIn(x,d) ⟶ something(x))))
~~~

**范围**　reflectedIn 指定在在自己的规定性中反映到自身。这项条件随第 90 节从定在说到某物时加入，单有直接规定性只说到质。

## 质中所含的否定在定在中成为他在

[§§90–92，GW 20，129–130 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-91>)

> sie ist als Anderssein

第 91 节先从质中分辨出否定。否定现在成了一种定在，因而取他在的形式。这个为他的方面同质本身的有相区别，又仍是它自己的规定。

### 1002

推论　[`othernessBelongsToTheQuality`](../../PhilosophyLean/HegelLogicSystem.lean#L5224)

若事物的质中所含的否定是它自身的规定，而在定在中这个否定成为他在，属于事物自己的他在又给出为他存在，那么同一事物便有为他的方面。其中可指出一项规定，既是所含的否定，又是属于自身的他在。

~~~text
∀(X, D : 𝒰) (quality, negativeMoment, otherness, ownDetermination : X → D → Prop) (forAnother : X → Prop) . (∀(x : X) (q : D) . quality(x,q) ⟶ (∃(d : D) . negativeMoment(x,d) ∧ ownDetermination(x,d))) ⟶ (∀(x : X) (d : D) . negativeMoment(x,d) ⟶ otherness(x,d)) ⟶ (∀(x : X) (d : D) . otherness(x,d) ⟶ ownDetermination(x,d) ⟶ forAnother(x)) ⟶ (∀(x : X) (q : D) . quality(x,q) ⟶ forAnother(x) ∧ (∃(d : D) . negativeMoment(x,d) ∧ otherness(x,d) ∧ ownDetermination(x,d)))
~~~

**范围**　negativeMoment 指定在中的否定，因而已有定在的形式。第 91 节把质本身的有同这个为他的方面相对，称为自在存在。

## 某物由自己的质而有限，也由自己的质而可变

[§§92–93，GW 20，130 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-92>)

> seine Qualität erstlich endlich und zweitens veränderlich

把自在存在同规定性彻底分开，就只剩有的空洞抽象。在定在中，规定性同有合一，又作为否定而成为界限。由此说有限和可变属于某物的有。

### 1003

推论　[`finitudeAndChangeBelongToSomething`](../../PhilosophyLean/HegelLogicSystem.lean#L5239)

若某物必有质，质作为否定就是自己的界限，由此它有限，又有属于自身的他在，而自身含有他在就意味着可变，那么某物既有限又可变，二者都可追溯到它自身的同一规定。

~~~text
∀(X, D : 𝒰) (something, finite, alterable : X → Prop) (quality, ownLimit, ownOtherness : X → D → Prop) . (∀(x : X) . something(x) ⟶ (∃(d : D) . quality(x,d))) ⟶ (∀(x : X) (d : D) . quality(x,d) ⟶ ownLimit(x,d)) ⟶ (∀(x : X) (d : D) . ownLimit(x,d) ⟶ finite(x) ∧ ownOtherness(x,d)) ⟶ (∀(x : X) (d : D) . ownOtherness(x,d) ⟶ alterable(x)) ⟶ (∀(x : X) . something(x) ⟶ finite(x) ∧ alterable(x) ∧ (∃(d : D) . quality(x,d) ∧ ownLimit(x,d) ∧ ownOtherness(x,d)))
~~~

**范围**　由质说到界限时取规定性作为否定的一面。从内有他在说到可变，依第 92 节的推断另列一步。第 93 节接着就此说某物成为他者。

## 他物仍是某物

[§§93–94，GW 20，130–131 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-93>)

> Etwas wird ein Anderes

某物成为他物，所得的他物自己又是某物，也就再成为他物。接连否定有限者，有限者却随即重新出现。§94 把这样继续下去的无限叫作坏的或否定的无限。

### 1004

推论　[`alwaysAnother`](../../PhilosophyLean/HegelLogicSystem.lean#L5259)

若每一某物都能转成与它不同的另一某物，那么从任一某物出发，无论给出多少有限步，总能到达仍是某物的一项。

~~~text
∀(X : 𝒰) (p : X → Prop) (r : X → X → Prop) . (∀(x : X) . p(x) ⟶ (∃(y : X) . r(x, y) ∧ x ≠ y ∧ p(y))) ⟶ (∀(n : ℕ) (x : X) . p(x) ⟶ (∃(y : X) . steps(r, n, x, y) ∧ p(y)))
~~~

**范围**　每步过渡要求相邻两项不同。归纳只记录任一有限段仍能延续，未替“无限”安放一个终点。

## 某物对自己的他者也已是他者

[§§93–95，GW 20，130–133 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-95>)

> selbst schon ein Anderes gegen dasselbe

某物成为他者。只就这一过渡中的规定看，某物对它所到的他者来说，本来就是他者。两端各自只有「是一个他者」这同一规定，过渡中便有了同自身的关系。

### 1005

推论　[`otherToOneAnotherInThePassage`](../../PhilosophyLean/HegelLogicSystem.lean#L5273)

若某物所变成的是它的他者，而一方对另一方为他者时反过来也如此，凡相对于一项是他者的就有「是一个他者」这一规定，那么在同一次过渡中两端彼此为他者，两端也都有这同一个规定。

~~~text
∀(X : 𝒰) (passesInto, otherTo : X → X → Prop) (other : X → Prop) . (∀(x, y : X) . passesInto(x,y) ⟶ otherTo(y,x)) ⟶ (∀(x, y : X) . otherTo(x,y) ⟶ otherTo(y,x)) ⟶ (∀(x : X) . other(x) ↔ (∃(y : X) . otherTo(x,y))) ⟶ (∀(x, y : X) . passesInto(x,y) ⟶ otherTo(x,y) ∧ otherTo(y,x) ∧ other(x) ∧ other(y))
~~~

**范围**　第 95 节特说这里没有进一步的规定。过渡中同自身相合取的是这一规定，式中保留过渡的两端及其相对关系。

## 同有限者并列的无限者以有限者为界

[§95，GW 20，131–133 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-95>)

> an diesem eben damit seine Schranke

把有限者留在此岸，把无限者放在彼岸，各自独立存立。这样一来，无限者成了两者中的一个特殊者，有限者给它划了界限。

### 1006

推论　[`theInfiniteBesideTheFiniteIsLimited`](../../PhilosophyLean/HegelLogicSystem.lean#L5286)

若同另一特殊者并列而各自独立的特殊者以对方为界，有界限的就是有限的，那么处在这种并列关系中的一方也就有限，不能是它本该是的无限者。真正的无限者因而不能同一个有限者这样彼此隔绝。

~~~text
∀(X : 𝒰) (finite, infinite : X → Prop) (beside, bounds : X → X → Prop) . (∀(x, y : X) . beside(x,y) ⟶ bounds(y,x)) ⟶ (∀(x, y : X) . bounds(y,x) ⟶ finite(x)) ⟶ (∀(x : X) . infinite(x) ⟶ ¬finite(x)) ⟶ (∀(x, y : X) . beside(x,y) ⟶ finite(x) ∧ ¬infinite(x)) ∧ (∀(x : X) . infinite(x) ⟶ ¬(∃(y : X) . finite(y) ∧ beside(x,y)))
~~~

**范围**　beside 专指相互隔绝、各自独存的两项。infinite 取黑格尔说的「应当是的」无限者，所谓并列的无限者正因有界限而达不到这一规定。

## 真无限保存自身，被扬弃的是有限者

[§95，GW 20，131–133 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-95>)

> die Negation der Negation ist nicht eine Neutralisation

碱和酸化合，各自的性质受到损失。黑格尔借此说明何以只说「有限与无限的统一」会使人把真无限也想成受到对方削弱的一项。

### 1007

推论　[`whatIsSublatedInTrueInfinity`](../../PhilosophyLean/HegelLogicSystem.lean#L5300)

若片面自立的一方失去独立性，有限者正是这样的一方，而真无限作为肯定者保持自身，便有有限者的独立性被扬弃、真无限保存自身。真无限不能也算作这样的片面项，两者便不会一同失去独立性。

~~~text
∀(X : 𝒰) (oneSided, maintainsItself, losesIndependence, affirmative : X → Prop) (finite, trueInfinite : X) . oneSided(finite) ⟶ affirmative(trueInfinite) ⟶ (∀(x : X) . oneSided(x) ⟶ losesIndependence(x)) ⟶ (∀(x : X) . affirmative(x) ⟶ maintainsItself(x)) ⟶ (∀(x : X) . maintainsItself(x) ⟶ ¬losesIndependence(x)) ⟶ losesIndependence(finite) ∧ maintainsItself(trueInfinite) ∧ ¬oneSided(trueInfinite) ∧ ¬(losesIndependence(finite) ∧ losesIndependence(trueInfinite))
~~~

**范围**　这里取真无限是肯定者、因而保存自身为前提。失去独立性说的是有限者单独存立的资格。碱和酸各损其性的类比在此受到限制。

## 一从自身区别出来，排斥便设定多一

[§§96–97，GW 20，133–134 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-97>)

> die Repulsion des Eins, d. i. Setzen vieler Eins

一排除他者。作为否定者对自身的否定关系，它又使一从自身区别出来。已经作为存在者的诸一相互排斥，这时才有现成的多一彼此排除。

### 1008

推论　[`repulsionPositsManyOnes`](../../PhilosophyLean/HegelLogicSystem.lean#L5318)

若一的否定关系使一从自身区别出来，这种区别通过排斥设定又一个一，诸一作为存在者的排斥又成为彼此排除，那么对每一个一都可指出另一个与它彼此排除的一。

~~~text
∀(X : 𝒰) (one, selfDifferentiating : X → Prop) (repels, excludes : X → X → Prop) . (∀(x : X) . one(x) ⟶ selfDifferentiating(x)) ⟶ (∀(x : X) . selfDifferentiating(x) ⟶ (∃(y : X) . one(y) ∧ x ≠ y ∧ repels(x,y))) ⟶ (∀(x, y : X) . one(x) ⟶ one(y) ⟶ repels(x,y) ⟶ excludes(x,y) ∧ excludes(y,x)) ⟶ (∀(x : X) . one(x) ⟶ (∃(y : X) . one(y) ∧ x ≠ y ∧ excludes(x,y) ∧ excludes(y,x)))
~~~

**范围**　第二前提写的是「设定多一」，由此才有彼此有别的诸一。末一前提另取它们已经直接存在时相互排除的关系。

## 排斥已经使一同别的一相关

[§§97–98，GW 20，134–135 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-98>)

> Die Repulsion ist daher ebenso wesentlich Attraktion

一所排斥的各项恰也是一。排斥作为否定关系仍是关系，在这样的对方中，一便同自己的规定相关。黑格尔据此把吸引说成排斥自身的一个方面。

### 1009

推论　[`attractionWithinRepulsion`](../../PhilosophyLean/HegelLogicSystem.lean#L5331)

若排斥本身已经是一种关系，一在同为一的对方中就同自己的规定相关，而这种自身关系构成吸引，那么对另一个一的排斥里便已有自身关系和吸引。

~~~text
∀(X : 𝒰) (one, relatedToItself, attraction : X → Prop) (repels, relates : X → X → Prop) . (∀(x, y : X) . repels(x,y) ⟶ relates(x,y)) ⟶ (∀(x, y : X) . one(x) ⟶ one(y) ⟶ relates(x,y) ⟶ relatedToItself(x)) ⟶ (∀(x : X) . relatedToItself(x) ⟶ attraction(x)) ⟶ (∀(x : X) . one(x) ⟶ (∃(y : X) . one(y) ∧ repels(x,y)) ⟶ relatedToItself(x) ∧ attraction(x))
~~~

**范围**　从两项同为一说到一在对方中与自身相关，是第 98 节的关键一步。这里取逻辑学中的排斥和吸引，附释才把考察推及物理学和政治中的原子论。

## 房屋的广狭和红色的强度可以改变

[§§98–99，GW 20，134–136 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-99>)

> vermehrten Extension oder Intension

第 99 节附释指出，用能增能减来定义大小又用到了大小。这个说法仍点出了量的规定可以改变而事物仍是其所是。房屋与红色分别举出广延与强度。

### 1010

概念与条件　[`quantityLeavesTheQualityIntact`](../../PhilosophyLean/HegelLogicSystem.lean#L5344)

若只就量而言的增减改变大小而不损及质，前后便有同一种质表现于两种不同的量。若连质也已改变，就不能再按这里的单纯增减来读。

~~~text
∀(X, Q, M : 𝒰) (quality : X → Q) (magnitude : X → M) (quantitativeChange : X → X → Prop) . (∀(x, y : X) . quantitativeChange(x,y) ⟶ quality(x) = quality(y) ∧ magnitude(x) ≠ magnitude(y)) ⟶ (∀(x, y : X) . quantitativeChange(x,y) ⟶ (∃(q : Q) . quality(x) = q ∧ quality(y) = q ∧ (∃(m, n : M) . magnitude(x) = m ∧ magnitude(y) = n ∧ m ≠ n))) ∧ (∀(x, y : X) . quality(x) ≠ quality(y) ⟶ ¬quantitativeChange(x,y))
~~~

**范围**　quantitativeChange 限于第 99 节举房屋和红色为例时所说的无损于质的改变。第 108 节论度量时会说到量的改变也成为质的改变。

## 连续是多的连续，分立的诸一又有共同的单位

[§100，GW 20，136 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-100>)

> nur Kontinuität des Vielen

从吸引所设定的自身相等看，量是连续的。从其中含有的一来看，量又是分立的。黑格尔在每一面中指出另一面的规定。

### 1011

推论　[`continuityAndDiscretenessOfTheSameWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L5370)

连续是多的连续，多已含有分立的规定。分立的诸一有共同单位，这个相同的一又是它们的连续。按这两层联系，从哪一面着眼，同一个整体都含有多和共同的单位，两项规定相互蕴涵。

~~~text
∀(Q : 𝒰) (continuous, discrete, plurality, commonUnit : Q → Prop) . (∀(q : Q) . continuous(q) ⟶ plurality(q)) ⟶ (∀(q : Q) . plurality(q) ⟶ discrete(q)) ⟶ (∀(q : Q) . discrete(q) ⟶ commonUnit(q)) ⟶ (∀(q : Q) . commonUnit(q) ⟶ continuous(q)) ⟶ (∀(q : Q) . continuous(q) ↔ discrete(q)) ∧ (∀(q : Q) . continuous(q) ∨ discrete(q) ⟶ plurality(q) ∧ commonUnit(q))
~~~

**范围**　continuous、discrete 取同一整体所含的两项规定。第 100 节附释一明说区别在于把同一整体置于哪一规定之下。

## 把空间和时间只按连续或只按分立来取

[§100，GW 20，136 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-100>)

> Die Antinomie

附释二把无限可分与由不可分的一组成的二律背反接回量的两项规定。只取其中一面，便抹去了另一面赖以成立的根据。

### 1012

推论　[`theOneSidedDivisionOfSpaceAndTime`](../../PhilosophyLean/HegelLogicSystem.lean#L843)

若只按连续来取足以说尽这个整体，就可断定它连续而无分立。只按分立来取同理。由同一整体的连续与分立相互蕴涵可知，这两种单取一面的处理都不能说尽这个整体。

~~~text
∀(Q : 𝒰) (continuous, discrete, plurality, commonUnit, takenAsContinuousOnly, takenAsDiscreteOnly, adequate : Q → Prop) . (∀(q : Q) . continuous(q) ⟶ plurality(q)) ⟶ (∀(q : Q) . plurality(q) ⟶ discrete(q)) ⟶ (∀(q : Q) . discrete(q) ⟶ commonUnit(q)) ⟶ (∀(q : Q) . commonUnit(q) ⟶ continuous(q)) ⟶ (∀(q : Q) . adequate(q) ⟶ takenAsContinuousOnly(q) ⟶ continuous(q) ∧ ¬discrete(q)) ⟶ (∀(q : Q) . adequate(q) ⟶ takenAsDiscreteOnly(q) ⟶ discrete(q) ∧ ¬continuous(q)) ⟶ (∀(q : Q) . takenAsContinuousOnly(q) ∨ takenAsDiscreteOnly(q) ⟶ ¬adequate(q))
~~~

**范围**　adequate 取对量的规定的完整说明。附释二把无限可分与由不可分的一组成分别接到两种片面的取法上。此式只检查排斥对方的一步。

## 把相等的数合计起来

[§102，GW 20，137–138 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-102>)

> solche Zahlen zu zählen ist das Multiplizieren

§102 附释先分计数和把已经成为数的东西合计。所加的各数相等时，它们构成一个单位，而这样的单位有一定的个数。黑格尔由此说到乘法。

### 1013

推论　[`equalBlocks`](../../PhilosophyLean/HegelLogicSystem.lean#L5361)

把同一个单位值列出若干遍再相加，所得为遍数乘单位值。

~~~text
∀(n, u : ℕ) . count(List.replicate(n, u)) = n · u
~~~

**范围**　取自然数，容许零。下文据此把同一乘积中的两个因子分别当作个数与单位。

## 加数之间以及个数与单位之间的相等

[§102，GW 20，137–138 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-102>)

> in das Verhältnis von Einheit und Anzahl

各加数相等时可把其值当作单位。单位再与个数相等时，黑格尔说到乘方，首先是平方。他据此排出三种正向运算，随后另谈乘方的继续和逆运算。

### 1014

推论　[`rowsOfNumbers`](../../PhilosophyLean/HegelLogicSystem.lean#L5385)

给定非空自然数列，或有两个加数不等，或全列同值而值异于项数，或全列同值且值等于项数。

~~~text
∀(row : List(ℕ)) . row ≠ [] ⟶ (∃(x, y : ℕ) . x ∈ row ∧ y ∈ row ∧ x ≠ y) ∨ (∃(u : ℕ) . row = List.replicate(len(row), u) ∧ len(row) ≠ u) ∨ row = List.replicate(len(row), len(row))
~~~

**范围**　这里按加数已经排成的那一列分情形。原文的加法容许任意数相加，故相等的加数也能用加法合计。

## 计数、交换乘数与因数、数目和单位相等时的平方

[§102，GW 20，137–138 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-102>)

> die Gleichheit der Anzahl und der Einheit

由若干一构成数。相同的数可作单位，再计这些单位有几个。数目与单位可以互换，相等时得到平方，再往上乘方就是反复自乘。

### 1015

推论　[`countingTheUnitAndTheNumberOfUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L5412)

数 n 个一，得 n。数 n 个 u 与数 u 个 n 的合计相同。数目与单位同为 n 时合计为 n 的平方。数 n 个 n 的 k 次幂，得 n 的下一次幂。

~~~text
∀(n, u, k : ℕ) . count(List.replicate(n, 1)) = n ∧ count(List.replicate(n, u)) = count(List.replicate(u, n)) ∧ count(List.replicate(n, n)) = n ^ 2 ∧ count(List.replicate(n, n ^ k)) = n ^ (k + 1)
~~~

**范围**　用有限自然数列表示计数。最后一式把附释所说的继续乘方落实为再乘一次同一个数。

## 按相同的规定分解数

[§102，GW 20，137–138 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-102>)

> das Auflösen der Zahlen nach denselben Bestimmtheiten

附释末句把合计倒过来，说有相应的分解。可在原有的三种规定下逐一看，已知一个加数、已知共同单位和要求数目等于单位时，怎样确定所求的数。

### 1016

推论　[`resolvingByTheSameDeterminations`](../../PhilosophyLean/HegelLogicSystem.lean#L5423)

在自然数里，给定合计和一个加数，余下的加数若存在便唯一。给定合计和正的单位，可取的份数至多一种。若要求份数等于单位，符合的数也至多一个。

~~~text
∀(a, b, u : ℕ) . (∀(i, j : ℕ) . a + i = b ⟶ a + j = b ⟶ i = j) ∧ (0 < u ⟶ (∀(i, j : ℕ) . count(List.replicate(i, u)) = b ⟶ count(List.replicate(j, u)) = b ⟶ i = j)) ∧ (∀(i, j : ℕ) . count(List.replicate(i, i)) = b ⟶ count(List.replicate(j, j)) = b ⟶ i = j)
~~~

**范围**　第 102 节末说有相应的三种分解。这里只在自然数里就已有分解证明唯一性，乘法的单位另须为正。

## 广延和强度都说到定量的界限

[§§100、103，GW 20，136、139 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-103>)

> Die Grenze ist mit dem Ganzen des Quantums selbst identisch

第 100 节的连续与分立说的是量本身。到了定量，界限就是整个定量。就界限自身有多重规定看，是广延量，就它的单纯规定性看，是强度量，也叫作程度（Grad）。

### 1017

推论　[`theWholeQuantumAndItsLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L5448)

若同一定量的界限既可就内含的多重规定看，又可就单纯的规定性看，前一面给出广延量，后一面给出强度量，那么每一定量都兼有这两个方面，不能分出只属其中一面的定量。

~~~text
∀(Q, B : 𝒰) (limitOf : B → Q → Prop) (asMany, asSimple : B → Prop) (extensive, intensive : Q → Prop) . (∀(q : Q) . (∃(b : B) . limitOf(b,q) ∧ asMany(b) ∧ asSimple(b))) ⟶ (∀(q : Q) (b : B) . limitOf(b,q) ⟶ asMany(b) ⟶ extensive(q)) ⟶ (∀(q : Q) (b : B) . limitOf(b,q) ⟶ asSimple(b) ⟶ intensive(q)) ⟶ (∀(q : Q) . extensive(q) ∧ intensive(q)) ∧ ¬(∃(q : Q) . (extensive(q) ∧ ¬intensive(q)) ∨ (intensive(q) ∧ ¬extensive(q)))
~~~

**范围**　本节把整个定量就它的界限来考察。第一项前提据正文和附释合读，把两面落实在同一个界限上。

## 程度有单纯的界限，却在别的量中才有规定

[§104，GW 20，139–140 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-104>)

> schlechthin außer ihr in anderen Größen

程度显得自为而单纯，可它借以成为这个定量的规定却在别的量中。越过刚设定的量，又设定一个量，同一情形便重现。

### 1018

推论　[`degreeAndItsDeterminationInOtherMagnitudes`](../../PhilosophyLean/HegelLogicSystem.lean#L5467)

若按程度（Grad）来看的每一定量都有单纯的界限，又只能在别的量中取得规定，那么取来说明它的另一量自身又有单纯的界限，又要在别的量中取得规定。这里没有只在自身中取得规定的定量。

~~~text
∀(Q : 𝒰) (quantum, simpleLimit : Q → Prop) (determinedIn : Q → Q → Prop) . (∀(q : Q) . quantum(q) ⟶ simpleLimit(q) ∧ (∃(r : Q) . q ≠ r ∧ quantum(r) ∧ determinedIn(q,r))) ⟶ (∀(q : Q) . quantum(q) ⟶ (∃(r, s : Q) . simpleLimit(q) ∧ determinedIn(q,r) ∧ q ≠ r ∧ simpleLimit(r) ∧ determinedIn(r,s) ∧ r ≠ s ∧ quantum(s))) ∧ ¬(∃(q : Q) . quantum(q) ∧ (∀(r : Q) . determinedIn(q,r) ⟶ q = r))
~~~

**范围**　第二次应用同一前提，说出第 104 节所谓同一个矛盾的重现。determinedIn 指在别的量中有它的规定，原文同时提到增加与减少。

## 量的比中两边的值

[§105，GW 20，140 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-105>)

> deren Wert nur in dieser Beziehung ist

在量的比中，每一边的值取决于它同另一边的关系。把这个关系限于正分母的自然数比，可从同倍扩大分子分母说到通分。

### 1019

概念与条件　[`readByRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L5487)

分母为正时，分子分母同乘正整数而保持取值，恰好等于交叉积相等的两对数都取同值。

~~~text
∀(Q : 𝒰) (read : ℕ → ℕ → Q) . (∀(a, b, k : ℕ) . 0 < b ⟶ 0 < k ⟶ read(a · k, b · k) = read(a, b)) ↔ (∀(a, b, c, d : ℕ) . 0 < b ⟶ 0 < d ⟶ a · d = c · b ⟶ read(a, b) = read(c, d))
~~~

**范围**　两个分母各作一次倍数，就得到相同的分母。这里说明取值可以依比而定，允许几个不同的比取同一值。

## 量的增减可以让度作为规则继续有效

[§§107–108，GW 20，141 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-108>)

> ohne daß das Maß, welches insofern eine Regel ist

在度（Maß）中，一种质同一定的量连在一起。量仍有单纯是量的一面。只在这方面增减，定在仍能保有原来的质，原有的度还可作规则。

### 1020

推论　[`increaseWithinAMeasure`](../../PhilosophyLean/HegelLogicSystem.lean#L5502)

若确有单纯量的增减，这种增减既不改质，也不使作为规则的度失效，就有大小不同、质仍相同的两种情形适用同一度。

~~~text
∀(X, Q, M : 𝒰) (quality : X → Q) (magnitude : X → M) (merelyQuantitative, sameMeasure : X → X → Prop) . (∀(x, y : X) . merelyQuantitative(x,y) ⟶ quality(x) = quality(y) ∧ magnitude(x) ≠ magnitude(y)) ⟶ (∀(x, y : X) . merelyQuantitative(x,y) ⟶ sameMeasure(x,y)) ⟶ (∃(x, y : X) . merelyQuantitative(x,y)) ⟶ (∃(x, y : X) . sameMeasure(x,y) ∧ quality(x) = quality(y) ∧ magnitude(x) ≠ magnitude(y))
~~~

**范围**　取第 108 节前半所说能够增减为存在前提。sameMeasure 专指度作为规则仍然有效。

## 量的改变也会成为质的改变

[§§107–109，GW 20，141 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-108>)

> die Veränderung des Quantums auch eine Veränderung der Qualität

第 108 节后半转到改变及于质的情形。度是质的定量，越出这种质的规定，就越出了原来的度。

### 1021

推论　[`quantitativeAlterationAsAChangeOfQuality`](../../PhilosophyLean/HegelLogicSystem.lean#L862)

若这个度把定在系于一种确定的质，原来合于它的定在经过量的变化连质也改变了，就不再合于原来的规则。按第 109 节开头的规定，这次量变便已越出原来的度。

~~~text
∀(X, Q, M : 𝒰) (quality : X → Q) (magnitude : X → M) (underRule : X → Prop) (boundQuality : Q) (beyondMeasure : X → X → Prop) . (∀(x : X) . underRule(x) ⟶ quality(x) = boundQuality) ⟶ (∀(x, y : X) . underRule(x) ⟶ magnitude(x) ≠ magnitude(y) ⟶ ¬underRule(y) ⟶ beyondMeasure(x,y)) ⟶ (∀(x, y : X) . underRule(x) ⟶ magnitude(x) ≠ magnitude(y) ⟶ quality(x) ≠ quality(y) ⟶ ¬underRule(y) ∧ beyondMeasure(x,y))
~~~

**范围**　第二项前提取「无度」最初的意思。质也已经改变是第 108 节后半所取的条件。这里未定出越界的数值。

## 越出原有的度，另一量的关系本身又是度

[§109，GW 20，141 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-109>)

> das Maßlose gleichfalls ein Maß

原来的度借量这一面越出自己的质的规定。所到的另一个量的关系自身又是有质的。第二个规定使这种越出同时成为度的恢复。

### 1022

推论　[`theMeasurelessIsAgainAMeasure`](../../PhilosophyLean/HegelLogicSystem.lean#L5516)

若越出原来那个度的量的关系本身也有质，而有质的量的关系就是度，那么这个关系自身又是度。这里的「无度」仍是对原来的度而言。

~~~text
∀(R : 𝒰) (measure, quantitativeRatio, qualitative : R → Prop) (measurelessFor : R → R → Prop) . (∀(a, b : R) . measure(a) ⟶ measurelessFor(b,a) ⟶ quantitativeRatio(b) ∧ qualitative(b)) ⟶ (∀(r : R) . quantitativeRatio(r) ⟶ qualitative(r) ⟶ measure(r)) ⟶ (∀(a, b : R) . measure(a) ⟶ measurelessFor(b,a) ⟶ measure(b)) ∧ (∀(a : R) . measure(a) ⟶ ¬(∃(b : R) . measurelessFor(b,a) ∧ ¬measure(b)))
~~~

**范围**　measurelessFor 保留「第一个度的」这个限定。原文明确说另一个量的关系同样有质，第二个度由这一步取得。

## 度在自己的否定中仍同自身相合

[§§109–110，GW 20，141–142 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-110>)

> in diesem, welches dessen Negation

质与量原来在度中直接统一。原有的统一被否定，在它的否定中仍有质与量的统一。这样看，消失的是那种统一所带的直接性。

### 1023

推论　[`theImmediacySublatedInMeasure`](../../PhilosophyLean/HegelLogicSystem.lean#L5534)

若越出第一个度的量的关系否定了它，自己却同样有质，因而本身也是度，那么质与量的统一既存在于原来的度中，也存在于它的否定中。

~~~text
∀(R : 𝒰) (measure, quantitativeRatio, qualitative, unity : R → Prop) (measurelessFor, negates : R → R → Prop) . (∀(a, b : R) . measure(a) ⟶ measurelessFor(b,a) ⟶ quantitativeRatio(b) ∧ qualitative(b)) ⟶ (∀(r : R) . quantitativeRatio(r) ⟶ qualitative(r) ⟶ measure(r)) ⟶ (∀(r : R) . measure(r) ⟶ unity(r)) ⟶ (∀(a, b : R) . measurelessFor(b,a) ⟶ negates(b,a)) ⟶ (∀(a, b : R) . measure(a) ⟶ measurelessFor(b,a) ⟶ negates(b,a) ∧ unity(a) ∧ unity(b))
~~~

**范围**　沿用上条得出的第二个度。在度的否定中仍有质与量的统一。第 110 节由此说，被扬弃的是这统一的直接性。

## 有通过自己的否定同自身中介而成为本质

[§§110–111，GW 20，141–142 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-111>)

> Vermittlung mit sich und Beziehung auf sich selbst

质过渡到量，量又在比中显出质来。两者在度中的统一经自己的否定仍是统一。第 111 节从这里把有的直接性改说成同自身的中介。

### 1024

推论　[`immediacyMediatedWithItself`](../../PhilosophyLean/HegelLogicSystem.lean#L5547)

质与量原来直接的统一在自己的否定中恢复。若这种恢复既扬弃原有的直接性，又使有通过自己的否定同自身中介，而有在这样的中介中就是本质，那么直接性在这里已被扬弃，有也就进入本质。

~~~text
∀(U : 𝒰) (immediateUnity, restoredInNegation, immediacySublated, selfMediated, essence : U → Prop) . (∀(u : U) . immediateUnity(u) ⟶ restoredInNegation(u) ⟶ immediacySublated(u)) ⟶ (∀(u : U) . restoredInNegation(u) ⟶ immediacySublated(u) ⟶ selfMediated(u)) ⟶ (∀(u : U) . selfMediated(u) ⟶ essence(u)) ⟶ (∀(u : U) . immediateUnity(u) ⟶ restoredInNegation(u) ⟶ immediacySublated(u) ∧ selfMediated(u) ∧ essence(u))
~~~

**范围**　前两步按第 110 节到第 111 节的衔接来读。末一前提取第 111 节给本质的规定。论证的主项是质与量的统一。

## 本质只在对他者的关系中同自身相关

[§§112–114，GW 20，143–145 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-112>)

> nur indem sie Beziehung auf Anderes ist

有进入本质，作为单纯的自身关系仍在，片面的直接性则降为映现。本质所以同自身相关，在于它把对他者的关系包含在自身之内，这个他者也已有中介。

### 1025

推论　[`relationToSelfThroughAMediatedOther`](../../PhilosophyLean/HegelLogicSystem.lean#L7793)

若本质的自身关系须含有对一个被设定的他者的关系，而这样的他者已经过中介，本质便在同自身相关时同有中介的他者相关。把这种中介一概抽去，也就失去了这里所说的本质的规定。

~~~text
∀(X : 𝒰) (essence, selfRelated, posited, mediated : X → Prop) (relatedTo : X → X → Prop) . (∀(x : X) . essence(x) ⟶ selfRelated(x)) ⟶ (∀(x : X) . essence(x) ⟶ selfRelated(x) ⟶ (∃(y : X) . relatedTo(x,y) ∧ posited(y))) ⟶ (∀(y : X) . posited(y) ⟶ mediated(y)) ⟶ (∀(x : X) . essence(x) ⟶ selfRelated(x) ∧ (∃(y : X) . relatedTo(x,y) ∧ mediated(y))) ∧ (∀(x : X) . (∀(y : X) . relatedTo(x,y) ⟶ ¬mediated(y)) ⟶ ¬essence(x))
~~~

**范围**　posited 指本质反思之内被设定的他者。第 112 节附释批评把否定活动留在本质外面，只拿抽象的剩余作本质。

## 「行星是行星」许诺的区别与重复的谓词

[§§113、115，GW 20，144、146–147 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-115>)

> ein Planet ist

黑格尔从命题本身的形式说起。主词和谓词分开列出，使人等着谓词再说出一个规定。只把主词重说一次，这一句便没有给出它的形式所许诺的区别。

### 1105

概念与条件　[`theSubjectAndPredicateOfAbstractIdentity`](../../PhilosophyLean/HegelLogicSystem.lean#L6131)

若纯粹重复的谓词所明说的规定都已在主词处说出，而给出区别要在谓词处说出一项主词处尚未说出的规定，那么纯粹重复就没有给出这种区别。

~~~text
∀(S, D : 𝒰) (subject, predicate : S → D → Prop) (mereRepetition, givesDifference : S → Prop) . (∀(s : S) . mereRepetition(s) ⟶ (∀(d : D) . predicate(s,d) ⟶ subject(s,d))) ⟶ (∀(s : S) . givesDifference(s) ⟶ (∃(d : D) . predicate(s,d) ∧ ¬subject(s,d))) ⟶ (∀(s : S) . mereRepetition(s) ⟶ ¬givesDifference(s))
~~~

**范围**　subject 和 predicate 分别取两处已经明说的规定。附释还举「磁是磁」「精神是精神」等说法。这里分析的是黑格尔对同一律的命题形式的批评。

## 由外在的比较说到事物自己的规定

[§§116–118，GW 20，147–149 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-117>)

> durch seine eigene Bestimmtheit

区别若只在外部比较中，便不能同时当作事物自身的本质规定。第 117 节附释由此重读莱布尼茨的命题。要把区别归于事物本身，就已经说到规定了的区别。

### 1026

推论　[`comparisonAndDeterminateDifference`](../../PhilosophyLean/HegelLogicSystem.lean#L7813)

若只属于外部比较的差异不能算作事物自身的规定，而事物自身的区别总由它自己的规定性而来，那么要对一切事物说它们本身有别，就得把各自的区别都理解为规定了的区别，不能把差异全归给比较。

~~~text
∀(X : 𝒰) (merelyCompared, belongsToThing, determinateDifference : X → Prop) . (∀(x : X) . merelyCompared(x) ⟶ ¬belongsToThing(x)) ⟶ (∀(x : X) . belongsToThing(x) ⟶ determinateDifference(x)) ⟶ (∀(x : X) . belongsToThing(x)) ⟶ (∀(x : X) . determinateDifference(x) ∧ ¬merelyCompared(x))
~~~

**范围**　全称前提取第 117 节附释所讨论的那条命题。由事物自己的规定性说到规定了的区别，依黑格尔在本节末对莱布尼茨命题的解释。

## 向西六里与向东六里所共有的路程

[§119，GW 20，149–151 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-119>)

> so bleiben die 6 Meilen Wegs oder Raums

黑格尔以正号记向西六里，负号记向东六里。只就正负相消看，两项合为零。若抽去相反的方向，原来在每一项中的六里路程仍在。

### 1027

例证　[`sixMilesWithEitherDirection`](../../PhilosophyLean/HegelLogicSystem.lean#L7824)

若向西六里记为正六，向东六里记为负六，那么两个带方向的量不同，带符号相加为零，而每一项各取绝对值都是六。

~~~text
∀(west, east : ℤ) . west = 6 ⟶ east = − 6 ⟶ west ≠ east ∧ west + east = 0 ∧ Int.natAbs(west) = 6 ∧ Int.natAbs(east) = 6
~~~

**范围**　第 119 节说留下的六里是对立前后两者都有的路程。式中把带符号相加同各取绝对值分开。「里」译原文 Meile，保留原来的计程单位。

## 正项与负项各以对方为自己的他者

[§§119–121，GW 20，149–152 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-119>)

> sein Anderes sich gegenüber hat

本质的区别成为对立。正项不等于负项，却只在同负项的关系中有它自己的规定。把对方排除在自己的位置之外，也就牵涉到对方。

### 1028

推论　[`eachOppositeHasItsOwnOther`](../../PhilosophyLean/HegelLogicSystem.lean#L875)

若正项只在同负项的对立中是正项，负项同样以正项为对方，则有正项当且仅当有负项。又若正项自身排除负的规定，那么它所要求的负项就在与它有别的另一项上。

~~~text
∀(X : 𝒰) (positive, negative : X → Prop) (opposed : X → X → Prop) . (∀(x : X) . positive(x) ⟶ ¬negative(x)) ⟶ (∀(x : X) . positive(x) ⟶ (∃(y : X) . opposed(x,y) ∧ negative(y))) ⟶ (∀(y : X) . negative(y) ⟶ (∃(x : X) . opposed(x,y) ∧ positive(x))) ⟶ ((∃(x : X) . positive(x)) ↔ (∃(y : X) . negative(y))) ∧ (∀(x : X) . positive(x) ⟶ (∃(y : X) . opposed(x,y) ∧ negative(y) ∧ x ≠ y))
~~~

**范围**　互以对方为条件用相对的两项表达，排除则就本项所取的规定说。第 120、121 节进一步从双方各自独立的困难说到同一与区别的统一，即根据。

## 圆心和圆周同属圆的概念

[§119，GW 20，149–151 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-119>)

> Mittelpunkt und Peripherie gleich wesentlich

同一附释在方向和颜色之后谈到圆。圆心和圆周彼此对立，圆的概念却同样需要两者。例中的对立属于圆的两个规定。

### 1106

例证　[`centerAndCircumferenceInTheConceptOfACircle`](../../PhilosophyLean/HegelLogicSystem.lean#L6143)

若圆心和圆周互相对立，却都是圆的本质规定，因而都属于圆的概念，就不能一概排除对立的两项规定同属一个概念。

~~~text
∀(C, D : 𝒰) (essential, belongs : C → D → Prop) (opposed : D → D → Prop) (circle : C) (center, circumference : D) . essential(circle,center) ⟶ essential(circle,circumference) ⟶ opposed(center,circumference) ⟶ (∀(c : C) (d : D) . essential(c,d) ⟶ belongs(c,d)) ⟶ ¬(∀(c : C) (x, y : D) . opposed(x,y) ⟶ belongs(c,x) ⟶ ¬belongs(c,y))
~~~

**范围**　圆心和圆周的对立照第 119 节用语。两项各有确定内容，式中以关系 opposed 表达其对立。

## 理由为意志所接受才作为动机起作用

[§§121–122，GW 20，152–153 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-122>)

> durch die Aufnahme in einen Willen

根据还没有在自身中规定的内容，也还没有成为目的。即使说一个行动理由好，也只就它有可肯定的一面而言。要说它怎样发生作用，附释举出意志对它的接纳。

### 1029

推论　[`aGroundBecomingAnActiveMotive`](../../PhilosophyLean/HegelLogicSystem.lean#L7833)

若所举的理由有可肯定的一面，按本节抽象的用法就能称为好理由。在行动一例中，若意志接纳这样的理由使它成为能动的动机，并因而成为原因，那么经意志接纳，这同一个好理由便是起作用的动机和原因。

~~~text
∀(R, W : 𝒰) (affirmative, goodReason, activeMotive, cause, effective : R → Prop) (takesUp : W → R → Prop) . (∀(r : R) . affirmative(r) ⟶ goodReason(r)) ⟶ (∀(w : W) (r : R) . goodReason(r) ⟶ takesUp(w,r) ⟶ activeMotive(r)) ⟶ (∀(r : R) . activeMotive(r) ⟶ cause(r)) ⟶ (∀(r : R) . cause(r) ⟶ effective(r)) ⟶ (∀(r : R) . affirmative(r) ⟶ goodReason(r) ∧ (∀(w : W) . takesUp(w,r) ⟶ activeMotive(r) ∧ cause(r) ∧ effective(r)))
~~~

**范围**　第 122 节说好理由可以有后果，也可以没有后果。意志的接纳是附释举出的起作用的一条途径，要另作条件给出。

## 物的属性与构成这个物的诸质料

[§§123–130，GW 20，153–157 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-130>)

> ebenso selbständige als negierte

物有属性，属性在物中才有其立足处。把属性自身的反思提出来，它们又成为质料，物反过来由诸质料构成。第 130 节把物的矛盾落在同一批质料的这两重地位上。

### 1030

推论　[`theThingAndTheIndependenceOfItsMatters`](../../PhilosophyLean/HegelLogicSystem.lean#L7850)

若物由质料构成，构成它的质料有独立性，物的统一又把同一质料降为属性，那么总有构成这物的质料兼具这两重地位。若本质性的实存这样扬弃自身就是现象，物便是现象。

~~~text
∀(T, M : 𝒰) (thing, appearance : T → Prop) (constitutes, independentMatter, reducedToProperty : M → T → Prop) . (∀(t : T) . thing(t) ⟶ (∃(m : M) . constitutes(m,t))) ⟶ (∀(m : M) (t : T) . constitutes(m,t) ⟶ independentMatter(m,t)) ⟶ (∀(m : M) (t : T) . thing(t) ⟶ constitutes(m,t) ⟶ reducedToProperty(m,t)) ⟶ (∀(t : T) (m : M) . independentMatter(m,t) ⟶ reducedToProperty(m,t) ⟶ appearance(t)) ⟶ (∀(t : T) . thing(t) ⟶ (∃(m : M) . independentMatter(m,t) ∧ reducedToProperty(m,t)) ∧ appearance(t))
~~~

**范围**　第 125 节说属性在物中反映到自身，第 127 节改说物在诸质料中反映到自身。第 130 节把两面合起来，从这种矛盾说到现象，末一步另列为前提。

## 现象的根据本身也是现象

[§§131–132，GW 20，157–158 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-132>)

> Dieser sein Grund ist ebensosehr ein Erscheinendes

本质的映现展开为现象，现象的存立成为形式的一项规定。它的根据在形式的另一规定中，而这个根据本身也显现。由此才有存立的无穷中介。

### 1031

推论　[`appearanceHasItsGroundInAnotherAppearance`](../../PhilosophyLean/HegelLogicSystem.lean#L7865)

若现象的根据在形式的另一项规定中，这样的根据本身也是现象，那么由一个现象求得根据，又可以就这个根据求得同样显现的根据。没有一个现象的根据全在现象以外。

~~~text
∀(X : 𝒰) (appearance, determinationOfForm : X → Prop) (groundOf : X → X → Prop) . (∀(x : X) . appearance(x) ⟶ (∃(y : X) . groundOf(y,x) ∧ determinationOfForm(y))) ⟶ (∀(x, y : X) . appearance(x) ⟶ groundOf(y,x) ⟶ determinationOfForm(y) ⟶ appearance(y)) ⟶ (∀(x : X) . appearance(x) ⟶ (∃(y, z : X) . groundOf(y,x) ∧ appearance(y) ∧ groundOf(z,y) ∧ appearance(z))) ∧ ¬(∃(x : X) . appearance(x) ∧ (∀(y : X) . groundOf(y,x) ⟶ ¬appearance(y)))
~~~

**范围**　两次应用同一条说明，显出中介所以继续的根据。第 132 节末还把这无穷中介合看为自身关系的统一，称为现象世界。

## 形式反映到自身时就是内容

[§§133–134，GW 20，158–159 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-133>)

> die Verdopplung der Form

形式反映到自身，成为本质的存立，展开来便是现象的规律。现象中不独立而可变的一面也叫形式。把后一种形式同内容相对，仍须看到内容自己所含的形式。

### 1032

推论　[`theFormThatConstitutesContent`](../../PhilosophyLean/HegelLogicSystem.lean#L7889)

若内容总有反映到自身的形式，这种形式内在于内容，形式又以外在于内容的方式出现，那么同一内容既有反映到自身的内在形式，也有外在形式，因而没有全然无形式的内容。

~~~text
∀(C, F : 𝒰) (content : C → Prop) (reflectedForm, internalTo, externalTo : F → C → Prop) . (∀(c : C) . content(c) ⟶ (∃(f : F) . reflectedForm(f,c))) ⟶ (∀(f : F) (c : C) . reflectedForm(f,c) ⟶ internalTo(f,c)) ⟶ (∀(c : C) . content(c) ⟶ (∃(f : F) . externalTo(f,c))) ⟶ (∀(c : C) . content(c) ⟶ (∃(f : F) . internalTo(f,c) ∧ reflectedForm(f,c)) ∧ (∃(g : F) . externalTo(g,c))) ∧ ¬(∃(c : C) . content(c) ∧ (∀(f : F) . ¬internalTo(f,c)))
~~~

**范围**　两次说形式分别取附释说的反映到自身和没有反映到自身。两处量词各述其规定，未要求有两个独立的东西。

## 诸部分合成整体才是部分

[§§134–136，GW 20，159–161 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-135>)

> nur Teile in ihrer identischen Beziehung aufeinander

整体由彼此有别、各自独立的部分组成。可是说它们是部分，就已把它们放在合成同一整体的关系中。第 136 节附释沿着这个关系解释何以可以不断把部分又当整体。

### 1033

推论　[`thePartsInTheirRelationToOneAnother`](../../PhilosophyLean/HegelLogicSystem.lean#L897)

若部分总是整体的部分，并且只在同别的部分共同组成这个整体时才是部分，那么凡作为部分的，都能指出它所同属的整体以及同它相联的另一部分。完全离开这种联系，它就失去作为部分的规定。

~~~text
∀(X : 𝒰) (whole : X → Prop) (partOf, joins : X → X → Prop) . (∀(p, w : X) . partOf(p,w) ⟶ whole(w)) ⟶ (∀(p, w : X) . partOf(p,w) ⟶ (∃(q : X) . partOf(q,w) ∧ p ≠ q ∧ joins(p,q))) ⟶ (∀(p : X) . (∃(w : X) . partOf(p,w)) ⟶ (∃(q, w : X) . whole(w) ∧ partOf(p,w) ∧ partOf(q,w) ∧ p ≠ q ∧ joins(p,q))) ∧ (∀(p : X) . (∀(q : X) . ¬joins(p,q)) ⟶ ¬(∃(w : X) . partOf(p,w)))
~~~

**范围**　取第 135 节所说的彼此有别的诸部分。失去部分的规定时，原先作为部分的东西还可以另作整体来考察。

## 力借表现才回到自身而成为力

[§§136–142，GW 20，160–164 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-137>)

> die Äußerung die Vermittlung

力从自身排斥出去而表现，恰在这种表现中才回到自身。第 138 节把这两面说成内与外，内容是同一个整体。到谈人的内在时，黑格尔特意指定外在指行动。

### 1034

推论　[`theManifestationOfForce`](../../PhilosophyLean/HegelLogicSystem.lean#L915)

若现实的力总有所表现，正是经由表现回到自身，内外的内容又逐项相同，那么现实的力在表现中返回自身，内在的每一项内容都见于它的表现。

~~~text
∀(F, E, C : 𝒰) (actualForce, returns : F → Prop) (manifestation : E → F → Prop) (inner : F → C → Prop) (outer : E → C → Prop) . (∀(f : F) . actualForce(f) ⟶ (∃(e : E) . manifestation(e,f))) ⟶ (∀(f : F) (e : E) . manifestation(e,f) ⟶ returns(f)) ⟶ (∀(f : F) (e : E) . manifestation(e,f) ⟶ (∀(c : C) . inner(f,c) ↔ outer(e,c))) ⟶ (∀(f : F) . actualForce(f) ⟶ returns(f) ∧ (∃(e : E) . manifestation(e,f) ∧ (∀(c : C) . inner(f,c) ↔ outer(e,c)))) ∧ (∀(f : F) (c : C) . actualForce(f) ⟶ inner(f,c) ⟶ (∃(e : E) . manifestation(e,f) ∧ outer(e,c)))
~~~

**范围**　内容相同取第 138、139 节对内外关系的说明。manifestation 指力的表现。第 140 节附释举人的例子时，外在取其行动，单是身体的外貌不在此义之内。

## 事情本身也是它的条件之一

[§§147–149，GW 20，167–169 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-147>)

> die Sache ist selbst eine der Bedingungen

第 147 节说条件具足时事情必须成为现实，紧接着把事情自己列入条件。这里的事情起先还是内在的内容，同作为结果的外在实存有别。

### 1107

概念与条件　[`theThingItselfAmongItsConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L6154)

若事情本身也是它的一个条件，条件全部具足就意味着事情作为内在内容已被预设，其余各项条件也都已具备，反过来这两者合起来就给出全体条件。按第 147 节，事情于是成为现实。

~~~text
∀(X : 𝒰) (condition : X → X → Prop) (presupposed, actual : X → Prop) (thing : X) . condition(thing,thing) ⟶ ((∀(c : X) . condition(c,thing) ⟶ presupposed(c)) ⟶ actual(thing)) ⟶ ((∀(c : X) . condition(c,thing) ⟶ presupposed(c)) ↔ presupposed(thing) ∧ (∀(c : X) . condition(c,thing) ⟶ c ≠ thing ⟶ presupposed(c))) ∧ (presupposed(thing) ⟶ (∀(c : X) . condition(c,thing) ⟶ c ≠ thing ⟶ presupposed(c)) ⟶ actual(thing))
~~~

**范围**　presupposed 用于事情本身时，取起初内在而可能的事情。actual 说经活动获得外在实存。前后是同一个内容。

## 活动把条件用作材料，使事情获得实存

[§§146–149，GW 20，166–169 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-148>)

> die Bedingungen in die Sache

条件本来是各自存在的外部情状。活动把这些条件用作材料，条件原有的实存被扬弃，事情的规定才得到外在实存。现实可能性的各个环节在这同一活动中相接。

### 1035

推论　[`theUseOfTheConditionsGivesTheThingExistence`](../../PhilosophyLean/HegelLogicSystem.lean#L935)

若一切条件具足便有活动展开，活动把这些条件用作材料，经此使用又使事情获得实存，那么在条件具足时，能指出把这些条件用起来的同一活动，事情也就实现了。

~~~text
∀(X, C, A : 𝒰) (condition : C → X → Prop) (available : C → Prop) (atWork : A → X → Prop) (usesUp : A → C → Prop) (realized : X → Prop) . (∀(x : X) . (∀(c : C) . condition(c,x) ⟶ available(c)) ⟶ (∃(a : A) . atWork(a,x))) ⟶ (∀(x : X) (a : A) . atWork(a,x) ⟶ (∀(c : C) . condition(c,x) ⟶ usesUp(a,c))) ⟶ (∀(x : X) (a : A) . atWork(a,x) ⟶ (∀(c : C) . condition(c,x) ⟶ usesUp(a,c)) ⟶ realized(x)) ⟶ (∀(x : X) . (∀(c : C) . condition(c,x) ⟶ available(c)) ⟶ (∃(a : A) . atWork(a,x) ∧ (∀(c : C) . condition(c,x) ⟶ usesUp(a,c))) ∧ realized(x))
~~~

**范围**　首项前提按第 147、148 节合读，限于所说的必然性。全体条件包括起初作为内在者的事情自己。usesUp 说的是扬弃条件原有的独立实存而使之进入事情的内容。

## 受作用者作为实体也活动，因而发生反作用

[§§153–156，GW 20，170–174 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-154>)

> Aber als Substanz ist sie ebenso aktiv

作用所及的另一个实体起先是被动的。它作为实体又有活动，扬弃加到它身上的作用而反作用于前一个实体。这样，最初的原因也受到作用。

### 1036

推论　[`reactingAsSubstance`](../../PhilosophyLean/HegelLogicSystem.lean#L950)

若受作用的一方就此而言是被动的，作为实体又是能动的，因而对先来的作用发生反作用，而这又是施加于原先一方的作用，那么两个实体各自都有能动和被动的规定。

~~~text
∀(S : 𝒰) (substance, active, passive : S → Prop) (actsOn, reactsTo : S → S → Prop) . (∀(a, b : S) . actsOn(a,b) ⟶ passive(b)) ⟶ (∀(b : S) . substance(b) ⟶ active(b)) ⟶ (∀(a, b : S) . actsOn(a,b) ⟶ active(b) ⟶ reactsTo(b,a)) ⟶ (∀(a, b : S) . reactsTo(b,a) ⟶ actsOn(b,a)) ⟶ (∀(a, b : S) . substance(a) ⟶ substance(b) ⟶ actsOn(a,b) ⟶ passive(b) ∧ active(b) ∧ reactsTo(b,a) ∧ passive(a) ∧ active(a))
~~~

**范围**　第三个前提按第 154 节取实体扬弃加在自身上的作用而反作用于对方的情形。先后两方各自的能动和被动有其不同的关系。

## 相互作用中显露的必然性和自由

[§§155–159，GW 20，173–176 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-158>)

> Diese Wahrheit der Notwendigkeit ist somit die Freiheit

因和果互换时，两方各自的独立性都只在它们的关系中才有。把这个关系看成自身设定差别又在差别中保持自身，原来隐藏的必然联系便显出来。第 158 节把这样的独立性叫作自由。

### 1037

推论　[`independenceInReciprocalAction`](../../PhilosophyLean/HegelLogicSystem.lean#L6171)

若相互作用自己设定差别又在这种运动中保持自身，这样就显出先前隐而未显的必然性。若这种显露了的必然性在差别中仍与自身同在就具有自由的自身关系，那么相互作用达到这个规定时，必然性既已显明，其真理就是自由。

~~~text
∀(R : 𝒰) (reciprocalAction, setsItsDifference, remainsWithItself, necessityRevealed, freeSelfRelation : R → Prop) . (∀(r : R) . reciprocalAction(r) ⟶ setsItsDifference(r)) ⟶ (∀(r : R) . reciprocalAction(r) ⟶ remainsWithItself(r)) ⟶ (∀(r : R) . setsItsDifference(r) ⟶ remainsWithItself(r) ⟶ necessityRevealed(r)) ⟶ (∀(r : R) . necessityRevealed(r) ⟶ remainsWithItself(r) ⟶ freeSelfRelation(r)) ⟶ (∀(r : R) . reciprocalAction(r) ⟶ necessityRevealed(r) ∧ freeSelfRelation(r))
~~~

**范围**　reciprocalAction 取第 156、157 节展开后的规定。末一前提依第 158 节对独立性的说明。第 159 节随即据这种自由的自身中介说概念是有和本质的真理。

## “玫瑰不是红的”仍给玫瑰留下颜色

[§173，GW 20，187 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-173>)

> die Rose ist nicht rot

在第一重否定中，主词还同作为相对普遍者的谓词有联系，所否定的是一个特定的颜色。若进而说出另一种颜色，便又作了一个肯定判断。

### 1108

概念与条件　[`rose`](../../PhilosophyLean/HegelLogicSystem.lean#L6186)

在没有取红色值的条件下，取某个别的颜色值恰好等于确有颜色值。

~~~text
∀(X, Y : 𝒰) (color : X → Option(Y)) (red : Y) (x : X) . color(x) ≠ some(red) ⟶ ((∃(c : Y) . color(x) = some(c) ∧ c ≠ red) ↔ color(x) ≠ none)
~~~

**范围**　空值也符合没有取红色值。原文留下主词与颜色一般的关系，正好补上颜色值存在的条件。

## 这所房屋的具体构造成为判断的根据

[§§178–180，GW 20，189–191 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-179>)

> so und so beschaffen

先说「这房屋好」，个别的主词还没有说出使它合于房屋之用的具体情形。把它怎样构造也说在主词里，个别现实与普遍规定的关系才有根据。这个中介把判断引向推论。

### 1042

推论　[`theConstitutionOfThisHouse`](../../PhilosophyLean/HegelLogicSystem.lean#L2109)

若房屋的具体构造把这所房屋同房屋这一属联结起来，构造与属的规定相称又给肯定的评价以根据，那么只要能说明这所房屋具备合于房屋规定的构造，就能指出介于个别者与属之间的这一项特殊规定，并据此断定它好。

~~~text
∀(H, D, G : 𝒰) (ofKind : H → G → Prop) (constituted : H → D → Prop) (fits : D → G → Prop) (mediates : D → H → G → Prop) (goodAs : H → G → Prop) (house : H) (kind : G) . ofKind(house,kind) ⟶ (∀(x : H) (g : G) (d : D) . ofKind(x,g) ⟶ constituted(x,d) ⟶ mediates(d,x,g)) ⟶ (∀(d : D) (x : H) (g : G) . mediates(d,x,g) ⟶ fits(d,g) ⟶ goodAs(x,g)) ⟶ (∃(d : D) . constituted(house,d) ∧ fits(d,kind)) ⟶ (∃(d : D) . constituted(house,d) ∧ mediates(d,house,kind) ∧ fits(d,kind) ∧ goodAs(house,kind))
~~~

**范围**　d 取就这项判断而言的具体构造。第 179 节把「如此这般构成的」说入主词，第 180 节才明说这种构成是判断的中介根据。这里只取相称这一支。

## 第一格中由个别经特殊到普遍

[§183，GW 20，193 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-183>)

> ein Subjekt als Einzelnes durch eine Qualität

第一格的个别主词借一项质的规定和普遍规定结合。黑格尔注明，主词和结论的谓词实际拥有的其他规定在这一形式中暂且不论。

### 1151

推论　[`firstFigure`](../../PhilosophyLean/HegelSyllogism.lean#L21)

这个体具某中项规定，凡具它者皆具一普遍规定，故这个体具该普遍规定。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, U : Entity → Prop) . M(x) ⟶ (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ U(x)
~~~

**范围**　用全称前提推出当前个体的结论。§185 才追究两个前提的根据。

## 说某一方面较为本质，也要再借一个规定来说明

[§184，GW 20，194 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-184>)

> wesentlicher als die andere sei

同一具体对象有许多可充中项的方面。要把某一方面说成比别的更本质，附释指出这种推论又会抓住某个个别规定，以它来支持所作的选择。

### 1109

推论　[`groundingTheSelectionOfAMiddleTerm`](../../PhilosophyLean/HegelLogicSystem.lean#L6199)

若把某个规定说成本质的，须由主词的一个方面来支持，而对用作支持的方面也提出同样的本质性要求，那么为这次选择作根据的规定本身又要求一个方面来作根据。

~~~text
∀(D : 𝒰) (belongsToSubject, claimedEssential : D → Prop) (supports : D → D → Prop) . (∀(d : D) . claimedEssential(d) ⟶ (∃(e : D) . belongsToSubject(e) ∧ supports(e,d))) ⟶ (∀(d : D) . claimedEssential(d) ⟶ (∀(e : D) . belongsToSubject(e) ⟶ supports(e,d) ⟶ claimedEssential(e)) ⟶ (∃(e, f : D) . belongsToSubject(e) ∧ supports(e,d) ∧ belongsToSubject(f) ∧ supports(f,e)))
~~~

**范围**　第二个条件表示把选取中项时提出的要求再施于所取的根据。附释着眼于每次所凭的仍是个别规定，未要求先后使用的方面互不相同。

## 具体主词能供给多个中项

[§184，GW 20，194 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-184>)

> deren es als unmittelbares, somit empirisch-konkretes, mehrere hat

一个经验上具体的主词本有多种规定。形式推论从中抽出哪一规定，便可以经这一规定把主词系到相应的普遍者。

### 1152

推论　[`twoMiddles`](../../PhilosophyLean/HegelSyllogism.lean#L25)

同一个体若具两规定，它们分别足以推出两个结论，则该个体上两结论都成立。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, N, U, V : Entity → Prop) . M(x) ⟶ N(x) ⟶ (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ (∀(a : Entity) . N(a) ⟶ V(a)) ⟶ U(x) ∧ V(x)
~~~

**范围**　分别用第一格。无需假设两个结论相互冲突，原文所举相反结论的情形见 1154。

## 同一中项又可联系不同的普遍者

[§184，GW 20，194 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-184>)

> durch denselben medius terminus

即便只用一种特殊规定，特殊者本身仍可以有不同规定。第一格也容许以同一中项为主词给出几个不同的大前提。

### 1153

推论　[`oneMiddleTwoUniversals`](../../PhilosophyLean/HegelSyllogism.lean#L30)

一个体具一个中项规定，若该项分别足以推出两种普遍规定，则该个体兼具二者。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, U, V : Entity → Prop) . M(x) ⟶ (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ (∀(a : Entity) . M(a) ⟶ V(a)) ⟶ U(x) ∧ V(x)
~~~

**范围**　两个大前提各须给出。中项相同，原有小前提就可在两次推论中共用。

## 换一个中项便能为相反的规定作推论

[§184，GW 20，194 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-184>)

> Mit einem anderen medius terminus

附释说，选取一个从中可以过渡到所求规定的中项，再取别的中项，所能证明的甚至会走到相反的规定。这里须分清据某一方面可以推出什么和断定这项结论为真。

### 1154

推论　[`opposedConclusionsThroughDifferentAspects`](../../PhilosophyLean/HegelSyllogism.lean#L37)

若同一主词有两个可作中项的规定，按一个可以为某项结论作推论，按另一个可以为相反的结论作推论，那么就同一主词有推论分别支持相反的规定。

~~~text
∀(X, D : 𝒰) (x : X) (M, N : X → Prop) (supported : X → D → Prop) (opposed : D → D → Prop) (u, v : D) . M(x) ⟶ N(x) ⟶ opposed(u,v) ⟶ (∀(a : X) . M(a) ⟶ supported(a,u)) ⟶ (∀(a : X) . N(a) ⟶ supported(a,v)) ⟶ (∃(d, e : D) . supported(x,d) ∧ supported(x,e) ∧ opposed(d,e))
~~~

**范围**　supported 指按所取的方面可以作这样的形式推论。opposed 说两项结论的对立。附释的落脚处是这种作法对真理的不足。

## 把每个直接前提再作推论，要求每次加倍

[§185，GW 20，194–195 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-185>)

> sich immer verdoppelnde Forderung

两端借中项而联系，两端同中项的关系却仍直接给出。若把每个这样的前提再用推论来证明，大前提和小前提各要两个前提，未获中介的要求逐次加倍。

### 1155

推论　[`theDoublingDemandForFurtherProofs`](../../PhilosophyLean/HegelSyllogism.lean#L67)

每个直接前提都再用有两个直接前提的推论来证明。对任意有限的起始推论树，如此同时展开 n 轮后，仍待证明的前提数是原来的二的 n 次方倍，而且总为正。

~~~text
∀(t : Grounding) (n : ℕ) . outstanding(furtherGrounds(n, t)) = 2 ^ n · outstanding(t) ∧ 0 < outstanding(furtherGrounds(n, t))
~~~

**范围**　逐处计数。即便两支出现相同的前提，也分别计算。第 189 节把各格的中介关系合看成相互预设的圆圈，那一步不再按这棵树计算。

**相关校读证明**　[Enz.immediatePremisesAndInferences](../companion/Enz.md#s17)

## 第一格中的前提在另两格中得到中介

[§§183、185–189，GW 20，193–198 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-189>)

> jene wird in der dritten, diese in der zweiten Figur vermittelt

E 指个别，B 指特殊，A 指普遍。第一格 E–B–A 以 B 为中项，E 与 B、B 与 A 的联系本身还要中介。E 与 B 由 A 居中，B 与 A 则由 E 居中。另两格也各有两个这样的前提。

### 1039

概念与条件　[`premiseMediationByAnotherFigure`](../../PhilosophyLean/HegelLogicSystem.lean#L1004)

在三格中任取 f 和 g。g 所中介的联系是 f 的前提之一，恰当且仅当 g 是 f 以外的一格。

~~~text
∀(f, g : MediatingFigure) . (mediatedLink(g) = firstPremise(f) ∨ mediatedLink(g) = secondPremise(f)) ↔ g ≠ f
~~~

**范围**　按第 189 节，第一格的 E 与 B 由第三格中介，B 与 A 由第二格中介。这里比的是联系所涉及的两项，略去述谓方向。

## 各项都曾居中

[§§183、186–189，GW 20，193、195–198 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-189>)

> jedes Moment die Bestimmung und Stelle der Mitte

各项也都各自做过端项。顺着原书三格的次序看，第一格中介 E 与 A，第二格中介 A 与 B，第三格中介 B 与 E。给定这样的一对端项，所指的格就确定了。

### 1040

辅助引理　[`identifyingTheMediatingFigure`](../../PhilosophyLean/HegelLogicSystem.lean#L1013)

这三格中，若两格所中介的两端相同，便是同一格。

~~~text
∀(f, g : MediatingFigure) . mediatedLink(f) = mediatedLink(g) ⟶ f = g
~~~

**范围**　三格分别以特殊、个别、普遍为中项。所比较的是个别、特殊、普遍在格中的位置，同一格内可以有许多具体推论。

## 中介两个前提便须用到三格

[§189，GW 20，197–198 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-189>)

> ein Kreis sich gegenseitig voraussetzender Vermittlungen

第一格所用的两个前提分别由第三格和第二格中介。黑格尔紧接着说，后两格中每一格也预设另外两格。第 1039、1040 条把同一对规定在不同格中所处的位置逐一列过。

### 1098

推论　[`theCircleOfMediations`](../../PhilosophyLean/HegelLogicSystem.lean#L1647) · [C17](../../READINGS.md#c17)

在原书列出的三格中，若已取入至少一格，且每取入一格，也取入中介其两个前提的格，那么三格都在其中。

~~~text
∀(included : MediatingFigure → Prop) . (∃(f : MediatingFigure) . included(f)) ⟶ (∀(f : MediatingFigure) . included(f) ⟶ (∃(g, h : MediatingFigure) . included(g) ∧ included(h) ∧ mediatedLink(g) = firstPremise(f) ∧ mediatedLink(h) = secondPremise(f))) ⟶ ∀(j : MediatingFigure) . included(j)
~~~

**范围**　各前提按所联的两项来记。第 189 节说中介的完成还只是在自身中，表现为相互预设的中介所成的圆圈。这里追踪各格的依存关系。

## 每一格的两个前提由另外两格分别中介

[§§183、185–189，GW 20，193–198 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-189>)

> ein Kreis sich gegenseitig voraussetzender Vermittlungen

第一格 E–B–A 的 E–B 在第三格中得到中介，B–A 在第二格中得到中介。另两格的前提也各要其余两格。第 189 节借此重看第 185 节留下的直接前提。

### 1150

概念与条件　[`theFiguresMediateOneAnothersPremises`](../../PhilosophyLean/HegelLogicSystem.lean#L6117)

任取一格，它的前后两个前提所联系的两项分别由另外两格中介。这两格又各自以原来那一格所中介的联系为前提之一。

~~~text
∀(f : MediatingFigure) . ∃(g, h : MediatingFigure) . f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ firstPremise(f) = mediatedLink(g) ∧ secondPremise(f) = mediatedLink(h) ∧ (firstPremise(g) = mediatedLink(f) ∨ secondPremise(g) = mediatedLink(f)) ∧ (firstPremise(h) = mediatedLink(f) ∨ secondPremise(h) = mediatedLink(f))
~~~

**范围**　E、B、A 依次指个别、特殊、普遍。按第 189 节辨认每次联结的是哪两项，略去主谓先后。这样看得出各格互相预设的关系。

## 经验地说「所有人都会死」已经预设盖约一例

[§§189–190，GW 20，197–199 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-190>)

> daß schon vorher die Sätze über den einzelnen Gajus

全体推论把所有具体个体收进中项。若要按逐个查明的经验命题来理解大前提，说出「所有人都会死」以前，就须已查明盖约会死。所有金属导电一例中的铜也处在这个位置。

### 1041

推论　[`whatAnEmpiricalMajorPremisePresupposes`](../../PhilosophyLean/HegelLogicSystem.lean#L1021)

若大前提的根据在于已经逐个查明每一个体的情形，那么对于其中任一个体，大前提有了这种根据，就须已查明这一例。只要这一例还未查明，大前提就还缺少这样的根据。

~~~text
∀(X : 𝒰) (kind, ascertained : X → Prop) (warrantedMajor : Prop) . (warrantedMajor ⟶ (∀(a : X) . kind(a) ⟶ ascertained(a))) ⟶ (∀(x : X) . kind(x) ⟶ (warrantedMajor ⟶ ascertained(x)) ∧ (¬ascertained(x) ⟶ ¬warrantedMajor))
~~~

**范围**　ascertained 取附释所说事先已单独确认为正确。盖约会死和铜导电两项结论都落在各自大前提须先查明的个别命题之中。

## 选言推论中属的全部特殊化

[§§177、191，GW 20，189、199 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-191>)

> als Totalität seiner Besonderungen

§177 在必然性判断中说属和相互排斥的种。到 §191 作中项的普遍者既是特殊化的全体，又落实到其中一个特殊者。因此排除其余各项才足以留下指定的一项。

### 1038

推论　[`judgmentByKind`](../../PhilosophyLean/HegelLogicSystem.lean#L962)

若诸种划分一属，且属内的个体不落在指定种以外的任何一种中，它就落在指定种中。

~~~text
∀(X, S : 𝒰) (g : X → Prop) (k : S → X → Prop) . Division(g, k) ⟶ (∀(s : S) (x : X) . g(x) ⟶ (∀(t : S) . t ≠ s ⟶ ¬k(t, x)) ⟶ (∀(inst : DecidableEq(S)) . k(s, x)))
~~~

**范围**　证明调用划分的穷尽性，要能判定种名相等与否，无须种数有限。

## 安瑟尔谟所排除的是仅在理智之中

[§193，GW 20，201–203 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-193>)

> non potest esse in intellectu solo

第 193 节附释引安瑟尔谟。若无可设想比它更大的那一项只在理智中，就仍可设想它也在实在中，而这会是更大的。黑格尔随后指出，最完善者的规定已经预设主客观的统一。

### 1043

推论　[`anselmOnWhatCannotBeInThoughtAlone`](../../PhilosophyLean/HegelLogicSystem.lean#L6213)

设已有无可设想比它更大者的思想。若仅在理智中就仍可设想也在实在中，这样又可设想比仅在理智中更大的，那么所说的这一项就不能只在理智中。给定它在理智中，便得到它并非不在实在中。

~~~text
∀(X : 𝒰) (inThought, inReality, conceivableAsReal : X → Prop) (greaterConceivable : X → X → Prop) (greatest : X) . inThought(greatest) ⟶ (∀(y : X) . ¬greaterConceivable(y,greatest)) ⟶ (∀(x : X) . inThought(x) ⟶ ¬inReality(x) ⟶ conceivableAsReal(x)) ⟶ (∀(x : X) . inThought(x) ⟶ ¬inReality(x) ⟶ conceivableAsReal(x) ⟶ (∃(y : X) . greaterConceivable(y,x))) ⟶ ¬(inThought(greatest) ∧ ¬inReality(greatest)) ∧ ¬¬inReality(greatest)
~~~

**范围**　第三、四个前提分开写「可以设想也在实在中」和「这样更大」两步。结论保留反证的双重否定。黑格尔接着批评最完善者的规定已经预设思想和客观性的统一。

## 相对中心、依存的客体与绝对中心轮流居中

[§§197–198，GW 20，206–207 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-198>)

> ein Dreifaches von Schlüssen

相对中心本身兼有中心性和依存性。依存的客体又把绝对中心与相对中心分开并联系起来。最后，作为普遍重力的绝对中心把相对中心与依存的客体联系起来。

### 1044

概念与条件　[`theThreeMiddlesOfAbsoluteMechanism`](../../PhilosophyLean/HegelLogicSystem.lean#L1032)

相对中心兼有中心性和依存性，因而中介绝对中心与依存的客体。客体的依存性又使两个中心分列为两端而彼此相关。绝对中心以其个别性使相对中心与依存的客体分开，以普遍重力把它们联在一起。按这种区分而又联结两端的作用，客体与绝对中心也各居中项。

~~~text
∀(O : 𝒰) (central, dependent, universalGravity : O → Prop) (divides, relates, mediates : O → O → O → Prop) (absolute, relative, objects : O) . central(absolute) ⟶ universalGravity(absolute) ⟶ central(relative) ⟶ dependent(relative) ⟶ dependent(objects) ⟶ (∀(a, r, o : O) . central(a) ⟶ central(r) ⟶ dependent(r) ⟶ dependent(o) ⟶ mediates(r,a,o)) ⟶ (∀(a, r, o : O) . central(a) ⟶ central(r) ⟶ dependent(o) ⟶ divides(o,a,r) ∧ relates(o,a,r)) ⟶ (∀(a, r, o : O) . universalGravity(a) ⟶ central(r) ⟶ dependent(o) ⟶ divides(a,r,o) ∧ relates(a,r,o)) ⟶ (∀(m, x, y : O) . divides(m,x,y) ⟶ relates(m,x,y) ⟶ mediates(m,x,y)) ⟶ mediates(relative,absolute,objects) ∧ mediates(objects,absolute,relative) ∧ mediates(absolute,relative,objects)
~~~

**范围**　第一重中介据第 197 节。后两重合用第 198 节两次说到的区分和联结。变量只取绝对机械性中的三项规定，objects 合指依存的客体，mediates 把中项写在首位。

## 中性产物中的差别消失，分离还须另一过程

[§§200–203，GW 20，207–208 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-202>)

> fällt außer jenem ersten Prozesse

彼此有张力的客体产生中性物。原来相对的性质在产物中已被扬弃，使它重新分化的原则并没有以活动的方式留在里面。黑格尔据此把分离同产生中性物的过程分开。

### 1045

推论　[`separationIsExternalToNeutralization`](../../PhilosophyLean/HegelLogicSystem.lean#L1050)

若产生中性物的过程没有使其重新分化的能动原则，而使这个产物分离的过程须有这项原则，那么所取的同一产物是中性的，使之分离的过程又必有别于产生它的过程。

~~~text
∀(P, O : 𝒰) (neutralizes, separates, containsPrincipleOfSeparation : P → O → Prop) (neutral : O → Prop) . (∀(p : P) (x : O) . neutralizes(p,x) ⟶ neutral(x) ∧ ¬containsPrincipleOfSeparation(p,x)) ⟶ (∀(q : P) (x : O) . separates(q,x) ⟶ containsPrincipleOfSeparation(q,x)) ⟶ (∀(p, q : P) (x : O) . neutralizes(p,x) ⟶ separates(q,x) ⟶ neutral(x) ∧ p ≠ q)
~~~

**范围**　containsPrincipleOfSeparation 说这过程自身具有使产物重新分化的能动原则。第二前提取第 202 节所谓分离所需的判分原则。

## 有限目的的产品又可作别的目的的手段或材料

[§§209–212，GW 20，213–214 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-211>)

> Mittel oder Material für andere Zwecke

手段一面在目的支配下，一面作为客体对材料起作用。目的实现后，所得的形式还从外面加在材料上，产品便又可以进入别的目的关系。

### 1046

推论　[`aRealizedFiniteEndIsAvailableForOtherEnds`](../../PhilosophyLean/HegelLogicSystem.lean#L1064)

若有限目的实现时只给材料加上外在形式，这样的产品就又可作别的目的的手段或材料。再依第 212 节对这一步的说明，同一产品因为只被规定为手段或材料，也已经显出它在这一关系中的不独立。

~~~text
∀(P, O : 𝒰) (finite : P → Prop) (realizedIn, externallyFormed : P → O → Prop) (meansFor, materialFor : O → P → Prop) (merelyIdeal : O → Prop) . (∀(p : P) (x : O) . finite(p) ⟶ realizedIn(p,x) ⟶ externallyFormed(p,x)) ⟶ (∀(p : P) (x : O) . externallyFormed(p,x) ⟶ (∃(q : P) . p ≠ q ∧ (meansFor(x,q) ∨ materialFor(x,q)))) ⟶ (∀(x : O) (q : P) . (meansFor(x,q) ∨ materialFor(x,q)) ⟶ merelyIdeal(x)) ⟶ (∀(p : P) (x : O) . finite(p) ⟶ realizedIn(p,x) ⟶ (∃(q : P) . p ≠ q ∧ (meansFor(x,q) ∨ materialFor(x,q)) ∧ merelyIdeal(x)))
~~~

**范围**　第 211 节说目的关系还会继续。第三项前提取下一节的解释，merelyIdeal 指客体在这样的规定中只有观念性的地位。可作某种用途未要求后一目的已经实现。

## 肢体的活动回到同一主体，生命由此再生产自身

[§§216–222，GW 20，219–221 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-218>)

> die eine des Subjekts

肢体彼此既作手段又作目的，各自维持自身。它们的生产归入同一主体的活动，所再生产的就是这主体。后面才有同外在自然的关系和类的过程。

### 1047

推论　[`theLivingSubjectReproducesItself`](../../PhilosophyLean/HegelLogicSystem.lean#L1078)

若活的主体有肢体在作生产活动，各肢体的生产又全归于这个主体的活动，因而所生产的就是它自身，那么既能指出一项肢体所作而属于主体的活动，也能说在这过程中主体再生产自身。

~~~text
∀(L, M, A : 𝒰) (living : L → Prop) (memberOf : M → L → Prop) (performs : M → A → Prop) (belongsTo : A → L → Prop) (reproduces : L → L → Prop) . (∀(s : L) . living(s) ⟶ (∃(m : M) (a : A) . memberOf(m,s) ∧ performs(m,a))) ⟶ (∀(m : M) (a : A) (s : L) . memberOf(m,s) ⟶ performs(m,a) ⟶ belongsTo(a,s)) ⟶ (∀(s : L) . living(s) ⟶ (∀(m : M) (a : A) . memberOf(m,s) ⟶ performs(m,a) ⟶ belongsTo(a,s)) ⟶ reproduces(s,s)) ⟶ (∀(s : L) . living(s) ⟶ (∃(m : M) (a : A) . memberOf(m,s) ∧ performs(m,a) ∧ belongsTo(a,s)) ∧ reproduces(s,s))
~~~

**范围**　末一前提取第 218 节说的肢体活动的统一。reproduces 在此说第一个过程中的自身维持。第 221 节类的过程中生成的生命个体另有含义。

## 善的实现重新唤起理论认识的前提

[§§223–225、233–235，GW 20，221–223、227–228 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-234>)

> die Erinnerung an die Voraussetzung des theoretischen Verhaltens

理论认识把客观世界看作真实的内容，实践活动要按目的规定这个世界。第 234 节写到活动扬弃目的的主观性时，重提对象本身有真实内容这个前提。第 235 节才说理论理念和实践理念的统一。

### 1048

推论　[`theGoodAndThePresuppositionOfKnowing`](../../PhilosophyLean/HegelLogicSystem.lean#L1092)

若实现善的活动是实践的，并扬弃目的的片面主观性，这一步又使人忆及对象本身有真实内容，便重新包含了理论认识的环节。按第 235 节的说明，这一活动遂有理论和实践的统一。

~~~text
∀(A : 𝒰) (realizesGood, overcomesSubjectivity, recallsObjectiveTruth, practical, theoreticalMoment, unity : A → Prop) . (∀(a : A) . realizesGood(a) ⟶ practical(a) ∧ overcomesSubjectivity(a)) ⟶ (∀(a : A) . overcomesSubjectivity(a) ⟶ recallsObjectiveTruth(a)) ⟶ (∀(a : A) . recallsObjectiveTruth(a) ⟶ theoreticalMoment(a)) ⟶ (∀(a : A) . practical(a) ⟶ theoreticalMoment(a) ⟶ unity(a)) ⟶ (∀(a : A) . realizesGood(a) ⟶ practical(a) ∧ theoreticalMoment(a) ∧ unity(a))
~~~

**范围**　overcomesSubjectivity 限于第 234 节后半说的把对立本身扬弃的活动。把善固定为应当而不断重提目的的情形，属于该节前半的有限立场。

## 终点把开端和它的否定都作为环节保存

[§§237–243，GW 20，228–231 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-242>)

> als aufgehobene, d. i. zugleich als aufbewahrte

开端看似只是直接的，进一步规定使它的直接性降为一个环节。第二项也在自身中克服其片面性。终点把二者统一，回看开端，理念作为单纯结果的外观也随之消失。

### 1049

推论　[`bothMomentsPreservedInTheEnd`](../../PhilosophyLean/HegelLogicSystem.lean#L6229)

若终点的统一扬弃开端与它的否定，而被扬弃的规定正是作为环节被保存的规定，那么开端和它的否定都保存在这个统一里，也都取得环节的地位。

~~~text
∀(M, U : 𝒰) (opposed : M → M → Prop) (completes : U → M → M → Prop) (sublates, preserves, asMoment : U → M → Prop) . (∀(u : U) (a, b : M) . completes(u,a,b) ⟶ opposed(b,a) ⟶ sublates(u,a) ∧ sublates(u,b)) ⟶ (∀(u : U) (m : M) . sublates(u,m) ⟶ preserves(u,m) ∧ asMoment(u,m)) ⟶ (∀(u : U) (a, b : M) . completes(u,a,b) ⟶ opposed(b,a) ⟶ preserves(u,a) ∧ preserves(u,b) ∧ asMoment(u,a) ∧ asMoment(u,b))
~~~

**范围**　第一步承接第 241 节所说双方各自克服片面性的双重运动。第二步取第 242 节明说的被扬弃亦即同时被保存。

## 理念把自己作为自然自由地释放出来

[§§236、243–244、247–248，GW 20，228、231、237–238 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-244>)

> sich als Natur frei aus sich zu entlassen

作为逻辑理念，理念的对象是它自己。第 244 节取它的特殊性和他在环节，说它把自己自由地释放为自然。到第 247 节，外在性成为自然自身的规定。

### 1050

推论　[`theIdeaReleasesItselfAsNature`](../../PhilosophyLean/HegelLogicSystem.lean#L2124)

若思维自身的理念决意把他在环节释放出来，它便把自己作为自然释放出来。若自然是处在他在形式中的理念，而这种形式使外在性成为自身的规定，那么同一自然既是理念的他在，外在性又属于它本身。

~~~text
∀(I, N : 𝒰) (selfThinking, resolvesOnOtherness : I → Prop) (releasedAs, ideaInOtherness : I → N → Prop) (essentiallyExternal : N → Prop) . (∀(i : I) . selfThinking(i) ⟶ resolvesOnOtherness(i) ⟶ (∃(n : N) . releasedAs(i,n))) ⟶ (∀(i : I) (n : N) . releasedAs(i,n) ⟶ ideaInOtherness(i,n)) ⟶ (∀(i : I) (n : N) . ideaInOtherness(i,n) ⟶ essentiallyExternal(n)) ⟶ (∀(i : I) . selfThinking(i) ⟶ resolvesOnOtherness(i) ⟶ (∃(n : N) . releasedAs(i,n) ∧ ideaInOtherness(i,n) ∧ essentiallyExternal(n)))
~~~

**范围**　决意这一环节依第 244 节另列。第 247 节强调外在性是自然之所以为自然的规定，超出了自然相对于理念或精神的外在关系。

## 经验物理学准备材料，自然哲学还要指出相应的现象

[§246，GW 20，236 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-246>)

> die empirische Erscheinung

物理学已经寻求力、规律和种属。自然哲学考察同一普遍内容的内在必然性，经验物理学又是它形成的条件。即使概念规定已经说出，仍须指出相应的现象并说明相应在哪里。

### 1056

推论　[`empiricalPhysicsAndTheExpositionOfNature`](../../PhilosophyLean/HegelLogicSystem.lean#L6248)

若自然哲学的陈述既要按照概念规定给出对象，又须指明确与之相应的经验现象，那么可以指出这一现象并说明它与概念规定相应。依第 246 节对必然性根据的限定，这一现象虽在陈述之内，仍不充当内容之必然性的根据。

~~~text
∀(D, E : 𝒰) (expounded, articulatedByConcept : D → Prop) (named, shownToCorrespond, groundOfNecessity : E → D → Prop) . (∀(d : D) . expounded(d) ⟶ articulatedByConcept(d)) ⟶ (∀(d : D) . expounded(d) ⟶ (∃(e : E) . named(e,d) ∧ shownToCorrespond(e,d))) ⟶ (∀(e : E) (d : D) . articulatedByConcept(d) ⟶ shownToCorrespond(e,d) ⟶ ¬groundOfNecessity(e,d)) ⟶ (∀(d : D) . expounded(d) ⟶ (∃(e : E) . named(e,d) ∧ shownToCorrespond(e,d) ∧ ¬groundOfNecessity(e,d)))
~~~

**范围**　经验物理学是科学形成的条件。把概念规定列为必然性的根据，从而排除以相应现象作这种根据，是第三项前提所取的黑格尔的立场。

## 自然各阶的进展与活的个体的形态变化

[§§247–249，GW 20，237–239 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-249>)

> auf dieses allein ist daher existierende Metamorphose beschränkt

第 249 节把自然各阶的必然相继放在构成自然根据的理念中。变形属于概念的发展。说到实际存在的变形，黑格尔就把它限定在活的个体上。

### 1051

推论　[`developmentAndExistingMetamorphosis`](../../PhilosophyLean/HegelLogicSystem.lean#L1107)

若只有概念的变化才是发展，变形也就只属于概念。概念在自然中或只是内在的，或作为活的个体而存在。这样，现实存在的变形便只发生在活的个体身上。

~~~text
∀(X : 𝒰) (metamorphosis, developmentOfConcept, merelyInward, existingAsSuch, livingIndividual : X → Prop) . (∀(x : X) . metamorphosis(x) ⟶ developmentOfConcept(x)) ⟶ (∀(x : X) . developmentOfConcept(x) ⟶ merelyInward(x) ∨ livingIndividual(x)) ⟶ (∀(x : X) . merelyInward(x) ⟶ ¬existingAsSuch(x)) ⟶ (∀(x : X) . metamorphosis(x) ⟶ existingAsSuch(x) ⟶ livingIndividual(x))
~~~

**范围**　x 取这种发展的承担者。「仅为内在者」排除了概念自身作为这样的承担者而存在。第 249 节先把自然各阶的相继放在理念中，继而说明现实的变形限于何处。

## 地点作为空间中的现在通向另一地点

[§§258–261，GW 20，247、249、251–252 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-261>)

> nur als räumliches Jetzt

地点是空间同时间的统一。作为空间中的个别地点，它又只是空间中的现在。现在的消逝及其空间规定的重新产生，使地点成为另一地点。黑格尔把这重变化称为运动。

### 1052

推论　[`thePlaceAsASpatialNow`](../../PhilosophyLean/HegelLogicSystem.lean#L1121)

若地点是空间中的现在，这个现在消逝时空间规定又在另一地点重新产生，消逝与重新产生构成运动，那么一个地点在运动中通向另一个地点，后者本身也有现在这个时间规定。

~~~text
∀(P : 𝒰) (place, spatialNow, vanishes : P → Prop) (renewedAt, motion : P → P → Prop) . (∀(p : P) . place(p) ⟶ spatialNow(p)) ⟶ (∀(p : P) . spatialNow(p) ⟶ vanishes(p) ∧ (∃(q : P) . place(q) ∧ p ≠ q ∧ renewedAt(p,q))) ⟶ (∀(p, q : P) . vanishes(p) ⟶ renewedAt(p,q) ⟶ motion(p,q)) ⟶ (∀(p : P) . place(p) ⟶ (∃(q : P) . p ≠ q ∧ spatialNow(q) ∧ motion(p,q)))
~~~

**范围**　地点成为另一地点取第 261 节的说明。这里先考察空间、时间和地点的概念关系，具体物体的运动规律在后文才说。

## 质量增加而速度按比例减少，运动量相同

[§§261、265，GW 20，252–253、257–258 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-261>)

> wenn die Masse vermehrt

杠杆的距离和质量、运动的速度和质量是第 261 节并举的例子。第 265 节专说运动量，说明这两个因素能够相互替代。

### 1110

推论　[`massAndSpeedInTheQuantityOfMotion`](../../PhilosophyLean/HegelLogicSystem.lean#L6261)

取正的质量 m。改以 k 倍质量和速度 w 来算，所得乘积同原先的质量乘速度 v 相等，恰好当 v 是 w 的 k 倍。若 w 为正、k 大于一，这时质量确已增加、速度确已减少，而乘积不变。

~~~text
∀(m, v, w, k : ℕ) . 0 < m ⟶ ((m · v = (m · k) · w) ↔ v = k · w) ∧ (0 < w ⟶ 1 < k ⟶ v = k · w ⟶ m < m · k ∧ w < v ∧ m · v = (m · k) · w)
~~~

**范围**　据第 261 节的「按比例减少」写出相等条件。以自然数作例，速度只取大小，运动量按第 265 节取两个因素的乘积。

## 运动传递时两个物体暂成一体又彼此抵抗

[§§263–265，GW 20，256–258 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-265>)

> Mitteilung der Bewegung

两个物体作为质量只有量的区别，因而暂时合成一个物体，运动成为它们共同的运动。各自又都直接是一个一，所以彼此有抵抗。

### 1053

推论　[`communicationOfMotionAndResistance`](../../PhilosophyLean/HegelLogicSystem.lean#L1133)

若运动中相接的两物体作为质量只有量的区别，因而暂成一体并有共同的运动，同时又各是独立的一，因而彼此抵抗，那么运动的传递和相互抵抗就同在这一次接触中。

~~~text
∀(B : 𝒰) (individualBody : B → Prop) (inMovingContact, onlyMassDifference, momentaryWhole, commonMotion, resists : B → B → Prop) . (∀(a, b : B) . inMovingContact(a,b) ⟶ onlyMassDifference(a,b) ∧ individualBody(a) ∧ individualBody(b)) ⟶ (∀(a, b : B) . inMovingContact(a,b) ⟶ onlyMassDifference(a,b) ⟶ momentaryWhole(a,b)) ⟶ (∀(a, b : B) . momentaryWhole(a,b) ⟶ commonMotion(a,b)) ⟶ (∀(a, b : B) . inMovingContact(a,b) ⟶ individualBody(a) ⟶ individualBody(b) ⟶ resists(a,b) ∧ resists(b,a)) ⟶ (∀(a, b : B) . inMovingContact(a,b) ⟶ momentaryWhole(a,b) ∧ commonMotion(a,b) ∧ resists(a,b) ∧ resists(b,a))
~~~

**范围**　原文分两步说明，先取质量的量的区别，再取物体各自为一。共同运动只说运动传递时的环节，碰撞之后的速度另当别论。

## 下落路程随时间的平方而变

[§267，GW 20，263–264 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-267>)

> die Quadrate der verflossenen Zeiten

§267 区分发现定律和为定律作证。把原文给的路程和时间关系写成 s = ct²，可以先求出时间按整数倍增加时路程的变化。

### 1054

推论　[`fallScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L1150)

若路程恒为给定常数乘时间平方，时间乘任一自然数，路程便乘该数的平方。

~~~text
∀(d : ℕ → ℕ) (c : ℕ) . FallLaw(d, c) ⟶ (∀(t, k : ℕ) . d(t · k) = d(t) · (k · k))
~~~

**范围**　平方律和同一常数是前提。此处只推比例变化，黑格尔对证明的要求另见 1111。

## 把落体的时间由 t 增加到 t 加一个时段

[§267，GW 20，261–264 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-267>)

> indem t zu t+ϑ werde

黑格尔在脚注中说，拉格朗日先收下经验给出的平方关系，再在力学中应用函数的展开。把落体时间增加一段，平方关系给出的路程增量恰有一次项和二次项。

### 1111

推论　[`theTwoTermsOfTheFallIncrement`](../../PhilosophyLean/HegelLogicSystem.lean#L6279)

若落体路程是时间平方的 b 倍，把时刻 t 增加 h，所得总路程就是原路程加上 2bth 和 bh² 两项。

~~~text
∀(s : ℕ → ℕ) (b : ℕ) . (∀(t : ℕ) . s(t) = b · (t · t)) ⟶ (∀(t, h : ℕ) . s(t + h) = s(t) + (2 · b · t) · h + b · (h · h))
~~~

**范围**　据第 267 节谈拉格朗日的脚注。先给平方律，再算自然数时段内的增量。展开中的两项对应时段的一次和二次幂。

## 距离的立方与周期的平方

[§270，GW 20，268、274–275 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-270>)

> Im dritten Keplerschen Gesetz

开普勒第三定律在附释中先用 A³/T² 为常数写出。到附释末，黑格尔又从时间与空间在自由运动中的规定说到这一关系。

### 1055

推论　[`orbitScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L1157)

若距离的立方等于周期的平方乘固定系数，距离乘某数的平方、周期乘其立方以后仍满足同一等式。

~~~text
∀(d, t, c, k : ℕ) . (d · d) · d = c · (t · t) ⟶ ((d · (k · k)) · (d · (k · k))) · (d · (k · k)) = c · ((t · ((k · k) · k)) · (t · ((k · k) · k)))
~~~

**范围**　等式两边同乘六次方。原比式要求周期非零，交叉相乘后的等式也容许零。

**相关校读证明**　[Enz.Orbit.periodLaw](../companion/Enz.md#s18) · [Enz.Orbit.conics](../companion/Enz.md#s20) · [Enz.Orbit.speed](../companion/Enz.md#s21) · [Enz.Orbit.vertex](../companion/Enz.md#s22) · [Enz.Orbit.threeSpeeds](../companion/Enz.md#s23)

## 开普勒第三定律中的距离平方和 A 除以 T²

[§§267、270，GW 20，264、268、274–275 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-270>)

> Im dritten Keplerschen Gesetz

黑格尔把 A³ 除以 T² 拆成 A² 乘以 A 除以 T²，再把后一项叫作普遍重力。比较两组数据可以看出，他说的反平方关系在哪一步从第三定律得到。

### 1145

推论　[`keplersRatioAndTheInverseSquare`](../../PhilosophyLean/HegelLogicSystem.lean#L6905)

若正的距离参数 a、b 和周期 t、u 符合同一常数下的开普勒第三定律，那么 a 除以 t²、b 除以 u² 分别乘上相应的距离平方，所得相等。若 a 小于 b，前一个比值就较大。若 b 小于 a，后一个就较大。

~~~text
∀(a, b, t, u : ℕ) . 0 < a ⟶ 0 < b ⟶ 0 < t ⟶ 0 < u ⟶ a · a · a · (u · u) = b · b · b · (t · t) ⟶ (a · (u · u)) · (a · a) = (b · (t · t)) · (b · b) ∧ (a < b ⟶ b · (t · t) < a · (u · u)) ∧ (b < a ⟶ a · (u · u) < b · (t · t))
~~~

**范围**　用交叉积表示比值。把 A 除以 T² 称为普遍重力是第 270 节的这一步解释。计算用整条轨道的参数，椭圆上逐点变化的向径另有问题。

## 两次反射中的入射面和反射面

[§§277–278，GW 20，280–282 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-278>)

> wenn ein zweiter Spiegel angebracht wird

单次反射中，入射角和反射角相等并在同一平面。附释添置第二面镜子后，黑格尔把第二次反射的明暗同两个平面的相对位置联系起来。

### 1112

推论　[`planesOfTwoReflections`](../../PhilosophyLean/HegelLogicSystem.lean#L6293)

若每次的入射面和反射面重合，按黑格尔所说，第二次反射仍有完全亮度须两次反射共面，那么最初的入射面同末次的反射面重合。若这两面垂直，按他另给的判断便会变暗，也不合于完全亮度的条件。

~~~text
∀(P : 𝒰) (perpendicular : P → P → Prop) (fullBrightness, darkness : Prop) (firstIn, firstOut, secondIn, secondOut : P) . firstIn = firstOut ⟶ secondIn = secondOut ⟶ (fullBrightness ⟶ firstOut = secondIn) ⟶ (perpendicular(firstOut,secondIn) ⟶ darkness) ⟶ (∀(p : P) . ¬perpendicular(p,p)) ⟶ (fullBrightness ⟶ firstIn = secondOut) ∧ (perpendicular(firstIn,secondOut) ⟶ darkness ∧ ¬fullBrightness)
~~~

**范围**　只有同一次反射共面和垂直面不重合是这里的几何条件。明暗随两面关系而定的说法照录附释的历史解释。

## 诸元素在地球的气象过程中取得存立

[§§281–286，GW 20，285–288 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-286>)

> den meteorologischen Prozeß

空气、火、水和土性先被分说为个别物体的一般物理元素。在气象过程中它们是地球这一整体的环节。第 286 节把它们的产生和存立都放在这一过程之内。

### 1113

推论　[`theElementsWithinTheMeteorologicalProcess`](../../PhilosophyLean/HegelLogicSystem.lean#L6307)

若这些元素都是地球的气象过程的环节，作为这种环节又在过程中取得存立并被产生出来，那么任取其中两个，都可就同一个过程说明它们在其中的产生和存立。

~~~text
∀(E, P : 𝒰) (element : E → Prop) (momentOf, subsistsIn, producedIn : E → P → Prop) (earthProcess : P) . (∀(e : E) . element(e) ⟶ momentOf(e,earthProcess)) ⟶ (∀(e : E) (p : P) . momentOf(e,p) ⟶ subsistsIn(e,p) ∧ producedIn(e,p)) ⟶ (∀(e, f : E) . element(e) ⟶ element(f) ⟶ (∃(p : P) . momentOf(e,p) ∧ momentOf(f,p) ∧ subsistsIn(e,p) ∧ producedIn(e,p) ∧ subsistsIn(f,p) ∧ producedIn(f,p)))
~~~

**范围**　momentOf 限于第 286 节的物理元素。原先作为概念环节展开的那些元素，现在说到它们怎样在地球过程中有实存。

## 比重中的重量与体积

[§293，GW 20，292–293 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-293>)

> ein Verhältnis des Gewichts der Masse zu dem Volumen

黑格尔把比重或密度规定为质量的重量同体积之比，随后讨论用空隙解释密度差别的做法。这里先看同一比怎样在改变两个量后保持。

### 1057

推论　[`densityScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L1170)

体积为正时，重量和体积同乘一个正数，所得比重相等。

~~~text
∀(w, v, k : ℕ) . 0 < v ⟶ 0 < k ⟶ EqualDensity(w, v, w · k, v · k)
~~~

**范围**　用自然数的交叉积规定等比。孔隙的物理解释不进入这个等式。

## 振动弯曲时内侧缩短、外侧伸长

[§§293、301，GW 20，292–293、299–300 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-301>)

> die äußere Seite aber verlängert

第 301 节附释写弦或杆弯曲时向着圆心的一侧缩短，外侧伸长。紧接的代词在 1830 年本与通行网页的次序相反。借第 293 节的比重定义，可以另说明怎样的体积条件支持哪一种读法。

### 1114

校读　[`densityOnTheTwoSidesOfABendingRod`](../../PhilosophyLean/HegelLogicSystem.lean#L6323)

若取正而相同的重量与截面积，弯曲后内侧比原来短，外侧比原来长，体积便从内侧、原长到外侧依次增大。把重量同各体积交叉相乘可见，比重依次减小。

~~~text
∀(w, a, inner, rest, outer : ℕ) . 0 < w ⟶ 0 < a ⟶ 0 < inner ⟶ inner < rest ⟶ rest < outer ⟶ 0 < a · inner ∧ a · inner < a · rest ∧ a · rest < a · outer ∧ w · (a · inner) < w · (a · rest) ∧ w · (a · rest) < w · (a · outer)
~~~

**范围**　固定重量和截面积是本项另加的比较条件。1830 年本第 298–299 页从内、外侧说到比重与凝聚时作 von jener … vermindert, von dieser vermehrt，通行网页交换了两个代词。本式只算比重。

## 从振动中交替的变化说到热

[§§298–302，GW 20，295、297–300 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-302>)

> die Negation des materiellen spezifischen Bestehens

物体在弹性变化中恢复自己的比重。内在震颤中，物质各部分相互外在的存立和它的否定交替发生。第 302 节随即把交替本身也看作对这种特殊存立的否定，由此说到热。

### 1059

推论　[`theNegationInTheAlternationOfSound`](../../PhilosophyLean/HegelLogicSystem.lean#L6335)

若发声物体有这种交替，交替本身又是对物质特殊存立的否定，而这样的否定就是黑格尔所说比重和凝聚的实在的观念性，他又将它规定为热，那么发声中就有对这种特殊存立的否定，也有与声音一同出现的热。

~~~text
∀(B : 𝒰) (sounding, alternation, negatesSpecificSubsistence, realIdealityOfDensityAndCohesion, heat : B → Prop) . (∀(b : B) . sounding(b) ⟶ alternation(b)) ⟶ (∀(b : B) . alternation(b) ⟶ negatesSpecificSubsistence(b)) ⟶ (∀(b : B) . negatesSpecificSubsistence(b) ⟶ realIdealityOfDensityAndCohesion(b)) ⟶ (∀(b : B) . realIdealityOfDensityAndCohesion(b) ⟶ heat(b)) ⟶ (∀(b : B) . sounding(b) ⟶ negatesSpecificSubsistence(b) ∧ heat(b))
~~~

**范围**　把交替本身看作对存立的否定是第 302 节的关键解释。附释以发声、受击及摩擦的物体发热为其现象。这里没有用振动次数计算温度。

## 重量不变时膨胀改变比重

[§§293、303，GW 20，292–293、300–301 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-303>)

> als aufhebend die Beschränkung

§303 说从占据空间这一面来看，热表现为膨胀。沿用 §293 的比重规定，把同一份物质的重量固定下来，再考察体积增加的情形。

### 1058

推论　[`expansionAltersDensity`](../../PhilosophyLean/HegelLogicSystem.lean#L1176)

若同一正重量所占的体积增加，前后比重就不满足相等条件。

~~~text
∀(w, v, z : ℕ) . 0 < w ⟶ v < z ⟶ ¬EqualDensity(w, v, w, z)
~~~

**范围**　比重相等的定义要求两体积都为正。初体积为正时，附证还给出交叉积的严格次序。

**相关校读证明**　[Enz.lowerAfterExpansion](../companion/Enz.md#s10)

## 说明磁极同名的第三极本身也在吸引和排斥中受规定

[§§312–314，GW 20，307–310 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-314>)

> gleicherweise von einem Dritten

附释先复述同名相斥、异名相吸的定律，再说同名的判别本身就要用到吸引或排斥。第三极由此进入说明，可这个第三极也只在同别的极打交道时才有它的规定。

### 1115

推论　[`likePolesByTheirRelationToAThird`](../../PhilosophyLean/HegelLogicSystem.lean#L6348)

若两极同名就在于同受第三极吸引或同受它排斥，第三极的规定也只在它与别的极的吸引或排斥中，那么用来说明同名的那个第三极，自己也从这同一作用中取得规定。

~~~text
∀(P : 𝒰) (attracts, repels, like : P → P → Prop) (determinedByInteraction : P → Prop) . (∀(x, y : P) . like(x,y) ⟶ (∃(z : P) . (attracts(z,x) ∧ attracts(z,y)) ∨ (repels(z,x) ∧ repels(z,y)))) ⟶ (∀(z, p : P) . (attracts(z,p) ∨ repels(z,p)) ⟶ determinedByInteraction(z)) ⟶ (∀(x, y : P) . like(x,y) ⟶ (∃(z : P) . ((attracts(z,x) ∧ attracts(z,y)) ∨ (repels(z,x) ∧ repels(z,y))) ∧ determinedByInteraction(z)))
~~~

**范围**　第 314 节附释先用第三极说明同名，再回到第三极自己的规定，指出各项规定的相对性。这里只要求能指出一个共同的第三极。

## 磁体的一端吸引另一端所排斥的那个第三者

[§§312–314，GW 20，307–310 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-314>)

> was das andere

第 314 节正文说的是磁体两端的活动。对同一个第三者，一端使之接近，另一端使之远离。结合附释说明同名的办法，便知两端不能算作同名。

### 1116

推论　[`theOppositeActionsOfTheTwoEnds`](../../PhilosophyLean/HegelLogicSystem.lean#L6362)

若一端吸引同一个第三极而另一端排斥它，吸引和排斥又各自相互，同一对极在这次作用中不能又吸引又排斥，那么按同名的两极应同受这个第三极吸引或同受它排斥的条件，磁体的两端就彼此有别，且不同名。

~~~text
∀(P : 𝒰) (attracts, repels, like : P → P → Prop) (x, y, z : P) . (like(x,y) ⟶ (attracts(z,x) ∧ attracts(z,y)) ∨ (repels(z,x) ∧ repels(z,y))) ⟶ (∀(a, b : P) . attracts(a,b) ⟶ attracts(b,a)) ⟶ (∀(a, b : P) . repels(a,b) ⟶ repels(b,a)) ⟶ (∀(a, b : P) . attracts(a,b) ⟶ ¬repels(a,b)) ⟶ attracts(x,z) ⟶ repels(y,z) ⟶ ¬like(x,y) ∧ x ≠ y
~~~

**范围**　正文以两端作用于第三者来说，附释却以同受第三者的作用来说。从一个方向换到另一个方向所需的相互性明列为前提。同名条件只用于这一次比较。

## 接触中的电张力与物体的机械独立

[§§323–325，GW 20，324–327 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-324>)

> eine entgegengesetzte Spannung

接触使一个物体的物理差别进入另一个，两个物体同时仍保持机械上的独立。第 324 节把电的张力说成由此产生的对立。整个物体带着具体规定进入过程，要到下一节才说。

### 1117

推论　[`theSurfaceInElectricalTension`](../../PhilosophyLean/HegelLogicSystem.lean#L6380)

在黑格尔所说的电接触中，若一物的物理差别传给另一物而二者仍机械地独立，由这两项条件便产生对立的张力。若这种独立性又使具体的物理本性没有整个进入电过程，那么就已有张力而物体尚未整个进入过程。

~~~text
∀(B : 𝒰) (electricalContact, communicatesDifference, remainsSeparate, tension, involvesWholeNature : B → B → Prop) . (∀(x, y : B) . electricalContact(x,y) ⟶ communicatesDifference(x,y) ∧ remainsSeparate(x,y)) ⟶ (∀(x, y : B) . communicatesDifference(x,y) ⟶ remainsSeparate(x,y) ⟶ tension(x,y)) ⟶ (∀(x, y : B) . electricalContact(x,y) ⟶ remainsSeparate(x,y) ⟶ ¬involvesWholeNature(x,y)) ⟶ (∀(x, y : B) . electricalContact(x,y) ⟶ tension(x,y) ∧ ¬involvesWholeNature(x,y))
~~~

**范围**　范围限于第 324 节所说的电关系。附释举表面光滑与粗涩等条件说明电的正负怎样显现，第 325 节才说整个物体参与的化学过程。

## 这一过程的产品在另一过程中作条件

[§§328–329、335，GW 20，328–330、342–343 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-329>)

> in einem anderen als Produkt

化学过程的各环节各有产品，过程在自己的产品中熄灭。一物在这个过程中作条件，在另一个过程中又是产品。第 329 节据此按它在各过程中的位置说明化学特性。

### 1118

推论　[`productsAsConditionsOfAnotherProcess`](../../PhilosophyLean/HegelLogicSystem.lean#L6394)

若一种物体在某个过程里作条件，在另一个过程中又是产品，而每一过程以其条件为出发点，在自己的产品中结束，那么同一物体便处在一个过程的终点，同时是另一个过程的起始条件。

~~~text
∀(P, B : 𝒰) (conditionIn, productOf : B → P → Prop) (takesBeginningFrom : P → B → Prop) (endsIn : P → B → Prop) . (∀(b : B) (p : P) . conditionIn(b,p) ⟶ (∃(q : P) . q ≠ p ∧ productOf(b,q))) ⟶ (∀(b : B) (p : P) . conditionIn(b,p) ⟶ takesBeginningFrom(p,b)) ⟶ (∀(b : B) (q : P) . productOf(b,q) ⟶ endsIn(q,b)) ⟶ (∀(b : B) (p : P) . conditionIn(b,p) ⟶ (∃(q : P) . q ≠ p ∧ productOf(b,q) ∧ endsIn(q,b) ∧ takesBeginningFrom(p,b)))
~~~

**范围**　两个过程彼此有别，终点和起始条件落在同一个物体上。第 329 节明说各个过程各从外面取得开端，又在自己的产品中熄灭。

## 化学过程在中性物中熄灭，有机体在终点重建开端

[§§202–203、329、335–337，GW 20，208、329–330、342–345 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-335>)

> facht sich nicht in ihm selbst wieder an

个别的化学过程有其产物，产物又可在别的过程中作条件。第 335 节说这过程的火在中性物中熄灭。再看作为条件的物体本身也由过程产生，黑格尔才说到自己点燃、自己维持的过程。

### 1060

推论　[`theChemicalProcessAndSelfRenewal`](../../PhilosophyLean/HegelLogicSystem.lean#L1184)

若某个有限的化学过程在其中性产物里熄灭而不自行重启，有机过程却须在终点自行重建开端，那么只取这个在中性物中熄灭的过程，还没有有机过程的规定。

~~~text
∀(P, B : 𝒰) (finiteChemical, organic : P → Prop) (neutralProduct, resumesIn : P → B → Prop) . (∀(p : P) . finiteChemical(p) ⟶ (∃(b : B) . neutralProduct(p,b) ∧ ¬resumesIn(p,b))) ⟶ (∀(p : P) . organic(p) ⟶ (∀(b : B) . neutralProduct(p,b) ⟶ resumesIn(p,b))) ⟶ (∀(p : P) . finiteChemical(p) ⟶ ¬organic(p))
~~~

**范围**　第二前提把第 337 节所说终点重建开端用在这个待考察的终点上。第 336 节另从过程整体看条件本身怎样成为产品。

## 地球作为有机体的形态和生命活动的前提

[§§337–342，GW 20，344–347 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-338>)

> der Erdkörper als das allgemeine System der individuellen Körper

地质有机体把各种物体联成一个普遍系统。活物把这个直接的总体置于自己面前，从中取得存在的条件和活动的材料。地质总体自己还没有主体同自身中介的生命过程。

### 1061

推论　[`theEarthAsPresuppositionOfLivingActivity`](../../PhilosophyLean/HegelLogicSystem.lean#L1196)

若生命作为主体须有同自身中介的活动，地球作为直接的有机形态尚无此活动，而活的主体以地球为前提并由此取得材料，那么地球虽是生命活动的前提和材料来源，就这项规定说还不是活物，也有别于这个活的主体。

~~~text
∀(X : 𝒰) (living, selfMediating, immediateShape : X → Prop) (presupposes, drawsMaterialFrom : X → X → Prop) (earth, subject : X) . immediateShape(earth) ⟶ living(subject) ⟶ (∀(x : X) . living(x) ⟶ selfMediating(x)) ⟶ (∀(x : X) . immediateShape(x) ⟶ ¬selfMediating(x)) ⟶ (∀(s : X) . living(s) ⟶ presupposes(s,earth) ∧ drawsMaterialFrom(s,earth)) ⟶ presupposes(subject,earth) ∧ drawsMaterialFrom(subject,earth) ∧ ¬living(earth) ∧ subject ≠ earth
~~~

**范围**　immediateShape 限于第 338 节说的地质有机体。第 342 节还把与主体相对的这些自然力量称为它的刺激。

## 芽和枝作为部分也各是一株植物

[§§343–344，GW 20，348–349 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-343>)

> die Knospe, Zweig

植物形成肢体、维持自身，同时又分出多个个体。原有的整体在这些个体面前更像它们的地基。第 344 节由此把个体的形成和再生产同类的过程合在一起。

### 1062

推论　[`theBudIsAlsoAWholePlant`](../../PhilosophyLean/HegelLogicSystem.lean#L1210)

若植物生长中形成的芽既是它的部分，本身又是整株植物，那么这株植物在长出这样的部分时也就产生了植物个体。

~~~text
∀(P : 𝒰) (plant, developingBud : P → Prop) (partOf, producedByGrowthOf : P → P → Prop) (producesIndividuals : P → Prop) . (∀(b, p : P) . developingBud(b) ⟶ partOf(b,p) ⟶ plant(p) ⟶ plant(b) ∧ producedByGrowthOf(b,p)) ⟶ (∀(b, p : P) . plant(b) ⟶ producedByGrowthOf(b,p) ⟶ producesIndividuals(p)) ⟶ (∀(p : P) . plant(p) ⟶ (∃(b : P) . developingBud(b) ∧ partOf(b,p)) ⟶ (∃(b : P) . partOf(b,p) ∧ plant(b) ∧ producedByGrowthOf(b,p)) ∧ producesIndividuals(p))
~~~

**范围**　芽的两重地位见第 343 节，第 344 节据此把个体的形成同类的过程联系起来。这里的 partOf 正取芽还是原株一部分的情形。

## 感到缺乏时，界限和越出界限同在活物自身

[§§359–360，GW 20，358–361 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-359>)

> Nur ein Lebendiges fühlt Mangel

外部比较也能说出界限。动物感到缺乏时，一面在自身中有否定，一面又有越出这个否定的自身关系。缺乏的内容规定了要消除它的冲动。

### 1119

推论　[`theFeelingOfLack`](../../PhilosophyLean/HegelLogicSystem.lean#L6407)

若感到缺乏就已在自身中同时有界限和越出界限的一面，而在自然中这样统一两面的只有活物，那么能感到缺乏的必是活物。它要消除的正是所感到的那一缺乏。没有生命的东西也就没有这样的缺乏感。

~~~text
∀(X, D : 𝒰) (feelsLack, limitedBy, goesBeyond, drivenToRemove : X → D → Prop) (living : X → Prop) . (∀(x : X) (d : D) . feelsLack(x,d) ⟶ limitedBy(x,d) ∧ goesBeyond(x,d)) ⟶ (∀(x : X) (d : D) . limitedBy(x,d) ⟶ goesBeyond(x,d) ⟶ living(x)) ⟶ (∀(x : X) (d : D) . feelsLack(x,d) ⟶ drivenToRemove(x,d)) ⟶ (∀(x : X) (d : D) . feelsLack(x,d) ⟶ living(x) ∧ goesBeyond(x,d) ∧ drivenToRemove(x,d)) ∧ (∀(x : X) . ¬living(x) ⟶ ¬(∃(d : D) . feelsLack(x,d)))
~~~

**范围**　goesBeyond 指越出界限的一面已在主体自身之中。外部比较能指出界限，还未说到主体感到缺乏。冲动的内容随第 360 节的需要而定。

## 动物的满足限于此时此地，需要重新出现

[§§359–362、366，GW 20，358–362、365–366 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-362>)

> aus der Befriedigung fortdauernd in den Zustand des Bedürfnisses zurück

筑巢使材料取得合目的的外形，实际同化则消耗摄取物原有的质。动物每次只能就此时此地的个别对象满足需要。第 362 节从这种个别性说明需要的再起。

### 1063

推论　[`needReturnsAfterParticularSatisfaction`](../../PhilosophyLean/HegelLogicSystem.lean#L1225)

若动物的满足总限于特定的此时此地，这样的实现与它的概念尚不相称，因而使需要再度出现，那么在每一次这样的满足中都可见其局限，也可说满足后这个动物还要回到需要中。

~~~text
∀(A, S : 𝒰) (satisfaction, hereAndNow, fallsShort : A → S → Prop) (need : A → S → Prop) (after : S → S → Prop) . (∀(a : A) (s : S) . satisfaction(a,s) ⟶ hereAndNow(a,s)) ⟶ (∀(a : A) (s : S) . hereAndNow(a,s) ⟶ fallsShort(a,s)) ⟶ (∀(a : A) (s : S) . satisfaction(a,s) ⟶ fallsShort(a,s) ⟶ (∃(t : S) . after(t,s) ∧ need(a,t))) ⟶ (∀(a : A) (s : S) . satisfaction(a,s) ⟶ fallsShort(a,s) ∧ (∃(t : S) . after(t,s) ∧ need(a,t)))
~~~

**范围**　fallsShort 指个别的实现未能与其概念相称。由此说到需要再起是第 362 节末的推断。第 366 节把动物在这个过程中的自身生产称为自身维持。

## 类在后代中又以一个有限的个体出现

[§§367、369–370，GW 20，366、369–370 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-370>)

> selbst ein unmittelbar Einzelnes

新生命是结合的产物，类因而有了实存。就自然方面看，所得的又是一个直接的个体，同产生它的个体有别，又将发展到同样的差别和可消逝性。

### 1064

推论　[`theGenusInTheOffspring`](../../PhilosophyLean/HegelLogicSystem.lean#L1238)

若后代同产生它的个体属于同一类，自身又是与之有别的直接个体，而这样的自然个体都可消逝，那么类便在另一个可消逝的个体中存在。这个新个体既属同一类，又同样可消逝。

~~~text
∀(I, G : 𝒰) (offspringOf : I → I → Prop) (belongsTo : I → G → Prop) (immediateIndividual, perishable : I → Prop) . (∀(p, c : I) (g : G) . offspringOf(c,p) ⟶ belongsTo(p,g) ⟶ belongsTo(c,g) ∧ c ≠ p ∧ immediateIndividual(c)) ⟶ (∀(c : I) . immediateIndividual(c) ⟶ perishable(c)) ⟶ (∀(p, c : I) (g : G) . belongsTo(p,g) ⟶ offspringOf(c,p) ⟶ (∃(i : I) . i ≠ p ∧ belongsTo(i,g) ∧ perishable(i))) ∧ (∀(p, c : I) (g : G) . belongsTo(p,g) ⟶ offspringOf(c,p) ⟶ belongsTo(c,g) ∧ perishable(c))
~~~

**范围**　offspringOf 只取后代同亲本之一的关系。黑格尔说繁殖这样重现直接个体，陷入坏无限。至于完成生殖使命的个体趋于死亡，他还加了「只要没有更高的规定」这一限定。

## 自然的终点，概念在自己的现实中同自身相合

[§§375–376、381，GW 20，374–375、381–382 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-376>)

> der in ihr nur an sich seiende Begriff

死亡是直接个别性同普遍性之间形式对立消失的抽象一面。第 376 节转而说生命理念中的主体性本是概念。它的现实摆脱了直接性，概念才成为自为的。第 381 节从这一返回来规定精神。

### 1065

推论　[`theConceptForItselfAtTheEndOfNature`](../../PhilosophyLean/HegelLogicSystem.lean#L6425)

就生命理念中的主体性而言，若它的现实摆脱直接性就同自身相合，这种同自身相合使概念成为自为的，而这样以概念为自身现实的就是精神，那么主体性便经此返回而具有精神的规定。

~~~text
∀(S : 𝒰) (subjectivityOfLife, immediacySublated, unityWithItself, conceptForItself, spirit : S → Prop) . (∀(s : S) . subjectivityOfLife(s) ⟶ immediacySublated(s) ⟶ unityWithItself(s)) ⟶ (∀(s : S) . subjectivityOfLife(s) ⟶ unityWithItself(s) ⟶ conceptForItself(s)) ⟶ (∀(s : S) . conceptForItself(s) ⟶ unityWithItself(s) ⟶ spirit(s)) ⟶ (∀(s : S) . subjectivityOfLife(s) ⟶ immediacySublated(s) ⟶ unityWithItself(s) ∧ conceptForItself(s) ∧ spirit(s))
~~~

**范围**　前提的主项是生命理念中作为概念的主体性。第 376 节明说自然者的死只是抽象的一面。第 381 节取精神从自然返回的同一性。

## 感觉中最先出现的内容还要就内容本身判断

[§§380、400、447，GW 20，381、396–398、443–444 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-400>)

> unmittelbarste Weise, in der etwas erscheint

高级的精神内容可以在感觉中呈现。第 400 节把「来源」解释为最初的呈现方式，随后举出恶的感受和坏的心。只诉诸内心，便还没有给出称内容为善的理由。

### 1120

推论　[`theFirstAppearanceOfAContentInFeeling`](../../PhilosophyLean/HegelLogicSystem.lean#L6444)

若感觉是内容最初直接显现的方式，恶的内容也会在感觉中显现，而恶并非善，那么这种最初呈现里就有不善的内容。凡在感觉中呈现就算善的说法因而不能成立。

~~~text
∀(C : 𝒰) (appearsInFeeling, firstAppearance, evil, good : C → Prop) . (∀(c : C) . appearsInFeeling(c) ⟶ firstAppearance(c)) ⟶ (∃(c : C) . appearsInFeeling(c) ∧ evil(c)) ⟶ (∀(c : C) . evil(c) ⟶ ¬good(c)) ⟶ (∃(c : C) . firstAppearance(c) ∧ ¬good(c)) ∧ ¬(∀(c : C) . appearsInFeeling(c) ⟶ good(c))
~~~

**范围**　firstAppearance 取第 400 节解释「来源和起源」的一句。恶的感受是原文所举。内容在感受中成为自己的，同这内容是否为善是两层判断。

## 久已遗忘的表象在病中重新出现

[§§403、453–454，GW 20，401–402、446–448 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-403>)

> in der Krankheit geschehene Reproduktion

有的知识多年未进入意识，病中却再度出现。黑格尔用此例说明表象可以保存在个体之中，一时的再现却未必使他随后仍能支配它。

### 1121

推论　[`forgottenRepresentationsCanReappear`](../../PhilosophyLean/HegelLogicSystem.lean#L6458)

设有久已遗忘的表象在病中再现。在这以前，表象既未呈现于意识，也不能由主体取用。若再现表明它原已保存，就有虽已保存而先前既未意识到又不能取用的表象，保存因而并不足以保证当时能取用。

~~~text
∀(R : 𝒰) (longForgotten, recursInIllness, retained, presentBefore, atDisposalBefore : R → Prop) . (∃(r : R) . longForgotten(r) ∧ recursInIllness(r)) ⟶ (∀(r : R) . longForgotten(r) ⟶ ¬presentBefore(r) ∧ ¬atDisposalBefore(r)) ⟶ (∀(r : R) . recursInIllness(r) ⟶ retained(r)) ⟶ (∃(r : R) . retained(r) ∧ ¬presentBefore(r) ∧ ¬atDisposalBefore(r) ∧ recursInIllness(r)) ∧ ¬(∀(r : R) . retained(r) ⟶ atDisposalBefore(r))
~~~

**范围**　从再现回推保存，依第 403 节对这项经验的解释。此后能否继续取用，原文留下了余地。第 454 节还要区分图像是自己的同自己已能掌握它。

## 习惯使灵魂在已有的规定中还能从事别的活动

[§§409–410，GW 20，414–417 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-410>)

> für die weitere Tätigkeit

灵魂把反复练习的规定化为自己的所有，在其中活动时可以不再专门操心它。第 410 节以习惯了寒冷为例，冷仍能感觉到，反思和别的目的却不再被它缠住。

### 1066

推论　[`habitLeavesRoomForFurtherActivity`](../../PhilosophyLean/HegelLogicSystem.lean#L1257)

若成为习惯的规定已由灵魂掌握而不再占去它的心力，这样的掌握又使它能从事别的活动，那么在习惯中它一方面保有这项规定，另一方面仍对进一步的活动开放。

~~~text
∀(S, D : 𝒰) (habitual, possessed, absorbs, openToFurtherActivity : S → D → Prop) . (∀(s : S) (d : D) . habitual(s,d) ⟶ possessed(s,d) ∧ ¬absorbs(s,d)) ⟶ (∀(s : S) (d : D) . possessed(s,d) ⟶ ¬absorbs(s,d) ⟶ openToFurtherActivity(s,d)) ⟶ (∀(s : S) (d : D) . habitual(s,d) ⟶ possessed(s,d) ∧ openToFurtherActivity(s,d))
~~~

**范围**　absorbs 指反思和活动都被这种感受牵住。附释说仍然感觉得到冷，习惯所带来的自由就在于别的活动可以照常进行。

## 灵魂在自己塑成的身体中得到表现

[§§410–412，GW 20，418–421 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-411>)

> die erste Erscheinung desselben

灵魂在它塑成并据为己有的身体中获得现实的形态，身体因而成为它的记号。姿态、手、口、笑和哭都有人的表现，但这种形态的自然直接性也限制了它所能表现的内容。

### 1067

推论　[`theBodyAsTheSoulsFirstSign`](../../PhilosophyLean/HegelLogicSystem.lean#L1269)

若灵魂塑成并据为己有的身体成为它的记号，同时仍有自然形态的直接性，这样的记号就还有不确定处。若这种不确定性使它不能表现精神作为普遍者的样子，那么身体虽表示灵魂，还不能作那样的表现。

~~~text
∀(B : 𝒰) (appropriatedBody, naturalShape, signOfSoul, indefiniteSign, expressesSpiritAsUniversal : B → Prop) . (∀(b : B) . appropriatedBody(b) ⟶ signOfSoul(b) ∧ naturalShape(b)) ⟶ (∀(b : B) . signOfSoul(b) ⟶ naturalShape(b) ⟶ indefiniteSign(b)) ⟶ (∀(b : B) . indefiniteSign(b) ⟶ ¬expressesSpiritAsUniversal(b)) ⟶ (∀(b : B) . appropriatedBody(b) ⟶ signOfSoul(b) ∧ ¬expressesSpiritAsUniversal(b))
~~~

**范围**　前半取第 411 节正文，限制取附释。附释说到精神的最初显现之后，随即把语言称为更完善的表现。

## 「这里」和「现在」在《全书》中归到直观

[§§418、448–449，GW 20，424–425、444–445 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-418>)

> gehört eigentlich dem Anschauen an

黑格尔在第 418 节回指《精神现象学》。感性意识先把对象当作外在于它的个别者。「这里」与「现在」已经有时空的个别性，须到智能把感觉内容置于时空中才得到说明。

### 1122

推论　[`hereAndNowBelongToIntuition`](../../PhilosophyLean/HegelLogicSystem.lean#L6473)

对象就它对意识的关系说是外在于意识的。若又把同一内容规定为这里和现在，它就有了时空规定，因而还须作为直观的内容来理解。

~~~text
∀(C : 𝒰) (asObjectForConsciousness, externalToConsciousness, inSpaceAndTime, hereAndNow, intuited : C → Prop) . (∀(c : C) . asObjectForConsciousness(c) ⟶ externalToConsciousness(c)) ⟶ (∀(c : C) . hereAndNow(c) ⟶ inSpaceAndTime(c)) ⟶ (∀(c : C) . inSpaceAndTime(c) ⟶ intuited(c)) ⟶ (∀(c : C) . asObjectForConsciousness(c) ⟶ hereAndNow(c) ⟶ externalToConsciousness(c) ∧ intuited(c))
~~~

**范围**　第 418 节把对意识外在这一关系同对象自身的时空规定分开。第 448、449 节说到智能把感觉内容投到时间和空间中，这才展开直观的规定。

## 现象的多样性以单纯的内在区别保存在规律中

[§§420–423，GW 20，425–427 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-422>)

> als inneren einfachen Unterschied

知觉把个别事物和普遍的属性联在一起，两面又各自独立。知性以现象的内在者为对象。多样性在这里被扬弃，又作为不随现象的变换而变的区别被包含着。

### 1068

推论　[`theInnerDifferenceOfTheLaw`](../../PhilosophyLean/HegelLogicSystem.lean#L1282)

若知性所把握的现象有内在的区别，这区别既包含在现象的内在者中又属于规律，并在现象的变换中保持自身，那么变换前后可以指出同一个内在规定，在两处都属于规律。

~~~text
∀(A, D : 𝒰) (variesInto : A → A → Prop) (contains, innerDifference, belongsToLaw : A → D → Prop) . (∀(a : A) . (∃(d : D) . innerDifference(a,d))) ⟶ (∀(a : A) (d : D) . innerDifference(a,d) ⟶ contains(a,d) ∧ belongsToLaw(a,d)) ⟶ (∀(a, b : A) (d : D) . variesInto(a,b) ⟶ innerDifference(a,d) ⟶ innerDifference(b,d)) ⟶ (∀(a, b : A) . variesInto(a,b) ⟶ (∃(d : D) . contains(a,d) ∧ contains(b,d) ∧ belongsToLaw(a,d) ∧ belongsToLaw(b,d)))
~~~

**范围**　A 取知性所把握的现象。contains 指多样性作为单纯区别包含在内在者中。第 423 节再从规律的一个规定就在另一个之中说明其必然性。

## 斗争中的死亡一并取消承认的实存

[§432，GW 20，431 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-432>)

> dem Dasein des Anerkennens

两方都冒生命危险，又都要保存生命，因为生命是自由的实存。一方死亡以抽象的否定取消直接性，也恰好取消了承认赖以存在的条件。

### 1069

推论　[`deathBlocksRecognition`](../../PhilosophyLean/HegelLogicSystem.lean#L1301)

若只有活着的才可作承认者，一方死了便不可能有双方当下的相互承认。

~~~text
∀(X : 𝒰) (alive : X → Prop) (r : X → X → Prop) . (∀(a, b : X) . r(a, b) ⟶ alive(a)) ⟶ (∀(x, y : X) . ¬alive(y) ⟶ ¬Mutual(r, x, y))
~~~

**范围**　互相承认要求双向都有承认行为，死者已不能作其中一方的行为者。

## 单向的承认与对满足需要的共同关切

[§§432–434，GW 20，431–432 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-433>)

> sein Anerkanntsein aber aufgibt

争斗一方把生命放在前面，保有自己的个别自我意识而放弃被承认。另一方接受他的承认。第 434 节回到仆人的生命，连主人的统治也须维持它。

### 1070

推论　[`theOneSidedOutcomeOfTheStruggle`](../../PhilosophyLean/HegelLogicSystem.lean#L1308)

若一方为保存生命而屈服，承认对方却放弃自己被承认，成了对方的仆人，而主人要以仆人为统治的手段就须维持他的生命，那么在承认仍属单向的关系中，主仆双方已须共同关心需要的满足。

~~~text
∀(S : 𝒰) (yieldsTo, recognizes, serves, mustPreserve, commonCare : S → S → Prop) (remainsAlive : S → Prop) . (∀(a, b : S) . yieldsTo(a,b) ⟶ remainsAlive(a) ∧ recognizes(a,b) ∧ ¬recognizes(b,a) ∧ serves(a,b)) ⟶ (∀(a, b : S) . serves(a,b) ⟶ mustPreserve(b,a)) ⟶ (∀(a, b : S) . serves(a,b) ⟶ mustPreserve(b,a) ⟶ commonCare(a,b)) ⟶ (∀(a, b : S) . yieldsTo(a,b) ⟶ remainsAlive(a) ∧ recognizes(a,b) ∧ ¬recognizes(b,a) ∧ mustPreserve(b,a) ∧ commonCare(a,b))
~~~

**范围**　不相互承认取第 433 节开头所说的不平等。第 434 节从维持仆人的生命说到双方对满足需要的共同关切。后两项前提写这一步。

## 从保存和加工对象到持久的手段与将来的照料

[§§434–435，GW 20，431–432 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-434>)

> ein dauerndes Mittel

仆人的生命也得维持，满足需要便成为共同的关切。对象须取得、保存、加工，才能作为持久手段供将来之用。第 435 节再就服役的一方说劳动怎样克服欲望的直接性。

### 1071

推论　[`durableMeansAndWorkInService`](../../PhilosophyLean/HegelLogicSystem.lean#L6485)

若服役关系带来满足需要的共同关切，从而使仆人加工并保存对象，而这样的对象可作持久的手段，那么就能在同一个对象上看到加工、保存和持久使用。若服役中的劳动还使劳动者克服欲望的直接性，仆人自己也经历这种改变。

~~~text
∀(S, O : 𝒰) (serves, commonCare : S → S → Prop) (worksOn, preserves, lastingMeansFor : S → O → Prop) (overcomesImmediateDesire : S → Prop) . (∀(s, m : S) . serves(s,m) ⟶ commonCare(s,m)) ⟶ (∀(s, m : S) . commonCare(s,m) ⟶ (∃(o : O) . worksOn(s,o) ∧ preserves(s,o))) ⟶ (∀(s : S) (o : O) . worksOn(s,o) ⟶ preserves(s,o) ⟶ lastingMeansFor(s,o)) ⟶ (∀(s, m : S) (o : O) . serves(s,m) ⟶ worksOn(s,o) ⟶ overcomesImmediateDesire(s)) ⟶ (∀(s, m : S) . serves(s,m) ⟶ (∃(o : O) . worksOn(s,o) ∧ preserves(s,o) ∧ lastingMeansFor(s,o)) ∧ overcomesImmediateDesire(s))
~~~

**范围**　关于持久手段的前提来自第 434 节，关于劳动者的前提另取第 435 节。后者还把这种外化同对主人的畏惧联系起来，说到智慧的开端。

## 在自由的另一个自我中知道自己受到承认

[§§436、515，GW 20，432–433、495 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-436>)

> im freien anderen sich anerkannt weiß

普遍自我意识是在另一个自我中对自己的肯定的知道。我知道自己为对方承认，要以自己承认对方、知道对方是自由的为条件。第 515 节谈信任时把这样的相互知道放入共同生活。

### 1123

推论　[`knowingOneselfRecognizedInAFreeOther`](../../PhilosophyLean/HegelLogicSystem.lean#L6500)

若知道自己为对方承认包含确实得到承认，而按第 436 节这种知道还以自己承认对方、知道对方自由为条件，那么能这样知道自己时就已有双方的承认。若自己并不承认对方，也就还没有这种知道。

~~~text
∀(S : 𝒰) (knowsRecognition, recognizes, knowsFree : S → S → Prop) . (∀(x, y : S) . knowsRecognition(x,y) ⟶ recognizes(y,x)) ⟶ (∀(x, y : S) . knowsRecognition(x,y) ⟶ recognizes(x,y) ∧ knowsFree(x,y)) ⟶ (∀(x, y : S) . knowsRecognition(x,y) ⟶ recognizes(x,y) ∧ recognizes(y,x) ∧ knowsFree(x,y)) ∧ (∀(x, y : S) . ¬recognizes(x,y) ⟶ ¬knowsRecognition(x,y))
~~~

**范围**　knowsRecognition 的第一项指知道自己受到承认的那一方。第一前提把「知道」按所知属实来读，第二前提才是本节在相互性上加的限定。

## 再认把眼前的直观接回保存在内的形象

[§§451–455，GW 20，445–449 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-454>)

> als das bereits Ihrige erkennt

智能把直观收回自己的时间和空间，形象便脱开原先的地点、时间和直接联系。再认时，一项现前的直观有了同形象相同的内容，智能认出眼前的东西原来已经是自己的。

### 1072

推论　[`theImageAndTheReturnedIntuition`](../../PhilosophyLean/HegelLogicSystem.lean#L1323)

若把一项现前的直观归到所存的同一内容的形象之下，智能便认出这直观原已是自己的，内在形象也在这直观中得到印证。若形象由此归智能支配，能受支配的形象又可由内部再现，那么与这次再认相连的还有再现形象的能力。

~~~text
∀(I, V, C : 𝒰) (image : I → C → Prop) (intuits : V → C → Prop) (retained, atDisposal, reproducible : I → Prop) (subsumed, recognizes, confirms : V → I → Prop) . (∀(i : I) (v : V) (c : C) . retained(i) ⟶ image(i,c) ⟶ intuits(v,c) ⟶ subsumed(v,i) ⟶ recognizes(v,i) ∧ confirms(v,i)) ⟶ (∀(i : I) (v : V) . retained(i) ⟶ confirms(v,i) ⟶ atDisposal(i)) ⟶ (∀(i : I) . atDisposal(i) ⟶ reproducible(i)) ⟶ (∀(i : I) . retained(i) ⟶ (∃(c : C) (v : V) . image(i,c) ∧ intuits(v,c) ∧ subsumed(v,i)) ⟶ (∃(v : V) (c : C) . recognizes(v,i) ∧ confirms(v,i) ∧ image(i,c) ∧ intuits(v,c)) ∧ atDisposal(i) ∧ reproducible(i))
~~~

**范围**　第 454 节区分 Eigentum 和 Besitz，形象本来就在智能中，到这里才可供它取用。相同的内容、归摄直观的活动各列为条件。第 455 节以这种支配为再现想象力的起点。

## 用种属规定为名称，种属看法的改变也会改动名称

[§§458–459，GW 20，451–452、455–457 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-459>)

> ändert sich die Benennung

附释讨论莱布尼茨所希望的普遍文字。黑格尔举化学和矿物学中的名称为例。把名称作成一种定义，借它写出种属或特性，分类的改变也就牵动命名。

### 1124

概念与条件　[`changingClassificationsAndChemicalNames`](../../PhilosophyLean/HegelLogicSystem.lean#L6516)

若名称是按种属规定组成并要把这规定说出来的，一个这样的名称又只表达一个固定的定义内容，那么同一对象的种属规定改变，照此形成的名称也得跟着改变。

~~~text
∀(O, D, N : 𝒰) (accordingTo : O → D → N → Prop) (expresses : N → D → Prop) . (∀(x : O) (d : D) (n : N) . accordingTo(x,d,n) ⟶ expresses(n,d)) ⟶ (∀(n : N) (d, e : D) . expresses(n,d) ⟶ expresses(n,e) ⟶ d = e) ⟶ (∀(x : O) (d, e : D) (n, m : N) . accordingTo(x,d,n) ⟶ accordingTo(x,e,m) ⟶ d ≠ e ⟶ n ≠ m)
~~~

**范围**　固定定义内容是这种命名要求附带的条件。黑格尔举化学、矿物学的名称说明，要以图形固定思想规定，思想本身的进展便会影响这种文字。

## 字母文字以声音为记号，熟读时可以不再想着声音

[§459，GW 20，455–458 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-459>)

> Zeichen der Zeichen

字母文字标出有声词的成分，声音本身又是记号。经由这种书写而学会阅读，熟练以后，读者不必在意识中再走一遍经由声音到表象的路。

### 1125

推论　[`signsOfSignsAndFluentReading`](../../PhilosophyLean/HegelLogicSystem.lean#L6528)

若字母文字中的词标出声音，而这个声音本身又表示一个内容，那么对熟练读者而言，只要阅读已经无须有意识地经过发音，就有以声音作中介的记号关系仍在、意识中却不必呈现这项中介的情形。

~~~text
∀(W, S, M : 𝒰) (writtenWord : W → Prop) (marksSound : W → S → Prop) (soundSignifies : S → M → Prop) (fluent, needsConsciousSound : W → Prop) . (∀(w : W) . writtenWord(w) ⟶ (∃(s : S) . marksSound(w,s) ∧ (∃(m : M) . soundSignifies(s,m)))) ⟶ (∀(w : W) . fluent(w) ⟶ ¬needsConsciousSound(w)) ⟶ (∀(w : W) . writtenWord(w) ⟶ fluent(w) ⟶ (∃(s : S) (m : M) . marksSound(w,s) ∧ soundSignifies(s,m)) ∧ ¬needsConsciousSound(w))
~~~

**范围**　第 459 节附释先从文字所标的是什么解释「记号的记号」，末尾再说习惯对此的改变。needsConsciousSound 只指意识中须有声音的中介。

## 懂得「狮子」这个名称时无须眼前有狮子或它的图像

[§§460–464，GW 20，459–463 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-462>)

> Bei dem Namen Löwe

名称把智能自己产生的直观同意义结合起来。记忆使这个一度短暂的结合持久，能再现的记忆便在名称中有事情，也能由事情想起名称。黑格尔以「狮子」为例。

### 1073

推论　[`theNameAsAnImagelessRepresentation`](../../PhilosophyLean/HegelLogicSystem.lean#L1340)

若记忆把名称和意义的结合保存为持久的联系，再现的记忆凭这种联系能从名称知道事情，也能由事情想起名称，而理解一个名称无须唤起形象，那么在这个已掌握的联系中，两个方向都通，而且图像并非必要。

~~~text
∀(N, C : 𝒰) (retains, lastingConnection, knowsContentByName : N → C → Prop) (recallsName : C → N → Prop) (requiresImage : N → C → Prop) . (∀(n : N) (c : C) . retains(n,c) ⟶ lastingConnection(n,c)) ⟶ (∀(n : N) (c : C) . lastingConnection(n,c) ⟶ knowsContentByName(n,c) ∧ recallsName(c,n)) ⟶ (∀(n : N) (c : C) . knowsContentByName(n,c) ⟶ ¬requiresImage(n,c)) ⟶ (∀(n : N) (c : C) . retains(n,c) ⟶ knowsContentByName(n,c) ∧ recallsName(c,n) ∧ ¬requiresImage(n,c))
~~~

**范围**　本例取已经懂得的名称「狮子」。量化按每一个已经学得的名称与意义的结合来取，容许一个名称在不同联系中有不同的意义。

## 意志自己造成内在规定和定在的相合

[§§472–473、475，GW 20，469–470、472–473 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-473>)

> durch ihn gesetzt sein

需要恰好遇到与之相合的对象，还只是一种现成的符合。说到意志的自我规定，这项相合要由它自己造成。第 475 节把从主观内容到客观性的这一活动说成满足冲动的活动。

### 1074

推论　[`willingTheAgreementOfPurposeAndExistence`](../../PhilosophyLean/HegelLogicSystem.lean#L1354)

若意志作为自我规定得到满足，须由它自己造成内在规定和定在的相合，那么这种满足中既有相合，又不能只说偶然遇上。单就现成找到的符合说，还没有这种意志的满足。

~~~text
∀(W, E : 𝒰) (satisfiedAsWill, merelyFound, broughtAbout, inAgreement : W → E → Prop) . (∀(w : W) (e : E) . satisfiedAsWill(w,e) ⟶ broughtAbout(w,e)) ⟶ (∀(w : W) (e : E) . broughtAbout(w,e) ⟶ inAgreement(w,e)) ⟶ (∀(w : W) (e : E) . merelyFound(w,e) ⟶ ¬broughtAbout(w,e)) ⟶ (∀(w : W) (e : E) . satisfiedAsWill(w,e) ⟶ inAgreement(w,e) ∧ ¬merelyFound(w,e)) ∧ (∀(w : W) (e : E) . merelyFound(w,e) ⟶ ¬satisfiedAsWill(w,e))
~~~

**范围**　merelyFound 取一项符合已经在那里，意志自己不曾使之成立。它可以适合需要。第 473 节所加的要求针对意志的自我规定。

## 幸福的普遍满足仍从特定冲动中取得内容

[§§476–480，GW 20，473–475 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-479>)

> den affirmativen Inhalt allein in den Trieben

反思把许多冲动的满足归到幸福这个普遍目的上，为此可以使一个冲动限制另一个。可是要说幸福究竟在于什么，肯定的内容仍须从冲动中来，主观感受和喜好便有决定作用。

### 1127

推论　[`theContentOfHappinessInTheDrives`](../../PhilosophyLean/HegelLogicSystem.lean#L6558)

若幸福的肯定内容只能由冲动提供，哪一项满足算作幸福又取决于主观感受的取舍，那么凡具体说出幸福在于什么，都可指出有关的一项冲动，它的满足被这样选取，给幸福提供了内容。

~~~text
∀(W, D, C : 𝒰) (countsAsHappiness : W → C → Prop) (driveOf : D → W → Prop) (supplies : D → C → Prop) (selectedByFeeling : W → D → Prop) . (∀(w : W) (c : C) . countsAsHappiness(w,c) ⟶ (∃(d : D) . driveOf(d,w) ∧ supplies(d,c))) ⟶ (∀(w : W) (c : C) (d : D) . countsAsHappiness(w,c) ⟶ driveOf(d,w) ⟶ supplies(d,c) ⟶ selectedByFeeling(w,d)) ⟶ (∀(w : W) (c : C) . countsAsHappiness(w,c) ⟶ (∃(d : D) . driveOf(d,w) ∧ selectedByFeeling(w,d) ∧ supplies(d,c)))
~~~

**范围**　selectedByFeeling 取第 479 节末说的主观感受与喜好。第 480 节正把这样的普遍性称作表象中的、还只是应当有的普遍性。

## 意志知道自己的概念，才以自由本身为目的

[§§468、480–484，GW 20，465、475–476、478–479 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-481>)

> diesen seinen Begriff weiß

智能知道自己是内容的规定者，就成为意志。到了自由精神，意志须思维自己，知道自由是自己的概念，才能以它为对象和目的。这个目的要求把自由落实在外部世界。

### 1075

推论　[`freedomAsTheWillsOwnKnownEnd`](../../PhilosophyLean/HegelLogicSystem.lean#L1370)

若意志以自由本身为目的就须知道自己的概念，这种知道使它有理论精神的一面，意欲自由又是实践活动，要在客观世界实现自由，那么意志以自由为目的时就兼有理论与实践两面，并指向自由的客观实现。

~~~text
∀(W : 𝒰) (freedomAsEnd, knowsFreedom, theoretical, practical, aimsAtObjectiveWorld : W → Prop) . (∀(w : W) . freedomAsEnd(w) ⟶ knowsFreedom(w)) ⟶ (∀(w : W) . knowsFreedom(w) ⟶ theoretical(w)) ⟶ (∀(w : W) . freedomAsEnd(w) ⟶ practical(w)) ⟶ (∀(w : W) . practical(w) ⟶ freedomAsEnd(w) ⟶ aimsAtObjectiveWorld(w)) ⟶ (∀(w : W) . freedomAsEnd(w) ⟶ theoretical(w) ∧ practical(w) ∧ aimsAtObjectiveWorld(w))
~~~

**范围**　末项前提取第 483、484 节所说的目的活动。aimsAtObjectiveWorld 只说它所要实现的东西，接下去还须展开客观精神的各项规定。

## 自由意志的同一内容成为主体的义务

[§486，GW 20，479–481 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-486>)

> derselbe Inhalt ist es

法指自由的各个规定取得定在。就个别意志应当实现的普遍内容说，这些规定又是它的义务。说明从这里得出，无权利者亦无义务，反过来也一样。

### 1076

推论　[`oneContentAsRightAndDuty`](../../PhilosophyLean/HegelLogicSystem.lean#L1383)

以主体和自由意志的内容为准，凡这种内容取得定在便是权利，就主体应实现它而言便是义务。若二者都按这种内容来定，则同一主体在同一内容上有权利也就有义务，反过来也成立。无权利与无义务亦相应。

~~~text
∀(P, C : 𝒰) (right, duty, freedomIn : P → C → Prop) . (∀(p : P) (c : C) . right(p,c) ↔ freedomIn(p,c)) ⟶ (∀(p : P) (c : C) . duty(p,c) ↔ freedomIn(p,c)) ⟶ (∀(p : P) . (∀(c : C) . right(p,c) ↔ duty(p,c)) ∧ (¬(∃(c : C) . right(p,c)) ↔ ¬(∃(c : C) . duty(p,c))))
~~~

**范围**　freedomIn 指自由在这一主体身上的实体性内容。权利的享用经由何种活动才回到尽义务者身上，还要看说明所举家庭与国家的例子。

**相关校读证明**　[Enz.theRightToAnEducation](../companion/Enz.md#s11)

## 财产中的人格和他人尊重财产的义务

[§§486、489，GW 20，479–482 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-486>)

> zur Pflicht des anderen, mein Recht zu respektieren

说明先说把物作为财产占有即作为人格而存在是自己的义务。把这项规定放到同另一人格的关系中，才出现他人须尊重我权利的义务。

### 1128

推论　[`theOwnersDutyAndRespectByOthers`](../../PhilosophyLean/HegelLogicSystem.lean#L6575)

若所有者有把物作为人格的财产来占有的义务，这项规定在同别人的关系中又成为他人须尊重该权利的义务，那么对同一物既可说出所有者自身的义务，也可说出相关他人对所有者的义务。

~~~text
∀(P, X : 𝒰) (owns, dutyAsPerson : P → X → Prop) (other : P → P → Prop) (mustRespect : P → P → X → Prop) . (∀(p : P) (x : X) . owns(p,x) ⟶ dutyAsPerson(p,x)) ⟶ (∀(p, q : P) (x : X) . dutyAsPerson(p,x) ⟶ other(q,p) ⟶ mustRespect(q,p,x)) ⟶ (∀(p : P) (x : X) . owns(p,x) ⟶ dutyAsPerson(p,x) ∧ (∀(q : P) . other(q,p) ⟶ mustRespect(q,p,x)))
~~~

**范围**　dutyAsPerson 指作为人格而占有。选择把意志置于哪件物中仍有偶然性。

## 让与者撤回意志，受让者把自己的意志置于物中

[§§489–492，GW 20，482–483 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-492>)

> kann nur ich selbst ihn herausziehen

占有物所以是我的财产，在于我把人格意志置于物中。第 492 节依这项规定分别说明财产从我转出、归另一人所有各须哪一方的意志。

### 1077

推论　[`twoWillsInTheTransferOfProperty`](../../PhilosophyLean/HegelLogicSystem.lean#L1397)

若经契约转让财产须由原主从物中撤回意志，并由受让者把物纳入自己的意志，这两件事各须本人的意愿，那么每次转让都须原主愿意让出、受让者愿意取得同一物。

~~~text
∀(P, X : 𝒰) (transfer : P → P → X → Prop) (withdraws, takesIn, willsRelease, willsAcquisition : P → X → Prop) . (∀(p, q : P) (x : X) . transfer(p,q,x) ⟶ withdraws(p,x) ∧ takesIn(q,x)) ⟶ (∀(p : P) (x : X) . withdraws(p,x) ⟶ willsRelease(p,x)) ⟶ (∀(q : P) (x : X) . takesIn(q,x) ⟶ willsAcquisition(q,x)) ⟶ (∀(p, q : P) (x : X) . transfer(p,q,x) ⟶ willsRelease(p,x) ∧ willsAcquisition(q,x))
~~~

**范围**　transfer 限于这里的契约转让。前两步取人格意志同物的关系，结论只列转让所需的双方意愿。

## 把履行当作契约生效的根据会不断前推

[§493，GW 20，483–484 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-493>)

> einen unendlichen Regreß

第 493 节把履行放在约定之后，并指出若契约要凭甲或乙的履行才有效，就会遇到无穷倒退。这里把倒退所需的两个先行条件分开。

### 1078

推论　[`theRegressOfPerformanceAsGround`](../../PhilosophyLean/HegelLogicSystem.lean#L1410)

把作为根据的在先关系看作可以传递，且没有一项能先于自身。若履约须先有契约的效力，契约生效反过来又须先有履行，那么每一项履行都以另一项在先的履行为条件，没有第一项履行。

~~~text
∀(E : 𝒰) (before : E → E → Prop) (valid, performance : E → Prop) . (∀(a : E) . ¬before(a,a)) ⟶ (∀(a, b, c : E) . before(a,b) ⟶ before(b,c) ⟶ before(a,c)) ⟶ (∀(e : E) . performance(e) ⟶ (∃(v : E) . before(v,e) ∧ valid(v))) ⟶ (∀(v : E) . valid(v) ⟶ (∃(e : E) . before(e,v) ∧ performance(e))) ⟶ (∀(e : E) . performance(e) ⟶ (∃(x : E) . performance(x) ∧ before(x,e) ∧ x ≠ e)) ∧ ¬(∃(e : E) . performance(e) ∧ (∀(x : E) . performance(x) ⟶ ¬before(x,e)))
~~~

**范围**　履约以有效的契约为前提，取自「履约」的含义。最后一项假定是黑格尔据此排除的说法。原文还提到物、劳动和时间的无穷分割。

## 在订约中，说出的话已经是行动

[§§462、492–494，GW 20，459–461、483–484 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-493>)

> das Wort ist in diesem Tat und Sache

约定表达的是把物让出和接受的意志。黑格尔援引第 462 节论词语的段落，把约定称为完整的表达。这里考察的意志只关乎外物，内心是否诚实留到道德问题中去。

### 1126

推论　[`theWordAsDeedInStipulation`](../../PhilosophyLean/HegelLogicSystem.lean#L6541)

若约定已包含一方实际放弃和另一方接受财产，约定中的话就完备地表达了合致的意志。若这样的表达本身就是行为，足以使契约有效，便可指出订约时说出的话既是意志的表达，也是使契约生效的行为。履行由此成为应尽之事。

~~~text
∀(C, W : 𝒰) (stipulated, givesUp, receives, binding, performanceOwed : C → Prop) (expressionOf, complete, countsAsDeed : W → C → Prop) . (∀(c : C) . stipulated(c) ⟶ givesUp(c) ∧ receives(c) ∧ (∃(w : W) . expressionOf(w,c))) ⟶ (∀(w : W) (c : C) . expressionOf(w,c) ⟶ givesUp(c) ⟶ receives(c) ⟶ complete(w,c)) ⟶ (∀(w : W) (c : C) . complete(w,c) ⟶ countsAsDeed(w,c)) ⟶ (∀(w : W) (c : C) . countsAsDeed(w,c) ⟶ binding(c)) ⟶ (∀(c : C) . binding(c) ⟶ performanceOwed(c)) ⟶ (∀(c : C) . stipulated(c) ⟶ (∃(w : W) . expressionOf(w,c) ∧ complete(w,c) ∧ countsAsDeed(w,c)) ∧ binding(c) ∧ performanceOwed(c))
~~~

**范围**　第 493 节回指第 462 节表象领域中的词。这里的意志只涉及外物。第 494 节把履行放在约定的实体性内容之后，当作它的后果。

## 欺诈所保留的形式承认

[§§497–499，GW 20，485–486 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-498>)

> beibehaltene formelle Beziehung mit Weglassung des Gehaltes

无意的不法还承认法本身，争执落在把这件物归入哪一方的权利。欺诈有意只尊重法的外观，犯罪则把法连同这种承认一并否定。

### 1079

推论　[`appearanceAndContentInFraud`](../../PhilosophyLean/HegelLogicSystem.lean#L1433)

若有意以法的外观反对法本身是保留形式承认而侵犯法的内容，无意的不法仍肯定法本身，第 499 节的犯罪连外在承认也一并否定，那么欺诈保留承认的形式、损害其内容，因而同前后两种不法各有一处不同。

~~~text
∀(A : 𝒰) (willsSemblance, acknowledgesForm, respectsContent, innocentWrong, crime : A → Prop) . (∀(a : A) . willsSemblance(a) ⟶ acknowledgesForm(a) ∧ ¬respectsContent(a)) ⟶ (∀(a : A) . innocentWrong(a) ⟶ respectsContent(a)) ⟶ (∀(a : A) . crime(a) ⟶ ¬acknowledgesForm(a)) ⟶ (∀(a : A) . willsSemblance(a) ⟶ acknowledgesForm(a) ∧ ¬respectsContent(a) ∧ ¬innocentWrong(a) ∧ ¬crime(a))
~~~

**范围**　respectsContent 指肯定法本身，仍可对法的具体适用有争执。crime 按第 499 节的限定使用。

## 报复成为新的侵害，法庭把报复转成刑罚

[§§500–501、531，GW 20，486–487、504–505 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-500>)

> zugleich nur neue Verletzung

报复从切身利害出发，使侵害有了再发生的根据。第 500 节说无利害的第三个判断止住这种进展。到第 531 节，法庭以法本身为利害。

### 1129

推论　[`revengeAsARenewedInjury`](../../PhilosophyLean/HegelLogicSystem.lean#L6587)

若报复出于私人利害，以这种利害回击侵害又构成侵害，而由法庭依照法本身作出的回应排除私人利害、施以刑罚，那么报复本身会构成新侵害，合乎这里所说第三个判断的刑罚则不属报复。

~~~text
∀(E : 𝒰) (replyTo : E → E → Prop) (privateInterest, injury, revenge, judicial, punishment : E → Prop) . (∀(e : E) . revenge(e) ⟶ privateInterest(e)) ⟶ (∀(e, x : E) . injury(x) ⟶ replyTo(e,x) ⟶ privateInterest(e) ⟶ injury(e)) ⟶ (∀(e : E) . judicial(e) ⟶ ¬privateInterest(e) ∧ punishment(e)) ⟶ (∀(e, x : E) . injury(x) ⟶ replyTo(e,x) ⟶ (revenge(e) ⟶ injury(e)) ∧ (judicial(e) ⟶ punishment(e) ∧ ¬revenge(e)))
~~~

**范围**　judicial 限于本段所说无私人利害的第三个判断。这里指出使侵害能够再起的根据，并未假定受害方一定再次还击。

## 行为的后果与行动者承作己有的内容

[§§503–505，GW 20，488–491 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-504>)

> was in seinem Wissen und Willen lag

外部事态有其独立性，会使行动产生不同于预想的改变。第 504 节把所引起的变化称为 Tat，主体就其中原先知道而且愿意的部分承认是自己的 Handlung。

### 1080

推论　[`theDeedAndWhatTheAgentAcknowledges`](../../PhilosophyLean/HegelLogicSystem.lean#L1445)

凡主体引起的改变都属于其所做的事。若主体承认是自己的行动须原已知道而且愿意，所引起的变化只要有一项原先不知或不愿，就有这一项属于其所做的事，却不在这样承认的范围内。

~~~text
∀(E : 𝒰) (broughtAbout, deed, acknowledged, known, willed : E → Prop) . (∀(e : E) . broughtAbout(e) ⟶ deed(e)) ⟶ (∀(e : E) . acknowledged(e) ⟶ known(e) ∧ willed(e)) ⟶ (∀(e : E) . broughtAbout(e) ⟶ (¬known(e) ∨ ¬willed(e)) ⟶ deed(e) ∧ ¬acknowledged(e))
~~~

**范围**　known 和 willed 随第 504 节的 Vorsatz，指向直接的事态。第 505 节谈 Absicht 时另须考虑整个行动的实质规定。

## 冲突中的决断排除了另一些义务的绝对效力

[§508，GW 20，492 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-508>)

> mit Aufheben dieses absoluten Geltens

诸项义务都因是善而要求绝对有效。主体把一部分结合起来作出决断时，正要排除另一些。原文把这种排除写进决断自身。

### 1081

推论　[`dutyExcludedInAResolution`](../../PhilosophyLean/HegelLogicSystem.lean#L1456)

若一项义务绝对有效意味着有关的每次决断都得把它纳入，而在这场冲突中每次决断又都排除了某项义务，那么对每次决断都可指出一项被它排除、因而失去这种绝对效力的义务。

~~~text
∀(D, A : 𝒰) (duty : D → Prop) (resolution : A → Prop) (takesUp : A → D → Prop) (absolute : D → Prop) . (∀(d : D) (a : A) . absolute(d) ⟶ resolution(a) ⟶ takesUp(a,d)) ⟶ (∀(a : A) . resolution(a) ⟶ (∃(d : D) . duty(d) ∧ ¬takesUp(a,d))) ⟶ (∀(a : A) . resolution(a) ⟶ (∃(d : D) . duty(d) ∧ ¬takesUp(a,d) ∧ ¬absolute(d)))
~~~

**范围**　绝对效力按冲突中的每次决断都要顾及该义务来解释。原文在道德这一环节还把如何组合和舍弃的决定留给主体。

## 个人为自己的活动进入普遍的产品

[§§514–515，GW 20，495 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-515>)

> ein Übergehen in ein allgemeines Produkt

个人就在伦理整体的联系中维持自己的生活。他为自己而做的事又汇入普遍产品。第 515 节紧接着从个人知道这种联系说到彼此信任。

### 1082

推论　[`provisionForOneselfAndTheCommonProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L6614)

若个人为自己而进行的活动以他所属的伦理整体为条件，并且在这种联系中汇入整体的普遍产品，那么对每项这样的活动都可以指出同一个整体，个人属于它，活动受它制约，又对它有所贡献。

~~~text
∀(P, W, A : 𝒰) (activityForSelf : P → A → Prop) (presupposes, contributesTo : A → W → Prop) (member : P → W → Prop) . (∀(p : P) (a : A) . activityForSelf(p,a) ⟶ (∃(w : W) . member(p,w) ∧ presupposes(a,w))) ⟶ (∀(p : P) (a : A) (w : W) . activityForSelf(p,a) ⟶ member(p,w) ⟶ presupposes(a,w) ⟶ contributesTo(a,w)) ⟶ (∀(p : P) (a : A) . activityForSelf(p,a) ⟶ (∃(w : W) . member(p,w) ∧ presupposes(a,w) ∧ contributesTo(a,w)))
~~~

**范围**　汇入普遍产品是第 515 节给的实质前提。式中以同一活动和同一整体联结条件和结果。

## 伦理实体的特殊关系给个人的义务以内容

[§§514–517，GW 20，495–496 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-516>)

> Die Beziehungen des Einzelnen in den Verhältnissen

第 516 节把义务放在个人所处的关系里，随后列举对伦理整体的信任、为它自觉出力和牺牲的能力。第 517 节再区分家庭、市民社会和国家。

### 1130

推论　[`dutiesWithinEthicalRelations`](../../PhilosophyLean/HegelLogicSystem.lean#L6602)

若个人的义务由他身处的伦理关系规定，而有第 514 节所说伦理心志的人把义务当作自己的事来做，那么凡他所处关系对他有的一项要求，就既是他的义务，也是他当作己事去做的事。

~~~text
∀(P, R, D : 𝒰) (standsIn : P → R → Prop) (callsFor : R → D → Prop) (duty, doesAsOwn : P → D → Prop) (ethicalDisposition : P → Prop) . (∀(p : P) (d : D) . duty(p,d) ↔ (∃(r : R) . standsIn(p,r) ∧ callsFor(r,d))) ⟶ (∀(p : P) (d : D) . ethicalDisposition(p) ⟶ duty(p,d) ⟶ doesAsOwn(p,d)) ⟶ (∀(p : P) (r : R) (d : D) . ethicalDisposition(p) ⟶ standsIn(p,r) ⟶ callsFor(r,d) ⟶ duty(p,d) ∧ doesAsOwn(p,d))
~~~

**范围**　standsIn 容许一人处在多种关系中。callsFor 专指第 516 节所说实体性关系提出的要求。

## 子女的第二次出生及其脱离原家庭

[§§521–522，GW 20，497–498 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-522>)

> Durch diese Selbständigkeit treten die Kinder aus

第 521 节称教养为精神上的第二次出生。子女成为独立的人格，也就离开原先家庭的具体生活。他们自身又有建立新家庭的规定。

### 1083

推论　[`educationAndLeavingTheFamily`](../../PhilosophyLean/HegelLogicSystem.lean#L1467)

若在原家庭中达到教养的目的使子女成为独立人格，独立便使他们脱离原家庭中作为子女的生活，并由此有了自己建立家庭的规定，那么这种教养完成时，既有脱离旧家庭的一面，也有指向新家庭的一面。

~~~text
∀(P, F : 𝒰) (raisedToIndependence, leaves : P → F → Prop) (independent, calledToFoundAFamily : P → Prop) . (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ independent(p)) ⟶ (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ independent(p) ⟶ leaves(p,f)) ⟶ (∀(p : P) (f : F) . independent(p) ⟶ leaves(p,f) ⟶ calledToFoundAFamily(p)) ⟶ (∀(p : P) (f : F) . raisedToIndependence(p,f) ⟶ leaves(p,f) ∧ calledToFoundAFamily(p))
~~~

**范围**　raisedToIndependence 取已经达到目的的教养。calledToFoundAFamily 只说黑格尔赋予独立人格的规定，未说当事人后来实际成家。

## 从普遍财富中取得满足需要的手段

[§§524、533，GW 20，498–499、506 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-524>)

> durch die immer sich erneuernde Hervorbringung austauschbarer Mittel

所需的物品已经是财产。取得它既要经过所有者的意志，又靠自己的劳动提供可交换的手段。这就给第 533 节所说个人取得生计的能力附加了条件。

### 1131

推论　[`acquiringTheMeansOfSatisfaction`](../../PhilosophyLean/HegelLogicSystem.lean#L6627)

若靠交换取得所需物品须有所有者同意，又须自己有可换取此物的手段，这手段来自本人的劳动，那么在同一次取得中可以同时指出同意让与的所有者和由取得者生产、用作交换的物品。

~~~text
∀(P, G : 𝒰) (acquires, owns, consentsToTransfer, produces, exchangeableFor : P → G → Prop) (offeredFor : G → G → Prop) . (∀(p : P) (x : G) . acquires(p,x) ⟶ (∃(q : P) . owns(q,x) ∧ consentsToTransfer(q,x))) ⟶ (∀(p : P) (x : G) . acquires(p,x) ⟶ exchangeableFor(p,x)) ⟶ (∀(p : P) (x : G) . exchangeableFor(p,x) ⟶ (∃(y : G) . produces(p,y) ∧ offeredFor(y,x))) ⟶ (∀(p : P) (x : G) . acquires(p,x) ⟶ (∃(q : P) (y : G) . owns(q,x) ∧ consentsToTransfer(q,x) ∧ produces(p,y) ∧ offeredFor(y,x)))
~~~

**范围**　acquires 只取第 524 节所说通过交换取得物品的情形。以一项劳动产品表示不断更新的交换手段。

## 劳动的单一化同时生产熟练和依赖

[§§525–526，GW 20，499 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-526>)

> zur Beschränkung auf eine Geschicklichkeit

知性把需要和满足它们的手段越分越细，劳动也随之专门化。第 526 节从劳动的单调说到产量增加，又从技能受限说到更深的社会依赖和机器代劳的可能。

### 1084

推论　[`theNarrowingOfSkillInDividedLabour`](../../PhilosophyLean/HegelLogicSystem.lean#L1480)

若抽象化的劳动趋于单调，也限制在一种技能上，单调使产量增加，单一技能加深社会依赖并趋于机械化，机械化使机器可能代劳，那么这种劳动同时带来产量增加、依赖加深和机器代劳的可能。

~~~text
∀(A : 𝒰) (abstractLabour, uniform, singleSkill, higherOutput, dependence, mechanical, replaceable : A → Prop) . (∀(a : A) . abstractLabour(a) ⟶ uniform(a) ∧ singleSkill(a)) ⟶ (∀(a : A) . uniform(a) ⟶ higherOutput(a)) ⟶ (∀(a : A) . singleSkill(a) ⟶ dependence(a) ∧ mechanical(a)) ⟶ (∀(a : A) . mechanical(a) ⟶ replaceable(a)) ⟶ (∀(a : A) . abstractLabour(a) ⟶ higherOutput(a) ∧ dependence(a) ∧ replaceable(a))
~~~

**范围**　这些因果联系按第 525、526 节对当时分工的说明列作前提。replaceable 指技能的机械性已使替代成为可能。

## 刑期可以一再细分，立法仍须决断

[§529，GW 20，501–503 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-529>)

> und doch ist das Höhere, daß entschieden wird

原刊第 523 页列三年、十塔勒，又把年数细分为二年半、二年又四分之三、二年又五分之四等。知性还能不断发明更细的区别，法律却须取得确定的形式。

### 1132

概念与条件　[`furtherSubdivisionOfTheTerm`](../../PhilosophyLean/HegelLogicSystem.lean#L6642)

把年数写作非负分数。给定任何少于三年的年数，都能在它和三年之间再取一个严格居中的分数年。

~~~text
∀(a, b : ℕ) . 0 < b ⟶ a < 3 · b ⟶ (∃(c, d : ℕ) . 0 < d ∧ a · d < c · b ∧ c < 3 · d)
~~~

**范围**　取中点演示年数可再分。第 529 节的两个法哲学判断是概念不能单独定出最后的年数，且立法须有决定。算式仅说明细分能够继续。

**相关校读证明**　[Enz.originalFractions](../companion/Enz.md#s14) · [Enz.theThreeTermsAndFurtherDistinctions](../companion/Enz.md#s15)

## 法本身须在法庭上表现为得到证明的法

[§§530–531，GW 20，503–505 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-531>)

> das Recht-an-sich von dem beweisbaren unterschieden sein kann

法律公开颁行，给外部约束力以条件。到了法庭，当事人的权利还须以可证明的形式出现。第 531 节允许法本身和可证明的法在这里分开。

### 1085

推论　[`rightInItselfAndThePossibilityOfProof`](../../PhilosophyLean/HegelLogicSystem.lean#L1494)

若法庭要确认一项权利，须有本案可用的材料足以证明它，那么在一项权利本来成立而现有材料都不足为证的情形下，它本身成立，法庭却不能凭这些材料确认它。

~~~text
∀(C, E : 𝒰) (rightInItself, establishedInCourt : C → Prop) (available, proves : E → C → Prop) . (∀(c : C) . establishedInCourt(c) ⟶ (∃(e : E) . available(e,c) ∧ proves(e,c))) ⟶ (∀(c : C) . rightInItself(c) ⟶ (∀(e : E) . available(e,c) ⟶ ¬proves(e,c)) ⟶ rightInItself(c) ∧ ¬establishedInCourt(c))
~~~

**范围**　这是第 531 节所说两者可能相异的一种情形。available 只涉及本案可用的材料。权利本来成立是条件。

## 裁判中的事实判断和适用法律

[§531，GW 20，504–505 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-531>)

> Funktionen ausgeübt werden

一项裁判要就案情作判断，又要把法律适用于已经判断的事实。黑格尔要求分开行使这两项职能，另把是否一定分设两个合议庭列为较次要的考虑。

### 1133

推论　[`findingFactsAndApplyingLaw`](../../PhilosophyLean/HegelLogicSystem.lean#L6654)

若一项裁判既要判断案情，又要把法律适用于所认定的事实，这两种判断属于不同职能，而职能不同就应分开行使，那么在同一项合乎要求的裁判中，就同一事实应有分开行使的两种判断。

~~~text
∀(C, F, L, J : 𝒰) (verdict : C → L → Prop) (factFinding : J → C → F → Prop) (applies : J → L → F → Prop) (differentFunctions, exercisedSeparately : J → J → Prop) . (∀(c : C) (l : L) . verdict(c,l) ⟶ (∃(f : F) (a, b : J) . factFinding(a,c,f) ∧ applies(b,l,f))) ⟶ (∀(f : F) (c : C) (l : L) (a, b : J) . factFinding(a,c,f) ⟶ applies(b,l,f) ⟶ differentFunctions(a,b)) ⟶ (∀(a, b : J) . differentFunctions(a,b) ⟶ exercisedSeparately(a,b)) ⟶ (∀(c : C) (l : L) . verdict(c,l) ⟶ (∃(f : F) (a, b : J) . factFinding(a,c,f) ∧ applies(b,l,f) ∧ exercisedSeparately(a,b)))
~~~

**范围**　J 取裁判中的判断活动。职能不同就应分开行使是第 531 节附释的要求。进一步分设两个合议庭，黑格尔视为较次要的考虑。

## 行会保障成员的生计，成员也为同行的共同目的活动

[§§532–534，GW 20，505–507 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-534>)

> eine bewußte Tätigkeit für einen relativ-allgemeinen Zweck

司法着眼于人格自由的抽象一面。需要体系自身的运行仍使个人生计受多种偶然性支配。第 534 节说到行会时，把保障成员的资财和成员为共同目的活动联在一起。

### 1086

推论　[`securityThroughTheCorporation`](../../PhilosophyLean/HegelLogicSystem.lean#L1507)

若行会保障成员的资财，成员又为本行的一个共同目的活动，而这样活动使他超出自己的私人利益，那么在使他获得保障的同一行会中，他也超出私利，并能指出他自觉服务的共同目的。

~~~text
∀(P, B, E : 𝒰) (member, securedBy : P → B → Prop) (commonAim : B → E → Prop) (actsFor : P → E → Prop) (beyondPrivate : P → Prop) . (∀(p : P) (b : B) . member(p,b) ⟶ securedBy(p,b) ∧ (∃(e : E) . commonAim(b,e) ∧ actsFor(p,e))) ⟶ (∀(p : P) (b : B) (e : E) . member(p,b) ⟶ commonAim(b,e) ⟶ actsFor(p,e) ⟶ beyondPrivate(p)) ⟶ (∀(p : P) (b : B) . member(p,b) ⟶ securedBy(p,b) ∧ beyondPrivate(p) ∧ (∃(e : E) . commonAim(b,e) ∧ actsFor(p,e)))
~~~

**范围**　commonAim 取黑格尔所说相对普遍的目的，限于特定行业。行会承担保障作用是第 534 节给予这一组织的规定。

**相关校读证明**　[Enz.theAbilityToAcquireFromCommonWealth](../companion/Enz.md#s12)

## 民族精神要在现实组织中认识自己的原则

[§§539–540，GW 20，509、513–514 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-540>)

> als existierend vorhanden sind

第 539 节把宪制说成理性意志分化又不断维持自身的组织。下一节说宪制以民族认识这些原则为前提，反过来又从原则须以现实的形态呈现，说到这种认识对宪制的依赖。

### 1087

推论　[`constitutionalLifeAndConsciousPrinciples`](../../PhilosophyLean/HegelLogicSystem.lean#L1520)

若切合民族精神的宪制以民族意识到自身原则为前提，而对这些原则的确定意识又要求它们体现于本民族的现实组织中，那么有这种意识同有相应的宪制彼此预设。有这样的宪制，因而也就须有体现这些原则的现实组织。

~~~text
∀(P, C, R : 𝒰) (constitutionOf : C → P → Prop) (principlesOf : P → R) (consciousOf : P → R → Prop) (embodiedIn : R → C → Prop) . (∀(p : P) (c : C) . constitutionOf(c,p) ⟶ consciousOf(p,principlesOf(p))) ⟶ (∀(p : P) . consciousOf(p,principlesOf(p)) ⟶ (∃(c : C) . constitutionOf(c,p) ∧ embodiedIn(principlesOf(p),c))) ⟶ (∀(p : P) . (consciousOf(p,principlesOf(p)) ↔ (∃(c : C) . constitutionOf(c,p))) ∧ ((∃(c : C) . constitutionOf(c,p)) ⟶ (∃(c : C) . constitutionOf(c,p) ∧ embodiedIn(principlesOf(p),c))))
~~~

**范围**　principlesOf 合指同一民族精神据以组织自身的诸原则。「意识」取第 540 节所说确定的自我意识。附释接着说宪制同民族精神一起发展。

## 国家意志的最后决断以个别人格取得现实性

[§§541–542，GW 20，514–516 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-542>)

> Wille eines beschließenden Individuums

说明把推论所据的两项规定分开说。分化的权力要回到主体性的统一，主体性又须作为一个环节自由存在。黑格尔把后一项的现实形态限定为决断的君主个人。

### 1134

推论　[`actualIndividualityOfTheDecidingWill`](../../PhilosophyLean/HegelLogicSystem.lean#L6670)

若发展完备的国家要求有统一的决断意志，而且这主体性本身须取得现实存在，再依黑格尔的规定，把它的现实存在限于承担最后决断的一个个人，并把这种宪制称为君主制，那么这样的国家为君主制，且有唯一承担最后决断的个人。

~~~text
∀(S, P : 𝒰) (developed, unifiedWill, actualSubjectivity, monarchy : S → Prop) (bearsFinalDecision : P → S → Prop) . (∀(s : S) . developed(s) ⟶ unifiedWill(s)) ⟶ (∀(s : S) . developed(s) ⟶ unifiedWill(s) ⟶ actualSubjectivity(s)) ⟶ (∀(s : S) . actualSubjectivity(s) ⟶ (∃(p : P) . bearsFinalDecision(p,s) ∧ (∀(q : P) . bearsFinalDecision(q,s) ⟶ q = p))) ⟶ (∀(s : S) (p : P) . bearsFinalDecision(p,s) ⟶ (∀(q : P) . bearsFinalDecision(q,s) ⟶ q = p) ⟶ monarchy(s)) ⟶ (∀(s : S) . developed(s) ⟶ monarchy(s) ∧ (∃(p : P) . bearsFinalDecision(p,s) ∧ (∀(q : P) . bearsFinalDecision(q,s) ⟶ q = p)))
~~~

**范围**　把主体性的现实性限于一位个人是独立列出的关键前提。原文再从直接性、自然性推到世袭，范围超出这里的结论。

## 交战中的相互承认与保留和平的可能

[§§545–547，GW 20，522–523 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-547>)

> daß die Möglichkeit des Friedens bleibt

国家的独立在战争中受到威胁。第 547 节又把相互承认列为国际法的原则，以此限制交战行为，维持媾和的可能，并把私人同国家分开。

### 1088

推论　[`recognitionAndThePossibilityOfPeace`](../../PhilosophyLean/HegelLogicSystem.lean#L1539)

若万国法以承认各国为原则，按这原则行事就须留下和平的可能，并把私人同国家分开，那么让和平成为不可能或抹去私人同国家的区别的行为，都越出了万国法的限制。

~~~text
∀(A : 𝒰) (withinLawOfNations, presupposesRecognition, leavesPeacePossible, distinguishesPrivatePersons : A → Prop) . (∀(a : A) . withinLawOfNations(a) ⟶ presupposesRecognition(a)) ⟶ (∀(a : A) . presupposesRecognition(a) ⟶ leavesPeacePossible(a) ∧ distinguishesPrivatePersons(a)) ⟶ (∀(a : A) . (¬leavesPeacePossible(a) ∨ ¬distinguishesPrivatePersons(a)) ⟶ ¬withinLawOfNations(a))
~~~

**范围**　两项限制按第 547 节给「承认」的具体含义来读。保留和平的可能是对冲突中行为的限制。

## 和约规定了应当永续的权利

[§§545、547，GW 20，522–523 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-547>)

> Friedensvergleiche, die ewig dauern sollen

条约确定相互承认和彼此的特定权利。国家各自独立，普遍的法在它们之间还是应有之物。第 547 节把这种限制带回和约所定的权利。

### 1135

推论　[`thePermanenceRequiredOfPeaceTreaties`](../../PhilosophyLean/HegelLogicSystem.lean#L6685)

若和约应当永续，而两国在和约中约定的权利就其根据在于条约而言，还缺少普遍的法的真正现实性，那么对每一项约定的权利，和约应当永续的要求和这项权利在现实性上的限制同时成立。

~~~text
∀(T, R : 𝒰) (peaceTreaty, oughtToLast : T → Prop) (stipulates : T → R → Prop) (basedOnTreaties, hasFullActuality : R → Prop) . (∀(t : T) . peaceTreaty(t) ⟶ oughtToLast(t)) ⟶ (∀(t : T) (r : R) . peaceTreaty(t) ⟶ stipulates(t,r) ⟶ basedOnTreaties(r)) ⟶ (∀(r : R) . basedOnTreaties(r) ⟶ ¬hasFullActuality(r)) ⟶ (∀(t : T) (r : R) . peaceTreaty(t) ⟶ stipulates(t,r) ⟶ oughtToLast(t) ∧ ¬hasFullActuality(r))
~~~

**范围**　oughtToLast 说和约应当持续。hasFullActuality 依第 545 节各国独立的条件解释。式中没有预测失约。

## 罗马史的对象给判断事件轻重提供目的

[§549，GW 20，525–527 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-549>)

> z. B. Rom, dessen Schicksale

说明以写罗马的命运或帝国盛大局面的衰落为例。承认叙述有这一对象，就已承认事件与它的关系有远近，选材须据此判断。原文随即举出一句话也能显出一个时代的例子。

### 1090

推论　[`theObjectOfAHistoryAndItsSelectionOfEvents`](../../PhilosophyLean/HegelLogicSystem.lean#L6697)

若每部历史都有对象，对象就是据以判断取舍的目的，事件的重要性又在于同目的有关系，那么对每一部历史都能指出其叙述所据的目的。这个目的就是它所写的对象，凡在这部历史中算作重要的事件都同它有关。

~~~text
∀(H, O, E : 𝒰) (subjectOf, guidingEnd : H → O → Prop) (importantIn : E → H → Prop) (bearsOn : E → O → Prop) . (∀(h : H) . (∃(o : O) . subjectOf(h,o))) ⟶ (∀(h : H) (o : O) . subjectOf(h,o) ⟶ guidingEnd(h,o)) ⟶ (∀(h : H) (o : O) (e : E) . guidingEnd(h,o) ⟶ importantIn(e,h) ⟶ bearsOn(e,o)) ⟶ (∀(h : H) . (∃(o : O) . subjectOf(h,o) ∧ guidingEnd(h,o) ∧ (∀(e : E) . importantIn(e,h) ⟶ bearsOn(e,o))))
~~~

**范围**　对象可以是罗马或罗马帝国的衰落。这里从写史已承认有对象入手。世界史自身有绝对终极目的这一判断，黑格尔另要求从哲学上论证。

## 世界精神越过当时承载它的民族的特定阶段

[§§548–550，GW 20，523–524、529 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-550>)

> Träger der diesmaligen Entwicklungsstufe

第 548 节先说民族精神在时间中有自己的历史。第 549 节把它的特定原则和在世界史中担任的一项事业联起来。第 550 节说世界精神还要越过自己这一次的所有物。

### 1089

推论　[`theStageBorneByAParticularPeople`](../../PhilosophyLean/HegelLogicSystem.lean#L1552)

若每个由其特殊原则规定的民族精神在世界史中只担任一个阶段，而世界精神越过某阶段就进入另一阶段，那么原来的承担者已不承担后一阶段，后者的承担者与它有别。

~~~text
∀(P, S : 𝒰) (bears : P → S → Prop) (passesBeyond : S → S → Prop) . (∀(p : P) (a, b : S) . bears(p,a) ⟶ bears(p,b) ⟶ a = b) ⟶ (∀(a, b : S) . passesBeyond(a,b) ⟶ a ≠ b) ⟶ (∀(p, q : P) (a, b : S) . bears(p,a) ⟶ passesBeyond(a,b) ⟶ bears(q,b) ⟶ ¬bears(p,b) ∧ p ≠ q)
~~~

**范围**　只担任一阶段取第 549 节正文。P 依民族精神的一定质的规定划分，民族在自身之内还有历史。这里不按人口的延续判别同一民族精神。

## 从伦理生活生出的宗教又是伦理生活的真理

[§552，GW 20，530–533 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-552>)

> das absolute Prius dessen

现实的伦理自我意识已在生活中克服了主观意见和欲望的自私。宗教是这样的伦理生活意识到自己所具有的自由普遍性。说明继而说，思辨地看，作为结果出现的东西正是使它得以出现的中介的真理。

### 1136

推论　[`religionAsTheTruthOfEthicalLife`](../../PhilosophyLean/HegelLogicSystem.lean#L6711)

若真正的宗教从伦理生活中产生，作为结果又是这伦理生活的真理，而国家作为这种伦理生活的实现以它的真理为实体性根据，那么可指出同一种伦理生活，宗教从中产生又是它的真理，并由此成为实现了它的国家的根据。

~~~text
∀(R, E, S : 𝒰) (trueReligion : R → Prop) (arisesFrom, truthOf : R → E → Prop) (realizes : S → E → Prop) (substantialGround : R → S → Prop) . (∀(r : R) . trueReligion(r) ⟶ (∃(e : E) . arisesFrom(r,e))) ⟶ (∀(r : R) (e : E) . trueReligion(r) ⟶ arisesFrom(r,e) ⟶ truthOf(r,e)) ⟶ (∀(r : R) (e : E) (s : S) . truthOf(r,e) ⟶ realizes(s,e) ⟶ substantialGround(r,s)) ⟶ (∀(r : R) . trueReligion(r) ⟶ (∃(e : E) . arisesFrom(r,e) ∧ truthOf(r,e) ∧ (∀(s : S) . realizes(s,e) ⟶ substantialGround(r,s))))
~~~

**范围**　第二项前提取第 552 节所说思辨意义的先在。第三项取国家同伦理生活的关系。黑格尔还要求宗教中所知的神的理念为真。

## 执行法律的人同样受其宗教良心约束

[§552，GW 20，535–537 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-552>)

> die Betätigung der Gesetzgebung in den Individuen der Regierung

说明设想以理性原则立法，却同国内奉为神圣的东西抵触。国家机构要靠具体的人执行法律，外在的制度保障也须由这些人运用。对宗教良心约束力的判断在此处承担了论证。

### 1137

推论　[`conscienceAndTheEnactmentOfLaws`](../../PhilosophyLean/HegelLogicSystem.lean#L6725)

若法律能长久施行须有负责执行且能维持它的人，而在这里的宗教冲突中每个执行者的良心都反对这条法律，这种反对又使他无法长期执行，那么处在这种冲突中的法律就无法持久。

~~~text
∀(L, P : 𝒰) (endures, conflictsWithReligion : L → Prop) (chargedWith, canSustain, conscienceOpposed : P → L → Prop) . (∀(l : L) . endures(l) ⟶ (∃(p : P) . chargedWith(p,l) ∧ canSustain(p,l))) ⟶ (∀(p : P) (l : L) . chargedWith(p,l) ⟶ conflictsWithReligion(l) ⟶ conscienceOpposed(p,l)) ⟶ (∀(p : P) (l : L) . conscienceOpposed(p,l) ⟶ ¬canSustain(p,l)) ⟶ (∀(l : L) . conflictsWithReligion(l) ⟶ ¬endures(l))
~~~

**范围**　各执行者都依本国宗教来判断，且不能长久违背其良心，是把黑格尔所举情形写成全称条件时所取的强前提。结论随这些前提而定。

## 礼拜中有待证实的是信仰已有的那份确信

[§§554–555，GW 20，542–543 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-555>)

> durch diese Vermittlung jene erste Gewißheit zu bewähren

信仰在精神的见证中已有对客观真理的确信。同时它还包含主体同真理的关系，于是在虔敬和礼拜中展开为克服对立的过程。和解是同一确信要取得的具体规定。

### 1091

推论　[`faithAndTheEndOfWorship`](../../PhilosophyLean/HegelLogicSystem.lean#L1562)

若信仰在直接确信中也包含主体和所信真理的对立，由此展开的礼拜旨在通过克服对立来证实这确信，而它的具体规定就是和解，那么礼拜所要证实的正是信仰已有的确信，要在同一内容上达到和解。

~~~text
∀(F, C, W : 𝒰) (certainty, containsOpposition : F → C → Prop) (cultus : W → F → Prop) (aimsToConfirm, aimsAtReconciliation : W → C → Prop) . (∀(f : F) (c : C) . certainty(f,c) ⟶ containsOpposition(f,c)) ⟶ (∀(w : W) (f : F) (c : C) . cultus(w,f) ⟶ containsOpposition(f,c) ⟶ aimsToConfirm(w,c)) ⟶ (∀(w : W) (c : C) . aimsToConfirm(w,c) ⟶ aimsAtReconciliation(w,c)) ⟶ (∀(w : W) (f : F) (c : C) . cultus(w,f) ⟶ certainty(f,c) ⟶ aimsToConfirm(w,c) ∧ aimsAtReconciliation(w,c))
~~~

**范围**　F 取绝对精神的主观意识中的信仰。两个 aims 谓词都表示目的，未把和解已经实现列为信仰的条件。

## 精神以人的形体取得可以直观的身体

[§§556–558，GW 20，543–544 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-558>)

> nur in ihr der Geist seine Leiblichkeit

艺术要用自然形态表达精神内容，因而须把握这些形态的意味。第 558 节把人的形体置于首位，给出的理由是精神只有在其中才有自己的身体。

### 1092

推论　[`theHumanFigureAsTheBodilyExpressionOfSpirit`](../../PhilosophyLean/HegelLogicSystem.lean#L1576)

若精神在自身身体中的直观表达须有适合自己的身体，只有人的形体才能成为这样的身体，那么这里所用的是人的形体。它也属于自然形态，因而用于这种表达时，还须按它对精神所具有的意味来把握。

~~~text
∀(F : 𝒰) (humanFigure, spiritsOwnBody, intuitiveExpression, naturalShape, understoodInItsMeaning : F → Prop) . (∀(f : F) . intuitiveExpression(f) ⟶ spiritsOwnBody(f)) ⟶ (∀(f : F) . spiritsOwnBody(f) ⟶ humanFigure(f)) ⟶ (∀(f : F) . humanFigure(f) ⟶ naturalShape(f)) ⟶ (∀(f : F) . naturalShape(f) ⟶ intuitiveExpression(f) ⟶ understoodInItsMeaning(f)) ⟶ (∀(f : F) . intuitiveExpression(f) ⟶ humanFigure(f) ∧ understoodInItsMeaning(f))
~~~

**范围**　intuitiveExpression 限于精神在自身身体中的表达。最后一个条件取自第 558 节对艺术所用自然形态的要求，附释由此说到模仿自然。其他自然形态也有表达精神内容的意味。

## 古典美的完成和形象与理念的两种不相称

[§§561–562，GW 20，546–548 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-562>)

> Die andere Weise aber der Unangemessenheit

古典艺术的美以直接和解为前提。象征型艺术中思想尚在同形象搏斗，浪漫型艺术中的神已经在精神自身中找到相称形态。两段分别说明外在形象何以还不相称，何以又不再相称。

### 1138

推论　[`classicalBeautyAndTheTwoKindsOfInadequacy`](../../PhilosophyLean/HegelLogicSystem.lean#L6742)

古典艺术的美在直接和解中达到完成。若象征型艺术中的思想还在为自己寻求形象，浪漫型艺术中的神却已在精神内部找到唯一相称的形态，那么这两种艺术的外在形象虽都还不相称，前者仍在向外寻求，后者已放下这种寻求。

~~~text
∀(W : 𝒰) (classical, symbolic, romantic, immediateReconciliation, beautyComplete, stillSeeking, adequateOnlyWithin, outwardlyAdequate : W → Prop) . (∀(w : W) . classical(w) ⟶ immediateReconciliation(w)) ⟶ (∀(w : W) . classical(w) ⟶ immediateReconciliation(w) ⟶ beautyComplete(w)) ⟶ (∀(w : W) . symbolic(w) ⟶ stillSeeking(w)) ⟶ (∀(w : W) . stillSeeking(w) ⟶ ¬outwardlyAdequate(w)) ⟶ (∀(w : W) . romantic(w) ⟶ adequateOnlyWithin(w)) ⟶ (∀(w : W) . adequateOnlyWithin(w) ⟶ ¬stillSeeking(w) ∧ ¬outwardlyAdequate(w)) ⟶ (∀(c, s, r : W) . classical(c) ⟶ symbolic(s) ⟶ romantic(r) ⟶ beautyComplete(c) ∧ (stillSeeking(s) ∧ ¬outwardlyAdequate(s)) ∧ (adequateOnlyWithin(r) ∧ ¬stillSeeking(r) ∧ ¬outwardlyAdequate(r)))
~~~

**范围**　第 561 节说到古典艺术中美的完成，随后讲象征型艺术中思想同形象的搏斗。第 562 节转说另一种不相称，落脚于神的内在性。

## 以绝对精神为内容的宗教须由神自己启示

[§§563–564，GW 20，549–550 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-564>)

> der Geist ist nur Geist, insofern er für den Geist ist

第 563 节说知识本身取得定在。第 564 节从使实体成为精神的知识说到显现。在绝对宗教中，显现者和所显现的内容都是绝对精神。

### 1139

推论　[`spiritManifestsItselfToSpirit`](../../PhilosophyLean/HegelLogicSystem.lean#L6758)

若以绝对精神为内容的宗教中，精神所显现的就是自身，而这就叫作由它启示，那么凡这样的宗教，它的内容、显现者和启示者就是同一精神。

~~~text
∀(R, S : 𝒰) (hasAbsoluteContent, revealedBy : R → S → Prop) (manifests : S → S → R → Prop) . (∀(r : R) (s : S) . hasAbsoluteContent(r,s) ⟶ manifests(s,s,r)) ⟶ (∀(r : R) (s : S) . manifests(s,s,r) ⟶ revealedBy(r,s)) ⟶ (∀(r : R) . (∃(s : S) . hasAbsoluteContent(r,s)) ⟶ (∃(s : S) . hasAbsoluteContent(r,s) ∧ manifests(s,s,r) ∧ revealedBy(r,s)))
~~~

**范围**　manifests 的前两项分别记显现者和所显现的内容。知识使实体成为精神，并且本身就是显现，这层论证在式中取作第一项前提的根据。

## 永恒领域中的子进入时间，作为个体经历死亡

[§§566–569，GW 20，551–552 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-569>)

> jenen Sohn der ewigen Sphäre in die Zeitlichkeit versetzt

第 567 节在纯思想中说生子。第 569 节转入个别性，把永恒领域中的子置于时间之中。直接的感性存在经历死亡，普遍者和个别者的统一由此成为自为的。

### 1093

推论　[`theObjectiveUnityOfUniversalAndIndividual`](../../PhilosophyLean/HegelLogicSystem.lean#L1590)

若进入时间的子起初直接同本质合一，在死亡的否定性中又作为无限主体性同自身保持同一，依黑格尔所说的返回，原来直接的统一便成为自为的统一，由此有了客观的和解。

~~~text
∀(C : 𝒰) (sonInTime, immediateUnity, death, identityInNegativity, unityForItself, objectiveReconciliation : C → Prop) . (∀(c : C) . sonInTime(c) ⟶ immediateUnity(c)) ⟶ (∀(c : C) . death(c) ⟶ identityInNegativity(c) ⟶ immediateUnity(c) ⟶ unityForItself(c)) ⟶ (∀(c : C) . unityForItself(c) ⟶ objectiveReconciliation(c)) ⟶ (∀(c : C) . sonInTime(c) ⟶ death(c) ⟶ identityInNegativity(c) ⟶ immediateUnity(c) ∧ unityForItself(c) ∧ objectiveReconciliation(c))
~~~

**范围**　把死亡和在否定性中的自身同一各列为条件。由此返回统一是取自第 569 节的实质前提，所得的客观整体在下一节成为主体的前提。

## 有限主体把信仰中已完成的统一认作自己的统一

[§§569–570，GW 20，552–553 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-570>)

> vermittels des Glaubens an die darin an sich vollbrachte Einheit

在有限主体看来，已经完成的客观整体起初是一个他者。信仰以其中已经成就的统一为内容，主体仿照所见，放下自然的直接性和一己的意志，才认识到自己也与本质合一。

### 1094

推论　[`theUnityBelievedAndKnownAsOnesOwn`](../../PhilosophyLean/HegelLogicSystem.lean#L1604)

有限主体相信一个起初作为他者呈现、已自在完成的统一。若这种信仰引导主体以它为榜样，而效法时也放下自己直接的意志便使主体认识到自身的合一，那么在这种放下中，起初作为他者的那个统一正是主体仿效而又认出自己也在其中的统一。

~~~text
∀(P, U : 𝒰) (initiallyOther, believes, followsExample, knowsUnion : P → U → Prop) (relinquishesOwnWill : P → Prop) (accomplished : U → Prop) . (∀(p : P) (u : U) . believes(p,u) ⟶ accomplished(u) ⟶ followsExample(p,u)) ⟶ (∀(p : P) (u : U) . followsExample(p,u) ⟶ relinquishesOwnWill(p) ⟶ knowsUnion(p,u)) ⟶ (∀(p : P) . (∃(u : U) . initiallyOther(p,u) ∧ accomplished(u) ∧ believes(p,u)) ⟶ relinquishesOwnWill(p) ⟶ (∃(u : U) . initiallyOther(p,u) ∧ accomplished(u) ∧ followsExample(p,u) ∧ knowsUnion(p,u)))
~~~

**范围**　第一项前提取第 570 节把信仰说成主体运动的段落。放下直接意志仍是主观认识这一统一的条件。

## 表象中相继展开的环节在思想中成为不可分的联系

[§§565–566、571，GW 20，551、553–554 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-571>)

> ein untrennbarer Zusammenhang

表象让各环节彼此独立，按先后显现。第 571 节说这种展开在思想的单纯性里同样有其广延。所展开的内容到了思想中，才被知道为精神自身内在的联系。

### 1095

推论　[`successionInRepresentationAndConnectionInThought`](../../PhilosophyLean/HegelLogicSystem.lean#L6771)

若同一中介过程在表象中相继显现的环节到了思想中仍都得到展开，而思想又把这一展开知道为不可分的联系，那么相继显现的两环节都在思想中保留，并在它们的联系中被认识。

~~~text
∀(M, W : 𝒰) (inRepresentation, inThought : M → W → Prop) (successive : M → M → W → Prop) (knownConnected : M → M → W → Prop) . (∀(a, b : M) (w : W) . successive(a,b,w) ⟶ inRepresentation(a,w) ∧ inRepresentation(b,w)) ⟶ (∀(a : M) (w : W) . inRepresentation(a,w) ⟶ inThought(a,w)) ⟶ (∀(a, b : M) (w : W) . inThought(a,w) ⟶ inThought(b,w) ⟶ knownConnected(a,b,w)) ⟶ (∀(a, b : M) (w : W) . successive(a,b,w) ⟶ inThought(a,w) ∧ inThought(b,w) ∧ knownConnected(a,b,w))
~~~

**范围**　M 限于精神同自己中介的环节，W 指这种中介的整体。展开仍然保留和各环节的内在联系被认识分别列作前提。

## 中介的结果还须包含精神的客观展开

[§§570–571，GW 20，553–554 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-571>)

> als an sich seiender und objektiv sich entfaltender

第 571 节的说明考察把结果仅仅当作自为精神来理解的后果。若自我意识凭其形式就把自己当作绝对，客观内容便可以随时撤销，所谓自由回到了任意。

### 1141

推论　[`objectivityInTheResultOfMediation`](../../PhilosophyLean/HegelLogicSystem.lean#L6799)

若把中介的结果抽去精神的客观展开来理解，就只剩自我意识的形式，而这形式能任意撤换自己的内容，因而落入任意，那么这样理解结果就落入任意，达不到原文所说的自由思想。

~~~text
∀(K : 𝒰) (result, knowsUnfolding, merelyFormal, disposableContent, arbitrary, freeThinking : K → Prop) . (∀(k : K) . result(k) ⟶ ¬knowsUnfolding(k) ⟶ merelyFormal(k)) ⟶ (∀(k : K) . merelyFormal(k) ⟶ disposableContent(k)) ⟶ (∀(k : K) . disposableContent(k) ⟶ arbitrary(k)) ⟶ (∀(k : K) . freeThinking(k) ⟶ ¬arbitrary(k)) ⟶ (∀(k : K) . result(k) ⟶ ¬knowsUnfolding(k) ⟶ arbitrary(k) ∧ ¬freeThinking(k))
~~~

**范围**　K 指对中介结果的理解。把可以随意支配内容的思想判为任意，是第 571 节说明论反讽时的关键一步。

## 艺术和宗教的规定在自觉的思想中被认识为必要的

[§§572–573，GW 20，554–555 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-572>)

> das in dem Inhalte Verschiedene als notwendig

艺术把实体性内容分散在多个独立的形象中，宗教的表象把分开的环节展开和中介。第 572 节说，两者统一在精神的直观中，又被提升为自觉的思维。第 573 节把这一步指明为认识内容和形式的必要性。

### 1096

推论　[`theConceptOfArtAndReligion`](../../PhilosophyLean/HegelLogicSystem.lean#L1619)

若艺术和宗教中有别的规定在精神直观中取得统一，并在哲学中提升为概念的认识，概念又使这些规定被认识为必要的、这种必要性被认识为自由的，那么两种形式中的规定都在自觉的思想中被这样理解。

~~~text
∀(D : 𝒰) (artistic, religious, unitedInIntuition, comprehended, knownNecessary, knownFree : D → Prop) . (∀(d : D) . (artistic(d) ∨ religious(d)) ⟶ unitedInIntuition(d)) ⟶ (∀(d : D) . unitedInIntuition(d) ⟶ comprehended(d)) ⟶ (∀(d : D) . comprehended(d) ⟶ knownNecessary(d)) ⟶ (∀(d : D) . comprehended(d) ⟶ knownNecessary(d) ⟶ knownFree(d)) ⟶ (∀(d : D) . (artistic(d) ∨ religious(d)) ⟶ comprehended(d) ∧ knownNecessary(d) ∧ knownFree(d))
~~~

**范围**　D 只取第 572 节所说绝对精神的规定。必要性在概念中被认识为自由是最后一步的实质前提。

## 信仰的见证最初借世俗知性的形式来表达

[§§554–555、573，GW 20，542–543、556–557 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-573>)

> der als zeugend der Geist im Menschen ist

第 555 节把信仰的确信系于精神的见证。第 573 节说明说，作见证的就是人里面的精神。它起初用世俗意识已有的教养来阐明自己的内容，这使真理的表达落入有限的规定。

### 1140

推论　[`theWitnessOfSpiritInHumanUnderstanding`](../../PhilosophyLean/HegelLogicSystem.lean#L6787)

若精神的见证在开始阐明自身时要借用日常知性的范畴，而这种范畴是有限的，那么每项这样阐明的内容都已在某种有限形式中表达出来。

~~~text
∀(C, F : 𝒰) (witnessed, articulated : C → Prop) (uses : C → F → Prop) (ordinaryUnderstanding, finite : F → Prop) . (∀(c : C) . witnessed(c) ⟶ articulated(c) ⟶ (∃(f : F) . uses(c,f) ∧ ordinaryUnderstanding(f))) ⟶ (∀(f : F) . ordinaryUnderstanding(f) ⟶ finite(f)) ⟶ (∀(c : C) . witnessed(c) ⟶ articulated(c) ⟶ (∃(f : F) . uses(c,f) ∧ finite(f)))
~~~

**范围**　finite 说的是表达形式。说明接着写精神怎样坚持其思辨内容，甚至为此同所用的有限范畴发生不一致。

## 哲学与宗教的共同内容及黑格尔所作的限定

[§§572–573，GW 20，554–557 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-573>)

> äußeren Natur und des endlichen Geistes

第 573 节说明在说内容相同时插入限定。外在自然和有限精神还有更多内容，不落在宗教范围之内。要说明内容的共同之处，黑格尔要求先认识思辨思想同表象、反思知性的形式之别。

### 1142

概念与条件　[`philosophicalContentBeyondTheReligiousSphere`](../../PhilosophyLean/HegelLogicSystem.lean#L6812)

依第 573 节的限定，把外在自然和有限精神另有的内容列作这里仅有的两类例外。这样，哲学中超出宗教范围的恰是这些内容，扣除它们，余下的哲学内容同宗教内容相合。

~~~text
∀(C : 𝒰) (philosophical, religious, furtherNature, furtherFiniteSpirit : C → Prop) . (∀(c : C) . religious(c) ⟶ philosophical(c)) ⟶ (∀(c : C) . philosophical(c) ⟶ religious(c) ∨ furtherNature(c) ∨ furtherFiniteSpirit(c)) ⟶ (∀(c : C) . (furtherNature(c) ∨ furtherFiniteSpirit(c)) ⟶ philosophical(c) ∧ ¬religious(c)) ⟶ (∀(c : C) . (philosophical(c) ∧ ¬religious(c) ↔ furtherNature(c) ∨ furtherFiniteSpirit(c)) ∧ (religious(c) ↔ philosophical(c) ∧ ¬furtherNature(c) ∧ ¬furtherFiniteSpirit(c)))
~~~

**范围**　furtherNature 和 furtherFiniteSpirit 专指这两个领域超出宗教范围的那些内容。两者共同的内容在思想和表象中各取什么形式，还须另说。

## 「在星辰之中是太阳」所指的范围

[§573，GW 20，559–560 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-573>)

> unter den Gestirnen die strahlende Sonne

黑格尔转引《薄伽梵歌》第十章，先举星辰中的太阳、动物中的狮子、字母中的 A。他把句中「在……之中」读成在这类存在者中突出其中之一，用来辨明「一切事物都是神」这项指控。

### 1143

概念与条件　[`theSunAmongTheHeavenlyBodies`](../../PhilosophyLean/HegelLogicSystem.lean#L6836)

按黑格尔的解释，所引诗句从一类事物中举出一个被看作本质的存在者。若「在星辰之中」这一句举出的是太阳，又有别的星辰，便有这一句未曾指名的星辰，不能把这一句读成逐一指称所有星辰。

~~~text
∀(X : 𝒰) (heavenlyBody, singledOut, namedInThisComparison : X → Prop) (sun : X) . heavenlyBody(sun) ⟶ singledOut(sun) ⟶ (∃(x : X) . heavenlyBody(x) ∧ x ≠ sun) ⟶ (∀(x : X) . heavenlyBody(x) ⟶ singledOut(x) ⟶ x = sun) ⟶ (∀(x : X) . heavenlyBody(x) ⟶ (namedInThisComparison(x) ↔ singledOut(x))) ⟶ namedInThisComparison(sun) ∧ (∃(x : X) . heavenlyBody(x) ∧ ¬namedInThisComparison(x)) ∧ ¬(∀(x : X) . heavenlyBody(x) ⟶ namedInThisComparison(x))
~~~

**范围**　第四、五项前提取黑格尔对《薄伽梵歌》第十章这处引文的解释。namedInThisComparison 限于这半句，下一分句另举月亮。这里未据梵文本立论。

## 贯珠的绳与一切有限者所依的统一

[§573，GW 20，560–562 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-573>)

> wie an einer Schnur die Reihen der Perlen

黑格尔再引第七章所用的贯珠之绳，随即区分 das All 和 das Alles。依他的解释，有限的多样性作为偶性在实体中有其真理，只有同这些偶性有别的一者才是神。

### 1144

推论　[`theOneAndTheManyInTheImageOfPearls`](../../PhilosophyLean/HegelLogicSystem.lean#L6851)

若一者是神，神有实体性，而有限事物作为偶性依存于这一者，自身没有实体性，那么各个有限者都依存于一者，又有别于它，本身也都不在这个实体性的意义上是神。

~~~text
∀(X : 𝒰) (finite, accidental, substantial, divine : X → Prop) (dependsOn : X → X → Prop) (one : X) . divine(one) ⟶ (∀(x : X) . divine(x) ⟶ substantial(x)) ⟶ (∀(x : X) . finite(x) ⟶ accidental(x) ∧ dependsOn(x,one)) ⟶ (∀(x : X) . accidental(x) ⟶ ¬substantial(x)) ⟶ (∀(x : X) . finite(x) ⟶ dependsOn(x,one) ∧ x ≠ one ∧ ¬divine(x))
~~~

**范围**　据黑格尔对所引《薄伽梵歌》第七章的解释。把有限者判作偶性是他区别整体和经验多样性时所用的前提，不能仅从依存关系得到。

## 逻辑的东西作为科学取得的结果

[§§17、236、574，GW 20，59、228、569 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-574>)

> im konkreten Inhalte als in seiner Wirklichkeit bewährte Allgemeinheit

第 17 节要求起初显得直接的立场在科学内部成为最后的结果。第 574 节回指第 236 节的自思的理念，补出逻辑的普遍性已经在具体内容中得到证实。

### 1100

推论　[`theLogicalAsTheResultOfScience`](../../PhilosophyLean/HegelLogicSystem.lean#L1742)

若自思的理念在全书终点已有具体内容作为它的现实性，普遍性也就在其中得到证实，而经这样证实的开端便成为科学的结果，那么起初的逻辑原则被把握为自思的理念时，既是结果，又有具体内容可指出其普遍性在何处得到证实。

~~~text
∀(I, C : 𝒰) (initialLogical, selfThinking, resultOfScience : I → Prop) (actualIn, confirmedIn : I → C → Prop) . (∀(i : I) . selfThinking(i) ⟶ (∃(c : C) . actualIn(i,c) ∧ confirmedIn(i,c))) ⟶ (∀(i : I) (c : C) . initialLogical(i) ⟶ actualIn(i,c) ⟶ confirmedIn(i,c) ⟶ resultOfScience(i)) ⟶ (∀(i : I) . initialLogical(i) ⟶ selfThinking(i) ⟶ resultOfScience(i) ∧ (∃(c : C) . actualIn(i,c) ∧ confirmedIn(i,c)))
~~~

**范围**　selfThinking 按第 574 节全书终点来用。第二项前提解释第 17 节对开端的要求怎样得到满足。开端原有的直接形式已改变。

## 自然在第一次推论中是理念自身的过渡环节

[§§18、244、247、575，GW 20，59–60、231、237、569–570 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-575>)

> Durchgangspunkt und negatives Moment

从逻辑的东西到自然、从自然到精神，中介呈现为外在的过渡。自然居中，自在地就是理念，因而没有从两端分离出来，独立在它们之外。末句把科学显出的必然行程同概念的自由只在一个端项上显出来连在一起。

### 1101

推论　[`natureAsTheMiddleOfTheFirstSyllogism`](../../PhilosophyLean/HegelLogicSystem.lean#L1755)

若逻辑的东西成为自然，自然又成为精神，这两次过渡使自然把两端联在一起。自然自身是处在他在中的理念，因而未独立在两端之外。中介所显出的形式却仍是外在的过渡。依第 575 节末句，科学显为必然性的行程，概念同自身结合的自由只在一个端项上被设定出来。

~~~text
∀(L, N, S : 𝒰) (becomesNature : L → N → Prop) (becomesSpirit : N → S → Prop) (ideaInOtherness, independentThird : N → Prop) (joins, outwardTransition, courseOfNecessity, freedomPositedAtOneExtreme : L → N → S → Prop) . (∀(l : L) (n : N) . becomesNature(l,n) ⟶ ideaInOtherness(n)) ⟶ (∀(n : N) . ideaInOtherness(n) ⟶ ¬independentThird(n)) ⟶ (∀(l : L) (n : N) (s : S) . becomesNature(l,n) ⟶ becomesSpirit(n,s) ⟶ joins(l,n,s) ∧ outwardTransition(l,n,s)) ⟶ (∀(l : L) (n : N) (s : S) . outwardTransition(l,n,s) ⟶ courseOfNecessity(l,n,s) ∧ freedomPositedAtOneExtreme(l,n,s)) ⟶ (∀(l : L) (s : S) . (∃(n : N) . becomesNature(l,n) ∧ becomesSpirit(n,s)) ⟶ (∃(n : N) . joins(l,n,s) ∧ ideaInOtherness(n) ∧ ¬independentThird(n) ∧ outwardTransition(l,n,s) ∧ courseOfNecessity(l,n,s) ∧ freedomPositedAtOneExtreme(l,n,s)))
~~~

**范围**　前两项前提合读第 18、244、247 节和第 575 节关于中项的说明。末一前提取 1830 年版的末句。「只在一个端项上」指自由在这里被设定的方式。原句没有点明是哪一端。

## 精神以自然为前提，把自然同逻辑的东西联结起来

[§§381、576，GW 20，381–382、570 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-576>)

> dessen Zweck die Freiheit und es selbst der Weg ist

第 381 节说自然是精神「对我们而言」的前提。第二次推论站到精神自身的立场上。科学在这里显为主观的认识，自由是其目的，认识活动本身也是使自己取得自由的道路。

### 1102

推论　[`spiritAsTheMiddleOfTheSecondSyllogism`](../../PhilosophyLean/HegelLogicSystem.lean#L1775)

若精神从自己的立场把自然同逻辑的东西中介起来，它就以自然为前提，科学则在这一中介中显为精神自身的认识。依第 576 节末句，可以在同一精神的同一认识活动中指出，自由是它的目的，它本身就是取得自由的道路。

~~~text
∀(N, S, L, K : 𝒰) (presupposes : S → N → Prop) (joins : S → N → L → Prop) (cognitionOf : K → S → Prop) (aimsAtFreedom, pathToFreedom : K → Prop) . (∀(s : S) (n : N) (l : L) . joins(s,n,l) ⟶ presupposes(s,n)) ⟶ (∀(s : S) (n : N) (l : L) . joins(s,n,l) ⟶ (∃(k : K) . cognitionOf(k,s))) ⟶ (∀(k : K) (s : S) . cognitionOf(k,s) ⟶ aimsAtFreedom(k) ∧ pathToFreedom(k)) ⟶ (∀(n : N) (l : L) . (∃(s : S) . joins(s,n,l)) ⟶ (∃(s : S) (k : K) . presupposes(s,n) ∧ joins(s,n,l) ∧ cognitionOf(k,s) ∧ aimsAtFreedom(k) ∧ pathToFreedom(k)))
~~~

**范围**　cognitionOf 限于第二次推论中科学所呈现的主观认识。这一活动同自由的两项关系都取自 1830 年本的末句。

## 前两次推论成为自知理性的显现

[§§575–577，GW 20，569–571 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-577>)

> die sich wissende Vernunft

自然先把逻辑的东西与精神联系起来。改从精神自己的立场说，自然是精神预设的东西。到第三次推论，精神和自然各自所处的位置又由自知理性的自我区分来说明。第 577 节括注所指的两种显现就是前两次推论。

### 1099

概念与条件　[`natureAndSpiritInTheThreeSyllogisms`](../../PhilosophyLean/HegelLogicSystem.lean#L1666) · [C18](../../READINGS.md#c18)

自然在第一次推论中居中。精神在第二次居中并以自然为前提。若第三次以自知的理性为中项，并按第 577 节规定精神、自然与前两种显现的位置，就能沿三次推论指认出同一自然先居中、继为前提、终为普遍端项，同一精神先居中而后为前提。前两种显现又都是这同一理性的显现。

~~~text
∀(S, T : 𝒰) (middle, presupposed, universalEnd, manifestation : S → T → Prop) (one, two, three : S) (nature, spirit, reason : T) . middle(one, nature) ⟶ middle(two, spirit) ⟶ presupposed(two, nature) ⟶ middle(three, reason) ⟶ (∀(r : T) . middle(three, r) ⟶ presupposed(three, spirit) ∧ universalEnd(three, nature) ∧ manifestation(one, r) ∧ manifestation(two, r)) ⟶ (∃(n, s, r : T) . middle(one, n) ∧ presupposed(two, n) ∧ universalEnd(three, n) ∧ middle(two, s) ∧ presupposed(three, s) ∧ middle(three, r) ∧ manifestation(one, r) ∧ manifestation(two, r))
~~~

**范围**　one、two、three 指原文的三次推论。前两次也就是末节回指的两种显现。每个称谓的所指沿用到下一次推论。末项所用的是第 577 节的自知理性。

## 第三次推论中的自知理性和它的两种显现

[§§575–577，GW 20，569–571 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-577>)

> Das Sich-Urteilen der Idee in die beiden Erscheinungen

这里自知的理性居中。精神是理念的主观活动过程，被置为前提。自然是自在地、客观地存在的理念的过程，被置为普遍的端项。前两次推论中科学显出来的两种形态至此被认作理性自己的显现。

### 1103

推论　[`theTwoManifestationsOfSelfKnowingReason`](../../PhilosophyLean/HegelLogicSystem.lean#L6865)

若第三次推论以自知的理性为中项，由它把精神置为前提、自然置为普遍的端项，在精神和自然中分别有理念的主观活动和客观过程，而理性自我区分而成的两种形态正是前两次推论，那么先以自然为中项、再以精神为中项的两种形态，都是同一理性的显现。

~~~text
∀(R, S, N, F : 𝒰) (selfKnowing : R → Prop) (middleOfThird : R → S → N → Prop) (spiritPresupposed, subjectiveActivity : R → S → Prop) (natureAsExtreme, objectiveProcess : R → N → Prop) (natureMediates : F → N → Prop) (spiritMediates : F → S → Prop) (dividesInto : R → F → F → Prop) (manifestationOf : F → R → Prop) . (∀(r : R) . selfKnowing(r) ⟶ (∃(s : S) (n : N) . middleOfThird(r,s,n))) ⟶ (∀(r : R) (s : S) (n : N) . middleOfThird(r,s,n) ⟶ spiritPresupposed(r,s) ∧ natureAsExtreme(r,n)) ⟶ (∀(r : R) (s : S) (n : N) . spiritPresupposed(r,s) ⟶ natureAsExtreme(r,n) ⟶ subjectiveActivity(r,s) ∧ objectiveProcess(r,n) ∧ (∃(f, g : F) . natureMediates(f,n) ∧ spiritMediates(g,s) ∧ dividesInto(r,f,g))) ⟶ (∀(r : R) (f, g : F) . dividesInto(r,f,g) ⟶ manifestationOf(f,r) ∧ manifestationOf(g,r)) ⟶ (∀(r : R) . selfKnowing(r) ⟶ (∃(s : S) (n : N) (f, g : F) . middleOfThird(r,s,n) ∧ spiritPresupposed(r,s) ∧ subjectiveActivity(r,s) ∧ natureAsExtreme(r,n) ∧ objectiveProcess(r,n) ∧ natureMediates(f,n) ∧ spiritMediates(g,s) ∧ dividesInto(r,f,g) ∧ manifestationOf(f,r) ∧ manifestationOf(g,r)))
~~~

**范围**　第 577 节在「两种显现」后明指第 575、576 节。同一个精神和同一个自然在这次推论中各居一端，在前两次推论中分别居中。末一前提按原文把理念的自我区分理解为理性自身的显现。

## 事物的概念自身发展，这一运动也就是认识的活动

[§§236–237、243、574、577，GW 20，228–229、231、569–571 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-577>)

> diese Bewegung ebensosehr die Tätigkeit des Erkennens ist

第 237 节以方法为对各环节的知，第 243 节又称方法为内容的灵魂和概念。重读全书末尾，向前发展的是事情自身的本性即概念，这一运动同时是认识活动。

### 1104

推论　[`theMovementOfTheConceptAsKnowing`](../../PhilosophyLean/HegelLogicSystem.lean#L6889)

若自知的理念有其内容自身的运动，而这运动是内在于内容的方法，这种方法又是认识这一内容的活动，那么在自知的理念中，内容本身的发展、内在的方法和认识活动可指认作同一运动。

~~~text
∀(I, M : 𝒰) (selfKnowingIdea : I → Prop) (movementOfContent, immanentMethod, activityOfKnowing : M → I → Prop) . (∀(i : I) . selfKnowingIdea(i) ⟶ (∃(m : M) . movementOfContent(m,i))) ⟶ (∀(m : M) (i : I) . selfKnowingIdea(i) ⟶ movementOfContent(m,i) ⟶ immanentMethod(m,i)) ⟶ (∀(m : M) (i : I) . selfKnowingIdea(i) ⟶ immanentMethod(m,i) ⟶ activityOfKnowing(m,i)) ⟶ (∀(i : I) . selfKnowingIdea(i) ⟶ (∃(m : M) . movementOfContent(m,i) ∧ immanentMethod(m,i) ∧ activityOfKnowing(m,i)))
~~~

**范围**　第 237 节以方法为对诸环节的知，第 243 节称方法为内容的灵魂和概念。用这两段来读第 577 节，是这里的解释。两者怎样同属一项运动就落实在第二、三项前提上。范围限于第 236、574 节所说的自思理念。

**相关校读证明**　[Enz.lifeInTheActivityOfIntellect](../companion/Enz.md#s13)
