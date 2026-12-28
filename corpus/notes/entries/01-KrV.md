# 康德《纯粹理性批判》　逐条核读

[著述与体系](../../systems/Kant.md) · [总目](../README.md) · [数据](../readings/01-KrV.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 初版序中向更远条件的追溯

[AA IV 7](<https://www.korpora.org/Kant/aa04/007.html>)

> entfernteren Bedingungen

理性从经验中不能不用、也经受过经验检验的原理起步，循这些原理追溯到更远的条件。康德说，问题始终接续而来，照此做下去事情就始终没有做完。理性于是觉得自己不得不诉诸越出一切可能经验使用的原理。

### 0001

推论　[`farther`](../../PhilosophyLean/KantCritiques.lean#L1353)

若从起点沿条件关系走到的每一处都能再走一步，每一步又都使深度严格增加，那么给定任一自然数上界 b，走 b 加一步能到达深度超过 b 的地方。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (a : X) (d : X → ℕ) . (∀(x, y : X) . r(x, y) ⟶ d(x) < d(y)) ⟶ (∀(n : ℕ) (x : X) . Steps(r, a, n, x) ⟶ (∃(y : X) . r(x, y))) ⟶ (∀(bound : ℕ) . ∃(x : X) . Steps(r, a, bound + 1, x) ∧ bound < d(x))
~~~

**范围**　用自然数计深度、规定每步都严格增加，是对“更远”的一种量化。下一条复核康德所说的工作未完，只用到可以继续追溯。

### 0002

推论　[`furtherCondition`](../../PhilosophyLean/KantCritiques.lean#L1369)

若有限步内每个已达的条件都可以再追溯，任给 n，就能找到走 n 步到达的一项以及它的一个条件。接上这一步，便有 n 加一步的追溯。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (a : X) . (∀(n : ℕ) (x : X) . Steps(r,a,n,x) ⟶ (∃(y : X) . r(x,y))) ⟶ (∀(n : ℕ) . ∃(x, y : X) . Steps(r,a,n,x) ∧ r(x,y) ∧ Steps(r,a,n + 1,y))
~~~

**范围**　每次从已经走过的有限步接下去。这里只用条件关系和起点，未度量两个条件相隔多远。

## 矛盾透露有误，经验已无从检验这些原理

[AA IV 7](<https://www.korpora.org/Kant/aa04/007.html>)

> keinen Probirstein der Erfahrung

理性后来采用的原理显得十分可信，普通人的理性也同意。由此陷入的矛盾表明某处藏有错误。追查错误时，所用的原理都越出了经验的界限，已经不再承认经验这块试金石。康德把这一连串争执发生的领域称为形而上学。

### 0003

概念与条件　[`recourseBeyondExperience`](../../PhilosophyLean/KantCritiques.lean#L1863)

在理性后来诉诸的原理中，若确有原理在用，凡在用的都越出可能经验，越出者都不能由经验检验，那么确实用到了越出经验的原理，且其中没有一条可由经验检验。

~~~text
∀(P : 𝒰) (used, beyond, testable : P → Prop) . (∃(p : P) . used(p)) ⟶ (∀(p : P) . used(p) ⟶ beyond(p)) ⟶ (∀(p : P) . beyond(p) ⟶ ¬testable(p)) ⟶ (∃(p : P) . used(p) ∧ beyond(p)) ∧ ¬(∃(p : P) . used(p) ∧ testable(p))
~~~

**范围**　只取后来诉诸的这一组。若把起初一直在经验中得到验证的原理也包括进来，第二个前提就不合原文。

### 0004

推论　[`errorFromContradiction`](../../PhilosophyLean/KantCritiques.lean#L1876)

若从同一批前提可以分别推出一项断言及其否定，那么对每种赋值，这批前提里至少有一项在该赋值下为假。

~~~text
∀(W : 𝒰) (base : (W → Prop) → Prop) (p : W → Prop) . Argument(base,p) ⟶ Argument(base,λ(w : W) . ¬p(w)) ⟶ (∀(w : W) . ∃(q : W → Prop) . base(q) ∧ ¬q(w))
~~~

**范围**　康德说从矛盾看出某处藏有错误。这里把推理限于取前提和用条件句作分离推理，因而能把错误追到前提中。量词次序允许出错的前提随赋值而变。

## 改换术语后仍作形而上学断言

[AA IV 8](<https://www.korpora.org/Kant/aa04/008.html>)

> vorgebliche Indifferentisten

康德写自称漠视形而上学的人，连学校里的术语都换成了通俗的说法。他的判断带有一个限定。只要他们还进行思考，就免不了重新作出自己声称鄙弃的那类断言。

### 0005

概念与条件　[`popularDiction`](../../PhilosophyLean/KantCritiques.lean#L2261)

若自称漠视形而上学的人只要思考就会作出某项形而上学断言，那么其中改换了术语又完全没有作出这类断言的人，就不满足仍在思考这一条件。

~~~text
∀(A, C : 𝒰) (professes, thinks, rewords : A → Prop) (asserts : A → C → Prop) (metaphysical : C → Prop) . (∀(a : A) . professes(a) ⟶ thinks(a) ⟶ (∃(c : C) . asserts(a,c) ∧ metaphysical(c))) ⟶ (∀(a : A) . professes(a) ⟶ rewords(a) ⟶ ¬(∃(c : C) . asserts(a,c) ∧ metaphysical(c)) ⟶ ¬thinks(a))
~~~

**范围**　这是把原文的条件反推一次。康德关于思考的判断列在前提中。换用通俗说法不会解除这项条件，推论也用不着规定他会作出哪条断言。

## 同一原理对理性全部任务的适用

[AA IV 10, III 15](<https://www.korpora.org/Kant/aa04/010.html>)

> eine einzige metaphysische Aufgabe

初版序先说明本书力求详尽，每项形而上学任务都应得到解答或至少取得解答的钥匙。纯粹理性是一个统一体，若它的原理连一项自然提出的任务都不足以应付，处理其余各项也就没有充分的可靠性。再版序用有机体比拟各部分为彼此而在，要求在理性的整个运用中考察一个原理。

### 0006

推论　[`reliabilityAcrossTasks`](../../PhilosophyLean/KantCritiques.lean#L2271)

考察同一原理。若它在任何一项理性任务上的充分可靠性都要求它足以应付全部任务，那么只要有一项不能应付，它就不能在任何一项上得到充分信赖。

~~~text
∀(Q : 𝒰) (task, adequate, reliable : Q → Prop) . (∀(q : Q) . task(q) ⟶ reliable(q) ⟶ (∀(r : Q) . task(r) ⟶ adequate(r))) ⟶ (∃(r : Q) . task(r) ∧ ¬adequate(r)) ⟶ (∀(q : Q) . task(q) ⟶ ¬reliable(q))
~~~

**范围**　把康德诉诸理性的统一性所作的判断列为首项条件。充分可靠性在此要求能应付其余任务，结论仍容许某一具体解答碰巧正确。

## 先天认识所要求的确实性

[AA IV 11](<https://www.korpora.org/Kant/aa04/011.html>)

> schlechthin nothwendig

在批判中，康德连貌似假说的东西都要排除。每一项要求先天地确立的认识都要求被视为绝对必然。规定全部先天知识的研究本身还要给出这种确实性的准绳。

### 0007

概念与条件　[`licenseTest`](../../PhilosophyLean/KantCritiques.lean#L1945)

在这里规定的证明树中，每条获准的原理都必然，恰好等于每棵不依赖经验的证明树中各步都必然。逆向推理把一条原理单独作一棵树。

~~~text
∀(W : 𝒰) (w : W) (L : (W → Prop) → Prop) . (∀(p : W → Prop) . L(p) ⟶ Necessary(p)) ↔ (∀(p : W → Prop) (t : Ground(w, L, p)) . Independent(t) ⟶ RequiredThroughout(t))
~~~

**范围**　这里用一切赋值下成立表示必然性。树的构造已限定推理种类，原理获准的根据仍须逐条说明。

## 先验演绎的两面与本书的主旨

[AA IV 11–12](<https://www.korpora.org/Kant/aa04/011.html>)

> objective Gültigkeit

客观的演绎要说明纯粹知性概念的先天客观有效性。主观的演绎考察纯粹知性自身的可能和它所依据的认识能力。批判的主要任务在于认清知性和理性独立于经验所能认识的内容及范围。即使读者未被主观的演绎充分说服，康德仍认为初版第 92 至 93 页的论述单独就能给客观的演绎以充分力量。

### 0008

推论　[`objectiveGrounds`](../../PhilosophyLean/KantCritiques.lean#L2293)

若仅凭一组根据就有对客观有效性的论证，而这组根据在读者仍接受的前提中全部保留，那么从保留的前提仍能推出客观有效性。

~~~text
∀(W : 𝒰) (grounds, retained : (W → Prop) → Prop) (validity : W → Prop) . Argument(grounds,validity) ⟶ (∀(p : W → Prop) . grounds(p) ⟶ retained(p)) ⟶ Argument(retained,validity)
~~~

**范围**　这里逐步保留一份给定论证。初版第 92 至 93 页足以独立支持客观演绎，是康德在序中作的判断，列作推论的出发点。

## 批判列出的原理与体系尚待搜集的派生概念

[AA IV 13–14](<https://www.korpora.org/Kant/aa04/014.html>)

> nach und nach aufgesucht

康德认为有可能在不长的时间内完成形而上学。他预告《自然的形而上学》时说，批判已经列出体系所需的全部原理，体系要详备还须找齐派生概念。这些概念事先无法悉数估定，须陆续寻得。概念的分析也要做到批判中综合所达到的详尽程度。

### 0009

推论　[`derivedConcepts`](../../PhilosophyLean/KantCritiques.lean#L2282)

若原理已经列全，体系的完备又要求列全派生概念，那么只要还有派生概念遗漏，体系就不完备，而且有一项缺漏的派生概念不属于原理。

~~~text
∀(C : 𝒰) (principle, derived, listed : C → Prop) (complete : Prop) . (∀(c : C) . principle(c) ⟶ listed(c)) ⟶ (complete ⟶ (∀(c : C) . derived(c) ⟶ listed(c))) ⟶ (∃(c : C) . derived(c) ∧ ¬listed(c)) ⟶ ¬complete ∧ (∃(c : C) . derived(c) ∧ ¬listed(c) ∧ ¬principle(c))
~~~

**范围**　把原理和概念合在一份目录里，检验尚有遗漏的阶段。逐一搜寻需要多少步，康德没有给出数目。

## 形而上学研究的停滞、折返与分歧

[AA III 7, III 11](<https://www.korpora.org/Kant/aa03/007.html>)

> in Stecken geräth

康德从一门学问取得的成效判断它是否踏上科学的可靠道路。准备良久而临到目的便停滞，为接近目的又须屡次折返另寻他路，合作者始终不能就共同的做法达成一致，这些都是他列出的征候。到第 11 页，他把这些话用在形而上学上。连最寻常的经验所证实的法则，理性试图先天地洞察它们时也一再受阻。

### 0010

推论　[`metaphysicalStandstill`](../../PhilosophyLean/KantCritiques.lean#L1969)

若停滞、屡次折返和无法议定共同做法中任一项足以排除已走上可靠道路，形而上学研究又出现了停滞或屡次折返，就可断定它还没有走上这条路。

~~~text
∀(S : 𝒰) (stalls, retraces, divided, secure : S → Prop) (metaphysics : S) . (∀(s : S) . stalls(s) ∨ retraces(s) ∨ divided(s) ⟶ ¬secure(s)) ⟶ (stalls(metaphysics) ∨ retraces(metaphysics)) ⟶ ¬secure(metaphysics)
~~~

**范围**　仅用屡次折返已可推出判断。第 11 页还说拥护者对断言意见相左。把断言上的分歧进一步当成做法上的分歧，需要另加说明。

## 再版序用无条件者检验考察对象的方式

[AA III 13–14](<https://www.korpora.org/Kant/aa03/013.html>)

> dieselben Gegenstände

感官和知性所认识的经验对象，还可以就其自身来思考。理性要求对一切有条件者有无条件者，从而要求条件系列完整。若把经验认识所及的规定直接当作事物自身的规定，康德说无条件者就无法无矛盾地被思考。若对象作为现象须合于我们的表象方式，这一冲突便可消除。无条件者须在事物就其自身而言的方面寻找。

### 0011

概念与条件　[`distinctionOfStandpoints`](../../PhilosophyLean/KantCritiques.lean#L2304)

若就事物自身而言有无条件者，而就我们认识事物的方式而言没有，那么有同一对象，在前一考察下可以如此规定，在后一考察下不可以。因此不能把这项规定从前者一概移到后者。

~~~text
∀(X : 𝒰) (asKnown, inItself : X → Prop) . (∃(x : X) . inItself(x)) ⟶ (∀(x : X) . ¬asKnown(x)) ⟶ (∃(x : X) . inItself(x) ∧ ¬asKnown(x)) ∧ ¬(∀(x : X) . inItself(x) ⟶ asKnown(x))
~~~

**范围**　两个谓词都说无条件者在相应考察下可否见于该对象。康德提出的归属放在前提中，推演只检验把这项规定照搬到经验对象上的后果。

## 给自身存在定时所需要的持存者

[AA III 23–25](<https://www.korpora.org/Kant/aa03/023.html>)

> beharrlichen Vorstellung

康德在驳斥唯心论的补正中说，内在的规定根据都是表象。要规定这些表象的更替，还需要同它们有别的持存者。表象本身可以十分多变，所表象的却是某个持存者。这里的起点是内经验中对自己在时间中存在的意识。至于给定的哪些直观确有外部对象与之相应，还要在各个场合依经验的规则判断。

### 0012

推论　[`permanenceForDating`](../../PhilosophyLean/KantCritiques.lean#L2316)

若自身存在已在时间中得到规定，这又要求知觉到某个作为定时根据的持存者，且充当这一根据者或在内或在外，在内的规定根据全是表象，而定时所需的持存者有别于一切表象，就有一个现实的、有空间和时间规定的对象。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (standard, inner, representation : R → Prop) (dated : Prop) . dated ⟶ (dated ⟶ (∃(x : R) . perceived(p,x) ∧ standard(x))) ⟶ (∀(x : R) . standard(x) ⟶ inner(x) ∨ outer(s,x)) ⟶ (∀(x : R) . inner(x) ⟶ representation(x)) ⟶ (∀(x : R) . standard(x) ⟶ ¬representation(x)) ⟶ (∃(x : R) . Actual(p,x) ∧ spatial(s,x) ∧ temporal(s,x))
~~~

**范围**　持存者与一切表象有别，取自康德这条注释的后段。内外两类穷尽是重建明列的条件。结论只断定有这样的对象。

## 经验唤起认识能力

[AA III 27](<https://www.korpora.org/Kant/aa03/027.html>)

> durch sinnliche Eindrücke bloß veranlaßt

对象触动感官，产生表象，也使知性开始比较、联结和分开这些表象。就时间说，认识从经验开始。康德在此留下了一种须再考察的可能。经验认识本身也许由印象供给的材料和认识能力自身提供的成分合成。要在其中辨出后一成分，还须长期练习。

### 0013

概念与条件　[`contributionOfTheFaculty`](../../PhilosophyLean/KantCritiques.lean#L54)

若认识在时间上从经验开始，其中有认识能力自己提供的成分，这样的成分又不是从印象接受的，那么认识从经验开始，而其中并非一切成分都从印象取得。

~~~text
∀(C : 𝒰) (part, supplied, received : C → Prop) (begins : Prop) . begins ⟶ (∃(c : C) . part(c) ∧ supplied(c)) ⟶ (∀(c : C) . supplied(c) ⟶ ¬received(c)) ⟶ begins ∧ ¬(∀(c : C) . part(c) ⟶ received(c))
~~~

**范围**　康德在这里说有这种可能。认识能力确有自己的贡献，在式中列为假定，印象引起它活动这一点保留在对“自己提供”的解释中。

## 掏空屋基与预见房屋倒塌

[AA III 28](<https://www.korpora.org/Kant/aa03/028.html>)

> das Fundament seines Hauses untergrub

掏空屋基的人用不着等房子真塌就知道它会倒。物体有重量，撤去支撑就会落下，这条一般规则却要先从经验知道。康德借此收紧先天一词的用法，要求独立于一切经验。

### 0014

例证　[`collapseWithoutWaiting`](../../PhilosophyLean/KantCritiques.lean#L80)

存在一份预见房屋倒塌的推导，其中每项观察前提都能同倒塌这一判断区分开，整份推导仍然依赖经验。

~~~text
∃(t : Ground(⟨true, true⟩, λ(_x : 𝔹 × 𝔹 → Prop) . ⊥, λ(b : 𝔹 × 𝔹) . π₂(b) = true)) . AvoidsObservation(t, λ(b : 𝔹 × 𝔹) . π₂(b) = true) ∧ ¬Independent(t)
~~~

**范围**　第一项记录失去支撑，第二项记录倒塌。物体的重量在经验规则中略写。逐一检查观察前提，要求每项都在某个赋值下同预见的结论真值不同。

**相关校读证明**　[KrV.predictionWithoutSeeing](../companion/KrV.md#s1) · [KrV.rootOnly](../companion/KrV.md#s2)

## 由结论追溯根据的必然性

[AA III 28–29](<https://www.korpora.org/Kant/aa03/028.html>)

> Nothwendigkeit gedacht

康德把判断同时被思为必然列为先天认识的标志，随即又说到所依据的命题本身也必须作为必然命题而有效。这里把所依据的命题一直追到证明的起点。

### 0015

概念与条件　[`sourceCriterion`](../../PhilosophyLean/KantCritiques.lean#L103)

若每条获准原则在一切许可情形中为真，对任一给定证明，步步必然恰等于全树不含观察叶。

~~~text
∀(W : 𝒰) (w : W) (L : (W → Prop) → Prop) (p : W → Prop) . (∀(q : W → Prop) . L(q) ⟶ Necessary(q)) ⟶ (∀(t : Ground(w, L, p)) . RequiredThroughout(t) ↔ Independent(t))
~~~

**范围**　观察叶按构造带有可以不真的情形。若容许仅凭观察也能直接确立必然命题，排除这类叶的论证须改写。

### 0016

推论　[`necessaryGroundsOfInference`](../../PhilosophyLean/KantCritiques.lean#L128)

若一次分离推理中，从结论到各层前提都必然，那么结论必然，小前提和大前提的证明也都不依赖观察。

~~~text
∀(W : 𝒰) (w : W) (L : (W → Prop) → Prop) (p, q : W → Prop) (m : Ground(w,L,p)) (h : Ground(w,L,λ(v : W) . p(v) ⟶ q(v))) . RequiredThroughout(infer(m,h)) ⟶ Necessary(q) ∧ Independent(m) ∧ Independent(h)
~~~

**范围**　这一步只用观察所据的判断容许例外，因而可以去掉前一条等价式对原理许可表的要求。

## 从所见无例外到严格普遍性的限定

[AA III 29](<https://www.korpora.org/Kant/aa03/029.html>)

> comparative Allgemeinheit

归纳给出的比较普遍性只及于迄今所观察到的情形。把在多数场合有效的判断扩为适用于一切情形，康德举“一切物体都有重量”为例。他所说的严格普遍性连例外的可能性也排除。

### 0017

反例　[`sampleLimit`](../../PhilosophyLean/KantCritiques.lean#L195)

任给 n，都能选一个性质，使从零到 n 整段满足它，却并非所有自然数都满足。

~~~text
∀(n : ℕ) . ∃(p : ℕ → Prop) . (∀(i : ℕ) . i ≤ n ⟶ p(i)) ∧ ¬(∀(i : ℕ) . p(i))
~~~

**范围**　性质可以随 n 改选。下一项就落空是证明选择的见证，结论只要求全称不成立。

### 0018

推论　[`comparativeGenerality`](../../PhilosophyLean/KantCritiques.lean#L202)

若已观察的实例全合规则，且确有可能的例外，就有未曾观察到的可能例外，规则也不适用于所有可能实例。

~~~text
∀(X : 𝒰) (observed, possible, holds : X → Prop) . (∀(x : X) . observed(x) ⟶ holds(x)) ⟶ (∃(x : X) . possible(x) ∧ ¬holds(x)) ⟶ (∃(x : X) . possible(x) ∧ ¬observed(x) ∧ ¬holds(x)) ∧ ¬(∀(x : X) . possible(x) ⟶ holds(x))
~~~

**范围**　可能有例外是这条推论的条件。这里没有替康德断言已经找到无重量的物体。

### 0019

概念与条件　[`strictGenerality`](../../PhilosophyLean/KantCritiques.lean#L187)

对每个给定对象若都可由双重否定回到肯定，则没有任何许可情形能给出反例，当且仅当在每一情形里所有给定对象都符合要求。

~~~text
∀(W, X : 𝒰) (given, holds : W → X → Prop) . (∀(v : W) (x : X) . given(v, x) ⟶ ¬(¬holds(v, x)) ⟶ holds(v, x)) ⟶ (NoException(given, holds) ↔ Necessary(λ(v : W) . ∀(x : X) . given(v, x) ⟶ holds(v, x)))
~~~

**范围**　稳定性只要求在给定的实例上成立。由无反例回到逐例肯定才用到它。

### 0020

推论　[`strictSource`](../../PhilosophyLean/KantCritiques.lean#L219)

若逐例可消去双重否定、无可能反例，且当前证明各层根据都必然，就能排除这棵树对观察叶的依赖。

~~~text
∀(W, X : 𝒰) (w : W) (L : (W → Prop) → Prop) (given, holds : W → X → Prop) (t : Ground(w, L, λ(v : W) . ∀(x : X) . given(v, x) ⟶ holds(v, x))) . (∀(v : W) (x : X) . given(v, x) ⟶ ¬(¬holds(v, x)) ⟶ holds(v, x)) ⟶ NoException(given, holds) ⟶ GroundsNecessary(t) ⟶ Independent(t)
~~~

**范围**　先把全称结论本身判为必然，再连同根据检查。只知道没有例外仍少后一项。

## “每一变化都有原因”在导论前两节中的用法

[AA III 28–29](<https://www.korpora.org/Kant/aa03/028.html>)

> eine jede Veränderung hat ihre Ursache

第一节称这条命题为先天的，又因变化概念取自经验而称它不纯。第二节列举必然而严格普遍、因而纯粹的先天判断，除数学外又举变化必有原因。后一段特别说明原因概念含有联系的必然性和规则的严格普遍性。两段中“纯粹”一词的用法有张力。这里分别记下证明的根据和变化概念的来源。

### 0021

推论　[`restrictLaw`](../../PhilosophyLean/KantCritiques.lean#L153)

给定一般因果律和把变化归入该律的两份证明。若所有必然命题都获准使用，便能构造一份“每个变化都有原因”的证明。它独立于经验，当且仅当两份证明都独立。无论怎样判定概念有无经验成分，它纯粹当且仅当两份证明都独立且概念不含经验成分。

~~~text
∀(W : 𝒰) (w : W) (L : (W → Prop) → Prop) (X : 𝒰) (rule, change, caused : W → X → Prop) (law : Ground(w, L, applies(rule, caused))) (inc : Ground(w, L, applies(change, rule))) . (∀(q : W → Prop) . Necessary(q) ⟶ L(q)) ⟶ (∃(t : Ground(w, L, applies(change, caused))) . (Independent(t) ↔ Independent(law) ∧ Independent(inc)) ∧ (∀(e : Prop) . Pure(t, e) ↔ (Independent(law) ∧ Independent(inc)) ∧ ¬e))
~~~

**范围**　说的是按这一路径造出的证明。若有别的路径，不能据此断言它也必须使用这两份根据。

### 0022

概念与条件　[`alterationIsEmpirical`](../../PhilosophyLean/KantCritiques.lean#L171)

若“每一变化都有原因”的推导独立于经验，而变化概念取自经验，那么这份推导独立于经验，所论判断按第一节的标准仍不纯粹。

~~~text
∀(W, X : 𝒰) (w : W) (L : (W → Prop) → Prop) (change, caused : W → X → Prop) (t : Ground(w,L,applies(change,caused))) (empiricalChange : Prop) . Independent(t) ⟶ empiricalChange ⟶ Independent(t) ∧ ¬Pure(t,empiricalChange)
~~~

**范围**　经验成分的有无由康德对变化概念的说明给定。这里没有给第二节所用的“纯粹”另定含义。

## 撇开物体的经验性状以后留下的空间

[AA III 30](<https://www.korpora.org/Kant/aa03/030.html>)

> so bleibt doch der Raum übrig

依次从物体的经验概念中撇开颜色、硬或软、重量，甚至不可入性。康德说，物体现在完全消失了，它所占的空间却仍然留下，无法一并撇开。

### 0023

推论　[`residue`](../../PhilosophyLean/KantCritiques.lean#L1382)

若清单中每个抽去特征的操作都保持指定性质，那么从有此性质的起点顺次做完整份有限清单，末了还保有它。

~~~text
∀(X : 𝒰) (P : X → Prop) (edits : List(X → X)) . (∀(f : X → X) . f ∈ edits ⟶ (∀(x : X) . P(x) ⟶ P(f(x)))) ⟶ (∀(x : X) . P(x) ⟶ P(strip(edits, x)))
~~~

**范围**　要用在空间上，正得先说明为什么每一次都能留下空间。列出抽去的性质本身没有给出这种保证。

### 0024

推论　[`spaceAfterAbstraction`](../../PhilosophyLean/KantCritiques.lean#L1394)

起初表象物体和它占有的空间。若每个抽去性状的操作都保留空间，末了物体已经消失，那么所得表象中有空间而无物体。因此，凡表象空间就一并表象物体这一全称式不成立。

~~~text
∀(R : 𝒰) (body, space : R → Prop) (edits : List(R → R)) (r : R) . body(r) ⟶ space(r) ⟶ (∀(f : R → R) . f ∈ edits ⟶ (∀(u : R) . space(u) ⟶ space(f(u)))) ⟶ ¬body(strip(edits,r)) ⟶ space(strip(edits,r)) ∧ ¬body(strip(edits,r)) ∧ ¬(∀(u : R) . space(u) ⟶ body(u))
~~~

**范围**　用这串操作的实际结果作见证。空间不能随这些性状一并撇开，是康德在这一段的判断。

## 康德对休谟的习惯说的评议

[AA III 29](<https://www.korpora.org/Kant/aa03/029.html>)

> Gewohnheit

康德在这里述及休谟。某件事常同前一件事相伴，我们便养成把相应表象联系起来的习惯。康德认为，若这样交代原因概念的全部来源，得到的只是主观的必然性，概念所包含的因果联系的必然性与规则的严格普遍性都会丧失。

### 0025

反例　[`habitualLink`](../../PhilosophyLean/KantCritiques.lean#L1954)

任给一个有限的观察范围，都有两种历程，在这段里次次相随，往后也同样一直有所期待，却有一条历程里始终相随，另一条里有例外。

~~~text
∀(n : ℕ) . ∃(follows, expect : 𝔹 → ℕ → Prop) . (∀(b : 𝔹) (i : ℕ) . i ≤ n ⟶ follows(b, i)) ∧ (∀(b : 𝔹) (i : ℕ) . expect(b, i)) ∧ ¬Settled(λ(u, v : 𝔹) . (∀(i : ℕ) . i ≤ n ⟶ (follows(u, i) ↔ follows(v, i))) ∧ (∀(i : ℕ) . expect(u, i) ↔ expect(v, i)), λ(b : 𝔹) . ∀(i : ℕ) . follows(b, i))
~~~

**范围**　把期待延长到此后每一次，仍然没有规定它总会兑现。这里检验的是康德所述的习惯说。例中的两条历程是对严格普遍性的检验。

## 经验的确实性与最初的原理

[AA III 29–30](<https://www.korpora.org/Kant/aa03/030.html>)

> ihre Gewißheit

康德在举例之后补充了一个可以继续展开的论证。若经验所遵循的规则一再追溯都来自经验，也就全是偶然的，经验本身的确实性就无从取得。他在这里仅提示先天原理对于经验可能性的必要性。

### 0026

推论　[`necessaryLeaf`](../../PhilosophyLean/KantCritiques.lean#L2336)

若这棵证明树的结论在所有许可情形中都成立，沿每次推理的条件句一侧回溯，终能找到一项获准且必然的叶端原则。

~~~text
∀(W : 𝒰) (w : W) (L : (W → Prop) → Prop) (p : W → Prop) (t : Ground(w, L, p)) . Necessary(p) ⟶ (∃(q : W → Prop) . MajorLeaf(t, q) ∧ L(q) ∧ Necessary(q))
~~~

**范围**　此处把确实性按必然性处理。若后件必然，以它为后件的条件句也必然。小前提仍可来自观察，所得只及于这条回溯路线。

## 把对象想成实体或依附于实体

[AA III 30](<https://www.korpora.org/Kant/aa03/030.html>)

> einer Substanz anhängend

从任一对象的经验概念中，撇开一切由经验教给我们的属性。无论对象是不是物体，康德说，我们仍须把它想成实体或依附于实体。括注又说，这个概念所含的规定比一般对象的概念更多。他把这种不得不如此思想的必然性用作判断概念先天来源的根据。

### 0027

概念与条件　[`roleCriterion`](../../PhilosophyLean/KantCritiques.lean#L1897)

先为每一项指定承载者。每项或承载自身，或依附于另一自载者，当且仅当再取一次承载者总得到同一项。

~~~text
∀(X : 𝒰) (s : X → X) . (∀(x : X) . substanceRole(s, x)) ↔ (∀(x : X) . s(s(x)) = s(x))
~~~

**范围**　固定点在这里表示自载。把实体解释为指定函数的固定点，尚未处理实体在时间中的持存。

### 0028

概念与条件　[`bearerOfDependent`](../../PhilosophyLean/KantCritiques.lean#L1910)

按这套承载关系，若某项符合上述规定而不承载自身，它就有一项与自己相异、且承载自身的承载者。

~~~text
∀(X : 𝒰) (s : X → X) (x : X) . substanceRole(s,x) ⟶ s(x) ≠ x ⟶ (∃(y : X) . s(x) = y ∧ y ≠ x ∧ s(y) = y)
~~~

**范围**　康德说依附于实体。用函数给每一项指定一个承载者是这里的表示办法。

### 0029

推论　[`retainRole`](../../PhilosophyLean/KantCritiques.lean#L1919)

若某项的承载者自载，且清单上每种操作都能同取承载者交换次序，那么抽去经验属性后，该项仍在自载或依附的两种角色之中。

~~~text
∀(X : 𝒰) (s : X → X) (edits : List(X → X)) . (∀(f : X → X) . f ∈ edits ⟶ (∀(y : X) . s(f(y)) = f(s(y)))) ⟶ (∀(x : X) . s(s(x)) = s(x) ⟶ substanceRole(s, strip(edits, x)))
~~~

**范围**　交换次序不影响结果是为推演补入的充分条件。它允许承载者的表象也随之简化，还允许依附者的表象同承载者的表象合并。

### 0030

推论　[`unavoidableRole`](../../PhilosophyLean/KantCritiques.lean#L1933)

若在每一种许可的对象表象中都须作出上述规定，又承认不存在能省去这项规定的对象表象足以说明该概念有先天来源，便能得出这个来源判断。

~~~text
∀(X : 𝒰) (s : X → X) (objects : X → Prop) (aPriori : Prop) . (∀(x : X) . objects(x) ⟶ substanceRole(s,x)) ⟶ ((¬(∃(x : X) . objects(x) ∧ ¬substanceRole(s,x))) ⟶ aPriori) ⟶ aPriori
~~~

**范围**　对象的范围在这里及于思考对象的各种可能方式。康德从概念强加于我们的必然性推出先天来源，第二项前提把这一步明写出来。仅看做过的有限次抽离还用不到这项前提。

## 对物体概念的分析

[AA III 34–35](<https://www.korpora.org/Kant/aa03/034.html>)

> alle Körper sind ausgedehnt

在「一切物体都有广延」中，要找出谓词，只须使自己意识到已经在物体概念里想到的杂多。康德说，在诉诸经验以前，判断所需的条件已经在概念里了。接着他把不可入性和形状也列在这些标志之中。重量没有包含在内。

### 0031

推论　[`analysisOfBody`](../../PhilosophyLean/KantCritiques.lean#L2349)

物体概念中已含广延而未含重量。若每步分析只取输入中已有的标志，则无论做多少个有限步骤，广延原可从概念中取得，分析所得的每个标志也都在原概念中，故结果中没有重量。

~~~text
∀(M : 𝒰) (body : M → Prop) (extension, weight : M) . body(extension) ⟶ ¬body(weight) ⟶ (∀(steps : List((M → Prop) → M → Prop)) . (∀(f : (M → Prop) → M → Prop) . f ∈ steps ⟶ (∀(d : M → Prop) . Fits(f(d), d))) ⟶ body(extension) ∧ Fits(strip(steps, body), body) ∧ ¬strip(steps, body, weight))
~~~

**范围**　把分析写成对标志的选取。广延原已包含是前提，公式没有要求每次选取都选中广延。

## 在同一经验中把重量加给物体概念

[AA III 34–35](<https://www.korpora.org/Kant/aa03/035.html>)

> die Schwere jederzeit verknüpft

物体概念是从经验抽取的。回看这同一经验时，康德发现重量总同上列标志相联。他据此把重量作为谓词综合地加给物体。这里说的「总是」仍限于经验，紧接着康德称这种归属为偶然的。随后他转入先天综合判断，指出那里缺少这一凭借。

### 0032

推论　[`weightInExperience`](../../PhilosophyLean/KantCritiques.lean#L248)

设物体概念未含重量，经验中有具备该概念全部标志的呈现，而且凡具备这些标志的呈现都伴有重量。则有一项呈现把这些标志和重量合在一起，每一项这样的呈现都有原概念之外的标志。

~~~text
∀(M, E : 𝒰) (body : M → Prop) (weight : M) (given : E → M → Prop) . ¬body(weight) ⟶ (∃(e : E) . Fits(body, given(e))) ⟶ (∀(e : E) . Fits(body, given(e)) ⟶ given(e, weight)) ⟶ (∃(e : E) . Fits(body, given(e)) ∧ given(e, weight)) ∧ (∀(e : E) . Fits(body, given(e)) ⟶ ¬Fits(given(e), body))
~~~

**范围**　在同一经验中总伴有重量出自康德的叙述，在式中作前提。量词限于所考察的经验，未断定二者必然相属。

## 思维经由直观关联对象

[AA IV 29](<https://www.korpora.org/Kant/aa04/029.html>)

> zuletzt auf Anschauungen

直观直接关联对象。对象须被给予，人的感性在受触动时取得表象，知性则以概念思对象。康德由人没有别的方式得到对象，说明思维无论直接还是迂回，最终都须关联直观。

### 0033

概念与条件　[`referenceThroughIntuition`](../../PhilosophyLean/KantCritiques.lean#L2715)

沿一条路径逐层追溯其与对象的关系，最终归到末端直观。按此规定，路径关联某对象，当且仅当末端直观给出该对象。

~~~text
∀(I, M, O : 𝒰) (gives : I → O → Prop) (q : Route(I, M)) (o : O) . refersThrough(gives, q, o) ↔ gives(terminus(q), o)
~~~

**范围**　路径的构造须从直观起步，每层中介沿用下一层同对象的关系。归纳消去各层中介。人只能由感性得到对象是康德采用这一路径的理由，未从路径的构造推出。

**相关校读证明**　[KrV.reachesIntuition](../companion/KrV.md#s3) · [KrV.endlesslyMediated](../companion/KrV.md#s4) · [KrV.allMediations](../companion/KrV.md#s10)

## 把感性单独取出，再从经验直观中分离感觉

[AA IV 30–31](<https://www.korpora.org/Kant/aa04/031.html>)

> zuerst die Sinnlichkeit

康德先列出物体表象中的实体、力、可分性等知性所思的内容，又列出不可入性、硬度、颜色等属于感觉的内容。撇开这些，留下广延和形状。他随后依次写出两步操作，第一步留下经验直观，第二步留下纯直观和现象的单纯形式。

### 0034

概念与条件　[`twoStageIsolation`](../../PhilosophyLean/KantCritiques.lean#L2741)

先去掉知性所思的概念内容，再去掉感觉材料，两栏都空，形式仍如原来。对所得结果重做两步，结果不变。

~~~text
∀(C, M, F : 𝒰) (p : Presentation(C, M, F)) . conceptual(isolatePure(p)) = none ∧ sensibleMatter(isolatePure(p)) = none ∧ form(isolatePure(p)) = form(p) ∧ isolatePure(isolatePure(p)) = isolatePure(p)
~~~

**范围**　把形式单列为一个字段，预先规定它在这两步中保留。重复操作的效果是模型的附带性质。第 324 条另查交换次序的结果。

### 0324

辅助引理　[`removalOrder`](../../PhilosophyLean/KantCritiques.lean#L2749)

先清除概念再清除感觉，与先清除感觉再清除概念，所得记录相同。

~~~text
∀(C, M, F : 𝒰) (p : Presentation(C, M, F)) . removeSensation(removeConcept(p)) = removeConcept(removeSensation(p))
~~~

**范围**　这是两项操作各改一栏带来的性质。康德给出的次序见第 34 条。

## 初版注中鉴赏判断对品评规则的检验

[AA IV 30](<https://www.korpora.org/Kant/aa04/030.html>)

> den eigentlichen Probirstein

初版注说，鲍姆加登希望把对美的批判性品评置于理性原则之下，使其规则成为科学。康德把这些规则的来源归于经验，据此否认它们能充当鉴赏判断须遵循的先天法则。他接着以鉴赏判断为检验这些规则是否正确的试金石。

### 0035

概念与条件　[`tasteTestsRule`](../../PhilosophyLean/KantCritiques.lean#L2757)

设这条规则出自经验，来自经验的规则不能充当先天法则，正确的规则须经得起所涉鉴赏判断的检验。于是该规则不能充当先天法则。若有一项鉴赏判断使它未通过检验，就不能说它正确。

~~~text
∀(R, J : 𝒰) (empirical, priorLaw, correct : R → Prop) (test : J → R → Prop) (r : R) . empirical(r) ⟶ (∀(u : R) . empirical(u) ⟶ ¬priorLaw(u)) ⟶ (∀(u : R) . correct(u) ⟶ (∀(j : J) . test(j, u))) ⟶ ¬priorLaw(r) ∧ ((∃(j : J) . ¬test(j, r)) ⟶ ¬correct(r))
~~~

**范围**　用必要条件解释「试金石」。后一项推论带有条件，原注没有列举一条受检失败的规则。

## 表象外部对象所预设的空间

[AA IV 32](<https://www.korpora.org/Kant/aa04/032.html>)

> in verschiedenen Orten

把某些感觉关涉到我之外的东西，已经把东西表象在与我不同的位置。把感觉表象为彼此外在，也已把它们安置在不同位置。空间表象因而是外部经验的条件。康德继而说，尽可设想空间中没有对象，却无法表象没有空间。

### 0036

概念与条件　[`spaceObjectAsymmetry`](../../PhilosophyLean/KantCritiques.lean#L2767)

若凡表象外部对象的场合都表象空间，又可以表象空间而不表象其中有对象，就不能表象外部对象而没有空间，也不能说一表象空间就表象了其中的对象。

~~~text
∀(W : 𝒰) (outer, spatial : W → Prop) . (∀(w : W) . outer(w) ⟶ spatial(w)) ⟶ (∃(w : W) . spatial(w) ∧ ¬outer(w)) ⟶ ¬(∃(w : W) . outer(w) ∧ ¬spatial(w)) ∧ ¬(∀(w : W) . spatial(w) ⟶ outer(w))
~~~

**范围**　量词遍及可表象的情形。两个前提来自这一页的第二点。第一点从位置的不同说明空间表象须已在场。

## 许多空间作为同一空间的限制

[AA IV 32–33](<https://www.korpora.org/Kant/aa04/033.html>)

> lediglich auf Einschränkungen

谈到许多空间时，所说的只是同一个包罗一切的空间的部分。康德随即说明，不能让这些部分先于那一个空间而由它们合成空间。部分只能在它里面被思，空间中的杂多和一般的空间概念都以限制为根据。

### 0037

概念与条件　[`thinkingRestrictedSpaces`](../../PhilosophyLean/KantCritiques.lean#L2778)

给定同一个空间。若每次思及它的任一部分都须表象这个空间，那么在思及某一部分的每一次活动中，这个空间都已被表象。没有哪次活动能思及部分却不表象这个空间。

~~~text
∀(A, S : 𝒰) (thinks : A → S → Prop) (part : S → Prop) (space : S) . (∀(a : A) (p : S) . part(p) ⟶ thinks(a, p) ⟶ thinks(a, space)) ⟶ (∀(a : A) . (∃(p : S) . part(p) ∧ thinks(a, p)) ⟶ thinks(a, space)) ∧ ¬(∃(a : A) (p : S) . part(p) ∧ thinks(a, p) ∧ ¬thinks(a, space))
~~~

**范围**　全体在表象上的优先性取自原段。把同一个空间放在量化各部分之前，使每个部分所依赖的全体保持同一。式中没有给心理活动排时间顺序。

## 空间作为给定的无限量

[AA IV 33](<https://www.korpora.org/Kant/aa04/033.html>)

> Grenzenlosigkeit im Fortgange der Anschauung

初版第五点先说空间被表象为给定的无限量。一尺和一肘尺共用的一般空间概念，单凭它还规定不了量。康德随即说，倘若直观的进展没有无界性，关系概念本身也不会带有这种无限性的原理。

### 0038

概念与条件　[`noFinalSpatialBound`](../../PhilosophyLean/KantCritiques.lean#L2788)

若直观进展中达到的每一界限都可由另一可达界限越过，就没有一个可达界限使得所有可达界限都无法越过它。

~~~text
∀(B : 𝒰) (bound : B → Prop) (beyond : B → B → Prop) . (∀(b : B) . bound(b) ⟶ (∃(c : B) . bound(c) ∧ beyond(c, b))) ⟶ ¬(∃(b : B) . bound(b) ∧ (∀(c : B) . bound(c) ⟶ ¬beyond(c, b)))
~~~

**范围**　取初版第五点末句的进展条件。开头所说整个空间作为无限量被给予，包含这里没有表达的给定性。

## 把外部现象这一条件收入主词

[AA IV 33–34](<https://www.korpora.org/Kant/aa04/034.html>)

> Alle Dinge als äußere Erscheinungen

康德把判断的限制加进主词概念，说一切东西作为外部现象都在空间中彼此并列。按这个主词来读，判断具有普遍效力。外部直观的形式由此对一切可能的外部经验具有客观效力。康德称之为空间的经验实在性。

### 0039

概念与条件　[`qualifyingOuterSubject`](../../PhilosophyLean/KantCritiques.lean#L2803)

空间规定对外部现象普遍有效，按定义等于对任一项说，只要它作为外部现象被考察，就有空间规定。

~~~text
∀(X : 𝒰) (outer, spatial : X → Prop) . ValidFor(outer, spatial) ↔ (∀(x : X) . outer(x) ⟶ spatial(x))
~~~

**范围**　这里只展开受限的全称判断。「彼此并列」合记为一项空间规定，判定其效力所据的外感官学说见前文。

### 0325

推论　[`validityForOuterExperience`](../../PhilosophyLean/KantCritiques.lean#L2812)

若空间判断对所有外部现象有效，而任一可能的外部经验所给的对象都作为外部现象被考察，空间判断就适用于每一次这样的经验所给的每一个对象。

~~~text
∀(X, E : 𝒰) (outer, spatial : X → Prop) (present : E → X → Prop) . ValidFor(outer, spatial) ⟶ (∀(e : E) (x : X) . present(e, x) ⟶ outer(x)) ⟶ (∀(e : E) (x : X) . present(e, x) ⟶ spatial(x))
~~~

**范围**　经验变量只取可能的外部经验。这里表达经验实在性的适用范围。康德还论述了抽去人的感性条件时空间的先验观念性，这一步须另据前文。

## 玫瑰的颜色与外部直观的形式

[AA IV 34–35](<https://www.korpora.org/Kant/aa04/035.html>)

> jedem Auge in Ansehung der Farbe anders erscheinen

酒的美味取决于品尝者的感官。玫瑰可以在不同人的眼里显出不同颜色。在这个例子里，玫瑰已经作为经验中的对象给出。康德指出，颜色差异只能说明感觉随主体而变，用它解释空间的先验观念性会漏掉使对象能在外部直观中被给予的条件。

### 0040

例证　[`roseColourByEye`](../../PhilosophyLean/KantCritiques.lean#L2822)

若两位观察者看到同一朵玫瑰，所见颜色不同，就找不到一种颜色，使每位看到这朵玫瑰的人都见到它呈这种颜色。

~~~text
∀(E, X, C : 𝒰) (sees : E → X → Prop) (colour : E → X → C) (rose : X) (a, b : E) . sees(a, rose) ⟶ sees(b, rose) ⟶ colour(a, rose) ≠ colour(b, rose) ⟶ ¬(∃(c : C) . (∀(e : E) . sees(e, rose) ⟶ colour(e, rose) = c))
~~~

**范围**　原文说颜色可能随眼睛而异，故把差异置于条件中。固定的是经验中给出的同一朵玫瑰。推论止于所见颜色。

## 以向前延伸的线表示时间的相继

[AA IV 37–38](<https://www.korpora.org/Kant/aa04/037.html>)

> ins unendliche fortgehende Linie

内直观不给出形状。为把时间的相继表示出来，康德用一条无限延伸的线，线上的杂多排成一维序列。他明说线的各部分同时存在，时间的各部分则总是相继。时间关系能在外直观中表达，又用来说明时间表象本身是直观。

### 0042

概念与条件　[`successionInLine`](../../PhilosophyLean/KantCritiques.lean#L2843)

设用沿线的先后位置表示时间的先后，按这一次序排列的线段可以共在。那么，对每一对相继的时间部分，所画的对应部分既沿线有序，也在图上共在。

~~~text
∀(L, T : 𝒰) (before : T → T → Prop) (along, together : L → L → Prop) (draw : T → L) . (∀(s, t : T) . before(s, t) ⟶ along(draw(s), draw(t))) ⟶ (∀(p, q : L) . along(p, q) ⟶ together(p, q)) ⟶ (∀(s, t : T) . before(s, t) ⟶ along(draw(s), draw(t)) ∧ together(draw(s), draw(t)))
~~~

**范围**　时间和线用不同的类型。相继只说时间部分，共在只说线的部分。此处只写出次序的表示。

## 外部现象间接服从时间条件

[AA IV 38](<https://www.korpora.org/Kant/aa04/038.html>)

> Bestimmungen des Gemüths

即使表象以外物为对象，作为心灵的规定，它也属于内在状态。内在状态服从内直观的形式。时间直接制约内在现象，经由表象的这一归属也间接制约外部现象。

### 0041

推论　[`outerIsAlsoTemporal`](../../PhilosophyLean/KantCritiques.lean#L2835)

给定一项属于外部直观的表象，由它属于内在状态及内在状态服从时间形式可得时间规定，再由外感官的形式可得空间规定。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (x : R) . given(s, x) ⟶ outer(s, x) ⟶ temporal(s, x) ∧ spatial(s, x)
~~~

**范围**　给出表象、归入内在状态和两种形式条件分别由结构的字段表示。只有空间这一步用到外部直观的条件。

## 一切东西作为现象都在时间中

[AA IV 38–39](<https://www.korpora.org/Kant/aa04/038.html>)

> alle Dinge als Erscheinungen

把考察的东西说成现象，亦即感性直观的对象，就把判断赖以成立的条件写进了主词。人类直观总是感性的，所以经验里不会有一个给出的对象不服从时间条件。

### 0043

推论　[`timeInEveryExperience`](../../PhilosophyLean/KantCritiques.lean#L2855)

若经验中所给的对象都是感性直观的对象，而时间条件对所有感性直观的对象有效，那么它对经验中所给的对象普遍有效，其中没有一项例外。

~~~text
∀(X : 𝒰) (given, sensible, temporal : X → Prop) . (∀(x : X) . given(x) ⟶ sensible(x)) ⟶ ValidFor(sensible, temporal) ⟶ ValidFor(given, temporal) ∧ ¬(∃(x : X) . given(x) ∧ ¬temporal(x))
~~~

**范围**　讨论的是人的直观。经验实在性在这里按适用范围表达。

## 从表象的更替说时间的实在性

[AA IV 39–40](<https://www.korpora.org/Kant/aa04/039.html>)

> Ich gebe das ganze Argument zu

异议从自身表象的更替出发。既然变化实有，变化又只可能在时间中，时间便是实在的。康德接受这段推理，把这里的实在性说明为内直观的现实形式。接着他设想，若能离开这一感性条件直观自身，同样的规定在那种认识中就不会显作时间中的变化。

### 0326

推论　[`changeRequiresEmpiricalTime`](../../PhilosophyLean/KantCritiques.lean#L2868)

若确有变化，又凡变化者都在时间中，就有某物在时间中。

~~~text
∀(X : 𝒰) (changes, temporal : X → Prop) . (∃(x : X) . changes(x)) ⟶ (∀(x : X) . changes(x) ⟶ temporal(x)) ⟶ (∃(x : X) . temporal(x))
~~~

**范围**　证明取发生变化的那一项为见证。这只写出异议中有变化者处于时间中的一步。康德对时间实在性的说明还涉及内直观的形式。

### 0044

推论　[`sameDeterminationWithoutTime`](../../PhilosophyLean/KantCritiques.lean#L2878)

若某一规定在我们的直观中显作变化，显作变化须在时间中被表象，并假定在另一种直观中这同一规定离开了时间条件，则它在我们的直观中有时间规定，在所假定的直观中不显作变化。

~~~text
∀(D, I : 𝒰) (asChange, inTime : I → D → Prop) (d : D) (ours, other : I) . asChange(ours, d) ⟶ (∀(i : I) . asChange(i, d) ⟶ inTime(i, d)) ⟶ ¬inTime(other, d) ⟶ inTime(ours, d) ∧ ¬asChange(other, d)
~~~

**范围**　前后固定同一规定。把康德的假设写在条件中，未肯定这种直观实际存在。

## 空间和时间的客观使用范围

[AA IV 40–41](<https://www.korpora.org/Kant/aa04/041.html>)

> das Feld ihrer Gültigkeit

康德说，从这两种感性直观的纯形式可以取得先天综合知识，数学中对空间及其关系的认识就是例子。由于两者是感性的条件，客观使用的范围也就限于现象。这个限制不损及经验认识的确定性。

### 0045

推论　[`useWithinSensibility`](../../PhilosophyLean/KantCritiques.lean#L2887)

若这两种形式的客观使用以感性的条件为前提，在这些条件下给出的是现象，则在现象范围之外没有这样的客观使用。

~~~text
∀(X : 𝒰) (use, sensible, appearance : X → Prop) . (∀(x : X) . use(x) ⟶ sensible(x)) ⟶ (∀(x : X) . sensible(x) ⟶ appearance(x)) ⟶ (∀(x : X) . ¬appearance(x) ⟶ ¬use(x))
~~~

**范围**　式中否定的是越出范围后的客观使用。没有给范围之外的对象指派某个空间谓词的真值。

## 运动和变化所需的经验材料

[AA IV 42](<https://www.korpora.org/Kant/aa04/042.html>)

> die Zeit selbst verändert sich nicht

运动虽把空间和时间合在一起，仍须知觉到某个可动者。变化也是时间中某物的变化，时间本身不发生变化。为此须知觉一个存在者及其各项规定的相继。康德据此把这两个概念排除在先验感性论的先天材料之外。

### 0046

推论　[`motionAndChangeRequirePerception`](../../PhilosophyLean/KantCritiques.lean#L2895)

若运动须知觉到可动者，变化须知觉到存在者及其相继的规定，这两种知觉又都提供经验材料，则无论表象运动还是表象变化都需要经验材料。

~~~text
∀(X : 𝒰) (moves, changes, seenMovable, seenSuccession, empirical : X → Prop) . (∀(x : X) . moves(x) ⟶ seenMovable(x)) ⟶ (∀(x : X) . changes(x) ⟶ seenSuccession(x)) ⟶ (∀(x : X) . seenMovable(x) ∨ seenSuccession(x) ⟶ empirical(x)) ⟶ (∀(x : X) . moves(x) ∨ changes(x) ⟶ empirical(x))
~~~

**范围**　用两个谓词分别记所需知觉。结论只及这两种概念。

## 直观的明晰和法权概念的分析

[AA IV 43–44](<https://www.korpora.org/Kant/aa04/043.html>)

> höchsten Grade der Deutlichkeit

把直观澄清到最高程度，我们充分认识的仍是自己的直观方式。康德随后说明，在日常使用的法权概念中，纵然没有逐一意识到它的种种标志，思想中已包含精细分析能展开的一切内容。日常概念因此没有变成感性的表象。对物体的直观，即便完全明晰，所涉仍是物体怎样使我们受触动。

### 0047

推论　[`clarificationLimit`](../../PhilosophyLean/KantCritiques.lean#L3142)

若一项断言未由现有呈现决定，则把这些呈现交给任何固定的澄清函数，所得仍不能决定该断言。

~~~text
∀(W, E, D : 𝒰) (showing : W → E) (claim : W → Prop) . ¬OnEvidence(showing, claim) ⟶ (∀(clarify : E → D) . ¬OnEvidence(λ(w : W) . clarify(showing(w)), claim))
~~~

**范围**　把相同呈现下判断保持不变作为「决定」的条件。起初就不能决定是前提。证明只及不增加新材料的澄清。

### 0048

例证　[`clarifyRight`](../../PhilosophyLean/KantCritiques.lean#L3152)

若已看清的标志都在概念内，还有原有标志未看清，就能列出一份与原内容相合的清单，保留已看清的标志并至少多列一项，列全原有标志。原清单没有列全。

~~~text
∀(M : 𝒰) (content, seen : M → Prop) . Explicit(content, seen) ⟶ (∃(m : M) . content(m) ∧ ¬seen(m)) ⟶ (∃(displayed : M → Prop) . Explicit(content, displayed) ∧ (∀(m : M) . seen(m) ⟶ displayed(m)) ∧ (∃(m : M) . displayed(m) ∧ ¬seen(m)) ∧ (∀(m : M) . content(m) ⟶ displayed(m))) ∧ ¬(∀(m : M) . content(m) ⟶ seen(m))
~~~

**范围**　证明直接以原内容为完整清单。它只表示内容相同而明晰程度可异，未说明逐项分析的过程。

## 太阳雨、虹和雨滴

[AA IV 44–45](<https://www.korpora.org/Kant/aa04/044.html>)

> den Regenbogen eine bloße Erscheinung

在物理的意义上，把太阳雨中的虹说成显象，把雨说成事物本身，康德承认这种说法有根据。雨在一般经验中无论感官所处位置如何都这样被规定。转到表象同对象的先验关系上，连雨滴、雨滴的圆形和它们下落的空间都仍须在感性直观中说明。康德在这里明说先验对象依然不为我们所知。

### 0049

概念与条件　[`rainAcrossPositions`](../../PhilosophyLean/KantCritiques.lean#L3165)

若各个感官位置对雨的规定都与某一位置相同，雨滴又是经验对象，经验对象都作为现象被考察，则任意两位置对雨的规定相同，雨滴也仍属现象。

~~~text
∀(P, D, X : 𝒰) (rain : P → D) (atPoint : P) (drop : X) (empirical, appearance : X → Prop) . (∀(p : P) . rain(p) = rain(atPoint)) ⟶ empirical(drop) ⟶ (∀(x : X) . empirical(x) ⟶ appearance(x)) ⟶ (∀(p, q : P) . rain(p) = rain(q)) ∧ appearance(drop)
~~~

**范围**　前一结论用位置间的一致，后一结论用经验对象的归属。公式只取雨和雨滴，圆形与下落空间的说明留在原段中。

## 几何命题所凭的直观

[AA IV 45–46](<https://www.korpora.org/Kant/aa04/045.html>)

> durch Begriffe oder durch Anschauungen

几何命题既综合又具有必然性。康德依次检查概念和直观各自的经验来源与先天来源。经验概念和经验直观都给不出这种必然性，单凭概念分析又不能扩充认识。他请读者只凭直线的概念与数二或数三，分别试着推出两直线不能围成图形、三直线能围成图形。构造图形须诉诸直观，所求的必然性又要求直观是先天的。

### 0050

推论　[`geometricSource`](../../PhilosophyLean/KantCritiques.lean#L3175)

若来源限于经验概念、经验直观、纯概念和纯直观，经验的两项都不给出严格效力，单凭纯概念只能展开已有标志，而所求命题有严格效力并含有原来缺少的标志，那么它须凭借纯直观。

~~~text
∀(M : 𝒰) (marks : M → Prop) (newMark : M) (steps : List((M → Prop) → M → Prop)) . (∀(f : (M → Prop) → M → Prop) . f ∈ steps ⟶ (∀(d : M → Prop) . Fits(f(d), d))) ⟶ ¬marks(newMark) ⟶ (∀(empiricalConcept, empiricalIntuition, pureConcept, pureIntuition, strict : Prop) . empiricalConcept ∨ empiricalIntuition ∨ pureConcept ∨ pureIntuition ⟶ (empiricalConcept ∨ empiricalIntuition ⟶ ¬strict) ⟶ (pureConcept ⟶ strip(steps, marks, newMark)) ⟶ strict ⟶ pureIntuition)
~~~

**范围**　对纯概念的限制写成有限次分析，每步只能取已有标志。来源列举的穷尽性和几何命题的严格效力均依原段作前提。

## 两条和三条直线的作图条件

[AA IV 45–46](<https://www.korpora.org/Kant/aa04/046.html>)

> aus drei geraden Linien

康德在这里谈能否围成图形。下面取图形的顶点和边，核查两边要共同连接同一对顶点、三边可以分别连接三对顶点的条件。用到的连线唯一性已经是几何条件。

### 0051

推论　[`twoExcluded`](../../PhilosophyLean/KantCritiques.lean#L3209)

若两个异点至多同在一条直线上，就不会有两条不同的直线都通过这两个点。

~~~text
∀(P, L : 𝒰) (onLine : P → L → Prop) . UniqueJoin(onLine) ⟶ ¬TwoSides(onLine)
~~~

**范围**　这里把两边形缩成两端共点的关联结构。连线唯一性已经是几何要求，还没有谈到面积。

### 0052

例证　[`triangularIncidence`](../../PhilosophyLean/KantCritiques.lean#L3220)

给定的三点连线表既满足至多一线的要求，又无两条边共用一对异端点，却能找到三条异边首尾连着三个异点。

~~~text
UniqueJoin(joins) ∧ ¬TwoSides(joins) ∧ ThreeSides(joins)
~~~

**范围**　这里证一组三边存在。没有说随意三线都能围成图形，也没有用关联表规定内外。

## 三角形的构造与外部直观的对象

[AA IV 46](<https://www.korpora.org/Kant/aa04/046.html>)

> einen Triangel zu construiren

康德进而谈在我们的直观中构造三角形所必需的规定何以也适用于对象。他要求直观形式的主观条件同时是外部直观的对象得以可能的普遍先天条件。这样，关于形式的先天综合判断才有其对象。

### 0053

辅助引理　[`transferCriterion`](../../PhilosophyLean/KantCritiques.lean#L3235)

若对所有可构造项成立的每一个性质都适用于全部目标项，则每一目标项都可构造。反过来也成立。

~~~text
∀(X : 𝒰) (constructible, target : X → Prop) . Transfers(constructible, target) ↔ (∀(x : X) . target(x) ⟶ constructible(x))
~~~

**范围**　这是对论证的加强检验。回推时用「可构造」本身作待传递的性质。康德谈的是几何构造所必需的规定。

### 0054

推论　[`formOfConstructedTriangle`](../../PhilosophyLean/KantCritiques.lean#L3242)

若每个作为外部直观对象的三角形都符合构造的形式条件，这一条件又蕴涵某项几何规定，则每个这样的三角形都具有这项规定。

~~~text
∀(X : 𝒰) (outerTriangle, form, law : X → Prop) . (∀(x : X) . outerTriangle(x) ⟶ form(x)) ⟶ (∀(x : X) . form(x) ⟶ law(x)) ⟶ (∀(x : X) . outerTriangle(x) ⟶ law(x))
~~~

**范围**　固定一项几何规定。共同形式条件取自原段，证明所用的是它对于对象和几何规定的两重关系。

## 再版第二节中外部经验所预设的空间

[AA III 52–53](<https://www.korpora.org/Kant/aa03/052.html>)

> äußere Erfahrung ist selbst

把感觉关联到我以外的东西，表象各项彼此处在不同位置，已经用到空间表象。康德由此否认空间表象是从外部经验借来的。他接着说明，可以设想其中没有对象，空间仍是外部现象得以可能的条件。

### 0056

推论　[`noExtraction`](../../PhilosophyLean/KantCritiques.lean#L1407)

若根据的先后关系传递而不自返，且空间表象先于每一项外部经验，就找不到一项外部经验同时先于该表象。

~~~text
∀(X : 𝒰) (prior : X → X → Prop) . (∀(a, b, c : X) . prior(a, b) ⟶ prior(b, c) ⟶ prior(a, c)) ⟶ (∀(a : X) . ¬prior(a, a)) ⟶ (∀(s : X) (external : X → Prop) . (∀(e : X) . external(e) ⟶ prior(s, e)) ⟶ ¬(∃(e : X) . external(e) ∧ prior(e, s)))
~~~

**范围**　把根据次序理解为严格序是另设的。若有其他经验来源未列为外部经验，这条证明没有涉及。

### 0057

概念与条件　[`asymmetry`](../../PhilosophyLean/KantCritiques.lean#L280)

若表象外部对象须有空间表象，又可表象空间而没有其中的对象，就不能表象外部对象而无空间，也不能由空间表象一概推出其中有对象。

~~~text
∀(W : 𝒰) (object, form : W → Prop) . (∀(w : W) . object(w) ⟶ form(w)) ⟶ (∃(w : W) . form(w) ∧ ¬object(w)) ⟶ ¬(∃(w : W) . object(w) ∧ ¬form(w)) ∧ ¬(∀(w : W) . form(w) ⟶ object(w))
~~~

**范围**　这条通用引理写出两项表象条件的推论。第 36 条用于初版相应段落。

## 同一物在同一地点的相继规定

[AA III 59](<https://www.korpora.org/Kant/aa03/059.html>)

> in einem und demselben Objecte

再版第五节把运动说明为位置的变化。康德的例子是同一物在某地和不在该地。两项相反的规定能在同一物上相继出现。他以时间表象说明这种结合的可能性。

### 0058

概念与条件　[`changeOfPlace`](../../PhilosophyLean/KantCritiques.lean#L1429)

若同一物在时刻 s 处于某地，在时刻 t 不在该地，则 s 和 t 有别，也没有任何一个时刻让它同时在该地又不在该地。

~~~text
∀(X, P, T : 𝒰) (atPlace : X → P → T → Prop) (x : X) (p : P) (s, t : T) . atPlace(x, p, s) ⟶ ¬atPlace(x, p, t) ⟶ s ≠ t ∧ ¬(∃(u : T) . atPlace(x, p, u) ∧ ¬atPlace(x, p, u))
~~~

**范围**　固定对象和地点，取相继规定所需的异时性。两时刻的次序与时间直观的先天性未由此推出。

## 再版第六节中表象的时间条件

[AA III 60](<https://www.korpora.org/Kant/aa03/060.html>)

> zum innern Zustande gehören

作为心灵的规定，所有表象都属于内在状态，因而服从时间形式。其中以外物为对象的表象还服从空间形式。

### 0055

推论　[`forms`](../../PhilosophyLean/KantCritiques.lean#L274)

每个被给予的表象都服从时间形式。若是外部表象，还服从空间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (x : R) . given(s, x) ⟶ Framed(s, x)
~~~

**范围**　对时间的推论用到表象属于内在状态，空间规定另取外部表象这一条件。

## 直观与概念在认识中的联结

[AA IV 47–48](<https://www.korpora.org/Kant/aa04/048.html>)

> Anschauungen ohne Begriffe sind blind

接受印象，给出对象。借表象认识对象，就要思这个对象。康德因而要求给概念配上直观中的对象，也要把直观置于概念下。认识只能从这两种能力的联结产生。感性的规则和知性的规则还须分开考察。

### 0059

推论　[`emptyOrBlind`](../../PhilosophyLean/KantCritiques.lean#L3254)

设认识须有给出的直观与所思概念相应。没有直观、没有所思概念、凡给出的直观都与所思概念不相应，这三种情形各自足以排除认识。

~~~text
∀(I, C : 𝒰) (given : I → Prop) (thought : C → Prop) (matchesObject : I → C → Prop) (cognition : Prop) . (cognition ⟶ Pairing(given, thought, matchesObject)) ⟶ (∀(i : I) . ¬given(i)) ∨ (∀(c : C) . ¬thought(c)) ∨ (∀(i : I) (c : C) . given(i) ⟶ thought(c) ⟶ ¬matchesObject(i, c)) ⟶ ¬cognition
~~~

**范围**　用配对表达原段要求的联结。配对在这里是必要条件。

### 0060

概念与条件　[`correspondingIntuition`](../../PhilosophyLean/KantCritiques.lean#L3268)

有一项给出的直观与一个所思的概念相应，当且仅当有一个所思的概念可以找到相应的给定直观。

~~~text
∀(I, C : 𝒰) (given : I → Prop) (thought : C → Prop) (matchesObject : I → C → Prop) . Pairing(given, thought, matchesObject) ↔ (∃(c : C) . thought(c) ∧ (∃(i : I) . given(i) ∧ matchesObject(i, c)))
~~~

**范围**　交换寻找两项的次序，保留同一配对关系。两种认识活动的具体过程未在式中展开。

## 应用逻辑仍有一般性

[AA IV 49–50](<https://www.korpora.org/Kant/aa04/049.html>)

> angewandte Logik

一般逻辑撇开对象种类。纯粹逻辑又不取经验原理。应用逻辑仍然是一般的，同时考察注意、疑惑和确信等主体条件怎样妨碍或促进知性的使用。这些条件只能由经验给出。

### 0061

概念与条件　[`applicationAndAttention`](../../PhilosophyLean/KantCritiques.lean#L3280)

若规则不因对象种类改变而失去适用性，固定一种有利于使用知性的主体条件，在这一条件下换一个对象，规则仍适用，该条件仍在。

~~~text
∀(O, S : 𝒰) (rule : O → Prop) (facilitates : S → Prop) . (∀(x, y : O) . rule(x) ⟶ rule(y)) ⟶ (∀(x, y : O) (s : S) . rule(x) ∧ facilitates(s) ⟶ rule(y) ∧ facilitates(s))
~~~

**范围**　用合取记下规则适用和条件在场。只检验应用逻辑保留的对象一般性，未说明注意怎样促进判断。

## 几何规定与先验认识

[AA IV 50–51](<https://www.korpora.org/Kant/aa04/051.html>)

> noch irgend eine geometrische Bestimmung

一般逻辑依知性运用表象的法则考察表象之间的关系，撇开表象的来源。康德随后限定「先验的」这个名称。空间以及关于空间的先天几何规定本身还不称为先验的。对这些表象的非经验来源及它们何以仍能先天地应用于经验对象的认识，才属于这里所说的先验考察。

### 0062

例证　[`geometricDetermination`](../../PhilosophyLean/KantCritiques.lean#L3288)

取一项关于空间的几何规定。若它是先天的，本身却不属于先验认识，便不能把一切先天认识都称作先验认识。

~~~text
∀(X : 𝒰) (aPriori, transcendental : X → Prop) (geometric : X) . aPriori(geometric) ⟶ ¬transcendental(geometric) ⟶ ¬(∀(x : X) . aPriori(x) ⟶ transcendental(x))
~~~

**范围**　以康德所举的几何规定作见证。关于表象何以能先天地应用于经验对象的说明见上文。

## 真理的名义解释与形式判准

[AA IV 52–53](<https://www.korpora.org/Kant/aa04/052.html>)

> Namenerklärung der Wahrheit

康德接受认识与其对象相符合这项名义解释。一项认识仍可能对它所指的对象为假，纵然其中的内容适用于别的对象。要求一般判准撇开对象的差别，便撇开了这里要判定的关系。形式逻辑仍能排除与思维的一般规则冲突的判断。

### 0063

辅助引理　[`formCriterionIff`](../../PhilosophyLean/KantCritiques.lean#L3300)

存在一个只看形式就能准确判明真假的谓词，当且仅当同形式判断有相同的真值。

~~~text
∀(J, F : 𝒰) (form : J → F) (trueOf : J → Prop) . FormCriterion(form, trueOf) ↔ OnEvidence(form, trueOf)
~~~

**范围**　从同形式保真构造判准，所用谓词是存在具有这种形式的真判断。这个存在证明没有给出可执行的判定法。

### 0064

推论　[`necessaryFormalTest`](../../PhilosophyLean/KantCritiques.lean#L3316)

设与对象相符须合乎形式规则，又容许合乎这些规则却与对象不相符的判断。于是违背规则可以排除相符，合乎规则却不足以保证相符。

~~~text
∀(J : 𝒰) (agrees, lawful : J → Prop) . (∀(j : J) . agrees(j) ⟶ lawful(j)) ⟶ (∃(j : J) . lawful(j) ∧ ¬agrees(j)) ⟶ (∀(j : J) . ¬lawful(j) ⟶ ¬agrees(j)) ∧ ¬(∀(j : J) . lawful(j) ⟶ agrees(j))
~~~

**范围**　量词所及包括康德说的可能情形。这里只检验符合形式规则这一项标准。

## 纯知性认识的应用须有对象

[AA IV 54–55](<https://www.korpora.org/Kant/aa04/055.html>)

> Gegenstände in der Anschauung gegeben

先验逻辑把知性从自身提供的认识分出来。使用这种认识还须在直观中给出可供应用的对象。把先验分析论用作超出经验的普遍工具，便失去了提供这种材料的条件。

### 0065

推论　[`noUnrestrictedUse`](../../PhilosophyLean/KantCritiques.lean#L3326)

若概念有效就须指向对象，指向对象又要求有与该概念相合的直观已被给予，那么，只要有一个所思的概念同任何已给予的直观都不相合，就不能说凡所思的概念都有效。

~~~text
∀(I, C : 𝒰) (given : I → Prop) (thought : C → Prop) (matchesObject : I → C → Prop) (refers, valid : C → Prop) . (∀(c : C) . valid(c) ⟶ refers(c)) ⟶ (∀(c : C) . refers(c) ⟶ (∃(i : I) . given(i) ∧ matchesObject(i, c))) ⟶ (∃(c : C) . thought(c) ∧ (∀(i : I) . given(i) ⟶ ¬matchesObject(i, c))) ⟶ ¬(∀(c : C) . thought(c) ⟶ valid(c))
~~~

**范围**　存在这样一个概念是前提。此处不禁止在给定对象范围内使用逻辑规则。

## 按知性本身的统一寻找纯知性概念

[AA IV 56–58](<https://www.korpora.org/Kant/aa04/056.html>)

> ihre Tafel vollständig

康德要求概念纯粹、属于知性、是基本概念，整个表还须齐全。逐次搜集所得的总数不能保证完整。为此要从知性认识作为整体的理念得出划分，依系统联系规定各概念的位置。这就须分析知性能力本身，追溯概念在知性中的发生根据。

### 0066

辅助引理　[`completeBySlots`](../../PhilosophyLean/KantCritiques.lean#L3343)

若表中各项合格且各在其位，每一合格概念都能归入某个位置，而且每一位置至多容纳一个合格概念，则合格者恰好是表中各项。

~~~text
∀(X, Slot : 𝒰) (qualifies : X → Prop) (table : Slot → X) (placed : X → Slot → Prop) . (∀(k : Slot) . qualifies(table(k))) ⟶ (∀(k : Slot) . placed(table(k), k)) ⟶ (∀(x : X) . qualifies(x) ⟶ (∃(k : Slot) . placed(x, k))) ⟶ (∀(k : Slot) (x, y : X) . qualifies(x) ⟶ qualifies(y) ⟶ placed(x, k) ⟶ placed(y, k) ⟶ x = y) ⟶ (∀(x : X) . qualifies(x) ↔ (∃(k : Slot) . table(k) = x))
~~~

**范围**　每个合格概念都有位置可居是证明所需的涵盖条件。位置的唯一占用由模型另加。

### 0067

辅助引理　[`placeByPrinciple`](../../PhilosophyLean/KantCritiques.lean#L3359)

若把每个基本概念按原则分配到一处，从该处取回的正是这个概念，那么每个基本概念都列在表中，两个基本概念分得同一位置时便是同一个概念。

~~~text
∀(X, S : 𝒰) (basic : X → Prop) (place : X → S) (table : S → X) . (∀(x : X) . basic(x) ⟶ table(place(x)) = x) ⟶ (∀(x : X) . basic(x) ⟶ (∃(s : S) . table(s) = x)) ∧ (∀(x, y : X) . basic(x) ⟶ basic(y) ⟶ place(x) = place(y) ⟶ x = y)
~~~

**范围**　用回取条件说明涵盖和位置的唯一占用。康德在此提出依原则寻求完整性的要求，还没有在本段列出全部位置。

## 金属通过物体概念被认识

[AA IV 58–59](<https://www.korpora.org/Kant/aa04/059.html>)

> z. B. Metall

概念借另一表象而关联对象。学院版写一切物体都可分，可分者这个概念在这个判断中用于物体概念，物体概念又关联遇到的现象。康德接着说，金属可以借物体概念被认识。把相邻两处连起来，就可以列出谓词经由物体概念用于金属的步骤。

### 0068

推论　[`mediatedPredication`](../../PhilosophyLean/KantCritiques.lean#L3369)

若凡金属都是物体，凡物体都有某规定，则凡金属都有该规定。

~~~text
∀(X : 𝒰) (metal, body, predicate : X → Prop) . (∀(x : X) . metal(x) ⟶ body(x)) ⟶ (∀(x : X) . body(x) ⟶ predicate(x)) ⟶ (∀(x : X) . metal(x) ⟶ predicate(x))
~~~

**范围**　把相邻两处例子连成一次推演，只保留谓词适用范围的包含关系。

## 两版印本与学院版所印的谓词

[AA IV 58–59, III 85–86](<https://www.korpora.org/Kant/aa04/058.html>)

> alle Körper sind theilbar

1781 年印本 A68 和 1787 年印本 B93 先作 veränderlich，后接 Theilbaren。学院版两卷的前一处都作 theilbar。对照两种文字时，依各自的前提把谓词传给金属，便能辨清每一步用到的是哪一个词。

### 0069

校读　[`predicatesInTwoReadings`](../../PhilosophyLean/KantCritiques.lean#L3377)

若凡金属都是物体，则用物体皆可变这一前提可得金属皆可变，用物体皆可分这一前提可得金属皆可分。

~~~text
∀(X : 𝒰) (metal, body, changeable, divisible : X → Prop) . (∀(x : X) . metal(x) ⟶ body(x)) ⟶ ((∀(x : X) . body(x) ⟶ changeable(x)) ⟶ (∀(x : X) . metal(x) ⟶ changeable(x))) ∧ ((∀(x : X) . body(x) ⟶ divisible(x)) ⟶ (∀(x : X) . metal(x) ⟶ divisible(x)))
~~~

**范围**　分别列出两种读法的条件。没有从可变推出可分，也没有据此判定换词的原因。

## 单称判断在推论中和在判断表中的位置

[AA IV 60–61](<https://www.korpora.org/Kant/aa04/060.html>)

> iudicium singulare

康德说，就判断在推论中的使用而言，单称判断可以同全称判断一样处理，因为谓词适用于主词而无例外。把判断作为认识来比较量时，单称判断与普遍判断有别，在完整的判断表中应占自己的位置。

### 0070

概念与条件　[`singularUse`](../../PhilosophyLean/KantCritiques.lean#L3386)

对任何给定的 a，说凡等于 a 的对象都有性质 p，同直接说 a 有 p 等价。

~~~text
∀(X : 𝒰) (a : X) (p : X → Prop) . (∀(x : X) . x = a ⟶ p(x)) ↔ p(a)
~~~

**范围**　将范围限制到相等者只模拟无例外地应用谓词，未把单称主词说成一个具有普通类范围的概念。

### 0071

辅助引理　[`singularRange`](../../PhilosophyLean/KantCritiques.lean#L3393)

若 a 在所论范围内且有某谓词，又有范围内一项不具这个谓词，则凡等于 a 者都在所论范围内且具该谓词，却不能说所论范围内各项都具该谓词。

~~~text
∀(X : 𝒰) (a : X) (domain, pred : X → Prop) . domain(a) ⟶ pred(a) ⟶ (∃(x : X) . domain(x) ∧ ¬pred(x)) ⟶ (∀(x : X) . x = a ⟶ domain(x) ∧ pred(x)) ∧ ¬(∀(x : X) . domain(x) ⟶ pred(x))
~~~

**范围**　另给一项不满足谓词的条件，用来检验主词范围改变对推论的影响。没有给普遍判断规定数值大小。

## 灵魂与不死者的范围

[AA IV 61–62](<https://www.korpora.org/Kant/aa04/061.html>)

> unbeschränkten Umfang der nichtsterbenden Wesen

康德依判断的作用来说明，一处否定灵魂可死，另一处把灵魂放入不死者的范围。后一判断的形式是肯定的。就认识的内容说，从一切可能存在者中去掉可死者，余下的范围仍可继续划分，对灵魂本身的概念并未增加积极规定。

### 0072

概念与条件　[`soulInRemainder`](../../PhilosophyLean/KantCritiques.lean#L3404)

若余域恰由可能存在者中不死者构成，又取灵魂为可能存在者，那么否定灵魂可死与把灵魂列入余域在外延上等值。

~~~text
∀(X : 𝒰) (possible, mortal, remaining : X → Prop) (soul : X) . (∀(x : X) . remaining(x) ↔ possible(x) ∧ ¬mortal(x)) ⟶ possible(soul) ⟶ (¬mortal(soul) ↔ remaining(soul))
~~~

**范围**　式中只核对外延。否定一个谓词和肯定一个否定谓词在判断活动中的差别，以及余域仍可细分，见原段。

## 假言判断中被断定的联系

[AA IV 62–63](<https://www.korpora.org/Kant/aa04/062.html>)

> Es ist nur die Consequenz

康德写道，若有完善的正义，顽固作恶者就会受罚。这个判断思的是两命题之间的后承关系。是否确有完善的正义，顽固作恶者是否确已受罚，在这句话里都尚未决定。

### 0073

概念与条件　[`conditionalForce`](../../PhilosophyLean/KantCritiques.lean#L3412)

给出“若 p 则 q”，再给 p 就能得 q。若只给这层联系，没有一个普遍有效的办法总能取出 p，也没有一个总能取出 q。

~~~text
(∀(p, q : Prop) . (p ⟶ q) ⟶ p ⟶ q) ∧ ¬(∀(p, q : Prop) . (p ⟶ q) ⟶ p) ∧ ¬(∀(p, q : Prop) . (p ⟶ q) ⟶ q)
~~~

**范围**　否定的是两种无条件的通用规则。具体某一前件或后件可能另有证明。蕴涵式也省去了根据的说明。

## 选言各支的排斥和共同组成

[AA IV 62](<https://www.korpora.org/Kant/aa04/062.html>)

> Jeder dieser Sätze

谈到世界的存在，康德列出盲目的偶然、内在必然性、外在原因三支。每支占可能认识的一部分，彼此排斥，共同充满所划分的范围。从其中一支除去，就要归入其余某一支。

### 0074

推论　[`disjunctiveSphere`](../../PhilosophyLean/KantCritiques.lean#L3419)

设至少有一支成立，成立的支必相同，又能判定支是否相同。则否定指定支等于有别支成立，肯定它等于其余各支都不成立。

~~~text
∀(J : 𝒰) (inst : DecidableEq(J)) (holds : J → Prop) . (∃(i : J) . holds(i)) ⟶ (∀(i, j : J) . holds(i) ⟶ holds(j) ⟶ i = j) ⟶ (∀(k : J) . (¬holds(k) ↔ (∃(j : J) . holds(j) ∧ j ≠ k)) ∧ (holds(k) ↔ (∀(j : J) . j ≠ k ⟶ ¬holds(j))))
~~~

**范围**　把选言各支的穷尽与互斥当作前提，保留康德在这里给出的划分形式。

## 假言推论中同一前件的两次出现

[AA IV 63](<https://www.korpora.org/Kant/aa04/063.html>)

> im Untersatze assertorisch

在假言推论的大前提里，前件只作或然的考虑，小前提才把它断定为真。康德以这个例子说明判断的模态。他所说的逻辑可能性是可以把一个命题暂时接纳到知性中。必然判断还要求命题由知性的法则本身规定。

### 0075

概念与条件　[`assertoricMinor`](../../PhilosophyLean/KantCritiques.lean#L3437)

设一项后承关系把前件和后件都交给知性考虑，并且允许在断定前件后断定后件。则在给定的后承关系中两项都被考虑，若再断定前件就可断定后件。

~~~text
∀(P : 𝒰) (considered, asserted : P → Prop) (consequence : P → P → Prop) (a, b : P) . (∀(x, y : P) . consequence(x, y) ⟶ considered(x) ∧ considered(y)) ⟶ (∀(x, y : P) . consequence(x, y) ⟶ asserted(x) ⟶ asserted(y)) ⟶ consequence(a, b) ⟶ considered(a) ∧ considered(b) ∧ (asserted(a) ⟶ asserted(b))
~~~

**范围**　把大前提中前件的或然使用与小前提中前件的实然使用分列。由前件推到后件的规则另列作前提，未形式化必然判断。

## 按十进位这一共同根据计数

[AA IV 64–65](<https://www.korpora.org/Kant/aa04/065.html>)

> der Dekadik

逐一经过、收摄并联结杂多，康德把这个活动称为综合。综合出自想象力，知性使综合归于概念。他用较大的数来说明依概念进行的综合，计数时依照同一个统一根据，如十进位制。这里用整十的组数和余数记录每一步。

### 0076

推论　[`carryStep`](../../PhilosophyLean/KantCritiques.lean#L3456)

若原来个位的余数小于十，计一次总量增一，新的余数仍小于十。

~~~text
∀(p : ℕ × ℕ) . π₂(p) < 10 ⟶ amount(countOne(p)) = amount(p) + 1 ∧ π₂(countOne(p)) < 10
~~~

**范围**　整十的组数可任意大。具体进位操作由模型给出。

### 0077

推论　[`groupingPreserves`](../../PhilosophyLean/KantCritiques.lean#L3469)

从余数合规的记录出发，计任意 n 次，总量增加 n，余数仍合规。

~~~text
∀(p : ℕ × ℕ) . π₂(p) < 10 ⟶ (∀(n : ℕ) . amount(countFrom(p, n)) = amount(p) + n ∧ π₂(countFrom(p, n)) < 10)
~~~

**范围**　归纳保证每个有限阶段的数量，未把综合的概念限制在数的加法上。

### 0078

推论　[`groupingIndependent`](../../PhilosophyLean/KantCritiques.lean#L3477)

先数 u 步再数 v 步，所得整份记录等于一次数 u 加 v 步。

~~~text
∀(p : ℕ × ℕ) (u, v : ℕ) . countFrom(countFrom(p, u), v) = countFrom(p, u + v)
~~~

**范围**　此项连初态余数小于十也不需要，因为比较的是同一递推怎样分段。若要把记录解释为规范十进制，仍要检查初态。

## 同一机能给予判断和综合以统一

[AA IV 65–66](<https://www.korpora.org/Kant/aa04/065.html>)

> Dieselbe Function

康德说，同一机能给判断中的不同表象以统一，也给一个直观中不同表象的综合以统一。将后一种统一普遍地表达出来，就叫纯知性概念。他据此逐项列出与判断的逻辑机能相应的范畴。

### 0079

推论　[`coordinatedActs`](../../PhilosophyLean/KantCritiques.lean#L3517)

若每次判断与综合用同一机能，且综合时相应范畴已经适用，则认出某次判断的机能就能推出对应范畴在该次适用。

~~~text
∀(X : 𝒰) (judge, synth : X → Function) (applies : X → Category → Prop) . (∀(x : X) . judge(x) = synth(x)) ⟶ (∀(x : X) . applies(x, category(synth(x)))) ⟶ (∀(x : X) (f : Function) . judge(x) = f ⟶ applies(x, category(f)))
~~~

**范围**　第二项前提承担了由综合到范畴适用的过渡。证明只把它沿机能同一转移，未另证这项适用。

### 0080

概念与条件　[`tableCheck`](../../PhilosophyLean/KantCritiques.lean#L3501)

从任一判断机能查到所配范畴，再由范畴反查，回到该判断机能。任取范畴沿相反次序查表也回到原处。

~~~text
Mirrors(category, rowOf)
~~~

**范围**　核对两表十二项的编排。第 79 条所用的机能同一来自原文论证。

### 0081

校读　[`relationRows`](../../PhilosophyLean/KantCritiques.lean#L3509)

依两表关系一栏的次序，直言判断对应依存与自存，假言判断对应因果与依赖，选言判断对应共同体即交互作用。

~~~text
category(categorical) = substance ∧ category(hypothetical) = causality ∧ category(disjunctive) = community
~~~

**范围**　程序中每项用简名记载。这里只核配列。

## 从范畴派生的概念

[AA IV 67](<https://www.korpora.org/Kant/aa04/067.html>)

> Stammbegriffe

康德称范畴为纯知性的根本概念。这些概念同纯感性的样式结合，或者彼此结合，便有许多派生概念。他认为在完整体系中应当列举这些派生概念，在这篇批判中只需说明这一点。

### 0082

推论　[`rootTraced`](../../PhilosophyLean/KantCritiques.lean#L3538)

若派生过程从范畴起步，每步添加一种感性样式或合并两项，那么从每个有限构造至少能追溯到一个根本范畴及其相应判断机能。

~~~text
∀(Mode : 𝒰) (p : Branch(Mode)) . ∃(f : Function) . HasRoot(category(f), p)
~~~

**范围**　合并时只取一支即可。结论没有要求根唯一，也没有穷举实际的派生概念。

## 法学用语「演绎」及其在此处的用途

[AA IV 68–69](<https://www.korpora.org/Kant/aa04/068.html>)

> quid iuris

法学家把争讼中的权利问题和事实问题分开。两者都要求证明，前一种证明称为演绎。康德借这个用语说明纯概念的先天使用须有证明。经验演绎追溯概念通过经验和反思而获得的事实。先验演绎说明概念能够先天地关联对象。

### 0083

概念与条件　[`empiricalAcquisition`](../../PhilosophyLean/KantCritiques.lean#L3551)

设经验说明可以证成取得概念的事实，而主张纯粹使用须有演绎。若某概念兼有这种来历说明和纯粹使用的主张，则取得的事实已获说明，对纯粹使用的演绎要求也适用。

~~~text
∀(C : 𝒰) (acquired, account, pureUse, needsDeduction : C → Prop) . (∀(c : C) . account(c) ⟶ acquired(c)) ⟶ (∀(c : C) . pureUse(c) ⟶ needsDeduction(c)) ⟶ (∀(c : C) . account(c) ∧ pureUse(c) ⟶ acquired(c) ∧ needsDeduction(c))
~~~

**范围**　以条件句分别记两项说明的对象。没有指定某一纯概念起源于经验。

## 几何学在纯直观中给出对象

[AA IV 69–71](<https://www.korpora.org/Kant/aa04/070.html>)

> die Geometrie

几何学使用空间概念时限于外感官的世界。它以先天直观为根据，能在直观里给出自己的对象。纯知性概念就其自身而言未包含感性的条件，不能这样展示一个先于经验给出的对象。康德由此说明考察其客观效力与使用界限的迫切性。

### 0084

概念与条件　[`pureConceptDeduction`](../../PhilosophyLean/KantCritiques.lean#L3560)

若证成一个概念的纯粹使用须说明它如何先天地关联对象，那么对这项使用，缺少此项说明就还没有完成证成。

~~~text
∀(C : 𝒰) (pureUse, justified, relatesAPriori : C → Prop) . (∀(c : C) . pureUse(c) ⟶ justified(c) ⟶ relatesAPriori(c)) ⟶ (∀(c : C) . pureUse(c) ⟶ ¬relatesAPriori(c) ⟶ ¬justified(c))
~~~

**范围**　把先天关联解释为演绎须说明的内容。几何学如何给出对象用来说明纯知性概念遇到的特殊困难。

## 原因概念中结果依规则必然随出

[AA IV 71–73](<https://www.korpora.org/Kant/aa04/072.html>)

> nach einer schlechthin allgemeinen Regel

康德说，原因概念要求 A 使另一项 B 必然地依一条完全普遍的规则随出。现象确实提供许多场合，使我们得以建立通常如此的规则。从归纳取得的只是比较的普遍性。结果由原因所设定，这一规定没有从经常相随的叙述中取得。

### 0085

概念与条件　[`followingUnderRule`](../../PhilosophyLean/KantCritiques.lean#L3570)

若依规则有 A 必有随之而来的 B，则每个有 A 的情形都有 B，也就没有 A 出现而 B 不随出的情形。

~~~text
∀(W : 𝒰) (a, b : W → Prop) . Necessary(λ(w : W) . a(w) ⟶ b(w)) ⟶ (∀(w : W) . a(w) ⟶ b(w)) ∧ ¬(∃(w : W) . a(w) ∧ ¬b(w))
~~~

**范围**　把必然性展开到一切容许的情形。条件式只记遵循规则，原文还说结果由原因设定。

### 0086

推论　[`observedRegularity`](../../PhilosophyLean/KantCritiques.lean#L3579)

即便已观察的场合中凡有 A 都有 B，若有 A 而无 B，那一场合也只可能在观察范围以外。若真有这样一项，便不能把这个相随判断当作必然规则。

~~~text
∀(W : 𝒰) (observed, a, b : W → Prop) . (∀(w : W) . observed(w) ⟶ a(w) ⟶ b(w)) ⟶ (∀(w : W) . a(w) ∧ ¬b(w) ⟶ ¬observed(w)) ∧ ((∃(w : W) . a(w) ∧ ¬b(w)) ⟶ ¬Necessary(λ(w : W) . a(w) ⟶ b(w)))
~~~

**范围**　把通常如此加强到观察范围内全无例外。关于范围外的情形只作条件推论。

## 经验在思维形式上须借范畴才可能

[AA IV 73–74](<https://www.korpora.org/Kant/aa04/074.html>)

> durch sie allein Erfahrung

康德撇开表象凭意志造成对象的情形。这里说表象使对象成为可能，指只有借它才可能把某物认识为对象。范畴的客观效力就依靠它们作为可能经验的先天条件。只在已经形成的经验中找到范畴，康德称为举例说明。

### 0087

概念与条件　[`necessityTest`](../../PhilosophyLean/KantCritiques.lean#L3597)

若逐条途径都可从双重否定认定用到了某条件，则每条可用的经验途径都用到它，等价于找不到一条可用却绕过它的途径。

~~~text
∀(X, R : 𝒰) (experience : X → Prop) (available : X → R → Prop) (uses : R → Prop) . (∀(r : R) . ¬(¬uses(r)) ⟶ uses(r)) ⟶ (Indispensable(experience, available, uses) ↔ NoAlternative(experience, available, uses))
~~~

**范围**　若某次经验根本没有给出可用途径，两种检验在该处都会空过。还不能据此说真有这种经验或这种使用。

### 0088

推论　[`conditionInUse`](../../PhilosophyLean/KantCritiques.lean#L3606)

若每条可用的途径都用到所说条件，每次经验又确有可用途径，则每次经验都能找到用到这个条件的一条途径。

~~~text
∀(X, R : 𝒰) (experience : X → Prop) (available : X → R → Prop) (uses : R → Prop) . Indispensable(experience, available, uses) ⟶ (∀(x : X) . experience(x) ⟶ (∃(r : R) . available(x, r))) ⟶ (∀(x : X) . experience(x) ⟶ (∃(r : R) . available(x, r) ∧ uses(r)))
~~~

**范围**　另列存在前提，以便从不可或缺的条件取得实例。先验演绎所须证明的是不可或缺性。

### 0089

推论　[`categoryRequirement`](../../PhilosophyLean/KantCritiques.lean#L3617)

若每次经验都有可用途径，这些途径必须用指定判断机能，判断与综合机能同一，综合又应用其对应范畴，那么每次经验都有应用指定范畴的途径。

~~~text
∀(X, R : 𝒰) (experiences : X → Prop) (available : X → R → Prop) (judge, synth : R → Function) (applies : R → Category → Prop) (f : Function) . (∀(x : X) . experiences(x) ⟶ (∃(r : R) . available(x, r))) ⟶ Indispensable(experiences, available, λ(r : R) . judge(r) = f) ⟶ (∀(r : R) . judge(r) = synth(r)) ⟶ (∀(r : R) . applies(r, category(synth(r)))) ⟶ (∀(x : X) . experiences(x) ⟶ (∃(r : R) . available(x, r) ∧ applies(r, category(f))))
~~~

**范围**　这里分别要求存在和不可绕过。结论只挑出一条见证，未反过来从举例推出不可绕过。

## 感官、想象力和原初统觉

[AA IV 74](<https://www.korpora.org/Kant/aa04/074.html>)

> drei ursprüngliche Quellen

在初版演绎第一节末，康德列出三种原初来源。感官先天地综观杂多，想象力综合这一杂多，原初统觉给予这一综合以统一。三种能力各有经验的使用，也各有专就形式而言的先验使用。

### 0090

概念与条件　[`sourcesOfOneSynthesis`](../../PhilosophyLean/KantCritiques.lean#L3632)

若感官已综观某一杂多，每项被综观的杂多都由想象力加以综合，原初统觉又给每一这种综合以统一，则有一项综合，所综合的正是所综观的这一杂多，这项综合也具有统一性。

~~~text
∀(M, S : 𝒰) (survey : M → Prop) (combine : M → S → Prop) (unity : S → Prop) (m : M) . survey(m) ⟶ (∀(x : M) . survey(x) ⟶ (∃(s : S) . combine(x, s))) ⟶ (∀(x : M) (s : S) . combine(x, s) ⟶ unity(s)) ⟶ (∃(s : S) . survey(m) ∧ combine(m, s) ∧ unity(s))
~~~

**范围**　按康德的指代固定同一杂多与同一综合。两项联结在此作为形成认识的条件给出。

## 概念所能关联的对象与可能经验

[AA IV 74–75](<https://www.korpora.org/Kant/aa04/075.html>)

> Bedingung einer möglichen Erfahrung

能给出对象的直观构成可能经验的全部领域。康德说，把纯知性概念联结起来，可能略去经验所必需的一项条件，如精神概念，也可能把概念扩展到越出经验所能容纳的范围，如上帝概念。概念的组成要素同所得对象能在经验中给出，须分别考察。

### 0091

推论　[`outsideExperience`](../../PhilosophyLean/KantCritiques.lean#L3643)

若一切有客观关系的概念都须有相应的可能直观，全无这种直观的概念就不具备所说的客观关系。

~~~text
∀(C, I : 𝒰) (objective : C → Prop) (possible : I → Prop) (corresponds : I → C → Prop) . (∀(c : C) . objective(c) ⟶ (∃(i : I) . possible(i) ∧ corresponds(i, c))) ⟶ (∀(c : C) . (∀(i : I) . possible(i) ⟶ ¬corresponds(i, c)) ⟶ ¬objective(c))
~~~

**范围**　这是否定性限制。哪几个纯知性概念正是可能经验所不可缺的，还要另证。

### 0092

推论　[`omittedCondition`](../../PhilosophyLean/KantCritiques.lean#L3655)

若一切可能直观都须满足某条件，而凡与所拟概念相应者都不满足它，便没有与这个概念相应的可能直观。

~~~text
∀(C, I : 𝒰) (corresponds : I → C → Prop) (possible, required : I → Prop) (c : C) . (∀(i : I) . possible(i) ⟶ required(i)) ⟶ (∀(i : I) . corresponds(i, c) ⟶ ¬required(i)) ⟶ ¬(∃(i : I) . possible(i) ∧ corresponds(i, c))
~~~

**范围**　第二个前提按排除满足该条件来读，比单纯没有提到条件更强。结论只检验这一充分条件，未判定精神自身是否可能。

## 把一段经历合在一起

[初版 A98–102 与 A119–126，AA IV 77–79、89–92](<https://www.korpora.org/Kant/aa04/078.html>)

> Würde der Zinnober

康德要说明直观的杂多怎样收摄在一起。画线、从一个中午数到下一个中午，都须在继续前进时仍能接起早先的部分。假如朱砂一会儿红、一会儿黑，忽轻忽重，想象力连在何种情况下唤回什么都无从练习。

### 0093

推论　[`unityA`](../../PhilosophyLean/KantCritiques.lean#L337)

在给定的三重综合结构中，对每一个有限截止点，都有某一意识伴随从第零项到该处的全部项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (a : Threefold(t)) (n : ℕ) . Unified(t, n)
~~~

**范围**　结构已经保证当前项被把握，早先各项可再生、被认出且归于当前活动。见证随截止点而选，不能径自提到全称量词外。

### 0094

推论　[`apprehensionOrder`](../../PhilosophyLean/KantCritiques.lean#L3669)

若从零到 n 加一的记录时刻严格递增，首尾就分属不同时刻，不可能全挤在同一刻。

~~~text
∀(clock : ℕ → ℕ) (n : ℕ) . Traversed(clock, n + 1) ⟶ clock(0) ≠ clock(n + 1) ∧ ¬(∃(k : ℕ) . ∀(i : ℕ) . i ≤ n + 1 ⟶ clock(i) = k)
~~~

**范围**　把先后写成严格递增是假设，还没有推得纯粹空间和时间的杂多如何被综摄。

### 0095

反例　[`cinnabar`](../../PhilosophyLean/KantCritiques.lean#L3679)

若相同线索对应一重一不重两例，线索本身没有准确的轻重判准。把实例本身也放进输入，便有这种判准。

~~~text
∀(X, K : 𝒰) (cue : X → K) (heavy : X → Prop) (a, b : X) . cue(a) = cue(b) ⟶ heavy(a) ⟶ ¬heavy(b) ⟶ ¬FormCriterion(cue, heavy) ∧ FormCriterion(λ(x : X) . ⟨cue(x), x⟩, heavy)
~~~

**范围**　后一个判准可直接诉诸实例，未找到新的经验规律。要求毫无差错的判定也强过经常发生的联想。

### 0096

推论　[`lostPart`](../../PhilosophyLean/KantCritiques.lean#L3692)

若在第 n 项不能回取早于它的某一项 i，就不能算在第 n 项回取了此前的每一项。

~~~text
∀(back : ℕ → ℕ → Prop) (i, n : ℕ) . i < n ⟶ ¬back(n, i) ⟶ ¬Recalled(back, n)
~~~

**范围**　证明采用逐项全可回取的强定义。画完一条线究竟须逐点记起，还是以别的方式保存先前结果，仍可细问。

## 计数中认出先前所加的单位

[初版 A103–106，AA IV 79–81](<https://www.korpora.org/Kant/aa04/079.html>)

> Einheiten

计数时若没有意识到眼前所列的单位正是先前逐次加上的那些单位，每次加一就会另起一次。康德允许这个意识十分模糊。三角形的例子进一步说明，表象同对象的关系涉及按一条规则把杂多综合起来。

### 0097

反例　[`repetitionNotRecognition`](../../PhilosophyLean/KantCritiques.lean#L3705)

可让一份回取关系在每处覆盖先前各项，同时在另一份归属记录里每项有自己的意识。后者连头两项都无共同归属，因而不能装入给定的三重综合结构。

~~~text
(∀(n : ℕ) . Recalled(λ(j, i : ℕ) . i < j, n)) ∧ (∀(n : ℕ) . accompanies(isolated, n, n)) ∧ ¬Unified(isolated, 1) ∧ ¬Nonempty(Threefold(isolated))
~~~

**范围**　公式把回取关系和归属记录并排列出，没有把回取本身定义成在某个主体内实际再现。二者怎样相联仍需前提。

### 0098

例证　[`recurringRule`](../../PhilosophyLean/KantCritiques.lean#L3719)

每个标签下都有同一组三边关联，还能找到两个不同的带标签顶点，同所有边的关联完全一致。

~~~text
(∀(tag : 𝔹) . ThreeSides(λ(p, l : Corner) . drawing(⟨tag, p⟩, l))) ∧ (∃(x, y : 𝔹 × Corner) . x ≠ y ∧ (∀(l : Corner) . drawing(x, l) ↔ drawing(y, l)))
~~~

**范围**　相异的是图形记录中的顶点项，未必是两个物理对象。可重复构造没有独自推出意识应有的统一。

## 每一段的统一与同一个归属者

[初版 A106–110，AA IV 81–84](<https://www.korpora.org/Kant/aa04/081.html>)

> zur Regel

康德说物体概念给外部显象的认识作规则，随后追问如何在众多表象中意识到综合机能的同一。若试把这件事改写成各段经验的共同归属，先有一个量词困难。

### 0099

反例　[`finiteUnityGap`](../../PhilosophyLean/KantCritiques.lean#L3747)

让编号 n 只伴随从零到 n 的各项。每个有限前段都有一个共同见证，整个无界序列却没有同一个见证。

~~~text
(∀(n : ℕ) . Unified(growing, n)) ∧ ¬Together(growing)
~~~

**范围**　这里特意把“所有”加强到一条无界记录的每一项。不能靠这个反例断言康德要求人实际遍历无穷。

### 0100

推论　[`sameOwner`](../../PhilosophyLean/KantCritiques.lean#L3752)

若各次综合活动都归于与第零次相同的主体，又允许把活动所伴随的每项转归其主体，整条表象序列便有同一个归属者。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (a : Threefold(t)) (owner : S → S) . (∀(i : ℕ) . owner(act(a, i)) = owner(act(a, 0))) ⟶ (∀(s : S) (i : ℕ) . accompanies(t, s, i) ⟶ accompanies(t, owner(s), i)) ⟶ Together(t)
~~~

**范围**　同一个主体是通过归属函数的条件引入的。主体能否认出自己的综合机能前后一致，仍未由这种编号说明。

## 联想得以可能的根据

[初版 A110–114，AA IV 84–86](<https://www.korpora.org/Kant/aa04/085.html>)

> Affinität des Mannigfaltigen

康德将客观方面使联想可能的根据称为杂多的亲和性。显象要属于同一个经验，必须依概念联结。以下先缩小到根据一条给定线索认定某项结果。

### 0101

反例　[`ownerNotRule`](../../PhilosophyLean/KantCritiques.lean#L3767)

一份记录可以全归同一主体，却无法凭始终相同的线索判定是否到了零号位置。

~~~text
Together(recordOfPast) ∧ ¬AffinityTest(λ(x : ℕ) . ⋆, λ(n : ℕ) . n = 0)
~~~

**范围**　这里故意让线索只有一个值，结果却分两种。共同主体本身不足以恢复所删的信息。

### 0102

推论　[`affinityByRule`](../../PhilosophyLean/KantCritiques.lean#L3773)

若同一线索下结果总保持，就存在一条只用线索而能准确判断结果的规则。

~~~text
∀(X, K : 𝒰) (cue : X → K) (outcome : X → Prop) . (∀(i, j : X) . cue(i) = cue(j) ⟶ outcome(i) ⟶ outcome(j)) ⟶ AffinityTest(cue, outcome)
~~~

**范围**　规则的存在可以通过收集所有成功线索来说明。已经一致、必然一致与人能实际学会这条规则，仍有距离。

## 能归于我的表象与此刻确实意识到的表象

[初版 A115–118 及 A117 注，AA IV 87–88。对读 A102](<https://www.korpora.org/Kant/aa04/087.html>)

> zu einem Bewußtsein gehören

各处的经验意识纵然零散，表象仍须能与一个意识相联。这里关心可能的自我归属。另一个困难在 A102 与 A118 的措辞，前者将再生综合列入先验活动，后者说只有生产性综合才先天，再生依赖经验条件。

### 0103

推论　[`commonApperception`](../../PhilosophyLean/KantCritiques.lean#L3781) · [C01](../../READINGS.md#c01)

每一表象都能进入某个经验意识，所有这种意识同归一个主体。若任一主体都能经由其所属的经验意识认领其中的表象，就有一个主体能认领所有表象。

~~~text
∀(R, E, S : 𝒰) (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R → Prop) . (∀(r : R) . ∃(e : E) . canEnter(r, e)) ⟶ (∃(s : S) . ∀(e : E) . belongs(e, s)) ⟶ (∀(r : R) (e : E) (s : S) . canEnter(r, e) ⟶ belongs(e, s) ⟶ canOwn(s, r)) ⟶ (∃(s : S) . ∀(r : R) . canOwn(s, r))
~~~

**范围**　共同主体已由第二前提给出。传递规则对任意主体成立，比只对所选主体成立更强。结论说能够归属，未要求同时在场。

### 0104

例证　[`capacityAndExercise`](../../PhilosophyLean/KantCritiques.lean#L3795)

可使一项先在条件处处成立，实际运用以它为前提，却只在一处出现。同一谓词却不能既处处成立又在一处不成立。

~~~text
(∃(prior, exercise : 𝔹 → Prop) . (∀(w : 𝔹) . prior(w)) ∧ (∀(w : 𝔹) . exercise(w) ⟶ prior(w)) ∧ exercise(true) ∧ ¬exercise(false)) ∧ ¬(∃(p : 𝔹 → Prop) . (∀(w : 𝔹) . p(w)) ∧ ¬p(false))
~~~

**范围**　把两段分别读成能力的条件与实际行使可以消去一种冲突。若两段都在谈同一意义下的再生综合，这种区分仍需文本根据。

## 一种表象唤起另一种的根据

[A119–125，AA IV 89–92，含 A120 注](<https://www.korpora.org/Kant/aa04/090.html>)

> die Association der Vorstellungen

知觉中已有想象力的活动。表象要能再生，须依规则彼此唤起。康德将这种联结的主观根据称作联想，继而追问何以现象本身适合这种联结，走到亲和性及生产性综合。

### 0105

反例　[`indiscriminate`](../../PhilosophyLean/KantCritiques.lean#L3805)

至少有两个不同表象时，若任一表象都唤起任一表象，后继无法唯一，也找不到一起点唤起这个却不唤起那个。

~~~text
∀(X : 𝒰) (a, b : X) . a ≠ b ⟶ (∀(next : X → X → Prop) . (∀(x, y : X) . next(x, y)) ⟶ ¬(∀(x, y, z : X) . next(x, y) ⟶ next(x, z) ⟶ y = z) ∧ ¬(∃(x, y, z : X) . next(x, y) ∧ ¬next(x, z)))
~~~

**范围**　后一项抓住无从选择的困难。前一项另试了唯一后继这一更强要求。按规则联结仍可有多种后继。

### 0106

推论　[`affinityChain`](../../PhilosophyLean/KantCritiques.lean#L3814)

若经验要求再生，再生要求联想，联想要求亲和性，亲和性要求生产性综合，则经验要求这种综合。缺少综合就没有经验。

~~~text
∀(experience, recall, association, affinity, productive : Prop) . (experience ⟶ recall) ⟶ (recall ⟶ association) ⟶ (association ⟶ affinity) ⟶ (affinity ⟶ productive) ⟶ (experience ⟶ productive) ∧ (¬productive ⟶ ¬experience)
~~~

**范围**　四个必要条件分别由读者交入。能力是否实际运用、感性材料从何而来、何以借统觉成为概念认识，都还需看原论证。

## 纯知性给自然一般立法

[A125–130，AA IV 92–95](<https://www.korpora.org/Kant/aa04/093.html>)

> Gesetzgebung für die Natur

康德从现象按规则统合才构成自然说起。纯知性给出自然一般的法则。具体的经验法则还需要感性内容。末尾又回到纯概念何以对对象有效的问题。

### 0107

例证　[`lawsLeaveMatter`](../../PhilosophyLean/KantCritiques.lean#L3828)

在两元素域上，有两种处处有值且各自单值的关系，在任何输入上给出的值都不同。

~~~text
∃(r, s : 𝔹 → 𝔹 → Prop) . SingleValued(r) ∧ SingleValued(s) ∧ (∀(x : 𝔹) . ∃(y : 𝔹) . r(x, y)) ∧ (∀(x : 𝔹) . ∃(y : 𝔹) . s(x, y)) ∧ (∀(x, y : 𝔹) . r(x, y) ⟶ ¬s(x, y))
~~~

**范围**　单值性只举出一种形式限制。对立的取值说明这点限制仍给具体内容留下余地。

### 0108

推论　[`soleGround`](../../PhilosophyLean/KantCritiques.lean#L3843)

设对象按自在之物或按现象来考虑。若按自在之物考虑，概念须取自对象或取自主体。取自对象就不独立于经验。若按自在之物考虑而概念取自主体，则仅凭主体所出的概念不能规定对象的性状。在这些假定下，兼有经验独立性与对象效力时就须按现象考虑。

~~~text
∀(inItself, external, internal, appearance, independent, valid : Prop) . inItself ∨ appearance ⟶ (inItself ⟶ external ∨ internal) ⟶ (external ⟶ ¬independent) ⟶ (inItself ⟶ internal ⟶ ¬valid) ⟶ independent ⟶ valid ⟶ appearance
~~~

**范围**　两次列尽可能和两项排除都是前提。这里的效力指足以规定对象的性状。康德在 AA IV 94 第 12 至 16 行否定只凭主体的表象就有这种根据。现象如何在同一意识中获得必然统一，还需要正面演绎。

## “我思”对我的一切表象的可能伴随

[B §§15–21、26，尤 B131–136、160 注，AA III 108–115、124](<https://www.korpora.org/Kant/aa03/108.html>)

> Ich denke

康德要求“我思”能够伴随我的一切表象。逐次有意识，尚未说明能把杂多合在一个自我意识里。再版又区分直观形式与作为对象表象的形式直观，并回指综合的统一。

### 0109

反例　[`pointwise_is_insufficient`](../../PhilosophyLean/KantCritiques.lean#L348)

任给自然数都可找到等于它的数。只取零和一，已找不到同一个数同时等于两者。

~~~text
(∀(i : ℕ) . ∃(a : ℕ) . a = i) ∧ ¬(∃(a : ℕ) . ∀(i : ℕ) . i ≤ 1 ⟶ a = i)
~~~

**范围**　数是标记，等号模拟伴随要求。这个例子检验“各有一个”与“同有一个”的量词次序。

### 0110

推论　[`unityB`](../../PhilosophyLean/KantCritiques.lean#L359)

给定表象流及一套统觉条件，每个有限前段都能由一个共同意识统合。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (b : Apperception(t)) (n : ℕ) . Unified(t, n)
~~~

**范围**　时间性及外表象的空间性借形式统一条件通到同一直观，再借综合统一条件得结论。共同者仍可随前段变动，未证整条流只有一个见证。

## 判断的功能与范畴

[A79、119–126，B §§19–20，AA III 115](<https://www.korpora.org/Kant/aa03/115.html>)

> Functionen zu urtheilen

第 20 节把直观中的杂多归入一个意识的活动认作判断的逻辑机能，并由后者说明直观服从范畴。条目选事件作具体试验。

### 0111

推论　[`categoryOfEvent`](../../PhilosophyLean/KantCritiques.lean#L375)

在所给知性结构中，若某段具备模型规定的事件经验条件，因果范畴便适用于这一段。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (n : ℕ) . Experience(t, u, n) ⟶ applies(u, causality, n)
~~~

**范围**　由给出、统一及事件等条件取得假言判断功能，继而用同一功能的规定过渡到范畴。单凭先后相随达不到这些条件。

## 普通逻辑撇开纯粹认识和经验认识的内容

[A130–132、B169–171，再版 B170 影印第 218 页，AA III 130、IV 95](<https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=218>)

> rein oder empirisch

普通逻辑抽去认识内容，无论认识是纯的还是经验的。先验逻辑须问纯概念的对象效力，因而专论判断力的使用。校记所涉 A131 与 B170 纸本均印 oder。项目再版电子转录第 4991 行的 und 不能作改版证据。

### 0112

校读　[`formalCanon`](../../PhilosophyLean/KantCritiques.lean#L4939)

可以有一项处处保真的蕴涵，前后件曾同时真，后件却不处处真，且仅凭恒定的形式标记无法判定它。

~~~text
∃(p, q : 𝔹 → Prop) . (∀(w : 𝔹) . p(w) ⟶ q(w)) ∧ (∃(w : 𝔹) . p(w) ∧ q(w)) ∧ ¬(∀(w : 𝔹) . q(w)) ∧ ¬FormCriterion(λ(x : 𝔹) . ⋆, q)
~~~

**范围**　例子只落实保真推理与对象判准间的距离。旧英文所列待核异读已据两版印本核清。关于理性的假相另见辩证论。

## 规则的掌握、个案的辨认和练习

[A132–134，AA IV 96–97，含续注](<https://www.korpora.org/Kant/aa04/097.html>)

> durch Beispiele

医师、法官或政治家可以熟记规则而用错。再加一条使用规则还要会使用它。康德在这里也谈实际练习与例子，既考察其助益，又担心人依靠范例而忽视规则自身。

### 0113

推论　[`ruleRegress`](../../PhilosophyLean/KantCritiques.lean#L4958)

若一个个案有按定义有限构成的教学过程，就至少有一个案能独立辨认。

~~~text
∀(Case : 𝒰) (discerns : Case → Prop) (needs : Case → Case → Prop) (x : Case) . Instruction(discerns, needs, x) ⟶ (∃(y : Case) . discerns(y))
~~~

**范围**　教学只容许直接辨认，或借已有教学过程的另一个案来教。对这种构造归纳，未裁决辨认能力怎样养成。

### 0114

例证　[`trainingAtOneCase`](../../PhilosophyLean/KantCritiques.lean#L4968)

两案互相依赖，每案都能再指向一案。完全不会独立辨认时，哪一案也教不成。会辨认其中指定的一案时，两案都能教。

~~~text
[needs : 𝔹 → 𝔹 → Prop ≔ λ(x, y : 𝔹) . y = notᵦ(x)] (∀(x : 𝔹) . ∃(y : 𝔹) . needs(x, y)) ∧ (∀(x : 𝔹) . ¬Instruction(λ(x′ : 𝔹) . ⊥, needs, x)) ∧ (∀(x : 𝔹) . Instruction(λ(y : 𝔹) . y = true, needs, x))
~~~

**范围**　循环依赖示范了规则齐全仍缺起点。把辨认范围从空改到一案，没有模拟练习本身的历程。

### 0115

反例　[`exampleAndMark`](../../PhilosophyLean/KantCritiques.lean#L4985)

可以同时有正例和反例，相关标志和偶然情形在所教各例上恰好一致，另有一例只具前者。第二坐标也不足以判定前者。

~~~text
∃(cases, mark, incidental : 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . cases(x) ∧ mark(x)) ∧ (∃(y : 𝔹 × 𝔹) . cases(y) ∧ ¬mark(y)) ∧ (∀(z : 𝔹 × 𝔹) . cases(z) ⟶ (mark(z) ↔ incidental(z))) ∧ (∃(z : 𝔹 × 𝔹) . mark(z) ∧ ¬incidental(z)) ∧ ¬FormCriterion(π₂, mark)
~~~

**范围**　模型把偶然情形安排在第二坐标。即使训练时每次都猜对，仍得检验用来判断的标志。

## 给出可应用的标志

[A135–136，AA IV 98](<https://www.korpora.org/Kant/aa04/098.html>)

> hinreichenden Kennzeichen

先验哲学须一般地指出对象在什么充分标志下能够被给予。接下来的图型论考察感性条件，原理部分考察在这些条件下适用的综合判断。

### 0116

推论　[`markInUse`](../../PhilosophyLean/KantCritiques.lean#L5003)

若一事可从标志完全判定，而线索相同总能保证标志相同，便也能从线索完全判定。

~~~text
∀(X, M, E : 𝒰) (cue : X → E) (mark : X → M) (suited : X → Prop) . FormCriterion(mark, suited) ⟶ (∀(x, y : X) . cue(x) = cue(y) ⟶ mark(x) = mark(y)) ⟶ FormCriterion(cue, suited)
~~~

**范围**　第二项保证线索分得足够细。判准的存在并不提供一套可直接执行的辨认算法。

## 盘子的圆、圆形与时间规定

[A137–140，AA IV 99–100，参照 A30–35、48–49](<https://www.korpora.org/Kant/aa04/099.html>)

> ein Drittes

盘子的圆可在几何圆中直观。若问因果性在哪里能这样看见，就遇到范畴同现象的异质。康德寻找一个第三者，时间规定依先天规则而有普遍性，同时一切经验表象又都在时间中。

### 0117

例证　[`middleHasTwoAspects`](../../PhilosophyLean/KantCritiques.lean#L5013)

把同质试解为有共同标志，可以两端各与中项有共同标志，两端之间却没有。

~~~text
∃(p, mid, q : 𝔹 → Prop) . Shares(p, mid) ∧ Shares(mid, q) ∧ ¬Shares(p, q)
~~~

**范围**　两次共用的标志容许不同。这个读法保留中介的工作，不能把同质径直当成传递关系。

### 0118

反例　[`twoWitnesses`](../../PhilosophyLean/KantCritiques.lean#L5026)

可以每个范畴各有相合的中项，每个对象也各有相合的中项，因果范畴和指定对象之间仍找不到同一个中项。

~~~text
∃(left : Category → 𝔹 → Prop) (right : 𝔹 → 𝟙 → Prop) . (∀(c : Category) . ∃(m : 𝔹) . left(c, m)) ∧ (∀(x : 𝟙) . ∃(m : 𝔹) . right(m, x)) ∧ ¬Mediated(left, right, causality, ⋆)
~~~

**范围**　两边的存在量词各自成立。图型的双重相合要求它们落在同一见证上。

### 0119

推论　[`temporalReach`](../../PhilosophyLean/KantCritiques.lean#L5035)

对一切时间性表象成立的条件，可移到一切被给予的表象上。对一切空间性表象成立的条件，可移到一切被给予的外表象上。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) . Transfers(temporal(s), given(s)) ∧ Transfers(spatial(s), λ(x : R) . given(s, x) ∧ outer(s, x))
~~~

**范围**　两次转移都用感性结构给出的包含关系。外表象作为心灵状态也在内感官中，因而同样受时间制约。

### 0120

反例　[`geometryAlone`](../../PhilosophyLean/KantCritiques.lean#L5041)

可令外表象非空且都属于内表象，并让空间和时间条件都能转给外表象，仍有时间条件不能转给全部内表象。

~~~text
∃(outer, inner, spatial, temporal : 𝔹 → Prop) . (∃(x : 𝔹) . outer(x)) ∧ (∀(x : 𝔹) . outer(x) ⟶ inner(x)) ∧ Transfers(spatial, outer) ∧ Transfers(temporal, outer) ∧ ¬Transfers(temporal, inner)
~~~

**范围**　这里特意撤去内感官以时间为形式的条件。几何例证补不回这一项。

## 五点的形象与给出数的形象的规则

[A140–142，AA IV 100–101。对读 A101–102、118、121、123、156–157，B §24](<https://www.korpora.org/Kant/aa04/101.html>)

> eine Regel der Synthesis der Einbildungskraft

五点是一个形象。若想一千，想到的可以是按一个概念把形象给出来的方法。三角形与狗的例子把问题带到纯粹形状和经验概念。康德又说这种图型法的细节很难揭示。

### 0121

推论　[`imageAndMethod`](../../PhilosophyLean/KantCritiques.lean#L5057)

按规定生成的点列，对每个数都有和从零起算的计数器相同的总量。固定任何一列点，总有一个数的点列与它不等长。

~~~text
∀(image : List(𝟙)) . (∀(n : ℕ) . len(dots(n)) = amount(countFrom(⟨0, 0⟩, n))) ∧ (∃(n : ℕ) . len(dots(n)) ≠ len(image))
~~~

**范围**　证明比较长度。方法可以反复调用，人眼能否一览一千点另当别论。

### 0122

推论　[`exemplarLimit`](../../PhilosophyLean/KantCritiques.lean#L5070)

若同类中有的对象具某特征而有的没有，就没有一件同类样本能在这一特征上代表全部。

~~~text
∀(X : 𝒰) (kind, facet : X → Prop) . (∃(a, b : X) . kind(a) ∧ kind(b) ∧ facet(a) ∧ ¬facet(b)) ⟶ ¬(∃(image : X) . kind(image) ∧ (∀(x : X) . kind(x) ⟶ (facet(x) ↔ facet(image))))
~~~

**范围**　直角和斜角三角形能作见证。狗例中的勾画规则也不能仅凭“四足”就成为物种鉴别法。

### 0123

校读　[`rebuildPrefix`](../../PhilosophyLean/KantCritiques.lean#L5080)

在总步数内任取一个截点，先数到这里再数余步，与一次数完所得状态相同。还可任设一关系，使一边逐段成立，另一边在零处不成立。

~~~text
∀(n : ℕ) . (∀(i : ℕ) . i ≤ n ⟶ countFrom(countFrom(⟨0, 0⟩, i), n ∸ i) = countFrom(⟨0, 0⟩, n)) ∧ (∃(actual : 𝔹 → ℕ → Prop) . (∀(i : ℕ) . i ≤ n ⟶ actual(true, i)) ∧ ¬actual(false, 0))
~~~

**范围**　后一个关系和计数没有联结公理。算式没证明实际记忆缺席时仍能计数。初版几处及再版第 24 节对再生的归属仍须分读。

**相关校读证明**　[KrV.replayCounter](../companion/KrV.md#s9)

## 逐次加一与同一时间的充实

[A142–143，AA IV 102，参照 A166–175](<https://www.korpora.org/Kant/aa04/102.html>)

> die successive Addition von Einem zu Einem

量的图型是数，逐次加上同质单位。质的图型则涉及感觉从零到某一程度怎样充实同一时间。这里还有“作为自在之物”一句，读到 A168 的“现象中的实在”时应保留措辞的差别。

### 0124

推论　[`equalParts`](../../PhilosophyLean/KantCritiques.lean#L5089)

相同大小的单位合 n 次，和等于 n 乘每单位的大小。

~~~text
∀(unitSize, n : ℕ) . SumOfParts(λ(x : ℕ) . unitSize, n) = n · unitSize
~~~

**范围**　所测大小和重复次数分开。二者在此都用自然数，连续量的构造还在模型之外。

### 0125

推论　[`degreeSteps`](../../PhilosophyLean/KantCritiques.lean#L5101)

取一个关系，称为「低于」。若每逢零低于 d，都有 c 使零低于 c 且 c 低于 d，就能从任一这样的 d 起依此关系往下走任意指定的有限步，末项仍高于零。

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ (∀(n : ℕ) (d : D) . below(zero, d) ⟶ Descent(below, zero, d, n))
~~~

**范围**　式中尚未要求「低于」排除自己低于自己。因此这一步没有断定每次必得不同的度。第 0148 条另加非对称性，才据此排除最小正度。

## 持存、依规则相继与同时并存

[A144，AA IV 103，回看 A107–117、B §27](<https://www.korpora.org/Kant/aa04/103.html>)

> in so fern sie einer Regel unterworfen ist

关系的图型分别涉及持存、按规则相继和依普遍规则相互配合的同时存在。以下专取相继，检验每次相继都有规则与在多次相继中沿用同一规则的条件。

### 0126

概念与条件　[`oneRuleIff`](../../PhilosophyLean/KantCritiques.lean#L5118)

存在对所有情形都适用的同一条线索判准，当且仅当跨情形任取两例，线索相同就能把结果之真从一例转给另一例。

~~~text
∀(W, X, K : 𝒰) (cue : W → X → K) (outcome : W → X → Prop) . CommonLaw(cue, outcome) ↔ (∀(w, v : W) (x, y : X) . cue(w, x) = cue(v, y) ⟶ outcome(w, x) ⟶ outcome(v, y))
~~~

**范围**　可交换两例得到反向。这是以真值随线索固定来试释规则，未建立不可逆的时间次序。

### 0127

反例　[`ruleInEachExperience`](../../PhilosophyLean/KantCritiques.lean#L5133)

可使每种情形内部各有判准，每种都有结果成立与不成立的例子，却没有一条跨情形的共同判准。

~~~text
∃(cue : 𝔹 → 𝔹 → 𝔹) (out : 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . AffinityTest(cue(w), out(w))) ∧ (∀(w : 𝔹) . ∃(a, b : 𝔹) . out(w, a) ∧ ¬out(w, b)) ∧ ¬CommonLaw(cue, out)
~~~

**范围**　同一线索在不同情形下给出相反结果。局部规律性乃至主观上不得不联想，都要另问其客观根据。

## 在某时、定时和一切时间

[A144–145，AA IV 103](<https://www.korpora.org/Kant/aa04/103.html>)

> das Dasein eines Gegenstandes zu aller Zeit

模态图型涉及综合与时间条件相合、在确定时间存在和在一切时间存在。相反规定可以先后属于一物，不能在同一时刻就同一方面并存。

### 0128

推论　[`modalTimes`](../../PhilosophyLean/KantCritiques.lean#L5147)

若存在总符合时间条件，则一切时间存在可推出在指定时刻存在，后者又可推出至少有一个相合的时刻。

~~~text
∀(T : 𝒰) (compatible, existsAt : T → Prop) (t : T) . (∀(s : T) . existsAt(s) ⟶ compatible(s)) ⟶ ((∀(s : T) . existsAt(s)) ⟶ existsAt(t)) ∧ (existsAt(t) ⟶ (∃(s : T) . compatible(s)))
~~~

**范围**　取定时刻给了存在见证。“符合”须由前提保证，未从时间推出知觉所需的质料。

### 0129

反例　[`timeAndModality`](../../PhilosophyLean/KantCritiques.lean#L5153)

某一情形下可在所有时刻存在，另一情形下任何时刻都不存在，且有相合的时刻，每次存在都符合时间条件。于是跨情形的必然性不成立。

~~~text
∃(compatible : 𝔹 → Prop) (existsAt : 𝔹 → 𝔹 → Prop) . (∀(w, t : 𝔹) . existsAt(w, t) ⟶ compatible(t)) ∧ (∀(t : 𝔹) . existsAt(true, t)) ∧ (∃(t : 𝔹) . compatible(t)) ∧ ¬(∃(t : 𝔹) . existsAt(false, t)) ∧ ¬Necessary(λ(w : 𝔹) . ∀(t : 𝔹) . existsAt(w, t))
~~~

**范围**　把情形和时间作两层指标，借以检查“所有”约束哪一层。情形全称是重构者另加的模态读法。

## 四组时间规定与各组范畴的图型

[A145–146，AA IV 103–104，参看 A79–80、93、111、119、125](<https://www.korpora.org/Kant/aa04/103.html>)

> die Zeitreihe, den Zeitinhalt, die Zeitordnung

时间系列、内容、秩序和时间全体按范畴表分组。量和质各在组上合说，关系和模态又分项叙述。由四组回到十二格，需要知道同组各项如何区分。

### 0130

反例　[`groupIsNotSlot`](../../PhilosophyLean/KantCritiques.lean#L5179)

把量栏的单一和全体互换，配上相应逆表，仍一一对应且保留各组，却改变了全称判断的配位。只要求属时间系列也不能保证非用单一不可。

~~~text
Mirrors(λ(f : Function) . switchQuantity(category(f)), λ(c : Category) . rowOf(switchQuantity(c))) ∧ (∀(f : Function) . aspect(switchQuantity(category(f))) = aspect(category(f))) ∧ switchQuantity(category(universal)) ≠ category(universal) ∧ ¬Indispensable(λ(x : 𝟙) . ⊤, λ(x : 𝟙) (c : Category) . aspect(c) = series, λ(c : Category) . c = unity)
~~~

**范围**　对换测试表的约束力。全称判断原配哪个范畴由程序中的表给定。

### 0131

推论　[`distinguishWithinGroup`](../../PhilosophyLean/KantCritiques.lean#L5191)

在范畴相等可判定时，一个特征能在每组内分清所有格，恰好等价于所有同时保持组和特征的候选配法都逐项等于原表。

~~~text
∀(D : 𝒰) (feature : Category → D) (compareSlot : DecidableEq(Category)) . (∀(c, d : Category) . aspect(c) = aspect(d) ⟶ feature(c) = feature(d) ⟶ c = d) ↔ (∀(candidate : Function → Category) . (∀(f : Function) . aspect(category(f)) = aspect(candidate(f))) ⟶ (∀(f : Function) . feature(category(f)) = feature(candidate(f))) ⟶ (∀(f : Function) . category(f) = candidate(f)))
~~~

**范围**　反向将一个无法分辨的格改指另一格。这里允许候选配法失去一一对应。

## 图型赋予范畴的意义与使用范围

[A145–147，AA IV 104–105](<https://www.korpora.org/Kant/aa04/104.html>)

> die Kategorien allererst realisiren

撤去感性条件，概念看似能用得更广。试看实体，若只剩可作主词而不作别物谓词的思想位置，便没有说明何物能在时间中持存。

### 0132

推论　[`useThroughSchema`](../../PhilosophyLean/KantCritiques.lean#L5217)

若每次经验有可用的途径，每条可用途径均须有同一中项联结所考察的范畴和该途径，且这种联结足以使范畴有效，则该范畴对每次经验都有效。

~~~text
∀(X, M, R : 𝒰) (experience : X → Prop) (available : X → R → Prop) (expresses : Category → M → Prop) (exhibited : M → R → Prop) (valid : Category → X → Prop) (c : Category) . (∀(x : X) . experience(x) ⟶ (∃(r : R) . available(x, r))) ⟶ Indispensable(experience, available, Mediated(expresses, exhibited, c)) ⟶ (∀(x : X) (r : R) (m : M) . available(x, r) ⟶ expresses(c, m) ⟶ exhibited(m, r) ⟶ valid(c, x)) ⟶ (∀(x : X) . experience(x) ⟶ valid(c, x))
~~~

**范围**　中项可随途径改变。模型分开假定无可绕过与足以授权两点，实际取一条途径即可完成推导。

### 0133

反例　[`bareSubject`](../../PhilosophyLean/KantCritiques.lean#L5231)

可令两物都占主词位置，都在某时出现，而单靠这个位置无法判定哪一个在所有时刻都在。

~~~text
∃(subject : 𝔹 → Prop) (present : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . subject(x)) ∧ (∀(x : 𝔹) . ∃(t : 𝔹) . present(x, t)) ∧ ¬FormCriterion(subject, λ(x : 𝔹) . ∀(t : 𝔹) . present(x, t))
~~~

**范围**　有无持存是这次试验的判项。“只能作主词”的逻辑条件简化成一个共同标记。

## 第一原理从认识的可能条件取得证明

[A148–150，AA IV 105–106](<https://www.korpora.org/Kant/aa04/105.html>)

> aus den subjectiven Quellen der Möglichkeit

有些原理已经是一切对象认识的根据，不能再向更高的对象知识求证。康德仍要求从认识何以可能追溯其根据。数学原理本身归数学，这里问其何以可能。

### 0134

推论　[`firstPrinciple`](../../PhilosophyLean/KantCritiques.lean#L5244)

若认识可能便有一条途径，否定原理会堵住全部途径，且该原理容许消去双重否定，则只要认识可能，原理即成立。

~~~text
∀(X, R : 𝒰) (possible : X → Prop) (route : X → R → Prop) (claim : X → Prop) . (∀(x : X) . possible(x) ⟶ (∃(r : R) . route(x, r))) ⟶ (∀(x : X) . ¬claim(x) ⟶ (∀(r : R) . ¬route(x, r))) ⟶ (∀(x : X) . ¬(¬claim(x)) ⟶ claim(x)) ⟶ (∀(x : X) . possible(x) ⟶ claim(x))
~~~

**范围**　前两项合起来先排除原理之否定。最后一步的逻辑条件单列，未假设每一命题都自动具有它。

## 矛盾律与“未受学的人”

[A150–154，AA IV 106–109](<https://www.korpora.org/Kant/aa04/108.html>)

> kein ungelehrter Mensch ist gelehrt

康德以“未受学”说明矛盾律在分析判断中的积极作用。若主词概念已包含这一标志，便可以直接否定“受过学”。若未受学只说明先前的情形，还须标明同时，因为后来可以受学。

### 0135

概念与条件　[`bothAnalyticUses`](../../PhilosophyLean/KantCritiques.lean#L5260)

若描述符合概念给定的正负标志，就没有一标志兼属正负，且描述肯定全部正标志、排除全部负标志。

~~~text
∀(M : 𝒰) (yes, no, d : M → Prop) . Accord(yes, no, d) ⟶ (∀(m : M) . yes(m) ⟶ ¬no(m)) ∧ (∀(m : M) . yes(m) ⟶ d(m)) ∧ (∀(m : M) . no(m) ⟶ ¬d(m))
~~~

**范围**　已有一个合乎全部规定的描述是前提。分析所用内容事先列入概念。

### 0136

例证　[`syntheticFork`](../../PhilosophyLean/KantCritiques.lean#L5266)

正负标志不相冲突时，任取尚未指定正负的标志，都能造出两个合规描述，分别取它和舍它。

~~~text
∀(M : 𝒰) (yes, no : M → Prop) (m : M) . (∀(a : M) . yes(a) ⟶ ¬no(a)) ⟶ ¬yes(m) ⟶ ¬no(m) ⟶ (∃(a, b : M → Prop) . Accord(yes, no, a) ∧ Accord(yes, no, b) ∧ a(m) ∧ ¬b(m))
~~~

**范围**　在表示标志的谓词上作扩展。两种描述都合规，还没说明对象能否这样出现。

### 0137

概念与条件　[`unlearned`](../../PhilosophyLean/KantCritiques.lean#L5278)

任何命题都不能同其否定并立。可以有一项性质在一个索引上无、另一索引上有。若主体已规定为人且未受学，便可直接取出未受学这一项。

~~~text
(∀(P : Prop) . ¬(P ∧ ¬P)) ∧ (∃(learned : 𝔹 → Prop) . ¬learned(false) ∧ learned(true)) ∧ (∀(man, learned : 𝔹 → Prop) (x : 𝔹) . man(x) ∧ ¬learned(x) ⟶ ¬learned(x))
~~~

**范围**　索引可读作两个时刻，未定义个人成长的因果过程。末句按主词概念分解，不再另添“同时”。

## 综合判断所及的对象

[A154–159，AA IV 109–111](<https://www.korpora.org/Kant/aa04/110.html>)

> in einer möglichen Erfahrung

综合判断越出已有概念。为说明这种联结的客观效力，康德把时间、想象力的综合和统觉的统一放在一起考察。最高原理谈及的对象限于可能经验。经验的条件之所以也约束对象，须从对象在经验中的呈现来理解。

### 0138

概念与条件　[`experienceToObject`](../../PhilosophyLean/KantCritiques.lean#L5291)

每次可能经验所呈现的每个对象都满足某条件，等价于凡能在某次可能经验中呈现的对象都满足该条件。

~~~text
∀(E, X : 𝒰) (possible : E → Prop) (shows : E → X → Prop) (condition : X → Prop) . (∀(e : E) . possible(e) ⟶ (∀(x : X) . shows(e, x) ⟶ condition(x))) ↔ (∀(x : X) . Presented(possible, shows, x) ⟶ condition(x))
~~~

**范围**　这是全称条件和存在见证间的换写。原句中何以受这些条件约束的论证，仍需另给。

### 0139

反例　[`transferNeedsRelevance`](../../PhilosophyLean/KantCritiques.lean#L5297)

即使每次可能经验自身都有某性质，也都呈现对象，仍可有一个这样呈现的对象缺少该性质。

~~~text
∃(possible, condition : 𝔹 → Prop) (shows : 𝔹 → 𝔹 → Prop) . (∀(e : 𝔹) . possible(e) ⟶ condition(e)) ∧ (∀(e : 𝔹) . possible(e) ⟶ (∃(x : 𝔹) . shows(e, x))) ∧ (∃(x : 𝔹) . Presented(possible, shows, x) ∧ ¬condition(x))
~~~

**范围**　这里刻意让经验和对象同域，以便两处都能询问同一性质。把经验的任一属性移给对象会失败。

### 0140

推论　[`framedObjects`](../../PhilosophyLean/KantCritiques.lean#L5307)

若可能经验所呈现的对象都符合感性给予条件，凡能这样呈现的对象必有时间形式，其中属外的还有空间形式。

~~~text
∀(E, X : 𝒰) (s : Sensibility(X)) (possible : E → Prop) (shows : E → X → Prop) . (∀(e : E) . possible(e) ⟶ (∀(x : X) . shows(e, x) ⟶ given(s, x))) ⟶ (∀(x : X) . Presented(possible, shows, x) ⟶ Framed(s, x))
~~~

**范围**　应用已给感性结构的两条约束。没有为某一个别自然规律作决定。

## 直观的条件和实存的条件

[A159–162，AA IV 111–113，参 B201–202 注](<https://www.korpora.org/Kant/aa04/112.html>)

> entweder mathematisch, oder dynamisch

知性原理的表要区分直观、知觉、经验中的关系和经验思维的公设。数学使用与动力学使用的确定性都涉及经验，但后一种要以有关实存的条件已经给出为前提。

### 0141

例证　[`conditionalNecessity`](../../PhilosophyLean/KantCritiques.lean#L5312)

可使一切情形下凡有某事件总有某关系，事件也确曾发生，而关系并非处处成立，且可有关系而无此事件。

~~~text
∃(event, related : 𝔹 × 𝔹 → Prop) . Necessary(λ(w : 𝔹 × 𝔹) . event(w) ⟶ related(w)) ∧ (∃(w : 𝔹 × 𝔹) . event(w)) ∧ ¬Necessary(related) ∧ (∃(w : 𝔹 × 𝔹) . related(w) ∧ ¬event(w))
~~~

**范围**　“必然”管辖整个条件句。见证刻意使事件和关系的外延有别。

## 画线时对同质杂多的逐次综合

[A162–163、B202–204，AA IV 113–114。对读 A25、32](<https://www.korpora.org/Kant/aa04/113.html>)

> ihrer Anschauung nach extensive Größen

初版说一切现象按其直观而言都是外延量，再版改以一切直观为主词并补论证。画线、生成一段时长的例子强调只有逐次综合同质杂多才能表象这个确定的整体。

### 0142

推论　[`positiveExtension`](../../PhilosophyLean/KantCritiques.lean#L5323)

在非负整数序列里，从某一前缀再加若干项，只要末次新增的项严格为正，总和就严格大于原前缀之和。

~~~text
∀(parts : ℕ → ℕ) (a, n : ℕ) . 0 < parts(a + n) ⟶ SumOfParts(parts, a) < SumOfParts(parts, a + (n + 1))
~~~

**范围**　无须之前每项都正。要断言每步都严格增加，就得逐步给出正量。

### 0143

反例　[`noProgress`](../../PhilosophyLean/KantCritiques.lean#L5333)

若每次都加零，从任意前缀继续任意正数步，前后总量相同。

~~~text
∀(a, n : ℕ) . SumOfParts(λ(x : ℕ) . 0, a) = SumOfParts(λ(x : ℕ) . 0, a + (n + 1))
~~~

**范围**　累加式本身没有保证进展，也没说对部分的认识必先于整体。对纯粹空间和时间整体的论述另有语境。

### 0144

推论　[`extensive`](../../PhilosophyLean/KantCritiques.lean#L386)

任取起点和项数，全段之和等于起点之前的和加上从起点开始的该段之和。

~~~text
∀(parts : ℕ → ℕ) (start, count : ℕ) . SumOfParts(parts, start + count) = SumOfParts(parts, start) + SumOfParts(λ(i : ℕ) . parts(start + i), count)
~~~

**范围**　切成前后两段不要求各小段等长。这里只能重组有限的和，不能据此将连续统化为这些小段。

## 数式与几何公理

[A163–166，AA IV 114–115](<https://www.korpora.org/Kant/aa04/114.html>)

> Zahlformeln

在同量上加减同量，七加五得十二，和能够普遍用于构造图形的几何命题，康德分三种情况说明。他还追问为什么纯数学适用于经验直观。

### 0145

校读　[`numberFormula`](../../PhilosophyLean/KantCritiques.lean#L5340)

十二分别不同于七和五。从七再走五步得一十两单，读为十二。两对量分别相等，则相加或在自然数内截断相减仍相等。

~~~text
12 ≠ 7 ∧ 12 ≠ 5 ∧ countFrom(⟨0, 7⟩, 5) = ⟨1, 2⟩ ∧ amount(countFrom(⟨0, 7⟩, 5)) = 12 ∧ (∀(a, b, c, d : ℕ) . a = b ⟶ c = d ⟶ a + c = b + d ∧ a ∸ c = b ∸ d)
~~~

**范围**　算得十二和十二不同于两个加数，都还不足以断言“合成两数”这个概念不包含结果。公式没有形式化概念分析。

**相关校读证明**　[KrV.regroup](../companion/KrV.md#s11) · [KrV.twoSizes](../companion/KrV.md#s12)

### 0146

推论　[`sameConstruction`](../../PhilosophyLean/KantCritiques.lean#L5351)

若经验中的构造均满足纯构造的条件，且纯构造都遵守某规律，经验构造中便没有违例。

~~~text
∀(X : 𝒰) (actual, pure, law : X → Prop) . (∀(x : X) . actual(x) ⟶ pure(x)) ⟶ (∀(x : X) . pure(x) ⟶ law(x)) ⟶ ¬(∃(x : X) . actual(x) ∧ ¬law(x))
~~~

**范围**　应用数学所需的共同综合由第一项承担。线和角无限可分没有在此证明。

## 可以越来越弱与处处连续

[A166–173、B207–212，AA IV 115–119](<https://www.korpora.org/Kant/aa04/117.html>)

> kein Theil einfach

预期的是凡感觉都有程度。康德经由红色、热、重力等例子论由给定的度到零的过渡，又把没有最小部分列作量之连续性的规定。用两种次序条件检验这几步。

### 0147

反例　[`noMinimumYetGap`](../../PhilosophyLean/KantCritiques.lean#L5366)

在零之外逐级减弱的序列中没有最弱的正样本，但第一和第二个正样本强弱有别，中间再无样本。

~~~text
¬(∃(d : Option(ℕ)) . fainter(none, d) ∧ (∀(c : Option(ℕ)) . fainter(none, c) ⟶ c = d ∨ fainter(d, c))) ∧ fainter(some(1), some(0)) ∧ ¬(∃(c : Option(ℕ)) . fainter(some(1), c) ∧ fainter(c, some(0)))
~~~

**范围**　把索引倒过来排强弱。近零处可一直减弱，两个任意正度之间仍可能有空隙。

### 0148

推论　[`noLeastIntensity`](../../PhilosophyLean/KantCritiques.lean#L398)

若较弱关系不容双向并立，每个正度与零之间又有正度，就没有一个正度等于或弱于所有正度。

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(a, b : D) . below(a, b) ⟶ ¬below(b, a)) ⟶ (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ ¬(∃(d : D) . below(zero, d) ∧ (∀(c : D) . below(zero, c) ⟶ c = d ∨ below(d, c)))
~~~

**范围**　非对称性也排除了自反。所得结论只排除最小正度。

## 十三枚塔勒与一段变化

[A169–172，AA IV 117–118，参看 A208–211](<https://www.korpora.org/Kant/aa04/118.html>)

> 13 Thaler

十三枚圆币作为钱币是反复计数所得的集合。着眼含银量时，单位和可分方式跟着改变。把这一段延长到变化过程时，康德暂时搁下关于原因的进一步问题。

### 0149

推论　[`coinsAndContent`](../../PhilosophyLean/KantCritiques.lean#L5389)

一到十三的整枚枚数有最小值。若每一份都含有某个更小的合格份，就不存在再无更小份的那一份。

~~~text
∀(D : 𝒰) (piece : D → Prop) (smaller : D → D → Prop) . (∀(x : D) . piece(x) ⟶ (∃(y : D) . piece(y) ∧ smaller(y, x))) ⟶ (∃(n : ℕ) . 0 < n ∧ n ≤ 13 ∧ (∀(m : ℕ) . 0 < m ⟶ m ≤ 13 ⟶ n ≤ m)) ∧ ¬(∃(x : D) . piece(x) ∧ (∀(y : D) . piece(y) ⟶ ¬smaller(y, x)))
~~~

**范围**　一是前半的见证。关于银的无限可分性以假设进入，未证明银的物理构成。

### 0150

校读　[`jump`](../../PhilosophyLean/KantCritiques.lean#L5401)

把时间索引分成各非空的两类，就能取一个过程分别达到两指定值，同时跳过异于两者的第三值。

~~~text
∀(D, T : 𝒰) (a, c, b : D) (cut : T → 𝔹) . (∃(t : T) . cut(t) = false) ⟶ (∃(t : T) . cut(t) = true) ⟶ c ≠ a ⟶ c ≠ b ⟶ (∃(course : T → D) . (∃(t : T) . course(t) = a) ∧ (∃(t : T) . course(t) = b) ∧ ¬(∃(t : T) . course(t) = c))
~~~

**范围**　时间、度都未设次序，甚至未要求两指定值相异。模型可用在有中间值的域上，关于连续或处处增长的过程还要加条件。

## 强度的减弱与空无的断定

[A172–175，AA IV 119–120](<https://www.korpora.org/Kant/aa04/119.html>)

> vom leeren Raume

实在的度可以不断减弱，到知觉不到时，仍缺少断定这一段空间或时间全然空无的依据。相等体积而重量相异的物体，引出康德对充实程度可以相异的说明。

### 0151

推论　[`threshold`](../../PhilosophyLean/KantCritiques.lean#L5418)

设强弱关系非对称，每个正度之下都有一个严格较弱的正度，阈值为正。若阈下所有度的记录都与零度相同，任意加工这些记录，都不能仅凭加工结果逐一判准是否为零。

~~~text
∀(D, E : 𝒰) (zero, limit : D) (weaker : D → D → Prop) . (∀(a, b : D) . weaker(a, b) ⟶ ¬weaker(b, a)) ⟶ (∀(d : D) . weaker(zero, d) ⟶ (∃(c : D) . weaker(zero, c) ∧ weaker(c, d))) ⟶ weaker(zero, limit) ⟶ (∀(record : D → E) . (∀(d : D) . weaker(d, limit) ⟶ record(d) = record(zero)) ⟶ (∀(F : 𝒰) (process : E → F) . ¬FormCriterion(λ(d : D) . process(record(d)), λ(d : D) . d = zero)))
~~~

**范围**　存在一个正度被阈值遮住。新测量、额外理论能否间接判空，此结论没有排尽。

### 0152

反例　[`equalVolume`](../../PhilosophyLean/KantCritiques.lean#L5438)

两区读数的和不能判定两区是否都不空。若单位读数固定为正整数，同样的整数倍总量就能推出份数相同。

~~~text
¬FormCriterion(twoRegions, noVoid) ∧ (∀(k, m, n : ℕ) . 0 < k ⟶ k · m = k · n ⟶ m = n)
~~~

**范围**　一加一与二加零等大。后半须固定单位并采用可加读法，康德没有据此给出比重差异的实测解释。

## 感觉的给予和感觉总有程度的先天判断

[A175–176、B217–218。初印影印第 208 页，再版第 266 页，校 AA IV 121、III 158](<https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=266>)

> daß sie einen Grad haben

旧印 A176、B218 的“感觉作为感觉如何给出”均印 a priori，学院版两处作 a posteriori。紧邻文字明说颜色、味道等性质凭经验给出，又说有程度可先天地认识。此处据这一上下文理解两句，各版本的字样分记。

### 0153

反例　[`degreeNotQuality`](../../PhilosophyLean/KantCritiques.lean#L5450)

即使所有样本都有正整数程度，仍可只看程度就分不清样本的性质。

~~~text
∃(degree : 𝔹 × ℕ → ℕ) . (∀(x : 𝔹 × ℕ) . 0 < degree(x)) ∧ ¬FormCriterion(degree, λ(x : 𝔹 × ℕ) . π₁(x) = true)
~~~

**范围**　构造让第二坐标决定程度，第一坐标标记性质。它检验同度异质的可能，不能裁定应当如何校字。

## 经验类比总原理的两种起笔

[A176–177、B218–219，AA IV 121–122、III 158–159](<https://www.korpora.org/Kant/aa03/158.html>)

> einer nothwendigen Verknüpfung der Wahrnehmungen

初版从诸现象就其实存而言在同一时间中的相互规定说起。再版先说经验只有通过对知觉必然联结的表象才可能，又追问在时间本身不能知觉时，客观次序从哪里来。

### 0154

推论　[`analogiesTransfer`](../../PhilosophyLean/KantCritiques.lean#L6880)

若每个经验判断恰合所指对象的实情，每个对象又都有判断指及，那么同一规则对一切对象判得准与对一切判断判得准等价。

~~~text
∀(E, O, K : 𝒰) (refers : E → O) (form : O → K) (rule : K → Prop) (holds : O → Prop) (judged : E → Prop) . (∀(e : E) . judged(e) ↔ holds(refers(e))) ⟶ (∀(x : O) . ∃(e : E) . refers(e) = x) ⟶ ((∀(x : O) . rule(form(x)) ↔ holds(x)) ↔ (∀(e : E) . rule(form(refers(e))) ↔ judged(e)))
~~~

**范围**　真值符合与指及范围齐备两项都不可默收。即使判得准，必然联结本身还要论证。

### 0155

推论　[`routeInB`](../../PhilosophyLean/KantCritiques.lean#L7643)

若获准的原理都必然，时间不可直见，同样记录又容许相反关系判断，且直见、记录判准、独立于经验的论证三路至少有一路成立，就能取得一份逐步都必然的规则符合论证。

~~~text
∀(W, K : 𝒰) (w : W) (record : W → K) (relation : W → Prop) (timeSeen : Prop) (L : (W → Prop) → Prop) (rule : W → Prop) . (∀(p : W → Prop) . L(p) ⟶ Necessary(p)) ⟶ ¬timeSeen ⟶ (∃(x, y : W) . record(x) = record(y) ∧ relation(x) ∧ ¬relation(y)) ⟶ timeSeen ∨ FormCriterion(record, relation) ∨ (∃(d : Ground(w, L, λ(v : W) . rule(v) ↔ relation(v))) . Independent(d)) ⟶ (∃(d : Ground(w, L, λ(v : W) . rule(v) ↔ relation(v))) . RequiredThroughout(d))
~~~

**范围**　穷尽途径是额外前提。把联结的表象加强到存在一份论证，并无要求经验主体亲自复述它。

### 0156

反例　[`outsidePossibleExperience`](../../PhilosophyLean/KantCritiques.lean#L6896)

所有可呈现的例子都能为真，并都可从形式判准认出。把同一要求扩大到未被呈现的对象，形式判准却可以失效。

~~~text
∃(give : 𝟙 → 𝔹) (form : 𝔹 → 𝟙) (holds : 𝔹 → Prop) . (∀(e : 𝟙) . holds(give(e))) ∧ FormCriterion(λ(e : 𝟙) . form(give(e)), λ(e : 𝟙) . holds(give(e))) ∧ ¬FormCriterion(form, holds)
~~~

**范围**　取唯一呈现项和额外一项，二者形式相同而实情有别。上项转移所需的覆盖范围在这里少了一块。

## 时间样态、时间关系与统觉

[A177–178、B219–220，初印影印第 209 页、再版第 268 页，AA IV 122、III 159。参 A182、215](<https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=268>)

> der allgemeinen Zeitbestimmung

持存、相继、同时列为时间的三种样态。稍后说时间中的关系只有相继和同时，又把持续理解为实存同作为量的时间的关系。这里还要从统觉的统一过渡到经验的时间规定必须服从规则。

### 0157

概念与条件　[`modesAndRelations`](../../PhilosophyLean/KantCritiques.lean#L7660)

用自然数定位，任两位置相同或一先一后，同时可以有一承担者在一切时刻都在，因而也在这两个位置上。

~~~text
∀(X : 𝒰) (date : X → ℕ) (a, b : X) . (date(a) = date(b) ∨ date(a) < date(b) ∨ date(b) < date(a)) ∧ (∃(p : ℕ → 𝟙 → Prop) . Lasts(p, ⋆) ∧ p(date(a), ⋆) ∧ p(date(b), ⋆))
~~~

**范围**　比较位置与跨位置持存可以并存。要数出恰好三条独立原理，仍缺从样态到原理的论证。

### 0158

校读　[`unitedYetUndetermined`](../../PhilosophyLean/KantCritiques.lean#L6908) · [C02](../../READINGS.md#c02)

在给定的过去记录中有同一主体伴随所有项。凡把零号、一号标得一样的次序标记，都判不出一项是否恰为零号。

~~~text
Together(recordOfPast) ∧ (∀(K : 𝒰) (order : ℕ → K) . order(0) = order(1) ⟶ ¬FormCriterion(order, λ(i : ℕ) . i = 0))
~~~

**范围**　这里只检验一项标记丢失的区分。旧英文所留异读已核，A177 和 B220 都印 allgemeinen，电子转录第 6168 行的 angeben 有误。

## 日光、数学比例与寻找第四项

[A178–180、B221–223，初印影印第 211 页、再版第 270 页，校 AA IV 122–123、III 160–161](<https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=270>)

> drei Glieder der Proportion

日光例中可以问若干月光照度合得多大。数学比例一段，A179 和 B222 纸本均写给两项得第三项，所引学院版作给三项得第四项。哲学类比只预示同所求项的关系，另给到经验里寻找的规则。

### 0159

推论　[`repeatedIllumination`](../../PhilosophyLean/KantCritiques.lean#L6919)

有一个正整数单位时，两次重复加法所得的总量相等，当且仅当各自的重复次数相同。

~~~text
∀(unitSize : ℕ) . 0 < unitSize ⟶ (∀(m, n : ℕ) . SumOfParts(λ(x : ℕ) . unitSize, m) = SumOfParts(λ(x : ℕ) . unitSize, n) ↔ m = n)
~~~

**范围**　这是正单位的消去律。“约二十万”保留约数，单位和可加性都须经验核定。

### 0160

校读　[`proportionalThird`](../../PhilosophyLean/KantCritiques.lean#L6927)

取正整数 a，令 b 为 a 乘任一自然数 k，则有唯一自然数 c 使 a 乘 c 等于 b 的平方。

~~~text
∀(a, k : ℕ) . 0 < a ⟶ ([b : ℕ ≔ a · k] ∃(c : ℕ) . a · c = b · b ∧ (∀(d : ℕ) . a · d = b · b ⟶ d = c))
~~~

**范围**　以连比例解释纸本的两项求第三项。k 也可为零，零时只谈交叉乘积。旧英文称 b 必为正倍数，范围偏小。

**相关校读证明**　[KrV.fourthTerm](../companion/KrV.md#s5)

### 0161

例证　[`searchForFourth`](../../PhilosophyLean/KantCritiques.lean#L6938)

固定前三项，可逐情形给出第四项，使两对的同类关系相应，有些候选会被排除。所得第四项都同类，但前三项不足以判断它的量是否为一。

~~~text
∀(a, b, c : 𝔹 × ℕ) . ∃(fourth : ℕ → 𝔹 × ℕ) . (∀(w : ℕ) . likeRelation(a, b, c, fourth(w))) ∧ (∃(excluded : 𝔹 × ℕ) . ¬likeRelation(a, b, c, excluded)) ∧ (∀(w, v : ℕ) . π₁(fourth(w)) = π₁(fourth(v))) ∧ ¬FormCriterion(λ(x : ℕ) . ⟨a, ⟨b, c⟩⟩, λ(w : ℕ) . π₂(fourth(w)) = 1)
~~~

**范围**　每种情形用函数选了一个值。未证明在每个情形内仅有一个合乎关系的候选。

## 图型随范畴一同用于现象

[A180–181、B223–224，AA IV 123–124](<https://www.korpora.org/Kant/aa04/124.html>)

> als restringirende Bedingung

康德先说在运用时图型代替范畴，随即用“更确切说”改成作为限制条件置于范畴之旁。形式试验把这种限制写作加上时间条件。

### 0162

概念与条件　[`schemaAsRestriction`](../../PhilosophyLean/KantCritiques.lean#L6958)

原功能与“原功能并满足时间条件”在所有项上等价，恰好当原功能已经保证时间条件。

~~~text
∀(X : 𝒰) (function, time : X → Prop) . (∀(x : X) . function(x) ↔ function(x) ∧ time(x)) ↔ (∀(x : X) . function(x) ⟶ time(x))
~~~

**范围**　只有在这个范围内才可省写限制。逻辑主词位置并未自行给出时间中的持存。

## 持存者为相继和同时提供时间参照

[第一类比 A182–183、B224–227，AA IV 124–125、III 162–163](<https://www.korpora.org/Kant/aa04/125.html>)

> das Substratum der empirischen Vorstellung der Zeit selbst

把握总在相继进行，现象却可同时存在。康德要在现象中找到持存者，好让不能被单独知觉的时间有经验表象。把参照、先后和量度分开，可看清分别需要哪些根据。

### 0163

反例　[`presenceNotDating`](../../PhilosophyLean/KantCritiques.lean#L6968)

同样的记录外加始终在场的同一参照，仍可容许一对对象在一例中同时，在另一例中先后，且前者始终不晚于后者。

~~~text
∃(record : 𝔹 → 𝔹 × 𝔹) (present : 𝔹 → ℕ → 𝟙 → Prop) . (∀(w : 𝔹) (t : ℕ) . present(w, t, ⋆)) ∧ (∀(w : 𝔹) . dating(w, false) ≤ dating(w, true)) ∧ ¬FormCriterion(λ(w : 𝔹) . ⟨record(w), present(w)⟩, λ(w : 𝔹) . dating(w, false) = dating(w, true))
~~~

**范围**　没有给出各对象和参照如何对应。参照在场这条信息就还定不出两件事的相对位置。

### 0164

推论　[`relativeSeries`](../../PhilosophyLean/KantCritiques.lean#L6982)

若两张自然数刻度都准确表示同一严格先后关系，它们对任意两项的先后和同时判断都相同。

~~~text
∀(X : 𝒰) (before : X → X → Prop) (p, q : X → ℕ) . (∀(x, y : X) . before(x, y) ↔ p(x) < p(y)) ⟶ (∀(x, y : X) . before(x, y) ↔ q(x) < q(y)) ⟶ (∀(x, y : X) . (p(x) < p(y) ↔ q(x) < q(y)) ∧ (p(x) = p(y) ↔ q(x) = q(y)))
~~~

**范围**　同刻读作同时，靠整数线序从双方都不先于对方推出同刻。并未证明必须用哪种参照。

### 0165

反例　[`durationNeedsScale`](../../PhilosophyLean/KantCritiques.lean#L6997)

有两套以自然数标示的刻度，在所有先后比较上一致。从零号读到一号，各取一号读数减去零号读数，不足减时记零。两套刻度所得的数不同。

~~~text
∃(p, q : ℕ → ℕ) . (∀(x, y : ℕ) . p(x) < p(y) ↔ q(x) < q(y)) ∧ q(1) ∸ q(0) ≠ p(1) ∸ p(0)
~~~

**范围**　把全部刻度加倍即可。谈同一物持续多久还需确定量度单位。

## 持存者的称名与实体的量

[A182–185、B224–228，AA IV 125–126、III 162–164](<https://www.korpora.org/Kant/aa03/162.html>)

> das Quantum derselben

初版原理以每个现象中的持存者与可变规定为题。再版原理明列实体的量不增不减。康德承认按持存性来称某物为实体后，再说实体持存便成了同语反复，因而必须说明现象中确有这样的基体。

### 0166

反例　[`namingNotExistence`](../../PhilosophyLean/KantCritiques.lean#L7009)

即使恰把始终在者称为实体，确有实体，而且每个规定都有某时在场的承担者，仍可有一规定不属于任何被称为实体的项。

~~~text
∃(present : 𝔹 → 𝔹 → Prop) (named : 𝔹 → Prop) (ofWhat : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . named(x) ↔ (∀(t : 𝔹) . present(t, x))) ∧ (∃(x : 𝔹) . named(x)) ∧ (∀(d : 𝔹) . ∃(t, x : 𝔹) . present(t, x) ∧ ofWhat(d, x)) ∧ ¬(∀(d : 𝔹) . ∃(x : 𝔹) . named(x) ∧ ofWhat(d, x))
~~~

**范围**　令这项规定只属于一个短暂者。由称名推出每个规定都归于持存者，会多走一步。

### 0167

反例　[`identityAndQuantum`](../../PhilosophyLean/KantCritiques.lean#L7092)

同一承担者在各时刻都相同，赋给它的量总为正而仍可随时改变。

~~~text
∃(carrier : ℕ → 𝟙 → 𝟙) (amount : ℕ → 𝟙 → ℕ) . (∀(i, j : ℕ) (s : 𝟙) . carrier(i, s) = carrier(j, s)) ∧ (∀(i : ℕ) (s : 𝟙) . 0 < amount(i, s)) ∧ ¬(∀(i, j : ℕ) (s : 𝟙) . amount(i, s) = amount(j, s))
~~~

**范围**　量在这里是自由赋值。要当作针对原理的反驳，须先说明这种量为何算实体的量，并排除只是状态的量。

### 0168

推论　[`quantifiedIdentity`](../../PhilosophyLean/KantCritiques.lean#L7103)

若两个时刻的清单逐位是同一项，各对象的量也各自相等，则任取前若干项，所得总量相等。

~~~text
∀(S : 𝒰) (who : ℕ → ℕ → S) (amount : ℕ → S → ℕ) (i, j : ℕ) . (∀(k : ℕ) . who(i, k) = who(j, k)) ⟶ (∀(x : S) . amount(i, x) = amount(j, x)) ⟶ (∀(n : ℕ) . SumOfParts(λ(k : ℕ) . amount(i, who(i, k)), n) = SumOfParts(λ(k : ℕ) . amount(j, who(j, k)), n))
~~~

**范围**　只要相应部分不变就可加总。用于全部实体还需列举无重无漏，个量不变也已假定。

## 称烟的重量与持存所及的过去

[A185–186、B228–230，AA IV 126–127、III 164–165。参 A206](<https://www.korpora.org/Kant/aa04/126.html>)

> wie viel wiegt der Rauch

康德从以木重减灰重来答烟重的例子，读出计算前已有的持存预设。他还指出“持存”一词易叫人只想到将来，而定时也涉及过去。谈无中生有时，他把断言限在经验领域。

### 0169

推论　[`smokeBalance`](../../PhilosophyLean/KantCritiques.lean#L7116)

设灰不重于木，木和额外投入的总重等于灰与烟的总重。木重减灰重等于烟重，恰好在额外投入为零时成立。

~~~text
∀(wood, ash, smoke, extra : ℕ) . ash ≤ wood ⟶ wood + extra = ash + smoke ⟶ (wood ∸ ash = smoke ↔ extra = 0)
~~~

**范围**　证明列明收支项目，预先接受平衡式。它检查例中算术及边界，未从燃烧推出守恒。

### 0170

反例　[`continuingAfterBirth`](../../PhilosophyLean/KantCritiques.lean#L7079)

可有一项恒在，任两时刻也都有共同参照，一切出现了的项此后都持续，却另有一项到第二时刻才出现。

~~~text
∃(p : ℕ → 𝔹 → Prop) . (∀(t : ℕ) . p(t, true)) ∧ (∀(i, j : ℕ) . JointAnchor(p, i, j)) ∧ (∀(x : 𝔹) (i, j : ℕ) . p(i, x) ⟶ i ≤ j ⟶ p(j, x)) ∧ p(1, false) ∧ ¬p(0, false)
~~~

**范围**　以后持续并不含先前已在。新项是否有资格称作实体，定义暂留开放。

### 0171

反例　[`creationQuestion`](../../PhilosophyLean/KantCritiques.lean#L7377)

两种情形中某物在所有时刻都出现，全部出现记录也就相同，却仍可对它是否依赖某一原因作不同判断。

~~~text
∃(appears : 𝔹 → ℕ → Prop) (depends : 𝔹 → Prop) . (∀(w : 𝔹) (t : ℕ) . appears(w, t)) ∧ ¬Settled(λ(w, v : 𝔹) . ∀(t : ℕ) . appears(w, t) ↔ appears(v, t), depends)
~~~

**范围**　依赖谓词尚无经验判准。这里检验经验记录的约束范围，保留超出经验后“原因”一词怎样使用的问题。

## 同一实体的状态变易

[A186–188、B230–232，AA IV 127–128](<https://www.korpora.org/Kant/aa04/127.html>)

> nur sein Zustand wechselt

运动是物质的一种积极规定。把偶性单列说话很方便，却容易误以为它能另自存在。康德接着规定变易须是同一对象一种存在方式继另一方式而来。

### 0172

例证　[`determinationsVary`](../../PhilosophyLean/KantCritiques.lean#L7131)

每项可为自身的承担者或归于一个自持的承担者。任一项出现都伴有其承担者。在此可以有一项常在，另一项依附于它且只在后一时刻出现。

~~~text
∃(bearer : 𝔹 → 𝔹) (has : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . substanceRole(bearer, x)) ∧ (∀(t, x : 𝔹) . has(t, x) ⟶ has(t, bearer(x))) ∧ (∀(t : 𝔹) . has(t, true)) ∧ bearer(false) ≠ false ∧ has(true, false) ∧ ¬has(false, false)
~~~

**范围**　依附用映射和在场条件表示。图中的两个位置并未赋予偶性独立实存。

### 0173

概念与条件　[`changeOfSubject`](../../PhilosophyLean/KantCritiques.lean#L7151)

某谓词在前一状态不成立、后一状态成立，足证两状态不同。已给的否定值转为肯定值符合变易测试，先前全无记录再有肯定值则不符合。

~~~text
∀(D : 𝒰) (p : D → Prop) (a, b : D) . ¬p(a) ⟶ p(b) ⟶ a ≠ b ∧ changed(some(false), some(true)) ∧ ¬changed(none, some(true))
~~~

**范围**　前后状态同属一物须另行认定。选项空值与有状态而性质为假分别编码。

### 0174

反例　[`datedBesideAnother`](../../PhilosophyLean/KantCritiques.lean#L7161)

可有常在者和后来才出现的一项，每项都归于自身，后来者却不归于常在者。

~~~text
∃(present : ℕ → 𝔹 → Prop) (belongs : 𝔹 → 𝔹 → Prop) . (∀(t : ℕ) . present(t, true)) ∧ present(1, false) ∧ ¬present(0, false) ∧ (∀(x : 𝔹) . belongs(x, x)) ∧ ¬belongs(false, true)
~~~

**范围**　与已在者相对定时和作为它的规定是两种关系。若要由前者推出后者，还欠联结根据。

## 各对时刻共有的参照与一贯持存者

[A182–189、B231–232，尤 AA III 166、IV 128](<https://www.korpora.org/Kant/aa03/166.html>)

> der empirischen Einheit der Zeit

结束第一类比时，康德认为实体的生灭会使现象分属彼此并列的时间，损害经验时间的统一。为了量出推论所需的条件，以下把共同定时简化为两时共有一个在场者，逐次改变参照条件。

### 0175

推论　[`firstAnalogy`](../../PhilosophyLean/KantCritiques.lean#L414)

若能共同定时就必须有共享的在场者，而前一时刻在场的在后一时刻都不在，就不能共同定时。

~~~text
∀(R, S : 𝒰) (dated : R → R → Prop) (appears : R → S → Prop) . (∀(x, y : R) . dated(x, y) ⟶ JointAnchor(appears, x, y)) ⟶ (∀(x, y : R) . (∀(s : S) . appears(x, s) ⟶ ¬appears(y, s)) ⟶ ¬dated(x, y))
~~~

**范围**　这是逐对条件的逆否使用。还没得到贯穿全部时刻的一个在场者。

### 0176

反例　[`pairwiseNotPersistent`](../../PhilosophyLean/KantCritiques.lean#L1455)

三个时刻中每一对都有共同在场者，却没有一个贯穿全部时刻。

~~~text
∃(appears : Fin(3) → Fin(3) → Prop) . (∀(x, y : Fin(3)) . JointAnchor(appears, x, y)) ∧ ¬(∃(s : Fin(3)) . ∀(x : Fin(3)) . appears(x, s))
~~~

**范围**　三个候选各缺席一次。若另要求离去者不再出现，应改看下面的无限例。

### 0177

推论　[`referenceCriterion`](../../PhilosophyLean/KantCritiques.lean#L1471)

设每一时刻与参照时刻都有共同在场者。一贯持存者存在，当且仅当参照时在场者中有一个覆盖所有这些候选各自在场的全部时刻。

~~~text
∀(T, S : 𝒰) (appears : T → S → Prop) (ref : T) . (∀(t : T) . JointAnchor(appears, ref, t)) ⟶ ((∃(s : S) . ∀(t : T) . appears(t, s)) ↔ (∃(s : S) . appears(ref, s) ∧ (∀(b : S) . appears(ref, b) ⟶ (∀(t : T) . appears(t, b) ⟶ appears(t, s)))))
~~~

**范围**　逆向先就任一时刻取共同候选，再用覆盖条件。候选彼此无需相同。

### 0178

推论　[`oneAtReference`](../../PhilosophyLean/KantCritiques.lean#L1484)

若各时刻都能与参照时刻找到共同在场者，且参照时在场的任两项都相同，便有一位贯穿全部时刻。

~~~text
∀(T, S : 𝒰) (appears : T → S → Prop) (ref : T) . (∀(t : T) . JointAnchor(appears, ref, t)) ⟶ (∀(b, c : S) . appears(ref, b) ⟶ appears(ref, c) ⟶ b = c) ⟶ (∃(s : S) . ∀(t : T) . appears(t, s))
~~~

**范围**　让参照时刻同自身比较可得至少一位。时间的单一性本身没有规定候选的数目。

### 0179

推论　[`oneTime`](../../PhilosophyLean/KantCritiques.lean#L2367)

若每一时刻都与基准时刻共享某项，且任意两次这种比较中充当共同项的总是同一项，则它在一切时刻都在。

~~~text
∀(T, S : 𝒰) (seen : T → S → Prop) (base : T) . (∀(t : T) . JointAnchor(seen, base, t)) ⟶ (∀(t, u : T) (a, b : S) . seen(base, a) ⟶ seen(t, a) ⟶ seen(base, b) ⟶ seen(u, b) ⟶ a = b) ⟶ (∃(s : S) . ∀(t : T) . seen(t, s))
~~~

**范围**　比较也可取基准时刻自己，故这项一致要求已很强。原文还要说明经验时间为何需要这种同一性。

### 0180

反例　[`shiftingAnchor`](../../PhilosophyLean/KantCritiques.lean#L2378)

令第 k 位从零号时刻留到 k 号时刻为止。任意两时刻仍有共同在场者，没有哪一位永远在场。

~~~text
(∀(t, u : ℕ) . JointAnchor(λ(n, k : ℕ) . n ≤ k, t, u)) ∧ ¬(∃(k : ℕ) . ∀(t : ℕ) . t ≤ k)
~~~

**范围**　此例让候选无限且离去后不再回来。时间次序从始至终只有一条。

## 若开头的候选只有有限多个

[A188–189、B231–232，AA IV 128](<https://www.korpora.org/Kant/aa04/128.html>)

> nur eine Zeit

沿用上一组的问题，再试一个弱于开头仅有一项的办法。把最初的在场者编成有限表，并限制它们离去后的情形。原文把经验判准留待下文，这张表是重构所加。

### 0181

推论　[`finiteAlternatives`](../../PhilosophyLean/KantCritiques.lean#L7028)

若每个候选一旦缺席就不再出现，且对每位都有恒在或有一次缺席的分支，则任给有限表，或表中有恒在者，或从某时起全表为空。

~~~text
∀(S : 𝒰) (p : ℕ → S → Prop) . (∀(s : S) (i, j : ℕ) . i ≤ j ⟶ ¬p(i, s) ⟶ ¬p(j, s)) ⟶ (∀(s : S) . Lasts(p, s) ∨ (∃(i : ℕ) . ¬p(i, s))) ⟶ (∀(candidates : List(S)) . (∃(s : S) . s ∈ candidates ∧ Lasts(p, s)) ∨ (∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ (∀(s : S) . s ∈ candidates ⟶ ¬p(t, s))))
~~~

**范围**　后一分支取有限多个缺席时间的上界。逐项的析取作为输入明列。

### 0182

推论　[`anchorWithFiniteCandidates`](../../PhilosophyLean/KantCritiques.lean#L7055)

若有限表收全最初在场者，以后每时都有其中一位在场，最初者晚时在场保证此前在场，且有逐项的恒在或缺席分支，则至少有一位恒在。

~~~text
∀(S : 𝒰) (p : ℕ → S → Prop) (base : List(S)) . (∀(x : S) . p(0, x) ⟶ x ∈ base) ⟶ (∀(t : ℕ) . JointAnchor(p, 0, t)) ⟶ (∀(s : S) (i, j : ℕ) . p(0, s) ⟶ i ≤ j ⟶ p(j, s) ⟶ p(i, s)) ⟶ (∀(s : S) . Lasts(p, s) ∨ (∃(i : ℕ) . ¬p(i, s))) ⟶ (∃(s : S) . Lasts(p, s))
~~~

**范围**　始终有人可选排除了最终全空。所获只是存在一位，未得每个实体各自持存。

## 第二类比预记中的同一主体

[B232–234，AA III 166–167，参再版导论 II](<https://www.korpora.org/Kant/aa03/167.html>)

> eben dasselbe Subject

再版证明前的预记重申变易要求同一主体的两种相反规定。接下来才转入一个状态如何依规则跟在另一个之后。条目先定变易的含义，再列从记录认作事件所需的假定。

### 0183

概念与条件　[`noCreation`](../../PhilosophyLean/KantCritiques.lean#L1420)

给定任意状态记录，只要任一端是空值，前后就不满足这里的变易定义。

~~~text
∀(a : Option(𝔹)) . ¬changed(none, a) ∧ ¬changed(a, none)
~~~

**范围**　空值读成承担者缺席时，这个定义排除了把其产生或消灭直接称为它的变易。没有因此排除产生本身。

### 0184

推论　[`persistenceToOrder`](../../PhilosophyLean/KantCritiques.lean#L1438)

若各情形具备三重综合或统觉结构，有相应知性与图型，并把相邻记录的变易认作事件，那么每处这种变易都有一个按规则必须在先且不能倒置的前项。

~~~text
∀(W, R, S : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ (∀(observed : W → ℕ → Option(𝔹)) . (∀(w : W) (n : ℕ) . changed(observed(w, n), observed(w, n + 1)) ⟶ event(u(w), n)) ⟶ Necessary(λ(w : W) . ∀(n : ℕ) . changed(observed(w, n), observed(w, n + 1)) ⟶ ObjectiveOrder(k(w), n)))
~~~

**范围**　结论的前项是存在量化的，未必就是紧邻记录。关键的事件识别从外部给入，未从两条不同记录直接推出。

## 从屋顶看到地基和看船顺流而下

[第二类比 A189–193、B232–238，AA IV 128–131。参 B §26、导论 I–II](<https://www.korpora.org/Kant/aa04/130.html>)

> ein Schiff den Strom hinab treiben

观看房屋可以从上往下，也可以反过来。看这条船顺流而下，先在上游、后在下游的次序却有对象方面的规定。两例中的表象都相继来到，康德要解释在什么条件下能把相继判给对象。

### 0185

反例　[`shipOrder`](../../PhilosophyLean/KantCritiques.lean#L2387)

两个情形都许正向，只有一个许反向。只知正向不足以断定不可逆。另可固定整套船行次序与不可逆那例相同，仍判不定指定的原因。

~~~text
∃(order, voyage : 𝔹 → 𝔹 → 𝔹 → Prop) (cause : 𝔹 → 𝔹) . (∀(w : 𝔹) . order(w, false, true)) ∧ order(false, true, false) ∧ ¬order(true, true, false) ∧ ¬Settled(λ(u, v : 𝔹) . order(u, false, true) ↔ order(v, false, true), λ(w : 𝔹) . ¬order(w, true, false)) ∧ (∀(u, a, b : 𝔹) . voyage(u, a, b) ↔ order(true, a, b)) ∧ ¬Settled(λ(u, v : 𝔹) . ∀(a, b : 𝔹) . voyage(u, a, b) ↔ voyage(v, a, b), λ(w : 𝔹) . cause(w) = true)
~~~

**范围**　次序和具体原因在构造中分开变化。知道发生的方向并不等于知道哪一种力使船移动。

### 0186

推论　[`bothDeductions`](../../PhilosophyLean/KantCritiques.lean#L441)

给定知性和图型结构，有三重综合或有统觉结构，便可对每一被认作事件的项找出依规则不可颠倒的前项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) . Nonempty(Threefold(t)) ∨ Nonempty(Apperception(t)) ⟶ (∀(n : ℕ) . event(u, n) ⟶ ObjectiveOrder(k, n))
~~~

**范围**　两种演绎在这里供给所需的统一条件。图型条件另规定因果范畴如何给出有方向的次序。

### 0187

推论　[`strictOrder`](../../PhilosophyLean/KantCritiques.lean#L456)

在所给的一族情形里，若每处都具备上述两条进路之一，则各处各事件的客观次序都无例外，且“凡事件皆有这种次序”在整族成立。

~~~text
∀(R, S, W : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ NoException(λ(w : W) . event(u(w)), λ(w : W) . ObjectiveOrder(k(w))) ∧ Necessary(λ(w : W) . ∀(n : ℕ) . event(u(w), n) ⟶ ObjectiveOrder(k(w), n))
~~~

**范围**　无例外与必然用同一族上的全称量化表达。选哪些情形进入这一族并未由量词本身决定。

### 0188

例证　[`changeAndPurity`](../../PhilosophyLean/KantCritiques.lean#L465)

给定一族情形和相应的图型，每一情形都具备三重综合或统觉的条件。任取其中一项为实际情形。若变易概念取自经验，就有一份论证，结论为凡事件都有客观次序。它的推理根据独立于经验，概念材料却不纯粹。

~~~text
∀(R, S, W : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ (∀(actual : W) (borrowedChange : Prop) . borrowedChange ⟶ (∃(proof : Ground(actual, Necessary, λ(w : W) . ∀(n : ℕ) . event(u(w), n) ⟶ ObjectiveOrder(k(w), n))) . Independent(proof) ∧ ¬Pure(proof, borrowedChange)))
~~~

**范围**　这棵树把已证在整族成立的命题直接许可为原则。它演示两种要求的分离，未独立证明这样许可的认识论资格。

### 0189

校读　[`house`](../../PhilosophyLean/KantCritiques.lean#L477)

若对某项的所有在先关系都允许颠倒，就不能满足模型为该项规定的事件经验条件。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) (n : ℕ) . (∀(a : R) . order(k, n, a, item(t, n)) ⟶ order(k, n, item(t, n), a)) ⟶ ¬Experience(t, u, n)
~~~

**范围**　此处名为 Experience 的谓词含认作事件这一项。观察房屋仍然可以是通常所说的经验。

### 0190

反例　[`onePassCannotDecide`](../../PhilosophyLean/KantCritiques.lean#L7172)

可以安排两种情形都记录到同一正向经过。给这样的记录添上任意完全由这项信息决定的细节，仍不能判定反向是否不许可。

~~~text
∃(order : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . order(w, false, true)) ∧ (∀(D : 𝒰) (detail : 𝔹 → D) . (∀(v, w : 𝔹) . (order(v, false, true) ↔ order(w, false, true)) ⟶ detail(v) = detail(w)) ⟶ ¬FormCriterion(detail, λ(w : 𝔹) . ¬order(w, true, false)))
~~~

**范围**　“完全由它决定”限制了可添的资料。另做一次反向考察可能带来新信息。

## 先行状态中规定后继的条件

[A193–195、198，AA IV 131–132、134，参 A144](<https://www.korpora.org/Kant/aa04/131.html>)

> die Bedingung zu einer Regel

发生的东西必须以某物在先，且在先者中要有规则的条件。以下把前一状态按指定描述记录，只允许在这种记录上挑选充分标志。

### 0191

概念与条件　[`sufficientAt`](../../PhilosophyLean/KantCritiques.lean#L7190)

某例具有保证事件的前项标志，恰好当一切与该例前项描述相同的情形都发生这件事。

~~~text
∀(W, K : 𝒰) (prior : W → K) (happens : W → Prop) (x : W) . HasGround(prior, happens, x) ↔ (∀(v : W) . prior(x) = prior(v) ⟶ happens(v))
~~~

**范围**　正向沿等值转移。反向直接拿“等于这一整份描述”作标志。若要求标志能单独观测或有解释力，就要重审逆向。

### 0192

推论　[`allEventsRule`](../../PhilosophyLean/KantCritiques.lean#L7201)

每个发生例都有这种充分标志，等价于仅凭前项描述便能完整判定事件发生与否。

~~~text
∀(W, K : 𝒰) (prior : W → K) (event : W → Prop) . (∀(x : W) . event(x) ⟶ HasGround(prior, event, x)) ↔ FormCriterion(prior, event)
~~~

**范围**　一个全局判准可以汇集不同标志。它是谓词，未要求人能计算或已经发现它。

## 经验的形成与原因概念的明晰

[AA IV 132](<https://www.korpora.org/Kant/aa04/132.html>)

> die logische Klarheit

从屡次观察到一种现象随另一现象而来，可以在使用过一条规则后把它想清楚。康德承认原因概念的逻辑明晰要以此前的经验使用为条件，又说，对这条规则的顾及作为现象在时间中综合统一的条件，先天地奠定了这种经验的根据。

### 0193

推论　[`useBeforeClarification`](../../PhilosophyLean/KantCritiques.lean#L7255)

若规则的逻辑明晰以此前在经验中的使用为前提，这条规则在那一经验里的使用又制约现象的综合统一，则对已经想清楚的规则，都可指出一项经验，在其中这条规则已经被使用并制约综合统一。

~~~text
∀(R, E : 𝒰) (clear : R → Prop) (used, unifies : R → E → Prop) . (∀(r : R) . clear(r) ⟶ (∃(e : E) . used(r, e))) ⟶ (∀(r : R) (e : E) . used(r, e) ⟶ unifies(r, e)) ⟶ (∀(r : R) . clear(r) ⟶ (∃(e : E) . used(r, e) ∧ unifies(r, e)))
~~~

**范围**　规则变量只及所讨论的因果规则。此前使用与作为统一的根据分列为前提。没有从时间上的先后推出先天性。

## 另加表象与表象联结的必然性

[AA IV 133](<https://www.korpora.org/Kant/aa04/133.html>)

> objective Bedeutung

把一项表象叫作对象，还须说明它怎样具有客观意义。康德在这里转到各项表象的联结。把表象关联到对象，使表象之间的联结取得一定的必然性，服从一条规则。

### 0194

辅助引理　[`furtherRepresentations`](../../PhilosophyLean/KantCritiques.lean#L7266)

若初始记录不足以判定一项断言，任取迭代次数和逐步作用在当时记录上的更新函数，都有依它们生成的记录序列，到指定步仍不足以判定该断言。

~~~text
∀(W, E : 𝒰) (p : W → Prop) (initial : W → E) . ¬FormCriterion(initial, p) ⟶ (∀(n : ℕ) (next : ℕ → E → E) . ∃(record : ℕ → W → E) . (∀(w : W) . record(0, w) = initial(w)) ∧ (∀(i : ℕ) (w : W) . record(i + 1, w) = next(i, record(i, w))) ∧ ¬FormCriterion(record(n), p))
~~~

**范围**　这是对单靠已有记录反复加工所作的检验，更新函数没有新输入。原段论证客观意义所涉及的规则约束还需另行说明。

## 有向的经过和决定后继的条件

[A194、198–202，AA IV 131、133–136](<https://www.korpora.org/Kant/aa04/135.html>)

> nach einer Regel folgt

从先后固定再走到有充分根据，必须说明先行状态的哪些规定保证后项。先把前项记得粗些或细些，再问若后继确实被决定，一整列状态能固定到什么程度。

### 0195

反例　[`irreversibleBranch`](../../PhilosophyLean/KantCritiques.lean#L7211)

可令两情形所有次序完全相同，零在一前且不许可反向，所记前项也一样。指定事件确在一例发生，却无基于这份记录的充分标志，也无全局判准。

~~~text
∃(order : 𝔹 → ℕ → ℕ → Prop) (before : 𝔹 → ℕ) (event : 𝔹 → Prop) . (∀(w : 𝔹) . order(w, 0, 1) ∧ ¬order(w, 1, 0)) ∧ (∀(w, v : 𝔹) (i, j : ℕ) . order(w, i, j) ↔ order(v, i, j)) ∧ (∀(w, v : 𝔹) . before(w) = before(v)) ∧ event(true) ∧ ¬HasGround(before, event, true) ∧ ¬FormCriterion(before, event)
~~~

**范围**　这里不可逆的是次序，前项资料没有包括一切可能的相关差异。

### 0196

推论　[`refinePrior`](../../PhilosophyLean/KantCritiques.lean#L7228)

若粗记录由细记录遗忘部分信息而来，粗记录已能为某例提供充分标志，则细记录也能。

~~~text
∀(W, K, L : 𝒰) (fine : W → L) (forget : L → K) (p : W → Prop) (x : W) . HasGround(λ(w : W) . forget(fine(w)), p, x) ⟶ HasGround(fine, p, x)
~~~

**范围**　把原标志与遗忘函数复合即可。反过来丢失的可能正是有用条件。

### 0197

例证　[`conditionalYetSeveralCauses`](../../PhilosophyLean/KantCritiques.lean#L7235)

可以每个发生例都有充分标志，不同的完整前项都伴有这一事件，也有事件不发生的情形，且两坐标各自都不足以判定。

~~~text
∃(prior : 𝔹 × 𝔹 → 𝔹 × 𝔹) (event : 𝔹 × 𝔹 → Prop) . (∀(w : 𝔹 × 𝔹) . event(w) ⟶ HasGround(prior, event, w)) ∧ (∃(u, v : 𝔹 × 𝔹) . event(u) ∧ event(v) ∧ prior(u) ≠ prior(v)) ∧ (∃(u : 𝔹 × 𝔹) . ¬event(u)) ∧ ¬FormCriterion(λ(w : 𝔹 × 𝔹) . π₁(prior(w)), event) ∧ ¬FormCriterion(λ(w : 𝔹 × 𝔹) . π₂(prior(w)), event)
~~~

**范围**　不同记录通向同一结果，未据此把每个记录都认作独立的物理原因。

### 0198

推论　[`determinedSeries`](../../PhilosophyLean/KantCritiques.lean#L7286)

若一步关系从同一起点出发至多通到一个后继，两列各步都服从该关系的状态只要起点相同，便逐项相同。

~~~text
∀(State : 𝒰) (step : State → State → Prop) . (∀(x, a, b : State) . step(x, a) ⟶ step(x, b) ⟶ a = b) ⟶ (∀(p, q : ℕ → State) . (∀(i : ℕ) . step(p(i), p(i + 1))) ⟶ (∀(i : ℕ) . step(q(i), q(i + 1))) ⟶ p(0) = q(0) ⟶ (∀(i : ℕ) . p(i) = q(i)))
~~~

**范围**　单值性已经给定，序列也已给出。没有证明任一状态都有后继，更没有由一个事件推出所有自然过程都如此决定。

## 同时起作用的球与凹痕

[A202–204、B247–249，AA IV 136–137](<https://www.korpora.org/Kant/aa04/136.html>)

> die Ordnung der Zeit

炉子与室温、球与垫上的凹痕、杯与水的例子使因果次序遇到一个困难。原因的作用可以同直接效果同时。康德先说放下球以后枕面怎样改变，再说枕面原已有凹痕时，铅球不会因此随后出现。

### 0199

推论　[`cushionSequence`](../../PhilosophyLean/KantCritiques.lean#L7302)

若平坦时无痕，在先前平坦的枕面放球即有凹痕，且有这样一次放球，又有一处已有凹痕而未随之出现铅球，则放球的历程中有从无痕到放球时有痕的变化，而「有凹痕就会随之出现铅球」不普遍成立。

~~~text
∀(H, T : 𝒰) (earlier : T → T → Prop) (smooth, hollow, setDown : H → T → Prop) (ballFollows : H → T → Prop) . (∀(h : H) (t : T) . smooth(h,t) ⟶ ¬hollow(h,t)) ⟶ (∀(h : H) (a, b : T) . earlier(a,b) ⟶ smooth(h,a) ⟶ setDown(h,b) ⟶ hollow(h,b)) ⟶ (∃(h : H) (a, b : T) . earlier(a,b) ∧ smooth(h,a) ∧ setDown(h,b)) ⟶ (∃(k : H) (s : T) . hollow(k,s) ∧ ¬ballFollows(k,s)) ⟶ (∃(h : H) (a, b : T) . earlier(a,b) ∧ ¬hollow(h,a) ∧ setDown(h,b) ∧ hollow(h,b)) ∧ ¬(∀(k : H) (s : T) . hollow(k,s) ⟶ ballFollows(k,s))
~~~

**范围**　H 记历程，T 记时刻。第二段历程把康德的“不随之而来”写成容许铅球不出现。这里考察先后，未限定旧痕的来历。

### 0200

推论　[`waterInGlass`](../../PhilosophyLean/KantCritiques.lean#L7318)

若先前水平的水面尚未内凹，后来用杯舀水，当时水面便内凹且杯的作用和直接效果同刻，又无一时刻早于它自身，就既有从未内凹到内凹的先后，又不能要求每一次作用都严格早于其直接效果。

~~~text
∀(T : 𝒰) (earlier : T → T → Prop) (level, scooping, concave : T → Prop) (direct : T → T → Prop) (a, b : T) . earlier(a,b) ⟶ level(a) ⟶ (∀(t : T) . level(t) ⟶ ¬concave(t)) ⟶ scooping(b) ⟶ (∀(t : T) . scooping(t) ⟶ concave(t) ∧ direct(t,t)) ⟶ (∀(t : T) . ¬earlier(t,t)) ⟶ (earlier(a,b) ∧ ¬concave(a) ∧ concave(b)) ∧ ¬(∀(s, t : T) . direct(s,t) ⟶ earlier(s,t))
~~~

**范围**　direct 记杯起作用和水面改变各在何时。同刻依康德对这次舀水的叙述给出。这里区分的是水面状态的先后和作用至效果的时差。

## 从作用追到实体的判准

[A204–206，AA IV 137–138，回看 A189](<https://www.korpora.org/Kant/aa04/137.html>)

> Diese Causalität führt auf den Begriff der Handlung

因果性引到作用，作用引到力，进而引到实体。康德在此兑现第一类比末尾留下的任务，试图凭作用辨出实存的最后主体，无须实际等到所有将来时刻。

### 0201

推论　[`ultimateSubject`](../../PhilosophyLean/KantCritiques.lean#L7336)

设凡确有作用的项，一时在场而另一时不在场，就有某项施行某个使它改变的作用。若某项确有作用、曾经在场，没有任何项施行使它改变的作用，各时刻在场与否又可判，则它一直在场。

~~~text
∀(S, E, T : 𝒰) (acts : S → E → Prop) (altered : E → S → Prop) (present : S → T → Prop) . (∀(x : S) (i, j : T) . SubjectOf(acts, x) ⟶ present(x, i) ⟶ ¬present(x, j) ⟶ (∃(y : S) . Underlies(acts, altered, x, y))) ⟶ (∀(x : S) . SubjectOf(acts, x) ⟶ (∃(t : T) . present(x, t)) ⟶ (∀(y : S) . ¬Underlies(acts, altered, x, y)) ⟶ (∀(t : T) . present(x, t) ∨ ¬present(x, t)) ⟶ (∀(t : T) . present(x, t)))
~~~

**范围**　“最后”用没有使它改变的作用根据来表达，连自身作这种根据也排除了。时间中无须设第一件事。

### 0202

反例　[`everyAgentDerivative`](../../PhilosophyLean/KantCritiques.lean#L7356)

每个编号项都可起作用、都曾在场而无一恒在。每次追问使它改变的作用者都指向更大编号，且从每项可追任意有限步。

~~~text
∃(acts, altered, present : ℕ → ℕ → Prop) . (∀(x : ℕ) . SubjectOf(acts, x) ∧ (∃(i : ℕ) . present(x, i))) ∧ (∀(x : ℕ) . ¬(∀(i : ℕ) . present(x, i))) ∧ (∀(x, y : ℕ) . Underlies(acts, altered, x, y) ⟶ x < y) ∧ (∀(x, n : ℕ) . ∃(y : ℕ) . Steps(Underlies(acts, altered), x, n, y))
~~~

**范围**　编号递增并非时间在后。从起作用走到最后主体，须说明怎样排除这类继续追索。

## 以初态为准从零起算的增加量

[A206–208 及 A207 注，AA IV 138–139](<https://www.korpora.org/Kant/aa04/139.html>)

> von dem Zustande a nur der Größe nach

康德把何种现实的力能造成变易留给经验，再问变易一般的形式。位置连续更换时运动状态可保持。若两状态只差大小，起初尚无的是相对于初态的增加量。

### 0203

例证　[`uniformMotion`](../../PhilosophyLean/KantCritiques.lean#L7388)

按相等间隔取样，位置依次用自然数表示，虽步步换位置，差量可恒为一。另有同样从零走到一的例子，第二步差量大于第一步。

~~~text
(∀(i : ℕ) . i ≠ i + 1 ∧ rate(id, i) = 1) ∧ (∃(x : ℕ → ℕ) . x(0) = 0 ∧ x(1) = 1 ∧ rate(x, 0) < rate(x, 1))
~~~

**范围**　以相邻自然数读数的截断差作速率，例子只表现正向等间隔运动。

### 0204

推论　[`incrementOverBase`](../../PhilosophyLean/KantCritiques.lean#L7396)

若起量 a 为正，终量 b 更大，则起量相对自身的增量是零，后来增量为正，加回起量得终量，增量本身小于终量。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ a < b ⟶ a ∸ a = 0 ∧ 0 < b ∸ a ∧ a + (b ∸ a) = b ∧ b ∸ a ≠ b
~~~

**范围**　末项形式上写成不等于，由正起量及加回等式可读出严格较小。此处算的都是自然数。

## 从全程作用到经过每一中间度

[A208–210，AA IV 139–140，回看 A171](<https://www.korpora.org/Kant/aa04/139.html>)

> durch alle kleinere Grade

康德说原因在变化的全部时间起作用，增加的实在量经由所有较小的度产生。把全程作用仅写成每一段都有增加，仍可漏过一些度。下面比对遗漏的情形与一种补足法。

### 0205

辅助引理　[`intermediateLayers`](../../PhilosophyLean/KantCritiques.lean#L7411)

把同一有中间项且向上总可继续的关系复制到自然数编号的各层。先比层号，同层再比原关系，所得关系的任两可比项间仍有中间项。

~~~text
∀(T : 𝒰) (lt : T → T → Prop) . (∀(x, y : T) . lt(x, y) ⟶ (∃(u : T) . lt(x, u) ∧ lt(u, y))) ⟶ (∀(x : T) . ∃(y : T) . lt(x, y)) ⟶ (∀(x, y : ℕ × T) . layers(lt, x, y) ⟶ (∃(u : ℕ × T) . layers(lt, x, u) ∧ layers(lt, u, y)))
~~~

**范围**　同层用原关系的中间项，跨层就在较低那层再向上取一步。尚未假定这种排列完备。

### 0206

反例　[`growthWithOmission`](../../PhilosophyLean/KantCritiques.lean#L7425)

若一条分界把两指定点分在先后两边，进入后一边后不再返回，则可造一随先后严格升高的赋值，两端值之间却漏掉一个指定的度。

~~~text
∀(T : 𝒰) (lt : T → T → Prop) (cut : T → 𝔹) (a, b : T) . cut(a) = false ⟶ cut(b) = true ⟶ (∀(x, y : T) . lt(x, y) ⟶ cut(x) = true ⟶ cut(y) = true) ⟶ (∃(f : T → ℕ × T) . (∀(x, y : T) . lt(x, y) ⟶ layers(lt, f(x), f(y))) ∧ layers(lt, f(a), ⟨1, a⟩) ∧ layers(lt, ⟨1, a⟩, f(b)) ∧ ¬(∃(t : T) . f(t) = ⟨1, a⟩))
~~~

**范围**　赋值只用第零层与第二层。结合上项可见，即使层间总可插入中间度，增长也未必经过它。

### 0207

推论　[`throughDegrees`](../../PhilosophyLean/KantCritiques.lean#L7466)

若度具严格线序，时间每个非平凡初段都有左末或右首，历程严格递增，且凡高于目标度者还有更早的高于者，凡低于者还有更晚的低于者，便必达到夹在两端值间的目标度。

~~~text
∀(T, D : 𝒰) (earlier : T → T → Prop) (lt : D → D → Prop) . (∀(x, y, z : D) . lt(x, y) ⟶ lt(y, z) ⟶ lt(x, z)) ⟶ (∀(x, y : D) . lt(x, y) ⟶ ¬lt(y, x)) ⟶ (∀(x, y : D) . lt(x, y) ∨ x = y ∨ lt(y, x)) ⟶ CutBoundary(earlier) ⟶ (∀(f : T → D) . (∀(x, y : T) . earlier(x, y) ⟶ lt(f(x), f(y))) ⟶ (∀(a, b : T) (d : D) . lt(f(a), d) ⟶ lt(d, f(b)) ⟶ (∀(t : T) . lt(d, f(t)) ⟶ (∃(u : T) . earlier(u, t) ∧ lt(d, f(u)))) ⟶ (∀(t : T) . lt(f(t), d) ⟶ (∃(u : T) . earlier(t, u) ∧ lt(f(u), d))) ⟶ (∃(t : T) . f(t) = d)))
~~~

**范围**　切分条件和针对这一度的两条单侧条件由重构补入。证明排除分界两边各自跳过目标，未要求所有变化全程单调。

## 预期我们自己的把握

[A210–211，AA IV 140，参 A171](<https://www.korpora.org/Kant/aa04/140.html>)

> Wir anticipiren nur unsere eigene Apprehension

从知觉的逐度生成走到对象变化的连续性，须问把握中出现的度怎样与历程本身相应。康德在这里把可先知的部分限制到把握的形式条件上。

### 0208

概念与条件　[`apprehensionToCourse`](../../PhilosophyLean/KantCritiques.lean#L7497)

每次把握所取的值都在历程中某时达到，等价于凡有把握实例的度都有历程实例。

~~~text
∀(I, T, D : 𝒰) (take : I → D) (course : T → D) . (∀(i : I) . ∃(t : T) . course(t) = take(i)) ↔ (∀(d : D) . (∃(i : I) . take(i) = d) ⟶ (∃(t : T) . course(t) = d))
~~~

**范围**　两种说法都只保证值域包含。见证不必保序，也未要求反向覆盖。

### 0209

反例　[`insertedDegree`](../../PhilosophyLean/KantCritiques.lean#L7506)

可让把握列取遍全部自然数，与历程在第零和第二处读数相同，历程却从未达到把握列第一处的值。

~~~text
∃(take, course : ℕ → ℕ) . (∀(d : ℕ) . ∃(i : ℕ) . take(i) = d) ∧ take(0) = course(0) ∧ take(2) = course(2) ∧ ¬(∃(t : ℕ) . course(t) = take(1))
~~~

**范围**　离散例子检验端点吻合还缺哪种对应。没有拿离散序列充当连续变化的描述。

## 知觉次序的可逆性与共在者的相互作用

[第三类比 A211–214、B256–259，AA IV 141–143、III 180–182](<https://www.korpora.org/Kant/aa03/180.html>)

> im Raume als zugleich wahrgenommen werden können

初版说到同时存在的实体，再版在原理中写明能在空间中被知觉为同时的范围。康德由知觉次序可互换，进而问两个对象如何相互规定各自的时间位置。走这两步所用的关系有别。

### 0210

推论　[`reverseSurvey`](../../PhilosophyLean/KantCritiques.lean#L7519)

若严格在先就排除反向巡看，则对彼此都能接着巡看的两项，标出的时刻相同。

~~~text
∀(X : 𝒰) (date : X → ℕ) (canFollow : X → X → Prop) . (∀(x, y : X) . date(x) < date(y) ⟶ ¬canFollow(y, x)) ⟶ (∀(a, b : X) . canFollow(a, b) ⟶ canFollow(b, a) ⟶ date(a) = date(b))
~~~

**范围**　排除反向是输入。证明用自然数次序排除严格在先的两个方向，再留下同时。

### 0211

反例　[`spatialRestriction`](../../PhilosophyLean/KantCritiques.lean#L7605)

可以每一对能被一同知觉的项都同时且相互影响，确有不同的两项可如此知觉，仍有同时的一对之间没有所要求的影响。

~~~text
∃(sameTime, seen, link : Option(𝔹) → Option(𝔹) → Prop) . (∀(x, y : Option(𝔹)) . seen(x, y) ⟶ sameTime(x, y)) ∧ (∃(x, y : Option(𝔹)) . x ≠ y ∧ seen(x, y)) ∧ (∀(x, y : Option(𝔹)) . seen(x, y) ⟶ Influence(link, x, y) ∧ Influence(link, y, x)) ∧ ¬(∀(x, y : Option(𝔹)) . sameTime(x, y) ⟶ Influence(link, x, y))
~~~

**范围**　模型另设了一项超出可共同知觉的范围。将再版限制删去会强化结论。

### 0212

推论　[`thirdAnalogy`](../../PhilosophyLean/KantCritiques.lean#L487)

若共存保证可以双向过渡，每一过渡又保证相应影响，则共存的两项相互影响。

~~~text
∀(R : 𝒰) (coexist, traverse, influence : R → R → Prop) . (∀(x, y : R) . coexist(x, y) ⟶ traverse(x, y) ∧ traverse(y, x)) ⟶ (∀(x, y : R) . traverse(x, y) ⟶ influence(x, y)) ⟶ (∀(x, y : R) . coexist(x, y) ⟶ influence(x, y) ∧ influence(y, x))
~~~

**范围**　由过渡到客观影响的关键步骤整个作为前提给入。此处影响关系还未规定内部构成。

### 0213

推论　[`groundedCoexistence`](../../PhilosophyLean/KantCritiques.lean#L7548)

若已知共存要求双方相互作为定时根据，且每一这样的根据都要求一条作用链，则双方之间各有一条通向对方的作用链。

~~~text
∀(X : 𝒰) (known, dateBy, edge : X → X → Prop) . (∀(a, b : X) . known(a, b) ⟶ dateBy(a, b) ∧ dateBy(b, a)) ⟶ (∀(a, b : X) . dateBy(a, b) ⟶ Influence(edge, a, b)) ⟶ (∀(x, y : X) . known(x, y) ⟶ Influence(edge, x, y) ∧ Influence(edge, y, x))
~~~

**范围**　改用有根据的定时，并要求作用链至少走一步。哪一种经验足以认出共存仍需说明。

## 光、天体与中间媒介

[A212–215，AA IV 142–143](<https://www.korpora.org/Kant/aa04/142.html>)

> eine mittelbare Gemeinschaft

康德提醒德文 Gemeinschaft 在这里取 commercium 的意义，并谈到眼睛与天体之间的光。要考察空间位置如何能够一同认识，可先比较作用只到观察者、经媒介传递、完全隔绝三种情形。

### 0214

反例　[`observerBetween`](../../PhilosophyLean/KantCritiques.lean#L7574)

两个不同的对象都能影响观察者，彼此之间却都没有作用链。仍可安排双向巡看，因此巡看不能独自保证这种链。

~~~text
(∀(i : 𝔹) . Influence(toObserver, some(i), none)) ∧ (∀(i, j : 𝔹) . i ≠ j ⟶ ¬Influence(toObserver, some(i), some(j))) ∧ (∃(survey : 𝔹 → 𝔹 → Prop) . survey(true, false) ∧ survey(false, true) ∧ ¬(∀(x, y : 𝔹) . survey(x, y) ⟶ Influence(toObserver, some(x), some(y))))
~~~

**范围**　只收到两边的信号与在两边之间传递信号用了不同的有向边。

### 0215

辅助引理　[`continuedInfluence`](../../PhilosophyLean/KantCritiques.lean#L7531)

若从甲到乙、从乙到丙各有非空有限作用链，甲到丙也有。

~~~text
∀(X : 𝒰) (edge : X → X → Prop) (x, y, z : X) . Influence(edge, x, y) ⟶ Influence(edge, y, z) ⟶ Influence(edge, x, z)
~~~

**范围**　把两段接起来。传递的是可经链到达的关系，未要求直接作用本身传递。

### 0216

例证　[`throughAMedium`](../../PhilosophyLean/KantCritiques.lean#L7591)

可以使任意两个指定端点间都有作用链，端点之间却没有一条直接边。

~~~text
(∀(i, j : 𝔹) . Influence(relay, some(i), some(j))) ∧ (∀(i, j : 𝔹) . ¬relay(some(i), some(j)))
~~~

**范围**　媒介允许来回传递。即使首尾是同一端点，也须真正走一圈才计。

### 0217

推论　[`noPassage`](../../PhilosophyLean/KantCritiques.lean#L7557)

若从区域内部出发的每条直接边都留在内部，就没有从内部出发抵达外部的有限作用链。

~~~text
∀(X : 𝒰) (edge : X → X → Prop) (inside : X → Prop) . (∀(x, y : X) . inside(x) ⟶ edge(x, y) ⟶ inside(y)) ⟶ (∀(a, b : X) . inside(a) ⟶ ¬inside(b) ⟶ ¬Influence(edge, a, b))
~~~

**范围**　逐步使用封闭条件。选择哪些实体算内部，必须先于这个推导。

## 类比共同说明自然的统一

[A215–218，AA IV 143–145](<https://www.korpora.org/Kant/aa04/144.html>)

> die Natureinheit

三条类比把时间关系同统觉的统一联系起来。康德回顾自己的证明为什么需要经验可能性这一第三项，又在注中说若同时的实体完全隔绝，世界整体的统一也成了问题。

### 0218

例证　[`lawsOfNature`](../../PhilosophyLean/KantCritiques.lean#L7675)

两列各有单值的后继规则，各步都遵守本列的规则，单凭起点却不能判定下一项是否为一。

~~~text
(∀(w : 𝔹) (x, y, z : ℕ) . following(w, x, y) ⟶ following(w, x, z) ⟶ y = z) ∧ (∀(w : 𝔹) (i : ℕ) . following(w, history(w, i), history(w, i + 1))) ∧ ¬FormCriterion(λ(w : 𝔹) . history(w, 0), λ(w : 𝔹) . history(w, 1) = 1)
~~~

**范围**　一列每次加一，另一列加二。两者共有按规则继续这一点，具体法则各异。

### 0219

推论　[`thirdTerm`](../../PhilosophyLean/KantCritiques.lean#L7694)

若经验项都满足某法则，而仅具概念条件的项中有违例，就有这类项不是经验项，也找不到能从全部概念项推出再保证该法则的中项。

~~~text
∀(X : 𝒰) (bare, exp, law : X → Prop) . (∀(x : X) . exp(x) ⟶ law(x)) ⟶ (∃(x : X) . bare(x) ∧ ¬law(x)) ⟶ (∃(x : X) . bare(x) ∧ ¬exp(x)) ∧ ¬(∃(via : X → Prop) . (∀(x : X) . bare(x) ⟶ via(x)) ∧ (∀(x : X) . via(x) ⟶ law(x)))
~~~

**范围**　反例存在是输入。“第三项”之所以能有用，在于它改变了适用对象所需的条件。

### 0220

推论　[`wholeFromCommerce`](../../PhilosophyLean/KantCritiques.lean#L7625)

若任意不同项的共存都可知，且互定时间、作用链两项要求都成立，则任一非空而未穷尽全域的部分都无法把所有从内发出的直接作用留在内部。

~~~text
∀(X : 𝒰) (known, dateBy, edge : X → X → Prop) . (∀(a, b : X) . known(a, b) ⟶ dateBy(a, b) ∧ dateBy(b, a)) ⟶ (∀(a, b : X) . dateBy(a, b) ⟶ Influence(edge, a, b)) ⟶ (∀(a, b : X) . a ≠ b ⟶ known(a, b)) ⟶ (∀(part : X → Prop) . (∃(x : X) . part(x)) ⟶ (∃(y : X) . ¬part(y)) ⟶ ¬(∀(a, b : X) . part(a) ⟶ edge(a, b) ⟶ part(b)))
~~~

**范围**　由一内一外两点得到作用链，再用封闭引起的矛盾。全域共存可知是一条很强的补设。

## 经验思维三项公设

[A218–219、B265–266，AA IV 145–146](<https://www.korpora.org/Kant/aa04/145.html>)

> Die Postulate des empirischen Denkens überhaupt

可能涉及同经验形式条件相合，现实涉及同经验的质料条件相联，必然涉及同现实者的联系怎样受一般经验条件规定。这里先按题头关系推演，后文再考察何种联结能用。

### 0221

推论　[`postulatesAtOpening`](../../PhilosophyLean/KantCritiques.lean#L7709)

若现实者满足形式许可，且每条规律在一切情形都让现实前件保证现实后件，那么有现实前件并循规律联系的后件，在本情形既现实也获许可。

~~~text
∀(W, X : 𝒰) (real, allowed : W → X → Prop) (law : X → X → Prop) . (∀(w : W) (x : X) . real(w, x) ⟶ allowed(w, x)) ⟶ (∀(x, y : X) . law(x, y) ⟶ Necessary(λ(w : W) . real(w, x) ⟶ real(w, y))) ⟶ (∀(w : W) (y : X) . GivenNecessity(real, law, w, y) ⟶ real(w, y) ∧ allowed(w, y))
~~~

**范围**　把有条件的必然性拆成一个现实见证和一条联系。前件在哪些情形出现尚未固定。

### 0222

反例　[`conditionedNotAbsolute`](../../PhilosophyLean/KantCritiques.lean#L7719)

规律可在各处都保全现实性，某项在一处也确实有现实前件依法保证，却不在所有情形都现实。

~~~text
∃(real, law : 𝔹 → 𝔹 → Prop) . (∀(x, y : 𝔹) . law(x, y) ⟶ Necessary(λ(w : 𝔹) . real(w, x) ⟶ real(w, y))) ∧ GivenNecessity(real, law, true, true) ∧ ¬Necessary(λ(w : 𝔹) . real(w, true))
~~~

**范围**　见证的现实性只在指定情形给出。不能把规律的全称量词直接搬给后件。

### 0223

推论　[`actualConforms`](../../PhilosophyLean/KantCritiques.lean#L7729)

若从任一具备感性形式的表象出发，沿许可的路径所及的表象也具备这些形式，则直接知觉或从知觉沿路径所及的现实者都有时间形式，属外表象时另有空间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) . (∀(x, y : R) . Framed(s, x) ⟶ path(p, x, y) ⟶ Framed(s, y)) ⟶ (∀(y : R) . Actual(p, y) ⟶ Framed(s, y))
~~~

**范围**　直接知觉靠感性给予取得形式，间接一支靠路径保留。许可路径本身仍待说明。

## 再版从内经验走到外物的证明

[B274–276，AA III 191–192。与 A218–219 的公设及 A366–371 对照](<https://www.korpora.org/Kant/aa03/191.html>)

> meines Daseins als in der Zeit bestimmt

再版增入唯心论驳斥，以我意识到自己在时间中的存在已经得到规定为起点。初版公设仅提供现实性判据。两处在旧索引中列在同一项下，须分别看它们在证明中的位置。

### 0224

推论　[`refutationB`](../../PhilosophyLean/KantCritiques.lean#L514)

给出自身定时的意识，若它要求知觉到某一固定者，而每一如此知觉的固定者都属外，就有某现实者同时满足空间和时间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (fixed : R → Prop) (datedSelf : Prop) . datedSelf ⟶ (datedSelf ⟶ (∃(x : R) . perceived(p, x) ∧ fixed(x))) ⟶ (∀(x : R) . perceived(p, x) ⟶ fixed(x) ⟶ outer(s, x)) ⟶ (∃(x : R) . Actual(p, x) ∧ spatial(s, x) ∧ temporal(s, x))
~~~

**范围**　结论用直接知觉取得现实性。所需的固定者何以不能在我之内，已作为外在性前提交入。

## 两条直线所围图形的空间构造

[A219–224、239–240，AA IV 146–149](<https://www.korpora.org/Kant/aa04/146.html>)

> in zwei geraden Linien eingeschlossen

把“两条直线”和“相交”的概念放在一起，还没有否定一个图形。康德把这种图形的不可能追到空间中构造的条件。以下先取点线关联，再逐步加回作图的规定。

### 0225

例证　[`enclosure`](../../PhilosophyLean/KantCritiques.lean#L9955)

只给关联表，可有两个不同点同时落在两条不同线上。若两异点所在的直线至多一条，这种配置便不可能。

~~~text
PairOfSides(λ(x, x′ : 𝔹) . ⊤) ∧ (∀(P, L : 𝒰) (onLine : P → L → Prop) . (∀(a, b : P) (x, y : L) . a ≠ b ⟶ onLine(a, x) ⟶ onLine(b, x) ⟶ onLine(a, y) ⟶ onLine(b, y) ⟶ x = y) ⟶ ¬PairOfSides(onLine))
~~~

**范围**　两个公共端点只取出围图的一项必要条件。全关联表也没有欧氏直线的全部性质。

### 0226

推论　[`sharedSynthesis`](../../PhilosophyLean/KantCritiques.lean#L9967)

若每一步作图都能作为把握的一步，任意有限步作图达到的终点也能从同一起点按同样步数把握到。

~~~text
∀(X : 𝒰) (draw, grasp : X → X → Prop) . (∀(x, y : X) . draw(x, y) ⟶ grasp(x, y)) ⟶ (∀(start, stop : X) (n : ℕ) . Steps(draw, start, n, stop) ⟶ Steps(grasp, start, n, stop))
~~~

**范围**　把相同综合要求写成逐步包含，允许零步。还未从纯构造证明某个对象现实存在。

## 由铁屑受吸推知磁性物质

[A225–226，AA IV 149–150，参 B273、276](<https://www.korpora.org/Kant/aa04/149.html>)

> magnetischen Materie

康德从被吸动的铁屑谈到不能直接知觉的磁性物质。即使知觉能沿经验类比通到别处，仍须有足以指向这一原因的联系。这里检验推理方向，保留原例的历史物理学背景。

### 0227

推论　[`mediated`](../../PhilosophyLean/KantCritiques.lean#L9977)

若许可路径都能分成非空有限作用链，直接所见确实存在，且每步都把有感性形式的存在者带到同样合格的存在者，则按现实性判据取到者确实存在且有相应形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (edge : R → R → Prop) (existsIn : R → Prop) . (∀(x, y : R) . path(p, x, y) ⟶ Influence(edge, x, y)) ⟶ (∀(x : R) . perceived(p, x) ⟶ existsIn(x)) ⟶ (∀(x, y : R) . existsIn(x) ⟶ Framed(s, x) ⟶ edge(x, y) ⟶ existsIn(y) ∧ Framed(s, y)) ⟶ (∀(y : R) . Actual(p, y) ⟶ existsIn(y) ∧ Framed(s, y))
~~~

**范围**　存在用另给的谓词表示。间接所见之所以可信，靠对每条边的保真假设。

### 0228

反例　[`direction`](../../PhilosophyLean/KantCritiques.lean#L9998)

一个原因足以产生某效果，原因也有实例，效果亦可缺席，仍不足以由效果判定该原因。

~~~text
∃(cause, effect : 𝔹 × 𝔹 → Prop) . (∀(w : 𝔹 × 𝔹) . cause(w) ⟶ effect(w)) ∧ (∃(w : 𝔹 × 𝔹) . cause(w)) ∧ (∃(w : 𝔹 × 𝔹) . ¬effect(w)) ∧ ¬FormCriterion(effect, cause)
~~~

**范围**　见证安排另一条产生同样效果的路。模型没有考证历史上有哪些物理假说可选。

### 0229

推论　[`discriminatingTrace`](../../PhilosophyLean/KantCritiques.lean#L10011)

若痕迹保证所求来源和替代来源至少一个成立，则痕迹保证所求来源，恰好当不存在有痕迹、有替代来源而无所求来源的情形。

~~~text
∀(W : 𝒰) (trace, source, alternative : W → Prop) . (∀(w : W) . trace(w) ⟶ source(w) ∨ alternative(w)) ⟶ ((∀(w : W) . trace(w) ⟶ source(w)) ↔ ¬(∃(w : W) . trace(w) ∧ alternative(w) ∧ ¬source(w)))
~~~

**范围**　允许两个来源并存。逆向在只知替代来源时用了经典反证。

## 持存参照、外经验和梦

[再版序长注及 B275–279，AA III 23–25、191–193](<https://www.korpora.org/Kant/aa03/193.html>)

> in Träumen

再版序注把持存者同关于持存者的表象分开。证明之后康德又限定结论，外经验一般所需的条件尚不足以逐次判给眼前的表象一个实物。梦的材料也可以来自先前的经验。

### 0230

反例　[`privatePair`](../../PhilosophyLean/KantCritiques.lean#L10024)

两项可以各自有一项异于它的依赖对象，却没有一个对象供两者共同依赖。

~~~text
∃(depends : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(j : 𝔹) . depends(i, j) ∧ j ≠ i) ∧ ¬(∃(j : 𝔹) . ∀(i : 𝔹) . depends(i, j))
~~~

**范围**　两项互指便够了。逐一有别于当下表象，还没有得到处于整个表象系列以外的共同参照。

### 0231

推论　[`datedReference`](../../PhilosophyLean/KantCritiques.lean#L10036)

若起点的有限候选收全、每时与起点有共同项、初始项离去不返且有恒在或缺席的分支，初始项均为所见，每项又或属外或曾缺席，则有一项恒在、被知觉、现实且具空间和时间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (present : ℕ → R → Prop) (base : List(R)) . (∀(x : R) . present(0, x) ⟶ x ∈ base) ⟶ (∀(t : ℕ) . JointAnchor(present, 0, t)) ⟶ (∀(x : R) (i, j : ℕ) . present(0, x) ⟶ i ≤ j ⟶ present(j, x) ⟶ present(i, x)) ⟶ (∀(x : R) . Lasts(present, x) ∨ (∃(i : ℕ) . ¬present(i, x))) ⟶ (∀(x : R) . present(0, x) ⟶ perceived(p, x)) ⟶ (∀(x : R) . outer(s, x) ∨ (∃(t : ℕ) . ¬present(t, x))) ⟶ (∃(x : R) . Lasts(present, x) ∧ perceived(p, x) ∧ Actual(p, x) ∧ spatial(s, x) ∧ temporal(s, x))
~~~

**范围**　前半沿用有限表推论，后半靠缺席与恒在不容并立确定属外。候选的有限性和排除内部恒在者都要另给。

### 0232

例证　[`dream`](../../PhilosophyLean/KantCritiques.lean#L10053)

每个表象都可或有对应物、或追到一个更早且有对应物的来源，第二个表象却可没有对应物。

~~~text
∃(corresponds : ℕ → Prop) (source : ℕ → ℕ) . (∀(i : ℕ) . corresponds(i) ∨ source(i) < i ∧ corresponds(source(i))) ∧ ¬corresponds(1)
~~~

**范围**　给材料找到真实来源并不能逐次担保当前所见。序号只记先后。

## 有条件地必然与可能的范围

[A226–235，AA IV 150–154](<https://www.korpora.org/Kant/aa04/152.html>)

> einiges Mögliche ist wirklich

第三公设说明由已给实存循一般经验法则认识事件的必然性。康德随后问可能的领域是否大于现实的领域，并指出“有的可能者现实”这句话容易让人多读出另一句来。

### 0233

推论　[`eventOnly`](../../PhilosophyLean/KantCritiques.lean#L10064)

若现实合乎形式许可、规律总保现实性，且每一规律后件都曾不在而后在，则有现实前件依法保证的后件在该情形现实、获许可，且不是一贯在场者。

~~~text
∀(X, W : 𝒰) (real, allowed : W → X → Prop) (law : X → X → Prop) (present : ℕ → X → Prop) . (∀(w : W) (x : X) . real(w, x) ⟶ allowed(w, x)) ⟶ (∀(x, y : X) . law(x, y) ⟶ Necessary(λ(w : W) . real(w, x) ⟶ real(w, y))) ⟶ (∀(x, y : X) . law(x, y) ⟶ (∃(i, j : ℕ) . i < j ∧ ¬present(i, y) ∧ present(j, y))) ⟶ (∀(w : W) (y : X) . GivenNecessity(real, law, w, y) ⟶ real(w, y) ∧ allowed(w, y) ∧ ¬Lasts(present, y))
~~~

**范围**　应用限于事件这点靠第三前提。它已规定每个后件曾有缺席时刻。

### 0234

概念与条件　[`conversion`](../../PhilosophyLean/KantCritiques.lean#L10077)

若现实者皆可能，则存在某既可能又现实的对象，恰好当存在某现实对象。

~~~text
∀(X : 𝒰) (real, possible : X → Prop) . (∀(x : X) . real(x) ⟶ possible(x)) ⟶ ((∃(x : X) . possible(x) ∧ real(x)) ↔ (∃(x : X) . real(x)))
~~~

**范围**　由全称包含到特称肯定还需存在见证。未预设现实类非空。

### 0235

反例　[`equalFields`](../../PhilosophyLean/KantCritiques.lean#L10082)

可令现实者皆可能且确有现实的可能者，同时找不到可能却不现实者。

~~~text
∃(real, possible : 𝔹 → Prop) . (∀(x : 𝔹) . real(x) ⟶ possible(x)) ∧ (∃(x : 𝔹) . possible(x) ∧ real(x)) ∧ ¬(∃(x : 𝔹) . possible(x) ∧ ¬real(x))
~~~

**范围**　令两域相等即可。语用上“有的”易被听作“仅有一部分”，形式存在量词没有这层含义。

## 后来静止和当时原可静止

[B290 前后附注，AA III 199 注](<https://www.korpora.org/Kant/aa03/199.html>)

> damals geruht hätte

康德要判断先前的运动是否偶然，因而把考察静止的可能性放回运动当时。物体后来静止只给出了另一时刻的情形。

### 0236

反例　[`atThatTime`](../../PhilosophyLean/KantCritiques.lean#L10091)

两套历程的实际运动记录逐时相同，都先运动后不动。第一时刻能否另取不动的情形，一套可以，另一套不行。

~~~text
∃(moving : 𝔹 → 𝔹 → ℕ → Prop) . (∀(k : 𝔹) . moving(k, true, 0) ∧ ¬moving(k, true, 1)) ∧ (∀(t : ℕ) . moving(false, true, t) ↔ moving(true, true, t)) ∧ (∃(w : 𝔹) . ¬moving(true, w, 0)) ∧ ¬(∃(w : 𝔹) . ¬moving(false, w, 0))
~~~

**范围**　实际历程与同一时刻可取的替代情形分两层索引。时刻的更替不自动给出替代可能。

## 同一时刻处在不同位置的两滴水

[反思概念的歧义 A260–264，尤 A263–264，AA IV 171](<https://www.korpora.org/Kant/aa04/171.html>)

> zwei Tropfen Wasser

比较表象以前，应先反思它们属于哪种认识能力。康德让人从两滴水抽去一切内部差异。若对象作为感官对象给出，同一时刻位置有别就足以让我们计作两滴。

### 0237

例证　[`amphiboly`](../../PhilosophyLean/KantCritiques.lean#L524)

给定同一组标志和两个相异位置，便能组成标志完全相同却不同的两项。

~~~text
∀(M, Place : 𝒰) (marks : M) (here, there : Place) . here ≠ there ⟶ (∃(x, y : M × Place) . π₁(x) = π₁(y) ∧ x ≠ y)
~~~

**范围**　位置在有序对的第二坐标，时间按同一背景处理。结论限于这样给出的感性对象，未直接否定关于纯知性对象的同一原则。

## 从判断中的绝对主词推及实体

[第一谬误推理 A348–350，AA IV 220–221，对照 B407–411](<https://www.korpora.org/Kant/aa04/220.html>)

> das absolute Subject unserer Urtheile

理性心理学从思想中总作主词的我，推向作为对象自在存在的主体。康德追问这里有无让实体范畴获得对象意义的直观。

### 0238

推论　[`paralogism`](../../PhilosophyLean/KantCritiques.lean#L534)

若凡伴随表象的主体都未作为对象被直观，而某前段有统一主体，那就有同一主体陪伴此段每一项，却不满足认识它为实体的要求。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (intuited : S → Prop) . (∀(s : S) (i : ℕ) . accompanies(t, s, i) ⟶ ¬intuited(s)) ⟶ (∀(n : ℕ) . Unified(t, n) ⟶ (∃(s : S) . (∀(i : ℕ) . i ≤ n ⟶ accompanies(t, s, i)) ∧ ¬KnowsSubstance(u, intuited, s, n)))
~~~

**范围**　这里的要求是有直观并应用实体范畴。第一项缺席就够了。没有否定该主体的存在或实体性。

## 初版第四谬误推理的外知觉

[A366–378，尤 A374–375，AA IV 231–236](<https://www.korpora.org/Kant/aa04/235.html>)

> Alle äußere Wahrnehmung

初版把空间中的物质当作外现象，讨论外部知觉自身的直接给予性。若要由内在效果反推自在原因，所问的“外在”已换了意思。

### 0239

推论　[`externalA`](../../PhilosophyLean/KantCritiques.lean#L507)

只要确实知觉到一个属外的对象，就有一现实者具空间和时间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) . (∃(x : R) . perceived(p, x) ∧ outer(s, x)) ⟶ (∃(x : R) . Actual(p, x) ∧ spatial(s, x) ∧ temporal(s, x))
~~~

**范围**　从已有外知觉起步，现实按直接知觉取得。再版由自身定时追问外物的证明见第 224、231 项。

## 以怀疑的方法考察世界开端的正反论证

[A421–427，AA III 291–295](<https://www.korpora.org/Kant/aa03/292.html>)

> die sceptische Methode

康德让对立的论证各尽所能，借争执检查理性的立法。第一组正题从已经过去的世界系列推到开端。反题说，若开端以前只有空时间，其中各部分就缺少让世界在某时开始的区别。

### 0240

推论　[`sharedTime`](../../PhilosophyLean/KantCritiques.lean#L10403)

设现在世界存在，时刻可比较且各有更早时刻，世界存在的时刻能按先后严格递增地编入自然数。任给一套条件，只要每逢 t 以前全无世界，t 的条件就和每个早于它的时刻相同，便有一个世界的开端，按这套条件找不到它的充分根据。

~~~text
∀(T, K : 𝒰) (before : T → T → Prop) (world : T → Prop) (now : T) . world(now) ⟶ (∀(t : T) . ∃(u : T) . before(u, t)) ⟶ (∀(x, y : T) . x = y ∨ before(x, y) ∨ before(y, x)) ⟶ (∀(slot : T → ℕ) . (∀(x, y : T) . world(x) ⟶ world(y) ⟶ before(x, y) ⟶ slot(x) < slot(y)) ⟶ (∀(conditions : T → K) . (∀(u, t : T) . before(u, t) ⟶ (∀(v : T) . before(v, t) ⟶ ¬world(v)) ⟶ conditions(t) = conditions(u)) ⟶ (∃(t : T) . Begins(before, world, t) ∧ ¬HasGround(conditions, world, t))))
~~~

**范围**　对每个此前全空的时刻都要求条件相同，尚无须当时世界已经存在。若再加上每个开端都有这类充分根据，就会矛盾。

## 第一组正题中已经过去的系列和逐次综合

[第一组正题 A426、428 注、430、432，AA III 294、296、298](<https://www.korpora.org/Kant/aa03/294.html>)

> durch successive Synthesis

正题把无始的过去理解为已经走完的无限系列，又用逐次综合永远不能完成来排除这样的系列。对于空间，注中允许由边界直接给出整体，再考虑只能从部分相加取得整体的情形。

### 0241

推论　[`firstFromOrder`](../../PhilosophyLean/KantCritiques.lean#L10223)

若回溯一步使自然数编号严格降低，各项又可比较，则只要给出一项，就有一个再无前项且先于所有其余项的最早者。

~~~text
∀(X : 𝒰) (back : X → X → Prop) (slot : X → ℕ) . (∀(x, y : X) . back(x, y) ⟶ slot(y) < slot(x)) ⟶ (∀(x, y : X) . x = y ∨ back(x, y) ∨ back(y, x)) ⟶ (∀(now : X) . ∃(b : X) . First(back, b) ∧ (∀(y : X) . y ≠ b ⟶ back(y, b)))
~~~

**范围**　用自然数作与年代同向的编号，是对完成的强解释。逐件过去本身还没给出这样一套编号。

### 0242

反例　[`endingWithoutStart`](../../PhilosophyLean/KantCritiques.lean#L10245)

由现在零号向过去倒编号，每一项都满足模型的经验和客观次序条件，各个过去点走相应有限步都能回到零，所有非零项都在零之前，却既无最早项，也无顺向递增的自然数编号。

~~~text
(∀(n : ℕ) . Experience(recordOfPast, history, n) ∧ ObjectiveOrder(earlierState, n)) ∧ (∀(n : ℕ) . n ≠ 0 ⟶ Prior(earlierState, 0, n)) ∧ (∀(n : ℕ) . Steps(λ(x, y : ℕ) . x = y + 1, n, n, 0)) ∧ ¬(∃(x : ℕ) . First(Prior(earlierState), x)) ∧ ¬(∃(slot : ℕ → ℕ) . ∀(i, j : ℕ) . Prior(earlierState, i, j) ⟶ slot(j) < slot(i))
~~~

**范围**　这里按每一给定项数步，未从某个无限远点出发。正题若排除此例，须进一步说明完成的意义。

### 0243

推论　[`spatialThesis`](../../PhilosophyLean/KantCritiques.lean#L10280)

若直接给界会使跨度有界，且或有这种界，或能逐次相加并在某一有限步覆盖全部、所覆盖的半径始终不超过累计量，则跨度有界。

~~~text
∀(X : 𝒰) (radius : X → ℕ) (limit : Prop) . (limit ⟶ Bounded(radius)) ⟶ limit ∨ (∃(take : ℕ → ℕ) (covered : ℕ → X → Prop) . (∀(n : ℕ) (x : X) . covered(n, x) ⟶ radius(x) ≤ SumOfParts(take, n)) ∧ (∃(n : ℕ) . ∀(x : X) . covered(n, x))) ⟶ Bounded(radius)
~~~

**范围**　半径和增量都取自然数。两条取得整体的途径是否穷尽，作为明列前提保留。

### 0244

反例　[`everySample`](../../PhilosophyLean/KantCritiques.lean#L10292)

任意有限的位置清单都有自然数上界，但用编号本身作半径时，所有位置没有同一个上界。

~~~text
(∀(xs : List(ℕ)) . ∃(r : ℕ) . ∀(x : ℕ) . x ∈ xs ⟶ x ≤ r) ∧ ¬Bounded(λ(x : ℕ) . x)
~~~

**范围**　每次测得有限与测完全部须分开。无界的说法不牵涉最大数。

## 反题以空时间各部分无差别排除开端

[第一组反题 A427、433，AA III 295、299](<https://www.korpora.org/Kant/aa03/295.html>)

> eine leere Zeit

反题把开端理解为世界尚不存在的一段时间之后才有世界。空时间各部分本身没有让某一部分适合、另一部分不适合开始的差别。这样说需要核清允许哪些根据。

### 0245

推论　[`temporalAntithesis`](../../PhilosophyLean/KantCritiques.lean#L10314)

任取时刻 t，若此前世界始终不存在，t 的条件就和每个更早时刻相同。又设世界每次开始时都有依这些条件而定、足以保证它存在的标志。由此推出世界没有这样的开端。

~~~text
∀(T, K : 𝒰) (prior : T → T → Prop) (world : T → Prop) (conditions : T → K) . (∀(u, t : T) . prior(u, t) ⟶ (∀(v : T) . prior(v, t) ⟶ ¬world(v)) ⟶ conditions(t) = conditions(u)) ⟶ (∀(t : T) . Begins(prior, world, t) ⟶ HasGround(conditions, world, t)) ⟶ ¬(∃(t : T) . Begins(prior, world, t))
~~~

**范围**　称 t 为开端，须在 t 有世界，有比 t 早的时刻，且更早时刻一概没有世界。第一项前提只看此前，全空的时刻即便当下仍没有世界也在范围内。若有开端，把充分标志移到更早时刻便会冲突。

### 0246

例证　[`additionalCondition`](../../PhilosophyLean/KantCritiques.lean#L10327)

两时刻中可以后者为开端，恒定条件无法给它充分根据，改用能区分两时刻的标记就能。

~~~text
∃(world : 𝔹 → Prop) (prior : 𝔹 → 𝔹 → Prop) . Begins(prior, world, true) ∧ ¬HasGround(λ(x : 𝔹) . ⋆, world, true) ∧ HasGround(id, world, true)
~~~

**范围**　用时刻自身作标记只检验表达能力，未解释为何确有使世界开始的力量。

### 0247

例证　[`firstWithoutBefore`](../../PhilosophyLean/KantCritiques.lean#L10338)

若时间从自然数零开始，世界贯穿全部时间，就有最早时刻，却没有一个以前尚无世界的开端。

~~~text
First(λ(t, u : ℕ) . u < t, 0) ∧ ¬(∃(t : ℕ) . Begins(λ(u, t′ : ℕ) . u < t′, λ(x : ℕ) . ⊤, t))
~~~

**范围**　这个次序允许首点。它是否适合感性时间另须论证。

## 外部界限、内部距离和世界运动

[A427、429 注、431、433 续注，AA III 295、297、299](<https://www.korpora.org/Kant/aa03/297.html>)

> Bewegung oder Ruhe der Welt

康德讨论世界与空空间的关系时，考察以空空间规定世界的外界以及把整个世界设想为相对于空空间运动或静止的困难。续注另谈世界内部留空的情况。

### 0248

推论　[`externalLimit`](../../PhilosophyLean/KantCritiques.lean#L10345)

若能直观的都属于世界，凡能充当界限的又都须能直观，就不存在既在世界之外又能充当界限的项。

~~~text
∀(X : 𝒰) (member, seen, bounds : X → Prop) . (∀(x : X) . seen(x) ⟶ member(x)) ⟶ (∀(x : X) . bounds(x) ⟶ seen(x)) ⟶ ¬(∃(x : X) . ¬member(x) ∧ bounds(x))
~~~

**范围**　排除世界外另一个可直观的限物，尚未给出内部距离有无上界。

### 0249

例证　[`internalSpan`](../../PhilosophyLean/KantCritiques.lean#L10353)

让零和二属于世界，一不属于，所有成员都不越过二，任一界外都有非成员。有东西可当界限，却没有外部限物。

~~~text
∃(member, bounds : ℕ → Prop) . member(0) ∧ member(2) ∧ ¬member(1) ∧ (∀(x : ℕ) . member(x) ⟶ x ≤ 2) ∧ (∀(r : ℕ) . ∃(x : ℕ) . r < x ∧ ¬member(x)) ∧ (∃(x : ℕ) . bounds(x)) ∧ ¬(∃(x : ℕ) . ¬member(x) ∧ bounds(x))
~~~

**范围**　在占据位置中定出跨度，中间可留空。构造与部分条件相容，未证明空处能成为经验对象。

### 0250

反例　[`worldMotion`](../../PhilosophyLean/KantCritiques.lean#L10376)

把所有位置按时刻一起平移，每时刻各对位置的自然数截断差保持不变。只给这套记录，无法判定各点从零时到一时是否全都未动。

~~~text
(∀(t, x, y : ℕ) . place(true, t, x) ∸ place(true, t, y) = place(false, t, x) ∸ place(false, t, y)) ∧ ¬Settled(λ(i, j : 𝔹) . ∀(t, x, y : ℕ) . place(i, t, x) ∸ place(i, t, y) = place(j, t, x) ∸ place(j, t, y), λ(i : 𝔹) . ∀(x : ℕ) . place(i, 0, x) = place(i, 1, x))
~~~

**范围**　两套坐标共享内部关系。这项不可判别性本身还不能推出空间的全部先验论断。

## 回溯的规则与预先给定的全体

[A508–524，尤 A521 注，AA III 350–358](<https://www.korpora.org/Kant/aa03/357.html>)

> in einer Reihe von Voreltern

解决第一组冲突时，康德把继续从现象追索条件的任务同把无穷世界作为完成对象交给我们区别开。注中以祖先与天体提醒读者，能继续追问并不要求永远找到同一类对象。

### 0251

例证　[`changeOfSeries`](../../PhilosophyLean/KantCritiques.lean#L10387)

任取一个截止步，可让起点出发的链达到每一有限步，每一项也总有后继。截止项及此前编号都是同类且已知，其一切直接后继却都换了种类且未知。

~~~text
∀(k : ℕ) . ∃(step : ℕ → ℕ → Prop) (sameKind, known : ℕ → Prop) . (∀(n : ℕ) . ∃(y : ℕ) . Steps(step, 0, n, y)) ∧ (∀(x : ℕ) . ∃(y : ℕ) . step(x, y)) ∧ (∀(i : ℕ) . i ≤ k ⟶ sameKind(i) ∧ known(i)) ∧ (∀(y : ℕ) . step(k, y) ⟶ ¬sameKind(y) ∧ ¬known(y))
~~~

**范围**　形式上“同类”“已知”给编号作标记。它示范接续可换问题，未声称实际的祖先或星体系列终止在该步。

### 0252

推论　[`indefinite`](../../PhilosophyLean/KantCritiques.lean#L548)

若从起点任意有限步可达的项都能再回溯一步，则任给有限步数，都有走这么多步能达到的项。

~~~text
∀(X : 𝒰) (back : X → X → Prop) (start : X) . (∀(n : ℕ) (x : X) . Steps(back, start, n, x) ⟶ (∃(y : X) . back(x, y))) ⟶ (∀(n : ℕ) . ∃(x : X) . Steps(back, start, n, x))
~~~

**范围**　见证随步数给出。命题没有量化一个先行交付、已含全部步骤的世界整体。

## 分解一个已给整体

[A434–435、523–526，AA III 358–360](<https://www.korpora.org/Kant/aa03/358.html>)

> die ganze Theilung

第二组冲突问复合物最终是否由单纯者构成。解决时康德区分整体随直观给出及进行分割的活动。可继续分割不等于已经实际完成全部分割。

### 0253

推论　[`division`](../../PhilosophyLean/KantCritiques.lean#L559)

若整体在所考察范围内，细分不越出该范围，且每个内部项都还有分项，那么任取步数都能从整体分到一个仍在内部、还可再分的项。

~~~text
∀(X : 𝒰) (inside : X → Prop) (sub : X → X → Prop) (whole : X) . inside(whole) ⟶ (∀(x, y : X) . inside(x) ⟶ sub(x, y) ⟶ inside(y)) ⟶ (∀(x : X) . inside(x) ⟶ (∃(y : X) . sub(x, y))) ⟶ (∀(n : ℕ) . ∃(y : X) . Steps(sub, whole, n, y) ∧ inside(y) ∧ (∃(z : X) . sub(y, z)))
~~~

**范围**　关系未另保证严格缩小、分项彼此不同或穷尽原项。不能仅凭此式数出无限多个实际部分。

## 自由的原因与必然的存在根据

[第三、第四组 A444–445、452–453、532–565，尤 AA III 362、377–380](<https://www.korpora.org/Kant/aa03/377.html>)

> die Möglichkeit der Freiheit

第三组讨论同一行动中的自然必然性与自由能否相容，第四组转向可变者的存在有无必然条件。康德明言连自由的可能性也未在这里证明。两种超感性断言在程序中分别占一位。

### 0254

例证　[`regressAndFreedom`](../../PhilosophyLean/KantCritiques.lean#L617)

有演绎结构，且每个事件所要求的前项都能在记录中找到为事件时，给定事件可逐次回溯任意有限步，又可配上肯定自由的立场，而同一现象证据判不定自由。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) . Nonempty(Threefold(t)) ∨ Nonempty(Apperception(t)) ⟶ (∀(m : ℕ) (a : R) . event(u, m) ⟶ requiresBefore(k, a, item(t, m)) ⟶ (∃(n : ℕ) . item(t, n) = a ∧ event(u, n))) ⟶ (∀(m : ℕ) . event(u, m) ⟶ (∃(w : Standpoint(ℕ)) . appearance(w) = m ∧ (∀(d : ℕ) . ∃(n : ℕ) . Steps(Prior(k), appearance(w), d, n)) ∧ freedom(w)) ∧ ¬Settled(SameEvidence[E:=ℕ], freedom))
~~~

**范围**　回溯靠每次都找得到前项。自由以可变命题附在记录之外，未给自由原因怎样发起行动的模型。

### 0255

例证　[`dynamicAntinomies`](../../PhilosophyLean/KantCritiques.lean#L605)

给定一个守规律的现象，就存在一种立场，其现象守规律，自由与必然根据也都成立。保持现象相同，不能据此单独确定自由，也不能单独确定必然根据。

~~~text
∀(E : 𝒰) (e : E) (law : E → Prop) . law(e) ⟶ (∃(w : Standpoint(E)) . law(appearance(w)) ∧ freedom(w) ∧ necessaryGround(w)) ∧ ¬Settled(SameEvidence[E:=E], freedom) ∧ ¬Settled(SameEvidence[E:=E], necessaryGround)
~~~

**范围**　证明就用给定的现象来构造各例。结论中没有规定各个见证必须共用这个现象。模型对自由、必然根据两栏没有另加联系条件。

### 0256

例证　[`chronologyModel`](../../PhilosophyLean/KantCritiques.lean#L677)

在给定倒排的记录中，每一项都有事件经验和客观次序，从任一项都可按规定回溯任意有限步。

~~~text
(∀(n : ℕ) . Experience(recordOfPast, history, n)) ∧ (∀(n : ℕ) . ObjectiveOrder(earlierState, n)) ∧ (∀(n, d : ℕ) . ∃(j : ℕ) . Steps(Prior(earlierState), n, d, j))
~~~

**范围**　合在同一记录里展示演绎与因果回溯能同时满足。没有为记录之外的根据下断言。

## 从概念的规定到对象的实存

[本体论证明 A592–599，AA III 399–403](<https://www.korpora.org/Kant/aa03/401.html>)

> kein reales Prädicat

一百现实的塔勒能改变我的财产状况。康德请读者逐项核对可能的和现实的这一百塔勒，说明实存没有给概念多添一项规定。设定对象关乎认识同对象的关系。

### 0257

例证　[`existenceBeyondMarks`](../../PhilosophyLean/KantCritiques.lean#L693)

任取一组概念标志，若备选域恰收这个描述，就有符合它的实例。换成空域便没有，标志本身未变。

~~~text
∀(M : 𝒰) (c : M → Prop) . Instantiated(c, λ(x : M → Prop) . x = c) ∧ ¬Instantiated(c, λ(x : M → Prop) . ⊥)
~~~

**范围**　以描述充当候选，外加收录条件模拟实存。没有证明所有相容描述都有对象。

## 宇宙论证明中的换位

[A603–607，AA III 405–407](<https://www.korpora.org/Kant/aa03/406.html>)

> per accidens umkehren

从有某物存在上溯至绝对必然者，论证还要把必然者认作最实在者。康德考察「每个必然者都是最实在者」的换位，并把从特称再到全称所需的唯一性提出来。

### 0258

推论　[`cosmologicalConversion`](../../PhilosophyLean/KantCritiques.lean#L701)

若存在必然者，必然者都是最实在者，且最实在者至多一个，那么任一最实在者都是必然者。

~~~text
∀(X : 𝒰) (necessary, realissimum : X → Prop) . (∃(x : X) . necessary(x)) ⟶ (∀(x : X) . necessary(x) ⟶ realissimum(x)) ⟶ (∀(x, y : X) . realissimum(x) ⟶ realissimum(y) ⟶ x = y) ⟶ (∀(x : X) . realissimum(x) ⟶ necessary(x))
~~~

**范围**　取现有见证，再据唯一性把它认同于待证对象。第一项存在与第二项认定均未由换位产生。

## 秩序、安排和材料的来源

[自然神学证明 A620–627，AA III 416–418](<https://www.korpora.org/Kant/aa03/417.html>)

> Weltbaumeister

康德给从世界的秩序和合目的安排出发的推理估计限度。若只能说明某种组织形式，材料之所以存在仍有待解释。他用受材料限制的世界建筑师说出这一步距离。

### 0259

校读　[`architectLimit`](../../PhilosophyLean/KantCritiques.lean#L710)

若已给一种未被制作的材料，且确有东西被赋形，就既有赋形的实例，又并非一切都被制作。

~~~text
∀(X : 𝒰) (formed, made : X → Prop) (material : X) . ¬made(material) ⟶ (∃(x : X) . formed(x)) ⟶ (∃(x : X) . formed(x)) ∧ ¬(∀(x : X) . made(x))
~~~

**范围**　“有未制材料”直接写入前提，因而只演算一种设想的后果。连建筑师的存在也未由此推出。

## 理性论战中相反主张共用的根据

[方法论 A738–742、782–783，AA III 484 以下及证明的训练](<https://www.korpora.org/Kant/aa03/484.html>)

> ihres polemischen Gebrauchs

论战的训练关乎理性如何公开检查相反主张及各自根据。以下把可共用的前提逐步传给与出发情形相容的设想，检查在这些前提下双方有无定论。

### 0260

推论　[`polemic`](../../PhilosophyLean/KantCritiques.lean#L732)

若所有基础命题在起点为真并沿给定关系保真，而从起点可及的两例对某主张一真一假，则从这些前提既推不出它也推不出它的否定。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(q : W → Prop) (u, v : W) . r(w, u) ⟶ r(w, v) ⟶ q(u) ⟶ ¬q(v) ⟶ ¬Argument(base, q) ∧ ¬Argument(base, λ(x : W) . ¬q(x))))
~~~

**范围**　证明系统只含援引前提与肯定前件。未把一套前提下的双向不可证扩为一切理性运用的限度。

## 法规中信与知的充分性

[A795–822，尤 A820–822，AA III 532–534](<https://www.korpora.org/Kant/aa03/533.html>)

> nur subjectiv zureichend

康德由理性实践上的兴趣谈到希望，继而区分意见、信与知。信的主观充分还涉及当事人如何看待客观根据的不足。这里只保留两种充分条件的组合。

### 0261

校读　[`canon`](../../PhilosophyLean/KantCritiques.lean#L744)

若起点满足全部沿关系保真的基础前提，可及处有一个反例，另有给定的实践根据，则按模型属于信而不属于知。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(q : W → Prop) (other : W) . r(w, other) ⟶ ¬q(other) ⟶ (∀(practical : Prop) . practical ⟶ Faith(practical, Argument(base, q)) ∧ ¬Knowledge(practical, Argument(base, q)))))
~~~

**范围**　主观充分由实践前提给出。客观充分仅用能否在此系统证明来表示，对不足的自觉没有单独编码。

## 建筑术中理念所规定的整体范围与部分位置

[A832–833、B860–861 的系统问题，AA III 538–539](<https://www.korpora.org/Kant/aa03/538.html>)

> die Kunst der Systeme

建筑术问一个理念如何给杂多知识以系统的统一，预定整体的范围与部分间的位置关系。这里取位置已有覆盖这一层作检验。

### 0262

推论　[`architectonic`](../../PhilosophyLean/KantCritiques.lean#L756)

若每个位置已有系统内的一部分占据，则任一外加的系统外部分，都有一个不同于它的系统内部分与它同位。

~~~text
∀(Part, Place : 𝒰) (inSystem : Part → Prop) (place : Part → Place) . (∀(j : Place) . ∃(p : Part) . inSystem(p) ∧ place(p) = j) ⟶ (∀(extra : Part) . ¬inSystem(extra) ⟶ (∃(p : Part) . inSystem(p) ∧ p ≠ extra ∧ place(p) = place(extra)))
~~~

**范围**　只得同位，未证明两部分同义、必然冲突或系统再不能生长。位置齐备是前提。

## 纯粹理性史末尾的批判道路

[A852–856，AA III 549–552](<https://www.korpora.org/Kant/aa03/552.html>)

> Der kritische Weg ist allein noch offen

末段列举独断和怀疑两种科学方法，随即断言只有批判之路还开着。下文把已列方法能穷尽备选办法当作重构的前提，检验从旧路不通到批判之路唯一的一步。

### 0263

概念与条件　[`onlyCritical`](../../PhilosophyLean/KantCritiques.lean#L9240)

给定所试诸路皆已闭、至少一条批判之路可行，则凡可行者皆属批判，恰好当每一可行者都在已试或批判这两类之内。

~~~text
∀(X : 𝒰) (tried, available, critical : X → Prop) . (∀(x : X) . tried(x) ⟶ ¬available(x)) ⟶ (∃(x : X) . available(x) ∧ critical(x)) ⟶ (leftOpen(tried, available, critical) ↔ (∀(x : X) . available(x) ⟶ tried(x) ∨ critical(x)))
~~~

**范围**　所谓“只剩”含有可行者存在，却没有要求只有一条具体的路。旧路皆闭及分类覆盖不能由结语自证。

## 从已有知觉起算的最小范围

[重查 A219–226、B266–273，尤 AA IV 149](<https://www.korpora.org/Kant/aa04/149.html>)

> vor der Wahrnehmung des Dinges

先于对这个对象的知觉认出现实，仍可有别的实际知觉供推断。把联系先规定下来后，可以准确问这种推断最少会伸展到哪些对象。

### 0264

概念与条件　[`leastExtension`](../../PhilosophyLean/KantCritiques.lean#L8944) · [C03](../../READINGS.md#c03)

从给定起点沿指定关系有限步到达的范围包括全部起点，随关系再走一步仍在里面，而且被任何同时满足这两项的范围包含。

~~~text
∀(X : 𝒰) (start : X → Prop) (edge : X → X → Prop) . (∀(x : X) . start(x) ⟶ reached(start, edge, x)) ∧ (∀(x, y : X) . reached(start, edge, x) ⟶ edge(x, y) ⟶ reached(start, edge, y)) ∧ (∀(q : X → Prop) . (∀(x : X) . start(x) ⟶ q(x)) ⟶ (∀(x, y : X) . q(x) ⟶ edge(x, y) ⟶ q(y)) ⟶ (∀(x : X) . reached(start, edge, x) ⟶ q(x)))
~~~

**范围**　零步也算。最小性依赖给定的起点与边，不能据此授权任意一条推断。

### 0265

推论　[`meetActual`](../../PhilosophyLean/KantCritiques.lean#L8959) · [C04](../../READINGS.md#c04)

若许可路径恰是指定关系上的有限步可达，那么按直接知觉或经路径规定的现实者，恰是从知觉项有限步可达的那些项。

~~~text
∀(X : 𝒰) (s : Sensibility(X)) (p : Perception(s)) (edge : X → X → Prop) . (∀(y, x : X) . path(p, y, x) ↔ (∃(n : ℕ) . Steps(edge, y, n, x))) ⟶ (∀(x : X) . Actual(p, x) ↔ reached(perceived(p), edge, x))
~~~

**范围**　假设把路径本身同有限链双向对应。直接所见在右边由零步保留。

## 定时所依的持存者与外经验

[再版唯心论驳斥 B275–279，AA III 191–193，并参 B291 注](<https://www.korpora.org/Kant/aa03/191.html>)

> etwas Beharrliches in der Wahrnehmung

再版主张内经验本身需要外经验。若将理由削弱为每一项还可另有所依，就得检验这种追索何以一定通向外在者。梦例还要求区分外经验一般与各次呈现。

### 0266

推论　[`externalByDescent`](../../PhilosophyLean/KantCritiques.lean#L8985)

若有被知觉的固定者，而每个这样的项或属外，或另有所见的固定者在自然数等级上更低，则有一现实、属外且固定的项，兼有空间和时间形式。

~~~text
∀(X : 𝒰) (s : Sensibility(X)) (p : Perception(s)) (fixed : X → Prop) (rank : X → ℕ) . (∀(x : X) . perceived(p, x) ⟶ fixed(x) ⟶ outer(s, x) ∨ (∃(y : X) . perceived(p, y) ∧ fixed(y) ∧ rank(y) < rank(x))) ⟶ (∃(x : X) . perceived(p, x) ∧ fixed(x)) ⟶ (∃(x : X) . Actual(p, x) ∧ outer(s, x) ∧ fixed(x) ∧ spatial(s, x) ∧ temporal(s, x))
~~~

**范围**　不断降低自然数不可能无限继续。等级是补入的终止条件，结论中的固定者也未必就是出发点。

### 0267

反例　[`distinctSupports`](../../PhilosophyLean/KantCritiques.lean#L9012)

每个编号都可依赖下一个不同的编号，走 n 步恰前进 n 号，却找不到沿依赖严格下降的自然数等级，且可令任何项都不属外。

~~~text
∃(support : ℕ → ℕ → Prop) (outer : ℕ → Prop) . (∀(i : ℕ) . ∃(j : ℕ) . support(i, j) ∧ j ≠ i) ∧ (∀(i, n, j : ℕ) . Steps(support, i, n, j) ⟶ j = i + n) ∧ ¬(∃(r : ℕ → ℕ) . ∀(i, j : ℕ) . support(i, j) ⟶ r(j) < r(i)) ∧ ¬(∃(i : ℕ) . outer(i))
~~~

**范围**　取消循环也未必能让追索停下。由每项另有所依到外物，还需其他论据。

### 0268

例证　[`dream`](../../PhilosophyLean/KantCritiques.lean#L9032)

每个呈现都可以本身合乎实情或有较早的实际项，确有实际项，同时仍有一次呈现并不合实情。

~~~text
∃(presentation, actual : ℕ → Prop) . (∀(i : ℕ) . presentation(i) ⟶ actual(i) ∨ (∃(j : ℕ) . j < i ∧ actual(j))) ∧ (∃(i : ℕ) . actual(i)) ∧ (∃(j : ℕ) . presentation(j) ∧ ¬actual(j))
~~~

**范围**　“有较早的实际项”只编码时间和现实性，甚至没有要求二者内容相似。来源关系的读法须从严。

## 由所见的痕迹返回原因

[A226、B273，AA IV 149](<https://www.korpora.org/Kant/aa04/149.html>)

> des gezogenen Eisenfeiligs

铁屑例再作一次最小检验。先只记录铁屑是否受吸，检查这一个记录能否承担对磁性物质的判断。

### 0269

反例　[`filings`](../../PhilosophyLean/KantCritiques.lean#L8973)

可以令磁性流体总足以引起铁屑反应，两种情形都有铁屑反应，单凭该反应却判不出是否有这种流体。

~~~text
∃(dust, fluid : 𝔹 → Prop) . (∀(w : 𝔹) . fluid(w) ⟶ dust(w)) ∧ (∀(w : 𝔹) . dust(w)) ∧ ¬FormCriterion(λ(w : 𝔹) . dust(w), fluid)
~~~

**范围**　把所见固定、候选解释改变。排除替代解释所需的规律见第 229 项。

## 第三公设把实存的必然性限于受因果规定的状态

[A226–229、B279–282，AA IV 150–151](<https://www.korpora.org/Kant/aa04/150.html>)

> die materiale Nothwendigkeit

公设涉及实存的必然性，所用根据是同别的已给实存的经验联系。康德再把这一推断落到原因所生的结果，即实体的状态。

### 0270

推论　[`conditionalEffects`](../../PhilosophyLean/KantCritiques.lean#L9045)

若现实均合许可，规律在各处都保全现实，规律的后件都属于发生者，实体本身又不属发生者，那么有现实前件依法保证的项在该处现实、获许可且不是实体。

~~~text
∀(W, X : 𝒰) (real, allowed : W → X → Prop) (law : X → X → Prop) (occurs, substance : X → Prop) . (∀(w : W) (x : X) . real(w, x) ⟶ allowed(w, x)) ⟶ (∀(x, y : X) . law(x, y) ⟶ Necessary(λ(w : W) . real(w, x) ⟶ real(w, y))) ⟶ (∀(x, y : X) . law(x, y) ⟶ occurs(y)) ⟶ (∀(y : X) . substance(y) ⟶ ¬occurs(y)) ⟶ (∀(w : W) (y : X) . GivenNecessity(real, law, w, y) ⟶ real(w, y) ∧ allowed(w, y) ∧ ¬substance(y))
~~~

**范围**　实体同发生者不相交及后件的种类由两个输入共同限定。论及条件所定的效果，未宣称没有实体。

## 判断运动的偶然性须回到运动当时

[B290 前后注，AA III 199](<https://www.korpora.org/Kant/aa03/199.html>)

> daß er hernach ruhe

回看先动后静的例子。若拿后来有差别的情形说明运动本来可以不发生，须先核对差别究竟出现在哪一时刻。

### 0271

反例　[`laterRest`](../../PhilosophyLean/KantCritiques.lean#L9072)

一切情形都可以零时运动、一时不动，零时没有静止的替代情形，而二时确有一动一静两种可能。

~~~text
∃(movement : 𝔹 → ℕ → Prop) . (∀(w : 𝔹) . movement(w, 0) ∧ ¬movement(w, 1)) ∧ ¬(∃(w : 𝔹) . ¬movement(w, 0)) ∧ (∃(u, v : 𝔹) . movement(u, 2) ∧ ¬movement(v, 2))
~~~

**范围**　情形之间有分歧也要对准被问的时刻。此例固定早期，另在较晚处放开。

## “有的可能者是现实的”需要见证

[A230–231，AA IV 152](<https://www.korpora.org/Kant/aa04/152.html>)

> einiges Mögliche ist wirklich

重查实然判断换位时的存在承诺。全称句在现实类为空时仍可成立，特称句须能举出一项来。

### 0272

概念与条件　[`conversion`](../../PhilosophyLean/KantCritiques.lean#L9058)

假定现实者皆可能，找到既可能又现实的一项同找到一项现实者等价。

~~~text
∀(X : 𝒰) (actual, possible : X → Prop) . (∀(x : X) . actual(x) ⟶ possible(x)) ⟶ ((∃(x : X) . possible(x) ∧ actual(x)) ↔ (∃(x : X) . actual(x)))
~~~

**范围**　与第 234 项处在不同的 Lean 命名空间，结论相同。统计不同证明声明时须留意这种重复。

### 0273

例证　[`possibleExcess`](../../PhilosophyLean/KantCritiques.lean#L9063)

同一个非空现实域可以同时含于两个候选可能域，一个没有现实以外的项，另一个确实多出一项。

~~~text
∃(actual, p, q : 𝔹 → Prop) . (∃(x : 𝔹) . actual(x)) ∧ (∀(x : 𝔹) . actual(x) ⟶ p(x) ∧ q(x)) ∧ ¬(∃(x : 𝔹) . p(x) ∧ ¬actual(x)) ∧ (∃(x : 𝔹) . q(x) ∧ ¬actual(x))
~~~

**范围**　固定现实和包含条件，可能范围仍待决定。关于绝对可能的讨论还牵涉经验以外的理性使用。

## 理性推论的关系形式和灵魂、世界、上帝三个理念

[A333–340，AA IV 211–215](<https://www.korpora.org/Kant/aa04/212.html>)

> transscendentalen Seelenlehre

康德要把理性推论的关系形式同追求无条件统一的方向联起来，从思维主体、现象的条件系列、一般思想对象的规定，分别引到灵魂、世界和上帝的理念。下面把表中已有的配法同配法唯一的条件分开。

### 0274

概念与条件　[`pairing`](../../PhilosophyLean/KantCritiques.lean#L9107)

按给定表，从三个出发点经判断关系、范畴再映到理念，逐项等于直接取其完成项。

~~~text
∀(p : Pole) . arise(category(relational(p))) = some(completion(p))
~~~

**范围**　三条路径的终点预先写进表里，逐项化简验证一致。理念何以由理性活动生出，还要回读推论形式。

### 0275

推论　[`uniquePairing`](../../PhilosophyLean/KantCritiques.lean#L9112)

若不同出发点必须分到不同理念，主体已配灵魂，现象已配世界，三项的全部配法便唯一。

~~~text
∀(f : Pole → Aim) . distinct(f) ⟶ f(subject) = soul ⟶ f(appearance) = world ⟶ (∀(p : Pole) . f(p) = completion(p))
~~~

**范围**　候选两端各只有三种取值。前两格的填法已经指定。

### 0276

反例　[`mereThree`](../../PhilosophyLean/KantCritiques.lean#L9125)

只固定主体配灵魂并保留各项有别，仍可以让第三项不指向上帝理念。

~~~text
∃(f : Pole → Aim) . distinct(f) ∧ f(subject) = soul ∧ f(thoughtObject) ≠ god
~~~

**范围**　交换另外两项便得反例。仅凭项目数及互不重复，无法再现系统内容。

## 分记诗句中的词与思想的统一

[第二谬误推理 A351–361，AA IV 221–227](<https://www.korpora.org/Kant/aa04/222.html>)

> die einzelne Wörter eines Verses

把一句诗的词分给各人，每人只想到一个词。这一分配使人看清完整思想所要求的统一。康德随后考察思想表象的单一性能否用来规定思维者自身的构成。

### 0277

例证　[`verse`](../../PhilosophyLean/KantCritiques.lean#L9140)

两人各记一词时，每词都有人记，却无人兼记两词。若两人各记全部，确有人掌握整句，却不能说只有一人参与。

~~~text
(∀(j : 𝔹) . ∃(i : 𝔹) . i = j) ∧ ¬wholeVerse(λ(i, j : 𝔹) . i = j) ∧ wholeVerse(λ(x, x′ : 𝔹) . ⊤) ∧ ¬soleContributor(λ(x, x′ : 𝔹) . ⊤)
~~~

**范围**　用掌握各词代理整句，仍未刻画各词构成的一个思想。共同掌握与参与者唯一已经有别。

### 0278

反例　[`sharedBearer`](../../PhilosophyLean/KantCritiques.lean#L9151)

两个可识别的呈现可彼此有别，在一种解释下有共同的底层承担者。固定全部呈现记录仍不能判定两者是否共享承担者。

~~~text
∃(seen : 𝔹 → 𝔹) (under : 𝔹 → 𝔹 → 𝔹) . seen(true) ≠ seen(false) ∧ (∀(i : 𝔹) . under(true, i) = true) ∧ ¬FormCriterion(λ(x : 𝔹) . seen, λ(w : 𝔹) . under(w, true) = under(w, false))
~~~

**范围**　能改变的是记录下的指派。这个试验不把记录可分直接翻译成实体可分。

## 弹性球传递和人格同一

[第三谬误推理 A361–366，AA IV 228–231，尤 A363 注](<https://www.korpora.org/Kant/aa04/229.html>)

> Eine elastische Kugel

康德以弹性球传递运动为比，设想意识内容逐次传下去。在最后一个主体上回顾，先前各项都能记起。记忆里的连续与思维主体数值上的同一由此可分别考察。

### 0279

概念与条件　[`inheritsAll`](../../PhilosophyLean/KantCritiques.lean#L9164)

从零号记忆开始，每步继承先前全部并加入本次记忆，到 n 步所含恰是编号不大于 n 的记忆。

~~~text
∀(n, i : ℕ) . ledger(n, i) ↔ i ≤ n
~~~

**范围**　这是递归定义的准确展开。它规定传了什么，未指定谁在传。

### 0280

反例　[`relay`](../../PhilosophyLean/KantCritiques.lean#L9175)

至少传递一次后，先前各条都在记录中，却不能凭记录判定各条的来源始终是同一主体。

~~~text
∀(n : ℕ) . (∀(i : ℕ) . i ≤ n + 1 ⟶ ledger(n + 1, i)) ∧ ¬FormCriterion(λ(x : ℕ → ℕ) . ledger(n + 1), λ(source : ℕ → ℕ) . enduring(source, n + 1))
~~~

**范围**　让来源一直相同或按序号更换，记录完全相同。观察到的连续性不排除接力。

### 0281

推论　[`provenance`](../../PhilosophyLean/KantCritiques.lean#L9183)

若记录里每一条的来源都与当前来源相同，则截至当前所有时刻的来源一致。

~~~text
∀(source : ℕ → ℕ) (n : ℕ) . (∀(i : ℕ) . ledger(n, i) ⟶ source(i) = source(n)) ⟶ enduring(source, n)
~~~

**范围**　记录完备靠第 279 项，来源相同则是单独追加的信息。由此可见欲证同一性还需要什么。

## 二律背反的间接证明与回溯规则

[A506–508、513–515、520–522，AA III 345–349、356–357](<https://www.korpora.org/Kant/aa03/349.html>)

> eine Regel

「世界有限」和「世界无限」共享把世界当成已给整体的条件，撤回这个条件，两项都可否定。康德继而给出在经验中继续追索的规则。

### 0282

推论　[`indirect`](../../PhilosophyLean/KantCritiques.lean#L9423)

若有已给整体就必有限或无限，而在同一前提下又能分别排除无限和有限，则须否定这个已给整体的前提。

~~~text
∀(whole, finite, infinite : Prop) . (whole ⟶ finite ∨ infinite) ⟶ (whole ⟶ ¬infinite) ⟶ (whole ⟶ ¬finite) ⟶ ¬whole
~~~

**范围**　两项排除都作为输入。不可把结论直接读成没有现象或没有经验世界。

### 0283

例证　[`questions`](../../PhilosophyLean/KantCritiques.lean#L9433)

任给自然数 n，可把已给联系都列入可追问的联系。由零号出发，可追问的链能走任意有限步。只沿已给联系从零号走，走 n 步可以到 n 号，走 n 加一步则到不了任何一项。

~~~text
∀(n : ℕ) . ∃(ask, given : ℕ → ℕ → Prop) . (∀(i, j : ℕ) . given(i, j) ⟶ ask(i, j)) ∧ (∀(k : ℕ) . ∃(x : ℕ) . Steps(ask, 0, k, x)) ∧ Steps(given, 0, n, n) ∧ ¬(∃(x : ℕ) . Steps(given, 0, n + 1, x))
~~~

**范围**　给问路和已得资料各画一类边。继续追索的规则没有凭空补齐资料。

## 从各别的可能规定到一切实在的总和

[先验理想 A582–588，AA III 392–395](<https://www.korpora.org/Kant/aa03/392.html>)

> die distributive Einheit

康德指出人怎样把经验使用的分配统一换成一个整体的集合统一，又考察理性要在何处安顿绝对必然性。概念最合适、排除其他候选和实有其物分别要问。

### 0284

反例　[`collective`](../../PhilosophyLean/KantCritiques.lean#L9457)

可使每一种规定都由某个对象具备，却没有一个对象具备所有规定。

~~~text
∃(has : 𝔹 → 𝔹 → Prop) . (∀(p : 𝔹) . ∃(x : 𝔹) . has(x, p)) ∧ ¬(∃(x : 𝔹) . ∀(p : 𝔹) . has(x, p))
~~~

**范围**　两项各有其所具即可。把全称后的对象提到所有规定之前，改变了原断言。

### 0285

概念与条件　[`bestCandidate`](../../PhilosophyLean/KantCritiques.lean#L9462)

若能逐一决定是否完备，则不完备者都不必然，恰好等价于必然者都完备。

~~~text
∀(X : 𝒰) (complete, necessary : X → Prop) (c : Π(x : X) . Decidable(complete(x))) . (∀(x : X) . ¬complete(x) ⟶ ¬necessary(x)) ↔ (∀(x : X) . necessary(x) ⟶ complete(x))
~~~

**范围**　排除不完备者的要求比“这个概念最相称”强。逆否转回用到可判定性，两边都不承诺有实例。

## 由必然者到最实在者的换位再检

[A607–609，AA III 406–408](<https://www.korpora.org/Kant/aa03/407.html>)

> schlechthin umkehren

在前面的换位中，数值唯一是很强的条件。把它放松到同属最实在者的项是否对必然性给出同一答案，可看出这段推理实际用了什么。

### 0286

推论　[`conversionByAgreement`](../../PhilosophyLean/KantCritiques.lean#L9474)

若有必然者且必然者都属最实在者，则一切最实在者在必然性上一致，等价于它们全都必然。

~~~text
∀(X : 𝒰) (real, necessary : X → Prop) . (∃(x : X) . necessary(x)) ⟶ (∀(x : X) . necessary(x) ⟶ real(x)) ⟶ ((∀(x, y : X) . real(x) ⟶ real(y) ⟶ (necessary(x) ↔ necessary(y))) ↔ (∀(x : X) . real(x) ⟶ necessary(x)))
~~~

**范围**　必要的真例来自第一项存在承诺。无需逐个认同为同一对象，但一致性本身正需要论证。

## 假设的使用与特殊知识的系统联系

[辩证论附录 A642–647，AA III 428–431](<https://www.korpora.org/Kant/aa03/429.html>)

> hypothetischen Gebrauch der Vernunft

把一般者先作有问题的假设，再看多少特殊情形可由之说明。康德讨论这种理性使用怎样让知识趋于系统。下面把符合情况简化为假说的读数与资料逐项相同。

### 0287

概念与条件　[`improvedTest`](../../PhilosophyLean/KantCritiques.lean#L9191)

有容许假说通过截至 n 的每次检验，却通不过延长一步的检验，恰好当有通过旧检验的容许假说在新一项给出不同读数。

~~~text
∀(Y : 𝒰) (allowed : (ℕ → Y) → Prop) (data : ℕ → Y) (n : ℕ) . (∃(h : ℕ → Y) . allowed(h) ∧ fitsTo(h, data, n) ∧ ¬fitsTo(h, data, n + 1)) ↔ (∃(h : ℕ → Y) . allowed(h) ∧ fitsTo(h, data, n) ∧ h(n + 1) ≠ data(n + 1))
~~~

**范围**　这是加一条资料会淘汰某个候选的精确条件。容许哪些假说由外部指定。

### 0288

反例　[`finiteTests`](../../PhilosophyLean/KantCritiques.lean#L9205)

对于任一二值资料列和任一有限截止点，都能编出截至该处完全符合、在下一项失败的假说。

~~~text
∀(n : ℕ) (data : ℕ → 𝔹) . ∃(h : ℕ → 𝔹) . fitsTo(h, data, n) ∧ ¬fitsTo(h, data, n + 1)
~~~

**范围**　这里开放所有二值函数，未考虑一般性、简洁性等选择理由。受限制的候选域可能有不同结果。

## 同类、分种、形式连续和系统联系

[A653–672，AA III 433–443](<https://www.korpora.org/Kant/aa03/437.html>)

> Continuität der Formen

理性要求求取共同的属，在下位继续找差别，又在相邻形式之间寻亲缘。康德把形式连续称作一个理念，指出扩大统一与细分差异的研究兴趣可以相容。下列结构分别测试这些要求。

### 0289

反例　[`branching`](../../PhilosophyLean/KantCritiques.lean#L9265)

可用空表作共同上位，每项都有两个不同的严格下位，却在空表和指定单项表之间插不进第三个不同层级。

~~~text
(∀(x : List(𝔹)) . broader([], x)) ∧ (∀(x : List(𝔹)) . ∃(y, z : List(𝔹)) . broader(x, y) ∧ broader(x, z) ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z) ∧ ¬(∃(v : List(𝔹)) . broader([], v) ∧ broader(v, true ∷ []) ∧ v ≠ [] ∧ v ≠ true ∷ [])
~~~

**范围**　表头添一项代表分支。共同根和无末端分化没有保证任两级之间稠密。

### 0290

推论　[`interpolate`](../../PhilosophyLean/KantCritiques.lean#L9287)

若每一次关系都可插一中项继续成立，则对已关联的两端，任给有限步数，都可以从首端走这么多步，仍留一段关系通向末端。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(x, y : X) . r(x, y) ⟶ (∃(z : X) . r(x, z) ∧ r(z, y))) ⟶ (∀(a, b : X) . r(a, b) ⟶ (∀(n : ℕ) . ∃(z : X) . Steps(r, a, n, z) ∧ r(z, b)))
~~~

**范围**　中间项未要求异于两端。要读成不断发现新种，必须加上严格区分。

### 0291

推论　[`oneSystem`](../../PhilosophyLean/KantCritiques.lean#L9221)

若直接关系对称，则任两项有有限链接通，恰好等价于凡沿每条边保持真值的性质在整个域上处处等值。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(x, y : X) . r(x, y) ⟶ r(y, x)) ⟶ (connected(r) ↔ (∀(f : X → Prop) . (∀(x, y : X) . r(x, y) ⟶ (f(x) ↔ f(y))) ⟶ (∀(x, y : X) . f(x) ↔ f(y))))
~~~

**范围**　反向把“从固定项可达”本身作性质。只作连通性的判准，未把系统知识的全部要求约成连通。

## 研究中设想的统一根据

[A676–681、695–698，AA III 443–446、456–459](<https://www.korpora.org/Kant/aa03/445.html>)

> ein Etwas

理性按某一理念寻求经验知识的统一，并设想有一种东西作为这种统一的根据。这里固定所有观察，考察它们在多大程度上能让人把「有理智」归给这根据本身。

### 0292

校读　[`basisNotDescription`](../../PhilosophyLean/KantCritiques.lean#L9311)

在指定前提集中可证有某个根据，却既证不出有理智的根据，也证不出根本没有这种有理智者。

~~~text
∀(d : ℕ → 𝔹) . Argument(empiricalBase(d), λ(w : OrderView) . ∃(x : ℕ) . Basis(w, x)) ∧ ¬Argument(empiricalBase(d), λ(w : OrderView) . ∃(x : ℕ) . intelligent(w, x)) ∧ ¬Argument(empiricalBase(d), λ(w : OrderView) . ¬(∃(x : ℕ) . intelligent(w, x)))
~~~

**范围**　“根据”事先定义为编号零，故其存在是模型设计。前提囊括与整套观察相容的各情形中都真的命题。结果不能充当从经验发现超感性实体的证明。

## 器官的用途与寻找用途的准则

[A687–688，AA III 452–453](<https://www.korpora.org/Kant/aa03/453.html>)

> den Zwecken des Gliederbaues

解剖者对某一器官所猜的用途可能有误，仍可依目的统一的准则继续寻找。下面区分推翻某一用途的解释和排尽其他可能用途所需的证据。

### 0293

例证　[`oneEndFails`](../../PhilosophyLean/KantCritiques.lean#L9335)

可有一种用途解释在一次检验上失败，同时另有解释通过全部检验。

~~~text
∃(passes : 𝔹 → 𝔹 → Prop) . (∃(e, t : 𝔹) . ¬passes(e, t)) ∧ (∃(e : 𝔹) . ∀(t : 𝔹) . passes(e, t))
~~~

**范围**　存在一次失败还没有涉及其余候选。通过检验也只相对于已定检验域。

### 0294

推论　[`particularEnds`](../../PhilosophyLean/KantCritiques.lean#L9328)

若每一种候选用途各有一次失败的检验，就没有一种用途通过全部检验。

~~~text
∀(E, T : 𝒰) (passes : E → T → Prop) . (∀(e : E) . ∃(t : T) . ¬passes(e, t)) ⟶ ¬(∃(e : E) . ∀(t : T) . passes(e, t))
~~~

**范围**　不同解释可败在不同检验上。量词仍限于列入的各个用途，未否定继续寻找的准则。

## 拿安排者说明秩序又拿秩序证明安排者

[A692–694，AA III 455–457](<https://www.korpora.org/Kant/aa03/456.html>)

> ein fehlerhafter Cirkel

若先把最高理智当作实有，用它规定应发现的秩序，再用这类秩序证明最高理智，就把待证者放在了说明的起点。下面只留下两个反向条件句。

### 0295

反例　[`circular`](../../PhilosophyLean/KantCritiques.lean#L9346)

仅许两条相互推出的条件句作前提，并反复用肯定前件，两个单独结论都推不出。

~~~text
¬Argument(closedCircle, λ(b : 𝔹) . b = true) ∧ ¬Argument(closedCircle, λ(b : 𝔹) . b ≠ false)
~~~

**范围**　以同一个布尔值等于真和不等于假来编码两端。二者可同假，条件句却都为真。反例没有把两个哲学概念定义成同义。

## 三角形内角和的构造

[A713–718，AA III 469–471](<https://www.korpora.org/Kant/aa03/470.html>)

> die Summe seiner Winkel

哲学家分析三角形的概念，几何学家则延长一边、添平行线，借构造见出单从概念分析未得的关系。

### 0296

推论　[`triangleAngles`](../../PhilosophyLean/KantCritiques.lean#L9364)

若角的合并满足结合律，三角形一内角与它的补角合成两直角，且该补角可分成两角，分别等于另两个内角，则三内角合成两直角。

~~~text
∀(Angle : 𝒰) (join : Angle → Angle → Angle) . (∀(x, y, z : Angle) . join(x, join(y, z)) = join(join(x, y), z)) ⟶ (∀(a, b, c, d, e, line, right : Angle) . join(a, line) = join(right, right) ⟶ line = join(d, e) ⟶ d = b ⟶ e = c ⟶ join(join(a, b), c) = join(right, right))
~~~

**范围**　构造所得的分角、对应相等和平角关系都是输入。Lean 核对等式如何合并，未在平面几何中重建作图。

## 从日光下蜡熔泥硬看经验法则的来源

[A765–766，AA III 500，参 A734–737](<https://www.korpora.org/Kant/aa03/500.html>)

> das Wachs

康德说，只凭原有的概念推不出阳光照亮蜡的同时使它熔化，却使泥变硬。这样的规律须向经验学习。下例另从效果追溯原因，把同一组资料可否认出特定原因作为检验。

### 0297

校读　[`wax`](../../PhilosophyLean/KantCritiques.lean#L9374)

可以每种情形都有唯一原因，却没有一个原因贯穿全部情形，且只看恒定信息不能判定任一指定项是否为原因。

~~~text
∃(cause : 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . ∃(i : 𝔹) . cause(w, i) ∧ (∀(j : 𝔹) . cause(w, j) ⟶ i = j)) ∧ ¬(∃(i : 𝔹) . ∀(w : 𝔹) . cause(w, i)) ∧ (∀(i : 𝔹) . ¬FormCriterion(λ(x : 𝔹) . ⋆, λ(w : 𝔹) . cause(w, i)))
~~~

**范围**　这是由结果向原因的辨认试验。原例还问由日光与材料的概念能否预知不同结果，两者不能互相顶替。

**相关校读证明**　[KrV.sunlight](../companion/KrV.md#s6)

## 一项先验证明的根据与写法

[A787–789，AA III 512–513](<https://www.korpora.org/Kant/aa03/512.html>)

> nur ein einziger Beweis

康德谈先验命题只有一个证明，所据是能够规定对象的概念及证明根据。若把“一个”理解为每个中间推步都唯一，就另加了关于证明形式的要求。

### 0298

例证　[`twoRoutes`](../../PhilosophyLean/KantCritiques.lean#L9389)

从零到三的两个两步路径，可各经一个不同的中间点。

~~~text
∃(m, n : ℕ) . via(0, m) ∧ via(m, 3) ∧ via(0, n) ∧ via(n, 3) ∧ m ≠ n
~~~

**范围**　图中经一或经二。端点相同不足以定中间写法，图也没说两条路依靠不同的哲学根据。

### 0299

概念与条件　[`sameGround`](../../PhilosophyLean/KantCritiques.lean#L9394)

若至少有一种合格证明，则任意两种合格证明依据相同，恰好当有一个根据为所有合格证明共用。

~~~text
∀(X, G : 𝒰) (admissible : X → Prop) (ground : X → G) . (∃(x : X) . admissible(x)) ⟶ ((∀(x, y : X) . admissible(x) ⟶ admissible(y) ⟶ ground(x) = ground(y)) ↔ (∃(g : G) . ∀(x : X) . admissible(x) ⟶ ground(x) = g))
~~~

**范围**　把证明映到根据的方式须事先给出。用存在保证了合格证明为空时不会平白得到某一根据。

## 间接证明中的共同预设

[A790–794，AA III 513–516](<https://www.korpora.org/Kant/aa03/513.html>)

> niemals apagogisch

康德担心归谬时双方各把同一条件当成当然，因而驳倒一边后误认另一边已经证明。把共同条件记作 g，争论的内容记作 p，可以逐个检查否定的范围。

### 0300

推论　[`sharedPresupposition`](../../PhilosophyLean/KantCritiques.lean#L9407)

当 p 可判定时，“由排除 g 与非 p 同立便可肯定 g 与 p 同立”这一整个推断成立，恰好当 g 成立。

~~~text
∀(g, p : Prop) (inst : Decidable(p)) . ¬(g ∧ ¬p) ⟶ g ∧ p ↔ g
~~~

**范围**　双条件的左边包括整条蕴涵。由该推断取回 g 的证明用经典分情况，不能从排除一项就略去共同预设。

## 从各自遵行到道德世界

[法规 A807–811，AA III 524–527](<https://www.korpora.org/Kant/aa03/524.html>)

> eine moralische Welt

康德把全体理性者的自由在道德法则下系统地合一，叫作道德世界。再问配得幸福同分得幸福怎样连接，尤其要考虑别人的行动并不受我的遵行支配。

### 0301

反例　[`jointCompliance`](../../PhilosophyLean/KantCritiques.lean#L9485)

每个人各有可以遵行的情形，却可能没有全体一同遵行的情形。

~~~text
∃(obey : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(w : 𝔹) . obey(w, i)) ∧ ¬(∃(w : 𝔹) . ∀(i : 𝔹) . obey(w, i))
~~~

**范围**　同一个人的可能与共同实现的可能交换了量词。道德共同体的一致条件没有自动加入。

### 0302

反例　[`onePerson`](../../PhilosophyLean/KantCritiques.lean#L9490)

即使确有全体遵行的情形，且凡全体遵行时人人各得所应得，仍可以有一人在另一情形遵行而未得所应得。

~~~text
∃(obey, due : 𝔹 → 𝔹 → Prop) . (∃(w : 𝔹) . ∀(i : 𝔹) . obey(w, i)) ∧ (∀(w : 𝔹) . (∀(i : 𝔹) . obey(w, i)) ⟶ (∀(i : 𝔹) . due(w, i))) ∧ (∃(w, i : 𝔹) . obey(w, i) ∧ ¬due(w, i))
~~~

**范围**　后一例中只有部分人遵行。由普遍协作的后果无法直接读出单个行动者可以希望什么。

## 目的的一致与意志的个数

[A815，AA III 529](<https://www.korpora.org/Kant/aa03/529.html>)

> vollkommene Einheit der Zwecke

从道德法则下目的的完全统一谈到最高意志的唯一，康德问多个意志之间怎样能有这种统一。形式试验暂把目的的一致记为对每项选择都相同。

### 0303

概念与条件　[`oneWill`](../../PhilosophyLean/KantCritiques.lean#L9500)

在所有选择逐项一致的前提下，任两意志都相同，等价于凡选择完全一致的两意志都相同。

~~~text
∀(I, P : 𝒰) (chooses : I → P → Prop) . (∀(i, j : I) (p : P) . chooses(i, p) ↔ chooses(j, p)) ⟶ ((∀(i, j : I) . i = j) ↔ (∀(i, j : I) . (∀(p : P) . chooses(i, p) ↔ chooses(j, p)) ⟶ i = j))
~~~

**范围**　后者要求用选择足以辨别意志。公式没要求至少一个意志存在，严格说只得至多一个。

### 0304

反例　[`severalWills`](../../PhilosophyLean/KantCritiques.lean#L9506)

可有两个不同的选择者，每人都要这一项而不要另一项，在所有选择上完全一致。

~~~text
∃(chooses : 𝔹 → 𝔹 → Prop) . (∀(i, j, p : 𝔹) . chooses(i, p) ↔ chooses(j, p)) ∧ (∀(i : 𝔹) . chooses(i, true) ∧ ¬chooses(i, false)) ∧ (∃(i, j : 𝔹) . i ≠ j)
~~~

**范围**　只给选择结果并不具备上一项的辨别力。目的统一的根据为何唯一还须解释。

## 可传达、确信与自知不足

[A820–822，AA III 532–533](<https://www.korpora.org/Kant/aa03/532.html>)

> Der Probirstein des Fürwahrhaltens

可向人传达并得到每个人理性认可，是康德给出的外在试金石，他由此说到推测根据共同。继而对信的说明还写到把自己的认定看作客观上不充分。

### 0305

反例　[`commonError`](../../PhilosophyLean/KantCritiques.lean#L9515)

每个情形中所有人的报告可以彼此相同，其中一个情形人人肯定，而全部报告合看仍判不清哪个情形是真的。

~~~text
∃(report : 𝔹 → 𝔹 → Prop) . (∀(w, i, j : 𝔹) . report(w, i) ↔ report(w, j)) ∧ (∀(i : 𝔹) . report(true, i)) ∧ ¬FormCriterion(λ(w, i : 𝔹) . report(w, i), λ(w : 𝔹) . w = true)
~~~

**范围**　例子让两处都一致肯定。它检验的是报告相同，对每个人的理性都有效这一要求更强。

### 0306

反例　[`awareness`](../../PhilosophyLean/KantCritiques.lean#L9526)

主观充分、客观不充分可以同时成立，也可以要求若自知不足就确有不足，却仍不满足连同自知在内的信。

~~~text
∃(s, o, a : Prop) . Faith(s, o) ∧ (a ⟶ ¬o) ∧ ¬acknowledged(s, o, a)
~~~

**范围**　把自知置为假即可。简式 Faith 只含两种充分性的安排，未表达当事人怎样看待自己的根据。

**相关校读证明**　[KrV.awareBelief](../companion/KrV.md#s7) · [KrV.mistakenAssessment](../companion/KrV.md#s8)

## 急于治疗的医师与道德信念

[A824、828–829，AA III 534、536–537](<https://www.korpora.org/Kant/aa03/536.html>)

> ein Gott und eine künftige Welt

医师面临病人有危险而病因未明的处境，须先采取行动。到了道德信念，康德诉诸无可放弃的目的，另说按自己的见识只有一种条件，而且别人也不知别的。两种“只知”要分别核清。

### 0307

反例　[`doctor`](../../PhilosophyLean/KantCritiques.lean#L9532)

可以人人都知道同一办法，第一人只知道它，却并非所有人所知的都只这一个。

~~~text
∃(known : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . known(i, true)) ∧ (∀(m : 𝔹) . known(false, m) ⟶ m = true) ∧ ¬(∀(i, m : 𝔹) . known(i, m) ⟶ m = true)
~~~

**范围**　区分自己的已知范围与他人的范围。医师的诊断与风险没有进入这个两人模型。

### 0308

校读　[`moralBelief`](../../PhilosophyLean/KantCritiques.lean#L9544)

若各条基础前提都沿给定关系保真，且在起点全部成立，有一个从起点可达的情形不兼有两项信念内容，而主体已采纳道德准则，实践选项非空且全都要求两项内容，则在简式定义下为信而非知。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(govern, beyond, options : W → Prop) (v : W) . r(w, v) ⟶ ¬(govern(v) ∧ beyond(v)) ⟶ (∀(adopt : Prop) . adopt ⟶ (∃(z : W) . options(z)) ⟶ (∀(z : W) . options(z) ⟶ govern(z)) ⟶ (∀(z : W) . options(z) ⟶ beyond(z)) ⟶ ([q : W → Prop ≔ λ(z : W) . govern(z) ∧ beyond(z)] Faith(practicalGround(adopt, options, q), Argument(base, q)) ∧ ¬Knowledge(practicalGround(adopt, options, q), Argument(base, q))))))
~~~

**范围**　两项读作上帝与未来世界。实践选项的范围及共同条件由前提给定，未证明穷尽一切办法。主体自认的层次参看第 306 项。

## 能复述沃尔夫体系的人遇到新问题

[建筑术 A835–838，AA III 541](<https://www.korpora.org/Kant/aa03/541.html>)

> der Wolffischen Philosophie

即使把规定、原理和证明全学会，若撤去一个根据便不知如何自行判断，康德仍称这人对该体系只有历史知识。问题关乎学习者取得知识的方式。

### 0309

例证　[`wolff`](../../PhilosophyLean/KantCritiques.lean#L9556)

两种答法在一种设定下对全部题目相同，在另一设定下却每题都不同。

~~~text
∃(reproduce, infer : 𝔹 → ℕ → 𝔹) . reproduce(false) = infer(false) ∧ (∀(i : ℕ) . reproduce(true, i) ≠ infer(true, i))
~~~

**范围**　把复述和自行推断各当一种答题函数。函数名只是解释，例子没有测验沃尔夫本人的推理。

## 另有可行方法时对“只剩”的检验

[A855–856，AA III 551–552](<https://www.korpora.org/Kant/aa03/552.html>)

> allein noch offen

回到纯粹理性史末尾。若旧路尽闭又有批判可行，想排除还可试的别种方法，就需要第 263 项中的覆盖条件。

### 0310

反例　[`furtherWay`](../../PhilosophyLean/KantCritiques.lean#L9251)

可以所有试过的方法都已不可行，确有可行的批判方法，却仍有另一个可行方法不属批判。

~~~text
∃(tried, available, critical : ℕ → Prop) . (∀(x : ℕ) . tried(x) ⟶ ¬available(x)) ∧ (∃(x : ℕ) . available(x) ∧ critical(x)) ∧ ¬leftOpen(tried, available, critical)
~~~

**范围**　留一个未曾试过的候选即可。没有据此宣称发现了一个历史上真实可行的学派。

## 香、不香和没有气味

[A503–505、B531–533，AA III 345–346](<https://www.korpora.org/Kant/aa03/346.html>)

> die gar nicht riechen

说物体不香也包括全无气味的物体。改说气味坏便保留了有气味这个条件。康德用这种反对关系指出，表面针锋相对的两句可能共同带入一个预设。

### 0311

概念与条件　[`neither`](../../PhilosophyLean/KantCritiques.lean#L9916) · [C05](../../READINGS.md#c05)

若一边是具 D 且 P，另一边是具 D 且非 P，则两边都不成立恰好当 D 不成立。

~~~text
∀(D, P : Prop) . ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
~~~

**范围**　这里有两次整体否定。即使不先决定 P 真假，假定 D 后也能从排除第一边得到非 P，再同第二项冲突。

### 0312

推论　[`shift`](../../PhilosophyLean/KantCritiques.lean#L9922)

给出一件没有 D 的东西，就既能驳倒“件件兼有 D 与 P”，又有一件不兼有二者的东西，同时该件也不具“有 D 而非 P”。

~~~text
∀(X : 𝒰) (D, P : X → Prop) (x : X) . ¬D(x) ⟶ ¬(∀(y : X) . D(y) ∧ P(y)) ∧ (∃(y : X) . ¬(D(y) ∧ P(y))) ∧ ¬(D(x) ∧ ¬P(x))
~~~

**范围**　同一见证做前两件事。不能由第一句失败就在它身上补进 D。

### 0313

反例　[`counterexample`](../../PhilosophyLean/KantCritiques.lean#L9928)

可以有兼具 D 与 P 的项，也有不兼具的项，却找不到有 D 而非 P 的项。

~~~text
∃(D, P : 𝔹 → Prop) . (∃(x : 𝔹) . D(x) ∧ P(x)) ∧ (∃(y : 𝔹) . ¬(D(y) ∧ P(y))) ∧ ¬(∃(z : 𝔹) . D(z) ∧ ¬P(z))
~~~

**范围**　反例来自没有 D 的一项。即便有些物体有香味，驳倒“都香”仍无须出示有坏味者。

## 给世界全体判大小的预设

[A504–507、B532–535，AA III 346–348](<https://www.korpora.org/Kant/aa03/346.html>)

> entweder unendlich

无限和有限若都要把世界当成大小已经确定的全体，那么否定无限与肯定有限就不能随便互换。关键是这两词各含哪些规定。

### 0314

推论　[`magnitude`](../../PhilosophyLean/KantCritiques.lean#L9937) · [C06](../../READINGS.md#c06)

若无限等价于有这样的全体且具某规定，有限等价于有全体且无该规定，则同时否定无限与有限，恰等于否定这种全体。

~~~text
∀(whole, infinite, finite, split : Prop) . (infinite ↔ whole ∧ split) ⟶ (finite ↔ whole ∧ ¬split) ⟶ (¬infinite ∧ ¬finite ↔ ¬whole)
~~~

**范围**　两条释义是前提。用上一组共同条件的推理，未由两种量词本身证明世界究竟如何存在。

## 物体概念中已经给出的广延

[A6–7、B10–12，AA III 33–35。补定位至 Kant.lean 开篇四项](<https://www.korpora.org/Kant/aa03/034.html>)

> alle Körper sind ausgedehnt

同说物体，康德让读者分析广延，再回到经验追问重量的联系。模型只保留这两个标志，把广延预列在概念中。原文还提到不可入性、形状等，未一一列入。

### 0315

概念与条件　[`forced_iff_contained`](../../PhilosophyLean/Kant.lean#L21)

若合格描述仅须包含概念的全部标志，则一标志出现于每个合格描述，恰好当它已属于概念。

~~~text
∀(Mark : 𝒰) (concept : Mark → Prop) (feature : Mark) . (∀(description : Mark → Prop) . Realizes(description, concept) ⟶ description(feature)) ↔ concept(feature)
~~~

**范围**　正向可取概念本身作最小描述。若只准用现实样本，这一步就未必可行。

### 0316

推论　[`extension_follows_from_body`](../../PhilosophyLean/Kant.lean#L37)

合乎所定物体概念的描述一定含有广延。

~~~text
∀(description : Mark → Prop) . Realizes(description, bodyConcept) ⟶ description(extension)
~~~

**范围**　定义已将广延列入，证明只核实其分析后果。原文选择广延的理由需另读。

### 0317

例证　[`weight_left_open`](../../PhilosophyLean/Kant.lean#L42)

可以有两个都合乎这份物体概念的描述，一个列有重量，一个不列重量。

~~~text
(∃(description : Mark → Prop) . Realizes(description, bodyConcept) ∧ description(weight)) ∧ (∃(description : Mark → Prop) . Realizes(description, bodyConcept) ∧ ¬description(weight))
~~~

**范围**　两项都是描述。未列某标志也不能直接当作观察到一个没有重量的物体。

### 0318

反例　[`universal_agreement_without_containment`](../../PhilosophyLean/Kant.lean#L52)

在一个非空样本域中可以让样本都合乎物体概念且都有重量，重量却没有列入概念。

~~~text
∃(population : 𝟙 → Mark → Prop) . (∀(x : 𝟙) . Realizes(population(x), bodyConcept)) ∧ (∀(x : 𝟙) . population(x, weight)) ∧ ¬bodyConcept(weight)
~~~

**范围**　样本域只有一项，足以分开样本全称与概念所含。它未评价天平读数或物理理论。

## 几个通用的判别与回溯步骤

[技术引理，回指 A193–195、508–523，AA IV 131、III 348–357](<https://www.korpora.org/Kant/aa04/131.html>)

> die Bedingung zu einer Regel

一部分辅助证明在不同章节共用。先辨认资料在何种比较下能固定判断，再看事件如何依规则通向前项，以及哪条条件使追索能接下去。

### 0319

辅助引理　[`separates`](../../PhilosophyLean/KantCritiques.lean#L20)

若给定关系从某项通到另一项，所测性质在前一项真而在后一项假，则该性质不沿此关系保真。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (p : W → Prop) (u, v : W) . r(u, v) ⟶ p(u) ⟶ ¬p(v) ⟶ ¬Settled(r, p)
~~~

**范围**　这是通用反例引理，关系未要求对称。只有注明关系代表同证据时才有相应的认识论读法。

### 0320

推论　[`secondAnalogy`](../../PhilosophyLean/KantCritiques.lean#L435)

具备指定事件经验条件的该项，有一个依规则在先而不容倒置的前项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) (n : ℕ) . Experience(t, u, n) ⟶ ObjectiveOrder(k, n)
~~~

**范围**　先用事件判断取得因果范畴，再用时间图型和固定次序。关键联系已包含在所给知性与图型结构中。

### 0321

推论　[`causalRegress`](../../PhilosophyLean/KantCritiques.lean#L581)

给出两种演绎途径中的一种，并要求每一事件所需的前项都能在记录中作为事件找到，则从任一事件可按前项关系回溯任意指定的有限步。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) . Nonempty(Threefold(t)) ∨ Nonempty(Apperception(t)) ⟶ (∀(m : ℕ) (a : R) . event(u, m) ⟶ requiresBefore(k, a, item(t, m)) ⟶ (∃(n : ℕ) . item(t, n) = a ∧ event(u, n))) ⟶ (∀(m : ℕ) . event(u, m) ⟶ (∀(d : ℕ) . ∃(n : ℕ) . Steps(Prior(k), m, d, n)))
~~~

**范围**　记录覆盖条件使下一次仍能用事件原理。此处不使用第 254 项另加的自由标记。

## 把分歧追到实际使用的前提

[技术引理，参证明的训练 A782–794 及初版序，AA III 509–516、IV 7–8](<https://www.korpora.org/Kant/aa03/513.html>)

> der apagogische

先约定推论只从给定前提出发，依肯定前件推进。若争议在结论中现身，可以反向检查有没有哪一个根据也随解释而改变。

### 0322

辅助引理　[`discipline`](../../PhilosophyLean/KantCritiques.lean#L723)

若起点满足全部基础前提，各前提又沿指定关系保真，则从它们按规则推出的结论在起点可及的每个情形都真。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(q : W → Prop) . Argument(base, q) ⟶ (∀(v : W) . r(w, v) ⟶ q(v))))
~~~

**范围**　对证明树归纳。这里检验的是规则保真，尚未保证前提在哲学上可获许可。

### 0323

辅助引理　[`disputedGround`](../../PhilosophyLean/KantCritiques.lean#L1850)

若所有基础前提在一例成立、结论有证明、另一例却否定结论，则至少有一条基础前提在前例真而在后例假。

~~~text
∀(W : 𝒰) (base : (W → Prop) → Prop) (p : W → Prop) (u, v : W) . (∀(q : W → Prop) . base(q) ⟶ q(u)) ⟶ Argument(base, p) ⟶ ¬p(v) ⟶ (∃(q : W → Prop) . base(q) ∧ q(u) ∧ ¬q(v))
~~~

**范围**　证明沿一棵给定的树查找，在推理处分情况。结论只说有这样一条，未断言所有前提都可疑。
