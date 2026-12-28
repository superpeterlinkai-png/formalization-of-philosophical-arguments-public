# 康德《纯粹理性批判》　逐条核读

[著述与体系](../../systems/Kant.md) · [总目](../README.md) · [数据](../readings/01-KrV.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 初版序中向更远条件的追溯

[AA IV 7](<https://www.korpora.org/Kant/aa04/007.html>)

> entfernteren Bedingungen

理性从经验中不能不用、也经受过经验检验的原理起步，循这些原理追溯到更远的条件。康德说，问题始终接续而来，照此做下去事情就始终没有做完。理性于是觉得自己不得不诉诸越出一切可能经验使用的原理。

### 0001

推论　[`farther`](../../PhilosophyLean/KantCritiques.lean#L1331)

若从起点沿条件关系走到的每一处都能再走一步，每一步又都使深度严格增加，那么给定任一自然数上界 b，走 b 加一步能到达深度超过 b 的地方。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (a : X) (d : X → ℕ) . (∀(x, y : X) . r(x, y) ⟶ d(x) < d(y)) ⟶ (∀(n : ℕ) (x : X) . Steps(r, a, n, x) ⟶ (∃(y : X) . r(x, y))) ⟶ (∀(bound : ℕ) . ∃(x : X) . Steps(r, a, bound + 1, x) ∧ bound < d(x))
~~~

**范围**　用自然数计深度、规定每步都严格增加，是对“更远”的一种量化。下一条复核康德所说的工作未完，只用到可以继续追溯。

### 0002

推论　[`furtherCondition`](../../PhilosophyLean/KantCritiques.lean#L1347)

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

概念与条件　[`recourseBeyondExperience`](../../PhilosophyLean/KantCritiques.lean#L1761)

在理性后来诉诸的原理中，若确有原理在用，凡在用的都越出可能经验，越出者都不能由经验检验，那么确实用到了越出经验的原理，且其中没有一条可由经验检验。

~~~text
∀(P : 𝒰) (used, beyond, testable : P → Prop) . (∃(p : P) . used(p)) ⟶ (∀(p : P) . used(p) ⟶ beyond(p)) ⟶ (∀(p : P) . beyond(p) ⟶ ¬testable(p)) ⟶ (∃(p : P) . used(p) ∧ beyond(p)) ∧ ¬(∃(p : P) . used(p) ∧ testable(p))
~~~

**范围**　只取后来诉诸的这一组。若把起初一直在经验中得到验证的原理也包括进来，第二个前提就不合原文。

### 0004

推论　[`errorFromContradiction`](../../PhilosophyLean/KantCritiques.lean#L1774)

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

概念与条件　[`popularDiction`](../../PhilosophyLean/KantCritiques.lean#L2104)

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

推论　[`reliabilityAcrossTasks`](../../PhilosophyLean/KantCritiques.lean#L2114)

考察同一原理。若它在任何一项理性任务上的充分可靠性都要求它足以应付全部任务，那么只要有一项不能应付，它就不能在任何一项上得到充分信赖。

~~~text
∀(Q : 𝒰) (task, adequate, reliable : Q → Prop) . (∀(q : Q) . task(q) ⟶ reliable(q) ⟶ (∀(r : Q) . task(r) ⟶ adequate(r))) ⟶ (∃(r : Q) . task(r) ∧ ¬adequate(r)) ⟶ (∀(q : Q) . task(q) ⟶ ¬reliable(q))
~~~

**范围**　把康德诉诸理性的统一性所作的判断展开为首项条件。理性统一如何支持该条件仍取自原段。充分可靠性在此要求能应付其余任务，结论仍容许某一具体解答碰巧正确。

## 先天认识所要求的确实性

[AA IV 11](<https://www.korpora.org/Kant/aa04/011.html>)

> schlechthin nothwendig

在批判中，康德连貌似假说的东西都要排除。每一项要求先天地确立的认识都要求被视为绝对必然。规定全部先天知识的研究本身还要给出这种确实性的准绳。

### 0007

概念与条件　[`licenseTest`](../../PhilosophyLean/KantCritiques.lean#L1843)

在这里规定的证明树中，每条获准的原理都必然，恰好等于每棵不依赖经验的证明树中各步都必然。逆向推理把一条原理单独作一棵树。

~~~text
∀(W : 𝒰) (w : W) (L : (W → Prop) → Prop) . (∀(p : W → Prop) . L(p) ⟶ Necessary(p)) ↔ (∀(p : W → Prop) (t : Ground(w, L, p)) . Independent(t) ⟶ RequiredThroughout(t))
~~~

**范围**　这里用一切赋值下成立表示必然性。树的构造已限定推理种类，原理获准的根据仍须逐条说明。

## 先验演绎的两面与本书的主旨

[AA IV 11–12](<https://www.korpora.org/Kant/aa04/011.html>)

> objective Gültigkeit

客观的演绎要说明纯粹知性概念的先天客观有效性。主观的演绎考察纯粹知性自身的可能和它所依据的认识能力。批判的主要任务在于认清知性和理性独立于经验所能认识的内容及范围。即使读者未被主观的演绎充分说服，康德仍认为初版第 92 至 93 页的论述单独也可能足以给客观的演绎以充分力量。

### 0008

推论　[`objectiveGrounds`](../../PhilosophyLean/KantCritiques.lean#L2136)

若仅凭一组根据就有对客观有效性的论证，而这组根据在读者仍接受的前提中全部保留，那么从保留的前提仍能推出客观有效性。

~~~text
∀(W : 𝒰) (grounds, retained : (W → Prop) → Prop) (validity : W → Prop) . Argument(grounds,validity) ⟶ (∀(p : W → Prop) . grounds(p) ⟶ retained(p)) ⟶ Argument(retained,validity)
~~~

**范围**　这里逐步保留一份给定论证。初版第 92 至 93 页单独也可望支持客观演绎，是康德在序中作的判断，列作推论的出发点。

## 批判列出的原理与体系尚待搜集的派生概念

[AA IV 13–14](<https://www.korpora.org/Kant/aa04/014.html>)

> nach und nach aufgesucht

康德认为有可能在不长的时间内完成形而上学。他预告《自然的形而上学》时说，批判已经列出体系所需的全部原理，体系要详备还须找齐派生概念。这些概念事先无法悉数估定，须陆续寻得。概念的分析也要做到批判中综合所达到的详尽程度。

### 0009

推论　[`derivedConcepts`](../../PhilosophyLean/KantCritiques.lean#L2125)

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

推论　[`metaphysicalStandstill`](../../PhilosophyLean/KantCritiques.lean#L1867)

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

概念与条件　[`distinctionOfStandpoints`](../../PhilosophyLean/KantCritiques.lean#L2147)

若就事物自身而言有无条件者，而就我们认识事物的方式而言没有，那么有同一对象，在前一考察下可以如此规定，在后一考察下不可以。因此不能把这项规定从前者一概移到后者。

~~~text
∀(X : 𝒰) (asKnown, inItself : X → Prop) . (∃(x : X) . inItself(x)) ⟶ (∀(x : X) . ¬asKnown(x)) ⟶ (∃(x : X) . inItself(x) ∧ ¬asKnown(x)) ∧ ¬(∀(x : X) . inItself(x) ⟶ asKnown(x))
~~~

**范围**　两个谓词都说无条件者在相应考察下可否见于该对象。存在前提把康德提出的归属写成模型假设，未给出对某一特定自在之物的认识，推演只检验把这项规定照搬到经验对象上的后果。

## 给自身存在定时所需要的持存者

[AA III 23–25](<https://www.korpora.org/Kant/aa03/023.html>)

> beharrlichen Vorstellung

康德在驳斥唯心论的补正中说，内在的规定根据都是表象。要规定这些表象的更替，还需要同它们有别的持存者。表象本身可以十分多变，所表象的却是某个持存者。这里的起点是内经验中对自己在时间中存在的意识。至于给定的哪些直观确有外部对象与之相应，还要在各个场合依经验的规则判断。

### 0012

推论　[`permanenceForDating`](../../PhilosophyLean/KantCritiques.lean#L2159)

若自身存在已在时间中得到规定，这又要求知觉到某个作为定时根据的持存者，且充当这一根据者或在内或在外，在内的规定根据全是表象，而定时所需的持存者有别于一切表象，则有一个被知觉的外在持存者充当这一根据，它是现实的，有空间和时间规定。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (standard, inner, representation : R → Prop) (dated : Prop) . dated ⟶ (dated ⟶ (∃(x : R) . perceived(p,x) ∧ standard(x))) ⟶ (∀(x : R) . standard(x) ⟶ inner(x) ∨ outer(s,x)) ⟶ (∀(x : R) . inner(x) ⟶ representation(x)) ⟶ (∀(x : R) . standard(x) ⟶ ¬representation(x)) ⟶ (∃(x : R) . perceived(p,x) ∧ standard(x) ∧ outer(s,x) ∧ Actual(p,x) ∧ spatial(s,x) ∧ temporal(s,x))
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

推论　[`residue`](../../PhilosophyLean/KantCritiques.lean#L1360)

若清单中每个抽去特征的操作都保持指定性质，那么从有此性质的起点顺次做完整份有限清单，末了还保有它。

~~~text
∀(X : 𝒰) (P : X → Prop) (edits : List(X → X)) . (∀(f : X → X) . f ∈ edits ⟶ (∀(x : X) . P(x) ⟶ P(f(x)))) ⟶ (∀(x : X) . P(x) ⟶ P(strip(edits, x)))
~~~

**范围**　要用在空间上，正得先说明为什么每一次都能留下空间。列出抽去的性质本身没有给出这种保证。

### 0024

推论　[`spaceAfterAbstraction`](../../PhilosophyLean/KantCritiques.lean#L1372)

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

反例　[`habitualLink`](../../PhilosophyLean/KantCritiques.lean#L1852)

任给一个有限的观察范围，都有两种历程，在这段里次次相随，从第一项起直到以后都同样期待相随，却有一条历程里始终相随，另一条里有例外。

~~~text
∀(n : ℕ) . ∃(follows, expect : 𝔹 → ℕ → Prop) . (∀(b : 𝔹) (i : ℕ) . i ≤ n ⟶ follows(b, i)) ∧ (∀(b : 𝔹) (i : ℕ) . expect(b, i)) ∧ ¬Settled(λ(u, v : 𝔹) . (∀(i : ℕ) . i ≤ n ⟶ (follows(u, i) ↔ follows(v, i))) ∧ (∀(i : ℕ) . expect(u, i) ↔ expect(v, i)), λ(b : 𝔹) . ∀(i : ℕ) . follows(b, i))
~~~

**范围**　模型给定各次期待，略去习惯形成的过程。这里检验的是康德所述的习惯说。例中的两条历程是对严格普遍性的检验。

## 经验的确实性与最初的原理

[AA III 29–30](<https://www.korpora.org/Kant/aa03/030.html>)

> ihre Gewißheit

康德在举例之后补充了一个可以继续展开的论证。若经验所遵循的规则一再追溯都来自经验，也就全是偶然的，经验本身的确实性就无从取得。他在这里仅提示先天原理对于经验可能性的必要性。

### 0026

推论　[`necessaryLeaf`](../../PhilosophyLean/KantCritiques.lean#L2180)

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

概念与条件　[`roleCriterion`](../../PhilosophyLean/KantCritiques.lean#L1795)

先为每一项指定承载者。每项或承载自身，或依附于另一自载者，当且仅当再取一次承载者总得到同一项。

~~~text
∀(X : 𝒰) (s : X → X) . (∀(x : X) . substanceRole(s, x)) ↔ (∀(x : X) . s(s(x)) = s(x))
~~~

**范围**　固定点在这里表示自载。把实体解释为指定函数的固定点，尚未处理实体在时间中的持存。

### 0028

概念与条件　[`bearerOfDependent`](../../PhilosophyLean/KantCritiques.lean#L1808)

按这套承载关系，若某项符合上述规定而不承载自身，它就有一项与自己相异、且承载自身的承载者。

~~~text
∀(X : 𝒰) (s : X → X) (x : X) . substanceRole(s,x) ⟶ s(x) ≠ x ⟶ (∃(y : X) . s(x) = y ∧ y ≠ x ∧ s(y) = y)
~~~

**范围**　康德说依附于实体。用函数给每一项指定一个承载者是这里的表示办法。

### 0029

推论　[`retainRole`](../../PhilosophyLean/KantCritiques.lean#L1817)

若某项的承载者自载，且清单上每种操作都能同取承载者交换次序，那么抽去经验属性后，该项仍在自载或依附的两种角色之中。

~~~text
∀(X : 𝒰) (s : X → X) (edits : List(X → X)) . (∀(f : X → X) . f ∈ edits ⟶ (∀(y : X) . s(f(y)) = f(s(y)))) ⟶ (∀(x : X) . s(s(x)) = s(x) ⟶ substanceRole(s, strip(edits, x)))
~~~

**范围**　交换次序不影响结果是为推演补入的充分条件。它允许承载者的表象也随之简化，还允许依附者的表象同承载者的表象合并。

### 0030

推论　[`unavoidableRole`](../../PhilosophyLean/KantCritiques.lean#L1831)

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

推论　[`analysisOfBody`](../../PhilosophyLean/KantCritiques.lean#L2193)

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

概念与条件　[`referenceThroughIntuition`](../../PhilosophyLean/KantCritiques.lean#L2511)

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

概念与条件　[`twoStageIsolation`](../../PhilosophyLean/KantCritiques.lean#L2537)

先去掉知性所思的概念内容，再去掉感觉材料，两栏都空，形式仍如原来。对所得结果重做两步，结果不变。

~~~text
∀(C, M, F : 𝒰) (p : Presentation(C, M, F)) . conceptual(isolatePure(p)) = none ∧ sensibleMatter(isolatePure(p)) = none ∧ form(isolatePure(p)) = form(p) ∧ isolatePure(isolatePure(p)) = isolatePure(p)
~~~

**范围**　把形式单列为一个字段，预先规定它在这两步中保留。重复操作的效果是模型的附带性质。第 324 条另查交换次序的结果。

### 0324

辅助引理　[`removalOrder`](../../PhilosophyLean/KantCritiques.lean#L2545)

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

概念与条件　[`tasteTestsRule`](../../PhilosophyLean/KantCritiques.lean#L2553)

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

概念与条件　[`spaceObjectAsymmetry`](../../PhilosophyLean/KantCritiques.lean#L2563)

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

概念与条件　[`thinkingRestrictedSpaces`](../../PhilosophyLean/KantCritiques.lean#L2574)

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

概念与条件　[`noFinalSpatialBound`](../../PhilosophyLean/KantCritiques.lean#L2584)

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

概念与条件　[`qualifyingOuterSubject`](../../PhilosophyLean/KantCritiques.lean#L2599)

空间规定对外部现象普遍有效，按定义等于对任一项说，只要它作为外部现象被考察，就有空间规定。

~~~text
∀(X : 𝒰) (outer, spatial : X → Prop) . ValidFor(outer, spatial) ↔ (∀(x : X) . outer(x) ⟶ spatial(x))
~~~

**范围**　这里只展开受限的全称判断。「彼此并列」合记为一项空间规定，判定其效力所据的外感官学说见前文。

### 0325

推论　[`validityForOuterExperience`](../../PhilosophyLean/KantCritiques.lean#L2608)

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

例证　[`roseColourByEye`](../../PhilosophyLean/KantCritiques.lean#L2618)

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

概念与条件　[`successionInLine`](../../PhilosophyLean/KantCritiques.lean#L2639)

设用沿线的先后位置表示时间的先后，按这一次序排列的线段同时存在。那么，对每一对相继的时间部分，所画的对应部分既沿线有序，也在图上共在。

~~~text
∀(L, T : 𝒰) (before : T → T → Prop) (along, together : L → L → Prop) (draw : T → L) . (∀(s, t : T) . before(s, t) ⟶ along(draw(s), draw(t))) ⟶ (∀(p, q : L) . along(p, q) ⟶ together(p, q)) ⟶ (∀(s, t : T) . before(s, t) ⟶ along(draw(s), draw(t)) ∧ together(draw(s), draw(t)))
~~~

**范围**　时间和线用不同的类型。相继只说时间部分，共在只说线的部分。此处只写出次序的表示。

## 外部现象间接服从时间条件

[AA IV 38](<https://www.korpora.org/Kant/aa04/038.html>)

> Bestimmungen des Gemüths

即使表象以外物为对象，作为心灵的规定，它也属于内在状态。内在状态服从内直观的形式。时间直接制约内在现象，经由表象的这一归属也间接制约外部现象。

### 0041

推论　[`outerIsAlsoTemporal`](../../PhilosophyLean/KantCritiques.lean#L2631)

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

推论　[`timeInEveryExperience`](../../PhilosophyLean/KantCritiques.lean#L2651)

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

推论　[`changeRequiresEmpiricalTime`](../../PhilosophyLean/KantCritiques.lean#L2664)

若确有变化，又凡变化者都在时间中，就有某物在时间中。

~~~text
∀(X : 𝒰) (changes, temporal : X → Prop) . (∃(x : X) . changes(x)) ⟶ (∀(x : X) . changes(x) ⟶ temporal(x)) ⟶ (∃(x : X) . temporal(x))
~~~

**范围**　证明取发生变化的那一项为见证。这只写出异议中有变化者处于时间中的一步。康德对时间实在性的说明还涉及内直观的形式。

### 0044

推论　[`sameDeterminationWithoutTime`](../../PhilosophyLean/KantCritiques.lean#L2674)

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

推论　[`useWithinSensibility`](../../PhilosophyLean/KantCritiques.lean#L2683)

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

推论　[`motionAndChangeRequirePerception`](../../PhilosophyLean/KantCritiques.lean#L2691)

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

推论　[`clarificationLimit`](../../PhilosophyLean/KantCritiques.lean#L2926)

若一项断言未由现有呈现决定，则把这些呈现交给任何固定的澄清函数，所得仍不能决定该断言。

~~~text
∀(W, E, D : 𝒰) (showing : W → E) (claim : W → Prop) . ¬OnEvidence(showing, claim) ⟶ (∀(clarify : E → D) . ¬OnEvidence(λ(w : W) . clarify(showing(w)), claim))
~~~

**范围**　把相同呈现下判断保持不变作为「决定」的条件。起初就不能决定是前提。证明只及不增加新材料的澄清。

### 0048

例证　[`clarifyRight`](../../PhilosophyLean/KantCritiques.lean#L2936)

若已看清的标志全都属于概念，又有原有标志尚未看清，则存在一个范围，包含已看清的标志并至少多含一项，恰好涵盖原有的所有标志。起初看清的标志尚未涵盖全部内容。

~~~text
∀(M : 𝒰) (content, seen : M → Prop) . Explicit(content, seen) ⟶ (∃(m : M) . content(m) ∧ ¬seen(m)) ⟶ (∃(displayed : M → Prop) . Explicit(content, displayed) ∧ (∀(m : M) . seen(m) ⟶ displayed(m)) ∧ (∃(m : M) . displayed(m) ∧ ¬seen(m)) ∧ (∀(m : M) . content(m) ⟶ displayed(m))) ∧ ¬(∀(m : M) . content(m) ⟶ seen(m))
~~~

**范围**　以概念原有的标志范围作见证。谓词表示哪些标志属于这一范围，不要求能逐一枚举。

## 太阳雨、虹和雨滴

[AA IV 44–45](<https://www.korpora.org/Kant/aa04/044.html>)

> den Regenbogen eine bloße Erscheinung

在物理的意义上，把太阳雨中的虹说成显象，把雨说成事物本身，康德承认这种说法有根据。雨在一般经验中无论感官所处位置如何都这样被规定。转到表象同对象的先验关系上，连雨滴、雨滴的圆形和它们下落的空间都仍须在感性直观中说明。康德在这里明说先验对象依然不为我们所知。

### 0049

概念与条件　[`rainAcrossPositions`](../../PhilosophyLean/KantCritiques.lean#L2949)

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

推论　[`geometricSource`](../../PhilosophyLean/KantCritiques.lean#L2959)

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

推论　[`twoExcluded`](../../PhilosophyLean/KantCritiques.lean#L2993)

若两个异点至多同在一条直线上，就不会有两条不同的直线都通过这两个点。

~~~text
∀(P, L : 𝒰) (onLine : P → L → Prop) . UniqueJoin(onLine) ⟶ ¬TwoSides(onLine)
~~~

**范围**　这里把两边形缩成两端共点的关联结构。连线唯一性已经是几何要求，还没有谈到面积。

### 0052

例证　[`triangularIncidence`](../../PhilosophyLean/KantCritiques.lean#L3004)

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

辅助引理　[`transferCriterion`](../../PhilosophyLean/KantCritiques.lean#L3019)

若对所有可构造项成立的每一个性质都适用于全部目标项，则每一目标项都可构造。反过来也成立。

~~~text
∀(X : 𝒰) (constructible, target : X → Prop) . Transfers(constructible, target) ↔ (∀(x : X) . target(x) ⟶ constructible(x))
~~~

**范围**　这是对论证的加强检验。回推时用「可构造」本身作待传递的性质。康德谈的是几何构造所必需的规定。

### 0054

推论　[`formOfConstructedTriangle`](../../PhilosophyLean/KantCritiques.lean#L3026)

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

推论　[`noExtraction`](../../PhilosophyLean/KantCritiques.lean#L1385)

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

概念与条件　[`changeOfPlace`](../../PhilosophyLean/KantCritiques.lean#L1405)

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

推论　[`emptyOrBlind`](../../PhilosophyLean/KantCritiques.lean#L3038)

设认识须有给出的直观与所思概念相应。没有直观、没有所思概念、凡给出的直观都与所思概念不相应，这三种情形各自足以排除认识。

~~~text
∀(I, C : 𝒰) (given : I → Prop) (thought : C → Prop) (matchesObject : I → C → Prop) (cognition : Prop) . (cognition ⟶ Pairing(given, thought, matchesObject)) ⟶ (∀(i : I) . ¬given(i)) ∨ (∀(c : C) . ¬thought(c)) ∨ (∀(i : I) (c : C) . given(i) ⟶ thought(c) ⟶ ¬matchesObject(i, c)) ⟶ ¬cognition
~~~

**范围**　用配对表达原段要求的联结。配对在这里是必要条件。

### 0060

概念与条件　[`correspondingIntuition`](../../PhilosophyLean/KantCritiques.lean#L3052)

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

概念与条件　[`applicationAndAttention`](../../PhilosophyLean/KantCritiques.lean#L3064)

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

例证　[`geometricDetermination`](../../PhilosophyLean/KantCritiques.lean#L3072)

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

辅助引理　[`formCriterionIff`](../../PhilosophyLean/KantCritiques.lean#L3084)

存在一个只看形式就能准确判明真假的谓词，当且仅当同形式判断有相同的真值。

~~~text
∀(J, F : 𝒰) (form : J → F) (trueOf : J → Prop) . FormCriterion(form, trueOf) ↔ OnEvidence(form, trueOf)
~~~

**范围**　从同形式保真构造判准，所用谓词是存在具有这种形式的真判断。这个存在证明没有给出可执行的判定法。

### 0064

推论　[`necessaryFormalTest`](../../PhilosophyLean/KantCritiques.lean#L3100)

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

推论　[`noUnrestrictedUse`](../../PhilosophyLean/KantCritiques.lean#L3110)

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

辅助引理　[`completeBySlots`](../../PhilosophyLean/KantCritiques.lean#L3127)

若表中各项合格且各在其位，每一合格概念都能归入某个位置，而且每一位置至多容纳一个合格概念，则合格者恰好是表中各项。

~~~text
∀(X, Slot : 𝒰) (qualifies : X → Prop) (table : Slot → X) (placed : X → Slot → Prop) . (∀(k : Slot) . qualifies(table(k))) ⟶ (∀(k : Slot) . placed(table(k), k)) ⟶ (∀(x : X) . qualifies(x) ⟶ (∃(k : Slot) . placed(x, k))) ⟶ (∀(k : Slot) (x, y : X) . qualifies(x) ⟶ qualifies(y) ⟶ placed(x, k) ⟶ placed(y, k) ⟶ x = y) ⟶ (∀(x : X) . qualifies(x) ↔ (∃(k : Slot) . table(k) = x))
~~~

**范围**　每个合格概念都有位置可居是证明所需的涵盖条件。位置的唯一占用由模型另加。

### 0067

辅助引理　[`placeByPrinciple`](../../PhilosophyLean/KantCritiques.lean#L3143)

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

推论　[`mediatedPredication`](../../PhilosophyLean/KantCritiques.lean#L3153)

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

校读　[`predicatesInTwoReadings`](../../PhilosophyLean/KantCritiques.lean#L3161)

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

概念与条件　[`singularUse`](../../PhilosophyLean/KantCritiques.lean#L3170)

对任何给定的 a，说凡等于 a 的对象都有性质 p，同直接说 a 有 p 等价。

~~~text
∀(X : 𝒰) (a : X) (p : X → Prop) . (∀(x : X) . x = a ⟶ p(x)) ↔ p(a)
~~~

**范围**　将范围限制到相等者只模拟无例外地应用谓词，未把单称主词说成一个具有普通类范围的概念。

### 0071

辅助引理　[`singularRange`](../../PhilosophyLean/KantCritiques.lean#L3177)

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

概念与条件　[`soulInRemainder`](../../PhilosophyLean/KantCritiques.lean#L3188)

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

概念与条件　[`conditionalForce`](../../PhilosophyLean/KantCritiques.lean#L3196)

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

推论　[`disjunctiveSphere`](../../PhilosophyLean/KantCritiques.lean#L3203)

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

概念与条件　[`assertoricMinor`](../../PhilosophyLean/KantCritiques.lean#L3221)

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

推论　[`carryStep`](../../PhilosophyLean/KantCritiques.lean#L3240)

若原来个位的余数小于十，计一次总量增一，新的余数仍小于十。

~~~text
∀(p : ℕ × ℕ) . π₂(p) < 10 ⟶ amount(countOne(p)) = amount(p) + 1 ∧ π₂(countOne(p)) < 10
~~~

**范围**　整十的组数可任意大。具体进位操作由模型给出。

### 0077

推论　[`groupingPreserves`](../../PhilosophyLean/KantCritiques.lean#L3253)

从余数合规的记录出发，计任意 n 次，总量增加 n，余数仍合规。

~~~text
∀(p : ℕ × ℕ) . π₂(p) < 10 ⟶ (∀(n : ℕ) . amount(countFrom(p, n)) = amount(p) + n ∧ π₂(countFrom(p, n)) < 10)
~~~

**范围**　归纳保证每个有限阶段的数量，未把综合的概念限制在数的加法上。

### 0078

推论　[`groupingIndependent`](../../PhilosophyLean/KantCritiques.lean#L3261)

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

推论　[`coordinatedActs`](../../PhilosophyLean/KantCritiques.lean#L3301)

若每次判断与综合用同一机能，且综合时相应范畴已经适用，则认出某次判断的机能就能推出对应范畴在该次适用。

~~~text
∀(X : 𝒰) (judge, synth : X → Function) (applies : X → Category → Prop) . (∀(x : X) . judge(x) = synth(x)) ⟶ (∀(x : X) . applies(x, category(synth(x)))) ⟶ (∀(x : X) (f : Function) . judge(x) = f ⟶ applies(x, category(f)))
~~~

**范围**　第二项前提承担了由综合到范畴适用的过渡。证明只把它沿机能同一转移，未另证这项适用。

### 0080

概念与条件　[`tableCheck`](../../PhilosophyLean/KantCritiques.lean#L3285)

从任一判断机能查到所配范畴，再由范畴反查，回到该判断机能。任取范畴沿相反次序查表也回到原处。

~~~text
Mirrors(category, rowOf)
~~~

**范围**　核对两表十二项的编排。第 79 条所用的机能同一来自原文论证。

### 0081

校读　[`relationRows`](../../PhilosophyLean/KantCritiques.lean#L3293)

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

推论　[`rootTraced`](../../PhilosophyLean/KantCritiques.lean#L3322)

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

概念与条件　[`empiricalAcquisition`](../../PhilosophyLean/KantCritiques.lean#L3335)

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

概念与条件　[`pureConceptDeduction`](../../PhilosophyLean/KantCritiques.lean#L3344)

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

概念与条件　[`followingUnderRule`](../../PhilosophyLean/KantCritiques.lean#L3354)

若依规则有 A 必有随之而来的 B，则每个有 A 的情形都有 B，也就没有 A 出现而 B 不随出的情形。

~~~text
∀(W : 𝒰) (a, b : W → Prop) . Necessary(λ(w : W) . a(w) ⟶ b(w)) ⟶ (∀(w : W) . a(w) ⟶ b(w)) ∧ ¬(∃(w : W) . a(w) ∧ ¬b(w))
~~~

**范围**　把必然性展开到一切容许的情形。条件式只记遵循规则，原文还说结果由原因设定。

### 0086

推论　[`observedRegularity`](../../PhilosophyLean/KantCritiques.lean#L3363)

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

概念与条件　[`necessityTest`](../../PhilosophyLean/KantCritiques.lean#L3381)

若逐条途径都可从双重否定认定用到了某条件，则每条可用的经验途径都用到它，等价于找不到一条可用却绕过它的途径。

~~~text
∀(X, R : 𝒰) (experience : X → Prop) (available : X → R → Prop) (uses : R → Prop) . (∀(r : R) . ¬(¬uses(r)) ⟶ uses(r)) ⟶ (Indispensable(experience, available, uses) ↔ NoAlternative(experience, available, uses))
~~~

**范围**　若某次经验根本没有给出可用途径，两种检验在该处都会空过。还不能据此说真有这种经验或这种使用。

### 0088

推论　[`conditionInUse`](../../PhilosophyLean/KantCritiques.lean#L3390)

若每条可用的途径都用到所说条件，每次经验又确有可用途径，则每次经验都能找到用到这个条件的一条途径。

~~~text
∀(X, R : 𝒰) (experience : X → Prop) (available : X → R → Prop) (uses : R → Prop) . Indispensable(experience, available, uses) ⟶ (∀(x : X) . experience(x) ⟶ (∃(r : R) . available(x, r))) ⟶ (∀(x : X) . experience(x) ⟶ (∃(r : R) . available(x, r) ∧ uses(r)))
~~~

**范围**　另列存在前提，以便从不可或缺的条件取得实例。先验演绎所须证明的是不可或缺性。

### 0089

推论　[`categoryRequirement`](../../PhilosophyLean/KantCritiques.lean#L3401)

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

概念与条件　[`sourcesOfOneSynthesis`](../../PhilosophyLean/KantCritiques.lean#L3416)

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

推论　[`outsideExperience`](../../PhilosophyLean/KantCritiques.lean#L3427)

若一切有客观关系的概念都须有相应的可能直观，全无这种直观的概念就不具备所说的客观关系。

~~~text
∀(C, I : 𝒰) (objective : C → Prop) (possible : I → Prop) (corresponds : I → C → Prop) . (∀(c : C) . objective(c) ⟶ (∃(i : I) . possible(i) ∧ corresponds(i, c))) ⟶ (∀(c : C) . (∀(i : I) . possible(i) ⟶ ¬corresponds(i, c)) ⟶ ¬objective(c))
~~~

**范围**　这是否定性限制。哪几个纯知性概念正是可能经验所不可缺的，还要另证。

### 0092

推论　[`omittedCondition`](../../PhilosophyLean/KantCritiques.lean#L3439)

若一切可能直观都须满足某条件，而凡与所拟概念相应者都不满足它，便没有与这个概念相应的可能直观。

~~~text
∀(C, I : 𝒰) (corresponds : I → C → Prop) (possible, required : I → Prop) (c : C) . (∀(i : I) . possible(i) ⟶ required(i)) ⟶ (∀(i : I) . corresponds(i, c) ⟶ ¬required(i)) ⟶ ¬(∃(i : I) . possible(i) ∧ corresponds(i, c))
~~~

**范围**　第二个前提按排除满足该条件来读，比单纯没有提到条件更强。结论只检验这一充分条件，未判定精神自身是否可能。

## 把握、再生和在概念中的认出

[AA IV 77–80](<https://www.korpora.org/Kant/aa04/077.html>)

> Synthesis der Reproduction

想从一个中午到下一个中午的这段时间，先前的时间部分必须在继续往前时仍能重现。计数还要求认出眼前的单位正是自己先前陆续加上的那些单位。这样才把在先的和当前的合在同一次综合中。康德说，联结这项行动的统一意识有时十分微弱。

### 0093

推论　[`unityA`](../../PhilosophyLean/KantCritiques.lean#L337)

在给定的三重综合结构中，对每一个有限截止点，都有一个意识伴随从第零项到该处的各项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (a : Threefold(t)) (n : ℕ) . Unified(t, n)
~~~

**范围**　结构已给定当前项被把握、旧项可再生、再生者被认出并归于当前活动。见证按截止点选取。

## 逐一经过和收摄杂多

[AA IV 77](<https://www.korpora.org/Kant/aa04/077.html>)

> das Durchlaufen

康德说，若心灵在相继的印象中不区分时间，就不会把直观中的杂多表象为杂多。形成一个直观的统一，还要经过杂多并把它收摄起来。

### 0094

推论　[`apprehensionOrder`](../../PhilosophyLean/KantCritiques.lean#L3453)

若从零到 n 加一的记录时刻严格递增，首尾就分属不同时刻，不可能全挤在同一刻。

~~~text
∀(clock : ℕ → ℕ) (n : ℕ) . Traversed(clock, n + 1) ⟶ clock(0) ≠ clock(n + 1) ∧ ¬(∃(k : ℕ) . ∀(i : ℕ) . i ≤ n + 1 ⟶ clock(i) = k)
~~~

**范围**　把先后写成严格递增是假设，还没有推得纯粹空间和时间的杂多如何被综摄。

## 从红色想到沉重的朱砂

[AA IV 78](<https://www.korpora.org/Kant/aa04/078.html>)

> Würde der Zinnober

康德设想朱砂时红时黑、忽轻忽重。这样，一见红色便在心中唤回沉重的朱砂，经验的想象力连形成这种联想的机会都没有。下面的词和事物的例子也要求再生有所遵循的规则。

### 0095

推论　[`opportunityForReproduction`](../../PhilosophyLean/KantCritiques.lean#L3463)

若经验的想象力取得一种联想机会须以现象具有相应规律为条件，又假定朱砂例中缺少这项规律，那么从红色想到沉重朱砂的联想便没有形成的机会。

~~~text
∀(R : 𝒰) (association, regularity : R → Prop) (redCinnabar : R) . (∀(r : R) . association(r) ⟶ regularity(r)) ⟶ ¬regularity(redCinnabar) ⟶ ¬association(redCinnabar)
~~~

**范围**　判断所据的是康德设想的无规则情形。单次变色或重量变化本身不能证明缺少规律。

## 画线时仍能再生已画过的部分

[AA IV 78–79](<https://www.korpora.org/Kant/aa04/079.html>)

> die vorhergehende Theile der Zeit

画一条线、想一段时间或表象一个数，都须先后把握杂多。康德说，若在继续前进时总把先前的部分从思想中丢掉，便形成不了一个完整的表象。

### 0096

推论　[`lostPart`](../../PhilosophyLean/KantCritiques.lean#L3474)

若在第 n 项不能回取某个在先的 i，就不能在第 n 项回取此前所有项。

~~~text
∀(back : ℕ → ℕ → Prop) (i, n : ℕ) . i < n ⟶ ¬back(n, i) ⟶ ¬Recalled(back, n)
~~~

**范围**　以逐项都可回取为完整再生的条件。证明检验该条件，未把画线的活动分解为记住每一个点。

## 计数中认出先前加上的单位

[AA IV 79–80](<https://www.korpora.org/Kant/aa04/079.html>)

> die Einheiten

假如计数时忘了眼前的单位是自己陆续加上的，就认不出多是这样逐次产生的。康德把数的概念联系到对这种综合的统一的意识上。

### 0097

概念与条件　[`recognitionInCounting`](../../PhilosophyLean/KantCritiques.lean#L3483)

设已有三重综合的条件。若第 j 步再生了更早的第 i 项，这一项就在该步被认出，并由该步的综合意识伴随。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (a : Threefold(t)) (i, j : ℕ) . i < j ⟶ reproduces(a, j, i) ⟶ recognized(a, j, i) ∧ accompanies(t, act(a, j), i)
~~~

**范围**　指认先前所加的单位是结构中的明文要求。证明用到这个要求，不能只凭单位重新出现得出它。

## 依规则把三条直线合成三角形

[AA IV 80–81](<https://www.korpora.org/Kant/aa04/080.html>)

> Zusammensetzung von drei geraden Linien

康德说，我们思一个三角形为对象，是因为意识到三条直线怎样依一条规则合成，循这条规则随时能把这样的直观展示出来。规则的统一规定了杂多。这一统一的概念就是对象＝X 的表象，我们借三角形的那些谓词来思这个对象。

### 0098

概念与条件　[`triangleByRule`](../../PhilosophyLean/KantCritiques.lean#L3493)

若每次需要时都能依规则作图，依该规则作出的又都呈现三角形，则每次所构造的直观都符合这一规则并呈现三角形。

~~~text
∀(O, I : 𝒰) (occasion : O → Prop) (construct : O → I) (byRule, triangle : I → Prop) . (∀(o : O) . occasion(o) ⟶ byRule(construct(o))) ⟶ (∀(i : I) . byRule(i) ⟶ triangle(i)) ⟶ (∀(o : O) . occasion(o) ⟶ (∃(i : I) . i = construct(o) ∧ byRule(i) ∧ triangle(i)))
~~~

**范围**　用同一条合成三条直线的规则贯穿各次构造。规则可以反复执行是前提。

## 意识到综合活动的同一

[AA IV 81–82](<https://www.korpora.org/Kant/aa04/082.html>)

> Identität der Function

康德把纯粹的、原初的、不变的意识叫作先验统觉。能在一次经验中共存的表象都须依规律联结。要有这样的意识统一，心灵在认识杂多时就须能意识到自己把杂多联结在一项认识中所用的机能是同一的。

### 0099

推论　[`identityOfCombining`](../../PhilosophyLean/KantCritiques.lean#L3508)

若诸表象合属一次经验须有意识的统一，意识的统一又要求能够意识到联结机能的同一，那么合属一次经验就要求有这种意识的可能。

~~~text
∀(X : 𝒰) (oneExperience, unity, canRecognize : X → Prop) . (∀(x : X) . oneExperience(x) ⟶ unity(x)) ⟶ (∀(x : X) . unity(x) ⟶ canRecognize(x)) ⟶ (∀(x : X) . oneExperience(x) ⟶ canRecognize(x))
~~~

**范围**　按原文保留能够意识到的条件，未断言每次联结都有关于此机能的明晰意识。

### 0100

辅助引理　[`sameOwner`](../../PhilosophyLean/KantCritiques.lean#L3516)

设三重综合满足所列条件，每次行动都归于和最初行动相同的主体，且每项伴随行动的表象都归于该主体，则有一个主体伴随序列中的全部表象。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (a : Threefold(t)) (owner : S → S) . (∀(i : ℕ) . owner(act(a, i)) = owner(act(a, 0))) ⟶ (∀(s : S) (i : ℕ) . accompanies(t, s, i) ⟶ accompanies(t, owner(s), i)) ⟶ Together(t)
~~~

**范围**　这是从若干行动过渡到共同归属的一种充分条件。规定归属的是所给函数。意识到机能的同一还须另作说明。

## 联想可能的客观根据

[AA IV 84–86](<https://www.korpora.org/Kant/aa04/085.html>)

> Affinität des Mannigfaltigen

康德把使杂多的联想成为可能的根据，就它在对象方面而言，称作亲和性。可能的现象都作为表象属于可能的自我意识整体。它们能收入同一意识的条件也就限制这些表象的联结。康德经由规则和法则来说明这种贯通的联系。

### 0101

推论　[`affinityOfAppearances`](../../PhilosophyLean/KantCritiques.lean#L3533)

若可能的现象杂多都能统一于同一自我意识中，而这种统一要求依规律联结，则可能的现象杂多都受相应规律制约。

~~~text
∀(X : 𝒰) (appearance, canUnite, underLaws : X → Prop) . (∀(x : X) . appearance(x) ⟶ canUnite(x)) ⟶ (∀(x : X) . canUnite(x) ⟶ underLaws(x)) ⟶ (∀(x : X) . appearance(x) ⟶ underLaws(x))
~~~

**范围**　变量取现象的杂多。由统一到依规律联结的要求作前提，证明只连起这两步。

### 0102

辅助引理　[`affinityByRule`](../../PhilosophyLean/KantCritiques.lean#L3540)

若线索相同的场合在所考察的结果上一致，就有只依线索判明结果的规则。

~~~text
∀(X, K : 𝒰) (cue : X → K) (outcome : X → Prop) . (∀(i, j : X) . cue(i) = cue(j) ⟶ outcome(i) ⟶ outcome(j)) ⟶ AffinityTest(cue, outcome)
~~~

**范围**　把结果压缩成一个命题是否成立，另给同一线索下结果一致这一前提。这是把规则落实为判准的特殊情形。

## 表象与作为能力的统觉

[AA IV 87](<https://www.korpora.org/Kant/aa04/087.html>)

> zu einem Bewußtsein gehören

康德说，表象之所以在我之中表象什么，在于它们同别的表象属于一个意识，至少必须能在其中联结。附注说明「我」的表象清晰还是朦胧，在这里无关紧要。认识的逻辑形式之所以可能，所依的是同作为能力的统觉的关系。

### 0103

推论　[`commonApperception`](../../PhilosophyLean/KantCritiques.lean#L3548) · [C01](../../READINGS.md#c01)

每个表象都能进入某个经验意识，所有这些意识同归一个主体。若任何主体都能经由属于它的经验意识把其中的表象归于自己，就有一个主体能把所有表象归于自己。

~~~text
∀(R, E, S : 𝒰) (canEnter : R → E → Prop) (belongs : E → S → Prop) (canOwn : S → R → Prop) . (∀(r : R) . ∃(e : E) . canEnter(r, e)) ⟶ (∃(s : S) . ∀(e : E) . belongs(e, s)) ⟶ (∀(r : R) (e : E) (s : S) . canEnter(r, e) ⟶ belongs(e, s) ⟶ canOwn(s, r)) ⟶ (∃(s : S) . ∀(r : R) . canOwn(s, r))
~~~

**范围**　共同主体由第二项前提给定。第三项传递条件对任意主体成立。结论只要求能够归属。

### 0104

推论　[`capacityForConnection`](../../PhilosophyLean/KantCritiques.lean#L3561)

若认识的可能要求各表象能够联结，能够联结又要求表象同作为能力的统觉有关，那么认识的可能以这种关系为条件。

~~~text
∀(X : 𝒰) (cognitionPossible, canConnect, relatesToApperception : X → Prop) . (∀(x : X) . cognitionPossible(x) ⟶ canConnect(x)) ⟶ (∀(x : X) . canConnect(x) ⟶ relatesToApperception(x)) ⟶ (∀(x : X) . cognitionPossible(x) ⟶ relatesToApperception(x))
~~~

**范围**　康德注中没有要求「我」的表象现实地、明晰地出现，故公式保留能力和可能性的限定。

## 一种表象同特定的另一种表象相联

[AA IV 88–91](<https://www.korpora.org/Kant/aa04/090.html>)

> die Association der Vorstellungen

要把直观的杂多放到一幅图像里，已经需要想象力的综合。再生也须有规则，才能使一种表象联结这一种而非任意别种表象。康德称这个主观的经验根据为联想，并追溯联想在对象方面的根据。他进而把感性和知性的联系系于想象力的先验功能。

### 0105

概念与条件　[`selectiveReproduction`](../../PhilosophyLean/KantCritiques.lean#L3570)

若按规则 x 能引出 y，又有某项不能由 x 引出，就不会任一项都能引出任一项，并且有一项不同于 y 而不能由 x 引出。

~~~text
∀(X : 𝒰) (next : X → X → Prop) (x, y : X) . next(x, y) ⟶ (∃(z : X) . ¬next(x, z)) ⟶ ¬(∀(a, b : X) . next(a, b)) ∧ (∃(z : X) . y ≠ z ∧ ¬next(x, z))
~~~

**范围**　这里以规则有所选择来读原句，未规定它只能准许一个后继。

### 0106

推论　[`affinityChain`](../../PhilosophyLean/KantCritiques.lean#L3579)

若经验须有依法则的再生，这种再生须有联想，联想须有亲和性，亲和性须有生产性综合，那么经验须有生产性综合，缺少这种综合也就不能有经验。

~~~text
∀(experience, recall, association, affinity, productive : Prop) . (experience ⟶ recall) ⟶ (recall ⟶ association) ⟶ (association ⟶ affinity) ⟶ (affinity ⟶ productive) ⟶ (experience ⟶ productive) ∧ (¬productive ⟶ ¬experience)
~~~

**范围**　想象力的再生性综合依赖经验条件。在想象力的综合中，只有生产性综合才能先天地进行（A118，AA IV 88）。这里依次列出各项依赖，未从名称的定义取得这些条件。

## 纯知性的法则和特殊经验法则

[AA IV 92–93](<https://www.korpora.org/Kant/aa04/093.html>)

> Gesetzgebung für die Natur

康德把自然说明为现象的杂多依规则而有的综合统一。知性为自然立法，在于这种统一须有先天法则。我们从经验学到许多法则，它们都是纯知性法则的特殊规定。要认识特殊法则，仍须有相应的经验。

### 0107

推论　[`particularEmpiricalLaw`](../../PhilosophyLean/KantCritiques.lean#L3591)

若每条经验法则都是某一纯知性法则的特殊规定，且作为特殊规定就符合纯知性的规范，则各经验法则都符合这一规范。

~~~text
∀(L : 𝒰) (empirical, pureLaw, conforms : L → Prop) (specifies : L → L → Prop) . (∀(e : L) . empirical(e) ⟶ (∃(p : L) . pureLaw(p) ∧ specifies(e, p))) ⟶ (∀(e, p : L) . pureLaw(p) ⟶ specifies(e, p) ⟶ conforms(e)) ⟶ (∀(e : L) . empirical(e) ⟶ conforms(e))
~~~

**范围**　经验法则对纯知性法则的依赖是康德明说的前提。没有从规范推出任何特殊法则的内容。

## 演绎末尾对概念来源的考察

[AA IV 94–95](<https://www.korpora.org/Kant/aa04/094.html>)

> Nehmen wir sie vom Object

若认识所及是事物自身，康德说，取自对象的概念便只是经验的。从我们自身取得的概念，凭在我们之内的表象又不能规定异于这些表象的对象有何性状。转到现象，康德便可依照把这些表象联在一个意识中的条件，说明概念与对象的先天关系。

### 0108

推论　[`soleGround`](../../PhilosophyLean/KantCritiques.lean#L3602)

设对象按自在之物或按现象来考虑。若按自在之物考虑，概念须取自对象或取自主体。在这一考察下，取自对象就不独立于经验。若按自在之物考虑而概念取自主体，则仅凭主体所出的概念不能规定对象的性状。在这些假定下，兼有经验独立性与对象效力时就须按现象考虑。

~~~text
∀(inItself, external, internal, appearance, independent, valid : Prop) . inItself ∨ appearance ⟶ (inItself ⟶ external ∨ internal) ⟶ (inItself ⟶ external ⟶ ¬independent) ⟶ (inItself ⟶ internal ⟶ ¬valid) ⟶ independent ⟶ valid ⟶ appearance
~~~

**范围**　两次列尽可能和两项排除都是前提。这里的效力指足以规定对象的性状。康德在 AA IV 94 第 12 至 16 行否定只凭主体的表象就有这种根据。现象如何在同一意识中获得必然统一，还需要正面演绎。

## 「我思」能够伴随我的一切表象

[AA III 108–110](<https://www.korpora.org/Kant/aa03/108.html>)

> Ich denke

再版第十六节说，伴随不同表象的经验意识本身是分散的。要在表象中意识到主体的同一，我须把一项表象加到另一项上，并意识到它们的综合。只有因为我能在一个意识里联结这些表象，我才能表象这个意识在它们之中的同一。

### 0109

推论　[`consciousOfSynthesis`](../../PhilosophyLean/KantCritiques.lean#L348)

若在杂多表象中意识到自己的同一要求意识到表象的综合，意识到这一综合又要求能把它们联在同一意识里，则在诸表象中意识到自己的同一须有这种联结能力。

~~~text
∀(M : 𝒰) (identity, consciousSynthesis, canCombine : M → Prop) . (∀(m : M) . identity(m) ⟶ consciousSynthesis(m)) ⟶ (∀(m : M) . consciousSynthesis(m) ⟶ canCombine(m)) ⟶ (∀(m : M) . identity(m) ⟶ canCombine(m))
~~~

**范围**　主词是在这些表象中意识到自己的同一。结论保留「能够联结」。

## 一个直观中杂多的统一

[AA III 109–115](<https://www.korpora.org/Kant/aa03/115.html>)

> Einheit der Anschauung

把感性直观中的杂多归入一个意识，要求原初综合统觉的统一。康德在第二十节回指第十七节，说直观的统一只有由此才可能。按这一段重读第十六节时，先要保留「能在一个意识里联结」的条件。

### 0110

推论　[`unityB`](../../PhilosophyLean/KantCritiques.lean#L360)

给定表象流和所列统觉条件，每个有限前段都有一个共同意识伴随其中各项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (b : Apperception(t)) (n : ℕ) . Unified(t, n)
~~~

**范围**　结构规定具备感性形式的各项合成一个直观，又规定这一直观的统一要求一个共同意识。同属一个直观是另给的条件。有限前段只给出共同伴随的一种实现。

## 第二十节由判断的机能说到范畴

[AA III 115](<https://www.korpora.org/Kant/aa03/115.html>)

> Functionen zu urtheilen

把直观的杂多归到一个统觉之下的知性活动就是判断的逻辑机能。就这些机能规定给定直观的杂多而言，它们就是范畴。下面再加入关于事件的条件，以检验这种对应在事件判断中的用法。

### 0111

推论　[`categoryOfEvent`](../../PhilosophyLean/KantCritiques.lean#L376)

在给定知性结构中，若表象已统一且所考察的是事件，则因果范畴适用。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (n : ℕ) . Experience(t, u, n) ⟶ applies(u, causality, n)
~~~

**范围**　证明先由事件与统一取到假言判断机能，再用同一机能得到结论。将事件判断指定给假言机能是结构中的假定。第二十节所论是范畴一般。

## 一般逻辑考察思维的形式

[AA III 130, IV 95](<https://www.korpora.org/Kant/aa03/130.html>)

> rein oder empirisch

一般逻辑撇开认识的一切内容，无论这项认识是纯粹的还是经验的。因而只就推论的形式而言，理性也有可收入一般逻辑分析部分的准则。

### 0112

概念与条件　[`formOfInference`](../../PhilosophyLean/KantCritiques.lean#L4544)

若一项推论合于准则与否完全由它的形式决定，那么两项推论形式相同，就同样合于准则或同样不合。

~~~text
∀(J, F : 𝒰) (form : J → F) (canon : F → Prop) (licensed : J → Prop) . (∀(j : J) . licensed(j) ↔ canon(form(j))) ⟶ (∀(a, b : J) . form(a) = form(b) ⟶ (licensed(a) ↔ licensed(b)))
~~~

**范围**　准则只涉及推理形式。结论没有判定所用前提的真假。

## 判断一事能否归到规则之下

[AA IV 96–97](<https://www.korpora.org/Kant/aa04/096.html>)

> aufs neue eine Unterweisung

一般逻辑若教人辨认一个具体情形是否合于规则，所给的指示又是一条规则。应用这条指示又要作出判断。康德由此说明，学校能把规则传授给学生，学生仍须自己具备正确使用它们的能力。

### 0113

推论　[`ruleRegress`](../../PhilosophyLean/KantCritiques.lean#L4560)

若关于一个具体情形的指示能按这里的构造有限完成，便有一项辨认可由学习者自己作出。

~~~text
∀(Case : 𝒰) (discerns : Case → Prop) (needs : Case → Case → Prop) (x : Case) . Instruction(discerns, needs, x) ⟶ (∃(y : Case) . discerns(y))
~~~

**范围**　把指示的过程写成归纳定义，每一步或已能辨认，或还须下一项辨认。有限性来自这个定义。

### 0114

推论　[`furtherInstruction`](../../PhilosophyLean/KantCritiques.lean#L4570)

若学习者全无自行辨认的能力，任给一项待判断的情形，也无法靠这样一串有限的指示完成辨认。

~~~text
∀(Case : 𝒰) (discerns : Case → Prop) (needs : Case → Case → Prop) . (∀(y : Case) . ¬discerns(y)) ⟶ (∀(x : Case) . ¬Instruction(discerns, needs, x))
~~~

**范围**　这里只处理再给一条应用规则的做法。康德接着谈例子和实际事务中的练习。

## 医生、法官和政治家的实际判断

[AA IV 97](<https://www.korpora.org/Kant/aa04/097.html>)

> durch Beispiele und wirkliche Geschäfte

即使熟知规则，足以给人讲授，也可能在应用中出错。康德分别提到自然判断力欠缺和实际练习不够。他说例子能磨炼判断力，还提醒读者，例子很少恰好满足规则的条件。

### 0115

推论　[`faultInApplication`](../../PhilosophyLean/KantCritiques.lean#L4579)

若在康德所说的情形中，能讲授规则的当事人在应用上出了错，那么在该情形中，能讲授规则不足以保证正确应用。

~~~text
∀(A : 𝒰) (canTeach, appliesCorrectly : A → Prop) (a : A) . canTeach(a) ⟶ ¬appliesCorrectly(a) ⟶ ¬(∀(x : A) . canTeach(x) ⟶ appliesCorrectly(x))
~~~

**范围**　把这一可能情形列作前提。证明没有断定实际出错的频率或原因。

## 先验逻辑指明对象得以给予的条件

[AA IV 98](<https://www.korpora.org/Kant/aa04/098.html>)

> hinreichenden Kennzeichen

先验哲学要同时指出，在什么条件下才能给出与纯粹知性概念相合的对象。说明这种条件的一般标志必须充分。第一章先考察纯粹知性概念得以使用的感性条件。

### 0116

推论　[`sufficientMarks`](../../PhilosophyLean/KantCritiques.lean#L4587)

若具备标志足以确定所列条件已满足，而这些条件足以容许相应的对象被给予，那么具备标志就足以作出这一可能性判断。

~~~text
∀(X : 𝒰) (marked, meetsConditions, admissible : X → Prop) . (∀(x : X) . marked(x) ⟶ meetsConditions(x)) ⟶ (∀(x : X) . meetsConditions(x) ⟶ admissible(x)) ⟶ (∀(x : X) . marked(x) ⟶ admissible(x))
~~~

**范围**　把所列条件视为充分条件已经写进前提。可能给予的对象还未因此实际给出。

## 盘子概念中所想的圆形

[AA IV 99](<https://www.korpora.org/Kant/aa04/099.html>)

> die Rundung

盘子的经验概念里所想的圆形，可以在圆的纯几何概念中直观。康德接着指出，即使在感性直观中也找不到因果性这样的纯粹知性概念。

### 0117

例证　[`roundnessOfPlate`](../../PhilosophyLean/KantCritiques.lean#L4599)

若盘子概念中想到圆形，而在圆的几何概念中可以直观到圆形，那么两者有一项共同规定。

~~~text
∀(M : 𝒰) (thoughtOfPlate, intuitedInCircle : M → Prop) (roundness : M) . thoughtOfPlate(roundness) ⟶ intuitedInCircle(roundness) ⟶ Shares(thoughtOfPlate, intuitedInCircle)
~~~

**范围**　共同规定由原例中的圆形给出。这一例说明此处所说的同质性。

## 先验的时间规定

[AA IV 99–100](<https://www.korpora.org/Kant/aa04/099.html>)

> eine transscendentale Zeitbestimmung

先验的时间规定具有普遍性并根据一条先天规则，因而与范畴同质。时间又包含在每一个关于杂多的经验表象中，因而这种时间规定也与现象同质。康德把这一中介称为纯粹知性概念的图型。

### 0118

推论　[`timeDetermination`](../../PhilosophyLean/KantCritiques.lean#L4612)

设时间规定的普遍性及先天规则使它与范畴相合，经验表象含有时间使它与现象相合。具备这三项条件时，便有一项中介。

~~~text
∀(M, X : 𝒰) (expresses : Category → M → Prop) (exhibited : M → X → Prop) (c : Category) (m : M) (x : X) (universal, ruled, inTime : Prop) . (universal ⟶ ruled ⟶ expresses(c, m)) ⟶ (inTime ⟶ exhibited(m, x)) ⟶ universal ⟶ ruled ⟶ inTime ⟶ Mediated(expresses, exhibited, c, x)
~~~

**范围**　两个相合关系各自的根据写在前提里。证明取同一项时间规定作见证。

## 经验表象中的时间

[AA IV 99](<https://www.korpora.org/Kant/aa04/099.html>)

> in jeder empirischen Vorstellung

康德在这里用到感性论所讲的时间的范围。时间是内感官杂多的形式条件，因而也是一切表象联结的形式条件。下条保留感性论对外在表象的限定。

### 0119

推论　[`temporalReach`](../../PhilosophyLean/KantCritiques.lean#L4621)

对一切时间性表象成立的条件，可移到一切被给予的表象上。对一切空间性表象成立的条件，可移到一切被给予的外表象上。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) . Transfers(temporal(s), given(s)) ∧ Transfers(spatial(s), λ(x : R) . given(s, x) ∧ outer(s, x))
~~~

**范围**　两次转移都用感性结构给出的包含关系。外表象作为心灵状态也在内感官中，因而同样受时间制约。

### 0120

推论　[`empiricalTime`](../../PhilosophyLean/KantCritiques.lean#L4631)

在给定的感性结构中，任取一个已给予的表象，它都具有时间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (x : R) . given(s, x) ⟶ temporal(s, x)
~~~

**范围**　从感性形式的规定中取出图型论在这里用到的一项。

## 五个点和按概念给出形象的程序

[AA IV 100–101](<https://www.korpora.org/Kant/aa04/100.html>)

> fünf Punkte hinter einander

把五个点依次排好，眼前就有了五这个数的形象。想一个数一般时，所想的是按概念把一个多呈现在形象里的方法。康德用一千说明，即使很难一眼看遍所画的点，也能想到这套程序。

### 0121

推论　[`imageAndMethod`](../../PhilosophyLean/KantCritiques.lean#L4641)

按这一方法生成的点列，对每个数都有和从零起算的计数器相同的总量。给定任何一列有限的点，总有一个数的点列与它不等长。

~~~text
∀(image : List(𝟙)) . (∀(n : ℕ) . len(dots(n)) = amount(countFrom(⟨0, 0⟩, n))) ∧ (∃(n : ℕ) . len(dots(n)) ≠ len(image))
~~~

**范围**　用点列长度表示数，用计数器核对。十进制的进位是这里选用的计数法。

## 三角形的图型

[AA IV 101](<https://www.korpora.org/Kant/aa04/101.html>)

> Dem Begriffe von einem Triangel

三角形概念适用于直角三角形和斜角三角形等。一幅确定的图只能落在这个范围的一部分。三角形的图型规定想象力在空间中综合纯粹形状的规则。康德随后以狗为例，说明经验概念与图型的关系。

### 0122

推论　[`exemplarLimit`](../../PhilosophyLean/KantCritiques.lean#L4654)

若同类中有的对象具某特征而有的没有，就没有一件同类样本能在这一特征上与全类的每一件都一致。

~~~text
∀(X : 𝒰) (kind, facet : X → Prop) . (∃(a, b : X) . kind(a) ∧ kind(b) ∧ facet(a) ∧ ¬facet(b)) ⟶ ¬(∃(image : X) . kind(image) ∧ (∀(x : X) . kind(x) ⟶ (facet(x) ↔ facet(image))))
~~~

**范围**　在三角形例中考察有无直角。证明只比较图在这一点上的确定性与概念的适用范围。

## 相继加上同质的单位

[AA IV 102](<https://www.korpora.org/Kant/aa04/102.html>)

> die successive Addition von Einem zu Einem

数把相继加上同质单位的活动合在一起。康德称数为量的纯粹图型，又把这一综合同把握直观时产生时间联系起来。以下用逐次加一表示其中可计数的部分。

### 0123

校读　[`successiveUnits`](../../PhilosophyLean/KantCritiques.lean#L4663)

在 n 步之内取任一处 i，先加 i 个单位，接着加余下的 n−i 个，所得计数与从头依次加 n 个相同。

~~~text
∀(n, i : ℕ) . i ≤ n ⟶ countFrom(countFrom(⟨0, 0⟩, i), n ∸ i) = countFrom(⟨0, 0⟩, n)
~~~

**范围**　用同一逐次加一的运算核对计数。这里没有推导把握直观时产生时间的论述。

**相关校读证明**　[KrV.countDots](../companion/KrV.md#s9)

### 0124

推论　[`equalParts`](../../PhilosophyLean/KantCritiques.lean#L4670)

将大小相同的单位相加 n 次，和等于 n 乘每个单位的大小。

~~~text
∀(unitSize, n : ℕ) . SumOfParts(λ(x : ℕ) . unitSize, n) = n · unitSize
~~~

**范围**　选自然数表示单位大小。这一计算保留了单位的同质性和添加的次序。

## 感觉充实同一时间的程度

[AA IV 102](<https://www.korpora.org/Kant/aa04/102.html>)

> dieselbe Zeit

感觉能够较多或较少地充实同一时间，直至消失。康德把实在性的图型说成这种充实在时间中连续而均匀的产生，写到从一个给定的度降到感觉消失，也写到从否定逐渐上升。

### 0125

推论　[`degreeSteps`](../../PhilosophyLean/KantCritiques.lean#L4682)

若每个高于零的度和零之间都有一个中间度，就可以从任一正度起往下取任意指定的有限步，末项仍高于零。

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ (∀(n : ℕ) (d : D) . below(zero, d) ⟶ Descent(below, zero, d, n))
~~~

**范围**　在程度的解释中，below 读作严格低于。推导用到逐次取得较小正度的条件，无须调用传递性和不自反性。有限步结论只记录连续过渡所含的一项要求，未给出均匀变化的速率。

## 实体的持存与因果性的相继

[AA IV 102–103](<https://www.korpora.org/Kant/aa04/103.html>)

> in so fern sie einer Regel unterworfen ist

实体的图型是实在者在时间中的持存。谈到原因及因果性的图型，康德说每当那实在者被设定，总有别的东西随之而来。这里的相继服从一条规则。

### 0126

推论　[`regularSuccession`](../../PhilosophyLean/KantCritiques.lean#L4695)

若每次设定原因都有相应的结果在后出现，而某时以后没有这样的结果，那么该时没有设定这一原因。

~~~text
∀(T : 𝒰) (later : T → T → Prop) (cause, effect : T → Prop) . (∀(t : T) . cause(t) ⟶ (∃(u : T) . later(t, u) ∧ effect(u))) ⟶ (∀(t : T) . ¬(∃(u : T) . later(t, u) ∧ effect(u)) ⟶ ¬cause(t))
~~~

**范围**　用给定的相继规则推出一项后果。前提没有指定时间间隔。

## 共同体中诸规定同时并存

[AA IV 103](<https://www.korpora.org/Kant/aa04/103.html>)

> das Zugleichsein der Bestimmungen

康德在这里用共同体指实体就其偶性而言的交互因果作用。其图型是一个实体的规定同另一个实体的规定按普遍规则同时存在。

### 0127

推论　[`communityAtATime`](../../PhilosophyLean/KantCritiques.lean#L4704)

若按给定规则发生联系时两个实体的相应规定须同时存在，又给定一次这样的联系，就有一个时刻两项规定都存在。

~~~text
∀(T : 𝒰) (left, right, related : T → Prop) . (∀(t : T) . related(t) ⟶ left(t) ∧ right(t)) ⟶ (∃(t : T) . related(t)) ⟶ (∃(t : T) . left(t) ∧ right(t))
~~~

**范围**　规则与实例均由前提给出。结论只取出图型中同时存在的规定。

## 在某时、在确定的时间和在一切时间

[AA IV 103](<https://www.korpora.org/Kant/aa04/103.html>)

> das Dasein eines Gegenstandes zu aller Zeit

可能性的图型要求不同表象的综合与一般时间条件相合。现实性的图型是存在于一个确定的时间，必然性的图型是对象存在于一切时间。

### 0128

推论　[`modalTimes`](../../PhilosophyLean/KantCritiques.lean#L4714)

若存在总符合时间条件，则在一切时间存在可推出在指定时刻存在，后者又可推出至少有一个相合的时刻。

~~~text
∀(T : 𝒰) (compatible, existsAt : T → Prop) (t : T) . (∀(s : T) . existsAt(s) ⟶ compatible(s)) ⟶ ((∀(s : T) . existsAt(s)) ⟶ existsAt(t)) ∧ (existsAt(t) ⟶ (∃(s : T) . compatible(s)))
~~~

**范围**　前提把在确定时刻存在和符合时间条件联系起来。量词只遍历时间。

### 0129

例证　[`opposedDeterminations`](../../PhilosophyLean/KantCritiques.lean#L4722)

若同一事物的相反规定不能同时成立，而它在两个给定时刻分别有这两项规定，那么这两个时刻有别。

~~~text
∀(T : 𝒰) (p, opposite : T → Prop) . (∀(t : T) . p(t) ⟶ ¬opposite(t)) ⟶ (∀(a, b : T) . p(a) ⟶ opposite(b) ⟶ a ≠ b)
~~~

**范围**　沿用康德讲可能性时的例子。时间有别尚未确定哪一项在先。

## 时间系列、时间内容、时间秩序与时间总括

[AA IV 103](<https://www.korpora.org/Kant/aa04/103.html>)

> die Zeitreihe, den Zeitinhalt, die Zeitordnung

量的图型涉及在相继把握中产生时间，质的图型涉及感觉与时间表象的综合。关系的图型按时间规定的规则把知觉彼此联系起来。模态的图型涉及对象是否属于时间以及怎样属于时间。

### 0130

校读　[`seriesAndContent`](../../PhilosophyLean/KantCritiques.lean#L4744)

按表中定义，单一、多数、全体属时间系列，实在、否定、限制属时间内容。

~~~text
aspect(unity) = series ∧ aspect(plurality) = series ∧ aspect(totality) = series ∧ aspect(reality) = content ∧ aspect(negation) = content ∧ aspect(limitation) = content
~~~

**范围**　按同一组的图型核对各项归属。证明展开的是对原表的编码。

### 0131

校读　[`orderAndScope`](../../PhilosophyLean/KantCritiques.lean#L4753)

按表中定义，实体、因果性、共同体属时间秩序，可能性、现实性、必然性属时间总括。

~~~text
aspect(substance) = order ∧ aspect(causality) = order ∧ aspect(community) = order ∧ aspect(possibility) = scope ∧ aspect(existence) = scope ∧ aspect(necessity) = scope
~~~

**范围**　这里只核对三项关系范畴和三项模态范畴各自的归组。

## 图型使范畴获得对对象的关系

[AA IV 103–104](<https://www.korpora.org/Kant/aa04/104.html>)

> die Kategorien allererst realisiren

先验想象力的综合把内感官中的杂多归于统一，由此间接联系到统觉的统一。康德说，图型使范畴取得对对象的关系和意义，同时把使用限于感性的条件。

### 0132

推论　[`useThroughSchema`](../../PhilosophyLean/KantCritiques.lean#L4761)

设每次经验都有可用的途径，对每条可用途径，都有一个中项既表出该范畴，又在这条途径中展示出来，而且有这样的联结就足以使范畴有效。由此可得该范畴对每次经验都有效。

~~~text
∀(X, M, R : 𝒰) (experience : X → Prop) (available : X → R → Prop) (expresses : Category → M → Prop) (exhibited : M → R → Prop) (valid : Category → X → Prop) (c : Category) . (∀(x : X) . experience(x) ⟶ (∃(r : R) . available(x, r))) ⟶ Indispensable(experience, available, Mediated(expresses, exhibited, c)) ⟶ (∀(x : X) (r : R) (m : M) . available(x, r) ⟶ expresses(c, m) ⟶ exhibited(m, r) ⟶ valid(c, x)) ⟶ (∀(x : X) . experience(x) ⟶ valid(c, x))
~~~

**范围**　中介的必要性与足以保证有效的条件都在前提中。证明依次取出一条途径和一个中介。

## 略去持存规定后实体概念的逻辑意义

[AA IV 104](<https://www.korpora.org/Kant/aa04/104.html>)

> als Subject

把实体的感性规定即持存略去，剩下的是可以作主词且自身不作其他事物谓词的某物。这个表象没有告诉我们，能充当这样一个第一主词的事物有哪些规定。

### 0133

概念与条件　[`logicalSubject`](../../PhilosophyLean/KantCritiques.lean#L4775)

若按略去持存后所余的意义，实体须能作主词且不作他物的谓词，那么作他物谓词者不满足这项要求。

~~~text
∀(X : 𝒰) (substance, subject, predicateOfAnother : X → Prop) . (∀(x : X) . substance(x) ⟶ subject(x) ∧ ¬predicateOfAnother(x)) ⟶ (∀(x : X) . predicateOfAnother(x) ⟶ ¬substance(x))
~~~

**范围**　式中只使用实体的逻辑规定，没有从主词位置推出对象的时间规定。

## 先天原理的证明与原理体系的范围

[AA IV 105–106](<https://www.korpora.org/Kant/aa04/105.html>)

> aus den subjectiven Quellen der Möglichkeit

先天原理本身不奠基于更高、更普遍的认识。其中一条原理若已是关于某种对象的一切认识的根据，就不能再从这类对象的认识出发证明它。康德仍要求从关于对象的认识何以可能的主观根源取得证明。本章只列与范畴相关的原理。数学原理取自直观，这里要说明这种先天综合认识的可能性。

### 0134

推论　[`groundsForCognition`](../../PhilosophyLean/KantCritiques.lean#L4784)

若每一可认识的对象都有一个满足所需条件的认识根源，且由这个根源具备该条件就能对相应对象确立原理，则原理适用于每一可认识的对象。

~~~text
∀(X, S : 𝒰) (cognizable : X → Prop) (source : X → S → Prop) (required : S → Prop) (principle : X → Prop) . (∀(x : X) . cognizable(x) ⟶ (∃(s : S) . source(x, s) ∧ required(s))) ⟶ (∀(x : X) (s : S) . source(x, s) ⟶ required(s) ⟶ principle(x)) ⟶ (∀(x : X) . cognizable(x) ⟶ principle(x))
~~~

**范围**　这里写出从认识的主观根源证明原理时所需的联系。所需条件的内容及其何以足够，须在各原理的证明中说明。

## 矛盾律在分析判断中的使用

[AA IV 106–108](<https://www.korpora.org/Kant/aa04/107.html>)

> hinreichende Principium aller analytischen Erkenntniß

矛盾律排除自相矛盾的判断。对于分析判断，康德说还可以据此充分认识它的真。主词概念中已想到的规定须予肯定，与这种规定相反的须予否定。这里把主词概念的规定分作肯定和否定的标志。

### 0135

概念与条件　[`bothAnalyticUses`](../../PhilosophyLean/KantCritiques.lean#L4797)

一个描述若符合主词概念的全部肯定和否定标志，就没有标志兼属两列。描述肯定每个肯定标志，排除每个否定标志。

~~~text
∀(M : 𝒰) (yes, no, d : M → Prop) . Accord(yes, no, d) ⟶ (∀(m : M) . yes(m) ⟶ ¬no(m)) ∧ (∀(m : M) . yes(m) ⟶ d(m)) ∧ (∀(m : M) . no(m) ⟶ ¬d(m))
~~~

**范围**　把与概念相合写作对标志的逐项要求。前提已给出一个合规的描述。

### 0136

推论　[`excludedByTheConcept`](../../PhilosophyLean/KantCritiques.lean#L4806)

若主词概念的肯定和否定标志没有重合，则 m 是肯定标志，恰好当没有合规描述否定 m。m 是否定标志，恰好当没有合规描述肯定 m。

~~~text
∀(M : 𝒰) (yes, no : M → Prop) (m : M) . (∀(a : M) . yes(a) ⟶ ¬no(a)) ⟶ (yes(m) ↔ ¬(∃(d : M → Prop) . Accord(yes, no, d) ∧ ¬d(m))) ∧ (no(m) ↔ ¬(∃(d : M → Prop) . Accord(yes, no, d) ∧ d(m)))
~~~

**范围**　反向推论是对此标志模型的补证。描述可取满足已列条件的任何谓词，证明用到这个取值范围以及经典归谬。

## 「无学问的人」作为主词概念

[AA IV 107–108](<https://www.korpora.org/Kant/aa04/108.html>)

> kein ungelehrter Mensch ist gelehrt

若先就某个人说他没有学问，再否定他有学问，就须限定在同一时间，因为他后来可以有学问。若「没有学问」本已构成主词概念的一个标志，否定判断可由矛盾律直接得到。康德据此删去矛盾律公式中另加的「同时」。

### 0137

概念与条件　[`predicateAndTime`](../../PhilosophyLean/KantCritiques.lean#L4830)

同一人在 s 时无学问，在 t 时有学问，则 s 和 t 必相异。任一时刻固定了「有学问」这一谓词的解释后，都不可能有一个「无学问的人」又有学问。

~~~text
∀(X, T : 𝒰) (man : X → Prop) (learned : X → T → Prop) . (∀(x : X) (s, t : T) . man(x) ⟶ ¬learned(x, s) ⟶ learned(x, t) ⟶ s ≠ t) ∧ (∀(t : T) . ¬(∃(x : X) . (man(x) ∧ ¬learned(x, t)) ∧ learned(x, t)))
~~~

**范围**　前一项对两次述谓的时刻作出判断。后一项把否定标志放在主词中，对任一给定解释都直接排除矛盾，无须对矛盾律另加时间条件。

## 综合判断和可能经验的对象

[AA IV 108–111](<https://www.korpora.org/Kant/aa04/110.html>)

> Bedingungen der Möglichkeit der Erfahrung überhaupt

综合判断越出所给概念。康德在内感官及其先天形式时间中说明表象的联结，把表象的综合归于想象力，把判断所需的综合统一归于统觉的统一。他将这些条件关联到可能的经验认识，说明经验之可能性的条件何以也约束经验的对象。

### 0138

概念与条件　[`experienceToObject`](../../PhilosophyLean/KantCritiques.lean#L4845)

每次可能经验所呈现的每个对象都满足某条件，等价于凡能在某次可能经验中呈现的对象都满足该条件。

~~~text
∀(E, X : 𝒰) (possible : E → Prop) (shows : E → X → Prop) (condition : X → Prop) . (∀(e : E) . possible(e) ⟶ (∀(x : X) . shows(e, x) ⟶ condition(x))) ↔ (∀(x : X) . Presented(possible, shows, x) ⟶ condition(x))
~~~

**范围**　这是全称条件和存在见证间的换写。原句中何以受这些条件约束的论证，仍需另给。

### 0139

推论　[`synthesisOfAnObject`](../../PhilosophyLean/KantCritiques.lean#L4854)

若可能经验都具有时间形式、想象力的综合和统觉的统一，则每一经验对象都在某次可能经验中呈现，这次经验同时满足上述三项条件。

~~~text
∀(E, X : 𝒰) (possible, temporal, synthesis, unity : E → Prop) (shows : E → X → Prop) . (∀(e : E) . possible(e) ⟶ temporal(e)) ⟶ (∀(e : E) . possible(e) ⟶ synthesis(e)) ⟶ (∀(e : E) . possible(e) ⟶ unity(e)) ⟶ (∀(x : X) . Presented(possible, shows, x) ⟶ (∃(e : E) . possible(e) ∧ shows(e, x) ∧ temporal(e) ∧ synthesis(e) ∧ unity(e)))
~~~

**范围**　康德分别说明的三项条件在这里列为前提。它们共同约束呈现该对象的那一次经验。

### 0140

推论　[`framedObjects`](../../PhilosophyLean/KantCritiques.lean#L4864)

若可能经验所呈现的对象都符合感性给予条件，凡能这样呈现的对象必有时间形式，其中属外的还有空间形式。

~~~text
∀(E, X : 𝒰) (s : Sensibility(X)) (possible : E → Prop) (shows : E → X → Prop) . (∀(e : E) . possible(e) ⟶ (∀(x : X) . shows(e, x) ⟶ given(s, x))) ⟶ (∀(x : X) . Presented(possible, shows, x) ⟶ Framed(s, x))
~~~

**范围**　应用已给感性结构的两条约束。没有为某一个别自然规律作决定。

## 知性原理的数学使用与动力学使用

[AA IV 111–113](<https://www.korpora.org/Kant/aa04/112.html>)

> unter der Bedingung des empirischen Denkens

康德按范畴表列出直观的公理、知觉的预期、经验的类比和经验思维的公设。前两组涉及直观，后两组涉及现象的实存。前者的先天必然性是直接的，后者以经验中的经验性思维为条件。康德承认两者在各自的使用中都可有充分的确定性。

### 0141

概念与条件　[`conditionsOfApplication`](../../PhilosophyLean/KantCritiques.lean#L4872)

若在经验性思维的条件下某原理必然适用，且每个给定场合都满足此条件，则原理在每个给定场合都适用。

~~~text
∀(E : 𝒰) (empiricalThought, given, law : E → Prop) . Necessary(λ(e : E) . empiricalThought(e) ⟶ law(e)) ⟶ (∀(e : E) . given(e) ⟶ empiricalThought(e)) ⟶ (∀(e : E) . given(e) ⟶ law(e))
~~~

**范围**　用遍及所考察场合的全称量词表示这里的必然性。动力学原理的条件由第二项前提在各个场合给出。

## 在把握中逐次生成一条线和一段时间

[AA IV 113–114, III 148–149](<https://www.korpora.org/Kant/aa04/113.html>)

> die Vorstellung der Theile

康德把部分的表象使整体的表象成为可能的量称为外延量。要表象一条线，就须在思想中从一点起逐段把它画出来。一段时间也须从一瞬到下一瞬逐次进展。初版原理就现象的直观而言，再版以一切直观为主词，并说明同质杂多的综合。

### 0142

推论　[`positiveExtension`](../../PhilosophyLean/KantCritiques.lean#L4880)

在非负整数序列里，从某一前缀再加若干项，只要末次新增的项严格为正，总和就严格大于原前缀之和。

~~~text
∀(parts : ℕ → ℕ) (a, n : ℕ) . 0 < parts(a + n) ⟶ SumOfParts(parts, a) < SumOfParts(parts, a + (n + 1))
~~~

**范围**　无须之前每项都正。要断言每步都严格增加，就得逐步给出正量。

### 0143

推论　[`successiveParts`](../../PhilosophyLean/KantCritiques.lean#L4894)

若两种构造的前 n 个部分逐项等量，则从零到第 n 步，每一步合成的总量都相等。

~~~text
∀(p, q : ℕ → ℕ) (n : ℕ) . (∀(i : ℕ) . i < n ⟶ p(i) = q(i)) ⟶ (∀(k : ℕ) . k ≤ n ⟶ SumOfParts(p, k) = SumOfParts(q, k))
~~~

**范围**　在有限累加模型中，已经加入的各部分足以确定当步的量。把这种依赖解释为部分的表象使整体的表象成为可能，来自康德对外延量的说明。

### 0144

推论　[`extensive`](../../PhilosophyLean/KantCritiques.lean#L387)

任取起点和项数，全段之和等于起点之前的和加上从起点开始的该段之和。

~~~text
∀(parts : ℕ → ℕ) (start, count : ℕ) . SumOfParts(parts, start + count) = SumOfParts(parts, start) + SumOfParts(λ(i : ℕ) . parts(start + i), count)
~~~

**范围**　切成前后两段不要求各小段等长。这里只能重组有限的和，不能据此将连续统化为这些小段。

## 数式、分析命题和几何公理

[AA IV 114–115](<https://www.korpora.org/Kant/aa04/114.html>)

> Zahlformeln

在等量上加减等量仍得等量，康德称为分析命题。七加五得十二是综合命题，但只讲这一次数的合成。几何公理普遍涉及同一构造所允许的各种图形。他又以空间和时间的综合也使现象的把握成为可能，说明纯数学的结论适用于经验直观。

### 0145

校读　[`numberFormula`](../../PhilosophyLean/KantCritiques.lean#L4907)

十二分别不同于七和五。从七再走五步得到一个十和两个一，即十二。两对量分别相等，则相加或在自然数内截断相减仍相等。

~~~text
12 ≠ 7 ∧ 12 ≠ 5 ∧ countFrom(⟨0, 7⟩, 5) = ⟨1, 2⟩ ∧ amount(countFrom(⟨0, 7⟩, 5)) = 12 ∧ (∀(a, b, c, d : ℕ) . a = b ⟶ c = d ⟶ a + c = b + d ∧ a ∸ c = b ∸ d)
~~~

**范围**　康德说，在七、五及其合成的表象中没有想到十二。计算给出十二，并不判定合成概念所含的内容。

**相关校读证明**　[KrV.regroup](../companion/KrV.md#s11) · [KrV.twoSizes](../companion/KrV.md#s12)

### 0146

推论　[`sameConstruction`](../../PhilosophyLean/KantCritiques.lean#L4918)

若经验中的构造均满足纯构造的条件，且纯构造都遵守某规律，经验构造中便没有违例。

~~~text
∀(X : 𝒰) (actual, pure, law : X → Prop) . (∀(x : X) . actual(x) ⟶ pure(x)) ⟶ (∀(x : X) . pure(x) ⟶ law(x)) ⟶ ¬(∃(x : X) . actual(x) ∧ ¬law(x))
~~~

**范围**　应用数学所需的共同综合由第一项承担。线和角无限可分没有在此证明。

## 感觉的程度与较小的可能知觉

[AA IV 115–117, III 151–154](<https://www.korpora.org/Kant/aa04/117.html>)

> niemals der kleinste

康德把只能作为统一体加以把握、其多只能通过接近零来表象的量称为内涵量。红和热各有程度。把现象中的实在看作原因时，康德称它作为原因的程度为 Moment，举的是重力。给定任何一个正的程度，还可以有更小的程度。康德还说实在与否定之间有连续的联系。

### 0147

推论　[`successiveDiminution`](../../PhilosophyLean/KantCritiques.lean#L4928)

设每一正度之下都有较小的正度。给定任一正度和任一有限步数，可以从它开始逐步严格减弱，直至指定的步数仍高于零。

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ (∀(d : D) . below(zero, d) ⟶ (∀(n : ℕ) . ∃(f : ℕ → D) . f(0) = d ∧ (∀(i : ℕ) . i ≤ n ⟶ below(zero, f(i))) ∧ (∀(i : ℕ) . i < n ⟶ below(f(i + 1), f(i)))))
~~~

**范围**　在程度的解释中，below 读作严格低于。推导用到逐次取得较小正度的条件，无须调用传递性和不自反性。函数只在指定的有限段上受约束。这一段逐步减弱的性质用于考察没有最小正度的论断。

### 0148

推论　[`noLeastIntensity`](../../PhilosophyLean/KantCritiques.lean#L399)

若较弱关系不容双向并立，每个正度与零之间又有正度，就没有一个正度等于或弱于所有正度。

~~~text
∀(D : 𝒰) (below : D → D → Prop) (zero : D) . (∀(a, b : D) . below(a, b) ⟶ ¬below(b, a)) ⟶ (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ ¬(∃(d : D) . below(zero, d) ∧ (∀(c : D) . below(zero, c) ⟶ c = d ∨ below(d, c)))
~~~

**范围**　非对称性也排除了自反。所得结论只排除最小正度。

## 十三枚塔勒和一马克纯银

[AA IV 117–118](<https://www.korpora.org/Kant/aa04/118.html>)

> 13 Thaler

康德按一马克纯银的含量理解十三枚塔勒时，银的任一部分仍含有可作更小钱币的材料。按一枚枚圆币来数，所取单位是整枚钱币，数目由一再结束又重新开始的综合得到。他把后一种情形称为集合。

### 0149

推论　[`coinsAndContent`](../../PhilosophyLean/KantCritiques.lean#L4953)

一到十三的整枚枚数有最小值。若每一份都含有某个更小的合格份，就不存在再无更小份的那一份。

~~~text
∀(D : 𝒰) (piece : D → Prop) (smaller : D → D → Prop) . (∀(x : D) . piece(x) ⟶ (∃(y : D) . piece(y) ∧ smaller(y, x))) ⟶ (∃(n : ℕ) . 0 < n ∧ n ≤ 13 ∧ (∀(m : ℕ) . 0 < m ⟶ m ≤ 13 ⟶ n ≤ m)) ∧ ¬(∃(x : D) . piece(x) ∧ (∀(y : D) . piece(y) ⟶ ¬smaller(y, x)))
~~~

**范围**　一是前半的见证。关于银的无限可分性以假设进入，未证明银的物理构成。

## 状态的变化与中间各度

[AA IV 118, 139–140](<https://www.korpora.org/Kant/aa04/140.html>)

> durch alle unendliche Grade

谈到连续量时康德暂缓讨论变化的连续性，因为变化的原因涉及经验原则。在第二类比中，他又考察实在从无到有的增长，把状态的变化写成经由中间各度达到第二个状态。

### 0150

推论　[`intermediateDegrees`](../../PhilosophyLean/KantCritiques.lean#L4965)

设在任意两时刻间，若终度较高，过程在其间达到所有中间度。给定两时刻 u 先于 v，初度低于 a、b，且 a 低于 b，b 低于终度，则能在两时刻之间依次取到 a 和 b。

~~~text
∀(T, D : 𝒰) (earlier : T → T → Prop) (below : D → D → Prop) (degree : T → D) . (∀(u, v : T) (d : D) . earlier(u, v) ⟶ below(degree(u), d) ⟶ below(d, degree(v)) ⟶ (∃(t : T) . earlier(u, t) ∧ earlier(t, v) ∧ degree(t) = d)) ⟶ (∀(u, v : T) (a, b : D) . earlier(u, v) ⟶ below(degree(u), a) ⟶ below(a, b) ⟶ below(b, degree(v)) ⟶ below(degree(u), b) ⟶ (∃(s, t : T) . earlier(u, s) ∧ earlier(s, t) ∧ earlier(t, v) ∧ degree(s) = a ∧ degree(t) = b))
~~~

**范围**　把康德所说经由各度变化作为前提，先取到 b，再在缩短的区间里取到 a。这里没有给出引起变化的具体原因。

## 实在的程度与空间的充实

[AA IV 119–120](<https://www.korpora.org/Kant/aa04/119.html>)

> vom leeren Raume

康德说，实在与零之间有无穷多逐渐减弱的程度，各感官又有一定的接受程度。他由此反对从经验推出空间或时间中全无实在。讨论相同体积的物体在重量或抵抗上的差异时，他提出，即使处处都有物质，充实的程度仍然可以不同。他只求排除解释这种差异时必须假定空隙的说法。

### 0151

辅助引理　[`threshold`](../../PhilosophyLean/KantCritiques.lean#L4979)

设强弱关系非对称，每个正度之下都有较弱的正度，感受限度也为正。若比限度弱的各度的记录都与零度相同，任意加工这些记录，都不能仅凭结果判定是否为零。

~~~text
∀(D, E : 𝒰) (zero, limit : D) (weaker : D → D → Prop) . (∀(a, b : D) . weaker(a, b) ⟶ ¬weaker(b, a)) ⟶ (∀(d : D) . weaker(zero, d) ⟶ (∃(c : D) . weaker(zero, c) ∧ weaker(c, d))) ⟶ weaker(zero, limit) ⟶ (∀(record : D → E) . (∀(d : D) . weaker(d, limit) ⟶ record(d) = record(zero)) ⟶ (∀(F : 𝒰) (process : E → F) . ¬FormCriterion(λ(d : D) . process(record(d)), λ(d : D) . d = zero)))
~~~

**范围**　阈下记录相同是本项补证对感官限度的解释。康德说间接推理也不能从经验中证明全然空无。此处检验的是只使用这份记录的推理。

### 0152

推论　[`degreesOfFilling`](../../PhilosophyLean/KantCritiques.lean#L4997)

若一个区域每一点的充实程度都大于零，且任一正度下还有较小的正度，则可以给同一区域的每一点另配一个较低的程度，仍然处处大于零。

~~~text
∀(X, D : 𝒰) (zero : D) (below : D → D → Prop) (degree : X → D) . (∀(x : X) . below(zero, degree(x))) ⟶ (∀(d : D) . below(zero, d) ⟶ (∃(c : D) . below(zero, c) ∧ below(c, d))) ⟶ (∃(other : X → D) . ∀(x : X) . below(zero, other(x)) ∧ below(other(x), degree(x)))
~~~

**范围**　在程度的解释中，below 读作严格低于。推导用到逐次取得较小正度的条件，无须调用传递性和不自反性。区域保持不变，逐点选取较小正度用到经典选择。这里只构造一种充实程度的分布，康德没有据此断定比重差异的经验原因。

## 感觉的经验给予与对于程度的预期

[AA IV 120–121, III 158](<https://www.korpora.org/Kant/aa04/121.html>)

> daß sie einen Grad haben

颜色与味道这样的感觉性质须从经验中取得。能先天地认识的是感觉总有程度。关于感觉本身如何给予，A176 和 B218 两处旧印本作 a priori，学院版两处作 a posteriori。这里依关于感觉之质与程度的上下文读学院版。

### 0153

概念与条件　[`anticipationOfDegree`](../../PhilosophyLean/KantCritiques.lean#L5007)

若每一感觉都有某一程度，则任给一种经验性质，具有该性质的每一感觉也都有某一程度。

~~~text
∀(S, D : 𝒰) (sensation : S → Prop) (hasDegree : S → D → Prop) (quality : S → Prop) . (∀(s : S) . sensation(s) ⟶ (∃(d : D) . hasDegree(s, d))) ⟶ (∀(s : S) . sensation(s) ∧ quality(s) ⟶ (∃(d : D) . hasDegree(s, d)))
~~~

**范围**　先天预期的内容是有某个程度。感觉的具体性质在应用中给出，程度的具体数值也未预先指定。

## 经验类比总原理在初版的表述

[AA IV 121–122](<https://www.korpora.org/Kant/aa04/121.html>)

> in einer Zeit

初版从现象的实存说起。一切现象就其实存而言，先天地服从规定它们在一个时间中彼此关系的规则。接下来，康德把各条类比所要规定的内容限于现象的实存及其相互关系。

### 0154

概念与条件　[`existenceInOneTime`](../../PhilosophyLean/KantCritiques.lean#L6328)

若每对现象的实存关系都服从相应的时间规定规则，就没有一对现象的这种关系能处在所有这类规则之外。

~~~text
∀(X, R : 𝒰) (appearance : X → Prop) (underRule : R → X → X → Prop) . (∀(x, y : X) . appearance(x) ⟶ appearance(y) ⟶ (∃(r : R) . underRule(r, x, y))) ⟶ ¬(∃(x, y : X) . appearance(x) ∧ appearance(y) ∧ (∀(r : R) . ¬underRule(r, x, y)))
~~~

**范围**　规则变量只取规定同一时间中实存关系的规则。这里展开初版总原理涉及的范围，未分别论证三条规则的根据。

## 再版从经验所需的知觉联结起论

[AA III 158–159](<https://www.korpora.org/Kant/aa03/158.html>)

> einer nothwendigen Verknüpfung der Wahrnehmungen

再版说，经验只有通过知觉的必然联结的表象才可能。经验是通过知觉对对象的认识，须表象诸现象实存的客观时间关系。时间自身不能被知觉，康德据此把在时间中规定对象的实存归于先天地联结的概念，继而指出这种概念带有必然性。

### 0155

推论　[`objectiveDetermination`](../../PhilosophyLean/KantCritiques.lean#L6974)

若经验要求客观的时间规定，这种规定又须借助先天地联结的概念，而这种联结带有必然性，则每一经验都涉及这样的概念，知觉的必然联结通过它得到表象。

~~~text
∀(E, C : 𝒰) (experience, objective : E → Prop) (connects, representsNecessity : C → E → Prop) . (∀(e : E) . experience(e) ⟶ objective(e)) ⟶ (∀(e : E) . objective(e) ⟶ (∃(c : C) . connects(c, e))) ⟶ (∀(c : C) (e : E) . connects(c, e) ⟶ representsNecessity(c, e)) ⟶ (∀(e : E) . experience(e) ⟶ (∃(c : C) . connects(c, e) ∧ representsNecessity(c, e)))
~~~

**范围**　康德用时间本身不能被知觉来说明第二项前提。这里从该项与其余两项前提推出结论，保留同一个实施联结的概念。

## 由给定知觉寻找同它相联的知觉

[AA IV 122–123, III 159–160](<https://www.korpora.org/Kant/aa04/123.html>)

> wie sie dem Dasein nach

康德说，已给出一项知觉，同它相联的另一项知觉的实存关系由时间规定的规则限制。另一项知觉具体是什么、有多大，须在经验中寻找。

### 0156

概念与条件　[`relationInExperience`](../../PhilosophyLean/KantCritiques.lean#L6339)

若对每一给定知觉都已找到相联的知觉，且凡这样找到的都满足所规定的关系，则对每一给定知觉，都有一项经验中所找到的知觉与它处在这种关系中。

~~~text
∀(P : 𝒰) (given : P → Prop) (found, required : P → P → Prop) . (∀(p : P) . given(p) ⟶ (∃(q : P) . found(p, q))) ⟶ (∀(p, q : P) . given(p) ⟶ found(p, q) ⟶ required(p, q)) ⟶ (∀(p : P) . given(p) ⟶ (∃(q : P) . found(p, q) ∧ required(p, q)))
~~~

**范围**　找到另一知觉由经验前提给出。规则限制的是两项知觉就实存而言的关系。

## 持存、相继和同时

[AA IV 121, 125, 143, III 159](<https://www.korpora.org/Kant/aa04/121.html>)

> Die drei modi der Zeit

康德列出持存、相继和同时三种时间样态。第一类比讲在时间中相继或同时实存的项如何靠持存者得到规定。比较两个时间位置时区分相继和同时，谈持存时则追踪同一个承担者。

### 0157

概念与条件　[`persistenceAtBothTimes`](../../PhilosophyLean/KantCritiques.lean#L6986)

若 x 在每个所取的时间位置都在，则任意两个位置或相同或一先一后，且 x 在这两个位置都在。

~~~text
∀(S : 𝒰) (present : ℕ → S → Prop) (x : S) . Lasts(present, x) ⟶ (∀(a, b : ℕ) . (a = b ∨ a < b ∨ b < a) ∧ present(a, x) ∧ present(b, x))
~~~

**范围**　自然数只为比较位置作索引。持存是对给定承担者的前提，未以时间位置的可比性证明持存者存在。

## 统觉的统一与时间规定的一般规则

[AA IV 121–122, III 159](<https://www.korpora.org/Kant/aa04/122.html>)

> Regeln der allgemeinen Zeitbestimmung

康德把原初统觉关联于内感官的先天形式，即经验意识的杂多在时间中的关系。凡要属于我的同一认识的杂多，都须在其时间关系上统一起来。他把知觉在时间关系上的这种先天综合统一表述为一条法则，要求一切经验性的时间规定服从时间规定的一般规则。经验类比应当就是这样的规则。

### 0158

概念与条件　[`rulesOfTimeDetermination`](../../PhilosophyLean/KantCritiques.lean#L6350) · [C02](../../READINGS.md#c02)

凡属于同一认识的杂多都须在其时间关系上统一。若这种统一要求其中每一经验性的时间规定都服从一条一般规则，则对属于同一认识的杂多中的每一经验性时间规定，都有一条一般规则适用于它。

~~~text
∀(M, D, R : 𝒰) (oneCognition, unifiedInTime : M → Prop) (determination : M → D → Prop) (general : R → Prop) (governs : R → D → Prop) . (∀(m : M) . oneCognition(m) ⟶ unifiedInTime(m)) ⟶ (∀(m : M) . unifiedInTime(m) ⟶ (∀(d : D) . determination(m, d) ⟶ (∃(r : R) . general(r) ∧ governs(r, d)))) ⟶ (∀(d : D) . (∃(m : M) . oneCognition(m) ∧ determination(m, d)) ⟶ (∃(r : R) . general(r) ∧ governs(r, d)))
~~~

**范围**　把康德用来表述综合统一的法则列作前提。结论保留每一时间规定各有所属规则的范围。三条类比各自的内容由后文分别说明。

## 日光感觉的程度

[AA IV 122, III 160](<https://www.korpora.org/Kant/aa04/122.html>)

> aus etwa 200 000 Erleuchtungen durch den Mond

康德用约二十万次月光照明来合成日光感觉的程度，说明在数学综合中怎样把量构造出来。这里可相加的单位和近似的比数都须另有根据。

### 0159

推论　[`repeatedIllumination`](../../PhilosophyLean/KantCritiques.lean#L6363)

若每次相加的同一个单位是正整数，两次合成的总量相等，当且仅当两次所用的单位数相等。

~~~text
∀(unitSize : ℕ) . 0 < unitSize ⟶ (∀(m, n : ℕ) . SumOfParts(λ(x : ℕ) . unitSize, m) = SumOfParts(λ(x : ℕ) . unitSize, n) ↔ m = n)
~~~

**范围**　这是正单位的消去律。日光与月光的比数仍是原文所说的约数。

## 数学比例的构造与按关系寻找第四项

[AA IV 123, III 160–161](<https://www.korpora.org/Kant/aa04/123.html>)

> drei Glieder der Proportion

数学比例一段，A179 和 B222 旧印本作给两项得第三项，学院版作给三项得第四项。康德随后说，在哲学的类比里，从给出的三项能先天地认识同第四项的关系，从而得到在经验里寻找第四项的规则和认出它的标志。

### 0160

校读　[`constructedProportional`](../../PhilosophyLean/KantCritiques.lean#L6371)

取正整数 a、k、c，令 b 为 a 乘 k，则有唯一的正整数 d 使 a 乘 d 等于 b 乘 c。

~~~text
∀(a, k, c : ℕ) . 0 < a ⟶ 0 < k ⟶ 0 < c ⟶ ([b : ℕ ≔ a · k] ∃(d : ℕ) . 0 < d ∧ a · d = b · c ∧ (∀(e : ℕ) . a · e = b · c ⟶ e = d))
~~~

**范围**　取 d 为 k 乘 c，给出学院版所说构造第四项的一个特例。取 c 等于 b 就得到连比例，可用来理解旧印本的两项求第三项。

**相关校读证明**　[KrV.fourthTerm](../companion/KrV.md#s5)

### 0161

概念与条件　[`markOfTheFourth`](../../PhilosophyLean/KantCritiques.lean#L6382)

存在一个已观察到的第四项，使它与第三项构成所求的关系，当且仅当“每个已观察到的项都不符合这一关系”为假。

~~~text
∀(X, R : 𝒰) (relation : X → X → R) (observed : X → Prop) (a, b, c : X) . (∃(d : X) . observed(d) ∧ relation(c, d) = relation(a, b)) ↔ ¬(∀(d : X) . observed(d) ⟶ relation(c, d) ≠ relation(a, b))
~~~

**范围**　所比较的是两对项的质的关系。由并非全部被排除推出存在用到经典逻辑。观察到了哪些项由经验给出。

## 图型对范畴应用的限制

[AA IV 123–124, III 161](<https://www.korpora.org/Kant/aa04/124.html>)

> als restringirende Bedingung

在把原理应用于现象时，康德先说图型代替范畴，随即改作更确切的说法，即图型作为限制条件置于范畴之旁。他把这些原理的有效性限于知性的经验性运用。

### 0162

概念与条件　[`schemaAsRestriction`](../../PhilosophyLean/KantCritiques.lean#L6396)

对一切项，原功能与“原功能并满足时间条件”等价，恰好当原功能已保证时间条件。

~~~text
∀(X : 𝒰) (function, time : X → Prop) . (∀(x : X) . function(x) ↔ function(x) ∧ time(x)) ↔ (∀(x : X) . function(x) ⟶ time(x))
~~~

**范围**　把图型的限制写成合取，借此给出在何种条件下省去限制仍保持适用范围。

## 持存者与时间关系的规定

[AA IV 124–125, III 162](<https://www.korpora.org/Kant/aa04/125.html>)

> das Substratum der empirischen Vorstellung der Zeit selbst

把握现象杂多总是相继进行的。这还留下现象自身的杂多是同时还是相继的分别。康德指出，时间本身不能被知觉。要经验地规定同时和相继，须在现象中找到持存者，并把变换与共在视作持存者实存的方式。持存使贯穿时间序列不同部分的实存具有量，康德称此为持续。

### 0163

概念与条件　[`substratumInAppearance`](../../PhilosophyLean/KantCritiques.lean#L6404)

若每一经验性时间规定都凭借现象中的某一基体而作出，凡这样的基体都持存，则对每一规定都能取到一个为它提供根据且始终实存的基体。

~~~text
∀(D, S, T : 𝒰) (empirical : D → Prop) (through : D → S → Prop) (present : T → S → Prop) . (∀(d : D) . empirical(d) ⟶ (∃(s : S) . through(d, s))) ⟶ (∀(d : D) (s : S) . through(d, s) ⟶ (∀(t : T) . present(t, s))) ⟶ (∀(d : D) . empirical(d) ⟶ (∃(s : S) . through(d, s) ∧ (∀(t : T) . present(t, s))))
~~~

**范围**　这里采用第一类比提出的两项要求。对给定的时间规定，贯穿各时的是同一个基体。

### 0164

推论　[`relativeSeries`](../../PhilosophyLean/KantCritiques.lean#L6414)

若两套自然数刻度都准确表示同一严格先后关系，它们对任意两项的先后和同时判断都一致。

~~~text
∀(X : 𝒰) (before : X → X → Prop) (p, q : X → ℕ) . (∀(x, y : X) . before(x, y) ↔ p(x) < p(y)) ⟶ (∀(x, y : X) . before(x, y) ↔ q(x) < q(y)) ⟶ (∀(x, y : X) . (p(x) < p(y) ↔ q(x) < q(y)) ∧ (p(x) = p(y) ↔ q(x) = q(y)))
~~~

**范围**　同刻读作同时。两项互不在先时，利用自然数的线序推得两项刻度相同。用刻度表示先后是这里的补充。

### 0165

辅助引理　[`durationAcrossParts`](../../PhilosophyLean/KantCritiques.lean#L6432)

在自然数刻度上，若同一物在相接的两段时间内都始终实存，它在整个区间也始终实存，且全段时长等于两段时长之和。

~~~text
∀(S : 𝒰) (present : ℕ → S → Prop) (s : S) (i, j, k : ℕ) . i ≤ j ⟶ j ≤ k ⟶ (∀(t : ℕ) . i ≤ t ⟶ t ≤ j ⟶ present(t, s)) ⟶ (∀(t : ℕ) . j ≤ t ⟶ t ≤ k ⟶ present(t, s)) ⟶ (∀(t : ℕ) . i ≤ t ⟶ t ≤ k ⟶ present(t, s)) ∧ k ∸ i = (j ∸ i) + (k ∸ j)
~~~

**范围**　两段里所说的都是同一物。采用固定刻度，以端点之差量度持续，是这里为计算加入的约定。

## 称某物为实体的根据

[AA IV 124–126](<https://www.korpora.org/Kant/aa04/126.html>)

> daß in allen Erscheinungen etwas Beharrliches sei

初版把每个现象中的持存者称为对象自身或实体，把可变者称为它的规定。以持存为应用实体范畴的根据，再说实体持存，康德称之为同语反复。他随即指出，须证明的是每一现象中都有这样的持存者，可变者只是它的实存规定。他把这一综合命题的证明系于可能经验。

### 0166

概念与条件　[`substanceInEachAppearance`](../../PhilosophyLean/KantCritiques.lean#L6444)

若在一个现象中恰把其中的持存者称为实体，那么每一现象中都有承担其可变规定的实体，等价于每一现象中都有承担这些规定的持存者。

~~~text
∀(A, S : 𝒰) (inAppearance, named : A → S → Prop) (persists : S → Prop) (bears : A → S → Prop) . (∀(a : A) (s : S) . named(a, s) ↔ inAppearance(a, s) ∧ persists(s)) ⟶ ((∀(a : A) . ∃(s : S) . named(a, s) ∧ bears(a, s)) ↔ (∀(a : A) . ∃(s : S) . inAppearance(a, s) ∧ persists(s) ∧ bears(a, s)))
~~~

**范围**　称名条件双向使用。等价式两边都保留了关于各现象及其规定的存在要求。

## 再版第一类比中的实体之量

[AA III 162](<https://www.korpora.org/Kant/aa03/162.html>)

> das Quantum derselben

再版把自然中实体之量既不增也不减写入原理。证明末句从实体本身在实存中无更替推到其量不变。下面把量怎样系于实体写进前提，再考察有限个量相加的情形。

### 0167

辅助引理　[`quantumOfTheSameSubstance`](../../PhilosophyLean/KantCritiques.lean#L6525)

若各时的基体是同一个，而量只由基体本身决定，则任意两时这个基体的量相等。

~~~text
∀(T, S, Q : 𝒰) (substratum : T → S) (quantum : S → Q) . (∀(i, j : T) . substratum(i) = substratum(j)) ⟶ (∀(i, j : T) . quantum(substratum(i)) = quantum(substratum(j)))
~~~

**范围**　把量写作单以基体为自变量的函数，给出从基体同一推到量相等的一项充分条件。这种表示本身是本项假定。

### 0168

推论　[`quantifiedIdentity`](../../PhilosophyLean/KantCritiques.lean#L6533)

若两个时刻的清单逐位是同一项，各对象的量也各自相等，则任取前若干项，所得总量相等。

~~~text
∀(S : 𝒰) (who : ℕ → ℕ → S) (amount : ℕ → S → ℕ) (i, j : ℕ) . (∀(k : ℕ) . who(i, k) = who(j, k)) ⟶ (∀(x : S) . amount(i, x) = amount(j, x)) ⟶ (∀(n : ℕ) . SumOfParts(λ(k : ℕ) . amount(i, who(i, k)), n) = SumOfParts(λ(k : ℕ) . amount(j, who(j, k)), n))
~~~

**范围**　加总时已假定各对象的量相等。要把总和读作自然中实体的总量，清单还须无重无漏。

## 木重、灰重和烟重

[AA IV 126](<https://www.korpora.org/Kant/aa04/126.html>)

> wie viel wiegt der Rauch

有人问一位哲学家烟有多重。哲学家让他从燃烧的木材的重量中减去剩灰的重量。康德指出，这一回答已预设火中物质仍得保存，变的是物质的形式。以下重算时另列一项投入，以标明减法适用的条件。

### 0169

推论　[`smokeBalance`](../../PhilosophyLean/KantCritiques.lean#L6546)

设灰不重于木，木和额外投入的总重等于灰与烟的总重。木重减灰重等于烟重，恰好在额外投入为零时成立。

~~~text
∀(wood, ash, smoke, extra : ℕ) . ash ≤ wood ⟶ wood + extra = ash + smoke ⟶ (wood ∸ ash = smoke ↔ extra = 0)
~~~

**范围**　用自然数记重。额外投入是检验减法适用条件时加的一项。计算以总重平衡为前提。

## 持存所及的过去和将来

[AA IV 126–127, 138](<https://www.korpora.org/Kant/aa04/126.html>)

> in der vergangenen, als das der künftigen Zeit

康德说，“持存”这个词容易让人偏想将来。作为一切时间规定的基体，实体的实存也须向过去延伸。他把“从无中不能生有”用于经验范围内的现象。第二类比论创造时又说，把物当作物自身、设想其实存依存于外来原因，会使所用的词另有含义。

### 0170

概念与条件　[`pastAndFuture`](../../PhilosophyLean/KantCritiques.lean#L6512)

任取一个时刻，始终实存等价于在截至该时的一切时刻都实存，并在从该时起的一切时刻都实存。

~~~text
∀(S : 𝒰) (p : ℕ → S → Prop) (s : S) (now : ℕ) . Lasts(p, s) ↔ (∀(t : ℕ) . t ≤ now ⟶ p(t, s)) ∧ (∀(t : ℕ) . now ≤ t ⟶ p(t, s))
~~~

**范围**　两个范围都包含所取的时刻。只取自然数次序中每一位置都能与给定位置比较这一点。

### 0171

推论　[`beginningOfSubstance`](../../PhilosophyLean/KantCritiques.lean#L6765)

若现象中的每个实体都在一切时刻实存，则没有一个这样的实体会在较早时不存在而到较晚时存在。

~~~text
∀(T, S : 𝒰) (earlier : T → T → Prop) (present : T → S → Prop) (substance : S → Prop) . (∀(s : S) . substance(s) ⟶ (∀(t : T) . present(t, s))) ⟶ ¬(∃(s : S) (a, b : T) . substance(s) ∧ earlier(a, b) ∧ ¬present(a, s) ∧ present(b, s))
~~~

**范围**　这里排除的是把实体自身的产生算作现象中的事件。把物自身设想为在实存上依赖外来原因，已超出式中所说的范围。

## 实体的规定与同一对象的变易

[AA IV 127, III 167](<https://www.korpora.org/Kant/aa04/127.html>)

> nur sein Zustand wechselt

康德以物质的运动说明偶性。说运动寓于物质，容易让人另外给运动一种实存。康德主张更确切地把偶性说成实体实存得到积极规定的方式。变易须是同一对象的一种实存方式继另一种而来。若一种规定止息，另一种规定开始，经历变易的是持续存在的对象。

### 0172

概念与条件　[`inherenceInSubstance`](../../PhilosophyLean/KantCritiques.lean#L6560)

若一个实体具有某一积极规定须以它当时实存为条件，那么在这个实体不实存时，它也没有这样的规定。

~~~text
∀(T, S, D : 𝒰) (present : T → S → Prop) (has : T → S → D → Prop) . (∀(t : T) (s : S) (d : D) . has(t, s, d) ⟶ present(t, s)) ⟶ (∀(t : T) (s : S) . ¬present(t, s) ⟶ ¬(∃(d : D) . has(t, s, d)))
~~~

**范围**　把规定写成实体在某时具有的规定。康德所举的是作为物质之偶性的运动。

### 0173

推论　[`successiveStates`](../../PhilosophyLean/KantCritiques.lean#L6570)

对同一对象，若较早的状态不具某一规定，较晚的状态具有这一规定，那么它的这两个相继的状态不同。

~~~text
∀(T, S, D : 𝒰) (earlier : T → T → Prop) (state : S → T → D) (holds : D → Prop) (s : S) (a, b : T) . earlier(a, b) ⟶ ¬holds(state(s, a)) ⟶ holds(state(s, b)) ⟶ earlier(a, b) ∧ state(s, a) ≠ state(s, b)
~~~

**范围**　已给出同一对象的前后两个状态。由规定开始成立推出状态有别。

## 一种规定的开始与在此之前的时间

[AA IV 127–128](<https://www.korpora.org/Kant/aa04/128.html>)

> eine leere Zeit, die vorherginge

说明某物开始存在，须能指出它先前还不在的时间。先前的空时间无从知觉，康德把这个时间系于先已存在且继续存在的东西，进而把新出现的东西看作持存者的规定。

### 0174

概念与条件　[`datedBeginning`](../../PhilosophyLean/KantCritiques.lean#L6580)

给定持存者和它先前不具有、后来具有的一项规定，两时有共同的在场者，且有一个在两时都在的承担者先无而后有该规定。

~~~text
∀(T, S, D : 𝒰) (earlier : T → T → Prop) (present : T → S → Prop) (has : T → S → D → Prop) (s : S) (d : D) (a, b : T) . (∀(t : T) . present(t, s)) ⟶ earlier(a, b) ⟶ ¬has(a, s, d) ⟶ has(b, s, d) ⟶ earlier(a, b) ∧ JointAnchor(present, a, b) ∧ (∃(x : S) . present(a, x) ∧ present(b, x) ∧ ¬has(a, x, d) ∧ has(b, x, d))
~~~

**范围**　前提已把新出现者读为持存者的规定。证明对两项存在陈述都取这个持存者。

## 基体的同一与经验时间的统一

[AA IV 127–128, III 166](<https://www.korpora.org/Kant/aa04/128.html>)

> der empirischen Einheit der Zeit

康德说，若一些实体产生而另一些消灭，经验时间得以统一的条件就会被取消，现象会分属彼此并列的时间。各个不同的时间只能在一个时间中相继。他把持存列为在可能经验中把现象规定为对象的必要条件。下面用“在两时都在场”记录持存者对于两次定时的一项要求。

### 0175

概念与条件　[`firstAnalogy`](../../PhilosophyLean/KantCritiques.lean#L415)

若共同定时须有一个在两时都在场的基体，而在第一时在场的到第二时全都不在，就不能共同定时。

~~~text
∀(R, S : 𝒰) (dated : R → R → Prop) (appears : R → S → Prop) . (∀(x, y : R) . dated(x, y) ⟶ JointAnchor(appears, x, y)) ⟶ (∀(x, y : R) . (∀(s : S) . appears(x, s) ⟶ ¬appears(y, s)) ⟶ ¬dated(x, y))
~~~

**范围**　这里用的是两次定时对共同基体的要求。

### 0176

概念与条件　[`oneSubstratumThroughout`](../../PhilosophyLean/KantCritiques.lean#L1427)

有一个基体在一切时刻都在，等价于能先取定一个基体，使它在任意两时都在。

~~~text
∀(T, S : 𝒰) (present : T → S → Prop) . (∃(s : S) . ∀(t : T) . present(t, s)) ↔ (∃(s : S) . ∀(a, b : T) . present(a, s) ∧ present(b, s))
~~~

**范围**　基体的选取在任取两时之前。逆向允许将同一时刻取两次。

## 以一个时刻为参照的补充推导

[AA IV 128, III 166](<https://www.korpora.org/Kant/aa04/128.html>)

> nur eine Zeit

在形式重构中，可先从一个参照时刻出发，逐次找一个两时都在的项。下面说明这样取到的各项在什么条件下可以合成一项贯穿各时的见证。参照时刻和候选项的选法都是重构的约定。

### 0177

辅助引理　[`referenceCriterion`](../../PhilosophyLean/KantCritiques.lean#L1440)

设每一时刻与参照时刻都有共同在场者。一贯在场者存在，当且仅当参照时在场的项中有一个覆盖所有这些项各自在场的全部时刻。

~~~text
∀(T, S : 𝒰) (appears : T → S → Prop) (ref : T) . (∀(t : T) . JointAnchor(appears, ref, t)) ⟶ ((∃(s : S) . ∀(t : T) . appears(t, s)) ↔ (∃(s : S) . appears(ref, s) ∧ (∀(b : S) . appears(ref, b) ⟶ (∀(t : T) . appears(t, b) ⟶ appears(t, s)))))
~~~

**范围**　逆向证明先就任一时刻取共同项，再用覆盖条件。这些共同项可以随时刻选取。

### 0178

辅助引理　[`oneAtReference`](../../PhilosophyLean/KantCritiques.lean#L1453)

若各时刻都能与参照时刻找到共同在场者，且参照时在场的任两项都相同，便有一项贯穿全部时刻。

~~~text
∀(T, S : 𝒰) (appears : T → S → Prop) (ref : T) . (∀(t : T) . JointAnchor(appears, ref, t)) ⟶ (∀(b, c : S) . appears(ref, b) ⟶ appears(ref, c) ⟶ b = c) ⟶ (∃(s : S) . ∀(t : T) . appears(t, s))
~~~

**范围**　让参照时刻同自身比较可得至少一项。参照时只有一项是这里另加的条件。

### 0179

辅助引理　[`oneTime`](../../PhilosophyLean/KantCritiques.lean#L2209)

若每一时刻都与基准时刻共享某项，且任意两次这种比较中充当共同项的总是同一项，则它在一切时刻都在。

~~~text
∀(T, S : 𝒰) (seen : T → S → Prop) (base : T) . (∀(t : T) . JointAnchor(seen, base, t)) ⟶ (∀(t, u : T) (a, b : S) . seen(base, a) ⟶ seen(t, a) ⟶ seen(base, b) ⟶ seen(u, b) ⟶ a = b) ⟶ (∃(s : S) . ∀(t : T) . seen(t, s))
~~~

**范围**　这里所有比较包括基准时刻同自身的比较，因而这项同一性条件也限制了基准时刻的在场者。

## 有限列举时的补充推导

[AA IV 128, III 166](<https://www.korpora.org/Kant/aa04/128.html>)

> die Beharrlichkeit eine nothwendige Bedingung

康德在第一类比末尾把持存的经验判准留待后文讨论。这里继续核算前面逐次比较时所需的条件。取一张有限表列出最初在场的各项，再规定它们一旦离去就不再出现。有限表和离去条件均为这组推导所加。

### 0180

辅助引理　[`lastAbsence`](../../PhilosophyLean/KantCritiques.lean#L2221)

设一项一旦缺席便一直缺席。若两项各在某时缺席，就有一个时刻，此后两项都缺席。

~~~text
∀(S : 𝒰) (p : ℕ → S → Prop) . (∀(s : S) (i, j : ℕ) . i ≤ j ⟶ ¬p(i, s) ⟶ ¬p(j, s)) ⟶ (∀(a, b : S) (m, n : ℕ) . ¬p(m, a) ⟶ ¬p(n, b) ⟶ (∃(k : ℕ) . ∀(t : ℕ) . k ≤ t ⟶ ¬p(t, a) ∧ ¬p(t, b)))
~~~

**范围**　取两个缺席时刻中较晚者即可。这是有限表推导中合并时间上界的一步。

### 0181

辅助引理　[`finiteAlternatives`](../../PhilosophyLean/KantCritiques.lean#L6461)

若每项一旦缺席就不再出现，且对每项都有恒在或有一次缺席的分支，则任给有限表，或表中有恒在者，或从某时起全表为空。

~~~text
∀(S : 𝒰) (p : ℕ → S → Prop) . (∀(s : S) (i, j : ℕ) . i ≤ j ⟶ ¬p(i, s) ⟶ ¬p(j, s)) ⟶ (∀(s : S) . Lasts(p, s) ∨ (∃(i : ℕ) . ¬p(i, s))) ⟶ (∀(candidates : List(S)) . (∃(s : S) . s ∈ candidates ∧ Lasts(p, s)) ∨ (∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ (∀(s : S) . s ∈ candidates ⟶ ¬p(t, s))))
~~~

**范围**　后一分支取有限多个缺席时间的上界。逐项的析取作为输入明列。

### 0182

辅助引理　[`anchorWithFiniteCandidates`](../../PhilosophyLean/KantCritiques.lean#L6488)

若有限表收全最初在场者，以后每时都有其中一项在场，最初者晚时在场保证此前在场，且有逐项的恒在或缺席分支，则至少有一项恒在。

~~~text
∀(S : 𝒰) (p : ℕ → S → Prop) (base : List(S)) . (∀(x : S) . p(0, x) ⟶ x ∈ base) ⟶ (∀(t : ℕ) . JointAnchor(p, 0, t)) ⟶ (∀(s : S) (i, j : ℕ) . p(0, s) ⟶ i ≤ j ⟶ p(j, s) ⟶ p(i, s)) ⟶ (∀(s : S) . Lasts(p, s) ∨ (∃(i : ℕ) . ¬p(i, s))) ⟶ (∃(s : S) . Lasts(p, s))
~~~

**范围**　每一时刻都能取到一项，排除了最终全空的分支。结论只断定至少一项恒在。

## 第二类比的原理和再版预记

[AA III 166–168, IV 128](<https://www.korpora.org/Kant/aa03/167.html>)

> eben dasselbe Subject

初版说，每一件发生的事都预设着某个先行者，所发生的事依规则跟着它而来。再版把原理写作一切变易都依照因果联结的法则而发生。证明前的预记重述第一类比，变易要求同一主体具有相反的规定。主体自身的产生或消灭不合乎这一定义。接下来康德才转到两个状态何者在先、何者在后的客观规定。

### 0183

概念与条件　[`noCreation`](../../PhilosophyLean/KantCritiques.lean#L1396)

给定任意状态记录，只要任一端是空值，前后就不满足这里的变易定义。

~~~text
∀(a : Option(𝔹)) . ¬changed(none, a) ∧ ¬changed(a, none)
~~~

**范围**　对同一个主体记录某项规定有或无。空值表示主体缺席。这一项只检验变易的定义。

### 0184

推论　[`persistenceToOrder`](../../PhilosophyLean/KantCritiques.lean#L1412)

若各情形具备三重综合或统觉结构，有相应的知性和图型结构，又把相邻记录中同一主体相反的规定识别为事件，那么每处这样的变易都有一个按规则必须在先且次序不能颠倒的前项。

~~~text
∀(W, R, S : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ (∀(observed : W → ℕ → Option(𝔹)) . (∀(w : W) (n : ℕ) . changed(observed(w, n), observed(w, n + 1)) ⟶ event(u(w), n)) ⟶ Necessary(λ(w : W) . ∀(n : ℕ) . changed(observed(w, n), observed(w, n + 1)) ⟶ ObjectiveOrder(k(w), n)))
~~~

**范围**　这一步联用前面的演绎、因果图型与变易定义。前提把第 n 项到第 n 加一项的变易记为表象流中第 n 项的事件。记录与表象流只由此条件联系。结论只断定有一个前项，并未指明它就是紧邻的那份记录。

## 房屋各部分的把握与船顺流而下的次序

[AA IV 128–131](<https://www.korpora.org/Kant/aa04/130.html>)

> ein Schiff den Strom hinab treiben

房屋可以从上看到下，也可以从下看到上。看一条船顺流而下，先知觉船在上游，后知觉同一条船在下游。把握这一事件时，次序受所见的经过规定。康德借这两例说明，把握中一项知觉跟着另一项而来，这一点还不能把相继归给对象。

### 0185

例证　[`houseAndDownstreamShip`](../../PhilosophyLean/KantCritiques.lean#L2230)

有一种次序安排，房屋和船两例都可正向把握，房屋还可反向把握，船例不许可反向。仅就正向可行这一点相合，仍定不下反向是否被排除。

~~~text
∃(order : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . order(w, false, true)) ∧ order(false, true, false) ∧ ¬order(true, true, false) ∧ ¬Settled(λ(u, v : 𝔹) . order(u, false, true) ↔ order(v, false, true), λ(w : 𝔹) . ¬order(w, true, false))
~~~

**范围**　情形的两个值依次表示房屋和顺流而下的船。正向对房屋是自上而下，对船是从上游到下游。可否颠倒都就同一个现象而言。

## 把第一版和第二版的演绎分别接到因果图型

[AA III 166–168, IV 130–131](<https://www.korpora.org/Kant/aa04/131.html>)

> nach einer Regel folgt

康德把经验中一个状态必须先于另一个状态的规定联系到因果概念。下面分别沿用前文据初版三重综合和再版统觉写出的条件，补出它们同因果图型合用时的推论。图型要求一旦因果范畴适用于一个事件，就有一个按规则必须在先的项。

### 0186

推论　[`bothDeductions`](../../PhilosophyLean/KantCritiques.lean#L442)

给定知性和图型结构，有三重综合或有统觉结构，便可对每一被认作事件的项找出依规则不可颠倒的前项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) . Nonempty(Threefold(t)) ∨ Nonempty(Apperception(t)) ⟶ (∀(n : ℕ) . event(u, n) ⟶ ObjectiveOrder(k, n))
~~~

**范围**　两种演绎分别供给前面定义的统一条件。按规则定序的要求写在图型结构里。

### 0187

推论　[`strictOrder`](../../PhilosophyLean/KantCritiques.lean#L457)

在给定的一族情形里，若每处都具有相应的知性、图型以及前述综合条件之一，则没有一个事件缺少这种客观次序，且凡事件皆有这种次序在整族成立。

~~~text
∀(R, S, W : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ NoException(λ(w : W) . event(u(w)), λ(w : W) . ObjectiveOrder(k(w))) ∧ Necessary(λ(w : W) . ∀(n : ℕ) . event(u(w), n) ⟶ ObjectiveOrder(k(w), n))
~~~

**范围**　无例外与必然用同一族上的量化表示。结论的范围随所给情形而定。

## 再版导论举变易为例时对纯粹性的说明

[AA III 28–29, 166–168](<https://www.korpora.org/Kant/aa03/028.html>)

> eine jede Veränderung hat ihre Ursache

导论第一节说，每一变易都有它的原因，这个判断是先天的，变易概念取自经验，判断因而不纯粹。第二节谈到必然且严格普遍的纯粹先天判断时，又从常识举出一切变易都必须有原因。以下按第一节关于概念来源的说法检验上面的重构，保留第二节使用同一例子的事实。

### 0188

辅助引理　[`changeAndPurity`](../../PhilosophyLean/KantCritiques.lean#L466)

沿用上一项的知性、图型和综合条件，取族内任一情形为实际情形。若以外加条件标记变易概念取自经验，就能构造一份给出事件客观次序的论证，其推理根据独立于经验，概念材料却不纯粹。

~~~text
∀(R, S, W : 𝒰) (t : W → Stream(R, S)) (u : Π(w : W) . Understanding(t(w))) (k : Π(w : W) . Schema(u(w))) . (∀(w : W) . Nonempty(Threefold(t(w))) ∨ Nonempty(Apperception(t(w)))) ⟶ (∀(actual : W) (borrowedChange : Prop) . borrowedChange ⟶ (∃(proof : Ground(actual, Necessary, λ(w : W) . ∀(n : ℕ) . event(u(w), n) ⟶ ObjectiveOrder(k(w), n))) . Independent(proof) ∧ ¬Pure(proof, borrowedChange)))
~~~

**范围**　这个标记用来判定纯粹性，事件谓词与变易概念的联系由解释给出。论证树中，已证在整族成立的命题可以直接充作原则。独立性的结论依赖这一许可。

## 观看房屋时可以颠倒的次序

[AA IV 129–131](<https://www.korpora.org/Kant/aa04/130.html>)

> von unten anfangen und oben endigen

康德把房屋看作所给的现象，把对各部分的相继把握看作取得关于房屋的概念所用的表象。经验真理要求这概念同对象相符。若把握的次序任意，单从观察经过就不能断定房屋各部分本身相继。

### 0189

概念与条件　[`house`](../../PhilosophyLean/KantCritiques.lean#L478)

若对某项的所有在先关系都允许颠倒，就不能满足模型为该项规定的事件经验条件。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) (n : ℕ) . (∀(a : R) . order(k, n, a, item(t, n)) ⟶ order(k, n, item(t, n), a)) ⟶ ¬Experience(t, u, n)
~~~

**范围**　此处名为 Experience 的谓词要求把一项认作事件。仍可经验地认识房屋的各部分。

### 0190

辅助引理　[`onePassCannotDecide`](../../PhilosophyLean/KantCritiques.lean#L6589)

房屋和船例中都许可正向把握。任添完全由正向可行这一点算出的细节，仍不能由这些细节判定反向是否不许可。

~~~text
∃(order : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(w : 𝔹) . order(w, false, true)) ∧ (∀(D : 𝒰) (detail : 𝔹 → D) . (∀(v, w : 𝔹) . (order(v, false, true) ↔ order(w, false, true)) ⟶ detail(v) = detail(w)) ⟶ ¬FormCriterion(detail, λ(w : 𝔹) . ¬order(w, true, false)))
~~~

**范围**　这里只取正向可行这一项资料。各例实际许可的次序沿用前面房屋和船的构造。

## 先行状态中决定后继的条件

[AA IV 131–132, 134](<https://www.korpora.org/Kant/aa04/131.html>)

> die Bedingung zu einer Regel

发生的事指向某个先行条件。康德说，在这件事之前须有一条规则的条件，依此规则这件事总是且必然地随之而来。从事件回溯，尚不能凭把握指明先行者究竟是什么。以下试把先行状态记录为一份描述，把充分标志写成只用这份描述、在本例成立并保证事件发生的谓词。

### 0191

概念与条件　[`sufficientAt`](../../PhilosophyLean/KantCritiques.lean#L6605)

某例具有保证事件的前项标志，恰好当一切与该例前项描述相同的情形都发生这件事。

~~~text
∀(W, K : 𝒰) (prior : W → K) (happens : W → Prop) (x : W) . HasGround(prior, happens, x) ↔ (∀(v : W) . prior(x) = prior(v) ⟶ happens(v))
~~~

**范围**　正向沿等值转移。反向直接拿“等于这一整份描述”作标志。这种取法未要求标志可单独观测或具有解释力。

### 0192

推论　[`allEventsRule`](../../PhilosophyLean/KantCritiques.lean#L6616)

每个发生例都有这种充分标志，等价于有一个前项描述上的谓词，恰好在事件发生时成立。

~~~text
∀(W, K : 𝒰) (prior : W → K) (event : W → Prop) . (∀(x : W) . event(x) ⟶ HasGround(prior, event, x)) ↔ FormCriterion(prior, event)
~~~

**范围**　可以把各例的标志汇集成一个全局判准。判准用谓词表示，未要求人能计算或已经发现它。

## 经验的形成与原因概念的明晰

[AA IV 132](<https://www.korpora.org/Kant/aa04/132.html>)

> die logische Klarheit

从屡次观察到一种现象随另一现象而来，可以在使用过一条规则后把它想清楚。康德承认原因概念的逻辑明晰要以此前的经验使用为条件，又说，对这条规则的顾及作为现象在时间中综合统一的条件，先天地奠定了这种经验的根据。

### 0193

推论　[`useBeforeClarification`](../../PhilosophyLean/KantCritiques.lean#L6657)

若规则的逻辑明晰以此前在经验中的使用为前提，这条规则在那一经验里的使用又制约现象的综合统一，则对已经想清楚的规则，都可指出一项经验，在其中这条规则已经被使用并制约综合统一。

~~~text
∀(R, E : 𝒰) (clear : R → Prop) (used, unifies : R → E → Prop) . (∀(r : R) . clear(r) ⟶ (∃(e : E) . used(r, e))) ⟶ (∀(r : R) (e : E) . used(r, e) ⟶ unifies(r, e)) ⟶ (∀(r : R) . clear(r) ⟶ (∃(e : E) . used(r, e) ∧ unifies(r, e)))
~~~

**范围**　规则变量只及所讨论的因果规则。used 表示明晰前在经验中的使用。这项使用与作为统一的根据分列为前提。没有从时间上的先后推出先天性。

## 另加表象与表象联结的必然性

[AA IV 133](<https://www.korpora.org/Kant/aa04/133.html>)

> objective Bedeutung

把一项表象叫作对象，还须说明它怎样具有客观意义。康德在这里转到各项表象的联结。把表象关联到对象，使表象之间的联结取得一定的必然性，服从一条规则。

### 0194

辅助引理　[`furtherRepresentations`](../../PhilosophyLean/KantCritiques.lean#L6668)

若初始记录不足以判定一项断言，任取迭代次数和逐步作用在当时记录上的更新函数，都有依它们生成的记录序列，到指定步仍不足以判定该断言。

~~~text
∀(W, E : 𝒰) (p : W → Prop) (initial : W → E) . ¬FormCriterion(initial, p) ⟶ (∀(n : ℕ) (next : ℕ → E → E) . ∃(record : ℕ → W → E) . (∀(w : W) . record(0, w) = initial(w)) ∧ (∀(i : ℕ) (w : W) . record(i + 1, w) = next(i, record(i, w))) ∧ ¬FormCriterion(record(n), p))
~~~

**范围**　这是对单靠已有记录反复加工所作的检验，更新函数没有新输入。原段论证客观意义所涉及的规则约束还需另行说明。

## 先行状态对事件时间位置的规定

[AA IV 133–136](<https://www.korpora.org/Kant/aa04/134.html>)

> diese bestimmte Begebenheit unausbleiblich und nothwendig folge

康德把事件的确定时间位置系于先行状态中一项规定，事件依规则总是随之而来。他接着列出两点。不能把事件放到它所跟随的东西之前，给定先行状态，这件事也就不可避免地随之而来。现在发生了的事指向某一先行状态，后者作为这件事的相关项还可以有待具体确定。

### 0195

概念与条件　[`fixedSequenceAndCondition`](../../PhilosophyLean/KantCritiques.lean#L6625)

若先后关系非对称且 a 在 b 之前，便有 b 不在 a 之前。若 x 的先行描述给出了事件的充分条件，则具有相同描述的每一情形都发生该事件。

~~~text
∀(W, K, E : 𝒰) (prior : W → K) (event : W → Prop) (earlier : E → E → Prop) (a, b : E) (x : W) . (∀(i, j : E) . earlier(i, j) ⟶ ¬earlier(j, i)) ⟶ earlier(a, b) ⟶ HasGround(prior, event, x) ⟶ ¬earlier(b, a) ∧ (∀(y : W) . prior(x) = prior(y) ⟶ event(y))
~~~

**范围**　式中分别核对次序和充分条件。没有把第一项的 b 与第二项中的事件绑定。

### 0196

辅助引理　[`refinePrior`](../../PhilosophyLean/KantCritiques.lean#L6635)

若略去较细描述的一部分信息就得到较粗描述，且后者能为某例提供充分标志，则较细描述也能。

~~~text
∀(W, K, L : 𝒰) (fine : W → L) (forget : L → K) (p : W → Prop) (x : W) . HasGround(λ(w : W) . forget(fine(w)), p, x) ⟶ HasGround(fine, p, x)
~~~

**范围**　在较细描述上，先略去那部分信息，再应用原有的标志。这里检验先行状态的描述范围。

### 0197

推论　[`conditionIndicatedByEvent`](../../PhilosophyLean/KantCritiques.lean#L6645)

若每一发生例都指向其先行状态中的某一决定条件，且凡这样的条件出现时事件都发生，那么每一发生例的先行描述中都有一个充分标志。

~~~text
∀(W, K, C : 𝒰) (prior : W → K) (event : W → Prop) (present : C → K → Prop) (determines : C → Prop) . (∀(x : W) . event(x) ⟶ (∃(c : C) . determines(c) ∧ present(c, prior(x)))) ⟶ (∀(c : C) . determines(c) ⟶ (∀(y : W) . present(c, prior(y)) ⟶ event(y))) ⟶ (∀(x : W) . event(x) ⟶ HasGround(prior, event, x))
~~~

**范围**　取前提所给的一个决定条件，以先行状态具有这个条件为标志。存在前提没有给出凭后来的知觉辨认该条件的办法。

### 0198

辅助引理　[`determinedSeries`](../../PhilosophyLean/KantCritiques.lean#L6686)

若一步关系从同一起点出发至多通往一个后继，两列各步都服从该关系的状态只要起点相同，便逐项相同。

~~~text
∀(State : 𝒰) (step : State → State → Prop) . (∀(x, a, b : State) . step(x, a) ⟶ step(x, b) ⟶ a = b) ⟶ (∀(p, q : ℕ → State) . (∀(i : ℕ) . step(p(i), p(i + 1))) ⟶ (∀(i : ℕ) . step(q(i), q(i + 1))) ⟶ p(0) = q(0) ⟶ (∀(i : ℕ) . p(i) = q(i)))
~~~

**范围**　这里把先行状态的规定作用加强为对每步完整后继的单值要求。两列状态的存在也是前提。

## 同时起作用的球、凹痕和杯中的水面

[AA IV 136–137](<https://www.korpora.org/Kant/aa04/136.html>)

> die Ordnung der Zeit

康德举出烧热的炉子和室温。原因的作用与直接效果可以同时，纵使它们之间的时间间隔消失，仍有时间次序可规定。球压在软垫上与凹痕同时，放球时却有从平坦到凹下的先后。从大容器中用杯舀水，水面也从原来的水平转为在杯中内凹。

### 0199

推论　[`cushionSequence`](../../PhilosophyLean/KantCritiques.lean#L6702)

若平坦时无痕，在先前平坦的软垫上放球即有凹痕，且有这样一次放球，又有一处已有凹痕而未随之出现铅球，则放球的历程中有从无痕到放球时有痕的变化，而“有凹痕就会随之出现铅球”不普遍成立。

~~~text
∀(H, T : 𝒰) (earlier : T → T → Prop) (smooth, hollow, setDown : H → T → Prop) (ballFollows : H → T → Prop) . (∀(h : H) (t : T) . smooth(h,t) ⟶ ¬hollow(h,t)) ⟶ (∀(h : H) (a, b : T) . earlier(a,b) ⟶ smooth(h,a) ⟶ setDown(h,b) ⟶ hollow(h,b)) ⟶ (∃(h : H) (a, b : T) . earlier(a,b) ∧ smooth(h,a) ∧ setDown(h,b)) ⟶ (∃(k : H) (s : T) . hollow(k,s) ∧ ¬ballFollows(k,s)) ⟶ (∃(h : H) (a, b : T) . earlier(a,b) ∧ ¬hollow(h,a) ∧ setDown(h,b) ∧ hollow(h,b)) ∧ ¬(∀(k : H) (s : T) . hollow(k,s) ⟶ ballFollows(k,s))
~~~

**范围**　两个历程都取自康德所述。第二个历程保留已有凹痕而铅球没有随之出现这一点，未限定旧痕的来历。

### 0200

推论　[`waterInGlass`](../../PhilosophyLean/KantCritiques.lean#L6718)

若先前水平的水面尚未内凹，后来用杯舀水，当时水面便内凹且杯的作用和直接效果同刻，又无一时刻早于它自身，就既有从未内凹到内凹的先后，又不能要求每一次作用都严格早于其直接效果。

~~~text
∀(T : 𝒰) (earlier : T → T → Prop) (level, scooping, concave : T → Prop) (direct : T → T → Prop) (a, b : T) . earlier(a,b) ⟶ level(a) ⟶ (∀(t : T) . level(t) ⟶ ¬concave(t)) ⟶ scooping(b) ⟶ (∀(t : T) . scooping(t) ⟶ concave(t) ∧ direct(t,t)) ⟶ (∀(t : T) . ¬earlier(t,t)) ⟶ (earlier(a,b) ∧ ¬concave(a) ∧ concave(b)) ∧ ¬(∀(s, t : T) . direct(s,t) ⟶ earlier(s,t))
~~~

**范围**　direct 记录杯起作用和水面改变各在何时。同刻依康德对这次舀水的叙述给出。水面状态的先后与作用到效果的时差在这里分别表示。

## 从作用追到实体的判准

[A204–206，AA IV 137–138，回看 A189](<https://www.korpora.org/Kant/aa04/137.html>)

> Diese Causalität führt auf den Begriff der Handlung

因果性引到作用，作用引到力，进而引到实体。康德在此兑现第一类比末尾留下的任务，试图凭作用辨出实存的最后主体，无须实际等到所有将来时刻。

### 0201

推论　[`ultimateSubject`](../../PhilosophyLean/KantCritiques.lean#L6736)

设凡确有作用的项，一时在场而另一时不在场，就有某项施行某个使它改变的作用。若某项确有作用、曾经在场，没有任何项施行使它改变的作用，各时刻在场与否又可判，则它一直在场。

~~~text
∀(S, E, T : 𝒰) (acts : S → E → Prop) (altered : E → S → Prop) (present : S → T → Prop) . (∀(x : S) (i, j : T) . SubjectOf(acts, x) ⟶ present(x, i) ⟶ ¬present(x, j) ⟶ (∃(y : S) . Underlies(acts, altered, x, y))) ⟶ (∀(x : S) . SubjectOf(acts, x) ⟶ (∃(t : T) . present(x, t)) ⟶ (∀(y : S) . ¬Underlies(acts, altered, x, y)) ⟶ (∀(t : T) . present(x, t) ∨ ¬present(x, t)) ⟶ (∀(t : T) . present(x, t)))
~~~

**范围**　“最后”用没有使它改变的作用根据来表达，连自身作这种根据也排除了。时间中无须设第一件事。

## 作用作为实体的经验判准

[AA IV 137–138](<https://www.korpora.org/Kant/aa04/137.html>)

> Handlung als ein hinreichendes empirisches

作用表示因果性的主体同结果的关系。结果在变换之中，作用的最后主体却是变换着的规定所依的持存者。康德由此说，作用本身即可给出实体性的经验判准。

### 0202

推论　[`actionAsAnEmpiricalCriterion`](../../PhilosophyLean/KantCritiques.lean#L6754)

若作用的最后主体持存，又是变化所依的基底，而持存的基底就是实体，则这种主体既持存又是实体。

~~~text
∀(X : 𝒰) (ultimateSubjectOfAction, persists, substrate, substance : X ⟶ Prop) . (∀(x : X) . ultimateSubjectOfAction(x) ⟶ persists(x)) ⟶ (∀(x : X) . ultimateSubjectOfAction(x) ⟶ substrate(x)) ⟶ (∀(x : X) . persists(x) ∧ substrate(x) ⟶ substance(x)) ⟶ ∀(x : X) . ultimateSubjectOfAction(x) ⟶ persists(x) ∧ substance(x)
~~~

**范围**　主体已按最后主体给出。持存来自对变化所依基底的说明。

## 匀速运动中保持的运动状态

[AA IV 139](<https://www.korpora.org/Kant/aa04/139.html>)

> Zustandes rede

康德在 A207 的注中限定「状态变化」的意思。匀速运动的物体仍可改变所在位置。加速和减速则改变了运动状态。

### 0203

推论　[`uniformityOfTheStateOfMotion`](../../PhilosophyLean/KantCritiques.lean#L6775)

若匀速运动保持运动状态，加速或减速会改变该状态，则在加速或减速时运动状态改变，运动也就不再匀速。

~~~text
∀(X : 𝒰) (uniformMotion, accelerates, slowsDown, stateChanges : X ⟶ Prop) . (∀(x : X) . uniformMotion(x) ⟶ ¬stateChanges(x)) ⟶ (∀(x : X) . accelerates(x) ∨ slowsDown(x) ⟶ stateChanges(x)) ⟶ ∀(x : X) . accelerates(x) ∨ slowsDown(x) ⟶ stateChanges(x) ∧ ¬uniformMotion(x)
~~~

**范围**　所说的状态特指运动状态。

## 以初态为准从零起算的增加量

[A206–208 及 A207 注，AA IV 138–139](<https://www.korpora.org/Kant/aa04/139.html>)

> von dem Zustande a nur der Größe nach

康德把何种现实的力能造成变易留给经验，再问变易一般的形式。位置连续更换时运动状态可保持。若两状态只差大小，起初尚无的是相对于初态的增加量。

### 0204

推论　[`incrementOverBase`](../../PhilosophyLean/KantCritiques.lean#L6786)

若起量 a 为正，终量 b 更大，则起量相对自身的增量是零，后来增量为正，加回起量得终量，增量本身小于终量。

~~~text
∀(a, b : ℕ) . 0 < a ⟶ a < b ⟶ a ∸ a = 0 ∧ 0 < b ∸ a ∧ a + (b ∸ a) = b ∧ b ∸ a < b
~~~

**范围**　由起量为正、终量更大，在自然数中直接证明最后的严格不等式。

## 从一个状态过渡到另一个状态的时间

[AA IV 139](<https://www.korpora.org/Kant/aa04/139.html>)

> Zwischen zwei Augenblicken ist immer eine Zeit

从状态 a 过渡到状态 b，康德先说两个时刻有别，随后说两个瞬间之间总有时间。这里取他关于过渡所需时间的推理。

### 0205

推论　[`durationOfAChange`](../../PhilosophyLean/KantCritiques.lean#L6794)

若两状态的过渡有不同的起止时刻，不同的时刻之间总有时间，瞬间完成又排除这一间隔，过渡便有历时，不能在一个瞬间完成。

~~~text
∀(X : 𝒰) (transition, distinctInstants, interveningTime, instantaneous : X ⟶ Prop) . (∀(x : X) . transition(x) ⟶ distinctInstants(x)) ⟶ (∀(x : X) . distinctInstants(x) ⟶ interveningTime(x)) ⟶ (∀(x : X) . instantaneous(x) ⟶ ¬interveningTime(x)) ⟶ ∀(x : X) . transition(x) ⟶ interveningTime(x) ∧ ¬instantaneous(x)
~~~

**范围**　指过渡的全程。这里未对原因与直接效果之间规定时差。

## 变化全程中原因的作用

[AA IV 139](<https://www.korpora.org/Kant/aa04/139.html>)

> in der ganzen Zeit

变化有原因，这原因在变化的整个时间中施行因果作用。康德由此说，随着时间增长，新增的实在量经由中间各度产生。

### 0206

推论　[`actionThroughoutTheChange`](../../PhilosophyLean/KantCritiques.lean#L6805)

若变化期间至少有一个时刻，原因在这段时间内始终施行作用，且期间作用之际效果就在产生，则其中有作用和效果的产生同时进行的时刻。

~~~text
∀(Time : 𝒰) (during, causeActs, effectProduced : Time ⟶ Prop) . (∃(t : Time) . during(t)) ⟶ (∀(t : Time) . during(t) ⟶ causeActs(t)) ⟶ (∀(t : Time) . during(t) ⟶ causeActs(t) ⟶ effectProduced(t)) ⟶ ∃(t : Time) . during(t) ∧ causeActs(t) ∧ effectProduced(t)
~~~

**范围**　谓词记产生的过程。此式只从全程作用取出一个过程中的时刻。

## 从全程作用到经过每一中间度

[A208–210，AA IV 139–140，回看 A171](<https://www.korpora.org/Kant/aa04/139.html>)

> durch alle kleinere Grade

康德说原因在变化的整个时间里施行作用，增加的实在量经由所有中间度产生。以下给出一种足以保证经过中间度的数学条件，所用的序、分界和局部取值条件均由重构补入。

### 0207

推论　[`throughDegrees`](../../PhilosophyLean/KantCritiques.lean#L6824)

若度具严格线序，时间每个非平凡初段都有左侧的极大元或右侧的极小元，历程严格递增，且凡高于目标度者还有更早的高于者，凡低于者还有更晚的低于者，则有某时刻取到夹在两值间的目标度。

~~~text
∀(T, D : 𝒰) (earlier : T → T → Prop) (lt : D → D → Prop) . (∀(x, y, z : D) . lt(x, y) ⟶ lt(y, z) ⟶ lt(x, z)) ⟶ (∀(x, y : D) . lt(x, y) ⟶ ¬lt(y, x)) ⟶ (∀(x, y : D) . lt(x, y) ∨ x = y ∨ lt(y, x)) ⟶ CutBoundary(earlier) ⟶ (∀(f : T → D) . (∀(x, y : T) . earlier(x, y) ⟶ lt(f(x), f(y))) ⟶ (∀(a, b : T) (d : D) . lt(f(a), d) ⟶ lt(d, f(b)) ⟶ (∀(t : T) . lt(d, f(t)) ⟶ (∃(u : T) . earlier(u, t) ∧ lt(d, f(u)))) ⟶ (∀(t : T) . lt(f(t), d) ⟶ (∃(u : T) . earlier(t, u) ∧ lt(f(u), d))) ⟶ (∃(t : T) . f(t) = d)))
~~~

**范围**　时间关系本身未假定为线序。切分条件和针对这一度的两条单侧条件由重构补入。证明排除分界两边各自跳过目标，未要求所有变化全程单调。

## 预期我们自己的把握

[A210–211，AA IV 140，参 A171](<https://www.korpora.org/Kant/aa04/140.html>)

> Wir anticipiren nur unsere eigene Apprehension

康德把先天可认识的部分限制到我们自己把握的形式条件上。这里另用两组取值记录把握和历程，把把握中所见的度在历程中也出现写成一个对应条件。

### 0208

概念与条件　[`apprehensionToCourse`](../../PhilosophyLean/KantCritiques.lean#L6855)

每次把握所取的值都在历程中某时达到，等价于凡有把握实例的度都有历程实例。

~~~text
∀(I, T, D : 𝒰) (take : I → D) (course : T → D) . (∀(i : I) . ∃(t : T) . course(t) = take(i)) ↔ (∀(d : D) . (∃(i : I) . take(i) = d) ⟶ (∃(t : T) . course(t) = d))
~~~

**范围**　两种说法都只保证值域包含。见证不必保序，也未要求反向覆盖。

## 对把握的形式条件的先行认识

[AA IV 140](<https://www.korpora.org/Kant/aa04/140.html>)

> deren formale Bedingung

康德把对变化之法则的先天认识限于形式。我们能够预先知道把握的形式条件，因为在任何现象被给予以前它就已具备。

### 0209

推论　[`anticipationOfApprehension`](../../PhilosophyLean/KantCritiques.lean#L6865)

若把握的形式条件先于被给予的现象，这样的形式条件又能先天地被认识，那么它既先于现象的给予，也能先天地被认识。

~~~text
∀(X : 𝒰) (formalConditionOfApprehension, priorToAppearance, knowableAPriori : X ⟶ Prop) . (∀(x : X) . formalConditionOfApprehension(x) ⟶ priorToAppearance(x)) ⟶ (∀(x : X) . formalConditionOfApprehension(x) ∧ priorToAppearance(x) ⟶ knowableAPriori(x)) ⟶ ∀(x : X) . formalConditionOfApprehension(x) ⟶ priorToAppearance(x) ∧ knowableAPriori(x)
~~~

**范围**　能由这种先行性认识形式条件是第二个前提。

## 知觉次序的可逆性与共在者的相互作用

[第三类比 A211–214、B256–259，AA IV 141–143、III 180–182](<https://www.korpora.org/Kant/aa03/180.html>)

> im Raume als zugleich wahrgenommen werden können

初版说到同时存在的实体，再版在原理中写明能在空间中被知觉为同时的范围。康德由知觉次序可互换进到两物共在的判断，继而指出各自时间位置的客观规定要求双方有相互影响。

### 0210

推论　[`reverseSurvey`](../../PhilosophyLean/KantCritiques.lean#L6876)

若严格在先就排除反向巡看，则对彼此都能接着巡看的两项，标出的时刻相同。

~~~text
∀(X : 𝒰) (date : X → ℕ) (canFollow : X → X → Prop) . (∀(x, y : X) . date(x) < date(y) ⟶ ¬canFollow(y, x)) ⟶ (∀(a, b : X) . canFollow(a, b) ⟶ canFollow(b, a) ⟶ date(a) = date(b))
~~~

**范围**　排除反向是输入。证明用自然数次序排除严格在先的两个方向，再留下同时。

## 地球和月球的知觉次序

[AA III 180–181](<https://www.korpora.org/Kant/aa03/181.html>)

> zuerst am Monde und nachher an der Erde

康德可以先知觉月球后知觉地球，也可以倒过来。知觉本身是相继的，他据可互换的次序判断对象同时存在。

### 0211

推论　[`earthAndMoon`](../../PhilosophyLean/KantCritiques.lean#L6948)

若月球在先和地球在先两种知觉次序都可能就表示次序可逆，又以此为判断共在的根据，给定这两种可能便有可逆性和共在判断。

~~~text
∀(moonThenEarth, earthThenMoon, reversible, coexistence : Prop) . (moonThenEarth ∧ earthThenMoon ⟶ reversible) ⟶ (reversible ⟶ coexistence) ⟶ moonThenEarth ⟶ earthThenMoon ⟶ reversible ∧ coexistence
~~~

**范围**　由次序可逆走到判断共在另列为前提，下文还要说明共在的客观根据。

## 凭相互作用规定共在者的时间位置

[第三类比 A212–214，AA IV 142–143](<https://www.korpora.org/Kant/aa04/142.html>)

> in dynamischer Gemeinschaft

康德说，能给某物规定时间位置的是它或它的规定的原因。所以，若要把两个实体作为共在者来经验地表象，每一个就须是另一个的某些规定的原因。下列两项分别明列过渡和互相规定时间的条件。

### 0212

推论　[`thirdAnalogy`](../../PhilosophyLean/KantCritiques.lean#L488)

若共存保证可以双向过渡，每一过渡又保证相应影响，则共存的两项相互影响。

~~~text
∀(R : 𝒰) (coexist, traverse, influence : R → R → Prop) . (∀(x, y : R) . coexist(x, y) ⟶ traverse(x, y) ∧ traverse(y, x)) ⟶ (∀(x, y : R) . traverse(x, y) ⟶ influence(x, y)) ⟶ (∀(x, y : R) . coexist(x, y) ⟶ influence(x, y) ∧ influence(y, x))
~~~

**范围**　由过渡到客观影响的关键步骤整个作为前提给入。此处影响关系还未规定内部构成。

### 0213

推论　[`groundedCoexistence`](../../PhilosophyLean/KantCritiques.lean#L6905)

若已知共存要求双方相互作为定时根据，且每一这样的根据都要求一条作用链，则双方之间各有一条通向对方的作用链。

~~~text
∀(X : 𝒰) (known, dateBy, edge : X → X → Prop) . (∀(a, b : X) . known(a, b) ⟶ dateBy(a, b) ∧ dateBy(b, a)) ⟶ (∀(a, b : X) . dateBy(a, b) ⟶ Influence(edge, a, b)) ⟶ (∀(x, y : X) . known(x, y) ⟶ Influence(edge, x, y) ∧ Influence(edge, y, x))
~~~

**范围**　改用有根据的定时，并要求作用链至少走一步。哪一种经验足以认出共存仍需说明。

## 眼睛与天体之间的光

[AA IV 142](<https://www.korpora.org/Kant/aa04/142.html>)

> zwischen unserm Auge und den Weltkörpern

康德把眼睛与天体之间的光列为间接共同作用的例子。由这种作用才有了一种使我们经验地认识天体共在的联系。

### 0214

推论　[`lightBetweenEyeAndHeavenlyBodies`](../../PhilosophyLean/KantCritiques.lean#L6928)

若光在眼睛与天体之间起中介作用，从而使我们与天体发生间接的共同作用，这一作用又使共在可被认识，则所举有这种光的情形兼有间接共同作用和认识共在的条件。

~~~text
∀(X : 𝒰) (lightBetweenEyeAndBody, mediatedCommerce, coexistenceRecognizable : X ⟶ Prop) . (∀(x : X) . lightBetweenEyeAndBody(x) ⟶ mediatedCommerce(x)) ⟶ (∀(x : X) . mediatedCommerce(x) ⟶ coexistenceRecognizable(x)) ⟶ (∃(x : X) . lightBetweenEyeAndBody(x)) ⟶ ∃(x : X) . lightBetweenEyeAndBody(x) ∧ mediatedCommerce(x) ∧ coexistenceRecognizable(x)
~~~

**范围**　把共同作用同共在的认识接起来的推论单列为前提。

## 光、天体与中间媒介

[A212–215，AA IV 142–143](<https://www.korpora.org/Kant/aa04/142.html>)

> eine mittelbare Gemeinschaft

共同作用在这里指实体间的现实交互作用，可以直接，也可间接。下列重构把媒介起作用的步骤表示成非空有限链。

### 0215

辅助引理　[`continuedInfluence`](../../PhilosophyLean/KantCritiques.lean#L6888)

若从甲到乙、从乙到丙各有非空有限作用链，甲到丙也有。

~~~text
∀(X : 𝒰) (edge : X → X → Prop) (x, y, z : X) . Influence(edge, x, y) ⟶ Influence(edge, y, z) ⟶ Influence(edge, x, z)
~~~

**范围**　把两段接起来。传递的是可经链到达的关系，未要求直接作用本身传递。

## 空间隔绝与经验的综合

[AA III 182, IV 142](<https://www.korpora.org/Kant/aa03/182.html>)

> durch einen völlig leeren Raum getrennt

再版设想实体为全然空无的空间所隔，知觉仍可先后发生，却没有经验综合把一个的存在通到另一个。初版另说，这一考察限于知觉所及。

### 0216

推论　[`separationByEmptySpace`](../../PhilosophyLean/KantCritiques.lean#L6939)

若完全隔绝排除了相互影响，而共在能被经验地认识须有相互影响，则完全隔绝时既无这种影响，也不能经验地认识共在。

~~~text
∀(X : 𝒰) (isolated, mutualInfluence, knowableCoexistence : X ⟶ Prop) . (∀(x : X) . isolated(x) ⟶ ¬mutualInfluence(x)) ⟶ (∀(x : X) . knowableCoexistence(x) ⟶ mutualInfluence(x)) ⟶ ∀(x : X) . isolated(x) ⟶ ¬mutualInfluence(x) ∧ ¬knowableCoexistence(x)
~~~

**范围**　推理限于可能经验中共在的认识。

## 完全隔绝与作用链的中断

[A214，AA IV 142](<https://www.korpora.org/Kant/aa04/142.html>)

> die Kette empirischer Vorstellungen

康德说明，若无共同作用，相继的经验表象之间就失去联系。以下把一部分同其余部分的隔绝记为从其内部出发的每一步都留在其中。规则反复应用时，作用链也无法通到外部。

### 0217

推论　[`noPassage`](../../PhilosophyLean/KantCritiques.lean#L6914)

若从区域内部出发的每条直接边都留在内部，就没有从内部出发抵达外部的有限作用链。

~~~text
∀(X : 𝒰) (edge : X → X → Prop) (inside : X → Prop) . (∀(x, y : X) . inside(x) ⟶ edge(x, y) ⟶ inside(y)) ⟶ (∀(a, b : X) . inside(a) ⟶ ¬inside(b) ⟶ ¬Influence(edge, a, b))
~~~

**范围**　逐步使用封闭条件。选择哪些实体算内部，必须先于这个推导。

## 经验中的自然及其法则

[AA IV 143–144](<https://www.korpora.org/Kant/aa04/144.html>)

> die empirische können nur vermittelst der Erfahrung

康德称现象的实存按必然规则相联为经验意义的自然。先天法则使自然成为可能，具体经验法则的发现又经由依这些法则才可能的经验。

### 0218

推论　[`empiricalLawsAndThePossibilityOfNature`](../../PhilosophyLean/KantCritiques.lean#L6994)

若经验法则须经由经验发现，经验本身又以原初的法则为条件，则经验法则的发现既经由经验，也受那些原初法则制约。

~~~text
∀(X : 𝒰) (empiricalLawDiscovered, throughExperience, underOriginalLaws : X ⟶ Prop) . (∀(x : X) . empiricalLawDiscovered(x) ⟶ throughExperience(x)) ⟶ (∀(x : X) . throughExperience(x) ⟶ underOriginalLaws(x)) ⟶ ∀(x : X) . empiricalLawDiscovered(x) ⟶ throughExperience(x) ∧ underOriginalLaws(x)
~~~

**范围**　只取法则被发现时所需的条件。

## 经验可能性在类比证明中的作用

[A215–218，AA IV 143–145](<https://www.korpora.org/Kant/aa04/144.html>)

> In diesem Dritten

康德回顾三条类比的证明，把可能经验作为第三项。现象在统觉中综合统一的条件使经验中的时间规定成为可能。下面在模型中检验仅取概念规定时可用的前提。

### 0219

推论　[`thirdTerm`](../../PhilosophyLean/KantCritiques.lean#L7006)

若经验项都满足某法则，而仅具概念条件的项中有违例，就有这类项不是经验项，也找不到能从全部概念项推出再保证该法则的中项。

~~~text
∀(X : 𝒰) (bare, exp, law : X → Prop) . (∀(x : X) . exp(x) ⟶ law(x)) ⟶ (∃(x : X) . bare(x) ∧ ¬law(x)) ⟶ (∃(x : X) . bare(x) ∧ ¬exp(x)) ∧ ¬(∃(via : X → Prop) . (∀(x : X) . bare(x) ⟶ via(x)) ∧ (∀(x : X) . via(x) ⟶ law(x)))
~~~

**范围**　反例存在是输入。“第三项”之所以能有用，在于它改变了适用对象所需的条件。

## 共在实体与世界整体

[A218 注，AA IV 145](<https://www.korpora.org/Kant/aa04/145.html>)

> denn wären sie isolirt

康德说，彼此隔绝的实体就不能作为部分构成整体。这里用相互作用的链说明，把一部分完全隔离会妨碍形成这样的整体。

### 0220

推论　[`wholeFromCommerce`](../../PhilosophyLean/KantCritiques.lean#L6958)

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

推论　[`postulatesAtOpening`](../../PhilosophyLean/KantCritiques.lean#L7021)

若现实者满足形式许可，且每条规律在一切情形都让现实前件保证现实后件，那么有现实前件并循规律联系的后件，在本情形既现实也获许可。

~~~text
∀(W, X : 𝒰) (real, allowed : W → X → Prop) (law : X → X → Prop) . (∀(w : W) (x : X) . real(w, x) ⟶ allowed(w, x)) ⟶ (∀(x, y : X) . law(x, y) ⟶ Necessary(λ(w : W) . real(w, x) ⟶ real(w, y))) ⟶ (∀(w : W) (y : X) . GivenNecessity(real, law, w, y) ⟶ real(w, y) ∧ allowed(w, y))
~~~

**范围**　把有条件的必然性拆成一个现实见证和一条联系。前件在哪些情形出现尚未固定。

## 可能性与经验的形式条件

[AA IV 145–146](<https://www.korpora.org/Kant/aa04/145.html>)

> mit den formalen Bedingungen der Erfahrung

第一公设把与经验的形式条件相一致的事物称为可能。这些条件同时涉及直观和概念。

### 0222

推论　[`possibilityAndTheFormOfExperience`](../../PhilosophyLean/KantCritiques.lean#L7033)

若满足直观与概念两方面的条件便与经验的形式条件相合，而相合者是可能的，那么满足两方面条件的事物既符合形式条件，也是可能的。

~~~text
∀(X : 𝒰) (agreesWithIntuition, agreesWithConcepts, conformsToExperience, possible : X ⟶ Prop) . (∀(x : X) . agreesWithIntuition(x) ∧ agreesWithConcepts(x) ⟶ conformsToExperience(x)) ⟶ (∀(x : X) . conformsToExperience(x) ⟶ possible(x)) ⟶ ∀(x : X) . agreesWithIntuition(x) ⟶ agreesWithConcepts(x) ⟶ conformsToExperience(x) ∧ possible(x)
~~~

**范围**　从形式条件合取走到可能性用的是第一公设。

## 现实者与知觉的联系

[A218、225，AA IV 145、149](<https://www.korpora.org/Kant/aa04/145.html>)

> mit den materialen Bedingungen der Erfahrung

现实性以同经验的质料条件相联为规定。康德在说明中容许经过经验类比作间接联系。下面检验这些联系如何把感性形式传给由知觉所追到的对象。

### 0223

推论　[`actualConforms`](../../PhilosophyLean/KantCritiques.lean#L7044)

若从任一具备感性形式的表象出发，沿许可的路径所及的表象也具备这些形式，则直接知觉或从知觉沿路径所及的现实者都有时间形式，属外表象时另有空间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) . (∀(x, y : R) . Framed(s, x) ⟶ path(p, x, y) ⟶ Framed(s, y)) ⟶ (∀(y : R) . Actual(p, y) ⟶ Framed(s, y))
~~~

**范围**　直接知觉靠感性给予取得形式，间接一支靠路径保留。许可路径本身仍待说明。

## 再版从内经验走到外物的证明

[B274–276，AA III 191–192](<https://www.korpora.org/Kant/aa03/191.html>)

> meines Daseins als in der Zeit bestimmt

再版的唯心论驳斥从我意识到自己的存在已在时间中得到规定开始。康德由此提出，时间规定所需的持存者只能经由外在事物的知觉而有。初版第四谬误推理从外知觉起步的论证见第 239 项。

### 0224

推论　[`refutationB`](../../PhilosophyLean/KantCritiques.lean#L515)

给出自身定时的意识。若定时要求知觉到某个持存者，每一如此知觉的持存者又都在外部，那么有一个被知觉的外在持存者，它是现实的，有空间和时间规定。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (fixed : R → Prop) (datedSelf : Prop) . datedSelf ⟶ (datedSelf ⟶ (∃(x : R) . perceived(p, x) ∧ fixed(x))) ⟶ (∀(x : R) . perceived(p, x) ⟶ fixed(x) ⟶ outer(s, x)) ⟶ (∃(x : R) . perceived(p, x) ∧ fixed(x) ∧ outer(s, x) ∧ Actual(p, x) ∧ spatial(s, x) ∧ temporal(s, x))
~~~

**范围**　由直接知觉取得现实性。这里将所需的持存者必在外部列作前提。第 12 项再按再版序注分析这个前提。

## 两条直线所围的图形

[AA IV 146](<https://www.korpora.org/Kant/aa04/146.html>)

> in zwei geraden Linien eingeschlossen

康德在这里说，两直线和它们相交的概念不含对图形的否定。说两直线围成的图形不可能，根据在空间中构造它的条件。

### 0225

推论　[`figureEnclosedByTwoStraightLines`](../../PhilosophyLean/KantCritiques.lean#L9030)

若两直线所围的图形要可能就必须能在空间中构造，而它不能如此构造，尽管相关概念中没有矛盾，图形仍然是不可能的。

~~~text
∀(freeOfContradiction, possibleFigure, constructibleInSpace : Prop) . (possibleFigure ⟶ constructibleInSpace) ⟶ (¬constructibleInSpace) ⟶ freeOfContradiction ⟶ freeOfContradiction ∧ ¬possibleFigure
~~~

**范围**　不能构造由原文给出。这里只说明构造条件在推论中的位置。

## 三角形的构造和现象的把握

[A223–224，AA IV 148–149](<https://www.korpora.org/Kant/aa04/148.html>)

> einen Triangel construiren

康德说，想象力中构造三角形的综合，同把握现象以取得经验概念的综合完全相同。下项只取按相同步骤把握这一方向。

### 0226

推论　[`sharedSynthesis`](../../PhilosophyLean/KantCritiques.lean#L9040)

若每一步作图都能作为把握的一步，任意有限步作图达到的终点也能从同一起点按同样步数把握到。

~~~text
∀(X : 𝒰) (draw, grasp : X → X → Prop) . (∀(x, y : X) . draw(x, y) ⟶ grasp(x, y)) ⟶ (∀(start, stop : X) (n : ℕ) . Steps(draw, start, n, stop) ⟶ Steps(grasp, start, n, stop))
~~~

**范围**　把相同综合要求写成逐步包含，允许零步。还未从纯构造证明某个对象现实存在。

## 由铁屑受吸推知磁性物质

[A225–226，AA IV 149–150，参 B273、276](<https://www.korpora.org/Kant/aa04/149.html>)

> magnetischen Materie

现实性的公设要求实际知觉。所要认识其存在的东西可以经由经验的类比与这一知觉相连。这里先把联系分解成逐步推论，下一项取康德所举的铁屑。

### 0227

推论　[`mediated`](../../PhilosophyLean/KantCritiques.lean#L9050)

若许可路径都能分成非空有限作用链，直接所见确实存在，且每步都把有感性形式的存在者带到同样合格的存在者，则按现实性判据取到者确实存在且有相应形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) (edge : R → R → Prop) (existsIn : R → Prop) . (∀(x, y : R) . path(p, x, y) ⟶ Influence(edge, x, y)) ⟶ (∀(x : R) . perceived(p, x) ⟶ existsIn(x)) ⟶ (∀(x, y : R) . existsIn(x) ⟶ Framed(s, x) ⟶ edge(x, y) ⟶ existsIn(y) ∧ Framed(s, y)) ⟶ (∀(y : R) . Actual(p, y) ⟶ existsIn(y) ∧ Framed(s, y))
~~~

**范围**　存在用另给的谓词表示。间接所见之所以可信，靠对每条边的保真假设。

## 被吸动的铁屑和磁性物质

[AA IV 149](<https://www.korpora.org/Kant/aa04/149.html>)

> Wahrnehmung des gezogenen Eisenfeiligs

从铁屑被吸动的知觉，康德说可以认识到磁性物质的存在。所依的条件是按照经验的类比，在一个可能经验里把所推知的事物同现实知觉接起来。

### 0228

推论　[`perceptionOfDrawnFilings`](../../PhilosophyLean/KantCritiques.lean#L9070)

若铁屑被吸动的知觉按经验类比给出所需联系，凭此联系可知磁性物质存在，便可既从铁屑受吸获知该物质存在，又未直接知觉它。

~~~text
∀(filingsPerceived, connectedByAnalogies, existenceKnown, immediatePerception : Prop) . (filingsPerceived ⟶ connectedByAnalogies) ⟶ (connectedByAnalogies ⟶ existenceKnown) ⟶ filingsPerceived ⟶ (¬immediatePerception) ⟶ existenceKnown ∧ ¬immediatePerception
~~~

**范围**　给定铁屑受吸的知觉和未直接知觉该物质两项事实。这一例的物理联系按康德当时的叙述列入。

## 感官的粗疏与可能经验的形式

[AA IV 149–150](<https://www.korpora.org/Kant/aa04/150.html>)

> Grobheit die Form möglicher Erfahrung

康德在铁屑一例中把人不能直接感知这种物质归于感官器官的构造。设若感官较精细，他说按照感性的法则和诸知觉的联系，就会遇见直接经验直观。

### 0229

推论　[`coarsenessOfTheSenses`](../../PhilosophyLean/KantCritiques.lean#L9079)

若感官较精细，依感性法则和同一经验中诸知觉的联系就能得到直接直观，则给定这些法则和联系，仍须在感官较精细这一假定下断言直接直观。

~~~text
∀(finerSenses, empiricalConnection, directIntuition, lawsOfSensibility : Prop) . (finerSenses ∧ empiricalConnection ∧ lawsOfSensibility ⟶ directIntuition) ⟶ empiricalConnection ⟶ lawsOfSensibility ⟶ finerSenses ⟶ directIntuition
~~~

**范围**　结论保留原文的假定语气，未断言现有感官能够直接知觉磁性物质。

## 表象变化时所表象的持存者

[AA III 23](<https://www.korpora.org/Kant/aa03/023.html>)

> die Vorstellung von etwas Beharrlichem

再版序注说，表象自身可以很易变化，仍指向持存者。康德借此说明，内感官中不断变换的表象所需的持存参照必须有别于这些表象。

### 0230

推论　[`representationOfSomethingPermanent`](../../PhilosophyLean/KantCritiques.lean#L9088)

若有一个变换着的表象指向持存者，就不能一概由所指对象的持存推出其表象不变。

~~~text
∀(R, X : 𝒰) (refers : R ⟶ X ⟶ Prop) (changing : R ⟶ Prop) (permanent : X ⟶ Prop) . (∃(r : R) (x : X) . changing(r) ∧ refers(r, x) ∧ permanent(x)) ⟶ ¬(∀(r : R) (x : X) . refers(r, x) ⟶ permanent(x) ⟶ ¬changing(r))
~~~

**范围**　表象和对象各取自己的变换或持存谓词。此步未涉及对外物存在的全部证明。

## 从内经验的时间规定到外在事物

[AA III 23, III 191–192](<https://www.korpora.org/Kant/aa03/191.html>)

> setzt etwas Beharrliches in der Wahrnehmung voraus

康德说，内经验中的时间规定须以知觉中有某个持存者为前提。我自身在时间中的存在也要凭它才得到规定，因而他把这持存者置于我之外。

### 0231

推论　[`innerExperienceAndOuterPerception`](../../PhilosophyLean/KantCritiques.lean#L9098)

若已在知觉中给出了一个持存者，且这样的持存者不能在我之内，因而只能在我之外，就有一个处于我之外的被知觉的持存者。

~~~text
∀(X : 𝒰) (perceivedPermanent, inMe, outsideMe : X ⟶ Prop) . (∀(x : X) . perceivedPermanent(x) ⟶ ¬inMe(x)) ⟶ (∀(x : X) . perceivedPermanent(x) ∧ ¬inMe(x) ⟶ outsideMe(x)) ⟶ (∃(x : X) . perceivedPermanent(x)) ⟶ ∃(x : X) . perceivedPermanent(x) ∧ outsideMe(x)
~~~

**范围**　第一步时间规定的条件在此用存在前提承接。外在性须以排除内在持存参照为根据。

## 梦中表象的材料

[AA III 193](<https://www.korpora.org/Kant/aa03/193.html>)

> in Träumen sowohl als im Wahnsinn

再版驳斥的说明三指出，不能逐一断定一切外物的直观表象都包含相应对象的存在。梦与妄想中的想象仍取材于先前的外知觉。

### 0232

推论　[`materialsOfADream`](../../PhilosophyLean/KantCritiques.lean#L9108)

若梦中的形象取材于先前的外知觉，这种来源又以外经验为条件，则梦中形象有此来源，也以外经验为条件。

~~~text
∀(X : 𝒰) (dreamImage, derivesFromPriorPerception, presupposesOuterExperience : X ⟶ Prop) . (∀(x : X) . dreamImage(x) ⟶ derivesFromPriorPerception(x)) ⟶ (∀(x : X) . derivesFromPriorPerception(x) ⟶ presupposesOuterExperience(x)) ⟶ ∀(x : X) . dreamImage(x) ⟶ derivesFromPriorPerception(x) ∧ presupposesOuterExperience(x)
~~~

**范围**　原文由材料的来源说明外经验的一般条件，当前所见是否有实物对应仍须另行判定。

## 按因果法则认识实存的必然性

[A226–228，AA IV 150–151](<https://www.korpora.org/Kant/aa04/150.html>)

> das Dasein der Wirkungen aus gegebenen Ursachen

康德把由给定原因认识结果的实存这一推论限定在实体的状态上。他指出实体本身不能看成才发生的经验结果。

### 0233

推论　[`eventOnly`](../../PhilosophyLean/KantCritiques.lean#L9118)

若现实合乎形式许可、规律总保现实性，且每一规律后件都曾不在而后在，则有现实前件依法保证的后件在该情形现实、获许可，且不是一贯在场者。

~~~text
∀(X, W : 𝒰) (real, allowed : W → X → Prop) (law : X → X → Prop) (present : ℕ → X → Prop) . (∀(w : W) (x : X) . real(w, x) ⟶ allowed(w, x)) ⟶ (∀(x, y : X) . law(x, y) ⟶ Necessary(λ(w : W) . real(w, x) ⟶ real(w, y))) ⟶ (∀(x, y : X) . law(x, y) ⟶ (∃(i, j : ℕ) . i < j ∧ ¬present(i, y) ∧ present(j, y))) ⟶ (∀(w : W) (y : X) . GivenNecessity(real, law, w, y) ⟶ real(w, y) ∧ allowed(w, y) ∧ ¬Lasts(present, y))
~~~

**范围**　在场记录不随情形改变。应用限于事件这点靠第三前提。它已规定每个后件曾有缺席时刻。

## 有条件地必然与可能的范围

[A226–235，AA IV 150–154](<https://www.korpora.org/Kant/aa04/152.html>)

> einiges Mögliche ist wirklich

第三公设说明由已给实存循一般经验法则认识事件的必然性。康德随后问可能的领域是否大于现实的领域，并指出“有的可能者现实”这句话容易让人多读出另一句来。

### 0234

概念与条件　[`conversion`](../../PhilosophyLean/KantCritiques.lean#L9131)

若现实者皆可能，则存在某既可能又现实的对象，恰好当存在某现实对象。

~~~text
∀(X : 𝒰) (real, possible : X → Prop) . (∀(x : X) . real(x) ⟶ possible(x)) ⟶ ((∃(x : X) . possible(x) ∧ real(x)) ↔ (∃(x : X) . real(x)))
~~~

**范围**　由全称包含到特称肯定还需存在见证。未预设现实类非空。

### 0235

反例　[`equalFields`](../../PhilosophyLean/KantCritiques.lean#L9136)

可令现实者皆可能且确有现实的可能者，同时找不到可能却不现实者。

~~~text
∃(real, possible : 𝔹 → Prop) . (∀(x : 𝔹) . real(x) ⟶ possible(x)) ∧ (∃(x : 𝔹) . possible(x) ∧ real(x)) ∧ ¬(∃(x : 𝔹) . possible(x) ∧ ¬real(x))
~~~

**范围**　令两域相等即可。语用上“有的”易被听作“仅有一部分”，形式存在量词没有这层含义。

## 运动当时静止的可能性

[AA III 199](<https://www.korpora.org/Kant/aa03/199.html>)

> damals geruht hätte

再版附注说，物体先运动后静止，两者可以相继发生。要由相反状态的可能性证明先前运动的偶然性，须证明物体在当时本来也可以静止。

### 0236

推论　[`contingencyOfTheEarlierMotion`](../../PhilosophyLean/KantCritiques.lean#L9145)

若证明运动偶然须证当时本可静止，而这一点尚未证得，虽有先运动后静止的事实，运动的偶然性仍未由此证明。

~~~text
∀(laterRest, earlierMotion, proofOfContingency, establishesRestThen : Prop) . (proofOfContingency ⟶ establishesRestThen) ⟶ earlierMotion ⟶ laterRest ⟶ (¬establishesRestThen) ⟶ earlierMotion ∧ laterRest ∧ ¬proofOfContingency
~~~

**范围**　缺少当时可静止的证明是前提。未断定当时必然不能静止。

## 同一时刻处在不同位置的两滴水

[反思概念的歧义 A260–264，尤 A263–264，AA IV 171](<https://www.korpora.org/Kant/aa04/171.html>)

> zwei Tropfen Wasser

比较表象以前，应先反思它们属于哪种认识能力。康德让人从两滴水抽去一切内部差异。若对象作为感官对象给出，同一时刻位置有别就足以让我们计作两滴。

### 0237

例证　[`amphiboly`](../../PhilosophyLean/KantCritiques.lean#L527)

给定同一组标志和两个相异位置，便能在这两个位置各给出一项，二者都具有所给标志，标志完全相同而两项相异。

~~~text
∀(M, Place : 𝒰) (marks : M) (here, there : Place) . here ≠ there ⟶ (∃(x, y : M × Place) . π₁(x) = marks ∧ π₁(y) = marks ∧ π₂(x) = here ∧ π₂(y) = there ∧ π₁(x) = π₁(y) ∧ x ≠ y)
~~~

**范围**　位置在有序对的第二坐标，时间按同一背景处理。结论限于这样给出的感性对象，未直接否定关于纯知性对象的同一原则。

## 从判断中的绝对主词推及实体

[第一谬误推理 A348–350，AA IV 220–221，对照 B407–411](<https://www.korpora.org/Kant/aa04/220.html>)

> das absolute Subject unserer Urtheile

理性心理学从思想中总作主词的我，推向作为对象自在存在的主体。康德追问这里有无让实体范畴获得对象意义的直观。

### 0238

推论　[`paralogism`](../../PhilosophyLean/KantCritiques.lean#L537)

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

推论　[`externalA`](../../PhilosophyLean/KantCritiques.lean#L508)

只要确实知觉到一个属外的对象，就有一现实者具空间和时间形式。

~~~text
∀(R : 𝒰) (s : Sensibility(R)) (p : Perception(s)) . (∃(x : R) . perceived(p, x) ∧ outer(s, x)) ⟶ (∃(x : R) . Actual(p, x) ∧ spatial(s, x) ∧ temporal(s, x))
~~~

**范围**　从已有外知觉起步，现实按直接知觉取得。再版由自身存在的时间规定推到外物的证明见第 224、231 项。

## 引起争执来考察争执的对象

[AA III 291–292](<https://www.korpora.org/Kant/aa03/292.html>)

> die sceptische Methode

康德把让相反的论证充分展开、借此考察争执的对象是否只是幻象的做法称为怀疑的方法。他随即说明这种方法的研究目的。

### 0240

推论　[`theScepticalMethod`](../../PhilosophyLean/KantCritiques.lean#L9379)

若怀疑的方法引起争执、考察争执的对象，而且目的并非替某一方作有利裁决，则这三项规定落实在同一个程序上。

~~~text
∀(X : 𝒰) (scepticalMethod, occasionsConflict, examinesTheObject, aimsToFavourOneParty : X ⟶ Prop) . (∀(x : X) . scepticalMethod(x) ⟶ occasionsConflict(x)) ⟶ (∀(x : X) . scepticalMethod(x) ⟶ examinesTheObject(x)) ⟶ (∀(x : X) . scepticalMethod(x) ⟶ ¬aimsToFavourOneParty(x)) ⟶ ∀(x : X) . scepticalMethod(x) ⟶ occasionsConflict(x) ∧ examinesTheObject(x) ∧ ¬aimsToFavourOneParty(x)
~~~

**范围**　按康德的叙述把程序和目的合读。

## 正题从逐次综合论时间开端

[AA III 294](<https://www.korpora.org/Kant/aa03/294.html>)

> die Unendlichkeit einer Reihe

第一组正题先假定世界在时间中没有开端。这样，到给定时刻就已经有一个无限系列流逝。正题借逐次综合不能完成无限系列排除假定。

### 0241

推论　[`successionAndTheFirstThesis`](../../PhilosophyLean/KantCritiques.lean#L9269)

若无开端就须已有无限系列流逝，流逝完毕又要求逐次综合完成，而无限系列不允许以逐次综合完成，就不能承认世界无开端。

~~~text
∀(hasBeginning, infiniteSeriesElapsed, completedBySuccessiveSynthesis : Prop) . (¬hasBeginning ⟶ infiniteSeriesElapsed) ⟶ (infiniteSeriesElapsed ⟶ completedBySuccessiveSynthesis) ⟶ (infiniteSeriesElapsed ⟶ ¬completedBySuccessiveSynthesis) ⟶ ¬¬hasBeginning
~~~

**范围**　结论取正题排除无开端这一步。把已经流逝作为综合已经完成的根据单列为前提。

## 正题注中的无限概念

[AA III 294, 298](<https://www.korpora.org/Kant/aa03/298.html>)

> die successive Synthesis der Einheit

康德在正题注中说明，先验意义的无限关乎单位的逐次综合能否完成。数学的说法还牵涉所取的单位及数的比较。

### 0242

推论　[`infinityOfASeries`](../../PhilosophyLean/KantCritiques.lean#L9278)

若无限排除了逐次综合的可完成性，已经完成又以可完成为条件，则无限系列的这种综合不会已经完成。

~~~text
∀(X : 𝒰) (infiniteSeries, canFinishSynthesis, alreadyCompleted : X ⟶ Prop) . (∀(x : X) . infiniteSeries(x) ⟶ ¬canFinishSynthesis(x)) ⟶ (∀(x : X) . alreadyCompleted(x) ⟶ canFinishSynthesis(x)) ⟶ ∀(x : X) . infiniteSeries(x) ⟶ ¬alreadyCompleted(x)
~~~

**范围**　两项前提中的完成都限于逐次综合。

## 界限与整体的直观

[AA III 294](<https://www.korpora.org/Kant/aa03/294.html>)

> die Grenzen bestimmen schon die Vollständigkeit

正题注说，一个量虽尚未定出大小，若被界限所包围，仍可把它直观为整体。界限排除了再多出来的部分，因而已规定整体的完整性。

### 0243

推论　[`aWholeGivenThroughLimits`](../../PhilosophyLean/KantCritiques.lean#L9287)

若界限排除了超出界限而仍计入整体的部分，由此已能规定完整性，那么被界限所围的量便既排除了这类增加，也已确定完整性。

~~~text
∀(X : 𝒰) (enclosedByLimits, excludesAnythingFurther, completenessDetermined : X ⟶ Prop) . (∀(x : X) . enclosedByLimits(x) ⟶ excludesAnythingFurther(x)) ⟶ (∀(x : X) . excludesAnythingFurther(x) ⟶ completenessDetermined(x)) ⟶ ∀(x : X) . enclosedByLimits(x) ⟶ excludesAnythingFurther(x) ∧ completenessDetermined(x)
~~~

**范围**　界限规定整体，尚未测定量的大小。

## 正题对空间中无限集合的论证

[AA III 294, 296, 298](<https://www.korpora.org/Kant/aa03/296.html>)

> ein unendliches Aggregat wirklicher Dinge

空间上的杂多可以同时给出。正题说，若无界限使整体在直观中直接呈现，要把这样的无限集合想作给定整体，就得把诸部分的逐次综合想作已经完成。

### 0244

推论　[`theSpatialPartOfTheThesis`](../../PhilosophyLean/KantCritiques.lean#L9297)

若要把无限集合当作给定整体就得表象综合完成，这一表象要求完成可能，无限性却排斥完成，那么无限集合便不能作为整体给出。

~~~text
∀(infiniteAggregate, givenAsWhole, completionRepresented, completionPossible : Prop) . (infiniteAggregate ∧ givenAsWhole ⟶ completionRepresented) ⟶ (completionRepresented ⟶ completionPossible) ⟶ (infiniteAggregate ⟶ ¬completionPossible) ⟶ infiniteAggregate ⟶ ¬givenAsWhole
~~~

**范围**　这是正题中关于世界所占空间的论证，把表象完成所需的条件单列。

## 反题以空时间各部分无差别排除开端

[第一组反题 A427、433，AA III 295、299](<https://www.korpora.org/Kant/aa03/295.html>)

> eine leere Zeit

反题把开端理解为世界尚不存在的一段时间之后才有世界。空时间各部分本身没有让存在优先于不存在的区别条件。这里把这样的条件记作开端所需的充分标志。

### 0245

推论　[`temporalAntithesis`](../../PhilosophyLean/KantCritiques.lean#L9311)

任取时刻 t，若此前世界始终不存在，t 的条件就和每个更早时刻相同。又设世界每次开始时都有依这些条件而定、足以保证它存在的标志。由此推出世界没有这样的开端。

~~~text
∀(T, K : 𝒰) (prior : T → T → Prop) (world : T → Prop) (conditions : T → K) . (∀(u, t : T) . prior(u, t) ⟶ (∀(v : T) . prior(v, t) ⟶ ¬world(v)) ⟶ conditions(t) = conditions(u)) ⟶ (∀(t : T) . Begins(prior, world, t) ⟶ HasGround(conditions, world, t)) ⟶ ¬(∃(t : T) . Begins(prior, world, t))
~~~

**范围**　称 t 为开端，须在 t 有世界，有比 t 早的时刻，且更早时刻一概没有世界。第一项前提只看此前，全空的时刻即便当下仍没有世界也在范围内。若有开端，把充分标志移到更早时刻便会冲突。

## 空时间中没有区别条件

[AA III 295](<https://www.korpora.org/Kant/aa03/295.html>)

> unterscheidende Bedingung des Daseins

反题说空时间的任一部分本身都没有让存在有别于不存在的条件。康德用这一点排除世界在这样一段时间之后发生。

### 0246

推论　[`noDistinguishingConditionInEmptyTime`](../../PhilosophyLean/KantCritiques.lean#L9323)

若空时间各部分本身没有使存在优先于不存在的条件，而在某一部分开始又须有这种区别条件，就不能在空时间的任一部分如此开始。

~~~text
∀(X : 𝒰) (partOfEmptyTime, distinguishesExistence, beginningHere : X ⟶ Prop) . (∀(x : X) . partOfEmptyTime(x) ⟶ ¬distinguishesExistence(x)) ⟶ (∀(x : X) . beginningHere(x) ⟶ distinguishesExistence(x)) ⟶ ∀(x : X) . partOfEmptyTime(x) ⟶ ¬beginningHere(x)
~~~

**范围**　这里取反题关于空时间的论据。

## 世界的开端所要求的在先时间

[AA III 295](<https://www.korpora.org/Kant/aa03/295.html>)

> darin das Ding nicht ist

反题把开端解释为一种存在，在它之前有一段所论之物尚不存在的时间。用于世界整体，就会有世界尚不存在的空时间。在空时间中，各部分没有任何使存在优于不存在的区别条件，因而无物能在其中发生。康德仍允许世界中的事物系列有开端。

### 0247

推论　[`aBeginningOfTheWorld`](../../PhilosophyLean/KantCritiques.lean#L9333)

若世界的开端要求先有世界尚不存在的时间，因而先有空时间，而空时间没有使某一部分适于发生的区别条件，世界的发生又需要这种条件，就推得世界没有时间上的开端。

~~~text
∀(beginningOfWorld, precedingTimeWithoutWorld, emptyTimeBeforeWorld, distinguishingCondition : Prop) . (beginningOfWorld ⟶ precedingTimeWithoutWorld) ⟶ (precedingTimeWithoutWorld ⟶ emptyTimeBeforeWorld) ⟶ (emptyTimeBeforeWorld ⟶ ¬distinguishingCondition) ⟶ (beginningOfWorld ⟶ distinguishingCondition) ⟶ ¬beginningOfWorld
~~~

**范围**　第一组二律背反反题的时间论证。这里把空时间中不能发生的理由分为两项前提，结论所论的是世界整体。

## 外部界限、内部距离和世界运动

[A427、429 注、431、433 续注，AA III 295、297、299](<https://www.korpora.org/Kant/aa03/297.html>)

> Bewegung oder Ruhe der Welt

康德讨论世界与空空间的关系时，考察以空空间规定世界的外界以及把整个世界设想为相对于空空间运动或静止的困难。续注另谈世界内部留空的情况。

### 0248

推论　[`externalLimit`](../../PhilosophyLean/KantCritiques.lean#L9342)

若能直观的都属于世界，凡能充当界限的又都须能直观，就不存在既在世界之外又能充当界限的项。

~~~text
∀(X : 𝒰) (member, seen, bounds : X → Prop) . (∀(x : X) . seen(x) ⟶ member(x)) ⟶ (∀(x : X) . bounds(x) ⟶ seen(x)) ⟶ ¬(∃(x : X) . ¬member(x) ∧ bounds(x))
~~~

**范围**　排除世界外另一个可直观的限物，尚未给出内部距离有无上界。

## 现象所限定的世界内部空处

[AA III 299](<https://www.korpora.org/Kant/aa03/299.html>)

> derjenige innerhalb der Welt

反题注说，受现象限定的世界内部空处至少不与先验原理矛盾，因而在这方面可以容许。康德随即保留对它的可能性的判断。

### 0249

推论　[`emptySpaceWithinTheWorld`](../../PhilosophyLean/KantCritiques.lean#L9350)

若世界内部的空处不与先验原理矛盾，由此可在这个限度内容许，则该设想既相容，也在这方面可被容许。

~~~text
∀(X : 𝒰) (internalEmptySpace, consistentWithPrinciples, admissibleInThisRespect : X ⟶ Prop) . (∀(x : X) . internalEmptySpace(x) ⟶ consistentWithPrinciples(x)) ⟶ (∀(x : X) . consistentWithPrinciples(x) ⟶ admissibleInThisRespect(x)) ⟶ ∀(x : X) . internalEmptySpace(x) ⟶ consistentWithPrinciples(x) ∧ admissibleInThisRespect(x)
~~~

**范围**　康德在注中把容许的范围限定在与先验原理的关系上，保留了对可能性的判断。

## 世界相对于无穷空空间的运动或静止

[AA III 297](<https://www.korpora.org/Kant/aa03/297.html>)

> Bewegung oder Ruhe der Welt

康德在反题注中说明，把空间放在一切现象之外再来规定世界相对于它的运动或静止，就使关系本身成了不可能知觉到的东西。

### 0250

推论　[`motionRelativeToEmptySpace`](../../PhilosophyLean/KantCritiques.lean#L9360)

若这里所说世界的运动或静止都以无穷空空间为参照，而这样的关系不可能被知觉，那么无论取其中哪一规定，所取关系都以空空间为参照且不可知觉。

~~~text
∀(X : 𝒰) (motionOfTheWorld, restOfTheWorld, relativeToEmptySpace, perceivable : X ⟶ Prop) . (∀(x : X) . motionOfTheWorld(x) ∨ restOfTheWorld(x) ⟶ relativeToEmptySpace(x)) ⟶ (∀(x : X) . relativeToEmptySpace(x) ⟶ ¬perceivable(x)) ⟶ ∀(x : X) . motionOfTheWorld(x) ∨ restOfTheWorld(x) ⟶ relativeToEmptySpace(x) ∧ ¬perceivable(x)
~~~

**范围**　限于用一切现象以外的空空间来规定世界整体的情形。

## 从现象到现象的推进

[AA III 357](<https://www.korpora.org/Kant/aa03/357.html>)

> der Fortschritt von Erscheinungen zu Erscheinungen

康德注明，原理要求从现象向现象推进。它并未规定某一类现象的追溯必须永不停下。他提到沿祖先上溯，也提到寻找更远的太阳。

### 0251

推论　[`theRegressFromAppearanceToAppearance`](../../PhilosophyLean/KantCritiques.lean#L9370)

若命令永远追溯祖先就是命令在同类现象内无止境地推进，而原理并未下达这类命令，那么给定从现象到现象继续推进的要求，仍没有永远追溯祖先的要求。

~~~text
∀(continueThroughAppearances, prescribedUnendingSingleKind, prescribedEndlessAncestry : Prop) . (prescribedEndlessAncestry ⟶ prescribedUnendingSingleKind) ⟶ (¬prescribedUnendingSingleKind) ⟶ continueThroughAppearances ⟶ continueThroughAppearances ∧ ¬prescribedEndlessAncestry
~~~

**范围**　否定的是特定命令，未断言实际有第一对祖先。

## 回溯的规则与预先给定的全体

[A508–524，尤 A521 注，AA III 350–358](<https://www.korpora.org/Kant/aa03/357.html>)

> in einer Reihe von Voreltern

康德把从现象向现象继续回溯规定为经验的规则。以下把规则用于回溯所达的每一项，按给定的步数逐次取出经历这些步骤后能达到的项。

### 0252

推论　[`indefinite`](../../PhilosophyLean/KantCritiques.lean#L551)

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

推论　[`division`](../../PhilosophyLean/KantCritiques.lean#L562)

若整体在所考察范围内，细分不越出该范围，且每个内部项都还有分项，那么任取步数都能从整体分到一个仍在内部、还可再分的项。

~~~text
∀(X : 𝒰) (inside : X → Prop) (sub : X → X → Prop) (whole : X) . inside(whole) ⟶ (∀(x, y : X) . inside(x) ⟶ sub(x, y) ⟶ inside(y)) ⟶ (∀(x : X) . inside(x) ⟶ (∃(y : X) . sub(x, y))) ⟶ (∀(n : ℕ) . ∃(y : X) . Steps(sub, whole, n, y) ∧ inside(y) ∧ (∃(z : X) . sub(y, z)))
~~~

**范围**　关系未另保证严格缩小、分项彼此不同或穷尽原项。不能仅凭此式数出无限多个实际部分。

## 同一行动的自然必然性和自由

[AA III 376–377](<https://www.korpora.org/Kant/aa03/377.html>)

> in einer und derselben Handlung

第三组冲突的解决只需说明自然的法则不妨碍就另一类条件考察同一行动的自由。康德在结尾明确限定了所达到的结论。

### 0254

推论　[`natureAndFreedomInOneAction`](../../PhilosophyLean/KantCritiques.lean#L613)

若同一行动在自然必然性之外可就另一类条件来考察就使自然法则不排斥自由，则给定一个能如此考察的行动，在这个行动上就兼有自然必然性、另一类条件的关联和自然法则对自由的不排斥。

~~~text
∀(X : 𝒰) (naturalNecessity, differentKindOfCondition, naturalLawPrecludesFreedom : X ⟶ Prop) . (∀(x : X) . naturalNecessity(x) ∧ differentKindOfCondition(x) ⟶ ¬naturalLawPrecludesFreedom(x)) ⟶ (∃(x : X) . naturalNecessity(x) ∧ differentKindOfCondition(x)) ⟶ ∃(x : X) . naturalNecessity(x) ∧ differentKindOfCondition(x) ∧ ¬naturalLawPrecludesFreedom(x)
~~~

**范围**　见证是可作这种考察的行动。结论限于没有冲突，康德在这里未证明自由的现实性或实在可能性。

## 第四组冲突中存在的条件

[AA III 378–379](<https://www.korpora.org/Kant/aa03/379.html>)

> die ganze Reihe in irgend einem intelligibelen Wesen

本节所考察的是可变者在存在上的条件。经验系列中须尽可能寻求每个实存的经验条件。康德同时保留以理知者为整个系列的根据这一想法。

### 0255

推论　[`empiricalConditionsAndTheSeriesAsAWhole`](../../PhilosophyLean/KantCritiques.lean#L602)

若经验规则要求继续寻找条件，这一要求排除把系列中的一项立作绝对独立者，而规则又未排除整个系列以理知者为根据，三项限定就同时成立。

~~~text
∀(searchForEmpiricalConditions, positsIndependentMember, excludesIntelligibleGroundOfWhole : Prop) . (searchForEmpiricalConditions ⟶ ¬positsIndependentMember) ⟶ searchForEmpiricalConditions ⟶ (¬excludesIntelligibleGroundOfWhole) ⟶ searchForEmpiricalConditions ∧ ¬positsIndependentMember ∧ ¬excludesIntelligibleGroundOfWhole
~~~

**范围**　后一项是独立前提。此处未由经验追溯证明一个必然者存在。

## 时间顺序和有限步回溯的一例

[技术例，参 AA III 349、356–357](<https://www.korpora.org/Kant/aa03/349.html>)

> den Regressus in der Reihe der Bedingungen

康德说继续在条件系列中回溯是给知性的任务。本例另用自然数把先前状态依次编号，合并检验有关综合和回溯的定义。

### 0256

例证　[`chronologyModel`](../../PhilosophyLean/KantCritiques.lean#L669)

在给定倒排的记录中，每一项都有事件经验和客观次序，从任一项都可按规定回溯任意有限步。

~~~text
(∀(n : ℕ) . Experience(recordOfPast, history, n)) ∧ (∀(n : ℕ) . ObjectiveOrder(earlierState, n)) ∧ (∀(n, d : ℕ) . ∃(j : ℕ) . Steps(Prior(earlierState), n, d, j))
~~~

**范围**　合在同一记录里展示演绎与因果回溯能同时满足。没有为记录之外的根据下断言。

## 一百塔勒的概念和财产状况

[AA III 401](<https://www.korpora.org/Kant/aa03/401.html>)

> Hundert wirkliche Thaler

一百现实的塔勒若比所想的一百塔勒多含一项规定，原概念就没有完整表达其对象。康德还说，现实具有这笔钱却使自己的财产状况有所增加。

### 0257

推论　[`aHundredThalers`](../../PhilosophyLean/KantCritiques.lean#L682)

若所思的一百塔勒另有概念没有的规定就表明概念不充分，则给定概念充分和财产增加两项事实，便可同时断定一百塔勒本身没有多出规定，财产状况却有增加。

~~~text
∀(conceptAdequate, additionalDetermination, fortuneIncreased : Prop) . (additionalDetermination ⟶ ¬conceptAdequate) ⟶ conceptAdequate ⟶ fortuneIncreased ⟶ ¬additionalDetermination ∧ fortuneIncreased
~~~

**范围**　财产增加是康德另给的说明，未由概念充分性推出。

## 宇宙论证明中的换位

[A603–607，AA III 405–407](<https://www.korpora.org/Kant/aa03/406.html>)

> per accidens umkehren

从有某物存在上溯至绝对必然者，论证还要把必然者认作最实在者。康德考察「每个必然者都是最实在者」的换位，继而说明，从有些最实在者推到全体，所据是彼此毫无区别。这里用唯一性重构这一步。

### 0258

推论　[`cosmologicalConversion`](../../PhilosophyLean/KantCritiques.lean#L691)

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

校读　[`architectLimit`](../../PhilosophyLean/KantCritiques.lean#L700)

若已给一种未被制作的材料，且确有东西被赋形，就既有赋形的实例，又并非一切都被制作。

~~~text
∀(X : 𝒰) (formed, made : X → Prop) (material : X) . ¬made(material) ⟶ (∃(x : X) . formed(x)) ⟶ (∃(x : X) . formed(x)) ∧ ¬(∀(x : X) . made(x))
~~~

**范围**　“有未制材料”直接写入前提，因而只演算一种设想的后果。连建筑师的存在也未由此推出。

## 理性论战中相反主张共用的根据

[方法论 A738–742、782–783，AA III 484 以下及证明的训练](<https://www.korpora.org/Kant/aa03/484.html>)

> ihres polemischen Gebrauchs

康德要求理性的一切工作经受批判，在论战中也要公开检查相反主张的根据。这里另用肯定前件构成的推理树检查一组共用前提所能推出的结论。

### 0260

推论　[`polemic`](../../PhilosophyLean/KantCritiques.lean#L722)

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

校读　[`canon`](../../PhilosophyLean/KantCritiques.lean#L734)

若起点满足全部沿关系保真的基础前提，可及处有一个反例，另有给定的实践根据，则按模型属于信而不属于知。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(q : W → Prop) (other : W) . r(w, other) ⟶ ¬q(other) ⟶ (∀(practical : Prop) . practical ⟶ Faith(practical, Argument(base, q)) ∧ ¬Knowledge(practical, Argument(base, q)))))
~~~

**范围**　主观充分由实践前提给出。客观充分仅用能否在此系统证明来表示，对不足的自觉没有单独编码。

## 理念规定系统的范围和各部分的位置

[AA III 538–539](<https://www.korpora.org/Kant/aa03/538.html>)

> die Einheit der mannigfaltigen Erkenntnisse

系统是在一个理念之下的多种知识的统一。作为整体形式的理性概念，理念先天地规定杂多的范围和各部分彼此的位置。目的的统一还使人能够由已知部分察觉另一些部分的缺失。

### 0262

推论　[`extentAndPositionInASystem`](../../PhilosophyLean/KantCritiques.lean#L745)

若系统在一个理念下统一各种知识，该理念又先天地规定范围和部分间的位置，那么在这个系统里，理念下的统一、范围的规定和位置的规定一并成立。

~~~text
∀(X : 𝒰) (system, underOneIdea, extentDetermined, positionsDetermined : X ⟶ Prop) . (∀(x : X) . system(x) ⟶ underOneIdea(x)) ⟶ (∀(x : X) . underOneIdea(x) ⟶ extentDetermined(x)) ⟶ (∀(x : X) . underOneIdea(x) ⟶ positionsDetermined(x)) ⟶ ∀(x : X) . system(x) ⟶ underOneIdea(x) ∧ extentDetermined(x) ∧ positionsDetermined(x)
~~~

**范围**　各谓词都就同一理念来读，规定范围和位置这两个谓词包含先天性，未另给理念变量和模态算子。

## 纯粹理性史末尾的批判道路

[A852–856，AA III 549–552](<https://www.korpora.org/Kant/aa03/552.html>)

> Der kritische Weg ist allein noch offen

末段列举独断和怀疑两种科学方法，随即断言只有批判之路还开着。下文把已列方法能穷尽备选办法当作重构的前提，检验从旧路不通到批判之路唯一的一步。

### 0263

概念与条件　[`onlyCritical`](../../PhilosophyLean/KantCritiques.lean#L8323)

给定所试诸路皆已闭、至少一条批判之路可行，则凡可行者皆属批判，恰好当每一可行者都在已试或批判这两类之内。

~~~text
∀(X : 𝒰) (tried, available, critical : X → Prop) . (∀(x : X) . tried(x) ⟶ ¬available(x)) ⟶ (∃(x : X) . available(x) ∧ critical(x)) ⟶ (leftOpen(tried, available, critical) ↔ (∀(x : X) . available(x) ⟶ tried(x) ∨ critical(x)))
~~~

**范围**　所谓“只剩”含有可行者存在，却没有要求只有一条具体的路。旧路皆闭及分类覆盖不能由结语自证。

## 从已有知觉起算的最小范围

[重查 A219–226、B266–273，尤 AA IV 149](<https://www.korpora.org/Kant/aa04/149.html>)

> vor der Wahrnehmung des Dinges

就要认识其存在的这个对象而言，判断可以先于直接知觉。推断仍从现实知觉出发，按照经验类比前行。下项把这种联系表示为沿给定关系有限步可达，允许零步，检验相应范围的最小性。

### 0264

概念与条件　[`leastExtension`](../../PhilosophyLean/KantCritiques.lean#L8084) · [C03](../../READINGS.md#c03)

从给定起点沿指定关系有限步到达的范围包括全部起点，随关系再走一步仍在里面，而且被任何同时满足这两项的范围包含。

~~~text
∀(X : 𝒰) (start : X → Prop) (edge : X → X → Prop) . (∀(x : X) . start(x) ⟶ reached(start, edge, x)) ∧ (∀(x, y : X) . reached(start, edge, x) ⟶ edge(x, y) ⟶ reached(start, edge, y)) ∧ (∀(q : X → Prop) . (∀(x : X) . start(x) ⟶ q(x)) ⟶ (∀(x, y : X) . q(x) ⟶ edge(x, y) ⟶ q(y)) ⟶ (∀(x : X) . reached(start, edge, x) ⟶ q(x)))
~~~

**范围**　零步也算。最小性依赖给定的起点与边，不能据此授权任意一条推断。

### 0265

推论　[`meetActual`](../../PhilosophyLean/KantCritiques.lean#L8099) · [C04](../../READINGS.md#c04)

若许可路径恰是指定关系上的有限步可达，那么按直接知觉或经路径规定的现实者，恰是从知觉项有限步可达的那些项。

~~~text
∀(X : 𝒰) (s : Sensibility(X)) (p : Perception(s)) (edge : X → X → Prop) . (∀(y, x : X) . path(p, y, x) ↔ (∃(n : ℕ) . Steps(edge, y, n, x))) ⟶ (∀(x : X) . Actual(p, x) ↔ reached(perceived(p), edge, x))
~~~

**范围**　假设把路径本身同有限链双向对应。直接所见在右边由零步保留。

## 外经验与内经验的时间规定

[AA III 192–193](<https://www.korpora.org/Kant/aa03/192.html>)

> Bestimmung derselben in der Zeit

康德说「我在」的表象直接包含主体存在。但要成为内经验，还要在内直观中按照时间规定主体，而这一步要求外部对象。

### 0266

推论　[`outerExperienceAndInnerDetermination`](../../PhilosophyLean/KantCritiques.lean#L8123)

若内经验须在时间中规定主体，而这种规定又要求外部对象，那么内经验就既要求时间规定，也要求外部对象。

~~~text
∀(X : 𝒰) (innerExperience, subjectDeterminedInTime, requiresOuterObjects : X ⟶ Prop) . (∀(x : X) . innerExperience(x) ⟶ subjectDeterminedInTime(x)) ⟶ (∀(x : X) . subjectDeterminedInTime(x) ⟶ requiresOuterObjects(x)) ⟶ ∀(x : X) . innerExperience(x) ⟶ subjectDeterminedInTime(x) ∧ requiresOuterObjects(x)
~~~

**范围**　康德把「我在」所表达的存在意识同存在的时间规定分别说明。

## 「我」作为智性的表象

[AA III 193](<https://www.korpora.org/Kant/aa03/193.html>)

> eine bloß intellectuelle Vorstellung

第二条说明把「我」称作思维主体自发性的智性表象。这个表象缺乏能在内感官中用作持存参照的直观谓词。

### 0267

推论　[`theIntellectualRepresentationI`](../../PhilosophyLean/KantCritiques.lean#L8132)

若充当持存参照须有相应直观谓词，这又要求「我」的表象是直观，则给定该表象不是直观，它就既没有这种谓词，也不能充当所需的参照。

~~~text
∀(representationIIsIntuition, hasPermanentIntuitivePredicate, servesAsCorrelate : Prop) . (servesAsCorrelate ⟶ hasPermanentIntuitivePredicate) ⟶ (hasPermanentIntuitivePredicate ⟶ representationIIsIntuition) ⟶ (¬representationIIsIntuition) ⟶ ¬hasPermanentIntuitivePredicate ∧ ¬servesAsCorrelate
~~~

**范围**　这里的参照专为规定内感官中的时间而设。

## 对个别经验的检验

[AA III 193](<https://www.korpora.org/Kant/aa03/193.html>)

> Kriterien aller wirklichen Erfahrung

康德把证明所及限定为内经验一般以外经验一般为条件。要判断某次以为的经验有无实物对应，还须依它的特殊规定和现实经验的标准来判别。

### 0268

推论　[`criteriaOfActualExperience`](../../PhilosophyLean/KantCritiques.lean#L8142)

若判断某次经验须考察它的特殊规定，并与一切现实经验的标准相比，那么漏掉其中任一项，便还未满足这次判别的条件。

~~~text
∀(X : 𝒰) (warrantedParticularJudgment, attendsToDeterminations, usesCriteria : X ⟶ Prop) . (∀(x : X) . warrantedParticularJudgment(x) ⟶ attendsToDeterminations(x)) ⟶ (∀(x : X) . warrantedParticularJudgment(x) ⟶ usesCriteria(x)) ⟶ ∀(x : X) . ¬attendsToDeterminations(x) ∨ ¬usesCriteria(x) ⟶ ¬warrantedParticularJudgment(x)
~~~

**范围**　判断对象是某次所称的经验。缺少判断根据未被写作对象不存在。

## 在知觉该物之前已能认识它的存在

[AA IV 149](<https://www.korpora.org/Kant/aa04/149.html>)

> vor der Wahrnehmung des Dinges

康德说，在知觉该物以前，已可相对地先天地认识它的存在。这须以另一个现实知觉为起点，凭经验类比所规定的联系，在可能知觉的系列里走到它。

### 0269

推论　[`comparativeApriority`](../../PhilosophyLean/KantCritiques.lean#L8113)

若在知觉该物之前认识它的存在须有经验类比所规定的联系，而这联系以现实知觉为起点，那么这种先行认识便兼有二者。

~~~text
∀(X : 𝒰) (recognizedInAdvance, linkedToPerception, actualStartingPerception : X ⟶ Prop) . (∀(x : X) . recognizedInAdvance(x) ⟶ linkedToPerception(x)) ⟶ (∀(x : X) . linkedToPerception(x) ⟶ actualStartingPerception(x)) ⟶ ∀(x : X) . recognizedInAdvance(x) ⟶ linkedToPerception(x) ∧ actualStartingPerception(x)
~~~

**范围**　「在先」就所要认识的事物本身的知觉说，起点的现实知觉已在先给出。

## 第三公设把实存的必然性限于受因果规定的状态

[A226–229、B279–282，AA IV 150–151](<https://www.korpora.org/Kant/aa04/150.html>)

> die materiale Nothwendigkeit

公设涉及实存的必然性，所用根据是同别的已给实存的经验联系。康德再把这一推断落到原因所生的结果，即实体的状态。

### 0270

推论　[`conditionalEffects`](../../PhilosophyLean/KantCritiques.lean#L8153)

若现实均合许可，规律在各处都保全现实，规律的后件都属于发生者，实体本身又不属发生者，那么有现实前件依法保证的项在该处现实、获许可且不是实体。

~~~text
∀(W, X : 𝒰) (real, allowed : W → X → Prop) (law : X → X → Prop) (occurs, substance : X → Prop) . (∀(w : W) (x : X) . real(w, x) ⟶ allowed(w, x)) ⟶ (∀(x, y : X) . law(x, y) ⟶ Necessary(λ(w : W) . real(w, x) ⟶ real(w, y))) ⟶ (∀(x, y : X) . law(x, y) ⟶ occurs(y)) ⟶ (∀(y : X) . substance(y) ⟶ ¬occurs(y)) ⟶ (∀(w : W) (y : X) . GivenNecessity(real, law, w, y) ⟶ real(w, y) ∧ allowed(w, y) ∧ ¬substance(y))
~~~

**范围**　实体同发生者不相交及后件的种类由两个输入共同限定。论及条件所定的效果，未宣称没有实体。

## 运动和静止的相继相容

[AA III 199](<https://www.korpora.org/Kant/aa03/199.html>)

> beide Gegentheile gar wohl mit einander bestehen

康德说后来静止与先前运动完全可以并存。先后两个时刻的相反状态不能充当运动当时可能静止的证据。

### 0271

推论　[`successionOfMotionAndRest`](../../PhilosophyLean/KantCritiques.lean#L8185)

若运动时不静止，给定一个先运动后静止的过程，就有先一时刻在运动而未静止，后一时刻静止。

~~~text
∀(Time : 𝒰) (earlier : Time ⟶ Time ⟶ Prop) (moves, rests : Time ⟶ Prop) . (∀(t : Time) . moves(t) ⟶ ¬rests(t)) ⟶ (∃(t u : Time) . earlier(t, u) ∧ moves(t) ∧ rests(u)) ⟶ ∃(t u : Time) . earlier(t, u) ∧ moves(t) ∧ ¬rests(t) ∧ rests(u)
~~~

**范围**　谓词只表示各时刻的实际状态。证明先前运动偶然所需的可能性条件见第 236 项。

## 「一切现实者都可能」的特称换位

[AA IV 152](<https://www.korpora.org/Kant/aa04/152.html>)

> Alles Wirkliche ist möglich

康德先由一切现实者都可能换位为有的可能者是现实的。这里把推论用到的现实者单独作见证列出。

### 0272

推论　[`theParticularConverse`](../../PhilosophyLean/KantCritiques.lean#L8167)

若所有现实者都是可能的，而且确有一项现实者，则有的可能者是现实的。

~~~text
∀(X : 𝒰) (actual, possible : X ⟶ Prop) . (∀(x : X) . actual(x) ⟶ possible(x)) ⟶ (∃(x : X) . actual(x)) ⟶ ∃(x : X) . possible(x) ∧ actual(x)
~~~

**范围**　用同一项见证完成特称换位。第 234 项还给出了反向的存在推论。

## 随经验法则与知觉相连的事物

[AA IV 152–153](<https://www.korpora.org/Kant/aa04/153.html>)

> nach empirischen Gesetzen verknüpft

康德追究从可能到现实所增加的东西，指出就知性而言，在与经验形式条件相合以外，还须同某个知觉相连。即使没有直接知觉该物，这种经验联系也足以给出现实性。

### 0273

推论　[`whatIsConnectedByEmpiricalLaws`](../../PhilosophyLean/KantCritiques.lean#L8176)

若按经验法则同知觉相联就足以判为现实，那么与知觉如此相联却未被直接知觉的事物仍是现实的。

~~~text
∀(X : 𝒰) (linkedToPerception, directlyPerceived, actual : X ⟶ Prop) . (∀(x : X) . linkedToPerception(x) ⟶ actual(x)) ⟶ ∀(x : X) . linkedToPerception(x) ∧ ¬directlyPerceived(x) ⟶ actual(x) ∧ ¬directlyPerceived(x)
~~~

**范围**　联系本身已限定为按经验法则建立的联系。

## 理性推论的关系形式和灵魂、世界、上帝三个理念

[A333–340，AA IV 211–215](<https://www.korpora.org/Kant/aa04/212.html>)

> transscendentalen Seelenlehre

康德依无条件的综合统一，分别从思维主体、现象的条件系列、一般思想对象的规定说到灵魂、世界和上帝的理念。这里把经由判断关系和范畴所达到的结果同理念的分类逐项核对。

### 0274

概念与条件　[`pairing`](../../PhilosophyLean/KantCritiques.lean#L8217)

按给定表，从三个出发点经判断关系、范畴再映到理念，逐项等于直接取其完成项。

~~~text
∀(p : Pole) . arise(category(relational(p))) = some(completion(p))
~~~

**范围**　三条路径的终点预先写进表里，逐项化简验证一致。理念何以由理性活动生出，还要回读推论形式。

## 现象的条件系列及其统一

[AA IV 211–212](<https://www.korpora.org/Kant/aa04/211.html>)

> die absolute Einheit der Reihe der Bedingungen der Erscheinung

康德依条件的无条件综合统一把先验理念分为三类。第二类涉及现象的条件系列的绝对统一。现象的总和即世界，是宇宙论的对象。

### 0275

推论　[`unityOfTheSeriesOfConditions`](../../PhilosophyLean/KantCritiques.lean#L8222)

若第二类理念涉及现象的条件系列的绝对统一，而这样的统一指向作为现象总和的世界，那么这一类理念就兼有上述统一和对象规定。

~~~text
∀(X : 𝒰) (secondClassIdea, unityOfConditionsOfAppearance, worldAsObject : X ⟶ Prop) . (∀(x : X) . secondClassIdea(x) ⟶ unityOfConditionsOfAppearance(x)) ⟶ (∀(x : X) . unityOfConditionsOfAppearance(x) ⟶ worldAsObject(x)) ⟶ ∀(x : X) . secondClassIdea(x) ⟶ unityOfConditionsOfAppearance(x) ∧ worldAsObject(x)
~~~

**范围**　依原文对宇宙论对象的规定给出第二步。

## 神学理念所指的最高条件

[AA IV 212](<https://www.korpora.org/Kant/aa04/212.html>)

> das Wesen aller Wesen

在说明第三类理念时，康德从一般思维的一切对象转到包含一切可思者之可能性的最高条件者，称它为神学的对象。

### 0276

推论　[`theHighestConditionOfWhatCanBeThought`](../../PhilosophyLean/KantCritiques.lean#L8232)

若包含一切可思者的可能性的最高条件者就是一切存在者的存在者，后者又是神学的对象，那么这两项规定可同时用于前者。

~~~text
∀(X : 𝒰) (containsHighestCondition, beingOfAllBeings, objectOfTheology : X ⟶ Prop) . (∀(x : X) . containsHighestCondition(x) ⟶ beingOfAllBeings(x)) ⟶ (∀(x : X) . beingOfAllBeings(x) ⟶ objectOfTheology(x)) ⟶ ∀(x : X) . containsHighestCondition(x) ⟶ beingOfAllBeings(x) ∧ objectOfTheology(x)
~~~

**范围**　这里只有关于理念对象的规定，未断言存在实例。

## 分给不同主体的诗句中的词

[AA IV 222](<https://www.korpora.org/Kant/aa04/222.html>)

> die einzelne Wörter eines Verses

第二谬误推理以分给不同主体的诗句中的各个词说明，若诸表象就这样分散在不同主体间，它们没有构成一个完整的思想。康德接着审查这个论证的根据。

### 0277

推论　[`wordsOfAVerse`](../../PhilosophyLean/KantCritiques.lean#L8242)

若一句诗中每个词各有人想到，而每个主体都至少有一词未想到，那么各词虽都有人想到，却没有一个主体想到所有词。

~~~text
∀(Word, Subject : 𝒰) (thinks : Subject ⟶ Word ⟶ Prop) . (∀(w : Word) . ∃(s : Subject) . thinks(s, w)) ⟶ (∀(s : Subject) . ∃(w : Word) . ¬thinks(s, w)) ⟶ (∀(w : Word) . ∃(s : Subject) . thinks(s, w)) ∧ ¬(∃(s : Subject) . ∀(w : Word) . thinks(s, w))
~~~

**范围**　以每人都有未想到的词表示例中的分散。这里把想到各词只当作把握整个诗句的必要条件。

## 「我」的表象在逻辑上的统一

[AA IV 223–224](<https://www.korpora.org/Kant/aa04/224.html>)

> absolute (obzwar blos logische) Einheit

康德把「我是单纯的」在这里的意义限定为「我」这个表象中不包含任何杂多，是一种逻辑的统一。他先已指出，依同一律不能看出复合的思想必须预设一个单纯的实体。

### 0278

推论　[`logicalUnityOfTheRepresentationI`](../../PhilosophyLean/KantCritiques.lean#L8253)

若在统觉的直接表达中，「单纯」表示「我」这个表象内没有杂多，而这样的无杂多表示逻辑统一，则在这种读法下，这一表象既不含杂多，也有逻辑统一。

~~~text
∀(simplicityAsExpressionOfApperception, noManifoldInTheRepresentation, logicalUnity : Prop) . (simplicityAsExpressionOfApperception ⟶ noManifoldInTheRepresentation) ⟶ (noManifoldInTheRepresentation ⟶ logicalUnity) ⟶ simplicityAsExpressionOfApperception ⟶ noManifoldInTheRepresentation ∧ logicalUnity
~~~

**范围**　统一的主词限为「我」的表象。

## 弹性球传递和人格同一

[第三谬误推理 A361–366，AA IV 228–231，尤 A363 注](<https://www.korpora.org/Kant/aa04/229.html>)

> Eine elastische Kugel

康德用弹性球传递运动作比，设想意识内容逐次传给下一个主体。在最后一个主体上回顾，先前各个状态都被意识为自己的。下面用逐步扩充的记录表示这段传递。

### 0279

概念与条件　[`inheritsAll`](../../PhilosophyLean/KantCritiques.lean#L8267)

从零号记忆开始，每步继承先前全部并加入本次记忆，到 n 步所含恰是编号不大于 n 的记忆。

~~~text
∀(n, i : ℕ) . ledger(n, i) ↔ i ≤ n
~~~

**范围**　这是递归定义的准确展开。它规定传了什么，未指定谁在传。

## 弹性球类比中的意识传递

[AA IV 229](<https://www.korpora.org/Kant/aa04/229.html>)

> Die letzte Substanz würde also

康德设想先前各个主体把表象连同意识传给下一个主体。最后的主体就会把先前各状态意识为自己的，尽管贯穿这些状态的并非同一人格。

### 0280

推论　[`transmissionOfConsciousness`](../../PhilosophyLean/KantCritiques.lean#L8280)

若不同主体相继而且意识随之传递使最后主体把先前状态意识为自己的，主体相异又排除始终为同一人格，则在这一设想中，最后主体有这样的意识，始终为同一人格却不成立。

~~~text
∀(successionOfSubjects, consciousnessTransferred, consciousAsOwn, samePersonThroughout : Prop) . (successionOfSubjects ∧ consciousnessTransferred ⟶ consciousAsOwn) ⟶ (successionOfSubjects ⟶ ¬samePersonThroughout) ⟶ successionOfSubjects ⟶ consciousnessTransferred ⟶ consciousAsOwn ∧ ¬samePersonThroughout
~~~

**范围**　继承意识和主体相异都来自康德的设想。

## 意识传递中先前状态的主体

[A363 注，AA IV 229](<https://www.korpora.org/Kant/aa04/229.html>)

> nicht eben dieselbe Person

康德的类比让末一个主体意识到全部状态，却并不让他在这些状态中始终为同一人格。此处在记录的完备性之外另加一项对每条记录的来源的规定，检查它能保证的结论。

### 0281

推论　[`provenance`](../../PhilosophyLean/KantCritiques.lean#L8288)

若记录里每一条的来源都与当前来源相同，则截至当前所有时刻的来源一致。

~~~text
∀(source : ℕ → ℕ) (n : ℕ) . (∀(i : ℕ) . ledger(n, i) ⟶ source(i) = source(n)) ⟶ enduring(source, n)
~~~

**范围**　记录完备靠第 279 项，来源相同则是单独追加的信息。

## 否定世界在自身即给定的全体

[A505–507，AA III 346–348](<https://www.korpora.org/Kant/aa03/347.html>)

> die Welt ist also kein unbedingtes Ganzes

康德说现象的系列只在回溯的综合中，世界并未在一切回溯以前作为独立的全体给出。这里把在正反争论中共同预设的全体列为反证起点。

### 0282

推论　[`indirect`](../../PhilosophyLean/KantCritiques.lean#L8468)

若有已给整体就必有限或无限，而在同一前提下又能分别排除无限和有限，则须否定这个已给整体的前提。

~~~text
∀(whole, finite, infinite : Prop) . (whole ⟶ finite ∨ infinite) ⟶ (whole ⟶ ¬infinite) ⟶ (whole ⟶ ¬finite) ⟶ ¬whole
~~~

**范围**　两项排除都作为输入。不可把结论直接读成没有现象或没有经验世界。

## 世界大小与经验的回溯规则

[AA III 356–357](<https://www.korpora.org/Kant/aa03/357.html>)

> in unbestimmte Weite

经验中的回溯逐步规定大小。康德把进行和继续经验的规则限制在这一进展中，世界的大小没有在回溯以前通过一个集合直观给定。

### 0283

推论　[`empiricalRegressAsARule`](../../PhilosophyLean/KantCritiques.lean#L8477)

若大小在回溯中才得到规定，预设已给的无限大小又须在此以前已经给出大小，那么在依规则向不定远处推进时，不得预设这样的已给无限。

~~~text
∀(magnitudeDeterminedInRegress, givenBeforeRegress, presupposesGivenInfinity, indefiniteAdvance : Prop) . (magnitudeDeterminedInRegress ⟶ ¬givenBeforeRegress) ⟶ (presupposesGivenInfinity ⟶ givenBeforeRegress) ⟶ magnitudeDeterminedInRegress ⟶ indefiniteAdvance ⟶ indefiniteAdvance ∧ ¬presupposesGivenInfinity
~~~

**范围**　向不定远处推进由原文直接给出。

## 从各别的可能规定到一切实在的总和

[先验理想 A582–588，AA III 392–395](<https://www.korpora.org/Kant/aa03/392.html>)

> die distributive Einheit

康德指出，知性在经验使用中的分配统一被换成了一个经验整体的集合统一，进而这个整体又被想成一个包含一切经验实在性的个别事物。下面用量词的次序说明后一转换的条件。

### 0284

反例　[`collective`](../../PhilosophyLean/KantCritiques.lean#L8487)

可使每一种规定都由某个对象具备，却没有一个对象具备所有规定。

~~~text
∃(has : 𝔹 → 𝔹 → Prop) . (∀(p : 𝔹) . ∃(x : 𝔹) . has(x, p)) ∧ ¬(∃(x : 𝔹) . ∀(p : 𝔹) . has(x, p))
~~~

**范围**　两项各有其所具即可。把全称后的对象提到所有规定之前，改变了原断言。

## 从最适当的概念到排除其他候选

[A587–588，AA III 394–395](<https://www.korpora.org/Kant/aa03/395.html>)

> die Existenz eines unbedingt nothwendigen Wesens

康德在审查论据时把推到无条件必然者和确定哪一个概念配得上它分开。这里专取从必然到完善所需的排除条件。

### 0285

概念与条件　[`bestCandidate`](../../PhilosophyLean/KantCritiques.lean#L8492)

若能逐一决定是否完备，则不完备者都不必然，恰好等价于必然者都完备。

~~~text
∀(X : 𝒰) (complete, necessary : X → Prop) (c : Π(x : X) . Decidable(complete(x))) . (∀(x : X) . ¬complete(x) ⟶ ¬necessary(x)) ↔ (∀(x : X) . necessary(x) ⟶ complete(x))
~~~

**范围**　排除不完备者的要求比“这个概念最相称”强。逆否转回用到可判定性，两边都不承诺有实例。

## 由必然者到最实在者的换位再检

[A607–609，AA III 406–408](<https://www.korpora.org/Kant/aa03/407.html>)

> schlechthin umkehren

从有些最实在者是必然者进到所有最实在者都是必然者时，康德指出按这个概念它们彼此没有差异。这里只取它们在必然性的判定上一致这一条件。

### 0286

推论　[`conversionByAgreement`](../../PhilosophyLean/KantCritiques.lean#L8504)

若有必然者且必然者都属最实在者，则一切最实在者在必然性上一致，等价于它们全都必然。

~~~text
∀(X : 𝒰) (real, necessary : X → Prop) . (∃(x : X) . necessary(x)) ⟶ (∀(x : X) . necessary(x) ⟶ real(x)) ⟶ ((∀(x, y : X) . real(x) ⟶ real(y) ⟶ (necessary(x) ↔ necessary(y))) ↔ (∀(x : X) . real(x) ⟶ necessary(x)))
~~~

**范围**　必要的真例来自第一项存在承诺。无需逐个认同为同一对象，但一致性本身正需要论证。

## 以已知个例试验一条一般规则

[AA III 429](<https://www.korpora.org/Kant/aa03/429.html>)

> an der Regel versucht

理性假设地使用一个一般规则，以确定无疑的特殊情形试验它。康德说，这样的试验要看各个情形是否从规则推出。能举出的情形都符合时，人们进而推到规则的一般性。

### 0287

推论　[`trialOfARuleOnParticularCases`](../../PhilosophyLean/KantCritiques.lean#L8294)

若所举个例全都能从规则推出，那么凡不能从规则推出的情形都不在已举的这些个例中。

~~~text
∀(Case : 𝒰) (cited, follows : Case ⟶ Prop) . (∀(x : Case) . cited(x) ⟶ follows(x)) ⟶ (∀(x : Case) . ¬follows(x) ⟶ ¬cited(x))
~~~

**范围**　这里只保留对已举之例的限制。应用到未给出的情形，须另由特殊走向一般。

## 假设的使用使特殊知识趋向统一

[AA III 429](<https://www.korpora.org/Kant/aa03/429.html>)

> die Regel dadurch der Allgemeinheit zu nähern

作为假设的一般规则使特殊知识尽可能趋于统一。康德把这种用法称为调节性的，并明说由此还不能严格推出所假定规则的真。

### 0288

推论　[`regulativeUseOfHypotheses`](../../PhilosophyLean/KantCritiques.lean#L8302)

若理性的假设用法具有调节作用，由此使特殊知识趋向统一，而这一用法还不能严格证明所假定的规则，则它使知识趋于统一的同时，规则的真仍未由此得到严格证明。

~~~text
∀(X : 𝒰) (hypotheticalUse, regulative, unifiesCognitions, strictlyEstablishesRule : X ⟶ Prop) . (∀(x : X) . hypotheticalUse(x) ⟶ regulative(x)) ⟶ (∀(x : X) . regulative(x) ⟶ unifiesCognitions(x)) ⟶ (∀(x : X) . hypotheticalUse(x) ⟶ ¬strictlyEstablishesRule(x)) ⟶ ∀(x : X) . hypotheticalUse(x) ⟶ unifiesCognitions(x) ∧ ¬strictlyEstablishesRule(x)
~~~

**范围**　统一知识的作用和证明效力的限度分别取为前提。

## 同质性、区分亚种及亲缘关系

[AA III 436–437](<https://www.korpora.org/Kant/aa03/437.html>)

> die Gleichartigkeit

康德说，第一条法则使人寻找同质性，第二条要求从一般概念走到个体以前先分辨亚种。第三条要求借物种间的逐级过渡在最大的多样性中寻求同质性。

### 0289

推论　[`homogeneityAndSpecification`](../../PhilosophyLean/KantCritiques.lean#L8346)

若第三条法则同时要求逐级过渡和寻求同质性，这两项又显示各分支间的亲缘关系，则三项可同属这条法则。

~~~text
∀(X : 𝒰) (thirdPrinciple, requiresGradualTransition, seeksHomogeneity, exhibitsAffinity : X ⟶ Prop) . (∀(x : X) . thirdPrinciple(x) ⟶ requiresGradualTransition(x)) ⟶ (∀(x : X) . thirdPrinciple(x) ⟶ seeksHomogeneity(x)) ⟶ (∀(x : X) . requiresGradualTransition(x) ∧ seeksHomogeneity(x) ⟶ exhibitsAffinity(x)) ⟶ ∀(x : X) . thirdPrinciple(x) ⟶ requiresGradualTransition(x) ∧ seeksHomogeneity(x) ∧ exhibitsAffinity(x)
~~~

**范围**　从逐级过渡和同质性到亲缘关系的解释为独立前提。

## 同类、分种、形式连续和系统联系

[A653–672，AA III 433–443](<https://www.korpora.org/Kant/aa03/437.html>)

> Continuität der Formen

理性要求在不同形式之间寻找逐步的过渡。这里把任一联系都能再插入一项作为数学前提，检查可由之得到的有限次插入。

### 0290

推论　[`interpolate`](../../PhilosophyLean/KantCritiques.lean#L8358)

若每一次关系都可插一中项继续成立，则对已关联的两端，任给有限步数，都可以从首端走这么多步，仍留一段关系通向末端。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(x, y : X) . r(x, y) ⟶ (∃(z : X) . r(x, z) ∧ r(z, y))) ⟶ (∀(a, b : X) . r(a, b) ⟶ (∀(n : ℕ) . ∃(z : X) . Steps(r, a, n, z) ∧ r(z, b)))
~~~

**范围**　中间项未要求异于两端。要读成不断发现新种，必须加上严格区分。

## 系统统一作为研究的任务

[AA III 429](<https://www.korpora.org/Kant/aa03/429.html>)

> lediglich nur projectirte Einheit

康德把知性知识的系统统一称为检验规则真理的试金石。就理念本身看，统一是投射出来的，只能当作任务，给特殊的知性使用提供原则。

### 0291

推论　[`projectedSystematicUnity`](../../PhilosophyLean/KantCritiques.lean#L8311)

若作为理念的系统统一是投射的，这一投射的统一须作为任务而不可当作已给，那么系统统一作为理念也有这两项限定。

~~~text
∀(X : 𝒰) (unityAsIdea, projected, task, treatedAsGiven : X ⟶ Prop) . (∀(x : X) . unityAsIdea(x) ⟶ projected(x)) ⟶ (∀(x : X) . projected(x) ⟶ task(x)) ⟶ (∀(x : X) . projected(x) ⟶ ¬treatedAsGiven(x)) ⟶ ∀(x : X) . unityAsIdea(x) ⟶ task(x) ∧ ¬treatedAsGiven(x)
~~~

**范围**　谓词限在理念的用法中。

## 理念所指的经验实在之统一根据

[AA III 445](<https://www.korpora.org/Kant/aa03/445.html>)

> die Idee von Etwas

康德在此说明纯粹思辨理性给出的上帝概念。理性给出某物的理念，一切经验实在以之为其最高统一的根据。把它想成原因则借助同实体的类比。

### 0292

推论　[`ideaOfAGroundOfUnity`](../../PhilosophyLean/KantCritiques.lean#L8372)

若思辨理性在此给出统一根据的理念，以原因来表象此理念所指者须借同实体的类比，而思辨理性在这里还不能证明概念的客观有效性，则理念、类比和这一认识限度并存。

~~~text
∀(ideaOfGround, analogyWithSubstance, establishesObjectiveValidity, speculativeUse : Prop) . (speculativeUse ⟶ ideaOfGround) ⟶ (ideaOfGround ⟶ analogyWithSubstance) ⟶ (speculativeUse ⟶ ¬establishesObjectiveValidity) ⟶ speculativeUse ⟶ ideaOfGround ∧ analogyWithSubstance ∧ ¬establishesObjectiveValidity
~~~

**范围**　ideaOfGround 指把经验统一的根据表象为原因时所得的理念，类比限于这种用法。

## 解剖者对一个器官用途的误判

[AA III 453](<https://www.korpora.org/Kant/aa03/453.html>)

> ein Zergliederer eines Irrthumes

康德说，可以指出解剖者为某器官指定的那个目的不会由它达成。他接着排除从这样的个案证明某一自然构造全无目的的做法。

### 0293

推论　[`theAnatomistsError`](../../PhilosophyLean/KantCritiques.lean#L8392)

若解剖者给一器官指定了某个目的，而它不能使这一目的实现就足以表明此说错误，则给定目的落空，可以指出这项错误。同时按康德另给的限制，并未证明该构造全无目的。

~~~text
∀(endProposed, proposedEndFails, particularErrorEstablished, noEndProved : Prop) . (endProposed ∧ proposedEndFails ⟶ particularErrorEstablished) ⟶ (¬noEndProved) ⟶ endProposed ⟶ proposedEndFails ⟶ particularErrorEstablished ∧ ¬noEndProved
~~~

**范围**　关于不能证成全无目的的限制是独立前提。

## 器官的用途与寻找用途的准则

[A687–688，AA III 452–453](<https://www.korpora.org/Kant/aa03/453.html>)

> den Zwecken des Gliederbaues

解剖者对某一器官所猜的用途可能有误，仍可依目的统一的准则继续寻找。下面区分推翻某一用途的解释和排尽其他可能用途所需的证据。

### 0294

推论　[`particularEnds`](../../PhilosophyLean/KantCritiques.lean#L8383)

若每一种候选用途各有一次失败的检验，就没有一种用途通过全部检验。

~~~text
∀(E, T : 𝒰) (passes : E → T → Prop) . (∀(e : E) . ∃(t : T) . ¬passes(e, t)) ⟶ ¬(∃(e : E) . ∀(t : T) . passes(e, t))
~~~

**范围**　不同解释可败在不同检验上。量词仍限于列入的各个用途，未否定继续寻找的准则。

## 用来证明的东西已经在开头预设

[AA III 456](<https://www.korpora.org/Kant/aa03/456.html>)

> ein fehlerhafter Cirkel im Beweisen

若预先设定最高的安排者，就使自然的统一对于事物的本性变成偶然的，也不能从自然本身的一般法则中认识统一。以此再证明这一安排者，便预设了本来有待证明的东西。

### 0295

推论　[`presuppositionOfAnOrderingBeing`](../../PhilosophyLean/KantCritiques.lean#L8400)

若论证先假定的最高安排者正是它要证明的，这就预设了结论，而预设结论会造成循环，则这样的论证预设结论且有循环。

~~~text
∀(X : 𝒰) (assumesOrderingBeing, aimsToProveOrderingBeing, presupposesConclusion, circular : X ⟶ Prop) . (∀(x : X) . assumesOrderingBeing(x) ∧ aimsToProveOrderingBeing(x) ⟶ presupposesConclusion(x)) ⟶ (∀(x : X) . presupposesConclusion(x) ⟶ circular(x)) ⟶ ∀(x : X) . assumesOrderingBeing(x) ⟶ aimsToProveOrderingBeing(x) ⟶ presupposesConclusion(x) ∧ circular(x)
~~~

**范围**　假定和结论涉及同一个安排者。所说的是把调节性的原则用作构成性原则的情形。

## 三角形内角和的构造

[A713–718，AA III 469–471](<https://www.korpora.org/Kant/aa03/470.html>)

> die Summe seiner Winkel

哲学家分析三角形的概念，几何学家则延长一边、添平行线，借构造见出单从概念分析未得的关系。

### 0296

推论　[`triangleAngles`](../../PhilosophyLean/KantCritiques.lean#L8412)

若角的合并满足结合律，三角形一内角与它的补角合成两直角，且该补角可分成两角，分别等于另两个内角，则三内角合成两直角。

~~~text
∀(Angle : 𝒰) (join : Angle → Angle → Angle) . (∀(x, y, z : Angle) . join(x, join(y, z)) = join(join(x, y), z)) ⟶ (∀(a, b, c, d, e, line, right : Angle) . join(a, line) = join(right, right) ⟶ line = join(d, e) ⟶ d = b ⟶ e = c ⟶ join(join(a, b), c) = join(right, right))
~~~

**范围**　构造所得的分角、对应相等和平角关系都是输入。Lean 核对等式如何合并，未在平面几何中重建作图。

## 日光使蜡熔化、使泥变硬

[AA III 500](<https://www.korpora.org/Kant/aa03/500.html>)

> das Sonnenlicht, welches das Wachs beleuchtet

康德说，不能从原来已有的概念预见阳光照着蜡会同时使它熔化，却使泥变硬。要知道这样的法则，须由经验来学。蜡从固态熔化就有某个前件使它按常则发生，这一要求则可先天地认识。

### 0297

推论　[`sunlightWaxAndClay`](../../PhilosophyLean/KantCritiques.lean#L8422)

若蜡熔化就有某个使它按常则发生的前件，知道阳光对蜡和泥的这条具体法则又须从经验学习，那么给定蜡熔化与知道该法则，就有前件且此法则是从经验学来的。

~~~text
∀(waxMelts, lawfulAntecedent, particularLawKnown, learnedFromExperience : Prop) . (waxMelts ⟶ lawfulAntecedent) ⟶ (particularLawKnown ⟶ learnedFromExperience) ⟶ waxMelts ⟶ particularLawKnown ⟶ lawfulAntecedent ∧ learnedFromExperience
~~~

**范围**　第一项只给出前件的存在，日光在这两种材料上的具体作用取自经验。

**相关校读证明**　[KrV.effectsOfSunlight](../companion/KrV.md#s6)

## 先验命题的证明根据

[AA III 512](<https://www.korpora.org/Kant/aa03/512.html>)

> Der Beweisgrund kann also nur ein einziger sein

康德说，每个先验命题都只从一个概念出发，陈述对象依此概念而可能的综合条件。没有别的东西可用来规定这个对象，证明根据因而只能有一个。

### 0298

推论　[`groundOfATranscendentalProof`](../../PhilosophyLean/KantCritiques.lean#L8431)

若先验命题仅以一个概念规定对象，而这一点使证明根据只能有一个，那么对这样的命题，规定对象的概念和证明根据就各自唯一。

~~~text
∀(X : 𝒰) (transcendentalProposition, determinedByOneConcept, soleGround : X ⟶ Prop) . (∀(x : X) . transcendentalProposition(x) ⟶ determinedByOneConcept(x)) ⟶ (∀(x : X) . determinedByOneConcept(x) ⟶ soleGround(x)) ⟶ ∀(x : X) . transcendentalProposition(x) ⟶ determinedByOneConcept(x) ∧ soleGround(x)
~~~

**范围**　由对象规定所据的概念走到证明根据唯一，依原文单列作前提。

## 一项先验证明的根据与写法

[A787–789，AA III 512–513](<https://www.korpora.org/Kant/aa03/512.html>)

> nur ein einziger Beweis

康德说对象按这个概念得到规定，证明根据也因而唯一。这里先给出一个合格的证明，再检查证明根据相同这一要求的范围。

### 0299

概念与条件　[`sameGround`](../../PhilosophyLean/KantCritiques.lean#L8439)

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

推论　[`sharedPresupposition`](../../PhilosophyLean/KantCritiques.lean#L8452)

当 p 可判定时，“由排除 g 与非 p 同立便可肯定 g 与 p 同立”这一整个推断成立，恰好当 g 成立。

~~~text
∀(g, p : Prop) (inst : Decidable(p)) . (¬(g ∧ ¬p) ⟶ g ∧ p) ↔ g
~~~

**范围**　双条件的左边包括整条蕴涵。由该推断取回 g 的证明用经典分情况，不能从排除一项就略去共同预设。

## 道德世界作为实践理念

[AA III 524–525](<https://www.korpora.org/Kant/aa03/524.html>)

> eine moralische Welt

世界若合乎一切道德法则，康德就称它为道德世界。思想这个世界时撇开了道德性受到的阻碍，作为实践理念它却能且应当对感性世界发生影响，使其尽可能与理念相符。

### 0301

推论　[`moralWorldAsAPracticalIdea`](../../PhilosophyLean/KantCritiques.lean#L8516)

若道德世界的理念是实践的，作为这样的理念又能且应影响感性世界，那么实践性、能影响与应当影响三项同属这一理念。

~~~text
∀(X : 𝒰) (moralWorldAsIdea, practicalIdea, canInfluenceSensibleWorld, oughtToInfluenceIt : X ⟶ Prop) . (∀(x : X) . moralWorldAsIdea(x) ⟶ practicalIdea(x)) ⟶ (∀(x : X) . moralWorldAsIdea(x) ⟶ practicalIdea(x) ⟶ canInfluenceSensibleWorld(x)) ⟶ (∀(x : X) . moralWorldAsIdea(x) ⟶ practicalIdea(x) ⟶ oughtToInfluenceIt(x)) ⟶ ∀(x : X) . moralWorldAsIdea(x) ⟶ practicalIdea(x) ∧ canInfluenceSensibleWorld(x) ∧ oughtToInfluenceIt(x)
~~~

**范围**　关于影响的两项前提都限于道德世界的理念。所说的影响指使感性世界尽可能与理念相符。

## 其他人未守法时个别行动的约束力

[AA III 525–526](<https://www.korpora.org/Kant/aa03/526.html>)

> wenn gleich andere diesem Gesetze sich nicht gemäß verhielten

康德说，人人都做他所当做的事，才可能实行道德本身获得报偿的系统。但道德法则对自由的每一次使用仍然有约束力，即使他人不守这条法则。

### 0302

推论　[`obligationIfOthersFail`](../../PhilosophyLean/KantCritiques.lean#L8528)

若道德本身获得报偿这一系统的实行要求人人遵行，他人的不遵行使这一条件落空，但个别行动仍受法则约束，那么在他人不遵行时，个别行动仍有此约束，该系统却未实行。

~~~text
∀(X : 𝒰) (systemRealized, allComply, othersFail, individuallyBinding : X ⟶ Prop) . (∀(x : X) . systemRealized(x) ⟶ allComply(x)) ⟶ (∀(x : X) . othersFail(x) ⟶ ¬allComply(x)) ⟶ (∀(x : X) . othersFail(x) ⟶ individuallyBinding(x)) ⟶ ∀(x : X) . othersFail(x) ⟶ individuallyBinding(x) ∧ ¬systemRealized(x)
~~~

**范围**　约束力不因他人失范而取消，是康德另给的前提。

## 道德统一与一个最高意志

[AA III 528–529](<https://www.korpora.org/Kant/aa03/528.html>)

> ein einiger oberster Wille

康德由作为必然世界法则的道德统一，考察使这条法则产生相应效果的原因。他在此要求一个涵摄一切这些法则的最高意志，继而提出目的完全统一的要求。

### 0303

推论　[`oneSupremeWill`](../../PhilosophyLean/KantCritiques.lean#L8538)

若要取得合乎道德统一的效果须有目的的完全统一，后者又要求一个最高意志，则给定前一要求便有对目的完全统一和对一个最高意志的要求。

~~~text
∀(adequacyToMoralUnity, fullUnityOfEnds, oneSupremeWill : Prop) . (adequacyToMoralUnity ⟶ fullUnityOfEnds) ⟶ (fullUnityOfEnds ⟶ oneSupremeWill) ⟶ adequacyToMoralUnity ⟶ fullUnityOfEnds ∧ oneSupremeWill
~~~

**范围**　从目的的完全统一到一个最高意志的过渡作为原文的推理前提列出。

## 对最高意志的知识和能力的要求

[AA III 529](<https://www.korpora.org/Kant/aa03/529.html>)

> das Innerste der Gesinnungen

康德把所需的全知联系到认识意向的最深处及其道德价值，把全能联系到整个自然及其同道德性的关系都服从这一意志。他还提出遍在和永恒。

### 0304

推论　[`knowledgeOfTheInmostDisposition`](../../PhilosophyLean/KantCritiques.lean#L8547)

若所求意志须认识内在意向及其道德价值、统辖整个自然，且前者要求全知、后者要求全能，那么对这一意志就有全知与全能两项要求。

~~~text
∀(X : 𝒰) (willSought, mustKnowInnermost, mustGovernNature, omniscienceRequired, omnipotenceRequired : X ⟶ Prop) . (∀(x : X) . willSought(x) ⟶ mustKnowInnermost(x)) ⟶ (∀(x : X) . willSought(x) ⟶ mustGovernNature(x)) ⟶ (∀(x : X) . mustKnowInnermost(x) ⟶ omniscienceRequired(x)) ⟶ (∀(x : X) . mustGovernNature(x) ⟶ omnipotenceRequired(x)) ⟶ ∀(x : X) . willSought(x) ⟶ omniscienceRequired(x) ∧ omnipotenceRequired(x)
~~~

**范围**　这里只取同页所列要求中的两项，分别写明康德给出的理由。

## 确信的外在试金石

[AA III 532](<https://www.korpora.org/Kant/aa03/532.html>)

> die Möglichkeit, dasselbe mitzutheilen

康德把可以传达给人并且可以发现对每个人的理性都有效，作为考察认定是否出于确信的外在试金石。由此至少可推测，尽管主体有别，判断一致的根据还在于共同的对象。

### 0305

推论　[`outwardTestOfConviction`](../../PhilosophyLean/KantCritiques.lean#L8558)

若可以传达且对每个人的理性有效便符合这一外在检验，而符合检验使人可以推测有共同根据，那么两项条件具备时既符合检验，也可作此推测。

~~~text
∀(X : 𝒰) (communicable, validForEveryReason, passesOutwardTest, conjectureOfCommonGround : X ⟶ Prop) . (∀(x : X) . communicable(x) ∧ validForEveryReason(x) ⟶ passesOutwardTest(x)) ⟶ (∀(x : X) . passesOutwardTest(x) ⟶ conjectureOfCommonGround(x)) ⟶ ∀(x : X) . communicable(x) ⟶ validForEveryReason(x) ⟶ passesOutwardTest(x) ∧ conjectureOfCommonGround(x)
~~~

**范围**　共同根据仍是推测的内容。这里的有效性按每个人的理性来规定。

## 信与把根据看作客观上不充分

[AA III 533](<https://www.korpora.org/Kant/aa03/533.html>)

> für objectiv unzureichend gehalten

康德把认定的三个阶段列为意见、信、知。说到信，他除了说主观上充分，还说同时把这一认定看作客观上不充分。知则在主观和客观上都充分。

### 0306

推论　[`believingAndAcknowledgingInsufficiency`](../../PhilosophyLean/KantCritiques.lean#L8571)

若信是主观上充分而且同时被看作客观上不充分的认定，那么凡属于这种信的认定，主体都把它看作客观上不充分。

~~~text
∀(X : 𝒰) (belief, subjectivelySufficient, regardedAsObjectivelyInsufficient : X ⟶ Prop) . (∀(x : X) . belief(x) ↔ subjectivelySufficient(x) ∧ regardedAsObjectivelyInsufficient(x)) ⟶ ∀(x : X) . belief(x) ⟶ regardedAsObjectivelyInsufficient(x)
~~~

**范围**　这里抽取的是主体的判断。单列一种不足的事实尚未记录主体的判断。

**相关校读证明**　[KrV.awareBelief](../companion/KrV.md#s7) · [KrV.mistakenAssessment](../companion/KrV.md#s8)

## 医师的实用信念

[AA III 534](<https://www.korpora.org/Kant/aa03/534.html>)

> Der Arzt muß bei einem Kranken

病人处于危险中，医师必须采取行动，却不知道所患何病。他察看症状，由于没有更好的判断而认作痨病，自己也把这看作偶然的信。康德称这种用来实际采取手段的或然信念为实用的信。

### 0307

推论　[`pragmaticBeliefOfThePhysician`](../../PhilosophyLean/KantCritiques.lean#L8579)

若一项偶然的信在行动中成为选用手段的根据就属于实用的信，则在这位医师暂作诊断、依据它行动而又不确知疾病的情形中，诊断属于实用的信，医师仍未确知疾病。

~~~text
∀(diagnosisTentative, guidesChoiceOfMeans, pragmaticBelief, knowsDisease : Prop) . (diagnosisTentative ∧ guidesChoiceOfMeans ⟶ pragmaticBelief) ⟶ diagnosisTentative ⟶ guidesChoiceOfMeans ⟶ (¬knowsDisease) ⟶ pragmaticBelief ∧ ¬knowsDisease
~~~

**范围**　不确知疾病是例中给出的条件。

## 道德信念所据的准则

[A828–829，AA III 536–537](<https://www.korpora.org/Kant/aa03/536.html>)

> ein Gott und eine künftige Welt

康德以遵守道德法则为不可放弃的目的。就他自己的识见说，使这一目的同一切目的相联的条件只有上帝和未来世界。他还说自己确信别人也不知别的条件。

### 0308

校读　[`moralBelief`](../../PhilosophyLean/KantCritiques.lean#L8592)

若各条基础前提都沿给定关系保真，且在起点全部成立，有一个从起点可达的情形不兼有两项信念内容，而主体已采纳道德准则，实践选项非空且全都要求两项内容，则在简式定义下为信而非知。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(govern, beyond, options : W → Prop) (v : W) . r(w, v) ⟶ ¬(govern(v) ∧ beyond(v)) ⟶ (∀(adopt : Prop) . adopt ⟶ (∃(z : W) . options(z)) ⟶ (∀(z : W) . options(z) ⟶ govern(z)) ⟶ (∀(z : W) . options(z) ⟶ beyond(z)) ⟶ ([q : W → Prop ≔ λ(z : W) . govern(z) ∧ beyond(z)] Faith(practicalGround(adopt, options, q), Argument(base, q)) ∧ ¬Knowledge(practicalGround(adopt, options, q), Argument(base, q))))))
~~~

**范围**　两项读作上帝与未来世界。实践选项的范围及共同条件由前提给定，未证明穷尽一切办法。主观上怎样看待自己的根据见第 306 项。

## 学习沃尔夫体系所得的知识

[AA III 540–541](<https://www.korpora.org/Kant/aa03/541.html>)

> Streitet ihm eine Definition

康德举熟记沃尔夫体系的学习者为例，他能够逐项复述原理、定义、证明和分类。若有人质疑一个定义，他却不知从何另取。他的知识在客观上来自理性，就他自己取得知识的方式而言仍是历史的。

### 0309

推论　[`learningTheWolffianSystem`](../../PhilosophyLean/KantCritiques.lean#L8605)

若按所举方式学得的知识只依所给内容判断，因而就学习者而言是历史知识，而这些知识在客观上来自理性，则所举学习成果同时具有这些规定。

~~~text
∀(X : 𝒰) (learnedWolffianSystem, dependsOnWhatWasGiven, subjectivelyHistorical, objectivelyRational : X ⟶ Prop) . (∀(x : X) . learnedWolffianSystem(x) ⟶ dependsOnWhatWasGiven(x)) ⟶ (∀(x : X) . dependsOnWhatWasGiven(x) ⟶ subjectivelyHistorical(x)) ⟶ (∀(x : X) . learnedWolffianSystem(x) ⟶ objectivelyRational(x)) ⟶ (∃(x : X) . learnedWolffianSystem(x)) ⟶ ∃(x : X) . learnedWolffianSystem(x) ∧ dependsOnWhatWasGiven(x) ∧ subjectivelyHistorical(x) ∧ objectivelyRational(x)
~~~

**范围**　所举方式指能复述体系却不能自行更换被质疑的定义。

## 科学方法所要求的系统性

[AA III 552](<https://www.korpora.org/Kant/aa03/552.html>)

> die Verbindlichkeit, systematisch zu verfahren

在「批判之路」的结语前，康德列举采取科学方法者在独断和怀疑方法之间的选择，说他们无论如何都有义务系统地行事，并分别提到沃尔夫和休谟。

### 0310

推论　[`systematicProcedure`](../../PhilosophyLean/KantCritiques.lean#L8336)

若采取科学方法者在独断和怀疑方法之间有所选择，无论如何又有以系统方式进行的义务，那么就这些方法说，作何选择都带着这一义务。

~~~text
∀(X : 𝒰) (scientificMethod, dogmatic, sceptical, obligedToProceedSystematically : X ⟶ Prop) . (∀(x : X) . scientificMethod(x) ⟶ dogmatic(x) ∨ sceptical(x)) ⟶ (∀(x : X) . scientificMethod(x) ⟶ obligedToProceedSystematically(x)) ⟶ ∀(x : X) . scientificMethod(x) ⟶ (dogmatic(x) ∨ sceptical(x)) ∧ obligedToProceedSystematically(x)
~~~

**范围**　所列两种方法依康德在末段的叙述。结语另说批判之路。

## 香、不香和没有气味

[A503–505、B531–533，AA III 345–346](<https://www.korpora.org/Kant/aa03/346.html>)

> die gar nicht riechen

说物体不香也包括全无气味的物体。改说气味坏便保留了有气味这个条件。康德用这种反对关系指出，表面针锋相对的两句可能共同带入一个预设。

### 0311

概念与条件　[`neither`](../../PhilosophyLean/KantCritiques.lean#L8995) · [C05](../../READINGS.md#c05)

若一边是具 D 且 P，另一边是具 D 且非 P，则两边都不成立恰好当 D 不成立。

~~~text
∀(D, P : Prop) . ¬(D ∧ P) ∧ ¬(D ∧ ¬P) ↔ ¬D
~~~

**范围**　这里有两次整体否定。即使不先决定 P 真假，假定 D 后也能从排除第一边得到非 P，再同第二项冲突。

### 0312

推论　[`shift`](../../PhilosophyLean/KantCritiques.lean#L9001)

给出一件没有 D 的东西，就既能驳倒“件件兼有 D 与 P”，又有一件不兼有二者的东西，同时该件也不具“有 D 而非 P”。

~~~text
∀(X : 𝒰) (D, P : X → Prop) (x : X) . ¬D(x) ⟶ ¬(∀(y : X) . D(y) ∧ P(y)) ∧ (∃(y : X) . ¬(D(y) ∧ P(y))) ∧ ¬(D(x) ∧ ¬P(x))
~~~

**范围**　同一见证做前两件事。不能由第一句失败就在它身上补进 D。

### 0313

反例　[`counterexample`](../../PhilosophyLean/KantCritiques.lean#L9007)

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

推论　[`magnitude`](../../PhilosophyLean/KantCritiques.lean#L9016) · [C06](../../READINGS.md#c06)

若无限等价于有这样的全体且具某规定，有限等价于有全体且无该规定，则同时否定无限与有限，恰等于否定这种全体。

~~~text
∀(whole, infinite, finite, split : Prop) . (infinite ↔ whole ∧ split) ⟶ (finite ↔ whole ∧ ¬split) ⟶ (¬infinite ∧ ¬finite ↔ ¬whole)
~~~

**范围**　两条释义是前提。用上一组共同条件的推理，未由有限与无限两种规定本身证明世界究竟如何存在。

## 分析物体概念所得的标志

[A6–7、B10–12，AA III 33–35](<https://www.korpora.org/Kant/aa03/034.html>)

> alle Körper sind ausgedehnt

康德说，判断物体有广延所需的条件在物体概念中已齐备。他在下一页还明列不可入性、形状。这里先用一般的概念标志说明包含关系，再引入原文所列的标志。

### 0315

概念与条件　[`forced_iff_contained`](../../PhilosophyLean/Kant.lean#L21)

若合格描述仅须包含概念的全部标志，则一标志出现于每个合格描述，恰好当它已属于概念。

~~~text
∀(Mark : 𝒰) (concept : Mark → Prop) (feature : Mark) . (∀(description : Mark → Prop) . Realizes(description, concept) ⟶ description(feature)) ↔ concept(feature)
~~~

**范围**　正向可取概念本身作最小描述。若只准用现实样本，这一步就未必可行。

### 0316

推论　[`extension_follows_from_body`](../../PhilosophyLean/Kant.lean#L40)

合乎所定物体概念的描述一定含有广延。

~~~text
∀(description : Mark → Prop) . Realizes(description, bodyConcept) ⟶ description(extension)
~~~

**范围**　广延是康德明列的概念标志之一。这一步把对全部标志的要求应用于其中一项。

## 分析物体概念所见的标志

[AA III 34–35](<https://www.korpora.org/Kant/aa03/035.html>)

> der Ausdehnung, der Undurchdringlichkeit, der Gestalt

康德分析物体概念，明列广延、不可入性和形状等标志。这三项都已经在物体概念中被想到。

### 0317

推论　[`marksOfBody`](../../PhilosophyLean/Kant.lean#L48)

合乎所列物体概念标志的描述包含广延、不可入性和形状。

~~~text
∀(description : Mark ⟶ Prop) . Realizes(description, bodyConcept) ⟶ description(extension) ∧ description(impenetrability) ∧ description(shape)
~~~

**范围**　定义只列原文在这里明举的三个标志。康德在这三项之后还写了「等等」。

## 从经验把重量添作谓词

[AA III 34–35](<https://www.korpora.org/Kant/aa03/035.html>)

> auch die Schwere jederzeit verknüpft

康德回看从中抽出物体概念的经验，发现重量一向同所列诸标志相联，于是把重量作为谓词综合地添加到这个概念。

### 0318

推论　[`weightAddedFromExperience`](../../PhilosophyLean/Kant.lean#L56)

若经验描述符合物体概念的规定且给出重量，则在这份描述里有广延、不可入性、形状和重量，重量又不属于此处所列的概念标志。

~~~text
∀(description : Mark ⟶ Prop) . Realizes(description, bodyConcept) ⟶ description(weight) ⟶ (description(extension) ∧ description(impenetrability) ∧ description(shape)) ∧ description(weight) ∧ ¬bodyConcept(weight)
~~~

**范围**　重量作为经验前提给出。同一份描述包含原有标志和经验所加的谓词。

## 事件的客观顺序和继续回溯的条件

[技术引理，回指 A193–195、508–523，AA IV 131、III 348–357](<https://www.korpora.org/Kant/aa04/131.html>)

> die Bedingung zu einer Regel

这里汇列其他证明调用的引理，包括检验一种关系能否保持判断真值、由事件经验追到依规则在先的条件和在记录足够时继续回溯。

### 0319

辅助引理　[`separates`](../../PhilosophyLean/KantCritiques.lean#L20)

若给定关系从某项通到另一项，所测性质在前一项真而在后一项假，则该性质不沿此关系保真。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (p : W → Prop) (u, v : W) . r(u, v) ⟶ p(u) ⟶ ¬p(v) ⟶ ¬Settled(r, p)
~~~

**范围**　这是通用反例引理，关系未要求对称。只有注明关系代表同证据时才有相应的认识论读法。

### 0320

推论　[`secondAnalogy`](../../PhilosophyLean/KantCritiques.lean#L436)

具备指定事件经验条件的该项，有一个依规则在先而不容倒置的前项。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) (n : ℕ) . Experience(t, u, n) ⟶ ObjectiveOrder(k, n)
~~~

**范围**　先用事件判断取得因果范畴，再用时间图型和固定次序。关键联系已包含在所给知性与图型结构中。

### 0321

推论　[`causalRegress`](../../PhilosophyLean/KantCritiques.lean#L584)

给出两种演绎途径中的一种，并要求每一事件所需的前项都能在记录中作为事件找到，则从任一事件可按前项关系回溯任意指定的有限步。

~~~text
∀(R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) . Nonempty(Threefold(t)) ∨ Nonempty(Apperception(t)) ⟶ (∀(m : ℕ) (a : R) . event(u, m) ⟶ requiresBefore(k, a, item(t, m)) ⟶ (∃(n : ℕ) . item(t, n) = a ∧ event(u, n))) ⟶ (∀(m : ℕ) . event(u, m) ⟶ (∀(d : ℕ) . ∃(n : ℕ) . Steps(Prior(k), m, d, n)))
~~~

**范围**　记录覆盖条件使下一次仍能用事件原理。

## 把分歧追到实际使用的前提

[技术引理，参证明的训练 A782–794 及初版序，AA III 509–516、IV 7–8](<https://www.korpora.org/Kant/aa03/513.html>)

> Einsicht in die Quellen derselben

康德在先验证明的训练中要求考察论证根据。下列辅助证明另把规则限定为引用所给前提与肯定前件，检查推理树如何保存真值。

### 0322

辅助引理　[`discipline`](../../PhilosophyLean/KantCritiques.lean#L713)

若起点满足全部基础前提，各前提又沿指定关系保真，则从它们按规则推出的结论在起点可及的每个情形都真。

~~~text
∀(W : 𝒰) (r : W → W → Prop) (base : (W → Prop) → Prop) . (∀(p : W → Prop) . base(p) ⟶ Settled(r, p)) ⟶ (∀(w : W) . (∀(p : W → Prop) . base(p) ⟶ p(w)) ⟶ (∀(q : W → Prop) . Argument(base, q) ⟶ (∀(v : W) . r(w, v) ⟶ q(v))))
~~~

**范围**　对证明树归纳。这里检验的是规则保真，尚未保证前提在哲学上可获许可。

### 0323

辅助引理　[`disputedGround`](../../PhilosophyLean/KantCritiques.lean#L1748)

若所有基础前提在一例成立、结论有证明、另一例却否定结论，则至少有一条基础前提在前例真而在后例假。

~~~text
∀(W : 𝒰) (base : (W → Prop) → Prop) (p : W → Prop) (u, v : W) . (∀(q : W → Prop) . base(q) ⟶ q(u)) ⟶ Argument(base, p) ⟶ ¬p(v) ⟶ (∃(q : W → Prop) . base(q) ∧ q(u) ∧ ¬q(v))
~~~

**范围**　证明沿一棵给定的树查找，在推理处分情况。结论只说有这样一条，未断言所有前提都可疑。
