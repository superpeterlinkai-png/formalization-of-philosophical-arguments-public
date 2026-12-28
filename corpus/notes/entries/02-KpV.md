# 康德《实践理性批判》　逐条核读

[著述与体系](../../systems/Kant.md) · [总目](../README.md) · [数据](../readings/02-KpV.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 纯粹理性自身对意志的规定

[《实践理性批判》序初印第 3 页，导论第 29–32 页，AA V 3、15–16](<https://www.korpora.org/Kant/aa05/003.html>)

> als reine Vernunft wirklich praktisch

康德把批判的首要任务定为说明纯粹理性实际具有实践效力。若纯粹理性自身能规定意志，经验性的理性便不能要求独占意志的规定。下文把这种要求写作一切规定根据皆为质料。

### 0327

推论　[`againstMonopoly`](../../PhilosophyLean/KantCritiques.lean#L1504)

在给定的立法结构里，若法则对每个主体和好恶条件都有效，便可找到形式这一规定根据，且不能说凡规定根据皆为质料。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∃(g : Ground) . determines(l, g) ∧ g = form) ∧ ¬(∀(g : Ground) . determines(l, g) ⟶ g = matter)
~~~

**范围**　规定根据至少有一项、类型只有形式与质料、质料效力依赖可缺的欲求，均已写入结构。未断言意欲的效果已经实现。

## 自由是道德律的存在根据，道德律是自由的认识根据

[序第 4–5 页注，参 §§5–7 第 51–56 页，AA V 4、28–31](<https://www.korpora.org/Kant/aa05/004.html>)

> die ratio essendi des moralischen Gesetzes

没有自由，就不会在我们心中遇到道德律。我们却须凭道德律的意识才有根据承认自由。这里先取自由的消极含义，把能为意志立法的根据置于现象因果系列之外。

### 0328

推论　[`ratioEssendi`](../../PhilosophyLean/KantCritiques.lean#L1550) · [C07](../../READINGS.md#c07)

若形式作为立法根据时不属现象，则缺少上述自由就不能有跨主体、跨好恶的普遍效力。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ ¬Free(c) ⟶ ¬Universal(valid(rule(c)))
~~~

**范围**　从普遍效力排除质料，依形式条件得到自由，再取逆否。没有从自由单向推出道德律，也没有把根据关系解释成先后发生。

## 道德律是自由的认识根据

[序言 AA V 4 注，§6 附注 AA V 29.23–35、30.1–7、21–35](<https://www.korpora.org/Kant/aa05/004.html>)

> das moralische Gesetz in unserer Vernunft eher deutlich gedacht

康德称道德律为自由的认识根据，随即说明我们在什么条件下才会认为自己有理由假定自由。§6 附注另述认识的次序，见第 0358 条。

### 0329

推论　[`groundsForAssumingFreedom`](../../PhilosophyLean/KantCritiques.lean#L1557) · [C08](../../READINGS.md#c08)

依序言注，若理性没有先清楚地想到道德律，我们就永远不会认为自己有理由假定自由。自由概念本身固然不含矛盾，但在上述条件下，单凭这一点还不足以使我们认为自己有理由假定自由。

~~~text
∀(lawClearlyThoughtFirst, takesSelfJustified, conceptOfFreedomConsistent : Prop) . (¬lawClearlyThoughtFirst ⟶ ¬takesSelfJustified) ⟶ conceptOfFreedomConsistent ⟶ ¬lawClearlyThoughtFirst ⟶ ¬(conceptOfFreedomConsistent ⟶ takesSelfJustified)
~~~

**范围**　这里把康德的反事实判断写成条件前提。康德在括号里承认自由并不自相矛盾。证明只说明在给定条件下，这一点为何还不够。

## 同一人兼有两种因果性的规定

[AA V 6](<https://www.korpora.org/Kant/aa05/006.html>)

> in einem und demselben Subjecte

序的脚注明说两种因果性都确定地属于人。就道德律表明的自由，在纯粹意识中将自己表象为自在之物。就自然法则表明的机械作用，在经验意识中将自己表象为现象。

### 0330

推论　[`oneSubjectOfBothCausalities`](../../PhilosophyLean/KantCritiques.lean#L1583) · [C09](../../READINGS.md#c09)

若自由的因果性要求在纯粹意识中将主体表象为自在之物，自然机制要求在经验意识中将主体表象为现象，而且确有同一主体兼具这两种因果性，那么这个主体须在上述两层关系中得到表象。

~~~text
∀(X : 𝒰) (freeCausality, naturalMechanism, inPureConsciousness, inEmpiricalConsciousness : X ⟶ Prop) . (∀(x : X) . freeCausality(x) ⟶ inPureConsciousness(x)) ⟶ (∀(x : X) . naturalMechanism(x) ⟶ inEmpiricalConsciousness(x)) ⟶ (∃(x : X) . freeCausality(x) ∧ naturalMechanism(x)) ⟶ ∃(x : X) . freeCausality(x) ∧ naturalMechanism(x) ∧ inPureConsciousness(x) ∧ inEmpiricalConsciousness(x)
~~~

**范围**　存在量词从前提到结论沿用同一主体。两种表象的规定都取自脚注。

## 道德律的条件和它要求的对象

[序第 5–8 页，参第 99、215–241 页，AA V 4–6、54–55、119–132](<https://www.korpora.org/Kant/aa05/004.html>)

> Bedingungen des nothwendigen Objects

自由关系到道德律本身的可能。上帝和不死则是受法则规定的意志所必然要求的对象得以实现的条件。康德在辩证论中由最高善来说明这种需要。

### 0331

推论　[`objectConditions`](../../PhilosophyLean/KantCritiques.lean#L1604)

在所给最高善结构中，若法则普遍有效，思辨上又容许一例不兼有持续存在和经由创始者的安排，这两项合取就属简式的实践信念，并有思辨上容许的相合例。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (p : Project(W)) (o : Order(W)) (s : Progress(W)) (h : Highest(l, p, o, s)) . Universal(valid(l)) ⟶ (∃(w : W) . speculative(p, w) ∧ ¬(Continuance(s, w) ∧ throughAuthor(o, w))) ⟶ Faith(Need(p, λ(w : W) . Continuance(s, w) ∧ throughAuthor(o, w)), ∀(w : W) . speculative(p, w) ⟶ Continuance(s, w) ∧ throughAuthor(o, w)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(s, w) ∧ throughAuthor(o, w))
~~~

**范围**　从任务到德性与相称幸福、从二者到进展与创始者，分别由结构字段负担。持续存在只表示每一有限阶段都还在。

### 0332

推论　[`practicalCause`](../../PhilosophyLean/KantCritiques.lean#L1886)

在给定立法结构中，设形式作为立法根据时不属现象，法则又对每个主体和每种好恶条件都有效。若凡立法根据都算原因，理论认识均要有直观，直观所及都属现象，则有一项既是原因又是立法根据，既不列作自然前因，也不为这一理论认识所知。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(cause, intuition, known : X → Prop) . (∀(x : X) . legislates(c, x) ⟶ cause(x)) ⟶ (∀(x : X) . known(x) ⟶ intuition(x)) ⟶ (∀(x : X) . intuition(x) ⟶ appears(c, x)) ⟶ (∃(x : X) . cause(x) ∧ legislates(c, x) ∧ ¬antecedent(c, x) ∧ ¬known(x)))
~~~

**范围**　“立法者算原因”专就规定根据说，直接列为前提。结果不提供超感性原因的理论图景。

### 0333

推论　[`throughObject`](../../PhilosophyLean/KantCritiques.lean#L1900)

按给定最高善结构，法则有普遍效力时，凡德性及相称幸福共同保证的条件，都是实践所需，且有思辨容许的情形满足该条件。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (p : Project(W)) (o : Order(W)) (s : Progress(W)) (h : Highest(l, p, o, s)) . Universal(valid(l)) ⟶ (∀(q : W → Prop) . (∀(w : W) . Complete(o, w) ⟶ q(w)) ⟶ Need(p, q) ∧ (∃(w : W) . speculative(p, w) ∧ q(w)))
~~~

**范围**　从对象的必要条件转移到所有可实现最高善的实践许可项，靠任务要求对象在这些项中皆能成立。实践许可域另有非空及相容要求。

## 纯粹理性接受对象条件的需要

[AA V 4–5](<https://www.korpora.org/Kant/aa05/004.html>)

> Bedingungen des nothwendigen Objects

上帝和不死关涉受道德律规定的意志所必需的对象。康德由此说到接受这些条件的主观必然性，并把它称作纯粹理性的需要。

### 0334

推论　[`practicalNeedOfTheObject`](../../PhilosophyLean/KantCritiques.lean#L1910)

在这里说的上帝与不死中，若有意志必需的对象的条件，而且这样的条件在实践上需要接受、又不构成道德律本身的条件，则有一项在实践上需要接受的条件不构成道德律的条件。

~~~text
∀(X : 𝒰) (conditionOfObject, practicalNeed, conditionOfLaw : X ⟶ Prop) . (∀(x : X) . conditionOfObject(x) ⟶ practicalNeed(x)) ⟶ (∀(x : X) . conditionOfObject(x) ⟶ ¬conditionOfLaw(x)) ⟶ (∃(x : X) . conditionOfObject(x)) ⟶ ∃(x : X) . practicalNeed(x) ∧ ¬conditionOfLaw(x)
~~~

**范围**　论域只取这里所说的上帝和不死。序文另说自由本身就是道德律的条件。

## 思维主体在内直观中的显现

[AA V 6, 95–96](<https://www.korpora.org/Kant/aa05/006.html>)

> in der inneren Anschauung

思维着的主体在内直观中对自己显现。到批判性阐明，康德再说，主体在时间中受规定的存在服从自然必然性。

### 0335

推论　[`theThinkingSubjectInInnerIntuition`](../../PhilosophyLean/KantCritiques.lean#L1944)

若在内直观中给出的主体是现象，且在时间中受规定，而在时间中受规定的现象服从自然必然性，则就这样给出的主体而言，它是现象，服从自然必然性。

~~~text
∀(X : 𝒰) (givenInInnerIntuition, appearance, determinedInTime, subjectToNaturalNecessity : X ⟶ Prop) . (∀(x : X) . givenInInnerIntuition(x) ⟶ appearance(x)) ⟶ (∀(x : X) . givenInInnerIntuition(x) ⟶ determinedInTime(x)) ⟶ (∀(x : X) . appearance(x) ⟶ determinedInTime(x) ⟶ subjectToNaturalNecessity(x)) ⟶ ∀(x : X) . givenInInnerIntuition(x) ⟶ appearance(x) ∧ subjectToNaturalNecessity(x)
~~~

**范围**　这里把主体限于在内直观中给出的主体。时间规定的范围参看第 95–96 页。

## 在内感官中给出的我

[序第 9–13 页及注，参第 53、56、169–175、188–189 页，AA V 6–7、29–31、94–97、104](<https://www.korpora.org/Kant/aa05/006.html>)

> in der Kritik der praktischen Vernunft

康德在此接回第一批判的内直观学说。我在内感官中被给予为现象，在时间中的行动因而受自然前因规定。康德又由道德律对意志的规定说明同一主体在纯粹意识中怎样表象自己。

### 0336

推论　[`twoStandpoints`](../../PhilosophyLean/KantCritiques.lean#L1569)

若形式条件和普遍效力成立且确有自然前因，则有立法根据不是自然前因，也有自然前因不作立法根据。因此并非所有自然前因都为意志立法。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∃(x : X) . antecedent(c, x)) ⟶ (∃(x : X) . legislates(c, x) ∧ ¬antecedent(c, x)) ∧ (∃(y : X) . antecedent(c, y) ∧ ¬legislates(c, y)) ∧ ¬(∀(x : X) . antecedent(c, x) ⟶ legislates(c, x))
~~~

**范围**　结论分的是两类根据的作用。它们仍可以就同一主体的一次行动考察。

### 0337

推论　[`innerSequence`](../../PhilosophyLean/KantCritiques.lean#L1619)

若同态必有同一后继，所取阶段的状态又决定行动，则给定一次肯定行动后，不能有另一个同初态而在此处取否定行动的历程。

~~~text
∀(W, S : 𝒰) (state : W → ℕ → S) (act : W → 𝔹) (n : ℕ) . (∀(u, v : W) (i : ℕ) . state(u, i) = state(v, i) ⟶ state(u, i + 1) = state(v, i + 1)) ⟶ (∀(u, v : W) . state(u, n) = state(v, n) ⟶ act(u) = act(v)) ⟶ (∀(w : W) . act(w) = true ⟶ ¬(∃(v : W) . state(w, 0) = state(v, 0) ∧ act(v) = false))
~~~

**范围**　每步同态同后继是跨历程要求。证明未把意志的立法根据当作序列中的一个状态。

## 意识到基本法则是理性的事实

[AA V 30–31](<https://www.korpora.org/Kant/aa05/031.html>)

> ein Factum der Vernunft

康德举自由意识为例。要从这个意识推出基本法则的意识，须先已给出前者。第 31 页说自由意识恰好没有先行给出。

### 0338

推论　[`theFactOfReason`](../../PhilosophyLean/KantCritiques.lean#L2249)

若由自由意识推得基本法则的意识须先有自由意识，而自由意识没有先行给出，则康德所说的这个理性的事实不能由先在的自由意识推得。

~~~text
∀(deducedFromFreedom, freedomGivenBefore, factOfReason : Prop) . (deducedFromFreedom ⟶ freedomGivenBefore) ⟶ (¬freedomGivenBefore) ⟶ factOfReason ⟶ factOfReason ∧ ¬deducedFromFreedom
~~~

**范围**　把「理性的事实」作为康德在此给出的规定，推理只涉及从自由意识推导这一途径。

## 批判、人的义务及角色规范

[序第 14–15 页、20–21 页注，AA V 8、11，参 V 66](<https://www.korpora.org/Kant/aa05/008.html>)

> Menschenpflichten

义务原则的批判和针对人的义务分类所需材料不同。康德还借演说者与诗人能否造词说明，在特定身份下说许可或不许可，未必在谈道德义务。

### 0339

推论　[`dutiesNeedContext`](../../PhilosophyLean/KantCritiques.lean#L1991)

若两个场合原则相同而义务分类不同，就没有只读该原则能在一切场合复原分类的函数。

~~~text
∀(W, P, D : 𝒰) (principle : W → P) (division : W → D) (u, v : W) . principle(u) = principle(v) ⟶ division(u) ≠ division(v) ⟶ ¬(∃(f : P → D) . ∀(w : W) . division(w) = f(principle(w)))
~~~

**范围**　差异例必须另给。康德说还要了解作为主体的人，模型未把这些人类学条件列全。

### 0340

推论　[`rolePermission`](../../PhilosophyLean/KantCritiques.lean#L2000)

若演说者不获许可，诗人获许可，而两者的义务判断相同，则角色许可与义务判断不能处处等价。

~~~text
∀(A : 𝒰) (permit, duty : A → Prop) (orator, poet : A) . ¬permit(orator) ⟶ permit(poet) ⟶ (duty(orator) ↔ duty(poet)) ⟶ ¬(∀(a : A) . permit(a) ↔ duty(a))
~~~

**范围**　原段未指定两者的义务判断，假定两者相同是重构条件。以造词为同一活动，诗人的自由有程度限制，布尔值只取准许差异。这里比较角色许可和义务，未定义道德上的许可。

## 必然的普遍赞同的根据

[AA V 12–13](<https://www.korpora.org/Kant/aa05/013.html>)

> einer nothwendigen allgemeinen Einstimmung

序言讨论习惯所给的主观必然性。即使人人碰巧都信以为真，这种一致本身也没有提供判断符合对象的根据。

### 0341

推论　[`agreementGroundedInObjectiveValidity`](../../PhilosophyLean/KantCritiques.lean#L2008)

若判断的客观有效性为必然的普遍赞同提供根据，单凭习惯的判断又没有这种客观有效性，那么只要有客观有效的判断，就有一项能为必然赞同提供根据而不单凭习惯的判断。

~~~text
∀(X : 𝒰) (objectivelyValid, judgmentGroundsNecessaryAgreement, restsOnlyOnHabit : X ⟶ Prop) . (∀(x : X) . objectivelyValid(x) ⟶ judgmentGroundsNecessaryAgreement(x)) ⟶ (∀(x : X) . restsOnlyOnHabit(x) ⟶ ¬objectivelyValid(x)) ⟶ (∃(x : X) . objectivelyValid(x)) ⟶ ∃(x : X) . judgmentGroundsNecessaryAgreement(x) ∧ ¬restsOnlyOnHabit(x)
~~~

**范围**　判断偶然切合对象仍不能靠习惯取得客观有效性。结论涉及必然赞同的根据。确有一项客观有效的判断单列为前提。

## 因果概念的必然性和习惯

[AA V 12–13](<https://www.korpora.org/Kant/aa05/012.html>)

> Subjective Nothwendigkeit

康德说把习惯放到客观必然性的位置上，就只剩一种在表象之间作此联结的主观需要。因果概念要对对象有效还要求客观根据。

### 0342

推论　[`habitualSequenceAndNecessity`](../../PhilosophyLean/KantCritiques.lean#L2257)

若习惯本身不给出客观必然性，而因果判断的客观根据须能提供这项必然性，则单凭习惯不能给这种判断提供客观根据。

~~~text
∀(X : 𝒰) (basedOnlyOnHabit, lacksObjectiveNecessity, groundsCausalJudgment : X ⟶ Prop) . (∀(x : X) . basedOnlyOnHabit(x) ⟶ lacksObjectiveNecessity(x)) ⟶ (∀(x : X) . groundsCausalJudgment(x) ⟶ ¬lacksObjectiveNecessity(x)) ⟶ ∀(x : X) . basedOnlyOnHabit(x) ⟶ ¬groundsCausalJudgment(x)
~~~

**范围**　取序言对因果概念的讨论。

## 为老年不匮乏而储蓄

[§1 初印第 35–38 页、§3 第 46 页注，AA V 19–21、25](<https://www.korpora.org/Kant/aa05/020.html>)

> arbeiten und sparen

康德以青年时工作储蓄的劝告说明，理性可以在指定目的下告诉人应取什么手段。若另有资源，劝告的条件就不一样。他随即换到不可作虚假承诺的例子。

### 0343

推论　[`saving`](../../PhilosophyLean/KantCritiques.lean#L2268)

若有该目的且须自备便须储蓄，又有追求该目的却无须自备且无须储蓄的一例，则条件句普遍适用，持此目的而无须储蓄者无须自备。仅给目的便须储蓄、人人皆有该目的并须自备，两者都不成立。

~~~text
∀(A, I : 𝒰) (aim, needsOwn, save : A → I → Prop) . (∀(a : A) (i : I) . aim(a, i) ⟶ needsOwn(a, i) ⟶ save(a, i)) ⟶ (∃(a : A) (i : I) . aim(a, i) ∧ ¬needsOwn(a, i) ∧ ¬save(a, i)) ⟶ Universal(λ(a : A) (i : I) . aim(a, i) ⟶ needsOwn(a, i) ⟶ save(a, i)) ∧ (∀(a : A) (i : I) . aim(a, i) ⟶ ¬save(a, i) ⟶ ¬needsOwn(a, i)) ∧ ¬Universal(λ(a : A) (i : I) . aim(a, i) ⟶ save(a, i)) ∧ ¬Universal(λ(a : A) (i : I) . aim(a, i) ∧ needsOwn(a, i))
~~~

**范围**　save 始终指须储蓄。这里讨论劝告在给定目的和境况下的适用范围。

**相关校读证明**　[KpV.adviceAndMeans](../companion/KpV.md#s1)

## 康德转述休谟对数学命题的看法

[AA V 13](<https://www.korpora.org/Kant/aa05/013.html>)

> Er hielt ihre Sätze für analytisch

康德说，按休谟把数学命题看成分析命题的读法，它们仍可有必然的确定性。从这种确定性推到哲学中的综合判断，还缺少综合性这一项。

### 0344

推论　[`theAnalyticReadingOfMathematics`](../../PhilosophyLean/KantCritiques.lean#L8622)

按康德在此转述的见解，若数学命题都是分析的，分析的数学命题有必然的确定性，分析性又排除综合性，那么数学命题虽有这种确定性，却不给出综合命题的实例。

~~~text
∀(X : 𝒰) (mathematical, analytic, apodictic, synthetic : X ⟶ Prop) . (∀(x : X) . mathematical(x) ⟶ analytic(x)) ⟶ (∀(x : X) . mathematical(x) ⟶ analytic(x) ⟶ apodictic(x)) ⟶ (∀(x : X) . analytic(x) ⟶ ¬synthetic(x)) ⟶ ∀(x : X) . mathematical(x) ⟶ apodictic(x) ∧ ¬synthetic(x)
~~~

**范围**　前提属于康德转述休谟时所作的假设。此处只说明该假设下数学能给出哪类判断的实例。

## 数学仍给经验留下检验的准绳

[AA V 13–14](<https://www.korpora.org/Kant/aa05/013.html>)

> Probirstein der Erfahrung

按康德的转述，休谟至少在数学中保留经验的检验根据。若把经验论推广到一切原理，检验所需的先天根据也被排除了。

### 0345

推论　[`mathematicsAsATouchstone`](../../PhilosophyLean/KantCritiques.lean#L9157)

若推广到一切原理的经验论排除先天原理，而经验的检验根据须在先天原理中找到，则这种经验论排除了上述检验根据。

~~~text
∀(unrestrictedEmpiricism, allowsPriorPrinciples, hasTouchstone : Prop) . (unrestrictedEmpiricism ⟶ ¬allowsPriorPrinciples) ⟶ (hasTouchstone ⟶ allowsPriorPrinciples) ⟶ unrestrictedEmpiricism ⟶ ¬hasTouchstone
~~~

**范围**　检验根据一词依第 13 页下接第 14 页的 Probirstein。

## 把经验论推广到数学产生的冲突

[AA V 13–14](<https://www.korpora.org/Kant/aa05/013.html>)

> die unendliche Theilbarkeit des Raumes

序言在说明数学命题的地位后转到二律背反。康德说，数学证明空间无限可分，普遍的经验论却不能容许这个结论。

### 0346

推论　[`divisibilityAndGeneralEmpiricism`](../../PhilosophyLean/KantCritiques.lean#L9166)

若接受数学证明就须承认空间无限可分，而将经验论推广到一切原理又排除这个结论，则接受该证明就承认无限可分，并排除这样推广的经验论。

~~~text
∀(admitsProof, allowsInfiniteDivision, generalEmpiricism : Prop) . (admitsProof ⟶ allowsInfiniteDivision) ⟶ (generalEmpiricism ⟶ ¬allowsInfiniteDivision) ⟶ admitsProof ⟶ allowsInfiniteDivision ∧ ¬generalEmpiricism
~~~

**范围**　取数学证明已成立为前提。康德在这里明说讨论的是把数学也包括在内的经验论。

## 不可作虚假承诺这一规则

[AA V 20–21](<https://www.korpora.org/Kant/aa05/021.html>)

> niemals lügenhaft versprechen

作虚假承诺所求的目的可能实现，也可能落空。康德把规则所规定的限制在意欲本身，又明说还须看这条规则在实践上是否正确。

### 0347

推论　[`prohibitionOfFalsePromises`](../../PhilosophyLean/KantCritiques.lean#L9176)

若一个定言命令在实践上正确便是法则，实践法则又只涉及意志，则不可虚假承诺的命令在满足实践正确性这一条件时，既是法则，也只涉及意志。

~~~text
∀(X : 𝒰) (categorical, practicallyCorrect, practicalLaw, concernsWill : X ⟶ Prop) . (∀(x : X) . categorical(x) ⟶ practicallyCorrect(x) ⟶ practicalLaw(x)) ⟶ (∀(x : X) . practicalLaw(x) ⟶ concernsWill(x)) ⟶ ∀(x : X) . categorical(x) ⟶ practicallyCorrect(x) ⟶ practicalLaw(x) ∧ concernsWill(x)
~~~

**范围**　原文以不可作虚假承诺为例。式中「定言的」和「实践上正确」两项都须具备。

## 命令的语气和规定意志的根据

[§§1–3，第 37–47 页，AA V 20–26](<https://www.korpora.org/Kant/aa05/021.html>)

> er solle niemals lügenhaft

在禁止虚假承诺时，康德把命令适用的范围从特定目的扩展到意志本身。对象的现实存在带来的快感若先充当规定根据，规则就依赖只能从经验中认识的条件。

### 0348

推论　[`materialCannotLegislate`](../../PhilosophyLean/KantCritiques.lean#L771)

若有效必须先有某欲求，且该欲求在至少一人一种情形下缺席，就不能对所有人所有情形有效。

~~~text
∀(A, I : 𝒰) (valid : A → I → Prop) . Material(valid) ⟶ ¬Universal(valid)
~~~

**范围**　Material 已经包含欲求缺席的实例。为何质料性的根据必容许这种差异还得看原文。

### 0349

推论　[`variableGround`](../../PhilosophyLean/KantCritiques.lean#L2282)

若有效要求欲求、欲求要求愉悦，同一人在一处有效而在另一处缺少愉悦，则一处有愉悦、另一处无相应欲求，且普遍效力不成立。

~~~text
∀(A, I : 𝒰) (valid, desire, joy : A → I → Prop) . (∀(a : A) (i : I) . valid(a, i) ⟶ desire(a, i)) ⟶ (∀(a : A) (i : I) . desire(a, i) ⟶ joy(a, i)) ⟶ (∃(a : A) (i, j : I) . valid(a, i) ∧ ¬joy(a, j)) ⟶ (∃(a : A) (i, j : I) . joy(a, i) ∧ ¬desire(a, j)) ∧ ¬Universal(valid)
~~~

**范围**　把根据和感受之间的依赖列成两个单向条件。变动的见证只需同一主体的两个处境。

## 为赶上打猎而退还未读的书

[AA V 22–23](<https://www.korpora.org/Kant/aa05/023.html>)

> um die Jagd nicht zu versäumen

同一人可以把难得读到的好书退还，以免耽误打猎。若决定选择的是预期的愉快，表象来源不同并不妨碍依愉快的程度比较。

### 0350

推论　[`pleasureAsTheMeasureOfChoice`](../../PhilosophyLean/KantCritiques.lean#L2294)

若有预期的愉快实际规定了欲求，且凡如此规定欲求的愉快都须经验地认识、都属于自爱原则，就有一个规定欲求的根据兼具这两项规定。

~~~text
∀(X : 𝒰) (expectedPleasure, determinesDesire, empiricalGround, belongsToSelfLove : X ⟶ Prop) . (∀(x : X) . expectedPleasure(x) ⟶ determinesDesire(x) ⟶ empiricalGround(x)) ⟶ (∀(x : X) . expectedPleasure(x) ⟶ determinesDesire(x) ⟶ belongsToSelfLove(x)) ⟶ (∃(x : X) . expectedPleasure(x) ∧ determinesDesire(x)) ⟶ ∃(x : X) . determinesDesire(x) ∧ empiricalGround(x) ∧ belongsToSelfLove(x)
~~~

**范围**　同一愉快同时是欲求的规定根据和分类的根据。书与打猎说明在这个条件下比较所据的量。

## 对象和手段都取得一致

[AA V 26](<https://www.korpora.org/Kant/aa05/026.html>)

> diese Einhelligkeit wäre selbst doch nur zufällig

康德设定有限理性者在苦乐的对象以及取得或避免它们的手段上全都想得一样。即便如此，自爱的规定根据仍然仅具有主观的经验效力。

### 0351

推论　[`contingentAgreementOnObjectsAndMeans`](../../PhilosophyLean/KantCritiques.lean#L777)

若对象和手段上的一致仍是偶然的，而偶然的一致不能给出必然根据，则在康德设定的两项都一致时，这种一致仍然偶然，不能给出必然根据。

~~~text
∀(agreeOnObjects, agreeOnMeans, contingentConcurrence, givesNecessaryGround : Prop) . (agreeOnObjects ⟶ agreeOnMeans ⟶ contingentConcurrence) ⟶ (contingentConcurrence ⟶ ¬givesNecessaryGround) ⟶ agreeOnObjects ⟶ agreeOnMeans ⟶ contingentConcurrence ∧ ¬givesNecessaryGround
~~~

**范围**　据此排除自爱立法还用到一项条件，即实践法则要求其规定根据具有必然性。

## 物主死后无人能举证的寄存

[§4 注第 49 页，AA V 27](<https://www.korpora.org/Kant/aa05/027.html>)

> dessen Eigenthümer verstorben ist

康德设定手边有一笔寄存，物主去世且未留字据。为了安全地增加财产而否认这样的寄存，一旦成为谁都可用的法则，便会损及寄存本身得以成立的条件。

### 0352

推论　[`selfDefeat`](../../PhilosophyLean/KantCritiques.lean#L800)

就无人能够证明的寄存而言，若每人都可抵赖，而这种许可使任何人都不再指望从有权抵赖者那里取回寄物，又规定交付以返还预期为条件，就不再有寄存。

~~~text
∀(A : 𝒰) (d : Deposit(A)) . Public(d) ⟶ (∀(a : A) . mayDeny(d, a)) ⟶ ¬Viable(d)
~~~

**范围**　Public 在这里含许可消除预期这一实质后果。仅仅让人知道准则，尚不足以代入。

## 物主去世而未留凭据的寄存

[AA V 27](<https://www.korpora.org/Kant/aa05/027.html>)

> keine Handschrift

能否举证在康德提出的法则中限定了否认寄存的许可范围。物主已死且未留凭据，给出用来检验这条准则的一笔寄存。

### 0353

推论　[`aDepositNoOneCanProve`](../../PhilosophyLean/KantCritiques.lean#L807)

若拟议的规则容许否认一切无人能证明的寄存，而手中这笔寄存确实无人能证明，则有一笔适用该许可的寄存。

~~~text
∀(X : 𝒰) (deposit, unprovable, mayBeDenied : X ⟶ Prop) . (∀(x : X) . deposit(x) ⟶ unprovable(x) ⟶ mayBeDenied(x)) ⟶ (∃(x : X) . deposit(x) ∧ unprovable(x)) ⟶ ∃(x : X) . deposit(x) ∧ mayBeDenied(x)
~~~

**范围**　无人能够举证是这个实例单列的条件，并非只由物主去世推出。

**相关校读证明**　[KpV.expectationOfReturn](../companion/KpV.md#s2)

## 增加财产的准则应用到寄存

[AA V 27](<https://www.korpora.org/Kant/aa05/027.html>)

> alle sichere Mittel

康德先给出用一切安全手段增加财产的准则，再给出物主死后无人能够证明交付的寄存。这项手段的应用恰以有此种寄存为条件。

### 0354

推论　[`theMaximOfEnlargingProperty`](../../PhilosophyLean/KantCritiques.lean#L2349)

若把这条准则立为普遍法则就容许抵赖，普遍许可抵赖又会使寄存不再可能，而眼下可用的这项手段须以寄存为条件，则在要求保留这项手段的情况下不能把这条准则立为法则。

~~~text
∀(maximAdmissible, allowsDenial, depositPossible, availableMeans : Prop) . (maximAdmissible ⟶ allowsDenial) ⟶ (allowsDenial ⟶ ¬depositPossible) ⟶ (availableMeans ⟶ depositPossible) ⟶ availableMeans ⟶ ¬maximAdmissible
~~~

**范围**　普遍许可的后果依第 27 页原句。手段须能应用于寄存，是依康德所举的使用场合补出的条件。

**相关校读证明**　[KpV.meansPresupposeDeposit](../companion/KpV.md#s3)

## 弗朗索瓦一世和查理五世都想得到米兰

[§4 注第 50–51 页，AA V 28](<https://www.korpora.org/Kant/aa05/028.html>)

> mein Bruder Karl haben will

康德借一句笑谈说明以各自的幸福为根据时的冲突。据传，弗朗索瓦一世向皇帝查理五世表示，他也想要查理所要的米兰。“我的兄弟查理”是君主间的称呼。

### 0355

例证　[`milan`](../../PhilosophyLean/KantCritiques.lean#L2306)

若至少有两位不同的争取者，给每一位都能分别指定他自己为归属者。没有一位归属者等于所有争取者，也没有从同一输入给出这种结果的函数。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(x : A) . ∃(award : A) . award = x) ∧ ¬(∃(award : A) . ∀(x : A) . award = x) ∧ ¬(∃(common : 𝟙 → A) . ∀(x : A) . x = common(⋆))
~~~

**范围**　用一个位置表示排他归属。式中不判断两位君主各自取得米兰的实际可能性。

## 从立法形式推到自由，再从自由确定法则

[§§5–6，第 51–53 页，AA V 28–29，参序第 5 页注](<https://www.korpora.org/Kant/aa05/029.html>)

> weisen also wechselweise auf einander

先假定唯有准则的立法形式能规定意志，问这种意志的性质。再假定意志自由，问什么样的法则能够规定它。两个方向都用到对质料或形式来源的说明。

### 0356

推论　[`fromForm`](../../PhilosophyLean/KantCritiques.lean#L1536)

若立法根据恰为形式，而作为立法根据的形式不属现象，则凡立法根据都不属现象。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ FormAlone(determines(rule(c))) ⟶ Free(c)
~~~

**范围**　从种类回到具体根据，要用结构中种类和实例的对应。此处取自由的消极规定。

### 0357

推论　[`fromFreedom`](../../PhilosophyLean/KantCritiques.lean#L1541)

若质料作为规定根据总属现象，而立法根据不属现象，则惟有形式规定。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . SensibleMatter(c) ⟶ Free(c) ⟶ FormAlone(determines(rule(c)))
~~~

**范围**　由自由排除质料。再由形式和质料穷尽且实际有根据得到形式，后两点已内置。

## 在认识中先遇到道德律

[AA V 29–30](<https://www.korpora.org/Kant/aa05/029.html>)

> wovon unsere Erkenntniß

§6 注在说自由和无条件的实践法则相互指引以后，转而考察我们认识的开端。自由的第一个概念是否定的，经验又只给出现象的规律。

### 0358

推论　[`consciousnessOfTheLawComesFirst`](../../PhilosophyLean/KantCritiques.lean#L1595)

若认识的开端限于自由或法则，而从自由开始就须直接意识到它或从经验推出它，这两条途径又都被排除，那么认识须从法则开始。

~~~text
∀(beginsWithFreedom, immediateFreedom, derivedFromExperience, beginsWithLaw : Prop) . (beginsWithFreedom ⟶ immediateFreedom ∨ derivedFromExperience) ⟶ (¬immediateFreedom) ⟶ (¬derivedFromExperience) ⟶ (beginsWithFreedom ∨ beginsWithLaw) ⟶ beginsWithLaw
~~~

**范围**　候选的开端和对自由的两种认识途径都依 §6 注。这里说认识的次序。

## 神圣意志也在实践法则之下

[AA V 32](<https://www.korpora.org/Kant/aa05/032.html>)

> keiner dem moralischen Gesetze

神圣意志不能采纳违反道德律的准则。法则仍适用于它，对于可能违背法则的意志才有约束和义务。

### 0359

推论　[`aHolyWillUnderTheLaw`](../../PhilosophyLean/KantCritiques.lean#L2339)

若神圣意志受实践法则规定且不可能采纳违反法则的准则，而义务的约束以这种可能性为条件，则神圣意志仍受法则规定，却无此种义务约束。

~~~text
∀(X : 𝒰) (holy, underPracticalLaw, contraryMaximPossible, boundAsDuty : X ⟶ Prop) . (∀(x : X) . holy(x) ⟶ underPracticalLaw(x)) ⟶ (∀(x : X) . holy(x) ⟶ ¬contraryMaximPossible(x)) ⟶ (∀(x : X) . boundAsDuty(x) ⟶ contraryMaximPossible(x)) ⟶ ∀(x : X) . holy(x) ⟶ underPracticalLaw(x) ∧ ¬boundAsDuty(x)
~~~

**范围**　所说的约束专指对可能违背法则的意志所用的强制。

## 剔除质料作为规定根据后余下立法形式

[§4，AA V 27，参 §§5–6，AA V 28–29](<https://www.korpora.org/Kant/aa05/027.html>)

> die bloße Form einer allgemeinen Gesetzgebung

康德在此从法则中抽去一切质料作为意志的规定根据，留下普遍立法的形式。在下列重构中，法则有规定根据和形式、质料穷尽可选的根据各为一项条件。

### 0360

概念与条件　[`reciprocal`](../../PhilosophyLean/KantCritiques.lean#L824)

只要有某种规定根据，且种类限为形式和质料，则恰由形式规定当且仅当排除质料规定。

~~~text
∀(d : Ground → Prop) . (∃(g : Ground) . d(g)) ⟶ (FormAlone(d) ↔ Independent(d))
~~~

**范围**　此处 Independent 只是否定质料规定。与第 356、357 项排除现象的自由相联，仍须说明形式与质料从何而来。

## 绞架前能否拒绝伪证

[§6 注第 54 页，AA V 30，参第 171 页](<https://www.korpora.org/Kant/aa05/030.html>)

> ein falsches Zeugniß

先问眼前享乐后立即处死能否压过欲望，再问君主要人诬陷一个正直者、以处死相威胁时能否拒绝。康德把不能预断自己将怎样做和承认自己能够怎样做放在同一回答里。

### 0361

推论　[`refusal`](../../PhilosophyLean/KantCritiques.lean#L1925)

若至少有一个可行答复合乎要求，而合乎要求排除伪证，就有一个可行答复不作伪证。

~~~text
∀(W : 𝒰) (openTo, right, falseWitness : W → Prop) . (∃(w : W) . openTo(w) ∧ right(w)) ⟶ (∀(w : W) . right(w) ⟶ ¬falseWitness(w)) ⟶ CanRefuse(openTo, falseWitness)
~~~

**范围**　由应当通向能够的关键工作放在第一项可行性里。模型没有从命令的句法推出行动能力。

## 受死亡威胁时承认自己能够拒绝

[AA V 30](<https://www.korpora.org/Kant/aa05/030.html>)

> daß er etwas kann

君主要人作伪证陷害正直者，并以死刑相威胁。被问者或许不敢保证自己会怎样做，仍须承认有能力拒绝。

### 0362

推论　[`acknowledgementOfAbilityUnderThreat`](../../PhilosophyLean/KantCritiques.lean#L1934)

若意识到义务便承认自己能够拒绝，并由此认识自己的自由，那么在被问者意识到义务却未保证自己会拒绝的情形中，他承认这种能力和自由，同时仍未作出保证。

~~~text
∀(consciousOfDuty, admitsCanRefuse, recognizesFreedom, assuresRefusal : Prop) . (consciousOfDuty ⟶ admitsCanRefuse) ⟶ (consciousOfDuty ⟶ admitsCanRefuse ⟶ recognizesFreedom) ⟶ consciousOfDuty ⟶ (¬assuresRefusal) ⟶ admitsCanRefuse ∧ recognizesFreedom ∧ ¬assuresRefusal
~~~

**范围**　康德说被问者或许不敢肯定自己将怎样做。未作保证只取作这一情形的前提。

## 自律和意欲的对象

[§§7–8 第 54–61 页及第 72–87 页，AA V 31–34、41–48](<https://www.korpora.org/Kant/aa05/034.html>)

> alles Wollen auch einen Gegenstand

康德承认一切意欲都要有所欲。他以他人的幸福为例，说明把它作为意欲的对象和以同情的欲求作为准则有效的条件，对准则的普遍性有不同影响。

### 0363

推论　[`autonomy`](../../PhilosophyLean/KantCritiques.lean#L848)

在给定立法结构里，若效力遍及所有主体和好恶条件，则只有形式作规定根据且排除了质料。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ FormAlone(determines(l)) ∧ Independent(determines(l))
~~~

**范围**　普遍效力是输入。以质料立法必依赖可变欲求、形式质料两类穷尽且确有根据，都是结构的规定。

## 他人幸福作为意欲的对象

[AA V 34](<https://www.korpora.org/Kant/aa05/034.html>)

> fremder Wesen Glückseligkeit

把他人的幸福作为意欲的对象时，若须事先有同情的欲求，这个条件就须在有关主体身上预先给出。康德说并不能在所有理性者身上先作这种假定。

### 0364

推论　[`theHappinessOfOthersAsObject`](../../PhilosophyLean/KantCritiques.lean#L2707)

若法则普遍有效而又以先在的同情欲求为条件便须能对所有主体预设该欲求，但不能如此预设，则普遍有效的法则不能以这种欲求为先决条件。

~~~text
∀(antecedentDesireRequired, universallyPresupposed, lawHoldsForAll : Prop) . (antecedentDesireRequired ⟶ lawHoldsForAll ⟶ universallyPresupposed) ⟶ (¬universallyPresupposed) ⟶ lawHoldsForAll ⟶ ¬antecedentDesireRequired
~~~

**范围**　所排除的作用是预先规定法则的效力。他人幸福仍可成为意欲的对象。

## 自律和意欲的对象

[§§7–8 第 54–61 页及第 72–87 页，AA V 31–34、41–48](<https://www.korpora.org/Kant/aa05/034.html>)

> alles Wollen auch einen Gegenstand

康德承认一切意欲都要有所欲。他以他人的幸福为例，说明把它作为意欲的对象和以同情的欲求作为准则有效的条件，对准则的普遍性有不同影响。

### 0365

推论　[`antecedentEndCannotLegislate`](../../PhilosophyLean/KantCritiques.lean#L2717)

若准则有效要求预先给定某个目的，且有一人一情形没有该目的，则准则不普遍有效。

~~~text
∀(A, I : 𝒰) (valid, endGiven : A → I → Prop) . (∀(a : A) (i : I) . valid(a, i) ⟶ endGiven(a, i)) ⟶ (∃(a : A) (i : I) . ¬endGiven(a, i)) ⟶ ¬Universal(valid)
~~~

**范围**　缺失一例是反证所需见证。由法则本身规定的目的如何取得，尚未讨论。

## 友人为所作伪证辩解

[AA V 35–36](<https://www.korpora.org/Kant/aa05/035.html>)

> eines falschen abgelegten Zeugnisses

友人历数伪证带来的好处，细说他怎样避免败露。听到他把这件事当成履行人的义务，康德说，听者会当面发笑或厌恶地退避。

### 0366

推论　[`theFriendsDefenceOfFalseTestimony`](../../PhilosophyLean/KantCritiques.lean#L2725)

若伪证违反义务，而凭获利使它得到辩护就须同义务相容，则在友人已作伪证并从中得利的场合，虽有这些好处，凭它们作的辩护仍不能成立。

~~~text
∀(testifiedFalsely, securedAdvantage, justifiedByAdvantage, consistentWithDuty : Prop) . (testifiedFalsely ⟶ ¬consistentWithDuty) ⟶ (justifiedByAdvantage ⟶ consistentWithDuty) ⟶ testifiedFalsely ⟶ securedAdvantage ⟶ securedAdvantage ∧ ¬justifiedByAdvantage
~~~

**范围**　伪证违反义务在式中明列为前提。这个判断没有从友人的得失中推出。

## 伪证者、受罚者和自我满意

[§8 注二，第 62–68 页，AA V 35–39](<https://www.korpora.org/Kant/aa05/035.html>)

> eines falschen abgelegten Zeugnisses

友人拿好处替自己的伪证辩护，另一例中，推荐管家的人用他精于自利来说明他值得信赖。康德用这两个例子辨别幸福和义务的标准，再考察行动能力、处罚的正当性和履行义务后的自我满意。

### 0367

推论　[`powerConditionSeparatesPrescriptions`](../../PhilosophyLean/KantCritiques.lean#L2745)

若道德上要求的都能做到，而至少有一样幸福所要求的做不到，则两套要求并不处处等价。

~~~text
∀(A, I : 𝒰) (moral, happiness, canDo : A → I → Prop) . (∀(a : A) (i : I) . moral(a, i) ⟶ canDo(a, i)) ⟶ (∃(a : A) (i : I) . happiness(a, i) ∧ ¬canDo(a, i)) ⟶ ¬(∀(a : A) (i : I) . moral(a, i) ↔ happiness(a, i))
~~~

**范围**　“要求便能做”是论证前提，幸福方面也须给出缺少手段或能力的实例。

## 刑罚本身须先有根据

[AA V 37](<https://www.korpora.org/Kant/aa05/037.html>)

> für sich selbst gerechtfertigt sein

惩罚者可以兼有使受罚者日后受益的善意。康德仍要求刑罚作为所施加的恶先有它本身的正当根据。

### 0368

推论　[`justificationOfPunishment`](../../PhilosophyLean/KantCritiques.lean#L2756)

若一种刑罚要获准须先就所施加的恶本身取得正当根据，那么只要有一项虽为受罚者日后着想却缺此根据的刑罚，便有一项怀着善意而不能获准的刑罚。

~~~text
∀(X : 𝒰) (punishment, permissible, justifiedAsEvil, intendedBenefit : X ⟶ Prop) . (∀(x : X) . punishment(x) ⟶ permissible(x) ⟶ justifiedAsEvil(x)) ⟶ (∃(x : X) . punishment(x) ∧ intendedBenefit(x) ∧ ¬justifiedAsEvil(x)) ⟶ ∃(x : X) . punishment(x) ∧ intendedBenefit(x) ∧ ¬permissible(x)
~~~

**范围**　康德说明刑罚须先有正当根据。具体缺少这种根据而有善意的一项作为条件另给。

## 自我满意所预设的义务意识

[AA V 38](<https://www.korpora.org/Kant/aa05/038.html>)

> vor aller Rücksicht auf diese Zufriedenheit

在意识到自己合乎义务时的满意中，义务的重要性已经受到重视。康德用这种先后关系说明这份满意在道德原则中的地位。

### 0369

推论　[`satisfactionPresupposesAppreciationOfDuty`](../../PhilosophyLean/KantCritiques.lean#L2767)

若履行义务的满意以先已重视义务为条件，凡以此为条件的感受都不能最初奠定义务，则这份满意既预设上述重视，也不能成为最初根据。

~~~text
∀(X : 𝒰) (satisfactionFromDuty, valuesDutyAlready, firstGroundOfDuty : X ⟶ Prop) . (∀(x : X) . satisfactionFromDuty(x) ⟶ valuesDutyAlready(x)) ⟶ (∀(x : X) . valuesDutyAlready(x) ⟶ ¬firstGroundOfDuty(x)) ⟶ ∀(x : X) . satisfactionFromDuty(x) ⟶ valuesDutyAlready(x) ∧ ¬firstGroundOfDuty(x)
~~~

**范围**　先后次序就根据和依赖而说。后一前提明写以义务为前提的感受不能反过来给义务奠基。

## 质料规定根据的表格

[§8 注二第 68–71 页，初印第 69 页表，AA V 39–41](<https://www.korpora.org/Kant/aa05/040.html>)

> Praktische materiale Bestimmungsgründe

表中先区分主观和客观，再分外在和内在。教育、政制、身体感受、道德感、完善和神意是所举的六项。各家名字标的是康德在这里怎样归类，解释各家仍要回到各自作品。

### 0370

概念与条件　[`eachCellRepresented`](../../PhilosophyLean/KantCritiques.lean#L2807)

给定任一立场和位置，六个名称中至少有一个落在这一格。

~~~text
∀(s : Standpoint) (l : Location) . ∃(g : NamedMaterialGround) . standpoint(g) = s ∧ location(g) = l
~~~

**范围**　四格不空并不等于所有学说已经列尽。允许同一格内再有其他根据时，此结论依然成立。

### 0371

推论　[`formalConclusion`](../../PhilosophyLean/KantCritiques.lean#L2831)

在所用立法结构中，只要效力普遍，就只有形式为规定根据且无质料规定。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ FormAlone(determines(l)) ∧ Independent(determines(l))
~~~

**范围**　复用第 363 项的结构推论。表中列出六名这一事实没有承担从所有候选中排除质料的工作。

## 道德律的演绎与自由的积极规定

[第一章一，第 72–82 页，参 167–168 页，AA V 41–47、92–93](<https://www.korpora.org/Kant/aa05/046.html>)

> Deduction des moralischen Gesetzes

道德律直接规定意志，给自由这种因果性以实践上的规定。康德在此把道德律本身作为演绎自由能力的原则。对立法形式的说明使自由在独立于感性规定以外还有积极的含义。

### 0372

推论　[`twoDescriptions`](../../PhilosophyLean/KantCritiques.lean#L3623)

若形式作为根据不属现象而质料作为根据属现象，则仅由形式规定与立法不依现象等价，后者又与排除质料等价。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ SensibleMatter(c) ⟶ (FormAlone(determines(rule(c))) ↔ Free(c)) ∧ (Free(c) ↔ Independent(determines(rule(c))))
~~~

**范围**　两项来源假设及根据分类共同支撑双向关系。参与等价的三个谓词还没有“普遍有效”。

### 0373

推论　[`positiveDetermination`](../../PhilosophyLean/KantCritiques.lean#L3637)

若形式条件和普遍效力成立，立法根据都不属现象，确有立法根据具形式且不属现象，并且每一立法根据都如此。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ Free(c) ∧ (∃(x : X) . ByReason(c, x)) ∧ (∀(x : X) . legislates(c, x) ⟶ ByReason(c, x))
~~~

**范围**　单列存在项避免没有任何规定时全称空真。ByReason 就取这三项要求，没有说明实践作用的物理机制。

## 道德律作为演绎自由的原理

[AA V 46–48](<https://www.korpora.org/Kant/aa05/048.html>)

> Princip der Deduction der Freiheit

康德把道德律本身用作演绎自由的原理。思辨理性曾须把自由当作至少可能的概念，道德律现在给这一因果性以实践的规定。

### 0374

推论　[`moralLawAsPrincipleOfDeduction`](../../PhilosophyLean/KantCritiques.lean#L3649)

若已给出的道德律规定了自由的因果性，这一规定又使自由取得实践实在性，则依实践实在性超出单纯设想的前提，自由在此用法中已有规定和实在性。

~~~text
∀(lawGiven, determinesFreeCausality, practicalReality, merelyProblematic : Prop) . (lawGiven ⟶ determinesFreeCausality) ⟶ (determinesFreeCausality ⟶ practicalReality) ⟶ (practicalReality ⟶ ¬merelyProblematic) ⟶ lawGiven ⟶ determinesFreeCausality ∧ practicalReality ∧ ¬merelyProblematic
~~~

**范围**　这里取原文所说的演绎方向，结论限于实践运用。

## 原型和感性世界中的摹本

[AA V 43](<https://www.korpora.org/Kant/aa05/043.html>)

> natura ectypa

道德律给出理智世界的形式。这一理念能规定意志，在感性世界中产生的可能效果又须保留自然法则。

### 0375

推论　[`archetypeAndSensibleCopy`](../../PhilosophyLean/KantCritiques.lean#L3661)

若有感性世界中的摹本，而摹本包含的相应效果既出自原型理念对意志的规定又保全自然法则，就有这种保全自然法则的效果。

~~~text
∀(X : 𝒰) (sensibleCopy, effectOfIdea, preservesNaturalLaw : X ⟶ Prop) . (∀(x : X) . sensibleCopy(x) ⟶ effectOfIdea(x)) ⟶ (∀(x : X) . sensibleCopy(x) ⟶ preservesNaturalLaw(x)) ⟶ (∃(x : X) . sensibleCopy(x)) ⟶ ∃(x : X) . effectOfIdea(x) ∧ preservesNaturalLaw(x)
~~~

**范围**　摹本的存在是条件。第 43 页所说的是理念作为规定根据可能产生的效果。

## 原型、摹本及两条准则的检验

[第一章一，第 74–81 页，AA V 43–46，参第 123 页](<https://www.korpora.org/Kant/aa05/044.html>)

> als allgemeines Naturgesetz

法则给感性自然提供一种可思想的秩序，同时须保留自然机制。康德请读者把作证、任意处分生命等准则当成普遍自然法则，考察这样的自然能否维持。几种检验所需的“普遍”各有所指。

### 0376

推论　[`testimony`](../../PhilosophyLean/KantCritiques.lean#L3672)

若能作证据就排除被看作虚假，而所有陈述都被看作虚假，则没有陈述还能作证据。

~~~text
∀(X : 𝒰) (evidence, seenFalse : X → Prop) . (∀(x : X) . evidence(x) ⟶ ¬seenFalse(x)) ⟶ (∀(x : X) . seenFalse(x)) ⟶ ¬(∃(x : X) . evidence(x))
~~~

**范围**　所说是被当作故意不实。由暗中作伪到普遍被识破另有一步。

## 作为证据的陈述所受的约束

[AA V 44](<https://www.korpora.org/Kant/aa05/044.html>)

> Aussagen für beweisend

康德把作证的准则当作普遍自然法则来考察。在这样的秩序中，承认一项陈述有证明力又把它看作有意作假，两个判断不能并立。

### 0377

推论　[`truthfulnessInGivingEvidence`](../../PhilosophyLean/KantCritiques.lean#L3679)

若在所考察的秩序中，有证明力的陈述不能同时被看作有意作假，便不存在既算作证据又被看作有意作假的陈述。

~~~text
∀(X : 𝒰) (evidence, regardedAsDeliberateFalsehood : X ⟶ Prop) . (∀(x : X) . evidence(x) ⟶ ¬regardedAsDeliberateFalsehood(x)) ⟶ ¬(∃(x : X) . evidence(x) ∧ regardedAsDeliberateFalsehood(x))
~~~

**范围**　两处判断都依原文的 gelten，记陈述在这种秩序中怎样被看待。

## 任意结束生命的准则和持久的自然秩序

[AA V 44](<https://www.korpora.org/Kant/aa05/044.html>)

> keine bleibende Naturordnung

自由处分生命一例要求按照准则所立的法则能够保持一种自然。康德说，人人可任意结束生命的体制不能持久。

### 0378

推论　[`anEnduringOrderOfNature`](../../PhilosophyLean/KantCritiques.lean#L3689)

若通过检验的体制须能维持一种自然，而容许任意结束生命的体制不能维持这种秩序，则这样的体制不能通过检验。

~~~text
∀(X : 𝒰) (passesTest, sustainsNature, permitsArbitraryEnding : X ⟶ Prop) . (∀(x : X) . passesTest(x) ⟶ sustainsNature(x)) ⟶ (∀(x : X) . permitsArbitraryEnding(x) ⟶ ¬sustainsNature(x)) ⟶ ∀(x : X) . permitsArbitraryEnding(x) ⟶ ¬passesTest(x)
~~~

**范围**　不持久是康德在这里给出的判断。证明依赖该判断。

## 实践课题中的意志规定

[AA V 45–46](<https://www.korpora.org/Kant/aa05/045.html>)

> nicht auf den Erfolg

康德从所欲对象能否实现，转回自由意志的准则本身由什么规定。

### 0379

推论　[`lawfulnessOfWilling`](../../PhilosophyLean/KantCritiques.lean#L3698)

若意欲合乎纯粹理性的法则已满足此处的实践条件，而且有这种意欲未能实行的场合，则有满足这一条件而未能实行的场合。

~~~text
∀(X : 𝒰) (lawfulWilling, meetsPracticalCondition, executed : X ⟶ Prop) . (∀(x : X) . lawfulWilling(x) ⟶ meetsPracticalCondition(x)) ⟶ (∃(x : X) . lawfulWilling(x) ∧ ¬executed(x)) ⟶ ∃(x : X) . meetsPracticalCondition(x) ∧ ¬executed(x)
~~~

**范围**　未实行的场合作为前提另给。这里检验的是意志的规定根据。

## 在自然机制中回溯条件

[AA V 48–49](<https://www.korpora.org/Kant/aa05/049.html>)

> vom Bedingten zur Bedingung

从结果回溯其经验条件时，康德仍承认自然机制的要求。道德律对自由因果性的规定关乎意志。

### 0380

推论　[`indefiniteRegressAndPracticalDetermination`](../../PhilosophyLean/KantCritiques.lean#L3708)

若经验事件有自然条件，可归责的行动又在实践法则之下，则给定一项兼有这两种规定的行动，可以对它同时指出自然条件和实践法则的适用。

~~~text
∀(X : 𝒰) (empiricalEvent, hasNaturalCondition, imputableAct, underPracticalLaw : X ⟶ Prop) . (∀(x : X) . empiricalEvent(x) ⟶ hasNaturalCondition(x)) ⟶ (∀(x : X) . imputableAct(x) ⟶ underPracticalLaw(x)) ⟶ (∃(x : X) . empiricalEvent(x) ∧ imputableAct(x)) ⟶ ∃(x : X) . hasNaturalCondition(x) ∧ underPracticalLaw(x)
~~~

**范围**　同一行动处在两种关系中为前提，参序第 6 页脚注。式中只写回溯条件的一步。

## 同一行动与两种因果说明

[第一章一、二，第 80–98 页，AA V 46–55](<https://www.korpora.org/Kant/aa05/049.html>)

> Begriff der Ursache

法则提供自由的实践规定，第一批判的因果范畴则约束事件经验。康德容许同一行动在时间中的发生接受因果说明，作为可归责的行为又涉及意志的规定根据。

### 0381

推论　[`oneAction`](../../PhilosophyLean/KantCritiques.lean#L3720)

若该行动是事件经验，图型要求的前项均属其自然前因，并有形式条件和普遍效力，再给立法根据作原因及理论认识须经现象直观两项要求，就有不同的两项。一个在先且不立法，一个依理性立法、算原因却不被理论认识。

~~~text
∀(A, I, R, S : 𝒰) (t : Stream(R, S)) (u : Understanding(t)) (k : Schema(u)) (m : ℕ) . Experience(t, u, m) ⟶ (∀(c : Account(A, I, R)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(x : R) . requiresBefore(k, x, item(t, m)) ⟶ antecedent(c, x)) ⟶ (∀(cause, intuition, known : R → Prop) . (∀(x : R) . legislates(c, x) ⟶ cause(x)) ⟶ (∀(x : R) . known(x) ⟶ intuition(x)) ⟶ (∀(x : R) . intuition(x) ⟶ appears(c, x)) ⟶ (∃(y, x : R) . order(k, m, y, item(t, m)) ∧ antecedent(c, y) ∧ ¬legislates(c, y) ∧ ByReason(c, x) ∧ cause(x) ∧ ¬known(x) ∧ y ≠ x)))
~~~

**范围**　立法和原因谓词都限于这一次行动。相同的行动指标和前项对应把两种说明接上。没有把理性原因安排为时间系列中更早的一件事。

## 纯粹意志的因果性在实践中的运用

[AA V 50, 55–56](<https://www.korpora.org/Kant/aa05/056.html>)

> die Beschaffenheit eines Wesens

要用因果概念指明有纯粹意志的存在者，所取的只是它与自由、道德律的联系。

### 0382

推论　[`noTheoreticalInsightFromPracticalUse`](../../PhilosophyLean/KantCritiques.lean#L3736)

若这种实践运用容许以因果性来指明有纯粹意志者，又不给出对其本性的理论洞见，则有这种运用时便有一项因果规定而无相应的理论洞见。

~~~text
∀(X : 𝒰) (practicalUse, causalDescription, theoreticalInsight : X ⟶ Prop) . (∀(x : X) . practicalUse(x) ⟶ causalDescription(x)) ⟶ (∀(x : X) . practicalUse(x) ⟶ ¬theoreticalInsight(x)) ⟶ (∃(x : X) . practicalUse(x)) ⟶ ∃(x : X) . causalDescription(x) ∧ ¬theoreticalInsight(x)
~~~

**范围**　洞见所及限于凭这一用法所能认识的对象本性。

## 其他范畴与纯粹意志的规定根据

[AA V 56](<https://www.korpora.org/Kant/aa05/056.html>)

> allen übrigen Kategorien

因果概念在超感性领域取得实践运用。其他范畴取得这种实在性也以它们和道德律的必然联系为限。

### 0383

推论　[`necessaryConnectionWithTheLaw`](../../PhilosophyLean/KantCritiques.lean#L3747)

若在这里扩展实践运用的范畴必须同道德律有必然联系，又不因此扩展理论知识，那么每一项这种运用都同时受这两项限制。

~~~text
∀(X : 𝒰) (extendedInPractice, necessarilyLinkedToLaw, extendsTheory : X ⟶ Prop) . (∀(x : X) . extendedInPractice(x) ⟶ necessarilyLinkedToLaw(x)) ⟶ (∀(x : X) . extendedInPractice(x) ⟶ ¬extendsTheory(x)) ⟶ ∀(x : X) . extendedInPractice(x) ⟶ necessarilyLinkedToLaw(x) ∧ ¬extendsTheory(x)
~~~

**范围**　必然联系指范畴同纯粹意志的规定根据的联系。

## 经验上无条件的因果性概念

[AA V 56](<https://www.korpora.org/Kant/aa05/056.html>)

> theoretisch zwar leer

经验上无条件的因果性缺少相应直观，作为概念却仍是可能的。康德据此保留它同一个未规定对象的关系。

### 0384

推论　[`anEmptyYetPossibleConcept`](../../PhilosophyLean/KantCritiques.lean#L3757)

若无相应直观使概念在理论上为空，而此概念作为可能的概念仍与未规定的对象相关，则在既无相应直观又有概念可能性的条件下，这两项说明可以同时成立。

~~~text
∀(noIntuition, theoreticallyEmpty, possible, refersToIndeterminateObject : Prop) . (noIntuition ⟶ theoreticallyEmpty) ⟶ (possible ⟶ refersToIndeterminateObject) ⟶ noIntuition ⟶ possible ⟶ theoreticallyEmpty ∧ refersToIndeterminateObject
~~~

**范围**　可能性独立给出。未规定的对象取自同一句话。

## 实践理性的对象是自由所能产生的效果

[第二章第 100–103 页，AA V 57–58，参第 78–79、111–112 页](<https://www.korpora.org/Kant/aa05/057.html>)

> Wirkung durch Freiheit

康德把实践理性的对象理解为对某物作为自由之可能效果的表象。他把意愿一项行动的判断同执行它所需的能力区分开来。说一项手段好，还须连同目的来判断。

### 0385

推论　[`objectFirst`](../../PhilosophyLean/KantCritiques.lean#L856)

若法则有效先要求对象被算作好，而这个好的标准依赖可缺少的欲求，则法则不能普遍有效。

~~~text
∀(A, I : 𝒰) (good : A → I → Prop) (l : Legislation(A, I)) . (∀(a : A) (i : I) . valid(l, a, i) ⟶ good(a, i)) ⟶ Material(good) ⟶ ¬Universal(valid(l))
~~~

**范围**　结论受质料性限制。它不排除法则先行规定什么是善。

## 假如在能力范围内，能否意欲这项行动

[AA V 57–58](<https://www.korpora.org/Kant/aa05/058.html>)

> wenn dieses in unserer Gewalt wäre

康德先把对象说成自由的一种可能效果。若规定行动的是先天法则，就先判断意欲这项行动在道德上是否可能。

### 0386

推论　[`willingAnActionWithinOurPower`](../../PhilosophyLean/KantCritiques.lean#L3773)

若一项目的已经法则判定为善，因而可以意欲指向它的行动，又设在有此许可且有能力时行动可执行，则可意欲这项行动，并在有能力时可执行。

~~~text
∀(X : 𝒰) (judgedGoodUnderLaw, mayWillAction, withinPower, executable : X ⟶ Prop) . (∀(x : X) . judgedGoodUnderLaw(x) ⟶ mayWillAction(x)) ⟶ (∀(x : X) . mayWillAction(x) ⟶ withinPower(x) ⟶ executable(x)) ⟶ ∀(x : X) . judgedGoodUnderLaw(x) ⟶ mayWillAction(x) ∧ (withinPower(x) ⟶ executable(x))
~~~

**范围**　须先据意志的法则判断行动在道德上是否可能。第一谓词只取已经肯定判定的情形。执行能力如何关联可执行性另列为条件。

## 达到愉快的手段

[AA V 58–59](<https://www.korpora.org/Kant/aa05/058.html>)

> ein Mittel zum Angenehmen

若预先以快感为善的判准，理性仍能判断手段和目的的联系，此时所谓善便是达到愉快的手段。

### 0387

推论　[`aMeansToThePleasant`](../../PhilosophyLean/KantCritiques.lean#L3783)

若在先取愉快为标准时，所谓善指达到愉快的手段，这类手段的善又相对于目的而言，则按这个标准所称的善也是相对于目的的善。

~~~text
∀(X : 𝒰) (calledGoodUnderPleasure, meansToPleasure, goodRelativeToEnd : X ⟶ Prop) . (∀(x : X) . calledGoodUnderPleasure(x) ⟶ meansToPleasure(x)) ⟶ (∀(x : X) . meansToPleasure(x) ⟶ goodRelativeToEnd(x)) ⟶ ∀(x : X) . calledGoodUnderPleasure(x) ⟶ goodRelativeToEnd(x)
~~~

**范围**　两处善的用法都限于康德暂取的前提。

## 注中由欲求到善和由善到欲求的两种读法

[AA V 59](<https://www.korpora.org/Kant/aa05/059.html>)

> sub ratione boni

拉丁语 sub ratione boni 可以指因欲求某物而把它表象为善，也可以指因把它表象为善才欲求它。

### 0388

推论　[`desireAndTheConceptOfTheGood`](../../PhilosophyLean/KantCritiques.lean#L3791)

若第一种读法让欲求规定善的概念，第二种读法让善的概念规定欲求，则在原注给出的两种读法中，分别能指出以欲求为根据的一项和以善的概念为根据的一项。

~~~text
∀(Reading, Term : 𝒰) (first, second : Reading ⟶ Prop) (grounds : Reading ⟶ Term ⟶ Term ⟶ Prop) (desire, good : Term) . (∀(r : Reading) . first(r) ⟶ grounds(r,desire,good)) ⟶ (∀(r : Reading) . second(r) ⟶ grounds(r,good,desire)) ⟶ (∃(r : Reading) . first(r)) ⟶ (∃(r : Reading) . second(r)) ⟶ (∃(r : Reading) . grounds(r,desire,good)) ∧ (∃(r : Reading) . grounds(r,good,desire))
~~~

**范围**　两次存在量词分别由各自读法作见证。公式只辨明根据的方向，未假定两谓词互斥，也未推出见证各异。

## 斯多亚派哲人的痛风

[AA V 60](<https://www.korpora.org/Kant/aa05/060.html>)

> in den heftigsten Gichtschmerzen

剧痛损及他的境况，丝毫不减损他作为人的价值。他的呼喊正表明疼痛确实难受。

### 0389

推论　[`theStoicsPain`](../../PhilosophyLean/KantCritiques.lean#L3804)

就所举的痛风发作，若疼痛使处境变坏而不降低人的价值，那么这次疼痛既损及境况又不减损他的人格价值。

~~~text
∀(pain, harmsCondition, lowersPersonalWorth : Prop) . (pain ⟶ harmsCondition) ⟶ (pain ⟶ ¬lowersPersonalWorth) ⟶ pain ⟶ harmsCondition ∧ ¬lowersPersonalWorth
~~~

**范围**　所举的痛风对应原文对 Übel 和 Böse 的分辨。

## 善恶概念须在道德律之后得到规定

[第二章第 109–114 页，AA V 62–65，参第 75 页](<https://www.korpora.org/Kant/aa05/062.html>)

> das Paradoxon der Methode

康德称这里有一个方法上的悖论。善恶的概念须在道德律之后并通过它来规定。若先拿对象的快感为标准，意志就要等这种感受来给法则划界。最高善仍可作为意志必须促成的对象进入。

### 0390

推论　[`priority`](../../PhilosophyLean/KantCritiques.lean#L3814)

若立法普遍有效，而一个预定的善必伴随某种愉悦，后者又可缺席，则只有形式立法，且有有效而不符合这项善标准的实例。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(good, joy : A → I → Prop) . (∀(a : A) (i : I) . good(a, i) ⟶ joy(a, i)) ⟶ (∃(a : A) (i : I) . ¬joy(a, i)) ⟶ FormAlone(determines(l)) ∧ ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ good(a, i)) ∧ (∃(a : A) (i : I) . valid(l, a, i) ∧ ¬good(a, i)))
~~~

**范围**　挑出无愉悦的一例即可。反驳针对把这种善作为一切效力的前件条件。

### 0391

例证　[`highestAfterLaw`](../../PhilosophyLean/KantCritiques.lean#L3827)

在指定结构中，纯法则只有形式规定，德性与相称幸福同时具备为实践所需且有许可实例，自然秩序本身却不保证有德便有相称幸福。

~~~text
FormAlone(determines(pureLaw)) ∧ Need(possibleOrders, Complete(distribution)) ∧ (∃(w : 𝔹) . admissible(possibleOrders, w) ∧ Complete(distribution, w)) ∧ ¬NaturalNecessity(distribution)
~~~

**范围**　这是一个相容模型，例中任务条件和形式规定取了同一定义。把最高善列为后续任务，并不就是让幸福回过头充当立法动机。

## 自由的因果性及其行动作为现象

[AA V 65–67](<https://www.korpora.org/Kant/aa05/067.html>)

> Handlungen als Erscheinungen

康德把自由的范畴同它所产生的行动联系起来。就这些行动是感性世界的现象而言，还要涉及它们的自然可能性。

### 0392

推论　[`actionsUnderCategoriesOfFreedom`](../../PhilosophyLean/KantCritiques.lean#L3839)

若意志的行动在感性世界中呈现为现象，而现象须服从自然可能性的范畴，则这样的行动是现象，并在这一关系中服从这些范畴。

~~~text
∀(X : 𝒰) (actionOfWill, appearsInSensibleWorld, subjectToCategoriesOfNature : X ⟶ Prop) . (∀(x : X) . actionOfWill(x) ⟶ appearsInSensibleWorld(x)) ⟶ (∀(x : X) . appearsInSensibleWorld(x) ⟶ subjectToCategoriesOfNature(x)) ⟶ ∀(x : X) . actionOfWill(x) ⟶ appearsInSensibleWorld(x) ∧ subjectToCategoriesOfNature(x)
~~~

**范围**　就行动作为现象说自然的条件。范畴表同时保留规定根据可以自由这一点。

## 自由范畴表中量的第三项

[AA V 66](<https://www.korpora.org/Kant/aa05/066.html>)

> subjective Principien der Freiheit

量的第三项列出先天既客观又主观的自由原则。康德把法则列在这一项下。

### 0393

推论　[`lawsAsObjectiveAndSubjectivePrinciples`](../../PhilosophyLean/KantCritiques.lean#L2019)

若法则是既客观又主观的自由原则，并且是先天的，则三项规定同时属于这条法则。

~~~text
∀(X : 𝒰) (law, objective, subjective, aPriori : X ⟶ Prop) . (∀(x : X) . law(x) ⟶ objective(x) ∧ subjective(x)) ⟶ (∀(x : X) . law(x) ⟶ aPriori(x)) ⟶ ∀(x : X) . law(x) ⟶ aPriori(x) ∧ objective(x) ∧ subjective(x)
~~~

**范围**　据表中量的第三项合读先天、客观、主观。前两项分别列准则和规诫。

## 把寄存的准则当作普遍自然法则来检验

[§4 注，AA V 27。典型论，AA V 69](<https://www.korpora.org/Kant/aa05/027.html>)

> dessen Eigenthümer verstorben ist

康德在第 27 页说，准许一概抵赖无人能举证的寄存，将使寄存本身消失。这里把这一例同第 69 页按普遍自然法则检验准则的办法合读。返还预期是重构中用来说明寄存会消失的条件。

### 0394

推论　[`typic`](../../PhilosophyLean/KantCritiques.lean#L868)

任取一位保管者，没有一套寄存安排能同时允许所有人抵赖、让许可消除返还预期，又有人实际向这位保管者寄存。

~~~text
∀(A : 𝒰) (a : A) . ¬PassesDepositTest(a)
~~~

**范围**　调用第 352 项。此项检查的是一套制度能否成立，还须说明通过该试验为何是道德许可所必需。

## 模态范畴引入向道德原则的过渡

[AA V 67](<https://www.korpora.org/Kant/aa05/067.html>)

> nur problematisch einleiten

在表的说明中，模态范畴只是先把从实践原则到道德原则的过渡作为可能提出。道德原则随后才可通过道德律得到确定的表述。

### 0395

推论　[`transitionThroughModality`](../../PhilosophyLean/KantCritiques.lean#L3851)

若模态范畴只试探地引入过渡，表格因而尚未确定道德原则，而道德原则随后才可通过道德律确定，则对这些原则可同时作出后两项判断。

~~~text
∀(transitionIntroduced, tentative, principlesDeterminedByTable, principlesCanBeDeterminedThroughLaw : Prop) . (transitionIntroduced ⟶ tentative) ⟶ (tentative ⟶ ¬principlesDeterminedByTable) ⟶ transitionIntroduced ⟶ principlesCanBeDeterminedThroughLaw ⟶ ¬principlesDeterminedByTable ∧ principlesCanBeDeterminedThroughLaw
~~~

**范围**　确定表述所指的是道德原则。经由道德律可以确定它们，取自同一句的后半。

## 把寄存的准则当作普遍自然法则来检验

[§4 注，AA V 27。典型论，AA V 69](<https://www.korpora.org/Kant/aa05/027.html>)

> dessen Eigenthümer verstorben ist

康德在第 27 页说，准许一概抵赖无人能举证的寄存，将使寄存本身消失。这里把这一例同第 69 页按普遍自然法则检验准则的办法合读。返还预期是重构中用来说明寄存会消失的条件。

### 0396

推论　[`depositVerdict`](../../PhilosophyLean/KantCritiques.lean#L3900)

若一项准则在道德上可能就须通过第 394 项的寄存检验，则它在道德上不可能。

~~~text
∀(A : 𝒰) (a : A) (morallyPossible : Prop) . (morallyPossible ⟶ PassesDepositTest(a)) ⟶ ¬morallyPossible
~~~

**范围**　第 394 项的证明给出不能通过，另加的条件才把制度冲突接到道德裁断上。

## 作为典型的自然法则

[纯粹实践判断力的典型论，第 119–124 页，AA V 67–70，兼读《奠基》AA IV 423](<https://www.korpora.org/Kant/aa05/069.html>)

> Typus des Sittengesetzes

道德律是自由的法则，个案却在感性世界发生。康德取自然法则的形式帮助判断，问若自己也属于按此准则普遍行事的秩序，能否以意志赞同它。康德在这里提出漠然对待别人困厄的情形，意志冲突的具体理由见《奠基》第二章第四例。

### 0397

推论　[`universalRefusal`](../../PhilosophyLean/KantCritiques.lean#L3875)

对给定秩序，若所有成员都采取漠然对待他人急难的准则，而持此准则的成员在我有需要的每一场合都不会相助，就没有一个我有需要的场合还能指望某位成员相助。

~~~text
∀(A, W, C : 𝒰) (member, indifferent : A → W → Prop) (need : W → C → Prop) (canHelp : A → W → C → Prop) (w : W) . (∀(a : A) . member(a,w) ⟶ indifferent(a,w)) ⟶ (∀(a : A) (c : C) . member(a,w) ⟶ indifferent(a,w) ⟶ need(w,c) ⟶ ¬canHelp(a,w,c)) ⟶ ¬(∃(c : C) (a : A) . need(w,c) ∧ member(a,w) ∧ canHelp(a,w,c))
~~~

**范围**　C 是所考虑的可能场合。canHelp 记按这条准则行事时仍可能获得的援助。这里接读《奠基》第二章第四例的「一切希望」。

### 0398

推论　[`willAndHope`](../../PhilosophyLean/KantCritiques.lean#L3887)

若在我所属的各个秩序中，我都可能陷于急难，而意愿这样的秩序须在有需时仍保留获援的可能，持漠然准则的成员又一概不会相助，就没有我身处其中、所有成员都如此行事而我又能意愿的秩序。

~~~text
∀(A, W, C : 𝒰) (member, indifferent, accept : A → W → Prop) (need : W → C → Prop) (canHelp : A → W → C → Prop) (self : A) . (∀(w : W) . member(self,w) ⟶ (∃(c : C) . need(w,c))) ⟶ (∀(w : W) . member(self,w) ⟶ accept(self,w) ⟶ (∃(c : C) . need(w,c)) ⟶ (∃(c : C) (a : A) . need(w,c) ∧ member(a,w) ∧ canHelp(a,w,c))) ⟶ (∀(w : W) (a : A) (c : C) . member(a,w) ⟶ indifferent(a,w) ⟶ need(w,c) ⟶ ¬canHelp(a,w,c)) ⟶ ¬Pass(member,indifferent,accept,self)
~~~

**范围**　Pass 记录我身在其中、准则普遍实行、我能意愿三个条件。保留获援的希望是这次依《奠基》补明的实践前提。结论所排除的是这样的意愿。

## 借先行的感受才遵守法则

[AA V 71](<https://www.korpora.org/Kant/aa05/071.html>)

> Legalität

若须先有一种感受，借它才使法则成为充分根据，行为也能合规。康德在这里将合规和出于法则区分开。

### 0399

推论　[`actingThroughAnAntecedentFeeling`](../../PhilosophyLean/KantCritiques.lean#L3906)

若道德价值要求法则直接规定意志，而须借先行感受才行动就缺少这种直接规定，则有这种合规的行动时，便有合规却缺少道德价值的行动。

~~~text
∀(X : 𝒰) (requiresFeeling, conforms, directlyFromLaw, hasMoralWorth : X ⟶ Prop) . (∀(x : X) . requiresFeeling(x) ⟶ ¬directlyFromLaw(x)) ⟶ (∀(x : X) . hasMoralWorth(x) ⟶ directlyFromLaw(x)) ⟶ (∃(x : X) . requiresFeeling(x) ∧ conforms(x)) ⟶ ∃(x : X) . conforms(x) ∧ ¬hasMoralWorth(x)
~~~

**范围**　先行感受在这里须充当使法则得到遵行的条件。

## 行动的合规性和动机

[典型论结尾及第三章第 124–134、144 页，AA V 70–75、80](<https://www.korpora.org/Kant/aa05/071.html>)

> Das Wesentliche alles sittlichen Werths

康德从行动的合规性转向意志的主观规定根据，继而考察法则本身对感性受影响者产生的作用。先在的快感若决定选择，规定意志的根据便随之改变。

### 0400

推论　[`respect`](../../PhilosophyLean/KantCritiques.lean#L886)

若法则普遍有效，行动动机恰是法则的规定根据，行为合规，且仅凭形式规定就会有相应感受，则该行动有道德价值、确有这种感受且不以幸福为动机。

~~~text
∀(A, I : 𝒰) (x : Deed) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ motive(x) = determines(l) ⟶ conforms(x) ⟶ (∀(felt : Prop) . (FormAlone(motive(x)) ⟶ felt) ⟶ Worth(x) ∧ felt ∧ ¬HappinessMotive(x))
~~~

**范围**　从形式到敬重之感由单列前提承担，证明没有从合规本身读出敬重。

### 0401

概念与条件　[`letterAndSpirit`](../../PhilosophyLean/KantCritiques.lean#L3924)

一行为已合规时，有道德价值当且仅当没有质料作为其动机。

~~~text
∀(x : Deed) . conforms(x) ⟶ (Worth(x) ↔ ¬motive(x, matter))
~~~

**范围**　行为结构保证有动机，且只分形式和质料。对多种动机共同作用的心理学解释尚未提供。

## 自爱的限度和自负受挫

[第三章第 129–134、139–140 页，AA V 73–75、78–79](<https://www.korpora.org/Kant/aa05/075.html>)

> das Hinderniß der reinen praktischen Vernunft

康德容许同法则一致的自爱，把自负的要求另行处理。他又说去掉对纯粹实践理性的阻碍可从积极方面看。要说这样就增进了行动的可能，得看阻碍原先挡住了什么。

### 0402

推论　[`limitsOfSelfLove`](../../PhilosophyLean/KantCritiques.lean#L3947)

若有许可的欲求，也有不许可的欲求，且法则普遍有效，那么限制后的欲求有实例，原欲求又有未保留者，质料不为立法根据。

~~~text
∀(A, I, X : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(desires, allowed : X → Prop) . (∃(x : X) . desires(x) ∧ allowed(x)) ⟶ (∃(x : X) . desires(x) ∧ ¬allowed(x)) ⟶ (∃(x : X) . Limited(desires, allowed, x)) ∧ (∃(y : X) . desires(y) ∧ ¬Limited(desires, allowed, y)) ∧ ¬determines(l, matter))
~~~

**范围**　“限制后”只是取欲求同许可两域的交集。哪些欲求被保留，两条存在前提先给了例子。

### 0403

推论　[`removal`](../../PhilosophyLean/KantCritiques.lean#L3964)

若新阻碍都是旧阻碍，旧阻碍逐例可判，则先前有理由且无阻碍的项仍畅通。新增畅通项存在，恰好当有一项本有理由且原受阻、现已不受阻。

~~~text
∀(X : 𝒰) (reason, before, after : X → Prop) . (∀(x : X) . after(x) ⟶ before(x)) ⟶ (∀(x : X) . before(x) ∨ ¬before(x)) ⟶ (∀(x : X) . Unblocked(reason, before, x) ⟶ Unblocked(reason, after, x)) ∧ ((∃(x : X) . Unblocked(reason, after, x) ∧ ¬Unblocked(reason, before, x)) ↔ (∃(x : X) . reason(x) ∧ before(x) ∧ ¬after(x)))
~~~

**范围**　积极根据在比较中固定。判定旧阻碍用来从先前不畅通恢复出原来确有阻碍。

## 自负的幻象与法则的相对分量

[AA V 73–76](<https://www.korpora.org/Kant/aa05/075.html>)

> das Hinderniß

法则驳去自负的僭求，减少纯粹实践理性的阻碍，因而使法则相对于感性冲动的分量增加。

### 0404

推论　[`restraintOfConceit`](../../PhilosophyLean/KantCritiques.lean#L3977)

若抑制自负便减少阻碍，而减少阻碍使法则相对于感性冲动的分量增加，则自负受抑时既有前一种减弱，也有后一种增加。

~~~text
∀(checkedConceit, obstacleDiminished, greaterRelativeWeight : Prop) . (checkedConceit ⟶ obstacleDiminished) ⟶ (obstacleDiminished ⟶ greaterRelativeWeight) ⟶ checkedConceit ⟶ obstacleDiminished ∧ greaterRelativeWeight
~~~

**范围**　分量指相对于感性冲动的影响。

## 敬重、官位与才干

[第三章第 134–144 页，AA V 75–80](<https://www.korpora.org/Kant/aa05/077.html>)

> große Talente

外在身份能引起礼节，才干能引起赞叹。康德把对正直者的敬重追到榜样所显示的法则。谈到才干，他还考察成就中可归于本人努力的部分。敬重作为感觉又以主体能受感性影响为条件。

### 0405

推论　[`respectInFiniteSubject`](../../PhilosophyLean/KantCritiques.lean#L3988)

在动机同普遍有效的立法根据一致且行为合规时，若受感性影响加形式规定便有此感受，有感受又要求受影响，并规定先在诱因即属质料，则有道德价值，感受与受影响等价，且没有这种先在诱因。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(x : Deed) . motive(x) = determines(l) ⟶ conforms(x) ⟶ (∀(affected, feels, prior : Prop) . (affected ⟶ FormAlone(motive(x)) ⟶ feels) ⟶ (feels ⟶ affected) ⟶ (prior ⟶ motive(x, matter)) ⟶ Worth(x) ∧ (feels ↔ affected) ∧ ¬prior))
~~~

**范围**　等价受特定行为与感受条件限制。不能据此把人受到的每一感性刺激都叫敬重。

## 把技艺推测为勤勉的成果

[AA V 77–78](<https://www.korpora.org/Kant/aa05/078.html>)

> muthmaßlich als Frucht der Cultur

天赋与自身勤勉各占多少并不确定。理性推测技艺是自己培养的成果，就把它看成功绩，自己的自负也因此受到抑制。

### 0406

推论　[`skillRegardedAsMerit`](../../PhilosophyLean/KantCritiques.lean#L4001)

若归于勤勉培养的技艺被看成功绩，这项功绩的表象又抑制自己的自负，那么在作这种归因时，两项结果随之成立。

~~~text
∀(X : 𝒰) (attributedToCultivation, countedAsMerit, checksConceit : X ⟶ Prop) . (∀(x : X) . attributedToCultivation(x) ⟶ countedAsMerit(x)) ⟶ (∀(x : X) . countedAsMerit(x) ⟶ checksConceit(x)) ⟶ ∀(x : X) . attributedToCultivation(x) ⟶ countedAsMerit(x) ∧ checksConceit(x)
~~~

**范围**　前提是对技艺来源所作的推测。

## 实践的爱与趋近法则的心意

[第三章第 145–151 页，含第 147–148 页注，AA V 81–84](<https://www.korpora.org/Kant/aa05/082.html>)

> Gesetz der Heiligkeit

「爱」若指依倾向而有的感受，便无法听命而生。康德因此转而说明实践的爱以及努力趋近法则所要求的心意，同时保留有限意志同神圣意志的差别。

### 0407

推论　[`practicalLove`](../../PhilosophyLean/KantCritiques.lean#L4023)

若凡可直接命令的事都在听命即可做到的范围内，倾向之爱不在这一范围内，而为养成乐意尽责的心意而努力是受命之事，则倾向之爱不可直接命令，这种努力听命可以做到，且它有别于倾向之爱。

~~~text
∀(X : 𝒰) (command, can : X → Prop) (love, strive : X) . (∀(x : X) . command(x) ⟶ can(x)) ⟶ ¬can(love) ⟶ command(strive) ⟶ ¬command(love) ∧ can(strive) ∧ strive ≠ love
~~~

**范围**　can 在三个位置都限为听命即可做到。「命令人努力」是另给的前提。对人自发发生倾向之爱也有可能。乐意尽责的心意本身为何不能径命，康德在 AA V 83.14–22 另有一段推论。

### 0408

推论　[`striving`](../../PhilosophyLean/KantCritiques.lean#L4033)

若每个存续阶段都有诱惑，神圣排除诱惑，而起初存续且凡存续未达神圣就进入下一阶段，则每个有限阶段都存续而未达神圣。

~~~text
∀(W : 𝒰) (live, tempted, holy : W → ℕ → Prop) . (∀(w : W) (n : ℕ) . live(w, n) ⟶ tempted(w, n)) ⟶ (∀(w : W) (n : ℕ) . holy(w, n) ⟶ ¬tempted(w, n)) ⟶ (∀(w : W) . live(w, 0) ⟶ (∀(n : ℕ) . live(w, n) ⟶ ¬holy(w, n) ⟶ live(w, n + 1)) ⟶ (∀(n : ℕ) . live(w, n) ∧ ¬holy(w, n)))
~~~

**范围**　按自然数归纳，继续存在的根据由递进条件给出。诱惑未消失也不等于已经违犯。

## 作为效法榜样的行动

[AA V 85](<https://www.korpora.org/Kant/aa05/085.html>)

> Beispiele der Nachfolge

对于作出重大牺牲的行动，须有迹象表明行动全出于对义务的敬重，才可以崇高的事迹称许。把这类行动介绍给人效法时，须用对义务的敬重作动因。

### 0409

推论　[`examplesForImitation`](../../PhilosophyLean/KantCritiques.lean#L4013)

若适宜用作效法榜样的讲述须以敬重义务为动因，而只激发热情的讲述缺少这一项，则后一种讲述不合上述要求。

~~~text
∀(X : 𝒰) (fitForPresentationAsExample, requiresRespect, appealsOnlyToEnthusiasm : X ⟶ Prop) . (∀(x : X) . fitForPresentationAsExample(x) ⟶ requiresRespect(x)) ⟶ (∀(x : X) . appealsOnlyToEnthusiasm(x) ⟶ ¬requiresRespect(x)) ⟶ ∀(x : X) . appealsOnlyToEnthusiasm(x) ⟶ ¬fitForPresentationAsExample(x)
~~~

**范围**　这里所判定的是怎样向学习者介绍行动。

## 榜样、人格和作为自身目的的人

[第三章第 151–156 页，AA V 84–87](<https://www.korpora.org/Kant/aa05/087.html>)

> Zweck an sich selbst

康德在对义务的呼告中把义务的根源追溯到人格。他说人在自己的人格中是目的，理性者的意志同时具有普遍立法的地位。

### 0410

推论　[`endsInThemselves`](../../PhilosophyLean/KantCritiques.lean#L4050)

若谁获准作一事都要与所有受其影响者可能共同立法相容，有一受影响者不能给这行动立法，则这人自己和任一行动者都不获准这样做。

~~~text
∀(A, X : 𝒰) (patient : X → A → Prop) (couldLegislate, permitted : A → X → Prop) . (∀(agent : A) (x : X) . permitted(agent, x) ⟶ Compatibility(patient, couldLegislate, x)) ⟶ (∀(a : A) (x : X) . patient(x, a) ⟶ ¬couldLegislate(a, x) ⟶ ¬permitted(a, x) ∧ (∀(agent : A) . ¬permitted(agent, x)))
~~~

**范围**　能为之立法是表示相容的判准，未化为实际上说过“同意”。兼顾自己的条款也由无例外的量词得到。

## 人格中的人性和道德律

[AA V 87](<https://www.korpora.org/Kant/aa05/087.html>)

> Subject des moralischen Gesetzes

康德把每一个理性受造物说成目的自身，又以自由的自律来说明它是道德律的主体。

### 0411

推论　[`humanityAsSubjectOfTheLaw`](../../PhilosophyLean/KantCritiques.lean#L4060)

若理性受造物是道德律的主体，因而是目的自身，而目的自身不能只当作手段，则每一理性受造物都是目的自身，不能只当作手段。

~~~text
∀(X : 𝒰) (rationalCreature, subjectOfLaw, endInItself, disposableAsMereMeans : X ⟶ Prop) . (∀(x : X) . rationalCreature(x) ⟶ subjectOfLaw(x)) ⟶ (∀(x : X) . subjectOfLaw(x) ⟶ endInItself(x)) ⟶ (∀(x : X) . endInItself(x) ⟶ ¬disposableAsMereMeans(x)) ⟶ ∀(x : X) . rationalCreature(x) ⟶ endInItself(x) ∧ ¬disposableAsMereMeans(x)
~~~

**范围**　限制也涉及一个人对自身人性的运用。

## 正直者在不幸中的安慰

[第三章第 156–159 页，AA V 87–89](<https://www.korpora.org/Kant/aa05/088.html>)

> Dieser Trost ist nicht Glückseligkeit

正直者因守住义务而遭受不幸，仍可在自己的人格中得到安慰。康德说这是一种免于自责的消极满足。下项是另作的判断练习，检验把伴随的感受计入资料后，是否已经给出了动机的规定。

### 0412

例证　[`accompanyingPleasure`](../../PhilosophyLean/KantCritiques.lean#L3932)

在另设的模型里，两种行动都合规也都伴随愉快，一种有道德价值且没有质料动机，另一种有质料动机而无此价值。

~~~text
∃(x, y : Deed) (pleasant : Deed → Prop) . pleasant(x) ∧ pleasant(y) ∧ conforms(x) ∧ conforms(y) ∧ Worth(x) ∧ ¬motive(x, matter) ∧ motive(y, matter) ∧ ¬Worth(y)
~~~

**范围**　把愉快记为另一个伴随谓词。例子未将康德所说的消极安宁直接定义成快乐。

## 分析论的次序与幸福论的分界

[批判性阐明第 162–168 页，AA V 89–94](<https://www.korpora.org/Kant/aa05/093.html>)

> die Achtung für seine eigene Person

理论认识从感性走向概念，实践分析从法则走向对象和主观规定。康德用诚实同利益相冲突的判断说明排除利益立法之后，在别的场合利益仍可受理性考虑，有时幸福的条件还间接关系到履行义务。

### 0413

推论　[`practicalSyllogism`](../../PhilosophyLean/KantCritiques.lean#L4078)

若法则普遍有效，合规且以法则的规定根据为动机的行为就有道德价值。也能举出合规而动机不同、无这种价值的行为。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(x : Deed) . conforms(x) ⟶ motive(x) = determines(l) ⟶ Worth(x)) ∧ (∃(x : Deed) . conforms(x) ∧ ¬Worth(x) ∧ motive(x) ≠ determines(l))
~~~

**范围**　把主观意志规定单列入小前提的使用条件。没有从行为落在规则之下直接推出动机。

## 说谎的好处在判断中退让

[AA V 92–93](<https://www.korpora.org/Kant/aa05/093.html>)

> Nichtswürdigkeit eines Lügners

当事人原来看重说谎的好处，一旦想到说谎使自己失去自尊，他就转向使他保存自尊的诚实。

### 0414

推论　[`truthfulnessWhenAdvantageConflicts`](../../PhilosophyLean/KantCritiques.lean#L4088)

若考虑法则使实践判断转向诚实，诚实又保全自尊并排除优先求取眼前冲突的利益，则在此判断中保留的是自尊，被排除的是对该利益的优先选择。

~~~text
∀(lawConsidered, judgesForTruth, prefersGain, retainsSelfRespect : Prop) . (lawConsidered ⟶ judgesForTruth) ⟶ (judgesForTruth ⟶ ¬prefersGain) ⟶ (judgesForTruth ⟶ retainsSelfRespect) ⟶ lawConsidered ⟶ retainsSelfRespect ∧ ¬prefersGain
~~~

**范围**　限定于在判断中认定应当怎样做。

## 分析论的次序与幸福论的分界

[批判性阐明第 162–168 页，AA V 89–94](<https://www.korpora.org/Kant/aa05/093.html>)

> die Achtung für seine eigene Person

理论认识从感性走向概念，实践分析从法则走向对象和主观规定。康德用诚实同利益相冲突的判断说明排除利益立法之后，在别的场合利益仍可受理性考虑，有时幸福的条件还间接关系到履行义务。

### 0415

推论　[`indirectRequirement`](../../PhilosophyLean/KantCritiques.lean#L4096)

若实践许可情形都要求某义务，而该义务总离不开一种手段，就也要求这手段且容许两者同有。若思辨上另容许有手段而无该义务的一例，二者就不在思辨域内等价。

~~~text
∀(W : 𝒰) (p : Project(W)) (duty, means : W → Prop) . Need(p, duty) ⟶ (∀(w : W) . duty(w) ⟶ means(w)) ⟶ (∃(w : W) . speculative(p, w) ∧ means(w) ∧ ¬duty(w)) ⟶ Need(p, means) ∧ (∃(w : W) . speculative(p, w) ∧ duty(w) ∧ means(w)) ∧ ¬(∀(w : W) . speculative(p, w) ⟶ (means(w) ↔ duty(w)))
~~~

**范围**　由义务到必需手段只走一个方向。此处没有规定所有幸福追求都是这种手段。

## 心理说明所依据的时间规定

[AA V 94–97](<https://www.korpora.org/Kant/aa05/094.html>)

> psychologische Eigenschaft

康德讨论把自由当作心理属性来解释的主张。即便推动行动的是主体内部的表象，只要根据在时间中先行，这个规定仍在自然机制之内。

### 0416

推论　[`freedomAsAPsychologicalProperty`](../../PhilosophyLean/KantCritiques.lean#L4108)

若先行表象的规定是时间中的规定，而这里所说的时间规定都服从自然机制，则由先行表象决定的行动也在这种机制之内。

~~~text
∀(X : 𝒰) (determinedByPriorRepresentation, determinedInTime, belongsToMechanism : X ⟶ Prop) . (∀(x : X) . determinedByPriorRepresentation(x) ⟶ determinedInTime(x)) ⟶ (∀(x : X) . determinedInTime(x) ⟶ belongsToMechanism(x)) ⟶ ∀(x : X) . determinedByPriorRepresentation(x) ⟶ belongsToMechanism(x)
~~~

**范围**　先行专指在时间中先于这次行动。

## 既成的盗窃和“本来能够不做”

[批判性阐明第 169–175 页，AA V 94–98](<https://www.korpora.org/Kant/aa05/095.html>)

> einen Diebstahl verübt

盗窃作为时间中的事件按自然因果关系取决于过去，归责却以行为者能够不盗为条件。康德在此尤其反对仅因原因在主体内部便称之为自由。

### 0417

推论　[`theft`](../../PhilosophyLean/KantCritiques.lean#L2365)

给定一次盗窃，若有一条可选的始终合义务的历程且该时的义务排除盗窃，就有不盗的选项。若初态决定逐步后继、当时状态决定行动，限制到同一初态后便没有这样的选项。

~~~text
∀(X, S : 𝒰) (hist : X → ℕ → 𝔹) (state : X → ℕ → S) (can : X → Prop) (duty : X → ℕ → Prop) (i : ℕ) (x : X) . hist(x, i) = true ⟶ (∃(y : X) . can(y) ∧ (∀(j : ℕ) . duty(y, j))) ⟶ (∀(y : X) . duty(y, i) ⟶ hist(y, i) = false) ⟶ (∀(u, v : X) (n : ℕ) . state(u, n) = state(v, n) ⟶ state(u, n + 1) = state(v, n + 1)) ⟶ (∀(u, v : X) . state(u, i) = state(v, i) ⟶ hist(u, i) = hist(v, i)) ⟶ Omissible(hist, can, i) ∧ ¬Omissible(hist, λ(y : X) . can(y) ∧ state(x, 0) = state(y, 0), i)
~~~

**范围**　不盗的见证是前提提供的另一条合规律历程。自然决定性所排除的可能只限于固定了经验初态之后。

## 由表象推动的自动机

[AA V 96–97](<https://www.korpora.org/Kant/aa05/097.html>)

> Automaton materiale

康德沿用莱布尼茨的精神自动机之名。由表象推动与由物质推动都还要看行动在时间中是否由先行状态必然决定。

### 0418

推论　[`theSpiritualAutomaton`](../../PhilosophyLean/KantCritiques.lean#L1961)

若由过去的内部状态必然决定也属于自然必然性，后者又在同一关系上排除先验自由，则这种内部决定既属自然必然性，在这一关系上也不具有先验自由。

~~~text
∀(X : 𝒰) (determinedByInnerStates, naturalNecessity, transcendentallyFreeInThisRespect : X ⟶ Prop) . (∀(x : X) . determinedByInnerStates(x) ⟶ naturalNecessity(x)) ⟶ (∀(x : X) . naturalNecessity(x) ⟶ ¬transcendentallyFreeInThisRespect(x)) ⟶ ∀(x : X) . determinedByInnerStates(x) ⟶ naturalNecessity(x) ∧ ¬transcendentallyFreeInThisRespect(x)
~~~

**范围**　保留「在同一关系上」的限制。

## 往事的追悔与性格的可预见性

[批判性阐明第 175–179 页，AA V 98–100](<https://www.korpora.org/Kant/aa05/098.html>)

> eine längst begangene That

很久以前的行为每逢忆起仍能引起追悔，幼年即显出的性格有时使后来行动十分可预料。康德在两例中都把行动归给主体。以下分别记录回顾的时间、行动时的状态和行动的归属。

### 0419

推论　[`laterCensure`](../../PhilosophyLean/KantCritiques.lean#L1976)

若行为在第一次回顾前或当时已发生，且第二次回顾不更早，模型对同一人在这两次能否受责的判断相同。

~~~text
∀(A, X : 𝒰) (history : X → ℕ → 𝔹) (adopted : A → X → Prop) (sane, forbidden : ℕ → Prop) (a : A) (i, j, k : ℕ) . i ≤ j ⟶ j ≤ k ⟶ (Censure(history, adopted, sane, forbidden, a, i, j) ↔ Censure(history, adopted, sane, forbidden, a, i, k))
~~~

**范围**　责任依据只取当时清醒、行为被禁及行为史为此人所采纳，回顾时刻只管事件是否已经发生。并未预测追悔情感恒定。

## 像推算日月食一样预知行为

[AA V 99](<https://www.korpora.org/Kant/aa05/099.html>)

> eine Mond

康德设想把最细微的动因和一切外在诱因都了解得足够深入。即使可以精确预知未来行为，他仍保留自由的判断。

### 0420

推论　[`predictionOfConduct`](../../PhilosophyLean/KantCritiques.lean#L1983)

若所设想的充分知识使行为可以预知，那么在具备这些知识且仍承认主体自由的假设下，便可同时预言行为和承认自由。

~~~text
∀(knowsAllIncentives, predictable, attributedFreedom : Prop) . (knowsAllIncentives ⟶ predictable) ⟶ knowsAllIncentives ⟶ attributedFreedom ⟶ predictable ∧ attributedFreedom
~~~

**范围**　承认自由取自原句后半，前半关于知识的假设只用来得到可预测性。

## 创始者和起始状态

[批判性阐明第 179–189 页，AA V 100–105](<https://www.korpora.org/Kant/aa05/102.html>)

> ein Schöpfer von Erscheinungen

康德说明，把主体连同在时间中的全部规定看作创造的直接结果，会使行动随之由创始者决定。他把时间中的规定限于现象，在另一关系中说明自在之物对创始者的依赖。

### 0421

推论　[`makerFixes`](../../PhilosophyLean/KantCritiques.lean#L2315)

若同来源必同初态，同态必同后继，所取阶段同态必同一行动，且该行动确实发生，则相同来源的其他情形都不能免去这次行动。

~~~text
∀(X, W, S : 𝒰) (origin : W → X) (state : W → ℕ → S) (act : W → 𝔹) (n : ℕ) (w : W) . act(w) = true ⟶ (∀(u, v : W) . origin(u) = origin(v) ⟶ state(u, 0) = state(v, 0)) ⟶ (∀(u, v : W) (i : ℕ) . state(u, i) = state(v, i) ⟶ state(u, i + 1) = state(v, i + 1)) ⟶ (∀(u, v : W) . state(u, n) = state(v, n) ⟶ act(u) = act(v)) ⟶ ¬CanRefuse(λ(v : W) . origin(w) = origin(v), λ(v : W) . act(v) = true)
~~~

**范围**　由来源到初态是单列的强条件。只谈在此条件下的历程，并未把来源关系解释为经验时间中的第一件事。

## 创造所及的存在和行动的显现

[AA V 101–103](<https://www.korpora.org/Kant/aa05/102.html>)

> Schöpfer von Erscheinungen

康德把创造关系限于事物作为自在之物的存在。行动在感性世界中作为现象发生，因而不能直接归到创造关系之下。

### 0422

推论　[`creationAndAppearance`](../../PhilosophyLean/KantCritiques.lean#L2330)

若感性世界中的行动就其发生而言是现象，创造关系又不以现象本身为对象，则行动就其显现而言不能作为创造关系的对象。

~~~text
∀(X : 𝒰) (actionAsAppearance, appearance, objectOfCreation : X ⟶ Prop) . (∀(x : X) . actionAsAppearance(x) ⟶ appearance(x)) ⟶ (∀(x : X) . appearance(x) ⟶ ¬objectOfCreation(x)) ⟶ ∀(x : X) . actionAsAppearance(x) ⟶ ¬objectOfCreation(x)
~~~

**范围**　结论取第 102 页关于创造关系的范围限制。

## 现象的条件系列中找不到无条件者

[AA V 107](<https://www.korpora.org/Kant/aa05/107.html>)

> das Unbedingte niemals

辩证论开头从理性要求一个有条件者的条件总体，说到只有现象才是经验知识的对象。

### 0423

推论　[`theUnconditionedAndTheSeries`](../../PhilosophyLean/KantCritiques.lean#L7066)

若系列的每一项都是现象，现象各有条件，而有条件者并非无条件者，则系列中没有一项是无条件者。

~~~text
∀(X : 𝒰) (memberOfSeries, appearance, conditioned, unconditioned : X ⟶ Prop) . (∀(x : X) . memberOfSeries(x) ⟶ appearance(x)) ⟶ (∀(x : X) . appearance(x) ⟶ conditioned(x)) ⟶ (∀(x : X) . conditioned(x) ⟶ ¬unconditioned(x)) ⟶ ¬(∃(x : X) . memberOfSeries(x) ∧ unconditioned(x))
~~~

**范围**　论域限于现象的系列。

## 同类条件与继续回溯

[批判性阐明第 186–189 页，辩证论第一章第 192–193 页，AA V 103–107](<https://www.korpora.org/Kant/aa05/105.html>)

> das Unbedingte und Intelligibele

初印第 186 页（慕尼黑本 PDF 第 194 页）印作 immer wieder unbedingt，学院版第五卷第 104 页作 immer wiederum bedingt。以下按学院版读作仍然有条件，另参初印第 187、192 页。按现象的因果秩序回溯，每次所得条件仍是现象。康德同时为理知根据留下位置。这里把回溯中条件的种类和继续回溯的可能性分别列成条件。

### 0424

推论　[`continuedDependence`](../../PhilosophyLean/KantCritiques.lean#L7077)

若起点在域内，回溯保留域，且每个域内项都还有条件，则能回溯两步，直接前项不全是无条件者，任意有限步都到不了无条件者。

~~~text
∀(X : 𝒰) (s : X → Prop) (b : X → X → Prop) (x : X) . s(x) ⟶ (∀(a, c : X) . s(a) ⟶ b(a, c) ⟶ s(c)) ⟶ (∀(a : X) . s(a) ⟶ (∃(c : X) . b(a, c))) ⟶ (∃(y, z : X) . b(x, y) ∧ b(y, z) ∧ s(z)) ∧ ¬(∀(y : X) . b(x, y) ⟶ Unconditioned(b, y)) ∧ ¬(∃(n : ℕ) (y : X) . Steps(b, x, n, y) ∧ Unconditioned(b, y))
~~~

**范围**　每项仍有所依是排除终点的关键。未要求链上各点不同。

### 0425

推论　[`seriesOfAppearances`](../../PhilosophyLean/KantCritiques.lean#L5026)

若从现象起步，所追溯的条件都属现象且现象皆有条件，那么对任一有限长度都能到达仍有条件的现象，没有有限链到达无条件者。

~~~text
∀(X : 𝒰) (visible : X → Prop) (back : X → X → Prop) (start : X) . visible(start) ⟶ (∀(x, y : X) . visible(x) ⟶ back(x, y) ⟶ visible(y)) ⟶ (∀(x : X) . visible(x) ⟶ (∃(y : X) . back(x, y))) ⟶ (∀(n : ℕ) . ∃(y : X) . Steps(back, start, n, y) ∧ visible(y) ∧ ¬Unconditioned(back, y)) ∧ ¬(∃(n : ℕ) (y : X) . Steps(back, start, n, y) ∧ Unconditioned(back, y))
~~~

**范围**　比只排除终点多给任意步数的存在见证，未对序列之外的可能根据作否定。

## 对条件总体的要求

[AA V 107–108](<https://www.korpora.org/Kant/aa05/107.html>)

> Totalität

理性对给出的有条件者要求条件的总体。把这项要求施用于现象的系列，便要留意理性要求的东西在其中能否给出。

### 0426

推论　[`theDemandForTheTotality`](../../PhilosophyLean/KantCritiques.lean#L5045)

若给出有条件者就要求条件的总体，而要求总体又要求无条件者，则在已给出有条件者、系列中又找不到无条件者时，后者仍为理性所要求。

~~~text
∀(conditionedGiven, totalityDemanded, unconditionedDemanded, foundInSeries : Prop) . (conditionedGiven ⟶ totalityDemanded) ⟶ (totalityDemanded ⟶ unconditionedDemanded) ⟶ conditionedGiven ⟶ (¬foundInSeries) ⟶ unconditionedDemanded ∧ ¬foundInSeries
~~~

**范围**　在系列中找不到它由第 107 页另给。

## 最高善通过其中所含的道德律规定意志

[辩证论第一章第 194、196–197 页，参第 60–61、112–114 页，AA V 108–110](<https://www.korpora.org/Kant/aa05/109.html>)

> das moralische Gesetz als oberste Bedingung

若先提出一个善的对象、再从中导出根本法则，康德认为会落回他律。若最高善的概念已含道德律为首要条件，意志可以通过它所含的法则受规定。

### 0427

推论　[`lawWithin`](../../PhilosophyLean/KantCritiques.lean#L5062)

若形式条件和普遍效力成立，则内容含有立法根据恰好当其中有理性规定的实例。只取其中质料部分就不含该根据。若把所有这类理性规定都收入内容，必含立法根据。

~~~text
∀(A, I, X : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(content : X → Prop) . (Carries(c, content) ↔ (∃(x : X) . content(x) ∧ ByReason(c, x))) ∧ ¬Carries(c, OnlyMatter(c, content)) ∧ ((∀(x : X) . ByReason(c, x) ⟶ content(x)) ⟶ Carries(c, content)))
~~~

**范围**　“含有”按存在一项解释。最后一步还须确有立法根据，立法结构提供这个见证。

## 最高善概念中所含的道德律

[AA V 109](<https://www.korpora.org/Kant/aa05/109.html>)

> Bestimmungsgrund des reinen Willens

最高善是纯粹实践理性的整个对象。说它的表象规定意志时，康德特别指明起规定作用的是概念中已包含的道德律。

### 0428

推论　[`theLawIncludedInTheHighestGood`](../../PhilosophyLean/KantCritiques.lean#L5074)

若最高善规定意志时包含道德律，且正通过所含的法则起规定作用，则按道德律排除先在质料根据的前提，此时法则规定意志，先在的质料不起这种作用。

~~~text
∀(highestGoodDetermines, containsLaw, lawDetermines, priorMaterialGround : Prop) . (highestGoodDetermines ⟶ containsLaw) ⟶ (highestGoodDetermines ⟶ containsLaw ⟶ lawDetermines) ⟶ (lawDetermines ⟶ ¬priorMaterialGround) ⟶ highestGoodDetermines ⟶ lawDetermines ∧ ¬priorMaterialGround
~~~

**范围**　先在指在道德律之前作为意志的规定根据。

## 最高善通过其中所含的道德律规定意志

[辩证论第一章第 194、196–197 页，参第 60–61、112–114 页，AA V 108–110](<https://www.korpora.org/Kant/aa05/109.html>)

> das moralische Gesetz als oberste Bedingung

若先提出一个善的对象、再从中导出根本法则，康德认为会落回他律。若最高善的概念已含道德律为首要条件，意志可以通过它所含的法则受规定。

### 0429

推论　[`noPriorGood`](../../PhilosophyLean/KantCritiques.lean#L5083)

若法则普遍有效，某种善又离不开一项会缺少的愉悦，则不论再加什么条件，都不能要求每个有效场合兼具这项善和新增条件。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(good, joy : A → I → Prop) . (∀(a : A) (i : I) . good(a, i) ⟶ joy(a, i)) ⟶ (∃(a : A) (i : I) . ¬joy(a, i)) ⟶ (∀(further : A → I → Prop) . ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ good(a, i) ∧ further(a, i))))
~~~

**范围**　在原有条件上加合取无法消掉原反例。此处未排除按法则重新确定善的含义。

## 至上与完满两层意思

[辩证论第二章第 198–199 页，AA V 110–111](<https://www.korpora.org/Kant/aa05/110.html>)

> das Oberste

“最高”可以指不再从属于另一条件，也可以指不再是同类较大整体的一部分。德性作为至上条件居于首位。对于还需要幸福的有限理性者，完满的善也须包括与德性相称的幸福。

### 0430

概念与条件　[`supremeAndWhole`](../../PhilosophyLean/KantCritiques.lean#L5105)

在德性与幸福两项中，只有德性无更高条件。单有德性符合依赖要求，却还没有成为该域中不可扩充的整体。

~~~text
(∀(x : Part) . Supreme(x) ↔ x = virtue) ∧ AdmissibleParts(λ(x : Part) . x = virtue) ∧ ¬Consummate(AdmissibleParts, λ(x : Part) . x = virtue)
~~~

**范围**　依赖表先规定幸福以德性为条件，反向不成立。这里准许把二者合起来，实际世界能否实现仍待论证。

### 0431

推论　[`wholeCriterion`](../../PhilosophyLean/KantCritiques.lean#L5119)

若候选域中确有一个同时含德性和幸福的组合，则一个组合是此域的完满整体，恰好当它属于候选域并兼具两项。

~~~text
∀(kind : (Part → Prop) → Prop) . (∃(y : Part → Prop) . kind(y) ∧ y(virtue) ∧ y(happiness)) ⟶ (∀(x : Part → Prop) . Consummate(kind, x) ↔ kind(x) ∧ x(virtue) ∧ x(happiness))
~~~

**范围**　总共只设这两个部分。必要方向要用到同时含两项的组合确实获准。

## 有限理性者的完整的善

[AA V 110](<https://www.korpora.org/Kant/aa05/110.html>)

> unparteiischen Vernunft

康德让无偏私的理性来评判配得幸福的人仍得不到幸福的情形。仅仅配得幸福还没有使这位有限理性者具有完整的善。

### 0432

推论　[`theGoodOfAFiniteRationalBeing`](../../PhilosophyLean/KantCritiques.lean#L5137)

若完整的善包括幸福，而有一位配得幸福却尚无幸福的有限理性者，就有配得幸福而未具备完整的善者。

~~~text
∀(X : 𝒰) (worthyOfHappiness, hasHappiness, completeGood : X ⟶ Prop) . (∀(x : X) . completeGood(x) ⟶ hasHappiness(x)) ⟶ (∃(x : X) . worthyOfHappiness(x) ∧ ¬hasHappiness(x)) ⟶ ∃(x : X) . worthyOfHappiness(x) ∧ ¬completeGood(x)
~~~

**范围**　所缺的是完整性。德性作为至上条件的地位仍保留。

## 幸福与各人的道德价值相称

[AA V 110](<https://www.korpora.org/Kant/aa05/110.html>)

> Proportion

康德从一个人所具有的最高善进到一个可能世界的最高善，逐人要求幸福依道德价值分配。

### 0433

推论　[`happinessInProportionToMorality`](../../PhilosophyLean/KantCritiques.lean#L5153)

若世界中的最高善要求每位成员所得的幸福都与自身道德价值相称，而其中有一位不相称，则最高善在这个世界里还没有实现。

~~~text
∀(Person : 𝒰) (belongs, fits : Person ⟶ Prop) (highest : Prop) . (highest ⟶ ∀(x : Person) . belongs(x) ⟶ fits(x)) ⟶ (∃(x : Person) . belongs(x) ∧ ¬fits(x)) ⟶ ¬highest
~~~

**范围**　按人逐一要求配称，未给价值或幸福另定数值。

## 康德所述的两种概念包含关系

[AA V 111–112](<https://www.korpora.org/Kant/aa05/111.html>)

> der Stoiker

康德说伊壁鸠鲁派把意识到自己遵循通向幸福的准则称为德性，斯多亚派把幸福包括在德性意识中。他把两派的处理都归于分析的联结。

### 0434

推论　[`theEpicureanAndStoicAccounts`](../../PhilosophyLean/KantCritiques.lean#L5168)

若按康德的转述，两派分别采取上述两个方向的包含关系，而这两种包含都属分析的联结，则两派都把德性和幸福的联结作分析的理解。

~~~text
∀(X : 𝒰) (epicurean, stoic, virtueIncluded, happinessIncluded, analyticConnection : X ⟶ Prop) . (∀(x : X) . epicurean(x) ⟶ virtueIncluded(x)) ⟶ (∀(x : X) . stoic(x) ⟶ happinessIncluded(x)) ⟶ (∀(x : X) . virtueIncluded(x) ∨ happinessIncluded(x) ⟶ analyticConnection(x)) ⟶ ∀(x : X) . epicurean(x) ∨ stoic(x) ⟶ analyticConnection(x)
~~~

**范围**　包含关系简写康德所述的分析联结，第一项涉及对准则的意识。

## 德性与幸福在最高善中的联结

[辩证论第二章第 199–206 页，AA V 111–114](<https://www.korpora.org/Kant/aa05/111.html>)

> Grund und Folge

康德把伊壁鸠鲁派与斯多亚派都列在分析地联结德福的尝试之下，继而转到综合联结中的因果方向和中介。这份分类呈现的是他展开辩证论的步骤。

### 0435

推论　[`differentPrinciples`](../../PhilosophyLean/KantCritiques.lean#L5181)

若道德法则普遍有效，审慎原则依赖可缺席的欲求，两者便不处处一致，而且有一情形法则有效而该审慎条件不成立。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(prudence : A → I → Prop) . Material(prudence) ⟶ ¬Coincide(valid(l), prudence) ∧ (∃(x : A) (i : I) . valid(l, x, i) ∧ ¬prudence(x, i)))
~~~

**范围**　只用效力逐项相同作为原则同一的必要条件。见证来自欲求缺席，未说每一次审慎行为都违背义务。

### 0436

推论　[`remainingBranch`](../../PhilosophyLean/KantCritiques.lean#L5197)

设立法原则对每一主体在所有条件下都有效。审慎原则的适用以某种欲求为条件，而有主体在某些条件下并无这种欲求。再设自然秩序不保证有德者必得相称的幸福。则所列四路的析取成立，恰好当经中介的联结成立。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(prudence : A → I → Prop) . Material(prudence) ⟶ (∀(o : Order(W)) . ¬NaturalNecessity(o) ⟶ (∀(mediated : Prop) . Alternatives(l, prudence, o, mediated) ↔ mediated)))
~~~

**范围**　排去原则同一、以求福作德性动机及纯自然必然三项。仍须证明分类穷尽及至少一路成立，中介在这里也没有命名。

## 自然条件与幸福的配称

[辩证论第二章 I，第 204–205、225 页，AA V 113–114、124–125](<https://www.korpora.org/Kant/aa05/113.html>)

> Verknüpfung der Glückseligkeit mit der Tugend

康德把自然因果作用联系到对于自然法则的知识和运用这些法则的能力。要说明幸福同德性精确相称，他还涉及道德意向。这里把可用的自然条件抽象为分配所据的资料，检验这种额外规定的后果。

### 0437

概念与条件　[`exactFromData`](../../PhilosophyLean/KantCritiques.lean#L5214)

存在一个只随资料而定且人人领得恰当的结果，等价于资料相同者本就应得相同。

~~~text
∀(X, D, S : 𝒰) (data : X → S) (due : X → D) . (∃(outcome : X → D) . FromData(data, outcome) ∧ Fitting(due, outcome)) ↔ FromData(data, due)
~~~

**范围**　“随资料而定”只指同输入同输出。逆向可直接令所得等于所应得，未造出实际分配机制。

### 0438

推论　[`noNaturalGuarantee`](../../PhilosophyLean/KantCritiques.lean#L5222)

若结果只随现有资料而定，给出两例资料相同而应得不同，就能排除处处精确配称。

~~~text
∀(X, D, S : 𝒰) (data : X → S) (due, outcome : X → D) . FromData(data, outcome) ⟶ (∀(x, y : X) . data(x) = data(y) ⟶ due(x) ≠ due(y) ⟶ ¬Fitting(due, outcome))
~~~

**范围**　两例差异须另证。换一套能见到更多差别的资料后，结论未必沿用。

## 按自然规律取得所求的效果

[AA V 113](<https://www.korpora.org/Kant/aa05/113.html>)

> Naturgesetze

行动者能否得到幸福的效果，还取决于对自然规律的认识和运用这些规律的能力。

### 0439

推论　[`knowledgeOfNatureAndItsUse`](../../PhilosophyLean/KantCritiques.lean#L5228)

若凭自己的行动实现所求的自然效果须具备相应知识和运用能力，那么有缺少这种能力的实例，就有不能这样实现效果的实例。

~~~text
∀(X : 𝒰) (achievesEffect, knowsRelevantLaws, canUseLaws : X ⟶ Prop) . (∀(x : X) . achievesEffect(x) ⟶ knowsRelevantLaws(x) ∧ canUseLaws(x)) ⟶ (∃(x : X) . ¬canUseLaws(x)) ⟶ ∃(x : X) . ¬achievesEffect(x)
~~~

**范围**　实现限于借自己的知识和能力取得所求效果。

## 促进最高善的任务和对象的可能性

[AA V 114, 119](<https://www.korpora.org/Kant/aa05/114.html>)

> zu befördern

康德从最高善的实践可能性说到促进它的义务。第 119 页仍把尽自己的力量来促成它作为实践要求。

### 0440

推论　[`promotionOfTheHighestGood`](../../PhilosophyLean/KantCritiques.lean#L5237)

既有促进最高善的命令，若对象不可能就会使这项法则落空，而法则确有根据，则除了促进它的要求，还须承认它的可能性。

~~~text
∀(commandedToPromote, endPossible, endImpossible, lawGroundless : Prop) . (endImpossible ⟶ lawGroundless) ⟶ commandedToPromote ⟶ (¬lawGroundless) ⟶ (¬endPossible ⟶ endImpossible) ⟶ commandedToPromote ∧ endPossible
~~~

**范围**　由否定可能性过渡到不可能单列为前提。促成的义务依行动者的力量为限。

## 促成最高善和取得最高善

[第 205–207、214–215 页，AA V 114–115、119，参第 75、166–167 页](<https://www.korpora.org/Kant/aa05/114.html>)

> Beförderung des höchsten Guts

康德把促成最高善称作道德律规定的任务，又考察最高善本身若不可能对道德律有何后果。论证经过的两处可能性，一处涉及尽力促成，一处涉及整个对象。

### 0441

推论　[`impossibleEnd`](../../PhilosophyLean/KantCritiques.lean#L5249)

若仅由形式立法就有此任务，任务又要求至少有一个思辨相容的完满实例，同时全部思辨情形都排除这种实例，则法则不能普遍有效。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (task : Prop) (p : Project(W)) (o : Order(W)) . (FormAlone(determines(l)) ⟶ task) ⟶ (task ⟶ (∃(w : W) . speculative(p, w) ∧ Complete(o, w))) ⟶ (∀(w : W) . speculative(p, w) ⟶ ¬Complete(o, w)) ⟶ ¬Universal(valid(l))
~~~

**范围**　反证的关键是从任务到整体可实现的假设。

### 0442

推论　[`antinomy`](../../PhilosophyLean/KantCritiques.lean#L906)

若自然中有德而幸福不称的一例，且经创始者安排必使有德者得相称幸福，则以幸福作动机者无所定道德价值，单靠自然不保证配称，确有有德而不完满的例子，经该安排则有德者完满。

~~~text
∀(W : 𝒰) (o : Order(W)) . (∃(w : W) . natural(o, w) ∧ virtuous(o, w) ∧ ¬adequate(o, w)) ⟶ (∀(w : W) . throughAuthor(o, w) ⟶ virtuous(o, w) ⟶ adequate(o, w)) ⟶ (∀(x : Deed) . HappinessMotive(x) ⟶ ¬Worth(x)) ∧ ¬NaturalNecessity(o) ∧ (∃(w : W) . virtuous(o, w) ∧ ¬Complete(o, w)) ∧ (∀(w : W) . throughAuthor(o, w) ⟶ virtuous(o, w) ⟶ Complete(o, w))
~~~

**范围**　动机一支依价值定义，另一支依失配见证与中介条件。未从失配本身推出创始者存在。

### 0443

例证　[`twoRanges`](../../PhilosophyLean/KantCritiques.lean#L5260)

给定分配中，自然本身不保证配称。经创始者安排则有德者完满，并有一例同时在自然中、经这种安排且完满，思辨许可的情形却未必都完满。

~~~text
¬NaturalNecessity(distribution) ∧ (∀(w : 𝔹) . throughAuthor(distribution, w) ⟶ virtuous(distribution, w) ⟶ Complete(distribution, w)) ∧ (∃(w : 𝔹) . natural(distribution, w) ∧ throughAuthor(distribution, w) ∧ Complete(distribution, w)) ∧ ¬(∀(w : 𝔹) . speculative(possibleOrders, w) ⟶ Complete(distribution, w))
~~~

**范围**　自然和经中介两项可以重叠。区分是否有保证，无须把它们画成两个不相交的世界。

## 经由自然的理智创始者的联系

[AA V 114–115](<https://www.korpora.org/Kant/aa05/115.html>)

> vermittelst eines intelligibelen Urhebers

说德性不能成为幸福的原因，在康德这里受到一项条件的限制，即把人在感性世界的存在当作唯一的存在方式。

### 0444

推论　[`mediationByAnIntelligibleAuthor`](../../PhilosophyLean/KantCritiques.lean#L5278)

若经由自然的理智创始者的间接的必然因果联系是可能的，这又是德性与幸福的一种可能联系，则这种联系并非绝对不可能。

~~~text
∀(mediatedPossible, connectionPossible, absolutelyImpossible : Prop) . (mediatedPossible ⟶ connectionPossible) ⟶ (connectionPossible ⟶ ¬absolutelyImpossible) ⟶ mediatedPossible ⟶ connectionPossible ∧ ¬absolutelyImpossible
~~~

**范围**　这里取康德说间接联系未被排除的那一步。肯定该联系实际存在另需根据。

## 先有正直的意向才感到愉快

[AA V 116](<https://www.korpora.org/Kant/aa05/116.html>)

> die tugendhafte Gesinnung

康德重读伊壁鸠鲁说，人要因自己的正直而满足，已经须有他试图用这份满足来说明的意向。

### 0445

推论　[`pleasureAlreadyPresupposingVirtue`](../../PhilosophyLean/KantCritiques.lean#L5301)

若对自身德性感到愉快已预设德性意向，凡预设这一意向的感受都不能充当它最初的动因，则这份愉快也不能充当最初的动因。

~~~text
∀(X : 𝒰) (pleasureInVirtue, presupposesVirtue, firstIncentiveToVirtue : X ⟶ Prop) . (∀(x : X) . pleasureInVirtue(x) ⟶ presupposesVirtue(x)) ⟶ (∀(x : X) . presupposesVirtue(x) ⟶ ¬firstIncentiveToVirtue(x)) ⟶ ∀(x : X) . pleasureInVirtue(x) ⟶ ¬firstIncentiveToVirtue(x)
~~~

**范围**　最初指用来说明这份意向如何得到规定的根据。

## 依道德律行事后的满足与意志的最初动机

[第 208–214 页，AA V 115–119，参序第 15–17 页注](<https://www.korpora.org/Kant/aa05/116.html>)

> Gefühl der Annehmlichkeit

康德重读伊壁鸠鲁时指出，能从正直中得到这种愉快，已经预设对正直的重视。意志受法则规定也能产生行动的冲动，因而容易把此后感到的满足误当作起初预期的动机。

### 0446

推论　[`consequentPleasure`](../../PhilosophyLean/KantCritiques.lean#L5311)

若法则普遍有效，行为合规且由该法则规定动机，仅凭形式规定就有相应意识，由意识又必有愉快，而预先拿愉快作诱因会落在幸福动机下，则有道德价值并有愉快，且没有这种先在诱因。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(d : Deed) . conforms(d) ⟶ motive(d) = determines(l) ⟶ (∀(conscious, pleased, prior : Prop) . (FormAlone(motive(d)) ⟶ conscious) ⟶ (conscious ⟶ pleased) ⟶ (prior ⟶ HappinessMotive(d)) ⟶ Worth(d) ∧ pleased ∧ ¬prior))
~~~

**范围**　意识和感受的发生靠两个前提。末项所排除的是作为决定根据的愉快。

## 内感官中的错觉

[AA V 116–117](<https://www.korpora.org/Kant/aa05/117.html>)

> Täuschung der Sinne

意志由法则规定也产生行动的推动。康德说，把对这项规定的意识当成先起作用的感性冲动，便会误认动因。

### 0447

推论　[`anIllusionOfInnerSense`](../../PhilosophyLean/KantCritiques.lean#L5320)

若把法则规定意志的效果当成先行的感性推动会颠倒规定的次序，则有这种误认的地方就有对动因次序的误判。

~~~text
∀(X : 𝒰) (effectOfLaw, countedAsPriorImpulse, mistakenOrder : X ⟶ Prop) . (∀(x : X) . effectOfLaw(x) ⟶ countedAsPriorImpulse(x) ⟶ mistakenOrder(x)) ⟶ (∃(x : X) . effectOfLaw(x) ∧ countedAsPriorImpulse(x)) ⟶ ∃(x : X) . mistakenOrder(x)
~~~

**范围**　条件把误认的内容限定在这段关于内感官的说明中。

## 智性的自我满足

[AA V 117–118](<https://www.korpora.org/Kant/aa05/118.html>)

> intellectuell heißen

在遵循自己的道德准则时意识到自由，意识到意志的规定独立于倾向，康德由此说到一种消极的满足。倾向仍然可以影响感受。

### 0448

推论　[`intellectualContentment`](../../PhilosophyLean/KantCritiques.lean#L5330)

若遵循自己的道德准则时的自由意识含有意志的规定不依赖倾向的意识，二者又使人对自己感到满足，那么这里有对这种独立性的意识，也有相应的自我满足。

~~~text
∀(X : 𝒰) (awareOfFreedomInObservingMoralMaxims, independentInDetermination, contentWithOneself : X ⟶ Prop) . (∀(x : X) . awareOfFreedomInObservingMoralMaxims(x) ⟶ independentInDetermination(x)) ⟶ (∀(x : X) . awareOfFreedomInObservingMoralMaxims(x) ⟶ independentInDetermination(x) ⟶ contentWithOneself(x)) ⟶ ∀(x : X) . awareOfFreedomInObservingMoralMaxims(x) ⟶ independentInDetermination(x) ∧ contentWithOneself(x)
~~~

**范围**　独立限于意志由什么规定，主体仍有倾向。

## 纯粹实践理性的优先地位

[第二章 III 第 215–219 页，AA V 119–121，参第 257–259 页](<https://www.korpora.org/Kant/aa05/119.html>)

> Primat der reinen praktischen Vernunft

理性的两种使用相联，实践兴趣可以要求思辨理性接纳某些命题。康德先限制要求的来源，再要求与思辨理性已有认识不抵触。这里把不抵触和有共同实践立场写成明确条件。

### 0449

推论　[`primacy`](../../PhilosophyLean/KantCritiques.lean#L927)

若一项要求在所有实践许可情形中成立，就有一个思辨相容的情形满足它。

~~~text
∀(W : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∃(w : W) . speculative(p, w) ∧ q(w))
~~~

**范围**　实践许可域在定义中非空，且包含于思辨许可域。由此只得相容，尚未证明它在理论上必然。

### 0450

推论　[`properExtension`](../../PhilosophyLean/KantCritiques.lean#L5352)

若实践需要某项而思辨允许它不成立，则思辨已定者都为实践所保留，反向不全成立，思辨也不能确立其否定，且有一个思辨相容的情形同时满足全部实践要求。

~~~text
∀(W : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∃(w : W) . speculative(p, w) ∧ ¬q(w)) ⟶ (∀(r : W → Prop) . Established(p, r) ⟶ Need(p, r)) ∧ ¬(∀(r : W → Prop) . Need(p, r) ⟶ Established(p, r)) ∧ ¬Established(p, λ(w : W) . ¬q(w)) ∧ (∃(w : W) . speculative(p, w) ∧ (∀(r : W → Prop) . Need(p, r) ⟶ r(w)))
~~~

**范围**　取任何一个实践许可的情形作共同见证。所谓“已定”限制为思辨域全称。

## 思辨理性接纳与实践兴趣不可分的命题

[AA V 120–121](<https://www.korpora.org/Kant/aa05/121.html>)

> unabtrennlich zum praktischen Interesse

有些命题思辨理性不能独自确立，但同它已有的认识并不冲突。与纯粹理性的实践兴趣不可分时，这些命题须得到接纳。

### 0451

推论　[`receptionBySpeculativeReason`](../../PhilosophyLean/KantCritiques.lean#L5366)

若与纯粹实践兴趣不可分且同思辨认识相容的命题须由思辨理性接纳，那么有这样而又无思辨证明的命题，便有须接纳却未由思辨证明的命题。

~~~text
∀(X : 𝒰) (inseparable, compatible, speculativeProof, accepted : X ⟶ Prop) . (∀(x : X) . inseparable(x) ⟶ compatible(x) ⟶ accepted(x)) ⟶ (∃(x : X) . inseparable(x) ∧ compatible(x) ∧ ¬speculativeProof(x)) ⟶ ∃(x : X) . accepted(x) ∧ ¬speculativeProof(x)
~~~

**范围**　命题同实践兴趣的联系是不可分的，思辨上的相容只是另一项条件。

## 纯粹理性自身的实践运用

[AA V 121](<https://www.korpora.org/Kant/aa05/121.html>)

> reine Vernunft

实践兴趣居先的论证以纯粹理性自身在实践上有效为条件。凭倾向提出的要求不因此取得这一地位。

### 0452

推论　[`reasonPracticalOfItself`](../../PhilosophyLean/KantCritiques.lean#L5375)

若依据优先地位提出的要求须出自纯粹实践兴趣，单凭倾向的要求缺此根据，则不能靠这项优先地位让理性接纳它。

~~~text
∀(X : 𝒰) (authorizedByPrimacy, purePracticalInterest, merelyInclination : X ⟶ Prop) . (∀(x : X) . authorizedByPrimacy(x) ⟶ purePracticalInterest(x)) ⟶ (∀(x : X) . merelyInclination(x) ⟶ ¬purePracticalInterest(x)) ⟶ ∀(x : X) . merelyInclination(x) ⟶ ¬authorizedByPrimacy(x)
~~~

**范围**　限制涉及提出要求的兴趣从何而来。

## 不死、同一人格与无限进展

[第二章 IV 第 219–223 页及续注，AA V 122–123](<https://www.korpora.org/Kant/aa05/122.html>)

> Persönlichkeit desselben vernünftigen Wesens

法则要求意向与法则完全相称，感性世界的理性者却无一时刻可自许已达神圣。康德把进展同同一个理性者的持续存在及人格相接，又考虑无限者怎样看这条序列。以下不把这种眼光化约成某个有限时刻。

### 0453

推论　[`endless`](../../PhilosophyLean/KantCritiques.lean#L945)

若起初在场，任何在场而未神圣的阶段都延续至下一阶段，且任何有限的在场阶段都未神圣，则每个有限阶段都仍在场。

~~~text
∀(W : 𝒰) (r : Progress(W)) (w : W) . Pursuit(r, w) ⟶ Continuance(r, w)
~~~

**范围**　继续存续已在下一步条件里。逐步归纳没有单独证明人格同一或一个超时间的终点。

**相关校读证明**　[KpV.remainingIsNotAdvancing](../companion/KpV.md#s4)

## 进展中持续存在的同一人格

[AA V 122](<https://www.korpora.org/Kant/aa05/122.html>)

> Persönlichkeit desselben vernünftigen Wesens

康德把朝向完全相称的无限进展系于同一个理性者。他的存在和人格都须持续。

### 0454

推论　[`oneAndTheSameRationalBeing`](../../PhilosophyLean/KantCritiques.lean#L952)

若无限进展要求作此进展的理性者持续存在，也要求其人格持续，则有这样的进展就有同一个理性者兼具两种持续性。

~~~text
∀(X : 𝒰) (progressesWithoutEnd, continuesToExist, personalityPersists : X ⟶ Prop) . (∀(x : X) . progressesWithoutEnd(x) ⟶ continuesToExist(x)) ⟶ (∀(x : X) . progressesWithoutEnd(x) ⟶ personalityPersists(x)) ⟶ (∃(x : X) . progressesWithoutEnd(x)) ⟶ ∃(x : X) . continuesToExist(x) ∧ personalityPersists(x)
~~~

**范围**　两个条件共用同一主体。

## 感性世界中的神圣与进展

[AA V 122](<https://www.korpora.org/Kant/aa05/122.html>)

> Heiligkeit

康德称意向与道德律完全相合为神圣。感性世界的理性者在其存在的任何时刻都达不到它。

### 0455

推论　[`holinessAtNoMoment`](../../PhilosophyLean/KantCritiques.lean#L5397)

若意向完全相合即为神圣，而有限理性者在感性世界生存的每一时刻都未达神圣，则找不到其中一个已经完全相合的时刻。

~~~text
∀(X : 𝒰) (momentOfFiniteLife, completeConformity, holiness : X ⟶ Prop) . (∀(x : X) . completeConformity(x) ⟶ holiness(x)) ⟶ (∀(x : X) . momentOfFiniteLife(x) ⟶ ¬holiness(x)) ⟶ ¬(∃(x : X) . momentOfFiniteLife(x) ∧ completeConformity(x))
~~~

**范围**　量词逐一涉及有限的生存时刻。

## 不死、同一人格与无限进展

[第二章 IV 第 219–223 页及续注，AA V 122–123](<https://www.korpora.org/Kant/aa05/122.html>)

> Persönlichkeit desselben vernünftigen Wesens

法则要求意向与法则完全相称，感性世界的理性者却无一时刻可自许已达神圣。康德把进展同同一个理性者的持续存在及人格相接，又考虑无限者怎样看这条序列。以下不把这种眼光化约成某个有限时刻。

### 0456

推论　[`cumulative`](../../PhilosophyLean/KantCritiques.lean#L5408)

若持续进展条件成立，初项已达、已达者在以后存续时保留，且每次在场未神圣而达到某级都能再往后达到下一级，则一直存续，每项终会稳定达到，每个有限阶段却都未达神圣。

~~~text
∀(W : 𝒰) (r : Progress(W)) (w : W) . Pursuit(r, w) ⟶ (∀(met : ℕ → ℕ → Prop) . met(0, 0) ⟶ (∀(k, n, m : ℕ) . met(k, n) ⟶ n ≤ m ⟶ live(r, w, m) ⟶ met(k, m)) ⟶ (∀(k, n : ℕ) . live(r, w, n) ⟶ ¬holy(r, w, n) ⟶ met(k, n) ⟶ (∃(m : ℕ) . n < m ∧ met(k + 1, m))) ⟶ Continuance(r, w) ∧ EventuallyAll(met) ∧ (∀(n : ℕ) . ¬holy(r, w, n)))
~~~

**范围**　逐级增进与成果不失各是一条额外输入。分别终于达到仍不是同时达到。

## 经受考验的意向与继续进步的希望

[AA V 123](<https://www.korpora.org/Kant/aa05/123.html>)

> erprüften Gesinnung

以往由较坏到较好的进步使人认识到自己坚持这一方向的决心。康德在这里说的是能有的希望。

### 0457

推论　[`hopeFromATriedDisposition`](../../PhilosophyLean/KantCritiques.lean#L5430)

若经考验的进步使主体认识到坚持的决心，而这些又给他继续进步的希望，则他既认识到这种决心，也有理由怀抱希望。

~~~text
∀(X : 𝒰) (experiencedImprovement, steadfastResolve, reasonToHope : X ⟶ Prop) . (∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x)) ⟶ (∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x) ⟶ reasonToHope(x)) ⟶ ∀(x : X) . experiencedImprovement(x) ⟶ steadfastResolve(x) ∧ reasonToHope(x)
~~~

**范围**　第 123 页注说，自知出于真正的道德动机长期向善直至生命终了，足以怀抱这种希望，仍非确信。

## 幸福合乎道德意向的原因

[第二章 V 第 223–227 页，AA V 124–126，参第 261–262 页](<https://www.korpora.org/Kant/aa05/125.html>)

> Urheber

康德由幸福同道德意向的精确联系推到自然以外的原因，再由按法则的表象行动推到知性和意志。第 458、459 项另设分配模型，假定分配途径只有依据所列资料或经创始者安排。此限制及资料相同而应得不同的实例都是模型前提。

### 0458

推论　[`sourceInRange`](../../PhilosophyLean/KantCritiques.lean#L5460)

在实践许可情形中，若配称保证实际份额恰合应得，有两例资料相同而应得不同，又规定分配或全由资料决定或经创始者安排，则配称时必走后一条路。

~~~text
∀(X, S, D, W : 𝒰) (p : Project(W)) (o : Order(W)) (a : Account(p, o, X, S, D)) (w : W) . admissible(p, w) ⟶ adequate(o, w) ⟶ throughAuthor(o, w)
~~~

**范围**　资料途径不足靠一对差异见证。两路穷尽是外加的，排除一种机制本身不能证明另一路不可替代。

### 0459

推论　[`joinedRequirements`](../../PhilosophyLean/KantCritiques.lean#L5472)

法则普遍有效，若形式立法要求任务、任务要求最高善、许可域中德性带来进展，并用上一项的配给结构，则立法独立于质料，实践同时需要存续和创始者安排，思辨上有一例二者相容。

~~~text
∀(A, I, X, S, D, W : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(p : Project(W)) (o : Order(W)) (r : Progress(W)) (a : Account(p, o, X, S, D)) (task : Prop) . (FormAlone(determines(l)) ⟶ task) ⟶ (task ⟶ Need(p, Complete(o))) ⟶ (∀(w : W) . admissible(p, w) ⟶ virtuous(o, w) ⟶ Pursuit(r, w)) ⟶ Independent(determines(l)) ∧ Need(p, Continuance(r)) ∧ Need(p, throughAuthor(o)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(r, w) ∧ throughAuthor(o, w)))
~~~

**范围**　两项由同一实践许可域连接。延续由进展要求给出，创始者由配给结构的排除法引入。

### 0460

推论　[`postulates`](../../PhilosophyLean/KantCritiques.lean#L968)

若法则普遍有效，且给定最高善结构，则在实践上需要持续存在与经创始者的安排，并有一个思辨相容的情形同时满足两者。

~~~text
∀(A, I, W : 𝒰) (l : Legislation(A, I)) (p : Project(W)) (o : Order(W)) (r : Progress(W)) (h : Highest(l, p, o, r)) . Universal(valid(l)) ⟶ Need(p, Continuance(r)) ∧ Need(p, throughAuthor(o)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(r, w) ∧ throughAuthor(o, w))
~~~

**范围**　此处直接假定“配称要求创始者”一项。第 458–459 项拆开这一假设，仍保留途径穷尽的限制。

## 合乎德性的幸福作为希望的对象

[第二章 V 第 227–235 页，AA V 126–131，参第 166–167、196–197 页](<https://www.korpora.org/Kant/aa05/129.html>)

> zum Gegenstande der Hoffnung

康德在评述希腊学派和基督教道德时，由道德律走向宗教，说明德性相称的幸福如何成为希望的对象。若以得到幸福的希望作为遵守法则的动机，就会改变意志的规定根据。

### 0461

例证　[`hopeNotLegislation`](../../PhilosophyLean/KantCritiques.lean#L5553)

纯法则可以普遍有效且不依赖质料。实践域要求经创始者安排，思辨域内却不能只由法则效力推出这种安排。由求福决定的行为即使合规也不具模型所说的道德价值。

~~~text
Universal(valid(pureLaw)) ∧ Independent(determines(pureLaw)) ∧ Need(byPracticalInterest, throughAuthor(ways)) ∧ ¬(∀(w : 𝔹 × 𝔹) . speculative(byPracticalInterest, w) ⟶ Universal(valid(pureLaw)) ⟶ throughAuthor(ways, w)) ∧ (∀(d : Deed) . HappinessMotive(d) ⟶ conforms(d) ⟶ ¬Worth(d))
~~~

**范围**　三层判断在同一构造中相容。没有把信条写成取得普遍效力的前置条件。

## 三项公设与实践认识的增加

[第二章 VI–VII 第 238–249 页，AA V 132–138，回看序第 5–8 页](<https://www.korpora.org/Kant/aa05/132.html>)

> Diese Postulate

不死、积极意义的自由、上帝，在这里一同列出。法则怎样规定意志与法则所要求的整个对象怎样可能，仍有不同的论证次序。讨论认识的扩展时还须分清能用一个概念和能给对象添什么理论规定。

### 0462

推论　[`distinctRoutes`](../../PhilosophyLean/KantCritiques.lean#L5575)

若形式条件、普遍效力和最高善结构都具备，则有理性规定的实例且立法不依现象。经最高善的要求，实践还需持续存在与创始者安排，并有同时满足它们的思辨相容例。

~~~text
∀(A, I, X, W : 𝒰) (c : Account(A, I, X)) . RationalForm(c) ⟶ Universal(valid(rule(c))) ⟶ (∀(p : Project(W)) (o : Order(W)) (r : Progress(W)) (h : Highest(rule(c), p, o, r)) . (∃(x : X) . ByReason(c, x)) ∧ Free(c) ∧ Need(p, λ(w : W) . Continuance(r, w) ∧ throughAuthor(o, w)) ∧ (∃(w : W) . speculative(p, w) ∧ Continuance(r, w) ∧ throughAuthor(o, w)))
~~~

**范围**　自由一侧用意志规定，后两项用任务、进展与配给。合取结论不意味着三者全由同一前提直接推出。

## 承认对象与理论综合判断

[AA V 134–135](<https://www.korpora.org/Kant/aa05/135.html>)

> synthetisch urtheilen

实践上的扩展使理性能承认相应概念有对象。康德在此限制了凭这种承认就其对象所能断定的内容。

### 0463

推论　[`practicalExtension`](../../PhilosophyLean/KantCritiques.lean#L7089)

若实践公设使我们可以承认对象而不容许据此作理论综合判断，则有这样的公设，就有可承认其对象却无权据此作这种判断的情形。

~~~text
∀(X : 𝒰) (practicalPostulate, acknowledgedObject, licensesTheoreticalSynthesis : X ⟶ Prop) . (∀(x : X) . practicalPostulate(x) ⟶ acknowledgedObject(x)) ⟶ (∀(x : X) . practicalPostulate(x) ⟶ ¬licensesTheoreticalSynthesis(x)) ⟶ (∃(x : X) . practicalPostulate(x)) ⟶ ∃(x : X) . acknowledgedObject(x) ∧ ¬licensesTheoreticalSynthesis(x)
~~~

**范围**　考察单凭该公设取得的认识。

## 三项公设与实践认识的增加

[第二章 VI–VII 第 238–249 页，AA V 132–138，回看序第 5–8 页](<https://www.korpora.org/Kant/aa05/132.html>)

> Diese Postulate

不死、积极意义的自由、上帝，在这里一同列出。法则怎样规定意志与法则所要求的整个对象怎样可能，仍有不同的论证次序。讨论认识的扩展时还须分清能用一个概念和能给对象添什么理论规定。

### 0464

推论　[`useUnchanged`](../../PhilosophyLean/KantCritiques.lean#L5597)

给每一情形添上一个可任取的细节坐标，原命题仍只看首坐标，则实践上所需和思辨上已定两种地位各自保持原样。

~~~text
∀(W, S : 𝒰) (p : Project(W)) (s : S) (q : W → Prop) . (Need(enrich(p, s), λ(v : W × S) . q(π₁(v))) ↔ Need(p, q)) ∧ (Established(enrich(p, s), λ(v : W × S) . q(π₁(v))) ↔ Established(p, q))
~~~

**范围**　原域中的每个情形都能用指定细节扩成一例，反向才有保证。并未讨论与原事实紧密相关的新属性。

### 0465

推论　[`noAddedDescription`](../../PhilosophyLean/KantCritiques.lean#L5603)

若某项原为实践所需，添入的细节有一真例和一假例，则原项仍必需，而该细节的肯定和否定都非必需，固定许可的首坐标也判不定它。

~~~text
∀(W, S : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∀(property : S → Prop) (x, y : S) . property(x) ⟶ ¬property(y) ⟶ Need(enrich(p, x), λ(v : W × S) . q(π₁(v))) ∧ ¬Need(enrich(p, x), λ(v : W × S) . property(π₂(v))) ∧ ¬Need(enrich(p, x), λ(v : W × S) . ¬property(π₂(v))) ∧ ¬Settled(λ(u, v : W × S) . admissible(p, π₁(u)) ∧ π₁(u) = π₁(v), λ(v : W × S) . property(π₂(v))))
~~~

**范围**　这个结果依赖细节未被其他条件约束，不能用来排除有实践根据的进一步规定。

## 所识世界和一切可能世界的比较

[AA V 138](<https://www.korpora.org/Kant/aa05/138.html>)

> alle mögliche Welten

要从眼前世界的安排断定它是可能的最完善整体，康德说须知道一切可能世界，才能把它们同这个世界比较。

### 0466

推论　[`comparisonWithAllPossibleWorlds`](../../PhilosophyLean/KantCritiques.lean#L5615)

若由所识世界断定它最完善须认识所有可能世界，而这须全知，则不具备全知便不能这样断定。

~~~text
∀(establishesMaximum, knowsAllWorlds, omniscient : Prop) . (establishesMaximum ⟶ knowsAllWorlds) ⟶ (knowsAllWorlds ⟶ omniscient) ⟶ (¬omniscient) ⟶ ¬establishesMaximum
~~~

**范围**　限于凭这个世界的观察作的推断。

## 恋慕想象中的美与相信对象实存

[第二章 VIII，AA V 143 注](<https://www.korpora.org/Kant/aa05/143.html>)

> eines Verliebten

康德转述维岑曼所举的爱恋者，他从对所想象的美的需要推断相应对象实存。康德承认以倾向为根据的需要不足以支持这一步。下列反例只检验概念的内容能否决定对象实存。

### 0467

反例　[`contentAndExistence`](../../PhilosophyLean/KantCritiques.lean#L5623)

若概念域可举出一项，则可安排两种实存状况，实存者都符合该概念，概念内容相同却不能决定有无实存者。

~~~text
∀(X : 𝒰) (concept : X → Prop) . (∃(x : X) . concept(x)) ⟶ (∃(real : 𝔹 → X → Prop) . (∀(b : 𝔹) (x : X) . real(b, x) ⟶ concept(x)) ∧ ¬Settled(λ(x, x′ : 𝔹) . ∀(x′′ : X) . concept(x′′) ↔ concept(x′′), λ(b : 𝔹) . ∃(x : X) . real(b, x)))
~~~

**范围**　起点的见证是模型域中可描述的项。实存在另一个谓词里给出，不可把起点偷读为现实见证。

## 直至内心意向的认识

[AA V 140](<https://www.korpora.org/Kant/aa05/140.html>)

> Innersten meiner Gesinnung

康德转以最高善要求的精确配称考察世界创始者的知悉范围。这里连所有可能情况和全部将来都算在内。

### 0468

推论　[`theInmostDisposition`](../../PhilosophyLean/KantCritiques.lean#L5534)

若使幸福得以精确配称的原因须知道一切情形中的行为，而这项知识深入到意向，则这种原因须知悉内在意向。

~~~text
∀(sourceOfProportion, knowsAllConduct, knowsInnerDisposition : Prop) . (sourceOfProportion ⟶ knowsAllConduct) ⟶ (knowsAllConduct ⟶ knowsInnerDisposition) ⟶ sourceOfProportion ⟶ knowsInnerDisposition
~~~

**范围**　「一切情形」包括将来。这里的要求出自最高善的概念。

## 使后果相称的能力

[AA V 140](<https://www.korpora.org/Kant/aa05/140.html>)

> die angemessenen Folgen

同一句话接着说明，使人得到相应后果所涉及的力量。知识和力量分别由所需认识与所需实现的内容来说明。

### 0469

推论　[`thePowerToGiveCorrespondingConsequences`](../../PhilosophyLean/KantCritiques.lean#L5542)

若充分的创始者须知悉意向，又须能给予相称的后果，则两项要求都落在所设的同一创始者身上。

~~~text
∀(X : 𝒰) (adequateAuthor, knowsDispositions, canAssignConsequences : X ⟶ Prop) . (∀(x : X) . adequateAuthor(x) ⟶ knowsDispositions(x)) ⟶ (∀(x : X) . adequateAuthor(x) ⟶ canAssignConsequences(x)) ⟶ ∀(x : X) . adequateAuthor(x) ⟶ knowsDispositions(x) ∧ canAssignConsequences(x)
~~~

**范围**　这里只整理两项要求，没有另给一个实例。

## 爱恋者的愿望与理性的需要

[第二章 VIII 第 255–263 页，尤第 259 页注，AA V 142–146](<https://www.korpora.org/Kant/aa05/143.html>)

> eines Verliebten

康德引维岑曼的爱恋者。恋慕想象中的美，未足以断言真有这样的对象。康德承认依倾向而来的愿望不能给出这种推论的根据，继而诉诸来自义务的理性需要。要顺着这一需要推出设准，还要检验整个实践对象的可能条件。

### 0470

概念与条件　[`practicalFaith`](../../PhilosophyLean/KantCritiques.lean#L1016)

若实践域要求某项而思辨域容许反例，则以前者作主观充分、思辨全称作客观充分时，满足简式的信。

~~~text
∀(W : 𝒰) (p : Project(W)) (q : W → Prop) . Need(p, q) ⟶ (∃(w : W) . speculative(p, w) ∧ ¬q(w)) ⟶ Faith(Need(p, q), ∀(w : W) . speculative(p, w) ⟶ q(w))
~~~

**范围**　这里把充分性的两个位置分别填入，未模拟信者对自己理由的反思。可与第一批判第 306 项对读。

### 0471

反例　[`admirer`](../../PhilosophyLean/KantCritiques.lean#L5636)

给定至少有一个候选对象符合的愿望描述，可让两种情形里都有热望，所有实际存在的对象都符合这项描述，仍不能保证只要有热望就有实存对象。

~~~text
∀(X : 𝒰) (desired : X → Prop) . (∃(x : X) . desired(x)) ⟶ (∃(yearns : 𝔹 → Prop) (real : 𝔹 → X → Prop) . (∀(b : 𝔹) . yearns(b)) ∧ (∀(b : 𝔹) (x : X) . real(b, x) ⟶ desired(x)) ∧ ¬(∀(b : 𝔹) . yearns(b) ⟶ (∃(x : X) . real(b, x))))
~~~

**范围**　从所想内容到实在对象仍少一步。例子直接针对倾向的愿望，未替关于义务的另一条论证下结论。

### 0472

例证　[`subjectivelyNecessary`](../../PhilosophyLean/KantCritiques.lean#L5516)

模型里实践需要创始者，思辨上却容许德福配称而未诉诸创始者、也不满足所设可理解条件的一例。自然不作配称保证，思辨也既未确立配称必经创始者，又未排除创始者。

~~~text
Need(byPracticalInterest, throughAuthor(ways)) ∧ (∃(w : 𝔹 × 𝔹) . speculative(byPracticalInterest, w) ∧ Complete(ways, w) ∧ ¬throughAuthor(ways, w) ∧ ¬intelligible(w)) ∧ ¬NaturalNecessity(ways) ∧ ¬Established(byPracticalInterest, λ(w : 𝔹 × 𝔹) . Complete(ways, w) ⟶ throughAuthor(ways, w)) ∧ ¬Established(byPracticalInterest, λ(w : 𝔹 × 𝔹) . ¬throughAuthor(ways, w))
~~~

**范围**　这里可理解只准两路，按现有资料分配或经创始者安排。实践域另要求它成立，思辨域未加这项限制。

## 出于理性需要的赞同

[AA V 145–146](<https://www.korpora.org/Kant/aa05/146.html>)

> eines weisen Welturhebers

在主观的认识条件下，康德从促进最高善的需要说到接受一位有智慧的世界创始者。

### 0473

推论　[`assentFromTheNeedOfReason`](../../PhilosophyLean/KantCritiques.lean#L5645)

若这里的实践需要使人接受世界创始者的设定，而理论上没有证明，则据这种需要接受该设定，仍保留理论上未获证明的限制。

~~~text
∀(practicalNeed, assumesAuthor, theoreticallyDemonstrated : Prop) . (practicalNeed ⟶ assumesAuthor) ⟶ practicalNeed ⟶ (¬theoreticallyDemonstrated) ⟶ assumesAuthor ∧ ¬theoreticallyDemonstrated
~~~

**范围**　理论证明的缺乏独立给出，未由实践需要推出。

## 若奖罚始终明摆在眼前

[第二章 IX 第 263–266 页，AA V 146–148](<https://www.korpora.org/Kant/aa05/147.html>)

> Marionettenspiel

康德设想若上帝与永恒始终带着威严呈现在眼前，大量行为可能因恐惧或希望而合规，场面如牵线戏。这个推断依赖人怎样回应如此显明的对象。

### 0474

推论　[`marionettes`](../../PhilosophyLean/KantCritiques.lean#L5655)

若一切行为都合规，每项都出于恐惧或求赏，且这两种都属于以幸福作动机，则合规仍在，却没有一项具有道德价值。

~~~text
∀(X : 𝒰) (scene : X → Deed) (fear, reward : X → Prop) . (∀(x : X) . conforms(scene(x))) ⟶ (∀(x : X) . fear(x) ∨ reward(x)) ⟶ (∀(x : X) . fear(x) ⟶ HappinessMotive(scene(x))) ⟶ (∀(x : X) . reward(x) ⟶ HappinessMotive(scene(x))) ⟶ (∀(x : X) . conforms(scene(x))) ∧ ¬(∃(x : X) . Worth(scene(x)))
~~~

**范围**　行为动机全落在两种诱因里已由前提规定。论证未把知识本身当作足以排除道德价值的条件。

**相关校读证明**　[KpV.incentiveCoverage](../companion/KpV.md#s5)

## 牵线戏中的动作

[AA V 147](<https://www.korpora.org/Kant/aa05/147.html>)

> Marionettenspiel

假定人的天性仍如今日，若恐惧和希望支配一切行动，康德说遵行法则的表现将像牵线戏一般。

### 0475

推论　[`gesturesWithoutLife`](../../PhilosophyLean/KantCritiques.lean#L5667)

若在所设情形中一切行动都由威胁或奖赏推动，这样的行为都合规却缺少道德动因，就有合规表现和道德动因的缺失并存。

~~~text
∀(X : 𝒰) (allConductByThreatOrReward, conforms, lacksMoralMotive : X ⟶ Prop) . (∀(x : X) . allConductByThreatOrReward(x) ⟶ conforms(x)) ⟶ (∀(x : X) . allConductByThreatOrReward(x) ⟶ lacksMoralMotive(x)) ⟶ ∀(x : X) . allConductByThreatOrReward(x) ⟶ conforms(x) ∧ lacksMoralMotive(x)
~~~

**范围**　这项推断在原文中以人的天性仍如今日为限。

## 使客观实践法则对人的准则发生作用

[方法论初印第 267–272 页及第 284–287 页，AA V 151–153、159–161](<https://www.korpora.org/Kant/aa05/151.html>)

> Einfluß auf die Maximen

方法论在这里问，客观实践的法则怎样对人的准则实际发生作用。以奖惩引导合规，示范出于义务的行动，以及学习者自己能否稳定采用这种动机，需要不同证据。

### 0476

例证　[`exercises`](../../PhilosophyLean/KantCritiques.lean#L1022)

任给一项确实符合要求的判定，可造两个外在合规判断都等于它的行为，一个有道德价值，一个没有。

~~~text
∀(right : Prop) . right ⟶ (∃(x, y : Deed) . conforms(x) = right ∧ conforms(y) = right ∧ Worth(x) ∧ ¬Worth(y))
~~~

**范围**　练习材料把动机分别指定。这里只保证这类配对在模型内可造。

### 0477

概念与条件　[`worthAndEfficacy`](../../PhilosophyLean/KantCritiques.lean#L7151)

以法则施教所得的练习反应有价值恰好当它合规，以利益为动机的都无此价值。凡利益法使之合规者法则法也能使之合规，等价于两反应函数的肯定值逐项包含。

~~~text
∀(X : 𝒰) (law, gain : X → 𝔹) . (∀(x : X) . Worth(response(law, form, x)) ↔ law(x) = true) ∧ (∀(x : X) . ¬Worth(response(gain, matter, x))) ∧ ((∀(x : X) . conforms(response(gain, matter, x)) ⟶ conforms(response(law, form, x))) ↔ (∀(x : X) . gain(x) = true ⟶ law(x) = true))
~~~

**范围**　模型仅在法则法的反应合规时取形式动机。前半依据价值定义。后半只是教育效果命题的改写，未从前半推出哪种教法更有效。

## 观察所得的动因感受力

[AA V 152–153](<https://www.korpora.org/Kant/aa05/153.html>)

> Empfänglichkeit solcher Triebfedern

康德说明自己能从日常观察提出什么证据。纯粹义务的表象能引起感受，整套方法尚未施行。

### 0478

推论　[`evidenceOfReceptivity`](../../PhilosophyLean/KantCritiques.lean#L7169)

若这里的观察显示人能感受这种动因，尚未证实道德改善的效果，则有这样的观察时就有感受力的证据，而不能凭它证实改善。

~~~text
∀(X : 𝒰) (observation, showsReceptivity, provesImprovement : X ⟶ Prop) . (∀(x : X) . observation(x) ⟶ showsReceptivity(x)) ⟶ (∀(x : X) . observation(x) ⟶ ¬provesImprovement(x)) ⟶ (∃(x : X) . observation(x)) ⟶ ∃(x : X) . showsReceptivity(x) ∧ ¬provesImprovement(x)
~~~

**范围**　限于康德准备提出的观察材料。

## 使客观实践法则对人的准则发生作用

[方法论初印第 267–272 页及第 284–287 页，AA V 151–153、159–161](<https://www.korpora.org/Kant/aa05/151.html>)

> Einfluß auf die Maximen

方法论在这里问，客观实践的法则怎样对人的准则实际发生作用。以奖惩引导合规，示范出于义务的行动，以及学习者自己能否稳定采用这种动机，需要不同证据。

### 0479

推论　[`recurringInducement`](../../PhilosophyLean/KantCritiques.lean#L7114)

若每个被标记的阶段都由求福决定，且无论从何时起以后总还有被标记阶段，就不存在从此步步有道德价值的起点。

~~~text
∀(acts : ℕ → Deed) (atStage : ℕ → Prop) . Prompted(acts, atStage) ⟶ (∀(i : ℕ) . ∃(j : ℕ) . i ≤ j ∧ atStage(j)) ⟶ ¬(∃(i : ℕ) . SteadyFrom(acts, i))
~~~

**范围**　无须每时都有诱因。所排除的是最终持续有价值，未否认其间可以有尽责之举。

## 用利害作最初的引导

[AA V 152](<https://www.korpora.org/Kant/aa05/152.html>)

> vorbereitenden Anleitungen

对尚未教化或已荒疏的心灵，康德允许先以自身利益引导，随后诉诸纯粹的道德动因。

### 0480

推论　[`preliminaryGuidance`](../../PhilosophyLean/KantCritiques.lean#L7128)

若开始时的引导借助利益，而利益不能充当最终的道德动因，则这项初步引导不能充当那种动因。

~~~text
∀(X : 𝒰) (preliminaryAppeal, usesAdvantage, finalMoralIncentive : X ⟶ Prop) . (∀(x : X) . preliminaryAppeal(x) ⟶ usesAdvantage(x)) ⟶ (∀(x : X) . usesAdvantage(x) ⟶ ¬finalMoralIncentive(x)) ⟶ ∀(x : X) . preliminaryAppeal(x) ⟶ ¬finalMoralIncentive(x)
~~~

**范围**　所说的初步引导限于康德所列的教育情形。

## 持久而准确地遵循准则

[AA V 152–153](<https://www.korpora.org/Kant/aa05/152.html>)

> Dauer und Pünktlichkeit

谈到持久和准确地遵循道德准则时，康德把纯粹道德兴趣说成唯一的动因。

### 0481

推论　[`durationInFollowingMaxims`](../../PhilosophyLean/KantCritiques.lean#L7136)

若持久而准确的遵循要求纯粹道德兴趣，单凭利益的行为又没有这项兴趣，则单凭利益达不到这里所要求的遵循。

~~~text
∀(X : 𝒰) (lastingAndExact, pureMoralInterest, merelyByGain : X ⟶ Prop) . (∀(x : X) . lastingAndExact(x) ⟶ pureMoralInterest(x)) ⟶ (∀(x : X) . merelyByGain(x) ⟶ ¬pureMoralInterest(x)) ⟶ ∀(x : X) . merelyByGain(x) ⟶ ¬lastingAndExact(x)
~~~

**范围**　动因的必要性是原段所作的判断。

## 从反复判断到持久印象的希望

[AA V 154](<https://www.korpora.org/Kant/aa05/154.html>)

> öftere Übung

教育者可以变更事例的情节，让学生判断行为中道德内容的多少。康德对反复练习的期望是留下持久的敬重和厌恶。

### 0482

推论　[`repeatedExerciseOfJudgment`](../../PhilosophyLean/KantCritiques.lean#L7178)

若反复练习使人分辨行为动因的纯粹性，而这样练习和分辨使人有理由期待持久印象，那么这种练习给出上述期待的根据。

~~~text
∀(X : 𝒰) (exercise, distinguishesPurity, groundsHopeOfLastingImpression : X ⟶ Prop) . (∀(x : X) . exercise(x) ⟶ distinguishesPurity(x)) ⟶ (∀(x : X) . exercise(x) ⟶ distinguishesPurity(x) ⟶ groundsHopeOfLastingImpression(x)) ⟶ ∀(x : X) . exercise(x) ⟶ groundsHopeOfLastingImpression(x)
~~~

**范围**　结论只写教育者可以抱有的希望。

## 给孩子讲一个拒绝诬陷的故事

[方法论第 273–279 页，AA V 153–156](<https://www.korpora.org/Kant/aa05/155.html>)

> den Verleumdern einer unschuldigen

康德设想把下面的故事交给十岁男孩评判。故事讲正直者拒绝参加诬陷。起初有人许以重礼或高位。后来他可能失去友谊和遗产，遭权势者迫害，自由、生命及家人的处境也受到威胁。听者愈发敬重正直者。这里用附加的利益清单记录情节推移时排除的动机解释。

### 0483

概念与条件　[`newLoss`](../../PhilosophyLean/KantCritiques.lean#L7212)

一种解释经受得住两批损失合并起来的考验，恰好当它分别经受得住两批考验。

~~~text
∀(X, I : 𝒰) (requires : X → I → Prop) (previous, further : I → Prop) (x : X) . Survives(requires, λ(i : I) . previous(i) ∨ further(i), x) ↔ Survives(requires, previous, x) ∧ Survives(requires, further, x)
~~~

**范围**　“经受得住”规定为它所必需的利益无一列在损失中。这里未让人的动机随打击改换。

## 谢绝重礼或高位

[AA V 155–156](<https://www.korpora.org/Kant/aa05/155.html>)

> große Geschenke oder hohen Rang

康德设想交给孩子评判的故事先写拒绝诬陷无辜者。劝诱所用的是大笔馈赠或高位，正直者拒绝了它们。

### 0484

推论　[`theOfferOfGiftsOrRank`](../../PhilosophyLean/KantCritiques.lean#L7236)

若所提的重礼或高位都被拒绝，拒绝了的东西又没有为谋利而收下，则给定这种劝诱，就有一件他拒绝而未为谋利收下的东西。

~~~text
∀(X : 𝒰) (offered, giftOrRank, refused, takenForGain : X ⟶ Prop) . (∀(x : X) . offered(x) ⟶ giftOrRank(x) ⟶ refused(x)) ⟶ (∀(x : X) . refused(x) ⟶ ¬takenForGain(x)) ⟶ (∃(x : X) . offered(x) ∧ giftOrRank(x)) ⟶ ∃(x : X) . refused(x) ∧ ¬takenForGain(x)
~~~

**范围**　只取故事开头已经谢绝的利益。

## 家人哀求时仍坚持正直的决心

[AA V 156](<https://www.korpora.org/Kant/aa05/156.html>)

> seinem Vorsatze der Redlichkeit

家人面临困苦，恳求正直者退让。康德特意说明他也会为家人和自己的遭遇痛心。

### 0485

推论　[`remainingTrueToTheResolution`](../../PhilosophyLean/KantCritiques.lean#L7247)

在家人哀求、本人深感痛苦而仍忠于正直决心的情节下，若坚持这个决心便不退让，则家人的哀求和本人的痛苦都同他的不退让并存。

~~~text
∀(familyPleads, feelsDistress, keepsResolution, givesIn : Prop) . (keepsResolution ⟶ ¬givesIn) ⟶ familyPleads ⟶ feelsDistress ⟶ keepsResolution ⟶ familyPleads ∧ feelsDistress ∧ ¬givesIn
~~~

**范围**　三个情节由故事给定。

**相关校读证明**　[KpV.characterAndPlight](../companion/KpV.md#s6)

## 给孩子讲一个拒绝诬陷的故事

[方法论第 273–279 页，AA V 153–156](<https://www.korpora.org/Kant/aa05/155.html>)

> den Verleumdern einer unschuldigen

康德设想把下面的故事交给十岁男孩评判。故事讲正直者拒绝参加诬陷。起初有人许以重礼或高位。后来他可能失去友谊和遗产，遭权势者迫害，自由、生命及家人的处境也受到威胁。听者愈发敬重正直者。这里用附加的利益清单记录情节推移时排除的动机解释。

### 0486

推论　[`testOfPurity`](../../PhilosophyLean/KantCritiques.lean#L7222)

若每项行动合规，凡依靠某利益都属求福动机，且每一求福动机都能在已排除的利益中找出一项依赖，那么解释能经受排除当且仅当行动有道德价值。

~~~text
∀(X, I : 𝒰) (readAs : X → Deed) (requires : X → I → Prop) (lost : I → Prop) . (∀(x : X) . conforms(readAs(x))) ⟶ (∀(x : X) (i : I) . requires(x, i) ⟶ HappinessMotive(readAs(x))) ⟶ (∀(x : X) . HappinessMotive(readAs(x)) ⟶ (∃(i : I) . requires(x, i) ∧ lost(i))) ⟶ (∀(x : X) . Survives(requires, lost, x) ↔ Worth(readAs(x)))
~~~

**范围**　清单不必包含每个名目，但必须击中每个质料动机。

## 少年听者的敬重和愿望

[AA V 155–156](<https://www.korpora.org/Kant/aa05/156.html>)

> selbst ein solcher Mann sein zu können

听者从赞许到惊叹，再到敬重，愿意自己也成为这样的人。康德在括号里另说，他并不愿身处这样的境况。

### 0487

推论　[`theChildsResponse`](../../PhilosophyLean/KantCritiques.lean#L7255)

依康德所设想的反应，听者敬重正直者，愿意成为这样的人，却不愿自己也落在这样的境况里。

~~~text
∀(reveres, wishesToBeLikeHim, wishesForHisPlight : Prop) . reveres ⟶ wishesToBeLikeHim ⟶ (¬wishesForHisPlight) ⟶ reveres ∧ wishesToBeLikeHim ∧ ¬wishesForHisPlight
~~~

**范围**　把原句及括注合在一起，限明这个愿望的对象。

## 除去求福动因后影响增强

[AA V 156](<https://www.korpora.org/Kant/aa05/156.html>)

> ein Hinderniß gewesen sein

康德从去掉某物会增强一种力量的作用，推到被去掉的东西原来就是阻碍。

### 0488

推论　[`removingAdmixturesOfHappiness`](../../PhilosophyLean/KantCritiques.lean#L7262)

若去掉求自身幸福的动因使道德律对人心的影响增强，而凡去掉后能增强这一影响的原来都是阻碍，则这种动因的掺入是阻碍。

~~~text
∀(X : 𝒰) (motiveOfHappiness, removalStrengthens, obstacle : X ⟶ Prop) . (∀(x : X) . motiveOfHappiness(x) ⟶ removalStrengthens(x)) ⟶ (∀(x : X) . removalStrengthens(x) ⟶ obstacle(x)) ⟶ ∀(x : X) . motiveOfHappiness(x) ⟶ obstacle(x)
~~~

**范围**　两项前提都来自同一段。

## 一时激昂、英勇牺牲和不可违的要求

[方法论第 279–284 页，AA V 156–159，参第 54 页](<https://www.korpora.org/Kant/aa05/158.html>)

> sich von selbst und unbefohlen

康德忧虑鼓动少年过早追求高尚非常的行为，随后请人比较冒险救援、主动为国捐躯与在威胁下拒绝违背义务。关键包括这些事是否无可推辞，以及呈现方式能否持久影响意向。

### 0489

推论　[`passingFervour`](../../PhilosophyLean/KantCritiques.lean#L7189)

若挑战一再出现，从某时起不再激动，而面对挑战时只有激动才能促使行动，那么从任一时刻往后都找得到遭遇挑战却未行动的一次。

~~~text
∀(challenge, excitement, acts : ℕ → Prop) . (∀(i : ℕ) . ∃(j : ℕ) . i ≤ j ∧ challenge(j)) ⟶ (∃(i : ℕ) . ∀(j : ℕ) . i ≤ j ⟶ ¬excitement(j)) ⟶ (∀(j : ℕ) . challenge(j) ⟶ acts(j) ⟶ excitement(j)) ⟶ (∀(i : ℕ) . ∃(j : ℕ) . i ≤ j ∧ challenge(j) ∧ ¬acts(j))
~~~

**范围**　排除其他动机是这项不足证明的要件。热情可消退本身并不决定以后不行动。

### 0490

推论　[`doubtAboutSacrifice`](../../PhilosophyLean/KantCritiques.lean#L7282)

若主动挺身与未主动挺身各有合规的答复，则合规答复中既有主动挺身的，也有未主动挺身的。

~~~text
∀(X : 𝒰) (answers, right, volunteers : X → Prop) . (∃(x : X) . answers(x) ∧ right(x) ∧ volunteers(x)) ⟶ (∃(x : X) . answers(x) ∧ right(x) ∧ ¬volunteers(x)) ⟶ ¬Required(answers, right, volunteers) ∧ ¬Required(answers, right, λ(x : X) . ¬volunteers(x))
~~~

**范围**　两种合规答复的存在是对原文疑虑的一种试读。未裁定某一具体救援的义务。

### 0491

推论　[`refusalAndEffect`](../../PhilosophyLean/KantCritiques.lean#L7294)

若有合规答复，合规排除伪证，且也有作伪证的可选答复，则合规答复都必须拒绝伪证，拒绝确实可行，全部答复却既非都合规也非都作伪证。

~~~text
∀(X : 𝒰) (answers, right, falseWitness : X → Prop) . (∃(x : X) . answers(x) ∧ right(x)) ⟶ (∀(x : X) . right(x) ⟶ ¬falseWitness(x)) ⟶ (∃(y : X) . answers(y) ∧ falseWitness(y)) ⟶ Required(answers, right, λ(x : X) . ¬falseWitness(x)) ∧ CanRefuse(answers, falseWitness) ∧ ¬(∀(x : X) . answers(x) ⟶ right(x)) ∧ ¬(∀(x : X) . answers(x) ⟶ falseWitness(x))
~~~

**范围**　规范要求在合规答复中量化，实际可选范围还包括违反要求的答复。没有预测这个人会怎样答。

## 先辨行动合乎的义务，再辨是否出于义务

[方法论第 284–286 页，AA V 159–160](<https://www.korpora.org/Kant/aa05/159.html>)

> leges obligandi a legibus obligantibus

判断练习先辨明行动在客观上是否合乎法则，哪些法则只供给有义务的根据，哪些在此事上确有约束力。康德以他人的需要和权利为例，再让学习者问行动是否为了法则而做。

### 0492

概念与条件　[`scopeOfFirstQuestion`](../../PhilosophyLean/KantCritiques.lean#L7320)

满足所有相关根据一定满足有约束力的要求。若一项合格行动还能遗漏某个根据，这种事发生恰好当有非约束性根据可被某项合格行动遗漏。

~~~text
∀(X, D : 𝒰) (c : Case(D, X)) . (∀(x : X) . MeetsAllGrounds(c, x) ⟶ Meets(c, x)) ∧ ((∃(x : X) (d : D) . Meets(c, x) ∧ ground(c, d) ∧ ¬fulfills(c, d, x)) ↔ (∃(d : D) . ground(c, d) ∧ ¬binding(c, d) ∧ (∃(x : X) . Meets(c, x) ∧ ¬fulfills(c, d, x))))
~~~

**范围**　每一真正约束的要求都是理由，反向没有假设。也没有把非约束性理解成必被违反。

## 一次行动中他人的需要和权利

[AA V 159](<https://www.korpora.org/Kant/aa05/159.html>)

> das Recht derselben

康德把他人的需要向我提出的要求，同他人的权利向我提出的要求放在一次行动中考察。前者给出义务的根据，后者在这里具有约束力。

### 0493

推论　[`needAndRightInOneAction`](../../PhilosophyLean/KantCritiques.lean#L7331)

若需要提供有义务的根据，权利在此事上提出有约束力的要求，而同一行动涉及他人的需要和权利，就有一项行动须同时考察该根据和该要求。

~~~text
∀(Act : 𝒰) (fromNeed, fromRight, ground, binding : Act ⟶ Prop) . (∀(x : Act) . fromNeed(x) ⟶ ground(x)) ⟶ (∀(x : Act) . fromRight(x) ⟶ binding(x)) ⟶ (∃(x : Act) . fromNeed(x) ∧ fromRight(x)) ⟶ ∃(x : Act) . ground(x) ∧ binding(x)
~~~

**范围**　两项所指的是同一行动。这里保留原文对各项作用的限定。

## 先辨行动合乎的义务，再辨是否出于义务

[方法论第 284–286 页，AA V 159–160](<https://www.korpora.org/Kant/aa05/159.html>)

> leges obligandi a legibus obligantibus

判断练习先辨明行动在客观上是否合乎法则，哪些法则只供给有义务的根据，哪些在此事上确有约束力。康德以他人的需要和权利为例，再让学习者问行动是否为了法则而做。

### 0494

推论　[`twoQuestions`](../../PhilosophyLean/KantCritiques.lean#L7345)

把个案的合格性和所配动机合成行为，其道德价值等价于合格且非求福动机。有某种配法取得价值恰好当合格。即使合格，单看这一点也不够决定价值。

~~~text
∀(X, D : 𝒰) (c : Case(D, X)) (x : X) . (∀(m : Deed) . Worth(asDeed(c, x, m)) ↔ Meets(c, x) ∧ ¬HappinessMotive(m)) ∧ ((∃(m : Deed) . Worth(asDeed(c, x, m))) ↔ Meets(c, x)) ∧ (Meets(c, x) ⟶ ¬Settled(λ(a, b : Deed) . conforms(asDeed(c, x, a)) ↔ conforms(asDeed(c, x, b)), λ(m : Deed) . Worth(asDeed(c, x, m))))
~~~

**范围**　可自由加入一种合式动机是存在方向的根据。它不保证现实行动者真用了这种动机。

## 欣赏德性的美与实际致力于它

[AA V 160](<https://www.korpora.org/Kant/aa05/160.html>)

> laudatur et alget

康德说，判断的练习使合于法则的思维方式显出一种美。这种美引人欣赏，尚未使人追求它。

### 0495

推论　[`admirationAndSeekingVirtue`](../../PhilosophyLean/KantCritiques.lean#L8694)

若确有受到赞赏却未被追求的德性形象，则不能从赞赏一概推到实际追求。

~~~text
∀(X : 𝒰) (admired, activelySought : X ⟶ Prop) . (∃(x : X) . admired(x) ∧ ¬activelySought(x)) ⟶ ¬(∀(x : X) . admired(x) ⟶ activelySought(x))
~~~

**范围**　反例取自康德对此项练习作用的说明。

## 承认过错和提出补偿

[方法论第 286–288 页，AA V 160–161](<https://www.korpora.org/Kant/aa05/161.html>)

> Anerbietung zur Genugthuung

只有自己知道错在己方时，坦白并提出补偿会遇到虚荣、私利和对方引起的厌恶。康德让学习者注意即使感到这些阻力，也可以不由它们决定行动。自重还会在新的选择中发挥防护作用。

### 0496

推论　[`negativePerfection`](../../PhilosophyLean/KantCritiques.lean#L7376)

若动机清单充分，则感受到的各项诱因都没有作决定，恰好当动机独立于质料。行为有道德价值又恰好当它合规并经受住这些诱因。

~~~text
∀(I : 𝒰) (d : Deliberation(I)) . AdequateList(d) ⟶ (Withstands(d) ↔ Independent(motive(act(d)))) ∧ (Worth(act(d)) ↔ conforms(act(d)) ∧ Withstands(d))
~~~

**范围**　每个决定性的列入项都被感到且属质料。充分性反向要求任何质料动机都留下某个决定项。

## 自认有错并提出补偿

[AA V 161](<https://www.korpora.org/Kant/aa05/161.html>)

> Anerbietung zur Genugthuung

只有我知道错在自己这边。虚荣、私利和对受损者的反感妨碍我坦白并提出补偿，康德说我仍能越过这些阻碍。

### 0497

推论　[`acknowledgementAndReparation`](../../PhilosophyLean/KantCritiques.lean#L7389)

若能克服这些顾虑就能够承认过错并提出补偿，则在确有阻力又能够越过它们的情形下，既有阻力，又有承认和提出补偿的能力。

~~~text
∀(resistance, canOvercome, canAcknowledge, canOfferReparation : Prop) . (canOvercome ⟶ canAcknowledge ∧ canOfferReparation) ⟶ resistance ⟶ canOvercome ⟶ resistance ∧ canAcknowledge ∧ canOfferReparation
~~~

**范围**　能力取自康德的第一人称陈述。

## 承认过错和提出补偿

[方法论第 286–288 页，AA V 160–161](<https://www.korpora.org/Kant/aa05/161.html>)

> Anerbietung zur Genugthuung

只有自己知道错在己方时，坦白并提出补偿会遇到虚荣、私利和对方引起的厌恶。康德让学习者注意即使感到这些阻力，也可以不由它们决定行动。自重还会在新的选择中发挥防护作用。

### 0498

推论　[`selfScrutiny`](../../PhilosophyLean/KantCritiques.lean#L7402)

若清单充分，任何决定性私利都会受到自审谴责，而被谴责的都不让它作决定，则行动经受住所感诱因，且其价值与合规性相当。

~~~text
∀(I : 𝒰) (d : Deliberation(I)) . AdequateList(d) ⟶ (∀(censured : I → Prop) . (∀(i : I) . decides(d, i) ⟶ censured(i)) ⟶ Cleared(d, censured) ⟶ Withstands(d) ∧ (Worth(act(d)) ↔ conforms(act(d))))
~~~

**范围**　识别无遗漏且把关有效是独立保证。并未证明这样筛查就会做出某个合规行动。

## 星空和道德律同自身存在意识的联系

[AA V 161–162](<https://www.korpora.org/Kant/aa05/162.html>)

> meiner Persönlichkeit

星空从我所在的感性位置展开。道德律从我那不可见的自我即人格开始。康德说两者都直接同自身存在的意识联系起来。

### 0499

推论　[`theStarryHeavensAndPersonality`](../../PhilosophyLean/KantCritiques.lean#L7416)

若仰望星空从我在感性世界中的位置出发，意识到道德律又使我意识到理智的联系，那么在这两种意识里同时有我在感性世界中的位置和理智的联系。

~~~text
∀(seesStars, awareOfLaw, sensiblePosition, intelligibleConnection : Prop) . (seesStars ⟶ sensiblePosition) ⟶ (awareOfLaw ⟶ intelligibleConnection) ⟶ seesStars ⟶ awareOfLaw ⟶ sensiblePosition ∧ intelligibleConnection
~~~

**范围**　两处用同一个「我」来读。原文进一步称后一联系为普遍和必然的联系。

## 道德律所显示的使命

[AA V 162](<https://www.korpora.org/Kant/aa05/162.html>)

> Grenzen dieses Lebens

康德从道德律说到人格所显示的价值，又把所能据此说出的独立生活限制在从这条法则所定的使命可以推知的范围内。

### 0500

推论　[`theVocationDisclosedByTheLaw`](../../PhilosophyLean/KantCritiques.lean#L7425)

若由法则显示的使命超出这一生的限制，则法则所显示的使命不能只在此生的条件内理解。

~~~text
∀(vocationExtendsBeyondLife, confinedToThisLife, lawDisclosesVocation : Prop) . (vocationExtendsBeyondLife ⟶ ¬confinedToThisLife) ⟶ lawDisclosesVocation ⟶ vocationExtendsBeyondLife ⟶ lawDisclosesVocation ∧ ¬confinedToThisLife
~~~

**范围**　结论涉及使命的范围。

## 落石和投石索的运动

[AA V 163](<https://www.korpora.org/Kant/aa05/163.html>)

> die Bewegung einer Schleuder

康德回顾把落石和投石索的运动分解为要素及作用力、再作数学处理所得到的成果，随即建议在考察道德禀赋时也按方法行事。

### 0501

推论　[`analysisOfMotion`](../../PhilosophyLean/KantCritiques.lean#L7433)

若提到的运动都曾按其要素和作用力分解并经数学处理，则从其中一个运动可同时指出这两种做法。

~~~text
∀(X : 𝒰) (motionStudied, analyzedIntoForces, treatedMathematically : X ⟶ Prop) . (∀(x : X) . motionStudied(x) ⟶ analyzedIntoForces(x)) ⟶ (∀(x : X) . motionStudied(x) ⟶ treatedMathematically(x)) ⟶ (∃(x : X) . motionStudied(x)) ⟶ ∃(x : X) . analyzedIntoForces(x) ∧ treatedMathematically(x)
~~~

**范围**　范围只含结语所举的运动。

## 从现成的道德判断分解出基本概念

[AA V 163](<https://www.korpora.org/Kant/aa05/163.html>)

> in ihre Elementarbegriffe

结语接着说，身边就有理性作道德判断的实例。康德建议把这些实例分解为基本概念。

### 0502

推论　[`moralJudgmentsAvailableForAnalysis`](../../PhilosophyLean/KantCritiques.lean#L7443)

限于所举的判断。若手边这些实例是理性作的道德判断，可据以分析所用的基本概念，则既有这些实例就有可供分析的道德判断。

~~~text
∀(X : 𝒰) (exampleAtHand, moralJudgment, availableForAnalysis : X ⟶ Prop) . (∀(x : X) . exampleAtHand(x) ⟶ moralJudgment(x)) ⟶ (∀(x : X) . moralJudgment(x) ⟶ availableForAnalysis(x)) ⟶ (∃(x : X) . exampleAtHand(x)) ⟶ ∃(x : X) . moralJudgment(x) ∧ availableForAnalysis(x)
~~~

**范围**　这里说的是这种方法可以取用的材料。

## 仿效化学的分离方法

[AA V 163](<https://www.korpora.org/Kant/aa05/163.html>)

> Scheidung des Empirischen vom Rationalen

康德建议在通常的人的知性上反复试验，将判断中可能含有的经验成分从理性成分中分离出来。

### 0503

推论　[`separatingEmpiricalAndRationalElements`](../../PhilosophyLean/KantCritiques.lean#L7455)

若分离成功便能分别认识两者各自所能做的事，则在一次这样的成功分离中，可以同时指出经验成分和理性成分各自的作用。

~~~text
∀(X : 𝒰) (successfulSeparation, empiricalContributionKnown, rationalContributionKnown : X ⟶ Prop) . (∀(x : X) . successfulSeparation(x) ⟶ empiricalContributionKnown(x)) ⟶ (∀(x : X) . successfulSeparation(x) ⟶ rationalContributionKnown(x)) ⟶ (∃(x : X) . successfulSeparation(x)) ⟶ ∃(x : X) . empiricalContributionKnown(x) ∧ rationalContributionKnown(x)
~~~

**范围**　这里的成功是条件。康德说反复试验可以使人认识二者的作用。

## 避免生疏判断的错误和未经研究的许诺

[AA V 163](<https://www.korpora.org/Kant/aa05/163.html>)

> Genieschwüngen

把成分各自的作用辨明，康德期待可同时防止未经训练的判断出错，以及没有经过方法研究便许下诺言。

### 0504

推论　[`methodAndThePreventionOfError`](../../PhilosophyLean/KantCritiques.lean#L7467)

若辨明各成分可以预防生疏判断犯错，也可防止未经研究的许诺，那么同一辨析可以发挥这两种防范作用。

~~~text
∀(discerned, canPreventRawError, canPreventSpeculativePromises : Prop) . (discerned ⟶ canPreventRawError) ⟶ (discerned ⟶ canPreventSpeculativePromises) ⟶ discerned ⟶ canPreventRawError ∧ canPreventSpeculativePromises
~~~

**范围**　原文表达的是可望预防。

## 科学通向智慧学说

[AA V 163](<https://www.korpora.org/Kant/aa05/163.html>)

> zur Weisheitslehre

康德说，批判地寻求并按方法引入的科学通向智慧学说，后者给教师指明引导人走向智慧的准绳，哲学须保存这种科学。

### 0505

推论　[`philosophyAndTheDoctrineOfWisdom`](../../PhilosophyLean/KantCritiques.lean#L7476)

若这里所说的科学通向给教师以准绳的智慧学说，又由哲学保存，那么两项作用都涉及这门批判地寻求并依方法引入的科学。

~~~text
∀(X : 𝒰) (scienceAsDescribed, leadsToDoctrineGuidingTeachers, preservedByPhilosophy : X ⟶ Prop) . (∀(x : X) . scienceAsDescribed(x) ⟶ leadsToDoctrineGuidingTeachers(x)) ⟶ (∀(x : X) . scienceAsDescribed(x) ⟶ preservedByPhilosophy(x)) ⟶ ∀(x : X) . scienceAsDescribed(x) ⟶ leadsToDoctrineGuidingTeachers(x) ∧ preservedByPhilosophy(x)
~~~

**范围**　智慧学说的含义依本段对教师任务的说明。

## 回看低级欲求能力与法则

[§3 第 41、44–45 页，第 102、113、125、130 页，AA V 22–25、58–72](<https://www.korpora.org/Kant/aa05/022.html>)

> Die Lust

康德将预期的愉快规定欲求的情形归入低级欲求能力。即使愉快来自智性的活动，分类的根据也相同。下例把这个判别用回善的概念，检验以快感作先行条件的后果。

### 0506

例证　[`lowerSurvives`](../../PhilosophyLean/KantCritiques.lean#L8632)

有行为可以合规，以求福为动机且不具模型中的道德价值。

~~~text
∃(d : Deed) . ¬Worth(d) ∧ conforms(d) ∧ HappinessMotive(d)
~~~

**范围**　保留这种行为的存在，并没给欲求的对象定高低。此处按规定根据分类。

### 0507

推论　[`lawAsPleasure`](../../PhilosophyLean/KantCritiques.lean#L8638)

法则普遍有效时，若会使人愉快这项标准依赖可缺的欲求，就不能要求法则每一有效场合都伴随这种愉快。

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(pleases : A → I → Prop) . Material(pleases) ⟶ ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ pleases(a, i)))
~~~

**范围**　这里排除把经验的快乐条件立为普遍必要项。事后伴随的满意另见第 446 项。

## 在感性世界中的我与无条件的因果性

[AA V 104–105](<https://www.korpora.org/Kant/aa05/105.html>)

> ein Wesen (ich selber)

康德从无条件的因果性说到有这种能力的存在者，明写这个存在者就是隶属感性世界的我。

### 0508

推论　[`theAgentAndUnconditionedCausality`](../../PhilosophyLean/KantCritiques.lean#L8644)

若有这种无条件的因果性，其能力就是自由，而有此能力的我又属于感性世界，那么同一个我既有这种能力，又属于感性世界。

~~~text
∀(unconditionedCausality, freedom, belongsToSensibleWorld : Prop) . (unconditionedCausality ⟶ freedom) ⟶ unconditionedCausality ⟶ belongsToSensibleWorld ⟶ freedom ∧ belongsToSensibleWorld
~~~

**范围**　主词取原文括号中所说的我。

## 思辨理性接纳命题的条件

[AA V 120–121](<https://www.korpora.org/Kant/aa05/121.html>)

> praktischen Interesse der reinen Vernunft

命题出自纯粹理性的实践兴趣，思辨理性须将可接纳的命题同它自己掌握的认识联系起来。

### 0509

推论　[`speculativeReasonAndPracticalInterest`](../../PhilosophyLean/KantCritiques.lean#L8652)

若与纯粹理性的实践兴趣必然相联且与理论认识相容的命题须接受，接受后又须同思辨理性自己的认识联系起来，则这种命题应当纳入上述联系。

~~~text
∀(X : 𝒰) (necessarilyPractical, compatible, toBeAccepted, toBeConnected : X ⟶ Prop) . (∀(x : X) . necessarilyPractical(x) ⟶ compatible(x) ⟶ toBeAccepted(x)) ⟶ (∀(x : X) . toBeAccepted(x) ⟶ toBeConnected(x)) ⟶ ∀(x : X) . necessarilyPractical(x) ⟶ compatible(x) ⟶ toBeConnected(x)
~~~

**范围**　实践要求的来源依第 121 页说明。

## 实践选择对思辨范围的限制

[第 225–226、257、259、261–263 页，AA V 125–126、142–146](<https://www.korpora.org/Kant/aa05/143.html>)

> ein Vernunftbedürfniß

道德律要求尽力促成最高善。康德把实现它所需的条件联系到实践理性的需要。以下先给定思辨相容的情形，再假定实践上已经要求创始者的安排，检验这项要求对可接受的情形有何限制。

### 0510

推论　[`selection`](../../PhilosophyLean/KantCritiques.lean#L8665)

若实践既要求完整最高善又要求创始者安排，就有一个思辨相容而完满的情形符合后一要求。任何虽完满却不经此安排的思辨情形都不能进实践许可域。

~~~text
∀(W : 𝒰) (p : Project(W)) (o : Order(W)) . Need(p, Complete(o)) ⟶ Need(p, throughAuthor(o)) ⟶ (∃(w : W) . Fitting(p, o, w) ∧ throughAuthor(o, w)) ∧ (∀(w : W) . Fitting(p, o, w) ⟶ ¬throughAuthor(o, w) ⟶ ¬admissible(p, w))
~~~

**范围**　这是已把安排列为必要条件后的筛选效果。

## 实践理性信仰中的自愿赞同

[AA V 145–146](<https://www.korpora.org/Kant/aa05/146.html>)

> als freiwillige

康德把道德上的目的称为受到命令的目的。理性信仰有助于该目的，信仰本身又是自愿的。

### 0511

推论　[`voluntaryAssent`](../../PhilosophyLean/KantCritiques.lean#L8674)

若实践信仰有助于道德目的，又是自愿而不受命令的，则三项规定同属这里所说的信仰。

~~~text
∀(X : 𝒰) (practicalFaith, helpsMoralEnd, voluntary, commanded : X ⟶ Prop) . (∀(x : X) . practicalFaith(x) ⟶ helpsMoralEnd(x)) ⟶ (∀(x : X) . practicalFaith(x) ⟶ voluntary(x)) ⟶ (∀(x : X) . practicalFaith(x) ⟶ ¬commanded(x)) ⟶ ∀(x : X) . practicalFaith(x) ⟶ helpsMoralEnd(x) ∧ voluntary(x) ∧ ¬commanded(x)
~~~

**范围**　受到命令的道德目的在原文中特别加了括号。

## 从观察榜样到出于义务行动

[方法论第 283–286 页，AA V 158–160](<https://www.korpora.org/Kant/aa05/160.html>)

> Reinigkeit des Willens

观察榜样所作的判断容易成为一种练习，但由能分辨到自己照做，尤其到自己出于义务而做，中间需要考察意志的规定根据。

### 0512

推论　[`admiration`](../../PhilosophyLean/KantCritiques.lean#L8684)

若每个榜样行为都有道德价值，本人的行为都合规且所用动机逐项与榜样相同，则本人各次也都有道德价值。

~~~text
∀(S : 𝒰) (exemplar, act : S → Deed) . (∀(s : S) . Worth(exemplar(s))) ⟶ (∀(s : S) . conforms(act(s))) ⟶ (∀(s : S) . motive(act(s)) = motive(exemplar(s))) ⟶ (∀(s : S) . Worth(act(s)))
~~~

**范围**　动机相同明列为条件。

## 出于义务与行动的道德价值

[第三章，AA V 71，参方法论 AA V 151](<https://www.korpora.org/Kant/aa05/071.html>)

> Das Wesentliche alles sittlichen Werths

康德把行动道德价值的根据放在道德律直接规定意志这一点上。方法论要使客观实践的法则也成为主观实践的法则。

### 0513

推论　[`noVirtueFromHappiness`](../../PhilosophyLean/KantCritiques.lean#L883)

凡由求福动机规定的行动都不具此处定义的道德价值。

~~~text
∀(x : Deed) . HappinessMotive(x) ⟶ ¬Worth(x)
~~~

**范围**　两类根据穷尽且确有动机，排除质料与惟有形式才可互换。结论也没有说行动者感受不到快乐。

## 幸福这个共同名目下的实践规则

[AA V 36](<https://www.korpora.org/Kant/aa05/036.html>)

> einem gemeinsamen Titel

准则都可以归在幸福名下。各人认为什么属于自己的幸福，又会引出不同的实践规则。

### 0514

推论　[`rulesUnderTheHeadingOfHappiness`](../../PhilosophyLean/KantCritiques.lean#L2733)

若同样求幸福的人中有两位采取的实践规则不同，就没有一条规则恰是所有求幸福者各自采用的那一条。

~~~text
∀(Agent, Rule : 𝒰) (seeks : Agent ⟶ Prop) (rule : Agent ⟶ Rule) . (∃(x, y : Agent) . seeks(x) ∧ seeks(y) ∧ rule(x) ≠ rule(y)) ⟶ ¬(∃(r : Rule) . ∀(a : Agent) . seeks(a) ⟶ rule(a) = r)
~~~

**范围**　所比较的是各人采用的规则，规则的差异取自原段。

## 共同名目和六项质料根据

[§8 注二，第 62–71 页，AA V 35–41](<https://www.korpora.org/Kant/aa05/040.html>)

> Bestimmungsgründe

大家都用“幸福”这一名称，不保证每种场合都承认相同规则。表中归类也仍须逐项说明其规定根据为什么依赖经验。

### 0515

推论　[`namedMaterialGroundsCannotLegislate`](../../PhilosophyLean/KantCritiques.lean#L2822)

若表中每项的效力都满足对可缺欲求的依赖条件，则六项无一普遍有效。

~~~text
∀(A, I : 𝒰) (valid : NamedMaterialGround → A → I → Prop) . (∀(g : NamedMaterialGround) . Material(valid(g))) ⟶ (∀(g : NamedMaterialGround) . ¬Universal(valid(g)))
~~~

**范围**　逐项归入 Material 是输入。

## 受辱必报作为自己的准则

[AA V 19](<https://www.korpora.org/Kant/aa05/019.html>)

> keine Beleidigung ungerächt zu erdulden

康德只说采纳这条准则的主体本人就可以同时认识到，它若作为每一理性者意志的规则便不能自相一致。

### 0516

推论　[`revengeAsAPersonalMaxim`](../../PhilosophyLean/KantPracticalJudgment.lean#L32)

若认识到这条准则普遍化时的冲突就不把它看成实践法则，则给定一位采纳受辱必报又认识到这种冲突的主体，同一人就采纳这条准则而不承认它是法则。

~~~text
∀(X : 𝒰) (adoptsRevenge, recognizesConflict, regardsAsLaw : X ⟶ Prop) . (∀(x : X) . recognizesConflict(x) ⟶ ¬regardsAsLaw(x)) ⟶ (∃(x : X) . adoptsRevenge(x) ∧ recognizesConflict(x)) ⟶ ∃(x : X) . adoptsRevenge(x) ∧ ¬regardsAsLaw(x)
~~~

**范围**　以存在前提给出康德的假设情形。采纳和认识冲突同属此人。

**相关校读证明**　[KpV.theMaximOfRevenge](../companion/KpV.md#s7)
