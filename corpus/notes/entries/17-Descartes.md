# 笛卡尔　逐条核读

[著述与体系](../../systems/Descartes.md) · [总目](../README.md) · [数据](../readings/17-Descartes.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 分解困难与遍历各项

[《方法谈》第二部分，第二至四条规则，古赞编 1824 年卷一](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie>)

> parcelles

每个困难分到解决所需的程度，从易知处向复合者上升。遇到对象间没有自然先后的情形，笛卡尔也容许假定次序。末条要求列举周全、复查普遍，以便确信没有遗漏。

### DSC-001

推论　[`orderedReview`](../../chapters/Descartes.lean#L10) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-001)

把所列问题按自然数分级。假定对列表中的任一问题，只要表中比它等级低的问题都已解决，它也就解决了。那么任取一个等级，表中不高于这一级的问题便都已解决。

~~~text
∀ (Q : 𝒰) (part solved : Q ⟶ Prop) (rank : Q ⟶ ℕ), (∀ q, part q ⟶ (∀ r, part r ⟶ rank r < rank q ⟶ solved r) ⟶ solved q) ⟶ ∀ (n : ℕ), ∀ q, part q ⟶ rank q ≤ n ⟶ solved q
~~~

**范围**　最低级也得满足这项条件。自然数归纳用到解法可以从低级延至本级的假定，分解本身还没有提供它。

### DSC-002

推论　[`completeReview`](../../chapters/Descartes.lean#L25) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-002)

把所列问题按自然数分级。假定对列表中的任一问题，只要表中比它等级低的问题都已解决，它也就解决了。若所有必解问题都已列入，便可断定所有必解问题都已解决。

~~~text
∀ (Q : 𝒰) (part required solved : Q ⟶ Prop) (rank : Q ⟶ ℕ), (∀ q, required q ⟶ part q) ⟶ (∀ q, part q ⟶ (∀ r, part r ⟶ rank r < rank q ⟶ solved r) ⟶ solved q) ⟶ ∀ q, required q ⟶ solved q
~~~

**范围**　结论用的是列举确实无遗漏。检查者确信周全的心理状态没有进入条件。

## 赞同的限度

[《方法谈》第二部分，第一条规则，参《沉思》一，初版第 8 页](<https://fr.wikisource.org/wiki/Discours_de_la_m%C3%A9thode_%28%C3%A9d._Cousin%29/Deuxi%C3%A8me_partie>)

> la précipitation et la prévention

避开仓促和成见，判断中只纳入明白呈现、使我没有理由怀疑的内容。《沉思》将停止赞同的做法扩及尚不够确定的旧意见。

### DSC-003

推论　[`suspend`](../../chapters/Descartes.lean#L33) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-003)

若接受的判断都具明证，具明证者又都无可疑之处，那么有可疑之处者都不获接受。

~~~text
∀ (J : 𝒰) (accept evident doubt : J ⟶ Prop), (∀ j, accept j ⟶ evident j) ⟶ (∀ j, evident j ⟶ ¬ doubt j) ⟶ ∀ j, doubt j ⟶ ¬ accept j
~~~

**范围**　这里把规则当作确已遵循。结论只说接受与否。

## 对旧意见暂停判断

[《第一哲学沉思》一，布赫瑙 1913 年本方括号标初版第 8 页，下同](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> assensionem esse cohibendam

原文比较对可疑意见和对显然虚假的意见抑制赞同的用力程度。两者受到同样处置，仍需区分意见的真假和现有的理由。

### DSC-004

例证　[`suspensionCompatibleWithTruth`](../../chapters/Descartes.lean#L40) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-004)

可以有两项判断都真，只有具明证的判断才获接受，具明证的都无可疑之处。其中一项获接受，另一项虽真，却有疑点，未获接受。

~~~text
∃ accept evident doubt right : 𝔹 ⟶ Prop, (∀ j, accept j ⟶ evident j) ∧ (∀ j, evident j ⟶ ¬ doubt j) ∧ (∀ j, right j) ∧ (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧ right j
~~~

**范围**　这个取值保留了接受的实例，也容许可疑者为真。

## 梦中的表象与加法

[《沉思》一，第 10–12 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> vigiliam a somno

笛卡尔想起梦里也曾确信自己在炉旁。转到绘画取材和简单共通的成分后，二加三在梦与醒中似乎都得五。下文还会重新审查算术的确定性。

### DSC-005

推论　[`failedMark`](../../chapters/Descartes.lean#L53) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-005)

设醒时与非醒时各有一次所见完全相同。依所见而定的判别法就不能在所有场合准确指认清醒。

~~~text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶ (waking a) ⟶ (¬ waking b) ⟶ (¬ ∃ test : S ⟶ Prop, ∀ w, test (seen w) ↔ waking w)
~~~

**范围**　同一输入只能给出同一判断。把找不到可靠标志具体化为有一对相同记录，加强了原文的条件。

### DSC-006

推论　[`dreamAndArithmetic`](../../chapters/Descartes.lean#L61) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-006)

若一次清醒、一次并不清醒，两次所见完全相同，且每一场合的和都等于二加三，那么单凭所见无法处处判明是否清醒，这两次的和却都等于五。

~~~text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶ (waking a) ⟶ (¬ waking b) ⟶ ∀ (sum : W ⟶ ℕ), (∀ w, sum w = 2 + 3) ⟶ ((¬ ∃ test : S ⟶ Prop, ∀ w, test (seen w) ↔ waking w) ∧ sum a = 5 ∧ sum b = 5)
~~~

**范围**　算式在所有场合不变已专列为假定。论证停在引入全能造物主的疑虑之前。

## 每当我说出或想到我存在

[《沉思》二，第 18 页，参《哲学原理》一 §7、《方法谈》第四部分](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> ego sum, ego existo

即使有极强的欺骗者，要骗我也得有我。笛卡尔特意把这句话的必真系于我说出它或在心里想到它的每一次活动。

### DSC-007

推论　[`thinkingNow`](../../chapters/Descartes.lean#L71) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-007)

假定我不存在时任何思想活动都不可能是我的。只要此时有一项我的思想活动，此时我便存在。

~~~text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present : T ⟶ Prop), (∀ t, ¬ present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ ∀ (t : T), (∃ a, mine a t ∧ thought a t) ⟶ present t
~~~

**范围**　把活动归于我和活动属于思想都列入前件。由归属通向存在的条件也明列出来。

### DSC-008

推论　[`deceivedOrDoubting`](../../chapters/Descartes.lean#L77) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-008)

若我不存在时就不会有我的思想活动，而我受骗或怀疑时都至少有一项我的思想活动，则每当我受骗或怀疑，我都存在。

~~~text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present fooled doubt : T ⟶ Prop), (∀ t, ¬ present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, fooled t ⟶ ∃ a, mine a t ∧ thought a t) ⟶ (∀ t, doubt t ⟶ ∃ a, mine a t ∧ thought a t) ⟶ ∀ t, fooled t ∨ doubt t ⟶ present t
~~~

**范围**　两种活动任一即够。欺骗者实际存在与否不在推论所需的条件中。

### DSC-009

推论　[`attemptedDenial`](../../chapters/Descartes.lean#L86) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-009)

若我不存在时就不会有我的思想活动，而否认自己存在须有我的思想活动，就找不到我作此否认又不存在的时刻。

~~~text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present deniesSelf : T ⟶ Prop), (∀ t, ¬ present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, deniesSelf t ⟶ ∃ a, mine a t ∧ thought a t) ⟶ ¬ ∃ t, deniesSelf t ∧ ¬ present t
~~~

**范围**　冲突发生在作出否认的当时。《方法谈》第四部分说的是想把一切都看成假的那个我。

## 思维停止的假定

[《沉思》二，第 21 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> desinerem

从确知我存在转向存在多久，笛卡尔暂且容许停止思想时存在也随之停止的可能。

### DSC-010

反例　[`noPersistenceFromAct`](../../chapters/Descartes.lean#L94) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-010)

可以有两个时刻，在这两时都满足「只要我在思想，我就存在」。第一时刻我在思想，也存在，第二时刻我却不存在。

~~~text
∃ thought present : 𝔹 ⟶ Prop, (∀ t, thought t ⟶ present t) ∧ thought false ∧ present false ∧ ¬ present true
~~~

**范围**　两个值标记两次场合，先后由解释给定。延续到第二次还须添入跨时条件。

## 蜡的变状与看蜡的判断

[《沉思》二，第 26–30 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> odor expirat, color mutatur

蜡近火后气味消散、颜色改变，仍被判作同一块。可伸展变化的范围也超出想象逐一呈现的形状。再从判断蜡存在回看作判断的我，连误认也成为材料。

### DSC-011

推论　[`waxProfiles`](../../chapters/Descartes.lean#L103) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-011)

若加热前后为同一块蜡而感官样貌有别，又有可能出现却未曾想象的样貌，则同一物可呈现各异样貌，想象也未穷尽可能样貌。

~~~text
∀ (T X S : 𝒰) (piece : T ⟶ X) (profile : T ⟶ S) (cold hot : T), piece cold = piece hot ⟶ profile cold ≠ profile hot ⟶ ∀ (possible pictured : S ⟶ Prop), (∃ s, possible s ∧ ¬ pictured s) ⟶ (∃ x y, piece x = piece y ∧ profile x ≠ profile y) ∧ ¬ (∀ s, possible s ⟶ pictured s)
~~~

**范围**　两部分各有独立的实例前提。由心灵审察把握蜡的同一性，仍需原文对想象与领会的分析。

### DSC-012

推论　[`seemingAndBeing`](../../chapters/Descartes.lean#L112) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-012)

若每当我仿佛见到蜡就有一项我的思想活动，我不存在时又不会有我的思想活动，那么在我仿佛见到蜡而实际无蜡的时刻，我存在，蜡却不在。

~~~text
∀ (A T : 𝒰) (mine thought : A ⟶ T ⟶ Prop) (present seems wax : T ⟶ Prop), (∀ t, ¬ present t ⟶ ∀ a, thought a t ⟶ ¬ mine a t) ⟶ (∀ t, seems t ⟶ ∃ a, mine a t ∧ thought a t) ⟶ ∀ (t : T), (seems t) ⟶ (¬ wax t) ⟶ present t ∧ ¬ wax t
~~~

**范围**　无蜡是为检验误认而给的情形。作判断的活动足以支持关于我的结论。

## 感觉观念不随意志而来

[《沉思》三，第 38–39 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> a voluntate mea non pendeant

烤火时感到热不由意志决定。笛卡尔此时仍保留自身有一种尚不了解的能力、能产生这些观念的可能。

### DSC-013

反例　[`involuntaryWithin`](../../chapters/Descartes.lean#L121) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-013)

取两个可能的产生者，只有我产生这一观念，所有实际产生者都未有意为之。

~~~text
∃ makes wills : 𝔹 ⟶ Prop, (∃ x, makes x) ∧ (∀ x, makes x ⟶ ¬ wills x) ∧ ¬ ∃ x, makes x ∧ x ≠ false
~~~

**范围**　以 false 标记我。这个例子说明从不随意志到外因还缺一步，第六沉思再处理产生观念的能动能力。

## 观念所表象的实在性与它的根源

[《沉思》三，第 42–44、48 页，参《哲学原理》一 §§17–18](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> objectivam

追问观念的原因时，笛卡尔计入对象在观念中被表象的实在性，要求最初的原因以形式的或卓越的方式含有相应实在性。这里改用逐项列出的完善性表达这一要求。

### DSC-014

推论　[`beyondFinite`](../../chapters/Descartes.lean#L147) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-014)

若每个原始根源都实存并具有观念所表象的每项完善性，其中一项又为我所缺，则任一原始根源都与我有别。

~~~text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ p, m.represents p ∧ ¬ m.has m.ego p) ⟶ ∀ c, m.original c ⟶ c ≠ m.ego
~~~

**范围**　每一个这样的根源都异于我。另有存在前提，才能进而说确有一个。

### DSC-015

推论　[`onePerfectSource`](../../chapters/Descartes.lean#L155) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-015)

假定观念有原始根源，每个原始根源都实存并具备观念所表象的每一项完善性。若观念表象全部完善性，而我至少缺一项，就有一个实存且异于我的原始根源兼具全部完善性。

~~~text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p, m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ ∃ c, m.original c ∧ m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has c p
~~~

**范围**　全部指所取范围内的全部。逐项具足的条件把同一根源固定下来，未另刻画无限相对于有限的在先性。

## 多个部分原因与统一性的观念

[《沉思》三，第 55–56 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> plures forte causas partiales

在追溯我的存在时，笛卡尔还考虑从不同原因取得不同完善性的观念。他诉诸这些完善性不可分的统一，进而要求交代我从何获得统一性本身的观念。

### DSC-016

反例　[`splitPerfections`](../../chapters/Descartes.lean#L166) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-016)

两原因各具一项完善性可使每项都有归属而无一原因兼具。若统一性观念有来源，任一这类来源都给出每项相关观念，且给予者具有相应完善性，则有这类来源兼具全部。

~~~text
(∃ has : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p) ∧ (∀ (C P : 𝒰) (unity : C ⟶ Prop) (gives has : C ⟶ P ⟶ Prop), (∃ c, unity c) ⟶ (∀ c, unity c ⟶ ∀ p, gives c p) ⟶ (∀ c p, gives c p ⟶ has c p) ⟶ ∃ c, unity c ∧ ∀ p, has c p)
~~~

**范围**　后半把能给出统一性观念者也给出各项观念写作条件。正是这一步使同一来源能贯穿各项。

## 欺骗所含的缺陷

[《哲学原理》一 §§18、29–30，参《沉思》三第 58 页、四第 74 页](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> summe uerax

欺骗虽会显出机巧，愿意欺骗却含有缺陷。接下来笛卡尔把知真与辨伪的能力追溯到赋予这能力的上帝，由正常使用这种能力时出错会有什么后果来论证。

### DSC-017

推论　[`nonDeception`](../../chapters/Descartes.lean#L179) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-017)

假定观念有原始根源，每个原始根源都实存并具备观念所表象的每一项完善性。若观念表象全部完善性，我至少缺一项，凡欺骗者也都各缺某项完善性，那么就有一个实存、完备而不欺骗的存在者。

~~~text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p, m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has c p) ⟶ Veracious m
~~~

**范围**　结论取一位兼具全部所列完善性者。「我有所缺」用于前一步区分我和来源，这个结论已经略去两者有别。

### DSC-018

推论　[`clearRule`](../../chapters/Descartes.lean#L203) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-018)

若有实存、完备而不欺骗者，又若清楚分明的知觉一旦有误便使任何实存的完备者都成为欺骗者，则所有清楚分明的知觉都真。

~~~text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Veracious m) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶ m.deceives c) ⟶ Guarantee j
~~~

**范围**　把出错归于能力赋予者的条件推广到每个实存完备者，省去了谁赋予谁何种能力的关系。

## 意志越出领会的范围

[《沉思》四，第 70、74 页，另参三第 42–48、58 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> a judicio ferendo abstineam

对尚未充分领会的内容，肯定和否定都可能用错选择能力。纵使恰巧选中真实的一面，作判断的方式仍有问题。下列赞同包括肯定某事和认可其否定。

### DSC-019

推论　[`restraint`](../../chapters/Descartes.lean#L212) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-019)

若清楚且分明的都真，缺任一条件就停下赞同，则无虚假内容得到赞同。

~~~text
∀ (J : 𝒰) (j : Judgment J), (Guarantee j) ⟶ (∀ x, ¬ Illuminated j x ⟶ ¬ j.assent x) ⟶ ¬ ∃ x, j.assent x ∧ ¬ j.right x
~~~

**范围**　这里检验按这条规矩行事可否避错。愿意克制以及实际做到另有其事。

### DSC-020

推论　[`disciplinedAssent`](../../chapters/Descartes.lean#L218) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-020)

设观念有原始根源，每个原始根源都实存并具有观念所表象的每一项完善性。观念表象全部完善性，我至少缺一项，凡欺骗者也各缺某一项。再设清楚分明的知觉一旦出错，每个实存的完备者就都是欺骗者。若我只赞同清楚分明的内容，便不会赞同虚假的内容。

~~~text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p, m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has c p) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶ m.deceives c) ⟶ (∀ x, j.assent x ⟶ Illuminated j x) ⟶ ¬ ∃ x, j.assent x ∧ ¬ j.right x
~~~

**范围**　把第 17、18 条接到意志的运用上，依次用到根源存在、归责和限制赞同各项前提。

### DSC-021

例证　[`luckyAssent`](../../chapters/Descartes.lean#L231) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-021)

两项内容中有一项清楚分明。清楚分明的都真，获赞同的也都真，却仍有一项获赞同而未达清楚分明。

~~~text
∃ j : Judgment 𝔹, Guarantee j ∧ (∀ x, j.assent x ⟶ j.right x) ∧ (∃ x, Illuminated j x) ∧ ∃ x, j.assent x ∧ ¬ Illuminated j x
~~~

**范围**　给出恰巧判断正确的情形。选择能力运用得当与否还要看作判断时领会到了什么。

## 剧痛与对身体中所发生之事的判断

[《哲学原理》一 §§45–46](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> clarissima quidem in eo est ista perceptio doloris

痛可感得极清楚，受痛者又容易将其同关于疼痛部位的晦暗判断混在一起，以为肢体中有某物与感觉相似。

### DSC-022

推论　[`painWithoutDistinction`](../../chapters/Descartes.lean#L241) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-022)

设分明者必清楚且所含各项也都清楚。若清楚的痛觉混入不清楚的归因，则两项有别，混合的知觉欠分明。清楚未必分明，分明仍必清楚。

~~~text
∀ (J : 𝒰) (j : Judgment J) (contains : J ⟶ J ⟶ Prop), (∀ x, j.distinct x ⟶ j.clear x) ⟶ (∀ x y, j.distinct x ⟶ contains x y ⟶ j.clear y) ⟶ ∀ (pain attribution : J), j.clear pain ⟶ contains pain attribution ⟶ ¬ j.clear attribution ⟶ pain ≠ attribution ∧ ¬ j.distinct pain ∧ ¬ (∀ x, j.clear x ⟶ j.distinct x) ∧ (∀ x, j.distinct x ⟶ j.clear x)
~~~

**范围**　模型将混入判断后的整体也称为痛觉，以包含关系表混合。未混入判断的疼痛经验不受这一反例限定。

## 山谷相随和必然存在

[《沉思》五，第 80–82 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> montem cui desit vallis

想到山连着谷，山谷在世间是否实有仍可悬置。转到至上完备者，笛卡尔将必然存在本身列在完善性中，并说明这里是事物的必然性约束思想。

### DSC-023

反例　[`mountainAndValley`](../../chapters/Descartes.lean#L255) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-023)

两种情形都让山与谷同有同无。有山的情形确有一种，实际情形也有一种，实际情形里却没有山。

~~~text
∃ peak valley real : 𝔹 ⟶ Prop, (∀ w, peak w ↔ valley w) ∧ (∃ w, peak w) ∧ (∃ w, real w) ∧ ¬ ∃ w, real w ∧ peak w
~~~

**范围**　实际与否另行指定。检验的正是由两者在思想中不可分到实际有山的推移。

### DSC-024

推论　[`necessaryExistence`](../../chapters/Descartes.lean#L263) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-024)

若一切完善性都属于至上者的本性，必然存在是一项完善性，且凡以必然存在为本质属性的本性都有实例，则必然存在属于至上者的本性，这一本性也有实例。

~~~text
∀ (N P : 𝒰) (g : N) (e : P) (perfection : P ⟶ Prop) (essential : N ⟶ P ⟶ Prop) (there : N ⟶ Prop), (∀ p, perfection p ⟶ essential g p) ⟶ (perfection e) ⟶ (∀ n, essential n e ⟶ there n) ⟶ essential g e ∧ there g
~~~

**范围**　把由本质中含有必然存在而至实存的效力单列为前提。此处「必然」只命名一项性质。

### DSC-025

反例　[`withoutExistentialForce`](../../chapters/Descartes.lean#L270) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-025)

给两种本性，所列性质只有一项。第一种本性在本质上有全部所列性质，实际有实例的却只有第二种。

~~~text
∃ essential : 𝔹 ⟶ Unit ⟶ Prop, ∃ there : 𝔹 ⟶ Prop, (∀ p, essential true p) ∧ (∃ n, there n) ∧ ¬ there true
~~~

**范围**　去掉由那一项通向实存的条件，其余表述便与这种取值相容。例中未赋予该项独立的模态含义。

## 注意离开证明的理由之后

[《沉思》五，第 84–86 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> recorder me clare et distincte perspexisse

以三角形内角和为例，笛卡尔区分眼下留意证明、想起先前所作的判断，以及记得自己先前已经清楚分明地看出这一点。

### DSC-026

推论　[`rememberedProof`](../../chapters/Descartes.lean#L276) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-026)

假定有实存、完备而不欺骗的存在者，并且清楚分明的知觉一旦有误，每个实存的完备者便都是欺骗者。若凡忆及的内容当初确已清楚分明地把握，则凡忆及的都真。

~~~text
∀ (C P J : 𝒰) (m : Origin C P) (j : Judgment J), (Veracious m) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ ∀ x, Illuminated j x ⟶ ¬ j.right x ⟶ m.deceives c) ⟶ ∀ (recalls : J ⟶ Prop), (∀ x, recalls x ⟶ Illuminated j x) ⟶ ∀ x, recalls x ⟶ j.right x
~~~

**范围**　明确保证了本次回忆符合先前领会的情形。清楚与分明形容先前判断。

### DSC-027

反例　[`ungroundedRecall`](../../chapters/Descartes.lean#L285) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-027)

可以有两项判断，凡当初清楚分明地把握的都真，所忆的两项中却一项当初清楚分明，另一项为假。

~~~text
∃ j : Judgment 𝔹, ∃ recalls : 𝔹 ⟶ Prop, Guarantee j ∧ (∃ x, recalls x ∧ Illuminated j x) ∧ (∃ x, recalls x ∧ ¬ j.right x)
~~~

**范围**　这里回想仅指记得作过判断，未限定当时的依据。两条所得因回忆条件而异。

## 心与身可分置

[《沉思》六，第 97–98 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> potest saltem a Deo seorsim poni

领会作为思维之物的我时可撇开广延，领会广延之物时又可撇开思维。笛卡尔援引上帝能分别安置所清楚分明领会的东西，论证心身的实在区别。

### DSC-028

推论　[`separateSubstances`](../../chapters/Descartes.lean#L294) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-028)

若每当撇开一物仍能清楚分明地领会另一物，就有被领会者存在而被撇开者不在的可能情形，且心与身各能撇开对方而这样领会，那么心身相异，既可能有心无身，也可能有身无心。

~~~text
∀ (X W : 𝒰) (conceiveApart : X ⟶ X ⟶ Prop) (present : W ⟶ X ⟶ Prop) (mind body : X), (∀ x y, conceiveApart x y ⟶ ∃ w, present w x ∧ ¬ present w y) ⟶ (conceiveApart mind body) ⟶ (conceiveApart body mind) ⟶ mind ≠ body ∧ (∃ w, present w mind ∧ ¬ present w body) ∧ (∃ w, present w body ∧ ¬ present w mind)
~~~

**范围**　从可领会到可实现列作前提。单向分置已足以排除同一，反向另给出身体独存的可能。

## 感觉观念的能动来源

[《沉思》六，第 99–100 页，参三第 39、58 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> me non cooperante

接受感觉观念的被动能力要配以产生它们的能动能力。产生观念的能力不以任何理解活动为前提，观念无需我协作便会产生，甚至常常违背我的意愿。进一步在物体、上帝和更卓越的受造物之间作判断时，文中还用到相信观念来自物体的强烈倾向。

### DSC-029

推论　[`activeOther`](../../chapters/Descartes.lean#L306) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-029)

已知感觉观念有产生者。设若由我产生，就须以理解活动为前提或有我的参与。这里无需任何理解活动，我也未参与，故有产生者异于我。

~~~text
∀ (X : 𝒰) (ego : X) (makes : X ⟶ Prop) (requiresIntellection cooperate : Prop), (∃ x, makes x) ⟶ (makes ego ⟶ requiresIntellection ∨ cooperate) ⟶ (¬ requiresIntellection ∧ ¬ cooperate) ⟶ ∃ x, makes x ∧ x ≠ ego
~~~

**范围**　requiresIntellection 指产生观念须以理解活动为前提，cooperate 指我参与产生观念。对思者自己产生观念的条件加以限制，才排除了第三沉思还保留的未知能力。

### DSC-030

推论　[`actualBodies`](../../chapters/Descartes.lean#L317) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-030)

设无限观念有原始根源，每个原始根源都实存并具备观念所表象的每一项完善性。观念表象全部完善性，我至少缺一项，凡欺骗者也各缺某一项。另设感觉观念有产生者，每个产生者都实存。若由我产生，就须以理解活动为前提或有我的参与，而两者均不成立。再设我倾向于认定感觉观念来自物体，又没有纠正这一判断的能力。在这种情况下，若感觉观念有外在产生者却全无外在物体产生它，便会使每个实存的完备者都成为欺骗者。由此可得，有一个实存且异于我的物体产生感觉观念。

~~~text
∀ (C P : 𝒰) (m : Origin C P), (Adequate m) ⟶ (∃ c, m.original c) ⟶ (∀ p, m.represents p) ⟶ (∃ p, ¬ m.has m.ego p) ⟶ (∀ c, m.deceives c ⟶ ∃ p, ¬ m.has c p) ⟶ ∀ (makes bodily : C ⟶ Prop) (requiresIntellection cooperate inclined corrector : Prop), (∃ x, makes x) ⟶ (makes m.ego ⟶ requiresIntellection ∨ cooperate) ⟶ (¬ requiresIntellection ∧ ¬ cooperate) ⟶ (inclined) ⟶ (¬ corrector) ⟶ (∀ x, makes x ⟶ m.actual x) ⟶ (∀ c, m.actual c ⟶ (∀ p, m.has c p) ⟶ inclined ⟶ ¬ corrector ⟶ (∃ x, makes x ∧ x ≠ m.ego) ⟶ (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) ⟶ m.deceives c) ⟶ ∃ x, makes x ∧ m.actual x ∧ bodily x ∧ x ≠ m.ego
~~~

**范围**　产生感觉观念者和无限观念的最初根源在式中各有自己的条件。所得只及物体来源，个别颜色等究竟怎样存在仍待辨析。

## 受伤时的痛与痛处的误认

[《沉思》六，第 102、111、113–114 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> nervi a pede ad cerebrum

船员看得见船的损坏，身体受伤时我却亲自感到疼。沿足部神经到脑的通路，足部受损时产生的脑内运动也能由通路别处引起。两段分别用痛来谈结合和误判。

### DSC-031

推论　[`moreThanPilot`](../../chapters/Descartes.lean#L336) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-031)

若我与身体只有船员对船那样的关系，每次受伤就都不会痛。只要有一次受伤而痛，便能排除这种关系足以概括我与身体的联系。

~~~text
∀ (E : 𝒰) (injury pain : E ⟶ Prop) (pilotOnly : Prop), (pilotOnly ⟶ ∀ e, injury e ⟶ ¬ pain e) ⟶ (∃ e, injury e ∧ pain e) ⟶ ¬ pilotOnly
~~~

**范围**　取比喻中只会看出损伤这一点来推论。原文的饥渴和仿佛相混的结合还涉及积极描述。

### DSC-032

推论　[`misleadingPain`](../../chapters/Descartes.lean#L342) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-032)

若两次脑内运动相同，一次足部受伤，另一次没有受伤，感觉又由脑内运动决定，就无法仅凭感觉每次都判对足部是否受伤。

~~~text
∀ (W B S : 𝒰) (brain : W ⟶ B) (sensation : B ⟶ S) (foot : W ⟶ Prop) (a b : W), (brain a = brain b) ⟶ (foot a) ⟶ (¬ foot b) ⟶ (¬ ∃ test : S ⟶ Prop, ∀ w, test (sensation (brain w)) ↔ foot w)
~~~

**范围**　误导来自不同起因汇到同一脑内运动。这样的特例与通常感觉有益于身体保存可以并存。

## 把所见接到其余生活中

[《沉思》六，第 114–116 页，回看一第 10 页](<https://www.gutenberg.org/cache/epub/23306/pg23306-images.html>)

> cum tota reliqua vita connecto

文末回到梦。我分明留意到所见从何而来、何处何时来到眼前，又能把这些知觉与其余生活连续地接在一起，便确信是在醒时遇见的。接下来检验所见是否为真，笛卡尔还要求动用感官、记忆、知性而彼此没有冲突。

### DSC-033

推论　[`widerEvidence`](../../chapters/Descartes.lean#L349) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-033)

两次所见相同，甲与其余生活相连，乙非醒时。若非醒时都不能这样相连，则甲醒，甲乙只有甲具此联系，单凭所见仍无处处准确的醒时判据。

~~~text
∀ (W S : 𝒰) (seen : W ⟶ S) (waking joined : W ⟶ Prop) (a b : W), (seen a = seen b) ⟶ (joined a) ⟶ (¬ waking b) ⟶ (∀ w, ¬ waking w ⟶ ¬ joined w) ⟶ (waking a ∧ (¬ ∃ test : S ⟶ Prop, ∀ w, test (seen w) ↔ waking w) ∧ joined a ∧ ¬ joined b)
~~~

**范围**　这里取记忆的连续性作判别醒梦的条件。原文还述及何时、何地和来处。所见是否为真另有一层检验。

## 空间中的广延和占位者

[《哲学原理》二 §§10–11、16–17](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> Repugnare ut detur

空间也具有长宽深。哲学意义的真空要求其中全无任何物，日常说容器空了却还容许有感觉不到的东西。

### DSC-034

推论　[`noVacuum`](../../chapters/Descartes.lean#L359) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-034)

若每处空间都有广延，有广延处就有物体充满，则没有一处空间全无物体充满。

~~~text
∀ (R X : 𝒰) (space : R ⟶ Prop) (extended : R ⟶ Prop) (body : X ⟶ Prop) (fills : X ⟶ R ⟶ Prop), (∀ r, space r ⟶ extended r) ⟶ (∀ r, extended r ⟶ ∃ x, body x ∧ fills x r) ⟶ ¬ ∃ r, space r ∧ ¬ ∃ x, body x ∧ fills x r
~~~

**范围**　承受广延的物体须占据这一处写在第二项条件中，微细到觉察不出的物质也可占位。

## 抛出物离手之后

[《哲学原理》二 §§37–38](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> proiecta perseuerent aliquandiu in motu

第一条自然律说每物就其自身而言保持其状态。抛出物离手后仍继续运动，在空气等流体的阻碍下逐渐减慢。以下依次记录状态，用相邻两次之间有无外来作用表达限制。

### DSC-035

推论　[`inertia`](../../chapters/Descartes.lean#L368) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-035)

若每一步只要没有外来作用，下一次取样的状态就和本次相同，而从第零次起在第 n 次取样之前的每一步都没有外来作用，则第 n 次的状态等于初态。

~~~text
∀ (S : 𝒰) (state : ℕ ⟶ S) (impact : ℕ ⟶ Prop), (∀ t, ¬ impact t ⟶ state (t+1) = state t) ⟶ ∀ (n : ℕ), (∀ t, t < n ⟶ ¬ impact t) ⟶ state n = state 0
~~~

**范围**　自然数表示取样次序。所记的状态取哪些量、取样之间如何运动，均须随应用另定。

### DSC-036

推论　[`interruptedFlight`](../../chapters/Descartes.lean#L377) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-036)

若每一步只要没有外来作用，下一次取样的状态就和本次相同，而第 n 次取样的状态有别于初态，则第 n 次之前至少有一步受过外来作用。

~~~text
∀ (S : 𝒰) (state : ℕ ⟶ S) (impact : ℕ ⟶ Prop), (∀ t, ¬ impact t ⟶ state (t+1) = state t) ⟶ ∀ (n : ℕ), (state n ≠ state 0) ⟶ ∃ t, t < n ∧ impact t
~~~

**范围**　从末态追到有过作用，用到前条。哪种物体何时阻碍飞行，由此只能定出一个时间范围。

## 注意中断后可援用的前提

[《哲学原理》一 §§13、17–18、29，参《沉思》三第 34–35、52 页](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> non potest semper ad illas attendere

原文说注意不能始终停在推出结论的前提上。以下据此检验一种证明安排。选五项依据，包括原因的充足性、根源存在、观念表象全部完善性、我的有限和欺骗含有缺陷。规则准许直接取得有独立根据的一项，也准许在五项都有证明之后调用记忆。

### DSC-037

推论　[`independentInput`](../../chapters/Descartes.lean#L406) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-037)

对五项前提，有独立根据的可以直接采用，凭记忆采用一项则要求五项都已得到证明。无论哪些项有独立根据、哪些项能被忆起，一项能按这两条规则得到有限证明，当且仅当它有独立根据。

~~~text
∀ (free memory : Ground ⟶ Prop) (p : Ground), (Licensed free memory p ↔ free p)
~~~

**范围**　第二条规则要求先证明所有项，其中就包括现在要取的这一项。沿证明回溯，可在更短的证明中找到它的根据。

### DSC-038

例证　[`dividedAttention`](../../chapters/Descartes.lean#L422) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-038)

先只注意原因的充足性，再注意其余四项。每一项都有受到注意的时候，第二次也确有注意对象，却没有一次能凭当时的注意及第一阶段的记忆依规则取得五项。

~~~text
(∀ p, ∃ t, focus t p) ∧ (∃ p, focus true p) ∧ ¬ ∃ t, ∀ p, Licensed (focus t) (focus false) p
~~~

**范围**　两次如何分配注意是本例所选。逐一注意过与在一次证明中可同时援用，量词次序不同。

### DSC-039

推论　[`retentionThreshold`](../../chapters/Descartes.lean#L436) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-039)

先只注意原因的充足性，再注意其余四项。第二阶段可直接使用当下注意的项与先前注意又独立保留的项，记忆中仍有第一阶段所注意的项。五项都能依规则取得，当且仅当原因的充足性已被独立保留。

~~~text
∀ (kept : Ground ⟶ Prop), ((∀ p, Licensed (λ q ↦ focus true q ∨ (focus false q ∧ kept q)) (focus false) p) ↔ kept .adequacy)
~~~

**范围**　其余四项恰好都在眼前。换一种分配，需保留的内容会随之改变。

## 从可援用到结论可靠

[《哲学原理》一 §§13、17–18、29–30，参《沉思》五第 84–86 页](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> Archetypus

原型须实有其观念所列的完善性。将这一步放回注意与回忆的情形，须交代现在能援用哪些前提、这些前提在哪些仍待考虑的情形中为真。

### DSC-040

推论　[`groundedVeracity`](../../chapters/Descartes.lean#L451) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-040)

若关于原因充足、根源存在、观念表象全部完善性、我的有限和欺骗含有缺陷的五项前提都能依规则取得，且其中凡有独立根据的项在所考察的情形中都成立，就有实存、完备而不欺骗的存在者。

~~~text
∀ (C P : 𝒰) (m : Origin C P) (free memory : Ground ⟶ Prop), (∀ p, Licensed free memory p) ⟶ (∀ p, free p ⟶ Holds m p) ⟶ Veracious m
~~~

**范围**　先由第 37 条取出各项的独立根据，再靠第二个条件把它们用作真实前提。

### DSC-041

推论　[`laterWarrant`](../../chapters/Descartes.lean#L460) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-041)

设实际情形仍在考虑之列，五项前提都能依规则取得。在每个仍待考虑的情形中，凡有独立根据的前提都成立，清楚分明的知觉一旦出错，每个实存且具备全部完善性的存在者就都是欺骗者。再设在所有这些情形中，所忆的每项判断当初都确已清楚分明地把握。于是每项所忆判断在实际情形中都真，也没有一种仍待考虑的情形会使它为假。

~~~text
∀ (W C P J : 𝒰) (live : W ⟶ Prop) (actual : W), (live actual) ⟶ ∀ (m : W ⟶ Origin C P) (j : W ⟶ Judgment J) (free memory : Ground ⟶ Prop), (∀ p, Licensed free memory p) ⟶ (∀ w, live w ⟶ ∀ p, free p ⟶ Holds (m w) p) ⟶ (∀ w, live w ⟶ ∀ c, (m w).actual c ⟶ (∀ p, (m w).has c p) ⟶ ∀ x, Illuminated (j w) x ⟶ ¬ (j w).right x ⟶ (m w).deceives c) ⟶ ∀ (recalls : J ⟶ Prop), (∀ w, live w ⟶ ∀ x, recalls x ⟶ Illuminated (j w) x) ⟶ ∀ x, recalls x ⟶ (j actual).right x ∧ ¬ ∃ w, live w ∧ ¬ (j w).right x
~~~

**范围**　五项前提涉及原因充足、根源存在、观念表象全部完善性、我的有限和欺骗含有缺陷。固定所忆内容和前提的证明，逐个情形复用第 40、26 条。结论的范围随纳入考察的情形而定。

## 单独改变观念根源所具的完善性

[《哲学原理》一 §§13、17–18、29–30、43，参《沉思》三第 34–35、42–44、52 页](<https://la.wikisource.org/wiki/Principia_philosophiae>)

> sponte assentiamur

笛卡尔说清楚知觉时自会赞同。为检验这种确信在先前证明中的位置，以下固定两个存在者、一项被表象的完善性和一个原始根源，只变动根源是否有这项完善性。

### DSC-042

例证　[`causalVariation`](../../chapters/Descartes.lean#L488) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-042)

两种情形中都有原始根源，观念表象全部完善性，我有所缺，凡欺骗者也各有所缺。原因充足当且仅当根源具有所列的唯一一项完善性，有实存、完备而不欺骗的存在者也当且仅当根源具有这一项。

~~~text
∀ (b : 𝔹), ((∀ p, p ≠ Ground.adequacy ⟶ Holds (causalCase b) p) ∧ (Holds (causalCase b) .adequacy ↔ b = true) ∧ (Veracious (causalCase b) ↔ b = true))
~~~

**范围**　所取根源异于我，两者都实际存在，都不欺骗。我始终缺这一项完善性，因而不能另作结论所需的见证。

### DSC-043

推论　[`alternativesAfterInterruption`](../../chapters/Descartes.lean#L516) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-043)

先只注意原因的充足性，第二阶段改为注意其余四项，并可忆起第一阶段的内容。无论哪些项能独立保留，五项都能依规则取得，当且仅当在根源具备或缺少那项完善性的两种情形中，凡符合当下注意项和先前注意又独立保留之项的，都有实存、完备而不欺骗的存在者。

~~~text
∀ (kept : Ground ⟶ Prop), ((∀ p, Licensed (λ q ↦ focus true q ∨ (focus false q ∧ kept q)) (focus false) p) ↔ (∀ b, (∀ p, focus true p ∨ (focus false p ∧ kept p) ⟶ Holds (causalCase b) p) ⟶ Veracious (causalCase b)))
~~~

**范围**　反向靠的是缺少那项完善性的取值。它符合其余四项却使结论失败，故要排除它就须保留原因充足性。

### DSC-044

例证　[`convictionWithoutWarrant`](../../chapters/Descartes.lean#L538) · [分章原文与回译](../../../catalog/texts/Descartes.md#dsc-044)

可以在两种情形中都清楚分明地把握并赞同五项前提，每项判断为真恰在相应前提成立时。两处都满足同一条件，即清楚分明的判断一旦出错，每个实存的完备者就都是欺骗者。根源具有那项完善性时，有实存、完备而不欺骗的存在者，清楚分明的判断都真。根源缺少它时，没有这样的存在者，肯定原因充足的判断也为假。

~~~text
∃ j : 𝔹 ⟶ Judgment Ground, (∀ b p, Illuminated (j b) p ∧ (j b).assent p ∧ ((j b).right p ↔ Holds (causalCase b) p)) ∧ (∀ b c, (causalCase b).actual c ⟶ (∀ p, (causalCase b).has c p) ⟶ ∀ x, Illuminated (j b) x ⟶ ¬ (j b).right x ⟶ (causalCase b).deceives c) ∧ Veracious (causalCase true) ∧ Guarantee (j true) ∧ ¬ Veracious (causalCase false) ∧ ¬ (j false).right .adequacy
~~~

**范围**　第二种安排让清楚分明的赞同和判断出错同时出现。这里的赞同是实际发生的。归责的条件遍及实存完备者，恰因这个范围在此为空而成立。这是检查因果论证所用前提的设例。
