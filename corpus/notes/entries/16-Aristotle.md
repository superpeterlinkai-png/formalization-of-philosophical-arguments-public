# 亚里士多德　逐条核读

[著述与体系](../../systems/Aristotle.md) · [总目](../README.md) · [数据](../readings/16-Aristotle.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 说到一个主体与在一个主体中

[《范畴篇》2，1a20–1b9，参看 3，1b10–15](<https://aristotle.johnhboyer.com/Cat/book/1/#L1a-20>)

> ἐστι τῇ ψυχῇ

属种的名称可述说一个主体。某种个别的语法知识则在灵魂中，离开其所在的主体不能独存，也不是那主体的一部分。同一项知识可以在一条关系中牵涉灵魂，在另一条关系中牵涉语法。

### ARI-001

例证　[`fourPositions`](../../chapters/Aristotle.lean#L33) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-001)

在这个例子中，「人」述说这个人，自身不在任何主体中。个别的语法知识在灵魂中，不述说任何主体。知识述说语法，同时也在灵魂中。这个人既不述说任何主体，也不在任何主体中。

~~~text
(predicated Item.man Item.individual ∧ ¬ ∃ y, inheres Item.man y) ∧ (inheres Item.skill Item.soul ∧ ¬ ∃ y, predicated Item.skill y) ∧ (predicated Item.knowledge Item.grammar ∧ inheres Item.knowledge Item.soul) ∧ Primary predicated inheres Item.individual
~~~

**范围**　两关系都从待分类的项指向主体。六个示例项及表中只列这些关联是模型选取。

### ARI-004

推论　[`genusAndSubject`](../../chapters/Aristotle.lean#L58) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-004)

若述说关系可以相传，属述说种、种述说某第一实体，则属也述说这一实体，属和种都与它有别。

~~~text
∀ (X : 𝒰) (P I : X ⟶ X ⟶ Prop), (∀ a b c, P a b ⟶ P b c ⟶ P a c) ⟶ ∀ (g s x : X), (P g s) ⟶ (P s x) ⟶ (Primary P I x) ⟶ P g x ∧ g ≠ x ∧ s ≠ x
~~~

**范围**　前半依 1b10–15 的动物、人、这个人的例子。后半借第 5 章第一实体不再述说主体的限定。未把在主体中也按同法传递。

## 身体可以叫白的

[《范畴篇》5，2a11–2b6](<https://aristotle.johnhboyer.com/Cat/book/1/#L2a-19>)

> λευκὸν γὰρ σῶμα λέγεται

在述说主体时，名称与说明它是什么的界说随之适用。白在身体中，身体可得白的称呼，却不能接受白这种颜色的界说。再看动物述说个别人、颜色在个别身体中，可追出其他项对第一实体的依赖。

### ARI-002

推论　[`definitionBarrier`](../../chapters/Aristotle.lean#L43) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-002)

若一项述说某主体，它的界说就适用于该主体，若它在主体中，它的界说就不适用于该主体。设某项在一个主体中，又能以它的名称称呼该主体。那么它的名称适用，界说却不适用，它也就不述说这个主体，自身不算第一实体。

~~~text
∀ (X : 𝒰) (P I D name : X ⟶ X ⟶ Prop), (∀ a x, P a x ⟶ D a x) ⟶ (∀ a x, I a x ⟶ ¬ D a x) ⟶ ∀ (a x : X), (I a x) ⟶ (name a x) ⟶ name a x ∧ ¬ D a x ∧ ¬ P a x ∧ ¬ Primary P I a
~~~

**范围**　此处名称能用于主体另作前提。原文只许可有些在主体中的项转用名称。

### ARI-003

推论　[`dependence`](../../chapters/Aristotle.lean#L50) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-003)

若每个存在着的非第一实体项都述说某个已存在的第一实体，或在这样的第一实体中，那么一旦没有第一实体，便没有任何项存在。

~~~text
∀ (X : 𝒰) (P I : X ⟶ X ⟶ Prop) (E : X ⟶ Prop), (∀ a, E a ⟶ ¬ Primary P I a ⟶ ∃ x, E x ∧ Primary P I x ∧ (P a x ∨ I a x)) ⟶ (¬ ∃ x, E x ∧ Primary P I x) ⟶ ¬ ∃ x, E x
~~~

**范围**　从动物、颜色等例推广到全部其他项这一步作为前提保留。

## 普遍者的共同性与一物所特有的实体

[《形而上学》Ζ.13，1038b8–16](<https://aristotle.johnhboyer.com/Meta/book/7/#L1038b-8>)

> τὸ δὲ καθόλου κοινόν

亚里士多德在考察普遍者能否是一物的实体时，提出一物的实体为它所特有。普遍者按本性却能属于多个。实际见于两者，是检验这种冲突的一种充分情形。

### ARI-005

推论　[`commonAndPeculiar`](../../chapters/Aristotle.lean#L67) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-005)

假定凡是一物的实体，只能属于这一物。若某项同时属于两个不同的承担者，它就不能是任何一物的实体。

~~~text
∀ (X : 𝒰) (B S : X ⟶ X ⟶ Prop), (∀ u x, S u x ⟶ ∀ y, B u y ⟶ y = x) ⟶ ∀ (u a b : X), (B u a) ⟶ (B u b) ⟶ (a ≠ b) ⟶ ¬ ∃ x, S u x
~~~

**范围**　这里确有两个承担者。按本性能属于多个，未必在所取范围中已有两个实例。所用「是一物的实体」也有别于《范畴篇》列第二实体的用法。

## 以快乐与善检验换位

[《分析前篇》I.2，25a5–26](<https://aristotle.johnhboyer.com/APr/book/1/#L25a-5>)

> εἰ πᾶσα ἡδονὴ ἀγαθόν

调换一句前提的主项与谓项，先查原来的量和肯否能保留到哪一步。原文以快乐与善演示，再用人与动物阻止特称否定的逆推。以下以 S 作主项、P 作谓项，把全称句读成逐项条件。

### ARI-006

推论　[`convertE`](../../chapters/Aristotle.lean#L79) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-006)

没有 S 是 P，就没有 P 是 S。

~~~text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Apart S P) ⟶ Apart P S
~~~

**范围**　任一反例也会违反原句。两端都不须另外提供实例。

### ARI-007

推论　[`convertI`](../../chapters/Aristotle.lean#L82) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-007)

若有 S 是 P，便有 P 是 S。

~~~text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Meet S P) ⟶ Meet P S
~~~

**范围**　同一项兼具两谓词，程序直接调换它们的次序，缩短了原文的间接证明。

### ARI-008

推论　[`convertA`](../../chapters/Aristotle.lean#L86) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-008)

若所有 S 都是 P，且确有 S，就有 P 是 S。

~~~text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Each S P) ⟶ (∃ x, S x) ⟶ Meet P S
~~~

**范围**　在本模型中第一句容许 S 为空。存在前提给出了能以快乐为例取得的那一项。

### ARI-009

反例　[`noOConversion`](../../chapters/Aristotle.lean#L91) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-009)

可以只取两个对象，其中确实有人，也有动物不是人，却没有人不是动物。

~~~text
∃ S P : 𝔹 ⟶ Prop, (∃ x, P x) ∧ Miss S P ∧ ¬ Miss P S
~~~

**范围**　二项例中两项都是动物，只有一项是人。即使人确有实例，特称否定也不能一概换位。

## 第一格里中项的两次出现

[《分析前篇》I.4，25b32–26a2、26a23–28](<https://aristotle.johnhboyer.com/APr/book/1/#L25b-32>)

> τὸ Β κατὰ παντὸς τοῦ Γ

取原书的 Α、Β、Γ 依次作大项 P、中项 M、小项 S。M 在大前提中受 P 述说或排除，又在小前提中述说 S。是否已取到一个 S，影响能推出什么量的结论。各式的拉丁名是后来的记法。

### ARI-010

推论　[`barbara`](../../chapters/Aristotle.lean#L98) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-010)

凡 M 皆 P，凡 S 皆 M，所以凡 S 皆 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Each S M) ⟶ Each S P
~~~

**范围**　取任意 S 逐步交给两前提。全称结论本身不保证 S 有实例。

### ARI-011

推论　[`celarent`](../../chapters/Aristotle.lean#L101) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-011)

没有 M 是 P，凡 S 皆 M，所以没有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Each S M) ⟶ Apart S P
~~~

**范围**　大前提要排除整个 M 类与 P 相交。只知道某个 M 非 P 则可能落不到 S 上。

### ARI-012

推论　[`darii`](../../chapters/Aristotle.lean#L104) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-012)

凡 M 皆 P，有 S 是 M，所以有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Meet S M) ⟶ Meet S P
~~~

**范围**　小前提给出兼属 S 与 M 的一项，大前提只需用于这一项。

### ARI-013

推论　[`ferio`](../../chapters/Aristotle.lean#L109) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-013)

没有 M 是 P，有 S 是 M，所以有 S 不是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Meet S M) ⟶ Miss S P
~~~

**范围**　取到的 S 由 M 排除在 P 外，其余 S 不必同样被排除。

## 第二格以同一个中项述说两端

[《分析前篇》I.5，27a5–20、27a32–27b3](<https://aristotle.johnhboyer.com/APr/book/1/#L27a-5>)

> ἐπεὶ οὖν ἀντιστρέφει τὸ στερητικόν

原书的 Μ 同作 Ν 和 Ξ 的谓项。依次记两端为 P、S。全称否定可换位，因而能把若干式子送回第一格。碰到不能换位的否定句时，原文还用归谬。

### ARI-014

推论　[`cesare`](../../chapters/Aristotle.lean#L114) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-014)

没有 P 是 M，凡 S 皆 M，所以没有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart P M) ⟶ (Each S M) ⟶ Apart S P
~~~

**范围**　先把大前提换成没有 M 是 P，再用第一格的全称否定式。

### ARI-015

推论　[`camestres`](../../chapters/Aristotle.lean#L117) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-015)

凡 P 皆 M，没有 S 是 M，所以没有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each P M) ⟶ (Apart S M) ⟶ Apart S P
~~~

**范围**　先换位小前提，得没有 M 是 S，再推出没有 P 是 S，最后换位。全称肯定句始终保持原向。

### ARI-018

反例　[`middleTooWide`](../../chapters/Aristotle.lean#L141) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-018)

在一个只有三项的例子里，既有人，也有数，还有不是人的动物。人、动物和数都属实体，凡人皆动物，却没有数是动物。

~~~text
∃ S M P Q : Instance ⟶ Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧ Miss P S ∧ Each S M ∧ Each P M ∧ Each Q M ∧ Each S P ∧ Apart Q P
~~~

**范围**　依原文换末项便改变两端关系。模型另取非人的动物，保证人的范围真小于动物。

### ARI-016

推论　[`festino`](../../chapters/Aristotle.lean#L120) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-016)

没有 P 是 M，有 S 是 M，所以有 S 不是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart P M) ⟶ (Meet S M) ⟶ Miss S P
~~~

**范围**　把大前提换位后，能以小前提所给的一项走第一格。

### ARI-017

推论　[`baroco`](../../chapters/Aristotle.lean#L124) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-017)

凡 P 皆 M，有 S 不是 M，所以有 S 不是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each P M) ⟶ (Miss S M) ⟶ Miss S P
~~~

**范围**　程序照归谬，假定没有这样的例外，得到凡 S 皆 P，再推出凡 S 皆 M，与小前提冲突。若直接取例外也可证明。

## 第三格的共同主项与取例

[《分析前篇》I.6，28a17–30](<https://aristotle.johnhboyer.com/APr/book/1/#L28a-17>)

> ἂν ληφθῇ τι τῶν Σ

Π、Ρ 都述说 Σ 时，结论要在 Ρ 里找实例。取 Π 为 P、Ρ 为 S、Σ 为中项 M。原文既用换位，又指出可从 Σ 取出一项 Ν。程序把取到一项的条件显写出来。

### ARI-019

推论　[`darapti`](../../chapters/Aristotle.lean#L153) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-019)

若凡 M 皆 P 且凡 M 皆 S，并有 M，就有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Each M S) ⟶ (∃ x, M x) ⟶ Meet S P
~~~

**范围**　程序先把第二个全称肯定限量换位到有 S 是 M，再走第一格。这次换位用了存在前提。

### ARI-020

推论　[`felapton`](../../chapters/Aristotle.lean#L156) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-020)

若没有 M 是 P，凡 M 皆 S，并有 M，就有 S 不是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Each M S) ⟶ (∃ x, M x) ⟶ Miss S P
~~~

**范围**　须取得落在 M 里的 S。只保证有某个 S 无法确定它在 P 外。

### ARI-021

反例　[`emptyMiddle`](../../chapters/Aristotle.lean#L159) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-021)

可以只取两项，一项只属 S，另一项只属 P，M 为空。这时凡 M 皆 S、凡 M 皆 P 都真，却没有 S 是 P。

~~~text
∃ S M P : 𝔹 ⟶ Prop, (∃ x, S x) ∧ (∃ x, P x) ∧ Each M S ∧ Each M P ∧ ¬ Meet S P ∧ ¬ ∃ x, M x
~~~

**范围**　允许空词项是现代谓词模型的约定。此例专查第 19 项明列的存在前提。

## 第三格中一个前提已经给出实例

[《分析前篇》I.6，28b5–21、28b31–35](<https://aristotle.johnhboyer.com/APr/book/1/#L28b-5>)

> παντὶ τῷ Σ τὸ δὲ Π τινί

两个前提都从中项说起，其中一句只说中项里的某些。特称肯定可以换位。特称否定给出的则是一个例外，可直接追踪该项另有什么谓词。

### ARI-022

推论　[`disamis`](../../chapters/Aristotle.lean#L169) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-022)

有 M 是 P，凡 M 皆 S，所以有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Meet M P) ⟶ (Each M S) ⟶ Meet S P
~~~

**范围**　先得有 P 是 M，用第一格得有 P 是 S，最后再换位回到所需次序。

### ARI-023

推论　[`datisi`](../../chapters/Aristotle.lean#L172) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-023)

凡 M 皆 P，有 M 是 S，所以有 S 是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Each M P) ⟶ (Meet M S) ⟶ Meet S P
~~~

**范围**　只换位特称小前提，取到有 S 是 M 即可，不必断定所有 S 都是 M。

### ARI-024

推论　[`bocardo`](../../chapters/Aristotle.lean#L175) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-024)

有 M 不是 P，凡 M 皆 S，所以有 S 不是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Miss M P) ⟶ (Each M S) ⟶ Miss S P
~~~

**范围**　程序采用原文另列的直接取例法，取那个被 P 排除的 M，保留它的否定条件。

### ARI-025

推论　[`ferison`](../../chapters/Aristotle.lean#L180) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-025)

没有 M 是 P，有 M 是 S，所以有 S 不是 P。

~~~text
∀ (X : 𝒰) (S M P : X ⟶ Prop), (Apart M P) ⟶ (Meet M S) ⟶ Miss S P
~~~

**范围**　只需换位小前提。有 S 不是 P 是结论，不能再照特称肯定的办法倒转。

## 由行星不闪烁推知它们近

[《分析后篇》I.13，78a22–78b4](<https://aristotle.johnhboyer.com/APo/book/1/#L78a-30>)

> ἐγγὺς οἱ πλάνητες διὰ τοῦ μὴ στίλβειν

先把不闪烁放在中项，借感知或归纳所给的前提，得出行星近。若近和不闪烁可换位，把近放在中项，又能推出行星不闪烁。原文把近指为不闪烁的原因，借此说明后一论证何以给出所以然。

### ARI-026

推论　[`syllogism`](../../chapters/Aristotle.lean#L199) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-026)

若所有行星都有中项 m，凡有 m 的又有 a，就能断定所有行星有 a。

~~~text
∀ (X : 𝒰) (s : Scene X) (m a : SkyTerm), (Via s m a) ⟶ Each s.planet (s.holds a)
~~~

**范围**　取不闪烁为 m、近为 a 即第一种推法。两前提的经验来源另在原文交代。

### ARI-027

推论　[`exchange`](../../chapters/Aristotle.lean#L204) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-027)

若近与不闪烁在整个论域同外延，则由行星都不闪烁能推出行星都近，反过来也能推。

~~~text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady) ⟶ Each s.planet (s.holds SkyTerm.near)) ∧ (Each s.planet (s.holds SkyTerm.near) ⟶ Each s.planet (s.holds SkyTerm.steady))
~~~

**范围**　同外延按全部候选天体检验，只在已知行星上相合还不够作这里的一般大前提。

### ARI-028

反例　[`oneWayOnly`](../../chapters/Aristotle.lean#L211) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-028)

在只有两个对象的情形中，可以有行星，所有行星都不闪烁，凡不闪烁者都近，所有行星也都近。若改用近作中项来推不闪烁，两条前提却不能同时成立。

~~~text
∃ s : Scene 𝔹, (∃ x, s.planet x) ∧ Via s SkyTerm.steady SkyTerm.near ∧ Each s.planet (s.holds SkyTerm.near) ∧ ¬ Via s SkyTerm.near SkyTerm.steady
~~~

**范围**　另有近而闪烁的一项便足以破坏逆向大前提。

### ARI-029

例证　[`oppositeReadings`](../../chapters/Aristotle.lean#L236) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-029)

设近与不闪烁同外延，且行星都不闪烁。若解释项的外延须包含在被解释项的外延中，解释又不能倒转，那么有三种可行的安排。可以只用近解释不闪烁，可以只用不闪烁解释近，也可以两项之间没有任何解释关系。

~~~text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady)) ⟶ ∃ r t u : Reason, Fits s r ∧ Fits s t ∧ Fits s u ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near ∧ Why s t SkyTerm.steady SkyTerm.near ∧ ¬ Why s t SkyTerm.near SkyTerm.steady ∧ (∀ m a, ¬ u m a)
~~~

**范围**　前两者各自排除逆向，第三种连解释的存在也不要求。亚里士多德本人明取近为因。

### ARI-030

推论　[`priorityTest`](../../chapters/Aristotle.lean#L266) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-030)

设近与不闪烁同外延，行星都不闪烁。若解释关系要求解释项的外延包含在被解释项的外延中，且不许逆向解释，又规定近解释不闪烁，那么由不闪烁可以推知行星都近，近能解释行星何以不闪烁，不闪烁却不能解释行星何以近。

~~~text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady)) ⟶ ∀ (r : Reason), (Fits s r) ⟶ (r SkyTerm.near SkyTerm.steady) ⟶ Via s SkyTerm.steady SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near
~~~

**范围**　因的方向取自 78a36–39 的判断。两个三段论的有效性只提供可推性。

## 月食的界说和解释的方向

[《分析后篇》II.16，98b16–24，参看 I.13，78a30–78b4](<https://aristotle.johnhboyer.com/APo/book/2/#L98b-16>)

> λόγῳ τῷ τοῦ ἐκλείπειν

地球居间遮挡进入月食的界说。即使已知月食可以反推有遮挡，原文仍凭界说指出应由哪一项使另一项得到理解。回到行星例，可以查明只记录两词的外延还缺什么。

### ARI-031

推论　[`noExtensionalReason`](../../chapters/Aristotle.lean#L275) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-031)

设近与不闪烁同外延。若解释项的外延总包含在被解释项的外延中，解释不能倒转，且近解释不闪烁，就没有只看两项外延便能对所有词项判定解释关系的准则。

~~~text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ ∀ (r : Reason), (Fits s r) ⟶ (r SkyTerm.near SkyTerm.steady) ⟶ (¬ ∃ d : (X ⟶ Prop) ⟶ (X ⟶ Prop) ⟶ Prop, ∀ m a, r m a ↔ d (s.holds m) (s.holds a))
~~~

**范围**　调换两端仍输入同一对外延，却须给出不同答复。月食给出分析线索，证明仍在行星模型中。

## 循环证明中的先后

[《分析后篇》I.3，72b18–34，对读 I.2，71b29–72a5](<https://aristotle.johnhboyer.com/APo/book/1/#L72b-18>)

> ἅμα πρότερα καὶ ὕστερα

循环证明会使同一事物对同一事物既在先又在后。原文马上限定先后的说法，还须分清对我们较先和无条件地较先。

### ARI-032

推论　[`priorityInOneOrder`](../../chapters/Aristotle.lean#L287) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-032)

在一个反自反、传递的先后关系中，若 x 先于 y，就不可能 y 又先于 x。

~~~text
∀ (X : 𝒰) (earlier : X ⟶ X ⟶ Prop) (x y : X), (∀ a, ¬ earlier a a) ⟶ (∀ a b c, earlier a b ⟶ earlier b c ⟶ earlier a c) ⟶ (earlier x y) ⟶ ¬ earlier y x
~~~

**范围**　两个方向必须在同一种次序中才接成自先。换一重意义谈先后不能直接套用。

## 去掉铜制和等腰的限定

[《分析后篇》I.4，73b25–74a3，I.5，74a25–74b3](<https://aristotle.johnhboyer.com/APo/book/1/#L74a-35>)

> τῷ ἰσοσκελεῖ χαλκῷ τριγώνῳ

铜制等腰三角形内角和为两直角。去掉铜制，再去掉等腰，命题仍成立。若再放宽到一般图形，便有不成立的情形。原文还问，逐种证明三角形各有这一性质，是否已就三角形自身证明了它。

### ARI-043

推论　[`removeQualifications`](../../chapters/Aristotle.lean#L430) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-043)

设凡铜制等腰三角形都是等腰三角形，凡等腰三角形都是三角形，凡三角形都是图形。若所有三角形都有待证性质而有些图形没有，则所有铜制等腰三角形都有这一性质。这一判断可以先去掉铜制、再去掉等腰的限定，推广到三角形便不能再推广到全部图形。

~~~text
∀ (X : 𝒰) (B I T F P : X ⟶ Prop), (Each B I) ⟶ (Each I T) ⟶ (Each T F) ⟶ (Each T P) ⟶ (Miss F P) ⟶ Each B P ∧ ¬ LimitAt B I P ∧ ¬ LimitAt I T P ∧ LimitAt T F P
~~~

**范围**　内角和的事实和反例都作前提。程序沿指定的链检验推广范围，没有证明几何定理。

### ARI-044

推论　[`eachBySpecies`](../../chapters/Aristotle.lean#L445) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-044)

若每个三角形都在所列某一种内，而且对每一种都能找到一个中项，凡属该种者都具有它，凡具有它的又都有待证性质，则所有三角形都有该性质。

~~~text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃ k, S k x) ⟶ (BySpecies S M P) ⟶ Each T P
~~~

**范围**　中项可逐种改换，所得全称性先是实例无遗漏。

### ARI-045

概念与条件　[`oneMiddleBySpecies`](../../chapters/Aristotle.lean#L455) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-045)

若各个种都在三角形内，合起来又覆盖它，那么有一个适用于全部三角形且足以给出结论的中项，当且仅当有同一个这样的中项可用于每一种。

~~~text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃ k, S k x) ⟶ (∀ k, Each (S k) T) ⟶ ((∃ j, Each T (M j) ∧ Each (M j) P) ↔ (∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P))
~~~

**范围**　共同中项的存在量词在种的全称量词外。若让前者移到全称量词内，每一种就可分别选用不同中项。

### ARI-046

反例　[`separateMiddles`](../../chapters/Aristotle.lean#L475) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-046)

可以在六个对象中划出三个各有实例的种，三者合起来正好是所论整体。每一种都能从三个候选中找到覆盖全种并蕴含待证性质的中项。所论整体的成员都有这一性质，论域内另有对象没有它，而三个候选中无一能为整体作此证明。

~~~text
∃ (S M : Species ⟶ Species × 𝔹 ⟶ Prop) (T P : Species × 𝔹 ⟶ Prop), (∀ k, ∃ x, S k x) ∧ (∀ x, T x ↔ ∃ k, S k x) ∧ BySpecies S M P ∧ Each T P ∧ (∃ x, ¬ P x) ∧ ¬ ∃ j, Each T (M j) ∧ Each (M j) P
~~~

**范围**　程序为每个候选各漏去一种。扩充候选范围可能改变结果。种的名称只作标号。

## 落叶与能覆盖全部对象的中项

[《分析后篇》II.17，99a16–29，对读 II.16，98b32–38](<https://aristotle.johnhboyer.com/APo/book/2/#L99a-16>)

> ὅτι ὀπὸς πήγνυται

为葡萄藤、无花果树等寻找共同的落叶之因，亚里士多德提到汁液凝结或类似情形。检查共同原因的覆盖范围时，还须把同有待证性质的对象全算在内。

### ARI-047

推论　[`commensurateMiddle`](../../chapters/Aristotle.lean#L506) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-047)

若各个真子类合起来正是 T，一切有 P 者都在 T，且同一个中项覆盖各子类又足以给出 P，则这个中项、T、P 三者同外延，且分别超出每一子类。

~~~text
∀ (X K J : 𝒰) (S : K ⟶ X ⟶ Prop) (M : J ⟶ X ⟶ Prop) (T P : X ⟶ Prop), (∀ x, T x ⟶ ∃ k, S k x) ⟶ (∀ k, Each (S k) T) ⟶ (∀ k, Miss T (S k)) ⟶ (Each P T) ⟶ (∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P) ⟶ (∃ j, (∀ x, T x ↔ M j x) ∧ (∀ x, M j x ↔ P x) ∧ (∀ k, Miss (M j) (S k) ∧ Miss P (S k)))
~~~

**范围**　从 P 回到 T 的包含是前提。同外延没有决定哪一项能写入另一项的因果界说。

## 中项消失时结论还在

[《分析后篇》I.6，74b5–39，对读 I.2、I.13 及 II.2，90a5–11](<https://aristotle.johnhboyer.com/APo/book/1/#L74b-26>)

> φθαρείη δ’ ἂν τὸ μέσον

讨论证明的必然性时，原文设想中项已消失，结论和对论证的记忆仍保存。以下借 I.13 的行星词项，在给定的一组场合中追踪两前提，查明中项是否始终可用。

### ARI-048

推论　[`stableConclusion`](../../chapters/Aristotle.lean#L525) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-048)

固定中项 m 和大项 a。若在每一种场合，所有行星都有 m，凡有 m 的都有 a，那么在每一种场合，所有行星都有 a。

~~~text
∀ (X W : 𝒰) (s : W ⟶ Scene X) (m a : SkyTerm), (StableVia s m a) ⟶ ∀ w, Each (s w).planet ((s w).holds a)
~~~

**范围**　必然性取成遍历所选场合。此条未给因的次序。

### ARI-049

反例　[`contingentMiddle`](../../chapters/Aristotle.lean#L532) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-049)

取两个对象，可有两种场合，每种场合都有行星，也都有不闪烁者，凡不闪烁者都近，所有行星也都近。在指定场合，所有行星都不闪烁，另一场合却有行星闪烁。

~~~text
∃ s : 𝔹 ⟶ Scene 𝔹, (∀ w, ∃ x, (s w).planet x) ∧ (∀ w, ∃ x, (s w).holds SkyTerm.steady x) ∧ (∀ w, Each ((s w).holds SkyTerm.steady) ((s w).holds SkyTerm.near)) ∧ (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧ Via (s true) SkyTerm.steady SkyTerm.near ∧ ¬ StableVia s SkyTerm.steady SkyTerm.near
~~~

**范围**　行星不换，不闪烁却换到另一项上。大前提和结论都保留，小前提失效。

### ARI-050

推论　[`stablePriority`](../../chapters/Aristotle.lean#L555) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-050)

若每一场合近与不闪烁都同外延，所有行星也都不闪烁，那么以不闪烁推近、以近推不闪烁的两组前提处处成立，所有行星也处处都近。在指定场合，若解释项的外延总包含在被解释项的外延中，解释又不能倒转，且以近为因，则近解释行星不闪烁，反过来不成立。

~~~text
∀ (X W : 𝒰) (s : W ⟶ Scene X) (actual : W), (∀ w, Converts (s w)) ⟶ (∀ w, Each (s w).planet ((s w).holds SkyTerm.steady)) ⟶ ∀ (r : Reason), (Fits (s actual) r) ⟶ (r SkyTerm.near SkyTerm.steady) ⟶ StableVia s SkyTerm.steady SkyTerm.near ∧ StableVia s SkyTerm.near SkyTerm.steady ∧ (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧ Why (s actual) r SkyTerm.near SkyTerm.steady ∧ ¬ Why (s actual) r SkyTerm.steady SkyTerm.near
~~~

**范围**　两套推演的稳定性遍及给定范围，关于解释方向的前提与结论只落在指定场合。

## 劳作与强健互为原因时各指什么

[《物理学》II.3，194b23–195a11](<https://aristotle.johnhboyer.com/Phys/book/2/#L195a-4>)

> τὸ πονεῖν τῆς εὐεξίας

列明质料、形式、变化的起点和目的等说法以后，亚里士多德举出劳作与强健。劳作是达到强健的变化起点，强健又是劳作所为的目的。同一对项由此在不同意义下都能说是原因。

### ARI-033

例证　[`crossedCauses`](../../chapters/Aristotle.lean#L308) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-033)

可在每一种因的意义内排除逆向，同时取劳作为强健的动因、强健为劳作的目的因。

~~~text
∃ C : Role ⟶ Example ⟶ Example ⟶ Prop, OneSense C ∧ C Role.source Example.exertion Example.fitness ∧ C Role.goal Example.fitness Example.exertion
~~~

**范围**　逐种规定非对称是例中的约束。所举的两项无需在质料和形式下也配对。

### ARI-034

反例　[`eraseRoles`](../../chapters/Aristotle.lean#L322) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-034)

可以让劳作成为强健的动因、强健成为劳作的目的因，在同一种因的意义内都排除逆向。此时找不到一个反自反而传递的关系把各类因的联系全部收进来。

~~~text
∃ C : Role ⟶ Example ⟶ Example ⟶ Prop, OneSense C ∧ C Role.source Example.exertion Example.fitness ∧ C Role.goal Example.fitness Example.exertion ∧ ¬ ∃ e : Example ⟶ Example ⟶ Prop, (∀ k x y, C k x y ⟶ e x y) ∧ (∀ x, ¬ e x x) ∧ (∀ x y z, e x y ⟶ e y z ⟶ e x z)
~~~

**范围**　抹去角色后两步就回到原点。冲突出自另要求一种严格次序统摄各类因。

## 同在何时、就哪一方面而言

[《形而上学》Γ.3，1005b19–22，参看《范畴篇》5，4a10–21](<https://aristotle.johnhboyer.com/Meta/book/4/#L1005b-19>)

> τῷ αὐτῷ καὶ κατὰ τὸ αὐτό

矛盾律的表述保留同一主体、同时及同一方面等限定。《范畴篇》谈数目上同一的实体能承受相反者时还要看实体经历了什么变化。这里固定主体，明列时间与方面。

### ARI-035

推论　[`scopeOfOpposition`](../../chapters/Aristotle.lean#L337) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-035)

就同一主体的同一属性而言，假定同一时间、同一方面的肯定排除相应的否定。若既有肯定又有否定，两者的时间与方面就不能同时相同。

~~~text
∀ (T R : 𝒰) (A D : T ⟶ R ⟶ Prop), (Qualified A D) ⟶ ∀ (t u : T) (r s : R), (A t r) ⟶ (D u s) ⟶ ¬ (t = u ∧ r = s)
~~~

**范围**　同位互斥就是前提。结论只把产生冲突的指标条件写明。

### ARI-036

例证　[`changeOfIndex`](../../chapters/Aristotle.lean#L342) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-036)

取两个时刻、两个方面。可以在第一时刻就第一方面肯定，到第二时刻就第一方面否定，又在第一时刻就第二方面否定，始终没有在同一时刻就同一方面既肯定又否定。

~~~text
∃ A D : 𝔹 ⟶ 𝔹 ⟶ Prop, Qualified A D ∧ A false false ∧ D true false ∧ D false true
~~~

**范围**　冷热等相反者若写成肯定和否定需要解释。第二方面是额外加的比较项。

## 营造者停工时的技艺

[《形而上学》Θ.3，1046b29–1047a4](<https://aristotle.johnhboyer.com/Meta/book/9/#L1046b-29>)

> οἰκοδομοῦντα οὐ δύνασθαι οἰκοδομεῖν

麦加拉派把能做限定到正在做的时候。亚里士多德追问停工时营造者的技艺如何会消失，再动工又怎样重新取得。推理要点在技艺的持续条件。

### ARI-037

推论　[`idleBuilder`](../../chapters/Aristotle.lean#L351) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-037)

若已学会的技艺在未丧失时保持，曾有技艺而后来没有丧失、此刻又停工，则此刻仍有技艺，故有技艺的时刻未必都在工作。

~~~text
∀ (T : 𝒰) (craft work : T ⟶ Prop) (later lost : T ⟶ T ⟶ Prop), (∀ s t, later s t ⟶ craft s ⟶ ¬ lost s t ⟶ craft t) ⟶ ∀ (s t : T), (later s t) ⟶ (craft s) ⟶ (¬ lost s t) ⟶ (¬ work t) ⟶ craft t ∧ ¬ Each craft work
~~~

**范围**　没有丧失及保持规则另给。习得和丧失技艺的具体缘由不在公式里。

## 永恒运动所需的活动

[《形而上学》Λ.6，1071b12–22、1072a7–12](<https://aristotle.johnhboyer.com/Meta/book/12/#L1071b-12>)

> ἐνδέχεται γὰρ τὸ δυνάμει ὂν μὴ εἶναι

仅有潜能仍有不活动的可能。讨论永恒运动及周期性相同的运动时，亚里士多德还要求某物恒常以同样方式活动。两处要求牵涉持续活动的究竟是哪一项。

### ARI-038

反例　[`alternatingMovers`](../../chapters/Aristotle.lean#L360) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-038)

若时刻按自然数编号，两个活动者可以使每一时刻都有活动者，却没有哪一个始终活动。

~~~text
∃ active : 𝔹 ⟶ ℕ ⟶ Prop, (∀ t, ∃ x, active x t) ∧ ¬ (∃ x, ∀ t, active x t)
~~~

**范围**　例中一方在偶数时刻活动，另一方在奇数时刻活动。这里只检验量词次序，未给出宇宙运动的原因或这种交替为何持续。

### ARI-039

推论　[`uniformSource`](../../chapters/Aristotle.lean#L370) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-039)

若同一活动源在所有许可情形中都活动，而只具潜能者各有可不活动的情形，则存在一个处处活动而不只具潜能的源。

~~~text
∀ (X T : 𝒰) (active : X ⟶ T ⟶ Prop) (potency : X ⟶ Prop), (∃ x, ∀ t, active x t) ⟶ (∀ x, potency x ⟶ ∃ t, ¬ active x t) ⟶ ∃ x, (∀ t, active x t) ∧ ¬ potency x
~~~

**范围**　同一活动源跨情形保持已作前提。若情形只取实际时刻，可能中断未必是已经发生过的中断。

## 出于自身而欲求的善与共同目的

[《尼各马可伦理学》I.1–2，1094a6–22，I.7，1097a20–1097b6](<https://aristotle.johnhboyer.com/EN/book/1/#L1094a-18>)

> ὃ δι’ αὑτὸ βουλόμεθα, τἆλλα δὲ διὰ τοῦτο

I.2 以条件句提出有一目的为自身而欲求，别的又为它而求。I.7 还说荣誉、快乐等会因自身被选，也会为幸福而选。以下把某项本身就是目的或直接为该目的而选写成「通向」。

### ARI-040

反例　[`distinctEnds`](../../chapters/Aristotle.lean#L386) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-040)

四项追求之间可以有为此而求彼的关系，每次所求的目的都不再服务于别的目的。每一项或者本身是终点，或者直接服务于一个终点，却没有一项是所有追求共同指向的终点。

~~~text
∃ F : (𝔹 × 𝔹) ⟶ (𝔹 × 𝔹) ⟶ Prop, (∀ x y, F x y ⟶ Terminal F y) ∧ (∃ x y, F x y) ∧ (∀ x, ∃ y, Reaches F x y ∧ Terminal F y) ∧ ¬ ∃ y, ∀ x, Reaches F x y
~~~

**范围**　例中四项分为两组，每组一项为另一项而选，一步就结束。仅靠各条追求都有止处，得不到 I.2 条件句里的共同方向。

### ARI-041

推论　[`ultimateEnd`](../../chapters/Aristotle.lean#L406) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-041)

若为 g 自身而欲求 g，g 又不再服务于别的目的，且其余各项都直接为 g 而求，那么一项既为自身而被欲求又是终点，当且仅当它就是 g。

~~~text
∀ (X : 𝒰) (F : X ⟶ X ⟶ Prop) (itself : X ⟶ Prop) (g : X), (itself g) ⟶ (Terminal F g) ⟶ (∀ x, Reaches F x g) ⟶ (∀ x, (itself x ∧ Terminal F x) ↔ x = g)
~~~

**范围**　唯一性用到一切都通向 g。还未按后文对幸福的论述确定 g 的内容。

### ARI-042

推论　[`subordinateGood`](../../chapters/Aristotle.lean#L416) · [分章原文与回译](../../../catalog/texts/Aristotle.md#ari-042)

若 g 为自身而被欲求，不再服务于别的目的，且其余各项都直接为 g 而求，那么另一个为自身而被欲求的善 h 也为 g 而求，因而并非终点。

~~~text
∀ (X : 𝒰) (F : X ⟶ X ⟶ Prop) (itself : X ⟶ Prop) (g h : X), (itself g) ⟶ (Terminal F g) ⟶ (∀ x, Reaches F x g) ⟶ (itself h) ⟶ (h ≠ g) ⟶ F h g ∧ ¬ Terminal F h
~~~

**范围**　从 h 到 g 的方向由共同目的条件保证。为自身可欲仍可保留。
