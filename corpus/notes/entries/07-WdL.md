# 黑格尔《逻辑学》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/07-WdL.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 逻辑学的方法来自内容本身的运动

[《逻辑学》1812 年序言及导论，GW 11，7–8、15–16 页](<https://hegel.idealismedition.com/text?work=gw-11#page-18>)

> die immanente Seele des Inhaltes selbst

借用另一科学的方法，会预先采用逻辑学自身要研究的思维规定。黑格尔要求展示内容如何自己规定其进程。下式从反面检查一套规则究竟用了哪些材料。

### 1444

反例　[`ruleNeedsMore`](../../PhilosophyLean/HegelLogicSystem.lean#L41)

两处列出的规定逐项相同，若判断在一处成立另一处不成立，这一判断就不只依据所列规定。

~~~text
∀(X, F : 𝒰) (v : X → F → Prop) (judge : X → Prop) (x, y : X) . SameContent(v(x), v(y)) ⟶ judge(x) ⟶ ¬judge(y) ⟶ ¬ByContent(v, judge)
~~~

**范围**　逐项相同是外延判据。能通过这一检查，也还没有展示内容自身的活动。

## 纯知经由中介而来，纯有作为开端是直接的

[GW 11，15、20–21、33–36 页](<https://hegel.idealismedition.com/text?work=gw-11#page-50>)

> eben so absolut Vermitteltes

《精神现象学》的进程达到纯知，纯有是纯知回归其中的统一。黑格尔紧接着说，就其为开端又须只取为纯直接者。此处区分根据所属的序列。

### 1445

推论　[`recollectionOutside`](../../PhilosophyLean/HegelLogicSystem.lean#L51)

一个开端确有根据且无属于本序列的先行根据，则确有序列外的根据，而且它的每项根据都在外。

~~~text
∀(X : 𝒰) (internal : X → Prop) (grounds : X → X → Prop) (x : X) . (∃(y : X) . grounds(y, x)) ⟶ ¬PriorInside(internal, grounds, x) ⟶ (∃(y : X) . grounds(y, x) ∧ ¬internal(y)) ∧ (∀(y : X) . grounds(y, x) ⟶ ¬internal(y))
~~~

**范围**　先设「在本序列内」如何划界。序列外依然可以有哲学的根据，结论未判定《精神现象学》在体系中的最终位置。

## 规定的否定把所否定的事物保留在结果中

[GW 11，24–25 页](<https://hegel.idealismedition.com/text?work=gw-11#page-37>)

> die Negation der bestimmten Sache

发生矛盾的是有其特殊内容的这一事物。否定以这个来源为规定，结果也包含从中产生它的东西。以能否逐项读回来源来试探「包含」的强度。

### 1446

推论　[`determinateNegation`](../../PhilosophyLean/HegelLogicSystem.lean#L67)

若从否定结果可准确读回原内容，且等内容的结果读回相同内容，那么来源有一项此有彼无，两个否定结果就不能逐项相同。

~~~text
∀(F, I : 𝒰) (neg : (F → Prop) → I → Prop) (read : (I → Prop) → F → Prop) . RetainsSource(neg, read) ⟶ (∀(p, q : F → Prop) . Difference(p, q) ⟶ ¬SameContent(neg(p), neg(q)))
~~~

**范围**　逐项可逆是强解释。黑格尔并未在这一句要求全部原规定原样保留为可恢复的数据。

**相关校读证明**　[WdL.retainingExactly](../companion/WdL.md#s1)

## 分析开端的表象已经取用有与尚未有的联系

[GW 11，33、36–40 页](<https://hegel.idealismedition.com/text?work=gw-11#page-52>)

> Aber der Anfang soll nicht ein Resultat seyn

若先分析「开端」这个表象，会在其中找到尚未有和已有的联系。把这些环节组成的具体者直接置于开头，便把它们的联系也当作给定。

### 1447

推论　[`unmediatedBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L92) · [C22](../../READINGS.md#c22)

若每项已有规定都作出对外或内部的区分，区分又须有相应中介，则两种中介都没有时，内容中无一项规定成立。

~~~text
∀(F : 𝒰) (p : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ EmptyContent(p)
~~~

**范围**　两类穷尽写入分析结构。补读 RevisitHegel 的开放分类版本可见，关键在每一区分都要中介。

### 1448

推论　[`richerName`](../../PhilosophyLean/HegelLogicSystem.lean#L105)

若第一项比第二项至少多一条规定，按第一项的分析，或有对外中介，或有内部中介。

~~~text
∀(F : 𝒰) (p, q : F → Prop) (a : Analysis(p)) . Difference(p, q) ⟶ mediated(a, outward) ∨ mediated(a, within)
~~~

**范围**　差异有方向。称开端为永恒者、神圣者等须真的给它添了规定，单换名称不够。

## 纯有与纯无都缺少规定和内容

[GW 11，43–45 页](<https://hegel.idealismedition.com/text?work=gw-11#page-58>)

> Bestimmungs- und Inhaltslosigkeit

在纯有中既没有内部区别，也找不到可直观可思的某一内容。纯无段另谈空的直观和思维。说二者相同，点出了这种无规定性，彼此立即消逝的运动还没有说出来。

### 1449

推论　[`noCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L115)

纯有与纯无的内容若都空，则每项规定在两处同真同假，没有纯有具备而纯无缺少的规定。

~~~text
∀(F : 𝒰) (being, nothing : F → Prop) . EmptyContent(being) ⟶ EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(being, nothing)
~~~

**范围**　两处的无规定性都作前提。只比较真值，并未证明两个名称或两个环节数目上同一。

### 1450

推论　[`fromOpeningToSameness`](../../PhilosophyLean/HegelLogicSystem.lean#L124) · [C23](../../READINGS.md#c23)

由开端分析和纯有不含中介，另给纯无内容为空，可得两者逐项相同，找不到只属于纯无的规定。

~~~text
∀(F : 𝒰) (being, nothing : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶ EmptyContent(nothing) ⟶ SameContent(being, nothing) ∧ ¬Difference(nothing, being)
~~~

**范围**　此处证明纯有为空。纯无为空单独来自对纯无的解释，前一项没有产生后一项。

### 1451

推论　[`pureNothingNotEveryNegation`](../../PhilosophyLean/HegelLogicSystem.lean#L133)

若否定容许逐项读回来源，且无中介开端的否定为空，那么对任何已有至少一条规定的内容，否定结果都非空。

~~~text
∀(F, I : 𝒰) (neg : (F → Prop) → I → Prop) (read : (I → Prop) → F → Prop) . RetainsSource(neg, read) ⟶ (∀(p, q : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ (∃(i : F) . q(i)) ⟶ EmptyContent(neg(p)) ⟶ ¬EmptyContent(neg(q)))
~~~

**范围**　须加上首个否定结果为空。没有由「纯无」一词定义所有的否定。

## 「已经过渡」与关系图

[GW 11，44–45 页，成为的第一段](<https://hegel.idealismedition.com/text?work=gw-11#page-58>)

> nicht übergeht, – sondern übergegangen ist

这句话修正了把两个现成项放在过渡之前的说法。两者绝对有别，同时各立即消逝在对方中。试着只给两个名称的内容，看能否取得这一运动。

### 1452

例证　[`transitionUnderdetermined`](../../PhilosophyLean/HegelLogicSystem.lean#L153) · [C24](../../READINGS.md#c24)

可以给有、无两处逐项相同的内容，并有一种关系两向都通，另一种关系没有同时两向通。

~~~text
∃(v : Pole → 𝔹 → Prop) . SameContent(v(being), v(nothing)) ∧ (∃(r, s : Pole → Pole → Prop) . BothWays(r) ∧ ¬BothWays(s))
~~~

**范围**　量化的关系没有受内容约束。见证才用两个空内容，分别连异位和同位。它查明静态资料的不足，未重演原句的「已经」。

**相关校读证明**　[WdL.twoCompletions](../companion/WdL.md#s2)

## 句子中已经说出了两个名称

[GW 11，47–50 页](<https://hegel.idealismedition.com/text?work=gw-11#page-63>)

> der Satz spricht die beyden Bestimmungen

「有与无是同一个」把重音落在同一上，句子却已经把这两项作为有别者说了出来。黑格尔由此指出，用简单命题表达这个思辨内容会有片面性。

### 1453

推论　[`namedDifference`](../../PhilosophyLean/HegelLogicSystem.lean#L164)

若纯有未经中介而纯无为空，则哪一处名叫有，不能只从这两处所含的规定判定。

~~~text
∀(F : 𝒰) (v : Pole → F → Prop) (a : Analysis(v(being))) . Unmediated(a) ⟶ EmptyContent(v(nothing)) ⟶ ¬ByContent(v, λ(slot : Pole) . slot = being)
~~~

**范围**　名称位置由构造者先分成两种。证明能分名字所需的资料多于所列内容。

## 无规定性在同规定性相对时也成了一项规定

[GW 11，43、50–51 页](<https://hegel.idealismedition.com/text?work=gw-11#page-65>)

> die Unbestimmtheit ist der Bestimmtheit entgegengesetzt

把开端同已有规定者相对，才把无规定性说成它的规定。为看清这一步，另设一项专记整组原规定是否为空。

### 1454

推论　[`reflectiveContrast`](../../PhilosophyLean/HegelLogicSystem.lean#L177)

无中介的第一项与至少有一条规定的第二项，反思后前者多出一条后者没有的说明。在原来的规定中，没有哪一项的成立等价于第一项为空。

~~~text
∀(F : 𝒰) (p, q : F → Prop) (a : Analysis(p)) . Unmediated(a) ⟶ (∃(i : F) . q(i)) ⟶ Difference(reflectContent(p), reflectContent(q)) ∧ ¬(∃(i : F) . p(i) ↔ EmptyContent(p))
~~~

**范围**　增加的那条正是全体为空。原规定的范围不因作出这项判断而改变。

### 1455

推论　[`reflectionRespectsSameness`](../../PhilosophyLean/HegelLogicSystem.lean#L188)

反思前逐项相同，保留原有各项、再记整体是否空之后，两组仍逐项相同。

~~~text
∀(F : 𝒰) (p, q : F → Prop) . SameContent(p, q) ⟶ SameContent(reflectContent(p), reflectContent(q))
~~~

**范围**　这项操作能分开空与非空，无法给两个空内容排定一个过渡方向。

## 「有是绝对者」中谓词的规定与言说的定在

[GW 11，52–53 页](<https://hegel.idealismedition.com/text?work=gw-11#page-66>)

> Das Seyn ist das Absolute

说「有是绝对者」时，若谓词给主词添上规定，就须说明这些规定与纯直接性的关系。说出的语句自身还有经验的定在。下例把言说的发生和所言的内容分记。

### 1456

推论　[`assertionDilemma`](../../PhilosophyLean/HegelLogicSystem.lean#L200)

一项内容相对自身没有新增规定。若谓词相对主词有新增规定，那么该谓词的分析就不可能全无中介。

~~~text
∀(F : 𝒰) (p, q : F → Prop) (a : Analysis(q)) . ¬Adds(p, p) ∧ (Adds(p, q) ⟶ ¬Unmediated(a))
~~~

**范围**　新增只须谓词有一项主词没有的规定。式中没有假定主词必为空。

### 1457

反例　[`thoughtOfNothing`](../../PhilosophyLean/HegelLogicSystem.lean#L211)

若纯无内容为空而确有一次说到了无，则这次言说存在，却不能说每次说及的每一项都具备某条内容规定。

~~~text
∀(X, F : 𝒰) (uttered : X → Prop) (says : X → Pole → Prop) (v : Pole → F → Prop) . EmptyContent(v(nothing)) ⟶ (∃(x : X) . uttered(x) ∧ says(x, nothing)) ⟶ (∃(x : X) . uttered(x) ∧ says(x, nothing)) ∧ ¬(∀(x : X) (p : Pole) . uttered(x) ⟶ says(x, p) ⟶ (∃(i : F) . v(p, i)))
~~~

**范围**　言说的发生和所说内容分别计入。原文也谈思维与表象，此例只取言说。

## 过渡与简单命题的表达限度

[GW 11，49–55 页](<https://hegel.idealismedition.com/text?work=gw-11#page-68>)

> der Ausdruck speculativer Wahrheit

第 54 页再论简单命题的不足。交换主词和谓词，或给每一句添上相反的话，仍要说明从这一规定向那一规定过渡的运动。以下考察单凭所给内容能够规定的去向。

### 1458

推论　[`reflectedPassage`](../../PhilosophyLean/HegelLogicSystem.lean#L229)

纯有未经中介、纯无为空，若固定出发点后只凭反思后的目标内容判定通向哪里，则有无两向相通还要求各通自身。

~~~text
∀(F : 𝒰) (v : Pole → F → Prop) (a : Analysis(v(being))) . Unmediated(a) ⟶ EmptyContent(v(nothing)) ⟶ (∀(r : Pole → Pole → Prop) . TargetFromContent(λ(slot : Pole) . reflectContent(v(slot)), r) ⟶ BothWays(r) ⟶ r(being, being) ∧ r(nothing, nothing))
~~~

**范围**　若还坚持只通向异项，这组假设就不相容。被检验的是一种关系解释。

## 对照无规定性时所取的规定范围

[GW 11，43、51 页](<https://hegel.idealismedition.com/text?work=gw-11#page-57>)

> nur im Gegensatze gegen das Bestimmte

无规定性要对着规定性来讲。下面另取一个检验，要求各对照项至少有一条它所没有的规定，追踪由此判定它全无规定还须覆盖的范围。

### 1459

推论　[`exactContrast`](../../PhilosophyLean/HegelLogicSystem.lean#L1745)

对任一内容，通过全部这类对照恰能判明为空，等价于每个对照都非空，且每条规定都能单独构成一个对照。

~~~text
∀(F : 𝒰) (tests : (F → Prop) → Prop) . (∀(p : F → Prop) . OpposedTo(tests, p) ↔ reflectContent(p, none)) ↔ (∀(q : F → Prop) . tests(q) ⟶ (∃(i : F) . q(i))) ∧ (∀(i : F) . ∃(q : F → Prop) . tests(q) ∧ SameContent(q, λ(j : F) . j = i))
~~~

**范围**　遍历所有内容才有这一必要性。容许单项内容属于逻辑模型的解释，逆向论证用经典逻辑。

### 1460

推论　[`contrastFromBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L1783)

开端无中介时，若取全部非空内容作对照，则每一对照都有而该内容缺少某一条规定，恰在该内容与开端逐项相同时。

~~~text
∀(F : 𝒰) (being : F → Prop) (a : Analysis(being)) . Unmediated(a) ⟶ (∀(p : F → Prop) . OpposedTo(λ(q : F → Prop) . ∃(i : F) . q(i), p) ↔ SameContent(p, being))
~~~

**范围**　各次所缺的那条可以不同。此处选用的对照范围满足上一条的条件。

## 否定信息与所指的位置

[GW 11，44、50–51 页](<https://hegel.idealismedition.com/text?work=gw-11#page-65>)

> diese Unbestimmtheit

逐项报告所缺的规定，可能分辨内容又不能分辨它是从哪一项说出的。以下分开检验报告的内容和所指的位置。

### 1461

推论　[`reportDeterminesContent`](../../PhilosophyLean/HegelLogicSystem.lean#L1799)

读出的位置确切报告原位缺少的每一条规定，便与原位的内容逐项相同。

~~~text
∀(F : 𝒰) (v : Pole → F → Prop) (read : Pole → Pole) . ReportsAbsence(v, read) ⟶ (∀(x : Pole) . SameContent(v(read(x)), v(x)))
~~~

**范围**　由同样的缺失反推正面内容用经典逻辑，到此还没有用有、无皆空。

### 1462

例证　[`twoFaithfulReadings`](../../PhilosophyLean/HegelLogicSystem.lean#L1817)

当纯有未经中介且纯无为空，照原位读能准确报告缺失。另可取一种每处都换位、做两次回原位的读法，也同样准确。

~~~text
∀(F : 𝒰) (v : Pole → F → Prop) (a : Analysis(v(being))) . Unmediated(a) ⟶ EmptyContent(v(nothing)) ⟶ ReportsAbsence(v, id) ∧ (∃(read : Pole → Pole) . ReportsAbsence(v, read) ∧ (∀(x : Pole) . read(x) ≠ x) ∧ (∀(x : Pole) . read(read(x)) = x))
~~~

**范围**　准确性只针对缺少哪些规定。若还要保留是从哪一个名称开始，换位读就有区别。

## 返回自身时才把直接者预设为已给

[GW 11，51 页及 1813 年本质论 249–252 页](<https://hegel.idealismedition.com/text?work=gw-11#page-269>)

> diese Rückkehr ist erst das Voraussetzen

第 51 页说进展同时是向根源的回溯。后来讲设定的反思，直接者像是先被找到，却在返回中才被预设。以下把依存关系抽出来，检验几种不同的「返回」读法。

### 1463

推论　[`presupposedByReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L2312)

能从实际达到的每个结果唯一地读回所对应的开端，恰在两段运动结果相同时它们要求的开端也相同。

~~~text
∀(X, Y, D : 𝒰) (finish : X → Y) (begin : X → D) . (∃(read : {y : Y | ∃(z : X) . finish(z) = y} → D) . ∀(x : X) . read(achieved(finish, x)) = begin(x)) ↔ (∀(x, z : X) . finish(x) = finish(z) ⟶ begin(x) = begin(z))
~~~

**范围**　只在实际结果的子类型上取函数。存在式给出一种读法，其取值由条件固定，未规定未达到的结果。

### 1464

推论　[`producedAndStable`](../../PhilosophyLean/HegelLogicSystem.lean#L2327)

若初项恰为所有返回值、再返回一次不变，等价于初项恰为返回时不动的项且每次返回都落在初项中。

~~~text
∀(X : 𝒰) (r : X → X) (initial : X → Prop) . (∀(y : X) . initial(y) ↔ (∃(x : X) . r(x) = y)) ∧ (∀(x : X) . r(r(x)) = r(x)) ↔ (∀(y : X) . initial(y) ↔ r(y) = y) ∧ (∀(x : X) . initial(r(x)))
~~~

**范围**　同一个自映射可以重复施行是解释条件。「先行」在这里没有时间标号。

### 1465

反例　[`exchangeFails`](../../PhilosophyLean/HegelLogicSystem.lean#L2344)

任何作两次复原又作两次等于作一次的操作都逐点不动。有与无的互换作两次复原且能到每一处，却不满足作两次等于作一次。

~~~text
∀(X : 𝒰) . (∀(r : X → X) . (∀(x : X) . r(r(x)) = x) ⟶ (∀(x : X) . r(r(x)) = r(x)) ⟶ (∀(x : X) . r(x) = x)) ∧ (∃(flip : Pole → Pole) . (∀(x : Pole) . flip(flip(x)) = x) ∧ (∀(x : Pole) . ∃(y : Pole) . flip(y) = x) ∧ ¬(∀(x : Pole) . flip(flip(x)) = flip(x)))
~~~

**范围**　第二个见证在两名称上另取。方向交换和一次返回就稳定有不同的操作条件。

## 发生与消逝中有、无的分量

[GW 11，56–59 页](<https://hegel.idealismedition.com/text?work=gw-11#page-71>)

> durchdringen und paralysiren sich gegenseitig

从无出发是发生，从有出发是消逝。每边都包含反向，成为的消逝落在有和无静止的统一中。第 58 页说明扬弃的保存与终止两重词义。

### 1466

推论　[`oppositeDirections`](../../PhilosophyLean/HegelLogicSystem.lean#L249)

若两向均通，每个连接异项的方向倒转后仍是方向，与原方向不同，所含环节却逐项相同。

~~~text
∀(r : Pole → Pole → Prop) . BothWays(r) ⟶ (∀(d : Pole × Pole) . IsDirection(r, d) ⟶ IsDirection(r, ⟨π₂(d), π₁(d)⟩) ∧ d ≠ ⟨π₂(d), π₁(d)⟩ ∧ SameContent(MomentsOf(d), MomentsOf(⟨π₂(d), π₁(d)⟩)))
~~~

**范围**　环节只记有无出现。次序是有序对提供的，反转的可行性依赖已给定的双向。

### 1467

反例　[`retainedMomentsLoseOrientation`](../../PhilosophyLean/HegelLogicSystem.lean#L263)

两向都通时，无法只凭保留哪些环节，在所有方向上判明是不是从有开始。

~~~text
∀(r : Pole → Pole → Prop) . BothWays(r) ⟶ ¬(∃(startsWithBeing : Pole × Pole → Prop) . ByContent(MomentsOf, startsWithBeing) ∧ (∀(d : Pole × Pole) . IsDirection(r, d) ⟶ (startsWithBeing(d) ↔ π₁(d) = being)))
~~~

**范围**　所遗失的正是开头和结尾的分工。原文还说运动自行消逝。

### 1468

推论　[`onlyWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L2361)

若两向都通，一组有向项非空、只含合格方向且随每项包含反向，恰在它逐项等于全部方向时。

~~~text
∀(r : Pole → Pole → Prop) . BothWays(r) ⟶ (∀(p : Pole × Pole → Prop) . enclosed(r, p) ↔ SameContent(p, IsDirection(r)))
~~~

**范围**　只有有与无两个名称、同位不计方向。任意多项时一个反向对未必穷尽全部。

### 1469

推论　[`neitherOnePole`](../../PhilosophyLean/HegelLogicSystem.lean#L2384)

满足这样的封闭条件，则有和无都能在其中找到，却没有一项是其中所有方向共同的起点。

~~~text
∀(r : Pole → Pole → Prop) . BothWays(r) ⟶ (∀(p : Pole × Pole → Prop) . enclosed(r, p) ⟶ (∀(x : Pole) . ∃(d : Pole × Pole) . p(d) ∧ MomentsOf(d, x)) ∧ ¬(∃(x : Pole) . ∀(d : Pole × Pole) . p(d) ⟶ π₁(d) = x))
~~~

**范围**　补证写出恰能保留的判断。到定有还多一步，原文让统一取得有的形态，不只存下两个方向。

**相关校读证明**　[WdL.survives](../companion/WdL.md#s3)

## 由定有到某物的界限

[GW 11，59–70、79–82 页](<https://hegel.idealismedition.com/text?work=gw-11#page-83>)

> Etwas ist, was es ist, nur in seiner Grenze

定有最初是含有非有的有。为他有与自在有作为内在区别留在统一中，至第 66 页才以自身关联说「某物」。界限既让它终止，又规定它是什么。以下先把界限缩成一项规定的有与缺。

### 1470

推论　[`otherOfOther`](../../PhilosophyLean/HegelLogicSystem.lean#L281)

甲具有某规定、乙没有，则换用否定的规定后乙居前、甲居后，而且两者不同。

~~~text
∀(X : 𝒰) (q : X → Prop) (x, y : X) . Limit(q, x, y) ⟶ Limit(λ(z : X) . ¬q(z), y, x) ∧ x ≠ y
~~~

**范围**　否定规定的第二侧只需双重否定的引入。没有从此推得他者自己变为他者。

### 1471

推论　[`boundaryRecovers`](../../PhilosophyLean/HegelLogicSystem.lean#L2402)

已有一对分居界限两侧的实例时，两项规定给出完全相同的有向界限对，等价于它们在每个对象上同真同假。

~~~text
∀(X : 𝒰) (q, t : X → Prop) (a, b : X) . Limit(q, a, b) ⟶ ((∀(x, y : X) . Limit(q, x, y) ↔ Limit(t, x, y)) ↔ SameContent(q, t))
~~~

**范围**　既有一正一反便能拿它们逐一检验。方向信息不能任意丢掉。

### 1472

反例　[`noBoundary`](../../PhilosophyLean/HegelLogicSystem.lean#L2414)

处处成立和处处不成立的两种规定，都没有跨界的有向对，二者的内容却不同。

~~~text
(∀(x, y : 𝔹) . Limit(λ(x′ : 𝔹) . ⊤, x, y) ↔ Limit(λ(x′ : 𝔹) . ⊥, x, y)) ∧ ¬SameContent(λ(x : 𝔹) . ⊤, λ(x : 𝔹) . ⊥)
~~~

**范围**　两个对象已足够。说明上一条为什么要先给一对实例。

## 本有的规定和受外缘影响的性状

[GW 11，70–73 页](<https://hegel.idealismedition.com/text?work=gw-11#page-86>)

> Uebereinstimmung der Beschaffenheit mit der Bestimmung

说某物好、坏，涉及性状与规定或概念是否相合。外在关系虽像偶然，性状也属于某物本身。以下细分两边的改变对这一判断的影响。

### 1473

推论　[`changeOfResponse`](../../PhilosophyLean/HegelLogicSystem.lean#L2422)

两次表现不同，则内在条件、外来影响至少一项不同。若外来影响相同，内部条件必有别。

~~~text
∀(Y, I, D : 𝒰) (response : D → I → Y) (d, e : D) (i, j : I) . response(d, i) ≠ response(e, j) ⟶ (d ≠ e ∨ i ≠ j) ∧ (i = j ⟶ d ≠ e)
~~~

**范围**　采用同一确定函数。未断言能由相同表现恢复原来的两个条件。

### 1474

例证　[`variableExposure`](../../PhilosophyLean/HegelLogicSystem.lean#L2430)

可以固定一项改变另一项就必改变表现，但两项同时改变却保持表现。

~~~text
∃(response : 𝔹 → 𝔹 → 𝔹) . (∀(i : 𝔹) . response(true, i) ≠ response(false, i)) ∧ (∀(d : 𝔹) . response(d, true) ≠ response(d, false)) ∧ response(true, true) = response(false, false)
~~~

**范围**　在二值上展示抵消。让两种条件都确实起作用，仍不能单由表现确定各自的值。

## 应当既越出限制又包含限制

[GW 11，74–75 页及说明](<https://hegel.idealismedition.com/text?work=gw-11#page-89>)

> Du kannst, weil du sollst

在应当中，某物已经越出限制，同时应当又把限制作为限制保留下来。黑格尔由此前后写出“因为应当，所以能”和“正因为应当，所以不能”。下例把能暂按可达到来读。

### 1475

推论　[`recoveryOfNorm`](../../PhilosophyLean/HegelLogicSystem.lean#L2444)

若凡已实现的都属于规定，就可用已实现的加上按规定尚缺的逐项还原规定，反过来也成立。

~~~text
∀(I : 𝒰) (norm, real : I → Prop) . (∀(i : I) . real(i) ⟶ norm(i)) ↔ SameContent(norm, λ(i : I) . real(i) ∨ lack(norm, real, i))
~~~

**范围**　欠缺自身按规定定义。不能单凭观察到的成就和任意遗漏复原应当。

### 1476

反例　[`twoAbilities`](../../PhilosophyLean/HegelLogicSystem.lean#L2457)

起点缺同一项所要求的实现，两种可达关系都准许停留。一种能通到实现了的情形，另一种不能。

~~~text
∃(real : 𝔹 → 𝟙 → Prop) (reach, blocked : 𝔹 → 𝔹 → Prop) . lack(λ(x : 𝟙) . ⊤, real(false), ⋆) ∧ (∀(x : 𝔹) . reach(x, x) ∧ blocked(x, x)) ∧ (∃(y : 𝔹) . reach(false, y) ∧ real(y, ⋆)) ∧ ¬(∃(y : 𝔹) . blocked(false, y) ∧ real(y, ⋆))
~~~

**范围**　同样欠缺，不同路径。以此提示先说明「能」的意义，未将原文的超出限制解释为未来一定做到。

## 「规定即否定」与实体的数目

[GW 11，76–77 页说明](<https://hegel.idealismedition.com/text?work=gw-11#page-90>)

> Einheit der Spinozistischen Substanz

这里读的是黑格尔如何从规定的否定性谈斯宾诺莎实体的统一。他还把思维与有说成属性。与《伦理学》本身的命题次序须分开核查。

### 1477

反例　[`boundedPlurality`](../../PhilosophyLean/HegelLogicSystem.lean#L2479)

可给两个不同对象设两项标记。每项标记都能适用于某一对象而不适用于另一对象。任取有别的两项 x、y，都有标记适用于 x 而不适用于 y。

~~~text
∃(mark : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(x, y : 𝔹) . Limit(mark(i), x, y)) ∧ (∀(x, y : 𝔹) . x ≠ y ⟶ (∃(i : 𝔹) . Limit(mark(i), x, y))) ∧ (∃(x, y : 𝔹) . x ≠ y)
~~~

**范围**　这两个对象没有「实体不受他者限制」的额外资格。普遍有界这一点不足以确定数目。

### 1478

推论　[`separateSubstances`](../../PhilosophyLean/HegelLogicSystem.lean#L2470)

若不同实体必能由有向界限分开，任意两实体间又不得有这样的界限，则任意两实体相同。

~~~text
∀(X, I : 𝒰) (sub : X → Prop) (mark : I → X → Prop) . (∀(x, y : X) . sub(x) ⟶ sub(y) ⟶ x ≠ y ⟶ (∃(i : I) . Limit(mark(i), x, y))) ⟶ (∀(x, y : X) . sub(x) ⟶ sub(y) ⟶ (∀(i : I) . ¬Limit(mark(i), y, x))) ⟶ (∀(x, y : X) . sub(x) ⟶ sub(y) ⟶ x = y)
~~~

**范围**　第二前提次序虽倒置，因两项都全称仍覆盖全部有向对。只得至多一个，存在性待给。

## 无穷进展反复越出有限又遇到新界限

[GW 11，79–85 页](<https://hegel.idealismedition.com/text?work=gw-11#page-96>)

> Rückkehr der Unendlichkeit in sich

每次超出有限而停在彼岸，彼岸又得一个新界限。黑格尔在这往复本身中辨认有限与无限怎样转成对方，追问回归自身的无限。用序号与所处的一边分记两种变化。

### 1479

推论　[`endlessNewBounds`](../../PhilosophyLean/HegelLogicSystem.lean#L2499)

每跨两步界限编号加一、所在的一边不变。自任意编号出发走两倍给定次数，编号恰增加该次数，再多一步按同一规则前进。

~~~text
∀(n, k : ℕ) (side : 𝔹) . walk(2 · k, ⟨n, side⟩) = ⟨n + k, side⟩ ∧ walk(2 · k + 1, ⟨n, side⟩) = advance(⟨n + k, side⟩)
~~~

**范围**　编号只为记录反复。不能把自然数序列本身直接叫作这里的真无限。

### 1480

推论　[`whatReturns`](../../PhilosophyLean/HegelLogicSystem.lean#L2513)

每两步读数不变等价于只看所在的一边而无关编号。每一步读数不变则等价于所有读数同一。

~~~text
∀(D : 𝒰) (v : ℕ × 𝔹 → D) . ((∀(p : ℕ × 𝔹) . v(advance(advance(p))) = v(p)) ↔ (∀(n : ℕ) (b : 𝔹) . v(⟨n, b⟩) = v(⟨0, b⟩))) ∧ ((∀(p : ℕ × 𝔹) . v(advance(p)) = v(p)) ↔ (∀(p : ℕ × 𝔹) . v(p) = v(⟨0, false⟩)))
~~~

**范围**　比较所有起点。忽略全部差别总能得到常值，因而常值本身不足以说明回到自身的内容。

## 为一而有与环节的归属

[GW 11，86–91 页](<https://hegel.idealismedition.com/text?work=gw-11#page-104>)

> Seyn-für-eines

在自为有的观念性中，别的规定作为环节，为一而有。第 89 页以表象者和单子为例。这里先记每个环节所归的一体。

### 1481

推论　[`forOneReading`](../../PhilosophyLean/HegelLogicSystem.lean#L2548)

若一体正是各项的归处，且归入一次后再归不变，则同归一体的各项读值相同，恰在每项与其归处读值相同时。

~~~text
∀(X, D : 𝒰) (u : X → X) (whole : X → Prop) . (∀(y : X) . whole(y) ↔ (∃(x : X) . u(x) = y)) ⟶ (∀(x : X) . u(u(x)) = u(x)) ⟶ (∀(read : X → D) . (∀(x, y : X) . u(x) = u(y) ⟶ read(x) = read(y)) ↔ (∀(x : X) . read(x) = read(u(x))))
~~~

**范围**　等式本身用到归入后稳定。「一体」谓词的刻画让归处另有名称。

### 1482

推论　[`separatePositions`](../../PhilosophyLean/HegelLogicSystem.lean#L2563)

若再归一次不变，要能从实际归处准确找回每一原位置，恰要求每个位置已经归于自己。

~~~text
∀(X : 𝒰) (u : X → X) . (∀(x : X) . u(u(x)) = u(x)) ⟶ ((∃(identify : {y : X | ∃(x : X) . u(x) = y} → X) . ∀(x : X) . identify(achieved(u, x)) = x) ↔ (∀(x : X) . u(x) = x))
~~~

**范围**　保留指定内容和保留全部位置条件不同。这一检验要求无损地恢复位置。

### 1483

反例　[`sameMarksDifferentWholes`](../../PhilosophyLean/HegelLogicSystem.lean#L2576)

可使两处所有标记都相同，给出两种再作不变的归法，一种合并两处，另一种分开。后一种归属不能凭原标记判定。

~~~text
∃(v : 𝔹 → 𝟙 → Prop) (u, w : 𝔹 → 𝔹) . (∀(x, y : 𝔹) . SameContent(v(x), v(y))) ∧ (∀(x : 𝔹) . u(u(x)) = u(x) ∧ w(w(x)) = w(x)) ∧ u(true) = u(false) ∧ w(true) ≠ w(false) ∧ ¬ByContent(v, λ(x : 𝔹) . w(x) = w(true))
~~~

**范围**　标记只设一种。由归法带进的区分需要另行解释其根据。

## 同时变化与相互依赖

[GW 11，89、95–96 页，单子段](<https://hegel.idealismedition.com/text?work=gw-11#page-110>)

> Unabhängigkeit der Monaden

单子的独立同多个单子之间的协调一并进入考察。先固定齐步变化的记录，检验它们对各自变化所依赖的条件提供了哪些信息。

### 1484

反例　[`simultaneous`](../../PhilosophyLean/HegelLogicSystem.lean#L2938)

可有两套规则在每次同步翻转上都相合。固定第一项改动第二项时，一套的第一项结果从不变，另一套却必变。

~~~text
∃(f, g : 𝔹 × 𝔹 → 𝔹 × 𝔹) . (∀(n : ℕ) . f(inStep(n)) = inStep(n + 1) ∧ g(inStep(n)) = inStep(n + 1)) ∧ (∀(x, b, c : 𝔹) . π₁(f(⟨x, b⟩)) = π₁(f(⟨x, c⟩))) ∧ (∀(x : 𝔹) . π₁(g(⟨x, false⟩)) ≠ π₁(g(⟨x, true⟩)))
~~~

**范围**　两条规则在偏离同步的输入上才分开。结论只明说第一项对第二项的依赖。

## 原子论中空作为运动的源泉

[GW 11，92–93 页，原子论说明](<https://hegel.idealismedition.com/text?work=gw-11#page-107>)

> das Leere als der Quell der Bewegung

黑格尔特别指出，把空说成运动的源泉，比说物能移入尚未占满的位置多说了一层。这里的空也有相对于一的规定。

### 1485

例证　[`roomIsNotMotion`](../../PhilosophyLean/HegelLogicSystem.lean#L2590)

可以移动必需有空位，确有移动，也确有无空位的情形，而是否移动仍不能凭有空位与否决定。

~~~text
∃(entry, moved : 𝔹 × 𝔹 → Prop) . Requires(moved, entry) ∧ (∃(x : 𝔹 × 𝔹) . moved(x)) ∧ (∃(x : 𝔹 × 𝔹) . ¬entry(x)) ∧ ¬ByContent(λ(x : 𝔹 × 𝔹) (x′ : 𝟙) . entry(x), moved)
~~~

**范围**　限制物能往哪里去与说明何以发生自运动的问题在此分开。只检验必要条件和充分条件。

## 一的自我排斥与许多一的相互外在

[GW 11，94–96 页](<https://hegel.idealismedition.com/text?work=gw-11#page-108>)

> Viele Eins

许多一互相外在而在规定上相同。黑格尔要说明这种多数如何归于一的自我排斥。先将异位同规定写入关系，再检查其力量。

### 1486

概念与条件　[`outwardWhen`](../../PhilosophyLean/HegelLogicSystem.lean#L2607)

每一处都有与它等内容而位置不同的另一处，等价于不存在凭内容可唯一定位的位置。

~~~text
∀(X, F : 𝒰) (v : X → F → Prop) . (∀(x : X) . ∃(y : X) . apart(v, x, y)) ↔ ¬(∃(x : X) . ∀(y : X) . SameContent(v(x), v(y)) ⟶ x = y)
~~~

**范围**　全域为空时两边仍成立。没有从一个孤立的一产生第二个一。

### 1487

推论　[`returnWithoutName`](../../PhilosophyLean/HegelLogicSystem.lean#L2622)

若两处异位而规定相同，则每处都能沿此关系经某个中间项两步回到自身。单凭这些规定却不能只选出第一处。

~~~text
∀(X, F : 𝒰) (v : X → F → Prop) (x, y : X) . apart(v, x, y) ⟶ (Through(apart(v), apart(v), x, x) ∧ Through(apart(v), apart(v), y, y)) ∧ ¬ByContent(v, λ(t : X) . t = x)
~~~

**范围**　往返用到关系的对称性。返回没有赋予个别位置可辨认的性质。

### 1488

例证　[`extentOfPlurality`](../../PhilosophyLean/HegelLogicSystem.lean#L2630)

单一位置上可以全无排斥对。两个位置上可以人人有两步回路，却找不到三个两两排斥的位置。

~~~text
(∃(v : 𝟙 → 𝟙 → Prop) . ∀(x, y : 𝟙) . ¬apart(v, x, y)) ∧ (∃(v : 𝔹 → 𝟙 → Prop) . (∀(x : 𝔹) . Through(apart(v), apart(v), x, x)) ∧ ¬(∃(a, b, c : 𝔹) . apart(v, a, b) ∧ apart(v, b, c) ∧ apart(v, a, c)))
~~~

**范围**　有限例排除单凭回路就断言有任意多的推法。

## 相对排斥中的相互否定

[GW 11，96–97 页](<https://hegel.idealismedition.com/text?work=gw-11#page-111>)

> Sie negiren sich nemlich gegenseitig

相对排斥中，各个一同时也把自己置于对方所处的关系。用有来无往的一对检验有无单向剩余。

### 1489

概念与条件　[`reciprocalCancellation`](../../PhilosophyLean/HegelLogicSystem.lean#L2650)

没有任何一对只从后者通向前者却无反向，等价于每一条关系都有反向。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(x, y : X) . ¬leftStanding(r, x, y)) ↔ (∀(x, y : X) . r(x, y) ⟶ r(y, x))
~~~

**范围**　关系可以是空的，也可以有自环。对称不自动产生吸引，更未消灭各个一。

### 1490

推论　[`twoRespects`](../../PhilosophyLean/HegelLogicSystem.lean#L2660)

关系每条都有反向且至少有一条时，确有对方的作用存在而无单向剩余的情形。说凡有这种作用就绝无反向也就不成立。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(x, y : X) . r(x, y) ⟶ r(y, x)) ⟶ (∀(a, b : X) . r(a, b) ⟶ (∃(x, y : X) . r(y, x) ∧ ¬leftStanding(r, x, y)) ∧ ¬(∀(x, y : X) . r(y, x) ⟶ ¬r(x, y)))
~~~

**范围**　消去的是单向性，不能把反作用出现理解成前一关系不曾成立。

## 吸引的一已在自身中扬弃多数

[GW 11，98–101 页](<https://hegel.idealismedition.com/text?work=gw-11#page-114>)

> es ist nicht eins der Vielen

第 99 页曾把吸引的一同被吸引的许多一分列。第 100 页随即修正，前者已将多数扬弃于其中。先试把它仍当原位置之一，看能否在任意互换名称下保持这一选择。

### 1491

辅助引理　[`switchBack`](../../PhilosophyLean/HegelLogicSystem.lean#L2674)

在任一位置上连续交换同一对名称两次，结果是原来位置。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (a, b, z : X) . switch(a, b, switch(a, b, z)) = z
~~~

**范围**　使用位置的可判定相等。两名称相同也适用。

### 1492

辅助引理　[`switchDistinct`](../../PhilosophyLean/HegelLogicSystem.lean#L2684)

原来不同的两个位置经同一次互换后仍不同。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (a, b, x, y : X) . x ≠ y ⟶ switch(a, b, x) ≠ switch(a, b, y)
~~~

**范围**　由交换可逆推出。给后面逐项变换位置作准备。

### 1493

推论　[`allCenters`](../../PhilosophyLean/HegelLogicSystem.lean#L2697)

若成为吸引中心的条件在任意两位置互换后都不变，有一个中心就处处都是中心。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (center : X → Prop) . anonymous(center) ⟶ (∃(x : X) . center(x)) ⟶ (∀(x : X) . center(x))
~~~

**范围**　互换可把已有见证放到任一位置。存在前提不能略去。

### 1494

反例　[`noPrivilegedCenter`](../../PhilosophyLean/HegelLogicSystem.lean#L2706)

至少两位置且恰有一处为中心，则中心资格不可能对一切换名都不变。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (center : X → Prop) (x, y : X) . x ≠ y ⟶ (∃(c : X) . center(c) ∧ (∀(d : X) . center(d) ⟶ d = c)) ⟶ ¬anonymous(center)
~~~

**范围**　只限制从原位中挑选。把吸引的一理解成多的统一，需另定对象。

## 吸引和排斥在同一个一中的规定

[GW 11，96、99–102 页](<https://hegel.idealismedition.com/text?work=gw-11#page-115>)

> identisch und ununterscheidbar

吸引的一又有排斥规定，各个一也都表现出吸引，黑格尔说两者在这里不可区分。若把这话解释为两个关系逐对相同，就需对各自所及的另一端再作规定。

### 1495

推论　[`allPairs`](../../PhilosophyLean/HegelLogicSystem.lean#L2716)

两端同时任意换名都保留关系时，一对异位之间有关系，就每一对异位之间都有关系。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (r : X → X → Prop) . uniform(r) ⟶ (∀(a, b : X) . a ≠ b ⟶ r(a, b) ⟶ (∀(x, y : X) . x ≠ y ⟶ r(x, y)))
~~~

**范围**　先换起点再换终点，不要求位置数有限。单有对称性还不够。

### 1496

推论　[`exclusionCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L2731)

若关系确有实例并排除自返，对换名不变就等价于它恰把所有不同位置相连。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (r : X → X → Prop) . (∀(x : X) . ¬r(x, x)) ⟶ (∃(a, b : X) . r(a, b)) ⟶ (uniform(r) ↔ (∀(x, y : X) . r(x, y) ↔ x ≠ y))
~~~

**范围**　排除自返，才连同对角线一起确定关系。

### 1497

推论　[`grouping`](../../PhilosophyLean/HegelLogicSystem.lean#L2746)

若同组与否不随换名而变，就只有完全不合并位置或所有位置同组两种可能。

~~~text
∀(X, Y : 𝒰) (inst : DecidableEq(X)) (group : X → Y) . uniform(λ(a, b : X) . group(a) = group(b)) ⟶ (∀(x, y : X) . group(x) = group(y) ⟶ x = y) ∨ (∀(x, y : X) . group(x) = group(y))
~~~

**范围**　强不变性若仅对部分换名成立，中间分组仍可能。这里同组由组名相等定义。

### 1498

推论　[`identityCost`](../../PhilosophyLean/HegelLogicSystem.lean#L2761)

两种关系都对换名不变、都排除自返且都有实例，就逐对相同。但全体相连也对换名不变，却不同于前者。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (r, s : X → X → Prop) . uniform(r) ⟶ uniform(s) ⟶ (∀(x : X) . ¬r(x, x)) ⟶ (∀(x : X) . ¬s(x, x)) ⟶ (∃(a, b : X) . r(a, b)) ⟶ (∃(a, b : X) . s(a, b)) ⟶ (∀(x, y : X) . r(x, y) ↔ s(x, y)) ∧ (∃(t : X → X → Prop) . uniform(t) ∧ (∀(x, y : X) . t(x, y)) ∧ ¬(∀(x, y : X) . r(x, y) ↔ t(x, y)))
~~~

**范围**　若将吸引理解为归于一组，同组包含自身。两者的同一需要说明这一点怎样处理。

## 分析已有物质与从力构成物质

[GW 11，102–104 页，论康德的构造](<https://hegel.idealismedition.com/text?work=gw-11#page-118>)

> höchstens ein analytisches Verdienst

黑格尔肯定康德从力把握物质的思想，同时把从已给物质分析出吸引和排斥，同从这两种力构造物质分开。下例追踪先给物质的读法已用到的条件。

### 1499

推论　[`analysisAndConstruction`](../../PhilosophyLean/HegelLogicSystem.lean#L2778)

有物质必有斥力，若有斥力却无引力便无物质，则有物质必兼有二力。两者范围不等，恰在有二力齐备却无物质的例子时。

~~~text
∀(X : 𝒰) (matter, repel, draw : X → Prop) . Requires(matter, repel) ⟶ (∀(x : X) . repel(x) ⟶ ¬draw(x) ⟶ ¬matter(x)) ⟶ Requires(matter, λ(x : X) . repel(x) ∧ draw(x)) ∧ (¬SameContent(matter, λ(x : X) . repel(x) ∧ draw(x)) ↔ (∃(x : X) . repel(x) ∧ draw(x) ∧ ¬matter(x)))
~~~

**范围**　由反设排除而肯定引力用经典逻辑。前提只给必要条件。

### 1500

反例　[`jointNecessity`](../../PhilosophyLean/HegelLogicSystem.lean#L2798)

可在四种情形中作如下安排。有物质必有斥力。有斥力而无引力便没有物质。确有物质存在，也有只具斥力的情形，兼有斥力与引力的范围却不等于有物质的范围。

~~~text
∃(m, r, d : 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . m(x)) ∧ (∃(y : 𝔹 × 𝔹) . r(y) ∧ ¬d(y)) ∧ Requires(m, r) ∧ (∀(x : 𝔹 × 𝔹) . r(x) ⟶ ¬d(x) ⟶ ¬m(x)) ∧ ¬SameContent(m, λ(x : 𝔹 × 𝔹) . r(x) ∧ d(x))
~~~

**范围**　在四种真假组合上作逻辑检验。未断言自然界存在这种力的配置。

## 按接触和距离划分力的作用

[GW 11，105–107 页](<https://hegel.idealismedition.com/text?work=gw-11#page-120>)

> Sich berührende Theile

接触的部分仍可分立。考察吸引所及，须顾及其间仍存的间隔。第 107 页又用行星轨道上速度不等的现象检验两力的增减说明。

### 1501

推论　[`distinctParts`](../../PhilosophyLean/HegelLogicSystem.lean#L2814)

区内未被排斥者必与中心重合，被排斥者必不重合，则区内有受排斥的部分，等价于区内有部分还离开中心。

~~~text
∀(X, Y : 𝒰) (inside, repelled : X → Prop) (point : X → Y) (center : Y) . (∀(x : X) . inside(x) ⟶ ¬repelled(x) ⟶ point(x) = center) ⟶ (∀(x : X) . inside(x) ⟶ repelled(x) ⟶ point(x) ≠ center) ⟶ ((∃(x : X) . inside(x) ∧ repelled(x)) ↔ (∃(x : X) . inside(x) ∧ point(x) ≠ center))
~~~

**范围**　要从距离反推排斥，须承认没有排斥就重合，且采用经典反证。位置相隔自身未给原因。

### 1502

反例　[`distanceDoesNotNameForce`](../../PhilosophyLean/HegelLogicSystem.lean#L2827)

固定两个相异位置及受吸引者，两种解释都让排斥蕴含离开中心，一种承认受吸引者也受排斥，另一种不承认。

~~~text
∃(point : 𝔹 → 𝔹) (attracted, r, s : 𝔹 → Prop) . point(false) ≠ point(true) ∧ attracted(true) ∧ (∀(x : 𝔹) . r(x) ⟶ point(x) ≠ point(false)) ∧ (∀(x : 𝔹) . s(x) ⟶ point(x) ≠ point(false)) ∧ (∃(x : 𝔹) . attracted(x) ∧ r(x)) ∧ ¬(∃(x : 𝔹) . attracted(x) ∧ s(x))
~~~

**范围**　后者允许处处没有排斥。仅保留距离的一个蕴含方向，仍无法识别具体作用。

### 1503

推论　[`opposingTrends`](../../PhilosophyLean/HegelLogicSystem.lean#L2840)

若对调两个分量不改观测值，一项增加另一项减少的两次观测也有第一项减少、第二项增加的解释。

~~~text
∀(D : 𝒰) (observe : ℕ → ℕ → D) . (∀(a, b : ℕ) . observe(a, b) = observe(b, a)) ⟶ (∀(a, b, c, d : ℕ) . a < c ⟶ d < b ⟶ (∃(a', b', c', d' : ℕ) . observe(a, b) = observe(a', b') ∧ observe(c, d) = observe(c', d') ∧ c' < a' ∧ b' < d'))
~~~

**范围**　用自然数记两个分量，以交换对称为充分条件。未指定行星运动的定量方程。

## 田的面积变化和田地变为草地或树林

[GW 11，108–110 页，从质到量的过渡](<https://hegel.idealismedition.com/text?work=gw-11#page-124>)

> so bleibt er Acker vor wie nach

一块田改变大小仍是田，改成草地或树林才改变了质。红色的强弱和由红变蓝也是黑格尔所举的例子。下文另列允许的变化，检验哪些规定贯穿这些变化。

### 1504

推论　[`preservedKind`](../../PhilosophyLean/HegelLogicSystem.lean#L2857)

类别在每次给定变化中保持，等价于在沿这些变化正反向接成的任意有限链上保持。

~~~text
∀(X, D : 𝒰) (variations : X → X → Prop) (kind : X → D) . (∀(x, y : X) . variations(x, y) ⟶ kind(x) = kind(y)) ↔ (∀(x, y : X) . Linked(variations, x, y) ⟶ kind(x) = kind(y))
~~~

**范围**　连通关系允许逆走和零步。比较类别相等无需实际变化可逆。

### 1505

推论　[`indifferentBoundary`](../../PhilosophyLean/HegelLogicSystem.lean#L2872)

两个对象由这样的链连接，当且仅当每一种在单步下不变的判断在两处都一致。

~~~text
∀(X : 𝒰) (variations : X → X → Prop) (x, y : X) . Linked(variations, x, y) ↔ (∀(p : X → Prop) . (∀(a, b : X) . variations(a, b) ⟶ (p(a) ↔ p(b))) ⟶ (p(x) ↔ p(y)))
~~~

**范围**　反向以从第一个对象可达为检验。若只承认少量感官性质作检验，逆推需重查。

### 1506

例证　[`labelOrNumber`](../../PhilosophyLean/HegelLogicSystem.lean#L2888)

同一批中的两个不同编号可按编号分开，单位却一样。可取批内换号不变的读数，增添一份以后单位仍同而读数总变。

~~~text
∀(F : 𝒰) (u : F) . (∀(n : ℕ) (i, j : Fin(n)) . i ≠ j ⟶ Limit(λ(k : Fin(n)) . k = i, i, j) ∧ Copies(u, n, i) = Copies(u, n, j)) ∧ (∃(q : Π(n : ℕ) . Fin(n + 1) → ℕ) . (∀(n : ℕ) (a, b, i : Fin(n + 1)) . q(n, i) = q(n, switch(a, b, i))) ∧ (∀(n : ℕ) (i : Fin(n + 1)) (j : Fin(n + 2)) . Copies(u, n + 1, i) = Copies(u, n + 2, j) ∧ q(n, i) ≠ q(n + 1, j)))
~~~

**范围**　见证取总数。提前借用一定数量来比较两种不变，尚未从单位相同产生一个计数程序。

## 纯量中的连续与离散

[GW 11，111–112 页](<https://hegel.idealismedition.com/text?work=gw-11#page-125>)

> Sichselbstgleichheit des Aussereinanderseyns

离散的一使同一性伸展，伸展中许多一并不割断连续。这里先试把离散解作位置可分，把连续分别解作某种性质不变和各项逐步相接，列出这些读法舍下的联系。

### 1507

推论　[`commonReading`](../../PhilosophyLean/HegelLogicSystem.lean#L3094)

有一对异位相连且关系在交换名称下不变时，每处都有相连的另一个位置，任何沿关系不变的判断都不能划界分开这两处。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (r : X → X → Prop) . uniform(r) ⟶ (∀(a, b : X) . a ≠ b ⟶ r(a, b) ⟶ (∀(x : X) . ∃(y : X) . x ≠ y ∧ r(x, y) ∧ (∀(p : X → Prop) . (∀(i, j : X) . r(i, j) ⟶ (p(i) ↔ p(j))) ⟶ ¬Limit(p, x, y))))
~~~

**范围**　全称对象限于该类判断。点名其中一个位置的判断未必属于这一类。

### 1508

反例　[`twoPositionsStop`](../../PhilosophyLean/HegelLogicSystem.lean#L3110)

可使每处都有异位而同规定的另一处，又有一个判断把两处隔开，使同侧的任何两位置都已相同。

~~~text
∃(v : 𝔹 → 𝟙 → Prop) . (∀(x : 𝔹) . ∃(y : 𝔹) . apart(v, x, y)) ∧ (∃(p : 𝔹 → Prop) . Limit(p, true, false) ∧ (∀(x, y : 𝔹) . (p(x) ↔ p(y)) ⟶ x = y))
~~~

**范围**　只取两个位置。可区别与保持单位相同，不足以保证区别之后还可以细分。

### 1509

推论　[`uniqueNext`](../../PhilosophyLean/HegelLogicSystem.lean#L3082)

关系对换名不变，每个起点至多有一个后继，且有一条通往异位的关系，则任何位置都是这两端之一。

~~~text
∀(X : 𝒰) (inst : DecidableEq(X)) (r : X → X → Prop) . uniform(r) ⟶ (∀(x, y, z : X) . r(x, y) ⟶ r(x, z) ⟶ y = z) ⟶ (∀(a, b : X) . a ≠ b ⟶ r(a, b) ⟶ (∀(c : X) . c = a ∨ c = b))
~~~

**范围**　把第 112 页不断延展的说法试读为单值后继，会同任意换名一起限制位置总数。没有要求每处预先都有后继。

## 引斯宾诺莎谈量的两种考察

[GW 11，112–113 页，引《伦理学》I 命题 15 附释](<https://hegel.idealismedition.com/text?work=gw-11#page-127>)

> infinita, unica et indivisibilis

引文把想象中有限、可分、有部分的量，与理智就实体考察时无限、唯一、不可分的量联系起来。以下在两种考察中追踪同一项划分的去留。

### 1510

推论　[`cutSurvives`](../../PhilosophyLean/HegelLogicSystem.lean#L3123)

能从实际保留下来的资料逐一重建原划分，恰当且仅当没有两个资料相同的对象处在划分的两边。

~~~text
∀(X, D : 𝒰) (view : X → D) (p : X → Prop) . (∃(q : {d : D | ∃(x : X) . view(x) = d} → Prop) . ∀(x : X) . q(achieved(view, x)) = p(x)) ↔ ¬(∃(x, y : X) . view(x) = view(y) ∧ Limit(p, x, y))
~~~

**范围**　取值只在资料的实际值域上定义。没有证明实体唯一、无限或不可分。

## 引莱布尼茨的口气与黑格尔的判断

[GW 11，113 页，第 6–33 行](<https://hegel.idealismedition.com/text?work=gw-11#page-127>)

> Non omnino improbabile est

原引命题说物质与量实在同一并非全无可能。黑格尔接下来说量是纯思维规定，物质是这个规定在外在实存中。空间、时间、我也在本页出现。

### 1511

例证　[`oneFormTwoModes`](../../PhilosophyLean/HegelLogicSystem.lean#L3139)

任取规定，在两种方式中都可令这同一规定出现而方式不同。于是只凭规定不能读回是哪一种方式。

~~~text
∀(D : 𝒰) (d : D) . ∃(x, y : D × 𝔹) . π₁(x) = π₁(y) ∧ π₁(x) = d ∧ Limit(λ(z : D × 𝔹) . π₂(z) = true, x, y) ∧ ¬(∃(q : {t : D | ∃(z : D × 𝔹) . π₁(z) = t} → Prop) . ∀(z : D × 𝔹) . q(achieved(π₁, z)) = (π₂(z) = true))
~~~

**范围**　两种方式用独立标记给定。没有由两例同形证得物质与量的实在同一。

## 墨水的组成与复合的说明

[GW 11，114–116 页，第二二律背反正题](<https://hegel.idealismedition.com/text?work=gw-11#page-130>)

> daß die Dinte aus Dinte bestehe

若说墨水由墨水组成，原来的规定便又出现在各部分中。即使分出与整体有别的其他复合者，也还须说明复合本身，以及从这样的分解到绝对单纯者的一步。

### 1512

反例　[`differentYetComposite`](../../PhilosophyLean/HegelLogicSystem.lean#L3159)

给每条有限记录前添任一种标记，每个分支都严格加长，每处有两条有别的直接分支，始终没有无分支者。

~~~text
(∀(x, y : List(𝔹)) . branches(x, y) ⟶ len(x) < len(y)) ∧ (∀(x : List(𝔹)) . ∃(y, z : List(𝔹)) . y ≠ z ∧ branches(x, y) ∧ branches(x, z)) ∧ ¬(∃(x : List(𝔹)) . Simple(branches, x))
~~~

**范围**　定义中无分支才算单纯。模型提供无限可续的划分，复合有没有最后根据仍须另问。

## 把一切组合在思想中一并撤去

[GW 11，116–118 页，参《纯粹理性批判》A434–435](<https://hegel.idealismedition.com/text?work=gw-11#page-131>)

> die Zusammensetzung nur zufällige Relation

黑格尔把康德正题证明括号内关于实体与偶然组合的关系提到前面。撤去一切组合而仍保留实体，尤其取决于究竟把哪些联结收入「一切」之中。

### 1513

推论　[`afterRemoval`](../../PhilosophyLean/HegelLogicSystem.lean#L3172)

若有一个情形所有联结都已撤去，实体在一切情形仍在，而在场的复合者总须有某种联结，则每个实体都没有部分。

~~~text
∀(X, S, I : 𝒰) (part : X → X → Prop) (substance : X → Prop) (present : S → X → Prop) (bound : S → I → Prop) . (∃(s : S) . ∀(x : I) . ¬bound(s, x)) ⟶ (∀(s : S) (x : X) . substance(x) ⟶ present(s, x)) ⟶ (∀(s : S) (x, y : X) . present(s, x) ⟶ part(x, y) ⟶ (∃(i : I) . bound(s, i))) ⟶ (∀(x : X) . substance(x) ⟶ Simple(part, x))
~~~

**范围**　部分关系固定，不随情形而改。结论对实体全称，尚未证明存在实体。

### 1514

反例　[`jointRemovalMatters`](../../PhilosophyLean/HegelLogicSystem.lean#L3186)

可以各条联结分别都可撤却不能一并撤去，各物始终在场，有部分时总还有一条联结，且有物并不单纯。

~~~text
∃(part, present, bound : 𝔹 → 𝔹 → Prop) . (∀(s, x : 𝔹) . present(s, x)) ∧ (∀(s, x, y : 𝔹) . present(s, x) ⟶ part(x, y) ⟶ (∃(i : 𝔹) . bound(s, i))) ∧ (∀(i : 𝔹) . ∃(s : 𝔹) . ¬bound(s, i)) ∧ ¬(∃(s : 𝔹) . ∀(i : 𝔹) . ¬bound(s, i)) ∧ ¬(∀(x : 𝔹) . Simple(part, x))
~~~

**范围**　两个情形各留一条。把「每条都有可撤的情形」换成「一个情形可撤全部」会改变结论。

## 从空间的可分性推到占据空间的实体

[GW 11，118–119 页，反题第一步，参康德 AA III 301](<https://hegel.idealismedition.com/text?work=gw-11#page-133>)

> Versetzung der Substanzen in den Raum

反题把实体安置在空间里，以空间没有单纯部分来论实体。黑格尔指出，单把实体放进空间，尚未表明空间的这些规定触及实体的本性。下例写出从所占区域的分割走到实体分割所用的前提。

### 1515

推论　[`transferredDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L3202)

若每区下有子区，又凡所占区域的每一个子区都有物的一部分恰好占据，则每一物都有部分。

~~~text
∀(X, D : 𝒰) (part : X → X → Prop) (subregion : D → D → Prop) (place : X → D) . (∀(d : D) . ∃(e : D) . subregion(d, e)) ⟶ (∀(x : X) (d : D) . subregion(place(x), d) ⟶ (∃(y : X) . part(x, y) ∧ place(y) = d)) ⟶ (∀(x : X) . ¬Simple(part, x))
~~~

**范围**　须给同一物的部分。只说每一子区有物占据，可能给出的总是别物。未要求子区严格较小。

### 1516

反例　[`occupationAlone`](../../PhilosophyLean/HegelLogicSystem.lean#L3214)

可让各区都有占据者且各区可再分，给两种部分关系，起点的直接部分相同且确有其物。按第一种无物单纯，按第二种每个直接部分都单纯。

~~~text
∃(place : List(𝔹) → List(𝔹)) (p, q : List(𝔹) → List(𝔹) → Prop) . (∀(d : List(𝔹)) . ∃(x : List(𝔹)) . place(x) = d) ∧ (∀(d : List(𝔹)) . ∃(e : List(𝔹)) . branches(d, e)) ∧ (∀(y : List(𝔹)) . p([], y) ↔ q([], y)) ∧ (∃(y : List(𝔹)) . q([], y)) ∧ (∀(x : List(𝔹)) . ¬Simple(p, x)) ∧ (∀(y : List(𝔹)) . q([], y) ⟶ Simple(q, y))
~~~

**范围**　位置和区域分法未变。第二种没有把更深子区的占据者也算作相应部分。

## 未意识到杂多与杂多绝不可能

[康德 A437，AA III 303，对读黑格尔 GW 11，119 页](<https://www.korpora.org/Kant/aa03/303.html>)

> von dem Nichtbewußtsein eines solchen Mannigfaltigen

康德质疑从不曾意识到杂多推向杂多绝不可能。黑格尔在本页末用感官检查没有碰到单纯者来概述反题。两句话指向的推断不同。以下检验康德提到的那一步。

### 1517

反例　[`silentInspection`](../../PhilosophyLean/HegelLogicSystem.lean#L3274)

不论预定检查多少次，均可有两份前此记录相同的历程，一份从无标记，另一份某处有标记。

~~~text
∀(n : ℕ) . ∃(x, y : Trace) . record(n, x) = record(n, y) ∧ (∀(i : ℕ) . x(i) = false) ∧ (∃(j : ℕ) . y(j) = true)
~~~

**范围**　以头若干个二值结果代一次有限检查。未曾发现、在任何可能直观中都不可能和对象没有部分各有不同条件。

**相关校读证明**　[WdL.silenceAtAnyDepth](../companion/WdL.md#s4)

## 将正反两套条件用于同一对象

[GW 11，116–120 页](<https://hegel.idealismedition.com/text?work=gw-11#page-133>)

> die Trennung und directe Behauptung

黑格尔把正题中组合的偶然性和反题中空间的连续性还原为量的两个环节各自单独被肯定。以下列出让两套条件在同一对象上不相容所需的联系。

### 1518

推论　[`conflictOnOneSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L3229)

至少有一个实体，每个实体在每种情形下都在场。当时在场的物若有部分，该情形就有某项联结。每个区域都有子区，凡属一物所占区域的子区都有该物的某个部分恰好占据它。则不存在一切联结都撤去的情形。

~~~text
∀(X, D, S, I : 𝒰) (part : X → X → Prop) (substance : X → Prop) (present : S → X → Prop) (bound : S → I → Prop) (subregion : D → D → Prop) (place : X → D) . (∃(x : X) . substance(x)) ⟶ (∀(s : S) (x : X) . substance(x) ⟶ present(s, x)) ⟶ (∀(s : S) (x, y : X) . present(s, x) ⟶ part(x, y) ⟶ (∃(i : I) . bound(s, i))) ⟶ (∀(d : D) . ∃(e : D) . subregion(d, e)) ⟶ (∀(x : X) (d : D) . subregion(place(x), d) ⟶ (∃(y : X) . part(x, y) ∧ place(y) = d)) ⟶ ¬(∃(s : S) . ∀(x : I) . ¬bound(s, x))
~~~

**范围**　实体的存在、两侧谈同一对象且用同一部分关系都很要紧。没有从空间可分直接否定一切实体。

## 可再分与分毕

[GW 11，120 页](<https://hegel.idealismedition.com/text?work=gw-11#page-134>)

> das Theilen bleibt Theilbarkeit

连续性中作为最后单元的一被扬弃，分割仍是可分的可能。把一层记录理解为一次有限划分，问是否已确定一条完整延续。

### 1519

例证　[`noLastDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L3283)

每一历程的任意有限段都有不同历程与它记录相同。但若另一历程在所有有限层都相同，它就是原历程。

~~~text
∀(x : Trace) . (∀(n : ℕ) . ∃(y : Trace) . y ≠ x ∧ record(n, y) = record(n, x)) ∧ (∀(y : Trace) . (∀(n : ℕ) . record(n, y) = record(n, x)) ↔ y = x)
~~~

**范围**　每层各有对照者和一个对照者在每层都相同，量词次序不同。模型以无限的是非序列作全部可能延续。

## 连续量与离散量各含两个环节

[GW 11，121–122 页](<https://hegel.idealismedition.com/text?work=gw-11#page-136>)

> jede dieser Größen beyde Momente

称某量连续或离散，是把一个环节放在前面。黑格尔要求在每一种量中都看见两个环节。以下用一次区分与每一支仍有的多种延续来读。

### 1520

例证　[`twoAspects`](../../PhilosophyLean/HegelLogicSystem.lean#L3315)

任取一条历程与层数，其同记录范围可恰分成下层两个记录不同的范围，同时每条历程在下层仍有不同历程同记录。

~~~text
∀(x : Trace) (n : ℕ) . ∃(y : Trace) . record(n + 1, x) ≠ record(n + 1, y) ∧ (∀(z : Trace) . record(n, z) = record(n, x) ↔ record(n + 1, z) = record(n + 1, x) ∨ record(n + 1, z) = record(n + 1, y)) ∧ (∀(z : Trace) . ∃(w : Trace) . w ≠ z ∧ record(n + 1, w) = record(n + 1, z))
~~~

**范围**　每步两个分支来自表示法。没有把原文连续性归结为这两支或推出实数连续统。

### 1521

推论　[`divisionWithin`](../../PhilosophyLean/HegelLogicSystem.lean#L3298)

在当前记录上添一个标记所得的每个直接分支，恰好可由一个仍属原范围的历程在下一层实现。

~~~text
∀(x : Trace) (n : ℕ) (ys : List(𝔹)) . branches(record(n, x), ys) ↔ (∃(z : Trace) . record(n, z) = record(n, x) ∧ record(n + 1, z) = ys)
~~~

**范围**　最新标记放在表头。允许全部二值历程，故不存在无法延续的分支。

## 在统一内划界

[GW 11，122–123 页](<https://hegel.idealismedition.com/text?work=gw-11#page-137>)

> das Eins wird an der Einheit zur Grenze

一有所扩展，才能在统一上成为界限。它把许多一包举在内，其外又仍是同类的延续。下面逐层比较描述界限所需的资料。

### 1522

推论　[`boundaryExactly`](../../PhilosophyLean/HegelLogicSystem.lean#L3337)

用第 m 层的实际记录能辨认是否与指定历程同属第 n 层，恰当且仅当 m 不小于 n。

~~~text
∀(x : Trace) (n, m : ℕ) . (∃(q : {d : List(𝔹) | ∃(z : Trace) . record(m, z) = d} → Prop) . ∀(z : Trace) . q(achieved(record(m), z)) = (record(n, z) = record(n, x))) ↔ n ≤ m
~~~

**范围**　第零层把所有历程放在一起。层次的精细关系在此可以严格比较。

### 1523

例证　[`enclosingOne`](../../PhilosophyLean/HegelLogicSystem.lean#L3354)

任到下一层，界内仍有异于原历程的同记录者，界外也有一条历程，且这一内一外在上一层同记录。

~~~text
∀(x : Trace) (n : ℕ) . ∃(u, v : Trace) . u ≠ x ∧ record(n + 1, u) = record(n + 1, x) ∧ Limit(λ(z : Trace) . record(n + 1, z) = record(n + 1, x), x, v) ∧ record(n, u) = record(n, v)
~~~

**范围**　可继续分的内侧和并未被消灭的外侧在同一次构造中取得。

### 1524

概念与条件　[`manyOnes`](../../PhilosophyLean/HegelLogicSystem.lean#L289)

同一单位的有限多份中，任意两个不同位置可由指定编号划开，但在两处所取的单位相同。

~~~text
∀(F : 𝒰) (u : F) (n : ℕ) (i, j : Fin(n)) . i ≠ j ⟶ Limit(λ(k : Fin(n)) . k = i, i, j) ∧ Copies(u, n, i) = Copies(u, n, j)
~~~

**范围**　编号和单位分属不同类型。空集或只有一个位置时找不到这样的两个见证。

## 从有界限的量进入数的规定

[GW 11，123–124 页](<https://hegel.idealismedition.com/text?work=gw-11#page-138>)

> Quantität mit einer Bestimmtheit oder Grenze

从量进入定量，先是有一界限，进而问怎样达到数这一更充分的规定。这里检验已选定的一支是否由它的内外之分确定。

### 1525

推论　[`determinedCut`](../../PhilosophyLean/HegelLogicSystem.lean#L3509)

下一层指定的支内有别的历程，内外有上一层同记录者。任一划分与它有完全相同的有向界限对，恰在成员逐一相同之时。上一层记录却无法辨认此支。

~~~text
∀(x : Trace) (n : ℕ) . (∃(u, v : Trace) . u ≠ x ∧ cell(x, n + 1, u) ∧ Limit(cell(x, n + 1), x, v) ∧ record(n, u) = record(n, v)) ∧ (∀(p : Trace → Prop) . (∀(a, b : Trace) . Limit(cell(x, n + 1), a, b) ↔ Limit(p, a, b)) ↔ SameContent(cell(x, n + 1), p)) ∧ ¬(∃(q : {d : List(𝔹) | ∃(z : Trace) . record(n, z) = d} → Prop) . ∀(z : Trace) . q(achieved(record(n), z)) = cell(x, n + 1, z))
~~~

**范围**　结合了内外见证、界限的刻画和材料不足三个结论。证明没有规定应选哪一支。

### 1526

推论　[`noPrivilegedCut`](../../PhilosophyLean/HegelLogicSystem.lean#L3523)

每条历程在下一层仍有同记录的他者，指定的当前范围可分为包含原历程的一支和同出本层的另一支，两支不交且穷尽。

~~~text
∀(x : Trace) (n : ℕ) . (∀(a : Trace) . ∃(b : Trace) . b ≠ a ∧ cell(a, n + 1, b)) ∧ (∃(y : Trace) . cell(x, n, y) ∧ (∀(z : Trace) . ¬(cell(x, n + 1, z) ∧ cell(y, n + 1, z))) ∧ (∀(z : Trace) . cell(x, n, z) ↔ cell(x, n + 1, z) ∨ cell(y, n + 1, z)))
~~~

**范围**　定理给出另一支和可再分性，没有作所有选择之间无偏好的价值判断。

**相关校读证明**　[WdL.anyAlphabet](../companion/WdL.md#s5)

## 数中单位与数目的关系

[GW 11，125–126 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> Diese Vielen machen die Anzahl der Zahl aus

许多一合成划界的一，作为相同的单位又使数目可说。固定何层算一份，以代表清单逐条检查，界内的每个延续都须恰被计一次，界外一次都不计。

### 1527

推论　[`splitMark`](../../PhilosophyLean/HegelLogicSystem.lean#L3552)

每个范围都能选另一支，使下层两支对每个延续的零一标记相加恰等于本层标记。

~~~text
∀(x : Trace) (n : ℕ) . ∃(y : Trace) . ∀(z : Trace) . mark(x, n + 1, z) + mark(y, n + 1, z) = mark(x, n, z)
~~~

**范围**　这里相加有效依赖互不重叠且无遗漏，不能照搬给任意两个相交范围。

### 1528

推论　[`countCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L3640)

用第 m 层的份组成这样一张有限清单以恰好覆盖第 n 层的指定范围，恰当且仅当 m 不小于 n。

~~~text
∀(x : Trace) (n, m : ℕ) . (∃(xs : List(Trace)) . covers(x, n, m, xs)) ↔ n ≤ m
~~~

**范围**　成立的是与这些记录相合的整份覆盖。未许可将较大一份切去一部后仍算同层一份。

### 1529

推论　[`divisionCount`](../../PhilosophyLean/HegelLogicSystem.lean#L3568)

比原来细 k 层时，存在恰好覆盖的清单，长度是二的 k 次方。

~~~text
∀(x : Trace) (n, k : ℕ) . ∃(xs : List(Trace)) . covers(x, n, n + k, xs) ∧ len(xs) = 2 ^ k
~~~

**范围**　指数底数二依赖每次二分，不来自「数」的概念。此条先构造一张。

### 1530

辅助引理　[`exchangeCount`](../../PhilosophyLean/HegelLogicSystem.lean#L3587)

两份有限清单按同层记录相合统计配对数，先查任一张结果相同。

~~~text
∀(m : ℕ) (xs, ys : List(Trace)) . matchCount(m, ys, xs) = matchCount(m, xs, ys)
~~~

**范围**　即使两张都不合乎覆盖要求也成立。重复的条目按出现次数算。

### 1531

推论　[`countUnique`](../../PhilosophyLean/HegelLogicSystem.lean#L3613)

同一范围、同一层的两张合格清单长度相等。

~~~text
∀(x : Trace) (n, m : ℕ) (xs, ys : List(Trace)) . covers(x, n, m, xs) ⟶ covers(x, n, m, ys) ⟶ len(xs) = len(ys)
~~~

**范围**　代表历程和排列可以不同。结合前面的构造才得所有合格清单的确切数目。

## 换算单位时数目也变

[GW 11，124–127、179–182 页](<https://hegel.idealismedition.com/text?work=gw-11#page-140>)

> dem Eins als der Einheit

把单位的一和有多少个一分开后，可以比较同一范围用不同单位来计，与同一单位下合并两个数目。

### 1532

例证　[`differentUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L3663)

任给基准 x、范围 n、层差 k 和单位值 u，可在 n 加 k 这一层和再细一层，各列一张恰好覆盖同一指定范围的清单。细层的份数严格更多，粗层单位值取两倍 u、细层取 u 时，总值相等。

~~~text
∀(x : Trace) (n, k, u : ℕ) . ∃(xs, ys : List(Trace)) . covers(x, n, n + k, xs) ∧ covers(x, n, n + (k + 1), ys) ∧ len(xs) < len(ys) ∧ measured(u + u, len(xs)) = measured(u, len(ys))
~~~

**范围**　单位值作为任意自然数给定，零也允许。份数增加来自清单长度，未借用正单位约去。

### 1533

推论　[`sameUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L297)

以同一单位值乘合并的份数，等于分别测两批再相加。

~~~text
∀(u, a, b : ℕ) . measured(u, a + b) = measured(u, a) + measured(u, b)
~~~

**范围**　自然数分配律。没有检验两批是否重叠或实际测量对象能否相加。

## 圆上各点等距与半径的数值

[GW 11，127–128 页，圆例](<https://hegel.idealismedition.com/text?work=gw-11#page-142>)

> Gleichheit der Entfernung

圆可用各点与中心等距来规定，这一比较无须给定半径的数值。以下试验保留等距、大小、加法以后是否只剩一种读数。

### 1534

推论　[`sameComparisons`](../../PhilosophyLean/HegelLogicSystem.lean#L3678)

两套读数作相等比较逐对一致，恰在各能从另一套实际出现的数值通过函数恢复时。

~~~text
∀(X : 𝒰) (d, e : X → ℕ) . (∀(x, y : X) . comparisons(d, x, y) ↔ comparisons(e, x, y)) ↔ (∃(f : {u : ℕ | ∃(x : X) . d(x) = u} → ℕ) . ∀(x : X) . f(achieved(d, x)) = e(x)) ∧ (∃(g : {u : ℕ | ∃(x : X) . e(x) = u} → ℕ) . ∀(x : X) . g(achieved(e, x)) = d(x))
~~~

**范围**　只问等值分组，不要求变换保序。未出现的值上也无须定义变换。

### 1535

例证　[`comparisonsWithoutMeasure`](../../PhilosophyLean/HegelLogicSystem.lean#L3694)

任给一套读数，可另取一套，保留所有相等比较、严格大小和三项相加关系，原来为正的每一个数却都改变。

~~~text
∀(X : 𝒰) (d : X → ℕ) . ∃(e : X → ℕ) . (∀(x, y : X) . comparisons(d, x, y) ↔ comparisons(e, x, y)) ∧ (∀(x, y : X) . d(x) < d(y) ↔ e(x) < e(y)) ∧ (∀(x, y, z : X) . d(z) = d(x) + d(y) ↔ e(z) = e(x) + e(y)) ∧ (∀(x : X) . 0 < d(x) ⟶ d(x) ≠ e(x))
~~~

**范围**　把读数加倍。若全为零，末项不保证发生任何改变。

**相关校读证明**　[WdL.normalizedScale](../companion/WdL.md#s6)

## 数与运算的选定

[GW 11，128–129 页](<https://hegel.idealismedition.com/text?work=gw-11#page-143>)

> durch die Reflexion selbst in ihn hineingelegt

数之间采取什么关系，要经反思带入。给出两个数以后，选定运算的根据与运算所得的结果分开处理。

### 1536

反例　[`operationNotFixed`](../../PhilosophyLean/HegelLogicSystem.lean#L3715)

有两种自然数二元运算都可交换，固定第一项时都随第二项严格增加，却在每一对输入上都给出不同结果。

~~~text
∃(f, g : ℕ → ℕ → ℕ) . (∀(x, y : ℕ) . f(x, y) = f(y, x) ∧ g(x, y) = g(y, x)) ∧ (∀(x, y, z : ℕ) . y < z ⟶ f(x, y) < f(x, z) ∧ g(x, y) < g(x, z)) ∧ (∀(x, y : ℕ) . f(x, y) ≠ g(x, y))
~~~

**范围**　两输入各加三后再分别作和与积。限制到大于二避免偶然相等。

## 用数表示思想关系

[GW 11，129–130 页](<https://hegel.idealismedition.com/text?work=gw-11#page-144>)

> ihre Darstellung in Zahlen

黑格尔质疑用数表示丰富思想规定的办法。给每项规定配一个不同数码可以分辨它们。要据数码恢复它们自身的联系，另须说明如何建立这种对应。

### 1537

推论　[`preserveRelations`](../../PhilosophyLean/HegelLogicSystem.lean#L3734)

任何给定二元关系都能改写成对应编号之间的关系，恰当且仅当不同对象编号不同。

~~~text
∀(X : 𝒰) (code : X → ℕ) . (∀(rel : X → X → Prop) . ∃(r : ℕ → ℕ → Prop) . ∀(a, b : X) . r(code(a), code(b)) ↔ rel(a, b)) ↔ (∀(a, b : X) . code(a) = code(b) ⟶ a = b)
~~~

**范围**　每一关系可另选一套对照。编号本身没有指定哪种关系，更未由计算生成思想运动。

### 1538

例证　[`threeAsOne`](../../PhilosophyLean/HegelLogicSystem.lean#L3751)

自然数一不等于三。若让三个不同位置呈现同一单位，则逐对相同，无法只由该单位复原原来所选位置。

~~~text
∀(D : 𝒰) (unit : D) . 1 ≠ 3 ∧ (∀(i, j : Fin(3)) . Copies(unit, 3, i) = Copies(unit, 3, j)) ∧ ¬(∃(read : D → Fin(3)) . ∀(i : Fin(3)) . read(Copies(unit, 3, i)) = i)
~~~

**范围**　对应第 130 页的「一是三、三是一」例，区别数值相等、同一内容出现三次和由一展开为三的运动。

## 反复列举相同单位

[GW 11，130–132 页](<https://hegel.idealismedition.com/text?work=gw-11#page-145>)

> die Beschäftigung mit ihr

数可以通过逐份添入一来计算。第 131 页转入外延量，数量作为同一单位的多少给出确定性。下面写明一次读数与逐次计入相合的条件。

### 1539

推论　[`repeatedCounting`](../../PhilosophyLean/HegelLogicSystem.lean#L3765)

若清单接合时数值相加，且每个单项同值，则任一清单的读数就是反复加入这个值，亦等于单位值乘长度。

~~~text
∀(X : 𝒰) (u : ℕ) (v : List(X) → ℕ) . (∀(a, b : List(X)) . v(a ++ b) = v(a) + v(b)) ⟶ (∀(x : X) . v(x ∷ []) = u) ⟶ (∀(xs : List(X)) . v(xs) = repeatUnit(u, xs) ∧ repeatUnit(u, xs) = measured(u, len(xs)))
~~~

**范围**　可加性也使空表取零。项目可以重复，不需要先规定它们彼此不同。

### 1540

推论　[`extensiveReading`](../../PhilosophyLean/HegelLogicSystem.lean#L3780)

同一支用细 k 层的单位恰好覆盖，每份同值、接合可加，则任一合格清单读得单位值乘二的 k 次方。

~~~text
∀(x : Trace) (n, k : ℕ) (xs : List(Trace)) . covers(x, n, n + k, xs) ⟶ (∀(u : ℕ) (v : List(Trace) → ℕ) . (∀(a, b : List(Trace)) . v(a ++ b) = v(a) + v(b)) ⟶ (∀(z : Trace) . v(z ∷ []) = u) ⟶ v(xs) = measured(u, 2 ^ k))
~~~

**范围**　覆盖条件先固定了份数。改用别的分割制度，二的幂要改。

### 1541

反例　[`presenceLosesCount`](../../PhilosophyLean/HegelLogicSystem.lean#L3790)

单位值为正时，任给一个项目都可作两张清单，出现过的项目完全相同，逐次累计的数值却不同。

~~~text
∀(X : 𝒰) (u : ℕ) . 0 < u ⟶ (∀(x : X) . ∃(xs, ys : List(X)) . (∀(z : X) . z ∈ xs ↔ z ∈ ys) ∧ repeatUnit(u, xs) ≠ repeatUnit(u, ys))
~~~

**范围**　同一项一次和两次的差别。若没有可给的项目，式中不保证存在这两张清单。

## 第十度和十个度

[GW 11，133–135 页](<https://hegel.idealismedition.com/text?work=gw-11#page-147>)

> der zehente, zwanzigste Grad

说第十度、第二十度，数标出它在诸强度中的位置。这一个度不由所有比它低的度逐项加成。用从零开始的编号记它之前有几级，读为第几度时再加一。

### 1542

推论　[`rankUnique`](../../PhilosophyLean/HegelLogicSystem.lean#L3805)

两套自然数编号都精确表示同一严格比较，且每个编号都能取到，则它们在每一处都相同。

~~~text
∀(X : 𝒰) (lt : X → X → Prop) (i, j : X → ℕ) . scale(lt, i) ⟶ scale(lt, j) ⟶ (∀(d : X) . i(d) = j(d))
~~~

**范围**　同级可有多个对象。每一个自然数都出现，比只要求现有两级之间无跳号更强。

**相关校读证明**　[WdL.finiteOrOpenRank](../companion/WdL.md#s7)

### 1543

例证　[`displacedScale`](../../PhilosophyLean/HegelLogicSystem.lean#L3837)

任给一套自然数编号和一个正整数 k，总有另一套编号，逐对保留原来的严格小于关系，每处新读数都不同于原读数，且没有一处新读数为零。

~~~text
∀(X : 𝒰) (i : X → ℕ) (k : ℕ) . 0 < k ⟶ (∃(j : X → ℕ) . (∀(d, e : X) . i(d) < i(e) ↔ j(d) < j(e)) ∧ (∀(d : X) . i(d) ≠ j(d)) ∧ ¬(∃(d : X) . j(d) = 0))
~~~

**范围**　证明给每个读数加 k，命题留下的是顺序、读数变化和零不出现三项。若原论域为空，后两项没有实例。

### 1544

推论　[`noDiscreteScale`](../../PhilosophyLean/HegelLogicSystem.lean#L3850)

若已有一对前后可比，且任意前后可比者之间总还有一级，则不存在让每次严格比较都变成严格增加的自然数编号。

~~~text
∀(X : 𝒰) (lt : X → X → Prop) . (∃(d, e : X) . lt(d, e)) ⟶ (∀(d, e : X) . lt(d, e) ⟶ (∃(c : X) . lt(d, c) ∧ lt(c, e))) ⟶ ¬(∃(i : X → ℕ) . ∀(d, e : X) . lt(d, e) ⟶ i(d) < i(e))
~~~

**范围**　只要求保留比较的一个方向。原文诸强度的连续关系不能不加说明就套用离散刻度。

### 1545

推论　[`degreeNotSum`](../../PhilosophyLean/HegelLogicSystem.lean#L3826)

两套逐级无缺的同序标尺在第一级以上给出同一度数，而从第一级到本级的各个度数相加严格超过它。

~~~text
∀(X : 𝒰) (lt : X → X → Prop) (i, j : X → ℕ) . scale(lt, i) ⟶ scale(lt, j) ⟶ (∀(d : X) . 0 < i(d) ⟶ i(d) + 1 = j(d) + 1 ∧ j(d) + 1 < totalRanks(i(d) + 1))
~~~

**范围**　如第二十度，比较的是二十和一至二十的总和。第一级时没有严格超出。

## 物质部分的多少与充满空间的力的程度

[GW 11，135–136 页](<https://hegel.idealismedition.com/text?work=gw-11#page-150>)

> Grad der raumerfüllenden Kraft

同一量有两种表现。物质以一定空间里的部分多少来讲，或以充满空间的力的程度来讲，数量的对应和解释的根据各须论证。

### 1546

推论　[`twoForms`](../../PhilosophyLean/HegelLogicSystem.lean#L3869)

若外延份数全为正且每个正整数都出现，大小恰合度的顺序，又有逐级无缺的标尺，则份数恰为标尺编号加一。

~~~text
∀(X : 𝒰) (many : X → ℕ) (lt : X → X → Prop) (i : X → ℕ) . (∀(d : X) . 0 < many(d)) ⟶ (∀(n : ℕ) . ∃(d : X) . many(d) = n + 1) ⟶ (∀(d, e : X) . lt(d, e) ↔ many(d) < many(e)) ⟶ scale(lt, i) ⟶ (∀(d : X) . many(d) = i(d) + 1)
~~~

**范围**　要比较两套满刻度的离散表示。现实中只有少数读数，就可能有许多种换算。

### 1547

反例　[`missingExplanation`](../../PhilosophyLean/HegelLogicSystem.lean#L3891)

在非空论域上，任给一套自然数读数，给各对象另配真假标记而让原读数忽略这个标记，总能选出第二套读数。两套读数对任意两个带标记的对象作出相同的等值比较，但把两套读数同时给出，仍无法对所有对象复原标记。

~~~text
∀(X : 𝒰) (d : X → ℕ) (x : X) . ∃(e : X × 𝔹 → ℕ) . (∀(a, b : X × 𝔹) . comparisons(λ(z : X × 𝔹) . d(π₁(z)), a, b) ↔ comparisons(e, a, b)) ∧ ¬(∃(recover : ℕ → ℕ → 𝔹) . ∀(z : X × 𝔹) . recover(d(π₁(z)), e(z)) = π₂(z))
~~~

**范围**　在同一对象上特意允许两种说明。数量没有决定该标记，未裁定关于物质的哪种说明成立。

## 温度和温度计的长度

[GW 11，136–137 页](<https://hegel.idealismedition.com/text?work=gw-11#page-151>)

> des Quecksilbers im Thermometer

将圆周分成若干度的计量与温度的度数不能一概处理。这里再把热感、温度和水银柱的伸长分开，用能否读回强度来检验外延标志。

### 1548

例证　[`offsetAndAddition`](../../PhilosophyLean/HegelLogicSystem.lean#L3903)

任给自然数单位值和正的偏移量，都可另取一种读数。对任意两份数，新读数和原测量给出的严格大小比较相同。原测量在两份数相加时可加，新读数对每一对份数都不满足加法等式。

~~~text
∀(unit, offset : ℕ) . 0 < offset ⟶ (∃(v : ℕ → ℕ) . (∀(a, b : ℕ) . measured(unit, a) < measured(unit, b) ↔ v(a) < v(b)) ∧ (∀(a, b : ℕ) . measured(unit, a + b) = measured(unit, a) + measured(unit, b) ∧ v(a + b) ≠ v(a) + v(b)))
~~~

**范围**　证明把原读数平移给定偏移量。两次分别读数会多算一次偏移。式中只要求新读数具有所列两项性质。原单位值可为零。

### 1549

推论　[`readIndicator`](../../PhilosophyLean/HegelLogicSystem.lean#L3919)

能从实际出现的每个外延值读回度数，恰在任意较低和较高度数对应的外延值有别时。

~~~text
∀(X : 𝒰) (degree, extent : X → ℕ) . (∃(read : {e : ℕ | ∃(x : X) . extent(x) = e} → ℕ) . ∀(x : X) . read(achieved(extent, x)) = degree(x)) ↔ (∀(x, y : X) . degree(x) < degree(y) ⟶ extent(x) ≠ extent(y))
~~~

**范围**　并不要求水银柱随温度严格上升。只要求不同度数不共用读数，利用自然数可比。

**相关校读证明**　[WdL.checkingNeighbours](../companion/WdL.md#s8)

## 定量由别的量规定与定量自身的改变

[GW 11，137–139 页](<https://hegel.idealismedition.com/text?work=gw-11#page-152>)

> sie muß sich verändern

定量须借别的量才有所规定，黑格尔由此谈到它自身必须改变。若将这句话读成时间上一定变动，就要说明何种展开才获准。

### 1550

反例　[`dependenceAndChange`](../../PhilosophyLean/HegelLogicSystem.lean#L3935)

可以每一级都由哪些级低于它来唯一确定，每级都许可升高，却从每级也都有一条合法历程一直不变。

~~~text
∃(R : ℕ → ℕ → Prop) . (∀(n, m : ℕ) . (∀(k : ℕ) . k < n ↔ k < m) ↔ n = m) ∧ (∀(n : ℕ) . ∃(m : ℕ) . n < m ∧ R(n, m)) ∧ (∀(n : ℕ) . ∃(path : ℕ → ℕ) . path(0) = n ∧ (∀(k : ℕ) . R(path(k), path(k + 1))) ∧ (∀(k : ℕ) . path(k) = n))
~~~

**范围**　规则另许停留。这个读法检验从依存到必然时间变化的推论，未排除范畴的内在过渡。

### 1551

反例　[`alternatingLimits`](../../PhilosophyLean/HegelLogicSystem.lean#L3954)

有一个序列每一步都变，每两步复原，且每一项都不超过二。

~~~text
∃(f : ℕ → ℕ) . (∀(n : ℕ) . f(n) ≠ f(n + 1)) ∧ (∀(n : ℕ) . f(n + 2) = f(n)) ∧ (∀(n : ℕ) . f(n) ≤ 2)
~~~

**范围**　一和二交替。逐次变成另一个定量，还不能保证越出任意大界限。

## 给定的界限与一切界限

[GW 11，139–141 页](<https://hegel.idealismedition.com/text?work=gw-11#page-153>)

> eine weitere Bestimmung dieser Veränderung

越出一个定量后达到的仍是定量。把界限和彼岸的角色与每一次的新界限分别记下，问无穷进展的量词怎样排列。

### 1552

推论　[`furtherAndFinal`](../../PhilosophyLean/HegelLogicSystem.lean#L3962)

从任一编号开始，每个给定上界都可经若干轮返回本侧而超过它。但没有一次返回会超过所有上界。

~~~text
∀(n : ℕ) . (∀(bound : ℕ) . ∃(k : ℕ) . bound < π₁(walk(2 · k, ⟨n, false⟩)) ∧ π₂(walk(2 · k, ⟨n, false⟩)) = false) ∧ ¬(∃(k : ℕ) . ∀(bound : ℕ) . bound < π₁(walk(2 · k, ⟨n, false⟩)))
~~~

**范围**　轮数依界限而定。每一轮只使界限编号加一。

### 1553

推论　[`twoRoles`](../../PhilosophyLean/HegelLogicSystem.lean#L3977)

若读值两步不变，则从任一初始编号的本侧出发，走奇数步全读作初号彼侧，走正偶数步全读作初号本侧。一步也不变恰在这两个读值相等时。

~~~text
∀(D : 𝒰) (v : ℕ × 𝔹 → D) . (∀(p : ℕ × 𝔹) . v(advance(advance(p))) = v(p)) ⟶ (∀(n, k : ℕ) . v(walk(2 · k + 1, ⟨n, false⟩)) = v(⟨0, true⟩) ∧ v(walk(2 · k + 2, ⟨n, false⟩)) = v(⟨0, false⟩)) ∧ ((∀(p : ℕ × 𝔹) . v(advance(p)) = v(p)) ↔ v(⟨0, true⟩) = v(⟨0, false⟩))
~~~

**范围**　只保留角色可以略去编号。两种角色本身仍可能同值。

## 把无限大或无限小设成一个量

[GW 11，141–142 页](<https://hegel.idealismedition.com/text?work=gw-11#page-155>)

> ein Unendlichgroßes oder Unendlichkleines

定量被不断越过，越出本身又被说成有定大小的量，于是它也落回可以越过的系列中。以下只在正的整数比中检查。

### 1554

推论　[`neitherExtreme`](../../PhilosophyLean/HegelLogicSystem.lean#L4002)

每个分子分母均为正的比值，都有严格更小和更大的正比值。

~~~text
∀(x : ℕ × ℕ) . proper(x) ⟶ (∃(a, b : ℕ × ℕ) . proper(a) ∧ proper(b) ∧ below(a, x) ∧ below(x, b))
~~~

**范围**　比较用交叉乘积，不要求约分。论域不含另行定义的无穷量。

### 1555

推论　[`everSmaller`](../../PhilosophyLean/HegelLogicSystem.lean#L4011)

分母依次从一增加的单位分数，每项都有更小正比值。给定任一正比值，序列到某项以后就一直小于它。

~~~text
(∀(n : ℕ) . ∃(a : ℕ × ℕ) . proper(a) ∧ below(a, ⟨1, n + 1⟩)) ∧ (∀(b : ℕ × ℕ) . proper(b) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨1, n + 1⟩, b)))
~~~

**范围**　阈值可随所给比值变。没有取出一个同时小于全部正比值的正项。

## 数目累积与天文学的规律

[GW 11，142–144 页，附注一](<https://hegel.idealismedition.com/text?work=gw-11#page-158>)

> Maaßverhältnisse und der Gesetze

黑格尔先引康德和哈勒写层层增大的数，再指出天文学中的比例与规律使人看见另一种无限。以下在增长的系列里追踪能够保持的比例关系。

### 1556

例证　[`growthWithoutLaw`](../../PhilosophyLean/HegelLogicSystem.lean#L4031)

有三个逐步严格增长的序列，第二与第一之比跨所有项相同，第三与第一之比每步都变。

~~~text
∃(a, b, c : ℕ → ℕ) . (∀(n : ℕ) . a(n) < a(n + 1) ∧ b(n) < b(n + 1) ∧ c(n) < c(n + 1)) ∧ (∀(n, m : ℕ) . sameRatio(⟨b(n), a(n)⟩, ⟨b(m), a(m)⟩)) ∧ (∀(n : ℕ) . ¬sameRatio(⟨c(n), a(n)⟩, ⟨c(n + 1), a(n + 1)⟩))
~~~

**范围**　三列分别取序号加一、它的两倍和它再加一。变比的例子也有规律，不能把题名理解成全然无规律。

## 意志与道德法则的完全相合

[GW 11，144–146 页，参《实践理性批判》AA V 122–123](<https://hegel.idealismedition.com/text?work=gw-11#page-159>)

> die völlige Angemessenheit des Willens

黑格尔在无穷进展的批评中谈到意志与道德法则的完全相合。以下把进展暂读成逐项达到要求，检验逐项达到和在同一时刻达到全体之间的关系。

### 1557

例证　[`wholeAndMoment`](../../PhilosophyLean/HegelLogicSystem.lean#L4049)

每项要求都能从某时起一直满足，每一步仍有新满足的一项，且没有一个时刻全部同时满足。

~~~text
∃(done : ℕ → ℕ → Prop) . (∀(k : ℕ) . ∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ done(m, k)) ∧ (∀(n : ℕ) . ∃(k : ℕ) . ¬done(n, k) ∧ done(n + 1, k)) ∧ ¬(∃(n : ℕ) . ∀(k : ℕ) . done(n, k))
~~~

**范围**　以可数清单表示诸要求是补设。没有把道德法则分割为清单，也未处理康德关于无限者如何看这一历程的论述。

## 只用量的差别说对立

[GW 11，146–147 页](<https://hegel.idealismedition.com/text?work=gw-11#page-160>)

> nur den quantitativen Unterschied

把对立的双方看作本质相同、只在分量上有别，还须分清总量和各自的分量。下例只记录总和。

### 1558

反例　[`oppositeDominance`](../../PhilosophyLean/HegelLogicSystem.lean#L4060)

任给下界，可取两组正数对，总和相同且超出下界，第一组前项占优，第二组前项不占优。所以无法仅看总和普遍判定前项占优。

~~~text
∀(k : ℕ) . ∃(a, b : ℕ × ℕ) . proper(a) ∧ proper(b) ∧ k < π₁(a) + π₂(a) ∧ π₁(a) + π₂(a) = π₁(b) + π₂(b) ∧ Limit(λ(p : ℕ × ℕ) . π₂(p) < π₁(p), a, b) ∧ ¬(∃(decideBySum : ℕ → Prop) . ∀(p : ℕ × ℕ) . proper(p) ⟶ (decideBySum(π₁(p) + π₂(p)) ↔ π₂(p) < π₁(p)))
~~~

**范围**　见证交换了两数，证明文本只要求后一组不占优。若保留分项资料，结论会不同。

## 把当下看成时间系列的界限

[GW 11，147–149 页，康德第一二律背反正题](<https://hegel.idealismedition.com/text?work=gw-11#page-161>)

> Unbegrenztheit der Welt in Zeit und Raum

把现在以前的整个系列看成已流逝完成，把同时存在的空间部分也交给相继的综合。黑格尔问现在这个点究竟给了时间本身怎样的界限。

### 1559

例证　[`relativeNow`](../../PhilosophyLean/HegelLogicSystem.lean#L4081)

在整数时间线上，当下恰是两侧的共同点，两侧合起来无遗漏。任一点之前还有更早点且可取在当下以前或当下，整条线没有最早点。

~~~text
∀(now : ℤ) . (∀(t : ℤ) . t ≤ now ∧ now ≤ t ↔ t = now) ∧ (∀(t : ℤ) . t ≤ now ∨ now ≤ t) ∧ (∀(t : ℤ) . ∃(u : ℤ) . u < t ∧ u ≤ now) ∧ ¬(∃(t : ℤ) . ∀(u : ℤ) . t ≤ u)
~~~

**范围**　给过去一个终点不必给全时间一个起点。离散的整数只是检验这一推断。

### 1560

推论　[`earlierOutside`](../../PhilosophyLean/HegelLogicSystem.lean#L4097)

在传递、无自返、任意两项可比较且每项都有更早者的次序中，任一非空有限表外都有早于表内全部各项的一项。

~~~text
∀(X : 𝒰) (lt : X → X → Prop) . (∀(a, b, c : X) . lt(a, b) ⟶ lt(b, c) ⟶ lt(a, c)) ⟶ (∀(x : X) . ¬lt(x, x)) ⟶ (∀(x : X) . ∃(y : X) . lt(y, x)) ⟶ (∀(x, y : X) . lt(x, y) ∨ x = y ∨ lt(y, x)) ⟶ (∀(x : X) (xs : List(X)) . ∃(y : X) . (∀(z : X) . z ∈ x ∷ xs ⟶ lt(y, z)) ∧ ¬(y ∈ x ∷ xs))
~~~

**范围**　不需指定现在，表的排列和重复都无妨。所证限于有限列举。

### 1561

推论　[`synthesisNeedsFirst`](../../PhilosophyLean/HegelLogicSystem.lean#L4130)

传递、无自返且可比较时，若某项以前的所有项都能放进一张有限表，整个次序中便有一个再无更早者的首项。

~~~text
∀(X : 𝒰) (lt : X → X → Prop) . (∀(a, b, c : X) . lt(a, b) ⟶ lt(b, c) ⟶ lt(a, c)) ⟶ (∀(x : X) . ¬lt(x, x)) ⟶ (∀(x, y : X) . lt(x, y) ∨ x = y ∨ lt(y, x)) ⟶ (∀(x : X) . (∃(xs : List(X)) . ∀(y : X) . lt(y, x) ⟶ y ∈ xs) ⟶ (∃(first : X) . ¬(∃(y : X) . lt(y, first))))
~~~

**范围**　明确加了有限列尽。一段时间已经过去是否意味着有这样的表，正是要查的前提。

### 1562

反例　[`coexistWithoutList`](../../PhilosophyLean/HegelLogicSystem.lean#L4145)

可以全部自然数所标的项同时在场，却没有一张有限表能列尽在场者。

~~~text
∃(present : ℕ → Prop) . (∀(z : ℕ) . present(z)) ∧ ¬(∃(xs : List(ℕ)) . ∀(z : ℕ) . present(z) ⟶ z ∈ xs)
~~~

**范围**　在场谓词取全体。只说明同时在场不蕴含有限列举，未由此推断世界事实上无限。

## 空时间中各部分的无区别

[GW 11，149 页，反题的时间论证](<https://hegel.idealismedition.com/text?work=gw-11#page-163>)

> in einer leeren Zeit

空时间中的各部分都没有区别发生与不发生的条件。若要从中决定唯一的开端，给出的资料须让这一部分与其他部分有别。

### 1563

推论　[`noSelection`](../../PhilosophyLean/HegelLogicSystem.lean#L4159)

若任意两处条件逐项相同，发生与否又只依据这些条件，且至少有两处，则不可能恰有一处发生。

~~~text
∀(X, D : 𝒰) (facts : X → D → Prop) (arise : X → Prop) . (∀(a, b : X) . SameContent(facts(a), facts(b))) ⟶ ByContent(facts, arise) ⟶ (∃(a, b : X) . a ≠ b) ⟶ ¬(∃(a : X) . arise(a) ∧ (∀(b : X) . arise(b) ⟶ b = a))
~~~

**范围**　处处发生和处处不发生都相容。得不出唯一开端还不足以断定没有发生。

## 有界的世界与空空间

[GW 11，149–150 页，参康德 A427、429](<https://hegel.idealismedition.com/text?work=gw-11#page-164>)

> in einem leeren Raume

若把有界的空间世界置放在空空间里，越出世界的关系已有了指向。再从这种指向走到界外有实存者，还得另立条件。

### 1564

例证　[`emptyNeighbour`](../../PhilosophyLean/HegelLogicSystem.lean#L4171)

可以一处有物、一处空，两处相邻，相邻对称且没有自身相邻。由有物处沿相邻走便不保证仍有物。

~~~text
∃(full : 𝔹 → Prop) (r : 𝔹 → 𝔹 → Prop) . Limit(full, true, false) ∧ r(true, false) ∧ (∀(a, b : 𝔹) . r(a, b) ↔ r(b, a)) ∧ (∀(a : 𝔹) . ¬r(a, a)) ∧ ¬(∀(a, b : 𝔹) . full(a) ⟶ r(a, b) ⟶ full(b))
~~~

**范围**　关系两端取区域。若改作实存对象的关系，就已更换论域。

## 经验回溯的规则与已经检查的有限段

[GW 11，150 页，参康德 A506–507、518–523](<https://hegel.idealismedition.com/text?work=gw-11#page-164>)

> Die Auflösung dieser Antinomien

黑格尔批评把矛盾归给进行直观的意识。康德关于经验回溯的规则则指示应当继续。以下只取已经检查的有限段，检验由此推出规则一直有效的限度。

### 1565

反例　[`regressRule`](../../PhilosophyLean/HegelLogicSystem.lean#L4183)

任给有限长度，可有两串记录在此前全部相合，一串处处通行且无末项，另一串从这一长度起处处停止。

~~~text
∀(n : ℕ) . ∃(a, b : ℕ → 𝔹) . (∀(k : ℕ) . k < n ⟶ a(k) = b(k)) ∧ (∀(k : ℕ) . a(k) = true) ∧ (∀(k : ℕ) . n ≤ k ⟶ b(k) = false) ∧ ¬(∃(last : ℕ) . ∀(k : ℕ) . a(k) = true ⟶ k ≤ last)
~~~

**范围**　两串同样符合已看过的结果，未必同样符合回溯的规则。未从有限检查反驳规则。

## 量越出给定数值时保留的比

[GW 11，150–153 页](<https://hegel.idealismedition.com/text?work=gw-11#page-165>)

> Die Wahrheit des unendlichen Progresses

黑格尔讨论量和它的彼岸在一并被扬弃时的统一。先试让两项量同比变化，看在这种外在变化中能否保留比的规定。

### 1566

推论　[`proportionalReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L4200)

任取正整数对，两项同乘大于一的自然数，仍都为正且各自变大，原比不变。

~~~text
∀(x : ℕ × ℕ) . proper(x) ⟶ (∀(k : ℕ) . 1 < k ⟶ proper(enlarge(k, x)) ∧ π₁(x) < π₁(enlarge(k, x)) ∧ π₂(x) < π₂(enlarge(k, x)) ∧ sameRatio(x, enlarge(k, x)))
~~~

**范围**　用交叉相乘比较比值。同比变动是所选操作，尚未从越界本身取得。

### 1567

推论　[`commonExpansion`](../../PhilosophyLean/HegelLogicSystem.lean#L4215)

两个正整数对比值相同，等价于各有一个正整数倍，使放大后的两对逐项相同。

~~~text
∀(a, b : ℕ × ℕ) . proper(a) ⟶ proper(b) ⟶ (sameRatio(a, b) ↔ (∃(k, l : ℕ) . 0 < k ∧ 0 < l ∧ enlarge(k, a) = enlarge(l, b)))
~~~

**范围**　两倍数可以不同，可以为一。不需要先把分数各自约到最简。

### 1568

推论　[`invariantReading`](../../PhilosophyLean/HegelLogicSystem.lean#L4235)

一个读值在任意正整数倍的同时放大下保持，恰在任意两个同值的正比上都读得相同时。

~~~text
∀(D : 𝒰) (v : ℕ × ℕ → D) . (∀(x : ℕ × ℕ) . proper(x) ⟶ (∀(k : ℕ) . 0 < k ⟶ v(enlarge(k, x)) = v(x))) ↔ (∀(a, b : ℕ × ℕ) . proper(a) ⟶ proper(b) ⟶ sameRatio(a, b) ⟶ v(a) = v(b))
~~~

**范围**　共同倍数连接各个表示。条件允许不同比值也取得相同读数。

### 1569

推论　[`ratioDiscerned`](../../PhilosophyLean/HegelLogicSystem.lean#L4249)

两个正整数对同值，恰在所有对正整数倍同时放大不变的判断都不能区分它们时。

~~~text
∀(a, b : ℕ × ℕ) . proper(a) ⟶ proper(b) ⟶ (sameRatio(a, b) ↔ (∀(p : ℕ × ℕ → Prop) . (∀(x : ℕ × ℕ) . proper(x) ⟶ (∀(k : ℕ) . 0 < k ⟶ (p(enlarge(k, x)) ↔ p(x)))) ⟶ (p(a) ↔ p(b))))
~~~

**范围**　允许拿「和这一对同值」作判断。换成某几个给定读数未必仍能判全。

## 两量相互规定与直接比所需的条件

[GW 11，153、179–182 页](<https://hegel.idealismedition.com/text?work=gw-11#page-167>)

> die Beziehung auf das andere Quantum

同另一量的关系成为此量自身的规定。把依赖、可互相恢复、保持同一个比和相加的条件逐步分开，免得在刚出现关系时就替它定下比例律。

### 1570

推论　[`otherTermMatters`](../../PhilosophyLean/HegelLogicSystem.lean#L4268)

原两项均为正，固定前项而换后项，同值恰要求后项未变。固定后项换前项也如此。

~~~text
∀(a, b, c : ℕ) . 0 < a ⟶ 0 < b ⟶ (sameRatio(⟨a, b⟩, ⟨a, c⟩) ↔ b = c) ∧ (sameRatio(⟨a, b⟩, ⟨c, b⟩) ↔ a = c)
~~~

**范围**　只核对交叉相乘的等式。新项未预设为正，等式成立才迫使它回到原值。

### 1571

反例　[`relationNotYetProportion`](../../PhilosophyLean/HegelLogicSystem.lean#L4281)

可有一个函数总使数增大且从值能唯一找回原数，输入和输出可一起超过任意界限，但在一、二两处的比不同。

~~~text
∃(f : ℕ → ℕ) . (∀(n : ℕ) . n < f(n)) ∧ (∀(n, m : ℕ) . f(n) = f(m) ↔ n = m) ∧ (∀(k : ℕ) . ∃(n : ℕ) . k < n ∧ k < f(n)) ∧ ¬sameRatio(⟨f(1), 1⟩, ⟨f(2), 2⟩)
~~~

**范围**　见证取加一。能由一边确定另一边尚未规定是恒差还是恒比。

### 1572

推论　[`additiveRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L4289)

自然数函数保持加法，恰在每个输出都等于输入 1 时的函数值乘当前输入时。

~~~text
∀(f : ℕ → ℕ) . (∀(a, b : ℕ) . f(a + b) = f(a) + f(b)) ↔ (∀(n : ℕ) . f(n) = measured(f(1), n))
~~~

**范围**　可加性另给。单位的像可以为零，要说正比的正系数还须正值。

## 结果的正确性与微积分运算的根据

[GW 11，153–155 页，数学无限附注](<https://hegel.idealismedition.com/text?work=gw-11#page-168>)

> Klarheit des Gegenstandes und der Operation

黑格尔指出，由其他途径证实结果正确，仍会留下对象和运算不清楚的困难，连方法适用的范围也难以划定。下例先查只比对部分输入的后果，再另造中间步骤彼此补偿而结果处处相同的情形。

### 1573

推论　[`testsAndReach`](../../PhilosophyLean/HegelLogicSystem.lean#L4458)

就任意一个自然数函数，若考查集合可判定，则所有在考查处同值的函数都处处同值，当且仅当每个输入都考查了。

~~~text
∀(tested : ℕ → Prop) (inst : DecidablePred(tested)) (f : ℕ → ℕ) . (∀(g : ℕ → ℕ) . (∀(x : ℕ) . tested(x) ⟶ g(x) = f(x)) ⟶ (∀(x : ℕ) . g(x) = f(x))) ↔ (∀(x : ℕ) . tested(x))
~~~

**范围**　比较范围放开到一切函数。若事先证明函数可加，只核对单位在上一条的条件下就够。

### 1574

反例　[`compensated`](../../PhilosophyLean/HegelLogicSystem.lean#L4474)

任给函数和正数，可另取一个处处不同的中间结果，使每处再减去这个数就都等于原值。

~~~text
∀(f : ℕ → ℕ) (k : ℕ) . 0 < k ⟶ (∃(g : ℕ → ℕ) . (∀(x : ℕ) . g(x) ≠ f(x)) ∧ (∀(x : ℕ) . g(x) ∸ k = f(x)))
~~~

**范围**　先加再减构造补偿。即使最终逐项相合，中间量也未必同义。没有断言历史上的算法都曾这样操作。

## 单位的倍数、量的上界与逐次综合

[GW 11，155–157 页，对读第一二律背反的说明](<https://hegel.idealismedition.com/text?work=gw-11#page-170>)

> Menge einer gegebenen Einheit

以下限于正整数单位和正分数，分别写出存在最大量、超过给定单位的若干倍、逐次综合永远不能完成所用的条件。

### 1575

推论　[`exchangeUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L4482)

每一正比值既非最大也非最小。任给两种正单位，一方的任一有限总值都可被另一方若干份超过，反向也如此，且第一方全体总值没有统一上界。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ 0 < v ⟶ (∀(x : ℕ × ℕ) . proper(x) ⟶ ¬((∀(y : ℕ × ℕ) . proper(y) ⟶ ¬below(x, y)) ∨ (∀(y : ℕ × ℕ) . proper(y) ⟶ ¬below(y, x)))) ∧ (∀(n : ℕ) . ∃(m : ℕ) . measured(u, n) < measured(v, m)) ∧ (∀(m : ℕ) . ∃(n : ℕ) . measured(v, m) < measured(u, n)) ∧ ¬(∃(k : ℕ) . ∀(n : ℕ) . measured(u, n) ≤ k)
~~~

**范围**　互相超过不要求两套读数能逐项精确换算。这些性质也未产生一个已完成的无限数。

### 1576

推论　[`scopeOfCounting`](../../PhilosophyLean/HegelLogicSystem.lean#L4501)

单位为正时，每个给定份数的总值都有更大的数，但没有一个数大于所有份数的总值。

~~~text
∀(u : ℕ) . 0 < u ⟶ (∀(n : ℕ) . ∃(i : ℕ) . measured(u, n) < i) ∧ ¬(∃(i : ℕ) . ∀(n : ℕ) . measured(u, n) < i)
~~~

**范围**　次序是对每个份数另取见证。换成一个对所有份数通用的见证就不成立。

## 七分之二的两个项与比

[GW 11，158–159 页](<https://hegel.idealismedition.com/text?work=gw-11#page-172>)

> Der Bruch 2/7

一边是数量，一边是单位，单位本身又是一个数。七和二各有自己的大小，在比中它们还共同规定同一个值。

### 1577

推论　[`seventhRepresentatives`](../../PhilosophyLean/HegelLogicSystem.lean#L4510)

分母为正时，分数与七分之二同值，恰在分子、分母分别为二和七的同一正整数倍时。

~~~text
∀(a, b : ℕ) . 0 < b ⟶ (sameRatio(⟨a, b⟩, ⟨2, 7⟩) ↔ (∃(k : ℕ) . 0 < k ∧ a = 2 · k ∧ b = 7 · k))
~~~

**范围**　用自然数精确求出所有表示，未用向下取整的商代替分数。

### 1578

推论　[`lettersAndValue`](../../PhilosophyLean/HegelLogicSystem.lean#L4521)

表示七分之二的两项可以同时超过任给界限。只看分子或只看分母，都无法在全部正整数对中判定是否此值。

~~~text
[v : ℕ × ℕ → Prop ≔ λ(x : ℕ × ℕ) . sameRatio(x, ⟨2, 7⟩)] (∀(n : ℕ) . ∃(x : ℕ × ℕ) . proper(x) ∧ n < π₁(x) ∧ n < π₂(x) ∧ v(x)) ∧ ¬(∃(p : ℕ → Prop) . ∀(x : ℕ × ℕ) . proper(x) ⟶ (p(π₁(x)) ↔ v(x))) ∧ ¬(∃(q : ℕ → Prop) . ∀(x : ℕ × ℕ) . proper(x) ⟶ (q(π₂(x)) ↔ v(x)))
~~~

**范围**　关系不随同比放大而变，单看绝对大小会遗失另一项。

## 小数省略号中的有限计算

[1812 年初印本 215 页，GW 11，159–160 页](<https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=255>)

> 0,285714

黑格尔把七分之二写为一串小数，随后讨论用逐项相加表达一个关系。把前 n 位连写的整数和余数分开记，实际差额为余数除以 (7 × 10ⁿ)。

### 1579

推论　[`decimalCycle`](../../PhilosophyLean/HegelLogicSystem.lean#L4544)

前六位为 285714，任一位置再移六位余数复原，新的数字串值等于原串乘一百万再加原余数乘一百万除以七的整数商。

~~~text
∀(n : ℕ) . digits(6) = 285714 ∧ rest(n + 6) = rest(n) ∧ digits(n + 6) = 1000000 · digits(n) + (1000000 · rest(n)) / 7
~~~

**范围**　六步循环不等于已经证明最短周期。除法只用于取十进制位。

**相关校读证明**　[WdL.leastReturn](../companion/WdL.md#s9)

### 1580

推论　[`decimalShortfall`](../../PhilosophyLean/HegelLogicSystem.lean#L4559)

七倍前 n 位整数加余数恰为二乘十的 n 次方，余数严格在零与七之间，每一有限截断都小于七分之二。

~~~text
∀(n : ℕ) . 7 · digits(n) + rest(n) = 2 · 10 ^ n ∧ 0 < rest(n) ∧ rest(n) < 7 ∧ below(⟨digits(n), 10 ^ n⟩, ⟨2, 7⟩)
~~~

**范围**　n 可为零。此处短缺的始终是有限截断，不能把它移给整个无限小数。

### 1581

推论　[`decimalPrecision`](../../PhilosophyLean/HegelLogicSystem.lean#L4580)

任给正有理容差，从某位起所有截断的精确差额都小于该容差，且各截断仍不同于七分之二。

~~~text
∀(e : ℕ × ℕ) . proper(e) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨rest(n), 7 · 10 ^ n⟩, e) ∧ ¬sameRatio(⟨digits(n), 10 ^ n⟩, ⟨2, 7⟩))
~~~

**范围**　开始位随容差而取。任意精度可以达到，等号不落在某个有限位上。

### 1582

推论　[`allDigits`](../../PhilosophyLean/HegelLogicSystem.lean#L4600)

自然数分子、正分母给出的数，同时落在每一串前缀规定的左闭右开区间中，恰当且仅当与七分之二同值。

~~~text
∀(a, b : ℕ) . 0 < b ⟶ (fitsDigits(a, b) ↔ sameRatio(⟨a, b⟩, ⟨2, 7⟩))
~~~

**范围**　同取全部约束已经唯一确定一个有理值。论域不含任意实数和选择其他尾数表示的规则。

## 把几何级数写作一个分式

[GW 11，159、161 页](<https://hegel.idealismedition.com/text?work=gw-11#page-173>)

> als 1 + a + a²

黑格尔在小数旁紧接着写出几何级数。有限恒等式、可用分式表示、按部分和收敛，需要各自检查。

### 1583

推论　[`finitePowers`](../../PhilosophyLean/HegelLogicSystem.lean#L4649)

从零次幂起取 n 项之和，再加 n 次幂，等于一加原和乘公比。

~~~text
∀(a, n : ℕ) . partialPowers(a, n) + a ^ n = 1 + a · partialPowers(a, n)
~~~

**范围**　公比在此为自然数。恒等式不需要收敛假设，也没有把末项删去。

### 1584

例证　[`summationLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L4656)

公比二时，前 n 项和加一等于二的 n 次方，部分和无上界。另有二分之一可在某次十进制截断中精确写出。

~~~text
(∀(n : ℕ) . partialPowers(2, n) + 1 = 2 ^ n) ∧ (∀(b : ℕ) . ∃(n : ℕ) . b < partialPowers(2, n)) ∧ (∃(n : ℕ) . sameRatio(⟨(1 · 10 ^ n) / 2, 10 ^ n⟩, ⟨1, 2⟩))
~~~

**范围**　两个例子分属不同表达式。形式上的分式记法无法保证收敛，七分之二的截不断也不适用于所有分数。

## 不等的两圆之间有界却不能以数穷尽的差别

[GW 11，161–163 页，对读斯宾诺莎 1677 年《遗著》书信 XXIX，469 页](<https://hegel.idealismedition.com/text?work=gw-11#page-176>)

> zwischen zwey ungleichen Kreisen

两个圆有大小、彼此不接触又不同心。黑格尔引用斯宾诺莎来追问为何有最大、最小仍不能以数穷尽。原信还提到取其中很小一部分也如此。图和不同量法见版本对读。

### 1585

例证　[`twoCircles`](../../PhilosophyLean/HegelLogicSystem.lean#L4681)

外圆心取原点、半径四，内圆心取 (2,0)、半径一。指定的有理点在内圆上，它到原点的距离平方等于 (n²+9)/(n²+1)，严格在一和十六之间。

~~~text
∀(n : ℕ) . [x : ℕ ≔ n · n + 3] [y : ℕ ≔ 2 · n] [d : ℕ ≔ n · n + 1] innerPoint(x, y, d) ∧ sameRatio(⟨x · x + y · y, d · d⟩, radial(n)) ∧ below(⟨1, 1⟩, radial(n)) ∧ below(radial(n), ⟨16, 1⟩)
~~~

**范围**　这个量先取内圆点到外圆心。补证另从内圆心发射线取两圆间宽度并检验端点。数值都由项目选定。

**相关校读证明**　[WdL.widthBounds](../companion/WdL.md#s12) · [WdL.outerFamily](../companion/WdL.md#s13)

### 1586

推论　[`unequalRadii`](../../PhilosophyLean/HegelLogicSystem.lean#L4702)

任取自然数 m \< n，从指定的内圆点到外圆心，序号 n 的距离平方 (n²+9)/(n²+1) 严格小于序号 m 的距离平方 (m²+9)/(m²+1)。

~~~text
∀(m, n : ℕ) . m < n ⟶ below(radial(n), radial(m))
~~~

**范围**　因此同一界内有无穷多个不同读数。补证给出在最窄端任意小邻域中依然可分的另一族，不声称列尽一切点。

**相关校读证明**　[WdL.separateWidths](../companion/WdL.md#s14) · [WdL.widthTest](../companion/WdL.md#s15) · [WdL.nearNarrowEnd](../companion/WdL.md#s16) · [WdL.endDistance](../companion/WdL.md#s17)

## 曲线中 y² 与 x 的比固定而 y 与 x 的比可变

[GW 11，163–164 页](<https://hegel.idealismedition.com/text?work=gw-11#page-177>)

> y²/x = p

从七分之二过渡到曲线，固定的可以是一个量与另一个量的平方之比，两个量本身的比却随取值而变。原文说给定 x，y 也取得一个定值，要看所取的数域和分支。

### 1587

推论　[`changingRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L4715)

同一参数下满足 y² = px 的两组正整数解，横纵坐标的直接比相等，恰当且仅当两组坐标相同。

~~~text
∀(p : ℕ) (a, b : ℕ × ℕ) . proper(a) ⟶ proper(b) ⟶ parabola(p, a) ⟶ parabola(p, b) ⟶ (sameRatio(a, b) ↔ a = b)
~~~

**范围**　固定的是平方与横坐标之比。直接比相同的反推用正值消去，不能把原点当普通比。

### 1588

例证　[`branchCondition`](../../PhilosophyLean/HegelLogicSystem.lean#L4734)

p 为正整数时，(pn²,pn) 对正 n 都给正解。自然数域给定 x 至多有一个 y，p 为一、x 为二时没有。在整数域却有两个不同的数平方都是四。

~~~text
∀(p : ℕ) . 0 < p ⟶ (∀(n : ℕ) . 0 < n ⟶ proper(⟨p · (n · n), p · n⟩) ∧ parabola(p, ⟨p · (n · n), p · n⟩)) ∧ (∀(x, y, z : ℕ) . parabola(p, ⟨x, y⟩) ⟶ parabola(p, ⟨x, z⟩) ⟶ y = z) ∧ ¬(∃(y : ℕ) . parabola(1, ⟨2, y⟩)) ∧ (∃(y, z : ℤ) . y ≠ z ∧ y · y = 4 ∧ z · z = 4)
~~~

**范围**　存在性、单值性和取哪一支必须分说。若容许任意实数，也须解释符号的选择。

### 1589

例证　[`lineAndOffset`](../../PhilosophyLean/HegelLogicSystem.lean#L4761)

任给自然数 a，在直线 y = ax 上任取两个自然数输入，直接比的交叉乘积相等。另有一个从自然数到自然数的函数 f，输出相同恰好当输入相同。f(1) 与一的比不同于 f(2) 与二的比，也找不到固定自然数 p 让每个正整数 n 都满足 f(n)² = pn。

~~~text
∀(a : ℕ) . (∀(x, y : ℕ) . sameRatio(⟨x, a · x⟩, ⟨y, a · y⟩)) ∧ (∃(f : ℕ → ℕ) . (∀(n, m : ℕ) . f(n) = f(m) ↔ n = m) ∧ ¬sameRatio(⟨f(1), 1⟩, ⟨f(2), 2⟩) ∧ ¬(∃(p : ℕ) . ∀(n : ℕ) . 0 < n ⟶ parabola(p, ⟨n, f(n)⟩)))
~~~

**范围**　后一个见证是加一。前一项包括零，只写乘积等式，此处未给零比零定义商。

## 牛顿所说两量藉以消逝的比

[GW 11，165–167 页，黑格尔转述牛顿](<https://hegel.idealismedition.com/text?work=gw-11#page-180>)

> quacum evanescunt

黑格尔在这里转述牛顿对最后比的说明。下例取 x = y²，给 y 一个正的有理增量 1/d，检验两个增量同时趋小而差商趋于确定值的情形。

### 1590

推论　[`squareSecant`](../../PhilosophyLean/HegelLogicSystem.lean#L4786)

令 d 为序号加一。平方差展开后分子为 2yd+1，约去共同因子得到差商 (2yd+1)/d。它严格大于 2y 且随序号逐次减小。

~~~text
∀(y, n : ℕ) . [d : ℕ ≔ n + 1] (y · d + 1) · (y · d + 1) = (y · d) · (y · d) + π₁(secant(y, n)) ∧ sameRatio(⟨π₁(secant(y, n)) · d, d · d⟩, secant(y, n)) ∧ below(⟨2 · y, 1⟩, secant(y, n)) ∧ below(secant(y, n + 1), secant(y, n))
~~~

**范围**　先同乘分母的平方再比较整数。取的是单侧特定步长，没有代入零步长。

### 1591

推论　[`disappearingPair`](../../PhilosophyLean/HegelLogicSystem.lean#L4803)

该差商从上侧逼近 2y。任给一个正有理界，两个增量从同一步以后都小于它。

~~~text
∀(y : ℕ) . upperApproach(secant(y), ⟨2 · y, 1⟩) ∧ (∀(b : ℕ × ℕ) . proper(b) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨1, n + 1⟩, b) ∧ below(⟨π₁(secant(y, n)), (n + 1) · (n + 1)⟩, b)))
~~~

**范围**　差商逼近采用任给精度后最终满足的条件，终比是有理判准的目标。两个增量可任意小不表示二者相消成零。

### 1592

推论　[`uniqueApproach`](../../PhilosophyLean/HegelLogicSystem.lean#L4823)

同一列自然数对若依从上方逼近的条件趋向两个自然数对，则这两个目标的交叉乘积相等。

~~~text
∀(r : ℕ → ℕ × ℕ) (p, q : ℕ × ℕ) . upperApproach(r, p) ⟶ upperApproach(r, q) ⟶ sameRatio(p, q)
~~~

**范围**　目标分母为正。唯一性是所表示的比值唯一，分子分母的写法仍可不同。

## 一粒沙的差别与数学上的精确

[GW 11，168–169 页](<https://hegel.idealismedition.com/text?work=gw-11#page-182>)

> ein Sandkörnchen

风从山顶吹走一粒沙，量山高的人照样可以说量得准确。黑格尔借此把日常测量所容许的误差和微积分要说明的步骤区分开。

### 1593

例证　[`grainAtBoundary`](../../PhilosophyLean/HegelLogicSystem.lean#L4870)

分组宽度 k 大于一，任给下界 n，可取更大的高度 k(n+1)。添一确有改变而整数分组不变，减一却改了组。

~~~text
∀(k, n : ℕ) . 1 < k ⟶ ([base : ℕ ≔ k · (n + 1)] n < base ∧ base ≠ base + 1 ∧ base / k = (base + 1) / k ∧ (base ∸ 1) / k ≠ base / k)
~~~

**范围**　从边界往哪边动很要紧。分组内数值有差而仪器未显出，不能据此删去任意小项。

## 把消逝的两项都写作零

[GW 11，165、169–170 页，欧拉段](<https://hegel.idealismedition.com/text?work=gw-11#page-184>)

> nur Nullen wären

黑格尔问把两项拆出关系、只当量看时的零，还能不能代表它们在微分系数中的职分。

### 1594

反例　[`zeroAndMoment`](../../PhilosophyLean/HegelLogicSystem.lean#L4852)

零对 (0,0) 与任意自然数对都符合交叉乘积等式。平方关系在 1 和 2 处的差商却没有共同的从上方逼近的终比。也没有一种给数对取自然数值的办法，使对所有自然数 a 和正整数 b，(a·0,b·0) 的读值乘 b 都等于 a。

~~~text
(∀(p : ℕ × ℕ) . sameRatio(⟨0, 0⟩, p)) ∧ ¬(∃(p : ℕ × ℕ) . upperApproach(secant(1), p) ∧ upperApproach(secant(2), p)) ∧ ¬(∃(value : ℕ × ℕ → ℕ) . ∀(a, b : ℕ) . 0 < b ⟶ value(⟨a · 0, b · 0⟩) · b = a)
~~~

**范围**　最后一点单看自然数值域显得过弱，证明实际只需二比一和四比一。中项若有正分母，补证可恢复交叉相等的传递性。

**相关校读证明**　[WdL.middleDenominator](../companion/WdL.md#s10)

## 不同值的重合与一阶项的取出

[GW 11，170–172 页，朗登及有关算法的讨论](<https://hegel.idealismedition.com/text?work=gw-11#page-185>)

> zuerst verschiedene Werthe

先用两个不同的值，后来令其重合。为查明保留一阶项所需的条件，以下另立一个代数判准。每个自然数步长 h 下，增量须恰写成 hd + h²r，余项系数 r 可随步长变动且是自然数。

### 1595

推论　[`firstUnique`](../../PhilosophyLean/HegelLogicSystem.lean#L4888)

同一函数同一点若有两个满足此判准的系数，二者相等。

~~~text
∀(f : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(f, x, e) ⟶ d = e
~~~

**范围**　取比两个候选都大的步长，比较除以步长的余数。用大步长也能证唯一，表明这是整系数判准，和实函数局部极限有别。

### 1596

反例　[`coincidingValues`](../../PhilosophyLean/HegelLogicSystem.lean#L4943)

平方差的交叉相乘恒等式处处成立。可取另一规则在两数不同时给两者之和，在每个正数与自身重合时却不给两倍。

~~~text
(∀(u, v : ℕ) . (u + v) · u + v · v = u · u + (u + v) · v) ∧ (∃(q : ℕ → ℕ → ℕ) . (∀(u, v : ℕ) . u ≠ v ⟶ q(u, v) = u + v) ∧ (∀(u : ℕ) . 0 < u ⟶ q(u, u) ≠ u + u))
~~~

**范围**　异点规则未决定重合处的延拓。要取连续延拓或多项式延拓须再给条件。

### 1597

推论　[`firstSum`](../../PhilosophyLean/HegelLogicSystem.lean#L4903)

两函数在同一点各有一阶系数，则两函数之和的一阶系数为原系数之和。

~~~text
∀(f, g : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(g, x, e) ⟶ first(λ(u : ℕ) . f(u) + g(u), x, d + e)
~~~

**范围**　余项也能逐项相加。这里按前述代数判准验证算法，未直接把微分记号解释为各自独立的数。

### 1598

推论　[`firstProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L4915)

两函数在同一点各有一阶系数 d、e，则积的一阶系数为第二个函数在该点的值乘 d 加第一个函数的值乘 e。

~~~text
∀(f, g : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(g, x, e) ⟶ first(λ(u : ℕ) . f(u) · g(u), x, g(x) · d + f(x) · e)
~~~

**范围**　保留全部乘积项。两个增量的乘积归于 h² 的倍数。

### 1599

推论　[`firstComposition`](../../PhilosophyLean/HegelLogicSystem.lean#L4928)

内函数在 x 的一阶系数为 d，外函数在内函数取值处的一阶系数为 e，则复合函数在 x 的一阶系数为 de。

~~~text
∀(f, g : ℕ → ℕ) (x, d, e : ℕ) . first(f, x, d) ⟶ first(g, f(x), e) ⟶ first(λ(u : ℕ) . g(f(u)), x, d · e)
~~~

**范围**　外函数用的步长是内函数的整个增量。在自然数模型中这个增量能由非负数表示。

## 牛顿的长方形与黑格尔质疑的等式

[1812 年本 237–238 页，GW 11，172–173 页，参牛顿《原理》第二卷引理二例一](<https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=277>)

> Aber es ist unrichtig

初印本第 237 页末说下一句不正确，反对的等式排在 238 页首。牛顿先说明矩不能当有限小块，再取中点两侧的乘积差。详见版本对读。

### 1600

推论　[`centeredProduct`](../../PhilosophyLean/HegelLogicSystem.lean#L4955)

以 x、y 为中点各加减半个增量，乘积之差同乘四得 4(ya+xb)。若从 x、y 向前各增 a、b 再作差，同乘四会多出 4ab。两值相等恰要求至少一增量为零。

~~~text
∀(x, y, a, b : ℤ) . [mid : ℤ ≔ (2 · x + a) · (2 · y + b) − (2 · x − a) · (2 · y − b)] [forward : ℤ ≔ (x + a) · (y + b) − x · y] mid = 4 · (y · a + x · b) ∧ 4 · forward = mid + 4 · (a · b) ∧ (mid = 4 · forward ↔ a = 0 ∨ b = 0)
~~~

**范围**　按有限整数差验算。补证将中点移到两端的中间，保持端点相同则差恒等。原式不能冒充牛顿亲自写下的第二个等号。

**相关校读证明**　[WdL.sameEndpoints](../companion/WdL.md#s11)

### 1601

推论　[`sameLinearPart`](../../PhilosophyLean/HegelLogicSystem.lean#L4969)

若两增量是 ha、hb，前向乘积等于原积加 h(ya+xb) 再加 h²ab。整个乘积与只保留线性增量的函数在零处一阶系数相同。

~~~text
∀(x, y, a, b : ℕ) . [k : ℕ ≔ y · a + x · b] first(λ(h : ℕ) . (x + h · a) · (y + h · b), 0, k) ∧ first(λ(h : ℕ) . h · k, 0, k) ∧ (∀(h : ℕ) . (x + h · a) · (y + h · b) = (x · y + h · k) + (h · h) · (a · b))
~~~

**范围**　这里改在自然数多项式上取系数。有限差不等同一阶项相同可以并存。

### 1602

例证　[`anotherOrder`](../../PhilosophyLean/HegelLogicSystem.lean#L4983)

任给起值和一阶系数，可作两个函数同时满足，后一函数恒比前者多 h²，故每个正步长处都严格更大。

~~~text
∀(x, v : ℕ) . ∃(f, g : ℕ → ℕ) . f(0) = x ∧ g(0) = x ∧ first(f, 0, v) ∧ first(g, 0, v) ∧ (∀(h : ℕ) . g(h) = f(h) + h · h) ∧ (∀(h : ℕ) . 0 < h ⟶ f(h) < g(h))
~~~

**范围**　只知道同起点、同一阶系数，还未知道更高阶差别。

## 幂的展开与首项为零的情形

[GW 11，174–175 页](<https://hegel.idealismedition.com/text?work=gw-11#page-188>)

> das erste Glied der Reihe

黑格尔指出不计余项的理由不能仅取自相对大小。下面依阶次取系数，另查在首项为零的点仍能得到的结果。

### 1603

推论　[`powerCoefficient`](../../PhilosophyLean/HegelLogicSystem.lean#L4993)

对每一正整数次幂，x 处满足代数判准的系数恰为指数乘 x 的前一次幂。

~~~text
∀(n, x, d : ℕ) . first(λ(u : ℕ) . u ^ (n + 1), x, d) ↔ d = (n + 1) · x ^ n
~~~

**范围**　由乘积公式归纳给出存在，再用唯一性。未推广到负指数或任意实数指数。

### 1604

例证　[`dominantTerm`](../../PhilosophyLean/HegelLogicSystem.lean#L5011)

取 k 大于一，1/k² 严格在零与 2/k 之间。平方在一处的一阶系数为二，在零处为零。

~~~text
∀(k : ℕ) . 1 < k ⟶ ([h2 : ℕ × ℕ ≔ ⟨1, k · k⟩] below(h2, ⟨2, k⟩) ∧ below(⟨0, k⟩, h2) ∧ first(λ(u : ℕ) . u ^ 2, 1, 2) ∧ first(λ(u : ℕ) . u ^ 2, 0, 0))
~~~

**范围**　同一二次项和一次项的大小关系会随展开点变。分数比较与自然数系数提取分别证明。

## 曲线的切线方向与有定弦的方向

[GW 11，175–177 页](<https://hegel.idealismedition.com/text?work=gw-11#page-190>)

> der Bogen

在几何应用中，弧线、切线和其他线段的量都能趋于消逝，各自留下的关系还要区别。用一条具体参数曲线检验。

### 1605

例证　[`tangentAndChord`](../../PhilosophyLean/HegelLogicSystem.lean#L5027)

曲线 (3t,4t+t²) 和直线 (3t,4t) 在零处的一阶分量同为三、四。任何正自然数参数所得的弦都没有恰好三比四的方向。一阶分量平方和为二十五，交换分量会改变比。

~~~text
[x : ℕ → ℕ ≔ λ(t : ℕ) . 3 · t] [y : ℕ → ℕ ≔ λ(t : ℕ) . 4 · t + t · t] [tangentY : ℕ → ℕ ≔ λ(t : ℕ) . 4 · t] first(x, 0, 3) ∧ first(y, 0, 4) ∧ first(tangentY, 0, 4) ∧ (∀(t : ℕ) . 0 < t ⟶ ¬sameRatio(⟨x(t), y(t)⟩, ⟨3, 4⟩)) ∧ (∀(a, b : ℕ) . first(x, 0, a) ⟶ first(y, 0, b) ⟶ a · a + b · b = 5 · 5 ∧ ¬sameRatio(⟨a, b⟩, ⟨b, a⟩))
~~~

**范围**　正参数遍历自然数。这里比较系数与有定弦，未把整个弧长替换为切线长。

### 1606

反例　[`indiscriminate`](../../PhilosophyLean/HegelLogicSystem.lean#L5050)

若一个传递关系容纳所有交叉乘积相等的数对关系，连零对也不排除，则任意两对都被它联系。

~~~text
∀(R : ℕ × ℕ → ℕ × ℕ → Prop) . (∀(a, b, c : ℕ × ℕ) . R(a, b) ⟶ R(b, c) ⟶ R(a, c)) ⟶ (∀(a, b : ℕ × ℕ) . sameRatio(a, b) ⟶ R(a, b)) ⟶ (∀(a, b : ℕ × ℕ) . R(a, b))
~~~

**范围**　零对充当共同中项。若容许的比只取正分母，证明中的这一步就不可用。

## 数学推导物理定律时已经引入的量的关系

[GW 11，178 页](<https://hegel.idealismedition.com/text?work=gw-11#page-192>)

> physische Gesetze

黑格尔考察由数学推导证明物理定律时，量的关系和关系项的质的性质在哪一步已被引入。下例分别给出平方律的式型和有限读数，检验两者能确定的内容。

### 1607

例证　[`lawAndData`](../../PhilosophyLean/HegelLogicSystem.lean#L5060)

若已取时间的平方乘常数为规律，在一时的读数足以定常数。给定任意有限时限和这样的常数，都有一张延长的表在时限加一以内符合它，却不通篇符合任何这样的平方律。

~~~text
∀(N, c : ℕ) . (∀(d : ℕ) . c · 1 ^ 2 = d · 1 ^ 2 ⟶ c = d) ∧ (∃(f : ℕ → ℕ) . (∀(t : ℕ) . t ≤ N + 1 ⟶ f(t) = c · t ^ 2) ∧ ¬(∃(d : ℕ) . ∀(t : ℕ) . f(t) = d · t ^ 2))
~~~

**范围**　只改变后续某个读数便可构造。未排除根据具体物理假设或其他理由采用这种规律。

## 比中的共同规定、单位与数目

[GW 11，179–181 页](<https://hegel.idealismedition.com/text?work=gw-11#page-194>)

> Eine gemeinschaftliche Bestimmtheit

在比中，一个量能通过另一个量被规定。把共同规定暂读为能补出另一项，可以得到多种运算。直接比还区分单位和数目在式中的位置。

### 1608

例证　[`twoCommonRules`](../../PhilosophyLean/HegelLogicSystem.lean#L5083)

给定一项，同和能相消，给定正的一项，同积也能相消。有两对正数同和不同积，也有两对正数同积不同和。

~~~text
(∀(a, b, c : ℕ) . a + b = a + c ↔ b = c) ∧ (∀(a, b, c : ℕ) . 0 < a ⟶ (a · b = a · c ↔ b = c)) ∧ (∃(a, b, c, d : ℕ) . proper(⟨a, b⟩) ∧ proper(⟨c, d⟩) ∧ a + b = c + d ∧ a · b ≠ c · d) ∧ (∃(a, b, c, d : ℕ) . proper(⟨a, b⟩) ∧ proper(⟨c, d⟩) ∧ a · b = c · d ∧ a + b ≠ c + d)
~~~

**范围**　同一已知项决定另一项，未指定所用的运算。

### 1609

推论　[`directLaw`](../../PhilosophyLean/HegelLogicSystem.lean#L5095)

自然数函数满足加法律，恰在零给零且各正自变量处函数值与自变量的比相同。

~~~text
∀(f : ℕ → ℕ) . (∀(a, b : ℕ) . f(a + b) = f(a) + f(b)) ↔ f(0) = 0 ∧ (∀(a, b : ℕ) . 0 < a ⟶ 0 < b ⟶ sameRatio(⟨f(a), a⟩, ⟨f(b), b⟩))
~~~

**范围**　由反复加一即得乘数。零点须另列，数域的选择也有作用。

### 1610

例证　[`numericalOne`](../../PhilosophyLean/HegelLogicSystem.lean#L5113)

以一为分母，同 m 比一的分子只能是 m。正分母下要用自然数分子表示七分之二，分母恰须为七的正倍数，取一不行。

~~~text
∀(m : ℕ) . (∀(a : ℕ) . sameRatio(⟨a, 1⟩, ⟨m, 1⟩) ↔ a = m) ∧ (∀(b : ℕ) . 0 < b ⟶ ((∃(a : ℕ) . sameRatio(⟨a, b⟩, ⟨2, 7⟩)) ↔ (∃(k : ℕ) . 0 < k ∧ b = 7 · k))) ∧ ¬(∃(a : ℕ) . sameRatio(⟨a, 1⟩, ⟨2, 7⟩))
~~~

**范围**　限制分子取自然数才有这道障碍。选定数值一作单位时还要说明允许怎样的数目。

### 1611

推论　[`proportionalChange`](../../PhilosophyLean/HegelLogicSystem.lean#L5131)

保持乘数 m，单位量由 u 增加正量 k，乘得的量就增加 km，恰在 m 为一时也增加 k。正单位量同乘正倍数时比不变。

~~~text
∀(u, m, k, t : ℕ) . 0 < k ⟶ measured(u + k, m) = measured(u, m) + k · m ∧ (measured(u + k, m) = measured(u, m) + k ↔ m = 1) ∧ (0 < u ⟶ 0 < t ⟶ sameRatio(⟨measured(t · u, m), t · u⟩, ⟨measured(u, m), u⟩))
~~~

**范围**　相同倍数的变化可以对应不同的绝对增量。

## 一方增多少，另一方减多少

[1812 年《逻辑学》，GW 11，181–183 页](<https://hegel.idealismedition.com/text?work=gw-11#page-196>)

> Um so viel die eine zunimmt, um so viel nimmt die andere ab

1812 年本第 253 页说等量增减。后出的第二版 GW 21，313–316 页改用积和倍数说法。依照各自的字句，把一增一减、等量转移、定积逐一分开。

### 1612

反例　[`reverseOrder`](../../PhilosophyLean/HegelLogicSystem.lean#L5150)

积为六对换两项仍成立。给定第一项至多配一个第二项，第一项增加时第二项严格减少，仍能找到这样两对数而总和不同。

~~~text
[r : ℕ → ℕ → Prop ≔ λ(a, b : ℕ) . a · b = 6] (∀(a, b : ℕ) . r(a, b) ⟶ r(b, a)) ∧ (∀(a, b, c : ℕ) . r(a, b) ⟶ r(a, c) ⟶ b = c) ∧ (∀(a, b, c, d : ℕ) . r(a, b) ⟶ r(c, d) ⟶ a < c ⟶ d < b) ∧ (∃(a, b, c, d : ℕ) . r(a, b) ∧ r(c, d) ∧ a < c ∧ a + b ≠ c + d)
~~~

**范围**　每个自然数都能配搭的要求未写入。这个反例也可用来检查第二版的读法。

**相关校读证明**　[WdL.productBoundary](../companion/WdL.md#s18)

### 1613

推论　[`conservedSum`](../../PhilosophyLean/HegelLogicSystem.lean#L5172)

两对自然数之和相等，恰在从其中一对向另一对，可以把第二项的一定数量移给第一项。

~~~text
∀(a, b, c, d : ℕ) . a + b = c + d ↔ transfer(a, b, c, d) ∨ transfer(c, d, a, b)
~~~

**范围**　两对谁作起点可互换。移零也允许，兼顾原样未动。

### 1614

推论　[`readsWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L5184)

一个取值在所有正数对间等量转移时保持不变，恰在这些数对的取值都可由总和给出。

~~~text
∀(V : 𝒰) (v : ℕ → ℕ → V) . (∀(a, b, c, d : ℕ) . proper(⟨a, b⟩) ⟶ proper(⟨c, d⟩) ⟶ transfer(a, b, c, d) ⟶ v(a, b) = v(c, d)) ↔ (∃(f : ℕ → V) . ∀(a, b : ℕ) . proper(⟨a, b⟩) ⟶ v(a, b) = f(a + b))
~~~

**范围**　同一总和用一个代表来读。不能从所得值反求唯一总和，例如恒值也合条件。

## 一项趋近全体时另一项所占的量

[GW 11，183 页](<https://hegel.idealismedition.com/text?work=gw-11#page-197>)

> dem sie sich unendlich nähern

一个量能否独自达到全体，要看全体怎样规定两项，也要看另一项还有没有量。

### 1615

例证　[`wholeAndApproach`](../../PhilosophyLean/HegelLogicSystem.lean#L5200)

总和为正整数 q 时，若第二项是正整数，第一项至少差一。改取分数 q(n+1)/(n+2)，补 q/(n+2) 得 q，第一项严格递增且小于 q，所缺终于小于任给正分数。容许零便可取到 q。

~~~text
∀(q : ℕ) . 0 < q ⟶ (∀(a, b : ℕ) . 0 < b ⟶ a + b = q ⟶ a + 1 ≤ q) ∧ (∀(n : ℕ) . q · (n + 1) + q = q · (n + 2) ∧ below(⟨q · (n + 1), n + 2⟩, ⟨q, 1⟩) ∧ below(⟨q · (n + 1), n + 2⟩, ⟨q · (n + 2), n + 3⟩)) ∧ (∀(e : ℕ × ℕ) . proper(e) ⟶ (∃(N : ℕ) . ∀(n : ℕ) . N ≤ n ⟶ below(⟨q, n + 2⟩, e))) ∧ (∃(a, b : ℕ) . a + b = q ∧ a = q)
~~~

**范围**　前后的整数量与中间的分数量须分读。后出版本改用定积，另见本条的两种补法检验。

**相关校读证明**　[WdL.noProductCeiling](../companion/WdL.md#s19) · [WdL.differentRemainders](../companion/WdL.md#s20)

## 由各自所缺到两项相等

[GW 11，184–185 页](<https://hegel.idealismedition.com/text?work=gw-11#page-198>)

> Summe der beyden Seiten

先把全体说作两边的和，再以一方是另一方所缺来写双方同全体的关系。若进一步以同一量作单位和数目，需要追问这一步加了什么。

### 1616

推论　[`twoDeficits`](../../PhilosophyLean/HegelLogicSystem.lean#L5224)

a 小于全体 q，则 q 减 a 为正，恰是唯一补足 a 的量。再取其所缺便回到 a。若改选全体，所缺可超过任给数。

~~~text
∀(q, a : ℕ) . a < q ⟶ 0 < q ∸ a ∧ q ∸ (q ∸ a) = a ∧ a + (q ∸ a) = q ∧ (∀(b : ℕ) . a + b = q ↔ b = q ∸ a) ∧ (∀(n : ℕ) . ∃(r : ℕ) . a < r ∧ n < r ∸ a)
~~~

**范围**　最后一个存在量词另选了全体，固定 q 时没有这样的任意性。

### 1617

反例　[`diagonalChoice`](../../PhilosophyLean/HegelLogicSystem.lean#L5234)

对每个正数 a，总和取两倍 a 可得另一项仍为 a，总和再加一则另一项为 a 加一。两例再补一次都回到 a，乘积却不同，后一总和也无法等分成两个自然数。

~~~text
∀(a : ℕ) . 0 < a ⟶ ((a + a) ∸ a = a ∧ (a + a) ∸ ((a + a) ∸ a) = a) ∧ ((a + (a + 1)) ∸ a = a + 1 ∧ (a + (a + 1)) ∸ ((a + (a + 1)) ∸ a) = a) ∧ measured(a, a + 1) ≠ measured(a, a) ∧ ¬(∃(b : ℕ) . b + b = a + (a + 1))
~~~

**范围**　仅凭互补和两次复原不能得出两项重合。等分的限制还依赖数域。

## 一个数在两个位置上

[GW 11，185–187 页](<https://hegel.idealismedition.com/text?work=gw-11#page-199>)

> daß die Anzahl die Einheit selbst

幂比让作数目的与作单位的量相同。用平方检验这种同一在改变单位时怎样表现，同时查清从表现回推时还少什么条件。

### 1618

推论　[`ratios`](../../PhilosophyLean/HegelLogicSystem.lean#L302)

把倍数并进单位和并进数目，所量一样。若两处都用放大后的同一个量，所量就按倍数的平方放大。

~~~text
∀(u, n, k : ℕ) . measured(u · k, n) = measured(u, k · n) ∧ measured(u · k, u · k) = measured(u, u) · (k · k)
~~~

**范围**　第一式用乘法结合律，第二式需重排两因子，一处只改一个位置。

### 1619

推论　[`squareScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L5247)

以 u 作单位，取 g(u) 个。所量随单位放大 k 倍而变为原来的 k² 倍，对所有自然数 u、k 成立，恰在每个正 u 都有 g(u) 等于 u 乘 g(1)。

~~~text
∀(g : ℕ → ℕ) . (∀(u, k : ℕ) . measured(u · k, g(u · k)) = measured(u, g(u)) · (k · k)) ↔ (∀(u : ℕ) . 0 < u ⟶ g(u) = u · g(1))
~~~

**范围**　零作单位时乘积总为零，从所量无法决定 g(0)。

### 1620

例证　[`squareOrDouble`](../../PhilosophyLean/HegelLogicSystem.lean#L5269)

满足平方缩放且 g(1) 为一，就处处量得 u²。有另一种计数同样满足平方缩放，在所有正 u 处都不给 u²。

~~~text
∀(g : ℕ → ℕ) . g(1) = 1 ⟶ (∀(u, k : ℕ) . measured(u · k, g(u · k)) = measured(u, g(u)) · (k · k)) ⟶ (∀(u : ℕ) . measured(u, g(u)) = u ^ 2) ∧ (∃(f : ℕ → ℕ) . (∀(u, k : ℕ) . measured(u · k, f(u · k)) = measured(u, f(u)) · (k · k)) ∧ (∀(u : ℕ) . 0 < u ⟶ measured(u, f(u)) ≠ u ^ 2))
~~~

**范围**　取两倍 u 作数目即可。定出单位处的值才排除这类自由度。

## 用幂标记概念的阶段

[GW 11，187–188 页附释](<https://hegel.idealismedition.com/text?work=gw-11#page-201>)

> nur als Symbol

用幂标记直接性、差别和返回自身，仍须从各规定的内容说明它们的联系。这里在同一套标记下变动各项的规定。

### 1621

校读　[`symbolicPowers`](../../PhilosophyLean/HegelLogicSystem.lean#L5290)

取正自然数为底，对指数的任意二元关系都能找到一个幂值间的关系逐对原样读出，恰在底大于一时。

~~~text
∀(u : ℕ) . 0 < u ⟶ ((∀(rel : ℕ → ℕ → Prop) . ∃(r : ℕ → ℕ → Prop) . ∀(a, b : ℕ) . r(u ^ a, u ^ b) ↔ rel(a, b)) ↔ 1 < u)
~~~

**范围**　各幂互异容许搬入任意关系，连相冲突的读法都可分别搬入。用一个符号没有选定其中哪一种。

## 一种质的「多少」

[GW 11，190 页](<https://hegel.idealismedition.com/text?work=gw-11#page-204>)

> in dem Mehr oder Weniger

尺度要说明某物连同它所特有的多少才是这种东西。把质、量各记一栏，还须知道两栏怎样相属。

### 1622

概念与条件　[`twoDescriptions`](../../PhilosophyLean/HegelLogicSystem.lean#L5315)

任意关于量的判断都能通过关于质的判断逐物读出，当且仅当同质必同量。另用真假和自然数作两栏，可以取出甲、乙、丙，使甲乙同质异量，甲丙同量异质。

~~~text
∀(A, Q : 𝒰) (q : A → Q) (n : A → ℕ) . ((∀(p : ℕ → Prop) . ∃(r : Q → Prop) . ∀(a : A) . r(q(a)) ↔ p(n(a))) ↔ (∀(a, b : A) . q(a) = q(b) ⟶ n(a) = n(b))) ∧ (∃(a, b, c : 𝔹 × ℕ) . π₁(a) = π₁(b) ∧ π₂(a) ≠ π₂(b) ∧ π₂(a) = π₂(c) ∧ π₁(a) ≠ π₁(c))
~~~

**范围**　全体判断包含辨认某个数值的判断。要求一个质只许一个量很强，下面还会出现整个范围。

## 保持同一质的变动范围与量尺的选择

[GW 11，192–193 页](<https://hegel.idealismedition.com/text?work=gw-11#page-207>)

> Maaßstab im gewöhnlichen Sinne

事物改变到某处就不再是原来的事物。通常意义的尺却可另选一个量作单位。分别考察保持某质的范围和换尺后的比较。

### 1623

推论　[`initialRange`](../../PhilosophyLean/HegelLogicSystem.lean#L5331)

从零起成立的可判定性状，若有不成立处，且成立总蕴涵在较小数上成立，就有 k 使其恰在不大于 k 时成立，失去这一性状的相邻过渡也恰从 k 开始。

~~~text
∀(q : ℕ → Prop) (inst : DecidablePred(q)) . q(0) ⟶ (∃(n : ℕ) . ¬q(n)) ⟶ (∀(i, j : ℕ) . i ≤ j ⟶ q(j) ⟶ q(i)) ⟶ (∃(k : ℕ) . (∀(n : ℕ) . q(n) ↔ n ≤ k) ∧ (∀(j : ℕ) . Knot(q, j) ↔ j = k))
~~~

**范围**　方向已选定。初段封闭排除了重现，原文所说有尺度本身还不够。

### 1624

推论　[`measuringStick`](../../PhilosophyLean/HegelLogicSystem.lean#L5348)

用同一把正单位的尺比较正量 a 与量 b，改用另一把正单位的尺，小于和相等的判断都不变。a 的两个读数相等恰在两尺的单位相等时。

~~~text
∀(a, b, u, v : ℕ) . 0 < a ⟶ 0 < u ⟶ 0 < v ⟶ (below(⟨a, u⟩, ⟨b, u⟩) ↔ below(⟨a, v⟩, ⟨b, v⟩)) ∧ (sameRatio(⟨a, u⟩, ⟨b, u⟩) ↔ sameRatio(⟨a, v⟩, ⟨b, v⟩)) ∧ (sameRatio(⟨a, u⟩, ⟨a, v⟩) ↔ u = v)
~~~

**范围**　换尺作用于两边。若 a 是零，便无从读出尺的区别。

## 外来量的等步增加与特定的变化规则

[GW 11，193–195 页](<https://hegel.idealismedition.com/text?work=gw-11#page-208>)

> auf eine constante Weise specificirt

一种量按稳定的方式接受外来的多少。先试等步长，再试外来每增一，所得每次的增量各不相同。

### 1625

推论　[`equalSteps`](../../PhilosophyLean/HegelLogicSystem.lean#L5361)

每走一步函数值加 v，恰在任意 n 步后为初值加 n 个 v 时。

~~~text
∀(f : ℕ → ℕ) (v : ℕ) . (∀(n : ℕ) . f(n + 1) = f(n) + v) ↔ (∀(n : ℕ) . f(n) = f(0) + measured(v, n))
~~~

**范围**　初值可不为零。每步加同一个量比有一条确定规则更强。

### 1626

例证　[`specifiedSteps`](../../PhilosophyLean/HegelLogicSystem.lean#L5374)

平方数相邻之差为两倍序号加一，相邻两差又相差二。没有固定步长，也没有把序号乘以某个定数就总能得到平方的办法。

~~~text
∀(n : ℕ) . (n + 1) ^ 2 = n ^ 2 + (2 · n + 1) ∧ (n + 2) ^ 2 + n ^ 2 = ((n + 1) ^ 2 + (n + 1) ^ 2) + 2 ∧ ¬(∃(v : ℕ) . ∀(i : ℕ) . (i + 1) ^ 2 = i ^ 2 + v) ∧ ¬(∃(k : ℕ) . ∀(i : ℕ) . i ^ 2 = measured(k, i))
~~~

**范围**　二次差恒定仍可保持规则。这里只挑一个非线性算例。

## 从反应看特性

[GW 11，195–198 页](<https://hegel.idealismedition.com/text?work=gw-11#page-211>)

> seine Natur besteht in dieser Regel

前面把温度当外来量，随后还须问是哪一种东西的温度。若要从应对各个量的方式看出某物的特性，试看需要多少资料。

### 1627

概念与条件　[`knownByRule`](../../PhilosophyLean/HegelLogicSystem.lean#L5397)

关于各质的每一个判断都能从对应的整个反应函数读出，恰在任意两项逐个输入有相同反应就为同一项时。

~~~text
∀(Q : 𝒰) (respond : Q → ℕ → ℕ) . (∀(p : Q → Prop) . ∃(read : (ℕ → ℕ) → Prop) . ∀(q : Q) . read(respond(q)) ↔ p(q)) ↔ (∀(a, b : Q) . (∀(n : ℕ) . respond(a, n) = respond(b, n)) ⟶ a = b)
~~~

**范围**　用了所有输入和任意判断，没有给从有限观测识别的程序。

### 1628

例证　[`unequalResponses`](../../PhilosophyLean/HegelLogicSystem.lean#L5414)

在一处平方和立方相等。正整数 n 处立方与平方之比为 n 比一，下一处这个比就不同。

~~~text
∀(n : ℕ) . 0 < n ⟶ 1 ^ 2 = 1 ^ 3 ∧ sameRatio(⟨n ^ 3, n ^ 2⟩, ⟨n, 1⟩) ∧ ¬sameRatio(⟨n ^ 3, n ^ 2⟩, ⟨(n + 1) ^ 3, (n + 1) ^ 2⟩)
~~~

**范围**　在一个输入上读数相合不足以给出整个变化方式。

### 1629

概念与条件　[`twoResponses`](../../PhilosophyLean/HegelLogicSystem.lean#L5433)

把同一对象的两个读数并记，给定第一读数至多配一个第二读数，恰在任何两对象的第一读数相等都保证第二读数相等时。

~~~text
∀(A : 𝒰) (f, g : A → ℕ) . (∀(i, j, k : ℕ) . jointlyRead(f, g, i, j) ⟶ jointlyRead(f, g, i, k) ⟶ j = k) ↔ (∀(x, y : A) . f(x) = f(y) ⟶ g(x) = g(y))
~~~

**范围**　共同取自同一对象是配对条件。没有说每一个候选数都能作第一读数。

## 落体与天体运动中的平方和立方

[GW 11，199–200 页](<https://hegel.idealismedition.com/text?work=gw-11#page-214>)

> jene als Quadrat, diese als Kubus

下落取时间作根、路程作平方。天体运动则取周期的平方和距离的立方。能倒过来求值、一道增大，都还未指定这些幂次。

### 1630

例证　[`rootOrSquare`](../../PhilosophyLean/HegelLogicSystem.lean#L5444)

把自然数和其平方配对，两个方向都至多有一个相应值。但以二作平方读数找不到相应的自然数。

~~~text
[f : ℕ → ℕ ≔ λ(n : ℕ) . n] [g : ℕ → ℕ ≔ λ(n : ℕ) . n ^ 2] (∀(i, j, k : ℕ) . jointlyRead(f, g, i, j) ⟶ jointlyRead(f, g, i, k) ⟶ j = k) ∧ (∀(i, j, k : ℕ) . jointlyRead(g, f, i, j) ⟶ jointlyRead(g, f, i, k) ⟶ j = k) ∧ ¬(∃(j : ℕ) . jointlyRead(g, f, 2, j))
~~~

**范围**　关系单值不等于反向函数在整个数域都有定义。

### 1631

例证　[`orderAndPower`](../../PhilosophyLean/HegelLogicSystem.lean#L5464)

平方和立方在一处相等，都严格随自变量增大，到二处却已不同。

~~~text
∃(f, g : ℕ → ℕ) . f(1) = g(1) ∧ (∀(a, b : ℕ) . a < b ⟶ f(a) < f(b) ∧ g(a) < g(b)) ∧ (∀(k : ℕ) . f(k) = k · k ∧ g(k) = (k · k) · k) ∧ f(2) ≠ g(2)
~~~

**范围**　保持次序和约定一处的值不能选出具体幂次。

### 1632

推论　[`twoLaws`](../../PhilosophyLean/HegelLogicSystem.lean#L5479)

设路程为常数乘时间平方，距离立方为 b 倍周期平方。时间乘 k，路程乘 k²。周期乘 k³、距离乘 k² 仍合后一式。正周期、正距离时 b 为正，立方与平方之比等于 b 比一，也等于其倒比恰在 b 为一时。

~~~text
∀(s : ℕ → ℕ) (a, b, d, t, k : ℕ) . (∀(n : ℕ) . s(n) = a · (n · n)) ⟶ (d · d) · d = b · (t · t) ⟶ s(t · k) = s(t) · (k · k) ∧ ((d · (k · k)) · (d · (k · k))) · (d · (k · k)) = b · ((t · ((k · k) · k)) · (t · ((k · k) · k))) ∧ (0 < t ⟶ 0 < d ⟶ 0 < b ∧ sameRatio(⟨(d · d) · d, t · t⟩, ⟨b, 1⟩) ∧ (sameRatio(⟨(d · d) · d, t · t⟩, ⟨1, b⟩) ↔ b = 1))
~~~

**范围**　两条规律作为前提。共用字母 t 不表示两种运动用同一个物理时间。倒比检查有助辨清哪一项作分子。

## 以一时间单位所对应的空间作计量单位

[GW 11，201–204 页](<https://hegel.idealismedition.com/text?work=gw-11#page-217>)

> einer Zeiteinheit entspricht

黑格尔以与一时间单位相应的一段空间作空间一边的单位。改变计数时，先在一单位处重合的量可以服从不同的比例。

### 1633

例证　[`countAndUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L5509)

用正单位 u、v 记两量 un² 和 vn。正 n 时第一量对第二量平方的比为 u 比 v²。普通比在两次计数相等恰须计数相同。从一次到两次，第一量没有仅仅加倍。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ 0 < v ⟶ (∀(n : ℕ) . 0 < n ⟶ sameRatio(⟨π₁(pairOfMeasures(u, v, n)), π₂(pairOfMeasures(u, v, n)) ^ 2⟩, ⟨u, v · v⟩)) ∧ (∀(m, n : ℕ) . 0 < m ⟶ 0 < n ⟶ (sameRatio(pairOfMeasures(u, v, m), pairOfMeasures(u, v, n)) ↔ m = n)) ∧ π₁(pairOfMeasures(u, v, 2)) ≠ π₁(pairOfMeasures(u, v, 1)) · 2
~~~

**范围**　两种单位都固定。取平方的运算落在整个第二量上，单位也要平方。

### 1634

推论　[`oneTimeUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L5533)

两单位值都取自然数，第一单位值为正。计数为一时，二量恰为各一单位。计数超过一，第一量便严格大于按第一单位匀速累加的量。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ pairOfMeasures(u, v, 1) = ⟨measured(u, 1), measured(v, 1)⟩ ∧ (∀(n : ℕ) . 1 < n ⟶ measured(u, n) < π₁(pairOfMeasures(u, v, n)))
~~~

**范围**　只要求第一单位为正。这个比较不需要第二单位也为正。

### 1635

推论　[`separateMeasures`](../../PhilosophyLean/HegelLogicSystem.lean#L5544)

两种计数在一处都取一，第一单位为正。若处处量得相同，恰须单位相同且两种计数处处相同。另换单位可以用原计数得到原单位配双倍计数所得的量。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ (∀(a, b : ℕ → ℕ) . a(1) = 1 ⟶ b(1) = 1 ⟶ ((∀(n : ℕ) . measured(u, a(n)) = measured(v, b(n))) ↔ u = v ∧ (∀(n : ℕ) . a(n) = b(n))) ∧ (∃(w : ℕ) . w ≠ u ∧ (∀(n : ℕ) . measured(w, a(n)) = measured(u, 2 · a(n)))))
~~~

**范围**　第一段用归一化。后一段把倍数转给单位，更改了比较的条件。

## 比重与相合后的体积

[GW 11，206–207、214–215 页](<https://hegel.idealismedition.com/text?work=gw-11#page-229>)

> das Volumen auch des Gemisches

比重是重量和体积的比。各取一份并在一起，若径把原有体积相加，已经预断了一个还可查验的问题。

### 1636

推论　[`combinedWeight`](../../PhilosophyLean/HegelLogicSystem.lean#L6004)

两比重一小一大，各取正体积，重量、体积分别相加时新比重严格居中。合重不变，换正的总体积仍得同一比重，恰在总体积等于原来两体积之和时。

~~~text
∀(a, b, u, v : ℕ) . a < b ⟶ 0 < u ⟶ 0 < v ⟶ ([w : ℕ ≔ a · u + b · v] sameRatio(⟨a · u, u⟩, ⟨a, 1⟩) ∧ sameRatio(⟨b · v, v⟩, ⟨b, 1⟩) ∧ below(⟨a, 1⟩, ⟨w, u + v⟩) ∧ below(⟨w, u + v⟩, ⟨b, 1⟩) ∧ (∀(d : ℕ) . 0 < d ⟶ (sameRatio(⟨w, d⟩, ⟨w, u + v⟩) ↔ d = u + v)))
~~~

**范围**　体积改变后居中与否并未断定。黑格尔恰在附注说到相合后体积会有出入。

### 1637

例证　[`contribution`](../../PhilosophyLean/HegelLogicSystem.lean#L6021)

给定两份正体积，保持后一个比重时，比重合值相同恰须前一个相同。若允许两者同时变，可以两组都按从小到大排列、对应各项都不同而合值仍同。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ 0 < v ⟶ (∀(a, b, c : ℕ) . sameRatio(⟨a · u + b · v, u + v⟩, ⟨c · u + b · v, u + v⟩) ↔ a = c) ∧ (∃(a, b, c, d : ℕ) . a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ sameRatio(⟨a · u + b · v, u + v⟩, ⟨c · u + d · v, u + v⟩))
~~~

**范围**　只看到一次合值不能分别恢复两方。运算仍假定体积可加。

## 从一次中和到同一系列他物的结合

[GW 11，207 页](<https://hegel.idealismedition.com/text?work=gw-11#page-221>)

> die Neutralität mit andern

在与他物中和的关系中显出自己的规定，进而要看它同一系列他物结合的情形。每一种都有搭配还不足以给出这样的系列。

### 1638

反例　[`partners`](../../PhilosophyLean/HegelLogicSystem.lean#L6039)

两序号各加一再相乘记结果。只许同号配搭时，每项都有唯一搭档，且都是放开限制后的合法配搭。去掉同号限制，每项都有两个不同搭档，结果也各异。

~~~text
[one : ℕ → ℕ → ℕ → Prop ≔ λ(i, j, k : ℕ) . i = j ∧ k = (i + 1) · (j + 1)] [many : ℕ → ℕ → ℕ → Prop ≔ λ(i, j, k : ℕ) . k = (i + 1) · (j + 1)] (∀(i : ℕ) . ∃(j, k : ℕ) . one(i, j, k)) ∧ (∀(i, j, k : ℕ) . one(i, j, k) ⟶ many(i, j, k)) ∧ (∀(i, j, l, k, h : ℕ) . one(i, j, k) ⟶ one(i, l, h) ⟶ j = l) ∧ (∀(i : ℕ) . ∃(j, l, k, h : ℕ) . j ≠ l ∧ k ≠ h ∧ many(i, j, k) ∧ many(i, l, h))
~~~

**范围**　配搭资格与计算结果的算法分列。这是形式上的独立性检验。

## 两边各有一列比例数

[GW 11，208–210 页](<https://hegel.idealismedition.com/text?work=gw-11#page-222>)

> die Reihe dieser verschiedenen Anzahlen

用行记不同的酸，用列记不同的碱。每格表示中和单位量该列之碱所需该行之酸的数量。比较各列的比是否随行改变。

### 1639

推论　[`referenceSeries`](../../PhilosophyLean/HegelLogicSystem.lean#L6100)

各格为正，选定一行一列。以此行为第二行、此列为第二列的所有交叉检验通过，恰在列间的比处处与行无关，也恰在每个格乘基准格等于另两角的积时。行列互换仍有共同比。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) . (∀(i : A) (j : B) . 0 < t(i, j)) ⟶ (∀(a : A) (b : B) . ((∀(i : A) (j : B) . exchangeAt(t, i, a, j, b)) ↔ commonSeries(t)) ∧ (commonSeries(t) ⟶ commonSeries(λ(j : B) (i : A) . t(i, j))) ∧ (commonSeries(t) ↔ (∀(i : A) (j : B) . t(i, j) · t(a, b) = t(a, j) · t(i, b))))
~~~

**范围**　须有一行一列可供选择。正性使得从基准推出一般比较时可以约去共同因子。

**相关校读证明**　[WdL.twoLists](../companion/WdL.md#s27) · [WdL.entriesDiffer](../companion/WdL.md#s29) · [WdL.columnRatio](../companion/WdL.md#s30) · [WdL.sameCheckDistinctReadings](../companion/WdL.md#s31)

### 1640

推论　[`compareRows`](../../PhilosophyLean/HegelLogicSystem.lean#L6124)

正数表满足上述比例，在指定列上两行相等或严格有序，各自等价于在所有列上皆如此。两行数值的比也不随列改变。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) . (∀(i : A) (j : B) . 0 < t(i, j)) ⟶ commonSeries(t) ⟶ (∀(i, k : A) (b : B) . (t(i, b) = t(k, b) ↔ (∀(j : B) . t(i, j) = t(k, j))) ∧ (t(i, b) < t(k, b) ↔ (∀(j : B) . t(i, j) < t(k, j))) ∧ (∀(j, l : B) . sameRatio(⟨t(i, j), t(k, j)⟩, ⟨t(i, l), t(k, l)⟩)))
~~~

**范围**　先要有跨行的共同比，单凭一列的顺序还不能推广。

## 选择亲和性中的结合和排除

[GW 11，210–211 页](<https://hegel.idealismedition.com/text?work=gw-11#page-224>)

> Wahlverwandtschaft

选择亲和性牵涉结合一方、排除另一方。即使各自的能力数已知，还须查明排他性凭什么出现。

### 1641

例证　[`priority`](../../PhilosophyLean/HegelLogicSystem.lean#L6143)

每份贡献 a 大于 b，二者皆正，要达到 2ab 可单取其中一种，也可各取一些。够数的搭配总份数至少 2b，恰在只用前一种时取到下界，此时用量为 2b。

~~~text
∀(a, b : ℕ) . b < a ⟶ 0 < b ⟶ ([target : ℕ ≔ a · (2 · b)] target = b · (2 · a) ∧ a · b + b · a = target ∧ (∀(x, y : ℕ) . a · x + b · y = target ⟶ 2 · b ≤ x + y ∧ (x + y = 2 · b ↔ y = 0) ∧ (y = 0 ⟶ x = 2 · b)))
~~~

**范围**　若另定总份数最少才可据此选出一种。没有把这种要求归给原文。

## 混合之后若发生分离

[GW 11，213 页附注](<https://hegel.idealismedition.com/text?work=gw-11#page-227>)

> und dadurch eine Scheidung entsteht

黑格尔在转述中性溶液混合的说法时，明写发生分离这个条件，随后推出一整列共同的比例。检验必须交代哪些组合真的受到了约束。

### 1642

概念与条件　[`exchangeTest`](../../PhilosophyLean/HegelLogicSystem.lean#L6063)

正数表中，每两行两列任取正的两份碱，若第一行原有的酸恰能配另一份碱，则第二行原有的酸也恰能配第一份。这个全称条件等价于各列的比与行无关。

~~~text
∀(A, B : 𝒰) (t : A → B → ℕ) . (∀(i : A) (j : B) . 0 < t(i, j)) ⟶ ((∀(i, k : A) (j, l : B) . exchangeAt(t, i, k, j, l)) ↔ commonSeries(t))
~~~

**范围**　用全部交叉和全数交换解读。只对发生分离者作断言，还要说明哪些组确有分离。

**相关校读证明**　[WdL.propagateRatio](../companion/WdL.md#s21) · [WdL.linkedTests](../companion/WdL.md#s22) · [WdL.oneBalance](../companion/WdL.md#s24) · [WdL.reversedPair](../companion/WdL.md#s26) · [WdL.fourthEntry](../companion/WdL.md#s28)

### 1643

反例　[`missingExchange`](../../PhilosophyLean/HegelLogicSystem.lean#L6081)

两行正数表可以在所有正编号列之间都通过交叉检验，却不具有整表的共同比。

~~~text
∃(t : 𝔹 → ℕ → ℕ) . (∀(i : 𝔹) (j : ℕ) . 0 < t(i, j)) ∧ (∀(i, k : 𝔹) (j, l : ℕ) . 0 < j ⟶ 0 < l ⟶ exchangeAt(t, i, k, j, l)) ∧ ¬commonSeries(t)
~~~

**范围**　零号列缺检就够。原书提到由费舍尔整理系列，姓名和出处不能补上缺检的交叉。

**相关校读证明**　[WdL.exactlyEnough](../companion/WdL.md#s23) · [WdL.spanningChains](../companion/WdL.md#s25)

## 可参与的量也影响结果

[GW 11，213–215 页](<https://hegel.idealismedition.com/text?work=gw-11#page-228>)

> die Wirksamkeit der chemischen Masse

这里转述贝托莱关于已有的量、饱和能力以及在特定情形下作用被排除的讨论。凝聚、可溶性和温度使「能否参与」也成为条件。

### 1644

例证　[`availableMass`](../../PhilosophyLean/HegelLogicSystem.lean#L6166)

规定贡献等于每份能力乘可用量。两种能力都为正，且前者较强。固定较强者的任一正可用量，总能给较弱者选一个正可用量，使前者份额严格处于零与一半之间。此时若排除较弱者的作用，前者便占全部。

~~~text
∀(a, b, x : ℕ) . b < a ⟶ 0 < b ⟶ 0 < x ⟶ ([effective : ℕ → 𝔹 → ℕ × ℕ ≔ λ(y : ℕ) (blocked : 𝔹) . ⟨a · x, a · x + (if blocked = true then 0 else b · y)⟩] ∃(y : ℕ) . 0 < y ∧ below(⟨0, 1⟩, effective(y, false)) ∧ below(effective(y, false), ⟨1, 2⟩) ∧ sameRatio(effective(y, true), ⟨1, 1⟩))
~~~

**范围**　后一个结果来自把贡献直接置零。算例没有从物质本性推出何时发生排除。

### 1645

反例　[`orderedSamples`](../../PhilosophyLean/HegelLogicSystem.lean#L6178)

给定任意有限编号 n，两条严格递增的数列可直到 n 都相同，以后每一步第二条都大于第一条。

~~~text
∀(n : ℕ) . ∃(f, g : ℕ → ℕ) . (∀(i : ℕ) . i ≤ n ⟶ f(i) = g(i)) ∧ (∀(i : ℕ) . n < i ⟶ f(i) < g(i)) ∧ (∀(i, j : ℕ) . i < j ⟶ f(i) < f(j) ∧ g(i) < g(j))
~~~

**范围**　譬如整理比重时，按顺序且已知一段，仍不定后面的数值。

## 尺度的节点线上相继发生的质变

[GW 11，215–217 页](<https://hegel.idealismedition.com/text?work=gw-11#page-230>)

> Knotenlinie von Maaßen

一个尺度关系仍在变动中维持自己，到某处它的质改变，沿量的进程又出现另一个尺度。先分清「至少一次」和「只到这里」。

### 1646

推论　[`aKnot`](../../PhilosophyLean/HegelLogicSystem.lean#L316)

对可判定的性状，零处成立，在第 n 处不成立，就有某个小于 n 的 k，使 k 处仍成立，紧接的 k 加一处不成立。

~~~text
∀(q : ℕ → Prop) (inst : DecidablePred(q)) . q(0) ⟶ (∀(n : ℕ) . ¬q(n) ⟶ (∃(k : ℕ) . k < n ∧ Knot(q, k)))
~~~

**范围**　只考察到 n 的有限段。后来可以重新成立，过渡也可不止一次。

### 1647

推论　[`exactRange`](../../PhilosophyLean/HegelLogicSystem.lean#L6188)

性状 q 逐项可判定，在 0 处成立而到 n 已不成立。q 的成立向较小编号传递，当且仅当有 k 小于 n，q 恰在不超过 k 的各项成立，并且从有到无的相邻过渡恰发生在 k 与下一项之间。

~~~text
∀(q : ℕ → Prop) (inst : DecidablePred(q)) . q(0) ⟶ (∀(n : ℕ) . ¬q(n) ⟶ ((∀(i, j : ℕ) . i ≤ j ⟶ q(j) ⟶ q(i)) ↔ (∃(k : ℕ) . k < n ∧ (∀(i : ℕ) . q(i) ↔ i ≤ k) ∧ (∀(j : ℕ) . Knot(q, j) ↔ j = k))))
~~~

**范围**　整体范围也在结论中。只有一处从有到无，尚容许后来从无变有而再不消失。

### 1648

例证　[`closeToBoundary`](../../PhilosophyLean/HegelLogicSystem.lean#L6207)

给任意正分数界，可以在一两侧取 n/(n+1)、(n+2)/(n+1)，使二者间距小于此界。任一小于 1 的正分数与 1 之间还可插入一个正分数。

~~~text
(∀(e : ℕ × ℕ) . proper(e) ⟶ (∃(n : ℕ) . 0 < n ∧ below(⟨n, n + 1⟩, ⟨1, 1⟩) ∧ below(⟨1, 1⟩, ⟨n + 2, n + 1⟩) ∧ below(⟨2, n + 1⟩, e))) ∧ (∀(x : ℕ × ℕ) . proper(x) ⟶ below(x, ⟨1, 1⟩) ⟶ (∃(z : ℕ × ℕ) . proper(z) ∧ below(x, z) ∧ below(z, ⟨1, 1⟩)))
~~~

**范围**　正分数没有紧邻的一前一后。把读数任意靠近不等于在二者之间找到一个过渡状态。

## 数、音程和相继出现的产物

[GW 11，217–219 页附注](<https://hegel.idealismedition.com/text?work=gw-11#page-232>)

> Potenz oder Wurzel

沿自然数列每次加一，相对于别的数却会有幂等不同关系。黑格尔还谈到音程，以及一定配比下才有的产物。两组算例只取其中的间断性。

### 1649

例证　[`squareGaps`](../../PhilosophyLean/HegelLogicSystem.lean#L6228)

从 n² 到下一平方增加 2n+1，严格在这两数之间的自然数都不是平方。还有偶数无法写成平方。

~~~text
∀(n : ℕ) . (n + 1) ^ 2 = (n ^ 2 + 2 · n) + 1 ∧ (∀(i : ℕ) . n ^ 2 < i ⟶ i < (n + 1) ^ 2 ⟶ ¬(∃(r : ℕ) . i = r ^ 2)) ∧ (∃(i : ℕ) . (∃(k : ℕ) . i = 2 · k) ∧ ¬(∃(r : ℕ) . i = r ^ 2))
~~~

**范围**　最后一项只取一个见证，未说偶数与平方相斥。两种判准各自取值。

### 1650

例证　[`betweenProducts`](../../PhilosophyLean/HegelLogicSystem.lean#L6242)

先后两种产物只在编号 a、b 处各自出现，且 b 大于 a 加一。第一种在 a 后一步消失，第二种尚未出现，中间各处都无这两种，到 b 才有第二种而无第一种。

~~~text
∀(a, b : ℕ) . a + 1 < b ⟶ ([p : ℕ → Prop ≔ λ(i : ℕ) . i = a] [q : ℕ → Prop ≔ λ(i : ℕ) . i = b] Knot(p, a) ∧ ¬q(a + 1) ∧ (∀(i : ℕ) . a < i ⟶ i < b ⟶ ¬p(i) ∧ ¬q(i)) ∧ q(b) ∧ ¬p(b))
~~~

**范围**　用两个单点规定出现条件，故失去一种同获得另一种可以错开。其余可能的产物没有被排除。

## 温度逐变与状态之变

[GW 11，219 页](<https://hegel.idealismedition.com/text?work=gw-11#page-233>)

> der Eintritt eines andern Zustandes ist ein Sprung

水的例子在温度的逐步增减中区分硬、滴状流体、弹性流体。把新出现的东西说成先已存在而小到看不见，会预先承认所要说明的东西已经存在。

### 1651

反例　[`sameTemperature`](../../PhilosophyLean/HegelLogicSystem.lean#L6253)

任定分界温度。仅在温度低于分界，或恰等于分界且标记为真时，才算硬，满足任一条件也就算硬。单凭温度不能逐项判准，温度和标记都相同则硬与否也相同。

~~~text
∀(point : ℕ) . [hard : ℕ × 𝔹 → Prop ≔ λ(x : ℕ × 𝔹) . π₁(x) < point ∨ π₁(x) = point ∧ π₂(x) = true] ¬(∃(f : ℕ → Prop) . ∀(x : ℕ × 𝔹) . f(π₁(x)) ↔ hard(x)) ∧ (∀(x, y : ℕ × 𝔹) . π₁(x) = π₁(y) ⟶ π₂(x) = π₂(y) ⟶ (hard(x) ↔ hard(y)))
~~~

**范围**　这个标记特意允许临界处有两种情形，既没有指定物理成因，也没有描述另外两态之间的过渡。

### 1652

反例　[`hiddenOrNew`](../../PhilosophyLean/HegelLogicSystem.lean#L6267)

有两列量超过给定正门槛的时刻完全相同，都恰在编号大于门槛时超过，门槛的下一项两数相等。但一列起初已有正量，另一列直到门槛都为零。

~~~text
∀(k : ℕ) . 0 < k ⟶ (∃(f, g : ℕ → ℕ) . (∀(n : ℕ) . (k < f(n) ↔ k < g(n)) ∧ (k < g(n) ↔ k < n)) ∧ f(0) > 0 ∧ (∀(n : ℕ) . n ≤ k ⟶ g(n) = 0) ∧ f(k + 1) = g(k + 1))
~~~

**范围**　越线的记录不能判断此前已潜藏还是后来才有。要说明产生仍需多于记录。

### 1653

推论　[`scaleCrossing`](../../PhilosophyLean/HegelLogicSystem.lean#L327)

固定单位计数，起初具有某质，到 n 次量取时不再具有，则在此前有一步，添一单位后具有相反规定，添前没有这项相反规定。

~~~text
∀(q : ℕ → Prop) (inst : DecidablePred(q)) (unit, n : ℕ) . q(measured(unit, 0)) ⟶ ¬q(measured(unit, n)) ⟶ (∃(k : ℕ) . k < n ∧ Limit(λ(z : ℕ) . ¬q(z), measured(unit, k) + measured(unit, 1), measured(unit, k)))
~~~

**范围**　结论按后一处、前一处的次序写相反规定。固定间隔采样只查到这一步两端。

## 尺度的越过与后续的尺度

[GW 11，220–221 页](<https://hegel.idealismedition.com/text?work=gw-11#page-234>)

> DAS MAASSLOSE

超过某个尺度，此前起规定作用的关系不再维持。黑格尔沿节点线考察另一种有规定的关系如何接续。

### 1654

例证　[`interruption`](../../PhilosophyLean/HegelLogicSystem.lean#L6281)

以命中平方数为准，过任给编号还能见到命中、落空、再命中依次出现。另有判准在中间的落空以前连同该处都和它相合，此后却永远不命中。

~~~text
∀(n : ℕ) . [hit : ℕ → Prop ≔ λ(i : ℕ) . ∃(j : ℕ) . i = j ^ 2] ∃(l, m, r : ℕ) . n < l ∧ l < m ∧ m < r ∧ hit(l) ∧ ¬hit(m) ∧ hit(r) ∧ (∃(h : ℕ → Prop) . (∀(i : ℕ) . i ≤ m ⟶ (h(i) ↔ hit(i))) ∧ (∀(i : ℕ) . m ≤ i ⟶ ¬h(i)))
~~~

**范围**　任意长的既往和眼下的一次落空，都不足以判定还会不会再显出这种关系。

## 状态的更替与独立性的规定

[GW 11，222–224 页](<https://hegel.idealismedition.com/text?work=gw-11#page-237>)

> zum Zustande herabgesetzt

各自独立的质降成了状态，独立性本身通过自己的否定同自身相中介。下列各式只追踪历次改变中保持不变的判断。

### 1655

概念与条件　[`commonSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L6310)

固定一个后继函数。凡前进一次都保持真假的判断，在两点上都相同，恰在这两点各走有限多步能够相遇时。

~~~text
∀(X : 𝒰) (s : X → X) (x, y : X) . (∀(p : X → Prop) . preserved(s, p) ⟶ (p(x) ↔ p(y))) ↔ meet(s, x, y)
~~~

**范围**　两边步数不必一样。判断遍及全部谓词，路径却规定了唯一后继。这个等价不预设状态下面有实体。

### 1656

反例　[`twoCourses`](../../PhilosophyLean/HegelLogicSystem.lean#L6340)

有一个在四点间的后继函数，处处改变，两步回到原处，仍有指定两点怎样往前都不会相遇。

~~~text
∃(s : 𝔹 × 𝔹 → 𝔹 × 𝔹) . (∀(x : 𝔹 × 𝔹) . s(x) ≠ x ∧ s(s(x)) = x) ∧ ¬meet(s, ⟨false, false⟩, ⟨true, false⟩)
~~~

**范围**　各自循环没有使两个历程合成一个历程。

### 1657

反例　[`directionLost`](../../PhilosophyLean/HegelLogicSystem.lean#L6354)

在三点上有两种后继，处处给出不同的下一步，所保持的判断却完全相同。两种走法下任意两点都能相遇。

~~~text
∃(s, t : Fin(3) → Fin(3)) . (∀(x : Fin(3)) . s(x) ≠ t(x)) ∧ (∀(p : Fin(3) → Prop) . preserved(s, p) ↔ preserved(t, p)) ∧ (∀(x, y : Fin(3)) . meet(s, x, y) ∧ meet(t, x, y))
~~~

**范围**　所有不变判断连同能否相遇，还不足以定方向。

## 因素的数量与质的相互制约

[GW 11，225–228 页](<https://hegel.idealismedition.com/text?work=gw-11#page-241>)

> so reicht jede nur so weit, als die andere

两因素的量一增一减，作为互为条件的质，每方又被说成只及另一方所及。以下把后一要求试读为双方满足相同的每一道数量界限，检查这样读还容许的增减。

### 1658

校读　[`sharedExtent`](../../PhilosophyLean/HegelLogicSystem.lean#L6383)

两量超过的自然数完全相同，恰在它们相等时。两对数若各具这种共同范围且总和相同，就对应相等。只要求同为正或同非正，则能有不等的两项，可由转移把位置互换。

~~~text
∀(a, b : ℕ) . ((∀(k : ℕ) . k < a ↔ k < b) ↔ a = b) ∧ (∀(c, d : ℕ) . a + b = c + d ⟶ (∀(k : ℕ) . k < a ↔ k < b) ⟶ (∀(k : ℕ) . k < c ↔ k < d) ⟶ a = c ∧ b = d) ∧ (∃(i, j : ℕ) . (0 < i ↔ 0 < j) ∧ i ≠ j ∧ transfer(i, j, j, i))
~~~

**范围**　逐个界限相同已等于定了等量。相互不可缺只给共同存在的要求，两者强度有别。

### 1659

推论　[`sumAndProportion`](../../PhilosophyLean/HegelLogicSystem.lean#L6400)

一对数第二项为正，另给同和的一对。两对的交叉乘积相等恰在对应项都相等时。

~~~text
∀(a, b, c, d : ℕ) . 0 < b ⟶ a + b = c + d ⟶ (sameRatio(⟨a, b⟩, ⟨c, d⟩) ↔ a = c ∧ b = d)
~~~

**范围**　若和与比例都不动，就没有让两因素再一增一减的余地。

### 1660

推论　[`exhaustion`](../../PhilosophyLean/HegelLogicSystem.lean#L6417)

两列自然数在各步的和保持不变，第二列当步为正时下一步严格减小。至迟经过第二列初值那么多步，第二列会取零，第一列取得全和。另有一列与第二列初值相同，且只要当前值为正，下一步就恰减一。

~~~text
∀(a, b : ℕ → ℕ) . (∀(i : ℕ) . a(i) + b(i) = a(0) + b(0)) ⟶ (∀(i : ℕ) . 0 < b(i) ⟶ b(i + 1) < b(i)) ⟶ (∃(k : ℕ) . k ≤ b(0) ∧ b(k) = 0 ∧ a(k) = a(0) + b(0)) ∧ (∃(g : ℕ → ℕ) . g(0) = b(0) ∧ (∀(i : ℕ) . 0 < g(i) ⟶ g(i + 1) + 1 = g(i)))
~~~

**范围**　只保证某步到零，没要求零之后停住。严格下降用的是离散量，实际力的变化还须另立法则。

## 近日点附近两种力的消长与运动折返

[GW 11，228–229 页](<https://hegel.idealismedition.com/text?work=gw-11#page-242>)

> dem Perihelium nähert

黑格尔针对这样一种说明提出异议。若接近近日点时向心力增加，离心力等量减少，较弱的一方就无力使天体重新远离中心。下例只保留过去的增减、此刻的大小和总和，检验这些数值条件对下一步的限制。

### 1661

反例　[`possibleTurn`](../../PhilosophyLean/HegelLogicSystem.lean#L6439)

任给正 k，两列正数对可直到 k 完全相同，第一项一路升，第二项一路降，到 k 第一项较大，两列始终同和为 k 加六。下一步第一列的第一项转小，第二列却继续变大。

~~~text
∀(k : ℕ) . 0 < k ⟶ (∃(f, g : ℕ → ℕ × ℕ) . (∀(i : ℕ) . i ≤ k ⟶ f(i) = g(i)) ∧ (∀(i : ℕ) . i < k ⟶ π₁(f(i)) < π₁(f(i + 1)) ∧ π₂(f(i + 1)) < π₂(f(i))) ∧ (∀(i : ℕ) . proper(f(i)) ∧ proper(g(i)) ∧ π₁(f(i)) + π₂(f(i)) = k + 6 ∧ π₁(g(i)) + π₂(g(i)) = k + 6) ∧ π₂(f(k)) < π₁(f(k)) ∧ π₁(f(k + 1)) < π₁(f(k)) ∧ π₁(g(k)) < π₁(g(k + 1)))
~~~

**范围**　同和及已有趋势未定下一步。构造没有速度、方向或运动方程，不直接充当天体力学。

## 有经由自己的否定而返回自身

[GW 11，230–232 页](<https://hegel.idealismedition.com/text?work=gw-11#page-245>)

> vermittelt mit sich durch seine Negation

试以一种关系读返回。选一批项，先求出被它们共同排斥的全部对象，再收回所有也排斥这些对象的项。看这个操作怎样保存原来所含、又能怎样超过它。

### 1662

推论　[`mediatedResult`](../../PhilosophyLean/HegelLogicSystem.lean#L6470)

原来每一项都在返回所得中。由返回所得再求共同排斥的对象，和起初一样。再作一次完整返回，所得也一样。

~~~text
∀(A, B : 𝒰) (R : A → B → Prop) (p : A → Prop) . (∀(x : A) . p(x) ⟶ back(R, p, x)) ∧ SameContent(against(R, back(R, p)), against(R, p)) ∧ SameContent(back(R, back(R, p)), back(R, p))
~~~

**范围**　关系预先给定。没有给出规定自己产生其否定的过程。

### 1663

概念与条件　[`leastResult`](../../PhilosophyLean/HegelLogicSystem.lean#L6484)

某项在返回所得中，恰在任何包含原有各项且经返回不再改变的范围内都有它时。

~~~text
∀(A, B : 𝒰) (R : A → B → Prop) (p : A → Prop) (a : A) . back(R, p, a) ↔ (∀(q : A → Prop) . (∀(x : A) . p(x) ⟶ q(x)) ⟶ SameContent(back(R, q), q) ⟶ q(a))
~~~

**范围**　由此给出最小的这类范围。「最小」是按包含说的，没有在几个解释之间按优劣排序。

### 1664

校读　[`negationScope`](../../PhilosophyLean/HegelLogicSystem.lean#L6525)

一个可判定命题不会等价于自己的否定，双重否定与它等价。若记录有两个位置，只凭第一位置决定所排斥者，另一条与起点不等的记录也可落在返回之中。

~~~text
∀(p : Prop) (inst : Decidable(p)) . ¬(p ↔ ¬p) ∧ (¬(¬p) ↔ p) ∧ (∃(x, y : 𝔹 × 𝔹) . back(contrast, λ(z : 𝔹 × 𝔹) . z = x, y) ∧ ¬(¬(¬(y = x))))
~~~

**范围**　后一记录甚至不满足「并非不等于原记录」。关系的两次往返并非命题连用两次否定。

## 把规定移到另一处的抽象

[1813 年《逻辑学》本质论，GW 11，241–243 页](<https://hegel.idealismedition.com/text?work=gw-11#page-259>)

> an einen andern Ort

抽象若只把规定移到另一处，留下的统一便无规定，被拿走的东西也仍然存在。黑格尔要解释的是本质怎样由自身的否定性而是其所是。

### 1665

例证　[`externalRemoval`](../../PhilosophyLean/HegelLogicSystem.lean#L6538)

把一个判断在第一处全部清掉、在第二处原样保存。由两处总可恢复它，单由第一处则没有对任意原判断都有效的读法。

~~~text
[move : (𝔹 → Prop) → (𝔹 → Prop) × (𝔹 → Prop) ≔ λ(p : 𝔹 → Prop) . ⟨λ(x : 𝔹) . ⊥, p⟩] (∀(p : 𝔹 → Prop) . EmptyContent(π₁(move(p))) ∧ SameContent(π₂(move(p)), p)) ∧ (∃(read : (𝔹 → Prop) × (𝔹 → Prop) → 𝔹 → Prop) . ∀(p : 𝔹 → Prop) . SameContent(read(move(p)), p)) ∧ ¬(∃(read : (𝔹 → Prop) → 𝔹 → Prop) . ∀(p : 𝔹 → Prop) . SameContent(read(π₁(move(p))), p))
~~~

**范围**　用两个位置表示外在移置。空的一面看不出先前有什么，内容仍在另一面。

### 1666

例证　[`retainedMoment`](../../PhilosophyLean/HegelLogicSystem.lean#L6499)

在两处真假记录里，若只用首位不同判排斥，则从一条记录返回正得同首位的全体，其中有不同于原条的记录。没有从所得统一恢复任意原记录的方法。

~~~text
∀(x : 𝔹 × 𝔹) . (∀(y : 𝔹 × 𝔹) . back(contrast, λ(z : 𝔹 × 𝔹) . z = x, y) ↔ π₁(y) = π₁(x)) ∧ (∃(y : 𝔹 × 𝔹) . y ≠ x ∧ back(contrast, λ(z : 𝔹 × 𝔹) . z = x, y)) ∧ ¬(∃(recover : (𝔹 × 𝔹 → Prop) → 𝔹 × 𝔹) . ∀(a : 𝔹 × 𝔹) . recover(back(contrast, λ(z : 𝔹 × 𝔹) . z = a)) = a)
~~~

**范围**　保住某一规定同保住全部区别要分开。取首位为准是例子的设计。

### 1667

概念与条件　[`internalDistinction`](../../PhilosophyLean/HegelLogicSystem.lean#L6551)

一项不在返回中，恰在有原来共同排斥的对象而此项不排斥它时。若根本没有共同排斥的对象，任一项都在返回中。

~~~text
∀(A, B : 𝒰) (R : A → B → Prop) (p : A → Prop) (a : A) . (¬back(R, p, a) ↔ (∃(b : B) . against(R, p, b) ∧ ¬R(a, b))) ∧ ((∀(b : B) . ¬against(R, p, b)) ⟶ (∀(x : A) . back(R, p, x)))
~~~

**范围**　后一全称是空条件造成的，不能据此认定各项已积极地得到说明。

## 本质与非本质的外在划分依赖第三者

[GW 11，245 页](<https://hegel.idealismedition.com/text?work=gw-11#page-262>)

> eine Trennung, die in ein Drittes fällt

若将现成的两部分外在地分列，哪部分算本质便取决于在它们以外作比较的一方。

### 1668

例证　[`thirdStandpoint`](../../PhilosophyLean/HegelLogicSystem.lean#L6565)

两标记的相异在同时翻转下不变。单项判断若也不变，便不能只肯定真标记而否定假标记。加入一个随之翻转的参照，则有不变关系每次只选与参照相同的一边。

~~~text
[apart : 𝔹 → 𝔹 → Prop ≔ λ(a, b : 𝔹) . a ≠ b] (∀(i, j : 𝔹) . apart(i, j) ↔ apart(notᵦ(i), notᵦ(j))) ∧ (∀(p : 𝔹 → Prop) . (∀(i : 𝔹) . p(i) ↔ p(notᵦ(i))) ⟶ ¬(p(true) ∧ ¬p(false))) ∧ (∃(p : 𝔹 → 𝔹 → Prop) . (∀(i, j : 𝔹) . p(i, j) ↔ p(notᵦ(i), notᵦ(j))) ∧ p(true, true) ∧ ¬p(false, true) ∧ p(false, false) ∧ ¬p(true, false))
~~~

**范围**　参照给出了选择条件，未说明被选者为何自身是本质。

## 把丰富内容移到假象之内

[GW 11，246–248 页](<https://hegel.idealismedition.com/text?work=gw-11#page-264>)

> aus dem Seyn in den Schein übersetzt

黑格尔问怀疑论留下的假象、唯心论保留的现象还有什么内容。若保留一切原有的杂多，只改它是不是物的说法，问题还在。

### 1669

例证　[`residualContent`](../../PhilosophyLean/HegelLogicSystem.lean#L6578)

若有两种不同内容，把内容与物的标志各记一栏。每一内容都容许相反标志。只定标志不能定内容，反过来也不行。

~~~text
∀(X : 𝒰) (u, v : X) . u ≠ v ⟶ ([showWhat : X × 𝔹 → X ≔ λ(x : X × 𝔹) . π₁(x)] [asThing : X × 𝔹 → 𝔹 ≔ λ(x : X × 𝔹) . π₂(x)] (∀(a : X) . ∃(x, y : X × 𝔹) . showWhat(x) = a ∧ showWhat(y) = a ∧ asThing(x) ≠ asThing(y)) ∧ ¬(∀(x, y : X × 𝔹) . asThing(x) = asThing(y) ⟶ showWhat(x) = showWhat(y)) ∧ ¬(∀(x, y : X × 𝔹) . showWhat(x) = showWhat(y) ⟶ asThing(x) = asThing(y)))
~~~

**范围**　两栏允许任意组合，这才保证独立。未由这一构造裁定各派怎样理解现象。

### 1670

推论　[`appearanceAndBasis`](../../PhilosophyLean/HegelLogicSystem.lean#L6591)

在固定关系下，两组项共同排斥的对象完全相同，恰在两组返回所得内容相同时。

~~~text
∀(A, B : 𝒰) (R : A → B → Prop) (p, q : A → Prop) . SameContent(against(R, p), against(R, q)) ↔ SameContent(back(R, p), back(R, q))
~~~

**范围**　等价依赖使用同一关系，不要求起初两组相同。

### 1671

反例　[`twoMediations`](../../PhilosophyLean/HegelLogicSystem.lean#L6604)

把真假两值上的不等和相等分别作中介，任何原范围的返回结果都一样。可是从单项出发两种中介第一步所得恰好相反。

~~~text
[r : 𝔹 → 𝔹 → Prop ≔ λ(x, y : 𝔹) . x ≠ y] [t : 𝔹 → 𝔹 → Prop ≔ λ(x, y : 𝔹) . x = y] (∀(p : 𝔹 → Prop) . SameContent(back(r, p), back(t, p))) ∧ (∀(x, y : 𝔹) . against(r, λ(z : 𝔹) . z = x, y) ↔ ¬against(t, λ(z : 𝔹) . z = x, y))
~~~

**范围**　能看见返回的结果，仍不能唯一反推出中介。

## 从外在反思转到直接者自身的反思

[GW 11，253–257 页](<https://hegel.idealismedition.com/text?work=gw-11#page-271>)

> immanente Reflexion der Unmittelbarkeit selbst

外在反思把直接者当作已给，仿佛规定是自己另外带来的。下例只取一项判别，检查同一给定能否得到不同的规定。

### 1672

概念与条件　[`reflectedRule`](../../PhilosophyLean/HegelLogicSystem.lean#L2902)

有一种读法能从每个实际给出的值取回相应规则，恰在没有两个情形给出的值一样而规则不同的反例时。

~~~text
∀(X, D, Y : 𝒰) (given : X → Y) (rule : X → D) . (∃(read : {y : Y | ∃(x : X) . given(x) = y} → D) . ∀(x : X) . read(achieved(given, x)) = rule(x)) ↔ ¬(∃(a, b : X) . given(a) = given(b) ∧ rule(a) ≠ rule(b))
~~~

**范围**　只对出现过的值定义读法，也没有推出这项活动无须反思。

### 1673

推论　[`internalRelation`](../../PhilosophyLean/HegelLogicSystem.lean#L2916)

在可判同一的域上，若关系排除自己且联系一切异项，单从每个实际标记恢复该项的整行关系，恰须同标记者同一。

~~~text
∀(X, D : 𝒰) (inst : DecidableEq(X)) (mark : X → D) (r : X → X → Prop) . (∀(x : X) . ¬r(x, x)) ⟶ (∀(x, y : X) . x ≠ y ⟶ r(x, y)) ⟶ ((∃(read : {y : D | ∃(x : X) . mark(x) = y} → X → Prop) . ∀(x : X) . read(achieved(mark, x)) = r(x)) ↔ (∀(x, y : X) . mark(x) = mark(y) ⟶ x = y))
~~~

**范围**　关系自己已能分开任意两项。换成较粗的关系，互异的项也可能同一行。

## 抽象同一与同一对区别的关联

[GW 11，259–262 页及附注一](<https://hegel.idealismedition.com/text?work=gw-11#page-278>)

> die abstracte Identität

比较时说一物与自己处处相同、两物不能处处相同、同一须包含同区别的关联，各有自己的要求。关系返回也有单向和双向的差别。

### 1674

概念与条件　[`determined`](../../PhilosophyLean/HegelLogicSystem.lean#L8165)

任意项依所有给定比较都与自己相合。处处相合必为同一项，恰须每两异项都能找出一处给定比较将它们区别。

~~~text
∀(A, B, I : 𝒰) (f : I → A → B) . (∀(x : A) . Agrees(f, x, x)) ∧ ((∀(x, y : A) . Agrees(f, x, y) ⟶ x = y) ↔ (∀(x, y : A) . x ≠ y ⟶ (∃(i : I) . f(i, x) ≠ f(i, y))))
~~~

**范围**　前句对任何比较族都成立，后句牵涉它是否足够丰富。

### 1675

反例　[`asymmetricReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L8199)

存在两值关系，每项至少关联一项，从假标记返回时包含真标记，从真标记返回却不包含假标记。

~~~text
∃(R : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . ∃(b : 𝔹) . R(x, b)) ∧ inside(R, false, true) ∧ ¬inside(R, true, false)
~~~

**范围**　互相可达没有由单向的返回给出。

### 1676

概念与条件　[`twoDirections`](../../PhilosophyLean/HegelLogicSystem.lean#L8187)

相互都落在对方单项的返回内，恰在两行关系所及相同时。这又等价于两项各自的整个返回范围相同。

~~~text
∀(A, B : 𝒰) (R : A → B → Prop) (x, y : A) . (inside(R, x, y) ∧ inside(R, y, x) ↔ SameContent(R(x), R(y))) ∧ (SameContent(R(x), R(y)) ↔ SameContent(inside(R, x), inside(R, y)))
~~~

**范围**　两行可相同而原项有别。若要再得同一，仍需能分开的条件。

## 一株植物就是一株植物

[GW 11，264–266 页附注二](<https://hegel.idealismedition.com/text?work=gw-11#page-281>)

> eine Pflanze ist – eine Pflanze

回答“一株植物就是一株植物”，说出一句真话，听者仍未得到植物的具体规定。黑格尔接着分析 A 与非 A 中已经用到的否定。

### 1677

例证　[`plantAnswer`](../../PhilosophyLean/HegelLogicSystem.lean#L8213)

有两个都满足 D 的可能对象，其中一个有某性质，另一个没有。给 D 再加上「若 D 则 D」仍是原范围，不能定下该性质。若加入性质本身，剩下者便在这一点上相同。

~~~text
∀(A : 𝒰) (D, p : A → Prop) (a, b : A) . D(a) ⟶ D(b) ⟶ p(a) ⟶ ¬p(b) ⟶ SameContent(λ(x : A) . D(x) ∧ (D(x) ⟶ D(x)), D) ∧ ¬settles(λ(x : A) . D(x) ∧ (D(x) ⟶ D(x)), p) ∧ settles(λ(x : A) . D(x) ∧ p(x), p)
~~~

**范围**　例子要求先有两种待分情形。确定一个性质也只回答了这一点。

### 1678

概念与条件　[`sameGround`](../../PhilosophyLean/HegelLogicSystem.lean#L8224)

各项都不同时满足 p 和非 q，恰在每一满足 p 的项都要求 q 时。

~~~text
∀(A : 𝒰) (p, q : A → Prop) . (∀(a : A) . ¬(p(a) ∧ ¬q(a))) ↔ Requires(p, q)
~~~

**范围**　此处从不能有反例到正面要求用经典反证。若 q 与 p 相同，后一方向就不再有新内容。

## 比较所依据的方面

[GW 11，268–271 页](<https://hegel.idealismedition.com/text?work=gw-11#page-286>)

> Gleichheit und Ungleichheit

同一对东西可以就一个方面说相等，就另一个方面说不等。把比较所据的方面记下来，才能看清相等与不等在同一次比较中的联系。

### 1679

推论　[`completeComparison`](../../PhilosophyLean/HegelLogicSystem.lean#L8235)

固定两项和一组方面。两套读法给出的相等范围相同，恰在它们给出的不等范围相同时。同一读法在同一方面上相等就排除不等。

~~~text
∀(A, B, I : 𝒰) (f, g : I → A → B) (x, y : A) . (SameContent(sameAt(f, x, y), sameAt(g, x, y)) ↔ SameContent(unlikeAt(f, x, y), unlikeAt(g, x, y))) ∧ Excludes(sameAt(f, x, y), unlikeAt(f, x, y))
~~~

**范围**　因为每个方面上的不等按相等之否定来定。没有把不同方面的结果归并在同一个谓词里。

### 1680

例证　[`twoLeaves`](../../PhilosophyLean/HegelLogicSystem.lean#L8246)

两张二位记录首位相同而末位不同。只查首位便相合，查两位便能分开任何两张异记录。对这两张，一方面相同，一方面不同，前一方面相同也不要求在它上面不同。

~~~text
[a : 𝔹 × 𝔹 ≔ ⟨false, false⟩] [b : 𝔹 × 𝔹 ≔ ⟨false, true⟩] a ≠ b ∧ Agrees(λ(x : 𝔹) . π₁, a, b) ∧ (∀(x, y : 𝔹 × 𝔹) . Agrees(leaf, x, y) ⟶ x = y) ∧ sameAt(leaf, a, b, false) ∧ unlikeAt(leaf, a, b, true) ∧ ¬Requires(sameAt(leaf, a, b), unlikeAt(leaf, a, b))
~~~

**范围**　此例由记录的构成保证判准齐备。GW 11，271 页用轶事语气说树叶。莱布尼茨致克拉克第四文 §4、第五文 §§23–26 另有当事者和模态的限定。

## 一起比较时的相依

[GW 11，271–272 页](<https://hegel.idealismedition.com/text?work=gw-11#page-288>)

> die numerische Mehrheit

说数目上有二，还未列出规定的差别。比较同一对东西，须把各在哪一方面相等、在哪一方面不等放在一起读。相等和不等都牵涉同一比较活动。

### 1681

推论　[`comparedTogether`](../../PhilosophyLean/HegelLogicSystem.lean#L8260)

假定既有相同的方面又有不同的方面。把每个相同方面与每个不同方面配成有向的一对，二者必异。可以由这种配合分别刻画两端，却不能要求在同一方面相同与不同互为必要条件。

~~~text
∀(A, B, I : 𝒰) (f : I → A → B) (x, y : A) . (∃(i : I) . sameAt(f, x, y, i)) ⟶ (∃(j : I) . unlikeAt(f, x, y, j)) ⟶ Relational(λ(i, j : I) . sameAt(f, x, y, i) ∧ unlikeAt(f, x, y, j) ∧ i ≠ j, sameAt(f, x, y), unlikeAt(f, x, y)) ∧ ¬(Requires(sameAt(f, x, y), unlikeAt(f, x, y)) ∧ Requires(unlikeAt(f, x, y), sameAt(f, x, y)))
~~~

**范围**　首句的两个见证缺一不可。配合关系本身按两端规定构成，未从一端单独产生另一端。

## 矛盾、排斥与另一端

[GW 11，279–283 页](<https://hegel.idealismedition.com/text?work=gw-11#page-298>)

> auch das Positive

正项与负项各自要求独立，又由排斥对项才是自己。只给相依和排斥两个词，还须看把它们安在哪些项上。

### 1682

推论　[`neitherIsolated`](../../PhilosophyLean/HegelLogicSystem.lean#L348)

若每个承载者有 p 便须有 q，有 q 便须有 p，而有 p 又不容有 q，就没有承载者能有其中任一项。

~~~text
∀(X : 𝒰) (p, q : X → Prop) . Requires(p, q) ⟶ Requires(q, p) ⟶ Excludes(p, q) ⟶ EmptyContent(p) ∧ EmptyContent(q)
~~~

**范围**　两种要求放在同一承载者上才得空。由此还得不到原文所谓解决中所含的肯定面。

### 1683

推论　[`opposedTerms`](../../PhilosophyLean/HegelLogicSystem.lean#L358)

若在指定关系中两端各恰由与对端实例相联来规定，同一项又不能兼当两端，给出第一端一例，必有与它不同且由它联系的第二端实例。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (p, q : X → Prop) . Relational(r, p, q) ⟶ Excludes(p, q) ⟶ (∀(x : X) . p(x) ⟶ (∃(y : X) . q(y) ∧ x ≠ y ∧ r(x, y)))
~~~

**范围**　公式从第一端出发，反向可以另证。此处已允许关系所及的两项有别，自立的矛盾因此还没有说明。

**相关校读证明**　[WdL.otherEndpoint](../companion/WdL.md#s32) · [WdL.selectedLinks](../companion/WdL.md#s33)

## 只记父与子两组人

[GW 11，288–293 页附注三](<https://hegel.idealismedition.com/text?work=gw-11#page-305>)

> Vater und Sohn

在父子关系之外仍可称此人为人，称他为父则要牵涉子。这里仅取父与子两组人，查原来的配对能够恢复到什么程度。

### 1684

反例　[`differentFamilies`](../../PhilosophyLean/HegelLogicSystem.lean#L7488)

分别拿两值为两端编号。一种配合同号相连，另一种异号相连。两种配合在每一端都包括全部编号，却没有一对相同。

~~~text
[r : 𝔹 → 𝔹 → Prop ≔ λ(a, b : 𝔹) . a = b] [s : 𝔹 → 𝔹 → Prop ≔ λ(a, b : 𝔹) . a ≠ b] (∀(a : 𝔹) . (∃(b : 𝔹) . r(a, b)) ∧ (∃(b : 𝔹) . s(a, b))) ∧ (∀(b : 𝔹) . (∃(a : 𝔹) . r(a, b)) ∧ (∃(a : 𝔹) . s(a, b))) ∧ ¬(∃(a, b : 𝔹) . r(a, b) ∧ s(a, b))
~~~

**范围**　两端用两套编号。只保住父与子各自的范围不足以认出谁是谁的父亲。

**相关校读证明**　[WdL.someFamilies](../companion/WdL.md#s34)

## 根据与被根据者的位置

[GW 11，302–312 页](<https://hegel.idealismedition.com/text?work=gw-11#page-321>)

> der formelle Grund

同一内容在根据与被根据者两个位置出现，把这份内容单独写下来就丢失了说明的方向。

### 1685

推论　[`reversibleExplanation`](../../PhilosophyLean/HegelLogicSystem.lean#L370)

把形式根据限定为在各处恰好同真同假，则以第一项为第二项的形式根据，就能反过来以第二项为第一项的形式根据。

~~~text
∀(X : 𝒰) (g, p : X → Prop) . FormalGround(g, p) ⟶ FormalGround(p, g)
~~~

**范围**　这是逐项等价的对称性。实在根据与整项事情的根据还须说明不同内容如何相连。

## 散在现成情状中的条件与无关内容

[GW 11，314–321 页](<https://hegel.idealismedition.com/text?work=gw-11#page-336>)

> vermischt mit Ausserwesentlichem

一件事的条件散在许多现成情状之中，还混着无关的东西。下例先指定相关条件，检验两个场合只在这些方面相合时，条件齐备的判断能否沿用。

### 1686

推论　[`transferConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L384)

若两处在每一所需条件的有无上都相合，且前一处的所需条件已齐备，则后一处的所需条件也齐备。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (present : X → I → Prop) (x, y : X) . SameRelevant(need, present, x, y) ⟶ Complete(need, present, x) ⟶ Complete(need, present, y)
~~~

**范围**　所需项目由参数选定。结论还没有说事情已发生。

## 性质的显现和规律

[GW 11，327–333、342–347 页](<https://hegel.idealismedition.com/text?work=gw-11#page-362>)

> Erscheinung

一件东西在同其他东西的关联中表现其性质。若想把表现中保持的关系写作条件律，就要说明由结果到条件和由条件到结果各用什么。

### 1687

推论　[`lawOfAppearance`](../../PhilosophyLean/HegelLogicSystem.lean#L395)

设事情发生要求条件齐备，且齐备即足以发生。两场合在所需各项上的有无相合，发生与否也相合。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (present : X → I → Prop) (occurs : X → Prop) . ConditionLaw(need, present, occurs) ⟶ (∀(x, y : X) . SameRelevant(need, present, x, y) ⟶ (occurs(x) ↔ occurs(y)))
~~~

**范围**　把两向都给作前提。没有从观察到的先后自动得到这个规律。

## 整体与部分

[GW 11，354–359 页](<https://hegel.idealismedition.com/text?work=gw-11#page-372>)

> das Ganze

部分既按其自身看，又在它们构成的整体中才算部分。以固定必要项目表考察缺失，所取是一个特定方向。

### 1688

推论　[`missingPart`](../../PhilosophyLean/HegelLogicSystem.lean#L402)

给定双向条件律，某场合缺少一个必需项目，事情就不会在这里发生。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (present : X → I → Prop) (occurs : X → Prop) . ConditionLaw(need, present, occurs) ⟶ (∀(i : I) (x : X) . need(i) ⟶ ¬present(x, i) ⟶ ¬occurs(x))
~~~

**范围**　只用发生须具足的方向。没有给出哪些部分可替代、怎样组合，也未说明部分如何依整体而定。

## 由外在表现读回内在

[GW 11，359–369 页](<https://hegel.idealismedition.com/text?work=gw-11#page-383>)

> ein Inneres

从力与表现到内外，黑格尔还追问只算内在的东西为何恰有外在性。先试一种使表现足以读回内在的条件。

### 1689

推论　[`manifestDifference`](../../PhilosophyLean/HegelLogicSystem.lean#L408)

如果有固定的读法从各项外在表现复得内在规定，两个内在规定不同的项就必表现得不同。

~~~text
∀(X, F, I : 𝒰) (inside : X → I) (outside : X → F) (read : F → I) . (∀(x : X) . read(outside(x)) = inside(x)) ⟶ (∀(x, y : X) . inside(x) ≠ inside(y) ⟶ outside(x) ≠ outside(y))
~~~

**范围**　一个内在规定可以有多种表现，反方向的差别没有保证。

## 表露中的否定性与自身活动

[GW 11，370–381 页](<https://hegel.idealismedition.com/text?work=gw-11#page-392>)

> Negativität

表露若只让另一方可以从中读回自身，还须问它的变化怎样是自己的活动。

### 1690

反例　[`twoMovements`](../../PhilosophyLean/HegelLogicSystem.lean#L7566)

在两值上保持原样地表露。内在、外在过程都保持不变可使两路一致，都逐步翻转也可使两路一致。保持与翻转确为不同的过程。

~~~text
continueBy((id : 𝔹 → 𝔹), id, id) ∧ continueBy(id, notᵦ, notᵦ) ∧ id ≠ notᵦ
~~~

**范围**　每次都能读回，仍需另给过程。这个例子不足以概括黑格尔对斯宾诺莎或莱布尼茨的整个评议。

## 实在的可能性所依的全部条件

[GW 11，381–393 页](<https://hegel.idealismedition.com/text?work=gw-11#page-403>)

> Umstände, Bedingungen einer Sache

实在的可能性涉及事情所处的全部情形。下例把有关情状固定，检验在这些条件下所得的必然性。

### 1691

概念与条件　[`realPossibility`](../../PhilosophyLean/HegelLogicSystem.lean#L420)

在发生与条件齐备互为充分必要条件的设定下，某处条件齐备，恰在一切与该处相关条件有无相同的场合都发生时。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (present : X → I → Prop) (occurs : X → Prop) . ConditionLaw(need, present, occurs) ⟶ (∀(x : X) . Complete(need, present, x) ↔ RelativeNecessity(need, present, occurs, x))
~~~

**范围**　反推要把原处本身也算进去。这一读法没有说明条件自身从哪里来。

### 1692

反例　[`necessityStillRelative`](../../PhilosophyLean/HegelLogicSystem.lean#L428)

只用一个必需条件便可使双向条件律成立，结果在保持真标记处条件的所有场合成立，却在假标记处不成立。

~~~text
∃(n : 𝟙 → Prop) (p : 𝔹 → 𝟙 → Prop) (a : 𝔹 → Prop) . ConditionLaw(n, p, a) ∧ RelativeNecessity(n, p, a, true) ∧ ¬a(false)
~~~

**范围**　假标记处缺了条件。固定条件的必然未遍及所有场合。

## 因果的返回与概念

[GW 11，394–409 页至 GW 12，11–16 页](<https://hegel.idealismedition.com/text?work=gw-11#page-425>)

> Die Wechselwirkung

原因作用于另一端，结果又回到原因。若只把相互作用记作图中的关系，就须另问有后继、会返回和返回可逆之间各差了哪些条件。

### 1693

推论　[`reciprocal`](../../PhilosophyLean/HegelLogicSystem.lean#L443)

若 x 作用于 y，y 也作用于 x，则从 x 和从 y 出发各有一条两步返回自身的路。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (x, y : X) . r(x, y) ⟶ r(y, x) ⟶ Through(r, r, x, x) ∧ Through(r, r, y, y)
~~~

**范围**　没有指定两项有别。也没有从普通因果关系推出第二向。

### 1694

反例　[`serialWithoutReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L447)

自然数上有一种关系，每项都有后继，却没有任何项能沿它两步回到自身。

~~~text
∃(r : ℕ → ℕ → Prop) . (∀(x : ℕ) . ∃(y : ℕ) . r(x, y)) ∧ (∀(x : ℕ) . ¬Through(r, r, x, x))
~~~

**范围**　例子排除了两步返回。定理只提出这一长度的要求。

### 1695

推论　[`uniqueReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L7585)

若先从表现返回、再表现能还原每个表现，又有一种读法能由表现还原每个起点，则两种返回对每个表现给出同一项。

~~~text
∀(X, A : 𝒰) (f : X → A) (g, h : A → X) . (∀(a : A) . f(g(a)) = a) ⟶ (∀(x : X) . h(f(x)) = x) ⟶ (∀(a : A) . g(a) = h(a))
~~~

**范围**　共用同一个去程函数。单有一个回路给不出这些反演条件，更未由此推得自由。

## 划分的完整性与各个种之间的排他关系

[1816 年《逻辑学》概念论，GW 12，32–52、80–83 页](<https://hegel.idealismedition.com/text?work=gw-12#page-86>)

> subjective Vollständigkeit

已经发现了这些种，与用「非此即彼」排尽别的种之间有距离。此处把属种关系中的覆盖、属内性、相互排他逐一列作条件。

### 1696

推论　[`uniqueSpecies`](../../PhilosophyLean/HegelLogicSystem.lean#L470)

若属内各项都有所归种，各种只在属内且彼此排他，则每个属内个体恰归入一个种。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(x : X) . genus(x) ⟶ (∃(s : S) . species(s, x) ∧ (∀(t : S) . species(t, x) ⟶ t = s)))
~~~

**范围**　这一步只需覆盖和排他。不能由此证明种已列全，也没有规定每种都有实例。

## 玫瑰不红，玫瑰不是象

[GW 12，68–71 页](<https://hegel.idealismedition.com/text?work=gw-12#page-73>)

> die Rose ist nicht roth

否定玫瑰为红仍保留颜色这一范围。第 70 页列出玫瑰不是象、知性不是桌子等说法。黑格尔称这些话虽正确却荒谬无味，继而说它们连判断也算不上。下例只比较共同领域的保留与失去。

### 1697

推论　[`negationInSphere`](../../PhilosophyLean/HegelLogicSystem.lean#L476)

在给定的完整划分下，一个属内项不在指定种，就在某个别种。若连属也不在，则一切列出的种都不在。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(s : S) (x : X) . (genus(x) ⟶ ¬species(s, x) ⟶ (∃(t : S) . t ≠ s ∧ species(t, x))) ∧ (¬genus(x) ⟶ (∀(t : S) . ¬species(t, x))))
~~~

**范围**　第一句有属内前提。第二句只说明此表的项都不适用，无从确定另一领域有何规定。

## 反思判断从个别走向全体

[GW 12，71–81 页](<https://hegel.idealismedition.com/text?work=gw-12#page-80>)

> die Allheit

反思判断从个别推向全体，还得问全体若只是把一个又一个个别合起来，普遍性如何取得。

### 1698

反例　[`oneSubjectDoesNotExhaust`](../../PhilosophyLean/HegelLogicSystem.lean#L486)

可有一个属和一个性质，某个体同时具备二者，却没有该属每个体都具备该性质的关系。

~~~text
∃(g, q : 𝔹 → Prop) . (∃(x : 𝔹) . g(x) ∧ q(x)) ∧ ¬Requires(g, q)
~~~

**范围**　该项只反驳由一个例子推广的推法，没有论证所给性质与属不相容。

## 这样的房子是好的

[GW 12，84–89 页](<https://hegel.idealismedition.com/text?work=gw-12#page-92>)

> das Haus so und so beschaffen ist gut

判断中指明房子有怎样的构造，才问这些规定同房子应当怎样有何关系。模型用各个种的必要条件来试。

### 1699

推论　[`assessmentFails`](../../PhilosophyLean/HegelLogicSystem.lean#L497)

给完整划分及个体的所属种，若个体缺了该种标准要求的一项，就找不到它所归的另一个或同一个种使它满足该种的全部要求。

~~~text
∀(X, I, S : 𝒰) (present : X → I → Prop) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(s : S) (x : X) . species(s, x) ⟶ (∀(norm : S → I → Prop) (i : I) . norm(s, i) ⟶ ¬present(x, i) ⟶ ¬(∃(t : S) . species(t, x) ∧ Adequate(norm, present, t, x))))
~~~

**范围**　须由实际所属来选标准。缺项已使评价落空，只用划分的排他性，未规定好房子的具体要求。

## 推论的中项

[GW 12，90–105 页](<https://hegel.idealismedition.com/text?work=gw-12#page-100>)

> Cajus ist ein Mensch

以人作中项，从一切人皆有死和盖乌斯是人得出他有死。改让个别者作中项，须分辨两个规定在这个别者身上的共现与两规定之间普遍的联结。

### 1700

推论　[`firstFigure`](../../PhilosophyLean/HegelLogicSystem.lean#L507)

若 x 在某种内，且该种的每一项都满足 q，则 x 满足 q。

~~~text
∀(X, S : 𝒰) (species : S → X → Prop) (x : X) (s : S) (q : X → Prop) . species(s, x) ⟶ Requires(species(s), q) ⟶ q(x)
~~~

**范围**　仅使用归种和一个全称前提，尚未说明为何这项种别同 q 有必然联系。

### 1701

反例　[`singularMiddleFails`](../../PhilosophyLean/HegelLogicSystem.lean#L511)

有两个关于自然数的规定，某个数兼有二者，但由哪一个都不能普遍推出另一个。

~~~text
∃(p, q : ℕ → Prop) . (∃(x : ℕ) . p(x) ∧ q(x)) ∧ ¬Requires(p, q) ∧ ¬Requires(q, p)
~~~

**范围**　共同实例给出存在联系，反例保留了该实例。

### 1702

推论　[`quantityOnly`](../../PhilosophyLean/HegelLogicSystem.lean#L518)

两项的量各等于同一个中项的量，则两项的量相等。

~~~text
∀(X : 𝒰) (size : X → ℕ) (x, y, m : X) . size(x) = size(m) ⟶ size(y) = size(m) ⟶ size(x) = size(y)
~~~

**范围**　只把所量数值放入等式。关于东西本身是否同一，式中没有条件。

## 中项写成所有个别者

[GW 12，111–115 页](<https://hegel.idealismedition.com/text?work=gw-12#page-119>)

> Alle Einzelne

归纳用被检的个别者承载推论。以下把可推广的判断范围放大到任意谓词，再考察遗漏一项时的后果。

### 1703

概念与条件　[`inductionCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L522)

任意判断只要在该属已见的各项上成立，就在整个属内成立，恰在该属各项都已见时。

~~~text
∀(X : 𝒰) (seen, g : X → Prop) . (∀(p : X → Prop) . (∀(x : X) . g(x) ⟶ seen(x) ⟶ p(x)) ⟶ Requires(g, p)) ↔ Requires(g, seen)
~~~

**范围**　反向可取「已经见过」本身作判断。若另限可推广的性质，或只求一定可信程度，不受这个结论直接支配。

## 类比中已经相似的标志与所推的规定

[GW 12，115–121 页](<https://hegel.idealismedition.com/text?work=gw-12#page-121>)

> in einigen Merkmahlen ähnlich

类比若只说几处相似，不能交代为何所比的规定也该相同。以条件律给出一种足够强的根据。

### 1704

推论　[`groundedAnalogy`](../../PhilosophyLean/HegelLogicSystem.lean#L529)

若有双向条件律，两项在每个所需条件上同具同缺，且第一项有结果，则第二项也有该结果。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (present : X → I → Prop) (occurs : X → Prop) . ConditionLaw(need, present, occurs) ⟶ (∀(x, y : X) . SameRelevant(need, present, x, y) ⟶ occurs(x) ⟶ occurs(y))
~~~

**范围**　挑选相关条件和证明其足够的工作都在前提中。相似的地方多没有替代它们。

## 选言推论和对象性

[GW 12，121–129 页](<https://hegel.idealismedition.com/text?work=gw-12#page-129>)

> im disjunctiven Schlusse

按自己的各个种完整展开的普遍者，允许借排除作断定。下一段转到概念与对象性，提到从神的概念到其定在的证明，并追问说的究竟是哪一种有。

### 1705

推论　[`disjunctive`](../../PhilosophyLean/HegelLogicSystem.lean#L534)

给定完整划分，种别可判同一。属内一项若不落入指定种以外任何一种，就落入该种，并具备该种所要求的任一性质。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(x : X) (s : S) (inst : DecidableEq(S)) . genus(x) ⟶ (∀(t : S) . t ≠ s ⟶ ¬species(t, x)) ⟶ (∀(q : X → Prop) . Requires(species(s), q) ⟶ species(s, x) ∧ q(x)))
~~~

**范围**　至少属于某种来自穷尽前提。排除列外可能性的工作无法由排除列内各项自动完成。

### 1706

反例　[`noSensoryInstance`](../../PhilosophyLean/HegelLogicSystem.lean#L7734)

可以在单元素域中用函数为每项恰好指定一个真假标号，确实都有标号，却没有任何一项被记作已感知。

~~~text
∃(p : 𝟙 → 𝔹 → Prop) (f : 𝟙 → 𝔹) (recorded : 𝟙 → Prop) . (∀(x : 𝟙) (i : 𝔹) . p(x, i) ↔ f(x) = i) ∧ (∀(x : 𝟙) . ∃(i : 𝔹) . p(x, i)) ∧ ¬(∃(x : 𝟙) . recorded(x))
~~~

**范围**　记作已感知是另一个谓词。模型只显示函数取值不保证感性登记，未把黑格尔说的对象性等同于感知。

## 机械过程中规定在客体之间的传递

[GW 12，133–146 页](<https://hegel.idealismedition.com/text?work=gw-12#page-144>)

> Mittheilung

机械过程中一个规定由一个客体传到另一个。在这个限度内可用两段承接，分段考察什么条件到了下一项。

### 1707

推论　[`communication`](../../PhilosophyLean/HegelLogicSystem.lean#L555)

若第一种联系把起始规定传成中间规定，第二种联系又从中间规定传成末项规定，那么经过同一中项的复合联系总从起始规定传到末项规定。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (p, q, t : X → Prop) . Carries(r, p, q) ⟶ Carries(s, q, t) ⟶ Carries(Through(r, s), p, t)
~~~

**范围**　没有答应每一处都能找到中项。若没有路，沿全部路的保证仍然成立。

## 化学过程里的中性

[GW 12，148–153 页](<https://hegel.idealismedition.com/text?work=gw-12#page-156>)

> ruhige Neutralität

在产物中原来有别的两端归于中性，中性本身后来又成为再现对立的可能性。取某一项规定，检查它是否原样传下去。

### 1708

推论　[`neutralization`](../../PhilosophyLean/HegelLogicSystem.lean#L562)

起点有某规定，有一次所考察的过程把它带到没有这项规定的终点，则该过程并不普遍保留此规定。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (p : X → Prop) (x, z : X) . p(x) ⟶ r(x, z) ⟶ ¬p(z) ⟶ ¬Carries(r, p, p)
~~~

**范围**　已有一个失去规定的实例。没有从化学性推出所有差别都消失，也未说明怎样再生。

## 目的把工具插入自身与对象之间

[GW 12，154–172 页](<https://hegel.idealismedition.com/text?work=gw-12#page-171>)

> Das Werkzeug erhält sich

有限目的需要手段。工具在外物之间承受作用，直接享受过去了，工具却可保存。下面明确列出使每一段活动都能达到预期结果的额外前提。

### 1709

推论　[`realized`](../../PhilosophyLean/HegelLogicSystem.lean#L578)

设合格起点都有准备步骤，所准备的都合用，合用的都能行动，行动的结果全部达标。则每个合格起点都有经过中项达到目标的终点。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (p, m, goal : X → Prop) . Means(r, s, p, m, goal) ⟶ (∀(x : X) . p(x) ⟶ (∃(z : X) . Through(r, s, x, z) ∧ goal(z)))
~~~

**范围**　结论说有一路，前提却保证每路都成。也没要求同一工具在使用之后仍在。

**相关校读证明**　[WdL.noFailure](../companion/WdL.md#s35) · [WdL.fallibleUse](../companion/WdL.md#s36)

## 从维持生命到类

[GW 12，173–192 页](<https://hegel.idealismedition.com/text?work=gw-12#page-194>)

> DIE GATTUNG

个体把外在对象纳入自己的过程，再生产自己，继而出现另一个个体。把一次结束后还能继续和产生另一个个体分别写出。

### 1710

推论　[`reproduction`](../../PhilosophyLean/HegelLogicSystem.lean#L596)

若上一步两段手段的目标就是起始规定，则从有此规定的项出发，任给自然数轮次，都能走完这些轮，终点仍有此规定。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (p, m : X → Prop) . Means(r, s, p, m, p) ⟶ (∀(x : X) . p(x) ⟶ (∀(n : ℕ) . ∃(y : X) . Rounds(Through(r, s), n, x, y) ∧ p(y)))
~~~

**范围**　零轮可留原处。各轮可以选不同的项，也可以全不变。没有得出同一个个体永存。

**相关校读证明**　[WdL.standstill](../companion/WdL.md#s37) · [WdL.countedWear](../companion/WdL.md#s38) · [WdL.laterExhaustion](../companion/WdL.md#s39)

### 1711

推论　[`genusContinues`](../../PhilosophyLean/HegelLogicSystem.lean#L607)

给定完整划分，若已经有异于 x 的 y 属于某一种，就有异于 x 而在属内的项。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(s : S) (x, y : X) . y ≠ x ⟶ species(s, y) ⟶ (∃(z : X) . genus(z) ∧ z ≠ x))
~~~

**范围**　见证就是 y。没有假定 x 本属此类，未证明产生 y 的过程，也没有把死亡写进前提。

### 1712

概念与条件　[`genusReflexivity`](../../PhilosophyLean/HegelLogicSystem.lean#L7847)

若每一类都有实例，并且在类上操作同在个体上操作后取类一致，则类上操作逐项不变，恰在个体经操作后所属类不变时。

~~~text
∀(X, A : 𝒰) (kind : X → A) (view : X → X) (act : A → A) . (∀(a : A) . ∃(x : X) . kind(x) = a) ⟶ (∀(x : X) . act(kind(x)) = kind(view(x))) ⟶ ((∀(a : A) . act(a) = a) ↔ (∀(x : X) . kind(view(x)) = kind(x)))
~~~

**范围**　从类的全部实例读回去才需覆盖。维持分类没有说明类怎样以自身为对象。

## 经由划分的证明

[GW 12，199–220 页](<https://hegel.idealismedition.com/text?work=gw-12#page-222>)

> Bey der Eintheilung

综合认识展开为定义、划分和定理。要把关于各特殊者的证明合成对普遍者的证明，划分的范围会影响所得结论。

### 1713

概念与条件　[`byDivision`](../../PhilosophyLean/HegelLogicSystem.lean#L614)

给定完整划分，属中凡物都有某规定，恰在逐个种看也都如此时。

~~~text
∀(X, S : 𝒰) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(p : X → Prop) . Requires(genus, p) ↔ (∀(s : S) . Requires(species(s), p)))
~~~

**范围**　由属到种只用属内性，由各种到属只用覆盖。互斥性并非两步所需。

## 善的实行还有障碍

[GW 12，220–236 页](<https://hegel.idealismedition.com/text?work=gw-12#page-238>)

> Ausführung des Guten Hindernissen

善作为目的并不保证实现。客观世界自有进程，善甚至可能只剩应当。把行动、对象具备的规定、认识者所得分开，看须添哪些条件。

### 1714

推论　[`fromKindsToGoal`](../../PhilosophyLean/HegelLogicSystem.lean#L628)

若每个种的实例都实际具备目标所需的每项规定，在给定完整划分下，每一属内实例就已具备目标的全部条件。

~~~text
∀(X, I, S : 𝒰) (need : I → Prop) (present : X → I → Prop) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(s : S) (i : I) . need(i) ⟶ Requires(species(s), λ(x : X) . present(x, i))) ⟶ Requires(genus, Complete(need, present))
~~~

**范围**　性质在各个种处已给定，推论负责合并。条件齐备还没有给出现实活动。

### 1715

推论　[`recognizedResult`](../../PhilosophyLean/HegelLogicSystem.lean#L635)

假定各个种都在属内，互不重叠且穷尽全属。每个属员都能进入准备步骤，准备的结果都是手段，每个手段都能起作用，所得结果又都归入该属。若各种的每个实例都具备所需的每项规定，且所知与实际逐项相合，从属内任一点出发走任给轮数，就总有一条路使末项所知的规定包含所需各项。

~~~text
∀(X, I, S : 𝒰) (need : I → Prop) (present : X → I → Prop) (genus : X → Prop) (species : S → X → Prop) . Division(genus, species) ⟶ (∀(r, s : X → X → Prop) (means : X → Prop) . Means(r, s, genus, means, genus) ⟶ (∀(t : S) (i : I) . need(i) ⟶ Requires(species(t), λ(x : X) . present(x, i))) ⟶ (∀(known : X → I → Prop) . Accurate(known, present) ⟶ (∀(x : X) . genus(x) ⟶ (∀(n : ℕ) . ∃(y : X) . Rounds(Through(r, s), n, x, y) ∧ Complete(need, known, y)))))
~~~

**范围**　手段有效和认识准确预先给了。结论没有从善的要求排除障碍，也不是对一切目的的保证。

## 向前规定与开端的保存

[GW 11，35 页及 GW 12，242、249–253 页](<https://hegel.idealismedition.com/text?work=gw-12#page-255>)

> erhält sich in seinem Andersseyn

方法在向前规定时把已有内容带到新阶段。把保存读成每一原谓词仍照原义适用，会限制终点与开端之间可能发生的差异。

### 1716

推论　[`preservedAlong`](../../PhilosophyLean/HegelLogicSystem.lean#L652)

给定每一步都保留原有各项规定的关系。沿任何有限多步的路，起点所有的每一规定在终点也有。

~~~text
∀(X, F : 𝒰) (v : X → F → Prop) (r : X → X → Prop) . Preserves(v, r) ⟶ (∀(x, y : X) (n : ℕ) . Rounds(r, n, x, y) ⟶ (∀(f : F) . v(x, f) ⟶ v(y, f)))
~~~

**范围**　所用规定表始终同一。若规定的作用与意义在后一步已改变，这种保留条件就须重写。

### 1717

推论　[`returnCannotErase`](../../PhilosophyLean/HegelLogicSystem.lean#L665)

在每步都保留的前提下，若从开头到了中间，多出一项原来没有的规定，再走到终点，则开头各项仍有，终点与开头的内容又不全同。

~~~text
∀(X, F : 𝒰) (v : X → F → Prop) (r : X → X → Prop) . Preserves(v, r) ⟶ (∀(start, middle, finish : X) (m, n : ℕ) . Rounds(r, m, start, middle) ⟶ Rounds(r, n, middle, finish) ⟶ Difference(v(middle), v(start)) ⟶ (∀(f : F) . v(start, f) ⟶ v(finish, f)) ∧ ¬SameContent(v(start), v(finish)))
~~~

**范围**　同一个新增项作区别的证据。返回最初问题不必让这一项又失掉。

## 理念自由地放出自身

[GW 12，252–253 页](<https://hegel.idealismedition.com/text?work=gw-12#page-258>)

> die Idee sich selbst frey entläßt

末尾谈到自然时，黑格尔把理念自由地放出自身同此前主观概念向对象性的过渡区别开来。下例另取逻辑上的闭合与从外在者回读的条件，查它们对外在关系的约束。

### 1718

反例　[`releaseUnderdetermined`](../../PhilosophyLean/HegelLogicSystem.lean#L7992)

若两点经有限承接能互达，从二者可得的范围相同。把每项配一个真假位，就有可读回的放出和两种不同外部关系，二者经回读取像都恰给原来的可达关系。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (x, y : X) . Arises(r, x, y) ⟶ Arises(r, y, x) ⟶ (∀(z : X) . Arises(r, x, z) ↔ Arises(r, y, z)) ∧ (∃(emit : X → X × 𝔹) (readBack : X × 𝔹 → X) (s, t : X × 𝔹 → X × 𝔹 → Prop) . (∀(a : X) . readBack(emit(a)) = a) ∧ (∀(a, c : X) . (∃(u, v : X × 𝔹) . readBack(u) = a ∧ readBack(v) = c ∧ s(u, v)) ↔ Arises(r, a, c)) ∧ (∀(a, c : X) . (∃(u, v : X × 𝔹) . readBack(u) = a ∧ readBack(v) = c ∧ t(u, v)) ↔ Arises(r, a, c)) ∧ s ≠ t)
~~~

**范围**　取像问有无一对代表相联，不要求每对代表都相联。这个自由度不足以规定空间、时间与自然自身的形态。

## 再读同一和差异的两个命题

[GW 11，258–272 页](<https://hegel.idealismedition.com/text?work=gw-11#page-277>)

> Identität, der Verschiedenheit

一项和自身相同，两个项因比较而显出不同，既能同时成立，又各有条件。这里把所许的整张属性表和用来区分它们的编号分开。

### 1719

例证　[`twoLaws`](../../PhilosophyLean/HegelLogicSystem.lean#L7448)

有一种真假值函数，每项的值都与它自己相等，异项的值又相异。

~~~text
∃(f : 𝔹 → 𝔹) . (∀(x : 𝔹) . f(x) = f(x)) ∧ (∀(x, y : 𝔹) . x ≠ y ⟶ f(x) ≠ f(y))
~~~

**范围**　可直接取恒等函数。这只验两句可同真，未证明后一条件由前一条件推出。

### 1720

例证　[`twoLeaves`](../../PhilosophyLean/HegelLogicSystem.lean#L7453)

给任意所列方面上的性质表，都能以不同的两个编号各配同样内容的表，第一张正是所给表。

~~~text
∀(I : 𝒰) (p : I → Prop) . ∃(v : 𝔹 → I → Prop) (x, y : 𝔹) . x ≠ y ∧ v(x) = p ∧ SameContent(v(x), v(y))
~~~

**范围**　另一条同名的树叶例允许再看一项就分开。这里不再添方面，也没有由编号有别证实自然中确有完全相同的叶子。

## 向东走过的路与负号的作用

[GW 11，273–278 页](<https://hegel.idealismedition.com/text?work=gw-11#page-293>)

> Eine Stunde Wegs nach Osten

向东走一段再向西走回来，位移、这段路本身的长度和所付的两次功夫有不同算法。随后加减法的符号又进到乘法之中。

### 1721

例证　[`oneRoad`](../../PhilosophyLean/HegelLogicSystem.lean#L7459)

正长 d 减去自身得零，加到自身得两倍。零小于 d，d 又小于两倍。

~~~text
∀(d : ℕ) . 0 < d ⟶ d ∸ d = 0 ∧ d + d = 2 · d ∧ d ∸ d < d ∧ d < d + d
~~~

**范围**　把行程两次都按同一长度计。没有把功夫、用时和位移混作一种量。

### 1722

例证　[`signAction`](../../PhilosophyLean/HegelLogicSystem.lean#L7463)

取正号的作用为保持、负号的作用为翻转。所得二元运算可交换，两个负号得正。把正号自己翻转则得不到正。

~~~text
[f : 𝔹 → 𝔹 → 𝔹 ≔ λ(x, y : 𝔹) . if x = true then y else notᵦ(y)] (∀(x, y : 𝔹) . f(x, y) = f(y, x)) ∧ f(false, false) = true ∧ notᵦ(true) ≠ true
~~~

**范围**　只算符号。保持与翻转的选法是模型的输入，没有由交换性独自导出整张表。

## 由两端各自的记录重建相互联系

[GW 11，279–283 页](<https://hegel.idealismedition.com/text?work=gw-11#page-298>)

> Der Widerspruch

只保留互相支持的角色，又想回到原来的联系。检验把两端分别投影之后，重建时是否还在用原关系。

### 1723

概念与条件　[`restorePairs`](../../PhilosophyLean/HegelLogicSystem.lean#L7474)

先取起点有 p、终点有 q 且由 r 相连的各对。分别取出能配上的起点和终点，仍用 r 配合，逐对恰好复得原来的那些对。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (p, q : X → Prop) (x, y : X) . pairCore(r, λ(a : X) . ∃(b : X) . pairCore(r, p, q, a, b), λ(b : X) . ∃(a : X) . pairCore(r, p, q, a, b), x, y) ↔ pairCore(r, p, q, x, y)
~~~

**范围**　若删掉 r，仅有两端名单就没有这个结论。也没有取回从未配成的孤项。

## 天真无过也可以尚无德性

[GW 11，284–288 页](<https://hegel.idealismedition.com/text?work=gw-11#page-301>)

> auch die Unschuld ist dieser Mangel

黑格尔说德性还包含斗争，恶习有自己的对立活动。天真也缺少这种德性，不能就说是恶习。

### 1724

推论　[`lackIsNotVice`](../../PhilosophyLean/HegelLogicSystem.lean#L7483)

若有一例既无德性也无恶习，则由无德性不能普遍推出有恶习。

~~~text
∀(X : 𝒰) (virtue, vice : X → Prop) (x : X) . ¬virtue(x) ∧ ¬vice(x) ⟶ ¬Requires(λ(y : X) . ¬virtue(y), vice)
~~~

**范围**　这个见证由原文的天真例提供线索。推论不另定义德性或恶习的积极内容。

## 形式、质料与实在根据

[GW 11，294–313 页](<https://hegel.idealismedition.com/text?work=gw-11#page-314>)

> Form und Materie

把一种质料随不同形式而出现，同从已经在一物中相联的规定推出另一物中的联系，分开检查。

### 1725

推论　[`matterNeedsForm`](../../PhilosophyLean/HegelLogicSystem.lean#L7499)

若每次把质料与形式合成的结果都能读回所用形式，则固定质料，取不同形式必得不同结果。

~~~text
∀(X, A, B : 𝒰) (encode : A → B → X) (read : X → B) . (∀(a : A) (b : B) . read(encode(a, b)) = b) ⟶ (∀(a : A) (u, v : B) . u ≠ v ⟶ encode(a, u) ≠ encode(a, v))
~~~

**范围**　把第二个参数读作形式。结论依赖能从成品读回的前提，未说明形式如何使质料自身成形。

### 1726

概念与条件　[`realLink`](../../PhilosophyLean/HegelLogicSystem.lean#L7505)

若已有一个 p、q 兼具的实例，那么允许从任何一个这样的实例把 q 推给任何有 p 的项，恰等于预设凡 p 都有 q。

~~~text
∀(X : 𝒰) (p, q : X → Prop) . (∃(x : X) . p(x) ∧ q(x)) ⟶ ((∀(x, y : X) . p(x) ⟶ q(x) ⟶ p(y) ⟶ q(y)) ↔ Requires(p, q))
~~~

**范围**　没有最初的共同实例，前一普遍许可就可能为空。归纳联系从何而来仍须交代。

### 1727

反例　[`coPresence`](../../PhilosophyLean/HegelLogicSystem.lean#L7511)

可有一处兼具 p、q，另一处仍有 p 却无 q。

~~~text
∃(p, q : 𝔹 → Prop) . p(true) ∧ q(true) ∧ p(false) ∧ ¬q(false)
~~~

**范围**　一次同现本身没有使任一项成为另一项的充分根据。

## 试验条件下物的性质的显现

[GW 11，321–330 页](<https://hegel.idealismedition.com/text?work=gw-11#page-344>)

> DAS DING UND SEINE EIGENSCHAFTEN

下例把性质的表现写成物具有相应性状且试验条件得到满足，检验这些条件至少有一次能实现的作用。

### 1728

概念与条件　[`testsRecover`](../../PhilosophyLean/HegelLogicSystem.lean#L7516)

在每种试验下，「p 且合条件」与「q 且合条件」同真假，恰等价于只要存在一次合条件的试验，p、q 就同真假。

~~~text
∀(I : 𝒰) (tests : I → Prop) (p, q : Prop) . (∀(i : I) . p ∧ tests(i) ↔ q ∧ tests(i)) ↔ (∃(i : I) . tests(i)) ⟶ (p ↔ q)
~~~

**范围**　若从无可行试验，两边的表现都空，p、q 仍可有别。这里假定在适当条件下性状必定表现。

## 两种质料在同一点

[GW 11，331–340 页](<https://hegel.idealismedition.com/text?work=gw-11#page-356>)

> Porosität

以孔隙解释物中多种质料，一面要求它们到处互入，一面又坚持互斥。下列构造改变所取范围的大小，检查两项要求针对同一点时的后果。

### 1729

推论　[`noOccupiedPoint`](../../PhilosophyLean/HegelLogicSystem.lean#L7525)

若两项占有完全相同的点，却在每一点上又彼此排斥，则没有一点被其中任何一项占有。

~~~text
∀(X : 𝒰) (p, q : X → Prop) . SameContent(p, q) ⟶ Excludes(p, q) ⟶ EmptyContent(p) ∧ EmptyContent(q)
~~~

**范围**　在同一个物中各有所在，比逐点同在的条件弱得多。点选得多小无关此推论。

## 现象、法则与相反的世界

[GW 11，341–353 页](<https://hegel.idealismedition.com/text?work=gw-11#page-363>)

> im Gesetze der Bewegung des Falls

用时间与空间说明规律中的联系，再看两个相对的世界能否仅由一一对应来理解。

### 1730

例证　[`fallData`](../../PhilosophyLean/HegelLogicSystem.lean#L7530)

自然数时间零和一处，时间与时间的平方相等。到二处二者就不等。

~~~text
(∀(t : ℕ) . t ≤ 1 ⟶ t = t · t) ∧ 2 ≠ 2 · 2
~~~

**范围**　有限的相同表现未定直线还是平方。未重做下落的物理证明。

### 1731

例证　[`invertedPoles`](../../PhilosophyLean/HegelLogicSystem.lean#L7537)

把两个极用真假表示。翻转两次总回原极，翻转一次总不同。

~~~text
∀(p : 𝔹) . notᵦ(notᵦ(p)) = p ∧ notᵦ(p) ≠ p
~~~

**范围**　GW 11，351 页用磁极和电作例。能逆转的对应在每一点上都可改变规定。

## 部分、外现和后续

[GW 11，354–375 页](<https://hegel.idealismedition.com/text?work=gw-11#page-374>)

> Das Ganze

整体与部分彼此规定，力表现为外在的变化。分别追问不断分下去与根据外在的一步继续下去的条件。

### 1732

例证　[`divisionDepth`](../../PhilosophyLean/HegelLogicSystem.lean#L7540)

自然数上有一项关系，没有一项是自身的部分，而每一项各有一部分，这个部分又有部分。

~~~text
∃(part : ℕ → ℕ → Prop) . (∀(n : ℕ) . ¬part(n, n)) ∧ (∀(n : ℕ) . ∃(m : ℕ) . part(m, n) ∧ (∃(k : ℕ) . part(k, m)))
~~~

**范围**　结论只要求两层，且对每个起点都可再用。这里没有要求部分关系传递或满足材料上的分割条件。

### 1733

概念与条件　[`manifestation`](../../PhilosophyLean/HegelLogicSystem.lean#L7551)

给出表现函数和内在的下一步。能在表现上定义统一的下一步，同先行内在一步再表现处处吻合，恰在当前同表现必保证下一步也同表现时。

~~~text
∀(X, A : 𝒰) (s : X → A) (m : X → X) . (∃(f : A → A) . continueBy(s, m, f)) ↔ (∀(x, y : X) . s(x) = s(y) ⟶ s(m(x)) = s(m(y)))
~~~

**范围**　对未曾出现的表现值也要配去向，证明对它们取原值。条件不保证能从表现读回全部内在规定。

## 条件与因果的进一步要求

[GW 11，381–404 页](<https://hegel.idealismedition.com/text?work=gw-11#page-406>)

> Nothwendigkeit

实在必然性还带着预设，转向绝对必然性时涉及预设自身如何被设定。下列推理只把先决条件的适用范围扩展到一切场合。

### 1734

概念与条件　[`allConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L7572)

在双向条件律下，结果处处发生，恰在每一所需项处处出现时。

~~~text
∀(X, I : 𝒰) (n : I → Prop) (p : X → I → Prop) (a : X → Prop) . ConditionLaw(n, p, a) ⟶ ((∀(x : X) . a(x)) ↔ (∀(i : I) . n(i) ⟶ (∀(x : X) . p(x, i))))
~~~

**范围**　把「所有场合」加上去只是加强前提。没有由此说明条件怎样成为结果自身的设定。

### 1735

推论　[`transmitted`](../../PhilosophyLean/HegelLogicSystem.lean#L7579)

若两种联系都把起点的每个规定保留到终点，则先后经过它们且共用中项的复合联系也保留各项规定。

~~~text
∀(X, I : 𝒰) (r, t : X → X → Prop) (p : X → I → Prop) . Preserves(p, r) ⟶ Preserves(p, t) ⟶ Preserves(p, Through(r, t))
~~~

**范围**　只取所列规定的传递。原因、作用所及的东西以及由此发生的改变还没有区分。

## 概念作为实体的真理与知识对对象的符合

[GW 12，11–28 页「论概念一般」](<https://hegel.idealismedition.com/text?work=gw-12#page-17>)

> die Wahrheit der Substanz

黑格尔从实体在必然性中的运动说到概念，又在讨论康德时考察以知识和对象相合说明真理的说法。下文先检验保留已有内容并有所增加的条件，再查只凭判断一端评定符合的限制。

### 1736

概念与条件　[`preserveAndExceed`](../../PhilosophyLean/HegelLogicSystem.lean#L7596)

假定旧范围整个保留于新范围，反向不普遍成立，恰在可指出一个只在新范围的项，并且旧范围仍整个保留时。

~~~text
∀(X : 𝒰) (old, new : X → Prop) . (∀(x : X) . old(x) ⟶ new(x)) ⟶ (¬(∀(x : X) . new(x) ⟶ old(x)) ↔ (∃(x : X) . new(x) ∧ ¬old(x) ∧ (∀(y : X) . old(y) ⟶ new(y))))
~~~

**范围**　由否定全称得到新项用经典反证。这对照了两个范围，未展示实体怎样由自身成为概念。

### 1737

反例　[`contentFreeCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L7606)

只有两个可能值时，若任由对象取值，没有一种只检判断值的标准能对每一对值恰好检出二者相合。

~~~text
¬(∃(test : 𝔹 → Prop) . ∀(a, b : 𝔹) . test(a) ↔ a = b)
~~~

**范围**　对象值可独立变化才会这样。没有把康德的统觉说成这种检验。

## 属贯穿各个种与属在某一划分中的位置

[GW 12，29–39 页](<https://hegel.idealismedition.com/text?work=gw-12#page-42>)

> die Gattung ist unverändert in ihren Arten

普遍在各个种中仍是普遍。把它在一项区分中占的位置，同它贯穿各个特殊者的地位分开读。

### 1738

推论　[`genusAsMember`](../../PhilosophyLean/HegelLogicSystem.lean#L7613)

若种内各项都在属内，同时又要属内无一在该种，就没有这个种的实例。

~~~text
∀(X : 𝒰) (g, s : X → Prop) . (∀(x : X) . s(x) ⟶ g(x)) ⟶ (∀(x : X) . g(x) ⟶ ¬s(x)) ⟶ ¬(∃(x : X) . s(x))
~~~

**范围**　一面说涵摄，一面按同层的两个互斥种来排，正是待查的混用。

## 记下当前项的符号与未写出的变换

[GW 12，40–52、109 页](<https://hegel.idealismedition.com/text?work=gw-12#page-52>)

> die Natur des Zeichens

这里批评把概念规定的关系交给图形和记号。先试一个只写下当前项、完全不给出所用变换的符号。

### 1739

反例　[`noStaticCalculus`](../../PhilosophyLean/HegelLogicSystem.lean#L7619)

任给真假值的编码，都没有一种只读当前编码的解法，能给出任意真假变换作用于该值后的结果。

~~~text
∀(A : 𝒰) (encode : 𝔹 → A) . ¬(∃(decode : A → 𝔹) . ∀(m : 𝔹 → 𝔹) (x : 𝔹) . decode(encode(x)) = m(x))
~~~

**范围**　同一输入要求对保持和翻转同时正确。已知变换且按规则演算并没有受到这个反例的反驳。

## 主谓相连和否定后留下的领域

[GW 12，53–70 页](<https://hegel.idealismedition.com/text?work=gw-12#page-73>)

> die allgemeine Sphäre, die Farbe

判断将主词与谓词用「是」连起来。否定玫瑰的某一种颜色时，更大的颜色范围仍可保留。下列检验把这种保留所需的前提单列。

### 1740

推论　[`predicationNotIdentity`](../../PhilosophyLean/HegelLogicSystem.lean#L7625)

若两个不同对象都有某性质，则第一个对象有这性质，但具有此性质并不恰等于就是第一个对象。

~~~text
∀(X : 𝒰) (p : X → Prop) (x, y : X) . p(x) ⟶ p(y) ⟶ x ≠ y ⟶ p(x) ∧ ¬(∀(z : X) . p(z) ↔ z = x)
~~~

**范围**　谓述没有给出对象与谓词的数值同一。这里明确给出了第二个实例。

### 1741

概念与条件　[`otherColour`](../../PhilosophyLean/HegelLogicSystem.lean#L7630)

若红色不在被取到的颜色之中，则有一种颜色被取到，恰在有一种异于红的颜色被取到时。

~~~text
∀(I : 𝒰) (p : I → Prop) (red : I) . ¬p(red) ⟶ ((∃(i : I) . p(i)) ↔ (∃(i : I) . p(i) ∧ i ≠ red))
~~~

**范围**　仍有颜色这点不是由不红产生的。两个存在判断可能一起为假。

## 「一些」的限制

[GW 12，71–75 页](<https://hegel.idealismedition.com/text?work=gw-12#page-78>)

> einige Menschen sind glückseelig

特称判断同时有肯定和否定的一面。黑格尔把有些人不幸福称为有些人幸福的直接后果。检验在译出否定的一面前后各能推出什么。

### 1742

反例　[`someAndOnlySome`](../../PhilosophyLean/HegelLogicSystem.lean#L7639)

在单元素域上，并非任意性质只要有一个实例就有一个反例。

~~~text
¬(∀(p : 𝟙 → Prop) . (∃(x : 𝟙) . p(x)) ⟶ (∃(x : 𝟙) . ¬p(x)))
~~~

**范围**　取人人满足的性质即可。此处只检验把「一些」译为至少一例的办法。「并非全体」的读法另附证明。

**相关校读证明**　[WdL.properSome](../companion/WdL.md#s40) · [WdL.twoSubjects](../companion/WdL.md#s41) · [WdL.firstMissing](../companion/WdL.md#s43) · [WdL.strengthOfWitness](../companion/WdL.md#s44)

### 1743

反例　[`unseen`](../../PhilosophyLean/HegelLogicSystem.lean#L7646)

若在该种中还有未见的某项，就有一个判断对所有已见者成立，却不对整个种成立。

~~~text
∀(X : 𝒰) (seen, kind : X → Prop) (x : X) . kind(x) ⟶ ¬seen(x) ⟶ (∃(p : X → Prop) . (∀(y : X) . seen(y) ⟶ p(y)) ∧ ¬(∀(y : X) . kind(y) ⟶ p(y)))
~~~

**范围**　可直接以已见本身作判断。未见的个体究竟有无某一种具体性质并没有判定。

## 从假言到选言再到评价

[GW 12，79–89 页](<https://hegel.idealismedition.com/text?work=gw-12#page-84>)

> Wenn A ist, so ist B

假言判断主张两规定之间的联系，选言判断另有完整分化的要求。到评价事物是否合宜，还要说明它的构造同所用标准。

### 1744

反例　[`conditionalWithoutAlternatives`](../../PhilosophyLean/HegelLogicSystem.lean#L7651)

存在两个命题，从第一个可推出第二个，却并无一个成立。

~~~text
∃(p, q : Prop) . (p ⟶ q) ∧ ¬(p ∨ q)
~~~

**范围**　取二者皆假。这只检验普通蕴涵，原文的必然联系没有因此化归为真假值。

### 1745

概念与条件　[`groundOfAssessment`](../../PhilosophyLean/HegelLogicSystem.lean#L7655)

能按实有构造与标准这一对值判断每个对象好不好，恰在同构造同标准时，这一项若评为好，那一项也评为好。

~~~text
∀(X, A, B : 𝒰) (shape : X → A) (norm : X → B) (good : X → Prop) . (∃(fits : A → B → Prop) . ∀(x : X) . good(x) ↔ fits(shape(x), norm(x))) ↔ (∀(x, y : X) . shape(x) = shape(y) ⟶ norm(x) = norm(y) ⟶ good(x) ⟶ good(y))
~~~

**范围**　由左到右是同输入同结果。反向可以从实际评价收集关系，不保证这种评价正确。

## 换一个中项

[GW 12，90–109 页](<https://hegel.idealismedition.com/text?work=gw-12#page-101>)

> eine Wand blau angestrichen

同一堵墙可以油漆过不止一次。分别抽取曾涂蓝漆和曾涂黄漆作中项，若大前提各自无条件地规定现色，墙的两次涂漆就在前提中被排除了。

### 1746

推论　[`rivalMiddles`](../../PhilosophyLean/HegelLogicSystem.lean#L7668)

若这堵墙真兼具两项条件，就不能第一项普遍保证某个结果，第二项又普遍保证它的否定。

~~~text
∀(X : 𝒰) (b, y, result : X → Prop) (x : X) . b(x) ⟶ y(x) ⟶ ¬((∀(z : X) . b(z) ⟶ result(z)) ∧ (∀(z : X) . y(z) ⟶ ¬result(z)))
~~~

**范围**　只排除两条无例外规则共同成立，没有从两种涂料算出墙色。

### 1747

反例　[`sharedSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L7673)

有两个谓词在同一个个体上相合，却存在有第一项而无第二项的个体。

~~~text
∃(p, q : 𝔹 → Prop) . (∃(x : 𝔹) . p(x) ∧ q(x)) ∧ ¬(∀(x : 𝔹) . p(x) ⟶ q(x))
~~~

**范围**　共同主词只能保证有交集，这条只检一个方向的推广。

### 1748

概念与条件　[`quantitativeMiddle`](../../PhilosophyLean/HegelLogicSystem.lean#L7679)

若两项各与第三项同量就必为同一项，这恰等于量值本身足以区别原域的一切异项。

~~~text
∀(X, A : 𝒰) (size : X → A) . (∀(x, y, z : X) . size(x) = size(z) ⟶ size(y) = size(z) ⟶ x = y) ↔ (∀(x, y : X) . size(x) = size(y) ⟶ x = y)
~~~

**范围**　让第三项就是前两项之一可得必要性。要由同量得同物，量值须能逐物辨认。

## 普卢凯演算中“人”的范围与结论的括注

[GW 12，110 页](<https://hegel.idealismedition.com/text?work=gw-12#page-115>)

> nur diejenigen Menschen bedeuten

黑格尔转述“所有基督徒都是人”时，把谓词限于基督徒所构成的那部分人。后面的荒谬结论有一段括注，把“人”的范围重新限回基督徒。下例专查漏读这个限制所造成的推论变化。

### 1749

例证　[`restrictedPredicate`](../../PhilosophyLean/HegelLogicSystem.lean#L7685)

有一个非空群体，其中成员都是人。另有一人不满足「是人且在该群体中」，仍然是人。

~~~text
∃(group, person : 𝔹 → Prop) . (∀(x : 𝔹) . group(x) ⟶ person(x)) ∧ (∃(x : 𝔹) . group(x)) ∧ (∃(y : 𝔹) . ¬(person(y) ∧ group(y)) ∧ person(y))
~~~

**范围**　例子用两位都属于人的对象。删去限制才会把不属某一群体误读为不属人。

**相关校读证明**　[WdL.qualification](../companion/WdL.md#s42)

## 逐人列举“凡人皆有死”已包括盖乌斯

[GW 12，111–120 页](<https://hegel.idealismedition.com/text?work=gw-12#page-117>)

> Alle Menschen sind sterblich

若大前提凭逐人列举得出，其中已有正在询问的这一个。若另寻一般根据，须说明它怎样同所要传递的性质相连。

### 1750

概念与条件　[`caseInMajor`](../../PhilosophyLean/HegelLogicSystem.lean#L7692)

给定盖乌斯是人，凡人皆有死恰等于他有死并且其余每一个人也都有死。

~~~text
∀(X : 𝒰) (human, mortal : X → Prop) (c : X) . human(c) ⟶ ((∀(x : X) . human(x) ⟶ mortal(x)) ↔ mortal(c) ∧ (∀(x : X) . x ≠ c ⟶ human(x) ⟶ mortal(x)))
~~~

**范围**　这个分解揭示逐例枚举可能凭借待证例。另有根据证明全称判断时，单靠分解不能指为循环。

### 1751

概念与条件　[`analogy`](../../PhilosophyLean/HegelLogicSystem.lean#L7700)

同类之间某性质能从任何一项传到另一项，恰在可直接对类别作一判断，使每个体具备该性质与其类别通过该判断完全相合时。

~~~text
∀(X, A : 𝒰) (kind : X → A) (p : X → Prop) . (∀(x, y : X) . kind(x) = kind(y) ⟶ p(x) ⟶ p(y)) ↔ (∃(f : A → Prop) . ∀(x : X) . p(x) ↔ f(kind(x)))
~~~

**范围**　同类时处处一致就是强前提。任取一种表面相似还不具备它。

## 假言推论的条件与选言推论的穷尽

[GW 12，121–126 页](<https://hegel.idealismedition.com/text?work=gw-12#page-129>)

> im disjunctiven Schlusse

假言推论要求条件全备，选言推论以普遍者的特殊化为中项。考察各项既排他又穷尽时，为何可直接配给一项。

### 1752

概念与条件　[`hypotheticalMiddle`](../../PhilosophyLean/HegelLogicSystem.lean#L7710)

给定发生与条件相互规定的法则，某处具有每项所需条件恰在该处发生时。

~~~text
∀(X, I : 𝒰) (n : I → Prop) (p : X → I → Prop) (a : X → Prop) . ConditionLaw(n, p, a) ⟶ (∀(x : X) . (∀(i : I) . n(i) ⟶ p(x, i)) ↔ a(x))
~~~

**范围**　两向均为从给定条件律取出的内容，未证明这些条件在某处真的具备。

### 1753

概念与条件　[`disjunctiveMiddle`](../../PhilosophyLean/HegelLogicSystem.lean#L7715)

有一项成立且至多一项成立，则任取一项，它成立恰在其他每项都不成立时。

~~~text
∀(I : 𝒰) (p : I → Prop) . (∃(i : I) . p(i)) ⟶ (∀(i, j : I) . p(i) ⟶ p(j) ⟶ i = j) ⟶ (∀(i : I) . p(i) ↔ (∀(j : I) . j ≠ i ⟶ ¬p(j)))
~~~

**范围**　由排掉其他项到肯定这一项用到了确有一项，不能省去。

### 1754

推论　[`immediateResult`](../../PhilosophyLean/HegelLogicSystem.lean#L7726)

若每个对象都有且至多有一个相配的项，就有直接配给的函数，原关系逐对恰是这个函数的取值关系。

~~~text
∀(X, I : 𝒰) (p : X → I → Prop) . (∀(x : X) . ∃(i : I) . p(x, i)) ⟶ (∀(x : X) (i, j : I) . p(x, i) ⟶ p(x, j) ⟶ i = j) ⟶ (∃(direct : X → I) . ∀(x : X) (i : I) . p(x, i) ↔ direct(x) = i)
~~~

**范围**　函数是由配给的存在唯一性选择出来的。将中介写为直接取值，还未说明对象的产生。

## 传递、抵抗与中心

[GW 12，133–147 页](<https://hegel.idealismedition.com/text?work=gw-12#page-146>)

> Widerstand leisten

相互传递的双方能接纳同一规定，才谈得上抵抗与改造传来的规定。到中心关系时再问哪些连结保持同一中心。

### 1755

推论　[`exchange`](../../PhilosophyLean/HegelLogicSystem.lean#L7747)

若沿某种联系都能保持给定规定，而两项之间两个方向的联系都有，则它们在这项规定上同真同假。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (p : X → Prop) . Carries(r, p, p) ⟶ (∀(x, y : X) . r(x, y) ⟶ r(y, x) ⟶ (p(x) ↔ p(y)))
~~~

**范围**　来回联系都给出才有双向。它不能保证一切性质相同。

### 1756

推论　[`resistance`](../../PhilosophyLean/HegelLogicSystem.lean#L7752)

设传递要求同一领域，抵抗又以传递为条件。那么领域不同的两者，按所取次序既无抵抗也无传递。

~~~text
∀(X, A : 𝒰) (domain : X → A) (send, resist : X → X → Prop) . (∀(x, y : X) . send(x, y) ⟶ domain(x) = domain(y)) ⟶ (∀(x, y : X) . resist(x, y) ⟶ send(x, y)) ⟶ (∀(x, y : X) . domain(x) ≠ domain(y) ⟶ ¬resist(x, y) ∧ ¬send(x, y))
~~~

**范围**　两项前提都只给必要条件。共同领域还不保证有力的作用。

### 1757

推论　[`centerInvariant`](../../PhilosophyLean/HegelLogicSystem.lean#L7759)

若每次直接相联都保持中心相同，则沿任何有限步的联系，首尾也有同一中心。

~~~text
∀(X, A : 𝒰) (center : X → A) (r : X → X → Prop) . (∀(x, y : X) . r(x, y) ⟶ center(x) = center(y)) ⟶ (∀(n : ℕ) (x, y : X) . Rounds(r, n, x, y) ⟶ center(x) = center(y))
~~~

**范围**　已有中心指派。没有从相互作用中生成中心或证明只有一个中心。

## 共同中心和相互需要

[GW 12，147–153 页](<https://hegel.idealismedition.com/text?work=gw-12#page-152>)

> Selbstständigkeit

由机械的中心关系要转到客体自身须有相对者。即便能向同一中心去，相互配合也还没有给出。化学过程中有了中性产物，仍要追问怎样重新开始。

### 1758

反例　[`noPartner`](../../PhilosophyLean/HegelLogicSystem.lean#L7767)

可让每项都指向自己的中心，并使全部中心相同，却找不到两个不同的项彼此相指。

~~~text
∃(center : 𝔹 → 𝔹) (go : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . go(x, center(x))) ∧ (∀(x, y : 𝔹) . center(x) = center(y)) ∧ ¬(∃(x, y : 𝔹) . x ≠ y ∧ go(x, y) ∧ go(y, x))
~~~

**范围**　取二者都指向第一项。中心自己可以指自己，未要求每一项都有与它不同的相对者。

### 1759

例证　[`restart`](../../PhilosophyLean/HegelLogicSystem.lean#L7776)

有一种两值过程，未触发时活跃态进入静止，静止态仍静止。触发时静止态转为活跃。

~~~text
∃(move : 𝔹 → 𝔹 → 𝔹) . move(false, true) = false ∧ move(false, false) = false ∧ move(true, false) = true
~~~

**范围**　分别只限定三种输入。另加的触发没有由静止本身给出。

### 1760

推论　[`renewedCondition`](../../PhilosophyLean/HegelLogicSystem.lean#L7782)

若手段两段都能继续，所准备者合用而且成果再有原规定，则任给起点和轮数，从有原规定处可到达仍有原规定的一项，且可再准备出一件合用手段。

~~~text
∀(X : 𝒰) (p, m : X → Prop) (r, s : X → X → Prop) . Means(r, s, p, m, p) ⟶ (∀(x : X) . p(x) ⟶ (∀(n : ℕ) . ∃(y, z : X) . Rounds(Through(r, s), n, x, y) ∧ p(y) ∧ r(y, z) ∧ m(z)))
~~~

**范围**　用到的更新条件没有自动适用于一切中性产物。任意轮次后再找到可用的步骤，比一次成功强。

## 重读康德的两条准则

[GW 12，154–159 页](<https://hegel.idealismedition.com/text?work=gw-12#page-163>)

> subjective Maximen

黑格尔复述判断力的二律背反和康德把两条要求理解为主观准则的解法。下例检验普遍按机械规律研究和有时还须从目的来反思能否并行。

### 1761

例证　[`maxims`](../../PhilosophyLean/HegelLogicSystem.lean#L7790)

可以有两个场合，两处都寻求机械解释，至少一处也寻求目的解释。因此不能说凡寻求机械解释之处都没有寻求目的解释。

~~~text
∃(seekM, seekT : 𝔹 → Prop) . (∀(x : 𝔹) . seekM(x)) ∧ (∃(x : 𝔹) . seekT(x)) ∧ ¬(∀(x : 𝔹) . seekM(x) ⟶ ¬seekT(x))
~~~

**范围**　这里记录两种探究实际并行的情形。关于事物本身的两种说明是否相容，还需另行判断。

## 工具的存留与目的的实现

[GW 12，160–172 页](<https://hegel.idealismedition.com/text?work=gw-12#page-171>)

> der Pflug ist ehrenvoller

直接享用以后，用具还可继续供目的使用。先列出保证实现所需的强条件，再检查所得结果能否回作开头。

### 1762

概念与条件　[`adequateMeans`](../../PhilosophyLean/HegelLogicSystem.lean#L7797)

存在一类手段满足准备与作用的四条要求，恰在每个合格起点都能准备东西，且从那里凡准备出的东西都有结果并且结果一律合目的时。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (start, goal : X → Prop) . (∃(m : X → Prop) . Means(r, s, start, m, goal)) ↔ Enabled(r, start) ∧ (∀(x, y : X) . start(x) ⟶ r(x, y) ⟶ (∃(z : X) . s(y, z)) ∧ (∀(z : X) . s(y, z) ⟶ goal(z)))
~~~

**范围**　有一件能用同凡准备出的都能用并不等强。若准备一项包括筛选，须把筛选过程也说出来。

### 1763

推论　[`endAsBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L7810)

既有从 p 经手段到 g 的保证，若所有达成 g 的也满足 p，就能由同一手段保证再达到 p。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (p, m, g : X → Prop) . Means(r, s, p, m, g) ⟶ (∀(z : X) . g(z) ⟶ p(z)) ⟶ Means(r, s, p, m, p)
~~~

**范围**　房屋与钟表在使用中耗损，见 GW 12，169 页。能完成眼下目的还不能证明另加的回用条件。

## 最坏的国家、肢体和痛

[GW 12，173–189 页](<https://hegel.idealismedition.com/text?work=gw-12#page-181>)

> schlechteste Staat

一个整体还在，容得下它的某些方面不符合概念。读到有机体和痛时，还须交代哪个整体维持着自己，它怎样把分裂感受为自己的。

### 1764

例证　[`leastAdequacy`](../../PhilosophyLean/HegelLogicSystem.lean#L7815)

对两项要求可以满足指定一项，却没有满足全部。

~~~text
∃(havePart : 𝔹 → Prop) . havePart(true) ∧ ¬(∀(i : 𝔹) . havePart(i))
~~~

**范围**　用指定一项象征维持为国家所需的最低联系，哪一种联系真有这种作用不由算例决定。

### 1765

推论　[`organ`](../../PhilosophyLean/HegelLogicSystem.lean#L7820)

若具有某种肢体职能要求整体存在，那么材料还在而整体已不在处，材料存在却无此职能。

~~~text
∀(X : 𝒰) (whole, material, role : X → Prop) . (∀(x : X) . role(x) ⟶ whole(x)) ⟶ (∀(x : X) . material(x) ⟶ ¬whole(x) ⟶ material(x) ∧ ¬role(x))
~~~

**范围**　只考察同一场合，材料能否留下已作前提。不能由材料在就认定职能仍在。

### 1766

推论　[`lackAndReturn`](../../PhilosophyLean/HegelLogicSystem.lean#L7825)

若两种情形按自我标志相同，所需的一项在前者没有、后者有，则两情形有别，任何只看自我标志的判断都不能处处复得这项规定。

~~~text
∀(X, A : 𝒰) (p : X → Prop) (x, y : X) (self : X → A) . self(x) = self(y) ⟶ ¬p(x) ⟶ p(y) ⟶ x ≠ y ∧ ¬(∃(judge : A → Prop) . ∀(z : X) . p(z) ↔ judge(self(z)))
~~~

**范围**　用前后作解释，公式自身没有时间箭头。GW 12，187–188 页还写到感受这种矛盾为痛，例子没有由缺乏推出痛感。

### 1767

反例　[`repetitionWithoutSelfKnowledge`](../../PhilosophyLean/HegelLogicSystem.lean#L7837)

可让各个个体都有一个不同而同类的另一项，且各类都有实例，仍没有哪一类把自己作为对象。

~~~text
∃(kind : 𝔹 × 𝔹 → 𝔹) (other : 𝔹 × 𝔹 → 𝔹 × 𝔹) (object : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . other(x) ≠ x ∧ kind(other(x)) = kind(x)) ∧ (∀(a : 𝔹) . ∃(x : 𝔹 × 𝔹) . kind(x) = a) ∧ (∀(a : 𝔹) . ¬object(a, a))
~~~

**范围**　用关系的对角线表示自为对象，没有给这个关系和同类延续之间的连接原则。

## 分析抽出的联系与算术中的连续计数

[GW 12，199–208 页](<https://hegel.idealismedition.com/text?work=gw-12#page-207>)

> Das analytische Erkennen

若分析只问有无某项联系，可能遗漏与谁相联。紧接着黑格尔在算术中还以五加七讨论合在一起和连续计数。

### 1768

反例　[`analysisLosesLink`](../../PhilosophyLean/HegelLogicSystem.lean#L7864)

两种两值关系可使每个起点有没有去向的答案都相同，却只有一种把真标记同自身联系起来。

~~~text
∃(a, b : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . (∃(y : 𝔹) . a(x, y)) ↔ (∃(y : 𝔹) . b(x, y))) ∧ a(true, true) ∧ ¬b(true, true)
~~~

**范围**　只保住「有某个」必然容许不同见证，不是对一切分析活动的描述。

### 1769

推论　[`countContinuously`](../../PhilosophyLean/HegelLogicSystem.lean#L7875)

从任意自然数 x 依次取后继 n 次，得到 x 加 n。特别从五继续七次得十二。

~~~text
(∀(x, n : ℕ) . countOn(x, n) = x + n) ∧ countOn(5, 7) = 12
~~~

**范围**　续数和加法在这里都按后继递归。核到 GW 12，206 页的算例，没有解决康德所论直观如何参与数的给予。

## 定义与分类的根据

[GW 12，209–219 页](<https://hegel.idealismedition.com/text?work=gw-12#page-217>)

> Definitionen concreter Objecte

给自然或精神中的具体东西下定义，同为自己制作的物件说明用途有别。所见例子的范围与分类所据的规定都要查。

### 1770

反例　[`badExemplar`](../../PhilosophyLean/HegelLogicSystem.lean#L7884)

若已有一项属于该种却没受检查，可找一个标记，对受检各项恰同归种判断相合，凡有标记的也确属此种，却漏掉了这个实例。

~~~text
∀(X : 𝒰) (kind, tested : X → Prop) (x : X) . kind(x) ⟶ ¬tested(x) ⟶ (∃(mark : X → Prop) . (∀(y : X) . tested(y) ⟶ (kind(y) ↔ mark(y))) ∧ (∀(y : X) . mark(y) ⟶ kind(y)) ∧ kind(x) ∧ ¬mark(x))
~~~

**范围**　有充分条件且通过所做检查，仍能漏掉必要性。反例用未受检的种内实例构造。

### 1771

反例　[`rivalDivisions`](../../PhilosophyLean/HegelLogicSystem.lean#L7891)

在四项上有两套都完整、排他的两分法。某两项在第一套同属一个种，在第二套没有共同的种。

~~~text
∃(p, q : 𝔹 → 𝔹 × 𝔹 → Prop) . Division(λ(x : 𝔹 × 𝔹) . ⊤, p) ∧ Division(λ(x : 𝔹 × 𝔹) . ⊤, q) ∧ (∃(x, y : 𝔹 × 𝔹) . (∃(i : 𝔹) . p(i, x) ∧ p(i, y)) ∧ ¬(∃(i : 𝔹) . q(i, x) ∧ q(i, y)))
~~~

**范围**　分别看第一位和第二位。联系这样分类的目的及被分者的性质，才谈得上哪套适当。

## 两边及其夹角对三角形的规定

[GW 12，220–230 页](<https://hegel.idealismedition.com/text?work=gw-12#page-228>)

> die zwey Seiten und der eingeschlossene Winkel

三角形的两边及其夹角对知性足以定出三角形。再看靠理论挑出合适材料时，形式上哪些结论已经被选择过程保证了。

### 1772

概念与条件　[`recovery`](../../PhilosophyLean/HegelLogicSystem.lean#L7903)

给一项默认的其余值。两对象的给定部分一样就必有相同的其余部分，恰在存在一个函数能由给定部分恢复每个对象的其余部分时。

~~~text
∀(X, A, B : 𝒰) (given : X → A) (remaining : X → B) (fallback : B) . (∀(x, y : X) . given(x) = given(y) ⟶ remaining(x) = remaining(y)) ↔ (∃(recover : A → B) . ∀(x : X) . recover(given(x)) = remaining(x))
~~~

**范围**　函数存在未提供求边角的具体算法。无对象对应的输入可用默认值补足。

### 1773

反例　[`selectedEvidence`](../../PhilosophyLean/HegelLogicSystem.lean#L7919)

若记录中有一例不合理论，则虽可断言凡已记录又合理论者都合理论，全体记录却并非如此。

~~~text
∀(X : 𝒰) (recorded, fits : X → Prop) (x : X) . recorded(x) ⟶ ¬fits(x) ⟶ (∀(y : X) . recorded(y) ∧ fits(y) ⟶ fits(y)) ∧ ¬(∀(y : X) . recorded(y) ⟶ fits(y))
~~~

**范围**　前句由筛选条件直接成立。GW 12，228 页要求回看具体知觉怎样被展示，不能让事先的取舍代替检验。

## 实践中的特殊目的与认识

[GW 12，231–236 页](<https://hegel.idealismedition.com/text?work=gw-12#page-236>)

> DIE IDEE DES GUTEN

善进入特殊目的，遇到其他目的与现实的进程。善的现实化与认识的关系也还要说明。

### 1774

反例　[`conflictOfEnds`](../../PhilosophyLean/HegelLogicSystem.lean#L7924)

可以每个目的各有能满足它的结果，却没有一个结果能满足所有目的。

~~~text
∃(g : 𝔹 → 𝔹 → Prop) . (∀(aim : 𝔹) . ∃(x : 𝔹) . g(aim, x)) ∧ ¬(∃(x : 𝔹) . ∀(aim : 𝔹) . g(aim, x))
~~~

**范围**　真假两种目标各要求相同的结果标记。不能由两者冲突便推出应选择哪一个。

### 1775

推论　[`unacknowledged`](../../PhilosophyLean/HegelLogicSystem.lean#L7932)

若事情所需的项目在某处全都实际具备，所知却不齐，便有一项所需者实际有而未被认识。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (present, known : X → I → Prop) (x : X) . Complete(need, present, x) ⟶ ¬Complete(need, known, x) ⟶ (∃(i : I) . need(i) ∧ present(x, i) ∧ ¬known(x, i))
~~~

**范围**　由不齐提出一项缺失用经典反证。结果只辨认出认识的缺口，并不说现实必待承认才具足。

## 开端、本身的他者与两次否定

[GW 12，236–248 页](<https://hegel.idealismedition.com/text?work=gw-12#page-251>)

> das dialektische Moment

方法须从已有规定的内容展开。先给定承接规则能排除哪些随意增项，再查若把第二否定写作机械复原会怎样。

### 1776

概念与条件　[`internalContent`](../../PhilosophyLean/HegelLogicSystem.lean#L7945)

给定开头与规则。一项能由开头经有限承接产生，恰在任何包含开头且依规则封闭的范围里都能找到它时。

~~~text
∀(X : 𝒰) (rule : X → X → Prop) (start, y : X) . Arises(rule, start, y) ↔ (∀(p : X → Prop) . p(start) ⟶ (∀(a, b : X) . p(a) ⟶ rule(a, b) ⟶ p(b)) ⟶ p(y))
~~~

**范围**　可走零步。固定规则有助排除额外结果，不说明规则本身如何从内容取得。

### 1777

概念与条件　[`determinateOther`](../../PhilosophyLean/HegelLogicSystem.lean#L7956)

有一个可用的起点作默认值时，凡否定结果相同就须来源相同，恰等于存在从每一已得结果恢复其起点的函数。

~~~text
∀(X, A : 𝒰) (neg : X → A) (base : X) . (∀(x, y : X) . neg(x) = neg(y) ⟶ x = y) ↔ (∃(fromWhat : A → X) . ∀(x : X) . fromWhat(neg(x)) = x)
~~~

**范围**　能认出来源比留下某一方面更强。默认值只为未产生的输入所需。

### 1778

推论　[`involutionStalls`](../../PhilosophyLean/HegelLogicSystem.lean#L7961)

若否定两次总复原，每次否定又保留原来一切规定，则每项同它的第一次否定已具有完全相同的所列规定。

~~~text
∀(X, I : 𝒰) (neg : X → X) (p : X → I → Prop) . (∀(x : X) . neg(neg(x)) = x) ⟶ (∀(x : X) (i : I) . p(x, i) ⟶ p(neg(x), i)) ⟶ (∀(x : X) . SameContent(p(x), p(neg(x))))
~~~

**范围**　反向包含从再走一步取得。若要有实质新增，这种复原和无条件原样保留就不能兼用。

## 结果再作开端时保留的范围和增加的规定

[GW 12，248–252 页](<https://hegel.idealismedition.com/text?work=gw-12#page-255>)

> den unmittelbaren Anfang zu einem Vermittelten macht

结果再次成为开端。能够走到相同的范围、当下所得有更多规定，分开用两项关系来读。

### 1779

推论　[`newBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L7971)

若由 x 能到 y，则由 y 能到的各项也都可从 x 到。两处可达范围相同恰在还能从 y 回到 x 时。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (x, y : X) . Arises(r, x, y) ⟶ (∀(z : X) . Arises(r, y, z) ⟶ Arises(r, x, z)) ∧ ((∀(z : X) . Arises(r, x, z) ↔ Arises(r, y, z)) ↔ Arises(r, y, x))
~~~

**范围**　借助可走零步，x 也在从 x 可达的范围中。没有说每条路能倒走。

### 1780

例证　[`foundedAndEnriched`](../../PhilosophyLean/HegelLogicSystem.lean#L7980)

可以安排两个位置，分别标为假和真。两处互相可达，可达范围也相同。假位有的规定，真位都有，真位还至少多出一项。

~~~text
∃(r, p : 𝔹 → 𝔹 → Prop) . Arises(r, false, true) ∧ Arises(r, true, false) ∧ (∀(z : 𝔹) . Arises(r, false, z) ↔ Arises(r, true, z)) ∧ (∀(i : 𝔹) . p(false, i) ⟶ p(true, i)) ∧ Difference(p(true), p(false))
~~~

**范围**　这里没有再要求反向每一步也保留全部规定。可达关系和各处的内容表分列。

## 附稿中的静止和重新开始

[GW 12 附稿，271–280 页，尤见 274 页](<https://hegel.idealismedition.com/text?work=gw-12#page-281>)

> unmittelbares Wiederbeginnen des Processes

正文在 253 页结束，255 页后是附录。这里把关于过程的附稿与正文涉及中性的论证对读。要说静止本身就是重新开始，须分别查一次能再开始与随时能再开始。

### 1781

推论　[`restAndRenewal`](../../PhilosophyLean/HegelLogicSystem.lean#L8018)

从 x 起，只要每一可达项都有后继，则任给自然数 n，总能找到一个可达项，可由 x 恰走 n 步到达它。

~~~text
∀(X : 𝒰) (x : X) (r : X → X → Prop) . (∀(y : X) . Arises(r, x, y) ⟶ (∃(z : X) . r(y, z))) ⟶ (∀(n : ℕ) . ∃(y : X) . Rounds(r, n, x, y) ∧ Arises(r, x, y))
~~~

**范围**　这一条件足够。任意长的路可以每回另选，不能反过来保证每个可达阶段都有后继。

**相关校读证明**　[WdL.arbitraryLengths](../companion/WdL.md#s45) · [WdL.noEndlessRoute](../companion/WdL.md#s46) · [WdL.restartEverywhere](../companion/WdL.md#s47)

## 附稿中玫瑰和彗星的推论

[GW 12 附稿，299–309 页](<https://hegel.idealismedition.com/text?work=gw-12#page-306>)

> Die Rose ist roth

关于玫瑰有颜色的写法牵涉谓词的范围。309 页又问「这个」返回过的彗星怎样作一般的彗星。限制在原主词内的换位不能拿来任意扩大范围。

### 1782

推论　[`limitedConversion`](../../PhilosophyLean/HegelLogicSystem.lean#L8029)

若主词实例都满足谓词，又有谓词实例不属这一主词，则主词恰与「满足谓词且在主词范围内」相合，无限制的反向蕴涵不成立。

~~~text
∀(X : 𝒰) (subject, predicate : X → Prop) . (∀(x : X) . subject(x) ⟶ predicate(x)) ⟶ (∃(x : X) . predicate(x) ∧ ¬subject(x)) ⟶ (∀(x : X) . subject(x) ↔ predicate(x) ∧ subject(x)) ∧ ¬(∀(x : X) . predicate(x) ⟶ subject(x))
~~~

**范围**　已有一个范围较宽的见证。这不是在断言彗星返回的天文规律。

## 辅助证明中有限次二分的记录次序

[GW 11，119–123 页的二分模型](<https://hegel.idealismedition.com/text?work=gw-11#page-134>)

> Nach der Continuität

先把每一步的回答记成真假，编号从零算。长度 m 的记录把第 m 减一项放在表首。这个方向服务于递归，二分办法和回答规则都是模型的选择。

### 1783

辅助引理　[`beforeChange`](../../PhilosophyLean/HegelLogicSystem.lean#L3254)

将第 n 个编号的回答翻转，长 k 的记录在 k 不大于 n 时保持不变。

~~~text
∀(x : Trace) (k, n : ℕ) . k ≤ n ⟶ record(k, changeAt(x, n)) = record(k, x)
~~~

**范围**　第 n 号第一次被记录要到长度 n 加一。

### 1784

辅助引理　[`differentNext`](../../PhilosophyLean/HegelLogicSystem.lean#L3263)

翻转第 n 号回答，长度 n 加一的新旧记录必定不同。

~~~text
∀(x : Trace) (n : ℕ) . record(n + 1, changeAt(x, n)) ≠ record(n + 1, x)
~~~

**范围**　只改一项且取两值。增添一次询问并不必然造成两条任意路径分开。

### 1785

辅助引理　[`earlierRecord`](../../PhilosophyLean/HegelLogicSystem.lean#L3328)

两条回答规则长度 m 的记录相同，则长度 n 不超过 m 时，长度 n 的记录也相同。

~~~text
∀(x, y : Trace) (n, m : ℕ) . n ≤ m ⟶ record(m, x) = record(m, y) ⟶ record(n, x) = record(n, y)
~~~

**范围**　递归剥去最近补上的表首。两条完整规则仍可在以后不同。

### 1786

辅助引理　[`joinHits`](../../PhilosophyLean/HegelLogicSystem.lean#L3544)

把两串代表接起来，在指定记录长度上和给定规则同记录的命中数就是两串各自命中数之和。

~~~text
∀(m : ℕ) (z : Trace) (xs, ys : List(Trace)) . hits(m, z, xs ++ ys) = hits(m, z, xs) + hits(m, z, ys)
~~~

**范围**　按列表中的出现次数计，未将重复的代表消去。

## 辅助证明中的单向返回

[GW 11，260–262 页的排斥关系模型](<https://hegel.idealismedition.com/text?work=gw-11#page-278>)

> Identität

对固定关系，从一个单项出发，先取它所排斥的对象，再取同样排斥这些对象的所有项。

### 1787

概念与条件　[`oneDirection`](../../PhilosophyLean/HegelLogicSystem.lean#L8179)

从 x 返回时含有 y，恰在 x 所排斥的每一项 y 也都排斥时。

~~~text
∀(A, B : 𝒰) (R : A → B → Prop) (x, y : A) . inside(R, x, y) ↔ (∀(b : B) . R(x, b) ⟶ R(y, b))
~~~

**范围**　这是包含方向。要得到两行相同还需要反向。
