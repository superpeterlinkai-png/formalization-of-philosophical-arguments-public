# 黑格尔《哲学科学全书》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/05-Enz.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 神的实体性统一中恶已被排除

[1830 年本所收第二版序，GW 20，8–12 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#A14>)

> jene substantielle Einheit ist das Gute selbst

黑格尔回应“同一哲学”取消一切区别的指责。在他的答辩中，神的实体性统一本身是善，恶只在分裂中出现。下例给人的行动范围保留善恶两类实例，检验神中排除恶与神中善恶同义的差别。这里所读是黑格尔的答辩。

### 0934

推论　[`exclusionAndDistinction`](../../PhilosophyLean/HegelLogicSystem.lean#L1295)

若神的范围内确有善而没有恶，人的范围内善恶都有，则神的范围内不兼有善恶两类实例，善和恶在此也不处处相当，并且有一属于人而不属于神的恶的实例。

~~~text
∀(X : 𝒰) (divine, human, good, evil : X → Prop) . (∃(x : X) . divine(x) ∧ good(x)) ⟶ (∀(x : X) . divine(x) ⟶ ¬evil(x)) ⟶ Opposition(human, good, evil) ⟶ ¬Opposition(divine, good, evil) ∧ ¬(∀(x : X) . divine(x) ⟶ (good(x) ↔ evil(x))) ∧ (∃(y : X) . human(y) ∧ evil(y) ∧ ¬divine(y))
~~~

**范围**　Opposition 仅要求同一范围内两边各有实例，甚至未要求见证不同。神与人是两个论域谓词，未先假设它们毫不相交。

## 经验所及与感官所及

[导论 §§1、6、8、12，GW 20，约 48 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-8>)

> ein anderer Kreis von Gegenständen

哲学面对已在意识中熟悉的内容，又得说明它以思想考察这些内容有什么特别。说须经过经验时，经验是否只指感官遇到的事物，尤其关系到自由、精神等对象。

### 0935

推论　[`experienceWider`](../../PhilosophyLean/HegelLogicSystem.lean#L692)

若凡进入意识的都属经验，且确有进入意识而非感性的内容，就有经验而非感性的内容。

~~~text
∀(X : 𝒰) (conscious, experienced, sensible : X → Prop) . Requires(conscious, experienced) ⟶ (∃(x : X) . conscious(x) ∧ ¬sensible(x)) ⟶ Difference(experienced, sensible)
~~~

**范围**　这里只给一个越出感性的见证。没有证明感性范围整个包含于所取经验域。

## 先检验认识力再开始认识

[导论 §10，GW 20，50–51 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-10>)

> ehe er sich ins Wasser wage

黑格尔用下水前先学会游泳的笑话，指出认识能力的检验本身也是认识。下例把每次认识都须先经检验写成严格的时间顺序，检查它能否有开端。

### 0936

推论　[`noPriorExamination`](../../PhilosophyLean/HegelLogicSystem.lean#L1310)

若检验就是一种认识，每次认识又都要有更早的一次检验，那么没有一个自然数时点能有认识。

~~~text
∀(knows, examines : ℕ → Prop) . (∀(t : ℕ) . examines(t) ⟶ knows(t)) ⟶ (∀(t : ℕ) . knows(t) ⟶ (∃(s : ℕ) . s < t ∧ examines(s))) ⟶ (∀(t : ℕ) . ¬knows(t))
~~~

**范围**　时间从零起且严格更早。限制针对无例外地把检验置于认识之前，未排除在认识中反省自己的活动。

## 由圆圈说到逻辑、自然和精神

[导论 §§14–18，GW 20，56–60 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-15>)

> Kreis von Kreisen

每一部分作为哲学的整体在一种特定规定中展开，并且越过这一规定。§18 预示理念自在自为、在异在中、由异在返回自身三种考察。圆形的图、回复同一内容和穷尽全部部门各须满足什么。

### 0937

推论　[`firstLegFaithful`](../../PhilosophyLean/HegelLogicSystem.lean#L699)

若任一起点依次经过三步都复得原项，则第一步不可能把两个不同起点合并。

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . Returns(f, g, h) ⟶ (∀(x, y : A) . f(x) = f(y) ⟶ x = y)
~~~

**范围**　这比三种对象之间各有一个映射强。最后回到同一域还不够，须逐项复原。

### 0938

推论　[`threePositions`](../../PhilosophyLean/HegelLogicSystem.lean#L1328)

若逻辑位不在外也未标作返回，自然位在外，精神位已返回，且在外者都未返回，则三位互异，任一项按这两项规定都与三位中某一位相同。

~~~text
∀(X : 𝒰) (outside, returned : X → Prop) (l, n, s : X) . ¬outside(l) ∧ ¬returned(l) ⟶ outside(n) ⟶ returned(s) ⟶ (∀(x : X) . outside(x) ⟶ ¬returned(x)) ⟶ (l ≠ n ∧ n ≠ s ∧ l ≠ s) ∧ (∀(x : X) . Profile(outside, returned, x, l) ∨ Profile(outside, returned, x, n) ∨ Profile(outside, returned, x, s))
~~~

**范围**　两项规定不许并有，故留下三种情形。所得是分类覆盖，尚未证明每一类只容一个部门或三者必然相继。

### 0939

推论　[`exhaustsExactlyWhen`](../../PhilosophyLean/HegelLogicSystem.lean#L1347)

若逻辑位不在外也未返回，自然位在外，精神位已返回，并且全域中凡在外者都未返回，那么全域恰由这三项穷尽，当且仅当在外与否、返回与否都相同的两项必为同一项。

~~~text
∀(X : 𝒰) (outside, returned : X → Prop) (l, n, s : X) . ¬outside(l) ∧ ¬returned(l) ⟶ outside(n) ⟶ returned(s) ⟶ (∀(x : X) . outside(x) ⟶ ¬returned(x)) ⟶ ((∀(x : X) . x = l ∨ x = n ∨ x = s) ↔ (∀(x, y : X) . Profile(outside, returned, x, y) ⟶ x = y))
~~~

**范围**　要从三种位置推出只有三个东西，须加区分个体的根据。分类中每类一个代表由前提保证。

**相关校读证明**　[Enz.fourthPlace](../companion/Enz.md#s1)

## 思维、表象与“我”的用法

[第一部，逻辑学，§20，GW 20，63–65 页，对读 §29](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-20>)

> Nehmen wir das Denken

先从思维是精神的活动之一说起。把几项规定表象在同一对象上，各项还可以彼此并列。语言里的“我”又是人人都能说的词，同时各人意指自己。

### 0940

反例　[`conjunctionGap`](../../PhilosophyLean/HegelLogicSystem.lean#L1563)

三项规定可在当前同真，第一项处处足以给出第二项，却没有处处足以给出第三项。

~~~text
∃(p, q, r : 𝔹 → Prop) . p(true) ∧ q(true) ∧ r(true) ∧ (∀(w : 𝔹) . p(w) ⟶ q(w)) ∧ ¬(∀(w : 𝔹) . p(w) ⟶ r(w))
~~~

**范围**　在一个对象上共同出现没有说明规定间普遍相随。这里用两个情形模拟“别处是否也这样”。

### 0941

反例　[`speaker`](../../PhilosophyLean/HegelLogicSystem.lean#L1571)

若有两个不同的说话者，只凭人人同用的标记不能读出是谁发言，把发言者同标记一起给出便能。

~~~text
∀(S : 𝒰) (a, b : S) . a ≠ b ⟶ ¬Expressible(λ(x : S) . ⋆, id) ∧ Expressible(λ(x : S) . ⟨⋆, x⟩, id)
~~~

**范围**　后半直接给人称位置。它没有从普遍词中推演出一个说话者，也没有把“我”的意义限于声音。

## 思维作为我的活动与事物本性在反思中的显现

[§§21–25，GW 20，65–68 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-23>)

> dies Denken meine Tätigkeit ist

反思要改变内容最初在感受和直观中出现的方式。对象的真实本性又应当在思想中显出。为检验削去个人偶然性究竟做到多少，以下把不同人在同一对象上给出的判断与另给的事实相比。

### 0942

概念与条件　[`objectReading`](../../PhilosophyLean/HegelLogicSystem.lean#L1583)

只要有一个可取的判断者，存在一套只读对象而重现判断的办法，恰好当就每个对象换判断者都不改结果。

~~~text
∀(X, S, V : 𝒰) (s : S) (tally : X × S → V) . Expressible(π₁, tally) ↔ impartial(tally)
~~~

**范围**　这里的无偏只检验对人不变。可选定一位取他的判断来重现，并不因此正确。

### 0943

概念与条件　[`calibration`](../../PhilosophyLean/HegelLogicSystem.lean#L1595)

人人对每个对象都判得符合事实，恰好当同一对象换人不改结果，且每个对象至少由已为它指定的那个人判对。

~~~text
∀(X, S, V : 𝒰) (pick : X → S) (tally : X × S → V) (fact : X → V) . (∀(x : X) (s : S) . tally(⟨x, s⟩) = fact(x)) ↔ impartial(tally) ∧ (∀(x : X) . tally(⟨x, pick(x)⟩) = fact(x))
~~~

**范围**　为每物指定的校准者可以不同。事实从另一个函数给出，何以取得它仍待说明。

### 0944

反例　[`inversion`](../../PhilosophyLean/HegelLogicSystem.lean#L1603)

可令判断既不因人而异，也从不把两个对象混在一起，结果却在每一例都与对象的实际取值相反。

~~~text
∃(tally : 𝔹 × 𝔹 → 𝔹) . impartial(tally) ∧ (∀(p, q : 𝔹 × 𝔹) . tally(p) = tally(q) ⟶ π₁(p) = π₁(q)) ∧ (∀(p : 𝔹 × 𝔹) . tally(p) ≠ π₁(p))
~~~

**范围**　两值对调即可。普遍一致与能区分对象合在一起仍保证不了这套读数的方向正确。

## 给对象接连加上许多名称

[思维对客观性的第一种态度，§§26–36，尤 §§29–31，GW 20，71–74 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-29>)

> Dergleichen Prädikate

用固定的知性谓词规定神、自然或精神，每一个谓词都有界限。黑格尔指出，接连增加名称也难以穷尽原有表象的丰富内容。下例检验不同内容在这些谓词下仍可区分的条件。

### 0945

反例　[`onePredicateInsufficient`](../../PhilosophyLean/HegelLogicSystem.lean#L708)

若两项有别而一项两值检验给出相同答案，就不可能仅从检验值在全域上复原原项。

~~~text
∀(X : 𝒰) (test : X → 𝔹) (x, y : X) . x ≠ y ⟶ test(x) = test(y) ⟶ ¬(∃(decode : 𝔹 → X) . ∀(z : X) . decode(test(z)) = z)
~~~

**范围**　这里要辨认每个个体，要求比只辨认某一规定强。一个谓词在特定域上也可能足够。

### 0946

概念与条件　[`namesTest`](../../PhilosophyLean/HegelLogicSystem.lean#L1621)

在实际出现的整套谓词记录上能读出所求内容，恰好当凡内容不同的两项都有至少一个谓词把它们区分出来。

~~~text
∀(X, C, I : 𝒰) (tests : I → X → 𝔹) (meaning : X → C) . Expressible(actual(tests), meaning) ↔ (∀(x, y : X) . meaning(x) ≠ meaning(y) ⟶ (∃(i : I) . tests(i, x) ≠ tests(i, y)))
~~~

**范围**　测试族允许无限，读法限于有实例的记录。外延上能区分仍未使众多谓词由对象概念内在相联。

### 0947

反例　[`manyNames`](../../PhilosophyLean/HegelLogicSystem.lean#L1643)

可以依自然数列出彼此不同且每个都有肯定实例的谓词，合起来仍读不出第二项标记。

~~~text
∃(t : ℕ → ℕ × 𝔹 → 𝔹) . (∀(i, j : ℕ) . t(i) = t(j) ⟶ i = j) ∧ (∀(i : ℕ) . ∃(x : ℕ × 𝔹) . t(i, x) = true) ∧ ¬Expressible(actual(t), π₂)
~~~

**范围**　每项检验只问第一坐标是否为这个数。名称无穷而差别集中在同一方面。

### 0948

推论　[`purePositive`](../../PhilosophyLean/HegelLogicSystem.lean#L1658)

若已有两个意义不同的对象，只留下在整个域都取肯定的谓词，便无法凭所得记录区分两种意义。

~~~text
∀(X, C, I : 𝒰) (tests : I → X → 𝔹) (meaning : X → C) (x, y : X) . meaning(x) ≠ meaning(y) ⟶ ¬Expressible(actual(λ(i : {j : I | ∀(z : X) . tests(j, z) = true}) . tests(val(i))), meaning)
~~~

**范围**　“纯肯定”在这里过强地取为对一切对象都真。若只排除用否定词，不能套用这个结论。

## 从个别知觉到经验的普遍联系

[第二种态度，经验主义，§§37–40，GW 20，75–78 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-39>)

> von bloßer einzelner Wahrnehmung

经验含有比单次知觉更多的普遍联系。若只凭许多见到的个别项来辩护这份普遍性，尚须说明为什么域内没有遗漏或为什么所遗漏的也受同一规定支配。

### 0949

反例　[`empiricalLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L715)

只要对象域内还有一项未见，就不能对任意性质都由已见的域内各项符合，推出全域符合。

~~~text
∀(X : 𝒰) (seen, domain : X → Prop) (x : X) . domain(x) ⟶ ¬seen(x) ⟶ ¬(∀(p : X → Prop) . (∀(y : X) . domain(y) ⟶ seen(y) ⟶ p(y)) ⟶ Requires(domain, p))
~~~

**范围**　反例取已经看过这项性质。若只允许特定种类的规律，需另查它们有没有这样的反例。

### 0950

反例　[`unlimitedObservations`](../../PhilosophyLean/HegelLogicSystem.lean#L1667)

可以每个自然数各给一个不同的已见者，仍不能对任意谓词由这些见证上全真推出无例外。

~~~text
(∀(i, j : ℕ) . some(i) = some(j) ⟶ i = j) ∧ ¬(∀(p : Option(ℕ) → Prop) . (∀(x : Option(ℕ)) . ⊤ ⟶ (∃(i : ℕ) . x = some(i)) ⟶ p(x)) ⟶ Requires(λ(x : Option(ℕ)) . ⊤, p))
~~~

**范围**　在全部编号以外还留一个 none。无穷多与覆盖全域要分别证明。

## 黑格尔所述批判哲学中“我”的原初同一

[§§40–43，参 §§21–25，GW 20，78–80 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-42>)

> die ursprüngliche Identität des Ich

黑格尔在复述批判哲学时，把表象杂多的综合追到我的原初同一。下文分记材料、组织和对象规定，检验仅凭表象同属一个主体能确定哪些联结。康德本人的论证另见第一批判的演绎。

### 0951

推论　[`sourceDifference`](../../PhilosophyLean/HegelLogicSystem.lean#L1705)

若资料取遍所设资料域，单凭它判不出规律，配上组织方式就能判出，则有一对资料相同的情形，其规律不同，组织方式也不同。

~~~text
∀(X, S, V, Y : 𝒰) (data : X → Y) (organize : X → S) (law : X → V) . Onto(data) ⟶ ¬Expressible(data, law) ⟶ Expressible(λ(x : X) . ⟨data(x), organize(x)⟩, law) ⟶ (∃(x, y : X) . data(x) = data(y) ∧ law(x) ≠ law(y) ∧ organize(x) ≠ organize(y))
~~~

**范围**　满射排除资料域里无原像的点造成的读出困难。所得是一处须有组织差别，未判定该差别必出自哪个能力。

### 0952

概念与条件　[`synthesized`](../../PhilosophyLean/HegelLogicSystem.lean#L1687)

若资料域每项都能取得，则能依资料形成换人不变且每物在指定判断者处都合事实的判断，恰好当同资料的两例在所问对象事实上从无区别。

~~~text
∀(X, S, V, Y : 𝒰) (data : X × S → Y) (fact : X → V) (pick : X → S) . Onto(data) ⟶ ((∃(rule : Y → V) . impartial(λ(p : X × S) . rule(data(p))) ∧ (∀(x : X) . rule(data(⟨x, pick(x)⟩)) = fact(x))) ↔ (∀(p, q : X × S) . data(p) = data(q) ⟶ fact(π₁(p)) = fact(π₁(q))))
~~~

**范围**　对象事实和指定判断者另给。这里考察可否复原，不以客观正确的假设冒充综合的来源。

### 0953

反例　[`oneSubject`](../../PhilosophyLean/HegelLogicSystem.lean#L1725)

可以各表象都归同一主体，两种联结都不计次序、重复同一项时仍得原项，却在两个异项合并时结果不同。

~~~text
∃(owner : 𝔹 → 𝟙) (f, g : 𝔹 → 𝔹 → 𝔹) . (∀(x, y : 𝔹) . owner(x) = owner(y)) ∧ (∀(x, y : 𝔹) . f(x, y) = f(y, x) ∧ g(x, y) = g(y, x)) ∧ (∀(x : 𝔹) . f(x, x) = x ∧ g(x, x) = x) ∧ f(true, false) ≠ g(true, false)
~~~

**范围**　归属关系未对运算加限制。即使补上两条运算规律也没有选定这一种综合。

## 物自身与抽去一切规定的活动

[§§41–46，GW 20，80–82 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-44>)

> Die Kategorien sind daher unfähig

黑格尔对物自身的批评从抽去规定的活动入手。若把对象一切可列内容都抽掉，还能否凭剩余的内容分开所谓的彼岸事物。

### 0954

推论　[`abstraction`](../../PhilosophyLean/HegelLogicSystem.lean#L721)

若每项都没有任何列入的规定，则任意两项在全部这些规定上都相同。

~~~text
∀(X, I : 𝒰) (content : X → I → Prop) . (∀(x : X) . EmptyContent(content(x))) ⟶ (∀(x, y : X) . SameContent(content(x), content(y)))
~~~

**范围**　空的是选定的内容表。没从同表推出两个对象本身相等。

### 0955

推论　[`emptyBeyond`](../../PhilosophyLean/HegelLogicSystem.lean#L1736)

若各项内容皆空且确有一个外给区别一处有一处无，则能凭内容判断内容为空，却不能凭内容判断那个区别。

~~~text
∀(X, I : 𝒰) (content : X → I → Prop) . (∀(x : X) . EmptyContent(content(x))) ⟶ (∀(x, y : X) (distinction : X → Prop) . distinction(x) ⟶ ¬distinction(y) ⟶ ByContent(content, λ(z : X) . EmptyContent(content(z))) ∧ ¬ByContent(content, distinction))
~~~

**范围**　所知的“空”来自全部已除去这项操作。外给差别不由此得到根据。

## 同一个“我”与灵魂的持存

[§47，GW 20，82–84 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-47>)

> in meinem Bewußtsein

在每个表象里能够说我是作规定的主体，若进而给灵魂本身下实体性的判断，要看这种同一性究竟在什么层次上成立。

### 0956

反例　[`subjectPersistence`](../../PhilosophyLean/HegelLogicSystem.lean#L1746)

可以两时两种解释中的我标记全同，从整段记录能读出末次标记，却读不出承载者在两时是否同一。

~~~text
∃(trace : 𝔹 → 𝔹 → 𝟙) (bearer : 𝔹 → 𝔹 → 𝔹) . (∀(w, t : 𝔹) . trace(w, t) = ⋆) ∧ Expressible(trace, λ(w : 𝔹) . trace(w, true)) ∧ ¬Expressible(trace, λ(w : 𝔹) . bearer(w, false) = bearer(w, true))
~~~

**范围**　标记只用单元素值，承载者另外给值。这里复核的是推理的限度，未裁定灵魂是否持存。

## 世界作为无条件整体引出的二律背反

[§48，GW 20，84–85 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-48>)

> gerät sie in Antinomien

在世界作为无条件整体的问题上，理性对相反两端都能给出理由。若先把各端支持的对象列成两组，什么时候还能给出一致的真值分派。

### 0957

概念与条件　[`opposedReasons`](../../PhilosophyLean/HegelLogicSystem.lean#L1761)

存在一项真值判定，凡肯定根据所及都真、凡否定根据所及都不真，恰好当没有同一项同时落在两组根据中。

~~~text
∀(X : 𝒰) (affirm, deny : X → Prop) . (∃(truth : X → Prop) . Requires(affirm, truth) ∧ Excludes(deny, truth)) ↔ ¬(∃(x : X) . affirm(x) ∧ deny(x))
~~~

**范围**　后一方向可按肯定域本身取真。没有说明现实论证是否同一意义、同一对象，亦未演绎具体二律背反。

## 往上追到普遍者和由概念转到存在

[§§49–52，GW 20，86–92 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-50>)

> eine erfüllte Welt

从已经充满规定的世界出发向普遍者提升，和从思想走向存在，是这里分别考察的两条证明途径。抽象里丢掉哪些东西，作为一个形式规定的存在可否承担某项特定内容，须分别追问。

### 0958

推论　[`ascent`](../../PhilosophyLean/HegelLogicSystem.lean#L1773)

若抽取形式能遍历形式域，且两个不同起点同形，就不能由形式复得起点本身。某种内容可复得恰好当同形者必同内容。

~~~text
∀(X, V, Y : 𝒰) (form : X → Y) (content : X → V) . Onto(form) ⟶ (∀(x, y : X) . form(x) = form(y) ⟶ x ≠ y ⟶ ¬Expressible(form, id) ∧ (Expressible(form, content) ↔ (∀(a, b : X) . form(a) = form(b) ⟶ content(a) = content(b))))
~~~

**范围**　抽象只保留等值类。某种内容得以保存并未说明原有规定的扬弃或神的实在性。

### 0959

反例　[`formalBeing`](../../PhilosophyLean/HegelLogicSystem.lean#L1781)

有两个场合都给出直接性，凡合于特定说明的对象都伴随这种直接性，然而凭直接性仍读不出是否有合于说明的对象。

~~~text
∃(spec : 𝔹 → 𝔹 → Prop) (immediate : 𝔹 → Prop) . (∀(w : 𝔹) . immediate(w)) ∧ (∀(w, x : 𝔹) . spec(w, x) ⟶ immediate(w)) ∧ ¬Expressible(immediate, λ(w : 𝔹) . ∃(x : 𝔹) . spec(w, x))
~~~

**范围**　给一处放入实例另一处留空。神的概念是否许抽掉存在，已超出这个形式试验。

## 抽象不矛盾的要求与善的具体内容

[§§53–54，GW 20，92–93 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-54>)

> daß kein Widerspruch in dem Bestimmen stattfinde

黑格尔指出，把法则限制在抽象同一会留下内容问题，善还须取得外在的客观性。下例另列一些要求和禁令，检验它们对许可范围的规定。

### 0960

推论　[`determinateLaw`](../../PhilosophyLean/HegelLogicSystem.lean#L1835)

若所要求与所禁止无重叠，包进所有要求并排除所有禁止的任两份准许表都相同，恰好当每项都已受要求或禁止。

~~~text
∀(X : 𝒰) (demand, forbid : X → Prop) . ¬(∃(x : X) . demand(x) ∧ forbid(x)) ⟶ ((∀(p, q : X → Prop) . conforms(demand, forbid, p) ⟶ conforms(demand, forbid, q) ⟶ SameContent(p, q)) ↔ (∀(x : X) . demand(x) ∨ forbid(x)))
~~~

**范围**　容许用任意集合填补空白，且无额外的义务间关系。这不把康德的普遍化检验化约为查表。

## 反思判断力遇到的统一

[§§55–58，GW 20，93–95 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-56>)

> in endlichen Erscheinungen

在天才、美与有机体的场合，普遍与特殊的关系有了别的规定。黑格尔追问为何只在这些经验事例中承认统一。若按某一方面取样，有哪些断言能从样本移到一切事物。

### 0961

概念与条件　[`finiteExhibits`](../../PhilosophyLean/HegelLogicSystem.lean#L1857)

只就形式而言，凡在已见项上普遍成立的性质都对全域成立，恰好当每一项都与一个已见项同形。

~~~text
∀(X, I : 𝒰) (form : X → I) (seen : X → Prop) . (∀(p : I → Prop) . (∀(x : X) . seen(x) ⟶ p(form(x))) ⟶ (∀(x : X) . p(form(x)))) ↔ (∀(x : X) . ∃(y : X) . seen(y) ∧ form(y) = form(x))
~~~

**范围**　量化一切形式谓词。这里没要求样本有限，也没说凡有一般规定就必可直观。

### 0962

反例　[`limitedContent`](../../PhilosophyLean/HegelLogicSystem.lean#L1869)

可以每种第一坐标都见过，所见都满足某种统一，仍有未见项不满足，也不能仅据第一坐标判断统一。

~~~text
∃(seen, unity : 𝔹 × 𝔹 → Prop) . (∀(p : 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . seen(x) ⟶ p(π₁(x))) ⟶ (∀(x : 𝔹 × 𝔹) . p(π₁(x)))) ∧ Requires(seen, unity) ∧ ¬(∀(x : 𝔹 × 𝔹) . unity(x)) ∧ ¬Expressible(π₁, unity)
~~~

**范围**　两对坐标足以造成取样偏差。关于形式的全称保证不能转用于没有随形式固定的性质。

### 0963

推论　[`mutualUse`](../../PhilosophyLean/HegelLogicSystem.lean#L1886)

若两项互相取用，且每一活跃项所用的项都活跃，则两者一同活跃或一同不活跃。可以有两种满足这种依赖的安排，一种让前项活跃，另一种不让。

~~~text
∀(I : 𝒰) (use : I → I → Prop) (i, j : I) . use(i, j) ⟶ use(j, i) ⟶ (∀(active : I → Prop) . supported(use, active) ⟶ (active(i) ↔ active(j))) ∧ (∃(p, q : I → Prop) . supported(use, p) ∧ supported(use, q) ∧ p(i) ∧ ¬q(i))
~~~

**范围**　全开和全关都满足规则。器官如何互相产生、怎样维持个体，不由这条必要条件给出。

## 世界的状况与道德的终极目的

[§§59–60 及注，引康德《判断力批判》1790 年本 427 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-59>)

> Übereinstimmung des Weltzustands

黑格尔引康德来确定终极目的在何种意义下是我们的。试将一项行动及其世界状况对各个目的的贡献列开，考查每一种行为有相应条件与同一世界适合所有行为相距多少。

### 0964

概念与条件　[`natureNeeded`](../../PhilosophyLean/HegelLogicSystem.lean#L1900)

给定一次行动和一个世界，每一目的由行动或自然满足，恰好当凡行动未办到的目的都由该世界的自然条件满足。

~~~text
∀(A, I, W : 𝒰) (aim : I → Prop) (act : A → I → Prop) (nature : W → I → Prop) (a : A) (w : W) . realizedAt(aim, act, nature, a, w) ↔ (∀(i : I) . aim(i) ⟶ ¬act(a, i) ⟶ nature(w, i))
~~~

**范围**　实现条件取作两者择一即可，容许共同达到。必须协力才成的情形尚待另建。

### 0965

推论　[`commonWorld`](../../PhilosophyLean/HegelLogicSystem.lean#L1911)

存在一个世界让所有行动都得到足够配合，恰好当有一个世界能补足每个至少有一行动未能达到的目的。

~~~text
∀(A, I, W : 𝒰) (aim : I → Prop) (act : A → I → Prop) (nature : W → I → Prop) . (∃(w : W) . ∀(a : A) . realizedAt(aim, act, nature, a, w)) ↔ (∃(w : W) . ∀(i : I) . aim(i) ⟶ (∃(a : A) . ¬act(a, i)) ⟶ nature(w, i))
~~~

**范围**　后一式仍要求同一世界包办所有缺项。这里也未要求实际有行动。

### 0966

反例　[`differentConditions`](../../PhilosophyLean/HegelLogicSystem.lean#L1925)

两项都当作目的时，可使每一行动各有能补足它的世界，却没有一个世界可配合全部行动。

~~~text
∃(act, nature : 𝔹 → 𝔹 → Prop) . (∀(a : 𝔹) . ∃(w : 𝔹) . realizedAt(λ(x : 𝔹) . ⊤, act, nature, a, w)) ∧ ¬(∃(w : 𝔹) . ∀(a : 𝔹) . realizedAt(λ(x : 𝔹) . ⊤, act, nature, a, w))
~~~

**范围**　两个行动各缺一项，两种自然条件各补一项。不能在找世界后任意更换行动。

### 0967

反例　[`purposeAndAuthor`](../../PhilosophyLean/HegelLogicSystem.lean#L2001)

可让两处条件都成立且都有达成者，仍无法从条件读出是否有人既设定又达成目的。

~~~text
∃(condition, sets, achieves : 𝔹 → 𝟙 → Prop) . (∀(w : 𝔹) . condition(w, ⋆) ∧ (∃(a : 𝟙) . achieves(w, a))) ∧ ¬Expressible(condition, λ(w : 𝔹) . ∃(a : 𝟙) . sets(w, a) ∧ achieves(w, a))
~~~

**范围**　观察到配合甚至观察到有人达到，都未建起意向与结果的联系。例中行动者域只有一项。

## 把和谐延到未来

[§60 正文及说明，GW 20，96–100 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-60>)

> der unendliche Progreß

终极目的总以应当的形式出现，和谐就一再推到未来。下列推演用自然数时序检验各项先后实现和全体共同实现的关系。末项回到说明中对有限和缺陷的辨认。

### 0968

概念与条件　[`commonTime`](../../PhilosophyLean/HegelLogicSystem.lean#L1943)

若每项恰从其到期之时起完成，存在一个时点使从此全部完成，恰好当所有到期时刻有共同上界。

~~~text
∀(I : 𝒰) (due : I → ℕ) (done : ℕ → I → Prop) . (∀(n : ℕ) (i : I) . done(n, i) ↔ due(i) ≤ n) ⟶ ((∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ (∀(i : I) . done(m, i))) ↔ (∃(n : ℕ) . ∀(i : I) . due(i) ≤ n))
~~~

**范围**　预设已知每项的确切期限，全体上界却不是随之给定的。

### 0969

推论　[`finiteFulfilment`](../../PhilosophyLean/HegelLogicSystem.lean#L1981)

若完成会保持且各项终能完成，则任给一张有限清单，总有一时刻从此单内各项全都完成。

~~~text
∀(I : 𝒰) (done : ℕ → I → Prop) . (∀(n, m : ℕ) . n ≤ m ⟶ (∀(i : I) . done(n, i) ⟶ done(m, i))) ⟶ (∀(i : I) . ∃(n : ℕ) . done(n, i)) ⟶ (∀(items : List(I)) . ∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ (∀(i : I) . i ∈ items ⟶ done(m, i)))
~~~

**范围**　时刻随清单而定，重复项无妨。全体有限尚未给定。

### 0970

反例　[`progressWithoutFulfilment`](../../PhilosophyLean/HegelLogicSystem.lean#L1952)

可安排这样的历程。每一项从某个时刻起始终完成。从每一步到下一步都有此前一步尚未完成的项取得完成。却没有一个时刻，自此所有项都始终完成。

~~~text
∃(done : ℕ → ℕ → Prop) . (∀(i : ℕ) . ∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ done(m, i)) ∧ (∀(n : ℕ) . ∃(i : ℕ) . ¬done(n, i) ∧ done(n + 1, i)) ∧ ¬(∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ (∀(i : ℕ) . done(m, i)))
~~~

**范围**　依次完成自然数编号的各项。每时刻确有进步，故失败不依赖停滞或倒退。

### 0971

反例　[`missingStandard`](../../PhilosophyLean/HegelLogicSystem.lean#L1966)

可以各处的标准相对空表都有所多出，却不能由“总有所欠”复得各处标准。

~~~text
∃(measure : 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . Difference(measure(x), λ(x′ : 𝔹) . ⊥)) ∧ ¬Expressible(λ(x : 𝔹) . Difference(measure(x), λ(x′ : 𝔹) . ⊥), measure)
~~~

**范围**　以实际一项也没有为底，把差距压成是否有差距。知道缺陷的具体所在时能判断多少，须再说明掌握了什么。

## 直接知识对有条件认识的批评

[第三种态度 §§61–63，GW 20，100–104 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-62>)

> beschränkte Bestimmungen

若思想只在有限的知性规定里承接条件，怎样得到无条件者。雅各比等人诉诸直接知识时，何谓信仰、知识，各自究竟以何为内容，也影响争论。

### 0972

例证　[`conditionedRegress`](../../PhilosophyLean/HegelLogicSystem.lean#L2683)

可使每项还有条件，找不到一项没有条件。

~~~text
∃(condition : ℕ → ℕ → Prop) . (∀(n : ℕ) . ∃(m : ℕ) . condition(n, m)) ∧ ¬(∃(n : ℕ) . ∀(m : ℕ) . ¬condition(n, m))
~~~

**范围**　取下一数作条件。结论只说没有无条件项，公式本身也容许彼此循环作条件。

**相关校读证明**　[Enz.selfDependency](../companion/Enz.md#s2)

### 0973

推论　[`renamedAttitude`](../../PhilosophyLean/HegelLogicSystem.lean#L2693)

若信仰与知识在每一项上同真同假，就没有只属其中一边的项。

~~~text
∀(X : 𝒰) (faith, knowledge : X → Prop) . (∀(x : X) . faith(x) ↔ knowledge(x)) ⟶ ¬(∃(x : X) . faith(x) ∧ ¬knowledge(x) ∨ knowledge(x) ∧ ¬faith(x))
~~~

**范围**　先假设同外延。它没有凭名称相近便认定两者有相同根据或确信方式。

## 数学家熟练后的直接作答与先前的推演

[§§64–68，GW 20，104–110 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-66>)

> Der Mathematiker

熟练者不必每回重作繁复推演。宗教和伦理生活又有教养的经历。黑格尔暂且接受对方拿意识中的事实为据的做法，转问同一经验能否容许把先行养成一概排除。

### 0974

推论　[`presentAndAcquired`](../../PhilosophyLean/HegelLogicSystem.lean#L2704)

若有既当下呈现又经过获得的内容，这两种规定就不互斥。

~~~text
∀(X : 𝒰) (present, acquired : X → Prop) . (∃(x : X) . present(x) ∧ acquired(x)) ⟶ ¬Excludes(present, acquired)
~~~

**范围**　关键的事例由前提给定。没有证明凡呈现者都须有同一来历。

### 0975

推论　[`educationRemains`](../../PhilosophyLean/HegelLogicSystem.lean#L2712)

若有直接知道又经教育的实例，就有这样的实例且两种规定不相斥。

~~~text
∀(X : 𝒰) (immediate, educated : X → Prop) . (∃(x : X) . immediate(x) ∧ educated(x)) ⟶ (∃(x : X) . immediate(x) ∧ educated(x) ∧ ¬Excludes(immediate, educated))
~~~

**范围**　后一项不排斥是全域结论。§68 从结合的恒常性说到本质关联还多走了一步。

## 理念、存在和确信本身的分量

[§§69–74，GW 20，110–115 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-70>)

> noch bloß ein Sein für sich

在“神存在”一例，单取主观思想或单取存在都不够。若拿直接确信充当真理标准，还要说明如何辨别彼此冲突的确信，以及由有神如何说到神的规定。

### 0976

推论　[`reciprocalMediation`](../../PhilosophyLean/HegelLogicSystem.lean#L2723)

若有理念而无存在、又有存在而无理念的实例，则二者兼有要求每一项且不同于单独任一项。

~~~text
∀(X : 𝒰) (idea, being : X → Prop) . (∃(x : X) . idea(x) ∧ ¬being(x)) ⟶ (∃(x : X) . being(x) ∧ ¬idea(x)) ⟶ Requires(IdeaBeing(idea, being), idea) ∧ Requires(IdeaBeing(idea, being), being) ∧ ¬SameContent(IdeaBeing(idea, being), idea) ∧ ¬SameContent(IdeaBeing(idea, being), being)
~~~

**范围**　统一暂取为合取。兼有并不包含两方面彼此通过对方才成立的过程。

### 0977

反例　[`assuranceCannotChoose`](../../PhilosophyLean/HegelLogicSystem.lean#L2741)

让两个备选都给出一模一样的直接保证，便不能由此复原是哪一个备选。

~~~text
∃(immediate : 𝔹 → 𝟙) . (∀(x : 𝔹) . immediate(x) = ⋆) ∧ ¬Expressible(immediate, id)
~~~

**范围**　只记录有没有这种保证，不记录所确信的内容及理由。

### 0978

反例　[`existenceDoesNotDetermineContent`](../../PhilosophyLean/HegelLogicSystem.lean#L2750)

两种内容的存在读数都可以是肯定的，因而不能由该读数复得内容。

~~~text
∃(existsAt : 𝔹 → 𝔹) . (∀(x : 𝔹) . existsAt(x) = true) ∧ ¬Expressible(existsAt, id)
~~~

**范围**　考察两个备选而非假定有两位神。若有独特概念规定，须另行列明。

## 思想态度的回顾

[§§75–77，尤 §76 第三点，GW 20，115–117 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-76>)

> Existenz äußerer Dinge

直接知识之说显示出与近代形而上学起点的亲缘。黑格尔分别回顾关于我、神、外物的说法。外物的感性呈现可否单凭直接性获真，须专门看第三点。

### 0979

推论　[`factualCorrection`](../../PhilosophyLean/HegelLogicSystem.lean#L2759)

给出一个直接又有中介的实例，即可排除二者互斥。另有一种不区分两项的形式不能让人由它复得原项。

~~~text
∀(X : 𝒰) (immediate, mediated : X → Prop) . (∃(x : X) . immediate(x) ∧ mediated(x)) ⟶ ¬Excludes(immediate, mediated) ∧ (∃(shape : 𝔹 → 𝟙) . ¬Expressible(shape, id))
~~~

**范围**　后一个例子不依赖前一个实例。合取写法没有建立二者间的推导。

### 0980

反例　[`sensory_presence_does_not_determine_truth`](../../PhilosophyLean/HegelLogicSystem.lean#L3075)

可有两项同样在场，在场的范围却与真的范围不同。

~~~text
∃(present, trueOf : 𝔹 → Prop) . (∀(x : 𝔹) . present(x)) ∧ ¬SameContent(present, trueOf)
~~~

**范围**　只须有一个在场而不真，未要求另有一项在场且真。在场怎样与感官相联由解释补入。

**相关校读证明**　[Enz.oneTrueOneFalse](../companion/Enz.md#s3)

### 0981

反例　[`abstract_assurance_adds_no_determination`](../../PhilosophyLean/HegelLogicSystem.lean#L3086)

仅留下同一种确信记号，无法据此辨认两种候选内容。

~~~text
∃(assurance : 𝔹 → 𝟙) . ¬Expressible(assurance, id)
~~~

**范围**　取值域只有一个元素。§77 回顾笛卡尔从开端走向进一步认识，例子只讲停在记号上的情形。

### 0982

反例　[`rejection_does_not_supply_an_alternative`](../../PhilosophyLean/HegelLogicSystem.lean#L3096)

把两种选择都登记成“已拒绝”一个记号，就不能从中恢复选了哪一种。

~~~text
¬Expressible(RejectedShape, id)
~~~

**范围**　拒绝何种方法、对它的限制知道多少，记号里都未保存。

## 把直接与中介看成互斥的预设

[§78，参 §§65–68、77，GW 20，117–118 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-78>)

> eine bloße Voraussetzung

直接性与中介各自独立且相互不容，这本身是须审查的预设。§78 还谈到系统地怀疑各预设和进入纯思的决断。以下两条处理前一个问题。

### 0983

推论　[`immediacy_and_mediation_need_not_be_independent`](../../PhilosophyLean/HegelLogicSystem.lean#L3103)

若有兼具直接性和中介的实例，两者就不互斥。

~~~text
∀(X : 𝒰) (immediate, mediated : X → Prop) . (∃(x : X) . immediate(x) ∧ mediated(x)) ⟶ ¬Excludes(immediate, mediated)
~~~

**范围**　这里检验相容性。若把独立理解成互不决定，仅有一个共同实例没有裁定它。

### 0984

推论　[`acquiredImmediacy`](../../PhilosophyLean/HegelLogicSystem.lean#L727)

若有人当下就知道某项学来的内容，直接知道与学来就能相容。

~~~text
∀(X : 𝒰) (immediate, learned : X → Prop) . (∃(x : X) . immediate(x) ∧ learned(x)) ⟶ ¬Excludes(immediate, learned)
~~~

**范围**　量词实际落在给定的实例域。人、时刻和学习经过由每一实例的解释承担。

## 每一逻辑实项的三个方面与逻辑学的分部

[§§79–83，GW 20，118–121 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-79>)

> Das Logische hat der Form nach drei Seiten

§79 把知性的、辩证的或否定理性的、思辨的或肯定理性的方面称作每个概念、每一真理的环节。§83 才分有论、本质论、概念与理念之学。下面把一个值及其反转放进同一条记录，检验能从记录认回的规定。反转是模型所给的运算，§81 所说有限规定自身的扬弃还须在具体过渡中说明。

### 0985

例证　[`three_sides_belong_to_each_logical_instance`](../../PhilosophyLean/HegelLogicSystem.lean#L3136)

在所选二值记录中，每个输入都原样占首位，次位与它有别，且整条记录能唯一认回输入。

~~~text
∀(state : 𝔹) . sidePresent(state, abstract) ∧ sidePresent(state, dialectical) ∧ sidePresent(state, speculative)
~~~

**范围**　三项现在有各自的检验。首位已固定原项，故整条记录的可辨认性仍较弱。此例没有导出各规定怎样过渡。

**相关校读证明**　[Enz.deficientRecords](../companion/Enz.md#s4)

### 0986

例证　[`bool_dialectic_is_immanent`](../../PhilosophyLean/HegelLogicSystem.lean#L3124)

二值反转不留原值，再反转一次回到原值。

~~~text
ImmanentNegation(notᵦ)
~~~

**范围**　内在性在此名称下只检验两个等式性质。一个从外面指定的对调也会通过。

### 0987

概念与条件　[`speculative_result_retains_its_determination`](../../PhilosophyLean/HegelLogicSystem.lean#L3147)

所得对子第一项为给定规定，第二项为其反转。

~~~text
∀(x : 𝔹) . π₁(determinateResult(x)) = x ∧ π₂(determinateResult(x)) = notᵦ(x)
~~~

**范围**　所谓保留由构造给定。因反转已定，第一项在本例足够复得第二项，不能用这里的投影说明一概恢复不了。

**相关校读证明**　[Enz.recoverPair](../companion/Enz.md#s5)

## 有的展开和向内深入

[有论 §§84–85，GW 20，121–122 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-84>)

> ein Übergehen in Anderes

有的规定彼此是他者，进一步规定是过渡。同时，概念由自在而展开，有则深入自身。谈绝对者的定义时 §85 特别点出开头与从差别回来的简单关系。

### 0988

推论　[`transition_requires_another`](../../PhilosophyLean/HegelLogicSystem.lean#L3992)

若有一步过渡，且过渡总在不同项间，这一步的两端便不同。

~~~text
∀(A : 𝒰) (step : A → A → Prop) (a, b : A) . step(a, b) ⟶ (∀(x, y : A) . step(x, y) ⟶ x ≠ y) ⟶ a ≠ b
~~~

**范围**　差异由全称前提给出。未证明每一项都能过渡。

### 0989

概念与条件　[`articulation_and_return`](../../PhilosophyLean/HegelLogicSystem.lean#L3998)

若给出从甲到乙的外展与从乙到甲的内入，便有这两个方向的合取。

~~~text
∀(A : 𝒰) (outward, inward : A → A → Prop) (a, b : A) . outward(a, b) ⟶ inward(b, a) ⟶ outward(a, b) ∧ inward(b, a)
~~~

**范围**　只把已给事实放在一起。§84 的同一次进一步规定为什么有两重意义，仍须解释。

**相关校读证明**　[Enz.separateDirections](../companion/Enz.md#s6)

### 0990

反例　[`position_labels_do_not_force_return`](../../PhilosophyLean/HegelLogicSystem.lean#L4004)

任给称作第一、第二、第三的三项，总有一种关系不让第三回到第一。

~~~text
∀(A : 𝒰) (first, second, third : A) . ∃(returnRelation : A → A → Prop) . ¬returnRelation(third, first)
~~~

**范围**　可取空关系。三名称容许同指一物，连第一到第二的行程也没有作为条件。

**相关校读证明**　[Enz.threeOnARoute](../companion/Enz.md#s7)

## 作为开端的纯有尚无特定规定

[§§86–88，GW 20，122–126 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-86>)

> das unbestimmte, einfache Unmittelbare

若开端已有从先前规定而得的内容，作为最初开端便有待说明。纯有与无还举不出可供区别的规定。拿某件事物或某个目的的有无来反驳时，已经添入了特定内容。

### 0991

校读　[`mediated_identity_is_not_first`](../../PhilosophyLean/HegelLogicSystem.lean#L4017)

若先项与当前项不同，则不能说二者相等。

~~~text
∀(A : 𝒰) (prior, current : A) . prior ≠ current ⟶ ¬(prior = current)
~~~

**范围**　前提与结论按定义相同。即使称一者为先项，也没有表示中介或最初性。

**相关校读证明**　[Enz.mediatedHasAPrior](../companion/Enz.md#s8)

### 0992

推论　[`discriminator_breaks_pure_indeterminacy`](../../PhilosophyLean/HegelLogicSystem.lean#L4023)

若一个谓词一处有一处无，则不能说任取谓词两处总相当。

~~~text
∀(A : 𝒰) (p : A → Prop) (a, b : A) . p(a) ⟶ ¬p(b) ⟶ ¬(∀(q : A → Prop) . q(a) ↔ q(b))
~~~

**范围**　若允许一切谓词，连与某物相等也能拿来区分。需说明纯思开端许可哪些规定。

### 0993

例证　[`same_determinations_without_identity`](../../PhilosophyLean/HegelLogicSystem.lean#L4043)

可有两项虽不同却在所给的一个规定上相当。

~~~text
∃(A : 𝒰) (being, nothing : A) (d : A → Prop) . being ≠ nothing ∧ (d(being) ↔ d(nothing))
~~~

**范围**　只给一个共同的谓词。不可读成对一切可想的规定都相同。

### 0994

推论　[`concrete_content_adds_a_distinction`](../../PhilosophyLean/HegelLogicSystem.lean#L4051)

若一端满足给定目的而另一端不满足，便有一个能区别两端的谓词。

~~~text
∀(A : 𝒰) (a, b : A) (purpose : A → Prop) . purpose(a) ⟶ ¬purpose(b) ⟶ (∃(q : A → Prop) . q(a) ∧ ¬q(b))
~~~

**范围**　直接拿目的作见证。此时已经带入具体内容。

### 0995

推论　[`emptyOrigin`](../../PhilosophyLean/HegelLogicSystem.lean#L5189)

若两起点在列出的规定上一无所有，且起点同规定便通向同样的去处，则任一边到对方的一步都迫使对方有到自身的一步。

~~~text
∀(X, P : 𝒰) (d : P → X → Prop) (step : X → X → Prop) (x, y : X) . (∀(p : P) . ¬d(p, x)) ⟶ (∀(p : P) . ¬d(p, y)) ⟶ (∀(a, b, c : X) . (∀(p : P) . d(p, a) ↔ d(p, b)) ⟶ step(a, c) ⟶ step(b, c)) ⟶ (step(x, y) ⟶ step(y, y)) ∧ (step(y, x) ⟶ step(x, x))
~~~

**范围**　关系只对起点内容不变，终点仍是逐项分的。若再禁自返，这样的相互过渡就受阻。

**相关校读证明**　[Enz.emptyHasNoArrow](../companion/Enz.md#s9)

## 从一个表象里认出有和无

[§88 说明 3–4，GW 20，126–128 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> das Werden

听者说不能表象有无的统一，黑格尔请他分析早已熟悉的变易和开端。问题在于能否在同一个表象中认出两项。只说统一还可能遗漏同时给出的差别。

### 0996

反例　[`inOnePresentation`](../../PhilosophyLean/HegelLogicSystem.lean#L5200)

两方面可各有实例却无共同实例。也可以两者有共同实例且确有看过的实例，却始终没看到兼具两者的那个。

~~~text
(∃(a, b : 𝔹 → Prop) . (∃(x : 𝔹) . a(x)) ∧ (∃(y : 𝔹) . b(y)) ∧ ¬(∃(z : 𝔹) . a(z) ∧ b(z))) ∧ (∃(a, b, seen : 𝔹 → Prop) . (∃(z : 𝔹) . a(z) ∧ b(z)) ∧ (∃(t : 𝔹) . seen(t)) ∧ ¬(∃(u : 𝔹) . seen(u) ∧ a(u) ∧ b(u)))
~~~

**范围**　可看出共现还要靠辨认。共同实例也比两方面不可分弱。

### 0997

概念与条件　[`notYet`](../../PhilosophyLean/HegelLogicSystem.lean#L5215)

已有完成项且未全部完成，恰好当可指出不同的已成项和未成项，并给出两种保留既成者的扩展，一种全部完成，另一种让该未成项仍空着。

~~~text
∀(X : 𝒰) (done : X → Prop) . (∃(x : X) . done(x)) ∧ ¬(∀(y : X) . done(y)) ↔ (∃(x, y : X) . done(x) ∧ ¬done(y) ∧ x ≠ y ∧ (∃(finish, stay : X → Prop) . (∀(a : X) . done(a) ⟶ finish(a) ∧ stay(a)) ∧ (∀(a : X) . finish(a)) ∧ ¬stay(y)))
~~~

**范围**　扩展只是两张表，未说两条未来在现实中都可能。分项已经具体化，宜作开端一例的分析。

### 0998

概念与条件　[`orderForgotten`](../../PhilosophyLean/HegelLogicSystem.lean#L5236)

一个关于两端的判定仅凭出现了哪些项就能作出，恰好当有此判定时调换前后仍成立。

~~~text
∀(X : 𝒰) (test : X → X → Prop) . (∃(read : (X → Prop) → Prop) . ∀(a, b : X) . read(occurs(a, b)) ↔ test(a, b)) ↔ (∀(a, b : X) . test(a, b) ⟶ test(b, a))
~~~

**范围**　对所有两端量化，调换可做两次。无序记录仍能保留两项有别，不能一并保存方向。

## “从无只生无”与“某物只从某物生成”

[§88 说明 5 至 §90，GW 20，128–130 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-88>)

> Aus nichts wird nichts

黑格尔把这两句旧说同有无相互过渡的变易相对照。第 999 项把“只从”按必要条件读，检验两句各自排除的方向。下一项另以二值反转检验由运动的两端选出一个结果的困难。

### 0999

推论　[`fromNothing`](../../PhilosophyLean/HegelLogicSystem.lean#L5266)

在有无二值中，从无只到无与终点为有则起点为有相当。两句合用仍可从有到无。将第一句配上从有只到有才恰好要求始末相同。

~~~text
(∀(a, b : 𝔹) . a = false ⟶ b = false ↔ b = true ⟶ a = true) ∧ (∃(a, b : 𝔹) . (a = false ⟶ b = false) ∧ (b = true ⟶ a = true) ∧ a ≠ b) ∧ (∀(a, b : 𝔹) . (a = false ⟶ b = false) ∧ (a = true ⟶ b = true) ↔ a = b)
~~~

**范围**　特别留意“只从有而来”和“从有只会来有”的方向。这里的相同只说有无读数未变。

### 1000

推论　[`restAndSelection`](../../PhilosophyLean/HegelLogicSystem.lean#L5275)

反转没有不动值。对反转不变的读数恰为常值。每一对原值与反转值已穷尽两值，且没有对所有取值集合都能随翻转一起翻转的单值选择。

~~~text
∀(V : 𝒰) . (∀(b : 𝔹) . notᵦ(b) ≠ b) ∧ (∀(f : 𝔹 → V) . (∀(b : 𝔹) . f(notᵦ(b)) = f(b)) ↔ (∀(a, b : 𝔹) . f(a) = f(b))) ∧ (∀(b, x : 𝔹) . occurs(b, notᵦ(b), x)) ∧ ¬(∃(choose : (𝔹 → Prop) → 𝔹) . ∀(p : 𝔹 → Prop) . choose(λ(b : 𝔹) . p(notᵦ(b))) = notᵦ(choose(p)))
~~~

**范围**　含两者的集合自身不变已足以拒绝这种选择。变易的消逝和定在的发生仍须另作说明。

### 1001

推论　[`pureBeginning`](../../PhilosophyLean/HegelLogicSystem.lean#L735)

若有、无两张规定表都空，则任一边都找不出为其独有的所列规定。

~~~text
∀(I : 𝒰) (being, nothing : I → Prop) . EmptyContent(being) ⟶ EmptyContent(nothing) ⟶ ¬Difference(being, nothing) ∧ ¬Difference(nothing, being)
~~~

**范围**　同样缺少规定只给出这一层的无差别。并未由空表生成过渡。

## 某物的质、限度与可变性

[§§90–94，GW 20，130–131 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-92>)

> Im Dasein ist die Bestimmtheit

有此质的某物，正因此有所否定。在此限度上如何理解可变、有限及不断过渡，须区别规定的界外还有他物和已有一条走到界外的路。

### 1002

推论　[`aCrossing`](../../PhilosophyLean/HegelLogicSystem.lean#L5308)

若一路可由有该质的点走到无该质的点，则有一段可达的相邻过渡从有到无，之后仍可达终点。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (p : X → Prop) (x, z : X) . Route(r, x, z) ⟶ p(x) ⟶ ¬p(z) ⟶ (∃(a, b : X) . Route(r, x, a) ∧ r(a, b) ∧ Route(r, b, z) ∧ p(a) ∧ ¬p(b))
~~~

**范围**　路径按有限次连接生成。结论找见一步，尚无唯一性，也没有从界限本身推出通路。

### 1003

反例　[`boundedWithoutLoss`](../../PhilosophyLean/HegelLogicSystem.lean#L5321)

可使有此质和无此质的实例都存在，每项也都可走到另一项，却没有一条路让有此质者失去该质。

~~~text
∃(p : 𝔹 × 𝔹 → Prop) (r : 𝔹 × 𝔹 → 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . p(x)) ∧ (∃(z : 𝔹 × 𝔹) . ¬p(z)) ∧ (∀(x : 𝔹 × 𝔹) . ∃(y : 𝔹 × 𝔹) . x ≠ y ∧ r(x, y)) ∧ (∀(x, z : 𝔹 × 𝔹) . Route(r, x, z) ⟶ p(x) ⟶ p(z))
~~~

**范围**　让第一坐标管质，第二坐标改变。非平凡的移动和质变有别。

### 1004

推论　[`alwaysAnother`](../../PhilosophyLean/HegelLogicSystem.lean#L5341)

若每个有此规定者都能过渡到不同的同类项，则从任一该类项起都能走任给有限步，终点仍具这项规定。

~~~text
∀(X : 𝒰) (p : X → Prop) (r : X → X → Prop) . (∀(x : X) . p(x) ⟶ (∃(y : X) . r(x, y) ∧ x ≠ y ∧ p(y))) ⟶ (∀(n : ℕ) (x : X) . p(x) ⟶ (∃(y : X) . steps(r, n, x, y) ∧ p(y)))
~~~

**范围**　每一步的相邻项不同，较远处可以重访原项。不能按步数去数彼此不同的个体。

## 他者的他者与回到自己

[§95 正文及说明，GW 20，131–133 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-95>)

> ein Anderes gegen dasselbe

双方就对方而言同是他者。黑格尔凭这一规定上的相同说到在他物中与自身相联。若读成走两步后必回原物，所需的关系条件有多强。

### 1005

推论　[`otherOfAnOther`](../../PhilosophyLean/HegelLogicSystem.lean#L5354)

对称关系中，任走两步都回到原项，恰好当每一项至多有一个后继。以不相等为关系，在二值域上从假出发可以走任意有限步。取三个自然数，还可让相邻者都相异且两端也相异。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(a, b : X) . r(a, b) ⟶ r(b, a)) ⟶ ((∀(a, b, c : X) . r(a, b) ⟶ r(b, c) ⟶ a = c) ↔ (∀(a, b, c : X) . r(a, b) ⟶ r(a, c) ⟶ b = c)) ∧ (∀(n : ℕ) . ∃(z : 𝔹) . steps(λ(x, y : 𝔹) . x ≠ y, n, false, z)) ∧ (∃(a, b, c : ℕ) . a ≠ b ∧ b ≠ c ∧ a ≠ c)
~~~

**范围**　后继可以是自身。若只数与自身相异的后继，一条自返边和一条通向别项的边就足以让两步不回原项。

### 1006

概念与条件　[`dualLimit`](../../PhilosophyLean/HegelLogicSystem.lean#L5370)

两个互斥范围各有实例，恰好当各自有内部项又在另一范围内有界外项。

~~~text
∀(X : 𝒰) (p, q : X → Prop) . (∀(x : X) . p(x) ⟶ ¬q(x)) ⟶ ((∃(x : X) . p(x)) ∧ (∃(y : X) . q(y)) ↔ boundedBy(p, q) ∧ boundedBy(q, p))
~~~

**范围**　所说有限在有外于自身的一面。没有用元素数目给有限下定义。

### 1007

推论　[`noNeutralisation`](../../PhilosophyLean/HegelLogicSystem.lean#L5381)

若合并不计先后，交换两项的替换不改相应保留判定，则合并后保留甲恰当也保留乙。

~~~text
∀(X, V : 𝒰) (join : X → X → V) (kept : X → V → Prop) . (∀(x, y : X) . join(x, y) = join(y, x)) ⟶ (∀(swap : X → X) (a, b : X) . swap(a) = b ⟶ swap(b) = a ⟶ (∀(x, y : X) . kept(x, join(x, y)) ↔ kept(swap(x), join(swap(x), swap(y)))) ⟶ (kept(a, join(a, b)) ↔ kept(b, join(a, b))))
~~~

**范围**　对称时不能只留一边。仍可都保留或都不保留，须另查何谓扬弃。

## 排斥、吸引和诸一的相同

[§§96–100，GW 20，133–136 页，§96 亦见 1830 年本 113 页](<https://www.e-rara.ch/download/pdf/26175933.pdf#page=174>)

> das Eins

一排斥他者，多者又每个都是一。表现在不同位置上的同一规定如何与相互排斥并存，继而怎样在量中既有分开又有共同单位，是这里相续的问题。GW 20 的一份数字转写在 und 处中断。1830 年印本在同页保有下文。

### 1008

推论　[`selfRelationOfMany`](../../PhilosophyLean/HegelLogicSystem.lean#L5408)

给定一个带此标记的位置，标记能通过不同位置和自身排斥，恰好当另有带同一标记的位置。单一位置域上无此事。

~~~text
∀(X, Q : 𝒰) (mark : X → Q) (q : Q) (x : X) . mark(x) = q ⟶ (viewedExclusion(mark, q, q) ↔ (∃(y : X) . mark(y) = q ∧ y ≠ x)) ∧ ¬viewedExclusion(λ(x′ : 𝟙) . q, q, q)
~~~

**范围**　排斥发生在不同位置。让标记层出现自己对自己的关系没有让任何位置异于它自己。

### 1009

推论　[`sharedUnit`](../../PhilosophyLean/HegelLogicSystem.lean#L5425)

不同编号的类标总相同，恰好当每一有限初段内都能选到一个共同类标。

~~~text
∀(Q : 𝒰) (kind : ℕ → Q) . (∀(a, b : ℕ) . a ≠ b ⟶ kind(a) = kind(b)) ↔ (∀(n : ℕ) . ∃(q : Q) . ∀(i : ℕ) . i < n ⟶ kind(i) = q)
~~~

**范围**　初段可先各选其标。任意两项总能放进同一初段才足以推出全体。

### 1010

概念与条件　[`adjacentChange`](../../PhilosophyLean/HegelLogicSystem.lean#L5441)

从一起点走给定步数，相邻两项次次同质，恰好当段内从头到尾各项都与起点同质。

~~~text
∀(Q : 𝒰) (quality : ℕ → Q) (i, k : ℕ) . (∀(j : ℕ) . j < k ⟶ quality(i + j) = quality((i + j) + 1)) ↔ (∀(j : ℕ) . j ≤ k ⟶ quality(i) = quality(i + j))
~~~

**范围**　包括中间项，不能仅比较两个端点。用等号表示同质，若取近似相同便未必传递。

### 1011

例证　[`finerWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L5468)

从正数个单位起逐次加倍份数，每次份数都增加。将每份二拆成两份一，前后合计相同。

~~~text
∀(n : ℕ) . 0 < n ⟶ (∀(d : ℕ) . n · 2 ^ d < n · 2 ^ (d + 1) ∧ count(List.replicate(n · 2 ^ d, 2)) = count(List.replicate(n · 2 ^ (d + 1), 1)))
~~~

**范围**　仅作任意有限次二分的算例，没有把实连续体定义成离散点列。

### 1012

推论　[`relatedOnes`](../../PhilosophyLean/HegelLogicSystem.lean#L741)

若两个编号不同，则后者有“异于前者”这一规定而前者无，两个编号所记的单位又相等。

~~~text
∀(I : 𝒰) (u : I) (n : ℕ) (a, b : Fin(n)) . a ≠ b ⟶ Limit(λ(i : Fin(n)) . i ≠ a, b, a) ∧ Copies(u, n, a) = Copies(u, n, b)
~~~

**范围**　单位是按同一给定值复制的。相等落在记录值，不落在位置上。

## 数中的分立数目、共同单位与算术运算

[§§101–102，GW 20，137–138 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-102>)

> die Anzahl, nach dem der Kontinuität die Einheit

黑格尔把分立的数目和贯通的单位都归于数，由这两个规定考察算术运算排列的根据。下例分别记录一列加数、它们的组织和总数。

### 1013

推论　[`equalBlocks`](../../PhilosophyLean/HegelLogicSystem.lean#L5461)

把同一个单位值列出若干遍再相加，所得为遍数乘单位值。

~~~text
∀(n, u : ℕ) . count(List.replicate(n, u)) = n · u
~~~

**范围**　单位取自然数，容许零和空列。用于比较同一总数有几种组织。

### 1014

推论　[`rowsOfNumbers`](../../PhilosophyLean/HegelLogicSystem.lean#L5479)

非空自然数列或含不同加数，或全列同值而值不同于项数，或全列同值且值就是项数。

~~~text
∀(row : List(ℕ)) . row ≠ [] ⟶ (∃(x, y : ℕ) . x ∈ row ∧ y ∈ row ∧ x ≠ y) ∨ (∃(u : ℕ) . row = List.replicate(len(row), u) ∧ len(row) ≠ u) ∨ row = List.replicate(len(row), len(row))
~~~

**范围**　这是按既有写法分情形，没有说列中总和只能按其中一法写出。

### 1015

推论　[`arithmeticReadings`](../../PhilosophyLean/HegelLogicSystem.lean#L5506)

一的合计等于项数。等组计数可交换项数和单位，二者相等时给出平方。一与三之和等于两个二之和，前一列却不是等组复制。

~~~text
∀(n, u : ℕ) . count(List.replicate(n, 1)) = n ∧ count(List.replicate(n, u)) = count(List.replicate(u, n)) ∧ count(List.replicate(n, n)) = n ^ 2 ∧ count(1 ∷ 3 ∷ []) = count(List.replicate(2, 2)) ∧ (∀(m, a : ℕ) . 1 ∷ 3 ∷ [] ≠ List.replicate(m, a))
~~~

**范围**　最后的同数异列说明合计会抹去运算所据的组织。平方只是幂运算的一个情形。

### 1016

推论　[`resolution`](../../PhilosophyLean/HegelLogicSystem.lean#L5528)

固定单位后，能由等组总数唯一认出项数恰好当单位为正。另无自然数的平方等于二。

~~~text
∀(u : ℕ) . ((∀(i, j : ℕ) . count(List.replicate(i, u)) = count(List.replicate(j, u)) ⟶ i = j) ↔ 0 < u) ∧ ¬(∃(n : ℕ) . n ^ 2 = 2)
~~~

**范围**　唯一辨认并不保证给任何总数都能反解。后二次方例的数域限在自然数。

## 广延量、强度与量在比中的规定

[§§103–106，GW 20，139–140 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-104>)

> Im Grade ist der Begriff des Quantums gesetzt

同一量限可以呈为广延的多和强度的简单。度从同别的量的关系得到规定。下例分别检验量的差别、越出给定量的可能和比中保持的规定。

### 1017

推论　[`degreesInUnits`](../../PhilosophyLean/HegelLogicSystem.lean#L5558)

在正单位下合计相同恰好当度数相同。两种单位在每个度数都给出相同合计，恰好当单位相同。

~~~text
∀(u, v : ℕ) . 0 < u ⟶ (∀(i, j : ℕ) . count(List.replicate(i, u)) = count(List.replicate(j, u)) ↔ i = j) ∧ ((∀(i : ℕ) . count(List.replicate(i, u)) = count(List.replicate(i, v))) ↔ u = v)
~~~

**范围**　同一度数在不同单位下未必是同量。计算先选了可以反复相加的标尺。

### 1018

推论　[`moreThanComparison`](../../PhilosophyLean/HegelLogicSystem.lean#L5575)

给定起项，若每一读数均可再增，就能超过任一自然数。若每项只须另有不同读数，则两项就能既满足要求又有最大者。

~~~text
∀(X : 𝒰) (read : X → ℕ) (start : X) . (∀(x : X) . ∃(y : X) . read(x) < read(y)) ⟶ (∀(n : ℕ) . ∃(y : X) . n < read(y)) ∧ (∃(f : 𝔹 → ℕ) . (∀(a : 𝔹) . ∃(b : 𝔹) . f(a) ≠ f(b)) ∧ (∃(t : 𝔹) . ∀(a : 𝔹) . f(a) ≤ f(t)))
~~~

**范围**　从任意更大到超过任何给定数用了自然数的离散性。不同没有指定方向。

### 1019

概念与条件　[`readByRatio`](../../PhilosophyLean/HegelLogicSystem.lean#L5595)

分母为正时，分子分母同乘正整数不改判读，恰好当交叉积相等的两对总同判读。

~~~text
∀(Q : 𝒰) (read : ℕ → ℕ → Q) . (∀(a, b, k : ℕ) . 0 < b ⟶ 0 < k ⟶ read(a · k, b · k) = read(a, b)) ↔ (∀(a, b, c, d : ℕ) . 0 < b ⟶ 0 < d ⟶ a · d = c · b ⟶ read(a, b) = read(c, d))
~~~

**范围**　允许不同的比也有同一读数。若要恢复比本身，还得有反向的区分条件。

## 量变越过质的界限后出现新的度量

[§§107–111，GW 20，141–142 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-107>)

> Das Maß ist das qualitative Quantum

度量把质同一定量联结起来。量的变动可在一定范围内与质无关，越界却使原来的质消失，出现新的度量。下例另查由已知的量认回质和由质认回量的条件。

### 1020

推论　[`firstLoss`](../../PhilosophyLean/HegelLogicSystem.lean#L5610)

若有限段末的质异于起点，就有最后一个仍接在最初同质段上的位置，紧随一项首次异质。

~~~text
∀(Q : 𝒰) (quality : ℕ → Q) (i, k : ℕ) . quality(i + k) ≠ quality(i) ⟶ (∃(j : ℕ) . j < k ∧ (∀(h : ℕ) . h ≤ j ⟶ quality(i + h) = quality(i)) ∧ quality((i + j) + 1) ≠ quality(i))
~~~

**范围**　有限自然数段内可取首次改变。后面还可恢复或再改，连续参数未必有紧随一项。

### 1021

例证　[`twoMeasures`](../../PhilosophyLean/HegelLogicSystem.lean#L751)

任给起点，起点和下一数同属第一段，再走一步出段并落入第二段。

~~~text
∀(n : ℕ) . Band(n, n + 2, n) ∧ Band(n, n + 2, n + 1) ∧ Knot(Band(n, n + 2), n + 1) ∧ Band(n + 2, n + 4, n + 2)
~~~

**范围**　各段宽二、含左不含右。这给了一个度量接替的例子，段宽没有由质本身推算。

### 1022

推论　[`everyExcess`](../../PhilosophyLean/HegelLogicSystem.lean#L5643)

给定至少一种质，每个量均有质覆盖，恰好当越出任何一质的量总由另一质覆盖。仅有一种质覆盖零与一，仍可让二无所归。

~~~text
∀(Q : 𝒰) (covers : Q → ℕ → Prop) (start : Q) . ((∀(n : ℕ) . ∃(a : Q) . covers(a, n)) ↔ (∀(a : Q) (n : ℕ) . ¬covers(a, n) ⟶ (∃(b : Q) . b ≠ a ∧ covers(b, n)))) ∧ (∃(m : 𝟙 → ℕ → Prop) . m(⋆, 0) ∧ m(⋆, 1) ∧ ¬(∃(b : 𝟙) . m(b, 2)))
~~~

**范围**　越界后必有接替需要全域覆盖之类的条件。越出某质不自动产生别的质。

### 1023

概念与条件　[`throughQuantity`](../../PhilosophyLean/HegelLogicSystem.lean#L5663)

两质共用某量恰好当二者同一，这等价于每质都有量可取并且同一量至多归于一质。

~~~text
∀(Q : 𝒰) (covers : Q → ℕ → Prop) . (∀(a, b : Q) . (∃(n : ℕ) . covers(a, n) ∧ covers(b, n)) ↔ a = b) ↔ (∀(a : Q) . ∃(n : ℕ) . covers(a, n)) ∧ (∀(a, b : Q) (n : ℕ) . covers(a, n) ⟶ covers(b, n) ⟶ a = b)
~~~

**范围**　尚可有无质覆盖的量，也允许一质对应许多量。

### 1024

反例　[`unequalReturns`](../../PhilosophyLean/HegelLogicSystem.lean#L5684)

可以所有量都有所属，且经某一量相联的质恰为同一质，反过来经一质相联的量却未必同一。

~~~text
∃(covers : 𝔹 → ℕ → Prop) . (∀(n : ℕ) . ∃(q : 𝔹) . covers(q, n)) ∧ (∀(a, b : 𝔹) . (∃(n : ℕ) . covers(a, n) ∧ covers(b, n)) ↔ a = b) ∧ ¬(∀(i, j : ℕ) . (∃(q : 𝔹) . covers(q, i) ∧ covers(q, j)) ⟶ i = j)
~~~

**范围**　由量得到唯一质不保证从质找回特定量。这里的返回是重认同一项的检验。

## 本质中返回自身的规定

[本质论 §§112–118，GW 20，143–149 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-112>)

> die Bestimmungen sind im Wesen nur relative

从存在到本质，规定在与他者的关系中才有其所是。这里试以同哪些项不相容来作一次反思，再回到原侧。此后关于同一、差异的比较，另须确定允许哪些考察方面。

### 1025

推论　[`residual`](../../PhilosophyLean/HegelLogicSystem.lean#L7609)

若原范围有实例，取同其全体不相容者再取同后者全体不相容者，所得仍非空。重复这一整套操作不再改变范围。

~~~text
∀(X, Y : 𝒰) (r : X → Y → Prop) (p : X → Prop) (a : X) . p(a) ⟶ back(r, p) ≠ (λ(x : X) . ⊥) ∧ (∀(x : X) . back(r, back(r, p), x) ↔ back(r, p, x))
~~~

**范围**　两回所用同一关系，方向相反。结果可比原范围大，未证明恰好恢复原样。

### 1026

概念与条件　[`comparing`](../../PhilosophyLean/HegelLogicSystem.lean#L7617)

比较表相同必为同一对象，恰好当任意两个不同对象总可找到一个比较方面让两者不相当。

~~~text
∀(X, Y : 𝒰) (p : Y → X → Prop) . (∀(a, b : X) . (∀(y : Y) . p(y, a) ↔ p(y, b)) ⟶ a = b) ↔ (∀(a, b : X) . a ≠ b ⟶ (∃(y : Y) . ¬(p(y, a) ↔ p(y, b))))
~~~

**范围**　是否已给足比较方面仍然开放。把每一对象都区分开比比较某种相似性要求更高。

## 向东与向西的六个里程单位

[§§119–120，GW 20，149–152 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-119>)

> 6 Meilen Richtung nach Westen

同样长的路向东或向西，方向相反。下例先只记长度，再把两个相反规定互为条件试写成在同一项上互相推出，检验这两种写法分别漏掉了什么。

### 1027

例证　[`sixMiles`](../../PhilosophyLean/HegelLogicSystem.lean#L7634)

改换方向就换了有向路段，再换一次复原，长度一直不变。仅给长度无法对一切路段指明方向。

~~~text
∀(x : ℕ × 𝔹) . reverse(x) ≠ x ∧ reverse(reverse(x)) = x ∧ π₁(reverse(x)) = π₁(x) ∧ ¬(∃(assign : ℕ → 𝔹) . ∀(y : ℕ × 𝔹) . assign(π₁(y)) = π₂(y))
~~~

**范围**　六是证明中一对反例的长度。这里的里沿用原文计程单位 Meile，没有作现代单位换算。

### 1028

推论　[`clashOfReadings`](../../PhilosophyLean/HegelLogicSystem.lean#L758)

若两种规定在同一项上各要求另一种且不能同有，则没有项能有其中任何一种。

~~~text
∀(X : 𝒰) (p, q : X → Prop) . Requires(p, q) ⟶ Requires(q, p) ⟶ Excludes(p, q) ⟶ ¬(∃(x : X) . p(x) ∨ q(x))
~~~

**范围**　揭出同点蕴涵读法的困难。互相参照的两极可以分处不同位置，须另写关系式。

## 理由经意志接纳才起动机的作用

[§§121–124，尤 §122 说明，GW 20，152–154 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-122>)

> durch die Aufnahme in einen Willen

某项规定作为被承认的肯定方面，就能被提出作好理由。黑格尔接着问怎样才有作用，举出意志接纳动机的情形。

### 1029

推论　[`groundsAndWill`](../../PhilosophyLean/HegelLogicSystem.lean#L7647)

若有一个好理由，就有两套只采纳好理由的办法，一套采纳它，一套不采纳它。

~~~text
∀(X : 𝒰) (good : X → Prop) (x : X) . good(x) ⟶ (∃(take, leave : X → Prop) . (∀(y : X) . take(y) ⟶ good(y)) ∧ (∀(y : X) . leave(y) ⟶ good(y)) ∧ take(x) ∧ ¬leave(x))
~~~

**范围**　第二套可以全都不收。例子没有建模接纳的过程，更没推出一经接纳就有效果。

## 物、属性和现象的存立

[§§125–132，GW 20，154–158 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-130>)

> Das Ding als diese Totalität

一个物怎样是多属性的统一。若把物与性质分列，只给每边都存在的清单，还看不出归属。到现象一节，存在者的存立又同其被扬弃相联。

### 1030

反例　[`carriers`](../../PhilosophyLean/HegelLogicSystem.lean#L7654)

可以两种归属方式都让每项性质有承担者、每一物有性质，而每一对物与性质在两套归属中的答案全相反。

~~~text
∃(r, s : 𝔹 → 𝔹 → Prop) . (∀(p : 𝔹) . (∃(x : 𝔹) . r(x, p)) ∧ (∃(x : 𝔹) . s(x, p))) ∧ (∀(x : 𝔹) . (∃(p : 𝔹) . r(x, p)) ∧ (∃(p : 𝔹) . s(x, p))) ∧ (∀(x, p : 𝔹) . r(x, p) ↔ ¬s(x, p))
~~~

**范围**　清单保留两边项目，舍去配对。后果是不能固定属性分配，未演示物的内在矛盾。

### 1031

例证　[`noLast`](../../PhilosophyLean/HegelLogicSystem.lean#L7666)

从任一带方向的值起，反复改向，相邻两步状态不同，隔两步状态相等。

~~~text
∀(x : ℕ × 𝔹) (n : ℕ) . iterateOther(reverse, x, n + 1) ≠ iterateOther(reverse, x, n) ∧ iterateOther(reverse, x, n + 2) = iterateOther(reverse, x, n)
~~~

**范围**　用持续更替说明没有稳定末项。两步循环不等于产生新的存在物或无穷多种形式。

## 内容、形式和作为部分的东西

[§§133–135，GW 20，158–159 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-133>)

> Das Außereinander der Welt der Erscheinung

形式可被当作同内容无关的外在样式，又是内容自身的组织。能否仅从给定内容判断，须查形式改变时判断怎样变化。全体和部分则是一种具体的关系。

### 1032

概念与条件　[`doubleForm`](../../PhilosophyLean/HegelLogicSystem.lean#L7674)

给定至少一种样式，某项评定能只凭内容取得，恰好当固定内容、任换样式都不改评定。

~~~text
∀(X, Y, Z : 𝒰) (style : Y) (v : X × Y → Z) . (∃(read : X → Z) . ∀(x : X) (y : Y) . v(⟨x, y⟩) = read(x)) ↔ (∀(x : X) (y, z : Y) . v(⟨x, y⟩) = v(⟨x, z⟩))
~~~

**范围**　须先能把各个样式与每一内容配起来。形式若构成内容，能否如此自由换配就有问题。

### 1033

推论　[`partNeedsWhole`](../../PhilosophyLean/HegelLogicSystem.lean#L766)

若每个部分都属于某个整体，则不属于任何整体的一项不能算作部分。

~~~text
∀(A, X : 𝒰) (part : X → Prop) (whole : A → Prop) (inWhole : X → A → Prop) . (∀(x : X) . part(x) ⟶ (∃(a : A) . whole(a) ∧ inWhole(x, a))) ⟶ (∀(x : X) . (∀(a : A) . whole(a) ⟶ ¬inWhole(x, a)) ⟶ ¬part(x))
~~~

**范围**　说的是作为部分的资格，没有说这项东西脱离原整体后必然消灭。

## 内外的同一和现实性

[§§136–148，GW 20，160–169 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-138>)

> Das Innere ist der Grund

从力和表现转入内外关系，双方有同一内容。在现实性一节，可能性怎样经由条件、事情和活动得到实现，须把条件与实际进行的活动分开考察。

### 1034

推论　[`outsideDeterminesInside`](../../PhilosophyLean/HegelLogicSystem.lean#L774)

若每项的内外内容都相同，则外在内容相同的两项其内部内容也相同。

~~~text
∀(X, I : 𝒰) (inside, outside : X → I → Prop) . (∀(x : X) . SameContent(inside(x), outside(x))) ⟶ (∀(x, y : X) . SameContent(outside(x), outside(y)) ⟶ SameContent(inside(x), inside(y)))
~~~

**范围**　内外逐项同内容已是强条件。只观察了外部的几个迹象未必满足前提。

### 1035

推论　[`conditionsAndActivity`](../../PhilosophyLean/HegelLogicSystem.lean#L781)

若能否活动恰取决于所需项目是否全具，可以活动就有行动可做且这类行动都带来结果，则在具足处只改无关事项仍有一次行动达到结果。

~~~text
∀(X, I : 𝒰) (n : I → Prop) (p : X → I → Prop) (available, result : X → Prop) (act : X → X → Prop) . ConditionLaw(n, p, available) ⟶ Enabled(act, available) ⟶ Carries(act, available, result) ⟶ (∀(x, y : X) . Complete(n, p, x) ⟶ SameRelevant(n, p, x, y) ⟶ (∃(z : X) . act(y, z) ∧ result(z)))
~~~

**范围**　后一处与前一处只须在所需各项上一致。这里证明存在一条实现途径，活动何以发动依赖已给的可行条件。

## 原因又成了受作用者

[§§150–159，GW 20，170–176 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-156>)

> das eigene Setzen der Ursache

从实体与偶性，经因果到交互作用，起因的一方又成了受作用者。下例只记录成对出现的两项，检验从中复原作用方向的条件。

### 1036

推论　[`agentAlsoPatient`](../../PhilosophyLean/HegelLogicSystem.lean#L792)

若关系 r 对称，每个同某项有 r 关系的 x 都有某项与 x 有 r 关系，也可从 x 经一中项沿 r 两步回到 x。所涉项可重合。

~~~text
∀(X : 𝒰) (r : X → X → Prop) . (∀(x, y : X) . r(x, y) ⟶ r(y, x)) ⟶ (∀(x : X) . (∃(y : X) . r(x, y)) ⟶ (∃(y : X) . r(y, x)) ∧ Through(r, r, x, x))
~~~

**范围**　中项可以就是自身，所给对称性也强于仅说有反馈。一般因果未必成立。

### 1037

概念与条件　[`reciprocity`](../../PhilosophyLean/HegelLogicSystem.lean#L6402)

若换角两次还原，则一项性质可由起项和换角项构成的无序范围判定，恰好当凡有该性质换角后仍有。

~~~text
∀(X : 𝒰) (r : X → X) . (∀(x : X) . r(r(x)) = x) ⟶ (∀(p : X → Prop) . Determined(orbit(r), p) ↔ (∀(x : X) . p(x) ⟶ p(r(x))))
~~~

**范围**　一个方向的保持已因二次还原而足够。只检验换角，未由此证明必然性的真理就是自由。

## 种属、判断和中项

[概念论 §§160–191，尤 §§166、180–183、187–191，GW 20，177–200 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-180>)

> Subjekt und Prädikat

从概念的普遍、特殊、个别，到判断里主谓分立，进到中项说明主谓何以相联。这里只在已区分种类的例子及首尾可重合的关系上考查，哪些根据足以支持结论。

### 1038

推论　[`judgmentByKind`](../../PhilosophyLean/HegelLogicSystem.lean#L801)

若诸种划分一属，且属内个体落不到指定种以外的任何种，就落在指定种中。

~~~text
∀(X, S : 𝒰) (g : X → Prop) (k : S → X → Prop) . Division(g, k) ⟶ (∀(s : S) (x : X) . g(x) ⟶ (∀(t : S) . t ≠ s ⟶ ¬k(t, x)) ⟶ (∀(inst : DecidableEq(S)) . k(s, x)))
~~~

**范围**　须有穷尽性。Lean 给了种名可判等的接口，不要求种的总数有限。

### 1039

推论　[`rotateMiddle`](../../PhilosophyLean/HegelLogicSystem.lean#L812)

若甲至乙至丙再返甲能逐项还原，且每个乙有甲来项，则改从乙出发同样还原。

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . Returns(f, g, h) ⟶ Onto(f) ⟶ Returns(g, h, f)
~~~

**范围**　三个位置按函数相接。轮换能否成立取决于乙是否全部受中介，三段论的项未必都作函数。

### 1040

推论　[`unmediatedTerm`](../../PhilosophyLean/HegelLogicSystem.lean#L819)

若有一个乙项从无甲项到达，乙出发经丙、甲再回乙便不能逐项复原。

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) (b : B) . (∀(a : A) . f(a) ≠ b) ⟶ ¬Returns(g, h, f)
~~~

**范围**　这项在最后一程的像之外，前两程怎样选也无用。

### 1041

概念与条件　[`evidenceByKind`](../../PhilosophyLean/HegelLogicSystem.lean#L824)

在一属已经按种划分时，只凭见过的属内个体就能对一切性质作全称推广，恰好当每个种的所有实例都见过。

~~~text
∀(X, S : 𝒰) (g : X → Prop) (k : S → X → Prop) . Division(g, k) ⟶ (∀(seen : X → Prop) . (∀(p : X → Prop) . (∀(x : X) . g(x) ⟶ seen(x) ⟶ p(x)) ⟶ Requires(g, p)) ↔ (∀(s : S) . Requires(k(s), seen)))
~~~

**范围**　每种见一个远远不够。若另有限定只问种内恒同的性质，就要换量词范围。

### 1042

概念与条件　[`mediatingQuality`](../../PhilosophyLean/HegelLogicSystem.lean#L1795)

能选定一类特征使合格者恰为具有其中某一项者，恰好当每个合格者都有一特征，其所有持有者也合格。

~~~text
∀(X, Y : 𝒰) (has : X → Y → Prop) (fits : X → Prop) . (∃(good : Y → Prop) . ∀(x : X) . fits(x) ↔ (∃(y : Y) . has(x, y) ∧ good(y))) ↔ (∀(x : X) . fits(x) ⟶ (∃(y : Y) . has(x, y) ∧ (∀(z : X) . has(z, y) ⟶ fits(z))))
~~~

**范围**　各人可以凭不同特征。特征具有足够的区分力，还未解释这种特征何以构成事物自身的根据。

## 安瑟尔谟论证中作为预设的思维与存在的统一

[§193 说明，GW 20，202–204 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-193>)

> Der Mangel aber in der Argumentation Anselms

黑格尔谈概念的实现时回到本体论证明，指出论证把所需的统一当作预设。下例把设想中的最大者若不实在便可被超过列作前提，追踪它在推理中的作用。

### 1043

推论　[`anselm`](../../PhilosophyLean/HegelLogicSystem.lean#L6439)

若没有一项大过所给项，而它若不实在便会有一项大过它，就不能说它不实在。

~~~text
∀(X : 𝒰) (greater : X → X → Prop) (real : X → Prop) (x : X) . (∀(y : X) . ¬greater(y, x)) ⟶ (¬real(x) ⟶ (∃(y : X) . greater(y, x))) ⟶ ¬(¬real(x))
~~~

**范围**　结论为双重否定。没有构造最大者，也没有从比较关系本身推出实在性的前提。

## 中心、化学过程和手段

[§§195–212，尤 §§198、200、203、206、211，GW 20，205–216 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-206>)

> Die teleologische Beziehung ist der Schluß

机械关系里的中心如何中介各项，化学过程里的差异如何消失又再现，目的怎样通过手段与外在对象相联。三处的中介各自需要不同的起点与条件。

### 1044

推论　[`commonCenter`](../../PhilosophyLean/HegelLogicSystem.lean#L831)

若每项都通到同一中心且关系对称，则任两项间总有一路经过中项、走两步相通。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (c : X) . (∀(x : X) . r(x, c)) ⟶ (∀(x, y : X) . r(x, y) ⟶ r(y, x)) ⟶ (∀(x, y : X) . Through(r, r, x, y))
~~~

**范围**　用中心作中项。前提连中心到中心也要求了，不能无条件用于只连接外缘的关系。

### 1045

推论　[`chemicalAlternation`](../../PhilosophyLean/HegelLogicSystem.lean#L836)

若结合把有张力的项带到无张力，分解又带回有张力的项，则结合不总保持张力，分解也不总保持无张力。

~~~text
∀(X : 𝒰) (join, split : X → X → Prop) (tense : X → Prop) (x, y, z : X) . join(x, y) ⟶ split(y, z) ⟶ tense(x) ⟶ ¬tense(y) ⟶ tense(z) ⟶ ¬Carries(join, tense, tense) ∧ ¬Carries(split, λ(w : X) . ¬tense(w), λ(w : X) . ¬tense(w))
~~~

**范围**　一条给定过程足以反驳两个保持命题。两端可以是不同物，没有普遍往复的结论。

### 1046

推论　[`productBecomesMeans`](../../PhilosophyLean/HegelLogicSystem.lean#L843)

若首段选取和使用手段足以得到中间结果，又可由此开始次段选取和使用手段以达目的，则每个合适起点都有这样相接的达成路径。

~~~text
∀(X : 𝒰) (r, s, t, u : X → X → Prop) (p, m, q, n, goal : X → Prop) . Means(r, s, p, m, q) ⟶ Means(t, u, q, n, goal) ⟶ (∀(x : X) . p(x) ⟶ (∃(y : X) . Through(Through(r, s), Through(t, u), x, y) ∧ goal(y)))
~~~

**范围**　能选到、选来的适用、能使用、起作用后达到要求均逐段给定。前段产品在公式中充当次段起点。

## 生命、认识、善和方法

[§§213–244，尤 §§216–223、235、238–244，GW 20，217–231 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-235>)

> die Einheit der theoretischen und praktischen Idee

生命在其器官和过程中维持自身，理论活动和实践活动又各依其方式涉及对象。最后对方法的说明要问进展与开端如何相属。以下分别检验再生产、已知和实有的对应、以及记录留下的区别。

### 1047

推论　[`lifeCycle`](../../PhilosophyLean/HegelLogicSystem.lean#L851)

若活物有可用的器官而器官活动能维持生命，则从任一活的状态都可重复两轮，仍以活的状态告终。

~~~text
∀(X : 𝒰) (r, s : X → X → Prop) (life, organ : X → Prop) . Means(r, s, life, organ, life) ⟶ (∀(x : X) . life(x) ⟶ (∃(y : X) . Through(Through(r, s), Through(r, s), x, y) ∧ life(y)))
~~~

**范围**　将生命过程写成两次手段关系。能继续活着不保证个体同一，也未区分生殖、营养与死亡。

### 1048

推论　[`thoughtAndAct`](../../PhilosophyLean/HegelLogicSystem.lean#L857)

若所知和实际逐项相符，则任给目的要求，从所知看已经齐备恰好当实际齐备。

~~~text
∀(X, I : 𝒰) (known, actual : X → I → Prop) . Accurate(known, actual) ⟶ (∀(endSpec : I → Prop) (x : X) . Complete(endSpec, known, x) ↔ Complete(endSpec, actual, x))
~~~

**范围**　前提先给认识的准确性。合目的性判断没包含主动把对象改成所要求的样子。

### 1049

概念与条件　[`allMarks`](../../PhilosophyLean/HegelLogicSystem.lean#L6445)

所有性质都能由某记号判断，恰好当同记号的对象必为同一对象。

~~~text
∀(X, Y : 𝒰) (m : X → Y) . (∀(p : X → Prop) . Determined(m, p)) ↔ (∀(x, y : X) . m(x) = m(y) ⟶ x = y)
~~~

**范围**　以任意外延性质检验记号是否丢失区别。这种可辨认性不负责说明内容自身推进的方法。

## 从逻辑到自然再到精神

[§§236、244，对读 §§247–250、376、381、575–577](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-244>)

> die anschauende Idee Natur

末节从理念说到直观和自然。若要把三个部门的相继写成可往复的联系，须查明究竟从哪一端回到了自己。终篇的多个推论还会改变中介项。

### 1050

推论　[`throughSpiritTest`](../../PhilosophyLean/HegelLogicSystem.lean#L1812)

按逻辑、自然、精神次序相接。若由精神出发绕行都能原样复归，则某种自然规定从自然出发绕行后保持，恰好当它能只凭转入精神所得来判断。

~~~text
∀(V, A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . Returns(h, f, g) ⟶ (∀(q : B → V) . Preserves(g, h, f, q) ↔ Expressible(g, q))
~~~

**范围**　这里先要求精神端复原。自然端只检验所选规定，不曾保证个别自然事物能回收。

## 自然各阶的相继

[第二部，自然哲学导论 §§245–252，尤 §249，GW 20，238–239 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-249>)

> ein System von Stufen

黑格尔说后一阶由前一阶而出，随即说明应到理念中理解这一进展。自然中的实际生成尤其是个体的形变，另有其条件。

### 1051

例证　[`logicalOrderWithoutProduction`](../../PhilosophyLean/HegelLogicSystem.lean#L872)

可有零先于一、一先于二并由一居间，零却没有生成一。

~~~text
∃(order, birth : ℕ → ℕ → Prop) . order(0, 1) ∧ order(1, 2) ∧ Through(order, order, 0, 2) ∧ ¬birth(0, 1)
~~~

**范围**　序关系取小于，生成关系在此取相等。这个特意简化的例子只拆开两套关系，不给自然史下结论。

## 运动、落体和天体周期

[力学 §§254–271，尤 §§261、265、267、270](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-267>)

> Der Fall ist die relativ-freie Bewegung

地点作为时空的统一在运动中变换。由受外力的运动，进到显示物体自身重性的落体，再到天体运动，各有衡量的方式。下列计算保留原书用到的比例，取统一计量单位下的自然数。

### 1052

推论　[`changingPlace`](../../PhilosophyLean/HegelLogicSystem.lean#L881)

同一位置函数在两时点若取不同值，就有两个不同的时点位置不同，也没有一处是它始终所在。

~~~text
∀(A, B : 𝒰) (atTime : A → B) (t, u : A) . atTime(t) ≠ atTime(u) ⟶ Moves(atTime) ∧ ¬(∃(p : B) . ∀(v : A) . atTime(v) = p)
~~~

**范围**　时点无序也足够。没有定义速度或路径的连续性。

### 1053

例证　[`sharedMotion`](../../PhilosophyLean/HegelLogicSystem.lean#L888)

同速时分别以质量乘速率再相加，等于先合质量再乘该速率。

~~~text
∀(a, b, v : ℕ) . a · v + b · v = (a + b) · v
~~~

**范围**　只有标量分配律。没有方向差、碰撞之后共速的推导或运动量守恒定律。

### 1054

推论　[`fallScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L894)

若路程恒为给定常数乘时间平方，时间乘任一自然数，路程便乘该数的平方。

~~~text
∀(d : ℕ → ℕ) (c : ℕ) . FallLaw(d, c) ⟶ (∀(t, k : ℕ) . d(t · k) = d(t) · (k · k))
~~~

**范围**　从比例律推比例变化。没有从重性推导平方律或测定常数。

### 1055

推论　[`orbitScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L901)

若距离的立方等于周期平方乘固定系数，则距离乘某数平方、周期乘其立方以后仍满足同一等式。

~~~text
∀(d, t, c, k : ℕ) . (d · d) · d = c · (t · t) ⟶ ((d · (k · k)) · (d · (k · k))) · (d · (k · k)) = c · ((t · ((k · k) · k)) · (t · ((k · k) · k)))
~~~

**范围**　方程两边同乘六次方。允许零，故按等式读。没有为一颗实际行星算出轨道。

**相关校读证明**　[Enz.Orbit.periodLaw](../companion/Enz.md#s18) · [Enz.Orbit.conics](../companion/Enz.md#s20) · [Enz.Orbit.speed](../companion/Enz.md#s21) · [Enz.Orbit.vertex](../companion/Enz.md#s22) · [Enz.Orbit.threeSpeeds](../companion/Enz.md#s23)

## 经验物理学提供的材料

[§§246、250，参 §§271–276，GW 20，236、240–241、275–278 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-246>)

> Was Physik genannt wird

自然哲学取用物理学提供的材料。自然现象的特殊规定中又有偶然性。下例让同一经验特征适用于两个事例，检验由此辨认个别者的限度。

### 1056

推论　[`empiricalMatch`](../../PhilosophyLean/HegelLogicSystem.lean#L6460)

若不同两项同记号，则不能凭记号单认第一项。任何由此记号可判又对第一项成立的性质都另有实例。

~~~text
∀(X, Y : 𝒰) (m : X → Y) (a, b : X) . m(a) = m(b) ⟶ a ≠ b ⟶ ¬Determined(m, λ(q : X) . q = a) ∧ (∀(p : X → Prop) . Determined(m, p) ⟶ p(a) ⟶ (∃(q : X) . p(q) ∧ q ≠ a))
~~~

**范围**　第二项就是另一个实例。命题没有说明光和物理元素如何个别化，原索引较宽。

## 物体的比重、凝聚和热

[§§290–305，尤 §§293、294、302–305，GW 20，约 293–303 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-293>)

> ein Verhältnis des Gewichts

比重给出物体特有的重量体积关系。至声音一节，黑格尔把部分间的伸展与复归同发热相联系，举敲击、摩擦等情形。下例单独记录这种交替，检验另一个量的累积能否从中读出。

### 1057

推论　[`densityScaling`](../../PhilosophyLean/HegelLogicSystem.lean#L916)

体积为正时，重量和体积同乘一个正数，两个样本的比重相等。

~~~text
∀(w, v, k : ℕ) . 0 < v ⟶ 0 < k ⟶ EqualDensity(w, v, w · k, v · k)
~~~

**范围**　采用正体积及交叉积定义，重量允许零。结论不涉及物质内部空隙的假说。

### 1058

推论　[`expansionAltersDensity`](../../PhilosophyLean/HegelLogicSystem.lean#L922)

若同一个正重量对应的体积增加，则不满足前后比重相等的条件。

~~~text
∀(w, v, z : ℕ) . 0 < w ⟶ v < z ⟶ ¬EqualDensity(w, v, w, z)
~~~

**范围**　原体积为零时相等条件按定义失败。用于实际膨胀要有正初始体积，才可进一步说比重降低。

**相关校读证明**　[Enz.lowerAfterExpansion](../companion/Enz.md#s10)

### 1059

反例　[`pulseAlone`](../../PhilosophyLean/HegelLogicSystem.lean#L6520)

两种系统的往复变化每步相同，两步又回到原相位。一个系统第二读数仍为零，另一个已非零。

~~~text
(∀(n : ℕ) . π₁(pulsing(0, n)) = π₁(pulsing(1, n))) ∧ π₁(pulsing(0, 2)) = π₁(pulsing(0, 0)) ∧ π₂(pulsing(0, 2)) = 0 ∧ π₂(pulsing(1, 2)) ≠ 0
~~~

**范围**　另一个读数按所设增量累加，并未从振动算出温升。例子指明要有联系两种变化的条件。

## 化学过程的结束、再起与生命的自我维持

[§§326–342，尤 §§335–337、342](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-335>)

> Der chemische Prozeß

化学过程既取消个体物体也生产它，过程完成后怎样重新开始仍是问题。转到地质机体和有生命者时，须检查某物作生命活动的地基与它自身能维持活动有何关联。

### 1060

推论　[`physicalChemistry`](../../PhilosophyLean/HegelLogicSystem.lean#L931)

若结合使张力消失、分解后张力再现，则首尾有一条结合再分解的路，且结合并不总保持张力。

~~~text
∀(X : 𝒰) (join, split : X → X → Prop) (tense : X → Prop) (x, y, z : X) . join(x, y) ⟶ split(y, z) ⟶ tense(x) ⟶ ¬tense(y) ⟶ tense(z) ⟶ Through(join, split, x, z) ∧ ¬Carries(join, tense, tense)
~~~

**范围**　前半只用两步相接，后半用头两项的状态。末端张力重现尚未用来推得自我维持。

### 1061

推论　[`groundIsNotLiving`](../../PhilosophyLean/HegelLogicSystem.lean#L938)

若活物都能通过器官活动维持生命，则从某处全无这种两步路可走时，该处无生命。

~~~text
∀(X : 𝒰) (life, organ : X → Prop) (r, s : X → X → Prop) . Means(r, s, life, organ, life) ⟶ (∀(x : X) . (∀(y : X) . ¬Through(r, s, x, y)) ⟶ ¬life(x))
~~~

**范围**　如何认出某一地质体没有这种通路未作证明。有生命者所需的地基也未必自己有生命。

## 芽、动物和类的过程

[有机物理学 §§343–376，尤 §§343–344、350、360–367、375–376](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-343>)

> die Knospe

植物分出枝和芽，其中部分又能作为整个植物。动物的器官则在个体中各司其职，还须同化外物。个体有限与类的延续可否并立，需要把每次都有活物和有某一个始终活着分开。

### 1062

推论　[`independentBud`](../../PhilosophyLean/HegelLogicSystem.lean#L946)

若某芽仍活着却未附着于原株，则活着不总要求这种附着。

~~~text
∀(X : 𝒰) (living, attached : X → Prop) (bud : X) . living(bud) ⟶ ¬attached(bud) ⟶ ¬Requires(living, attached)
~~~

**范围**　先给成活的见证。没有说凡芽脱离都活，也没有说明脱离怎样发生。

### 1063

推论　[`renewedActivity`](../../PhilosophyLean/HegelLogicSystem.lean#L951)

若机体能形成可供同化的状态并由同化保持机体，则从机体出发，任给有限轮数都能完成这么多轮，且仍能再开始形成过程。

~~~text
∀(X : 𝒰) (body, ready : X → Prop) (form, assimilate : X → X → Prop) . Means(form, assimilate, body, ready, body) ⟶ (∀(x : X) . body(x) ⟶ (∀(n : ℕ) . ∃(y : X) . Rounds(Through(form, assimilate), n, x, y) ∧ (∃(z : X) . form(y, z))))
~~~

**范围**　可再开始已含于机体的一般条件。任意有限轮不等于同一个动物永生。

### 1064

例证　[`successionWithoutImmortality`](../../PhilosophyLean/HegelLogicSystem.lean#L960)

可使每一时刻都有活物，每一个体也都有一时活着而下一时不活着，且没有个体始终活着。

~~~text
∃(lives : ℕ → ℕ → Prop) . (∀(t : ℕ) . ∃(x : ℕ) . lives(x, t)) ∧ (∀(x : ℕ) . ∃(t : ℕ) . lives(x, t) ∧ ¬lives(x, t + 1)) ∧ ¬(∃(x : ℕ) . ∀(t : ℕ) . lives(x, t))
~~~

**范围**　公式没要求死后永不再现。只检验时间覆盖，未要求任何亲子关系。

## 自然的终点和精神的开端

[§§367–376，对读第三部 §381，GW 20，374–375、381 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-376>)

> diese erreichte Identität

在个体与类的过程之后，黑格尔把自然称为精神“对我们而言”的前提。下例仅取世代相继的时间次序，检查无间断地延续所能给出的条件。

### 1065

例证　[`succession`](../../PhilosophyLean/HegelLogicSystem.lean#L6576)

可使每一个体都出现过又都终会永远不再出现，每一时刻都有人在，却没有哪一个一直在。

~~~text
∃(here : ℕ → ℕ → Prop) . (∀(i : ℕ) . ∃(t : ℕ) . here(i, t)) ∧ (∀(i : ℕ) . ∃(t : ℕ) . ∀(u : ℕ) . t ≤ u ⟶ ¬here(i, u)) ∧ (∀(t : ℕ) . ∃(i : ℕ) . here(i, t)) ∧ ¬(∃(i : ℕ) . ∀(t : ℕ) . here(i, t))
~~~

**范围**　比只说下一刻不在多了永久离场。普遍者的自知未由这种量词结构给出。

## 习惯和身体的表情

[第三部，精神哲学，人类学 §§387–412，尤 §§410–411](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-410>)

> ist die Gewohnheit

习惯使一项内容为灵魂所有，活动时不必继续沉入那种感觉。身体经过陶冶而成为表达时，又要能显出精神方面的差别。

### 1066

推论　[`habitBeyondAttention`](../../PhilosophyLean/HegelLogicSystem.lean#L976)

有一项已拥有却未在注意，就能断定拥有与在注意的内容范围不同。

~~~text
∀(X : 𝒰) (has, attends : X → Prop) . Difference(has, attends) ⟶ ¬SameContent(has, attends)
~~~

**范围**　见证由假设给出。未把不注意的东西一概判作已经习得的习惯。

### 1067

推论　[`expressiveBody`](../../PhilosophyLean/HegelLogicSystem.lean#L982)

若有一种读法能由身体表现准确取得意义，则任何意义不同的两例身体表现必有不同。

~~~text
∀(A, B, C : 𝒰) (body : A → B) (meaning : A → C) (read : B → C) . (∀(a : A) . read(body(a)) = meaning(a)) ⟶ (∀(x, y : A) . meaning(x) ≠ meaning(y) ⟶ body(x) ≠ body(y))
~~~

**范围**　只说差别必须留下可见的根据。实际姿态可能依赖情境，准确读法有待说明。

## 意识由知觉走向知性

[§§413–423，尤 §§418、420、422–423](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-422>)

> Die nächste Wahrheit des Wahrnehmens

在知觉中，事物既是一又有许多普遍的属性。把对象看作现象时，知性寻找变化中的规律。为了说清哪些变化不相干，先约定一组必要而合起来充分的条件。

### 1068

推论　[`lawAmidChange`](../../PhilosophyLean/HegelLogicSystem.lean#L988)

若同一规律成立，一例有另一例没有的资料，而所需各项上二者一致，则现象在两例同现同不现，且确有一个不在所需之列的项目。

~~~text
∀(X, I : 𝒰) (q : I → Prop) (data : X → I → Prop) (p : X → Prop) . ConditionLaw(q, data, p) ⟶ (∀(x, y : X) . Difference(data(x), data(y)) ⟶ SameRelevant(q, data, x, y) ⟶ (p(x) ↔ p(y)) ∧ (∃(i : I) . ¬q(i)))
~~~

**范围**　以两表间的差项作不相关项的见证。不能凭一次共变就定出全部必要条件。

## 承认的斗争及持久的手段

[§§424–436，尤 §§431–436，GW 20，429–433 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-434>)

> ein dauerndes Mittel

承认的斗争以生命为赌注，达成承认却须对方仍然活着。保存和加工对象使需要的满足有了持久手段。到普遍自我意识，还须在另一自我中知道自己。

### 1069

推论　[`deathBlocksRecognition`](../../PhilosophyLean/HegelLogicSystem.lean#L1001)

若只有活着的才可作承认者，一方死了便不可能有双方的相互承认。

~~~text
∀(X : 𝒰) (alive : X → Prop) (r : X → X → Prop) . (∀(a, b : X) . r(a, b) ⟶ alive(a)) ⟶ (∀(x, y : X) . ¬alive(y) ⟶ ¬Mutual(r, x, y))
~~~

**范围**　针对当下能进行的行为。生前留下的表态和身后承认另待说明。

### 1070

推论　[`asymmetricRecognition`](../../PhilosophyLean/HegelLogicSystem.lean#L1006)

若甲承认乙，则无反向承认时谈不上二者互认。有反向承认时各方都能经对方两步联系回自身。

~~~text
∀(X : 𝒰) (r : X → X → Prop) (x, y : X) . r(x, y) ⟶ (¬r(y, x) ⟶ ¬Mutual(r, y, x)) ∧ (r(y, x) ⟶ Through(r, r, x, x) ∧ Through(r, r, y, y))
~~~

**范围**　没有要求甲乙是两个不同的人，双向关系也未规定法律地位平等。

### 1071

反例　[`serviceAndKnowledge`](../../PhilosophyLean/HegelLogicSystem.lean#L6627)

可让双方的手段起初都可用，任一方本次可用便足以使任一方下次可用，因而一直可用。每个情形都可及自身。当前甲乙互认，但还容许另一情形，乙承认甲而甲不承认乙。所以从当前看，不能确信甲承认乙。

~~~text
∃(available : 𝔹 → ℕ → Prop) (sees : 𝔹 → 𝔹 → Prop) (recog : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . available(i, 0)) ∧ (∀(i, j : 𝔹) (t : ℕ) . available(i, t) ⟶ available(j, t + 1)) ∧ (∀(i : 𝔹) (t : ℕ) . available(i, t)) ∧ (∀(w : 𝔹) . sees(w, w)) ∧ (∀(i, j : 𝔹) . i ≠ j ⟶ recog(true, i, j)) ∧ (recog(false, false, true) ∧ ¬recog(false, true, false)) ∧ ¬certain(sees, true, λ(w : 𝔹) . recog(w, true, false))
~~~

**范围**　“确信”量化所能设想的各情形。可用性与可设想关系独立给定，没有从劳动过程推导精神的转变。

## 智能把直观内化为形象，记忆保存名称

[心理学 §§445–465，尤 §§452、458、464](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-452>)

> in ihre Innerlichkeit

直观被移入智能自己的时空，表象未必还带着最初出现的场合。由形象到符号和名字，保留了哪类差别又有了不同条件。

### 1072

推论　[`noRecoveryOfOccasion`](../../PhilosophyLean/HegelLogicSystem.lean#L1018)

只保留内容而舍去场合时，只要有一项内容和两个不同场合，就不能总由形象复原那次的全体。

~~~text
∀(A, B : 𝒰) (a : A) (b, c : B) . b ≠ c ⟶ ¬(∃(restore : A → A × B) . ∀(x : A × B) . restore(imageOf(x)) = x)
~~~

**范围**　形象在定义上只取第一分量。人若另记住日期地点，已多给了资料。

### 1073

推论　[`stableName`](../../PhilosophyLean/HegelLogicSystem.lean#L1025)

若总能由名称准确回忆所指，则不同所指必有不同名称。

~~~text
∀(A, B : 𝒰) (name : A → B) (recall : B → A) . (∀(a : A) . recall(name(a)) = a) ⟶ (∀(x, y : A) . x ≠ y ⟶ name(x) ≠ name(y))
~~~

**范围**　在忽略语境的单值回忆下才需要全域无重名。未断言自然语言有此性质。

## 实践精神与自由意志

[§§468–484，尤 §§473、481、484](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-481>)

> Der wirkliche freie Wille

冲动、选择和幸福各给实践活动以规定。能在客观一面实现自由又在其中知道自己，比提出一个目的多了实行和认识的问题。

### 1074

推论　[`incompatibleDrives`](../../PhilosophyLean/HegelLogicSystem.lean#L1030)

若两种冲动的满足条件互斥，就没有一种给定情形同时满足它们。

~~~text
∀(X : 𝒰) (first, second : X → Prop) . Excludes(first, second) ⟶ ¬(∃(x : X) . first(x) ∧ second(x))
~~~

**范围**　相斥性已经给定。这没有排除两种冲动同时发生，亦未规定意志会优先何者。

### 1075

推论　[`willRecognizesPurpose`](../../PhilosophyLean/HegelLogicSystem.lean#L1036)

若有手段使实情满足目的且认识对实情逐项准确，则每个适合起点都有一条经手段而达、并可认出目的已满足的路。

~~~text
∀(X, I : 𝒰) (r, s : X → X → Prop) (start, tool : X → Prop) (known, actual : X → I → Prop) (purpose : I → Prop) . Means(r, s, start, tool, Complete(purpose, actual)) ⟶ Accurate(known, actual) ⟶ (∀(x : X) . start(x) ⟶ (∃(y : X) . Through(r, s, x, y) ∧ Complete(purpose, known, y)))
~~~

**范围**　准确性比只知目标所需的部分强。将目的内容取作什么、为何它表达意志自身的自由，公式留空。

## 同一人的权利和义务，他人相应的义务

[客观精神 §486 及说明，GW 20，479–481 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-486>)

> einem Rechte von meiner Seite

正文就自由意志的同一内容说权利与义务。说明承认在现象领域我的权利相应于别人的义务，马上又以财产追问我自身的义务。本条只取其中的人际相应。

### 1076

推论　[`reciprocalDuties`](../../PhilosophyLean/HegelLogicSystem.lean#L1050)

若甲对乙有权利恰好当乙对甲有相应义务，则两人彼此有权利也恰好当彼此有义务。

~~~text
∀(X : 𝒰) (right, duty : X → X → Prop) . (∀(a, b : X) . right(a, b) ↔ duty(b, a)) ⟶ (∀(x, y : X) . Mutual(right, x, y) ↔ Mutual(duty, x, y))
~~~

**范围**　关系倒置的双向条件已给。没有标明权利内容，更没有从他人义务推出我自己的义务。

**相关校读证明**　[Enz.whoIsBound](../companion/Enz.md#s11)

## 契约的约定与履行

[§§488–498，尤 §§491、493–495、498](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-493>)

> von dessen Realisierung, der Leistung

在契约中双方以物为中介，把意志的一致说定。若约定了的内容和给付品的价值有落差，须再问是否有人有意借权利的外观损害它。

### 1077

推论　[`bindingRequiresBoth`](../../PhilosophyLean/HegelLogicSystem.lean#L1069)

若承认者必须活着，约束成立就要求受让人活着、双方互认、让与人同意让出且受让人接受。

~~~text
∀(X : 𝒰) (a : Agreement(X)) (alive : X → Prop) . (∀(x, y : X) . recognizes(a, x, y) ⟶ alive(x)) ⟶ (∀(x, y : X) . Binding(a, x, y) ⟶ alive(y) ∧ Mutual(recognizes(a), y, x) ∧ cedes(a, x, y) ∧ accepts(a, y, x))
~~~

**范围**　模型还把双方说定列在成立条件内。结论只取出其中几项，未声称所列条件已足够。

### 1078

例证　[`bindingBeforeDelivery`](../../PhilosophyLean/HegelLogicSystem.lean#L1077)

可有双方互认、让与、接受并说定而尚未交付的契约。

~~~text
∃(a : Agreement(𝔹)) . Binding(a, false, true) ∧ ¬delivered(a, false, true)
~~~

**范围**　“先于”在此只由成立和未交付同时相容表示，没有时间或履行期限。

### 1079

推论　[`unequalPerformance`](../../PhilosophyLean/HegelLogicSystem.lean#L1085)

约定之物与参照物等值，实际给付又低于参照物，则约定与给付价值有别。

~~~text
∀(X : 𝒰) (value : X → ℕ) (promised, actual, reference : X) . value(promised) = value(reference) ⟶ value(actual) < value(reference) ⟶ value(promised) ≠ value(actual)
~~~

**范围**　价值按自然数衡量。差额没有表示故意，不能径称欺诈。

## 主体能认作自己所为的范围

[道德 §§503–512，尤 §§504、508，GW 20，490–494 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-504>)

> Insofern die Handlung unmittelbar das Dasein betrifft

行动进入外在存在，会遇到主体所不知的关联。预谋所及、较普遍的意图和善的具体规定应分层考察。义务若各自独立，又可能出现怎样的冲突。

### 1080

推论　[`deedBeyondPurpose`](../../PhilosophyLean/HegelLogicSystem.lean#L1096)

实际引起而不曾知道的内容若存在，就有某项实际内容不在既做出、又知道、又愿意三者的交集中。

~~~text
∀(I : 𝒰) (deed, known, willed : I → Prop) . Difference(deed, known) ⟶ Difference(deed, OwnAction(deed, known, willed))
~~~

**范围**　未说明何者应该预见，也没有就全部归责作判决。这里只刻画一个限于已知所愿的范围。

### 1081

反例　[`individuallyPossibleDuties`](../../PhilosophyLean/HegelLogicSystem.lean#L1102)

可以两项要求各有可满足的场合，合在一起却无一个场合可同时满足。

~~~text
∃(p, q : 𝔹 → Prop) . (∃(x : 𝔹) . p(x)) ∧ (∃(x : 𝔹) . q(x)) ∧ ¬(∃(x : 𝔹) . p(x) ∧ q(x))
~~~

**范围**　仅设两个互斥的满足范围。是否都属有效义务及冲突如何解决均未给定。

## 伦理生活中的分工和家庭

[§§513–523，尤 §§515、518–522，GW 20，494–499 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-515>)

> die Wirklichkeit und Tätigkeit jedes

伦理实体在个人活动中有其现实性。如何由不同成员承担不同职分，家庭又如何通过教育让子女成为独立者。教育的命题不以 §519 分派两性角色的历史主张为前提。

### 1082

反例　[`differentDuties`](../../PhilosophyLean/HegelLogicSystem.lean#L6748)

一套分配可使人人有职而仍有职无人。另一套可使每职有人却无人兼任全部。

~~~text
∃(p, q : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(j : 𝔹) . p(i, j)) ∧ ¬(∀(j : 𝔹) . ∃(i : 𝔹) . p(i, j)) ∧ (∀(j : 𝔹) . ∃(i : 𝔹) . q(i, j)) ∧ ¬(∃(i : 𝔹) . ∀(j : 𝔹) . q(i, j))
~~~

**范围**　两套分开构造。职责和承担者各只有两项，没有推出具体职分应由哪类人承担。

### 1083

推论　[`educatedChild`](../../PhilosophyLean/HegelLogicSystem.lean#L1112)

假定所论每个家庭都有孩子。另对全部亲子配对一概要求，孩子都能经教育取得某个独立结果。于是所论每个家庭都可经孩子和教育达到某个独立结果。

~~~text
∀(A, B, C : 𝒰) (families : A → Prop) (child : A → B → Prop) (education : B → C → Prop) (independent : C → Prop) . (∀(a : A) . families(a) ⟶ (∃(b : B) . child(a, b))) ⟶ (∀(a : A) (b : B) . child(a, b) ⟶ (∃(c : C) . education(b, c) ∧ independent(c))) ⟶ (∀(a : A) . families(a) ⟶ (∃(c : C) . Through(child, education, a, c) ∧ independent(c)))
~~~

**范围**　家庭必有子女和教育可达独立是额外限定。结论是存在这样一项结果，未说明成长何时改变家庭关系。

## 需要、司法与共同福利

[市民社会 §§523–534，尤 §§524、527、531–533](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-533>)

> Die Rechtspflege

身处需要体系，个人所用来自许多人的劳动。成文法在法院的实行又涉及证据和裁决。§533 转问那些司法留给偶然性的特殊利益怎样得到照料。

### 1084

推论　[`dependentLabor`](../../PhilosophyLean/HegelLogicSystem.lean#L1125)

若所需每项都有人生产，有所需之物自己不生产者就不能自给，且有别人生产他正缺的某项。

~~~text
∀(X, I : 𝒰) (need : I → Prop) (makes : X → I → Prop) . (∀(i : I) . need(i) ⟶ (∃(y : X) . makes(y, i))) ⟶ (∀(x : X) . Difference(need, makes(x)) ⟶ ¬Supplies(need, makes, x) ∧ (∃(y : X) . y ≠ x ∧ (∃(i : I) . need(i) ∧ makes(y, i) ∧ ¬makes(x, i))))
~~~

**范围**　总产出有此物，未必有交换途径或有能力取得。需要表在这里固定。

### 1085

推论　[`unprovableRight`](../../PhilosophyLean/HegelLogicSystem.lean#L1134)

若得到裁认都须有证明，且确有权利未获证明，就存在未获裁认的权利。

~~~text
∀(X : 𝒰) (right, proved, adjudged : X → Prop) . Requires(adjudged, proved) ⟶ Difference(right, proved) ⟶ Difference(right, adjudged)
~~~

**范围**　权利本有而未证是前提。未证只取当前证明表中没有，不表示永远无法证明。

### 1086

反例　[`formalRightDoesNotSettleWelfare`](../../PhilosophyLean/HegelLogicSystem.lean#L1141)

可以每项都享有权利，却至少有一项福利未获保障，因而两者不同范围。

~~~text
∃(rights, welfare : 𝔹 → Prop) . (∀(x : 𝔹) . rights(x)) ∧ ¬SameContent(rights, welfare) ∧ Difference(rights, welfare)
~~~

**范围**　即使所有人都无保障也满足式子。要说同等权利下福利可以相异，还需另一有保障的实例。

**相关校读证明**　[Enz.unevenWelfare](../companion/Enz.md#s12)

## 宪制、国家和相互承认

[§§537–547，尤 §§540–541、547](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-540>)

> Die Garantie einer Verfassung

宪制如何在一个民族的精神及其实际组织中获得保证。对外则涉及各国的独立、条约与承认。以下分别试验共存的要求和关系的方向。

### 1087

推论　[`constitutionInterdependence`](../../PhilosophyLean/HegelLogicSystem.lean#L1149)

若有宪制必有相应见识，有相应见识也必有该宪制，则找不到只具其中之一的实例。

~~~text
∀(X : 𝒰) (constitution, insight : X → Prop) . Requires(constitution, insight) ⟶ Requires(insight, constitution) ⟶ ¬Difference(constitution, insight) ∧ ¬Difference(insight, constitution)
~~~

**范围**　两个方向完全出自假设。未表现见识如何受制度培养，或制度如何形成。

### 1088

推论　[`internationalRecognition`](../../PhilosophyLean/HegelLogicSystem.lean#L1160)

若一国对另一国享有相应权利必以这个方向的承认为条件，则缺反向承认时无相互权利。

~~~text
∀(X : 𝒰) (right, recognize : X → X → Prop) . (∀(a, b : X) . right(a, b) ⟶ recognize(a, b)) ⟶ (∀(x, y : X) . ¬recognize(y, x) ⟶ ¬Mutual(right, x, y))
~~~

**范围**　应由谁承认谁已在前提中约定。没有给出承认的充分条件，也未说只有通过战争才能取得。

## 世界史的承担者和写史人的选择

[§§548–551，尤 §549 说明、§550 正文，GW 20，524 页起](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-549>)

> der Weg der Befreiung

世界史中各民族承担的发展阶段和写史人按目的选择的材料分属历史过程与历史书写。下例另查认定某一阶段只有一个民族承担所需的前提。

### 1089

推论　[`historicalBearers`](../../PhilosophyLean/HegelLogicSystem.lean#L1166)

若同一承担者所承载的阶段总是唯一，则承载不同阶段者必不同。

~~~text
∀(X, S : 𝒰) (bears : X → S → Prop) . (∀(x : X) (s, t : S) . bears(x, s) ⟶ bears(x, t) ⟶ s = t) ⟶ (∀(a, b : X) (s, t : S) . bears(a, s) ⟶ bears(b, t) ⟶ s ≠ t ⟶ a ≠ b)
~~~

**范围**　原文说当次的阶段。若把跨时代的民族看成同一承担者，前提更强，未由此建立一张民族次序表。

### 1090

例证　[`historyAsSelection`](../../PhilosophyLean/HegelLogicSystem.lean#L6814)

两种写史目的可以都只取真实事件，有共同所取又各有独取的事情，还可有不真实的候选事件。

~~~text
∃(trueEvent : Fin(4) → Prop) (relevant : 𝔹 → Fin(4) → Prop) . (∀(goal : 𝔹) (event : Fin(4)) . relevant(goal, event) ⟶ trueEvent(event)) ∧ (∃(event : Fin(4)) . relevant(true, event) ∧ relevant(false, event)) ∧ (∀(goal : 𝔹) . ∃(event : Fin(4)) . relevant(goal, event) ∧ ¬relevant(notᵦ(goal), event)) ∧ (∃(e : Fin(4)) . ¬trueEvent(e))
~~~

**范围**　四个候选已够。按目的选材与记载失实各有判准，未据此推定一种世界史目的真实。

## 信仰、礼拜和艺术形象

[绝对精神 §§554–563，尤 §§555–556、561](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-555>)

> in dem Zeugnis des Geistes

信仰的直接确信要经过虔敬和礼拜的活动。艺术又把这一内容置于外在的作品和直观中。由作品形状究竟可否看出意义，还得说明所见形状包括什么。

### 1091

推论　[`mediatedFaith`](../../PhilosophyLean/HegelLogicSystem.lean#L1181)

假定每个信仰实例都有礼拜，并对全部礼拜关系一概要求，凡参与其中的礼拜都通向至少一次达到要求的和解。由此，每个信仰实例都能经礼拜达到一次满足要求的和解。

~~~text
∀(A, B, C : 𝒰) (faith : A → Prop) (worship : A → B → Prop) (reconcile : B → C → Prop) (fulfilled : C → Prop) . (∀(a : A) . faith(a) ⟶ (∃(b : B) . worship(a, b))) ⟶ (∀(a : A) (b : B) . worship(a, b) ⟶ (∃(c : C) . reconcile(b, c) ∧ fulfilled(c))) ⟶ (∀(a : A) . faith(a) ⟶ (∃(c : C) . Through(worship, reconcile, a, c) ∧ fulfilled(c)))
~~~

**范围**　可达性逐段给定。未要求所有相应活动都已成就和解，亦未由形式推出信仰的真理。

### 1092

推论　[`moreThanShape`](../../PhilosophyLean/HegelLogicSystem.lean#L1197)

若两例外形完全相同而意义不同，则没有仅依外形总能给出意义的读法。

~~~text
∀(A, B, C : 𝒰) (shape : A → B) (meaning : A → C) (x, y : A) . shape(x) = shape(y) ⟶ meaning(x) ≠ meaning(y) ⟶ ¬Expressible(shape, meaning)
~~~

**范围**　条件句没有列出实际同形异义作品。外形的辨识粒度和阐释的背景都还未指定。

## 客观完成的和解与有限主体的领受

[启示宗教 §§564–571，尤 §§569–570，GW 20，551–553 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-570>)

> die endliche Unmittelbarkeit des einzelnen Subjekts

宗教的表象把各环节展开。客观完成的和解怎样为有限主体所领受，和这些环节能否一概叙述成单线时间顺序，须分别检查。

### 1093

概念与条件　[`mediationOfSpirit`](../../PhilosophyLean/HegelLogicSystem.lean#L1210)

从显现出发再经复合和领受而达某主体的和解条件，恰可写成先显现、再走复合与领受的两段关系。

~~~text
∀(A, B, C, X : 𝒰) (manifest : A → B → Prop) (reunite : B → C → Prop) (appropriate : C → X → Prop) (a : A) (x : X) . Reconciliation(manifest, reunite, appropriate, a, x) ↔ Through(manifest, Through(reunite, appropriate), a, x)
~~~

**范围**　只把三个关系的存在见证重新编组，不保证任何一段已经发生。

### 1094

推论　[`appropriationRequired`](../../PhilosophyLean/HegelLogicSystem.lean#L1221)

若没有任何中项被这名主体领受，就没有以这名主体为终点的三段和解。

~~~text
∀(A, B, C, X : 𝒰) (manifest : A → B → Prop) (reunite : B → C → Prop) (appropriate : C → X → Prop) (a : A) (x : X) . (∀(c : C) . ¬appropriate(c, x)) ⟶ ¬Reconciliation(manifest, reunite, appropriate, a, x)
~~~

**范围**　领受是定义中的必要一环，单有领受没有补足其前的两段。

### 1095

推论　[`timeOfReconciliation`](../../PhilosophyLean/HegelLogicSystem.lean#L6891)

若先于关系传递且从不自己先于自己，已有甲先于乙、乙先于丙，便不能再有丙先于甲。

~~~text
∀(X : 𝒰) (before : X → X → Prop) . (∀(x : X) . ¬before(x, x)) ⟶ (∀(x, y, z : X) . before(x, y) ⟶ before(y, z) ⟶ before(x, z)) ⟶ (∀(a, b, c : X) . before(a, b) ⟶ before(b, c) ⟶ ¬before(c, a))
~~~

**范围**　限制只及严格先后。回到自身若指思维中的中介关系，不必再添一个较早的日期。

## 艺术、宗教和哲学所理解的内容

[哲学 §§572–573](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-572>)

> die Einheit der Kunst und Religion

黑格尔分别指明外在直观和表象的形式，讲哲学怎样在思维中认识其内容。若将理解暂写成能从两种表现共同读得，丢去一种的代价是什么。

### 1096

推论　[`jointComprehension`](../../PhilosophyLean/HegelLogicSystem.lean#L1233)

若凭艺术和宗教两项表现的组合能读得理念，则艺术表现相同而理念不同的两例在宗教表现上必不同。

~~~text
∀(A, B, C, X : 𝒰) (art : X → A) (religion : X → B) (idea : X → C) . Expressible(λ(x : X) . ⟨art(x), religion(x)⟩, idea) ⟶ (∀(x, y : X) . art(x) = art(y) ⟶ idea(x) ≠ idea(y) ⟶ religion(x) ≠ religion(y))
~~~

**范围**　只给一种必要的区分条件。两份资料并置并未再现概念的自我认识。

## 终篇三次推论依次以自然、精神和自知的理性为中项

[§§574–577，GW 20，569–571 页，对读 §§15–18、189](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-575>)

> die Natur zur Mitte

第一推论从逻辑出发，经自然到精神。第二次换到精神的立场，由精神中介自然与逻辑。第三次以自知的理性为中项。以下另试把这个理性接回第一项，用同一组三个函数轮换，检验逐项复原的条件。

### 1097

概念与条件　[`circleCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L1251) · [C16](../../READINGS.md#c16)

从三处各绕行一周都原样返回，恰好当从第一处都能原样返回且第一步、第二步各自遍及下一域。

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . ThreeInferences(f, g, h) ↔ Returns(f, g, h) ∧ Onto(f) ∧ Onto(g)
~~~

**范围**　这里附加了三个单值映射和逐项还原。原书没有提出让每一自然个体逐一对应逻辑项的要求。

### 1098

反例　[`oneReturnIsInsufficient`](../../PhilosophyLean/HegelLogicSystem.lean#L1262) · [C17](../../READINGS.md#c17)

可从第一处绕行都复原，却不具备三处都复原。

~~~text
∃(f : 𝟙 → 𝔹) (g : 𝔹 → 𝟙) (h : 𝟙 → 𝟙) . Returns(f, g, h) ∧ ¬ThreeInferences(f, g, h)
~~~

**范围**　第一、第三域都只一项，第二域有两个候选。第一步漏掉的一项无法在第二处绕回。

### 1099

推论　[`allLegsFaithful`](../../PhilosophyLean/HegelLogicSystem.lean#L1270) · [C18](../../READINGS.md#c18)

若三处各自都能原样返回，则每一步都遍及其目标域，并且不合并不同的输入。

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (h : C → A) . ThreeInferences(f, g, h) ⟶ (Onto(f) ∧ (∀(x, y : A) . f(x) = f(y) ⟶ x = y)) ∧ (Onto(g) ∧ (∀(x, y : B) . g(x) = g(y) ⟶ x = y)) ∧ Onto(h) ∧ (∀(x, y : C) . h(x) = h(y) ⟶ x = y)
~~~

**范围**　三个双射是这套建模选择的代价，不能据此给原书增列关于各域基数的主张。

## 若只要求所选内容返回

[§§574–577，参 §§16、18](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-576>)

> der Standpunkt des Geistes selbst

下例追踪各部所要保留的规定。若许多个别呈现同属一种内容，逐一复原呈现和重认其内容就有不同的条件。

### 1100

推论　[`selectedCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L1379)

若首域所选内容都可取得，且三个转换在所选内容上各按给定函数推进，则内容层三处都复原，恰好当从首域回行保留所选内容且内容层前两步各遍及下一域。

~~~text
∀(A, B, C, I, J, K : 𝒰) (f : A → B) (g : B → C) (h : C → A) (a : A → I) (b : B → J) (c : C → K) (F : I → J) (G : J → K) (H : K → I) . Onto(a) ⟶ (∀(x : A) . b(f(x)) = F(a(x))) ⟶ (∀(y : B) . c(g(y)) = G(b(y))) ⟶ (∀(z : C) . a(h(z)) = H(c(z))) ⟶ (ThreeInferences(F, G, H) ↔ Preserves(f, g, h, a) ∧ Onto(F) ∧ Onto(G))
~~~

**范围**　兼容性逐步给定。满射要求有的落在记录层，有的落在域到记录的取值上，均未要求三个原始转换双射。

### 1101

概念与条件　[`recoverableCriterion`](../../PhilosophyLean/HegelLogicSystem.lean#L1402)

若从自然到精神遍及精神域，某自然规定可凭精神端的结果判断，恰好当精神端相同的一切自然项在该规定上相同。

~~~text
∀(B, C, J : 𝒰) (g : B → C) . Onto(g) ⟶ (∀(b : B → J) . Expressible(g, b) ↔ (∀(y, z : B) . g(y) = g(z) ⟶ b(y) = b(z)))
~~~

**范围**　判读须对全域给值。所取自然规定是什么，影响能否保存。

### 1102

例证　[`natureVariation`](../../PhilosophyLean/HegelLogicSystem.lean#L1414)

给自然项增加一个可变标记，转向精神时略去它，重建时都置为假。只看首坐标能三处复原，完整项不能。一项规定经回行保持恰好当它不计该标记。

~~~text
∀(J : 𝒰) . [f : 𝔹 → 𝔹 × 𝔹 ≔ λ(x : 𝔹) . ⟨x, false⟩] [g : 𝔹 × 𝔹 → 𝔹 ≔ π₁] ThreeInferences((id : 𝔹 → 𝔹), id, id) ∧ ¬ThreeInferences(f, g, id) ∧ (∀(q : 𝔹 × 𝔹 → J) . Preserves(g, id, f, q) ↔ (∀(x : 𝔹) . q(⟨x, false⟩) = q(⟨x, true⟩)))
~~~

**范围**　第二坐标用来检验额外差异，未指定哪一自然现象应当视作无关。

## 从现有知识确定下一步认识的条件

[§577，参 §§193、244、267、376，GW 20，570–571 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-577>)

> die sich wissende Vernunft

从已有结果辨认一个内容，和仅凭眼下所知便能给出下一步将知道什么，要求有别。取自然哲学里的平方律试验，把位置、当前步差、个别标记逐项删去。

### 1103

概念与条件　[`stepByStep`](../../PhilosophyLean/HegelLogicSystem.lean#L6958)

能由当前认识给出下一认识，恰好当凡当前所知相同者向前一步后所知仍同。

~~~text
∀(X, Y : 𝒰) (know : X → Y) (step : X → X) . (∃(move : Y → Option(Y)) . ∀(x : X) . move(know(x)) = some(know(step(x)))) ↔ (∀(x, y : X) . know(x) = know(y) ⟶ know(step(x)) = know(step(y)))
~~~

**范围**　实际出现的输入必须返回确定值，未出现过的认识记录可以留空。没有要求每个个体都能被重认。

### 1104

例证　[`movingContent`](../../PhilosophyLean/HegelLogicSystem.lean#L6979)

位置为时间平方、步差为时间两倍加一时，前进一次正得下一平方、下一步差及反转的标记。在全状态域可只凭位置和步差推进这两项，单凭位置不行。

~~~text
(∀(t : ℕ) (flag : 𝔹) . advance(⟨t · t, ⟨2 · t + 1, flag⟩⟩) = ⟨(t + 1) · (t + 1), ⟨2 · (t + 1) + 1, notᵦ(flag)⟩⟩) ∧ (∃(move : ℕ × ℕ → Option(ℕ × ℕ)) . ∀(x : ℕ × (ℕ × 𝔹)) . move(⟨π₁(x), π₁(π₂(x))⟩) = some(⟨π₁(advance(x)), π₁(π₂(advance(x)))⟩)) ∧ ¬(∃(move : ℕ → Option(ℕ)) . ∀(x : ℕ × (ℕ × 𝔹)) . move(π₁(x)) = some(π₁(advance(x))))
~~~

**范围**　最后的失败用了同一位置容有不同步差。限定在给定的平方轨迹上，能否只用位置须再验。

**相关校读证明**　[Enz.alongSquares](../companion/Enz.md#s13)

## 反思、方向和同时具足的条件

[补读 §§113、119、122、147–149，GW 20，143–153、167–169 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-119>)

> 6 Meilen

在前述本质论的几个段落里，各少记一项规定试试。完全抽空、只舍方向、逐项等候条件，丢掉的东西各不相同。

### 1105

概念与条件　[`abstraction`](../../PhilosophyLean/HegelLogicSystem.lean#L6366)

只取同一个空记号仍可判断的性质，恰好是处处成立或处处不成立的性质。

~~~text
∀(X : 𝒰) (p : X → Prop) . Determined(λ(x : X) . ⋆, p) ↔ (∀(x : X) . p(x)) ∨ (∀(x : X) . ¬p(x))
~~~

**范围**　空域时两者兼有。不能凭这个记号取得判别事物的特定内容。

### 1106

例证　[`sixMiles`](../../PhilosophyLean/HegelLogicSystem.lean#L6381)

路段的方向记为两值，每段必取其中之一，长度却不能判断方向是否取第一种。

~~~text
(∀(x : 𝔹 × ℕ) . π₁(x) = true ∨ π₁(x) = false) ∧ ¬Determined(λ(x : 𝔹 × ℕ) . π₂(x), λ(x : 𝔹 × ℕ) . π₁(x) = true)
~~~

**范围**　方向非此即彼由数据类型规定。拿路程值作唯一资料抹去了方向。

### 1107

反例　[`differentOccasions`](../../PhilosophyLean/HegelLogicSystem.lean#L6391)

把两项条件放到两个时刻，可以让每项条件都能在某时具备，每时也总有一项具备，却没有一次全部具足。

~~~text
∃(ready : 𝔹 → 𝔹 → Prop) . (∀(c : 𝔹) . ∃(t : 𝔹) . ready(t, c)) ∧ (∀(t : 𝔹) . ∃(c : 𝔹) . ready(t, c)) ∧ ¬(∃(t : 𝔹) . ∀(c : 𝔹) . ready(t, c))
~~~

**范围**　两次各有一项。若取得后可以保存到下次，须再检验这种错开的例子是否仍适用。

## “玫瑰不红”保留了与颜色范围的联系

[§§167、172–173，GW 20，183–187 页，另参 §§184–185](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-173>)

> die Rose ist nicht rot

第一个否定里还留着主词和谓词所属范围的联系。§173 正用颜色举例。到推论一节，主体又能提供许多不同的特殊规定作中项，结论能否并立要查各自适用范围。

### 1108

概念与条件　[`rose`](../../PhilosophyLean/HegelLogicSystem.lean#L6421)

在没有取红色值的条件下，有一种别的颜色恰好当确有颜色值。

~~~text
∀(X, Y : 𝒰) (color : X → Option(Y)) (red : Y) (x : X) . color(x) ≠ some(red) ⟶ ((∃(c : Y) . color(x) = some(c) ∧ c ≠ red) ↔ color(x) ≠ none)
~~~

**范围**　空值也符合“没有取红色值”。要取得原文第一种否定的读法，须保留主词仍处在颜色范围内这一点。

### 1109

推论　[`rivalMiddles`](../../PhilosophyLean/HegelLogicSystem.lean#L6433)

若有甲规定者都得一结论，有乙规定者都得其否定，则没有同时具甲乙的个体。

~~~text
∀(X : 𝒰) (a, b, c : X → Prop) . (∀(x : X) . a(x) ⟶ c(x)) ⟶ (∀(x : X) . b(x) ⟶ ¬c(x)) ⟶ ¬(∃(x : X) . a(x) ∧ b(x))
~~~

**范围**　两条全称推理若都有效，中项的适用范围不能重叠。真实重叠时应查哪一条推理失当。

## 在运动量中交换因素

[补读 §§261、265、267，GW 20，252–253、258、262–265 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-265>)

> Der träge Körper

用质量乘速率衡量运动量时，两项因素数值互易，乘积不变。下例把这个判别用于别的量，再以等时段的落体位移检查各段增量。

### 1110

例证　[`interchange`](../../PhilosophyLean/HegelLogicSystem.lean#L6472)

有两对质量、速率各自都不同，乘积相等，可是乘积再乘速率就不等。

~~~text
∃(a, b : ℕ × ℕ) . π₁(a) · π₂(a) = π₁(b) · π₂(b) ∧ π₁(a) ≠ π₁(b) ∧ π₂(a) ≠ π₂(b) ∧ (π₁(a) · π₂(a)) · π₂(a) ≠ (π₁(b) · π₂(b)) · π₂(b)
~~~

**范围**　后二次量只用于分辨这两对，缺少单位与系数的物理解释，不直接认作能量公式。

### 1111

推论　[`equalSteps`](../../PhilosophyLean/HegelLogicSystem.lean#L6480)

在系数为一的平方律下，从自然数时刻到下一时刻的路程增量为该时刻两倍加一，且不等于该时刻。

~~~text
∀(t : ℕ) . (t + 1) · (t + 1) ∸ t · t = 2 · t + 1 ∧ (t + 1) · (t + 1) ∸ t · t ≠ t
~~~

**范围**　从零算起且只比单位时段。奇数差列与瞬时速度有不同定义。

## 镜面位置和元素的回行

[§§277–278、281–289，GW 20，281–290 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-278>)

> die Gleichheit des Einfallswinkels

在镜面反射的讨论中，角度的关系本有具体规定。只记端位和变化方向时还有多少可定。到诸元素的过程，又要看回到自身是否容许每一项都在变换。

### 1112

反例　[`twoMirrors`](../../PhilosophyLean/HegelLogicSystem.lean#L6488)

可有两条随编号不增的读数，从第零位的二降至第二位的零，第一位却读得不同。

~~~text
∃(f, g : ℕ → ℕ) . f(0) = 2 ∧ g(0) = 2 ∧ f(2) = 0 ∧ g(2) = 0 ∧ (∀(i : ℕ) . f(i + 1) ≤ f(i) ∧ g(i + 1) ≤ g(i)) ∧ f(1) ≠ g(1)
~~~

**范围**　这里只把几个位置编号，未用入射角等于反射角等光学条件。所得不确定性限于删减后的资料。

### 1113

例证　[`cycleOfElements`](../../PhilosophyLean/HegelLogicSystem.lean#L6498)

可在三项上安排一步变化，无一项原地不动，每项都有来项，三步后逐项回到起点。

~~~text
∃(f : Fin(3) → Fin(3)) . (∀(x : Fin(3)) . f(f(f(x))) = x) ∧ (∀(x : Fin(3)) . f(x) ≠ x) ∧ (∀(y : Fin(3)) . ∃(x : Fin(3)) . f(x) = y)
~~~

**范围**　三项是循环的最小例之一，不能据此给黑格尔的自然元素计数或定下次序。

## 物质部分的往复振动与另设的累积量

[§§297–302，GW 20，295、297–300 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-302>)

> Der Klang ist der Wechsel

声响与物质部分的往复有关。另设一个每步都累积的量，可精确检查它与所见振动在模型里到底有无联动。

### 1114

推论　[`samePulse`](../../PhilosophyLean/HegelLogicSystem.lean#L6514)

任给两种增量和任一步数，两个系统第一分量总相同。第一系统第二分量恰等于步数乘它的增量。

~~~text
∀(g, h, n : ℕ) . π₁(pulsing(g, n)) = π₁(pulsing(h, n)) ∧ π₂(pulsing(g, n)) = n · g
~~~

**范围**　每步增量已固定且不影响第一分量。这个递推是前面声热例子的数学根据。

## 借共同参照端辨明磁极的同异

[§§312–314，GW 20，307–310 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-314>)

> abzustoßen

以下以两极对共同参照端的作用来判同名，检查更换参照端的影响。再设一个满足这项判别的模型，检验同名相斥是否已由这项约定给出。

### 1115

推论　[`samePoles`](../../PhilosophyLean/HegelLogicSystem.lean#L6528)

若对任一共同参照端作用相同恰好表示同名，则用甲为参照所得的同异判定和用乙时一致。

~~~text
∀(X : 𝒰) (act : X → X → 𝔹) (name : X → 𝔹) . (∀(x, y, z : X) . act(x, z) = act(y, z) ↔ name(x) = name(y)) ⟶ (∀(x, y, a, b : X) . act(x, a) = act(y, a) ↔ act(x, b) = act(y, b))
~~~

**范围**　假设对全部参照都有效。换参照可以使作用本身都反向，判同结果仍不变。

### 1116

反例　[`contactRuleMissing`](../../PhilosophyLean/HegelLogicSystem.lean#L6533)

两值作用可对称，对同一第三端表现相同恰好当两项相等，却不使同名相遇总有指定的真值。

~~~text
∃(act : 𝔹 → 𝔹 → 𝔹) . (∀(x, y, z : 𝔹) . act(x, z) = act(y, z) ↔ x = y) ∧ (∀(x, y : 𝔹) . act(x, y) = act(y, x)) ∧ ¬(∀(x, y : 𝔹) . x = y ⟶ act(x, y) = true)
~~~

**范围**　取异或就足够。若真值代表排斥，命名准则还要加上物理作用的方向。

## 电的正负和化学过程的再起

[§§323–330、335–337，GW 20，324–344 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-329>)

> Der Prozeß ist zwar abstrakt

把物体的差别归于电的两种符号，能解释到哪些反应。过程的诸项能相互转化，同实际完成以后是否再行活动也要分开。

### 1117

概念与条件　[`electricSigns`](../../PhilosophyLean/HegelLogicSystem.lean#L6543)

每一种试验都可按符号判定，恰好当同号的任意两项对所有列入的试验都有相同结果。

~~~text
∀(X, Y : 𝒰) (sign : X → 𝔹) (trials : Y → X → Prop) . (∀(t : Y) . Determined(sign, trials(t))) ↔ (∀(a, b : X) . sign(a) = sign(b) ⟶ (∀(t : Y) . trials(t, a) ↔ trials(t, b)))
~~~

**范围**　只及选定试验。若在同号物上出现不同反应，符号表须增加区别。

### 1118

反例　[`reignition`](../../PhilosophyLean/HegelLogicSystem.lean#L6552)

实际发生的每一步都可以是可能的，且每个状态都有可能的往返，仍可有一次实际变化到达再也没有实际后续的状态。

~~~text
∃(possible, active : 𝔹 → 𝔹 → Prop) . (∀(x, y : 𝔹) . active(x, y) ⟶ possible(x, y)) ∧ (∀(x : 𝔹) . ∃(y : 𝔹) . possible(x, y) ∧ possible(y, x)) ∧ (∃(x, y : 𝔹) . active(x, y) ∧ ¬(∃(z : 𝔹) . active(y, z)))
~~~

**范围**　可能与实际分作两张关系表。模型没说再启动缺的条件是什么。

## 动物对无机自然的关系与缺乏感

[§§350–360，GW 20，352–353、358–361 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-359>)

> der unorganischen Natur

动物与无机自然发生实践关系时，外在性在主体中成为缺乏的感觉。给定一份实情，还须看它在何种尺度上算作欠缺。

### 1119

概念与条件　[`want`](../../PhilosophyLean/HegelLogicSystem.lean#L6562)

以实况与标准不合表示有所缺。能只凭实况判定欠缺，恰好当实况相同的两处总同为合标或同为不合标。

~~~text
∀(X, Y : 𝒰) (actual, standard : X → Y) . Determined(actual, λ(x : X) . actual(x) ≠ standard(x)) ↔ (∀(x, y : X) . actual(x) = actual(y) ⟶ (actual(x) = standard(x) ↔ actual(y) = standard(y)))
~~~

**范围**　标准本身可以随个体而异。能够识别不合还没有表示动物怎样感觉到它。

## 感觉、储存和当下的地点

[补读 §§380、400、403、410、418、447–453、471](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-447>)

> Die Form des Gefühls

一种内容以感觉方式出现，未必由此获知其正当性。又如已有所储存不必时时在想，记起内容未必能指明当初的此时此地。

### 1120

推论　[`priorityOfFeeling`](../../PhilosophyLean/HegelLogicSystem.lean#L6593)

若同一形式下有一正确一不正确两例，便不能由形式判定正确性。任何能判定的标记都须把它们分开。

~~~text
∀(X, Y, Z : 𝒰) (form : X → Y) (sound : X → Prop) (a, b : X) . sound(a) ⟶ ¬sound(b) ⟶ form(a) = form(b) ⟶ ¬Determined(form, sound) ∧ (∀(mark : X → Z) . Determined(mark, sound) ⟶ mark(a) ≠ mark(b))
~~~

**范围**　“正确”由另给谓词表达。没有以感觉出现得早晚为准给它定真假。

### 1121

例证　[`stored`](../../PhilosophyLean/HegelLogicSystem.lean#L6603)

在二值域上可以这样安排唤起关系。每项内容都有一线索可使它无论注意与否都被唤起。固定内容和线索时，注意与否总无差别。却没有一项只要注意了、遇到任何线索都能想起。

~~~text
∃(recall : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(c : 𝔹) . ∃(cue : 𝔹) . ∀(attention : 𝔹) . recall(c, cue, attention)) ∧ (∀(c, cue : 𝔹) . recall(c, cue, true) ↔ recall(c, cue, false)) ∧ ¬(∃(c : 𝔹) . ∀(cue : 𝔹) . recall(c, cue, true))
~~~

**范围**　这是把取回系于线索的一种安排。没有主张注意在实际记忆中全无作用。

### 1122

推论　[`hereNow`](../../PhilosophyLean/HegelLogicSystem.lean#L6612)

若外在记录一样而时地不同，就没有从这种记录总能读出时地的办法。把时地一并保留后就能。

~~~text
∀(X, Y, Z : 𝒰) (external : X → Y) (placeTime : X → Z) (a, b : X) . external(a) = external(b) ⟶ placeTime(a) ≠ placeTime(b) ⟶ ¬(∃(read : Y → Z) . ∀(x : X) . read(external(x)) = placeTime(x)) ∧ (∃(read : Y × Z → Z) . ∀(x : X) . read(⟨external(x), placeTime(x)⟩) = placeTime(x))
~~~

**范围**　第二点通过投影取出，没从概念推演出特定时间地点。

## 相互承认与在另一自我中知道自己

[§§436、515，GW 20，432–433、495 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-436>)

> das affirmative Wissen seiner selbst

在他者中知道自己的肯定意义，与双方有相应行为尚有距离。若把可见迹象相同的一切情况都当作尚不能排除的情形，可以给出一个判准。

### 1123

概念与条件　[`recognitionTest`](../../PhilosophyLean/HegelLogicSystem.lean#L6649)

每次真有承认就能确信它，恰好当只凭可见记录就能判定有没有承认。

~~~text
∀(X, Y : 𝒰) (visible : X → Y) (acknowledged : X → Prop) . (∀(x : X) . acknowledged(x) ⟶ certain(λ(a, b : X) . visible(a) = visible(b), x, acknowledged)) ↔ Determined(visible, acknowledged)
~~~

**范围**　不能排除关系由同记录定义。没有另立人的误信、注意限度和学习过程。

## 声音、文字和说定一件事

[§§458–464，另见 §§492–493，GW 20，452–463、483–484 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-459>)

> zu einem Zeichen gebraucht

符号取得的意义与它作为感性材料的样子如何相联。比较音节、区别音调和书写时须说清记下的单位。再以契约为例，完全相同的一句话由谁说出也能影响其效力。

### 1124

反例　[`accent`](../../PhilosophyLean/HegelLogicSystem.lean#L6658)

两项记录里，只记第一项不能判定第二项是否为真，两项都记便可判定原记录上的任意性质。

~~~text
¬Determined(λ(w : 𝔹 × 𝔹) . π₁(w), λ(w : 𝔹 × 𝔹) . π₂(w) = true) ∧ (∀(p : 𝔹 × 𝔹 → Prop) . Determined(λ(w : 𝔹 × 𝔹) . ⟨π₁(w), π₂(w)⟩, p))
~~~

**范围**　第一项可比作音节，第二项作一种音调差异。两值安排不能给实际语言、书写方式排等级。

### 1125

概念与条件　[`soundAndSense`](../../PhilosophyLean/HegelLogicSystem.lean#L6668)

某一意义能凭由文字所得的声音判定，恰好当凭文字能判定，且同音的记录在此意义上从不相异。

~~~text
∀(X, Y, Z : 𝒰) (letter : X → Y) (voice : Y → Z) (meaning : X → Prop) . Determined(λ(x : X) . voice(letter(x)), meaning) ↔ Determined(letter, meaning) ∧ (∀(x, y : X) . voice(letter(x)) = voice(letter(y)) ⟶ (meaning(x) ↔ meaning(y)))
~~~

**范围**　后一同音条件已足以保证前一文字条件。这里从文字到声音取单值函数，多音情形须先指定语境。

### 1126

推论　[`stipulation`](../../PhilosophyLean/HegelLogicSystem.lean#L6681)

若效力可按语义及权限判断，而两次用词全同、一次有效一次无效，那么仅看用词不够，两次权限必异，连同权限看用词则足够。

~~~text
∀(X, Y, Z : 𝒰) (words : X → Y) (meaning : Y → Z) (valid : X → Prop) (authorized : X → 𝔹) . Determined(λ(x : X) . ⟨meaning(words(x)), authorized(x)⟩, valid) ⟶ (∀(a, b : X) . words(a) = words(b) ⟶ valid(a) ⟶ ¬valid(b) ⟶ ¬Determined(words, valid) ∧ authorized(a) ≠ authorized(b) ∧ Determined(λ(x : X) . ⟨words(x), authorized(x)⟩, valid))
~~~

**范围**　权限是借契约另设的一项条件。前提还假定同样的用词有同样的语义，真实解释争议未被排除。

## 幸福作为诸冲动一般满足的表象

[§§468、474、479–482，GW 20，465、471、474–476 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-479>)

> Vorstellung einer allgemeinen Befriedigung

幸福作为一般满足的表象，使各种冲动接受衡量。下例另给两位选择者各自确定的最优项，检验这种确定性能否给出共同的选择。

### 1127

反例　[`happiness`](../../PhilosophyLean/HegelLogicSystem.lean#L6699)

两人可以各自在两个选择中有唯一最高者，却没有哪一项对两人都最高。

~~~text
∃(rank : 𝔹 → 𝔹 → ℕ) . (∀(p : 𝔹) . ∃(x : 𝔹) . ∀(y : 𝔹) . rank(p, y) ≤ rank(p, x) ∧ (rank(p, y) = rank(p, x) ⟶ y = x)) ∧ ¬(∃(x : 𝔹) . ∀(p, y : 𝔹) . rank(p, y) ≤ rank(p, x))
~~~

**范围**　给各人的排序已经确定，分歧还在。没有将自由意志的普遍性定义为偏好相交。

## 权利与义务的相应和伦理生活中的职分分担

[§§486、500–501、508–522，参 §531](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-486>)

> eine Pflicht in einem anderen

在不同身份间相应的义务可以有方向。对侵害作出反应的私人怎样交替，和职分如何在伦理共同体中分担，是另外两种关系。

### 1128

推论　[`differentiatedPersons`](../../PhilosophyLean/HegelLogicSystem.lean#L6712)

若甲对乙负有一项乙对甲不负的义务，可取相反方向作相应权利，使乙对甲有而甲对乙没有。二者必有别。

~~~text
∀(X : 𝒰) (duty : X → X → Prop) (a, b : X) . duty(a, b) ⟶ ¬duty(b, a) ⟶ (∃(right : X → X → Prop) . (∀(i, j : X) . right(i, j) ↔ duty(j, i)) ∧ right(b, a) ∧ ¬right(a, b) ∧ a ≠ b)
~~~

**范围**　权利由义务转置定义。生存于同一制度并不要求每人对每人同负某一项义务。

### 1129

例证　[`repercussion`](../../PhilosophyLean/HegelLogicSystem.lean#L6725)

报复者在相邻两次总变换，隔一次又回原人。任何时刻以后都不会始终由同一人担当。

~~~text
∀(n : ℕ) . avenger(n) ≠ avenger(n + 1) ∧ avenger(n) = avenger(n + 2) ∧ ¬(∀(k : ℕ) . n ≤ k ⟶ avenger(k) = avenger(n))
~~~

**范围**　预设反复回应，未说明第一次侵害怎样发生或司法怎样终止私人报复。

### 1130

概念与条件　[`roleCoverage`](../../PhilosophyLean/HegelLogicSystem.lean#L6735)

若每人承担自己的所派职分并且只承担此职，则每个职分都有人承担，恰好当分派取遍全部职分。

~~~text
∀(X, Y : 𝒰) (role : X → Y) (owns : X → Y → Prop) . (∀(i : X) . owns(i, role(i))) ⟶ (∀(i : X) (j : Y) . owns(i, j) ⟶ role(i) = j) ⟶ ((∀(j : Y) . ∃(i : X) . owns(i, j)) ↔ (∀(j : Y) . ∃(i : X) . role(i) = j))
~~~

**范围**　每人单职为本条限制。若容许兼任就要保留多人多职关系。

## 分工条件下个人获得所需之物的途径

[§§523–528、533–534，GW 20，498–500、506–507 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-524>)

> Die Möglichkeit der Befriedigung

所需之物分散在不同生产者手中。让产出保持不变，只变更人们能接触的生产者，可以看见互通对个人供给的意义。

### 1131

例证　[`dependence`](../../PhilosophyLean/HegelLogicSystem.lean#L6756)

有一种两人两物的安排。每件物品都有人生产。每个人总能接触自己。互通时，每人对每件物品都能接触到至少一名生产者。隔断时，每个人都有一件物品，接触不到它的任何生产者。

~~~text
∃(make : 𝔹 → 𝔹 → Prop) (reach : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(x : 𝔹) . ∃(i : 𝔹) . make(i, x)) ∧ (∀(w, i : 𝔹) . reach(w, i, i)) ∧ (∀(i, x : 𝔹) . ∃(j : 𝔹) . reach(true, i, j) ∧ make(j, x)) ∧ (∀(i : 𝔹) . ∃(x : 𝔹) . ¬(∃(j : 𝔹) . reach(false, i, j) ∧ make(j, x)))
~~~

**范围**　用接触到生产者来表示取得物品的可能性，尚未考虑支付、资格与实际交付。

## 立法时的最后一点规定和法庭上的证明

[§§529–532，GW 20，501–505 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-529>)

> ob drei Jahre

刑期究竟取三年、两年半或别的分数，不能只说概念上应当公正，总须定下具体数目。在个案裁断中，法律上所需的事实和事件的一切细节又可能分开。

### 1132

例证　[`determinationOfSentence`](../../PhilosophyLean/HegelLogicSystem.lean#L6766)

可以两张表都在二十五到三十之间，各按两等轻重递增，重的一等相同，轻的一等却不同。

~~~text
∃(f, g : 𝔹 → ℕ) . (∀(i : 𝔹) . 25 ≤ f(i) ∧ f(i) ≤ 30 ∧ 25 ≤ g(i) ∧ g(i) ≤ 30) ∧ f(false) < f(true) ∧ g(false) < g(true) ∧ f(true) = g(true) ∧ f(false) ≠ g(false)
~~~

**范围**　每格作十分之一年。原书还举两年又四分之三，十分格不能精确表示此项。这里取区间只为考察决定是否唯一。

**相关校读证明**　[Enz.originalFractions](../companion/Enz.md#s14) · [Enz.middleUnderdetermined](../companion/Enz.md#s15)

### 1133

例证　[`trial`](../../PhilosophyLean/HegelLogicSystem.lean#L6774)

可有一份证据不足以判断一切事实，却能判断一项有时适用有时不适用的法律条件。

~~~text
∃(evidence : 𝔹 × 𝔹 → 𝔹) (law : 𝔹 × 𝔹 → Prop) . ¬(∀(p : 𝔹 × 𝔹 → Prop) . Determined(evidence, p)) ∧ Determined(evidence, law) ∧ (∃(x : 𝔹 × 𝔹) . law(x)) ∧ (∃(x : 𝔹 × 𝔹) . ¬law(x))
~~~

**范围**　法律条件和证据函数是配合选取的。没有从不完整的证据推出任意个案都可裁判。

## 一个决断同作决断的个人

[§§539–544，尤 §542，另见 §§545–547](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-542>)

> der alles haltende, beschließende Wille

黑格尔把国家决断的统一说到现实个人和君权。若只要求输出唯一，这一要求排不排除多人决定。国家对外又有意在永久有效的和平约定，怎样由既往履行说到往后。

### 1134

反例　[`oneDecision`](../../PhilosophyLean/HegelLogicSystem.lean#L6789)

三人二择的多数决总有唯一结果，意见相同时照取该意见，却没有固定一人的意见总是结果。

~~~text
(∀(x : Fin(3) → 𝔹) . ∃(b : 𝔹) . tally(x) = b ∧ (∀(c : 𝔹) . tally(x) = c ⟶ c = b)) ∧ (∀(b : 𝔹) . tally(λ(x : Fin(3)) . b) = b) ∧ ¬(∃(i : Fin(3)) . ∀(x : Fin(3) → 𝔹) . tally(x) = x(i))
~~~

**范围**　只反驳从结果唯一推到固定一人决定。君权一段对现实个体性的要求另有内容。

### 1135

反例　[`treaty`](../../PhilosophyLean/HegelLogicSystem.lean#L6801)

任给一段有限时限，都有两条至该时限履约完全一样的历程。一条永远履约，另一条下一刻失约，此后却还可以任意晚再有履约。

~~~text
∀(duration : ℕ) . ∃(p, q : ℕ → 𝔹) . (∀(n : ℕ) . n ≤ duration ⟶ p(n) = q(n)) ∧ (∀(n : ℕ) . p(n) = true) ∧ q(duration + 1) = false ∧ (∀(n : ℕ) . ∃(m : ℕ) . n < m ∧ q(m) = true)
~~~

**范围**　一次中断足以破坏永久性。条约应当有效多久、失约后的法律后果不由历史序列裁定。

## 精神从伦理生活提升到宗教及宗教对国家的奠基

[§552 正文及说明，GW 20，530–541 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-552>)

> der in der Sittlichkeit denkende Geist

这里既讲精神从伦理生活提升到对自身本质的知识，又谈宗教与国家的根据。若一种根据另有实际出现的次序，还须追问制度要求能否为人的良心所接纳。

### 1136

推论　[`doublePriority`](../../PhilosophyLean/HegelLogicSystem.lean#L6834)

同一不许反向的关系不能使两项各先于对方。分设进展次序与根据次序后，可让它们分别朝相反方向排列而各自不许反向。

~~~text
¬(∃(r : 𝔹 → 𝔹 → Prop) . (∀(a, b : 𝔹) . r(a, b) ⟶ ¬r(b, a)) ∧ r(false, true) ∧ r(true, false)) ∧ (∃(order, ground : 𝔹 → 𝔹 → Prop) . (∀(a, b : 𝔹) . order(a, b) ⟶ ¬order(b, a)) ∧ (∀(a, b : 𝔹) . ground(a, b) ⟶ ¬ground(b, a)) ∧ order(false, true) ∧ ground(true, false))
~~~

**范围**　关系的两种意义要由文本确立。能相容的模型没有证明实际哪一项是根据。

### 1137

概念与条件　[`conscience`](../../PhilosophyLean/HegelLogicSystem.lean#L6845)

没有一种方案使其所需的每项行动都为意志所接受，恰好当每种方案都有一项所需而不被接受的行动。

~~~text
∀(X, Y : 𝒰) (needs : X → Y → Prop) (will : Y → Prop) . ¬(∃(plan : X) . ∀(a : Y) . needs(plan, a) ⟶ will(a)) ↔ (∀(plan : X) . ∃(a : Y) . needs(plan, a) ∧ ¬will(a))
~~~

**范围**　所欠的一项可因方案而异。没有断言存在一件所有方案必犯的良心冲突。

## 寻找合适的艺术形象与形象难尽内在内容

[§§556、559–562，GW 20，543–548 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-562>)

> Die andere Weise aber der Unangemessenheit

仍在外面求取适合形象和已经知道内在内容而形象不足尽之，都可称为不相称。但一项标记会把这两种方向混在一起。

### 1138

反例　[`artForms`](../../PhilosophyLean/HegelLogicSystem.lean#L6871)

在寻形、相称、向内三种呈现中，只记是否相称读不出是否向内。把是否向内也记下，就足以判断这三项上的一切性质。

~~~text
¬Determined(λ(x : Presentation) . x = fitting, λ(x : Presentation) . x = inward) ∧ (∀(p : Presentation → Prop) . Determined(λ(x : Presentation) . ⟨decide(x = fitting), decide(x = inward)⟩, p))
~~~

**范围**　三种情况由构造列定，穷尽性只及例子。没有藉此给每件艺术品指派历史阶段。

## 显现、领受和共同见证

[§§554–555、564、569–571，GW 20，542–543、549–554 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-564>)

> geoffenbart

若说宗教的内容自我显现，首先须辨有人领受与人人尽知。和解成为共同体所知时，有几条领受途径与所认是否同一，也需分别考察。

### 1139

推论　[`manifest`](../../PhilosophyLean/HegelLogicSystem.lean#L6884)

若有人领受，就不能说人人未领受。同时可构造有人领受而没有人人领受的例子。

~~~text
∀(X : 𝒰) . (∀(received : X → Prop) . (∃(x : X) . received(x)) ⟶ ¬(∀(x : X) . ¬received(x))) ∧ (∃(q : 𝔹 → Prop) . (∃(x : 𝔹) . q(x)) ∧ ¬(∀(x : 𝔹) . q(x)))
~~~

**范围**　有领受者作为前提，后一个例子只需两人。未证明显现的内容如何获得信从。

### 1140

概念与条件　[`sharedWitness`](../../PhilosophyLean/HegelLogicSystem.lean#L6902)

给定一名成员且每名都有途径，所有可达见证所记相同，恰好当有一个共同内容，每人都能经见证取得，任何可达见证也只记这个内容。

~~~text
∀(X, Y, Z : 𝒰) (route : X → Y → Prop) (remember : Y → Z) (first : X) . (∀(i : X) . ∃(w : Y) . route(i, w)) ⟶ ((∀(i, j : X) (u, v : Y) . route(i, u) ⟶ route(j, v) ⟶ remember(u) = remember(v)) ↔ (∃(content : Z) . (∀(i : X) . ∃(w : Y) . route(i, w) ∧ remember(w) = content) ∧ (∀(i : X) (w : Y) . route(i, w) ⟶ remember(w) = content)))
~~~

**范围**　可以见证各异。指定首名成员用来取得共同值，排除成员域空带来的例外。

### 1141

反例　[`severalWitnesses`](../../PhilosophyLean/HegelLogicSystem.lean#L6917)

可让每一名成员都有见证，却找不到同一个见证可通于每一名。

~~~text
∃(route : 𝔹 → 𝔹 → Prop) . (∀(i : 𝔹) . ∃(w : 𝔹) . route(i, w)) ∧ ¬(∃(w : 𝔹) . ∀(i : 𝔹) . route(i, w))
~~~

**范围**　只否定同一见证，不妨仍有相同内容。不能把两个存在量词移到同一位置。

## 哲学把握的范围和对泛神论的指责

[§§572–573，尤 §573 长说明，GW 20，554–568 页](<https://www.hegel-system.de/de/werke/10/10-01.htm#enz-573>)

> Notwendigkeit des Inhalts

把哲学与宗教相同的内容放回指定范围，才能看清同一所及。黑格尔又追问，说一切以一者为根据、举每一类中最卓越的东西，是否就在说每一个有限物都是神。

### 1142

推论　[`commonRange`](../../PhilosophyLean/HegelLogicSystem.lean#L6924)

若在所定范围里信仰与思辨相当，信仰都在此范围，思辨却有超出者，则信仰所及皆为思辨所及，反向不成立。

~~~text
∀(X : 𝒰) (within, faith, speculative : X → Prop) . (∀(x : X) . within(x) ⟶ (faith(x) ↔ speculative(x))) ⟶ (∀(x : X) . faith(x) ⟶ within(x)) ⟶ (∃(x : X) . speculative(x) ∧ ¬within(x)) ⟶ (∀(x : X) . faith(x) ⟶ speculative(x)) ∧ ¬(∀(x : X) . speculative(x) ⟶ faith(x))
~~~

**范围**　超出范围的思辨例是输入。没有预先由两名称推得孰宽孰窄。

### 1143

概念与条件　[`eminent`](../../PhilosophyLean/HegelLogicSystem.lean#L6935)

若每类选出的最卓越者确属此类，则选出的能遍及所有个体，恰好当同类者必同一个体。

~~~text
∀(X, Y : 𝒰) (kind : X → Y) (best : Y → X) . (∀(y : Y) . kind(best(y)) = y) ⟶ ((∀(x : X) . ∃(y : Y) . best(y) = x) ↔ (∀(x, z : X) . kind(x) = kind(z) ⟶ x = z))
~~~

**范围**　按函数给每物定一类，每类只选一项。若允许多种分法重叠或并列当选，结论未必保持。

### 1144

例证　[`dependenceOnOne`](../../PhilosophyLean/HegelLogicSystem.lean#L6948)

可使一切项都依存同一者且只依存它，仍有异于这一者又不依存自己的项。

~~~text
∃(rests : 𝔹 → 𝔹 → Prop) (one : 𝔹) . (∀(x : 𝔹) . rests(x, one)) ∧ (∀(x, y : 𝔹) . rests(x, y) ⟶ y = one) ∧ (∃(x : 𝔹) . x ≠ one ∧ ¬rests(x, x))
~~~

**范围**　这展示普遍依存怎样与差别共存。例子不保证其余事物独立自存。

## 回到平方轨迹查验论域

[§267，对读 §577，GW 20，262–265、570–571 页](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-267>)

> die relativ-freie Bewegung

上面允许相同位置配上不同步差。若只取时间平方这一条轨道，所需步差已受约束。

### 1145

推论　[`sameOrbit`](../../PhilosophyLean/HegelLogicSystem.lean#L6993)

两个自然数时刻若平方相同，下一单位时段的路程增量也相同。

~~~text
∀(a, b : ℕ) . a · a = b · b ⟶ 2 · a + 1 = 2 · b + 1
~~~

**范围**　平方在非负时刻上单射。任意正负时刻的平方不能如此使用。

## 决断和知性投影两项附检

[§§78–82，GW 20，117–120 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-78>)

> eine bloße Voraussetzung

第 1146 项把没有预设的决断存为同一个空记号，检验可由此认回的后续。第 1147 项在规定与反转值组成的对子里取首项，回读 §79 对知性一面的说明。

### 1146

反例　[`pure_decision_does_not_fix_later_content`](../../PhilosophyLean/HegelLogicSystem.lean#L3114)

将两种不同后续都只标作没有预设，就无法据此复得后续内容。

~~~text
¬Expressible(PresuppositionFree, id)
~~~

**范围**　这只论单一标记。纯思决断是否带有别的规定有待解释。

### 1147

概念与条件　[`understanding_is_a_projection`](../../PhilosophyLean/HegelLogicSystem.lean#L3156)

取规定和其反转组成的对子的第一项，总得原规定。

~~~text
∀(x : 𝔹) . understandingOnly(x) = x
~~~

**范围**　给定反转法则还可重建整对。知性在内容展开中所作的固定不能化尽为一次投影。

## 主词作为未规定的基底

[§§85–87，GW 20，121–124 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-85>)

> ein für sich unbestimmtes Substrat

用“绝对者是……”下定义时，主词起初只是意谓的基底，谓词才给出思想的规定。下例专查主词在所取公式中有没有传给决定内容的函数。

### 1148

校读　[`predicate_content_ignores_bare_subject`](../../PhilosophyLean/HegelLogicSystem.lean#L4010)

任给两个主项和一个谓项，内容函数作用于该谓项所得与自己相当。

~~~text
∀(A, P : 𝒰) (content : P → Prop) (_subject₁, _subject₂ : A) (p : P) . content(p) ↔ content(p)
~~~

**范围**　两主项根本没有传入函数。这是自同式。若要说明换主项何时不变，须先允许内容依赖主项。

**相关校读证明**　[Enz.whenSubjectCanBeOmitted](../companion/Enz.md#s16)

### 1149

推论　[`equal_emptiness_gives_relative_indiscernibility`](../../PhilosophyLean/HegelLogicSystem.lean#L4031)

若所给词表里没有一项适用于这两者中的任何一方，则两者对每一词项都相当。

~~~text
∀(A, P : 𝒰) (vocabulary : P → A → Prop) (a, b : A) . (∀(p : P) . ¬vocabulary(p, a)) ⟶ (∀(p : P) . ¬vocabulary(p, b)) ⟶ (∀(p : P) . vocabulary(p, a) ↔ vocabulary(p, b))
~~~

**范围**　相对于所给词表不可区分，不等于任取词表仍不可区分。

## 全书多处共用的判读条件

关系与函数的技术引理

在几处不同的文本问题中，分别取方向、声音、名称、职位等作记录。此处给出共同的数学判准，各处如何选记录仍须单独论证。

### 1150

辅助引理　[`test`](../../PhilosophyLean/HegelLogicSystem.lean#L6355)

性质能凭某个标记判定，恰好当标记一样的任两项在该性质上同真同假。

~~~text
∀(X, Y : 𝒰) (mark : X → Y) (p : X → Prop) . Determined(mark, p) ↔ (∀(x, y : X) . mark(x) = mark(y) ⟶ (p(x) ↔ p(y)))
~~~

**范围**　可以在已有记录的同类中找有此性质的一项作判准。未出现过的标记不约束输出。

## 第一格推论中可作中项的多种规定与前提的再证

[§§183–185，GW 20，193–195 页](<https://www.hegel-system.de/de/werke/08/08-01.htm#enz-184>)

> die Mitte als abstrakte Besonderheit

个体借特殊规定归于普遍。能作中项的特殊规定不止一个，同一中项也可以从属于不同的普遍。下例再要求每个前提都以另一推论作证，检验这种要求与有限证明树的关系。

### 1151

推论　[`firstFigure`](../../PhilosophyLean/HegelSyllogism.lean#L25)

这个体具某中项规定，凡具它者皆具一普遍规定，故这个体具该普遍规定。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, U : Entity → Prop) . M(x) ⟶ (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ U(x)
~~~

**范围**　只作全称实例化。没有给出大前提的根据。

### 1152

推论　[`twoMiddles`](../../PhilosophyLean/HegelSyllogism.lean#L29)

同一个体若具两规定，它们分别足以推出两个结论，则该个体上两结论都成立。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, N, U, V : Entity → Prop) . M(x) ⟶ N(x) ⟶ (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ (∀(a : Entity) . N(a) ⟶ V(a)) ⟶ U(x) ∧ V(x)
~~~

**范围**　没有要求两中项或两结论相异，更未假定两结论冲突。

### 1153

推论　[`oneMiddleTwoUniversals`](../../PhilosophyLean/HegelSyllogism.lean#L34)

一个体具一个中项规定，若该项分别足以推出两种普遍规定，则该个体兼具二者。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, U, V : Entity → Prop) . M(x) ⟶ (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ (∀(a : Entity) . M(a) ⟶ V(a)) ⟶ U(x) ∧ V(x)
~~~

**范围**　同一个中项已经够用，两个全称前提另给。

### 1154

推论　[`opposedMajorsExcludeJointMinors`](../../PhilosophyLean/HegelSyllogism.lean#L39)

若两个中项分别足以推出某规定及其否定，则指定个体不能兼具这两个中项。

~~~text
∀(Entity : 𝒰) (x : Entity) (M, N, U : Entity → Prop) . (∀(a : Entity) . M(a) ⟶ U(a)) ⟶ (∀(a : Entity) . N(a) ⟶ ¬U(a)) ⟶ ¬(M(x) ∧ N(x))
~~~

**范围**　把“相反”严格取成同处肯定和否定。若不同方面相反，应先标明方面。

### 1155

推论　[`finiteGroundingHasImmediatePremise`](../../PhilosophyLean/HegelSyllogism.lean#L52)

每棵由直接前提和双支推论有限生成的根据树中，至少有一个直接前提。

~~~text
∀(tree : Grounding) . HasImmediatePremise(tree)
~~~

**范围**　连只含一叶的树也算。证明可一直向大前提一边走，未说明叶子已获辩护。

**相关校读证明**　[Enz.immediateLeaves](../companion/Enz.md#s17)
