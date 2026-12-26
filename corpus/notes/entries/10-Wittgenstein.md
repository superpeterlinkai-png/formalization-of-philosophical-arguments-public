# 维特根斯坦《逻辑哲学论》　逐条核读

[著述与体系](../../systems/Wittgenstein.md) · [总目](../README.md) · [数据](../readings/10-Wittgenstein.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 一件事变，其余不动

[1–1.21，复核 2.04–2.06](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>)

> und alles übrige gleich bleiben

世界说成一切实情，关键还在「一切」。要从肯定事实读出没有发生的事，先看可能的范围怎样给出。以 2921 比较已把逻辑空间列定与只给出肯定事实两种情形。

### 2887

推论　[`factsDetermine`](../../PhilosophyLean/LanguageConstruction.lean#L31) · [原书 1.11](../Tractatus-lines.md#111)

在同一组坐标上，两张表若逐项同真或同不真，便逐项取同一布尔值。

~~~text
∀(A : 𝒰) (w, u : A → 𝔹) . (∀(a : A) . w(a) = true ↔ u(a) = true) ⟶ (∀(a : A) . w(a) = u(a))
~~~

**范围**　包括两边都假的格子。取尽正项的范围与二值性已经给定。

### 2888

推论　[`varyOne`](../../PhilosophyLean/LanguageConstruction.lean#L23) · [原书 1.21](../Tractatus-lines.md#121)

坐标可判等时，给定任意赋值和一坐标，总能另给一赋值，只在这里反转。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (w : A → 𝔹) (a : A) . ∃(u : A → 𝔹) . u(a) ≠ w(a) ∧ (∀(x : A) . x ≠ a ⟶ u(x) = w(x))
~~~

**范围**　取全体布尔函数作世界，选项独立已体现在这个选择中。

## 对象一同出现的可能

[2.01–2.0141，参看 2.061](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=96>)

> Sind alle Gegenstände gegeben

可能的参与方式本就属于物。这里取两个有次序的位置，换一套编号检查对象的搭配，再看可否保持别的搭配不动而只改变这一项是否成立。

### 2889

推论　[`sameConfigurations`](../../PhilosophyLean/LanguageConstruction.lean#L1200) · [原书 2.0124](../Tractatus-lines.md#20124)

若两套方式可以互译，每个方向都保住每件物在左右位置的资格，则每一对物有没有共同获准的方式，两表同答。

~~~text
∀(O, K, J : 𝒰) (l, r : O → K → Prop) (l', r' : O → J → Prop) (f : K → J) (g : J → K) . (∀(x : O) (k : K) . (l(x, k) ⟶ l'(x, f(k))) ∧ (r(x, k) ⟶ r'(x, f(k)))) ⟶ (∀(x : O) (j : J) . (l'(x, j) ⟶ l(x, g(j))) ∧ (r'(x, j) ⟶ r(x, g(j)))) ⟶ (∀(p : O × O) . fits(l, r, p) ↔ fits(l', r', p))
~~~

**范围**　两次翻译可合并重复项，无须互逆。两项合得来是由共享方式规定的。

### 2890

概念与条件　[`canFlipExactly`](../../PhilosophyLean/LanguageConstruction.lean#L1210) · [原书 2.0124](../Tractatus-lines.md#20124)

坐标可判等，已取一张合规表。一对获准，当且仅当还存在另一张合规表，只有该对改了值。

~~~text
∀(O, K : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (w : O × O → 𝔹) . legal(l, r, w) ⟶ (∀(p : O × O) . fits(l, r, p) ↔ (∃(u : O × O → 𝔹) . legal(l, r, u) ∧ u(p) ≠ w(p) ∧ (∀(q : O × O) . q ≠ p ⟶ u(q) = w(q))))
~~~

**范围**　合规只禁止不获准者取真。若指定若干项不能同真，反向构造会受阻。

### 2891

反例　[`separatePossibilities`](../../PhilosophyLean/LanguageConstruction.lean#L1233) · [原书 2.0131](../Tractatus-lines.md#20131)

两项不得同真时，每项各有一次能真。第二项已真，就不能再把第一项从假改真。

~~~text
[ok : (𝔹 → 𝔹) → Prop ≔ λ(w : 𝔹 → 𝔹) . ¬(w(false) = true ∧ w(true) = true)] (∀(b : 𝔹) . ∃(w : 𝔹 → 𝔹) . ok(w) ∧ w(b) = true) ∧ ¬(∃(u : 𝔹 → 𝔹) . ok(u) ∧ u(false) ≠ false ∧ u(true) = true)
~~~

**范围**　说明各自可能和共同可能隔了一步。色斑的具体分析还得读 6.3751。

## 命题的意义与另一命题的真假

[2.0201–2.0212，另对英译本罗素导言 PDF 13](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> ob ein Satz Sinn hat

借导言把一个复合物假作分析的末端，设构成条件一旦失效它就无所指。须查明是哪一步使整句失去读数，再同 3.24 的描述相比。

### 2892

推论　[`dependentSenseFails`](../../PhilosophyLean/LanguageConstruction.lean#L40) · [原书 2.0211](../Tractatus-lines.md#20211)

若每一赋值下句子有义等价于条件式为真，且条件能落空，则不能在一切赋值下都有义。

~~~text
∀(A : 𝒰) (meaningful : (A → 𝔹) → Prop) (condition : Formula(A)) . (∀(w : A → 𝔹) . meaningful(w) ↔ Ground(condition, w)) ⟶ (∃(w : A → 𝔹) . ¬Ground(condition, w)) ⟶ ¬(∀(w : A → 𝔹) . meaningful(w))
~~~

**范围**　实际只用有义必须满足条件的方向。没有证明去掉实体就必有这样的依赖。

### 2893

概念与条件　[`senseDepends`](../../PhilosophyLean/LanguageConstruction.lean#L1267) · [原书 2.0211](../Tractatus-lines.md#20211)

左项靠 q 取得所指，右项没有条件，则在任一赋值下对子读得出布尔值恰当 q 真。

~~~text
∀(O, A, S : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (test : O → O → Formula(A)) (x, y : S) (q : Formula(A)) . req(x) = some(q) ⟶ req(y) = none ⟶ (∀(w : A → 𝔹) . (∃(b : 𝔹) . readPair(obj, req, test, x, y, w) = some(b)) ↔ Ground(q, w))
~~~

**范围**　读出假也算读得出。此处拿可评真假检验对意义的要求。

### 2894

推论　[`flipReference`](../../PhilosophyLean/LanguageConstruction.lean#L1276) · [原书 2.0211](../Tractatus-lines.md#20211)

让合规的一对 p 成为左项的条件，右项无条件。可只翻 p 保持合规，新旧两表恰一表能读出该句的真假。

~~~text
∀(O, K, S : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (w : O × O → 𝔹) . legal(l, r, w) ⟶ (∀(p : O × O) . fits(l, r, p) ⟶ (∀(obj : S → O) (req : S → Option(Formula(O × O))) (test : O → O → Formula(O × O)) (x, y : S) . req(x) = some(atom(p)) ⟶ req(y) = none ⟶ (∃(u : O × O → 𝔹) . legal(l, r, u) ∧ (∀(q : O × O) . q ≠ p ⟶ u(q) = w(q)) ∧ ((∃(b : 𝔹) . readPair(obj, req, test, x, y, u) = some(b)) ↔ ¬(∃(b : 𝔹) . readPair(obj, req, test, x, y, w) = some(b))))))
~~~

**范围**　用 2890 的逐项自由，关系所检验的内容未限定为 p。

### 2895

推论　[`noUnconditionalPicture`](../../PhilosophyLean/LanguageConstruction.lean#L1292) · [原书 2.0212](../Tractatus-lines.md#20212)

每个末端记号各靠一个可失败条件时，每一对记号都有读不出值的赋值。

~~~text
∀(O, A, S : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (test : O → O → Formula(A)) . (∀(s : S) . ∃(q : Formula(A)) . req(s) = some(q) ∧ (∃(w : A → 𝔹) . ¬Ground(q, w))) ⟶ (∀(x, y : S) . ∃(w : A → 𝔹) . readPair(obj, req, test, x, y, w) = none)
~~~

**范围**　给定记号后才找赋值。只找出左端落空的一次就够。

### 2896

反例　[`partialYetTwoValued`](../../PhilosophyLean/LanguageConstruction.lean#L1305) · [原书 2.0212](../Tractatus-lines.md#20212)

让同一原子管两个所指，另一原子管检验结果，能分别得到真、假和未取得读数。

~~~text
[read : (𝔹 → 𝔹) → Option(𝔹) ≔ readPair(λ(b : 𝔹) . b, λ(x : 𝔹) . some(atom(false)), λ(x, x′ : 𝔹) . atom(true), false, true)] (∃(w : 𝔹 → 𝔹) . read(w) = some(true)) ∧ (∃(u : 𝔹 → 𝔹) . read(u) = some(false)) ∧ (∃(v : 𝔹 → 𝔹) . read(v) = none)
~~~

**范围**　能找到一真一假两例，仍不足以保证处处能比较。第三种是缺值。

### 2897

推论　[`failedDescription`](../../PhilosophyLean/LanguageConstruction.lean#L1314) · [原书 2.0201](../Tractatus-lines.md#20201)

在句子里把 q 写成合取项，q 不真时整个合取为假。

~~~text
∀(A : 𝒰) (q, p : Formula(A)) (w : A → 𝔹) . ¬Ground(q, w) ⟶ eval(w, both(q, p)) = false
~~~

**范围**　与 3.24 所说的描述落空相合。含否定的句式要先定范围。

## 整幅真值表有没有空格

[2.0212，4.2、4.41](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=120>)

> Der Sinn des Satzes ist

先让已判定的格子保持原值，余处任填。问这些信息是否足以规定一个与各种可能性相合或不合的方式。再问逐个照搬直接指称的读数能否给出一张完整的表。

### 2898

概念与条件　[`uniqueCompletion`](../../PhilosophyLean/LanguageConstruction.lean#L1810) · [原书 2.0212](../Tractatus-lines.md#20212)

任意两种填法所得函数相同，当且仅当原来每处已有值。

~~~text
∀(O : 𝒰) (read : O → Option(𝔹)) . (∀(t, u : O → 𝔹) . Completes(read, t) ⟶ Completes(read, u) ⟶ t = u) ↔ (∀(w : O) . ∃(b : 𝔹) . read(w) = some(b))
~~~

**范围**　空格全填真或全填假就能见差别。没有要求任意一种填法可用句子表达。

### 2899

推论　[`noPartialTable`](../../PhilosophyLean/LanguageConstruction.lean#L1731) · [原书 2.0212](../Tractatus-lines.md#20212)

若每个末端记号各有可失效的构成条件，则给定两名，没有一张完全二值表能在所有赋值下原样给出它们的读数。

~~~text
∀(O, S, A : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (test : O → O → Formula(A)) . (∀(s : S) . ∃(q : Formula(A)) . req(s) = some(q) ∧ (∃(w : A → 𝔹) . ¬Ground(q, w))) ⟶ (∀(x, y : S) . ¬(∃(tab : (A → 𝔹) → 𝔹) . ∀(w : A → 𝔹) . readPair(obj, req, test, x, y, w) = some(tab(w))))
~~~

**范围**　这里要求处处读到表中值。2898 所说补全只须保留已判定的格子。

## 否定所指的「外面」

[3.42、4.0641，参照 2.0211、3.24](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=114>)

> logischen Ort

句子规定一个逻辑位置，否定凭这个位置来规定另一个位置。让缺值处照旧没有读数，只倒转真与假，就可比较否定的范围和整个空间中原句取真之处的补集。

### 2900

概念与条件　[`unrestrictedOutside`](../../PhilosophyLean/LanguageConstruction.lean#L5918) · [原书 3.42](../Tractatus-lines.md#342)

否定真在每一点都等于原句没读到真，当且仅当处处能判读。

~~~text
∀(W : 𝒰) (r : W → Option(𝔹)) . (∀(w : W) . negative(r, w) = some(true) ↔ r(w) ≠ some(true)) ↔ canJudge(r)
~~~

**范围**　没读到真含缺值。缺值处反转后也读不到真。

### 2901

概念与条件　[`relativeOutside`](../../PhilosophyLean/LanguageConstruction.lean#L5931) · [原书 3.42](../Tractatus-lines.md#342)

在任一点，否定真恰要求原句有读数且所得不为真。

~~~text
∀(W : 𝒰) (r : W → Option(𝔹)) (w : W) . negative(r, w) = some(true) ↔ (∃(b : 𝔹) . r(w) = some(b)) ∧ r(w) ≠ some(true)
~~~

**范围**　把外面限于有读数之处便无须预设完整性。哪种外面合原文还要看 3.42。

### 2902

概念与条件　[`pairCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L5942) · [原书 2.0211](../Tractatus-lines.md#20211)

在末端直接指称的二元读法里，处处能判断等价于两个位置各自总有供应。

~~~text
∀(S, A, O : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (testRel : O → O → Formula(A)) (x, y : S) . canJudge(readPair(obj, req, testRel, x, y)) ↔ alwaysSupplied(req(x)) ∧ alwaysSupplied(req(y))
~~~

**范围**　每项可无条件，也可有一个恒真的条件。这里没有处理可展开的描述。

### 2903

推论　[`contingentEnds`](../../PhilosophyLean/LanguageConstruction.lean#L5964) · [原书 3.42](../Tractatus-lines.md#342)

若所有被附加的条件各自可能落空，否定的真域是全空间补集，恰当两个位置都没有附加条件。

~~~text
∀(S, A, O : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (testRel : O → O → Formula(A)) (x, y : S) . (∀(i : S) (q : Formula(A)) . req(i) = some(q) ⟶ (∃(w : A → 𝔹) . ¬Ground(q, w))) ⟶ ((∀(w : A → 𝔹) . negative(readPair(obj, req, testRel, x, y), w) = some(true) ↔ readPair(obj, req, testRel, x, y, w) ≠ some(true)) ↔ req(x) = none ∧ req(y) = none)
~~~

**范围**　要据此排去一切复合物，尚须说明复合物都依赖这种条件。

## 现实和设想中的世界所共有的形式

[2.022–2.023、2.0271](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> eine Form

想得再不同的世界也与现实有某种形式相同。逐个世界各有一处相同与有一张各世界通行的表涉及不同的量词次序。表的共同与对象的共同也要分别检查。

### 2904

反例　[`movingReference`](../../PhilosophyLean/LanguageConstruction.lean#L5978) · [原书 2.0271](../Tractatus-lines.md#20271)

两个真值组成的所指可随赋值变，取其首项仍处处读到第一原子的真值。换用固定的一对并附加永真的条件，也能处处判读。

~~~text
[name : (𝔹 → 𝔹) → 𝔹 × 𝔹 ≔ λ(w : 𝔹 → 𝔹) . ⟨w(false), w(true)⟩] [r : (𝔹 → 𝔹) → Option(𝔹) ≔ λ(w : 𝔹 → 𝔹) . some(π₁(name(w)))] canJudge(r) ∧ (∃(u, v : 𝔹 → 𝔹) . name(u) ≠ name(v)) ∧ (∀(w : 𝔹 → 𝔹) . r(w) = some(eval(w, atom(false)))) ∧ canJudge(readPair(λ(x : 𝟙) . ⟨false, true⟩, λ(x : 𝟙) . some(disj(atom(false), neg(atom(false)))), λ(x, x′ : 𝔹 × 𝔹) . atom(true), ⋆, ⋆))
~~~

**范围**　前者动所指，后者动所需条件的写法。仅凭能判读筛不掉它们。

### 2905

反例　[`sharedInPairs`](../../PhilosophyLean/LanguageConstruction.lean#L8141) · [原书 2.022](../Tractatus-lines.md#2022)

取三个世界和三种形式。每个世界恰少一种与自己同号的形式，则每两个世界都有共同形式，却没有一种形式三处共有。

~~~text
[has : Fin(3) → Fin(3) → Prop ≔ λ(w, f : Fin(3)) . w ≠ f] (∀(w, v : Fin(3)) . ∃(f : Fin(3)) . has(w, f) ∧ has(v, f)) ∧ ¬(∃(f : Fin(3)) . ∀(w : Fin(3)) . has(w, f))
~~~

**范围**　只在形式可当若干并有的方面讲时才切题。

### 2906

推论　[`oneCatalogue`](../../PhilosophyLean/LanguageConstruction.lean#L8155) · [原书 2.022](../Tractatus-lines.md#2022)

若各世界与现实各有共有形式，且现实的诸形式准许的各项一致，可选一个现实形式，每世界都有一个形式与它逐项相合。

~~~text
∀(W, F, A : 𝒰) (has : W → F → Prop) (permits : F → A → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . has(actual, f) ∧ has(w, f)) ⟶ (∀(f, g : F) . has(actual, f) ⟶ has(actual, g) ⟶ (∀(a : A) . permits(f, a) ↔ permits(g, a))) ⟶ (∃(f : F) . has(actual, f) ∧ (∀(w : W) . ∃(g : F) . has(w, g) ∧ (∀(a : A) . permits(f, a) ↔ permits(g, a))))
~~~

**范围**　结论给共同内容，不要求各处有同一个形式记号。

## 从可能的结合辨认对象

[2.01、2.011、2.0141，接 2.023、2.033](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>)

> Bestandteil eines Sachverhaltes

从可有的结合读回作为成分的物。先让表只收对象，又要求对象都能进入某种结合。把二元结合设成足够的试验场，再换表看对象对应到什么程度。

### 2907

概念与条件　[`recoverDomain`](../../PhilosophyLean/LanguageConstruction.lean#L8177) · [原书 2.011](../Tractatus-lines.md#2011)

某物在对象域内，等价于它出现在可能配对的某个端点。

~~~text
∀(O : 𝒰) (d : Field(O)) (o : O) . present(d, o) ↔ incident(possible(d), o)
~~~

**范围**　域的两个条件合用，不要求该对已经成立。

### 2908

反例　[`unusedObject`](../../PhilosophyLean/LanguageConstruction.lean#L8262) · [原书 2.011](../Tractatus-lines.md#2011)

唯一许可的对是零配零。原域的物都能参与，两域都承认端点，第二域却多一永远不用的物。

~~~text
[occursIn : 𝔹 × 𝔹 → Prop ≔ λ(p : 𝔹 × 𝔹) . p = ⟨false, false⟩] [present : 𝔹 → 𝔹 → Prop ≔ λ(w, x : 𝔹) . x = false ∨ w = true] (∀(w : 𝔹) (p : 𝔹 × 𝔹) . occursIn(p) ⟶ present(w, π₁(p)) ∧ present(w, π₂(p))) ∧ (∀(o : 𝔹) . present(false, o) ⟶ incident(occursIn, o)) ∧ (present(true, true) ∧ ¬present(false, true)) ∧ ¬incident(occursIn, true)
~~~

**范围**　撤掉参与要求，配对表可以不动而对象域改变。

### 2909

推论　[`domainTransfer`](../../PhilosophyLean/LanguageConstruction.lean#L8184) · [原书 2.023](../Tractatus-lines.md#2023)

满射若在两个方向保住每一对的可能性，则原项在域内当且仅当译项在新域内。

~~~text
∀(O, P : 𝒰) (d : Field(O)) (e : Field(P)) (f : O → P) . (∀(b : P) . ∃(a : O) . f(a) = b) ⟶ (∀(x, y : O) . possible(d, ⟨x, y⟩) ↔ possible(e, ⟨f(x), f(y)⟩)) ⟶ (∀(o : O) . present(d, o) ↔ present(e, f(o)))
~~~

**范围**　从新域返回需要为搭档找原像。并未要求翻译单射。

### 2910

推论　[`fixedDomain`](../../PhilosophyLean/LanguageConstruction.lean#L8203) · [原书 2.023](../Tractatus-lines.md#2023)

在固定对象坐标下，若各世界允许的每一对都与现实相同，则各世界对象域逐项一样。

~~~text
∀(W, O : 𝒰) (d : W → Field(O)) (actual : W) . (∀(w : W) (p : O × O) . possible(d(actual), p) ↔ possible(d(w), p)) ⟶ (∀(u, v : W) (o : O) . present(d(u), o) ↔ present(d(v), o))
~~~

**范围**　用到 2907。给表头固定所指本身已是一项承诺。

### 2911

推论　[`catalogueObjects`](../../PhilosophyLean/LanguageConstruction.lean#L8211) · [原书 2.023](../Tractatus-lines.md#2023)

若各世界分别与现实共有某形式，且每个自有形式都精确列出当地所有可能对，则有一现实形式列出各地的可能对，各地对象域亦相同。

~~~text
∀(W, F, O : 𝒰) (d : W → Field(O)) (has : W → F → Prop) (permits : F → O × O → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . has(actual, f) ∧ has(w, f)) ⟶ (∀(w : W) (f : F) . has(w, f) ⟶ (∀(p : O × O) . permits(f, p) ↔ possible(d(w), p))) ⟶ (∃(f : F) . has(actual, f) ∧ (∀(w : W) (p : O × O) . permits(f, p) ↔ possible(d(w), p))) ∧ (∀(u, v : W) (o : O) . present(d(u), o) ↔ present(d(v), o))
~~~

**范围**　比较的是同一张带对象坐标的表。

### 2912

反例　[`shapeWithoutSharedObjects`](../../PhilosophyLean/LanguageConstruction.lean#L8240) · [原书 2.023](../Tractatus-lines.md#2023)

两套标签互换两次复原，换标签保存可能对，也保存入域资格。没有一个未换标签的物同时在两域内。

~~~text
(∀(o : 𝔹 × 𝔹) . changeTag(changeTag(o)) = o) ∧ (∀(a, b : 𝔹 × 𝔹) . possible(taggedField(false), ⟨a, b⟩) ↔ possible(taggedField(true), ⟨changeTag(a), changeTag(b)⟩)) ∧ (∀(o : 𝔹 × 𝔹) . present(taggedField(false), o) ↔ present(taggedField(true), changeTag(o))) ∧ ¬(∃(o : 𝔹 × 𝔹) . present(taggedField(false), o) ∧ present(taggedField(true), o))
~~~

**范围**　能互译到同样的结构还容得下两个不相交的域。

### 2913

例证　[`variableConfiguration`](../../PhilosophyLean/LanguageConstruction.lean#L8314) · [原书 2.0231](../Tractatus-lines.md#20231)

对象可判等，给定可行的对与合规表，可以只改变这一对的真假。把该项同自身否定作析取，所得前后相等。

~~~text
∀(K, O : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (p : O × O) . fits(l, r, p) ⟶ (∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ (∃(v : O × O → 𝔹) . legal(l, r, v) ∧ (∀(q : O × O) . q ≠ p ⟶ v(q) = w(q)) ∧ v(p) ≠ w(p) ∧ (v(p) ∨ᵦ notᵦ(v(p))) = (w(p) ∨ᵦ notᵦ(w(p)))))
~~~

**范围**　一个配置变动，含它的表达式未必随之改变。没有把一项指定为颜色。

## 逻辑形式相同的对象与单称描述

[2.0233–2.02331，对读 5.5302](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> durch eine Beschreibung

撇开外在性质，两个相同逻辑形式的对象只余下两者有别。现在试着用特征描述单独挑出一个。能同时查看多少特征改变了结果，也要留意描述与当场指出的距离。

### 2914

推论　[`twinBarrier`](../../PhilosophyLean/LanguageConstruction.lean#L1631) · [原书 2.0233](../Tractatus-lines.md#20233)

另一对象有别却在所有给定特征上同值，则任何由这些特征组成的有限真值公式都不能只选中前者。

~~~text
∀(O, I : 𝒰) (f : O → I → 𝔹) (a, b : O) . b ≠ a ⟶ (∀(i : I) . f(a, i) = f(b, i)) ⟶ (∀(p : Formula(I)) . ¬Singles(λ(x : O) . Ground(p, f(x)), a))
~~~

**范围**　对形式相同与否没有另作测试，关键在可用特征全同。

### 2915

概念与条件　[`allMarks`](../../PhilosophyLean/LanguageConstruction.lean#L1640) · [原书 2.02331](../Tractatus-lines.md#202331)

容许对整套特征作任意判定时，能只挑出甲，当且仅当凡特征与甲逐项同者就是甲。

~~~text
∀(O, I : 𝒰) (f : O → I → 𝔹) (a : O) . (∃(P : (I → 𝔹) → Prop) . Singles(λ(x : O) . P(f(x)), a)) ↔ (∀(b : O) . (∀(i : I) . f(b, i) = f(a, i)) ⟶ b = a)
~~~

**范围**　一种足够的判定是要求全表同值，它可能一次涉及无穷多项。

### 2916

辅助引理　[`bounded`](../../PhilosophyLean/LanguageConstruction.lean#L1649) · [原书 2.02331](../Tractatus-lines.md#202331)

每个以自然数编号特征的有限公式都有一个上界，任意两表在界下相同就给这公式同值。

~~~text
∀(p : Formula(ℕ)) . ∃(n : ℕ) . ∀(u, v : ℕ → 𝔹) . (∀(i : ℕ) . i < n ⟶ u(i) = v(i)) ⟶ eval(u, p) = eval(v, p)
~~~

**范围**　先看公式后给界，界与具体两表无关。

### 2917

反例　[`uniqueButNoFiniteDescription`](../../PhilosophyLean/LanguageConstruction.lean#L1670) · [原书 2.02331](../Tractatus-lines.md#202331)

特设一件具有全部特征，其余第 n 件只缺第 n 项。看全表能挑出这件，任何有限真值公式都挑不出来。

~~~text
Singles(λ(x : Option(ℕ)) . ∀(i : ℕ) . marks(x, i) = true, none) ∧ (∀(p : Formula(ℕ)) . ¬Singles(λ(x : Option(ℕ)) . Ground(p, marks(x)), none))
~~~

**范围**　把所有特征当作量词范围会改变句法条件。

## 独立于实情的存立

[2.021、2.024、2.0271](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=98>)

> unabhängig von dem was der Fall ist

设复合物的存立依赖某种可以改变的条件。以下分别检查每个复合物都有一项不可少的条件与所有条件能够同时失效的要求。

### 2918

推论　[`unchangingItem`](../../PhilosophyLean/LanguageConstruction.lean#L8285) · [原书 2.024](../Tractatus-lines.md#2024)

若每个复合物都须有某个特定配置实际成立，那么一切合规世界中皆有的项不能是这种复合物。

~~~text
∀(K, O, A : 𝒰) (l, r : O → K → Prop) (existsAt : A → (O × O → 𝔹) → Prop) (complex : A → Prop) . (∀(a : A) . complex(a) ⟶ (∃(p : O × O) . ∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ existsAt(a, w) ⟶ w(p) = true)) ⟶ (∀(a : A) . (∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ existsAt(a, w)) ⟶ ¬complex(a))
~~~

**范围**　用到所有配置都不成立也合规。

### 2919

推论　[`separateFailure`](../../PhilosophyLean/LanguageConstruction.lean#L8295) · [原书 2.024](../Tractatus-lines.md#2024)

只要每一项条件各有落空的许可世界，处处存在就不可能要求某一项在所有许可世界中随之成立。

~~~text
∀(W, A : 𝒰) (world : W → Prop) (occurs : W → A → Prop) . (∀(a : A) . ∃(w : W) . world(w) ∧ ¬occurs(w, a)) ⟶ (∀(existsAt : W → Prop) . (∀(w : W) . world(w) ⟶ existsAt(w)) ⟶ ¬(∃(a : A) . ∀(w : W) . world(w) ⟶ existsAt(w) ⟶ occurs(w, a)))
~~~

**范围**　不需要共同落空的世界。要谈简单性，还须从复合推出对确定条件的依赖。

### 2920

反例　[`alternativeConstructions`](../../PhilosophyLean/LanguageConstruction.lean#L8303) · [原书 2.024](../Tractatus-lines.md#2024)

两种情形分别只有一个不同的条件满足。每个条件能失败，处处总有某条件满足，没有某条件处处满足。

~~~text
[component : 𝔹 → 𝔹 → Prop ≔ λ(w, a : 𝔹) . w = a] (∀(a : 𝔹) . ∃(w : 𝔹) . ¬component(w, a)) ∧ (∀(w : 𝔹) . ∃(a : 𝔹) . component(w, a)) ∧ ¬(∃(a : 𝔹) . ∀(w : 𝔹) . component(w, a))
~~~

**范围**　若承认对象可由不同途径构成，还要交代跨途径认作同一的根据。

## 事态的独立和可能范围

[2.04–2.063，重读 1.21](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=98>)

> von einander unabhängig

否定事实关乎可能却不成立的事态。先固定全部肯定事实，另换可能的范围。再在同一范围内比较逐项可变、两项间无推断和无限多项的任意组合。

### 2921

概念与条件　[`negativeFromPositive`](../../PhilosophyLean/LanguageConstruction.lean#L8325) · [原书 2.05](../Tractatus-lines.md#205)

两边成立的项目逐一相同，各自成立者都可能。此时否定事实完全相同，当且仅当可能范围完全相同。

~~~text
∀(A : 𝒰) (r, s : A → Prop) (w, v : A → 𝔹) . (∀(a : A) . w(a) = true ↔ v(a) = true) ⟶ (∀(a : A) . w(a) = true ⟶ r(a)) ⟶ (∀(a : A) . v(a) = true ⟶ s(a)) ⟶ ((∀(p : A) . negativeFact(r, w, p) ↔ negativeFact(s, v, p)) ↔ (∀(p : A) . r(p) ↔ s(p)))
~~~

**范围**　若一边独有某可能，它不能已成立，便给出只有那边有的否定事实。

### 2922

推论　[`anyTwo`](../../PhilosophyLean/LanguageConstruction.lean#L8345) · [原书 2.062](../Tractatus-lines.md#2062)

有至少一个合规世界，且任一合规世界都可逐项独立翻转，则任意两个异项的任意指定值都能在某合规世界实现。

~~~text
∀(A : 𝒰) (ok : (A → 𝔹) → Prop) . (∃(w : A → 𝔹) . ok(w)) ⟶ independentSteps(ok) ⟶ (∀(a, b : A) . a ≠ b ⟶ (∀(i, j : 𝔹) . ∃(w : A → 𝔹) . ok(w) ∧ w(a) = i ∧ w(b) = j))
~~~

**范围**　先定一项，再改另一项而保持已定者。

### 2923

反例　[`pairwiseOnly`](../../PhilosophyLean/LanguageConstruction.lean#L8365) · [原书 2.062](../Tractatus-lines.md#2062)

第三项取前两项的异或。任意两项都能任配，却不能保证单改一项其余不动。

~~~text
[ok : (Option(𝔹) → 𝔹) → Prop ≔ λ(w : Option(𝔹) → 𝔹) . ∃(x, y : 𝔹) . w = triple(x, y)] (∀(a, b : Option(𝔹)) . a ≠ b ⟶ (∀(i, j : 𝔹) . ∃(w : Option(𝔹) → 𝔹) . ok(w) ∧ w(a) = i ∧ w(b) = j)) ∧ ¬independentSteps(ok)
~~~

**范围**　另外两项合起来能作出一项单独作不出的推断。

### 2924

反例　[`finiteChanges`](../../PhilosophyLean/LanguageConstruction.lean#L8395) · [原书 1.21](../Tractatus-lines.md#121)

只许最终全假的无限序列时，能单改每项，也能任定任意有限开头，却没有全真的序列。

~~~text
independentSteps(boundedFacts) ∧ (∀(n : ℕ) (v : ℕ → 𝔹) . ∃(w : ℕ → 𝔹) . boundedFacts(w) ∧ (∀(m : ℕ) . m < n ⟶ w(m) = v(m))) ∧ ¬boundedFacts(λ(x : ℕ) . true)
~~~

**范围**　从单改和有限次重做走到无穷同时实现还缺条件。

## 图像要素与事物的配属

[2.1–2.161，接 2.201–2.225](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=99>)

> die abbildende Beziehung

把尺贴到所量的东西上，真正接触它的只是刻线最外面的点。2.1513 将配属关系也算进图中。固定位置和标记，先换配属，再看配好后有无可能相合。

### 2925

例证　[`pictureBipolar`](../../PhilosophyLean/LanguageConstruction.lean#L61) · [原书 2.21](../Tractatus-lines.md#221)

名字指派和两位置固定，所画的那个有序对作为原子，有使它真的世界，也有使它假的世界。

~~~text
∀(O, S : 𝒰) (name : S → O) (sign : S × S) . (∃(w : O × O → 𝔹) . Ground(atom(pairMap(name, sign)), w)) ∧ (∃(w : O × O → 𝔹) . ¬Ground(atom(pairMap(name, sign)), w))
~~~

**范围**　这里所有赋值都可取，两例由全真和全假表提供。

### 2926

例证　[`changeOfProjection`](../../PhilosophyLean/LanguageConstruction.lean#L8497) · [原书 2.1513](../Tractatus-lines.md#21513)

两处要求一假一真，原配属同现实合，交换配属后不合却仍有可能合。若两处并到同一对，便永远不能合。

~~~text
[π : 𝔹 → 𝔹 × 𝔹 ≔ λ(b : 𝔹) . ⟨false, b⟩] [ρ : 𝔹 → 𝔹 × 𝔹 ≔ λ(b : 𝔹) . ⟨false, notᵦ(b)⟩] [σ : 𝔹 → 𝔹 × 𝔹 ≔ λ(x : 𝔹) . ⟨false, false⟩] [actual : 𝔹 × 𝔹 → 𝔹 ≔ λ(p : 𝔹 × 𝔹) . π₂(p)] (matchesAt(π, id, actual) ∧ ¬matchesAt(ρ, id, actual)) ∧ (∃(w : 𝔹 × 𝔹 → 𝔹) . matchesAt(ρ, id, w)) ∧ ¬(∃(w : 𝔹 × 𝔹 → 𝔹) . matchesAt(σ, id, w))
~~~

**范围**　换配属已换了形成图像的关系。

### 2927

概念与条件　[`possiblePicture`](../../PhilosophyLean/LanguageConstruction.lean#L8420) · [原书 2.202](../Tractatus-lines.md#2202)

有相合的合法世界，恰要求落到同一对上的标记彼此一致，且凡标真的对都获准。

~~~text
∀(K, O, I : 𝒰) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∃(w : O × O → 𝔹) . legal(l, r, w) ∧ matchesAt(π, mark, w)) ↔ coherent(π, mark) ∧ (∀(i : I) . mark(i) = true ⟶ fits(l, r, π(i)))
~~~

**范围**　只把有肯定要求的配置置真即可。构造用经典判定，未要求标假的位置本身可能。

### 2928

反例　[`impossibleNegative`](../../PhilosophyLean/LanguageConstruction.lean#L8443) · [原书 2.203](../Tractatus-lines.md#2203)

全不许结合仍有合法世界。唯一候选对不可能，而给它标假在每个合法世界都相合。

~~~text
[reject : 𝟙 → 𝟙 → Prop ≔ λ(x, x′ : 𝟙) . ⊥] [π : 𝟙 → 𝟙 × 𝟙 ≔ λ(x : 𝟙) . ⟨⋆, ⋆⟩] (∃(w : 𝟙 × 𝟙 → 𝔹) . legal(reject, reject, w)) ∧ ¬fits(reject, reject, π(⋆)) ∧ (∀(w : 𝟙 × 𝟙 → 𝔹) . legal(reject, reject, w) ⟶ matchesAt(π, λ(x : 𝟙) . false, w))
~~~

**范围**　若以有相合者为图像合式的全部条件，就会放过这样的记号。

## 比较所需的读数

[2.222–2.225、3–3.05](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=101>)

> mit der Wirklichkeit vergleichen

判断这幅图画得对同凭全部真思想给出世界图景，要求资料覆盖的范围不同。模型把前者落到一幅图实际涉及的各处，把后者铺到一切可行的搭配。

### 2929

概念与条件　[`twoComparisons`](../../PhilosophyLean/LanguageConstruction.lean#L8459) · [原书 2.21](../Tractatus-lines.md#221)

对象可判等，所有投射位置都可行。给定一位置，要求一致当且仅当有一合一不合两合法世界，在该位置投到的对以外处处相等。

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l, r, π(i))) ⟶ (∀(i : I) . coherent(π, mark) ↔ (∃(w, v : O × O → 𝔹) . legal(l, r, w) ∧ legal(l, r, v) ∧ matchesAt(π, mark, w) ∧ ¬matchesAt(π, mark, v) ∧ (∀(q : O × O) . q ≠ π(i) ⟶ v(q) = w(q))))
~~~

**范围**　至少要能指定一个位置。只在其余位置一致的意义下比较两世界。

### 2930

概念与条件　[`comparisonNeeded`](../../PhilosophyLean/LanguageConstruction.lean#L8479) · [原书 2.223](../Tractatus-lines.md#2223)

设对象可判等，每个投射到的有序对都获准，落在同一对上的标记一致。这幅图的真假由所见各对的读数决定，当且仅当投射到的每一对都可见。

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l, r, π(i))) ⟶ coherent(π, mark) ⟶ (∀(seen : O × O → Prop) . sufficient(l, r, π, mark, seen) ↔ (∀(i : I) . seen(π(i))))
~~~

**范围**　可判等且搭配独立。资料够决定答案不等于有逐项查完无限表的程序。

### 2931

概念与条件　[`truePictures`](../../PhilosophyLean/LanguageConstruction.lean#L8511) · [原书 3.01](../Tractatus-lines.md#301)

对象可判等时，所有单项图像中哪些为真能定全体合规读数，等价于每个获准的对都至少有一幅这样的图。

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) . (∀(w, v : O × O → 𝔹) . legal(l, r, w) ⟶ legal(l, r, v) ⟶ (∀(i : I) . w(π(i)) = true ↔ v(π(i)) = true) ⟶ (∀(p : O × O) . w(p) = v(p))) ↔ (∀(p : O × O) . fits(l, r, p) ⟶ (∃(i : I) . π(i) = p))
~~~

**范围**　3.01 说一切真思想。这里给思想选了单项肯定的特例。

### 2932

推论　[`againstLaw`](../../PhilosophyLean/LanguageConstruction.lean#L8537) · [原书 3.0321](../Tractatus-lines.md#30321)

给定违反某定律却合规的世界，可对每一许可位置逐项标出它的状况。图同它吻合，与每个守律的合规世界都不吻合。

~~~text
∀(K, O : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (law : (O × O → 𝔹) → Prop) (u : O × O → 𝔹) . legal(l, r, u) ⟶ ¬law(u) ⟶ ([π : {p : O × O | fits(l, r, p)} → O × O ≔ λ(p : {p : O × O | fits(l, r, p)}) . val(p)] ∃(mark : {p : O × O | fits(l, r, p)} → 𝔹) . matchesAt(π, mark, u) ∧ (∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ law(w) ⟶ ¬matchesAt(π, mark, w)))
~~~

**范围**　需要确有这种世界。几何与物理之分仅由两层限制模拟。

## 从印成一行的字到有次序的表达

[3.12–3.1432、3.21](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=102>)

> Das Satzzeichen ist eine Tatsache

桌、椅、书怎样摆放，承担了光给一个名字集合做不到的事。先让位置改变，再看记录方式能否保存这种改变。

### 2933

例证　[`orderingMatters`](../../PhilosophyLean/LanguageConstruction.lean#L67) · [原书 3.1432](../Tractatus-lines.md#31432)

存在一种赋值，使零在前一在后的对成立，倒过来就不成立。

~~~text
∃(w : 𝔹 × 𝔹 → 𝔹) . Ground(atom(⟨false, true⟩), w) ∧ ¬Ground(atom(⟨true, false⟩), w)
~~~

**范围**　只需一个有方向的例子。没有预设一切关系都区分次序。

### 2934

反例　[`orderLost`](../../PhilosophyLean/LanguageConstruction.lean#L9073) · [原书 3.141](../Tractatus-lines.md#3141)

两音只记是否出现过高音，不能由此唯一读回原来的有序音对。

~~~text
¬readable(λ(p : 𝔹 × 𝔹) . π₁(p) ∨ᵦ π₂(p), id)
~~~

**范围**　高低、低高都答有。3.141 的乐句比方在此只取音序。

### 2935

推论　[`projectionTruth`](../../PhilosophyLean/LanguageConstruction.lean#L81) · [原书 3.21](../Tractatus-lines.md#321)

按 f 翻译每个原子，若两边赋值在对应原子上相等，则每个式子翻译前后同值。

~~~text
∀(A, B : 𝒰) (f : A → B) (w : B → 𝔹) (v : A → 𝔹) . (∀(a : A) . w(f(a)) = v(a)) ⟶ (∀(p : Formula(A)) . eval(w, recode(f, p)) = eval(v, p))
~~~

**范围**　真值归纳不要求 f 可逆，也没有检验图中对象是否选对。

## 复合物与描述落空

[3.23–3.24，参 2.0201](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>)

> einfach falsch

复合物可由描述给出，描述有对错，又可用定义缩写。用合取写出描述成立这一项，试读否定落在何处。

### 2936

校读　[`scopeOfFailure`](../../PhilosophyLean/LanguageConstruction.lean#L8820) · [原书 3.24](../Tractatus-lines.md#324)

若描述条件 q 为假，则「并非 q 且 p 两者都成立」为真，而「q 成立且 p 不成立」为假。

~~~text
∀(A : 𝒰) (q, p : Formula(A)) (w : A → 𝔹) . ¬Ground(q, w) ⟶ Ground(neg(both(q, p)), w) ∧ ¬Ground(both(q, neg(p)), w)
~~~

**范围**　3.24 说简单地为假，不能省略全句与句中否定的范围区别。

## 每层有说明，全部意义的确定

[3.23–3.25，4.221–4.2211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=120>)

> unendlich komplex

4.2211 设想无限复杂的世界仍然有对象和事态。试把每层的要求写成这一项为真且以后继续满足，检查逐层交代同固定整条读法的关系。

### 2937

概念与条件　[`tailStep`](../../PhilosophyLean/LanguageConstruction.lean#L1692) · [原书 3.23](../Tractatus-lines.md#323)

从 n 起全真等价于第 n 项真并且从下一项起全真。

~~~text
∀(w : ℕ → 𝔹) (n : ℕ) . tailTruth(w, n) ↔ w(n) = true ∧ tailTruth(w, n + 1)
~~~

**范围**　把已选定的全称条件展开一次。

### 2938

推论　[`greatestReading`](../../PhilosophyLean/LanguageConstruction.lean#L1702) · [原书 3.23](../Tractatus-lines.md#323)

任一读法若处处满足本项为真且下一层成立的递推等价，则它在 n 成立会使从 n 起全真。

~~~text
∀(w : ℕ → 𝔹) (s : ℕ → Prop) . (∀(n : ℕ) . s(n) ↔ w(n) = true ∧ s(n + 1)) ⟶ (∀(n : ℕ) . s(n) ⟶ tailTruth(w, n))
~~~

**范围**　结合上项给出按逐点蕴涵比较时最大的解。

### 2939

反例　[`localAmbiguity`](../../PhilosophyLean/LanguageConstruction.lean#L1713) · [原书 3.23](../Tractatus-lines.md#323)

每项都真时，可以各层都判不成立，递推仍满足。全称读法却在起点成立。

~~~text
∃(s : ℕ → Prop) . (∀(n : ℕ) . s(n) ↔ true = true ∧ s(n + 1)) ∧ ¬s(0) ∧ tailTruth(λ(x : ℕ) . true, 0)
~~~

**范围**　逐步规则尚未选定最大解。

### 2940

推论　[`noFiniteExpansion`](../../PhilosophyLean/LanguageConstruction.lean#L1718) · [原书 3.23](../Tractatus-lines.md#323)

没有一个有限真值式能在所有赋值下恰好表示从零起全真。

~~~text
∀(p : Formula(ℕ)) . ¬(∀(w : ℕ → 𝔹) . Ground(p, w) ↔ tailTruth(w, 0))
~~~

**范围**　任一有限式总有看不到的项。对象仍逐项可给，分歧在表达能力。

## 分析终点和沿途的读法

[3.25–3.261，参 4.2211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>)

> eine und nur eine vollständige Analyse

同一分解给出的读法是否唯一，与允许几条不同的分解，是两件要查的事。先固定直接成分关系。在关系上可作良基归纳，便能追到不用再分的项。

### 2941

推论　[`terminalBelow`](../../PhilosophyLean/LanguageConstruction.lean#L5997) · [原书 3.25](../Tractatus-lines.md#325)

若直接成分关系良基，从每个项都可经零次或多次下行到一个没有直接成分的项。

~~~text
∀(S : 𝒰) (part : S → S → Prop) . WellFounded(part) ⟶ (∀(a : S) . ∃(b : S) . Below(part, b, a) ∧ ¬(∃(c : S) . part(c, b)))
~~~

**范围**　这条存在结论容许一层有无穷多项。

### 2942

推论　[`readingUnique`](../../PhilosophyLean/LanguageConstruction.lean#L6007) · [原书 3.25](../Tractatus-lines.md#325)

在既定良基分解下，若每处都有直接成分读法相同便使该处读法相同的规则，两份读法就处处相同。

~~~text
∀(S, B : 𝒰) (part : S → S → Prop) . WellFounded(part) ⟶ (∀(u, v : S → B) . (∀(s : S) . (∀(t : S) . part(t, s) ⟶ u(t) = v(t)) ⟶ u(s) = v(s)) ⟶ (∀(s : S) . u(s) = v(s)))
~~~

**范围**　对末项，前件空真，已要求两读法一致。没有证明两种分解相同。

### 2943

反例　[`endlessDeferral`](../../PhilosophyLean/LanguageConstruction.lean#L6012) · [原书 3.25](../Tractatus-lines.md#325)

让每层只交给下一层，每层都有下项，关系不良基，恒真和恒假都逐层满足相等而处处有别。

~~~text
[part : ℕ → ℕ → Prop ≔ λ(t, s : ℕ) . t = s + 1] (∀(s : ℕ) . ∃(t : ℕ) . part(t, s)) ∧ ¬WellFounded(part) ∧ (∃(u, v : ℕ → 𝔹) . (∀(s : ℕ) . u(s) = u(s + 1)) ∧ (∀(s : ℕ) . v(s) = v(s + 1)) ∧ (∀(s : ℕ) . u(s) ≠ v(s)))
~~~

**范围**　这一例没有独立的原子条件来限定答案。

## 同一处有几条展开路径

[3.25，参 3.3442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>)

> eine und nur eine vollständige Analyse

现把一步解释为任选一处展开。完全分析暂按能到达且不能再展开的结果计。检验两条路能否续到同一处，得把存在终点与终点一致分别放回条件。

### 2944

辅助引理　[`concatenate`](../../PhilosophyLean/LanguageConstruction.lean#L8562) · [原书 3.25](../Tractatus-lines.md#325)

能从丙到乙，又能从乙到甲，就能从丙到甲。

~~~text
∀(S : 𝒰) (r : S → S → Prop) (a, b, c : S) . Below(r, a, b) ⟶ Below(r, b, c) ⟶ Below(r, a, c)
~~~

**范围**　路径含零步。Lean 的关系把结果放前。

### 2945

推论　[`necessaryJoin`](../../PhilosophyLean/LanguageConstruction.lean#L8569) · [原书 3.25](../Tractatus-lines.md#325)

若每一起点都有且只有一个终点，则从它分出的任意两种第一步都可继续走到一起。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . uniqueAnalysis(r) ⟶ localJoin(r)
~~~

**范围**　可从各新起点找终点。未要求任走的一条路都停止。

### 2946

推论　[`joiningSuffices`](../../PhilosophyLean/LanguageConstruction.lean#L8579) · [原书 3.25](../Tractatus-lines.md#325)

若展开良基，每对第一步都能再汇合，则每一起点有唯一终点。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . WellFounded(r) ⟶ localJoin(r) ⟶ uniqueAnalysis(r)
~~~

**范围**　沿公共后继找到终点，再用两侧的归纳结论。

### 2947

概念与条件　[`exactCondition`](../../PhilosophyLean/LanguageConstruction.lean#L8603) · [原书 3.25](../Tractatus-lines.md#325)

对良基展开，终点存在且唯一等价于每个一步分岔可汇合。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . WellFounded(r) ⟶ (uniqueAnalysis(r) ↔ localJoin(r))
~~~

**范围**　3.3442 限制随句任意分解。汇合条件是这里给出的具体读法。

### 2948

反例　[`twoObstructions`](../../PhilosophyLean/LanguageConstruction.lean#L8609) · [原书 3.25](../Tractatus-lines.md#325)

从二只能走到零或一，步步下降却有两个终点。每次向下一自然数走，第一步无冲突却没有终点。

~~~text
[fork : ℕ → ℕ → Prop ≔ λ(x, s : ℕ) . s = 2 ∧ x < 2] [next : ℕ → ℕ → Prop ≔ λ(x, s : ℕ) . x = s + 1] (WellFounded(fork) ∧ ¬uniqueAnalysis(fork)) ∧ localJoin(next) ∧ ¬uniqueAnalysis(next)
~~~

**范围**　两例各撤去一项条件。数在这里只标记表达式。

## 定义表中同一记号的不同入口

[3.26–3.261、3.343–3.3442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>)

> durch keine Definition weiter zu zergliedern

把句中位置和分组保留成有序二叉树。每步由定义表放开其中一个叶位。原记号由无从继续放开来识别，到底指什么则要另配。

### 2949

辅助引理　[`expansionEnds`](../../PhilosophyLean/LanguageConstruction.lean#L8648) · [原书 3.26](../Tractatus-lines.md#326)

给记号配自然数权重。若每次照定义展开后各叶总重严格减少，则任意位置的展开关系良基。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (cost : S → ℕ) . (∀(s : S) (t : Phrase(S)) . book(s, t) ⟶ remaining(cost, t) < cost(s)) ⟶ WellFounded(Expand(book))
~~~

**范围**　依赖有穷树。4.2211 另谈无穷复杂。

### 2950

概念与条件　[`noDefinition`](../../PhilosophyLean/LanguageConstruction.lean#L8663) · [原书 3.26](../Tractatus-lines.md#326)

不能做任何一步展开，等价于每个叶位所写的记号都没有可用定义。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (x : Phrase(S)) . ¬(∃(t : Phrase(S)) . Expand(book, t, x)) ↔ primitiveLeaves(book, x)
~~~

**范围**　叶位规定了哪些片段能换掉。

### 2951

辅助引理　[`carryBelow`](../../PhilosophyLean/LanguageConstruction.lean#L8679) · [原书 3.3442](../Tractatus-lines.md#33442)

若同一个变换保留每一步，它也保留任意有限步的可达关系。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (f : A → A) . (∀(a, b : A) . r(a, b) ⟶ r(f(a), f(b))) ⟶ (∀(x, y : A) . Below(r, x, y) ⟶ Below(r, f(x), f(y)))
~~~

**范围**　拿变换表示嵌入整句，就可把局部的路径带回原位置。

### 2952

概念与条件　[`allContexts`](../../PhilosophyLean/LanguageConstruction.lean#L8691) · [原书 3.3442](../Tractatus-lines.md#33442)

所有上下文中一步分岔可汇合，恰要求每个记号的任意两种定义结果可继续化为共同表达式。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) . localJoin(Expand(book)) ↔ compatibleEntries(book)
~~~

**范围**　异处展开可以交换次序。同一处归结到定义表的选项。

### 2953

概念与条件　[`analysisByEntries`](../../PhilosophyLean/LanguageConstruction.lean#L8722) · [原书 3.25](../Tractatus-lines.md#325)

每条定义都减重时，所有表达式终点存在且唯一，等价于同一记号各定义的结果可汇合。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (cost : S → ℕ) . (∀(s : S) (t : Phrase(S)) . book(s, t) ⟶ remaining(cost, t) < cost(s)) ⟶ (uniqueAnalysis(Expand(book)) ↔ compatibleEntries(book))
~~~

**范围**　权重给良基性。定义两两相容另行核验。

### 2954

推论　[`fixedDefinitions`](../../PhilosophyLean/LanguageConstruction.lean#L8727) · [原书 3.25](../Tractatus-lines.md#325)

若每次展开减重，且同一记号的定义结果总是同一个，就有唯一终点。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (cost : S → ℕ) . (∀(s : S) (t : Phrase(S)) . book(s, t) ⟶ remaining(cost, t) < cost(s)) ⟶ (∀(a : S) (x, y : Phrase(S)) . book(a, x) ⟶ book(a, y) ⟶ x = y) ⟶ uniqueAnalysis(Expand(book))
~~~

**范围**　容许先展开的位置不同。

### 2955

例证　[`twoWaysOneEnd`](../../PhilosophyLean/LanguageConstruction.lean#L8740) · [原书 3.25](../Tractatus-lines.md#325)

可以有两个不同的直接展开式，同时每个表达式都走到唯一结果。

~~~text
uniqueAnalysis(Expand(aliasBook)) ∧ (∃(x, y : Phrase(Option(𝔹))) . x ≠ y ∧ aliasBook(none, x) ∧ aliasBook(none, y))
~~~

**范围**　定义表给一条直路、一条经过另一别名的路。

### 2956

概念与条件　[`projectionAtEnd`](../../PhilosophyLean/LanguageConstruction.lean#L8805) · [原书 3.203](../Tractatus-lines.md#3203)

所有能达到的终式中各叶都有所指，恰要求所有没有定义的记号都已经配到对象。

~~~text
∀(O, S : 𝒰) (book : S → Phrase(S) → Prop) (name : S → Option(O)) . (∀(s, x : Phrase(S)) . lastForm(Expand(book), s, x) ⟶ denotes(name, x)) ↔ (∀(a : S) . ¬(∃(y : Phrase(S)) . book(a, y)) ⟶ (∃(o : O) . name(a) = some(o)))
~~~

**范围**　可单取一枚未定义的记号检验。无从再分和已有所指分别给出。

## 保留的位置与可变的位置

[3.31–3.318，另看 4.1211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=105>)

> Die Festsetzung der Werte ist die Variable

把一处改为变量，先留下由约定固定的成分。继续把各处放开，同一个变量重复出现的位置仍会联动。以下只拿两种记号试填。

### 2958

例证　[`stillFixed`](../../PhilosophyLean/LanguageConstruction.lean#L8868) · [原书 3.315](../Tractatus-lines.md#3315)

右位任填、左位固定时，更换左位会改变可取的表。两位分别用独立变项就能任填，合成同一变项却填不出前零后壹这一排法。

~~~text
[partialValues : 𝔹 → (𝔹 → 𝔹) → Prop ≔ λ(a : 𝔹) (x : 𝔹 → 𝔹) . ∃(b : 𝔹) . x(false) = a ∧ x(true) = b] (∃(x : 𝔹 → 𝔹) . partialValues(false, x) ∧ ¬partialValues(true, x)) ∧ (∀(x : 𝔹 → 𝔹) . fills(id, x)) ∧ ¬fills(λ(x : 𝔹) . ⋆, id)
~~~

**范围**　把原书的一类句子缩到两处安排。

### 2959

概念与条件　[`rangeOfVariable`](../../PhilosophyLean/LanguageConstruction.lean#L8830) · [原书 3.316](../Tractatus-lines.md#3316)

一份填表来自对变量的赋值，等价于同一变量各次出现填得一致。

~~~text
∀(I, A : 𝒰) (slot : I → A) (x : I → 𝔹) . fills(slot, x) ↔ coherent(slot, x)
~~~

**范围**　两不同变量可取同一值。这里没有采用 5.532 的异项要求。

### 2960

概念与条件　[`variablePattern`](../../PhilosophyLean/LanguageConstruction.lean#L8847) · [原书 3.318](../Tractatus-lines.md#3318)

变量可判等时，两份位置安排许可的二值填法完全相同，等价于每一位置公式经两种安排改写后同为有效或同为非有效。

~~~text
∀(I, A, B : 𝒰) (inst : DecidableEq(A)) (inst′ : DecidableEq(B)) (slot : I → A) (other : I → B) . (∀(x : I → 𝔹) . fills(slot, x) ↔ fills(other, x)) ↔ (∀(p : Formula(I)) . Valid(recode(slot, p)) ↔ Valid(recode(other, p)))
~~~

**范围**　任意两位置能否填出异值可检出重复。判定的只是形式。

## 一个字形能携带的信息

[3.32–3.328](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=106>)

> Grün ist grün

例句头一个 Grün 是姓，末一个 grün 作形容词。「是」也有几种用处。模型只问记号用在某一职位是否获准，先检验能否把职位抹去。

### 2961

概念与条件　[`rolesCanBeErased`](../../PhilosophyLean/LanguageConstruction.lean#L6029) · [原书 3.326](../Tractatus-lines.md#3326)

有一种只看记号的准用判定能答对所有职位，恰当同一记号在所有职位上一律同准同禁。

~~~text
∀(S : 𝒰) (use : S → Role → Prop) . (∃(ok : S → Prop) . ∀(s : S) (r : Role) . ok(s) ↔ use(s, r)) ↔ (∀(s : S) (r, t : Role) . use(s, r) ↔ use(s, t))
~~~

**范围**　全都准用仍可能是不同符号。判定没有告诉人各什么意思。

## 内外两处的 F

[3.331–3.333，依 1922 年德英版第 56、57 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=107>)

> Eine Funktion kann darum nicht ihr eigenes Argument sein

内层给出值，外层检验这个值。原文用带量词的式子把两处同形的字母分开。重建先取有限原型，再分别检查量词所及、等号连接的值和外层实际能看到的东西。1921 年第 210 页印法另见校记。

### 2962

推论　[`argumentPrototype`](../../PhilosophyLean/LanguageConstruction.lean#L6058) · [原书 3.333](../Tractatus-lines.md#3333)

给有限原型加 k 层取参构造，高度加 k。加正层就不会回到原来的原型。

~~~text
∀(a : Shape) (k : ℕ) . height(iterate(takes, k, a)) = height(a) + k ∧ iterate(takes, k + 1, a) ≠ a
~~~

**范围**　用严格增加的层数刻画自变量原型被含在其中。

### 2963

例证　[`repeatedLetter`](../../PhilosophyLean/LanguageConstruction.lean#L6070) · [原书 3.333](../Tractatus-lines.md#3333)

否定两次与原式在任意赋值下同值。它的笔画数与一次否定不同。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . eval(w, neg(neg(p))) = eval(w, p) ∧ strokes(neg(neg(p))) ≠ strokes(neg(p))
~~~

**范围**　同一运算可以接着用于上次的结果。这个算例不涉及函数以自己为参数。

### 2964

概念与条件　[`expansionValue`](../../PhilosophyLean/LanguageConstruction.lean#L8884) · [原书 3.333](../Tractatus-lines.md#3333)

量化改写成立，等价于原值通过外层检验且有获准的候选在 u 处给出原值。

~~~text
∀(K, A, B : 𝒰) (allowed : K → Prop) (app : K → A → B) (outer : B → Prop) (f : K) (u : A) . expanded(allowed, app, outer, f, u) ↔ outer(app(f, u)) ∧ (∃(φ : K) . allowed(φ) ∧ app(φ, u) = app(f, u))
~~~

**范围**　先把等号读成可在该值上代换。

### 2965

概念与条件　[`substitutionRange`](../../PhilosophyLean/LanguageConstruction.lean#L8894) · [原书 3.333](../Tractatus-lines.md#3333)

在 u 处对每一种外层检验都保真，恰要求有一个获准的候选在此取到原值。

~~~text
∀(K, A, B : 𝒰) (allowed : K → Prop) (app : K → A → B) (f : K) (u : A) . (∀(outer : B → Prop) . expanded(allowed, app, outer, f, u) ↔ outer(app(f, u))) ↔ (∃(φ : K) . allowed(φ) ∧ app(φ, u) = app(f, u))
~~~

**范围**　令外层恒通过即可看见这个存在要求。

### 2966

推论　[`ownInstance`](../../PhilosophyLean/LanguageConstruction.lean#L8904) · [原书 3.333](../Tractatus-lines.md#3333)

若内层函数本身就在允许范围内，任取输入和外层检验，改写都保真。

~~~text
∀(K, A, B : 𝒰) (allowed : K → Prop) (app : K → A → B) (f : K) . allowed(f) ⟶ (∀(u : A) (outer : B → Prop) . expanded(allowed, app, outer, f, u) ↔ outer(app(f, u)))
~~~

**范围**　用内层函数充当量词见证，外层仍只看结果。

### 2967

反例　[`localWitness`](../../PhilosophyLean/LanguageConstruction.lean#L8911) · [原书 3.333](../Tractatus-lines.md#3333)

允许两个常函数时，每个输入处都能替恒等函数找到同值者，找不到一个两处都同值的常函数。只准恒假时，真输入处连恒通过检验也失效。

~~~text
[app : (𝔹 → 𝔹) → 𝔹 → 𝔹 ≔ λ(f : 𝔹 → 𝔹) . f] [allowed : (𝔹 → 𝔹) → Prop ≔ λ(f : 𝔹 → 𝔹) . f(false) = f(true)] (∀(u : 𝔹) (outer : 𝔹 → Prop) . expanded(allowed, app, outer, id, u) ↔ outer(u)) ∧ ¬(∃(φ : 𝔹 → 𝔹) . allowed(φ) ∧ (∀(u : 𝔹) . app(φ, u) = app(id, u))) ∧ ¬expanded(λ(f : 𝔹 → 𝔹) . ∀(u : 𝔹) . f(u) = false, app, λ(x : 𝔹) . ⊤, id, true)
~~~

**范围**　逐处能取和一次取定的量词顺序影响结果。

### 2968

概念与条件　[`looksOnlyHere`](../../PhilosophyLean/LanguageConstruction.lean#L8926) · [原书 3.333](../Tractatus-lines.md#3333)

若外层直接检验候选函数，改写对各函数保持判断，等价于 u 处值相同的两函数必获相同判断。

~~~text
∀(K, A, B : 𝒰) (app : K → A → B) (u : A) (test : K → Prop) . (∀(f : K) . (∃(φ : K) . test(φ) ∧ app(φ, u) = app(f, u)) ↔ test(f)) ↔ (∀(f, g : K) . app(f, u) = app(g, u) ⟶ (test(f) ↔ test(g)))
~~~

**范围**　此处候选范围已全放开，限制落在外层能看哪些差别。

### 2969

反例　[`otherArgument`](../../PhilosophyLean/LanguageConstruction.lean#L8935) · [原书 3.333](../Tractatus-lines.md#3333)

恒等与恒假在假处同值。看真处能否给真，前者可作见证，后者没通过。

~~~text
[app : (𝔹 → 𝔹) → 𝔹 → 𝔹 ≔ λ(f : 𝔹 → 𝔹) . f] [test : (𝔹 → 𝔹) → Prop ≔ λ(f : 𝔹 → 𝔹) . f(true) = true] [inner : 𝔹 → 𝔹 ≔ λ(x : 𝔹) . false] (∃(φ : 𝔹 → 𝔹) . test(φ) ∧ app(φ, false) = app(inner, false)) ∧ ¬test(inner)
~~~

**范围**　改动外层所查的位置就破坏上条条件。

### 2970

概念与条件　[`exchangeTest`](../../PhilosophyLean/LanguageConstruction.lean#L8944) · [原书 3.333](../Tractatus-lines.md#3333)

两式在所有单变量真值语境和所有赋值下可交换，等价于逐项真值表相同。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . (∀(c : Formula(𝟙)) (w : A → 𝔹) . eval(w, plug(λ(x : 𝟙) . p, c)) = eval(w, plug(λ(x : 𝟙) . q, c))) ↔ (∀(w : A → 𝔹) . eval(w, p) = eval(w, q))
~~~

**范围**　3.333 的等号如何同 5.53 和 6.23 连起来，仍取决于所许的替换场合。

### 2971

反例　[`diagonalTest`](../../PhilosophyLean/LanguageConstruction.lean#L8953) · [原书 3.332](../Tractatus-lines.md#3332)

在同域的二元表中，不存在一行对每个输入都恰与该输入所在对角格相反。

~~~text
∀(S : 𝒰) (table : S → S → Prop) . ¬(∃(s : S) . ∀(x : S) . table(s, x) ↔ ¬table(x, x))
~~~

**范围**　代入那行自己的行号见矛盾。此做法先让行号能当输入。

### 2972

推论　[`typedApplication`](../../PhilosophyLean/LanguageConstruction.lean#L8959) · [原书 3.332](../Tractatus-lines.md#3332)

若每个符号配有限原型，每次应用都比参数高一层，一旦 f 可用于 x，便既不能用于自己，也不能反过来由 x 用于 f。

~~~text
∀(S : 𝒰) (shape : S → Shape) (takes′ : S → S → Prop) . (∀(f, x : S) . takes′(f, x) ⟶ shape(f) = takes(shape(x))) ⟶ (∀(f, x : S) . takes′(f, x) ⟶ ¬takes′(f, f) ∧ ¬takes′(x, f))
~~~

**范围**　要由此覆盖一切有意义的表达还待论证。

## 从一种记法看到可替换之处

[3.343–3.3442，参 3.341、5.101](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=108>)

> Definitionen sind Regeln der Übersetzung

试将联合否定全换成析取和否定。再把两个缩写的展开结果放进真值语境，看句子同真同假给字面次序留下多大余地。

### 2973

推论　[`translate`](../../PhilosophyLean/LanguageConstruction.lean#L8985) · [原书 3.3441](../Tractatus-lines.md#33441)

把每处联合否定换成析取的否定，所得式只用原子、否定和析取，保留原子出现次序，也在每次赋值下保真。

~~~text
∀(A : 𝒰) (p : Formula(A)) . onlyNegOr(basicNotation(p)) ∧ letters(basicNotation(p)) = letters(p) ∧ (∀(w : A → 𝔹) . eval(w, basicNotation(p)) = eval(w, p))
~~~

**范围**　对指定四构式作结构归纳。

### 2974

推论　[`notationForTables`](../../PhilosophyLean/LanguageConstruction.lean#L8995) · [原书 3.3441](../Tractatus-lines.md#33441)

给一枚起始原子及覆盖全部可判等原子的有限表，每个二值真值函数都能只用原子、否定和析取表示。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : A) (as : List(A)) . (∀(a : A) . a ∈ as) ⟶ (∀(f : (A → 𝔹) → 𝔹) . ∃(p : Formula(A)) . onlyNegOr(p) ∧ (∀(w : A → 𝔹) . eval(w, p) = f(w)))
~~~

**范围**　原子数任意有限且非零。「二值」指值域。

### 2975

例证　[`orderBookUnique`](../../PhilosophyLean/LanguageConstruction.lean#L8771) · [原书 3.3442](../Tractatus-lines.md#33442)

两本字典各自都给唯一完全展开。缩写在一本中化成甲乙，另一本中化成乙甲。

~~~text
∀(b : 𝔹) . uniqueAnalysis(Expand(orderBook(b))) ∧ lastForm(Expand(orderBook(b)), sign(none), orderedPair(b))
~~~

**范围**　每本内部的用法都固定。

### 2976

反例　[`unresolvedOrder`](../../PhilosophyLean/LanguageConstruction.lean#L8783) · [原书 3.3442](../Tractatus-lines.md#33442)

两种次序所得终式不同，各自分析唯一。但把并排读成析取，放到任意此类语境、任意赋值下，判断均同。

~~~text
∀(A : 𝒰) (v : Option(𝔹) → Formula(A)) . (∀(b : 𝔹) . uniqueAnalysis(Expand(orderBook(b)))) ∧ orderedPair(false) ≠ orderedPair(true) ∧ (∀(c : Formula(Option(𝔹))) (w : A → 𝔹) . eval(w, plug(λ(s : Option(𝔹)) . Option.elim(s, readPhrase(v, orderedPair(false)), λ(i : 𝔹) . v(some(i))), c)) = eval(w, plug(λ(s : Option(𝔹)) . Option.elim(s, readPhrase(v, orderedPair(true)), λ(i : 𝔹) . v(some(i))), c)))
~~~

**范围**　真值可换不足以定出记号先后。

## 已经给出的逻辑空间

[3.4–3.42](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=109>)

> der ganze logische Raum

作者担心每添一种联结，便得引进新的坐标。人为扩大一次空间，可见旧表达式对多出的一项有怎样的反应。

### 2977

例证　[`extraCoordinate`](../../PhilosophyLean/LanguageConstruction.lean#L9004) · [原书 3.42](../Tractatus-lines.md#342)

给旧赋值可造两张新表，在新添的空名坐标取异值，所有照原样嵌入的旧公式在两表上都保留原值。

~~~text
∀(A : 𝒰) (w : A → 𝔹) . ∃(u, v : Option(A) → 𝔹) . u(none) ≠ v(none) ∧ (∀(p : Formula(A)) . eval(u, recode(some, p)) = eval(w, p) ∧ eval(v, recode(some, p)) = eval(w, p))
~~~

**范围**　否定和析取能在旧空间内完成。单凭旧式读数无法发现一次额外扩充。

## 谱、唱片与约定的读法

[4.011–4.0141，参 4.016](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=110>)

> eine allgemeine Regel

乐师依规则从总谱读出交响曲。循唱片刻纹也能读出交响曲，再按前面的规则写成谱。要求找回作品、某一份谱的每处写法、演奏的全部细节，所需记录各有不同。

### 2957

概念与条件　[`twoWays`](../../PhilosophyLean/LanguageConstruction.lean#L9053) · [原书 4.0141](../Tractatus-lines.md#40141)

两种记录能彼此读回，等价于它们对每一对演奏都一致地分开或不分开。

~~~text
∀(P, D, S : 𝒰) (disc : P → D) (score : P → S) . readable(disc, score) ∧ readable(score, disc) ↔ (∀(p, q : P) . disc(p) = disc(q) ↔ score(p) = score(q))
~~~

**范围**　所取的是指定资料的双向原样读回。这里有两份馆内解读，公式直接对应 4.0141。

### 2978

概念与条件　[`usableRule`](../../PhilosophyLean/LanguageConstruction.lean#L9598) · [C35](../../READINGS.md#c35) · [原书 4.0141](../Tractatus-lines.md#40141)

有一种读法对每份实际产生的记录都能读出指定内容，等价于凡记录相同的场合指定内容也相同。

~~~text
∀(S, A, B : 𝒰) (e : S → A) (m : S → B) . recoverable(e, m) ↔ (∀(s, t : S) . e(s) = e(t) ⟶ m(s) = m(t))
~~~

**范围**　靠选择代表给出读法，未必就是书中那条投影规则。

### 2979

推论　[`discAndScore`](../../PhilosophyLean/LanguageConstruction.lean#L9612) · [C36](../../READINGS.md#c36) · [原书 4.0141](../Tractatus-lines.md#40141)

已知谱和唱片都能给出作品。两者能彼此准确读回，恰要求演同一作品时，刻纹合并的场合也恰是谱合并的场合。

~~~text
∀(S, A, B, C : 𝒰) (disc : S → A) (score : S → B) (music : S → C) . recoverable(disc, music) ⟶ recoverable(score, music) ⟶ (recoverable(disc, score) ∧ recoverable(score, disc) ↔ (∀(x, y : S) . music(x) = music(y) ⟶ (disc(x) = disc(y) ↔ score(x) = score(y))))
~~~

**范围**　不同作品已有保证能分清，在同一作品内还要比保留哪些细节。

### 2980

反例　[`oneWorkTwoSpellings`](../../PhilosophyLean/LanguageConstruction.lean#L9621) · [C37](../../READINGS.md#c37) · [原书 4.0141](../Tractatus-lines.md#40141)

刻纹只记作品，谱还记一种写法。都能得作品，刻纹却给不出谱的全部信息。

~~~text
[disc : 𝔹 × 𝔹 → 𝔹 ≔ λ(p : 𝔹 × 𝔹) . π₁(p)] recoverable(disc, π₁) ∧ recoverable(id, (π₁ : 𝔹 × 𝔹 → 𝔹)) ∧ ¬recoverable(disc, id)
~~~

**范围**　若只须写出一种可用的谱，丢掉当初写法无碍。

### 3182

辅助引理　[`criterion`](../../PhilosophyLean/LanguageConstruction.lean#L9039) · [原书 4.014](../Tractatus-lines.md#4014)

从刻纹能读回给定谱面资料，恰当刻纹相同必有同样的这些资料。

~~~text
∀(P, D, S : 𝒰) (disc : P → D) (score : P → S) . readable(disc, score) ↔ (∀(p, q : P) . disc(p) = disc(q) ⟶ score(p) = score(q))
~~~

**范围**　与 2978 是同型判准。只在能实际取得的刻纹上要求给出答案。

### 3183

反例　[`ornament`](../../PhilosophyLean/LanguageConstruction.lean#L9059) · [原书 4.0141](../Tractatus-lines.md#40141)

带细节的两项记录可给出首项，单看首项无法还原两项。

~~~text
readable(id, (π₁ : 𝔹 × 𝔹 → 𝔹)) ∧ ¬readable((π₁ : 𝔹 × 𝔹 → 𝔹), id)
~~~

**范围**　第二项在这里作为演奏细节，2980 则用作谱面写法。

## 懂一句话与判断它真

[4.022–4.024，参 4.031](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=111>)

> Man kann aus einem falschen Satz Schlüsse ziehen

知道一句话所说的情形，便能按这一情形推出别的句子。即使实际并不如此，仍可考察推断本身。

### 2981

例证　[`falseAntecedent`](../../PhilosophyLean/LanguageConstruction.lean#L9683) · [原书 4.023](../Tractatus-lines.md#4023)

由两项合取可推出左项。合取为假时，左项为真和左项为假各有实例。

~~~text
[p : Formula(𝔹) ≔ atom(false)] [q : Formula(𝔹) ≔ atom(true)] Consequence(both(p, q) ∷ [], p) ∧ (∃(u : 𝔹 → 𝔹) . ¬Ground(both(p, q), u) ∧ Ground(p, u)) ∧ (∃(u : 𝔹 → 𝔹) . ¬Ground(both(p, q), u) ∧ ¬Ground(p, u))
~~~

**范围**　把实际这次为假同所有使前提真的赋值所受的限制分开。

### 3184

概念与条件　[`separating`](../../PhilosophyLean/LanguageConstruction.lean#L9067) · [原书 4.022](../Tractatus-lines.md#4022)

若用一族二值询问，逐个回答相同就能确定同一对象，等价于每一对从单点出发的读法都能由全部回答确定到逐点相同。

~~~text
∀(S, I : 𝒰) (ask : I → S → 𝔹) . (∀(a, b : S) . (∀(i : I) . ask(i, a) = ask(i, b)) ⟶ a = b) ↔ (∀(f, g : 𝟙 → S) . (∀(p : 𝟙) (i : I) . ask(i, f(p)) = ask(i, g(p))) ⟶ (∀(p : 𝟙) . f(p) = g(p)))
~~~

**范围**　询问已给定。这里检验的是一位置读法能否区分。

## 翻译句中成分

[4.025–4.0312，1922 年第 68、69 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=112>)

> Zeit-, Eigenschafts- und Bindewörter

德文列举动词、形容词、连词。早期英译在名词后只列副词、连词。把哪些成分的翻译给定，关系到怎样才算整句保真。试验留住逻辑运算，只变原子指派。

### 2982

概念与条件　[`compareAtComponents`](../../PhilosophyLean/LanguageConstruction.lean#L9636) · [原书 4.025](../Tractatus-lines.md#4025)

两份指派在每个世界给每个式子同值，等价于在每个世界给每个原子同值。

~~~text
∀(A, I, W : 𝒰) (w : W → A → 𝔹) (f, g : I → A) . sees(w, f, g) ↔ (∀(u : W) (i : I) . w(u, f(i)) = w(u, g(i)))
~~~

**范围**　取原子得必要性，按复杂式的构造得充分性。

### 2983

概念与条件　[`projectionTest`](../../PhilosophyLean/LanguageConstruction.lean#L9643) · [原书 4.0312](../Tractatus-lines.md#40312)

单一位置的任意两种指派若全式同值就必相同，恰要求任何两个候选项只要逐世界同值便为同一项。

~~~text
∀(A, W : 𝒰) (w : W → A → 𝔹) . (∀(f, g : 𝟙 → A) . sees(w, f, g) ⟶ f = g) ↔ (∀(a, b : A) . (∀(u : W) . w(u, a) = w(u, b)) ⟶ a = b)
~~~

**范围**　每对异项可以用不同世界来区别。没有要求一个世界独自分开全部候选。

### 2984

推论　[`recoverNames`](../../PhilosophyLean/LanguageConstruction.lean#L9653) · [原书 4.0311](../Tractatus-lines.md#40311)

若每个名字都有出现，又能依各世界的读数认回有序对象对，则两种名字指派所译诸式处处同值就保证指派相同。

~~~text
∀(S, I, O, W : 𝒰) (w : W → O × O → 𝔹) (P : I → S × S) . (∀(s : S) . ∃(i : I) . π₁(P(i)) = s ∨ π₂(P(i)) = s) ⟶ (∀(a, b : O × O) . (∀(u : W) . w(u, a) = w(u, b)) ⟶ a = b) ⟶ (∀(f, g : S → O) . sees(w, pairMap(f) ∘ P, pairMap(g) ∘ P) ⟶ f = g)
~~~

**范围**　利用名字出现的左端或右端来认回它。

### 2985

反例　[`symmetricWorlds`](../../PhilosophyLean/LanguageConstruction.lean#L9665) · [原书 4.0311](../Tractatus-lines.md#40311)

各自产生的同物对总随同一项变，异物对随另一项变。每对都可真可假，互换两个名称的所指后却保留了全部真值。

~~~text
[w : 𝔹 × 𝔹 → 𝔹 × 𝔹 → 𝔹 ≔ λ(u, a : 𝔹 × 𝔹) . if π₁(a) = π₂(a) then π₁(u) else π₂(u)] (∀(a : 𝔹 × 𝔹) . (∃(u : 𝔹 × 𝔹) . w(u, a) = true) ∧ (∃(u : 𝔹 × 𝔹) . w(u, a) = false)) ∧ sees(w, pairMap(id), pairMap(notᵦ)) ∧ id ≠ notᵦ
~~~

**范围**　各项都能变，仍受联动限制。

### 2986

推论　[`fullWorlds`](../../PhilosophyLean/LanguageConstruction.lean#L9675) · [原书 4.0311](../Tractatus-lines.md#40311)

对象可判等，涵盖所有二元赋值，每个名字又都用到时，翻译后处处同值可认回相同的名字指派。

~~~text
∀(S, I, O : 𝒰) (inst : DecidableEq(O)) (P : I → S × S) . (∀(s : S) . ∃(i : I) . π₁(P(i)) = s ∨ π₂(P(i)) = s) ⟶ (∀(f, g : S → O) . sees(id, pairMap(f) ∘ P, pairMap(g) ∘ P) ⟶ f = g)
~~~

**范围**　用只肯定一对的世界作区别。这里两表共用世界坐标。

### 3185

辅助引理　[`projectionComposes`](../../PhilosophyLean/LanguageConstruction.lean#L55) · [原书 4.0311](../Tractatus-lines.md#40311)

有序对先按一份指派换两端，再按另一份换，与先合成两份指派再换两端相同。

~~~text
∀(A, O, S : 𝒰) (f : S → O) (g : O → A) (s : S × S) . pairMap(g, pairMap(f, s)) = pairMap(λ(x : S) . g(f(x)), s)
~~~

**范围**　二元投射的记账规则。

## 变词尾与给量词加记号

[4.032–4.0412](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=113>)

> die Identität der Variablen

ambulo 虽写成一个词，换词干或换词尾各使意思改变。再试写全称，要看得出变哪一项、管到哪里、几处用同一变量。三种省笔法各漏一项。

### 2987

例证　[`stemEnding`](../../PhilosophyLean/LanguageConstruction.lean#L9695) · [原书 4.032](../Tractatus-lines.md#4032)

从两项都零出发，单换任一项都改变异或结果，却不能由异或值认回这两项。

~~~text
[sense : 𝔹 × 𝔹 → 𝔹 ≔ λ(p : 𝔹 × 𝔹) . π₁(p) ⊻ π₂(p)] sense(⟨false, false⟩) ≠ sense(⟨true, false⟩) ∧ sense(⟨false, false⟩) ≠ sense(⟨false, true⟩) ∧ ¬recoverable(sense, id)
~~~

**范围**　换两项又回到原值。这里只检验局部试换提供了多少信息。

### 2988

例证　[`threeLosses`](../../PhilosophyLean/LanguageConstruction.lean#L9706) · [原书 4.0411](../Tractatus-lines.md#40411)

让关系只看首项是否零，换全称位置结果不同。只在零真的谓词未必处处真，也未必处处假。自同一总成立，两变项总相同却不成立。

~~~text
[relation : 𝔹 → 𝔹 → Prop ≔ λ(x, x′ : 𝔹) . x = false] [pred : 𝔹 → Prop ≔ λ(x : 𝔹) . x = false] (¬(∀(x : 𝔹) . relation(x, false)) ∧ (∀(y : 𝔹) . relation(false, y))) ∧ (¬(∀(x : 𝔹) . pred(x)) ∧ ¬(∀(x : 𝔹) . ¬pred(x))) ∧ (∀(x : 𝔹) . x = x) ∧ ¬(∀(x, y : 𝔹) . x = y)
~~~

**范围**　三项对应用哪一位、否定管到哪、变量有无重复。

### 2989

概念与条件　[`enoughMarks`](../../PhilosophyLean/LanguageConstruction.lean#L9722) · [原书 4.0412](../Tractatus-lines.md#40412)

变量可判等。两份排位对一切二值填法上的关系作全称检验均给相同回答，恰当它们对所有位置公式保留同样的重言式。

~~~text
∀(A, B, I : 𝒰) (inst : DecidableEq(A)) (inst′ : DecidableEq(B)) (s : I → A) (t : I → B) . (∀(r : (I → 𝔹) → Prop) . universal(s, r) ↔ universal(t, r)) ↔ (∀(p : Formula(I)) . Valid(recode(s, p)) ↔ Valid(recode(t, p)))
~~~

**范围**　关系任取，异名变量可同值。没有检验 4.0412 的视觉理论。

## 约定改说反话

[4.061–4.0641](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=114>)

> entgegengesetzten Sinn

4.062 试用 p 表旧的非 p。依新约定改评已经有意义的句子，与把整张表里所有成句的真假一概颠倒，操作的层次不同。

### 2990

概念与条件　[`newUsage`](../../PhilosophyLean/LanguageConstruction.lean#L9743) · [原书 4.062](../Tractatus-lines.md#4062)

把非 p 填进单变量语境，等于给槽位赋 p 的反值。非 p 真恰当 p 不真，否定两次复原。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) (c : Formula(𝟙)) . eval(w, plug(λ(x : 𝟙) . neg(p), c)) = eval(λ(x : 𝟙) . notᵦ(eval(w, p)), c) ∧ (Ground(neg(p), w) ↔ ¬Ground(p, w)) ∧ eval(w, neg(neg(p))) = eval(w, p)
~~~

**范围**　先给定 p 的旧解释，再一致替换。

### 2991

反例　[`noGlobalFlip`](../../PhilosophyLean/LanguageConstruction.lean#L9751) · [原书 4.0621](../Tractatus-lines.md#40621)

给定一个公式与赋值，不存在另一次赋值把全体公式的结果一齐反转。

~~~text
∀(A : 𝒰) (w : A → 𝔹) (p : Formula(A)) . ¬(∃(v : A → 𝔹) . ∀(q : Formula(A)) . eval(v, q) = notᵦ(eval(w, q)))
~~~

**范围**　用原式及其否定的析取即可阻止这一步。公式参数保证语言中确有式子。

## 两种蓝之间的关系

[4.12–4.1241](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=117>)

> Diese blaue Farbe und jene

在作者的例子中，这两种蓝若不处在较明较暗的关系中就不可思。先把这种必然读作不随赋值改变，再用一张真值表表达它，便能看出这种读法划得多粗。

### 2992

推论　[`fixedCondition`](../../PhilosophyLean/LanguageConstruction.lean#L2221) · [原书 4.12](../Tractatus-lines.md#412)

处处成立的条件若与某式为真逐点等价，则该式有效，它和它的否定都不能兼有真例假例。

~~~text
∀(A : 𝒰) (P : (A → 𝔹) → Prop) . (∀(w : A → 𝔹) . P(w)) ⟶ (∀(p : Formula(A)) . (∀(w : A → 𝔹) . Ground(p, w) ↔ P(w)) ⟶ Valid(p) ∧ ¬Bipolar(p) ∧ ¬Bipolar(neg(p)))
~~~

**范围**　把有义的事实陈述要求为可真可假，才可用这一点划界。

### 2993

例证　[`fixedHasTruthTable`](../../PhilosophyLean/LanguageConstruction.lean#L2232) · [原书 4.1212](../Tractatus-lines.md#41212)

只要给一原子，任一处处成立的条件都有一个式子与它逐点同真，且此式没有真假两极。

~~~text
∀(A : 𝒰) (P : (A → 𝔹) → Prop) . (∀(w : A → 𝔹) . P(w)) ⟶ (∀(a : A) . ∃(p : Formula(A)) . (∀(w : A → 𝔹) . Ground(p, w) ↔ P(w)) ∧ ¬Bipolar(p))
~~~

**范围**　排中式已够，根本没用到蓝色。凭同一张表还辨不出 4.124 和 4.4611 所用的不同措辞。

## 共同的对象在结构中显现

[4.1211–4.1213，参 5.134](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=116>)

> von demselben Gegenstand die Rede ist

fa 和 ga 提到同一个对象，未必说同一事。把对象坐标同谓项的坐标分开，区分哪些重复可由恒真的式子检出。

### 2994

概念与条件　[`showsCoincidence`](../../PhilosophyLean/LanguageConstruction.lean#L6082) · [原书 4.1211](../Tractatus-lines.md#41211)

事实坐标可判等时，由两处的前一处蕴涵后一处所得式恒真，恰当两处落到同一坐标。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (π : I → A) (i, j : I) . Valid(recode(π, indicator(i, j))) ↔ π(i) = π(j)
~~~

**范围**　若坐标已经合并，就没有两个独立的基本命题。

### 2995

推论　[`sharedArgument`](../../PhilosophyLean/LanguageConstruction.lean#L6096) · [原书 4.1211](../Tractatus-lines.md#41211)

用两不同谓项时，fa 与 gb 的真假任意搭配。保留同一谓项时，fa 蕴涵 fb 恒真当且仅当两名同指。

~~~text
∀(S, O : 𝒰) (inst : DecidableEq(O)) (name : S → O) (a, b : S) . [π : 𝔹 × S → 𝔹 × O ≔ λ(t : 𝔹 × S) . ⟨π₁(t), name(π₂(t))⟩] (∀(p, q : 𝔹) . ∃(w : 𝔹 × O → 𝔹) . w(π(⟨false, a⟩)) = p ∧ w(π(⟨true, b⟩)) = q) ∧ (Valid(recode(π, indicator(⟨false, a⟩, ⟨false, b⟩))) ↔ name(a) = name(b))
~~~

**范围**　对象可判等，允许全体二值表。即使同指，两谓项也能异值。

### 2996

反例　[`agreementOnForm`](../../PhilosophyLean/LanguageConstruction.lean#L9015) · [原书 4.1213](../Tractatus-lines.md#41213)

交换两个坐标，所有准许的填法和所有重言式都不变，某公式却在同一赋值下由真变假。

~~~text
(∀(x : 𝔹 → 𝔹) . fills(id, x) ↔ fills(notᵦ, x)) ∧ (∀(p : Formula(𝔹)) . Valid(recode(id, p)) ↔ Valid(recode(notᵦ, p))) ∧ (∃(p : Formula(𝔹)) (w : 𝔹 → 𝔹) . Ground(recode(id, p), w) ∧ ¬Ground(recode(notᵦ, p), w))
~~~

**范围**　只据这些形式标志认不回原来的指派。

## 一次、两次、三次的接续

[4.1252、4.1273，德文重排第 116–118 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=118>)

> nenne ich Formenreihen

列的起点是 aRb。每加一个中项，多接一条关系。给出首项和通往次项的规则后，可在模型外问所有这样出现的后继合在一起构成什么关系。

### 2997

辅助引理　[`seriesJoin`](../../PhilosophyLean/LanguageConstruction.lean#L1745) · [原书 4.1252](../Tractatus-lines.md#41252)

从 a 到 b 是第 m 项，从 b 到 c 是第 n 项，则从 a 到 c 是第 n 加一再加 m 项。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b, c : O) (m, n : ℕ) . member(R, m, a, b) ⟶ member(R, n, b, c) ⟶ member(R, (n + 1) + m, a, c)
~~~

**范围**　一步为第零项。暂许中项取同一个值。

### 2998

概念与条件　[`seriesLeast`](../../PhilosophyLean/LanguageConstruction.lean#L1755) · [原书 4.1273](../Tractatus-lines.md#41273)

b 在某一项中从 a 可达，等价于凡包含 R 的传递关系都从 a 连到 b。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(n : ℕ) . member(R, n, a, b)) ↔ (∀(T : O → O → Prop) . (∀(x, y : O) . R(x, y) ⟶ T(x, y)) ⟶ (∀(x, y, z : O) . T(x, y) ⟶ T(y, z) ⟶ T(x, z)) ⟶ T(a, b))
~~~

**范围**　只算正长度。这个外延判准没有推出系列一般项只能用变量表达。

## 第三项的中间一笔

[1922 年英译第 83 页 4.1252，参第 87 页 4.1273、1933 年第 83 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=86>)

> aRy

1922 年同册左页接 xRy，右页接 aRy。到 4.1273 英文也接 xRy。1933 年重印第 83 页已为 xRy。先照第一版右页原样试算，再把与 5.532 相连的取值问题加进来。

### 2999

校读　[`printedEnglish`](../../PhilosophyLean/LanguageConstruction.lean#L1771) · [原书 4.1252](../Tractatus-lines.md#41252)

若中项可同值，aRx、aRy、yRb 三个条件同时可满足，恰等于从 a 经一个中项就能到 b。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(x, y : O) . R(a, x) ∧ R(a, y) ∧ R(y, b)) ↔ member(R, 1, a, b)
~~~

**范围**　反向两次都取 y，第三项就退回第二项。

### 3000

反例　[`differentThird`](../../PhilosophyLean/LanguageConstruction.lean#L1777) · [原书 4.1252](../Tractatus-lines.md#41252)

沿自然数逐个加一，从零经一、二可到三，接 aRy 的公式却不能从零到三。

~~~text
[R : ℕ → ℕ → Prop ≔ λ(a, b : ℕ) . b = a + 1] member(R, 2, 0, 3) ∧ ¬(∃(x, y : ℕ) . R(0, x) ∧ R(0, y) ∧ R(y, 3))
~~~

**范围**　给出两种印法结果不同的一个关系。

### 3001

校读　[`separateVariables`](../../PhilosophyLean/LanguageConstruction.lean#L1830) · [原书 4.1252](../Tractatus-lines.md#41252)

要求中项异值，零到二有两步路径，却没有满足 aRy 版第三式的两异项。xRy 版仍有两异项把零接到三。

~~~text
[R : ℕ → ℕ → Prop ≔ λ(a, b : ℕ) . b = a + 1] member(R, 1, 0, 2) ∧ ¬(∃(x, y : ℕ) . x ≠ y ∧ R(0, x) ∧ R(0, y) ∧ R(y, 2)) ∧ (∃(x, y : ℕ) . x ≠ y ∧ R(0, x) ∧ R(x, y) ∧ R(y, 3))
~~~

**范围**　同值时的化简在异值约定下用不了。

## 要求异名异值以后的后继

[4.1273 对读 5.532](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=119>)

> das allgemeine Glied der Formenreihe

沿德文中项相接的公式，试去掉重复经过的点。只问有没有一项到达与指定必须在第几项到达，结果不同。

### 3002

辅助引理　[`after_occurrence`](../../PhilosophyLean/LanguageConstruction.lean#L1854) · [原书 4.1273](../Tractatus-lines.md#41273)

中项已彼此不同，x 在其中出现，则可从 x 继续到终点，余下中项不再含 x 且彼此不同。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b, x : O) (xs : List(O)) . SeparateWalk(R, a, xs, b) ⟶ x ∈ xs ⟶ (∃(ys : List(O)) . ¬(x ∈ ys) ∧ SeparateWalk(R, x, ys, b))
~~~

**范围**　端点在这一步还可以充当中项。

### 3003

概念与条件　[`series_without_repeats`](../../PhilosophyLean/LanguageConstruction.lean#L1865) · [原书 4.1273](../Tractatus-lines.md#41273)

存在中项两两有别的通路，等价于在原系列的某一项中可达。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(xs : List(O)) . SeparateWalk(R, a, xs, b)) ↔ (∃(n : ℕ) . member(R, n, a, b))
~~~

**范围**　剪去重复段，保留正长度的可达性。

### 3004

概念与条件　[`distinct_series_least`](../../PhilosophyLean/LanguageConstruction.lean#L1885) · [原书 4.1273](../Tractatus-lines.md#41273)

中项互异的通路存在，等价于每个含 R 的传递关系都含该首尾对。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(xs : List(O)) . SeparateWalk(R, a, xs, b)) ↔ (∀(T : O → O → Prop) . (∀(x, y : O) . R(x, y) ⟶ T(x, y)) ⟶ (∀(x, y, z : O) . T(x, y) ⟶ T(y, z) ⟶ T(x, z)) ⟶ T(a, b))
~~~

**范围**　把 3003 接到 2998，只断言全列所取的并。

### 3005

反例　[`loop_changes_length`](../../PhilosophyLean/LanguageConstruction.lean#L1892) · [原书 4.1252](../Tractatus-lines.md#41252)

只有一点和它自己的环，可以走三步，却找不出两个互异中项。

~~~text
[R : 𝟙 → 𝟙 → Prop ≔ λ(x, x′ : 𝟙) . ⊤] member(R, 2, ⋆, ⋆) ∧ ¬(∃(x, y : 𝟙) . SeparateWalk(R, ⋆, x ∷ y ∷ [], ⋆))
~~~

**范围**　对固定项，重复与否可能改变结果。

### 3006

辅助引理　[`stopFirst`](../../PhilosophyLean/LanguageConstruction.lean#L1982) · [原书 4.1273](../Tractatus-lines.md#41273)

给一条中项各异的路，便有一条起讫相同、中项仍各异的路，其每个中项都来自原路的中项，且终点不再列作中项。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) (xs : List(O)) . SeparateWalk(R, a, xs, b) ⟶ (∃(ys : List(O)) . (∀(x : O) . x ∈ ys ⟶ x ∈ xs) ∧ ¬(b ∈ ys) ∧ SeparateWalk(R, a, ys, b))
~~~

**范围**　证明沿原路在走到终点时就停。结论只记中项来自原路，不另规定次序。原路若没把起点用作中项，这一点也随之保留。

### 3007

概念与条件　[`avoidEndpoints`](../../PhilosophyLean/LanguageConstruction.lean#L1998) · [原书 4.1273](../Tractatus-lines.md#41273)

存在中项互异且不碰首尾的正长度通路，等价于在某一项可达。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(xs : List(O)) . ¬(a ∈ xs) ∧ ¬(b ∈ xs) ∧ SeparateWalk(R, a, xs, b)) ↔ (∃(n : ℕ) . member(R, n, a, b))
~~~

**范围**　没要求起点和终点本身有别。仍允许回到起点。

## 把成立的组合排成真值行

[4.2、4.26–4.42，参 5.101](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=122>)

> Wahrheitsmöglichkeiten der Elementarsätze

第一次数哪些事态成立，第二次数整句认可其中哪些行。两次计数的对象不同。程序先以可判等的原子名单生成第一张表，允许名单中同一项出现两次。

### 3008

推论　[`allSentencesDetermined`](../../PhilosophyLean/LanguageConstruction.lean#L86) · [原书 4.26](../Tractatus-lines.md#426)

若各原子在两赋值下都同真同假，则由它们造出的每个公式在两赋值下同值。

~~~text
∀(A : 𝒰) (u, v : A → 𝔹) . (∀(a : A) . u(a) = true ↔ v(a) = true) ⟶ (∀(p : Formula(A)) . eval(u, p) = eval(v, p))
~~~

**范围**　真值运算的范围取自这一语言。

### 3019

辅助引理　[`rowCount`](../../PhilosophyLean/LanguageConstruction.lean#L2253) · [原书 4.31](../Tractatus-lines.md#431)

长度 n 的名单产生的行数是二的 n 次方。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (as : List(A)) . len(rows(as)) = 2 ^ len(as)
~~~

**范围**　算列表的长度。若原子重复，行也可能重复。

### 3020

推论　[`coversRows`](../../PhilosophyLean/LanguageConstruction.lean#L2264) · [原书 4.31](../Tractatus-lines.md#431)

任给原子赋值，所生行中都有一行在名单覆盖的每项上与它一致。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (as : List(A)) (w : A → 𝔹) . ∃(v : A → 𝔹) . v ∈ rows(as) ∧ (∀(i : A) . i ∈ as ⟶ v(i) = w(i))
~~~

**范围**　名单以外可不同。

## 真值表的第三格

[4.43–4.442，参 5.101](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=123>)

> Das Fehlen dieses Abzeichens

真值行先让 p 变得最快。某一行没有 W，就表示与该行不合。书里横写成 WWFW，让原先空着的一格有了明写的值。

### 3009

例证　[`fourthTable`](../../PhilosophyLean/LanguageConstruction.lean#L1787) · [原书 4.442](../Tractatus-lines.md#4442)

按真真、假真、真假、假假这四行次序，非 p 或 q 给出真、真、假、真。

~~~text
[rows : List(𝔹 → 𝔹) ≔ (λ(x : 𝔹) . true) ∷ (λ(a : 𝔹) . a) ∷ (λ(a : 𝔹) . notᵦ(a)) ∷ (λ(x : 𝔹) . false) ∷ []] map(λ(w : 𝔹 → 𝔹) . eval(w, disj(neg(atom(false)), atom(true))), rows) = true ∷ true ∷ false ∷ true ∷ []
~~~

**范围**　只有第三行前真后假。交换中间两行而仍照读同一列会掉换蕴涵方向。

### 3022

辅助引理　[`twoRows`](../../PhilosophyLean/LanguageConstruction.lean#L2294) · [原书 4.442](../Tractatus-lines.md#4442)

按先 p 后 q 输入通用排表法，读取两列所得有序对列表与指定的四行相同。

~~~text
map(λ(w : 𝔹 → 𝔹) . ⟨w(false), w(true)⟩, rows(false ∷ true ∷ [])) = map(λ(w : 𝔹 → 𝔹) . ⟨w(false), w(true)⟩, ordered)
~~~

**范围**　按顺序比较，强于行的集合相同。

## 两端、可真可假、未取得解释

[4.46–4.4661，参 5.4733](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=124>)

> sinnlos

4.461 以「下雨或不下雨」说明没报天气，下一条又将两端留在符号体系内。先看每个用到的位置能否取得解释，再分别检验式子及其否定是否恒真。

### 3010

例证　[`extremes`](../../PhilosophyLean/LanguageConstruction.lean#L103) · [原书 4.46](../Tractatus-lines.md#446)

任取一式，同其否定作析取有效，作合取不可能真。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Valid(disj(p, neg(p))) ∧ Impossible(both(p, neg(p)))
~~~

**范围**　这给出两端各一种造法。

### 3011

概念与条件　[`distinguishesWorlds`](../../PhilosophyLean/LanguageConstruction.lean#L6230) · [原书 4.463](../Tractatus-lines.md#4463)

一式有真例也有假例，等价于存在两个赋值使其结果不同。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ↔ (∃(u, v : A → 𝔹) . eval(u, p) ≠ eval(v, p))
~~~

**范围**　只有在已解释的二值式上取此等价。

### 3012

概念与条件　[`failedRow`](../../PhilosophyLean/LanguageConstruction.lean#L6165) · [原书 4.46](../Tractatus-lines.md#446)

当原子可判等，恒真检验失败当且仅当存在使公式为假的赋值。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . test(p) = false ↔ (∃(w : A → 𝔹) . eval(w, p) = false)
~~~

**范围**　检验只须枚举该有限公式用到的原子。

### 3013

概念与条件　[`inspectBipolar`](../../PhilosophyLean/LanguageConstruction.lean#L6181) · [原书 4.4611](../Tractatus-lines.md#44611)

两次检验都有结果且都未通过，等价于能解释成一个既可真又可假的式子。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . inspect(a, p) = some(⟨false, false⟩) ↔ (∃(q : Formula(A)) . interpret(a, p) = some(q) ∧ Bipolar(q))
~~~

**范围**　未能配齐解释时连这对结果也得不到。

### 3014

概念与条件　[`inspectExtremes`](../../PhilosophyLean/LanguageConstruction.lean#L6194) · [原书 4.4611](../Tractatus-lines.md#44611)

仅原式通过恰为能解释成有效式，仅否定通过恰为能解释成不可能真的式子，两者不能同时通过。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . (inspect(a, p) = some(⟨true, false⟩) ↔ (∃(q : Formula(A)) . interpret(a, p) = some(q) ∧ Valid(q))) ∧ (inspect(a, p) = some(⟨false, true⟩) ↔ (∃(q : Formula(A)) . interpret(a, p) = some(q) ∧ Impossible(q))) ∧ inspect(a, p) ≠ some(⟨true, true⟩)
~~~

**范围**　检验不能单凭术语英译来决定什么是 unsinnig。

### 3015

概念与条件　[`neutralExactly`](../../PhilosophyLean/LanguageConstruction.lean#L1794) · [原书 4.465](../Tractatus-lines.md#4465)

一式恒真恰当把它与任一式合取，在每个赋值下都保持后者的真假。

~~~text
∀(I : 𝒰) (t : Formula(I)) . Valid(t) ↔ (∀(p : Formula(I)) (w : I → 𝔹) . Ground(both(t, p), w) ↔ Ground(p, w))
~~~

**范围**　4.465 由所说相同进到同一。这里到逐点真值相同为止。

## 两项的十六张真值表

[5.1–5.101，参 4.31、4.442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=127>)

> Wahrheitsgründe

两件事在印页上挨得很近。先定输入顺序，再让输出的四个位置各取 W 或 F。p 的输出列 WFWF 给回第一个输入。读到 5.11，目光要移到几个输出列中同为 W 的位置。

### 3016

概念与条件　[`allPrinted`](../../PhilosophyLean/LanguageConstruction.lean#L1930) · [原书 5.101](../Tractatus-lines.md#5101)

依目录的次序计算各公式的四格读数，整份列表等于录入的十六列。

~~~text
map(col, catalogue) = printed
~~~

**范围**　连次序也核对。另以德文 W、F 字串逐列比过。

### 3017

推论　[`exhaust`](../../PhilosophyLean/LanguageConstruction.lean#L1932) · [原书 5.101](../Tractatus-lines.md#5101)

任指定四个布尔值，排成一列就能在表中找到。

~~~text
∀(a, b, c, d : 𝔹) . a ∷ b ∷ c ∷ d ∷ [] ∈ printed
~~~

**范围**　此处检的是输出的完备。

### 3018

推论　[`fullTable`](../../PhilosophyLean/LanguageConstruction.lean#L1936) · [原书 5.101](../Tractatus-lines.md#5101)

任给两原子赋值上的一个布尔函数，目录中有式子在每个赋值上算出它。

~~~text
∀(f : (𝔹 → 𝔹) → 𝔹) . ∃(p : Formula(𝔹)) . p ∈ catalogue ∧ (∀(w : 𝔹 → 𝔹) . eval(w, p) = f(w))
~~~

**范围**　还用到四行穷尽两原子的输入。

### 3021

推论　[`sameOnRows`](../../PhilosophyLean/LanguageConstruction.lean#L2281) · [原书 5.101](../Tractatus-lines.md#5101)

若原子清单无遗漏，两个真值函数在所排各行上相等，当且仅当它们为同一函数。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (as : List(A)) . (∀(a : A) . a ∈ as) ⟶ (∀(f, g : (A → 𝔹) → 𝔹) . (∀(v : A → 𝔹) . v ∈ rows(as) ⟶ f(v) = g(v)) ↔ f = g)
~~~

**范围**　清单容许重复。缺项时只能保证所列行。

## 从真行看后果，从排除的行看所说的内容

[5.11–5.124，1922 年德文第 104、106 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)

> des zweiten Wahrheitsgründe des ersten

先出现的 p 是后果，q 是前提。由 q 到 p，真行可增加，被排除的行可减少。1921 年第 229 页铅字的两个序数倒过来，按它去数会影响单向推出。

### 3190

概念与条件　[`single_iff_inclusion`](../../PhilosophyLean/Wittgenstein.lean#L40) · [原书 5.12](../Tractatus-lines.md#512)

单前提 q 推出 p，恰当每个使 q 真的赋值也使 p 真。

~~~text
∀(Atom : 𝒰) (q, p : Formula(Atom)) . Consequence(q ∷ [], p) ↔ (∀(v : Atom → 𝔹) . Ground(q, v) ⟶ Ground(p, v))
~~~

**范围**　等价来自库内对推出的一般规定。5.12 的 wenn 只写出条件。

### 3024

推论　[`senseInclusion`](../../PhilosophyLean/LanguageConstruction.lean#L125) · [C38](../../READINGS.md#c38) · [原书 5.122](../Tractatus-lines.md#5122)

由 q 推出 p 等价于 p 排除的每个赋值也被 q 排除。

~~~text
∀(A : 𝒰) (q, p : Formula(A)) . Consequence(q ∷ [], p) ↔ ContentPart(p, q)
~~~

**范围**　用排除范围解释意义的包含，只在二值表内反向取补。

## 同时肯定两句的合取

[5.1241，参 4.46](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)

> keinen sinnvollen Satz

要把共同为真换成能找到一句同时肯定二者，最贴近本节的见证是合取。若合取处处真，它又落在 4.46 的界上。库内让第一支有真假两种可能来排除这一点。

### 3186

概念与条件　[`bothGround`](../../PhilosophyLean/LanguageConstruction.lean#L97) · [原书 5.1241](../Tractatus-lines.md#51241)

一行使合取真，恰当它使两支都真。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . Ground(both(p, q), w) ↔ Ground(p, w) ∧ Ground(q, w)
~~~

**范围**　合取在本语法中由否定和析取定义。

### 3025

推论　[`conjunctionContent`](../../PhilosophyLean/LanguageConstruction.lean#L140) · [原书 5.1241](../Tractatus-lines.md#51241)

合取所排除的行恰为至少一支排除的行。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . Excludes(both(p, q), w) ↔ Excludes(p, w) ∨ Excludes(q, w)
~~~

**范围**　允许两支都排除。

### 3023

推论　[`commonAssertion`](../../PhilosophyLean/LanguageConstruction.lean#L1954) · [C39](../../READINGS.md#c39) · [原书 5.1241](../Tractatus-lines.md#51241)

若 p 可真可假，则有一句可真可假且单独推出 p、q，恰当有赋值使 p、q 同真。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Bipolar(p) ⟶ ((∃(r : Formula(A)) . Bipolar(r) ∧ Consequence(r ∷ [], p) ∧ Consequence(r ∷ [], q)) ↔ (∃(w : A → 𝔹) . Ground(p, w) ∧ Ground(q, w)))
~~~

**范围**　对 q 没另加两可性。只把有义具体化为真值两可。

## 在记法上看出推断

[5.13–5.132](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)

> weder p, noch q

竖线取「两者都不」。把它写成同一结果再与自身相接，可把析取同否定的关系在纸上展开。末尾的全称例子要另取一族实例来读。

### 3191

概念与条件　[`nor_encodes_disjunction`](../../PhilosophyLean/Wittgenstein.lean#L49) · [原书 5.1311](../Tractatus-lines.md#51311)

把两式的或非再同自身作或非，每行都同原来的析取取值相同。

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) (v : Atom → 𝔹) . eval(v, nor(nor(p, q), nor(p, q))) = eval(v, disj(p, q))
~~~

**范围**　内层两式各用一次，外层重复整个内式。

### 3192

概念与条件　[`nor_encodes_negation`](../../PhilosophyLean/Wittgenstein.lean#L55) · [原书 5.1311](../Tractatus-lines.md#51311)

一式与自身或非等值于它的否定。

~~~text
∀(Atom : 𝒰) (p : Formula(Atom)) (v : Atom → 𝔹) . eval(v, nor(p, p)) = eval(v, neg(p))
~~~

**范围**　此句只需一个输入。

### 3193

推论　[`disjunctive_syllogism`](../../PhilosophyLean/Wittgenstein.lean#L61) · [原书 5.1311](../Tractatus-lines.md#51311)

由 p 或 q 和非 p 一同推出 q。

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) . Consequence(disj(p, q) ∷ neg(p) ∷ [], q)
~~~

**范围**　按有序前提表检验同时成立的行。

### 3194

推论　[`syllogism_in_nor_notation`](../../PhilosophyLean/Wittgenstein.lean#L77) · [原书 5.1311](../Tractatus-lines.md#51311)

以 N 表示或非。由 N(N(p,q),N(p,q)) 和 N(p,p) 可以推出 q。

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) . Consequence(nor(nor(p, q), nor(p, q)) ∷ nor(p, p) ∷ [], q)
~~~

**范围**　前一式表 p 或 q，后一式表非 p。结论仍用 q。

### 3195

反例　[`dropping_negation_fails`](../../PhilosophyLean/Wittgenstein.lean#L92) · [原书 5.1311](../Tractatus-lines.md#51311)

只给两个指定原子的析取，推不出第二项。

~~~text
¬Consequence(disj(atom(p), atom(q)) ∷ [], atom(q))
~~~

**范围**　取首真次假。这一例足以检验删去第二前提的改动。

### 3026

推论　[`generalToInstance`](../../PhilosophyLean/LanguageConstruction.lean#L219) · [原书 5.1311](../Tractatus-lines.md#51311)

给定一族公式，若每个否定实例都不真，则任取一个指标，其原实例为真。

~~~text
∀(A, B : 𝒰) (F : B → Formula(A)) (w : A → 𝔹) . jointDenial(λ(b : B) . neg(F(b)), w) ⟶ (∀(b : B) . Ground(F(b), w))
~~~

**范围**　取到实例须给指标，指标域空时得不到一个见证。

## 基本命题与互推

[5.134、5.14–5.141](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=129>)

> kein anderer

原子项可分别取值时，单独一项的成立还留着另一项的真假两种可能。到 5.141 要看两个方向的包含能否同时有。

### 3027

推论　[`distinctAtoms`](../../PhilosophyLean/LanguageConstruction.lean#L147) · [原书 5.134](../Tractatus-lines.md#5134)

在原子可判等的域中，两枚不同的原子，第一枚推不出第二枚。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (a, b : A) . a ≠ b ⟶ ¬Consequence(atom(a) ∷ [], atom(b))
~~~

**范围**　给赋值只翻转第二枚即可。自由赋值已经写进模型。

### 3187

推论　[`reciprocal`](../../PhilosophyLean/LanguageConstruction.lean#L156) · [原书 5.141](../Tractatus-lines.md#5141)

若两式各自推出另一式，则在任一赋值下取值相同。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(q ∷ [], p) ⟶ Consequence(p ∷ [], q) ⟶ (∀(w : A → 𝔹) . eval(w, p) = eval(w, q))
~~~

**范围**　这里得到真值函数逐点相等。5.141 的同一命题还涉及如何认符号。

## 从重合的位置读概率

[5.15–5.152，1922 年德文第 110 页，参 1933 年同页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=130>)

> Wahrheitsargumente

r 给 s 的概率以 r 的真行数为分母。印次会改变下面这句话的范围。1922 年举两个基本命题为例，1933 年直接以两个基本命题为主语。5.154 又另谈抽球的经验。

### 3028

推论　[`certaintyCount`](../../PhilosophyLean/LanguageConstruction.lean#L166) · [原书 5.15](../Tractatus-lines.md#515)

由 q 推出 p，则任意行表中 q、p 共同真的次数恰等于 q 真的次数。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(q ∷ [], p) ⟶ (∀(rows : List(A → 𝔹)) . countTrue(both(q, p), rows) = countTrue(q, rows))
~~~

**范围**　可含重复行。即使 q 从未真，计数也相等，此时比值未定。

### 3029

例证　[`ratios`](../../PhilosophyLean/LanguageConstruction.lean#L1968) · [原书 5.151](../Tractatus-lines.md#5151)

取 r 为 p 与另一原子的析取。r 给 p 的计数是二比三，p 给 r 的计数是二比二。

~~~text
[p : Formula(𝔹) ≔ atom(false)] [r : Formula(𝔹) ≔ disj(p, atom(true))] countTrue(both(r, p), ordered) = 2 ∧ countTrue(r, ordered) = 3 ∧ countTrue(both(p, r), ordered) = 2 ∧ countTrue(p, ordered) = 2
~~~

**范围**　共有真行不随方向改变，分母随之改变。

### 3188

例证　[`independentHalf`](../../PhilosophyLean/LanguageConstruction.lean#L185) · [原书 5.152](../Tractatus-lines.md#5152)

两原子的四行表里第一枚真有两行，两枚同真有一行。

~~~text
countTrue(both(atom(false), atom(true)), pairRows) = 1 ∧ countTrue(atom(false), pairRows) = 2
~~~

**范围**　表中四种组合各一次。

### 3030

例证　[`disjointComposite`](../../PhilosophyLean/LanguageConstruction.lean#L205) · [原书 5.152](../Tractatus-lines.md#5152)

三原子八行表中，第一枚真有四行，同时后两枚至少一枚真有三行。

~~~text
countTrue(both(atom(first), disj(atom(second), atom(third))), tripleRows) = 3 ∧ countTrue(atom(first), tripleRows) = 4
~~~

**范围**　三比四限定 1922 年一般说法的范围。1933 年的主语不含这个析取式。

## 相继应用的表示与效果

[5.242–5.254](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>)

> successiven Anwendung

给首项，另给从一项到紧接它那一项的规则。「如此等等」可用有限次迭代来读。即使两步后回到原来的真值表，纸面记号仍可一再写长。

### 3031

推论　[`leastSeries`](../../PhilosophyLean/LanguageConstruction.lean#L2300) · [原书 5.2522](../Tractatus-lines.md#52522)

x 由首项经有限次应用得到，等价于每个含首项并对运算封闭的性质都适用于 x。

~~~text
∀(A : 𝒰) (op : A → A) (a, x : A) . (∃(n : ℕ) . iterate(op, n, a) = x) ↔ (∀(P : A → Prop) . P(a) ⟶ (∀(y : A) . P(y) ⟶ P(op(y))) ⟶ P(x))
~~~

**范围**　次数可为零，运算取同一域上的全函数。

### 3032

推论　[`cancellation`](../../PhilosophyLean/LanguageConstruction.lean#L2317) · [原书 5.254](../Tractatus-lines.md#5254)

迭代否定 n 次使记号计数多 n。偶数次的值同原式，奇数次同一次否定。

~~~text
∀(A : 𝒰) (p : Formula(A)) (n : ℕ) (w : A → 𝔹) . strokes(iterate(neg, n, p)) = strokes(p) + n ∧ eval(w, iterate(neg, 2 · n, p)) = eval(w, p) ∧ eval(w, iterate(neg, 2 · n + 1, p)) = eval(w, neg(p))
~~~

**范围**　两种计数同时保留，消失说到取值这一步。

## 用整句填进真值表

[5.3–5.32](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>)

> Eine Wahrheitsfunktion

表上的字母可代表已有结构的句子。代换会限制实际到得了哪些行。整个计算仍给出从基本命题到真值的一个函数。

### 3033

推论　[`plugTruth`](../../PhilosophyLean/LanguageConstruction.lean#L2343) · [原书 5.3](../Tractatus-lines.md#53)

将诸基础句代入模式再求值，等于先算出它们的值再用这些值计算模式。

~~~text
∀(A, I : 𝒰) (base : I → Formula(A)) (p : Formula(I)) (w : A → 𝔹) . eval(w, plug(base, p)) = eval(λ(i : I) . eval(w, base(i)), p)
~~~

**范围**　从模式结构递归，基础句可以共享原子。

### 3035

例证　[`dependentInputs`](../../PhilosophyLean/LanguageConstruction.lean#L2357) · [原书 5.31](../Tractatus-lines.md#531)

两个自由输入的析取可真可假，改填同一句和它的否定后恒真。

~~~text
[d : Formula(𝔹) ≔ disj(atom(false), atom(true))] [b : 𝔹 → Formula(𝟙) ≔ λ(i : 𝔹) . if i = true then neg(atom(⋆)) else atom(⋆)] Bipolar(d) ∧ Valid(plug(b, d))
~~~

**范围**　原来两支都假的一行现在到不了。

### 3034

推论　[`combinedOperation`](../../PhilosophyLean/LanguageConstruction.lean#L2350) · [原书 5.32](../Tractatus-lines.md#532)

若外层位置可判等、有一项可取且有清单列尽，任一外层真值函数配任一组基础句，都可用二元 N 树表示。

~~~text
∀(A, I : 𝒰) (inst : DecidableEq(I)) (seed : I) (as : List(I)) . (∀(i : I) . i ∈ as) ⟶ (∀(f : (I → 𝔹) → 𝔹) (base : I → Formula(A)) . ∃(t : NTree(A)) . ∀(w : A → 𝔹) . eval(w, readN(t)) = f(λ(i : I) . eval(w, base(i))))
~~~

**范围**　一张表可以经过多层运算才算出。

## 交替定义和放回上下文

[5.41–5.442，参 5.451](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=134>)

> kreuzweisen Definierens

在否定之外选定析取，可写出蕴涵，再由蕴涵回写析取。5.441 改用量词的例子，此处的相同各查到什么程度，可从以下四式看出。

### 3036

推论　[`crossDefinition`](../../PhilosophyLean/LanguageConstruction.lean#L2370) · [原书 5.42](../Tractatus-lines.md#542)

以非 p 为前件、q 为后件的蕴涵同 p 或 q 等值。前件取双重否定 p，结果同 p 蕴涵 q 等值。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . eval(w, arrow(neg(p), q)) = eval(w, disj(p, q)) ∧ eval(w, arrow(neg(neg(p)), q)) = eval(w, arrow(p, q))
~~~

**范围**　两次都按已定义的蕴涵逐行计算。

### 3037

推论　[`inContext`](../../PhilosophyLean/LanguageConstruction.lean#L2375) · [原书 5.41](../Tractatus-lines.md#541)

每个位置换入两组逐行同值的句子，则整个模式在任何赋值下的结果不变。

~~~text
∀(A, I : 𝒰) (u, v : I → Formula(A)) (c : Formula(I)) . (∀(i : I) (w : A → 𝔹) . eval(w, u(i)) = eval(w, v(i))) ⟶ (∀(w : A → 𝔹) . eval(w, plug(u, c)) = eval(w, plug(v, c)))
~~~

**范围**　只允许原语法给出的真值运算。

### 3038

概念与条件　[`equalityInstance`](../../PhilosophyLean/LanguageConstruction.lean#L2381) · [原书 5.441](../Tractatus-lines.md#5441)

有 x 满足 F 又等于 a，恰当 a 满足 F。

~~~text
∀(O : 𝒰) (F : O → Prop) (a : O) . (∃(x : O) . F(x) ∧ x = a) ↔ F(a)
~~~

**范围**　此处借用 Lean 的相等代换。5.53 才进一步讨论记号怎样省去等号。

### 3039

推论　[`universalByDenial`](../../PhilosophyLean/LanguageConstruction.lean#L2388) · [原书 5.441](../Tractatus-lines.md#5441)

在一行上联合否定各个否定实例，恰当各个原实例都真。

~~~text
∀(A, I : 𝒰) (F : I → Formula(A)) (w : A → 𝔹) . jointDenial(λ(i : I) . neg(F(i)), w) ↔ (∀(i : I) . Ground(F(i), w))
~~~

**范围**　两个方向都用实例的二值解释。

## 括号改动的读数

[5.46–5.4611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=136>)

> Interpunktionen

维特根斯坦在谈最一般的组合形式时，连所有可能的加括号方式的效果也算在内。

### 3040

例证　[`bracketExample`](../../PhilosophyLean/LanguageConstruction.lean#L2396) · [原书 5.461](../Tractatus-lines.md#5461)

有三个句子和一个赋值，连续写两次蕴涵，先联左边与先联右边所得相异。

~~~text
∃(p, q, r : Formula(𝔹)) (w : 𝔹 → 𝔹) . eval(w, arrow(arrow(p, q), r)) ≠ eval(w, arrow(p, arrow(q, r)))
~~~

**范围**　三句都假即可。由读数有别推不到括号自身有独立所指。

## identisch 作为等号和形容词

[5.473、5.4733，参 4.4611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=137>)

> Sokrates ist identisch

只规定等号用法，仍没有规定一个形容词。「苏格拉底是相同的」所缺的这一项，既可在规约表中补，也可看它怎样影响较长句的解释。

### 3041

推论　[`identicalAsAdjective`](../../PhilosophyLean/LanguageConstruction.lean#L6038) · [原书 5.473](../Tractatus-lines.md#5473)

若一字形只在两项中的等号位置有用法，单看字形的标准不能处处吻合用法表。可增补其形容词用法，保留旧用法及等号栏原状。

~~~text
∀(S : 𝒰) (use : S → Role → Prop) (g : S) . use(g, identity) ⟶ ¬use(g, adjective) ⟶ ¬(∃(ok : S → Prop) . ∀(s : S) (r : Role) . ok(s) ↔ use(s, r)) ∧ (∃(added : S → Role → Prop) . added(g, adjective) ∧ (∀(s : S) (r : Role) . use(s, r) ⟶ added(s, r)) ∧ (∀(s : S) . added(s, identity) ↔ use(s, identity)))
~~~

**范围**　增列用法本身未指定哪种性质。

### 3042

概念与条件　[`inspectMissing`](../../PhilosophyLean/LanguageConstruction.lean#L6211) · [原书 5.4733](../Tractatus-lines.md#54733)

目标原子可判等时，两次检验合起来未给结果，恰当所用原子中至少有一个还缺解释。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . inspect(a, p) = none ↔ (∃(i : I) . i ∈ letters(p) ∧ a(i) = none)
~~~

**范围**　这一语法要求各项都解释。4.461 的重言式却可在解释齐备时出现。

### 3043

推论　[`futureAgreement`](../../PhilosophyLean/LanguageConstruction.lean#L6217) · [原书 5.4733](../Tractatus-lines.md#54733)

若 p 有一项缺解释，且有目标原子可取，非 p 和 p 蕴涵自身都尚无读数。能补成全表并保留原解释，且任一全映射都使后一式恒真。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . (∃(i : I) . i ∈ letters(p) ∧ a(i) = none) ⟶ (∀(defaultValue : A) . inspect(a, neg(p)) = none ∧ inspect(a, arrow(p, p)) = none ∧ (∃(f : I → A) . ∀(i : I) (x : A) . a(i) = some(x) ⟶ f(i) = x) ∧ (∀(f : I → A) . Valid(recode(f, arrow(p, p)))))
~~~

**范围**　补全后的共同结果没有替当前空位指定一个用法。

## 取值的给法和联合否定

[5.5–5.51](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=138>)

> direkte Aufzählung

直接列举只是一种办法。若给定一条生成法，系列可以没有末项。先分清 N 能否以一个整族作基础，再看否定这整族能否重写为有限式。

### 3044

推论　[`successiveN`](../../PhilosophyLean/LanguageConstruction.lean#L251) · [原书 5.5](../Tractatus-lines.md#55)

将任意现成公式改写为二元 N 树再读回去，每个赋值下保持原值。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . eval(w, readN(toN(p))) = eval(w, p)
~~~

**范围**　输入公式原已有限。

### 3045

推论　[`finiteDenial`](../../PhilosophyLean/LanguageConstruction.lean#L2407) · [原书 5.51](../Tractatus-lines.md#551)

给一个种子句和一份有限句表，可构出二元 N 树。树真当且仅当表中没有一句真。

~~~text
∀(A : 𝒰) (seed : Formula(A)) (ps : List(Formula(A))) (w : A → 𝔹) . Ground(readN(toN(denyList(seed, ps))), w) ↔ (∀(p : Formula(A)) . p ∈ ps ⟶ ¬Ground(p, w))
~~~

**范围**　空表用种子句与其否定作析取。

### 3046

推论　[`sameRange`](../../PhilosophyLean/LanguageConstruction.lean#L2419) · [原书 5.501](../Tractatus-lines.md#5501)

两种索引所给的公式相互都能找到相同的项，则任一赋值下联合否定等价。

~~~text
∀(A, I, J : 𝒰) (f : I → Formula(A)) (g : J → Formula(A)) . (∀(i : I) . ∃(j : J) . f(i) = g(j)) ⟶ (∀(j : J) . ∃(i : I) . g(j) = f(i)) ⟶ (∀(w : A → 𝔹) . jointDenial(f, w) ↔ jointDenial(g, w))
~~~

**范围**　无须指标一一对应。

### 3047

例证　[`evenSeries`](../../PhilosophyLean/LanguageConstruction.lean#L2433) · [原书 5.501](../Tractatus-lines.md#5501)

从 p 起逐次添双重否定，否定整个系列等价于非 p。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . jointDenial(λ(n : ℕ) . iterate(neg, 2 · n, p), w) ↔ Ground(neg(p), w)
~~~

**范围**　含第零项，后面各项同它等值。

### 3048

反例　[`noTreeForAll`](../../PhilosophyLean/LanguageConstruction.lean#L2440) · [原书 5.501](../Tractatus-lines.md#5501)

把每个自然数都作一枚独立原子，同时否定各自的否定，没有一棵有限二元 N 树能在所有赋值下给出相同结果。

~~~text
∀(t : NTree(ℕ)) . ¬(∀(w : ℕ → 𝔹) . Ground(readN(t), w) ↔ jointDenial(λ(i : ℕ) . neg(atom(i)), w))
~~~

**范围**　树只读有限多个位置。这一限制取决于树的元数与大小。

## 用有限初段代替全列

[5.501 第三种给法，参 5.2522、6.001](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=139>)

> Formenreihe

在无限列中找一截足以代替全列，先得查生成法会不会把今天等值的两项明天分开。

### 3081

推论　[`finiteCycle`](../../PhilosophyLean/LanguageConstruction.lean#L2951) · [原书 5.501](../Tractatus-lines.md#5501)

若运算把同表的式子仍送到同表的式子，且第 r 与 r 加正数 d 项同表，联合否定全列等价于只处理从零数起的前 r 加 d 项。

~~~text
∀(A : 𝒰) (op : Formula(A) → Formula(A)) (p : Formula(A)) . PreservesTables(op) ⟶ (∀(r, d : ℕ) . 0 < d ⟶ (∀(w : A → 𝔹) . eval(w, iterate(op, r + d, p)) = eval(w, iterate(op, r, p))) ⟶ (∀(w : A → 𝔹) . jointDenial(λ(n : ℕ) . iterate(op, n, p), w) ↔ jointDenial(λ(i : Fin(r + d)) . iterate(op, val(i), p), w)))
~~~

**范围**　所需的重复是整张表重复。

### 3082

例证　[`noDenialOfOrbit`](../../PhilosophyLean/LanguageConstruction.lean#L2981) · [原书 5.501](../Tractatus-lines.md#5501)

逐次只加一次否定，没有一次赋值能使全系列的联合否定为真。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . ¬jointDenial(λ(n : ℕ) . iterate(neg, n, p), w)
~~~

**范围**　起头两项就有 p 和非 p。

### 3083

反例　[`shapeSensitive`](../../PhilosophyLean/LanguageConstruction.lean#L2997) · [原书 5.501](../Tractatus-lines.md#5501)

一个看字形的规则先加两重否定，下一步遇复合式就给出非 p。首两项同表，却可否定首项而不能否定整列。

~~~text
[p : Formula(𝟙) ≔ atom(⋆)] [w : 𝟙 → 𝔹 ≔ λ(x : 𝟙) . false] (∀(v : 𝟙 → 𝔹) . eval(v, iterate(inspectSigns, 1, p)) = eval(v, p)) ∧ ¬PreservesTables(inspectSigns) ∧ jointDenial(λ(x : Fin(1)) . p, w) ∧ ¬jointDenial(λ(n : ℕ) . iterate(inspectSigns, n, p), w)
~~~

**范围**　该运算没有保持同表关系。

## 相对的句子与唯一的负面

[5.513–5.514](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=139>)

> ganz ausserhalb

用真行读取「完全在外」时，单看两式没有公共真行会留下多个候选。若再让候选收尽原式以外的真行，才能确定唯一的补集。

### 3049

例证　[`severalOpposites`](../../PhilosophyLean/LanguageConstruction.lean#L2452) · [原书 5.513](../Tractatus-lines.md#5513)

有三个可真可假的句子，后两句都不能与第一句同真，第二句仍推不出第三句。

~~~text
∃(p, q, r : Formula(𝔹)) . Bipolar(p) ∧ Bipolar(q) ∧ Bipolar(r) ∧ Apart(p, q) ∧ Apart(p, r) ∧ ¬Consequence(q ∷ [], r)
~~~

**范围**　取非 p 和「非 p 且 q」，后者少一行。

### 3050

推论　[`complementCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L2472) · [原书 5.513](../Tractatus-lines.md#5513)

q 与 p 不能同真且每个与 p 不能同真的句子都推出 q，恰当 q 的真行就是非 p 的真行。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Apart(p, q) ∧ (∀(r : Formula(A)) . Apart(p, r) ⟶ Consequence(r ∷ [], q)) ↔ (∀(w : A → 𝔹) . Ground(q, w) ↔ Ground(neg(p), w))
~~~

**范围**　第二个条件写明了这里给「完全」的解释。

## 全部取值、可能和存在

[5.52–5.525](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=140>)

> sämtliche Werte

先说由何种给法取全，再说把这些句子怎样运算。前者并未给定某一个实例在眼下为真。

### 3051

概念与条件　[`noInstance`](../../PhilosophyLean/LanguageConstruction.lean#L214) · [原书 5.52](../Tractatus-lines.md#552)

联合否定一个任意指标族，恰当不存在真实例。

~~~text
∀(A, B : 𝒰) (F : B → Formula(A)) (w : A → 𝔹) . jointDenial(F, w) ↔ ¬(∃(b : B) . Ground(F(b), w))
~~~

**范围**　指标域可以空。

### 3052

例证　[`possibleButNoInstance`](../../PhilosophyLean/LanguageConstruction.lean#L2497) · [原书 5.525](../Tractatus-lines.md#5525)

单元素域上有一族式子，其实例可真可假，仍有一行没有真实例。

~~~text
∃(f : 𝟙 → Formula(𝔹)) (w : 𝔹 → 𝔹) . (∃(x : 𝟙) . Bipolar(f(x))) ∧ jointDenial(f, w)
~~~

**范围**　使其为真的赋值与眼下的赋值分开选择。

## 普遍化描述后接上名字

[5.526–5.5262](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=141>)

> ein und nur ein

原文在引回名字以前写了恰有一个。若两物对一项描述完全对称，就还不能从该项中单独点出其一。

### 3053

推论　[`unnamedSymmetry`](../../PhilosophyLean/LanguageConstruction.lean#L2505) · [原书 5.526](../Tractatus-lines.md#5526)

两物对调而条件保持不变，则没有一个对象独自满足这条件。

~~~text
∀(P : 𝔹 → Prop) . (∀(x : 𝔹) . P(x) ↔ P(notᵦ(x))) ⟶ ¬(∃(a : 𝔹) . Singles(P, a))
~~~

**范围**　不变性是前提。整个结构可否无名描述还须另论。

## 两个空位上的同一和差异

[5.53–5.5321](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=142>)

> Gleichheitszeichen

异变量填异物的写法改变了存在句可用的见证。若准用相同的东西填两个位置，就得把同一变量连用两次的式子补写出来。随后「只有 a」和「恰有一个」所用点号的分组也有影响。

### 3054

推论　[`splitWitnesses`](../../PhilosophyLean/LanguageConstruction.lean#L2511) · [原书 5.532](../Tractatus-lines.md#5532)

二元条件有解，等价于有一对不同者合乎条件，或有一物在两位重填也合乎条件。

~~~text
∀(O : 𝒰) (F : O → O → Prop) . (∃(x, y : O) . F(x, y)) ↔ (∃(x, y : O) . x ≠ y ∧ F(x, y)) ∨ (∃(x : O) . F(x, x))
~~~

**范围**　Lean 中显写不等，解释原书的异变量。

### 3055

推论　[`onlyA`](../../PhilosophyLean/LanguageConstruction.lean#L2526) · [原书 5.5321](../Tractatus-lines.md#55321)

凡满足 F 者都等于 a，恰当有满足者就有 F a，且没有两个不同的满足者。

~~~text
∀(O : 𝒰) (F : O → Prop) (a : O) . (∀(x : O) . F(x) ⟶ x = a) ↔ ((∃(x : O) . F(x)) ⟶ F(a)) ∧ noTwo(F)
~~~

**范围**　没人满足时两边仍成立。

### 3056

推论　[`uniqueByExclusion`](../../PhilosophyLean/LanguageConstruction.lean#L2540) · [原书 5.5321](../Tractatus-lines.md#55321)

存在唯一满足 F 的对象，恰当至少一个满足且没有两个不同的满足者。

~~~text
∀(O : 𝒰) (F : O → Prop) . (∃(a : O) . Singles(F, a)) ↔ (∃(x : O) . F(x)) ∧ noTwo(F)
~~~

**范围**　前一项的条件句换成存在断言。

## 「p 是命题」作前提时

[5.5351，参 5.515](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=143>)

> als Hypothese

罗素用 p 蕴涵 p 把准许填的东西限制在命题上。此处按两边都有解释时才能算出蕴涵值的规约来检验维特根斯坦的理由。

### 3057

概念与条件　[`guardNoTest`](../../PhilosophyLean/LanguageConstruction.lean#L2555) · [原书 5.5351](../Tractatus-lines.md#55351)

自蕴涵返回真当且仅当输入已有布尔解释，永远不返回假。

~~~text
∀(x : Option(𝔹)) . (partialArrow(x, x) = some(true) ↔ (∃(b : 𝔹) . x = some(b))) ∧ partialArrow(x, x) ≠ some(false)
~~~

**范围**　输入不能成句时，返回没有结果。

### 3058

推论　[`guardedStatement`](../../PhilosophyLean/LanguageConstruction.lean#L2562) · [原书 5.5351](../Tractatus-lines.md#55351)

给 p 蕴涵 q 再加前提 p 蕴涵 p，连同未解释的情形，所得总与原来相同。

~~~text
∀(x, y : Option(𝔹)) . partialArrow(partialArrow(x, x), partialArrow(x, y)) = partialArrow(x, y)
~~~

**范围**　只检验这一个外层式。

## 「‘p’说 p」的两个位置

[5.54–5.5422](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=143>)

> A glaubt

先看以 p 的实际真假作唯一输入能否说明所报告的东西，再看从记号到所说的事逐项配合需要保持什么。两式都没有刻画谁是信念的主体。

### 3059

反例　[`reportNotUnary`](../../PhilosophyLean/LanguageConstruction.lean#L2570) · [原书 5.541](../Tractatus-lines.md#5541)

存在两份赋值，无论选哪个一元布尔函数，都不能把第一份中每句话的真值统一转成第二份里的真值。

~~~text
∃(w, v : 𝔹 → 𝔹) . ¬(∃(f : 𝔹 → 𝔹) . ∀(p : Formula(𝔹)) . eval(v, p) = f(eval(w, p)))
~~~

**范围**　第一份使两原子同真，第二份区分开它们。

### 3060

概念与条件　[`reportingMap`](../../PhilosophyLean/LanguageConstruction.lean#L2578) · [原书 5.542](../Tractatus-lines.md#5542)

按对应关系改写后所有句子取值与原先相同，当且仅当每个原子取值都相应。

~~~text
∀(A, I : 𝒰) (f : I → A) (v : I → 𝔹) (w : A → 𝔹) . (∀(p : Formula(I)) . eval(w, recode(f, p)) = eval(v, p)) ↔ (∀(i : I) . w(f(i)) = v(i))
~~~

**范围**　两边的赋值与对应关系已给定。

## 改变立方体的朝向

[5.5423](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=144>)

> Würfel

先注视 a 那些角时它们显得在前面。作者在把这例联系到知觉复合物时写着 wohl。

### 3061

例证　[`cubeAmbiguity`](../../PhilosophyLean/LanguageConstruction.lean#L2592) · [原书 5.5423](../Tractatus-lines.md#55423)

把八个顶点的深度位都倒过来，每一点都换了前后，任两点是否相邻保留。

~~~text
∀(p, q : 𝔹 × (𝔹 × 𝔹)) . (adjacent(reverseDepth(p), reverseDepth(q)) ↔ adjacent(p, q)) ∧ π₁(reverseDepth(p)) ≠ π₁(p)
~~~

**范围**　只对图的两次标注作计算，知觉到不同事实的说法还需解释。

## 二十七项的例子

[5.553–5.557](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=145>)

> 27-stelligen Relation

作者由罗素的简单关系谈项数，继而问这种问法本身能否成立。按一条造式规则可以分别试任意有限项数。

### 3062

例证　[`arbitraryArity`](../../PhilosophyLean/LanguageConstruction.lean#L2598) · [原书 5.5541](../Tractatus-lines.md#55541)

任给有限项数并指定其中一位，可以只翻转这一位，令原来各位全真变为并非全真。

~~~text
∀(n : ℕ) (i : Fin(n)) . ∃(x, y : Fin(n) → 𝔹) . x(i) ≠ y(i) ∧ (∀(j : Fin(n)) . j ≠ i ⟶ x(j) = y(j)) ∧ (∀(j : Fin(n)) . x(j) = true) ∧ ¬(∀(j : Fin(n)) . y(j) = true)
~~~

**范围**　算的是合取。应用中要不要用二十七项的简单关系留待确定。

## 我所能说到的范围

[5.6–5.641，参 5.62 的括注与 5.6331 的图](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=146>)

> Die Grenzen meiner Sprache

模型将命名限制为若干原子上的可及范围。这能检查整套句子能分辨什么。5.631 设想的书能记我的身体，主体同书中事物的关系要回到文本来读。

### 3063

概念与条件　[`limitsOfVocabulary`](../../PhilosophyLean/LanguageConstruction.lean#L227) · [原书 5.6](../Tractatus-lines.md#56)

两份赋值使所有能译入的公式取值相同，恰当在每个可命名位置上相同。

~~~text
∀(A, S : 𝒰) (name : S → A) (u, v : A → 𝔹) . (∀(p : Formula(S)) . eval(u, recode(name, p)) = eval(v, recode(name, p))) ↔ (∀(s : S) . u(name(s)) = v(name(s)))
~~~

**范围**　域内允许有命名没有触及的地方。

### 3064

推论　[`hiddenCoordinate`](../../PhilosophyLean/LanguageConstruction.lean#L2605) · [原书 5.633](../Tractatus-lines.md#5633)

原子可判等时，能使某处值变而一切译入句子值不变，恰当无名达到该处。

~~~text
∀(A, I : 𝒰) (inst : DecidableEq(A)) (name : I → A) (x : A) (w : A → 𝔹) . (∃(u : A → 𝔹) . u(x) ≠ w(x) ∧ (∀(p : Formula(I)) . eval(u, recode(name, p)) = eval(w, recode(name, p)))) ↔ ¬(∃(i : I) . name(i) = x)
~~~

**范围**　这一处仍是赋值域内的坐标，和 5.632 的界限所说有别。

## 从一张表到一个 N 式

[6–6.01，参 5.5](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=148>)

> allgemeine Form der Wahrheitsfunktion

先选要逐项询问的原子，表的每行化为分支，填完后再翻成二元 N 式。最后可以把别的树填入叶子。以下构造限定为有种子且可判等的有限问题。

### 3189

辅助引理　[`tableCorrect`](../../PhilosophyLean/LanguageConstruction.lean#L271) · [原书 6](../Tractatus-lines.md#6)

在清单外初值 v 与待测赋值 w 一致时，按名单和 v 为函数造的公式在 w 上的值就是函数在 w 上的值。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : A) (f : (A → 𝔹) → 𝔹) (as : List(A)) (w, v : A → 𝔹) . (∀(a : A) . ¬(a ∈ as) ⟶ v(a) = w(a)) ⟶ eval(w, tabulate(seed, f, as, v)) = f(w)
~~~

**范围**　清单内可逐枝重填，不必预先一致。这里只要清单有限。

### 3065

推论　[`everyFiniteTruthFunction`](../../PhilosophyLean/LanguageConstruction.lean#L292) · [原书 6.001](../Tractatus-lines.md#6001)

有可用原子、原子可判等且可用一份清单列尽时，每个真值函数都有一棵逐行表示它的二元 N 树。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : A) (as : List(A)) . (∀(a : A) . a ∈ as) ⟶ (∀(f : (A → 𝔹) → 𝔹) . ∃(t : NTree(A)) . ∀(w : A → 𝔹) . eval(w, readN(t)) = f(w))
~~~

**范围**　不覆盖以整族无穷输入一次作基础的情形。

### 3066

推论　[`transition`](../../PhilosophyLean/LanguageConstruction.lean#L2832) · [原书 6.002](../Tractatus-lines.md#6002)

把各基础树接进模式树再求值，与先按基础树给叶子赋值后求模式树的值相同。

~~~text
∀(A, I : 𝒰) (base : I → NTree(A)) (t : NTree(I)) (w : A → 𝔹) . eval(w, readN(graft(base, t))) = eval(λ(i : I) . eval(w, readN(base(i))), readN(t))
~~~

**范围**　任意给定的有限树即可。

### 3067

推论　[`finiteTransition`](../../PhilosophyLean/LanguageConstruction.lean#L2838) · [原书 6.01](../Tractatus-lines.md#601)

若外层位置可判等、有一项可取且清单列尽，对给定的基础树和任一外层真值函数，都有模式树接入后实现该函数。

~~~text
∀(A, I : 𝒰) (inst : DecidableEq(I)) (base : I → NTree(A)) (seed : I) (is : List(I)) . (∀(i : I) . i ∈ is) ⟶ (∀(f : (I → 𝔹) → 𝔹) . ∃(pattern : NTree(I)) . ∀(w : A → 𝔹) . eval(w, readN(graft(base, pattern))) = f(λ(i : I) . eval(w, readN(base(i)))))
~~~

**范围**　各基础树可以共享输入。

## 重复使用一个输入

[6.001、6.02，参 5.51](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>)

> Zeichenregeln

在二元 N 的两个位置都写进上一式，每一步使值翻转。把树完全展开，每回都把原来的字抄了两遍。

### 3068

推论　[`expandedCount`](../../PhilosophyLean/LanguageConstruction.lean#L2852) · [原书 6.01](../Tractatus-lines.md#601)

做 n 步后，N 出现次数加一等于起先次数加一再乘二的 n 次方。

~~~text
∀(A : 𝒰) (t : NTree(A)) (n : ℕ) . occurrences(iterate(repeatInput, n, t)) + 1 = (occurrences(t) + 1) · 2 ^ n
~~~

**范围**　若只指回已写的句子，计数另当别论。

### 3069

推论　[`returnTable`](../../PhilosophyLean/LanguageConstruction.lean#L2861) · [原书 6.02](../Tractatus-lines.md#602)

任给步数，再做两步，各行真值回到原值，展开后的 N 数却严格增加。

~~~text
∀(A : 𝒰) (t : NTree(A)) (n : ℕ) (w : A → 𝔹) . eval(w, readN(iterate(repeatInput, n + 2, t))) = eval(w, readN(iterate(repeatInput, n, t))) ∧ occurrences(iterate(repeatInput, n, t)) < occurrences(iterate(repeatInput, n + 2, t))
~~~

**范围**　给定原树，比较每一行。

### 3070

推论　[`iterationsAdd`](../../PhilosophyLean/LanguageConstruction.lean#L305) · [原书 6.02](../Tractatus-lines.md#602)

做 m 加 n 次等于先做 m 次，再把运算用在所得结果上 n 次。

~~~text
∀(A : 𝒰) (op : A → A) (m, n : ℕ) (a : A) . iterate(op, m + n, a) = iterate(op, n, iterate(op, m, a))
~~~

**范围**　计数可从零开始。

### 3074

推论　[`repeatedTail`](../../PhilosophyLean/LanguageConstruction.lean#L2928) · [原书 6.02](../Tractatus-lines.md#602)

若第 r 加 d 项同第 r 项相等，两项各再走 k 步仍相等。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) (r, d : ℕ) . iterate(op, r + d, x) = iterate(op, r, x) ⟶ (∀(k : ℕ) . iterate(op, (r + d) + k, x) = iterate(op, r + k, x))
~~~

**范围**　运算固定，d 可以是零。

## 由结果读回次数

[6.021–6.03](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>)

> Exponent einer Operation

作者以指数写连续运算的次数。若要从所得一项确定指数，还须查看这条系列有无回返或会合。

### 3071

推论　[`recoverCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L2881) · [原书 6.021](../Tractatus-lines.md#6021)

从首项起每次得到的结果唯一确定次数，恰当前进永不回到首项，且系列上两项的后继相等必推出这两项相等。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) . Recover(op, x) ↔ (∀(n : ℕ) . op(iterate(op, n, x)) ≠ x) ∧ (∀(m, n : ℕ) . op(iterate(op, m, x)) = op(iterate(op, n, x)) ⟶ iterate(op, m, x) = iterate(op, n, x))
~~~

**范围**　两个条件只管从指定首项可到达的项。

### 3072

推论　[`recoverSyntax`](../../PhilosophyLean/LanguageConstruction.lean#L2902) · [原书 6.021](../Tractatus-lines.md#6021)

在 N 的两位重写同一棵树，从原树出发所得的树能确定步数。

~~~text
∀(A : 𝒰) (t : NTree(A)) . Recover(repeatInput, t)
~~~

**范围**　保留展开的语法。

### 3073

反例　[`reversibleCycle`](../../PhilosophyLean/LanguageConstruction.lean#L2919) · [原书 6.021](../Tractatus-lines.md#6021)

真假翻转为单射，却无论从哪一个真值出发都不能由结果确定步数。

~~~text
(∀(a, b : 𝔹) . notᵦ(a) = notᵦ(b) ⟶ a = b) ∧ (∀(b : 𝔹) . ¬Recover(notᵦ, b))
~~~

**范围**　两步就回到开头。

### 3075

推论　[`exponentTest`](../../PhilosophyLean/LanguageConstruction.lean#L2934) · [原书 6.022](../Tractatus-lines.md#6022)

两个指数在每个自然数自映射、每个起点上给同一结果，恰当两数相等。

~~~text
∀(m, n : ℕ) . (∀(op : ℕ → ℕ) (x : ℕ) . iterate(op, m, x) = iterate(op, n, x)) ↔ m = n
~~~

**范围**　测试包含从零做后继。

## 用指数遍取系列

[6.031，参 4.1273、5.2522](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>)

> Theorie der Klassen

在只用首项、后继、变项、相等、否定、合取和遍取的语言内，把「每个含首项且对后继封闭的类都含它」改作某个自然数步数到达它，再估量 6.031 的解释范围。

### 3076

推论　[`termPosition`](../../PhilosophyLean/LanguageConstruction.lean#L6279) · [原书 6.031](../Tractatus-lines.md#6031)

若两份环境让各变项分别取指数与相应的迭代项，则先算任一项的指数再做迭代，与直接在系列里取值相同。

~~~text
∀(A : 𝒰) (op : A → A) (a : A) (σ : ℕ → ℕ) (τ : ℕ → A) . (∀(i : ℕ) . τ(i) = iterate(op, σ(i), a)) ⟶ (∀(t : IndexTerm) . locate(op, a, τ, t) = iterate(op, locate(succ, 0, σ, t), a))
~~~

**范围**　按项的首项、变项、后继三种形式归纳。

### 3077

推论　[`eliminateClasses`](../../PhilosophyLean/LanguageConstruction.lean#L6287) · [原书 6.031](../Tractatus-lines.md#6031)

在相应环境下，任一容许的句式用封闭类限定取值和直接用指数遍取，真值条件相同。

~~~text
∀(A : 𝒰) (op : A → A) (a : A) (σ : ℕ → ℕ) (τ : ℕ → A) . (∀(i : ℕ) . τ(i) = iterate(op, σ(i), a)) ⟶ (∀(p : SeriesQuestion) . withinClasses(op, a, τ, p) ↔ byPowers(op, a, σ, p))
~~~

**范围**　解释层仍用自然数。等式两边比的是运算结果。

### 3078

推论　[`arithmeticExactly`](../../PhilosophyLean/LanguageConstruction.lean#L6315) · [原书 6.031](../Tractatus-lines.md#6031)

对每份指数环境和每个句式，比较迭代结果与比较自然数给出相同真假，恰当迭代结果能确定指数。

~~~text
∀(A : 𝒰) (op : A → A) (a : A) . (∀(σ : ℕ → ℕ) (p : SeriesQuestion) . byPowers(op, a, σ, p) ↔ arithmetic(σ, p)) ↔ Recover(op, a)
~~~

**范围**　换掉相等比较的对象另需这一步。

### 3079

反例　[`twoStepOrbit`](../../PhilosophyLean/LanguageConstruction.lean#L6329) · [原书 6.031](../Tractatus-lines.md#6031)

每项异于它的第二后继在自然数上成立，应用真假翻转时两种系列解释都不成立。

~~~text
[p : SeriesQuestion ≔ all(neg(same(var(0), next(next(var(0))))))] arithmetic(λ(x : ℕ) . 0, p) ∧ ¬byPowers(notᵦ, false, λ(x : ℕ) . 0, p) ∧ ¬withinClasses(notᵦ, false, λ(x : ℕ) . false, p)
~~~

**范围**　取全称句，区别来自系列自身的周期。

### 3080

例证　[`beyondFiniteIndices`](../../PhilosophyLean/LanguageConstruction.lean#L6343) · [原书 6.03](../Tractatus-lines.md#603)

把自然数另添一项，后继在那一项不动。从零出发仍能读出次数且每步改变，另添项却不可到达。

~~~text
Recover(enlarged, some(0)) ∧ (∀(n : ℕ) . enlarged(iterate(enlarged, n, some(0))) ≠ iterate(enlarged, n, some(0))) ∧ (∃(z : Option(ℕ)) . enlarged(z) = z ∧ (∀(n : ℕ) . iterate(enlarged, n, some(0)) ≠ z))
~~~

**范围**　检验全域与由零生成的范围。罗素导论提出的无穷问题所涉还更广。

## 用符号认重言式

[6.113–6.1203，参 6.125–6.126](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=150>)

> am Symbol allein

不含通性记号时，把串中实际用到的字母读一遍就能定下要查的行数。6.1203 图上先接 W、F，再看整句输出接上哪些组合。

### 3085

推论　[`usesLetters`](../../PhilosophyLean/LanguageConstruction.lean#L3018) · [原书 6.113](../Tractatus-lines.md#6113)

两个赋值在句中出现的原子上相同，这个句子的真值就相同。

~~~text
∀(A : 𝒰) (p : Formula(A)) (u, v : A → 𝔹) . (∀(i : A) . i ∈ letters(p) ⟶ u(i) = v(i)) ⟶ eval(u, p) = eval(v, p)
~~~

**范围**　可以在所有别处有别。

### 3086

推论　[`testExactly`](../../PhilosophyLean/LanguageConstruction.lean#L3031) · [原书 6.125](../Tractatus-lines.md#6125)

能判别原子相等时，枚举检验返回真恰当所给有限式在一切赋值下真。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . test(p) = true ↔ Valid(p)
~~~

**范围**　不要求原子域有限。

### 3089

例证　[`diagram`](../../PhilosophyLean/LanguageConstruction.lean#L3082) · [原书 6.1203](../Tractatus-lines.md#61203)

按双语本依次读出蕴涵 WWFW、合取 WFFF、非「p 且非 q」WWFW。换 q 为 p，末式变成 WWWW。

~~~text
[p : Formula(𝔹) ≔ atom(false)] [q : Formula(𝔹) ≔ atom(true)] [col′ : Formula(𝔹) → List(𝔹) ≔ col] col′(arrow(p, q)) = true ∷ true ∷ false ∷ true ∷ [] ∧ col′(both(p, q)) = true ∷ false ∷ false ∷ false ∷ [] ∧ col′(neg(both(p, neg(q)))) = true ∷ true ∷ false ∷ true ∷ [] ∧ col′(neg(both(p, neg(p)))) = true ∷ true ∷ true ∷ true ∷ []
~~~

**范围**　输入依 WW、FW、WF、FF。末图 q 在左。1921 年第一幅带线图的标记不同。

## 把推断写成另一个式子

[6.12–6.1202，参 6.1221](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=150>)

> eine Tautologie ergeben

6.1201 的三个例子里，前两个可直接在有限式上检验。全称例子另需说明实例族的范围。

### 3087

推论　[`threeExamples`](../../PhilosophyLean/LanguageConstruction.lean#L3063) · [原书 6.1201](../Tractatus-lines.md#61201)

不矛盾式及把肯定前件连成的条件句有效。又若逐一否定实例后联合否定，则所取的那个实例成立。

~~~text
∀(A, I : 𝒰) (p, q : Formula(A)) (f : I → Formula(A)) (a : I) . Valid(neg(both(p, neg(p)))) ∧ Valid(arrow(both(arrow(p, q), p), q)) ∧ (∀(w : A → 𝔹) . jointDenial(λ(i : I) . neg(f(i)), w) ⟶ Ground(f(a), w))
~~~

**范围**　第三项由任给的指标取实例，不把族限在有限域。

### 3088

推论　[`counterRows`](../../PhilosophyLean/LanguageConstruction.lean#L3051) · [原书 6.1202](../Tractatus-lines.md#61202)

p 推出 q，恰当 p 与非 q 的合取不可能真。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(p ∷ [], q) ↔ Impossible(both(p, neg(q)))
~~~

**范围**　这就给出 6.1202 所说的另一做法。

### 3084

推论　[`consequenceAsTautology`](../../PhilosophyLean/LanguageConstruction.lean#L318) · [原书 6.1221](../Tractatus-lines.md#61221)

q 推出 p，恰当「非 q 或 p」有效。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(q ∷ [], p) ↔ Valid(disj(neg(q), p))
~~~

**范围**　这里 q 是前件。两个定理的字母次序有别。

## 观察与普遍

[6.1222–6.1233](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=152>)

> bestätigt werden können

先比较一次次观察与整张表上的恒真，再把一个赋值下遍及各物的成立同遍及赋值的成立分开。

### 3090

例证　[`observations`](../../PhilosophyLean/LanguageConstruction.lean#L3041) · [原书 6.1222](../Tractatus-lines.md#61222)

若所见各行某原子都真，它同它的排中式在这些行上一致。排中式有效，该原子却无效。

~~~text
∀(A : 𝒰) (a : A) (seen : List(A → 𝔹)) . (∀(w : A → 𝔹) . w ∈ seen ⟶ w(a) = true) ⟶ ([p : Formula(A) ≔ atom(a)] [t : Formula(A) ≔ disj(p, neg(p))] (∀(w : A → 𝔹) . w ∈ seen ⟶ eval(w, p) = eval(w, t)) ∧ Valid(t) ∧ ¬Valid(p))
~~~

**范围**　任给符合前提的一份观察清单。没有建模确认度的变化。

### 3091

例证　[`forAllAtOneWorld`](../../PhilosophyLean/LanguageConstruction.lean#L3094) · [原书 6.1231](../Tractatus-lines.md#61231)

对象域非空时，全体原子都真的条件可满足也可落空。各原子的排中式都真却在每个赋值上成立。

~~~text
∀(I : 𝒰) (a : I) . [every : (I → 𝔹) → Prop ≔ λ(w : I → 𝔹) . jointDenial(λ(i : I) . neg(atom(i)), w)] (∃(v : I → 𝔹) . every(v)) ∧ (∃(w : I → 𝔹) . ¬every(w)) ∧ (∀(w : I → 𝔹) . jointDenial(λ(i : I) . neg(disj(atom(i), neg(atom(i)))), w))
~~~

**范围**　同一个域内，每项分有自己的坐标。

## 记号重复的位置与逻辑形式

[6.124，参 3.342、5.134](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=153>)

> Gerüst der Welt

同一句中两处记号是否指到同一处，会影响可以同时给它们哪些真值。这层结构从一次恰巧取值相同里读不出来。

### 3092

推论　[`liftWorld`](../../PhilosophyLean/LanguageConstruction.lean#L6107) · [原书 6.124](../Tractatus-lines.md#6124)

若第二种配法合在一起的每一对位置第一种也合在一起，则第一种下任一赋值都能在第二种下找到一个赋值，重现所有改写句的真值。

~~~text
∀(I, A, B : 𝒰) (π : I → A) (ρ : I → B) . (∀(i, j : I) . ρ(i) = ρ(j) ⟶ π(i) = π(j)) ⟶ (∀(w : A → 𝔹) . ∃(v : B → 𝔹) . ∀(p : Formula(I)) . eval(v, recode(ρ, p)) = eval(w, recode(π, p)))
~~~

**范围**　从限制较多的一边转到较少的一边。

### 3093

推论　[`sameLogicalPatterns`](../../PhilosophyLean/LanguageConstruction.lean#L6123) · [原书 6.124](../Tractatus-lines.md#6124)

目标可判等时，两种配法使完全相同的模式恒真，恰当它们合并的位置对完全相同。

~~~text
∀(I, A, B : 𝒰) (inst : DecidableEq(A)) (inst′ : DecidableEq(B)) (π : I → A) (ρ : I → B) . (∀(p : Formula(I)) . Valid(recode(π, p)) ↔ Valid(recode(ρ, p))) ↔ (∀(i, j : I) . π(i) = π(j) ↔ ρ(i) = ρ(j))
~~~

**范围**　两边目标不必是同一域。

### 3094

推论　[`independentProjection`](../../PhilosophyLean/LanguageConstruction.lean#L6138) · [原书 6.124](../Tractatus-lines.md#6124)

两域可判等时，每个模式改写后恒真与原表检验通过等价，恰当不同位置从不合并。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(I)) (inst′ : DecidableEq(A)) (π : I → A) . (∀(p : Formula(I)) . Valid(recode(π, p)) ↔ test(p) = true) ↔ (∀(i, j : I) . π(i) = π(j) ⟶ i = j)
~~~

**范围**　要求所有模式都这样，单式偶然保值不够。

### 3095

反例　[`oneWorldNotStructure`](../../PhilosophyLean/LanguageConstruction.lean#L6148) · [原书 6.124](../Tractatus-lines.md#6124)

在各项都真的赋值处，合并两处同保留两处使一切句子同值，检验这两处关系的式子却只在合并后恒真。

~~~text
[same : 𝔹 → 𝔹 ≔ λ(x : 𝔹) . false] [facts : 𝔹 → 𝔹 ≔ λ(x : 𝔹) . true] (∀(p : Formula(𝔹)) . eval(facts, recode(same, p)) = eval(facts, recode(id, p))) ∧ Valid(recode(same, indicator(false, true))) ∧ ¬Valid(recode(id, indicator(false, true)))
~~~

**范围**　另取两处真值不同的行就能看出。

## 由起点推演与逐枝检查

[6.125–6.1262，参 6.1203](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=153>)

> berechnen

从已经认出的重言式继续推演，同直接把式中所用字母的两种可能逐枝查看，有不同的起点。

### 3096

推论　[`proofPreserves`](../../PhilosophyLean/LanguageConstruction.lean#L3111) · [原书 6.126](../Tractatus-lines.md#6126)

若基础式都有效、每一步都由前式推出后式，则由这些起点和步骤导出的式子都有效。

~~~text
∀(A : 𝒰) (base : Formula(A) → Prop) (step : Formula(A) → Formula(A) → Prop) . (∀(p : Formula(A)) . base(p) ⟶ Valid(p)) ⟶ (∀(p, q : Formula(A)) . step(p, q) ⟶ Consequence(p ∷ [], q)) ⟶ (∀(q : Formula(A)) . Derived(base, step, q) ⟶ Valid(q))
~~~

**范围**　一步只以一式为前提，未声称能导尽。

### 3097

推论　[`branchMeaning`](../../PhilosophyLean/LanguageConstruction.lean#L6363) · [原书 6.1203](../Tractatus-lines.md#61203)

原子可判等时，按清单展开的检验成立，恰当每个在清单外与初值一致的赋值都使式子真。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) (xs : List(A)) (v : A → 𝔹) . CheckTree(p, xs, v) ↔ (∀(u : A → 𝔹) . (∀(i : A) . ¬(i ∈ xs) ⟶ u(i) = v(i)) ⟶ Ground(p, u))
~~~

**范围**　从一张初表开始分枝，尚不要求列全。

### 3098

推论　[`checkFromSign`](../../PhilosophyLean/LanguageConstruction.lean#L6398) · [原书 6.126](../Tractatus-lines.md#6126)

按式中出现的原子全部展开，检验成立恰当公式有效。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . checks(p) ↔ Valid(p)
~~~

**范围**　原子可判等，式外的初值不再影响判断。

### 3099

推论　[`processAndResult`](../../PhilosophyLean/LanguageConstruction.lean#L6408) · [原书 6.1261](../Tractatus-lines.md#61261)

分枝检验成立恰当枚举行表的程序返回真。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . checks(p) ↔ test(p) = true
~~~

**范围**　原子可判等。等价只管接受哪些式子。

## 全称有效与从前提证明

[6.1263–6.127](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=154>)

> sein eigener Beweis

在模型里，把从前提表提取一句和对整式分枝检验列成两条不同的规则。另许肯定前件及合取的合拆。以下都要求原子可判等。

### 3100

推论　[`proofSound`](../../PhilosophyLean/LanguageConstruction.lean#L6420) · [原书 6.1263](../Tractatus-lines.md#61263)

用这些规则从前提表证明的式子，在前提同真的赋值上都真。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (Γ : List(Formula(A))) (p : Formula(A)) . Proof(Γ, p) ⟶ Consequence(Γ, p)
~~~

**范围**　推断还要实际有前件和蕴涵的证明。

### 3105

推论　[`consequenceProof`](../../PhilosophyLean/LanguageConstruction.lean#L6452) · [原书 6.1264](../Tractatus-lines.md#61264)

从任意有限前提表可证当且仅当在其所有同真行上真。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (Γ : List(Formula(A))) (p : Formula(A)) . Proof(Γ, p) ↔ Consequence(Γ, p)
~~~

**范围**　反向借分枝检验和合取。完备性限于这套规则。

### 3101

推论　[`ownProof`](../../PhilosophyLean/LanguageConstruction.lean#L6465) · [原书 6.1265](../Tractatus-lines.md#61265)

无前提可证等价于分枝检验成立。每句可从自身证明，可真可假的句子却不能无前提证明。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . (Proof([], p) ↔ checks(p)) ∧ Proof(p ∷ [], p) ∧ (Bipolar(p) ⟶ ¬Proof([], p))
~~~

**范围**　因此两种「自己证明自己」在这套记法中有不同的适用范围。

## 把诸基本律合成一句

[6.1271](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=155>)

> das logische Produkt

原文提到可以把弗雷格的基本律合取。取有限清单，空表时用种子句造重言式，先核对真值条件，再核对可证性。

### 3102

概念与条件　[`productGround`](../../PhilosophyLean/LanguageConstruction.lean#L3124) · [原书 6.1271](../Tractatus-lines.md#61271)

列表的合取在一行上真，恰当列表中各项在这一行上同真。

~~~text
∀(A : 𝒰) (p : Formula(A)) (ps : List(Formula(A))) (w : A → 𝔹) . Ground(product(p, ps), w) ↔ CommonGround(ps, w)
~~~

**范围**　另给的种子句只供空表使用。

### 3103

推论　[`onePremise`](../../PhilosophyLean/LanguageConstruction.lean#L3132) · [原书 6.1271](../Tractatus-lines.md#61271)

从整个列表推出 q 与只从合取推出 q 等价。

~~~text
∀(A : 𝒰) (seed : Formula(A)) (ps : List(Formula(A))) (q : Formula(A)) . Consequence(ps, q) ↔ Consequence(product(seed, ps) ∷ [], q)
~~~

**范围**　这里比较语义后果。

### 3104

推论　[`packProof`](../../PhilosophyLean/LanguageConstruction.lean#L6437) · [原书 6.1271](../Tractatus-lines.md#61271)

原子可判等时，在同一组前提下可证合取，恰当列表中每项皆可证。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : Formula(A)) (ps, Γ : List(Formula(A))) . Proof(Γ, product(seed, ps)) ↔ (∀(p : Formula(A)) . p ∈ ps ⟶ Proof(Γ, p))
~~~

**范围**　由合取规则合并、拆取证明。

### 3106

推论　[`oneStartingFormula`](../../PhilosophyLean/LanguageConstruction.lean#L6461) · [原书 6.1271](../Tractatus-lines.md#61271)

原子可判等时，在原前提下可证与在单独以其合取为前提时可证等价。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : Formula(A)) (Γ : List(Formula(A))) (p : Formula(A)) . Proof(Γ, p) ↔ Proof(product(seed, Γ) ∷ [], p)
~~~

**范围**　不保证篇幅和辨认难度相同。

## 等式在应用中充当的替换

[6.211–6.2323，参 6.24](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=155>)

> ersetzbar

把连续接写、重复若干次的表达式放回一段运算。应用时最后说出的还可以是结果具有什么性质。这里的上下文只按接写和重复来构成。

### 3108

推论　[`normalize`](../../PhilosophyLean/LanguageConstruction.lean#L3159) · [原书 6.231](../Tractatus-lines.md#6231)

任一操作表达式作用在起点上，所得等于按它的总步数迭代基本运算。

~~~text
∀(A : 𝒰) (s : Script) (op : A → A) (x : A) . run(op, s, x) = iterate(op, amount(s), x)
~~~

**范围**　只有一种基本运算。

### 3109

推论　[`sameAmount`](../../PhilosophyLean/LanguageConstruction.lean#L3183) · [原书 6.23](../Tractatus-lines.md#623)

总步数相等的表达式填回任一个允许的上下文，总步数仍相等。

~~~text
∀(s, t : Script) . amount(s) = amount(t) ⟶ (∀(c : Frame) . amount(fill(c, s)) = amount(fill(c, t)))
~~~

**范围**　这一步只算写法，不指定基本运算。

### 3110

推论　[`interchangeable`](../../PhilosophyLean/LanguageConstruction.lean#L3189) · [原书 6.23](../Tractatus-lines.md#623)

在所有这些上下文、自然数自映射和起点下总能互换，恰当总步数相等。

~~~text
∀(s, t : Script) . (∀(c : Frame) (op : ℕ → ℕ) (x : ℕ) . run(op, fill(c, s), x) = run(op, fill(c, t), x)) ↔ amount(s) = amount(t)
~~~

**范围**　反向用空上下文和后继运算。

### 3111

推论　[`appliedEquality`](../../PhilosophyLean/LanguageConstruction.lean#L3202) · [原书 6.211](../Tractatus-lines.md#6211)

总步数相等则任取域、上下文、运算、起点和结果性质，替换前后性质是否成立相同。

~~~text
∀(A : 𝒰) (s, t : Script) . amount(s) = amount(t) ⟶ (∀(c : Frame) (op : A → A) (x : A) (fact : A → Prop) . fact(run(op, fill(c, s), x)) ↔ fact(run(op, fill(c, t), x)))
~~~

**范围**　性质只取决于结果。

## 知道所指和判定同指

[6.2321–6.2331](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=156>)

> ihre Bedeutung kenne

把「知道」缩为现有资料排除了哪些命名办法。先在给出相同资料的各个解释间比较，再问能否实际按编码判别。

### 3112

推论　[`comparisonFromValues`](../../PhilosophyLean/LanguageConstruction.lean#L6482) · [原书 6.2322](../Tractatus-lines.md#62322)

资料分别固定两项的所指，就能固定两项是否同指。

~~~text
∀(W, I, O : 𝒰) (info : W → I) (x, y : W → O) . Determines(info, x) ⟶ Determines(info, y) ⟶ Settles(info, x, y)
~~~

**范围**　同样一份资料下检验，不计认出所需的时间。

### 3113

推论　[`comparisonWithStandards`](../../PhilosophyLean/LanguageConstruction.lean#L6487) · [原书 6.2322](../Tractatus-lines.md#62322)

资料固定一项所指，恰当对每个恒定的参照物，都固定该项是否同它相同。

~~~text
∀(W, I, O : 𝒰) (info : W → I) (x : W → O) . Determines(info, x) ↔ (∀(a : O) . Settles(info, x, λ(x′ : W) . a))
~~~

**范围**　需容许取每个参照物。

### 3114

反例　[`pairKnownAlone`](../../PhilosophyLean/LanguageConstruction.lean#L6494) · [原书 6.2322](../Tractatus-lines.md#62322)

看不出两种解释有别的资料仍可确定两项始终异指，尽管两项各自所指都未定。

~~~text
[info : 𝔹 → 𝟙 ≔ λ(x : 𝔹) . ⋆] Settles(info, id, notᵦ) ∧ ¬Determines(info, id) ∧ ¬Determines(info, notᵦ)
~~~

**范围**　在两次解释中交换真假两值。

### 3115

推论　[`compareByCode`](../../PhilosophyLean/LanguageConstruction.lean#L6503) · [原书 6.2322](../Tractatus-lines.md#62322)

编码可判等时，存在只看两个码就正确报告原物是否相等的判法，恰当编码为单射。

~~~text
∀(I, O : 𝒰) (inst : DecidableEq(I)) (code : O → I) . (∃(c : I → I → 𝔹) . ∀(x, y : O) . c(code(x), code(y)) = true ↔ x = y) ↔ (∀(x, y : O) . code(x) = code(y) ⟶ x = y)
~~~

**范围**　同码则判法不能因原物而异。

### 3116

推论　[`compareByOutcome`](../../PhilosophyLean/LanguageConstruction.lean#L6517) · [原书 6.2322](../Tractatus-lines.md#62322)

迭代结果可判等时，存在只凭两个结果判明步数相等的办法，恰当系列不回首项且后继在系列上单射。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (op : A → A) (a : A) . (∃(c : A → A → 𝔹) . ∀(m, n : ℕ) . c(iterate(op, m, a), iterate(op, n, a)) = true ↔ m = n) ↔ (∀(n : ℕ) . op(iterate(op, n, a)) ≠ a) ∧ (∀(m, n : ℕ) . op(iterate(op, m, a)) = op(iterate(op, n, a)) ⟶ iterate(op, m, a) = iterate(op, n, a))
~~~

**范围**　固定同一运算、同一起点。

### 3118

例证　[`speakerAndListener`](../../PhilosophyLean/LanguageConstruction.lean#L6532) · [原书 6.2322](../Tractatus-lines.md#62322)

看得见一个布尔值就能确定它、常真以及二者相等与否。看不见它时相等与否未定，且可用一条有真有假的句子报告这项相等。

~~~text
[entry : (𝟙 → 𝔹) → 𝔹 ≔ λ(w : 𝟙 → 𝔹) . w(⋆)] [fixed : (𝟙 → 𝔹) → 𝔹 ≔ λ(x : 𝟙 → 𝔹) . true] Determines(entry, entry) ∧ Determines(entry, fixed) ∧ Settles(entry, entry, fixed) ∧ ¬Settles(λ(x : 𝟙 → 𝔹) . ⋆, entry, fixed) ∧ (∃(p : Formula(𝟙)) . Bipolar(p) ∧ (∀(w : 𝟙 → 𝔹) . Ground(p, w) ↔ entry(w) = fixed(w)))
~~~

**范围**　把资料分给两位参与者是附加解释。

## 展开二乘二

[6.2341–6.241，参 6.021](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=156>)

> Substitutionsmethode

以运算的幂再取幂来定义指数相乘。不同写法经替换得到同一结果，若只试一个固定运算，反过来便会漏掉步数的差别。

### 3117

推论　[`compareTheScripts`](../../PhilosophyLean/LanguageConstruction.lean#L6525) · [原书 6.24](../Tractatus-lines.md#624)

程序判总步数相等恰当所有容许上下文中对自然数的任一操作和起点都能互换。

~~~text
∀(s, t : Script) . decide(amount(s) = amount(t)) = true ↔ (∀(c : Frame) (op : ℕ → ℕ) (x : ℕ) . run(op, fill(c, s), x) = run(op, fill(c, t), x))
~~~

**范围**　总步数是可判等的自然数。

### 3107

推论　[`iterationsMultiply`](../../PhilosophyLean/LanguageConstruction.lean#L311) · [原书 6.241](../Tractatus-lines.md#6241)

做 m 乘 n 步等于把做 m 步这件事当作一次，连续做 n 次。

~~~text
∀(A : 𝒰) (op : A → A) (m, n : ℕ) (a : A) . iterate(op, m · n, a) = iterate(iterate(op, m), n, a)
~~~

**范围**　对任一自映射成立，包括零步。

### 3119

推论　[`twoByTwo`](../../PhilosophyLean/LanguageConstruction.lean#L3208) · [原书 6.241](../Tractatus-lines.md#6241)

从二乘二次，经二次的二次、两个两步相接、四步接写，到四次运算，逐处所得相等。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) . [one : Script ≔ stroke] [two : Script ≔ chain(one, one)] [four : Script ≔ chain(chain(two, one), one)] run(op, power(one, 2 · 2), x) = run(op, power(power(one, 2), 2), x) ∧ run(op, power(power(one, 2), 2), x) = run(op, chain(two, two), x) ∧ run(op, chain(two, two), x) = run(op, four, x) ∧ run(op, four, x) = run(op, power(one, 4), x)
~~~

**范围**　在作用结果上核对各组改写。

### 3120

反例　[`fixedOperationFails`](../../PhilosophyLean/LanguageConstruction.lean#L3220) · [原书 6.241](../Tractatus-lines.md#6241)

不动与做两步的次数有别。若基本运算固定成真假翻转，放回各个框架对每个初值仍得相同结果。

~~~text
[twice : Script ≔ power(stroke, 2)] amount(idle) ≠ amount(twice) ∧ (∀(c : Frame) (b : 𝔹) . run(notᵦ, fill(c, idle), b) = run(notᵦ, fill(c, twice), b))
~~~

**范围**　固定一种运算，和上一条的一般等式有不同强度。

## 极小律和守恒律的形式

[6.31–6.34](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=157>)

> Gesetz der kleinsten Wirkung

先能说将比较某个量怎样取最小值，然后才有一条确定的极小律。类似地，守恒也得说明守恒的量。以下只各取两个选择。

### 3121

推论　[`significantLaw`](../../PhilosophyLean/LanguageConstruction.lean#L4016) · [原书 6.31](../Tractatus-lines.md#631)

若一句可真可假，又把先天可知限定在有效式中，则这句既非有效也非不可能，且不属先天可知。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ⟶ (∀(prior : Formula(A) → Prop) . (∀(q : Formula(A)) . prior(q) ⟶ Valid(q)) ⟶ ¬Valid(p) ∧ ¬Impossible(p) ∧ ¬prior(p))
~~~

**范围**　先天可知的限制是加给模型的前提。

### 3122

例证　[`minimumForm`](../../PhilosophyLean/LanguageConstruction.lean#L4026) · [原书 6.321](../Tractatus-lines.md#6321)

两条路径不论怎样给自然数成本，总能找到最小者。没有一条路径对所有给法最小，也有两条同为最小的给法。

~~~text
(∀(cost : 𝔹 → ℕ) . ∃(path : 𝔹) . Least(cost, path)) ∧ ¬(∃(path : 𝔹) . ∀(cost : 𝔹 → ℕ) . Least(cost, path)) ∧ (∃(cost : 𝔹 → ℕ) . Least(cost, true) ∧ Least(cost, false))
~~~

**范围**　只是极小形式，未写作用量。

### 3123

例证　[`conservationForm`](../../PhilosophyLean/LanguageConstruction.lean#L4042) · [原书 6.33](../Tractatus-lines.md#633)

能选前后两张表，使一项保持、另一项变化，而且没有一项在此前表和所有后表间都保持。

~~~text
∃(before, after : 𝔹 → 𝔹) . Conserved(before, after, false) ∧ ¬Conserved(before, after, true) ∧ ¬(∃(q : 𝔹) . ∀(next : 𝔹 → 𝔹) . Conserved(before, next, q))
~~~

**范围**　量和数值各只有两种。

## 方格网所容许的图形

[6.341–6.342](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=157>)

> quadratischen Netzwerk

给每格一种颜色。遇到两张形状有别的网，先看一张网把哪些点放在一起，再问另一张会不会在同一格里合并这些点以外的点。

### 3124

推论　[`meshExact`](../../PhilosophyLean/LanguageConstruction.lean#L336) · [原书 6.341](../Tractatus-lines.md#6341)

每格有指定的本格代表点时，整图可按格精确着色恰当同格总同色。

~~~text
∀(A, B : 𝒰) (cell : A → B) (representative : B → A) . (∀(b : B) . cell(representative(b)) = b) ⟶ (∀(ink : A → 𝔹) . (∃(paint : B → 𝔹) . ∀(x : A) . paint(cell(x)) = ink(x)) ↔ (∀(x, y : A) . cell(x) = cell(y) ⟶ ink(x) = ink(y)))
~~~

**范围**　要求逐点吻合。

### 3130

推论　[`finerExactly`](../../PhilosophyLean/LanguageConstruction.lean#L4054) · [原书 6.342](../Tractatus-lines.md#6342)

若 b 格号可判等、c 每格有代表点，所有用 b 能精画的图都能用 c 精画，恰当每个 c 格里的点总在同个 b 格里。

~~~text
∀(A, B, C : 𝒰) (inst : DecidableEq(B)) (b : A → B) (c : A → C) (rep : C → A) . (∀(z : C) . c(rep(z)) = z) ⟶ ((∀(ink : A → 𝔹) . Exact(b, ink) ⟶ Exact(c, ink)) ↔ (∀(x, y : A) . c(x) = c(y) ⟶ b(x) = b(y)))
~~~

**范围**　对所有着色作比较。

### 3131

例证　[`crossingGrids`](../../PhilosophyLean/LanguageConstruction.lean#L4068) · [原书 6.342](../Tractatus-lines.md#6342)

三位各取真假。照首位着色，按首位分成的两格能精画，按余两位分成的四格不能。改照余两位中的第一位着色，四格能精画，两格不能。

~~~text
[b : 𝔹 × (𝔹 × 𝔹) → 𝔹 ≔ λ(x : 𝔹 × (𝔹 × 𝔹)) . π₁(x)] [c : 𝔹 × (𝔹 × 𝔹) → 𝔹 × 𝔹 ≔ λ(x : 𝔹 × (𝔹 × 𝔹)) . π₂(x)] (Exact(b, b) ∧ ¬Exact(c, b)) ∧ Exact(c, λ(x : 𝔹 × (𝔹 × 𝔹)) . π₁(c(x))) ∧ ¬Exact(b, λ(x : 𝔹 × (𝔹 × 𝔹)) . π₁(c(x)))
~~~

**范围**　三位各二值，格数多的一张也会把另一张分开的点合并。

## 任意加细与固定一层

[6.341–6.342](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=158>)

> bestimmter Feinheit

把坐标取成零和从二分之一开始一路减半的点。第 n 层留下每轴开头 n 个非零读数，余下暂同零一格。现在可以把要求逐点相合的范围写清楚。

### 3125

推论　[`gridStep`](../../PhilosophyLean/LanguageConstruction.lean#L4094) · [原书 6.341](../Tractatus-lines.md#6341)

先取第 n 层格号再按较粗或同样细的第 m 层取格号，等于直接取第 m 层。

~~~text
∀(m, n : ℕ) . m ≤ n ⟶ (∀(x : Point) . square(m, square(n, x)) = square(m, x))
~~~

**范围**　格号本身也取在这组点上。

### 3126

概念与条件　[`stableColour`](../../PhilosophyLean/LanguageConstruction.lean#L4106) · [原书 6.342](../Tractatus-lines.md#6342)

指定层能精确画出某着色，恰当各点颜色同它所在格的代表点颜色相同。

~~~text
∀(ink : Point → 𝔹) (n : ℕ) . Exact(square(n), ink) ↔ (∀(x : Point) . ink(square(n, x)) = ink(x))
~~~

**范围**　代表点取格号所指位置。

### 3127

推论　[`finitePrecision`](../../PhilosophyLean/LanguageConstruction.lean#L4114) · [原书 6.341](../Tractatus-lines.md#6341)

给任意有限样点，存在一层，从这层起任意着色在各样点都能读准。

~~~text
∀(sample : List(Point)) . ∃(m : ℕ) . ∀(n : ℕ) . m ≤ n ⟶ (∀(ink : Point → 𝔹) (x : Point) . x ∈ sample ⟶ ink(square(n, x)) = ink(x))
~~~

**范围**　层数可依赖样点，无须依赖颜色。

### 3128

推论　[`finiteObservation`](../../PhilosophyLean/LanguageConstruction.lean#L4170) · [原书 6.341](../Tractatus-lines.md#6341)

给任一有限观察式，存在一层，自此任意着色由格号读回所得的式值与原来相同。

~~~text
∀(p : Formula(Point)) . ∃(m : ℕ) . ∀(n : ℕ) . m ≤ n ⟶ (∀(ink : Point → 𝔹) . eval(λ(x : Point) . ink(square(n, x)), p) = eval(ink, p))
~~~

**范围**　把前项用于式中出现的点。

### 3129

反例　[`noFinalGrid`](../../PhilosophyLean/LanguageConstruction.lean#L4135) · [原书 6.342](../Tractatus-lines.md#6342)

有固定着色，任取有限样点都有一层读准全部样点，却没有一层逐点画准整幅。

~~~text
(∀(sample : List(Point)) . ∃(n : ℕ) . ∀(x : Point) . x ∈ sample ⟶ dot(square(n, x)) = dot(x)) ∧ (∀(n : ℕ) . ¬Exact(square(n), dot))
~~~

**范围**　稀疏点例，衡量的是点值。

## 任意物质点

[6.343–6.35](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=158>)

> materiellen Punkten

力学的一般叙述不专指这个物质点。把指标换一套，看一条规律是否还排除某些实际状况。

### 3132

推论　[`generalRenaming`](../../PhilosophyLean/LanguageConstruction.lean#L4149) · [原书 6.3432](../Tractatus-lines.md#63432)

只要每个旧指标都有对应的新指标，按新指标遍取与按旧指标遍取给出相同条件。

~~~text
∀(A, B, I : 𝒰) (f : I → Formula(A)) (g : B → I) . (∀(i : I) . ∃(b : B) . g(b) = i) ⟶ (∀(w : A → 𝔹) . law(λ(b : B) . f(g(b)), w) ↔ law(f, w))
~~~

**范围**　允许重名。

### 3133

例证　[`generalStillExcludes`](../../PhilosophyLean/LanguageConstruction.lean#L4160) · [原书 6.3431](../Tractatus-lines.md#63431)

有一指标且可判等时，两次赋值能只在该处相异，使全体原子真这一条件先成立后落空。

~~~text
∀(I : 𝒰) (inst : DecidableEq(I)) (a : I) . ∃(u, v : I → 𝔹) . law(atom, u) ∧ ¬law(atom, v) ∧ (∀(i : I) . i ≠ a ⟶ u(i) = v(i))
~~~

**范围**　一般形式仍容许排除一个具体情形。

## 进程的比较

[6.36–6.3611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=159>)

> Gang des Chronometers

在谈钟的走动以前先试「有自然律」的读法。若每日都能另给一条读数，一张记录就足够。若给相同状态要接相同结果，记录便可能不合。

### 3134

概念与条件　[`uniformCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L4180) · [原书 6.361](../Tractatus-lines.md#6361)

存在只依当前状态统一给出后继的函数，恰当记录中任何两次同态后面仍同态。

~~~text
∀(s : ℕ → 𝔹) . Uniform(s) ↔ (∀(i, j : ℕ) . s(i) = s(j) ⟶ s(i + 1) = s(j + 1))
~~~

**范围**　自然数时刻，状态二值。

### 3135

例证　[`lawFamilyMatters`](../../PhilosophyLean/LanguageConstruction.lean#L4205) · [原书 6.36](../Tractatus-lines.md#636)

每份记录都能按时刻给出下一值。恒假可只由当前值接下去，前两项假再一直真的记录做不到。

~~~text
(∀(s : ℕ → 𝔹) . ∃(f : ℕ → 𝔹) . ∀(t : ℕ) . f(t) = s(t + 1)) ∧ Uniform(λ(x : ℕ) . false) ∧ ¬Uniform(λ(t : ℕ) . decide(2 ≤ t))
~~~

**范围**　第零和第一项同假而后继有别。

### 3136

推论　[`clockComparison`](../../PhilosophyLean/LanguageConstruction.lean#L4214) · [原书 6.3611](../Tractatus-lines.md#63611)

对钟的自然数读数作严格递增改刻，先后不变。存在单看读数就能分开两事的布尔检验，恰当读数不同。

~~~text
∀(A : 𝒰) (clock : A → ℕ) (rescale : ℕ → ℕ) . (∀(i, j : ℕ) . i < j ⟶ rescale(i) < rescale(j)) ⟶ (∀(x, y : A) . (rescale(clock(x)) < rescale(clock(y)) ↔ clock(x) < clock(y)) ∧ ((∃(test : ℕ → 𝔹) . test(clock(x)) ≠ test(clock(y))) ↔ clock(x) ≠ clock(y)))
~~~

**范围**　时距比未要求保持。

### 3137

推论　[`markedAlternative`](../../PhilosophyLean/LanguageConstruction.lean#L4233) · [原书 6.3611](../Tractatus-lines.md#63611)

给两个选择各配一个可判等标记，能只看标记唯一挑中一个，恰当两标记不同。

~~~text
∀(A : 𝒰) (mark : 𝔹 → A) (inst : DecidableEq(A)) . (∃(test : A → Prop) (a : 𝔹) . Singles(λ(x : 𝔹) . test(mark(x)), a)) ↔ mark(false) ≠ mark(true)
~~~

**范围**　单独描述的条件还未解释事件为何发生。

## 左右手与带标记的线段

[6.36111，参康德《导论》§13](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=159>)

> rechten und linken Hand

书图中小圈配小圈、叉配叉。保留这一指定，等长能由一维读数检出，可否叠合须说明允许怎样移动。

### 3138

例证　[`oppositeSegments`](../../PhilosophyLean/LanguageConstruction.lean#L4253) · [原书 6.36111](../Tractatus-lines.md#636111)

正整数长度 d 的两段从零到 d、从 b 到 b 减 d，长度相同，平移不能同时对上两处标记。在平面转半周再平移即可。

~~~text
∀(b, d : ℤ) . 0 < d ⟶ b − (b − d) = d ∧ ¬(∃(t : ℤ) . 0 + t = b ∧ d + t = b − d) ∧ move(b, turn(turn(⟨0, 0⟩))) = ⟨b, 0⟩ ∧ move(b, turn(turn(⟨d, 0⟩))) = ⟨b − d, 0⟩
~~~

**范围**　只核端点。作者的四维手套例另见体系章。

## 排除一个可能性

[6.362，参 5.634](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>)

> beschreiben lässt

一条经验假设若可真可假，它同自身的否定一起就不可能，单独考虑其否定又不同。

### 3139

推论　[`relativeExclusion`](../../PhilosophyLean/LanguageConstruction.lean#L4268) · [原书 6.362](../Tractatus-lines.md#6362)

原式可真可假，则否定也可真可假。合取两者不可能真，否定本身却能真。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ⟶ Bipolar(neg(p)) ∧ Impossible(both(p, neg(p))) ∧ ¬Impossible(neg(p))
~~~

**范围**　用二值两可来读可描述性是一项限定。

## 最简单的相合规律

[6.363–6.36311](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>)

> die Sonne morgen

对每个截止日给出两个候选，一直升起，或从某日开始不再升起。日出记录相同还能改换简繁次序。

### 3140

例证　[`noInduction`](../../PhilosophyLean/LanguageConstruction.lean#L346) · [原书 6.36311](../Tractatus-lines.md#636311)

任意给出明日的位置，都能给一份赋值，使此前各日日出而明日不出。

~~~text
∀(tomorrow : ℕ) . ∃(w : ℕ → 𝔹) . (∀(t : ℕ) . t < tomorrow ⟶ Ground(atom(t), w)) ∧ ¬Ground(atom(tomorrow), w)
~~~

**范围**　日期从零计，各项独立。

### 3141

例证　[`uniqueForecast`](../../PhilosophyLean/LanguageConstruction.lean#L4288) · [原书 6.363](../Tractatus-lines.md#6363)

把恒升的代价定为零，从 k 停止的代价为 k 加一，恒升是唯一最廉者。从 n 停止的方案也合前 n 项，却在 n 处分歧。

~~~text
∀(n : ℕ) . (∀(i : Option(ℕ)) . Cheapest(bound, n, sunrise(none), i) ↔ i = none) ∧ Agree(n, sunrise(some(n)), sunrise(none)) ∧ sunrise(some(n), n) ≠ sunrise(none, n)
~~~

**范围**　代价表加自模型。

### 3142

例证　[`priorityMatters`](../../PhilosophyLean/LanguageConstruction.lean#L4304) · [原书 6.363](../Tractatus-lines.md#6363)

前 n 日太阳都升起。令「从第 n 日起不升」这个方案的代价为零，其余各案的代价为一。在符合这 n 日记录的方案中，前一方案是唯一代价最低的。

~~~text
∀(n : ℕ) . [price : Option(ℕ) → ℕ ≔ λ(k : Option(ℕ)) . if k = some(n) then 0 else 1] ∀(i : Option(ℕ)) . Cheapest(price, n, sunrise(none), i) ↔ i = some(n)
~~~

**范围**　日期从第 0 日算起。这里把简繁次序系于截止日 n，用来检验选择的依据。

### 3143

辅助引理　[`recordStable`](../../PhilosophyLean/LanguageConstruction.lean#L4327) · [原书 6.3631](../Tractatus-lines.md#63631)

逐项添入预报的反值，一旦写到第 i 项，任何更后阶段仍保留该值。

~~~text
∀(forecast : Forecaster) (i, m : ℕ) . i < m ⟶ record(forecast, m, i) = record(forecast, i + 1, i)
~~~

**范围**　在此只用更新的位置。

### 3144

反例　[`defeatForecast`](../../PhilosophyLean/LanguageConstruction.lean#L4339) · [原书 6.36311](../Tractatus-lines.md#636311)

对任何只看此前记录的确定预报法，都能构造一份记录使它处处报错。

~~~text
∀(forecast : Forecaster) . (∀(n : ℕ) (u, v : ℕ → 𝔹) . Agree(n, u, v) ⟶ forecast(n, u) = forecast(n, v)) ⟶ (∃(history : ℕ → 𝔹) . ∀(n : ℕ) . history(n) ≠ forecast(n, history))
~~~

**范围**　记录随预报法而构造，允许任意真假序列。

## 意愿与所愿发生

[6.373–6.375](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>)

> zwischen Willen und Welt

若要由愿望推到事情发生，所假定的联系也须有来处。把两项先放在不同的原子位置看推论。

### 3145

例证　[`conditionalNexus`](../../PhilosophyLean/LanguageConstruction.lean#L4352) · [原书 6.374](../Tractatus-lines.md#6374)

两枚不同原子可判别时，p 连同 p 蕴涵 q 能推出 q。只由 p 既得不到 q，也得不到这个蕴涵。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (a, b : A) . a ≠ b ⟶ ([p : Formula(A) ≔ atom(a)] [q : Formula(A) ≔ atom(b)] Consequence(p ∷ arrow(p, q) ∷ [], q) ∧ ¬Consequence(p ∷ [], q) ∧ ¬Consequence(p ∷ [], arrow(p, q)))
~~~

**范围**　把两件事按可自由变化的输入处理。

## 同一处的两种颜色

[6.3751，参 2.0131、4.211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>)

> Struktur der Farbe

用两枚原子直接取颜色会和末句所说的排斥碰头。再试以两个坐标合写三种复合条件，取第一位假、首真次假、两位都真。

### 3146

反例　[`colourExclusion`](../../PhilosophyLean/LanguageConstruction.lean#L355) · [原书 6.3751](../Tractatus-lines.md#63751)

把红和绿直接各写成一个原子，再要求合取不可能真，会推出矛盾。

~~~text
∀(A : 𝒰) (red, green : A) . Impossible(both(atom(red), atom(green))) ⟶ ⊥
~~~

**范围**　全真赋值在域内。

### 3147

推论　[`elementaryPair`](../../PhilosophyLean/LanguageConstruction.lean#L4368) · [原书 6.3751](../Tractatus-lines.md#63751)

任取两个原子，它们的合取都有真行和假行。

~~~text
∀(A : 𝒰) (a, b : A) . Bipolar(both(atom(a), atom(b)))
~~~

**范围**　没有要求两原子不同。

### 3148

概念与条件　[`shadeMeaning`](../../PhilosophyLean/LanguageConstruction.lean#L4379) · [原书 6.3751](../Tractatus-lines.md#63751)

某颜色式真恰当两坐标给出的读色结果就是那一种。

~~~text
∀(w : 𝔹 → 𝔹) (c : Option(𝔹)) . Ground(shade(c), w) ↔ colour(w) = c
~~~

**范围**　首位假时第二位不影响读色。

### 3149

例证　[`colourSpace`](../../PhilosophyLean/LanguageConstruction.lean#L4387) · [原书 6.3751](../Tractatus-lines.md#63751)

每次赋值恰有一个颜色式真，每个颜色式都可真可假，不同色的合取没有真行。

~~~text
(∀(w : 𝔹 → 𝔹) . ∃(c : Option(𝔹)) . Singles(λ(d : Option(𝔹)) . Ground(shade(d), w), c)) ∧ (∀(c : Option(𝔹)) . Bipolar(shade(c))) ∧ (∀(c, d : Option(𝔹)) . c ≠ d ⟶ Impossible(both(shade(c), shade(d))))
~~~

**范围**　给出相容的一种编码。

### 3150

例证　[`thirdShade`](../../PhilosophyLean/LanguageConstruction.lean#L4404) · [原书 6.3751](../Tractatus-lines.md#63751)

后两色不相容，却可同时假。

~~~text
Apart(shade(some(false)), shade(some(true))) ∧ (∃(w : 𝔹 → 𝔹) . ¬Ground(shade(some(false)), w) ∧ ¬Ground(shade(some(true)), w))
~~~

**范围**　第一种颜色填上两者都不成立的位置。

## 粒子的位置与速度

[6.3751，物理类比](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>)

> Geschwindigkeiten

原文用 ungefähr 引出物理学中的近似说法。固定时刻讨论同一性，再看从位置说到速度需不需要两种量之间的物理关系。

### 3151

概念与条件　[`differentPlaces`](../../PhilosophyLean/LanguageConstruction.lean#L4416) · [原书 6.3751](../Tractatus-lines.md#63751)

每个粒子至多有一个位置，恰当位置不同便是不同粒子。

~~~text
∀(A, B : 𝒰) (atPlace : A → B → Prop) . SingleValued(atPlace) ↔ (∀(a, b : A) (x, y : B) . atPlace(a, x) ⟶ atPlace(b, y) ⟶ x ≠ y ⟶ a ≠ b)
~~~

**范围**　不由此要求每个粒子都有位置。

### 3152

反例　[`independentMagnitudes`](../../PhilosophyLean/LanguageConstruction.lean#L4425) · [原书 6.3751](../Tractatus-lines.md#63751)

只有一个粒子时，可以让位置、速度各有取值，位置唯一，速度却有两个。

~~~text
∃(place, speed : 𝟙 → 𝔹 → Prop) . SingleValued(place) ∧ ¬SingleValued(speed) ∧ (∀(i : 𝟙) . ∃(x : 𝔹) . place(i, x)) ∧ (∀(i : 𝟙) . ∃(v : 𝔹) . speed(i, v))
~~~

**范围**　两种量先用任意关系表示，未规定速度由轨迹取得。

## 命题的价值和判断所依的条件

[6.4–6.421](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>)

> gleichwertig

6.4 写同等价值，下一节紧接着谈 Wert。在表上试把非偶然理解成一切赋值下恒定，和把标准定住、让所评事实仍能变化有区别。

### 3153

推论　[`invariantNotBipolar`](../../PhilosophyLean/LanguageConstruction.lean#L360) · [原书 6.41](../Tractatus-lines.md#641)

一个式子若在任意两次赋值下取值相同，就不能既有真例又有假例。

~~~text
∀(A : 𝒰) (p : Formula(A)) . (∀(u, v : A → 𝔹) . eval(u, p) = eval(v, p)) ⟶ ¬Bipolar(p)
~~~

**范围**　该式可恒真也可恒假。这里没有用真假定义绝对价值。

### 3154

推论　[`fixedStandard`](../../PhilosophyLean/LanguageConstruction.lean#L4435) · [原书 6.41](../Tractatus-lines.md#641)

固定对真假给不同判定的二值标准，每一可真可假的句子都能找到一个同样可真可假的句子，逐行给出标准所判的值。

~~~text
∀(A : 𝒰) (test : 𝔹 → 𝔹) . test(false) ≠ test(true) ⟶ (∀(p : Formula(A)) . Bipolar(p) ⟶ (∃(q : Formula(A)) . Bipolar(q) ∧ (∀(w : A → 𝔹) . eval(w, q) = test(eval(w, p)))))
~~~

**范围**　在布尔域该标准只有照录和倒转两种。

## 赏罚在行动中

[6.422–6.423](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=162>)

> in der Handlung selbst

原文将伦理的赏罚置于行动本身，须先问到哪一层才已移去了事后事件的作用。以下让后事能独立改换。

### 3155

概念与条件　[`inTheDeed`](../../PhilosophyLean/LanguageConstruction.lean#L4454) · [原书 6.422](../Tractatus-lines.md#6422)

若后事有一样可取，则结果可以只由行动给出，恰当固定行动任换后事结果都一样。

~~~text
∀(A, B, C : 𝒰) (result : A → B → C) (sample : B) . (∃(intrinsic : A → C) . ∀(a : A) (b : B) . result(a, b) = intrinsic(a)) ↔ (∀(a : A) (b, c : B) . result(a, b) = result(a, c))
~~~

**范围**　这里只检验不依赖后事的条件。

## 事实不变与世界的界限

[6.43–6.4312，参 4.26](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=162>)

> Grenzen der Welt

以为真之事的全体来规定世界，留给「改变界限」的余地就需解释。另把生命按天列作外部记录，检验有限描述可触及的范围。

### 3156

推论　[`limitsFromFacts`](../../PhilosophyLean/LanguageConstruction.lean#L4464) · [原书 6.43](../Tractatus-lines.md#643)

两份赋值让相同的原子为真，则各式取值相同，任何只以这份赋值为输入的函数结果都一样。

~~~text
∀(A, B : 𝒰) (u, v : A → 𝔹) . (∀(a : A) . u(a) = true ↔ v(a) = true) ⟶ (∀(p : Formula(A)) . eval(u, p) = eval(v, p)) ∧ (∀(limit : (A → 𝔹) → B) . limit(u) = limit(v))
~~~

**范围**　要读出幸福者和不幸者世界之别，不能只从一模一样的赋值再算一遍。

### 3157

推论　[`finiteHorizon`](../../PhilosophyLean/LanguageConstruction.lean#L4470) · [原书 6.4312](../Tractatus-lines.md#64312)

对每个有限式，总有一日，此后任选截止日，无穷延续与到截止日即止的记录在该式上同值，后一记录从截止日全假。

~~~text
∀(p : Formula(ℕ)) . ∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ eval(λ(t : ℕ) . decide(t < m), p) = eval(λ(x : ℕ) . true, p) ∧ (∀(t : ℕ) . m ≤ t ⟶ decide(t < m) = false)
~~~

**范围**　量词先取式再取截止日。6.4311 的无时间性另有所指。

## 可回答与眼下有根据的回答

[6.5–6.51](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>)

> wo eine Frage besteht

把可提的问题限成一条已解释句子的是否。对赋值问真假，与拿手上资料问能判到哪一步，是两种检验。

### 3158

推论　[`yesOrNo`](../../PhilosophyLean/LanguageConstruction.lean#L366) · [原书 6.5](../Tractatus-lines.md#65)

给定句子与赋值，原句真或否定真。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . Ground(p, w) ∨ Ground(neg(p), w)
~~~

**范围**　这是已解释二值语言的性质。

### 3159

推论　[`evidenceCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L4483) · [原书 6.5](../Tractatus-lines.md#65)

若实际情形同证据相容，证据定下回答恰当每份相容赋值都给出与实际相同的读数。

~~~text
∀(A : 𝒰) (evidence : (A → 𝔹) → Prop) (p : Formula(A)) (actual : A → 𝔹) . evidence(actual) ⟶ (Settled(evidence, p) ↔ (∀(w : A → 𝔹) . evidence(w) ⟶ eval(w, p) = eval(actual, p)))
~~~

**范围**　明列实际情形以排除证据无相容情形。

### 3160

例证　[`tomorrowOpen`](../../PhilosophyLean/LanguageConstruction.lean#L4496) · [原书 6.51](../Tractatus-lines.md#651)

任意给定一日，日出与否在每次赋值下必有一项成立，此前每日都升的记录仍未决定该日。

~~~text
∀(n : ℕ) . [given : (ℕ → 𝔹) → Prop ≔ λ(w : ℕ → 𝔹) . ∀(t : ℕ) . t < n ⟶ w(t) = true] (∀(w : ℕ → 𝔹) . Ground(atom(n), w) ∨ Ground(neg(atom(n)), w)) ∧ ¬Settled(given, atom(n))
~~~

**范围**　接回 6.36311。

## 所有科学问题都已答完

[6.52–6.522](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>)

> Lebensprobleme

作者先说生活问题未被触及，随即又说不再留下任何问题。模型只检查把答题限于根据已有事实给出二值函数会怎样。

### 3161

推论　[`answerCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L4511) · [原书 6.52](../Tractatus-lines.md#652)

事实位置可判等、可列尽且非空时，一项二值所问可由某公式逐情形回答，恰当给出相同事实的两种情形总有相同答案。

~~~text
∀(A, S : 𝒰) (inst : DecidableEq(A)) (seed : A) (atoms : List(A)) . (∀(a : A) . a ∈ atoms) ⟶ (∀(facts : S → A → 𝔹) (issue : S → 𝔹) . Answers(facts, issue) ↔ (∀(s, t : S) . (∀(a : A) . facts(s, a) = facts(t, a)) ⟶ issue(s) = issue(t)))
~~~

**范围**　反向要给未出现的事实组合补上读数。

### 3162

例证　[`remainingIssue`](../../PhilosophyLean/LanguageConstruction.lean#L4534) · [原书 6.52](../Tractatus-lines.md#652)

给每张事实表另附一位，保持原表只改这位时所有原语言句值相同，没有原语言公式可统一答出附加位。

~~~text
∀(A : 𝒰) (w : A → 𝔹) . [facts : (A → 𝔹) × 𝔹 → A → 𝔹 ≔ λ(s : (A → 𝔹) × 𝔹) . π₁(s)] (∀(p : Formula(A)) . eval(facts(⟨w, false⟩), p) = eval(facts(⟨w, true⟩), p)) ∧ ¬Answers(facts, π₂)
~~~

**范围**　增加这一位是建模选择。原文没有把生活之谜写成多一条事实。

## 指出尚未给所指的记号

[6.53，参 4.11](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>)

> keine Bedeutung gegeben

给部分解释，逐项查找未定位置。指出一项缺解释和断定原整句为真是两种动作。

### 3164

概念与条件　[`missingSign`](../../PhilosophyLean/LanguageConstruction.lean#L4557) · [原书 6.53](../Tractatus-lines.md#653)

整式解释未成功恰当至少一个出现过的原子位置没有指派。

~~~text
∀(A, I : 𝒰) (assign : I → Option(A)) (p : Formula(I)) . interpret(assign, p) = none ↔ (∃(i : I) . i ∈ letters(p) ∧ assign(i) = none)
~~~

**范围**　只对这套组句语法和解释规约成立。

### 3165

推论　[`preservesReading`](../../PhilosophyLean/LanguageConstruction.lean#L4589) · [原书 6.53](../Tractatus-lines.md#653)

补充指派而保留原有指派，先前已读成的公式仍读成原式。

~~~text
∀(A, I : 𝒰) (a, b : I → Option(A)) . (∀(i : I) (x : A) . a(i) = some(x) ⟶ b(i) = some(x)) ⟶ (∀(p : Formula(I)) (q : Formula(A)) . interpret(a, p) = some(q) ⟶ interpret(b, p) = some(q))
~~~

**范围**　改变既有解释则不在此限。

### 3166

推论　[`diagnoseWithoutAsserting`](../../PhilosophyLean/LanguageConstruction.lean#L6723) · [原书 6.53](../Tractatus-lines.md#653)

解释落空的式子在指定发言规约下须搁下，又能指出一个出现过的未定位置，任何继续留它空着的表都读不出整式。

~~~text
∀(I, A : 𝒰) (a : I → Option(A)) (p : Formula(I)) . interpret(a, p) = none ⟶ requiredSilence(Observes(couldState(a)), p) ∧ (∃(i : I) . i ∈ letters(p) ∧ a(i) = none ∧ (∀(f : I → Option(A)) . f(i) = none ⟶ interpret(f, p) = none))
~~~

**范围**　可以在解释表上报告此项。

### 3179

例证　[`scientificReading`](../../PhilosophyLean/LanguageConstruction.lean#L6703) · [原书 6.53](../Tractatus-lines.md#653)

只有一个可真可假表达式可用时，准许说有这种表达式的话就不必缄默。若还要求实际为真，就有须缄默和无此要求的赋值。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ⟶ ([states : 𝟙 → Formula(A) → Prop ≔ λ(x : 𝟙) (q : Formula(A)) . q = p] ¬requiredSilence(Observes(states), ⋆) ∧ (∃(w : A → 𝔹) . requiredSilence(demandsTruth(states, w), ⋆)) ∧ (∃(v : A → 𝔹) . ¬requiredSilence(demandsTruth(states, v), ⋆)))
~~~

**范围**　用来核对 6.53 所说能说的同 4.11 所说真的自然科学命题。

## 梯子被丢开后

[6.54，回读 3.263、4.112、4.4611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>)

> die Leiter wegwerfen

读者最后认出的是 unsinnig。比较几种对这个过程的重述，先看补充解释和从前提表删除一句各能做到什么。

### 3167

例证　[`missingIsNotExtreme`](../../PhilosophyLean/LanguageConstruction.lean#L4612) · [原书 6.54](../Tractatus-lines.md#654)

没有任何指派时，排中式和矛盾式都解释不出。填上同一坐标后，前者有效，后者不可能真。

~~~text
∀(A, I : 𝒰) (i : I) (x : A) . [t : Formula(I) ≔ disj(atom(i), neg(atom(i)))] [c : Formula(I) ≔ both(atom(i), neg(atom(i)))] [blank : I → Option(A) ≔ λ(x′ : I) . none] [named : I → Option(A) ≔ λ(x′ : I) . some(x)] interpret(blank, t) = none ∧ interpret(blank, c) = none ∧ (∃(p : Formula(A)) . interpret(named, t) = some(p) ∧ Valid(p)) ∧ (∃(q : Formula(A)) . interpret(named, c) = some(q) ∧ Impossible(q))
~~~

**范围**　须区分没有取得解释与获得了极端真值条件。

### 3168

推论　[`removingPremise`](../../PhilosophyLean/LanguageConstruction.lean#L4624) · [原书 6.54](../Tractatus-lines.md#654)

删去一条引导句后仍能推出原来全部结论且无增减，恰当其余前提已推出引导句。

~~~text
∀(A : 𝒰) (remaining : List(Formula(A))) (guide : Formula(A)) . (∀(q : Formula(A)) . Consequence(guide ∷ remaining, q) ↔ Consequence(remaining, q)) ↔ Consequence(remaining, guide)
~~~

**范围**　用前提消去读这段话会让引导句在推理上早已多余。

### 3169

推论　[`noLossByExtension`](../../PhilosophyLean/LanguageConstruction.lean#L6657) · [原书 6.54](../Tractatus-lines.md#654)

若原先引导句已取得解释，单纯填空而保留所有旧值后，它用到的记号无一欠解释。

~~~text
∀(I, A : 𝒰) (a, b : I → Option(A)) . (∀(i : I) (x : A) . a(i) = some(x) ⟶ b(i) = some(x)) ⟶ (∀(guide : Formula(I)) . (∃(p : Formula(A)) . interpret(a, guide) = some(p)) ⟶ ¬(∃(i : I) . i ∈ letters(guide) ∧ b(i) = none))
~~~

**范围**　单靠这种增补读不出最后认出无意义的过程。

## 在用法中学会辨认

[6.54，参 3.326、4.1211、6.124](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>)

> welcher mich versteht

书中说理解「我」的人。试把读者学到的一件事写成哪些位置使用同一原子。记录同用的各对，按自反、对称、传递补足联系。选择蕴涵检验两处同用，因为独立的两处容许前真后假。

### 3170

推论　[`useSound`](../../PhilosophyLean/LanguageConstruction.lean#L6556) · [原书 6.54](../Tractatus-lines.md#654)

满足记录的任一配法，把按这些规则连得起来的两处配到同一项。

~~~text
∀(I, A : 𝒰) (note : I → I → Prop) (π : I → A) . agrees(note, π) ⟶ (∀(i, j : I) . Linked(note, i, j) ⟶ π(i) = π(j))
~~~

**范围**　联系从给出的记录生成。

### 3171

推论　[`twoReadings`](../../PhilosophyLean/LanguageConstruction.lean#L6566) · [原书 6.54](../Tractatus-lines.md#654)

若两处不能连通，存在两份都符合记录的二值配法，一份使检验蕴涵恒真，另一份不能。

~~~text
∀(I : 𝒰) (note : I → I → Prop) (i, j : I) . ¬Linked(note, i, j) ⟶ (∃(π, ρ : I → 𝔹) . agrees(note, π) ∧ agrees(note, ρ) ∧ Valid(recode(π, indicator(i, j))) ∧ ¬Valid(recode(ρ, indicator(i, j))))
~~~

**范围**　配法先决定位置，真假再逐行赋值。

### 3172

概念与条件　[`learntPattern`](../../PhilosophyLean/LanguageConstruction.lean#L6586) · [原书 6.54](../Tractatus-lines.md#654)

在所有符合记录的二值配法下，两处间检验蕴涵都恒真，恰当它们连通。

~~~text
∀(I : 𝒰) (note : I → I → Prop) (i, j : I) . (∀(π : I → 𝔹) . agrees(note, π) ⟶ Valid(recode(π, indicator(i, j)))) ↔ Linked(note, i, j)
~~~

**范围**　只辨认被迫相同的用法。

### 3173

推论　[`noReportFromUse`](../../PhilosophyLean/LanguageConstruction.lean#L6603) · [原书 6.54](../Tractatus-lines.md#654)

在每个合规配法下改写后都有效，恰当每个直接符合记录的赋值都使原句真。

~~~text
∀(I : 𝒰) (note : I → I → Prop) (p : Formula(I)) . resolved(note, p) ↔ (∀(v : I → 𝔹) . agrees(note, v) ⟶ Ground(p, v))
~~~

**范围**　这里只取两个可用目标坐标。

### 3174

推论　[`discardNotes`](../../PhilosophyLean/LanguageConstruction.lean#L6614) · [原书 6.54](../Tractatus-lines.md#654)

两份记录使完全相同的式子在所有合规配法下有效，恰当它们生成的连通关系相同。

~~~text
∀(I : 𝒰) (old, kept : I → I → Prop) . (∀(p : Formula(I)) . resolved(old, p) ↔ resolved(kept, p)) ↔ (∀(i, j : I) . Linked(old, i, j) ↔ Linked(kept, i, j))
~~~

**范围**　原始记录可不同。

### 3175

例证　[`whatRemains`](../../PhilosophyLean/LanguageConstruction.lean#L6632) · [原书 6.54](../Tractatus-lines.md#654)

对每个 k，全部相邻联系与只记零到 k 加一都够判明这两端连通。删尽则不够。只记两端也不能担保下一对。

~~~text
∀(k : ℕ) . resolved(practice, indicator(0, k + 1)) ∧ resolved(remember(k + 1), indicator(0, k + 1)) ∧ ¬resolved(λ(x, x′ : ℕ) . ⊥, indicator(0, k + 1)) ∧ ¬resolved(remember(k + 1), indicator(k + 1, k + 2))
~~~

**范围**　保留某个结果与保留全部能力所需有别。

## 发言的约束

[7，参序言与 6.53](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>)

> muss man schweigen

把许说的每件事须有可真可假句来表述写成一条规约。第七节的「须」在这套试读中体现于遵守规约的全部选择。

### 3163

推论　[`silenceUnderRule`](../../PhilosophyLean/LanguageConstruction.lean#L373) · [原书 7](../Tractatus-lines.md#7)

若每次发言得有可真可假的表达式可用，而谈某题的每个候选式都各自取值不变，便不能按规约谈该题。

~~~text
∀(A, Topic : 𝒰) (states : Topic → Formula(A) → Prop) (utter : Topic → Prop) . (∀(t : Topic) . utter(t) ⟶ (∃(p : Formula(A)) . states(t, p) ∧ Bipolar(p))) ⟶ (∀(t : Topic) . (∀(p : Formula(A)) . states(t, p) ⟶ (∀(u, v : A → 𝔹) . eval(u, p) = eval(v, p))) ⟶ ¬utter(t))
~~~

**范围**　没有候选式也满足后一前提。

### 3176

推论　[`speechNeedsRule`](../../PhilosophyLean/LanguageConstruction.lean#L4639) · [原书 7](../Tractatus-lines.md#7)

若某题各候选式的值均不变，任一合规发言选择都避开该题。另可只改这一处，做出谈它却不合规的选择。

~~~text
∀(A, I : 𝒰) (states : I → Formula(A) → Prop) (t : I) . (∀(p : Formula(A)) . states(t, p) ⟶ (∀(u, v : A → 𝔹) . eval(u, p) = eval(v, p))) ⟶ (∀(speech : I → Prop) . Observes(states, speech) ⟶ ¬speech(t) ∧ (∃(changed : I → Prop) . changed(t) ∧ (∀(i : I) . i ≠ t ⟶ (changed(i) ↔ speech(i))) ∧ ¬Observes(states, changed)))
~~~

**范围**　能造出违规的选择，规约本身不预测行为。

### 3177

概念与条件　[`permittedExactly`](../../PhilosophyLean/LanguageConstruction.lean#L6673) · [原书 7](../Tractatus-lines.md#7)

有一份合规选择谈到某题，恰当它有可真可假的表达式。

~~~text
∀(I, A : 𝒰) (states : I → Formula(A) → Prop) (i : I) . (∃(speech : I → Prop) . Observes(states, speech) ∧ speech(i)) ↔ (∃(p : Formula(A)) . states(i, p) ∧ Bipolar(p))
~~~

**范围**　允许只说这一题。

### 3178

推论　[`normForSilence`](../../PhilosophyLean/LanguageConstruction.lean#L6681) · [原书 7](../Tractatus-lines.md#7)

按该规约须缄默，恰当每个候选式各自在所有赋值下取值相同。

~~~text
∀(I, A : 𝒰) (states : I → Formula(A) → Prop) (i : I) . requiredSilence(Observes(states), i) ↔ (∀(p : Formula(A)) . states(i, p) ⟶ (∀(u, v : A → 𝔹) . eval(u, p) = eval(v, p)))
~~~

**范围**　各式之间可有一个恒真、一个恒假。

## 罗素导言提出的语言层次

[罗素导言第 18–19 页，参 4.1211、6.54](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=20>)

> hierarchy of languages

罗素猜想另一种语言可以谈第一种语言的结构，也替作者设想过反问。这里试加能报告用法的位置，再看逐层添一个位置的效果。

### 3180

例证　[`nextLanguage`](../../PhilosophyLean/LanguageConstruction.lean#L6747) · [原书 6.54](../Tractatus-lines.md#654)

旧词表没有一个式子能在任意配法与赋值下报告两位置间的检验蕴涵是否有效。加两位记录配法后有式子可以，并可保留旧式取值。

~~~text
¬(∃(p : Formula(𝔹)) . ∀(π, w : 𝔹 → 𝔹) . Ground(recode(π, p), w) ↔ Valid(recode(π, indicator(false, true)))) ∧ (∀(π, w : 𝔹 → 𝔹) . Ground(usageReport, higherInput(π, w)) ↔ Valid(recode(π, indicator(false, true)))) ∧ (∀(p : Formula(𝔹)) (π, w : 𝔹 → 𝔹) . eval(higherInput(π, w), recode(inl, p)) = eval(w, recode(π, p)))
~~~

**范围**　新输入由配法和赋值一起给定。

### 3181

例证　[`furtherLevel`](../../PhilosophyLean/LanguageConstruction.lean#L6773) · [原书 6.54](../Tractatus-lines.md#654)

限读前 n 位时可答的，放到前 n 加一位仍能答。下标 n 那一位在前者读不出，在后者能读。

~~~text
∀(n : ℕ) . (∀(issue : (ℕ → 𝔹) → 𝔹) . readableAt(n, issue) ⟶ readableAt(n + 1, issue)) ∧ ¬readableAt(n, λ(w : ℕ → 𝔹) . w(n)) ∧ readableAt(n + 1, λ(w : ℕ → 𝔹) . w(n))
~~~

**范围**　逐级严格增加不决定能否谈所有层的总体。
