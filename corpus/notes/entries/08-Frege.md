# 弗雷格　逐条核读

[著述与体系](../../systems/Frege.md) · [总目](../README.md) · [数据](../readings/08-Frege.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 初始真理与定义的引入

[《算术基础》§3，1884 年本第 4 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=27>)

> Zulässigkeit einer Definition

按证明追到初始真理，遇到定义还要问它何以准许引入。模型用叶的种类区别逻辑原理、专门领域一般律及关于个体的事实。旧演算将已获准的转写当作现成规则，须另查许可本身。

### 1788

推论　[`analyticApriori`](../../PhilosophyLean/FregeRussellBooks.lean#L45)

有一棵只凭逻辑叶的合规证明，就有一棵允许一般律而不用事实的证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) . Analytic(S, p) ⟶ Apriori(S, p)
~~~

**范围**　沿用同一棵树。转写许可若暗用专门知识，分类会随之失准。

**相关校读证明**　[Frege.unchecked](../companion/Frege.md#s1)

### 1789

例证　[`twoJustifications`](../../PhilosophyLean/FregeRussellBooks.lean#L58)

若同一判断既列在逻辑原理表中，又列在事实表中，它有先天证明，也有一棵达不到先天条件的证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) . logical(S, p) ⟶ fact(S, p) ⟶ Apriori(S, p) ∧ (∃(t : ProofTree(S, p)) . ¬GeneralProof(false, t))
~~~

**范围**　两张表允许重叠是特设。找到一次事实用法与证明离不开事实，量词不同。

**相关校读证明**　[Frege.factTest](../companion/Frege.md#s2) · [Frege.factRequired](../companion/Frege.md#s3)

## 把许可根据另列成一个要证的判断

[§§3–4，4–5 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=27>)

> bis auf die Urwahrheiten zurückzuverfolgen

在旧演算中只添一个整句缩写。引入时要把原句和许可判断一并证出，消去时只能回到原句。严格档要求逻辑来源，宽档也允许使用专门领域一般律。两个档位都排除事实叶。

### 1790

推论　[`traceBack`](../../PhilosophyLean/FregeRussellBooks.lean#L1590)

每棵合规的扩充证明都能交回旧演算。遇到新句，能交回同一档位下原句与许可判断的两份根据。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (body, warrant : P) (strict : 𝔹) (p : Option(P)) (t : ProofTree(extend(S, body, warrant), p)) . GeneralProof(strict, t) ⟶ required(S, body, warrant, strict, p)
~~~

**范围**　归纳逐项处理推理的末步。原有许可关系保留原状。

### 1791

推论　[`conservative`](../../PhilosophyLean/FregeRussellBooks.lean#L1647)

就每个旧判断、每个档位看，扩充前后存在合规证明的条件等价。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (body, warrant : P) (strict : 𝔹) (p : P) . grounded(extend(S, body, warrant), strict, some(p)) ↔ grounded(S, strict, p)
~~~

**范围**　没有允许从新记号取得展开式之外的旧判断。任意定义扩充未作此保证。

### 1792

推论　[`admissionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L1652)

新句在给定档位可证，当且仅当原句和许可判断在旧演算中均达到该档。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (body, warrant : P) (strict : 𝔹) . grounded(extend(S, body, warrant), strict, none) ↔ grounded(S, strict, body) ∧ grounded(S, strict, warrant)
~~~

**范围**　若有其他引进新句的规则，从左往右的追溯可能失效。

## 三条定义和两种括号

[§§5–6，6–8 页。对读《人类理智新论》IV.vii，A VI 6，413–414 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=30>)

> Weglassen der Klammern

把第二个二展开为一和一，接着要把前面的二和一合成三。莱布尼茨校本的列式标出了先后替换的位置。弗雷格进一步问，在有两个位置的运算里，改变结合次序何以保值。

### 1793

推论　[`leibnizStep`](../../PhilosophyLean/FregeRussellBooks.lean#L65)

按三条定义由一得到二、三、四之后，二加二等于四，恰好等价于这一次移括号保值。

~~~text
∀(A : 𝒰[u]) (op : A → A → A) (one, two, three, four : A) . two = op(one, one) ⟶ three = op(two, one) ⟶ four = op(three, one) ⟶ (op(two, two) = four ↔ op(two, op(one, one)) = op(op(two, one), one))
~~~

**范围**　在任意二元运算中检验。没有从这一个数式推出完整结合律。

### 1794

反例　[`definitionsAloneFail`](../../PhilosophyLean/FregeRussellBooks.lean#L70)

可在两个值上给出运算及四个记号的所指，三条定义全真，二加二得到的值却异于四。

~~~text
∃(op : 𝔹 → 𝔹 → 𝔹) (a, b, c, d : 𝔹) . b = op(a, a) ∧ c = op(b, a) ∧ d = op(c, a) ∧ op(b, b) ≠ d
~~~

**范围**　记号可同指。另见系统篇 Construction 中保持四个所指各异的检验。

## 从这一个和到运算的规定

[§6，8 页与注 13。对读格拉斯曼柏林 1861 年本第 7–17 条](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=31>)

> die Addition solle erklärt werden

弗雷格先问用和解释和会否打圈，再把引文善解为给整个运算加条件，追问存在与唯一的证明。下两条把引文单取，在正数列试验。教材第 8 条已给正单位条款，双向列的另证见本条补证。

### 1795

例证　[`grassmannAmbiguity`](../../PhilosophyLean/FregeRussellBooks.lean#L1694)

用下标零表示正单位，若只要右参数前进一步时结果也前进一步，就有两个运算在首对下标上取不同值。

~~~text
∃(f, g : ℕ → ℕ → ℕ) . rightStep(f) ∧ rightStep(g) ∧ f(0, 0) ≠ g(0, 0)
~~~

**范围**　取右投影和正数加法的下标运算。不能据此说教材第 7–15 条合起来容许多解。

**相关校读证明**　[Frege.translation](../companion/Frege.md#s4)

### 1796

推论　[`additionAdmission`](../../PhilosophyLean/FregeRussellBooks.lean#L1699)

把自然数当作从零开始的下标。恰有一个二元运算 f 同时满足两点。右下标为零时，f(a, 0) 是 a 加一。右下标每增加一，运算结果也增加一。

~~~text
∃(f : ℕ → ℕ → ℕ) . (rightStep(f) ∧ (∀(a : ℕ) . f(a, 0) = a + 1)) ∧ (∀(g : ℕ → ℕ → ℕ) . rightStep(g) ⟶ (∀(a : ℕ) . g(a, 0) = a + 1) ⟶ g = f)
~~~

**范围**　构造值为 a＋1＋b，归纳对右下标进行。在双向基本列上还要说明向回走为什么也唯一。

**相关校读证明**　[Frege.unitFixes](../companion/Frege.md#s5) · [Frege.bothDirections](../companion/Frege.md#s6) · [Frege.lineUnique](../companion/Frege.md#s7) · [Frege.extraLine](../companion/Frege.md#s8)

## 靠已经算过的例子归纳一般律

[§§7–10，9–17 页，尤第 14 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_14>)

> inductive Wahrheiten

数式的证明若要用到一般规律，再从这些数式归纳同一规律，便须交代举例时已有的根据。再看第 15 页，指出各数间的相似性也要避免借用待证的一般命题。

### 1797

反例　[`finiteAgreement`](../../PhilosophyLean/FregeRussellBooks.lean#L77)

任给检查上界 k，都能造一个二元运算，在边长到 k 的试算范围内与自然数加法一致，到 k＋1 与零就不再交换。

~~~text
∀(k : ℕ) . ∃(f : ℕ → ℕ → ℕ) . (∀(a, b : ℕ) . a ≤ k ⟶ b ≤ k ⟶ f(a, b) = a + b) ∧ f(k + 1, 0) ≠ f(0, k + 1)
~~~

**范围**　每个上界可以另选运算。没有一个固定运算能在所有有限范围都同加法一致又有此偏差。

## 缩写的引入与展开式的证明

[§12，17 页，回读 §3 第 4 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_17>)

> analytisch aposteriori

§12 排除分析而又后天这一格。要是定义的引入须用专门领域的一般律，须据以重新归类。这里逐项检查所用根据。

### 1798

例证　[`specialWarrant`](../../PhilosophyLean/FregeRussellBooks.lean#L1673)

在仅有两个起点的演算中，展开式有分析证明。以专门律作许可判断，新句有先天证明，找不到分析证明。

~~~text
Analytic(twoSources, true) ∧ Apriori(extend(twoSources, true, false), none) ∧ ¬Analytic(extend(twoSources, true, false), none)
~~~

**范围**　两个布尔值是判断的代号，其中名为 false 的专门律也可作证明起点。

## 想到与证成

[§11，17 页。对照 §105 注 124](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_17>)

> ohne die Sinne

弗雷格在此引莱布尼茨。即便没有感觉就不会想到一条算术真理，也还可以追问证明何以成立。

### 1799

例证　[`stimulusTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7398)

把刺激作可发现的门槛时，无刺激两句都不可得，有刺激两句都可得。其中只有第一句有分析证明。

~~~text
(∀(p : 𝔹) . ¬available(twoSources, ⊥, p)) ∧ available(twoSources, ⊤, true) ∧ available(twoSources, ⊤, false) ∧ Analytic(twoSources, true) ∧ ¬Analytic(twoSources, false)
~~~

**范围**　刺激条件放在有证明这件事之外。没有从刺激本身推出任何判断。

## 几何图形中一点的代表作用

[§§12–13，19–20 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_20>)

> Vertreter ihrer ganzen Gattung

弗雷格问几何直观中某个点如何能代表一类，为什么特定数有时能代表别的数，有时须顾及其特殊性。这里尝试把代表的效力系于允许哪些变换。

### 1800

推论　[`representative`](../../PhilosophyLean/FregeRussellBooks.lean#L7410)

对所有沿关系保持的性质，从 x 有该性质就能推广到全体，当且仅当各点都由 x 可达。

~~~text
∀(A : 𝒰) (R : A → A → Prop) (x : A) . (∀(P : A → Prop) . Hereditary(R, P) ⟶ P(x) ⟶ (∀(y : A) . P(y))) ↔ (∀(y : A) . Reach(R, x, y))
~~~

**范围**　可达含零步。回推用到「可由 x 到达」本身也在量化的性质之列。

### 1801

例证　[`structuralContrast`](../../PhilosophyLean/FregeRussellBooks.lean#L7417)

在自然数上，对所有换位封闭的性质能从任一点传给全体。保零和后继的自映射逐点不动，故有性质在这批映射下保持，却在给定 n 成立而在其后继失败。

~~~text
∀(n : ℕ) . (∀(P : ℕ → Prop) . (∀(a, b, x : ℕ) . P(x) ⟶ P(swap(a, b, x))) ⟶ P(n) ⟶ (∀(m : ℕ) . P(m))) ∧ (∀(f : ℕ → ℕ) . f(0) = 0 ⟶ (∀(k : ℕ) . f(k + 1) = f(k) + 1) ⟶ (∀(k : ℕ) . f(k) = k)) ∧ (∃(P : ℕ → Prop) . P(n) ∧ ¬P(n + 1) ∧ (∀(f : ℕ → ℕ) . f(0) = 0 ⟶ (∀(k : ℕ) . f(k + 1) = f(k) + 1) ⟶ (∀(k : ℕ) . P(k) ⟶ P(f(k)))))
~~~

**范围**　同一论域换两套变换。没有用自然数模型验几何公理。

## 算术真理所及的范围

[§§14–15，20–22 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_21>)

> Gebiet des Zählbaren

几何中可以试着改变若干前提再推下去。弗雷格将否定算术原则的情形与此并看。下列检验取他关于可数者的说法，只考察适用范围能为证明的种类提供多少根据。

### 1802

反例　[`rangeTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7433)

任给一个类型作考察范围，都有一种赋值使分析判断在各处成立，也有仅获先天证明的非分析判断在各处成立。

~~~text
∀(W : 𝒰) . ∃(v : 𝔹 → W → Prop) . (∀(p : 𝔹) . Analytic(twoSources, p) ⟶ (∀(w : W) . v(p, w))) ∧ (∃(p : 𝔹) . Apriori(twoSources, p) ∧ (∀(w : W) . v(p, w)) ∧ ¬Analytic(twoSources, p)) ∧ ¬Analytic(twoSources, false)
~~~

**范围**　只造一个赋值，实际让每句处处真。没有要求它在一切解释下一律真。

## 数学记号转入不同应用

[§§16–17，22–24 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_23>)

> etwas Besonderes hinein

弗雷格考察使用记号时所想的内容，注意到同一数学式可以有不同应用。这里抽出只含等号、矛盾和条件式的语言，分别记下两类记号及所指的变换。

### 1803

推论　[`changeTruth`](../../PhilosophyLean/FregeRussellBooks.lean#L7456)

先替换两类名再解释，和把名称映射分别合进解释后直接解释原句，真值相同。

~~~text
∀(A, B, N, X, Y : 𝒰) (g : A → X) (h : N → Y) (u : X → B) (v : Y → B) (p : Sentence(A, N)) . truth(u, v, change(g, h, p)) ↔ truth(u ∘ g, v ∘ h, p)
~~~

**范围**　只要合成次序对应即可。单换名而不给相应解释，真值无此保证。

## 让观察留在推演之后

[§17，23–24 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_23>)

> Die Beobachtung hätte dann zuletzt zu entscheiden

把用于起步的事实暂列为条件，先把条件与结果的关系推出，再由观察来查条件。此处也把未还原的专门律列入条件。

### 1804

推论　[`conditionalize`](../../PhilosophyLean/FregeRussellBooks.lean#L1745)

若解释承认逻辑起点并保持许可转写和合并推理的真，任给一棵树，只要其专门律和事实叶得到满足，结论也真。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (v : P → Prop) . (∀(p : P) . logical(S, p) ⟶ v(p)) ⟶ (∀(p, q : P) . licenses(S, p, q) ⟶ v(p) ⟶ v(q)) ⟶ (∀(p, q, r : P) . combines(S, p, q, r) ⟶ v(p) ⟶ v(q) ⟶ v(r)) ⟶ (∀(p : P) (t : ProofTree(S, p)) . conditions(S, v, t) ⟶ v(p))
~~~

**范围**　这是对解释的条件性保真结论。没有在每个旧演算内部自动造出条件句的证明。

### 1805

推论　[`replay`](../../PhilosophyLean/FregeRussellBooks.lean#L9492)

若按 k 轮规则已连通两个名字，就能在指定演绎系统中导出「全部邻近同一判断成立则二名同指」。

~~~text
∀(A : 𝒰) (d : ℕ → A) (k, i, j : ℕ) . seen(k, i, j) ⟶ D(given(d) ⟶ d(i) = d(j))
~~~

**范围**　初始包括自同一和相邻项。把全部邻近相等列成一个假设，不能凭名字相邻就断定同指。

### 1806

推论　[`exactRound`](../../PhilosophyLean/FregeRussellBooks.lean#L9474)

第 k 轮可以接通 i 与 j，恰当两者相差至多本轮跨度。初轮为一，以后每轮翻倍。

~~~text
∀(k, i, j : ℕ) . seen(k, i, j) ↔ i ≤ j + span(k) ∧ j ≤ i + span(k)
~~~

**范围**　以整轮并合两段，容许较短路径用原地步凑足。未求全部等式证明的最小行数。

## 纸牌的张数、副数和点数

[§§18–25，尤 §22 第 28 页。参 §46](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_28>)

> einen Pack Spielkarten

纸牌可以论张、论副，或据打法计分。覆盖同样的东西，数的却可能是不同的组。将分组本身当作可落在概念下的对象，就能试出差别。

### 1807

例证　[`sameAggregate`](../../PhilosophyLean/FregeRussellBooks.lean#L299)

只要有两个不同对象，就有两族概念，逐点覆盖相同，概念族的数外延相异。

~~~text
∀(A : 𝒰[u]) (a, b : A) . a ≠ b ⟶ (∃(U, V : (A → Prop) → Prop) . (∀(x : A) . (∃(F : A → Prop) . U(F) ∧ F(x)) ↔ (∃(F : A → Prop) . V(F) ∧ F(x))) ∧ numberExtension(U) ≠ numberExtension(V))
~~~

**范围**　一族只含全域，另一族收所有单件概念。比较的是组的数目。

## 以量对单位之比定数

[§19，25–26 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_25>)

> Verhältnisszahl von Längen

长度比的解释需要一个比相等的判准。即便独立说明了比相等，几何的定义怎样接上日常计数仍要交代。

### 1808

推论　[`integralTest`](../../PhilosophyLean/FregeRussellBooks.lean#L2152)

两正单位 u、v 取自然数倍 n、p，且 n 为正。对一切正整数 m、k，m 倍的量恰等于 k 倍单位这一试验在两边相合，当且仅当 n＝p。

~~~text
∀(n, p, u, v : ℕ) . 0 < n ⟶ 0 < u ⟶ 0 < v ⟶ (equalTests(n · u, u, p · v, v) ↔ n = p)
~~~

**范围**　p 未预设正。只取整倍和比较中的相等情形，试比本身已有自然数参数。

## 设定的内容和次数

[§20，26–27 页，接 §21](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_26>)

> Einfachheit des Begriffes der Setzung

引汉克尔时，弗雷格把注意力从设定这一活动移到一次、两次、三次。保持所设内容不变，可以在发生的位置上看清所问的差别。

### 1809

例证　[`oneActManyPlaces`](../../PhilosophyLean/FregeRussellBooks.lean#L2166)

若位置域至少有两项，能令每处都记录 a。记录 a 的位置数便不同于只数 a 自身。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ (∃(mark : A → A) . (∀(i : A) . mark(i) = a) ∧ count(C, λ(i : A) . mark(i) = a) ≠ count(C, λ(i : A) . i = a))
~~~

**范围**　同一类型兼作位置域和内容域。没有假定动作一定恰好两次。

## 一双靴与两只靴

[§25，32–33 页，接 §§22–23](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_33>)

> Ein Paar Stiefel

同一可见可触的情形可以说一双靴或两只靴。给一个规则整堆物的范围，看它能否为每一种分组读出正确的组数。

### 1810

反例　[`noReadingOfHeap`](../../PhilosophyLean/FregeRussellBooks.lean#L2175)

论域至少有两物时，不存在只取被覆盖对象的谓词作输入、对每族概念都输出其数外延的函数。

~~~text
∀(A : 𝒰[u]) (a, b : A) . a ≠ b ⟶ ¬(∃(read : (A → Prop) → ((A → Prop) → Prop) → Prop) . ∀(U : (A → Prop) → Prop) . read(λ(x : A) . ∃(F : A → Prop) . U(F) ∧ F(x)) = numberExtension(U))
~~~

**范围**　同一输入须给同一输出，与第 299 行的分组实例相冲突。

## 数推理格与数所用的记号

[§24，31–32 页，参 §§68–70](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_32>)

> Zahl der Zeichen

数亚里士多德列出的推理格，可以把记号写在纸上。若同一所指用了几个符号，就得另查记号怎样配到所指。

### 1811

反例　[`allNamedYetUnequal`](../../PhilosophyLean/FregeRussellBooks.lean#L2184)

两号都指向同一对象，该指的对象无一漏掉，记号全体和所指全体的数外延依然不同。

~~~text
∃(name : 𝔹 → 𝔹) . (∀(i : 𝔹) . name(i) = true) ∧ (∀(y : 𝔹) . y = true ⟶ (∃(i : 𝔹) . name(i) = y)) ∧ numberExtension(λ(x : 𝔹) . ⊤) ≠ numberExtension(λ(y : 𝔹) . y = true)
~~~

**范围**　「无漏」只相对于指定的单件范围。两个布尔值分别充当记号，也用来给对象编码。

### 1812

推论　[`countThroughSigns`](../../PhilosophyLean/FregeRussellBooks.lean#L2193)

若从每个合条件的记号指到一个合条件的对象，异号异指且没有漏指，则两个概念的数相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F, G : A → Prop) (name : Subtype(F) → Subtype(G)) . (∀(i, j : Subtype(F)) . name(i) = name(j) ⟶ i = j) ⟶ (∀(y : Subtype(G)) . ∃(i : Subtype(F)) . name(i) = y) ⟶ count(C, F) = count(C, G)
~~~

**范围**　用指定命名函数的图作一一对应。数相等本身不足以担保眼前这份命名表合格。

## 点线互换与几何判断

[§26，34–36 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_36>)

> In Bezug auf alle geometrische Lehrsätze

两人的几何直观可以有不同译法，几何判断却仍相合。就点线互换，先检查一条可以精确比较的判断。

### 1813

推论　[`dualJudgment`](../../PhilosophyLean/FregeRussellBooks.lean#L2200)

原点落在原线上当且仅当该线的对偶点落在该点的对偶线上。若每个对偶点都来自某条原线，则任意三个原点共线当且仅当对应的三条对偶线共点。

~~~text
∀(P, L, Q, M : 𝒰[u]) (on₁ : P → L → Prop) (on₂ : Q → M → Prop) (dualPoint : P → M) (dualLine : L → Q) . (∀(p : P) (l : L) . on₁(p, l) ↔ on₂(dualLine(l), dualPoint(p))) ⟶ (∀(q : Q) . ∃(l : L) . dualLine(l) = q) ⟶ (∀(a, b, c : P) . (∃(l : L) . on₁(a, l) ∧ on₁(b, l) ∧ on₁(c, l)) ↔ (∃(q : Q) . on₂(q, dualPoint(a)) ∧ on₂(q, dualPoint(b)) ∧ on₂(q, dualPoint(c))))
~~~

**范围**　从共点回到共线要能找回原线。仅证这一种判断，允许有点重合。

## 二与各人所有的表象

[§27，36–38 页及注，参 §§92–93](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_37>)

> Die Vorstellung eines Andern

弗雷格以各人所有的表象来检验对数的解释。这里用一一对应认出同一个数，再给每一项指定唯一的持有人。

### 1814

推论　[`privateTokens`](../../PhilosophyLean/FregeRussellBooks.lean#L2215)

若两概念等数，且每个数值被指定唯一持有人，就不能将两次所得分别指定给两个不同的人。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F, G : A → Prop) . Equinumerous(F, G) ⟶ (∀(owner : B → A) (a, b : A) . a ≠ b ⟶ ¬(owner(count(C, F)) = a ∧ owner(count(C, G)) = b))
~~~

**范围**　持有关系函数化是为试验私人表象的读法。同一对象可被两人思及仍未受限。

## 以复多释数遗漏的零和一

[§28，38–39 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_38>)

> die Zahlen 0 und 1

弗雷格在这里并举零和一。下面用至少有两项来确定「多」的门槛。

### 1815

推论　[`plurality`](../../PhilosophyLean/FregeRussellBooks.lean#L2221)

给定一个单件作一的代表，概念下至少有两项相异，恰好当其数既非零又非该单件之数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (F : A → Prop) . (∃(x, y : A) . F(x) ∧ F(y) ∧ x ≠ y) ↔ count(C, F) ≠ zero(C) ∧ count(C, F) ≠ count(C, λ(i : A) . i = a)
~~~

**范围**　不要求全体有限，也没有预设数值域已经排了大小。

## 把一当作个物的属性

[§29，39–41 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_40>)

> ein Weiser

说单位是有「一」这种属性的东西，听来像把智者释为有智慧的人。逐个检验，再把两个东西同列进来。

### 1816

例证　[`distributiveFails`](../../PhilosophyLean/FregeRussellBooks.lean#L2266)

所有单件概念有同一个数，合收给定的两个相异对象却没有这个数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (s, t : A) . s ≠ t ⟶ (∀(x : A) . count(C, λ(y : A) . y = x) = count(C, λ(y : A) . y = s)) ∧ count(C, λ(y : A) . y = s ∨ y = t) ≠ count(C, λ(y : A) . y = s)
~~~

**范围**　比较两个单件与一个双件概念。没有把二物合并成新个体。

## 狗遇上一只或许多只狗

[§31，41–42 页，参 §§54–55](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_42>)

> viele Hunde

弗雷格举狗遇到别的狗的例子，谈到动物对一与多的不同反应。把场合和一、多分别编码，便可比较两个单项场合的反应记录和计数判断。

### 1817

例证　[`twoOccasions`](../../PhilosophyLean/FregeRussellBooks.lean#L7480)

两套反应都逐场合区分一与多。一套在两个单项场合的记录不同，一套相同。两个单件概念各自都能判为一。

~~~text
∃(r, s : 𝔹 → 𝔹 → ℕ) . (∀(c : 𝔹) . r(c, true) ≠ r(c, false) ∧ s(c, true) ≠ s(c, false)) ∧ r(true, true) ≠ r(false, true) ∧ s(true, true) = s(false, true) ∧ says(1, λ(a : 𝔹) . a = true) ∧ says(1, λ(a : 𝔹) . a = false)
~~~

**范围**　判断按模型的计数规则给出。没有以反应记录判定动物会不会数。

### 1818

反例　[`noIndividualTest`](../../PhilosophyLean/FregeRussellBooks.lean#L2296)

有两个相异对象时，找不到一个个体性质，使每个非空概念恰在其下各项都有此性质时才数为一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ ¬(∃(P : A → Prop) . ∀(F : A → Prop) . (∃(x : A) . F(x)) ⟶ (count(C, F) = count(C, λ(x : A) . x = a) ↔ (∀(x : A) . F(x) ⟶ P(x))))
~~~

**范围**　即便去掉空概念，全体单件都要通过，任意两件合取也就会通过。

## 计算恰要用到单位的组成时

[§33，43–44 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_44>)

> wieviel Stunden haben 3 Tage

若要求每一个可数的东西都不可再分，问三天有多少小时便很难处理。按题给一天二十四小时，单位的组成进入解题。

### 1819

例证　[`wholeDays`](../../PhilosophyLean/FregeRussellBooks.lean#L2310)

三种日号与每天二十四个时号组成的有序对，同七十二个连续位置有一一配对。

~~~text
Nonempty(Matching(Fin(3) × Fin(24), Fin(72)))
~~~

**范围**　用商、余数解码。约定各日等长，未从这里推导历法。

## 撇开黑白，猫还剩几只

[§§34–35，44–46 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_45>)

> weissen und einer schwarzen Katze

抽去毛色得到一个猫概念。两只猫都能归到它下面，把握同一概念这件事本身却没有把两只变成一只。

### 1820

推论　[`twoCats`](../../PhilosophyLean/FregeRussellBooks.lean#L2324)

若 p、q 都是猫，一白一不白，猫的数既不为零也不为一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (cat, white : A → Prop) (p, q : A) . cat(p) ⟶ cat(q) ⟶ white(p) ⟶ ¬white(q) ⟶ count(C, cat) ≠ zero(C) ∧ count(C, cat) ≠ count(C, λ(x : A) . x = p)
~~~

**范围**　毛色足以见其有别。既未断定 q 为黑，也未排除第三只。

## 一的反复书写与所指的数目

[§§36–39，46–51 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_48>)

> Wiederholung der Idee einer Einheit

重复一次单位观念，可以得到两个出现位置。要由此数出两个对象，所指是否同一就无法靠重复掠过。

### 1821

推论　[`repeatedOne`](../../PhilosophyLean/FregeRussellBooks.lean#L2330)

两个位置所指的全体恰数为一，当且仅当两处指同一对象。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (name : 𝔹 → A) . count(C, λ(x : A) . ∃(i : 𝔹) . name(i) = x) = count(C, λ(x : A) . x = name(true)) ↔ name(false) = name(true)
~~~

**范围**　按所指成类。若数出现位置，两个位置原来就不同。

### 1822

推论　[`coalescence`](../../PhilosophyLean/FregeRussellBooks.lean#L2856)

任给一族名称并选定其中一名，所指全体数为一恰当各名都与它同指。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (I : 𝒰[v]) (name : I → A) (i : I) . count(C, λ(x : A) . ∃(j : I) . name(j) = x) = count(C, λ(x : A) . x = name(i)) ↔ (∀(j : I) . name(j) = name(i))
~~~

**范围**　选定一项排除了空族。名称可以无限多。

## 带撇号的单位与减法

[§38，49–50 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_49>)

> Was würde aber das Ergebniss

按杰文斯的写法，逐项算出从三件中拿掉第二、第三件和拿掉第四、第五件的结果。再看方程有三个根时根的数目与根值的用法。

### 1823

反例　[`removalNotSubtraction`](../../PhilosophyLean/FregeRussellBooks.lean#L2925)

只给两份无重复表的项数，没有一个二元运算对所有表都能算出从第一表删去第二表所列对象后的项数。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . ¬(∃(op : B → B → B) . ∀(xs, ys : List(ℕ)) . once(xs) ⟶ once(ys) ⟶ op(count(C, entries(xs)), count(C, entries(ys))) = count(C, λ(i : ℕ) . entries(xs, i) ∧ ¬entries(ys, i)))
~~~

**范围**　从同一三项表删去其中两项，或指定两项都在表外。未要求被删表包含在原表中。

### 1824

反例　[`rootsNotSum`](../../PhilosophyLean/FregeRussellBooks.lean#L2946)

三个不同自然数的个数不能决定它们的和。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . ¬(∃(s : B → ℕ) . ∀(a, b, c : ℕ) . once(a ∷ b ∷ c ∷ []) ⟶ s(count(C, entries(a ∷ b ∷ c ∷ []))) = (a + b) + c)
~~~

**范围**　取书中的二、五、四和另一组三项比较。只检验列表，未重建求根过程。

## 位置和间隔

[§§40–41，51–54 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_53>)

> ein psychologisches Erforderniss

相继出现有助于分辨各项。在各项不变时拉大时间间隔，可以检查把时间差别本身收入数的后果。

### 1825

例证　[`intervalFree`](../../PhilosophyLean/FregeRussellBooks.lean#L2958)

把零号同任意正位置组成一对，换掉正位置，各对所得的数都相同。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) (i, j : ℕ) . count(C, entries(0 ∷ (i + 1) ∷ [])) = count(C, entries(0 ∷ (j + 1) ∷ []))
~~~

**范围**　只比较两个不同位置的计数。时间连续性和实际计数经历没有编码。

## 划记一次的条件

[§§42–43，54–55 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_54>)

> die Stelle in der Reihe

将对象排成一列已经要能区分对象。施罗德所举的写法又要注意，一项只画一道，几个一之间画上加号，以免读成十进制的连写。

### 1826

反例　[`unfaithfulStrokes`](../../PhilosophyLean/FregeRussellBooks.lean#L2963)

写两次 a 与先写 a 后写相异的 b，记录长度相同，记入的不同对象数相异。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ len(a ∷ a ∷ []) = len(a ∷ b ∷ []) ∧ count(C, entries(a ∷ a ∷ [])) ≠ count(C, entries(a ∷ b ∷ []))
~~~

**范围**　笔画计的是出现次数。重复是否代表同一个对象须另查。

### 1827

推论　[`readWriting`](../../PhilosophyLean/FregeRussellBooks.lean#L2982)

按规定把 n 写成相间排列的一和分隔符，再读一的个数总得回 n。

~~~text
∀(n : ℕ) . readOnes(writing(n)) = n
~~~

**范围**　布尔真码表示一，假码分隔。读后写能否复原任意串没有承诺。

### 1828

推论　[`sameWriting`](../../PhilosophyLean/FregeRussellBooks.lean#L2990)

两表各自不重记时，按长度生成的规范写法相同，当且仅当两表所列对象的数相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (xs, ys : List(A)) . once(xs) ⟶ once(ys) ⟶ (writing(len(xs)) = writing(len(ys)) ↔ count(C, entries(xs)) = count(C, entries(ys)))
~~~

**范围**　相同的是计数记号，不能靠它恢复对象及其排列。

## 先认出旧项，再添新划

[§44，55–56 页，回接 §43](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_55>)

> Zahlen-Abstraction

如果准许检查某物是否已经记过，可以说明划记为什么正确。这个算法所需的相等判定，也说明了抽去特殊差别以前所做的工作。

### 1829

辅助引理　[`recordTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7502)

能判定相等时，按从表尾向前的次序略过已有项，结果无重复且所收对象不变。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (l : List(A)) . once(record(l)) ∧ entries(record(l)) = entries(l)
~~~

**范围**　留下每个对象的最后一次出现。结论只涉及无重复和所收范围。

### 1830

推论　[`recordLength`](../../PhilosophyLean/FregeRussellBooks.lean#L7518)

给两份可判同的记录，去重后长度相等恰当原来各自所列的不同对象等数。

~~~text
∀(A, B : 𝒰) (inst : DecidableEq(A)) (K : Counting(A, B)) (l, k : List(A)) . len(record(l)) = len(record(k)) ↔ count(K, entries(l)) = count(K, entries(k))
~~~

**范围**　要求输入是有限表，允许原始记录有重复。

## 地球两极与列举的完整性

[§44，56–57 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_56>)

> die Erde hat zwei Pole

说地球有两极，北极不同于南极只给出了其中一个条件。先查两名都指极、所指有别，再查有没有漏掉别的极。

### 1831

推论　[`poles`](../../PhilosophyLean/FregeRussellBooks.lean#L3001)

已知两个不同的指定对象都落在 F 下，F 与这对等数恰当每个 F 都是这两个之一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) (n, s : A) . F(n) ⟶ F(s) ⟶ n ≠ s ⟶ (count(C, F) = count(C, entries(n ∷ s ∷ [])) ↔ (∀(x : A) . F(x) ⟶ x = n ∨ x = s))
~~~

**范围**　已给的两项不能少，穷尽性是剩下的一问。

### 1832

例证　[`poleCountermodels`](../../PhilosophyLean/FregeRussellBooks.lean#L3049)

两个名字各指一项仍可漏掉别项。范围恰含两项时，两个名字也可同指其一。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . (∃(F : ℕ → Prop) (n, s : ℕ) . F(n) ∧ F(s) ∧ n ≠ s ∧ count(C, F) ≠ count(C, entries(0 ∷ 1 ∷ []))) ∧ (∃(F : ℕ → Prop) (n, s : ℕ) . F(n) ∧ F(s) ∧ n = s ∧ count(C, F) = count(C, entries(0 ∷ 1 ∷ [])))
~~~

**范围**　第二例刻意撤去两名各占一极的要求。例中名字未按方位解释。

### 1833

辅助引理　[`pairFormula`](../../PhilosophyLean/FregeRussellBooks.lean#L3039)

每添一项就同先前各项各比一次，n＋1 项的比较总数乘二等于 (n＋1)n。

~~~text
∀(n : ℕ) . 2 · pairChecks(n + 1) = (n + 1) · n
~~~

**范围**　每一无序对只列一次。千项时是四十九万九千五百次。

**相关校读证明**　[Frege.thousand](../companion/Frege.md#s9)

### 1834

反例　[`noPairReader`](../../PhilosophyLean/FregeRussellBooks.lean#L3024)

在有对象的域里，即便给出每一对不同实例，也没有规则能单凭这张关系表对一切概念读出其数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) . ¬(∃(read : (A → A → Prop) → B) . ∀(F : A → Prop) . read(distinctPairs(F)) = count(C, F))
~~~

**范围**　空概念和单件概念都给空关系。保留关系以外的实例清单则情形改变。

**相关校读证明**　[Frege.recoverPairs](../companion/Frege.md#s10)

### 1835

推论　[`constantMarkFails`](../../PhilosophyLean/FregeRussellBooks.lean#L87)

若概念下有两个相异对象，统一给所有实例同一个标记，凭标记相同便不能推出对象相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (F : A → Prop) (x, y : A) . F(x) ⟶ F(y) ⟶ x ≠ y ⟶ (∀(mark : A → B) . (∀(a, b : A) . F(a) ⟶ F(b) ⟶ mark(a) = mark(b)) ⟶ ¬(∀(a, b : A) . F(a) ⟶ F(b) ⟶ mark(a) = mark(b) ⟶ a = b))
~~~

**范围**　共同的标志仍可用来认出哪些东西该数，无法单凭它逐件重认。

## 国民数的改变和成员的更替

[§46，59–60 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_60>)

> eine Function der Zeit

说某人属于一国已经带上时间。将各时刻的隶属关系作参数，可以检查人数变化同成员变化怎样相连。

### 1836

推论　[`membershipChange`](../../PhilosophyLean/FregeRussellBooks.lean#L3064)

若两时刻成员数不同，至少有一个对象在两时刻的成员资格不相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (T : 𝒰[v]) (memberOf : T → A → Prop) (t, r : T) . count(C, memberOf(t)) ≠ count(C, memberOf(r)) ⟶ (∃(x : A) . ¬(memberOf(t, x) ↔ memberOf(r, x)))
~~~

**范围**　逆否地用逐点同值推出所数相等。未说变化一定来自同一个方向。

### 1837

反例　[`exchangeMembers`](../../PhilosophyLean/FregeRussellBooks.lean#L3074)

有两名不同对象时，能造两种成员范围，一名退出一名加入，总数却不变。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ (∃(F, G : A → Prop) . (F(a) ∧ ¬G(a)) ∧ (G(b) ∧ ¬F(b)) ∧ count(C, F) = count(C, G))
~~~

**范围**　两次各收一名就够。存在这样的范围，并非描述实际人口事件。

## 鲸与哺乳动物

[§47，60–61 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_60>)

> dem des Säugethiers

概念之间的从属关系可以用关于任意对象的条件句来表明。根据哪些观察承认这种从属，另有一层问题。

### 1838

推论　[`subsumptionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L3081)

一个对象属于鲸，当且仅当凡包含全部鲸的谓词都适用于它。

~~~text
∀(A : 𝒰[u]) (whale : A → Prop) (a : A) . (∀(mammal : A → Prop) . (∀(x : A) . whale(x) ⟶ mammal(x)) ⟶ mammal(a)) ↔ whale(a)
~~~

**范围**　变量虽名 mammal，实际遍历任意谓词。反推必须允许把鲸本身也代进去。

## 在同一名称下合看

[§§48–51，61–64 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_62>)

> Geldstück oder Münze

两种钱币可以在同一概念下计数。组装更细的标志时，各自有所指的标志能否合用，要查有无同一实例。

### 1839

例证　[`twoMarks`](../../PhilosophyLean/FregeRussellBooks.lean#L3087)

在有相异二物的域里，可让 P、Q 各取一物，R 两物都取。P 与 Q 共具者数为零，P 与 R 共具者数为一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ (∃(P, Q, R : A → Prop) . P(a) ∧ Q(b) ∧ R(a) ∧ R(b) ∧ count(C, λ(x : A) . P(x) ∧ Q(x)) = zero(C) ∧ count(C, λ(x : A) . P(x) ∧ R(x)) = count(C, λ(x : A) . x = a))
~~~

**范围**　构造用两个单件概念及其并。不从名称相同推断概念的全部内容相同。

## 四匹骏马

[§52，64 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_64>)

> vier edle Rosse

「骏」可以逐匹说。也将「四」逐匹试说，比较同一马群与单从其中取出一匹的情形。

### 1840

反例　[`noNumericalAdjective`](../../PhilosophyLean/FregeRussellBooks.lean#L3098)

给定至少含二物的概念 F，不存在一种个体性质，能对 F 的每个非空子概念 G 都以「各项皆有此性质」表达 G 与 F 等数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) (a, b : A) . F(a) ⟶ F(b) ⟶ a ≠ b ⟶ ¬(∃(P : A → Prop) . ∀(G : A → Prop) . (∃(x : A) . G(x)) ⟶ (∀(x : A) . G(x) ⟶ F(x)) ⟶ (count(C, G) = count(C, F) ↔ (∀(x : A) . G(x) ⟶ P(x))))
~~~

**范围**　先代 F 本身，再取一个单件。只需这些子概念就足以发生冲突。

## 直角的条件与数零

[§53，64–65 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_64>)

> rechtwinkliges, geradliniges, gleichseitiges Dreieck

直角是对三角形的要求。说不存在直线围成的直角等边三角形，给整个复合概念以数零。几何条件怎样保证没有实例，则须另外推。

### 1841

推论　[`noRightEquilateral`](../../PhilosophyLean/FregeRussellBooks.lean#L3110)

若三角形三角之和为 180 度，则首角 90 度而三角相等的三角形数为零。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (triangle : A → Prop) (p, q, r : A → ℕ) . (∀(x : A) . triangle(x) ⟶ (p(x) + q(x)) + r(x) = 180) ⟶ count(C, λ(x : A) . triangle(x) ∧ p(x) = 90 ∧ p(x) = q(x) ∧ q(x) = r(x)) = zero(C)
~~~

**范围**　式中只有角，没有边。等边须能推出等角，原式还选定了第一个角。补证将这层前提和三种位置写明。

**相关校读证明**　[Frege.straight](../companion/Frege.md#s11) · [Frege.noBridge](../companion/Frege.md#s12)

## 说存在与从标志推出存在

[§53，65 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_65>)

> der ontologische Beweis

弗雷格明确说上帝存在的本体论证明未达目的。他又提醒，有时可从概念标志间接推出存在或唯一。直接把一项标志说给一个已属此概念的对象，与推得已有这样的对象，所需根据不同。

### 1842

例证　[`conditionalAndWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L3120)

任给标志，都有空概念满足「其下各项都有此标志」。另一方面，自然数中使二倍等于八者恰与四的单件概念等数。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . (∀(P : ℕ → Prop) . ∃(F : ℕ → Prop) . (∀(x : ℕ) . F(x) ⟶ P(x)) ∧ ¬(∃(x : ℕ) . F(x))) ∧ count(C, λ(x : ℕ) . 2 · x = 8) = count(C, λ(x : ℕ) . x = 4)
~~~

**范围**　后例可实际提出四并证明唯一。方程是为检验间接推论所加，未形式化全篇神学论证。

### 1843

推论　[`secondOrderMembership`](../../PhilosophyLean/FregeRussellBooks.lean#L3130)

若地球卫星恰为 a，所有这类卫星都是天体，且另有不同天体 b，则前一概念数为一，后一概念的数异于一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (moon, body : A → Prop) (a, b : A) . (∀(x : A) . moon(x) ↔ x = a) ⟶ (∀(x : A) . moon(x) ⟶ body(x)) ⟶ body(b) ⟶ a ≠ b ⟶ count(C, moon) = count(C, λ(x : A) . x = a) ∧ count(C, body) ≠ count(C, λ(x : A) . x = a)
~~~

**范围**　卫星概念从属于天体概念。落到「恰有一例」这一高阶概念之下的资格没有一同传过去。

## 红物分开以后仍红

[§54，65–67 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_66>)

> Begriff des Rothen

切开一件红物，部分仍可归入「红」这个概念。要从中推出关于数目的结论，还得看这种分割是否对每个合格部分都能继续。

### 1844

推论　[`divisibilityExcludesFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L3214)

若真部分关系传递且无自指，非空概念下每项又都有同属此概念的真部分，这一概念的数不在有限数列内。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) (part : A → A → Prop) . (∀(a : A) . ¬part(a, a)) ⟶ (∀(a, b, c : A) . part(a, b) ⟶ part(b, c) ⟶ part(a, c)) ⟶ (∃(a : A) . F(a)) ⟶ (∀(a : A) . F(a) ⟶ (∃(b : A) . F(b) ∧ part(b, a))) ⟶ ¬Finite(C, count(C, F))
~~~

**范围**　非空和每项皆可续分都用到了。形式条件只取每次至少一个合格部分。

### 1845

反例　[`singleDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L3222)

即使一个合格整体下有两个合格真部分，部分关系传递且无自指，所数仍可有限。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . ∃(F : ℕ → Prop) (part : ℕ → ℕ → Prop) . Finite(C, count(C, F)) ∧ (∀(a : ℕ) . ¬part(a, a)) ∧ (∀(a, b, c : ℕ) . part(a, b) ⟶ part(b, c) ⟶ part(a, c)) ∧ F(0) ∧ F(1) ∧ F(2) ∧ part(1, 0) ∧ part(2, 0)
~~~

**范围**　用三项只分一层，不能据此反驳可无限续分的情形。

## Zahl 一词的字母和音节

[§54，66–67 页，回接 §46](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_66>)

> Silbe des Wortes Zahl

Zahl 这个词的 Z、a、h、l 逐字母分开，按音节却是一个整体。字母的位置都在里面，单个字母没有成为这个词的音节。

### 1846

例证　[`wordZahl`](../../PhilosophyLean/FregeRussellBooks.lean#L7525)

四个位置上能作两族分组，都覆盖每个位置，字母组不数为一，音节组数为一，而且无一字母组属于音节组。

~~~text
∃(letters, syllables : (Fin(4) → Prop) → Prop) . (∀(x : Fin(4)) . (∃(F : Fin(4) → Prop) . letters(F) ∧ F(x)) ∧ (∃(F : Fin(4) → Prop) . syllables(F) ∧ F(x))) ∧ ¬says(1, letters) ∧ says(1, syllables) ∧ (∀(F : Fin(4) → Prop) . letters(F) ⟶ ¬syllables(F))
~~~

**范围**　原式对字母只排除一。补证 fourMarks 另按整句规则逐件验为四。

**相关校读证明**　[Frege.fourMarks](../companion/Frege.md#s13)

### 1847

推论　[`existsIff`](../../PhilosophyLean/FregeRussellBooks.lean#L269)

有对象落在概念下，当且仅当该概念的数不同于零。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . (∃(x : A) . F(x)) ↔ count(C, F) ≠ zero(C)
~~~

**范围**　用已取定的计数准则和空概念之数。单单有一个概念表达式不担保左边成立。

## 从零、一到不定的 n

[§§55–56，67–68 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_67>)

> unter F fallend, aber nicht a

以没有对象落在 F 下释零，继而试释一与后继。把确定的数词换作不定的 n，须交代可以填进这个位置的范围。

### 1848

概念与条件　[`saysOne`](../../PhilosophyLean/FregeRussellBooks.lean#L3764)

按删项规则，「F 有一个」等价于并非每物都不在 F 下，且任意两个落在它下面的对象必相同。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . says(1, F) ↔ ¬(∀(x : A) . ¬F(x)) ∧ (∀(x, y : A) . F(x) ⟶ F(y) ⟶ x = y)
~~~

**范围**　从否定全无到给出一项用经典推理。删项次数仍是外部自然数。

### 1849

反例　[`duplicateValues`](../../PhilosophyLean/FregeRussellBooks.lean#L3779)

可有一套赋数关系和后继，指定的零、一及对任意标签的后继条件都满足，同一个概念仍获两个不同标签。

~~~text
∀(A : 𝒰[u]) . ∃(has : (A → Prop) → ℕ × 𝔹 → Prop) (s : ℕ × 𝔹 → ℕ × 𝔹) . (∀(F : A → Prop) . has(F, ⟨0, false⟩) ↔ (∀(x : A) . ¬F(x))) ∧ (∀(F : A → Prop) . has(F, ⟨1, false⟩) ↔ ¬(∀(x : A) . ¬F(x)) ∧ (∀(x, y : A) . F(x) ⟶ F(y) ⟶ x = y)) ∧ s(⟨0, false⟩) = ⟨1, false⟩ ∧ (∀(F : A → Prop) (n : ℕ × 𝔹) . has(F, s(n)) ↔ (∃(x : A) . F(x) ∧ has(without(F, x), n))) ∧ (∃(F : A → Prop) (i, j : ℕ × 𝔹) . has(F, i) ∧ has(F, j) ∧ i ≠ j)
~~~

**范围**　把每个步数复制成两条带色的链，计数条件不看颜色。没有要求从指定零生成全部标签。

## 恺撒与数的同一判准

[§56，68 页。参 §§66–68](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_68>)

> Julius Caesar

同一概念给出的数须唯一。另一个困难在于，能否把一个已知对象认作某个数。以下已要求每个概念单值，试验等数准则能否排定与普通名字的同一。

### 1850

例证　[`mixedIdentity`](../../PhilosophyLean/FregeRussellBooks.lean#L107)

给定计数实现和概念 F，将数值域加一维标签后，有两个合规实现，对同一个对象是否为 F 的数给相反答案。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . ∃(c, d : Counting(A, B × 𝔹)) (outsider : B × 𝔹) . count(c, F) = outsider ∧ count(d, F) ≠ outsider
~~~

**范围**　另选的对象在第一个实现中正是数。变量 outsider 没有预先保证它在两边都不是数。

### 1851

例证　[`caesarQuestion`](../../PhilosophyLean/FregeRussellBooks.lean#L1548)

以自然数为对象，两种实现同意全部数项之间的等号。对象代码零在一种实现是某个数，在另一种从不充当数。

~~~text
(∀(F, G : ℕ → Prop) . count(sameDomain, F) = count(sameDomain, G) ↔ count(spareObject, F) = count(spareObject, G)) ∧ (∃(F : ℕ → Prop) . count(sameDomain, F) = 0) ∧ ¬(∃(F : ℕ → Prop) . count(spareObject, F) = 0)
~~~

**范围**　模型里代码零指向无限数的那一类。勿与空概念的数混淆。

### 1852

推论　[`fixedDomainCaesar`](../../PhilosophyLean/FregeRussellBooks.lean#L2244)

给定一个数也在原对象域中的计数实现，任取 F 和指定对象，都能在原域重配数值，使 F 的数一次命中它、一次避开它。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (F : A → Prop) (caesar : A) . ∃(D, E : Counting(A, A)) . count(D, F) = caesar ∧ count(E, F) ≠ caesar
~~~

**范围**　这里只保证第二种重配让 F 避开，其他概念仍有可能命中。

### 1853

辅助引理　[`shiftProperties`](../../PhilosophyLean/FregeRussellBooks.lean#L2346)

若列中各项互异，把每项送到后继、其余对象不动，所得映射为单射且完全略过原首项。

~~~text
∀(A : 𝒰[u]) (f : ℕ → A) . (∀(i, j : ℕ) . f(i) = f(j) ⟶ i = j) ⟶ (∀(x, y : A) . shift(f, x) = shift(f, y) ⟶ x = y) ∧ (∀(x : A) . shift(f, x) ≠ f(0))
~~~

**范围**　先给一条以自然数编号的无重复列。离列对象不能同列内对象撞值。

### 1854

推论　[`caesarRange`](../../PhilosophyLean/FregeRussellBooks.lean#L2381)

同域计数一旦给定，就能另作两种同域实现，指定对象在其一是 F 的数，在其二不是任何概念的数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (F : A → Prop) (caesar : A) . ∃(D, E : Counting(A, A)) . count(D, F) = caesar ∧ (∀(G : A → Prop) . count(E, G) ≠ caesar)
~~~

**范围**　利用同域计数所迫出的无穷列腾出位置，再换到指定对象。未把外延成员解释也同时固定。

## 木星有四颗卫星的两种说法

[§57，68–69 页，对读 §§76–83](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_69>)

> die Zahl der Jupitersmonde ist vier

弗雷格把书中的计数句改写为「木星卫星的数是四」。这里的「是」使两个对象项相等。要把删项式的整句用法接到这种等式，需要能逐项指出数列中的对象。

### 1855

推论　[`saysIffCount`](../../PhilosophyLean/FregeRussellBooks.lean#L3792)

给定同域计数，对任何自然数步数 n，按删项说 F 有 n 个，恰当 F 的数等于从零算起第 n 步的对象。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (n : ℕ) (F : A → Prop) . says(n, F) ↔ count(C, F) = term(fromFrege(C), n)
~~~

**范围**　借用后文的后继和计数定理。木星例沿用原文说法，不据此断言今日统计数。

## Gold 的印字与字母数

[§58，69–70 页及注 79](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_70>)

> Buchstabe des Wortes Gold

在心中保持 Gold 这个印字的样子，问到字母有多少，未必要让图像更清楚。须知道在数什么。

### 1856

例证　[`gold`](../../PhilosophyLean/FregeRussellBooks.lean#L3814)

Gold 转成字符表长度为四，所含字符的数不同于只收大写 G 的数。

~~~text
∀(B : 𝒰[v]) (C : Counting(Char, B)) . len(String.toList("Gold")) = 4 ∧ count(C, entries(String.toList("Gold"))) ≠ count(C, entries(Char.ofNat(71) ∷ []))
~~~

**范围**　四个字母互异。本例的大写对照是增设的，字符串只固定字样。

## 内心图像与句中成分

[§§59–61，70–72 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_71>)

> den logischen Bestandtheilen

弗雷格提出整句有意义，各部分由此获得内容，内在图像无须逐个配齐逻辑成分。下例以两种图像解释只含等号、假和蕴涵的句子，逐项核对真值。

### 1857

推论　[`pictures`](../../PhilosophyLean/FregeRussellBooks.lean#L7466)

任取所指赋值和两值图像赋值，所有句子的真值都相合，恰当任意两项在两边同指与否都相合。

~~~text
∀(A, B, N : 𝒰) (u : A → B) (v : N → B) (i : A → 𝔹) (j : N → 𝔹) . (∀(p : Sentence(A, N)) . truth(u, v, p) ↔ truth(i, j, p)) ↔ (∀(x, y : A ⊎ N) . value(u, v, x) = value(u, v, y) ↔ value(i, j, x) = value(i, j, y))
~~~

**范围**　包括两类名之间的等号。两值限制来自模型，判准只及真值，不判定意义相同。

**相关校读证明**　[Frege.threePictures](../companion/Frege.md#s14)

## 在等式两侧重认

[§§62–63，73–74 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_73>)

> Sinn einer Zahlengleichung

§62 讨论数在没有相应表象和直观时的给出。既已把数当独立对象来用，便要能重认同一个数。可以先用一个已有的关系来判定两个数项相等。

### 1858

推论　[`internalAgreement`](../../PhilosophyLean/FregeRussellBooks.lean#L3851)

两种取值都让 R 恰好对应值相等，普通名字解释不变，则每个只在同类项之间作等式的句子在两边同真同假。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (N : 𝒰[w]) (R : A → A → Prop) (d, e : A → B) . presents(R, d) ⟶ presents(R, e) ⟶ (∀(name : N → B) (p : Sentence(A, N)) . internal(p) ⟶ (truth(d, name, p) ↔ truth(e, name, p)))
~~~

**范围**　两种等式可出现在同一个条件句里，但等号两边不能跨类。

## 由平行改读为方向同一

[§64，74–75 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_75>)

> Wir zerspalten den Inhalt

将平行判断重新切分，分给两条线各一个方向项，再用一般等号联结。先须查平行本身的性质，才不至于用刚要说明的等号代为担保。

### 1859

推论　[`necessary`](../../PhilosophyLean/FregeRussellBooks.lean#L3874)

若 R 恰好由取值相等表达，每项必自相关，且同与第三项相关的两项必彼此相关。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (d : A → B) . presents(R, d) ⟶ conditions(R)
~~~

**范围**　第二条按 R x z 和 R y z 推 R x y。这里用包含重合情形的平行。

### 1860

反例　[`noDirection`](../../PhilosophyLean/FregeRussellBooks.lean#L3891)

任给值域 B，自然数上都能取一种自反而对称的关系，使任一取值于 B 的函数都不能以函数值相等表示这项关系。

~~~text
∀(B : 𝒰[v]) . ∃(R : ℕ → ℕ → Prop) . (∀(x : ℕ) . R(x, x)) ∧ (∀(x, y : ℕ) . R(x, y) ⟶ R(y, x)) ∧ (∀(d : ℕ → B) . ¬presents(R, d))
~~~

**范围**　证明对每个值域都选相差至多一的关系。零和二都邻一，彼此却不邻。这是对抽象所需条件的检验。

## 关于方向的判断中替换代表线

[§65，76–77 页及注 84–86](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_77>)

> allgemeinen Ersetzbarkeit

要说两方向相同，换过代表线以后，关于方向所说的话须保持。这里先固定方向的解释，再分别问句式和述谓怎样保证这个要求。

### 1861

推论　[`replaceEverywhere`](../../PhilosophyLean/FregeRussellBooks.lean#L3915)

若 R 由值相等表示，x 与 y 相关恰当在每个允许句式中用它们轮流填同一个可重复空位，真值总相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (N : 𝒰[w]) (R : A → A → Prop) (d : A → B) . presents(R, d) ⟶ (∀(name : N → B) (x, y : A) . R(x, y) ↔ (∀(p : Sentence(Option(A), N)) . truth(λ(a : Option(A)) . d(getD(a, x)), name, p) ↔ truth(λ(a : Option(A)) . d(getD(a, y)), name, p)))
~~~

**范围**　准许混合等式。反推只需拿固定的 x 项同空位相比，未检验引述等语境。

### 1862

推论　[`admissiblePredicate`](../../PhilosophyLean/FregeRussellBooks.lean#L3901)

若两线有 R 关系恰好表示它们的方向值相等，那么一个关于线的性质能写成关于其方向值的性质，当且仅当换成 R 相关的线总不改变它。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (d : A → B) . presents(R, d) ⟶ (∀(P : A → Prop) . (∃(Q : B → Prop) . ∀(x : A) . P(x) ↔ Q(d(x))) ↔ (∀(x, y : A) . R(x, y) ⟶ (P(x) ↔ P(y))))
~~~

**范围**　所得性质只在已有方向的值域内受约束，扩到别处可以不唯一。

## 英格兰与地轴的方向

[§66，77–78 页及注 87](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_78>)

> Richtung der Erdaxe

读者自会区别英格兰和地轴方向。这里问那项解释本身给了多少理由。让两套解释同意已给的一切同类比较，再把等号两边换成不同种类的名字。

### 1863

例证　[`england`](../../PhilosophyLean/FregeRussellBooks.lean#L3932)

若关系满足自反和共同相关条款，任取一轴，都有两种给方向的办法，对内部句完全一致。固定名字在第一种指该轴方向，在第二种不指任何方向。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . conditions(R) ⟶ (∀(axis : A) . ∃(d, e : A → (A → Prop) × 𝔹) (name : 𝟙 → (A → Prop) × 𝔹) . presents(R, d) ∧ presents(R, e) ∧ (∀(p : Sentence(A, 𝟙)) . internal(p) ⟶ (truth(d, name, p) ↔ truth(e, name, p))) ∧ truth(d, name, eq(inl(axis), inr(⋆))) ∧ (∀(x : A) . ¬truth(e, name, eq(inl(x), inr(⋆)))))
~~~

**范围**　另取带标记的类作值域。试验所给判准的决定力，未带入英格兰的地理性质。

### 1864

推论　[`caesarSentences`](../../PhilosophyLean/FregeRussellBooks.lean#L3948)

已有同域计数且名字的指称固定时，可以保持每个内部句真值，让指定名字一次指 F 的数，另一次不指任何数。

~~~text
∀(A : 𝒰[u]) (N : 𝒰[w]) (C : Counting(A, A)) (name : N → A) (c : N) (F : A → Prop) . ∃(D, E : Counting(A, A)) . (∀(p : Sentence(A → Prop, N)) . internal(p) ⟶ (truth(count(D), name, p) ↔ truth(count(E), name, p))) ∧ truth(count(D), name, eq(inl(F), inr(c))) ∧ (∀(G : A → Prop) . ¬truth(count(E), name, eq(inl(G), inr(c))))
~~~

**范围**　内部句包括普通名字相互的等式，排除名字与数项的直接比较。

## 给出方式与对象的归类

[§67，78–79 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_79>)

> auf verschiedene Weise gegeben

同一对象可能由不同方式给出。若仅凭引入定义的方式便能把所指划入某一类，就得同时考察另一种定义下该对象的归属。

### 1865

推论　[`nameForm`](../../PhilosophyLean/FregeRussellBooks.lean#L3959)

有一种对象性质能肯定所有第一类项而否定所有普通名的所指，恰当两类项的值域完全不交。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (N : 𝒰[w]) (d : A → B) (name : N → B) . (∃(Q : B → Prop) . (∀(x : A) . Q(d(x))) ∧ (∀(n : N) . ¬Q(name(n)))) ↔ (∀(x : A) (n : N) . d(x) ≠ name(n))
~~~

**范围**　若用这性质来排除混合等式，先得有保证值域不交的理由。

### 1866

推论　[`directComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L9525)

任取两个自然数，把各自的单件概念拿来求数外延，两外延相等。

~~~text
∀(i, j : ℕ) . object(i) = object(j)
~~~

**范围**　直接将两单件配对，无需已经掌握相邻编号间的等式。

### 1867

例证　[`twoPresentations`](../../PhilosophyLean/FregeRussellBooks.lean#L9532)

任给轮数 k，能选 j，使零号与 j 号单件概念有别，数外延却相同。邻接合并在第 k 轮还够不到，下一轮才够到。任意对象性质可转移，邻接假设下的同一也可在演绎系统中推出。

~~~text
∀(k : ℕ) . ∃(j : ℕ) . singled(0) ≠ singled(j) ∧ object(0) = object(j) ∧ ¬seen(k, 0, j) ∧ seen(k + 1, 0, j) ∧ (∀(P : ((ℕ → Prop) → Prop) → Prop) . P(object(0)) ⟶ P(object(j))) ∧ D(given(object) ⟶ object(0) = object(j))
~~~

**范围**　轮数只限一种传递算法。直接配对的证明不受这个限制。

## 另试外延这条路

[§68，79–80 页，回读 §64](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_79>)

> der Umfang des Begriffes

给 a 的方向以平行于 a 的诸线所成外延。给 F 的数以等数于 F 的诸概念所成外延。两次使用外延，第一处收的是线，第二处收的是概念。

### 1868

推论　[`directionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L3878)

以「同 x 有关系」这一谓词作 x 的值，值相等恰好表示原关系，当且仅当关系自反且同与第三项相关就彼此相关。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . presents(R, extent(R)) ↔ conditions(R)
~~~

**范围**　等值靠谓词外延相等。要再把这一值当作原域中的对象，需要别的说明。

## 在原域内给数外延取代表

[§68，80 页及注 88，接 §77](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_80>)

> gleichzahlig dem Begriffe F

以所有与 F 等数的概念作为一个整体，可以比较两个这样的整体。§77 要将零本身列入所数，接下来须分清在高一层构成外延和给它在原域找代表的条件。

### 1869

推论　[`exactCondition`](../../PhilosophyLean/FregeRussellBooks.lean#L1453)

能够给每个概念指派原对象域中的一个数且保持等数准则，当且仅当全部数外延所成的类型可以单射进对象域。

~~~text
∀(A : 𝒰[u]) . Nonempty(Counting(A, A)) ↔ EncodableNumbers(A)
~~~

**范围**　输入始终是对象的概念，输出为原域对象。这里只要求代表不同数外延，没问所有概念族。

### 1870

反例　[`noAllExtensions`](../../PhilosophyLean/FregeRussellBooks.lean#L1425)

从任意概念族到原对象域的赋值都做不到单射。

~~~text
∀(A : 𝒰[u]) (assign : Bundle(A) → A) . ¬(∀(E, H : Bundle(A)) . assign(E) = assign(H) ⟶ E = H)
~~~

**范围**　即便只看每个概念单独组成的族也会遇到对角矛盾。这个范围远大于数外延。

## 「包含得多」与数较大

[§69，80–81 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_81>)

> umfassender

设「与 G 等数」的外延包含于「与 F 等数」的外延，再查反向包含。这里比较的是外延的包含关系，只有另给条件才能用来论数的大小。

### 1871

推论　[`inclusionCollapses`](../../PhilosophyLean/FregeRussellBooks.lean#L2258)

每个同 G 等数者也同 F 等数，恰当两数外延相等。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . (∀(H : A → Prop) . numberExtension(G, H) ⟶ numberExtension(F, H)) ↔ numberExtension(G) = numberExtension(F)
~~~

**范围**　把 G 自身当检验项即可反推等数。此处论数外延互相包含。

## 比较所用的概念是否够用

[§68，80 页注 88](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> Umfang

注里提到同外延的概念未必相同。弗雷格暂借用读者对外延的理解。这里另给每个概念一些代号，试着允许缺号或重号，再观察可作的比较。

### 1872

推论　[`restrictedExtensions`](../../PhilosophyLean/FregeRussellBooks.lean#L3981)

只通过一张概念表检验等数，F、G 得到相同答卷恰有两种可能，可彼此配对，或两者都同表中任何一项不等数。

~~~text
∀(A : 𝒰[u]) (I : 𝒰[v]) (read : I → A → Prop) (F, G : A → Prop) . tested(read, F) = tested(read, G) ↔ Equinumerous(F, G) ∨ (∀(i : I) . ¬tested(read, F, i)) ∧ (∀(i : I) . ¬tested(read, G, i))
~~~

**范围**　两种情形可重叠。不同等数类若都没代表，就都只交出一串否定答复。

### 1873

例证　[`doubledConcepts`](../../PhilosophyLean/FregeRussellBooks.lean#L3998)

把每个概念给两个不同的标记，按首项读回概念。两份检验答卷相同仍恰当被检概念等数。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . ⟨F, false⟩ ≠ ⟨F, true⟩ ∧ (tested(λ(p : (A → Prop) × 𝔹) . π₁(p), F) = tested(λ(p : (A → Prop) × 𝔹) . π₁(p), G) ↔ Equinumerous(F, G))
~~~

**范围**　每类有代表才是要点。加一位标记只模拟记法差异，未分析概念内容。

## 自然数域中的有界概念与编号

[§68，80 页。以下是另作的同域实现](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_80>)

> die Anzahl, welche dem Begriffe F zukommt

用自然数本身作可数对象，依次从空概念的数构成有限数外延。先查有界的概念，再查不在这份编号中的数能有几个。

### 1874

推论　[`boundedNumbered`](../../PhilosophyLean/FregeRussellBooks.lean#L1224)

若 F 的所有实例均小于给定自然数 k，F 的数外延必等于某个有限步数生成的外延。

~~~text
∀(k : ℕ) (F : ℕ → Prop) . (∀(x : ℕ) . F(x) ⟶ x < k) ⟶ numbered(numberExtension(F))
~~~

**范围**　只要求存在一个编号，包括 k 为零时的空概念。

### 1875

推论　[`otherNumberUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L1337)

自然数域里，两个概念的数外延若都无有限编号，它们的数外延必相同。

~~~text
∀(F, G : ℕ → Prop) . ¬numbered(numberExtension(F)) ⟶ ¬numbered(numberExtension(G)) ⟶ numberExtension(F) = numberExtension(G)
~~~

**范围**　两个无界子集都能按递增次序列举。未把任意无穷基数合成一个。

### 1876

推论　[`codeTest`](../../PhilosophyLean/FregeRussellBooks.lean#L1348)

两概念的数外延所得代码相等，恰当外延相等。

~~~text
∀(F, G : ℕ → Prop) . code(numberExtension(F)) = code(numberExtension(G)) ↔ numberExtension(F) = numberExtension(G)
~~~

**范围**　把有限编号 n 编为 n＋1，未获有限编号的情形编为零。单射性只在数外延上要求。

## 把「H 是这个外延的成员」也写成规则

[§68，80 页及注 88。二进位解释是补设](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_80>)

> Umfang

上一模型给各个数外延分配一个位号。现在把自然数 a 的第 i 位当作一项回答，说明位号 i 那个等数类中的概念是否属于 a 所代表的外延。

### 1877

推论　[`readOnly`](../../PhilosophyLean/FregeRussellBooks.lean#L5246)

只点亮 F 的计数代码所指的那一位，读回的外延就是与 F 等数的全体。

~~~text
∀(F : ℕ → Prop) . readBits(2 ^ count(sameDomain, F)) = numberExtension(F)
~~~

**范围**　新代表为二的相应次幂，位号来自先前的模型。空概念之数占第一位号，即指数一。

### 1878

推论　[`bitModel`](../../PhilosophyLean/FregeRussellBooks.lean#L5257)

这一读法使每个数外延都恰有一个对象作为代表。

~~~text
Represents(readBits)
~~~

**范围**　并不要求每个自然数都表示某个数外延。可以同时点亮几位。

### 1879

推论　[`finiteUnions`](../../PhilosophyLean/FregeRussellBooks.lean#L5266)

将一张有限概念表的相应位合并，读回的族收下 H，恰当 H 与表中某项等数。

~~~text
∀(L : List(ℕ → Prop)) (H : ℕ → Prop) . readBits(pack(L), H) ↔ (∃(F : ℕ → Prop) . F ∈ L ∧ Equinumerous(H, F))
~~~

**范围**　空表得空族，重复列入同一等数类也只亮一次。

### 1880

反例　[`arbitraryUnionsFail`](../../PhilosophyLean/FregeRussellBooks.lean#L5305)

无论怎样让自然数代表概念族，都不可能把任取一批有限数外延所得的并全部表示出来。

~~~text
∀(E : ℕ → Bundle(ℕ)) . ¬(∀(I : ℕ → Prop) . ∃(a : ℕ) . ∀(F : ℕ → Prop) . E(a, F) ↔ (∃(n : ℕ) . I(n) ∧ count(sameDomain, F) = n + 1))
~~~

**范围**　索引集合可无限。反例只用位号 n＋1，不靠无穷数所在的零号位。

## 数外延与非数外延的宽窄

[§69，81 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_81>)

> ein anderer Begriffsumfang

若凡与 G 等数的概念都与 F 等数，反过来凡与 F 等数的概念也都与 G 等数。弗雷格还容许数的外延比另一个概念的外延宽或窄。真有宽窄之别时，依定义，后者便不能是数。这里的宽窄指包含关系，须同数的大小分清。

### 1881

推论　[`outsideExtents`](../../PhilosophyLean/FregeRussellBooks.lean#L4008)

给定原域中一物，每个数外延都有成员也有不属它的概念，空族和全族都不是数外延。

~~~text
∀(A : 𝒰[u]) (a : A) (F : A → Prop) . (∃(H : A → Prop) . numberExtension(F, H)) ∧ (∃(H : A → Prop) . ¬numberExtension(F, H)) ∧ ¬IsNumber(λ(x : A → Prop) . ⊥) ∧ ¬IsNumber(λ(x : A → Prop) . ⊤)
~~~

**范围**　不可省掉域中一物来保证有不属者。空族连空概念都不收，与零的数外延有别。

### 1882

例证　[`largerThanZero`](../../PhilosophyLean/FregeRussellBooks.lean#L5285)

把空概念与单件概念的位号合在一起，所得族包含零的整个数外延，另收一个单件概念，它自身没有表示一个数。

~~~text
[F : ℕ → Prop ≔ λ(n : ℕ) . n ≠ n] [G : ℕ → Prop ≔ λ(n : ℕ) . n = 0] [a : ℕ ≔ pack(F ∷ G ∷ [])] (∀(H : ℕ → Prop) . numberExtension(F, H) ⟶ readBits(a, H)) ∧ readBits(a, G) ∧ ¬numberExtension(F, G) ∧ ¬IsNumber(readBits(a))
~~~

**范围**　这里的较宽只指包含，不能拿它作算术上的大于零。

## 给每只盘子放一把刀

[§§70–71，81–84 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_82>)

> rechts neben jeden Teller

侍者可以不先数数就把刀盘配好。先问两边是否都有相应者，再问同一枝刀是否可能同时配给两个盘子。

### 1883

反例　[`coverageAlone`](../../PhilosophyLean/FregeRussellBooks.lean#L4083)

能让两边各项都在对方有相应者，而两边仍不等数。

~~~text
∃(F, G : 𝔹 → Prop) . (∃(R : 𝔹 → 𝔹 → Prop) . covers(F, G, R)) ∧ ¬Equinumerous(F, G)
~~~

**范围**　令两个位置都与同一位置相联，只检验覆盖。餐桌摆放所要求的右邻关系没有照搬。

### 1884

概念与条件　[`noCounterinstance`](../../PhilosophyLean/FregeRussellBooks.lean#L4031)

双向覆盖等价于任一侧都找不到这样一项，它属于本侧却对彼侧各项一概没有相应关系。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (R : A → A → Prop) . covers(F, G, R) ↔ (∀(x : A) . ¬(F(x) ∧ (∀(y : A) . G(y) ⟶ ¬R(x, y)))) ∧ (∀(y : A) . ¬(G(y) ∧ (∀(x : A) . F(x) ⟶ ¬R(x, y))))
~~~

**范围**　两向都保持 R 的左右次序。由无反例恢复正面的见证用经典推理。

## 关系的论域与双向唯一性

[§72，84–85 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_84>)

> beiderseits eindeutige

书中把分属两个概念的对象配对，随后对关系本身写出两条唯一条件。将关系限制到参与配对的对象上，可以逐一核对在原域和在两边的指定范围内量化的要求。

### 1885

推论　[`unrestricted`](../../PhilosophyLean/FregeRussellBooks.lean#L4052)

两概念等数恰好当原域上存在一条关系，既双向覆盖这两概念，又在整个域上双向唯一。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Equinumerous(F, G) ↔ (∃(R : A → A → Prop) . covers(F, G, R) ∧ uniqueBoth(R))
~~~

**范围**　存在的关系可以重选，延拓时删去域外分支。不能断言任给的关系在两种量化方式下总同样唯一。

## 一一配对的复合与数外延相等

[§73，85–86 页与注 90](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_85>)

> Dies klingt freilich wie eine Tautologie

同 F 等数与所得数相等分由关系和外延规定。若 H 能配到 F，又有从 F 到 G 的配对，书中画出的两道关系就给出 H 属于 G 的数外延的根据。

### 1886

推论　[`middle`](../../PhilosophyLean/FregeRussellBooks.lean#L4094)

两关系各自双向唯一，依次覆盖 H 与 F、F 与 G。通过一个中项把两者接起来，所得关系覆盖 H 与 G 且仍双向唯一。

~~~text
∀(A : 𝒰[u]) (H, F, G : A → Prop) (ψ, φ : A → A → Prop) . covers(H, F, ψ) ⟶ covers(F, G, φ) ⟶ uniqueBoth(ψ) ⟶ uniqueBoth(φ) ⟶ ([T : A → A → Prop ≔ λ(c, b : A) . ∃(a : A) . ψ(c, a) ∧ φ(a, b)] covers(H, G, T) ∧ uniqueBoth(T))
~~~

**范围**　合成式中没有写中项须属 F，前提足以挑出属 F 的中项来证覆盖。

### 1887

推论　[`fregeCriterion`](../../PhilosophyLean/FregeRussellBooks.lean#L4115)

F 与 G 的数外延相等，当且仅当有一个在原域双向唯一的关系把二者的实例双向配全。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . numberExtension(F) = numberExtension(G) ↔ (∃(R : A → A → Prop) . covers(F, G, R) ∧ uniqueBoth(R))
~~~

**范围**　外延相等和关系存在各有定义。正反两向都需说明。

### 1888

推论　[`members`](../../PhilosophyLean/FregeRussellBooks.lean#L9594)

对每个 H，H 同属或同不属两数外延，恰当两概念等数。

~~~text
∀(A : 𝒰) (F, G : A → Prop) . (∀(H : A → Prop) . numberExtension(F, H) ↔ numberExtension(G, H)) ↔ Equinumerous(F, G)
~~~

**范围**　逐个检查成员资格，不必从逐点同真再取谓词相等，也不取原域代码。

## 没有对象适合的概念

[§74，86–88 页及注 91](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_87>)

> sich selbst ungleich

「与自身不相等」对每物都有判定，虽然无一物适合。定义它的数为零，同靠一个这样的概念指出某个对象是两件事。

### 1889

推论　[`zeroIff`](../../PhilosophyLean/FregeRussellBooks.lean#L237)

一个概念的数是零，恰当任取对象都不落在概念下。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . count(C, F) = zero(C) ↔ (∀(a : A) . ¬F(a))
~~~

**范围**　零取自与自身不等者的数。空概念有数，不需要先找出一个落在它下面的对象。

### 1890

例证　[`noGreatestProper`](../../PhilosophyLean/FregeRussellBooks.lean#L4125)

没有最大的正真分数，具有这个性质的自然数对之数为零。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ × ℕ, B)) . ¬(∃(p : ℕ × ℕ) . greatestProper(p)) ∧ count(C, greatestProper) = zero(C)
~~~

**范围**　以未必既约的正分子分母试验，分子分母各增一可得更大的真分数。原注还要求区别有确定条件与定冠词能指物。

**相关校读证明**　[Frege.allBelowOne](../companion/Frege.md#s15)

## 两个空概念之间的配对

[§75，88–89 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_89>)

> jede Beziehung

一边没有实例时，要求双向覆盖就排除了另一边有实例。两边皆空时覆盖自动成立，还须单列唯一条件。

### 1891

推论　[`emptyWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L4137)

若 F 空，给定任意 R，它覆盖 F 与 G 恰当 G 也空。相等关系本有双向唯一性，因此 F 与 G 等数也恰当 G 空。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . (∀(x : A) . ¬F(x)) ⟶ (∀(G : A → Prop) . (∀(R : A → A → Prop) . covers(F, G, R) ↔ (∀(y : A) . ¬G(y))) ∧ uniqueBoth(Eq[α:=A]) ∧ (Equinumerous(F, G) ↔ (∀(y : A) . ¬G(y))))
~~~

**范围**　随便哪条关系都可用来证空对空的覆盖。要补全等数证明，仍选双向唯一的关系。

## 先把零放回所数之中

[§§76–78，89–91 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_90>)

> gleich 0 aber nicht gleich 0

以有一项的概念与删去它以后的概念规定紧邻。要给零找后项，取等于零者，再把零删掉。这里已经让零本身作为可计的对象出现。

### 1892

推论　[`afterZero`](../../PhilosophyLean/FregeRussellBooks.lean#L392)

同域计数中，任何直接接在零后的项都等于一。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (a : A) . Next(C, zero(C), a) ⟶ a = one(C)
~~~

**范围**　用已构造的以零作唯一实例的概念，再用直接后继至多一个。

### 1893

例证　[`oneCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1403)

在先前的自然数编码中，对象一的代码是二。

~~~text
one(sameDomain) = 2
~~~

**范围**　有限数向后错一位给无穷类腾位。这个等号只报告编码结果。

### 1894

推论　[`oneIff`](../../PhilosophyLean/FregeRussellBooks.lean#L281)

概念的数等于指定单件的数，恰当有一项符合它且任意两个符合者都相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (F : A → Prop) . count(C, F) = count(C, λ(x : A) . x = a) ↔ (∃(x : A) . F(x)) ∧ (∀(x, y : A) . F(x) ⟶ F(y) ⟶ x = y)
~~~

**范围**　合并 §78 第 2、3、4 项。单件代表可以任选，值域也可另设。

## 直接先后两端的唯一

[§78 第 5 项，91 页，第 6 项续于 92 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_91>)

> Hiermit ist noch nicht gesagt

从两个方向说明紧邻关系的唯一性后，弗雷格特意提醒，尚须另查相邻项是否存在。

### 1895

推论　[`nextUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L258)

若 n 和 k 都是 m 的直接后项，二者相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m, n, k : B) . Next(C, m, n) ⟶ Next(C, m, k) ⟶ n = k
~~~

**范围**　对已给的两条边比较终点，没有保证每个 m 都有这样的边。

### 1896

推论　[`previousUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L263)

若 m 和 n 都直接通到 k，二者相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m, n, k : B) . Next(C, m, k) ⟶ Next(C, n, k) ⟶ m = n
~~~

**范围**　比较同一终点的两个前项。与从共同前项推出后项相同分别给证。

### 1897

推论　[`preceding`](../../PhilosophyLean/FregeRussellBooks.lean#L253)

若一个概念所得的数不同于零，则有某项紧接在它之前。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . count(C, F) ≠ zero(C) ⟶ (∃(m : B) . Next(C, m, count(C, F)))
~~~

**范围**　从一个实例删去它来得到前项。没有要求所得数有限，也不保证前项与它不同。

### 1898

例证　[`oneObject`](../../PhilosophyLean/FregeRussellBooks.lean#L4153)

若只允许一种对象而用较高层的外延作数，零有后项一，一却没有后项。直接先后仍双向唯一。

~~~text
[C : Counting(𝟙, (𝟙 → Prop) → Prop) ≔ extensionCounting(𝟙)] [k : (𝟙 → Prop) → Prop ≔ count(C, λ(x : 𝟙) . x = ⋆)] Next(C, zero(C), k) ∧ (∀(n : (𝟙 → Prop) → Prop) . ¬Next(C, k, n)) ∧ uniqueBoth(Next(C))
~~~

**范围**　这个模型把所数之物与数值分型。它不能承接把全部这些数值又拿来数的构造。

## 沿系列前进的时间与跟随的判准

[§§79–80，92–93 页，接 §81](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_93>)

> Wanderung unserer Aufmerksamkeit

能否实际把注意力沿中间项移动到终点，取决于时间和认识条件。书中改在一切沿关系传递的性质上给出「在后」的判准。

### 1899

推论　[`reachInduction`](../../PhilosophyLean/FregeRussellBooks.lean#L334)

y 从 x 可达时，凡在 x 成立且沿关系遗传的性质也在 y 成立。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y : B) . Reach(R, x, y) ⟶ (∀(P : B → Prop) . P(x) ⟶ Hereditary(R, P) ⟶ P(y))
~~~

**范围**　Reach 包含原点。严格跟随从原点的直接后项开始，关系若有环还能再回原点。

### 1900

推论　[`pathIff`](../../PhilosophyLean/FregeRussellBooks.lean#L4176)

按全体遗传性质定义的跟随，等价于存在一条从 x 至 y 至少一步的有限路径。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . Follows(R, x, y) ↔ (∃(k : ℕ) . travel(R, x, k + 1, y))
~~~

**范围**　自然数在证明中记录路径步数。回推所需的性质「有这样的路径」必须可拿来检验。

### 1901

例证　[`tooFar`](../../PhilosophyLean/FregeRussellBooks.lean#L4196)

给定任意自然数上限 n，按自然数后继关系，n 加一跟随零。从零出发走任何不超过 n 的步数都到不了 n 加一。

~~~text
∀(limit : ℕ) . [R : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . x + 1 = y] Follows(R, 0, limit + 1) ∧ (∀(k : ℕ) . k ≤ limit ⟶ ¬travel(R, 0, k, limit + 1))
~~~

**范围**　目标随上限改变。每个这样给出的目标各自都有有限路径。

### 1902

推论　[`restricted`](../../PhilosophyLean/FregeRussellBooks.lean#L9600)

演绎系统能给出遗传性质传至后项的条件句，也能合接两段跟随。含原点的可达性另在解释层支持相应归纳。

~~~text
∀(A : 𝒰) (R : A → A → Prop) (P : A → Prop) (x, y, z : A) . D(H(R, P) ⟶ P(x) ⟶ S(R, x, y) ⟶ P(y)) ∧ D(S(R, x, y) ⟶ S(R, y, z) ⟶ S(R, x, z)) ∧ (Hereditary(R, P) ⟶ P(x) ⟶ Reach(R, x, y) ⟶ P(y))
~~~

**范围**　前两项带推导记号 D，第三项是 Lean 中直接证明的蕴涵。

### 1903

推论　[`exhaustion`](../../PhilosophyLean/FregeRussellBooks.lean#L9611)

以函数 f 作一步，从 r 起步的归纳对整个域有效，恰当每个对象都从 r 可达。

~~~text
∀(A : 𝒰) (f : A → A) (r : A) . (∀(P : A → Prop) . P(r) ⟶ (∀(x : A) . P(x) ⟶ P(f(x))) ⟶ (∀(x : A) . P(x))) ↔ (∀(x : A) . Reach(λ(u, v : A) . f(u) = v, r, x))
~~~

**范围**　把所有性质都列入检验。若只在 r 所生成的系列上应用归纳，无需先声称整个域都属于这列。

## 以某物结尾的系列

[§81，第 94 页及注 95](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_94>)

> der mit y endenden

x 属于以 y 结束的系列，允许 y 跟随 x，也允许 y 就是 x。当 y 根本没有作过任何概念的数时，这第二项仍要计入。

### 1904

推论　[`outsider`](../../PhilosophyLean/FregeRussellBooks.lean#L4213)

若 b 从不作任何概念的数，以 b 结尾的数列正只含 b，也没有从 b 直接出发的边。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (b : B) . (∀(F : A → Prop) . count(C, F) ≠ b) ⟶ (λ(x : B) . Reach(Next(C), x, b)) = (λ(x : B) . x = b) ∧ (∀(n : B) . ¬Next(C, b, n))
~~~

**范围**　非严格的定义把末项本人放进来了。每条实际紧邻边的两端都须是数。

## 删去末项与保留前段

[§§82–83，94–96 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_95>)

> mit d endenden

若 a 紧接 d，用以 a 结尾的系列作概念，删掉 a 要恰好得到以 d 结尾的系列。这里若 a 原已在前段中，删掉它就会多删一项。

### 1905

推论　[`noCycle`](../../PhilosophyLean/FregeRussellBooks.lean#L362)

从零可达的数，不能经至少一步的直接后继又回到自身。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (n : B) . Finite(C, n) ⟶ ¬Follows(Next(C), n, n)
~~~

**范围**　有限在这里指从零可达。用零无前项和直接前项的唯一性沿路证明。

### 1906

推论　[`cutSegment`](../../PhilosophyLean/FregeRussellBooks.lean#L374)

a 有限且紧接 d 时，以 a 结尾的系列去掉 a，所余谓词等于以 d 结尾的系列。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (d, a : B) . Finite(C, a) ⟶ Next(C, d, a) ⟶ without(λ(x : B) . Reach(Next(C), x, a), a) = (λ(x : B) . Reach(Next(C), x, d))
~~~

**范围**　前段保留 d 本身。用无环性排除 a 混进前段。

### 1907

推论　[`noLast`](../../PhilosophyLean/FregeRussellBooks.lean#L398)

给定同域计数，每一个有限数 n 都有一个直接后项，就是以 n 结尾的系列的数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (n : A) . Finite(C, n) ⟶ Next(C, n, nextCount(C, n))
~~~

**范围**　归纳时保留有限性，才能在下一步继续删项。把数自己放入所计对象是此处的关键条件。

## 有限数全列的数

[§§83–85，96–97 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_96>)

> eine endliche Anzahl

弗雷格把从零起列的成员叫作有限数。把每个有限数配给朝后一项，少掉的正是零。于是对全列再问「几多」时，出现直接接着自身的情形。

### 1908

推论　[`infiniteCount`](../../PhilosophyLean/FregeRussellBooks.lean#L427)

同域中有限数全体的数紧接它自身，并且它不在有限数列中。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . Next(C, count(C, Finite(C)), count(C, Finite(C))) ∧ ¬Finite(C, count(C, Finite(C)))
~~~

**范围**　删去零仍等数，故有自环。仅由这点便能用前述有限无环性排除它有限。

### 1909

推论　[`fixedEnd`](../../PhilosophyLean/FregeRussellBooks.lean#L4229)

若 k 紧接自身，则以 k 结尾的整个系列只有 k。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (k : B) . Next(C, k, k) ⟶ (λ(x : B) . Reach(Next(C), x, k)) = (λ(x : B) . x = k)
~~~

**范围**　由直接前项唯一沿整条路向前追。不能只看最后一条边就省掉对前段的证明。

### 1910

反例　[`finiteRestriction`](../../PhilosophyLean/FregeRussellBooks.lean#L4240)

以 k 表示有限数全体之数。它紧接自己，以它结尾的系列之数却为一，后者并不紧接 k。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . [k : A ≔ count(C, Finite(C))] Next(C, k, k) ∧ nextCount(C, k) = one(C) ∧ ¬Next(C, k, nextCount(C, k))
~~~

**范围**　直接试出 §§82–83 的末段计数公式省去有限性会怎样。没有否定 k 有后项。

### 1911

例证　[`infinityCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1413)

在规定的自然数实现里，有限数全体的数以零编码，零号紧接零号，零号不属有限数列。

~~~text
count(sameDomain, Finite(sameDomain)) = 0 ∧ Next(sameDomain, 0, 0) ∧ ¬Finite(sameDomain, 0)
~~~

**范围**　对象域里的自然数标号和被解释的数列有别。被解释的零取代码一。

## 同域的代价

[§§82–83，94–96 页，回接 §§68、77](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_94>)

> die Anzahl, welche dem Begriffe

从零得后继，又把所得数放进可数范围。光看允许哪些对象用来表示数，已能推知原域须有多大。

### 1912

推论　[`forcesInfinity`](../../PhilosophyLean/FregeRussellBooks.lean#L1500)

有同域计数就有一条以自然数编号、各项互不相同的对象列。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . Supply(λ(x : A) . ⊥)
~~~

**范围**　Supply 的排除项取空谓词，所以列中不额外禁用任何对象。

### 1913

推论　[`finiteDomainImpossible`](../../PhilosophyLean/FregeRussellBooks.lean#L1505)

任何 k 个对象的有限域都装不下自身全部数外延的互异代码。

~~~text
∀(k : ℕ) . ¬EncodableNumbers(Fin(k))
~~~

**范围**　包括零个对象。有较高类型的数值时，有限域中的计数依然可定义。

## 奇数排在偶数之前的次序

[§86，第 98 页，兼读§85及结束处第 99 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_98>)

> unmittelbar der 0 vorhergehen

把奇数全排在偶数之前，13 与第一偶数间总还有更大的奇数。弗雷格追问这种「在后」和他所定义的跟随有何关系，又在下一页肯定康托尔的研究为更高的势开辟了路。

### 1914

推论　[`lastEdge`](../../PhilosophyLean/FregeRussellBooks.lean#L344)

若 y 在 R 系列中跟随 x，则有一项 z，本身是 x 或跟随 x，并有从 z 到 y 的一步。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y : B) . Follows(R, x, y) ⟶ (∃(z : B) . Reach(R, x, z) ∧ R(z, y))
~~~

**范围**　原式只要求找到一位直接前项。这里还给出这位前项与起点的联系。即使路径绕回，最后一步仍在。

### 1915

校读　[`twoReadings`](../../PhilosophyLean/FregeRussellBooks.lean#L4280)

若把零计入，13 排在零前面，却不能从 13 沿着直接邻接走到零。若从一开始，同样的事发生在 2，零已不在列中。

~~~text
(oddFirst(0, 13, 0) ∧ ¬Follows(adjacent(oddFirst(0)), 13, 0)) ∧ ¬oddFirst(1, 13, 0) ∧ oddFirst(1, 13, 2) ∧ ¬Follows(adjacent(oddFirst(1)), 13, 2)
~~~

**范围**　纸面同时写正整数与例中 0，故分两次读。关于康托尔的良序和罗素后来的移项例，另有按原版逐页的比对。

**相关校读证明**　[Frege.noEnumeration](../companion/Frege.md#s16) · [Frege.labelConvention](../companion/Frege.md#s17) · [Frege.afterTheOdds](../companion/Frege.md#s22) · [Frege.wellOrderedDifference](../companion/Frege.md#s23)

## 算术在自然说明中的应用

[§87，第 99 页，续读 §90，第 102 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_99>)

> wahrscheinlich gemacht zu haben

算术若能由逻辑律导出，处理观测事实时可以作用于关于事实的判断。作者说已使这种意见显得可信，§90 仍担心某一步夹入了别的证明根据。

### 1916

推论　[`analyticApplication`](../../PhilosophyLean/FregeRussellBooks.lean#L4289)

给 p 一棵分析证明。凡承认逻辑起点且在获准的释义、推论中保真的解释都承认 p。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) . Analytic(S, p) ⟶ (∀(v : P → Prop) . (∀(q : P) . logical(S, q) ⟶ v(q)) ⟶ (∀(q, r : P) . licenses(S, q, r) ⟶ v(q) ⟶ v(r)) ⟶ (∀(q, r, s : P) . combines(S, q, r, s) ⟶ v(q) ⟶ v(r) ⟶ v(s)) ⟶ v(p))
~~~

**范围**　这里检查的是一个给定演算的保真条件。哪些判断算作逻辑起点、算术诸命题能否全有这样的证明，均留待论证。

## 沿旧界线截取与另画界线

[§88，99–101 页，尤见 100 页双星号注，电子本注 103](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=123>)

> schon gegebenen Linien

问谓词是否包含在主词概念里，遇到个体、存在句便先有困难。又即使就概念的规定说，除了并排的标志及其交集，定义还可能划出原先没有的边界。注中也提到「或」。

### 1917

推论　[`newBoundary`](../../PhilosophyLean/FregeRussellBooks.lean#L4322) · [C25](../../READINGS.md#c25)

若每个现有标志都同样判定零与一，有限地用「并且、或者」组合它们，仍不能恰好判出有直接前项者。

~~~text
∀(A, I : 𝒰[u]) (C : Counting(A, A)) (test : I → A → Prop) . (∀(i : I) . test(i, zero(C)) ↔ test(i, one(C))) ⟶ ¬(∃(m : Marks(I)) . ∀(x : A) . satisfies(test, x, m) ↔ (∃(d : A) . Next(C, d, x)))
~~~

**范围**　一紧接零，零没有前项。用这对对象演示平面比喻。若准引入新的关系或标志，起初的限制须另查。

### 1918

例证　[`composite`](../../PhilosophyLean/FregeRussellBooks.lean#L11918) · [C27](../../READINGS.md#c27)

在 x，f 把对输出邻域的要求落实到输入邻域。若 g 在 f(x) 也如此，复合 g∘f 在 x 仍如此。

~~~text
∀(X, Y, Z : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (W : Z → (Z → Prop) → Prop) (f : X → Y) (g : Y → Z) (x : X) . atPoint(U, V, f, x) ⟶ atPoint(V, W, g, f(x)) ⟶ atPoint(U, W, λ(a : X) . g(f(a)), x)
~~~

**范围**　弗雷格只举函数连续性之例。这里用现代邻域读法，先随终点所给邻域选中间邻域，再取起点邻域，连邻域系公理也无须假定。

## 几项定义可以合用

[§88，第 101 页，回接 §3](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_101>)

> aus allen zusammen

有的结论要把几个定义放在一起才能取得。仅把所得与某一个定义单独比较，看不出这层联系。借同指的两个名称，可以把这种差异做得很小。

### 1919

例证　[`jointDefinition`](../../PhilosophyLean/FregeRussellBooks.lean#L9449)

把 x、z 都规定为同 y 相同。演算可推出 x 与 z 同一，单项和成对的规定又各有唯一满足者。

~~~text
∀(A : 𝒰) (x, y, z : A) . D(x = y ⟶ z = y ⟶ x = z) ∧ (∃(t : A) . t = y ∧ (∀(u : A) . u = y ⟶ u = t)) ∧ (∃(t, u : A) . (t = y ∧ u = y) ∧ (∀(p, q : A) . p = y ⟶ q = y ⟶ p = t ∧ q = u))
~~~

**范围**　以同一条件给出代入和存在唯一性的小例。三者在这里已经是同一类型的项。

### 1920

反例　[`neitherAlone`](../../PhilosophyLean/FregeRussellBooks.lean#L9457)

两值域里，独留 x 同 y 或独留 z 同 y，分别可以让 x、z 异指。合起来就不能。

~~~text
(∃(x, y, z : 𝔹) . x = y ∧ x ≠ z) ∧ (∃(x, y, z : 𝔹) . z = y ∧ x ≠ z) ∧ (∀(x, y, z : 𝔹) . x = y ⟶ z = y ⟶ x = z)
~~~

**范围**　同一个例子没有同时满足两条单项反例要求，反例各自选取。最后的必然关系对域内每个三元组都成立。

### 1921

例证　[`moreRecognized`](../../PhilosophyLean/FregeRussellBooks.lean#L9503)

从相邻名称的同一出发，每轮可把两条已认出的同一接起来。任给轮数 k，都有一个编号 j，零号与 j 号的同一在第 k 轮尚未认出，第 k 加一轮已经认出。对每种解释，从原条件推出这条同一的条件句在演算 D 中可证。把这条同一加入原条件也不改变满足者。

~~~text
∀(A : 𝒰) (k : ℕ) . ∃(j : ℕ) . ¬seen(k, 0, j) ∧ seen(k + 1, 0, j) ∧ (∀(d : ℕ → A) . D(given(d) ⟶ d(0) = d(j)) ∧ (given(d) ↔ given(d) ∧ d(0) = d(j)))
~~~

**范围**　区分树高所能达到的范围和所有满足原条件的解释。这里的轮次不量心理发现所费的时间。

## 算术证明中未说明的根据

[§§89–91，101–104 页，103 页双星号注，电子本注 106](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=126>)

> eindeutig ist

§89 赞同几何真理有先天综合性，又保留康德可能另用「对象」一词的解释。§§90–91 要在算术证法中排除未标出的直观根据，举 1879 年末式为已完成的一例。证成一例与证完全部算术相距甚远。

### 1922

推论　[`removeFirst`](../../PhilosophyLean/FregeRussellBooks.lean#L1711)

若一步的结果至多一个，且 x 直接到 y，z 又跟随 x，则 z 等于 y 或跟随 y。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(a, b, c : A) . R(a, b) ⟶ R(a, c) ⟶ b = c) ⟶ (∀(x, y, z : A) . R(x, y) ⟶ Follows(R, x, z) ⟶ Reach(R, y, z))
~~~

**范围**　首步已指定，删掉这一步还可能一程也不剩。保留同一的支路正为此事。

### 1923

推论　[`formula133`](../../PhilosophyLean/FregeRussellBooks.lean#L1718)

关系单值时，m 和 y 若都跟随 x，则 m 跟随 y，或二者相同，或 y 跟随 m。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(a, b, c : A) . R(a, b) ⟶ R(a, c) ⟶ b = c) ⟶ (∀(x, m, y : A) . Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y))
~~~

**范围**　直接用关系和可传递的性质重建第 103 页的句子。各支兼容。原书逐号推演另见 n133。

### 1924

反例　[`branching`](../../PhilosophyLean/FregeRussellBooks.lean#L2275)

可在自然数上给出一种关系，使一和二都跟随零，却既不相等，也不互相跟随。

~~~text
∃(R : ℕ → ℕ → Prop) . Follows(R, 0, 1) ∧ Follows(R, 0, 2) ∧ ¬(Follows(R, 2, 1) ∨ 2 = 1 ∨ Follows(R, 1, 2))
~~~

**范围**　证明取从零各走一步就到一和二的两个分枝，继而停住。结论只写跟随。删去单值性以后，仍有些允许分枝的关系满足可比的结论。

## 从起点传递的性质与第 83 式

[《概念文字》§27，第 65 页，83 式，续至 109、124](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=76>)

为看懂 1884 年 §91 的提要，先看一条简证。这里把性质同时满足的几个条件换序，直接用日常的相等和逻辑。line 是简证的编号，原书在 83 中保留的析取写作「若非 h 则 g」。

### 1925

推论　[`line83`](../../PhilosophyLean/FregeRussellBooks.lean#L5408)

若「非 h 则 g」沿 R 遗传，且 y 跟随 x、x 有 h，那么 y 若无 h 就有 g。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (h, g : A → Prop) . Hereditary(R, λ(t : A) . EitherOf(h(t), g(t))) ⟶ Follows(R, x, y) ⟶ h(x) ⟶ EitherOf(h(y), g(y))
~~~

**范围**　只须合成的性质遗传。起点由 h 满足这个条件句。原式把 h(x) 放在跟随之前。

### 1926

推论　[`line109`](../../PhilosophyLean/FregeRussellBooks.lean#L5443)

从 m 起算，凡是「若不跟随 m 则等于 m」的项，将这种性质传给它的每个直接结果。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (m : A) . Hereditary(R, Weak(R, m))
~~~

**范围**　原式见第 74 页。简证的相等把 m 放在左边，原式把被查的项放在左边。

### 1927

推论　[`line124`](../../PhilosophyLean/FregeRussellBooks.lean#L5472)

从 x 直接到 z，R 单值，m 又跟随 x，则 m 在始于 z 的系列中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ Follows(R, x, m) ⟶ Weak(R, z, m)
~~~

**范围**　原式第 80 页用 y、x 标记这里的 x、z。能说的包括 m 正是 z，不保证还有更多步。

## 同一起点之后两项的可比性

[《概念文字》§31，83–87 页，129–133 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=94>)

> Wenn das Verfahren f eindeutig ist

从 m 起的系列和在 m 之前的项合在一起构成一种性质。先给单值条件，再看该性质在直接一步下会怎样，最后才能用于从同一个 x 以后取的两项。

### 1928

推论　[`line129`](../../PhilosophyLean/FregeRussellBooks.lean#L5495)

若 x 可与 m 比较，x 直接到 z 且关系单值，则 z 可与 m 比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ Comparable(R, m, x) ⟶ Comparable(R, m, z)
~~~

**范围**　可比较写成若 m 不跟随这一项，则这一项在始于 m 的系列中。含相等，不要求反对称。

### 1929

推论　[`line133`](../../PhilosophyLean/FregeRussellBooks.lean#L5512)

若关系单值，y 与 m 都跟随 x，则 y 可同 m 比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . Unique(R) ⟶ Follows(R, x, y) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, y)
~~~

**范围**　简证先给 y 的跟随。正式 133 先给 m 的跟随。二者用到同一个固定参照 m。

### 1930

推论　[`reading1884`](../../PhilosophyLean/FregeRussellBooks.lean#L5516)

若关系 R 单值，且 m、y 都沿 R 跟随同一项 x，则在以下三项中至少有一项成立。m 跟随 y，y 与 m 同一，或 y 跟随 m。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . Unique(R) ⟶ Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**范围**　从「不满足一支则另一支」到明列的析取，这里用经典分情况法。下文另走逐式证明。

## 书中接受的一步和解释者能做的一步

[《概念文字》§§6、11、13–14，第 7–10、19–22、25–26 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=37>)

> Kern bilden, ist neun

第 26 页列九个起点，分离按第 6 节，德文字母管辖的局部概括按第 11 节。要查某式从何而来，还须读它实际调用了哪些规则。此组 D 表示按命题类型记录的推演。

### 1931

推论　[`sound`](../../PhilosophyLean/FregeRussellBooks.lean#L6599)

任给 p 的 D 推演，按所用的逻辑解释可证 p。

~~~text
∀(p : Prop) . D(p) ⟶ p
~~~

**范围**　31 的双重否定消去用经典逻辑。外部借命题外延性时反向也通，故另用 Replay 中保留构式的 133 行核查实际步骤。

**相关校读证明**　[Frege.extensionalShortcut](../companion/Frege.md#s24)

### 1932

推论　[`n5`](../../PhilosophyLean/FregeRussellBooks.lean#L6624) · [初版式 5](../Replay-lines.md#n5)

演算 D 可证「若 a 足以推出 b，c 足以推出 a，则 c 足以推出 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
~~~

**范围**　图式见第 32 页。Lean 字母 a、b、c 对应原页 b、a、c。第 33 页借电流和磁性说明一个应用。

### 1933

推论　[`n20`](../../PhilosophyLean/FregeRussellBooks.lean#L6639) · [初版式 20](../Replay-lines.md#n20)

演算 D 可证「若由 a、b、c 可得 d，由 d 可得 e，则按原次序给出 a、b、c 可得 e」。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ (d ⟶ e) ⟶ a ⟶ b ⟶ c ⟶ e)
~~~

**范围**　原页 40 的结论字母写 a。第 121、125 式借这一步替换单值条件下长句的末项。

### 1934

推论　[`n51`](../../PhilosophyLean/FregeRussellBooks.lean#L6673) · [初版式 51](../Replay-lines.md#n51)

演算 D 可证「若由 a、b 可得 c，且由 d 可得 c，那么给出 a 后，若非 b 足以得 d，就有 c」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (d ⟶ c) ⟶ a ⟶ (¬b ⟶ d) ⟶ c)
~~~

**范围**　原页 50。把两支所需根据排在外面，第 128 式可直接代入系列的比较。

## 取一个对象和取一种性质

[《概念文字》§§22、24–28、31，第 54、65、71、77 页，单值条件见式 115–116](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=65>)

第 68 式先把一个已断定的内容换回与它相同的全称式，再取实例。由此展开遗传、跟随、单值时，对象与性质各有代入位置。

### 1935

推论　[`n68`](../../PhilosophyLean/FregeRussellBooks.lean#L6701) · [初版式 68](../Replay-lines.md#n68)

演算 D 可证「若『所有 t 都有 P』与 b 内容同一，且给出 b，就有 P(x)」。

~~~text
∀(b : Prop) (A : 𝒰) (P : A → Prop) (x : A) . D((∀(t : A) . P(t)) = b ⟶ b ⟶ P(x))
~~~

**范围**　记录中全称式与 b 之间用命题相等。新重演把内容同一单独保留为构式，再查原来哪边被换掉。

### 1936

推论　[`n83`](../../PhilosophyLean/FregeRussellBooks.lean#L6732) · [初版式 83](../Replay-lines.md#n83)

演算 D 可证「若『非 P 则 Q』这个整体沿 R 遗传，且有 P(x)、y 跟随 x、非 P(y)，则有 Q(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P, Q : A → Prop) (R : A → A → Prop) . D(H(R, λ(t : A) . ¬P(t) ⟶ Q(t)) ⟶ P(x) ⟶ S(R, x, y) ⟶ ¬P(y) ⟶ Q(y))
~~~

**范围**　65 页取 h 和 g。第 133 式里前者要看 t 是否在 m 前面，后者看 t 是否属于始于 m 的系列。

### 1937

推论　[`n96`](../../PhilosophyLean/FregeRussellBooks.lean#L6755) · [初版式 96](../Replay-lines.md#n96)

演算 D 可证「若 y 跟随 x，z 又是 y 的一个直接结果，则 z 跟随 x」。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(S(R, x, y) ⟶ R(y, z) ⟶ S(R, x, z))
~~~

**范围**　从直接一步推广到任意跟随还要 97 和 98。此处不需要单值。

## 含首项的系列

[《概念文字》§§29–31，第 71–83 页，99–129 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=85>)

> vererbt sich in der f-Reihe

属于始于 x 的系列，包括首项本身。把这整种性质代入早先的继承规律，才能在后面再次以 x 的后项开头计算。

### 1938

推论　[`n109`](../../PhilosophyLean/FregeRussellBooks.lean#L6775) · [初版式 109](../Replay-lines.md#n109)

演算 D 可证「『属于始于 x 的系列』这一性质沿 R 遗传」。

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(H(R, W(R, x)))
~~~

**范围**　把 108 换字后概括两个位置，第 74 页据 75 收入 H。W 仍按「若未跟随则相同」写。

### 1939

推论　[`n124`](../../PhilosophyLean/FregeRussellBooks.lean#L6804) · [初版式 124](../Replay-lines.md#n124)

演算 D 可证「若 R 单值，且从 y 经 R 一步到 x，m 又跟随 y，则 m 属于始于 x 的系列」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

**范围**　123 为所有直接结果作好准备，110 补足从一层传至跟随者的步骤。这里 x 是第一步的输出。

### 1940

推论　[`n129`](../../PhilosophyLean/FregeRussellBooks.lean#L6811) · [初版式 129](../Replay-lines.md#n129)

在指定的演算 D 中可推出这条条件句。若 R 单值，y 与 m 可比较，且从 y 经 R 一步到 x，那么 x 与 m 可比较。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**范围**　C 的第一参数固定为 m。把这条结论的两个位置先后概括，才得到 131 要用的遗传性。

## 从末式回到自然语言

[《算术基础》103 页双星号注及 104 页，回查 1879 年第 86–87 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=126>)

> oder fällt mit ihm zusammen

第 133 式的德文释语说属于始于 m 的系列，或在 m 前。五年后重述，把相同与跟随分开说。这里把两次写法的差别留在两个相接的声明里。

### 1941

推论　[`n133`](../../PhilosophyLean/FregeRussellBooks.lean#L6817) · [初版式 133](../Replay-lines.md#n133)

演算 D 可证「若 R 单值，m 跟随 x，y 也跟随 x，则只要 m 不跟随 y，y 就属于始于 m 的系列」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y))
~~~

**范围**　原来在末尾留下的 C 是个条件句。y、m 的次序在两处 S 不同。两点环会使方向相反的跟随同时成立。

**相关校读证明**　[Frege.twoWays](../companion/Frege.md#s29)

### 1942

推论　[`backTo1884`](../../PhilosophyLean/FregeRussellBooks.lean#L6835)

由原号的证明读出，单值且 m、y 均跟随 x 时，y 在 m 之前，或 y 等于 m，或 y 在 m 之后。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . Unique(R) ⟶ Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**范围**　所用条件经 singleOrder、strictOrder 接回旧类型。要打开 C 和 W，仍须析取的解释。

### 1943

推论　[`exclusiveOnFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L6846)

对计数所得的直接后继，y、m 若都跟随 x，且 y 是有限数，则两方向及同一三支有且只有一支。

~~~text
∀(A : 𝒰) (x, y, m : A) (K : Counting(A, A)) . Follows(Next(K), x, y) ⟶ Follows(Next(K), x, m) ⟶ Finite(K, y) ⟶ Follows(Next(K), y, m) ∧ y ≠ m ∧ ¬Follows(Next(K), m, y) ∨ y = m ∧ ¬Follows(Next(K), y, m) ∧ ¬Follows(Next(K), m, y) ∨ Follows(Next(K), m, y) ∧ y ≠ m ∧ ¬Follows(Next(K), y, m)
~~~

**范围**　有限性只给 y，已足以排除经 y 的环。此处「有限」指从所定义的零可达，不要求预先给域的大小。

### 1944

例证　[`simultaneous`](../../PhilosophyLean/FregeRussellBooks.lean#L5521)

对同域计数，以 k 记有限数全体之数。它跟随自身，当然也等于自身，因此比较的三支可以同真。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . [k : A ≔ count(C, Finite(C))] Follows(Next(C), k, k) ∧ k = k ∧ Follows(Next(C), k, k)
~~~

**范围**　同一个自环在两种方向各用一次。与前条相容，因为 k 不在有限列中。

## 若只准代入一部分性质

[《概念文字》60–62、75、86 页，76、110、133 的代入位置](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=72>)

> was auch F sein mag

书中在跟随的定义里让 F 任取。现在有意限制允许的性质族 D，分别看以某项起头的性质和比较性质在证明里各承担什么工作。

### 1945

推论　[`restricted133`](../../PhilosophyLean/FregeRussellBooks.lean#L5551)

若关系单值，D 接受每个含首项的系列和相对于 m 的比较性质，则同一起点以后两项 m、y 仍可比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) (D : (A → Prop) → Prop) . Unique(R) ⟶ (∀(z : A) . D(Start(D, R, z))) ⟶ D(Compare(D, R, m)) ⟶ After(D, R, x, m) ⟶ After(D, R, x, y) ⟶ Compare(D, R, m, y)
~~~

**范围**　跟随、含首项及比较都按受限量化重写。这里列出足够的许可，未断定对每个关系都非它们不可。

### 1946

反例　[`missingComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L5583)

三点中只让茎点自环，关系单值。含茎点的性质须含全体才获许可。每个含首项的系列都获准。两个孤点都跟随茎点，彼此却不可比。「可与左孤点比较」这一性质本身也未获许可。

~~~text
Unique(loopOnly) ∧ (∀(z : Point) . tests(Start(tests, loopOnly, z))) ∧ After(tests, loopOnly, stem, left) ∧ After(tests, loopOnly, stem, right) ∧ ¬Compare(tests, loopOnly, left, right) ∧ ¬tests(Compare(tests, loopOnly, left))
~~~

**范围**　茎点可与左孤点比较，右孤点却不能。许可范围恰好漏掉了作比较所需的一项性质。

## 省去中间行和省去条件

[§91，第 104 页单星号注，回指 1879 年序言第 VII 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=127>)

> unsere Kenntnisse erweitern

作者容许日后增加推理方式来缩短证明。这里试把同一传递或第 133 式三次分离写成一次，查看删去中间行与删去条件各有什么后果。

### 1947

推论　[`expand`](../../PhilosophyLean/FregeRussellBooks.lean#L9554)

由旧推演、分离和两项省写逐层组成的任意短证，都可展开为同结论的 D 推演。

~~~text
∀(p : Prop) . Brief(p) ⟶ D(p)
~~~

**范围**　对短证的构造归纳，未依赖单看结论作外延改写的捷径。另有保留实际步骤的 Short 展开和计数。

### 1948

推论　[`shorter`](../../PhilosophyLean/FregeRussellBooks.lean#L9561)

对任意判断 p，有此短证等价于有旧 D 推演。

~~~text
∀(p : Prop) . Brief(p) ↔ D(p)
~~~

**范围**　每个旧推演可直接纳入。这个等价只说可证范围相同，点名 shorter 不会自动给出长度比较。

### 1949

反例　[`missingCondition`](../../PhilosophyLean/FregeRussellBooks.lean#L9565)

若零分枝至一和二，两者均跟随零且不能比较。省写演算里也无法从这两项跟随直接推出可比较。

~~~text
S(fork, 0, 1) ∧ S(fork, 0, 2) ∧ ¬C(fork, 1, 2) ∧ ¬Brief(S(fork, 0, 1) ⟶ S(fork, 0, 2) ⟶ C(fork, 1, 2))
~~~

**范围**　证明用到展开保真和具体反例。这里漏掉的是单值性，若只省去已经论证的中间行就不会出错。

## 辅助线在结论中消失了

[§§94、97、102，第 106、108、112 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=129>)

> auf den sich der Beweis stützt

大边上截下一段等于小边的线段，再把得到的点和对面的顶点相连。欧几里得第一卷第十八题的结论不再提这条线，证明里却得有这条线可画。第 106 页前句说 AB，后句印 B，此处依前句。

### 1950

推论　[`auxiliary`](../../PhilosophyLean/FregeRussellBooks.lean#L4339)

任一命题，只要从任一合格辅助项都能得出它便可直接肯定它。这个普遍的消去许可与至少有一个合格项等价。

~~~text
∀(A : 𝒰[u]) (suitable : A → Prop) . (∀(Q : Prop) . (∀(x : A) . suitable(x) ⟶ Q) ⟶ Q) ↔ (∃(x : A) . suitable(x))
~~~

**范围**　回程取「至少有一个合格项」本身作结论。单个结论即使碰巧能另证，也未必可以一般地略去存在条件。

## 写下差号之后

[§§95–96，第 107 页，注 111](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=130>)

> Tinte oder Druckerschwärze

弗雷格问画在纸上的 2−3 凭什么加三成为二。又试让同一个记号满足看似说得清的两个要求。汉克尔 1867 年本第 5 页在引文后继续谈运算和相反方向的关系，详见引文核对。

### 1951

例证　[`subtractionExample`](../../PhilosophyLean/FregeRussellBooks.lean#L435)

自然数中无数加三得二，整数中有。

~~~text
¬(∃(x : ℕ) . x + 3 = 2) ∧ (∃(x : ℤ) . x + 3 = 2)
~~~

**范围**　汉克尔所列从一开始。这里连零也放进来仍无解，整数端用的是已有的整数模型。

### 1952

推论　[`conflictingSigns`](../../PhilosophyLean/FregeRussellBooks.lean#L442)

不存在既加一得二又加二得一的整数。

~~~text
¬(∃(x : ℤ) . x + 1 = 2 ∧ x + 2 = 1)
~~~

**范围**　原文特意预留了扩充数系的反问。仅查整数暂未答复这一层。

### 1953

推论　[`conflictingExtension`](../../PhilosophyLean/FregeRussellBooks.lean#L4345)

在任意论域中，若一加一为二、二加一不同于一且加法结合，就没有同一项能在加一时得二、加二时得一。

~~~text
∀(A : 𝒰[u]) (add : A → A → A) (u, d : A) . add(u, u) = d ⟶ add(d, u) ≠ u ⟶ (∀(x, y, z : A) . add(add(x, y), z) = add(x, add(y, z))) ⟶ ¬(∃(x : A) . add(x, u) = d ∧ add(x, d) = u)
~~~

**范围**　把第二个二拆成一加一。所用的旧算式只有两条，没有假设减法处处可做。

## 差相同的判准

[§104 回读 §§95–96，第 107、114 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> in eine Gleichung verwandelt werden kann

以两对自然数为名字，比较时移项，试将旧数上已有的可判断内容改写成差与差相等。这份具体构造由项目补入。

### 1954

推论　[`differenceExtent`](../../PhilosophyLean/FregeRussellBooks.lean#L7235)

若 a＋d＝c＋b 就说 (a,b) 与 (c,d) 同差，则同差恰好等于两对各自的同差类相同。

~~~text
presents(sameDiff, extent(sameDiff))
~~~

**范围**　外延是对数对的谓词。这里已经可用整数取值来核实判准，并未从纯逻辑产生整数。

### 1955

推论　[`differences`](../../PhilosophyLean/FregeRussellBooks.lean#L7228)

同差恰好给出相同的整数值。逐坐标相加保和。值等于自然数 n 恰当首项等于 n 加末项，且它是加末项得首项的唯一整数。

~~~text
∀(p, q : Pair) . (sameDiff(p, q) ↔ diff(p) = diff(q)) ∧ diff(addDiff(p, q)) = diff(p) + diff(q) ∧ (∀(n : ℕ) . diff(p) = cast(n) ↔ π₁(p) = n + π₂(p)) ∧ (∀(x : ℤ) . x + cast(π₂(p)) = cast(π₁(p)) ↔ x = diff(p))
~~~

**范围**　最后两项用的是自然数到整数的嵌入，量化范围不同。相加没有选定某个标准写法。

### 1956

例证　[`negativeSolution`](../../PhilosophyLean/FregeRussellBooks.lean#L7237)

(2,3) 和 (0,1) 代表同一个差类。其整数值异于每个自然数的像，并且是加三得二的唯一整数。

~~~text
extent(sameDiff, ⟨2, 3⟩) = extent(sameDiff, ⟨0, 1⟩) ∧ (∀(n : ℕ) . diff(⟨2, 3⟩) ≠ cast(n)) ∧ (∀(x : ℤ) . x + 3 = 2 ↔ x = diff(⟨2, 3⟩))
~~~

**范围**　类的相等与用整数检验解分两次进行，不直接把谓词类型和整数类型当成相同。

### 1957

反例　[`paritySolution`](../../PhilosophyLean/FregeRussellBooks.lean#L4354)

布尔异或满足结合律。真与真相加得假，取真就能既加真得假、又加假得真。

~~~text
(∀(x, y, z : 𝔹) . ((x ⊻ y) ⊻ z) = (x ⊻ (y ⊻ z))) ∧ (true ⊻ true) = false ∧ (∃(x : 𝔹) . (x ⊻ true) = false ∧ (x ⊻ false) = true)
~~~

**范围**　若用真代表一，假代表二，就改掉了「二加一不等于一」。原文谈另造数系时仍要问哪些旧判断保留。

## 定冠词与求根

[§97，第 108 页及 §103](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=131>)

> den bestimmten Artikel

可用「负一的平方根」这一概念，未必就已有理由将某个确定的对象称为那一个平方根。高斯 1831 年的说明也特意避用定冠词。

### 1958

例证　[`twoRoots`](../../PhilosophyLean/FregeRussellBooks.lean#L453)

按所列乘法，整数坐标对中有平方为 (−1,0) 的点，却非任意两个这种点都相同。

~~~text
(∃(x : ℤ × ℤ) . rootMinusOne(x)) ∧ ¬(∀(x, y : ℤ × ℤ) . rootMinusOne(x) ⟶ rootMinusOne(y) ⟶ x = y)
~~~

**范围**　两个例子是 (0,1) 和 (0,−1)。本式没有数清所有根，也不禁止指定一个取向后再引入 i。

**相关校读证明**　[Frege.Kossak.noChoice](../companion/Frege.md#s40)

## 汉克尔的加法规定

[§§98–99，第 109–110 页，汉克尔 §§4、6](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=133>)

> ob 2 + 3 5 oder 6 wäre

一般运算的定理可以在各次运用时省去重证。若要靠列出的性质来指定运算，得查是否还有另一种同样满足。汉克尔自己的第 29 页还容许暂不加交换律。

### 1959

例证　[`fiveOrSix`](../../PhilosophyLean/FregeRussellBooks.lean#L4377)

整数上有两种满足结合、交换并能对每个右项和结果唯一逆解的运算。二与三在一种下给五，在另一种下给六。

~~~text
∃(f, g : ℤ → ℤ → ℤ) . additionTest(f) ∧ additionTest(g) ∧ f(2, 3) = 5 ∧ g(2, 3) = 6
~~~

**范围**　后者取普通和再加一。直接用整数乘法碰到零就不能通过这里的检验。另补了零也相同的例子与汉克尔单位元的证明。

**相关校读证明**　[Frege.Hankel.twoTables](../companion/Frege.md#s31) · [Frege.Hankel.secondLaw](../companion/Frege.md#s32) · [Frege.Hankel.modulus](../companion/Frege.md#s33) · [Frege.Hankel.empty](../companion/Frege.md#s34) · [Frege.Hankel.lopsided](../companion/Frege.md#s35) · [Frege.Hankel.sharedZero](../companion/Frege.md#s38)

## 月亮、一秒与实部

[§§100–101，第 110–111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Gleichheit der reellen Theile

先试令月亮的平方等于负一，再试一秒。这里还要解释二加三秒。即使已经说清加法和乘法，求余弦时还有从复数相等取出实部相等这一步。按第 111 页把第二项写为 ad＋bc。

### 1960

推论　[`realPartTest`](../../PhilosophyLean/FregeRussellBooks.lean#L4383)

若整坐标对的编码保乘，那么同码必同实部，恰好等价于同码必同一对。

~~~text
∀(A : 𝒰[u]) (encode : ℤ × ℤ → A) (mul : A → A → A) . (∀(x, y : ℤ × ℤ) . encode(complexTimes(x, y)) = mul(encode(x), encode(y))) ⟶ ((∀(x, y : ℤ × ℤ) . encode(x) = encode(y) ⟶ π₁(x) = π₁(y)) ↔ (∀(x, y : ℤ × ℤ) . encode(x) = encode(y) ⟶ x = y))
~~~

**范围**　把两对都右乘 i，实部给出原虚部的相反数。已假定的保乘并不包含实部判准。

**相关校读证明**　[Frege.Kossak.swap](../companion/Frege.md#s39)

### 1961

推论　[`complexReading`](../../PhilosophyLean/FregeRussellBooks.lean#L7310)

给定标量诸律，若右乘一还原、取负两次还原，编码保这种乘法且同码必同实部，则同码恰好同对。同实标量 a 的像同码恰好是首项 a、次项零。

~~~text
∀(K, B : 𝒰) (D : ScalarRules(K)) . (∀(x : K) . mul(D, x, unit(D)) = x) ⟶ (∀(x : K) . sub(D, zero(D), sub(D, zero(D), x)) = x) ⟶ (∀(encode : K × K → B) (timesB : B → B → B) . (∀(x, y : K × K) . encode(fregeProduct(D, x, y)) = timesB(encode(x), encode(y))) ⟶ (∀(x, y : K × K) . encode(x) = encode(y) ⟶ π₁(x) = π₁(y)) ⟶ (∀(x, y : K × K) . encode(x) = encode(y) ↔ x = y) ∧ (∀(p : K × K) (a : K) . encode(p) = encode(realCopy(D, a)) ↔ π₁(p) = a ∧ π₂(p) = zero(D)))
~~~

**范围**　正向借右乘 i 的实部，回程只需函数保相等。早先共用罗素式 ad＋cb，现依本页次序改写，并对两种写法各自重证。

**相关校读证明**　[Frege.Kossak.compareCodes](../companion/Frege.md#s41) · [Frege.CrossTerms.orderTest](../companion/Frege.md#s42) · [Frege.CrossTerms.russellOrder](../companion/Frege.md#s43) · [Frege.CrossTerms.orderMatters](../companion/Frege.md#s44)

### 1962

反例　[`lostImaginary`](../../PhilosophyLean/FregeRussellBooks.lean#L7332)

在自然数上令相减只取左项。右乘一仍还原，乘积首项仍是首项之积，两对却可以首项相同而彼此不同。

~~~text
(∀(x : ℕ) . mul(ignoresRight, x, unit(ignoresRight)) = x) ∧ (∀(x, y : ℕ × ℕ) . π₁(fregeProduct(ignoresRight, x, y)) = π₁(x) · π₁(y)) ∧ (∃(x, y : ℕ × ℕ) . π₁(x) = π₁(y) ∧ x ≠ y)
~~~

**范围**　编码只取首项。这里取负两次恒为零。例子改变了减法，不能用来断言通常复数丢失虚部。

## 新数词与已有的同一判准

[§104，第 115 页，参看 §§63–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> Sinn eines Wiedererkennungsurtheils

分数、无理数、复数须找到能改写成新等式的可判断内容。弗雷格请读者回忆遇到方向、数和普通对象的混合比较时所留的顾虑。先从计数作一试。

### 1963

推论　[`recognition`](../../PhilosophyLean/FregeRussellBooks.lean#L468)

给定计数满足其判准。两次所得的数对每一个谓词都可互换，当且仅当两个被数概念等数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F, G : A → Prop) . (∀(P : B → Prop) . P(count(C, F)) ↔ P(count(C, G))) ↔ Equinumerous(F, G)
~~~

**范围**　谓词包括与第一个数相等。现成的计数判准承担从对象到等数的过渡，存在问题没有由互换性独立解决。

### 1964

推论　[`uniquePower`](../../PhilosophyLean/FregeRussellBooks.lean#L4400)

给定正自然数 a 和任意自然数 n，从一开始每次乘 a 的表在第 n 位有唯一的值，且这值为正。

~~~text
∀(a, n : ℕ) . 0 < a ⟶ (∃(y : ℕ) . 0 < y ∧ powerAt(a, n, y) ∧ (∀(z : ℕ) . powerAt(a, n, z) ⟶ z = y))
~~~

**范围**　允许 n 为零，比书中所举正指数多一步。所需的是对所有 n 的保证，无须把第 114 页的巨幂逐个摆出。

## 分母取后一项加一的分数表示

[§104，第 114–115 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> bei der Definition der Brüche

以下逐项试做书中留给读者的工作。用 (a,b) 表示分子 a、分母 b＋1。开头先只作非负分数，让零分母无从出现。

### 1965

推论　[`fractionExtent`](../../PhilosophyLean/FregeRussellBooks.lean#L4415)

交叉相乘相等，恰好等于两数对所得的等比类相同。

~~~text
presents(ratioEq, extent(ratioEq))
~~~

**范围**　从同一第三项消因子时用到了分母严格为正。允许零分母就得另作处理。

### 1966

推论　[`changeNames`](../../PhilosophyLean/FregeRussellBooks.lean#L7199)

若两个输入都改用等值的表示，和与积所代表的外延均不变。

~~~text
∀(p, q, s, t : Pair) . image(p) = image(s) ⟶ image(q) = image(t) ⟶ image(add(p, q)) = image(add(s, t)) ∧ image(mul(p, q)) = image(mul(s, t))
~~~

**范围**　和的分子通分后相加，积的分子直接相乘。分母都取乘积，写回第二格前须减一。

### 1967

推论　[`oldFraction`](../../PhilosophyLean/FregeRussellBooks.lean#L7220)

分数的外延等于 (n,0) 的外延，恰在分子等于 n 倍分母时。

~~~text
∀(p : Pair) (n : ℕ) . image(p) = image(⟨n, 0⟩) ↔ π₁(p) = n · den(p)
~~~

**范围**　第二格为零在这里表示分母为一。等式右边用的仍是自然数乘法。

### 1968

推论　[`mixedDifference`](../../PhilosophyLean/FregeRussellBooks.lean#L7246)

差 (a,b) 与分数 (c,d) 同指某个自然数，恰当 c＋b(d＋1)＝a(d＋1)。

~~~text
∀(p, q : Pair) . (∃(n : ℕ) . diff(p) = cast(n) ∧ image(q) = image(⟨n, 0⟩)) ↔ π₁(q) + π₂(p) · den(q) = π₁(p) · den(q)
~~~

**范围**　由等式要先得 b 不大于 a，才能取自然数差。不同表示可以有共同值，不能单凭名字的类型不同断为不等。

## 把平方为二作为试题

[§104，第 114 页，另参 §103 注 121](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> die Irrationalzahlen

取正有理数的下段试问，能否给出一个没有旧分数名字的值并证出它的平方。§103 的几何表示暂撇开不可公度之处，§104 才又把无理数列为问题。这里借项目罗素章的构造。

### 1969

推论　[`cutIdentity`](../../PhilosophyLean/FregeRussellBooks.lean#L7282)

两分数所得的下段相等，当且仅当它们的等比类相等。

~~~text
∀(p, q : Pair) . toCut(p) = toCut(q) ↔ image(p) = image(q)
~~~

**范围**　正分数取其下方所有正有理数，零取空段。把正段与空段分开需要正分数之下仍有正分数。

### 1970

例证　[`irrationalWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L7294)

平方小于二的正有理数所成的段，异于每一个非负有理数的段。取段中各两项相乘得到的值域恰为二的下段。

~~~text
(∀(p : Pair) . rootCut ≠ toCut(p)) ∧ values(times, rootCut, rootCut) = val(toCut(⟨2, 0⟩))
~~~

**范围**　第二句包括每个较小的正有理数实际能分解出来。这里得到一个无理例子，不等于所有实数的存在证明。

## 让旧名字继续指原来的东西

[§104 回指 §§63–68，第 115 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> die Bedenken zu beachten

把旧名、新名和所有混合比较一起给出。试问能否把这些比较化成普通等式，还保留每个旧名已经给出的值。

### 1971

推论　[`mixedTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7341)

在原域另添外延后，可以保留旧指称并恰好实现给定比较，当且仅当比较自反、同于第三者则彼此相同，且旧名之间的比较恰合原值的相等。

~~~text
∀(B, O, N : 𝒰) (names : O → B) (R : O ⊎ N → O ⊎ N → Prop) . (∃(d : O ⊎ N → B ⊎ (O ⊎ N → Prop)) . presents(R, d) ∧ (∀(a : O) . d(inl(a)) = inl(names(a)))) ↔ conditions(R) ∧ (∀(a, b : O) . R(inl(a), inl(b)) ↔ names(a) = names(b))
~~~

**范围**　遇到已有旧名代表的类，便选旧值。其余才添新项。这里准许扩域，也已经给全了混合比较，不替恺撒问题预填答案。

## 从有界开下段试算

[§109，第 119 页，回读 §§95、104](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=142>)

> Denken wir dies überall geschehen

末段说的是假定已经到处办到。这里另设 M 为有上界、没有最大项的正有理数下段，空段表零。和段收进两原段及逐项和，积段由逐项积构成。以下诸律须有自己的证明。

### 1972

辅助引理　[`prodSum`](../../PhilosophyLean/FregeRussellBooks.lean#L9912)

对任意三个 M，第一段与后两段之和相乘，等于两项乘积相加。

~~~text
∀(X, Y, Z : M) . X · (Y + Z) = X · Y + X · Z
~~~

**范围**　合回一项时，两个乘积可能用了第一段中不同的点。得换成一个更大的共同近似，再用下闭性。

### 1973

辅助引理　[`cancel`](../../PhilosophyLean/FregeRussellBooks.lean#L10056)

若两段各加同一段之后相同，则两段原来就相同。

~~~text
∀(X, Y, Z : M) . X + Z = Y + Z ⟶ X = Y
~~~

**范围**　若一边多出一个点，开性给出还可前进的正增量。反复加它会冲破公共段的上界。另有去掉上界后失败的补证。

**相关校读证明**　[Frege.Cuts.boundNeeded](../companion/Frege.md#s45)

### 1974

概念与条件　[`compareNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10076)

用 M 中两段表示一个有符号量。a 与 b 的差等于 c 与 d 的差，恰当 a＋d＝c＋b。

~~~text
∀(a, b, c, d : M) . net(a, b) = net(c, d) ↔ a + d = c + b
~~~

**范围**　在段对上取商。刚证的消去律参与等价关系的传递。不能先假定已有通常的负实数。

### 1975

辅助引理　[`distS`](../../PhilosophyLean/FregeRussellBooks.lean#L10183)

有符号量中，x 乘以 y 加 z 的和，仍等于 xy 与 xz 之和。

~~~text
∀(x, y, z : S) . x · (y + z) = x · y + x · z
~~~

**范围**　先展开正负两部分，按同号和异号分别相加，再由段上的分配律转回商。

## 分别试减法和除法

[§102，第 111–112 页，兼参 §§104、109](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> die Division

要求一种运算可做时还须说在哪个域、给了什么输入。以先前的 M 和有符号差 S 试做，两个域的限制并不相同。

### 1976

推论　[`solveDifference`](../../PhilosophyLean/FregeRussellBooks.lean#L10249)

若 Y 的每个正有理点都在 X 内，则 Y 加上构成的余段恰好为 X。

~~~text
∀(X, Y : M) . (∀(a : Pos) . has(Y, a) ⟶ has(X, a)) ⟶ Y + residue(X, Y) = X
~~~

**范围**　余段收 p 当且仅当有 Y 外一点 a，使 a＋p 仍在 X 中。尚未引入负数时需要包含条件。

### 1977

推论　[`reciprocal`](../../PhilosophyLean/FregeRussellBooks.lean#L10357)

每给定一个有界段 X 及其非零的证明，取按 inverse 定义构成的逆段。用 X 乘这个逆段，所得恰为一。

~~~text
∀(X : M) . ∀(nz : Prf(X ≠ 0)) . X · inverse(X, nz) = 1
~~~

**范围**　正有理点 p 属于所得逆段，恰在 X 外有一个正有理点 a 使 pa 小于一时。这里验证的正是这项构造。

### 1978

推论　[`uniqueDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L10403)

对任意有符号的 b、c，若 b 非零，便有唯一的 y 使 by＝c。

~~~text
∀(b, c : S) . b ≠ 0 ⟶ (∃(y : S) . b · y = c ∧ (∀(z : S) . b · z = c ⟶ z = y))
~~~

**范围**　乘以逆元先给出一解，乘法消去再给唯一。没有把 §102 的「总是」直接写成无条件存在。

### 1979

推论　[`complete`](../../PhilosophyLean/FregeRussellBooks.lean#L10795)

S 中任一非空有上界的族都有上确界。所用顺序以能加一个非负段从前者得到后者来规定。

~~~text
∀(P : S → Prop) . (∃(x : S) . P(x)) ⟶ (∃(b : S) . ∀(x : S) . P(x) ⟶ le(x, b)) ⟶ (∃(s : S) . (∀(x : S) . P(x) ⟶ le(x, s)) ∧ (∀(t : S) . (∀(x : S) . P(x) ⟶ le(x, t)) ⟶ le(s, t)))
~~~

**范围**　取族中一项作原点，把不低于它的那些项移回非负段，再用并段并移回来。此处完备性说有上确界，与证明系统能否证出每个有效式无关。

## 整数和分数在扩域后的等式

[§104，第 115 页，再认判断](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> Wiedererkennungsurtheils

把旧名字搬到新构造后，分别核对等式所说的相同以及算式中实际怎样使用。负差与分数这两种写法都取两个自然数，用处却有别。

### 1980

推论　[`oldIntegers`](../../PhilosophyLean/FregeRussellBooks.lean#L10531)

两个自然数对作整数名在 S 中取同值，恰在同差时。坐标逐项相加保和，同号乘积相加与异号乘积相加作差保积。

~~~text
∀(p, q : Pair) . (integer(p) = integer(q) ↔ sameDiff(p, q)) ∧ integer(p) + integer(q) = integer(addDiff(p, q)) ∧ integer(p) · integer(q) = integer(crossProduct(p, q))
~~~

**范围**　此处两格直接相减，第二格没有加一。负整数已有位置。

### 1981

推论　[`oldFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L10539)

两个分数名在 S 中取同值，恰在原来的等比类相同时。照旧公式作和与积也给出同一取值。

~~~text
∀(p, q : Pair) . (fractionValue(p) = fractionValue(q) ↔ image(p) = image(q)) ∧ fractionValue(p) + fractionValue(q) = fractionValue(add(p, q)) ∧ fractionValue(p) · fractionValue(q) = fractionValue(mul(p, q))
~~~

**范围**　这里第二格仍存分母减一。零分子一支用的是空段，不向正有理数中添加零点。

### 1982

推论　[`divideFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L10546)

对每个分数名，分母的像非零。以它乘 y 得分子的像，当且仅当 y 为这个分数的值。

~~~text
∀(p : Pair) . inc(whole(den(p))) ≠ 0 ∧ (∀(y : S) . inc(whole(den(p))) · y = inc(whole(π₁(p))) ↔ y = fractionValue(p))
~~~

**范围**　将认出旧分数和解除法方程联系起来。这里解的范围放到全部有符号量。

### 1983

例证　[`rootValue`](../../PhilosophyLean/FregeRussellBooks.lean#L10570)

将根段放入 S，平方为二，且与每一非负分数和它的相反数都不同。

~~~text
inc(root) · inc(root) = inc(whole(2)) ∧ (∀(p : Pair) . inc(root) ≠ fractionValue(p) ∧ inc(root) ≠ −fractionValue(p))
~~~

**范围**　比只排除正有理数更强，还用到根段非空。没有由平方为二便称它是唯一的根。

### 1984

推论　[`invertComplex`](../../PhilosophyLean/FregeRussellBooks.lean#L10449)

每个异于实零的 S 坐标对 z 都有右逆，乘后得实一。

~~~text
∀(z : Complex) . z ≠ real(0) ⟶ (∃(w : S × S) . pairProduct(rules, z, w) = real(1))
~~~

**范围**　先证明两坐标平方和非零，再用共轭除以这个和。共用的坐标乘法在 S 上已有交换律，另证了它和弗雷格次序一致。

**相关校读证明**　[Frege.Cuts.agree](../companion/Frege.md#s46)

## 从值返回名字

[§109，第 119 页，参看 §§63–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=142>)

> den Inhalt eines Wiedererkennungsurtheils

旧自然数名、差和比、有符号量、两坐标都能组成式子。先把每个式子化成两对下段，查两个交加等式，再检验是否等价于公共对象域中的取值相同。

### 1985

推论　[`reading`](../../PhilosophyLean/FregeRussellBooks.lean#L10615)

两个名字通过比较，恰当它们所指的坐标对相同。

~~~text
∀(x, y : Name) . test(x, y) ↔ denote(x) = denote(y)
~~~

**范围**　实际检查的是横纵坐标上两道平衡条件。两棵语法树不必相同，也未给任意下段的相等提供判定算法。

### 1986

例证　[`overlap`](../../PhilosophyLean/FregeRussellBooks.lean#L10633)

坐标 (a−b,c−d) 与实量 a−b 相同恰在 c＝d 时。差与分数仍按交加式比较。根乘自身认作二，任一旧 n 仍认作相应的差和比。

~~~text
∀(a, b, c, d : M) (p, q : Pair) . (test(coordinates(a, b, c, d), signed(a, b)) ↔ c = d) ∧ (test(difference(p), ratio(q)) ↔ π₁(q) + π₂(p) · den(q) = π₁(p) · den(q)) ∧ test(multiply(signed(root, 0), signed(root, 0)), old(2)) ∧ (∀(n : ℕ) . test(old(n), difference(⟨n, 0⟩)) ∧ test(old(n), ratio(⟨n, 0⟩)))
~~~

**范围**　四组混合比较都在同一检验下成立。最后两种 (n,0) 各靠自己的规则回到 n。

### 1987

推论　[`extents`](../../PhilosophyLean/FregeRussellBooks.lean#L10656)

比较同值与比较各自的同值类等效，并且每个复坐标都有一个名字。

~~~text
presents(test, extent(test)) ∧ (∀(z : Complex) . ∃(x : Name) . denote(x) = z)
~~~

**范围**　名字构造允许直接放进任意有界段作参数。满射并没有给出用有限字母表说出所有实数的办法。

### 1988

推论　[`keepNames`](../../PhilosophyLean/FregeRussellBooks.lean#L10708)

若旧名已经分派到自然数或另存的对象，可把新旧比较一并读作相等，并使每个旧名保留原值的副本。

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) . ∃(d : O ⊎ Name → Old(B) ⊎ (O ⊎ Name → Prop)) . presents(mixed(old), d) ∧ (∀(u : O) . d(inl(u)) = inl(old(u)))
~~~

**范围**　一开始已把那批另存的对象判作非数。没有由等数判准推出恺撒该归哪边。

### 1989

推论　[`inEverySentence`](../../PhilosophyLean/FregeRussellBooks.lean#L10715)

从旧名和新名合成的范围内任取两个名字。按给定规则比较为同一，恰好当在所列句法中用前一名字填满空位和用后一名字填满空位，每个句子的真值都保持不变。

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) (x, y : O ⊎ Name) . mixed(old, x, y) ↔ (∀(p : Sentence(Option(O ⊎ Name), O)) . truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, x)), oldValue ∘ old, p) ↔ truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, y)), oldValue ∘ old, p))
~~~

**范围**　句法只有等式、荒谬式和蕴涵，留空可重复出现。量词「每个」只遍及这类句子，更不能由真值相同推出涵义相同。

## 只一边是数词的等式

[§107，第 117 页，回读 §§56、68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=140>)

> kein entscheidendes Gewicht

弗雷格承认这里以「概念外延」的意义已知为前提，允许别人另行解决，也没有把借助外延看成决定性一步。分别看给定外延、给定对象的成员解释、只给一批可用外延时各能做多少。

### 1990

推论　[`mixedExtent`](../../PhilosophyLean/FregeRussellBooks.lean#L4431)

给定二阶外延 q。F 的数外延等于 q，恰当对每个 H，q 收进 H 正好是 H 可与 F 双向唯一配齐。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (q : (A → Prop) → Prop) . numberExtension(F) = q ↔ (∀(H : A → Prop) . q(H) ↔ (∃(R : A → A → Prop) . covers(H, F, R) ∧ uniqueBoth(R)))
~~~

**范围**　右方不再出现数词。一般专名若还未解释成这样的 q，定理不告诉我们该从哪里取得它。

### 1991

推论　[`fixedReading`](../../PhilosophyLean/FregeRussellBooks.lean#L5184)

给定对象到二阶外延的读法 E。每个数外延恰有一个代表，等价于可在同一域计数且数与任一对象相等恰能依 E 的成员条件判明。

~~~text
∀(A : 𝒰[u]) (E : A → Bundle(A)) . Represents(E) ↔ (∃(C : Counting(A, A)) . ∀(F : A → Prop) (a : A) . count(C, F) = a ↔ (∀(H : A → Prop) . E(a, H) ↔ (∃(R : A → A → Prop) . covers(H, F, R) ∧ uniqueBoth(R))))
~~~

**范围**　只要求每个数外延有唯一代表，两个非数对象可以给出同一成员表。

### 1992

推论　[`representable`](../../PhilosophyLean/FregeRussellBooks.lean#L5215)

能找到一种使每个数外延恰有一个代表的读法，恰好等于可将数外延这一子类型单射进原对象域。

~~~text
∀(A : 𝒰[u]) . (∃(E : A → Bundle(A)) . Represents(E)) ↔ EncodableNumbers(A)
~~~

**范围**　这是存在的条件，不选择哪一个单射，不包含一切外延都能这样放回原域的主张。

### 1993

反例　[`sameExtentsDifferentObject`](../../PhilosophyLean/FregeRussellBooks.lean#L5321)

在自然数域里可另设外延分配，使每个概念的数外延都恰有一个代表，所得外延全体与按二进制位读取时相同。对象 0 在新分配下代表空概念的数外延，在旧读法下却不代表数。

~~~text
∃(E : ℕ → Bundle(ℕ)) . Represents(E) ∧ (∀(H : Bundle(ℕ)) . (∃(a : ℕ) . E(a) = H) ↔ (∃(a : ℕ) . readBits(a) = H)) ∧ E(0) = numberExtension(λ(n : ℕ) . n ≠ n) ∧ ¬IsNumber(readBits(0))
~~~

**范围**　具体交换编码 0 和 2。空外延一个概念也不收，空概念的数外延却至少收空概念本身。

### 1994

反例　[`noNeutralReading`](../../PhilosophyLean/FregeRussellBooks.lean#L6890)

若每个数外延恰有一个代表，不可能对原域里每次两物互换，连同谓词一起移动时，成员判断都不变。

~~~text
∀(A : 𝒰) (E : A → (A → Prop) → Prop) . Represents(E) ⟶ ¬Equivariant(E)
~~~

**范围**　把空概念的代表移到任一物上便会破坏唯一性。任意置换是本项的附加试验，§107 只要求相同者可代换。

## 借一条已有的列给外延安排位置

[§§68–69，第 80 页，回看 §107](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> gleichzahlig dem Begriffe

给一个起点和单射的步进，起点不在步进的值域，凡含起点又对步进封闭的性质已遍及全域。这条列及全性质归纳都是另外给的。以下问在这种域中能否将每个等数类放到一个位置。

### 1995

辅助引理　[`beforeIff`](../../PhilosophyLean/FregeRussellBooks.lean#L6944)

在这条列中，从第 i 处能走至少一步到第 j 处，当且仅当 i 小于 j。

~~~text
∀(A : 𝒰) (L : Ray(A)) (i, j : ℕ) . before(L, pos(L, i), pos(L, j)) ↔ i < j
~~~

**范围**　位置从零标起。自然数的次序用在检验里，尚未把这些序号解释成书中要定义的数。

### 1996

概念与条件　[`sectionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L6965)

在每个位置 k 所配的段，按序号读出恰为第 k 号样本。第零号取全列，第 n＋1 号取下标小于 n 的项。

~~~text
∀(A : 𝒰) (L : Ray(A)) (k : ℕ) . (λ(i : ℕ) . sectionAt(L, pos(L, k), pos(L, i))) = model(k)
~~~

**范围**　后者止于前一个位置之前。第一号因而为空段，差一格会使整个解释错位。

### 1997

推论　[`findIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L7062)

每个自然数性质都与某一号样本等数。

~~~text
∀(F : ℕ → Prop) . ∃(k : ℕ) . Equinumerous(F, model(k))
~~~

**范围**　无界时配全列。有界时逐个检查界下各项，得到一个有限初段。没有给任意无限基数作同样的分类。

### 1998

推论　[`uniqueIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L7031)

两个样本若等数，样本号相同。

~~~text
∀(k, l : ℕ) . Equinumerous(model(k), model(l)) ⟶ k = l
~~~

**范围**　全列与每个有限段须先分开，两个有限段才可通过减去末项比较。

### 1999

推论　[`independentReading`](../../PhilosophyLean/FregeRussellBooks.lean#L7086)

把在某位置所配的段与某概念等数作为成员条件，每个数外延就有且仅有一个位置代表。

~~~text
∀(A : 𝒰) (L : Ray(A)) . Represents(read(L))
~~~

**范围**　没有预先提供逐概念的计数函数。所借的起点、步进和归纳仍然是很强的前提。

### 2000

推论　[`countAfterReading`](../../PhilosophyLean/FregeRussellBooks.lean#L7095)

存在一个同域计数，使 F 的数等于位置 x 恰当 F 与给 x 配的段等数。

~~~text
∀(A : 𝒰) (L : Ray(A)) . ∃(K : Counting(A, A)) . ∀(F : A → Prop) (x : A) . count(K, F) = x ↔ Equinumerous(F, sectionAt(L, x))
~~~

**范围**　先建成成员解释，再从唯一代表取值。没有指定别的解释也必须在 x 处给同一答案。

### 2001

例证　[`locateValues`](../../PhilosophyLean/FregeRussellBooks.lean#L7111)

有一种计数把全域之数放在起点，零放在下一项，一放在再下一项，并用尽每一个位置。

~~~text
∀(A : 𝒰) (L : Ray(A)) . ∃(K : Counting(A, A)) . count(K, λ(x : A) . ⊤) = root(L) ∧ zero(K) = step(L, root(L)) ∧ one(K) = step(L, step(L, root(L))) ∧ (∀(a : A) . ∃(F : A → Prop) . count(K, F) = a)
~~~

**范围**　这只涉及给定列上的编码。起点不是按这份计数定义的自然数零。

### 2002

反例　[`missingExhaustion`](../../PhilosophyLean/FregeRussellBooks.lean#L7161)

两条互不相通的自然数轨道上，只择一条的头为起点，按原法给每项配段，不能使每个数外延恰有一个代表。

~~~text
¬Represents(λ(a : ℕ × 𝔹) (F : ℕ × 𝔹 → Prop) . Equinumerous(F, trackSection(a)))
~~~

**范围**　两轨各自第二处都配空段。从一起点出发的归纳没有覆盖全域。

## 保留一个非数的代价

[§56，第 68 页，参看 §68 注 88、§107](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_68>)

> Julius Caesar

先把各段的位置经一个单射移开。未用的位置让它一个概念也不收。这样可专为已知的恺撒留出一处，再试若只固定这一人，能否任意互换其余对象。

### 2003

推论　[`shifted`](../../PhilosophyLean/FregeRussellBooks.lean#L9642)

沿给定单射搬动上面的段解释，仍给每个数外延唯一的代表。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) . (∀(x, y : A) . f(x) = f(y) ⟶ x = y) ⟶ Represents(staged(L, f))
~~~

**范围**　只要求单射。没有搬到的格子读作空外延，不能冒充零。

### 2004

推论　[`countOnlyNow`](../../PhilosophyLean/FregeRussellBooks.lean#L9653)

可取同域计数，使数等于某对象当且仅当该对象按移动后的解释收进被数概念，且所有数值恰占满单射的像。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) . (∀(x, y : A) . f(x) = f(y) ⟶ x = y) ⟶ (∃(K : Counting(A, A)) . (∀(F : A → Prop) (a : A) . count(K, F) = a ↔ staged(L, f, a, F)) ∧ (∀(a : A) . (∃(F : A → Prop) . count(K, F) = a) ↔ (∃(i : A) . f(i) = a)))
~~~

**范围**　量词先选一套计数，这套计数同时满足成员判准与整个值域的要求。

### 2005

例证　[`caesar`](../../PhilosophyLean/FregeRussellBooks.lean#L9692)

给定任一 c，先步进再互换起点与 c，所得解释使 c 不收任何概念。它有唯一代表性质，并可计数且恰用尽 c 以外各项。

~~~text
∀(A : 𝒰) (L : Ray(A)) (c : A) . Represents(staged(L, save(L, c))) ∧ (∀(F : A → Prop) . ¬staged(L, save(L, c), c, F)) ∧ (∃(K : Counting(A, A)) . (∀(F : A → Prop) (a : A) . count(K, F) = a ↔ staged(L, save(L, c), a, F)) ∧ (∀(a : A) . (∃(F : A → Prop) . count(K, F) = a) ↔ a ≠ c))
~~~

**范围**　要排除谁已经给出。这只检验预留这个位置可否与其余计数条件并存。

### 2006

反例　[`singleNameNotEnough`](../../PhilosophyLean/FregeRussellBooks.lean#L9707)

若 c 不代表任何数外延，且每个数外延恰有一代表，就不可能在固定 c 并任意对调其余两物时总能同步移动谓词而保留成员判断。

~~~text
∀(A : 𝒰) (c : A) (E : A → (A → Prop) → Prop) . Represents(E) ⟶ (∀(F : A → Prop) . E(c) ≠ numberExtension(F)) ⟶ ¬neutralOff(c, E)
~~~

**范围**　对调空概念之数和只含 c 的概念之数便足够。这里考察两个不同的对象，不能把它说成同一者不可替换。

## 乘积的规律和商的名字

[§§100–102，第 111 页，回读 §§104、109](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Product in verschiedener Weise

再检验取 S 坐标后可以证明哪些运算律。共用库按罗素次序写交叉项。由于在 S 上已经证明乘法可交换，这同第 111 页的写法相等。

### 2007

推论　[`complexAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L12145)

三个复坐标相乘，不改次序只改先结合哪两项，结果相等。

~~~text
∀(a, b, c : Complex) . pairProduct(rules, pairProduct(rules, a, b), c) = pairProduct(rules, a, pairProduct(rules, b, c))
~~~

**范围**　逐坐标展开，调用 S 上的分配、结合、交换和取负规则。

### 2008

推论　[`complexSpread`](../../PhilosophyLean/FregeRussellBooks.lean#L12157)

在复坐标上，左乘同一项保持两项的和。

~~~text
∀(a, b, c : Complex) . pairProduct(rules, a, pairSum(rules, b, c)) = pairSum(rules, pairProduct(rules, a, b), pairProduct(rules, a, c))
~~~

**范围**　右方两项都是同一个复数左乘。没有就此声称任意有序对运算都可分配。

### 2009

推论　[`complexDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L12182)

每个非零复坐标 b 和每个给定积 c 确定唯一的 q，使 bq＝c。

~~~text
∀(b, c : Complex) . b ≠ real(0) ⟶ (∃(q : S × S) . pairProduct(rules, b, q) = c ∧ (∀(p : S × S) . pairProduct(rules, b, p) = c ⟶ p = q))
~~~

**范围**　逆元给解，结合律参与唯一性。条件放在乘数 b 上，允许 c 为零。

**相关校读证明**　[Frege.Cuts.directed](../companion/Frege.md#s47)

### 2010

推论　[`complexZeroDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L12191)

零乘 q 得 c 可解当且仅当 c 是零。无论 c 为何，都没有唯一解。

~~~text
∀(c : Complex) . ((∃(q : S × S) . pairProduct(rules, real(0), q) = c) ↔ c = real(0)) ∧ ¬(∃(q : S × S) . pairProduct(rules, real(0), q) = c ∧ (∀(p : S × S) . pairProduct(rules, real(0), p) = c ⟶ p = q))
~~~

**范围**　当 c 为零至少有零和一两个解。不为零时连第一个解也没有。

### 2011

推论　[`namedDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L12208)

若 b 的名字不指零，给定 c，商至少有两个不同的名字。每个名字 p 能解题，恰当它与其中一个商名通过再认检验。

~~~text
∀(b, c : Name) . ¬test(b, old(0)) ⟶ (∃(q, r : Name) . q ≠ r ∧ test(multiply(b, q), c) ∧ test(multiply(b, r), c) ∧ (∀(p : Name) . test(multiply(b, p), c) ↔ test(p, q)))
~~~

**范围**　第二个名字在第一个后面加零。不同写法没有破坏商作为对象的唯一性。

## 连续性的邻域定义和初始标志

[§88，第 100 页，联系 §90 的逐步检查](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=123>)

> Stetigkeit einer Function

原文用连续性说明有些定义的成效。下面是项目挑的现代试验。先把简单标志限制成某个值能否取到，再取邻域定义，末了查能否把「包含一个邻域」简记成「本身是邻域」。

### 2012

反例　[`richerTest`](../../PhilosophyLean/FregeRussellBooks.lean#L11934) · [C26](../../READINGS.md#c26)

布尔对的两投影满足完全相同的值域标志及其有限交并。在 (假,假) 处，第一投影通过给定邻域检验，第二投影失败。

~~~text
(∀(m : Marks(𝔹)) . satisfies(hits, π₁, m) ↔ satisfies(hits, π₂, m)) ∧ atPoint(near, disc, π₁, ⟨false, false⟩) ∧ ¬atPoint(near, disc, π₂, ⟨false, false⟩)
~~~

**范围**　输入邻域要含第一坐标相同的整列。第二坐标可变。差别只相对于这些初始标志和这组邻域。

### 2013

推论　[`inverseImage`](../../PhilosophyLean/FregeRussellBooks.lean#L11948) · [C28](../../READINGS.md#c28)

若在 x 处输入邻域对扩大封闭，则每个输出邻域的逆像包含一个输入邻域，等价于每个这样的逆像本身是输入邻域。

~~~text
∀(X, Y : 𝒰) (U : X → (X → Prop) → Prop) (V : Y → (Y → Prop) → Prop) (f : X → Y) (x : X) . (∀(s, t : X → Prop) . U(x, s) ⟶ (∀(a : X) . s(a) ⟶ t(a)) ⟶ U(x, t)) ⟶ (atPoint(U, V, f, x) ↔ (∀(t : Y → Prop) . V(f(x), t) ⟶ U(x, λ(a : X) . t(f(a)))))
~~~

**范围**　从包含到自身要用扩大封闭，反向可直接取逆像为见证。

### 2014

反例　[`expansionLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L11958) · [C29](../../READINGS.md#c29)

可以指定一种输入集合族，使恒等函数在假处满足逐邻域找见证的条件，但有一个输出邻域的逆像不在输入族中。

~~~text
∃(U : 𝔹 → (𝔹 → Prop) → Prop) . atPoint(U, disc, id, false) ∧ ¬(∀(t : 𝔹 → Prop) . disc(false, t) ⟶ U(false, λ(a : 𝔹) . t(id(a))))
~~~

**范围**　输入只准含本点且不含另一点，全域不合格。这一族没有通常邻域系的扩大封闭，未推翻拓扑学中的等价。

## 同一个等数类的两面

[§§68、72–73，第 80、84–86 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_85>)

> beiderseits eindeutig zuordnet

以下回到前面各证明借用的小步骤。有的旧条目没有独立书页。这里逐处标出它服务的原段。要证明等数正好给出数相等，先看任一第三概念是否同属两份外延。

### 2015

辅助引理　[`sameMembersOfNumberExtension`](../../PhilosophyLean/FregeRussell.lean#L64)

若 F 与 G 等数，则每个 H 属于 F 的数外延当且仅当也属于 G 的数外延。

~~~text
∀(α : 𝒰[u]) (F, G : α → Prop) . Equinumerous(F, G) ⟶ (∀(H : α → Prop) . numberExtension(F, H) ↔ numberExtension(G, H))
~~~

**范围**　沿给定配对合成，反向用它的逆。量化的是概念 H。

### 2016

推论　[`equalNumberExtensions`](../../PhilosophyLean/FregeRussell.lean#L77)

等数概念的数外延相等。

~~~text
∀(α : 𝒰[u]) (F, G : α → Prop) . Equinumerous(F, G) ⟶ numberExtension(F) = numberExtension(G)
~~~

**范围**　从各成员条件等价升到两个谓词本身相等，Lean 用到命题外延性和函数外延性。

### 2017

推论　[`equinumerousOfEqualNumberExtensions`](../../PhilosophyLean/FregeRussell.lean#L85)

数外延相等也推出被数的两个概念等数。

~~~text
∀(α : 𝒰[u]) (F, G : α → Prop) . numberExtension(F) = numberExtension(G) ⟶ Equinumerous(F, G)
~~~

**范围**　F 与自身可以配齐。让 F 本身充当试问的第三概念即可。

## 由配对关系取得函数

[§§70–72，第 82–84 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_82>)

> rechts neben jeden Teller

每只盘子旁各放一把刀。原文用关系作答，证明有时改用函数。取一个合格对象、确定唯一值、让所有刀都被命中须各有理由。

### 2018

辅助引理　[`subEquality`](../../PhilosophyLean/FregeRussellBooks.lean#L121)

同一概念下两个带凭证的对象，只要所携的值相等，连同凭证作为子类型元素也相等。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (x, y : Subtype(F)) . val(x) = val(y) ⟶ x = y
~~~

**范围**　用到证明无关性。换一个概念作子类型后不能照抄这个等式。

### 2019

辅助引理　[`atImage`](../../PhilosophyLean/FregeRussellBooks.lean#L131)

对每个左项，所取的像和它确实满足给定配对关系。

~~~text
∀(X, Y : 𝒰[u]) (m : Matching(X, Y)) (x : X) . relates(m, x, imageOf(m, x))
~~~

**范围**　取像先用覆盖条件找到候选，唯一性另用。

### 2020

辅助引理　[`imageInjective`](../../PhilosophyLean/FregeRussellBooks.lean#L134)

同一配对给两个左项相同的像，则这两个左项相同。

~~~text
∀(X, Y : 𝒰[u]) (m : Matching(X, Y)) (x, y : X) . imageOf(m, x) = imageOf(m, y) ⟶ x = y
~~~

**范围**　要从右项认回左项，用的是反向的唯一性。

### 2021

辅助引理　[`imageOnto`](../../PhilosophyLean/FregeRussellBooks.lean#L138)

任一右项都是某个左项的像。

~~~text
∀(X, Y : 𝒰[u]) (m : Matching(X, Y)) (y : Y) . ∃(x : X) . imageOf(m, x) = y
~~~

**范围**　先按另一侧覆盖找到左项，再查它的所选像就是该右项。

## 各删一点时调整原来的配对

[§78 第 5 项，第 91 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=114>)

> eine beiderseits eindeutige

直接后继关系双向唯一。要在两概念上各删去一点来比数，不能径直假定两点原来就配在一起。

### 2022

辅助引理　[`swapTwice`](../../PhilosophyLean/FregeRussellBooks.lean#L155)

对调指定的两物两次，每一物都回到原处。

~~~text
∀(A : 𝒰[u]) (a, b, x : A) . swap(a, b, swap(a, b, x)) = x
~~~

**范围**　指定同一个对象两次时，交换本来就什么也不动。

### 2023

推论　[`cancelPoint`](../../PhilosophyLean/FregeRussellBooks.lean#L167)

若 a 属于 F，b 属于 G，且 F 与 G 等数，那么分别删 a 和 b 后仍等数。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (a, b : A) . F(a) ⟶ G(b) ⟶ Equinumerous(F, G) ⟶ Equinumerous(without(F, a), without(G, b))
~~~

**范围**　若所删两项原未相遇，先调整原配对。两概念无须不交。

### 2024

推论　[`restorePoint`](../../PhilosophyLean/FregeRussellBooks.lean#L199)

给定两个所属关系，若分别删去这两项后等数，则原来等数。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (a, b : A) . F(a) ⟶ G(b) ⟶ Equinumerous(without(F, a), without(G, b)) ⟶ Equinumerous(F, G)
~~~

**范围**　把所删两物直接配起来。所属条件保证还原后确实回到原范围。

## 零和后继的两个小步

[§§76–77，第 89–91 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_90>)

> gleich 0

从「与零相同」取走零，剩下一个没有实例的概念。取走的步骤要求起初有一项可取。第一条把这层要求用在零，第二条暂把取走的项放宽。

### 2025

推论　[`noBeforeZero`](../../PhilosophyLean/FregeRussellBooks.lean#L249)

任意满足计数判准的解释中，零都不直接跟在任何数之后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m : B) . ¬Next(C, m, zero(C))
~~~

**范围**　否则一个有实例可删的概念会和空概念等数。只排除了指向零的一步。

### 2026

推论　[`singletonStep`](../../PhilosophyLean/FregeRussellBooks.lean#L277)

取任意 a，恰与 a 相同的那些对象的数直接跟在零之后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) . Next(C, zero(C), count(C, λ(x : A) . x = a))
~~~

**范围**　必须有可用的 a。若计数值域和对象域分开，尚不能径直代入数零本身。

## 把走一步接在何处

[§§80–81，第 93–94 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_94>)

> y gehört der mit x anfangenden

Follows 要求至少有一步，Reach 容许原地。下面各项按性质沿关系遗传来证。若有环，至少一步以后仍可能回到起点。

### 2027

辅助引理　[`edge`](../../PhilosophyLean/FregeRussellBooks.lean#L324)

只要 x 直接通向 y，y 就跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y : B) . R(x, y) ⟶ Follows(R, x, y)
~~~

**范围**　首层已要求的性质正好可用于 y，无需再传递。

### 2028

辅助引理　[`followStep`](../../PhilosophyLean/FregeRussellBooks.lean#L326)

若 y 跟随 x，又有一步从 y 到 z，则 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . Follows(R, x, y) ⟶ R(y, z) ⟶ Follows(R, x, z)
~~~

**范围**　这一次要把性质由 y 沿该步送到 z。

### 2029

辅助引理　[`reachStep`](../../PhilosophyLean/FregeRussellBooks.lean#L329)

若 y 属于始于 x 的列，且 y 直接通向 z，则 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . Reach(R, x, y) ⟶ R(y, z) ⟶ Follows(R, x, z)
~~~

**范围**　包含 y 就是 x 的情形。末尾的直接一步保证了非空路径。

### 2030

推论　[`followsTrans`](../../PhilosophyLean/FregeRussellBooks.lean#L340)

若 y 跟随 x 且 z 跟随 y，那么 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . Follows(R, x, y) ⟶ Follows(R, y, z) ⟶ Follows(R, x, z)
~~~

**范围**　后一段所需的首层条件由前一段所得性质传给 y 的直接后项。没有使用单值。

### 2031

辅助引理　[`prepend`](../../PhilosophyLean/FregeRussellBooks.lean#L350)

若 x 直接通向 y，且 z 属于始于 y 的列，则 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . R(x, y) ⟶ Reach(R, y, z) ⟶ Follows(R, x, z)
~~~

**范围**　第一步加在前面。若 z 就是 y，已经够用。

## 移去有限列的首项

[§§83–84，第 96–97 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_96>)

> eine endliche Anzahl

把属于始于零的列叫有限。问有限数全体和去掉零以后的全体能否配齐，才有无穷数自己跟随自己的那一步。

### 2032

推论　[`finiteNext`](../../PhilosophyLean/FregeRussellBooks.lean#L359)

一个有限数若有给定的直接后项，该项仍是有限数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m, n : B) . Finite(C, m) ⟶ Next(C, m, n) ⟶ Finite(C, n)
~~~

**范围**　从零可达再接一步。每个有限数都有后项是另一项存在证明。

### 2033

推论　[`shiftFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L412)

同域计数下，有限数全体与其中除去零的部分等数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . Equinumerous(Finite(C), without(Finite(C), zero(C)))
~~~

**范围**　用各自的直接后项配对。这里计数的值本身必须能再作对象。

## 把复数等号拆开

[§101，第 111 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_111>)

> Gleichheit complexer Zahlen

为回答弗雷格在倍角式前所问的一步，先完全指定对象为整坐标对。

### 2034

概念与条件　[`realAndImaginary`](../../PhilosophyLean/FregeRussellBooks.lean#L460)

有序对 (a,b) 等于 (c,d)，当且仅当 a＝c 且 b＝d。

~~~text
∀(a, b, c, d : ℤ) . ⟨a, b⟩ = ⟨c, d⟩ ↔ a = c ∧ b = d
~~~

**范围**　从乘积类型的相等读出两投影。若只知道有一个未解释的复数记号，还没有这个类型可用。

## 逐次取最小项与无穷概念的编号

[§84，第 96–97 页。自然数域上的模型补证](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=119>)

> den endlichen

将没有有限编号的数外延放在同一处，得证明这样不会把两种数合并。这里把候选域定为现成的自然数，故能逐次选取最小项。不能拿这种枚举代替原著构造自然数列的任务。

### 2035

推论　[`unboundedOfOther`](../../PhilosophyLean/FregeRussellBooks.lean#L1260)

若自然数概念 F 的数外延不同于任何用零和递增作出的有限编号，F 在自然数中就无界。

~~~text
∀(F : ℕ → Prop) . ¬numbered(numberExtension(F)) ⟶ Unbounded(F)
~~~

**范围**　若有界，只需查界下有限多项便能给出编号。无界只就这套顺序而言。

### 2036

辅助引理　[`leastWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L1269)

任何有实例的自然数性质都有最小实例。

~~~text
∀(P : ℕ → Prop) . (∃(x : ℕ) . P(x)) ⟶ (∃(x : ℕ) . P(x) ∧ (∀(y : ℕ) . P(y) ⟶ x ≤ y))
~~~

**范围**　用自然数本身的良基性。若只有任意一条有序列，这一步没有保证。

### 2037

辅助引理　[`leastAboveSpec`](../../PhilosophyLean/FregeRussellBooks.lean#L1282)

给定无界 F 及门槛 k，选出的项满足 F，不小于 k，且不大于其余所有满足这两项的数。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(k : ℕ) . (F(leastAbove(h, k)) ∧ k ≤ leastAbove(h, k)) ∧ (∀(y : ℕ) . F(y) ∧ k ≤ y ⟶ leastAbove(h, k) ≤ y)
~~~

**范围**　允许选中 k 自己。要排除上一次的项须把新门槛放在它之后。

### 2038

辅助引理　[`listed`](../../PhilosophyLean/FregeRussellBooks.lean#L1291)

若 F 在自然数中无上界，从零号起取满足 F 的第一项，此后每次从刚取得的数加一开始找。无论到第几项，取到的数都满足 F。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(n : ℕ) . F(listMembers(h, n))
~~~

**范围**　刚证明所列不错，尚未证明没有漏掉。

### 2039

辅助引理　[`rising`](../../PhilosophyLean/FregeRussellBooks.lean#L1296)

同一列中较小的下标总给出较小的值。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(i, j : ℕ) . i < j ⟶ listMembers(h, i) < listMembers(h, j)
~~~

**范围**　这里的递增是严格的。互异由此得到，所列的值可以跳过不满足 F 的数。

### 2040

推论　[`listedAll`](../../PhilosophyLean/FregeRussellBooks.lean#L1306)

每个满足 F 的数在这张表里都占一个位置。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(x : ℕ) . F(x) ⟶ (∃(i : ℕ) . listMembers(h, i) = x)
~~~

**范围**　若漏 x，最小性迫使每一项都在 x 以下。第 x 项已至少为 x，矛盾。

## 为有限数预留的正整数代码

[§§77、82–84，第 90–96 页。给数外延的具体编号](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_90>)

> Zahl 1

在自然数充作对象的模型中，先用递增操作组织外延，再给每个有限数 n 的外延编为 n＋1，给余下的无穷数留出代码 0。要防止把代码当成它所表示的数。

### 2041

辅助引理　[`termIsNumeral`](../../PhilosophyLean/FregeRussellBooks.lean#L1370)

用自然数域构成的这套基数运算中，第 n 个递归项等于从空概念的数外延递增 n 次所得的外延。

~~~text
∀(n : ℕ) . term(natSeries, n) = numeral(ℕ, n)
~~~

**范围**　两边都是高阶谓词。此时还没有拿代码相加。

### 2042

推论　[`finiteCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1377)

给第 n 个有限外延编码确实得到 n＋1。

~~~text
∀(n : ℕ) . code(numeral(ℕ, n)) = n + 1
~~~

**范围**　程序从可能的编号中选取一个，所以仍须证明编号的唯一性。

### 2043

例证　[`zeroCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1384)

这套同域计数把空概念的数放在对象 1 上。

~~~text
zero(sameDomain) = 1
~~~

**范围**　这说的是对象的位置。它不会使模型内的零等于模型内的一。

### 2044

辅助引理　[`numeralWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L1386)

任一有限编号的外延都是某个自然数概念的数外延。

~~~text
∀(n : ℕ) . ∃(F : ℕ → Prop) . numberExtension(F) = numeral(ℕ, n)
~~~

**范围**　不能只写出递增的函数式就算找到了实例。用给定无限对象域上的列来担保。

### 2045

推论　[`everyStep`](../../PhilosophyLean/FregeRussellBooks.lean#L1391)

对象 n＋2 直接跟在对象 n＋1 后面，这里的跟随按这套计数解释。

~~~text
∀(n : ℕ) . Next(sameDomain, n + 1, n + 2)
~~~

**范围**　先在概念里找出可删的一项，再把删前删后的数外延编码。没有涵盖代码 0 作前项的情形。

### 2046

推论　[`finiteCodes`](../../PhilosophyLean/FregeRussellBooks.lean#L1407)

每个正代码都在从本模型的零出发的列中。

~~~text
∀(x : ℕ) . Finite(sameDomain, x + 1)
~~~

**范围**　从代码 1 起，按前条反复推进。反向排除代码 0 另须关于无穷数的论证。

### 2047

反例　[`sameDomainAmbiguity`](../../PhilosophyLean/FregeRussellBooks.lean#L1523)

这套计数的零是对象 1，重标 1 和 2 后的计数的零不再是对象 1。

~~~text
zero(sameDomain) = 1 ∧ zero(relabel(sameDomain, 1, 2)) ≠ 1
~~~

**范围**　两个解释对等数的要求相同。对指定对象的问答却可不同。

### 2048

例证　[`everyObjectIsNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L1536)

在原编号中任取一个对象 x，都有一个概念计得它。

~~~text
∀(x : ℕ) . ∃(F : ℕ → Prop) . count(sameDomain, F) = x
~~~

**范围**　这个模型没有空出的非数位置。别的同域解释可以另留对象。

## 带条件的缩写与原演算

[§§3–4，第 4 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_4>)

> Zulässigkeit einer Definition

把旧整句保留在新语言里，再添一个需要展开式和许可条件的记号。以下只是从原演算到扩充演算的方向。

### 2049

推论　[`liftOld`](../../PhilosophyLean/FregeRussellBooks.lean#L1631)

无论要求全凭逻辑还是也准用专门的一般律，旧判断若有合格证明，其在新语言中的副本仍有同样标准下的证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (body, warrant : P) (strict : 𝔹) (p : P) . grounded(S, strict, p) ⟶ grounded(extend(S, body, warrant), strict, some(p))
~~~

**范围**　只搬运原树。新许可本身是否已得证明，与能否消去新记号，都没有在此假定。

## 每一个对象画一笔

[§§42–43，第 54–55 页，接 §76](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_55>)

> mit einem Strich

要用笔画的长度检验一个数，先说每一笔记的是什么。同一对象又写一遍，表的长度会变，出现过的对象却未必增多。

### 2050

推论　[`freshStep`](../../PhilosophyLean/FregeRussellBooks.lean#L2877)

若 a 在原表中从未出现，将它添在表头，新表中出现过的对象之数便紧随原表中出现过的对象之数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (xs : List(A)) . ¬entries(xs, a) ⟶ Next(C, count(C, entries(xs)), count(C, entries(a ∷ xs)))
~~~

**范围**　删去这个对象恰好还原原来的出现条件。表中原来是否另有重复在本步无关。

### 2051

推论　[`countByStrokes`](../../PhilosophyLean/FregeRussellBooks.lean#L2890)

若两表各自不重复记同一项，则两边所记对象的数相同恰在表的长度相同时。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (xs, ys : List(A)) . once(xs) ⟶ once(ys) ⟶ (count(C, entries(xs)) = count(C, entries(ys)) ↔ len(xs) = len(ys))
~~~

**范围**　条件还没有保证把本该列出的对象全部列入。把表和现实清点相接仍须检查漏记。

## 每部分都可以再分

[§54，第 66 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_66>)

> Begriff des Rothen

红物的部分可以仍红。为考察这个概念能否给出有限数，项目把「不断有新的一项」明确写成从自然数单射到实例里。对分割关系还须列出条件。

### 2052

辅助引理　[`removeFromEndless`](../../PhilosophyLean/FregeRussellBooks.lean#L3144)

若 F 已有无限互异的一列，去掉任意一个对象后仍有这样的一列。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . endless(F) ⟶ (∀(x : A) . endless(without(F, x)))
~~~

**范围**　若原列经过此点，改用它以后的尾部。否则原列照用。

### 2053

辅助引理　[`transferEndless`](../../PhilosophyLean/FregeRussellBooks.lean#L3158)

若 F 和 G 等数，且 F 中可排出无限互异的一列，G 中也可以。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Equinumerous(F, G) ⟶ endless(F) ⟶ endless(G)
~~~

**范围**　沿一一配对把见证送过去，无须让原列列尽 F。

### 2054

推论　[`finiteBound`](../../PhilosophyLean/FregeRussellBooks.lean#L3170)

若 n 在从零起的列中，每个计为 n 的概念都排不出上述无限互异列。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (n : B) . Finite(C, n) ⟶ (∀(F : A → Prop) . count(C, F) = n ⟶ ¬endless(F))
~~~

**范围**　从零起传递不能无限列出的性质。逆向由不能列出便判断有限，在这里没有证明。

### 2055

推论　[`descent`](../../PhilosophyLean/FregeRussellBooks.lean#L3181)

部分关系若不自涉且传递，F 非空又在每一实例内都有属于 F 的更小部分，便可列出无限多个不同的 F。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (part : A → A → Prop) . (∀(a : A) . ¬part(a, a)) ⟶ (∀(a, b, c : A) . part(a, b) ⟶ part(b, c) ⟶ part(a, c)) ⟶ (∃(a : A) . F(a)) ⟶ (∀(a : A) . F(a) ⟶ (∃(b : A) . F(b) ∧ part(b, a))) ⟶ endless(F)
~~~

**范围**　用选择反复取更小者。与「红」有关的应用要另验具体分割是否真能如此无穷继续。

## 第一个偶数和最后一步

[§86，第 98 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_98>)

> unmittelbar der 0 vorhergehen

列从零还是从一开始影响哪项排在所有奇数之后。这里用截点 k 把两种起法一并检验。

### 2056

推论　[`firstEven`](../../PhilosophyLean/FregeRussellBooks.lean#L4266)

若 k 为零或一，t 是 k 到 k＋1 间的偶数，则在奇数先列的次序下 t 在十三后，无紧邻前项，也不沿紧邻关系跟随十三。

~~~text
∀(k, t : ℕ) . k ≤ 1 ⟶ k ≤ t ⟶ t mod 2 = 0 ⟶ t ≤ k + 1 ⟶ oddFirst(k, 13, t) ∧ (∀(x : ℕ) . ¬adjacent(oddFirst(k), x, t)) ∧ ¬Follows(adjacent(oddFirst(k)), 13, t)
~~~

**范围**　k 为零时是弗雷格的零，k 为一时是二。两个「在后」的关系须分开。

## 初始标志的交与并

[§88，第 100 页及脚注](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_100>)

> schon gegebenen Linien

给定一组初始标志，起初对每个标志都给出相同判断的两项，可以用来测试有限次取交与并的分辨能力。

### 2057

辅助引理　[`sameMarks`](../../PhilosophyLean/FregeRussellBooks.lean#L4314)

若对每个初始标志 x 和 y 的满足情形相同，那么对每个用交与并递归组成的式子，它们的满足情形仍相同。

~~~text
∀(B : 𝒰[v]) (I : 𝒰[u]) (test : I → B → Prop) (x, y : B) . (∀(i : I) . test(i, x) ↔ test(i, y)) ⟶ (∀(m : Marks(I)) . satisfies(test, x, m) ↔ satisfies(test, y, m))
~~~

**范围**　归纳作用于有限语法。换一种初始标志或增加新的关系运算须另作检查。

## 任意平移常数

[§99，第 110 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_110>)

> Multiplication Addition zu nennen

要查一般条件能否确定一个运算，先算出一整族满足者。这里把各输入、输出约定在整数域。

### 2058

例证　[`translations`](../../PhilosophyLean/FregeRussellBooks.lean#L4366)

对每个整数 k，取两项的和再加 k，所得运算可结合、可交换，固定右项和结果能唯一找回左项。

~~~text
∀(k : ℤ) . additionTest(λ(a, b : ℤ) . (a + b) + k)
~~~

**范围**　其单位元随 k 移动。两张表都声称零为单位元时，另有对调五与六的检验。

## 从计数反读成员表

[§107，第 117 页，接 §68 注 88](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_117>)

> Umfang des Begriffes

先假定已有同域计数，收集计得指定对象的概念。再试把若干这种表的并依二进制写下来。下面的位次来自特定编号。

### 2059

推论　[`readBack`](../../PhilosophyLean/FregeRussellBooks.lean#L5207)

计得 a 的概念全体等于 F 的数外延，当且仅当 F 计得 a。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (F : A → Prop) (a : A) . fromCount(C, a) = numberExtension(F) ↔ count(C, F) = a
~~~

**范围**　由表回数时拿 F 自己问。用现成计数解释成员，方向恰与先给成员解释再构造计数相反。

### 2060

辅助引理　[`bitPosition`](../../PhilosophyLean/FregeRussellBooks.lean#L5232)

整数二的 i 次幂的第 j 个二进制位为一，恰当 j＝i。

~~~text
∀(i, j : ℕ) . bit(2 ^ i, j) = true ↔ j = i
~~~

**范围**　两个下标都是自然数，最低位序号为零。

### 2061

推论　[`differentBits`](../../PhilosophyLean/FregeRussellBooks.lean#L5250)

在按位解释的模型中，若两个对象给出的成员表相同，它们就是同一个自然数。

~~~text
∀(a, b : ℕ) . readBits(a) = readBits(b) ⟶ a = b
~~~

**范围**　每个位置都得能用一个概念来问，所以上面用尽原域的性质在这里派上用场。

## 简证中「或」的次序

[《概念文字》第 71 页，99 式，回看 45–46 页，另见 86–87 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82>)

> z gehört der mit x anfangenden f-Reihe an

下面名为 line 的步骤是项目先前的短证，和另存的原号 n 并列。有的只做原式一支，有的合并了两式。以 Sxy 表 y 跟随 x，Wxy 表 y 属于始于 x 的系列，Cmy 表「若非 Sym 则 Wmy」。

### 2062

辅助引理　[`unpack`](../../PhilosophyLean/FregeRussellBooks.lean#L5374)

若非 p 则 q，恰当 p 或 q。

~~~text
∀(p, q : Prop) . EitherOf(p, q) ↔ p ∨ q
~~~

**范围**　从条件式读回析取，证明按 p 是否成立分情形，使用了经典逻辑。两者可以同时成立。

### 2063

概念与条件　[`weakMeaning`](../../PhilosophyLean/FregeRussellBooks.lean#L5382)

Wxy 按短证的写法展开，恰当 x＝y 或者 y 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . Weak(R, x, y) ↔ Reach(R, x, y)
~~~

**范围**　印本 99 的同一项把 y 写在 x 前。短证使用普通等号和对称性。

### 2064

概念与条件　[`comparisonMeaning`](../../PhilosophyLean/FregeRussellBooks.lean#L5385)

Cmy 展开为 m 跟随 y，或 y＝m，或 y 跟随 m。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (y, m : A) . Comparable(R, m, y) ↔ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**范围**　从内层 W 读回时交换同一式的两端。这三项不是排他的。

## 遗传、第一层和起点

[《概念文字》第 55–65 页，69、75–83 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=73>)

> Wenn y in der f-Reihe auf x folgt

从每一直接结果已经有性质起步，同从起点本身有这性质起步，在两条证明里用的假设各不相同。只要使第一层成立，起点自己未必满足。

### 2065

概念与条件　[`inheritance`](../../PhilosophyLean/FregeRussellBooks.lean#L5391)

P 沿关系遗传，恰当任给 a，P(a) 足以担保 a 的每一直接结果都有 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (P : A → Prop) . Hereditary(R, P) ↔ (∀(a : A) . P(a) ⟶ First(R, a, P))
~~~

**范围**　合看 69 的定义和 75 的收回。这里两种写法仅重排量词及条件。

### 2066

推论　[`line77`](../../PhilosophyLean/FregeRussellBooks.lean#L5396)

若 y 跟随 x，P 会遗传，且 x 的直接结果全有 P，那么 y 有 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (P : A → Prop) . Follows(R, x, y) ⟶ Hereditary(R, P) ⟶ First(R, x, P) ⟶ P(y)
~~~

**范围**　对应 77，在遍及各性质的定义里取 P。没有给 P(x)。

### 2067

推论　[`line81`](../../PhilosophyLean/FregeRussellBooks.lean#L5400)

若 y 跟随 x，P 会遗传，且 x 有 P，那么 y 有 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (P : A → Prop) . Follows(R, x, y) ⟶ Hereditary(R, P) ⟶ P(x) ⟶ P(y)
~~~

**范围**　先由起点推出第一层再用上一条。第 64 页的豆堆例提醒，P 的适用和遗传都得查。

### 2068

校读　[`line82`](../../PhilosophyLean/FregeRussellBooks.lean#L5403)

由 h 可推出若非 h 则 g。

~~~text
∀(h, g : Prop) . h ⟶ EitherOf(h, g)
~~~

**范围**　这是第 45 页 36 的用法。第 64 页原 82 要从另一个条件 a 推到起点有 F，随后才接到此处的析取例。

## 越过中间的一点

[《概念文字》第 66–71 页，85–96 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=78>)

> z hat die Eigenschaft F

要把 y 到 z 的一步接在 x 后面，先保留任一性质 P 作参数，得出 P(z)。等 P 普遍化，才又读成跟随。

### 2069

推论　[`line88`](../../PhilosophyLean/FregeRussellBooks.lean#L5414)

若 y 直接通到 z，y 跟随 x，P 会遗传且在 x 的每一直接结果上成立，则 P(z)。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) (P : A → Prop) . R(y, z) ⟶ Follows(R, x, y) ⟶ Hereditary(R, P) ⟶ First(R, x, P) ⟶ P(z)
~~~

**范围**　简证把 88 的末两个条件换了顺序，先用 77 走到 y。

### 2070

推论　[`line91`](../../PhilosophyLean/FregeRussellBooks.lean#L5418)

y 直接通到 z，则 z 跟随 y。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (y, z : A) . R(y, z) ⟶ Follows(R, y, z)
~~~

**范围**　在第一层条件中直接取 z。印本 91 的字母为 x、y。

### 2071

推论　[`line92`](../../PhilosophyLean/FregeRussellBooks.lean#L5420)

y 直接通到 z 且 x＝y，则 z 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ x = y ⟶ Follows(R, x, z)
~~~

**范围**　只在出发位置替换相同者，不需要反转直接关系。

### 2072

推论　[`line96`](../../PhilosophyLean/FregeRussellBooks.lean#L5424)

由 y 直接通到 z 和 y 跟随 x，得 z 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ Follows(R, x, y) ⟶ Follows(R, x, z)
~~~

**范围**　把 line88 留下的性质遍取。第二前提是已经跟随，尚未处理从 x 本身起走的支路。

## 原号 102、105、106 对照

[《概念文字》第 71–74 页，99–108 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=83>)

> Die Ableitung von (102)

y 在始于 x 的系列中，y 到 z 还有一步。若 y 已跟随 x，可用 96。否则借 99 得同一，再用 92。两种情况下都要到达 Sxz。

### 2073

校读　[`line102`](../../PhilosophyLean/FregeRussellBooks.lean#L5428)

若 y 直接通到 z，Wxy，且并无 Sxy，则 Sxz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ Weak(R, x, y) ⟶ ¬Follows(R, x, y) ⟶ Follows(R, x, z)
~~~

**范围**　只取原 102 的同一支。印本 102 已把两支合上，无须另给非 Sxy。

### 2074

校读　[`line105`](../../PhilosophyLean/FregeRussellBooks.lean#L5432)

若 y 直接通到 z 且 Wxy，则 Sxz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ Weak(R, x, y) ⟶ Follows(R, x, z)
~~~

**范围**　这才是原 102 换字并调序后的结果。原 105 由 99 左边的条件句「若非 Sxz 则 z＝x」推出右边的 Wxz。

### 2075

校读　[`line107`](../../PhilosophyLean/FregeRussellBooks.lean#L5437)

由 Sxz 得 Wxz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z : A) . Follows(R, x, z) ⟶ Weak(R, x, z)
~~~

**范围**　原 106。印本 107 在代入它时另有一整条通到 S 的前提。

### 2076

推论　[`line108`](../../PhilosophyLean/FregeRussellBooks.lean#L5439)

从 y 到 z 的一步与 Wxy 可得 Wxz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ Weak(R, x, y) ⟶ Weak(R, x, z)
~~~

**范围**　这一处与原 108 换字相应。上条将结论中的严格跟随放宽，正适合下一步谈遗传性。

## 两条不同的 110

[《概念文字》第 74–76 页，108–114 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=86>)

印本 109 给出「属于始于 x 的系列」这一性质有遗传性。第 78 式由 77 换序，和 109 一起推出 110，将第一层条件传到 m。下面简证另走 108 的逆否。读到 124 时须回印本的 110。

### 2077

校读　[`line110`](../../PhilosophyLean/FregeRussellBooks.lean#L5446)

若 x 直接通向 z 而 z 不在始于 m 的系列中，那么 x 也不在其中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ ¬Weak(R, m, z) ⟶ ¬Weak(R, m, x)
~~~

**范围**　这是 108 的逆否。印本 110 没有这两个否定条件。

### 2078

校读　[`line111`](../../PhilosophyLean/FregeRussellBooks.lean#L5451)

若 x 到 z 有一步，Cmx 且 m 并不跟随 x，则 Wmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Comparable(R, m, x) ⟶ ¬Follows(R, x, m) ⟶ Weak(R, m, z)
~~~

**范围**　先由比较条件取得 Wmx，再往前走一步。印本 111 把从 W 开始的推进另放进比较的结论。

### 2079

推论　[`line112`](../../PhilosophyLean/FregeRussellBooks.lean#L5455)

若 x＝y，则 Wxy。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . x = y ⟶ Weak(R, x, y)
~~~

**范围**　起点本身就算在内，原 112 写作 z＝x 蕴涵 Wxz。

### 2080

校读　[`line113`](../../PhilosophyLean/FregeRussellBooks.lean#L5456)

若 x＝y，则 Wyx。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . x = y ⟶ Weak(R, y, x)
~~~

**范围**　由同一的对称性再接 112。原 113 留有从系列所属和否认跟随取得同一的完整条件。

### 2081

推论　[`line114`](../../PhilosophyLean/FregeRussellBooks.lean#L5460)

若 Wzm，则 Cmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (z, m : A) . Weak(R, z, m) ⟶ Comparable(R, m, z)
~~~

**范围**　若 m 没有跟随 z，那么两者相同，倒过来可把 z 放入始于 m 的系列。可比较尚不指定严格先后。

## 把单值条件用在第一层

[《概念文字》第 77–82 页，115–127 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=89>)

从 x 已经走到 z。若 x 还有一个直接结果 y，凭单值性可以把它放进始于 z 的系列。再传到 x 后任意的 m。这一段用到了 124。

### 2082

推论　[`line120`](../../PhilosophyLean/FregeRussellBooks.lean#L5464)

关系单值，且 x 既直接通到 z 又直接通到 y，则 z＝y。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . Unique(R) ⟶ R(x, z) ⟶ R(x, y) ⟶ z = y
~~~

**范围**　最多一个结果。没有给每个 x 安排结果。

### 2083

推论　[`line122`](../../PhilosophyLean/FregeRussellBooks.lean#L5467)

关系单值且 x 直接通到 z，则 x 的每个直接结果都在始于 z 的系列中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z : A) . Unique(R) ⟶ R(x, z) ⟶ First(R, x, Weak(R, z))
~~~

**范围**　拿任意一个结果和 z 比。原 122 仍把另一个结果写成自由位置，此处已收作全称。

### 2084

辅助引理　[`line125`](../../PhilosophyLean/FregeRussellBooks.lean#L5475)

若 x 直接通到 z，关系单值，且 Wzm 足以推出 Cmz，那么只要 m 跟随 x 就可推出 Cmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ (Weak(R, z, m) ⟶ Comparable(R, m, z)) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, z)
~~~

**范围**　短证将待代入的整个条件放到中间，原 125 把它置于最外层。实际得到 Wzm 要靠 124。

### 2085

推论　[`line126`](../../PhilosophyLean/FregeRussellBooks.lean#L5479)

若 x 直接通到 z，关系单值，且 m 跟随 x，则 Cmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, z)
~~~

**范围**　114 填上前条留出的条件。此处比较 z 和 m，不是拿 x 与 z 比。

### 2086

推论　[`line127`](../../PhilosophyLean/FregeRussellBooks.lean#L5482)

若 x 直接通到 z，关系单值，m 不跟随 z 却跟随 x，那么 Wmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ ¬Follows(R, z, m) ⟶ Follows(R, x, m) ⟶ Weak(R, m, z)
~~~

**范围**　简证把比较的否定前提移到 m 跟随 x 之前。原 127 是为接分支而改排 126 的条件。

## 把两个方向合在一个性质中

[《概念文字》第 83–86 页，128–133 式，回指第 50 页 51](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=94>)

> In Worten lautet (129) so

对固定的 m，关心 m 是否跟随 x。若跟随，用前面的论证。若不跟随，Cmx 就交出 Wmx。两路分别产生把比较传给下一项所需的结论。

### 2087

校读　[`byCases51`](../../PhilosophyLean/FregeRussellBooks.lean#L5486)

若由 a 或由非 a 各自都能得 b，则 b 成立。

~~~text
∀(a, b : Prop) . (a ⟶ b) ⟶ (¬a ⟶ b) ⟶ b
~~~

**范围**　这里借普通经典分类讨论。原 51 还带有把两支前提接到一起的中间条件，不能按这个短式反抄。

### 2088

校读　[`line128`](../../PhilosophyLean/FregeRussellBooks.lean#L5491)

若 x 直接通到 z，关系单值，m 不跟随 z，且在 m 不跟随 x 时可得 Wmz，就有 Wmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ ¬Follows(R, z, m) ⟶ (¬Follows(R, x, m) ⟶ Weak(R, m, z)) ⟶ Weak(R, m, z)
~~~

**范围**　m 跟随 x 的一支由 line127 提供。短证把另一支作为整项许可，不沿用原 128 的全部中介。

### 2089

校读　[`line130`](../../PhilosophyLean/FregeRussellBooks.lean#L5499)

若关系单值且 Cmx，则 x 的每个直接结果都同 m 可比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, m : A) . Unique(R) ⟶ Comparable(R, m, x) ⟶ First(R, x, Comparable(R, m))
~~~

**范围**　将 129 的直接结果概括。原 130 还列出把一般条件收成遗传性的步骤。

### 2090

推论　[`line131`](../../PhilosophyLean/FregeRussellBooks.lean#L5502)

若关系单值，任取 m，「可与 m 比较」这一整项性质都沿关系遗传。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Unique(R) ⟶ (∀(m : A) . Hereditary(R, Comparable(R, m)))
~~~

**范围**　没有各自把两个方向都证成遗传。由哪个方向成立可以随位置改变。

### 2091

辅助引理　[`line132`](../../PhilosophyLean/FregeRussellBooks.lean#L5506)

若关系单值，任给 m，只要已有一条从比较遗传及两项跟随得到 Cmy 的条件句，便只须两项跟随就有 Cmy。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . Unique(R) ⟶ (∀(m : A) . (Hereditary(R, Comparable(R, m)) ⟶ Follows(R, x, y) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, y)) ⟶ Follows(R, x, y) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, y))
~~~

**范围**　用 131 消去遗传前提。原 132 还保留换序前的分枝，最后在 133 才让 83 来兑现条件句。

## 如果参数 P 不能任取

[《概念文字》60–62 页，76 式，参看 109、124。以下为限制试验](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=71>)

> Erklärung der rechts stehenden Zeichenverbindung

另设 D 规定允许代入哪些性质。After 只考察 D 许可的性质。Start 再把起点计入。两个记号用普通析取表达分支。

### 2092

推论　[`keepStart`](../../PhilosophyLean/FregeRussellBooks.lean#L5538)

无论 D 取何族，属于始于 m 的受限系列这一性质仍会遗传。

~~~text
∀(A : 𝒰[u]) (D : (A → Prop) → Prop) (R : A → A → Prop) (m : A) . Hereditary(R, Start(D, R, m))
~~~

**范围**　证明遗传时只需逐一考察获准的性质。得到遗传性尚不能倒推 Start 自己获准。

### 2093

推论　[`restricted124`](../../PhilosophyLean/FregeRussellBooks.lean#L5547)

若关系单值，x 直接通到 z，D 允许始于 z 的系列，且 m 受限地跟随 x，则 m 属于始于 z 的系列。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) (D : (A → Prop) → Prop) . Unique(R) ⟶ R(x, z) ⟶ D(Start(D, R, z)) ⟶ After(D, R, x, m) ⟶ Start(D, R, z, m)
~~~

**范围**　把许可列成独立条件。这是 124 要用的代入，尚未保证 133 的比较也能代入。

### 2094

反例　[`limitedAfter`](../../PhilosophyLean/FregeRussellBooks.lean#L5570)

在指定三点模型中，b 受限地跟随 a，恰当 a 是茎点，结果同 b 取哪个点无关。

~~~text
∀(a, b : Point) . After(tests, loopOnly, a, b) ↔ a = stem
~~~

**范围**　茎点只直接通到自己。D 中一旦包含茎点就要含全域，故受限的跟随还能到两个孤点。

## 从两个起点得到传递

[《概念文字》初版第 26–32 页，1–5 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=37>)

> wenn ein Satz a gilt

以下 n 号按初版式号，读法用 Lean 里的字母。每条说列出的条件句有一项 D 推演，不预先肯定它的前件。相应的初版字母和字形转写见逐式对照。5、20 等十式另列在前面的主线上。

### 2095

概念与条件　[`n1`](../../PhilosophyLean/FregeRussellBooks.lean#L6620) · [初版式 1](../Replay-lines.md#n1)

演算 D 可证「给出 a 后，不论再给什么 b，仍得 a」。

~~~text
∀(a, b : Prop) . D(a ⟶ b ⟶ a)
~~~

**范围**　a、b 和初版的 a、b 依次相应。接受一条带条件的判断，尚未肯定其中的 a。

### 2096

概念与条件　[`n2`](../../PhilosophyLean/FregeRussellBooks.lean#L6621) · [初版式 2](../Replay-lines.md#n2)

演算 D 可证「若由 a 再给 b 能得 c，又由 a 能得 b，则给一次 a 就能得 c」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

**范围**　Lean 的 a、b、c 依次对应原页 c、b、a。同一个假定 a 承担两项工作。

### 2097

推论　[`n3`](../../PhilosophyLean/FregeRussellBooks.lean#L6622) · [初版式 3](../Replay-lines.md#n3)

演算 D 可证「给定 b 足以得 c，再给由 a、b 得 c 的规则及 a 足以得 b 的规则，便有 a 足以得 c」。

~~~text
∀(a, b, c : Prop) . D((b ⟶ c) ⟶ (a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

**范围**　第一个条件在这里暂不使用。用 1 将 2 整体放在它之下。

### 2098

推论　[`n4`](../../PhilosophyLean/FregeRussellBooks.lean#L6623) · [初版式 4](../Replay-lines.md#n4)

演算 D 可证「若从『b 则 c』可以得到『a、b 则 c』，那么有『b 则 c』与『a 则 b』就有『a 则 c』」。

~~~text
∀(a, b, c : Prop) . D(((b ⟶ c) ⟶ a ⟶ b ⟶ c) ⟶ (b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

**范围**　最前面仍是一整条带条件的规则，须由式 1 来满足，才是第 32 页的 5。

## 抽气机例中各项根据的次序

[《概念文字》初版第 33–36 页，6–11 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=45>)

> Kolben K einer Luftpumpe

一条条件句也可以整个放进下一式的条件位。书中抽气机的举例让活塞怎样走、阀门在何处各占位置。下面看同一推理如何适应先后取得的不同根据。

### 2099

推论　[`n6`](../../PhilosophyLean/FregeRussellBooks.lean#L6625) · [初版式 6](../Replay-lines.md#n6)

演算 D 可证「若 a、b 可得 c，先给 a，再由 d 足以得 b 和 d，得到 c」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ (d ⟶ b) ⟶ d ⟶ c)
~~~

**范围**　第 5 式两次出现。a 的位置在「d 则 b」外面，撤不掉这个条件。

### 2100

推论　[`n7`](../../PhilosophyLean/FregeRussellBooks.lean#L6626) · [初版式 7](../Replay-lines.md#n7)

演算 D 可证「若 a 可得 b，且 c、d 可得 a，则 c、d 可得 b」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b) ⟶ (c ⟶ d ⟶ a) ⟶ c ⟶ d ⟶ b)
~~~

**范围**　把第一条判断接在两个条件之后。原书的活塞和阀门是给条件填入的材料。

### 2101

概念与条件　[`n8`](../../PhilosophyLean/FregeRussellBooks.lean#L6627) · [初版式 8](../Replay-lines.md#n8)

演算 D 可证「若依次给出 a、b 可得 c，则依次给出 b、a 也可得 c」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c)
~~~

**范围**　这是推演的一个起点。只在同一结论前交换两个条件，不是交换条件和结论。

### 2102

推论　[`n9`](../../PhilosophyLean/FregeRussellBooks.lean#L6628) · [初版式 9](../Replay-lines.md#n9)

演算 D 可证「先由 a 能得 b，再由 b 能得 c，便有 a 能得 c」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
~~~

**范围**　5 的两个整句调换位置，各自的蕴涵方向照旧。

### 2103

推论　[`n10`](../../PhilosophyLean/FregeRussellBooks.lean#L6629) · [初版式 10](../Replay-lines.md#n10)

演算 D 可证「若凭『a、b 则 c』能得 d，那么凭『b、a 则 c』也能得 d」。

~~~text
∀(a, b, c, d : Prop) . D(((a ⟶ b ⟶ c) ⟶ d) ⟶ (b ⟶ a ⟶ c) ⟶ d)
~~~

**范围**　交换发生在供作前提的句子里面。需由交换后的句子找回原句。

### 2104

推论　[`n11`](../../PhilosophyLean/FregeRussellBooks.lean#L6630) · [初版式 11](../Replay-lines.md#n11)

演算 D 可证「若『a 则 b』是得到 c 的充分条件，则只给 b 就足以得到 c」。

~~~text
∀(a, b, c : Prop) . D(((a ⟶ b) ⟶ c) ⟶ b ⟶ c)
~~~

**范围**　先由 b 得 a 则 b。没有借机由 b 倒推出 a。

## 多重条件的局部换位

[《概念文字》初版第 37–39 页，12–17 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=48>)

> die Reihenfolge abgeändert werden kann

读各行时将最先给的条件写在左边，结论不计入条件的位置。这几步把两项的交换送进三项和四项内，后面要靠它们将可以分离的前提移到外面。

### 2105

推论　[`n12`](../../PhilosophyLean/FregeRussellBooks.lean#L6631) · [初版式 12](../Replay-lines.md#n12)

演算 D 可证「可把依次从 a、b、c 得 d 的条件句，改成依次从 a、c、b 得 d」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ a ⟶ c ⟶ b ⟶ d)
~~~

**范围**　只换最后两个。第 60 式会拿它整理全称判断的代入。

### 2106

推论　[`n13`](../../PhilosophyLean/FregeRussellBooks.lean#L6632) · [初版式 13](../Replay-lines.md#n13)

演算 D 可证「由 a、b、c 得 d 的次序可改成 c、a、b」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ c ⟶ a ⟶ b ⟶ d)
~~~

**范围**　最近于 d 的条件移到最前。第 12 式本身作为另一条 12 的材料。

### 2107

推论　[`n14`](../../PhilosophyLean/FregeRussellBooks.lean#L6633) · [初版式 14](../Replay-lines.md#n14)

演算 D 可证「从 a、b、c、d 得 e 的次序可改成 a、d、b、c」。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ a ⟶ d ⟶ b ⟶ c ⟶ e)
~~~

**范围**　外留一个 a，其余按 13 处理。末项 d 只移到第二处。

### 2108

推论　[`n15`](../../PhilosophyLean/FregeRussellBooks.lean#L6634) · [初版式 15](../Replay-lines.md#n15)

演算 D 可证「从 a、b、c、d 得 e 的次序可改成 d、a、b、c」。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ d ⟶ a ⟶ b ⟶ c ⟶ e)
~~~

**范围**　与前条不同，末项现在到了最前。第 88 式先取直接一步要用这种移法。

### 2109

推论　[`n16`](../../PhilosophyLean/FregeRussellBooks.lean#L6635) · [初版式 16](../Replay-lines.md#n16)

演算 D 可证「从 a、b、c、d 得 e 的次序可改成 a、b、d、c」。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ a ⟶ b ⟶ d ⟶ c ⟶ e)
~~~

**范围**　保留最外两个条件，只交换靠近结论的两项。

### 2110

推论　[`n17`](../../PhilosophyLean/FregeRussellBooks.lean#L6636) · [初版式 17](../Replay-lines.md#n17)

演算 D 可证「从 a、b、c 得 d 的次序可改成 b、c、a」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ b ⟶ c ⟶ a ⟶ d)
~~~

**范围**　移到最后的是原第一项。到 78 用来将跟随放在另两个条件之后。

## 把一项条件换成取得它的根据

[《概念文字》初版第 39–42 页，18–23 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=50>)

有时给出的是一条通到某个条件的规则。要把它接在前面或后面，之前的次序变换便有用。第 20 式见主线。

### 2111

推论　[`n18`](../../PhilosophyLean/FregeRussellBooks.lean#L6637) · [初版式 18](../Replay-lines.md#n18)

演算 D 可证「若 a、b 可得 c，又由 d 可得 a，按 b、d 次序即可得到 c」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (d ⟶ a) ⟶ b ⟶ d ⟶ c)
~~~

**范围**　原第一项由 d 取得，原第二项照留且先给。

### 2112

推论　[`n19`](../../PhilosophyLean/FregeRussellBooks.lean#L6638) · [初版式 19](../Replay-lines.md#n19)

演算 D 可证「若 a、b 可得 c，且 c 可得 d，则 a、b 可得 d」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (c ⟶ d) ⟶ a ⟶ b ⟶ d)
~~~

**范围**　第 7 式先收下一条单条件规则，这里先收下双条件规则。

### 2113

推论　[`n21`](../../PhilosophyLean/FregeRussellBooks.lean#L6640) · [初版式 21](../Replay-lines.md#n21)

演算 D 可证「若有『a 则 b』便可得 c，则依次有『a 则 d』『d 则 b』即可得 c」。

~~~text
∀(a, b, c, d : Prop) . D(((a ⟶ b) ⟶ c) ⟶ (a ⟶ d) ⟶ (d ⟶ b) ⟶ c)
~~~

**范围**　插入 d 分解的是取 c 所需的整条前件，不是 c 自身。

### 2114

推论　[`n22`](../../PhilosophyLean/FregeRussellBooks.lean#L6641) · [初版式 22](../Replay-lines.md#n22)

演算 D 可证「由 a、b、c、d、e 得 f 时，后三个位置可以改排成 c、e、d，前两项保留」。

~~~text
∀(a, b, c, d, e, f : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e ⟶ f) ⟶ a ⟶ b ⟶ c ⟶ e ⟶ d ⟶ f)
~~~

**范围**　这里先备一条有五个条件的换序式。字母可由复合判断来填。

### 2115

推论　[`n23`](../../PhilosophyLean/FregeRussellBooks.lean#L6642) · [初版式 23](../Replay-lines.md#n23)

演算 D 可证「若 a、b、c 可得 d，且 e 可得 a，那么 b、c、e 可得 d」。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ (e ⟶ a) ⟶ b ⟶ c ⟶ e ⟶ d)
~~~

**范围**　让用以取得 a 的 e 放到最后，其余两条件相对位置不变。

## 加进暂时用不着的条件

[《概念文字》初版第 42–43 页，24–27 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=53>)

前几步容许在条件的内部加项。末一行却要把多余的项撤掉，用的办法是把已经有推演的内容代到那个位置，再分离。

### 2116

推论　[`n24`](../../PhilosophyLean/FregeRussellBooks.lean#L6643) · [初版式 24](../Replay-lines.md#n24)

演算 D 可证「若由 a 得 b，可在 a 之后再给 c 而仍得 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ a ⟶ c ⟶ b)
~~~

**范围**　这里加在原条件的里面。第 1 式直接把条件添在整句之外。

### 2117

推论　[`n25`](../../PhilosophyLean/FregeRussellBooks.lean#L6644) · [初版式 25](../Replay-lines.md#n25)

演算 D 可证「若由 a、b 得 c，可再给 d 而仍得 c」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ b ⟶ d ⟶ c)
~~~

**范围**　保留两项再添第三项。第 111 式添入否定判断。

### 2118

推论　[`n26`](../../PhilosophyLean/FregeRussellBooks.lean#L6645) · [初版式 26](../Replay-lines.md#n26)

演算 D 可证「给出 a 以后，只要 b 就有 b」。

~~~text
∀(a, b : Prop) . D(a ⟶ b ⟶ b)
~~~

**范围**　此时还不能只把 a 擦掉。下一步须用一条已得的判断填入 a。

### 2119

推论　[`n27`](../../PhilosophyLean/FregeRussellBooks.lean#L6646) · [初版式 27](../Replay-lines.md#n27)

演算 D 可证「若 a 则 a」。

~~~text
∀(a : Prop) . D(a ⟶ a)
~~~

**范围**　书中用第 1 式带未指定的另一个字母消去外层条件。旧证把该字母也取为 a，新重演另存保留它的路径。

## 逆否和两重否定

[《概念文字》初版第 43–44 页，28–33 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=54>)

> Uebergang vom modus ponens

式 28 增加否定条件的用法。要在推论中从否定之否定回到肯定，还要等第 31 式。这里仍按 Lean 变量说，印本中一项可由整条判断填入。

### 2120

概念与条件　[`n28`](../../PhilosophyLean/FregeRussellBooks.lean#L6650) · [初版式 28](../Replay-lines.md#n28)

演算 D 可证「由 a 足以得 b，用非 b 可得非 a」。

~~~text
∀(a, b : Prop) . D((a ⟶ b) ⟶ ¬b ⟶ ¬a)
~~~

**范围**　演算将逆否列在起点。书中用活着和呼吸来说明，应用仍得另给原来的条件句。

### 2121

推论　[`n29`](../../PhilosophyLean/FregeRussellBooks.lean#L6651) · [初版式 29](../Replay-lines.md#n29)

演算 D 可证「若由 a、b 可得 c，则给出 a 和非 c 便得非 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ ¬c ⟶ ¬b)
~~~

**范围**　留住第一项，对第二项构成的条件句用逆否。

### 2122

推论　[`n30`](../../PhilosophyLean/FregeRussellBooks.lean#L6652) · [初版式 30](../Replay-lines.md#n30)

演算 D 可证「若由 a、b 可得 c，则给出 b 和非 c 便得非 a」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ b ⟶ ¬c ⟶ ¬a)
~~~

**范围**　第 10 式在前提内换了位置。没有同时把两个条件都否掉。

### 2123

概念与条件　[`n31`](../../PhilosophyLean/FregeRussellBooks.lean#L6653) · [初版式 31](../Replay-lines.md#n31)

演算 D 可证「由非非 a 得 a」。

~~~text
∀(a : Prop) . D(¬(¬a) ⟶ a)
~~~

**范围**　消去双重否定单列为规则。把双重否定加上去的方向留给 41。

### 2124

推论　[`n32`](../../PhilosophyLean/FregeRussellBooks.lean#L6654) · [初版式 32](../Replay-lines.md#n32)

演算 D 可证「凡依次给 a、b 可得非非 c 的，依次给 a、b 也可得 c」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ ¬(¬c)) ⟶ a ⟶ b ⟶ c)
~~~

**范围**　此处保留一般式。按印本特取三个位置为「非 b 则 a」、非 a、b。原页正要把这一用法接上 28。

### 2125

推论　[`n33`](../../PhilosophyLean/FregeRussellBooks.lean#L6655) · [初版式 33](../Replay-lines.md#n33)

演算 D 可证「若非 a 足以得 b，则由非 b 得 a」。

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ ¬b ⟶ a)
~~~

**范围**　先逆否会得非非 a，还须前条消去两重否定。依「或」的读法相当于调换两支。

## 阻碍出现和相斥条件

[《概念文字》初版第 45–46 页，34–40 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=56>)

> Hinderungsgrundes b

事件发生且没有阻碍时可得一个结果。从事件发生而结果未出现往回查，便用到了阻碍这一条件。再把否定放进别的条件位，推到同一句的肯定和否定一起给定的情形。

### 2126

推论　[`n34`](../../PhilosophyLean/FregeRussellBooks.lean#L6656) · [初版式 34](../Replay-lines.md#n34)

演算 D 可证「若由 a、非 b 可得 c，则由 a、非 c 可得 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ a ⟶ ¬c ⟶ b)
~~~

**范围**　将 b 看成阻碍。只有那条把无阻碍同结果联系起来的前提已给，才可以由结果缺失往回推。

### 2127

推论　[`n35`](../../PhilosophyLean/FregeRussellBooks.lean#L6657) · [初版式 35](../Replay-lines.md#n35)

演算 D 可证「若由 a、非 b 可得 c，则由非 c、a 可得 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ ¬c ⟶ a ⟶ b)
~~~

**范围**　第 34 式的两项后续条件互换。它的前提内部未换。

### 2128

推论　[`n36`](../../PhilosophyLean/FregeRussellBooks.lean#L6658) · [初版式 36](../Replay-lines.md#n36)

演算 D 可证「先给 a，若又给非 a，任一 b 都可得」。

~~~text
∀(a, b : Prop) . D(a ⟶ ¬a ⟶ b)
~~~

**范围**　看作「给了 a 就有 a 或 b」时，所谓或保留为「非 a 则 b」。

### 2129

推论　[`n37`](../../PhilosophyLean/FregeRussellBooks.lean#L6659) · [初版式 37](../Replay-lines.md#n37)

演算 D 可证「若『非 a 则 b』足以给出 c，那么仅有 a 也可得 c」。

~~~text
∀(a, b, c : Prop) . D(((¬a ⟶ b) ⟶ c) ⟶ a ⟶ c)
~~~

**范围**　由 a 提供析取整体，交给前件。没有从 a 先推出 b。

### 2130

推论　[`n38`](../../PhilosophyLean/FregeRussellBooks.lean#L6660) · [初版式 38](../Replay-lines.md#n38)

演算 D 可证「先给非 a，再给 a，仍可推出任意 b」。

~~~text
∀(a, b : Prop) . D(¬a ⟶ a ⟶ b)
~~~

**范围**　用 8 改排 36 的条件，为下一步重复使用同一假定作准备。

### 2131

推论　[`n39`](../../PhilosophyLean/FregeRussellBooks.lean#L6661) · [初版式 39](../Replay-lines.md#n39)

演算 D 可证「若由非 a 竟能得 a，则一旦给出非 a，便有任意 b」。

~~~text
∀(a, b : Prop) . D((¬a ⟶ a) ⟶ ¬a ⟶ b)
~~~

**范围**　式 2 让非 a 兼作 38 的一项和推出另一项的根据。此时仍未给出 b 本身。

### 2132

推论　[`n40`](../../PhilosophyLean/FregeRussellBooks.lean#L6662) · [初版式 40](../Replay-lines.md#n40)

演算 D 可证「给出非 a 后，若非 b 能得 b，即得 b」。

~~~text
∀(a, b : Prop) . D(¬a ⟶ (¬b ⟶ b) ⟶ b)
~~~

**范围**　外层的非 a 尚且保留。为把它撤去，第 42 式专门给了可填入的否定判断。

## 让临时条件退出

[《概念文字》初版第 47–48 页，41–46 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58>)

> zwei Fälle zu unterscheiden

第 27 式已经有从自己推出自己的判断。给整个判断加上双重否定，恰能填入 40 的一个条件。推到第 46 式时，分情形所得结论已经可以单独立住。

### 2133

概念与条件　[`n41`](../../PhilosophyLean/FregeRussellBooks.lean#L6663) · [初版式 41](../Replay-lines.md#n41)

演算 D 可证「由 a 得非非 a」。

~~~text
∀(a : Prop) . D(a ⟶ ¬(¬a))
~~~

**范围**　这是新起点，方向与 31 相反。推演记录按原书分开列出，未据今天的逻辑去合并。

### 2134

推论　[`n42`](../../PhilosophyLean/FregeRussellBooks.lean#L6664) · [初版式 42](../Replay-lines.md#n42)

演算 D 可证「『a 则 a』的双重否定」。

~~~text
∀(a : Prop) . D(¬(¬(a ⟶ a)))
~~~

**范围**　先有 27，再用 41。两个否定都管到整个条件句，并非只管其中的一次 a。

### 2135

推论　[`n43`](../../PhilosophyLean/FregeRussellBooks.lean#L6665) · [初版式 43](../Replay-lines.md#n43)

演算 D 可证「若非 a 可得 a，便可得 a」。

~~~text
∀(a : Prop) . D((¬a ⟶ a) ⟶ a)
~~~

**范围**　把 27 的否定填在 40 的首个参数，42 正好供给所需的又一重否定。这一步说明为何可以不再另给「非 a」。

### 2136

推论　[`n44`](../../PhilosophyLean/FregeRussellBooks.lean#L6666) · [初版式 44](../Replay-lines.md#n44)

演算 D 可证「若非 a 可得 b，又有 b 可得 a，就有 a」。

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ (b ⟶ a) ⟶ a)
~~~

**范围**　把从非 a 到 a 的关系在 b 处分成两步，借此使用 43。

### 2137

推论　[`n45`](../../PhilosophyLean/FregeRussellBooks.lean#L6667) · [初版式 45](../Replay-lines.md#n45)

演算 D 可证「已知 a 和非 b 可得 c，再给 a 和『c 则 b』，便得 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ a ⟶ (c ⟶ b) ⟶ b)
~~~

**范围**　原页第一个位置填整句「非 c 则 a」，其余两处依次填原页 a、c。这样原 33 就能接到开头去。

### 2138

推论　[`n46`](../../PhilosophyLean/FregeRussellBooks.lean#L6668) · [初版式 46](../Replay-lines.md#n46)

演算 D 可证「若由非 a 和由 a 都能各自得 b，则有 b」。

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ (a ⟶ b) ⟶ b)
~~~

**范围**　两支要各到同一结论。与上面的 byCases51 相比，本式更接近那个简证，条件顺序相反。

## 两支未必互斥

[《概念文字》初版第 48–50 页，47–51 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=59>)

> mehrere Fälle vorkommen

若 a 没有成立便有 b，且无论 a 或 b 都会给 c，就能断定 c。这里不要求 a 与 b 不能同时发生。末一式还允许某支多带一个条件。

### 2139

推论　[`n47`](../../PhilosophyLean/FregeRussellBooks.lean#L6669) · [初版式 47](../Replay-lines.md#n47)

演算 D 可证「若非 a 可得 b，b 可得 c，a 也可得 c，就有 c」。

~~~text
∀(a, b, c : Prop) . D((¬a ⟶ b) ⟶ (b ⟶ c) ⟶ (a ⟶ c) ⟶ c)
~~~

**范围**　先给从 b 开出的支路。第 48 页还谈到有更多选择时怎样将余下各项合起来。

### 2140

推论　[`n48`](../../PhilosophyLean/FregeRussellBooks.lean#L6670) · [初版式 48](../Replay-lines.md#n48)

演算 D 可证「若 a、非 b 可得 c，又有 c 可得 d 和 b 可得 d，便有 a 可得 d」。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ (c ⟶ d) ⟶ (b ⟶ d) ⟶ a ⟶ d)
~~~

**范围**　两支的来源仍带 a，所以合并后还得要求 a。101 将沿这个位置留下系列所属。

### 2141

推论　[`n49`](../../PhilosophyLean/FregeRussellBooks.lean#L6671) · [初版式 49](../Replay-lines.md#n49)

演算 D 可证「若非 a 可得 b，a 可得 c，b 也可得 c，就有 c」。

~~~text
∀(a, b, c : Prop) . D((¬a ⟶ b) ⟶ (a ⟶ c) ⟶ (b ⟶ c) ⟶ c)
~~~

**范围**　第 47 式的两条得 c 的规则互换位置。这使得第 17 式下一步能把析取整体向后移。

### 2142

推论　[`n50`](../../PhilosophyLean/FregeRussellBooks.lean#L6672) · [初版式 50](../Replay-lines.md#n50)

演算 D 可证「若 a 可得 b，c 可得 b，且非 a 可得 c，就有 b」。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (c ⟶ b) ⟶ (¬a ⟶ c) ⟶ b)
~~~

**范围**　在外先摆两路结论，再交代何以可以分路。原书 51 还要在一路留一个额外条件。

## 代换所及的函数位置

[《概念文字》初版第 50–51 页，52–57 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61>)

> überall statt c d setzen

第 52 式用同一和函数位置来规定代换。c 若在一句话中出现多次，按哪几处来分离函数，会决定改动哪几处。此处对项使用 Lean 的等号。

### 2143

概念与条件　[`n52`](../../PhilosophyLean/FregeRussellBooks.lean#L6679) · [初版式 52](../Replay-lines.md#n52)

演算 D 可证「若 x＝y，便可由 P(x) 推出 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(x = y ⟶ P(x) ⟶ P(y))
~~~

**范围**　起始规则并不让 P 内所有写作 x 的地方都变。由 P 的参数指出要替换的位置。

### 2144

推论　[`n53`](../../PhilosophyLean/FregeRussellBooks.lean#L6680) · [初版式 53](../Replay-lines.md#n53)

演算 D 可证「先有 P(x)，再给 x＝y，就有 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(P(x) ⟶ x = y ⟶ P(y))
~~~

**范围**　换到首项的正是下一步要用自同一填入的条件。

### 2145

概念与条件　[`n54`](../../PhilosophyLean/FregeRussellBooks.lean#L6681) · [初版式 54](../Replay-lines.md#n54)

演算 D 可证「x 等于 x 自身」。

~~~text
∀(A : 𝒰) (x : A) . D(x = x)
~~~

**范围**　原演算在别处也将这个图式用于可判断的内容。新重演保留了两种输入的差别。

### 2146

推论　[`n55`](../../PhilosophyLean/FregeRussellBooks.lean#L6682) · [初版式 55](../Replay-lines.md#n55)

演算 D 可证「由 x＝y 得 y＝x」。

~~~text
∀(A : 𝒰) (x, y : A) . D(x = y ⟶ y = x)
~~~

**范围**　取「与 x 同一」作性质，仅将左端改作 y。若两个位置都改了，所得只是 y＝y。

### 2147

推论　[`n56`](../../PhilosophyLean/FregeRussellBooks.lean#L6683) · [初版式 56](../Replay-lines.md#n56)

演算 D 可证「若由 y＝x 能把 P(y) 换作 P(x)，那么以 x＝y 作根据也可由 P(y) 得 P(x)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D((y = x ⟶ P(y) ⟶ P(x)) ⟶ x = y ⟶ P(y) ⟶ P(x))
~~~

**范围**　先用 55 颠倒两端。最外还留了一条转换规则给 52。

### 2148

推论　[`n57`](../../PhilosophyLean/FregeRussellBooks.lean#L6685) · [初版式 57](../Replay-lines.md#n57)

演算 D 可证「由 x＝y 和 P(y) 可得 P(x)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(x = y ⟶ P(y) ⟶ P(x))
~~~

**范围**　反向代换实际接起来，已无上式另列的许可前提。

## 从普遍断定取一个实例

[《概念文字》初版第 51–52 页，58–63 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=62>)

> dieser Strauss ein Vogel ist

德文字母只在凹口所管的部分起作用。把这一范围看小或看大都会换掉判断。鸵鸟的例子还要看清否定究竟加在哪里。

### 2149

概念与条件　[`n58`](../../PhilosophyLean/FregeRussellBooks.lean#L6686) · [初版式 58](../Replay-lines.md#n58)

演算 D 可证「由所有 t 都有 P，推出指定 x 有 P」。

~~~text
∀(A : 𝒰) (P : A → Prop) (x : A) . D((∀(t : A) . P(t)) ⟶ P(x))
~~~

**范围**　这是取全称实例的起点。实例在输出里仍是给定的 x。

### 2150

推论　[`n59`](../../PhilosophyLean/FregeRussellBooks.lean#L6687) · [初版式 59](../Replay-lines.md#n59)

演算 D 可证「若 x 有 Q 却没有 P，就能否定『凡有 Q 都有 P』」。

~~~text
∀(A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ ¬P(x) ⟶ ¬(∀(t : A) . Q(t) ⟶ P(t)))
~~~

**范围**　鸟而不能飞的这一个例子足够。没有推出凡鸟都不能飞。

### 2151

推论　[`n60`](../../PhilosophyLean/FregeRussellBooks.lean#L6689) · [初版式 60](../Replay-lines.md#n60)

演算 D 可证「若任一 t 有 T 再有 Q 就有 P，则依次给 Q(x)、T(x) 可得 P(x)」。

~~~text
∀(A : 𝒰) (x : A) (P, Q, T : A → Prop) . D((∀(t : A) . T(t) ⟶ Q(t) ⟶ P(t)) ⟶ Q(x) ⟶ T(x) ⟶ P(x))
~~~

**范围**　除了以 x 取实例，还将实例内的两个条件调序。

### 2152

推论　[`n61`](../../PhilosophyLean/FregeRussellBooks.lean#L6691) · [初版式 61](../Replay-lines.md#n61)

演算 D 可证「若由 P(x) 足以得 a，则从凡物都满足 P 也能得 a」。

~~~text
∀(a : Prop) (A : 𝒰) (x : A) (P : A → Prop) . D((P(x) ⟶ a) ⟶ (∀(t : A) . P(t)) ⟶ a)
~~~

**范围**　a 在这里是整项判断。原页拉丁字母 a 与凹口下的德文字母用法不同。

### 2153

推论　[`n62`](../../PhilosophyLean/FregeRussellBooks.lean#L6692) · [初版式 62](../Replay-lines.md#n62)

演算 D 可证「由 Q(x) 以及凡 Q 都是 P 可得 P(x)」。

~~~text
∀(A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ P(x))
~~~

**范围**　先取指定对象的条件，再交给全称判断。书中把它联系到小前提为单称的 Barbara。

### 2154

推论　[`n63`](../../PhilosophyLean/FregeRussellBooks.lean#L6694) · [初版式 63](../Replay-lines.md#n63)

演算 D 可证「给 Q(x) 后再添任一 a，仍能由凡 Q 是 P 得 P(x)」。

~~~text
∀(a : Prop) (A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ a ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ P(x))
~~~

**范围**　a 暂不做推理工作。第 91 式要将遗传条件留在那里以便按定义收回。

## 两个凹口是否共管一项

[《概念文字》初版第 53–54 页，64–68 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=64>)

> in zwei Gebieten vor

先留 x、y 两个不同的位置，再取它们相同的实例，最后才能概括结论。同样写一个德文字母的两处并不一定有共同的约束。第 68 式见主线。

### 2155

推论　[`n64`](../../PhilosophyLean/FregeRussellBooks.lean#L6695) · [初版式 64](../Replay-lines.md#n64)

演算 D 可证「若 T(y) 可得 Q(x)，凡 Q 又都是 P，则由 T(y) 得 P(x)」。

~~~text
∀(A : 𝒰) (x, y : A) (P, Q, T : A → Prop) . D((T(y) ⟶ Q(x)) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ T(y) ⟶ P(x))
~~~

**范围**　前件允许靠另一对象的情况建立对 x 的判断，无须假定 x＝y。

### 2156

推论　[`n65`](../../PhilosophyLean/FregeRussellBooks.lean#L6696) · [初版式 65](../Replay-lines.md#n65)

演算 D 可证「若凡 T 都是 Q，凡 Q 都是 P，则给 T(x) 可得 P(x)」。

~~~text
∀(A : 𝒰) (x : A) (P, Q, T : A → Prop) . D((∀(t : A) . T(t) ⟶ Q(t)) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ T(x) ⟶ P(x))
~~~

**范围**　在前条取 y 同 x，然后把第一项的根据换成全称判断。结论中的 x 仍未概括。

### 2157

推论　[`n66`](../../PhilosophyLean/FregeRussellBooks.lean#L6698) · [初版式 66](../Replay-lines.md#n66)

演算 D 可证「若凡 Q 都是 P，凡 T 都是 Q，则凡 T 都是 P」。

~~~text
∀(A : 𝒰) (P, Q, T : A → Prop) . D((∀(t : A) . Q(t) ⟶ P(t)) ⟶ (∀(t : A) . T(t) ⟶ Q(t)) ⟶ (∀(t : A) . T(t) ⟶ P(t)))
~~~

**范围**　两个前提不依赖 x，故可只概括结论。再用 8 排列两前提。

### 2158

推论　[`n67`](../../PhilosophyLean/FregeRussellBooks.lean#L6700) · [初版式 67](../Replay-lines.md#n67)

演算 D 可证「若给 a、b 可得一切 t 都有 P，那么给 a、b 可得 P(x)」。

~~~text
∀(a, b : Prop) (A : 𝒰) (x : A) (P : A → Prop) . D((a ⟶ b ⟶ (∀(t : A) . P(t))) ⟶ a ⟶ b ⟶ P(x))
~~~

**范围**　印本将第一项取作「全称 f 与 b 内容同一」，再给 b，末项取 f(c)。一般式须经这项代入才到第 68 式所需位置。

## 把遗传性拆开再收拢

[《概念文字》初版第 55–60 页，69–75 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=66>)

> Einiges aus einer allgemeinen Reihenlehre

记 Rxy 为从 x 直接到 y，Y(x,P) 为 x 的所有直接结果都有 P，H(P) 为 P 沿 R 遗传。读 69 先看字母管到哪里，再读 75 把展开式写回成一个记号。

### 2159

概念与条件　[`n69`](../../PhilosophyLean/FregeRussellBooks.lean#L6711) · [初版式 69](../Replay-lines.md#n69)

演算 D 可证「『每个 t 若有 P 则 Y(t,P)』与 H(P) 内容同一」。

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . D((∀(t : A) . P(t) ⟶ Y(R, t, P)) = H(R, P))
~~~

**范围**　第 55 页的规定在旧 Lean 演算里用展开后的自同一得到。新演算仍能看出左右两侧写法有别。

### 2160

推论　[`n70`](../../PhilosophyLean/FregeRussellBooks.lean#L6712) · [初版式 70](../Replay-lines.md#n70)

演算 D 可证「若 H(P)，则由 P(x) 得 Y(x,P)」。

~~~text
∀(A : 𝒰) (x : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ Y(R, x, P))
~~~

**范围**　用 68 把定义展开并取外层 x。直接结果的位置仍遍及各项。

### 2161

推论　[`n71`](../../PhilosophyLean/FregeRussellBooks.lean#L6714) · [初版式 71](../Replay-lines.md#n71)

演算 D 可证「若能从 Y(x,P)、Rxy 得 P(y)，那么有 H(P)、P(x)、Rxy 就足以得到 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((Y(R, x, P) ⟶ R(x, y) ⟶ P(y)) ⟶ H(R, P) ⟶ P(x) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　先把要用的一次实例化作为整条条件摆在外层。70 给出它要用的 Y。

### 2162

推论　[`n72`](../../PhilosophyLean/FregeRussellBooks.lean#L6716) · [初版式 72](../Replay-lines.md#n72)

演算 D 可证「从 H(P)、P(x) 和 Rxy 得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　用 58 取 y，消去上式开头那条条件。

### 2163

推论　[`n73`](../../PhilosophyLean/FregeRussellBooks.lean#L6718) · [初版式 73](../Replay-lines.md#n73)

演算 D 可证「若 H(P) 足保 P(x)，给 H(P) 及 Rxy 后可得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((H(R, P) ⟶ P(x)) ⟶ H(R, P) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　H(P) 在两处起作用。实际遗传与从遗传得出 P(x) 的规则都要给。

### 2164

推论　[`n74`](../../PhilosophyLean/FregeRussellBooks.lean#L6719) · [初版式 74](../Replay-lines.md#n74)

演算 D 可证「给 P(x)、H(P)、Rxy 可得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(P(x) ⟶ H(R, P) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　和 72 相比先给 P(x)。y 只在最里的条件句中出现，能在这里概括。

### 2165

校读　[`n75`](../../PhilosophyLean/FregeRussellBooks.lean#L6720) · [初版式 75](../Replay-lines.md#n75)

演算 D 可证「若每个 t 有 P 时其所有直接结果都有 P，则 H(P)」。

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . D((∀(t : A) . P(t) ⟶ Y(R, t, P)) ⟶ H(R, P))
~~~

**范围**　初版下枝把两凹口的字母印成与 69 相反的次序，产生一个脱出约束的位置。这里按同页上栏与代入表复原，校记另列照抄的后果。

**相关校读证明**　[Frege.outsideHollow](../companion/Frege.md#s25) · [Frege.closeBoth](../companion/Frege.md#s26)

## 从第一层走到归纳

[《概念文字》初版第 60–64 页，76–82 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=71>)

> Erklärung der rechts stehenden Zeichenverbindung

Sxy 读作 y 跟随 x。遗传是对每个对象说的，第一层只对 x 的直接结果说。由起点本身有性质到第一层有性质，中间是一个用得上的论证。

### 2166

概念与条件　[`n76`](../../PhilosophyLean/FregeRussellBooks.lean#L6722) · [初版式 76](../Replay-lines.md#n76)

演算 D 可证「『每个 P，若 H(P) 且 Y(x,P) 则 P(y)』与 Sxy 内容同一」。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y)) = S(R, x, y))
~~~

**范围**　这里新量化的是性质。定义未要求 R 单值，也不把 P(x) 当作前提。

### 2167

推论　[`n77`](../../PhilosophyLean/FregeRussellBooks.lean#L6723) · [初版式 77](../Replay-lines.md#n77)

演算 D 可证「从 Sxy、H(P)、Y(x,P) 得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ H(R, P) ⟶ Y(R, x, P) ⟶ P(y))
~~~

**范围**　指定 P 取代上式遍及的性质位置。没有让 y 落在只有直接结果的一层。

### 2168

推论　[`n78`](../../PhilosophyLean/FregeRussellBooks.lean#L6725) · [初版式 78](../Replay-lines.md#n78)

演算 D 可证「从 H(P)、Y(x,P)、Sxy 得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ Y(R, x, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　把跟随移到前两项之后。110 要先交付遗传性。

### 2169

校读　[`n79`](../../PhilosophyLean/FregeRussellBooks.lean#L6726) · [初版式 79](../Replay-lines.md#n79)

演算 D 可证「若由 H(P) 可得 Y(x,P)，那么给 H(P) 和 Sxy 即得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((H(R, P) ⟶ Y(R, x, P)) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　用 2 复用同一个遗传条件。初版左边代入表的一处字母有异，本读法依 78 与右侧 79。

### 2170

推论　[`n80`](../../PhilosophyLean/FregeRussellBooks.lean#L6727) · [初版式 80](../Replay-lines.md#n80)

演算 D 可证「若 P(x) 和 H(P) 足以取得 Y(x,P)，则由 P(x)、H(P)、Sxy 得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((P(x) ⟶ H(R, P) ⟶ Y(R, x, P)) ⟶ P(x) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　保留从起点推出全部第一层的规则。前提中的 x 与后件中的 x 相同。

### 2171

推论　[`n81`](../../PhilosophyLean/FregeRussellBooks.lean#L6729) · [初版式 81](../Replay-lines.md#n81)

演算 D 可证「从 P(x)、H(P)、Sxy 得 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(P(x) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　74 对 y 概括，补上 80 等候的规则。第 64 页解释句末印 F(x)，须按 74 看 F(y)，这才谈到每个直接结果。

**相关校读证明**　[Frege.wrongArgument](../companion/Frege.md#s27)

### 2172

推论　[`n82`](../../PhilosophyLean/FregeRussellBooks.lean#L6731) · [初版式 82](../Replay-lines.md#n82)

演算 D 可证「若 a 足以给出 P(x)，那么有 H(P)、a 和 Sxy 就有 P(y)」。

~~~text
∀(a : Prop) (A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((a ⟶ P(x)) ⟶ H(R, P) ⟶ a ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　第 83 式将 P 取成一个复合条件。旧短证的 line82 只是取得这个复合条件要用的 36。

## 为给跟随再添一步整理条件

[《概念文字》初版第 65–67 页，84–88 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=76>)

已知 y 跟随 x，再给出 y 直接通到 z。最后想说 z 也跟随 x，须把定义中的任意性质 P 传到 z，再把 P 概括。

### 2173

推论　[`n84`](../../PhilosophyLean/FregeRussellBooks.lean#L6734) · [初版式 84](../Replay-lines.md#n84)

演算 D 可证「若 H(P)、P(x)、Sxy，则 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　由 81 调换头两个条件，使 97 的遗传结论能直接填入开头。

### 2174

推论　[`n85`](../../PhilosophyLean/FregeRussellBooks.lean#L6738) · [初版式 85](../Replay-lines.md#n85)

演算 D 可证「若 Sxy、Y(x,P)、H(P)，则 P(y)」。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ P(y))
~~~

**范围**　保留第一项，交换 77 的后两项。末段「H(P) 则 P(y)」可以整个拿去使用。

### 2175

推论　[`n86`](../../PhilosophyLean/FregeRussellBooks.lean#L6739) · [初版式 86](../Replay-lines.md#n86)

演算 D 可证「若由『H(P) 则 P(y)』、H(P) 及 Ryz 可得 P(z)，则由 Sxy、Y(x,P)、H(P) 及 Ryz 也可得 P(z)」。

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(((H(R, P) ⟶ P(y)) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z)) ⟶ S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z))
~~~

**范围**　留给 73 的是整条最外条件。85 的结尾正好供给里面那一项条件句。

### 2176

推论　[`n87`](../../PhilosophyLean/FregeRussellBooks.lean#L6741) · [初版式 87](../Replay-lines.md#n87)

演算 D 可证「由 Sxy、Y(x,P)、H(P)、Ryz 可得 P(z)」。

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z))
~~~

**范围**　将 73 的两个对象位置换成 y、z 后分离。先到 y，再把同一性质送到 z。

### 2177

推论　[`n88`](../../PhilosophyLean/FregeRussellBooks.lean#L6742) · [初版式 88](../Replay-lines.md#n88)

演算 D 可证「由 Ryz、Sxy、Y(x,P)、H(P) 可得 P(z)」。

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(R(y, z) ⟶ S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ P(z))
~~~

**范围**　把直接一步提到最前。前两项从此都不含 P，可对留下的部分概括。

## 从直接一步到关系中的跟随

[《概念文字》初版第 68–69 页，89–92 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=79>)

> In Bezug auf die Höhlung

从对任一性质成立的条件回到 S，要用到 76 中内容同一的另一个方向。第 91 式只需关心第一层，92 还要把同一项的两个名字换开。

### 2178

推论　[`n89`](../../PhilosophyLean/FregeRussellBooks.lean#L6743) · [初版式 89](../Replay-lines.md#n89)

演算 D 可证「若任一 P 在 H(P)、Y(x,P) 下给出 P(y)，就有 Sxy」。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y)) ⟶ S(R, x, y))
~~~

**范围**　76 的展开式整个放在最外层作根据。取同一的代换规则，这里换入的是判断的内容。

### 2179

推论　[`n90`](../../PhilosophyLean/FregeRussellBooks.lean#L6745) · [初版式 90](../Replay-lines.md#n90)

演算 D 可证「若 a 足以保证每一性质 P 在 H(P)、Y(x,P) 两条件下都有 P(y)，则 a 足以得到 Sxy」。

~~~text
∀(a : Prop) (A : 𝒰) (x, y : A) (R : A → A → Prop) . D((a ⟶ (∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y))) ⟶ a ⟶ S(R, x, y))
~~~

**范围**　由 5 接续 89。下面给 a 一个直接关系，稍后会给它一整条全称句。

### 2180

推论　[`n91`](../../PhilosophyLean/FregeRussellBooks.lean#L6746) · [初版式 91](../Replay-lines.md#n91)

演算 D 可证「从 Rxy 即可得 Sxy」。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(R(x, y) ⟶ S(R, x, y))
~~~

**范围**　对 63 的实例只在首条件后概括。即使遗传性暂时不用，条件位置仍留在定义要求的地方。

### 2181

推论　[`n92`](../../PhilosophyLean/FregeRussellBooks.lean#L6748) · [初版式 92](../Replay-lines.md#n92)

演算 D 可证「由 x＝z 及 Rxy 得 Szy」。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(x = z ⟶ R(x, y) ⟶ S(R, z, y))
~~~

**范围**　保留 Rxy，换掉从中得出的跟随的起点。z 与 x 的同一不要求 y 与它们相同。

## 从直接延长到传递

[《概念文字》初版第 70–71 页，93–98 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=81>)

88 的末尾先给第一层，后给遗传性。76 却先列遗传性。要把前面取得的任意 P 的结论写回 S，就要在量词内把这两项排好。96 见主线。

### 2182

推论　[`n93`](../../PhilosophyLean/FregeRussellBooks.lean#L6750) · [初版式 93](../Replay-lines.md#n93)

演算 D 可证「若对每个 P 由 Y(x,P)、H(P) 能得 P(y)，则有 Sxy」。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . Y(R, x, P) ⟶ H(R, P) ⟶ P(y)) ⟶ S(R, x, y))
~~~

**范围**　式 60 的实例让两条件可以互换。概括的对象是 P，所给的全称判断仍作前提。

### 2183

推论　[`n94`](../../PhilosophyLean/FregeRussellBooks.lean#L6752) · [初版式 94](../Replay-lines.md#n94)

演算 D 可证「若由 Ryz、Sxy 能证每个 P 在 Y(x,P)、H(P) 下都有 P(z)，则由 Ryz、Sxy 便有 Sxz」。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D((R(y, z) ⟶ S(R, x, y) ⟶ (∀(P : A → Prop) . Y(R, x, P) ⟶ H(R, P) ⟶ P(z))) ⟶ R(y, z) ⟶ S(R, x, y) ⟶ S(R, x, z))
~~~

**范围**　先用 93 确认转换规则。留给 88 的部分整体仍是一项条件。

### 2184

推论　[`n95`](../../PhilosophyLean/FregeRussellBooks.lean#L6754) · [初版式 95](../Replay-lines.md#n95)

演算 D 可证「给 Ryz、Sxy 就有 Sxz」。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(R(y, z) ⟶ S(R, x, y) ⟶ S(R, x, z))
~~~

**范围**　把 88 中的 P 在两层条件之内概括。96 随后只换最外两项的次序。

### 2185

推论　[`n97`](../../PhilosophyLean/FregeRussellBooks.lean#L6756) · [初版式 97](../Replay-lines.md#n97)

演算 D 可证「固定 x，性质『跟随 x』本身沿 R 遗传」。

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(H(R, S(R, x)))
~~~

**范围**　用 96 先概括输出再概括输入，交给 75。此处把二元关系留一个位置开着当作性质。

### 2186

推论　[`n98`](../../PhilosophyLean/FregeRussellBooks.lean#L6757) · [初版式 98](../Replay-lines.md#n98)

演算 D 可证「若 y 跟随 x，z 跟随 y，便有 z 跟随 x」。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(S(R, x, y) ⟶ S(R, y, z) ⟶ S(R, x, z))
~~~

**范围**　84 的 P 取成「跟随 x」，遗传靠 97。此处关系还可以分枝。

## 已在一列中再前进一步

[《概念文字》初版第 71–73 页，99–104 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82>)

> mit x anfangenden f-Reihe

W(x,z) 把起点也计入。推出下一项跟随 x 要分别检查 z 与 x 同一和 z 已跟随 x 两种根据。等式两侧在第 100 与 104 式的先后次序会影响接下来的代入。

### 2187

概念与条件　[`n99`](../../PhilosophyLean/FregeRussellBooks.lean#L6763) · [初版式 99](../Replay-lines.md#n99)

演算 D 可证「『若 z 没有跟随 x，则 z＝x』与 Wxz 内容同一」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((¬S(R, x, z) ⟶ z = x) = W(R, x, z))
~~~

**范围**　等号左边先写末项。若 z 已跟随 x，这个规定不会再要求两项相异。

### 2188

推论　[`n100`](../../PhilosophyLean/FregeRussellBooks.lean#L6764) · [初版式 100](../Replay-lines.md#n100)

演算 D 可证「由 Wxz 和非 Sxz 得 z＝x」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ ¬S(R, x, z) ⟶ z = x)
~~~

**范围**　用 57 从缩写回到展开的条件句，再看其中的后件。

### 2189

推论　[`n101`](../../PhilosophyLean/FregeRussellBooks.lean#L6765) · [初版式 101](../Replay-lines.md#n101)

演算 D 可证「若在 z＝x 和 Sxz 两种前提下，给 Rzv 均可得 Sxv，则由 Wxz、Rzv 就有 Sxv」。

~~~text
∀(A : 𝒰) (x, z, v : A) (R : A → A → Prop) . D((z = x ⟶ R(z, v) ⟶ S(R, x, v)) ⟶ (S(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v)) ⟶ W(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v))
~~~

**范围**　两项规则都列出，先给同一的一支。第 48 式在这里用 100 将两路合并。

### 2190

推论　[`n102`](../../PhilosophyLean/FregeRussellBooks.lean#L6767) · [初版式 102](../Replay-lines.md#n102)

演算 D 可证「从 Wxz、Rzv 得 Sxv」。

~~~text
∀(A : 𝒰) (x, z, v : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v))
~~~

**范围**　印本双冒号留下两次分离，依次填 92、96。旧简证 line102 只处理否定 Sxz 之后的同一分支。

### 2191

推论　[`n103`](../../PhilosophyLean/FregeRussellBooks.lean#L6768) · [初版式 103](../Replay-lines.md#n103)

演算 D 可证「若可由 z＝x 得 x＝z，那么给 Wxz 和非 Sxz 就有 x＝z」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((z = x ⟶ x = z) ⟶ W(R, x, z) ⟶ ¬S(R, x, z) ⟶ x = z)
~~~

**范围**　把等号倒置所需的条件本身单列，等待 55。

### 2192

推论　[`n104`](../../PhilosophyLean/FregeRussellBooks.lean#L6769) · [初版式 104](../Replay-lines.md#n104)

演算 D 可证「由 Wxz 和非 Sxz 得 x＝z」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ ¬S(R, x, z) ⟶ x = z)
~~~

**范围**　同一性的对称性已填入。其中的 x 和 z 到 114 将交换角色。

## 把系列的成员继续送进系列

[《概念文字》初版第 73–74 页，105–109 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=84>)

> Was in der f-Reihe auf x folgt

由跟随后还得回到 W，109 才能将 W 本身记为遗传性质。107 里取 z 作起点，y、v 是一步关系的两端。

### 2193

推论　[`n105`](../../PhilosophyLean/FregeRussellBooks.lean#L6770) · [初版式 105](../Replay-lines.md#n105)

演算 D 可证「若由非 Sxz 可得 z＝x，就有 Wxz」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((¬S(R, x, z) ⟶ z = x) ⟶ W(R, x, z))
~~~

**范围**　和 100 用同一个定义，方向倒过来。短证中同号的名字执行的是别一步。

### 2194

推论　[`n106`](../../PhilosophyLean/FregeRussellBooks.lean#L6771) · [初版式 106](../Replay-lines.md#n106)

演算 D 可证「有 Sxz 就有 Wxz」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(S(R, x, z) ⟶ W(R, x, z))
~~~

**范围**　37 让 105 的最外前提可由 Sxz 给出。没有借来「同一者绝不跟随自己」。

### 2195

校读　[`n107`](../../PhilosophyLean/FregeRussellBooks.lean#L6772) · [初版式 107](../Replay-lines.md#n107)

演算 D 可证「若 Wzy、Ryv 能得 Szv，那么同样两项也可得 Wzv」。

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D((W(R, z, y) ⟶ R(y, v) ⟶ S(R, z, v)) ⟶ W(R, z, y) ⟶ R(y, v) ⟶ W(R, z, v))
~~~

**范围**　第 74 页开头所用的 106 实例有一端印成 y，按代换栏与本式两端都应为 v。换成不同末项另有反例。

**相关校读证明**　[Frege.mismatchedEndpoint](../companion/Frege.md#s28)

### 2196

推论　[`n108`](../../PhilosophyLean/FregeRussellBooks.lean#L6774) · [初版式 108](../Replay-lines.md#n108)

演算 D 可证「由 Wzy 和 Ryv 得 Wzv」。

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D(W(R, z, y) ⟶ R(y, v) ⟶ W(R, z, v))
~~~

**范围**　用 102 补上前一行所需的跟随，所得是含起点的系列对每次直接步进封闭。

## 两种通到比较的办法

[《概念文字》初版第 75–76 页，110–114 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=86>)

> Ableitung von (111) in Worten

C(m,t) 缩写「若 m 不跟随 t，则 Wmt」。要把 t 与 m 联系起来，可以先让 t 在始于 m 的系列内，也可以先让 m 在始于 t 的系列内。两路所用的同一式方向不同。

### 2197

推论　[`n110`](../../PhilosophyLean/FregeRussellBooks.lean#L6776) · [初版式 110](../Replay-lines.md#n110)

演算 D 可证「若 y 的每个直接结果都在始于 x 的系列内，而 m 跟随 y，则 m 也在始于 x 的系列内」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(Y(R, y, W(R, x)) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

**范围**　把 109 送进 78。两个起点 x、y 无须相同。原号在第 124 式不可少。

### 2198

推论　[`n111`](../../PhilosophyLean/FregeRussellBooks.lean#L6777) · [初版式 111](../Replay-lines.md#n111)

演算 D 可证「若 Wzy、Ryv，再给非 Svz，便有 Wzv」。

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D(W(R, z, y) ⟶ R(y, v) ⟶ ¬S(R, v, z) ⟶ W(R, z, v))
~~~

**范围**　在 108 末尾插入一个条件，把「不跟随」看作前件，正合 C(z,v) 的写法。

### 2199

推论　[`n112`](../../PhilosophyLean/FregeRussellBooks.lean#L6778) · [初版式 112](../Replay-lines.md#n112)

演算 D 可证「由 z＝x 得 Wxz」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(z = x ⟶ W(R, x, z))
~~~

**范围**　即使没有一步可走，起点仍可收入。这里只用 11 和 105。

### 2200

推论　[`n113`](../../PhilosophyLean/FregeRussellBooks.lean#L6779) · [初版式 113](../Replay-lines.md#n113)

演算 D 可证「若从 Wzx、非 Szx 能得 z＝x，则从 Wzx、非 Szx 也能得 Wxz」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((W(R, z, x) ⟶ ¬S(R, z, x) ⟶ z = x) ⟶ W(R, z, x) ⟶ ¬S(R, z, x) ⟶ W(R, x, z))
~~~

**范围**　用 112 接上同一的结论。最外条件不是单独的一道等式。

### 2201

推论　[`n114`](../../PhilosophyLean/FregeRussellBooks.lean#L6781) · [初版式 114](../Replay-lines.md#n114)

演算 D 可证「若 Wzx，则 C(x,z)」。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, z, x) ⟶ C(R, x, z))
~~~

**范围**　以 104 给出 113 要的等式。若 x 不跟随 z，就有 z 在始于 x 的系列中。

## 先定结果，再定输入

[《概念文字》初版第 77–78 页，115–120 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=88>)

> das Verfahren f ist eindeutig

U(R) 说每次至多有一个结果。定义先量化一个可能的结果 e，再量化输入 d，最后量化同一输入的另一结果。用 116、118、120 逐次看得见每次取的项。

### 2202

概念与条件　[`n115`](../../PhilosophyLean/FregeRussellBooks.lean#L6787) · [初版式 115](../Replay-lines.md#n115)

演算 D 可证「『任取 e、d，若 Rde，则任一满足 Rdt 的 t 都同于 e』与 U(R) 内容同一」。

~~~text
∀(A : 𝒰) (R : A → A → Prop) . D((∀(e, d : A) . R(d, e) ⟶ (∀(t : A) . R(d, t) ⟶ t = e)) = U(R))
~~~

**范围**　这里没有存在量词保障每个 d 都有结果。把 e 和 d 的量化次序保留到推演里。

**相关校读证明**　[Frege.noneOut](../companion/Frege.md#s30)

### 2203

推论　[`n116`](../../PhilosophyLean/FregeRussellBooks.lean#L6788) · [初版式 116](../Replay-lines.md#n116)

演算 D 可证「若 U(R)，则任意 d 只要直接通到 x，它的一切直接结果都同于 x」。

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(U(R) ⟶ (∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)))
~~~

**范围**　先固定输出 x，输入仍遍取。要靠 68 由定义取出这层。

### 2204

推论　[`n117`](../../PhilosophyLean/FregeRussellBooks.lean#L6790) · [初版式 117](../Replay-lines.md#n117)

演算 D 可以证明如下条件句。固定 x，假定能由「任给 d，若 d 与 x 有关系 R，则 d 的所有 R 结果都等于 x」取得它在 y 上的实例。在这项假定下，若 R 单值且 y 与 x 有关系 R，便可断定 y 的所有 R 结果都等于 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(((∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x)) ⟶ U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

**范围**　从全称到 y 这一整步留作最外条件。还未挑出第二个输出。

### 2205

推论　[`n118`](../../PhilosophyLean/FregeRussellBooks.lean#L6793) · [初版式 118](../Replay-lines.md#n118)

演算 D 可证「若 U(R) 且 Ryx，则任一满足 Ryt 的 t 都等于 x」。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

**范围**　用 58 取得 y 的实例。给了一个结果 x 才有这个结论。

### 2206

推论　[`n119`](../../PhilosophyLean/FregeRussellBooks.lean#L6795) · [初版式 119](../Replay-lines.md#n119)

演算 D 可证「若由 y 的所有结果都同于 x 能推得『Ryv 则 v＝x』，那么凭 U(R)、Ryx、Ryv 便有 v＝x」。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(((∀(t : A) . R(y, t) ⟶ t = x) ⟶ R(y, v) ⟶ v = x) ⟶ U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ v = x)
~~~

**范围**　剩下的一次全称实例也单列。v 对应纸面的拉丁 a，须同德文字母区分。

### 2207

推论　[`n120`](../../PhilosophyLean/FregeRussellBooks.lean#L6797) · [初版式 120](../Replay-lines.md#n120)

演算 D 可证「若 U(R)、Ryx、Ryv，则 v＝x」。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ v = x)
~~~

**范围**　用 58 取得另一个输出 v。两次直接关系都从 y 出发。

## 沿同一输入的一切输出传到 m

[《概念文字》初版第 79–81 页，121–126 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=90>)

有了一个确定的输出 x，单值性给出其他输出都等于它。再用 110 从所有这样的输出走到任一跟随输入的 m。124 见主线。

### 2208

推论　[`n121`](../../PhilosophyLean/FregeRussellBooks.lean#L6799) · [初版式 121](../Replay-lines.md#n121)

演算 D 可证「若由 v＝x 能得 Wxv，则在 U(R)、Ryx、Ryv 下可得 Wxv」。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D((v = x ⟶ W(R, x, v)) ⟶ U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ W(R, x, v))
~~~

**范围**　先用 20 将第 120 式的末项改成所需的系列判断。待用的规则仍是前提。

### 2209

推论　[`n122`](../../PhilosophyLean/FregeRussellBooks.lean#L6801) · [初版式 122](../Replay-lines.md#n122)

演算 D 可证「若 U(R)、Ryx、Ryv，则 Wxv」。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ W(R, x, v))
~~~

**范围**　112 兑现同一者在系列内。这里至少给出一个结果 x，v 则准备普遍化。

### 2210

推论　[`n123`](../../PhilosophyLean/FregeRussellBooks.lean#L6802) · [初版式 123](../Replay-lines.md#n123)

演算 D 可证「若由 y 的直接结果全在始于 x 的系列中和 Sym 可得 Wxm，则由 U(R)、Ryx、Sym 可得 Wxm」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((Y(R, y, W(R, x)) ⟶ S(R, y, m) ⟶ W(R, x, m)) ⟶ U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

**范围**　对 122 的 v 在两个前提之下概括。此时最外的条件正是 110。

### 2211

校读　[`n125`](../../PhilosophyLean/FregeRussellBooks.lean#L6805) · [初版式 125](../Replay-lines.md#n125)

演算 D 可证「若 Wxm 足以给 C(m,x)，则在 U(R)、Ryx、Sym 下有 C(m,x)」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((W(R, x, m) ⟶ C(R, m, x)) ⟶ U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ C(R, m, x))
~~~

**范围**　第 81 页单值记号里一处留白。同页代换栏及 124、126 支持补回同一个输出位置。这里仍须 114。

### 2212

推论　[`n126`](../../PhilosophyLean/FregeRussellBooks.lean#L6807) · [初版式 126](../Replay-lines.md#n126)

演算 D 可证「若 U(R)、Ryx、Sym，则 C(m,x)」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ C(R, m, x))
~~~

**范围**　由 114 补齐第 125 式。m 跟随 y 足以同 y 的直接结果 x 比较。

## 对整个比较性质用归纳

[《概念文字》初版第 82–87 页，127–133 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=93>)

> geht in der f-Reihe dem m vorher

要把「能与 m 比较」沿直接步进传送，先要处理 m 跟随 y 的一路，再处理 y 属于始于 m 的系列的一路。129、133 见主线，初版 133 的解释续到 87 页。

### 2213

推论　[`n127`](../../PhilosophyLean/FregeRussellBooks.lean#L6808) · [初版式 127](../Replay-lines.md#n127)

演算 D 可证「若 U(R)、Sym、Ryx，则 C(m,x)」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ S(R, y, m) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**范围**　比 126 先给 m 对 y 的跟随，后给 y 的直接结果。这一次序使第 51 式可用。

### 2214

推论　[`n128`](../../PhilosophyLean/FregeRussellBooks.lean#L6809) · [初版式 128](../Replay-lines.md#n128)

演算 D 可证「若 Wmy、Ryx 足以得 C(m,x)，则由 U(R)、C(m,y)、Ryx 便可得 C(m,x)」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((W(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x)) ⟶ U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**范围**　127 解决 m 跟随 y 的情形。另一种情形还得由 111 保证，方能得到 129。

### 2215

推论　[`n130`](../../PhilosophyLean/FregeRussellBooks.lean#L6812) · [初版式 130](../Replay-lines.md#n130)

演算 D 可证「若从『每个 y 一有 C(m,y) 便使所有直接结果有这一性质』可收成 C(m,·) 遗传，则单值性足以得此遗传」。

~~~text
∀(A : 𝒰) (m : A) (R : A → A → Prop) . D(((∀(y : A) . C(R, m, y) ⟶ Y(R, y, C(R, m))) ⟶ H(R, C(R, m))) ⟶ U(R) ⟶ H(R, C(R, m)))
~~~

**范围**　对 129 的 x、y 先后概括。最外层是 75 在这个复合性质上的用法。

### 2216

推论　[`n131`](../../PhilosophyLean/FregeRussellBooks.lean#L6814) · [初版式 131](../Replay-lines.md#n131)

演算 D 可证「若 R 单值，则固定 m 后『同 m 可比较』沿 R 遗传」。

~~~text
∀(A : 𝒰) (m : A) (R : A → A → Prop) . D(U(R) ⟶ H(R, C(R, m)))
~~~

**范围**　把 75 交给上式。传递的是整个条件句，不能由此把析取两支拆成各自遗传。

### 2217

推论　[`n132`](../../PhilosophyLean/FregeRussellBooks.lean#L6815) · [初版式 132](../Replay-lines.md#n132)

演算 D 可证「若 C(m,·) 遗传加上 Sxm、Sxy 足保 C(m,y)，则单值性加上 Sxm、Sxy 也足保 C(m,y)」。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((H(R, C(R, m)) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y)) ⟶ U(R) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y))
~~~

**范围**　131 把遗传性追到单值。第 133 式还需把 83 的两个性质位置填上不同方向的系列关系。

## 四个定义的两套写法

[《概念文字》式 69、76、99、115，第 55、60、71、77 页。对照《算术基础》§§79–81](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=66>)

> Einiges aus einer allgemeinen Reihenlehre

早期四条在式子里保留了取对象、取性质与代入条件的次序。若要在后面数列的证明中使用，须将每条同库里另一份文字定义对上。

### 2218

辅助引理　[`inheritanceOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L6823)

H(R,P) 恰当 P 沿 R 遗传。

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . H(R, P) ↔ Hereditary(R, P)
~~~

**范围**　先给前一项有 P 再给后项，或先给两项再给前提，判断同样适用。

### 2219

辅助引理　[`strictOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L6825)

S(R,x,y) 恰当 y 在 R 列中跟随 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . S(R, x, y) ↔ Follows(R, x, y)
~~~

**范围**　两边都要每一个遗传且为 x 的所有直接后项所有的性质也归于 y。一个先给遗传，另一个先给起步。

### 2220

辅助引理　[`singleOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L6828)

U(R) 恰当一个输入的任意两个输出相同。

~~~text
∀(A : 𝒰) (R : A → A → Prop) . U(R) ↔ Unique(R)
~~~

**范围**　取字母的顺序改变，仍允许没有输出。这里不要求反向单值。

### 2221

辅助引理　[`includeOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L6830)

W(R,x,y) 恰当 y 是 x 本身或跟随 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . W(R, x, y) ↔ Reach(R, x, y)
~~~

**范围**　早期写法用「若不跟随便同一」。转成析取用到经典逻辑。与严格跟随在有环时可重合。

## 等数关系的复合

[《算术基础》§§72–73，第 84–86 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_85>)

> beiderseits eindeutig zuordnet

任取两个概念，只对落在它们下面的对象要求两边都覆盖且都单值。用于连通三组对象的中间概念也须保持相同。

### 2222

辅助引理　[`reflMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L6868)

每个概念与自己等数。

~~~text
∀(A : 𝒰) (F : A → Prop) . Equinumerous(F, F)
~~~

**范围**　把各项配给它自身。空概念也适用。

### 2223

辅助引理　[`symmMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L6870)

F 与 G 等数，就有 G 与 F 等数。

~~~text
∀(A : 𝒰) (F, G : A → Prop) . Equinumerous(F, G) ⟶ Equinumerous(G, F)
~~~

**范围**　换两端后要用到原来相反一侧的唯一性。

### 2224

辅助引理　[`chainMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L6872)

F 与 G 等数、G 与 T 等数，就有 F 与 T 等数。

~~~text
∀(A : 𝒰) (F, G, T : A → Prop) . Equinumerous(F, G) ⟶ Equinumerous(G, T) ⟶ Equinumerous(F, T)
~~~

**范围**　以同一个 G 项作中介，先后两次匹配合成第三次。这里只说有匹配。

### 2225

辅助引理　[`transportSwap`](../../PhilosophyLean/FregeRussellBooks.lean#L6880)

在判断 F 前先将 a、b 两物互换，所得概念仍与 F 等数。

~~~text
∀(A : 𝒰) (a, b : A) (F : A → Prop) . Equinumerous(λ(t : A) . F(swap(a, b, t)), F)
~~~

**范围**　同一次交换再做一遍就恢复原状。等数允许 F 原来只收其中一个。

## 给数外延编号的起点、步进与归纳

[§68，第 80 页。对照 §83，关于自然数列](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_80>)

> gleichzahlig dem Begriffe

以下给外延试配一条列。额外给起点、步进的单射性与不回起点，还给全域归纳。能不能在一列里读尽所有概念的数取决于这些条件。

### 2226

辅助引理　[`posInj`](../../PhilosophyLean/FregeRussellBooks.lean#L6929)

从起点走 m 次和走 n 次若到达同一点，则 m＝n。

~~~text
∀(A : 𝒰) (L : Ray(A)) (m, n : ℕ) . pos(L, m) = pos(L, n) ⟶ m = n
~~~

**范围**　一起后退。只剩一边还走过步时，起点不在步进像内这一条才派上用场。

### 2227

辅助引理　[`posOnto`](../../PhilosophyLean/FregeRussellBooks.lean#L6940)

每个对象都有某个从起点走有限步能到达的序号。

~~~text
∀(A : 𝒰) (L : Ray(A)) (a : A) . ∃(n : ℕ) . pos(L, n) = a
~~~

**范围**　取「有这样的步数」作归纳性质。没有穷尽要求就可能另有一列。

### 2228

辅助引理　[`atIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L6983)

在第 k 处读到 F，当且仅当使 F 成立的序号同第 k 号样本等数。

~~~text
∀(A : 𝒰) (L : Ray(A)) (k : ℕ) (F : A → Prop) . read(L, pos(L, k), F) ↔ Equinumerous(pull(L, F), model(k))
~~~

**范围**　零号样本是全列，n＋1 号才是 n 项的段。靠前两步把对象间的配对来回搬到序号间。

## 全列和有限段的编号

[§68，兼看 §§82–86。等数类的具体解释](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_80>)

> gleichzahlig dem Begriffe

在自然数模型中把小于 n 的项记作第 n 个有限段，无穷样本取整个自然数域。要将编号坐实，须证样本足够并彼此不同。

### 2229

辅助引理　[`deleteTop`](../../PhilosophyLean/FregeRussellBooks.lean#L6992)

从小于 n＋1 的段删去 n，留下小于 n 的段。

~~~text
∀(n : ℕ) . without(cut(n + 1), n) = cut(n)
~~~

**范围**　位置由零起，删的是末项。

### 2230

辅助引理　[`noEmpty`](../../PhilosophyLean/FregeRussellBooks.lean#L6998)

若 G 收一个给定的 x，就不能同零项段等数。

~~~text
∀(G : ℕ → Prop) (x : ℕ) . G(x) ⟶ ¬Equinumerous(cut(0), G)
~~~

**范围**　从 G 那边要求给 x 找伙伴即可。只需一项。

### 2231

辅助引理　[`distinctCuts`](../../PhilosophyLean/FregeRussellBooks.lean#L7003)

第 m 个与第 n 个有限段若等数，则 m＝n。

~~~text
∀(m, n : ℕ) . Equinumerous(cut(m), cut(n)) ⟶ m = n
~~~

**范围**　用配对同时消去两边各一项，递归到一边已空的情形。等数本身没有要求照序配。

### 2232

辅助引理　[`wholeMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L7018)

自然数性质 F 若没有上界，就同全体自然数等数。

~~~text
∀(F : ℕ → Prop) . Unbounded(F) ⟶ Equinumerous(F, full)
~~~

**范围**　逐个取下一项列尽 F。只适用于在自然数域中取的子集。

### 2233

辅助引理　[`infiniteNotCut`](../../PhilosophyLean/FregeRussellBooks.lean#L7021)

没有一个有限段与整个自然数域等数。

~~~text
∀(n : ℕ) . ¬Equinumerous(cut(n), full)
~~~

**范围**　即便允许重排也不能给出所需的双向覆盖。和「第 n 段少了 n」这句包含判断有区别。

### 2234

辅助引理　[`boundedCut`](../../PhilosophyLean/FregeRussellBooks.lean#L7038)

若 F 的项全小于 n，则有一个有限段与 F 等数。

~~~text
∀(F : ℕ → Prop) (n : ℕ) . (∀(x : ℕ) . F(x) ⟶ x < n) ⟶ (∃(k : ℕ) . Equinumerous(F, cut(k)))
~~~

**范围**　逐个考察是否保留最后一项，所得段的长度不必等于给定上界。

## 读出外延与多一个起点

[§107，第 117 页及 §68 注 88](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=140>)

> kein entscheidendes Gewicht

在列上把一处所代表的外延读成「与这处所配的段等数的诸概念」。试问一次成员判断能否认出整个数外延，再看若取消列的穷尽性会发生什么。

### 2235

辅助引理　[`member`](../../PhilosophyLean/FregeRussellBooks.lean#L7077)

位置 x 所读出的外延等于 F 的数外延，恰当这处收 F。

~~~text
∀(A : 𝒰) (L : Ray(A)) (F : A → Prop) (x : A) . read(L, x) = numberExtension(F) ↔ read(L, x, F)
~~~

**范围**　只对给定读法成立。任意外延含有 F 尚不足以使它等于 F 的整个等数类。

### 2236

反例　[`twoStarts`](../../PhilosophyLean/FregeRussellBooks.lean#L7146)

在自然数与布尔值组成的两轨上，只将数加一便是单射，走不到第一轨起点。无论从何处起步也不能经至少一步到达第二轨起点。

~~~text
(∀(x, y : ℕ × 𝔹) . tracks(x) = tracks(y) ⟶ x = y) ∧ (∀(x : ℕ × 𝔹) . tracks(x) ≠ ⟨0, false⟩) ∧ (∀(b : ℕ × 𝔹) . ¬Follows(λ(i, j : ℕ × 𝔹) . tracks(i) = j, b, ⟨0, true⟩))
~~~

**范围**　把「走不到第一起点」保留下来，仍可有别的起点。严格跟随在此不允许原地不动充数。

## 分数相等的乘法判准

[§104，第 114–115 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> bei der Definition der Brüche

在新数词间的相等式出现之前，先给一个只用原有乘法便能判断的内容。分子是第一项，分母比第二项多一。

### 2237

辅助引理　[`sameImage`](../../PhilosophyLean/FregeRussellBooks.lean#L7193)

两个分数的等比类相同，恰在两个交叉乘积相等时。

~~~text
∀(p, q : Pair) . image(p) = image(q) ↔ π₁(p) · den(q) = π₁(q) · den(p)
~~~

**范围**　形式里乘用实际分母。例如 (1,1) 与 (2,3) 两个名字都指二分之一。

### 2238

辅助引理　[`denominator`](../../PhilosophyLean/FregeRussellBooks.lean#L7195)

分数相加和相乘所得名字的分母都是原来两个分母的积。

~~~text
∀(p, q : Pair) . den(add(p, q)) = den(p) · den(q) ∧ den(mul(p, q)) = den(p) · den(q)
~~~

**范围**　分母为正才可先减一录入名字，再加一取回。这里不约分。

## 正分数与它所定的下段

[§104，第 115 页，试用于有理数的不同表示](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> Wiedererkennungsurtheils

以小于某个正有理点的所有正有理点代表它。这一步已把表示同一正有理数的不同写法收为同一点。

### 2239

辅助引理　[`positiveNonempty`](../../PhilosophyLean/FregeRussellBooks.lean#L7264)

每个正有理点的开下段都不等于空段。

~~~text
∀(r : Point) . rationalCut(r) ≠ emptyCut
~~~

**范围**　它下面总有更小的正点。空段得以另作零用。

### 2240

辅助引理　[`onRationals`](../../PhilosophyLean/FregeRussellBooks.lean#L7269)

两个正有理点的开下段相等，恰当两点相等。

~~~text
∀(x, y : Point) . rationalCut(x) = rationalCut(y) ↔ x = y
~~~

**范围**　较小的点属于较大点的段，却不属于自己的段，已足以分开两者。

## 名单上的出现与重复

[§§43–44，第 55 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_55>)

> mit einem Strich

名单可有重复，同一个对象出现过几回与它是否出现过，是对同一份记录的两种问法。

### 2241

辅助引理　[`asMember`](../../PhilosophyLean/FregeRussellBooks.lean#L7497)

名单对应的概念收 a 恰当 a 出现在名单里。

~~~text
∀(A : 𝒰) (l : List(A)) (a : A) . entries(l, a) ↔ a ∈ l
~~~

**范围**　按名单逐项展开，核对自定义谓词与 Lean 的成员关系。尚未把名单长度作为概念的数。

## 空出一个位置留给恺撒

[§56，第 68 页，回读 §§68、107](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_68>)

> Julius Caesar

将原编号 i 那一处的整个等数类改放在 f(i)。新位置若没有原项送入，就不收任何概念。须查哪些位置空、能否让指定的一处恰好空下。

### 2242

辅助引理　[`atUsed`](../../PhilosophyLean/FregeRussellBooks.lean#L9627)

若 f 为单射，移到 f(i) 后所读到的外延恰为原先 i 处那一个。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) . (∀(x, y : A) . f(x) = f(y) ⟶ x = y) ⟶ (∀(i : A) . staged(L, f, f(i)) = read(L, i))
~~~

**范围**　单射排除另一处同时送来不同的等数类。

### 2243

辅助引理　[`noEntry`](../../PhilosophyLean/FregeRussellBooks.lean#L9636)

在 a 有某一概念可读，恰当有 i 被送到 a。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) (a : A) . (∃(F : A → Prop) . staged(L, f, a, F)) ↔ (∃(i : A) . f(i) = a)
~~~

**范围**　每个旧段至少和自己等数。这个方向根本不要求 f 为单射。

### 2244

辅助引理　[`saveTest`](../../PhilosophyLean/FregeRussellBooks.lean#L9672)

先前进一步，再把起点和给定对象 c 对调，所得函数仍为单射，值域恰好漏掉 c。

~~~text
∀(A : 𝒰) (L : Ray(A)) (c : A) . (∀(x, y : A) . save(L, c, x) = save(L, c, y) ⟶ x = y) ∧ (∀(a : A) . (∃(x : A) . save(L, c, x) = a) ↔ a ≠ c)
~~~

**范围**　步进原来恰好漏掉起点。这是给同域位置的一种安排，未给出由数的含义直接识别恺撒的办法。

## 先在正分数上比较

[罗素《数学哲学导论》七，第 72 页。与《算术基础》§104 对读](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> the lower section has no maximum

下列一组演算在弗雷格名下的扩数试验里借用罗素的材料。用正整数对写正分数，以等比关系取同一点。先有点的大小，再由点的集合谈大小。

### 2245

辅助引理　[`larger`](../../PhilosophyLean/FregeRussellBooks.lean#L9750)

任给两个正分数，第一项严格小于它与第二项的和。

~~~text
∀(p, q : Pos) . lt(atRatio(p), atRatio(plus(p, q)))
~~~

**范围**　要求第二项为正。不能把容许分子为零的另一种分数名直接代进来。

### 2246

辅助引理　[`both`](../../PhilosophyLean/FregeRussellBooks.lean#L9756)

若运算在写法上可交换，固定右项时保持并反映严格大小，那么同时增大两项也严格增大结果。

~~~text
∀(op : Pos → Pos → Pos) . Compatible(op) ⟶ (∀(a, b, x, y : Pos) . lt(atRatio(a), atRatio(x)) ⟶ lt(atRatio(b), atRatio(y)) ⟶ lt(atRatio(op(a, b)), atRatio(op(x, y))))
~~~

**范围**　先后各改一项。所给交换是两份写法相等，强于给出等比。

## 有上界的正有理下段

[罗素第七章，第 72 页，兼看弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> one must be part of the other

取有上界、不含最大点的正有理下段作 M。允许空段，不收整个无界段。这两条边界选择是项目做非负实量运算时加的。

### 2247

辅助引理　[`equal`](../../PhilosophyLean/FregeRussellBooks.lean#L9792)

若任一正分数写法在两段中的归属都相同，两段就相等。

~~~text
∀(X, Y : M) . (∀(a : Pos) . has(X, a) ↔ has(Y, a)) ⟶ X = Y
~~~

**范围**　每个点至少有一种写法，用它回到外延比较。无须选择全域唯一的最简分数。

### 2248

概念与条件　[`less`](../../PhilosophyLean/FregeRussellBooks.lean#L9803)

q 在 X 内，p 的值比 q 小，则 p 也在 X 里。

~~~text
∀(X : M) (p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ has(X, q) ⟶ has(X, p)
~~~

**范围**　仅用向下封闭。把严格小于换成写法不同就不成立。

### 2249

概念与条件　[`move`](../../PhilosophyLean/FregeRussellBooks.lean#L9804)

p、q 表示同一点而 q 在 X 内，则 p 也在 X 内。

~~~text
∀(X : M) (p, q : Pos) . atRatio(p) = atRatio(q) ⟶ has(X, q) ⟶ has(X, p)
~~~

**范围**　换写法依靠取商后的相等。下闭性只管严格比较。

## 逐对相加与允许空段

[罗素第七章，第 73–74 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> chosen in all possible ways

原书取两段各一项作和，积也一样。扩充后的加法还收入原段的成员。罗素下一页排除的是比的序列里的零与无穷，要另问这些比所成的段可否为空。

### 2250

概念与条件　[`sumMem`](../../PhilosophyLean/FregeRussellBooks.lean#L9809)

p 在 X＋Y 中恰当它在 X 中、在 Y 中、或等于从两段各取一项所成的和。

~~~text
∀(X, Y : M) (p : Pos) . has(X + Y, p) ↔ has(X, p) ∨ has(Y, p) ∨ (∃(a, b : Pos) . has(X, a) ∧ has(Y, b) ∧ atRatio(p) = atRatio(plus(a, b)))
~~~

**范围**　前两项是这里另加的。另证两种算法恰在一边为空另一边非空时分歧。

**相关校读证明**　[Frege.TwoSums.whenEqual](../companion/Frege.md#s48)

### 2251

概念与条件　[`prodMem`](../../PhilosophyLean/FregeRussellBooks.lean#L9811)

p 在 X 乘 Y 中恰当能从每段各取一点使两点的积等于它。

~~~text
∀(X, Y : M) (p : Pos) . has(X · Y, p) ↔ (∃(a, b : Pos) . has(X, a) ∧ has(Y, b) ∧ atRatio(p) = atRatio(times(a, b)))
~~~

**范围**　没有另收原成员。任何一段为空便没有这样的乘积。

### 2252

辅助引理　[`sumIn`](../../PhilosophyLean/FregeRussellBooks.lean#L9814)

p 在 X，q 在 Y，则 p＋q 在 X＋Y。

~~~text
∀(X, Y : M) (p, q : Pos) . has(X, p) ⟶ has(Y, q) ⟶ has(X + Y, plus(p, q))
~~~

**范围**　给出一对具体见证，只走入段的一个方向。

### 2253

辅助引理　[`prodIn`](../../PhilosophyLean/FregeRussellBooks.lean#L9816)

p 在 X，q 在 Y，则 pq 在两段的积中。

~~~text
∀(X, Y : M) (p, q : Pos) . has(X, p) ⟶ has(Y, q) ⟶ has(X · Y, times(p, q))
~~~

**范围**　乘积按正分数相乘写出。无需从一个较大的积向下逼近。

### 2254

概念与条件　[`left`](../../PhilosophyLean/FregeRussellBooks.lean#L9818)

X 中每一点都在 X＋Y 中。

~~~text
∀(X, Y : M) (p : Pos) . has(X, p) ⟶ has(X + Y, p)
~~~

**范围**　当 Y 为空仍可直接使用这一支。

### 2255

概念与条件　[`right`](../../PhilosophyLean/FregeRussellBooks.lean#L9819)

Y 中每一点都在 X＋Y 中。

~~~text
∀(X, Y : M) (p : Pos) . has(Y, p) ⟶ has(X + Y, p)
~~~

**范围**　定义已经把右项列在其中，此处还没有依赖段的加法交换律。

## 两种交换与两种零

[罗素第七章，第 74 页，接上页的和](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=86>)

> excluding 0 and infinity

底层正比的加乘可交换。升到段上还须让每种成员的来处都有换序后的对应。零用空段，引进它时要查两项运算各自怎样处理空段。

### 2256

辅助引理　[`sumFlip`](../../PhilosophyLean/FregeRussellBooks.lean#L9820)

X＋Y 的任一成员也是 Y＋X 的成员。

~~~text
∀(X, Y : M) (p : Pos) . has(X + Y, p) ⟶ has(Y + X, p)
~~~

**范围**　直接取自哪一段的，换到另一支。取自一对之和的，还要换这两个见证。

### 2257

辅助引理　[`sumComm`](../../PhilosophyLean/FregeRussellBooks.lean#L9826)

任意两段相加，交换次序得到同一段。

~~~text
∀(X, Y : M) . X + Y = Y + X
~~~

**范围**　将上一条来回使用，再逐点比较。这份证明先有分数加法的交换律。量论第 689 式从关系条件出发，证明任务不同。

### 2258

辅助引理　[`prodFlip`](../../PhilosophyLean/FregeRussellBooks.lean#L9827)

X 乘 Y 中每一成员都在 Y 乘 X 中。

~~~text
∀(X, Y : M) (p : Pos) . has(X · Y, p) ⟶ has(Y · X, p)
~~~

**范围**　对见证的两个正分数换序即可。即使找不到一对，条件句仍成立。

### 2259

辅助引理　[`prodComm`](../../PhilosophyLean/FregeRussellBooks.lean#L9831)

两段的积不随两段次序而变。

~~~text
∀(X, Y : M) . X · Y = Y · X
~~~

**范围**　用双向包含认出同一成员集。未要求段里能选到最大项。

### 2260

辅助引理　[`sumZero`](../../PhilosophyLean/FregeRussellBooks.lean#L9832)

任一段加空段，得到原段。

~~~text
∀(X : M) . X + 0 = X
~~~

**范围**　和中新添的第一支在此起作用。仅靠逐对取和，空段会把另一段也吃掉。

**相关校读证明**　[Frege.TwoSums.zeroTest](../companion/Frege.md#s49)

### 2261

辅助引理　[`prodZero`](../../PhilosophyLean/FregeRussellBooks.lean#L9840)

任一段乘空段，只能得到空段。

~~~text
∀(X : M) . X · 0 = 0
~~~

**范围**　若有乘积，须给出空段中的点，立即矛盾。

## 换括号时的成员重排

[罗素第七章，第 73 页的段运算。回看弗雷格《算术基础》§6](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> addition and multiplication

先在正整数对上算，再将三段可能给出的点逐类整理。等比的代表在这个算法下甚至能得到逐项相同的整数对。

### 2262

辅助引理　[`plusAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L9844)

三个正分数名以这套通分法相加，换括号仍给同一分子、同一分母。

~~~text
∀(a, b, d : Pos) . plus(plus(a, b), d) = plus(a, plus(b, d))
~~~

**范围**　算法只乘分母，没有在中途另选最简形式。

### 2263

辅助引理　[`timesAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L9850)

三个正分数名相乘，先合哪两个，所得名字相同。

~~~text
∀(a, b, d : Pos) . times(times(a, b), d) = times(a, times(b, d))
~~~

**范围**　用的是自然数乘法的结合律，分子分母分别处理。

### 2264

辅助引理　[`turnSum`](../../PhilosophyLean/FregeRussellBooks.lean#L9853)

若 p 在 X＋(Y＋Z) 内，p 也在 (X＋Y)＋Z 内。

~~~text
∀(X, Y, Z : M) (p : Pos) . has(X + (Y + Z), p) ⟶ has((X + Y) + Z, p)
~~~

**范围**　p 可以来自单段、两点之和或三点之和，只有最后一种需要三项重排。

### 2265

辅助引理　[`sumAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L9867)

三段加法换括号后相等。

~~~text
∀(X, Y, Z : M) . (X + Y) + Z = X + (Y + Z)
~~~

**范围**　前一条只给一个包含方向，另一方向还借已证的交换律。

### 2266

辅助引理　[`turnProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L9874)

若 p 在 X 乘 (Y 乘 Z) 内，p 也在 (X 乘 Y) 乘 Z 内。

~~~text
∀(X, Y, Z : M) (p : Pos) . has(X · (Y · Z), p) ⟶ has((X · Y) · Z, p)
~~~

**范围**　取出内外两层见证时可能写法不同，先用等比搬到相同的点再重组。

### 2267

辅助引理　[`productAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L9881)

三段乘法的两种括法所得相同。

~~~text
∀(X, Y, Z : M) . (X · Y) · Z = X · (Y · Z)
~~~

**范围**　内外换序把单向包含变成双向。靠的是已证的段乘交换和三点的结合。

## 段内的余地和乘法单位

[罗素第七章，第 72 页末至第 74 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> the class of proper fractions

实数一所对应的段只含小于一的正分数。要把 X 的点写成它同这一段的积里的点，不能直接拿一作因子。

### 2268

辅助引理　[`room`](../../PhilosophyLean/FregeRussellBooks.lean#L9894)

若 p 在 X 内，总能再找一个同在 X 内且大于 p 的正分数。

~~~text
∀(X : M) (p : Pos) . has(X, p) ⟶ (∃(b : Pos) . has(X, b) ∧ lt(atRatio(p), atRatio(b)))
~~~

**范围**　从没有最大点取得较大点，再取该点的写法。

### 2269

辅助引理　[`common`](../../PhilosophyLean/FregeRussellBooks.lean#L9899)

同段两点有一个仍在段中又严格大于两点的点。

~~~text
∀(X : M) (p, q : Pos) . has(X, p) ⟶ has(X, q) ⟶ (∃(b : Pos) . has(X, b) ∧ lt(atRatio(p), atRatio(b)) ∧ lt(atRatio(q), atRatio(b)))
~~~

**范围**　比较两点，从较大的一点再向上取。分配律合并不同见证时会用到。

### 2270

辅助引理　[`timesOne`](../../PhilosophyLean/FregeRussellBooks.lean#L9939)

正分数名乘写作 1/1 的名，原样返回。

~~~text
∀(a : Pos) . times(a, onePos) = a
~~~

**范围**　这一步的一是一个分数名。段中的一要另外证明。

### 2271

辅助引理　[`overTest`](../../PhilosophyLean/FregeRussellBooks.lean#L9940)

a/b 小于 c，恰当 a 小于 cb。

~~~text
∀(a, b, c : Pos) . lt(atRatio(over(a, b)), atRatio(c)) ↔ lt(atRatio(a), atRatio(times(c, b)))
~~~

**范围**　三项都是正分数，移去正分母才保持严格次序。

### 2272

辅助引理　[`prodOne`](../../PhilosophyLean/FregeRussellBooks.lean#L9943)

把 X 乘以一的段，所得恰为 X。

~~~text
∀(X : M) . X · 1 = X
~~~

**范围**　从 X 取 p 后再取较大的 b，p/b 就能落在一的段内，二者相乘给 p。反向靠下闭性。

## 从比到段的运算对应

[罗素第七章，第 72–74 页，参看弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> corresponding to that ratio

用 p 以下的全体正有理点来对应 p。两个方向都须说清楚，逐点算出的结果落在哪一段，以及那一段是否每一点都能这样得到。

### 2273

辅助引理　[`rationalSum`](../../PhilosophyLean/FregeRussellBooks.lean#L9960)

p、q 各自的下段相加，等于 p＋q 的下段。

~~~text
∀(p, q : Pos) . below(p) + below(q) = below(plus(p, q))
~~~

**范围**　给定较小的 a，用 a/(p＋q) 同时缩小 p 和 q，正好分出两段内的一对。

### 2274

辅助引理　[`rationalProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L9977)

p、q 两下段的积是 pq 的下段。

~~~text
∀(p, q : Pos) . below(p) · below(q) = below(times(p, q))
~~~

**范围**　若 a 小于 pq，在 a/q 与 p 之间取一项 i。它同 a/i 都够小又能乘回 a。

## 消去共同加数

[《算术基础》§95，第 107 页。新域中检验逆运算的条件](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=130>)

> Tinte oder Druckerschwärze

若写出待求的差，还须知道它为何唯一。项目在下段算术中先问，两个段加同一段后相同，能否把这个共同项消去。

### 2275

辅助引理　[`gap`](../../PhilosophyLean/FregeRussellBooks.lean#L9997)

p 的值小于 q 的值时，存在正分数 d，使得 p＋d 与 q 同值。

~~~text
∀(p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ (∃(d : Pos) . atRatio(plus(p, d)) = atRatio(q))
~~~

**范围**　从两个交叉乘积的差构造分子。这里还只求正有理差。

### 2276

辅助引理　[`outside`](../../PhilosophyLean/FregeRussellBooks.lean#L10009)

p 在段内，q 不在，则 p 的值严格小于 q 的值。

~~~text
∀(X : M) (p, q : Pos) . has(X, p) ⟶ ¬has(X, q) ⟶ lt(atRatio(p), atRatio(q))
~~~

**范围**　若相等可换写法，若反向则用向下封闭，两种都会把 q 收进来。

### 2277

辅助引理　[`escape`](../../PhilosophyLean/FregeRussellBooks.lean#L10014)

若 d 在 X 中，每个 X 中的点加 d 又都在 X 中，就会得到矛盾。

~~~text
∀(X : M) (d : Pos) . has(X, d) ⟶ (∀(a : Pos) . has(X, a) ⟶ has(X, plus(a, d))) ⟶ ⊥
~~~

**范围**　这会收齐 d 的所有正整数倍，最终越过给定上界。无界的段不满足这一步所用的限制。

### 2278

辅助引理　[`force`](../../PhilosophyLean/FregeRussellBooks.lean#L10032)

若 p 不属于 Y，而 p＋q 属于 Y＋Z，则 q 必在 Z 内。

~~~text
∀(Y, Z : M) (p, q : Pos) . ¬has(Y, p) ⟶ has(Y + Z, plus(p, q)) ⟶ has(Z, q)
~~~

**范围**　若连 q 也在外，Y 与 Z 各取的点都太小。原段直接贡献的点也不够大。

### 2279

辅助引理　[`reflectSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10043)

X＋Z＝Y＋Z 且 p 属于 X，就有 p 属于 Y。

~~~text
∀(X, Y, Z : M) (p : Pos) . X + Z = Y + Z ⟶ has(X, p) ⟶ has(Y, p)
~~~

**范围**　若 p 不在 Y，在 X 内再走一个正步长 d，就会迫使 Z 先收 d 再不断收已有项加 d。有界性排除这种可能。

## 用一对段写差

[弗雷格《算术基础》§104，第 114–115 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_114>)

> einen beurtheilbaren Inhalt

以下正面试做新数的认同。先有非负段 M。称 (a,b) 与 (c,d) 平衡，如果 a＋d＝c＋b。对这个关系取商得 S。原书并未在这里给出这套构造。

### 2280

辅助引理　[`balanceTrans`](../../PhilosophyLean/FregeRussellBooks.lean#L10062)

第一对同第二对平衡，第二对同第三对平衡，则首尾两对平衡。

~~~text
∀(x, y, z : Raw) . balanced(x, y) ⟶ balanced(y, z) ⟶ balanced(x, z)
~~~

**范围**　利用交换、结合和消去，去掉中间对贡献的共同项。这是取商须交代的一步。

### 2281

辅助引理　[`addRight`](../../PhilosophyLean/FregeRussellBooks.lean#L10082)

若 x、y 平衡，给 z 分别加 x 和 y 所得的两对也平衡。

~~~text
∀(z, x, y : Raw) . balanced(x, y) ⟶ balanced(addPair(z, x), addPair(z, y))
~~~

**范围**　分量各加各的。还没有直接得到同时改动两边代表的结论。

### 2282

辅助引理　[`mulRight`](../../PhilosophyLean/FregeRussellBooks.lean#L10089)

若 x、y 平衡，z 分别与 x 和 y 作对的乘法，所得两对仍平衡。

~~~text
∀(z, x, y : Raw) . balanced(x, y) ⟶ balanced(mulPair(z, x), mulPair(z, y))
~~~

**范围**　把同号积与异号积各归一边，展开交加式后用到段的分配律。

### 2283

辅助引理　[`addPairComm`](../../PhilosophyLean/FregeRussellBooks.lean#L10100)

两对相加调换次序，所得原始对就相等。

~~~text
∀(p, q : Raw) . addPair(p, q) = addPair(q, p)
~~~

**范围**　两坐标分别依赖 M 的加法交换。尚不需拿平衡关系来认同。

### 2284

辅助引理　[`mulPairComm`](../../PhilosophyLean/FregeRussellBooks.lean#L10102)

两对相乘调换次序，两坐标都不变。

~~~text
∀(p, q : Raw) . mulPair(p, q) = mulPair(q, p)
~~~

**范围**　交叉项不仅要交换因子，两个加数也要交换位置。

### 2285

辅助引理　[`respect`](../../PhilosophyLean/FregeRussellBooks.lean#L10104)

若某个对运算在原始对上可交换且固定左项时保持平衡，那么两个输入同时换为各自平衡的对，结果在商中相等。

~~~text
∀(op : Raw → Raw → Raw) . (∀(p, q : Raw) . op(p, q) = op(q, p)) ⟶ (∀(z, x, y : Raw) . balanced(x, y) ⟶ balanced(op(z, x), op(z, y))) ⟶ (∀(x, y, z, w : Raw) . balanced(x, y) ⟶ balanced(z, w) ⟶ pair(op(x, z)) = pair(op(y, w)))
~~~

**范围**　经交换把第一项的替换归入第二项的情形。没有说任意可在商上使用的运算都得满足这两个充分条件。

## 把运算读回代表

[罗素第七章，第 74 页。回读弗雷格 §§95、104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=86>)

> extending our definitions to positive and negative real numbers

罗素在这里一句带过有号扩充。以下用「a 减 b」读平衡类 net(a,b)，先不假设每个差都有一个正负分明的标准表示。

### 2286

概念与条件　[`addNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10127)

(a−b) 加 (c−d) 表为 (a＋c) 减 (b＋d)。

~~~text
∀(a, b, c, d : M) . net(a, b) + net(c, d) = net(a + c, b + d)
~~~

**范围**　采用代表逐项相加。换代表结果同类靠上面的证明。

### 2287

概念与条件　[`mulNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10128)

两个差相乘，第一项为 ac＋bd，第二项为 ad＋bc，取两项的差。

~~~text
∀(a, b, c, d : M) . net(a, b) · net(c, d) = net(a · c + b · d, a · d + b · c)
~~~

**范围**　两个负项相乘并入第一项。这不同于复数对第一坐标中的 ac−bd。

### 2288

概念与条件　[`negNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10130)

(a−b) 的相反数由交换两段得到。

~~~text
∀(a, b : M) . −net(a, b) = net(b, a)
~~~

**范围**　这是变号规定。相加会否成零另证。

### 2289

辅助引理　[`extS`](../../PhilosophyLean/FregeRussellBooks.lean#L10131)

给定任意 S 中的量，总有两段使它是这两段的差。

~~~text
∀(x : S) . ∃(a, b : M) . x = net(a, b)
~~~

**范围**　来自取商的满射性。可以有许多对代表同一个差。

### 2290

辅助引理　[`sameInc`](../../PhilosophyLean/FregeRussellBooks.lean#L10134)

将 X、Y 分别写成 X−0、Y−0，所指相同恰当原段相同。

~~~text
∀(X, Y : M) . inc(X) = inc(Y) ↔ X = Y
~~~

**范围**　若添加负的表示使不同旧段合并，便连旧等式也无法保持。

### 2291

辅助引理　[`incSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10136)

把 X、Y 放入 S 相加，等于先求和再放入 S。

~~~text
∀(X, Y : M) . inc(X) + inc(Y) = inc(X + Y)
~~~

**范围**　第二项是两个空段相加，仍为空。

### 2292

辅助引理　[`incProd`](../../PhilosophyLean/FregeRussellBooks.lean#L10139)

把 X、Y 放入 S 相乘，等于先求积再放入 S。

~~~text
∀(X, Y : M) . inc(X) · inc(Y) = inc(X · Y)
~~~

**范围**　两项交叉积在这里有一个因子为空，第一项也须消掉加上的零。

## 差的表示中的零和一

[弗雷格 §104，第 114 页，接 §§95–99](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> Die Weise

新数的存在与运算规律各有负担。先在 S 中逐项检查和、积及其单位。以下每一次都可以从差的代表返回段。

### 2293

辅助引理　[`sumNull`](../../PhilosophyLean/FregeRussellBooks.lean#L10142)

任意有符号量右加零不变。

~~~text
∀(x : S) . x + 0 = x
~~~

**范围**　代表的两段分别加空段。左加的情形可再用交换。

### 2294

辅助引理　[`commS`](../../PhilosophyLean/FregeRussellBooks.lean#L10146)

任意两项在 S 中相加，调换次序结果相同。

~~~text
∀(x, y : S) . x + y = y + x
~~~

**范围**　通过取代表返回分量的交换。与从关系推出第 689 式可对看。

### 2295

辅助引理　[`commP`](../../PhilosophyLean/FregeRussellBooks.lean#L10150)

任意两项在 S 中相乘，调换次序结果相同。

~~~text
∀(x, y : S) . x · y = y · x
~~~

**范围**　这使两种书中复数相乘的交叉项次序在此模型可以互换。

### 2296

辅助引理　[`prodNull`](../../PhilosophyLean/FregeRussellBooks.lean#L10154)

S 中任意一项右乘零，结果为零。

~~~text
∀(x : S) . x · 0 = 0
~~~

**范围**　两坐标的每个积都有空因子。不能由此取消共同因子零。

### 2297

辅助引理　[`prodUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L10158)

S 中任意一项右乘一，原值不变。

~~~text
∀(x : S) . x · 1 = x
~~~

**范围**　一在差的表示里取一的段减空段，故须用到 M 中单位的证明。

### 2298

辅助引理　[`oppositeTwice`](../../PhilosophyLean/FregeRussellBooks.lean#L10162)

S 中任意一项两次取相反数就恢复原项。

~~~text
∀(x : S) . −(−x) = x
~~~

**范围**　在代表上交换两次，恰好恢复同一对。

### 2299

辅助引理　[`cancelS`](../../PhilosophyLean/FregeRussellBooks.lean#L10165)

S 中任意一项加它的相反数等于零。

~~~text
∀(x : S) . x + −x = 0
~~~

**范围**　形如 (t,t) 的许多对都与空段对平衡，不要求它们本身是空段对。

## 三项运算和非退化性

[§104，第 114 页。新数是否满足提出的要求](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> unsern Anforderungen entspreche

括号可否移动，先在同一运算的三项上查。给出分配时须分清原来的段和段的差。还要排除全域只剩一个值的情形。

### 2300

辅助引理　[`assocS`](../../PhilosophyLean/FregeRussellBooks.lean#L10170)

S 中三项相加满足结合律。

~~~text
∀(x, y, z : S) . (x + y) + z = x + (y + z)
~~~

**范围**　先将三项取为差，再分别比较两坐标的三段之和。

### 2301

辅助引理　[`sumProd`](../../PhilosophyLean/FregeRussellBooks.lean#L10175)

在非负段 M 上，X 与 Y 之和乘 Z，等于 XZ 加 YZ。

~~~text
∀(X, Y, Z : M) . (X + Y) · Z = X · Z + Y · Z
~~~

**范围**　利用交换把已有的另一侧分配律移过来。这里的参数没有负段。

### 2302

辅助引理　[`assocP`](../../PhilosophyLean/FregeRussellBooks.lean#L10177)

S 中三项相乘满足结合律。

~~~text
∀(x, y, z : S) . (x · y) · z = x · (y · z)
~~~

**范围**　展开两种括法，三段乘积按负项个数的奇偶分列。用段上的两种分配、结合和交换对齐。

### 2303

辅助引理　[`nontrivial`](../../PhilosophyLean/FregeRussellBooks.lean#L10189)

有符号量的一与零不相等。

~~~text
(1 : Signed.S) ≠ 0
~~~

**范围**　一以下有正分数可以作证。只验算几条恒等式会漏掉一切都同值的可能。

## 在段外找差的起点

[§§95–96，第 107 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_107>)

> Eindeutigkeit der Subtraction

若有正分数 a 不在 Y 里而 a＋p 在 X 里，就准 p 进入余段。这里先查这个条件能不能构成段。即使 Y 没有末项也可这样做。

### 2304

辅助引理　[`remainderMove`](../../PhilosophyLean/FregeRussellBooks.lean#L10200)

p 和 q 指同一个正有理点，q 满足余段条件，则 p 也满足。

~~~text
∀(X, Y : M) (p, q : Pos) . atRatio(p) = atRatio(q) ⟶ remainder(X, Y, q) ⟶ remainder(X, Y, p)
~~~

**范围**　沿用见证 a，检查加法不会分开等比的两种写法。

### 2305

辅助引理　[`remainderOpen`](../../PhilosophyLean/FregeRussellBooks.lean#L10203)

p 满足余段条件，还有更大的正分数 q 也满足。

~~~text
∀(X, Y : M) (p : Pos) . remainder(X, Y, p) ⟶ (∃(q : Pos) . remainder(X, Y, q) ∧ lt(atRatio(p), atRatio(q)))
~~~

**范围**　在 X 内先把 a＋p 往上挪一点，将这段距离转加给 p。

### 2306

辅助引理　[`remainderLess`](../../PhilosophyLean/FregeRussellBooks.lean#L10209)

p 小于 q 而 q 满足余段条件，则 p 也满足。

~~~text
∀(X, Y : M) (p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ remainder(X, Y, q) ⟶ remainder(X, Y, p)
~~~

**范围**　仍从原来 Y 外的 a 起步。走得短一点还在 X 里。

### 2307

辅助引理　[`remainderIn`](../../PhilosophyLean/FregeRussellBooks.lean#L10214)

任何满足余段条件的 p 都属于 X。

~~~text
∀(X, Y : M) (p : Pos) . remainder(X, Y, p) ⟶ has(X, p)
~~~

**范围**　a 为正使 p 比 a＋p 小。X 的上界因此也能给余段使用。

### 2308

辅助引理　[`residueMem`](../../PhilosophyLean/FregeRussellBooks.lean#L10241)

p 是构成的余段的成员，恰当能在 Y 外找到一个 a 使 a＋p 属于 X。

~~~text
∀(X, Y : M) (p : Pos) . has(residue(X, Y), p) ↔ remainder(X, Y, p)
~~~

**范围**　将代表无关的条件读回分数。要使 Y 加余段就是 X，还需 Y 包含在 X 中。

**相关校读证明**　[Frege.NoReciprocal.truncated](../companion/Frege.md#s51)

### 2309

辅助引理　[`cross`](../../PhilosophyLean/FregeRussellBooks.lean#L10245)

若 p 已在 X 里，能找到一个 X 内的点 a，再走 p 就出了 X。

~~~text
∀(X : M) (p : Pos) . has(X, p) ⟶ (∃(a : Pos) . has(X, a) ∧ ¬has(X, plus(a, p)))
~~~

**范围**　若从每个内点走这一步都留在里面，p 的所有倍数便无法受界。

### 2310

推论　[`signCases`](../../PhilosophyLean/FregeRussellBooks.lean#L10274)

每个有符号量有一个非负段作大小，自己等于这段嵌入后的值或其相反数。

~~~text
∀(x : S) . ∃(X : M) . x = inc(X) ∨ x = −inc(X)
~~~

**范围**　比较代表的两段，较小者加上相应余段得到较大者。零可落在两边。

### 2311

辅助引理　[`inhabited`](../../PhilosophyLean/FregeRussellBooks.lean#L10282)

非负段只要不等于零就有一个正分数成员。

~~~text
∀(X : M) . X ≠ 0 ⟶ (∃(p : Pos) . has(X, p))
~~~

**范围**　从与空段不同取得一点，再读回分数名。它将给倒数段提供上界。

## 倒数有无边界

[§102，第 111–112 页。把可除性放回定义的域](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_111>)

> die Division

若有 X 外的一个正有理点 a，使 pa 小于一，就让 p 进入倒数的候选段。X 内只须有一点 u，候选项便都小于 1/u。给空段作同一尝试就失去这项限制。

### 2312

辅助引理　[`inverseLess`](../../PhilosophyLean/FregeRussellBooks.lean#L10290)

p 比 q 小，q 通过倒数条件，p 也通过。

~~~text
∀(X : M) (p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ inverseEntry(X, q) ⟶ inverseEntry(X, p)
~~~

**范围**　共用 X 外的一点 a，使用正因子保持严格大小。

### 2313

辅助引理　[`reciprocalTest`](../../PhilosophyLean/FregeRussellBooks.lean#L10294)

pa 小于一，恰当 p 小于 1/a。

~~~text
∀(a, p : Pos) . lt(atRatio(times(p, a)), atRatio(onePos)) ↔ lt(atRatio(p), atRatio(over(onePos, a)))
~~~

**范围**　移项只在正分数内进行。这里还没有调用待求的段的倒数。

### 2314

辅助引理　[`inverseOpen`](../../PhilosophyLean/FregeRussellBooks.lean#L10298)

若 p 通过倒数条件，仍有更大的正分数通过。

~~~text
∀(X : M) (p : Pos) . inverseEntry(X, p) ⟶ (∃(q : Pos) . inverseEntry(X, q) ∧ lt(atRatio(p), atRatio(q)))
~~~

**范围**　在 p 与相应的 1/a 之间取一点。沿用同一个段外见证。

### 2315

辅助引理　[`inverseMem`](../../PhilosophyLean/FregeRussellBooks.lean#L10313)

给定 X 非零，p 进入已构成的倒数段，恰当有 X 外 a 使 pa 小于一。

~~~text
∀(X : M) (p : Pos) . ∀(nz : Prf(X ≠ 0)) . has(inverse(X, nz), p) ↔ inverseEntry(X, p)
~~~

**范围**　非零保证上界。向下封闭和无最大项还不足以保证它是有界段。

**相关校读证明**　[Frege.NoReciprocal.unboundedAtZero](../companion/Frege.md#s50)

### 2316

辅助引理　[`bracketAt`](../../PhilosophyLean/FregeRussellBooks.lean#L10323)

给定非零 X 和任一小于一的正分数 p，可找到内点 x、外点 a 使 ap 小于 x。

~~~text
∀(X : M) (p : Pos) . X ≠ 0 ⟶ lt(atRatio(p), atRatio(onePos)) ⟶ (∃(x, a : Pos) . has(X, x) ∧ ¬has(X, a) ∧ lt(atRatio(times(a, p)), atRatio(x)))
~~~

**范围**　从一内点选小步长 d，让走完 d 再乘 p 仍低于原点。这对更大内点仍有效，若永远找不到出段的这一步便同有界性矛盾。

## 给有符号量作除法

[《算术基础》§102，第 111 页](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_111>)

> die Division

在非负量里得到非零段的倒数以后，遇到负的除数还得让变号和乘法相处。以下四步适用于段差构造的 S。

### 2317

辅助引理　[`twoNeg`](../../PhilosophyLean/FregeRussellBooks.lean#L10380)

两项同时变号再相乘，乘积不变。

~~~text
∀(x, y : S) . −x · −y = x · y
~~~

**范围**　在两对代表中各交换两项，同号与异号的归类相同。

### 2318

辅助引理　[`negLeft`](../../PhilosophyLean/FregeRussellBooks.lean#L10384)

只让第一项变号，乘积就变成原来乘积的相反数。

~~~text
∀(x, y : S) . −x · y = −(x · y)
~~~

**范围**　坐标的两组积恰好互换。还不能直接把这个结论用于任意只写了乘号的结构。

### 2319

推论　[`fieldInverse`](../../PhilosophyLean/FregeRussellBooks.lean#L10388)

S 中任何非零量都有一个右乘后得一的量。

~~~text
∀(x : S) . x ≠ 0 ⟶ (∃(y : S) . x · y = 1)
~~~

**范围**　按非负段或它的相反数分情况，零会使两边都无法调用段的倒数。

### 2320

推论　[`cancelP`](../../PhilosophyLean/FregeRussellBooks.lean#L10396)

同一非零量左乘两项所得相同，则两项本来就相同。

~~~text
∀(x, y, z : S) . x ≠ 0 ⟶ x · y = x · z ⟶ y = z
~~~

**范围**　用逆元、结合律和交换律消掉共同因子。因子为零时，零和一给反例。

## 由平方回到两个坐标

[§§100–102，第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Gleichheit der reellen Theile

在实量上要先知道两项平方之和什么时候是零，才能给不全为零的复数对求逆。取实轴嵌入 x ↦ (x,0)，还需核对旧的运算。

### 2321

辅助引理　[`squareNonnegative`](../../PhilosophyLean/FregeRussellBooks.lean#L10409)

S 中每个平方都等于某个非负段嵌入后的值。

~~~text
∀(x : S) . ∃(X : M) . x · x = inc(X)
~~~

**范围**　把负的情况化到非负段，利用两项同时变号。没有断言每个段都已取得平方根。

### 2322

辅助引理　[`positiveSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10413)

两个非负段嵌入后相加得零，则两段都为空。

~~~text
∀(A, B : M) . inc(A) + inc(B) = 0 ⟶ A = 0 ∧ B = 0
~~~

**范围**　因为和段包含各原段。允许相反数的一般 S 加法没有这条性质。

### 2323

推论　[`sumSquares`](../../PhilosophyLean/FregeRussellBooks.lean#L10418)

两项平方和为零，当且仅当两项都为零。

~~~text
∀(x, y : S) . x · x + y · y = 0 ↔ x = 0 ∧ y = 0
~~~

**范围**　前两步分出两个零平方。用非零量可消去得到原项为零。

### 2324

推论　[`complexTest`](../../PhilosophyLean/FregeRussellBooks.lean#L10441)

(0,1) 的平方为 (−1,0)。实轴嵌入保持并反映相等，还保持加法、乘法。

~~~text
pairProduct(rules, imag(1), imag(1)) = real(−1) ∧ (∀(x, y : S) . real(x) = real(y) ↔ x = y) ∧ (∀(x, y : S) . pairSum(rules, real(x), real(y)) = real(x + y)) ∧ (∀(x, y : S) . pairProduct(rules, real(x), real(y)) = real(x · y))
~~~

**范围**　四项结论都在 S 的有序对里。把 x 简写作复数的 (x,0) 可转移这些判断。罗素第 76 页还提醒两种对象有别。

## 同一个非负比的不同写法

[罗素第七章，第 72 页，兼看弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> corresponding to that ratio

从分子可以为零、分母用第二项加一表示的数对转入 M。零单配空段，其余取对应正有理点的下段。

### 2325

辅助引理　[`downEq`](../../PhilosophyLean/FregeRussellBooks.lean#L10471)

两个 M 相等，恰当所带的下段相等。

~~~text
∀(X, Y : M) . X = Y ↔ down(X) = down(Y)
~~~

**范围**　另带上界存在的证明，不靠选了哪一份证明来区分两个量。

### 2326

辅助引理　[`magnitudeEq`](../../PhilosophyLean/FregeRussellBooks.lean#L10473)

两分数名构成同一非负段，恰当交叉乘积相等。

~~~text
∀(p, q : Pair) . magnitude(p) = magnitude(q) ↔ π₁(p) · den(q) = π₁(q) · den(p)
~~~

**范围**　也处理分子为零。不能要求给出逐字相同的自然数对。

### 2327

辅助引理　[`magnitudeZero`](../../PhilosophyLean/FregeRussellBooks.lean#L10476)

分子为零时，所得量就是空段。

~~~text
∀(p : Pair) . π₁(p) = 0 ⟶ magnitude(p) = 0
~~~

**范围**　没有把零作为正比序列中的一个点。

### 2328

概念与条件　[`magnitudePos`](../../PhilosophyLean/FregeRussellBooks.lean#L10481)

若分子为正，所得量就是相应正分数点的开下段。

~~~text
∀(p : Pair) . ∀(h : Prf(0 < π₁(p))) . magnitude(p) = below(positive(p, h))
~~~

**范围**　建点时所需的正分母由后继保证。开段不含该点。

### 2329

辅助引理　[`sameBelow`](../../PhilosophyLean/FregeRussellBooks.lean#L10484)

若两正分数的分子和分母各自相同，各自的下段就相同。

~~~text
∀(p, q : Pos) . m(p) = m(q) ⟶ n(p) = n(q) ⟶ below(p) = below(q)
~~~

**范围**　这里只给足够条件，未将分子同分母逐项相等当作必要条件。

### 2330

辅助引理　[`addChange`](../../PhilosophyLean/FregeRussellBooks.lean#L10487)

把和的分数名转为段，得到两原名对应的段之和。

~~~text
∀(p, q : Pair) . magnitude(add(p, q)) = magnitude(p) + magnitude(q)
~~~

**范围**　若某一分子为零，另收原段的加法才给出这个结论。两个都正时回到正分数下段之和。

### 2331

辅助引理　[`mulChange`](../../PhilosophyLean/FregeRussellBooks.lean#L10501)

把积的分数名转为段，得到两原名对应的段之积。

~~~text
∀(p, q : Pair) . magnitude(mul(p, q)) = magnitude(p) · magnitude(q)
~~~

**范围**　有一个分子为零就由空段处理。正分数部分另用积段的双向比较。

## 从自然数到分母为一的下段

[《算术基本规律》卷二 §157，第 155–156 页。与罗素第 72 页对读](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=473>)

> die Anzahlen

弗雷格在此把计数的数和作度量的实数分开。这里把 n 送到按 n/1 取得的段，考察这道换算保留什么。另见量论补证末尾的两种名字。

### 2332

辅助引理　[`wholeEq`](../../PhilosophyLean/FregeRussellBooks.lean#L10517)

两个自然数的段相等，当且仅当两个自然数相等。

~~~text
∀(m, n : ℕ) . whole(m) = whole(n) ↔ m = n
~~~

**范围**　这给出一种不合并旧值的映射。没有推出计数 n 就是那个段。

### 2333

辅助引理　[`wholePlus`](../../PhilosophyLean/FregeRussellBooks.lean#L10519)

先取自然数各自的段再相加，与先作自然数加法再取段相同。

~~~text
∀(m, n : ℕ) . whole(m) + whole(n) = whole(m + n)
~~~

**范围**　分母都取一，通分运算的分子回到自然数的和。

### 2334

辅助引理　[`wholeTimes`](../../PhilosophyLean/FregeRussellBooks.lean#L10523)

自然数的积所配的段等于两段之积。

~~~text
∀(m, n : ℕ) . whole(m) · whole(n) = whole(m · n)
~~~

**范围**　这里的乘法作用于非负段。结论依靠比的运算同段的运算相容。

### 2335

辅助引理　[`wholeNull`](../../PhilosophyLean/FregeRussellBooks.lean#L10527)

零所对应的段是空段。

~~~text
whole(0) = 0
~~~

**范围**　来自分子为零的专门规定，比的分母仍是一。

### 2336

辅助引理　[`wholeUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L10528)

一所对应的段是 M 的乘法单位。

~~~text
whole(1) = 1
~~~

**范围**　这个段含有所有小于一的正比，一个也不能是段内的最大点。

## 在同一坐标上检验不同数名

[《算术基础》§109，第 119 页，回看 §104](<https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_119>)

> den Inhalt eines Wiedererkennungsurtheils

拿一个差和一个比来比较，再把带加法、变号和乘法的名字合在一起。只为这个语言规定读法，不能把数名之外的一切句子预先算进来。

### 2337

辅助引理　[`integerFraction`](../../PhilosophyLean/FregeRussellBooks.lean#L10558)

以 (a,b) 写整数差，以 (c,d) 写分数。它们在 S 中相等恰当 c＋b(d＋1)＝a(d＋1)。

~~~text
∀(p, q : Pair) . integer(p) = fractionValue(q) ↔ π₁(q) + π₂(p) · den(q) = π₁(p) · den(q)
~~~

**范围**　差名第二项直接减去，分数名第二项却须先加一。这两种写法在程序里同为自然数对，读法靠函数区别。

### 2338

辅助引理　[`calculations`](../../PhilosophyLean/FregeRussellBooks.lean#L10619)

名字相加、变号、相乘后取值，等于对所有原值分别作坐标加法、两项变号和坐标乘法。

~~~text
∀(x, y : Name) . denote(add(x, y)) = pairSum(rules, denote(x), denote(y)) ∧ denote(minus(x)) = ⟨−π₁(denote(x)), −π₂(denote(x))⟩ ∧ denote(multiply(x, y)) = pairProduct(rules, denote(x), denote(y))
~~~

**范围**　合成式的值用两个段对算出。乘法用已验证的 S 坐标版本。

### 2339

推论　[`replaceNames`](../../PhilosophyLean/FregeRussellBooks.lean#L10625)

若 x 同 u、y 同 v 都通过再认检验，则两种写法的和、第一项的相反数、两项的积也各自通过。

~~~text
∀(x, y, u, v : Name) . test(x, u) ⟶ test(y, v) ⟶ test(add(x, y), add(u, v)) ∧ test(minus(x), minus(u)) ∧ test(multiply(x, y), multiply(u, v))
~~~

**范围**　替换后可以有完全不同的名字树。这里只覆盖所列的三类构造。

### 2340

辅助引理　[`oldFaithful`](../../PhilosophyLean/FregeRussellBooks.lean#L10671)

旧值若预分为自然数与另一类对象，转入新域后相等恰当原值相等。

~~~text
∀(B : 𝒰) (x, y : Old(B)) . oldValue(x) = oldValue(y) ↔ x = y
~~~

**范围**　自然数放在实轴，其余对象仍在分开的分支。旧值不等于旧名字，两个名字原可同指。

### 2341

推论　[`mixedExact`](../../PhilosophyLean/FregeRussellBooks.lean#L10695)

对任意给旧名赋这种旧值的函数，旧旧、新新、两种新旧次序的检查都恰好实现为合域中的相等。

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) . presents(mixed(old), combine(old))
~~~

**范围**　混合检查已规定另一类对象与每个数名均不同。这里不能再拿这个结果说明怎样从头判定某人是非数。

## 由平移规定次序

[《算术基本规律》卷二 §173，第 169 页。用 S 检验一种实例](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=487>)

> Positivklasse

这里先在构造好的 S 中规定，x 加某非负段能到 y，就记 x≤y。后在量论补证中，以平移关系的合成和反转重读严格比较。原书的关系条件不预设这套坐标。

### 2342

辅助引理　[`addCancel`](../../PhilosophyLean/FregeRussellBooks.lean#L10730)

x＋y 与 x＋z 相等，就有 y＝z。

~~~text
∀(y, z, x : S) . x + y = x + z ⟶ y = z
~~~

**范围**　共同项为任意有符号量，直接加它的相反数即可。

### 2343

辅助引理　[`shift`](../../PhilosophyLean/FregeRussellBooks.lean#L10735)

给两项同时左加 a 后前者不大于后者，恰当前者原来不大于后者。

~~~text
∀(a, x, y : S) . le(a + x, a + y) ↔ le(x, y)
~~~

**范围**　同一非负增量可以沿用。反方向用相加可消去。

### 2344

辅助引理　[`selfLe`](../../PhilosophyLean/FregeRussellBooks.lean#L10742)

每个有符号量都不大于自己。

~~~text
∀(x : S) . le(x, x)
~~~

**范围**　空段给出所需增量。这里谈宽序，严格比较下没有自反性。

### 2345

辅助引理　[`chain`](../../PhilosophyLean/FregeRussellBooks.lean#L10743)

若 x≤y、y≤z，则 x≤z。

~~~text
∀(x, y, z : S) . le(x, y) ⟶ le(y, z) ⟶ le(x, z)
~~~

**范围**　合并两段提供的增量，再把和送入 S。

### 2346

辅助引理　[`antisymm`](../../PhilosophyLean/FregeRussellBooks.lean#L10747)

若 x≤y 且 y≤x，则 x＝y。

~~~text
∀(x, y : S) . le(x, y) ⟶ le(y, x) ⟶ x = y
~~~

**范围**　两个非负增量合起来为零。先证明它们各自为零才能认同两端。

### 2347

辅助引理　[`comparable`](../../PhilosophyLean/FregeRussellBooks.lean#L10755)

对任意 x、y，有 x≤y 或 y≤x。

~~~text
∀(x, y : S) . le(x, y) ∨ le(y, x)
~~~

**范围**　看 y 减 x 落在非负段侧还是相反数侧。相等时两支可都成立。

### 2348

辅助引理　[`multPositive`](../../PhilosophyLean/FregeRussellBooks.lean#L10763)

两个非负量之积仍非负。

~~~text
∀(x, y : S) . le(0, x) ⟶ le(0, y) ⟶ le(0, x · y)
~~~

**范围**　名字中的 positive 在本式包括零。与量论正类的严格正要分开。

### 2349

辅助引理　[`asInclusion`](../../PhilosophyLean/FregeRussellBooks.lean#L10769)

两个非负段嵌入后前者不大于后者，恰当前段每个正有理点都在后段内。

~~~text
∀(U, V : M) . le(inc(U), inc(V)) ↔ (∀(a : Pos) . has(U, a) ⟶ has(V, a))
~~~

**范围**　正向由和段收原段，反向用包含条件实际求出余段。

### 2350

推论　[`boundedUnion`](../../PhilosophyLean/FregeRussellBooks.lean#L10778)

一族非负段若受某一给定段控制，就有一个段是全族上界且不大于其他任何上界。

~~~text
∀(P : M → Prop) (u : M) . (∀(X : M) . P(X) ⟶ le(inc(X), inc(u))) ⟶ (∃(L : M) . (∀(X : M) . P(X) ⟶ le(inc(X), inc(L))) ∧ (∀(Y : M) . (∀(X : M) . P(X) ⟶ le(inc(X), inc(Y))) ⟶ le(inc(L), inc(Y))))
~~~

**范围**　取并。未要求族非空，因为在 M 中还有最小的空段。移到 S 就要另加非空条件。罗素第 73 页的段并还需留意是否允许全段。

## 有序对的加乘和第二坐标的字序

[罗素第七章，第 75–76 页，对照《算术基础》§100](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=87>)

> their product is to be the couple

罗素用有序对解释加乘。记第一对为 (x,y)，第二对为 (u,v)，将第二坐标照原顺序写作 xv＋uy。弗雷格同一位置作 xv＋yu，参见校记。

### 2351

辅助引理　[`sumOpposite`](../../PhilosophyLean/FregeRussellBooks.lean#L12129)

两项之和的相反数等于两项各自取相反数再相加。

~~~text
∀(x, y : S) . −(x + y) = −x + −y
~~~

**范围**　作用于有符号标量 S。在计算第一坐标的减法时使用。

### 2352

辅助引理　[`negSecond`](../../PhilosophyLean/FregeRussellBooks.lean#L12136)

S 上若只使第二因子变号，结果等于把积变号。

~~~text
∀(x, y : S) . x · −y = −(x · y)
~~~

**范围**　通过乘法交换回到第一项变号的情形。

### 2353

辅助引理　[`rightSpread`](../../PhilosophyLean/FregeRussellBooks.lean#L12137)

在 S 上，和右乘一项等于各自右乘再相加。

~~~text
∀(x, y, z : S) . (x + y) · z = x · z + y · z
~~~

**范围**　这才是对有符号量的一侧分配。前面的同类结果还有只在 M 上说的版本。

### 2354

概念与条件　[`scalarCoordinates`](../../PhilosophyLean/FregeRussellBooks.lean#L12142)

计算 (x,y) 乘 (u,v)，得到 (xu＋(−yv),xv＋uy)。

~~~text
∀(x, y, u, v : S) . pairProduct(rules, ⟨x, y⟩, ⟨u, v⟩) = ⟨x · u + −(y · v), x · v + u · y⟩
~~~

**范围**　式中加负项读出减法。两坐标的具体乘号都来自先前的标量解释。

### 2355

推论　[`complexComm`](../../PhilosophyLean/FregeRussellBooks.lean#L12152)

任意两个复坐标对相乘可以交换次序。

~~~text
∀(a, b : Complex) . pairProduct(rules, a, b) = pairProduct(rules, b, a)
~~~

**范围**　第一坐标用标量乘法的交换，第二坐标还会调换加数。无须先假定所有对运算都能交换。

### 2356

推论　[`complexUnits`](../../PhilosophyLean/FregeRussellBooks.lean#L12166)

每个复坐标对右乘实一保持自身，右乘实零得到实零，实一与实零不同。

~~~text
∀(a : Complex) . pairProduct(rules, a, real(1)) = a ∧ pairProduct(rules, a, real(0)) = real(0) ∧ real(1) ≠ real(0)
~~~

**范围**　一与零各有第二坐标零。最后一条须用实轴嵌入不合并旧值。

### 2357

推论　[`complexGroup`](../../PhilosophyLean/FregeRussellBooks.lean#L12176)

对加法满足结合与交换，实零作右单位，两坐标各自变号便给出右逆。

~~~text
∀(a, b, c : Complex) . pairSum(rules, pairSum(rules, a, b), c) = pairSum(rules, a, pairSum(rules, b, c)) ∧ pairSum(rules, a, b) = pairSum(rules, b, a) ∧ pairSum(rules, a, real(0)) = a ∧ pairSum(rules, a, ⟨−π₁(a), −π₂(a)⟩) = real(0)
~~~

**范围**　四条只关于加法。尤其不能把逐坐标取负当成乘法求逆。

### 2358

推论　[`allCoordinates`](../../PhilosophyLean/FregeRussellBooks.lean#L12201)

对每个复坐标对，都有一个能读出它的数名。

~~~text
∀(z : Complex) . ∃(n : Name) . denote(n) = z
~~~

**范围**　允许四个任意非负段直接作名字参数。这个满射并未列出一套人能逐个印出来的所有名字。
