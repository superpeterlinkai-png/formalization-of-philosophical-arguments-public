# 维特根斯坦《逻辑哲学论》　逐条核读

[著述与体系](../../systems/Wittgenstein.md) · [总目](../README.md) · [数据](../readings/10-Wittgenstein.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 事实的全体和单个事实的变动

[1–1.21、2.04–2.06](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>)

> durch die Tatsachen bestimmt und dadurch

1.11 说，世界由事实决定，还由这些事实就是全部事实而决定。一个事态若可能而不在成立者之列，便不成立。1.21 随即单独取出一项，容许它变，其余照旧。

### 2887

推论　[`factsDetermine`](../../PhilosophyLean/LanguageConstruction.lean#L35) · [原书 1.12](../Tractatus-lines.md#112)

在同一个可能事态的范围里，若两次所列的全部成立者逐项相同，则每个事态成立与否都相同。

~~~text
∀(A : 𝒰) (w, u : A → 𝔹) . (∀(a : A) . w(a) = true ↔ u(a) = true) ⟶ (∀(a : A) . w(a) = u(a))
~~~

**范围**　「全部」排除了还有成立者未列进去的情形。2.06 把事态不成立也称作一项否定事实。

### 2888

推论　[`varyOne`](../../PhilosophyLean/LanguageConstruction.lean#L25) · [原书 1.21](../Tractatus-lines.md#121)

给定一种情形和一个事态，能另取一种情形，只改变这个事态成立与否。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (w : A → 𝔹) (a : A) . ∃(u : A → 𝔹) . u(a) ≠ w(a) ∧ (∀(x : A) . x ≠ a ⟶ u(x) = w(x))
~~~

**范围**　这里容许全部真假配法，因而已经给了事态各自变动的余地。构造时须能判断一项是不是所选的那一项。

## 物的形式和它在事态中出现的可能

[2.01–2.0141，参看 1.21、2.061](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> die Form des Gegenstandes

2.0123 说，认识一个对象，也就知道它能怎样出现在事态中。2.0141 把这种可能称为对象的形式。取 3.1432 的 aRb 那样有两个位置的例子，分别说明哪些结合可有，哪些结合当真有。

### 2889

推论　[`possibilitiesFromForm`](../../PhilosophyLean/LanguageConstruction.lean#L1260) · [原书 2.0124](../Tractatus-lines.md#20124)

知道每件物作左项、作右项时分别有哪些结合方式可用，就能定出可能的对象对。反过来，知道所有可能的对象对，也能定出每件物作左项和作右项时是否有可能的搭档。

~~~text
∀(O, K : 𝒰) (l, r, l′, r′ : O → K → Prop) . ((∀(x : O) (k : K) . (l(x,k) ↔ l′(x,k)) ∧ (r(x,k) ↔ r′(x,k))) ⟶ (∀(p : O × O) . fits(l,r,p) ↔ fits(l′,r′,p))) ∧ ((∀(p : O × O) . fits(l,r,p) ↔ fits(l′,r′,p)) ⟶ (∀(x : O) . ((∃(y : O) . fits(l,r,⟨x,y⟩)) ↔ (∃(y : O) . fits(l′,r′,⟨x,y⟩))) ∧ ((∃(y : O) . fits(l,r,⟨y,x⟩)) ↔ (∃(y : O) . fits(l′,r′,⟨y,x⟩)))))
~~~

**范围**　这里只取二元结合，并约定双方各就其位、有一种相合的方式就能结合。列出对象能和哪些物结合，已经足以判定它能在什么位置出现。

### 2890

概念与条件　[`canFlipExactly`](../../PhilosophyLean/LanguageConstruction.lean#L1277) · [原书 2.014](../Tractatus-lines.md#2014)

从一个容许的情形出发，一对对象能够结合，恰在可以只改变这一结合成立与否而仍得到容许的情形时。

~~~text
∀(O, K : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (w : O × O → 𝔹) . legal(l, r, w) ⟶ (∀(p : O × O) . fits(l, r, p) ↔ (∃(u : O × O → 𝔹) . legal(l, r, u) ∧ u(p) ≠ w(p) ∧ (∀(q : O × O) . q ≠ p ⟶ u(q) = w(q))))
~~~

**范围**　这里能够判别对象是否相同。凡成立的组合都须可能，可能的各项则按 1.21 分别变动。

## 视野中的斑点必有颜色

[2.013–2.0131、2.0251](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=96>)

> aber eine Farbe muss er haben

这个斑点可以不红，却得有某种颜色。接着的例子是音有音高，可触的东西有硬度。2.0251 把空间、时间和有色性列为对象的形式。

### 2891

推论　[`patchAndColour`](../../PhilosophyLean/LanguageConstruction.lean#L1299) · [原书 2.0131](../Tractatus-lines.md#20131)

设每个容许的情形中这块斑点都有颜色，却可以不红。它在某个容许的情形中就有一种异于红的颜色。可见有颜色还没定下它是红的。

~~~text
∀(W, C : 𝒰) (possible : W → Prop) (colour : W → C → Prop) (red : C) . (∀(w : W) . possible(w) ⟶ (∃(c : C) . colour(w,c))) ⟶ (∃(w : W) . possible(w) ∧ ¬colour(w,red)) ⟶ (∃(w : W) (c : C) . possible(w) ∧ colour(w,c) ∧ c ≠ red) ∧ ¬(∀(w : W) . possible(w) ⟶ (∃(c : C) . colour(w,c)) ⟶ colour(w,red))
~~~

**范围**　这里固定同一块斑点，无须列全各种颜色，也无须用到 6.3751 所说两种颜色的排斥。

## 无实体的假设与命题意义的条件

[2.0201–2.0212，参 2.21–2.222 及罗素导言 PDF 第 13 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> ob ein Satz Sinn hat

2.0211 在没有实体的假定下指出这种依赖，2.0212 接着说，那就无法构成世界的图像，无论真图还是假图。罗素在导言里用复合物说明中间的一步。若把它当作名称直接指称的对象，名称有所指就要依赖成分实际如此结合。

### 2892

推论　[`senseBeforeComparison`](../../PhilosophyLean/LanguageConstruction.lean#L46) · [原书 2.0211](../Tractatus-lines.md#20211)

若无实体，设有另一个命题，图像须在它为真时才有意义，而它可能为假。若一幅图无论与实情相合与否都须有意义，就不能同时假定没有实体。

~~~text
∀(W, P : 𝒰) (substance : Prop) (truth : P → W → Prop) (sense : W → Prop) (agrees : W → 𝔹) . (¬substance ⟶ (∃(q : P) . (∀(w : W) . sense(w) ⟶ truth(q,w)) ∧ (∃(w : W) . ¬truth(q,w)))) ⟶ (∀(w : W) . agrees(w) = true ⟶ sense(w)) ⟶ (∀(w : W) . agrees(w) = false ⟶ sense(w)) ⟶ ¬¬substance
~~~

**范围**　2.0211 的依赖只取必要条件。这里还把 2.21–2.222 读成在所考察的每种情形都可以比较，又把所依赖的命题读成可能为假。这两点说明从 2.0211 到 2.0212 所需的解释。

### 2893

概念与条件　[`senseDepends`](../../PhilosophyLean/LanguageConstruction.lean#L1329) · [原书 2.0211](../Tractatus-lines.md#20211)

设左边的名称恰在 q 为真时有所指，右边的名称总有所指。整句能够判真或判假，恰在 q 真时。

~~~text
∀(O, A, S : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (test : O → O → Formula(A)) (x, y : S) (q : Formula(A)) . req(x) = some(q) ⟶ req(y) = none ⟶ (∀(w : A → 𝔹) . (∃(b : 𝔹) . readPair(obj, req, test, x, y, w) = some(b)) ↔ Ground(q, w))
~~~

**范围**　依罗素导言试读，缺了一个所指就无法比较。已经比较而判假，仍是比较有了结果。

### 2894

推论　[`flipReference`](../../PhilosophyLean/LanguageConstruction.lean#L1338) · [原书 2.0211](../Tractatus-lines.md#20211)

左名有所指以可能的结合 p 成立为条件，右名无此条件。能只改变 p 成立与否，使原先可判真假的句子无从比较，或者使原先无从比较的句子可以判真假。

~~~text
∀(O, K, S : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (w : O × O → 𝔹) . legal(l, r, w) ⟶ (∀(p : O × O) . fits(l, r, p) ⟶ (∀(obj : S → O) (req : S → Option(Formula(O × O))) (test : O → O → Formula(O × O)) (x, y : S) . req(x) = some(atom(p)) ⟶ req(y) = none ⟶ (∃(u : O × O → 𝔹) . legal(l, r, u) ∧ (∀(q : O × O) . q ≠ p ⟶ u(q) = w(q)) ∧ ((∃(b : 𝔹) . readPair(obj, req, test, x, y, u) = some(b)) ↔ ¬(∃(b : 𝔹) . readPair(obj, req, test, x, y, w) = some(b))))))
~~~

**范围**　用 1.21 的独立变动并假定对象可判等。构成复合物的事实和句子对它有所断言的事实，作用不同。

### 2895

推论　[`noUnconditionalPicture`](../../PhilosophyLean/LanguageConstruction.lean#L1355) · [原书 2.0212](../Tractatus-lines.md#20212)

若分析到末了，每个名称都依赖一个可能为假的命题，那么任给两个名称组成的图，总有一种情形使它无从与实情比较。

~~~text
∀(O, A, S : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (test : O → O → Formula(A)) . (∀(s : S) . ∃(q : Formula(A)) . req(s) = some(q) ∧ (∃(w : A → 𝔹) . ¬Ground(q, w))) ⟶ (∀(x, y : S) . ∃(w : A → 𝔹) . readPair(obj, req, test, x, y, w) = none)
~~~

**范围**　先给定这两个名称，再找情形。头一个名称的条件落空就够，不要求所有条件同时落空。

## 复合物由描述给出

[2.0201、3.23–3.24](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>)

> einfach falsch sein

3.24 明说，谈到一个不存在的复合物时，句子只是假的。2.0201 把关于复合物的陈述分解为两部分，关于成分的陈述和完全描述这一复合物的句子。把描述写进断言，即可看出描述落空在何处影响真假。

### 2896

推论　[`componentsAndDescription`](../../PhilosophyLean/LanguageConstruction.lean#L1369) · [原书 2.0201](../Tractatus-lines.md#20201)

把一项肯定陈述分析为关于成分的陈述和一组描述。成分之说与每条描述都真，原句就真。只要有一条描述为假，原句就假。

~~~text
∀(W, I : 𝒰) (assertion, constituents : W → Prop) (description : I → W → Prop) . (∀(w : W) . assertion(w) ↔ constituents(w) ∧ (∀(i : I) . description(i,w))) ⟶ (∀(w : W) . (constituents(w) ⟶ (∀(i : I) . description(i,w)) ⟶ assertion(w)) ∧ ((∃(i : I) . ¬description(i,w)) ⟶ ¬assertion(w)))
~~~

**范围**　依 2.0201 把分解所得的诸句合取起来，描述可以不止一句。这里只用各句在给定世界中的真值条件。

### 2897

推论　[`failedDescription`](../../PhilosophyLean/LanguageConstruction.lean#L1381) · [原书 3.24](../Tractatus-lines.md#324)

以 q 表示描述，以 p 表示关于成分的陈述。q 不真，q 与 p 的合取便假。

~~~text
∀(A : 𝒰) (q, p : Formula(A)) (w : A → 𝔹) . ¬Ground(q, w) ⟶ eval(w, both(q, p)) = false
~~~

**范围**　两个合取项都已有意义。若句中还有否定，须看它作用于哪一部分。

## 命题的真值条件与表上的空格

[2.0212、4.2、4.4–4.442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=120>)

> Der Sinn des Satzes ist seine Übereinstimmung

4.2 说，意义在于同各可能情形相合与不合。4.43 规定，合的地方标 W，不标 W 就表示不合。照这个约定，4.442 表中第三行空白也已表明该行取假。另一回事是到了某一行根本还不能说明图像与实情相合不合。

### 2898

推论　[`unmarkedMeansDisagreement`](../../PhilosophyLean/LanguageConstruction.lean#L1910) · [原书 4.43](../Tractatus-lines.md#443)

给定每行有没有标 W，就有唯一一列真假值，恰在标了 W 的行是真，余下每行都是假。

~~~text
∀(O : 𝒰) (marked : O → Prop) (_dec : Π(o : O) . Decidable(marked(o))) . ∃(column : O → 𝔹) . (∀(o : O) . (column(o) = true ↔ marked(o)) ∧ (¬marked(o) ⟶ column(o) = false)) ∧ (∀(other : O → 𝔹) . (∀(o : O) . other(o) = true ↔ marked(o)) ⟶ other = column)
~~~

**范围**　须能逐行辨认 W。行序按 4.442 的约定固定。空白本身已有表意作用。

### 2899

推论　[`noPartialTable`](../../PhilosophyLean/LanguageConstruction.lean#L1821) · [原书 2.0212](../Tractatus-lines.md#20212)

若每个末端名称都有可以落空的指称条件，给定一对这样的名称，便没有一列完整的真假值能在每个情形下如实写出比较结果。

~~~text
∀(O, S, A : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (test : O → O → Formula(A)) . (∀(s : S) . ∃(q : Formula(A)) . req(s) = some(q) ∧ (∃(w : A → 𝔹) . ¬Ground(q, w))) ⟶ (∀(x, y : S) . ¬(∃(tab : (A → 𝔹) → 𝔹) . ∀(w : A → 𝔹) . readPair(obj, req, test, x, y, w) = some(tab(w))))
~~~

**范围**　名称没有所指时，先前假设的直接指称读法得不出真假。若在这一行照 4.43 留空，就已经判它假了。

## 否定所规定的逻辑位置

[3.42、4.064–4.0641，参 2.0211–2.0212](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=114>)

> Die Verneinung bezieht sich schon auf den logischen Ort

作否定时，原句已经规定了一个位置。否定借这个位置描述在它以外的另一个位置。3.42 又说整个逻辑空间已随原句给出。不妨先把 4.064 里否定须以已有意义为前提这一点写清。

### 2900

概念与条件　[`unrestrictedOutside`](../../PhilosophyLean/LanguageConstruction.lean#L6320) · [原书 4.0641](../Tractatus-lines.md#40641)

若否定只把已有的真假倒转，那么它在整个逻辑空间里恰好在原句真域之外为真，等价于原句在每一处都能判真假。

~~~text
∀(W : 𝒰) (r : W → Option(𝔹)) . (∀(w : W) . negative(r, w) = some(true) ↔ r(w) ≠ some(true)) ↔ canJudge(r)
~~~

**范围**　把 4.0641 的「以外」取到 3.42 所说的整个空间，是这里的解释。若有一处无从比较，那里原句不取真，否定也取不到真。

### 2901

概念与条件　[`relativeOutside`](../../PhilosophyLean/LanguageConstruction.lean#L6335) · [原书 4.064](../Tractatus-lines.md#4064)

在给定位置，否定真，恰在原句有真值且不真时。

~~~text
∀(W : 𝒰) (r : W → Option(𝔹)) (w : W) . negative(r, w) = some(true) ↔ (∃(b : 𝔹) . r(w) = some(b)) ∧ r(w) ≠ some(true)
~~~

**范围**　否定颠倒已有真值。无从比较处作了否定，也仍无从比较。

### 2902

概念与条件　[`pairCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L6348) · [原书 3.203](../Tractatus-lines.md#3203)

按先取两个名称的所指再作比较的读法，处处可比较恰好要求两名各处都有所指。

~~~text
∀(S, A, O : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (testRel : O → O → Formula(A)) (x, y : S) . canJudge(readPair(obj, req, testRel, x, y)) ↔ alwaysSupplied(req(x)) ∧ alwaysSupplied(req(y))
~~~

**范围**　这里一个名称可以不附条件，也可以附一项恒真的条件。这里讨论的是 2.0211 的依赖，3.24 的描述在句内另作处理。

### 2903

推论　[`contingentEnds`](../../PhilosophyLean/LanguageConstruction.lean#L6372) · [原书 4.0641](../Tractatus-lines.md#40641)

设名称附有的条件各自可以落空。前述二元句的否定恰在整个空间中原句真域以外为真，当且仅当两名都无附加条件。

~~~text
∀(S, A, O : 𝒰) (obj : S → O) (req : S → Option(Formula(A))) (testRel : O → O → Formula(A)) (x, y : S) . (∀(i : S) (q : Formula(A)) . req(i) = some(q) ⟶ (∃(w : A → 𝔹) . ¬Ground(q, w))) ⟶ ((∀(w : A → 𝔹) . negative(readPair(obj, req, testRel, x, y), w) = some(true) ↔ readPair(obj, req, testRel, x, y, w) ≠ some(true)) ↔ req(x) = none ∧ req(y) = none)
~~~

**范围**　合用 2900 和 2902。若其中一项条件恒真，有条件仍可处处取得所指。

## 所设想的世界和现实共有的形式

[2.022–2.0231、2.024–2.0272](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> mit der wirklichen gemein haben muss

2.022 说，无论设想的世界同现实有多大差异，它仍须同现实有某种共同的形式。下一条紧接着说，这个固定的形式正由对象构成。至于物质性质，要到对象实际怎样配置时才形成。

### 2904

推论　[`theFixedAndTheChanging`](../../PhilosophyLean/LanguageConstruction.lean#L6388) · [原书 2.0271](../Tractatus-lines.md#20271)

设每个设想的世界同现实共有那些对象。一项配置在一个世界里成立，在另一个里不成立。两世界所有的对象仍相同，成立的配置却不会全相同。

~~~text
∀(W, O, A : 𝒰) (present : W → O → Prop) (obtains : W → A → Prop) (actual, u, v : W) . (∀(w : W) (o : O) . present(w,o) ↔ present(actual,o)) ⟶ (∃(a : A) . obtains(u,a) ∧ ¬obtains(v,a)) ⟶ (∀(o : O) . present(u,o) ↔ present(v,o)) ∧ ¬(∀(a : A) . obtains(u,a) ↔ obtains(v,a))
~~~

**范围**　把共有的形式落实为同一批对象，依 2.023。哪一项配置有变动由前提另给。

### 2905

推论　[`objectsAndFixedForm`](../../PhilosophyLean/LanguageConstruction.lean#L8578) · [原书 2.026](../Tractatus-lines.md#2026)

每个设想的世界都与现实有一个共同的固定形式。若只有存在对象才能有固定形式，现实和每个设想的世界便都得有对象。

~~~text
∀(W, O, F : 𝒰) (form : W → F → Prop) (object : W → O → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . form(actual,f) ∧ form(w,f)) ⟶ (∀(w : W) (f : F) . form(w,f) ⟶ (∃(x : O) . object(w,x))) ⟶ (∀(w : W) . (∃(x : O) . object(actual,x)) ∧ (∃(x : O) . object(w,x)))
~~~

**范围**　第二项前提取自 2.026。比较两端都用上了它，尚未用到任何关于哪些事态已经成立的判断。

### 2906

推论　[`oneCatalogue`](../../PhilosophyLean/LanguageConstruction.lean#L8588) · [原书 2.022](../Tractatus-lines.md#2022)

若各世界同现实各有一个共同的形式，且凡表出现实形式的写法都给出相同的可能结构，便可选定一种写法，使每个世界都有一种写法同它逐项相合。

~~~text
∀(W, F, A : 𝒰) (has : W → F → Prop) (permits : F → A → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . has(actual, f) ∧ has(w, f)) ⟶ (∀(f, g : F) . has(actual, f) ⟶ has(actual, g) ⟶ (∀(a : A) . permits(f, a) ↔ permits(g, a))) ⟶ (∃(f : F) . has(actual, f) ∧ (∀(w : W) . ∃(g : F) . has(w, g) ∧ (∀(a : A) . permits(f, a) ↔ permits(g, a))))
~~~

**范围**　按 2.033，以结构的可能性来说明形式。这里容许同一形式有不止一种写法。

## 对象能成为事态的成分

[2.01–2.013、2.0141、2.023、2.033](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>)

> der Bestandteil eines Sachverhaltes sein zu können

2.011 说的是能成为事态的成分。按 2.013，物处在可能事态的空间里，可以设想这个空间空着，却不能撇开这个空间来想物。下面用二元结合说明这两句怎样接得起来。

### 2907

概念与条件　[`recoverDomain`](../../PhilosophyLean/LanguageConstruction.lean#L8612) · [原书 2.011](../Tractatus-lines.md#2011)

在只取二元结合的读法下，一物在对象域里，恰在它能占据某个可能的对象对中的一个位置时。

~~~text
∀(O : 𝒰) (d : Field(O)) (o : O) . present(d, o) ↔ incident(possible(d), o)
~~~

**范围**　一方面，凡可能的结合都有对象作成分。另一方面，物按 2.011 须能成为事态的成分。

### 2908

推论　[`emptySpaceOfPossibilities`](../../PhilosophyLean/LanguageConstruction.lean#L8678) · [原书 2.013](../Tractatus-lines.md#2013)

给定一个对象，即便一个结合都不成立，仍有这件物能够参与的结合。取这样一项结合，物在其中有位置，结合却不成立。

~~~text
∀(O : 𝒰) (d : Field(O)) (x : O) (obtains : O × O → Prop) . Field.present(d,x) ⟶ (∀(p : O × O) . ¬obtains(p)) ⟶ (∃(p : O × O) . Field.possible(d,p) ∧ (π₁(p) = x ∨ π₂(p) = x) ∧ ¬obtains(p))
~~~

**范围**　依 2.013 让可能事态的空间空着。空着时没有实际成立的结合，可结合的方式仍在。

### 2909

推论　[`domainTransfer`](../../PhilosophyLean/LanguageConstruction.lean#L8621) · [原书 2.0141](../Tractatus-lines.md#20141)

若一个满射在两个方向都保持各对能否结合不变，那么一项在原来对象域中，恰在它所对应的项在新对象域中时。

~~~text
∀(O, P : 𝒰) (d : Field(O)) (e : Field(P)) (f : O → P) . (∀(b : P) . ∃(a : O) . f(a) = b) ⟶ (∀(x, y : O) . possible(d, ⟨x, y⟩) ↔ possible(e, ⟨f(x), f(y)⟩)) ⟶ (∀(o : O) . present(d, o) ↔ present(e, f(o)))
~~~

**范围**　这是把二元表示里的对应关系写清。从新的一对往回找，须能为另一端找到原像，无须先假定一一对应。

### 2910

推论　[`fixedDomain`](../../PhilosophyLean/LanguageConstruction.lean#L8641) · [原书 2.023](../Tractatus-lines.md#2023)

若各世界里可能的结合都同现实一样，则任意两个世界的对象域也相同。

~~~text
∀(W, O : 𝒰) (d : W → Field(O)) (actual : W) . (∀(w : W) (p : O × O) . possible(d(actual), p) ↔ possible(d(w), p)) ⟶ (∀(u, v : W) (o : O) . present(d(u), o) ↔ present(d(v), o))
~~~

**范围**　沿用同一批对象标明位置，再用上 2.011。能进入结合的物也就随全部可能的结合一起定了下来。

### 2911

推论　[`catalogueObjects`](../../PhilosophyLean/LanguageConstruction.lean#L8649) · [原书 2.023](../Tractatus-lines.md#2023)

设每个世界都至少有一种形式同现实共有。再设对每个世界，它所具有的每一种形式都完整列出该世界可能的对象对。那么现实具有的一种形式可列出各世界全部可能的对象对，各世界的对象域也相同。

~~~text
∀(W, F, O : 𝒰) (d : W → Field(O)) (has : W → F → Prop) (permits : F → O × O → Prop) (actual : W) . (∀(w : W) . ∃(f : F) . has(actual, f) ∧ has(w, f)) ⟶ (∀(w : W) (f : F) . has(w, f) ⟶ (∀(p : O × O) . permits(f, p) ↔ possible(d(w), p))) ⟶ (∃(f : F) . has(actual, f) ∧ (∀(w : W) (p : O × O) . permits(f, p) ↔ possible(d(w), p))) ∧ (∀(u, v : W) (o : O) . present(d(u), o) ↔ present(d(v), o))
~~~

**范围**　合用 2906、2910。二元结合已足以表出可能事态，并且每个物都能进入一种结合，是这一步用到的条件。

### 2912

推论　[`knowingPossibleOccurrences`](../../PhilosophyLean/LanguageConstruction.lean#L8666) · [原书 2.0123](../Tractatus-lines.md#20123)

若认识对象须知道它的一切可能的出现方式，那么发现一种从前不知道的可能结合，就表明从前还谈不上这样认识该对象。

~~~text
∀(O : 𝒰) (d : Field(O)) (knowObject : O → Prop) (knowPossible : O × O → Prop) . (∀(o : O) (p : O × O) . knowObject(o) ⟶ Field.possible(d,p) ⟶ (π₁(p) = o ∨ π₂(p) = o) ⟶ knowPossible(p)) ⟶ (∀(x : O) . (∃(p : O × O) . Field.possible(d,p) ∧ (π₁(p) = x ∨ π₂(p) = x) ∧ ¬knowPossible(p)) ⟶ ¬knowObject(x))
~~~

**范围**　这里新发现的是一种可能性。新发现某个结合实际成立，并不触及 2.0123 这句话。

## 物质性质随配置而定

[2.0231、2.0271–2.0272，参 1.21](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> keine materiellen Eigenschaften bestimmen

2.0231 把物质性质的形成归给对象的配置。用一个可能结合说明，在固定对象和它们的结合方式以后，仍须知道该结合有没有实现。

### 2913

推论　[`formAndMaterialProperty`](../../PhilosophyLean/LanguageConstruction.lean#L8727) · [原书 2.0231](../Tractatus-lines.md#20231)

设一种性质恰在某个可能的配置成立时才有。给定任一容许的世界，仍能保持对象的形式不变，只改变这个配置成立与否，使该性质的有无也随之而变。

~~~text
∀(O, K : 𝒰) (_inst : DecidableEq(O)) (l, r : O → K → Prop) (p : O × O) (quality : (O × O → 𝔹) → Prop) . fits(l,r,p) ⟶ (∀(v : O × O → 𝔹) . legal(l,r,v) ⟶ (quality(v) ↔ v(p) = true)) ⟶ (∀(w : O × O → 𝔹) . legal(l,r,w) ⟶ (∃(v : O × O → 𝔹) . legal(l,r,v) ∧ (∀(q : O × O) . q ≠ p ⟶ v(q) = w(q)) ∧ (quality(v) ↔ ¬quality(w))))
~~~

**范围**　取一种只由这一项配置决定的性质作说明。对象可判等，用到 1.21 容许的单项变动。

## 以描述从诸物中指出一物

[2.0233–2.02331，参 5.5302](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>)

> durch eine Beschreibung aus den anderen herausheben

2.0233 先撇开外在性质，说同一逻辑形式的两件物只有数的区别。2.02331 转到凭性质指出其中一个。把这段话用到由若干记号写成的描述，还要分清，所说的性质已经足以区别对象，还是得把全部性质一同取来才能区别。

### 2914

推论　[`twinBarrier`](../../PhilosophyLean/LanguageConstruction.lean#L1701) · [原书 2.02331](../Tractatus-lines.md#202331)

另有一物与所指的物有别，却在所有可用的性质上都相同。就不能用这些性质组成的真值函项单独挑出所指的物。

~~~text
∀(O, I : 𝒰) (f : O → I → 𝔹) (a, b : O) . b ≠ a ⟶ (∀(i : I) . f(a, i) = f(b, i)) ⟶ (∀(p : Formula(I)) . ¬Singles(λ(x : O) . Ground(p, f(x)), a))
~~~

**范围**　用来描述的每项性质都相同，依它们求真假的复合句也相同。两物有别取作前提。

### 2915

概念与条件　[`allMarks`](../../PhilosophyLean/LanguageConstruction.lean#L1711) · [原书 2.02331](../Tractatus-lines.md#202331)

若容许按全部性质作任意判断，就能单独指出一物，当且仅当没有另一物具备同一整套性质。

~~~text
∀(O, I : 𝒰) (f : O → I → 𝔹) (a : O) . (∃(P : (I → 𝔹) → Prop) . Singles(λ(x : O) . P(f(x)), a)) ↔ (∀(b : O) . (∀(i : I) . f(b, i) = f(a, i)) ⟶ b = a)
~~~

**范围**　要求每项都与该物相合即可。这里一次说到的性质可能有无穷多项。

### 2916

辅助引理　[`bounded`](../../PhilosophyLean/LanguageConstruction.lean#L1722) · [原书 2.02331](../Tractatus-lines.md#202331)

把性质用自然数编号。每个有限真值公式都有一个上界，凡在界下各项相合的赋值，在这个公式上也相合。

~~~text
∀(p : Formula(ℕ)) . ∃(n : ℕ) . ∀(u, v : ℕ → 𝔹) . (∀(i : ℕ) . i < n ⟶ u(i) = v(i)) ⟶ eval(u, p) = eval(v, p)
~~~

**范围**　先给公式，就能给出界限。5.501 另容许用函数或形式律给出一系列句子。

### 2917

例证　[`uniqueButNoFiniteDescription`](../../PhilosophyLean/LanguageConstruction.lean#L1746) · [原书 2.02331](../Tractatus-lines.md#202331)

让目标有全部性质，其余第 n 件物只缺第 n 项性质。用全部性质能指出目标，任何一个有限真值公式却都做不到。

~~~text
Singles(λ(x : Option(ℕ)) . ∀(i : ℕ) . marks(x, i) = true, none) ∧ (∀(p : Formula(ℕ)) . ¬Singles(λ(x : Option(ℕ)) . Ground(p, marks(x)), none))
~~~

**范围**　这是把描述限于有限个记号组成的真值公式后所得的例子。每给一式，都还有别物只在式子未用到的一项上同目标有别。若可总括这些性质，便已有第一种描述。

## 实体的存立不依赖于什么是实情

[2.021、2.024–2.0271](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=98>)

> unabhängig von dem was der Fall ist

2.021 说对象构成世界的实体，因而不能是复合的。2.024 又说明，实体的存立独立于什么是实情。要从后一句读出前一句，须说明复合物的存在怎样有赖于成分间的某种结合。

### 2918

推论　[`unchangingItem`](../../PhilosophyLean/LanguageConstruction.lean#L8692) · [原书 2.024](../Tractatus-lines.md#2024)

若每个复合物的存在都有赖于某一特定的配置实际成立，则在一切容许的世界中都存在的项不能是复合物。

~~~text
∀(K, O, A : 𝒰) (l, r : O → K → Prop) (existsAt : A → (O × O → 𝔹) → Prop) (complex : A → Prop) . (∀(a : A) . complex(a) ⟶ (∃(p : O × O) . ∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ existsAt(a, w) ⟶ w(p) = true)) ⟶ (∀(a : A) . (∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ existsAt(a, w)) ⟶ ¬complex(a))
~~~

**范围**　这里容许一个配置也不成立的情形。复合物的存在须以某项配置成立为条件，是读这段论证时所加的前提。

### 2919

推论　[`separateFailure`](../../PhilosophyLean/LanguageConstruction.lean#L8704) · [原书 2.024](../Tractatus-lines.md#2024)

若每项条件各有一个容许的世界使之落空，那么处处存在的东西就不可能以其中某一项为存在的必要条件。

~~~text
∀(W, A : 𝒰) (world : W → Prop) (occurs : W → A → Prop) . (∀(a : A) . ∃(w : W) . world(w) ∧ ¬occurs(w, a)) ⟶ (∀(existsAt : W → Prop) . (∀(w : W) . world(w) ⟶ existsAt(w)) ⟶ ¬(∃(a : A) . ∀(w : W) . world(w) ⟶ existsAt(w) ⟶ occurs(w, a)))
~~~

**范围**　给定哪一项，再取它落空的情形。无需所有条件一同落空。

### 2920

推论　[`whyObjectsAreSimple`](../../PhilosophyLean/LanguageConstruction.lean#L8715) · [原书 2.021](../Tractatus-lines.md#2021)

若每个对象都不依实情而存立，每个复合物的存在却离不开某项特定配置，且任一配置都可落空，那么对象不能是复合物。

~~~text
∀(W, A, O : 𝒰) (world : W → Prop) (obtains : W → A → Prop) (object, complex : O → Prop) (existsAt : O → W → Prop) . (∀(a : A) . ∃(w : W) . world(w) ∧ ¬obtains(w,a)) ⟶ (∀(x : O) . object(x) ⟶ (∀(w : W) . world(w) ⟶ existsAt(x,w))) ⟶ (∀(x : O) . complex(x) ⟶ (∃(a : A) . ∀(w : W) . world(w) ⟶ existsAt(x,w) ⟶ obtains(w,a))) ⟶ (∀(x : O) . object(x) ⟶ ¬complex(x))
~~~

**范围**　合用 2.021、2.024 和 2919。正是关于复合物的这项前提把 2.0201 的分析同实体的存立联系起来。

## 事态的不成立和彼此独立

[2.04–2.063，参 1.21、4.27–4.28](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=98>)

> Die Sachverhalte sind von einander unabhängig

2.05 先把不成立的事态也从成立者的全体确定下来。2.062 接着说，给定一个事态成立或不成立，不能据此推出另一个的成立或不成立。前句用到已列尽成立者，后句只给定其中一项。

### 2921

概念与条件　[`negativeFromPositive`](../../PhilosophyLean/LanguageConstruction.lean#L8746) · [原书 2.05](../Tractatus-lines.md#205)

若双方全部肯定事实相同，成立的事态在各自那里都可能，那么两边的否定事实也完全相同，恰在可能事态的范围相同时。

~~~text
∀(A : 𝒰) (r, s : A → Prop) (w, v : A → 𝔹) . (∀(a : A) . w(a) = true ↔ v(a) = true) ⟶ (∀(a : A) . w(a) = true ⟶ r(a)) ⟶ (∀(a : A) . v(a) = true ⟶ s(a)) ⟶ ((∀(p : A) . negativeFact(r, w, p) ↔ negativeFact(s, v, p)) ↔ (∀(p : A) . r(p) ↔ s(p)))
~~~

**范围**　一边独有的可能事态不会已经成立，便只在这一边算作否定事实。2887 已把可能的范围固定下来。

### 2922

推论　[`anyTwo`](../../PhilosophyLean/LanguageConstruction.lean#L8768) · [原书 2.061](../Tractatus-lines.md#2061)

若已有一个容许的情形，并能只改任意一项，则不同的两个事态，任取它们各自成立或不成立的搭配，都能实现。

~~~text
∀(A : 𝒰) (ok : (A → 𝔹) → Prop) . (∃(w : A → 𝔹) . ok(w)) ⟶ independentSteps(ok) ⟶ (∀(a, b : A) . a ≠ b ⟶ (∀(i, j : 𝔹) . ∃(w : A → 𝔹) . ok(w) ∧ w(a) = i ∧ w(b) = j))
~~~

**范围**　先定第一项，再在保持它不变的条件下定第二项。两项的四种配合由此都能给出。

### 2923

推论　[`noInferenceFromAnother`](../../PhilosophyLean/LanguageConstruction.lean#L8785) · [原书 2.062](../Tractatus-lines.md#2062)

对两个不同的事态，给定前一个成立或不成立，都不能由此推出后一个成立，也不能推出它不成立。

~~~text
∀(A : 𝒰) (ok : (A → 𝔹) → Prop) . (∃(w : A → 𝔹) . ok(w)) ⟶ independentSteps(ok) ⟶ (∀(a, b : A) . a ≠ b ⟶ (∀(i, j : 𝔹) . ¬(∀(w : A → 𝔹) . ok(w) ⟶ w(a) = i ⟶ w(b) = j)))
~~~

**范围**　不论指定的结论是哪一种，2922 都给出前件照旧而结论相反的情形。这里仅从一个事态出发。

### 2924

推论　[`combinationsOfStates`](../../PhilosophyLean/LanguageConstruction.lean#L8795) · [原书 4.27](../Tractatus-lines.md#427)

给定一种容许的情形，若可单独改变任意一个事态，就能把有限列表中的各项改成指定的情形，列表以外仍全照旧。

~~~text
∀(A : 𝒰) (ok : (A → 𝔹) → Prop) . independentSteps(ok) ⟶ (∀(w, target : A → 𝔹) . ok(w) ⟶ (∀(entries : List(A)) . ∃(u : A → 𝔹) . ok(u) ∧ (∀(a : A) . a ∈ entries ⟶ u(a) = target(a)) ∧ (∀(a : A) . a ∉ entries ⟶ u(a) = w(a))))
~~~

**范围**　依列表归纳，从 1.21 的单项改变接到 4.27 的各种组合。同一项若在列表里出现几次，都取同一个指定值。

## 图像要素同事物的配属

[2.11–2.1515、2.201–2.222](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=99>)

> Die abbildende Beziehung besteht aus den Zuordnungen

图像中确有一种排列。它把哪一种情形表现出来，还在于各个要素同事物怎样配属。2.1512–2.1515 先用尺上的刻线与被量物的接触说明，再把配属比作图像要素伸出的触须。

### 2925

例证　[`pictureBipolar`](../../PhilosophyLean/LanguageConstruction.lean#L77) · [原书 2.13](../Tractatus-lines.md#213)

给两个位置上的记号定了所指，表示这两个对象如此结合的基本命题就在有的赋值下真，有的赋值下假。

~~~text
∀(O, S : 𝒰) (name : S → O) (sign : S × S) . (∃(w : O × O → 𝔹) . Ground(atom(pairMap(name, sign)), w)) ∧ (∃(w : O × O → 𝔹) . ¬Ground(atom(pairMap(name, sign)), w))
~~~

**范围**　图像的安排与要素的配属不动。容许一切真假配法，就能改变相应的事态成立与否。

### 2926

推论　[`correlationsInAPicture`](../../PhilosophyLean/LanguageConstruction.lean#L8918) · [原书 2.1513](../Tractatus-lines.md#21513)

固定图上各处的安排。按第一种配属同实情相合，改按另一种配属也相合，恰在图中每处两种配属所及的事态都同样成立或同样不成立时。

~~~text
∀(A, I : 𝒰) (π, ρ : I → A) (mark : I → 𝔹) (actual : A → 𝔹) . matchesAt(π,mark,actual) ⟶ (matchesAt(ρ,mark,actual) ↔ (∀(i : I) . actual(π(i)) = actual(ρ(i))))
~~~

**范围**　配属按 2.1513 是图像的一部分。这里比较两幅图与同一实情相不相合，尚未说二者意义相同。

### 2927

概念与条件　[`possiblePicture`](../../PhilosophyLean/LanguageConstruction.lean#L8832) · [原书 2.151](../Tractatus-lines.md#2151)

依同一配属，图中落在同一事态上的要求一致，并且凡画作成立的结合都可能，恰在有一种容许的情形能同整幅安排相合时。

~~~text
∀(K, O, I : 𝒰) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∃(w : O × O → 𝔹) . legal(l, r, w) ∧ matchesAt(π, mark, w)) ↔ coherent(π, mark) ∧ (∀(i : I) . mark(i) = true ⟶ fits(l, r, π(i)))
~~~

**范围**　让且只让要求成立的项成立即可。这里只查能否一同满足。每个画出的位置本身是否都可能，留到下一步。

### 2928

推论　[`possibilityOfEachArrangement`](../../PhilosophyLean/LanguageConstruction.lean#L8857) · [原书 2.203](../Tractatus-lines.md#2203)

若每处都对应一种可能的结合，同一结合上的要求也不冲突，就有同图相合的情形。图上任何一项画作没有成立的结合，还能单独改成成立，所有不同于这一结合的结合照旧。

~~~text
∀(K, O, I : 𝒰) (_inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l,r,π(i))) ⟶ coherent(π,mark) ⟶ (∃(w : O × O → 𝔹) . legal(l,r,w) ∧ matchesAt(π,mark,w) ∧ (∀(i : I) . mark(i) = false ⟶ (∃(v : O × O → 𝔹) . legal(l,r,v) ∧ v(π(i)) = true ∧ (∀(p : O × O) . p ≠ π(i) ⟶ v(p) = w(p)))))
~~~

**范围**　图上若有几处表示同一结合，改动同时涉及这几处。2.201 也说到事态不成立。这里把它当作某个可能结合的不成立，用 1.21 允许的单项变动和对象的可判等性。

## 图像须同现实相比较

[2.222–2.225、3.01–3.05](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=101>)

> mit der Wirklichkeit vergleichen

一幅图凭描画形式已经表出它所表出的东西。它画得对不对，则看这幅图的意义同现实相不相合。3.01 又把全部真思想合在一起说成一幅世界的图。

### 2929

概念与条件　[`twoComparisons`](../../PhilosophyLean/LanguageConstruction.lean#L8876) · [原书 2.224](../Tractatus-lines.md#2224)

每处所画的结合都可能，对象可判等。指定其中一处，图中各项要求彼此一致，恰在有两个容许的世界，一个相合，一个不合，而且只在该处对应的事态上有别时。

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l, r, π(i))) ⟶ (∀(i : I) . coherent(π, mark) ↔ (∃(w, v : O × O → 𝔹) . legal(l, r, w) ∧ legal(l, r, v) ∧ matchesAt(π, mark, w) ∧ ¬matchesAt(π, mark, v) ∧ (∀(q : O × O) . q ≠ π(i) ⟶ v(q) = w(q))))
~~~

**范围**　先取得相合的世界，依 1.21 改这一处。图本身保留原样，便可说明 2.224 所说单从图还看不出它的真假。

### 2930

概念与条件　[`comparisonNeeded`](../../PhilosophyLean/LanguageConstruction.lean#L8899) · [原书 2.223](../Tractatus-lines.md#2223)

若图中所示的结合都可能、标记一致、对象可判等，则知道一批结合成立与否足以确定这幅图的真假，恰在这批结合包含每处所画的结合时。

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) (mark : I → 𝔹) . (∀(i : I) . fits(l, r, π(i))) ⟶ coherent(π, mark) ⟶ (∀(seen : O × O → Prop) . sufficient(l, r, π, mark, seen) ↔ (∀(i : I) . seen(π(i))))
~~~

**范围**　所谓足以确定，是说凡在这些结合上一致的世界，图像的真假也一致。必要性用到所画各项能独立改变。

### 2931

概念与条件　[`truePictures`](../../PhilosophyLean/LanguageConstruction.lean#L8927) · [原书 3.01](../Tractatus-lines.md#301)

只取每次肯定一项结合的图。所有真图合起来足以确定世界，恰在每个可能的结合都有这样的图表示时。

~~~text
∀(K, O, I : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (π : I → O × O) . (∀(w, v : O × O → 𝔹) . legal(l, r, w) ⟶ legal(l, r, v) ⟶ (∀(i : I) . w(π(i)) = true ↔ v(π(i)) = true) ⟶ (∀(p : O × O) . w(p) = v(p))) ↔ (∀(p : O × O) . fits(l, r, p) ⟶ (∃(i : I) . π(i) = p))
~~~

**范围**　3.01 说的是一切真思想。这里限于单项肯定，对象可判等。若漏掉一个可能结合，依 1.21 可单改这一项而不改变已有图的真假。

### 2932

推论　[`againstLaw`](../../PhilosophyLean/LanguageConstruction.lean#L8954) · [原书 3.0321](../Tractatus-lines.md#30321)

若给定一个合乎结构条件却违反某条定律的情形，就能把它画出，使它同图相合，所有合乎该定律的容许情形都与图不合。

~~~text
∀(K, O : 𝒰) (inst : DecidableEq(O)) (l, r : O → K → Prop) (law : (O × O → 𝔹) → Prop) (u : O × O → 𝔹) . legal(l, r, u) ⟶ ¬law(u) ⟶ ([π : {p : O × O | fits(l, r, p)} → O × O ≔ λ(p : {p : O × O | fits(l, r, p)}) . val(p)] ∃(mark : {p : O × O | fits(l, r, p)} → 𝔹) . matchesAt(π, mark, u) ∧ (∀(w : O × O → 𝔹) . legal(l, r, w) ⟶ law(w) ⟶ ¬matchesAt(π, mark, w)))
~~~

**范围**　图用到每个可能的位置。对象可判等。以哪些位置可用表示几何的限制，在这些位置上哪些情形合乎自然规律另由物理定律说明。

## 句子记号本身是一件事实

[3.12–3.1432、3.21，参 4.04](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=102>)

> Das Satzzeichen ist eine Tatsache

3.141 把语句同乐曲主题相比。3.1431 换作桌、椅、书，要看它们彼此怎样摆放。到 3.1432，正是记号「a」和「b」相互处在一定关系之中，才说出了 aRb。

### 2933

推论　[`signsInRelation`](../../PhilosophyLean/LanguageConstruction.lean#L85) · [原书 3.1432](../Tractatus-lines.md#31432)

把两个名称所指的对象按名称在句子中的位置排列。若第一个对象与第二个有这种关系，反向却没有，那么按原排列得真，把两个记号调换位置就得假，两个记号也有别。

~~~text
∀(O, S : 𝒰) (name : S → O) (a, b : S) (w : O × O → 𝔹) . w(⟨name(a),name(b)⟩) = true ⟶ w(⟨name(b),name(a)⟩) = false ⟶ Ground(Formula.atom(pairMap(name,⟨a,b⟩)),w) ∧ ¬Ground(Formula.atom(pairMap(name,⟨b,a⟩)),w) ∧ a ≠ b
~~~

**范围**　只在给出的关系实例有方向时作此推论。3.1432 用「a」与「b」的关系说出两个对象的关系。

### 2934

推论　[`notesInATheme`](../../PhilosophyLean/LanguageConstruction.lean#L9532) · [原书 3.141](../Tractatus-lines.md#3141)

两个音有别。若一种写法交换二音后仍旧一样，便不能凭这种写法读出它们按什么次序出现。

~~~text
∀(N, D : 𝒰) (written : N × N → D) (x, y : N) . x ≠ y ⟶ written(⟨x,y⟩) = written(⟨y,x⟩) ⟶ ¬readable(written,id)
~~~

**范围**　3.141 说乐曲主题并非音的混合。这里只取两个位置，说明只列出有哪些音会略去怎样排列。

### 2935

推论　[`projectionTruth`](../../PhilosophyLean/LanguageConstruction.lean#L104) · [原书 3.12](../Tractatus-lines.md#312)

若按一种对应关系替换每个基本句，两边基本句在各自赋值下同真同假，那么每个复合句的真值也不变。

~~~text
∀(A, B : 𝒰) (f : A → B) (w : B → 𝔹) (v : A → 𝔹) . (∀(a : A) . w(f(a)) = v(a)) ⟶ (∀(p : Formula(A)) . eval(w, recode(f, p)) = eval(v, p))
~~~

**范围**　真值运算这一层另据 5 和 5.3。从已解释的基本句出发，按否定、析取和联合否定逐层传下去。这一步无须能从替换后的句子还原每个原句。

## 描述落空时否定的辖域

[3.24、2.0201](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>)

> Der Komplex kann nur durch seine Beschreibung gegeben sein

3.24 先说描述可能合也可能不合，又说谈到的复合物不存在时，句子只是假的。依 2.0201 展开句子时，须看否定落在整项断言上，还是保留描述而只否定其余成分。

### 2936

推论　[`scopeOfFailure`](../../PhilosophyLean/LanguageConstruction.lean#L9225) · [原书 3.24](../Tractatus-lines.md#324)

若描述 q 为假，否定「q 与 p 都真」就是真，肯定「q 真而 p 假」却是假。

~~~text
∀(A : 𝒰) (q, p : Formula(A)) (w : A → 𝔹) . ¬Ground(q, w) ⟶ Ground(neg(both(q, p)), w) ∧ ¬Ground(both(q, neg(p)), w)
~~~

**范围**　后一种写法仍然断定 q。这里把 3.24 的肯定句展开以后，再分辨两种否定的作用范围。

## 无限复杂的事实与一列真值条件

[4.221–4.2211、5.501、5.52–5.521](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=120>)

> auch dann müsste es Gegenstände und Sachverhalte geben

4.2211 让事实包含无穷多事态，事态又包含无穷多对象，仍要有事态与对象。另依 5.501 取能按一条规则列出的句子，说明用全称条件说到它们全体和用有限个真值联结词逐个接起来有何差别。

### 2937

辅助引理　[`tailStep`](../../PhilosophyLean/LanguageConstruction.lean#L1770) · [原书 5.521](../Tractatus-lines.md#5521)

从第 n 项起全真，恰在第 n 项真、从下一项起也全真时。

~~~text
∀(w : ℕ → 𝔹) (n : ℕ) . tailTruth(w, n) ↔ w(n) = true ∧ tailTruth(w, n + 1)
~~~

**范围**　取可以依次列出的一族句子。这一步从已经给定的全称条件中取出一项。

### 2938

推论　[`greatestReading`](../../PhilosophyLean/LanguageConstruction.lean#L1781) · [原书 5.521](../Tractatus-lines.md#5521)

设在每一处，某项要求都可展开为此处真且下一处仍满足这项要求。若它在 n 处满足，则从 n 起各处都真。

~~~text
∀(w : ℕ → 𝔹) (s : ℕ → Prop) . (∀(n : ℕ) . s(n) ↔ w(n) = true ∧ s(n + 1)) ⟶ (∀(n : ℕ) . s(n) ⟶ tailTruth(w, n))
~~~

**范围**　任给其中一项，只要把要求展开有限次就能到达那一项。编号只是用来说明这一步。

### 2939

推论　[`infiniteComplexity`](../../PhilosophyLean/LanguageConstruction.lean#L1795) · [原书 4.2211](../Tractatus-lines.md#42211)

若任何有限清单都列不尽一件事实所含的事态，任何一项这样的事态中所含的对象也都列不尽，那么给定两份有限清单，仍有清单外的一个事态，其中又有清单外的一个对象。

~~~text
∀(A, O : 𝒰) (inFact : A → Prop) (inState : O → A → Prop) . (∀(xs : List(A)) . ∃(a : A) . inFact(a) ∧ a ∉ xs) ⟶ (∀(a : A) . inFact(a) ⟶ (∀(ys : List(O)) . ∃(o : O) . inState(o,a) ∧ o ∉ ys)) ⟶ (∀(xs : List(A)) (ys : List(O)) . ∃(a : A) (o : O) . inFact(a) ∧ inState(o,a) ∧ a ∉ xs ∧ o ∉ ys)
~~~

**范围**　两份清单都取空，就有 4.2211 所说的事态和对象。这里没有假定它们全体能按自然数次序列出。

### 2940

推论　[`noFiniteExpansion`](../../PhilosophyLean/LanguageConstruction.lean#L1807) · [原书 5.521](../Tractatus-lines.md#5521)

仅用编号的原子和有限次真值联结，写不出一个在一切赋值下恰好表示全列都真的公式。

~~~text
∀(p : Formula(ℕ)) . ¬(∀(w : ℕ → 𝔹) . Ground(p, w) ↔ tailTruth(w, 0))
~~~

**范围**　2916 给每个有限式一个界限。在界外取一项改成假，这个式子察觉不了。用量词一并说到整列是另有的办法。

## 名称和定义所指的路

[3.201–3.203、3.23–3.263，参 4.2211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>)

> die Definitionen weisen den Weg

3.26 说名称无法再依定义分解，3.261 说已定义的记号通过定义它的记号有所指。将这种分析写为一个记号向它的成分逐步展开，先考察沿成分往下追所到的末项。

### 2941

推论　[`terminalBelow`](../../PhilosophyLean/LanguageConstruction.lean#L6406) · [原书 3.26](../Tractatus-lines.md#326)

若直接成分对整体的关系良基，便可从任一项经零步或若干步分解到没有直接成分的一项。

~~~text
∀(S : 𝒰) (part : S → S → Prop) . WellFounded(part) ⟶ (∀(a : S) . ∃(b : S) . Below(part, b, a) ∧ ¬(∃(c : S) . part(c, b)))
~~~

**范围**　良基性由这里的重建另给。同一层可以有无穷多个成分。到达末项后还须给它解释。

### 2942

推论　[`readingUnique`](../../PhilosophyLean/LanguageConstruction.lean#L6418) · [原书 3.23](../Tractatus-lines.md#323)

固定一种良基分解。若在任一处，两种读法在直接成分上一致就能使它们在该处也一致，那么两种读法处处相同。

~~~text
∀(S, B : 𝒰) (part : S → S → Prop) . WellFounded(part) ⟶ (∀(u, v : S → B) . (∀(s : S) . (∀(t : S) . part(t, s) ⟶ u(t) = v(t)) ⟶ u(s) = v(s)) ⟶ (∀(s : S) . u(s) = v(s)))
~~~

**范围**　末项没有直接成分，条件已要求两种读法在那里相同。3.25 还说完整分析本身只有一个。

### 2943

推论　[`primitiveAtTheEnd`](../../PhilosophyLean/LanguageConstruction.lean#L6425) · [原书 3.263](../Tractatus-lines.md#3263)

若沿成分分解是良基的，不能再分的成分都是原始记号，并且这些记号已配到对象，则从每个待分析的表达式都能到达已有所指的原始记号。

~~~text
∀(S, O : 𝒰) (part : S → S → Prop) (primitive : S → Prop) (denotes : S → O → Prop) . WellFounded(part) ⟶ (∀(b : S) . ¬(∃(c : S) . part(c,b)) ⟶ primitive(b)) ⟶ (∀(b : S) . primitive(b) ⟶ (∃(o : O) . denotes(b,o))) ⟶ (∀(a : S) . ∃(b : S) (o : O) . Below(part,b,a) ∧ primitive(b) ∧ denotes(b,o))
~~~

**范围**　先用 2941 取末项。再依 3.201–3.203 给出它作为名称的条件。3.263 另谈怎样说明原始记号的意义。

## 一句话只有一个完全分析

[3.25–3.261、3.3442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>)

> eine und nur eine vollständige Analyse

把 3.25 的「一个」具体读作，同一句沿不同的定义展开到再不能展开时，所得的式子相同。3.3442 还说复合物的记号不能因所在的句子不同而任意拆解。下面的汇合条件说明这项读法对每一步有什么要求。

### 2944

辅助引理　[`concatenate`](../../PhilosophyLean/LanguageConstruction.lean#L8981) · [原书 3.25](../Tractatus-lines.md#325)

能由丙展开到乙，又能从乙展开到甲，就能从丙展开到甲。

~~~text
∀(S : 𝒰) (r : S → S → Prop) (a, b, c : S) . Below(r, a, b) ⟶ Below(r, b, c) ⟶ Below(r, a, c)
~~~

**范围**　这里允许零步。式中先写结果，后写起点。

### 2945

推论　[`necessaryJoin`](../../PhilosophyLean/LanguageConstruction.lean#L8989) · [原书 3.25](../Tractatus-lines.md#325)

若每个表达式都有唯一一个可达的终式，那么同一表达式分出的两种第一步可以继续展开到同一个式子。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . uniqueAnalysis(r) ⟶ localJoin(r)
~~~

**范围**　分别从两个后继取终式。二者又都是原式的终式，便只能相同。

### 2946

推论　[`joiningSuffices`](../../PhilosophyLean/LanguageConstruction.lean#L9001) · [原书 3.25](../Tractatus-lines.md#325)

若展开关系良基，且每处的两种第一步都可继续汇合，那么每个表达式都有且只有一个可达的终式。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . WellFounded(r) ⟶ localJoin(r) ⟶ uniqueAnalysis(r)
~~~

**范围**　从汇合处再取一个终式。分别在两条路上归纳，便知两边原来得到的终式都等于它。

### 2947

概念与条件　[`exactCondition`](../../PhilosophyLean/LanguageConstruction.lean#L9027) · [原书 3.25](../Tractatus-lines.md#325)

在展开关系良基的条件下，每个表达式有唯一终式，等价于每一处的两种第一步都可以继续汇合。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . WellFounded(r) ⟶ (uniqueAnalysis(r) ↔ localJoin(r))
~~~

**范围**　这里取终式的字面相同来解释 3.25 的唯一。汇合条件是从这项解释推得的数学条件。

### 2948

推论　[`terminalAfterExpansion`](../../PhilosophyLean/LanguageConstruction.lean#L9033) · [原书 3.25](../Tractatus-lines.md#325)

若每个表达式都有唯一的完全分析，那么把其中一个表达式按定义展开若干步，前后两式可以达到的终式完全相同。

~~~text
∀(S : 𝒰) (r : S → S → Prop) . uniqueAnalysis(r) ⟶ (∀(s, x : S) . Below(r,x,s) ⟶ (∀(y : S) . lastForm(r,s,y) ↔ lastForm(r,x,y)))
~~~

**范围**　从后式到达的终式也可从原式达到。反过来，先让后式分析到底，再用原式终点的唯一性。

## 定义在不同句子中的应用

[3.25–3.261、3.343–3.3442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=108>)

> nicht willkürlich auf

3.343 把定义叫作从一种语言译到另一种语言的规则。循 3.3442，把同一条规则带到句子里出现该记号的各个位置。下列推演采用有限的分组表达式，分析时可以在任一处依定义换写。

### 2949

辅助引理　[`expansionEnds`](../../PhilosophyLean/LanguageConstruction.lean#L9064) · [原书 3.261](../Tractatus-lines.md#3261)

给记号配自然数权重。若每次用定义式代替一个记号都使总重减小，那么任一位置的展开都满足良基性。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (cost : S → ℕ) . (∀(s : S) (t : Phrase(S)) . book(s, t) ⟶ remaining(cost, t) < cost(s)) ⟶ WellFounded(Expand(book))
~~~

**范围**　把有限表达式写成树，各末端记号的权重相加得总重。这是证明展开能够终止的一种办法。

### 2950

概念与条件　[`noDefinition`](../../PhilosophyLean/LanguageConstruction.lean#L9081) · [原书 3.26](../Tractatus-lines.md#326)

一个式子已经无从再展开，恰在每个末端记号都没有可用的定义时。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (x : Phrase(S)) . ¬(∃(t : Phrase(S)) . Expand(book, t, x)) ↔ primitiveLeaves(book, x)
~~~

**范围**　这一步只看 3.26 所说能否再依定义分解。记号有所指的条件另见 2956。

### 2951

辅助引理　[`carryBelow`](../../PhilosophyLean/LanguageConstruction.lean#L9099) · [原书 3.3442](../Tractatus-lines.md#33442)

若一种变换保留每一步的展开关系，就也保留有限多步展开的关系。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (f : A → A) . (∀(a, b : A) . r(a, b) ⟶ r(f(a), f(b))) ⟶ (∀(x, y : A) . Below(r, x, y) ⟶ Below(r, f(x), f(y)))
~~~

**范围**　在下一项，把成分放回它原来所在的句子，就是这样的变换。

### 2952

概念与条件　[`allContexts`](../../PhilosophyLean/LanguageConstruction.lean#L9113) · [原书 3.3442](../Tractatus-lines.md#33442)

在任何句子里，同一起点的两种第一步都可汇合，恰在同一记号的任意两个定义式都能继续展开到一个共同结果时。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) . localJoin(Expand(book)) ↔ compatibleEntries(book)
~~~

**范围**　若在两处展开，次序可以交换。若恰在同一处，就只须看这两个定义式。

### 2953

概念与条件　[`analysisByEntries`](../../PhilosophyLean/LanguageConstruction.lean#L9146) · [原书 3.3442](../Tractatus-lines.md#33442)

若每次照定义展开都减重，那么所有表达式都有唯一终式，恰在同一记号的定义式彼此都可以汇合时。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (cost : S → ℕ) . (∀(s : S) (t : Phrase(S)) . book(s, t) ⟶ remaining(cost, t) < cost(s)) ⟶ (uniqueAnalysis(Expand(book)) ↔ compatibleEntries(book))
~~~

**范围**　由 2949 得到良基性，再用 2947 和 2952 把所有位置的汇合条件落实到每个记号。

### 2954

推论　[`fixedDefinitions`](../../PhilosophyLean/LanguageConstruction.lean#L9153) · [原书 3.261](../Tractatus-lines.md#3261)

若每次展开都减重，且每个记号至多有一个定义式，那么每个表达式都有唯一终式。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (cost : S → ℕ) . (∀(s : S) (t : Phrase(S)) . book(s, t) ⟶ remaining(cost, t) < cost(s)) ⟶ (∀(a : S) (x, y : Phrase(S)) . book(a, x) ⟶ book(a, y) ⟶ x = y) ⟶ uniqueAnalysis(Expand(book))
~~~

**范围**　同一句中可以有几处都能展开，先选哪里仍然自由。

### 2955

推论　[`definedThroughPrimitiveSigns`](../../PhilosophyLean/LanguageConstruction.lean#L9164) · [原书 3.261](../Tractatus-lines.md#3261)

若分析终点唯一，任取同一记号所用的两个定义式，它们的终式彼此相同。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) . uniqueAnalysis(Expand(book)) ⟶ (∀(s : S) (x, y : Phrase(S)) . book(s,x) ⟶ book(s,y) ⟶ (∀(z : Phrase(S)) . lastForm(Expand(book),x,z) ↔ lastForm(Expand(book),y,z)))
~~~

**范围**　证明先把两个终式分别同这个记号的终式认同。把 2948 用在依定义展开记号的那一步。定义式里的记号仍可继续分析。

## 分解的终点和名称所指的对象

[3.201–3.203、3.26–3.263](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>)

> Der Name bedeutet den Gegenstand

3.201 把与思想的对象相应的要素叫作简单记号。3.202 称在句子里使用的简单记号为名称。要从无定义可展开走到 3.203 所说的名称，还有这项配属。

### 2956

概念与条件　[`projectionAtEnd`](../../PhilosophyLean/LanguageConstruction.lean#L9210) · [原书 3.203](../Tractatus-lines.md#3203)

所有能达到的终式中，每个末端记号都有所指，恰在任一没有可用定义的记号都已配到一个对象时。

~~~text
∀(O, S : 𝒰) (book : S → Phrase(S) → Prop) (name : S → Option(O)) . (∀(s, x : Phrase(S)) . lastForm(Expand(book), s, x) ⟶ denotes(name, x)) ↔ (∀(a : S) . ¬(∃(y : Phrase(S)) . book(a, y)) ⟶ (∃(o : O) . name(a) = some(o)))
~~~

**范围**　未定义的单个记号本身就是一种终式。反过来用 2950 逐个看终式中的记号即可。

## 句子变项的取值范围

[3.31–3.318，参 4.1211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=105>)

> Verwandeln wir einen Bestandteil eines Satzes in eine Variable

先把一个成分改成变项。3.315 说，这时所得的一类句子往往仍取决于原来怎样规定其余记号的意义。再把一切出于约定的记号都改成变项，留下的才只取决于句子的形式。

### 2958

推论　[`varyingTheExpressions`](../../PhilosophyLean/LanguageConstruction.lean#L9277) · [原书 3.312](../Tractatus-lines.md#3312)

取一种容纳两个表达式的句子形式。先只让第二项变动，所得全在两项都变时取得的句子中。若给定一个第二项表达式，可给第一项换上一个有别的表达式，且每个句子中第一项都能辨明，就有两项都变时能得到、固定第一项时得不到的句子。

~~~text
∀(A, B, S : 𝒰) (form : A → B → S) (fixed : A) . (∀(s : S) . (∃(b : B) . form(fixed,b) = s) ⟶ (∃(a : A) (b : B) . form(a,b) = s)) ∧ ((∀(a, c : A) (b, d : B) . form(a,b) = form(c,d) ⟶ a = c) ⟶ (∀(other : A) (_value : B) . other ≠ fixed ⟶ (∃(s : S) . (∃(a : A) (b : B) . form(a,b) = s) ∧ ¬(∃(b : B) . form(fixed,b) = s))))
~~~

**范围**　变动的是可代入的表达式，代入所得是句子。3.315 说「一般说来」还有赖于原来的约定。第二步明确给了足以发生这种差别的条件。

### 2959

概念与条件　[`rangeOfVariable`](../../PhilosophyLean/LanguageConstruction.lean#L9237) · [原书 3.315](../Tractatus-lines.md#3315)

各个位置上的真假值能由给变项赋值而来，恰在同一变项各次出现取值一致时。

~~~text
∀(I, A : 𝒰) (slot : I → A) (x : I → 𝔹) . fills(slot, x) ↔ coherent(slot, x)
~~~

**范围**　以基本命题的真值为例。不同变项可以取得相同的真值。

### 2960

概念与条件　[`variablePattern`](../../PhilosophyLean/LanguageConstruction.lean#L9255) · [原书 3.315](../Tractatus-lines.md#3315)

若能判定各式中变项是否相同，那么两种安排许可的真假填法全相同，恰在同一批位置公式经两种代入后同样有效或同样无效时。

~~~text
∀(I, A, B : 𝒰) (inst : DecidableEq(A)) (inst′ : DecidableEq(B)) (slot : I → A) (other : I → B) . (∀(x : I → 𝔹) . fills(slot, x) ↔ fills(other, x)) ↔ (∀(p : Formula(I)) . Valid(recode(slot, p)) ↔ Valid(recode(other, p)))
~~~

**范围**　每次都须同值的两个位置，就能认出同一变项的重复。也可用两处之间的蕴涵是否恒真来认出它。

## 人名 Grün 和形容词 grün

[3.32–3.327](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=106>)

> Grün ist grün

3.321 说不同的符号可以共用写出的或读出的记号。3.323 的例句首尾两词一个是人名，一个是形容词。德文印本有大小写之别，取口说的同音来说明 3.326 所说的用法。

### 2961

例证　[`greenNameAndAdjective`](../../PhilosophyLean/LanguageConstruction.lean#L6443) · [原书 3.323](../Tractatus-lines.md#3323)

若句首与句末的两个符号读音相同，一个用作人名，一个用作形容词，它们就是不同的符号，且没有一种仅依读音配给句法作用的办法能处处配对。

~~~text
∀(S, G : 𝒰) (sound : S → G) (role : S → Role) (first, last : S) . sound(first) = sound(last) ⟶ role(first) = Role.name ⟶ role(last) = Role.adjective ⟶ first ≠ last ∧ ¬(∃(read : G → Role) . ∀(s : S) . read(sound(s)) = role(s))
~~~

**范围**　两个符号若相同，用法也该相同。若能从读音取回用法，也会遇到同样的困难。

## 写成 F(F(fx)) 的内外两个 F

[3.331–3.333，1922 年德英本第 56、57 页，参 5.251、5.254](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=107>)

> das Funktionszeichen bereits das Urbild seines Arguments enthält

依 3.333，内层的形式是 φ(fx)，外层是 ψ(φ(fx))，共用的只是字母 F。末行将 F(F(u)) 换写作 (∃φ) : F(φu) . φu = Fu。下文把内层写作 f，外层写作作用于 f 在 u 处所得之值的条件。1921 年第 210 页两处印法另见校记。

### 2962

推论　[`argumentPrototype`](../../PhilosophyLean/LanguageConstruction.lean#L6485) · [原书 3.333](../Tractatus-lines.md#3333)

给有限的自变量原型逐次加上取自变量的形式，加 k 层，高度增加 k。加上正数层以后，所得原型和原来的不同。

~~~text
∀(a : Shape) (k : ℕ) . height(iterate(takes, k, a)) = height(a) + k ∧ iterate(takes, k + 1, a) ≠ a
~~~

**范围**　这里用一个自变量位置来解释 3.333 的「含有」。从部分到包含它的整体，高度严格增加。

### 2963

例证　[`repeatedLetter`](../../PhilosophyLean/LanguageConstruction.lean#L6498) · [原书 5.251](../Tractatus-lines.md#5251)

否定两次与原句在一切赋值下同真同假。两次否定的笔画数却与一次否定的不同。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . eval(w, neg(neg(p))) = eval(w, p) ∧ strokes(neg(neg(p))) ≠ strokes(neg(p))
~~~

**范围**　5.251 另谈运算。运算的结果可以再作这项运算的基础。5.254 就举双重否定的例子。

### 2964

概念与条件　[`expansionValue`](../../PhilosophyLean/LanguageConstruction.lean#L9299) · [原书 3.333](../Tractatus-lines.md#3333)

带量词的改写成立，恰在外层条件对于 f 在 u 处的值成立、又有量词范围中的函数在这里取得这个值时。

~~~text
∀(K, A, B : 𝒰) (allowed : K → Prop) (app : K → A → B) (outer : B → Prop) (f : K) (u : A) . expanded(allowed, app, outer, f, u) ↔ outer(app(f, u)) ∧ (∃(φ : K) . allowed(φ) ∧ app(φ, u) = app(f, u))
~~~

**范围**　把原式中的等号读作两个值相等，因而能把等号右边的值代入外层。再单列量词所及的范围。

### 2965

概念与条件　[`substitutionRange`](../../PhilosophyLean/LanguageConstruction.lean#L9311) · [原书 3.333](../Tractatus-lines.md#3333)

在 u 处，对每一种外层条件，改写都和直接代入等价，恰在量词范围中有函数在 u 处取得 f 在这里的值时。

~~~text
∀(K, A, B : 𝒰) (allowed : K → Prop) (app : K → A → B) (f : K) (u : A) . (∀(outer : B → Prop) . expanded(allowed, app, outer, f, u) ↔ outer(app(f, u))) ↔ (∃(φ : K) . allowed(φ) ∧ app(φ, u) = app(f, u))
~~~

**范围**　取一个恒成立的外层条件，就能单独看出存在量词的要求。

### 2966

推论　[`ownInstance`](../../PhilosophyLean/LanguageConstruction.lean#L9322) · [原书 3.333](../Tractatus-lines.md#3333)

若 f 自己就在量词范围里，那么任取自变量和外层条件，带量词的写法都与直接代入等价。

~~~text
∀(K, A, B : 𝒰) (allowed : K → Prop) (app : K → A → B) (f : K) . allowed(f) ⟶ (∀(u : A) (outer : B → Prop) . expanded(allowed, app, outer, f, u) ↔ outer(app(f, u)))
~~~

**范围**　取 f 充当原式的 φ，外层所取的仍是 φu 的值。

### 2967

推论　[`quantifyingByPrototype`](../../PhilosophyLean/LanguageConstruction.lean#L9330) · [原书 3.333](../Tractatus-lines.md#3333)

若规定 φ 遍取与内层 f 同原型的函数，改写就保留直接代入的结果。另给一个原型高一层的候选 g，它不在这个范围中。

~~~text
∀(K, A, B : 𝒰) (shape : K → Shape) (app : K → A → B) (f, g : K) (u : A) (outer : B → Prop) . shape(g) = Shape.takes(shape(f)) ⟶ (expanded(λ(h : K) . shape(h) = shape(f), app, outer, f, u) ↔ outer(app(f,u))) ∧ shape(g) ≠ shape(f)
~~~

**范围**　g 与作用于代入结果的外层条件分别给出。2966 说明 f 可以代入，2962 说明加一层以后原型有别。按原型划定量词范围是这里对改写的解释。

### 2968

概念与条件　[`looksOnlyHere`](../../PhilosophyLean/LanguageConstruction.lean#L9340) · [原书 3.333](../Tractatus-lines.md#3333)

对每个 f，「有 φ 满足一项条件且在 u 处与 f 同值」都等价于「f 满足这项条件」，恰在 u 处同值的函数必同样满足或同样不满足这项条件时。

~~~text
∀(K, A, B : 𝒰) (app : K → A → B) (u : A) (test : K → Prop) . (∀(f : K) . (∃(φ : K) . test(φ) ∧ app(φ, u) = app(f, u)) ↔ test(f)) ↔ (∀(f, g : K) . app(f, u) = app(g, u) ⟶ (test(f) ↔ test(g)))
~~~

**范围**　原式 F(φu) 中，φ 通过 φu 起作用。这里把条件写成对函数的条件，说明这种写法须遵守的限制。量词遍取全域。

### 2969

概念与条件　[`throughArgumentValue`](../../PhilosophyLean/LanguageConstruction.lean#L9351) · [原书 3.333](../Tractatus-lines.md#3333)

上一条的存在式对每个 f 都等价于直接把条件用于 f，恰在该条件可写成关于 f 在 u 处所得之值的条件时。

~~~text
∀(K, A, B : 𝒰) (app : K → A → B) (u : A) (test : K → Prop) . (∀(f : K) . (∃(φ : K) . test(φ) ∧ app(φ,u) = app(f,u)) ↔ test(f)) ↔ (∃(outer : B → Prop) . ∀(f : K) . test(f) ↔ outer(app(f,u)))
~~~

**范围**　对值 b 所提的条件就是「有函数满足原来的条件，且在 u 处取 b」。这样就得到了原文 F(φu) 的写法。

### 2970

概念与条件　[`exchangeTest`](../../PhilosophyLean/LanguageConstruction.lean#L9366) · [原书 6.23](../Tractatus-lines.md#623)

两式在一切单变项的真值语境和一切赋值下可互换而不改真值，恰在每一项赋值下两式同值时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . (∀(c : Formula(𝟙)) (w : A → 𝔹) . eval(w, plug(λ(x : 𝟙) . p, c)) = eval(w, plug(λ(x : 𝟙) . q, c))) ↔ (∀(w : A → 𝔹) . eval(w, p) = eval(w, q))
~~~

**范围**　6.23 以可互相替换来说明等号。这里限于真值语境。只取一个变项本身作语境，就能读回两式在每一行的值。

### 2971

概念与条件　[`diagonalTest`](../../PhilosophyLean/LanguageConstruction.lean#L9375) · [原书 3.333](../Tractatus-lines.md#3333)

在同一论域的二元关系里，不存在这样一行，对每一项 x，这一行在 x 处成立都恰好等于 x 与自身没有该关系。

~~~text
∀(S : 𝒰) (table : S → S → Prop) . ¬(∃(s : S) . ∀(x : S) . table(s, x) ↔ ¬table(x, x))
~~~

**范围**　用那一行自己的行号作 x，就会得出矛盾。3.333 末句提到罗素悖论。这里把产生矛盾所用的自代入写出来。

### 2972

推论　[`typedApplication`](../../PhilosophyLean/LanguageConstruction.lean#L9383) · [原书 3.333](../Tractatus-lines.md#3333)

若每个符号有一个有限原型，每次应用都比自变量高一层，那么只要 f 可用于 x，f 就不能用于 f，x 也不能反过来用于 f。

~~~text
∀(S : 𝒰) (shape : S → Shape) (takes′ : S → S → Prop) . (∀(f, x : S) . takes′(f, x) ⟶ shape(f) = takes(shape(x))) ⟶ (∀(f, x : S) . takes′(f, x) ⟶ ¬takes′(f, f) ∧ ¬takes′(x, f))
~~~

**范围**　把第一种情形写下，原型要等于在自己外面加一层的结果。第二种情形则要等于加两层的结果。二者都与 2962 相违。

## 定义作为两种记法间的翻译规则

[3.343–3.3442，参 3.25–3.261](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=108>)

> durch die Notation von

3.3441 举否定与析取为例，别种真值函数记法都能换成这一种。3.3442 接着说复合物的记号在分析中也不能随所在的句子任意分解。下面分别写出真值运算的翻译和同一记号在不同位置的展开。

### 2973

推论　[`translate`](../../PhilosophyLean/LanguageConstruction.lean#L9412) · [原书 3.3441](../Tractatus-lines.md#33441)

把每个联合否定换成对析取的否定，所得式只用原子、否定与析取，保留原子出现的次序，也在每次赋值下保真。

~~~text
∀(A : 𝒰) (p : Formula(A)) . onlyNegOr(basicNotation(p)) ∧ letters(basicNotation(p)) = letters(p) ∧ (∀(w : A → 𝔹) . eval(w, basicNotation(p)) = eval(w, p))
~~~

**范围**　原先的记法容许三种联结方式。按式子的构成一步步翻译，每一步都能核对原子的位置和真假条件。

### 2974

推论　[`notationForTables`](../../PhilosophyLean/LanguageConstruction.lean#L9424) · [原书 3.3441](../Tractatus-lines.md#33441)

若有一个起始原子、一张列尽所有原子的有限表，且原子可判等，就能把表上任一真值函数写成仅用否定和析取联结的公式。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : A) (as : List(A)) . (∀(a : A) . a ∈ as) ⟶ (∀(f : (A → 𝔹) → 𝔹) . ∃(p : Formula(A)) . onlyNegOr(p) ∧ (∀(w : A → 𝔹) . eval(w, p) = f(w)))
~~~

**范围**　先按 3065 将整张表写成联合否定式，再依 2973 翻译成 3.3441 所举的记法。

### 2975

推论　[`analyseInCombination`](../../PhilosophyLean/LanguageConstruction.lean#L9176) · [原书 3.3442](../Tractatus-lines.md#33442)

在同一套定义下，若甲、乙分别可完全展开为丙、丁，那么甲乙合成的式子可完全展开为丙丁合成的式子。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) (x, y, u, v : Phrase(S)) . lastForm(Expand(book),x,u) ⟶ lastForm(Expand(book),y,v) ⟶ lastForm(Expand(book),Phrase.pair(x,y),Phrase.pair(u,v))
~~~

**范围**　先在左面照原路展开，再在右面照原路展开。按 2950 看两边的末端记号，合起来也没有可继续展开之处。

### 2976

推论　[`sameAnalysisInEachPlace`](../../PhilosophyLean/LanguageConstruction.lean#L9187) · [原书 3.3442](../Tractatus-lines.md#33442)

假定完全分析唯一。同一记号在一个组合中居左，在另一个组合中居右，那么两个组合完全展开以后，原来这两个位置上都有该记号的同一个完全分析。

~~~text
∀(S : 𝒰) (book : S → Phrase(S) → Prop) . uniqueAnalysis(Expand(book)) ⟶ (∀(s : S) (x, y, p, q : Phrase(S)) . lastForm(Expand(book),Phrase.pair(Phrase.sign(s),x),p) ⟶ lastForm(Expand(book),Phrase.pair(y,Phrase.sign(s)),q) ⟶ (∃(t, u, v : Phrase(S)) . lastForm(Expand(book),Phrase.sign(s),t) ∧ p = Phrase.pair(t,u) ∧ q = Phrase.pair(v,t)))
~~~

**范围**　先把这个记号单独展开到底。由 2975，任意换它旁边的成分仍可照此展开。再用两个组合各自的终式唯一性，就知道别的展开次序也得到同一个结果。

## 句子所定的位置和整个逻辑空间

[3.4–3.42](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=109>)

> der ganze logische Raum

3.41 从句子记号和逻辑坐标说位置。3.42 随即提到否定、逻辑和、逻辑积。既然一个句子已经给出整个逻辑空间，就可以在原有的可能情形上说明这些运算的作用。

### 2977

推论　[`sameLogicalSpace`](../../PhilosophyLean/LanguageConstruction.lean#L9434) · [原书 3.42](../Tractatus-lines.md#342)

在原有的赋值全体上，否定句的真值根据是原句真值根据的补集，逻辑和取两者的并集，逻辑积取交集。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . (Ground(Formula.neg(p),w) ↔ ¬Ground(p,w)) ∧ (Ground(Formula.disj(p,q),w) ↔ Ground(p,w) ∨ Ground(q,w)) ∧ (Ground(both(p,q),w) ↔ Ground(p,w) ∧ Ground(q,w))
~~~

**范围**　以使句子为真的赋值表示它的真值根据。基本命题给出可赋值的范围，三种运算逐处都用这些赋值。

## 乐谱、交响曲和唱片刻纹

[4.011–4.0141](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=111>)

> nach der ersten Regel wieder die Partitur ableiten kann

4.013 连升降号都算摹画。4.014 又把唱片、乐思、音符和声波连在一起。1921 年刊页 213 的 4.0141 只有要读者另见第 72 号补文的指示。依 1922 年德文第 64 页，能从谱读出交响曲，从刻纹得到交响曲，再依前一规则写成谱。末句还说到从音符语言向唱片语言的翻译。

### 2957

概念与条件　[`twoWays`](../../PhilosophyLean/LanguageConstruction.lean#L9494) · [原书 4.0141](../Tractatus-lines.md#40141)

从谱能读出刻纹、从刻纹也能读出谱，恰在任意两次按规则作出的记录中，刻纹相同和谱相同互为充要条件时。

~~~text
∀(P, D, S : 𝒰) (disc : P → D) (score : P → S) . readable(disc, score) ∧ readable(score, disc) ↔ (∀(p, q : P) . disc(p) = disc(q) ↔ score(p) = score(q))
~~~

**范围**　两处所说的相同都只就记谱和录制的规则所规定的记法而言。用 3182 分别写出两个方向的条件即可。

### 2978

概念与条件　[`usableRule`](../../PhilosophyLean/LanguageConstruction.lean#L10051) · [C35](../../READINGS.md#c35) · [原书 4.0141](../Tractatus-lines.md#40141)

要有一种读法能从实际产生的每份记录读出所记的内容，充要条件是只要记录一样，所记的内容也一样。

~~~text
∀(S, A, B : 𝒰) (e : S → A) (m : S → B) . recoverable(e, m) ↔ (∀(s, t : S) . e(s) = e(t) ⟶ m(s) = m(t))
~~~

**范围**　从谱读出交响曲即是一例。证明从产生同一记录的场合中任选一次作代表，得出有这样的读法。2980 再用指定的投射规则。

### 2979

推论　[`discAndScore`](../../PhilosophyLean/LanguageConstruction.lean#L10067) · [C36](../../READINGS.md#c36) · [原书 4.0141](../Tractatus-lines.md#40141)

若从刻纹和谱都能读出交响曲，那么两者可相互读出，恰在记录同一交响曲的各个场合中，刻纹相同等价于谱相同时。

~~~text
∀(S, A, B, C : 𝒰) (disc : S → A) (score : S → B) (music : S → C) . recoverable(disc, music) ⟶ recoverable(score, music) ⟶ (recoverable(disc, score) ∧ recoverable(score, disc) ↔ (∀(x, y : S) . music(x) = music(y) ⟶ (disc(x) = disc(y) ↔ score(x) = score(y))))
~~~

**范围**　刻纹一样已能保证乐曲相同，谱一样也如此。因此 2957 的条件只须就同一交响曲的记录来说明。2980 依投射规则从乐曲取得谱。

### 2980

推论　[`scoreFromTheSymphony`](../../PhilosophyLean/LanguageConstruction.lean#L10079) · [C37](../../READINGS.md#c37) · [原书 4.0141](../Tractatus-lines.md#40141)

设循刻纹能得到所录的交响曲，依投射规则写成的谱又能读回所写的交响曲。于是从刻纹就能得到按这条规则写成的总谱。读这份谱，所得与循刻纹所得相同。两份这样的谱相同，恰在交响曲相同时。

~~~text
∀(P, D, M, S : 𝒰) (disc : P → D) (music : P → M) (play : D → M) (write : M → S) (read : S → M) . (∀(p : P) . play(disc(p)) = music(p)) ⟶ (∀(m : M) . read(write(m)) = m) ⟶ recoverable(disc,write ∘ music) ∧ (∀(p : P) . read(write(music(p))) = play(disc(p))) ∧ (∀(p, q : P) . write(music(p)) = write(music(q)) ↔ music(p) = music(q))
~~~

**范围**　读法可以直接写出。先由刻纹取得交响曲，依先前的规则把它投射到音符里，再读所得的谱，就回到写谱前的乐曲。

### 3182

辅助引理　[`criterion`](../../PhilosophyLean/LanguageConstruction.lean#L9477) · [原书 4.0141](../Tractatus-lines.md#40141)

从刻纹可读出指定的谱，恰在刻纹相同总能保证谱也相同时。

~~~text
∀(P, D, S : 𝒰) (disc : P → D) (score : P → S) . readable(disc, score) ↔ (∀(p, q : P) . disc(p) = disc(q) ⟶ score(p) = score(q))
~~~

**范围**　将 2978 的记录和内容分别取作刻纹、谱。输入的刻纹限于按所取规则实际能得到的那些。

### 3183

推论　[`translateNotationIntoRecord`](../../PhilosophyLean/LanguageConstruction.lean#L9501) · [原书 4.0141](../Tractatus-lines.md#40141)

设乐曲依规则写成谱、录成唱片后，循两种记法各自都能读回。则谱和刻纹可相互读出。把所写成的谱读成乐曲再录，就得到按规则录下的那份刻纹。

~~~text
∀(M, S, D : 𝒰) (write : M → S) (record : M → D) (read : S → M) (play : D → M) . (∀(m : M) . read(write(m)) = m) ⟶ (∀(m : M) . play(record(m)) = m) ⟶ (readable(record,write) ∧ readable(write,record)) ∧ (∀(m : M) . record(read(write(m))) = record(m))
~~~

**范围**　4.0141 末句说的是从乐谱语言到唱片语言。依前面从刻纹到谱的路径作同样的推演，两种记法都按乐曲来定。

## 理解一个命题就是知道它成真的条件

[4.021–4.024](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=111>)

> Man kann aus einem falschen Satz Schlüsse ziehen

4.022 说句子显示自己若真，事情就怎样，又说事情确实如此。懂得句子显示的情形，就能在这些情形下考察还有什么随之成立。4.023 据此说假句子也能拿来推论。4.024 说可以懂得句子而还不知道它是真是假。

### 2981

例证　[`falseAntecedent`](../../PhilosophyLean/LanguageConstruction.lean#L10177) · [原书 4.023](../Tractatus-lines.md#4023)

由合取能推出第一项。取两个独立的基本命题作合取，合取为假时，第一项真和第一项假各有实例。

~~~text
[p : Formula(𝔹) ≔ atom(false)] [q : Formula(𝔹) ≔ atom(true)] Consequence(both(p, q) ∷ [], p) ∧ (∃(u : 𝔹 → 𝔹) . ¬Ground(both(p, q), u) ∧ Ground(p, u)) ∧ (∃(u : 𝔹 → 𝔹) . ¬Ground(both(p, q), u) ∧ ¬Ground(p, u))
~~~

**范围**　能推出第一项，所据的是合取若真，第一项也一定真。这种关系在合取实际为假时仍然成立。

### 3184

推论　[`knowingTheCondition`](../../PhilosophyLean/LanguageConstruction.lean#L9515) · [原书 4.024](../Tractatus-lines.md#4024)

若已经给出使 p 为真的全部情形 C，且有的情形在其中，有的在其外，那么 p 的后果恰是那些在 C 内处处真的式子。此时仍有使 p 真的赋值，也有使它假的赋值。

~~~text
∀(A : 𝒰) (p : Formula(A)) (C : (A → 𝔹) → Prop) . (∀(w : A → 𝔹) . C(w) ↔ Ground(p,w)) ⟶ (∃(w : A → 𝔹) . C(w)) ⟶ (∃(w : A → 𝔹) . ¬C(w)) ⟶ (∀(q : Formula(A)) . Consequence(p ∷ [], q) ↔ (∀(w : A → 𝔹) . C(w) ⟶ Ground(q,w))) ∧ Bipolar(p)
~~~

**范围**　把 4.024 说的「若真，事情便怎样」写成一个条件。由此已经能读出推论关系，还无须指定哪种情形是实际的。

## 从句子成分的翻译到传达新的意思

[4.025–4.0312，1922 年第 66–69 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=112>)

> Zeit-, Eigenschafts- und Bindewörter

4.025 说翻译从句子成分着手。谈词典时，德文在名词后列动词、形容词、连词，1922 年的英译列的是副词和连词。4.026–4.03 接着说，简单记号的所指须有解释，已有的表达式组合起来就能传达新的意思。

### 2982

概念与条件　[`compareAtComponents`](../../PhilosophyLean/LanguageConstruction.lean#L10097) · [原书 4.025](../Tractatus-lines.md#4025)

在各世界，两种译法给所有译成的句子相同的真值，恰在给每个译成的基本句相同的真值时。

~~~text
∀(A, I, W : 𝒰) (w : W → A → 𝔹) (f, g : I → A) . sees(w, f, g) ↔ (∀(u : W) (i : I) . w(u, f(i)) = w(u, g(i)))
~~~

**范围**　先取基本命题作可翻译的最小单位，联结方式保持不变。必要性取单个原子便得，充分性按句子结构归纳。

### 2983

推论　[`dictionaryComposition`](../../PhilosophyLean/LanguageConstruction.lean#L10106) · [原书 4.025](../Tractatus-lines.md#4025)

先后按两部词典翻译一个式子，和直接按两部词典合成的对应关系翻译它的成分，所得式子相同。

~~~text
∀(A, B, C : 𝒰) (f : A → B) (g : B → C) (p : Formula(A)) . recode(g,recode(f,p)) = recode(g ∘ f,p)
~~~

**范围**　在三种语言共用联结方式时，只要给出基本句怎样翻译，就可依结构把两次翻译合并。

### 2984

推论　[`namesInThePicture`](../../PhilosophyLean/LanguageConstruction.lean#L10115) · [原书 4.0311](../Tractatus-lines.md#40311)

若译出的每个名称都仍代表原物，那么在由两个名称依次联结的句子里，所代表的对象对不变。把这样的句子作基本句，所得的一切真值复合句在两种投射下也同值。

~~~text
∀(S, T, O : 𝒰) (f : S → T) (name : S → O) (other : T → O) . (∀(a : S) . other(f(a)) = name(a)) ⟶ (∀(x : S × S) . pairMap(other,pairMap(f,x)) = pairMap(name,x)) ∧ (∀(w : O × O → 𝔹) (p : Formula(S × S)) . eval(w,recode(pairMap(other),recode(pairMap(f),p))) = eval(w,recode(pairMap(name),p)))
~~~

**范围**　依 4.012 的 aRb 固定两个位置的联结方式，先说明名称所代表的对象，再按同一组事态的成立情况比较两个句子。

### 2985

推论　[`translateConnectives`](../../PhilosophyLean/LanguageConstruction.lean#L10145) · [原书 4.025](../Tractatus-lines.md#4025)

若词典所译的名称保持所指，谓词用于各物时保持原有真假条件，连词所表的真值函数也相同，那么在这套语法里逐一翻译这些成分，所有句子的真值都不变。

~~~text
∀(N, V, C, N₂, V₂, C₂, O : 𝒰) (n : N → N₂) (v : V → V₂) (c : C → C₂) (a : N → O) (b : N₂ → O) (p : V → O → 𝔹) (q : V₂ → O → 𝔹) (f : C → 𝔹 → 𝔹 → 𝔹) (g : C₂ → 𝔹 → 𝔹 → 𝔹) . (∀(x : N) . b(n(x)) = a(x)) ⟶ (∀(y : V) (o : O) . q(v(y),o) = p(y,o)) ⟶ (∀(k : C) (r, s : 𝔹) . g(c(k),r,s) = f(k,r,s)) ⟶ (∀(t : Clause(N,V,C)) . understand(b,q,g,render(n,v,c,t)) = understand(a,p,f,t))
~~~

**范围**　用一元谓词写动词或形容词的作用，用二元真值函数解释连词。这次连词在两种语言中也可各有写法。

### 2986

例证　[`newSenseWithOldExpressions`](../../PhilosophyLean/LanguageConstruction.lean#L10159) · [原书 4.03](../Tractatus-lines.md#403)

若 p、q 可以同真，又各能在另一项为假时为真，那么合取有真有假，可以推出每一项，单独一项却都推不出这个合取。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . (∃(w : A → 𝔹) . Ground(p,w) ∧ Ground(q,w)) ⟶ (∃(w : A → 𝔹) . Ground(p,w) ∧ ¬Ground(q,w)) ⟶ (∃(w : A → 𝔹) . ¬Ground(p,w) ∧ Ground(q,w)) ⟶ Bipolar(both(p,q)) ∧ Consequence(both(p,q) ∷ [],p) ∧ Consequence(both(p,q) ∷ [],q) ∧ ¬Consequence(p ∷ [],both(p,q)) ∧ ¬Consequence(q ∷ [],both(p,q))
~~~

**范围**　用合取来说明 4.03 的「用旧表达式传达新的意思」。三个可能情形分别显示怎样使新句为真，以及哪一部分不能由另一部分代替。

### 3185

辅助引理　[`projectionComposes`](../../PhilosophyLean/LanguageConstruction.lean#L70) · [原书 4.0311](../Tractatus-lines.md#40311)

一个有序对中的两个名称先各自翻译，再各取其所指，与先合成这两份指派，再用于各名称，结果相同。

~~~text
∀(A, O, S : 𝒰) (f : S → O) (g : O → A) (s : S × S) . pairMap(g, pairMap(f, s)) = pairMap(λ(x : S) . g(f(x)), s)
~~~

**范围**　名称各自仍在原位置上。2984 对基本句所作的推演用到这一步。

## ambulo 的组成和全称记法所需的区别

[4.032–4.0411，1922 年第 70、71 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=113>)

> die Identität der Variablen

拉丁文 ambulo（我行走）一个词就是一个句子。换词干或换词尾，意思都变。到 4.0411，作者试写 Alg. fx，分辨不出概括了什么。给 x 添下标，分辨不出全称的范围。各个自变量位置都标 A，又分辨不出哪里是同一个变项。英译在第三例改用 G。

### 2987

推论　[`stemAndEndingContribute`](../../PhilosophyLean/LanguageConstruction.lean#L10189) · [原书 4.032](../Tractatus-lines.md#4032)

在 ambulo 中，若保留词干改词尾就改变意思，保留词尾改词干也改变意思，那么只凭词干定不出这些句子的意思，只凭词尾也定不出。

~~~text
∀(S, E, M : 𝒰) (sense : S → E → M) (stem, other : S) (ending, another : E) . sense(stem,ending) ≠ sense(stem,another) ⟶ sense(stem,ending) ≠ sense(other,ending) ⟶ ¬(∃(f : S → M) . ∀(s : S) (e : E) . sense(s,e) = f(s)) ∧ ¬(∃(g : E → M) . ∀(s : S) (e : E) . sense(s,e) = g(e))
~~~

**范围**　两次替换正是 4.032 所举的根据。每次都有一项没动，整个句子的意思却变了。

### 2988

概念与条件　[`whatTheQuantifierMarks`](../../PhilosophyLean/LanguageConstruction.lean#L10204) · [原书 4.0411](../Tractatus-lines.md#40411)

从记法中能认出概括的对象、范围和变项同一的分布，恰在写法相同总保证概括的对象和范围相同，并且任意两个位置是否是同一个变项也相同时。

~~~text
∀(X, G, A, S, I, V : 𝒰) (mark : X → G) (bound : X → A) (scope : X → S) (slot : X → I → V) . (recoverable(mark,bound) ∧ recoverable(mark,scope) ∧ recoverable(mark,λ(x : X) (i, j : I) . slot(x,i) = slot(x,j))) ↔ (∀(x, y : X) . mark(x) = mark(y) ⟶ bound(x) = bound(y) ∧ scope(x) = scope(y) ∧ (∀(i, j : I) . slot(x,i) = slot(x,j) ↔ slot(y,i) = slot(y,j)))
~~~

**范围**　4.0411 逐次指出三种记法各缺哪一种区别。第三项只看各次出现是否属于同一变项，容许把变项一致改名。

### 2989

概念与条件　[`enoughMarks`](../../PhilosophyLean/LanguageConstruction.lean#L10226) · [原书 4.0411](../Tractatus-lines.md#40411)

若变项可判等，两种安排对真假填法上的一切条件作全称概括结果都相同，恰在各位置上写出的公式经两种代入后同为有效或同为无效时。

~~~text
∀(A, B, I : 𝒰) (inst : DecidableEq(A)) (inst′ : DecidableEq(B)) (s : I → A) (t : I → B) . (∀(r : (I → 𝔹) → Prop) . universal(s, r) ↔ universal(t, r)) ↔ (∀(p : Formula(I)) . Valid(recode(s, p)) ↔ Valid(recode(t, p)))
~~~

**范围**　承接第三例。每一安排都限定哪些位置须同填一个值。全称概括便遍取该安排所容许的填法。

## 以 p 表示非 p

[4.061–4.0641](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=114>)

> entgegengesetzten Sinn

4.062 亲自提出能否以假句子像以往用真句子一样相互了解，只须知道对方有意说假。若用 p 意指非 p，而事情也如我们所意指的那样，作者说 p 在新用法下就是真的。4.0641 再从原句确定的逻辑位置说否定。

### 2990

例证　[`newUsage`](../../PhilosophyLean/LanguageConstruction.lean#L10249) · [原书 4.062](../Tractatus-lines.md#4062)

把非 p 代入单变项语境，等于给该变项配上 p 原来的反值。非 p 真恰在 p 不真时，再否定一次就回到原值。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) (c : Formula(𝟙)) . eval(w, plug(λ(x : 𝟙) . neg(p), c)) = eval(λ(x : 𝟙) . notᵦ(eval(w, p)), c) ∧ (Ground(neg(p), w) ↔ ¬Ground(p, w)) ∧ eval(w, neg(neg(p))) = eval(w, p)
~~~

**范围**　按新的用法，记号 p 表达原来的非 p。4.0621 又用两次否定说明，出现了否定号，整句的意思仍可照旧。

### 2991

推论　[`placeOutside`](../../PhilosophyLean/LanguageConstruction.lean#L10260) · [原书 4.0641](../Tractatus-lines.md#40641)

否定句恰在原句的真值根据之外为真。凡恰在这些外部情形中为真的句子，都和否定句处处同值。再否定这样的句子，得到的正是原句的真值根据。

~~~text
∀(A : 𝒰) (p : Formula(A)) . (∀(w : A → 𝔹) . Ground(Formula.neg(p),w) ↔ ¬Ground(p,w)) ∧ (∀(q : Formula(A)) . (∀(w : A → 𝔹) . Ground(q,w) ↔ ¬Ground(p,w)) ⟶ (∀(w : A → 𝔹) . eval(w,q) = eval(w,Formula.neg(p)) ∧ (Ground(Formula.neg(q),w) ↔ Ground(p,w))))
~~~

**范围**　按 4.0641，否定句借原句的位置来描述另一个位置。这里取成真的赋值来表出位置，也就能写出再次否定的结果。

## 两种蓝的明暗和内在关系

[4.122–4.125](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=117>)

> Diese blaue Farbe und jene

4.123 说这两种蓝已有一明一暗的关系，无法想象它们会不处在这种关系里。4.124 说，可能情形的内在性质通过描画它的句子的内在性质表现出来。4.125 也这样说两个可能情形的内在关系。

### 2992

推论　[`fixedCondition`](../../PhilosophyLean/LanguageConstruction.lean#L2349) · [原书 4.124](../Tractatus-lines.md#4124)

若一个条件在一切赋值下成立，且某式为真恰与这个条件相合，那么这个式子有效，它和它的否定都不能既可真又可假。

~~~text
∀(A : 𝒰) (P : (A → 𝔹) → Prop) . (∀(w : A → 𝔹) . P(w)) ⟶ (∀(p : Formula(A)) . (∀(w : A → 𝔹) . Ground(p, w) ↔ P(w)) ⟶ Valid(p) ∧ ¬Bipolar(p) ∧ ¬Bipolar(neg(p)))
~~~

**范围**　这里把无法设想其反面解释成不随事实赋值变动。这一步只说明真值的范围。4.124 还说到作图的句子本身具有什么形式。

### 2993

推论　[`relationInThePicture`](../../PhilosophyLean/LanguageConstruction.lean#L2363) · [原书 4.125](../Tractatus-lines.md#4125)

设记号之间的关系恰好表出所画色调的明暗关系。任取两套表示这两种蓝的记号，所显的关系都相同。若这层明暗关系确实成立，就没有一个能真能假的式子与它在各处同真同假。

~~~text
∀(A, S, O : 𝒰) (depict : S → O) (lighter : O → O → Prop) (shown : S → S → Prop) . (∀(i, j : S) . shown(i,j) ↔ lighter(depict(i),depict(j))) ⟶ (∀(a, b, c, d : S) . depict(a) = depict(c) ⟶ depict(b) = depict(d) ⟶ (shown(a,b) ↔ shown(c,d)) ∧ (lighter(depict(a),depict(b)) ⟶ ¬(∃(p : Formula(A)) . Bipolar(p) ∧ (∀(w : A → 𝔹) . Ground(p,w) ↔ shown(a,b)))))
~~~

**范围**　前提按 4.125 写出关系如何在图中表现。再把 2992 用到 4.123 的这两种蓝，便知另作一项有真有假的断言会带来什么困难。

## 同一对象在两个句子里的出现

[4.1211–4.1213，参 5.134](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=116>)

> von demselben Gegenstand die Rede ist

4.1211 先举 fa 与 ga，接着说两个句子的结构也显示它们相矛盾或有一个从另一个推出。须分辨两次出现的是同一名称，还是同一个基本命题。

### 2994

概念与条件　[`showsCoincidence`](../../PhilosophyLean/LanguageConstruction.lean#L6512) · [原书 5.134](../Tractatus-lines.md#5134)

若基本命题可判等，两个位置间的蕴涵式经指派后恒真，恰在两处成为同一基本命题时。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (π : I → A) (i, j : I) . Valid(recode(π, indicator(i, j))) ↔ π(i) = π(j)
~~~

**范围**　各个基本命题独立赋值。若是两个不同的基本命题，便能令前一项真而后一项假。

### 2995

例证　[`sharedArgument`](../../PhilosophyLean/LanguageConstruction.lean#L6527) · [原书 4.1211](../Tractatus-lines.md#41211)

对象可判等，对谓词和对象配成的各项独立赋值。用两个不同谓词时，fa 和 gb 可以取任意一对真假值。保持谓词 f 时，fa 蕴涵 fb 恒真恰在两名同指时。

~~~text
∀(S, O : 𝒰) (inst : DecidableEq(O)) (name : S → O) (a, b : S) . [π : 𝔹 × S → 𝔹 × O ≔ λ(t : 𝔹 × S) . ⟨π₁(t), name(π₂(t))⟩] (∀(p, q : 𝔹) . ∃(w : 𝔹 × O → 𝔹) . w(π(⟨false, a⟩)) = p ∧ w(π(⟨true, b⟩)) = q) ∧ (Valid(recode(π, indicator(⟨false, a⟩, ⟨false, b⟩))) ↔ name(a) = name(b))
~~~

**范围**　第一项让 a 和 b 取同一个名称，就得到原书的 fa 和 ga。真假型的两个索引只用来分别标记 f 与 g。

### 2996

概念与条件　[`inferenceShownInStructure`](../../PhilosophyLean/LanguageConstruction.lean#L9450) · [原书 4.1211](../Tractatus-lines.md#41211)

由 p 推得 q，恰在 p 蕴涵 q 的式子恒真时。p 和 q 不可能同真，恰在 p 蕴涵非 q 的式子恒真时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . (Consequence(p ∷ [], q) ↔ Valid(arrow(p,q))) ∧ (¬(∃(w : A → 𝔹) . Ground(p,w) ∧ Ground(q,w)) ↔ Valid(arrow(p,Formula.neg(q))))
~~~

**范围**　前一项把推出关系写进一个式子。后一项写的是不相容，其中包括一个句子和它的否定相矛盾的情形。

## 形式系列中的后继

[4.1252、4.1273](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=118>)

> so nenne ich b einen Nachfolger von a

4.1252 先列 aRb，再列中间有一个 x 的式子，再列中间有 x、y 的式子。b 和 a 只要有其中一种关系，b 就叫 a 的后继。4.1273 说“这个系列的项”这一概念是形式概念。给出首项和由上一句产生下一句的运算的一般形式，就能规定一般项。

### 2997

辅助引理　[`seriesJoin`](../../PhilosophyLean/LanguageConstruction.lean#L1837) · [原书 4.1252](../Tractatus-lines.md#41252)

若从 a 到 b 符合第 m 项，从 b 到 c 符合第 n 项，那么从 a 到 c 符合第 n 加一再加 m 项。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b, c : O) (m, n : ℕ) . member(R, m, a, b) ⟶ member(R, n, b, c) ⟶ member(R, (n + 1) + m, a, c)
~~~

**范围**　一步的 aRb 编作第零项，项号就是中间项数。合起来要把 b 也算入。这里允许不同变项同值。

### 2998

概念与条件　[`seriesLeast`](../../PhilosophyLean/LanguageConstruction.lean#L1849) · [原书 4.1252](../Tractatus-lines.md#41252)

a 与 b 符合系列中某一项，恰在一切包含 R 的传递关系都把 a 接到 b 时。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(n : ℕ) . member(R, n, a, b)) ↔ (∀(T : O → O → Prop) . (∀(x, y : O) . R(x, y) ⟶ T(x, y)) ⟶ (∀(x, y, z : O) . T(x, y) ⟶ T(y, z) ⟶ T(x, z)) ⟶ T(a, b))
~~~

**范围**　向右对每一项作归纳。向左用 2997 说明全列各项合成的关系本身就有传递性。这里算的是所有有限正步数给出的后继关系的外延。

## 4.1252 第三式上的 aRy 和 xRy

[1922 年德英本第 82、83、86、87 页，1933 年第 83 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=86>)

> aRy

1922 年第 82 页德文第三式是 aRx、xRy、yRb。右页英译中间印 aRy。到 4.1273 德英两边都是 xRy，1933 年第 83 页也作 xRy。下面先照 1922 年英译第三式计算，再照 5.532 要求 x、y 异值来读。

### 2999

校读　[`printedEnglish`](../../PhilosophyLean/LanguageConstruction.lean#L1868) · [原书 4.1252](../Tractatus-lines.md#41252)

若 x 和 y 可同值，1922 年英译第三式能同时满足 aRx、aRy、yRb，恰在原系列第二式能满足时。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(x, y : O) . R(a, x) ∧ R(a, y) ∧ R(y, b)) ↔ member(R, 1, a, b)
~~~

**范围**　向右只留 y。向左再让 x 也取 y 的值。德文第三式把 x 接到 y，做不了这一步。

### 3000

校读　[`differentThird`](../../PhilosophyLean/LanguageConstruction.lean#L1877) · [原书 4.1252](../Tractatus-lines.md#41252)

以自然数的加一为 R，从零经一、二可到三。依 aRy 的印法却不能从零到三。

~~~text
[R : ℕ → ℕ → Prop ≔ λ(a, b : ℕ) . b = a + 1] member(R, 2, 0, 3) ∧ ¬(∃(x, y : ℕ) . R(0, x) ∧ R(0, y) ∧ R(y, 3))
~~~

**范围**　为校读两个式子，取每一步都有唯一后继的关系。沿德文要走三步，沿该处英译只走两步。

### 3001

校读　[`separateVariables`](../../PhilosophyLean/LanguageConstruction.lean#L1929) · [原书 4.1252](../Tractatus-lines.md#41252)

取加一关系，零走两步到二。此时没有相异的 x 和 y 能满足 aRy 的第三式。依 xRy 的印法，仍有相异的两个中间项把零接到三。

~~~text
[R : ℕ → ℕ → Prop ≔ λ(a, b : ℕ) . b = a + 1] member(R, 1, 0, 2) ∧ ¬(∃(x, y : ℕ) . x ≠ y ∧ R(0, x) ∧ R(0, y) ∧ R(y, 2)) ∧ (∃(x, y : ℕ) . x ≠ y ∧ R(0, x) ∧ R(x, y) ∧ R(y, 3))
~~~

**范围**　依 5.532 要求两变项异值，2999 左向那一步就用不了。1933 年英文第 83 页已印作 xRy。

## 形式系列里的中间变项

[4.1273、4.1252 对读 5.532](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=119>)

> das allgemeine Glied der Formenreihe

把 5.532 的约定用到 4.1273 的存在量词上，同一式中不同的中间变项要取不同值。4.1252 定义后继却只要求符合这列式子中的一项。因此要看某个中间项重复时，能否在较短的式子中接到同一终点。

### 3002

辅助引理　[`after_occurrence`](../../PhilosophyLean/LanguageConstruction.lean#L1953) · [原书 4.1273](../Tractatus-lines.md#41273)

在一条中间项互异的链中，若 x 已作中间项，就有从 x 接到末项的一段链，其中间项仍互异且不再含 x。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b, x : O) (xs : List(O)) . SeparateWalk(R, a, xs, b) ⟶ x ∈ xs ⟶ (∃(ys : List(O)) . ¬(x ∈ ys) ∧ SeparateWalk(R, x, ys, b))
~~~

**范围**　先只要求量词所及的中间变项异值。这一步容许起点和终点也在中间出现。

### 3003

概念与条件　[`series_without_repeats`](../../PhilosophyLean/LanguageConstruction.lean#L1966) · [原书 4.1273](../Tractatus-lines.md#41273)

有一条中间项互异的链把两端接起来，恰在不限制异同时原系列中有一项能把两端接起来。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(xs : List(O)) . SeparateWalk(R, a, xs, b)) ↔ (∃(n : ℕ) . member(R, n, a, b))
~~~

**范围**　由 3002 截取从重复处继续往下的一段，就可消去重复。步数可能减少，至少还剩最后一步。

### 3004

概念与条件　[`distinct_series_least`](../../PhilosophyLean/LanguageConstruction.lean#L1988) · [原书 4.1273](../Tractatus-lines.md#41273)

存在一条中间项互异的链，恰在每个包含 R 的传递关系都包含这一对首尾时。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(xs : List(O)) . SeparateWalk(R, a, xs, b)) ↔ (∀(T : O → O → Prop) . (∀(x, y : O) . R(x, y) ⟶ T(x, y)) ⟶ (∀(x, y, z : O) . T(x, y) ⟶ T(y, z) ⟶ T(x, z)) ⟶ T(a, b))
~~~

**范围**　把 3003 接到 2998。4.1252 说的后继包括整列各项给出的情形。

### 3005

概念与条件　[`repeatedMiddleInThirdTerm`](../../PhilosophyLean/LanguageConstruction.lean#L1996) · [原书 4.1252](../Tractatus-lines.md#41252)

第三式容许 x 与 y 同值时，首尾可由该式相连，恰在有一条中间项互异的三步链，或有一条两步链且其中间项与自己有 R 关系时。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . member(R,2,a,b) ↔ (∃(x, y : O) . SeparateWalk(R,a,x ∷ y ∷ [],b)) ∨ (∃(x : O) . R(a,x) ∧ R(x,x) ∧ R(x,b))
~~~

**范围**　在德文的 aRx、xRy、yRb 中让 y 和 x 同值，中间一项就成 xRx。若只看能否到达，可省去这一步。要说清第三式原有的条件，就须把 xRx 也写出。

### 3006

辅助引理　[`stopFirst`](../../PhilosophyLean/LanguageConstruction.lean#L2108) · [原书 4.1273](../Tractatus-lines.md#41273)

可将一条中间项互异的链换成首尾相同的另一条，中间项仍互异，都来自原链的中间项，且不含终点 b。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) (xs : List(O)) . SeparateWalk(R, a, xs, b) ⟶ (∃(ys : List(O)) . (∀(x : O) . x ∈ ys ⟶ x ∈ xs) ∧ ¬(b ∈ ys) ∧ SeparateWalk(R, a, ys, b))
~~~

**范围**　证明在至少走了一步之后第一次到达 b 时停下。若原来的中间项中没有起点，换过以后这一点也保留。

### 3007

概念与条件　[`avoidEndpoints`](../../PhilosophyLean/LanguageConstruction.lean#L2125) · [原书 4.1273](../Tractatus-lines.md#41273)

存在一条中间项互异且都异于两端的正步数通路，恰在原系列的某一项中能到达时。

~~~text
∀(O : 𝒰) (R : O → O → Prop) (a, b : O) . (∃(xs : List(O)) . ¬(a ∈ xs) ∧ ¬(b ∈ xs) ∧ SeparateWalk(R, a, xs, b)) ↔ (∃(n : ℕ) . member(R, n, a, b))
~~~

**范围**　先按 3002 除去中间出现的起点，再按 3006 在终点停下。首尾本身仍可相同。

## 事态的各种组合和基本命题的真值行

[4.26–4.42，参 5.101](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=122>)

> Wahrheitsmöglichkeiten der Elementarsätze

4.26 说列出所有真的基本命题，世界就完全描述了。4.27–4.31 逐项看 n 个事态的成立与不成立能怎样配合，再用 W 和 F 把相应的基本命题取值排成行。4.42 又数一遍，这次数的是一个句子能与其中哪些行相合。

### 3008

推论　[`allSentencesDetermined`](../../PhilosophyLean/LanguageConstruction.lean#L112) · [原书 4.26](../Tractatus-lines.md#426)

若两次赋值下为真的基本命题完全相同，那么它们构成的每个真值复合句在两次赋值下都同真同假。

~~~text
∀(A : 𝒰) (u, v : A → 𝔹) . (∀(a : A) . u(a) = true ↔ v(a) = true) ⟶ (∀(p : Formula(A)) . eval(u, p) = eval(v, p))
~~~

**范围**　先由 2887 得到每个基本命题的值相同，再按句子的构成把这项相同逐层传下去。

### 3019

辅助引理　[`rowCount`](../../PhilosophyLean/LanguageConstruction.lean#L2389) · [原书 4.27](../Tractatus-lines.md#427)

原子可判等时，按 n 项原子依次排表，所得行数为二的 n 次方。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (as : List(A)) . len(rows(as)) = 2 ^ len(as)
~~~

**范围**　每给出一个原子，每行就生出两行。程序容许名单中有重复，到这里数的是表长。4.27 算各种组合时各个事态有别。

### 3020

推论　[`coversRows`](../../PhilosophyLean/LanguageConstruction.lean#L2403) · [原书 4.31](../Tractatus-lines.md#431)

原子可判等时，任给一次赋值，在生成的表中总有一行与它在所列各项上一致。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (as : List(A)) (w : A → 𝔹) . ∃(v : A → 𝔹) . v ∈ rows(as) ∧ (∀(i : A) . i ∈ as ⟶ v(i) = w(i))
~~~

**范围**　这一步保证可能的组合都列得出。三项的图在 1922 年第 92 页按 F 的个数分组，程序的第四、第五行同印页的次序相反。

## 第三格留空的句子记号

[4.43–4.442，参 4.31、5.101](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=123>)

> Das Fehlen dieses Abzeichens

4.43 说没有 W 就是不相合。4.442 第三行 p 真 q 假，右栏恰好空在那里。只要行序固定，单单末栏就能表示这个句子的真值条件。横过来写是 WW–W，更明白的写法是 WWFW。

### 3009

例证　[`fourthTable`](../../PhilosophyLean/LanguageConstruction.lean#L1888) · [原书 4.442](../Tractatus-lines.md#4442)

按真真、假真、真假、假假的次序，非 p 或 q 的真值列为真、真、假、真。

~~~text
[rows : List(𝔹 → 𝔹) ≔ (λ(x : 𝔹) . true) ∷ (λ(a : 𝔹) . a) ∷ (λ(a : 𝔹) . notᵦ(a)) ∷ (λ(x : 𝔹) . false) ∷ []] map(λ(w : 𝔹 → 𝔹) . eval(w, disj(neg(atom(false)), atom(true))), rows) = true ∷ true ∷ false ∷ true ∷ []
~~~

**范围**　第三格空着，因为只有这一行前件真而后件假。这个句子到 5.101 列在第四项。

### 3022

辅助引理　[`twoRows`](../../PhilosophyLean/LanguageConstruction.lean#L2436) · [原书 4.31](../Tractatus-lines.md#431)

用通用排法给 p、q 两项排表，逐行读得的有序值对与书里的二元表次序相同。

~~~text
map(λ(w : 𝔹 → 𝔹) . ⟨w(false), w(true)⟩, rows(false ∷ true ∷ [])) = map(λ(w : 𝔹 → 𝔹) . ⟨w(false), w(true)⟩, ordered)
~~~

**范围**　在这张表里 p 每行一变，q 每两行一变。正是这个次序使 4.442 的单独一栏可以读成若 p 则 q。

## 重言式和矛盾式在符号系统中的位置

[4.46–4.4661，参 5.4733](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=124>)

> Tautologie und Kontradiktion sind sinnlos

一切行都真的重言式和一切行都假的矛盾式，4.461 叫作 sinnlos，4.4611 接着说它们仍属符号系统，并非 unsinnig。知道「下雨或不下雨」没有告诉人天气如何。下列推演先要求用到的记号有解释，再看式子和它的否定是否各自恒真。

### 3010

例证　[`extremes`](../../PhilosophyLean/LanguageConstruction.lean#L133) · [原书 4.461](../Tractatus-lines.md#4461)

任一句子与它的否定作析取就恒真，作合取就不可能真。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Valid(disj(p, neg(p))) ∧ Impossible(both(p, neg(p)))
~~~

**范围**　前者是 4.461 所举「下雨或不下雨」的形式，后者给出 4.46 的另一个极端。

### 3011

概念与条件　[`distinguishesWorlds`](../../PhilosophyLean/LanguageConstruction.lean#L6714) · [原书 4.463](../Tractatus-lines.md#4463)

一个式子既能真又能假，恰在有两次赋值给它不同的真值时。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ↔ (∃(u, v : A → 𝔹) . eval(u, p) ≠ eval(v, p))
~~~

**范围**　在二值解释中，这样的句子给某些情形留下余地，排除另一些。4.463 正从给事实留下的余地来说。

### 3012

概念与条件　[`failedRow`](../../PhilosophyLean/LanguageConstruction.lean#L6640) · [原书 4.46](../Tractatus-lines.md#446)

原子可判等时，查表所得并非恒真，恰在有赋值使该式为假时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . test(p) = false ↔ (∃(w : A → 𝔹) . eval(w, p) = false)
~~~

**范围**　只须枚举有限式子里实际出现的原子。3086 说明表上每一行都真便是有效。

### 3013

概念与条件　[`inspectBipolar`](../../PhilosophyLean/LanguageConstruction.lean#L6658) · [原书 4.46](../Tractatus-lines.md#446)

目标原子可判等时，原式和它的否定都得到「不恒真」这个结果，恰在原式可解释成一个可真可假的式子时。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . inspect(a, p) = some(⟨false, false⟩) ↔ (∃(q : Formula(A)) . interpret(a, p) = some(q) ∧ Bipolar(q))
~~~

**范围**　原式有不合的一行，给出假例。否定式也有不合的一行，就给出原式的真例。解释不全时没有这一对结果。

### 3014

概念与条件　[`inspectExtremes`](../../PhilosophyLean/LanguageConstruction.lean#L6673) · [原书 4.4611](../Tractatus-lines.md#44611)

给定记号的指派，目标原子可判等。检验只报原式恒真，恰在依此指派可得到解释且所得的式子有效时。只报否定式恒真，恰在依此指派可得到解释且所得的式子不可能真时。检验不会同时报两式恒真。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . (inspect(a, p) = some(⟨true, false⟩) ↔ (∃(q : Formula(A)) . interpret(a, p) = some(q) ∧ Valid(q))) ∧ (inspect(a, p) = some(⟨false, true⟩) ↔ (∃(q : Formula(A)) . interpret(a, p) = some(q) ∧ Impossible(q))) ∧ inspect(a, p) ≠ some(⟨true, true⟩)
~~~

**范围**　两端都有完整的真值表。4.4611 说它们仍属符号系统，正可就此看出。

### 3015

概念与条件　[`neutralExactly`](../../PhilosophyLean/LanguageConstruction.lean#L1896) · [原书 4.465](../Tractatus-lines.md#4465)

一个式子恒真，恰在把它与任一式合取都在每次赋值下保持后者的真值时。

~~~text
∀(I : 𝒰) (t : Formula(I)) . Valid(t) ↔ (∀(p : Formula(I)) (w : I → 𝔹) . Ground(both(t, p), w) ↔ Ground(p, w))
~~~

**范围**　4.465 先说合取仍说原句所说的，继而称两者同一。这里证明真值根据相同，也由这种相同倒推出前一项恒真。

## 5.101 的十六列

[5.1–5.11，参 4.31、4.42、4.442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=127>)

> Wahrheitsgründe

p、q 先按四种可能排成固定次序，各行末尾又总能取 W 或 F。十六种读数从全 W 排到全 F，p 本身是 WFWF，q 本身是 WWFF。某列中标 W 的那些可能，5.101 末句称为这个句子的真值根据。

### 3016

校读　[`allPrinted`](../../PhilosophyLean/LanguageConstruction.lean#L2048) · [原书 5.101](../Tractatus-lines.md#5101)

逐一计算目录中的公式，得到的各列与依德文次序录入的十六列全相同。

~~~text
map(col, catalogue) = printed
~~~

**范围**　第八项依原式把两个合取作析取。第十五项德文作 q 与 p，英译是 p 与 q。式子依德文的先后，读数都是 WFFF。

### 3017

推论　[`exhaust`](../../PhilosophyLean/LanguageConstruction.lean#L2052) · [原书 5.101](../Tractatus-lines.md#5101)

四个位置分别任取真假，排成的一列总能在印出的十六列里找到。

~~~text
∀(a, b, c, d : 𝔹) . a ∷ b ∷ c ∷ d ∷ [] ∈ printed
~~~

**范围**　输入的四行已经固定。依 4.42 数整句和这些行相合或不合的取法，就有这些列。

### 3018

推论　[`fullTable`](../../PhilosophyLean/LanguageConstruction.lean#L2057) · [原书 5.101](../Tractatus-lines.md#5101)

给两个原子上的任一真值函数，目录中都有一个公式在每个赋值上给出该函数的值。

~~~text
∀(f : (𝔹 → 𝔹) → 𝔹) . ∃(p : Formula(𝔹)) . p ∈ catalogue ∧ (∀(w : 𝔹 → 𝔹) . eval(w, p) = f(w))
~~~

**范围**　原表四行穷尽两原子的赋值。用 3017 找到所需的列，再用 3016 取出与它相应的式子。

### 3021

推论　[`sameOnRows`](../../PhilosophyLean/LanguageConstruction.lean#L2422) · [原书 4.31](../Tractatus-lines.md#431)

若原子可判等且有限清单已列尽原子，那么两个真值函数在排出的各行都相同，恰在它们是同一函数时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (as : List(A)) . (∀(a : A) . a ∈ as) ⟶ (∀(f, g : (A → 𝔹) → 𝔹) . (∀(v : A → 𝔹) . v ∈ rows(as) ⟶ f(v) = g(v)) ↔ f = g)
~~~

**范围**　3020 保证每个赋值都能在所列各处与某一行相同。名单无遗漏，便是赋值本身相同。

## 从 q 推出 p 所见的两种包含

[5.11–5.124，1922 年德文第 104、106 页，参 1921 年第 229 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)

> des zweiten Wahrheitsgründe des ersten sind

依 5.11，诸前提共有的真值根据都得是结论的真值根据。5.12 先写结论 p，再写前提 q。1922 年把第二句的根据放在第一句的根据中。1921 年初刊两序词相反。5.122 又说 p 的意思包含在 q 的意思里。

### 3190

概念与条件　[`single_iff_inclusion`](../../PhilosophyLean/Wittgenstein.lean#L42) · [原书 5.12](../Tractatus-lines.md#512)

从单独的 q 推出 p，恰在 q 的每一真值根据也是 p 的真值根据时。

~~~text
∀(Atom : 𝒰) (q, p : Formula(Atom)) . Consequence(q ∷ [], p) ↔ (∀(v : Atom → 𝔹) . Ground(q, v) ⟶ Ground(p, v))
~~~

**范围**　按 1922 年版，第二句是 q，第一句是 p。5.12 用 wenn 引出条件。这里的双向式把 5.11 的定义用于只有一项的前提表。

### 3024

概念与条件　[`senseInclusion`](../../PhilosophyLean/LanguageConstruction.lean#L156) · [C38](../../READINGS.md#c38) · [原书 5.122](../Tractatus-lines.md#5122)

以句子排除的可能表示它的内容，从 q 推出 p，恰在 p 的内容包含于 q 的内容中时。

~~~text
∀(A : 𝒰) (q, p : Formula(A)) . Consequence(q ∷ [], p) ↔ ContentPart(p, q)
~~~

**范围**　5.12 把 q 的真行放在 p 的真行之内。改看哪些行被排除，包含方向就反了过来。这是这里对 5.122 所说意思的一种解释。

## 同时肯定 p 和 q 的句子

[5.124–5.1241，参 4.46–4.463](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)

> welche „ p“ bejahen

5.124 说一句话肯定从它推出的每一句。合取既肯定 p 也肯定 q。5.1241 接着说，若没有一个有意义的句子同时肯定二者，两句就相对立。以下把这里的「有意义」落实为能真也能假。

### 3186

概念与条件　[`bothGround`](../../PhilosophyLean/LanguageConstruction.lean#L125) · [原书 5.1241](../Tractatus-lines.md#51241)

一个赋值是合取的真值根据，恰在它是两项共有的真值根据时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . Ground(both(p, q), w) ↔ Ground(p, w) ∧ Ground(q, w)
~~~

**范围**　这里用联合否定两项各自的否定来写合取。要让这一句真，就得两项都真。

### 3025

概念与条件　[`conjunctionContent`](../../PhilosophyLean/LanguageConstruction.lean#L172) · [原书 5.1241](../Tractatus-lines.md#51241)

合取排除一个赋值，恰在至少有一项排除它时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . Excludes(both(p, q), w) ↔ Excludes(p, w) ∨ Excludes(q, w)
~~~

**范围**　接 3024 把排除的情形看作内容。合取把前一项排除的和后一项排除的全都排除了。

### 3023

概念与条件　[`commonAssertion`](../../PhilosophyLean/LanguageConstruction.lean#L2077) · [C39](../../READINGS.md#c39) · [原书 5.1241](../Tractatus-lines.md#51241)

若 p 能真也能假，就有一个能真能假的句子同时推出 p、q，当且仅当 p、q 有共同的真值根据。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Bipolar(p) ⟶ ((∃(r : Formula(A)) . Bipolar(r) ∧ Consequence(r ∷ [], p) ∧ Consequence(r ∷ [], q)) ↔ (∃(w : A → 𝔹) . Ground(p, w) ∧ Ground(q, w)))
~~~

**范围**　从同时肯定二者的句子取一真例，就得到共同根据。反过来用合取，拿共同根据作它的真例，再取 p 的一个假例作它的假例。

## 从句子的结构看出推断

[5.13–5.132，尤其 5.1311](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)

> der innere Zusammenhang offenbar

由 p 或 q 以及非 p 推到 q，原来的记法遮住了两个前提在形式上的关系。5.1311 用一根竖线表示「既非……也非……」，把前提换写成 (p∣q)∣(p∣q) 和 p∣p。括号里又举由全称式推出一个实例。

### 3191

例证　[`nor_encodes_disjunction`](../../PhilosophyLean/Wittgenstein.lean#L52) · [原书 5.1311](../Tractatus-lines.md#51311)

先联合否定 p 和 q，再把所得式与自身一同联合否定，逐行都与 p 或 q 同值。

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) (v : Atom → 𝔹) . eval(v, nor(nor(p, q), nor(p, q))) = eval(v, disj(p, q))
~~~

**范围**　5.1311 第一处改写，中间的竖线两边各是同一个「既非 p 也非 q」。

### 3192

例证　[`nor_encodes_negation`](../../PhilosophyLean/Wittgenstein.lean#L59) · [原书 5.1311](../Tractatus-lines.md#51311)

将 p 同自身联合否定，在每个赋值下都与非 p 同值。

~~~text
∀(Atom : 𝒰) (p : Formula(Atom)) (v : Atom → 𝔹) . eval(v, nor(p, p)) = eval(v, neg(p))
~~~

**范围**　两处都写 p，就把第二个前提也换成了同一种记法。

### 3193

推论　[`disjunctive_syllogism`](../../PhilosophyLean/Wittgenstein.lean#L66) · [原书 5.1311](../Tractatus-lines.md#51311)

由 p 或 q 和非 p 可以推出 q。

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) . Consequence(disj(p, q) ∷ neg(p) ∷ [], q)
~~~

**范围**　两个前提同真时，p 那一支已排除，析取要真只能 q 真。这正是 5.1311 起首的推论。

### 3194

推论　[`syllogism_in_nor_notation`](../../PhilosophyLean/Wittgenstein.lean#L83) · [原书 5.1311](../Tractatus-lines.md#51311)

两个前提都只用联合否定来写，仍能推出 q。

~~~text
∀(Atom : 𝒰) (p, q : Formula(Atom)) . Consequence(nor(nor(p, q), nor(p, q)) ∷ nor(p, p) ∷ [], q)
~~~

**范围**　在共同的真值根据处，用 3191 和 3192 分别把两式读回，再用 3193。

### 3195

概念与条件　[`grounds_in_stroke_notation`](../../PhilosophyLean/Wittgenstein.lean#L96) · [原书 5.1311](../Tractatus-lines.md#51311)

任一赋值使两个竖线式同真，恰在其中 p 假而 q 真时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . CommonGround(Formula.nor(Formula.nor(p,q),Formula.nor(p,q)) ∷ Formula.nor(p,p) ∷ [],w) ↔ ¬Ground(p,w) ∧ Ground(q,w)
~~~

**范围**　第二个前提把 p 输入两次，要求 p 假。将这一点带到第一个前提，两边的 p∣q 都取非 q 的值，外面再否定一次，所得就是 q 的值。

### 3026

推论　[`generalToInstance`](../../PhilosophyLean/LanguageConstruction.lean#L264) · [原书 5.1311](../Tractatus-lines.md#51311)

在给定赋值下，若把一切实例的否定联合否定所得为真，任取一个实例就都为真。

~~~text
∀(A, B : 𝒰) (F : B → Formula(A)) (w : A → 𝔹) . jointDenial(λ(b : B) . neg(F(b)), w) ⟶ (∀(b : B) . Ground(F(b), w))
~~~

**范围**　5.1311 括号里说，能推到 fa 显示全称性已在原记号里。这里用后文的联合否定来写这个全称条件。

## 各个基本命题和能互推的两句

[5.134、5.14–5.141](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=129>)

> Aus einem Elementarsatz lässt sich kein anderer folgern

5.134 说从一个基本命题推不出另一个。5.14 要按推出关系辨明哪一句说得更多，5.141 又说，若彼此都能推出，两者就是同一个句子。

### 3027

推论　[`distinctAtoms`](../../PhilosophyLean/LanguageConstruction.lean#L180) · [原书 5.134](../Tractatus-lines.md#5134)

若两个基本命题彼此有别且能判等，就不能从前一个推出后一个。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (a, b : A) . a ≠ b ⟶ ¬Consequence(atom(a) ∷ [], atom(b))
~~~

**范围**　可令前一个真而后一个假。这一步用到两个不同的基本命题可以独立赋值。

### 3187

推论　[`reciprocal`](../../PhilosophyLean/LanguageConstruction.lean#L190) · [原书 5.141](../Tractatus-lines.md#5141)

若 p 从 q 推出，q 又从 p 推出，两者就在每次赋值下同值。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(q ∷ [], p) ⟶ Consequence(p ∷ [], q) ⟶ (∀(w : A → 𝔹) . eval(w, p) = eval(w, q))
~~~

**范围**　沿两个方向各用一次 5.12。这里把 5.141 所说的同一理解为真值根据相同。

## 真值根据的比数和独立句

[5.15–5.152，1921 年第 231 页，1922 与 1933 年第 110 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=130>)

> Wahrheitsargumente

r 给 s 的概率，按 5.151 用两者同真的行数比 r 的真行数。5.152 初刊作「没有共同的真值根据」，1922 年改作「没有共同的真值自项」。说到相互给出二分之一，1922 年把两个基本命题放在括号里作例子，1933 年直接用两个基本命题作主语。

### 3028

推论　[`certaintyCount`](../../PhilosophyLean/LanguageConstruction.lean#L201) · [原书 5.152](../Tractatus-lines.md#5152)

若 q 推出 p，则任何行表中 q、p 的共同真行数都等于 q 的真行数。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(q ∷ [], p) ⟶ (∀(rows : List(A → 𝔹)) . countTrue(both(q, p), rows) = countTrue(q, rows))
~~~

**范围**　所有 q 的真值根据都已是 p 的真值根据。分母为正，比就是一。若表中 q 从不真，两数同为零，这时未定出比值。

### 3029

例证　[`ratios`](../../PhilosophyLean/LanguageConstruction.lean#L2092) · [原书 5.151](../Tractatus-lines.md#5151)

令 r 为 p 或 q。在二元表上，r 给 p 的概率是二比三，反过来 p 给 r 的概率是二比二。

~~~text
[p : Formula(𝔹) ≔ atom(false)] [r : Formula(𝔹) ≔ disj(p, atom(true))] countTrue(both(r, p), ordered) = 2 ∧ countTrue(r, ordered) = 3 ∧ countTrue(both(p, r), ordered) = 2 ∧ countTrue(p, ordered) = 2
~~~

**范围**　用 5.101 中 p 那一列和 p 或 q 那一列来数。对调以后，重合的位置还是两个，分母跟着改变。

### 3188

例证　[`independentHalf`](../../PhilosophyLean/LanguageConstruction.lean#L222) · [原书 5.152](../Tractatus-lines.md#5152)

两个基本命题的四行表中，二者同真有一行，第一项真有两行。

~~~text
countTrue(both(atom(false), atom(true)), pairRows) = 1 ∧ countTrue(atom(false), pairRows) = 2
~~~

**范围**　四种组合各一次。照同样办法调换两项，仍是一比二。

### 3030

校读　[`disjointComposite`](../../PhilosophyLean/LanguageConstruction.lean#L246) · [原书 5.152](../Tractatus-lines.md#5152)

三个基本命题的八种赋值中，第一项真有四行，其中又使后两项的析取为真的有三行。

~~~text
countTrue(both(atom(first), disj(atom(second), atom(third))), tripleRows) = 3 ∧ countTrue(atom(first), tripleRows) = 4
~~~

**范围**　虽不共用真值自项，所得却是四分之三。这使 1922 年的概括遇到困难。1933 年把二分之一那句限于两个基本命题，已不再包括这个析取式。

## 运算的相继应用

[5.242、5.251–5.254](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>)

> Das allgemeine Glied einer Formenreihe

已有一次运算的结果，又拿这个结果作下一次运算的基础。5.2522 用 \[a, x, O′x\] 依次标出首项、任一项和紧随的一项。5.253–5.254 又说到运算的作用可以相消，例子仍是双重否定。

### 3031

概念与条件　[`leastSeries`](../../PhilosophyLean/LanguageConstruction.lean#L2444) · [原书 5.2522](../Tractatus-lines.md#52522)

从首项起有限次施行运算能得到 x，恰在凡是首项具有、又由运算保持的性质，x 也具有时。

~~~text
∀(A : 𝒰) (op : A → A) (a, x : A) . (∃(n : ℕ) . iterate(op, n, a) = x) ↔ (∀(P : A → Prop) . P(a) ⟶ (∀(y : A) . P(y) ⟶ P(op(y))) ⟶ P(x))
~~~

**范围**　零次就是首项本身。用对运算封闭的条件来说明 5.2523 所说的「如此等等」。

### 3032

推论　[`cancellation`](../../PhilosophyLean/LanguageConstruction.lean#L2463) · [原书 5.254](../Tractatus-lines.md#5254)

连续加 n 次否定，原式最外层连续否定号的数目增加 n。添偶数次否定与原式同值，添奇数次与一次否定同值。

~~~text
∀(A : 𝒰) (p : Formula(A)) (n : ℕ) (w : A → 𝔹) . strokes(iterate(neg, n, p)) = strokes(p) + n ∧ eval(w, iterate(neg, 2 · n, p)) = eval(w, p) ∧ eval(w, iterate(neg, 2 · n + 1, p)) = eval(w, neg(p))
~~~

**范围**　5.254 说运算可以消失。表上的值已复原，写下的否定号在最外层逐个数，遇到析取等记号就停。

## 把已有结构的句子放到表中

[5.3–5.32，参 4.31、4.442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>)

> wenn „ p“ , „ q “ , „ r“ , etc. nicht Elementarsätze sind

5.31 又指向 4.31 的图和 4.442 那个 WWFW 的例子。即使 p、q 已经是基本命题的真值函数，按表把两者联结起来，所得仍是基本命题的一个真值函数。

### 3033

推论　[`plugTruth`](../../PhilosophyLean/LanguageConstruction.lean#L2491) · [原书 5.3](../Tractatus-lines.md#53)

把各个句子代进一个式子再求值，等于先求这些句子的值，再把所得的值逐个配给原来的位置来求值。

~~~text
∀(A, I : 𝒰) (base : I → Formula(A)) (p : Formula(I)) (w : A → 𝔹) . eval(w, plug(base, p)) = eval(λ(i : I) . eval(w, base(i)), p)
~~~

**范围**　按外层式子的构成归纳。代入的句子可以有共同的基本命题。

### 3035

例证　[`wwfwWithCompoundInputs`](../../PhilosophyLean/LanguageConstruction.lean#L2511) · [原书 5.31](../Tractatus-lines.md#531)

在 WWFW 的两个位置上代入任意式 p、q。所得句为假恰在 p 真 q 假时。它恒真恰在由 p 能推出 q 时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . [f : 𝔹 → Formula(A) ≔ λ(i : 𝔹) . if i = true then q else p] [wwfw : Formula(𝔹) ≔ Formula.disj(Formula.neg(Formula.atom(false)),Formula.atom(true))] (∀(w : A → 𝔹) . ¬Ground(plug(f,wwfw),w) ↔ Ground(p,w) ∧ ¬Ground(q,w)) ∧ (Valid(plug(f,wwfw)) ↔ Consequence(p ∷ [],q))
~~~

**范围**　5.31 明指 4.442 的句子记号。若代入后的两项能取一真一假且 p 为真，就会用到第三行。若推论成立，这一行就用不到。

### 3034

推论　[`combinedOperation`](../../PhilosophyLean/LanguageConstruction.lean#L2501) · [原书 5.3](../Tractatus-lines.md#53)

若外层各位置可判等，有起始项又有穷尽各位置的有限表，那么任一真值函数作用于给定诸句的值，都能用原来基本命题上的二元联合否定树表示。

~~~text
∀(A, I : 𝒰) (inst : DecidableEq(I)) (seed : I) (as : List(I)) . (∀(i : I) . i ∈ as) ⟶ (∀(f : (I → 𝔹) → 𝔹) (base : I → Formula(A)) . ∃(t : NTree(A)) . ∀(w : A → 𝔹) . eval(w, readN(t)) = f(λ(i : I) . eval(w, base(i))))
~~~

**范围**　先表示外层的表，再代入这些句子，最后改写为联合否定。合成一个真值函数可以经过多次运算。

## 真值运算的交叉定义

[5.41–5.441，参 5.451](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=134>)

> kreuzweisen Definierens

5.42 用否定和析取定义蕴涵，又用否定和蕴涵定义析取。5.441 另举两个说法相同的例子，一处由否定存在句来写全称，另一处从 fx 和 x 等于 a 来写 fa。

### 3036

推论　[`crossDefinition`](../../PhilosophyLean/LanguageConstruction.lean#L2531) · [原书 5.42](../Tractatus-lines.md#542)

非 p 蕴涵 q 与 p 或 q 同值。把前件写成双重否定的 p，所得又与 p 蕴涵 q 同值。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . eval(w, arrow(neg(p), q)) = eval(w, disj(p, q)) ∧ eval(w, arrow(neg(neg(p)), q)) = eval(w, arrow(p, q))
~~~

**范围**　先按「非 p 或 q」定义蕴涵，再通过蕴涵取回析取。第二式再把取回的析取用于定义蕴涵。

### 3037

推论　[`inContext`](../../PhilosophyLean/LanguageConstruction.lean#L2538) · [原书 5.41](../Tractatus-lines.md#541)

若两套代入的句子在每个位置都处处同值，那么把它们分别填入任一真值语境，所得两式在每次赋值下也同值。

~~~text
∀(A, I : 𝒰) (u, v : I → Formula(A)) (c : Formula(I)) . (∀(i : I) (w : A → 𝔹) . eval(w, u(i)) = eval(w, v(i))) ⟶ (∀(w : A → 𝔹) . eval(w, plug(u, c)) = eval(w, plug(v, c)))
~~~

**范围**　各用一次 3033，便知外层各个位置实际取得的值全相同。

### 3038

概念与条件　[`equalityInstance`](../../PhilosophyLean/LanguageConstruction.lean#L2546) · [原书 5.441](../Tractatus-lines.md#5441)

有 x 满足 F 且等于 a，恰在 a 满足 F 时。

~~~text
∀(O : 𝒰) (F : O → Prop) (a : O) . (∃(x : O) . F(x) ∧ x = a) ↔ F(a)
~~~

**范围**　5.441 的第二个例子。证明借助元语言的相等把 a 代进去，5.53 接着才说明同一怎样见于记号。

### 3039

概念与条件　[`universalByDenial`](../../PhilosophyLean/LanguageConstruction.lean#L2554) · [原书 5.441](../Tractatus-lines.md#5441)

在任一赋值下，把一切实例的否定联合否定，恰在各个实例都真时为真。

~~~text
∀(A, I : 𝒰) (F : I → Formula(A)) (w : A → 𝔹) . jointDenial(λ(i : I) . neg(F(i)), w) ↔ (∀(i : I) . Ground(F(i), w))
~~~

**范围**　依 5.52 把 5.441 第一个例子读成没有反例。每个实例在这里都已有确定的真假。

## 否定、析取和括号

[5.46–5.4611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=136>)

> Interpunktionen

5.46 先写 p 或 q，又写非（p 或非 q）。正确引进逻辑记号时，记号怎样配合、各种括号怎样起作用，也已一并给定。5.4611 把运算记号比作标点。

### 3040

例证　[`negationOfTheCombination`](../../PhilosophyLean/LanguageConstruction.lean#L2564) · [原书 5.46](../Tractatus-lines.md#546)

给定否定和析取的读法，非（p 或非 q）恰在 p 假 q 真时为真，逐行同于联合否定 p 与非 q。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) (w : A → 𝔹) . (Ground(Formula.neg(Formula.disj(p,Formula.neg(q))),w) ↔ ¬Ground(p,w) ∧ Ground(q,w)) ∧ eval(w,Formula.neg(Formula.disj(p,Formula.neg(q)))) = eval(w,Formula.nor(p,Formula.neg(q)))
~~~

**范围**　原例中里面的否定只管 q，外面的否定管整个析取。两处否定的作用都已由同一项真值运算给出。

## 「苏格拉底是相同的」

[5.473、5.4733，参 3.323、4.064](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=137>)

> Sokrates ist identisch

5.473 先说没有叫作 identisch 的性质，接着说少了一个人为的规定。5.4733 指出，没有给这个词作形容词时的意义。用作等号时，起表意作用的关系已经不同。

### 3041

例证　[`missingAdjective`](../../PhilosophyLean/LanguageConstruction.lean#L6456) · [原书 5.4733](../Tractatus-lines.md#54733)

若同一记号用作等号时已有解释，用作形容词时尚无解释，就不能只按记号给解释而得到这两个结果。任给形容词一种读法，可以只在这一处补上，同时保留其余解释。

~~~text
∀(S, M : 𝒰) (assign : S → Role → Option(M)) (g : S) (eq : M) . assign(g,Role.identity) = some(eq) ⟶ assign(g,Role.adjective) = none ⟶ ¬(∃(read : S → Option(M)) . ∀(s : S) (r : Role) . read(s) = assign(s,r)) ∧ (∀(meaning : M) . ∃(added : S → Role → Option(M)) . added(g,Role.adjective) = some(meaning) ∧ (∀(s : S) (r : Role) . (s ≠ g ∨ r ≠ Role.adjective) ⟶ added(s,r) = assign(s,r)))
~~~

**范围**　「苏格拉底是相同的」缺的是把 identisch 用作形容词的规定。表项记下约定的读法。补入哪种读法仍要另行规定。

### 3042

概念与条件　[`inspectMissing`](../../PhilosophyLean/LanguageConstruction.lean#L6692) · [原书 5.4733](../Tractatus-lines.md#54733)

目标原子可判等时，先解释一个式子，再按真值表分类，两步合起来没有结果，恰在式中至少有一个原子还未配到解释时。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . inspect(a, p) = none ↔ (∃(i : I) . i ∈ letters(p) ∧ a(i) = none)
~~~

**范围**　每个原子已按用法区分。在所有用到的原子都取得解释以后，真值分类才有结果。

### 3043

推论　[`futureAgreement`](../../PhilosophyLean/LanguageConstruction.lean#L6700) · [原书 5.4733](../Tractatus-lines.md#54733)

设目标原子可判等，给定其中一个作为默认值。若 p 中有原子缺解释，非 p 和 p 蕴涵 p 都仍缺解释。利用它就能保留旧表项补足其余表项。任何完整的改写都会使后一个式子恒真。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(A)) (a : I → Option(A)) (p : Formula(I)) . (∃(i : I) . i ∈ letters(p) ∧ a(i) = none) ⟶ (∀(defaultValue : A) . inspect(a, neg(p)) = none ∧ inspect(a, arrow(p, p)) = none ∧ (∃(f : I → A) . ∀(i : I) (x : A) . a(i) = some(x) ⟶ f(i) = x) ∧ (∀(f : I → A) . Valid(recode(f, arrow(p, p)))))
~~~

**范围**　默认值的量词管到整个结论，目标域为空时本式没有给出检验结果。4.064 说，否定的正是原句已有的意思。即使补全以后的整张真值表一律为真，也仍须给构成原句的记号以解释。

## 规定句子变项的值与联合否定

[5.5–5.51，参 5.52–5.521](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=138>)

> Die direkte Aufzählung

5.501 说横线表示变项在括号里代表它的所有值。可以直接列举，给出一个函数的全体值，也可以给出形成这些句子的规律。5.502 把所有这些句子的联合否定写作 N。只有一个值时就是普通的否定，有两个值时就是「既非这个也非那个」。

### 3044

推论　[`successiveN`](../../PhilosophyLean/LanguageConstruction.lean#L300) · [原书 5.5](../Tractatus-lines.md#55)

把这里的任一公式改写为只用二元联合否定联结的树，再读作公式，在每个赋值下都保留原值。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . eval(w, readN(toN(p))) = eval(w, p)
~~~

**范围**　从已有的有限式出发。沿着树的每一层，用 5.1311 给出的两种换写来处理否定和析取。

### 3045

推论　[`finiteDenial`](../../PhilosophyLean/LanguageConstruction.lean#L2582) · [原书 5.501](../Tractatus-lines.md#5501)

给一份有限的句子表和一个起始句，可构造一棵二元联合否定树，它为真，恰在表中没有一句为真时。

~~~text
∀(A : 𝒰) (seed : Formula(A)) (ps : List(Formula(A))) (w : A → 𝔹) . Ground(readN(toN(denyList(seed, ps))), w) ↔ (∀(p : Formula(A)) . p ∈ ps ⟶ ¬Ground(p, w))
~~~

**范围**　这是 5.501 的第一种给法。为空表另定了写法，用起始句同自己的否定作析取。

### 3046

推论　[`sameRange`](../../PhilosophyLean/LanguageConstruction.lean#L2596) · [原书 5.502](../Tractatus-lines.md#5502)

若两种给法中每个句子都能在另一种给法中找到，那么它们的联合否定在每一赋值下都同真同假。

~~~text
∀(A, I, J : 𝒰) (f : I → Formula(A)) (g : J → Formula(A)) . (∀(i : I) . ∃(j : J) . f(i) = g(j)) ⟶ (∀(j : J) . ∃(i : I) . g(j) = f(i)) ⟶ (∀(w : A → 𝔹) . jointDenial(f, w) ↔ jointDenial(g, w))
~~~

**范围**　5.501 说这里各项的次序无关紧要。推演也容许重复，不要求两个指标集一一对应。

### 3047

例证　[`evenSeries`](../../PhilosophyLean/LanguageConstruction.lean#L2611) · [原书 5.501](../Tractatus-lines.md#5501)

从 p 开始，每次再添两重否定，把整列联合否定，所得与非 p 同真同假。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . jointDenial(λ(n : ℕ) . iterate(neg, 2 · n, p), w) ↔ Ground(neg(p), w)
~~~

**范围**　取 5.43 的双重否定系列来说明按规律给值。起头有 p，后面每一项也都与 p 同值。

### 3048

推论　[`noTreeForAll`](../../PhilosophyLean/LanguageConstruction.lean#L2620) · [原书 5.501](../Tractatus-lines.md#5501)

以自然数给独立的基本命题编号。把每项先否定，再对全体作联合否定，所得没有一棵有限二元树能在一切赋值下表示。

~~~text
∀(t : NTree(ℕ)) . ¬(∀(w : ℕ → 𝔹) . Ground(readN(t), w) ↔ jointDenial(λ(i : ℕ) . neg(atom(i)), w))
~~~

**范围**　3039 把这项条件读作所有原子都真。依 2940，任一有限式都还留有用不到的原子。这里须注意对树的大小和元数的限制。

## 由一条规律给出整个系列

[5.501–5.512，参 5.2522、5.254](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=139>)

> Formenreihe

5.501 第三种给法用规律指定整个形式系列。5.512 举非 p、三次否定 p、非 p 或非 p、非 p 与非 p。它们都在否定 p，把字面各异的记号放在一起，才容易看出作者所说的共同规则。

### 3081

推论　[`finiteCycle`](../../PhilosophyLean/LanguageConstruction.lean#L3218) · [原书 5.501](../Tractatus-lines.md#5501)

若运算把同表的两式仍送到同表的两式，且第 r 项和第 r 加 d 项同表，d 为正，则全列的联合否定等价于从零数起前 r 加 d 项的联合否定。

~~~text
∀(A : 𝒰) (op : Formula(A) → Formula(A)) (p : Formula(A)) . PreservesTables(op) ⟶ (∀(r, d : ℕ) . 0 < d ⟶ (∀(w : A → 𝔹) . eval(w, iterate(op, r + d, p)) = eval(w, iterate(op, r, p))) ⟶ (∀(w : A → 𝔹) . jointDenial(λ(n : ℕ) . iterate(op, n, p), w) ↔ jointDenial(λ(i : Fin(r + d)) . iterate(op, val(i), p), w)))
~~~

**范围**　同表的两项再经相同运算仍同表。把后面的一项往前移 d 位，反复移到前面所列的范围内，真值表不变。

### 3082

例证　[`noDenialOfOrbit`](../../PhilosophyLean/LanguageConstruction.lean#L3249) · [原书 5.51](../Tractatus-lines.md#551)

从 p 起每次否定一遍，把所得全列联合否定，没有赋值能使它为真。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . ¬jointDenial(λ(n : ℕ) . iterate(neg, n, p), w)
~~~

**范围**　起头两项已有 p 和非 p。再下一项又与 p 同表，所以也可依 3081 取前两项来算。

### 3083

例证　[`commonNegationRule`](../../PhilosophyLean/LanguageConstruction.lean#L3262) · [原书 5.512](../Tractatus-lines.md#5512)

三次否定 p，把非 p 与非 p 作析取，或把它们作合取，每一式都同非 p 同值，恰在 p 假时为真。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . [n : Formula(A) ≔ Formula.neg(p)] eval(w,Formula.neg(Formula.neg(n))) = eval(w,n) ∧ eval(w,Formula.disj(n,n)) = eval(w,n) ∧ eval(w,both(n,n)) = eval(w,n) ∧ (Ground(n,w) ↔ ¬Ground(p,w))
~~~

**范围**　依 5.512 所列的四种写法，逐一看它们对每种真值可能所起的作用。

## 共有的东西与完全在外的句子

[5.513，参 5.124–5.1241](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=139>)

> ganz ausserhalb

5.513 先把同时肯定 p、q 的符号所共有的写成合取，把肯定其中之一的符号所共有的写成析取。接着说每个句子只有一个反面，因为完全在它外面的句子只有一个。以下依 5.124 用推出关系解释「肯定」。

### 3049

概念与条件　[`affirmingBothOrEither`](../../PhilosophyLean/LanguageConstruction.lean#L2635) · [原书 5.513](../Tractatus-lines.md#5513)

一句话推出合取，恰在它推出两项各自时。析取推出一句话，恰在两项各自都推出那句话时。

~~~text
∀(A : 𝒰) (p, q, r : Formula(A)) . (Consequence(r ∷ [],both(p,q)) ↔ Consequence(r ∷ [],p) ∧ Consequence(r ∷ [],q)) ∧ (Consequence(Formula.disj(p,q) ∷ [],r) ↔ Consequence(p ∷ [],r) ∧ Consequence(q ∷ [],r))
~~~

**范围**　凡肯定二者的，也肯定合取。若一句话已是两项共同的后果，析取便足以肯定它。这里沿两个方向说明 5.513 的「共有」。

### 3050

概念与条件　[`complementCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L2652) · [原书 5.513](../Tractatus-lines.md#5513)

q 和 p 没有共同真值根据，且每个与 p 不能同真的句子都推出 q，恰在 q 和非 p 的真值根据完全相同时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Apart(p, q) ∧ (∀(r : Formula(A)) . Apart(p, r) ⟶ Consequence(r ∷ [], q)) ↔ (∀(w : A → 𝔹) . Ground(q, w) ↔ Ground(neg(p), w))
~~~

**范围**　把「完全在外」读成收尽 p 以外的可能。第二个条件尤其可用于非 p 自己，故每个在 p 之外的可能都已在 q 之内。

## 一切取值、存在和可能

[5.52–5.525](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=140>)

> sämtliche Werte

5.52 让句子变项取遍函数 fx 的所有值，再把联合否定写成「没有一个 x 满足 fx」。5.521 将「全体」与真值函数分开。5.525 又批评把存在句翻成「fx 是可能的」。

### 3051

概念与条件　[`noInstance`](../../PhilosophyLean/LanguageConstruction.lean#L257) · [原书 5.52](../Tractatus-lines.md#552)

在一个赋值下，一族句子的联合否定为真，恰在没有一个实例为真时。

~~~text
∀(A, B : 𝒰) (F : B → Formula(A)) (w : A → 𝔹) . jointDenial(F, w) ↔ ¬(∃(b : B) . Ground(F(b), w))
~~~

**范围**　先给出全部取值，再把否定施于这全体。在这里的量化写法下，指标域也容许为空。

### 3052

例证　[`possibleInstancesAndExistence`](../../PhilosophyLean/LanguageConstruction.lean#L2678) · [原书 5.525](../Tractatus-lines.md#5525)

若 fx 给出一族非空的基本命题，那么每个实例都能真也能假。仍有给出真实例的赋值，也有使全部实例为假的赋值。

~~~text
∀(I, A : 𝒰) (f : I → A) . Nonempty(I) ⟶ (∀(i : I) . Bipolar(Formula.atom(f(i)))) ∧ (∃(w : A → 𝔹) (i : I) . Ground(Formula.atom(f(i)),w)) ∧ (∃(w : A → 𝔹) . jointDenial(λ(i : I) . Formula.atom(f(i)),w))
~~~

**范围**　把 5.525 所说的可能性落实为每个式子有真有假。存在句的真假却要看在所取的这一赋值下有没有实例为真。

## 从完全概括的描述接到名称

[5.526–5.5262](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=141>)

> ein und nur ein

5.526 说可以先作完全概括的世界描述，不预先把名称配给特定对象。要转回平常说法，在「有且只有一个 x……」后面再说「而这 x 是 a」。下面只写这后一步怎样用于进一步的述说。

### 3053

推论　[`thisObjectIsA`](../../PhilosophyLean/LanguageConstruction.lean#L2690) · [原书 5.526](../Tractatus-lines.md#5526)

若有且只有一个对象满足 F，则 F 唯一确定的正是 a，恰在 a 满足 F 时。此时说「有满足 F 的是 G」也就等于说「a 是 G」。

~~~text
∀(O : 𝒰) (F : O → Prop) . (∃(x : O) . Singles(F,x)) ⟶ (∀(a : O) . (Singles(F,a) ↔ F(a)) ∧ (F(a) ⟶ (∀(G : O → Prop) . (∃(x : O) . F(x) ∧ G(x)) ↔ G(a))))
~~~

**范围**　照 5.526 的次序，先有唯一满足描述的对象，再说明这个对象是 a。把名称用在后面的述说中，就有后一项等价。

## 同一个对象的两次出现和两个对象

[5.53–5.5321](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=142>)

> Gleichheitszeichen

5.53 用记号相同表示对象相同，用记号不同表示对象不同。在存在句里，异变项各取异物，同一对象占两处则同一变项出现两次。因此 5.532 改写罗素的存在句时要把这两种情况分开。5.5321 的第一式在 1921 年刊页 242 的铅字里直接写 fa，所见扫描上另有手改。1922 年德文第 140 页先写「若有满足者则 fa」，保留了可以没有满足者的情形。

### 3054

推论　[`splitWitnesses`](../../PhilosophyLean/LanguageConstruction.lean#L2703) · [原书 5.532](../Tractatus-lines.md#5532)

有 x 和 y 使 F(x,y) 成立，恰在有两个不同对象满足这个关系，或一个对象同自己满足这个关系时。

~~~text
∀(O : 𝒰) (F : O → O → Prop) . (∃(x, y : O) . F(x, y)) ↔ (∃(x, y : O) . x ≠ y ∧ F(x, y)) ∨ (∃(x : O) . F(x, x))
~~~

**范围**　这就是 5.532 括号中改写罗素记法所用的析取。式中写出不等，以说明两个变项取值有别。

### 3055

概念与条件　[`onlyA`](../../PhilosophyLean/LanguageConstruction.lean#L2722) · [原书 5.5321](../Tractatus-lines.md#55321)

凡满足 F 的对象都等于 a，恰在有对象满足 F 就有 a 满足 F，且没有两个不同的对象满足 F 时。

~~~text
∀(O : 𝒰) (F : O → Prop) (a : O) . (∀(x : O) . F(x) ⟶ x = a) ↔ ((∃(x : O) . F(x)) ⟶ F(a)) ∧ noTwo(F)
~~~

**范围**　按 1922 年版的点号把条件句括在一起，再与后一项作合取。没有对象满足 F 时，原式与改写式仍都成立。若径取 1921 年铅字里的 fa，这时第一项已经为假。

### 3056

概念与条件　[`uniqueByExclusion`](../../PhilosophyLean/LanguageConstruction.lean#L2738) · [原书 5.5321](../Tractatus-lines.md#55321)

有且只有一个对象满足 F，恰在至少有一个满足、又没有两个不同的对象都满足时。

~~~text
∀(O : 𝒰) (F : O → Prop) . (∃(a : O) . Singles(F, a)) ↔ (∃(x : O) . F(x)) ∧ noTwo(F)
~~~

**范围**　5.5321 第二式直接断定存在，另一项仍然排除两个互异的满足者。

## 以 x 蕴涵 x 表示「x 是命题」

[5.5351，参罗素《数学的原则》§§14、16、41，尤第 37 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=143>)

> als Hypothese

罗素说，要同时断言 k 类中所有的命题，可以对一切 x 说，若 x 蕴涵 x，则「x 属于 k」蕴涵 x。在他的解释下，若 x 不是命题，x 蕴涵 x 就为假。维特根斯坦在 5.5351 指出，他把这种情形看作连假话都没有说成。两处规定关系到能否用所加假设来限制取值。

### 3057

概念与条件　[`guardNoTest`](../../PhilosophyLean/LanguageConstruction.lean#L2755) · [原书 5.5351](../Tractatus-lines.md#55351)

自蕴涵为真恰在输入本来已有真值时。它永远不给出假值。

~~~text
∀(x : Option(𝔹)) . (partialArrow(x, x) = some(true) ↔ (∃(b : 𝔹) . x = some(b))) ∧ partialArrow(x, x) ≠ some(false)
~~~

**范围**　维特根斯坦说，填进来的若根本不是命题，前添的假设也成了无意义的话。这里用整句没有真值来表示。

### 3058

概念与条件　[`classOfPropositions`](../../PhilosophyLean/LanguageConstruction.lean#L2771) · [原书 5.5351](../Tractatus-lines.md#55351)

设 k 的成员都是命题。按罗素的读法，对一切 x，若 x 蕴涵 x 则「x 属于 k」蕴涵 x，等价于 k 的成员全真。按两项都有值才计算蕴涵的读法，加上前件各处都不改变结果。若 x 不是命题，罗素的两个从属蕴涵都假，后一读法的整个条件句则没有值。

~~~text
∀ (I : 𝒰) (v : I → Option(𝔹)) (k : I → 𝔹) . (∀ (x : I) . k(x) = true ⟶ ∃ (b : 𝔹) . v(x) = some(b)) ⟶ ((∀ (x : I) . russellImp(v(x),v(x)) = true ⟶ russellImp(some(k(x)),v(x)) = true) ↔ (∀ (x : I) . k(x) = true ⟶ v(x) = some(true))) ∧ (∀ (x : I) . partialArrow(partialArrow(v(x),v(x)),partialArrow(some(k(x)),v(x))) = partialArrow(some(k(x)),v(x))) ∧ (∀ (x : I) . v(x) = none ⟶ russellImp(v(x),v(x)) = false ∧ russellImp(some(k(x)),v(x)) = false ∧ partialArrow(partialArrow(v(x),v(x)),partialArrow(some(k(x)),v(x))) = none)
~~~

**范围**　罗素《数学的原则》§41 以此例说明 x 如何不受限制地取值。主蕴涵读作一个全称条件，两个从属的实质蕴涵按该节说明取值。5.5351 恰对非命题代入时取假这一点有异议。

## 「‘p’说 p」和对象的配属

[5.54–5.5422，1922 年德文第 142 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=144>)

> Zuordnung von Tatsachen

5.541 说「A 相信 p」乍看像句子 p 与对象 A 之间的一种关系。5.542 把相信、想、说三者写成同一形式「‘p’说 p」，要求通过对象的配属来说明事实的配属。5.5422 又说怎样分析「A 判断 p」应能表明无从判断一个无意义的东西。

### 3059

概念与条件　[`coordinatingTheConstituents`](../../PhilosophyLean/LanguageConstruction.lean#L2803) · [原书 5.542](../Tractatus-lines.md#5542)

给一份可有空项的指派。有一个对象配置与记号的配置逐处对应，恰在每个用到的记号都有所指时。这样的配置一旦有，就是唯一的。

~~~text
∀(I, S, O : 𝒰) (signs : I → S) (name : S → Option(O)) . (∃(objects : I → O) . (∀(i : I) . name(signs(i)) = some(objects(i))) ∧ (∀(other : I → O) . (∀(i : I) . name(signs(i)) = some(other(i))) ⟶ other = objects)) ↔ (∀(i : I) . ∃(o : O) . name(signs(i)) = some(o))
~~~

**范围**　用同一组位置表示两边各成分之间的配合。每一处都要有解释，才谈得上整体的配属。这里只写 5.542 所说的这一步。

### 3060

概念与条件　[`reportingMap`](../../PhilosophyLean/LanguageConstruction.lean#L2820) · [原书 5.542](../Tractatus-lines.md#5542)

给定改写和两边的赋值，改写前后每个复合式和原子式都同值，恰在每个原子都按对应关系同值时。

~~~text
∀(A, I : 𝒰) (f : I → A) (v : I → 𝔹) (w : A → 𝔹) . (∀(p : Formula(I)) . eval(w, recode(f, p)) = eval(v, p)) ↔ (∀(i : I) . w(f(i)) = v(i))
~~~

**范围**　这一步只处理 5.54 所说的真值运算。从已在基本命题处给出的配合起，沿成句方式传到整句。

## 立方体图上标 a 和 b 的角

[5.5423，1922 年德文第 142、144 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=144>)

> auf zweierlei Art als Würfel sehen kann

维特根斯坦说，知觉一个复合物，就是知觉它的成分彼此怎样相关。他用 wohl 说这或许也解释了为什么立方体图会有两种看法。先看标 a 的角，a 显在前面，反过来看也反过来。他把两次所见说成两个不同的事实。

### 3061

例证　[`cubeAmbiguity`](../../PhilosophyLean/LanguageConstruction.lean#L2836) · [原书 5.5423](../Tractatus-lines.md#55423)

把立方体各顶点的前后位置对调，每个点的深度位置都变了，每对点原来相邻与否则都保留。

~~~text
∀(p, q : 𝔹 × (𝔹 × 𝔹)) . (adjacent(reverseDepth(p), reverseDepth(q)) ↔ adjacent(p, q)) ∧ π₁(reverseDepth(p)) ≠ π₁(p)
~~~

**范围**　八个顶点用面、列、行来标。第一位区分标 a 的一面和标 b 的一面，改的是这两个面的前后。

## 基本命题的特殊形式和造符号的系统

[5.55–5.557](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=145>)

> 27-stelligen Relation

5.55 从名称的数目说到基本命题的组成。5.553–5.5542 接连追问，简单关系连着几个东西，怎样决定，能否预先说会用到二十七项关系的记号，这样问又是否有意义。5.555 强调形成符号的系统，5.557 把有哪些基本命题留给逻辑的应用来决定。

### 3062

概念与条件　[`namesOfDifferentMeaning`](../../PhilosophyLean/LanguageConstruction.lean#L2844) · [原书 5.5541](../Tractatus-lines.md#55541)

给定名称的指派。能用所指互异的名称填 n 个位置，恰在能给出 n 个互异的对象，且各有名称指称它时。

~~~text
∀(S, O : 𝒰) (name : S → O) (n : ℕ) . (∃(fill : Fin(n) → S) . ∀(i, j : Fin(n)) . name(fill(i)) = name(fill(j)) ⟶ i = j) ↔ (∃(obj : Fin(n) → O) . (∀(i, j : Fin(n)) . obj(i) = obj(j) ⟶ i = j) ∧ (∀(i : Fin(n)) . ∃(s : S) . name(s) = obj(i)))
~~~

**范围**　这一推演也适用于书中说的二十七个位置。所求的是以异名异物来填这些位置的条件，至于是否用得上这样的简单关系，5.557 交给逻辑的应用来定。

## 我的语言的界限

[5.6–5.62，参 5.631–5.641](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=146>)

> Die Grenzen meiner Sprache

5.61 说逻辑充满世界。若逻辑能排除某些可能，就像能走到世界的界限外面，回过头审视这条界限。以下先就一种词汇能分辨的情形说明语言的范围。5.62 关于「我的世界」的论述还涉及懂这门语言的我，5.632 又把主体说成世界的一条界限。

### 3063

概念与条件　[`limitsOfVocabulary`](../../PhilosophyLean/LanguageConstruction.lean#L274) · [原书 5.6](../Tractatus-lines.md#56)

两次赋值使这套词汇能表达的每个式子同真同假，恰在它们对这套词汇所及的每个基本位置都同值时。

~~~text
∀(A, S : 𝒰) (name : S → A) (u, v : A → 𝔹) . (∀(p : Formula(S)) . eval(u, recode(name, p)) = eval(v, recode(name, p))) ↔ (∀(s : S) . u(name(s)) = v(name(s)))
~~~

**范围**　预先给出基本表达式和事态位置的配合。在这些位置上已经没有差别的两种情形，用真值运算也分辨不出来。

### 3064

推论　[`hiddenCoordinate`](../../PhilosophyLean/LanguageConstruction.lean#L2860) · [原书 5.61](../Tractatus-lines.md#561)

基本位置可判等时，能改变某处的值而使这套词汇中的一切句子同值，恰在该处无一基本表达式与之相配时。

~~~text
∀(A, I : 𝒰) (inst : DecidableEq(A)) (name : I → A) (x : A) (w : A → 𝔹) . (∃(u : A → 𝔹) . u(x) ≠ w(x) ∧ (∀(p : Formula(I)) . eval(u, recode(name, p)) = eval(w, recode(name, p)))) ↔ ¬(∃(i : I) . name(i) = x)
~~~

**范围**　这里把一种词汇同已经给定的论域比较。词汇没有及到的位置仍在该论域中。5.632 所说的主体却是世界的界限。

## 真值函数的一般形式

[6–6.01，参 5.5–5.502，1922 年德文第 152 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=148>)

> allgemeine Form der Wahrheitsfunktion

6 写 \[p̄, ξ̄, N(ξ̄)\]，6.001 读成从基本命题出发相继使用 N。6.01 把开头换成给定的 η̄，表示从这些句子产生别的句子。以下先对一张有限真值表造出只用二元联合否定的式子，再让已有的式子填进各个位置。

### 3189

辅助引理　[`tableCorrect`](../../PhilosophyLean/LanguageConstruction.lean#L322) · [原书 6.001](../Tractatus-lines.md#6001)

给定一份原子表和一个起始原子，原子可判等。若初值在表外与赋值 w 一致，那么按表造出的公式在 w 上的值，就是原真值函数在 w 上的值。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : A) (f : (A → 𝔹) → 𝔹) (as : List(A)) (w, v : A → 𝔹) . (∀(a : A) . ¬(a ∈ as) ⟶ v(a) = w(a)) ⟶ eval(w, tabulate(seed, f, as, v)) = f(w)
~~~

**范围**　每个列到的原子都分出取真、取假两枝。最后仍依初值的是表外的原子。

### 3065

推论　[`everyFiniteTruthFunction`](../../PhilosophyLean/LanguageConstruction.lean#L345) · [原书 6](../Tractatus-lines.md#6)

有一个原子可用，原子可判等且有一份有限表全列出来时，每个真值函数都能用一棵二元联合否定树逐行表示。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : A) (as : List(A)) . (∀(a : A) . a ∈ as) ⟶ (∀(f : (A → 𝔹) → 𝔹) . ∃(t : NTree(A)) . ∀(w : A → 𝔹) . eval(w, readN(t)) = f(w))
~~~

**范围**　3189 造式，3044 翻译。起始原子用来造出常真或常假的式子。5.501 所容许的无穷取值另见 3047–3048。

### 3066

推论　[`transition`](../../PhilosophyLean/LanguageConstruction.lean#L3079) · [原书 6.01](../Tractatus-lines.md#601)

在二元联合否定树的每个末端接上相应的基础树再求值，等于先把各基础树的值给末端再计算外层树。

~~~text
∀(A, I : 𝒰) (base : I → NTree(A)) (t : NTree(I)) (w : A → 𝔹) . eval(w, readN(graft(base, t))) = eval(λ(i : I) . eval(w, readN(base(i))), readN(t))
~~~

**范围**　依 6.01，从已经写出的句子再造句子。这里给出的是对有限树的逐项替换。

### 3067

推论　[`finiteTransition`](../../PhilosophyLean/LanguageConstruction.lean#L3087) · [原书 6.01](../Tractatus-lines.md#601)

若外层各位置可判等，有起始项也有穷尽各位置的有限表，那么给定基础树和任一外层真值函数，都能造一棵式样树，接上各基础树后就表示这个函数。

~~~text
∀(A, I : 𝒰) (inst : DecidableEq(I)) (base : I → NTree(A)) (seed : I) (is : List(I)) . (∀(i : I) . i ∈ is) ⟶ (∀(f : (I → 𝔹) → 𝔹) . ∃(pattern : NTree(I)) . ∀(w : A → 𝔹) . eval(w, readN(graft(base, pattern))) = f(λ(i : I) . eval(w, readN(base(i)))))
~~~

**范围**　依 3065 表示外层函数，再用 3066。基础树之间可以有共同的输入。

## 相继施行运算和指数记法

[6.02–6.021，参 5.1311、5.254](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>)

> Zeichenregeln

6.02 从 x、Ω′x、Ω′Ω′x 排起。用指数写时，起点是零次，每施行一次就在指数上添一。先把 5.1311 里用两个相同输入写否定的办法作例子。指数记运算施行了几次，展开的式子中每个记号的出现又可以另外数。

### 3068

例证　[`expandedCount`](../../PhilosophyLean/LanguageConstruction.lean#L3103) · [原书 6.02](../Tractatus-lines.md#602)

把上一棵树同时放入联合否定的两个位置，施行 n 次后，N 出现的次数加一等于原来的次数加一再乘二的 n 次方。

~~~text
∀(A : 𝒰) (t : NTree(A)) (n : ℕ) . occurrences(iterate(repeatInput, n, t)) + 1 = (occurrences(t) + 1) · 2 ^ n
~~~

**范围**　按展开的式子计数。每一步两份旧式各有原来的次数，最外层又添一个 N。

### 3069

例证　[`returnTable`](../../PhilosophyLean/LanguageConstruction.lean#L3114) · [原书 6.02](../Tractatus-lines.md#602)

任取一步，在那以后再做两次，真值表回到原来那一步的值，展开式中 N 出现的次数却严格增加。

~~~text
∀(A : 𝒰) (t : NTree(A)) (n : ℕ) (w : A → 𝔹) . eval(w, readN(iterate(repeatInput, n + 2, t))) = eval(w, readN(iterate(repeatInput, n, t))) ∧ occurrences(iterate(repeatInput, n, t)) < occurrences(iterate(repeatInput, n + 2, t))
~~~

**范围**　两处放同一个输入，这一步就是否定。5.254 说到的两次否定相消，表现在整张真值表的相同上。

### 3070

推论　[`iterationsAdd`](../../PhilosophyLean/LanguageConstruction.lean#L360) · [原书 6.02](../Tractatus-lines.md#602)

施行 m 加 n 次等于先施行 m 次，再把同一运算施于所得结果 n 次。

~~~text
∀(A : 𝒰) (op : A → A) (m, n : ℕ) (a : A) . iterate(op, m + n, a) = iterate(op, n, iterate(op, m, a))
~~~

**范围**　从零次和多做一次这两条规定，对后一段的次数归纳，得到指数相加的规则。

### 3074

推论　[`repeatedTail`](../../PhilosophyLean/LanguageConstruction.lean#L3192) · [原书 6.02](../Tractatus-lines.md#602)

若第 r 加 d 项与第 r 项相等，分别从这两项再做 k 步，所得仍相等。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) (r, d : ℕ) . iterate(op, r + d, x) = iterate(op, r, x) ⟶ (∀(k : ℕ) . iterate(op, (r + d) + k, x) = iterate(op, r + k, x))
~~~

**范围**　两段各用一次 3070。施行的是同一运算，接续的起点已经相同。

## 数作为运算的指数

[6.02–6.03](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>)

> Exponent einer Operation

6.021 说数是运算的指数。6.022 由各个数走到变数，又把数相等的概念说成一切特殊数等式的一般形式。把指数写到一个系列里，先说明哪些系列按项相等来比较正好给出指数相等，再依 6.02 的两条规定写出一般项。

### 3071

概念与条件　[`recoverCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L3136) · [原书 6.021](../Tractatus-lines.md#6021)

若以系列中的项表示指数，两项相等一定有相等的指数，恰在首项在这列中没有前项，且系列中两项的后继相等就有这两项相等时。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) . Recover(op, x) ↔ (∀(n : ℕ) . op(iterate(op, n, x)) ≠ x) ∧ (∀(m, n : ℕ) . op(iterate(op, m, x)) = op(iterate(op, n, x)) ⟶ iterate(op, m, x) = iterate(op, n, x))
~~~

**范围**　这是把指数的等式写成系列项的等式所需的条件。两条都只涉及从给定起点生成的项。

### 3072

例证　[`recoverSyntax`](../../PhilosophyLean/LanguageConstruction.lean#L3160) · [原书 6.021](../Tractatus-lines.md#6021)

从任一棵二元联合否定树出发，每次把它同时放在两个输入位置。所得树形完全相同，便有指数相同。

~~~text
∀(A : 𝒰) (t : NTree(A)) . Recover(repeatInput, t)
~~~

**范围**　展开式每一步都添了记号，且从任一侧可认出上一步的式子。3071 的两个条件都满足。

### 3073

概念与条件　[`powerByTheSignRules`](../../PhilosophyLean/LanguageConstruction.lean#L3178) · [原书 6.02](../Tractatus-lines.md#602)

一列式子逐项等于从 x 起依指数施行同一运算所得的结果，恰在第零项为 x，后一项总由前一项再施行一次运算得到时。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) (series : ℕ → A) . (∀(n : ℕ) . series(n) = iterate(op,n,x)) ↔ series(0) = x ∧ (∀(n : ℕ) . series(n+1) = op(series(n)))
~~~

**范围**　这两项正是 6.02 开头的两条记号规则。对指数归纳，就从它们得到括号式中所写的任一项。

### 3075

概念与条件　[`exponentTest`](../../PhilosophyLean/LanguageConstruction.lean#L3199) · [原书 6.022](../Tractatus-lines.md#6022)

在每个自然数上的一元运算和每个起点，两个指数都给相同的结果，恰在两数相等时。

~~~text
∀(m, n : ℕ) . (∀(op : ℕ → ℕ) (x : ℕ) . iterate(op, m, x) = iterate(op, n, x)) ↔ m = n
~~~

**范围**　把 6.022 的一般等式解释为可代入各种运算的等式。特别取 6.03 的零和后继，就能由等式取回两数相等。

## 以指数遍取形式系列的各项

[6.022–6.031，参 4.1273、5.2522](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>)

> Die Theorie der Klassen

6.03 写 \[0, ξ, ξ + 1\]，6.031 接着说数学所需的一般性并非偶然的一般性，类论在数学中完全多余。以下取只含首项、变项、后继、等式、否定、合取和全称的语言，证明在这里可以用指数遍取系列的项，省去用封闭的类来界定系列。

### 3076

推论　[`termPosition`](../../PhilosophyLean/LanguageConstruction.lean#L6765) · [原书 6.022](../Tractatus-lines.md#6022)

若每个变项在系列里都取与给定指数相应的那一项，那么直接计算任一项，等于先算它的指数，再照这个指数施行运算。

~~~text
∀(A : 𝒰) (op : A → A) (a : A) (σ : ℕ → ℕ) (τ : ℕ → A) . (∀(i : ℕ) . τ(i) = iterate(op, σ(i), a)) ⟶ (∀(t : IndexTerm) . locate(op, a, τ, t) = iterate(op, locate(succ, 0, σ, t), a))
~~~

**范围**　按首项、变项、后继三种写法归纳。首项和后继用 6.02 的两条规定，变项用两份指派的对应。

### 3077

推论　[`eliminateClasses`](../../PhilosophyLean/LanguageConstruction.lean#L6776) · [原书 6.031](../Tractatus-lines.md#6031)

在两份对应的指派下，先用一切包含首项、又对后继封闭的类来限定取值范围，与直接遍取自然数指数，对每个句子的解释相同。

~~~text
∀(A : 𝒰) (op : A → A) (a : A) (σ : ℕ → ℕ) (τ : ℕ → A) . (∀(i : ℕ) . τ(i) = iterate(op, σ(i), a)) ⟶ (∀(p : SeriesQuestion) . withinClasses(op, a, τ, p) ↔ byPowers(op, a, σ, p))
~~~

**范围**　两边的等式都比较依指数得到的项。这里用元语言中的自然数，对所列句法证明了怎样省去封闭类的条件。

### 3078

概念与条件　[`arithmeticExactly`](../../PhilosophyLean/LanguageConstruction.lean#L6806) · [原书 6.03](../Tractatus-lines.md#603)

对所有指数指派和句式，按指数所得的项相比较与直接比较自然数，结果全相同，恰在相等的迭代项必有相同指数时。

~~~text
∀(A : 𝒰) (op : A → A) (a : A) . (∀(σ : ℕ → ℕ) (p : SeriesQuestion) . byPowers(op, a, σ, p) ↔ arithmetic(σ, p)) ↔ Recover(op, a)
~~~

**范围**　3077 已经说明怎样遍取。这里再改变等式的解释，须用 3071 说明的那项条件。

### 3079

推论　[`zeroAndSuccessor`](../../PhilosophyLean/LanguageConstruction.lean#L6821) · [原书 6.03](../Tractatus-lines.md#603)

在零起逐次添一的系列上，用封闭类、用指数遍取两种办法解释句式，都与直接按自然数计算同真同假。

~~~text
∀(σ : ℕ → ℕ) (p : SeriesQuestion) . (withinClasses(Nat.succ,0,σ,p) ↔ arithmetic(σ,p)) ∧ (byPowers(Nat.succ,0,σ,p) ↔ arithmetic(σ,p))
~~~

**范围**　由 6.02 的记号规则，第 n 项就是 n。把它用于 3077、3078，就得到 6.03 那个系列的两项等价。

### 3080

例证　[`exponentsInWrittenSeries`](../../PhilosophyLean/LanguageConstruction.lean#L6834) · [原书 6.021](../Tractatus-lines.md#6021)

从任一联合否定树出发，在两个位置重写上一项。用封闭类限定这列展开式所得的句子解释，与直接在指数上作算术解释等价。

~~~text
∀(A : 𝒰) (t : NTree(A)) (σ : ℕ → ℕ) (p : SeriesQuestion) . withinClasses(repeatInput,t,λ(i : ℕ) . iterate(repeatInput,σ(i),t),p) ↔ arithmetic(σ,p)
~~~

**范围**　3072 已说明展开式相同即指数相同。把它接到 3077、3078，遍取的范围和等式的读法便都对得上。

## 从符号认出重言式

[6.113–6.1203，1921 年第 250–251 页、1922 年第 158–160 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=150>)

> am Symbol allein

6.113 说单凭符号就能认出逻辑命题的真。6.1203 描画一种不含通性记号时的办法。括弧连起自变量的各种真值组合，短线把它们配给整句的真与假。先给出沿着式子把这些组合一一写出的算法，再照两种印本核图。

### 3085

推论　[`usesLetters`](../../PhilosophyLean/LanguageConstruction.lean#L3279) · [原书 6.113](../Tractatus-lines.md#6113)

两个赋值在一个式子用到的所有字母上一致，这个式子的真值就相同。

~~~text
∀(A : 𝒰) (p : Formula(A)) (u, v : A → 𝔹) . (∀(i : A) . i ∈ letters(p) ⟶ u(i) = v(i)) ⟶ eval(u, p) = eval(v, p)
~~~

**范围**　依构成式子的步骤来读。否定取一项的值，析取、联合否定各取两项的值。

### 3086

推论　[`testExactly`](../../PhilosophyLean/LanguageConstruction.lean#L3294) · [原书 6.113](../Tractatus-lines.md#6113)

字母可判等时，对有限式所用的字母列出各行，逐行算出全真，恰在这个式子有效时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . test(p) = true ↔ Valid(p)
~~~

**范围**　任一赋值在这些字母上都与所列的某一行相同，所以可用 3085。同一字母几次出现，在一行中取同一个值。

### 3089

校读　[`bracketsAndStrokes`](../../PhilosophyLean/LanguageConstruction.lean#L3351) · [原书 6.1203](../Tractatus-lines.md#61203)

依 WW、FW、WF、FF 的行序，蕴涵得 WWFW，它的否定得 FFWF，合取得 WFFF。依末图把左边的非 q 和右边的 p 合取再否定，得 WWFW。以 p 代 q 后得 WWWW。

~~~text
[p : Formula(𝔹) ≔ Formula.atom(false)] [q : Formula(𝔹) ≔ Formula.atom(true)] [c : Formula(𝔹) → List(𝔹) ≔ col] c(arrow(p,q)) = true ∷ true ∷ false ∷ true ∷ [] ∧ c(Formula.neg(arrow(p,q))) = false ∷ false ∷ true ∷ false ∷ [] ∧ c(both(p,q)) = true ∷ false ∷ false ∷ false ∷ [] ∧ c(Formula.neg(both(Formula.neg(q),p))) = true ∷ true ∷ false ∷ true ∷ [] ∧ c(Formula.neg(both(Formula.neg(p),p))) = true ∷ true ∷ true ∷ true ∷ []
~~~

**范围**　1921 年第一幅接线图的 W 接 p 真、q 假，1922 年同一处接 F。两本末图的接法相同。代换后虽仍列四行，实际只剩 p 真与 p 假两种可能，外端都接 W。

## 由重言式看出组成部分的逻辑性质

[6.12–6.1202，参 6.121–6.1221](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=150>)

> eine Tautologie ergeben

把 p 和它的否定连成不矛盾式，显出两句彼此矛盾。把 p ⊃ q、p 和 q 连成一个重言式，显出后一句从前两句推出。6.1202 补充说，同一用意也可以用矛盾式来达成。

### 3087

例证　[`threeExamples`](../../PhilosophyLean/LanguageConstruction.lean#L3329) · [原书 6.1201](../Tractatus-lines.md#61201)

「¬(p ∧ ¬p)」与「若 p 蕴涵 q 且 p，那么 q」都有效。又在任一赋值下，若各实例的否定受到联合否定，便有指定的实例成立。

~~~text
∀(A, I : 𝒰) (p, q : Formula(A)) (f : I → Formula(A)) (a : I) . Valid(neg(both(p, neg(p)))) ∧ Valid(arrow(both(arrow(p, q), p), q)) ∧ (∀(w : A → 𝔹) . jointDenial(λ(i : I) . neg(f(i)), w) ⟶ Ground(f(a), w))
~~~

**范围**　依次对应 6.1201 三例。全称例借 5.52 的记法表达。实例可以有无限多。

### 3088

推论　[`counterRows`](../../PhilosophyLean/LanguageConstruction.lean#L3315) · [原书 6.1202](../Tractatus-lines.md#61202)

由 p 推出 q，恰在 p 和非 q 的合取不可能为真时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(p ∷ [], q) ↔ Impossible(both(p, neg(q)))
~~~

**范围**　凡是前提成立而结论不成立的情形，都恰好使这个合取为真。

### 3084

推论　[`consequenceAsTautology`](../../PhilosophyLean/LanguageConstruction.lean#L376) · [原书 6.1221](../Tractatus-lines.md#61221)

由 q 推出 p，恰在「非 q 或 p」有效时。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . Consequence(q ∷ [], p) ↔ Valid(disj(neg(q), p))
~~~

**范围**　这里的前件写作 q。只有 q 为真的那些行，才须靠 p 为真使析取成立。

## 经验与逻辑命题的真

[6.1222，参 5.15–5.152](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=152>)

> bestätigt werden können

6.1222 把证实和反驳并提。逻辑命题没有能被一次经验排除的真假悬案。借 5.152 末尾所说概率的极限情形，可以写出经验条件改变前后这个数值怎样保持。

### 3090

推论　[`certaintyBeforeAndAfter`](../../PhilosophyLean/LanguageConstruction.lean#L3305) · [原书 6.1222](../Tractatus-lines.md#61222)

若 t 是重言式，在任意一张表上，t 与 r 同真的行数等于 r 为真的行数。再加上条件 e，t 与 r ∧ e 同真的行数也等于 r ∧ e 为真的行数。

~~~text
∀(A : 𝒰) (t, r, e : Formula(A)) . Valid(t) ⟶ (∀(ws : List(A → 𝔹)) . countTrue(both(r,t),ws) = countTrue(r,ws) ∧ countTrue(both(both(r,e),t),ws) = countTrue(both(r,e),ws))
~~~

**范围**　无论加入条件 e 之前或之后，所有留下的行原来就都使 t 为真。若用完整的有限表且两个分母都非零，5.15 的两个比值就都等于一。

## 对一切对象成立

[6.1231–6.1233](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=153>)

> alle Menschen sind sterblich

6.1231 说一个没有全称化的句子也可以是重言式。6.1232 用「人都有一死」说明偶然的普遍性。即便对每个人都说对了，也还有「有一人不死」这种想来可通的情形。

### 3091

例证　[`forAllAtOneWorld`](../../PhilosophyLean/LanguageConstruction.lean#L3364) · [原书 6.1232](../Tractatus-lines.md#61232)

域中至少有一项时，所有项都有所说的性质，这可以成立也可以不成立。若对每项说它有这个性质或没有，则无论怎样赋值都成立。

~~~text
∀(I : 𝒰) (a : I) . [every : (I → 𝔹) → Prop ≔ λ(w : I → 𝔹) . jointDenial(λ(i : I) . neg(atom(i)), w)] (∃(v : I → 𝔹) . every(v)) ∧ (∃(w : I → 𝔹) . ¬every(w)) ∧ (∀(w : I → 𝔹) . jointDenial(λ(i : I) . neg(disj(atom(i), neg(atom(i)))), w))
~~~

**范围**　以例中的人作域，每人的「有一死」分别取值。两句全称都依 5.52 用联合否定写。

## 记号的逻辑句法与重言式

[6.124，参 3.342、4.1211、5.134](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=153>)

> Gerüst der Welt

6.124 说逻辑命题表出世界的骨架，名称有所指、基本命题有意义是这里同世界的联系。知道一种记号语言的逻辑句法，逻辑命题也就随之给出。先以字母重复出现所定的关系为例。再回到前一层，说明对句中各个成分已有解释这一点用在何处。

### 3092

辅助引理　[`liftWorld`](../../PhilosophyLean/LanguageConstruction.lean#L6539) · [原书 6.124](../Tractatus-lines.md#6124)

设 ρ 合并的每对位置 π 也合并。任取 π 所配到的语言的一个赋值，总有 ρ 所配到的语言的一个赋值，使每个式子经两种改写后取值相同。

~~~text
∀(I, A, B : 𝒰) (π : I → A) (ρ : I → B) . (∀(i, j : I) . ρ(i) = ρ(j) ⟶ π(i) = π(j)) ⟶ (∀(w : A → 𝔹) . ∃(v : B → 𝔹) . ∀(p : Formula(I)) . eval(v, recode(ρ, p)) = eval(w, recode(π, p)))
~~~

**范围**　把 π 所给的值交给 ρ 对应的字母。所设条件保证同一个字母不会收到两个值。给其余字母补上值，再用 2935。

### 3093

概念与条件　[`sameLogicalPatterns`](../../PhilosophyLean/LanguageConstruction.lean#L6557) · [原书 6.124](../Tractatus-lines.md#6124)

两边的目标字母都可判等时，两种配法使同一批式样有效，恰在两种配法合并的位置对完全相同时。

~~~text
∀(I, A, B : 𝒰) (inst : DecidableEq(A)) (inst′ : DecidableEq(B)) (π : I → A) (ρ : I → B) . (∀(p : Formula(I)) . Valid(recode(π, p)) ↔ Valid(recode(ρ, p))) ↔ (∀(i, j : I) . π(i) = π(j) ↔ ρ(i) = ρ(j))
~~~

**范围**　把两处字母连成蕴涵式，便可从重言式中辨出哪两处是同一字母。反过来，重复关系既定，依 3092 就可在两边重现所有赋值。

### 3094

推论　[`independentProjection`](../../PhilosophyLean/LanguageConstruction.lean#L6574) · [原书 6.124](../Tractatus-lines.md#6124)

原字母和目标字母各可判等时，所有式样改写后的有效性都与原式列出的表是否全真相符，恰在配法不合并任何不同字母时。

~~~text
∀(I, A : 𝒰) (inst : DecidableEq(I)) (inst′ : DecidableEq(A)) (π : I → A) . (∀(p : Formula(I)) . Valid(recode(π, p)) ↔ test(p) = true) ↔ (∀(i, j : I) . π(i) = π(j) ⟶ i = j)
~~~

**范围**　原表让不同字母分别独立取值。把 3093 的一种配法取作原样不动，就得到这一步。

### 3095

推论　[`interpretedTautology`](../../PhilosophyLean/LanguageConstruction.lean#L6586) · [原书 6.124](../Tractatus-lines.md#6124)

给字母部分指派基本命题。一个有效式样能解释成一个有效句子，恰在式中出现的字母都已有指派时。

~~~text
∀(I, A : 𝒰) (assign : I → Option(A)) (p : Formula(I)) . Valid(p) ⟶ ((∃(q : Formula(A)) . interpret(assign,p) = some(q) ∧ Valid(q)) ↔ (∀(i : I) . i ∈ letters(p) ⟶ assign(i) ≠ none))
~~~

**范围**　这里按整个基本命题给字母作解释。有解释时，逐项照指派取值就保留原式的有效性，即使几个字母配到同一个基本命题也一样。

## 按记号规则证明一个逻辑命题

[6.125–6.1262，参 6.1203](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=153>)

> berechnen

6.126 把证明写成从已有逻辑命题出发相继施行运算，每次仍产生重言式。那些起点自己就须显出是重言式。6.1262 说证明是辨认复杂重言式时的机械辅助。以下写出逐步演算和逐项分枝两种做法。

### 3096

推论　[`proofPreserves`](../../PhilosophyLean/LanguageConstruction.lean#L3383) · [原书 6.126](../Tractatus-lines.md#6126)

若起点全都有效，且每一步从一个式子走到它的一个逻辑后果，那么由此导出的式子全都有效。

~~~text
∀(A : 𝒰) (base : Formula(A) → Prop) (step : Formula(A) → Formula(A) → Prop) . (∀(p : Formula(A)) . base(p) ⟶ Valid(p)) ⟶ (∀(p, q : Formula(A)) . step(p, q) ⟶ Consequence(p ∷ [], q)) ⟶ (∀(q : Formula(A)) . Derived(base, step, q) ⟶ Valid(q))
~~~

**范围**　每一步只取一个输入。6.126 括号中「从重言式只能推出重言式」给出归纳所需的一步。

### 3097

辅助引理　[`branchMeaning`](../../PhilosophyLean/LanguageConstruction.lean#L6851) · [原书 6.126](../Tractatus-lines.md#6126)

字母可判等时，给定初值，沿一张字母表分枝计算都得真，恰在所有与初值在表外一致的赋值都使式子为真时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) (xs : List(A)) (v : A → 𝔹) . CheckTree(p, xs, v) ↔ (∀(u : A → 𝔹) . (∀(i : A) . ¬(i ∈ xs) ⟶ u(i) = v(i)) ⟶ Ground(p, u))
~~~

**范围**　一次分枝同时考察下一个字母的两种取值。归纳时须保留还要改变的是哪些位置。

### 3098

推论　[`checkFromSign`](../../PhilosophyLean/LanguageConstruction.lean#L6888) · [原书 6.126](../Tractatus-lines.md#6126)

字母可判等时，就式子出现的全部字母分枝算得全真，恰在式子有效时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . checks(p) ↔ Valid(p)
~~~

**范围**　只有式中未出现的字母仍固定取初值。由 3085，整式的真值与这些位置无关。

### 3099

推论　[`processAndResult`](../../PhilosophyLean/LanguageConstruction.lean#L6900) · [原书 6.1261](../Tractatus-lines.md#61261)

字母可判等时，逐枝算得全真与列出各行算得全真等价。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p : Formula(A)) . checks(p) ↔ test(p) = true
~~~

**范围**　两个办法都由有效性刻画，由 3098 和 3086 即得。这里以有限算例说明 6.1261 所说的过程和结果。

## 有意义的句子的证明和逻辑中的证明

[6.1263–6.127，参 6.1221](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=154>)

> sein eigener Beweis

6.1263 说从别的句子在逻辑上证明一个有意义的句子，与在逻辑中证明逻辑命题，两件事须加区别。6.1265 说总能把逻辑看成每句都是它自身的证明。以下依 6.1221 写下肯定前件，另准许取用前提、逐枝计算和合取的合拆。字母都可判等。

### 3100

推论　[`proofSound`](../../PhilosophyLean/LanguageConstruction.lean#L6914) · [原书 6.1263](../Tractatus-lines.md#61263)

在字母可判等的语言中，按所列规则从一张前提表证明的结论，都是这张前提表的逻辑后果。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (Γ : List(Formula(A))) (p : Formula(A)) . Proof(Γ, p) ⟶ Consequence(Γ, p)
~~~

**范围**　依次检查六条规则。逐枝计算这一条总给出重言式。肯定前件须已有蕴涵式和它的前件两份证明。

### 3105

推论　[`consequenceProof`](../../PhilosophyLean/LanguageConstruction.lean#L6950) · [原书 6.1263](../Tractatus-lines.md#61263)

字母可判等时，按所列规则可从有限的前提表证明，恰在结论是这些前提的逻辑后果时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (Γ : List(Formula(A))) (p : Formula(A)) . Proof(Γ, p) ↔ Consequence(Γ, p)
~~~

**范围**　合取各前提。若结论是它们的逻辑后果，就可逐枝计算出由这个合取到结论的蕴涵式是重言式。再用肯定前件。

### 3101

概念与条件　[`proofInLogic`](../../PhilosophyLean/LanguageConstruction.lean#L6969) · [原书 6.1265](../Tractatus-lines.md#61265)

字母可判等时，一个式子无前提可证恰在它自身的分枝计算全真时。由 p 蕴涵 q 和 p 可以证明 q。若 q 可真可假，它便没有无前提的证明。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (p, q : Formula(A)) . (Proof([],q) ↔ checks(q)) ∧ Proof(arrow(p,q) ∷ p ∷ [],q) ∧ (Bipolar(q) ⟶ ¬Proof([],q))
~~~

**范围**　用 6.1221 的例子说明由前提证明有意义的句子和从形式认出重言式的区别。证明规则如上。

## 把基本律合取成一句

[6.127–6.1271，1922 年德文第 166–168 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=155>)

> das logische Produkt

6.1271 以弗雷格的基本律为例。把它们取逻辑积，就能从一条基本律推出原来从多条推出的句子。这里先合并真值条件，再逐项合并证明。空表用给定的一句造排中式，作合取的起点。

### 3102

辅助引理　[`productGround`](../../PhilosophyLean/LanguageConstruction.lean#L3398) · [原书 6.1271](../Tractatus-lines.md#61271)

依给定的起始句造出列表的合取。它在某个赋值下为真，恰在列表中的句子在该赋值下全真时。

~~~text
∀(A : 𝒰) (p : Formula(A)) (ps : List(Formula(A))) (w : A → 𝔹) . Ground(product(p, ps), w) ↔ CommonGround(ps, w)
~~~

**范围**　到表尾添上起始句与它的否定的析取。这一步对赋值没有限制。

### 3103

推论　[`onePremise`](../../PhilosophyLean/LanguageConstruction.lean#L3407) · [原书 6.1271](../Tractatus-lines.md#61271)

有限表和由它以任一起始句作成的合取有完全相同的逻辑后果。

~~~text
∀(A : 𝒰) (seed : Formula(A)) (ps : List(Formula(A))) (q : Formula(A)) . Consequence(ps, q) ↔ Consequence(product(seed, ps) ∷ [], q)
~~~

**范围**　由 3102，两边共同的真值根据相同。

### 3104

推论　[`packProof`](../../PhilosophyLean/LanguageConstruction.lean#L6933) · [原书 6.1271](../Tractatus-lines.md#61271)

字母可判等时，由给定前提可证一张表的合取，恰在由相同前提可证表内每项时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : Formula(A)) (ps, Γ : List(Formula(A))) . Proof(Γ, product(seed, ps)) ↔ (∀(p : Formula(A)) . p ∈ ps ⟶ Proof(Γ, p))
~~~

**范围**　沿着表用合取和拆取的规则。空表所需的证明由分枝计算给出。

### 3106

推论　[`oneStartingFormula`](../../PhilosophyLean/LanguageConstruction.lean#L6962) · [原书 6.1271](../Tractatus-lines.md#61271)

字母可判等时，一个式子可由有限表证明，恰在它可由该表的合取单独证明时。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (seed : Formula(A)) (Γ : List(Formula(A))) (p : Formula(A)) . Proof(Γ, p) ↔ Proof(product(seed, Γ) ∷ [], p)
~~~

**范围**　在这里的演算中，对应 6.1271 所说基本律的条数可以改变。合成后是否仍一望而知，原文另在括号中说到。

## 等式在应用中所作的替换

[6.2–6.232，参 6.24–6.241](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=155>)

> ersetzbar

6.211 说生活里用数学命题从非数学的命题推到另一些非数学的命题。6.23 说明等号两边的表达式可以相互替换，又说能否替换要从表达式本身看出。以下用 6.241 的接写和重复，说明怎样从写法算出指数，再由指数说明应用中的替换。

### 3108

推论　[`normalize`](../../PhilosophyLean/LanguageConstruction.lean#L3436) · [原书 6.23](../Tractatus-lines.md#623)

给定一个运算和起点，依式子执行所得的结果，等于按式子算出的指数从该起点施行这个运算所得的结果。

~~~text
∀(A : 𝒰) (s : Script) (op : A → A) (x : A) . run(op, s, x) = iterate(op, amount(s), x)
~~~

**范围**　式子可以为空，也可以是一次运算、两式接写或整段重复。后两种分别用指数的加法和乘法。

### 3109

推论　[`sameAmount`](../../PhilosophyLean/LanguageConstruction.lean#L3462) · [原书 6.23](../Tractatus-lines.md#623)

两式的指数相等，分别填入由接写和重复构成的任一个空位，两个整式的指数仍相等。

~~~text
∀(s, t : Script) . amount(s) = amount(t) ⟶ (∀(c : Frame) . amount(fill(c, s)) = amount(fill(c, t)))
~~~

**范围**　空位可以嵌在许多层里。这里只按记号计算指数。

### 3110

概念与条件　[`interchangeable`](../../PhilosophyLean/LanguageConstruction.lean#L3470) · [原书 6.23](../Tractatus-lines.md#623)

两式在任一所述上下文、任何自然数上的一元运算和任何起点都给出相同结果，恰在它们的指数相等时。

~~~text
∀(s, t : Script) . (∀(c : Frame) (op : ℕ → ℕ) (x : ℕ) . run(op, fill(c, s), x) = run(op, fill(c, t), x)) ↔ amount(s) = amount(t)
~~~

**范围**　从普遍的可换性回到指数相等，用到无别的记号包围的空位和自然数的后继运算。

### 3111

推论　[`appliedEquality`](../../PhilosophyLean/LanguageConstruction.lean#L3484) · [原书 6.211](../Tractatus-lines.md#6211)

若指数相等，任取一个域、一处空位、一个运算和一个输入，两式填入后所得的结果满足同样的性质。

~~~text
∀(A : 𝒰) (s, t : Script) . amount(s) = amount(t) ⟶ (∀(c : Frame) (op : A → A) (x : A) (fact : A → Prop) . fact(run(op, fill(c, s), x)) ↔ fact(run(op, fill(c, t), x)))
~~~

**范围**　应用中的两句都陈述所得的结果具有什么性质。等式供给从这一句到另一句所用的替换。

## 按表达式本身计算

[6.232–6.24，参 6.02、6.231、6.241](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=156>)

> Die Rechnung ist kein Experiment

6.232 说从两个表达式本身就能看出它们同指。6.2322 把知道所指和知道两者同异连在一起。以下从 6.24 的替换法来看这个主张。用运算的记法写出一套有限的等式规则，逐项展开任一式子，说明如何由记号认出这类等式。

### 3112

推论　[`calculationPreservesExponent`](../../PhilosophyLean/LanguageConstruction.lean#L6999) · [原书 6.24](../Tractatus-lines.md#624)

依所列替换规则能得到的每个等式，两边算出的指数相同。

~~~text
∀(s, t : Script) . Calculation(s,t) ⟶ amount(s) = amount(t)
~~~

**范围**　规定空段可以省去，接写可重新分组，重复可依零次和再做一次展开。另许等式的自反、对称、传递和在某一处替换。对推演步骤归纳即可。

### 3113

辅助引理　[`adjoiningStrokes`](../../PhilosophyLean/LanguageConstruction.lean#L7013) · [原书 6.24](../Tractatus-lines.md#624)

把展开写成的 m 次和 n 次相接，依这些等式可化为展开写成的 m 加 n 次。

~~~text
∀(m, n : ℕ) . Calculation(chain(written(m),written(n)),written(m+n))
~~~

**范围**　把后一段的最后一次移到括号外，在它前面作代换。右边是零次时直接去掉空段。

### 3114

辅助引理　[`powersOfStrokes`](../../PhilosophyLean/LanguageConstruction.lean#L7023) · [原书 6.24](../Tractatus-lines.md#624)

把展开写成的 n 次再重复 k 次，依这些等式可化为展开写成的 n 乘 k 次。

~~~text
∀(n, k : ℕ) . Calculation(power(written(n),k),written(n · k))
~~~

**范围**　按多重复一次的规定得到两段接写。对前一段代入已经取得的等式，再用 3113。

### 3115

推论　[`expandBySubstitution`](../../PhilosophyLean/LanguageConstruction.lean#L7034) · [原书 6.24](../Tractatus-lines.md#624)

对这套记法里的任一式子，都有一串等式把它化成照指数逐次接写的展开式。

~~~text
∀(s : Script) . Calculation(s,written(amount(s)))
~~~

**范围**　接写时轮流在两个位置上代入各自的展开式，重复时在幂的底下代入。末步各用 3113、3114。

### 3116

概念与条件　[`equationsAndFacts`](../../PhilosophyLean/LanguageConstruction.lean#L7049) · [原书 6.2321](../Tractatus-lines.md#62321)

在这套演算中可得两式的等式，恰在指数相等时。也没有一个可真可假的句子能在各个赋值下恰好以这两个既定指数相等为真值条件。

~~~text
∀(A : 𝒰) (s, t : Script) . (Calculation(s,t) ↔ amount(s) = amount(t)) ∧ ¬(∃(p : Formula(A)) . Bipolar(p) ∧ (∀(w : A → 𝔹) . Ground(p,w) ↔ amount(s) = amount(t)))
~~~

**范围**　由指数相等得到等式时，把两边化成相同的展开式。给定写法，指数的同异在比较事实之前就已定。这里依这套数的记法解释 6.2322。

### 3118

例证　[`groupingFour`](../../PhilosophyLean/LanguageConstruction.lean#L7070) · [原书 6.231](../Tractatus-lines.md#6231)

依这些等式，四个一从左到右相接等于两个一加两个一。放到任一所述空位也可代换。

~~~text
[one : Script ≔ Script.stroke] [two : Script ≔ Script.chain(one,one)] [four : Script ≔ Script.chain(Script.chain(two,one),one)] Calculation(four,Script.chain(two,two)) ∧ (∀(c : Frame) . Calculation(fill(c,four),fill(c,Script.chain(two,two))))
~~~

**范围**　6.231 的第二个例子是把 1 + 1 + 1 + 1 看成 (1 + 1) + (1 + 1)。这里用一次重新分组，再代入上下文。

## 展开二乘二

[6.2341–6.241，1922 年德文第 170–172 页，参 6.231](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=156>)

> Substitutionsmethode

6.241 先规定 (Ω^ν)^μ 应用到 x，等于 Ω^(ν×μ) 应用到 x。代入二和二，把二次的二次陆续改写为两段各有两次，再展开成接连四次。末条回看 6.231 并列的另一个例子，肯定可看作双重否定。

### 3117

推论　[`compareTheScripts`](../../PhilosophyLean/LanguageConstruction.lean#L7063) · [原书 6.2331](../Tractatus-lines.md#62331)

算出两式的指数相等，恰在两式用于所述每种上下文、每个自然数上的一元运算和每个起点都给出相同结果时。

~~~text
∀(s, t : Script) . decide(amount(s) = amount(t)) = true ↔ (∀(c : Frame) (op : ℕ → ℕ) (x : ℕ) . run(op, fill(c, s), x) = run(op, fill(c, t), x))
~~~

**范围**　只在式子上计算。计算所判定的正是 3110 所说的可替换性。

### 3107

推论　[`iterationsMultiply`](../../PhilosophyLean/LanguageConstruction.lean#L368) · [原书 6.241](../Tractatus-lines.md#6241)

把做 m 次当作一次，从给定的起点做 n 次，等于从这个起点施行原来的运算 m 乘 n 次。

~~~text
∀(A : 𝒰) (op : A → A) (m, n : ℕ) (a : A) . iterate(op, m · n, a) = iterate(iterate(op, m), n, a)
~~~

**范围**　6.241 开头把它写作定义。在已经规定好的运算重复法中，由指数相加对外层指数归纳可得。

### 3119

例证　[`twoByTwo`](../../PhilosophyLean/LanguageConstruction.lean#L3492) · [原书 6.241](../Tractatus-lines.md#6241)

任一起点上做二乘二次，等于把二次重复二次，等于两段各两次相接，等于依次四次相接，等于施行四次幂。

~~~text
∀(A : 𝒰) (op : A → A) (x : A) . [one : Script ≔ stroke] [two : Script ≔ chain(one, one)] [four : Script ≔ chain(chain(two, one), one)] run(op, power(one, 2 · 2), x) = run(op, power(power(one, 2), 2), x) ∧ run(op, power(power(one, 2), 2), x) = run(op, chain(two, two), x) ∧ run(op, chain(two, two), x) = run(op, four, x) ∧ run(op, four, x) = run(op, power(one, 4), x)
~~~

**范围**　把印本所列的中间替换按这几步合写。第一步用乘法的定义，随后展开幂并改变分组。

### 3120

例证　[`fixedOperationFails`](../../PhilosophyLean/LanguageConstruction.lean#L3505) · [原书 6.231](../Tractatus-lines.md#6231)

零次和两次的指数不同。以否定作运算，两式放进所列任一上下文，对任一真值所得都相同。

~~~text
[twice : Script ≔ power(stroke, 2)] amount(idle) ≠ amount(twice) ∧ (∀(c : Frame) (b : 𝔹) . run(notᵦ, fill(c, idle), b) = run(notᵦ, fill(c, twice), b))
~~~

**范围**　6.231 先举肯定的例子。两次否定恢复原值，写下的两次运算仍可以在指数上数出来。

## 归纳律和科学命题的形式

[6.3–6.34，1922 年德文第 172 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=157>)

> Gesetz der kleinsten Wirkung

6.31 从归纳律有意义推到它不属逻辑。6.32 又说所谓因果律是律的一种形式，6.321 称之为类名。先有「最小作用量」这样的想法，才有一条确切的定律。能预先看出一种守恒形式的可能性，同相信某个量确实守恒也有区别。以下依次写出这些推理所用的条件。

### 3121

概念与条件　[`significantLaw`](../../PhilosophyLean/LanguageConstruction.lean#L4305) · [原书 6.31](../Tractatus-lines.md#631)

一个可真可假的句子既非有效式，也非矛盾式。若先天的律都有效，它也就不属先天的律。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ⟶ (∀(prior : Formula(A) → Prop) . (∀(q : Formula(A)) . prior(q) ⟶ Valid(q)) ⟶ ¬Valid(p) ∧ ¬Impossible(p) ∧ ¬prior(p))
~~~

**范围**　6.31 说归纳律是有意义的。这里把可真可假写作有意义的条件，把从非逻辑律推到非先天的律所需的联系列作前提。

### 3122

概念与条件　[`minimumLaw`](../../PhilosophyLean/LanguageConstruction.lean#L4318) · [原书 6.321](../Tractatus-lines.md#6321)

把作用量的比较取作自反且反对称。容许的每条路径都使作用量最小，恰在作用量对所有这些路径都相同时。

~~~text
∀(Path, Value : 𝒰) (admissible : Path → Prop) (action : Path → Value) (le : Value → Value → Prop) . (∀(u : Value) . le(u,u)) ⟶ (∀(u, v : Value) . le(u,v) ⟶ le(v,u) ⟶ u = v) ⟶ ((∀(p : Path) . admissible(p) ⟶ Minimizes(admissible,action,le,p)) ↔ (∀(p, q : Path) . admissible(p) ⟶ admissible(q) ⟶ action(p) = action(q)))
~~~

**范围**　极小形式把所给路径与全部容许的路径相比。这里说明这种形式在什么条件下对路径有所限制。实际的作用量函数和边界条件都有待给出。

### 3123

概念与条件　[`formOfConservation`](../../PhilosophyLean/LanguageConstruction.lean#L4338) · [原书 6.33](../Tractatus-lines.md#633)

给定一个随状态而定的量，时间中至少有两个不同的时刻。任意给各时刻指派状态，这个量总守恒，恰在它在一切状态上取同一值时。

~~~text
∀(Time, State, Value : 𝒰) (quantity : State → Value) (s, t : Time) . s ≠ t ⟶ ((∀(history : Time → State) . IsConserved(quantity,history)) ↔ (∀(x, y : State) . quantity(x) = quantity(y)))
~~~

**范围**　守恒要求每两个时刻的值相等。若有两状态取值不同，经过这两个状态的一段历程就不满足守恒。实际有哪些物理历程还须另知。

## 黑白图案和描述它的网

[6.341–6.342，参 6.35，1922 年德文第 174–176 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=157>)

> quadratischen Netzwerk

白面上的黑斑可以用方格网描画，一格只说黑或白。也可用三角形或六角形。有时较粗的三角网反而画得准。6.342 说，就一幅图而言，有意味的是某种网取到一定精细度可以完整描述它。先看一张固定的网。

### 3124

概念与条件　[`meshExact`](../../PhilosophyLean/LanguageConstruction.lean#L394) · [原书 6.342](../Tractatus-lines.md#6342)

若每一格都给定本格中的一个代表点，可以逐格着色而与原图逐点相合，恰在原图每格中的点都同色时。

~~~text
∀(A, B : 𝒰) (cell : A → B) (representative : B → A) . (∀(b : B) . cell(representative(b)) = b) ⟶ (∀(ink : A → 𝔹) . (∃(paint : B → 𝔹) . ∀(x : A) . paint(cell(x)) = ink(x)) ↔ (∀(x, y : A) . cell(x) = cell(y) ⟶ ink(x) = ink(y)))
~~~

**范围**　给一格涂上代表点的颜色即可。反过来，一格只涂一种颜色，格内各点就都必须是这一色。

### 3130

概念与条件　[`finerExactly`](../../PhilosophyLean/LanguageConstruction.lean#L4357) · [原书 6.341](../Tractatus-lines.md#6341)

若 b 的格子可判等，c 每格有代表点，一切能由 b 画准的图都能由 c 画准，恰在 c 每格都落在 b 的某一格内时。

~~~text
∀(A, B, C : 𝒰) (inst : DecidableEq(B)) (b : A → B) (c : A → C) (rep : C → A) . (∀(z : C) . c(rep(z)) = z) ⟶ ((∀(ink : A → 𝔹) . Exact(b, ink) ⟶ Exact(c, ink)) ↔ (∀(x, y : A) . c(x) = c(y) ⟶ b(x) = b(y)))
~~~

**范围**　把 b 中单独一格涂黑可以说明必要性。反过来用 3124。这一条对所有图比较两张网，6.342 说的简便还要看面前是哪一幅图。

### 3131

例证　[`triangularAndSquare`](../../PhilosophyLean/LanguageConstruction.lean#L4392) · [原书 6.341](../Tractatus-lines.md#6341)

沿单位方形的对角线分两格，正能画准下三角。方格网每边二分一次或更多次时，都能画准一幅用那两格画不准的图。

~~~text
Exact(belowDiagonal,belowDiagonal) ∧ (∀(n : ℕ) . 0 < n ⟶ (∃(ink : Point → 𝔹) . Exact(square(n),ink) ∧ ¬Exact(belowDiagonal,ink)))
~~~

**范围**　坐标取左闭右开，二进小数不许以无穷多个连续的一收尾。按横纵坐标第一个相异数位判定对角线的哪一侧。方格网的例子取右半面涂黑。

## 网的精细度与任意逼近

[6.341–6.342、6.35，1922 年德文第 174–176 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=158>)

> bestimmter Feinheit

接着给「任意接近」一种几何读法。把每边反复二分 n 次。同一格中，原图里出现的每种颜色在摹图上都要找得到，反过来也一样。把每格再分一次就能做到。固定一层能否画准原图，还须逐点比较。

### 3125

辅助引理　[`coarserSquare`](../../PhilosophyLean/LanguageConstruction.lean#L4412) · [原书 6.341](../Tractatus-lines.md#6341)

若 m 不大于 n，由第 n 层的代表点读出第 m 层方格，与直接读原点所在的第 m 层方格相同。

~~~text
∀(m, n : ℕ) . m ≤ n ⟶ (∀(x : Point) . square(m,square(n,x)) = square(m,x))
~~~

**范围**　格号用在两轴上截断小数后补零得到的点表示。取较粗一级只保留这些数位中开头的一段。

### 3126

概念与条件　[`exactAtScale`](../../PhilosophyLean/LanguageConstruction.lean#L4425) · [原书 6.342](../Tractatus-lines.md#6342)

一幅图在第 n 层能画准，恰在每点都与本格代表点同色时。若能画准，此后每一层更细的方格网也都能画准。

~~~text
∀(ink : Point → 𝔹) (n : ℕ) . (Exact(square(n),ink) ↔ (∀(x : Point) . ink(square(n,x)) = ink(x))) ∧ (Exact(square(n),ink) ⟶ (∀(m : ℕ) . n ≤ m ⟶ Exact(square(m),ink)))
~~~

**范围**　同样长的一段数位截取两次没有变化。截取更长的一段时，原来所留的数位也都还在。

### 3127

推论　[`approximationBySquares`](../../PhilosophyLean/LanguageConstruction.lean#L4451) · [原书 6.341](../Tractatus-lines.md#6341)

任取一幅黑白图和任一层 n，都可给下一层的细方格着色，使得在每个第 n 层方格内，两图中一图出现的每种颜色在另一图里也出现。

~~~text
∀(ink : Point → 𝔹) (n : ℕ) . ∃(paint : Point → 𝔹) . CloseInSquares(n,ink,paint)
~~~

**范围**　用横坐标的下一位指定颜色，若大格里没有这种颜色，就用另一色。两色都有的大格各给一半。这里按格子的大小量精度，所比较的是同色点相隔多远。

### 3128

推论　[`preciseAwayFromEdges`](../../PhilosophyLean/LanguageConstruction.lean#L4530) · [原书 6.341](../Tractatus-lines.md#6341)

若各层各有上述近似图，且一点所在的第 m 层方格中原图只有一种颜色，那么任何 n 不小于 m 时，第 n 层精度的摹图都把此点画准。

~~~text
∀(ink : Point → 𝔹) (paint : ℕ → Point → 𝔹) . (∀(n : ℕ) . CloseInSquares(n,ink,paint(n))) ⟶ (∀(x : Point) (m : ℕ) . (∀(y : Point) . square(m,y) = square(m,x) ⟶ ink(y) = ink(x)) ⟶ (∀(n : ℕ) . m ≤ n ⟶ paint(n,square(n+1,x)) = ink(x)))
~~~

**范围**　按定义，原图中有一点在同一个第 n 层方格里，颜色正是该处的摹图颜色。依 3125，改看第 m 层两个点仍在同格。

### 3129

例证　[`triangleAtEveryScale`](../../PhilosophyLean/LanguageConstruction.lean#L4484) · [原书 6.341](../Tractatus-lines.md#6341)

把下三角涂黑，任取精度总能用方格按上述办法逼近，却没有一层方格能把它完整画准。

~~~text
∀(n : ℕ) . (∃(paint : Point → 𝔹) . CloseInSquares(n,belowDiagonal,paint)) ∧ ¬Exact(square(n),belowDiagonal)
~~~

**范围**　在第 n 层，原点和横坐标为 2⁻⁽ⁿ⁺¹⁾、纵坐标为零的点同格。依对角线的归属，这两点颜色不同。回看 3131，用两个三角格已经够了。

## 力学描述中的物质点

[6.343–6.3432，参 6.1231–6.1232](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=158>)

> materiellen Punkten

6.343 说力学尝试按照一个计划构造描述世界需要的全部真命题。物理定律总还谈到世界中的对象。讲到物质点时，力学取任意物质点。依 6.1231，这种一般性容许一个实际情形不合一条普遍规律。

### 3132

推论　[`generalRenaming`](../../PhilosophyLean/LanguageConstruction.lean#L4507) · [原书 6.3432](../Tractatus-lines.md#63432)

给一族句子，用任一映满原指标的配法重编。在每一赋值上，改编前后的全称条件等价。

~~~text
∀(A, B, I : 𝒰) (f : I → Formula(A)) (g : B → I) . (∀(i : I) . ∃(b : B) . g(b) = i) ⟶ (∀(w : A → 𝔹) . law(λ(b : B) . f(g(b)), w) ↔ law(f, w))
~~~

**范围**　以物质点为指标。只要仍遍及所有点，换用一套记号，同一点再写几回，都不改变全称条件。

### 3133

例证　[`generalStillExcludes`](../../PhilosophyLean/LanguageConstruction.lean#L4520) · [原书 6.3431](../Tractatus-lines.md#63431)

已给一个指标，且指标可判等，就有只在该处不同的两个赋值，使全体原子都真的条件在前者成立，在后者落空。

~~~text
∀(I : 𝒰) (inst : DecidableEq(I)) (a : I) . ∃(u, v : I → 𝔹) . law(atom, u) ∧ ¬law(atom, v) ∧ (∀(i : I) . i ≠ a ⟶ u(i) = v(i))
~~~

**范围**　这里每个原子写某个点具备所述条件。一处不合就足以使全称句为假。

## 从网的属性到描述的形式

[6.35–6.361，参 6.341–6.342](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=159>)

> Es gibt Naturgesetze

6.35 说网是纯几何的，黑斑的位置和形状却须看图。6.36 设想因果律若有说法，会是「有自然律」，随即说这点显示出来。以下沿网的比喻说明，某种描写对一切图可用和某幅图在一定精度下恰能画准各有什么含义。

### 3134

概念与条件　[`formOfMesh`](../../PhilosophyLean/LanguageConstruction.lean#L4542) · [原书 6.35](../Tractatus-lines.md#635)

以各点颜色作基本命题，不存在一个可真可假的式子，恰好在每层精度都能用方格近似描画时为真。

~~~text
¬(∃(p : Formula(Point)) . Bipolar(p) ∧ (∀(ink : Point → 𝔹) . Ground(p,ink) ↔ (∀(n : ℕ) . ∃(paint : Point → 𝔹) . CloseInSquares(n,ink,paint))))
~~~

**范围**　3127 对每幅图都成立。这个真值条件没有反例可供句子为假。这一步限于 6.35 的网的比喻。

### 3135

例证　[`describesThisPicture`](../../PhilosophyLean/LanguageConstruction.lean#L4551) · [原书 6.342](../Tractatus-lines.md#6342)

对任一既定层数，都有些图能用该层的方格画准，也有些不能。

~~~text
∀(n : ℕ) . (∃(ink : Point → 𝔹) . Exact(square(n),ink)) ∧ (∃(ink : Point → 𝔹) . ¬Exact(square(n),ink))
~~~

**范围**　依方格本身着色的图就能画准。3129 的三角形在同一层上画不准。6.342 所说一种网的一定精细度能刻画一幅图，可从这里看出。

## 比较两个过程

[6.3611，1922 年德文第 178 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=159>)

> Gang des Chronometers

原文把一个过程同计时器的走动相比。接着说到空间，以及两个相互排斥的事件。要能单独描写其中一个，须有某种不对称。这里把先后关系如何借读数来描述和事件如何借特征来区别分开写。

### 3136

概念与条件　[`comparisonByClock`](../../PhilosophyLean/LanguageConstruction.lean#L4560) · [原书 6.3611](../Tractatus-lines.md#63611)

事件的先后能用另一个过程的读数之间的关系来描述，恰在把两个事件各换成读数相同的事件后，原先的先后关系总能保持的情形下。

~~~text
∀(Event, Reading : 𝒰) (clock : Event → Reading) (earlier : Event → Event → Prop) . (∃(order : Reading → Reading → Prop) . ∀(x, y : Event) . earlier(x,y) ↔ order(clock(x),clock(y))) ↔ (∀(x, y, u, v : Event) . clock(x) = clock(u) ⟶ clock(y) = clock(v) ⟶ (earlier(x,y) ↔ earlier(u,v)))
~~~

**范围**　把有先后关系的事件对应的读数对全收起来，就得到所用的关系。写法上只用第二个过程的读数。

### 3137

概念与条件　[`markedAlternative`](../../PhilosophyLean/LanguageConstruction.lean#L4577) · [原书 6.3611](../Tractatus-lines.md#63611)

给两个互斥事件各配一个可判等的特征。能依特征单独描述其中之一，恰在两特征不同时。

~~~text
∀(A : 𝒰) (mark : 𝔹 → A) (inst : DecidableEq(A)) . (∃(test : A → Prop) (a : 𝔹) . Singles(λ(x : 𝔹) . test(mark(x)), a)) ↔ mark(false) ≠ mark(true)
~~~

**范围**　这一步只说描述所需的不对称。原文随后又说有这种不对称时，我们可以把它看成一件事发生而另一件不发生的原因。

## 右手、左手和直线上的图形

[6.36111，1921 年第 258–259 页、1922 年德文第 178 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=159>)

> rechten und linken Hand

依 1922 年德文版，图 a 是左圈右叉，图 b 是左叉右圈。给圈配圈，给叉配叉，在一维空间中要把两图重合，困难同康德说到的左右手一样。维特根斯坦接着设想把右手套在四维空间翻转。

### 3138

例证　[`oppositeSegments`](../../PhilosophyLean/LanguageConstruction.lean#L4601) · [原书 6.36111](../Tractatus-lines.md#636111)

正整数 d 给出线段的长度。从 b 到 b 减 d 的线段也长 d。没有一次平移能同时把零移到 b、把 d 移到 b 减 d。在平面中转两个直角再平移可以对准两端。

~~~text
∀(b, d : ℤ) . 0 < d ⟶ b − (b − d) = d ∧ ¬(∃(t : ℤ) . 0 + t = b ∧ d + t = b − d) ∧ move(b, turn(turn(⟨0, 0⟩))) = ⟨b, 0⟩ ∧ move(b, turn(turn(⟨d, 0⟩))) = ⟨b − d, 0⟩
~~~

**范围**　按 1922 年图让圈与圈、叉与叉对应。用整数坐标记录移动前后的端点。

## 可描述的事和逻辑的不可能

[6.362、6.375，参 5.525、5.634](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>)

> beschreiben lässt

6.362 说可以描述的也能发生，因果律所要排除的连描述都不可能。以 6.375 的逻辑不可能来读这一句，在真值表里可说明一个无条件成立的律所排除的范围。

### 3139

概念与条件　[`exclusionByNecessity`](../../PhilosophyLean/LanguageConstruction.lean#L4616) · [原书 6.362](../Tractatus-lines.md#6362)

若一条律有效，它同一句话的合取不可能，恰在这句话自身不可能时。因此凡可真可假的句子都同这条律有共同的真值根据。

~~~text
∀(A : 𝒰) (rule, p : Formula(A)) . Valid(rule) ⟶ ((Impossible(both(rule,p)) ↔ Impossible(p)) ∧ (Bipolar(p) ⟶ (∃(w : A → 𝔹) . Ground(both(rule,p),w))))
~~~

**范围**　每一行上都满足必然的条件。这里把无条件有效列作前提，说明按 6.375 的逻辑不可能来读 6.362 所得的结果。

## 归纳和明天的日出

[6.363–6.37，参 6.31、5.1361](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>)

> die Sonne morgen

6.363 说归纳是采纳能和经验相合的最简单的律。下一条说这个做法有心理的根据，逻辑的根据却没有。6.36311 举明天的日出，说它是一个假设。以下把「有更简单的律」的比较留给归纳的实际应用，考察与经验相合和由经验推出各需要什么。

### 3140

例证　[`noInduction`](../../PhilosophyLean/LanguageConstruction.lean#L405) · [原书 6.36311](../Tractatus-lines.md#636311)

无论把哪一天定为明天，都有一个赋值，使此前每天日出而明天不出。

~~~text
∀(tomorrow : ℕ) . ∃(w : ℕ → 𝔹) . (∀(t : ℕ) . t < tomorrow ⟶ Ground(atom(t), w)) ∧ ¬Ground(atom(tomorrow), w)
~~~

**范围**　日期从零起计，给各日日出分别一个基本位置。这里用到这些位置可独立取值的假定。

### 3141

概念与条件　[`simplestCompatible`](../../PhilosophyLean/LanguageConstruction.lean#L4639) · [原书 6.363](../Tractatus-lines.md#6363)

一条律在能和经验相合的律中最简单，恰在有一段符合观察的历程满足它，且比它简单的每一条律在所有符合观察的历程中都不成立时。

~~~text
∀(History, Law : 𝒰) (observed : History → Prop) (holds : Law → History → Prop) (simpler : Law → Law → Prop) (h : Law) . Simplest(observed,holds,simpler,h) ↔ (∃(w : History) . observed(w) ∧ holds(h,w)) ∧ (∀(k : Law) . simpler(k,h) ⟶ (∀(w : History) . observed(w) ⟶ ¬holds(k,w)))
~~~

**范围**　把相合解释成律和观察能同时成立。这里按没有更简单的相合律来读「最简单」，容许有并列的律。

### 3142

推论　[`lawAndExperience`](../../PhilosophyLean/LanguageConstruction.lean#L4654) · [原书 6.363](../Tractatus-lines.md#6363)

已从能和观察相合的律中采纳最简单的一条。增加观察，候选的律和简繁关系不变。它仍属最简单的相合律，恰在它仍能与观察相合时。

~~~text
∀(History, Law : 𝒰) (old, more : History → Prop) (holds : Law → History → Prop) (simpler : Law → Law → Prop) (h : Law) . Simplest(old,holds,simpler,h) ⟶ (∀(w : History) . more(w) ⟶ old(w)) ⟶ (Simplest(more,holds,simpler,h) ↔ Compatible(more,holds(h)))
~~~

**范围**　原来就不相合的较简单的律，增加观察后依旧没有相合的历程。要看原来所取的这一条能否继续相合。

### 3143

推论　[`forecastAndPossibility`](../../PhilosophyLean/LanguageConstruction.lean#L4669) · [原书 6.3631](../Tractatus-lines.md#63631)

若所取的最简单的相合律推出一件事，这件事便能与观察相合。若另有符合观察而它不发生的历程，那么观察本身既推不出这件事，也推不出这条律。

~~~text
∀(History, Law : 𝒰) (observed : History → Prop) (holds : Law → History → Prop) (simpler : Law → Law → Prop) (h : Law) (p : History → Prop) . Simplest(observed,holds,simpler,h) ⟶ (∀(w : History) . holds(h,w) ⟶ p(w)) ⟶ (Compatible(observed,p) ∧ ((∃(u : History) . observed(u) ∧ ¬p(u)) ⟶ ¬(∀(w : History) . observed(w) ⟶ holds(h,w)) ∧ ¬(∀(w : History) . observed(w) ⟶ p(w))))
~~~

**范围**　相合只须有一段历程。推出则要求符合观察的每一段历程都如此。明天日出的例子就用到这一点。

### 3144

例证　[`sunriseHypothesis`](../../PhilosophyLean/LanguageConstruction.lean#L4684) · [原书 6.36311](../Tractatus-lines.md#636311)

把此前每日日出作为观察。若所取的最简单的相合律推出明天日出，那么明天出与不出都可同观察相合。观察本身既推不出这条律，也推不出明天日出。

~~~text
∀(Law : 𝒰) (holds : Law → (ℕ → 𝔹) → Prop) (simpler : Law → Law → Prop) (h : Law) (n : ℕ) . [seen : (ℕ → 𝔹) → Prop ≔ λ(w : ℕ → 𝔹) . ∀(i : ℕ) . i < n ⟶ Ground(Formula.atom(i),w)] [rises : (ℕ → 𝔹) → Prop ≔ λ(w : ℕ → 𝔹) . Ground(Formula.atom(n),w)] Simplest(seen,holds,simpler,h) ⟶ (∀(w : ℕ → 𝔹) . holds(h,w) ⟶ rises(w)) ⟶ Compatible(seen,rises) ∧ Compatible(seen,λ(w : ℕ → 𝔹) . ¬rises(w)) ∧ ¬(∀(w : ℕ → 𝔹) . seen(w) ⟶ holds(h,w)) ∧ ¬(∀(w : ℕ → 𝔹) . seen(w) ⟶ rises(w))
~~~

**范围**　正例由所采纳的律与观察相合而来。反例用 3140。论证没有另给一套简繁次序，也不需要采纳的律是唯一的一条。

## 意愿和世界

[6.373–6.374，参 6.37](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>)

> zwischen Willen und Welt

即使所愿的一切都实现了，6.374 也把这说成命运的恩惠。它所否定的是有一条逻辑联系保证这样，又说不能再靠意愿要来所假定的物理联系。这里取愿望和所愿之事各一个位置，显出推断所需的另一个前提。

### 3145

例证　[`conditionalNexus`](../../PhilosophyLean/LanguageConstruction.lean#L4699) · [原书 6.374](../Tractatus-lines.md#6374)

两个可判等的不同原子 p、q，从 p 与「若 p 则 q」能推出 q。只从 p 推不出 q，也推不出这个蕴涵式。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (a, b : A) . a ≠ b ⟶ ([p : Formula(A) ≔ atom(a)] [q : Formula(A) ≔ atom(b)] Consequence(p ∷ arrow(p, q) ∷ [], q) ∧ ¬Consequence(p ∷ [], q) ∧ ¬Consequence(p ∷ [], arrow(p, q)))
~~~

**范围**　把愿望和事件分别放在两个独立的位置。蕴涵式只写下假定的物理联系在这一件事上须给出的结果。

## 视野中同一处的颜色

[6.3751，参 2.0131、4.211、5.152，1922 年德文第 180–182 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>)

> Struktur der Farbe

6.3751 说颜色的逻辑结构排除同一处同时有两种颜色。末一段又说两个基本命题的逻辑积既非重言式也非矛盾式。把两句话合起来，便对颜色陈述的分析有了限制。以下保持色域未定，逐步推到两个分别可能而相互排斥的颜色陈述必须共用使真值变化的成分。

### 3146

反例　[`colourExclusion`](../../PhilosophyLean/LanguageConstruction.lean#L416) · [原书 6.3751](../Tractatus-lines.md#63751)

若把两个颜色陈述各当作基本命题，又要求二者的合取不可能真，就会得到矛盾。

~~~text
∀(A : 𝒰) (red, green : A) . Impossible(both(atom(red), atom(green))) ⟶ ⊥
~~~

**范围**　末段并列的两句话在这里相遇。全真赋值让两个基本位置同时真。变量名借用红、绿，论证适用于任意两色。

### 3147

推论　[`elementaryPair`](../../PhilosophyLean/LanguageConstruction.lean#L4717) · [原书 6.3751](../Tractatus-lines.md#63751)

任意两个基本命题的合取都有真例和假例。

~~~text
∀(A : 𝒰) (a, b : A) . Bipolar(both(atom(a), atom(b)))
~~~

**范围**　分别取全真和全假的两行。这对基本命题甚至可以是同一个。

### 3148

概念与条件　[`oneColourAtThePoint`](../../PhilosophyLean/LanguageConstruction.lean#L4723) · [原书 6.3751](../Tractatus-lines.md#63751)

固定一个点和一个时刻。每个赋值下恰有一个颜色式成立，恰在每个赋值下总有一色且任意两种不同颜色的合取不可能为真时。

~~~text
∀(A, C : 𝒰) (says : C → Formula(A)) . (∀(w : A → 𝔹) . ∃(c : C) . Singles(λ(d : C) . Ground(says(d),w),c)) ↔ (∀(w : A → 𝔹) . ∃(c : C) . Ground(says(c),w)) ∧ (∀(c, d : C) . c ≠ d ⟶ Impossible(both(says(c),says(d))))
~~~

**范围**　把 2.0131 所说色斑总得有颜色和 6.3751 所说不能同时有两色合在一起。没有指定有哪些颜色或一共有多少种。

### 3149

辅助引理　[`dependsOnArguments`](../../PhilosophyLean/LanguageConstruction.lean#L4750) · [原书 6.3751](../Tractatus-lines.md#63751)

若两个赋值在所有单独改变就可能使整式变值的位置上一致，整式在两赋值下取值相同。

~~~text
∀(A : 𝒰) (p : Formula(A)) (u, v : A → 𝔹) . (∀(a : A) . DependsOn(p,a) ⟶ u(a) = v(a)) ⟶ eval(u,p) = eval(v,p)
~~~

**范围**　把式中出现的各处逐一改过来。哪一处能影响真值，那一处原来的值就相同。其余的单独改动不影响真值。下一步用它考察排斥的两式。

### 3150

推论　[`commonTruthArgument`](../../PhilosophyLean/LanguageConstruction.lean#L4786) · [原书 6.3751](../Tractatus-lines.md#63751)

若 p 与 q 各有真例而合取不可能真，则有一个基本位置，单独改变它可能使 p 变值，也可能使 q 变值。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . (∃(u : A → 𝔹) . Ground(p,u)) ⟶ (∃(v : A → 𝔹) . Ground(q,v)) ⟶ Impossible(both(p,q)) ⟶ (∃(a : A) . DependsOn(p,a) ∧ DependsOn(q,a))
~~~

**范围**　否则取 p 的一个真例，把影响 p 的位置照填，其余位置按 q 的一个真例填，依 3149 就使两式同真。这个条件约束有限真值函数中的颜色分析，两式受影响的真例可以不同。

## 颜色排斥的物理类比

[6.3751，1922 年德文第 180–182 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>)

> Geschwindigkeiten

原文用「大致如此」引出物理的说法。一个粒子不能在同一时刻有两个速度，接着两次写「这就是说」，说到同一时刻的两处和两粒子。先核对位置与同一性，再把从位置谈到速度所用的运动条件写出来。

### 3151

概念与条件　[`differentPlaces`](../../PhilosophyLean/LanguageConstruction.lean#L4803) · [原书 6.3751](../Tractatus-lines.md#63751)

固定一个时刻。每个粒子至多在一处，等价于处在不同位置的粒子必定不是同一个。

~~~text
∀(A, B : 𝒰) (atPlace : A → B → Prop) . SingleValued(atPlace) ↔ (∀(a, b : A) (x, y : B) . atPlace(a, x) ⟶ atPlace(b, y) ⟶ x ≠ y ⟶ a ≠ b)
~~~

**范围**　由同一性的规则可得。这里没有用到每个粒子都必有一个位置。

### 3152

概念与条件　[`velocityFromThePath`](../../PhilosophyLean/LanguageConstruction.lean#L4814) · [原书 6.3751](../Tractatus-lines.md#63751)

若每个时刻每个粒子至多在一处，且一条轨迹在所问的时刻至多给出一个速度，那么按各时刻的位置取得轨迹、再由轨迹取得的速度，对每个粒子也至多一个。

~~~text
∀(Particle, Time, Place, Velocity : 𝒰) (atPlace : Time → Particle → Place → Prop) (speedAt : (Time → Place) → Velocity → Prop) . (∀(t : Time) . SingleValued(atPlace(t))) ⟶ SingleValued(speedAt) ⟶ SingleValued(λ(a : Particle) (v : Velocity) . ∃(path : Time → Place) . (∀(t : Time) . atPlace(t,a,path(t))) ∧ speedAt(path,v))
~~~

**范围**　同一粒子的两条轨迹将逐时相同。由此谈速度，还用到了依轨迹定速度的规则有值时值唯一。这个条件把原文的类比所借的物理关系写出来。

## 世界中的事情与价值

[6.4–6.421，参 5.634、6.432](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>)

> alles Geschehen und So-Sein ist zufällig

6.4 说一切命题等值。6.41 接着说，若有真正有价值的价值，它必在一切发生和如此存在之外。发生和如此存在都是偶然的，使它不再偶然的若也在其中，就又成了偶然的。6.42 从这里推到伦理不能由命题表达。以下只写这一步用到的非偶然性和事实陈述的关系。

### 3153

辅助引理　[`invariantNotBipolar`](../../PhilosophyLean/LanguageConstruction.lean#L422) · [原书 6.41](../Tractatus-lines.md#641)

若一个式子在任意两份赋值上都取同一真值，就不能既有真例又有假例。

~~~text
∀(A : 𝒰) (p : Formula(A)) . (∀(u, v : A → 𝔹) . eval(u, p) = eval(v, p)) ⟶ ¬Bipolar(p)
~~~

**范围**　把非偶然理解为在各种事实情形下都不随之改变时，这便是论证用到的一步。表上所取的值只是句子的真假。

### 3154

概念与条件　[`noFactualExpression`](../../PhilosophyLean/LanguageConstruction.lean#L4827) · [原书 6.42](../Tractatus-lines.md#642)

设每份事实赋值都对应有一个可能世界。若世界如何不影响某一条件是否成立，就没有一个可真可假的句子能在各世界表达这个条件。

~~~text
∀(A, W : 𝒰) (facts : W → A → 𝔹) (condition : W → Prop) . (∀(v : A → 𝔹) . ∃(x : W) . facts(x) = v) ⟶ (∀(x, y : W) . condition(x) ↔ condition(y)) ⟶ ¬(∃(p : Formula(A)) . Bipolar(p) ∧ (∀(x : W) . Ground(p,facts(x)) ↔ condition(x)))
~~~

**范围**　能真能假意味着所表达的事在两个世界有别。取 6.432 所说世界如何与较高者全不相干来读 6.42。6.41 的「若有」在此保留。

## 伦理的赏罚在行动中

[6.422–6.423，1922 年德文第 182–184 页](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=162>)

> in der Handlung selbst

面对「你应当……」，6.422 写出最先浮现的问题，「那么，我不这样做会怎样？」原文先把通常的赏罚撇开，接着承认这样发问总有一点道理。须有某种伦理的赏罚，且它们须在行动自身中。以下从这一句里取出它不随事后事件改变的意思。

### 3155

概念与条件　[`inTheDeed`](../../PhilosophyLean/LanguageConstruction.lean#L4841) · [原书 6.422](../Tractatus-lines.md#6422)

后事有可取的情形时，一个按行动和后事给出的结果可以只由行动给出，恰在固定行动而任意改变后事都不改变它时。

~~~text
∀(A, B, C : 𝒰) (result : A → B → C) (sample : B) . (∃(intrinsic : A → C) . ∀(a : A) (b : B) . result(a, b) = intrinsic(a)) ↔ (∀(a : A) (b, c : B) . result(a, b) = result(a, c))
~~~

**范围**　这里取后半句作形式化，给出的等价式是对「在行动自身中」的一种读法。为表明是否随事后事件而异，形式上让行动和后事可分别指定。

## 世界的界限与生命的终止

[6.43–6.4312，参 4.26、5.632–5.634](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=162>)

> Grenzen der Welt

6.43 有一个「若」字。善的或恶的意愿若改变世界，只能改变世界的界限，语言能表达的事实仍旧不变。6.431 紧接着写死亡，世界到此终止。6.4311 说死亡不属于生命中的事件。后面说，若以无时间性来理解永恒，活在当下的人便永远活着，又把生命的无尽比作视野的无界。

### 3156

概念与条件　[`factsAndLimits`](../../PhilosophyLean/LanguageConstruction.lean#L4852) · [原书 6.43](../Tractatus-lines.md#643)

若两个世界中成立的基本事实相同，而世界的界限有别，所写的一切真值函数在两边取值相同，也不存在仅由事实赋值就能在每个世界给出其界限的函数。

~~~text
∀(World, A, Limit : 𝒰) (facts : World → A → 𝔹) (limits : World → Limit) (u, v : World) . (∀(a : A) . facts(u,a) = true ↔ facts(v,a) = true) ⟶ limits(u) ≠ limits(v) ⟶ (∀(p : Formula(A)) . eval(facts(u),p) = eval(facts(v),p)) ∧ ¬(∃(f : (A → 𝔹) → Limit) . ∀(w : World) . f(facts(w)) = limits(w))
~~~

**范围**　按 4.26 写出事实描述所及的范围。界限有别是这里的条件。6.43 说幸福者的世界和不幸者的世界不同，差别具体是什么并未在表上指定。

### 3157

概念与条件　[`deathNotLivedThrough`](../../PhilosophyLean/LanguageConstruction.lean#L4865) · [原书 6.4311](../Tractatus-lines.md#64311)

若所经历的事都属于生命中的事件，而死亡本身不属于生命中的事件，就不会经历死亡本身。

~~~text
∀(Event : 𝒰) (inLife, experienced : Event → Prop) (death : Event) . (∀(e : Event) . experienced(e) ⟶ inLife(e)) ⟶ ¬inLife(death) ⟶ ¬experienced(death)
~~~

**范围**　把 6.4311 头两句接起来。死亡不属于生命中的事件取自首句。永恒作为无时间性和 6.4312 讨论的灵魂继续存在，原文另说。

## 问句、回答和怀疑

[6.5–6.51，参 4.003、4.1274](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>)

> wo eine Frage besteht

6.5 由回答能否说出追到问题能否提出，又说凡真能提出的问题也能得到回答。以一句话是否成立为例，可以把两种答法都写出来。6.51 进而把怀疑所需的条件逐一列出。它批评的是想在不能发问之处怀疑的怀疑论。

### 3158

辅助引理　[`yesOrNo`](../../PhilosophyLean/LanguageConstruction.lean#L429) · [原书 6.5](../Tractatus-lines.md#65)

给定式子和赋值，原式或原式的否定为真。

~~~text
∀(A : 𝒰) (p : Formula(A)) (w : A → 𝔹) . Ground(p, w) ∨ Ground(neg(p), w)
~~~

**范围**　这里先取「某句是否成立」这一类发问来写。作为问句内容的式子已经有解释。

### 3159

推论　[`expressibleAnswer`](../../PhilosophyLean/LanguageConstruction.lean#L4873) · [原书 6.5](../Tractatus-lines.md#65)

若 p 可真可假，任一赋值下在 p 与非 p 之间都有一个真的答复，且用来回答的这句话也可真可假。

~~~text
∀(A : 𝒰) (p : Formula(A)) . Bipolar(p) ⟶ (∀(w : A → 𝔹) . ∃(q : Formula(A)) . (q = p ∨ q = Formula.neg(p)) ∧ Bipolar(q) ∧ Ground(q,w))
~~~

**范围**　否定把真例和假例交换。因此对于这种问题，答复也可以在同一语言里写出。

### 3160

概念与条件　[`conditionsOfDoubt`](../../PhilosophyLean/LanguageConstruction.lean#L4887) · [原书 6.51](../Tractatus-lines.md#651)

若能怀疑须有问题，能发问须有可给的回答，回答须有可说的内容，那么怀疑就意味着有能说出的回答。若无此种回答，便既不能发问也不能怀疑。

~~~text
∀(Q, A, S : 𝒰) (doubt, question : Q → Prop) (answer : Q → A → Prop) (express : A → S → Prop) . (∀(q : Q) . doubt(q) ⟶ question(q)) ⟶ (∀(q : Q) . question(q) ⟶ (∃(a : A) . answer(q,a))) ⟶ (∀(q : Q) (a : A) . answer(q,a) ⟶ (∃(s : S) . express(a,s))) ⟶ (∀(q : Q) . (doubt(q) ⟶ (∃(a : A) (s : S) . answer(q,a) ∧ express(a,s))) ∧ (¬(∃(a : A) (s : S) . answer(q,a) ∧ express(a,s)) ⟶ ¬question(q) ∧ ¬doubt(q)))
~~~

**范围**　依 6.51 逐层写出必要条件。这里不要求已有人作了答。4.1274 谈形式概念的存在时，用了从无从回答到无从发问的方向。

## 一切科学问题有了回答

[6.52–6.522，参 6.5、6.53](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>)

> Lebensprobleme

6.52 先说即使一切可能的科学问题有了回答，我们的生活问题仍全未触及，紧接着说这时也没有问题剩下，这正是回答。6.521 说从问题的消失认出生活问题的解决。这里先沿 4.26 说清真值条件，再依 6.5、6.53 说明「没有问题剩下」的根据。

### 3161

概念与条件　[`allFactualAnswers`](../../PhilosophyLean/LanguageConstruction.lean#L4904) · [原书 6.52](../Tractatus-lines.md#652)

在两份赋值上，成立的有意义句子完全相同，恰在成立的基本命题完全相同时。

~~~text
∀(A : 𝒰) (u, v : A → 𝔹) . (∀(p : Formula(A)) . Bipolar(p) ⟶ (Ground(p,u) ↔ Ground(p,v))) ↔ (∀(a : A) . u(a) = true ↔ v(a) = true)
~~~

**范围**　每个基本命题都有真有假。反过来，由 4.26 所说的全部基本命题的真假，定下用它们组成的各句的值。计算所及的是事实。

### 3162

概念与条件　[`noQuestionLeft`](../../PhilosophyLean/LanguageConstruction.lean#L4918) · [原书 6.52](../Tractatus-lines.md#652)

若每个能提出的问题都有可以说的回答，有这种回答的问题都算科学问题，那么一旦科学问题全部得到回答，能提出的问题就没有尚未回答的了。

~~~text
∀(Question, Answer : 𝒰) (ask, scientific, answered : Question → Prop) (answers : Question → Answer → Prop) (sayable : Answer → Prop) . (∀(q : Question) . ask(q) ⟶ (∃(a : Answer) . answers(q,a) ∧ sayable(a))) ⟶ (∀(q : Question) (a : Answer) . answers(q,a) ⟶ sayable(a) ⟶ scientific(q)) ⟶ (∀(q : Question) . scientific(q) ⟶ answered(q)) ⟶ ¬(∃(q : Question) . ask(q) ∧ ¬answered(q))
~~~

**范围**　后一条件由 6.53 与 6.5 合读而来。这一推论解释 6.52 的中间一句。生活问题及其消失留在 6.521 所说的意义上。

## 指出哪些记号未获赋义

[6.53，参 5.4733、4.11](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>)

> keine Bedeutung gegeben

6.53 说到另一位谈话者想说形而上学的话时，哲学所要做的是向他指出，在他的句子中哪些记号没有给出所指。这里把字母配给基本命题，允许有些尚未配定，逐一看清一句所用的字母。4.11 说的自然科学则是全部真命题。

### 3164

概念与条件　[`missingSign`](../../PhilosophyLean/LanguageConstruction.lean#L4944) · [原书 6.53](../Tractatus-lines.md#653)

在一份部分指派下，整式得不到解释，恰在它有一个出现过的字母尚无指派时。

~~~text
∀(A, I : 𝒰) (assign : I → Option(A)) (p : Formula(I)) . interpret(assign, p) = none ↔ (∃(i : I) . i ∈ letters(p) ∧ assign(i) = none)
~~~

**范围**　依这里的组句规则，每个自变量位置都需要有解释。它写出了记号在句中缺少一种用法的情形。

### 3165

推论　[`preservesReading`](../../PhilosophyLean/LanguageConstruction.lean#L4977) · [原书 6.53](../Tractatus-lines.md#653)

补给原来未定的字母指派，保留已经给出的指派，已经解释出的句子就都仍按原来的方式解释。

~~~text
∀(A, I : 𝒰) (a, b : I → Option(A)) . (∀(i : I) (x : A) . a(i) = some(x) ⟶ b(i) = some(x)) ⟶ (∀(p : Formula(I)) (q : Formula(A)) . interpret(a, p) = some(q) ⟶ interpret(b, p) = some(q))
~~~

**范围**　逐个运算追踪式中已经得到解释的各个字母。

### 3166

推论　[`pointOutTheSign`](../../PhilosophyLean/LanguageConstruction.lean#L7209) · [原书 6.53](../Tractatus-lines.md#653)

整式取不到解释，就可指出一个在式中出现而没有指派的字母。凡仍让这处空着的指派，都不能解释原式，也不能解释它的否定。

~~~text
∀(I, A : 𝒰) (a : I → Option(A)) (p : Formula(I)) . interpret(a,p) = none ⟶ (∃(i : I) . i ∈ letters(p) ∧ a(i) = none ∧ (∀(b : I → Option(A)) . b(i) = none ⟶ interpret(b,p) = none ∧ interpret(b,Formula.neg(p)) = none))
~~~

**范围**　由 3164 找到缺口。即使是否定原式，也还要用到这一处的解释。参 4.003 所论误把无意义当作假。

### 3179

推论　[`totalityOfTruePropositions`](../../PhilosophyLean/LanguageConstruction.lean#L7192) · [原书 4.11](../Tractatus-lines.md#411)

若在一个赋值上为真的每个有意义句子在另一个赋值上也真，则两赋值在每个原子上相同，一切式子的真值也相同。

~~~text
∀(A : 𝒰) (u, v : A → 𝔹) . (∀(p : Formula(A)) . Bipolar(p) ⟶ Ground(p,u) ⟶ Ground(p,v)) ⟶ (∀(a : A) . u(a) = v(a)) ∧ (∀(p : Formula(A)) . eval(u,p) = eval(v,p))
~~~

**范围**　一处在第一份赋值取假，就用它的否定为真。这样 4.11 的全部真句也定下了否定事实。

## 梯子、阐明和有意义的句子

[6.54，回读 3.263、4.112、4.461–4.4611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>)

> die Leiter wegwerfen

6.54 说理解「我」的人攀上去以后终于认出这些句子是 unsinnig，须把梯子丢掉。4.461–4.4611 称重言式和矛盾式为 sinnlos，却明说它们并非 unsinnig。另在 3.263，含有原始记号的阐明句要听得懂，还须已经知道那些记号的所指。以下分开这几处用语。给记号作部分指派能说明其中一个困难。

### 3167

例证　[`missingIsNotExtreme`](../../PhilosophyLean/LanguageConstruction.lean#L5002) · [原书 4.461](../Tractatus-lines.md#4461)

原来没有作任何指派，依一个给定字母造出的排中式和矛盾式都取不到解释。给该字母指派一个基本位置，前一个式子解释成重言式，后一个解释成矛盾式。

~~~text
∀(A, I : 𝒰) (i : I) (x : A) . [t : Formula(I) ≔ disj(atom(i), neg(atom(i)))] [c : Formula(I) ≔ both(atom(i), neg(atom(i)))] [blank : I → Option(A) ≔ λ(x′ : I) . none] [named : I → Option(A) ≔ λ(x′ : I) . some(x)] interpret(blank, t) = none ∧ interpret(blank, c) = none ∧ (∃(p : Formula(A)) . interpret(named, t) = some(p) ∧ Valid(p)) ∧ (∃(q : Formula(A)) . interpret(named, c) = some(q) ∧ Impossible(q))
~~~

**范围**　4.4611 明说这两种极端仍属记号体系。部分指派另可说明还没谈到真值条件就取不到解释的一种情形。6.54 的 unsinnig 要在该条的语境中读。

### 3168

概念与条件　[`signsInElucidations`](../../PhilosophyLean/LanguageConstruction.lean#L5014) · [原书 3.263](../Tractatus-lines.md#3263)

依这套部分指派，一句阐明能得到解释，恰在其中出现的每个字母都已有指派时。

~~~text
∀(I, A : 𝒰) (a : I → Option(A)) (p : Formula(I)) . (∃(q : Formula(A)) . interpret(a,p) = some(q)) ↔ (∀(i : I) . i ∈ letters(p) ⟶ (∃(x : A) . a(i) = some(x)))
~~~

**范围**　3.263 给的是已知所指这个必要条件。反向用到此处组句规则很简单，取不到解释只会出在还有位置未定。

### 3169

推论　[`noLossByExtension`](../../PhilosophyLean/LanguageConstruction.lean#L7155) · [原书 3.263](../Tractatus-lines.md#3263)

若补给指派时保留原有指派，原来已有解释的阐明句所用的字母，在补给以后没有一处空缺。

~~~text
∀(I, A : 𝒰) (a, b : I → Option(A)) . (∀(i : I) (x : A) . a(i) = some(x) ⟶ b(i) = some(x)) ⟶ (∀(guide : Formula(I)) . (∃(p : Formula(A)) . interpret(a, guide) = some(p)) ⟶ ¬(∃(i : I) . i ∈ letters(guide) ∧ b(i) = none))
~~~

**范围**　在 3.263 的阐明句上接用 3165 与 3164。读到 6.54 时还须留意，那里的宾语是「我」，说的是读者理解作者。

## 罗素置于句子之前的 p ⊃ p

[5.5351，参 4.126、4.4611、6.54](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=143>)

> Hypothese

5.5351 谈到罗素用 p ⊃ p 表示「p 是一个命题」，把它放到某些句子前面，以确保填入的是命题。原文的理由有两层。若传入的连命题也不是，这个前提就已经取不到命题的用法。原来的句子对传入项所属的种类也有同样要求。以下把传入处缺解释的情形写清楚。

### 3170

概念与条件　[`hypothesisHasAnArgument`](../../PhilosophyLean/LanguageConstruction.lean#L7080) · [原书 5.5351](../Tractatus-lines.md#55351)

p ⊃ p 得不到解释恰在 p 得不到解释时。若 p 解释成 q，则这个前提解释成 q ⊃ q，且它是重言式。

~~~text
∀(I, A : 𝒰) (a : I → Option(A)) (p : Formula(I)) . (interpret(a,arrow(p,p)) = none ↔ interpret(a,p) = none) ∧ (∀(q : Formula(A)) . interpret(a,p) = some(q) ⟶ interpret(a,arrow(p,p)) = some(arrow(q,q)) ∧ Valid(arrow(q,q)))
~~~

**范围**　依 5.5351，当填入项根本没有取得命题的用法时，还谈不上用这个条件句的真假来判定它。

### 3171

推论　[`argumentAlreadyNeeded`](../../PhilosophyLean/LanguageConstruction.lean#L7095) · [原书 5.5351](../Tractatus-lines.md#55351)

若 p 中出现的每个字母也在较大的式子 r 中出现，且 p 取不到解释，那么添在前头的 p ⊃ p 和 r 本身都取不到解释。

~~~text
∀(I, A : 𝒰) (a : I → Option(A)) (p, r : Formula(I)) . (∀(i : I) . i ∈ letters(p) ⟶ i ∈ letters(r)) ⟶ interpret(a,p) = none ⟶ interpret(a,arrow(p,p)) = none ∧ interpret(a,r) = none
~~~

**范围**　把 p 当作成分写入原式，它所用的字母便也出现于原式。缺解释的那处会使两边都不成句。

### 3172

推论　[`hypothesisAndConclusion`](../../PhilosophyLean/LanguageConstruction.lean#L7105) · [原书 5.5351](../Tractatus-lines.md#55351)

若 p、r 各已解释成 q、s，把 p ⊃ p 作为前件写成 (p ⊃ p) ⊃ r，所得解释是 (q ⊃ q) ⊃ s。它同 s 的真值根据完全相同。

~~~text
∀(I, A : 𝒰) (a : I → Option(A)) (p, r : Formula(I)) (q, s : Formula(A)) . interpret(a,p) = some(q) ⟶ interpret(a,r) = some(s) ⟶ interpret(a,arrow(arrow(p,p),r)) = some(arrow(arrow(q,q),s)) ∧ (∀(w : A → 𝔹) . Ground(arrow(arrow(q,q),s),w) ↔ Ground(s,w))
~~~

**范围**　把所加假设当作蕴涵式的前件来读。此时前件本身在每一行上都真。

## 「有书」与形式概念

[4.126–4.1274，参 5.532、5.5351](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=119>)

> Es gibt Bücher

4.1272 以「有书」为例。书作谓词用。「有两个对象，它们……」中的「对象」则由变名 x、y 标出。「有一百个对象」和「一是一数」被原文列作无意义的貌似命题。以下先用谓词取真假的情形说明前两种用法，再看把整个取值域的大小当成同类事实会遇到的限制。

### 3173

例证　[`booksAsAPredicate`](../../PhilosophyLean/LanguageConstruction.lean#L7122) · [原书 4.1272](../Tractatus-lines.md#41272)

域中有一项时，让「是书」这个谓词的外延变化，则有书和没有书都有相应的赋值。

~~~text
∀(O : 𝒰) . Nonempty(O) ⟶ (∃(books : O → 𝔹) (x : O) . books(x) = true) ∧ (∃(books : O → 𝔹) . ¬(∃(x : O) . books(x) = true))
~~~

**范围**　「是书」可以对域中各项断定。4.1272 就用这句话举一个真正的概念词的用法。

### 3174

概念与条件　[`twoObjectsWhich`](../../PhilosophyLean/LanguageConstruction.lean#L7130) · [原书 4.1272](../Tractatus-lines.md#41272)

不同变名取不同值时，有两个对象满足所说条件，恰在有实例而没有一项是唯一的实例时。

~~~text
∀(O : 𝒰) (condition : O → Prop) . (∃(x, y : O) . x ≠ y ∧ condition(x) ∧ condition(y)) ↔ (∃(x : O) . condition(x)) ∧ ¬(∃(x : O) . Singles(condition,x))
~~~

**范围**　由两个变名承担「对象」一词的作用。这里的两个见证只要求至少两项，仍可有更多项。

### 3175

概念与条件　[`numberOfAllObjects`](../../PhilosophyLean/LanguageConstruction.lean#L7146) · [原书 4.1272](../Tractatus-lines.md#41272)

若对象域固定，就没有可真可假的句子，能把一百个位置同全域有双射作为自己的真值条件。

~~~text
∀(O, A : 𝒰) . ¬(∃(p : Formula(A)) . Bipolar(p) ∧ (∀(w : A → 𝔹) . Ground(p,w) ↔ (∃(name : Fin(100) → O) . (∀(i, j : Fin(100)) . name(i) = name(j) ⟶ i = j) ∧ (∀(x : O) . ∃(i : Fin(100)) . name(i) = x))))
~~~

**范围**　4.1272 称「有一百个对象」为貌似命题。这里用元语言写出全域的基数条件。它不会随域中事实的变化而变。

## 关于不可说的须沉默

[7，参 4.1211–4.1212、5.61、6.53–6.54](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>)

> muss man schweigen

第七条说，「对于不能说的，必须沉默。」把这句话同 6.53 的「只说能说的」相接，可以写出照这种方法所作的陈述的界限。「必须」出自原文。以下再以逻辑结构的显示和末了对阐明句的领会，说明这些界限。

### 3163

概念与条件　[`onlyWhatCanBeSaid`](../../PhilosophyLean/LanguageConstruction.lean#L438) · [原书 7](../Tractatus-lines.md#7)

若所断言的都限于能说的，那么凡没有能说的话涉及的事，也没有对它作出的断言。

~~~text
∀(Subject, Sentence : 𝒰) (about : Sentence → Subject → Prop) (sayable, asserted : Sentence → Prop) . (∀(s : Sentence) . asserted(s) ⟶ sayable(s)) ⟶ (∀(t : Subject) . ¬(∃(s : Sentence) . sayable(s) ∧ about(s,t)) ⟶ ¬(∃(s : Sentence) . asserted(s) ∧ about(s,t)))
~~~

**范围**　前提取自 6.53 的方法。对于照此方法说话的人，可得对所指的事保持沉默。要求这样做的语气取自第七条。

### 3176

概念与条件　[`thinkableAndSayable`](../../PhilosophyLean/LanguageConstruction.lean#L5037) · [原书 7](../Tractatus-lines.md#7)

若能说的内容都可思，所断言的都限于能说的，则无从断言一个不可思的内容。

~~~text
∀(Content, Sentence : 𝒰) (expresses : Sentence → Content → Prop) (sayable, asserted : Sentence → Prop) (thinkable : Content → Prop) . (∀(s : Sentence) (t : Content) . sayable(s) ⟶ expresses(s,t) ⟶ thinkable(t)) ⟶ (∀(s : Sentence) . asserted(s) ⟶ sayable(s)) ⟶ (∀(t : Content) . ¬thinkable(t) ⟶ ¬(∃(s : Sentence) . asserted(s) ∧ expresses(s,t)))
~~~

**范围**　沿 5.61 末句把可说与可思接起来。4.114 所说的划界要从可思的内部进行。

### 3177

例证　[`showingConsequence`](../../PhilosophyLean/LanguageConstruction.lean#L7168) · [原书 4.1212](../Tractatus-lines.md#41212)

p ⊃ q 是重言式，恰在 q 从 p 推出时。对给定的 p、q，不能再用一个可真可假的句子把这种后承关系成立作为自己的真值条件。

~~~text
∀(A : 𝒰) (p, q : Formula(A)) . (Valid(arrow(p,q)) ↔ Consequence(p ∷ [],q)) ∧ ¬(∃(r : Formula(A)) . Bipolar(r) ∧ (∀(w : A → 𝔹) . Ground(r,w) ↔ Consequence(p ∷ [],q)))
~~~

**范围**　取 4.1211 最后一例。这一关系从两式的结构显示，在表里要合看各行。后半句说的是把它当成一件偶然的事来报告。

### 3178

概念与条件　[`elucidationAtTheEnd`](../../PhilosophyLean/LanguageConstruction.lean#L7179) · [原书 6.54](../Tractatus-lines.md#654)

对于最后认出为 unsinnig 的话，若既不能把它读作可真可假的句子，也不能读作重言式或矛盾式，那么这种给定解释的真值函数语言中就没有式子能充当它的读法。

~~~text
∀(A : 𝒰) (reads : Formula(A) → Prop) . (∀(p : Formula(A)) . reads(p) ⟶ ¬Bipolar(p)) ⟶ (∀(p : Formula(A)) . reads(p) ⟶ ¬Valid(p) ∧ ¬Impossible(p)) ⟶ ¬(∃(p : Formula(A)) . reads(p))
~~~

**范围**　这里已经解释的式子都落在三类之内。前提保留 4.4611 的区分。那些话怎样在读者理解作者的过程中起阐明作用，须读 6.54 的梯子比喻。

## 罗素导言中的语言层次

[罗素导言，古腾堡重排本第 18–19 页，1922 年版第 22–23 页，参 4.121–4.1212、6.45、6.54](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=20>)

> hierarchy of languages

罗素说维特根斯坦竟能就不可说的说许多话。由形如 fx 的全部命题和 x 的一切可能值，他想到另一种语言或许能谈第一种语言的结构，层次也许无尽。他还设想作者会把原来的说法用于整个语言总体。以下以 4.1211 中 fa 和 ga 共用名称 a 为例，写出怎样在后一种语言里谈前一种的结构。

### 3180

概念与条件　[`namesInTwoPropositions`](../../PhilosophyLean/LanguageConstruction.lean#L7227) · [原书 4.1211](../Tractatus-lines.md#41211)

把各谓词的自变量位置填上名称。若一种填法在两处用同名，另一种用异名，就没有只用所得基本命题作成的真值函数能在每种填法和赋值下都报告这两处是否同名。

~~~text
∀(Predicate, Slot, Name : 𝒰) (i, j : Slot) (same, other : Slot → Name) . same(i) = same(j) ⟶ other(i) ≠ other(j) ⟶ ¬(∃(p : Formula(Predicate × Slot)) . ∀(fillName : Slot → Name) (w : Predicate × Name → 𝔹) . Ground(recode(putName(fillName),p),w) ↔ fillName(i) = fillName(j))
~~~

**范围**　原例 fa、ga 把 a 写了两次。把填法换掉，在全真赋值上各句的值仍相同。所比较的结构差别在写法上就看得见。

### 3181

概念与条件　[`languageForTheStructure`](../../PhilosophyLean/LanguageConstruction.lean#L7250) · [原书 4.1211](../Tractatus-lines.md#41211)

若名称可判等，扩充的语言有句子说出前一种语言两处所用的名称是否相同。嵌入后的每个原句都保留按原来填法所得的真值。

~~~text
∀(Predicate, Slot, Name : 𝒰) (inst : DecidableEq(Name)) (a : Slot → Name) (w : Predicate × Name → 𝔹) . (∀(i, j : Slot) . Ground(Formula.atom(inr(⟨i,j⟩)),readingAbove(a,w)) ↔ a(i) = a(j)) ∧ (∀(p : Formula(Predicate × Slot)) . eval(readingAbove(a,w),recode(inl,p)) = eval(w,recode(putName(a),p)))
~~~

**范围**　新的基本报告涉及前一种语言的两个位置，直接按写法解释。这是罗素所设想的一步。能否谈所有层次的总体，罗素自己也有保留。
