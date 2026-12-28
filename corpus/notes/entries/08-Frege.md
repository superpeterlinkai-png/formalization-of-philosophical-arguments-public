# 弗雷格　逐条核读

[著述与体系](../../systems/Frege.md) · [总目](../README.md) · [数据](../readings/08-Frege.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 从一个证明追到它的初始真理

[《算术基础》§§2–4，1884 年本第 2–5 页，参看 §12 第 17 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=27>)

> Zulässigkeit einer Definition

一个数式用过无数次，还可以查明它依赖哪些真理。弗雷格在 §3 先把获得判断内容的经过同断言的根据分开，再把证明一路追到底。若只遇到普遍的逻辑律与定义，还须将说明定义何以可立的命题也算进去，才可称这条真理为分析的。初始真理如有一条属于专门领域，先要看能否不用它另作证明。

### 1788

推论　[`logicalGroundsAreGeneral`](../../PhilosophyLean/FregeRussellBooks.lean#L61)

一路追到的根据若都是逻辑律，原证明已经是一份全凭一般律的证明。说这条真理是后天的，还得说它的每个证明都离不开个别事实，眼前这份证明就排除了这一点。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) . Analytic(S,p) ⟶ Apriori(S,p) ∧ ¬Aposteriori(S,p)
~~~

**范围**　这里把普遍的逻辑律、专门的一般律和关于特定对象的初始事实分开登记。定义若须说明其可用，也要追查说明所凭的根据。

**相关校读证明**　[Frege.fromInitialTruths](../companion/Frege.md#s1)

### 1789

概念与条件　[`factsIndispensable`](../../PhilosophyLean/FregeRussellBooks.lean#L77)

已有证明的判断，其每份证明都用到某个个别事实，当且仅当它找不到一份全凭一般律的证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) . Nonempty(ProofTree(S,p)) ⟶ (Aposteriori(S,p) ↔ ¬Apriori(S,p))
~~~

**范围**　分别对证明取用到的事实，所用的事实可以不同。§3 对没有断言根据的内容不作这种分类。由否定全称到指出一项所引事实用了经典逻辑。

**相关校读证明**　[Frege.factInTrace](../companion/Frege.md#s2) · [Frege.factsOnEachRoute](../companion/Frege.md#s3)

## 证明中用到定义的那一步

[§§3–4，第 4–5 页，参看 §6 第 8 页和 §90 第 102 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=27>)

> bis auf die Urwahrheiten zurückzuverfolgen

§6 所引的加法规定要求某一条件有解且解唯一。若这还要证明，§3 所说的追溯就得进入这份证明。这里按推理的末步将两支依据接起来，既能从整份证明找出它实际用到的初始真理，也能把某一项的进一步证明接回去。

### 1790

推论　[`traceInitialTruths`](../../PhilosophyLean/FregeRussellBooks.lean#L1641)

每份证明都能追到至少一项初始真理。凡追到的这类根据，都能在原先登记的初始真理中查到它属于哪一类。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) (t : ProofTree(S,p)) . (∃(q : P) . cited(t,q)) ∧ (∀(q : P) . cited(t,q) ⟶ (∃(k : Origin) . Calculus.initial(S,q) = some(k)))
~~~

**范围**　按末步归纳。演算只收已经逐步列全的有限证明。遇到一处有待说明的定义，同时查用来说明它可以成立的那一支。

### 1791

推论　[`groundThroughIntermediateClaims`](../../PhilosophyLean/FregeRussellBooks.lean#L1675)

若原判断能据一组中间判断证明，这一组的每项判断又都能据给定的真理证明，原判断也就能据这批真理证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (intermediate, bases : P → Prop) (p : P) . grounded(S,intermediate,p) ⟶ (∀(q : P) . intermediate(q) ⟶ grounded(S,bases,q)) ⟶ grounded(S,bases,p)
~~~

**范围**　先给出每个中间判断的证明，再在原证明实际用到它的地方接回。原来作为起点交来的判断至此可以再向下追一层。

### 1792

概念与条件　[`groundsOfDefinition`](../../PhilosophyLean/FregeRussellBooks.lean#L1686)

若末步用一项定义把展开式换成所要的判断，而且所用定义还须有一项证明，那么恰好在展开式和说明该定义可用的判断都能据指定的真理证明时，才有这样收尾的整份证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (body, warrant, p : P) (step : Calculus.introduces(S,body,warrant,p)) (bases : P → Prop) . (∃(t : ProofTree(S,body)) (u : ProofTree(S,warrant)) . restsOn(bases,ProofTree.define(step,t,u))) ↔ grounded(S,bases,body) ∧ grounded(S,bases,warrant)
~~~

**范围**　针对指定的末步。§6 要求说明所规定的和存在而且唯一，正给出了需要另证的内容。程序可以把几项所需条件合记为 warrant。

## 从二加二的写法找出移括号的一步

[§§5–6，第 6–8 页，参看《人类理智新论》IV.vii，A VI 6，第 413–414 页，埃尔德曼编本第 363 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=30>)

> Weglassen der Klammern

莱布尼茨先展开第二个二，再把前面的二和一换成三。到弗雷格重排的两行式子里，上行的两个一先结合，下行却已是二与一先结合。等量替换只能把我们分别带到这两行。两行的衔接用到结合律的一例，§6 随即考察格拉斯曼对加一这一步的规定。

### 1793

推论　[`leibnizStep`](../../PhilosophyLean/FregeRussellBooks.lean#L90)

按三条定义由一得到二、三、四，二加二等于四便与这一次移括号保值等价。

~~~text
∀(A : 𝒰[u]) (op : A → A → A) (one, two, three, four : A) . two = op(one, one) ⟶ three = op(two, one) ⟶ four = op(three, one) ⟶ (op(two, two) = four ↔ op(two, op(one, one)) = op(op(two, one), one))
~~~

**范围**　为看清替换所到之处，先只写一个有两个位置的运算。等号在 Lean 中已可用来替换，因而对应于引文中的公理。

### 1794

推论　[`fourByUnitStep`](../../PhilosophyLean/FregeRussellBooks.lean#L97)

若把一加到第二项上再作和，总同先作和再加一相等，取第一项为二、第二项为一，就补得二加二等于四。

~~~text
∀(A : 𝒰[u]) (add : A → A → A) (one, two, three, four : A) . two = add(one,one) ⟶ three = add(two,one) ⟶ four = add(three,one) ⟶ (∀(a, b : A) . add(a,add(b,one)) = add(add(a,b),one)) ⟶ add(two,two) = four
~~~

**范围**　此处用第 8 页以一收尾的等式。第 7 页还把它列为任意第三项的结合律的特例。

## 格拉斯曼给加法规定的条件

[§6，第 8 页及页下注，参看格拉斯曼《算术教科书》柏林 1861 年本第 7–17 条](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=31>)

> die Addition solle erklärt werden

§6 的引文用到正在解释的和。弗雷格让步说，可以将它读成对整个加法的规定，接着要求证明有且仅有一个和满足条件。他注明的是斯德丁 1860 年本第 4 页。这里先单取引文，再把所核柏林 1861 年本第 3 页第 8–9 条合列的式 (8)用上。两条推演都只取基本列的正向部分。两向都能前进的情形另见附证。

### 1795

推论　[`valuesFromUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L1723)

沿基本列正向从单位起编号，运算满足引文的递推条件，当且仅当对任意下标 a、b，和的下标 f(a,b) 等于 f(a,0) 加 b。

~~~text
∀(f : ℕ → ℕ → ℕ) . rightStep(f) ↔ (∀(a, b : ℕ) . f(a,b) = f(a,0) + b)
~~~

**范围**　下标 0 指正单位。固定左项 a，从 f(a,0) 向前逐步取后项。这里还未用式 (8) 去定这个起初的值。

**相关校读证明**　[Frege.translation](../companion/Frege.md#s4)

### 1796

推论　[`additionAdmission`](../../PhilosophyLean/FregeRussellBooks.lean#L1735)

以零为首项下标，若再规定右下标为零时，和的下标是左下标的后继，就恰有一个运算满足这条规定与前一条递推式。

~~~text
∃(f : ℕ → ℕ → ℕ) . (rightStep(f) ∧ (∀(a : ℕ) . f(a, 0) = a + 1)) ∧ (∀(g : ℕ → ℕ → ℕ) . rightStep(g) ⟶ (∀(a : ℕ) . g(a, 0) = a + 1) ⟶ g = f)
~~~

**范围**　取值为 a＋1＋b。固定 a 后按右下标 b 归纳，首项由所加条款给定，递推再定以后各项。

**相关校读证明**　[Frege.unitFixes](../companion/Frege.md#s5) · [Frege.bothDirections](../companion/Frege.md#s6) · [Frege.lineUnique](../companion/Frege.md#s7) · [Frege.addingNegativeUnit](../companion/Frege.md#s8)

## 钻孔中的观察和数列各项的形成

[§§9–10，第 13–17 页，尤见第 15–16 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=38>)

> Bohrloche

若先凭一般律证明数式，再从数式归纳同一条律，得另找数式的根据。何况数的共同性质有许多本来就待证。弗雷格说，钻孔中岩层各异，所测温度随深度有规则地上升，现有观察仍留下更深处的情形未定。这比方到第 16 页又折了回来。各数依次形成的方式恰恰给了人从形成规律着手证明的希望。

### 1797

例证　[`temperatureBelowObservedDepth`](../../PhilosophyLean/FregeRussellBooks.lean#L107)

测到第 d 处为止温度逐次升高，且还有比末次读数高的温度。能作出两份都吻合这段记录的温度表，一份到更深一处仍升高，另一份到那里不再升高。

~~~text
∀(T : 𝒰[u]) (warmer : T → T → Prop) (reading : ℕ → T) (d : ℕ) . (∀(t : T) . ¬warmer(t,t)) ⟶ (∀(i : ℕ) . i < d ⟶ warmer(reading(i + 1),reading(i))) ⟶ (∃(t : T) . warmer(t,reading(d))) ⟶ (∃(rise, level : ℕ → T) . (∀(i : ℕ) . i ≤ d ⟶ rise(i) = reading(i) ∧ level(i) = reading(i)) ∧ (∀(i : ℕ) . i ≤ d ⟶ warmer(rise(i + 1),rise(i))) ∧ ¬warmer(level(d + 1),level(d)))
~~~

**范围**　下标只记取样次序。只考察有规律上升中的逐次升高这一点。两种续写在下一处分别用所给的较高温度和原温度。

## 分析与综合，先天与后天

[§12，第 17 页，回读 §3 第 3–4 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=40>)

> analytisch aposteriori

§3 按一个判断究竟凭哪些初始真理才能证明来作区分。专门领域的一般律也能给出先天的证明，因而说一条真理是先天的，分析或综合仍待分辨。§12 排除分析而后天的情形。

### 1798

概念与条件　[`classesOfEstablishedTruth`](../../PhilosophyLean/FregeRussellBooks.lean#L1701)

一个已有证明的判断，或为分析且先天，或为综合且先天，或为综合且后天。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) . Nonempty(ProofTree(S,p)) ⟶ (Analytic(S,p) ∧ Apriori(S,p)) ∨ (Synthetic(S,p) ∧ Apriori(S,p)) ∨ (Synthetic(S,p) ∧ Aposteriori(S,p))
~~~

**范围**　若没有只凭逻辑律的证明，每份证明都用到领域特有的根据。再分能否全凭一般律证明，得后两项。这里按给定演算的所有证明来分。

## 感觉引起思考与证明所引的事实

[§11，第 17 页，参看 §17 第 23 页和 §77 第 90–91 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=40>)

> ohne die Sinne

弗雷格在 §11 引莱布尼茨谈感觉促人想到算术真理。到 §77，他把这层分别用到一的定义。要想到这一定义，可能先有感官知觉。证明一紧接在零之后时，列入推理的是零落在「等于零」下以及去掉零后没有对象再落在这个概念下。

### 1799

推论　[`occasionsOutsideTheProof`](../../PhilosophyLean/FregeRussellBooks.lean#L7716)

把曾引人想到这条真理的观察写成报告。若这些报告都是个别事实，且该判断可由一般律证得，便能找到一份没有把这些报告用作初始根据的证明。

~~~text
∀(P : 𝒰) (S : Calculus(P)) (p : P) (report : P → Prop) . (∀(q : P) . report(q) ⟶ Calculus.initial(S,q) = some(Origin.fact)) ⟶ Apriori(S,p) ⟶ (∃(t : ProofTree(S,p)) . restsOn(λ(q : P) . ¬report(q),t))
~~~

**范围**　在证明里查的是是否把相应的判断当作初始根据。发现时的感觉经历本身不在判断之列。

## 几何中一点的代表作用与数的特性

[§§12–13，第 18–20 页，参看 §10 第 14–15 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=43>)

> Vertreter ihrer ganzen Gattung

§13 说，就点本身看，每一点都能代表这一类。对于数，哪些地方能由某个数代表别的数，还须顾及数的特性。这里先限定观察点本身用到的标志，再回看 §10 所引莱布尼茨的例子，三和六同属三角数，却在分成相等两部分这一点上相异。

### 1800

概念与条件　[`propertiesOfAnArbitraryPoint`](../../PhilosophyLean/FregeRussellBooks.lean#L7729)

设所取各项标志在这一点和任一点上都相合。反复用「且」「或」合成的标志适合此点，当且仅当它适合所有点。

~~~text
∀(A, I : 𝒰) (mark : I → A → Prop) (x : A) . (∀(i : I) (y : A) . mark(i,x) ↔ mark(i,y)) ⟶ (∀(m : Marks(I)) . satisfies(mark,x,m) ↔ (∀(y : A) . satisfies(mark,y,m)))
~~~

**范围**　所取标志须关乎点本身。这里借 §88 及页下注所说的组合方式，说明在这类有限的描述中可怎样从一点推广。

### 1801

例证　[`triangularThreeAndSix`](../../PhilosophyLean/FregeRussellBooks.lean#L7738)

三是一与二的和，六是一、二、三的和。六能写作两个相同自然数的和，三不能。

~~~text
3 = 1 + 2 ∧ 6 = 1 + 2 + 3 ∧ (∃(n : ℕ) . 6 = n + n) ∧ ¬(∃(n : ℕ) . 3 = n + n)
~~~

**范围**　§10 引文相继列出等分和三角数。合看这两条，三和六的相似处只及于前两式，等分时各有自己的情形。

## 改取几何公理的反面而继续推演

[§14，第 20–21 页，参看 §87 第 99 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=44>)

> Gebiet des Zählbaren

在想象中仍可直观的东西受几何公理约束。弗雷格以四维空间和正曲率空间为例，说概念思维可以改取某条公理的反面，推下去而不自相矛盾。他据此主张几何公理独立。谈到算术，他从一切可思者都可计数，推想数律同思维律关系极密。到 §87，他仍把算术的分析性说成已经取得可信性的意见。

### 1802

推论　[`independenceOfAGeometricAxiom`](../../PhilosophyLean/FregeRussellBooks.lean#L7746)

若有一种解释使逻辑律和所余公理都真，使各推理步保真，却使所考察的那条几何公理为假，就不能用逻辑律和所余公理证明这一条。

~~~text
∀(P : 𝒰) (S : Calculus(P)) (other, v : P → Prop) (p : P) . (∀(q : P) . Calculus.initial(S,q) = some(Origin.logic) ⟶ v(q)) ⟶ (∀(a, b, q : P) . Calculus.introduces(S,a,b,q) ⟶ v(a) ⟶ v(b) ⟶ v(q)) ⟶ (∀(a, b, q : P) . Calculus.combines(S,a,b,q) ⟶ v(a) ⟶ v(b) ⟶ v(q)) ⟶ (∀(q : P) . other(q) ⟶ v(q)) ⟶ ¬v(p) ⟶ ¬grounded(S,λ(q : P) . Calculus.initial(S,q) = some(Origin.logic) ∨ other(q),p)
~~~

**范围**　将「可取反面而不陷入矛盾」具体写成给出这样一种解释的条件。这里证明的是有了这种解释后排除推导的一步。

## 同一内容换了记号

[§§16–17，第 22–24 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=46>)

> etwas Besonderes hinein

合乎逻辑的推理可以用别的记号表示同一内容。弗雷格接着指出，具体使用数式时常会想到某种特别的东西，到另一场合想的又不同。下式只写换记号仍保留原解的情形。水量和事件的不同应用见 §9。

### 1803

推论　[`changeTruth`](../../PhilosophyLean/FregeRussellBooks.lean#L7769)

先替换两类名称再解释，与把名称的替换分别合入解释后去读原句，真值相同。

~~~text
∀(A, B, N, X, Y : 𝒰) (g : A → X) (h : N → Y) (u : X → B) (v : Y → B) (p : Sentence(A, N)) . truth(u, v, change(g, h, p)) ↔ truth(u ∘ g, v ∘ h, p)
~~~

**范围**　这里只取等式、矛盾与条件式。两类名称都按换名后的对应解释来读。

## 把观察所得一直作为条件带下去

[§17，第 23–24 页，参看《概念文字》§§14–15](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=46>)

> Die Beobachtung hätte dann zuletzt zu entscheiden

本可从观察所得直接往下推的地方，先把它的内容当作条件，推到在这些条件下便有此结果的总命题。以后每逢确认这些条件成立，都能直接断定结果。这里先说明条件全满足时原推演保真，再用 1879 年的条件式演算写出保留前件和最终分离这两步。

### 1804

推论　[`factsAsConditions`](../../PhilosophyLean/FregeRussellBooks.lean#L1770)

解释使逻辑律为真，也使推理保真。若证明实际用到的非逻辑根据都在这种解释下成立，结论也就成立。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (v : P → Prop) (p : P) (t : ProofTree(S,p)) . (∀(q : P) . Calculus.initial(S,q) = some(Origin.logic) ⟶ v(q)) ⟶ (∀(a, b, q : P) . Calculus.introduces(S,a,b,q) ⟶ v(a) ⟶ v(b) ⟶ v(q)) ⟶ (∀(a, b, q : P) . Calculus.combines(S,a,b,q) ⟶ v(a) ⟶ v(b) ⟶ v(q)) ⟶ (∀(q : P) . cited(t,q) ⟶ Calculus.initial(S,q) ≠ some(Origin.logic) ⟶ v(q)) ⟶ v(p)
~~~

**范围**　这里将尚未还原的专门律和个别事实一起列作条件。归纳到引入定义时，定义可用的根据也要查到。

### 1805

推论　[`proofUnderACondition`](../../PhilosophyLean/FregeRussellBooks.lean#L9816)

把未决的条件合写为 h。逻辑初始真理已有证明，每条过渡都已写成可证的条件式，其他所引的根据都能从 h 推出，就能证明「若 h 则结论」。再给出 h 的证明就能分离出结论。

~~~text
∀(S : Calculus(Prop)) (h, p : Prop) (t : ProofTree(S,p)) . (∀(q : Prop) . Calculus.initial(S,q) = some(Origin.logic) ⟶ D(q)) ⟶ (∀(a, b, q : Prop) . Calculus.introduces(S,a,b,q) ∨ Calculus.combines(S,a,b,q) ⟶ D(a ⟶ b ⟶ q)) ⟶ (∀(q : Prop) . cited(t,q) ⟶ Calculus.initial(S,q) ≠ some(Origin.logic) ⟶ D(h ⟶ q)) ⟶ D(h ⟶ p) ∧ (D(h) ⟶ D(p))
~~~

**范围**　这是借《概念文字》作的推演。每一步包括定义引入都须先有相应的条件式证明，h 须足以推出所需的各项观察判断。

### 1806

辅助引理　[`commonAntecedent`](../../PhilosophyLean/FregeRussellBooks.lean#L9808)

从 a 和 b 可得 p，又能在同一条件 h 下分别推出 a 与 b，在演算里即可推出「若 h 则 p」。

~~~text
∀(a, b, p, h : Prop) . D(a ⟶ b ⟶ p) ⟶ D(h ⟶ a) ⟶ D(h ⟶ b) ⟶ D(h ⟶ p)
~~~

**范围**　先借式 5 把前件 h 接到含 a 的一支，再借式 2 使用「若 h 则 b」。这是上一条合并两支时用的推演。

## 一包纸牌数作两副

[§§21–23，第 27–30 页，参看 §46](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=51>)

> einen Pack Spielkarten

只把那包纸牌递过去，还欠「张」「副」或斯卡特牌的计分单位等用语。先得说定怎样算完整的一副，才会发现手里这包牌或许是两副。这里照第 29 页的说法把两个已分出的整副合看为一包，再数各副。两个说法所及的牌一张也没有增减。

### 1807

例证　[`packAndCompleteGames`](../../PhilosophyLean/FregeRussellBooks.lean#L354)

把两副不同的牌合成一包。一张牌在这两副中的某一副里，恰好就是它在这包牌里。数那两副所得的数外延同数这一包所得的数外延相异。

~~~text
∀(A : 𝒰[u]) (first, second : A → Prop) . first ≠ second ⟶ (∀(x : A) . (∃(game : A → Prop) . (game = first ∨ game = second) ∧ game(x)) ↔ first(x) ∨ second(x)) ∧ numberExtension(λ(game : A → Prop) . game = first ∨ game = second) ≠ numberExtension(λ(pack : A → Prop) . pack = (λ(x : A) . first(x) ∨ second(x)))
~~~

**范围**　以概念表示一副牌，以两副的并表示这一包。两副牌都已分好，证明只须它们有别。

## 欧几里得的等倍数与牛顿所说的比

[§§18–19，第 24–26 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=48>)

> Verhältnisszahl von Längen

从一逐次加一可以定义各个数，但从这些定义推出数式还得用一般律。§18 因此转入数的一般概念。§19 引牛顿用量对同类单位量的抽象比来解释数。弗雷格注意到，欧几里得说明两比相等时所用的「等倍数」又把数的相等带了回来。即便另有途径说明比相等，日常计数和算方程有几个根也还须同这一定义接上。

### 1808

推论　[`integralTest`](../../PhilosophyLean/FregeRussellBooks.lean#L2215)

取正单位 u、v，量分别是它们的 n 倍、p 倍，n 为正。对每对正整数 m、k，比较 m 倍的量是否等于 k 倍单位。两边这些比较结果都相合，当且仅当 n＝p。

~~~text
∀(n, p, u, v : ℕ) . 0 < n ⟶ 0 < u ⟶ 0 < v ⟶ (equalTests(n · u, u, p · v, v) ↔ n = p)
~~~

**范围**　从 m＝1、k＝n 的一项就能推出所求相等。这里只取自然数整倍及比较中的相等一支。用来作比较的倍数已经以自然数表示。

## 同一对象设定一次、两次、三次

[§20，第 26–27 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=49>)

> Einfachheit des Begriffes der Setzung

汉克尔以设定这一概念本身的单纯性，说明把同一对象思考或设定一次、两次、三次的意思不能定义。弗雷格把重音放回「一次、两次、三次」。即使设定本身不能定义，仍可考察它发生的次数。以下把所设对象固定，按 §76 的办法从三次中取去一次，再从两次中取去一次。

### 1809

例证　[`repetitionsOfOneObject`](../../PhilosophyLean/FregeRussellBooks.lean#L2230)

把对同一对象的三次设定分别记作 a、b、c。前两次的数紧接在只数 a 所得的数后，三次的数又紧接在前两次的数后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (a, b, c : A) . a ≠ b ⟶ a ≠ c ⟶ b ≠ c ⟶ Counting.Next(C,Counting.count(C,λ(i : A) . i = a),Counting.count(C,λ(i : A) . i = a ∨ i = b)) ∧ Counting.Next(C,Counting.count(C,λ(i : A) . i = a ∨ i = b),Counting.count(C,λ(i : A) . i = a ∨ i = b ∨ i = c))
~~~

**范围**　a、b、c 指各次活动，所设的对象始终不变。依次去掉 c、b，余下的概念正好各少收一次。

## 一双靴与两只靴

[§25，第 32–33 页，参看 §§22–23](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=56>)

> Ein Paar Stiefel

第 33 页说，一双靴与两只靴可以是同一可见可触的现象。说「只」时数左靴和右靴，说「双」时把两只共成的一双列作一项。前一例所用的按组计数，在这里可以逐一指出两种说法各数到的东西。

### 1810

例证　[`bootsAndPair`](../../PhilosophyLean/FregeRussellBooks.lean#L2254)

左靴和右靴各作一项，同这双靴作一项，所及都是这两只靴。数各只所得的数外延与数这一双所得的数外延相异。

~~~text
∀(A : 𝒰[u]) (left, right : A) . left ≠ right ⟶ (∀(x : A) . (∃(boot : A → Prop) . (boot = (λ(y : A) . y = left) ∨ boot = (λ(y : A) . y = right)) ∧ boot(x)) ↔ x = left ∨ x = right) ∧ numberExtension(λ(boot : A → Prop) . boot = (λ(y : A) . y = left) ∨ boot = (λ(y : A) . y = right)) ≠ numberExtension(λ(pair : A → Prop) . pair = (λ(y : A) . y = left ∨ y = right))
~~~

**范围**　为了在同一层上比较按只与按双，左靴、右靴各用只收该靴的概念表示。两概念在左靴上已有不同。

## 记号的数与推理格的数

[§24，第 31–32 页，回读 §§68–73](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=55>)

> Zahl der Zeichen

弗雷格说至多看见写下的推理格记号。即使说出「记号有四个」，也还得说明记号的数同推理格的数相等。书中以「推理格有四个」作例句。下面将所需的一一配对写明，先看怎样转移「有四个」这一断言，再把用于指称的函数写成这样的配对。

### 1811

推论　[`fourFiguresAndTheirSigns`](../../PhilosophyLean/FregeRussellBooks.lean#L2268)

给出记号与推理格的一一配对，记号能一一列入四个位置，当且仅当推理格也能一一列入这四个位置。

~~~text
∀(Sign, Figure : 𝒰) . Nonempty(Matching(Sign,Figure)) ⟶ (Nonempty(Matching(Sign,Fin(4))) ↔ Nonempty(Matching(Figure,Fin(4))))
~~~

**范围**　「四」来自例句。正向把指称配对倒过来，再接到记号的编号上。反向按原方向接到推理格的编号上。

### 1812

推论　[`countThroughSigns`](../../PhilosophyLean/FregeRussellBooks.lean#L2278)

每个合条件的记号各指一个合条件的对象。异号异指且没有漏指，就有这两类事物的数相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F, G : A → Prop) (name : Subtype(F) → Subtype(G)) . (∀(i, j : Subtype(F)) . name(i) = name(j) ⟶ i = j) ⟶ (∀(y : Subtype(G)) . ∃(i : Subtype(F)) . name(i) = y) ⟶ count(C, F) = count(C, G)
~~~

**范围**　用所给指称函数的图作一一配对，再按等数判准得到数相等。

## 点与平面的对偶和几何判断

[§26，第 34–36 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=58>)

> von vier Punkten in einer Ebene

§26 以地轴、赤道谈客观性，又设想只直观射影关系的两个理性存在者。一个直观为点的，在另一个那里显为平面。前者所见的连线对应后者所见的交线。他们能在几何命题上意见相合。以下取原文「四点在同一平面上」这一项，逐个转写关联。

### 1813

推论　[`coplanarityAndConcurrentPlanes`](../../PhilosophyLean/FregeRussellBooks.lean#L2285)

若点在面上的关联经点面互换仍成立且可还原，每个对偶点又都来自某个平面，那么四点共面，当且仅当相应的四个平面共点。

~~~text
∀(Point, Plane, OtherPoint, OtherPlane : 𝒰[u]) (on : Point → Plane → Prop) (lies : OtherPoint → OtherPlane → Prop) (asPlane : Point → OtherPlane) (asPoint : Plane → OtherPoint) . (∀(x : Point) (s : Plane) . on(x,s) ↔ lies(asPoint(s),asPlane(x))) ⟶ (∀(y : OtherPoint) . ∃(s : Plane) . asPoint(s) = y) ⟶ (∀(a, b, c, d : Point) . (∃(s : Plane) . on(a,s) ∧ on(b,s) ∧ on(c,s) ∧ on(d,s)) ↔ (∃(y : OtherPoint) . lies(y,asPlane(a)) ∧ lies(y,asPlane(b)) ∧ lies(y,asPlane(c)) ∧ lies(y,asPlane(d))))
~~~

**范围**　从共同平面得到共同点只用正向转写。从共同点返回，先须找出同它相应的平面。

## 我的二、你的二和各自的表象

[§27，第 36–38 页及注，参看 §§92–93](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=60>)

> Die Vorstellung eines Andern

若二就是表象，弗雷格说，别人的表象已经因属于别人而有别，因而会有许许多个「二」。这一步可以从「我的」「你的」逐项追到表象有别。再将各自的表象同所想到的数分写，便能看清，数的同一所凭的是等数关系，原先分辨表象的理由仍然在。

### 1814

推论　[`imagesOfTheSameNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L2303)

两个表象分属不同的人，它们就是不同的表象。若借它们想到的分别是两个等数概念的数，则所想的数相同。

~~~text
∀(A, Person, Image : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (F, G : A → Prop) (owner : Image → Person) (meant : Image → B) (mine, yours : Image) . owner(mine) ≠ owner(yours) ⟶ meant(mine) = Counting.count(C,F) ⟶ meant(yours) = Counting.count(C,G) ⟶ Equinumerous(F,G) ⟶ mine ≠ yours ∧ meant(mine) = meant(yours)
~~~

**范围**　先按 §27 的说法以所属的人区分表象，再用 §§68–73 的配对说明数相同。所表之数在此已另行给定。

## 用「多」来说明数会略去零和一

[§28，第 38–39 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=61>)

> die Zahlen 0 und 1

用 Menge、Vielheit 或 Mehrheit 解释数，若把这些字理解为复多，零和一便被排除。第 39 页又指出即使给三颗星、三个指头、七颗星各起个名字，也得能在用语中分辨数这一成分。以下就复多这一读法，把所排除的情形算清楚。

### 1815

推论　[`plurality`](../../PhilosophyLean/FregeRussellBooks.lean#L2312)

指定一个单项概念代表一。概念下至少有两项相异，恰好当它的数既非零又非一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (F : A → Prop) . (∃(x, y : A) . F(x) ∧ F(y) ∧ x ≠ y) ↔ count(C, F) ≠ zero(C) ∧ count(C, F) ≠ count(C, λ(i : A) . i = a)
~~~

**范围**　正向分别排除空和只有一项。反向先由非空取出一项，若再没有异于它的一项就得到一。两步都可直接使用 §§75–78 的判准。

## 「梭伦有智慧」与「梭伦是一个」

[§§29–30，第 39–41 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=63>)

> ein Weiser

可以从「梭伦有智慧」和「泰勒斯有智慧」说到「梭伦和泰勒斯有智慧」。若拿「一」当作同样加在每一物上的性质，这种合说到「梭伦和泰勒斯是一」就出了问题。把两个单项概念合看，数恰在这里发生改变。§30 再看把「一」解释为理智的一次活动，解释语中已经重见这个「一」。

### 1816

例证　[`distributiveFails`](../../PhilosophyLean/FregeRussellBooks.lean#L2357)

各只收一人的概念都有相同的数，兼收梭伦和泰勒斯的概念却另有其数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (s, t : A) . s ≠ t ⟶ (∀(x : A) . count(C, λ(y : A) . y = x) = count(C, λ(y : A) . y = s)) ∧ count(C, λ(y : A) . y = s ∨ y = t) ≠ count(C, λ(y : A) . y = s)
~~~

**范围**　s、t 分别取梭伦、泰勒斯，只须二人相异。式中还把单项概念推广到任一对象。

## 狗被一只大狗咬和追一只猫

[§§31–32，第 41–43 页，回读 §29](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=65>)

> viele Hunde

狗要抵御一只狗还是许多只狗，行为可以不同。弗雷格在 §31 随后特意换了情形，狗被一只较大的狗咬，又去追一只猫。他怀疑狗是否意识到这里共有的「一」。沿着他的例子，可以把这个共同点写成两个概念各只有一项。§32 所说地球有一颗月亮，同样须数落在所说概念之下的对象。

### 1817

例证　[`oneDogAndOneCat`](../../PhilosophyLean/FregeRussellBooks.lean#L7790)

咬它的只有那只大狗，它追的只有那只猫。两个概念有别，各可说有一项，两边能一一配对。

~~~text
∀(Animal : 𝒰) (bites, chased : Animal → Prop) (dog, cat : Animal) . dog ≠ cat ⟶ (∀(x : Animal) . bites(x) ↔ x = dog) ⟶ (∀(x : Animal) . chased(x) ↔ x = cat) ⟶ bites ≠ chased ∧ says(1,bites) ∧ says(1,chased) ∧ Equinumerous(bites,chased)
~~~

**范围**　只就这两个场合说，给出共有的数量规定。狗能否意识到这个共同点，原书的措辞是「在我看来不大可能」。

### 1818

反例　[`noIndividualTest`](../../PhilosophyLean/FregeRussellBooks.lean#L2383)

有两个相异对象时，没有一项个体性质能使每个非空概念恰在各项都具有此性质时数为一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ ¬(∃(P : A → Prop) . ∀(F : A → Prop) . (∃(x : A) . F(x)) ⟶ (count(C, F) = count(C, λ(x : A) . x = a) ↔ (∀(x : A) . F(x) ⟶ P(x))))
~~~

**范围**　§29 的合说可写成全称判断。每个对象单独来数都得一，所求性质就得适合每个对象。合数两项时，这项性质仍各自适合，数目却已经变了。

## 一天能分成二十四小时

[§33，第 43–44 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=67>)

> wieviel Stunden haben 3 Tage

若把单位说成须当作不可分的东西，运算时却有非用到它的组成不可的情形。弗雷格出的题是一天有二十四小时，三天有多少小时。把日号和日内的时号一并记下，就能逐一数出三天的小时。

### 1819

例证　[`wholeDays`](../../PhilosophyLean/FregeRussellBooks.lean#L2397)

三种日号各配二十四个时号，所得各对同七十二个连续位置一一相配。

~~~text
Nonempty(Matching(Fin(3) × Fin(24), Fin(72)))
~~~

**范围**　从零起编号。日号乘二十四再加时号给出连续编号，以商和余数找回日期和时刻。

## 略去毛色所得的猫概念

[§§34–35，第 44–46 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=68>)

> weissen und einer schwarzen Katze

按托梅的说法在考察个体时抽去彼此相异的标志，弗雷格说，这样可以得到一个共同概念。白猫和黑猫都在「猫」这个概念之下，各自的毛色依旧，猫也仍然有别。到下一页他说「只得一个」，所指正是抽象得到的概念。

### 1820

例证　[`whiteAndBlackCat`](../../PhilosophyLean/FregeRussellBooks.lean#L2413)

p 是白猫，q 是黑猫且没有 p 的白色。两猫有别。只数这里两只归在「猫」下的对象，所得的数紧接在单数 p 所得的数之后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (cat, white, black : A → Prop) (p, q : A) . cat(p) ⟶ cat(q) ⟶ white(p) ⟶ black(q) ⟶ (black(q) ⟶ ¬white(q)) ⟶ p ≠ q ∧ Counting.Next(C,Counting.count(C,λ(x : A) . x = p),Counting.count(C,λ(x : A) . cat(x) ∧ (x = p ∨ x = q)))
~~~

**范围**　由实例的毛色差别得 p 与 q 相异。再用 §76，去掉 q 后所收恰为 p。这里没有把「猫」的全部实例限作两只。

## 重复写一与再次指称同一对象

[§§36–39，第 46–51 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=71>)

> Wiederholung der Idee einer Einheit

杰文斯给各个一添撇号。弗雷格指出，若单凭书写位置不同便要算作异指，就连「一等于一」也无法照常使用。§37 转引洛克和莱布尼茨谈反复与结合，到 §38 以「一和一和一」说明，列举同一对象多次时，若只看列到的对象，所列仍只有一项。

### 1821

概念与条件　[`oneNamedThreeTimes`](../../PhilosophyLean/FregeRussellBooks.lean#L2432)

把三处所指列在一起，所得的数同只列第一处相等，当且仅当三处都指同一个对象。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (x, y, z : A) . Counting.count(C,λ(a : A) . a = x ∨ a = y ∨ a = z) = Counting.count(C,λ(a : A) . a = x) ↔ x = y ∧ y = z
~~~

**范围**　在 §38 所举的「一和一和一」中三处都指一，正适用这一结果。第 50 页「一加一加一等于三」里的加号另有用法。

### 1822

推论　[`coalescence`](../../PhilosophyLean/FregeRussellBooks.lean#L2958)

任给一族名称并选定其中一名，所指全体数为一恰当各名都与它同指。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (I : 𝒰[v]) (name : I → A) (i : I) . count(C, λ(x : A) . ∃(j : I) . name(j) = x) = count(C, λ(x : A) . x = name(i)) ↔ (∀(j : I) . name(j) = name(i))
~~~

**范围**　选定一项给出非空的保证。对任一位置取其所指，同指定位置的所指相比较，便从上一条的三项推广到一般情形。

## 带撇号的一与三个根的数值

[§38，第 49–50 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=72>)

> Was würde aber das Ergebniss

从带一、二、三撇的三项中删去后两项，余下第一项。若改用四撇和五撇，原来三项里找不到它们。弗雷格借此说明把各个一解释为各个所数对象会怎样改变减法。再看他的第二个例子，某方程的三个根分别是二、五、四。若三个带撇号的一就分别指这三个根，原来的加式便得照根值来算。

### 1823

反例　[`removalNotSubtraction`](../../PhilosophyLean/FregeRussellBooks.lean#L3027)

只给两份无重复表的项数，不能总由这两个数算出从第一表删去第二表所列对象后的项数。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . ¬(∃(op : B → B → B) . ∀(xs, ys : List(ℕ)) . once(xs) ⟶ once(ys) ⟶ op(count(C, entries(xs)), count(C, entries(ys))) = count(C, λ(i : ℕ) . entries(xs, i) ∧ ¬entries(ys, i)))
~~~

**范围**　用自然数标出撇号数。从［1，2，3］删［2，3］只留一项，删［4，5］三项全留。两张删除表等数，删后的表却不等数。

### 1824

例证　[`threeRootsAndEleven`](../../PhilosophyLean/FregeRussellBooks.lean#L3048)

二、五、四同一、二、三这三个位置等数。把根值相加得十一，同三个一相加所得的数不等。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ,B)) . Counting.count(C,entries(2 ∷ 5 ∷ 4 ∷ [])) = Counting.count(C,entries(1 ∷ 2 ∷ 3 ∷ [])) ∧ 2 + 5 + 4 = 11 ∧ 2 + 5 + 4 ≠ 1 + 1 + 1
~~~

**范围**　原文把三根列作二、五、四。前项查这张无重复表有几项，后两项算原文按杰文斯的读法写出来的加式。

## 两次相隔的长短和计数

[§§40–41，第 51–54 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=76>)

> ein psychologisches Erforderniss

第 52 页引杰文斯的三枚钱币，逐一数和一同看，钱币还是三枚。若相继的只是计数活动，就须先能分辨所数各项。弗雷格进而说时间是计数的心理要求，又列出时间间隔的长短、相等和不等。这样的关系可变，同样多的时点仍可彼此配对。

### 1825

例证　[`intervalFree`](../../PhilosophyLean/FregeRussellBooks.lean#L3056)

把起点同任一较晚的时点配成一对。换用另一个较晚的时点，所得的数相等。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) (i, j : ℕ) . count(C, entries(0 ∷ (i + 1) ∷ [])) = count(C, entries(0 ∷ (j + 1) ∷ []))
~~~

**范围**　起点记零，两个正位置各写成后继，保证每张表都无重复。这里只取可按自然数标出的间隔。

## 施罗德的划记和加号

[§§42–43，第 54–55 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=78>)

> mit einem Strich

施罗德让注意力逐次转到每个单位，各用一划「1」表示。连写 111 会被读成一百一十一，因而在其中加上加号。弗雷格指出，在这里加号先只作连接，知道「有多少个单位」也已经是写出记号的前提。划记能保存这项计数结果，正好要用到一物一划。

### 1826

反例　[`unfaithfulStrokes`](../../PhilosophyLean/FregeRussellBooks.lean#L3061)

写两次 a 与先写 a 后写异于 a 的 b，记录一样长，记到的不同对象却不一样多。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a, b : A) . a ≠ b ⟶ len(a ∷ a ∷ []) = len(a ∷ b ∷ []) ∧ count(C, entries(a ∷ a ∷ [])) ≠ count(C, entries(a ∷ b ∷ []))
~~~

**范围**　施罗德说对每个单位各记一次。这里把第一张表的 a 重记一次，看这一条件在什么地方起作用。

### 1827

推论　[`readWriting`](../../PhilosophyLean/FregeRussellBooks.lean#L3085)

将 n 写成 n 个「1」彼此以「＋」隔开的串，再读其中「1」的个数，总得回 n。

~~~text
∀(n : ℕ) . readOnes(writing(n)) = n
~~~

**范围**　照第 55 页 §43 末句，零就什么都不写。读到「1」才进一，连接号只把两划隔开。

### 1828

推论　[`sameWriting`](../../PhilosophyLean/FregeRussellBooks.lean#L3093)

两表各自无重复，依各自长度写出的记号相同，当且仅当表里列到的对象一样多。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (xs, ys : List(A)) . once(xs) ⟶ once(ys) ⟶ (writing(len(xs)) = writing(len(ys)) ↔ count(C, entries(xs)) = count(C, entries(ys)))
~~~

**范围**　从相同记号可以读回相同长度。用每项只记一次的条件，再将表长换成所记对象的数。

## 逐项记下已数过的对象

[§44，第 55–57 页，回读 §43](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=79>)

> Unterschiede gleichzeitig

杰文斯主张撇开差异的性质，保留差异的存在。弗雷格说，若在合成整体前就抽去各项有别的性质，便无从分辨各项。杰文斯似乎主张等合成整体以后再作抽象。弗雷格举一万为例，说我们无法同时把握并记住这么多差异。在时间中逐项计数，所做的是确定数目。下面的算法把已数过的对象记在表中，仍须能认出某项已经记过。

### 1829

辅助引理　[`recordTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7815)

能判定相等时，从表尾起逐项登记，遇到已有的项就略过，所得表无重复且所收对象不变。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (l : List(A)) . once(record(l)) ∧ entries(record(l)) = entries(l)
~~~

**范围**　按这个方向操作，实际保留原表中每个对象的最后一次出现。可查前面记录和可判同是这项补演的条件。

### 1830

推论　[`recordLength`](../../PhilosophyLean/FregeRussellBooks.lean#L7831)

给定两份能逐项判同的有限表，各自略去重记的项以后，长度相同恰好表示两表原先所列的对象等数。

~~~text
∀(A, B : 𝒰) (inst : DecidableEq(A)) (K : Counting(A, B)) (l, k : List(A)) . len(record(l)) = len(record(k)) ↔ count(K, entries(l)) = count(K, entries(k))
~~~

**范围**　先把每表所收的对象原样保留下来，再用无重复表的计数结果。

## 「地球有两极」与「北极不同于南极」

[§44，第 56–57 页，参看 §§45–46](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=79>)

> die Erde hat zwei Pole

若把杰文斯所谓差异的空形式试读为「a 异于 b」，「地球有两极」便要与「北极不同于南极」同义。弗雷格说这两句可以分开成立。要把两项的差异用于计数，还须说它们同在所数概念下并列尽其项。到一千项时，要逐对写出差异还会得到许多判断。到零和一时，甚至没有一对可写。

### 1831

推论　[`poles`](../../PhilosophyLean/FregeRussellBooks.lean#L3104)

已知北、南二极不同，又都在所数概念下，这一概念同这对对象等数，当且仅当每一项都等于所给的二极之一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) (n, s : A) . F(n) ⟶ F(s) ⟶ n ≠ s ⟶ (count(C, F) = count(C, entries(n ∷ s ∷ [])) ↔ (∀(x : A) . F(x) ⟶ x = n ∨ x = s))
~~~

**范围**　式中 n、s 分别标出指定对象。由数相等推出列尽时，先删去 n，凭前驱唯一性得余下的数是一，再用 oneIff 确认余项全是 s。

### 1832

例证　[`poleCountermodels`](../../PhilosophyLean/FregeRussellBooks.lean#L3152)

F 收着两名所指的相异对象，还可收别项。F 恰有两项，若只说两名所指都在其中，两个名称也可只指到同一项。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ, B)) . (∃(F : ℕ → Prop) (n, s : ℕ) . F(n) ∧ F(s) ∧ n ≠ s ∧ count(C, F) ≠ count(C, entries(0 ∷ 1 ∷ []))) ∧ (∃(F : ℕ → Prop) (n, s : ℕ) . F(n) ∧ F(s) ∧ n = s ∧ count(C, F) = count(C, entries(0 ∷ 1 ∷ [])))
~~~

**范围**　原文在此让 a、b 未定。补演取自然数作对象，比较两句的逻辑形式。若北极、南极两名已按方位定指，须把这项根据另算进去。

### 1833

辅助引理　[`pairFormula`](../../PhilosophyLean/FregeRussellBooks.lean#L3142)

n＋1 项逐对比较，每一无序对只列一次，所得判断总数的两倍等于 (n＋1)n。

~~~text
∀(n : ℕ) . 2 · pairChecks(n + 1) = (n + 1) · n
~~~

**范围**　添入末项时，同原有 n 项各比一次。第 57 页取一千项，得到 1000×999÷2，即四十九万九千五百次。

**相关校读证明**　[Frege.thousand](../companion/Frege.md#s9)

### 1834

反例　[`noPairReader`](../../PhilosophyLean/FregeRussellBooks.lean#L3127)

只保留概念下成对相异的对象，在有对象的域中，不能由这些相异关系对每个概念读出它的数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) . ¬(∃(read : (A → A → Prop) → B) . ∀(F : A → Prop) . read(distinctPairs(F)) = count(C, F))
~~~

**范围**　未收任何对象的概念同只收一个对象的概念，都给出空的成对关系，数却相异。第 57 页就此以行星的卫星数为例。

**相关校读证明**　[Frege.recoverPairs](../companion/Frege.md#s10)

### 1835

推论　[`constantMarkFails`](../../PhilosophyLean/FregeRussellBooks.lean#L133)

若已有两个相异对象落在同一概念下，给各项写同一个记号之后，便不能以记号相同推出所记的是同一项。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (F : A → Prop) (x, y : A) . F(x) ⟶ F(y) ⟶ x ≠ y ⟶ (∀(mark : A → B) . (∀(a, b : A) . F(a) ⟶ F(b) ⟶ mark(a) = mark(b)) ⟶ ¬(∀(a, b : A) . F(a) ⟶ F(b) ⟶ mark(a) = mark(b) ⟶ a = b))
~~~

**范围**　把施罗德重复写的字形「1」看成共同记号。要分辨记到的是哪一项，还得用到字形之外的根据。

## 时间已经进入国民这个概念

[§46，第 59–60 页，参看 §48](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=83>)

> eine Function der Zeit

§46 先以一丛树和五棵树、四个连和五百名士兵说明，数的改变可以来自所用概念的改变。接着看德意志帝国的国民。说某人属于帝国，已经关系到当时。改说「柏林时间 1883 年年初的德意志帝国国民」，时间就被定住了。此后多久来谈当时的国民，所数的总还是同一概念。

### 1836

推论　[`membershipChange`](../../PhilosophyLean/FregeRussellBooks.lean#L3166)

若两时刻的国民数不同，必有一个对象在两时刻的隶属判断不同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (T : 𝒰[v]) (memberOf : T → A → Prop) (t, r : T) . count(C, memberOf(t)) ≠ count(C, memberOf(r)) ⟶ (∃(x : A) . ¬(memberOf(t, x) ↔ memberOf(r, x)))
~~~

**范围**　若对各人所作的隶属判断都相同，两时刻所得的概念外延就相同，因而所归的数也相同。

### 1837

推论　[`membershipAtTheTurnOf1883`](../../PhilosophyLean/FregeRussellBooks.lean#L3178)

若每次谈到当时的国民，所指总是柏林时间 1883 年年初属于该国者，那么无论何时说起，这一概念的数总相同。

~~~text
∀(A : 𝒰[u]) (B, Time : 𝒰[v]) (C : Counting(A,B)) (member, thenMember : Time → A → Prop) (berlin1883 : Time) . (∀(t : Time) (x : A) . thenMember(t,x) ↔ member(berlin1883,x)) ⟶ (∀(t, r : Time) . Counting.count(C,thenMember(t)) = Counting.count(C,thenMember(r)))
~~~

**范围**　式中 t、r 是两次谈及的时刻，隶属所系的时刻固定为 berlin1883。逐人代入，同被固定时刻的判断相比较。

## 从鲸的从属关系说到眼前的动物

[§47，第 60–61 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=83>)

> alle Wallfische sind Säugethiere

「所有鲸都是哺乳动物」说出鲸这一概念从属于哺乳动物这一概念。弗雷格特意把眼前的动物算进来。单从全称句还不知道这是什么动物，要得出它是哺乳动物，还用到它是鲸这一项判断。个别观察也许是承认全称句的根据，§47 将这件事同全称句说的内容分开。

### 1838

推论　[`aWhaleBeforeUs`](../../PhilosophyLean/FregeRussellBooks.lean#L3190)

凡鲸都是哺乳动物。眼前这头动物是鲸。由此断定它是哺乳动物。

~~~text
∀(A : 𝒰[u]) (whale, mammal : A → Prop) (a : A) . (∀(x : A) . whale(x) ⟶ mammal(x)) ⟶ whale(a) ⟶ mammal(a)
~~~

**范围**　全称句用 a 代入，所得仍有「a 是鲸」这个前件。用第二项判断才可取得关于 a 的结论。

## 一枚塞斯退斯和一枚因佩里阿尔

[§§48–51，第 61–64 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=85>)

> Geldstück oder Münze

斯宾诺莎说，手里的 Sesterz 和 Imperial 可同称钱币，才好说手里有两枚。弗雷格赞同这一点。至于一个概念是否总得从几个对象抽象出来，§49 说也能由标志得到概念，概念之下甚至可以无物。§51 又举「地球的卫星」说明一个概念可以只有一项，书中说的钱币、卫星都是概念词。

### 1839

例证　[`twoCoinsInHand`](../../PhilosophyLean/FregeRussellBooks.lean#L3199)

手中只有这两枚相异的货币，且二者都是钱币。数「手里拿着的钱币」，所得的数紧接在单数那枚 Sesterz 所得的数之后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (held, coin : A → Prop) (sesterce, imperial : A) . sesterce ≠ imperial ⟶ (∀(x : A) . held(x) ↔ x = sesterce ∨ x = imperial) ⟶ coin(sesterce) ⟶ coin(imperial) ⟶ Counting.Next(C,Counting.count(C,λ(x : A) . x = sesterce),Counting.count(C,λ(x : A) . held(x) ∧ coin(x)))
~~~

**范围**　从同一概念下取去 Imperial，留下的恰是那枚 Sesterz。手中所持与钱币这两项规定都用于确认原先数的是什么。

## 「四匹骏马」里的四与骏

[§52，第 64 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=87>)

> vier edle Rosse

「骏」加在「马」上，限定要数的是哪些马。若把「四」也这样加进去，单从四匹骏马里牵出一匹，它身上仍该有原来那个标志，数却已变了。下式把这项检验写在同一概念和它的子概念之间。

### 1840

反例　[`noNumericalAdjective`](../../PhilosophyLean/FregeRussellBooks.lean#L3216)

给定至少含两项的 F，没有一种个体性质能在每个非空子概念 G 上都使「各项皆有此性质」等同于「G 与 F 等数」。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) (a, b : A) . F(a) ⟶ F(b) ⟶ a ≠ b ⟶ ¬(∃(P : A → Prop) . ∀(G : A → Prop) . (∃(x : A) . G(x)) ⟶ (∀(x : A) . G(x) ⟶ F(x)) ⟶ (count(C, G) = count(C, F) ↔ (∀(x : A) . G(x) ⟶ P(x))))
~~~

**范围**　在原例，F 收这四匹骏马。分别取 F 全部和其中单独一匹，已可看出困难。这个推法只需原来的马多于一匹。

## 直线围成的直角等边三角形

[§53，第 64–65 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=87>)

> rechtwinkliges, geradliniges, gleichseitiges Dreieck

直角是落在「直角三角形」之下的图形所具有的标志。说没有直线围成的直角等边三角形，数零却是给了整个概念。把这个几何例子展开，要从等边推出三角相等，还要用到直线围成的平面三角形的内角和。

### 1841

例证　[`zeroRightEquilateralTriangles`](../../PhilosophyLean/FregeRussellBooks.lean#L3229)

直线围成的平面三角形内角和是两个直角，等边时三角相等。于是无论把直角放在哪个顶点，直角等边三角形的数都是零。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (triangle, equilateral : A → Prop) (p, q, r : A → ℕ) (right : ℕ) . 0 < right ⟶ (∀(x : A) . triangle(x) ⟶ p(x) + q(x) + r(x) = right + right) ⟶ (∀(x : A) . triangle(x) ⟶ equilateral(x) ⟶ p(x) = q(x) ∧ q(x) = r(x)) ⟶ Counting.count(C,λ(x : A) . triangle(x) ∧ equilateral(x) ∧ (p(x) = right ∨ q(x) = right ∨ r(x) = right)) = Counting.zero(C)
~~~

**范围**　两条几何前提明列，角度按共同单位取整数。若一角为直角，三角便都是直角，角和就会多出一个正的直角量。

**相关校读证明**　[Frege.straight](../companion/Frege.md#s11) · [Frege.rightAngleAndZero](../companion/Frege.md#s12)

## 概念的标志、存在和唯一

[§53，第 64–65 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=88>)

> der ontologische Beweis

弗雷格把肯定存在说成否定零数，并据此说关于上帝存在的本体论证明未达目的。我们能把概念的标志直接说给落在它下面的对象。至于有无对象、是否只有一个，原文在这里留下间接推论的余地。又将只有一个实例的概念合在一个高阶概念之下，「地球的卫星」这个概念便落在它之下，「天体」却不落在它之下。

### 1842

概念与条件　[`existenceAndTheMarks`](../../PhilosophyLean/FregeRussellBooks.lean#L3245)

若每个 F 都具有某标志，则有一个带这标志的 F 恰当 F 的数非零。有这样的 F 而且它是唯一的 F，恰当 F 的数是一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (F, mark : A → Prop) (a : A) . (∀(x : A) . F(x) ⟶ mark(x)) ⟶ ((∃(x : A) . F(x) ∧ mark(x)) ↔ Counting.count(C,F) ≠ Counting.zero(C)) ∧ ((∃(x : A) . F(x) ∧ mark(x) ∧ (∀(y : A) . F(y) ⟶ y = x)) ↔ Counting.count(C,F) = Counting.count(C,λ(x : A) . x = a))
~~~

**范围**　把标志说给某项时已经有了 F 的实例。反过来要取出实例和证明唯一，分别用零和一的判准。这里的一由任一单项概念的数表示。

### 1843

推论　[`secondOrderMembership`](../../PhilosophyLean/FregeRussellBooks.lean#L3262)

若地球卫星恰为 a，地球卫星都是天体，且另有异于 a 的天体 b，则地球卫星的数为一，天体的数异于一。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (moon, body : A → Prop) (a, b : A) . (∀(x : A) . moon(x) ↔ x = a) ⟶ (∀(x : A) . moon(x) ⟶ body(x)) ⟶ body(b) ⟶ a ≠ b ⟶ count(C, moon) = count(C, λ(x : A) . x = a) ∧ count(C, body) ≠ count(C, λ(x : A) . x = a)
~~~

**范围**　这里能把「天体」说给每一颗地球卫星。把「恰有一例」说给地球卫星这个概念时，主词已换成概念，所断定的性质也随之改变。

## 红物的部分和任意续分

[§54，第 65–67 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=89>)

> Begriff des Rothen

§54 把单位同用来数的概念联系起来。一个音节的部分不再是这个词的音节。红物可以分割，部分仍属红物。原文由此说红物这一概念没有有限数。这里将他随后所说的「任意分割」具体取作每一合格部分之内都还有一个同样合格的真部分。

### 1844

推论　[`divisibilityExcludesFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L3346)

若真部分关系传递且无自指，概念非空且每个实例都有同属该概念的真部分，该概念的数就不在从零起的有限数列内。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) (part : A → A → Prop) . (∀(a : A) . ¬part(a, a)) ⟶ (∀(a, b, c : A) . part(a, b) ⟶ part(b, c) ⟶ part(a, c)) ⟶ (∃(a : A) . F(a)) ⟶ (∀(a : A) . F(a) ⟶ (∃(b : A) . F(b) ∧ part(b, a))) ⟶ ¬Finite(C, count(C, F))
~~~

**范围**　由任一项起不断取更小的部分，得到彼此相异的无限列。有限数所数的概念则排不出这种列。两步各见「每部分都可以再分」一组。

### 1845

推论　[`anUndividedInstance`](../../PhilosophyLean/FregeRussellBooks.lean#L3355)

若概念非空，真部分关系传递且无自指，而概念的数有限，便有一项在这个概念下再没有合格的真部分。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) (F : A → Prop) (part : A → A → Prop) . (∀(a : A) . ¬part(a,a)) ⟶ (∀(a, b, c : A) . part(a,b) ⟶ part(b,c) ⟶ part(a,c)) ⟶ (∃(a : A) . F(a)) ⟶ Counting.Finite(C,Counting.count(C,F)) ⟶ (∃(a : A) . F(a) ∧ ¬(∃(b : A) . F(b) ∧ part(b,a)))
~~~

**范围**　从「没有这样的一项」可以给每项再找到一个合格真部分，从而回到上一条。这里的不可再分专就同一概念而言。

## Zahl 的字母和音节

[§54，第 66–67 页，回读 §§46、53](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=89>)

> Silbe des Wortes Zahl

若数 Zahl 一词的字母，就要把 Z 与 a、a 与 h 逐一分开。若数这个词的音节，全词才是一个音节。按后一概念分开的各部分已不再是这词的音节。同页还说到木星的卫星，I、II、III、IV 各有别，数它们所依据的单位同为「木星的卫星」这个概念。

### 1846

例证　[`wordZahl`](../../PhilosophyLean/FregeRussellBooks.lean#L7838)

有两个分别覆盖 Zahl 四个位置的组族。第一族的组数异于一，第二族的组数是一，第一族的组都不属于第二族。

~~~text
∃(letters, syllables : (Fin(4) → Prop) → Prop) . (∀(x : Fin(4)) . (∃(F : Fin(4) → Prop) . letters(F) ∧ F(x)) ∧ (∃(F : Fin(4) → Prop) . syllables(F) ∧ F(x))) ∧ ¬says(1, letters) ∧ says(1, syllables) ∧ (∀(F : Fin(4) → Prop) . letters(F) ⟶ ¬syllables(F))
~~~

**范围**　以 Z、a、h、l 四个位置为对象。证明取单个位置各自成组作字母族，取全词成一组作音节族。前者用两个不同位置排除一，附证 fourMarks 逐一列尽，按 §55 的整句规则验出四组。

**相关校读证明**　[Frege.fourMarks](../companion/Frege.md#s13)

### 1847

推论　[`existsIff`](../../PhilosophyLean/FregeRussellBooks.lean#L323)

有对象落在概念下，当且仅当这个概念的数异于零。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . (∃(x : A) . F(x)) ↔ count(C, F) ≠ zero(C)
~~~

**范围**　§46 用金星有零颗卫星说明，即使没有卫星，仍可对「金星的卫星」这个概念作断定。§53 给出存在的说法，§§74–75 则据等数说明它。

## 逐句解释零、一和再加一

[§§55–56，第 67–68 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=90>)

> unter F fallend, aber nicht a

§55 先用全称否定解释「数零归于这个概念」，再给出非空和至多一项两个条件解释一。说 n＋1 时，取出一项，余下概念有 n 项。弗雷格承认这样能逐次说明一加一、一加一加一等说法的意义。到不定的 n，说明中还用着「数 n 归于这个概念」，而这恰是有待说明的说法。

### 1848

概念与条件　[`saysOne`](../../PhilosophyLean/FregeRussellBooks.lean#L3892)

按逐次删项的规则说 F 有一项，等价于并非每物都不在 F 下，并且任意两项若都在 F 下就相同。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . says(1, F) ↔ ¬(∀(x : A) . ¬F(x)) ∧ (∀(x, y : A) . F(x) ⟶ F(y) ⟶ x = y)
~~~

**范围**　从否定全无到给出一项用经典推理。由该项以外什么也不剩，得到至多一项。逆向则把唯一的一项取出。

### 1849

推论　[`clausesForSuccessiveNumerals`](../../PhilosophyLean/FregeRussellBooks.lean#L3907)

若一列数词中起首的句子按零解释，每前进一步按取出一项解释，则每个有限步骤所得的数词句都同相应的逐次删项条件等义。

~~~text
∀(A : 𝒰[u]) (N : 𝒰[v]) (has : (A → Prop) → N → Prop) (term : ℕ → N) . (∀(F : A → Prop) . has(F,term(0)) ↔ (∀(x : A) . ¬F(x))) ⟶ (∀(F : A → Prop) (n : ℕ) . has(F,term(n + 1)) ↔ (∃(x : A) . F(x) ∧ has(without(F,x),term(n)))) ⟶ (∀(n : ℕ) (F : A → Prop) . has(F,term(n)) ↔ says(n,F))
~~~

**范围**　n 在这里数的是展开了几步。步骤给定后就能解释相应的整句。要说「归于 F 的那个数」还须有对象的同一判准，并须说明这个数唯一。

## 归于 F 的那个数与恺撒

[§56，第 68 页，参看 §§66–68、107](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=91>)

> Julius Caesar

§56 明列两处不够。若 a 与 b 都作为数归于 F，怎样得出 a＝b，关系到能否说「归于 F 的那个数」。又如以尤利乌斯·恺撒代入，一个概念有无可能以他为数，原来的解释也无从判断。下列推演先用 §§68–73 的等数判准补出唯一。再将数项之间的等式保持不变，检查这会给一般对象同数项之间的比较留下多少余地。

### 1850

推论　[`numericalAttributionIsSingleValued`](../../PhilosophyLean/FregeRussellBooks.lean#L154)

若每个概念都有数，把各自所归的数相同与两概念等数等同起来，就能把「a 作为数归于 F」写成「a 等于由 F 唯一决定的数」。反过来有了满足等数判准的计数函数，也就能还原原来的判准。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (has : (A → Prop) → B → Prop) . (∀(F : A → Prop) . ∃(a : B) . has(F,a)) ⟶ ((∀(F, G : A → Prop) (a, b : B) . has(F,a) ⟶ has(G,b) ⟶ (a = b ↔ Equinumerous(F,G))) ↔ (∃(C : Counting(A,B)) . ∀(F : A → Prop) (a : B) . has(F,a) ↔ a = Counting.count(C,F)))
~~~

**范围**　令两个概念都取 F，凭 F 同自身等数即得 a＝b。存在另列为前提，证明用选择取定各概念的代表。这里已借用 §56 之后的判准。

### 1851

例证　[`caesarQuestion`](../../PhilosophyLean/FregeRussellBooks.lean#L1624)

在以自然数为对象的两种解释中，数项与数项的等式逐一相合。对象 0 在第一种是某个数，在第二种没有任何概念以它为数。

~~~text
(∀(F, G : ℕ → Prop) . count(sameDomain, F) = count(sameDomain, G) ↔ count(spareObject, F) = count(spareObject, G)) ∧ (∃(F : ℕ → Prop) . count(sameDomain, F) = 0) ∧ ¬(∃(F : ℕ → Prop) . count(spareObject, F) = 0)
~~~

**范围**　这是下文同域构造的一个用处。第一种解释的 0 是无穷概念的数的代表，空概念的数则用 1 代表。普通名称在两种解释中保有同一所指。

### 1852

推论　[`fixedDomainCaesar`](../../PhilosophyLean/FregeRussellBooks.lean#L2335)

若所有数都取自对象域，任给 F 和指定对象，都可以在同一个域上重新指派数，使 F 一次以该对象为数，一次另有其数，两次都保持等数判准。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (F : A → Prop) (caesar : A) . ∃(D, E : Counting(A, A)) . count(D, F) = caesar ∧ count(E, F) ≠ caesar
~~~

**范围**　这里只比较一个给定的 F。另用其他概念的数与这个对象比较，结果还要看新的指派。

### 1853

辅助引理　[`shiftProperties`](../../PhilosophyLean/FregeRussellBooks.lean#L2449)

若一列对象彼此相异，把每项送到后继、其余对象不动，所得映射为单射且略过原首项。

~~~text
∀(A : 𝒰[u]) (f : ℕ → A) . (∀(i, j : ℕ) . f(i) = f(j) ⟶ i = j) ⟶ (∀(x, y : A) . shift(f, x) = shift(f, y) ⟶ x = y) ∧ (∀(x : A) . shift(f, x) ≠ f(0))
~~~

**范围**　给定一列由自然数编号的对象。列中对象变动后仍留在列中，因而不与列外的对象重合。此步用来构成下一条所需的指派。

### 1854

推论　[`caesarRange`](../../PhilosophyLean/FregeRussellBooks.lean#L2484)

若已有同域的计数函数，就能另作两种同域指派，指定对象在其一是 F 的数，在其二不是任何概念的数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (F : A → Prop) (caesar : A) . ∃(D, E : Counting(A, A)) . count(D, F) = caesar ∧ (∀(G : A → Prop) . count(E, G) ≠ caesar)
~~~

**范围**　同域计数给出一列互异的有限数。先用上一条留出一个对象，再把这个位置和指定对象对换。所保留的条件是数相等恰当概念等数。§68 对概念外延的解释尚未用来指定数是哪一个对象。

## 「木星卫星的数是四」是一个等式

[§57，第 68–69 页，参看 §§54–56、76–83](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=92>)

> die Zahl der Jupitersmonde ist vier

照 §57 的例句，从「木星有四颗卫星」改说「木星卫星的数是四」，这里的「是」意为同一。「木星卫星的数」与「四」这两个表达式指同一个对象。要把 §55 的整句解释同这一等式接起来，还得在从零开始的列上逐步找到这些数。

### 1855

推论　[`saysIffCount`](../../PhilosophyLean/FregeRussellBooks.lean#L3926)

给定同域计数，按删去一项的办法说 F 有 n 项，当且仅当 F 的数等于从零出发走 n 步所得的对象。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (n : ℕ) (F : A → Prop) . says(n, F) ↔ count(C, F) = term(fromFrege(C), n)
~~~

**范围**　零步用空概念的判准。每进一步使用对应数有后项和前后项各自的唯一性。代入第 69 页的原句时取 n＝4。

## 从印出的 Gold 数到四个字母

[§58，第 69–70 页及页下注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=93>)

> Buchstabe des Wortes Gold

印出来的 Gold 原样在心里浮现。直到把「这个词的字母」这个概念加进来，才数出四。心里的字样可以全无改变。弗雷格又说骰子的点子彼此相似，相关概念很容易随之出现，以致不容易注意到这一步。

### 1856

例证　[`fourLettersInGold`](../../PhilosophyLean/FregeRussellBooks.lean#L3951)

Gold 有四个字符位置，没有重复字母。按整句的删项规则，「出现在 Gold 中的字母」有四个。

~~~text
len(String.toList("Gold")) = 4 ∧ once(String.toList("Gold")) ∧ says(4,entries(String.toList("Gold")))
~~~

**范围**　依次取出 G、o、l、d，所得概念已无实例。这个词恰好各字母只出现一次，故这里以出现过的字母作对象就能数到四。

**相关校读证明**　[Frege.goldAndFourPips](../companion/Frege.md#s14)

## 「此时看不见星星」这一整句

[§§58–61，第 70–72 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=94>)

> den logischen Bestandtheilen

要在心中呈现零颗看得见的星，或许会想到满天云。弗雷格说，其中并没有分别对应于「星」和「零」的成分，却足以引人作出「此时看不见一颗星」的判断。到 §60 他说，须看整个句子，心里的图像无须与判断的逻辑成分逐个相配。

### 1857

概念与条件　[`noVisibleStars`](../../PhilosophyLean/FregeRussellBooks.lean#L7780)

此时看得见的星数为零，恰当任取一个对象，若它是星，它此时就不可见。

~~~text
∀(A, B : 𝒰) (C : Counting(A,B)) (star, visible : A → Prop) . Counting.count(C,λ(x : A) . star(x) ∧ visible(x)) = Counting.zero(C) ↔ (∀(x : A) . star(x) ⟶ ¬visible(x))
~~~

**范围**　先把「星」和「此时可见」用于同一个对象，再对整个概念用零的判准。原文的满天云是可能引发判断的景象。

## 数在等式两边的重认

[§§62–63，第 73–74 页，参看 §§65–66](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=96>)

> Sinn einer Zahlengleichung

若记号 a 指一个对象，就须有判准来决定 b 是否与 a 同一，虽未必每回都能运用它。弗雷格从解释两个概念的数相同这一整句出发，转引休谟的逐项对应说。下式把已得到同一判准的等式放回条件句中使用，留待 §66 再看与别种名称的比较。

### 1858

推论　[`internalAgreement`](../../PhilosophyLean/FregeRussellBooks.lean#L3996)

两种指派都以取值相等表达同一关系 R，普通名字的所指固定，则凡只在同类项之间作等式的句子，两边真值相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (N : 𝒰[w]) (R : A → A → Prop) (d, e : A → B) . presents(R, d) ⟶ presents(R, e) ⟶ (∀(name : N → B) (p : Sentence(A, N)) . internal(p) ⟶ (truth(d, name, p) ↔ truth(e, name, p)))
~~~

**范围**　等式可以置于条件句的前件或后件。这里限于等式、矛盾和条件式所成的句子。含有「F 的数等于某个普通名字的所指」这种等式的句子另见后文。

## 从平行判断分出方向项

[§64，第 74–75 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=98>)

> Wir zerspalten den Inhalt

说 a 平行于 b 时由平行号表达的内容，改说方向相同时分到了 a 和 b 两边，中间换成通用的等号。弗雷格指出，这一步要用到「同与第三线平行的两线相互平行」这一几何性质。若先用方向相等来证明它，就把原来的次序倒过来了。

### 1859

推论　[`necessary`](../../PhilosophyLean/FregeRussellBooks.lean#L4019)

若 R 恰可由取值相等表达，每项必同自身相关，且同与第三项相关的两项必彼此相关。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (d : A → B) . presents(R, d) ⟶ conditions(R)
~~~

**范围**　平行包含重合情形。同与第三条线平行时，两个方向都等于第三条线的方向，因而彼此相等。

### 1860

推论　[`parallelToAThirdLine`](../../PhilosophyLean/FregeRussellBooks.lean#L4037)

若 a、b 都平行于 c 却不彼此平行，就没有一种方向指派能把平行写成方向相等。

~~~text
∀(Line : 𝒰[u]) (Direction : 𝒰[v]) (parallel : Line → Line → Prop) (a, b, c : Line) . parallel(a,c) ⟶ parallel(b,c) ⟶ ¬parallel(a,b) ⟶ ¬(∃(d : Line → Direction) . presents(parallel,d))
~~~

**范围**　第 75 页明说这条假设。沿着前两条平行关系先得到两个方向各等于第三线的方向，再由等式推得前两线平行，就与假设冲突。

## 用平行线的方向相替

[§65，第 76–77 页及页下注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=100>)

> allgemeinen Ersetzbarkeit

弗雷格采用莱布尼茨的保真替换说。在最初已知的句子里，关于方向所说的只及方向同一。先在这样的等式以及由它构成的句子中证明替换，再给以后引进的方向述谓立下条件，换一条平行线仍能保持所断定的内容。

### 1861

推论　[`replaceEverywhere`](../../PhilosophyLean/FregeRussellBooks.lean#L4061)

若 R 由取值相等表示，x 与 y 相关，恰当将它们轮流填入所考察各句的同一个可重复空位，真值总相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (N : 𝒰[w]) (R : A → A → Prop) (d : A → B) . presents(R, d) ⟶ (∀(name : N → B) (x, y : A) . R(x, y) ↔ (∀(p : Sentence(Option(A), N)) . truth(λ(a : Option(A)) . d(getD(a, x)), name, p) ↔ truth(λ(a : Option(A)) . d(getD(a, y)), name, p)))
~~~

**范围**　在这个形式片段里，方向值已给定，所以还能处理与普通名称作等式的句子。反推只要把固定的 x 项与空位作等式来比较。

### 1862

推论　[`admissiblePredicate`](../../PhilosophyLean/FregeRussellBooks.lean#L4047)

若平行恰由方向相同表示，一项关于直线的性质可改写成关于其方向的性质，当且仅当把一线换成平行线总不改变它。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (d : A → B) . presents(R, d) ⟶ (∀(P : A → Prop) . (∃(Q : B → Prop) . ∀(x : A) . P(x) ↔ Q(d(x))) ↔ (∀(x, y : A) . R(x, y) ⟶ (P(x) ↔ P(y))))
~~~

**范围**　由替换不变性构造方向性质时，看有没有一条该方向的线具有原性质。这样得到的条件在每个已给方向上都确定。

## 英格兰和地轴方向的比较

[§66，第 77–78 页，参看 §107 第 117 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=101>)

> Richtung der Erdaxe

弗雷格说，当然没有人会把英格兰与地轴方向混为一谈。可是等式另一边若只写 q，原来的解释仅在 q 已作为某条线的方向给出时才能使用。试说 q 是方向就等于有条线以 q 为方向，又用到了 q 与某条线的方向相同这一类判断。这个回转也见于 §56 的数和恺撒。

### 1863

概念与条件　[`recognitionOfADirection`](../../PhilosophyLean/FregeRussellBooks.lean#L4079)

若方向已经给定，地轴的方向等于 q，当且仅当有条直线 b 的方向等于 q，且地轴平行于 b。

~~~text
∀(Line : 𝒰[u]) (A : 𝒰[v]) (parallel : Line → Line → Prop) (direction : Line → A) . presents(parallel,direction) ⟶ (∀(axis : Line) (q : A) . direction(axis) = q ↔ (∃(b : Line) . direction(b) = q ∧ parallel(axis,b)))
~~~

**范围**　正向可取地轴本身。反向先以平行换得两个方向相等，再用 b 的方向等于 q。要拿右边来初次说明这一类判断，右边却已用到同一形式的判断。

### 1864

推论　[`caesarSentences`](../../PhilosophyLean/FregeRussellBooks.lean#L4091)

若数也取自对象域，又把各名字的所指固定，就能保持所有同类比较组成的句子的真值，同时让指定名字在一种解释中指 F 的数，在另一种中不指任何数。

~~~text
∀(A : 𝒰[u]) (N : 𝒰[w]) (C : Counting(A, A)) (name : N → A) (c : N) (F : A → Prop) . ∃(D, E : Counting(A, A)) . (∀(p : Sentence(A → Prop, N)) . internal(p) ⟶ (truth(count(D), name, p) ↔ truth(count(E), name, p))) ∧ truth(count(D), name, eq(inl(F), inr(c))) ∧ (∀(G : A → Prop) . ¬truth(count(E), name, eq(inl(G), inr(c))))
~~~

**范围**　用「归于 F 的那个数与恺撒」一组所构造的两种指派。数项之间的等式都由同一等数判准处理，名字之间的等式也保持不变。

## 等式所认出的是同一个对象

[§67，第 78–79 页，参看 §§68、73、77](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=102>)

> auf verschiedene Weise gegeben

§66 末尾想借「是某直线的方向」解释方向，却又得先会判断某物是否等于这条线的方向。§67 又指出，把定义所用的引入方式当作对象的性质，就在这里漏看了一物可有多种给法。数的例子可从 §77 的「等于零」推广。「等于 i」和「等于 j」所收的对象可以不同，这两个概念却有同一个数。

### 1865

推论　[`nameForm`](../../PhilosophyLean/FregeRussellBooks.lean#L4102)

若要以一项对象性质肯定所有按给定定义引入的对象，同时否定所有用普通名给出的对象，这恰好要求两种给法没有同一所指。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (N : 𝒰[w]) (d : A → B) (name : N → B) . (∃(Q : B → Prop) . (∀(x : A) . Q(d(x))) ∧ (∀(n : N) . ¬Q(name(n)))) ↔ (∀(x : A) (n : N) . d(x) ≠ name(n))
~~~

**范围**　从定义的用法去排除普通名的所指，已经要保证它不能另由这个定义给出。§67 认为等式的用途恰在于能用不同给法认出同一个对象。

### 1866

推论　[`directComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L9850)

任取 i 与 j，概念「等于 i」的数外延同「等于 j」的数外延相等。

~~~text
∀(i, j : ℕ) . object(i) = object(j)
~~~

**范围**　以自然数为对象。两边各有唯一一项，直接把前一项配给后一项。这里用 §68 定义的数外延作 §67 的例子。

### 1867

推论　[`differentWaysOfGivingOne`](../../PhilosophyLean/FregeRussellBooks.lean#L9860)

若 i、j 不同，「等于 i」和「等于 j」就是两个概念。它们给出的数相等，凡就这一个数断定的性质都可互换。因此没有一项数的性质能在这些给法中恰好挑出「等于 i」这一种来。

~~~text
∀(i, j : ℕ) . i ≠ j ⟶ singled(i) ≠ singled(j) ∧ object(i) = object(j) ∧ (∀(P : ((ℕ → Prop) → Prop) → Prop) . P(object(i)) ↔ P(object(j))) ∧ ¬(∃(P : ((ℕ → Prop) → Prop) → Prop) . ∀(k : ℕ) . P(object(k)) ↔ singled(k) = singled(i))
~~~

**范围**　末项把给法限定在单项概念上。先以 i 代入取得该性质，再以数相等换入 j，就会推出两个单项概念相同。

## 用平行于一线的各线构成方向的外延

[§68，第 79–80 页，回读 §64 第 74–75 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=102>)

> der Umfang des Begriffes

弗雷格改以「平行于 a」的概念外延为 a 的方向，又以「与这个三角形相似」的概念外延为它的形状。转到数时，相应位置改由概念占据，外延中所收的便是与给定概念等数的概念。

### 1868

推论　[`directionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L4023)

以「同 x 有关系」的概念外延作 x 的值，值相等正表示原关系，当且仅当关系自反，且同与第三项相关就彼此相关。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . presents(R, extent(R)) ↔ conditions(R)
~~~

**范围**　若两线平行，凡平行于一线的也平行于另一线。反向只要取第一线本身。这里用同一批对象是否落在概念下来表示外延相等。

## 同域计数所用的外延

[§68，第 79–80 页及页下注，接 §§77、107](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> gleichzahlig dem Begriffe F

第 80 页以「同 F 等数」这一概念的外延为 F 的数。到 §77，又要让零本身落在「等于零」下面。我们先用谓词表示收取各概念的外延，再说明给这些数外延在原对象域里找代表的条件。范围取到哪里在这里有实质后果，数外延先已有等数这一限定。

### 1869

推论　[`exactCondition`](../../PhilosophyLean/FregeRussellBooks.lean#L1531)

能给每个概念指派原对象域中的数且保持等数判准，当且仅当所有数外延所成的类型能单射进原对象域。

~~~text
∀(A : 𝒰[u]) . Nonempty(Counting(A, A)) ↔ EncodableNumbers(A)
~~~

**范围**　这是对按类型分层的表示法所作的说明。单射只需在形如「与 F 等数」的外延上给定。

### 1870

反例　[`noAllExtensions`](../../PhilosophyLean/FregeRussellBooks.lean#L1500)

若让原对象域中每个概念各自组成只收它的一个概念族，就已无法把这些概念族全都单射到原域中。因而任意概念族也做不到。

~~~text
∀(A : 𝒰[u]) (assign : Bundle(A) → A) . ¬(∀(F, G : A → Prop) . assign(λ(U : A → Prop) . U = F) = assign(λ(U : A → Prop) . U = G) ⟶ F = G) ∧ ¬(∀(E, H : Bundle(A)) . assign(E) = assign(H) ⟶ E = H)
~~~

**范围**　沿拟议的指派可以从对象读回所有一阶概念，随即得到对角矛盾。此处扩大范围后的结果属于我们的类型分析。第 80 页定义数只取特定的概念族。

## 外延的宽窄和数的大小

[§69，第 80–81 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=104>)

> umfassender

弗雷格从原来就能说给外延的判断来核对数的定义。外延可以比较相等，也可以说一个比另一个更宽。若是两个数外延，其中一个包含另一个，反向的包含也就有了。这样，原来就可分大小的两个数，不会因此有外延上的宽窄之分。

### 1871

推论　[`inclusionCollapses`](../../PhilosophyLean/FregeRussellBooks.lean#L2349)

凡与 G 等数者也与 F 等数，恰当两数外延相等。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . (∀(H : A → Prop) . numberExtension(G, H) ⟶ numberExtension(F, H)) ↔ numberExtension(G) = numberExtension(F)
~~~

**范围**　取 G 本身，得到 G 与 F 等数。由等数配对的复合可从任一边转到另一边，两个外延所收的概念逐项相合。

## 同外延的概念在计数中可相替

[§68，第 80 页星号注，参看 §73 第 86 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> Umfang

弗雷格在注中说，或可将定义里的「概念外延」简说成「概念」，随即列出会遇到的两项异议。一项关涉个别数的对象地位，另一项是同外延的概念可以不相同。他说能排除异议，未在这里展开。以下让概念和落在其下的对象分处两域，只看取外延这一步对等数判断有什么影响。

### 1872

推论　[`countingCoextensiveConcepts`](../../PhilosophyLean/FregeRussellBooks.lean#L4121)

落在 F 与 G 下的对象逐项相同，则二者的数外延相等。任给 H，H 与 F 等数也就同 H 与 G 等数等价。

~~~text
∀(A : 𝒰[u]) (Concept : 𝒰[v]) (falls : Concept → A → Prop) (F, G : Concept) . (∀(x : A) . falls(F,x) ↔ falls(G,x)) ⟶ numberExtension(falls(F)) = numberExtension(falls(G)) ∧ (∀(H : Concept) . Equinumerous(falls(H),falls(F)) ↔ Equinumerous(falls(H),falls(G)))
~~~

**范围**　F、G 作为概念单独给出，只对「哪些对象落在它下面」取谓词外延相等。证明用不到 F＝G。

### 1873

推论　[`comparisonWithEveryConcept`](../../PhilosophyLean/FregeRussellBooks.lean#L4133)

两个概念同每个概念比较时，等数与否都相合，恰好当它们的数外延相等。

~~~text
∀(A : 𝒰[u]) (Concept : 𝒰[v]) (falls : Concept → A → Prop) (F, G : Concept) . (∀(H : Concept) . Equinumerous(falls(H),falls(F)) ↔ Equinumerous(falls(H),falls(G))) ↔ numberExtension(falls(F)) = numberExtension(falls(G))
~~~

**范围**　正向只取 F 作比较项。F 与自己有恒等配对，因而也与 G 配得起来。反向从两个相等的外延中取出同一成员判断。

## 以自然数为对象给数外延编号

[§68，第 79–80 页，参看 §§77、84、107，以下为同域计数的构造](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> gleichzahlig dem Begriffe F

为了在对象中也能数到零，这一组借用已有的自然数作对象，实际构造前面说的单射。有界概念先从有限步数得到代表。没有有限编号的概念可按递增次序逐一列尽，因而它们在这个域中只有一个数外延。

### 1874

推论　[`boundedNumbered`](../../PhilosophyLean/FregeRussellBooks.lean#L1299)

若 F 的实例都小于自然数 k，F 的数外延必等于某个有限步数生成的外延。

~~~text
∀(k : ℕ) (F : ℕ → Prop) . (∀(x : ℕ) . F(x) ⟶ x < k) ⟶ numbered(numberExtension(F))
~~~

**范围**　按界 k 归纳。到下一个界时，看刚放进来的那个自然数是否属于 F。

### 1875

推论　[`otherNumberUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L1412)

在自然数域里，若 F、G 的数外延都不在有限编号中，就有这两个数外延相等。

~~~text
∀(F, G : ℕ → Prop) . ¬numbered(numberExtension(F)) ⟶ ¬numbered(numberExtension(G)) ⟶ numberExtension(F) = numberExtension(G)
~~~

**范围**　把两个无界子集都按递增次序列尽，同一位置上的两项就配了起来。这里用到原域本来已有的自然数次序。

### 1876

推论　[`codeTest`](../../PhilosophyLean/FregeRussellBooks.lean#L1423)

两个数外延的编号相等，当且仅当这两个外延相等。

~~~text
∀(F, G : ℕ → Prop) . code(numberExtension(F)) = code(numberExtension(G)) ↔ numberExtension(F) = numberExtension(G)
~~~

**范围**　把由 n 步得到的外延编为 n＋1。剩余的无穷数外延单列为 0。证明取正编号时用到所选步数相同则所得外延相同，取 0 时利用上一条的唯一性。

## 同一个数外延中的概念

[§§68–69，第 79–81 页，回看 §107 第 117 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> Umfang

给定计数函数，取它在某对象 a 上的原像，就收到了所有以 a 为数的概念。若其中有一个 F，就能用 F 重写这整个外延。若反过来只给定一个外延，检验它是不是数，要查其中的概念是否彼此等数、与其中之一等数者是否尽在其内，还要有一个这样的概念。

### 1877

推论　[`extensionsFromTheCount`](../../PhilosophyLean/FregeRussellBooks.lean#L5457)

所有以 a 为数的概念组成一个数外延，当且仅当至少有一个概念的数就是 a。

~~~text
∀(A : 𝒰[u]) (C : Counting(A,A)) (a : A) . (∃(F : A → Prop) . fromCount(C,a) = numberExtension(F)) ↔ (∃(F : A → Prop) . Counting.count(C,F) = a)
~~~

**范围**　正向拿说明它是数外延的那个 F 作证，反向用得到 a 的那个 F 说明整族的成员条件。

### 1878

推论　[`numberExtensionsHaveRepresentatives`](../../PhilosophyLean/FregeRussellBooks.lean#L5482)

从任一同域计数出发，对每个对象收集以它为数的概念，便给每个数外延一个且仅一个代表。代表「与 F 等数」这个外延的正是 F 的数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A,A)) . Represents(fromCount(C)) ∧ (∀(F : A → Prop) (a : A) . fromCount(C,a) = numberExtension(F) ↔ Counting.count(C,F) = a)
~~~

**范围**　存在用 F 的数本身。若别的对象也表示这个外延，它所收的概念也有 F。两族共有一项就说明两对象相同。

### 1879

概念与条件　[`whichFamiliesAreNumbers`](../../PhilosophyLean/FregeRussellBooks.lean#L5493)

一个概念族是数外延，恰当它有成员，所收的概念两两等数，而且与其中一项等数的概念也都收在其中。

~~~text
∀(A : 𝒰[u]) (family : (A → Prop) → Prop) . (∃(F : A → Prop) . family = numberExtension(F)) ↔ (∃(F : A → Prop) . family(F)) ∧ (∀(F, G : A → Prop) . family(F) ⟶ family(G) ⟶ Equinumerous(F,G)) ∧ (∀(F, G : A → Prop) . family(F) ⟶ Equinumerous(F,G) ⟶ family(G))
~~~

**范围**　反向先取出其中一个 F。由两两等数知所收者都与 F 等数，由末项知与 F 等数者又尽在其中。这样才收出了那个外延。

### 1880

推论　[`properExtentIsNotANumber`](../../PhilosophyLean/FregeRussellBooks.lean#L5531)

若另一个外延 E 包含某个数外延或包含在其中，又同它不相等，E 便不是任何概念的数外延。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (E : (A → Prop) → Prop) . ((∀(H : A → Prop) . numberExtension(F,H) ⟶ E(H)) ∨ (∀(H : A → Prop) . E(H) ⟶ numberExtension(F,H))) ⟶ E ≠ numberExtension(F) ⟶ ¬(∃(G : A → Prop) . E = numberExtension(G))
~~~

**范围**　假使 E 也收尽与某个 G 等数的概念，任一方向的包含都会根据 §69 变成相等。这是第 81 页保留下来的另一类宽窄比较。

## 数外延和别的外延相比

[§69，第 81 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=104>)

> ein anderer Begriffsumfang

第 81 页留下数外延同另一概念外延比较宽窄的可能。若真有宽窄，另一外延便不能也是数外延。把「什么概念都不收」同「收尽一切空概念」并排看，前者已比后者更窄。把空概念和单项概念一起收进来，又得到一个比零的数外延更宽的外延。

### 1881

推论　[`outsideExtents`](../../PhilosophyLean/FregeRussellBooks.lean#L4147)

若对象域有一项，每个数外延都收某个概念，也漏出某个概念。空族和全族都不是数外延。

~~~text
∀(A : 𝒰[u]) (a : A) (F : A → Prop) . (∃(H : A → Prop) . numberExtension(F, H)) ∧ (∃(H : A → Prop) . ¬numberExtension(F, H)) ∧ ¬IsNumber(λ(x : A → Prop) . ⊥) ∧ ¬IsNumber(λ(x : A → Prop) . ⊤)
~~~

**范围**　每个 F 与自身等数，所以数外延至少收 F。空概念和单项概念的数不同，故不可能把两者同时收入任何一个数外延。

### 1882

例证　[`extensionContainingZeroAndOne`](../../PhilosophyLean/FregeRussellBooks.lean#L5513)

在零的数外延之外，再收入与「等于 a」等数的概念，所得外延包含原外延，又多收「等于 a」本身。合起来的外延不是任何概念的数外延。

~~~text
∀(A : 𝒰[u]) (a : A) . [Z : A → Prop ≔ λ(x : A) . x ≠ x] [U : A → Prop ≔ λ(x : A) . x = a] [E : (A → Prop) → Prop ≔ λ(H : A → Prop) . numberExtension(Z,H) ∨ numberExtension(U,H)] (∀(H : A → Prop) . numberExtension(Z,H) ⟶ E(H)) ∧ E(U) ∧ ¬numberExtension(Z,U) ∧ ¬(∃(F : A → Prop) . E = numberExtension(F))
~~~

**范围**　数为零的概念同数为一的概念不能一一配对。上一组对数外延成员所作的分析已排除同时收这两个概念。

## 侍者把刀放在盘子右边

[§§70–71，第 81–84 页，接 §72](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=105>)

> rechts neben jeden Teller

侍者给每个盘子右边各放一把刀，使桌上每把刀都在某个盘子的右边，不必先把两边各数一次。把「α 在 A 的右边」中的两件东西换掉，保持不变的是两空位间的关系。地球的质量大于月球那一例又说明，只空一个位置就给出一个概念，空出两个位置才得到这个关系。

### 1883

例证　[`knivesBesidePlates`](../../PhilosophyLean/FregeRussellBooks.lean#L4223)

每只盘子右边都放有刀，每把刀也都放在一只盘子右边。若按这种摆法两端都唯一，刀和盘子就可一一配齐，两者的数外延相等。

~~~text
∀(A : 𝒰[u]) (knife, plate : A → Prop) (rightOf : A → A → Prop) . (∀(p : A) . plate(p) ⟶ (∃(k : A) . knife(k) ∧ rightOf(k,p))) ⟶ (∀(k : A) . knife(k) ⟶ (∃(p : A) . plate(p) ∧ rightOf(k,p))) ⟶ uniqueBoth(rightOf) ⟶ Equinumerous(knife,plate) ∧ numberExtension(knife) = numberExtension(plate)
~~~

**范围**　右邻关系的第一位是刀，第二位是盘子。书中把这次摆放说成双向唯一。这里依 §72 将这一条件写明，再从两向都有对象相配推出等数。

### 1884

概念与条件　[`noCounterinstance`](../../PhilosophyLean/FregeRussellBooks.lean#L4170)

两边每一项都在另一边配有对象，等价于任一边都找不到一项，既落在这一边的概念下又同另一边各项全无所给的关系。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (R : A → A → Prop) . covers(F, G, R) ↔ (∀(x : A) . ¬(F(x) ∧ (∀(y : A) . G(y) ⟶ ¬R(x, y)))) ∧ (∀(y : A) . ¬(G(y) ∧ (∀(x : A) . F(x) ⟶ ¬R(x, y))))
~~~

**范围**　§71 特别据此说明当 F 下无物时「每个 F 都配有一个 G」何以成立。还要查反过来的覆盖。由无反例取回见证用经典逻辑。

## 双向唯一的两项全称条件

[§72，第 84–85 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=107>)

> beiderseits eindeutige

d 与 a、e 各有关系，就须 a 与 e 相同。d 与 b 若都同 a 有关系，就须 d 与 b 相同。弗雷格说这里不论这些字母指什么。已经给定一一配对时，可以把它看成全域上一条只联系这两边实例的关系。

### 1885

推论　[`unrestricted`](../../PhilosophyLean/FregeRussellBooks.lean#L4191)

F、G 等数，当且仅当原域上存在一条关系，既能将两边的对象配全，又在全域双向唯一。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Equinumerous(F, G) ↔ (∃(R : A → A → Prop) . covers(F, G, R) ∧ uniqueBoth(R))
~~~

**范围**　正向只在 F 的实例与 G 的实例之间保留给定的配对。反向将全域关系限制到这两边。这里要证明的是有这样一条关系。

## 沿 H、F、G 合成两段配对

[§73，第 85–86 页及第 86 页星号注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=108>)

> Dies klingt freilich wie eine Tautologie

「等数」已经按怎样配对来解释，数却按外延定义。因此从等数到两个数相等还得推一步。第 86 页在 H 与 F 之间写 ψ，在 F 与 G 之间写 φ。要把 H 的一项 c 同 G 的一项 b 配起来，看是否有一项既同 c 有前一关系又同 b 有后一关系。页下注还列出数相等则等数的逆命题。

### 1886

推论　[`middle`](../../PhilosophyLean/FregeRussellBooks.lean#L4234)

两关系各自双向唯一，依次配齐 H 与 F、F 与 G。借一个中项把两者接起来，所得关系配齐 H 与 G 且仍双向唯一。

~~~text
∀(A : 𝒰[u]) (H, F, G : A → Prop) (ψ, φ : A → A → Prop) . covers(H, F, ψ) ⟶ covers(F, G, φ) ⟶ uniqueBoth(ψ) ⟶ uniqueBoth(φ) ⟶ ([T : A → A → Prop ≔ λ(c, b : A) . ∃(a : A) . ψ(c, a) ∧ φ(a, b)] covers(H, G, T) ∧ uniqueBoth(T))
~~~

**范围**　照第 86 页，合成关系只说有一个中项。要证覆盖，先用一段配对找出落在 F 之下的中项，再沿另一段取出末项。

### 1887

推论　[`fregeCriterion`](../../PhilosophyLean/FregeRussellBooks.lean#L4255)

F 与 G 的数外延相等，当且仅当有一条在原域双向唯一的关系把二者的实例双向配全。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . numberExtension(F) = numberExtension(G) ↔ (∃(R : A → A → Prop) . covers(F, G, R) ∧ uniqueBoth(R))
~~~

**范围**　由配对到外延相等是正文论证的方向。反向取 F 与自己的恒等配对，用两个数外延相同反推 F 与 G 等数。

### 1888

推论　[`members`](../../PhilosophyLean/FregeRussellBooks.lean#L9914)

对每个 H，它在 F 的数外延中恰当它在 G 的数外延中，这等价于 F 与 G 等数。

~~~text
∀(A : 𝒰) (F, G : A → Prop) . (∀(H : A → Prop) . numberExtension(F, H) ↔ numberExtension(G, H)) ↔ Equinumerous(F, G)
~~~

**范围**　用能否同 H 配齐来比较两个外延，正是正文将要证明的命题所作的改写。这里保留逐个概念的写法。

## 「与自身不相等」的数

[§74，第 86–88 页及第 87 页星号注，接 §75](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=110>)

> sich selbst ungleich

弗雷格要用逻辑就能证成无物落在其下的概念，于是取「与自身不相等」。这个概念有确定界限，任给一个对象，它都不落在概念下。页下注另举「最大的真分数」。要证明这样的分数没有，就得先能使用相应的概念。定冠词却要求指出一个特定对象。

### 1889

推论　[`zeroIff`](../../PhilosophyLean/FregeRussellBooks.lean#L291)

一个概念的数为零，恰好当任取对象都不落在该概念下。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . count(C, F) = zero(C) ↔ (∀(a : A) . ¬F(a))
~~~

**范围**　零取自「与自身不相等」的数。若另一个概念还有一项，就不可能把它配到一个与自身不等的对象上。

### 1890

例证　[`noGreatestProper`](../../PhilosophyLean/FregeRussellBooks.lean#L4265)

没有最大的正真分数，因而满足这一条件的自然数对的数为零。

~~~text
∀(B : 𝒰[v]) (C : Counting(ℕ × ℕ, B)) . ¬(∃(p : ℕ × ℕ) . greatestProper(p)) ∧ count(C, greatestProper) = zero(C)
~~~

**范围**　取正分子、正分母且分子小于分母。无论给的是哪一对，将分子分母各加一都得到更大的真分数。页下注要求分清无实例的概念与借定冠词指物。

**相关校读证明**　[Frege.allBelowOne](../companion/Frege.md#s15)

## 两个空概念之间的配对

[§75，第 88–89 页，回读 §§71–72](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=112>)

> jede Beziehung

若两边都没有对象，§71 所说的两种不相容对任意关系都成立。§75 随即从中选相等关系，因为还须有 §72 的双向唯一性。若 G 下倒有一项，F 下无物，便没有 F 能同那一项配在一起。

### 1891

推论　[`emptyWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L4277)

若 F 空，给定任意 R，它配齐 F 与 G 恰好当 G 也空。相等关系本有双向唯一性，因此 F 与 G 等数也恰好当 G 空。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . (∀(x : A) . ¬F(x)) ⟶ (∀(G : A → Prop) . (∀(R : A → A → Prop) . covers(F, G, R) ↔ (∀(y : A) . ¬G(y))) ∧ uniqueBoth(Eq[α:=A]) ∧ (Equinumerous(F, G) ↔ (∀(y : A) . ¬G(y))))
~~~

**范围**　书中「任意关系」用于两侧覆盖。到需要双向唯一时，则取对一切对象都成立上述唯一条件的相等关系。

## 把零放在「等于零」之下

[§§76–78，第 89–91 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=113>)

> gleich 0 aber nicht gleich 0

§76 先用有一项的概念和去掉该项的概念说明紧接，暂缓使用暗含唯一性的定冠词。§77 用「等于零」和零作这一实例。去掉零后余下的概念的数是零，于是「等于零」的数紧接在零后，弗雷格将它定义为一。

### 1892

推论　[`afterZero`](../../PhilosophyLean/FregeRussellBooks.lean#L455)

数也可作原域对象时，凡直接接在零后面的数都等于一。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (a : A) . Next(C, zero(C), a) ⟶ a = one(C)
~~~

**范围**　「等于零」的数已给出一个直接后项，用紧接关系在后项一端的唯一性即可比较。

### 1893

例证　[`oneCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1478)

在前面的自然数域构造中，一由对象 2 代表。

~~~text
one(sameDomain) = 2
~~~

**范围**　空概念的数是代码 1，「等于代码 1」的数是代码 2。这里的等号说明这一套编号怎样实现 §77 的定义。

### 1894

推论　[`oneIff`](../../PhilosophyLean/FregeRussellBooks.lean#L335)

F 的数等于任一指定单项概念的数，恰当有一项落在 F 下，且凡两项落在 F 下便相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (F : A → Prop) . count(C, F) = count(C, λ(x : A) . x = a) ↔ (∃(x : A) . F(x)) ∧ (∀(x, y : A) . F(x) ⟶ F(y) ⟶ x = y)
~~~

**范围**　从数相等取得存在和唯一，是 §78 第 2、3 条。反向用第 4 条。指定单项取零时便接回 §77 的一。

## 紧接两端的唯一和前项的存在

[§78 第 5、6 条，第 91–92 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=114>)

> Hiermit ist noch nicht gesagt

前项相同时后项唯一，后项相同时前项也唯一。弗雷格在第 5 条末专门说，这还没有断定任给一个数便有另一项紧跟在它之后，或它紧跟在另一项之后。第 6 条先给出零以外各数有前项。关于后项，§§79–83 要另外构造。

### 1895

推论　[`nextUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L312)

若 n 和 k 都直接接在 m 后，二者相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m, n, k : B) . Next(C, m, n) ⟶ Next(C, m, k) ⟶ n = k
~~~

**范围**　分别在两个概念下取出一项，使所余的数都是 m。先将余下的实例配齐，再把取出的两项相配。

### 1896

推论　[`previousUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L317)

若 k 同时紧接在 m 和 n 后，m 与 n 相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m, n, k : B) . Next(C, m, k) ⟶ Next(C, n, k) ⟶ m = n
~~~

**范围**　先将数都是 k 的两边配齐。若待删两项原来没有配在一起，调换其中一边的配法再删。

### 1897

推论　[`preceding`](../../PhilosophyLean/FregeRussellBooks.lean#L307)

若 F 的数异于零，便有一项紧接在它之前。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F : A → Prop) . count(C, F) ≠ zero(C) ⟶ (∃(m : B) . Next(C, m, count(C, F)))
~~~

**范围**　由非零知 F 有实例。取出一项，余下概念的数就是一个直接前项。这里不要求 F 的数有限。

### 1898

推论　[`immediatePredecessorExactlyOffZero`](../../PhilosophyLean/FregeRussellBooks.lean#L4293)

紧接关系双向唯一。F 的数非零，恰好当有且只有一个数直接在它之前。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A,B)) . uniqueBoth(Counting.Next(C)) ∧ (∀(F : A → Prop) . Counting.count(C,F) ≠ Counting.zero(C) ↔ (∃(m : B) . Counting.Next(C,m,Counting.count(C,F)) ∧ (∀(k : B) . Counting.Next(C,k,Counting.count(C,F)) ⟶ k = m)))
~~~

**范围**　由第 6 条取前项，由第 5 条得其唯一。反向只须用到零没有前项，而这一点来自零的判准和紧接的定义。

## 用遗传性质说明系列中的跟随

[§§79–80，第 92–93 页，接 §81，参看《概念文字》式 84、98](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=116>)

> Wanderung unserer Aufmerksamkeit

若 x 的每个直接后项都具有 F，而且有 F 的各项沿关系再走一步仍有 F，那么 y 也有 F。对每个这样的 F 都成立，就说 y 在系列中跟随 x。§80 说，逐项移动注意力是一种查法，要看有多少时间、知道多少中间项。若已知 b 跟随 a、c 跟随 b，单凭定义便能推出 c 跟随 a。

### 1899

推论　[`reachInduction`](../../PhilosophyLean/FregeRussellBooks.lean#L397)

若 y 属于以 x 开始的系列，性质 P 在 x 成立且沿关系遗传，它就在 y 成立。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y : B) . Reach(R, x, y) ⟶ (∀(P : B → Prop) . P(x) ⟶ Hereditary(R, P) ⟶ P(y))
~~~

**范围**　§81 允许 y 就是 x。否则从 x 和遗传性先取得每个直接后项的 P，再用 §79。

### 1900

推论　[`pathIff`](../../PhilosophyLean/FregeRussellBooks.lean#L4318)

按全部遗传性质定义的跟随，等价于有一条从 x 到 y 的有限路径且至少走一步。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . Follows(R, x, y) ↔ (∃(k : ℕ) . travel(R, x, k + 1, y))
~~~

**范围**　用「从 x 有一条这样的路径通到这里」作遗传性质。反向按步数归纳。路径长使用已有的自然数，所以这项说明也借用了现代读者的算术。

### 1901

例证　[`tooFar`](../../PhilosophyLean/FregeRussellBooks.lean#L4338)

给定 n，按自然数后继关系，n＋1 跟随零，而从零出发走至多 n 步到不了 n＋1。

~~~text
∀(limit : ℕ) . [R : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . x + 1 = y] Follows(R, 0, limit + 1) ∧ (∀(k : ℕ) . k ≤ limit ⟶ ¬travel(R, 0, k, limit + 1))
~~~

**范围**　把 §80 所说的时间限制具体取成逐项查看的次数。所选的目标本来就在系列里，这里还可以算出到它恰要 n＋1 步。

### 1902

推论　[`restricted`](../../PhilosophyLean/FregeRussellBooks.lean#L9920)

在《概念文字》的重写演算中，能推出遗传性质从起点传到跟随项的条件句，也能合接两段跟随。再把起点自身算入，仍可按同一性质归纳。

~~~text
∀(A : 𝒰) (R : A → A → Prop) (P : A → Prop) (x, y, z : A) . D(H(R, P) ⟶ P(x) ⟶ S(R, x, y) ⟶ P(y)) ∧ D(S(R, x, y) ⟶ S(R, y, z) ⟶ S(R, x, z)) ∧ (Hereditary(R, P) ⟶ P(x) ⟶ Reach(R, x, y) ⟶ P(y))
~~~

**范围**　前两项分别调式 84 和 98，D 记有一份演算内的证明。末一项用保真性将式 84 用到含起点的系列。

### 1903

推论　[`exhaustion`](../../PhilosophyLean/FregeRussellBooks.lean#L9931)

以 f 作一步，从 r 出发的归纳对整个对象域有效，当且仅当每个对象都属于以 r 开始的系列。

~~~text
∀(A : 𝒰) (f : A → A) (r : A) . (∀(P : A → Prop) . P(r) ⟶ (∀(x : A) . P(x) ⟶ P(f(x))) ⟶ (∀(x : A) . P(x))) ↔ (∀(x : A) . Reach(λ(u, v : A) . f(u) = v, r, x))
~~~

**范围**　正向把「从 r 可达」本身用作归纳性质。反向对每一个已在这条系列中的对象应用遗传性。

## 以某物结尾的系列

[§81，第 94 页及星号注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=117>)

> der mit y endenden

y 跟随 x，或者 y 正是 x，x 就属于以 y 结尾的系列。星号注指出，若 n 根本不是数，以 n 结尾的自然数列里仍有 n 自身。因为紧接关系的两端都是数，不能再由前一条款带进别项。

### 1904

推论　[`outsider`](../../PhilosophyLean/FregeRussellBooks.lean#L4355)

若 b 从来不是任何概念的数，以 b 结尾的自然数列便只收 b，也没有任何数紧接在 b 后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (b : B) . (∀(F : A → Prop) . count(C, F) ≠ b) ⟶ (λ(x : B) . Reach(Next(C), x, b)) = (λ(x : B) . x = b) ∧ (∀(n : B) . ¬Next(C, b, n))
~~~

**范围**　要有别项走到 b，最后一步势必让 b 成为某个概念的数。以 b 开始走一步时，它也得是去掉一项后的数。

## 从以 a 结尾的系列去掉 a

[§§82–83，第 94–96 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=118>)

> mit d endenden

§82 要证的是，以 n 结尾的自然数列的数紧接在 n 后。§83 说明所需条件从何而来。若 a 紧接 d，去掉 a 后要留下恰好以 d 结尾的那一段。为此须排除 a 早已在前段里。于是证明回到从零起的列，先证其中没有一项跟随自己。

### 1905

推论　[`noCycle`](../../PhilosophyLean/FregeRussellBooks.lean#L425)

若 n 是从零可达的数，就不能沿着紧接关系走至少一步又回到 n。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (n : B) . Finite(C, n) ⟶ ¬Follows(Next(C), n, n)
~~~

**范围**　从零起归纳。零没有直接前项。若某个后项能绕回自身，直接前项的唯一性就把这样的跟随关系带回前项。

### 1906

推论　[`cutSegment`](../../PhilosophyLean/FregeRussellBooks.lean#L437)

若 a 有限又紧接 d，从以 a 结尾的系列删去 a，所余恰是以 d 结尾的系列。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (d, a : B) . Finite(C, a) ⟶ Next(C, d, a) ⟶ without(λ(x : B) . Reach(Next(C), x, a), a) = (λ(x : B) . Reach(Next(C), x, d))
~~~

**范围**　从左向右，对末一步使用直接前项的唯一性。从右向左须用 a 不跟随自身，才能排除前段里还有 a。d 自身仍在前段。

### 1907

推论　[`noLast`](../../PhilosophyLean/FregeRussellBooks.lean#L461)

若能在同一个对象域内计数，每个有限数 n 都有一个直接后项，就是以 n 为末项的系列的数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (n : A) . Finite(C, n) ⟶ Next(C, n, nextCount(C, n))
~~~

**范围**　以零结尾时只收零。归纳时把「是有限数」同待证性质一起保留，用前一条删去新末项。此处以数为对象来数，正用到同域条件。

## 有限数全体的数

[§§83–85，第 96–98 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=119>)

> eine endliche Anzahl

弗雷格用 ∞₁ 表示「有限数」这个概念的数。若它有限，就不跟随自己。第 96 页说可以证明它却跟随自己，随即以配对说明等式「F 的数是 ∞₁」的意义。这里补那项证明。把每个有限数送到它的直接后项，就能把有限数全体同去掉零的有限数配齐。依 §76，∞₁ 紧接自己，因而也跟随自己。§85 说明他称为 Anzahl 的东西，康托尔称为 Mächtigkeit。

### 1908

推论　[`infiniteCount`](../../PhilosophyLean/FregeRussellBooks.lean#L490)

让数也作所计对象，有限数全体的数就紧接它自身，而且不在有限数列中。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . Next(C, count(C, Finite(C)), count(C, Finite(C))) ∧ ¬Finite(C, count(C, Finite(C)))
~~~

**范围**　取「有限数」和零作见证。去掉零前后等数，依 §76 正给出紧接。再用 §83 所说有限数不能跟随自己。

### 1909

推论　[`fixedEnd`](../../PhilosophyLean/FregeRussellBooks.lean#L4371)

若 k 紧接自身，则以 k 为末项的整个系列只收 k。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (k : B) . Next(C, k, k) ⟶ (λ(x : B) . Reach(Next(C), x, k)) = (λ(x : B) . x = k)
~~~

**范围**　直接前项的唯一性使每个紧接在 k 前面的数都等于 k。沿跟随关系向前追，这一情形保持下去。

### 1910

例证　[`finiteRestriction`](../../PhilosophyLean/FregeRussellBooks.lean#L4382)

取有限数全体之数 k。它紧接自身，以它为末项的系列的数却是一，而一不紧接 k。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . [k : A ≔ count(C, Finite(C))] Next(C, k, k) ∧ nextCount(C, k) = one(C) ∧ ¬Next(C, k, nextCount(C, k))
~~~

**范围**　这说明 §83 为什么给第 82 节的命题加上「n 在从零起的数列中」这一限制。此处已有直接后项，失效的是用末段计数指出它的办法。

### 1911

例证　[`infinityCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1488)

在给定的自然数域构造中，有限数全体的数用 0 代表。0 紧接 0，且 0 不属这里的有限数列。

~~~text
count(sameDomain, Finite(sameDomain)) = 0 ∧ Next(sameDomain, 0, 0) ∧ ¬Finite(sameDomain, 0)
~~~

**范围**　模型的有限数已经用尽所有正编号。被解释的数零由编号 1 代表，所以这两处的 0 都是代表 ∞₁ 的编号。

## 数本身也在计数域中

[§§82–83，第 94–96 页，回接 §§68、77。对读罗素第十三章第 132 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=117>)

> die Anzahl, welche dem Begriffe

§77 用零作所数对象。到 §82，同样做法用在从零到各个有限数的系列上。若每一步所得的数仍可置于概念之下去数，又有前段的无环性，就能在原对象域中逐一指出无限多项。补证用罗素设全域只有九个个体的算例。九和十的后继都是空类。把同一计算推广到任意有限域，便能看出在原域中给所有数外延指定互异代表的困难。

### 1912

推论　[`forcesInfinity`](../../PhilosophyLean/FregeRussellBooks.lean#L1578)

若有同域计数，就能在原对象域中构成一条按自然数编号、各项互异的列。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . Supply(λ(x : A) . ⊥)
~~~

**范围**　依次取有限数的代表。Supply 在这里不排除任何对象，重复会使一个有限数跟随自身。

### 1913

推论　[`finiteDomainImpossible`](../../PhilosophyLean/FregeRussellBooks.lean#L1583)

任给 k，k 个对象组成的域不可能对自身所有数外延各给一个互异的原域代表。

~~~text
∀(k : ℕ) . ¬EncodableNumbers(Fin(k))
~~~

**范围**　若有这样的指派，就有同域计数，从而能在这 k 个位置中放入无限多项。结论也包括空域，讨论只限于把数放回原域的要求。

## 先奇后偶和第一个偶数的前项

[§§85–86，第 97–99 页，尤见 1884 年本第 98 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=121>)

> unmittelbar der 0 vorhergehen

弗雷格说，若按康托尔所谓相继，先列全体奇数再列全体偶数，第一个偶数在十三之后，却没有紧挨在它之前的一项。第 98 页同段先写「有限正整数」，举例却以 0 为第一个偶数。这里先随例文保留零，再按从一开始的读法复核。第 99 页他肯定康托尔的工作为较高的势开辟了算术途径。

### 1914

推论　[`lastEdge`](../../PhilosophyLean/FregeRussellBooks.lean#L407)

若 y 在 R 系列中跟随 x，就有一项 z，它自身是 x 或跟随 x，并有直接从 z 到 y 的一步。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y : B) . Follows(R, x, y) ⟶ (∃(z : B) . Reach(R, x, z) ∧ R(z, y))
~~~

**范围**　第 98 页只要求指出直接前项。把这个前项还在以 x 开始的系列中一并作为遗传性质来证，就得到所列形式。

### 1915

校读　[`twoReadings`](../../PhilosophyLean/FregeRussellBooks.lean#L4422)

先列奇数后列偶数。若计入零，十三在零之前，却不能由十三沿逐项紧接走到零。若从一起列，零不在其中，同一情形发生在二。

~~~text
(oddFirst(0, 13, 0) ∧ ¬Follows(adjacent(oddFirst(0)), 13, 0)) ∧ ¬oddFirst(1, 13, 0) ∧ oddFirst(1, 13, 2) ∧ ¬Follows(adjacent(oddFirst(1)), 13, 2)
~~~

**范围**　原书本页同时有 positiven ganzen Zahlen 和「0 auf 13」。第一项照原例保留零。第二项说明把论域限在从一起的正整数时，弗雷格所举的差异仍在。

**相关校读证明**　[Frege.noEnumeration](../companion/Frege.md#s16) · [Frege.labelConvention](../companion/Frege.md#s17) · [Frege.afterTheOdds](../companion/Frege.md#s22) · [Frege.wellOrderedDifference](../companion/Frege.md#s23)

## 五份液体再倒入两份

[§9，第 13 页，§17，第 23–24 页，§87，第 99 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=36>)

> Volumänderung

弗雷格批评穆勒把加号直接读成物体的部分同整体的关系。把两份液体倒进五份液体，若有化学作用使体积改变，五加二等于七这道数式照旧成立，混合后有七份液体的断言却要另查。§87 说算术的规律也管自然规律，理由在于自然规律本身是判断。这里把应用所需的条件写在同一个例子里。

### 1916

例证　[`sevenMeasuresOfLiquid`](../../PhilosophyLean/FregeRussellBooks.lean#L4432)

两份量好的液体分别占五个和两个体积单位。在同一单位下，混合后占七个单位，当且仅当混合保持两液原来的总体积。

~~~text
∀(A : 𝒰[u]) (volume : A → ℕ) (first, second, mixture : A) . volume(first) = 5 ⟶ volume(second) = 2 ⟶ (volume(mixture) = 7 ↔ volume(mixture) = volume(first) + volume(second))
~~~

**范围**　用自然数表示这次测量所取的整单位。数式在等号右边化简，混合是否保持总体积留在对实物的判断中。

## 平面上沿既有的界线围出区域

[§88，第 99–101 页，尤见第 100 页双星号注，电子本注 103](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=123>)

> schon gegebenen Linien

弗雷格说，康德用主词概念包含谓词概念来说明分析判断时，想到的是全称肯定判断。当主词是个别对象，或所作的是存在判断时，已经不能在同一意义上说主词概念。若用并列的标志规定概念，便像沿平面上已有的界线围出公共区域。页下注还提到「或」。弗雷格认为，在函数连续性等定义中，各项规定的结合更为紧密。下面先把边界的比方写明，再以先前定义过的紧接为例，说明几个规定怎样合在一处使用。

### 1917

推论　[`boundaryFromConstituentMarks`](../../PhilosophyLean/FregeRussellBooks.lean#L4468) · [C25](../../READINGS.md#c25)

给定一点及其邻域，邻域能两两取交。若有限次取交、并所得的区域在此点有边界，就有一项实际用到的标志也在此点有边界。

~~~text
∀(A, I : 𝒰[u]) (test : I → A → Prop) (N : (A → Prop) → Prop) (x : A) (m : Marks(I)) . (∀(U, V : A → Prop) . N(U) ⟶ N(V) ⟶ N(λ(y : A) . U(y) ∧ V(y))) ⟶ boundaryAt(N,x,λ(y : A) . satisfies(test,y,m)) ⟶ (∃(i : I) . usedMark(i,m) ∧ boundaryAt(N,x,test(i)))
~~~

**范围**　将界点写为每个邻域内都有一点同本点的归属不同。若两项各在一个邻域中归属不变，它们在两个邻域的交内都不变，因而合取、析取也不变。逐层回推到原有标志。

### 1918

推论　[`successionByDeletingFromTheGivenConcept`](../../PhilosophyLean/FregeRussellBooks.lean#L12240) · [C27](../../READINGS.md#c27)

G 的数紧接在 F 的数之后，恰当能在 G 之下取出一项，使余下的概念与 F 等数。

~~~text
∀(A, B : 𝒰) (C : Counting(A,B)) (F, G : A → Prop) . Counting.Next(C,Counting.count(C,F),Counting.count(C,G)) ↔ (∃(x : A) . G(x) ∧ Equinumerous(without(G,x),F))
~~~

**范围**　§76 给出的见证可以是另一个与 G 等数的概念。借配对把原来取出的对象移到 G 下，两端各去一项，余下的仍可配齐，才得到关于指定的 G 的说法。

## 合用零和紧接的定义来确定一

[§88，第 100–101 页，回读 §§74–78 第 87–91 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=124>)

> aus allen zusammen

从一个定义逐项检查并排的标志，有时找不出后来推出的命题。弗雷格举出要合用好几项定义才得出结论的情形。回看他在 §77 做过的推理，先要知道哪个概念的数是零，还要按 §76 解开紧接关系，才看出「等于零」的数紧接在零之后。以下把这几项合起来，并追到 §78 留给读者的几个命题。

### 1919

推论　[`oneFromRemovalOfZero`](../../PhilosophyLean/FregeRussellBooks.lean#L9781)

从「等于零」下去掉零，所得概念的数是零。所以一紧接在零后，且紧接零的数恰为一。

~~~text
∀(A : 𝒰) (C : Counting(A,A)) . Counting.count(C,without(λ(x : A) . x = Counting.zero(C),Counting.zero(C))) = Counting.zero(C) ∧ Counting.Next(C,Counting.zero(C),one(C)) ∧ (∀(n : A) . Counting.Next(C,Counting.zero(C),n) ↔ n = one(C))
~~~

**范围**　由 §75 的零判准算去掉一项后的数，再按 §76 用零和「等于零」作见证。末一项把 §77 的存在同 §78 第 1 条的唯一合在一起。

### 1920

推论　[`removingTheOnlyObject`](../../PhilosophyLean/FregeRussellBooks.lean#L9795)

一个概念的数是一，当且仅当能从它之下取出一项，去掉该项后所得概念的数是零。

~~~text
∀(A : 𝒰) (C : Counting(A,A)) (F : A → Prop) . Counting.count(C,F) = one(C) ↔ (∃(x : A) . F(x) ∧ Counting.count(C,without(F,x)) = Counting.zero(C))
~~~

**范围**　正向用 §78 第 2、3 条，取出的一项以外再没有对象。反向将所取对象和余下概念的数代入 §76，便能用紧接零的数的唯一性。

### 1921

推论　[`predecessorOfOne`](../../PhilosophyLean/FregeRussellBooks.lean#L9839)

任给 m，m 紧邻在一之前恰好是说 m 等于零。没有 m 紧邻在零之前。

~~~text
∀(A : 𝒰) (C : Counting(A,A)) (m : A) . (Counting.Next(C,m,one(C)) ↔ m = Counting.zero(C)) ∧ ¬Counting.Next(C,m,Counting.zero(C))
~~~

**范围**　一的前项由「等于零」给出，再用 §78 第 5 条在前项一端的唯一性。若零也有前项，按定义就有一项落在数为零的概念下。

## 比较定理在 §91 的分析判断论证中所起的作用

[《算术基础》§§89–91，第 101–104 页，103 页双星号注引《概念文字》式 133。另见该书第 58、62 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=126>)

> eindeutig ist

弗雷格同意康德对几何真理的看法。在算术上，§90 只说已有的举证使分析性显得可信。一个看似直接的转折，逐步补全时有可能显出取自直观的公理。§91 从 1879 年书里拈出一个确已逐步证得的判断。用了哪一条关系、对它另加了什么条件，决定了所证的范围。

### 1922

推论　[`removeFirst`](../../PhilosophyLean/FregeRussellBooks.lean#L1745)

若同一起点的直接结果总相同，且 y 是 x 的直接结果，那么每个跟随 x 的 z 或等于 y，或跟随 y。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(a, b, c : A) . R(a, b) ⟶ R(a, c) ⟶ b = c) ⟶ (∀(x, y, z : A) . R(x, y) ⟶ Follows(R, x, z) ⟶ Reach(R, y, z))
~~~

**范围**　在「跟随」的定义中取「属于始于 y 的系列」。单值给出第一层，后一种性质的遗传保证它传到 z。式 124 将这两步分开推出。

### 1923

推论　[`formula133`](../../PhilosophyLean/FregeRussellBooks.lean#L1752)

若关系单值，且 m、y 都跟随 x，则 m 跟随 y，或 y 与 m 相同，或 y 跟随 m。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(a, b, c : A) . R(a, b) ⟶ R(a, c) ⟶ b = c) ⟶ (∀(x, m, y : A) . Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y))
~~~

**范围**　这里固定 y，向 m 传递整个析取，直接证第 103 页的说法。1879 年式 133 固定 m，以复合条件句表示可比较。逐式证明见 n133。

### 1924

例证　[`branchesOfAFamily`](../../PhilosophyLean/FregeRussellBooks.lean#L2367)

以「后项是前项的孩子」为关系，若有两个不同的孩子，他们都跟随同一亲本，所取关系也就不是单值的。

~~~text
∀(A : 𝒰[u]) (child : A → A → Prop) (parent, y, z : A) . child(parent,y) ⟶ child(parent,z) ⟶ y ≠ z ⟶ Follows(child,parent,y) ∧ Follows(child,parent,z) ∧ ¬(∀(p, m, n : A) . child(p,m) ⟶ child(p,n) ⟶ m = n)
~~~

**范围**　第 58 页先定 Λ(M,N) 的方向，第 62 页脚注用家谱说明跟随可有分枝。到式 133，单值另作前件。这里分别由亲子关系推出跟随，由孩子相异排除单值。

## 将复合性质传给后项

[《概念文字》§27，第 65 页式 83，参看 §§29–31，第 74、80 页式 109、124](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=76>)

式 83 把「若无 h 则有 g」整个代入遗传与跟随。式 109 说明属于某一系列也是遗传性质，式 124 正用它来指定从第一层传出去的内容。此组把关键几步译成日常用的条件句和同一式。下文 n 字头各项依次保留原式的条件顺序。

### 1925

推论　[`line83`](../../PhilosophyLean/FregeRussellBooks.lean#L5630)

若「非 h 则 g」沿 R 遗传，y 又跟随有 h 的 x，那么 y 若无 h 就有 g。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (h, g : A → Prop) . Hereditary(R, λ(t : A) . EitherOf(h(t), g(t))) ⟶ Follows(R, x, y) ⟶ h(x) ⟶ EitherOf(h(y), g(y))
~~~

**范围**　起点已有 h。用式 36 可得在 x 若无 h 则有 g，再用式 82。简证把 y 的跟随移到 h(x) 前。

### 1926

推论　[`line109`](../../PhilosophyLean/FregeRussellBooks.lean#L5682)

「属于始于 m 的系列」这一性质沿 R 遗传。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (m : A) . Hereditary(R, Weak(R, m))
~~~

**范围**　从首项直接往下走，或在已跟随的项上再走一步，所得都跟随 m，因而仍属于这一系列。这里把同一写作 m 等于当项，印本把当项写在左边。

### 1927

推论　[`line124`](../../PhilosophyLean/FregeRussellBooks.lean#L5726)

若从 x 直接到 z，R 单值，m 又跟随 x，则 m 在始于 z 的系列中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ Follows(R, x, m) ⟶ Weak(R, z, m)
~~~

**范围**　原式的 y、x 在这里写作 x、z。单值让 x 的每个直接结果都恰是 z。式 110 把这一层的所属传给 m。

## 固定 m 后传递可比较性

[《概念文字》§31，83–87 页，129–133 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=94>)

> Wenn das Verfahren f eindeutig ist

若 y 在 m 之前，单值条件使得 m 必在以 y 的直接结果为首的系列中。若 y 已在始于 m 的系列里，沿一步仍留在其中。式 129 合并两路。到了式 133，代入 83 的正是这一整个可比较的条件。

### 1928

推论　[`line129`](../../PhilosophyLean/FregeRussellBooks.lean#L5759)

若 x 直接通到 z，关系单值，且 x 可与 m 比较，则 z 也可与 m 比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ Comparable(R, m, x) ⟶ Comparable(R, m, z)
~~~

**范围**　比较写作「若 m 不跟随该项，该项便属于始于 m 的系列」。式 128 留下的一路由式 111 补入。

### 1929

推论　[`line133`](../../PhilosophyLean/FregeRussellBooks.lean#L5786)

若关系单值，y 与 m 都跟随 x，则 y 可以同 m 比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . Unique(R) ⟶ Follows(R, x, y) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, y)
~~~

**范围**　把式 83 的 h(t) 读成 m 跟随 t，g(t) 读成 t 属于始于 m 的系列。简证先给 y 的跟随，原式先给 m 的跟随。

### 1930

推论　[`reading1884`](../../PhilosophyLean/FregeRussellBooks.lean#L5791)

若关系单值，m、y 均跟随 x，那么 y 在 m 以前，与 m 相同，或在 m 以后。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . Unique(R) ⟶ Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**范围**　两次从「若非 p 则 q」读回「p 或 q」，用经典逻辑。第 103 页这样说开了原式中「属于始于 m 的系列」所含的两种可能。

## 九条起式和分离所接的前件

[《概念文字》§§6、11、13–14，第 7–10、19–22、25–26 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=37>)

> Kern bilden, ist neun

第 26 页按用到的记号把九个起点依次列为 1、2、8，28、31、41，52、54，58。除分离外，后面还要在判断内部用德文字母标明概括的范围。D 按命题登记这些推演。要逐行复查字母代入和横线下的分离，还可对读保留构式的重演。

### 1931

推论　[`sound`](../../PhilosophyLean/FregeRussellBooks.lean#L6920)

对任意命题 p，若有 D 中的推演，按这里采用的解释便有 p。

~~~text
∀(p : Prop) . D(p) ⟶ p
~~~

**范围**　对推演构造作归纳。第 31 式用经典反证，内容同一用 Lean 的等号，三种概括各自保留外面的条件。要核对证法还须逐行查看，单有 p 并未记下字母的代入。

**相关校读证明**　[Frege.extensionalShortcut](../companion/Frege.md#s24)

### 1932

推论　[`n5`](../../PhilosophyLean/FregeRussellBooks.lean#L6945) · [初版式 5](../Replay-lines.md#n5)

由 a 得 b，由 c 得 a，便可由 c 得 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (c ⟶ a) ⟶ c ⟶ b)
~~~

**范围**　D 中的字母 a、b、c 依次对应印本 b、a、c。第 33 页用电流和磁性的关系说明这种接法。

### 1933

推论　[`n20`](../../PhilosophyLean/FregeRussellBooks.lean#L6960) · [初版式 20](../Replay-lines.md#n20)

若依次有 a、b、c 可以得 d，而 d 可以得 e，那么给出 a、b、c 即可得 e。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ (d ⟶ e) ⟶ a ⟶ b ⟶ c ⟶ e)
~~~

**范围**　保留前面三个位置。第 121、125 式用它改换单值条件下长句的末项。

### 1934

推论　[`n51`](../../PhilosophyLean/FregeRussellBooks.lean#L6994) · [初版式 51](../Replay-lines.md#n51)

若由 a、b 可得 c，由 d 也可得 c，那么给出 a 和「非 b 则 d」即可得 c。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (d ⟶ c) ⟶ a ⟶ (¬b ⟶ d) ⟶ c)
~~~

**范围**　第 128 式中 a 要取单值，b 取 m 跟随 y，d 取 y 属于始于 m 的系列。两路推出的 c 还保留了从 y 到 x 这一步作条件。

## 用全称式取对象和性质的实例

[《概念文字》第 54、65、71 页式 68、83、96，连看第 58、62、77 页式 70、77、116](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=65>)

第 68 式可以将一个已断定的内容换回与它相同的全称式，再取实例。到第 70 式，被选定的是对象。到第 77 式，选定的是性质。性质本身又可以是复合的，第 83 式给出一个在书末还会用到的例子。

### 1935

推论　[`n68`](../../PhilosophyLean/FregeRussellBooks.lean#L7022) · [初版式 68](../Replay-lines.md#n68)

若「所有 t 都有 P」与 b 内容同一，又有 b，即得 P(x)。

~~~text
∀(b : Prop) (A : 𝒰) (P : A → Prop) (x : A) . D((∀(t : A) . P(t)) = b ⟶ b ⟶ P(x))
~~~

**范围**　D 用命题相等记录全称式与 b 的内容同一。保留记号的重演另把内容同一单列成构式，能看出换入的是哪一边。

### 1936

推论　[`n83`](../../PhilosophyLean/FregeRussellBooks.lean#L7053) · [初版式 83](../Replay-lines.md#n83)

若「非 P 则 Q」整体沿 R 遗传，又有 P(x)、y 跟随 x，以及非 P(y)，则得 Q(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P, Q : A → Prop) (R : A → A → Prop) . D(H(R, λ(t : A) . ¬P(t) ⟶ Q(t)) ⟶ P(x) ⟶ S(R, x, y) ⟶ ¬P(y) ⟶ Q(y))
~~~

**范围**　第 65 页用 h 和 g。第 133 式里要换入的两项分别是「m 跟随 t」和「t 属于始于 m 的系列」。

### 1937

推论　[`n96`](../../PhilosophyLean/FregeRussellBooks.lean#L7076) · [初版式 96](../Replay-lines.md#n96)

若 y 跟随 x，z 又是 y 的一个直接结果，则 z 跟随 x。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(S(R, x, y) ⟶ R(y, z) ⟶ S(R, x, z))
~~~

**范围**　第 97 式将这一步收为「跟随 x」具有遗传性，第 98 式再推广到两个跟随的接续。

## 以第一步的结果为首项

[《概念文字》§§29–31，第 71–83 页，式 99–129](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=85>)

> vererbt sich in der f-Reihe

属于始于 x 的系列，包括首项本身。若从 y 一步到 x，在单值条件下，y 的所有直接结果都已经属于这个系列。再据 109 知道所属会遗传，便能把 y 的所有后项都纳入。这是 129 中处理 m 跟随 y 那一路的根据。

### 1938

推论　[`n109`](../../PhilosophyLean/FregeRussellBooks.lean#L7096) · [初版式 109](../Replay-lines.md#n109)

「属于始于 x 的系列」这一性质沿 R 遗传。

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(H(R, W(R, x)))
~~~

**范围**　第 108 式换字后概括两个位置，依 75 收入 H。W 按原式写成「若未跟随，便与首项相同」。

### 1939

推论　[`n124`](../../PhilosophyLean/FregeRussellBooks.lean#L7125) · [初版式 124](../Replay-lines.md#n124)

若 R 单值，从 y 经 R 一步到 x，m 又跟随 y，那么 m 属于始于 x 的系列。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

**范围**　第 123 式把 122 里的 v 概括到所有直接结果，110 接上从这一层传到所有后项的推理。

### 1940

推论　[`n129`](../../PhilosophyLean/FregeRussellBooks.lean#L7132) · [初版式 129](../Replay-lines.md#n129)

若 R 单值，y 与 m 可比较，且从 y 经 R 一步到 x，那么 x 与 m 可比较。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**范围**　C 的第一参数固定为 m。把 y、x 两个位置先后概括，才得到 131 要用的遗传性。

## 从第 133 式到《算术基础》的三种情形

[《概念文字》§31，第 86–87 页，《算术基础》§§83–84、91，第 96–97、103–104 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=126>)

> oder fällt mit ihm zusammen

1879 年释语把 y 列在始于 m 的系列里，或列在 m 前。五年后弗雷格将属于该系列说开为相同与跟随。要把三种情形进一步分开，可以用他在 §83 对有限数提出并要求证明的无环性。紧接着的 §84 又有 ∞₁ 跟随自身的情形。

### 1941

推论　[`n133`](../../PhilosophyLean/FregeRussellBooks.lean#L7138) · [初版式 133](../Replay-lines.md#n133)

若 R 单值，m 跟随 x，y 也跟随 x，则只要 m 不跟随 y，y 就属于始于 m 的系列。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y))
~~~

**范围**　第 83 式代入两种系列性质，接第 132 式。末尾的 C 仍按条件句写。第 86 页列图式，第 87 页接完释语。

**相关校读证明**　[Frege.cycleThroughNext](../companion/Frege.md#s29)

### 1942

推论　[`backTo1884`](../../PhilosophyLean/FregeRussellBooks.lean#L7156)

以第 133 式作根据，若关系单值且 m、y 均跟随 x，则 y 在 m 之前，或 y 等于 m，或 y 在 m 之后。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . Unique(R) ⟶ Follows(R, x, m) ⟶ Follows(R, x, y) ⟶ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**范围**　用 singleOrder、strictOrder 对回单值和跟随的写法，用 includeOrder 拆开含首项的系列，再以同一的对称性把 y 写在前面。

### 1943

推论　[`exclusiveOnFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L7167)

取数的紧接关系，若 y、m 都跟随 x，且 y 是有限数，两方向及同一三种情形便有且只有一种成立。

~~~text
∀(A : 𝒰) (x, y, m : A) (K : Counting(A, A)) . Follows(Next(K), x, y) ⟶ Follows(Next(K), x, m) ⟶ Finite(K, y) ⟶ Follows(Next(K), y, m) ∧ y ≠ m ∧ ¬Follows(Next(K), m, y) ∨ y = m ∧ ¬Follows(Next(K), y, m) ∧ ¬Follows(Next(K), m, y) ∨ Follows(Next(K), m, y) ∧ y ≠ m ∧ ¬Follows(Next(K), y, m)
~~~

**范围**　这是把 §91 用到 §83 的推论。有限性只给 y 就足以排除经 y 的环，因而也足以排除任意两项并存。

### 1944

推论　[`numberOfFiniteNumbers`](../../PhilosophyLean/FregeRussellBooks.lean#L5798)

F 下的对象与有限数一一配对，恰当 F 的数是 ∞₁，跟随自身且不在有限数列中。

~~~text
∀(A : 𝒰[u]) (C : Counting(A,A)) (F : A → Prop) . Equinumerous(F,Counting.Finite(C)) ↔ Counting.count(C,F) = Counting.count(C,Counting.Finite(C)) ∧ Follows(Counting.Next(C),Counting.count(C,F),Counting.count(C,F)) ∧ ¬Counting.Finite(C,Counting.count(C,F))
~~~

**范围**　§84 以配对说明等式的意义。跟随自己和无限是已经证得的后果。反向只需这条等式，就能找回配对。

## 人的后代与逐颗取去的豆子

[《概念文字》§§24、26–27，第 58、62、64 页，式 69、76、81](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=75>)

> der Unbestimmtheit des Begriffes

第 58 页用人的孩子说明怎样读「遗传」。第 64 页又把性质换成「是一堆豆子」，把一步换成恰好取去一颗。只要起头有这性质而且每一步都传得下去，连只剩一颗、乃至一颗不剩时也得说是堆。弗雷格在这里指出，恰有些情形因「堆」的不确定而无法判断。证明只展开他所说的条件句。

### 1945

例证　[`descentFromHumanParents`](../../PhilosophyLean/FregeRussellBooks.lean#L5844)

若人的每个孩子都是人，则以亲子关系论跟随时，人的每个后代都是人。

~~~text
∀(A : 𝒰[u]) (child : A → A → Prop) (human : A → Prop) (parent, desc : A) . (∀(m, n : A) . human(m) ⟶ child(m,n) ⟶ human(n)) ⟶ human(parent) ⟶ Follows(child,parent,desc) ⟶ human(desc)
~~~

**范围**　第 58 页只用这个例子解释遗传。这里将它代入第 64 页解说的式 81。即使家谱有分枝，第一层也已包括所有孩子。

### 1946

例证　[`heapAfterRemovals`](../../PhilosophyLean/FregeRussellBooks.lean#L5878)

把一堆豆子逐颗列出，起初至少有一颗。若每次取去一颗都保留「是堆」，则剩一颗和一颗不剩的情形都得算作堆。

~~~text
∀(A : 𝒰[u]) (a : A) (xs : List(A)) (heap : (A → Prop) → Prop) . once(List.cons(a,xs)) ⟶ heap(entries(List.cons(a,xs))) ⟶ Hereditary(takeBean,heap) ⟶ (∃(b : A) . heap(λ(t : A) . t = b)) ∧ heap(λ(_ : A) . False)
~~~

**范围**　按第 64 页追出条件的两个后果。演算把「是堆」当成给定谓词，把它的遗传性留作前提。原文所说有些情形尚不能判断，关乎整条前提能否成立。

## 以一次推断省写几次分离

[《算术基础》§91，第 104 页单星号注。参看《概念文字》序第 VII 页和 §6](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=127>)

> unsere Kenntnisse erweitern

弗雷格在序中说，先让推断方式尽量简单，应用时可以把已有的间接过渡改作直接过渡。这里举两项省写，分别将同一传递和第 133 式接收几个前件的过程合成一步。它们是本次读解所取的例子。再回看 §6 的二加二，省写时仍须把结合律的一例用在换行处。

### 1947

推论　[`expand`](../../PhilosophyLean/FregeRussellBooks.lean#L9881)

由 D 中原有的推演、分离和这两项省写逐层组成的短证，都可展开成同结论的 D 推演。

~~~text
∀(p : Prop) . Brief(p) ⟶ D(p)
~~~

**范围**　对短证的构造归纳。相等传递用第 52 式，把另一条等式中的一端换去。比较用第 133 式，依次接收单值与两项跟随。

### 1948

推论　[`shorter`](../../PhilosophyLean/FregeRussellBooks.lean#L9888)

在这里规定的省写下，有短证与有 D 推演等价。

~~~text
∀(p : Prop) . Brief(p) ↔ D(p)
~~~

**范围**　一个方向逐层展开，另一方向把已有推演直接纳入。要计实际省了几步，可看保留构式的 Short 展开。

### 1949

推论　[`expandTheAdditionOfTwoAndTwo`](../../PhilosophyLean/FregeRussellBooks.lean#L9893)

以三条数的等式和移括号的一例的短证为前提，可展开出二加二等于四的 D 推演。

~~~text
∀(A : 𝒰) (add : A → A → A) (one, two, three, four : A) . Brief(two = add(one,one)) ⟶ Brief(add(two,add(one,one)) = add(add(two,one),one)) ⟶ Brief(add(two,one) = three) ⟶ Brief(add(three,one) = four) ⟶ D(add(two,two) = four)
~~~

**范围**　先用第 52 式替换后一个二，再接移括号的等式。下行将二加一换成三，最后接三加一等于四。这里把 §91 的省写用回 §6 的计算。

## 欧几里得在 AC 上所取的点

[《算术基础》§94，第 105–106 页，参 §§97、102，第 108、112 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=129>)

> auf der grössern Seite AC ein Stück AD gleich der kleinern Seite AB

汉克尔说数学家只把逻辑上不可能的数看作不可能。弗雷格在 §94 追到证明中实际取用的东西。《几何原本》第一卷第十八题要证三角形大边所对的角较大，须能在 AC 上取 AD＝AB，又须能连 BD。第 106 页先印 AB，后一句缩成 B。下式依前一句，分开截取和连线两个步骤。

### 1950

推论　[`euclidCutAndJoin`](../../PhilosophyLean/FregeRussellBooks.lean#L4515)

在 AC 较长的三角形中，给出能在 A、C 间截得 AD＝AB 和能连接 BD 两项条件。再用等腰三角形的底角相等、外角与内角及整角与部分角的比较，得到 ∠ABC 大于 ∠ACB。

~~~text
∀(P, L, M, V : 𝒰[u]) (A, B, C : P) (between : P → P → P → Prop) (length : P → P → M) (joins : L → P → P → Prop) (angle : P → P → P → V) (larger : V → V → Prop) . (∃(D : P) . between(A,D,C) ∧ length(A,D) = length(A,B)) ⟶ (∀(D : P) . between(A,D,C) ⟶ (∃(l : L) . joins(l,B,D))) ⟶ (∀(D : P) (l : L) . between(A,D,C) ⟶ joins(l,B,D) ⟶ length(A,D) = length(A,B) ⟶ angle(A,B,D) = angle(A,D,B)) ⟶ (∀(D : P) (l : L) . between(A,D,C) ⟶ joins(l,B,D) ⟶ larger(angle(A,D,B),angle(A,C,B)) ∧ larger(angle(A,B,C),angle(A,B,D))) ⟶ (∀(x,y,z : V) . larger(x,y) ⟶ larger(y,z) ⟶ larger(x,z)) ⟶ larger(angle(A,B,C),angle(A,C,B))
~~~

**范围**　AC 较长是原段背景，式中只给可截取这一条件。由 AD＝AB 得 ∠ABD＝∠ADB。∠ABC 大于前者，后者大于 ∠ACB。弗雷格写到截取和连线。为接到结论，补证把其余几何关系列作前提。

## 汉克尔的差号与弗雷格的两道方程

[§§95–96，第 106–108 页。汉克尔 1867 年本第 5–7 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=130>)

> Tinte oder Druckerschwärze

汉克尔先写 x＋b＝c，b＞c 时在 1，2，3，… 中找不到解。他引进 c−b 这个记号，随即往运算和对象间关系的方向解释。弗雷格以 2−3 为例，指出纸上的墨迹没有加三得二的性质。§96 再让同一个 x 满足两个要求，追究保留旧运算规律时会有怎样的后果。

### 1951

例证　[`subtractionExample`](../../PhilosophyLean/FregeRussellBooks.lean#L498)

自然数中无数加三得二，整数中有。

~~~text
¬(∃(x : ℕ) . x + 3 = 2) ∧ (∃(x : ℤ) . x + 3 = 2)
~~~

**范围**　汉克尔所列从一开始。这里连零也放进来仍无解，整数端用的是已有的整数模型。

### 1952

例证　[`conflictingSigns`](../../PhilosophyLean/FregeRussellBooks.lean#L505)

同一个整数不能满足 x＋1＝2 和 x＋2＝1。

~~~text
¬(∃(x : ℤ) . x + 1 = 2 ∧ x + 2 = 1)
~~~

**范围**　前一式要求 x＝1，后一式要求 x＝−1。弗雷格把实数和通常复数也算在无解的范围内。

### 1953

推论　[`conflictingExtension`](../../PhilosophyLean/FregeRussellBooks.lean#L4532)

在任意论域中，若一加一为二、二加一不同于一且加法结合，就没有同一项能在加一时得二、加二时得一。

~~~text
∀(A : 𝒰[u]) (add : A → A → A) (u, d : A) . add(u, u) = d ⟶ add(d, u) ≠ u ⟶ (∀(x, y, z : A) . add(add(x, y), z) = add(x, add(y, z))) ⟶ ¬(∃(x : A) . add(x, u) = d ∧ add(x, d) = u)
~~~

**范围**　把 x＋2 展开成 (x＋1)＋1。这样直接查明，在按原来的方式读一、二和加法时，矛盾究竟用到哪些等式。

## 用旧等式判定两个差相等

[§104，第 114–115 页，回读 §§95–96，第 106–108 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> in eine Gleichung verwandelt werden kann

弗雷格建议先找一个已经可判断的内容，把它改写成两边含新数的等式。以下是按这条建议补的构造。用自然数对 (a,b) 写差，先用 a＋d＝c＋b 比较它同 (c,d)。再回到 §96 的例子，在通常的复数加法下核算两个要求。

### 1954

推论　[`differenceExtent`](../../PhilosophyLean/FregeRussellBooks.lean#L7556)

若 a＋d＝c＋b 就说 (a,b) 与 (c,d) 同差，则同差恰好等于两对各自的同差类相同。

~~~text
presents(sameDiff, extent(sameDiff))
~~~

**范围**　外延是对数对的谓词。这里已经可用整数取值来核实判准，并未从纯逻辑产生整数。

### 1955

推论　[`differences`](../../PhilosophyLean/FregeRussellBooks.lean#L7549)

同差恰好给出相同的整数值。逐坐标相加保和。值等于自然数 n 恰当首项等于 n 加末项，且它是加末项得首项的唯一整数。

~~~text
∀(p, q : Pair) . (sameDiff(p, q) ↔ diff(p) = diff(q)) ∧ diff(addDiff(p, q)) = diff(p) + diff(q) ∧ (∀(n : ℕ) . diff(p) = cast(n) ↔ π₁(p) = n + π₂(p)) ∧ (∀(x : ℤ) . x + cast(π₂(p)) = cast(π₁(p)) ↔ x = diff(p))
~~~

**范围**　最后两项用的是自然数到整数的嵌入，量化范围不同。相加没有选定某个标准写法。

### 1956

例证　[`negativeSolution`](../../PhilosophyLean/FregeRussellBooks.lean#L7558)

(2,3) 和 (0,1) 代表同一个差类。其整数值异于每个自然数的像，并且是加三得二的唯一整数。

~~~text
extent(sameDiff, ⟨2, 3⟩) = extent(sameDiff, ⟨0, 1⟩) ∧ (∀(n : ℕ) . diff(⟨2, 3⟩) ≠ cast(n)) ∧ (∀(x : ℤ) . x + 3 = 2 ↔ x = diff(⟨2, 3⟩))
~~~

**范围**　类的相等与用整数检验解分两次进行，不直接把谓词类型和整数类型当成相同。

### 1957

推论　[`simultaneousComplexSums`](../../PhilosophyLean/FregeRussellBooks.lean#L4546)

按两坐标分别相加，一、二各嵌入为虚部为零的数对。只要保留一加一为二、二加一异于一和加法结合律，两个方程就没有共同的数对解。

~~~text
∀(K : 𝒰[u]) (plus : K → K → K) (zero, one, two : K) . plus(one,one) = two ⟶ plus(two,one) ≠ one ⟶ (∀(a,b,c : K) . plus(plus(a,b),c) = plus(a,plus(b,c))) ⟶ ¬(∃(z : K × K) . coordinateSum(plus,z,⟨one,zero⟩) = ⟨two,zero⟩ ∧ coordinateSum(plus,z,⟨two,zero⟩) = ⟨one,zero⟩)
~~~

**范围**　只取两式的实部，便得到 §96 同一组互不相容的要求。取实部用的是 §§100–101 讨论的坐标解释。

## 负一的平方根和定冠词

[§97，第 108 页，参 §100 第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=131>)

> den bestimmten Artikel

「负一的平方根」可以作概念用。以 i²＝−1 为条件推导正弦倍角式，证明仍带着这个条件。要用定冠词指称一个确定的根，还得辨明哪个对象是所指。第 108 页脚注同时留下用别的方法证明该式的可能。

### 1958

例证　[`twoRoots`](../../PhilosophyLean/FregeRussellBooks.lean#L516)

在整数坐标对中，按 §100 的乘法，有平方为 (−1,0) 的点，且有两个这样的点彼此相异。

~~~text
(∃(x : ℤ × ℤ) . rootMinusOne(x)) ∧ ¬(∀(x, y : ℤ × ℤ) . rootMinusOne(x) ⟶ rootMinusOne(y) ⟶ x = y)
~~~

**范围**　取 (0,1) 和 (0,−1)。这两个见证已足以说明单凭「平方为负一」还没有选定一个根。

**相关校读证明**　[Frege.Kossak.noChoice](../companion/Frege.md#s40)

## 「一种加法」和符号 2＋3

[§§98–99，第 108–110 页，参汉克尔 §§4–6，第 18–29 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=133>)

> ob 2 + 3 5 oder 6 wäre

对结合、交换等性质证明的一般定理，可用到已经给定的加法与乘法上。用这些性质来定义加法，弗雷格指出，称一种运算为加法同规定「＋」所表示的那种运算有距离。他举把乘法改名加法为例。补证另在整数上给出两种连逆解条件也满足的运算。

### 1959

例证　[`fiveOrSix`](../../PhilosophyLean/FregeRussellBooks.lean#L4574)

整数上有两种满足结合、交换并能对每个右项和结果唯一逆解的运算。二与三在一种下给五，在另一种下给六。

~~~text
∃(f, g : ℤ → ℤ → ℤ) . additionTest(f) ∧ additionTest(g) ∧ f(2, 3) = 5 ∧ g(2, 3) = 6
~~~

**范围**　取通常的整数和，以及通常的和再加一。第二种的单位元随之改变。汉克尔第 20 页已谈到乘零时碰到的困难。这里保留每个右项下都能唯一逆解的条件，所以换用这两种运算来说明 §99 的判断。

**相关校读证明**　[Frege.Hankel.solutionOfLambda](../companion/Frege.md#s31) · [Frege.Hankel.secondLaw](../companion/Frege.md#s32) · [Frege.Hankel.modulus](../companion/Frege.md#s33) · [Frege.Hankel.consequencesOfModulus](../companion/Frege.md#s34) · [Frege.Hankel.zeroMultiplier](../companion/Frege.md#s35) · [Frege.Hankel.subtractDifference](../companion/Frege.md#s38)

## 从复数相等取出实部相等

[§§100–101，第 110–111 页，参 §103 第 112–113 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Gleichheit der reellen Theile

弗雷格先试把月亮的平方规定为负一，继而取一秒作 i，能读懂三秒，仍要交代 2＋3i 指什么。即使已经给出加法、乘法的规定，到余弦倍角公式还需要从复数相等推出实部相等。第 111 页规定乘积的第二项为 ad＋bc。下式保留这个次序。

### 1960

推论　[`realPartTest`](../../PhilosophyLean/FregeRussellBooks.lean#L4580)

若整数坐标对的表示保乘，则同一表示必有相同实部这一条件，等价于同一表示必有相同的两个坐标。

~~~text
∀(A : 𝒰[u]) (encode : ℤ × ℤ → A) (mul : A → A → A) . (∀(x, y : ℤ × ℤ) . encode(complexTimes(x, y)) = mul(encode(x), encode(y))) ⟶ ((∀(x, y : ℤ × ℤ) . encode(x) = encode(y) ⟶ π₁(x) = π₁(y)) ↔ (∀(x, y : ℤ × ℤ) . encode(x) = encode(y) ⟶ x = y))
~~~

**范围**　先比较实部，再把两边都右乘 i。所得实部是原来虚部的相反数。

**相关校读证明**　[Frege.Kossak.swap](../companion/Frege.md#s39)

### 1961

推论　[`complexReading`](../../PhilosophyLean/FregeRussellBooks.lean#L7631)

若标量右乘零得零、乘一不变且取负两次还原，数对的表示保乘并能由相等读出实部相等，就能据此认出整个数对。所表的值等于实标量 a 的像，恰在首项为 a、次项为零时。

~~~text
∀(K, B : 𝒰) (D : ScalarRules(K)) . (∀(x : K) . mul(D, x, unit(D)) = x) ⟶ (∀(x : K) . sub(D, zero(D), sub(D, zero(D), x)) = x) ⟶ (∀(encode : K × K → B) (timesB : B → B → B) . (∀(x, y : K × K) . encode(fregeProduct(D, x, y)) = timesB(encode(x), encode(y))) ⟶ (∀(x, y : K × K) . encode(x) = encode(y) ⟶ π₁(x) = π₁(y)) ⟶ (∀(x, y : K × K) . encode(x) = encode(y) ↔ x = y) ∧ (∀(p : K × K) (a : K) . encode(p) = encode(realCopy(D, a)) ↔ π₁(p) = a ∧ π₂(p) = zero(D)))
~~~

**范围**　由右乘 i 前后的实部逐项读出坐标。这里按弗雷格第 111 页写 ad＋bc，罗素第 75 页写 ad＋cb。比较这两种写法须留意标量乘法的次序。

**相关校读证明**　[Frege.Kossak.compareCodes](../companion/Frege.md#s41) · [Frege.CrossTerms.orderTest](../companion/Frege.md#s42) · [Frege.CrossTerms.russellOrder](../companion/Frege.md#s43) · [Frege.CrossTerms.twoImaginaryFactors](../companion/Frege.md#s44)

### 1962

推论　[`cosineMultipleStep`](../../PhilosophyLean/FregeRussellBooks.lean#L7651)

用 c(n)、s(n) 表 nα 的余弦与正弦。若已知把 nα 与 α 的两对坐标相乘得到 (n＋1)α 的坐标，且相等的复数必有相同实部，就有 c(n＋1)＝c(n)c(1)−s(n)s(1)。

~~~text
∀(K,B : 𝒰) (D : ScalarRules(K)) (encode : K × K → B) (timesB : B → B → B) (c,s : ℕ → K) . (∀(x,y : K × K) . encode(fregeProduct(D,x,y)) = timesB(encode(x),encode(y))) ⟶ (∀(x,y : K × K) . encode(x) = encode(y) ⟶ π₁(x) = π₁(y)) ⟶ (∀(n : ℕ) . encode(⟨c(n+1),s(n+1)⟩) = timesB(encode(⟨c(n),s(n)⟩),encode(⟨c(1),s(1)⟩))) ⟶ (∀(n : ℕ) . c(n+1) = ScalarRules.sub(D,ScalarRules.mul(D,c(n),c(1)),ScalarRules.mul(D,s(n),s(1))))
~~~

**范围**　把复数乘积按 §100 展开，再取 §101 所需的实部。这里只析出倍角论证的这一步，复数的乘积等式本身列为条件。

## 幂的唯一值和新数的再认

[§104，第 114–115 页，参 §§63–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> Sinn eines Wiedererkennungsurtheils

用 1000 作底，指数本身又是 1000 的 1000 次幂。说明这个记号有所指，只须证明一般的幂记号每次都给出唯一的正整数。分数、无理数和复数还须找到能改写成等式的内容，回到 §§63–68 讨论的再认判断。

### 1963

推论　[`recognition`](../../PhilosophyLean/FregeRussellBooks.lean#L531)

给定计数满足其判准。两次所得的数对每一个谓词都可互换，当且仅当两个被数概念等数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (F, G : A → Prop) . (∀(P : B → Prop) . P(count(C, F)) ↔ P(count(C, G))) ↔ Equinumerous(F, G)
~~~

**范围**　谓词包括与第一个数相等。现成的计数判准承担从对象到等数的过渡，存在问题没有由互换性独立解决。

### 1964

推论　[`uniquePower`](../../PhilosophyLean/FregeRussellBooks.lean#L4597)

给定正自然数 a 和任意自然数 n，从一开始每次乘 a 的表在第 n 位有唯一的值，且这值为正。

~~~text
∀(a, n : ℕ) . 0 < a ⟶ (∃(y : ℕ) . 0 < y ∧ powerAt(a, n, y) ∧ (∀(z : ℕ) . powerAt(a, n, z) ⟶ z = y))
~~~

**范围**　允许 n 为零，比书中所举正指数多一步。所需的是对所有 n 的保证，无须把第 114 页的巨幂逐个摆出。

## 用交叉相乘辨认分数

[§104，第 114–115 页，参 §§63–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> bei der Definition der Brüche

§104 只写出通往分数的一般途径。补证以 (a,b) 表示分子 a、分母 b＋1，分子允许为零。先在自然数中判定交叉乘积是否相等，再把这一判断写成两个分数的等式。

### 1965

辅助引理　[`fractionExtent`](../../PhilosophyLean/FregeRussellBooks.lean#L4612)

交叉相乘相等，恰好等于两数对所得的等比类相同。

~~~text
presents(ratioEq, extent(ratioEq))
~~~

**范围**　消去因子时用到分母严格为正。把相等化为外延相同，沿用 §68 的做法。

### 1966

推论　[`changeNames`](../../PhilosophyLean/FregeRussellBooks.lean#L7520)

若两个输入都改用等值的表示，和与积所代表的外延均不变。

~~~text
∀(p, q, s, t : Pair) . image(p) = image(s) ⟶ image(q) = image(t) ⟶ image(add(p, q)) = image(add(s, t)) ∧ image(mul(p, q)) = image(mul(s, t))
~~~

**范围**　和的分子通分后相加，积的分子直接相乘。分母都取乘积，写回第二格前须减一。

### 1967

推论　[`oldFraction`](../../PhilosophyLean/FregeRussellBooks.lean#L7541)

分数的外延等于 (n,0) 的外延，恰在分子等于 n 倍分母时。

~~~text
∀(p : Pair) (n : ℕ) . image(p) = image(⟨n, 0⟩) ↔ π₁(p) = n · den(p)
~~~

**范围**　第二格为零在这里表示分母为一。等式右边用的仍是自然数乘法。

### 1968

推论　[`mixedDifference`](../../PhilosophyLean/FregeRussellBooks.lean#L7567)

差 (a,b) 与分数 (c,d) 同指某个自然数，恰当 c＋b(d＋1)＝a(d＋1)。

~~~text
∀(p, q : Pair) . (∃(n : ℕ) . diff(p) = cast(n) ∧ image(q) = image(⟨n, 0⟩)) ↔ π₁(q) + π₂(p) · den(q) = π₁(p) · den(q)
~~~

**范围**　要从交加等式得到自然数差，须先由分母为正推出 b 不大于 a。

## 平方小于二的正有理数所成的段

[罗素《数学哲学导论》第七章，第 71–74 页。对读弗雷格《算术基础》§104 第 114–115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> the segment consisting of all those ratios whose square is less than 2

弗雷格将无理数列在须说明再认判断的新数之中。这里采用罗素书中 √2 的例子。罗素说 √2 是平方小于二的那些比所成的段。补证将它同每个有理数的段相比较，再依段的乘法求它的平方。

### 1969

辅助引理　[`cutIdentity`](../../PhilosophyLean/FregeRussellBooks.lean#L7603)

两分数所得的下段相等，当且仅当它们的等比类相等。

~~~text
∀(p, q : Pair) . toCut(p) = toCut(q) ↔ image(p) = image(q)
~~~

**范围**　正分数取其下方所有正有理数，零取空段。空段是补证给零的表示。

### 1970

例证　[`irrationalWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L7615)

平方小于二的正有理数所成的段异于每个非负分数的段。把前一段中的两项逐对相乘，所得值域恰为二的下段。

~~~text
(∀(p : Pair) . rootCut ≠ toCut(p)) ∧ values(times, rootCut, rootCut) = val(toCut(⟨2, 0⟩))
~~~

**范围**　一边要证所得的积都小于二，另一边要把每个小于二的正有理数实际分解成这样的积。

## 新数与已有对象的相等条件

[§104，第 115 页，回指 §§63–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> die Bedenken zu beachten

等式若仅一边是按新办法构成的名字，另一边为已有对象的名字，也需要判定两边是否同指。补证先给全这些比较，包括旧名之间的比较。凡新旧名字落在同一类中，便沿用旧名的值。

### 1971

推论　[`mixedTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7665)

在原域另添外延后，可以保留旧指称并恰好实现给定比较，当且仅当比较自反、同于第三者则彼此相同，且旧名之间的比较恰合原值的相等。

~~~text
∀(B, O, N : 𝒰) (names : O → B) (R : O ⊎ N → O ⊎ N → Prop) . (∃(d : O ⊎ N → B ⊎ (O ⊎ N → Prop)) . presents(R, d) ∧ (∀(a : O) . d(inl(a)) = inl(names(a)))) ↔ conditions(R) ∧ (∀(a, b : O) . R(inl(a), inl(b)) ↔ names(a) = names(b))
~~~

**范围**　已有旧名的类取旧值，余下的类用外延作新值。这个构造允许扩域。混合的比较关系已作为输入给出。

## 有界下段上的加乘与差

[§109，第 119 页，参 §§95、104。对读罗素第七章第 72–74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=142>)

> Denken wir dies überall geschehen

「假定这已在各处做到」是弗雷格结语的条件。下面借罗素的下段补一项构造，把有上界、没有最大项的正有理数下段组成的域记为 M，空段表示零。为使空段作加法单位，和段还收入原来两段。由这些段成对取差，再得到有符号量 S。

### 1972

辅助引理　[`prodSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10216)

对任意三个 M，第一段与后两段之和相乘，等于两项乘积相加。

~~~text
∀(X, Y, Z : M) . X · (Y + Z) = X · Y + X · Z
~~~

**范围**　合回一项时，两个乘积可能用了第一段中不同的点。得换成一个更大的共同近似，再用下闭性。

### 1973

辅助引理　[`cancel`](../../PhilosophyLean/FregeRussellBooks.lean#L10360)

若两段各加同一段之后相同，则两段原来就相同。

~~~text
∀(X, Y, Z : M) . X + Z = Y + Z ⟶ X = Y
~~~

**范围**　若一边多出一个点，开性给出还能前进的正增量。反复加它将越过公共段的上界。

**相关校读证明**　[Frege.Cuts.boundNeeded](../companion/Frege.md#s45)

### 1974

辅助引理　[`compareNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10380)

用 M 中两段表示一个有符号量。a 与 b 的差等于 c 与 d 的差，恰当 a＋d＝c＋b。

~~~text
∀(a, b, c, d : M) . net(a, b) = net(c, d) ↔ a + d = c + b
~~~

**范围**　在段对上取商。证明交加关系的传递性要用刚得的消去律。

### 1975

辅助引理　[`distS`](../../PhilosophyLean/FregeRussellBooks.lean#L10487)

有符号量中，x 乘以 y 加 z 的和，仍等于 xy 与 xz 之和。

~~~text
∀(x, y, z : S) . x · (y + z) = x · y + x · z
~~~

**范围**　先展开正负两部分，按同号和异号分别相加，再由段上的分配律转回商。

## 由段作差、求逆和求上确界

[§102，第 111–112 页，参 §§104、109。对读罗素第七章第 72–74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> die Division, die Radicirung

弗雷格指出要求减法、除法、开方总能实行，还要证明满足要求的对象确实存在。这里先在 M 里给出取差、取逆的条件，再在 S 里求商。最后按罗素以段的并集取上界的办法，把有上界的非负段族推广到有符号量的有界族。

### 1976

推论　[`solveDifference`](../../PhilosophyLean/FregeRussellBooks.lean#L10553)

若 Y 的每个正有理点都在 X 内，则 Y 加上构成的余段恰好为 X。

~~~text
∀(X, Y : M) . (∀(a : Pos) . has(Y, a) ⟶ has(X, a)) ⟶ Y + residue(X, Y) = X
~~~

**范围**　余段收 p 当且仅当有 Y 外一点 a，使 a＋p 仍在 X 中。尚未引入负数时需要包含条件。

### 1977

推论　[`reciprocal`](../../PhilosophyLean/FregeRussellBooks.lean#L10661)

每给定一个有界段 X 及其非零的证明，取按 inverse 定义构成的逆段。用 X 乘这个逆段，所得恰为一。

~~~text
∀(X : M) . ∀(nz : Prf(X ≠ 0)) . X · inverse(X, nz) = 1
~~~

**范围**　正有理点 p 属于所得逆段，恰在 X 外有一个正有理点 a 使 pa 小于一时。这里验证的正是这项构造。

### 1978

推论　[`uniqueDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L10707)

对任意有符号的 b、c，若 b 非零，便有唯一的 y 使 by＝c。

~~~text
∀(b, c : S) . b ≠ 0 ⟶ (∃(y : S) . b · y = c ∧ (∀(z : S) . b · z = c ⟶ z = y))
~~~

**范围**　先乘以逆元得到一个解，再用乘法消去律得唯一性。这里 b 可以为负。

### 1979

推论　[`complete`](../../PhilosophyLean/FregeRussellBooks.lean#L11099)

S 中任一非空有上界的族都有上确界。次序按从前一项加一个非负段能得到后一项来规定。

~~~text
∀(P : S → Prop) . (∃(x : S) . P(x)) ⟶ (∃(b : S) . ∀(x : S) . P(x) ⟶ le(x, b)) ⟶ (∃(s : S) . (∀(x : S) . P(x) ⟶ le(x, s)) ∧ (∀(t : S) . (∀(x : S) . P(x) ⟶ le(x, t)) ⟶ le(s, t)))
~~~

**范围**　取族中一项作原点，将不低于它的那些项移回非负段。对这些段取并，再平移回去。

## 差、分数与根段的取值

[§104，第 114–115 页，参 §§95、100–102。对读罗素第七章第 72–76 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=138>)

> Wiedererkennungsurtheils

同一对自然数 (a,b) 可用来写差 a−b，也可用来写比 a/(b＋1)。把它们都送到有符号的段差中，须查先前规定的相等、加法和乘法是否保留。到复数的除法还须先证非零坐标对有逆。

### 1980

推论　[`oldIntegers`](../../PhilosophyLean/FregeRussellBooks.lean#L10835)

两个自然数对作整数名在 S 中取同值，恰在同差时。坐标逐项相加保和，同号乘积相加与异号乘积相加作差保积。

~~~text
∀(p, q : Pair) . (integer(p) = integer(q) ↔ sameDiff(p, q)) ∧ integer(p) + integer(q) = integer(addDiff(p, q)) ∧ integer(p) · integer(q) = integer(crossProduct(p, q))
~~~

**范围**　此处两格直接相减，第二格没有加一。负整数已有位置。

### 1981

推论　[`oldFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L10843)

两个分数名在 S 中取同值，恰在原来的等比类相同时。照旧公式作和与积也给出同一取值。

~~~text
∀(p, q : Pair) . (fractionValue(p) = fractionValue(q) ↔ image(p) = image(q)) ∧ fractionValue(p) + fractionValue(q) = fractionValue(add(p, q)) ∧ fractionValue(p) · fractionValue(q) = fractionValue(mul(p, q))
~~~

**范围**　这里第二格仍存分母减一。零分子一支用的是空段，不向正有理数中添加零点。

### 1982

推论　[`divideFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L10850)

对每个分数名，分母的像非零。以它乘 y 得分子的像，当且仅当 y 为这个分数的值。

~~~text
∀(p : Pair) . inc(whole(den(p))) ≠ 0 ∧ (∀(y : S) . inc(whole(den(p))) · y = inc(whole(π₁(p))) ↔ y = fractionValue(p))
~~~

**范围**　将认出旧分数和解除法方程联系起来。这里解的范围放到全部有符号量。

### 1983

例证　[`rootValue`](../../PhilosophyLean/FregeRussellBooks.lean#L10874)

将根段放入 S，平方为二，且与每一非负分数和它的相反数都不同。

~~~text
inc(root) · inc(root) = inc(whole(2)) ∧ (∀(p : Pair) . inc(root) ≠ fractionValue(p) ∧ inc(root) ≠ −fractionValue(p))
~~~

**范围**　正分数的相反数也要排除。根段非空，因而它的值不能同非负量的相反数相等。

### 1984

推论　[`invertComplex`](../../PhilosophyLean/FregeRussellBooks.lean#L10753)

每个异于实零的复坐标对 z 都有右逆，乘后得实一。

~~~text
∀(z : Complex) . z ≠ real(0) ⟶ (∃(w : S × S) . pairProduct(rules, z, w) = real(1))
~~~

**范围**　先证明两坐标的平方和非零，再将共轭除以这个和。这里用的乘法按罗素的次序写第二坐标。由 S 的乘法交换律可得弗雷格的写法。

**相关校读证明**　[Frege.Cuts.agree](../companion/Frege.md#s46)

## 新旧数名的同指与替换

[§109，第 119 页，参 §§63–68、104。对读罗素第七章第 72–76 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=142>)

> den Inhalt eines Wiedererkennungsurtheils

一边是自然数名，另一边可以是差、比、段差或复数的名字，还可以有加法、变号和乘法。补证先把两边化成横纵两个坐标，逐一按交加等式比较。最后在只含等式、荒谬式和蕴涵的语句中核对替换。

### 1985

推论　[`reading`](../../PhilosophyLean/FregeRussellBooks.lean#L10919)

两个名字的坐标符合交加条件，当且仅当它们在段差中取同一对值。

~~~text
∀(x, y : Name) . test(x, y) ↔ denote(x) = denote(y)
~~~

**范围**　分别判定横纵坐标能否用同一段差表示。名字可含任意下段作参数，这一条件没有给出逐个判定下段相等的算法。

### 1986

例证　[`overlap`](../../PhilosophyLean/FregeRussellBooks.lean#L10937)

坐标 (a−b,c−d) 与实量 a−b 同值恰在 c＝d 时。差与分数按交加式比较。根乘自身与二同值。自然数 n 同时等于 n 减零和 n 除以一。

~~~text
∀(a, b, c, d : M) (p, q : Pair) . (test(coordinates(a, b, c, d), signed(a, b)) ↔ c = d) ∧ (test(difference(p), ratio(q)) ↔ π₁(q) + π₂(p) · den(q) = π₁(p) · den(q)) ∧ test(multiply(signed(root, 0), signed(root, 0)), old(2)) ∧ (∀(n : ℕ) . test(old(n), difference(⟨n, 0⟩)) ∧ test(old(n), ratio(⟨n, 0⟩)))
~~~

**范围**　末两种名字都写作 (n,0)，分别按差与比的规则取值。

### 1987

推论　[`extents`](../../PhilosophyLean/FregeRussellBooks.lean#L10960)

比较各自的同值类是否相等，与比较两个名字是否同值等效。每个复坐标都有名字。

~~~text
presents(test, extent(test)) ∧ (∀(z : Complex) . ∃(x : Name) . denote(x) = z)
~~~

**范围**　这里允许任意有界段直接作名字的参数，满射用的是这项条件。

### 1988

推论　[`keepNames`](../../PhilosophyLean/FregeRussellBooks.lean#L11012)

若旧名已经分派到自然数或另存的对象，可把新旧比较一并读作相等，并使每个旧名保留原值的副本。

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) . ∃(d : O ⊎ Name → Old(B) ⊎ (O ⊎ Name → Prop)) . presents(mixed(old), d) ∧ (∀(u : O) . d(inl(u)) = inl(old(u)))
~~~

**范围**　另存的对象在这套解释中已被指定为非数。哪些名字属于这部分，须由上项的构造以外另给。

### 1989

推论　[`inEverySentence`](../../PhilosophyLean/FregeRussellBooks.lean#L11019)

新旧名中的任意两个名字按给定规则同指，当且仅当用其中任何一个填满各处空位，所得语句真值相同。

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) (x, y : O ⊎ Name) . mixed(old, x, y) ↔ (∀(p : Sentence(Option(O ⊎ Name), O)) . truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, x)), oldValue ∘ old, p) ↔ truth(λ(z : Option(O ⊎ Name)) . combine(old, getD(z, y)), oldValue ∘ old, p))
~~~

**范围**　语句由等式、荒谬式、蕴涵构成。空位可以重复出现。反向用空位同第一个名字相等的语句。

## 只有一边以数项出现的等式

[§107，第 116–117 页，回读 §§56、65–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=140>)

> kein entscheidendes Gewicht

两边同作「F 的数」这样的表达时，配对已经能判定相等。若只有一边如此，另一边是普通名字，§107 重述了转向外延的用意。弗雷格明言，他预设「概念外延」的意义已知，也容许另行消解困难。以下先令另一项也有已知的成员条件，看这样怎样给出判准。

### 1990

推论　[`mixedExtent`](../../PhilosophyLean/FregeRussellBooks.lean#L4628)

给定一个收取概念的外延 q。F 的数外延等于 q，恰当对每个 H，q 收 H 正好是 H 同 F 可双向唯一配齐。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (q : (A → Prop) → Prop) . numberExtension(F) = q ↔ (∀(H : A → Prop) . q(H) ↔ (∃(R : A → A → Prop) . covers(H, F, R) ∧ uniqueBoth(R)))
~~~

**范围**　右边按落在两概念下的对象展开了等数条件。这里 q 的成员条件已经给出。

### 1991

推论　[`fixedReading`](../../PhilosophyLean/FregeRussellBooks.lean#L5406)

设 E 指明各个对象作为外延时收哪些概念。每个数外延恰有一个代表，当且仅当可以在同一域计数，且「F 的数等于 a」恰由 E 在 a 处的成员条件判定。

~~~text
∀(A : 𝒰[u]) (E : A → Bundle(A)) . Represents(E) ↔ (∃(C : Counting(A, A)) . ∀(F : A → Prop) (a : A) . count(C, F) = a ↔ (∀(H : A → Prop) . E(a, H) ↔ (∃(R : A → A → Prop) . covers(H, F, R) ∧ uniqueBoth(R))))
~~~

**范围**　正向给各个 F 取一个且仅一个代表。反向以 F 的数作代表，再用外延的成员条件逐一排定同它相等的对象。

### 1992

推论　[`representable`](../../PhilosophyLean/FregeRussellBooks.lean#L5437)

存在一种使每个数外延恰有一个代表的成员关系，恰当全部数外延组成的类型可单射进原对象域。

~~~text
∀(A : 𝒰[u]) . (∃(E : A → Bundle(A)) . Represents(E)) ↔ EncodableNumbers(A)
~~~

**范围**　从已有的同域计数反求成员关系，是存在证明的一种做法。哪一个对象代表哪个数，还随给定的指派而定。

### 1993

推论　[`unequalByMembership`](../../PhilosophyLean/FregeRussellBooks.lean#L5545)

F 的数外延同 a 所给外延有别，恰好当有一个概念 H，与 F 等数却不在 a 的外延里，或在 a 的外延里却不同 F 等数。

~~~text
∀(A : 𝒰[u]) (E : A → (A → Prop) → Prop) (a : A) (F : A → Prop) . numberExtension(F) ≠ E(a) ↔ (∃(H : A → Prop) . (Equinumerous(H,F) ∧ ¬E(a,H)) ∨ (E(a,H) ∧ ¬Equinumerous(H,F)))
~~~

**范围**　从逐项相合可以推出外延相等。反过来由不等得到一个有出入的成员，证明用了经典逻辑。

### 1994

推论　[`substitutionInNumberIdentities`](../../PhilosophyLean/FregeRussellBooks.lean#L7204)

F 与 G 等数，恰当在同任意 H 的数作等式时，可以把 F 的数与 G 的数彼此替换而保持真假。

~~~text
∀(A : 𝒰) (C : Counting(A,A)) (F, G : A → Prop) . Equinumerous(F,G) ↔ (∀(H : A → Prop) . Counting.count(C,H) = Counting.count(C,F) ↔ Counting.count(C,H) = Counting.count(C,G))
~~~

**范围**　先按 §73 合成一一配对，再由等数判准换回数相等。反推时取 H 为 F 就够了。这是 §107 回顾的等式内部的替换。

## 等数类的一个可数模型

[§§68–69，第 79–81 页，参 §§76、83–84、107](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=103>)

> gleichzahlig dem Begriffe F

§68 以同 F 等数的诸概念组成的外延界定 F 的数。§107 说这里已假定「概念的外延」意义明白。我们给出一种具体解释。先给一条有首项、步进单射、首项无前项的列，且从首项可对全域归纳。用全列与各有限初段作等数类的样本。列的结构是这组补证的前提。

### 1995

辅助引理　[`beforeIff`](../../PhilosophyLean/FregeRussellBooks.lean#L7249)

在给定的列上，第 j 项严格跟随第 i 项，当且仅当 i＜j。

~~~text
∀(A : 𝒰) (L : Ray(A)) (i, j : ℕ) . before(L, pos(L, i), pos(L, j)) ↔ i < j
~~~

**范围**　从第零项起编号。向前一步使下标加一，反向用「可以用比 i 大的下标写出」作遗传性质。这里的下标是演算所用的自然数。

### 1996

辅助引理　[`sectionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L7270)

在每个位置 k 所配的段，按序号读出恰为第 k 号样本。第零号取全列，第 n＋1 号取下标小于 n 的项。

~~~text
∀(A : 𝒰) (L : Ray(A)) (k : ℕ) . (λ(i : ℕ) . sectionAt(L, pos(L, k), pos(L, i))) = model(k)
~~~

**范围**　第零项代表全列，第一项代表空段，第二项代表只含首项的段。后两种对应恰好相差一项。

### 1997

辅助引理　[`findIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L7367)

对自然数的每个性质 F，样本中都有与 F 等数的一项。

~~~text
∀(F : ℕ → Prop) . ∃(k : ℕ) . Equinumerous(F, model(k))
~~~

**范围**　无界时依次取 F 所满足的下一个下标。有界时在界内逐个收进满足 F 的下标。分类限于自然数域。

### 1998

辅助引理　[`uniqueIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L7336)

两个样本若等数，样本号相同。

~~~text
∀(k, l : ℕ) . Equinumerous(model(k), model(l)) ⟶ k = l
~~~

**范围**　有限段相配时可各删一项，最后不得只剩一边非空。全列在每次删一项后仍可同自身配对。

### 1999

辅助引理　[`independentReading`](../../PhilosophyLean/FregeRussellBooks.lean#L7391)

把同某处样本等数的概念都归入该处，每个数外延恰有一处代表。

~~~text
∀(A : 𝒰) (L : Ray(A)) . Represents(read(L))
~~~

**范围**　将概念拉回到下标上，对照前两项的存在、唯一结论，再把配对移回原列。

### 2000

辅助引理　[`countAfterReading`](../../PhilosophyLean/FregeRussellBooks.lean#L7400)

可在原域内取一个计数，使 F 的数等于 x 当且仅当 F 与 x 处的样本等数。

~~~text
∀(A : 𝒰) (L : Ray(A)) . ∃(K : Counting(A, A)) . ∀(F : A → Prop) (x : A) . count(K, F) = x ↔ Equinumerous(F, sectionAt(L, x))
~~~

**范围**　逐个概念选取上项的唯一代表。到这里，等号的一边可以是单独给出的 x。

### 2001

例证　[`locateValues`](../../PhilosophyLean/FregeRussellBooks.lean#L7416)

有一种计数把全域之数放在起点，零放在下一项，一放在再下一项，并用尽每一个位置。

~~~text
∀(A : 𝒰) (L : Ray(A)) . ∃(K : Counting(A, A)) . count(K, λ(x : A) . ⊤) = root(L) ∧ zero(K) = step(L, root(L)) ∧ one(K) = step(L, step(L, root(L))) ∧ (∀(a : A) . ∃(F : A → Prop) . count(K, F) = a)
~~~

**范围**　全列的首项与数列的零分占两处。按 §77，数出只含零的概念所得的一，也就是只含原列首项的概念的数。

### 2002

例证　[`finiteNumbersAtRoot`](../../PhilosophyLean/FregeRussellBooks.lean#L7473)

按前项的等数判准取计数，则有限数的数恰在列首，它直接跟随自身，且不是有限数。

~~~text
∀(A : 𝒰) (L : Ray(A)) (K : Counting(A, A)) . (∀(F : A → Prop) (x : A) . Counting.count(K, F) = x ↔ Equinumerous(F, sectionAt(L, x))) ⟶ Counting.count(K, Counting.Finite(K)) = root(L) ∧ Counting.Next(K, root(L), root(L)) ∧ ¬Counting.Finite(K, root(L))
~~~

**范围**　第一处有限段为空。由每段删去末项即为前一段可知，列首以外每处都被有限数占据。§84 的无穷数因而只能在列首。这里补出了全列与「有限数」两概念的数为何相等。

## 给概念指派一个数与辨认数对象

[§56，第 68 页，参 §§68–69、77、107](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=91>)

> ob einem Begriffe die Zahl Julius Caesar zukomme

按 §55 的归递办法能读出「F 的数是 1＋1」，换成恺撒的名字，原先的规定便没有说到这句话的意义。以下模型把等数类的代表沿一个单射移到新的位置。凡不在像中的对象都不能充任数值。模型已给出哪些对象在像中，书里恺撒的例子正是说明先前那些规定还没有给出相应条件。

### 2003

辅助引理　[`shifted`](../../PhilosophyLean/FregeRussellBooks.lean#L9962)

沿给定单射搬动上面的段解释，仍给每个数外延唯一的代表。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) . (∀(x, y : A) . f(x) = f(y) ⟶ x = y) ⟶ Represents(staged(L, f))
~~~

**范围**　没有移到的地方不收任何概念。零的外延却至少含有空概念本身。

### 2004

辅助引理　[`countOnlyNow`](../../PhilosophyLean/FregeRussellBooks.lean#L9973)

可取同域计数，使数等于某对象当且仅当该对象按移动后的解释收进被数概念，且所有数值恰占满单射的像。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) . (∀(x, y : A) . f(x) = f(y) ⟶ x = y) ⟶ (∃(K : Counting(A, A)) . (∀(F : A → Prop) (a : A) . count(K, F) = a ↔ staged(L, f, a, F)) ∧ (∀(a : A) . (∃(F : A → Prop) . count(K, F) = a) ↔ (∃(i : A) . f(i) = a)))
~~~

**范围**　每个原位置都收它所代表的样本。因而每个像点都是某个概念的数。

### 2005

例证　[`shiftedNumberRange`](../../PhilosophyLean/FregeRussellBooks.lean#L10006)

将每个样本的代表沿列前移一步，可以给出同域计数，使一个对象是某概念的数当且仅当它异于列首。

~~~text
∀(A : 𝒰) (L : Ray(A)) . ∃(K : Counting(A, A)) . (∀(F : A → Prop) (a : A) . Counting.count(K, F) = a ↔ staged(L, Ray.step(L), a, F)) ∧ (∀(a : A) . (∃(F : A → Prop) . Counting.count(K, F) = a) ↔ a ≠ Ray.root(L))
~~~

**范围**　每个对象仍在所数的论域中。列首之所以不充任数值，由这次具体的指派决定。

### 2006

例证　[`nonNumberSingleton`](../../PhilosophyLean/FregeRussellBooks.lean#L10017)

同一个计数可以使列首不是任何概念的数，而「等于列首」的数恰好是一，一异于列首。

~~~text
∀(A : 𝒰) (L : Ray(A)) . ∃(K : Counting(A, A)) . (∀(F : A → Prop) . Counting.count(K, F) ≠ Ray.root(L)) ∧ Counting.count(K, λ(x : A) . x = Ray.root(L)) = one(K) ∧ one(K) ≠ Ray.root(L)
~~~

**范围**　§56 谈「恺撒是某概念的数」。这里借 §77 的单件概念说明，被数的对象仍能出现在「等于它」这个概念之下。列首的取法属于模型。

## 按两坐标求复数商

[§§100–102，第 110–112 页，参 §§104、109。对读罗素第七章第 75–76 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Product in verschiedener Weise

补证的坐标取自有符号量 S。乘积的第二坐标依罗素的次序写成 ad＋cb，因 S 的乘法可交换，也等于弗雷格的 ad＋bc。由此计算复数乘积与商。商的唯一性是在数值上说的，一个值仍有不同的名字。

### 2007

推论　[`complexAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L12486)

三个复坐标相乘，不改次序只改先结合哪两项，结果相等。

~~~text
∀(a, b, c : Complex) . pairProduct(rules, pairProduct(rules, a, b), c) = pairProduct(rules, a, pairProduct(rules, b, c))
~~~

**范围**　逐坐标展开，调用 S 上的分配、结合、交换和取负规则。

### 2008

推论　[`complexSpread`](../../PhilosophyLean/FregeRussellBooks.lean#L12498)

在复坐标上，左乘同一项保持两项的和。

~~~text
∀(a, b, c : Complex) . pairProduct(rules, a, pairSum(rules, b, c)) = pairSum(rules, pairProduct(rules, a, b), pairProduct(rules, a, c))
~~~

**范围**　按两坐标分别展开。实部的两个积作差，虚部的两个积相加，均用到标量的分配律。

### 2009

推论　[`complexDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L12523)

每个非零复坐标 b 和每个给定积 c 确定唯一的 q，使 bq＝c。

~~~text
∀(b, c : Complex) . b ≠ real(0) ⟶ (∃(q : S × S) . pairProduct(rules, b, q) = c ∧ (∀(p : S × S) . pairProduct(rules, b, p) = c ⟶ p = q))
~~~

**范围**　逆元给解，结合律参与唯一性。条件放在乘数 b 上，允许 c 为零。

**相关校读证明**　[Frege.Cuts.directed](../companion/Frege.md#s47)

### 2010

推论　[`complexZeroDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L12532)

零乘 q 得 c 可解当且仅当 c 是零。无论 c 为何，都没有唯一解。

~~~text
∀(c : Complex) . ((∃(q : S × S) . pairProduct(rules, real(0), q) = c) ↔ c = real(0)) ∧ ¬(∃(q : S × S) . pairProduct(rules, real(0), q) = c ∧ (∀(p : S × S) . pairProduct(rules, real(0), p) = c ⟶ p = q))
~~~

**范围**　当 c 为零至少有零和一两个解。不为零时连第一个解也没有。

### 2011

推论　[`namedDivision`](../../PhilosophyLean/FregeRussellBooks.lean#L12549)

若 b 的名字不指零，给定 c，商至少有两个不同的名字。p 所指为方程的解，恰在 p 与所取的商名同值时。

~~~text
∀(b, c : Name) . ¬test(b, old(0)) ⟶ (∃(q, r : Name) . q ≠ r ∧ test(multiply(b, q), c) ∧ test(multiply(b, r), c) ∧ (∀(p : Name) . test(multiply(b, p), c) ↔ test(p, q)))
~~~

**范围**　在商的一个名字后加零，就得到另一个名字。由除数非零及先前证明的商的唯一性，两者指同一个数。

## 存在判断与合用若干定义所得的推论

[§88，第 99–101 页，参看 §§53、79–84、91](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=123>)

> Existentialurtheil

第 100 页先谈主词是个别对象的判断和存在判断。前一页接续到这里的理由是，康德的包含说适合讨论全称肯定判断里的主词概念。第 101 页又说，合用若干定义所得的推论可以扩充知识。以下先用 §53 的零数说法分写全称与存在，再从紧接、等数、有限的定义与 §91 所引末式读出两个推论。

### 2012

概念与条件　[`universalAndExistentialJudgments`](../../PhilosophyLean/FregeRussellBooks.lean#L12257) · [C26](../../READINGS.md#c26)

「每个 F 都是 P」相当于「是 F 而非 P」的数为零。「有的 F 是 P」相当于「既是 F 也是 P」的数非零。

~~~text
∀(A, B : 𝒰) (C : Counting(A,B)) (F, P : A → Prop) . ((∀(x : A) . F(x) ⟶ P(x)) ↔ Counting.count(C,λ(x : A) . F(x) ∧ ¬P(x)) = Counting.zero(C)) ∧ ((∃(x : A) . F(x) ∧ P(x)) ↔ Counting.count(C,λ(x : A) . F(x) ∧ P(x)) ≠ Counting.zero(C))
~~~

**范围**　把 §53 的存在说法用于 §88 提到的两种句式。第一句排除反例，第二句要有共同实例。由前一概念为空恢复全称肯定时使用经典推理。

### 2013

推论　[`selfSuccessionAndInfinity`](../../PhilosophyLean/FregeRussellBooks.lean#L12271) · [C28](../../READINGS.md#c28)

能从 F 下去掉一项仍与 F 等数，恰当 F 的数紧接自身而且不在有限数列中。

~~~text
∀(A, B : 𝒰) (C : Counting(A,B)) (F : A → Prop) . (∃(x : A) . F(x) ∧ Equinumerous(without(F,x),F)) ↔ Counting.Next(C,Counting.count(C,F),Counting.count(C,F)) ∧ ¬Counting.Finite(C,Counting.count(C,F))
~~~

**范围**　用同一个 F 占据紧接两端的概念位置，再由 §83 的无环性排除有限。反向只用自接。§84 说 ∞₁ 跟随自身。这里取「有限数」为 F，删去零，即可补出紧接自身这一步。

### 2014

推论　[`nestedSegmentsOfFiniteNumbers`](../../PhilosophyLean/FregeRussellBooks.lean#L12283) · [C29](../../READINGS.md#c29)

任给两个有限数，取分别以它们为末项的系列，总有一段包含在另一段中。

~~~text
∀(A : 𝒰) (C : Counting(A,A)) (m, y : A) . Counting.Finite(C,m) ⟶ Counting.Finite(C,y) ⟶ (∀(z : A) . Reach(Counting.Next(C),z,m) ⟶ Reach(Counting.Next(C),z,y)) ∨ (∀(z : A) . Reach(Counting.Next(C),z,y) ⟶ Reach(Counting.Next(C),z,m))
~~~

**范围**　§91 引式 133 说的是共同起点以后的两项可比较。这里用在从零起的列。若一项正是零，须另取 §81 允许相同的条款。其余情形由该式和跟随的传递得到包含。

## 同一批概念落在两个数外延中

[§§68、72–73，第 79–80、84–86 页及第 86 页星号注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=108>)

> beiderseits eindeutig zuordnet

按 §68 的定义，比两个数外延是否相等，要看任给一个概念 H，它能否分别与两者等数。§73 先从 F、G 本身的等数取得这些判断的相合，再由此说两个数相等。星号注把反向也列为应证的命题。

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

**范围**　F 同自身有恒等配对。因而 F 属于第一个外延。将等式代入这个成员判断，就得出 F 与 G 等数。

## 从配对关系取得所配的对象

[§§70–72，第 81–85 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=105>)

> rechts neben jeden Teller

从侍者摆好的刀盘出发，取一把刀，能指出它配在哪一只盘子旁。反向也能从任一只盘子找到相应的刀。以下将关系写成函数，分别列出取值、取值唯一和两边配齐的根据。

### 2018

辅助引理　[`subEquality`](../../PhilosophyLean/FregeRussellBooks.lean#L175)

同一概念下两个带有证明的对象，只要对象本身相等，作为子类型元素也相等。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (x, y : Subtype(F)) . val(x) = val(y) ⟶ x = y
~~~

**范围**　Lean 中同一命题的证明相互可换。在这里固定的是同一个概念。

### 2019

辅助引理　[`atImage`](../../PhilosophyLean/FregeRussellBooks.lean#L185)

对每个左项，所取的像和它确实满足给定配对关系。

~~~text
∀(X, Y : 𝒰[u]) (m : Matching(X, Y)) (x : X) . relates(m, x, imageOf(m, x))
~~~

**范围**　取像先用覆盖条件找到候选，唯一性另用。

### 2020

辅助引理　[`imageInjective`](../../PhilosophyLean/FregeRussellBooks.lean#L188)

同一配对给两个左项相同的像，则这两个左项相同。

~~~text
∀(X, Y : 𝒰[u]) (m : Matching(X, Y)) (x, y : X) . imageOf(m, x) = imageOf(m, y) ⟶ x = y
~~~

**范围**　要从右项认回左项，用的是反向的唯一性。

### 2021

辅助引理　[`imageOnto`](../../PhilosophyLean/FregeRussellBooks.lean#L192)

任一右项都是某个左项的像。

~~~text
∀(X, Y : 𝒰[u]) (m : Matching(X, Y)) (y : Y) . ∃(x : X) . imageOf(m, x) = y
~~~

**范围**　先按另一侧覆盖找到左项，再查它的所选像就是该右项。

## 两边各删一项时调整配对

[§78 第 5 条，第 91 页，回读 §73](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=114>)

> eine beiderseits eindeutige

要证明同一个数不会有两个不同的直接前项，须在已经配齐的两边各删去一项。若这两项原先没有配在一起，先在像的一边对调，再删去这对。反过来，若删后的两边等数，只须把所删二项补配。

### 2022

辅助引理　[`swapTwice`](../../PhilosophyLean/FregeRussellBooks.lean#L209)

对调指定的两物两次，每一物都回到原处。

~~~text
∀(A : 𝒰[u]) (a, b, x : A) . swap(a, b, swap(a, b, x)) = x
~~~

**范围**　指定同一个对象两次时，交换本来就什么也不动。

### 2023

推论　[`cancelPoint`](../../PhilosophyLean/FregeRussellBooks.lean#L221)

若 a 属于 F，b 属于 G，且 F 与 G 等数，那么分别删 a 和 b 后仍等数。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (a, b : A) . F(a) ⟶ G(b) ⟶ Equinumerous(F, G) ⟶ Equinumerous(without(F, a), without(G, b))
~~~

**范围**　若所删两项原未相遇，先调整原配对。两概念无须不交。

### 2024

推论　[`restorePoint`](../../PhilosophyLean/FregeRussellBooks.lean#L253)

给定两个所属关系，若分别删去这两项后等数，则原来等数。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (a, b : A) . F(a) ⟶ G(b) ⟶ Equinumerous(without(F, a), without(G, b)) ⟶ Equinumerous(F, G)
~~~

**范围**　把所删两物直接配起来。所属条件保证还原后确实回到原范围。

## 零没有前项，单项概念的数有前项

[§§75–77，第 88–90 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=113>)

> gleich 0

要按 §76 从一个概念的数找到前项，得先有一项可以从这个概念下取出。数为零时无物可取。若恰有一个对象，取出它就得到零。§77 取零作这唯一的对象，于是得到一。

### 2025

推论　[`noBeforeZero`](../../PhilosophyLean/FregeRussellBooks.lean#L303)

没有一个数让零紧接在它之后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m : B) . ¬Next(C, m, zero(C))
~~~

**范围**　否则一个有实例可删的概念会同空概念等数。

### 2026

推论　[`singletonStep`](../../PhilosophyLean/FregeRussellBooks.lean#L331)

取任意 a，恰与 a 相同的那些对象的数直接跟在零之后。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) . Next(C, zero(C), count(C, λ(x : A) . x = a))
~~~

**范围**　必须有可用的 a。若计数值域和对象域分开，尚不能径直代入数零本身。

## 从跟随的定义接上一步

[§§79–81，第 92–94 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=117>)

> y gehört der mit x anfangenden

紧接的一步在开头和在末尾有不同的证法。按 §79，直接后项应先具有给定性质，已有此性质的项又能把它传给下一项。§81 再将起点本身算进系列。在形式写法里，Follows 从直接后项开始，Reach 另收起点。

### 2027

辅助引理　[`edge`](../../PhilosophyLean/FregeRussellBooks.lean#L387)

只要 x 直接通向 y，y 就跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y : B) . R(x, y) ⟶ Follows(R, x, y)
~~~

**范围**　首层已要求的性质正好可用于 y，无需再传递。

### 2028

辅助引理　[`followStep`](../../PhilosophyLean/FregeRussellBooks.lean#L389)

若 y 跟随 x，又有一步从 y 到 z，则 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . Follows(R, x, y) ⟶ R(y, z) ⟶ Follows(R, x, z)
~~~

**范围**　这一次要把性质由 y 沿该步送到 z。

### 2029

辅助引理　[`reachStep`](../../PhilosophyLean/FregeRussellBooks.lean#L392)

若 y 属于始于 x 的列，且 y 直接通向 z，则 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . Reach(R, x, y) ⟶ R(y, z) ⟶ Follows(R, x, z)
~~~

**范围**　包含 y 就是 x 的情形。末尾的直接一步保证了非空路径。

### 2030

推论　[`followsTrans`](../../PhilosophyLean/FregeRussellBooks.lean#L403)

若 y 跟随 x 且 z 跟随 y，那么 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . Follows(R, x, y) ⟶ Follows(R, y, z) ⟶ Follows(R, x, z)
~~~

**范围**　取「跟随 x」本身作遗传性质。由 y 跟随 x，y 的每个直接后项都有这种性质，沿第二段就可传至 z。

### 2031

辅助引理　[`prepend`](../../PhilosophyLean/FregeRussellBooks.lean#L413)

若 x 直接通向 y，且 z 属于始于 y 的列，则 z 跟随 x。

~~~text
∀(B : 𝒰[v]) (R : B → B → Prop) (x, y, z : B) . R(x, y) ⟶ Reach(R, y, z) ⟶ Follows(R, x, z)
~~~

**范围**　第一步加在前面。若 z 就是 y，已经够用。

## 有限数全体与其中去掉零的部分

[§§83–84，第 95–97 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=119>)

> eine endliche Anzahl

§83 将属于从零起的列称为有限。我们试用下列配对补出 §84 指出的结论。将每个有限数配到它自己的直接后项，用 §78 及 §§82–83 可知，这样给出的正好是去掉零以后的有限数全体。两边等数，就有了 §84 所说 ∞₁ 跟随自己的根据。

### 2032

推论　[`finiteNext`](../../PhilosophyLean/FregeRussellBooks.lean#L422)

一个有限数若有给定的直接后项，该项仍是有限数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (m, n : B) . Finite(C, m) ⟶ Next(C, m, n) ⟶ Finite(C, n)
~~~

**范围**　从零可达再接一步。每个有限数都有后项是另一项存在证明。

### 2033

推论　[`shiftFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L475)

同域计数下，有限数全体与其中去掉零的部分等数。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) . Equinumerous(Finite(C), without(Finite(C), zero(C)))
~~~

**范围**　每个有限数的直接后项存在且唯一，并且仍然有限。反过来，每个非零的有限数也有唯一的直接前项。配对用到这两个方向。

## 整数坐标对的相等

[§101，第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Gleichheit complexer Zahlen

两坐标的解释一经给定，可由相等读出每个坐标分别相等。§101 所说的实部判准在这个解释下是取第一坐标。

### 2034

概念与条件　[`realAndImaginary`](../../PhilosophyLean/FregeRussellBooks.lean#L523)

整数坐标的有序对 (a,b) 等于 (c,d)，当且仅当 a＝c 且 b＝d。

~~~text
∀(a, b, c, d : ℤ) . ⟨a, b⟩ = ⟨c, d⟩ ↔ a = c ∧ b = d
~~~

**范围**　一个方向取有序对的两投影，另一个方向按坐标相等合成有序对相等。

## 用自然数的次序列出无界概念的实例

[§84，第 96–97 页，参看 §68 第 80 页。以下为自然数域构造的证明](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=119>)

> den endlichen

在自然数充作对象的模型中，没有有限编号的数外延只留一个位置。要证这样做可行，须把没有有限编号的各个概念下的对象两两配齐。这里借自然数的既有次序逐次取出余下最小项，再证每一项都能列到。

### 2035

推论　[`unboundedOfOther`](../../PhilosophyLean/FregeRussellBooks.lean#L1335)

若自然数概念 F 的数外延不同于任何用零和递增作出的有限编号，F 在自然数中就无界。

~~~text
∀(F : ℕ → Prop) . ¬numbered(numberExtension(F)) ⟶ Unbounded(F)
~~~

**范围**　若有界，只需查界下有限多项便能给出编号。无界只就这套顺序而言。

### 2036

辅助引理　[`leastWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L1344)

任何有实例的自然数性质都有最小实例。

~~~text
∀(P : ℕ → Prop) . (∃(x : ℕ) . P(x)) ⟶ (∃(x : ℕ) . P(x) ∧ (∀(y : ℕ) . P(y) ⟶ x ≤ y))
~~~

**范围**　由自然数次序的良基性得到，以便按序列举。

### 2037

辅助引理　[`leastAboveSpec`](../../PhilosophyLean/FregeRussellBooks.lean#L1357)

给定无界 F 和下界 k，所选的项满足 F，不小于 k，并且不大于其余满足这两项条件的数。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(k : ℕ) . (F(leastAbove(h, k)) ∧ k ≤ leastAbove(h, k)) ∧ (∀(y : ℕ) . F(y) ∧ k ≤ y ⟶ leastAbove(h, k) ≤ y)
~~~

**范围**　k 自己也可能入选。要接着列举，就将已列出的末项加一作新下界。

### 2038

辅助引理　[`listed`](../../PhilosophyLean/FregeRussellBooks.lean#L1366)

若 F 在自然数中无上界，先取满足 F 的最小项，此后每次从刚取得的数加一开始找。列到的每一项都满足 F。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(n : ℕ) . F(listMembers(h, n))
~~~

**范围**　无界保证每次都还有合适的项。最小性的作用见后面逐项列尽的证明。

### 2039

辅助引理　[`rising`](../../PhilosophyLean/FregeRussellBooks.lean#L1371)

同一列中较小的下标总给出较小的值。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(i, j : ℕ) . i < j ⟶ listMembers(h, i) < listMembers(h, j)
~~~

**范围**　这里的递增是严格的。互异由此得到，所列的值可以跳过不满足 F 的数。

### 2040

推论　[`listedAll`](../../PhilosophyLean/FregeRussellBooks.lean#L1381)

每个满足 F 的数在这张表里都占一个位置。

~~~text
∀(F : ℕ → Prop) . ∀(h : Prf(Unbounded(F))) . ∀(x : ℕ) . F(x) ⟶ (∃(i : ℕ) . listMembers(h, i) = x)
~~~

**范围**　若漏 x，最小性迫使每一项都在 x 以下。第 x 项已至少为 x，矛盾。

## 有限数外延的代表

[§§77、82–84，第 90、94–97 页，自然数域的构造](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=113>)

> Zahl 1

先用递增运算得到一列有限数外延，再给从空概念的数出发第 n 步所得的外延指定代表 n＋1。这样全部有限数的代表是正整数，剩下的无穷数外延用 0 代表。以下逐项核实这种编号保留了原来的紧接关系。

### 2041

辅助引理　[`termIsNumeral`](../../PhilosophyLean/FregeRussellBooks.lean#L1445)

用自然数域构成的这套基数运算中，第 n 个递归项等于从空概念的数外延递增 n 次所得的外延。

~~~text
∀(n : ℕ) . term(natSeries, n) = numeral(ℕ, n)
~~~

**范围**　此步比较的两边都是收取概念的外延。

### 2042

推论　[`finiteCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1452)

给第 n 个有限外延编码确实得到 n＋1。

~~~text
∀(n : ℕ) . code(numeral(ℕ, n)) = n + 1
~~~

**范围**　程序从可能的编号中选取一个，所以仍须证明编号的唯一性。

### 2043

例证　[`zeroCode`](../../PhilosophyLean/FregeRussellBooks.lean#L1459)

这套同域计数把空概念的数放在对象 1 上。

~~~text
zero(sameDomain) = 1
~~~

**范围**　1 是这里的第一个正编号，代表从零步起的起点。

### 2044

辅助引理　[`numeralWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L1461)

任一有限编号的外延都是某个自然数概念的数外延。

~~~text
∀(n : ℕ) . ∃(F : ℕ → Prop) . numberExtension(F) = numeral(ℕ, n)
~~~

**范围**　用给定的无限对象域上的一列不同对象，逐步取得所需的概念。

### 2045

推论　[`everyStep`](../../PhilosophyLean/FregeRussellBooks.lean#L1466)

在这里的计数解释中，编号 n＋2 直接接在编号 n＋1 之后。

~~~text
∀(n : ℕ) . Next(sameDomain, n + 1, n + 2)
~~~

**范围**　先在概念里找出可删的一项，再把删前、删后的数外延各自编号。

### 2046

推论　[`finiteCodes`](../../PhilosophyLean/FregeRussellBooks.lean#L1482)

每个正代码都在从本模型的零出发的列中。

~~~text
∀(x : ℕ) . Finite(sameDomain, x + 1)
~~~

**范围**　从代码 1 起，按前条反复推进。反向排除代码 0 另须关于无穷数的论证。

### 2047

推论　[`zeroAndSuccessorUnderANewAssignment`](../../PhilosophyLean/FregeRussellBooks.lean#L1593)

给每个数换一个代表，不同对象仍换成不同对象。若 J 给每个概念的数正是由 K 的数这样换来的，就把 K 的零送到 J 的零。原先两项紧接，恰当新代表也紧接。

~~~text
∀(A : 𝒰[u]) (K, J : Counting(A,A)) (f : A → A) . (∀(a, b : A) . f(a) = f(b) ⟶ a = b) ⟶ (∀(F : A → Prop) . Counting.count(J,F) = f(Counting.count(K,F))) ⟶ Counting.zero(J) = f(Counting.zero(K)) ∧ (∀(a, b : A) . Counting.Next(K,a,b) ↔ Counting.Next(J,f(a),f(b)))
~~~

**范围**　§74 数同一个空概念。§76 在两套计数中都可取原来的概念，删去原来那个对象。由新代表往回推要用到代表不会合并。

### 2048

例证　[`everyObjectIsNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L1612)

在原编号中任给一个对象 x，总有一个概念的数以它为代表。

~~~text
∀(x : ℕ) . ∃(F : ℕ → Prop) . count(sameDomain, F) = x
~~~

**范围**　正编号留给有限数外延，0 留给无穷数外延。这个模型因此没有空出的非数位置。

## 逐项补出所引用的证明

[§§2–4，第 2–5 页，参看 §90 第 102 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=27>)

> Urwahrheiten

证明的起点若还能证明，弗雷格要求继续上溯。将原先略去的推理补在各个引用处时，说明定义可用的那一支也需要补足。下面对证明的各个末步做这件事。

### 2049

辅助引理　[`replaceTerminalGrounds`](../../PhilosophyLean/FregeRussellBooks.lean#L1656)

将实际用到的每一项起点换成一份以给定真理为据的证明，就得到仍以原判断作结论、从这些真理出发的证明。

~~~text
∀(P : 𝒰[u]) (S : Calculus(P)) (p : P) (t : ProofTree(S,p)) (bases : P → Prop) . (∀(q : P) . cited(t,q) ⟶ grounded(S,bases,q)) ⟶ grounded(S,bases,p)
~~~

**范围**　到达一项起点时，直接换入所给的证明。遇到推理或定义时，在两支上分别做这件事，再接回原来的末步。

## 每一个对象画一笔

[§§42–43，第 54–55 页，接 §76 第 89–90 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=78>)

> mit einem Strich

施罗德说每一项都只划记一次。若新增的是未记过的一项，去掉它就恰好还原旧表所列的范围。这正合于 §76 说明紧接关系的方法。按表长逐步做下去，可以在两张表之间比较划数和所记的数。

### 2050

推论　[`freshStep`](../../PhilosophyLean/FregeRussellBooks.lean#L2979)

若 a 从未在表中出现，把它添在表头，新表所列对象的数便紧随旧表所列对象的数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (a : A) (xs : List(A)) . ¬entries(xs, a) ⟶ Next(C, count(C, entries(xs)), count(C, entries(a ∷ xs)))
~~~

**范围**　去掉这个对象，所余恰好是旧表所列的对象。只做这一步时，旧表里即使另有重复也无妨。

### 2051

推论　[`countByStrokes`](../../PhilosophyLean/FregeRussellBooks.lean#L2992)

若两表各自不重复记同一项，则所列对象等数恰在表的长度相同时。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (xs, ys : List(A)) . once(xs) ⟶ once(ys) ⟶ (count(C, entries(xs)) = count(C, entries(ys)) ↔ len(xs) = len(ys))
~~~

**范围**　反复去掉表头，再用直接前后项的唯一性比较余表。要知道原来想数的各项是否都在表里，还要核实有没有漏记。

## 每部分都可以再分

[§54，第 66 页，参看 §§79–83 第 92–96 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=89>)

> Begriff des Rothen

第 66 页用红物的分割说明有些概念可作多种分割。把这点取成每个实例内还有同类的真部分，可以逐次选出一列，后项始终是前项的真部分。这里用从自然数到各实例的单射表示有这样一列。再从零出发，证明有限数所数的概念排不出这种列。

### 2052

辅助引理　[`removeFromEndless`](../../PhilosophyLean/FregeRussellBooks.lean#L3276)

若 F 已有无限互异的一列，去掉任意一个对象后仍有这样的一列。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . endless(F) ⟶ (∀(x : A) . endless(without(F, x)))
~~~

**范围**　若原列经过此点，改用它以后的尾部。否则原列照用。

### 2053

辅助引理　[`transferEndless`](../../PhilosophyLean/FregeRussellBooks.lean#L3290)

若 F 和 G 等数，且 F 中可排出无限互异的一列，G 中也可以。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Equinumerous(F, G) ⟶ endless(F) ⟶ endless(G)
~~~

**范围**　沿一一配对把见证送过去，无须让原列列尽 F。

### 2054

推论　[`finiteBound`](../../PhilosophyLean/FregeRussellBooks.lean#L3302)

若 n 在从零起的有限数列中，任何计为 n 的概念都排不出无限互异的一列。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : Counting(A, B)) (n : B) . Finite(C, n) ⟶ (∀(F : A → Prop) . count(C, F) = n ⟶ ¬endless(F))
~~~

**范围**　若后项的概念有这种列，先沿配对把列传到见证概念 G，再删去一项，余列即落在前项所数的概念下。零所数的概念为空，递推由此开始。

### 2055

推论　[`descent`](../../PhilosophyLean/FregeRussellBooks.lean#L3313)

若真部分关系无自指且传递，F 非空且每个实例之内都有同属 F 的真部分，便可排出无限多个相异的 F。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (part : A → A → Prop) . (∀(a : A) . ¬part(a, a)) ⟶ (∀(a, b, c : A) . part(a, b) ⟶ part(b, c) ⟶ part(a, c)) ⟶ (∃(a : A) . F(a)) ⟶ (∀(a : A) . F(a) ⟶ (∃(b : A) . F(b) ∧ part(b, a))) ⟶ endless(F)
~~~

**范围**　以选择函数逐次取合格真部分。传递性保证任意后项都是前项的真部分，无自指保证它们有别。

## 第一偶数之前没有末一项

[§86，第 98 页，初版原例及从一开始的读法](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=121>)

> unmittelbar der 0 vorhergehen

把第一偶数之前的任一个奇数再加二，所得奇数仍在第一偶数之前。两种读法都用到这一步。在关系意义的先后中可以把第一偶数排到十三以后。在直接相邻的关系中却找不出到达第一偶数的最后一步。

### 2056

推论　[`firstEven`](../../PhilosophyLean/FregeRussellBooks.lean#L4408)

以零或一作数域起点，取相应的第一偶数 t。十三在 t 之前，t 没有直接前项，因此也不按紧接关系的跟随定义接在十三之后。

~~~text
∀(k, t : ℕ) . k ≤ 1 ⟶ k ≤ t ⟶ t mod 2 = 0 ⟶ t ≤ k + 1 ⟶ oddFirst(k, 13, t) ∧ (∀(x : ℕ) . ¬adjacent(oddFirst(k), x, t)) ∧ ¬Follows(adjacent(oddFirst(k)), 13, t)
~~~

**范围**　起点为零取 t＝0，起点为一取 t＝2。若有一项在 t 之前，必为奇数，再加二仍在两者之间。

## 并排标志的有限交与并

[§88，第 100 页及双星号注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=123>)

> schon gegebenen Linien

若对某两点，各个既有区域都同时收入或同时不收入它们，那么重新划出的公共部分和由几个区域合成的部分也仍然如此。这里用「且」「或」逐层读第 100 页的比方。

### 2057

辅助引理　[`sameMarks`](../../PhilosophyLean/FregeRussellBooks.lean#L4450)

若 x 与 y 对每个初始标志的归属相同，对用这些标志反复作交和并所得的条件，归属仍相同。

~~~text
∀(B : 𝒰[v]) (I : 𝒰[u]) (test : I → B → Prop) (x, y : B) . (∀(i : I) . test(i, x) ↔ test(i, y)) ⟶ (∀(m : Marks(I)) . satisfies(test, x, m) ↔ satisfies(test, y, m))
~~~

**范围**　按有限表达式归纳。合取取两边同时成立，析取取至少一边成立。两种运算都保留原有的逐项相合。

## 满足结合律和逆解条件的整数运算

[§§98–99，第 109–110 页，参汉克尔第 18–20、29 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=133>)

> Multiplication Addition zu nennen

弗雷格指出只给性质可以用来推导定理，尚须有已经给出的运算才能应用定理。补证对整数 x、y 定义 x 与 y 的运算结果为 x＋y＋k。固定 k 就能分别验算所列性质，并在 2 和 3 上比较结果。

### 2058

例证　[`translations`](../../PhilosophyLean/FregeRussellBooks.lean#L4563)

对每个整数 k，取两项的和再加 k，所得运算可结合、可交换，固定右项和结果能唯一找回左项。

~~~text
∀(k : ℤ) . additionTest(λ(a, b : ℤ) . (a + b) + k)
~~~

**范围**　给定右项 b 和结果 c，左项必等于 c−b−k。这里还要求交换律，汉克尔第 29 页先不加这一条。

## 从计数反求外延的成员

[§107，第 117 页，回读 §68 第 79–80 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=140>)

> Umfang des Begriffes

第 117 页把只在一边出现数项的等式重新提起。这里从已有的同域计数倒过来构成外延。若若干概念的数都等于 a，就看它们与其中一个 F 的关系。再用 F 自身作一个成员，便能从构成的外延读回原来那个 a。

### 2059

推论　[`readBack`](../../PhilosophyLean/FregeRussellBooks.lean#L5429)

以 a 为数的概念全体等于 F 的数外延，当且仅当 F 的数等于 a。

~~~text
∀(A : 𝒰[u]) (C : Counting(A, A)) (F : A → Prop) (a : A) . fromCount(C, a) = numberExtension(F) ↔ count(C, F) = a
~~~

**范围**　正向取 F 自己作成员。反向逐项用已有的等数判准。这里从计数去构造外延，§68 的定义则以已知外延来说明数。

### 2060

辅助引理　[`membersOfACountedFamily`](../../PhilosophyLean/FregeRussellBooks.lean#L5449)

如果 F 是以 a 为数的概念之一，那么 H 在这一族中恰当 H 和 F 可以一一配对。

~~~text
∀(A : 𝒰[u]) (C : Counting(A,A)) (a : A) (F : A → Prop) . fromCount(C,a,F) ⟶ (∀(H : A → Prop) . fromCount(C,a,H) ↔ Equinumerous(H,F))
~~~

**范围**　以 a 替换 F 的数，所剩的等式就是 H 与 F 的数相同。

### 2061

推论　[`aCommonConceptDeterminesTheNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L5469)

以 a 为数的概念和以 b 为数的概念有共同成员，当且仅当 a＝b，且确有一个概念的数为 a。

~~~text
∀(A : 𝒰[u]) (C : Counting(A,A)) (a, b : A) . (∃(F : A → Prop) . fromCount(C,a,F) ∧ fromCount(C,b,F)) ↔ a = b ∧ (∃(F : A → Prop) . Counting.count(C,F) = a)
~~~

**范围**　对象域也可以含没有概念以之为数的对象，所以反向还须给出实例。正向以共同成员 F 的数为中项即可。

## 由条件句读出含首项的系列

[《概念文字》第 71 页，99 式，回看 45–46 页，另见 86–87 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82>)

> z gehört der mit x anfangenden f-Reihe an

第 99 式写「若 z 不跟随 x，便有 z 与 x 相同」。弗雷格也读成 z 属于始于 x 的系列。下文简证以 Sxy 表 y 跟随 x，Wxy 表 y 属于始于 x 的系列，以 Cmy 表「若非 Sym 则 Wmy」。原号各式的记录以 n 开头，保留原来的条件顺序和同一两端的写法。

### 2062

辅助引理　[`unpack`](../../PhilosophyLean/FregeRussellBooks.lean#L5591)

「若非 p 则 q」同「p 或 q」等值。

~~~text
∀(p, q : Prop) . EitherOf(p, q) ↔ p ∨ q
~~~

**范围**　从条件句读回析取，证明依 p 是否成立分情形，用到经典逻辑。这里取相容的或。

### 2063

概念与条件　[`weakMeaning`](../../PhilosophyLean/FregeRussellBooks.lean#L5599)

简证的 Wxy 等于说 x 与 y 相同或 y 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . Weak(R, x, y) ↔ Reach(R, x, y)
~~~

**范围**　这里的 W 把同一式写作 x＝y。印本的第 99 式把所属的那一项写在同一式左边。

### 2064

概念与条件　[`comparisonMeaning`](../../PhilosophyLean/FregeRussellBooks.lean#L5602)

Cmy 展开为 m 跟随 y，或 y＝m，或 y 跟随 m。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (y, m : A) . Comparable(R, m, y) ↔ Follows(R, y, m) ∨ y = m ∨ Follows(R, m, y)
~~~

**范围**　从内层 W 读回时交换同一式两端。一个与自身相同的项还可能跟随自身，第 62 页注已提到列可成环。

## 从第一层或由起点传到 y

[《概念文字》第 55–65 页，69、75–83 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=73>)

> Wenn y in der f-Reihe auf x folgt

第 77 式取「x 的每个直接结果都有 P」作条件，第 81 式改用 P(x)。换得过来，是因为另有遗传这一项，足以从起点推出第一层。第 82 式把导出 P(x) 的根据再写进条件。

### 2065

概念与条件　[`inheritance`](../../PhilosophyLean/FregeRussellBooks.lean#L5608)

P 沿关系遗传，恰当对每个 a，从 P(a) 可得 a 的每个直接结果都有 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (P : A → Prop) . Hereditary(R, P) ↔ (∀(a : A) . P(a) ⟶ First(R, a, P))
~~~

**范围**　第 69 式规定缩写，75 从展开式回到这个缩写。第 60 页印出的第 75 式须依第 69 式校读，见逐式校记。这里把条件和量词按这两种写法重新排列。

### 2066

推论　[`line77`](../../PhilosophyLean/FregeRussellBooks.lean#L5613)

若 y 跟随 x，P 会遗传，且 x 的直接结果全有 P，那么 y 有 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (P : A → Prop) . Follows(R, x, y) ⟶ Hereditary(R, P) ⟶ First(R, x, P) ⟶ P(y)
~~~

**范围**　在所有性质的量化中取 P。起步的假定落在第一层。

### 2067

推论　[`line81`](../../PhilosophyLean/FregeRussellBooks.lean#L5617)

若 y 跟随 x，P 会遗传且 x 有 P，那么 y 有 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (P : A → Prop) . Follows(R, x, y) ⟶ Hereditary(R, P) ⟶ P(x) ⟶ P(y)
~~~

**范围**　由起点通过遗传推出第一层，再用第 77 式。第 64 页脚注把伯努利归纳法追溯到这条推断。

### 2068

推论　[`supplyTheInitialProperty82`](../../PhilosophyLean/FregeRussellBooks.lean#L5623)

若 a 足以推出 P(x)，那么凭 P 的遗传性、a 和 y 跟随 x，就能推出 P(y)。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) (P : A → Prop) (a : Prop) . (a ⟶ P(x)) ⟶ Hereditary(R,P) ⟶ a ⟶ Follows(R,x,y) ⟶ P(y)
~~~

**范围**　第 83 式在 a 的位置用 h(x)，在 P 的位置用整个「若非 h 则 g」。第 36 式给出起点要用的条件句。

## 把一步接到跟随之后

[《概念文字》第 66–71 页，85–96 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=78>)

> z hat die Eigenschaft F

要把 y 到 z 的一步接在 x 后面，先保留任一性质 P 作参数，得出 P(z)。等 P 普遍化，才又读成跟随。

### 2069

推论　[`line88`](../../PhilosophyLean/FregeRussellBooks.lean#L5637)

若 y 直接通到 z，y 跟随 x，P 会遗传且在 x 的每一直接结果上成立，则 P(z)。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) (P : A → Prop) . R(y, z) ⟶ Follows(R, x, y) ⟶ Hereditary(R, P) ⟶ First(R, x, P) ⟶ P(z)
~~~

**范围**　先依 77 得 P(y)，再传一步。这里把第 88 式的末两个条件换了顺序。

### 2070

推论　[`line91`](../../PhilosophyLean/FregeRussellBooks.lean#L5641)

y 直接通到 z，则 z 跟随 y。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (y, z : A) . R(y, z) ⟶ Follows(R, y, z)
~~~

**范围**　第一层的全称式正能取 z。第 91 式印本用 x、y 作这两个位置。

### 2071

推论　[`line92`](../../PhilosophyLean/FregeRussellBooks.lean#L5643)

y 直接通到 z 且 x＝y，则 z 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ x = y ⟶ Follows(R, x, z)
~~~

**范围**　第 92 式先给同一，再给直接关系。这里取同一的对称式，仍在出发位置替换。

### 2072

推论　[`line96`](../../PhilosophyLean/FregeRussellBooks.lean#L5647)

由 y 直接通到 z 和 y 跟随 x，得 z 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ Follows(R, x, y) ⟶ Follows(R, x, z)
~~~

**范围**　将 88 留下的 P 遍取。第 96 式把 y 跟随 x 写在前面，接着在第 97 式概括 y 和 z。

## 从含首项的系列走一步便得跟随

[《概念文字》第 71–74 页，99–108 式](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=83>)

> Die Ableitung von (102)

y 在始于 x 的系列中，y 到 z 还有一步。若 y 已跟随 x，可用 96。否则依 99 得同一，再用 92。两路都得出 z 跟随 x。第 105 至 108 式又从这个结论推出 z 留在原来的系列中。

### 2073

推论　[`stepInside102`](../../PhilosophyLean/FregeRussellBooks.lean#L5653)

若 y 属于始于 x 的系列且 y 直接通到 z，则 z 跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . Weak(R,x,y) ⟶ R(y,z) ⟶ Follows(R,x,z)
~~~

**范围**　若 y 已跟随 x，接第 96 式。若未跟随，同一使第 92 式适用。两路合起来得到第 102 式。

### 2074

推论　[`foldWeak105`](../../PhilosophyLean/FregeRussellBooks.lean#L5663)

若由 z 不跟随 x 可推出 z＝x，那么 z 属于始于 x 的系列。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z : A) . (¬Follows(R,x,z) ⟶ z = x) ⟶ Weak(R,x,z)
~~~

**范围**　第 105 式按第 99 式收回缩写。简证的 W 将同一两边倒过来写，故多用同一的对称性。

### 2075

推论　[`changeConclusion107`](../../PhilosophyLean/FregeRussellBooks.lean#L5671)

若由 Wxy 和从 y 到 z 的直接一步可推得 z 跟随 x，那么同样两个条件便可推出 Wxz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . (Weak(R,x,y) ⟶ R(y,z) ⟶ Follows(R,x,z)) ⟶ Weak(R,x,y) ⟶ R(y,z) ⟶ Weak(R,x,z)
~~~

**范围**　先由「跟随」经第 105 式得到「属于」即第 106 式的推断。第 107 式将它接在两条件之后，还保留通到跟随的整个前件。

### 2076

推论　[`line108`](../../PhilosophyLean/FregeRussellBooks.lean#L5678)

从 y 到 z 的一步与 Wxy 可得 Wxz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . R(y, z) ⟶ Weak(R, x, y) ⟶ Weak(R, x, z)
~~~

**范围**　第 102 式正好补上第 107 式的前件。这里先给直接一步，后给原有的所属。

## 首层、系列所属与比较中的两个方向

[《概念文字》§30，第 74–77 页，式 108–114](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=86>)

> Ableitung von (111) in Worten

式 110 将始于 x 的系列所属传到某项以后的全体。式 111 只走一步，接上另一方向未成立的条件，供式 129 合并两路。式 112 至 114 则由同一的对称性把所属变为可比较。

### 2077

推论　[`transferMembership110`](../../PhilosophyLean/FregeRussellBooks.lean#L5688)

若 y 的所有直接结果都属于始于 x 的系列，且 m 跟随 y，那么 m 属于始于 x 的系列。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . First(R,y,Weak(R,x)) ⟶ Follows(R,y,m) ⟶ Weak(R,x,m)
~~~

**范围**　第 75 页列出第 109、78 式推出第 110 式。这里的简证从 109 取得遗传性，用 77 将首层所给的性质传给 m。第 124 式再以单值性给出首层条件。

### 2078

推论　[`compareFromMembership111`](../../PhilosophyLean/FregeRussellBooks.lean#L5697)

若 x 属于始于 m 的系列，x 直接通到 z，那么只要 m 不跟随 z，z 就属于始于 m 的系列。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . Weak(R,m,x) ⟶ R(x,z) ⟶ ¬Follows(R,z,m) ⟶ Weak(R,m,z)
~~~

**范围**　第 75 页由 108 和 25 得 111。简证用第 1 式添否定前件，保留原有的所属结论。

### 2079

推论　[`line112`](../../PhilosophyLean/FregeRussellBooks.lean#L5703)

若 x＝y，则 y 属于始于 x 的系列。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . x = y ⟶ Weak(R, x, y)
~~~

**范围**　印本取 z＝x 得 Wxz。这里在简证的 W 中将同一两端都调过来写。

### 2080

推论　[`reversedMembership113`](../../PhilosophyLean/FregeRussellBooks.lean#L5707)

若由 Wzm 和 m 不跟随 z 可得 z＝m，则据同样的两个条件可得 Wmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (z, m : A) . (Weak(R,z,m) ⟶ ¬Follows(R,z,m) ⟶ z = m) ⟶ Weak(R,z,m) ⟶ ¬Follows(R,z,m) ⟶ Weak(R,m,z)
~~~

**范围**　第 113 式保留整条推出同一的前件。由第 112 式把同一变成倒过来看的所属。第 114 式再用 104 补上前件。

### 2081

推论　[`line114`](../../PhilosophyLean/FregeRussellBooks.lean#L5715)

若 m 在始于 z 的系列里，z 便可同 m 比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (z, m : A) . Weak(R, z, m) ⟶ Comparable(R, m, z)
~~~

**范围**　在 m 没有跟随 z 的条件下，由 113 得到 z 在始于 m 的系列里。二者的位置在这里换过一次。

## 由单值确定第一步的结果

[《概念文字》§31，第 77–82 页，式 115–127](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=88>)

> das Verfahren f ist eindeutig

第 115 式的单值条件比较同一出发点的两个结果。已知从 x 到 z，任一直接结果 y 只好就是 z，因而也在始于 z 的系列中。式 124 将所属传至 x 之后任意的 m，再用 114，便得到比较中的一路。

### 2082

推论　[`line120`](../../PhilosophyLean/FregeRussellBooks.lean#L5719)

关系单值，且 x 既直接通到 z 又直接通到 y，则 z＝y。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, z : A) . Unique(R) ⟶ R(x, z) ⟶ R(x, y) ⟶ z = y
~~~

**范围**　第 120 式把后给的直接结果写在等号左边。这里随简证的 W 改用相反次序。

### 2083

推论　[`line122`](../../PhilosophyLean/FregeRussellBooks.lean#L5722)

关系单值且 x 直接通到 z，则 x 的每个直接结果都在始于 z 的系列中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z : A) . Unique(R) ⟶ R(x, z) ⟶ First(R, x, Weak(R, z))
~~~

**范围**　用第 112 式从同一推出所属。第 122 式还给另一个直接结果留着字母位置，此处已作接入 123 所需的概括。

### 2084

辅助引理　[`line125`](../../PhilosophyLean/FregeRussellBooks.lean#L5729)

若 x 直接通到 z，关系单值，且 Wzm 足以推出 Cmz，那么只要 m 跟随 x 就可推出 Cmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ (Weak(R, z, m) ⟶ Comparable(R, m, z)) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, z)
~~~

**范围**　第 125 式将待接入的整个条件放在最外层。简证将它移到给出单值之后，Wzm 依 124 取得。

### 2085

推论　[`line126`](../../PhilosophyLean/FregeRussellBooks.lean#L5733)

若 x 直接通到 z，关系单值，且 m 跟随 x，则 z 可同 m 比较。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ Follows(R, x, m) ⟶ Comparable(R, m, z)
~~~

**范围**　第 114 式填上前条留出的条件。比较的对象是直接结果 z 和跟随者 m。

### 2086

推论　[`line127`](../../PhilosophyLean/FregeRussellBooks.lean#L5736)

若 x 直接通到 z，关系单值，m 不跟随 z 却跟随 x，那么 z 属于始于 m 的系列。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . R(x, z) ⟶ Unique(R) ⟶ ¬Follows(R, z, m) ⟶ Follows(R, x, m) ⟶ Weak(R, m, z)
~~~

**范围**　第 127 式为与 51 相接，把 m 跟随 x 移到直接一步之前。简证把比较里的否定条件移到 m 跟随 x 之前，下一步还会换回。

## 以第 51 式合并通向比较的两路

[《概念文字》第 83–86 页，128–133 式，回指第 50 页 51](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=94>)

> In Worten lautet (129) so

固定 m。若 m 跟随 x，第 127 式在单值条件下推出 x 的任一直接结果与 m 可比较。若 m 不跟随 x，Cmx 便给出 Wmx，这一路有第 111 式。两路合用第 51 式，再把两个对象位置概括起来，就得到可比较性的遗传。

### 2087

推论　[`combineUnderA51`](../../PhilosophyLean/FregeRussellBooks.lean#L5742)

若由 a、b 可得 c，由 d 可得 c，那么给出 a 和「非 b 即得 d」，便可推出 c。

~~~text
∀(a, b, c, d : Prop) . (a ⟶ b ⟶ c) ⟶ (d ⟶ c) ⟶ a ⟶ (¬b ⟶ d) ⟶ c
~~~

**范围**　式 128 取 a 为单值。末一条件正合可比较性的写法。简证对 b 分情形，逐式记录中则按式 51 以前的推演接入。

### 2088

推论　[`combineComparisons128`](../../PhilosophyLean/FregeRussellBooks.lean#L5752)

若 Wmx 和从 x 到 z 的一步可得 Cmz，那么在单值条件下，由 Cmx 和这一步也可得 Cmz。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, z, m : A) . (Weak(R,m,x) ⟶ R(x,z) ⟶ Comparable(R,m,z)) ⟶ Unique(R) ⟶ Comparable(R,m,x) ⟶ R(x,z) ⟶ Comparable(R,m,z)
~~~

**范围**　用 51，令 b 表 m 跟随 x，d 表 Wmx，c 表从这一步可得 Cmz。式 127 补上第一路，式 111 是下一步要用的第二路。

### 2089

推论　[`collectComparison130`](../../PhilosophyLean/FregeRussellBooks.lean#L5766)

若能从「任一可同 m 比较的项都把比较传给直接结果」推出这个性质遗传，那么由单值即可推出这种遗传。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (m : A) . ((∀(x : A) . Comparable(R,m,x) ⟶ First(R,x,Comparable(R,m))) ⟶ Hereditary(R,Comparable(R,m))) ⟶ Unique(R) ⟶ Hereditary(R,Comparable(R,m))
~~~

**范围**　先把式 129 的两个对象位置概括起来。第 130 式还保留从这条全称式过渡到遗传性的前提。

### 2090

推论　[`line131`](../../PhilosophyLean/FregeRussellBooks.lean#L5773)

若关系单值，任取 m，「可与 m 比较」这一整项性质沿关系遗传。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Unique(R) ⟶ (∀(m : A) . Hereditary(R, Comparable(R, m)))
~~~

**范围**　由式 75 收回缩写。传递的是整体，沿前后各步成立的可以是不同的一支。

### 2091

推论　[`insertHeredity132`](../../PhilosophyLean/FregeRussellBooks.lean#L5779)

若从比较的遗传性、m 跟随 x 和 y 跟随 x 可得 Cmy，那么也可把其中的遗传性换成单值。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y, m : A) . (Hereditary(R,Comparable(R,m)) ⟶ Follows(R,x,m) ⟶ Follows(R,x,y) ⟶ Comparable(R,m,y)) ⟶ Unique(R) ⟶ Follows(R,x,m) ⟶ Follows(R,x,y) ⟶ Comparable(R,m,y)
~~~

**范围**　式 131 由单值给出遗传性。式 132 仍保留整条推断作前件，待式 83 换入所需的两个性质。

## 人的孩子与逐颗取豆的一步

[《概念文字》§§24、27，第 58、64 页，式 69、81](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=69>)

> jedes Kind eines Menschen wieder ein Mensch

人和孩子的例子规定两个位置的次序。豆堆例还规定下一项恰好装着前一项除一颗以外的全部豆子。这里逐一列出豆子，用不重复来保证一旦取去某颗，它便不再列于其余豆子之中。

### 2092

概念与条件　[`humanityIsHereditary`](../../PhilosophyLean/FregeRussellBooks.lean#L5814)

在亲子关系中「是人」具有遗传性，意即任取 m 和 n，若 m 是人且 n 是 m 的孩子，n 也是人。

~~~text
∀(A : 𝒰[u]) (child : A → A → Prop) (human : A → Prop) . Hereditary(child,human) ↔ (∀(m, n : A) . human(m) ⟶ child(m,n) ⟶ human(n))
~~~

**范围**　原页第一个位置放亲本，第二个放孩子。式 69 的两个希腊字母用以复原先后位置，展开时分别让不同的德文字母占据。

### 2093

辅助引理　[`discardNamedBean`](../../PhilosophyLean/FregeRussellBooks.lean#L5827)

若表首那颗豆子不再见于余表，只取余表中的豆子，恰是从原有豆子中取去一颗。

~~~text
∀(A : 𝒰[u]) (a : A) (xs : List(A)) . ¬entries(xs,a) ⟶ takeBean(entries(List.cons(a,xs)),entries(xs))
~~~

**范围**　按第 64 页「此外一无所有」的限定，用概念相等写出余下的内容。表的先后只用来指明这一回拿去的是哪一颗。

### 2094

辅助引理　[`reachOneBean`](../../PhilosophyLean/FregeRussellBooks.lean#L5854)

逐颗列出有限且非空的豆子，每颗只列一次。从所列的豆子起，逐次取去一颗，就能到只剩一颗的情形。

~~~text
∀(A : 𝒰[u]) (a : A) (xs : List(A)) . once(List.cons(a,xs)) ⟶ (∃(b : A) . Reach(takeBean,entries(List.cons(a,xs)),λ(t : A) . t = b))
~~~

**范围**　这是为式 81 的应用补出的可达性证明。若起初就只列了一颗，取含起点的系列即可。其余情形先拿去表首的豆子，再用余表的归纳结论。

## 从条件判断 1、2 推到传递式 5

[《概念文字》§§14–15，第 26–32 页，式 1–5](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=37>)

> wenn ein Satz a gilt

第 26 页说，若三角形 ABC 内角之和是两个直角，那么即使再给出角 ABC 是直角，这个和仍是两个直角。这是式 1。接着用式 2 将同一条件用在两个位置。从这里起，n 号是初版的式号，回译依 D 推演所用字母。原页字母、左右各处的代入可对照逐式重演。式 5、20 等十项已在前面随主要推断列出。

### 2095

概念与条件　[`n1`](../../PhilosophyLean/FregeRussellBooks.lean#L6941) · [初版式 1](../Replay-lines.md#n1)

给出 a 后，不论再给什么 b，仍可得 a。

~~~text
∀(a, b : Prop) . D(a ⟶ b ⟶ a)
~~~

**范围**　第 26 页把它列作九个起点之一。判断的是整个条件句。例中的内角和定理本身还不是这一步的结论。

### 2096

概念与条件　[`n2`](../../PhilosophyLean/FregeRussellBooks.lean#L6942) · [初版式 2](../Replay-lines.md#n2)

若由 a 和 b 可得 c，又由 a 能得 b，则单凭 a 便能得 c。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

**范围**　这里的 a、b、c 对应印本 c、b、a。第 29 页的例子把它们分别读成数列 Z 逐项增大、M 大于 L、N 大于 L。

### 2097

推论　[`n3`](../../PhilosophyLean/FregeRussellBooks.lean#L6943) · [初版式 3](../Replay-lines.md#n3)

给定 b 足以得 c，再给由 a、b 得 c 的规则及 a 足以得 b 的规则，便有 a 足以得 c。

~~~text
∀(a, b, c : Prop) . D((b ⟶ c) ⟶ (a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

**范围**　用 1 将 2 整体放在「b 足以得 c」之下。第 29 页列省式，第 30 页把横线上下的推断完整写出。

### 2098

推论　[`n4`](../../PhilosophyLean/FregeRussellBooks.lean#L6944) · [初版式 4](../Replay-lines.md#n4)

若从「b 则 c」可以得到「a、b 则 c」，那么有「b 则 c」与「a 则 b」就有「a 则 c」。

~~~text
∀(a, b, c : Prop) . D(((b ⟶ c) ⟶ a ⟶ b ⟶ c) ⟶ (b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c)
~~~

**范围**　最前面仍是一整条带条件的规则，按第 32 页的代入表用 1 去满足它，才得到 5。

## 从按键通电到抽气机的两个条件

[《概念文字》§§15–16，第 33–36 页，式 5–11](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=45>)

> Kolben K einer Luftpumpe

第 33 页举按下电键 T、导线 D 通电、铁块 E 磁化，示范式 5 怎样接上两条条件句。到式 7，取得中项要两个条件。活塞从最左端走到最右端，旋塞又在位置 I，若这使容器内空气密度减半，而密度减半又使气压计示值减半，就可把两个条件一并接到最后的结论上。

### 2099

推论　[`n6`](../../PhilosophyLean/FregeRussellBooks.lean#L6946) · [初版式 6](../Replay-lines.md#n6)

若由 a、b 可得 c，则给出 a 之后，凭「由 d 得 b」与 d 就能得 c。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ (d ⟶ b) ⟶ d ⟶ c)
~~~

**范围**　将 5 用两次。a 给出从 b 到 c 的条件句，接下去才用 d 取得 b。

### 2100

推论　[`n7`](../../PhilosophyLean/FregeRussellBooks.lean#L6947) · [初版式 7](../Replay-lines.md#n7)

若由 a 可得 b，且由 c、d 可得 a，则由 c、d 可得 b。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b) ⟶ (c ⟶ d ⟶ a) ⟶ c ⟶ d ⟶ b)
~~~

**范围**　第 34 页例中，简记的 a 是密度减半，b 是气压计示值减半。c、d 分别取活塞的行程和旋塞的位置。

### 2101

概念与条件　[`n8`](../../PhilosophyLean/FregeRussellBooks.lean#L6948) · [初版式 8](../Replay-lines.md#n8)

若依次给出 a、b 可得 c，则依次给出 b、a 也可得 c。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ b ⟶ a ⟶ c)
~~~

**范围**　第 35 页列为起式。两种写法排除的是同一情形，即两条件成立而结论不成立。

### 2102

推论　[`n9`](../../PhilosophyLean/FregeRussellBooks.lean#L6949) · [初版式 9](../Replay-lines.md#n9)

若由 a 能得 b，再由 b 能得 c，便有 a 能得 c。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (b ⟶ c) ⟶ a ⟶ c)
~~~

**范围**　用式 8 将式 5 的两个整句交换位置，各句自身的推断方向照旧。

### 2103

推论　[`n10`](../../PhilosophyLean/FregeRussellBooks.lean#L6950) · [初版式 10](../Replay-lines.md#n10)

若凭「a、b 则 c」能得 d，那么凭「b、a 则 c」也能得 d。

~~~text
∀(a, b, c, d : Prop) . D(((a ⟶ b ⟶ c) ⟶ d) ⟶ (b ⟶ a ⟶ c) ⟶ d)
~~~

**范围**　交换发生在供作前提的句子里面。由交换后的句子可以找回原句。

### 2104

推论　[`n11`](../../PhilosophyLean/FregeRussellBooks.lean#L6951) · [初版式 11](../Replay-lines.md#n11)

若有「a 则 b」便足以推出 c，那么给 b 便足以推出 c。

~~~text
∀(a, b, c : Prop) . D(((a ⟶ b) ⟶ c) ⟶ b ⟶ c)
~~~

**范围**　由 1，给 b 就可得「a 则 b」。第 36 页也把这一内层条件句读成 b 或非 a。

## 多重条件中的局部换位

[《概念文字》§16，第 37–39 页，式 12–17，参看 41 页式 22](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=48>)

> die Reihenfolge abgeändert werden kann

第 37 页点出式 12 至 17 和 22 的共同用途。将多项条件依次列开，可把某项移到最外面以便分离，也可在保留外面几项的情形下只换里面两项。以下各项依回译中的从左到右次序编号，结论另列。

### 2105

推论　[`n12`](../../PhilosophyLean/FregeRussellBooks.lean#L6952) · [初版式 12](../Replay-lines.md#n12)

可把依次从 a、b、c 得 d 的条件句改成依次从 a、c、b 得 d。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ a ⟶ c ⟶ b ⟶ d)
~~~

**范围**　第一项不动。第 60 式据此整理取全称判断实例之后的两个位置。

### 2106

推论　[`n13`](../../PhilosophyLean/FregeRussellBooks.lean#L6953) · [初版式 13](../Replay-lines.md#n13)

从 a、b、c 得 d 的次序可改成 c、a、b。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ c ⟶ a ⟶ b ⟶ d)
~~~

**范围**　取得 12 后，代入另一条 12。余下两条件的相对次序保留。

### 2107

推论　[`n14`](../../PhilosophyLean/FregeRussellBooks.lean#L6954) · [初版式 14](../Replay-lines.md#n14)

从 a、b、c、d 得 e 的次序可改成 a、d、b、c。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ a ⟶ d ⟶ b ⟶ c ⟶ e)
~~~

**范围**　外留一个 a，其余按 13 处理。

### 2108

推论　[`n15`](../../PhilosophyLean/FregeRussellBooks.lean#L6955) · [初版式 15](../Replay-lines.md#n15)

从 a、b、c、d 得 e 的次序可改成 d、a、b、c。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ d ⟶ a ⟶ b ⟶ c ⟶ e)
~~~

**范围**　在第 88 式中，用它把一项直接关系移到几条关于跟随和性质的条件之前。

### 2109

推论　[`n16`](../../PhilosophyLean/FregeRussellBooks.lean#L6956) · [初版式 16](../Replay-lines.md#n16)

从 a、b、c、d 得 e 的次序可改成 a、b、d、c。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e) ⟶ a ⟶ b ⟶ d ⟶ c ⟶ e)
~~~

**范围**　把 12 的两个条件句一起放到另加的一层条件之下。

### 2110

推论　[`n17`](../../PhilosophyLean/FregeRussellBooks.lean#L6957) · [初版式 17](../Replay-lines.md#n17)

从 a、b、c 得 d 的次序可改成 b、c、a。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ b ⟶ c ⟶ a ⟶ d)
~~~

**范围**　第 78 式据此把跟随放到遗传性和第一层之后。

## 把一项条件换成取得它的根据

[《概念文字》§16，第 39–42 页，式 18–23](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=50>)

取得一个条件可以另有根据，得到的结论还可以用作条件。式 18 从前面更换一项，式 19 和 20 在末尾续接一句。式 21 所分解的是一整个条件句。第 20 式已在前列。

### 2111

推论　[`n18`](../../PhilosophyLean/FregeRussellBooks.lean#L6958) · [初版式 18](../Replay-lines.md#n18)

若由 a、b 可得 c，又由 d 可得 a，按 b、d 次序即可得到 c。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (d ⟶ a) ⟶ b ⟶ d ⟶ c)
~~~

**范围**　先按 5 把 d 接到 a 上，再据 16 把作为根据的 d 摆到最后。

### 2112

推论　[`n19`](../../PhilosophyLean/FregeRussellBooks.lean#L6959) · [初版式 19](../Replay-lines.md#n19)

若由 a、b 可得 c，且由 c 可得 d，则由 a、b 可得 d。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ (c ⟶ d) ⟶ a ⟶ b ⟶ d)
~~~

**范围**　第 7 式先收下一条单条件规则。这里先收下双条件规则，第 40 页说两式只有不重要的区别。

### 2113

推论　[`n21`](../../PhilosophyLean/FregeRussellBooks.lean#L6961) · [初版式 21](../Replay-lines.md#n21)

若有「a 则 b」便可得 c，则依次有「a 则 d」「d 则 b」即可得 c。

~~~text
∀(a, b, c, d : Prop) . D(((a ⟶ b) ⟶ c) ⟶ (a ⟶ d) ⟶ (d ⟶ b) ⟶ c)
~~~

**范围**　由 9 将两条新给的条件句接起来，得出原来的前件。

### 2114

推论　[`n22`](../../PhilosophyLean/FregeRussellBooks.lean#L6962) · [初版式 22](../Replay-lines.md#n22)

由 a、b、c、d、e 得 f 时，前三个位置照旧，后两项可改排成 e、d。

~~~text
∀(a, b, c, d, e, f : Prop) . D((a ⟶ b ⟶ c ⟶ d ⟶ e ⟶ f) ⟶ a ⟶ b ⟶ c ⟶ e ⟶ d ⟶ f)
~~~

**范围**　在 16 之外多保留一层条件。下一行数个字母位置要以复合的判断填入。

### 2115

推论　[`n23`](../../PhilosophyLean/FregeRussellBooks.lean#L6963) · [初版式 23](../Replay-lines.md#n23)

若由 a、b、c 可得 d，且由 e 可得 a，那么由 b、c、e 可得 d。

~~~text
∀(a, b, c, d, e : Prop) . D((a ⟶ b ⟶ c ⟶ d) ⟶ (e ⟶ a) ⟶ b ⟶ c ⟶ e ⟶ d)
~~~

**范围**　式 18 引入取得 a 的根据 e，22 再把 e 放到最后。

## 给条件句添项和从断定作分离

[《概念文字》§16，第 42–43 页，式 24–27](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=53>)

第 24、25 式能在条件内部增加一项。第 26 式给「若 b 则 b」另留了一项在外面。要取出这条自身蕴涵式，弗雷格把已经有推演的内容代入最外层，再按分离法去掉。

### 2116

推论　[`n24`](../../PhilosophyLean/FregeRussellBooks.lean#L6964) · [初版式 24](../Replay-lines.md#n24)

若由 a 得 b，可在 a 之后再给 c 而仍得 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ a ⟶ c ⟶ b)
~~~

**范围**　用 1 外加条件，12 再把这项移到原有条件之后。

### 2117

推论　[`n25`](../../PhilosophyLean/FregeRussellBooks.lean#L6965) · [初版式 25](../Replay-lines.md#n25)

若由 a、b 得 c，可再给 d 而仍得 c。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ b ⟶ d ⟶ c)
~~~

**范围**　在 24 外面多留一项条件。第 111 式用它添入否定判断。

### 2118

推论　[`n26`](../../PhilosophyLean/FregeRussellBooks.lean#L6966) · [初版式 26](../Replay-lines.md#n26)

给出 a 以后，只要 b 就有 b。

~~~text
∀(a, b : Prop) . D(a ⟶ b ⟶ b)
~~~

**范围**　用第 8 式交换第 1 式里的两条件。下一步须用一条已有的判断填入 a 的位置。

### 2119

推论　[`n27`](../../PhilosophyLean/FregeRussellBooks.lean#L6967) · [初版式 27](../Replay-lines.md#n27)

若 a 则 a。

~~~text
∀(a : Prop) . D(a ⟶ a)
~~~

**范围**　用第 1 式填入 26 的外层条件再分离。初版代入表保留另一字母，D 中把它也取成 a。两条写法在分离后留下同一句。

## 逆否、两重否定和析取的换序

[《概念文字》§§17–18，第 43–45 页，式 28–33](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=54>)

> Uebergang vom modus ponens

第 28 式从给定的条件句得到逆否式。应用在「若非 b 则 a」上，会出现「若非 a 则非非 b」。借第 31 式才能在这里得到肯定的 b。弗雷格在第 45 页把所得读成 a 或 b 可以换成 b 或 a。

### 2120

概念与条件　[`n28`](../../PhilosophyLean/FregeRussellBooks.lean#L6971) · [初版式 28](../Replay-lines.md#n28)

若由 a 足以得 b，用非 b 可得非 a。

~~~text
∀(a, b : Prop) . D((a ⟶ b) ⟶ ¬b ⟶ ¬a)
~~~

**范围**　第 43 页的例子先给「若 M 活着，便在呼吸」，所以可由没有呼吸推到不再活着。第 28 式列为逆否的起式。

### 2121

推论　[`n29`](../../PhilosophyLean/FregeRussellBooks.lean#L6972) · [初版式 29](../Replay-lines.md#n29)

若由 a、b 可得 c，则给出 a 和非 c 便得非 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ a ⟶ ¬c ⟶ ¬b)
~~~

**范围**　先留住第一项，对余下的「b 则 c」用 28。

### 2122

推论　[`n30`](../../PhilosophyLean/FregeRussellBooks.lean#L6973) · [初版式 30](../Replay-lines.md#n30)

若由 a、b 可得 c，则给出 b 和非 c 便得非 a。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ c) ⟶ b ⟶ ¬c ⟶ ¬a)
~~~

**范围**　第 10 式在整个前件之内交换两项，再接 29。

### 2123

概念与条件　[`n31`](../../PhilosophyLean/FregeRussellBooks.lean#L6974) · [初版式 31](../Replay-lines.md#n31)

由非非 a 得 a。

~~~text
∀(a : Prop) . D(¬(¬a) ⟶ a)
~~~

**范围**　第 44 页以拉丁文「Duplex negatio affirmat」解释这一方向。反向引入双重否定列在 41。

### 2124

推论　[`n32`](../../PhilosophyLean/FregeRussellBooks.lean#L6975) · [初版式 32](../Replay-lines.md#n32)

若由 a、b 可得非非 c，则凭 a、b 可得 c。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b ⟶ ¬(¬c)) ⟶ a ⟶ b ⟶ c)
~~~

**范围**　这里保留 7 接 31 所得的一般式。印本三个位置分别用「非 b 则 a」、非 a、b 填入，这样才能把 28 接到前面。

### 2125

推论　[`n33`](../../PhilosophyLean/FregeRussellBooks.lean#L6976) · [初版式 33](../Replay-lines.md#n33)

若非 a 足以得 b，则由非 b 得 a。

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ ¬b ⟶ a)
~~~

**范围**　先逆否会得非非 a，还须前条消去两重否定。按第 45 页的析取读法，这正好调换两支。

## 阻碍、结果与相反的两个条件

[《概念文字》§18，第 45–46 页，式 34–40](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=56>)

> Hinderungsgrundes b

事件发生而且无阻碍时便有一个结果，由此可以在事情已发生而结果未出现时反推阻碍。把这推断中的几项换成更简单的内容，就会出现同一句的肯定和否定都给出的情形。第 36 式又提供了将一项肯定引入析取的办法。

### 2126

推论　[`n34`](../../PhilosophyLean/FregeRussellBooks.lean#L6977) · [初版式 34](../Replay-lines.md#n34)

若由 a、非 b 可得 c，则由 a、非 c 可得 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ a ⟶ ¬c ⟶ b)
~~~

**范围**　第 45 页所说的阻碍是 b。印本 c 表事情发生，a 表结果出现，在这里二者互换字母。

### 2127

推论　[`n35`](../../PhilosophyLean/FregeRussellBooks.lean#L6978) · [初版式 35](../Replay-lines.md#n35)

若由 a、非 b 可得 c，则由非 c、a 可得 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ ¬c ⟶ a ⟶ b)
~~~

**范围**　用第 12 式调换第 34 式后两条件，最前面的整句照旧。

### 2128

推论　[`n36`](../../PhilosophyLean/FregeRussellBooks.lean#L6979) · [初版式 36](../Replay-lines.md#n36)

先给 a，若又给非 a，任一 b 都可得。

~~~text
∀(a, b : Prop) . D(a ⟶ ¬a ⟶ b)
~~~

**范围**　第 46 页将它读作「若有 a，便有 a 或 b」。第 83 式用它由 h(x) 得到起点的复合性质。

### 2129

推论　[`n37`](../../PhilosophyLean/FregeRussellBooks.lean#L6980) · [初版式 37](../Replay-lines.md#n37)

若「非 a 则 b」足以给出 c，那么仅有 a 也可得 c。

~~~text
∀(a, b, c : Prop) . D(((¬a ⟶ b) ⟶ c) ⟶ a ⟶ c)
~~~

**范围**　第 46 页的例子先给「两因子中一个为零则乘积为零」。据此，单给第二个因子为零就可得乘积为零。

### 2130

推论　[`n38`](../../PhilosophyLean/FregeRussellBooks.lean#L6981) · [初版式 38](../Replay-lines.md#n38)

先给非 a，再给 a，仍可推出任一 b。

~~~text
∀(a, b : Prop) . D(¬a ⟶ a ⟶ b)
~~~

**范围**　以 8 改排 36 的条件，为重复使用同一假定作准备。

### 2131

推论　[`n39`](../../PhilosophyLean/FregeRussellBooks.lean#L6982) · [初版式 39](../Replay-lines.md#n39)

若由非 a 能得 a，则给出非 a 便有任意 b。

~~~text
∀(a, b : Prop) . D((¬a ⟶ a) ⟶ ¬a ⟶ b)
~~~

**范围**　式 2 将非 a 兼作 38 的一项和推出另一项的根据。

### 2132

推论　[`n40`](../../PhilosophyLean/FregeRussellBooks.lean#L6983) · [初版式 40](../Replay-lines.md#n40)

给出非 a 后，若非 b 能得 b，即得 b。

~~~text
∀(a, b : Prop) . D(¬a ⟶ (¬b ⟶ b) ⟶ b)
~~~

**范围**　用 35 将 39 中的关系改排，暂留下外层的非 a。第 42 式将给出可以填入的否定判断。

## 两种情形都得到同一句时的推断

[《概念文字》§19，第 47–48 页，式 41–46](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58>)

> zwei Fälle zu unterscheiden

先将整个「若 a 则 a」加上双重否定，填入式 40 所留的条件。第 43 式于是得到「若非 a 则 a，便有 a」。弗雷格读作只有 a 与 a 两种选择时就有 a。到了式 46，给定条件成立和不成立都可推出同一结论，就可以断定这个结论。

### 2133

概念与条件　[`n41`](../../PhilosophyLean/FregeRussellBooks.lean#L6984) · [初版式 41](../Replay-lines.md#n41)

由 a 得非非 a。

~~~text
∀(a : Prop) . D(a ⟶ ¬(¬a))
~~~

**范围**　第 47 页另列为起点，和第 31 式各表一个方向。

### 2134

推论　[`n42`](../../PhilosophyLean/FregeRussellBooks.lean#L6985) · [初版式 42](../Replay-lines.md#n42)

「若 a 则 a」的双重否定成立。

~~~text
∀(a : Prop) . D(¬(¬(a ⟶ a)))
~~~

**范围**　先有 27，再用 41。两个否定都管到整个条件句。

### 2135

推论　[`n43`](../../PhilosophyLean/FregeRussellBooks.lean#L6986) · [初版式 43](../Replay-lines.md#n43)

若非 a 可得 a，便可得 a。

~~~text
∀(a : Prop) . D((¬a ⟶ a) ⟶ a)
~~~

**范围**　把 27 的否定填在 40 的首个参数，42 正好供给既有的另一个否定。分离以后，只留下关于 a 的条件句。

### 2136

推论　[`n44`](../../PhilosophyLean/FregeRussellBooks.lean#L6987) · [初版式 44](../Replay-lines.md#n44)

若非 a 可得 b，且 b 可得 a，就有 a。

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ (b ⟶ a) ⟶ a)
~~~

**范围**　第 21 式把从非 a 到 a 的关系在 b 处分成两步，借此使用 43。

### 2137

推论　[`n45`](../../PhilosophyLean/FregeRussellBooks.lean#L6988) · [初版式 45](../Replay-lines.md#n45)

若由 a 和非 b 可得 c，那么给出 a 与「c 则 b」即可得 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ a ⟶ (c ⟶ b) ⟶ b)
~~~

**范围**　这里写一般式。印本的第一位置填整句「非 c 则 a」，另两处依次用印本 a、c。这样原 33 便能接到开头。

### 2138

推论　[`n46`](../../PhilosophyLean/FregeRussellBooks.lean#L6989) · [初版式 46](../Replay-lines.md#n46)

若由非 a 和由 a 都能各自得 b，则有 b。

~~~text
∀(a, b : Prop) . D((¬a ⟶ b) ⟶ (a ⟶ b) ⟶ b)
~~~

**范围**　第 33 式接 45 后，留下两个后件同为 b 的条件句。第 48 页将它用于穷尽各种可能的推断。

## 析取及各支共同的后果

[《概念文字》§19，第 48–50 页，式 47–51](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=59>)

> Fälle vorkommen

若非 a 则 b，而无论 a 或 b 都足以得 c，就能断定 c。弗雷格接着说，情形多时也可以先取一项，合其余为第二项，再将第二项如此分开。此后的第 48 和 51 式，分别说明析取或其中一路还要另带条件时怎样推断。

### 2139

推论　[`n47`](../../PhilosophyLean/FregeRussellBooks.lean#L6990) · [初版式 47](../Replay-lines.md#n47)

若非 a 可得 b，b 可得 c，a 也可得 c，就有 c。

~~~text
∀(a, b, c : Prop) . D((¬a ⟶ b) ⟶ (b ⟶ c) ⟶ (a ⟶ c) ⟶ c)
~~~

**范围**　由 21 分解 46 中从非 a 到 c 的一路。第 48 页随即说明怎样把这种推法用于更多情形。

### 2140

推论　[`n48`](../../PhilosophyLean/FregeRussellBooks.lean#L6991) · [初版式 48](../Replay-lines.md#n48)

若由 a、非 b 可得 c，又有由 c 得 d 和由 b 得 d，便有由 a 得 d。

~~~text
∀(a, b, c, d : Prop) . D((a ⟶ ¬b ⟶ c) ⟶ (c ⟶ d) ⟶ (b ⟶ d) ⟶ a ⟶ d)
~~~

**范围**　第 49 页指明第 101 式的用例。须先给系列所属，才有同一或跟随。

### 2141

推论　[`n49`](../../PhilosophyLean/FregeRussellBooks.lean#L6992) · [初版式 49](../Replay-lines.md#n49)

若非 a 可得 b，a 可得 c，b 也可得 c，就有 c。

~~~text
∀(a, b, c : Prop) . D((¬a ⟶ b) ⟶ (a ⟶ c) ⟶ (b ⟶ c) ⟶ c)
~~~

**范围**　第 47 式的两条得 c 的规则互换位置。这使得第 17 式下一步能把析取整体向后移。

### 2142

推论　[`n50`](../../PhilosophyLean/FregeRussellBooks.lean#L6993) · [初版式 50](../Replay-lines.md#n50)

若 a 可得 b，c 可得 b，且非 a 可得 c，就有 b。

~~~text
∀(a, b, c : Prop) . D((a ⟶ b) ⟶ (c ⟶ b) ⟶ (¬a ⟶ c) ⟶ b)
~~~

**范围**　先摆两条足以推出 b 的根据，再给出析取。第 51 式还要在一路留一个额外条件。

## 内容同一与函数的自变量位置

[《概念文字》§§20–21，第 50–51 页，式 52–57](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61>)

> überall statt c d setzen

第 50 页说，若 c 与 d 的内容相同，到处可以用 d 代 c。紧接着又说，c 还可能出现在 f(c) 的自变量位置之外，因而也还会留在 f(d) 里。第 55 式将此用到 c 与 c 自身的同一，只在选作自变量的那一处换上 d。

### 2143

概念与条件　[`n52`](../../PhilosophyLean/FregeRussellBooks.lean#L7000) · [初版式 52](../Replay-lines.md#n52)

若 x＝y，便可由 P(x) 推出 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(x = y ⟶ P(x) ⟶ P(y))
~~~

**范围**　式 52 是起点。由 P 的自变量指出这一次代换所及的位置。D 采用 Lean 的相等来解释原来的内容同一。

### 2144

推论　[`n53`](../../PhilosophyLean/FregeRussellBooks.lean#L7001) · [初版式 53](../Replay-lines.md#n53)

先有 P(x)，再给 x＝y，就有 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(P(x) ⟶ x = y ⟶ P(y))
~~~

**范围**　由 8 改变条件次序。调到最前的 P(x) 下一步要用自同一来填。

### 2145

概念与条件　[`n54`](../../PhilosophyLean/FregeRussellBooks.lean#L7002) · [初版式 54](../Replay-lines.md#n54)

x 与自身同一。

~~~text
∀(A : 𝒰) (x : A) . D(x = x)
~~~

**范围**　印本列为起点。在 D 中，这个式样也能取命题为参数。保留构式的重演则单列不同内容间的同一符号。

### 2146

推论　[`n55`](../../PhilosophyLean/FregeRussellBooks.lean#L7003) · [初版式 55](../Replay-lines.md#n55)

由 x＝y 得 y＝x。

~~~text
∀(A : 𝒰) (x, y : A) . D(x = y ⟶ y = x)
~~~

**范围**　取「与 x 同一」作 P。将 P(x) 中左端的 x 换成 y，右端的 x 留在 P 内。

### 2147

推论　[`n56`](../../PhilosophyLean/FregeRussellBooks.lean#L7004) · [初版式 56](../Replay-lines.md#n56)

若由 y＝x 能把 P(y) 换作 P(x)，那么以 x＝y 作根据也可由 P(y) 得 P(x)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D((y = x ⟶ P(y) ⟶ P(x)) ⟶ x = y ⟶ P(y) ⟶ P(x))
~~~

**范围**　先用 55 颠倒两端。最外面还留有第 52 式即将补入的那一项。

### 2148

推论　[`n57`](../../PhilosophyLean/FregeRussellBooks.lean#L7006) · [初版式 57](../Replay-lines.md#n57)

由 x＝y 和 P(y) 可得 P(x)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) . D(x = y ⟶ P(y) ⟶ P(x))
~~~

**范围**　将 52 换字后代入 56。第 68 式借此由已给的 b 回到与它内容同一的全称式。

## 从普遍断定取实例

[《概念文字》§22，第 51–52 页，式 58–63，参看 §12 第 23–24 页注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=62>)

> dieser Strauss ein Vogel ist

由「凡鸟能飞」取得某只鸟能飞，便可以用这只鸵鸟是鸟却不会飞，否定原来的全称句。第 59 式把否定放在整个全称式外面。弗雷格读成「有些鸟不能飞」，又回指第 12 节的注，说明一只也算在内。

### 2149

概念与条件　[`n58`](../../PhilosophyLean/FregeRussellBooks.lean#L7007) · [初版式 58](../Replay-lines.md#n58)

由所有 t 都有 P，推出指定 x 有 P。

~~~text
∀(A : 𝒰) (P : A → Prop) (x : A) . D((∀(t : A) . P(t)) ⟶ P(x))
~~~

**范围**　式 58 列为起点。第 51 页特别提醒，取出的函数还在该德文字母管辖的范围以外出现，故这字母只能出现在它的自变量位置上。

### 2150

推论　[`n59`](../../PhilosophyLean/FregeRussellBooks.lean#L7008) · [初版式 59](../Replay-lines.md#n59)

若 x 有 Q 却没有 P，就能否定「凡有 Q 都有 P」。

~~~text
∀(A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ ¬P(x) ⟶ ¬(∀(t : A) . Q(t) ⟶ P(t)))
~~~

**范围**　例中的 b 指一只特定的鸵鸟，g 表是鸟，f 表能飞。第 51 页说，在这里既然不突出主词，传统的 Felapton 与 Fesapo 便无须分开写。

### 2151

推论　[`n60`](../../PhilosophyLean/FregeRussellBooks.lean#L7010) · [初版式 60](../Replay-lines.md#n60)

若任一 t 有 T 再有 Q 就有 P，则依次给 Q(x)、T(x) 可得 P(x)。

~~~text
∀(A : 𝒰) (x : A) (P, Q, T : A → Prop) . D((∀(t : A) . T(t) ⟶ Q(t) ⟶ P(t)) ⟶ Q(x) ⟶ T(x) ⟶ P(x))
~~~

**范围**　先在式 58 代入整个带两条件的函数，再以 12 改排其中两项。

### 2152

推论　[`n61`](../../PhilosophyLean/FregeRussellBooks.lean#L7012) · [初版式 61](../Replay-lines.md#n61)

若由 P(x) 足以得 a，则从凡物都满足 P 也能得 a。

~~~text
∀(a : Prop) (A : 𝒰) (x : A) (P : A → Prop) . D((P(x) ⟶ a) ⟶ (∀(t : A) . P(t)) ⟶ a)
~~~

**范围**　印本拉丁字母 a 在凹口以外，表示整项判断。凹口下的德文字母在全称式中占对象位置。

### 2153

推论　[`n62`](../../PhilosophyLean/FregeRussellBooks.lean#L7013) · [初版式 62](../Replay-lines.md#n62)

由 Q(x) 以及凡 Q 都是 P 可得 P(x)。

~~~text
∀(A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ P(x))
~~~

**范围**　先取全称判断中关于 x 的实例，再用 8 调序。第 52 页联系到 Barbara 中小前提具有特定内容的情形。

### 2154

推论　[`n63`](../../PhilosophyLean/FregeRussellBooks.lean#L7015) · [初版式 63](../Replay-lines.md#n63)

给 Q(x) 后再添任一 a，仍能由凡 Q 是 P 得 P(x)。

~~~text
∀(a : Prop) (A : 𝒰) (x : A) (P, Q : A → Prop) . D(Q(x) ⟶ a ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ P(x))
~~~

**范围**　第 89 式起要用到这个位置。依次给直接关系、遗传条件和第一层，即可按定义收成跟随。

## 同形的德文字母各有管辖范围

[《概念文字》§22，第 53–54 页，式 64–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=64>)

> in zwei Gebieten vor

第 64 式给 x 和 y 各留一个位置。下一式先让 y 取 x，再将原先针对 x 的条件句换成全称前提。这样两个凹口下就各有一个德文字母，弗雷格说可以只把其中一个改写。只有结论中的 x 尚待概括。第 68 式已在前列。

### 2155

推论　[`n64`](../../PhilosophyLean/FregeRussellBooks.lean#L7016) · [初版式 64](../Replay-lines.md#n64)

若 T(y) 可得 Q(x)，凡 Q 又都是 P，则由 T(y) 得 P(x)。

~~~text
∀(A : 𝒰) (x, y : A) (P, Q, T : A → Prop) . D((T(y) ⟶ Q(x)) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ T(y) ⟶ P(x))
~~~

**范围**　前件允许靠另一对象的情况建立对 x 的判断。这里只给两个字母，并未要求它们所指相异。

### 2156

推论　[`n65`](../../PhilosophyLean/FregeRussellBooks.lean#L7017) · [初版式 65](../Replay-lines.md#n65)

若凡 T 都是 Q，凡 Q 都是 P，则给 T(x) 可得 P(x)。

~~~text
∀(A : 𝒰) (x : A) (P, Q, T : A → Prop) . D((∀(t : A) . T(t) ⟶ Q(t)) ⟶ (∀(t : A) . Q(t) ⟶ P(t)) ⟶ T(x) ⟶ P(x))
~~~

**范围**　在 64 以 x 代 y，依 61 换上第一条全称式。第 53 页用它说明小前提有普遍内容的情形。

### 2157

推论　[`n66`](../../PhilosophyLean/FregeRussellBooks.lean#L7019) · [初版式 66](../Replay-lines.md#n66)

若凡 Q 都是 P，凡 T 都是 Q，则凡 T 都是 P。

~~~text
∀(A : 𝒰) (P, Q, T : A → Prop) . D((∀(t : A) . Q(t) ⟶ P(t)) ⟶ (∀(t : A) . T(t) ⟶ Q(t)) ⟶ (∀(t : A) . T(t) ⟶ P(t)))
~~~

**范围**　印本此处交换两项。D 另依 §11 给后件显式加上全称量词。两条前提都不再依赖 x。按 §11 在两条件之后概括结论，再用 8 重排前提。

### 2158

推论　[`n67`](../../PhilosophyLean/FregeRussellBooks.lean#L7021) · [初版式 67](../Replay-lines.md#n67)

若给 a、b 可得一切 t 都有 P，那么给 a、b 可得 P(x)。

~~~text
∀(a, b : Prop) (A : 𝒰) (x : A) (P : A → Prop) . D((a ⟶ b ⟶ (∀(t : A) . P(t))) ⟶ a ⟶ b ⟶ P(x))
~~~

**范围**　D 写一般式。印本第一项写成「全称 f 与 b 内容同一」，再给 b，末项取 f(c)。这样 57 才能接入而得 68。

## 遗传记号的规定和使用

[《概念文字》§§23–25，第 55–60 页，式 69–75](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=66>)

> Einiges aus einer allgemeinen Reihenlehre

式 69 前有双判断竖线。第 56 页解释，初次写下它是规定右边应有左边的内容。意义既定，再使用时便可作分析判断。下文 Rxy 说从 x 直接到 y，Y(x,P) 说 x 的每一直接结果都有 P，H(P) 说 P 沿 R 遗传。第 75 式由展开式回到遗传记号。

### 2159

概念与条件　[`n69`](../../PhilosophyLean/FregeRussellBooks.lean#L7032) · [初版式 69](../Replay-lines.md#n69)

「每个 t 若有 P 则 Y(t,P)」与 H(P) 内容同一。

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . D((∀(t : A) . P(t) ⟶ Y(R, t, P)) = H(R, P))
~~~

**范围**　印本的规定在 D 中由缩写展开后两边自同一得到。重演另把定义写成一种构式，保留两边记号不同这一点。

### 2160

推论　[`n70`](../../PhilosophyLean/FregeRussellBooks.lean#L7033) · [初版式 70](../Replay-lines.md#n70)

若 H(P)，由 P(x) 即得 Y(x,P)。

~~~text
∀(A : 𝒰) (x : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ Y(R, x, P))
~~~

**范围**　用 68 展开定义并取外层的 x。直接结果的位置还留着全称量词。

### 2161

推论　[`n71`](../../PhilosophyLean/FregeRussellBooks.lean#L7035) · [初版式 71](../Replay-lines.md#n71)

若能从 Y(x,P)、Rxy 得 P(y)，那么有 H(P)、P(x)、Rxy 就能得到 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((Y(R, x, P) ⟶ R(x, y) ⟶ P(y)) ⟶ H(R, P) ⟶ P(x) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　把要用的一次实例化作为整条条件摆在外层。70 给出它要用的 Y。

### 2162

推论　[`n72`](../../PhilosophyLean/FregeRussellBooks.lean#L7037) · [初版式 72](../Replay-lines.md#n72)

从 H(P)、P(x) 和 Rxy 得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　以 58 在 Y 中取 y，消去上式开头的条件。第 67 页的文字推理会再用到这一步。

### 2163

推论　[`n73`](../../PhilosophyLean/FregeRussellBooks.lean#L7039) · [初版式 73](../Replay-lines.md#n73)

若 H(P) 足以推出 P(x)，则给 H(P) 及 Rxy 即得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((H(R, P) ⟶ P(x)) ⟶ H(R, P) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　第 2 式让 H(P) 在两处起作用。到 86、87，x 与 y 换成 y 与 z。

### 2164

推论　[`n74`](../../PhilosophyLean/FregeRussellBooks.lean#L7040) · [初版式 74](../Replay-lines.md#n74)

给 P(x)、H(P)、Rxy 可得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(P(x) ⟶ H(R, P) ⟶ R(x, y) ⟶ P(y))
~~~

**范围**　由 8 改排 72，先给 P(x)。y 只在最里层条件句中出现，后来正是在这里概括它。

### 2165

校读　[`n75`](../../PhilosophyLean/FregeRussellBooks.lean#L7041) · [初版式 75](../Replay-lines.md#n75)

若每个 t 有 P 时其所有直接结果都有 P，则 H(P)。

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . D((∀(t : A) . P(t) ⟶ Y(R, t, P)) ⟶ H(R, P))
~~~

**范围**　第 60 页式 75 下枝的两个凹口从左到右印成德文 a、d，底下的 F(d) 遂落到 d 的辖域外。依同页重印的 69、左栏代入表及第 71 页用法，读作 d、a。

**相关校读证明**　[Frege.scopeOf75](../companion/Frege.md#s25) · [Frege.closeBoth](../companion/Frege.md#s26)

## 从跟随的定义到起点有性质的归纳

[《概念文字》§§26–27，第 60–64 页，式 76–82](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=71>)

> Erklärung der rechts stehenden Zeichenverbindung

Sxy 读作 y 跟随 x。第 61 页说两个自变量位置须用不同的希腊字母作标，即使两项恰好相同，也能区分要用的是哪处。第 76 式对性质作全称规定，第 77 式取出任一性质。第 81 式再把从第一层传递改写成从起点传递。

### 2166

概念与条件　[`n76`](../../PhilosophyLean/FregeRussellBooks.lean#L7043) · [初版式 76](../Replay-lines.md#n76)

「对每个 P，若 H(P) 且 Y(x,P) 则 P(y)」与 Sxy 内容同一。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y)) = S(R, x, y))
~~~

**范围**　这里遍及所有性质。第一层要求的是 x 的每个直接结果都有 P。依第 62 页注，这个定义可用于有分枝、有合流或成环的系列。

### 2167

推论　[`n77`](../../PhilosophyLean/FregeRussellBooks.lean#L7044) · [初版式 77](../Replay-lines.md#n77)

从 Sxy、H(P)、Y(x,P) 得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ H(R, P) ⟶ Y(R, x, P) ⟶ P(y))
~~~

**范围**　以 68 从 76 取实例。第 62 页回指 §10，指出 F(y)、F(𝔞)、F(α) 在这里都可读成以 F 为自变量的函数。

### 2168

推论　[`n78`](../../PhilosophyLean/FregeRussellBooks.lean#L7046) · [初版式 78](../Replay-lines.md#n78)

从 H(P)、Y(x,P)、Sxy 得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ Y(R, x, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　以 17 将 Sxy 调到最后。第 110 式先要接入一条遗传性的判断。

### 2169

校读　[`n79`](../../PhilosophyLean/FregeRussellBooks.lean#L7047) · [初版式 79](../Replay-lines.md#n79)

若由 H(P) 可得 Y(x,P)，那么给 H(P) 和 Sxy 即得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((H(R, P) ⟶ Y(R, x, P)) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　第 63 页给式 2 的代入表 c 栏，遗传记号上行印 F(y)。按 78 和右边的 79 读 F(α)，才与下行的第二个自变量位置相应。

### 2170

推论　[`n80`](../../PhilosophyLean/FregeRussellBooks.lean#L7048) · [初版式 80](../Replay-lines.md#n80)

若 P(x) 和 H(P) 足以取得 Y(x,P)，则由 P(x)、H(P)、Sxy 得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((P(x) ⟶ H(R, P) ⟶ Y(R, x, P)) ⟶ P(x) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　将 79 接到 P(x) 条件之后，保留要用 74 概括得到的全称判断。

### 2171

校读　[`n81`](../../PhilosophyLean/FregeRussellBooks.lean#L7050) · [初版式 81](../Replay-lines.md#n81)

从 P(x)、H(P)、Sxy 得 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(P(x) ⟶ H(R, P) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　式 74 中关于 y 的一段换成全称式，就能补上 80 的前件。第 64 页首行解释用的小式印作从 f(x,y) 得 F(x)，据第 60 页的 74 和第 63 页的 80、81，应读 F(y)。

**相关校读证明**　[Frege.generalizing74](../companion/Frege.md#s27)

### 2172

推论　[`n82`](../../PhilosophyLean/FregeRussellBooks.lean#L7052) · [初版式 82](../Replay-lines.md#n82)

若 a 足以推出 P(x)，那么有 H(P)、a 和 Sxy 就有 P(y)。

~~~text
∀(a : Prop) (A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D((a ⟶ P(x)) ⟶ H(R, P) ⟶ a ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　第 83 式将 P 取成复合条件「若非 h 则 g」，把 a 取作 h(x)。由式 36 得到这个代入所需的前件。

## 在跟随的定义内多走一步

[《概念文字》§27，第 65–67 页，式 84–88](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=78>)

> z hat die Eigenschaft F

第 67 页用文字补叙第 87 式。由 y 跟随 x、第一层有性质且性质遗传，先据 85 得出 y 有性质，再给 y 直接通到 z，依 72 得出 z 有性质。图式第 86、87 步则把同一遗传条件在两处的用法交给式 73。

### 2173

推论　[`n84`](../../PhilosophyLean/FregeRussellBooks.lean#L7055) · [初版式 84](../Replay-lines.md#n84)

若 H(P)、P(x)、Sxy，则 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(H(R, P) ⟶ P(x) ⟶ S(R, x, y) ⟶ P(y))
~~~

**范围**　以 8 调换 81 的头两个条件，97 的遗传判断便能填入开头。

### 2174

推论　[`n85`](../../PhilosophyLean/FregeRussellBooks.lean#L7059) · [初版式 85](../Replay-lines.md#n85)

若 Sxy、Y(x,P)、H(P)，则 P(y)。

~~~text
∀(A : 𝒰) (x, y : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ P(y))
~~~

**范围**　由 12 交换 77 的后两项。末段「H(P) 则 P(y)」可以整个拿去使用。

### 2175

推论　[`n86`](../../PhilosophyLean/FregeRussellBooks.lean#L7060) · [初版式 86](../Replay-lines.md#n86)

若由「H(P) 则 P(y)」、H(P) 及 Ryz 可得 P(z)，则由 Sxy、Y(x,P)、H(P) 及 Ryz 也可得 P(z)。

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(((H(R, P) ⟶ P(y)) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z)) ⟶ S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z))
~~~

**范围**　第 19 式把 85 的末段当作一整句。留在最外面的前件须由式 73 补入。

### 2176

推论　[`n87`](../../PhilosophyLean/FregeRussellBooks.lean#L7062) · [初版式 87](../Replay-lines.md#n87)

由 Sxy、Y(x,P)、H(P)、Ryz 可得 P(z)。

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ R(y, z) ⟶ P(z))
~~~

**范围**　将 73 的两个对象位置换成 y、z 后作分离。从第一层传到 y，再走一步，所得仍是原先的性质。

### 2177

推论　[`n88`](../../PhilosophyLean/FregeRussellBooks.lean#L7063) · [初版式 88](../Replay-lines.md#n88)

由 Ryz、Sxy、Y(x,P)、H(P) 可得 P(z)。

~~~text
∀(A : 𝒰) (x, y, z : A) (P : A → Prop) (R : A → A → Prop) . D(R(y, z) ⟶ S(R, x, y) ⟶ Y(R, x, P) ⟶ H(R, P) ⟶ P(z))
~~~

**范围**　以 15 把 Ryz 提到最前。前两项都不含 P，至此可在它们之后概括 P。第 67 页释语倒数第二行印 F-Reihe，依同页前段和式中 f、F 的分工读作 f-Reihe。

## 直接一步总给出跟随

[《概念文字》§28，第 68–69 页，式 89–92](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=79>)

> In Bezug auf die Höhlung

第 89 式把关于一切性质的判断收回 S。第 91 式的根据在第一层，遗传性只在条件中占一位置。第 69 页的文字说明反复说所有直接结果有该性质。对照第 68 页式 63 的代入，还可以明确指出这一步正是从所有直接结果中取 y。

### 2178

推论　[`n89`](../../PhilosophyLean/FregeRussellBooks.lean#L7064) · [初版式 89](../Replay-lines.md#n89)

若对每一 P，由 H(P)、Y(x,P) 可得 P(y)，就有 Sxy。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y)) ⟶ S(R, x, y))
~~~

**范围**　用 52 代换判断内容。这一次将 76 左边的全称式换成右边的缩写。

### 2179

推论　[`n90`](../../PhilosophyLean/FregeRussellBooks.lean#L7066) · [初版式 90](../Replay-lines.md#n90)

若 a 足以使每一性质 P 在 H(P)、Y(x,P) 两条件下都有 P(y)，则 a 足以得到 Sxy。

~~~text
∀(a : Prop) (A : 𝒰) (x, y : A) (R : A → A → Prop) . D((a ⟶ (∀(P : A → Prop) . H(R, P) ⟶ Y(R, x, P) ⟶ P(y))) ⟶ a ⟶ S(R, x, y))
~~~

**范围**　由 5 接续 89。下一式给 a 一个直接关系，93 又给它一整条全称句。

### 2180

推论　[`n91`](../../PhilosophyLean/FregeRussellBooks.lean#L7067) · [初版式 91](../Replay-lines.md#n91)

从 Rxy 即可得 Sxy。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(R(x, y) ⟶ S(R, x, y))
~~~

**范围**　用 63 保留遗传条件，但从第一层取 y 就够了。在 Rxy 之后才概括性质 P，原页脚注回指 §11 的凹口规则。

### 2181

推论　[`n92`](../../PhilosophyLean/FregeRussellBooks.lean#L7069) · [初版式 92](../Replay-lines.md#n92)

由 x＝z 及 Rxy 得 Szy。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(x = z ⟶ R(x, y) ⟶ S(R, z, y))
~~~

**范围**　以 53 将跟随里的起点换成 z。原先的直接关系 Rxy 仍在前件中。

## 一步延长与跟随的传递

[《概念文字》§28，第 69–71 页，式 93–98](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=81>)

第 88 式的末段先给第一层，后给遗传性。第 76 式的定义却先列遗传性。要把任意 P 的结论写回 S，须在量词内排好两项的顺序。由此推出的式 96 已在前列。

### 2182

推论　[`n93`](../../PhilosophyLean/FregeRussellBooks.lean#L7071) · [初版式 93](../Replay-lines.md#n93)

若对每个 P 由 Y(x,P)、H(P) 能得 P(y)，则有 Sxy。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D((∀(P : A → Prop) . Y(R, x, P) ⟶ H(R, P) ⟶ P(y)) ⟶ S(R, x, y))
~~~

**范围**　以式 60 的实例交换两个条件。所给的全称判断还作前提，在接上式 90 以前，先对换序后的性质位置作概括。

### 2183

推论　[`n94`](../../PhilosophyLean/FregeRussellBooks.lean#L7073) · [初版式 94](../Replay-lines.md#n94)

若由 Ryz、Sxy 能证每个 P 在 Y(x,P)、H(P) 下都有 P(z)，则由 Ryz、Sxy 便有 Sxz。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D((R(y, z) ⟶ S(R, x, y) ⟶ (∀(P : A → Prop) . Y(R, x, P) ⟶ H(R, P) ⟶ P(z))) ⟶ R(y, z) ⟶ S(R, x, y) ⟶ S(R, x, z))
~~~

**范围**　用 7 接上 93，最外层留下的整句有待由 88 概括取得。

### 2184

推论　[`n95`](../../PhilosophyLean/FregeRussellBooks.lean#L7075) · [初版式 95](../Replay-lines.md#n95)

给 Ryz、Sxy 就有 Sxz。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(R(y, z) ⟶ S(R, x, y) ⟶ S(R, x, z))
~~~

**范围**　将 88 的 P 在两个条件之后概括。第 96 式接着将这两项调序。

### 2185

推论　[`n97`](../../PhilosophyLean/FregeRussellBooks.lean#L7077) · [初版式 97](../Replay-lines.md#n97)

固定 x，性质「跟随 x」沿 R 遗传。

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(H(R, S(R, x)))
~~~

**范围**　由 96 先概括直接结果 z，再概括 y，交给 75。此处印本凹口的次序是德文 d、a，正可对读第 60 页。

### 2186

推论　[`n98`](../../PhilosophyLean/FregeRussellBooks.lean#L7078) · [初版式 98](../Replay-lines.md#n98)

若 y 跟随 x，z 跟随 y，便有 z 跟随 x。

~~~text
∀(A : 𝒰) (x, y, z : A) (R : A → A → Prop) . D(S(R, x, y) ⟶ S(R, y, z) ⟶ S(R, x, z))
~~~

**范围**　第 84 式的 P 取成「跟随 x」，用 97 补上遗传。这里可以容纳第 62 页脚注所说的分枝和合流。

## 从含起点的系列走出一步

[《概念文字》§29，第 71–73 页，式 99–104](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82>)

> mit x anfangenden f-Reihe

W(x,z) 可从两头读。z 属于始于 x 的系列，x 也属于以 z 为末项的系列。要接一步从 z 到 v，须用上 z 就是 x 或已经跟随 x 的两种根据。第 100 和 104 式同一两端的次序恰好相反。

### 2187

概念与条件　[`n99`](../../PhilosophyLean/FregeRussellBooks.lean#L7084) · [初版式 99](../Replay-lines.md#n99)

「若 z 没有跟随 x，则 z＝x」与 Wxz 内容同一。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((¬S(R, x, z) ⟶ z = x) = W(R, x, z))
~~~

**范围**　印本的第二项 z 写在同一式左边。第 72 页接着给出从首项和末项两头读的两句德文。

### 2188

推论　[`n100`](../../PhilosophyLean/FregeRussellBooks.lean#L7085) · [初版式 100](../Replay-lines.md#n100)

由 Wxz 和非 Sxz 得 z＝x。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ ¬S(R, x, z) ⟶ z = x)
~~~

**范围**　以 57 从缩写回到展开的条件句，再取它的后件。

### 2189

推论　[`n101`](../../PhilosophyLean/FregeRussellBooks.lean#L7086) · [初版式 101](../Replay-lines.md#n101)

若在 z＝x 和 Sxz 两种前提下，给 Rzv 均可得 Sxv，则由 Wxz、Rzv 就有 Sxv。

~~~text
∀(A : 𝒰) (x, z, v : A) (R : A → A → Prop) . D((z = x ⟶ R(z, v) ⟶ S(R, x, v)) ⟶ (S(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v)) ⟶ W(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v))
~~~

**范围**　由 100 得出两种情形。第 48 式负责合并两路，先给同一的一支，再给跟随的一支。

### 2190

推论　[`n102`](../../PhilosophyLean/FregeRussellBooks.lean#L7088) · [初版式 102](../Replay-lines.md#n102)

从 Wxz、Rzv 得 Sxv。

~~~text
∀(A : 𝒰) (x, z, v : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ R(z, v) ⟶ S(R, x, v))
~~~

**范围**　印本以「(96，92)」合记两次分离。按 101 最外层次序和第 72 页的文字说明，先接 92 处理同一，再接 96 处理跟随。

### 2191

推论　[`n103`](../../PhilosophyLean/FregeRussellBooks.lean#L7089) · [初版式 103](../Replay-lines.md#n103)

若可由 z＝x 得 x＝z，那么给 Wxz 和非 Sxz 就有 x＝z。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((z = x ⟶ x = z) ⟶ W(R, x, z) ⟶ ¬S(R, x, z) ⟶ x = z)
~~~

**范围**　用 19 把 100 的同一结论接到另一个条件句上。倒置所需的规则还列在外面。

### 2192

推论　[`n104`](../../PhilosophyLean/FregeRussellBooks.lean#L7090) · [初版式 104](../Replay-lines.md#n104)

由 Wxz 和非 Sxz 得 x＝z。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, x, z) ⟶ ¬S(R, x, z) ⟶ x = z)
~~~

**范围**　第 55 式给出对称性。到 114 时 x、z 交换角色，便可接上 112。

## 从跟随回到系列所属

[《概念文字》§30，第 73–74 页，式 105–109](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=84>)

> Was in der f-Reihe auf x folgt

跟随的项总属于从起点开始的系列。第 107 式将这一推断接在两个条件后面，取 z 作起点，y、v 为直接关系的两端。第 108 式把新得的 v 也收入系列，因而可以用 109 来表达所属的遗传性。109 已在前列。

### 2193

推论　[`n105`](../../PhilosophyLean/FregeRussellBooks.lean#L7091) · [初版式 105](../Replay-lines.md#n105)

若由非 Sxz 可得 z＝x，就有 Wxz。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((¬S(R, x, z) ⟶ z = x) ⟶ W(R, x, z))
~~~

**范围**　和 100 用同一个定义。这里以 52 从展开式换入缩写。

### 2194

推论　[`n106`](../../PhilosophyLean/FregeRussellBooks.lean#L7092) · [初版式 106](../Replay-lines.md#n106)

有 Sxz 就有 Wxz。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(S(R, x, z) ⟶ W(R, x, z))
~~~

**范围**　把式 105 接到 37。单有跟随就足以给出式 105 的前件。

### 2195

校读　[`n107`](../../PhilosophyLean/FregeRussellBooks.lean#L7093) · [初版式 107](../Replay-lines.md#n107)

若 Wzy、Ryv 能得 Szv，那么同样两项也可得 Wzv。

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D((W(R, z, y) ⟶ R(y, v) ⟶ S(R, z, v)) ⟶ W(R, z, y) ⟶ R(y, v) ⟶ W(R, z, v))
~~~

**范围**　第 74 页开头重写的 106，上枝终项是 v，下枝却印 y。依左栏的代换和式 107 所用的末项，两处都读 v。

**相关校读证明**　[Frege.endpointOf107](../companion/Frege.md#s28)

### 2196

推论　[`n108`](../../PhilosophyLean/FregeRussellBooks.lean#L7095) · [初版式 108](../Replay-lines.md#n108)

由 Wzy 和 Ryv 得 Wzv。

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D(W(R, z, y) ⟶ R(y, v) ⟶ W(R, z, v))
~~~

**范围**　用 102 取得 v 跟随 z。第 74 页的文字说明接着用 106 收回所属，图式通过 107 把两条推断接在一起。

## 用系列所属比较两项

[《概念文字》§30，第 75–77 页，式 110–114](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=86>)

> Ableitung von (111) in Worten

C(m,t) 缩写「若 m 不跟随 t，则 Wmt」。式 111 从已有的所属沿一步得到比较。式 114 将同一反向使用，从 Wtm 得到 C(m,t)。这两路在 126、129 中先后用到。

### 2197

推论　[`n110`](../../PhilosophyLean/FregeRussellBooks.lean#L7097) · [初版式 110](../Replay-lines.md#n110)

若 y 的每个直接结果都在始于 x 的系列内，而 m 跟随 y，则 m 也在始于 x 的系列内。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(Y(R, y, W(R, x)) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

**范围**　将 109 代入 78。这里谈两个起点，x 用来规定性质，y 用来规定起步。第 124 式正要让 x 是 y 的直接结果。

### 2198

推论　[`n111`](../../PhilosophyLean/FregeRussellBooks.lean#L7098) · [初版式 111](../Replay-lines.md#n111)

若 Wzy、Ryv，再给非 Svz，便有 Wzv。

~~~text
∀(A : 𝒰) (y, z, v : A) (R : A → A → Prop) . D(W(R, z, y) ⟶ R(y, v) ⟶ ¬S(R, v, z) ⟶ W(R, z, v))
~~~

**范围**　在 108 末尾借 25 添入一个条件。合起来正是 v 属于始于 z 的系列或在 z 之前。

### 2199

推论　[`n112`](../../PhilosophyLean/FregeRussellBooks.lean#L7099) · [初版式 112](../Replay-lines.md#n112)

由 z＝x 得 Wxz。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(z = x ⟶ W(R, x, z))
~~~

**范围**　将 105 接到 11，从单给的同一得到所属。起点由此收入它领头的系列。

### 2200

推论　[`n113`](../../PhilosophyLean/FregeRussellBooks.lean#L7100) · [初版式 113](../Replay-lines.md#n113)

若从 Wzx、非 Szx 能得 z＝x，则从 Wzx、非 Szx 也能得 Wxz。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D((W(R, z, x) ⟶ ¬S(R, z, x) ⟶ z = x) ⟶ W(R, z, x) ⟶ ¬S(R, z, x) ⟶ W(R, x, z))
~~~

**范围**　用 7 将 112 接在同一之后，外面仍是一整条导出同一的前提。

### 2201

推论　[`n114`](../../PhilosophyLean/FregeRussellBooks.lean#L7102) · [初版式 114](../Replay-lines.md#n114)

若 x 属于始于 z 的系列，则 z 可以同 x 比较。

~~~text
∀(A : 𝒰) (x, z : A) (R : A → A → Prop) . D(W(R, z, x) ⟶ C(R, x, z))
~~~

**范围**　104 补上 113 所需的前件。若 x 不跟随 z，就有 z 在始于 x 的系列中。第 77 页将最后的条件句读成析取。

## 单值定义中三个位置的次序

[《概念文字》§31，第 77–78 页，式 115–120](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=88>)

> das Verfahren f ist eindeutig

U(R) 说同一出发点的直接结果至多一个。印本先量化一个可能的结果 e，再量化输入 d，最后量化同一输入的另一个结果。式 116、118、120 依序取出这三项。

### 2202

概念与条件　[`n115`](../../PhilosophyLean/FregeRussellBooks.lean#L7108) · [初版式 115](../Replay-lines.md#n115)

「任取 e、d，若 Rde，则任一满足 Rdt 的 t 都同于 e」与 U(R) 内容同一。

~~~text
∀(A : 𝒰) (R : A → A → Prop) . D((∀(e, d : A) . R(d, e) ⟶ (∀(t : A) . R(d, t) ⟶ t = e)) = U(R))
~~~

**范围**　以一个结果作为条件，要求别的结果都与它相同。因此某个 d 无结果时，也符合这个要求。

**相关校读证明**　[Frege.noFirstStep](../companion/Frege.md#s30)

### 2203

推论　[`n116`](../../PhilosophyLean/FregeRussellBooks.lean#L7109) · [初版式 116](../Replay-lines.md#n116)

若 U(R)，则任意 d 只要直接通到 x，它的一切直接结果都同于 x。

~~~text
∀(A : 𝒰) (x : A) (R : A → A → Prop) . D(U(R) ⟶ (∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)))
~~~

**范围**　先固定输出 x，输入仍遍取。用 68 从定义取出这一层。

### 2204

推论　[`n117`](../../PhilosophyLean/FregeRussellBooks.lean#L7111) · [初版式 117](../Replay-lines.md#n117)

若可从「任给 d，直接通到 x 的 d 的所有结果都等于 x」取出关于 y 的实例，那么据 U(R) 和 Ryx，便得 y 的所有结果都等于 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(((∀(d : A) . R(d, x) ⟶ (∀(t : A) . R(d, t) ⟶ t = x)) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x)) ⟶ U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

**范围**　从全称到 y 这一整步留作最外条件。第二个结果仍在量词之下。

### 2205

推论　[`n118`](../../PhilosophyLean/FregeRussellBooks.lean#L7114) · [初版式 118](../Replay-lines.md#n118)

若 U(R) 且 Ryx，则任一满足 Ryt 的 t 都等于 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ (∀(t : A) . R(y, t) ⟶ t = x))
~~~

**范围**　用 58 取得 y 的实例。已有一个结果 x 是此式的第二个前提。

### 2206

推论　[`n119`](../../PhilosophyLean/FregeRussellBooks.lean#L7116) · [初版式 119](../Replay-lines.md#n119)

若由 y 的所有结果都同于 x 能推得「Ryv 则 v＝x」，那么凭 U(R)、Ryx、Ryv 便有 v＝x。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(((∀(t : A) . R(y, t) ⟶ t = x) ⟶ R(y, v) ⟶ v = x) ⟶ U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ v = x)
~~~

**范围**　其余最后一处全称实例也单列。v 对应纸面的拉丁 a，与凹口下的德文字母相别。

### 2207

推论　[`n120`](../../PhilosophyLean/FregeRussellBooks.lean#L7118) · [初版式 120](../Replay-lines.md#n120)

若 U(R)、Ryx、Ryv，则 v＝x。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ v = x)
~~~

**范围**　以 58 取得第二个结果 v。两次直接关系都从 y 出发，后给的结果在同一式左边。

## 从直接结果 x 读出 m 的位置

[《概念文字》§31，第 79–82 页，式 121–126](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=91>)

> der Formeln (122) und (124)

第 80 页把 122 与 124 合起来讲。单值使 y 的所有直接结果都等于已经给出的 x。依 112，它们都在始于 x 的系列里。依 110，跟随 y 的任一 m 也在其中。124 已在前列。

### 2208

推论　[`n121`](../../PhilosophyLean/FregeRussellBooks.lean#L7120) · [初版式 121](../Replay-lines.md#n121)

若由 v＝x 能得 Wxv，则在 U(R)、Ryx、Ryv 下可得 Wxv。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D((v = x ⟶ W(R, x, v)) ⟶ U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ W(R, x, v))
~~~

**范围**　先用 20 将 120 的末项改成所需的系列判断。待用的推断仍在前件中。

### 2209

推论　[`n122`](../../PhilosophyLean/FregeRussellBooks.lean#L7122) · [初版式 122](../Replay-lines.md#n122)

若 U(R)、Ryx、Ryv，则有 Wxv。

~~~text
∀(A : 𝒰) (x, y, v : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ R(y, v) ⟶ W(R, x, v))
~~~

**范围**　用 112 补上 121 的前件。v 在这里是任给的第二结果。

### 2210

推论　[`n123`](../../PhilosophyLean/FregeRussellBooks.lean#L7123) · [初版式 123](../Replay-lines.md#n123)

若能从 y 的所有直接结果都有 Wx 和 m 跟随 y 推出 Wxm，那么由 U(R)、Ryx、Sym 即得 Wxm。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((Y(R, y, W(R, x)) ⟶ S(R, y, m) ⟶ W(R, x, m)) ⟶ U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ W(R, x, m))
~~~

**范围**　在 122 的前两条件之内概括 v。式 110 正是要填进这里的前件。

### 2211

校读　[`n125`](../../PhilosophyLean/FregeRussellBooks.lean#L7126) · [初版式 125](../Replay-lines.md#n125)

若 Wxm 足以给 C(m,x)，则在 U(R)、Ryx、Sym 下有 C(m,x)。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((W(R, x, m) ⟶ C(R, m, x)) ⟶ U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ C(R, m, x))
~~~

**范围**　第 81 页式 125 中段单值记号 f(δ,　) 的第二个位置留白。依左栏 e 项及相邻的 124、126 读 ε。外层前件由 114 补入。

### 2212

推论　[`n126`](../../PhilosophyLean/FregeRussellBooks.lean#L7128) · [初版式 126](../Replay-lines.md#n126)

若 U(R)、Ryx、Sym，则 C(m,x)。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ R(y, x) ⟶ S(R, y, m) ⟶ C(R, m, x))
~~~

**范围**　由 114 补齐第 125 式。第 82 页上部换说「在 m 以前」那一句印 f-Reise，依上下文及同页下句读作 f-Reihe。

## 关于同一项 m 的整个比较性质

[《概念文字》§31，第 82–87 页，式 127–133](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=93>)

> geht in der f-Reihe dem m vorher

在 f 单值的条件下，若 m 跟随 y，任一直接结果 x 都可同 m 比较。若 y 已属于始于 m 的系列，x 也可同 m 比较。两路接合后，式 129 说正是这整个比较性质可以传给直接结果。原书最后把它代进式 83。式 129、133 已在前列。

### 2213

推论　[`n127`](../../PhilosophyLean/FregeRussellBooks.lean#L7129) · [初版式 127](../Replay-lines.md#n127)

若 U(R)、Sym、Ryx，则 C(m,x)。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D(U(R) ⟶ S(R, y, m) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**范围**　由 12 改排 126。现在可把后段「若 Ryx 则 C(m,x)」整个代进 51 的结论位置。

### 2214

推论　[`n128`](../../PhilosophyLean/FregeRussellBooks.lean#L7130) · [初版式 128](../Replay-lines.md#n128)

若 Wmy、Ryx 足以得 C(m,x)，则由 U(R)、C(m,y)、Ryx 便可得 C(m,x)。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((W(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x)) ⟶ U(R) ⟶ C(R, m, y) ⟶ R(y, x) ⟶ C(R, m, x))
~~~

**范围**　先用 127 处理 m 跟随 y 的情形。式 111 正是剩下一路，接上它便得 129。

### 2215

推论　[`n130`](../../PhilosophyLean/FregeRussellBooks.lean#L7133) · [初版式 130](../Replay-lines.md#n130)

若从「每个 y 一有 C(m,y) 便使所有直接结果有这一性质」可收成 C(m,·) 遗传，则单值性足以得此遗传。

~~~text
∀(A : 𝒰) (m : A) (R : A → A → Prop) . D(((∀(y : A) . C(R, m, y) ⟶ Y(R, y, C(R, m))) ⟶ H(R, C(R, m))) ⟶ U(R) ⟶ H(R, C(R, m)))
~~~

**范围**　对 129 的 x、y 先后概括。最外层是 75 在这个复合性质上的用法。

### 2216

推论　[`n131`](../../PhilosophyLean/FregeRussellBooks.lean#L7135) · [初版式 131](../Replay-lines.md#n131)

若 R 单值，则固定 m 后「同 m 可比较」沿 R 遗传。

~~~text
∀(A : 𝒰) (m : A) (R : A → A → Prop) . D(U(R) ⟶ H(R, C(R, m)))
~~~

**范围**　以 75 补入上式。第 85 页的释语把属于始于 m 的系列或在 m 以前作为一种性质来讲。

### 2217

推论　[`n132`](../../PhilosophyLean/FregeRussellBooks.lean#L7136) · [初版式 132](../Replay-lines.md#n132)

若 C(m,·) 遗传加上 Sxm、Sxy 足以推出 C(m,y)，那么单值性加上 Sxm、Sxy 也足以推出 C(m,y)。

~~~text
∀(A : 𝒰) (x, y, m : A) (R : A → A → Prop) . D((H(R, C(R, m)) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y)) ⟶ U(R) ⟶ S(R, x, m) ⟶ S(R, x, y) ⟶ C(R, m, y))
~~~

**范围**　以 131 从单值得到遗传。第 133 式还须在第 83 式的两个性质位置分别填上「m 跟随该项」与「该项属于始于 m 的系列」。

## 《概念文字》的四个缩写与《算术基础》的写法

[《概念文字》第 55、60、71、77 页，式 69、76、99、115。对读《算术基础》§§78–81、91](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=66>)

> Einiges aus einer allgemeinen Reihenlehre

1879 年四个缩写都有明确的展开次序。《算术基础》在说明后继与跟随时，将同一层上的几个要求合说。把第 133 式用于数的紧接关系时，要逐一认清所用的条件。这里把两种写法接起来。

### 2218

辅助引理　[`inheritanceOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L7144)

H(R,P) 恰当 P 沿 R 遗传。

~~~text
∀(A : 𝒰) (P : A → Prop) (R : A → A → Prop) . H(R, P) ↔ Hereditary(R, P)
~~~

**范围**　先取前一项，给它有 P，再看后一项，或者先把前后两项取定再给条件，结果相同。

### 2219

辅助引理　[`strictOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L7146)

S(R,x,y) 恰当 y 在 R 系列中跟随 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . S(R, x, y) ↔ Follows(R, x, y)
~~~

**范围**　两边都遍及每个 P。先给 P 会遗传，或先给 x 的全部直接结果有 P，只把这两项条件的先后换了。

### 2220

辅助引理　[`singleOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L7149)

U(R) 恰当同一输入的任意两个输出相同。

~~~text
∀(A : 𝒰) (R : A → A → Prop) . U(R) ↔ Unique(R)
~~~

**范围**　调换取输出和输入的顺序。这里给的是从出发点往直接结果这一方向的单值。

### 2221

辅助引理　[`includeOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L7151)

W(R,x,y) 恰当 y 是 x 本身或跟随 x。

~~~text
∀(A : 𝒰) (x, y : A) (R : A → A → Prop) . W(R, x, y) ↔ Reach(R, x, y)
~~~

**范围**　早期写法用「若不跟随便同一」，转成析取用到经典逻辑。还要把同一两端换过一次。

## 两段一一配对的合成

[§§72–73，第 84–86 页，回读 §107 第 117 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=108>)

> beiderseits eindeutig zuordnet

让每项同自身配对，可知每个概念都与自己等数。颠倒配对方向，或把两段配对沿中间的那一项接起，就能在比较中换用等数的概念。第 86 页的图所画的正是这样的中介。

### 2222

辅助引理　[`reflMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L7185)

每个概念与自己等数。

~~~text
∀(A : 𝒰) (F : A → Prop) . Equinumerous(F, F)
~~~

**范围**　把各项配给它自身。空概念也适用。

### 2223

辅助引理　[`symmMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L7187)

F 与 G 等数，就有 G 与 F 等数。

~~~text
∀(A : 𝒰) (F, G : A → Prop) . Equinumerous(F, G) ⟶ Equinumerous(G, F)
~~~

**范围**　换两端后要用到原来相反一侧的唯一性。

### 2224

辅助引理　[`chainMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L7189)

F 与 G 等数、G 与 T 等数，就有 F 与 T 等数。

~~~text
∀(A : 𝒰) (F, G, T : A → Prop) . Equinumerous(F, G) ⟶ Equinumerous(G, T) ⟶ Equinumerous(F, T)
~~~

**范围**　以同一个 G 项作中介，先后两次匹配合成第三次。这里只说有匹配。

### 2225

推论　[`sameComparisonsOfNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L7194)

每个 H 与 F 等数恰当它与 G 等数，这等价于 F 与 G 本身等数。

~~~text
∀(A : 𝒰) (F, G : A → Prop) . (∀(H : A → Prop) . Equinumerous(H,F) ↔ Equinumerous(H,G)) ↔ Equinumerous(F,G)
~~~

**范围**　取 H 为 F 得到必要性。反向把 H 与 F 的配对接到 F 与 G 的配对上。要往回推，就先将后一段配对反过来。

## 列的下标与项的配对

[§§83–84，第 96 页，参 §§68、79–81](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=119>)

> der mit 0 anfangenden natürlichen Zahlenreihe

弗雷格以「属于以零起头的自然数列」释「有限的数」。补证从另给的列出发，用演算中的自然数当下标。要把这条列上的概念同下标的性质配对，先查每个对象在列中恰好出现一次。

### 2226

辅助引理　[`posInj`](../../PhilosophyLean/FregeRussellBooks.lean#L7234)

从起点走 m 次和走 n 次若到达同一点，则 m＝n。

~~~text
∀(A : 𝒰) (L : Ray(A)) (m, n : ℕ) . pos(L, m) = pos(L, n) ⟶ m = n
~~~

**范围**　一起后退。只剩一边还走过步时，起点不在步进像内这一条才派上用场。

### 2227

辅助引理　[`posOnto`](../../PhilosophyLean/FregeRussellBooks.lean#L7245)

每个对象都有某个从起点走有限步能到达的序号。

~~~text
∀(A : 𝒰) (L : Ray(A)) (a : A) . ∃(n : ℕ) . pos(L, n) = a
~~~

**范围**　将「有这样的步数」作归纳性质，用到所给的全域归纳。

### 2228

辅助引理　[`atIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L7288)

在第 k 处读到 F，当且仅当使 F 成立的序号同第 k 号样本等数。

~~~text
∀(A : 𝒰) (L : Ray(A)) (k : ℕ) (F : A → Prop) . read(L, pos(L, k), F) ↔ Equinumerous(pull(L, F), model(k))
~~~

**范围**　零号样本是全列，n＋1 号才是 n 项的段。靠前两步把对象间的配对来回搬到序号间。

## 有限初段与全列的等数关系

[§§83–84，第 96–97 页，参 §§68、76](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=119>)

> die unter den Begriff F fallenden Gegenstände den endlichen

弗雷格把「F 的数是 ∞₁」展开成 F 的对象可同有限数一一配对。以下补证给出自然数域里的配对。对一个有限段删去末项会得到短一项的段。对全列删去一项，余下的项仍然可以列尽整个自然数域。

### 2229

辅助引理　[`deleteTop`](../../PhilosophyLean/FregeRussellBooks.lean#L7297)

从小于 n＋1 的段删去 n，留下小于 n 的段。

~~~text
∀(n : ℕ) . without(cut(n + 1), n) = cut(n)
~~~

**范围**　位置由零起，删的是末项。

### 2230

辅助引理　[`noEmpty`](../../PhilosophyLean/FregeRussellBooks.lean#L7303)

若 G 收一个给定的 x，就不能同零项段等数。

~~~text
∀(G : ℕ → Prop) (x : ℕ) . G(x) ⟶ ¬Equinumerous(cut(0), G)
~~~

**范围**　从 G 那边要求给 x 找伙伴即可。只需一项。

### 2231

辅助引理　[`distinctCuts`](../../PhilosophyLean/FregeRussellBooks.lean#L7308)

第 m 个与第 n 个有限段若等数，则 m＝n。

~~~text
∀(m, n : ℕ) . Equinumerous(cut(m), cut(n)) ⟶ m = n
~~~

**范围**　用配对同时消去两边各一项，递归到一边已空的情形。等数本身没有要求照序配。

### 2232

辅助引理　[`wholeMatch`](../../PhilosophyLean/FregeRussellBooks.lean#L7323)

自然数性质 F 若没有上界，就同全体自然数等数。

~~~text
∀(F : ℕ → Prop) . Unbounded(F) ⟶ Equinumerous(F, full)
~~~

**范围**　逐个取下一项列尽 F。只适用于在自然数域中取的子集。

### 2233

辅助引理　[`infiniteNotCut`](../../PhilosophyLean/FregeRussellBooks.lean#L7326)

没有一个有限段与整个自然数域等数。

~~~text
∀(n : ℕ) . ¬Equinumerous(cut(n), full)
~~~

**范围**　即便允许重排也不能给出所需的双向覆盖。和「第 n 段少了 n」这句包含判断有区别。

### 2234

辅助引理　[`boundedCut`](../../PhilosophyLean/FregeRussellBooks.lean#L7343)

若 F 的项全小于 n，则有一个有限段与 F 等数。

~~~text
∀(F : ℕ → Prop) (n : ℕ) . (∀(x : ℕ) . F(x) ⟶ x < n) ⟶ (∃(k : ℕ) . Equinumerous(F, cut(k)))
~~~

**范围**　逐个考察是否保留最后一项，所得段的长度不必等于给定上界。

## 样本的等数类和相邻的有限段

[§76，第 89 页，参 §§68–69、82–84](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=112>)

> unter F fallend aber nicht gleich x

§76 对同一概念先计全数，再排除一个指定的对象。应用到补证的有限样本，取末项为所排除的对象，就在代表这些样本的各个位置间得到数的直接跟随关系。

### 2235

辅助引理　[`member`](../../PhilosophyLean/FregeRussellBooks.lean#L7382)

位置 x 所读出的外延等于 F 的数外延，恰当这处收 F。

~~~text
∀(A : 𝒰) (L : Ray(A)) (F : A → Prop) (x : A) . read(L, x) = numberExtension(F) ↔ read(L, x, F)
~~~

**范围**　只对给定读法成立。任意外延含有 F 尚不足以使它等于 F 的整个等数类。

### 2236

辅助引理　[`sectionSuccessor`](../../PhilosophyLean/FregeRussellBooks.lean#L7451)

若计数按各位置的样本判定，则第 n＋2 处的数直接跟随第 n＋1 处的数。

~~~text
∀(A : 𝒰) (L : Ray(A)) (K : Counting(A, A)) . (∀(F : A → Prop) (x : A) . Counting.count(K, F) = x ↔ Equinumerous(F, sectionAt(L, x))) ⟶ (∀(n : ℕ) . Counting.Next(K, pos(L, n + 1), pos(L, n + 2)))
~~~

**范围**　第 n＋2 处的样本包含下标零至 n 的项。去掉下标 n 的项，所得样本恰由第 n＋1 处代表。

## 分数的实际分母和等比类

[§104，第 114–115 页，参 §§63–68](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> bei der Definition der Brüche

这里的模型限于非负有理数。每个分数写成 (a,b)，实际分母是 b＋1。所需的交叉乘积、通分的分母和积的分母都能先在自然数中算出。

### 2237

辅助引理　[`sameImage`](../../PhilosophyLean/FregeRussellBooks.lean#L7514)

两个分数的等比类相同，恰在两个交叉乘积相等时。

~~~text
∀(p, q : Pair) . image(p) = image(q) ↔ π₁(p) · den(q) = π₁(q) · den(p)
~~~

**范围**　形式里乘用实际分母。例如 (1,1) 与 (2,3) 两个名字都指二分之一。

### 2238

辅助引理　[`denominator`](../../PhilosophyLean/FregeRussellBooks.lean#L7516)

分数相加和相乘所得名字的分母都是原来两个分母的积。

~~~text
∀(p, q : Pair) . den(add(p, q)) = den(p) · den(q) ∧ den(mul(p, q)) = den(p) · den(q)
~~~

**范围**　分母为正才可先减一录入名字，再加一取回。这里不约分。

## 正分数的段表示

[罗素第七章第 72 页。对读弗雷格《算术基础》§104 第 114–115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> all ratios less than the ratio they correspond to

罗素以小于所给正比的全体正比组成一个段。用段比较两个比的值，依靠的是每个比所确定的边界。另取空段表示零，还要查它同每个正比的段有别。

### 2239

辅助引理　[`positiveNonempty`](../../PhilosophyLean/FregeRussellBooks.lean#L7585)

每个正有理点的开下段都不等于空段。

~~~text
∀(r : Point) . rationalCut(r) ≠ emptyCut
~~~

**范围**　它下面总有更小的正点。空段得以另作零用。

### 2240

辅助引理　[`onRationals`](../../PhilosophyLean/FregeRussellBooks.lean#L7590)

两个正有理点的开下段相等，恰当两点相等。

~~~text
∀(x, y : Point) . rationalCut(x) = rationalCut(y) ↔ x = y
~~~

**范围**　较小的点属于较大点的段，却不属于自己的段，已足以分开两者。

## 表中列到的对象

[§§43–44，第 55–56 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=78>)

> mit einem Strich

第 55 页弗雷格引施罗德的计数办法，指出“有多少这样的单位”已经被当作已知。以下只取其中逐项记号这一步。将笔画与清点过的对象配起来时，可以直接问一项有没有记在表中。以下核对两种写法对每一项的判断。

### 2241

辅助引理　[`asMember`](../../PhilosophyLean/FregeRussellBooks.lean#L7810)

由表给出的概念收 a，当且仅当 a 是这张表的成员。

~~~text
∀(A : 𝒰) (l : List(A)) (a : A) . entries(l, a) ↔ a ∈ l
~~~

**范围**　按表逐项展开，核对自定义谓词和 Lean 的表成员关系，供逐项去重时调用。

## 单射的像和数外延的成员

[§107，第 117 页，回读 §56](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=140>)

> wenn nur die eine Seite diese Form hat

等式的一边保留「概念 F 的数」，另一边换成对象的名字。为了说明上组模型怎样给这种句子定下真假条件，这里逐一求出移位后的成员和计数所能取到的值。

### 2242

辅助引理　[`atUsed`](../../PhilosophyLean/FregeRussellBooks.lean#L9947)

若 f 为单射，移到 f(i) 后所读到的外延恰为原先 i 处那一个。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) . (∀(x, y : A) . f(x) = f(y) ⟶ x = y) ⟶ (∀(i : A) . staged(L, f, f(i)) = read(L, i))
~~~

**范围**　单射排除另一处同时送来不同的等数类。

### 2243

辅助引理　[`noEntry`](../../PhilosophyLean/FregeRussellBooks.lean#L9956)

在 a 有某一概念可读，恰当有 i 被送到 a。

~~~text
∀(A : 𝒰) (L : Ray(A)) (f : A → A) (a : A) . (∃(F : A → Prop) . staged(L, f, a, F)) ↔ (∃(i : A) . f(i) = a)
~~~

**范围**　每个样本至少同自身等数，所以每个像点都有成员。这一步不要求单射。

### 2244

辅助引理　[`stepRange`](../../PhilosophyLean/FregeRussellBooks.lean#L9992)

对象 a 是某项的直接后项，当且仅当它异于列首。

~~~text
∀(A : 𝒰) (L : Ray(A)) (a : A) . (∃(x : A) . Ray.step(L, x) = a) ↔ a ≠ Ray.root(L)
~~~

**范围**　对全域作归纳可知从列首能到 a。若二者相异，依 §86 所说的严格跟随性质可取到这条路的末一步。

## 正比的和与次序

[罗素《数学哲学导论》第七章第 72–74 页。对读弗雷格《算术基础》§104 第 114–115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> the lower section has no maximum

本组从罗素的段出发，为弗雷格提到的新数再认补一项演算。先用正整数对写正分数。等比的写法给出同一个有理点。两段各取一个点求和或求积以前，先查这些运算怎样保持点的大小关系。

### 2245

辅助引理　[`larger`](../../PhilosophyLean/FregeRussellBooks.lean#L10054)

任给两个正分数，第一个所表的比严格小于两者的和所表的比。

~~~text
∀(p, q : Pos) . lt(atRatio(p), atRatio(plus(p, q)))
~~~

**范围**　第二项分子严格为正。下文另为零规定表示。

### 2246

辅助引理　[`both`](../../PhilosophyLean/FregeRussellBooks.lean#L10060)

若运算在写法上可交换，固定右项时保持并反映严格大小，那么同时增大两项也严格增大结果。

~~~text
∀(op : Pos → Pos → Pos) . Compatible(op) ⟶ (∀(a, b, x, y : Pos) . lt(atRatio(a), atRatio(x)) ⟶ lt(atRatio(b), atRatio(y)) ⟶ lt(atRatio(op(a, b)), atRatio(op(x, y))))
~~~

**范围**　先后各改一项。所给交换是两份写法相等，强于给出等比。

## 有上界的正有理下段

[罗素第七章第 72 页。对读弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> one must be part of the other

罗素将没有最大项的下段称为 segment。补证把有上界的这类段组成 M，允许空段表零。整个正比序列没有上界，因而不在 M 中。比较段时只须比较每个有理点的归属。

### 2247

辅助引理　[`equal`](../../PhilosophyLean/FregeRussellBooks.lean#L10096)

若任一正分数写法在两段中的归属都相同，两段就相等。

~~~text
∀(X, Y : M) . (∀(a : Pos) . has(X, a) ↔ has(Y, a)) ⟶ X = Y
~~~

**范围**　每个点至少有一种写法，用它回到外延比较。无须选择全域唯一的最简分数。

### 2248

概念与条件　[`less`](../../PhilosophyLean/FregeRussellBooks.lean#L10107)

q 在 X 内，p 的值比 q 小，则 p 也在 X 里。

~~~text
∀(X : M) (p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ has(X, q) ⟶ has(X, p)
~~~

**范围**　按定义，段中一点以下的所有正比都在段中。

### 2249

概念与条件　[`move`](../../PhilosophyLean/FregeRussellBooks.lean#L10108)

p、q 表示同一点而 q 在 X 内，则 p 也在 X 内。

~~~text
∀(X : M) (p, q : Pos) . atRatio(p) = atRatio(q) ⟶ has(X, q) ⟶ has(X, p)
~~~

**范围**　换写法用的是两个正整数比所表示的关系在外延上的相等。Point 是有这种表示的关系所成的子类型。下闭性只管严格比较。

## 空段作零时的和与积

[罗素第七章第 73–74 页。对读弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> chosen in all possible ways

罗素从两段各取一个比作和或积，取遍所有可能的选法。第 74 页说比的序列排除零和无穷。补证在段一级允许空段作零。若一段为空，逐对求和就没有可取的点。为使加零仍得原段，在和段里一并收入两原段。

### 2250

概念与条件　[`sumMem`](../../PhilosophyLean/FregeRussellBooks.lean#L10113)

正有理点 p 属于 X＋Y，当且仅当它属于 X，或属于 Y，或等于从两段各取一点所得的和。

~~~text
∀(X, Y : M) (p : Pos) . has(X + Y, p) ↔ has(X, p) ∨ has(Y, p) ∨ (∃(a, b : Pos) . has(X, a) ∧ has(Y, b) ∧ atRatio(p) = atRatio(plus(a, b)))
~~~

**范围**　前两种来处是补证所加。两段均非空时，另可由逐对取和及下闭性重新得到这些点。

**相关校读证明**　[Frege.TwoSums.whenEqual](../companion/Frege.md#s48)

### 2251

概念与条件　[`prodMem`](../../PhilosophyLean/FregeRussellBooks.lean#L10115)

p 在 X 乘 Y 中恰当能从每段各取一点使两点的积等于它。

~~~text
∀(X, Y : M) (p : Pos) . has(X · Y, p) ↔ (∃(a, b : Pos) . has(X, a) ∧ has(Y, b) ∧ atRatio(p) = atRatio(times(a, b)))
~~~

**范围**　没有另收原成员。任何一段为空便没有这样的乘积。

### 2252

辅助引理　[`sumIn`](../../PhilosophyLean/FregeRussellBooks.lean#L10118)

p 在 X，q 在 Y，则 p＋q 在 X＋Y。

~~~text
∀(X, Y : M) (p, q : Pos) . has(X, p) ⟶ has(Y, q) ⟶ has(X + Y, plus(p, q))
~~~

**范围**　由 p 和 q 本身给出和段第三种成员所需的两个点。

### 2253

辅助引理　[`prodIn`](../../PhilosophyLean/FregeRussellBooks.lean#L10120)

p 在 X，q 在 Y，则 pq 在两段的积中。

~~~text
∀(X, Y : M) (p, q : Pos) . has(X, p) ⟶ has(Y, q) ⟶ has(X · Y, times(p, q))
~~~

**范围**　由两点的分数表示写出乘积，它就提供积段所需的见证。

### 2254

概念与条件　[`left`](../../PhilosophyLean/FregeRussellBooks.lean#L10122)

X 中每一点都在 X＋Y 中。

~~~text
∀(X, Y : M) (p : Pos) . has(X, p) ⟶ has(X + Y, p)
~~~

**范围**　当 Y 为空仍可直接使用这一支。

### 2255

概念与条件　[`right`](../../PhilosophyLean/FregeRussellBooks.lean#L10123)

Y 中每一点都在 X＋Y 中。

~~~text
∀(X, Y : M) (p : Pos) . has(Y, p) ⟶ has(X + Y, p)
~~~

**范围**　定义已经把右项列在其中，此处还没有依赖段的加法交换律。

## 段的交换律和空段的作用

[罗素第七章第 73–74 页。对读弗雷格 §§99、104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=86>)

> excluding 0 and infinity

和段的成员可能来自原段，也可能来自一对点的和。积段的成员必须来自一对点的积。对两种取法分别调换次序，再代入空段，可得加零与乘零的结果。

### 2256

辅助引理　[`sumFlip`](../../PhilosophyLean/FregeRussellBooks.lean#L10124)

X＋Y 的任一成员也是 Y＋X 的成员。

~~~text
∀(X, Y : M) (p : Pos) . has(X + Y, p) ⟶ has(Y + X, p)
~~~

**范围**　直接取自哪一段的，换到另一支。取自一对之和的，还要换这两个见证。

### 2257

辅助引理　[`sumComm`](../../PhilosophyLean/FregeRussellBooks.lean#L10130)

任意两段相加，交换次序得到同一段。

~~~text
∀(X, Y : M) . X + Y = Y + X
~~~

**范围**　将上一条正反各用一次，再逐点比较。这里已用正分数加法的交换律。弗雷格《算术基本规律》卷二式 689 另从关系的条件推导交换。

### 2258

辅助引理　[`prodFlip`](../../PhilosophyLean/FregeRussellBooks.lean#L10131)

X 乘 Y 中每一成员都在 Y 乘 X 中。

~~~text
∀(X, Y : M) (p : Pos) . has(X · Y, p) ⟶ has(Y · X, p)
~~~

**范围**　原来的两个因子换序后给出同一点。

### 2259

辅助引理　[`prodComm`](../../PhilosophyLean/FregeRussellBooks.lean#L10135)

两段的积不随两段次序而变。

~~~text
∀(X, Y : M) . X · Y = Y · X
~~~

**范围**　用前项所得的包含关系双向比较，两个段具有相同的成员。

### 2260

辅助引理　[`sumZero`](../../PhilosophyLean/FregeRussellBooks.lean#L10136)

任一段加空段，得到原段。

~~~text
∀(X : M) . X + 0 = X
~~~

**范围**　另一段为空时，无从逐对取和。第一段直接贡献的点恰好给出结果。

**相关校读证明**　[Frege.TwoSums.zeroTest](../companion/Frege.md#s49)

### 2261

辅助引理　[`prodZero`](../../PhilosophyLean/FregeRussellBooks.lean#L10144)

任一段乘空段，只能得到空段。

~~~text
∀(X : M) . X · 0 = 0
~~~

**范围**　若有乘积，须给出空段中的点，立即矛盾。

## 三个比与三个段的结合律

[罗素第七章第 73–74 页。对读弗雷格 §§6、99](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> addition and multiplication

整数对表示的分数若始终以分母的乘积通分，三项依次相加，改换括号后连分子、分母本身都不变。用到段上时，要把来自单段的点、两段的和及三段的和逐一安置到另一种括法中。

### 2262

辅助引理　[`plusAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L10148)

三个正分数名以这套通分法相加，换括号仍给同一分子、同一分母。

~~~text
∀(a, b, d : Pos) . plus(plus(a, b), d) = plus(a, plus(b, d))
~~~

**范围**　算法只乘分母，没有在中途另选最简形式。

### 2263

辅助引理　[`timesAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L10154)

三个正分数名相乘，先合哪两个，所得名字相同。

~~~text
∀(a, b, d : Pos) . times(times(a, b), d) = times(a, times(b, d))
~~~

**范围**　用的是自然数乘法的结合律，分子分母分别处理。

### 2264

辅助引理　[`turnSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10157)

若 p 在 X＋(Y＋Z) 内，p 也在 (X＋Y)＋Z 内。

~~~text
∀(X, Y, Z : M) (p : Pos) . has(X + (Y + Z), p) ⟶ has((X + Y) + Z, p)
~~~

**范围**　p 可以来自单段、两点之和或三点之和，只有最后一种需要三项重排。

### 2265

辅助引理　[`sumAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L10171)

三段加法换括号后相等。

~~~text
∀(X, Y, Z : M) . (X + Y) + Z = X + (Y + Z)
~~~

**范围**　前一条只给一个包含方向，另一方向还借已证的交换律。

### 2266

辅助引理　[`turnProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L10178)

若 p 在 X 乘 (Y 乘 Z) 内，p 也在 (X 乘 Y) 乘 Z 内。

~~~text
∀(X, Y, Z : M) (p : Pos) . has(X · (Y · Z), p) ⟶ has((X · Y) · Z, p)
~~~

**范围**　取出内外两层见证时可能写法不同，先用等比搬到相同的点再重组。

### 2267

辅助引理　[`productAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L10185)

三段乘法的两种括法所得相同。

~~~text
∀(X, Y, Z : M) . (X · Y) · Z = X · (Y · Z)
~~~

**范围**　内外换序把单向包含变成双向。靠的是已证的段乘交换和三点的结合。

## 实数一的段不含一

[罗素第七章第 72 页末至第 74 页。对读弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> the class of proper fractions

实数一的段是小于一的正比全体。要把 X 里的点 p 写成 X 与一的段各取一点所得的积，先在 X 里取一个比 p 大的点 b，就能用 b 乘 p/b。

### 2268

辅助引理　[`room`](../../PhilosophyLean/FregeRussellBooks.lean#L10198)

若 p 在 X 内，总能再找一个同在 X 内且大于 p 的正分数。

~~~text
∀(X : M) (p : Pos) . has(X, p) ⟶ (∃(b : Pos) . has(X, b) ∧ lt(atRatio(p), atRatio(b)))
~~~

**范围**　从没有最大点取得较大点，再取该点的写法。

### 2269

辅助引理　[`common`](../../PhilosophyLean/FregeRussellBooks.lean#L10203)

同段两点有一个仍在段中又严格大于两点的点。

~~~text
∀(X : M) (p, q : Pos) . has(X, p) ⟶ has(X, q) ⟶ (∃(b : Pos) . has(X, b) ∧ lt(atRatio(p), atRatio(b)) ∧ lt(atRatio(q), atRatio(b)))
~~~

**范围**　比较两点，从较大的一点再向上取。分配律合并不同见证时会用到。

### 2270

辅助引理　[`timesOne`](../../PhilosophyLean/FregeRussellBooks.lean#L10243)

正分数名乘写作 1/1 的名，原样返回。

~~~text
∀(a : Pos) . times(a, onePos) = a
~~~

**范围**　这一步的一是一个分数名。段中的一要另外证明。

### 2271

辅助引理　[`overTest`](../../PhilosophyLean/FregeRussellBooks.lean#L10244)

a/b 小于 c，恰当 a 小于 cb。

~~~text
∀(a, b, c : Pos) . lt(atRatio(over(a, b)), atRatio(c)) ↔ lt(atRatio(a), atRatio(times(c, b)))
~~~

**范围**　三项都是正分数，移去正分母才保持严格次序。

### 2272

辅助引理　[`prodOne`](../../PhilosophyLean/FregeRussellBooks.lean#L10247)

把 X 乘以一的段，所得恰为 X。

~~~text
∀(X : M) . X · 1 = X
~~~

**范围**　从 X 取 p 后再取较大的 b，p/b 就能落在一的段内，二者相乘给 p。反向靠下闭性。

## 从比到段的加乘对应

[罗素第七章第 72–74 页，参弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> corresponding to that ratio

段对每个比 p 的表示由小于 p 的全体正比组成。要将比的加乘带入段，既须证明逐点算出的结果落在应有的段中，还须把这个段的每一点分解为所需的和或积。

### 2273

辅助引理　[`rationalSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10264)

p、q 各自的下段相加，等于 p＋q 的下段。

~~~text
∀(p, q : Pos) . below(p) + below(q) = below(plus(p, q))
~~~

**范围**　给定较小的 a，用 a/(p＋q) 同时缩小 p 和 q，正好分出两段内的一对。

### 2274

辅助引理　[`rationalProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L10281)

p、q 两下段的积是 pq 的下段。

~~~text
∀(p, q : Pos) . below(p) · below(q) = below(times(p, q))
~~~

**范围**　若 a 小于 pq，在 a/q 与 p 之间取一项 i。它同 a/i 都够小又能乘回 a。

## 有界性与共同加数的消去

[《算术基础》§§95–96，第 106–108 页，参 §104。对读罗素第七章第 72–74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=130>)

> Die Eindeutigkeit der Subtraction

要由 X＋Z＝Y＋Z 认出 X 与 Y 相同，取 X 内一点 p。若 p 不在 Y 中，再在 X 中取比 p 大 d 的点，由 p＋d 也在 Y＋Z 中先得 d 在 Z 中，再迫使 Z 中每一项都能加 d 而留在 Z 内。Z 的上界排除了这种情形。

### 2275

辅助引理　[`gap`](../../PhilosophyLean/FregeRussellBooks.lean#L10301)

p 的值小于 q 的值时，存在正分数 d，使得 p＋d 与 q 同值。

~~~text
∀(p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ (∃(d : Pos) . atRatio(plus(p, d)) = atRatio(q))
~~~

**范围**　从两个交叉乘积的差构造分子。这里还只求正有理差。

### 2276

辅助引理　[`outside`](../../PhilosophyLean/FregeRussellBooks.lean#L10313)

p 在段内，q 不在，则 p 的值严格小于 q 的值。

~~~text
∀(X : M) (p, q : Pos) . has(X, p) ⟶ ¬has(X, q) ⟶ lt(atRatio(p), atRatio(q))
~~~

**范围**　若相等可换写法，若反向则用向下封闭，两种都会把 q 收进来。

### 2277

辅助引理　[`escape`](../../PhilosophyLean/FregeRussellBooks.lean#L10318)

若 d 在 X 中，每个 X 中的点加 d 又都在 X 中，就会得到矛盾。

~~~text
∀(X : M) (d : Pos) . has(X, d) ⟶ (∀(a : Pos) . has(X, a) ⟶ has(X, plus(a, d))) ⟶ ⊥
~~~

**范围**　若 d 在段内，且增加 d 总不离开此段，段里就含有 d 的所有正整数倍，终将越过上界。

### 2278

辅助引理　[`force`](../../PhilosophyLean/FregeRussellBooks.lean#L10336)

若 p 不属于 Y，而 p＋q 属于 Y＋Z，则 q 必在 Z 内。

~~~text
∀(Y, Z : M) (p, q : Pos) . ¬has(Y, p) ⟶ has(Y + Z, plus(p, q)) ⟶ has(Z, q)
~~~

**范围**　若连 q 也在外，Y 与 Z 各取的点都太小。原段直接贡献的点也不够大。

### 2279

辅助引理　[`reflectSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10347)

X＋Z＝Y＋Z 且 p 属于 X，就有 p 属于 Y。

~~~text
∀(X, Y, Z : M) (p : Pos) . X + Z = Y + Z ⟶ has(X, p) ⟶ has(Y, p)
~~~

**范围**　若 p 不在 Y，在 X 内再走一个正步长 d，就会迫使 Z 先收 d 再不断收已有项加 d。有界性排除这种可能。

## 段对的交加关系

[弗雷格 §104，第 114–115 页。对读罗素第七章第 74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> einen beurtheilbaren Inhalt

段对 (a,b) 用来写差。规定 (a,b) 与 (c,d) 表同一个差，当且仅当 a＋d＝c＋b。把符合这一条件的段对归为一类，组成 S。演算随后核对按段对定义的加乘不随代表更换而改变。

### 2280

辅助引理　[`balanceTrans`](../../PhilosophyLean/FregeRussellBooks.lean#L10366)

第一对同第二对平衡，第二对同第三对平衡，则首尾两对平衡。

~~~text
∀(x, y, z : Raw) . balanced(x, y) ⟶ balanced(y, z) ⟶ balanced(x, z)
~~~

**范围**　利用交换、结合和消去，去掉中间对贡献的共同项。这是取商须交代的一步。

### 2281

辅助引理　[`addRight`](../../PhilosophyLean/FregeRussellBooks.lean#L10386)

若 x、y 平衡，给 z 分别加 x 和 y 所得的两对也平衡。

~~~text
∀(z, x, y : Raw) . balanced(x, y) ⟶ balanced(addPair(z, x), addPair(z, y))
~~~

**范围**　分量逐项相加，先只换右边的代表。稍后用交换律处理左边的代表。

### 2282

辅助引理　[`mulRight`](../../PhilosophyLean/FregeRussellBooks.lean#L10393)

若 x、y 平衡，z 分别与 x 和 y 作对的乘法，所得两对仍平衡。

~~~text
∀(z, x, y : Raw) . balanced(x, y) ⟶ balanced(mulPair(z, x), mulPair(z, y))
~~~

**范围**　把同号积与异号积各归一边，展开交加式后用到段的分配律。

### 2283

辅助引理　[`addPairComm`](../../PhilosophyLean/FregeRussellBooks.lean#L10404)

两对相加调换次序，所得原始对就相等。

~~~text
∀(p, q : Raw) . addPair(p, q) = addPair(q, p)
~~~

**范围**　用 M 的加法交换律可逐坐标证明相等。

### 2284

辅助引理　[`mulPairComm`](../../PhilosophyLean/FregeRussellBooks.lean#L10406)

两对相乘调换次序，两坐标都不变。

~~~text
∀(p, q : Raw) . mulPair(p, q) = mulPair(q, p)
~~~

**范围**　交叉项不仅要交换因子，两个加数也要交换位置。

### 2285

辅助引理　[`respect`](../../PhilosophyLean/FregeRussellBooks.lean#L10408)

若某个对运算在原始对上可交换且固定左项时保持平衡，那么两个输入同时换为各自平衡的对，结果在商中相等。

~~~text
∀(op : Raw → Raw → Raw) . (∀(p, q : Raw) . op(p, q) = op(q, p)) ⟶ (∀(z, x, y : Raw) . balanced(x, y) ⟶ balanced(op(z, x), op(z, y))) ⟶ (∀(x, y, z, w : Raw) . balanced(x, y) ⟶ balanced(z, w) ⟶ pair(op(x, z)) = pair(op(y, w)))
~~~

**范围**　先借交换律把第一项的替换归到第二项，再用交加相等的传递性。

## 由非负段到段差

[罗素第七章第 74 页。对读弗雷格 §§95、104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=86>)

> extending our definitions to positive and negative real numbers

罗素在这里简述可推广到正负实数。补证让 (a,b) 代表 a−b。先按段对计算，再按交加关系比较。把 X 写成 X−0，原先的非负段也就进入了段差的运算。

### 2286

概念与条件　[`addNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10431)

(a−b) 加 (c−d) 表为 (a＋c) 减 (b＋d)。

~~~text
∀(a, b, c, d : M) . net(a, b) + net(c, d) = net(a + c, b + d)
~~~

**范围**　采用代表逐项相加。换代表结果同类靠上面的证明。

### 2287

概念与条件　[`mulNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10432)

两个差相乘，第一项为 ac＋bd，第二项为 ad＋bc，取两项的差。

~~~text
∀(a, b, c, d : M) . net(a, b) · net(c, d) = net(a · c + b · d, a · d + b · c)
~~~

**范围**　两个负项相乘并入第一项。这不同于复数对第一坐标中的 ac−bd。

### 2288

概念与条件　[`negNet`](../../PhilosophyLean/FregeRussellBooks.lean#L10434)

(a−b) 的相反数由交换两段得到。

~~~text
∀(a, b : M) . −net(a, b) = net(b, a)
~~~

**范围**　变号作用在代表的两段上。由此可以证明一个差加上所得的相反数为零。

### 2289

辅助引理　[`extS`](../../PhilosophyLean/FregeRussellBooks.lean#L10435)

给定任意 S 中的量，总有两段使它是这两段的差。

~~~text
∀(x : S) . ∃(a, b : M) . x = net(a, b)
~~~

**范围**　来自取商的满射性。可以有许多对代表同一个差。

### 2290

辅助引理　[`sameInc`](../../PhilosophyLean/FregeRussellBooks.lean#L10438)

将 X、Y 分别写成 X−0、Y−0，所指相同恰当原段相同。

~~~text
∀(X, Y : M) . inc(X) = inc(Y) ↔ X = Y
~~~

**范围**　交加相等条件化为 X＋0＝Y＋0，由空段的加法性质回到 X＝Y。

### 2291

辅助引理　[`incSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10440)

把 X、Y 放入 S 相加，等于先求和再放入 S。

~~~text
∀(X, Y : M) . inc(X) + inc(Y) = inc(X + Y)
~~~

**范围**　第二项是两个空段相加，仍为空。

### 2292

辅助引理　[`incProd`](../../PhilosophyLean/FregeRussellBooks.lean#L10443)

把 X、Y 放入 S 相乘，等于先求积再放入 S。

~~~text
∀(X, Y : M) . inc(X) · inc(Y) = inc(X · Y)
~~~

**范围**　两项交叉积在这里有一个因子为空，第一项也须消掉加上的零。

## 段差中的零、一和相反数

[弗雷格 §§98–99，第 108–110 页，参 §104。对读罗素第七章第 74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=132>)

> auf anderweitig gegebene Operationen

§99 说应用一般的运算定理时，须先有已经给出的运算并证明它具有所需性质。这里的加乘按段差的代表定义。把代表展开，就能一项项查明零、一和变号的作用。

### 2293

辅助引理　[`sumNull`](../../PhilosophyLean/FregeRussellBooks.lean#L10446)

任意有符号量右加零不变。

~~~text
∀(x : S) . x + 0 = x
~~~

**范围**　代表的两段分别加空段。左加的情形可再用交换。

### 2294

辅助引理　[`commS`](../../PhilosophyLean/FregeRussellBooks.lean#L10450)

任意两项在 S 中相加，调换次序结果相同。

~~~text
∀(x, y : S) . x + y = y + x
~~~

**范围**　将两项写成段差，再交换被减段及减段各自的次序。

### 2295

辅助引理　[`commP`](../../PhilosophyLean/FregeRussellBooks.lean#L10454)

任意两项在 S 中相乘，调换次序结果相同。

~~~text
∀(x, y : S) . x · y = y · x
~~~

**范围**　这使两种书中复数相乘的交叉项次序在此模型可以互换。

### 2296

辅助引理　[`prodNull`](../../PhilosophyLean/FregeRussellBooks.lean#L10458)

S 中任意一项右乘零，结果为零。

~~~text
∀(x : S) . x · 0 = 0
~~~

**范围**　两坐标里出现的每个积都有一个因子是空段。

### 2297

辅助引理　[`prodUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L10462)

S 中任意一项右乘一，原值不变。

~~~text
∀(x : S) . x · 1 = x
~~~

**范围**　一在差的表示里取一的段减空段，故须用到 M 中单位的证明。

### 2298

辅助引理　[`oppositeTwice`](../../PhilosophyLean/FregeRussellBooks.lean#L10466)

S 中任意一项两次取相反数就恢复原项。

~~~text
∀(x : S) . −(−x) = x
~~~

**范围**　在代表上交换两次，恰好恢复同一对。

### 2299

辅助引理　[`cancelS`](../../PhilosophyLean/FregeRussellBooks.lean#L10469)

S 中任意一项加它的相反数等于零。

~~~text
∀(x : S) . x + −x = 0
~~~

**范围**　形如 (t,t) 的许多对都与空段对平衡，不要求它们本身是空段对。

## 段差的结合律和零、一的区别

[§104，第 114 页，参 §99。对读罗素第七章第 74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=137>)

> unsern Anforderungen entspreche

三项相加时两坐标各算一组。三项相乘时，把展开后的各项依符号归并，要同时用段的结合律和分配律。零和一可以由一以下的正分数辨开。

### 2300

辅助引理　[`assocS`](../../PhilosophyLean/FregeRussellBooks.lean#L10474)

S 中三项相加满足结合律。

~~~text
∀(x, y, z : S) . (x + y) + z = x + (y + z)
~~~

**范围**　先将三项取为差，再分别比较两坐标的三段之和。

### 2301

辅助引理　[`sumProd`](../../PhilosophyLean/FregeRussellBooks.lean#L10479)

在非负段 M 上，X 与 Y 之和乘 Z，等于 XZ 加 YZ。

~~~text
∀(X, Y, Z : M) . (X + Y) · Z = X · Z + Y · Z
~~~

**范围**　把共同因子换到左边，用已证的分配律展开，再将它换到右边。

### 2302

辅助引理　[`assocP`](../../PhilosophyLean/FregeRussellBooks.lean#L10481)

S 中三项相乘满足结合律。

~~~text
∀(x, y, z : S) . (x · y) · z = x · (y · z)
~~~

**范围**　展开两种括法，三段乘积按负项个数的奇偶分列。用段上的两种分配、结合和交换对齐。

### 2303

辅助引理　[`nontrivial`](../../PhilosophyLean/FregeRussellBooks.lean#L10493)

有符号量的一与零不相等。

~~~text
(1 : Signed.S) ≠ 0
~~~

**范围**　一的下段含有正分数，零的下段为空。两段嵌入 S 后仍可区分。

## 由 Y 外的点构成 X 与 Y 的差

[弗雷格 §§95–96，第 106–108 页，参 §104。对读罗素第七章第 72–74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=130>)

> Eindeutigkeit der Subtraction

若在 Y 外取到正有理点 a，而 a＋p 落在 X 内，就把 p 收入余段。即使 Y 没有末项，这个定义也能使用。以下先证它确实给出一个有界下段，再用来决定有符号量的正负。

### 2304

辅助引理　[`remainderMove`](../../PhilosophyLean/FregeRussellBooks.lean#L10504)

p 和 q 指同一个正有理点，q 满足余段条件，则 p 也满足。

~~~text
∀(X, Y : M) (p, q : Pos) . atRatio(p) = atRatio(q) ⟶ remainder(X, Y, q) ⟶ remainder(X, Y, p)
~~~

**范围**　沿用见证 a，检查加法不会分开等比的两种写法。

### 2305

辅助引理　[`remainderOpen`](../../PhilosophyLean/FregeRussellBooks.lean#L10507)

p 满足余段条件，还有更大的正分数 q 也满足。

~~~text
∀(X, Y : M) (p : Pos) . remainder(X, Y, p) ⟶ (∃(q : Pos) . remainder(X, Y, q) ∧ lt(atRatio(p), atRatio(q)))
~~~

**范围**　在 X 内先把 a＋p 往上挪一点，将这段距离转加给 p。

### 2306

辅助引理　[`remainderLess`](../../PhilosophyLean/FregeRussellBooks.lean#L10513)

p 小于 q 而 q 满足余段条件，则 p 也满足。

~~~text
∀(X, Y : M) (p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ remainder(X, Y, q) ⟶ remainder(X, Y, p)
~~~

**范围**　沿用原来 Y 外的 a，因 p＜q，所以 a＋p 仍在 X 内。

### 2307

辅助引理　[`remainderIn`](../../PhilosophyLean/FregeRussellBooks.lean#L10518)

任何满足余段条件的 p 都属于 X。

~~~text
∀(X, Y : M) (p : Pos) . remainder(X, Y, p) ⟶ has(X, p)
~~~

**范围**　a 为正使 p 比 a＋p 小。X 的上界因此也能给余段使用。

### 2308

辅助引理　[`residueMem`](../../PhilosophyLean/FregeRussellBooks.lean#L10545)

p 是构成的余段的成员，恰当能在 Y 外找到一个 a 使 a＋p 属于 X。

~~~text
∀(X, Y : M) (p : Pos) . has(residue(X, Y), p) ↔ remainder(X, Y, p)
~~~

**范围**　将代表无关的条件读回分数。要使 Y 加余段就是 X，还需 Y 包含在 X 中。

**相关校读证明**　[Frege.NoReciprocal.truncated](../companion/Frege.md#s51)

### 2309

辅助引理　[`cross`](../../PhilosophyLean/FregeRussellBooks.lean#L10549)

若 p 已在 X 里，能找到一个 X 内的点 a，再走 p 就出了 X。

~~~text
∀(X : M) (p : Pos) . has(X, p) ⟶ (∃(a : Pos) . has(X, a) ∧ ¬has(X, plus(a, p)))
~~~

**范围**　若从每个内点走这一步都留在里面，p 的所有倍数便无法受界。

### 2310

推论　[`signCases`](../../PhilosophyLean/FregeRussellBooks.lean#L10578)

每个有符号量有一个非负段作大小，自己等于这段嵌入后的值或其相反数。

~~~text
∀(x : S) . ∃(X : M) . x = inc(X) ∨ x = −inc(X)
~~~

**范围**　比较代表的两段，较小者加上相应余段得到较大者。零可落在两边。

### 2311

辅助引理　[`inhabited`](../../PhilosophyLean/FregeRussellBooks.lean#L10586)

非负段只要不等于零就有一个正分数成员。

~~~text
∀(X : M) . X ≠ 0 ⟶ (∃(p : Pos) . has(X, p))
~~~

**范围**　从与空段不同取得一点，再读回分数名。它将给倒数段提供上界。

## 倒数段的上界

[§102，第 111–112 页，参 §104。对读罗素第七章第 72–74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> die Division

若有 X 外的正比 a 使 pa 小于一，就取 p 作倒数段的成员。X 内只须有一个点 u，所有这样的 p 就都小于 1/u。随后还须找出足够靠近的内外两点，才能证明 X 与倒数段的积包含小于一的每个正比。

### 2312

辅助引理　[`inverseLess`](../../PhilosophyLean/FregeRussellBooks.lean#L10594)

若 p＜q，且 q 满足倒数段的条件，p 也满足。

~~~text
∀(X : M) (p, q : Pos) . lt(atRatio(p), atRatio(q)) ⟶ inverseEntry(X, q) ⟶ inverseEntry(X, p)
~~~

**范围**　共用 X 外的一点 a，由 a 为正可知 pa＜qa。

### 2313

辅助引理　[`reciprocalTest`](../../PhilosophyLean/FregeRussellBooks.lean#L10598)

pa 小于一，恰当 p 小于 1/a。

~~~text
∀(a, p : Pos) . lt(atRatio(times(p, a)), atRatio(onePos)) ↔ lt(atRatio(p), atRatio(over(onePos, a)))
~~~

**范围**　这里只比较正分数的积和商。所用的 1/a 是一个正分数。

### 2314

辅助引理　[`inverseOpen`](../../PhilosophyLean/FregeRussellBooks.lean#L10602)

若 p 满足倒数段的条件，仍有更大的比满足。

~~~text
∀(X : M) (p : Pos) . inverseEntry(X, p) ⟶ (∃(q : Pos) . inverseEntry(X, q) ∧ lt(atRatio(p), atRatio(q)))
~~~

**范围**　在 p 与相应的 1/a 之间取一点。沿用同一个段外见证。

### 2315

辅助引理　[`inverseMem`](../../PhilosophyLean/FregeRussellBooks.lean#L10617)

给定 X 非零，p 进入已构成的倒数段，恰当有 X 外 a 使 pa 小于一。

~~~text
∀(X : M) (p : Pos) . ∀(nz : Prf(X ≠ 0)) . has(inverse(X, nz), p) ↔ inverseEntry(X, p)
~~~

**范围**　非零保证上界。向下封闭和无最大项还不足以保证它是有界段。

**相关校读证明**　[Frege.NoReciprocal.unboundedAtZero](../companion/Frege.md#s50)

### 2316

辅助引理　[`bracketAt`](../../PhilosophyLean/FregeRussellBooks.lean#L10627)

给定非零 X 和任一小于一的正分数 p，可找到内点 x、外点 a 使 ap 小于 x。

~~~text
∀(X : M) (p : Pos) . X ≠ 0 ⟶ lt(atRatio(p), atRatio(onePos)) ⟶ (∃(x, a : Pos) . has(X, x) ∧ ¬has(X, a) ∧ lt(atRatio(times(a, p)), atRatio(x)))
~~~

**范围**　从段中一点 u 选正步长 d，使 (u＋d)p＜u。从更大的内点走 d 步后再乘 p 仍低于出发点。若始终不会越出原段，就同有界性矛盾。

## 有符号量的乘法逆元

[弗雷格 §102，第 111–112 页，参 §104。对读罗素第七章第 74 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> die Division

非零的非负段已有倒数。若除数为其相反数，将倒数也取相反数，两项的积仍为一。商的唯一性随后可由乘法逆元推出。

### 2317

辅助引理　[`twoNeg`](../../PhilosophyLean/FregeRussellBooks.lean#L10684)

两项同时变号再相乘，乘积不变。

~~~text
∀(x, y : S) . −x · −y = x · y
~~~

**范围**　在两对代表中各交换两项，同号与异号的归类相同。

### 2318

辅助引理　[`negLeft`](../../PhilosophyLean/FregeRussellBooks.lean#L10688)

只让第一项变号，乘积就变成原来乘积的相反数。

~~~text
∀(x, y : S) . −x · y = −(x · y)
~~~

**范围**　交换第一个因子的两段，乘积中同号与异号的两组积恰好互换。

### 2319

推论　[`fieldInverse`](../../PhilosophyLean/FregeRussellBooks.lean#L10692)

S 中任何非零量都有一个右乘后得一的量。

~~~text
∀(x : S) . x ≠ 0 ⟶ (∃(y : S) . x · y = 1)
~~~

**范围**　按非负段或它的相反数分情况，零会使两边都无法调用段的倒数。

### 2320

推论　[`cancelP`](../../PhilosophyLean/FregeRussellBooks.lean#L10700)

同一非零量左乘两项所得相同，则两项本来就相同。

~~~text
∀(x, y, z : S) . x ≠ 0 ⟶ x · y = x · z ⟶ y = z
~~~

**范围**　给等式两边同乘逆元，再用乘法结合律和交换律。

## 平方和为零与两坐标各自为零

[弗雷格 §§100–102，第 110–112 页。对读罗素第七章第 75–76 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)

> Gleichheit der reellen Theile

用共轭求逆，要以实部和虚部的平方和作分母。以下从非负段出发证明这个分母只在两个坐标都为零时消失。再用坐标积算出 i 的平方，检查 x 写作 (x,0) 后仍有哪些等式成立。

### 2321

辅助引理　[`squareNonnegative`](../../PhilosophyLean/FregeRussellBooks.lean#L10713)

S 中每个平方都等于某个非负段嵌入后的值。

~~~text
∀(x : S) . ∃(X : M) . x · x = inc(X)
~~~

**范围**　把任一量表示为一个非负段或其相反数，再用两因子同时变号的等式。

### 2322

辅助引理　[`positiveSum`](../../PhilosophyLean/FregeRussellBooks.lean#L10717)

两个非负段嵌入后相加得零，则两段都为空。

~~~text
∀(A, B : M) . inc(A) + inc(B) = 0 ⟶ A = 0 ∧ B = 0
~~~

**范围**　和段包含各原段，故和段为空时两原段都为空。

### 2323

推论　[`sumSquares`](../../PhilosophyLean/FregeRussellBooks.lean#L10722)

两项平方和为零，当且仅当两项都为零。

~~~text
∀(x, y : S) . x · x + y · y = 0 ↔ x = 0 ∧ y = 0
~~~

**范围**　前两步分出两个零平方。用非零量可消去得到原项为零。

### 2324

推论　[`complexTest`](../../PhilosophyLean/FregeRussellBooks.lean#L10745)

(0,1) 的平方为 (−1,0)。实轴嵌入保持并反映相等，还保持加法、乘法。

~~~text
pairProduct(rules, imag(1), imag(1)) = real(−1) ∧ (∀(x, y : S) . real(x) = real(y) ↔ x = y) ∧ (∀(x, y : S) . pairSum(rules, real(x), real(y)) = real(x + y)) ∧ (∀(x, y : S) . pairProduct(rules, real(x), real(y)) = real(x · y))
~~~

**范围**　四项结论都在 S 的有序对里。把 x 简写作复数的 (x,0) 可转移这些判断。罗素第 76 页还提醒两种对象有别。

## 非负分数的不同写法

[罗素第七章第 72–74 页。对读弗雷格 §104](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> corresponding to that ratio

由分子可为零、分母为第二项加一的数对转入 M。零专取空段，正分数取相应有理点以下的全体正比。统一的相等条件仍是分数的交叉乘积相等。

### 2325

辅助引理　[`downEq`](../../PhilosophyLean/FregeRussellBooks.lean#L10775)

两个 M 相等，恰当所带的下段相等。

~~~text
∀(X, Y : M) . X = Y ↔ down(X) = down(Y)
~~~

**范围**　另带上界存在的证明，不靠选了哪一份证明来区分两个量。

### 2326

辅助引理　[`magnitudeEq`](../../PhilosophyLean/FregeRussellBooks.lean#L10777)

两分数名构成同一非负段，恰当交叉乘积相等。

~~~text
∀(p, q : Pair) . magnitude(p) = magnitude(q) ↔ π₁(p) · den(q) = π₁(q) · den(p)
~~~

**范围**　分子为零时，交叉乘积相等迫使另一边的分子也为零。两边的段此时都为空。

### 2327

辅助引理　[`magnitudeZero`](../../PhilosophyLean/FregeRussellBooks.lean#L10780)

分子为零时，所得量就是空段。

~~~text
∀(p : Pair) . π₁(p) = 0 ⟶ magnitude(p) = 0
~~~

**范围**　没有把零作为正比序列中的一个点。

### 2328

概念与条件　[`magnitudePos`](../../PhilosophyLean/FregeRussellBooks.lean#L10785)

若分子为正，所得量就是相应正分数点的开下段。

~~~text
∀(p : Pair) . ∀(h : Prf(0 < π₁(p))) . magnitude(p) = below(positive(p, h))
~~~

**范围**　建点时所需的正分母由后继保证。开段不含该点。

### 2329

辅助引理　[`sameBelow`](../../PhilosophyLean/FregeRussellBooks.lean#L10788)

若两正分数的分子和分母各自相同，各自的下段就相同。

~~~text
∀(p, q : Pos) . m(p) = m(q) ⟶ n(p) = n(q) ⟶ below(p) = below(q)
~~~

**范围**　需要按同一通分算法读回段时，可直接用这个充分条件。一般的等值条件见交叉相乘。

### 2330

辅助引理　[`addChange`](../../PhilosophyLean/FregeRussellBooks.lean#L10791)

把和的分数名转为段，得到两原名对应的段之和。

~~~text
∀(p, q : Pair) . magnitude(add(p, q)) = magnitude(p) + magnitude(q)
~~~

**范围**　若某一分子为零，另收原段的加法才给出这个结论。两个都正时回到正分数下段之和。

### 2331

辅助引理　[`mulChange`](../../PhilosophyLean/FregeRussellBooks.lean#L10805)

把积的分数名转为段，得到两原名对应的段之积。

~~~text
∀(p, q : Pair) . magnitude(mul(p, q)) = magnitude(p) · magnitude(q)
~~~

**范围**　有一个分子为零就由空段处理。正分数部分另用积段的双向比较。

## 个数与度量数的区别

[《算术基本规律》卷二 §157，第 155–156 页。对读罗素第七章第 71–72 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=473>)

> Da die Anzahlen nicht Verhältnisse sind

弗雷格说个数回答某类对象有多少，实数作为度量数表示某量相对于单位量有多大。第 156 页连两个领域的零和一也分开。罗素同样分别说整数 n、比 n/1 和相应的段。以下演算给出从自然数到非负段的映射，把三种写法之间可以保留的等式列明。

### 2332

辅助引理　[`wholeEq`](../../PhilosophyLean/FregeRussellBooks.lean#L10821)

两个自然数的段相等，当且仅当两个自然数相等。

~~~text
∀(m, n : ℕ) . whole(m) = whole(n) ↔ m = n
~~~

**范围**　用分母一得到的段逐一表示自然数。由分母同为一时的相等条件证出这一映射的单射性。

### 2333

辅助引理　[`wholePlus`](../../PhilosophyLean/FregeRussellBooks.lean#L10823)

先取自然数各自的段再相加，与先作自然数加法再取段相同。

~~~text
∀(m, n : ℕ) . whole(m) + whole(n) = whole(m + n)
~~~

**范围**　分母都取一，通分运算的分子回到自然数的和。

### 2334

辅助引理　[`wholeTimes`](../../PhilosophyLean/FregeRussellBooks.lean#L10827)

自然数的积所配的段等于两段之积。

~~~text
∀(m, n : ℕ) . whole(m) · whole(n) = whole(m · n)
~~~

**范围**　这里的乘法作用于非负段。结论依靠比的运算同段的运算相容。

### 2335

辅助引理　[`wholeNull`](../../PhilosophyLean/FregeRussellBooks.lean#L10831)

零所对应的段是空段。

~~~text
whole(0) = 0
~~~

**范围**　来自分子为零的专门规定，比的分母仍是一。

### 2336

辅助引理　[`wholeUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L10832)

一所对应的段是 M 的乘法单位。

~~~text
whole(1) = 1
~~~

**范围**　这个段含有所有小于一的正比，一个也不能是段内的最大点。

## 由坐标相等到数名的替换

[《算术基础》§109，第 119 页，回看 §§63–68、104](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=142>)

> den Inhalt eines Wiedererkennungsurtheils

一对自然数作差名或作分数名，可以先核对它所指的值，再在和式、积式与变号中替换。若允许旧名还指称数以外的对象，补证另给出这些旧名的解释，并约定它们同数名的比较。

### 2337

辅助引理　[`integerFraction`](../../PhilosophyLean/FregeRussellBooks.lean#L10862)

以 (a,b) 写整数差，以 (c,d) 写分数。它们在 S 中相等恰当 c＋b(d＋1)＝a(d＋1)。

~~~text
∀(p, q : Pair) . integer(p) = fractionValue(q) ↔ π₁(q) + π₂(p) · den(q) = π₁(p) · den(q)
~~~

**范围**　差名第二项直接减去，分数名第二项却须先加一。这两种写法在程序里同为自然数对，读法靠函数区别。

### 2338

辅助引理　[`calculations`](../../PhilosophyLean/FregeRussellBooks.lean#L10923)

两个名字组成和式或积式，或将第一个名字变号，所得分别是两对坐标的和、按复数乘法算出的有序对或第一个值各坐标的相反数。

~~~text
∀(x, y : Name) . denote(add(x, y)) = pairSum(rules, denote(x), denote(y)) ∧ denote(minus(x)) = ⟨−π₁(denote(x)), −π₂(denote(x))⟩ ∧ denote(multiply(x, y)) = pairProduct(rules, denote(x), denote(y))
~~~

**范围**　设两值为 (a,b) 和 (c,d)，积为 (ac−bd, ad＋cb)。

### 2339

推论　[`replaceNames`](../../PhilosophyLean/FregeRussellBooks.lean#L10929)

若 x 与 u、y 与 v 各自同值，则 x 与 y 的和、积同 u 与 v 的和、积也各自同值。x 与 u 的相反数仍同值。

~~~text
∀(x, y, u, v : Name) . test(x, u) ⟶ test(y, v) ⟶ test(add(x, y), add(u, v)) ∧ test(minus(x), minus(u)) ∧ test(multiply(x, y), multiply(u, v))
~~~

**范围**　所用的替换遍及和、积、变号三种构造。

### 2340

辅助引理　[`oldFaithful`](../../PhilosophyLean/FregeRussellBooks.lean#L10975)

旧值若预分为自然数与另一类对象，转入新域后相等恰当原值相等。

~~~text
∀(B : 𝒰) (x, y : Old(B)) . oldValue(x) = oldValue(y) ↔ x = y
~~~

**范围**　把自然数映到实轴上，其余对象保留在另一类。所给的旧名解释允许两个名字同指。

### 2341

推论　[`mixedExact`](../../PhilosophyLean/FregeRussellBooks.lean#L10999)

给定旧名的解释，无论两边同为旧名、同为新名，还是各占一边，相等条件恰是它们在共同论域中取同一值。

~~~text
∀(B, O : 𝒰) (old : O → Old(B)) . presents(mixed(old), combine(old))
~~~

**范围**　对原已归作非数的旧名，定义规定它同每个新数名相异。

## 以平移表示大小关系

[《算术基本规律》卷二 §173，第 169 页，定义 X 前。对读罗素第七章第 72–73 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=487>)

> a wird grösser als

弗雷格以 a 同 b 的逆关系合成所得的关系为正来解释 a 大于 b。补证先在段差 S 中给出平移的模型。从 x 加一个非负段可到 y，记作 x≤y。这里允许增量为零。回到非负段上，此次序恰好是包含关系，因而可用段的并求上确界。

### 2342

辅助引理　[`addCancel`](../../PhilosophyLean/FregeRussellBooks.lean#L11034)

x＋y 与 x＋z 相等，就有 y＝z。

~~~text
∀(y, z, x : S) . x + y = x + z ⟶ y = z
~~~

**范围**　共同项为任意有符号量，直接加它的相反数即可。

### 2343

辅助引理　[`shift`](../../PhilosophyLean/FregeRussellBooks.lean#L11039)

同加 a 后有 a＋x≤a＋y，当且仅当原先有 x≤y。

~~~text
∀(a, x, y : S) . le(a + x, a + y) ↔ le(x, y)
~~~

**范围**　沿用同一非负增量。反向用到加法消去律。

### 2344

辅助引理　[`selfLe`](../../PhilosophyLean/FregeRussellBooks.lean#L11046)

每个有符号量都不大于自己。

~~~text
∀(x : S) . le(x, x)
~~~

**范围**　空段给出所需增量。这里谈宽序，严格比较下没有自反性。

### 2345

辅助引理　[`chain`](../../PhilosophyLean/FregeRussellBooks.lean#L11047)

若 x≤y、y≤z，则 x≤z。

~~~text
∀(x, y, z : S) . le(x, y) ⟶ le(y, z) ⟶ le(x, z)
~~~

**范围**　合并两段提供的增量，再把和送入 S。

### 2346

辅助引理　[`antisymm`](../../PhilosophyLean/FregeRussellBooks.lean#L11051)

若 x≤y 且 y≤x，则 x＝y。

~~~text
∀(x, y : S) . le(x, y) ⟶ le(y, x) ⟶ x = y
~~~

**范围**　两个非负增量合起来为零。先证明它们各自为零才能认同两端。

### 2347

辅助引理　[`comparable`](../../PhilosophyLean/FregeRussellBooks.lean#L11059)

对任意 x、y，有 x≤y 或 y≤x。

~~~text
∀(x, y : S) . le(x, y) ∨ le(y, x)
~~~

**范围**　看 y 减 x 落在非负段侧还是相反数侧。相等时两支可都成立。

### 2348

辅助引理　[`multPositive`](../../PhilosophyLean/FregeRussellBooks.lean#L11067)

两个非负量之积仍非负。

~~~text
∀(x, y : S) . le(0, x) ⟶ le(0, y) ⟶ le(0, x · y)
~~~

**范围**　这里的假设允许零，§173 说明由正类划定量域时另列零量。

### 2349

辅助引理　[`asInclusion`](../../PhilosophyLean/FregeRussellBooks.lean#L11073)

两个非负段嵌入后前者不大于后者，恰当前段每个正有理点都在后段内。

~~~text
∀(U, V : M) . le(inc(U), inc(V)) ↔ (∀(a : Pos) . has(U, a) ⟶ has(V, a))
~~~

**范围**　正向由和段收原段，反向用包含条件实际求出余段。

### 2350

推论　[`boundedUnion`](../../PhilosophyLean/FregeRussellBooks.lean#L11082)

一族非负段有给定的上界段时，存在一个段是它的上界且不大于其他任何上界。

~~~text
∀(P : M → Prop) (u : M) . (∀(X : M) . P(X) ⟶ le(inc(X), inc(u))) ⟶ (∃(L : M) . (∀(X : M) . P(X) ⟶ le(inc(X), inc(L))) ∧ (∀(Y : M) . (∀(X : M) . P(X) ⟶ le(inc(X), inc(Y))) ⟶ le(inc(L), inc(Y))))
~~~

**范围**　取并段。空族也有最小上界，即空段。要求上界段，使并段仍有界。转到全体有符号量时须另加族非空的条件。

## 两种乘积写法的第二坐标

[罗素第七章第 75–76 页。对照弗雷格《算术基础》§100 第 111 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=87>)

> their product is to be the couple

将两个有序对写作 (x,y) 与 (u,v)。罗素的乘积第二坐标是 xv＋uy，弗雷格同一位置印 xv＋yu。下式沿用罗素的写法。已证 S 的乘法可交换，因而在这组标量上两种写法相等。随后由这套运算求单位元与逆元。

### 2351

辅助引理　[`sumOpposite`](../../PhilosophyLean/FregeRussellBooks.lean#L12470)

两项之和的相反数等于两项各自取相反数再相加。

~~~text
∀(x, y : S) . −(x + y) = −x + −y
~~~

**范围**　作用于有符号标量 S。在计算第一坐标的减法时使用。

### 2352

辅助引理　[`negSecond`](../../PhilosophyLean/FregeRussellBooks.lean#L12477)

S 上若只使第二因子变号，结果等于把积变号。

~~~text
∀(x, y : S) . x · −y = −(x · y)
~~~

**范围**　通过乘法交换回到第一项变号的情形。

### 2353

辅助引理　[`rightSpread`](../../PhilosophyLean/FregeRussellBooks.lean#L12478)

在 S 上，和右乘一项等于各自右乘再相加。

~~~text
∀(x, y, z : S) . (x + y) · z = x · z + y · z
~~~

**范围**　这里的三个因子都属于 S。先前在 M 中的同一规律用于构造 S 的运算。

### 2354

概念与条件　[`scalarCoordinates`](../../PhilosophyLean/FregeRussellBooks.lean#L12483)

计算 (x,y) 乘 (u,v)，得到 (xu＋(−yv),xv＋uy)。

~~~text
∀(x, y, u, v : S) . pairProduct(rules, ⟨x, y⟩, ⟨u, v⟩) = ⟨x · u + −(y · v), x · v + u · y⟩
~~~

**范围**　式中加负项读出减法。两坐标的具体乘号都来自先前的标量解释。

### 2355

推论　[`complexComm`](../../PhilosophyLean/FregeRussellBooks.lean#L12493)

任意两个复坐标对相乘可以交换次序。

~~~text
∀(a, b : Complex) . pairProduct(rules, a, b) = pairProduct(rules, b, a)
~~~

**范围**　第一坐标用标量乘法的交换律，第二坐标还需调换两个加数的位置。

### 2356

推论　[`complexUnits`](../../PhilosophyLean/FregeRussellBooks.lean#L12507)

每个复坐标对右乘实一保持自身，右乘实零得到实零，实一与实零不同。

~~~text
∀(a : Complex) . pairProduct(rules, a, real(1)) = a ∧ pairProduct(rules, a, real(0)) = real(0) ∧ real(1) ≠ real(0)
~~~

**范围**　一与零各有第二坐标零。最后一条须用实轴嵌入不合并旧值。

### 2357

推论　[`complexGroup`](../../PhilosophyLean/FregeRussellBooks.lean#L12517)

有序对的加法满足结合律和交换律，实零为右单位，两坐标各自变号所得的数对是右加法逆元。

~~~text
∀(a, b, c : Complex) . pairSum(rules, pairSum(rules, a, b), c) = pairSum(rules, a, pairSum(rules, b, c)) ∧ pairSum(rules, a, b) = pairSum(rules, b, a) ∧ pairSum(rules, a, real(0)) = a ∧ pairSum(rules, a, ⟨−π₁(a), −π₂(a)⟩) = real(0)
~~~

**范围**　逐坐标使用段差的加法律，所得变号公式给出求相反数的方法。

### 2358

推论　[`allCoordinates`](../../PhilosophyLean/FregeRussellBooks.lean#L12542)

对每个复坐标对，都有一个能读出它的数名。

~~~text
∀(z : Complex) . ∃(n : Name) . denote(n) = z
~~~

**范围**　可用四个任意非负段作名字的参数。实部、虚部各取一对段作差，合起来就是所求的名字。
