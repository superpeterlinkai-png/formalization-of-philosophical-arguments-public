# 卡尔纳普　逐条核读

[著述与体系](../../systems/Carnap.md) · [总目](../README.md) · [数据](../readings/11-Carnap.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 逐级还原与翻译规则

[1928 年德文转写本 §§1–2，第 1–2 页，详论见 §35](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=13>)

> die Zurückführbarkeit ist also transitiv

卡尔纳普计划从少数概念出发，逐级构造各门科学的概念。§2 先以分数说明怎样将涉及一个对象的陈述逐句改写。§35 将还原的要求扩至命题函数，并为构造定义另列出通用翻译规则的要求。

### 3196

推论　[`reductionTransitive`](../../PhilosophyLean/LanguageConstruction.lean#L465)

若上层每式在中层都有逐赋值同真的译式，中层每式在基础层也有，就能为上层每式找到这样的基础层译式。

~~~text
∀(W, A, B, C : 𝒰) (high : Vocabulary(W, A)) (mid : Vocabulary(W, B)) (base : Vocabulary(W, C)) . ReducibleTo(high, mid) ⟶ ReducibleTo(mid, base) ⟶ ReducibleTo(high, base)
~~~

**范围**　译式依原式选定，在所有赋值下通用。这里用有限真值公式，给出统一构造规则的一种做法见 3206。

### 3197

概念与条件　[`scaledOrder`](../../PhilosophyLean/LanguageConstruction.lean#L1399)

对任意正整数 a、b、c、d，交叉乘积 ad 大于 cb，当且仅当对任意满足 bx＝dy 的正整数 x、y 都有 ax 大于 cy。

~~~text
∀(a, b, c, d : Pos) . val(c) · val(b) < val(a) · val(d) ↔ (∀(x, y : Pos) . val(b) · val(x) = val(d) · val(y) ⟶ val(c) · val(y) < val(a) · val(x))
~~~

**范围**　§2 的自然数从一开始。若 x、y 可以同时取零，右边的严格比较就会失败。

### 3198

推论　[`sectionTwo`](../../PhilosophyLean/LanguageConstruction.lean#L1412)

任取正整数 x、y，只要 7x＝5y 就有 3x 大于 2y。

~~~text
∀(x, y : Pos) . 7 · val(x) = 5 · val(y) ⟶ 2 · val(y) < 3 · val(x)
~~~

**范围**　3/7 大于 2/5 的这句译文已不含分数。书中随后谈实数的还原，所需构造更多。

## 共同起点与对象的种类

[§§4–5，第 4–6 页，对读 §§23–25](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=16>)

> ein einheitliches Gegenstandsgebiet

说一个国家能从心理过程构造出来，意味着相关陈述可以回译。国家存续中承担它的人会更替。§5 又以宽义的对象与概念相配，概念本身所对应的对象须和落在概念之下的各项分开。

### 3199

推论　[`commonBasis`](../../PhilosophyLean/LanguageConstruction.lean#L1599)

两套词汇各具备到同一基础的构造规则，则标明来源合在一起后，一切真值组合也能还原到这个基础。

~~~text
∀(W, A, B, C : 𝒰) (v : Vocabulary(W, A)) (u : Vocabulary(W, B)) (z : Vocabulary(W, C)) (d : Constitution(v, z)) (e : Constitution(u, z)) . ReducibleTo(joint(v, u), z)
~~~

**范围**　能混用两套现成原子。跨种类的新关系还得另给译法。

### 3200

推论　[`parallelReadings`](../../PhilosophyLean/LanguageConstruction.lean#L1605)

按给定对应从对象符号取得概念符号的赋值，与先按对应改写公式再赋值，逐式得出同一真假。

~~~text
∀(W, A, B : 𝒰) (objectOf : A → B) (v : Vocabulary(W, B)) (w : W) (p : Formula(A)) . eval(λ(a : A) . v(w, objectOf(a)), p) = eval(v(w), recode(objectOf, p))
~~~

**范围**　对应函数先给。卡尔纳普更进一步称概念与其对象同一，并交代这里略去论证。

## 年龄和年龄差

[§10，第 11–12 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=22>)

> a ist 20 Jahre alt und groß

从 a 二十岁、b 二十一岁可以推出 b 比 a 大一岁。§10 说从后一句推不回所给的年龄。§11 接着考察关系描述中可以只靠形式性质表示的结构。

### 3201

反例　[`ageGapLoss`](../../PhilosophyLean/LanguageConstruction.lean#L1611)

只留第二位比第一位大一岁这一项，无法回译第一位二十岁。

~~~text
¬ReducibleTo(λ(w : ℕ × ℕ) (x : 𝟙) . decide(π₁(w) = 20), λ(w : ℕ × ℕ) (x : 𝟙) . decide(π₂(w) = π₁(w) + 1))
~~~

**范围**　书中给二十与二十一。模型另取三十与三十一，比较项相同而待译句异真。

## 关系图中保存的规定

[§§11–12，第 13–15 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=24>)

> Gleichaltrigkeit

同龄是对称关系的例子。§11 用点表示参与关系的项，自环表示一项与自身有此关系，双箭头表示两项在两个方向上都有此关系。按 §12 的办法给点编号，便能从有序对清单重画这张图。

### 3467

辅助引理　[`symmetry_iff`](../../PhilosophyLean/Carnap.lean#L33)

给定两关系的同构，其中一个对称，当且仅当另一个也对称。

~~~text
∀(α : 𝒰[u]) (β : 𝒰[v]) (R : α → α → Prop) (S : β → β → Prop) (iso : RelationIso(R, S)) . IsSymmetric(R) ↔ IsSymmetric(S)
~~~

**范围**　两个方向借正反向的对应搬运，不限于书中同龄的例子。

### 3468

推论　[`renumberingField`](../../PhilosophyLean/Carnap.lean#L47)

若两关系同构，则一个点在原图中作过箭头的起点或终点，当且仅当像点在另一图中也作过起点或终点。

~~~text
∀(α : 𝒰[u]) (β : 𝒰[v]) (R : α → α → Prop) (S : β → β → Prop) (iso : RelationIso(R, S)) (x : α) . (∃(y : α) . R(x, y) ∨ R(y, x)) ↔ (∃(z : β) . S(forward(iso, x), z) ∨ S(z, forward(iso, x)))
~~~

**范围**　由第二张清单回查时，把箭头的另一端按逆对应送回去。这样可以只取实际参加关系的点。

## 没有站名的铁路图

[§§13–16，第 16–21 页。德文第一份 PDF 中第 18 页排在 PDF 第 36 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=28>)

> europäisch-asiatischen Bahnnetzes

从无名图的线路和接续认回站名。若遍查仍有两站分不开，书中建议再添道路网、电话网。§15 还要求经验上查明至少有一站符合，且只有一站符合。

### 3202

推论　[`designationFixed`](../../PhilosophyLean/LanguageConstruction.lean#L478)

若一个条件在同一关系的任意自同构下从原点传到像点，又唯一挑出甲，则这些自同构都把甲送回甲。

~~~text
∀(A : 𝒰) (R : A → A → Prop) (P : A → Prop) . (∀(i : RelationIso(R, R)) (x : A) . P(x) ⟶ P(forward(i, x))) ⟶ (∀(a : A) . Describes(P, a) ⟶ (∀(i : RelationIso(R, R)) . forward(i, a) = a))
~~~

**范围**　先假定不变性与唯一指认。证明交代它们对换名的约束。

### 3203

推论　[`mapAlignment`](../../PhilosophyLean/LanguageConstruction.lean#L1621)

若目标图每站都能由某个在自同构下保持的条件唯一挑出，则任意两种从第一图到目标图的同构逐站给出同一对应。

~~~text
∀(A, B : 𝒰) (R : A → A → Prop) (S : B → B → Prop) (i, j : RelationIso(R, S)) . (∀(b : B) . ∃(p : B → Prop) . Describes(p, b) ∧ (∀(k : RelationIso(S, S)) (y : B) . p(y) ⟶ p(forward(k, y)))) ⟶ (∀(a : A) . forward(i, a) = forward(j, a))
~~~

**范围**　两种对法都已给定。是否真有这样的对法与条件，要检查网络。

### 3204

反例　[`indistinguishablePair`](../../PhilosophyLean/LanguageConstruction.lean#L484)

两点之间只登记相等关系，凡在自同构下保持的条件都无法只挑出第一点。

~~~text
∀(P : 𝔹 → Prop) . (∀(i : RelationIso(Eq, Eq)) (x : 𝔹) . P(x) ⟶ P(forward(i, x))) ⟶ ¬Describes(P, false)
~~~

**范围**　交换两点仍保存关系。此例限于没有另加线路的图。

## 从笔迹追到动作和表达

[§19，第 24 页，对读 §§20–21、24](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=34>)

> Bewegungen der Hand beim Schreiben

纸上的线条、执笔的动作、动作所表达的心理过程在书中分占不同的位置。另有由字样「罗马」到一座城市的指称关系。卡尔纳普说明从笔迹作推断要靠动作留下的形态特征。

### 3205

推论　[`viaUnique`](../../PhilosophyLean/LanguageConstruction.lean#L500)

若前一关系和后一关系对各自的起项都至多给出一个终项，借中间项接成的关系也至多给出一个终项。

~~~text
∀(A, B, C : 𝒰) (r : A → B → Prop) (s : B → C → Prop) . SingleValued(r) ⟶ SingleValued(s) ⟶ SingleValued(Via(r, s))
~~~

**范围**　两处单值性是假设。关系合成本身不保证笔迹能唯一显出心情，也未要求处处有对应。

## 用于整句的构造定义

[§35，第 46–48 页，对读 §§26–27、38](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=58>)

> eine Übersetzungsregel

严格规定还原时，范围延至留有空位的命题函数。译前译后须在各个可许的填法上同真同假。基础项可以继续出现，译文要消去的是正在构造的那一项。

### 3206

推论　[`translationSound`](../../PhilosophyLean/LanguageConstruction.lean#L519)

给每个上层原子一条在所有赋值下正确的基础层译法，照原来的联结方式逐项替换，可在每个赋值下保全整式的值。

~~~text
∀(W, A, B : 𝒰) (high : Vocabulary(W, A)) (low : Vocabulary(W, B)) (c : Constitution(high, low)) (p : Formula(A)) (w : W) . eval(high(w), p) = eval(low(w), replaceAtoms(rule(c), p))
~~~

**范围**　对原子、否定、析取与联合否定生成的公式归纳。规则的逐原子正确性由构造资料保证。

### 3469

推论　[`yieldsReduction`](../../PhilosophyLean/LanguageConstruction.lean#L524)

已有这套逐原子构造规则，就满足每个上层公式各有同值译式的要求。

~~~text
∀(W, A, B : 𝒰) (high : Vocabulary(W, A)) (low : Vocabulary(W, B)) (c : Constitution(high, low)) . ReducibleTo(high, low)
~~~

**范围**　用同一规则为每式产出译式，许可的构式同 3206。

## 命题函数的可许变元值

[§§28–31，第 37–42 页，补类见 §33 第 44 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=49>)

> ein zulässiges Argument

把汉堡填进「……是德国的一座城市」得真，巴黎得假。照 §29 的规定，月亮不能填这个空位。§30 以「感激的」形容人、眼神和信件，说明同一字样可以用于不同的命题函数。

### 3207

概念与条件　[`relativeComplement`](../../PhilosophyLean/LanguageConstruction.lean#L2156)

代入某项得到真或得到假，当且仅当这项是准许的变元值。

~~~text
∀(A, I : 𝒰) (f : I → A → Option(𝔹)) (i : I) (a : A) . f(i, a) = some(true) ∨ f(i, a) = some(false) ↔ accepts(f, i, a)
~~~

**范围**　类与补类合起来覆盖可代入的域。无读数指这次代入不成有义句。

**相关校读证明**　[ExtensionSigns.sphere](../companion/ExtensionSigns.md#s6) · [ExtensionSigns.outside](../companion/ExtensionSigns.md#s7)

### 3208

推论　[`typedSpheres`](../../PhilosophyLean/LanguageConstruction.lean#L2166)

若能填入恰由位置和对象同型决定，有一处都能填的两对象就处处同进退，与它们分别同域的对象也全相同。

~~~text
∀(A, B, I : 𝒰) (f : I → A → Option(𝔹)) (slot : I → B) (kind : A → B) . (∀(i : I) (a : A) . accepts(f, i, a) ↔ slot(i) = kind(a)) ⟶ (∀(a, b : A) . related(f, a, b) ⟶ (∀(j : I) . accepts(f, j, a) ↔ accepts(f, j, b)) ∧ (∀(c : A) . related(f, a, c) ↔ related(f, b, c)))
~~~

**范围**　每项和每个位置各有唯一类型。§29 提及类型论，模型把这里用到的约束具体写出。

### 3209

反例　[`nontransitive`](../../PhilosophyLean/LanguageConstruction.lean#L2183)

中项可填两个位置，左右两项各只可填一个不同位置。前两项与后两项分别共用过位置，首尾却没有。

~~~text
related(overlap, some(false), none) ∧ related(overlap, none, some(true)) ∧ ¬related(overlap, some(false), some(true))
~~~

**范围**　这个重叠表撤去了上条的类型条件，提示 §30 所论同词多义的影响。

## 同外延的命题函数与外延记号的消去

[§§32–33，第 42–44 页，参看 §§35、40、43–45](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=54>)

> nennen wir „Extensionszeichen“

两个命题函数恰由相同的变元值满足，就可配给同一外延记号。卡尔纳普要求为要用到的每种句式说明怎样把记号消去。表示包含的句子改写为一般蕴涵，由同外延的另一命题函数代入也不影响它。下一节的「人」和「无羽的两足动物」以同外延为例设。以下先检查换用时的真值，再以正整数对给出的分数关系检验同一条件。

### 3210

概念与条件　[`throughMeaning`](../../PhilosophyLean/LanguageConstruction.lean#L2191)

给定映射 sense，把 A 中的 x 配给 B 中的一个值。存在 B 上的谓词 Q，使每个 P(x) 都与 Q(sense(x)) 等值，当且仅当凡映射值相同的 x 和 y，P(x) 与 P(y) 都同真同假。

~~~text
∀(A, B : 𝒰) (sense : A → B) (P : A → Prop) . (∃(Q : B → Prop) . ∀(x : A) . P(x) ↔ Q(sense(x))) ↔ (∀(x, y : A) . sense(x) = sense(y) ⟶ (P(x) ↔ P(y)))
~~~

**范围**　sense 是任意映射的参数名。下一条用它把代表对映到分数关系。这一步可取「有此映射值的某项满足 P」作谓词，尚未给出基础语言中消去记号的译式。

**相关校读证明**　[ExtensionSigns.membership](../companion/ExtensionSigns.md#s1) · [ExtensionSigns.general](../companion/ExtensionSigns.md#s2) · [ExtensionSigns.invariant](../companion/ExtensionSigns.md#s3) · [ExtensionSigns.exactCondition](../companion/ExtensionSigns.md#s4) · [ExtensionSigns.reflexive](../companion/ExtensionSigns.md#s5) · [ExtensionSigns.threeVersions](../companion/ExtensionSigns.md#s8) · [ExtensionSigns.threeReadings](../companion/ExtensionSigns.md#s9) · [ExtensionSigns.different](../companion/ExtensionSigns.md#s10) · [ExtensionSigns.separateChoices](../companion/ExtensionSigns.md#s11) · [ExtensionSigns.twoPlaces](../companion/ExtensionSigns.md#s12)

### 3211

概念与条件　[`fractionContext`](../../PhilosophyLean/LanguageConstruction.lean#L2205)

对正整数对的判断能只凭它所给的分数关系决定，当且仅当交叉乘积相等的代表对在这判断中可以互换。

~~~text
∀(P : Rep → Prop) . (∃(Q : G → Prop) . ∀(r : Rep) . P(r) ↔ Q(denote(r))) ↔ (∀(a, b, c, d : Pos) . val(a) · val(d) = val(c) · val(b) ⟶ (P(⟨a, b⟩) ↔ P(⟨c, d⟩)))
~~~

**范围**　用的是任意关系谓词，须有额外句法说明才能写成限定语言的表达式。

### 3212

反例　[`numeratorExposed`](../../PhilosophyLean/LanguageConstruction.lean#L2219)

没有对关系本身的判断能逐一认出代表对的首项等于二。

~~~text
¬(∃(Q : G → Prop) . ∀(r : Rep) . val(π₁(r)) = 2 ↔ Q(denote(r)))
~~~

**范围**　二与七、四与十四给同一关系，首项却不同。「分子等于二」在这里讲的是写法。

## 以正整数对上的关系表示分数

[§40，第 55 页，回看 §35 第 47 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=66>)

> 3x = 2y

§35 举七分之二，要求给出一般改写办法。§40 实际写的是三分之二。令 a/b 表示满足 bx＝ay 的正整数对 x、y 所成的关系，就能检验不同写法是否还落在同一外延上。

### 3489

辅助引理　[`graphTransfer`](../../PhilosophyLean/LanguageConstruction.lean#L1422)

若 ad＝cb，每一满足 bx＝ay 的正整数对也满足 dx＝cy。

~~~text
∀(a, b, c, d, x, y : Pos) . val(a) · val(d) = val(c) · val(b) ⟶ graph(a, b, x, y) ⟶ graph(c, d, x, y)
~~~

**范围**　把等式乘进原关系再消去正因子。单次只推一个包含方向。

### 3213

概念与条件　[`graphEquality`](../../PhilosophyLean/LanguageConstruction.lean#L1433)

两关系在一切正整数对上同真同假，当且仅当 ad＝cb。

~~~text
∀(a, b, c, d : Pos) . (∀(x, y : Pos) . graph(a, b, x, y) ↔ graph(c, d, x, y)) ↔ val(a) · val(d) = val(c) · val(b)
~~~

**范围**　反推时把第一组代表 a、b 自己填入两个关系。

### 3214

例证　[`twoSevenths`](../../PhilosophyLean/LanguageConstruction.lean#L1578)

对两个任意项 s、t，检验是否属于 2/7 所给关系的原子句，回译后正是 7s＝2t。

~~~text
∀(s, t : Term) . back(matrix(atom(atPair(num(Subtype.mk(2, of_decide_eq_true(Eq.refl(true)))), num(Subtype.mk(7, of_decide_eq_true(Eq.refl(true)))), s, t)))) = matrix(atom(eq(mul(num(Subtype.mk(7, of_decide_eq_true(Eq.refl(true)))), s), mul(num(Subtype.mk(2, of_decide_eq_true(Eq.refl(true)))), t))))
~~~

**范围**　这里证明两种写出的句式相同，代入后的真值另由 3490 核查。

### 3215

概念与条件　[`allFractions`](../../PhilosophyLean/LanguageConstruction.lean#L1564)

对每个形如正整数比的关系均成立，等价于对任意两正整数所给的关系均成立。

~~~text
∀(P : (Pos → Pos → Prop) → Prop) . (∀(g : Pos → Pos → Prop) . fractionGraph(g) ⟶ P(g)) ↔ (∀(a, b : Pos) . P(graph(a, b)))
~~~

**范围**　分数的范围在这里正由能这样表示的关系规定。重复表示容许保留。

### 3216

推论　[`representativeIndependent`](../../PhilosophyLean/LanguageConstruction.lean#L1571)

若 ad＝cb，则任意取关系为参数的谓词，在 a/b、c/d 两个表示下同真同假。

~~~text
∀(a, b, c, d : Pos) . val(a) · val(d) = val(c) · val(b) ⟶ (∀(P : (Pos → Pos → Prop) → Prop) . P(graph(a, b)) ↔ P(graph(c, d)))
~~~

**范围**　以关系作论元才能直接用外延相等替换，代表对的第一项不是这种论元。

## 从分数原子句到带量词的语句

[§35，第 47 页，参照 §§2、40](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=58>)

> zu jeder Aussagefunktion

取可逐个列出的构式来落实「每个」。从分数关系的应用、相等和比较，进到真值联结，再让正整数变元受量词约束。末一项为自由变元的任意取值都保留译前译后的符合条件。

### 3490

辅助引理　[`atomProof`](../../PhilosophyLean/LanguageConstruction.lean#L1487)

无论正整数怎样赋值，混合语言的原子条件成立，当且仅当消去分数记号后基本算术检验为真。

~~~text
∀(w : Env) (p : Mixed) . meaning(w, p) ↔ base(w, eraseAtom(p)) = true
~~~

**范围**　原有等式和小于式原样保留。关系应用、同一与比较分别改写。

### 3491

推论　[`fullMatrix`](../../PhilosophyLean/LanguageConstruction.lean#L1511)

在这一算术片段里，每个混合原子组成的真值公式都有纯基本原子组成的公式在一切赋值下同真。

~~~text
ReducibleTo(high, base)
~~~

**范围**　按统一的原子译法替换。这里只看量词以内的真值组合。

### 3217

推论　[`exhaustive`](../../PhilosophyLean/LanguageConstruction.lean#L1537)

对由上述组合再加正整数全称量词得到的每句，在任意赋值下，上层满足原句当且仅当下层满足回译句。

~~~text
∀(p : Sentence(Mixed)) (w : Env) . satisfies(high, w, p) ↔ satisfies(base, w, back(p))
~~~

**范围**　归纳范围由语法列全。分数量词另见 3229。

## 「只有一和自己」的读法

[§39，第 53 页，参看 §35 第 47 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=64>)

> x hat nur 1 und x als Teiler

素数用来说明怎样从「x 是素数」这样的句式给出使用定义。若把其中的「只有」译作排除所有别的正因数，还要核对一和自身能否重合。

### 3218

例证　[`onePasses`](../../PhilosophyLean/LanguageConstruction.lean#L1552)

有正整数满足上述排除条件，却不满足「大于一且满足该条件」。

~~~text
∃(n : Pos) . divisorClause(n) ∧ ¬(1 < val(n) ∧ divisorClause(n))
~~~

**范围**　取一。只在把原句读成全称限制时才有这个落差。

### 3219

概念与条件　[`exactRepair`](../../PhilosophyLean/LanguageConstruction.lean#L1650)

正整数恰有两个不同正因数，等价于它大于一且每个正因数只可能是一或自身。

~~~text
∀(n : Pos) . twoDivisors(n) ↔ 1 < val(n) ∧ divisorClause(n)
~~~

**范围**　用到一与自身总是因数。二者有别把自然语句可能暗含的数目要求写了出来。

### 3220

推论　[`onlyException`](../../PhilosophyLean/LanguageConstruction.lean#L1673)

满足排除条件却没有恰好两个不同正因数，当且仅当这正整数就是一。

~~~text
∀(n : Pos) . divisorClause(n) ∧ ¬twoDivisors(n) ↔ val(n) = 1
~~~

**范围**　范围沿用 §2 的正整数，例外只此一个。

## 把分数关系串起来

[§34，第 46 页，配合 §40 第 55 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=57>)

> „Verkettung“ (oder „Relationsprodukt“)

§34 的关系积要求有一个前后接得上的中项。拿它试算 §40 的正分数，若中项只能填正整数，就可能断在半途。下面是项目对书中例子的延伸。

### 3221

反例　[`missingMiddle`](../../PhilosophyLean/LanguageConstruction.lean#L2231)

把 2/1 与 1/2 的分子、分母各自相乘，所得关系收进一与一。直接合成原来两关系却收不进。

~~~text
[a : Pos ≔ Subtype.mk(1, of_decide_eq_true(Eq.refl(true)))] [b : Pos ≔ Subtype.mk(2, of_decide_eq_true(Eq.refl(true)))] graph(times(b, a), times(a, b), a, a) ∧ ¬Via(graph(b, a), graph(a, b), a, a)
~~~

**范围**　第一步就得为一等于二乘中项找到正整数解。

### 3222

推论　[`productGraph`](../../PhilosophyLean/LanguageConstruction.lean#L2244)

允许先把两端同乘某个正整数再找中项，则 a/b 与 c/d 这样合成的关系正是 ac/bd 所给的关系。

~~~text
∀(a, b, c, d : Pos) . product(graph(a, b), graph(c, d)) = graph(times(a, c), times(b, d))
~~~

**范围**　放大倍数可随所查端点选。由乘积关系回证时可取 a 作倍数。

### 3223

推论　[`inverseGraph`](../../PhilosophyLean/LanguageConstruction.lean#L2267)

对调 a/b 关系中两个位置恰得 b/a 的关系。

~~~text
∀(a, b : Pos) . converse(graph(a, b)) = graph(b, a)
~~~

**范围**　分子也规定为正，才能直接放到分母位置。

## 在复合项里逐层消去分数

[§§35、38–40，第 47、51–55 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=66>)

> Relationen zwischen natürlichen Zahlen

比起只核一个分数的定义，翻译更长的句子还须交代算术运算如何嵌入，正整数对换一种写法后哪些判断保持。这里暂只添入乘积和倒数。

### 3224

推论　[`compileExpr`](../../PhilosophyLean/LanguageConstruction.lean#L2294)

任给正整数赋值及各变元的代表项对，先把项对读为关系再逐层取倒数、乘积，和先算项对再读成关系，结果相同。

~~~text
∀(w : Env) (r : Terms) (e : Expr) . meaningOf(λ(i : ℕ) . read(w, r(i)), e) = read(w, translate(r, e))
~~~

**范围**　乘法沿用 3222 的放大规则。归纳按表达式各层进行。

### 3225

推论　[`translateApplication`](../../PhilosophyLean/LanguageConstruction.lean#L2307)

把这样得到的分数项应用于两个正整数项，成立当且仅当消去分数后的乘法等式为真。

~~~text
∀(w : Env) (r : Terms) (e : Expr) (x, y : Term) . meaningOf(λ(i : ℕ) . read(w, r(i)), e, value(w, x), value(w, y)) ↔ base(w, eraseAtom(applied(r, e, x, y))) = true
~~~

**范围**　整项先变成一对，最后一步仍用 3490 的原子译法。

### 3226

推论　[`substituteRepresentatives`](../../PhilosophyLean/LanguageConstruction.lean#L2313)

在同一赋值下，若两组输入的对应代表对交叉乘积都相等，任意复合项的关系经任意关系谓词检验都同真同假。

~~~text
∀(w : Env) (r, t : Terms) . (∀(i : ℕ) . val(value(w, π₁(r(i)))) · val(value(w, π₂(t(i)))) = val(value(w, π₁(t(i)))) · val(value(w, π₂(r(i))))) ⟶ (∀(e : Expr) (Q : G → Prop) . Q(read(w, translate(r, e))) ↔ Q(read(w, translate(t, e))))
~~~

**范围**　这里只说明换代表保持结果，无须声称每个高阶谓词已有基础语言译法。

## 连分数变元一起改写

[§35，第 47 页，参照 §§2、40](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=58>)

> des Bruches 2/7

若要改写的是「每一个分数」或「有某个分数」，得逐一保证遍历范围、量词先后和自由变元的位置。先利用正分数关系给加法与比较找规则，再检验量化后的语句。这一层的正整数语言已加上加法。

### 3227

推论　[`sumRule`](../../PhilosophyLean/LanguageConstruction.lean#L4091)

把待验的一对同倍放大，让放大后的分母为两关系共用，放大后的分子为所得两分子之和。取遍这样的对，正得 (ad＋cb)/(bd) 的关系。

~~~text
∀(a, b, c, d : Pos) . sumGraph(graph(a, b), graph(c, d)) = graph(plus(times(a, d), times(c, b)), times(b, d))
~~~

**范围**　存在合适倍数就够。把放大省掉会限制可用的公分母。

### 3499

概念与条件　[`largerGraph`](../../PhilosophyLean/LanguageConstruction.lean#L4117)

能找一个共同分母使 a/b 所给分子大于 c/d 所给分子，当且仅当 ad 大于 cb。

~~~text
∀(a, b, c, d : Pos) . larger(graph(a, b), graph(c, d)) ↔ val(c) · val(b) < val(a) · val(d)
~~~

**范围**　这里要求存在一个，3197 要求每个。交叉相乘让两种检验有了共同判据。

### 3228

推论　[`pairMeaning`](../../PhilosophyLean/LanguageConstruction.lean#L4171)

按正整数对解释自由分数变元后，任意分数项所给关系等于分别算出新分子、分母再组成的关系。

~~~text
∀(w, u : Env) (p : FractionTerm) . evaluate(w, graphs(u), p) = graph(number(w, u, π₁(pair(p))), number(w, u, π₂(pair(p))))
~~~

**范围**　项准许嵌套加法、乘法、倒数，也能直接引入整数项之比。

### 3500

辅助引理　[`enterPair`](../../PhilosophyLean/LanguageConstruction.lean#L4230)

在旧赋值前先放分母再放分子，按相邻两项读成关系，恰等于先读旧表再在头部放新关系。

~~~text
∀(u : Env) (a, b : Pos) . graphs(push(a, push(b, u))) = enter(graph(a, b), graphs(u))
~~~

**范围**　旧的各对都后移两格，原来那列正整数变元另行保留。

### 3501

辅助引理　[`applicationStep`](../../PhilosophyLean/LanguageConstruction.lean#L4238)

两个正整数项在任意分数项给出的关系中相配，当且仅当相应的下层交叉乘积等式成立。

~~~text
∀(w, u : Env) (p : FractionTerm) (x, y : Term) . highTruth(w, graphs(u), app(p, x, y)) ↔ lowTruth(w, u, lower(app(p, x, y)))
~~~

**范围**　连接 3228 与既有的单次应用译法。

### 3229

推论　[`eliminateFractionQuantifiers`](../../PhilosophyLean/LanguageConstruction.lean#L4249)

在这套句法中，逐一把全称或存在分数量词换成同种的两个正整数量词，改写所得句子与原句在相应赋值下同真。

~~~text
∀(p : High) (w, u : Env) . highTruth(w, graphs(u), p) ↔ lowTruth(w, u, lower(p))
~~~

**范围**　外层绑定分母，内层绑定分子。量化的关系只取正分数关系，另有正整数全称量词和真值联结。

### 3230

推论　[`quantifiedSubstitution`](../../PhilosophyLean/LanguageConstruction.lean#L4283)

若两张赋值表每对代表的交叉乘积相等，原正整数赋值不变，则任一回译式在两表下同真同假。

~~~text
∀(p : High) (w, u, t : Env) . (∀(i : ℕ) . val(u(i · 2)) · val(t(i · 2 + 1)) = val(t(i · 2)) · val(u(i · 2 + 1))) ⟶ (lowTruth(w, u, lower(p)) ↔ lowTruth(w, t, lower(p)))
~~~

**范围**　自由分数可改写，原句内部已绑定的分数仍按自己的量词遍历。

## 「人」的三种表达及其在句中的用法

[§§43–45，第 59、61–63 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=73>)

> x homo est, 3) x ist ein vernünftiges Tier

§43 把「人都有死」放进信念报告中，讨论同外延的词在此处的替换。§45 给出「x ist ein Mensch」「x homo est」「x ist ein vernünftiges Tier」，前两项同义，三项按例设同外延。此处的信念报告是相信有东西满足第一个条件。另有关于字母数的判断和关于满足条件者都有死的一般蕴涵。

### 3231

推论　[`beliefBySense`](../../PhilosophyLean/LanguageConstruction.lean#L2324)

德语与拉丁语表达同义。「有理性的动物」与前者同外延而异义。凡由意义决定的信念报告，在德语和拉丁语表达上同真同假。其中可以有一种对第一项真，对第三项假，无法只凭外延判断。

~~~text
∀(A, B, E : 𝒰) (sense : A → B) (extension : A → E) (german, latin, rational : A) . sense(german) = sense(latin) ⟶ sense(german) ≠ sense(rational) ⟶ extension(german) = extension(rational) ⟶ (∀(believes : B → Prop) . (believes(sense(german)) ↔ believes(sense(latin)))) ∧ (∃(believes : B → Prop) . believes(sense(german)) ∧ ¬believes(sense(rational)) ∧ ¬(∃(q : E → Prop) . ∀(i : A) . believes(sense(i)) ↔ q(extension(i))))
~~~

**范围**　§45 的报告说相信有东西满足该条件。式中同外延的前提只涉及两项德语表达。拉丁语与第一项同外延是原例背景。证明取一个能区分两种意义的谓词表示可能的相信方式，书中未指定说话者实际持有哪些信念。

### 3232

推论　[`humanMatrices`](../../PhilosophyLean/LanguageConstruction.lean#L2882)

两个谓词逐项同外延时，无论问满足者是否都有死，还是问是否有满足者，替换前后各自同真。

~~~text
∀(A, E : 𝒰) (human : A → E → Prop) (mortal : E → Prop) (i, j : A) . (∀(x : E) . human(i, x) ↔ human(j, x)) ⟶ ((∀(x : E) . human(i, x) ⟶ mortal(x)) ↔ (∀(x : E) . human(j, x) ⟶ mortal(x))) ∧ ((∃(x : E) . human(i, x)) ↔ (∃(x : E) . human(j, x)))
~~~

**范围**　核的是被相信的两种语句，尚未把相信这个动作加进去。

### 3233

例证　[`lettersOfPredicate`](../../PhilosophyLean/LanguageConstruction.lean#L2895)

按书中三种表达的次序，字母数分别为十三、八、二十三。

~~~text
letters(germanHuman) = 13 ∧ letters(latinHuman) = 8 ∧ letters(rationalAnimal) = 23
~~~

**范围**　§45 明写第一项的十三个字母。另两项照同样办法计入 x，略去空格和引号。「由十三个字母组成」只说第一串字样。

## 把每项的基本事态译出来

[§§46–48，第 64–67 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=78>)

> Wärmegleichgewicht

科学著作往往用日常文字，卡尔纳普先换用事态和条件来表述还原要求。以热平衡为例，两个物体若直接接触，或借别的物体间接接触，看有无升温或降温。

### 3234

概念与条件　[`elementaryCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L2902)

把新旧词汇合在一起的任一真值公式都能译成在每种给定情形下同值的旧公式，当且仅当每个新原子各有一个旧公式，在两套词汇按同一情形给出的赋值下总与之同真同假。

~~~text
∀(W, A, B : 𝒰) (v : Vocabulary(W, A)) (u : Vocabulary(W, B)) . ReducibleTo(joint(v, u), u) ↔ (∀(a : A) . ∃(q : Formula(B)) . ∀(w : W) . v(w, a) = true ↔ eval(u(w), q) = true)
~~~

**范围**　由逐项存在转向一套同时选定的规则，证明调用经典选择。它没有提供寻找译式的算法。

### 3235

概念与条件　[`equilibriumTest`](../../PhilosophyLean/LanguageConstruction.lean#L2929)

两种接触各查升温与降温，所写的合并否定式为真，当且仅当四个条件全假。

~~~text
∀(E : 𝒰) (u : (E × E) × (𝔹 × 𝔹) → 𝔹) (p : E × E) . eval(u, equilibriumRule(p)) = true ↔ (∀(i, j : 𝔹) . u(⟨p, ⟨i, j⟩⟩) = false)
~~~

**范围**　四项说的是若接触会有何变化。没有实际接触过，单凭这一点还不能填上四个假。

## 气压表与认识的先后

[§49，第 67–69 页，参照 §§53–54](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=78>)

> hohem Luftdruck und hohem Barometerstand

在书中的例子里，气压高和表读数高互为条件。通常凭先看到的读数认出气压。§49 随后提到艺术风格可以直观认出，仍须有可能回到可理性检验的标志。

### 3236

推论　[`instrumentPriority`](../../PhilosophyLean/LanguageConstruction.lean#L2948)

假定表读数高与气压高处处互推，且通常先知读数。读数因而是气压的标志。高气压仍足以推出读数高，却不满足反过来作标志的要求。

~~~text
∀(W : 𝒰) (s, p : W → Prop) (i, j : ℕ) . (∀(w : W) . s(w) ↔ p(w)) ⟶ i < j ⟶ mark(s, p, i, j) ∧ (∀(w : W) . p(w) ⟶ s(w)) ∧ ¬mark(p, s, j, i)
~~~

**范围**　自然数只表认识的先后。仪器可靠性由前提给出。

### 3492

辅助引理　[`signTest`](../../PhilosophyLean/LanguageConstruction.lean#L2960)

有限标志表作析取得真，当且仅当表中至少一项为真。

~~~text
∀(B : 𝒰) (b : B) (v : B → 𝔹) (signs : List(B)) . eval(v, someSign(b, signs)) = true ↔ (∃(i : B) . i ∈ signs ∧ v(i) = true)
~~~

**范围**　给空表留一个自相矛盾的式子，故空表从不报真。

### 3237

概念与条件　[`perfectExactlyWhenCovered`](../../PhilosophyLean/LanguageConstruction.lean#L2966)

若有限表中每项各自足以判定目标，合用析取能给充要条件，当且仅当目标每次出现都至少有一项报真。

~~~text
∀(W, B : 𝒰) (b : B) (u : Vocabulary(W, B)) (p : W → Prop) (signs : List(B)) . (∀(w : W) (i : B) . i ∈ signs ⟶ u(w, i) = true ⟶ p(w)) ⟶ ((∀(w : W) . p(w) ↔ eval(u(w), someSign(b, signs)) = true) ↔ (∀(w : W) . p(w) ⟶ (∃(i : B) . i ∈ signs ∧ u(w, i) = true)))
~~~

**范围**　单项可靠防止误收，合在一起还得不遗漏。此处只取组合标志的一种办法。

### 3238

反例　[`noFinitePerfectSign`](../../PhilosophyLean/LanguageConstruction.lean#L2978)

给自然数逐一编号的标志，任意一项有就算符合。没有一个有限真值公式能在所有记录上判定这个条件。

~~~text
¬(∃(q : Formula(ℕ)) . ∀(w : ℕ → 𝔹) . (∃(i : ℕ) . w(i) = true) ↔ eval(w, q) = true)
~~~

**范围**　只改一个公式没读到的远项，目标跟着变，公式却不变。

### 3239

推论　[`quantifiedPerfectSign`](../../PhilosophyLean/LanguageConstruction.lean#L2991)

准许对这些编号量化，「并非每一项都没有」就等于「至少有一项」。

~~~text
∀(v : ℕ → 𝔹) . holds(v, neg(every(λ(i : ℕ) . neg(matrix(atom(i)))))) ↔ (∃(i : ℕ) . v(i) = true)
~~~

**范围**　由否定全无得存在用到经典逻辑。能统一指称这些标志是这步的语言条件。

## 认出一条眼镜蛇

[§§49–51，第 69–71 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=80>)

> Figur einer gebrochenen Brille

§49 指头后折断的眼镜状纹，§50 简写成眼镜纹。卡尔纳普用这例子说，把认出蛇的句子按定义换写，原来有认识价值的话可以变得平常。模型暂把两种说法合为一个鉴别标志。

### 3240

例证　[`cobraTranslation`](../../PhilosophyLean/LanguageConstruction.lean#L3002)

将「有眼镜纹则是眼镜蛇」中两个原子都译成有眼镜纹。两原子同值时，翻译保真。放宽赋值范围后，原句有假例，译句仍恒真。

~~~text
[claim : Formula(𝔹) ≔ disj(neg(atom(false)), atom(true))] [tr : 𝔹 → Formula(𝔹) ≔ λ(x : 𝔹) . atom(false)] (∀(u : 𝔹 → 𝔹) . u(false) = u(true) ⟶ eval(u, claim) = eval(u, replaceAtoms(tr, claim))) ∧ (∃(u : 𝔹 → 𝔹) . eval(u, claim) = false) ∧ (∀(u : 𝔹 → 𝔹) . eval(u, replaceAtoms(tr, claim)) = true)
~~~

**范围**　§49 和 §50 的眼镜纹在此合成一个标志。条件句是模型对原例的改写。

## 以身体表现构造他人的愤怒

[§§52–53，第 71–73 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=82>)

> „Zorn des Menschen A“ heißt

§52 试以身体变化及在一定刺激下作出相应反应的倾向来定义他人的愤怒。卡尔纳普用 F 指这个心理过程，用 K 指反应表现，所据是涉及 F 的科学陈述可以保留逻辑值地改写成涉及 K 的陈述。

### 3241

推论　[`angerTranslations`](../../PhilosophyLean/LanguageConstruction.lean#L3018)

若上层每个公式都有保真的下层译式，下层各原子取值一致的两种情形在所有上层公式上就都一致。

~~~text
∀(W, A, B : 𝒰) (v : Vocabulary(W, A)) (u : Vocabulary(W, B)) . ReducibleTo(v, u) ⟶ (∀(x, y : W) . (∀(i : B) . u(x, i) = u(y, i)) ⟶ (∀(p : Formula(A)) . eval(v(x), p) = eval(v(y), p)))
~~~

**范围**　§52 把身体反应及反应倾向用于定义他人的愤怒。此处假定关于愤怒的整句均可回译，逐句通过同一译式比较其真值。

### 3242

推论　[`obstruction`](../../PhilosophyLean/LanguageConstruction.lean#L536)

若基础各项在两种情形下取值相同，而某个上层原子取值不同，整个上层词汇就不能在所取基础上回译。

~~~text
∀(W, A, B : 𝒰) (high : Vocabulary(W, A)) (low : Vocabulary(W, B)) (u, v : W) . (∀(b : B) . low(u, b) = low(v, b)) ⟶ (∀(a : A) . high(u, a) ≠ high(v, a) ⟶ ¬ReducibleTo(high, low))
~~~

**范围**　这是保真翻译的必要条件。§52 对关于愤怒的科学陈述采用可回译的前提。

## 宗教的显现与文献

[§§54–56，第 74–77 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=86>)

> Schriften, Bildwerken, Bauwerken

以一族人的宗教为例，§55 列出个人的观念、情感、思想和意愿，也提到文字、造像和建筑。物要成为文献，须经个人的制作或改作。卡尔纳普把其中的心理过程算作这个精神对象的显现，进而主张可将精神对象还原到这些显现。

### 3243

推论　[`documentedManifestation`](../../PhilosophyLean/LanguageConstruction.lean#L3025)

若精神对象的每件文献都有制作或改作它的活动，且对象在这项活动中显现，那么凡有文献的精神对象就有显现于其中的心理过程。

~~~text
∀(A, B, E : 𝒰) (documents : A → B → Prop) (produces : E → B → Prop) (manifest : A → E → Prop) . (∀(a : A) (d : B) . documents(a, d) ⟶ (∃(e : E) . produces(e, d) ∧ manifest(a, e))) ⟶ (∀(a : A) . (∃(d : B) . documents(a, d)) ⟶ (∃(e : E) . manifest(a, e)))
~~~

**范围**　§55 由书写、雕塑或建筑成为文献时的活动，说明文献须经由显现才形成。3244 另写出把相关陈述还原到心理层所用的翻译条件。

### 3244

推论　[`removeDocuments`](../../PhilosophyLean/LanguageConstruction.lean#L3035)

若精神对象的陈述能由心理与文献两类词项共同构造，且所用文献词项也各有心理层构造规则，则能还原到心理层。

~~~text
∀(W, A, B, E : 𝒰) (g : Vocabulary(W, A)) (mind : Vocabulary(W, B)) (docs : Vocabulary(W, E)) (explain : Constitution(g, joint(mind, docs))) (recode : Constitution(docs, mind)) . ReducibleTo(g, mind)
~~~

**范围**　须满足第二套翻译条件。没有把宗教、国家等解释成心理过程的总和。

## 选择构造体系的基础

[§§57–60，第 77–82 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=89>)

> „Parallelvorgang“ im Gehirn

卡尔纳普假定每个心理过程都有相应的脑过程，每个心理性质也都对应一个确定的脑过程性质。他据此推出原则上的可还原性，又说明心物对应问题尚未解决，当时还给不出翻译的通则。追到认识顺序时，他人的心理还要经由身体活动来识别。§60 由此缩小了草图所用的心理基础。

### 3245

概念与条件　[`brainCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L3042)

给定从心理状态到脑状态的函数，每个心理性质都有通过这函数可读出的脑状态谓词，当且仅当函数为单射。

~~~text
∀(A, B : 𝒰) (f : A → B) . (∀(P : A → Prop) . ∃(Q : B → Prop) . ∀(x : A) . P(x) ↔ Q(f(x))) ↔ (∀(x, y : A) . f(x) = f(y) ⟶ x = y)
~~~

**范围**　让所有谓词都能上场，才可用单项性质区分任意两点。经验对应律与可表达的译式仍须交代。

### 3246

推论　[`psychicLevels`](../../PhilosophyLean/LanguageConstruction.lean#L3055)

若自身心理、物理、他人心理、精神文化四层顺次严格上升，则自身心理先于精神文化，两种心理所处层数有别，前两步也不能倒置。

~~~text
∀(own, body, other, spirit : ℕ) . own < body ⟶ body < other ⟶ other < spirit ⟶ own < spirit ∧ own ≠ other ∧ ¬(body < own ∨ other < body)
~~~

**范围**　给定自然数次序后推这几条约束。认识何以需要中介仍看 §58。

### 3247

推论　[`alternativeBases`](../../PhilosophyLean/LanguageConstruction.lean#L547)

有从精神文化到心理的规则，又有心理与物理互译的规则，就能把精神文化还原到物理，也能把物理还原到心理。

~~~text
∀(W, A, B, C : 𝒰) (spirit : Vocabulary(W, A)) (mind : Vocabulary(W, B)) (body : Vocabulary(W, C)) (manifest : Constitution(spirit, mind)) (physical : Constitution(mind, body)) (psychical : Constitution(body, mind)) . ReducibleTo(spirit, body) ∧ ReducibleTo(body, mind)
~~~

**范围**　不同基础的逻辑可行性取决于所给规则。次序还要表示认识中介时，§60 另作了选择。

## 基本元素与基本关系

[§61、§75，第 83、104–105 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=116>)

> die undefinierten Grundbegriffe

基本元素处于构造的底层。写定义时却可以先给不再定义的关系，再把曾在关系任一端出现的项收集为基本元素。§75 借此交代两种先后如何并存。

### 3248

推论　[`recoverEndpoints`](../../PhilosophyLean/LanguageConstruction.lean#L3540)

把关系族限制到至少做过一次端点的项上，每条原有的边都在限制后找得到有原来两端的边，每一项也在某一受限关系的场中。

~~~text
∀(E, I : 𝒰) (r : I → Rel(E)) . (∀(i : I) (x, y : E) . r(i, x, y) ⟶ (∃(a, b : {x′ : E | occurs(r, x′)}) . val(a) = x ∧ val(b) = y ∧ onSupport(r, i, a, b))) ∧ (∀(a : {x : E | occurs(r, x)}) . ∃(i : I) . Field(onSupport(r, i), a))
~~~

**范围**　事先指定但没参与过的项不会收进来。若没有一条边，就得到空域。

### 3249

反例　[`fieldForgetsDirection`](../../PhilosophyLean/LanguageConstruction.lean#L3552)

两点间一条单向边与它的逆关系都让两点入场，两种关系却不同。

~~~text
[r : 𝔹 → 𝔹 → Prop ≔ λ(x, y : 𝔹) . x = false ∧ y = true] (∀(x : 𝔹) . Field(r, x) ∧ Field(converse(r), x)) ∧ r ≠ converse(r)
~~~

**范围**　收齐参与者还不足以恢复箭头的方向。

## 三种物理起点

[§62，第 83–84 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=95>)

> Koinzidenz und Eigenzeitbeziehung

一条路从电子等及其时空关系出发。另一条取时空点的相互位置和势的赋值。第三条从世界线上的点、重合与固有时开始，经过拓扑、度量再引入场。书中说这里只列例子。

### 3250

推论　[`threePhysicalBases`](../../PhilosophyLean/LanguageConstruction.lean#L3591)

设精神文化词项可译入心理和文献词汇，文献可译入心理。给定一个身体词项，每个心理词项有可靠且不遗漏的有限身体标志表。再给定式中各步物理构造规则，精神文化词项可分别还原为合用粒子及粒子间时空关系、合用位置与电磁和引力、合用重合与固有时的三种表述。

~~~text
∀(W, A, B, C, D, F, H, M, P, U, V, X, Y, Z : 𝒰) (spirit : Vocabulary(W, A)) (mind : Vocabulary(W, M)) (docs : Vocabulary(W, D)) (body : Vocabulary(W, B)) (particle : Vocabulary(W, P)) (atom : Vocabulary(W, H)) (em : Vocabulary(W, U)) (gravity : Vocabulary(W, V)) (location : Vocabulary(W, X)) (topology : Vocabulary(W, Y)) (metric : Vocabulary(W, Z)) (coincidence : Vocabulary(W, C)) (properTime : Vocabulary(W, F)) (explain : Constitution(spirit, joint(mind, docs))) (recode : Constitution(docs, mind)) (seed : B) (signs : M → List(B)) . (∀(a : M) (w : W) (i : B) . i ∈ signs(a) ⟶ body(w, i) = true ⟶ mind(w, a) = true) ⟶ (∀(a : M) (w : W) . mind(w, a) = true ⟶ (∃(i : B) . i ∈ signs(a) ∧ body(w, i) = true)) ⟶ (∀(rest : Constitution(body, joint(particle, joint(em, gravity)))) (fieldLaw : Constitution(em, particle)) (clusters : Constitution(atom, particle)) (gravityLaw : Constitution(gravity, atom)) (singular : Constitution(particle, joint(location, joint(em, gravity)))) (top : Constitution(topology, joint(coincidence, properTime))) (measure : Constitution(metric, joint(joint(coincidence, properTime), topology))) (geometry : Constitution(location, joint(topology, metric))) (potentials : Constitution(joint(em, gravity), joint(topology, metric))) . ReducibleTo(spirit, particle) ∧ ReducibleTo(spirit, joint(location, joint(em, gravity))) ∧ ReducibleTo(spirit, joint(coincidence, properTime)))
~~~

**范围**　particle 包括粒子及其时空关系。粒子、场、引力、时空几何等之间所需的译法都在前提中。证明把它们接起来。

### 3251

概念与条件　[`projectWorldPoints`](../../PhilosophyLean/LanguageConstruction.lean#L3567)

若两世界点重合恰指它们投到同一时空点，一项世界点性质可以只凭落点判断，当且仅当它在重合者之间总同真。

~~~text
∀(A, B : 𝒰) (place : A → B) (coincides : Rel(A)) . (∀(x, y : A) . coincides(x, y) ↔ place(x) = place(y)) ⟶ (∀(p : ClassOf(A)) . (∃(q : ClassOf(B)) . ∀(x : A) . p(x) ↔ q(place(x))) ↔ (∀(x, y : A) . coincides(x, y) ⟶ (p(x) ↔ p(y))))
~~~

**范围**　可有多点共一落点。构造的是任意谓词，未限定用哪些物理量表示。

## 自身经验与起初未分的主体

[§§63–65，第 84–90 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=99>)

> Beide werden erst, und zwar miteinander, auf einer späten Stufe konstituiert

§63 比较把全部心理过程或只把自身经验作基础的做法。§65 又提醒，一开始不能先认出某个经验主体叫「我」。到后来谈别人的经验，这个「我的」才有了用处。

### 3252

推论　[`narrowerBasis`](../../PhilosophyLean/LanguageConstruction.lean#L3631)

在已经登记体验归属且有他人体验的模型中，自身体验真包含于全部体验之内。再按自身心理、物理、他人心理、精神文化逐级升高，便没有一个层数同时给两种心理。

~~~text
∀(A, E : 𝒰) (owner : E → A) (self : A) . (∃(e : E) . owner(e) ≠ self) ⟶ (∀(own, body, other, spirit : ℕ) . own < body ⟶ body < other ⟶ other < spirit ⟶ Included(λ(e : E) . owner(e) = self, λ(x : E) . ⊤) ∧ ¬Included(λ(x : E) . ⊤, λ(e : E) . owner(e) = self) ∧ ¬(∃(rank : ℕ) . rank = own ∧ rank = other))
~~~

**范围**　真包含没有比较无穷集的基数。归属表供回顾两套方案时用。

### 3253

推论　[`retrospectiveDomain`](../../PhilosophyLean/LanguageConstruction.lean#L3642)

在构造完成后，若确认基本项恰是归给自身的体验，则关于全体基本项的全称判断可等值改写成关于全体自身体验的判断。

~~~text
∀(A, E : 𝒰) (owner : E → A) (self : A) (basis : ClassOf(E)) . (∀(e : E) . basis(e) ↔ owner(e) = self) ⟶ (∀(P : ClassOf(E)) . (∀(e : E) . basis(e) ⟶ P(e)) ↔ (∀(e : E) . owner(e) = self ⟶ P(e)))
~~~

**范围**　§65 说明构造完成后，才能按体验所属的主体说明所取基础。原先在基本项上量化，只用到那一范围。

## 判断的约束与主体间的有效性

[§66，第 90–91 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=101>)

> Gebundenheit des Urteils

§66 将判断有约束理解为判断不随意愿改变，另谈判断对其他主体的有效性。卡尔纳普认为各条体验流共有某些结构性质，科学陈述得以限于这样的性质。下面在所取关系同构时检验语句怎样随之保持真值。

### 3254

推论　[`structuralAgreement`](../../PhilosophyLean/LanguageConstruction.lean#L3695)

给定所考察的两关系同构，同一结构语句在第一域的所有赋值下都成立，当且仅当它在第二域的所有赋值下都成立。

~~~text
∀(E, F : 𝒰) (r : Rel(E)) (s : Rel(F)) (i : RelationIso(r, s)) (p : Statement) . (∀(w : ℕ → E) . interpret(r, w, p)) ↔ (∀(v : ℕ → F) . interpret(s, v, p))
~~~

**范围**　§66 说各条体验流的某些结构性质相同。这里取所考察部分的同构作充分条件，用逆映射给第二域的任意赋值找原像。

### 3255

推论　[`structuralValidity`](../../PhilosophyLean/LanguageConstruction.lean#L3667)

若两边关系同构，把赋值逐一沿同构搬过去，关系、同一、否定、合取和全称量化组成的任意公式都保持真假。

~~~text
∀(E, F : 𝒰) (r : Rel(E)) (s : Rel(F)) (i : RelationIso(r, s)) (p : Statement) (w : ℕ → E) . interpret(r, w, p) ↔ interpret(s, forward(i) ∘ w, p)
~~~

**范围**　这是充分条件。§66 只说某些结构性质共有，未要求两条体验流整体同构。

## 基本体验的不可分性

[§§67–69，第 91–95 页，参看 §74](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=105>)

> nicht durch Konstitution zerlegbar

从一次体验的整个统一出发，所谓颜色、声音等成分要靠比较重新获得。沿已用的构造步骤往回走，到被取作基本项的体验就没有更早的步骤了。

### 3256

推论　[`analysisBound`](../../PhilosophyLean/LanguageConstruction.lean#L3729)

从一个形式沿直接依赖往回走至少一步，终项所含的构造次数严格少于起项，起项也不可能本来就是给定元素。

~~~text
∀(E : 𝒰) (s, t : Form(E)) . Chain(Immediate, s, t) ⟶ height(t) < height(s) ∧ (∀(x : E) . s ≠ given(x))
~~~

**范围**　只记录取类与构成关系的有限步骤。没有对体验流是否分成离散片段作判断。

## 从共色的配对表认回色类

[§70，第 95–97 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=107>)

> Begleiter

书里设有五色，每件东西至少一种。手头只知道哪些两件至少共有一色，希望据此恢复各色落在哪些物上。共同带某色的一类内部必两两共色，要成为相似圈还得没有可加的外项。

### 3257

推论　[`companion`](../../PhilosophyLean/LanguageConstruction.lean#L3744)

若有蓝必有红，另有一件有红无蓝，则蓝色类不是相似圈。

~~~text
∀(E, C : 𝒰) (has : E → C → Prop) (blue, red : C) . (∀(x : E) . has(x, blue) ⟶ has(x, red)) ⟶ (∃(x : E) . has(x, red) ∧ ¬has(x, blue)) ⟶ ¬Circle(share(has), colour(has, blue))
~~~

**范围**　书中的伴随例。那件红物虽在蓝类外，却与每件蓝物相通。

### 3493

推论　[`pureWitness`](../../PhilosophyLean/LanguageConstruction.lean#L3752)

只要有一件样本只带指定的那一种色，该色类就构成相似圈。

~~~text
∀(E, C : 𝒰) (has : E → C → Prop) (c : C) . (∃(x : E) . ∀(d : C) . has(x, d) ↔ d = c) ⟶ Circle(share(has), colour(has, c))
~~~

**范围**　这给极大性提供充分条件。圈外物至少不能同这件单色样本共色。

### 3494

概念与条件　[`circleIsColour`](../../PhilosophyLean/LanguageConstruction.lean#L3763)

在共色关系下，给定一个相似圈，它恰是某个色类，当且仅当有同一种色见于全圈每件物。

~~~text
∀(E, C : 𝒰) (has : E → C → Prop) (k : ClassOf(E)) . Circle(share(has), k) ⟶ ((∃(c : C) . k = colour(has, c)) ↔ (∃(c : C) . ∀(x : E) . k(x) ⟶ has(x, c)))
~~~

**范围**　有了全圈共色，带那一色的其他样本都由圈的极大性收进来。

### 3495

辅助引理　[`noCommonHue`](../../PhilosophyLean/LanguageConstruction.lean#L3792)

对任一候选色，第 3258 项另设的红蓝、红绿、蓝绿这三件混色样本里至少有一件不带它。

~~~text
∀(c : Hue) . ∃(p : PairHue) . ¬wears(inr(p), c)
~~~

**范围**　每次可以用不同样本排除不同颜色。

### 3258

反例　[`sixthCircle`](../../PhilosophyLean/LanguageConstruction.lean#L3802)

五件单色样本再添上述三件，所有五色各给一个圈且互异，三件混色样本又自成一个不等于任何色类的圈。

~~~text
(∀(c : Hue) . Circle(share(wears), colour(wears, c))) ∧ (∀(c, d : Hue) . colour(wears, c) = colour(wears, d) ⟶ c = d) ∧ Circle(share(wears), mixedOnly) ∧ ¬(∃(c : Hue) . mixedOnly = colour(wears, c))
~~~

**范围**　各色都有单色见证，仍会多出一个圈。证明至少有这六个，未逐一排除更多圈。

## 钢琴和弦的准成分

[§§70–71，第 97–99 页。1966 年第三版第 98 页图](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=60>)

> die Tasten c, e, g

按下钢琴的 c、e、g 三键，听到的和弦按 §71 的说法是一个统一体。它同许多别的声音有亲缘关系，因而可以同时归入几个圈，以这些类为准成分。CMU 转写本第 98 页在随后列举亲缘关系时把 e 排成了 g。1966 年印本依次列 c、e、g。

### 3268

推论　[`circleMaximal`](../../PhilosophyLean/LanguageConstruction.lean#L564)

两个相似圈若前者包含在后者中，则后者也包含在前者中。

~~~text
∀(A : 𝒰) (R : Rel(A)) (K, L : ClassOf(A)) . Circle(R, K) ⟶ Circle(R, L) ⟶ Included(K, L) ⟶ Included(L, K)
~~~

**范围**　圈只要求依包含关系不可再扩。同一关系下圈的项数可以不同。

### 3259

概念与条件　[`chordCircles`](../../PhilosophyLean/LanguageConstruction.lean#L3835)

取至少一种单音，让整体和弦同每个单音相关，单音彼此只同自身相关。相似圈恰由和弦加一个单音组成。

~~~text
∀(C : 𝒰) (first : C) (k : ClassOf(Option(C))) . Circle(harmony, k) ↔ (∃(c : C) . ∀(x : Option(C)) . k(x) ↔ x = none ∨ x = some(c))
~~~

**范围**　简化模型只收一和弦和各单音。取三个音便给和弦三个准成分，书中实际还说到许多其他声音。

## 从相似圈分出较细的类

[§§72–73，第 100–102 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=112>)

> Farbähnlichkeitskreise

只要两种颜色足够近就能入同一圈时，圈还要再细分。在关系本身传递的特殊情形，经过一点就能认出整个等价类。对通常的相似关系，日后构造感觉领域还会用到链。

### 3260

推论　[`wholeProfile`](../../PhilosophyLean/LanguageConstruction.lean#L3872)

若「未被切开」要求组内任两点在所有圈的归属上完全同答，那么与一点同答的全体自身不被切开，且包含每一个经过该点的未切开组。

~~~text
∀(E : 𝒰) (r : Rel(E)) (x : E) . unsplit(r, profile(r, x)) ∧ (∀(k : ClassOf(E)) . k(x) ⟶ unsplit(r, k) ⟶ Included(k, profile(r, x)))
~~~

**范围**　这是对 §72 的严格试读。§81 还处理只切下一小部分的情形。

### 3261

推论　[`abstractionAt`](../../PhilosophyLean/LanguageConstruction.lean#L3880)

若关系对称、自反又传递，与任一点直接相关的全体就是一个相似圈，经过该点的任何圈都等于它。

~~~text
∀(E : 𝒰) (r : Rel(E)) . IsSymmetric(r) ⟶ (∀(x : E) . r(x, x)) ⟶ (∀(x, y, z : E) . r(x, y) ⟶ r(y, z) ⟶ r(x, z)) ⟶ (∀(x : E) . Circle(r, r(x)) ∧ (∀(k : ClassOf(E)) . Circle(r, k) ⟶ k(x) ⟶ k = r(x)))
~~~

**范围**　传递性让一点的两位邻居也互相关联。

### 3269

推论　[`intersectingCoincide`](../../PhilosophyLean/LanguageConstruction.lean#L569)

只加上传递性，两个已有的圈若共有一点，便在每一点的归属上相同。

~~~text
∀(A : 𝒰) (R : Rel(A)) (K, L : ClassOf(A)) . (∀(x, y, z : A) . R(x, y) ⟶ R(y, z) ⟶ R(x, z)) ⟶ Circle(R, K) ⟶ Circle(R, L) ⟶ (∀(a : A) . K(a) ⟶ L(a) ⟶ (∀(x : A) . K(x) ↔ L(x)))
~~~

**范围**　用共同点作中项即可。此条不另保证任一点都有圈。

### 3470

辅助引理　[`chainSymmetric`](../../PhilosophyLean/LanguageConstruction.lean#L582)

若每一步关系都能倒转，沿它走有限正步形成的链也能倒转。

~~~text
∀(A : 𝒰) (R : Rel(A)) . IsSymmetric(R) ⟶ IsSymmetric(Chain(R))
~~~

**范围**　把各步反向后还须倒置先后。链从一步算起。

### 3270

推论　[`abstractClass`](../../PhilosophyLean/LanguageConstruction.lean#L588)

从自反对称关系出发，任一点经链可达的全体是相对于链关系的一个相似圈。

~~~text
∀(A : 𝒰) (R : Rel(A)) . IsSymmetric(R) ⟶ (∀(x : A) . R(x, x)) ⟶ (∀(a : A) . Circle(Chain(R), Chain(R, a)))
~~~

**范围**　链可以连通原来不直接相似的两点，用途见 §85。

## 回忆表象同当下体验的比较

[§§75–78，第 104–111 页，参看 §110](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=1>)

> Die Ähnlichkeitserinnerung als Grundbeziehung

单看两色是否相同，不能表达色调间的相近程度。卡尔纳普借心理学描述说明局部相似，再取带时间方向的相似回忆 Er 作基本关系。较早的体验 x 可以在 y 中仍有余响。

### 3262

反例　[`partialEqualityLosesNearness`](../../PhilosophyLean/LanguageConstruction.lean#L3903)

让两次体验各带一种独有的质。质间的相似取同一或处处成立，所得的局部相同关系 Gl 不变，局部相似关系 Ae 改变。

~~~text
[has : 𝔹 → 𝔹 → Prop ≔ Eq] ¬(∃(f : Rel(𝔹) → Rel(𝔹)) . ∀(near : Rel(𝔹)) . IsSymmetric(near) ⟶ (∀(c : 𝔹) . near(c, c)) ⟶ f(share(has)) = approximate(has, near))
~~~

**范围**　两种相似都自反对称。结论排除了在所有这类解释中仅凭 Gl 统一恢复 Ae 的办法。

### 3263

校读　[`diagonalAndClosure`](../../PhilosophyLean/LanguageConstruction.lean#L3918)

若 Er 非对称，单取 Er 或其逆在每个对角项都失败。补入同一所得的 Ae 包含于每个包含 Er 的自反对称关系，异项上仍只看两个方向。

~~~text
∀(E : 𝒰) (r : Rel(E)) . (∀(x, y : E) . r(x, y) ⟶ ¬r(y, x)) ⟶ (∀(x : E) . ¬(r(x, x) ∨ r(x, x))) ∧ (∀(x, y : E) . x ≠ y ⟶ (Ae(r, x, y) ↔ r(x, y) ∨ r(y, x))) ∧ (∀(s : Rel(E)) . IsSymmetric(s) ⟶ (∀(x : E) . s(x, x)) ⟶ (∀(x, y : E) . r(x, y) ⟶ s(x, y)) ⟶ (∀(x, y : E) . Ae(r, x, y) ⟶ s(x, y)))
~~~

**范围**　Ae 包含 Er 由定义的首个析取项给出，自反与对称另见 partialSimilarity。§77 要求 Ae 自反。§78 的口头办法用到 §110 明写的同一项才满足此点。这里已把论域限于基本体验。

## 蓝与红在两处同时出现

[§§80–81，第 112–115 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=5>)

> zufällige Überdeckung der Ähnlichkeitskreise

把一处视野位置上的五个蓝调和另一处的五个红调各看成一团。某次体验恰有这两处颜色，便同时落入两圈。另一次有同样的蓝而换了别的颜色，就可能落在红圈外。红圈由此切下蓝色某个质类的一小块。

### 3265

概念与条件　[`accidentalOverlap`](../../PhilosophyLean/LanguageConstruction.lean#L3936)

两个质域互不相交时，体验同时归到两域，当且仅当它兼有两种不同的质，各在一域。

~~~text
∀(E, C : 𝒰) (has : E → C → Prop) (a, b : ClassOf(C)) . (∀(c : C) . a(c) ⟶ ¬b(c)) ⟶ (∀(x : E) . assigned(has, a, x) ∧ assigned(has, b, x) ↔ (∃(c, d : C) . c ≠ d ∧ a(c) ∧ b(d) ∧ has(x, c) ∧ has(x, d)))
~~~

**范围**　这里只核对相交的来源。出现次数占比很小，以及两域对应的体验团都已成圈，另需资料。

## 质类的两个条件与极大性

[§81，第 115 页，参看 §§72、112](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=6>)

> größtmöglichen Klassen mit der genannten Eigenschaft

相似圈只要收进候选类的相当部分，就须收进全类。每个类外体验又须能由某个包含全类的圈排除。卡尔纳普用后一个条件要求类尽可能大。以下以六次体验检验这一步，按 §112 分别取超过一半和至少一半。

### 3496

例证　[`memoryDomain`](../../PhilosophyLean/LanguageConstruction.lean#L3956)

把 0 至 2 和 2 至 5 各组内的小号连向大号。六点都在某对中，且没有反向边。

~~~text
(∀(x : Fin(6)) . Field(memory, x)) ∧ (∀(x, y : Fin(6)) . memory(x, y) ⟶ ¬memory(y, x))
~~~

**范围**　共用点 2 在两组中分别处于末端与起端。以下 Ae 补足逆向和对角。

### 3497

推论　[`twoCircles`](../../PhilosophyLean/LanguageConstruction.lean#L3969)

这个 Ae 恰有左圈 {0,1,2} 和右圈 {2,3,4,5}。

~~~text
∀(k : ClassOf(Fin(6))) . Circle(Ae(memory), k) ↔ k = leftSet ∨ k = rightSet
~~~

**范围**　一组的独有点不与另一组的独有点相似，故跨组不能再扩成圈。

### 3498

例证　[`nestedTests`](../../PhilosophyLean/LanguageConstruction.lean#L4001)

按文字的半数标准，两圈和交集 {2} 都通过两个条件。交集严格包含在左圈内。

~~~text
QualityTest(prose, six, Ae(memory), coreSet) ∧ QualityTest(prose, six, Ae(memory), leftSet) ∧ QualityTest(prose, six, Ae(memory), rightSet) ∧ Included(coreSet, leftSet) ∧ ¬Included(leftSet, coreSet)
~~~

**范围**　从交集看，每个圈都收了它的全部。对任一外点，总有一圈能将其排除。

### 3502

推论　[`asSample`](../../PhilosophyLean/LanguageConstruction.lean#L5100)

在六点模型中，按至少一半通过两条件的非空类，只要有圈覆盖，就能在任一门槛下作为质类取出。

~~~text
∀(mode : Threshold) (k : ClassOf(Fin(6))) . QualityTest(prose, six, Ae(memory), k) ⟶ (∃(x : Fin(6)) . k(x)) ⟶ (∃(l : ClassOf(Fin(6))) . Circle(Ae(memory), l) ∧ Included(k, l)) ⟶ (∃(q : Sample(mode)) . members(q) = k)
~~~

**范围**　把门槛提高到严格过半，只减少了需要整类纳入的场合。

### 3503

推论　[`sampleClasses`](../../PhilosophyLean/LanguageConstruction.lean#L5110)

两种读法下都能同时取出三个质类，其成员依次为左圈、右圈和交集。

~~~text
∀(mode : Threshold) . ∃(a, b, d : Sample(mode)) . members(a) = leftSet ∧ members(b) = rightSet ∧ members(d) = coreSet
~~~

**范围**　此处只断言存在，留待后文考察它们之间的联系。

### 3266

反例　[`properSubquality`](../../PhilosophyLean/LanguageConstruction.lean#L4033)

在两种门槛下都有一个质类真包含另一个质类。

~~~text
∀(m : Threshold) . ∃(p, q : Quality(m, six, Ae(memory))) . Included(members(p), members(q)) ∧ ¬Included(members(q), members(p))
~~~

**范围**　非空且有圈覆盖也保留了 {2}。第二条件所给的逐点排除与 §81 要达到的极大性有距离。

## 由共同质类取得局部相同

[§79，第 111 页，§§82–83，第 116–118 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=2>)

> Teilgleichheit

两次体验在同一视野位置有同样的色调，别处的质仍会影响各自跟哪些体验局部相似。§79 因此舍弃按全体相似对象一致来判定 Gl 的尝试。§82 说明经由质类取得 Gl 的办法，§83 还列出早先草图用过的基本关系。

### 3264

例证　[`sharedWithoutSameNeighbours`](../../PhilosophyLean/LanguageConstruction.lean#L4047)

在六点模型中，无论采用严格过半或至少一半的门槛，0 与 2、2 与 5 各有共同质类，0 与 5 却没有。0 与 2 的 Ae 邻域也不同。

~~~text
∀(m : Threshold) . Gl(m, six, Ae(memory), 0, 2) ∧ Gl(m, six, Ae(memory), 2, 5) ∧ ¬Gl(m, six, Ae(memory), 0, 5) ∧ ¬(∀(x : Fin(6)) . Ae(memory, 0, x) ↔ Ae(memory, 2, x))
~~~

**范围**　这同时说明 Gl 可不传递，按整个邻域相同又会漏掉真的 Gl 对。两种半数判法都如此。

### 3267

概念与条件　[`oneBasisCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L4069)

在布尔命题片段中，把一组旧关系和 Er 合在一起的语言可归约到单用 Er 的语言，当且仅当每次旧关系的原子应用都有跨情形统一的 Er 公式。

~~~text
∀(W, I, A, B : 𝒰) (old : W → I → A → 𝔹) (er : Vocabulary(W, B)) . ReducibleTo(joint(λ(w : W) (p : I × A) . old(w, π₁(p), π₂(p)), er), er) ↔ (∀(i : I) (a : A) . ∃(q : Formula(B)) . ∀(w : W) . old(w, i, a) = true ↔ eval(er(w), q) = true)
~~~

**范围**　§83 的旧稿还用较窄的局部相同和局部相似、强度次序、一般回忆和感觉场邻近。逐项译式尚待给出，书中也称单一基础够用为猜想。

## 由体验间的关系重建质的相似

[§§84–85，第 119–121 页，参看 §114](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=11>)

> jedes Element von a zu jedem von b teilähnlich ist

从两类各任取一次体验，若每次都局部相似，就把两质类称为相似，记作 Aq。把这种构造同心理描述对读时，还要查明是哪一种质使每一对体验相似。

### 3271

推论　[`recoverNearness`](../../PhilosophyLean/LanguageConstruction.lean#L5061)

若每种质都独自在某次体验中出现过，那么两质各自所在的全部体验两两跨类局部相似，当且仅当两质相似。

~~~text
∀(C, E : 𝒰) (has : E → C → Prop) (near : Rel(C)) . (∀(d : C) . ∃(x : E) . ∀(t : C) . has(x, t) ↔ t = d) ⟶ (∀(a, b : C) . allAcross(approximate(has, near), colour(has, a), colour(has, b)) ↔ near(a, b))
~~~

**范围**　从质到体验只用两质本身。逆向要用特别给定的单质体验排除旁的成因。

### 3272

反例　[`maskedDifference`](../../PhilosophyLean/LanguageConstruction.lean#L5073)

两次体验各有一种只在自己这里出现的质，又同具第三种。即使相似只许同质，两个私有质所属体验仍全部跨类局部相似。

~~~text
[has : 𝔹 → Option(𝔹) → Prop ≔ λ(x : 𝔹) (y : Option(𝔹)) . y = none ∨ y = some(x)] (∀(x : 𝔹) . colour(has, some(false), x) ↔ x = false) ∧ (∀(x : 𝔹) . colour(has, some(true), x) ↔ x = true) ∧ allAcross(approximate(has, Eq), colour(has, some(false)), colour(has, some(true))) ∧ some(false) ≠ some(true)
~~~

**范围**　共有的第三种质足以产生这次相似，私有质依然不同。

## 相似链连成感觉类

[§85，第 120–121 页，参看 §§81、114–115](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=11>)

> Sinnesklassen

一次体验可以兼有声音与气味。分类落在质上，逐步从一种质过渡到相似的质，能沿链相通的质归在一个感觉类中。这里的感觉类也包括情感领域。六点例可以追出质类的筛选怎样影响这一步。

### 3273

推论　[`oneSense`](../../PhilosophyLean/LanguageConstruction.lean#L5083)

若体验的相似关系对称，两个有圈覆盖的质类经 Aq 链相通恰好等于从它们出发得到的感觉类相同。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) . IsSymmetric(r) ⟶ (∀(a, b : Quality(m, c, r)) . Sense(a, b) ↔ Sense(a) = Sense(b))
~~~

**范围**　覆盖保证每类与自己相似。听觉和嗅觉之间确实无链，仍须由质的实际分布说明。

### 3504

推论　[`circleIsMaximal`](../../PhilosophyLean/LanguageConstruction.lean#L5121)

若一个质类的成员已构成整个相似圈，就没有严格包含它的质类。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) (a : Quality(m, c, r)) . Circle(r, members(a)) ⟶ maximalQuality(a)
~~~

**范围**　扩大后的质类仍须有圈覆盖，这与原圈的极大性相抵。

### 3505

推论　[`maximalChainFixed`](../../PhilosophyLean/LanguageConstruction.lean#L5128)

设相似关系对称。从自身成圈的质类出发，逐步走向相似的极大质类，终点仍有原来的成员。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) . IsSymmetric(r) ⟶ (∀(a, b : Quality(m, c, r)) . Circle(r, members(a)) ⟶ Chain(maximalStep, a, b) ⟶ members(b) = members(a))
~~~

**范围**　跨类各点都相似便不许走出原圈，极大性又不许缩到真子类。

### 3274

反例　[`bridgeChangesSenses`](../../PhilosophyLean/LanguageConstruction.lean#L5141)

两圈各自是极大质类，彼此不相似，却都与交集 {2} 相似，因而同属一个感觉类。只准经过极大质类就无法从一个走到另一个。

~~~text
∀(mode : Threshold) . ∃(a, b, d : Sample(mode)) . maximalQuality(a) ∧ maximalQuality(b) ∧ ¬maximalQuality(d) ∧ Aq(a, d) ∧ Aq(d, b) ∧ ¬Aq(a, b) ∧ Sense(a) = Sense(b) ∧ ¬Chain(maximalStep, a, b)
~~~

**范围**　是否把 §81 的极大性另列为条件，会改变 §85 的分类。超过一半和至少一半两个版本在此相同。

## 用相似排列的维数指认视觉

[§86，第 121–122 页，参看 §115](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=12>)

> Dimensionszahl

视觉质有三维颜色和二维位置。§86 借恰好这个领域为五维来指认视觉，并要求据此替换后原陈述保留真值。落实到各点测得的维数时，还需把两种说法接起来。

### 3275

推论　[`identifyVision`](../../PhilosophyLean/LanguageConstruction.lean#L5170)

设相似关系对称，以质 v 所在的感觉类为指定视觉类。假定某感觉类只在本类成员处能测到五维，指定视觉类在每个成员处都测到五维，而且凡在某处测到五维的感觉类，其生成项都在指定视觉类中。依这些条件逐点选出的视觉域就等于指定视觉类，两者在任何关于类的谓词下都可互换。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) . IsSymmetric(r) ⟶ (∀(dim : ClassOf(Quality(m, c, r)) → Quality(m, c, r) → ℕ) (v : Quality(m, c, r)) . (∀(a, q : Quality(m, c, r)) . dim(Sense(a), q) = 5 ⟶ Sense(a, q)) ⟶ (∀(q : Quality(m, c, r)) . Sense(v, q) ⟶ dim(Sense(v), q) = 5) ⟶ (∀(a, q : Quality(m, c, r)) . dim(Sense(a), q) = 5 ⟶ Sense(v, a)) ⟶ Visual(dim) = Sense(v) ∧ (∀(p : ClassOf(Quality(m, c, r)) → Prop) . p(Visual(dim)) ↔ p(Sense(v))))
~~~

**范围**　这里把维数函数作为参数。§86 也略去了维数的定义。

## 回忆给出的初步时序

[§87，第 122 页，参看 §120 第 160–161 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=13>)

> aus x Er y ist zu schließen, daß x zeitlich früher ist als y

§87 由 x Er y 得知 x 较早，并把可以首尾相接的早晚关系连成链。§120 将 Er 链用作初步时序，完整次序留到借助外部世界的规律才能建立。

### 3276

推论　[`obligatoryOrder`](../../PhilosophyLean/LanguageConstruction.lean#L5191)

从 x 经一步或多步到 y，等价于每个包含原关系的传递关系都含有这对。

~~~text
∀(A : 𝒰) (p : Rel(A)) (x, y : A) . Chain(p, x, y) ↔ (∀(q : Rel(A)) . transitive(q) ⟶ (∀(a, b : A) . p(a, b) ⟶ q(a, b)) ⟶ q(x, y))
~~~

**范围**　把传递关系本身当候选，得到最小传递扩张。要解释为严格早于，须另排除环。

### 3277

例证　[`timeUnderdetermined`](../../PhilosophyLean/LanguageConstruction.lean#L5203)

六点各归入三对中的一对。按原号排序或把第一对整体移到末尾，都保留每对中的早晚，却颠倒 0 与 2，二者之间也无任一方向的链。

~~~text
(∀(x, y : Fin(6)) . threePairs(x, y) ⟶ val(x) < val(y) ∧ otherDate(x) < otherDate(y)) ∧ (∀(x, y : Fin(6)) . otherDate(x) = otherDate(y) ⟶ x = y) ∧ val((0 : Fin(6))) < val((2 : Fin(6))) ∧ otherDate(2) < otherDate(0) ∧ ¬Chain(threePairs, 0, 2) ∧ ¬Chain(threePairs, 2, 0)
~~~

**范围**　两个无并列的排法显示初步时序尚未决定这对体验的相对先后。

### 3482

推论　[`chainEarlier`](../../PhilosophyLean/LanguageConstruction.lean#L879)

若每步都走向时读数更大的体验，任意非空有限链的终点也严格晚于起点。

~~~text
∀(E : 𝒰) (R : Rel(E)) (clock : E → ℕ) . (∀(x, y : E) . R(x, y) ⟶ clock(x) < clock(y)) ⟶ (∀(x, y : E) . Chain(R, x, y) ⟶ clock(x) < clock(y))
~~~

**范围**　读数取自然数。这个条件排除环，尚未给出从 Er 到一套读数的办法。

## 视觉质与视野位置

[§88，1966 年版第 123–124 页，参看 §117 第 156 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=73>)

> entweder identisch oder Teilklassen

五维相似排列中，同色而邻位与同位而色近都给 Aq 对。卡尔纳普利用同一位置上的不同质不同时出现，把不共现或同一记作 Fre。第 124 页先说 Fre 相似圈等于所求位置类或为其子类，随后又考察外项误入圈而使圈更大的可能。两处包含方向需分开检查。

### 3278

推论　[`samePlaceExcludes`](../../PhilosophyLean/LanguageConstruction.lean#L838)

若两种不同的质都已归在同一位置，则在每次其中一种出现的体验中，另一种都不出现。

~~~text
∀(A, E : 𝒰) (appears : A → E → Prop) (a, b : A) (p : Place(SeparateOrSame(appears))) . AtPlace(p, a) ⟶ AtPlace(p, b) ⟶ a ≠ b ⟶ (∀(x : E) . appears(a, x) ⟶ ¬appears(b, x))
~~~

**范围**　从共同归位推出互斥，只用圈内各对满足 Fre。

### 3279

概念与条件　[`falseAccession`](../../PhilosophyLean/LanguageConstruction.lean#L5230)

一项已知在所求位置之外的质同该处每个质都满足 Fre，当且仅当在它每次出现时该处都空着。

~~~text
∀(A, E : 𝒰) (appears : A → E → Prop) (seat : ClassOf(A)) (a : A) . ¬seat(a) ⟶ ((∀(b : A) . seat(b) ⟶ SeparateOrSame(appears, a, b)) ↔ (∀(t : E) . appears(a, t) ⟶ vacant(appears, seat, t)))
~~~

**范围**　位置类在此先给定。外项若从未出现，条件也会空真。要推出该处至少一次空缺还须外项出现过。

### 3280

推论　[`filledSeat`](../../PhilosophyLean/LanguageConstruction.lean#L5241)

若某处的不同质彼此互斥，每次体验都有该处的质出现，且每种质都曾出现，则这一位置类本身就是 Fre 圈。

~~~text
∀(A, E : 𝒰) (appears : A → E → Prop) (seat : ClassOf(A)) . (∀(x, y : A) . seat(x) ⟶ seat(y) ⟶ x ≠ y ⟶ (∀(t : E) . appears(x, t) ⟶ ¬appears(y, t))) ⟶ (∀(t : E) . ∃(x : A) . seat(x) ∧ appears(x, t)) ⟶ (∀(x : A) . ∃(t : E) . appears(x, t)) ⟶ Circle(SeparateOrSame(appears), seat)
~~~

**范围**　任取外质，在它出现时就有一项阻止它加入。此论证仍容许别的圈只取该处的一部分又掺入别处的质。

### 3506

例证　[`observationGraph`](../../PhilosophyLean/LanguageConstruction.lean#L5261)

两端质同现，中间质另一次独现。此时 Fre 正好把同一项以及一端同中间项连起来。

~~~text
SeparateOrSame(observed) = harmony
~~~

**范围**　程序用 none 标中间的第三种质，它也实际出现过。这里借用另一例的关系式 harmony。

### 3281

例证　[`ambiguousSeat`](../../PhilosophyLean/LanguageConstruction.lean#L5267)

三种质都出现过，两端质各能归位，中间质没有位置。

~~~text
(∀(a : Option(𝔹)) . ∃(t : 𝔹) . observed(a, t)) ∧ (∀(u : 𝔹) . ∃(p : Place(SeparateOrSame(observed))) . AtPlace(p, some(u))) ∧ ¬(∃(p : Place(SeparateOrSame(observed))) . AtPlace(p, none))
~~~

**范围**　两个 Fre 圈都含中间质。按 §117 删掉兼属别圈的成员，两圈各剩一端。

## 位置类只收圈的专属成员

[§117，1966 年版第 156–157 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=89>)

> die nur zu λ

对每一 Fre 圈，从圈内扣去其余各圈成员的并集，留下非空的余类作位置。书中明言有些视觉质的位置归属可能暂时未定。用圈来指示位置时，还须分清整圈和余类。

### 3516

概念与条件　[`exclusiveResidue`](../../PhilosophyLean/LanguageConstruction.lean#L5982)

给定一个圈，某项只属于它一个圈，等价于该项在扣除别圈之后留下。

~~~text
∀(A : 𝒰) (r : Rel(A)) (k : ClassOf(A)) . Circle(r, k) ⟶ Exclusive(r, k) = residue(Circle(r), k)
~~~

**范围**　程序用「含这项的任一圈都包含于本圈」写专属。圈的极大性让这样的圈必等于本圈。

### 3318

概念与条件　[`seatFormula`](../../PhilosophyLean/LanguageConstruction.lean#L5999)

一类质是按差集公式得到的位置，当且仅当可取一个有专属成员的圈，使这一类恰为其全体专属成员。

~~~text
∀(A : 𝒰) (r : Rel(A)) (p : ClassOf(A)) . seats(Circle(r), p) ↔ (∃(k : Place(r)) . p = AtPlace(k))
~~~

**范围**　两边都舍去空余类。整个圈仍保存在位置的数据里。

### 3479

推论　[`placeUnique`](../../PhilosophyLean/LanguageConstruction.lean#L843)

若同一种质分别归在两处，则对每一种质，两处关于它是否归此的判断一致。

~~~text
∀(A : 𝒰) (r : Rel(A)) (p, q : Place(r)) (x : A) . AtPlace(p, x) ⟶ AtPlace(q, x) ⟶ (∀(y : A) . AtPlace(p, y) ↔ AtPlace(q, y))
~~~

**范围**　借共同的专属成员得到两圈互相包含。这里保证的是归属一致。

### 3319

推论　[`partialPlace`](../../PhilosophyLean/LanguageConstruction.lean#L6011)

同位关系对称且传递。某质与自身同位恰好在它有位置时成立。

~~~text
∀(A : 𝒰) (r : Rel(A)) . IsSymmetric(togetherAt(r)) ∧ transitive(togetherAt(r)) ∧ (∀(x : A) . togetherAt(r, x, x) ↔ (∃(p : Place(r)) . AtPlace(p, x)))
~~~

**范围**　故在有位置的质上形成等价关系。3281 的中间项在整个论域上留下对角缺口。

## 邻位的相似条件

[§89，第 125 页，对照 §117 第 157 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=16>)

> Zwei Stellen heißen „Nachbarstellen“

§89 考虑到一处可能少了某些颜色，规定只要有一对相似质分属两处，这两处就是邻位。§117 的实在论说明又写，两个视觉质相似当且仅当二者在同一位置或相邻位置。下面依次检查这两处文字所用的条件。

### 3480

推论　[`neighbouringSymmetric`](../../PhilosophyLean/LanguageConstruction.lean#L855)

若质的相似对称，邻位关系也对称。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . IsSymmetric(s) ⟶ IsSymmetric(Neighbours[r:=r](s))
~~~

**范围**　调换作证的两种质即可。没有要求邻位互异。

### 3282

例证　[`onePairIsEnough`](../../PhilosophyLean/LanguageConstruction.lean#L5295)

在两次体验中，同一位置分别出现两种质，令相似只取同一。这处与自身相邻，所含的两质却不同也不相似。

~~~text
∃(p : Place(SeparateOrSame(Eq))) . Neighbours(Eq, p, p) ∧ ¬(∀(a, b : 𝔹) . AtPlace(p, a) ⟶ AtPlace(p, b) ⟶ a = b)
~~~

**范围**　§89 只要求有一对相似。§117 第 157 页的实在论说明以「当且仅当」连接两质相似与同位或邻位。按任意一对质来读，这一方向需要另加条件。

## 在共同邻位比对颜色

[§§89–91，第 125–127 页，参看 §118](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=16>)

> Ordnung der Farben

对两个相邻位置上的质，找一处与两处都相邻的位置，看该处与前一质相似的质是否正好也都与后一质相似，反之亦然。卡尔纳普先说异色总能由某一色分开。把这个判别移到指定邻位，得考虑那里实际出现过哪些颜色。

### 3320

概念与条件　[`localFormula`](../../PhilosophyLean/LanguageConstruction.lean#L6027)

若质的相似对称，要求两个质分别处于彼此相邻的两个位置，并有一个共同邻位同两质各自的相似前项类相交后所得的交集相等，这就恰好给出逐质比较的局部同色关系。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . IsSymmetric(s) ⟶ localByClasses(s, Circle(r)) = LocalColour(r, s)
~~~

**范围**　对称性把前项检验改成后项检验。位置沿用差集所得的非空余类。

### 3481

推论　[`colourSymmetric`](../../PhilosophyLean/LanguageConstruction.lean#L864)

在相似对称时，局部同色也对称。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . IsSymmetric(s) ⟶ IsSymmetric(LocalColour(r, s))
~~~

**范围**　互换待比两质和它们的位置，仍用原来的共同邻位。

### 3507

例证　[`atSpot`](../../PhilosophyLean/LanguageConstruction.lean#L5344)

三种质同时出现，各自确实归到用该质单独构成的位置。

~~~text
∀(x : Fin(3)) . AtPlace(spot(x), x)
~~~

**范围**　任意两个不同质都共现，故每个 Fre 圈只能含一项。

### 3284

反例　[`sparsePalette`](../../PhilosophyLean/LanguageConstruction.lean#L5354)

四种候选色中，任取不同的 f、g，总能找到与 f 相似而与 g 不相似的颜色。按所给着色，位置 0、1 所着颜色相异且同时可见，却满足局部同色判准，并有同色链相连。

~~~text
(∀(f, g : Fin(4)) . f ≠ g ⟶ (∃(z : Fin(4)) . toneNear(f, z) ∧ ¬toneNear(g, z))) ∧ paint(0) ≠ paint(1) ∧ coSeen(0, ⋆) ∧ coSeen(1, ⋆) ∧ LocalColour(SeparateOrSame(coSeen), visibleNear, 0, 1) ∧ sameColour(SeparateOrSame(coSeen), visibleNear, 0, 1)
~~~

**范围**　这里同组或同奇偶的颜色相似。三处依次着色 0、1、0。证明取第三处比较，能区别 0 与 1 的 2、3 在整个样本中都未出现。若把判别色也限于样本实见的颜色，首项条件已经改变。

### 3283

推论　[`colourRecovery`](../../PhilosophyLean/LanguageConstruction.lean#L5311)

若异色质能在每个可用于比较的共同邻位被区分，且每对同色质可经同色的局部比较步或同一步相连，则两质经链相通恰好等于它们色值相同。

~~~text
∀(A, F : 𝒰) (s, u : Rel(A)) (tone : A → F) . (∀(p, q, t : Place(u)) . Neighbours(s, p, q) ⟶ Neighbours(s, p, t) ⟶ Neighbours(s, q, t) ⟶ (∀(a, b : A) . AtPlace(p, a) ⟶ AtPlace(q, b) ⟶ tone(a) ≠ tone(b) ⟶ (∃(z : A) . AtPlace(t, z) ∧ ¬(s(a, z) ↔ s(b, z))))) ⟶ (∀(a, b : A) . tone(a) = tone(b) ⟶ Chain(λ(x, y : A) . x = y ∨ LocalColour(u, s, x, y) ∧ tone(x) = tone(y), a, b)) ⟶ (∀(a, b : A) . sameColour(u, s, a, b) ↔ tone(a) = tone(b))
~~~

**范围**　第一项防止一次比较误连。第二项保证同色各次出现之间有通路。它们在证明中各供一个方向。

## 同色链中的自身配对与颜色类

[§118，1966 年版第 157–158 页，参看 §104 第 5 条](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=89>)

> Die Glfarbnb-Kette heißt „Gleichfarbigkeit“

书中由邻位上的同色取链，再取抽象类。Lean 给每一种质补了同一步。对尚无位置的质，这项约定会改变它是否归入某一颜色类。

### 3321

校读　[`unplacedColour`](../../PhilosophyLean/LanguageConstruction.lean#L6074)

相似自反时，某质能与自己作局部同色比较，当且仅当它已有位置。无位置的质不能发起任何局部比较链，补同一后只能连到自身。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . reflOn(s) ⟶ (∀(a : A) . (LocalColour(r, s, a, a) ↔ (∃(p : Place(r)) . AtPlace(p, a))) ∧ (¬(∃(p : Place(r)) . AtPlace(p, a)) ⟶ (∀(b : A) . ¬Chain(LocalColour(r, s), a, b)) ∧ (∀(b : A) . sameColour(r, s, a, b) ↔ a = b)))
~~~

**范围**　已有位置时可把本位同时作共同邻位。若只在关系域中补同一，无位置项就不会这样被补入。

### 3317

推论　[`colourClass`](../../PhilosophyLean/LanguageConstruction.lean#L871)

相似对称时，从任一质循补了同一的局部同色关系可达的全体，构成同色关系的一个圈。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . IsSymmetric(s) ⟶ (∀(a : A) . Circle(sameColour(r, s), sameColour(r, s, a)))
~~~

**范围**　成圈所需的传递性来自取链。无位置项依 3321 单独成圈。

### 3517

概念与条件　[`hueClasses`](../../PhilosophyLean/LanguageConstruction.lean#L6048)

相似对称时，一类质是由某质生成的颜色类，当且仅当它非空且为同色关系的圈。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . IsSymmetric(s) ⟶ (∀(k : ClassOf(A)) . palette(r, s, k) ↔ (∃(x : A) . k(x)) ∧ Circle(sameColour(r, s), k))
~~~

**范围**　从右向左任选一项作代表，整圈正好是从该项可达的全体。

### 3322

推论　[`neighboursByParts`](../../PhilosophyLean/LanguageConstruction.lean#L6058)

若质的相似自反对称，给定的各类非空，则凭至少一对相似质建立的类间邻接对称，关系域恰是这些类，每类还与自身相邻。

~~~text
∀(A : 𝒰) (s : Rel(A)) (parts : ClassOf(ClassOf(A))) . IsSymmetric(s) ⟶ reflOn(s) ⟶ (∀(p : ClassOf(A)) . parts(p) ⟶ (∃(x : A) . p(x))) ⟶ IsSymmetric(adjacency(s, parts)) ∧ (∀(p : ClassOf(A)) . Field(adjacency(s, parts), p) ↔ parts(p)) ∧ (∀(p : ClassOf(A)) . parts(p) ⟶ adjacency(s, parts, p, p))
~~~

**范围**　取位置类或颜色类都适用。邻接的这些性质尚不能给出 L5、L6 分别所说的二维和三维。

## 只用注视点上的所见

[§§91–92，第 126–129 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=19>)

> Blickpunktempfindungen

除利用位置标志，书中还考虑眼肌运动感觉，以及只从注视点所见着手。后一方案要容许边界相接的两种色同时见于注视点，才有从时间序列重新排列颜色的材料。

### 3285

推论　[`focalBoundary`](../../PhilosophyLean/LanguageConstruction.lean#L5380)

若一次体验有两个不同的质同时出现，就无法给它们找到共同的、按 Fre 圈取得的位置。

~~~text
∀(A, E : 𝒰) (appears : A → E → Prop) (a, b : A) (t : E) . a ≠ b ⟶ appears(a, t) ⟶ appears(b, t) ⟶ ¬(∃(p : Place(SeparateOrSame(appears))) . AtPlace(p, a) ∧ AtPlace(p, b))
~~~

**范围**　这指出注视点方案改变了哪一条同位约束。由所见的时序取得二维排列还需要后续步骤。

## 个别感觉与质的重复

[§93，第 129–130 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=21>)

> geordnetes Paar aus einem Elementarerlebnis

同质的成分还要靠所属的基本体验来分辨。先由体验间的关系获得质类，再把体验同包含它的质类配成有序对。

### 3286

推论　[`tokenDifference`](../../PhilosophyLean/LanguageConstruction.lean#L5387)

若两次不同体验同属一质类，就有两个质相同而所属体验不同、因而彼此不同的个别感觉。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) (q : Quality(m, c, r)) (x, y : E) . members(q, x) ⟶ members(q, y) ⟶ x ≠ y ⟶ (∃(u, v : Sensation(m, c, r)) . quality(u) = quality(v) ∧ experience(u) ≠ experience(v) ∧ u ≠ v)
~~~

**范围**　以两次体验各自和该质类配对即可。一次体验中的分解见 §116。

## 由相继的视野安排三维所见

[§94，第 130–132 页，参看 §§125–128](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=22>)

> Farbe, Gestalt und Lage

没有看见变化也无类推变化的理由时，尽可能维持所见的颜色、形状和位置。依这些要求把个别视觉感觉安排到随时间相继的三维空间里，才有构造可见物的材料。

### 3287

例证　[`stableDepth`](../../PhilosophyLean/LanguageConstruction.lean#L5397)

若每次的视线都容许同样两个不同点，就有两种处处合于视线、各自位置恒定的安排，在指定时刻所取的点却不同。

~~~text
∀(E, P : 𝒰) (ray : E → P → Prop) (t : E) (p, q : P) . p ≠ q ⟶ (∀(x : E) . ray(x, p) ∧ ray(x, q)) ⟶ (∃(a, b : E → P) . (∀(x : E) . ray(x, a(x)) ∧ ray(x, b(x))) ∧ (∀(x, y : E) . a(x) = a(y) ∧ b(x) = b(y)) ∧ a(t) ≠ b(t))
~~~

**范围**　这里只变动深度的选取，隔离考察位置恒定一项。其余安排规则在 §125 以后展开。

## 同一构造的四种表达

[§§95–99，第 133–138 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=24>)

> Die vier Sprachen

符号定义规定新记号的用法，日常语言的改述供读者跟进。实在论说明指出要认回的熟悉对象，虚构的构造则把取得外延的步骤交给依指示办事的 A。一条条件用来规定类和用来认出某个个体，成功的要求有别。

### 3289

概念与条件　[`namingAndRecognition`](../../PhilosophyLean/LanguageConstruction.lean#L5413)

每个条件都唯一确定一个逐点与它相合的类。该条件唯一刻画指定个体，当且仅当这个类正是该个体的单元类。

~~~text
∀(E : 𝒰) (d : ClassOf(E)) (name : E) . (∃(k : ClassOf(E)) . Describes(λ(t : ClassOf(E)) . ∀(x : E) . t(x) ↔ d(x), k)) ∧ (Describes(d, name) ↔ d = (λ(x : E) . x = name))
~~~

**范围**　第一项允许空类和多项类。形式定义是否认出了原来熟悉的对象，仍要另作核对。

## 植物学家事后复查辨认

[§100，第 138–139 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=30>)

> Der Botaniker

植物学家常凭直观认出眼前植物的种属，事后可以列出看见的特征，按特征复查。卡尔纳普借此说明理性重构所要保留的东西。

### 3290

概念与条件　[`recognitionCheck`](../../PhilosophyLean/LanguageConstruction.lean#L5428)

一张有限特征表能恰好认出给定种，当且仅当种内各株逐项通过，每株种外植物至少有一项失败。

~~~text
∀(A, E : 𝒰) (look : E → A → 𝔹) (signs : List(A)) (kind : ClassOf(E)) . (∀(x : E) . checkSigns(look, signs, x) = true ↔ kind(x)) ↔ (∀(x : E) . kind(x) ⟶ (∀(a : A) . a ∈ signs ⟶ look(x, a) = true)) ∧ (∀(x : E) . ¬kind(x) ⟶ (∃(a : A) . a ∈ signs ∧ look(x, a) = false))
~~~

**范围**　各项判断取布尔值。这种复查不要求直观辨认当时也逐项作了推论。

## 把已得关系写回各项的描述

[§§101–102，第 139–143 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=33>)

> Bestandsliste der Grundrelation(en)

设想把取得材料与加工分开，体验都可留存并任意编号。A 手上有基本关系的有序对清单，知道这个关系所指的解说者却不掌握具体清单。每得一种新关系或类，还可以把归属写回参与项的记录。

### 3291

概念与条件　[`retainEnough`](../../PhilosophyLean/LanguageConstruction.lean#L5455)

对记录情形的判断可由清单表示的关系外延决定，当且仅当任两情形列出同样的有序对便给同样判断。

~~~text
∀(A, E : 𝒰) (record : E → List(A × A)) (p : ClassOf(E)) . (∃(f : ClassOf(Rel(A))) . ∀(x : E) . p(x) ↔ f(Listed(record(x)))) ↔ (∀(x, y : E) . (∀(a, b : A) . ⟨a, b⟩ ∈ record(x) ↔ ⟨a, b⟩ ∈ record(y)) ⟶ (p(x) ↔ p(y)))
~~~

**范围**　编号固定，次序和重复次数无关。这里给出外延性质的存在条件，未给 A 计算它的步骤。

### 3292

推论　[`recordBack`](../../PhilosophyLean/LanguageConstruction.lean#L5472)

能判定编号相等时，从 x 出发筛到 y 当且仅当原表有 (x,y)，反向筛到 y 当且仅当有 (y,x)。在 x 的归属表中读到类名 b 当且仅当有一行名为 b 且含 x。

~~~text
∀(A, B : 𝒰) (inst : DecidableEq(A)) (pairs : List(A × A)) (classes : List(B × List(A))) (x, y : A) (b : B) . (y ∈ outgoing(pairs, x) ↔ Listed(pairs, x, y)) ∧ (y ∈ incoming(pairs, x) ↔ Listed(pairs, y, x)) ∧ (b ∈ memberships(classes, x) ↔ (∃(row : List(A)) . ⟨b, row⟩ ∈ classes ∧ x ∈ row))
~~~

**范围**　后一项允许类名重用，只要求找到一行作证。

### 3508

辅助引理　[`appendMember`](../../PhilosophyLean/LanguageConstruction.lean#L5488)

某项出现在两表接成的长表中，当且仅当它至少在一张原表里。

~~~text
∀(A : 𝒰) (x : A) (u, v : List(A)) . x ∈ u ++ v ↔ x ∈ u ∨ x ∈ v
~~~

**范围**　两表都有也算出现，不比较出现次数。

### 3293

推论　[`moreDescription`](../../PhilosophyLean/LanguageConstruction.lean#L5494)

把同一种关系的两批记录接起来，各点的后项取两批后项的并，前项也相应取并。

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (u, v : List(A × A)) (x, y : A) . (y ∈ outgoing(u ++ v, x) ↔ y ∈ outgoing(u, x) ∨ y ∈ outgoing(v, x)) ∧ (y ∈ incoming(u ++ v, x) ↔ y ∈ incoming(u, x) ∨ y ∈ incoming(v, x))
~~~

**范围**　合并后的表本身不再标明来源。这里合并的是同一种关系。若新得的是另一关系，写回时还要保留关系名。

## 为准分析准备适用的关系

[§§103–104，第 143–145 页，第 1–9 条](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=35>)

> Konstitutionsregeln

清单中的实际配对决定关系具有什么性质。卡尔纳普试列若干通用于不同层次的做法，先取关系域，再按对称、自反、传递及经链能否连通全域选择步骤。书中把全域任意两点都能相通的链关系称为平凡的。

### 3288

概念与条件　[`fieldOfList`](../../PhilosophyLean/LanguageConstruction.lean#L599)

某项属于表中关系的域，当且仅当表中至少有一对以它为首项或末项。

~~~text
∀(A : 𝒰) (pairs : List(A × A)) (x : A) . Field(Listed(pairs), x) ↔ (∃(p : A × A) . p ∈ pairs ∧ (π₁(p) = x ∨ π₂(p) = x))
~~~

**范围**　这是第 1 条在同类项关系上的落实。没有出现的编号不会自动进入关系域。

### 3294

推论　[`prepareCases`](../../PhilosophyLean/LanguageConstruction.lean#L5560)

对任意同类型两项间的关系，依第 2 至 6 条补逆向、补同一或取链，已经合用时保留原关系，总可得到对称自反的关系。

~~~text
∀(A : 𝒰) (p : Rel(A)) . ∃(q : Rel(A)) . Prepare(p, q) ∧ IsSymmetric(q) ∧ reflOn(q)
~~~

**范围**　Lean 在整个给定类型上检验自反和全域可达。对应书中关系域时要先限到参与项。

### 3295

反例　[`ruleFour`](../../PhilosophyLean/LanguageConstruction.lean#L5515)

两点只连异项，双向皆有，恰好对称、不自反、不传递且链遍及全域。补同一后已传递。

~~~text
[p : 𝔹 → 𝔹 → Prop ≔ λ(x, y : 𝔹) . x ≠ y] IsSymmetric(p) ∧ ¬reflOn(p) ∧ ¬transitive(p) ∧ trivialChain(p) ∧ (∀(x : 𝔹) . Field(p, x)) ∧ transitive(withId(p))
~~~

**范围**　第 4 条说补后仍不传递。此例补后应直接走第 9 条。

### 3296

概念与条件　[`ruleFourCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L5539)

补同一后传递，当且仅当原来每一条两步路只要首尾不同就已有首尾间的直接边。

~~~text
∀(A : 𝒰) (p : Rel(A)) . transitive(withId(p)) ↔ (∀(x, y, z : A) . p(x, y) ⟶ p(y, z) ⟶ x ≠ z ⟶ p(x, z))
~~~

**范围**　首尾相同的一切缺边都由补同一消去。保留一个异端缺边才可断定补后仍不传递。

### 3297

推论　[`ruleSix`](../../PhilosophyLean/LanguageConstruction.lean#L5509)

对称又传递的关系对每个实际参与配对的项都自反。

~~~text
∀(A : 𝒰) (p : Rel(A)) . IsSymmetric(p) ⟶ transitive(p) ⟶ (∀(x : A) . Field(p, x) ⟶ p(x, x))
~~~

**范围**　沿一对转回即可。限在关系域内，第 6 条另要求不自反的情形不会出现。

### 3298

推论　[`ruleSelection`](../../PhilosophyLean/LanguageConstruction.lean#L5582)

准备后重验传递性。可得自反对称的结果，或仍不传递而链通全域，或已经传递且每一点所在的圈唯一，正是它的关系后项类。

~~~text
∀(A : 𝒰) (p : Rel(A)) . ∃(q, r : Rel(A)) . Prepare(p, q) ∧ Analyse(q, r) ∧ IsSymmetric(r) ∧ reflOn(r) ∧ (¬transitive(r) ∧ trivialChain(r) ∨ transitive(r) ∧ (∀(x : A) . Circle(r, r(x)) ∧ (∀(k : ClassOf(A)) . Circle(r, k) ⟶ k(x) ⟶ k = r(x))))
~~~

**范围**　不传递且链未通全域时依第 7 条先取链。这里覆盖列出的做法，§105 从最高原则推出一般规则的设想仍悬置。

## 准成分之间的邻近

[§104，第 10–15 条，第 145 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=36>)

> Quasibestandteile ihrer Elemente

圈间很少重叠时，第 10 条直接取圈作准成分。有系统的大量重叠则转到第 11 条取细分的类。第 12 条要求两成分的项跨类全都相关，才据以取得邻近，再取链、分区、确定维数。

### 3299

推论　[`noCrossingCircles`](../../PhilosophyLean/LanguageConstruction.lean#L5599)

对称关系下两个相似圈跨圈各项都相通，当且仅当这两圈相同。

~~~text
∀(A : 𝒰) (p : Rel(A)) . IsSymmetric(p) ⟶ (∀(k, l : ClassOf(A)) . Circle(p, k) ⟶ Circle(p, l) ⟶ (allAcross(p, k, l) ↔ k = l))
~~~

**范围**　若照第 10 条保留整圈，第 12 条连不起不同的圈。§85 中不同质的联系因而与前面的细分有关。

## 在引入经验关系以前

[§§106–107，第 147–150 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=40>)

> Unvereinbarkeit zweier Aussagen

本编区分由定义得出的定理和需要查清单的定理。引入 Er 之前，卡尔纳普从两句不相容及命题函数对所有变项值有效开始，先列否定、各联结、同一和存在，随后才谈类、关系和数学对象。

### 3300

推论　[`firstConnectives`](../../PhilosophyLean/LanguageConstruction.lean#L5622)

把不相容读成不能同真，句子同自身不相容给否定，再组合可得合取和析取。并非一概不满足给存在，x 的每一性质也都属于 y 给出且只给出 x＝y。

~~~text
∀(E : 𝒰) (p, q : Prop) (f : E → Prop) (x, y : E) . (clash(p, p) ↔ ¬p) ∧ (clash(clash(p, q), clash(p, q)) ↔ p ∧ q) ∧ (clash(clash(p, p), clash(q, q)) ↔ p ∨ q) ∧ (¬(∀(t : E) . clash(f(t), f(t))) ↔ (∃(t : E) . f(t))) ∧ ((∀(g : E → Prop) . g(x) ⟶ g(y)) ↔ x = y)
~~~

**范围**　推导借助经典逻辑。同一的逆推可用「等于 x」作性质。数学诸对象的后续构造不在这五项中。

## 清单里哪些项属于基本体验

[§§108–110，第 150–152 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=42>)

> Die Grundelemente

A 先检查 Er 表有没有同时收进两个方向。L1 的非对称要查实际清单。§109 以表中参与配对的项为基本体验，§110 再加入反向对和这些项的同一对，L2、L3 随定义得到。

### 3301

推论　[`listAsymmetry`](../../PhilosophyLean/LanguageConstruction.lean#L5644)

逐对检查其逆对不在表中，程序通过当且仅当表中关系非对称。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (pairs : List(E × E)) . checkL1(pairs) = true ↔ (∀(x, y : E) . Listed(pairs, x, y) ⟶ ¬Listed(pairs, y, x))
~~~

**范围**　自对的逆就是自己，故任一自对也使检查失败。程序要求可判编号相等。

### 3509

辅助引理　[`endpointList`](../../PhilosophyLean/LanguageConstruction.lean#L5653)

逐行取第一项和第二项，合表中出现某项当且仅当它在原关系域中。

~~~text
∀(E : 𝒰) (pairs : List(E × E)) (x : E) . x ∈ endpoints(pairs) ↔ Field(Listed(pairs), x)
~~~

**范围**　关系域取前域与后域的并，清单可以保留重复项。

### 3302

推论　[`buildAe`](../../PhilosophyLean/LanguageConstruction.lean#L5664)

补表所得的对恰是原有的、倒过来的，或域内同一项与自己组成的对。

~~~text
∀(E : 𝒰) (pairs : List(E × E)) (x, y : E) . Listed(completePairs(pairs), x, y) ↔ Listed(pairs, x, y) ∨ Listed(pairs, y, x) ∨ x = y ∧ Field(Listed(pairs), x)
~~~

**范围**　即使清单外还有别的可用编号，也不为它们添自对。

### 3510

推论　[`onActualField`](../../PhilosophyLean/LanguageConstruction.lean#L5681)

先把两项限在原表关系域中，补表的成员检验就等于在这个较小类型上按定义判 Ae。

~~~text
∀(E : 𝒰) (pairs : List(E × E)) (x, y : Experience(Listed(pairs))) . Listed(completePairs(pairs), val(x), val(y)) ↔ Ae(restrictEr(Listed(pairs)), x, y)
~~~

**范围**　这一步把清单的局部同一和程序定义中的类型全体同一接起来。

### 3303

推论　[`partialSimilarity`](../../PhilosophyLean/LanguageConstruction.lean#L624)

给定类型上将任意 Er 同逆向及该类型的同一合并，Ae 对称且处处自反。

~~~text
∀(E : 𝒰) (Er : Rel(E)) . IsSymmetric(Ae(Er)) ∧ (∀(x : E) . Ae(Er, x, x))
~~~

**范围**　取基本体验作类型时才正好是 L2、L3。证明不使用 L1。

### 3488

推论　[`tableMatchesAe`](../../PhilosophyLean/LanguageConstruction.lean#L1212)

有可判相等时，查布尔表的正反两项并查同一，所得肯定答复恰好对应 Ae。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (w : edgeTable(E)) (x, y : E) . simTable(w, ⟨x, y⟩) = true ↔ Ae(λ(a, b : E) . w(⟨a, b⟩) = true, x, y)
~~~

**范围**　表已对每一对给出真假。与 3302 对照，论域已定，无须再筛参与项。

## 从两两相似的类中删去真子类

[§111，第 152 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=43>)

> Ähnlichkeitskreise

A 从单元类、二元类逐层列出内部两两局部相似的类，删去真包含在别类中的候选。余下的圈重新编号。这里把整批比较与尝试再加一点的办法对读。

### 3305

概念与条件　[`pruneExactly`](../../PhilosophyLean/LanguageConstruction.lean#L5691)

若关系对称自反，一类是圈，当且仅当内部两两相关且任何内部两两相关的扩张都没有新成员。

~~~text
∀(E : 𝒰) (r : Rel(E)) . IsSymmetric(r) ⟶ reflOn(r) ⟶ (∀(k : ClassOf(E)) . Circle(r, k) ↔ clique(r, k) ∧ (∀(l : ClassOf(E)) . clique(r, l) ⟶ Included(k, l) ⟶ Included(l, k)))
~~~

**范围**　向圈外试加一点时，对称和自反保证新旧两向及新点对自身都合格。

### 3511

辅助引理　[`enumerateAll`](../../PhilosophyLean/LanguageConstruction.lean#L5710)

给一列可判相等的项和任一布尔标记，候选表中有一行正好选中既在原列又标真的项。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (xs : List(E)) (p : E → 𝔹) . ∃(row : E → 𝔹) . row ∈ choices(xs) ∧ (∀(x : E) . row(x) = true ↔ x ∈ xs ∧ p(x) = true)
~~~

**范围**　原列之外一律不选。断言至少出现一行。

### 3512

推论　[`listCircles`](../../PhilosophyLean/LanguageConstruction.lean#L5740)

用有限全域清单枚举并筛选，对任一布尔关系表，保留一行当且仅当该行的真项形成一个圈。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (cs : Census(E)) (edge : E → E → 𝔹) (row : E → 𝔹) . row ∈ circles(rows(cs), edge) ↔ Circle(λ(x, y : E) . edge(x, y) = true, λ(x : E) . row(x) = true)
~~~

**范围**　程序逐点对照「是成员」与「和全体成员相关」。与原书按真包含删除等价的条件由 3305 给出。

### 3306

推论　[`circlesFromMemory`](../../PhilosophyLean/LanguageConstruction.lean#L5767)

若有完整无重的有限清单且每项都参与 Er 配对，用补好的关系表筛选，得到的各行恰好表示全部 Ae 圈。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (cs : Census(E)) (pairs : List(E × E)) (row : E → 𝔹) . (∀(x : E) . Field(Listed(pairs), x)) ⟶ (row ∈ circles(rows(cs), λ(x, y : E) . decide(⟨x, y⟩ ∈ completePairs(pairs))) ↔ Circle(Ae(Listed(pairs)), λ(x : E) . row(x) = true))
~~~

**范围**　若类型中有未配对的编号，应先作 3510 的限制，否则两种补同一方法不齐。

### 3304

推论　[`pullCircle`](../../PhilosophyLean/LanguageConstruction.lean#L649)

沿保存并反映关系的双射，把目标一侧的圈按原编号取回，得到的仍是圈。

~~~text
∀(A, B : 𝒰) (R : Rel(A)) (S : Rel(B)) (i : RelationIso(R, S)) (K : ClassOf(B)) . Circle(S, K) ⟶ Circle(R, λ(x : A) . K(forward(i, x)))
~~~

**范围**　满射性保证检验极大性时不会遗漏目标侧的候选项。

### 3307

反例　[`extraSurvives`](../../PhilosophyLean/LanguageConstruction.lean#L5782)

第 3258 项为检验 §70 的构造而另设的红蓝、红绿、蓝绿三件混色样本通过了真包含筛选，仍无一种颜色贯穿全组。

~~~text
(clique(share(wears), mixedOnly) ∧ (∀(k : ClassOf(Swatch)) . clique(share(wears), k) ⟶ Included(mixedOnly, k) ⟶ Included(k, mixedOnly))) ∧ ¬(∃(d : Hue) . ∀(x : Swatch) . mixedOnly(x) ⟶ wears(x, d))
~~~

**范围**　筛选正确实现成圈条件。要把每个圈认成一个原有颜色，还欠 3494 的全圈共色条件。

## §112 的半数条件

[§112，1966 年版第 153 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=87>)

> mindestens zur Hälfte

§112 的构造式以交集的项数除以候选类的项数，写大于二分之一。紧接的改述写至少一半。达到门槛时，候选类须整个包含在该圈内。虚构的构造也保留了等号，那里比较的是两圈的交叠。

### 3477

辅助引理　[`tallyMono`](../../PhilosophyLean/LanguageConstruction.lean#L761)

若前类的成员都在后类里，按同一张表逐项计数，前类出现的次数不超过后类。

~~~text
∀(A : 𝒰) (P, Q : ClassOf(A)) . Included(P, Q) ⟶ (∀(xs : List(A)) . tally(P, xs) ≤ tally(Q, xs))
~~~

**范围**　重项不妨碍这个不等式。解释成类的基数时另用遍历全域且无重复的表。

### 3308

概念与条件　[`exactHalfSeparates`](../../PhilosophyLean/LanguageConstruction.lean#L669)

计数为 n 与 2n 时，文字的比较式成立，印出的严格不等式不成立。

~~~text
∀(n : ℕ) . Meets(prose, n, 2 · n) ∧ ¬Meets(formula, n, 2 · n)
~~~

**范围**　Lean 比较交叉相乘后的自然数。解释成恰占一半须再取 n 大于零。

### 3471

推论　[`proseImpliesFormula`](../../PhilosophyLean/LanguageConstruction.lean#L690)

通过文字版两条件的类必通过公式版。

~~~text
∀(E : 𝒰) (c : Census(E)) (R : Rel(E)) (K : ClassOf(E)) . QualityTest(prose, c, R, K) ⟶ QualityTest(formula, c, R, K)
~~~

**范围**　严格过半的圈已在至少一半的检查范围内，逐点排除外项的第二条件相同。

## 相似圈的切分与质类的条件

[§112，1966 年版第 153–154 页，参看 §81](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=87>)

> mindestens die Hälfte des einen

A 把相交达一圈半数的两圈分成公共部分和两块余部，再拿所得各块同圈比较。下面把起初的圈和每次切出的非空真部分都列为可得。切分时容许用相交两方中任一方作分母，验收候选类时则始终用候选类作分母。

### 3513

推论　[`littleOverlap`](../../PhilosophyLean/LanguageConstruction.lean#L5821)

在左右两圈只共有 2 的六点例中，若一个圈与另一圈的交叠达到所定比例，两圈必相同。

~~~text
∀(m : Threshold) (k, l : ClassOf(Fin(6))) . Circle(Ae(memory), k) ⟶ Circle(Ae(memory), l) ⟶ significant(m, six, k, l) ⟶ k = l
~~~

**范围**　相异时只占三分之一或四分之一，两种读法都不够。

### 3514

推论　[`unsplitRings`](../../PhilosophyLean/LanguageConstruction.lean#L5829)

在这个六点例里，能由起始和反复切分得到的类恰好是原有的圈。

~~~text
∀(mode : Threshold) (k : ClassOf(Fin(6))) . Fragment(mode, six, Ae(memory), k) ↔ Circle(Ae(memory), k)
~~~

**范围**　相异的圈不够切，同一圈切不出非空真部分。无从开始第一步。

### 3309

反例　[`missedByCutting`](../../PhilosophyLean/LanguageConstruction.lean#L5843)

两种门槛下都有成员恰为 {2} 的质类，但它并非这样可得的部分。

~~~text
∀(mode : Threshold) . ∃(q : Sample(mode)) . members(q) = coreSet ∧ ¬Fragment(mode, six, Ae(memory), members(q))
~~~

**范围**　按 3498，交集自身很小，拿它作分母时却完全落在两圈内。这里漏掉了通过条件的类。

### 3515

例证　[`trioRings`](../../PhilosophyLean/LanguageConstruction.lean#L5858)

以真、假和未定作三项，只令真与假不相容。两个圈各含未定与另一项。

~~~text
∀(k : ClassOf(Trio)) . Circle(harmony, k) ↔ k = branch(false) ∨ k = branch(true)
~~~

**范围**　两圈均为二元，恰共享一半，适合直接考察等号的作用。

### 3310

反例　[`halfAtWork`](../../PhilosophyLean/LanguageConstruction.lean#L5872)

含假与未定的圈通过严格版却未通过含等号版。按含等号版切去共同项得到的单元类，两版验收都不通过。

~~~text
QualityTest(formula, trio, harmony, branch(false)) ∧ ¬QualityTest(prose, trio, harmony, branch(false)) ∧ Fragment(prose, trio, harmony, λ(x : Trio) . branch(false, x) ∧ ¬branch(true, x)) ∧ (∀(mode : Threshold) . ¬QualityTest(mode, trio, harmony, λ(x : Trio) . branch(false, x) ∧ ¬branch(true, x)))
~~~

**范围**　这次切出的是额外的类。凡含这个单元类的圈都收进未定，无法按第二条件把未定排掉。

## 全域候选类与 L4 的自反性

[§§112–114，1966 年版第 153–154 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=88>)

> Aq ist symmetrisch und reflexiv

Aq 要求两类全部交叉配对都满足 Ae。书中把 Aq 对称且自反列作分析的 L4。为使一类与自身相似，需类内每对都满足 Ae。核查这一步时要留意 §112 的第二条件能否取得一个含全类的圈。

### 3472

推论　[`coverOfOutsider`](../../PhilosophyLean/LanguageConstruction.lean#L696)

只要一个通过两条件的类还有至少一个外项，就有一个相似圈覆盖全类。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (R : Rel(E)) (K : ClassOf(E)) . QualityTest(m, c, R, K) ⟶ (∃(x : E) . ¬K(x)) ⟶ (∃(L : ClassOf(E)) . Circle(R, L) ∧ Included(K, L))
~~~

**范围**　拿这个外项去用第二条件即可。若候选类是全域，就找不到这样的外项。

### 3478

例证　[`smallCircle`](../../PhilosophyLean/LanguageConstruction.lean#L772)

把六次体验改排为三个互不相交的有向对，补逆对和自对。任一相似圈至多有两项。

~~~text
∀(L : ClassOf(Fin(6))) . Circle(Ae(threePairs), L) ⟶ tally(L, rows(six)) ≤ 2
~~~

**范围**　没有跨对的 Ae 边。这里的六点例与交于 2 的两圈例用的是不同的 Er。

### 3311

反例　[`fullClassCounterexample`](../../PhilosophyLean/LanguageConstruction.lean#L789)

新例每点都参与配对，Er 非对称。全域类通过文字的两条件，却有不相似的成员。

~~~text
(∀(x : Fin(6)) . Field(threePairs, x)) ∧ (∀(x, y : Fin(6)) . threePairs(x, y) ⟶ ¬threePairs(y, x)) ∧ QualityTest(prose, six, Ae(threePairs), λ(x : Fin(6)) . ⊤) ∧ ¬(∀(x, y : Fin(6)) . Ae(threePairs, x, y))
~~~

**范围**　各圈都不到六项的一半，第一条件无须整类纳入，第二条件没有外项。三对互不连通，Ae 的链没有遍及全域，因而这里也没有用到 §104 第 8 条的全部前提。单用两条件得不到 L4 的自反性。

### 3312

推论　[`qualityReflexive`](../../PhilosophyLean/LanguageConstruction.lean#L717)

把质类限于非空且有圈覆盖的合格类，每一质类都与自身相似。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (R : Rel(E)) (q : Quality(m, c, R)) . Aq(q, q)
~~~

**范围**　证明只用覆盖及圈内两两相似。覆盖是依切分场景另加的限制，不能算作 §112 两个条件已有的结论。

### 3474

推论　[`qualitySymmetric`](../../PhilosophyLean/LanguageConstruction.lean#L725)

若体验相似对称，按全部交叉对定义的 Aq 也对称。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (R : Rel(E)) . IsSymmetric(R) ⟶ IsSymmetric(Aq[E:=E,m:=m,c:=c,R:=R])
~~~

**范围**　把两个任取的体验交换即可。这一半的 L4 无须借覆盖。

## 局部相同的两个记法

[§113，1966 年版第 154 页，参看 §116 第 155–156 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=88>)

> zu der beide gehören

§113 的式子从体验沿成员关系进入某一质类，再沿逆向成员关系回到另一次体验。纸页上可辨出两次成员关系的方向。到 §116 又可把中间的同一质类从两次体验各自的个别感觉上读出。

### 3473

推论　[`partialEqualityImpliesSimilarity`](../../PhilosophyLean/LanguageConstruction.lean#L721)

两次体验若局部相同，则满足建圈时所用的关系。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (R : Rel(E)) (x, y : E) . Gl(m, c, R, x, y) ⟶ R(x, y)
~~~

**范围**　共同质类受同一个圈覆盖。取该关系为 Ae 就得到 Gl 蕴含局部相似。

### 3313

概念与条件　[`decompositionRelation`](../../PhilosophyLean/LanguageConstruction.lean#L5905)

x 与 y 局部相同，当且仅当从 x、y 的第一种分解中各取一个感觉，能使两者的质相同。

~~~text
∀(E : 𝒰) (x, y : E) (mode : Threshold) (cs : Census(E)) (p : Rel(E)) . Gl(mode, cs, p, x, y) ↔ (∃(u, v : Sensation(mode, cs, p)) . firstKind(mode, cs, p, x, u) ∧ firstKind(mode, cs, p, y, v) ∧ quality(u) = quality(v))
~~~

**范围**　两个感觉可以是同一个，条件没有要求 x、y 相异。

## 由质类取感觉类

[§115，第 155 页，参看 §§85–86](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=46>)

> Abstraktionsklassen der Aq-Kette

先把逐对相似的质用链连接，再按可达性取抽象类。得到各感觉领域之后，原书才用各点所处的五维排列挑出视觉。维数判别的条件另见 3275。

### 3475

推论　[`senseCircle`](../../PhilosophyLean/LanguageConstruction.lean#L731)

体验相似对称时，从任一质类沿 Aq 链可达的全部质类组成相对于链关系的圈。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (R : Rel(E)) . IsSymmetric(R) ⟶ (∀(q : Quality(m, c, R)) . Circle(Chain(Aq), Sense(q)))
~~~

**范围**　Aq 自反靠 3312 的覆盖，链的对称靠 3474 和链可逆。

### 3314

推论　[`senseFromEr`](../../PhilosophyLean/LanguageConstruction.lean#L736)

取 Er 生成的 Ae 为底层相似关系，从任一合格且有圈覆盖的质类出发，所得感觉类都是 Aq 链的一个圈。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (Er : Rel(E)) (q : Quality(m, c, Ae(Er))) . Circle(Chain(Aq), Sense(q))
~~~

**范围**　这里用定义已给的 Ae 对称。还没有用五维条件挑出哪一类是视觉。

## 一次体验的两种分解

[§116，1966 年版第 155–156 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=89>)

> Zerlegungsklasse zweiter Art

给个别感觉记下它的体验与质。凭体验相同定义同时，由此得第一种分解。只列包含这次体验的全体质类，得到第二种分解。

### 3476

概念与条件　[`decomposition`](../../PhilosophyLean/LanguageConstruction.lean#L746)

体验 x 属于质类 q，当且仅当有一个个别感觉的体验为 x、质为 q。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (R : Rel(E)) (x : E) (q : Quality(m, c, R)) . members(q, x) ↔ (∃(a : Sensation(m, c, R)) . experience(a) = x ∧ quality(a) = q)
~~~

**范围**　组成有序对时必须有这次归属的根据，不能任意把体验和质配在一起。

### 3315

推论　[`twoDecompositions`](../../PhilosophyLean/LanguageConstruction.lean#L5915)

给定一个个别感觉，同次体验的全部感觉构成同时关系的圈。一个质列入这次体验的第二种分解，当且仅当有且只有一个同时的感觉有该质。

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) (a : Sensation(m, c, r)) . Circle(simultaneous, firstKind(m, c, r, experience(a))) ∧ (∀(q : Quality(m, c, r)) . secondKind(m, c, r, experience(a), q) ↔ (∃(b : Sensation(m, c, r)) . Describes(λ(u : Sensation(m, c, r)) . simultaneous(a, u) ∧ quality(u) = q, b)))
~~~

**范围**　唯一性来自配对的两项都已固定。起点是已有感觉的一次体验。

### 3316

例证　[`repeatedProfile`](../../PhilosophyLean/LanguageConstruction.lean#L5936)

在两圈交于 2 的模型中，0 与 1 的第二种分解相同，第一种分解却都非空且互不相交。

~~~text
∀(mode : Threshold) . secondKind(mode, six, Ae(memory), 0) = secondKind(mode, six, Ae(memory), 1) ∧ (∃(a : Sensation(mode, six, Ae(memory))) . firstKind(mode, six, Ae(memory), 0, a)) ∧ (∃(a : Sensation(mode, six, Ae(memory))) . firstKind(mode, six, Ae(memory), 1, a)) ∧ ¬(∃(a : Sensation(mode, six, Ae(memory))) . firstKind(mode, six, Ae(memory), 0, a) ∧ firstKind(mode, six, Ae(memory), 1, a))
~~~

**范围**　没有圈能把 0 与 1 分开。第二条件于是让每一合格质类也同收同舍这两项，体验编号仍不同。

## 感觉类的定义代入

[§119 式 (1)–(3)，1966 年版第 158–159 页，对照 §112 第 153 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=90>)

> die einzige nichtlogische Konstante

§119 用式 (1)–(3) 逐层代入 Aq、质类、相似圈和 Ae 的定义。式 (3) 把候选类改名为 ζ，排除外项处仍印 α ⊂ δ。依 §112，以下用 ζ ⊂ δ 保持代入前的约束，并沿用非空、有圈覆盖的限制。模型把 Er 的两种方向与域内同一合成 Ae。

### 3518

概念与条件　[`rawRing`](../../PhilosophyLean/LanguageConstruction.lean#L6134)

直接拿 Er、其逆与同一检验一类是否成圈，和先组成 Ae 再检验等价。

~~~text
∀(E : 𝒰) (er : Rel(E)) (k : ClassOf(E)) . rawCircle(er, k) ↔ Circle(Ae(er), k)
~~~

**范围**　内部全配对及排除可添外项两项都一起改写。

### 3519

概念与条件　[`baseCandidate`](../../PhilosophyLean/LanguageConstruction.lean#L6137)

以 Er 展开的候选条件成立，当且仅当这组体验是某个质类的全体成员。

~~~text
∀(E : 𝒰) (m : Threshold) (cs : Census(E)) (er : Rel(E)) (k : ClassOf(E)) . rawCandidate(m, cs, er, k) ↔ (∃(a : Qry(m, cs, er)) . k = members(a))
~~~

**范围**　条件包括全类非空、按固定门槛验交叠、逐点排除外项及有圈覆盖。沿用这个版本才可逐项代回。

### 3520

推论　[`sameMembers`](../../PhilosophyLean/LanguageConstruction.lean#L6146)

在同一 Er、清单和半数标准下，若两质类的成员完全相同，则两质类相同。

~~~text
∀(E : 𝒰) (m : Threshold) (cs : Census(E)) (er : Rel(E)) (a, b : Qry(m, cs, er)) . members(a) = members(b) ⟶ a = b
~~~

**范围**　记录中其余各项都是这些成员满足条件的证明，不再区分质类。

### 3521

推论　[`eraseAq`](../../PhilosophyLean/LanguageConstruction.lean#L6155)

先构成两个质类再查 Aq，与对两组体验各验候选条件再直接查每一交叉对，所得关系相等。

~~~text
∀(E : 𝒰) (mode : Threshold) (c : Census(E)) (p : Rel(E)) . highEdge(mode, c, p) = rawEdge(mode, c, p)
~~~

**范围**　候选条件分别作用在两组体验上。若两次都拿第一组去验覆盖与排除，改写就会改变关系。

### 3522

概念与条件　[`eraseChain`](../../PhilosophyLean/LanguageConstruction.lean#L6166)

两组体验由上层相似关系的链接通，当且仅当它们各是一个质类的成员集且这两质类同属一个感觉类。

~~~text
∀(E : 𝒰) (m : Threshold) (cs : Census(E)) (er : Rel(E)) (k, l : ClassOf(E)) . Chain(highEdge(m, cs, er), k, l) ↔ (∃(a, b : Qry(m, cs, er)) . k = members(a) ∧ l = members(b) ∧ Sense(a, b))
~~~

**范围**　在两段链的接头处，成员相同即可由 3520 认作同一个质类。

### 3323

推论　[`eliminateSenses`](../../PhilosophyLean/LanguageConstruction.lean#L6192)

把感觉类都表示成体验类的类，所得全体等于直接用展开后的 Er 条件连成的各分区。

~~~text
∀(E : 𝒰) (mode : Threshold) (c : Census(E)) (p : Rel(E)) . senseFamily(mode, c, p) = components(rawEdge(mode, c, p))
~~~

**范围**　每个分区从自身满足关系的项起步。这里核验的是按 §112 统一约束后的代回，印字所生的差异见补证。

## 把颜色体三维的判断代回

[§119 式 (4)–(5)，1966 年版第 159–160 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=90>)

> Dreidimensionalität des Farbkörpers

L6 说按邻色关系排成的颜色体有齐性维数三。卡尔纳普让 Q 暂代 Aq、ν 暂代 Fre 圈的全体，以缩短式子。代回保留判断的真值。第 160 页还提醒，即使在这样的低层次，实际写出的式子已经很长。

### 3324

推论　[`eliminateL6`](../../PhilosophyLean/LanguageConstruction.lean#L6254)

直接按邻色关系判三维，等价于存在 Q 和 ν 满足展开的两个限定等式并使同一维数判断成立。

~~~text
∀(E : 𝒰) (mode : Threshold) (c : Census(E)) (p : Rel(E)) (five : DzFive(ClassOf(E))) (dim : Homogeneous(ClassOf(E))) . dim(3, colourGraph(mode, c, p, five)) ↔ expressionFive(mode, c, p, five, dim)
~~~

**范围**　式 (5) 的 α 也依 §112 读回 ζ。点上五维及齐性维数是外给的判据，视觉项补同一步。位置取非空余类沿用 §117，式 (5) 在写差集时未重述这项限制。定理没有测出任何实际维数。

### 3485

推论　[`sameAeConverse`](../../PhilosophyLean/LanguageConstruction.lean#L1039)

把 Er 每对都倒过来再取 Ae，所得 Ae 不变。

~~~text
∀(E : 𝒰) (r : Rel(E)) . Ae(r) = Ae(converse(r))
~~~

**范围**　两方向在析取中的位置交换，同一项保留。

### 3325

推论　[`reversedVisualTest`](../../PhilosophyLean/LanguageConstruction.lean#L6266)

固定阈值读法、计数、点上五维与齐性维数的判据。反转 Er 后，感觉类全体相同，§119 将 L6 展开的式 (5)（expressionFive）在反转前后同真同假。

~~~text
∀(E : 𝒰) (mode : Threshold) (c : Census(E)) (p : Rel(E)) (five : DzFive(ClassOf(E))) (dim : Homogeneous(ClassOf(E))) . senseFamily(mode, c, p) = senseFamily(mode, c, converse(p)) ∧ (expressionFive(mode, c, p, five, dim) ↔ expressionFive(mode, c, converse(p), five, dim))
~~~

**范围**　这条构造线经过 Ae，已经丢掉回忆的方向。时间构造要回到原来的 Er。

## 初步时序中的环

[§120，第 160–161 页，参看 §87](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=51>)

> vorläufige Zeitordnung

卡尔纳普用 Er 的链表示初步的较早关系，说它传递、反自反，尚未使所有相异项可比。把方向理解为真实的较早提供了无环根据，若只拿 L1 来算，还需核对这一步。

### 3326

反例　[`asymmetryInsufficient`](../../PhilosophyLean/LanguageConstruction.lean#L888)

三点有向环的每条边都没有反向边，仍有从 0 回到 0 的正长链。

~~~text
(∀(x, y : Fin(3)) . cycle3(x, y) ⟶ ¬cycle3(y, x)) ∧ Chain(cycle3, 0, 0)
~~~

**范围**　这是只假定 L1 时的反例。若已给严格递增的时读数，则 3482 会排除该例。

### 3327

概念与条件　[`noLoop`](../../PhilosophyLean/LanguageConstruction.lean#L6281)

没有任何项能沿正长链返回自己，当且仅当已有从一项到另一项的链就没有逆向的链。

~~~text
∀(E : 𝒰) (p : Rel(E)) . (∀(x : E) . ¬Chain(p, x, x)) ↔ (∀(x, y : E) . Chain(p, x, y) ⟶ ¬Chain(p, y, x))
~~~

**范围**　双向可达接成环，环自身已违反非对称。无环后仍可能有 3277 中未排先后的两项。

## 把 Er 换成变元 R

[§§121–122，1966 年版第 161–162 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=91>)

> durch eine Variable, etwa R

把已经代回的表达式中的 Er 换成变元 R，用所得结果作前项、R 作后项，便是这个对象的推导关系。第 161 页感觉类的例子沿用第 159 页的 α 字样。这里同样依 §112 处理。§122 至此收束按多种语言并列写出的具体例子。

### 3328

推论　[`recoverSenseFamily`](../../PhilosophyLean/LanguageConstruction.lean#L6291)

固定清单和半数读法，每个 R 唯一确定一族感觉类。把 R 反向，这一族仍同它满足推导关系。

~~~text
∀(E : 𝒰) (mode : Threshold) (c : Census(E)) (p : Rel(E)) . Describes(λ(k : ClassOf(ClassOf(ClassOf(E)))) . derivation(mode, c, k, p), senseFamily(mode, c, p)) ∧ derivation(mode, c, senseFamily(mode, c, p), converse(p))
~~~

**范围**　唯一性针对给定的后项。要由感觉类全体倒推出 R，则反向关系已经可能给同一结果。

## 侧面与整个可见世界的构造

[§§123–124，第 163–165 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=55>)

> möglichen Aspekte

到中层，书中改用概要说明。罗素的方案还取可能的侧面。从基本体验起步要先构成那些未给的侧面，卡尔纳普于是尝试一并构成包含各个过程的时空世界。以下只以各观察点露出的部分来试验辨别力。

### 3329

概念与条件　[`allViewsDetermine`](../../PhilosophyLean/LanguageConstruction.lean#L7279)

若侧面是物与该观察点可见范围的交集，所有侧面能区分任意两个点集，当且仅当每一点至少从一处可见。

~~~text
∀(I, P : 𝒰) (exposed : I → P → Prop) . (∀(a, b : ClassOf(P)) . glimpse(exposed, a) = glimpse(exposed, b) ⟶ a = b) ↔ (∀(p : P) . ∃(i : I) . exposed(i, p))
~~~

**范围**　漏掉的一点可单独加到空集而不改变任何侧面。若可取的物另受连续性等要求限制，应重查必要性。

## 时空世界的维数和视野中的消失与重现

[§125，第 165–166 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=56>)

> Weltpunkte

世界点暂用实数坐标组表示，维数取能满足赋色要求的最小值。由二维视野到另需深度，书中援用物体消失又出现的经验。以下以四个投影位置、每维只取两值，分开检验投影覆盖和同一位置还有别的点两步。

### 3523

推论　[`occupiedCells`](../../PhilosophyLean/LanguageConstruction.lean#L7312)

各位置各选一个投回本位的代表，则四个代表互异。有一处另有投到该处的点，当且仅当有一点未被任何位置选作代表。

~~~text
∀(d : ℕ) (s : Screen(d)) . (∀(i, j : Fin(4)) . chosen(s, i) = chosen(s, j) ⟶ i = j) ∧ (Behind(s) ↔ (∃(p : Fin(2 ^ d)) . ∀(i : Fin(4)) . p ≠ chosen(s, i)))
~~~

**范围**　只说同一投影还有第二点，未给两点的远近先后。

### 3524

推论　[`screenBound`](../../PhilosophyLean/LanguageConstruction.lean#L7327)

让四处都有代表，每维二值的空间至少需两维。

~~~text
∀(d : ℕ) (s : Screen(d)) . 2 ≤ d
~~~

**范围**　用的是点数下界。原书实数空间的维数不能用这个计数法判别。

### 3525

推论　[`extraLayer`](../../PhilosophyLean/LanguageConstruction.lean#L7337)

再有一个同投影的额外点，二值空间就至少要三维。

~~~text
∀(d : ℕ) (s : Screen(d)) . Behind(s) ⟶ 3 ≤ d
~~~

**范围**　两维只有四点，无法再放第五点。

### 3330

例证　[`leastGrid`](../../PhilosophyLean/LanguageConstruction.lean#L7363)

三维二值格能容纳四个代表和额外同投影点，任何能这样安排的格加一维时间都至少四维。给定的平面恒等投影没有额外点。

~~~text
(∃(s : Screen(3)) . Behind(s)) ∧ (∀(d : ℕ) (s : Screen(d)) . Behind(s) ⟶ 4 ≤ d + 1) ∧ ¬Behind(flat)
~~~

**范围**　三维的例子为这个有限模型给出了上界。一般时空的可行性还系于 §126 各条要求。

### 3331

反例　[`interruptedView`](../../PhilosophyLean/LanguageConstruction.lean#L7373)

平面恒等投影中也能让一条线始终投在 0，时刻 0、2 可见，时刻 1 不可见。没有位置有第二点。

~~~text
∃(s : Screen(2)) (line : ℕ → Fin(2 ^ 2)) (seen : ℕ → Fin(2 ^ 2) → Prop) . (∀(t : ℕ) . project(s, line(t)) = 0) ∧ seen(0, line(0)) ∧ ¬seen(1, line(1)) ∧ seen(2, line(2)) ∧ ¬Behind(s)
~~~

**范围**　这里单独规定何时可见。只有一次观测中断，还未说明它由另一点遮挡。

## 给体验定出观察点与时刻

[§125 末及 §126 第 1–4 条，第 165–167 页，对照 §127](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=58>)

> Ausblickpunkte

时间坐标固定后得到空间截面。观察点的各个空间坐标随时间单值连续地变化，体验同其中一些观察点一一配属，保留回忆链的先后。视线与负时间方向的夹角接近直角，故书中近似把视线放在同一时间截面内。

### 3332

推论　[`classOfTimes`](../../PhilosophyLean/LanguageConstruction.lean#L7384)

给定时刻和一个空间位置，时间坐标取该值的全体点是「第一坐标相同」关系的圈。

~~~text
∀(S, T : 𝒰) (t : T) (s : S) . Circle(λ(p, q : T × S) . π₁(p) = π₁(q), slice(t))
~~~

**范围**　空间位置保证这个截面有点。分类只取决于第一坐标。

### 3333

推论　[`completeOrder`](../../PhilosophyLean/LanguageConstruction.lean#L7388)

若用自然数标时，同一时刻的观察点位置唯一，体验到观察点的安排单射且每条边都严格向后，则链亦严格向后，任两次相异体验都能排先后。

~~~text
∀(E, S : 𝒰) (r : Rel(E)) (station : E → ℕ × S) . (∀(x, y : E) . π₁(station(x)) = π₁(station(y)) ⟶ π₂(station(x)) = π₂(station(y))) ⟶ (∀(x, y : E) . station(x) = station(y) ⟶ x = y) ⟶ (∀(x, y : E) . r(x, y) ⟶ π₁(station(x)) < π₁(station(y))) ⟶ (∀(x, y : E) . Chain(r, x, y) ⟶ π₁(station(x)) < π₁(station(y))) ∧ (∀(x, y : E) . x ≠ y ⟶ π₁(station(x)) < π₁(station(y)) ∨ π₁(station(y)) < π₁(station(x)))
~~~

**范围**　给出的是已有安排的后果。观察点轨迹的连续性和这种安排的存在须另检验。

### 3334

概念与条件　[`delays`](../../PhilosophyLean/LanguageConstruction.lean#L7402)

两信号各自发出时刻加延迟都等于同一接收时刻，发出时刻相同当且仅当延迟相同。第一个发出时刻等于接收时刻当且仅当其延迟为零。

~~~text
∀(a, b, u, v, t : ℕ) . a + u = t ⟶ b + v = t ⟶ (a = b ↔ u = v) ∧ (a = t ↔ u = 0)
~~~

**范围**　这是自然数时标的精确计算。§126 第 3 条忽略光程时差的近似另有物理根据。

### 3340

推论　[`seenInDifferentStates`](../../PhilosophyLean/LanguageConstruction.lean#L913)

若两次感觉的体验以 Er 链依次相连，所见两世界点的时标也严格递增，两点必异。

~~~text
∀(A, E : 𝒰) (m : Threshold) (c : Census(E)) (Er : Rel(E)) (view : Projection(Er, c, m, A)) (a, b : Sensation(m, c, Ae(Er))) (p, q : A) . seen(view, a, p) ⟶ seen(view, b, q) ⟶ Chain(Er, experience(a), experience(b)) ⟶ time(view, p) < time(view, q) ∧ p ≠ q
~~~

**范围**　投影数据已令所见点时间等于体验时间，使用了同截面的简化。

## 视野位置和视线夹角

[§126 第 5 条，第 167 页，参看 §§116–117](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=58>)

> Möglichst jeder Gesichtsempfindung

每次视觉感觉尽量配到相应观察点的一条视线。邻位应对应小夹角，给定两位置所对应的夹角在历次体验中保持相同。

### 3335

推论　[`oneToken`](../../PhilosophyLean/LanguageConstruction.lean#L7407)

两个已归在同一视野位置的视觉感觉若同时，就必是同一个感觉。

~~~text
∀(E : 𝒰) (m : Threshold) (cs : Census(E)) (r : Rel(E)) (a, b : Sensation(m, cs, r)) (vis : ClassOf(Quality(m, cs, r))) . ∀(ha : Prf(vis(quality(a)))) (hb : Prf(vis(quality(b)))) . ∀(p : Place(SeparateOrSame(λ(q : {q : Quality(m, cs, r) | vis(q)}) . members(val(q))))) . AtPlace(p, Subtype.mk(quality(a), ha)) ⟶ AtPlace(p, Subtype.mk(quality(b), hb)) ⟶ simultaneous(a, b) ⟶ a = b
~~~

**范围**　各自所属的质共现，同位排除异质共现，再凭体验与质都相同认定个别感觉相同。§126 第 5a 条还规定，邻位对应成小角的视线，也从小角反推邻位。本式尚未分配具体视线。

### 3336

例证　[`turnOfSight`](../../PhilosophyLean/LanguageConstruction.lean#L7426)

两位置对应两条直角视线。下一次互换对应，所有夹角保持不变，夹角小于十度当且仅当位置相同，首位置的方向却变了。

~~~text
(∀(i, j, t, u : 𝔹) . angle(rot(t, i), rot(t, j)) = angle(rot(u, i), rot(u, j))) ∧ (∀(i, j, t : 𝔹) . angle(rot(t, i), rot(t, j)) < 10 ↔ i = j) ∧ rot(false, false) ≠ rot(true, false)
~~~

**范围**　十度和只把本位算作邻位是本例的离散取法。固定相对夹角仍容许整体换向。

## 同一视线所见与未见的颜色点

[§126 第 6–10 条，第 167–168 页，参看 §127](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=58>)

> nichtgesehene Farbpunkte

除所见颜色点，还要给未见的点配色，但后者不能插在观察点和所见点之间。模型把观察点固定在 (1,0)，红点在 (t,2)，蓝点在 (1,d)，只在 t＝1 不收到蓝色。以前后时刻的图像来检验对 d 的限制。

### 3526

推论　[`sightGeometry`](../../PhilosophyLean/LanguageConstruction.lean#L7445)

把过 (r,2) 的视线编作 r，深度 2、横坐标 t 的点恰在第 t 线，横坐标 1、任意正深度的点恰在第 1 线。

~~~text
∀(d : ℕ) . 0 < d ⟶ (∀(t, r : ℕ) . (rayAt(r, t, 2) ↔ r = t) ∧ (rayAt(r, 1, d) ↔ r = 1))
~~~

**范围**　由同一直线上的坐标等式求得编号。下列点对改记视线号和深度。

### 3527

概念与条件　[`onlyHidden`](../../PhilosophyLean/LanguageConstruction.lean#L7472)

有色却未见的点恰是时刻 1 的 (1,d)，并且 d 不等于 2。

~~~text
∀(d, t : ℕ) (p : ℕ × ℕ) . unseen(d, t, p) ↔ t = 1 ∧ p = ⟨1, d⟩ ∧ d ≠ 2
~~~

**范围**　深度同为 2 时两色同点，该点已经因红而可见，另由赋色单值性排掉。

### 3337

概念与条件　[`depthCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L7488)

正深度、每点至多一色、未见点不挡住所见点这三项同时成立，当且仅当 d 大于 2。

~~~text
∀(d : ℕ) . fits(d) ↔ 2 < d
~~~

**范围**　小于 2 会挡红点，等于 2 会在同一点赋两色。没有把后续关于平滑和相邻的要求并入判据。

### 3528

推论　[`projectedImage`](../../PhilosophyLean/LanguageConstruction.lean#L7514)

无论深度参数 d 怎样取，时刻 t 在第 r 线上看见颜色 b，当且仅当 r=t 且 b 是红色，或 r=1 且 b 是蓝色并且 t≠1。

~~~text
∀(d, t, r : ℕ) (b : 𝔹) . picture(d, t, r, b) ↔ r = t ∧ b = false ∨ r = 1 ∧ b = true ∧ t ≠ 1
~~~

**范围**　投影抹去深度，给定的接收记录对每个 d 都给出这张图。哪些 d 可用另由 3337 检验。

### 3338

例证　[`occludedTwice`](../../PhilosophyLean/LanguageConstruction.lean#L7526)

蓝点深度取 3 或 4 都可行，所见图相同，时刻 1 的未见点不同。两种安排都可始终保持各自深度。

~~~text
fits(3) ∧ fits(4) ∧ picture(3) = picture(4) ∧ unseen(3, 1, ⟨1, 3⟩) ∧ unseen(4, 1, ⟨1, 4⟩) ∧ ¬redBlue(4, 1, ⟨1, 3⟩, true) ∧ (∃(f, g : ℕ → ℕ) . (∀(t : ℕ) . fits(f(t)) ∧ fits(g(t))) ∧ (∀(t, u : ℕ) . f(t) = f(u) ∧ g(t) = g(u)) ∧ f(1) ≠ g(1))
~~~

**范围**　深度为 4 时，深度 3 处并无该蓝点。空出的那一层在所见图中查不到。

## 世界线的位置与运动

[§126 第 11 条及 §127，第 168–169 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=59>)

> möglichst wenig gekrümmt

赋色位置还要兼顾世界线尽量少弯曲、尽量贴近时间方向、相邻关系尽量持续，以及成片平行的线束尽量保持成片平行。这里先把前两项用三次离散位置近似，再核对相邻能保留什么。

### 3339

例证　[`competingMotion`](../../PhilosophyLean/LanguageConstruction.lean#L7545)

已见位置先为 0 后为 1，续取 2 使速度不变，续取 1 使末段静止，两项无法同时最优。权重取二比一或一比二时唯一最优各为 2 或 1，等权时两者并列。

~~~text
¬(∃(x : ℕ) . (∀(y : ℕ) . gap(x, 2) ≤ gap(y, 2)) ∧ (∀(y : ℕ) . gap(x, 1) ≤ gap(y, 1))) ∧ Describes(λ(x : ℕ) . ∀(y : ℕ) . effort(2, 1, x) ≤ effort(2, 1, y), 2) ∧ Describes(λ(x : ℕ) . ∀(y : ℕ) . effort(1, 2, x) ≤ effort(1, 2, y), 1) ∧ (∀(x : ℕ) . (∀(y : ℕ) . effort(1, 1, x) ≤ effort(1, 1, y)) ↔ x = 1 ∨ x = 2)
~~~

**范围**　代价取与 2、1 距离的加权和。书中只提尽量满足，数值权重出自本例。

### 3344

推论　[`sameChains`](../../PhilosophyLean/LanguageConstruction.lean#L7624)

若各线之间的邻接关系在所有时刻保持不变，那么对任意两条线 i、j，时刻 t 可沿邻接链从 i 到 j，当且仅当时刻 u 也可以。

~~~text
∀(I, S, T : 𝒰) (near : Rel(S)) (path : I → T → S) . stays(near, path) ⟶ (∀(t, u : T) (i, j : I) . Chain(links(near, path, t), i, j) ↔ Chain(links(near, path, u), i, j))
~~~

**范围**　每次只沿给定方向走。能连通尚不包含第 11 条 d 所说的平行。

## 可见物、状态与同一条世界线

[§128，第 170 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=61>)

> „genidentischer“ Dingzustände

邻接关系长时保持的世界线束用来构成可见物，它与一个时间截面的交是一个状态。书中把同一世界线上的点，也把同一物的诸状态称为发生同一。以下核对按线追踪各点的情形。

### 3341

概念与条件　[`statesAndLines`](../../PhilosophyLean/LanguageConstruction.lean#L7583)

时刻 t 的状态恰收各线在 t 的点。一个点在线束中，等价于它在某时刻的状态中，也等价于它与自身同处一线。

~~~text
∀(I, S, T : 𝒰) (path : I → T → S) (t : T) (p : T × S) . (state(bundle(path), t, p) ↔ (∃(i : I) . p = ⟨t, path(i, t)⟩)) ∧ (bundle(path, p) ↔ (∃(u : T) . state(bundle(path), u, p))) ∧ (bundle(path, p) ↔ together(path, p, p))
~~~

**范围**　模型用从时间到位置的函数表示每条线，线束如何选定在此先给出。

### 3342

推论　[`lineReference`](../../PhilosophyLean/LanguageConstruction.lean#L7595)

若同一时刻同一位置只能属于一条线，则共线传递，且同一线上的同时两点相等。

~~~text
∀(I, S, T : 𝒰) (path : I → T → S) . (∀(i, j : I) (t : T) . path(i, t) = path(j, t) ⟶ i = j) ⟶ transitive(together(path)) ∧ (∀(p, q : T × S) . together(path, p, q) ⟶ π₁(p) = π₁(q) ⟶ p = q)
~~~

**范围**　传递用交接点所属线唯一。同时同线两点相等只依靠每条线在每时刻取值唯一。

### 3343

反例　[`crossingLines`](../../PhilosophyLean/LanguageConstruction.lean#L7608)

两条线在时刻 1 相交再分开。首线在 0 的点与交点同线，交点与另一线在 2 的点同线，首尾却不共线。

~~~text
together(crossing, ⟨0, false⟩, ⟨1, false⟩) ∧ together(crossing, ⟨1, false⟩, ⟨2, true⟩) ∧ ¬together(crossing, ⟨0, false⟩, ⟨2, true⟩) ∧ ¬transitive(together(crossing))
~~~

**范围**　每条线单值仍容许多条线经过同一点。追踪发生同一须说明交点处怎样接续。

## 线束的邻接、尺度和所见部分

[§128，第 170 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=61>)

> „gesehenen Teile“ des Dinges

线间邻接大致维持已可谈可见物，度量关系也保持才谈刚性。把从观察点看到的物上各点同这次体验中相应的个别视觉感觉配合，后者的类叫作侧面。

### 3345

推论　[`flexibleBundle`](../../PhilosophyLean/LanguageConstruction.lean#L7640)

线间度量不变会保持任意固定界限内的邻接。两线间距由 1 变为 2 仍满足距离至多 2 的邻接，尺度却改变了。

~~~text
∀(I, S, T : 𝒰) (metric : S → S → ℕ) (path : I → T → S) (n : ℕ) . (rigid(metric, path) ⟶ stays(close(metric, n), path)) ∧ stays(close(gap, 2), flex) ∧ ¬rigid(gap, flex)
~~~

**范围**　只对照同一批线和同一度量。原书的近似持续在此取精确保持。

### 3346

反例　[`snapshots`](../../PhilosophyLean/LanguageConstruction.lean#L7654)

两处各有一点，下一刻各留原处或互换去处。各时刻的点集完全相同，两种排列都刚性，前一处的两次出现却只在留原处时同线。

~~~text
[fixed : 𝔹 → 𝔹 → 𝔹 ≔ λ(i, x : 𝔹) . i] (∀(t : 𝔹) . state(bundle(fixed), t) = state(bundle(rot), t)) ∧ rigid(angle, fixed) ∧ rigid(angle, rot) ∧ together(fixed, ⟨false, false⟩, ⟨true, false⟩) ∧ ¬together(rot, ⟨false, false⟩, ⟨true, false⟩)
~~~

**范围**　两个时刻截出的点集没有说明跨时怎样配对。

### 3347

推论　[`aspectToState`](../../PhilosophyLean/LanguageConstruction.lean#L928)

属于物在一次体验中侧面的感觉，至少对应其所见部分上一点。这点在相应视线上，且时间同这次体验一致。

~~~text
∀(A, E : 𝒰) (m : Threshold) (c : Census(E)) (Er : Rel(E)) (v : Projection(Er, c, m, A)) (object : ClassOf(A)) (x : E) (a : Sensation(m, c, Ae(Er))) . Aspect(v, object, x, a) ⟶ (∃(p : A) . SeenPart(v, object, x, p) ∧ onRay(v, a, p) ∧ time(v, p) = date(v, x))
~~~

**范围**　seen 依 §128 限于视觉，这个限制由解释给出。时刻相同由投影数据给出，采用 §126 第 3 条的近似。

### 3348

概念与条件　[`imageOfAspect`](../../PhilosophyLean/LanguageConstruction.lean#L7678)

一点属于某物此次所见部分，当且仅当它在物上且有此次侧面中的感觉见到它。这样的点都在本次时间截面。

~~~text
∀(E, P : 𝒰) (m : Threshold) (cs : Census(E)) (r : Rel(E)) (v : Projection(r, cs, m, P)) (k : ClassOf(P)) (x : E) (p : P) . (SeenPart(v, k, x, p) ↔ k(p) ∧ (∃(a : Sensation(m, cs, Ae(r))) . Aspect(v, k, x, a) ∧ seen(v, a, p))) ∧ (SeenPart(v, k, x, p) ⟶ time(v, p) = date(v, x))
~~~

**范围**　从感觉回到世界点还保留物的成员条件。对应无须一一。

## 从可见物中认出我的身体

[§129，第 171 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=62>)

> Es gibt ein bestimmtes Sehding

先看每个状态是否靠近观察点、整个状态是否为开放面，再看某处受触时是否出现相应压觉，某些运动是否伴相应运动觉。§129 说合适的一部分条件就能唯一指认。下面固定身体部位与感受的配法，检查接触怎样参与区分。

### 3349

推论　[`touchSelects`](../../PhilosophyLean/LanguageConstruction.lean#L7717)

若 x 满足前四项，且每个别的外观合格者都曾在 x 未受触的部位和时刻受触，而 x 的每次压觉也确有相应接触，那么 x 唯一合格。

~~~text
∀(A, I, T : 𝒰) (s : Signs(A, I, T)) (x : A) . mine(s, x) ⟶ (∀(y : A) . apparent(s, y) ⟶ x ≠ y ⟶ (∃(i : I) (t : T) . push(s, y, i, t) ∧ ¬push(s, x, i, t))) ⟶ (∀(i : I) (t : T) . respond(s, i, t) ⟶ push(s, x, i, t)) ⟶ Describes(mine(s), x)
~~~

**范围**　从有压觉回推接触是另加的逆向要求。它使竞争者的那次接触同 x 的记录冲突。

### 3350

反例　[`pressureSurplus`](../../PhilosophyLean/LanguageConstruction.lean#L7734)

两个候选各在不同时刻受触，两时刻却都有压觉，外观和运动条件也都合格。虽能用接触区分，仍不能唯一指认。

~~~text
(∀(x : 𝔹) . mine(pairedBodies, x)) ∧ (∀(x, y : 𝔹) . x ≠ y ⟶ (∃(i : 𝟙) (t : 𝔹) . push(pairedBodies, y, i, t) ∧ ¬push(pairedBodies, x, i, t))) ∧ ¬(∃(x : 𝔹) . Describes(mine(pairedBodies), x))
~~~

**范围**　按受触就有压觉来查，额外的一次压觉没有使任何候选出局。

## 皮肤接触与视线上的位置

[§130，第 172 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=63>)

> Tast-Sehdinge

把同一位置标志的压觉质归到世界点，既能给已见处再加规定，也能补充没有颜色点的身体表面。接触如何限制深度，可接着红蓝遮挡例看。

### 3529

概念与条件　[`contactAt`](../../PhilosophyLean/LanguageConstruction.lean#L7747)

某皮肤部位已指向一个确定点。视觉候选与这一点有交集，当且仅当两条件合起来唯一确定该点。

~~~text
∀(I, P : 𝒰) (sight : ClassOf(P)) (skin : I → P) (i : I) . (∃(p : P) . joint(sight, λ(p′ : P) . p′ = skin(i), p)) ↔ Describes(joint(sight, λ(p : P) . p = skin(i)), skin(i))
~~~

**范围**　唯一来自给定的单点定位。交集是否非空仍看两方面能否相合。

### 3351

例证　[`touchAndOcclusion`](../../PhilosophyLean/LanguageConstruction.lean#L7755)

视觉容许深度大于 2。触觉限定为 3 则共同确定 3，限定为 2 则无解，限定为 3 或 4 仍无唯一解。

~~~text
Describes(joint(fits, λ(k : ℕ) . k = 3), 3) ∧ ¬(∃(k : ℕ) . joint(fits, λ(j : ℕ) . j = 2, k)) ∧ ¬(∃(k : ℕ) . Describes(joint(fits, λ(j : ℕ) . j = 3 ∨ j = 4), k))
~~~

**范围**　三种触觉约束是试设的，示明准确性和相容性各起什么作用。

### 3352

概念与条件　[`tactileRemainder`](../../PhilosophyLean/LanguageConstruction.lean#L7768)

表面各点都有颜色或触觉归属，等价于表面上没有颜色的点全有触觉归属。

~~~text
∀(P : 𝒰) (surface, coloured, touched : ClassOf(P)) . Included(surface, λ(p : P) . coloured(p) ∨ touched(p)) ↔ Included(λ(p : P) . surface(p) ∧ ¬coloured(p), touched)
~~~

**范围**　允许同一点两者兼有。只检验覆盖，身体表面是否闭合另须几何条件。

## 依器官和刺激指认感觉类

[§131，第 172–174 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=64>)

> Ohr, Nase, Zunge

§131 先据位置指认耳、鼻和舌，再查器官被隔开时通常缺少哪些感觉质。对于同以皮肤为器官的暖觉和冷觉，书中提到相继出现的质系列，还提到一类的大多数质与另一类的大多数质在同一器官位置互斥。

### 3353

例证　[`commonBlock`](../../PhilosophyLean/LanguageConstruction.lean#L7788)

五次试验中前三次隔断，两种感觉在这三次都未出现，第四次的记录虽已不同，却同被隔断标准选中。

~~~text
[tests : List(Fin(5)) ≔ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []] [shut : Fin(5) → 𝔹 ≔ λ(t : Fin(5)) . decide(val(t) < 3)] (∀(i : 𝔹) . selected(tests, shut, sourceReading, i)) ∧ sourceReading(false, 3) ≠ sourceReading(true, 3) ∧ ¬(∃(i : 𝔹) . Describes(selected(tests, shut, sourceReading), i))
~~~

**范围**　模型把通常不出现取成隔断时出现次数少于一半。书中未规定这个数值。

### 3354

推论　[`exclusionsAtSkin`](../../PhilosophyLean/LanguageConstruction.lean#L7805)

若相互排斥的暖觉质与冷觉质不能同时出现在同一皮肤位置，则在该处同刻出现的一对就须从排斥关系中剔除。

~~~text
∀(P, Q, T : 𝒰) (warm, cold : Q → Prop) (felt : P → T → Q → Prop) (excludes : Q → Q → Prop) . (∀(x, y : Q) . warm(x) ⟶ cold(y) ⟶ excludes(x, y) ⟶ (∀(p : P) (t : T) . felt(p, t, x) ⟶ ¬felt(p, t, y))) ⟶ (∀(p : P) (t : T) (x, y : Q) . warm(x) ⟶ cold(y) ⟶ felt(p, t, x) ⟶ felt(p, t, y) ⟶ ¬excludes(x, y))
~~~

**范围**　§131 只说一类的大多数质与另一类的大多数质在同一器官位置互斥。这里逐对核对位置与时刻，未把互斥推广到全部质。

## 补入无意识过程与形成自我状态

[§132，第 174–176 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=66>)

> Erhaltung der Zustandsgleichheit

卡尔纳普仿照由所见补未见的做法，希望补入无意识过程后能认出更完整的规律。成分可按不同方式组合。知觉又能突然出现，不能期待既往的自身心理历程已排定一切。各时刻的内容可作为自我的状态。

### 3355

推论　[`noNewMaterials`](../../PhilosophyLean/LanguageConstruction.lean#L7820)

假定每个补入的质都在某个时刻见于意识，那么一个质见于某个补全后的自我状态，当且仅当它见于某次意识。

~~~text
∀(Q, T : 𝒰) (conscious, added : T → ClassOf(Q)) . (∀(t : T) (q : Q) . added(t, q) ⟶ (∃(u : T) . conscious(u, q))) ⟶ (∀(q : Q) . (∃(s : ClassOf(Q)) . selfStates(conscious, added, s) ∧ s(q)) ↔ (∃(u : T) . conscious(u, q)))
~~~

**范围**　把可用材料限到完整质是本模型的取法。时间类型 T 上没有给出先后关系。

### 3356

例证　[`recombination`](../../PhilosophyLean/LanguageConstruction.lean#L7830)

两种质各自在一次意识中出现，在另一个时刻同时补入，便有包含两者的状态，而原来的任何一次意识都没有这一组合。

~~~text
[conscious : Option(𝔹) → 𝔹 → Prop ≔ λ(t : Option(𝔹)) (q : 𝔹) . t = some(q)] [added : Option(𝔹) → 𝔹 → Prop ≔ λ(t : Option(𝔹)) (x : 𝔹) . t = none] (∀(t : Option(𝔹)) (q : 𝔹) . added(t, q) ⟶ (∃(u : Option(𝔹)) . conscious(u, q))) ∧ selfStates(conscious, added, λ(x : 𝔹) . ⊤) ∧ ¬(∃(t : Option(𝔹)) . conscious(t) = (λ(x : 𝔹) . ⊤))
~~~

**范围**　逐质可溯不保证整组曾同时在场。

### 3357

推论　[`suddenPerception`](../../PhilosophyLean/LanguageConstruction.lean#L7847)

任给前 n 项和两个相异的值 x、y。从第 n 号位置起分别恒取 x、恒取 y，所得两列在前 n 项逐项相同。没有只读这 n 项的函数，能对每一种恒取 z 的续法都算对第 n 号位置的值。

~~~text
∀(Q : 𝒰) (n : ℕ) (early : ℕ → Q) (x, y : Q) . x ≠ y ⟶ ([row : Q → ℕ → Q ≔ λ(z : Q) (t : ℕ) . if t < n then early(t) else z] (∀(i : Fin(n)) . row(x, val(i)) = row(y, val(i))) ∧ ¬(∃(f : (Fin(n) → Q) → Q) . ∀(z : Q) . f(λ(i : Fin(n)) . row(z, val(i))) = row(z, n)))
~~~

**范围**　前提准许两种续法。论证没有从心理资料本身证成续法的可能性。

## 把甜味与声音归到物上

[§133，第 176–178 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=68>)

> Stückes Zucker die Qualität „süß“

糖块一次尝起来甜，往往可把甜味继续归给未尝到的那些点。某次听到的音难以一律延续。书中还借情感与意愿的描述谈到不同主体的归属会冲突。以下只取沿线完全不变的情形。

### 3530

推论　[`sameOnTrack`](../../PhilosophyLean/LanguageConstruction.lean#L7873)

若一条线上已有一次读数 q，则存在同全部记录相容的常值，当且仅当 q 本身是唯一这样的常值。

~~~text
∀(Q, T : 𝒰) (data : T → Option(Q)) (t : T) (q : Q) . data(t) = some(q) ⟶ ((∃(p : Q) . compatible(data, p)) ↔ Describes(compatible(data), q))
~~~

**范围**　缺测不施加限制。有一次实测才可用该次值辨认所求常值。

### 3358

例证　[`sugarAndTone`](../../PhilosophyLean/LanguageConstruction.lean#L7881)

设味觉在各时刻只记 q 或缺测。在 t，味觉和听觉同记 q，在 u，听觉记到异于 q 的 r。则味觉只有常值 q 与记录相合，听觉没有任何相合的常值。

~~~text
∀(Q, T : 𝒰) (tasted, heard : T → Option(Q)) (q, r : Q) . (∀(t : T) . tasted(t) = none ∨ tasted(t) = some(q)) ⟶ (∀(t, u : T) . tasted(t) = some(q) ⟶ heard(t) = some(q) ⟶ heard(u) = some(r) ⟶ q ≠ r ⟶ Describes(compatible(tasted), q) ∧ ¬(∃(p : Q) . compatible(heard, p)))
~~~

**范围**　两路共用值域及起始符号是简化。比较用到的是各自随时间的变化。

### 3359

例证　[`disagreement`](../../PhilosophyLean/LanguageConstruction.lean#L7897)

可给两位主体各自一列读数，每列都唯一允许一个常值，两人却没有共同可用的常值。

~~~text
∃(data : 𝔹 → ℕ → Option(𝔹)) . (∀(i : 𝔹) . ∃(q : 𝔹) . Describes(compatible(data(i)), q)) ∧ ¬(∃(q : 𝔹) . ∀(i : 𝔹) . compatible(data(i), q))
~~~

**范围**　各列内部稳定，所得常值仍会因主体而异。

## 借树叶指认绿色

[§134，第 179 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=70>)

> Grün als Farbe des Laubes

其他感觉质归到触视物之后，就能反过来借已辨认的知觉物指认某种感觉质，如借树叶说明绿色。这里检查物类在指认中负担的工作。

### 3360

推论　[`leafAnchor`](../../PhilosophyLean/LanguageConstruction.lean#L7912)

若先圈定的叶类有成员且全都同色，就唯一给出该色。若径取与任一给定样本同色的全体，它们总能证成这个样本色。

~~~text
∀(P, Q : 𝒰) (leaf : ClassOf(P)) (hue : P → Q) (p : P) . leaf(p) ⟶ (∀(x, y : P) . leaf(x) ⟶ leaf(y) ⟶ hue(x) = hue(y)) ⟶ Describes(hueOf(leaf, hue), hue(p)) ∧ (∀(x : P) . hueOf(λ(y : P) . hue(y) = hue(x), hue, hue(x)))
~~~

**范围**　后种取法对每种出现过的色都可用。前种另外假定叶类已定且颜色齐一。

## 在时间或空间方向上依类比补全

[§135，第 179–180 页，参看 §126 第 12 条](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=71>)

> verschiedene Koordinatenrichtungen

两段时空的感觉归属在较大部分相合，就借一方已知的余部补另一方的空缺。过程后段与物的未见部分都可以这样补。书中由此把因果性和实体性两个设准联系到坐标方向不同的同一办法。

### 3361

概念与条件　[`completionPreserves`](../../PhilosophyLean/LanguageConstruction.lean#L941)

在已有值处照抄，在缺值处才转取参照记录。

~~~text
∀(A, B : 𝒰) (known, analogue : A → Option(B)) . (∀(x : A) (y : B) . known(x) = some(y) ⟶ completeByAnalogy(known, analogue, x) = some(y)) ∧ (∀(x : A) . known(x) = none ⟶ completeByAnalogy(known, analogue, x) = analogue(x))
~~~

**范围**　若参照处也空就仍为空。程序本身不检查参照是否合适。

### 3362

概念与条件　[`orderOfAnalogy`](../../PhilosophyLean/LanguageConstruction.lean#L7929)

先后使用两份参照，交换次序不改结果，当且仅当原来空缺而两份参照都有值的地方两值一致。

~~~text
∀(P, Q : 𝒰) (data, a, b : P → Option(Q)) . completeByAnalogy(completeByAnalogy(data, a), b) = completeByAnalogy(completeByAnalogy(data, b), a) ↔ overlapAgreement(data, a, b)
~~~

**范围**　原有值总保留，只有一方能补的点也没有先后冲突。

### 3363

反例　[`rivalDonors`](../../PhilosophyLean/LanguageConstruction.lean#L7948)

任给正数 n，两份参照都可在前 n 处完全符合并通过选取条件，下一处却给相反的值，使补全顺序影响结果。

~~~text
∀(n : ℕ) . 0 < n ⟶ ([d : ℕ → Option(𝔹) ≔ partialRow(n)] [a : ℕ → Option(𝔹) ≔ sampleRow(n, false)] [b : ℕ → Option(𝔹) ≔ sampleRow(n, true)] (∀(i : 𝔹) . donor(λ(k : ClassOf(ℕ)) . k(0) ∧ (∀(x : ℕ) . x < n ⟶ k(x)), Eq, d, sampleRow(n, i))) ∧ completeByAnalogy(completeByAnalogy(d, a), b) ≠ completeByAnalogy(completeByAnalogy(d, b), a))
~~~

**范围**　例中「较大」要求覆盖这段前缀，故可任意加长一致段。

### 3364

推论　[`swappedAnalogy`](../../PhilosophyLean/LanguageConstruction.lean#L7972)

若两个坐标用同一类型，转置两列记录并同时转置对较大区域的判据，参照资格不变，先补再转与先转再补结果相同。

~~~text
∀(Q, T : 𝒰) (large : ClassOf(ClassOf(T × T))) (similar : Rel(Q)) (data, source : T × T → Option(Q)) . [large' : ClassOf(T × T) → Prop ≔ λ(k : ClassOf(T × T)) . large(λ(p : T × T) . k(⟨π₂(p), π₁(p)⟩))] (donor(large, similar, data, source) ↔ donor(large', similar, turn(data), turn(source))) ∧ turn(completeByAnalogy(data, source)) = completeByAnalogy(turn(data), turn(source))
~~~

**范围**　检验的是步骤对坐标交换的保持。实际时空的量度与方向需另给。

### 3365

推论　[`neverRevises`](../../PhilosophyLean/LanguageConstruction.lean#L7993)

每一轮都可根据当前记录重新挑选参照，只要沿用只补空缺的步骤，任一初始已知值经过任意有限轮仍保持原值。

~~~text
∀(P, Q : 𝒰) (choose : (P → Option(Q)) → P → Option(Q)) (data : P → Option(Q)) (p : P) (q : Q) . data(p) = some(q) ⟶ (∀(n : ℕ) . stages(choose, data, n, p) = some(q))
~~~

**范围**　§126 第 12 条还准许以后订正，单靠反复填空做不到。

## 从一个时间截面恢复全过程

[§136，第 180–182 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=72>)

> physikalischen Welt

物理学的世界把数值状态量赋给世界点，以求可用数学规律推算。要说明某时的状态能决定全过程，须先指明哪些历程是许可的。

### 3366

概念与条件　[`extensionFromSlice`](../../PhilosophyLean/LanguageConstruction.lean#L8017)

在许可历程中，同一截面决定同一历程，等价于有一个函数能把每个许可历程的该截面送回整个原历程。

~~~text
∀(A, S, T : 𝒰) (allowed : ClassOf(T × S → A)) (t : T) . determined(allowed, t) ↔ (∃(extend : (S → A) → T × S → A) . ∀(w : T × S → A) . allowed(w) ⟶ extend(sectionAt(t, w)) = w)
~~~

**范围**　对从未出现的截面可任意延拓。存在性的证明没有给出物理计算法。

### 3367

推论　[`independentOfCode`](../../PhilosophyLean/LanguageConstruction.lean#L8037)

以单射逐点重编状态值，再把许可历程取作这些重编码的像，某截面的决定性不变。

~~~text
∀(A, B, S, T : 𝒰) (allowed : ClassOf(T × S → A)) (code : A → B) . (∀(x, y : A) . code(x) = code(y) ⟶ x = y) ⟶ (∀(t : T) . determined(allowed, t) ↔ determined(recoded(allowed, code), t))
~~~

**范围**　单射保证新码相同就能认回原值。下面由数值读出感觉质可能合并多个原值。

## 数值结构与知觉质的配属

[§136，第 182 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=73>)

> physikalisch-qualitative Zuordnung

§136 将物理学世界的点和知觉世界的点一一配属，容许两边度量有别。物理点及其邻域内的数值结构给出一种已经归属或至少能相容地归属的质。由给定的质回查，确定的是一类结构。3369 把这项配属再用于一步演化。

### 3368

推论　[`physicalReadout`](../../PhilosophyLean/LanguageConstruction.lean#L8053)

给定互逆的点对应、数值结构和读质规则，若读出值都与已有记录相容，就唯一决定逐点的读数。它保留已有值，填缺后也正得这组读数。

~~~text
∀(A, P, Q, S : 𝒰) (link : P → S) (back : S → P) . (∀(p : P) . back(link(p)) = p) ⟶ (∀(s : S) . link(back(s)) = s) ⟶ (∀(pattern : P → A) (read : A → Q) (data : S → Option(Q)) . (∀(p : P) . admissible(data(link(p)), read(pattern(p)))) ⟶ Describes(λ(f : S → Q) . ∀(p : P) . f(link(p)) = read(pattern(p)), λ(s : S) . read(pattern(back(s)))) ∧ (∀(s : S) (q : Q) . data(s) = some(q) ⟶ read(pattern(back(s))) = q) ∧ (∀(s : S) . completeByAnalogy(data, λ(x : S) . some(read(pattern(back(x)))), s) = some(read(pattern(back(s))))))
~~~

**范围**　一个质的通道用一个确定函数表示，未用保距条件。

### 3369

概念与条件　[`lawOnQualities`](../../PhilosophyLean/LanguageConstruction.lean#L8082)

存在只由当前质给出下一步质的规则，当且仅当任何两种当前同质的状态在演化一步后仍同质。

~~~text
∀(A, Q : 𝒰) (step : A → A) (read : A → Q) . (∃(law : Q → Q) . ∀(a : A) . law(read(a)) = read(step(a))) ↔ (∀(a, b : A) . read(a) = read(b) ⟶ read(step(a)) = read(step(b)))
~~~

**范围**　只检验一步且输入只有当前一项。借既往序列或邻域的规律范围更广。

### 3370

概念与条件　[`structuresAtQuality`](../../PhilosophyLean/LanguageConstruction.lean#L8096)

两个数值结构给出同一知觉质，当且仅当由各自给出的质回查得到同一类数值结构。

~~~text
∀(A, Q : 𝒰) (read : A → Q) (a, b : A) . read(a) = read(b) ↔ (∀(x : A) . read(x) = read(a) ↔ read(x) = read(b))
~~~

**范围**　§136 从一点及其邻域内状态量的数值结构配给相应世界点一种质。反向回查时，把配给同一种质的结构都收进来。

### 3531

推论　[`severalStructures`](../../PhilosophyLean/LanguageConstruction.lean#L8103)

若两个不同数值结构给出同一种质，就没有只靠所得的质便能逐一还原各原结构的函数。

~~~text
∀(A, Q : 𝒰) (read : A → Q) (a, b : A) . a ≠ b ⟶ read(a) = read(b) ⟶ ¬(∃(restore : Q → A) . ∀(x : A) . restore(read(x)) = x)
~~~

**范围**　第 182 页说反方向的配属不能唯一确定个别结构。证明把其中一对作为见证，3370 所说的整个类仍可确定。

## 从有机体中划出人类及其他人

[§137，第 182–183 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=74>)

> Organismen

先依物理过程及由之确定的能力区别有机体，再以我的身体所属的类为线索，看大小、形状、运动等应相合到什么程度。排除自身以后所得的其他人将在 §140 用到。

### 3371

推论　[`rangeOfOtherBodies`](../../PhilosophyLean/LanguageConstruction.lean#L8113)

提高容许偏差的上限，其他人的类只会扩大或不变。确有新增成员当且仅当有别于自身的有机体偏差大于旧界而不超过新界。

~~~text
∀(P : 𝒰) (organic : ClassOf(P)) (me : P) (deviation : P → ℕ) (a, b : ℕ) . a ≤ b ⟶ Included(others(organic, me, deviation, a), others(organic, me, deviation, b)) ∧ ((∃(p : P) . others(organic, me, deviation, b, p) ∧ ¬others(organic, me, deviation, a, p)) ↔ (∃(p : P) . organic(p) ∧ p ≠ me ∧ a < deviation(p) ∧ deviation(p) ≤ b))
~~~

**范围**　多种相合程度压成一个自然数是这里的简化。有机体的先行分类也已给定。

## 身体动作与心理过程的表达关系

[§138，第 183–184 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=75>)

> häufig gleichzeitig mit bestimmten wahrnehmbaren physischen Vorgängen meines Leibes

§138 从我的身体上可以观察到的表情、手势、动作等过程入手。某类心理过程经常同某类身体过程同时出现，后一类就配作前一类的表达。下列计算取同一批记录中的同现次数，把「经常」的判据留作参数。

### 3532

辅助引理　[`disjointCounts`](../../PhilosophyLean/LanguageConstruction.lean#L8130)

若两种情况从不同时发生，它们各自与某动作同现的次数合计不超过动作次数。

~~~text
∀(T : 𝒰) (g, p, q : T → 𝔹) . (∀(t : T) . p(t) = true ⟶ q(t) = true ⟶ ⊥) ⟶ (∀(ts : List(T)) . countWhen(λ(t : T) . g(t) ∧ᵦ p(t), ts) + countWhen(λ(t : T) . g(t) ∧ᵦ q(t), ts) ≤ countWhen(g, ts))
~~~

**范围**　逐次计算，没有一条动作记录会在两种情况中都被计入。

### 3372

推论　[`expressionCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L8142)

对固定的时刻表，若次数增加不使已经达标的同现次数失去资格，则扩大一个心理过程类时，它已有的每一种表达仍同它相配。

~~~text
∀(A, B, T : 𝒰) (times : List(T)) (gest : A → T → 𝔹) (mental : B → T → 𝔹) (often : ℕ → Prop) . (∀(n, m : ℕ) . often(n) ⟶ n ≤ m ⟶ often(m)) ⟶ (∀(a : A) (b, c : B) . (∀(t : T) . mental(b, t) = true ⟶ mental(c, t) = true) ⟶ expression(times, gest, mental, often, a, b) ⟶ expression(times, gest, mental, often, a, c))
~~~

**范围**　§138 以经常同时出现规定表达关系。模型在同一批记录内计数，把频度判据留作参数。

### 3373

推论　[`frequentCoincidence`](../../PhilosophyLean/LanguageConstruction.lean#L8157)

若零次不能算经常，凡在表达关系中相配的身体过程和心理过程，在表内至少有一次同时出现。

~~~text
∀(A, B, T : 𝒰) (times : List(T)) (gest : A → T → 𝔹) (mental : B → T → 𝔹) (often : ℕ → Prop) . ¬often(0) ⟶ (∀(a : A) (b : B) . expression(times, gest, mental, often, a, b) ⟶ (∃(t : T) . t ∈ times ∧ gest(a, t) = true ∧ mental(b, t) = true))
~~~

**范围**　见证取自按同现条件筛出的记录。§138 未给出分母或具体门槛。

## 在他人的身体上归属心理过程

[§§139–140，第 185–188 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=77>)

> Ausdrucksbeziehung (§ 138)

卡尔纳普借表达关系和他人的陈述，把心理过程归给已经作为物理对象构造出的其他人。§138 的表达关系来自自身记录。§140 的直接归属完成后，可以仿照补全自身心理的办法继续补充。

### 3374

推论　[`uniqueAttribution`](../../PhilosophyLean/LanguageConstruction.lean#L957)

若从对象取动作至多一种，由动作取相应心理过程也至多一种，则经这两步给对象作的归属至多一种。

~~~text
∀(A, B, C : 𝒰) (gesture : A → B → Prop) (expression : B → C → Prop) . SingleValued(gesture) ⟶ SingleValued(expression) ⟶ SingleValued(Attributed(gesture, expression))
~~~

**范围**　两项单值都是假设。缺少动作时可能没有任何归属。

### 3375

推论　[`expressionWitness`](../../PhilosophyLean/LanguageConstruction.lean#L8204)

若零次不算经常，则每一经表达关系作出的直接归属，都可查到他人的一项动作及自身记录中的一次同现。那次记录里有同类动作，也有相应的心理过程。

~~~text
∀(A, B, P, T : 𝒰) (gesture : P → A → Prop) (ts : List(T)) (visible : A → T → 𝔹) (psyche : B → T → 𝔹) (often : ℕ → Prop) . ¬often(0) ⟶ (∀(p : P) (b : B) . Attributed(gesture, expression(ts, visible, psyche, often), p, b) ⟶ (∃(a : A) (t : T) . gesture(p, a) ∧ t ∈ ts ∧ visible(a, t) = true ∧ psyche(b, t) = true))
~~~

**范围**　§140 采用 §138 就自身身体构造的表达关系。见证时刻属于自身的记录，他人作出动作另有其时刻。

### 3376

推论　[`embodied`](../../PhilosophyLean/LanguageConstruction.lean#L8188)

若动作来自他人的身体，解读与补全只给已知的质，则每次归属都仍落到那一身体、具有已知的质，并可追到某次直接解读或其后的一条补全链。

~~~text
∀(A, P, Q, T : 𝒰) (sign : P → A → Prop) (decipher : A → T × Q → Prop) (rule : Rel(T × Q)) (other : ClassOf(P)) (known : ClassOf(Q)) . (∀(p : P) (a : A) . sign(p, a) ⟶ other(p)) ⟶ (∀(a : A) (z : T × Q) . decipher(a, z) ⟶ known(π₂(z))) ⟶ (∀(z, w : T × Q) . rule(z, w) ⟶ known(π₂(w))) ⟶ (∀(p : P) (z : T × Q) . Ascribed(sign, decipher, rule, p, z) ⟶ other(p) ∧ known(π₂(z)) ∧ (∃(a : A) (w : T × Q) . sign(p, a) ∧ decipher(a, w) ∧ (w = z ∨ Chain(rule, w, z))))
~~~

**范围**　同一身体由归属规则逐步保留。可追溯不保证补出的心理事件实际发生。

## 由反复出现的标记取得词义

[§141，第 188–189 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=80>)

> Zuschreibung des Gewichts

书中先考虑物体是否靠近说话者、是否刺激其感官、是否在运动或特别显眼，由此给一次标记可能指向的对象分配权重。同样的标记还会在别处出现。

### 3378

推论　[`repeatedCue`](../../PhilosophyLean/LanguageConstruction.lean#L8217)

若 x 的累积权重已不低于 y，又添一次给 x 更大权重的标记，按相加法 x 就严格领先 y。

~~~text
∀(A, B : 𝒰) (w : A → B → ℕ) (a : A) (xs : List(A)) (x, y : B) . evidence(w, y, xs) ≤ evidence(w, x, xs) ⟶ w(a, y) < w(a, x) ⟶ evidence(w, y, a ∷ xs) < evidence(w, x, a ∷ xs)
~~~

**范围**　这里用自然数相加，重现也计入。只比较两个候选。

## 「卡尔打弗里茨」的三个词和事态

[§142，第 190–191 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=81>)

> Karl schlägt Fritz

§142 以「卡尔打弗里茨」说明两个对象和它们之间的关系怎样合成事态。确定句意时可以将三个词的权重相乘，再计入分量更大的第四因素，其中以事态确实成立为最强。对整句配属的把握程度又用于调整各词的配属。

### 3483

推论　[`bestReportsTie`](../../PhilosophyLean/LanguageConstruction.lean#L968)

若两种解释都达到全体候选中的最高分，两者分数相等。

~~~text
∀(A : 𝒰) (score : A → ℕ) (a, b : A) . Best(score, a) ⟶ Best(score, b) ⟶ score(a) = score(b)
~~~

**范围**　最高分允许并列。并列时不能只凭这个标准选出一项。

### 3377

推论　[`weightedWords`](../../PhilosophyLean/LanguageConstruction.lean#L971)

两个候选事态相较，若前者三个位置的词权重逐项不超过后者，三项乘积也就不超过后者。

~~~text
∀(A : 𝒰) (s, v, o : A → ℕ) (x, y : A) . s(x) ≤ s(y) ⟶ v(x) ≤ v(y) ⟶ o(x) ≤ o(y) ⟶ reportScore(s, v, o, x) ≤ reportScore(s, v, o, y)
~~~

**范围**　§142 以「卡尔打弗里茨」说明前项、关系和后项怎样合为一个事态。这里按文中提及的办法取三项权重的乘积。

### 3379

推论　[`totalWeight`](../../PhilosophyLean/LanguageConstruction.lean#L8225)

若第一候选的三词权重乘积为正，第二候选的乘积至少同样大，第四因素又较大，则第二候选的总权重更大。

~~~text
∀(A : 𝒰) (s, v, o, factor : A → ℕ) (x, y : A) . 0 < reportScore(s, v, o, x) ⟶ reportScore(s, v, o, x) ≤ reportScore(s, v, o, y) ⟶ factor(x) < factor(y) ⟶ reportScore(s, v, o, x) · factor(x) < reportScore(s, v, o, y) · factor(y)
~~~

**范围**　§142 把已成立的事态排在第四因素的首位，其次是尚不知是否成立，再按关系前后域等条件细分。这里取乘法，只用到因素的大小次序。

### 3380

推论　[`wordFromReport`](../../PhilosophyLean/LanguageConstruction.lean#L8231)

若第二项的初始词权重不低于第一项，相应报告的把握程度所给的增量又更大，则按加法更新后第二项的词权重较大。

~~~text
∀(A : 𝒰) (initial, security, revised : A → ℕ) (x, y : A) . initial(x) ≤ initial(y) ⟶ security(x) < security(y) ⟶ (∀(a : A) . revised(a) = initial(a) + security(a)) ⟶ revised(x) < revised(y)
~~~

**范围**　第 191 页把报告与事态配属的把握程度用于调整相应位置上词与对象的配属。加法是这里选的计算法，书中没有指定数值。

## 直观理解与理解内容的函数依赖

[§143，第 191–192 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=83>)

> der verstehbare und verstandene Inhalt

§143 承认理解一句话时可以直观把握它的内容。卡尔纳普同时主张，所理解的内容取决于表达的性质。这种依赖在记录到的表达描述上可以写成函数关系。

### 3381

概念与条件　[`functionalDependence`](../../PhilosophyLean/LanguageConstruction.lean#L8243)

在实际记录过的表述特征上有函数逐次给出所理解内容，当且仅当描述相同的两次内容总相同。

~~~text
∀(A, B, E : 𝒰) (sign : E → A) (content : E → B) . (∃(f : recorded(sign) → B) . ∀(e : E) . f(occurrence(sign, e)) = content(e)) ↔ (∀(x, y : E) . sign(x) = sign(y) ⟶ content(x) = content(y))
~~~

**范围**　只对已出现的描述取值。证明不安排理解时意识到的推理次序。

### 3382

推论　[`contentFromDescriptions`](../../PhilosophyLean/LanguageConstruction.lean#L8254)

若理解的内容由表达的描述按函数确定，则对内容的任一判断，都有对已记录描述的判断与它逐次等值。

~~~text
∀(A, B, E : 𝒰) (sign : E → A) (content : E → B) . (∃(f : recorded(sign) → B) . ∀(e : E) . f(occurrence(sign, e)) = content(e)) ⟶ (∀(p : B → Prop) . ∃(q : recorded(sign) → Prop) . ∀(e : E) . p(content(e)) ↔ q(occurrence(sign, e)))
~~~

**范围**　§143 说到的函数依赖可以用来重述判断。实际理解一句话时是否逐步作了这些操作，另属理解过程的描述。

## 利用已筛过的他人陈述

[§144，第 192–193 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=84>)

> Auswahl der zuverlässigen Angaben

本节暂定可信的陈述已选出，再看利用它们的内容怎样扩展可以构造的范围。归入一项内容和把它登记在说话者名下会留下不同的信息。

### 3383

概念与条件　[`speakerLost`](../../PhilosophyLean/LanguageConstruction.lean#L8268)

内容进入采信表，当且仅当至少有一位说话者名下录有这项内容。两次说出相同内容，分别只取信其中一次，可使内容表相同而署名表不同。

~~~text
∀(E, P, Q : 𝒰) (trusted : E → Prop) (speaker : E → P) (say : E → Q) (q : Q) . (conveyed(trusted, say, q) ↔ (∃(p : P) . credited(trusted, speaker, say, p, q))) ∧ (∃(t, u : 𝔹 → Prop) . conveyed(t, λ(x : 𝔹) . ⋆) = conveyed(u, λ(x : 𝔹) . ⋆) ∧ credited(t, id, λ(x : 𝔹) . ⋆) ≠ credited(u, id, λ(x : 𝔹) . ⋆))
~~~

**范围**　从署名表略去说话者可得内容表，反查有时无法唯一认回来源。

## 用 M 的体验重新展开构造

[§145，第 193–194 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=85>)

> Welt des M

把先前定义中的 Er 换成 M 的体验间的相应关系，新对象加上 M 的标记。这个分支从体系中已经构成的身体和心理归属出发，在较高层次重走先前步骤。

### 3384

推论　[`indexedSenses`](../../PhilosophyLean/LanguageConstruction.lean#L8300)

试把 M 的回忆关系取成先后已定且两次归属的质中有相似一对。按它构造的感觉类正是代回这些条件所得的各分区，每条回忆链也是先后关系的链。

~~~text
∀(F, Q : 𝒰) (mode : Threshold) (c : Census(F)) (attributed : F → Q → Prop) (prior : Rel(F)) (akin : Rel(Q)) . senseFamily(mode, c, branchEr(attributed, prior, akin)) = components(rawEdge(mode, c, λ(x, y : F) . prior(x, y) ∧ (∃(a, b : Q) . attributed(x, a) ∧ attributed(y, b) ∧ akin(a, b)))) ∧ (∀(x, y : F) . Chain(branchEr(attributed, prior, akin), x, y) ⟶ Chain(prior, x, y))
~~~

**范围**　ErM 的具体判据由本例选取。代回仍用 §119 经校读的质类条件。

## 主体间的身体配属和系统的扩展

[§§146–147，第 194–198 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=87>)

> Die intersubjektive Zuordnung

在 M 的系统中，M 的身体占据从本位出发的角色。要找与我的身体对应的对象，则须找 M 所构造的我的身体。已有的对应还要逐步延伸到低层的体验、质和感觉类。

### 3385

例证　[`twoIndices`](../../PhilosophyLean/LanguageConstruction.lean#L8317)

设 i、M、N 两两相异，有序对先记系统所属者，再记所谈者。从 i 转到 M，谈 i 的项由自身变为他人，谈 M 的项由他人变为自身，谈 N 的项两边都指他人。无论给各人怎样配色，把 i 谈自身那一项移到 M 的系统后，所谈者的颜色仍是 i 的颜色。

~~~text
∀(P, Q : 𝒰) (i, m, n : P) . i ≠ m ⟶ n ≠ i ⟶ n ≠ m ⟶ own(⟨i, i⟩) ∧ own(⟨m, m⟩) ∧ ¬own(counterpart(m, ⟨i, i⟩)) ∧ ¬own(⟨i, m⟩) ∧ counterpart(m, ⟨i, m⟩) = ⟨m, m⟩ ∧ ¬own(⟨i, n⟩) ∧ ¬own(counterpart(m, ⟨i, n⟩)) ∧ (∀(colour : P → Q) . colour(π₂(counterpart(m, ⟨i, i⟩))) = colour(i))
~~~

**范围**　只看所谈者给出的颜色因而保持。若描述还看本位是谁，换系统可能改变判断。

### 3386

概念与条件　[`sharedRecord`](../../PhilosophyLean/LanguageConstruction.lean#L8328)

两份部分记录能同被一份记录逐项保留，当且仅当拿一份补另一份的缺值时两个方向结果相同。

~~~text
∀(P, Q : 𝒰) (a, b : P → Option(Q)) . (∃(c : P → Option(Q)) . keeps(a, c) ∧ keeps(b, c)) ↔ completeByAnalogy(a, b) = completeByAnalogy(b, a)
~~~

**范围**　同一索引已先确定。两边已有而相冲突的值无法都保留。

### 3387

推论　[`counterpartsAtStage`](../../PhilosophyLean/LanguageConstruction.lean#L8345)

若每一对象到某一阶段都有对应项，已有的配属随构造继续而保留，则对任一有限对象表，总有一阶段使表内各项都有对应项。

~~~text
∀(A : 𝒰) (hasMatch : ℕ → A → Prop) . (∀(i, j : ℕ) . i ≤ j ⟶ (∀(x : A) . hasMatch(i, x) ⟶ hasMatch(j, x))) ⟶ (∀(x : A) . ∃(i : ℕ) . hasMatch(i, x)) ⟶ (∀(xs : List(A)) . ∃(j : ℕ) . ∀(x : A) . x ∈ xs ⟶ hasMatch(j, x))
~~~

**范围**　§147 末说就每个对象而言，只要另一系统构造得足够远，便能构造相应项。把阶段编号并假定配属持续，是合并有限张记录所用的条件。

## 从系统间的配合取主体间对象

[§148，第 198–199 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=90>)

> intersubjektiven Gegenstand

从各系统与本系统的对应得到任意两系统间的对应。把各系统中彼此相配的项收成一类，便可对这一类说原来能随代表转移的性质。下面将已完成的对应加强为与共同参照系统之间给定的关系同构。

### 3388

推论　[`intersubjectiveTransfer`](../../PhilosophyLean/LanguageConstruction.lean#L990)

若从共同参照项出发，一项性质在两条对应上都保持真假，则沿这两条对应合成的跨系统映射也保真且保假。

~~~text
∀(A, B, C : 𝒰) (r : Rel(A)) (s : Rel(B)) (t : Rel(C)) (i : RelationIso(r, s)) (j : RelationIso(r, t)) (P : ClassOf(A)) (Q : ClassOf(B)) (U : ClassOf(C)) . Transfer(i, P, Q) ⟶ Transfer(j, P, U) ⟶ Transfer(across(i, j), Q, U)
~~~

**范围**　沿第一条的逆回到共同参照，再沿第二条出去。

### 3533

推论　[`oneInEach`](../../PhilosophyLean/LanguageConstruction.lean#L8367)

选定一个带系统编号的对象，指定另一系统，就有且只有一个当地对象与它共用同一参照项。

~~~text
∀(A, B, I : 𝒰) (base : Rel(B)) (localRel : I → Rel(A)) (charts : Π(i : I) . RelationIso(base, localRel(i))) (p : I × A) (j : I) . Describes(λ(y : A) . align(charts, p, ⟨j, y⟩), forward(across(charts(π₁(p)), charts(j)), π₂(p)))
~~~

**范围**　存在与唯一依赖给定的双射。是否已完成全部对应须对照 §147。

### 3389

推论　[`throughThird`](../../PhilosophyLean/LanguageConstruction.lean#L8376)

由一个系统经中间系统去第三个，所得项同直接去第三个相等。

~~~text
∀(A, B, I : 𝒰) (base : Rel(B)) (localRel : I → Rel(A)) (charts : Π(i : I) . RelationIso(base, localRel(i))) (i, j, k : I) (x : A) . forward(across(charts(j), charts(k)), forward(across(charts(i), charts(j)), x)) = forward(across(charts(i), charts(k)), x)
~~~

**范围**　各对应都由同一套参照映射诱导，中间一进一出互相抵消。

### 3390

推论　[`intersubjectiveClass`](../../PhilosophyLean/LanguageConstruction.lean#L8381)

与给定项相配的所有项构成一个对应关系的圈。两项相配当且仅当它们各自所得的圈相等。

~~~text
∀(A, B, I : 𝒰) (base : Rel(B)) (localRel : I → Rel(A)) (charts : Π(i : I) . RelationIso(base, localRel(i))) (p, q : I × A) . Circle(align(charts), align(charts, p)) ∧ (align(charts, p, q) ↔ align(charts, p) = align(charts, q))
~~~

**范围**　以回到同一参照项界定相配，故该关系传递。

### 3391

概念与条件　[`classPredicate`](../../PhilosophyLean/LanguageConstruction.lean#L8393)

一个判断对相配项保持真假，当且仅当可改写为对相应整类的判断。

~~~text
∀(A, B, I : 𝒰) (base : Rel(B)) (localRel : I → Rel(A)) (charts : Π(i : I) . RelationIso(base, localRel(i))) (f : ClassOf(I × A)) . (∀(p, q : I × A) . align(charts, p, q) ⟶ (f(p) ↔ f(q))) ↔ (∃(F : ClassOf(ClassOf(I × A))) . ∀(p : I × A) . f(p) ↔ F(align(charts, p)))
~~~

**范围**　这里只给出外延谓词。要在某门具体科学的语言里写出译句还要给表达手段。

## 把陈述所属的主体写进陈述

[§149，第 200 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=91>)

> das Subjekt mit in die Aussage

科学中常以同一词称各系统中的对应项和它们构成的整类。对随本位而变的陈述，卡尔纳普提出把主体也写入陈述，使据以判断的那个本位固定下来。

### 3392

推论　[`observerParameter`](../../PhilosophyLean/LanguageConstruction.lean#L8408)

指定系统 i，每一项都先转到 i 再判原性质。新判断在 i 内同原判断一致，并可全域改写为对对应类的判断。

~~~text
∀(A, B, I : 𝒰) (base : Rel(B)) (localRel : I → Rel(A)) (charts : Π(i : I) . RelationIso(base, localRel(i))) (f : ClassOf(I × A)) (i : I) . (∀(x : A) . indexed(charts, f, i, ⟨i, x⟩) ↔ f(⟨i, x⟩)) ∧ (∃(F : ClassOf(ClassOf(I × A))) . ∀(p : I × A) . indexed(charts, f, i, p) ↔ F(align(charts, p)))
~~~

**范围**　这里保持的是「以 i 来看」的结果。没有要求各系统各从自己的位置作同一判断。

## 脱帽致意的习俗

[§150，第 200–201 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=92>)

> Sitte des Grüßens durch Abnehmen des Hutes

在指定的社会范围和时间里，成员有某种心理倾向，遇到某类场合会有某类意愿。卡尔纳普用这种显现来刻画脱帽致意的习俗。这里试把倾向读作对所有适用成员和场合的条件。

### 3393

概念与条件　[`greetingScope`](../../PhilosophyLean/LanguageConstruction.lean#L1003)

把成员范围和场合限制一并施加，按这里的全称读法，有此习俗等价于适用的全体成员都具备这种倾向。

~~~text
∀(A : 𝒰) (member, occasion, disposition : A → Prop) . GreetingCustom(member, occasion, disposition) ↔ Included(λ(a : A) . member(a) ∧ occasion(a), disposition)
~~~

**范围**　§150 先限定群体和时期，再说明成员在某类场合的意愿。这里把成员资格和处在相应场合都记在被考察的项上。

### 3394

概念与条件　[`greetingOccasions`](../../PhilosophyLean/LanguageConstruction.lean#L8434)

逐一要求每名成员在每个适用场合有相应意愿，等价于将这种遍及适用场合的意愿倾向归给每名成员。

~~~text
∀(I, P : 𝒰) (people : ClassOf(P)) (situation : ClassOf(I)) (will : P → I → Prop) . inclination(people, situation, will) ↔ GreetingCustom(people, λ(x : P) . ⊤, λ(p : P) . ∀(i : I) . situation(i) ⟶ will(p, i))
~~~

**范围**　把脱帽致意的倾向读作全称条件。后一写法把场合限制移进对成员倾向的说明，成员范围仍限于指定群体。

## 以显现刻画更高层的文化对象

[§151，第 201–203 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=93>)

> Relationsgefüge von Menschen

国家的例子以人之间的关系结构为对象，靠相应显现来刻画它。要从较初级的文化对象继续向上，除了哪些人参与，还要说明他们怎样关联。

### 3395

例证　[`organisation`](../../PhilosophyLean/LanguageConstruction.lean#L8443)

三项都参与关系，排成 0 到 1 再到 2，或由 0 分别指向 1、2。两种结构不能同构。

~~~text
(∀(i : Fin(3)) . Field(inLine, i) ∧ Field(directed, i)) ∧ ¬Nonempty(RelationIso(inLine, directed))
~~~

**范围**　前者存在连续两步，后者没有。例子只显示名册之外的结构差别。

### 3484

推论　[`culturalTranslation`](../../PhilosophyLean/LanguageConstruction.lean#L1009)

若高层对象到习俗、习俗到心理、心理到底层各有构造规则，依次替换原子句后，每个高层命题在任一情形中的真值不变。

~~~text
∀(W, A, B, C, D : 𝒰) (higher : Vocabulary(W, A)) (custom : Vocabulary(W, B)) (mind : Vocabulary(W, C)) (base : Vocabulary(W, D)) (institution : Constitution(higher, custom)) (manifestation : Constitution(custom, mind)) (mental : Constitution(mind, base)) (p : Formula(A)) (w : W) . eval(higher(w), p) = eval(base(w), replaceAtoms(rule(mental), replaceAtoms(rule(manifestation), replaceAtoms(rule(institution), p))))
~~~

**范围**　三段回译规则作为输入给定。§151 的国家例还要实际给出所用显现。

## 价值体验与价值的构造

[§152，第 203–204 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=95>)

> die Beschaffenheit der Werterlebnisse

伦理价值可从良心、义务、责任等体验入手，审美价值会用到欣赏和创作。体验的具体特征须待分析。书中还给出实在论的说法，把价值看作感受意向所及的对象，并对其中的形而上学成分保持中立。

### 3396

推论　[`valueDetermination`](../../PhilosophyLean/LanguageConstruction.lean#L8465)

给定由价值体验构造价值、由先前各项构造价值体验的规则，则价值陈述可还原到先前的词汇。两种情形对价值体验的描述逐项相同时，关于价值的每个公式也取同一真值。

~~~text
∀(A, B, I, W : 𝒰) (v : Vocabulary(W, A)) (experience : Vocabulary(W, B)) (base : Vocabulary(W, I)) (branch : Constitution(v, experience)) (prior : Constitution(experience, base)) . ReducibleTo(v, base) ∧ (∀(x, y : W) . (∀(b : B) . experience(x, b) = experience(y, b)) ⟶ (∀(p : Formula(A)) . eval(v(x), p) = eval(v(y), p)))
~~~

**范围**　§152 将价值与价值感受的关系比作物与知觉的关系。这里假定已有相应定义，只核对书中所取的逻辑规定关系。

## 用高层规律指认基本关系

[§§153–154，第 204–207 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=98>)

> fundierte Relationen

仅说各层可回到 Er，仍留有一个非逻辑常项。卡尔纳普拟用高层对象的规律指认基本关系，并将候选限于有可经验根据的关系。他把这种有根据性作为逻辑原始概念的想法尚属试探。以下检验各条件都在同构下保持时会怎样。

### 3534

推论　[`exchanged`](../../PhilosophyLean/LanguageConstruction.lean#L8479)

在可判同一的域内，若原关系中有一条单向边，就有一个同域的关系与原关系不同而同构。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (r : Rel(E)) (x, y : E) . r(x, y) ⟶ ¬r(y, x) ⟶ (∃(s : Rel(E)) . r ≠ s ∧ Nonempty(RelationIso(r, s)))
~~~

**范围**　证明交换这条单向边两端的编号，便得到所需的第二张关系表。结论只要求有这样的表和同构。

### 3397

推论　[`quantifiedTest`](../../PhilosophyLean/LanguageConstruction.lean#L8515)

对只用关系、同一及所给逻辑操作写成的语句，要求它在全部赋值下为真，这个要求在同构下保持。

~~~text
∀(E : 𝒰) (p : Statement) . invariant(λ(r : Rel(E)) . ∀(w : ℕ → E) . interpret(r, w, p))
~~~

**范围**　若有自由变元，此处已按所有赋值封闭。没有检验带固定个体名的语言。

### 3398

推论　[`highLaws`](../../PhilosophyLean/LanguageConstruction.lean#L8505)

若有根据性和任一条所用规律都随同构保持，在有单向边的关系上就不能凭这些条件唯一认出原表。

~~~text
∀(E, I : 𝒰) (inst : DecidableEq(E)) (r : Rel(E)) (x, y : E) . r(x, y) ⟶ ¬r(y, x) ⟶ (∀(fund : ClassOf(Rel(E))) (law : I → ClassOf(Rel(E))) . invariant(fund) ⟶ (∀(i : I) . invariant(law(i))) ⟶ ¬Describes(λ(u : Rel(E)) . fund(u) ∧ (∀(i : I) . law(i, u)), r))
~~~

**范围**　即使同时要求整族规律，换名表也同样合格。前提特别包括有根据性也不受换名影响。

## 用唯一描述消去 Er

[§155，1966 年版第 208–209 页，参看 §119](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=115>)

> die einzige fundierte Relation

取足够高层的经验判断，抽出其中的 Er 得到 L(R)，再把 Er 指认为唯一有根据且满足 L 的关系。书中试取颜色体三维的 L6。页末式 (2)、(3) 保留了 §119 的 α ⊂ δ，以下 L6 的具体检验沿用依 §112 作的校读。

### 3399

推论　[`eliminateEr`](../../PhilosophyLean/LanguageConstruction.lean#L1026)

若有根据且满足规律的关系恰有 Er，对 Er 的判断就等价于有某个合格关系使该判断成立。

~~~text
∀(E : 𝒰) (Er : Rel(E)) (fund, law, statement : Rel(E) → Prop) . Describes(λ(r : Rel(E)) . fund(r) ∧ law(r), Er) ⟶ (statement(Er) ↔ (∃(r : Rel(E)) . fund(r) ∧ law(r) ∧ statement(r)))
~~~

**范围**　从存在回到原判断用唯一性。这里已把指认的成功作为前提。式中量化的是谓词和关系，未检查写出这些判断的语句中是否还出现 Er。

### 3400

概念与条件　[`scopeOfElimination`](../../PhilosophyLean/LanguageConstruction.lean#L8536)

对任意关系谓词都准许这样的存在式改写，当且仅当合格条件唯一刻画指定关系。

~~~text
∀(E : 𝒰) (r : Rel(E)) (fund, law : ClassOf(Rel(E))) . (∀(statement : ClassOf(Rel(E))) . statement(r) ↔ (∃(u : Rel(E)) . fund(u) ∧ law(u) ∧ statement(u))) ↔ Describes(λ(u : Rel(E)) . fund(u) ∧ law(u), r)
~~~

**范围**　任意谓词也包括直接检查是否就是该关系。把允许的语言限到结构不变句时要重验必要性。

### 3401

概念与条件　[`oneQuestion`](../../PhilosophyLean/LanguageConstruction.lean#L8546)

给定关系已合格。对一个判断和它的否定都能作存在式改写，当且仅当所有合格关系对这个判断给相同答案。

~~~text
∀(E : 𝒰) (r : Rel(E)) (eligible, answer : ClassOf(Rel(E))) . eligible(r) ⟶ ((answer(r) ↔ (∃(u : Rel(E)) . eligible(u) ∧ answer(u))) ∧ (¬answer(r) ↔ (∃(u : Rel(E)) . eligible(u) ∧ ¬answer(u))) ↔ (∀(u : Rel(E)) . eligible(u) ⟶ (answer(u) ↔ answer(r))))
~~~

**范围**　只检验一个判断及其否定，可以有多个合格关系。

### 3402

反例　[`reversalOfL6`](../../PhilosophyLean/LanguageConstruction.lean#L8524)

若 Er 有单向边而逆关系也有根据，则有根据性加上代回的 L6 无法唯一刻画 Er。

~~~text
∀(E : 𝒰) (mode : Threshold) (c : Census(E)) (r : Rel(E)) (five : DzFive(ClassOf(E))) (dim : Homogeneous(ClassOf(E))) (fund : ClassOf(Rel(E))) . fund(converse(r)) ⟶ (∃(x, y : E) . r(x, y) ∧ ¬r(y, x)) ⟶ ¬Describes(λ(u : Rel(E)) . fund(u) ∧ expressionFive(mode, c, u, five, dim), r)
~~~

**范围**　按 3325，倒转每条边不改变这个维数判断。若它本来为假，原关系也不合格。

### 3403

推论　[`reversalBlocksUniqueness`](../../PhilosophyLean/LanguageConstruction.lean#L1045)

若逆关系有根据，原关系有单向边，且原来的 Ae 满足所选规律，那么有根据性和这条只依赖 Ae 的规律不能唯一指认原关系。

~~~text
∀(E : 𝒰) (Er : Rel(E)) (fund, law : Rel(E) → Prop) . fund(converse(Er)) ⟶ (∃(x, y : E) . Er(x, y) ∧ ¬Er(y, x)) ⟶ law(Ae(Er)) ⟶ ¬Describes(λ(r : Rel(E)) . fund(r) ∧ law(Ae(r)), Er)
~~~

**范围**　两张表给同一 Ae。具体查逆关系是否有根据，不能靠这个对称化步骤决定。

## 基本关系数目及相似回忆的两项猜想

[§156，第 209–210 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=101>)

> ausdrücklich als Vermutungen bezeichnet

§156 第 5 条说少数基本关系就够用。第 6 条进一步猜想只须一种，第 9 条猜想可以取相似回忆 Er 为这一种。两条猜想分别列在形式的和材料的论题中。

### 3404

推论　[`singleBasisConjectures`](../../PhilosophyLean/LanguageConstruction.lean#L8560)

若相似回忆 Er 单独够用，则有一种基本关系单独够用，而且一切由这种充分性推出的条件都适用于 Er。

~~~text
∀(E : 𝒰) (er : Rel(E)) (sufficient : Rel(E) → Prop) . sufficient(er) ⟶ (∃(r : Rel(E)) . sufficient(r)) ∧ (∀(p : Rel(E) → Prop) . (∀(r : Rel(E)) . sufficient(r) ⟶ p(r)) ⟶ p(er))
~~~

**范围**　§156 把第 6 条和第 9 条都列为猜想。这里以第 9 条为前提，用其中指明的 Er 给第 6 条提供见证。

## 构造体系中的概念秩序

[§157，第 211–212 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=102>)

> in der einheitlichen Ordnung der Begriffe

§157 以构造系统中的概念秩序为据，说明怎样使已有的哲学论述更精确。下面考察上层判断经逐句回译后对基础判断的依赖。

### 3406

推论　[`orderingSharpensNoFact`](../../PhilosophyLean/LanguageConstruction.lean#L9653)

若每项上层判断都有在各情形中同真的基础译文，则两个情形在全体基础判断上没有差异，在全体这类上层判断上也没有差异。

~~~text
∀(A, Q, W : 𝒰) (base : A → W → Prop) (upper : Q → W → Prop) (translate : Q → A) . (∀(q : Q) (w : W) . upper(q, w) ↔ base(translate(q), w)) ⟶ (∀(x, y : W) . (∀(a : A) . base(a, x) ↔ base(a, y)) ⟶ (∀(q : Q) . upper(q, x) ↔ upper(q, y)))
~~~

**范围**　前提是译式已给出并逐句保真。比较项是两个情形的真假记录。

## 棕色在两种排列中占据的区域

[§158，第 213–216 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=105>)

> Punkt des Farbkörpers

棕色在时空中可散在互不连通的区域。到了颜色体，指定一种精确棕调就只占一点，泛指棕色又可占一个连通区域。把占据连通区域作为个体性的判据，就得说明依据哪种排列。

### 3407

推论　[`orderRelativeIndividuality`](../../PhilosophyLean/LanguageConstruction.lean#L9668)

若有两个棕色样本，所有棕色样本色码相同，且两样本位置之间有一个空缺的棕色位置，则棕色按色码连通，按位置不连通。

~~~text
∀(A : 𝒰) (hue, pos : A → ℕ) (brown : ClassOf(A)) (a, b : A) . brown(a) ⟶ brown(b) ⟶ (∀(x : A) . brown(x) ⟶ hue(x) = hue(a)) ⟶ (∀(gap : ℕ) . pos(a) < gap ⟶ gap < pos(b) ⟶ (∀(x : A) . brown(x) ⟶ pos(x) ≠ gap) ⟶ Connected(hue, brown) ∧ ¬Connected(pos, brown))
~~~

**范围**　这里用自然数坐标，中间每一格都有该类成员才算无间断。色码相同取的是精确色调一例。

### 3408

例证　[`sameCarrierDifferentOrders`](../../PhilosophyLean/LanguageConstruction.lean#L9682)

同一对项都给坐标 0 就连通，分别放在 0 和 2 则不连通。

~~~text
Connected(λ(x : 𝔹) . 0, λ(x : 𝔹) . ⊤) ∧ ¬Connected(λ(x : 𝔹) . if x = true then 2 else 0, λ(x : 𝔹) . ⊤)
~~~

**范围**　结构变化只来自坐标 1 在第二种排列中缺项。

## 称谓、指称与同一

[§159，第 216–217 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=108>)

> der 22. März 1832

答复 A 先生的生日是哪一天，答案用日期再指一次所问的那天。两称谓可以有相同所指而给出不同认识。这里分开核对称谓、唯一描述和可用于替换的判断范围。

### 3535

例证　[`differentNamesSameDenotation`](../../PhilosophyLean/LanguageConstruction.lean#L9702)

生日称谓和日历称谓是两个不同记号，给定解释把两者都送到同一项。

~~~text
birthday ≠ calendar ∧ dateDenotation(birthday) = dateDenotation(calendar)
~~~

**范围**　单元值域预设了共同所指。例中日期来自书中答句，模型没有查出生日。

### 3405

概念与条件　[`identityByDescription`](../../PhilosophyLean/LanguageConstruction.lean#L1061)

两个描述各自唯一刻画一个对象，所刻画的对象相同，当且仅当有一项同时满足这两个描述。

~~~text
∀(A : 𝒰) (P, Q : ClassOf(A)) (a, b : A) . Describes(P, a) ⟶ Describes(Q, b) ⟶ (a = b ↔ (∃(x : A) . P(x) ∧ Q(x)))
~~~

**范围**　若省去唯一性，共同满足者只保证外延有交集。

### 3409

概念与条件　[`reportCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L9644)

同一类型的两项在一切谓词下同真同假，当且仅当两项相同。

~~~text
∀(A : 𝒰) (x, y : A) . SameReports(x, y) ↔ x = y
~~~

**范围**　一切谓词包含「与第一项相等」。只取现有报道时未必有这项检验。

## 电车的车型、班次、各时状态和观察者

[§159，第 217–220 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=109>)

> der Bautypus (als Klasse von Wagen)

两地车辆同型、今天和昨天搭同一班、眼前的车以前跑十号线、我所搭的车正是你所见的车。四句话分别按车型、时刻表、同一物的状态和系统间对应来认同。卡尔纳普也把每个说法重写为相应高层对象的严格同一。

### 3413

概念与条件　[`representativeEquality`](../../PhilosophyLean/LanguageConstruction.lean#L9709)

同一分类下两项所得结果相同，当且仅当有一个共同的高层项由两者各自代表。

~~~text
∀(A, H : 𝒰) (classify : A → H) (x, y : A) . classify(x) = classify(y) ↔ (∃(h : H) . Represents(classify, x, h) ∧ Represents(classify, y, h))
~~~

**范围**　关键在先定分类函数。换到班次，同型车也可能分开。

### 3410

例证　[`sameKindNeedNotSameToken`](../../PhilosophyLean/LanguageConstruction.lean#L9717)

把两个不同项都划到唯一的型，它们同型而仍为两项。

~~~text
∃(classify : 𝔹 → 𝟙) (x, y : 𝔹) . classify(x) = classify(y) ∧ x ≠ y
~~~

**范围**　适合第一句按构造与外观归类所作的识别。

### 3411

推论　[`tramStates`](../../PhilosophyLean/LanguageConstruction.lean#L9723)

若车的线束中有一条线，截在两个不同时刻所得的状态一定不同。

~~~text
∀(I, T, S : 𝒰) (path : I → T → S) (i : I) (t, u : T) . t ≠ u ⟶ state(bundle(path), t) ≠ state(bundle(path), u)
~~~

**范围**　时间坐标也在点中。两个状态可以同属一车，正是第三句所用的发生同一。

### 3412

推论　[`tramObservers`](../../PhilosophyLean/LanguageConstruction.lean#L9734)

系统编号不同而彼此对应的两项自身不同，取各自的主体间对应类后却在所有类谓词上同答。

~~~text
∀(I, B, A : 𝒰) (base : Rel(B)) (loc : I → Rel(A)) (charts : Π(i : I) . RelationIso(base, loc(i))) (p, q : I × A) . π₁(p) ≠ π₁(q) ⟶ align(charts, p, q) ⟶ p ≠ q ∧ SameReports(align(charts, p), align(charts, q))
~~~

**范围**　第四句的共同所指在取类这一步得到。两份有观察者标记的记录仍不同。

## 用句子的真值判据说明构造上的本质

[§§160–161，第 220–223 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=113>)

> Kriterien der Wahrheit derjenigen Sätze

§160 回顾心理、物理和文化对象各自的构造层次。§161 把一项对象记号的意义落实到它能进入的句子上，由构造式逐层给出判明这些句子真假的办法。

### 3414

推论　[`reductionComposes`](../../PhilosophyLean/LanguageConstruction.lean#L9746)

若上层句按第一规则译到中层保真，中层再译到底层也保真，则两规则相接给出保真的底层译式。

~~~text
∀(Q, A, B : 𝒰) (upper : Q → Prop) (middle : A → Prop) (lower : B → Prop) (f : Q → A) (g : A → B) . Reduces(upper, middle, f) ⟶ Reduces(middle, lower, g) ⟶ Reduces(upper, lower, g ∘ f)
~~~

**范围**　给出这两步的复合，不替各类对象选定具体译法。

### 3536

推论　[`sentenceCriteriaDetermineUse`](../../PhilosophyLean/LanguageConstruction.lean#L9753)

依同一保真规则译成同一基础句的两个上层句，真值相同。

~~~text
∀(Q, A : 𝒰) (upper : Q → Prop) (lower : A → Prop) (translate : Q → A) . Reduces(upper, lower, translate) ⟶ (∀(q, r : Q) . translate(q) = translate(r) ⟶ (upper(q) ↔ upper(r)))
~~~

**范围**　相同的是两句的真值，译式相同本身未说明它们各自的认识价值。

### 3537

推论　[`criteriaByTranslation`](../../PhilosophyLean/LanguageConstruction.lean#L9759)

给定同一组陈述的两套还原方案，则每一条陈述在两套译法下所得的真值条件彼此等值。

~~~text
∀(Q, A, B : 𝒰) (upper : Q → Prop) (first : A → Prop) (second : B → Prop) (f : Q → A) (g : Q → B) . Reduces(upper, first, f) ⟶ Reduces(upper, second, g) ⟶ (∀(q : Q) . first(f(q)) ↔ second(g(q)))
~~~

**范围**　§§160–161 由关于对象的陈述追溯其真值判据，以说明对象在构造体系中的位置。这里假定已有两套译法，逐句比较所得的条件。

## 星的排列与元素种类

[§162，第 223–225 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=115>)

> Ordnungsformen des éinen, einheitlichen Gebietes

书中设想星除了相互关系没有可辨属性。即使同一批星有许多可描述的排列方式，用排列方式的数目来数元素种类也会改换计数对象。卡尔纳普以此说明怎样看待身心诸种构造形式。

### 3538

例证　[`oneBaseManyForms`](../../PhilosophyLean/LanguageConstruction.lean#L9769)

两个元素上就有三种不同关系，取同一、全关系和空关系即可。

~~~text
∃(r, s, t : Rel(𝔹)) . r ≠ s ∧ s ≠ t ∧ r ≠ t
~~~

**范围**　三者共用一个类型，参与各关系的实际端点却可以不同。

### 3415

概念与条件　[`formsDoNotAddElements`](../../PhilosophyLean/LanguageConstruction.lean#L9786)

把两种关系并起来，所见端点与第一种关系完全相同，当且仅当第二种关系每条边的两端原已在第一种中出现。

~~~text
∀(A : 𝒰) (r, s : Rel(A)) . (∀(x : A) . Incident(λ(i, j : A) . r(i, j) ∨ s(i, j), x) ↔ Incident(r, x)) ↔ (∀(x, y : A) . s(x, y) ⟶ Incident(r, x) ∧ Incident(r, y))
~~~

**范围**　这里核对哪些项实际出现。两种关系可在一个类型上谈，是先行设定。

## 自我在构造中的位置

[§163，第 226 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=117>)

> Klasse der Elementarerlebnisse

卡尔纳普用基本体验的类表达自我，把类的统一用法接回 §37。为同他人区别而引进自我是在已有他人心理构造之后，基本体验的表达式里尚未设这个项。

### 3416

概念与条件　[`egoCollectsExactly`](../../PhilosophyLean/LanguageConstruction.lean#L9806)

能从自我这个子类型取出 e 作为底层值，当且仅当 e 属于指定的基本体验类。

~~~text
∀(E : 𝒰) (experience : ClassOf(E)) (e : E) . (∃(x : Ego(experience)) . val(x) = e) ↔ experience(e)
~~~

**范围**　这里只检查成员范围。类怎样表达共同性仍要连同 §37 的准对象说来读。

### 3539

概念与条件　[`experienceOfClass`](../../PhilosophyLean/LanguageConstruction.lean#L9815)

在按基本体验类构造的自我中有满足某项条件的成员，当且仅当有基本体验满足这项条件。

~~~text
∀(E : 𝒰) (experience : ClassOf(E)) (p : E → Prop) . (∃(x : Ego(experience)) . p(val(x))) ↔ (∃(e : E) . experience(e) ∧ p(e))
~~~

**范围**　§163 由「我体验」说到有一次体验。这里以对体验的量化改写涉及体验类成员的说法。类的构造次序见 §§65、132。

## 感知树时所意指的树

[§164，第 226–228 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=118>)

> gemeinten Baum

所意指的树也可能出现于梦或幻觉。卡尔纳普提出两项条件，体验属于表现那棵树的体验秩序，该秩序又具有可区分现实与非现实的构造形式。是否纳入实际经验世界要另查。

### 3418

例证　[`intentionHasTwoConditions`](../../PhilosophyLean/LanguageConstruction.lean#L9829)

同一归属表可让一对两项条件俱足，另一对只有归属，再一对只有对象形式合格。后两对都不构成这里的意向关系。

~~~text
∃(belongs : 𝔹 → 𝔹 → Prop) (kind : ClassOf(𝔹)) . Intends(belongs, kind, true, true) ∧ (belongs(false, false) ∧ ¬Intends(belongs, kind, false, false)) ∧ kind(true) ∧ ¬Intends(belongs, kind, false, true)
~~~

**范围**　两个失败例都在二项模型中，归属取相等，形式只让第二项通过。

### 3540

例证　[`intendedNeedNotBeActual`](../../PhilosophyLean/LanguageConstruction.lean#L9837)

一次体验可以意指一个形式合格但未标为现实的对象。

~~~text
∃(belongs : 𝟙 → 𝔹 → Prop) (realityLike, actual : ClassOf(𝔹)) . Intends(belongs, realityLike, ⋆, false) ∧ ¬actual(false)
~~~

**范围**　这里只把现实另作谓词。梦中树的经验判据要到 §§170–174 讨论。

### 3417

推论　[`unrealIntended`](../../PhilosophyLean/LanguageConstruction.lean#L1080)

若已意指的体验秩序没有纳入统一经验世界，则它在所用定义下属经验上非现实，且不属经验上现实。

~~~text
∀(E : 𝒰) (eligible, integrated : ClassOf(OrderOfExperience(E))) (e : E) (o : OrderOfExperience(E)) . Intends(eligible, e, o) ⟶ ¬integrated(o) ⟶ EmpiricalUnreal(eligible, integrated, o) ∧ ¬EmpiricalReal(eligible, integrated, o)
~~~

**范围**　意向关系已给出现实性可问这一条件。没有纳入是另外给的事实。

### 3419

概念与条件　[`membershipIsNotIdentity`](../../PhilosophyLean/LanguageConstruction.lean#L9844)

把对象简化成体验类，若体验 e 意指它，则这个类异于只含 e 的类，当且仅当它还有另一项。

~~~text
∀(E : 𝒰) (kind : ClassOf(ClassOf(E))) (o : ClassOf(E)) (e : E) . Intends(λ(x : E) (c : ClassOf(E)) . c(x), kind, e, o) ⟶ (o ≠ (λ(x : E) . x = e) ↔ (∃(x : E) . o(x) ∧ x ≠ e))
~~~

**范围**　从归属本身还得不出存在别的成员。比较时已把 e 提为单元类，并略去了秩序中的关系结构。

## 知觉世界的因果律与物理状态的变化率

[§165，第 228–230 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=120>)

> funktionale Abhängigkeit

§165 给知觉世界的因果律写出时间相邻的前后过程间的依赖，并保留没有其他因素干扰的条件。在定量的物理世界中，卡尔纳普所说的严格定律表述状态和状态量的时间微商之间的函数关系。

### 3420

推论　[`lawsCompose`](../../PhilosophyLean/LanguageConstruction.lean#L1089)

若每个相关的无干扰点对都使前点的 p 导向后点的 q，且 q 再导向 r，则每隔两步，起点的 p 导向终点的 r。

~~~text
∀(A : 𝒰) (adj : Rel(A)) (p, q, r : ClassOf(A)) . ProcessLaw(adj, p, q) ⟶ ProcessLaw(adj, q, r) ⟶ ProcessLaw(Via(adj, adj), p, r)
~~~

**范围**　adj 限于没有其他情况妨碍的配对。复合后的两端有共同中项，未必直接相邻。

### 3421

推论　[`causalIsFunctional`](../../PhilosophyLean/LanguageConstruction.lean#L9867)

若两条过程律各在先后相邻且没有其他情况妨碍的区域对上成立，则经由同一中间区域、两步各满足上述条件时，第一种赋质保证第三种赋质。

~~~text
∀(S : 𝒰) (earlier, adjacent, clearAB, clearBC : Rel(S)) (a, b, c : ClassOf(S)) . CausalLaw(earlier, adjacent, clearAB, a, b) ⟶ CausalLaw(earlier, adjacent, clearBC, b, c) ⟶ FunctionalLaw(λ(x, z : S) . ∃(y : S) . (earlier(x, y) ∧ adjacent(x, y) ∧ clearAB(x, y)) ∧ earlier(y, z) ∧ adjacent(y, z) ∧ clearBC(y, z), a, c)
~~~

**范围**　分别给出两步的无干扰条件。第 230 页把这一保留说成未确定的条件，公式也没有给出排查干扰的办法。两端无须直接相邻。

### 3422

推论　[`stateDeterminesRate`](../../PhilosophyLean/LanguageConstruction.lean#L9876)

若物理定律以物理状态的函数给出变化率，则两个时刻的状态相同时变化率也相同。

~~~text
∀(T, S, V : 𝒰) (state : T → S) (rate : T → V) (law : S → V) . (∀(t : T) . rate(t) = law(state(t))) ⟶ (∀(t, u : T) . state(t) = state(u) ⟶ rate(t) = rate(u))
~~~

**范围**　§165 在定量描述的物理世界中谈状态量的时间微商。此处把变化率和相应定律作为已知量，计算限于函数取值。

## 从他人身体的表现读出心理

[§§166–167，第 231–233 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=123>)

> Hirnspiegel

旁观者在脑镜中所见及耳中听到的报告都已是物理方面的记录。由身体表现归属他人心理时，两列记录之间又有一部分对应来自所用的归属办法。以下核对这种对应达到双向重现所需的条件。

### 3424

概念与条件　[`otherMindParallelByConstruction`](../../PhilosophyLean/LanguageConstruction.lean#L9916)

把每次身体记录经同一函数读成心理归属，两列双向重现，当且仅当该函数在出现过的身体记录上是单射。

~~~text
∀(E, B, P : 𝒰) (body : E → B) (report : B → P) . ParallelComponents(body, report ∘ body) ↔ (∀(x, y : recorded(body)) . report(val(x)) = report(val(y)) ⟶ x = y)
~~~

**范围**　由相同表现给相同归属只保证一个方向。逆向还要归属能区分不同记录。

### 3542

推论　[`ascriptionFromSign`](../../PhilosophyLean/LanguageConstruction.lean#L9926)

按固定的表达规则从身体表现归属心理过程，则同一身体表现重现时，依此规则所作的归属相同。

~~~text
∀(E, B, P : 𝒰) (body : E → B) (report : B → P) (i, j : E) . body(i) = body(j) ⟶ report(body(i)) = report(body(j))
~~~

**范围**　§167 说配合部分来自归属办法。这里正向使用归属规则，由归属相同推回身体表现相同还要用 3424 的条件。

## 想象旋律时在脑镜中观察

[§168，第 233–234 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=124>)

> sobald der eine oder der andere von ihnen auftritt

这一次在想象中反复听见旋律，同时在脑镜中观看自己的脑过程。若旋律同一阶段再现，镜中相应成分也再现，反过来也如此。下面每次体验从两列各取一个成分，以任两次的相同与否刻画重现。

### 3425

推论　[`melodyRecurrence`](../../PhilosophyLean/LanguageConstruction.lean#L9900)

若两列成分平行，固定一次观察，旋律同一阶段再现时相应脑过程也再现，脑过程再现时相应旋律阶段也再现。

~~~text
∀(E, A, B : 𝒰) (melody : E → A) (brain : E → B) . ParallelComponents(melody, brain) ⟶ (∀(i : E) . (∀(j : E) . melody(j) = melody(i) ⟶ brain(j) = brain(i)) ∧ (∀(j : E) . brain(j) = brain(i) ⟶ melody(j) = melody(i)))
~~~

**范围**　第 233–234 页将旋律的例子推广到一度共同出现的两列准成分。每次观察各取两列中的一项。

### 3541

概念与条件　[`parallelIsSymmetric`](../../PhilosophyLean/LanguageConstruction.lean#L9887)

两列按重现条件平行，当且仅当调换后也平行。

~~~text
∀(E, A, B : 𝒰) (left : E → A) (right : E → B) . ParallelComponents(left, right) ↔ ParallelComponents(right, left)
~~~

**范围**　每次比较都是双条件，故可交换两列。

### 3423

推论　[`parallelSeries`](../../PhilosophyLean/LanguageConstruction.lean#L1100)

若任两次的左值相同当且仅当右值相同，则以同一次出现配成的关系两个方向都单值。

~~~text
∀(A, B, E : 𝒰) (f : E → A) (g : E → B) . (∀(x, y : E) . f(x) = f(y) ↔ g(x) = g(y)) ⟶ SingleValued(Cooccurs(f, g)) ∧ SingleValued(Cooccurs(g, f))
~~~

**范围**　不要求未出现的成分也有配对。

### 3426

概念与条件　[`pairCriterion`](../../PhilosophyLean/LanguageConstruction.lean#L9892)

两列双向重现恰好等于同次配对关系正反都单值。

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ↔ SingleValued(Cooccurs(l, r)) ∧ SingleValued(Cooccurs(r, l))
~~~

**范围**　由单值回推时，用分别发生在两次体验中的对应项作证。

### 3427

概念与条件　[`pairedReadouts`](../../PhilosophyLean/LanguageConstruction.lean#L9907)

平行也等价于两列各自能在已出现的值上用函数准确读出另一列。

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ↔ (∃(f : recorded(l) → B) . ∀(e : E) . f(occurrence(l, e)) = r(e)) ∧ (∃(g : recorded(r) → A) . ∀(e : E) . g(occurrence(r, e)) = l(e))
~~~

**范围**　两函数只要求在记录内逐次合拍，定义域都限在各自的已见值。

### 3428

推论　[`componentClasses`](../../PhilosophyLean/LanguageConstruction.lean#L9931)

若两列成分相随重现，则固定一次体验后，其左列成分再现的全部场合同右列成分再现的全部场合构成同一个类。

~~~text
∀(E, A, B : 𝒰) (l : E → A) (r : E → B) . ParallelComponents(l, r) ⟶ (∀(i : E) . (λ(j : E) . l(j) = l(i)) = (λ(j : E) . r(j) = r(i)))
~~~

**范围**　§168 从旋律的例子说到两列准成分。相同的是再现场合构成的类，两列成分可各属不同的域。

## 马的形状和毛色

[§168，第 234 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=125>)

> gleichzeitig eine der Pferdefarben

书中把见到马形时总有某种马色相伴也列入平行的例子。「某种马色」留下了分类的宽度。模型考察怎样合并颜色名称才能使这种配合满足先前的双向条件。

### 3429

概念与条件　[`regrouping`](../../PhilosophyLean/LanguageConstruction.lean#L9977)

固定形状分类，能把已见的色调重新分组以同形状双向重现，当且仅当每一精确色调重新出现时形状分类不变。

~~~text
∀(E, F, C : 𝒰) (shape : E → F) (colour : E → C) . (∃(label : recorded(colour) → F) . ParallelComponents(shape, λ(i : E) . label(occurrence(colour, i)))) ↔ (∀(i, j : E) . colour(i) = colour(j) ⟶ shape(i) = shape(j))
~~~

**范围**　充分性可直接拿形状作色调的新标记，因而没有独立给出自然的颜色分类。

### 3430

例证　[`horseColours`](../../PhilosophyLean/LanguageConstruction.lean#L10006)

骝马和灰马同属马形，逐项区别三次所见时不平行。可把两马的色调合称一类，若另一种形状也恰是那种灰，单靠合并色名又办不到。

~~~text
(∀(i : Sighting) . horseShape(i) = true ⟶ i = bayHorse ∨ i = greyHorse) ∧ ¬ParallelComponents(horseShape, id) ∧ (∃(regroup : recorded(id) → 𝔹) . ParallelComponents(horseShape, λ(i : Sighting) . regroup(occurrence(id, i)))) ∧ ¬(∃(regroup : recorded(sharedShade) → 𝔹) . ParallelComponents(horseShape, λ(i : Sighting) . regroup(occurrence(sharedShade, i))))
~~~

**范围**　第一次试验让三次所见各有独立色码，第二次让后两次共用一个色码。

### 3431

概念与条件　[`parallelUnderCoding`](../../PhilosophyLean/LanguageConstruction.lean#L10025)

已有双向平行时，只把一列重编码，仍然平行当且仅当编码在该列实际值上单射。

~~~text
∀(E, A, B, C : 𝒰) (l : E → A) (r : E → B) (code : B → C) . ParallelComponents(l, r) ⟶ (ParallelComponents(l, code ∘ r) ↔ (∀(x, y : recorded(r)) . code(val(x)) = code(val(y)) ⟶ x = y))
~~~

**范围**　3429 从尚未平行的情形找合适分组。本条所保护的是已有的重现范围。

## 成分系列的平行与脑镜的传递时差

[§§168–169，第 233–236 页，末段论丁勒](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=127>)

> Zeitverlust bei der Apparatübermittlung

§169 把身心两列的平行同其他成分列的平行一起考察，说明从构造角度能描述到哪一步。末段回应丁勒关于脑镜传递有时差的意见，提到稳定和周期性过程。以下按离散时刻核对延迟后的读数和相位。

### 3543

推论　[`stationaryDelay`](../../PhilosophyLean/LanguageConstruction.lean#L9937)

若每一时刻的下一次读数都与本次相同，则经过任意有限延迟，读数仍与起初相同。

~~~text
∀(A : 𝒰) (s : ℕ → A) . (∀(t : ℕ) . s(t + 1) = s(t)) ⟶ (∀(d, t : ℕ) . s(t + d) = s(t))
~~~

**范围**　§169 末谈丁勒以脑镜传递有时差为理由的论证。这里把稳定过程写成逐拍不变，所能确认的是读数一致。

### 3432

推论　[`delayAndRecurrence`](../../PhilosophyLean/LanguageConstruction.lean#L9944)

若两列成分彼此相随重现，且第二列经过给定时差后在每个时刻都重取原值，则平移后的第二列仍与第一列相随重现。

~~~text
∀(A, B : 𝒰) (s : ℕ → A) (r : ℕ → B) (d : ℕ) . ParallelComponents(s, r) ⟶ (∀(t : ℕ) . r(t + d) = r(t)) ⟶ ParallelComponents(s, λ(t : ℕ) . r(t + d))
~~~

**范围**　沿用 §168 的重现条件。这里所需的读数不变，可由过程稳定或时差恰为周期的整数倍得到。

### 3433

推论　[`periodDelay`](../../PhilosophyLean/LanguageConstruction.lean#L9955)

若序列每过 p 拍重现原值，那么延后任意自然数倍的 p 拍仍逐项不变。

~~~text
∀(A : 𝒰) (s : ℕ → A) (p : ℕ) . (∀(t : ℕ) . s(t + p) = s(t)) ⟶ (∀(k, t : ℕ) . s(t + k · p) = s(t))
~~~

**范围**　只对整周期的倍数作保证。稳定的常值序列则每拍都可。

### 3434

例证　[`phaseShift`](../../PhilosophyLean/LanguageConstruction.lean#L9964)

奇偶交替的序列周期为二。平移一拍仍与原列双向重现，却在每一时刻都不同值。

~~~text
[s : ℕ → ℕ ≔ λ(t : ℕ) . t mod 2] (∀(t : ℕ) . s(t + 2) = s(t)) ∧ ParallelComponents(s, λ(t : ℕ) . s(t + 1)) ∧ (∀(t : ℕ) . s(t + 1) ≠ s(t))
~~~

**范围**　若检验的是平行，错相未必有碍。若还要求逐时相等，仅知周期不足。

## 梦中事物与经验系统的联系

[§170，第 237–238 页，对照 §136](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=129>)

> Einordnung in das Gesamtsystem

梦中的事物也可以按物的形式排列。区分现实与非现实时，卡尔纳普另查能否把它们纳入整个体系。以下用有缺项的赋值表检验局部不冲突和能够共同遵守规律两步。

### 3436

概念与条件　[`commonExtension`](../../PhilosophyLean/LanguageConstruction.lean#L10286)

若有可作默认值的一项，两张部分记录能同时延拓到同一张全表，当且仅当它们在共同有记录的点取值一致。

~~~text
∀(P, Q : 𝒰) (old, part : P → Option(Q)) (defaultValue : Q) . (∃(f : P → Q) . extendsData(old, f) ∧ extendsData(part, f)) ↔ (∀(p : P) (a, b : Q) . old(p) = some(a) ⟶ part(p) = some(b) ⟶ a = b)
~~~

**范围**　用默认值填两边都空的点即可。尚未给可接受的全表规定演化规律。

### 3437

反例　[`twoInstants`](../../PhilosophyLean/LanguageConstruction.lean#L10307)

要求同一位置两时刻数值相同，且第一时刻决定全过程。两表各填一个时刻而值相反，各可单独合法延拓，也能合为一张全表，却无守律的共同延拓。

~~~text
[law : (𝔹 × 𝟙 → 𝔹) → Prop ≔ λ(f : 𝔹 × 𝟙 → 𝔹) . f(⟨false, ⋆⟩) = f(⟨true, ⋆⟩)] [atTime : 𝔹 → 𝔹 × 𝟙 → Option(𝔹) ≔ λ(t : 𝔹) (p : 𝔹 × 𝟙) . if π₁(p) = t then some(t) else none] determined(law, false) ∧ (∀(t : 𝔹) . ∃(f : 𝔹 × 𝟙 → 𝔹) . law(f) ∧ extendsData(atTime(t), f)) ∧ (∃(f : 𝔹 × 𝟙 → 𝔹) . extendsData(atTime(false), f) ∧ extendsData(atTime(true), f)) ∧ ¬(∃(f : 𝔹 × 𝟙 → 𝔹) . law(f) ∧ extendsData(atTime(false), f) ∧ extendsData(atTime(true), f))
~~~

**范围**　重叠处没有冲突是因为两张表恰好错开时间，规律仍跨时限制它们。

## 心理及文化对象的现实判据

[§171，第 238–239 页，对读提要第 272 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=130>)

> Stellung in der Zeitordnung

心理对象能纳入有时序的自身心理系统，或归于一个现实的他人。初级文化对象要看它的心理显现。正文最后列出纳入有规律的系统、已是主体间对象或直接可与别的系统对应、有时间位置三点，提要只列首尾两点。

### 3438

推论　[`otherRoute`](../../PhilosophyLean/LanguageConstruction.lean#L10338)

若某心理项不属自身，候选身体至多一个，动作和解读各自单值，且已有一个身体归到了 n，则该项满足这里的现实心理判据当且仅当它等于 n。

~~~text
∀(A, M, B : 𝒰) (own : M → Prop) (body : B → Prop) (gesture : B → A → Prop) (expression : A → M → Prop) . SingleValued(gesture) ⟶ SingleValued(expression) ⟶ (∀(m, n : M) . ¬own(m) ⟶ (∀(b, c : B) . body(b) ⟶ body(c) ⟶ b = c) ⟶ (∃(c : B) . body(c) ∧ Attributed(gesture, expression, c, n)) ⟶ (psychic(own, body, gesture, expression, m) ↔ m = n))
~~~

**范围**　缩到一个截面并只循动作解读。§140 的其他陈述和进一步补全没有纳入。

### 3439

概念与条件　[`actualManifestations`](../../PhilosophyLean/LanguageConstruction.lean#L10358)

给定至少一次显现，按全部显现均属于现实的心理对象来判定初级文化对象的现实性，等价于没有一次显现不属于现实的心理对象。

~~~text
∀(M, G : 𝒰) (r : G → M → Prop) (actual : M → Prop) (g : G) . (∃(m : M) . r(g, m)) ⟶ (primary(r, actual, g) ↔ ¬(∃(m : M) . r(g, m) ∧ ¬actual(m)))
~~~

**范围**　§171 的复数在此作全称读法。显现存在单列为前提，逆向使用经典逻辑。更高层对象还须考虑作为基础的初级对象。

### 3460

推论　[`traitsOfReality`](../../PhilosophyLean/LanguageConstruction.lean#L9559)

若每一现实对象都属于有规律的总体系统，本身是主体间对象或直接处于主体间配属的适用域，且在时间中有位置，则它满足提要列出的两项条件。其中自身尚非主体间对象的，都处于这种配属的适用域。

~~~text
∀(A : 𝒰) (real, lawful, timed, shared, mapped : A → Prop) . (∀(x : A) . real(x) ⟶ lawful(x) ∧ (shared(x) ∨ mapped(x)) ∧ timed(x)) ⟶ (∀(x : A) . real(x) ⟶ lawful(x) ∧ timed(x) ∧ (¬shared(x) ⟶ mapped(x)))
~~~

**范围**　第 239 页中项写成析取。第 272 页提要只列系统归属与时间位置。结论最后一句用到正文的中项。

## 现实性判别适用的范围

[§172，第 240–241 页，参看 §164](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=131>)

> wirklichkeitsartigen Gegenstände

在作出现实或非现实的判定之前，先要看这项区分适用于哪些对象。把能受这一区分叫作具有现实类的形式。实际纳入哪一个经验系统是此外的一个条件。

### 3435

概念与条件　[`eligibility`](../../PhilosophyLean/LanguageConstruction.lean#L1111)

给定可判定的系统归属，一项具有适用的形式，等价于它是经验上现实的或经验上非现实的。

~~~text
∀(A : 𝒰) (kind, world : ClassOf(A)) (o : A) (test : Decidable(world(o))) . kind(o) ↔ EmpiricalReal(kind, world, o) ∨ EmpiricalUnreal(kind, world, o)
~~~

**范围**　两类都要求先有那种形式。可判定条件用于把合格项分入两类。

### 3459

推论　[`outside`](../../PhilosophyLean/LanguageConstruction.lean#L9543)

若形式不合格，则既不属现实也不属非现实。

~~~text
∀(A : 𝒰) (k, w : A → Prop) (x : A) . ¬k(x) ⟶ ¬EmpiricalReal(k, w, x) ∧ ¬EmpiricalUnreal(k, w, x)
~~~

**范围**　非现实也保留形式要求，不能只取现实的逻辑否定。

### 3458

推论　[`appearance`](../../PhilosophyLean/LanguageConstruction.lean#L9547)

若两个形式合格者一项进了系统另一项没有，便一项现实而另一项非现实，且没有只读形式是否合格就能判定现实性的函数。

~~~text
∀(A : 𝒰) (k, w : A → Prop) (x, y : A) . k(x) ⟶ k(y) ⟶ w(x) ⟶ ¬w(y) ⟶ EmpiricalReal(k, w, x) ∧ EmpiricalUnreal(k, w, y) ∧ ¬(∃(decideByKind : Prop → Prop) . ∀(z : A) . EmpiricalReal(k, w, z) ↔ decideByKind(k(z)))
~~~

**范围**　两者可以有不同的具体形式。此处遮去的是除一个资格真值以外的全部信息。

### 3440

推论　[`realityDomain`](../../PhilosophyLean/LanguageConstruction.lean#L10366)

对象已属于现实性可判别的种类，并且已纳入给定的经验系统，就不能在同一系统中还被判作非现实。

~~~text
∀(A : 𝒰) (kind, world : ClassOf(A)) (x : A) . EmpiricalReal(kind, world, x) ⟶ ¬EmpiricalUnreal(kind, world, x)
~~~

**范围**　§172 把这个区分用于具有现实类形式的对象。在可判定纳入关系时，3435 给出覆盖该域的两类，这里说明两类互不相交。

## 从现实对象的用法推及同形的候选者

[§§172–174，第 241–244 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=132>)

> Grenze des Wirklichkeitsartigen

卡尔纳普先限制在实际世界内看通常用语把界限画在哪里，再把它类推到外部。家具、煤藏等集合性的整体以及心理、文化领域的例子显示通常用法并不整齐。类推还要有可据的实项。

### 3441

推论　[`transferBoundary`](../../PhilosophyLean/LanguageConstruction.lean#L10372)

若每个对象都能找到一个在系统内的同形者，那么只依形式划界的两种方案只要给出相同的现实对象，就在所有已出现的形式上同答。

~~~text
∀(A, B : 𝒰) (inside : A → Prop) (form : A → B) . (∀(x : A) . ∃(y : A) . inside(y) ∧ form(y) = form(x)) ⟶ (∀(u, v : B → Prop) . (∀(x : A) . EmpiricalReal(u ∘ form, inside, x) ↔ EmpiricalReal(v ∘ form, inside, x)) ⟶ (∀(x : A) . u(form(x)) ↔ v(form(x))))
~~~

**范围**　同形者提供检验该形式是否合格的系统内见证。结论不及从未出现的形式。

### 3442

反例　[`boundaryNotForced`](../../PhilosophyLean/LanguageConstruction.lean#L10382)

让两项中仅一项在系统内。两种划法都认它为现实，另一项却可在宽读下为非现实，在窄读下连这一区分也不适用。

~~~text
[inside : 𝔹 → Prop ≔ λ(x : 𝔹) . x = true] [broad : 𝔹 → Prop ≔ λ(x : 𝔹) . ⊤] (∀(x : 𝔹) . EmpiricalReal(broad, inside, x) ↔ EmpiricalReal(inside, inside, x)) ∧ EmpiricalUnreal(broad, inside, false) ∧ ¬EmpiricalUnreal(inside, inside, false)
~~~

**范围**　单看已经判为现实的那一项不足以确定整个适用域。

## 以意愿造成的变化检验意识独立性

[§§175–176，第 245–248 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=137>)

> etwa ein Mondkrater

§176 试用意愿未能造成相应的变化来说明独立于认识的意识。手中之物会按意愿改变，月球环形山则在技术所及之外。卡尔纳普将试拟的规定分别同实在论和唯心论在物理对象上的判断核对。

### 3444

推论　[`willAndReach`](../../PhilosophyLean/LanguageConstruction.lean#L10392)

依这项规定，若实在论承认手中物的独立性，唯心论否认月坑的独立性，则各有一处判断与规定的结果不合。

~~~text
∀(A : 𝒰) (changes, independent, realist, idealist : A → Prop) (held, crater : A) . changes(held) ⟶ ¬changes(crater) ⟶ (∀(x : A) . independent(x) ↔ ¬changes(x)) ⟶ realist(held) ⟶ ¬idealist(crater) ⟶ ¬(∀(x : A) . independent(x) ↔ realist(x)) ∧ ¬(∀(x : A) . independent(x) ↔ idealist(x))
~~~

**范围**　§176 按两说各自对物理对象的判断逐项检验。从这里推广到一切可能的构造规定，是原书进一步的主张。

### 3443

推论　[`proposedIndependence`](../../PhilosophyLean/LanguageConstruction.lean#L1121)

设手中之物起了意欲造成的变化，技术所不及的月坑未起相应变化。若把独立性定义为意欲的改变没有发生，手中物便不独立，月坑则独立。

~~~text
∀(A : 𝒰) (changes, independent : A → Prop) (held, crater : A) . changes(held) ⟶ ¬changes(crater) ⟶ (∀(x : A) . independent(x) ↔ ¬changes(x)) ⟶ ¬independent(held) ∧ independent(crater)
~~~

**范围**　§176 试用这一规定说明独立于认识的意识。两个物理对象和意愿的作用范围都出自原例。

### 3445

推论　[`enrichBasis`](../../PhilosophyLean/LanguageConstruction.lean#L10421)

若两情形的每项基础资料都相同，一项待验观察却不同，那么即使增加整套可由基础构造的语汇，待验观察也不能回译到它。

~~~text
∀(A, Q, W, B : 𝒰) (base : Vocabulary(W, A)) (richer : Vocabulary(W, B)) (test : Vocabulary(W, Q)) (d : Constitution(richer, base)) (u, v : W) . (∀(a : A) . base(u, a) = base(v, a)) ⟶ (∀(q : Q) . test(u, q) ≠ test(v, q) ⟶ ¬ReducibleTo(test, richer))
~~~

**范围**　所加语汇有保真构造规则。加入独立的经验资料会改变前提。

## 各说相合的陈述范围

[§§177–178，第 248–251 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=140>)

> Realismus, des Idealismus

卡尔纳普分别指出实在论、唯心论与现象论和构造论在什么说法上相合，并把相互冲突的成分归到另一种现实性概念上。下面用留空的判断位置说明相容关系。

### 3461

例证　[`common_part`](../../PhilosophyLean/LanguageConstruction.lean#L9573)

一项已给出肯定判断，另一项留空。把后一项分别补成肯定或否定都与原表相容，两张补表彼此却冲突。

~~~text
Compatible(position(none), position(some(true))) ∧ Compatible(position(none), position(some(false))) ∧ ¬Compatible(position(some(true)), position(some(false)))
~~~

**范围**　相容只比较共同有值的位置。此处用两个位置把关系单独列出。

### 3446

推论　[`neutralAndDisagreement`](../../PhilosophyLean/LanguageConstruction.lean#L10409)

任给共同的事实赋值，若两份附加判断在某处给出相反答案，它们各与附加部分全空的立场相容，彼此不相容。

~~~text
∀(A, B : 𝒰) (facts : A → 𝔹) (u, v : B → Option(𝔹)) (b : B) . u(b) = some(true) ⟶ v(b) = some(false) ⟶ compatible(stance(facts, λ(x : B) . none), stance(facts, u)) ∧ compatible(stance(facts, λ(x : B) . none), stance(facts, v)) ∧ ¬compatible(stance(facts, u), stance(facts, v))
~~~

**范围**　事实部分相同是前提。具体学说在哪些经验判断上相合要按 §§177–178 的列举核对。

## 从构造式回到可查的基本关系

[§§179–180，第 252–256 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=146>)

> EinzelRelationsaussagen

坐标标出一个地点，气候和土壤仍须另查。§180 讨论原则上的可答性，把合式的陈述逐步代回基本关系，再假定每个基本配对原则上可查，所涉的基本体验有限。以下把这些条件落实为有全域清单和布尔表的语句片段。

### 3486

推论　[`finiteAnswer`](../../PhilosophyLean/LanguageConstruction.lean#L1151)

对完整无重的有限域清单和给定布尔赋值，程序答真当且仅当语句满足其语义条件。

~~~text
∀(A, E : 𝒰) (cs : Census(E)) (v : A → 𝔹) (q : Query(A, E)) . answers(rows(cs), v, q) = true ↔ holds(v, q)
~~~

**范围**　语句从命题式出发，可再取否定、合取和对表中域的全称量化。

### 3487

推论　[`queryPreserved`](../../PhilosophyLean/LanguageConstruction.lean#L1169)

每个上层原子都有保真译式时，语句按这些规则译到底层，在各情形中恰与上层原句同真。

~~~text
∀(W, A, B, E : 𝒰) (high : Vocabulary(W, A)) (base : Vocabulary(W, B)) (d : Constitution(high, base)) (w : W) (q : Query(A, E)) . holds(base(w), lowerQuery(rule(d), q)) ↔ holds(high(w), q)
~~~

**范围**　这里逐层核查满足关系，无须先假定量化域有限。

### 3447

推论　[`decideAfterReduction`](../../PhilosophyLean/LanguageConstruction.lean#L1179)

两层构造规则相接后，把上层语句译到底层，再沿全域清单计算。得到真的答复当且仅当原句成立。

~~~text
∀(W, A, B, C, E : 𝒰) (high : Vocabulary(W, A)) (mid : Vocabulary(W, B)) (base : Vocabulary(W, C)) (a : Constitution(high, mid)) (b : Constitution(mid, base)) (cs : Census(E)) (w : W) (q : Query(A, E)) . answers(rows(cs), base(w), lowerQuery(rule(composeRules(a, b)), q)) = true ↔ holds(high(w), q)
~~~

**范围**　上一步保证翻译保真，3486 保证有限求值符合语义。

### 3455

例证　[`universalNeighbourCheck`](../../PhilosophyLean/LanguageConstruction.lean#L1223)

在可判相等的有限体验域中，程序只查 Er 表就能精确回答是否有一次体验同每次体验都局部相似。

~~~text
∀(E : 𝒰) (inst : DecidableEq(E)) (cs : Census(E)) (w : edgeTable(E)) . answers(rows(cs), w, lowerQuery(rule(simRule), universalNeighbourQuery(E))) = true ↔ (∃(x : E) . ∀(y : E) . Ae(λ(a, b : E) . w(⟨a, b⟩) = true, x, y))
~~~

**范围**　存在量词在外，同一次体验要对所有其他项以及自身作证。补同一的论域沿用 3303。

### 3456

推论　[`sameAnswers`](../../PhilosophyLean/LanguageConstruction.lean#L1187)

两个情形若原子赋值逐项相同，那么对同一有限域清单中的任意这类语句，程序给相同答复。

~~~text
∀(W, A, E : 𝒰) (data : Vocabulary(W, A)) (u, v : W) . (∀(a : A) . data(u, a) = data(v, a)) ⟶ (∀(cs : Census(E)) (q : Query(A, E)) . answers(rows(cs), data(u), q) = answers(rows(cs), data(v), q))
~~~

**范围**　固定的是整个赋值，下一步再找每句各自所需的有限部分。

## 有限量化域上的逐句判定

[§180，第 255–256 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=146>)

> endlich vielen Schritten

在有限量化域中，可以把一次答复可能用到的原子记录预先收在一张表里。§180 提到原则上可知的基本关系和有限的体验数目。3450 另以无限下标考察预列有限清单的条件。

### 3448

推论　[`collect`](../../PhilosophyLean/LanguageConstruction.lean#L10433)

给定一列量化项和一条语句，有一张有限原子清单使得赋值只要在清单内相同，程序答复就相同。

~~~text
∀(A, E : 𝒰) (rows : List(E)) (q : Query(A, E)) . ∃(s : List(A)) . supports(rows, q, s)
~~~

**范围**　原子可重复，未取最短清单。量化项若未列全，此处只保证程序输出。

### 3449

推论　[`finiteEvidence`](../../PhilosophyLean/LanguageConstruction.lean#L10474)

对有保真回译的每条上层语句和有限全域清单，有一张底层资料表，任意两情形只要在表内相合，上层句就同真同假。

~~~text
∀(A, W, E, B : 𝒰) (high : Vocabulary(W, B)) (base : Vocabulary(W, A)) (d : Constitution(high, base)) (c : Census(E)) (q : Query(B, E)) . ∃(s : List(A)) . ∀(u, v : W) . (∀(i : A) . i ∈ s ⟶ base(u, i) = base(v, i)) ⟶ (holds(high(u), q) ↔ holds(high(v), q))
~~~

**范围**　清单随语句而定，先于比较哪两个情形选好。

### 3450

反例　[`infiniteEvidence`](../../PhilosophyLean/LanguageConstruction.lean#L10482)

在任意自然数布尔序列中判断是否至少一项为真，没有一张预先固定的有限下标表总够用。

~~~text
¬(∃(s : List(ℕ)) . ∀(u, v : ℕ → 𝔹) . (∀(i : ℕ) . i ∈ s ⟶ u(i) = v(i)) ⟶ ((∃(i : ℕ) . u(i) = true) ↔ (∃(i : ℕ) . v(i) = true)))
~~~

**范围**　全假序列可以只改表外一处。这里排除统一的有限取样表，尚未讨论依先前答复改变取样位置的算法。

## 从双方承认的范围逐步扩展

[§181，第 256–258 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=148>)

> Bestätigung oder Widerspruch

卡尔纳普试从双方都承认属于知识领域的内容出发，将能同它们发生证实或抵触关系的内容纳入，再照此继续。可以由一项引到下一项，也可以让几项报告合在一起才发生抵触。

### 3451

概念与条件　[`leastDomain`](../../PhilosophyLean/LanguageConstruction.lean#L10507)

从起始项本身及其后沿关系链可达的各项得到的范围，恰是每个包含起点并对这一步关系封闭的类都收进的那些项。

~~~text
∀(A : 𝒰) (start : A → Prop) (rel : Rel(A)) (a : A) . fieldOf(start, rel, a) ↔ (∀(k : A → Prop) . Included(start, k) ⟶ (∀(x, y : A) . k(x) ⟶ rel(x, y) ⟶ k(y)) ⟶ k(a))
~~~

**范围**　这里只按单项到单项扩展，关系本身可表示证实也可表示抵触。

### 3462

推论　[`minimal`](../../PhilosophyLean/LanguageConstruction.lean#L9590) · [C42](../../READINGS.md#c42)

若一个类收进全部起点，且每次一组根据已全在其中就也收进该组所关联的内容，则它包含规则所生成的整个范围。

~~~text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (C : A → Prop) . (∀(p : A) . seed(p) ⟶ C(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ (∀(q : A) . P(q) ⟶ C(q)) ⟶ C(p)) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ C(p))
~~~

**范围**　允许多项共同作根据。推导依各步已进入的内容归纳，没有要求根据集为单元类。

### 3465

推论　[`contact`](../../PhilosophyLean/LanguageConstruction.lean#L9608) · [C43](../../READINGS.md#c43)

只要某内容已与整个初始范围有规定的关联，它就属于可扩展得到的范围。

~~~text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (p : A) . R(seed, p) ⟶ InField(seed, R, p)
~~~

**范围**　应用到启示时须实际找出相互证实或抵触的内容。仅说明判断得自启示没有给出这种关联。

### 3453

例证　[`noDirectLink`](../../PhilosophyLean/LanguageConstruction.lean#L10525)

以 0 开始，每次取后继，0 与 2 没有一步联系，2 仍会进入。

~~~text
[seed : ℕ → Prop ≔ λ(n : ℕ) . n = 0] [link : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . x + 1 = y] ¬link(0, 2) ∧ fieldOf(seed, link, 2)
~~~

**范围**　还须检查间接联系，才能判定某项与知识范围隔绝。

### 3457

推论　[`island`](../../PhilosophyLean/LanguageConstruction.lean#L9599) · [C44](../../READINGS.md#c44)

若一组内容没有一项在起点中，而且每次要纳入组内一项都得先用组内某项，那么整个生成范围都到不了这一组。

~~~text
∀(A : 𝒰) (seed : A → Prop) (R : (A → Prop) → A → Prop) (I : A → Prop) . (∀(p : A) . seed(p) ⟶ ¬I(p)) ⟶ (∀(P : A → Prop) (p : A) . R(P, p) ⟶ I(p) ⟶ (∃(q : A) . P(q) ∧ I(q))) ⟶ (∀(p : A) . InField(seed, R, p) ⟶ ¬I(p))
~~~

**范围**　这两个前提合起来才排除所有路径。§182 讨论直观经验时，要分清体验状态的可描述性与所称不可言说的内容。

### 3466

推论　[`fieldByEitherLink`](../../PhilosophyLean/LanguageConstruction.lean#L9624)

若一组内容已逐项进入知识范围，又有一项与这组内容有证实或抵触的联系，则这项也可进入。

~~~text
∀(A : 𝒰) (s : A → Prop) (confirms, conflicts : (A → Prop) → A → Prop) (P : A → Prop) (p : A) . (∀(q : A) . P(q) ⟶ InField(s, λ(S : A → Prop) (x : A) . confirms(S, x) ∨ conflicts(S, x), q)) ⟶ confirms(P, p) ∨ conflicts(P, p) ⟶ InField(s, λ(S : A → Prop) (x : A) . confirms(S, x) ∨ conflicts(S, x), p)
~~~

**范围**　§181 同时承认证实和抵触的作用。三项苹果报告合在一起就能把与之抵触的算术判断引入知识范围。应肯定还是否定其中某项，仍须另判。

## 三只、两只与合计四只苹果

[§181，第 257 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=148>)

> wir haben zusammen 4 Äpfel

卡尔纳普把「我有三只」「你有两只」「合起来四只」同算术句三加二等于五联系起来，用抵触说明算术判断能与经验报告发生关系。检验抵触时要明确合计怎样数。下列共同占有是为检查算法加入的变例。

### 3463

概念与条件　[`apple_rule`](../../PhilosophyLean/LanguageConstruction.lean#L9615) · [C40](../../READINGS.md#c40)

三项分别取 3、2、4 可以同时记录。若另要求第三数等于前两数相加，就没有满足整组条件的三个数。

~~~text
Reports(3, 2, 4) ∧ ¬(∃(x, y, z : ℕ) . Reports(x, y, z) ∧ z = x + y)
~~~

**范围**　由分别计数到直接相加需要计数约定。

### 3464

例证　[`shared_apple`](../../PhilosophyLean/LanguageConstruction.lean#L9620)

原来三项记录仍取 3、2、4，而 4 加 1 恰好等于 3 加 2。

~~~text
Reports(3, 2, 4) ∧ 4 + 1 = 3 + 2
~~~

**范围**　数字 1 可以表示重计的一只。等式本身没有构造苹果的归属集合。

### 3452

概念与条件　[`apples`](../../PhilosophyLean/LanguageConstruction.lean#L10532) · [C41](../../READINGS.md#c41)

两份清单分别记三只和两只，每份内部无重复。两份共有的只数至多为二时，合计四只当且仅当重复一只，合计五只当且仅当没有重复。

~~~text
∀(shared : ℕ) . shared ≤ 2 ⟶ (3 + 2 = 4 + shared ↔ shared = 1) ∧ ((3 + 2) ∸ shared = 5 ↔ shared = 0)
~~~

**范围**　合计在式中定义为三加二再减重复数。这里只算数值，清单并集的计数公式另需证明。第 257 页按通常加法合计。这里把重复计数作为核对合计办法的附加条件，同论文第 41 条。

## 死亡的生物学问题与丧失带来的震动

[§183，第 259–261 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=151>)

> „Rätsel des Todes“ besteht in der Erschütterung

他人死亡带来的震动、对自己死亡的恐惧，都可能在关于死亡的生物学问题得到答复后依旧存在。§183 说克服震动、甚至使它对日后生活有所助益，是一项生活中的任务。科学问题原则上可答一说，对这种任务是否总能完成没有作出断定。

### 3454

推论　[`biologicalAnswers`](../../PhilosophyLean/LanguageConstruction.lean#L10538)

在有完整有限清单和基本判断读数的片段中，对每项写得出的生物学问题，程序或答真而命题成立，或答假而命题不成立。

~~~text
∀(A, E : 𝒰) (c : Census(E)) (v : A → 𝔹) (biological : Query(A, E) → Prop) (q : Query(A, E)) . biological(q) ⟶ (answers(rows(c), v, q) = true ∧ holds(v, q) ∨ answers(rows(c), v, q) = false ∧ ¬holds(v, q))
~~~

**范围**　§183 说当时只答出了关于死亡的生物学问题中的一小部分。这里沿用 §180 的有限判定条件。克服恐惧和承受丧失属于书中另说的生活任务。
