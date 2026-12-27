# 韦瑟森　逐项对读与反例

[回到本章](../Weatherson.md) · [总目](../README.md) · [定义与证明](../arguments/Weatherson.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 同一份概率估计对整批选择的支持

### caprice

[《用不精确概率作决定》§5，Caprice 条款](<https://brian.weatherson.org/quarto/posts/vdt/vdt.html>) · [正文第 15 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L15) · [Lean 第 9 行](../arguments/Weatherson.lean#L9)

> some non-empty subset G of P

P 的某个非空子集 G

Caprice 把一批实际选择合在一起评价。A 表示估计属于原来的概率集合，R 表示按这项估计，所选行动的期望效用不低于相应的备选。

~~~lean
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∃ p, A p ∧ ∀ j, R j p
~~~

**回译**　在允许取单点集的读法下，一批选择有共同的非空支持子集，等价于有一种许可的概率评价同时支持每一项。

**范围**　原条款只要求子集非空，所以单个成员就能作证。证明从每项期望效用的比较开始。

**编者另设的条件检验**　把同一种概率评价支持全部选择，改成各次都可另找一种评价。

~~~lean
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∀ j, ∃ p, A p ∧ R j p
~~~

[反例与反证](../arguments/Weatherson.lean#L832)　期望差为六时可支持补五元换入，为负一时可支持换回。要用同一评价，两笔交易会同时要求该差至少为五且至多为零。

### exchangeLoss

[《用不精确概率作决定》§5 前段，换回原赌注](<https://brian.weatherson.org/quarto/posts/vdt/vdt.html>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L17) · [Lean 第 20 行](../arguments/Weatherson.lean#L20)

> an irrational combination

合起来失当的一组选择

交易者先拿 ψ 加五元换 φ，再把 φ 换回 ψ。两笔各有可取的估计，合在一起却净失五元。

~~~lean
let p : Int → Prop := fun v => -1 ≤ v ∧ v ≤ 6; (∀ i, ∃ v, p v ∧ trade i v) ∧ ¬ Permits p trade
~~~

**回译**　若差值可在负一到六之间取整数，两笔各能找到许可值，合在一起却没有共同的支持集。

**范围**　检验采用整数期望差，假定交易之间没有新证据，货币的边际效用固定。

## 背景逻辑与概率公理

### valuation

[《从经典概率到直觉主义概率》§1，P0–P3](<https://brian.weatherson.org/quarto/posts/conprob/from-classical-to-intuitionistic-probability.html>) · [正文第 37 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L37) · [Lean 第 41 行](../arguments/Weatherson.lean#L41)

> consequence relation

后承关系

原文 P0–P3 的零、一与保序都相对于背景逻辑来定。这里用各句的成立域及其包含关系解释句子和后承。

~~~lean
∀ {W : Type} (w : W) (A B : W → Prop) [Decidable (A w)] [Decidable (B w)], ((∀ v, ¬ A v) → mass w A = 0) ∧ ((∀ v, A v) → mass w A = 1) ∧ ((∀ v, A v → B v) → mass w A ≤ mass w B) ∧ mass w A + mass w B = mass w (fun i => A i ∨ B i) + mass w (fun i => A i ∧ B i)
~~~

**回译**　在一点读真假得到零一质量。处处不成立者取零，处处成立者取一，蕴涵保序，两项之和等于析取与合取之和。

**范围**　在指定点能判定是否成立，就可以这样构造零一取值。所得是一类实例。

### fork

[《从经典概率到直觉主义概率》导入问题与 §1](<https://brian.weatherson.org/quarto/posts/conprob/from-classical-to-intuitionistic-probability.html>) · [正文第 37 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L37) · [Lean 第 64 行](../arguments/Weatherson.lean#L64)

> a proposition and its negation

一命题及其否定

有些句子眼下还没有确立，以后却能得到确立。在直觉主义解释下，否定要求所有可达点都不能确立原句。

~~~lean
∀ {W : Type} (R : W → W → Prop) (A : W → Prop) (w v : W) [Decidable (A w)] [Decidable (FutureNot R A w)], ¬ A w → R w v → A v → mass w A = 0 ∧ mass w (FutureNot R A) = 0 ∧ mass w (fun t => A t ∨ FutureNot R A t) = 0
~~~

**回译**　设原句在此点未成立，在某个可达的点却成立，且当下可判定原句和所译否定。则原句、要求一切可达点均无此事的否定、这两句的析取，在此点的质量都为零。

**范围**　当前没有确立和确立其否定有不同的成立条件。此例只需局部的可达关系。

## 内在性质、组合和阻挡

### mixedWorld

[《内在性质与组合原则》§3，条款 T](<https://brian.weatherson.org/quarto/posts/ipacp/intrinsic-properties-and-combinatorial-principles.html>) · [正文第 47 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L47) · [Lean 第 115 行](../arguments/Weatherson.lean#L115)

> pairwise distinct things

两两无共同部分的东西

§1 已说明，distinct 的意义强于不相同。§3 允许构成世界的各件东西还有自己的真部分。此处取 n＝1，两种布尔值分别记两类性质。

~~~lean
(∀ a : Bool, (∃ x, x = a) ∧ ∃ y, AllowedPair a y) ∧ (∃ x y, AllowedPair x y) ∧ ¬ AllowedPair true false
~~~

**回译**　两类各能单独出现，也各能有同伴，有可行的二物世界，指定的混合世界却被同类限制排除。

**范围**　这个构造让两类性质各自独立于有无同伴，却限制同伴的种类。条款 T 正要求容许相应的混合。

## 《道德、虚构与可能性》中的三种阅读反应

### fiction

[《道德、虚构与可能性》§6，电视机与刀](<https://brian.weatherson.org/quarto/posts/mfp/morality-fiction-and-possibility.html>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L73) · [Lean 第 145 行](../arguments/Weatherson.lean#L145)

> being indistinguishable from a common knife probably precludes that

同一把普通的刀无从区别，恐怕就难以具备那些功能

物件之所以是电视机，在于承担某些功能。这里把符合描写的实现、具备必需的功能和算作电视机分开。

~~~lean
∀ {X : Type} (D G V : X → Prop), (∀ x, V x → G x) → (∀ x, D x → ¬ G x) → (∃ x, D x) → (∃ x, D x ∧ ¬ V x) ∧ ¬ Supports D V
~~~

**回译**　若有符合细节的实现，且每个实现都排除判语所需的条件，则有满足细节而不具判语的实现，且没有兼具两者的实现。

**范围**　原文有 probably。演算加强为各项实现都排斥相应功能，才得到不相容。故事中是否仍然说得通，取决于故事有没有交代相应的根据。

## 模糊句之间的真度和模糊词的界定

### linearCost

[《真、更真、最真》§6，线性问题](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html>) · [正文第 83 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L83) · [Lean 第 74 行](../arguments/Weatherson.lean#L74)

> greatest lower bound

最大下界

把一句的真度同它自己的否定相比。若二者可比，较低的一项本身就是共同下界，因而不高于矛盾句。

~~~lean
∀ {T : Type} (r : T → T → Prop) (n : T → T) (c : T → T → T) (b : T), (∀ a, r a a) → (∀ a, r b a) → (∀ a d, r a d → r d a → a = d) → (∀ z a d, r z a → r z d → r z (c a d)) → (∀ a, c a (n a) = b) → (∀ a, n (n a) = a) → ∀ v, r v (n v) ∨ r (n v) v → v = b ∨ v = n b
~~~

**回译**　有最小元，比较自反、反对称，任一共同下界都在合取之下，矛盾落底，否定两次还原。任何与自己否定可比的值只能是底或底的否定。

**范围**　这里用合取为最大下界的一个方向，另用 A5。要把底的否定认作顶，还须有端点的约定。

### orderOnly

[《真、更真、最真》§3 A1、A2、A4、A6、A7 及 §6](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html>) · [正文第 83 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L83) · [Lean 第 457 行](../arguments/Weatherson.lean#L457)

> negation is order inverting

否定颠倒真度次序

改用原式 A4 双条件中从否定比较返回原比较的那一向，保留上下端点。

~~~lean
∀ {T : Type} (r : T → T → Prop) (n : T → T) (c : T → T → T) (b t : T), (∀ a, r a a) → (∀ a, r b a) → (∀ a, r a t) → (∀ a d, r a d → r d a → a = d) → (∀ z a d, r z a → r z d → r z (c a d)) → (∀ a, c a (n a) = b) → (∀ a d, r (n d) (n a) → r a d) → ∀ v, r v (n v) ∨ r (n v) v → v = b ∨ v = t
~~~

**回译**　若有底和顶，在自反、反对称、合取的最大性和矛盾落底条件下，再有从否定比较倒推原比较的规则，每个与自身否定可比的值必在两端。

**范围**　等真的句子合为同一值。这里用了 A4 双条件中从否定值的比较倒推的一向，因而可以省去 A5。

### domain

[《作为不确定性的模糊性》§2，定义域疑难](<https://brian.weatherson.org/quarto/posts/vai/vagueness-as-indeterminacy.html>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L87) · [Lean 第 95 行](../arguments/Weatherson.lean#L95)

> a partial function, which maps every member of its domain to true

把定义域内的每个成员都映到真的部分函数

两个候选解释可以把同一个输入送到不同的同类型输出。若是部分函数，两者也可能只差某处有无定义。

~~~lean
∃ f g : Bool → Option Bool, f ≠ g ∧ (∃ x, f x = some true ∧ g x = some true) ∧ ¬ Varies f g ∧ Varies f (fun _ => some false)
~~~

**回译**　有两个不同的部分函数，在一个输入同真，在所有共同有定义的输入都不分歧。把第二个换成恒假函数就会有分歧。

**范围**　这个例子检验同一输入有没有两个同类型的不同输出。最终定义还须判断两种指称可能是否各自未定。

## 磁铁的形状与磁场方向

### threeMagnets

[《不对称磁铁问题》§3 三块磁铁，对读 §6](<https://brian.weatherson.org/quarto/posts/tamp/the-asymmetric-magnets-problem.html#the-asymmetric-magnets-problem>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L95) · [Lean 第 601 行](../arguments/Weatherson.lean#L601)

> one sharp end and one flat end

一端削尖，一端平整

真记朝右，第一项是北极方向，第二项是尖端方向。C 的北极在左侧平端。

~~~lean
cosineSign true true = 1 ∧ cosineSign false false = 1 ∧ cosineSign false true = -1
~~~

**回译**　甲乙各得一，丙得负一。单看北极同在左边的乙丙，会把随形状变化的关系漏掉。

**范围**　不同余弦排除保持该量的同构。确认两整体互为复制品还须比较其余结构。

### magnets

[《不对称磁铁问题》§6，页 12，夹角余弦](<https://brian.weatherson.org/quarto/posts/tamp/The%20Asymmetric%20Magnets%20Problem.pdf#page=12>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L95) · [Lean 第 596 行](../arguments/Weatherson.lean#L596)

> cosine of the angle

夹角的余弦

在一条轴上取磁场方向与从平端到尖端的方向，复核旋转前后有何不变量。

~~~lean
∀ a b c d : Bool, cosineSign a b = cosineSign c d ↔ (a = c ∧ b = d) ∨ (a = !c ∧ b = !d)
~~~

**回译**　两磁铁的方向余弦相等，当且仅当两个方向都保持，或两个方向一同反转。

**范围**　给定部分之间的对应，仅取轴上平行或反平行两种方向。一般情形还须处理多组中心和各部分上的场。

## 刘易斯怎样把自然性用于意义理论

### tooThin

[《自然性在刘易斯意义理论中的作用》§§6–7，听者的行动](<https://brian.weatherson.org/quarto/posts/naturalness/the-role-of-naturalness-in-lewiss-theory-of-meaning.html#what-is-the-use-of-a-predicate>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L105) · [Lean 第 609 行](../arguments/Weatherson.lean#L609)

> observable state

可观察的状态

将论证条件化。两个解释在表面使用和给定自然性指标上打平，关于听者行动得到的说明不同。

~~~lean
∀ {I X Y Z : Type} (u : I → X) (n : I → Y) (r : I → Z) (a b : I), u a = u b → n a = n b → r a ≠ r b → ¬ Factors (fun t => (u t,n t)) r
~~~

**回译**　若两种解释 a 和 b 的 u、n 两项分别相同，r 项却不同，就不能保证任意两种解释只要前两项分别相同，r 项也相同。

**范围**　这里把自然性指标相等写成条件。要用这个结果裁断正文的两种解释，还得说明选取何种自然性标准。

### throughUse

[《自然性在刘易斯意义理论中的作用》§7 末，较丰富的使用](<https://brian.weatherson.org/quarto/posts/naturalness/the-role-of-naturalness-in-lewiss-theory-of-meaning.html#what-is-the-use-of-a-predicate>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L105) · [Lean 第 615 行](../arguments/Weatherson.lean#L615)

> management of belief and the generation of rational action

调节信念并产生合理行动

若把说听双方的心态及其变化算进使用，所用语言相同已能保证这些心态相同。

~~~lean
∀ {I X Y Z : Type} (m : I → X) (u : I → Y) (s : I → Z), Factors u m → Factors (fun t => (u t,m t)) s → Factors u s
~~~

**回译**　若使用相同保证心态相同，且两者合在一起足以固定意义，那么使用相同已足以固定意义。

**范围**　只检验把心态纳入使用以后，心态是否还要作为独立输入。心态本身怎样依赖自然性是下一层问题。

## 故事续写中的量词与否定

### morePeople

[《亨伯斯通论可能性框架》§3，两人故事、“我们”与关系 I(x,@)](<https://brian.weatherson.org/quarto/posts/possibility-frames/HoPF.html#sec-quant>) · [正文第 109 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L109) · [Lean 第 585 行](../arguments/Weatherson.lean#L585)

> one of us

我们中的一员

作者用墨丘西奥考查量词范围。下文先谈“我们”，再用 @ 指原先的可能情形。这里用 d s 限定在原来那段故事里出场的人。

~~~lean
∀ {W X : Type} (d : W → X → Prop) (s t : W) (r j m : X), (∀ z, d s z → z = r ∨ z = j) → d t m → (m ≠ r ∧ m ≠ j) → (¬∀ z, d t z → z = r ∨ z = j) ∧ (∀ z, d t z → d s z → z = r ∨ z = j)
~~~

**回译**　新故事中多了不同于两人的第三者，因此“这里只有那两人”不再成立。限到原来那一群，仍无人超出二人。

**范围**　原来那一群至多两人。这里把量词限域的效果单列出来。作者在后文还要用实际性算子区别原来的故事和它的续写。

### win

[《登普斯特–谢弗函数的新用途》§1，R-Win 与图 1](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 113 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L113) · [Lean 第 501 行](../arguments/Weatherson.lean#L501)

> R-Win

可达关系满足的交替条件

图 1 的实线表示可达，虚线加自反给出细化。按 R-Win 顺序逐个选择见证。

~~~lean
∀ x y, tells x y ↔ ∀ z, extStory y z → ∃ s, extStory x s ∧ ∀ t, extStory s t → ∃ v, extStory z v ∧ tells t v
~~~

**回译**　x 可达 y 恰好当，对 y 的每次细化，都能细化 x，使此后每个进一步细化点都可达那次 y 的细化的某个后续点。

**范围**　六点上的穷举。末项的见证依赖前面各步，不能把它先固定。

### wedding

[《登普斯特–谢弗函数的新用途》§§1–2，图 1 与孙辈例](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 115 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L115) · [Lean 第 511 行](../arguments/Weatherson.lean#L511)

> have grandchildren

有孙辈

只在 y₂ 让 p 成立。分别比较「故事中有孙辈」「故事中没有孙辈」以及「并非故事中有孙辈」，再检查两种析取。

~~~lean
(¬Necess kin Scene.x1 ∧ ¬Necess (unsettledNot kin) Scene.x1 ∧ ¬unsettledNot (Necess kin) Scene.x1) ∧ eitherWay (Necess kin) (Necess (unsettledNot kin)) Scene.x1 ∧ eitherWay (Necess kin) (unsettledNot (Necess kin)) Scene.x1
~~~

**回译**　在 x₁，「故事里 p」「故事里非 p」「并非故事里 p」各自都未成立。把第一句分别同第二句、第三句作框架内的析取，两项析取在 x₁ 都成立。

**范围**　这里的元语言“未成立”不能直接移进框架，当作在该点满足对象语言否定。

### nonUnique

[《登普斯特–谢弗函数的新用途》§1，图 1，式（13）下](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 115 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L115) · [Lean 第 516 行](../arguments/Weatherson.lean#L516)

> without being functional

无须让可达点唯一

作者解释框架为何能使一项通常同单值性相连的式子有效。此处直接在图上证明。

~~~lean
(∃ a b, tells Scene.x1 a ∧ tells Scene.x1 b ∧ a ≠ b) ∧ ∀ f s, eitherWay (Necess f) (Necess (unsettledNot f)) s
~~~

**回译**　x₁ 至少有两个不同的可达点，然而对于每种赋值和每一点，“故事中 p 或故事中非 p”的细化式析取都成立。

**范围**　六点图中总能细化到出边至多一条且终点没有严格后继的点。这也说明此处为何连赋值的持续性都用不着。

### toWhich

[霍利迪《可能性框架与模态逻辑的力迫》例 6.26，印页 229 第二点。对读韦瑟森《登普斯特–谢弗函数的新用途》§1 式（13）](<https://ojs.victoria.ac.nz/ajl/article/download/5680/9707#page=186>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L119) · [Lean 第 498 行](../arguments/Weatherson.lean#L498)

> Example 6.26 (Familiar Axioms)

例 6.26（熟悉的公理）

霍利迪从细化后的点沿可达关系找 z。韦瑟森网页这一处改印了序关系。两式的其他量词均照录到图 1。

~~~lean
clause13 tells ∧ ¬ clause13 (fun a z => extStory z a)
~~~

**回译**　在图中，每条 x 到 y 的实线都允许先细化 x，使该细化点实线所达的每个 z 各与 y 有共同细化。改成取该点的所有前身就失败。

**范围**　在给定六点图上，x₂ 指向 y₂ 这一条边已足以分辨两种写法。一般的对应定理由霍利迪另证。

### casesAt

[《登普斯特–谢弗函数的新用途》§1，析取消去](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L121) · [Lean 第 571 行](../arguments/Weatherson.lean#L571)

> disjunction elimination

析取消去

把三组前提各自的同时成立记为 g、d、f。先在当前点使用 f，再把另两组带到细化点。

~~~lean
∀ {X : Type} (r : X → X → Prop) (g d f a b c : X → Prop), (∀ s t u, r s t → r t u → r s u) → (∀ s t, g s → r s t → g t) → (∀ s t, d s → r s t → d t) → (∀ s, (∀ t, r s t → ∃ u, r t u ∧ c u) → c s) → (∀ s, g s → a s → c s) → (∀ s, d s → b s → c s) → (∀ s, f s → Through r a b s) → ∀ s, g s → d s → f s → c s
~~~

**回译**　在传递的细化关系下，前两组前提持续且结论可由稠密成立收回。若两边各能导出结论，第三组能导出细化式析取，则三组同真处结论成立。

**范围**　从第三组只取在当前点成立的析取，接着按细化条件得到各支见证。前两组需要持续到相应的细化点。

## 对故事有无定答的估计

### twoScores

[《登普斯特–谢弗函数的新用途》§2，三分之一和二分之一](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L129) · [Lean 第 537 行](../arguments/Weatherson.lean#L537)

> more accurate

较为准确

韦瑟森逐问按是否成立来比较。这里选平方损失，用同一把尺比较两个各报二分之一和两个各报三分之一的预报。预报与目标都乘六。

~~~lean
(∀ t, SquareLoss 6 3 3 (some t) = 18 ∧ SquareLoss 6 2 2 (some t) = 20) ∧ SquareLoss 6 3 3 none = 18 ∧ SquareLoss 6 2 2 none = 8
~~~

**回译**　有确定结果的两点，均分的损失为十八，各给三分之一的损失为二十。两句都未成立的点，前一损失仍为十八，后一损失降至八。

**范围**　平方损失越小越好。第三点上完全准确的两项预报都是零。若只计有确定结果的两点，均分反而处处占优。

### threeScores

[《登普斯特–谢弗函数的新用途》§4，可能的完全准确预测的加权平均](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L129) · [Lean 第 542 行](../arguments/Weatherson.lean#L542)

> weighted average of the possibly perfectly accurate forecasts

可能完全准确的那些预测的加权平均

用平方损失重算等权三点。取 3u 作共同分母，x、y 分别作两项报告的分子。

~~~lean
∀ u x y : Int, let sum := fun a b => SquareLoss (3*u) a b none + SquareLoss (3*u) a b (some true) + SquareLoss (3*u) a b (some false); sum x y = sum u u + 3*((x-u)*(x-u)+(y-u)*(y-u))
~~~

**回译**　任取整数 u、x、y。用 3u 作共同尺度，分别取 x、y 作两个预报的分子。三个等权点的总损失等于两分子都取 u 时的总损失，加上 x 与 u、y 与 u 两项差的平方和的三倍。

**范围**　代数式对任意整数成立。读作预测时要取 u 为正，预测在单位区间里。推广到各类评分须添条件。

### avoidDominance

[《登普斯特–谢弗函数的新用途》§4，弱支配定义](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L129) · [Lean 第 551 行](../arguments/Weatherson.lean#L551)

> weakly dominated

受到弱支配

沿用上项的平方损失，三点等权的平均落在两个报告各为三分之一处。

~~~lean
∀ n x y : Int, (∀ i, SquareLoss (3*n) x y i ≤ SquareLoss (3*n) n n i) → ¬∃ j, SquareLoss (3*n) x y j < SquareLoss (3*n) n n j
~~~

**回译**　若另一对预测的损失在三点都不高于原预测，就没有一点更低。

**范围**　两个有理数预报可共用分母。文中另引普雷德等人关于有限列预报和可加的严格适当评分的一般结果。

## 条件句中的假定、背景信息与评估语境

### conditional

[《条件句与索引式相对主义》§2，简化的认识论分析](<https://brian.weatherson.org/quarto/posts/cair/conditionals-and-indexical-relativism.html>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L143) · [Lean 第 123 行](../arguments/Weatherson.lean#L123)

> p plus X a priori entail q

p 连同 X 先天地蕴涵 q

X 是取为已定的背景命题。部分约束允许外层前件补入其中。这里把信息写成尚未排除的情形。

~~~lean
∀ {W : Type} (I J A B : W → Prop), (∀ w, J w → I w) → (Under I A B → Under J A B) ∧ (Under J A B → (¬Under I A B ↔ ∃ w, I w ∧ ¬J w ∧ A w ∧ ¬B w))
~~~

**回译**　增加信息只删情形，原有的逐点蕴涵得以保持。新蕴涵成立时，旧蕴涵失败恰因删去的情形中有前真后不真的一项。

**范围**　逐点蕴涵只检验加入假定的效果。让评估者的语境填入 X 的其他部分，另靠论文所说的赞同和转述现象。

## 测量误差给有证成的真信念带来的反例

### balance

[《余量与误差》§1，830 与 832](<https://brian.weatherson.org/quarto/posts/mae/margins-and-errors.html>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L155) · [Lean 第 168 行](../arguments/Weatherson.lean#L168)

> The reading is 832

读数是 832

实际 830 克，读数 832 克，误差限十克。作者用最优测量仍然留下的可能性，限制单凭本次测量可以知道的事。

~~~lean
∀ K J : (Int → Prop) → Prop, (∀ p, K p → ∀ v, Band 830 10 v → p v) → J (Band 832 10) → J (Band 832 10) ∧ Band 832 10 830 ∧ ¬ K (Band 832 10) ∧ Band 830 10 821 ∧ ¬ Band 832 10 821
~~~

**回译**　若所知须在 820 至 840 的每一点都真，且 822 至 842 这一判断有证成，则该判断在 830 为真、有证成，却没有被知道。821 区分了两段范围。

**范围**　还须像原例那样假设测量者相信自己的读数区间，才能得到有证成的真信念。

### inclusion

[《余量与误差》§1，理想读数与偏读](<https://brian.weatherson.org/quarto/posts/mae/margins-and-errors.html>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L155) · [Lean 第 157 行](../arguments/Weatherson.lean#L157)

> an optimal measurement

一次最优测量

用同宽闭区间表示两次测量分别留下的可能值。

~~~lean
∀ v a m : Int, 0 ≤ m → ((∀ x, Band v m x → Band a m x) ↔ a = v)
~~~

**回译**　给定非负余量，以真值为中心的每一个可能值都落在读数区间内，恰在读数等于真值时。

**范围**　设两次误差限相同，可能范围含两端。若另有背景材料可以排除某些质量，须重新确定这两个区间。

## 记忆保存的根据和回忆中的印象

### twoTravellers

[《记忆、信念与时间》§§3–4，休、萨蒂和乔](<https://brian.weatherson.org/quarto/posts/mbt/memory-belief-and-time.html#iteratedshangrila>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L175) · [Lean 第 630 行](../arguments/Weatherson.lean#L630)

> defeasibility conditions

足以撤销传递的条件

取休确实走山路的情形。乔的记忆被替换，休有直接理由怀疑记忆，萨蒂两者都没有。

~~~lean
recalled Route.sati ∧ recalled Route.joe ∧ recalled Route.hugh ∧ retained Route.sati ∧ ¬retained Route.joe ∧ ¬retained Route.hugh ∧ ¬Factors recalled retained
~~~

**回译**　三人都仿佛记得走山路，只有萨蒂在给定条件下保有这条根据。现有的这一种印象不能单独决定传递。

**范围**　三人共享的是一种回忆表象。现有证据是否处处相同、哪些干扰足以撤销旧根据，须看个案细节。

### screening

[《记忆、信念与时间》§7，金姆先后形成的两个判断](<https://brian.weatherson.org/quarto/posts/mbt/memory-belief-and-time.html>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L175) · [Lean 第 640 行](../arguments/Weatherson.lean#L640)

> evidence screens judgment

证据遮断判断本身的额外作用

作者替只考察当前情形的论者提出反应。假设一旦原根据给定，另算作过的判断不改变证成程度。

~~~lean
∀ {X J Y : Type} (w : X → J → Y), (∀ e i k, w e i = w e k) → ∀ a b i k, w a i ≠ w b k → a ≠ b ∧ ∀ j, w a j ≠ w b j
~~~

**回译**　若两项原有证成不同，遮断条件保证根据有别。把判断记录改成相同，两项证成仍不同。

**范围**　假设相关证据都还在，遮断原则跨时有效。金姆遗失根据的情形需另论。

## 智力技能、意愿和赖尔式倒退

### regress

[《智力技能与赖尔式倒退》§1，意愿的形成](<https://brian.weatherson.org/quarto/posts/ryle-regress/ryle-regress.html>) · [正文第 181 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L181) · [Lean 第 651 行](../arguments/Weatherson.lean#L651)

> forming a volition is normatively assessable

形成一项意愿本身可以受规范评价

加一条足够强的先后要求，形成意愿的步骤都排在其所针对的活动之前，次序用自然数标记。

~~~lean
∀ {A : Type} (p : A → Prop) (v : A → A → Prop) (n : A → Nat), (∀ a b, v b a → n b < n a) → (∀ a b, v b a → p b) → (∃ a, p a) → ¬∀ a, p a → ∃ b, v b a
~~~

**回译**　给行动编上自然数号，凡由先行意愿发动的行动，形成这项意愿的行动编号严格较小，且本身可评价。若至少有一项行动可评价，就不能让每项可评价行动都由先行意愿发动。

**范围**　把先后次序编成自然数，是这里保证倒退不能继续的条件。韦瑟森对赖尔本人意指哪种倒退持保留态度。

### modelling

[《智力技能与赖尔式倒退》§3，经济学试题](<https://brian.weatherson.org/quarto/posts/ryle-regress/ryle-regress.html#fourobjections>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L187) · [Lean 第 668 行](../arguments/Weatherson.lean#L668)

> Ross and Rachel have shown intellectual skill

罗斯和瑞秋展现了智力技能

按作者倾向接受的案例判断，瑞秋和罗斯都显出选模型的本领，只有前者知道这个模型切题。

~~~lean
∀ {A : Type} (s k : A → Prop) (r t : A), (s r ∧ s t) → (k r ∧ ¬k t) → ¬(∀ x, s x → k x) ∧ ∃ i j, s i ∧ s j ∧ k i ∧ ¬k j
~~~

**回译**　若瑞秋和罗斯都显出选模型的本领，瑞秋知道所选模型切题，罗斯却不知道，那么有本领不保证具有这项知识。同有本领的两人可以在这一知识上分开。

**范围**　罗斯是靠本领还是靠运气，作者容许争论。他也保留其他命题知识构成或促成这一技能的可能。

## 规范外在论对行为和信念的评价

### particular

[伊丽莎白致笛卡尔，1645 年 8 月 16 日。参《规范外在论》§1.8](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/%C3%89lisabeth_%C3%A0_Descartes_-_La_Haye,_16_ao%C3%BBt_1645>) · [正文第 193 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L193) · [Lean 第 179 行](../arguments/Weatherson.lean#L179)

> chaque faute particuliere

每一件具体过错

公主的后悔指向一件件具体过错。能逐件指出避免办法，仍可能无法避开全部过错。

~~~lean
∃ avoid : Bool → Bool → Prop, (∀ f, ∃ a, avoid a f) ∧ ¬ ∃ a, ∀ f, avoid a f
~~~

**回译**　可以让每件过错各有一种避免办法，却没有一种办法避开全部过错。

**范围**　这里检验从「每一件」移到「一切」的推理。公主以每件可免说明为何后悔，韦瑟森另把这种可能性用于解释应当与能够。

### hamburger

[《规范外在论》§§5.6–5.8，进食与无知](<https://brian.weatherson.org/ne/blame.html>) · [正文第 197 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L197) · [Lean 第 189 行](../arguments/Weatherson.lean#L189)

> this ignorance plays no role

这种无知没有起作用

原例的食客即便知道吃肉有错也会照吃。这里另配一位若知道便会改吃别物的食客，比较两人在无知时的表现。

~~~lean
∃ f g : Bool → Bool, f false = true ∧ f false = g false ∧ Sensitive f ∧ ¬ Sensitive g ∧ ¬ ∃ r : Bool → Prop, ∀ h, Sensitive h ↔ r (h false)
~~~

**回译**　有两人在无知时都会吃，一人在知道后改变，一人不改。只凭无知时的反应，不存在能恰好识别这种差别的准则。

**范围**　这张反应表只区分两种假设下的行动。§§5.7–5.8 还分别考察反事实依赖和实际动机与免责的关系。

## 关于判断力的证据、预报修正与分歧

### newEvidence

[《规范外在论》§7.2，Change Evidentialism](<https://brian.weatherson.org/ne/level.html>) · [正文第 209 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L209) · [Lean 第 206 行](../arguments/Weatherson.lean#L206)

> unless their evidence for or against p changes

除非赞成或反对 p 的证据有变

原先态度合理且后来有义务改变时，针对同一命题的相关证据须变动。

~~~lean
∀ {T E : Type} (G : T → Prop) (D : T → T → Prop) (S : T → E → Prop), Change G D S → ∀ a b, G a → D a b → (∀ e, S b e → S a e) → ∃ e, S a e ∧ ¬ S b e
~~~

**回译**　若接受此原则，原态度合理，如今必须修正，又未增加相关材料，就至少失去过一项原有材料。

**范围**　按项目记录证据。若支持强度的变动也算，项目须包含相应分量。原原则只给出改变态度的义务所需的条件。

### tigers

[《规范外在论》§11.5，阿里埃拉的预测](<https://brian.weatherson.org/ne/screening.html>) · [正文第 219 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L219) · [Lean 第 222 行](../arguments/Weatherson.lean#L222)

> 76 wasn’t a settled prediction, but 77 is

76 还没有定下来，77 才定下来

例中老虎队恰打 162 场。阿里埃拉先估会赢 76 场。若她每次定下预测都因以往平均少估一场而再往上加一场，就会反复改报。

~~~lean
∀ n, update n = 76+n ∧ (update n ≤ 162 ↔ n < 87) ∧ update n ≠ update (n+1)
~~~

**回译**　从 76 开始，第 n 次上调后是 76 加 n。合乎 162 场上限恰在 n 小于 87 时，且没有一步与下一步相同。

**范围**　平均低估一场是她的过往记录。越过上界针对的是反复照同一条指令上调。为何停在 76，作者还考察了原先掌握的球队资料。

### jelly

[《规范外在论》§§12.6.2、12.7，糖豆罐](<https://brian.weatherson.org/ne/disagreement.html>) · [正文第 223 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L223) · [Lean 第 241 行](../arguments/Weatherson.lean#L241)

> the peak of the new distribution

新分布的峰值所在

拿对称的两份三点权重代替书里的两条分布，比较各自众数和平均后的众数。

~~~lean
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b < m+m)
~~~

**回译**　三点权重严格递减，另一份次序颠倒，两端各是其中一份的独峰。两份等权相加后，中点独占最高，恰在两端之和小于中值两倍时。

**范围**　两份权重的总数相等，相加与取平均保留相同次序。这是离散例。原文还以正态分布说明混合后的峰可以落在两人报数的中间。

**编者另设的条件检验**　把中点不低于两端读成中点是唯一的峰。

~~~lean
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b ≤ m+m)
~~~

[反例与反证](../arguments/Weatherson.lean#L838)　两表取三、二、一与一、二、三，相加后每项都是四。

## 阿妮莎的红蓝游戏和条件答复

### units

[《答评论者》2026 年稿 §2.1，星号式](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 259 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L259) · [Lean 第 336 行](../arguments/Weatherson.lean#L336)

> two (salient) options

两个切题的选项

只剩两个切题的选项，以期望效用最大化作判断时，星号式比较成败机会之比与得失之比。

~~~lean
∀ u d g l k : Nat, 0 < k → (Prefers u d (g*k) (l*k) ↔ Prefers u d g l)
~~~

**回译**　得、失同乘一个正整数，严格有利的比较不变。

**范围**　得失以效用量计。将原分式交叉相乘须有正分母，零分母情形只读作乘积比较。

### exposure

[《答评论者》§2.1，得失比例](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 259 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L259) · [Lean 第 342 行](../arguments/Weatherson.lean#L342)

> how much one might lose

可能损失多少

固定真、假两种情形的权重与有利时的收益，单改不利时损失。以整数为单位。

~~~lean
∀ u d g : Nat, 0 < d → 0 < u*g → Prefers u d g 0 ∧ ∃ b, (∀ l, b ≤ l → ¬ Prefers u d g l) ∧ ∀ l, l < b → Prefers u d g l
~~~

**回译**　失败有正权重，加权收益也为正，零损失时严格有利，且存在首个临界值。从该值起不再严格有利，所有较小损失都严格有利。

**范围**　把平手算在失去严格优势的一边。作者还要求考察行动者是否真在作这个比较，以及是否有其他切题选项。

## 校秤的程序和复查的义务

### roles

[《答评论者》§1.1，手电、档案与同事](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L277) · [Lean 第 383 行](../arguments/Weatherson.lean#L383)

> checking and finding out

核查与查明

一边查明一边核查手电，翻档案时查明而无所复核，替同事去看时核查已知的事。KS 限定可用的前提，KP 限定探究的对象。

~~~lean
KS findOut mayStart ∧ ¬ KS checkAgain mayStart ∧ KP findOut ∧ ¬ KP checkAgain ∧ (∃ a, findOut a ∧ checkAgain a) ∧ (∃ a, findOut a ∧ ¬checkAgain a) ∧ (∃ a, checkAgain a ∧ ¬findOut a) ∧ (∀ a, ∃ f, known a f ∧ relevant a f ∧ mayStart a f)
~~~

**回译**　查明允许从所有相关已知事实起步，所求还未知。核查两项全称条件都失败。两类活动有重合、各有独例，并且每项任务都有可取用的相关已知背景。

**范围**　手电承载两种用意。档案例把尚未指定的发现只记为未知目标。具体何种背景可以使用是本模型的赋值。

### separate

[《答评论者》§1.1，KS 与 KP](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L277) · [Lean 第 407 行](../arguments/Weatherson.lean#L407)

> accept KP-FIND, and reject KP-CHECK

接受针对查明的 KP，拒绝针对核查的 KP

同样保留三项任务及当事人原来所知。改变前提的取用规则，便能分别检验它与探究目标的限制。

~~~lean
(KP findOut ∧ ¬ KS findOut (fun _ _ => False)) ∧ (¬KP checkAgain ∧ KS checkAgain (fun _ _ => True))
~~~

**回译**　若禁用一切前提，查明任务全都针对未知而 KS 失败。若放行一切前提，核查可以针对已知且 KS 成立。

**范围**　禁用与放行一切前提是此处安排的对照，用以检验蕴涵。作者同时接受 KS-FIND 和 KP-FIND。

## 概率为一的命题与合理信念

### runs

[《知识与人的关切》§8.2 页 201，投掷规则](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=210>) · [正文第 291 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L291) · [Lean 第 286 行](../arguments/Weatherson.lean#L286)

> It will be tossed repeatedly until it lands heads twice

不断掷这枚硬币，直到出现两次正面

预先想定长度 n 的整段结果。递推统计尚可继续掷的前缀，分别以第一次和第二次正面为停止目标。

~~~lean
∀ n : Nat, stillOpen n 1 = 1 ∧ stillOpen n 2 = n+1
~~~

**回译**　还没出第一次正面的长度 n 前缀有一种，还没出第二次的有 n 加一种。

**范围**　按首投递推的是前缀个数。把所有预排的长度 n 序列看成等权，须再用独立、公平的假定。

### actualToss

[《知识与人的关切》§8.5.1 页 215，回述页 201 的例子](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>) · [正文第 291 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L291) · [Lean 第 295 行](../arguments/Weatherson.lean#L295)

> after the second will land heads

第二掷以后会有一掷正面朝上

第 201 页规定累计两次正面即停，C 说首掷后再有正面。第 215 页另提第二掷后再有正面。这里沿用同一停掷规则，数哪些前缀还能继续。

~~~lean
∀ n, (∀ k, stillOpen 2 2 = 3 ∧ stillOpen (k+2) 2 < 2^(k+2)) ∧ (stillOpen n 2 = 2^n ↔ n ≤ 1)
~~~

**回译**　两投后只余三种可继续的前缀。每个至少两投的长度都有停下的情形，所有前缀都能继续仅在长度为零或一时成立。

**范围**　定理数的是还有没有下一投。事件「以后还有正面」包含在「还能再投」中，后者的上界已可用来核对第 215 页。

## 第九章的证据问题

### cutoff

[《知识与人的关切》§9.4.2 页 231，收益上界](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>) · [正文第 303 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L303) · [Lean 第 319 行](../arguments/Weatherson.lean#L319)

> an upper bound on that expected return

该项预期收益的上界

按书给的半宽四分之一和低于阈值才配合的规则，先截取有利区间。数值同乘 4k。

~~~lean
∀ k x y : Int, 0 < k → 8*k ≤ y → y ≤ 17*k → (x < offered k x y ↔ 9*x < 8*k + 8*y) ∧ (x = offered k x y ↔ 9*x = 8*k + 8*y) ∧ (offered k x y < x ↔ 8*k + 8*y < 9*x)
~~~

**回译**　取正整数 k，每单位 4k 格。旧上界 y 在第 8k 至第 17k 格，含两端，按原单位即二至四又四分之一。任给整数格点 x，安全所得 x 低于、等于或高于配合的预期所得上界，分别等价于 9x 低于、等于或高于 8k 加 8y。

**范围**　把均匀分布的概率换成长度比，由正文完成。这里按实际半宽和配合方向重算，仅限列方知道 x 的模型。

### moveTowardTwo

[《知识与人的关切》§9.4.2 页 231，下一轮上界](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>) · [正文第 303 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L303) · [Lean 第 326 行](../arguments/Weatherson.lean#L326)

> which is lower still

它还要更低

在同一信号模型中检查恰好无差别的位置，用离二的差给出缩小倍数。

~~~lean
∀ k x y : Int, 0 < k → 8*k < y → y ≤ 17*k → x = offered k x y → 8*k < x ∧ x < y ∧ 9*(x-8*k) = 8*(y-8*k)
~~~

**回译**　k 为正整数，每单位分成 4k 格，二对应第 8k 格。旧上界 y 高于 8k 且至多为 17k 格。若格点 x 恰好无差别，x 严格落在 8k 与 y 之间，x 离 8k 的格数为 y 离 8k 的格数的九分之八。

**范围**　这是恰有无差别格点时的等式。逐个排除大于二的阈值，另用每轮上界的递推。

## 《哲学期刊史》的文章选取与主题模型

### vocabulary

[《哲学期刊史》§1.8 表 1.6](<https://public.websites.umich.edu/weath/lda/the-output.html>) · [正文第 331 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L331) · [Lean 第 259 行](../arguments/Weatherson.lean#L259)

> weighted means of these columns

这些列的加权平均

主题词分布按文章的主题权重混合，给出模型对整篇文章词频的预测。这里用两篇文章考察从词频倒推主题的限度。

~~~lean
∃ p q r s : Bool → Nat, p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ (∀ x, weighted p q 3 1 x = weighted r s 4 0 x) ∧ (∀ x, weighted p q 1 3 x = weighted r s 0 4 x) ∧ (∀ f, f = p ∨ f = q ∨ f = r ∨ f = s → f true + f false = 4)
~~~

**回译**　对于两个词，可以有主题 p、q、r、s，各词计数为自然数，各主题的两个计数之和都是四。p 与 q 有别，r 与 s 有别，且 p 既非 r 也非 s。逐词加权时，p、q 按三比一和一比三所得的数，分别等于 r、s 按四比零和零比四所得的数。

**范围**　总数都为四，可略去共同分母。这里的不同分解只考察重建公式。作者选取模型时还比较代表文章和关键词。

## 欲望即信念说与刘易斯的两项前提

### peter

[《为欲望即信念说回应反驳》§2 表 1，两位姑妈](<https://brian.weatherson.org/quarto/posts/aadab/aadab.html>) · [正文第 341 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L341) · [Lean 第 675 行](../arguments/Weatherson.lean#L675)

> Auntie’s credence

姑妈的相信程度

两种选择与两种道德判断交叉，四格按百分数记。E 在行动行内条件化，C 换行而保留道德列。

~~~lean
56 + 14 = 70 ∧ 3 + 27 = 30 ∧ 56*10 = 8*70 ∧ 27*10 = 9*30 ∧ 56*30 < 27*70 ∧ 56 + 3 = 59 ∧ 14 + 27 = 41 ∧ 59 > 41
~~~

**回译**　做时做对占八成，不做时不做对占九成。按道德列合计，做是对的占五成九，不做是对的占四成一。两比较反向。

**范围**　假定恰有一项做法是对的。C 在改变做法时另行固定道德判断。两种算法分别说明拒绝等式和拒绝加法的理由。

### secondGame

[《为欲望即信念说回应反驳》§4 表 2，第二次选择](<https://brian.weatherson.org/quarto/posts/aadab/aadab.html#sec-auntie-c>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L347) · [Lean 第 680 行](../arguments/Weatherson.lean#L680)

> Peter’s second choice

彼得的第二次选择

取正总权重固定左右列，再与向上预示左、向下预示右的极端消息比较。

~~~lean
∀ u d : Nat, 0 < u+d → 3*u < 5*u + d ∧ (3:Nat) > 1
~~~

**回译**　同一列分布下向下的加权总值较大，若只比较上左和下右，三又大于一。

**范围**　原文的行动是很强的证据。后半改取完全预示左右列的端点，突出消息价值与推动行动的欲望可以分开。

## 对称博弈中的预期与信念的唯一性

### chicken

[《认识论宽容论与对称博弈》§2 表 1，迎面行车](<https://brian.weatherson.org/quarto/posts/symmetric-permissivism/permissivism-and-symmetric-games.html>) · [正文第 351 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L351) · [Lean 第 689 行](../arguments/Weatherson.lean#L689)

> indifferent between Stay and Swerve

在直行和转向之间无差异

用 s、t 记转向和直行的权重。双方相同且有正权重的行动都须为最优回应。

~~~lean
∀ s t : Int, 0 ≤ s → 0 ≤ t → 0 < s+t → (Mutual s t ↔ s = 99*t)
~~~

**回译**　设转向和直行的权重是非负整数且和为正。两方按同一权重分配，所有权重为正的行动都是对这份分配的最优回应，当且仅当转向的权重等于直行的九十九倍。

**范围**　对称的最优回应在这里作为输入。文中从共同掌握的证据、理性与对唯一性的了解来说明这个输入。

### oneShot

[《认识论宽容论与对称博弈》§2，转向概率](<https://brian.weatherson.org/quarto/posts/symmetric-permissivism/permissivism-and-symmetric-games.html>) · [正文第 351 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L351) · [Lean 第 694 行](../arguments/Weatherson.lean#L694)

> one-shot version of Chicken

只玩一次的胆小鬼博弈

将双方同用的权重归一到一百，直接验算纯策略的两个端点和内部值。

~~~lean
∀ s : Int, (Mutual s (100-s) ∧ 0 ≤ s ∧ s ≤ 100) ↔ s = 99
~~~

**回译**　在整数百分数里，恰好转向九十九、直行一满足对称的最优回应条件。

**范围**　一次相遇缺少反复调整的机会。由均衡推出预测也须如此，正是韦瑟森认为很难接受的一步。

## 完全采信各方报告与合并后的概率

### mix

[《服从与无限框架》§1，得知两项报告以后](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-gallow>) · [正文第 367 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L367) · [Lean 第 707 行](../arguments/Weatherson.lean#L707)

> strictly between a and b

严格介于 a 和 b 之间

按正文讨论分歧的用法，限两份报告不同时检验严格居间。另需两种角色分配的后验权重都为正。

~~~lean
∀ a b i j : Nat, a < b → 0 < i → 0 < j → (i+j)*a < i*a+j*b ∧ i*a+j*b < (i+j)*b
~~~

**回译**　在共同尺度上，正权重平均严格大于小的报告而小于大的报告。

**范围**　这里只验最后的加权比较。只听一方时完全采信的条件，由两种角色下各自给出的概率说明。

### sameFactor

[《服从与无限框架》§1，页 4，两个联合密度](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=4>) · [正文第 369 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L369) · [Lean 第 701 行](../arguments/Weatherson.lean#L701)

> joint density function for A and B

A 与 B 的联合密度函数

核算改用两个报告作坐标时出现的共同因子。设两项原权重为 a 和 b。

~~~lean
∀ k a b : Nat, 0 < k → (k*a)*(a+b) = a*(k*a + k*b) ∧ (k*a < k*b ↔ a < b)
~~~

**回译**　两权重同乘正数，第一项所占份额的交叉乘积相等，大小次序不变。

**范围**　这里只核算整数份额。两权重不能同为零。正文另算换元的雅可比，说明两项为何有共同因子。

## 实验提供的证据与依建议行动的实际收益

### lessEvidence

[《服从与无限框架》§2，页 9，三点上的两次实验](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 377 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L377) · [Lean 第 742 行](../arguments/Weatherson.lean#L742)

> expected return

期望收益

三态等重，按本态留下的候选对赌注求和，正就下注，否则拿零，再按实际所在点收钱。

~~~lean
(outcome State.one + outcome State.two + outcome State.three = 3*2) ∧ (takeBet fine State.one + takeBet fine State.two + takeBet fine State.three = 3*3) ∧ (takeBet coarse State.one + takeBet coarse State.two + takeBet coarse State.three = 3*4)
~~~

**回译**　事先总下注、按较细实验下注、按较粗实验下注，三点的总收入依次是六、九、十二。等重期望依次是二、三、四。

**范围**　候选中的条件和决定选择，实际收入按本态计。较粗实验的证据集相交而不相等，破坏的是要求它构成划分的条件。

### threeStates

[《服从与无限框架》§2，页 8–9，传递性与三点例](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L379) · [Lean 第 729 行](../arguments/Weatherson.lean#L729)

> more refined experiments do not necessarily have higher expected value

较细的实验未必有较高的期望价值

按原表枚举两项证据关系，再对照正文规定的集合包含方向。

~~~lean
(∀ w v, fine w v → coarse w v) ∧ (∀ w v z, fine w v → fine v z → fine w z) ∧ (∀ w v z, coarse w v → coarse v z → coarse w z) ∧ ¬(∀ w v z, fine w v → fine w z → fine v z) ∧ ¬(∀ w v z, coarse w v → coarse w z → coarse v z)
~~~

**回译**　细实验逐点缩小候选范围。两种关系沿两步均可直达。若照印文倒过来要求在后点仍保有前点全部候选，两者各有反例。

**范围**　第 8 页印文和第 9 页表格分别核对。按通常的传递性，应把两步可达的点包含在起点的证据集中。

### endpoints

[《服从与无限框架》§2，页 9，连续区间例](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 381 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L381) · [Lean 第 755 行](../arguments/Weatherson.lean#L755)

> guaranteed return of -1

保证得到负一

作者说选零恒得零，印出的不等式却使它恒得负一。并排核算印文与复核者所提修读。

~~~lean
∀ n y : Int, 0 < y → y < n → asWritten n 0 y = -n ∧ asWritten n n y = n ∧ inverted n 0 y = 0 ∧ inverted n y y = -n
~~~

**回译**　把单位放大 n 倍。任取内点，印文下两端行动分别得负 n、正 n。交换比较的两项后，零行动得零，行动恰等于实情时得负 n。

**范围**　取内点已能核对印文与后文的冲突。交换比较两项是按其余推理提出的修读。

### bestThreshold

[《服从与无限框架》§2，页 9–10，改读后验算](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 383 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L383) · [Lean 第 761 行](../arguments/Weatherson.lean#L761)

> higher than all the alternatives

高于所有其他选项

在修读下，已知实情从 x 起往上均匀分布。把每项条件期望乘共同正分母后，用 numerator 表示。

~~~lean
∀ n x a : Int, 0 ≤ x → x < n → numerator n x a ≤ numerator n x x ∧ (numerator n x a = numerator n x x ↔ a = x)
~~~

**回译**　任取整数 n、x、a，0 ≤ x < n。分子按 a < x 时取 a(n−x)，其余取 a(n−a)−n(a−x)。行动 a 所得分子至多等于选 x 时的分子，且两者相等当且仅当 a = x。

**范围**　在整数格点上比较相同分母下的分子。条件均值的积分和端点的零概率由正文说明。

## 首次反面出现的时间与对实验的信任

### coinBet

[《服从与无限框架》§3，页 11，Coin 的固定赌注](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 391 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L391) · [Lean 第 781 行](../arguments/Weatherson.lean#L781)

> For any positive integer

对任一正整数

第 11 页写固定赌注的期望为二分之一。永远正面取 F＝1，概率为零。对正整数 j，F 大于 j 的概率仍是 2⁻ʲ。

~~~lean
∀ j : Nat, tailReturn 0 j = 1 ∧ 2 * paid j (j+1) ≠ 2^j
~~~

**回译**　事前每项固定赌注的期望是一。要使期望为二分之一，胜时奖金的两倍应当等于 2ʲ，给定奖金不满足这条等式。

**范围**　原文的赌注从一开始编号。代数等式也允许零。若将奖金减半，才得到第 11 页写的二分之一。

### conditionalBet

[《服从与无限框架》§3，页 11，Coin 的条件收益](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 391 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L391) · [Lean 第 813 行](../arguments/Weatherson.lean#L813)

> A fair coin will be flipped repeatedly

反复抛掷一枚公平硬币

已知 F ≥ k+1。赌注 j 在 F > j 时付 2ʲ。依第 11 页，始终正面取 F＝1，因此 j 为正时，赢钱还要求最终出现反面。

~~~lean
∀ k j : Nat, tailReturn k j * (2^(max k j)) = (2^k)*(2^j)
~~~

**回译**　条件收益取 2ᵏ 与 2ʲ 中较小的一个，乘以 2 的 max(k,j) 次幂，得到 2ᵏ 与 2ʲ 的积。

**范围**　公平独立地抛掷时，前 max(k,j) 次全正而后面有反面的概率是 2 的 −max(k,j) 次幂。永远正面这一例外概率为零。这里只证相应的代数等式。

### coinRule

[《服从与无限框架》§3，页 11，Coin 的推荐策略](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 393 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L393) · [Lean 第 787 行](../arguments/Weatherson.lean#L787)

> is recommended, as can be easily checked

容易核实，这一策略属于所推荐的策略

在 F＝k+1 处，实验只告知 F ≥ k+1，计算条件收益要把所有更迟出现反面的情形也包括进来。

~~~lean
∀ k : Nat, (∀ j, tailReturn k j ≤ tailReturn k (k+1)) ∧ paid (k+1) (k+1) = 0
~~~

**回译**　对每个自然数 k，在相应条件下任一赌注 j 的收益都不超过第 k+1 号赌注的条件收益。若停掷点恰是 k+1，第 k+1 号赌注实际支付零。

**范围**　并列最优也可推荐。因此固定赌注的期望改为一，仍保留了对价值条件的反例。

### prefixSum

[《服从与无限框架》§3，Bentham 的有限前段](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 397 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L397) · [Lean 第 797 行](../arguments/Weatherson.lean#L797)

> for all finite n

对一切有限的 n

第 12 页改给首次反面出现的上界。将前 n 项的概率加权和乘 4ⁿ，得整数 Bₙ。增加一项时将旧和乘四，再加 2ⁿ⁺¹−1。

~~~lean
∀ n : Nat, 3*partialBentham n + 3*2^n = 2*4^n+1
~~~

**回译**　放大后的总和乘三，加上二的 n 次幂的三倍，等于四的 n 次幂的两倍加一。

**范围**　递推算出前 n 项加权和。求条件期望还要除以前 n 项的总概率。

### bentham

[《服从与无限框架》§3，Bentham 的三分之二门槛](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 397 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L397) · [Lean 第 806 行](../arguments/Weatherson.lean#L806)

> The only world w where

满足该条件的唯一情形

始终正面在第 12 页改记为 F＝∞。每个有限上界留下一个有限前段。前 n+1 项的概率和与相应的加权和同乘 4ⁿ⁺¹，即可同三分之二作比较。

~~~lean
∀ n : Nat, 3*partialBentham (n+1) < 2*(4^(n+1)-2^(n+1))
~~~

**回译**　任一非空有限前段的条件期望严格低于三分之二。

**范围**　有限前段逐项比较。无限前段的均值由正文求极限，恰好达到门槛。

### zeroEvent

[《服从与无限框架》§3，Bentham 中永不出反面的情形](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 397 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L397) · [Lean 第 822 行](../arguments/Weatherson.lean#L822)

> If it never lands Tails, which has probability 0

若始终不出反面，这件事的概率为零

永远正面这一点的概率为零。将条件均值乘事件概率来计算事件上积分，在这一点会丢失确定条件均值所需的信息。

~~~lean
∀ d : Nat, 0 < d → ∃ a b : Nat, a ≤ d ∧ b ≤ d ∧ (0:Nat)*a = 0 ∧ 0*b = 0 ∧ a ≠ b
~~~

**回译**　任取正分母，零乘分子等于零这一条件容许至少两个不同的单位区间内的值。

**范围**　乘法等式在零概率处不足以定值。若另规定单点按点值算，作者取零便有依据。正文还用两个行动检验了门槛事件有正概率时的方向。

## 《选择是二元的吗？》中偏好与选择的根据

### exitAvailable

[《选择是二元的吗？》§15 表 5](<https://brian.weatherson.org/quarto/posts/binary-choice/binary-choice.html>) · [正文第 413 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L413) · [Lean 第 421 行](../arguments/Weatherson.lean#L421)

> Exit is not choiceworthy

退出不值得选

记录两种预测状态的非负整数权重。退出固定得一，上和下分别只在预测相应时得六和四。

~~~lean
∀ up down : Prop, ExitFits up down ↔ ¬ (up ∧ down)
~~~

**回译**　存在一组总量为正的权重使退出不比菜单上任何行动差，恰在上、下未同时供应时。

**范围**　每张菜单可另取权重。两个小菜单中许可退出，还借用了作者从斯宾塞那里接受的判断，选定之后可知收益最好时便允许选它。

### unionMenu

[《选择是二元的吗？》关于 γ 的讨论和 §15](<https://brian.weatherson.org/quarto/posts/binary-choice/binary-choice.html>) · [正文第 413 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L413) · [Lean 第 436 行](../arguments/Weatherson.lean#L436)

> counterexample to γ

合并条件的反例

用一条固定的二元关系解释菜单中的选择资格，对照表 5。

~~~lean
∀ {X : Type} (R : X → X → Prop) (A B : X → Prop) (x : X), Binary R A x → Binary R B x → Binary R (fun y => A y ∨ B y) x
~~~

**回译**　若同一项属于两菜单，并在同一关系下分别不差于各自所有成员，它也属于并菜单且不差于其中每项。

**范围**　这里不需完备性或传递性，起作用的是比较关系固定。若偏好随选择确定才形成，便须重看这个条件。

## 猜测的准确性、连续作答和新消息

### score

[《猜中较不可能的答案》§1 表 3，ABDC 与 ABCD 两行](<https://brian.weatherson.org/quarto/posts/guessing/lessprob.html>) · [正文第 421 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L421) · [Lean 第 446 行](../arguments/Weatherson.lean#L446)

> Expected pairs Expected places

预期排对的队伍对数和预期猜准的名次数

对整列全中、成对次序、名次正好三项按非负整数加权。将表中的显示值统一放大一千倍。

~~~lean
∀ a p q : Nat, (abdc a p q < abcd a p q ↔ 8*a < 163*p + 40*q) ∧ (abdc a p q = abcd a p q ↔ 8*a = 163*p + 40*q)
~~~

**回译**　ABCD 比 ABDC 总分高，恰在全中权重的八倍小于成对权重的一百六十三倍加名次权重的四十倍时。等号对应平手。

**范围**　按三项线性合分是本项目的检验。作者诉诸整张排名已经包含的部分答案。此处分界只适用于表中两行经舍入的数。
