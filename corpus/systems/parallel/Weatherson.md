# 韦瑟森　逐项对读与反例

[回到本章](../Weatherson.md) · [总目](../README.md) · [定义与证明](../arguments/Weatherson.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 同一份概率估计对整批选择的支持

### caprice

[《用不精确概率作决定》§5，Caprice 条款](<https://brian.weatherson.org/quarto/posts/vdt/vdt.html>) · [正文第 13 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L13) · [Lean 第 9 行](../arguments/Weatherson.lean#L9)

> some non-empty subset

某个非空子集

每次选择都由同一组许可的概率评价支持。R 记某项评价下选中项不差于另一个备选的结果。

~~~lean
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∃ p, A p ∧ ∀ j, R j p
~~~

**回译**　在允许取单点集的读法下，一批选择有共同的非空支持子集，等价于有一种许可的概率评价同时支持每一项。

**范围**　抽掉了计算期望值的一步。若对子集另加厚度要求，单点见证这一步就得重审。

**编者另设的条件检验**　把同一种概率评价支持全部选择，改成各次都可另找一种评价。

~~~lean
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∀ j, ∃ p, A p ∧ R j p
~~~

[反例与反证](../arguments/Weatherson.lean#L832)　期望差为六时可支持补五元换入，为负一时可支持换回。要用同一评价，两笔交易会同时要求该差至少为五且至多为零。

### exchangeLoss

[《用不精确概率作决定》§5 前段，换回原赌注](<https://brian.weatherson.org/quarto/posts/vdt/vdt.html>) · [正文第 15 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L15) · [Lean 第 20 行](../arguments/Weatherson.lean#L20)

> an irrational combination

合起来失当的一组选择

第一笔放弃多得的五元，第二笔换回起初的赌注。以同一尺度记两赌注的期望差。

~~~lean
let p : Int → Prop := fun v => -1 ≤ v ∧ v ≤ 6; (∀ i, ∃ v, p v ∧ trade i v) ∧ ¬ Permits p trade
~~~

**回译**　若差值可在负一到六之间取整数，两笔各能找到许可值，合在一起却没有共同的支持集。

**范围**　人为缩成整数期望差。若交易之间得到新证据或五元的效用变化，不能直接沿用。

## 在证据稀少时同时降低对 p 和非 p 的信任

### valuation

[《从经典概率到直觉主义概率》§1，P0–P3](<https://brian.weatherson.org/quarto/posts/conprob/from-classical-to-intuitionistic-probability.html>) · [正文第 25 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L25) · [Lean 第 41 行](../arguments/Weatherson.lean#L41)

> consequence relation

后承关系

作者相对于后承关系规定概率要求。用逐点蕴涵和在一处取值来检查可满足性。

~~~lean
∀ {W : Type} (w : W) (A B : W → Prop) [Decidable (A w)] [Decidable (B w)], ((∀ v, ¬ A v) → mass w A = 0) ∧ ((∀ v, A v) → mass w A = 1) ∧ ((∀ v, A v → B v) → mass w A ≤ mass w B) ∧ mass w A + mass w B = mass w (fun i => A i ∨ B i) + mass w (fun i => A i ∧ B i)
~~~

**回译**　在一点读真假得到零一质量。处处不成立者取零，处处成立者取一，蕴涵保序，两项之和等于析取与合取之和。

**范围**　把句子当作解释后的成立域，已给该点的可判定性。未证明演算完备或一切概率皆这样产生。

### fork

[《从经典概率到直觉主义概率》导入问题与 §1](<https://brian.weatherson.org/quarto/posts/conprob/from-classical-to-intuitionistic-probability.html>) · [正文第 25 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L25) · [Lean 第 64 行](../arguments/Weatherson.lean#L64)

> a proposition and its negation

一命题及其否定

考察当下未成立而有可达后继使之成立的句子。对象语言的否定要求在所有可达点均不成立。

~~~lean
∀ {W : Type} (R : W → W → Prop) (A : W → Prop) (w v : W) [Decidable (A w)] [Decidable (FutureNot R A w)], ¬ A w → R w v → A v → mass w A = 0 ∧ mass w (FutureNot R A) = 0 ∧ mass w (fun t => A t ∨ FutureNot R A t) = 0
~~~

**回译**　设原句在此点未成立，在某个可达的点却成立，且当下可判定原句和所译否定。则原句、要求一切可达点均无此事的否定、这两句的析取，在此点的质量都为零。

**范围**　没有把元语言中的未成立当成对象语言中的否定成立。只用两点间局部条件，未建立整个模型类的表示定理。

## 内在性质、组合和阻挡

### mixedWorld

[《内在性质与组合原则》§3，条款 T](<https://brian.weatherson.org/quarto/posts/ipacp/intrinsic-properties-and-combinatorial-principles.html>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L31) · [Lean 第 115 行](../arguments/Weatherson.lean#L115)

> pairwise distinct things

彼此不同的事物

检查两个位置的情形。两个位置代表构成世界的两件物，布尔值记录性质种类。作者允许它们另有真部分。

~~~lean
(∀ a : Bool, (∃ x, x = a) ∧ ∃ y, AllowedPair a y) ∧ (∃ x y, AllowedPair x y) ∧ ¬ AllowedPair true false
~~~

**回译**　两类各能单独出现，也各能有同伴，有可行的二物世界，指定的混合世界却被同类限制排除。

**范围**　单物世界允许任一种类。反例只针对从这些局部可能性推出混合世界的推论。没有穷尽兰顿和刘易斯的全套限制。

## 虚构中的想象与真度比较

### fiction

[《道德、虚构与可能性》§6，电视机与刀](<https://brian.weatherson.org/quarto/posts/mfp/morality-fiction-and-possibility.html>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L51) · [Lean 第 145 行](../arguments/Weatherson.lean#L145)

> certain functional roles

某些功能角色

作者为依赖别的事实而成立的描写提出初步说明。把理由的必要性和细节的排斥力分别设为条件。

~~~lean
∀ {X : Type} (D G V : X → Prop), (∀ x, V x → G x) → (∀ x, D x → ¬ G x) → (∃ x, D x) → (∃ x, D x ∧ ¬ V x) ∧ ¬ Supports D V
~~~

**回译**　若有符合细节的实现，且每个实现都排除判语所需的条件，则有满足细节而不具判语的实现，且没有兼具两者的实现。

**范围**　原文只说这些细节很可能排除功能。这里检验加强后的条件推理，未将根据关系本身化为蕴涵，未判定读者实际能否想象。

### linearCost

[《真、更真、最真》§6，线性问题](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html>) · [正文第 55 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L55) · [Lean 第 74 行](../arguments/Weatherson.lean#L74)

> greatest lower bound

最大下界

作者列出若干难以共存的原则。这里抽出每个真值与自身否定的比较，另列双重否定。

~~~lean
∀ {T : Type} (r : T → T → Prop) (n : T → T) (c : T → T → T) (b : T), (∀ a, r a a) → (∀ a, r b a) → (∀ a d, r a d → r d a → a = d) → (∀ z a d, r z a → r z d → r z (c a d)) → (∀ a, c a (n a) = b) → (∀ a, n (n a) = a) → ∀ v, r v (n v) ∨ r (n v) v → v = b ∨ v = n b
~~~

**回译**　有最小元，比较自反、反对称，任一共同下界都在合取之下，矛盾落底，否定两次还原。任何与自己否定可比的值只能是底或底的否定。

**范围**　使用了合取为最大下界的一半条件。仅由否定反序未必取得双重否定。把底的否定读成顶还要相应解释。

### orderOnly

[《真、更真、最真》§3 A1、A2、A4、A6、A7 及 §6](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html>) · [正文第 55 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L55) · [Lean 第 457 行](../arguments/Weatherson.lean#L457)

> order inverting

颠倒比较的次序

改用原式 A4 双条件中从否定比较返回原比较的那一向，保留上下端点。

~~~lean
∀ {T : Type} (r : T → T → Prop) (n : T → T) (c : T → T → T) (b t : T), (∀ a, r a a) → (∀ a, r b a) → (∀ a, r a t) → (∀ a d, r a d → r d a → a = d) → (∀ z a d, r z a → r z d → r z (c a d)) → (∀ a, c a (n a) = b) → (∀ a d, r (n d) (n a) → r a d) → ∀ v, r v (n v) ∨ r (n v) v → v = b ∨ v = t
~~~

**回译**　若有底和顶，在自反、反对称、合取的最大性和矛盾落底条件下，再有从否定比较倒推原比较的规则，每个与自身否定可比的值必在两端。

**范围**　用相等表示同真程度，假定已把等价者并在一起。证明只需原式半个方向，未用 A5。

### domain

[《作为不确定性的模糊性》§2，定义域疑难](<https://brian.weatherson.org/quarto/posts/vai/vagueness-as-indeterminacy.html>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L59) · [Lean 第 95 行](../arguments/Weatherson.lean#L95)

> a partial function

一个部分函数

两个候选解释可以把同一个输入送到不同的同类型输出。若是部分函数，两者也可能只差某处有无定义。

~~~lean
∃ f g : Bool → Option Bool, f ≠ g ∧ (∃ x, f x = some true ∧ g x = some true) ∧ ¬ Varies f g ∧ Varies f (fun _ => some false)
~~~

**回译**　有两个不同的部分函数，在一个输入同真，在所有共同有定义的输入都不分歧。把第二个换成恒假函数就会有分歧。

**范围**　只检验同类型输出是否有异。函数的现实指称是否未定另需说明。

## 磁铁的形状与磁场方向

### threeMagnets

[《不对称磁铁问题》§3 三块磁铁，对读 §6](<https://brian.weatherson.org/quarto/posts/tamp/the-asymmetric-magnets-problem.html#the-asymmetric-magnets-problem>) · [正文第 67 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L67) · [Lean 第 601 行](../arguments/Weatherson.lean#L601)

> one sharp end

一头削尖

真记朝右，第一项是北极方向，第二项是尖端方向。C 的北极在左侧平端。

~~~lean
cosineSign true true = 1 ∧ cosineSign false false = 1 ∧ cosineSign false true = -1
~~~

**回译**　甲乙各得一，丙得负一。单看北极同在左边的乙丙，会把随形状变化的关系漏掉。

**范围**　余弦不同足以否决保持该量的同构。余弦相同尚未给出全部同构。

### magnets

[《不对称磁铁问题》§6，页 12，夹角余弦](<https://brian.weatherson.org/quarto/posts/tamp/The%20Asymmetric%20Magnets%20Problem.pdf#page=12>) · [正文第 67 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L67) · [Lean 第 596 行](../arguments/Weatherson.lean#L596)

> cosine

余弦

在一条轴上取磁场方向与从平端到尖端的方向，复核旋转前后有何不变量。

~~~lean
∀ a b c d : Bool, cosineSign a b = cosineSign c d ↔ (a = c ∧ b = d) ∨ (a = !c ∧ b = !d)
~~~

**回译**　两磁铁的方向余弦相等，当且仅当两个方向都保持，或两个方向一同反转。

**范围**　只考察平行或反平行，且指定哪个部分对应哪个部分。一般空间同构还需其他量。

## 从取啤酒到撤离曼哈顿下城

### tooThin

[《自然性在刘易斯意义理论中的作用》§§6–7，听者的行动](<https://brian.weatherson.org/quarto/posts/naturalness/the-role-of-naturalness-in-lewiss-theory-of-meaning.html#what-is-the-use-of-a-predicate>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L77) · [Lean 第 609 行](../arguments/Weatherson.lean#L609)

> observable state

可观察的状态

将论证条件化。两个解释在表面使用和给定自然性指标上打平，关于听者行动得到的说明不同。

~~~lean
∀ {I X Y Z : Type} (u : I → X) (n : I → Y) (r : I → Z) (a b : I), u a = u b → n a = n b → r a ≠ r b → ¬ Factors (fun t => (u t,n t)) r
~~~

**回译**　若两种解释 a 和 b 的 u、n 两项分别相同，r 项却不同，就不能保证任意两种解释只要前两项分别相同，r 项也相同。

**范围**　没有证明实际两种语言在一切自然性尺度下同分。自然性的作用位置仍是解释争点。

### throughUse

[《自然性在刘易斯意义理论中的作用》§7 末，较丰富的使用](<https://brian.weatherson.org/quarto/posts/naturalness/the-role-of-naturalness-in-lewiss-theory-of-meaning.html#what-is-the-use-of-a-predicate>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L77) · [Lean 第 615 行](../arguments/Weatherson.lean#L615)

> management of belief

信念的调整

若把说听双方的心态及其变化算进使用，所用语言相同已能保证这些心态相同。

~~~lean
∀ {I X Y Z : Type} (m : I → X) (u : I → Y) (s : I → Z), Factors u m → Factors (fun t => (u t,m t)) s → Factors u s
~~~

**回译**　若使用相同保证心态相同，且两者合在一起足以固定意义，那么使用相同已足以固定意义。

**范围**　这里只消去重复输入。心态怎样随自然性而定、实际释义工作可先固定哪些资料，另待说明。

## 故事续写中的量词与否定

### morePeople

[《亨伯斯通论可能性框架》§3，两人故事、“我们”与关系 I(x,@)](<https://brian.weatherson.org/quarto/posts/possibility-frames/HoPF.html#sec-quant>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L81) · [Lean 第 585 行](../arguments/Weatherson.lean#L585)

> one of us

我们中的一员

作者用墨丘西奥考查量词范围。下文先谈“我们”，再用 @ 指原先的可能情形。这里用 d s 限定在原来那段故事里出场的人。

~~~lean
∀ {W X : Type} (d : W → X → Prop) (s t : W) (r j m : X), (∀ z, d s z → z = r ∨ z = j) → d t m → (m ≠ r ∧ m ≠ j) → (¬∀ z, d t z → z = r ∨ z = j) ∧ (∀ z, d t z → d s z → z = r ∨ z = j)
~~~

**回译**　新故事中多了不同于两人的第三者，因此“这里只有那两人”不再成立。限到原来那一群，仍无人超出二人。

**范围**　前提只给原范围的上界，未断言两人必在，也未定义模态量词或证明必然存在论。

### win

[《登普斯特–谢弗函数的新用途》§1，R-Win 与图 1](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 85 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L85) · [Lean 第 501 行](../arguments/Weatherson.lean#L501)

> R-Win

可达关系满足的交替条件

作者对可达关系和细化次序作的限制。图中虚线加自反，实线按箭头逐条录入。

~~~lean
∀ x y, tells x y ↔ ∀ z, extStory y z → ∃ s, extStory x s ∧ ∀ t, extStory s t → ∃ v, extStory z v ∧ tells t v
~~~

**回译**　x 可达 y 恰好当，对 y 的每次细化，都能细化 x，使此后每个进一步细化点都可达那次 y 的细化的某个后续点。

**范围**　六点上的穷举。末项的见证依赖前面各步，不能把它先固定。

### wedding

[《登普斯特–谢弗函数的新用途》§§1–2，图 1 与孙辈例](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L87) · [Lean 第 511 行](../arguments/Weatherson.lean#L511)

> have grandchildren

有孙辈

令 p 仅在 y₂ 成立。辨别故事中有、故事中没有、对故事中有作外否定，再检查两种析取。

~~~lean
(¬Necess kin Scene.x1 ∧ ¬Necess (unsettledNot kin) Scene.x1 ∧ ¬unsettledNot (Necess kin) Scene.x1) ∧ eitherWay (Necess kin) (Necess (unsettledNot kin)) Scene.x1 ∧ eitherWay (Necess kin) (unsettledNot (Necess kin)) Scene.x1
~~~

**回译**　在 x₁，「故事里 p」「故事里非 p」「并非故事里 p」各自都未成立。把第一句分别同第二句、第三句作框架内的析取，两项析取在 x₁ 都成立。

**范围**　这里的元语言“未成立”不能直接移进框架，当作在该点满足对象语言否定。

### nonUnique

[《登普斯特–谢弗函数的新用途》§1，图 1，式（13）下](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L87) · [Lean 第 516 行](../arguments/Weatherson.lean#L516)

> without being functional

无须让可达点唯一

作者解释框架为何能使一项通常同单值性相连的式子有效。此处直接在图上证明。

~~~lean
(∃ a b, tells Scene.x1 a ∧ tells Scene.x1 b ∧ a ≠ b) ∧ ∀ f s, eitherWay (Necess f) (Necess (unsettledNot f)) s
~~~

**回译**　x₁ 至少有两个不同的可达点，然而对于每种赋值和每一点，“故事中 p 或故事中非 p”的细化式析取都成立。

**范围**　这里甚至不要求 p 的赋值持续，原因在于图里总能细化到出边至多一条且终点无真后继的点。换图得重证。

### toWhich

[霍利迪《可能性框架与模态逻辑的力迫》例 6.26，印页 229 第二点。对读韦瑟森《登普斯特–谢弗函数的新用途》§1 式（13）](<https://ojs.victoria.ac.nz/ajl/article/download/5680/9707#page=186>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L89) · [Lean 第 498 行](../arguments/Weatherson.lean#L498)

> Familiar Axioms

熟悉的公理

霍利迪从细化后的点沿可达关系找 z。韦瑟森网页这一处改印了序关系。两式的其他量词均照录到图 1。

~~~lean
clause13 tells ∧ ¬ clause13 (fun a z => extStory z a)
~~~

**回译**　在图中，每条 x 到 y 的实线都允许先细化 x，使该细化点实线所达的每个 z 各与 y 有共同细化。改成取该点的所有前身就失败。

**范围**　只判断该框架。未形式化霍利迪的一般对应定理，也无法从符号不符确定其成因。

### casesAt

[《登普斯特–谢弗函数的新用途》§1，析取消去](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L91) · [Lean 第 571 行](../arguments/Weatherson.lean#L571)

> disjunction elimination

析取消去

把三组前提各自的同时成立记为 g、d、f。先在当前点使用 f，再把另两组带到细化点。

~~~lean
∀ {X : Type} (r : X → X → Prop) (g d f a b c : X → Prop), (∀ s t u, r s t → r t u → r s u) → (∀ s t, g s → r s t → g t) → (∀ s t, d s → r s t → d t) → (∀ s, (∀ t, r s t → ∃ u, r t u ∧ c u) → c s) → (∀ s, g s → a s → c s) → (∀ s, d s → b s → c s) → (∀ s, f s → Through r a b s) → ∀ s, g s → d s → f s → c s
~~~

**回译**　在传递的细化关系下，前两组前提持续且结论可由稠密成立收回。若两边各能导出结论，第三组能导出细化式析取，则三组同真处结论成立。

**范围**　将原文反证改成直接使用结论的可细化条件，省去第三组的持续性。没有诉诸“析取真处必有某支真”。

## 预报损失中未定情形的权重

### twoScores

[《登普斯特–谢弗函数的新用途》§2，三分之一和二分之一](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L97) · [Lean 第 537 行](../arguments/Weatherson.lean#L537)

> more accurate

较为准确

韦瑟森逐问按是否成立来比较。这里选平方损失，用同一把尺比较两个各报二分之一和两个各报三分之一的预报。预报与目标都乘六。

~~~lean
(∀ t, SquareLoss 6 3 3 (some t) = 18 ∧ SquareLoss 6 2 2 (some t) = 20) ∧ SquareLoss 6 3 3 none = 18 ∧ SquareLoss 6 2 2 none = 8
~~~

**回译**　有确定结果的两点，均分的损失为十八，各给三分之一的损失为二十。两句都未成立的点，前一损失仍为十八，后一损失降至八。

**范围**　损失越小越好。第三个点的理想报告是两个零。若评分只在有确定结果处进行，就得不到这次次序反转。

### threeScores

[《登普斯特–谢弗函数的新用途》§4，可能的完全准确预测的加权平均](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L97) · [Lean 第 542 行](../arguments/Weatherson.lean#L542)

> weighted average

加权平均

用平方损失重算等权三点。取三倍 u 作共同分母，a、b 分别作两项预报的分子。

~~~lean
∀ u x y : Int, let sum := fun a b => SquareLoss (3*u) a b none + SquareLoss (3*u) a b (some true) + SquareLoss (3*u) a b (some false); sum x y = sum u u + 3*((x-u)*(x-u)+(y-u)*(y-u))
~~~

**回译**　任取整数 u、x、y。用 3u 作共同尺度，分别取 x、y 作两个预报的分子。三个等权点的总损失等于两分子都取 u 时的总损失，加上 x 与 u、y 与 u 两项差的平方和的三倍。

**范围**　代数式对任意整数成立。读作预测时要取 u 为正，预测在单位区间里。推广到各类评分须添条件。

### avoidDominance

[《登普斯特–谢弗函数的新用途》§4，弱支配定义](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L97) · [Lean 第 551 行](../arguments/Weatherson.lean#L551)

> weakly dominated

受到弱支配

沿用上项的平方损失，三点等权的平均落在两个报告各为三分之一处。

~~~lean
∀ n x y : Int, (∀ i, SquareLoss (3*n) x y i ≤ SquareLoss (3*n) n n i) → ¬∃ j, SquareLoss (3*n) x y j < SquareLoss (3*n) n n j
~~~

**回译**　若另一对预测的损失在三点都不高于原预测，就没有一点更低。

**范围**　给共同分母即可涵盖有理数。没有另证任意实数、任意有限报告列和所有严格适当可加评分规则的定理。

## 条件句中的假定、背景信息与评估语境

### conditional

[《条件句与索引式相对主义》§2，简化的认识论分析](<https://brian.weatherson.org/quarto/posts/cair/conditionals-and-indexical-relativism.html>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L105) · [Lean 第 123 行](../arguments/Weatherson.lean#L123)

> a priori entail

先天地蕴涵

把信息解释成尚未排除的情形，在其间逐点核对前件与后件。

~~~lean
∀ {W : Type} (I J A B : W → Prop), (∀ w, J w → I w) → (Under I A B → Under J A B) ∧ (Under J A B → (¬Under I A B ↔ ∃ w, I w ∧ ¬J w ∧ A w ∧ ¬B w))
~~~

**回译**　增加信息只删情形，原有的逐点蕴涵得以保持。新蕴涵成立时，旧蕴涵失败恰因删去的情形中有前真后不真的一项。

**范围**　这里将一种先天蕴涵的候选解释固定为经典逐点语义。未决定谁提供信息，也不能由单调性推出相对主义。

## 测量误差给有证成的真信念带来的反例

### balance

[《余量与误差》§1，830 与 832](<https://brian.weatherson.org/quarto/posts/mae/margins-and-errors.html>) · [正文第 115 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L115) · [Lean 第 168 行](../arguments/Weatherson.lean#L168)

> The reading is 832

读数是 832

明列基于仪器所得知识的上限和据读数相信的证成。保留一个使该知识归属失败的数值。

~~~lean
∀ K J : (Int → Prop) → Prop, (∀ p, K p → ∀ v, Band 830 10 v → p v) → J (Band 832 10) → J (Band 832 10) ∧ Band 832 10 830 ∧ ¬ K (Band 832 10) ∧ Band 830 10 821 ∧ ¬ Band 832 10 821
~~~

**回译**　若所知须在 820 至 840 的每一点都真，且 822 至 842 这一判断有证成，则该判断在 830 为真、有证成，却没有被知道。821 区分了两段范围。

**范围**　还要当事人实际相信这个判断才能成其为有证成的真信念。不能将知识上限移到独立证据更强的情形。

### inclusion

[《余量与误差》§1，理想读数与偏读](<https://brian.weatherson.org/quarto/posts/mae/margins-and-errors.html>) · [正文第 115 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L115) · [Lean 第 157 行](../arguments/Weatherson.lean#L157)

> an optimal measurement

一次最优测量

用同宽闭区间表示两次测量分别留下的可能值。

~~~lean
∀ v a m : Int, 0 ≤ m → ((∀ x, Band v m x → Band a m x) ↔ a = v)
~~~

**回译**　给定非负余量，以真值为中心的每一个可能值都落在读数区间内，恰在读数等于真值时。

**范围**　须允许取两端点。若另有背景知识截断区间，或两次余量不同，包含关系须另算。

## 记忆保存的根据和回忆中的印象

### twoTravellers

[《记忆、信念与时间》§§3–4，休、萨蒂和乔](<https://brian.weatherson.org/quarto/posts/mbt/memory-belief-and-time.html#iteratedshangrila>) · [正文第 127 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L127) · [Lean 第 630 行](../arguments/Weatherson.lean#L630)

> defeasibility conditions

足以撤销传递的条件

取休确实走山路的情形。乔的记忆被替换，休有直接理由怀疑记忆，萨蒂两者都没有。

~~~lean
recalled Route.sati ∧ recalled Route.joe ∧ recalled Route.hugh ∧ retained Route.sati ∧ ¬retained Route.joe ∧ ¬retained Route.hugh ∧ ¬Factors recalled retained
~~~

**回译**　三人都仿佛记得走山路，只有萨蒂在给定条件下保有这条根据。现有的这一种印象不能单独决定传递。

**范围**　只编码一个共同的表象。三人全部当前证据是否一样、哪些变化足够切近，不能由三个人名的取值证明。

### screening

[《记忆、信念与时间》§7，金姆先后形成的两个判断](<https://brian.weatherson.org/quarto/posts/mbt/memory-belief-and-time.html>) · [正文第 127 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L127) · [Lean 第 640 行](../arguments/Weatherson.lean#L640)

> evidence screens judgment

证据遮断判断本身的额外作用

作者替只考察当前情形的论者提出反应。假设一旦原根据给定，另算作过的判断不改变证成程度。

~~~lean
∀ {X J Y : Type} (w : X → J → Y), (∀ e i k, w e i = w e k) → ∀ a b i k, w a i ≠ w b k → a ≠ b ∧ ∀ j, w a j ≠ w b j
~~~

**回译**　若两项原有证成不同，遮断条件保证根据有别。把判断记录改成相同，两项证成仍不同。

**范围**　假定相关证据都在，且遮断跨时有效。这使一个反例变弱，没有证明一切合理记忆都可只用现在的情况解释。

## 智力技能、意愿和赖尔式倒退

### regress

[《智力技能与赖尔式倒退》§1，意愿的形成](<https://brian.weatherson.org/quarto/posts/ryle-regress/ryle-regress.html>) · [正文第 131 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L131) · [Lean 第 651 行](../arguments/Weatherson.lean#L651)

> forming a volition

形成意愿

加一条足够强的先后要求，形成意愿的步骤都排在其所针对的活动之前，次序用自然数标记。

~~~lean
∀ {A : Type} (p : A → Prop) (v : A → A → Prop) (n : A → Nat), (∀ a b, v b a → n b < n a) → (∀ a b, v b a → p b) → (∃ a, p a) → ¬∀ a, p a → ∃ b, v b a
~~~

**回译**　给行动编上自然数号，凡由先行意愿发动的行动，形成这项意愿的行动编号严格较小，且本身可评价。若至少有一项行动可评价，就不能让每项可评价行动都由先行意愿发动。

**范围**　自然数标记是此处明加的限制。原文留意倒退何时才有害，也没有把这一读法断为赖尔本人的意图。

### modelling

[《智力技能与赖尔式倒退》§3，经济学试题](<https://brian.weatherson.org/quarto/posts/ryle-regress/ryle-regress.html#fourobjections>) · [正文第 133 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L133) · [Lean 第 668 行](../arguments/Weatherson.lean#L668)

> knowledge of relevance

知道该模型切题

按作者倾向接受的案例判断，瑞秋和罗斯都显出选模型的本领，只有前者知道这个模型切题。

~~~lean
∀ {A : Type} (s k : A → Prop) (r t : A), (s r ∧ s t) → (k r ∧ ¬k t) → ¬(∀ x, s x → k x) ∧ ∃ i j, s i ∧ s j ∧ k i ∧ ¬k j
~~~

**回译**　若瑞秋和罗斯都显出选模型的本领，瑞秋知道所选模型切题，罗斯却不知道，那么有本领不保证具有这项知识。同有本领的两人可以在这一知识上分开。

**范围**　罗斯的真信念算不算知道正可争论。没有排除其他命题知识帮助他选模型，也没有断言所有“知道怎样”句的语义。

## 规范外在论对行为和信念的评价

### particular

[伊丽莎白致笛卡尔，1645 年 8 月 16 日。参《规范外在论》§1.8](<https://fr.wikisource.org/wiki/Correspondance_avec_%C3%89lisabeth/%C3%89lisabeth_%C3%A0_Descartes_-_La_Haye,_16_ao%C3%BBt_1645>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L139) · [Lean 第 179 行](../arguments/Weatherson.lean#L179)

> chaque faute particuliere

每一件具体过错

公主的后悔指向一件件具体过错。能逐件指出避免办法，仍可能无法避开全部过错。

~~~lean
∃ avoid : Bool → Bool → Prop, (∀ f, ∃ a, avoid a f) ∧ ¬ ∃ a, ∀ f, avoid a f
~~~

**回译**　可以让每件过错各有一种避免办法，却没有一种办法避开全部过错。

**范围**　只排除一种从各别到合并的读法。没有替公主断定全部过错不可能同时避免，也没有将后人的学说归给她。

### hamburger

[《规范外在论》§§5.6–5.8，进食与无知](<https://brian.weatherson.org/ne/blame.html>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L143) · [Lean 第 189 行](../arguments/Weatherson.lean#L189)

> a hamburger

一个汉堡

原例的食客即便知道吃肉有错也会照吃。这里另配一位若知道便会改吃别物的食客，比较两人在无知时的表现。

~~~lean
∃ f g : Bool → Bool, f false = true ∧ f false = g false ∧ Sensitive f ∧ ¬ Sensitive g ∧ ¬ ∃ r : Bool → Prop, ∀ h, Sensitive h ↔ r (h false)
~~~

**回译**　有两人在无知时都会吃，一人在知道后改变，一人不改。只凭无知时的反应，不存在能恰好识别这种差别的准则。

**范围**　反应表还没有给出无知在实际行动中所起的作用，尤其没有给出责备或免责的充分条件。

## 关于判断力的证据、预报修正与分歧

### newEvidence

[《规范外在论》§7.2，Change Evidentialism](<https://brian.weatherson.org/ne/level.html>) · [正文第 147 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L147) · [Lean 第 206 行](../arguments/Weatherson.lean#L206)

> unless their evidence

除非其证据有所变化

原先态度合理且后来有义务改变时，针对同一命题的相关证据须变动。

~~~lean
∀ {T E : Type} (G : T → Prop) (D : T → T → Prop) (S : T → E → Prop), Change G D S → ∀ a b, G a → D a b → (∀ e, S b e → S a e) → ∃ e, S a e ∧ ¬ S b e
~~~

**回译**　若接受此原则，原态度合理，如今必须修正，又未增加相关材料，就至少失去过一项原有材料。

**范围**　证据按所含项目记录。若支持分量变化也算变化，项目须包括有关分量。没有从证据变动推出修正义务。

### tigers

[《规范外在论》§11.5，阿里埃拉的预测](<https://brian.weatherson.org/ne/screening.html>) · [正文第 153 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L153) · [Lean 第 222 行](../arguments/Weatherson.lean#L222)

> a settled prediction

定下来的预测

例中老虎队恰打 162 场。阿里埃拉先估会赢 76 场。若她每次定下预测都因以往平均少估一场而再往上加一场，就会反复改报。

~~~lean
∀ n, update n = 76+n ∧ (update n ≤ 162 ↔ n < 87) ∧ update n ≠ update (n+1)
~~~

**回译**　从 76 开始，第 n 次上调后是 76 加 n。合乎 162 场上限恰在 n 小于 87 时，且没有一步与下一步相同。

**范围**　平均低估一场不等于每次都少估一场。反推只针对反复用同一条修正指令，不证明最初的预测正确。

### jelly

[《规范外在论》§§12.6.2、12.7，糖豆罐](<https://brian.weatherson.org/ne/disagreement.html>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L155) · [Lean 第 241 行](../arguments/Weatherson.lean#L241)

> the peak

峰值处

拿对称的两份三点权重代替书里的两条分布，比较各自众数和平均后的众数。

~~~lean
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b < m+m)
~~~

**回译**　三点权重严格递减，另一份次序颠倒，两端各是其中一份的独峰。两份等权相加后，中点独占最高，恰在两端之和小于中值两倍时。

**范围**　两份总量相等，相加与取平均保留同样的比较次序。没有验证连续正态密度，也没有把各人判断的分量定为总应相同。

**编者另设的条件检验**　把中点不低于两端读成中点是唯一的峰。

~~~lean
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b ≤ m+m)
~~~

[反例与反证](../arguments/Weatherson.lean#L838)　两表取三、二、一与一、二、三，相加后每项都是四。

## 阿妮莎的红蓝游戏和条件答复

### units

[《答评论者》2026 年稿 §2.1，星号式](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L179) · [Lean 第 336 行](../arguments/Weatherson.lean#L336)

> two (salient) options

两个切题的选项

在效用决定选择的两项局面里，用正反情形的权重交叉相乘比较预期差。

~~~lean
∀ u d g l k : Nat, 0 < k → (Prefers u d (g*k) (l*k) ↔ Prefers u d g l)
~~~

**回译**　得、失同乘一个正整数，严格有利的比较不变。

**范围**　以自然数表示权重与效用差的比例。将原分式交叉相乘时须分母为正，零分母另按乘积解释。

### exposure

[《答评论者》§2.1，得失比例](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L179) · [Lean 第 342 行](../arguments/Weatherson.lean#L342)

> how much one might lose

可能损失多少

固定真、假两种情形的权重与有利时的收益，单改不利时损失。以整数为单位。

~~~lean
∀ u d g : Nat, 0 < d → 0 < u*g → Prefers u d g 0 ∧ ∃ b, (∀ l, b ≤ l → ¬ Prefers u d g l) ∧ ∀ l, l < b → Prefers u d g l
~~~

**回译**　失败有正权重，加权收益也为正，零损失时严格有利，且存在首个临界值。从该值起不再严格有利，所有较小损失都严格有利。

**范围**　平手列入未严格占优的一边。这里比较行动的净收益，未由数字大小直接判定知识。

## 校秤的程序和复查的义务

### roles

[《答评论者》§1.1，手电、档案与同事](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 195 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L195) · [Lean 第 383 行](../arguments/Weatherson.lean#L383)

> checking and finding out

核查与查明

查手电、翻档案、应同事之请核实系主任在场，三件事都允许进行。KS 规定可用的前提，KP 规定可查明的目标。

~~~lean
KS findOut mayStart ∧ ¬ KS checkAgain mayStart ∧ KP findOut ∧ ¬ KP checkAgain ∧ (∃ a, findOut a ∧ checkAgain a) ∧ (∃ a, findOut a ∧ ¬checkAgain a) ∧ (∃ a, checkAgain a ∧ ¬findOut a) ∧ (∀ a, ∃ f, known a f ∧ relevant a f ∧ mayStart a f)
~~~

**回译**　查明允许从所有相关已知事实起步，所求还未知。核查两项全称条件都失败。两类活动有重合、各有独例，并且每项任务都有可取用的相关已知背景。

**范围**　手电承载两种用意。档案例把尚未指定的发现只记为未知目标。具体何种背景可以使用是本模型的赋值。

### separate

[《答评论者》§1.1，KS 与 KP](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 195 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L195) · [Lean 第 407 行](../arguments/Weatherson.lean#L407)

> makes sense to accept

这样接受有其道理

同样保留三项任务及当事人原来所知。改变前提的取用规则，便能分别检验它与探究目标的限制。

~~~lean
(KP findOut ∧ ¬ KS findOut (fun _ _ => False)) ∧ (¬KP checkAgain ∧ KS checkAgain (fun _ _ => True))
~~~

**回译**　若禁用一切前提，查明任务全都针对未知而 KS 失败。若放行一切前提，核查可以针对已知且 KS 成立。

**范围**　分别展示 KP 不足以推出 KS 和 KS 不足以推出 KP。刻意改动前提规则，只检验逻辑强度。

## 停掷规则与带误差信号的临界值

### runs

[《知识与人的关切》§8.2 页 201，投掷规则](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=210>) · [正文第 201 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L201) · [Lean 第 286 行](../arguments/Weatherson.lean#L286)

> lands heads twice

出现两次正面

预先想定长度 n 的整段结果。递推统计尚可继续掷的前缀，分别以第一次和第二次正面为停止目标。

~~~lean
∀ n : Nat, stillOpen n 1 = 1 ∧ stillOpen n 2 = n+1
~~~

**回译**　还没出第一次正面的长度 n 前缀有一种，还没出第二次的有 n 加一种。

**范围**　前缀按首投分解。计数本身未用概率假设，只有独立公平时才可将这些前缀看作等权。

### actualToss

[《知识与人的关切》§8.5.1 页 215，回述页 201 的例子](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>) · [正文第 201 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L201) · [Lean 第 295 行](../arguments/Weatherson.lean#L295)

> after the second

第二次以后

第 201 页规定累计两次正面即停，C 说首掷后再有正面。第 215 页另提第二掷后再有正面。这里沿用同一停掷规则，数哪些前缀还能继续。

~~~lean
∀ n, (∀ k, stillOpen 2 2 = 3 ∧ stillOpen (k+2) 2 < 2^(k+2)) ∧ (stillOpen n 2 = 2^n ↔ n ≤ 1)
~~~

**回译**　两投后只余三种可继续的前缀。每个至少两投的长度都有停下的情形，所有前缀都能继续仅在长度为零或一时成立。

**范围**　所数的是还能投下一次。以后还投出正面另须该投掷序列确有正面。上界已足以检验原句的概率一断言。

### cutoff

[《知识与人的关切》§9.4.2 页 231，收益上界](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L205) · [Lean 第 319 行](../arguments/Weatherson.lean#L319)

> the upper bound

上界

按书给的半宽四分之一和低于阈值才配合的规则，先截取有利区间。数值同乘 4k。

~~~lean
∀ k x y : Int, 0 < k → 8*k ≤ y → y ≤ 17*k → (x < offered k x y ↔ 9*x < 8*k + 8*y) ∧ (x = offered k x y ↔ 9*x = 8*k + 8*y) ∧ (offered k x y < x ↔ 8*k + 8*y < 9*x)
~~~

**回译**　取正整数 k，每单位 4k 格。旧上界 y 在第 8k 至第 17k 格，含两端，按原单位即二至四又四分之一。任给整数格点 x，安全所得 x 低于、等于或高于配合的预期所得上界，分别等价于 9x 低于、等于或高于 8k 加 8y。

**范围**　这里的 x、y 都已缩放。另从均匀区间的长度比例计算收益，不沿用印本中间式。没有形式化连续概率和博弈的全套假定。

### moveTowardTwo

[《知识与人的关切》§9.4.2 页 231，下一轮上界](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L205) · [Lean 第 326 行](../arguments/Weatherson.lean#L326)

> lower still

进一步下降

在同一信号模型中检查恰好无差别的位置，用离二的差给出缩小倍数。

~~~lean
∀ k x y : Int, 0 < k → 8*k < y → y ≤ 17*k → x = offered k x y → 8*k < x ∧ x < y ∧ 9*(x-8*k) = 8*(y-8*k)
~~~

**回译**　k 为正整数，每单位分成 4k 格，二对应第 8k 格。旧上界 y 高于 8k 且至多为 17k 格。若格点 x 恰好无差别，x 严格落在 8k 与 y 之间，x 离 8k 的格数为 y 离 8k 的格数的九分之八。

**范围**　给定分母时没有保证存在这样的格点。有限步排除每个特定候选还须接上迭代论证。

## 《哲学期刊史》的文章选取与主题模型

### vocabulary

[《哲学期刊史》§1.8 表 1.6](<https://public.websites.umich.edu/weath/lda/the-output.html>) · [正文第 223 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L223) · [Lean 第 259 行](../arguments/Weatherson.lean#L259)

> weighted means

加权平均

主题词分布按文章的主题权重混合，给出模型对整篇文章词频的预测。这里用两篇文章考察从词频倒推主题的限度。

~~~lean
∃ p q r s : Bool → Nat, p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ (∀ x, weighted p q 3 1 x = weighted r s 4 0 x) ∧ (∀ x, weighted p q 1 3 x = weighted r s 0 4 x) ∧ (∀ f, f = p ∨ f = q ∨ f = r ∨ f = s → f true + f false = 4)
~~~

**回译**　对于两个词，可以有主题 p、q、r、s，各词计数为自然数，各主题的两个计数之和都是四。p 与 q 有别，r 与 s 有别，且 p 既非 r 也非 s。逐词加权时，p、q 按三比一和一比三所得的数，分别等于 r、s 按四比零和零比四所得的数。

**范围**　权重同样合计为四，略去共同分母。只谈重建公式，未比较文中实际拟合程序的先验、似然或样本外效果。

## 两位姑妈对彼得行动的评价

### peter

[《为欲望即信念说回应反驳》§2 表 1，两位姑妈](<https://brian.weatherson.org/quarto/posts/aadab/aadab.html>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L229) · [Lean 第 675 行](../arguments/Weatherson.lean#L675)

> Auntie’s credence

姑妈的相信程度

两种选择与两种道德判断交叉，四格按百分数记。E 在行动行内条件化，C 换行而保留道德列。

~~~lean
56 + 14 = 70 ∧ 3 + 27 = 30 ∧ 56*10 = 8*70 ∧ 27*10 = 9*30 ∧ 56*30 < 27*70 ∧ 56 + 3 = 59 ∧ 14 + 27 = 41 ∧ 59 > 41
~~~

**回译**　做时做对占八成，不做时不做对占九成。按道德列合计，做是对的占五成九，不做是对的占四成一。两比较反向。

**范围**　假设正好一项是对的。C 的移置办法额外保持道德事实，四格本身不规定应怎样移置。

### secondGame

[《为欲望即信念说回应反驳》§4 表 2，第二次选择](<https://brian.weatherson.org/quarto/posts/aadab/aadab.html#sec-auntie-c>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L231) · [Lean 第 680 行](../arguments/Weatherson.lean#L680)

> second choice

第二次选择

取正总权重固定左右列，再与向上预示左、向下预示右的极端消息比较。

~~~lean
∀ u d : Nat, 0 < u+d → 3*u < 5*u + d ∧ (3:Nat) > 1
~~~

**回译**　同一列分布下向下的加权总值较大，若只比较上左和下右，三又大于一。

**范围**　原文说行动能给出很好的证据。后半用了完全预示作极限情形，未把可靠程度定作作者的经验假设。

## 对称博弈中的预期与信念的唯一性

### chicken

[《认识论宽容论与对称博弈》§2 表 1，迎面行车](<https://brian.weatherson.org/quarto/posts/symmetric-permissivism/permissivism-and-symmetric-games.html>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L235) · [Lean 第 689 行](../arguments/Weatherson.lean#L689)

> indifferent

两项同样可取

用 s、t 记转向和直行的权重。双方相同且有正权重的行动都须为最优回应。

~~~lean
∀ s t : Int, 0 ≤ s → 0 ≤ t → 0 < s+t → (Mutual s t ↔ s = 99*t)
~~~

**回译**　设转向和直行的权重是非负整数且和为正。两方按同一权重分配，所有权重为正的行动都是对这份分配的最优回应，当且仅当转向的权重等于直行的九十九倍。

**范围**　把从共有知识与理性态度唯一性到对称最优回应的步骤留在文字里。一次行动的合理预测是否必须对称正有争议。

### oneShot

[《认识论宽容论与对称博弈》§2，转向概率](<https://brian.weatherson.org/quarto/posts/symmetric-permissivism/permissivism-and-symmetric-games.html>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L235) · [Lean 第 694 行](../arguments/Weatherson.lean#L694)

> one-shot

只玩一次的

将双方同用的权重归一到一百，直接验算纯策略的两个端点和内部值。

~~~lean
∀ s : Int, (Mutual s (100-s) ∧ 0 ≤ s ∧ s ≤ 100) ↔ s = 99
~~~

**回译**　在整数百分数里，恰好转向九十九、直行一满足对称的最优回应条件。

**范围**　接受此均衡的计算，仍可拒绝把它当作在场者唯一合理的预期。

## 完全采信各方报告与合并后的概率

### mix

[《服从与无限框架》§1，得知两项报告以后](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-gallow>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L243) · [Lean 第 707 行](../arguments/Weatherson.lean#L707)

> strictly between

严格居间

按正文讨论分歧的用法，限两份报告不同时检验严格居间。另需两种角色分配的后验权重都为正。

~~~lean
∀ a b i j : Nat, a < b → 0 < i → 0 < j → (i+j)*a < i*a+j*b ∧ i*a+j*b < (i+j)*b
~~~

**回译**　在共同尺度上，正权重平均严格大于小的报告而小于大的报告。

**范围**　先把分母乘过来。单凭居间还不能满足分别给定每人报告时都完全采信的要求。

### sameFactor

[《服从与无限框架》§1，页 4，两个联合密度](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=4>) · [正文第 245 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L245) · [Lean 第 701 行](../arguments/Weatherson.lean#L701)

> density

密度

核算改用两个报告作坐标时出现的共同因子。设两项原权重为 a 和 b。

~~~lean
∀ k a b : Nat, 0 < k → (k*a)*(a+b) = a*(k*a + k*b) ∧ (k*a < k*b ↔ a < b)
~~~

**回译**　两权重同乘正数，第一项所占份额的交叉乘积相等，大小次序不变。

**范围**　这里只核算整数比例。解释份额要求两项不都为零。求正态密度和换元的微分步骤写在正文。

## 实验提供的证据与依建议行动的实际收益

### lessEvidence

[《服从与无限框架》§2，页 9，三点上的两次实验](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 249 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L249) · [Lean 第 742 行](../arguments/Weatherson.lean#L742)

> expected return

期望收益

三态等重，按本态留下的候选对赌注求和，正就下注，否则拿零，再按实际所在点收钱。

~~~lean
(outcome State.one + outcome State.two + outcome State.three = 3*2) ∧ (takeBet fine State.one + takeBet fine State.two + takeBet fine State.three = 3*3) ∧ (takeBet coarse State.one + takeBet coarse State.two + takeBet coarse State.three = 3*4)
~~~

**回译**　事先总下注、按较细实验下注、按较粗实验下注，三点的总收入依次是六、九、十二。等重期望依次是二、三、四。

**范围**　候选中的条件和用于选行动，实际收入另取本态的结果。较粗实验在本例也没有把三点分成互不交叠的格子。

### threeStates

[《服从与无限框架》§2，页 8–9，传递性与三点例](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 251 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L251) · [Lean 第 729 行](../arguments/Weatherson.lean#L729)

> more refined experiments

区分更细的实验

按原表枚举两项证据关系，再对照正文规定的集合包含方向。

~~~lean
(∀ w v, fine w v → coarse w v) ∧ (∀ w v z, fine w v → fine v z → fine w z) ∧ (∀ w v z, coarse w v → coarse v z → coarse w z) ∧ ¬(∀ w v z, fine w v → fine w z → fine v z) ∧ ¬(∀ w v z, coarse w v → coarse w z → coarse v z)
~~~

**回译**　细实验逐点缩小候选范围。两种关系沿两步均可直达。若照印文倒过来要求在后点仍保有前点全部候选，两者各有反例。

**范围**　原表和原定义同时保留。不能只凭关系叫“传递”就认定表符合书面条件。

### endpoints

[《服从与无限框架》§2，页 9，连续区间例](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 253 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L253) · [Lean 第 755 行](../arguments/Weatherson.lean#L755)

> guaranteed return

确定可得的收益

作者说选零恒得零，印出的不等式却使它恒得负一。并排核算印文与复核者所提修读。

~~~lean
∀ n y : Int, 0 < y → y < n → asWritten n 0 y = -n ∧ asWritten n n y = n ∧ inverted n 0 y = 0 ∧ inverted n y y = -n
~~~

**回译**　把单位放大 n 倍。任取内点，印文下两端行动分别得负 n、正 n。交换比较的两项后，零行动得零，行动恰等于实情时得负 n。

**范围**　以有理点检验。这足以反驳原式“恒得零”，新式只是一种可恢复后文推理的改读。

### bestThreshold

[《服从与无限框架》§2，页 9–10，改读后验算](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 255 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L255) · [Lean 第 761 行](../arguments/Weatherson.lean#L761)

> higher than all

高过其余各项

在修读下，已知实情从 x 起往上均匀分布。把每项条件期望乘共同正分母后，用 numerator 表示。

~~~lean
∀ n x a : Int, 0 ≤ x → x < n → numerator n x a ≤ numerator n x x ∧ (numerator n x a = numerator n x x ↔ a = x)
~~~

**回译**　任取整数 n、x、a，0 ≤ x < n。分子按 a < x 时取 a(n−x)，其余取 a(n−a)−n(a−x)。行动 a 所得分子至多等于选 x 时的分子，且两者相等当且仅当 a = x。

**范围**　能比较有理数形式的阈值。均匀积分与连续统上每个单点的零测度没有在 Lean 里推导。

## 首次反面出现的时间与对实验的信任

### coinBet

[《服从与无限框架》§3，页 11，Coin 的固定赌注](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 259 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L259) · [Lean 第 781 行](../arguments/Weatherson.lean#L781)

> positive integer

正整数

第 11 页写固定赌注的期望为二分之一。永远正面取 F＝1，概率为零。对正整数 j，F 大于 j 的概率仍是 2⁻ʲ。

~~~lean
∀ j : Nat, tailReturn 0 j = 1 ∧ 2 * paid j (j+1) ≠ 2^j
~~~

**回译**　事前每项固定赌注的期望是一。要使期望为二分之一，胜时奖金的两倍应当等于 2ʲ，给定奖金不满足这条等式。

**范围**　正文以正整数编号，公式顺带允许零。若把奖金减半，文中的数值才可沿用。

### conditionalBet

[《服从与无限框架》§3，页 11，Coin 的条件收益](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 259 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L259) · [Lean 第 813 行](../arguments/Weatherson.lean#L813)

> flipped

抛掷

已知 F ≥ k+1。赌注 j 在 F > j 时付 2ʲ。依第 11 页，始终正面取 F＝1，因此 j 为正时，赢钱还要求最终出现反面。

~~~lean
∀ k j : Nat, tailReturn k j * (2^(max k j)) = (2^k)*(2^j)
~~~

**回译**　条件收益取 2ᵏ 与 2ʲ 中较小的一个，乘以 2 的 max(k,j) 次幂，得到 2ᵏ 与 2ʲ 的积。

**范围**　公平独立地抛掷时，前 max(k,j) 次全正而后面有反面的概率是 2 的 −max(k,j) 次幂。永远正面这一例外概率为零。这里只证相应的代数等式。

### coinRule

[《服从与无限框架》§3，页 11，Coin 的推荐策略](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 261 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L261) · [Lean 第 787 行](../arguments/Weatherson.lean#L787)

> recommended

获推荐

在 F＝k+1 处，实验只告知 F ≥ k+1，计算条件收益要把所有更迟出现反面的情形也包括进来。

~~~lean
∀ k : Nat, (∀ j, tailReturn k j ≤ tailReturn k (k+1)) ∧ paid (k+1) (k+1) = 0
~~~

**回译**　对每个自然数 k，在相应条件下任一赌注 j 的收益都不超过第 k+1 号赌注的条件收益。若停掷点恰是 k+1，第 k+1 号赌注实际支付零。

**范围**　并列最优也算推荐。这解释为何固定赌注的期望改正后，策略与赌注的优劣比较依然成立。

### prefixSum

[《服从与无限框架》§3，Bentham 的有限前段](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 263 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L263) · [Lean 第 797 行](../arguments/Weatherson.lean#L797)

> finite n

有限的 n

第 12 页改给首次反面出现的上界。将前 n 项的概率加权和乘 4ⁿ，得整数 Bₙ。增加一项时将旧和乘四，再加 2ⁿ⁺¹−1。

~~~lean
∀ n : Nat, 3*partialBentham n + 3*2^n = 2*4^n+1
~~~

**回译**　放大后的总和乘三，加上二的 n 次幂的三倍，等于四的 n 次幂的两倍加一。

**范围**　尚未除以头 n 项的总概率。不能拿有限的未归一化总和直接代替条件期望。

### bentham

[《服从与无限框架》§3，Bentham 的三分之二门槛](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 263 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L263) · [Lean 第 806 行](../arguments/Weatherson.lean#L806)

> only world

唯一的情形

始终正面在第 12 页改记为 F＝∞。每个有限上界留下一个有限前段。前 n+1 项的概率和与相应的加权和同乘 4ⁿ⁺¹，即可同三分之二作比较。

~~~lean
∀ n : Nat, 3*partialBentham (n+1) < 2*(4^(n+1)-2^(n+1))
~~~

**回译**　任一非空有限前段的条件期望严格低于三分之二。

**范围**　与门槛相等只在未给出任何有限上界时才有可能。无限和取极限的步骤由正文说明。

### zeroEvent

[《服从与无限框架》§3，Bentham 中永不出反面的情形](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 263 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L263) · [Lean 第 822 行](../arguments/Weatherson.lean#L822)

> probability 0

概率为零

永远正面这一点的概率为零。将条件均值乘事件概率来计算事件上积分，在这一点会丢失确定条件均值所需的信息。

~~~lean
∀ d : Nat, 0 < d → ∃ a b : Nat, a ≤ d ∧ b ≤ d ∧ (0:Nat)*a = 0 ∧ 0*b = 0 ∧ a ≠ b
~~~

**回译**　任取正分母，零乘分子等于零这一条件容许至少两个不同的单位区间内的值。

**范围**　只说明乘法等式不足。若条件化另规定单点按点值算，原文取零有了额外依据。

## 两两比较与整张菜单的选择资格

### exitAvailable

[《选择是二元的吗？》§15 表 5](<https://brian.weatherson.org/quarto/posts/binary-choice/binary-choice.html>) · [正文第 273 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L273) · [Lean 第 421 行](../arguments/Weatherson.lean#L421)

> Exit

退出

记录两种预测状态的非负整数权重。退出固定得一，上和下分别只在预测相应时得六和四。

~~~lean
∀ up down : Prop, ExitFits up down ↔ ¬ (up ∧ down)
~~~

**回译**　存在一组总量为正的权重使退出不比菜单上任何行动差，恰在上、下未同时供应时。

**范围**　权重可以逐菜单另取。这里只做期望收益检验。预测如何跟随实际选择、何时许可某组权重，仍属论证的另一步。

### unionMenu

[《选择是二元的吗？》关于 γ 的讨论和 §15](<https://brian.weatherson.org/quarto/posts/binary-choice/binary-choice.html>) · [正文第 273 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L273) · [Lean 第 436 行](../arguments/Weatherson.lean#L436)

> counterexample to γ

合并条件的反例

用一条固定的二元关系解释菜单中的选择资格，对照表 5。

~~~lean
∀ {X : Type} (R : X → X → Prop) (A B : X → Prop) (x : X), Binary R A x → Binary R B x → Binary R (fun y => A y ∨ B y) x
~~~

**回译**　若同一项属于两菜单，并在同一关系下分别不差于各自所有成员，它也属于并菜单且不差于其中每项。

**范围**　无须关系完备或传递。若关系本身随菜单或选择变，不能照搬这一步。

### score

[《猜中较不可能的答案》§1 表 3，ABDC 与 ABCD 两行](<https://brian.weatherson.org/quarto/posts/guessing/lessprob.html>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L277) · [Lean 第 446 行](../arguments/Weatherson.lean#L446)

> Expected pairs

预期排对的对数

对整列全中、成对次序、名次正好三项按非负整数加权。将表中的显示值统一放大一千倍。

~~~lean
∀ a p q : Nat, (abdc a p q < abcd a p q ↔ 8*a < 163*p + 40*q) ∧ (abdc a p q = abcd a p q ↔ 8*a = 163*p + 40*q)
~~~

**回译**　ABCD 比 ABDC 总分高，恰在全中权重的八倍小于成对权重的一百六十三倍加名次权重的四十倍时。等号对应平手。

**范围**　线性合分是本章另加的检验。分界只适用于表中显示的三位小数和这两行，未重建未舍入的概率分布。
