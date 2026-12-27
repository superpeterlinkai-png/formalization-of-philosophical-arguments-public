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

**编者另设的条件检验**　将整批选择共用一项概率评价改成逐笔各找一项。

~~~lean
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∀ j, ∃ p, A p ∧ R j p
~~~

[反例与反证](../arguments/Weatherson.lean#L952)　§6 的赌注昨天卖三十二元，今天买回要三十八元。三十至四十元的估计中，两笔各有支持，却没有同时至多三十二又至少三十八的值。

### exchangeLoss

[《用不精确概率作决定》§5 前段，换回原赌注](<https://brian.weatherson.org/quarto/posts/vdt/vdt.html>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L17) · [Lean 第 26 行](../arguments/Weatherson.lean#L26)

> an irrational combination

合起来失当的一组选择

用同一项概率估计，分别比较 φ、ψ 和 ψ 加五元的期望效用。第一笔交出 ψ 加五元换 φ，第二笔交出 φ 换 ψ。

~~~lean
∀ {P V : Type} (allowed : P → Prop) (le : V → V → Prop) (phi psi plusFive : P → V), (∀ (a b c : V), le a b → le b c → le a c) → (∀ (p : P), allowed p → ¬le (plusFive p) (psi p)) → (∃ (p : P), allowed p ∧ le (plusFive p) (phi p)) → (∃ (p : P), allowed p ∧ le (phi p) (psi p)) → (∀ (i : Swap), ∃ (p : P), allowed p ∧ trade le phi psi plusFive i p) ∧ ¬Permits allowed (trade le phi psi plusFive)
~~~

**回译**　若两笔交易各有许可的估计支持，期望效用的弱比较可传递，而且每一许可估计都将 ψ 加五元看得比 ψ 好，那么两笔单取都可行，合起来得不到共同支持。

**范围**　若同一估计支持两笔，依次比较就会得到 ψ 加五元不比 ψ 好。证明只须额外五元有正价值。

## 背景逻辑与概率公理

### valuation

[《从经典概率到直觉主义概率》§1，P0–P3](<https://brian.weatherson.org/quarto/posts/conprob/from-classical-to-intuitionistic-probability.html>) · [正文第 37 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L37) · [Lean 第 49 行](../arguments/Weatherson.lean#L49)

> consequence relation

后承关系

原文 P0–P3 的零、一与保序都相对于背景逻辑来定。这里用各句的成立域及其包含关系解释句子和后承。

~~~lean
∀ {W : Type} (w : W) (A B : W → Prop) [Decidable (A w)] [Decidable (B w)], ((∀ v, ¬ A v) → mass w A = 0) ∧ ((∀ v, A v) → mass w A = 1) ∧ ((∀ v, A v → B v) → mass w A ≤ mass w B) ∧ mass w A + mass w B = mass w (fun i => A i ∨ B i) + mass w (fun i => A i ∧ B i)
~~~

**回译**　在一点读真假得到零一质量。处处不成立者取零，处处成立者取一，蕴涵保序，两项之和等于析取与合取之和。

**范围**　在指定点能判定是否成立，就可以这样构造零一取值。所得是一类实例。

### fork

[《从经典概率到直觉主义概率》导入问题与 §1](<https://brian.weatherson.org/quarto/posts/conprob/from-classical-to-intuitionistic-probability.html>) · [正文第 37 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L37) · [Lean 第 72 行](../arguments/Weatherson.lean#L72)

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

[《内在性质与组合原则》§3 条款 B、T 及 §4 马歇尔和帕森斯的例子](<https://brian.weatherson.org/quarto/posts/ipacp/intrinsic-properties-and-combinatorial-principles.html>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L51) · [Lean 第 124 行](../arguments/Weatherson.lean#L124)

> if something in a world is E, so is everything else in the world

一个世界里若有一物具有 E，其余各物也都具有 E

E 表示所在世界有立方体。B 要求候选集对否定封闭。取 T 在两物可以共处时给出的后果，集内各有实例的两项性质能在同一个世界中分别实现。

~~~lean
∀ {W X : Type} (atWorld : W → X → Prop) (member : (W → X → Prop) → Prop) (cube : W → Prop), (∀ (F : W → X → Prop), member F → member fun (w : W) (x : X) => ¬F w x) → (∀ (F G : W → X → Prop), member F → member G → occurs atWorld F → occurs atWorld G → ∃ (w : W), ∃ (x : X), ∃ (y : X), atWorld w x ∧ atWorld w y ∧ F w x ∧ G w y) → (occurs atWorld fun (w : W) (_ : X) => cube w) → (occurs atWorld fun (w : W) (_ : X) => ¬cube w) → ¬member fun (w : W) (_ : X) => cube w
~~~

**回译**　若有对象处在有立方体的世界，也有对象处在没有立方体的世界，满足上述两项条件的候选集就不能收进 E。

**范围**　收进 E 就要收进非 E。若二者在同一个世界分别实现，那个世界便既有立方体又没有立方体。只用了 T 给出的共处，没有用尽构成世界的全部要求。

## 《道德、虚构与可能性》中的三种阅读反应

### fiction

[《道德、虚构与可能性》§6，Virtue 与 Fixing a Hole](<https://brian.weatherson.org/quarto/posts/mfp/morality-fiction-and-possibility.html>) · [正文第 73 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L73) · [Lean 第 159 行](../arguments/Weatherson.lean#L159)

> it is true in the story that his television looks some way or other

在故事中为真的是，他的电视机有某种样子

§6 的 Virtue 把「有某个使它成其为电视机的外观」放在故事里面。用 w 表示对出发前外观的补写，looks w 表示这次写定的具体样子。

~~~lean
∀ {W R : Type} (openDetail : W → Prop) (looks : W → R) (grounds : W → R → Prop), (∀ (w : W), openDetail w → grounds w (looks w)) → (∃ (u : W), ∃ (v : W), openDetail u ∧ openDetail v ∧ looks u ≠ looks v) → (∀ (w : W), openDetail w → ∃ (r : R), looks w = r ∧ grounds w r) ∧ ¬∃ (r : R), ∀ (w : W), openDetail w → looks w = r ∧ grounds w r
~~~

**回译**　若每次补足外观都给出相应根据，而且故事容许两种不同的样子，那么每次都有某个具体样子充当根据，却没有一种具体样子在一切补写中都如此。

**范围**　只将出发前外观的未定按局部补写来理解。时间旅行前后的不相容叙述仍然保留。

## 模糊句之间的真度和模糊词的界定

### linearCost

[《真、更真、最真》§6，线性问题](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html>) · [正文第 83 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L83) · [Lean 第 82 行](../arguments/Weatherson.lean#L82)

> greatest lower bound

最大下界

把一句的真度同它自己的否定相比。若二者可比，较低的一项本身就是共同下界，因而不高于矛盾句。

~~~lean
∀ {T : Type} (r : T → T → Prop) (n : T → T) (c : T → T → T) (b : T), (∀ a, r a a) → (∀ a, r b a) → (∀ a d, r a d → r d a → a = d) → (∀ z a d, r z a → r z d → r z (c a d)) → (∀ a, c a (n a) = b) → (∀ a, n (n a) = a) → ∀ v, r v (n v) ∨ r (n v) v → v = b ∨ v = n b
~~~

**回译**　有最小元，比较自反、反对称，任一共同下界都在合取之下，矛盾落底，否定两次还原。任何与自己否定可比的值只能是底或底的否定。

**范围**　这里用合取为最大下界的一个方向，另用 A5。要把底的否定认作顶，还须有端点的约定。

### orderOnly

[《真、更真、最真》§3 A1、A2、A4、A6、A7 及 §6](<https://brian.weatherson.org/quarto/posts/ttt/true-truer-truest.html>) · [正文第 83 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L83) · [Lean 第 469 行](../arguments/Weatherson.lean#L469)

> negation is order inverting

否定颠倒真度次序

改用原式 A4 双条件中从否定比较返回原比较的那一向，保留上下端点。

~~~lean
∀ {T : Type} (r : T → T → Prop) (n : T → T) (c : T → T → T) (b t : T), (∀ a, r a a) → (∀ a, r b a) → (∀ a, r a t) → (∀ a d, r a d → r d a → a = d) → (∀ z a d, r z a → r z d → r z (c a d)) → (∀ a, c a (n a) = b) → (∀ a d, r (n d) (n a) → r a d) → ∀ v, r v (n v) ∨ r (n v) v → v = b ∨ v = t
~~~

**回译**　若有底和顶，在自反、反对称、合取的最大性和矛盾落底条件下，再有从否定比较倒推原比较的规则，每个与自身否定可比的值必在两端。

**范围**　等真的句子合为同一值。这里用了 A4 双条件中从否定值的比较倒推的一向，因而可以省去 A5。

### domain

[《作为不确定性的模糊性》§2，定义域疑难](<https://brian.weatherson.org/quarto/posts/vai/vagueness-as-indeterminacy.html>) · [正文第 87 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L87) · [Lean 第 105 行](../arguments/Weatherson.lean#L105)

> a partial function, which maps every member of its domain to true

把定义域内的每个成员都映到真的部分函数

两个候选的部分函数在各自有定义的地方都只取真。有一输入在前者有定义，在后者无定义。

~~~lean
∀ {X Y : Type} (f g : X → Option Y) (truth : Y), (∀ (x : X) (y : Y), f x = some y → y = truth) → (∀ (x : X) (y : Y), g x = some y → y = truth) → (∃ (x : X), f x = some truth ∧ g x = none) → f ≠ g ∧ ¬Varies f g
~~~

**回译**　这两个部分函数不同，却没有任何同一输入能让二者都给出结果而结果相异。

**范围**　没有定义用 none 记。两项不同输出都要有定义，才会构成文中所说的取值分歧。指称是否未定还须另论。

## 磁铁的形状与磁场方向

### magnets

[《不对称磁铁问题》§6，页 12，夹角余弦](<https://brian.weatherson.org/quarto/posts/tamp/The%20Asymmetric%20Magnets%20Problem.pdf#page=12>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L95) · [Lean 第 624 行](../arguments/Weatherson.lean#L624)

> cosine of the angle

夹角的余弦

依 §6 的图，两部分的中心都在磁铁的轴上。用带正负的场分量和两中心的先后求夹角余弦。

~~~lean
∀ (field flat tip shift : Int), axialCosine field (flat + shift) (tip + shift) = axialCosine field flat tip ∧ axialCosine (-field) (shift - flat) (shift - tip) = axialCosine field flat tip
~~~

**回译**　将两个中心同时平移，余弦不变。将磁铁转半圈再平移，场反向，两个中心的次序也反过来，余弦仍不变。

**范围**　坐标和场分量用整数表示。读作夹角须场非零、两中心有别，且射线与场在同轴上。

### threeMagnets

[《不对称磁铁问题》§3 三块磁铁，对读 §6](<https://brian.weatherson.org/quarto/posts/tamp/the-asymmetric-magnets-problem.html#the-asymmetric-magnets-problem>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L95) · [Lean 第 630 行](../arguments/Weatherson.lean#L630)

> one sharp end and one flat end

一端削尖，一端平整

左、右为两中心的坐标，正的场分量朝右。A 从左边平端指向右边尖端，B 是 A 转过半圈，C 的尖端同 A、北极同 B。

~~~lean
∀ (left right north : Int), left < right → 0 < north → axialCosine north left right = 1 ∧ axialCosine (-north) right left = 1 ∧ axialCosine (-north) left right = -1 ∧ axialCosine north left right ≠ axialCosine (-north) left right
~~~

**回译**　依次比较三块磁铁的场与平端指向尖端的射线，A、B 得一，C 得负一。A、C 的对应部分无法保全这个量。

**范围**　若像 §6 一样要求复制时保持这个量，A 与 C 就被分开。A 与 B 在这一项相合，全部自然量的比较还要看其余各项。

## 刘易斯怎样把自然性用于意义理论

### tooThin

[《自然性在刘易斯意义理论中的作用》§§6–7，听者的行动](<https://brian.weatherson.org/quarto/posts/naturalness/the-role-of-naturalness-in-lewiss-theory-of-meaning.html#indeterminacy-and-radically-deviant-interpretations>) · [正文第 105 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L105) · [Lean 第 644 行](../arguments/Weatherson.lean#L644)

> some of the actions that are rationalised by testimony

有些行动可由听到的证言说明其合理性

按 §6 的解释要求，听者受到证言影响而采取的行动也得说得通。把撤离等行动中至少一项有赖日常释义、数学释义解释不了，作为作者的个案判断。

~~~lean
∀ {L A : Type} (spoken : L → Prop) (response : A → Prop) (rationalises : L → A → Prop) (ordinary mathematical : L), (∀ (l : L), spoken l → ∀ (a : A), response a → rationalises l a) → (∃ (a : A), response a ∧ rationalises ordinary a ∧ ¬rationalises mathematical a) → ¬spoken mathematical ∧ ordinary ≠ mathematical
~~~

**回译**　若所说语言须能说明这些反应的合理性，其中一项在日常释义下可解释而在数学释义下不可解释，便排除了数学释义，两种释义也确有分别。

**范围**　莫罗有关手语的意见恰好关系到这个个案前提。韦瑟森用带婴儿撤离的代价和市长看不到动作来支持它。

### throughUse

[《自然性在刘易斯意义理论中的作用》§7 末，较丰富的使用](<https://brian.weatherson.org/quarto/posts/naturalness/the-role-of-naturalness-in-lewiss-theory-of-meaning.html#what-is-the-use-of-a-predicate>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L107) · [Lean 第 657 行](../arguments/Weatherson.lean#L657)

> management of belief and the generation of rational action

调节信念并产生合理行动

把说话者和听者的信念、欲望及其变化计入用法。若这整套用法连同其中的心态足以定出意义，考察同一心态再出现一次的作用。

~~~lean
∀ {I X Y Z : Type} (m : I → X) (u : I → Y) (s : I → Z), Factors u m → Factors (fun t => (u t,m t)) s → Factors u s
~~~

**回译**　若用法相同已保证心态相同，用法和心态合起来能确定的意义，单凭这种用法便能确定。

**范围**　这一步只涉及用法与心态的包含关系。自然性只经由心理内容影响语言内容，是韦瑟森在 §7 另行申明的解释前提。

## 故事续写中的量词与否定

### morePeople

[《亨伯斯通论可能性框架》§3，两人故事、“我们”与关系 I(x,@)](<https://brian.weatherson.org/quarto/posts/possibility-frames/HoPF.html#sec-quant>) · [正文第 111 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L111) · [Lean 第 604 行](../arguments/Weatherson.lean#L604)

> quantifiers range over future refinements as well as the actual possibility

量词也要遍及以后的细化。

全称量词遍及各次细化中出现的角色。另在量词内用 I(y,@) 指定只数原故事里的人。

~~~lean
∀ {W X : Type} (refines : W → W → Prop) (domain : W → X → Prop) (s t : W) (romeo juliet mercutio : X), (∀ (y : X), domain s y → y = romeo ∨ y = juliet) → refines s t → domain t mercutio → mercutio ≠ romeo ∧ mercutio ≠ juliet → (¬∀ (u : W), refines s u → ∀ (y : X), domain u y → y = romeo ∨ y = juliet) ∧ ∀ (u : W), refines s u → ∀ (y : X), domain u y → domain s y → y = romeo ∨ y = juliet
~~~

**回译**　有一篇续作让墨丘西奥作为第三人出场，全称地说凡出场的都是罗密欧或朱丽叶就在开头也不成立。但每次细化中，凡还属原故事的，仍为这两人之一。

**范围**　只追踪人物的同一与量词范围。原故事的指称由 @ 固定，不随所考察的细化点改变。

### win

[《登普斯特–谢弗函数的新用途》§1，R-Win 与图 1](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 115 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L115) · [Lean 第 513 行](../arguments/Weatherson.lean#L513)

> R-Win

可达关系满足的交替条件

图 1 的实线表示可达，虚线加自反给出细化。按 R-Win 顺序逐个选择见证。

~~~lean
∀ x y, tells x y ↔ ∀ z, extStory y z → ∃ s, extStory x s ∧ ∀ t, extStory s t → ∃ v, extStory z v ∧ tells t v
~~~

**回译**　x 可达 y 恰好当，对 y 的每次细化，都能细化 x，使此后每个进一步细化点都可达那次 y 的细化的某个后续点。

**范围**　六点上的穷举。末项的见证依赖前面各步，不能把它先固定。

### wedding

[《登普斯特–谢弗函数的新用途》§§1–2，图 1 与孙辈例](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 117 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L117) · [Lean 第 523 行](../arguments/Weatherson.lean#L523)

> have grandchildren

有孙辈

只在 y₂ 让 p 成立。分别比较「故事中有孙辈」「故事中没有孙辈」以及「并非故事中有孙辈」，再检查两种析取。

~~~lean
(¬Necess kin Scene.x1 ∧ ¬Necess (unsettledNot kin) Scene.x1 ∧ ¬unsettledNot (Necess kin) Scene.x1) ∧ eitherWay (Necess kin) (Necess (unsettledNot kin)) Scene.x1 ∧ eitherWay (Necess kin) (unsettledNot (Necess kin)) Scene.x1
~~~

**回译**　在 x₁，「故事里 p」「故事里非 p」「并非故事里 p」各自都未成立。把第一句分别同第二句、第三句作框架内的析取，两项析取在 x₁ 都成立。

**范围**　这里的元语言“未成立”不能直接移进框架，当作在该点满足对象语言否定。

### nonUnique

[《登普斯特–谢弗函数的新用途》§1，图 1，式（13）下](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html#fig-simple-frame>) · [正文第 117 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L117) · [Lean 第 528 行](../arguments/Weatherson.lean#L528)

> without being functional

无须让可达点唯一

作者解释框架为何能使一项通常同单值性相连的式子有效。此处直接在图上证明。

~~~lean
(∃ a b, tells Scene.x1 a ∧ tells Scene.x1 b ∧ a ≠ b) ∧ ∀ f s, eitherWay (Necess f) (Necess (unsettledNot f)) s
~~~

**回译**　x₁ 至少有两个不同的可达点，然而对于每种赋值和每一点，“故事中 p 或故事中非 p”的细化式析取都成立。

**范围**　六点图中总能细化到出边至多一条且终点没有严格后继的点。这也说明此处为何连赋值的持续性都用不着。

### toWhich

[霍利迪《可能性框架与模态逻辑的力迫》例 6.26，印页 229 第二点。对读韦瑟森《登普斯特–谢弗函数的新用途》§1 式（13）](<https://ojs.victoria.ac.nz/ajl/article/download/5680/9707#page=186>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L121) · [Lean 第 510 行](../arguments/Weatherson.lean#L510)

> Example 6.26 (Familiar Axioms)

例 6.26（熟悉的公理）

霍利迪从细化后的点沿可达关系找 z。韦瑟森网页这一处改印了序关系。两式的其他量词均照录到图 1。

~~~lean
clause13 tells ∧ ¬ clause13 (fun a z => extStory z a)
~~~

**回译**　在图中，每条 x 到 y 的实线都允许先细化 x，使该细化点实线所达的每个 z 各与 y 有共同细化。改成取该点的所有前身就失败。

**范围**　在给定六点图上，x₂ 指向 y₂ 这一条边已足以分辨两种写法。一般的对应定理由霍利迪另证。

### casesAt

[《登普斯特–谢弗函数的新用途》§1，析取消去](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L123) · [Lean 第 588 行](../arguments/Weatherson.lean#L588)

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

[《登普斯特–谢弗函数的新用途》§2，三分之一和二分之一](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 131 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L131) · [Lean 第 548 行](../arguments/Weatherson.lean#L548)

> both \(\Box_{ER} p\) and \(\neg \Box_{ER} p\) fail to be true

「故事里有孙辈」和它的外否定都没有成立。

把两项报告按同一条严格适当的规则分别记损失，再相加。只用真值频率为二分之一和三分之一时，如实预报各自胜过另一报告这两条不等式。

~~~lean
∀ {T : Type} (yes no : T → Int) (half third : T), yes half + no half < yes third + no third → yes third + 2 * no third < yes half + 2 * no half → (yes half + no half < yes third + no third ∧ no half + yes half < no third + yes third) ∧ no third + no third < no half + no half
~~~

**回译**　在 x₂ 和 x₃ 各有一句成立，各报二分之一的损失较低。在 x₁ 两句均未成立，各报三分之一的损失较低。

**范围**　第三点上的比较从前提推出。损失用整数记，可把涉及的有理分值同时放大同一个正倍数。

### threeScores

[《登普斯特–谢弗函数的新用途》§4，可能的完全准确预测的加权平均](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 133 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L133) · [Lean 第 561 行](../arguments/Weatherson.lean#L561)

> weighted average of the possibly perfectly accurate forecasts

可能完全准确的那些预测的加权平均

在三点上等权。每句话只在一点成立，按各自的规则，成立一次、未成立两次时，报三分之一的总损失最小。

~~~lean
∀ {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (third : T), (∀ (t : T), yes₁ third + 2 * no₁ third ≤ yes₁ t + 2 * no₁ t) → (∀ (t : T), yes₂ third + 2 * no₂ third ≤ yes₂ t + 2 * no₂ t) → ∀ (a b : T), threeLosses yes₁ no₁ yes₂ no₂ third third ≤ threeLosses yes₁ no₁ yes₂ no₂ a b
~~~

**回译**　把每点的两项损失相加，再把三点相加，两个报告都取三分之一时，总损失不大于换成任何另一对报告的总损失。

**范围**　只需原报达到最小值。这里容许两句各用一条规则，以整数记录损失，三点等权。

### avoidDominance

[《登普斯特–谢弗函数的新用途》§4，弱支配定义](<https://brian.weatherson.org/quarto/posts/new-work/new-work.html>) · [正文第 133 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L133) · [Lean 第 571 行](../arguments/Weatherson.lean#L571)

> weakly dominated

受到弱支配

沿用三点的等权总损失下界，把弱支配逐点展开。

~~~lean
∀ {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (third : T), (∀ (t : T), yes₁ third + 2 * no₁ third ≤ yes₁ t + 2 * no₁ t) → (∀ (t : T), yes₂ third + 2 * no₂ third ≤ yes₂ t + 2 * no₂ t) → ∀ (a b : T), no₁ a + no₂ b ≤ no₁ third + no₂ third → yes₁ a + no₂ b ≤ yes₁ third + no₂ third → no₁ a + yes₂ b ≤ no₁ third + yes₂ third → ¬(no₁ a + no₂ b < no₁ third + no₂ third ∨ yes₁ a + no₂ b < yes₁ third + no₂ third ∨ no₁ a + yes₂ b < no₁ third + yes₂ third)
~~~

**回译**　若另一对报告在三点的损失各自都不高于两句各报三分之一的损失，就没有一点能严格降低。

**范围**　三点都分到正权重，故任一点的严格改善都会降低总损失。文中所引的一般结果还处理更多可能性及任意有限列事件。

## 条件句中的假定、背景信息与评估语境

### conditional

[《条件句与索引式相对主义》§2，简化的认识论分析](<https://brian.weatherson.org/quarto/posts/cair/conditionals-and-indexical-relativism.html>) · [正文第 147 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L147) · [Lean 第 139 行](../arguments/Weatherson.lean#L139)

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

[《余量与误差》§1，830 与 832](<https://brian.weatherson.org/quarto/posts/mae/margins-and-errors.html>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L159) · [Lean 第 186 行](../arguments/Weatherson.lean#L186)

> The reading is 832

读数是 832

实际 830 克，读数 832 克，误差限十克。作者用最优测量仍然留下的可能性，限制单凭本次测量可以知道的事。

~~~lean
∀ K J : (Int → Prop) → Prop, (∀ p, K p → ∀ v, Band 830 10 v → p v) → J (Band 832 10) → J (Band 832 10) ∧ Band 832 10 830 ∧ ¬ K (Band 832 10) ∧ Band 830 10 821 ∧ ¬ Band 832 10 821
~~~

**回译**　若所知须在 820 至 840 的每一点都真，且 822 至 842 这一判断有证成，则该判断在 830 为真、有证成，却没有被知道。821 区分了两段范围。

**范围**　还须像原例那样假设测量者相信自己的读数区间，才能得到有证成的真信念。

### inclusion

[《余量与误差》§1，理想读数与偏读](<https://brian.weatherson.org/quarto/posts/mae/margins-and-errors.html>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L159) · [Lean 第 175 行](../arguments/Weatherson.lean#L175)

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

[《记忆、信念与时间》§4，萨蒂和乔的证据](<https://brian.weatherson.org/quarto/posts/mbt/memory-belief-and-time.html#iteratedshangrila>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L179) · [Lean 第 665 行](../arguments/Weatherson.lean#L665)

> If a temporally local theory is correct, then presumably Sati and Joe have the same evidence.

只看当下的理论若对，萨蒂和乔的证据想必相同。

依证据论，证据相同的人在同一件事上能否合理地高度确信也相同。按韦瑟森的个案判断，萨蒂可以高度确信走了山路，乔不该高度确信。

~~~lean
∀ {A E : Type} (evidence : A → E) (mayBeConfident : A → Prop) (sati joe : A), (∀ (a b : A), evidence a = evidence b → (mayBeConfident a ↔ mayBeConfident b)) → mayBeConfident sati → ¬mayBeConfident joe → ∀ (localism : Prop), (localism → evidence sati = evidence joe) → evidence sati ≠ evidence joe ∧ ¬localism
~~~

**回译**　萨蒂和乔的证据必有分别。若只看当下的理论给两人算入同样的证据，这种理论就和前面几项判断抵触。

**范围**　同样的证据是作者针对只看当下的理论所作的推断。两人眼前都有山路的回忆印象，只说明其中一个相同点。

### screening

[《记忆、信念与时间》§7，金姆先后形成的两个判断](<https://brian.weatherson.org/quarto/posts/mbt/memory-belief-and-time.html>) · [正文第 179 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L179) · [Lean 第 677 行](../arguments/Weatherson.lean#L677)

> evidence screens judgment

证据遮断判断本身的额外作用

星期一、星期二各自的证据都保存到星期三。若原证据能遮断作过判断这件事的额外作用，便可以各按原证据判断证成。

~~~lean
∀ {E : Type} (warranted afterJudgment retained : E → Prop), (∀ (e : E), retained e → (afterJudgment e ↔ warranted e)) → ∀ (monday tuesday : E), retained monday ∧ retained tuesday → warranted monday → ¬warranted tuesday → afterJudgment monday ∧ ¬afterJudgment tuesday
~~~

**回译**　星期一的 p 原本有根据，到星期三依然有根据。星期二的 q 原本缺乏根据，到星期三也依然缺乏根据。

**范围**　沿用金姆没有获得新的相关证据或重新考虑的设定。作者提出把同时的遮断关系延到后来，条件是原来的证据仍在。

## 智力技能、意愿和赖尔式倒退

### regress

[《智力技能与赖尔式倒退》§1，意愿的形成](<https://brian.weatherson.org/quarto/posts/ryle-regress/ryle-regress.html>) · [正文第 185 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L185) · [Lean 第 692 行](../arguments/Weatherson.lean#L692)

> forming a volition is normatively assessable

形成一项意愿本身可以受规范评价

依 §1 的三条前提，有可评价的行动，每项可评价行动须有先行意愿，形成这一意愿本身又是可评价的行动。

~~~lean
∀ {A : Type} (assess : A → Prop) (vol : A → A → Prop), (∀ (a : A), assess a → ∃ (b : A), vol b a) → (∀ (a b : A), vol b a → assess b) → (∃ (a : A), assess a) → ∃ (a : A), assess a ∧ ∀ (n : Nat), priorVolitions vol a n
~~~

**回译**　从一项可评价的行动开始，任给回溯步数，都可以按要求逐次回到形成先行意愿的行动。

**范围**　步数只用来计数。原文把这种倒退是否不可能、是否不可行留作另一层判断。

### modelling

[《智力技能与赖尔式倒退》§§2–3，鲍勃的整数对与罗斯的经济学模型](<https://brian.weatherson.org/quarto/posts/ryle-regress/ryle-regress.html#fourobjections>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L191) · [Lean 第 708 行](../arguments/Weatherson.lean#L708)

> If knowledge without skills is possible, as in Alice and Bob’s cases

如爱丽丝和鲍勃所示，若可以有知识而没有相应技能

按 §2，鲍勃知道怎样改写有理数问题有用，却缺少及时想到它的本领。§3 再提出罗斯的个案，作者对这个例子的判断把握稍低。

~~~lean
∀ {A : Type} (skill knows : A → Prop) (bob ross : A), knows bob ∧ ¬skill bob → (¬∀ (x : A), knows x → skill x) ∧ (skill ross ∧ ¬knows ross → ¬∀ (x : A), skill x → knows x)
~~~

**回译**　鲍勃的个案表明知道切题未必有本领。若也接受罗斯有本领却不知道模型切题，反过来从本领推知这项知识也会失效。

**范围**　两人面对的是各自任务中的相关知识。另有命题知识构成或促成技能的可能，作者仍然保留。

## 规范外在论对行为和信念的评价

### particular

[《规范外在论》§1.8，释伊丽莎白 1645 年 8 月 16 日信](<https://brian.weatherson.org/ne/introduction.html>) · [正文第 197 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L197) · [Lean 第 197 行](../arguments/Weatherson.lean#L197)

> for any particular good thing we ought do, we can with effort come to know that that thing is good

对每一件应做的善事，我们都能经努力知道它是善的

伊丽莎白 8 月 16 日信谈到每项具体过错原可避免。韦瑟森接着谈每一件应做的善事，努力的办法可以因事而异。

~~~lean
∀ {A E : Type} (ought : A → Prop) (effort learns : A → E → Prop), (∀ (a : A), ought a → ∃ (e : E), effort a e ∧ learns a e) ↔ ¬∃ (a : A), ought a ∧ ∀ (e : E), effort a e → ¬learns a e
~~~

**回译**　每件应做的事都能经由某种努力得知它好，等价于找不到一件应做的事，无论怎样努力都不能知道它好。

**范围**　这里核对的是能否逐件知道它好。韦瑟森在讨论「应当蕴涵能够」时借用了这一点，他对德性的正面解释另有根据。

### hamburger

[《规范外在论》§§5.6–5.8，进食与无知](<https://brian.weatherson.org/ne/blame.html>) · [正文第 201 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L201) · [Lean 第 211 行](../arguments/Weatherson.lean#L211)

> this ignorance plays no role

这种无知没有起作用

按 §5.6 用餐者的描述，她在不知有错时吃肉，得知有错也会吃，动机是自己想吃。她的无知对这次行动全未起作用。

~~~lean
∀ (wrong unaware eats wouldEat motive makesDifference excuses : Prop), wrong ∧ unaware ∧ eats → wouldEat → ¬motive → ¬makesDifference → (wrong → unaware → eats → excuses → makesDifference) → (unaware ∧ eats) ∧ ¬(¬wouldEat ∨ motive) ∧ ¬excuses
~~~

**回译**　知道有错便不这样做，或把错误判断当作行动理由，两种联系在这一例中都找不到。若免责要求无知确曾影响行动，原例的无知便不能免责。

**范围**　无知对行动全无影响是原文对这个例子的交代。§§5.7–5.8 分别检讨两种具体联系对于免责有什么意义。

## 关于判断力的证据、预报修正与分歧

### newEvidence

[《规范外在论》§7.2，Change Evidentialism](<https://brian.weatherson.org/ne/level.html>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L213) · [Lean 第 226 行](../arguments/Weatherson.lean#L226)

> unless their evidence for or against p changes

除非赞成或反对 p 的证据有变

Change Evidentialism 限定原来的态度合理。把某一命题的正反证据按各项考虑在当时能否用作根据来记。

~~~lean
∀ {T E : Type} (good : T → Prop) (mustChange : T → T → Prop) (s : T → E → Prop), Change good mustChange s → ∀ (a b : T), good a → mustChange a b → (∃ (x : E), s b x ∧ ¬s a x) ∨ ∃ (x : E), s a x ∧ ¬s b x
~~~

**回译**　若原有态度合理，现在又有改变它的义务，按这条原则，至少有一项先前没有的根据现在有了，或有一项先前有的根据现在失去了。

**范围**　按证据项目逐项表示变化。若同一材料的分量有别，须把不同分量也记入项目才能在这里分出来。

### tigers

[《规范外在论》§11.5，阿里埃拉的预测](<https://brian.weatherson.org/ne/screening.html>) · [正文第 223 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L223) · [Lean 第 242 行](../arguments/Weatherson.lean#L242)

> 76 wasn’t a settled prediction, but 77 is

76 还没有定下来，77 才定下来

例中老虎队恰打 162 场。阿里埃拉先估会赢 76 场。若她每次定下预测都因以往平均少估一场而再往上加一场，就会反复改报。

~~~lean
∀ n, update n = 76+n ∧ (update n ≤ 162 ↔ n < 87) ∧ update n ≠ update (n+1)
~~~

**回译**　从 76 开始，第 n 次上调后是 76 加 n。合乎 162 场上限恰在 n 小于 87 时，且没有一步与下一步相同。

**范围**　平均低估一场是她的过往记录。越过上界针对的是反复照同一条指令上调。为何停在 76，作者还考察了原先掌握的球队资料。

### jelly

[《规范外在论》§§12.6.2、12.7，糖豆罐](<https://brian.weatherson.org/ne/disagreement.html>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L229) · [Lean 第 262 行](../arguments/Weatherson.lean#L262)

> the peak of the new distribution

新分布的峰值所在

原文两条等权正态密度的均值为 396、386，标准差同为 10。用 d 记偏离中点的粒数，展开两项离均差的平方，再比较双曲余弦和指数函数幂级数中的系数。

~~~lean
∀ (c : Int), (centered c ↔ c = 391) ∧ (∀ (d : Int), (d - 5) * (d - 5) = d * d + 25 - 10 * d ∧ (d + 5) * (d + 5) = d * d + 25 + 10 * d) ∧ (∀ (d : Int), d ≠ 0 → d * d < 4 * (d * d)) ∧ ∀ (n : Nat), 2 ^ n * factorial n ≤ factorial (2 * n)
~~~

**回译**　平方和的中心恰为 391。两项平方分别是 d²＋25 减去和加上 10d。若偏移非零，d² 严格小于 4d²。另有任意 n 的 (2n)! 至少等于 2ⁿ n!。

**范围**　粒数取整数。阶乘界用于逐项比较，指数之差以八百分之一为单位。从系数推到函数值，还要用正文中的幂级数展开和收敛性。

**编者另设的条件检验**　把两条曲线合算时的中心换成安基塔自己报出的粒数。

~~~lean
∀ (c : Int), (centered c ↔ c = 396) ∧ (∀ (d : Int), (d - 5) * (d - 5) = d * d + 25 - 10 * d ∧ (d + 5) * (d + 5) = d * d + 25 + 10 * d) ∧ (∀ (d : Int), d ≠ 0 → d * d < 4 * (d * d)) ∧ ∀ (n : Nat), 2 ^ n * factorial n ≤ factorial (2 * n)
~~~

[反例与反证](../arguments/Weatherson.lean#L962)　两人报出 396 和 386。在 391 处，两项离均差平方各为二十五。若改在 396 处，一项为零，另一项是一百。

## 阿妮莎的红蓝游戏和条件答复

### units

[《答评论者》2026 年稿 §2.1，星号式](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 267 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L267) · [Lean 第 364 行](../arguments/Weatherson.lean#L364)

> two (salient) options

两个切题的选项

只取两个方案，按 p 为真、为假分别记两方案的效用。两种情形的概率按相同倍数换为权重。

~~~lean
∀ (yes no actP actNotP otherP otherNotP : Int), weightedPayoff yes no otherP otherNotP < weightedPayoff yes no actP actNotP ↔ no * (otherNotP - actNotP) < yes * (actP - otherP)
~~~

**回译**　第一方案的加权效用严格较高，恰好要求在 p 下多得的效用乘 p 的权重，大于在非 p 下少得的效用乘非 p 的权重。

**范围**　整数表示可通分的数据。若 p 下确有正收益，且非 p 权重为正，除以两者之积即得 §2.1 的星号式。

### exposure

[《答评论者》§2.1，得失比例](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 269 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L269) · [Lean 第 373 行](../arguments/Weatherson.lean#L373)

> how much one might lose

可能损失多少

若 p 成立，第一方案更好。准许从 p 起步会使它成为可取的方案。眼下可取的方案须使期望效用达到最大。

~~~lean
∀ (yes no actP actNotP otherP otherNotP : Int) (start permitted : Prop), otherP < actP → yes * (actP - otherP) < no * (otherNotP - actNotP) → (start → otherP < actP → permitted) → (permitted → weightedPayoff yes no otherP otherNotP ≤ weightedPayoff yes no actP actNotP) → weightedPayoff yes no actP actNotP < weightedPayoff yes no otherP otherNotP ∧ ¬start
~~~

**回译**　若在 p 下多得的效用乘相应权重，严格小于在非 p 下少得的效用乘相应权重，那么第一方案的期望效用严格较低。依上述两项许可条件，p 就不能用作这次选择的起点。

**范围**　只看两个切题的选项，且只许按期望效用最大化选择。若两边恰好相等，第一方案也能达到最大，这里的排除理由便不适用。

## 校秤的程序和复查的义务

### roles

[《答评论者》§1.1，手电、档案与同事](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L287) · [Lean 第 388 行](../arguments/Weatherson.lean#L388)

> checking and finding out

核查与查明

试手电既核查又查明。开放式的档案研究想要查明一些事，却没有先定下要核查的项目。替同事再看办公室是在核查，自己早已知道答案。

~~~lean
∀ {I : Type} (findOut checkAgain : I → Prop) (light archive colleague : I), findOut light ∧ checkAgain light → findOut archive ∧ ¬checkAgain archive → checkAgain colleague ∧ ¬findOut colleague → (∃ (i : I), findOut i ∧ checkAgain i) ∧ (¬∀ (i : I), findOut i → checkAgain i) ∧ ¬∀ (i : I), checkAgain i → findOut i
~~~

**回译**　核查与查明可以同时做。档案研究说明查明未必是核查，替同事再看说明核查未必是要查明。

**范围**　按答辩稿 §1.1 的活动描述逐例取证。没有明确目标的档案研究仍可算作查明。

### separate

[《答评论者》§1.1 的 KS、KP 和 §2.2 的复核](<https://brian.weatherson.org/quarto/posts/kahis-symposium/reply.html>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L287) · [Lean 第 407 行](../arguments/Weatherson.lean#L407)

> accept KP-FIND, and reject KP-CHECK

接受针对查明的 KP，拒绝针对核查的 KP

就有明确目标的探究而言，KS 说可以从相关已知事实起步，KP 说目标不应是已知的事。把核查中已知目标却不能拿它本身作前提的情形单列。

~~~lean
∀ {I F : Type} (findOut checkAgain permitted : I → Prop) (known relevant start : I → F → Prop) (target : I → F), KS findOut permitted known relevant start → (∀ (i : I), relevant i (target i)) → (∀ (i : I), findOut i → permitted i → ¬start i (target i)) → ∀ (review : I), checkAgain review → permitted review → known review (target review) → ¬start review (target review) → KP findOut permitted known target ∧ ¬KS checkAgain permitted known relevant start ∧ ¬KP checkAgain permitted known target
~~~

**回译**　若查明可从任何相关已知事实起步，目标也相关，却不能直接拿目标当前提，那么获准查明的事尚未知。有一项获准的核查，目标已知却不能作起点，就同时违反核查版 KS 与 KP。

**范围**　查明不能径以所求作前提是此处明列的解释条件。核查一项取 §2.2 所说保有知识而不能径自使用它的情形。

## 概率为一的命题与合理信念

### runs

[《知识与人的关切》§8.2 页 201–202，B 与 C 的概率](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=210>) · [正文第 299 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L299) · [Lean 第 318 行](../arguments/Weatherson.lean#L318)

> It will be tossed repeatedly until it lands heads twice

不断掷这枚硬币，直到出现两次正面

A、B、C 依次为有一次正面或反面、有一次正面、第一次以后有正面。D 为 B 假或 C 真。把四项概率同乘正的公分母。

~~~lean
∀ {W : Type} (unit a b c d : Int), 0 < unit → b = c → 2 * (unit - b) = unit - c → b ≤ a → c ≤ d → a ≤ unit → d ≤ unit → ∀ (live B C : W → Prop) (believes : (W → Prop) → Prop), (∃ (w : W), live w ∧ B w ∧ ¬C w) → (∀ (p : W → Prop), (∃ (w : W), live w ∧ ¬p w) → ¬believes p) → 0 < a ∧ a = unit ∧ b = unit ∧ c = unit ∧ d = unit ∧ ¬believes fun (w : W) => ¬B w ∨ C w
~~~

**回译**　若 B 与 C 等概率，B 失败的概率又是 C 失败概率的一半，A 至少与 B 同样可能，D 至少与 C 同样可能，则四项概率都为一。若 B 真而 C 假仍属可能，且承认这种可能便不能相信 D，则 D 虽有概率一仍未获相信。

**范围**　整数式只算相等与减半的后果，无穷序列给出这两项的理由见正文。最后一项还要采用作者明列的信念前提。

### actualToss

[《知识与人的关切》§8.5.1 页 215，回述页 201 的例子](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=224>) · [正文第 301 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L301) · [Lean 第 332 行](../arguments/Weatherson.lean#L332)

> after the second will land heads

第二掷以后会有一掷正面朝上

按第 201 页的停掷规则，两次实际掷出正面后再无下一投。第 215 页说到第二次以后。

~~~lean
∀ (toss head : Nat → Prop), (∀ (i j : Nat), i < j → toss i → head i → toss j → head j → ∀ (k : Nat), j < k → ¬toss k) → toss 1 ∧ head 1 → toss 2 ∧ head 2 → (∃ (j : Nat), 1 < j ∧ toss j ∧ head j) ∧ ¬∃ (j : Nat), 2 < j ∧ toss j ∧ head j
~~~

**回译**　若第一投和第二投都是正面，就确有一次在第一投以后的正面，却没有任何一次实际掷出的正面在第二投以后。

**范围**　这里读作实际投掷。仅凭这条开局就能看出两句所说事件有别。连续两次正面的概率另按独立公平投掷计算。

## 第九章的证据问题

### cutoff

[《知识与人的关切》§9.4.2 页 231，收益上界](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>) · [正文第 313 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L313) · [Lean 第 347 行](../arguments/Weatherson.lean#L347)

> an upper bound on that expected return

该项预期收益的上界

按书给的半宽四分之一和低于阈值才配合的规则，先截取有利区间。数值同乘 4k。

~~~lean
∀ k x y : Int, 0 < k → 8*k ≤ y → y ≤ 17*k → (x < offered k x y ↔ 9*x < 8*k + 8*y) ∧ (x = offered k x y ↔ 9*x = 8*k + 8*y) ∧ (offered k x y < x ↔ 8*k + 8*y < 9*x)
~~~

**回译**　取正整数 k，每单位 4k 格。旧上界 y 在第 8k 至第 17k 格，含两端，按原单位即二至四又四分之一。任给整数格点 x，安全所得 x 低于、等于或高于配合的预期所得上界，分别等价于 9x 低于、等于或高于 8k 加 8y。

**范围**　把均匀分布的概率换成长度比，由正文完成。这里按实际半宽和配合方向重算，仅限列方知道 x 的模型。

### moveTowardTwo

[《知识与人的关切》§9.4.2 页 231，下一轮上界](<https://library.oapen.org/bitstream/handle/20.500.12657/94843/obp.0425.pdf?sequence=1&isAllowed=y#page=240>) · [正文第 313 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L313) · [Lean 第 354 行](../arguments/Weatherson.lean#L354)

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

[《哲学期刊史》§1.8 表 1.4–1.6，rational 一行](<https://public.websites.umich.edu/weath/lda/the-output.html>) · [正文第 341 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L341) · [Lean 第 308 行](../arguments/Weatherson.lean#L308)

> weighted means of these columns

这些列的加权平均

用表 1.4 所列七个主题的分量逐列乘表 1.5 中 rational 的相应频率，核对表 1.6。以万分之一和 10 的负三十五次方分别作两张表的计数单位。

~~~lean
listedWeight = 9738 ∧ 129 * (listedWeight * 10 ^ 35) < 20000 * rationalMass ∧ 20000 * rationalMass < 131 * (listedWeight * 10 ^ 35) ∧ 20000 * rationalMass < 129 * (10000 * 10 ^ 35) ∧ 2413 * 116 < 20000 * 14 ∧ 20000 * 14 < 2415 * 116
~~~

**回译**　七项权重和为 0.9738。以这七项为分母，预测频率在 0.00645 与 0.00655 之间。若直接保留七项乘积的和，它小于 0.00645。实测的 14/116 落在 0.12065 与 0.12075 之间。

**范围**　按表中印出的数字复算。七项内归一化所得四位小数与表 1.6 相合，其余八十三项的权重与词频没有在这两张表中列全。

## 欲望即信念说与刘易斯的两项前提

### peter

[《为欲望即信念说回应反驳》§2 表 1，两位姑妈](<https://brian.weatherson.org/quarto/posts/aadab/aadab.html>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L353) · [Lean 第 716 行](../arguments/Weatherson.lean#L716)

> Auntie’s credence

姑妈的相信程度

两种选择与两种道德判断交叉，四格按百分数记。E 在行动行内条件化，C 换行而保留道德列。

~~~lean
56 + 14 = 70 ∧ 3 + 27 = 30 ∧ 56*10 = 8*70 ∧ 27*10 = 9*30 ∧ 56*30 < 27*70 ∧ 56 + 3 = 59 ∧ 14 + 27 = 41 ∧ 59 > 41
~~~

**回译**　做时做对占八成，不做时不做对占九成。按道德列合计，做是对的占五成九，不做是对的占四成一。两比较反向。

**范围**　假定恰有一项做法是对的。C 在改变做法时另行固定道德判断。两种算法分别说明拒绝等式和拒绝加法的理由。

### secondGame

[《为欲望即信念说回应反驳》§4 表 2，第二次选择](<https://brian.weatherson.org/quarto/posts/aadab/aadab.html#sec-auntie-c>) · [正文第 359 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L359) · [Lean 第 723 行](../arguments/Weatherson.lean#L723)

> Peter’s second choice

彼得的第二次选择

表二中两列固定时，向下各比向上多得二和一。把听到向上、向下以后左列的条件概率分别写成 u/n、d/n。

~~~lean
∀ (left right n u d : Nat), 0 < left + right → u ≤ n ∧ d ≤ n → 3 * left < 5 * left + right ∧ (5 * d + (n - d) < 3 * u ↔ n + 4 * d < 3 * u)
~~~

**回译**　按同一组正总权重比较行动，向下总占优。按消息更新列的权重，听到向上的期望高于听到向下，恰在 3u 大于 n＋4d 时。

**范围**　报告的条件概率须有正的共同分母。这一比较式来自表内四项收益，原文只定性地说行动是极好的证据。

## 对称博弈中的预期与信念的唯一性

### chicken

[《认识论宽容论与对称博弈》§2 表 1，迎面行车](<https://brian.weatherson.org/quarto/posts/symmetric-permissivism/permissivism-and-symmetric-games.html>) · [正文第 363 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L363) · [Lean 第 735 行](../arguments/Weatherson.lean#L735)

> indifferent between Stay and Swerve

在直行和转向之间无差异

用 s、t 记转向和直行的权重。双方相同且有正权重的行动都须为最优回应。

~~~lean
∀ s t : Int, 0 ≤ s → 0 ≤ t → 0 < s+t → (Mutual s t ↔ s = 99*t)
~~~

**回译**　设转向和直行的权重是非负整数且和为正。两方按同一权重分配，所有权重为正的行动都是对这份分配的最优回应，当且仅当转向的权重等于直行的九十九倍。

**范围**　对称的最优回应在这里作为输入。文中从共同掌握的证据、理性与对唯一性的了解来说明这个输入。

### oneShot

[《认识论宽容论与对称博弈》§2，转向概率](<https://brian.weatherson.org/quarto/posts/symmetric-permissivism/permissivism-and-symmetric-games.html>) · [正文第 365 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L365) · [Lean 第 743 行](../arguments/Weatherson.lean#L743)

> one-shot version of Chicken

只玩一次的胆小鬼博弈

按 §2 推理的中间结论，双方预测对方转向的信度相同。行方只给列方按其预测能作最佳回应的行动以正概率。

~~~lean
∀ (row column n : Int), 0 < n → 0 ≤ row ∧ row ≤ n → row = column → (0 < row → Stay column (n - column) ≤ Swerve column (n - column)) → (row < n → Swerve column (n - column) ≤ Stay column (n - column)) → 100 * row = 99 * n ∧ 100 * column = 99 * n
~~~

**回译**　设双方预报转向的分子为 row 与 column，正的共同分母为 n。由预测一致和最佳回应的要求，二者各为 n 的百分之九十九。

**范围**　式中用有理预报。作者借助唯一性、自知及共有知识得到两项前提。这里接着推到双方各自的信度。

## 完全采信各方报告与合并后的概率

### mix

[《服从与无限框架》§1，得知两项报告以后](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-gallow>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L379) · [Lean 第 761 行](../arguments/Weatherson.lean#L761)

> strictly between a and b

严格介于 a 和 b 之间

一份报告单独给出时，两种角色分配下据它算出的概率相同。两份报告都给出时，分别依看见 X＋Y 的那一方的报告取值。

~~~lean
∀ (a b x y : Nat), a < b → 0 < x → 0 < y → x * a + y * a = (x + y) * a ∧ x * b + y * b = (x + y) * b ∧ (x + y) * a < x * a + y * b ∧ x * a + y * b < (x + y) * b
~~~

**回译**　以两个正权重合并同一个报告仍得原值。若两报告 a、b 满足 a＜b，按这两个正权重合并，结果严格在两报告之间。

**范围**　各次合并可各取权重。相乘和比较用共同尺度上的整数，只验离散代数步骤。正态密度和只听一方时的概率在正文另算。

### sameFactor

[《服从与无限框架》§1，页 4，两个联合密度](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=4>) · [正文第 381 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L381) · [Lean 第 755 行](../arguments/Weatherson.lean#L755)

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

[《服从与无限框架》§2，页 9，三点上的两次实验](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 389 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L389) · [Lean 第 808 行](../arguments/Weatherson.lean#L808)

> expected return

期望收益

三态等重，按本态留下的候选对赌注求和，正就下注，否则拿零，再按实际所在点收钱。

~~~lean
(outcome State.one + outcome State.two + outcome State.three = 3*2) ∧ (takeBet fine State.one + takeBet fine State.two + takeBet fine State.three = 3*3) ∧ (takeBet coarse State.one + takeBet coarse State.two + takeBet coarse State.three = 3*4)
~~~

**回译**　事先总下注、按较细实验下注、按较粗实验下注，三点的总收入依次是六、九、十二。等重期望依次是二、三、四。

**范围**　候选中的条件和决定选择，实际收入按本态计。较粗实验的证据集相交而不相等，破坏的是要求它构成划分的条件。

### threeStates

[《服从与无限框架》§2，页 8–9，传递性与三点例](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 391 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L391) · [Lean 第 794 行](../arguments/Weatherson.lean#L794)

> more refined experiments do not necessarily have higher expected value

较细的实验未必有较高的期望价值

依页 9 两组证据集，检查每点都保留实际状态、相交的证据集按包含排得出先后，以及两步可达的状态是否仍在起点的证据集内。

~~~lean
(∀ (w v : State), fine w v → coarse w v) ∧ (∀ (w : State), fine w w ∧ coarse w w) ∧ NestedCells fine ∧ NestedCells coarse ∧ (∀ (w v z : State), fine w v → fine v z → fine w z) ∧ (∀ (w v z : State), coarse w v → coarse v z → coarse w z) ∧ (¬∀ (w v z : State), fine w v → fine w z → fine v z) ∧ ¬∀ (w v z : State), coarse w v → coarse w z → coarse v z
~~~

**回译**　细实验逐点缩小候选范围。两项实验都自反、嵌套，且从候选点再有可能到的状态，在起点仍有可能。若按页 8 印出的包含方向，两个实验都不满足。

**范围**　印本把传递性写成若 v 属于 E(w)，则 E(w) 包含于 E(v)。页 9 表格支持 E(v) 包含于 E(w)。保留这处出入，含义按两步可达来说明。

### endpoints

[《服从与无限框架》§2，页 9，连续区间例](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 393 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L393) · [Lean 第 821 行](../arguments/Weatherson.lean#L821)

> guaranteed return of -1

保证得到负一

作者说选零恒得零，印出的不等式却使它恒得负一。并排核算印文与复核者所提修读。

~~~lean
∀ n y : Int, 0 < y → y < n → asWritten n 0 y = -n ∧ asWritten n n y = n ∧ inverted n 0 y = 0 ∧ inverted n y y = -n
~~~

**回译**　把单位放大 n 倍。任取内点，印文下两端行动分别得负 n、正 n。交换比较的两项后，零行动得零，行动恰等于实情时得负 n。

**范围**　取内点已能核对印文与后文的冲突。交换比较两项是按其余推理提出的修读。

### bestThreshold

[《服从与无限框架》§2，页 9–10，改读后验算](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=9>) · [正文第 395 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L395) · [Lean 第 827 行](../arguments/Weatherson.lean#L827)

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

[《服从与无限框架》§3，页 11，Coin 的固定赌注](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 403 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L403) · [Lean 第 849 行](../arguments/Weatherson.lean#L849)

> For any positive integer

对任一正整数

以 k＝0 表示事前未获额外消息。赌注的支付依照页 11 的定义，第一次反面恰在第 j 次时仍然不给奖金。

~~~lean
∀ (j : Nat), (∀ (f : Nat), paid j f = 2 ^ j ↔ j < f) ∧ expectedBet 0 j 1 ∧ 2 * paid j (j + 1) ≠ 2 ^ j
~~~

**回译**　支付 2ʲ 恰在 F＞j 时。以胜率 2⁻ʲ 算，事前期望为一。若期望为印本的二分之一，胜时奖金的两倍须等于 2ʲ，实给奖金不符。

**范围**　原文赌注从正整数开始。以 F＝j＋1 为胜时支付的见证，永远正面的一点不贡献概率。

### conditionalBet

[《服从与无限框架》§3，页 11，Coin 的条件收益](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 405 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L405) · [Lean 第 902 行](../arguments/Weatherson.lean#L902)

> A fair coin will be flipped repeatedly

反复抛掷一枚公平硬币

按页 11，赌注 j 在 F＞j 时付 2ʲ。给定 F≥k＋1，将两事件的交集概率与条件事件概率代入，再乘掉分母。

~~~lean
∀ (k j : Nat), (∀ (f : Nat), k + 1 ≤ f ∧ j < f ↔ max k j < f) ∧ ∀ (r : Nat), expectedBet k j r ↔ r = min (2 ^ k) (2 ^ j)
~~~

**回译**　同时得到这项信息又赢钱，恰在 F＞max(k,j) 时。给定该信息的期望 r 满足 r·2^max(k,j)＝2ᵏ·2ʲ，解恰为 2ᵏ 与 2ʲ 中较小者。

**范围**　页 11 将始终正面也记作 F＝1。这个例外概率为零，独立公平抛掷时 F＞m 的概率仍为 2⁻ᵐ。式中只处理由此得到的代数关系。

### coinRule

[《服从与无限框架》§3，页 11，Coin 的推荐策略](<https://brian.weatherson.org/quarto/posts/defer-infinite/Deference%20and%20Infinite%20Frames.pdf#page=11>) · [正文第 407 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L407) · [Lean 第 863 行](../arguments/Weatherson.lean#L863)

> is recommended, as can be easily checked

容易核实，这一策略属于所推荐的策略

得知 F≥k＋1，任一赌注 j 的条件期望由交集和条件事件的概率确定。允许并列最优的行动被推荐。

~~~lean
∀ (k : Nat), expectedBet k (k + 1) (2 ^ k) ∧ (∀ (j r : Nat), expectedBet k j r → r ≤ 2 ^ k) ∧ paid (k + 1) (k + 1) = 0
~~~

**回译**　第 k＋1 号赌注的条件期望是 2ᵏ。任一赌注的条件期望均不超过它。若实际 F＝k＋1，所选赌注却正好付零。

**范围**　每次照这项推荐行事，实际收入恒为零。页 11 固定赌注的期望修作一后仍高于这个数。

### prefixSum

[《服从与无限框架》§3，Bentham 的有限前段](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 411 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L411) · [Lean 第 885 行](../arguments/Weatherson.lean#L885)

> for all finite n

对一切有限的 n

页 12 的实验给定首次反面的上界。前 n 项概率和及相应收益的概率加权和都乘 4ⁿ，记为 Mₙ、Bₙ。添一项时旧数各乘四，分别再添 2ⁿ⁺¹ 和 2ⁿ⁺¹−1。

~~~lean
∀ (n : Nat), partialMass n + 2 ^ n = 4 ^ n ∧ 3 * partialBentham n + 3 * 2 ^ n = 2 * 4 ^ n + 1
~~~

**回译**　Mₙ 加 2ⁿ 等于 4ⁿ。三倍 Bₙ 加三倍 2ⁿ 等于两倍 4ⁿ 加一。

**范围**　两个递推同时进行，得到条件均值所需的分母和分子。要相除须有 n 大于零。

### bentham

[《服从与无限框架》§3，Bentham 的三分之二门槛](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 411 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L411) · [Lean 第 895 行](../arguments/Weatherson.lean#L895)

> The only world w where

满足该条件的唯一情形

首次出反面的上界为 n＋1 时，给定该上界的条件均值以同倍放大的收益加权和为分子，相应的概率和为分母。

~~~lean
∀ (n : Nat), 0 < partialMass (n + 1) ∧ 3 * partialBentham (n + 1) < 2 * partialMass (n + 1)
~~~

**回译**　每个非空有限前段的概率和都严格为正，收益加权和的三倍严格小于概率和的两倍，故条件均值低于三分之二。

**范围**　无限前段的均值由正文取极限，恰好达到门槛。

### zeroEvent

[《服从与无限框架》§3，Bentham 中永不出反面的情形](<https://brian.weatherson.org/quarto/posts/defer-infinite/defer-infinite.html#sec-dorst>) · [正文第 413 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L413) · [Lean 第 933 行](../arguments/Weatherson.lean#L933)

> If it never lands Tails, which has probability 0

若始终不出反面，这件事的概率为零

在 Bentham 中，永不出反面另算一种情形。这时实验没有提供新信息，均值沿用总均值三分之二。任何有限次数出反面的情形都各有正概率。

~~~lean
∀ (num den : Nat), 3 * num = 2 * den → (∀ (s : EndOfTosses), hitsThreshold num den s ↔ s = EndOfTosses.never) ∧ ¬positiveCoinEvent (hitsThreshold num den)
~~~

**回译**　给定总均值为三分之二，实验后的均值达到或超过三分之二，当且仅当永远不出反面。因此达到门槛的事件不含任何有限次出反面的情形，概率为零。

**范围**　总均值由正文取极限得到，分母须为正。作者在这个单点取 Y 的点值零。用通常概率比值作条件化，分母为零。

## 《选择是二元的吗？》中偏好与选择的根据

### exitAvailable

[《选择是二元的吗？》§15 表 5](<https://brian.weatherson.org/quarto/posts/binary-choice/binary-choice.html>) · [正文第 429 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L429) · [Lean 第 426 行](../arguments/Weatherson.lean#L426)

> Exit is not choiceworthy

退出不值得选

记录两种预测状态的非负整数权重。退出固定得一，上和下分别只在预测相应时得六和四。

~~~lean
∀ up down : Prop, ExitFits up down ↔ ¬ (up ∧ down)
~~~

**回译**　存在一组总量为正的权重使退出不比菜单上任何行动差，恰在上、下未同时供应时。

**范围**　每张菜单可另取权重。两个小菜单中许可退出，还借用了作者从斯宾塞那里接受的判断，选定之后可知收益最好时便允许选它。

### unionMenu

[《选择是二元的吗？》关于 γ 的讨论和 §15](<https://brian.weatherson.org/quarto/posts/binary-choice/binary-choice.html>) · [正文第 429 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L429) · [Lean 第 441 行](../arguments/Weatherson.lean#L441)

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

[《猜中较不可能的答案》§1 表 3，六种次序](<https://brian.weatherson.org/quarto/posts/guessing/lessprob.html>) · [正文第 437 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Weatherson.md?plain=1#L437) · [Lean 第 458 行](../arguments/Weatherson.lean#L458)

> Expected pairs Expected places

预期排对的队伍对数和预期猜准的名次数

表 3 列出最可能的六种次序。第一列是整串猜中的概率，第二列是预期排对的球队对数，第三列是预期猜准名次的球队数。三列分别用千分之一为单位。

~~~lean
∀ (g : Finish), (tableThree g).fst ≤ (tableThree Finish.abdc).fst ∧ (tableThree g).snd.fst ≤ (tableThree Finish.abcd).snd.fst ∧ (tableThree g).snd.snd ≤ (tableThree Finish.abcd).snd.snd ∧ (tableThree Finish.abcd).fst < (tableThree Finish.abdc).fst ∧ (tableThree Finish.abdc).snd.fst < (tableThree Finish.abcd).snd.fst ∧ (tableThree Finish.abdc).snd.snd < (tableThree Finish.abcd).snd.snd
~~~

**回译**　在表列六行中，ABDC 全中概率最高，ABCD 的预期成对次序和正确名次两项都最高。两行直接相比，ABDC 严格胜在全中，ABCD 在另两项都严格胜出。

**范围**　逐列取表中所印数值。作者论及其余次序时还用了成对比较的性质。
