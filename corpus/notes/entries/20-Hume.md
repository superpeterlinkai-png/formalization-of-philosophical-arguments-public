# 休谟　逐条核读

[著述与体系](../../systems/Hume.md) · [总目](../README.md) · [数据](../readings/20-Hume.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 始终如一的自我观念所需的印象

[《人性论》1.4.6.2](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt>)

> impression constant and invariable

休谟沿用所讨论的自我在一生中恒常同一的设定，追查相应观念应从哪一种印象得来。痛乐、悲喜以及种种激情和感觉却相继来去。

### HUM-001

推论　[`noInvariantSource`](../../chapters/Hume.lean#L8) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-001)

设若有始终如一的自我的观念，就有产生这一观念的印象，凡能产生它的印象又都须时时在场、始终不变。若每种印象都至少有一刻不合这项要求，便没有这样的自我观念。

~~~text
∀ (I T : 𝒰) (A : Prop) (D : I → Prop) (C : I → T → Prop), (A ⟶ ∃ i, D(i)) ⟶ (∀ i, D(i) ⟶ ∀ t, C(i,t)) ⟶ (∀ i, ∃ t, ¬ C(i,t)) ⟶ ¬ A
~~~

**范围**　各印象不合要求的时刻可以不同。原文随后另行解释知觉相续时如何会归给它们同一性。

## 激情所伴随的判断

[《人性论》2.3.3.5–6](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt>)

> means insufficient for the designed end

休谟举出的错误落在对对象存在的设想和为达目的而选择手段时的因果判断上。说激情不合理，须辨出伴随的判断在哪一处出了错。

### HUM-002

推论　[`passionAndJudgment`](../../chapters/Hume.lean#L18) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-002)

假定要说这种激情不合理，至少须有一个伴随它的判断出错，或误设事实，或误以为所选手段足以达成目的。若每个伴随的判断都避开了这两种错误，便不能说这种激情不合理。

~~~text
∀ (J : 𝒰) (U : Prop) (S F M : J → Prop), (U ⟶ ∃ j, S(j) ∧ (F(j) ∨ M(j))) ⟶ (∀ j, S(j) ⟶ ¬ F(j) ∧ ¬ M(j)) ⟶ ¬ U
~~~

**范围**　可据以批评的情形限于两种是前提。结论只排除这种谴责，原文还说知性也无从肯定它。

## 追溯应当出现的位置

[《人性论》3.1.1.27](<https://www.gutenberg.org/cache/epub/4705/pg4705.txt>)

> new relation or affirmation

休谟说他读到的道德体系会悄然换用应当或不应当，要求指出并说明新出现的关系或断言，以及从先前关系推出它的理由。

### HUM-003

推论　[`traceOught`](../../chapters/Hume.lean#L32) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-003)

从含有「应当」的结论沿引用往回找，把结论本身也计入。若在这个范围内，每次引用都指向行号更小的一行，每一含有「应当」的行又都至少引用一行，那么其中有一行含有「应当」，至少引用一行，而它直接引用的各行都不含「应当」。

~~~text
∀ (O : ℕ → Prop) (uses : ℕ → ℕ → Prop) (n : ℕ), O(n) ⟶ (∀ i j, Cited(uses,n,i) ⟶ uses(i,j) ⟶ j < i) ⟶ (∀ i, Cited(uses,n,i) ⟶ O(i) ⟶ ∃ j, uses(i,j)) ⟶ ∃ i, Cited(uses,n,i) ∧ O(i) ∧ (∃ j, uses(i,j)) ∧ ∀ j, uses(i,j) ⟶ ¬ O(j)
~~~

**范围**　用行号递降找到一处需要说明的过渡，文中无关的其他行不影响它。该步是否有理须检查用的推理。

## 蓝色序列中缺的一格

[《人类理解研究》2.8，塞尔比－比格 §16](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt>)

> particular shade of blue

把蓝色深浅顺次排开，中缺从未见过的一色。休谟容许想象补出这一格，并说此例很特殊，尚不值得因此更改一般准则。

### HUM-004

推论　[`oneMissingShade`](../../chapters/Hume.lean#L52) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-004)

若观看者能形成这种蓝的简单观念，却从未见过这种蓝，便不能说凡他能形成相应简单观念的颜色都曾见过。再假定其余他能形成这种观念的颜色都曾见过，任取两种他能形成相应观念却从未见过的颜色，便必是同一色。

~~~text
∀ (X : 𝒰) (I S : X → Prop) (a : X), I(a) ⟶ ¬ S(a) ⟶ ¬ (∀ x, I(x) ⟶ S(x)) ∧ ((∀ x, x ≠ a ⟶ I(x) ⟶ S(x)) ⟶ ∀ x y, (I(x) ∧ ¬ S(x)) ⟶ (I(y) ∧ ¬ S(y)) ⟶ x = y)
~~~

**范围**　后一项的唯一性才用到对其余各色的假定。想象能否补出空格已按原文倾向给定。

## 过去吃过的面包

[《人类理解研究》四第二部分，塞尔比－比格 §§29–32，参 4.21](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt>)

> bread, which I formerly eat

先前面包具有某些可感性质，也滋养了我。要推到另一次外观相似的面包，推论还得延及感官未显给我的能力。以下只保留每次是否仍有相应效果。

### HUM-005

例证　[`finitePast`](../../chapters/Hume.lean#L64) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-005)

任取自然数 n，都可以给出两段经历，前 n 次吃的面包都能滋养身体，紧接着吃的面包在一段经历中有滋养作用，在另一段中却没有。

~~~text
∀ n : ℕ, ∃ f g : ℕ → 𝔹, (∀ i, i < n ⟶ f(i) = true ∧ g(i) = true) ∧ f(n) = true ∧ g(n) = false
~~~

**范围**　取遍真假序列，容许性质相似而后续有别。这个选择未对两种后续分别赋予概率。

### HUM-019

推论　[`noCertainForecast`](../../chapters/Hume.lean#L220) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-019)

若预测规则对头 n 次记录相同的序列给出同一预测，就有一列头 n 次全成功、下一次与预测不符的结果。

~~~text
∀ (n : ℕ) (guess : (ℕ → 𝔹) → 𝔹), (∀ f g, (∀ i, i < n ⟶ f(i) = g(i)) ⟶ guess(f) = guess(g)) ⟶ ∃ h, successes(n,h) ∧ guess(h) ≠ h(n)
~~~

**范围**　针对给定规则才从前述两列中取出使它失手的一列。并未先选定一列去对付所有规则。

## 习惯使心灵期待火的热与雪的冷

[《人类理解研究》五第一部分，塞尔比－比格 §§36–38，回看四第二部分](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt>)

> if flame or snow be presented anew

过去反复遇到火与热、雪与冷一同出现，感官再遇其一，心灵就由习惯转向相应的期待。这里把已养成的倾向和当前的提示分别给出。

### HUM-020

推论　[`expectationWithoutSuccess`](../../chapters/Hume.lean#L233) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-020)

若头 n 次成功的各序列都具备倾向和提示，两者又足以引出肯定期待，则有两列都满足这些记录、都引出肯定期待，下一次却一成一败。

~~~text
∀ (n : ℕ) (D Q : (ℕ → 𝔹) → Prop) (expect : (ℕ → 𝔹) → 𝔹), (∀ h, successes(n,h) ⟶ D(h) ∧ Q(h)) ⟶ (∀ h, D(h) ⟶ Q(h) ⟶ expect(h) = true) ⟶ ∃ f g, successes(n,f) ∧ successes(n,g) ∧ expect(f) = true ∧ expect(g) = true ∧ f(n) = true ∧ g(n) = false
~~~

**范围**　取得倾向的过程另作假定，甚至 n 为零时也得另给这项条件才能使用结论。

### HUM-021

推论　[`expectationAndEvent`](../../chapters/Hume.lean#L247) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-021)

若头 n 次都成功的序列都具备相应的倾向和当前的提示，两者又总能引起肯定的期待，那么没有一个只看期待是否为肯定的判别法，能在所有头 n 次都成功的序列中判准下一次的结果。

~~~text
∀ (n : ℕ) (D Q : (ℕ → 𝔹) → Prop) (E : (ℕ → 𝔹) → 𝔹), (∀ h, successes(n,h) ⟶ D(h) ∧ Q(h)) ⟶ (∀ h, D(h) ⟶ Q(h) ⟶ E(h) = true) ⟶ ¬ ∃ r : 𝔹 → 𝔹, ∀ h, successes(n,h) ⟶ r(E(h)) = h(n)
~~~

**范围**　前条的两列引起同样的期待。若还可查验别的迹象，判别法的输入就变了。

## 因果定义中的两种遍及关系

[《人类理解研究》七第二部分，塞尔比－比格 §60，7.29](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt>)

> conveys the mind, by a customary transition

休谟从相似事例的接续和心灵从一物转到另一物观念的经历给出因的两种界说。后者还须说到对象向心灵呈现的场合。

### HUM-006

概念与条件　[`twoDefinitions`](../../chapters/Hume.lean#L82) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-006)

设这一次前物之后确有相应的后物接续。因的两种界说同时得到满足，当且仅当凡类似前物的都各有相应后物接续，并且每逢前物呈现，心灵就依习惯转向后物的观念。

~~~text
∀ (X T : 𝒰) (a : X) (similar follows : X → Prop) (appears passes : T → Prop), follows(a) ⟶ (regular(a,similar,follows) ∧ customary(a,follows,appears,passes) ↔ (∀ x, similar(x) ⟶ follows(x)) ∧ (∀ t, appears(t) ⟶ passes(t)))
~~~

**范围**　合取的两项分别遍及对象和呈现场合。原文插入的「若前物未曾有，后物便未曾有」须另行解释。

## 复生证言的余力

[《人类理解研究》十第一部分，塞尔比－比格 §91，10.13](<https://www.gutenberg.org/cache/epub/9662/pg9662.txt>)

> mutual destruction of arguments

对于死人复生的报告，休谟比较证言虚假和报告之事发生各有多么异乎寻常。即使前者更难相信，仍要从较强的论据中扣去较弱的一方。

### HUM-007

推论　[`residualForce`](../../chapters/Hume.lean#L89) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-007)

用自然数 f、m 分别表示证言虚假与奇迹发生的反常程度。从 f 减去 m，不足相减时记零。支持证言的余量为正当且仅当 f 大于 m。若 f 至少为 m，余量加回 m 就得 f。

~~~text
∀ f m : ℕ, (0 < f - m ↔ m < f) ∧ (m ≤ f ⟶ f - m + m = f)
~~~

**范围**　给两边同一尺度并截去负数是计算选择。证人的人数、品格和处境还须另据材料评估。

## 正义规则发挥用处的处境

[《道德原则研究》三第一部分，3.12](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt>)

> extreme abundance or extreme necessity

设想供给极丰和匮乏危急的处境，休谟追踪遵守通常的财产规则能带来什么公共利益，再谈用处全失对义务的影响。

### HUM-008

推论　[`conditionsOfJustice`](../../chapters/Hume.lean#L94) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-008)

若极度丰裕或极度匮乏都会使正义规则失去公共效用，而一旦失去这种效用，遵守规则的义务就随之中止，那么凡此义务仍在的场合，既非极度丰裕，也非极度匮乏。

~~~text
∀ (W : 𝒰) (A N U O : W → Prop), (∀ w, A(w) ∨ N(w) ⟶ ¬ U(w)) ⟶ (∀ w, ¬ U(w) ⟶ ¬ O(w)) ⟶ ∀ w, O(w) ⟶ ¬ A(w) ∧ ¬ N(w)
~~~

**范围**　原文还变动人情的宽厚与贪暴。排除所选的两种处境只给出了义务存在的必要条件。

## 有用的手段和切身关心的目的

[《道德原则研究》附录一，以 But though reason 起首段及第五项 1.18–20](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt>)

> the ultimate ends of human actions

锻炼为了健康，求健康可为免受病痛，也可为了工作、赚钱、获得快乐。休谟在追问止于何处时诉诸情感。把这点带回效用判断，还要看手段所趋的目的是否令人关心。

### HUM-009

推论　[`chainOfEnds`](../../chapters/Hume.lean#L107) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-009)

给所求之物按自然数分级。若每一项或因自身而求，或为了另一个等级更低的所求之物而求，那么从任一所求之物出发，经过有限步就能到达一项因自身而求的东西，起点本身也可以就是这一项。

~~~text
∀ (X : 𝒰) (D I : X → Prop) (forSake : X → X → Prop) (r : X → ℕ) (a : X), D(a) ⟶ (∀ x, D(x) ⟶ I(x) ∨ ∃ y, forSake(x,y) ∧ D(y) ∧ r(y) < r(x)) ⟶ ∃ z, Pursuit(forSake,a,z) ∧ D(z) ∧ I(z)
~~~

**范围**　自然数等级保证至少有一条路能走到终点，起点也可已是终点。感情为何使终点可欲由原文另说。

### HUM-022

推论　[`concernForEnds`](../../chapters/Hume.lean#L262) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-022)

若评判者对一项行动所能促成的全部目的都漠不关心，就不会因效用而偏好这项行动。在这一条件下，凡评判者因效用而偏好的行动，都至少能促成一个他所关心的目的。

~~~text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop), (∀ a, (∀ z, U(a,z) ⟶ ¬ C(z)) ⟶ ¬ P(a)) ⟶ ∀ a, P(a) ⟶ ∃ z, U(a,z) ∧ C(z)
~~~

**范围**　从反设无此目的推出与偏好冲突，使用经典推理。原文进一步把有关的情感说成对人类幸福的关怀。

### HUM-023

推论　[`sharedAssessment`](../../chapters/Hume.lean#L271) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-023)

两位评判者同意每项行动能促成哪些目的。对其中任何一人而言，若他对一项行动所能促成的所有目的都漠不关心，就不会因效用而偏好这项行动。若甲因效用偏好某项行动，乙对这项行动所助的目的全不关心，那么它至少能促成一个甲关心而乙不关心的目的，两人基于效用的偏好也有别。

~~~text
∀ (A Z : 𝒰) (U : A → Z → Prop) (C D : Z → Prop) (P Q : A → Prop) (a : A), (∀ x, (∀ z, U(x,z) ⟶ ¬ C(z)) ⟶ ¬ P(x)) ⟶ (∀ x, (∀ z, U(x,z) ⟶ ¬ D(z)) ⟶ ¬ Q(x)) ⟶ P(a) ⟶ (∀ z, U(a,z) ⟶ ¬ D(z)) ⟶ (∃ z, U(a,z) ∧ C(z) ∧ ¬ D(z)) ∧ P ≠ Q
~~~

**范围**　并列评判者来检验前条中关心目的所起的作用。甲的偏好已给，不能单凭效用替甲作出选择。

## 拱顶的石块

[《道德原则研究》附录三，3.5](<https://www.gutenberg.org/cache/epub/4320/pg4320.txt>)

> building of a vault

正义的公共利益有赖规则配合施行。休谟以拱顶作比，独立的一块石头会掉落，相应部件彼此支持才撑得住整体。

### HUM-010

例证　[`vault`](../../chapters/Hume.lean#L122) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-010)

在两块石头上可以规定一种支撑条件，使得凡已有支撑，增加石块便保留支撑。两块一起能撑住拱顶，任一块单独都撑不住。

~~~text
∃ S : (𝔹 → Prop) → Prop, (∀ X Y : 𝔹 → Prop, (∀ i, X(i) ⟶ Y(i)) ⟶ S(X) ⟶ S(Y)) ∧ S((λ _ ↦ True)) ∧ ∀ b, ¬ S((λ i ↦ i = b))
~~~

**范围**　这里就用全部到齐作条件。例子展示相互配合的效用，现实规则须有多大遵行范围仍待考察。

## 从房屋推到宇宙的类比

[《自然宗教对话录》第二部分，斐罗和克里安西斯，2.7–9](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt>)

> not altogether so certain

斐罗把从宇宙推测类似造屋者的原因降到猜测的程度。克里安西斯承认，说腿的构造为行走登高所设，比说台阶为人登高所设少一分把握。他接着质疑，这就只配叫作猜测吗？

### HUM-011

推论　[`limitsOfTransfer`](../../chapters/Hume.lean#L131) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-011)

若在猜测与断定台阶的用途这两种把握之间还有中间一档，就不能说，凡不如断定台阶用途那样确定的推断至多都只算猜测。

~~~text
∀ (guess stairs : ℕ), (∃ d, guess < d ∧ d < stairs) ⟶ ¬ ∀ d, d < stairs ⟶ d ≤ guess
~~~

**范围**　把握的强弱用自然数表示，只取先后次序。有中间一档是重构所给的条件。腿的用途和宇宙的起因各能推到哪一步，仍要考虑有关的相似之处。

## 合造一船

[《自然宗教对话录》第五部分，斐罗，5.8](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt>)

> to prove the unity of the Deity

斐罗接着造屋、造船中常有多人协作的事实，追问顺着对方的类比究竟能给神的单一性多少根据。

### HUM-012

例证　[`onePlan`](../../chapters/Hume.lean#L139) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-012)

两个候选执行者、两项任务，可以有一种分配使两项都由同一人独力完成，也可以有另一种分配使每项都有人负责，却并非两项都由同一人独力完成。

~~~text
(∃ P, covered(P) ∧ sole(P)) ∧ (∃ Q, covered(Q) ∧ ¬ sole(Q))
~~~

**范围**　第二种分配的例子让两人各做一项。协作者怎样形成一致计划以及各种安排的可能性大小还未给定。

## 斐罗重提前人所问的恶

[《自然宗教对话录》第十部分，斐罗转述伊壁鸠鲁，10.24–25](<https://www.gutenberg.org/cache/epub/4583/pg4583.txt>)

> whence then is evil

斐罗让阻止恶的能力和意愿分别进入推论，再把两者齐备的设想同已经发生的恶相对照。

### HUM-013

推论　[`evilAndPrevention`](../../chapters/Hume.lean#L149) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-013)

给定此恶已发生，且能阻止又愿阻止就必使它不发生，则愿阻止会排除能力，有能力会排除意愿，两者不能齐备。

~~~text
∀ (A W E : Prop), E ⟶ (A ⟶ W ⟶ ¬ E) ⟶ (W ⟶ ¬ A) ∧ (A ⟶ ¬ W) ∧ ¬ (A ∧ W)
~~~

**范围**　条件特指此恶，容许能力和意愿都缺。斐罗转述中涉及恶意的评语还须别的判断。

## 受命强制臣民的军队

[《论政府的最初原则》首段，FP 1，Mil 32–33](<https://davidhume.org/texts/empl1/full>)

> support them but opinion

埃及苏丹和罗马皇帝可驱迫臣民违心服从，执行命令的马穆鲁克和近卫军却仍须受自身意见引导。休谟从执行命令者同样在被治者之中来解释少数的统治。

### HUM-014

例证　[`opinionAndForce`](../../chapters/Hume.lean#L158) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-014)

在一个只有两人的例子中，一名被治者不赞同统治者，却受到他人的强制。凡执行强制的也都受统治者支配，在意见上支持统治者，并且与受强制者有别。

~~~text
∃ G O : 𝔹 → Prop, ∃ C : 𝔹 → 𝔹 → Prop, (∃ x, G(x) ∧ ¬ O(x) ∧ ∃ y, C(y,x)) ∧ ∀ y x, C(y,x) ⟶ G(y) ∧ O(y) ∧ y ≠ x
~~~

**范围**　把支持意见落实在施行这一次强制的军人身上。两人分工示范这段解释能如何成立。

## 一夜间每个口袋多了五镑

[《论利息》In 6、9](<https://davidhume.org/texts/empl2/full>)

> any more lenders

休谟列出借款需求、可供出借的财富和商业利润三种情形。设想一夜之间多出的货币使总额超过原先两倍，次日放款者尚未增多，利息也尚未变动。

### HUM-015

推论　[`moneyAndInterest`](../../chapters/Hume.lean#L169) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-015)

若货币总量超过原先的两倍，借款需求、可供出借的财富和商业利润却都不变，那么只用这三项按同一规则计算的利率就不变。这足以排除「每逢货币量增加，利率就严格下降」的说法。

~~~text
∀ (W : 𝒰) (M D L P : W → ℕ) (r : ℕ → ℕ → ℕ → ℕ) (x y : W), 2 * M(x) < M(y) ⟶ D(x) = D(y) ⟶ L(x) = L(y) ⟶ P(x) = P(y) ⟶ r(D(x),L(x),P(x)) = r(D(y),L(y),P(y)) ∧ ¬ (∀ i j, M(i) < M(j) ⟶ r(D(j),L(j),P(j)) < r(D(i),L(i),P(i)))
~~~

**范围**　在函数中只取三项，且把三项数值全固定，强于单说次日放款者未增。后来商业活动如何变化另论。

## 拉奥孔雕像的三位制作者

[《宗教的自然史》二，2.2](<https://davidhume.org/texts/n/full>)

> without any distinction of attributes or operations

据普林尼所载，拉奥孔群像出于三位艺人。休谟说若无此消息，见诸像合于同一计划，自会想到一位作者。设想多位作者而说不出属性与活动的区别，也未给理解添益。

### HUM-016

推论　[`indistinguishableRoles`](../../chapters/Hume.lean#L183) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-016)

各位作者的属性与活动记录都相同，当且仅当对记录作的任意判别在任意两位作者那里都给出一致结果。

~~~text
∀ (A X : 𝒰) (s : A → X), (∀ x y, s(x) = s(y)) ↔ (∀ P : X → Prop, ∀ x y, P(s(x)) ↔ P(s(y)))
~~~

**范围**　逆向证明选「是否等于这份记录」来判别。记录的相同没有限定承担这些活动者的数目。

## 亚当初见两球相撞

[《人性论摘要》1740 年，第 11 段，SBN 650–651](<https://davidhume.org/texts/a>)

> motion in the second ball

亚当有健全的理解却无经验。只比较观念若能从第一球的运动和撞击推出第二球的运动，就该构成确证，排除一切相反的可能。

### HUM-017

推论　[`adamWithoutExperience`](../../chapters/Hume.lean#L192) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-017)

若在同样撞击下第二球不动仍可设想，可设想者又在形而上学意义上可能，确证却要求一切可能情形中第二球都动，则无此确证。若仅由观念推知须有确证，也不能这样推知。

~~~text
∀ (X : 𝒰) (C P E : X → Prop) (I D : Prop), (∃ x, C(x) ∧ ¬ E(x)) ⟶ (∀ x, C(x) ⟶ P(x)) ⟶ (I ⟶ D) ⟶ (D ⟶ ∀ x, P(x) ⟶ E(x)) ⟶ ¬ D ∧ ¬ I
~~~

**范围**　把撞击固定在所考察的情形之内。由可设想到可能单列为前提，保留了原文用来排除确证的一步。

## 酒桶底的钥匙和皮带

[《论趣味的标准》ST 15–16，Mil 234–236](<https://davidhume.org/texts/empl1/full>)

> an old key with a leathern thong

桑丘的两位亲戚都赞酒好，一位尝出轻微皮味，另一位尝出铁味。桶底发现系着皮带的旧钥匙后，先前招笑的品评有了可查的依据。休谟借此说明分辨微弱或混合性质的细腻。

### HUM-018

推论　[`jointReports`](../../chapters/Hume.lean#L204) · [分章原文与回译](../../../catalog/texts/Hume.md#hum-018)

若第一人报告皮味、第二人报告铁味，桶里找到皮带和钥匙，前者能产生皮味、后者能产生铁味，那么两种味道各有报告者，也各有一件已找到的东西能作它的来源。

~~~text
∀ (Taster Note Object : 𝒰) (reports : Taster → Note → Prop) (found : Object → Prop) (canYield : Object → Note → Prop) (leather iron : Note) (thong key : Object) (first second : Taster), reports(first,leather) ⟶ reports(second,iron) ⟶ found(thong) ⟶ found(key) ⟶ canYield(thong,leather) ⟶ canYield(key,iron) ⟶ ∀ q, q = leather ∨ q = iron ⟶ (∃ j, reports(j,q)) ∧ ∃ o, found(o) ∧ canYield(o,q)
~~~

**范围**　所给是可能来源。两人还尝到了什么、两味是否确由这两件物品产生，要靠别的观察。
