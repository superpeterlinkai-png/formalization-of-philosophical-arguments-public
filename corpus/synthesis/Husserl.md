# 胡塞尔　《观念》第一卷中同一事物的显现与充分给予

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Husserl.md)　·　[完整证明](Husserl.lean)
<!-- /generated -->

胡塞尔绕着桌子走动，桌面上的颜色在一系列不断过渡的色彩感觉中显现。一直被看作不变的那片颜色在桌面上，流变的感觉则是这段知觉体验的实项成分。闭眼再睁眼，新的知觉和记忆联结起来，原来的桌子重新显现。一次知觉的实项成分列得再全，也还要说明，在不断更换的知觉中，同一事物如何带着越来越丰富的规定呈现出来。

到第四篇论理性和现实性，胡塞尔把一件事物的真实存在同它能够得到充分的原初给予联系起来。这就要用到第二篇关于侧面显现的分析和第三篇关于同一个意向对象的分析。每次察看都有一个可继续规定的视域。对空间事物，充分给予具有康德意义上的理念的形式。下文从这个无穷展开的显现系统中选取一条相互印证、能继续深入的进程，考察其中已经得到充实的规定。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["停用世界设定并保留对所见的描述"]
  s1["不同显现中被认作同一的桌子"]
  s2["将后来的规定归给起初所见的对象"]
  s3["原初直观给描述划定的范围"]
  s4["转回旧的侧面"]
  s5["各阶段所得能相互印证"]
  s6["新的充实落在先前未定之处"]
  s7["每段已经完成的显现都有所未尽"]
  s8["无穷进程的统一形式"]
  s0 --> s2
  s1 --> s2
  s2 --> s3
  s2 --> s4
  s2 --> s5
  s4 --> s5
  s1 --> s6
  s5 --> s6
  s3 --> s7
  s6 --> s7
  s2 --> s8
  s7 --> s8
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 悬搁以后所见的事物

### 停用世界设定并保留对所见的描述
<!-- step:suspended -->

[§32，第 56–57 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=70)把自然态度中的世界总设定搁置起来。肯定 x 现实存在的判断和否定它存在的判断都不能在这里充当根据。[§§88–89，第 180–184 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=194)仍可以描述知觉中开花的苹果树。自然中的树会烧掉，在知觉中被意指的树作为这次知觉的意义，无从燃烧。

用 Lₙ 表示到第 n 阶段为止可用的判断，Xₙ 表示被意指的这个对象，Dₙ(i,v) 记录规定 i 已得到值 v 的充实。这里只处理存在判断及关于这些规定的描述 δ。描述的内容还须有相应的给予作根据。

`¬Lₙ(存在 x) ∧ ¬Lₙ(不存在 x) ∧ ∀i v (Lₙ(δ(x,i,v)) ↔ x = Xₙ ∧ Dₙ(i,v))`

<!-- generated -->
用于 [将后来的规定归给起初所见的对象](#将后来的规定归给起初所见的对象)　·　[Lean](Husserl.lean#L41)
<!-- /generated -->

### 不同显现中被认作同一的桌子
<!-- step:samePole -->

[§41，第 73–75 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=87)中，记忆和新的知觉在一次综合中指向原来那张桌子。[§131，第 270 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=284)把这一层同一性从可变的谓词中抽出来，称作可规定的纯 X。这里沿着连续认同的进程取样。每相邻两次的认同来自这种综合，依次传递就能把后来的规定归回最初那个对象。这个推导以相邻的认同为根据，悬搁本身没有提供它。

`(∀k Xₖ₊₁ = Xₖ) → ∀n Xₙ = X₀`

<!-- generated -->
用于 [将后来的规定归给起初所见的对象](#将后来的规定归给起初所见的对象)、[新的充实落在先前未定之处](#新的充实落在先前未定之处)　·　[Lean](Husserl.lean#L47)
<!-- /generated -->

### 将后来的规定归给起初所见的对象
<!-- step:givenAsSuch -->

[§131，第 270–271 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=284)中，纯 X 只能在带着规定的意向意义里被指出。将上一步的同一性代入悬搁后保留下来的描述，便可用 X₀ 指出后来所见的事物。可以归给它的已充实内容仍由当时的 Dₙ 限定。

`Lₙ(δ(X₀,i,v)) ↔ Dₙ(i,v)`

<!-- generated -->
取用 [停用世界设定并保留对所见的描述](#停用世界设定并保留对所见的描述)、[不同显现中被认作同一的桌子](#不同显现中被认作同一的桌子)　·　用于 [原初直观给描述划定的范围](#原初直观给描述划定的范围)、[转回旧的侧面](#转回旧的侧面)、[各阶段所得能相互印证](#各阶段所得能相互印证)、[无穷进程的统一形式](#无穷进程的统一形式)　·　[Lean](Husserl.lean#L52)
<!-- /generated -->

### 原初直观给描述划定的范围
<!-- step:scopeOfIntuition -->

[§24，第 43–44 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=57)要求依照直观所给的样子接受所给者，并且恪守它实际给予的范围。对一组规定 K，Tₙ(K) 表示逐项把它们作为已经充实的规定归给 X₀ 都有根据。尚在期待中的侧面仍可被意指。将它记作已经得到充实才须满足这里的条件。

`Tₙ(K) ↔ ∀P (Dₙ ⊆ P → K ⊆ P)`

<!-- generated -->
取用 [将后来的规定归给起初所见的对象](#将后来的规定归给起初所见的对象)　·　用于 [每段已经完成的显现都有所未尽](#每段已经完成的显现都有所未尽)　·　[Lean](Husserl.lean#L57)
<!-- /generated -->

P 遍及规定和值的配对所能组成的集合。由前一步，K 的每项都落在 Dₙ 内，因而也落在任一包含 Dₙ 的 P 内。反过来取 P 为 Dₙ 本身，便得到描述逐项有据的条件。这里把直观原则中关于范围的要求写成了一个可检验的包含关系。

## 经验的协调与尚待确定的视域

### 转回旧的侧面
<!-- step:canReturn -->

[§44，第 80–82 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=94)写到转回去又会看到旧的侧面。[§143，第 297–298 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=311)在讨论充分给予的理念时，进一步限定所考察的显现连续体。在其中，同一对象始终协调地得到更切近的规定。沿着这样的进程，Dₙ 累计已经得到印证的内容，后一步保留前一步的收获。这一保留容许眼前的侧面不断更换。沿相邻阶段传递下去，在 m 时就仍可把 n 时得到充实的规定归于同一对象。

`(∀k Dₖ ⊆ Dₖ₊₁) → (n ≤ m → ∀i v (Dₙ(i,v) → Lₘ(δ(X₀,i,v))))`

<!-- generated -->
取用 [将后来的规定归给起初所见的对象](#将后来的规定归给起初所见的对象)　·　用于 [各阶段所得能相互印证](#各阶段所得能相互印证)　·　[Lean](Husserl.lean#L67)
<!-- /generated -->

### 各阶段所得能相互印证
<!-- step:coherent -->

[§143，第 298 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=312)所说的进一步确定，让先前未定的地方得到确定。为表达这种协调，i 把所指侧面、时间及精细程度都固定下来，同一阶段同一 i 的已确定值是唯一的。更细的规定另记一项。以 U(i,v) 表示某一步已经得到这一规定。取两项各自得到印证的阶段，先得到的规定可带到较晚的阶段。在那里使用值的唯一性，便得到跨阶段的一致性。

`U(i,v) ≔ ∃n Dₙ(i,v)，∀n i v u [(Dₙ(i,v) ∧ Dₙ(i,u)) → v = u]，∀k [Dₖ ⊆ Dₖ₊₁] ⊢ ∀i v u [(U(i,v) ∧ U(i,u)) → v = u]`

<!-- generated -->
取用 [将后来的规定归给起初所见的对象](#将后来的规定归给起初所见的对象)、[转回旧的侧面](#转回旧的侧面)　·　用于 [新的充实落在先前未定之处](#新的充实落在先前未定之处)　·　[Lean](Husserl.lean#L75)
<!-- /generated -->

[§49，第 91–92 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=105)还考虑了经验之间的冲突彻底无法调和的可能。这里用到的协调性专属于 §143 讨论的理想进程。

### 新的充实落在先前未定之处
<!-- step:stillOpen -->

[§44，第 81 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=95)把「可进一步确定的未定性」的视域保留到经验进程的每一段末尾。这里选取一条持续深入的进程，把这种开放性写作在每个 n 之后总能找到一个 m，那里充实了此前尚未得到的规定和值的配对。允许中间多次重看旧的侧面。这样选取进程是对视域的一种具体表达。

`∀n [Xₙ = X₀]，U = ⋃ₙ Dₙ，∀i v u [(U(i,v) ∧ U(i,u)) → v = u]，∀n ∃m > n ∃i v (Dₘ(i,v) ∧ ¬Dₙ(i,v)) ⊢ ∀n ∃m > n ∃i v (Xₘ = Xₙ ∧ Dₘ(i,v) ∧ ∀u ¬Dₙ(i,u))`

<!-- generated -->
取用 [不同显现中被认作同一的桌子](#不同显现中被认作同一的桌子)、[各阶段所得能相互印证](#各阶段所得能相互印证)　·　用于 [每段已经完成的显现都有所未尽](#每段已经完成的显现都有所未尽)　·　[Lean](Husserl.lean#L82)
<!-- /generated -->

先前若已给这个 i 以任何确定值 u，跨阶段的一致性就使 u 等于 v。这样一来，这一配对在 n 时已经得到。故在所选进程中，新充实的这一项先前确实还没有定值。

## 充分给予的理念

### 每段已经完成的显现都有所未尽
<!-- step:noFinalDisplay -->

[§142，第 296 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=310)说到完全充分的原初给予时，要求意指中预示的规定无一仍然敞开，且都得到原初充实。就所考察的进程而言，若某阶段能把 U 整个说成已经充实，按直观限定的范围，U 就全在 Dₙ 中。上一步却在同一对象上给出了迟至 m 才得到、在 n 时还未确定的一项。

`∀n ¬Tₙ(U)`

<!-- generated -->
取用 [原初直观给描述划定的范围](#原初直观给描述划定的范围)、[新的充实落在先前未定之处](#新的充实落在先前未定之处)　·　用于 [无穷进程的统一形式](#无穷进程的统一形式)　·　[Lean](Husserl.lean#L90)
<!-- /generated -->

### 无穷进程的统一形式
<!-- step:adequateAsIdea -->

[§§143–144，第 297–298 页](https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=311)把空间事物的充分给予规定为一个受本质法则支配的连续显现系统的理念。沿这里选取的进程，凡包含各段所得的集合 K 都包含 U，反过来亦然。若某个 Dₙ 已囊括全部阶段的所得，取 K 为这个 Dₙ，便能把 U 全部作为已充实的内容来描述，与上一步相冲突。

`(∀K ((∀n Dₙ ⊆ K) ↔ U ⊆ K)) ∧ ¬∃n ∀m Dₘ ⊆ Dₙ`

<!-- generated -->
取用 [将后来的规定归给起初所见的对象](#将后来的规定归给起初所见的对象)、[每段已经完成的显现都有所未尽](#每段已经完成的显现都有所未尽)　·　[Lean](Husserl.lean#L96)
<!-- /generated -->

胡塞尔强调，关于无穷的理念本身可被洞见，洞见它无须把无穷进程实际走完。U 只汇集一条进程中先后得到充实的规定。形式推导说明这一系列所得能够统一表达，且任何已完成的一段都不能穷尽它。原书所说的理念还涉及各种可能进程组成的多维连续体以及这种理念特有的明见性。§142 关于真实存在与可充分给予性的双向关联仍是理解这段论述的根据。
