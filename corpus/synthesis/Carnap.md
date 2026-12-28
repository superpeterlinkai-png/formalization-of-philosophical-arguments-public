# 卡尔纳普　《世界的逻辑构造》从相似回忆到色体三维命题的回译

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Carnap.md)　·　[完整证明](Carnap.lean)
<!-- /generated -->

[§2](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=13>) 把概念的构造规定为一项有通则的翻译工作。给定高一层对象的说法，要能用较低层对象的说法替换它，逐层回译，直到最初的基本概念。第四部给出这样的构造，又把「色体是三维的」沿同一套定义译回去。于是可以看清两个环节各自做成了什么。定义给出这项经验断言讲了什么。断言是否为真还要由经验决定。

[§§108–109](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=41>) 中的基本关系 Er 有方向。x Er y 表示经历 y 时，凭记忆认出先前的 x 与它部分相似。作为构造材料，关系只以编号对的清单给出。取 Er 的编号对中出现的全部基本体验为域 E。以下把基本关系留作变项 R，逐层追踪它在回译式中的位置。变动 R 时，计算部分相似所用的恒等关系仍取遍 E，计数仍用同一份列全 E、没有重复的有限清单。若依 §109 要求每个候选关系都以 E 为域，就在末节的资格条件 Φ 中要求 E 的每一项至少在一个编号对中出现。反转各对的方向保持这个条件。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["部分相似给出相似圈"]
  s1["借圈与圈的交叠划出质类"]
  s2["共同落在一个质类中给出部分相同"]
  s3["让质类本身成为相似关系的两项"]
  s4["相似链划出感觉类"]
  s5["依五维的排列选出视觉质"]
  s6["从视野位置构造同色和邻色"]
  s7["色体三维命题的真值在回译中保持"]
  s8["回译中的基本关系只经部分相似起作用"]
  s9["由经验命题指认基本关系还需要唯一性"]
  s10["回忆的先后方向给出对唯一性的检验"]
  s0 --> s1
  s1 --> s2
  s1 --> s3
  s3 --> s4
  s3 --> s5
  s4 --> s5
  s3 --> s6
  s5 --> s6
  s6 --> s7
  s3 --> s8
  s6 --> s8
  s7 --> s8
  s8 --> s9
  s9 --> s10
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 从整体体验中辨出共同的质

### 部分相似给出相似圈
<!-- step:circles -->

[§§110–111](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=42>) 把 R 同它的逆关系和域内的恒等关系合起来，得到部分相似 Ae。一个圈里的体验两两部分相似，任何还能同圈内每一项部分相似的体验也已经在其中。记这个条件为 C_R。取这样的极大类容许同一体验属于几个圈，正好保留准分析要借助的多重相似。

`A_R(x,y) ≔ Rxy ∨ Ryx ∨ x = y，C_R(k) ↔ (∀x y∈k A_R(x,y)) ∧ ∀x ((∀y∈k A_R(x,y)) → x∈k)`

<!-- generated -->
用于 [借圈与圈的交叠划出质类](#借圈与圈的交叠划出质类)　·　[Lean](Carnap.lean#L12)
<!-- /generated -->

### 借圈与圈的交叠划出质类
<!-- step:qualityClasses -->

[§112 第 153 页](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=87>) 要求，若圈 l 已收进 k 中足够大的部分，就须收进整个 k。另外，每个不属 k 的体验都要能由一个包住 k 的圈排除。将两个条件中的圈换成上一步的 C_R，就得到只对体验和体验类作检验的 Q_R。式中 M 表示交集在 k 中的比例达标。印本公式用严格过半，紧接的释文用至少一半，证明分别容纳两种取法，全程沿用所选的一种。

`Q_R(k) ↔ k ≠ ∅ ∧ (∃l∈C_R k ⊆ l) ∧ (∀l∈C_R (M(k,l) → k ⊆ l)) ∧ ∀x∉k ∃l∈C_R (k ⊆ l ∧ x∉l)`

<!-- generated -->
取用 [部分相似给出相似圈](#部分相似给出相似圈)　·　用于 [共同落在一个质类中给出部分相同](#共同落在一个质类中给出部分相同)、[让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)　·　[Lean](Carnap.lean#L18)
<!-- /generated -->

这里把非空和有圈覆盖列出。非空保证比例有意义。有圈覆盖使同一质类内的体验两两相似，下一层要用到这一点。若 k 有类外项，第二个原文条件已能给出这样的圈。若 k 是全域，就不能从排除类外项推出有圈覆盖。这处限定决定了后面的论证适用于哪些候选类。

### 共同落在一个质类中给出部分相同
<!-- step:sharingAQuality -->

[§113](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=88>) 对两个基本体验定义部分相同 Gl。现在只须找出一类满足 Q_R 的体验，其中有 x 也有 y。回代时不必把共同的质另列为基本体验内已给的成分。§116 将体验 x 与一个实际包含它的质类配起来说个别感觉，沿用的正是同一个成员条件。

`Gl(x,y) ↔ ∃k (Q_R(k) ∧ x∈k ∧ y∈k)`

<!-- generated -->
取用 [借圈与圈的交叠划出质类](#借圈与圈的交叠划出质类)　·　[Lean](Carnap.lean#L36)
<!-- /generated -->

### 让质类本身成为相似关系的两项
<!-- step:comparisonOfQualities -->

[§114](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=45>) 转到质与质的相似 Aq。从 k 和 l 中各取一个体验，任意这样的两个体验都要部分相似。按 §112，要对 k 与 l 各自检验成为质类的条件。[§119 印本式（3）和（5）](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=90>) 中第二次代入有仍写 α 的地方。这里依各次代入的候选变项回译，两边各用自己的排除条件。

`Aq(k,l) ↔ Q_R(k) ∧ Q_R(l) ∧ ∀x∈k ∀y∈l A_R(x,y)`

<!-- generated -->
取用 [借圈与圈的交叠划出质类](#借圈与圈的交叠划出质类)　·　用于 [相似链划出感觉类](#相似链划出感觉类)、[依五维的排列选出视觉质](#依五维的排列选出视觉质)、[从视野位置构造同色和邻色](#从视野位置构造同色和邻色)、[回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　[Lean](Carnap.lean#L45)
<!-- /generated -->

## 由质的排列构造视觉

### 相似链划出感觉类
<!-- step:senses -->

[§115](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=46>) 把能由相似的质逐项相接的各项归到同一感觉域。将上一式右边记作 T_R。每条 Aq 链都能变成一条以体验类为项的 T_R 链。反向合并两段链时，接点两边的质类有相同成员，便能认作同一项。T_R(k,k) 靠 k 有圈覆盖成立，所以从 k 出发取正长链也包括 k 本身。以 Fam_R 记全部感觉类。

`Fam_R(U) ↔ ∃k (T_R(k,k) ∧ U = {l ∣ 存在从 k 到 l 的正长 T_R 链})`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)　·　用于 [依五维的排列选出视觉质](#依五维的排列选出视觉质)　·　[Lean](Carnap.lean#L57)
<!-- /generated -->

### 依五维的排列选出视觉质
<!-- step:vision -->

[§115 第 155 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=46>) 从某一感觉类中选出质 k，用的是该类依 Aq 的邻域关系在 k 处为五维这个限定。把感觉类换成 Fam_R，邻域所依的关系换成 T_R，可逐项取得视觉质 V_R。五维判据 D₅ 在两种表述中保持同一解释。某种感觉的排列实际具有这个维数，以及它据此能被认作视觉，都有经验内容。

`V_R(k) ↔ ∃U (Fam_R(U) ∧ k∈U ∧ D₅(T_R,U,k))`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[相似链划出感觉类](#相似链划出感觉类)　·　用于 [从视野位置构造同色和邻色](#从视野位置构造同色和邻色)　·　[Lean](Carnap.lean#L91)
<!-- /generated -->

### 从视野位置构造同色和邻色
<!-- step:colourOrder -->

[§§117–118](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=47>) 先用视觉质的「相同或没有共同体验」关系取圈，扣掉兼属别圈的成员。每个非空余类给出一个位置。两个位置各有一质彼此相似，就能算作邻位。有些视觉质仍可能没有确定的位置。

在两个邻位上分别取质 α、β，再看一个共同的邻位。在这个位置中，与 α 相似的各质若恰是与 β 相似的各质，就有了邻位同色。沿此关系接成链，取同色类，最后以两类间有相似质规定邻色。以下用 H(T,V) 合记这一连串由质的相似关系 T 和视觉质域 V 定出的邻色关系。取同色链时，恒等步限于视觉质。前两步的等式容许把构造中每次出现的 T、V 都换回下层的表达。

`Nbfarb_R = H(T_R,V_R)`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[依五维的排列选出视觉质](#依五维的排列选出视觉质)　·　用于 [色体三维命题的真值在回译中保持](#色体三维命题的真值在回译中保持)、[回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　[Lean](Carnap.lean#L99)
<!-- /generated -->

## 把经验命题译回基本关系

### 色体三维命题的真值在回译中保持
<!-- step:translateLaw -->

[§§118–119](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=49>) 把邻色次序具有齐性维数三的经验命题记作 L6。把中间关系 T 和由视觉质形成的位置候选圈族 b 留作变元，用等式分别规定它们。若 L6 成立，取前面构造出的 T_R 和圈族即可。若有满足所列等式的 T、b，把两个定义依次代回，便得原来的 L6。以下 H_b 表示在 H 的构造中直接用 b 取余类，V(T) 依 T 的连通分量与 D₅ 选视觉质，B(T) 为这些质上的圈族。D₃ 与 D₅ 均作为固定判据保留。

`D₃(Nbfarb_R) ↔ ∃T b (T = T_R ∧ b = B(T) ∧ D₃(H_b(T,V(T))))`

<!-- generated -->
取用 [从视野位置构造同色和邻色](#从视野位置构造同色和邻色)　·　用于 [回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　[Lean](Carnap.lean#L105)
<!-- /generated -->

### 回译中的基本关系只经部分相似起作用
<!-- step:factorsThroughSimilarity -->

[§119 式（5）](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=90>) 的回译式记作 L(R)。逐层查看，R 在这一路构造中先生成 A_R，此后的圈、质类、相似链都只用这个结果。把这项观察用于两个给出同一部分相似关系的清单，逐次替换直到色体时，回译式的真值仍相同。§120 构造暂定时间次序时却直接使用有方向的 Er，因而此处的推论仅限于上面的视觉构造。

`A_R = A_S → (L(R) ↔ L(S))`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[从视野位置构造同色和邻色](#从视野位置构造同色和邻色)、[色体三维命题的真值在回译中保持](#色体三维命题的真值在回译中保持)　·　用于 [由经验命题指认基本关系还需要唯一性](#由经验命题指认基本关系还需要唯一性)　·　[Lean](Carnap.lean#L113)
<!-- /generated -->

### 由经验命题指认基本关系还需要唯一性
<!-- step:identifyingTheBasis -->

[§§154–155](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=115>) 进一步尝试消去 Er。卡尔纳普以容许把 fund 作为逻辑基本概念为条件，试用「满足 L 的唯一有根据的关系」刻画 Er。由上一步，若这一刻画成功，那么在所有有根据的关系中，仅仅给出相同的部分相似关系，就已足以认回 Er。这里 Φ 表示 fund，ι 表达存在且唯一的限定描述。

`Er = ιR (Φ(R) ∧ L(R)) → ∀S (Φ(S) ∧ A_S = A_Er → S = Er)`

<!-- generated -->
取用 [回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　用于 [回忆的先后方向给出对唯一性的检验](#回忆的先后方向给出对唯一性的检验)　·　[Lean](Carnap.lean#L123)
<!-- /generated -->

### 回忆的先后方向给出对唯一性的检验
<!-- step:reversalTest -->

将 [§110](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=42>) 的定义代入刚得到的必要条件。对调清单所有编号对的方向，A_Er 保持不变。若有一对只按原方向出现，而且逆关系也被承认为有根据的关系，§155 这条特定的描述便选不出唯一的 Er。这是沿原书的回译作的条件检验。逆关系是否也有根据，要由 fund 的解释另行确定。这里同时看到了回译的效力及其用于指认时的要求。较高层的经验命题可以逐层译回，只凭它认回原关系，还要保证没有另一条合资格的关系给出同一结果。

`(∃x y (x Er y ∧ ¬y Er x)) ∧ Φ(Er⁻¹) → ¬(Er = ιR (Φ(R) ∧ L(R)))`

<!-- generated -->
取用 [由经验命题指认基本关系还需要唯一性](#由经验命题指认基本关系还需要唯一性)　·　[Lean](Carnap.lean#L129)
<!-- /generated -->
