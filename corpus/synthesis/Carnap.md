# 卡尔纳普　《世界的逻辑构造》从相似回忆到色体三维命题的回译

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Carnap.md)　·　[完整证明](Carnap.lean)
<!-- /generated -->

[§2](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=13>) 把概念的构造规定为一项有通则的翻译工作。给定高一层对象的说法，要能用较低层对象的说法替换它，逐层回译，直到最初的基本概念。第四部给出这样的构造，又把「色体是三维的」沿同一套定义译回去。定义规定了要检验的关系。断言是否为真还要由经验决定。后来卡尔纳普构造物理空间，又用到这组定义中的邻位关系。每一观察点所配的视线须尽量保存该次体验中各位置的邻接次序。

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
  s6["从视觉质的圈中取出位置"]
  s7["同一质所属的位置唯一"]
  s8["两个位置的邻接组成视野"]
  s9["视野二维的经验命题"]
  s10["在共同邻位上辨认邻位同色"]
  s11["相同的邻位和相同的相似质"]
  s12["从邻位同色的链取得颜色类"]
  s13["从视野位置构造同色和邻色"]
  s14["色体三维命题的真值在回译中保持"]
  s15["回译中的基本关系只经部分相似起作用"]
  s16["先后由有方向的回忆链接成"]
  s17["暂定时间次序中没有链相连的体验"]
  s18["逆关系中的链"]
  s19["色体命题保持时仍能辨别先后"]
  s20["同一体验在同一位置至多有一个视觉感觉"]
  s21["由视觉感觉到位置的配属是部分一一的"]
  s22["两次体验中同一对位置所配的视线"]
  s23["由经验命题指认基本关系还需要唯一性"]
  s24["回忆的先后方向给出对唯一性的检验"]
  s0 --> s1
  s1 --> s2
  s1 --> s3
  s3 --> s4
  s3 --> s5
  s4 --> s5
  s5 --> s6
  s6 --> s7
  s3 --> s8
  s6 --> s8
  s8 --> s9
  s3 --> s11
  s8 --> s11
  s10 --> s11
  s5 --> s12
  s11 --> s12
  s3 --> s13
  s12 --> s13
  s13 --> s14
  s3 --> s15
  s13 --> s15
  s14 --> s15
  s16 --> s17
  s15 --> s19
  s16 --> s19
  s18 --> s19
  s6 --> s20
  s7 --> s21
  s20 --> s21
  s8 --> s22
  s15 --> s23
  s23 --> s24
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
取用 [借圈与圈的交叠划出质类](#借圈与圈的交叠划出质类)　·　用于 [相似链划出感觉类](#相似链划出感觉类)、[依五维的排列选出视觉质](#依五维的排列选出视觉质)、[两个位置的邻接组成视野](#两个位置的邻接组成视野)、[相同的邻位和相同的相似质](#相同的邻位和相同的相似质)、[从视野位置构造同色和邻色](#从视野位置构造同色和邻色)、[回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　[Lean](Carnap.lean#L45)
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
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[相似链划出感觉类](#相似链划出感觉类)　·　用于 [从视觉质的圈中取出位置](#从视觉质的圈中取出位置)、[从邻位同色的链取得颜色类](#从邻位同色的链取得颜色类)　·　[Lean](Carnap.lean#L91)
<!-- /generated -->

## 视野与色体的构造

### 从视觉质的圈中取出位置
<!-- step:positionClasses -->

[§117 印本第 156 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=47>)对选出的视觉质给出一种关系 Fre。两质相同，或它们没有共同的基本体验，就相联。依此关系取圈族 B(V)。从每个圈 k 中去掉也在别圈的质，记余下的类为 rₖ。所有非空的 rₖ 组成位置族 P(V)。这一步把开头由体验的相似关系取圈的方法用到视觉质上，关系改成了 Fre。用 V 表示在质与感觉类上直接选出的视觉域，V_R 是前面由基本关系回译所得的域。

`rₖ ≔ k∖⋃{l∈B(V) ∣ l ≠ k}，P(V) ≔ {rₖ ∣ k∈B(V) ∧ rₖ ≠ ∅}，V = V_R ⊢ P(V) = P(V_R)`

<!-- generated -->
取用 [依五维的排列选出视觉质](#依五维的排列选出视觉质)　·　用于 [同一质所属的位置唯一](#同一质所属的位置唯一)、[两个位置的邻接组成视野](#两个位置的邻接组成视野)、[同一体验在同一位置至多有一个视觉感觉](#同一体验在同一位置至多有一个视觉感觉)　·　[Lean](Carnap.lean#L101)
<!-- /generated -->

### 同一质所属的位置唯一
<!-- step:onePosition -->

[§117 对例外情形的说明](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=48>)保留了有些视觉质仍未分得位置的可能。若 α 确实属于两个位置，先用前式把它们都放到同一圈族中。α 留在第一个圈的余类里，便不能属于另一个不同的圈。两圈相同，余类也就是同一位置。这说明了扣去重叠部分的作用。

`X∈P(V) ∧ Y∈P(V_R) ∧ α∈X ∧ α∈Y ⊢ X = Y`

<!-- generated -->
取用 [从视觉质的圈中取出位置](#从视觉质的圈中取出位置)　·　用于 [由视觉感觉到位置的配属是部分一一的](#由视觉感觉到位置的配属是部分一一的)　·　[Lean](Carnap.lean#L106)
<!-- /generated -->

### 两个位置的邻接组成视野
<!-- step:visualField -->

[§117 印本第 157 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=48>)从位置类 X、Y 中各取一质，只要有一对相似的质就构成邻位。记 N(T,V)(X,Y) 为 X、Y 都在 P(V) 中且 ∃α∈X ∃β∈Y T(α,β)。卡尔纳普称这一邻接次序为视野。先用位置族的等式，再把 Aq 换成 T_R，邻接的两个条件都得以回译。

`P(V) = P(V_R)，Aq = T_R ⊢ N(Aq,V) = N(T_R,V_R)`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[从视觉质的圈中取出位置](#从视觉质的圈中取出位置)　·　用于 [视野二维的经验命题](#视野二维的经验命题)、[相同的邻位和相同的相似质](#相同的邻位和相同的相似质)、[两次体验中同一对位置所配的视线](#两次体验中同一对位置所配的视线)　·　[Lean](Carnap.lean#L119)
<!-- /generated -->

### 视野二维的经验命题
<!-- step:fieldLaw -->

[§117 的 L5](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=48>)说依邻位所规定的邻域关系，位置的排列有齐性维数二。上式确定了要用来测定维数的关系，所以对它作同一维数判断，直接式与回译式必定同值。要在左边断定维数确实为二，还须对邻位清单作经验检验。

`D₂(N(Aq,V)) ↔ D₂(N(T_R,V_R))`

<!-- generated -->
取用 [两个位置的邻接组成视野](#两个位置的邻接组成视野)　·　[Lean](Carnap.lean#L125)
<!-- /generated -->

### 在共同邻位上辨认邻位同色
<!-- step:commonNeighbour -->

[§118](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=48>)用到了刚才构成视野的同一个 N。取相邻位置 X、Y 上的质 α、β，再取与两边都相邻的位置 Z。在 Z 中与 α 相似的质若恰好也是与 β 相似的那些质，便有了邻位同色。写 J(T,V)(α,β) 表示这个关系。把三个位置各自须满足的条件同它们之间的三次相似见证合起来，正好得到三项邻位关系。

`J(T,V)(α,β) ↔ ∃X Y Z [N(X,Y) ∧ N(X,Z) ∧ N(Y,Z) ∧ α∈X ∧ β∈Y ∧ ∀δ∈Z (T(δ,α) ↔ T(δ,β))]，其中 N = N(T,V)`

<!-- generated -->
用于 [相同的邻位和相同的相似质](#相同的邻位和相同的相似质)　·　[Lean](Carnap.lean#L130)
<!-- /generated -->

### 相同的邻位和相同的相似质
<!-- step:localComparison -->

[§118 对 Glfarbnb 的规定](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=48>)两次用到质的相似。找出三个位置时，Aq 已经通过 N 起作用。比较共同邻位上的两组质时，还得直接检验每个 δ 与 α、β 的相似。第一处用视野的等式替换三次，第二处再用 Aq 的等式，便得到同一个邻位同色关系。

`N(Aq,V) = N(T_R,V_R)，Aq = T_R ⊢ J(Aq,V) = J(T_R,V_R)`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[两个位置的邻接组成视野](#两个位置的邻接组成视野)、[在共同邻位上辨认邻位同色](#在共同邻位上辨认邻位同色)　·　用于 [从邻位同色的链取得颜色类](#从邻位同色的链取得颜色类)　·　[Lean](Carnap.lean#L140)
<!-- /generated -->

### 从邻位同色的链取得颜色类
<!-- step:colourClasses -->

[§118 对 Glfarb 与 farbe 的规定](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=49>)沿邻位同色接成链，由同色关系形成颜色类。以下 C(T,V) 是从视觉质 α 出发得到的这些类的全体。这里沿用本项目对 §104 规则 5 的读法，将视觉质同自身相联，恒等步限于 V。于是尚未分得位置的视觉质也能与自身同色。现在 V 和每一步所用的 J 都已回译，故从同一起点能够到达的各质也完全相同。

`V = V_R，J(Aq,V) = J(T_R,V_R) ⊢ C(Aq,V) = C(T_R,V_R)`

<!-- generated -->
取用 [依五维的排列选出视觉质](#依五维的排列选出视觉质)、[相同的邻位和相同的相似质](#相同的邻位和相同的相似质)　·　用于 [从视野位置构造同色和邻色](#从视野位置构造同色和邻色)　·　[Lean](Carnap.lean#L152)
<!-- /generated -->

### 从视野位置构造同色和邻色
<!-- step:colourOrder -->

[§118 印本第 158 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=49>)将前面规定邻位的办法用来规定邻色。从两个颜色类中各取一质，只要能取到相似的一对，两类便是邻色。用 H(T,V) 表示由此在 C(T,V) 上得到的关系。卡尔纳普称按这个关系排列的颜色为色体。颜色类的等式使我们能够换掉取质的范围，Aq 的等式又容许在每对质上使用 T_R。

`Nbfarb_R = H(T_R,V_R)`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[从邻位同色的链取得颜色类](#从邻位同色的链取得颜色类)　·　用于 [色体三维命题的真值在回译中保持](#色体三维命题的真值在回译中保持)、[回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　[Lean](Carnap.lean#L163)
<!-- /generated -->

## 把经验命题译回基本关系

### 色体三维命题的真值在回译中保持
<!-- step:translateLaw -->

[§§118–119](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=49>) 把邻色次序具有齐性维数三的经验命题记作 L6。把中间关系 T 和由视觉质形成的位置候选圈族 b 留作变元，用等式分别规定它们。若 L6 成立，取前面构造出的 T_R 和圈族即可。若有满足所列等式的 T、b，把两个定义依次代回，便得原来的 L6。以下 H_b 表示在 H 的构造中直接用 b 取余类，V(T) 依 T 的连通分量与 D₅ 选视觉质，B(T) 为这些质上的圈族。D₃ 与 D₅ 均作为固定判据保留。

`D₃(Nbfarb_R) ↔ ∃T b (T = T_R ∧ b = B(T) ∧ D₃(H_b(T,V(T))))`

<!-- generated -->
取用 [从视野位置构造同色和邻色](#从视野位置构造同色和邻色)　·　用于 [回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　[Lean](Carnap.lean#L170)
<!-- /generated -->

### 回译中的基本关系只经部分相似起作用
<!-- step:factorsThroughSimilarity -->

[§119 式（5）](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=90>) 的回译式记作 L(R)。逐层查看，R 在这一路构造中先生成 A_R，此后的圈、质类、相似链都只用这个结果。把这项观察用于两个给出同一部分相似关系的清单，逐次替换直到色体时，回译式的真值仍相同。§120 构造暂定时间次序时却直接使用有方向的 Er，因而此处的推论仅限于上面的视觉构造。

`A_R = A_S → (L(R) ↔ L(S))`

<!-- generated -->
取用 [让质类本身成为相似关系的两项](#让质类本身成为相似关系的两项)、[从视野位置构造同色和邻色](#从视野位置构造同色和邻色)、[色体三维命题的真值在回译中保持](#色体三维命题的真值在回译中保持)　·　用于 [色体命题保持时仍能辨别先后](#色体命题保持时仍能辨别先后)、[由经验命题指认基本关系还需要唯一性](#由经验命题指认基本关系还需要唯一性)　·　[Lean](Carnap.lean#L178)
<!-- /generated -->

## 暂定的时间次序与基本关系的方向

### 先后由有方向的回忆链接成
<!-- step:earlierInTime -->

[§120](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=51>)直接用 Er 的链给出暂定时间次序。记 x ≺ᵣ y 为至少经过一条 R 边从 x 到 y。两条链可接成一条，因而次序有传递性。卡尔纳普还要求这一次序非自反。把这一要求记作 Acy(R)。若去、回两条链都存在，接合便会回到起点。[第 161 页开头](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=52>)把完整时间序列的构造留到引入外界事件的规律之后。

`Acy(R) ≔ ∀x ¬(x ≺ᵣ x)，Acy(R) ⊢ (∀x y z [(x ≺ᵣ y ∧ y ≺ᵣ z) → x ≺ᵣ z]) ∧ (∀x y [x ≺ᵣ y → ¬(y ≺ᵣ x)])`

<!-- generated -->
用于 [暂定时间次序中没有链相连的体验](#暂定时间次序中没有链相连的体验)、[色体命题保持时仍能辨别先后](#色体命题保持时仍能辨别先后)　·　[Lean](Carnap.lean#L188)
<!-- /generated -->

### 暂定时间次序中没有链相连的体验
<!-- step:provisionalOrder -->

[§120，第 160–161 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=51>)还明确断定有些基本体验对在两个方向上都没有 Er 链。下式用 G 记这项另由原书给出的断定。完整的时间序列关系 Z 除传递性与非自反性，还要求任意两个不同项有一个在另一个之前。把 G 所指的体验对代入最后一项，就从已构造的次序中找到了不满足序列条件的地方。

`G ≔ ∃x y [x ≠ y ∧ ¬(x ≺ᵣ y) ∧ ¬(y ≺ᵣ x)]，Acy(R)，G ⊢ 传递(≺ᵣ) ∧ 非对称(≺ᵣ) ∧ ¬Z(≺ᵣ)`

<!-- generated -->
取用 [先后由有方向的回忆链接成](#先后由有方向的回忆链接成)　·　[Lean](Carnap.lean#L199)
<!-- /generated -->

### 逆关系中的链
<!-- step:reversedTime -->

按 [§120 的 Er 链](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=51>)逐次展开。若单有一对 Rxy，逆关系就有 y 到 x 的一步。若原链由两段接成，便将后一段的逆链先放，再接前一段的逆链。由此得到的变化只依链的构成，与维数判据无关。

`x ≺ᵣ y ⊢ y ≺ᵣ⁻¹ x`

<!-- generated -->
用于 [色体命题保持时仍能辨别先后](#色体命题保持时仍能辨别先后)　·　[Lean](Carnap.lean#L208)
<!-- /generated -->

### 色体命题保持时仍能辨别先后
<!-- step:sameLawDifferentTime -->

把 [§119 的视觉回译和 §120 的时间规定](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=51>) 合起来读，可以检验两个构造各自保留了 Er 中的哪些联系。对调所有编号对，Ae 不变，故 L 同值。取原来的一步 x Er y。若仍能沿逆关系从 x 到 y，按上面的链反转便有原关系中 y 到 x 的链，与暂定次序的非对称性冲突。这项合读所得的结论以下用于理解 §155 所要求的唯一性。

`Acy(R) ∧ Rxy ⊢ (L(R) ↔ L(R⁻¹)) ∧ x ≺ᵣ y ∧ ¬(x ≺ᵣ⁻¹ y)`

<!-- generated -->
取用 [回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)、[先后由有方向的回忆链接成](#先后由有方向的回忆链接成)、[逆关系中的链](#逆关系中的链)　·　[Lean](Carnap.lean#L214)
<!-- /generated -->

## 视觉和时间进入物理空间的构造

[§126 第 4、5 条](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=58>)把 §120 的暂定次序和 §117 的邻位用在同一项配属工作里。基本体验配给观察点，有 Er 链从一个体验通到另一个，后一观察点的时间坐标就要更大。视觉感觉则配给从相应观察点射出的视线。[第 166 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=57>)把这些要求的力度限定为尽可能满足。以下只考察已经配上视线、并满足相应角度要求的部分。

### 同一体验在同一位置至多有一个视觉感觉
<!-- step:singleSensation -->

[§116](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=46>)用体验 x 与包含它的质类 α 这一个有序对表出个别感觉。若 α、β 同在 [§117 的一个位置](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=47>) X，它们必曾同在一个 Fre 圈里，所以两质相同，或者没有共同的体验。一旦给出它们都包含 x，只能取第一项。体验 x 中有感觉落在 X 上，仍须由该次出现的质来说明。

`X∈P(V_R) ∧ α∈X ∧ β∈X ∧ x∈α ∧ x∈β ⊢ α = β`

<!-- generated -->
取用 [从视觉质的圈中取出位置](#从视觉质的圈中取出位置)　·　用于 [由视觉感觉到位置的配属是部分一一的](#由视觉感觉到位置的配属是部分一一的)　·　[Lean](Carnap.lean#L223)
<!-- /generated -->

### 由视觉感觉到位置的配属是部分一一的
<!-- step:oneSight -->

把刚才所得放回 [§126 第 5 条](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=58>) 所用的视觉感觉中。体验 x 固定时，已经分到位置的感觉 (x,α) 只能占一个位置，因为扣去重叠成分后各位置互斥。反过来，这个位置在该次体验中也只能给出 (x,α)。于是比较两次体验中的同一对位置时，只要两次体验在所取位置上确实都有感觉，便能按位置唯一确定各次所配的感觉。两次所取的质类可以不同。

`X∈P(V) ∧ Y∈P(V_R) ∧ α∈X ∩ Y ∧ β∈Y ∧ x∈α ∩ β ⊢ X = Y ∧ α = β`

<!-- generated -->
取用 [同一质所属的位置唯一](#同一质所属的位置唯一)、[同一体验在同一位置至多有一个视觉感觉](#同一体验在同一位置至多有一个视觉感觉)　·　[Lean](Carnap.lean#L232)
<!-- /generated -->

### 两次体验中同一对位置所配的视线
<!-- step:angleAtAssignedRays -->

[第 5 条 a、b 两款](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=58>)把相邻的位置配给夹角小的两条视线，并要求这个条件可以倒过来用。固定已被配属的两个位置 X、Y，记两次体验中相应的夹角为 u、v。按第二款，u 与 v 相同。因此第一次据夹角所作的邻位判断仍适用于第二次。把 N 的回译代入，这个角度条件就能逐项与由 Er 构成的邻位清单核对。第 6 条接着才把颜色赋给相应视线上的世界点。

`[N(Aq,V)(X,Y) ↔ 小(u)] ∧ u = v ⊢ [N(T_R,V_R)(X,Y) ↔ 小(v)] ∧ [小(u) ↔ 小(v)]`

<!-- generated -->
取用 [两个位置的邻接组成视野](#两个位置的邻接组成视野)　·　[Lean](Carnap.lean#L239)
<!-- /generated -->

## 由构造结果指认基本关系

### 由经验命题指认基本关系还需要唯一性
<!-- step:identifyingTheBasis -->

[§§154–155](<https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=115>) 进一步尝试消去 Er。卡尔纳普以容许把 fund 作为逻辑基本概念为条件，试用「满足 L 的唯一有根据的关系」刻画 Er。由上一步，若这一刻画成功，那么在所有有根据的关系中，仅仅给出相同的部分相似关系，就已足以认回 Er。这里 Φ 表示 fund，ι 表达存在且唯一的限定描述。

`Er = ιR (Φ(R) ∧ L(R)) → ∀S (Φ(S) ∧ A_S = A_Er → S = Er)`

<!-- generated -->
取用 [回译中的基本关系只经部分相似起作用](#回译中的基本关系只经部分相似起作用)　·　用于 [回忆的先后方向给出对唯一性的检验](#回忆的先后方向给出对唯一性的检验)　·　[Lean](Carnap.lean#L249)
<!-- /generated -->

### 回忆的先后方向给出对唯一性的检验
<!-- step:reversalTest -->

将 [§110](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=42>) 的定义代入刚得到的必要条件。对调清单所有编号对的方向，A_Er 保持不变。若有一对只按原方向出现，而且逆关系也被承认为有根据的关系，§155 这条特定的描述便选不出唯一的 Er。这是沿原书的回译作的条件检验。逆关系是否也有根据，要由 fund 的解释另行确定。按 §120 保留回忆的方向，会影响基本体验所配的观察点的时间次序。§155 所举的色体三维这一条经验命题却可在反转后仍成立。若要由它单独指认 Er，排除逆关系就得另有根据。

`(∃x y (x Er y ∧ ¬y Er x)) ∧ Φ(Er⁻¹) → ¬(Er = ιR (Φ(R) ∧ L(R)))`

<!-- generated -->
取用 [由经验命题指认基本关系还需要唯一性](#由经验命题指认基本关系还需要唯一性)　·　[Lean](Carnap.lean#L255)
<!-- /generated -->
