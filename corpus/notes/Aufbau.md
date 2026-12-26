# 卡尔纳普的相似圈、质类和视野位置

[卡尔纳普章](../systems/Carnap.md) · [本篇 Lean 证明](checks/Aufbau.lean) · [原有模型和定义](../PhilosophyLean/LanguageConstruction.lean)

《世界的逻辑构造》§81 要从体验之间的局部相似认出在各次体验中重复出现的质。§88 又要从不同视觉质的互斥关系认出视野位置。两处都用到圈。取一类内部两两相关的项，若任何能同全类各项发生这种关系的项都已在内，就称它为圈。取圈以后，质类靠对照诸圈的交叠来定，位置则靠除去兼属别圈的项来定。交叠处保留了什么，决定着哪些项能在后面的构造中接起来。

## §112 的逐项排除

[§81，第 115 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=68) 以两个条件给出质类的定义。[§112，第 153 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=87) 把其中的「相当部分」写成一项比例，分母取候选类 K 的大小。

1. 每个相似圈只要收进 K 的相当部分，就必须收进整个 K。公式用超过半数，文字改述包括恰好一半。比例以 K 非空为前提。
2. 对每个 K 以外的体验 x，至少要找出一个收进整个 K 却没收进 x 的圈。

第二条的逻辑作用可以准确说成 **K 等于所有覆盖它的圈的交集**。从 K 取出的一项自然在每个这样的圈内。若交集里还有一项在 K 外，按第二条至少有一个参与相交的圈不收它，和它在交集中矛盾。反过来，一项既在交集外，就有一个参与相交的圈不收它。见 `intersectionCriterion`。

在主库第 3496–3498 项中，六次体验只形成两个圈，L＝{0,1,2} 和 R＝{2,3,4,5}。取左圈 K＝L，右圈只收它的三分之一，左圈自己排掉所有外项。取交集 K＝{2}，每一圈都收进全部，左圈排掉 3、4、5，右圈排掉 0、1。两个候选同时满足两条，彼此却有严格包含。§81 为第二条提出的极大性要求因而值得另列。主库第 3274 项进一步证明，留下交集时它在两个大圈间接成一条质的相似链，若只取极大者，这条联系就断了。

### §114 的 L4

[第 154 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=88) 把两个质类间的相似 Aq 定为跨类任取两次体验皆局部相似。要求 Aq 自反，等于要求每个质类内部每对体验都局部相似。

只要有一个类外体验，第二条就已经给出一个覆盖这个类的圈。**唯一需要另验的是全域类**。若把全域也用作 K，便没有任何外项。只要原关系有一对不相似的体验，全域就无法整个落在任何圈里。这时它反会在所有圈都太小、达不到第一条门槛时通过两个条件。两步的充要条件分别见 `onlyUniversalCase`、`noLargeCircle`。

主库第 3311 项把六次体验分成三对，每对各有一条定向的相似回忆。得到的三个圈分别只有两项，达不到全域的一半，正好落在这种情形。主库的 `QualityTest` 单独保留两条条件，`Quality` 再要求非空且有圈覆盖。后一项可以从 §112 所述的切分操作理解，核验依定义得到的结果时须明说这个增补。

## §119 代回后的一处变量

[§119，第 159 页，式 (3)、(5)](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=90) 要把「α 与 β 是质类」中的质类记号换回它的定义。§112 中被检验的类原来记作 α。到了 §119，两边都有待检验的质类，定义中的候选类另记 ζ，须先后代入 α 和 β。检查外项 x 时，印出的字母有一处仍是 α。

| 检查的候选 ζ | 所要排除的 x | 照 §119 印字，圈 δ 要收进 | 依 §112 逐次代入，圈 δ 要收进 |
| --- | --- | --- | --- |
| α | α 之外的项 | α | α |
| β | β 之外的项 | α | β |

差异只在第二行。若 β 之外的每个 x 都须有包含 α 的圈把它排掉，便不可能有 x 同时属于 α 而不属于 β。因此 **α 包含于 β**。只要 α 已通过自己的排除检验，这个包含关系也就足够了，因为 β 外面的项此时也在 α 外面。`mixedExclusion` 证明这两个方向，`printedTest` 把它们代回其余检查均未改变的式子。此处的 ⊂ 沿用原书的包含写法，允许相等。

如果 α、β 都已是有圈覆盖的合格质类，照印字所得的关系就恰好是包含关系。由 α 包含于 β 可知两类各取一项都落在 β 的覆盖圈里，自动满足交叉相似的要求。沿这个关系取链仍只得到包含，因为包含本来就传递。见 `printedOnQualities` 和 `printedChain`。

重回 L 和 {2} 的例子。按 §114，从两个类各取一项总都在 L 里，所以两个方向都相似。照印字只能从 {2} 走到 L，沿任意长的链都不能由 L 返回 {2}。`asymmetricReading` 对超过一半和至少一半两种门槛都证明了这个结果。把圈须收进的项统一写回 ζ，才会在第二行随 β 一起替换。`restored` 对每一对合格质类证明这样得到 §114 的 Aq。主库第 3323–3325 项采取这种读法。

[§121，第 161 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=91) 把 Er 改作变元 R 来写推导关系，[§155，第 208 页，式 (2)、(3)](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=115) 以 L6 试作唯一描述，两处都沿用了 α ⊂ δ。上述结果只识别这处代入对关系的影响。L6 的经验真假、维数的测定以及有根据性是否足以唯一指认 Er，各有另外的条件。

## §88 同一位置与不共现

[第 123 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=72) 说，同一视野位置上的不同质不会同时出现。两种质若相同或从不共现，就记作 Fre。相异位置上的质也可能恰好没有同时出现过。[第 124 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=73) 开头却把 Fre 圈称作与所求位置类相同或为其子类。随后的段落又考虑一个别处的质被误收进来，使圈大于原来位置类的可能。

暂把每种质的实际位置给定，用来核验能否从出现记录认回来。一个圈若完全落在某个实际位置类内，该类的其他质就都同圈内各质满足 Fre。圈已经极大，这些质必然都在圈内。因此这种情况下圈已经是整个位置类，连真子类也不会有。见 `noProperSubcircle`。

能保证每个圈都只落在一处的条件，在有限域内恰是 **任何两个位置不同的质都至少共现过一次**。共现当然会阻止这对质进入同一 Fre 圈。反过来，若有一对异位质从未共现，以它们为起点，沿清单逐项尝试添加同所有已收项都满足 Fre 的质。原来不能加入的点在扩张后仍不能加入。清单走完就得到跨位置的圈。见 `pairInCircle` 和 `circlesWithinPlaces`。

`mixedCircle` 使用主库第 3281 项的记录，并补上待核对的位置。第一次，甲处见 A，乙处见 C。第二次，甲处见 B，乙处空。A、B 从不共现，B、C 也从不共现，A、C 却同时出现过。两个圈是 {A,B} 和 {B,C}。第二圈把 B 加到了实际只有 C 的乙处。甲处一直都有质出现，甲类自己也确实是圈，仍挡不住 B 在别的圈里重现。

[§117，第 156–157 页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=89) 对各圈扣去它与其他圈共有的项。这个例子会留下 {A}、{C}，B 暂时无位。扣除之后的两个余类才分别落在甲、乙各一处。若把第 124 页开头的包含方向用于扣除之前的整圈，就需要上面那项很强的共现条件。书中对误纳条件和归属未定的讨论已经容许更稀疏的记录。

## 版本

以上页数依德文本印页。链接指向汉堡 Felix Meiner [1966 年第三版，版权页](https://archive.org/download/RudolfCarnapDerLogischeAufbauDerWeltPrint/Rudolf_Carnap_Der_logische_Aufbau_der_Welt-Print.pdf#page=2)，该页标明此版未改动。另核了卡内基梅隆大学项目所收 [1928-1 德文重排稿第 159 页](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=50)，式 (3) 同样有 α。重排稿[第 124 页](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=15)开头引 §73 并用抽象类的名称，1966 年页图该处引 §71 并用相似类的名称。两处的包含方向相同。未直接见到 1928 年初次印刷的页图，以上不推定具体字样在哪一次排印中形成。
