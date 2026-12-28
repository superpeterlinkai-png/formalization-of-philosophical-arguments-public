# 罗素的函数极限和连续性

[罗素章](../systems/Russell.md) · [序列本身的连续](Continuity.md) · [补证和反例](checks/Limits.lean) · [第十一章的原有证明](../PhilosophyLean/FregeRussellBooks.lean#L11120)

[《数学哲学导论》第 107 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=119>)从运动物体在相邻时刻所处的位置说起。时间和位置都可用数表示时，能够把允许的位置误差和时间间隔联系起来。推广到一般序列，能直接使用的是各项的先后。页脚指向[《数学原理》卷二 *230–234](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=718>)。那里又明确给出用来比较的定义出自哪里。

## 狄尼从逐点给值到极限条件

[狄尼 1878 年《实变函数论基础》第 36 页](<https://archive.org/download/fondamentiperla01dinigoog/fondamentiperla01dinigoog.pdf#page=53>)先举一个缺项的例子。只说某个量在含零的区间等于 sin(1/x)，还没有给出整个区间上的函数。得给零处另指定一个值，譬如零。有理点给零、无理点给一，则每一点都有了值。区间取得再小，只要有正长度，里面仍同时出现零和一。第 37 页接着问，如此一般的函数还能否用分析的算符写出来。在划分连续情形以前，他先留着这问。

[§30，第 37–38 页](<https://archive.org/download/fondamentiperla01dinigoog/fondamentiperla01dinigoog.pdf#page=54>)取一个有限区间，两个端点都算。每点恰有一个确定值。除非另说，所有值都夹在两个有限数之间。他在这里用 *finita* 特意说明的是全体值有同样的界。到端点则只检查有定义的那一边。

| 位置 | 先给 | 据此找 | 随后要对哪些量检查 |
| --- | --- | --- | --- |
| [意大利文第 37 页](<https://archive.org/download/fondamentiperla01dinigoog/fondamentiperla01dinigoog.pdf#page=54>) | 输出容差 σ > 0 | 输入半径 ε > 0 | 每个绝对值小于 ε 的偏移 δ |
| [吕罗特、舍普 1892 年德文编译本第 50 页](<https://archive.org/download/grundlagenfrei00diniuoft/grundlagenfrei00diniuoft.pdf#page=74>) | σ | ε | 所有这样的 δ |
| [《数学原理》卷二第 724 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=750>)所引这几行 | σ | ε | 所有这样的 δ |
| [《导论》1920 年本第 109 页末](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=121>)至[第 110 页首](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=122>) | σ | ε | 所有这样的 δ |

在内点处要使 |f(a＋δ) − f(a)| < σ。四处纸本的记号顺序相合。[电子转写](<https://www.gutenberg.org/cache/epub/41654/pg41654-images.html#Page_108>)在这里让 δ 担了两种差事，又使 σ 在末尾忽然出现。Lean 的 [prescribedTolerance](../PhilosophyLean/FregeRussellBooks.lean#L11230) 用“t 在 a 的 ε 邻域内”写输入条件。把 δ 换成 t−a，要求的就是逐个 t 检查。证明假定每个规定的邻域含一个中心点在内的开区间，反过来每个这样的区间也含一个规定的邻域。在这一步，两种邻域的编号甚至不必是同一类数。

第 38 页 *non esiste per ogni valore positivo* 还有一处容易改强的否定。把“每个 σ 都能找到 ε”整句否定，有**一个** σ 没有相应的 ε 就够了。[德译第 51 页](<https://archive.org/download/grundlagenfrei00diniuoft/grundlagenfrei00diniuoft.pdf#page=75>) 的 *für jeden positiven Werth ... kein entsprechender* 若按“随便哪一档都失败”读，会出问题。试让函数只在 a 处取一，其余都取零。任一邻域里只要还有别的点，半个单位的容差就保不住。两个单位的容差却处处合格。甚至对狄尼刚规定的有界函数，只要容差大过总变幅，就能找到合格的一档。[failure、wide](checks/Limits.lean#L18) 和 [oneBad](checks/Limits.lean#L380) 把两种范围分开。这里检验可能的读法，不能据德文的词序就断定编译者这样理解。

## 单侧逼近中的上下两类

[第 110–111 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=122>)从左边接近 a，拿任意 y < a 看从 y 到 a 以前，包含 y，除去 a。将每段上某个函数值**不小于** z 的那些 z 收起来，所有段取交得 U。再把不小于改作**不大于**，取交得 V。按书中的叫法，U 是最终截段，V 是最终上截段。U 向下包含，V 向上包含。U ∩ V 叫最终振荡。z 在里面的两个证据可以来自该段不同的点。

卷二[第 692 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=718>)和[第 699 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=725>)先谈自变量一直向后走。凡从某处起容下全部值的一类，用它作一个向下的截段，再将这些段求交。若要改作从左趋近 a，就把变元限在 a 之前。若 z 过了每段的检验，对任一容纳类，总可以去那个终于被容下的尾段找见证。反过来，直接用给定尾段的值域做容纳类即可。[common](checks/Limits.lean#L185)给出等式。这也说明为何一个截段叫作最终截段，却没有要求它的每个成员都曾实际取到。

来算罗素所举的 sin(1/t)。零左边取

    tₙ = −2 / ((2n＋1)π)，n = 0, 1, 2, …

第一项上的值是 −1。倒数随号每次减 π，正弦跟着反号，故这些点轮番得到 −1 和 1。无论从哪里开始截到零以前，这些点从某号起全在段内。因而 U 恰到 1 为止，V 恰从 −1 起，最终振荡含两端和中间各项。[up、arrive、phases](checks/Limits.lean#L256)用 u = −πt/2 作坐标，序倒过来。给定某个正实数下段，取其中一个正比，从它的分母那么大的号起，所有 1/(2n＋1) 都落进这个下段。这个证明不挑有理端点。三角函数的值界、初相和半周期变号在 Lean 中是明列的前提。

现在只在这列点的偶数号给 −1，在其余所有点给 1。两端重复出现的证据原样可用，最终振荡仍然一样大。[twoOnly](checks/Limits.lean#L301) 验出它实际只取两个值。零仍列在最终振荡里面，连一个取值为零的点也找不到。若问有没有一列函数值趋于零，答案也不同。罗素这处的振荡无法直接当作聚值全体。

## 振荡类空了

[第 112 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=124>)说空或只有一项时有确定极限。先看空的两种来由。

1. 在可以从左不断逼近的内点，恒等函数从左趋于 a。任何 z < a 到后来都被越过，z ≥ a 又从来够不着。所以 U 和 V 没有公共项，交界处是 a。
2. 若沿任一条没有末项的值列走，在变元列的尽头添一项 a，到达 a 之前沿用恒等映射。给任一 z，后来就一直高过 z。U 是全体，V 空，域内找不到极限。a 本身另填一个什么值都无济于事。见 [emptyAtIdentity 与 emptyWithoutLimit](../PhilosophyLean/FregeRussellBooks.lean#L11488)。甚至在开实数段内也能安排这样的函数，见 [emptyOnLine](../PhilosophyLean/FregeRussellBooks.lean#L11999)。

第二例取决于值域的边界约定。[第十章](Continuity.md)若按**每一子类**都有边界的约定，全类有上边界，值域有顶。此时无论 U 是什么都有上边界 b。设最终振荡至多一项，给出 l < b，能找 U 中一项 t > l。若 l 也在 V，l、t 都会在交里，产生两项。因此函数值从某处起全都严格超过 l。若给的是 r > b，r 不在 U，故从某处起都小于 r。这正给出单侧极限 b。卷二[第 716 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=742>)也在给每个类取界的条件下讲存在。见 [allClasses](checks/Limits.lean#L196)。

若值列只对非空有上界的子类保证边界，狄尼的有界条件也足够。还可以放松，只要求从某个 y 起到 a 以前值有公共上下界。这就使 U 非空且有上界。见 [limited](checks/Limits.lean#L205) 和 [swingTest](../PhilosophyLean/FregeRussellBooks.lean#L11384)。在普通无端点实数列中，有限极限也会给出这样的局部界。

## 自变量的闭区间与函数值的严格上下界

[第 113 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=125>)把两种方向各分两项。记 b = f(a)。从左趋近 a，凡 l < b，函数值从某处起须全大于 l。凡 r > b，函数值从某处起须全小于 r。右边再各来一遍。这四项里可分别选起点。左右各把两个起点取靠近 a 的一个，于是得 u < a < v，在 u、v **连同端点**之间的每个值都落入 (l,r)。

[卷二第 724–725 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=750>)用开区间让 a 处在中间，却把对函数值的检验施于含两个端点的范围。[第 728 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=754>)还明说 *both included*，对应[第 741 页 *234·64](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=767>)的末式。那里另列输出值在值列中没有紧邻前后项的要求。[《导论》第 115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=127>)说通常取开区间，明说时才包括端点。依此逐项比较会出现三个问题。

* **输入**。若检验含端点的范围，u、v 已能给左右半开尾段作起点。若只检验开区间，要把 u 再向右挪、v 再向左挪才行。自然数上取 a = 1，恒等映射把 (0,2) 中的唯一项放入 (0,2)，却不可能把两端都算上的任一围住 1 的区间送进 (0,2)。见 [closedInput 至 closedFails](checks/Limits.lean#L53)。
* **输出**。要求值不低于 l，与要求值高于 l，在 l 能取到紧靠 b 的前一项时大有出入。若 b 无紧邻项，另取更近的阈值就能换过去。这是[卷二第 725 页式 C](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=751>)下一步的用途。[tighten 和 looseOnly](checks/Limits.lean#L107)给出两边的检验。
* **变元有无值**。卷二的关系像只收一个区间中实际由 R 给出的值，两个端点也要求有值。按《导论》“整个区间中有值”逐项读，还要求中间不缺项。让关系只在左、中、右三点各给同一个值，两端之间的像类包含要求可以成立，但在稠密的变元列里找不到逐点有值的开邻域。若有全函数，再纳入相应的端点条件，两种说法能接通。见 [imageTest、compareGraphs、partialMap](checks/Limits.lean#L335)。这里只比较所说的像类公式，未替卷二重新定义一切部分函数的连续性。

若直接用第 113 页的**严格**阈值，四个边界和 b 相合这一判断还可以放宽。设从左的两个阈值条件成立，要证 U 的上边界是 b。给定 z < b，若 b 就在 U，用 b 作见证。若不在，函数值从某处起都低于 b，同时也会高于 z，在二者之间取这样的一个值 t。因为 t < b，函数值还会终于高过 t，于是 t ∈ U。任一高于 b 的数则都不在 U。逆序另做一次，换趋近方向再做一次。由此得 [localEdge 至 openFour](checks/Limits.lean#L144)。原证明为找 t 让整条值列稠密。这一步可以免去。这里没有把卷二明列的“连续点的值无紧邻项”也一并宣布多余。

## 三个确实出现在印本里的措辞

| 印刷位置 | 读下去会发生什么 | 采用的读法 |
| --- | --- | --- |
| [第 115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=127>)第一段 x P x | 严格序从来没有这种 x，开区间全空 | x P z 且 z P y。[克莱门特的校记](<https://courses.umass.edu/klement/imp/imp.html#appchanges>)另记手稿改笔与 1967 年印本 |
| 同页 *up to and including y* | 每次从开头取到 y。恒等函数若以 x 作阈值，选比 x 更早的 y 就不够高 | [第 110–111 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=122>)、第 113 页和卷二 *231 的方法取从 y 起到 a 以前 |
| [第 116 页首](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=128>) *successors of b* | 连恒等于 b 的函数也得终于大于 b | 按第 113 页第一项，超过刚给定的、比 b 低的那个数 |

见 [literalInterval、prefixConflict、literalSuccessors](../PhilosophyLean/FregeRussellBooks.lean#L11626)。这三处不能都归给电子转写。另有两处确是抄录的差别。第 115 页下部讲最终落进 α 时，纸上印的是 R 的逆域和 Q 的场，往后走用关系 Q，α 是盛放值的类。此处可直接据影印本定读。

## 警察温奇在命令发出前的位置

[第 114 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=126>)借威尔斯的故事区别趋近的位置和发话时的位置。回看[〈能行奇迹的人〉《大西洋版》卷十第 358–360 页](<https://en.wikisource.org/wiki/The_Works_of_H._G._Wells_(Atlantic_Edition)/The_Man_Who_Could_Work_Miracles#pageindex_380>)，先是开花的手杖猛然后退，碰到警察温奇的胫骨。警察走来交涉，指责主人公袭警。主人公一怒之下命他去冥府，继而又把他移到旧金山。罗素把相遇和碰触改写得更便于说极限。原故事没有交代一条能算出接触点的运动曲线。

罗素以 f(t₀) 表示当时的位置，写到这个值时停在一道破折号上。主证 positionAtTheInstant 让时间和位置各成严格全序，对每个早于 t₀ 的时刻，另有时刻严格介于它和 t₀ 之间，f(t₀) 是内点。若它和警察从左趋近的位置不同，开区间连续条件就不成立。给定左极限 b，只把 f(t₀) 改成一个内点 c，若两侧都没有紧邻 t₀ 的时刻，所得函数连续恰好要求 c 等于 b 且右极限也是 b。这里所说的无紧邻项，在相应一侧没有时刻时也成立。[repair](checks/Limits.lean#L223) 和 [positionWithLeftLimit](checks/Limits.lean#L237) 把这一点同狄尼第 38 页的可去间断联系起来。罗素还指出，现实运动通常被假定为连续，但这种假定缺少充分的证据。
