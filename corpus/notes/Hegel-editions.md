# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记

先按作品、段号和印本页码找文字，再核对一句话前面有什么动词、谁在发言、后面保留什么条件。以下 GW 指《黑格尔全集》卷次和书页，影印链接的数字另指 PDF 中的影像序号。检读 GW 用 [Giuliano Infantino, Digitale Hegel-Edition, hegel.idealismedition.com](https://hegel.idealismedition.com/)，据 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 标明数据库来源。该电子版说明其正文为机器采集、编码，不含 GW 的校勘资料。这里按页检出公版原文，合并断行、摘录少量标识词，并逐处另写中文和符号重构。要追究电子文本的缺行从何而来，仍须回到相应版次的纸本或影印。

## 纯有与纯无的过渡已经发生

翻到 [1812 年本第 25 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=67)「C. Werden」。在说纯有与纯无相同之后，黑格尔立即收回一句容易误解的话中的动词时态。读「nicht übergeht, – sondern übergegangen ist」时，要把两个方向都带入这个完成式。他接着还说，两者绝对有别，每一个都立即在其对方中消逝。[GW 11，44 页](https://hegel.idealismedition.com/text?work=gw-11#page-58)和[第二版 GW 21，69 页](https://hegel.idealismedition.com/text?work=gw-21#page-77)都能核到这一处。不能据这处相同，把早本往下的段落号和例证全套移到后本。

[noCriterion](../PhilosophyLean/HegelLogicSystem.lean#L118)从两者同样没有规定得到所列内容的一致。第 44 页把这种一致、两者的区别以及每一方都立即消逝在另一方中的运动连在一起。[vanishingInTheOther](checks/WdL.lean#L18)从两者相异、各自无规定且彼此消逝出发，推出它们的内容同样空无规定，并分别指出每一方所消逝于其中的另一方。到[第 57 页](https://hegel.idealismedition.com/text?work=gw-11#page-71)和[下一页](https://hegel.idealismedition.com/text?work=gw-11#page-72)，有和无在新的统一中都作为环节被保存。黑格尔把[结果的直接性](checks/WdL.lean#L30)归于这个统一，各环节原来独立的直接性已经扬弃。

## 七分之二的循环小数与有限截断的余数

[1812 年本第 215 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=255)将 2/7、0.285714… 和几何级数写在一起。检读时，先把每一个有限写到的值同全部位数的共同条件分开。

第 n 次截断乘回 7，还需要补上余数除以 10ⁿ。[余数计算](../PhilosophyLean/HegelLogicSystem.lean#L4212)和[最小正周期](checks/WdL.lean#L91)给出六步复原，每次有限截断仍有正的短缺。若把每一段前缀解作一个左闭右开的区间，一项非负有理数同时符合全部区间，[allDigits](../PhilosophyLean/HegelLogicSystem.lean#L4269)证明它恰为 2/7。[GW 11 第 159 页](https://hegel.idealismedition.com/text?work=gw-11#page-173)说，写成逐项相加的数目时，分数作为比的那一面就消失了。构成小数的每一项本身仍是分数，但取它们作和的各项，恰好抽去了它们是比这一点。

## 斯宾诺莎的两个不同心圆与《遗著》的编排

[GW 11，162 页](https://hegel.idealismedition.com/text?work=gw-11#page-176)和[GW 21，247 页](https://hegel.idealismedition.com/text?work=gw-21#page-255)都有黑格尔关于斯宾诺莎把这幅图当作《伦理学》题辞的说法。想查图的位置，可在同一册 1677 年《遗著》里连续核两处。

一处是[《伦理学》第一部第一页](https://spinozaweb.org/uploads/op.pdf#page=50)，书名下接论神和定义，前面是空白页和肖像。另一处是[致迈耶书信的开头，书页 465](https://spinozaweb.org/uploads/op.pdf#page=514)，编作 XXIX，今通行第 12 信。[书页 469](https://spinozaweb.org/uploads/op.pdf#page=518)才有两个圆，文中明列最大 AB、最小 CD，还强调即使取很小一部分，其中的不等仍超过任何给定的数。至少就这一印本，图的直接出处可以确定。黑格尔那句关于题辞的话不能代替版本说明。这个差别也不直接裁决他后来关于否定与无限的论证。

![不同心两圆的最大、最小间距与一条斜射线](circles.svg)

图重新选了朝向和尺寸。外圆心 O = (4, 0)，半径 4。内圆心 I = (6, 0)，半径 1。取由 I 发出的射线，依次在 Q、P 遇见内、外圆。沿它量得的宽度是 IP 减一。这是对「不等」选定的一种读法。原信还提到在其间运动的物质所受的各种变化，图解没有用这一个长度替代那些变化。

1. 先定界。外圆上的点写成 (x/d, y/d)，d 为正。圆方程等价于 x² + y² = 8xd。由此 0 ≤ x ≤ 8d，IP² 在 4 和 36 之间，两端由 (8,0) 和 (0,0) 取到。[widthBounds](checks/WdL.lean#L132)检查去分母后的不等式，还单独检查自然数减法没有截断。对非负距离开方，沿射线扣去内圆半径，所得区间是 1 至 5。
2. 再取点。第 n 个点令 d = n² + 1，x = 8n²，y = 8n。[outerFamily](checks/WdL.lean#L155)验证它在外圆上，IP² = 4 + 32/d。第零个点是 A。图中 n = 2 时，IP² = 52/5。
3. 比较两次。若 m < n，试取有理数 1 + 8/(m² + 3)。[separateWidths](checks/WdL.lean#L183)证明第 m 次宽度严格超过它，第 n 次不超过它。[widthTest](checks/WdL.lean#L213)把这道检验接回圆上距离平方的比较，避免取近似根号。
4. 把范围缩小。[endDistance](checks/WdL.lean#L238)给出 P 到 D 的距离平方 64/(n² + 1)。[nearNarrowEnd](checks/WdL.lean#L223)表明对每个正整数 k，从第 64k 项往后，距离平方都小于 1/k，逐对区别的证明也仍适用。

这给出了任意靠近 D 的小段内仍有无穷多种宽度的证据。没有主张列尽整段所有宽度，也没有用一个点列决定连续体的大小。旧例 [boundedVariation](../systems/arguments/Spinoza.lean#L118) 只用严格递增的分数，[twoCircles](../PhilosophyLean/HegelLogicSystem.lean#L4351)取的是内圆点到外圆心的距离平方，三处量法可以直接比较。

## 一道等式前面的否定在上一页

[1812 年本第 237 页末](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=277)单留下「Aber es ist unrichtig, daß」，[第 238 页首](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=278)才排出等式。对应 [GW 11，172 页](https://hegel.idealismedition.com/text?work=gw-11#page-186)、[173 页](https://hegel.idealismedition.com/text?work=gw-11#page-187)。[后出的 GW 21，261 页](https://hegel.idealismedition.com/text?work=gw-21#page-269)在否定以前又添了关于牛顿声名的说法。谁的声名都不在以下等式的理由之内。

核对[牛顿 1687 年本第二卷引理二，251 页](https://www.gutenberg.org/cache/epub/28233/pg28233-images.html#page251)及[1726 年本 243–244 页](https://newtonproject.ox.ac.uk/view/texts/normalized/NATP00088#hd13)。两版都在例子以前提醒别把矩理解为有限小块，所看的是初生时的比。后一版说「Particulæ finitæ non sunt momenta」。[例一](https://newtonproject.ox.ac.uk/view/texts/normalized/NATP00088#par50)取长方形两边 A、B，各减半个增量，再各加半个增量，作两个乘积的差。黑格尔用 x、y 写出这一操作，又提出一个同它比较的向前差。以下用 a、b 代 dx、dy。

| 所取的两对端点 | 乘积之差 |
| --- | --- |
| (x−a/2, y−b/2) 到 (x+a/2, y+b/2) | ya + xb |
| (x, y) 到 (x+a, y+b) | ya + xb + ab |
| 仍从 (x, y) 到 (x+a, y+b)，改以 (x+a/2, y+b/2) 为中点 | (y+b/2)a + (x+a/2)b = ya + xb + ab |

若把它们都当普通有限差，头两行拿同一组字母在一处指中点，在另一处指起点。[centeredProduct](../PhilosophyLean/HegelLogicSystem.lean#L4608)说明两值相同恰要求 a 或 b 为零。[sameEndpoints](checks/WdL.lean#L113)再把中点调到第三行，端点相同，两式便相等。两个证明都在整数上同乘四，避开整除的误差。

令两个增量同时带上参数 h。向前差成为 h(ya+xb) + h²ab。[sameLinearPart](../PhilosophyLean/HegelLogicSystem.lean#L4621)说明在这个自然数多项式模型中，两种算法对 h 给出相同的一次系数 ya+xb。前一个等式所说的有限差依赖所取的端点。牛顿把初生的最初比作为「矩」的限定，须连同引理开头的文字来读。

## 省去常数与已知重根

在[《逻辑学》存在论附注二](https://www.hegel-system.de/de/werke/05/05-01.htm#A646)末尾，黑格尔写道，省去常数之所以无碍于确定根的值，有一个限定，*im Falle ihrer Gleichheit*，即诸根相等时。他随即说，常数也是根的函数。二次方程 x²＝ax＋b 已知有重根 x，取 a 的一半就够了，b 也同时被规定成 −x²。[constantAtDoubleRoot](checks/WdL.lean#L662) 取整数，先给 2x＝a，再把任意整数 t 代回去，方程化成 (t−x)²＝0。这里能先写 2x＝a 的根据见[已知一根时的计算](../systems/arguments/Hegel.lean#L201)。

[constantExample](checks/WdL.lean#L681) 是据这段话另作的验算。a 都取六。常数 b 为负九时只有三这一个根，换成负八，原式的根变成二与四。导式 2x−6 在三仍为零。要从导式找到原方程的根，原文所说的相等条件确实在起作用。

## 「反比」的两种算式

1812 年本[第 253 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=293)说一方增加多少，另一方减少多少。下读至[第 256 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=296)，可以直接读到「Summe der beyden Seiten」。核对 [GW 11，182 页](https://hegel.idealismedition.com/text?work=gw-11#page-196)和[184 页](https://hegel.idealismedition.com/text?work=gw-11#page-198)。称这里的共同规定为 q，两边为 x、y，在非负数上可写 x + y = q。若保持 q，增加的一边就从另一边取得同样多。若 y 须为正，x 达不到 q。若允许 y 等于零，x 可以取 q。[conservedSum](../PhilosophyLean/HegelLogicSystem.lean#L4832)和[wholeAndApproach](../PhilosophyLean/HegelLogicSystem.lean#L4852)分别追究等量转移和趋近的条件。

第二版 [GW 21，313 页](https://hegel.idealismedition.com/text?work=gw-21#page-321)改称两项的积。[315 页](https://hegel.idealismedition.com/text?work=gw-21#page-323)用「um so vielmal kleiner」，多了说倍数的 mal。此处也说每一项以这个共同规定为其最大限度。[316 页](https://hegel.idealismedition.com/text?work=gw-21#page-324)接着说另一量成为零，这一量自身也消逝，又说只能无限靠近。可对照友人版 1833 年重印的[第 386 页](https://hegel.net/hegelwerke/Hegel_Werke_Bd03_WdL_Bd1_Seyn_1aufl_1833.pdf#page=391)和[第 387 页](https://hegel.net/hegelwerke/Hegel_Werke_Bd03_WdL_Bd1_Seyn_1aufl_1833.pdf#page=392)。

用正有理数读 xy = q，先观察 q = 6 时的三对数。

| x | 保持和为六时的 y | 保持积为六时的 y |
| --- | --- | --- |
| 3 | 3 | 2 |
| 4 | 2 | 3/2 |
| 6 | 0 | 1 |

若 x 还要增加，后一列可取 x = 12、y = 1/2。[noProductCeiling](checks/WdL.lean#L270)给出突破任何自然数上界的构造。若希望两边都小于 q，须逐一说明允许什么因数。[productBoundary](checks/WdL.lean#L250)用交叉相乘给出 x < q 恰在 y > 1 时，x = q 恰在 y = 1 时。把二者都限制为大于一，可以解释严格上界。此时须有 q > 1，若更只取自然数，能取的因数又只剩有限多个。

还有一个能直接比较的检验。令第一项为 q(n+1)/(n+2)，逐次接近 q。为保持和，要给它配 q/(n+2)。为保持积，要配 (n+2)/(n+1)，比 1 多出 1/(n+1)。[differentRemainders](checks/WdL.lean#L278)对正整数 q 检查每步以及后一差最终小于任一正分数。落到数字，消去的是超过一的部分。原文在说 Null 之后随即解释，为何第一项本身也消逝。它只有作为关系的环节才是所说的那一项。若据此把消逝解释为失去作为环节的规定，就需要说明「零」在这里如何使用。单从积算不出另一因数的数值是零。

## 从有分离的情形到整列的比例

[1812 年本第 303 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=353)及 [GW 11，213 页](https://hegel.idealismedition.com/text?work=gw-11#page-227)有一句「und dadurch eine Scheidung entsteht」。条件是两种中性溶液混合，并由此发生分离。黑格尔先转述产物也中性，随后说，由此可以推得，对同一种酸，饱和它所需的两种碱有一定的用量比，换一种酸还保持这个比。这里得把比的两项指清。设 tᵢⱼ 为中和一份碱 j 所需酸 i 的量。于是对每一份酸，所需两种碱 j 和 l 的用量之比为 tᵢₗ 比 tᵢⱼ。换用另一行，所取的倒数次序也要一起换。

### 按黑格尔给出的书页追查费舍尔的理由

这段正文下方列出两个出处。第一处是[1802 年柏林 Nauck 本](https://digisam.ub.uni-giessen.de/ubg-ihd-thaer/content/titleinfo/4723507)，书名页列贝托莱为原作者，恩斯特·戈特弗里德·费舍尔为德译者及评注者。第二处是[贝托莱 1803 年《化学静力学试论》第一部](https://doi.org/10.3931/e-rara-20614)收的费舍尔注二。两处互有详略。不能当成两次独立的测量。

* [德本第 229 页](https://digisam.ub.uni-giessen.de/download/pdf/4723507.pdf#page=245)转引里希特时说「fast ohne Ausnahme」，[法本第 134 页](https://www.e-rara.ch/download/pdf/6473012.pdf#page=147)也作「presque sans exception」，几乎无例外。两本随后都谈到金属盐和「中性」一词的适用范围，再就酸与碱性基质的范围提出较强的说法。黑格尔的句子开头已经限定酸与碱，不能单因少了「几乎」就说他取消了一切范围。
* [德本第 230 页](https://digisam.ub.uni-giessen.de/download/pdf/4723507.pdf#page=246)先谈沉淀或结晶，继而明确取实际交换的两份。设 Aa 与 Bb 中的 a、b 换了位置，成为 Ab 与 Ba。[法本第 135 页](https://www.e-rara.ch/download/pdf/6473012.pdf#page=148)写「ils changent complètement de base」。只看分离一词，不能看出全数换位的假定。
* [德本第 231 页](https://digisam.ub.uni-giessen.de/download/pdf/4723507.pdf#page=247)写到 Aa、Bb 不交换的情形。费舍尔说可以反过来取 Ab、Ba，断言这时必换。于是已知四个比例中的三个便可计算第四个。[fourthEntry](checks/WdL.lean#L429)从配平等式算出 d = bc/a，若限整数还需整除。反向一定发生交换是费舍尔另给的判断。
* [德本第 232 页](https://digisam.ub.uni-giessen.de/download/pdf/4723507.pdf#page=248)才是黑格尔点名的表。到[第 233 页](https://digisam.ub.uni-giessen.de/download/pdf/4723507.pdf#page=249)，费舍尔又说用这些数解释和计算亲和现象还有不足。关于把各数排进等差、等比数列便自以为找到了规律的困难，见[德本第 234–235 页](https://digisam.ub.uni-giessen.de/download/pdf/4723507.pdf#page=250)及[法本第 138 页](https://www.e-rara.ch/download/pdf/6473012.pdf#page=151)。排列本身要同数字所代表的事物分开考察。

### 比例相同，格值却可以不同

把德本第 232 页同法本第 136 页的[苏黎世本](https://www.e-rara.ch/download/pdf/6473012.pdf#page=149)、[另一影印本](https://archive.org/download/essaidestatiquec01bert/essaidestatiquec01bert.pdf#page=148)逐数相对。依两列各自的次序，碱列八数与酸列十三数都已录在 [entriesDiffer](checks/WdL.lean#L444) 前。Kali 格首字印得不清，表下接连用 1605 解释它，下一页又用 859 比 1605，录为 1605。以下特列酸栏末三项供核读。

| 德本用名 | 1802 年读数 | 法本用名 | 1803 年读数 |
| --- | --- | --- | --- |
| Essigsäure | 1480 | Acétique | 1480 |
| Citronsäure | 1583 | Citrique | 1683 |
| Weinsteinsäure | 1694 | Tartareux | 1694 |

没有据这个差异判定哪一次是印误、订正或另有根据。这里有一个只靠数学检查不出的事实。按表下的例子，若碱量 b 对应酸量 a，则每单位碱对应 a/b。同种酸对 Kali 和 Natron 两列所得两格值之比为 (a/1605) ÷ (a/859)，总得 859/1605。将 a 换成 1583 或 1683 都如此，然而这一行每一格的值全变了。[columnRatio](checks/WdL.lean#L453)和[sameCheckDistinctReadings](checks/WdL.lean#L461)同时验证了这两句话。按同一对数字列重建的表天然同比例，拿这张重建表回证比例规则会把译录中最需要查的一行放过去。反过来，[twoLists](checks/WdL.lean#L412)说明有基准行列的正整数表何时可以精确压成两串数和一个公因子。

### 从相邻两列的配平到整表的比例

下表仅供代入验算。格值取正，份数可累加，并假定交叉后全部进入两份指定的产物。

| 每一份碱所需的量 | 甲 | 乙 | 丙 |
| --- | --- | --- | --- |
| 第一行 | 2 | 3 | 6 |
| 第二行 | 4 | 6 | 12 |

甲取三份，乙取两份。第一行有 2 × 3 = 3 × 2，第二行有 4 × 3 = 6 × 2。要在同一个交叉上换用别的正份数 u、v，条件是 2u = 3v，随即也有 4u = 6v。[oneBalance](checks/WdL.lean#L357)给出一般证明。一次配平足够的前提，是同一张精确数表下按份数成比例地计量。测量误差、未进两份产物的余量都未入式。

甲与丙的比例可以经乙传递。给定甲乙、乙丙两次比较，两行在甲乙上的比相同，在乙丙上的比也相同。消去同一个正的中间量即可得到甲丙的比。更一般地，可以沿着任意有限条比较接过去。[spanningChains](checks/WdL.lean#L378)把这件事同一个等价条件联系起来。凡在每次比较两端都保持的判断，都要在全部列上保持。[linkedTests](checks/WdL.lean#L318)还容许不同列对借助不同的行来接续。[commonSeriesThroughActualSeparations](checks/WdL.lean#L392)把实际发生分离的范围列入前提。只要所选列对能把各列接起来，各对上每两行都有给出两条中和等式的分离，整个数表就能给出共同的比例序列。

若只比较甲乙，可以把 12 改成 11。已比较的地方全对，甲丙的比却改变了。[exactlyEnough](checks/WdL.lean#L337)证明一项必要性。每个已选列对都比过两行时，要使任意两行正数表都能由已选检验推出整表的比例，恰须所有列能由这些比较接起来。某一张真表即便只比较一次也可能恰巧处处有同比。检验的是论证还有多大保证。要回到历史的论断，仍须查当时说的分离包括哪些情形，测得的量怎样被订正和整理。

## 1816 年正文的收束与附稿的起点

[GW 12，253 页](https://hegel.idealismedition.com/text?work=gw-12#page-258)结束 1816 年正文。[255 页](https://hegel.idealismedition.com/text?work=gw-12#page-260)的标题是 Beilagen。两处页数较大的引证在附稿中，读它们可以对照正文，不拿来续写正文的次序。

[附稿第 273 页](https://hegel.idealismedition.com/text?work=gw-12#page-280)说化学过程消逝在中性产物中。产物的[静止](checks/WdL.lean#L628)指示过程所缺少的返回自身这一环节。黑格尔随即写到过程在其中保存自身的静止，其中各项规定仍有[相互对立并引起运动的力量](checks/WdL.lean#L636)。

到[第 274 页](https://hegel.idealismedition.com/text?work=gw-12#page-281)，向外的运动本身就是自我维持。对他物发生关系已包含静止，这个静止又是[过程的直接重新开始](../PhilosophyLean/HegelLogicSystem.lean#L7763)。[第 275 页](https://hegel.idealismedition.com/text?work=gw-12#page-282)论有机形态时接着说，它同他物发生机械和化学的关系，这个活动也就是[返回自身](checks/WdL.lean#L647)。

[第 299 页](https://hegel.idealismedition.com/text?work=gw-12#page-306)起另收论推论的附稿。「玫瑰是红的」「红是一种颜色」中，红这一规定中介了[玫瑰有色](../PhilosophyLean/HegelLogicSystem.lean#L7775)这一结论。这里的推演把玫瑰这一项解释为谓词，写成凡是玫瑰就具备所说规定。到[第 309 页](https://hegel.idealismedition.com/text?work=gw-12#page-316)论归纳，黑格尔在「Dieser Komet ist zurükgekehrt」后又写「Dieser Komet ist Komet überhaupt」。下文还写「Alle Kometen sind, was dieser Komet ist」，把这颗彗星所是的规定推及所有彗星，才写到所有彗星都返回。

## 《哲学全书》§96 在第三版中的末句

检读电子版 [GW 20，133 页](https://hegel.idealismedition.com/text?work=gw-20#page-141)，本次取得的 TEI 将句子收在 und，下一段 [134 页](https://hegel.idealismedition.com/text?work=gw-20#page-142)已是 §97。按[1830 年第三版第 113 页](https://www.e-rara.ch/download/pdf/26175933.pdf#page=174)，§96 在一页中写完。自为有作为同自身的关系是直接性，作为否定者同自身的关系则是自为地存在者，是一。接着说一自身内无区别，由此把他者从自己排除。[另一转写](https://www.hegel-system.de/de/werke/08/08-01.htm#enz-96)也有后半句。缺口只记在查到的转写上，不判作 GW 纸本删节。§97 从一自己同自己的区分讲排斥，§98 才把多者都是一和吸引联系起来。

## 《法哲学原理》里的理由、劳动和权利

### §57 附释所引的两处承认论述

[《法哲学原理》初印本第 60–61 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=85)先列举为奴隶制辩护的人诉诸的武力、战俘身份、救命、抚养以至本人的同意。黑格尔把这些说法放在一起，因为它们都按人眼下的自然实存谈人。在这一层上他连任意选择也算在内。说奴隶制绝对不法，则坚持人作为精神自在地自由。黑格尔批评从这个概念直接说人天然已自由，同时明说这一方的长处，只有它含有真理的绝对出发点。上一方在他看来连合理性与法的立足点都没有。

[第 61 页的回指](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=86)接在这段辨析之后。法学从自由意志开始。人在先前那个立足点上如何可能受奴役，黑格尔放回精神还只处在意识阶段时考察。这里的两处书目接在承认的斗争和主奴关系之后。

| 第 61 页所见 | 对照的书页 |
| --- | --- |
| 《精神现象学》S. 115. f. f. | 1807 年本的[第 114 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=217)已开始论自我意识的独立与不独立。[第 115 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=218)写在另一个自我意识中既失去自己又看见自己，接着说每一方的所为也须是另一方的所为。[第 121 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=224)才分说主人与服役者。 |
| 《哲学全书》§. 382. f. f. | 此本中间数字上有一道墨痕。另核下列四部藏本，印字都是 8。1817 年本[第 248 页第 382 节](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=394)从成列的记号说起。[第 231 页第 352 节](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=359)末句明说承认的过程，[第 232 页第 353–355 节](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=360)写斗争、生命以及主奴关系。按所指内容应读第 352 节以下。 |

对读四部初印本的第 61 页，分别见 [bsb11273164](https://archive.org/download/11273164/11273164_text.pdf#page=93)、[bsb11706824](https://archive.org/download/11706824/11706824_text.pdf#page=93)、[bsb11706823](https://archive.org/download/11706823/11706823_text.pdf#page=95)、[bsb10926984](https://archive.org/download/10926984/10926984_text.pdf#page=93)。[书末第 355 页的勘误](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=380)没有列这一处。因而保留印本的 382，把 352 列作据内容的校读。

[hegel-system.de 的第 57 节](https://www.hegel-system.de/de/werke/07/07-01.htm#P57)写作第 325 节以下。1817 年本[第 221 页第 325 节](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=339)谈灵魂通过身体的活动养成习惯。[grundlinien.de 的第 57 节](https://grundlinien.de/57/)作第 352 节，并注出第三版第 430 节以下。1817 年本与[第三版所对应的节文](https://www.hegel-system.de/de/werke/10/10-01.htm#enz-430)各按自己的节号读。

[1817 年本第 233 页](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=361)紧接第 355 节说，承认的斗争和对主人的臣服，是黑格尔在这里追述人们共同生活、国家发端时所说的显现。暴力在这种显现中是根据，并不因此就成了法的根据。第 356 节才说到需要及满足需要的操持成为双方共有的事情。要维持这种关系，对象就要取得、保存和加工。第 357 节再写服役者如何在服务中磨去自己的执拗。第 57 节附释引这几节时，落脚处是自由怎样取得现实。它的末句把这件事交给关于国家的认识。

[第 71 节附释末句](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=101)回指第 35 节和第 57 节附释。这里论契约。需要、善意、利益都能使人愿意缔约。至于他们能够通过共同意志处分外物，这已以彼此承认为人格和所有权人为前提。第 35 节给出人格的规定，第 57 节附释又把这一出发点在精神中的来历交代出来。

[第 67 节](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=94)已把全部劳动时间与生产的总体放在同一个让与行为中。[下一页的附释](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=95)回引第 61 节。就外物而言，全部使用及于整个物。就我的力量而言，黑格尔说它的全部表现就是这力量本身。因此，若全部交出，一并让出的还会有我的普遍活动、现实性和人格。第 66 节把人格列为不可让与的规定。把这层限制放回第 71 节，[契约的双方](checks/GPR.lean#L21)各以对方为人格和所有人，契约所能让出的也有这个界限。

### §95 所引《逻辑学》的无限判断

[《法哲学原理》初印本第 93 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=118)称犯罪为充分意义上的「否定的无限判断」。括号里开列的是《逻辑学》第二卷第 99 页。

在 1816 年本[第 98 页](https://hegel.net/hegelwerke/Hegel1816-Wissenschaft_der_Logik-Bd3.pdf#page=108)，黑格尔写「玫瑰不是象」。断句要接到[第 99 页](https://hegel.net/hegelwerke/Hegel1816-Wissenschaft_der_Logik-Bd3.pdf#page=109)。据他说，这样的话尽管正确，却荒唐乏味，毋宁说已算不上判断。判断的形式要求主词和谓词有关系，这里的否定连可以把两者联系起来的一般领域也取消了。接下来，他说恶的行为提供了更切实的例子。参 [GW 12，第 70 页](https://hegel.idealismedition.com/text?work=gw-12#page-75)。

在民事争执里，我否认这件物是对方的财产，仍承认对方若有这项权利，东西便应当归他。我也以法权为根据要求这件物。这里保留着一般的领域，即法。黑格尔随即说犯罪否定了特殊的权利，也否定了这个一般领域，否定法之为法。这时「否定」说的是实际行动。

第 95 节在同一句中回指[第 85 节](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=114)，把前一种争执说成关于物归在我的意志之下的判断，又把犯罪所否定的普遍者明确称作 *Rechtsfähigkeit*，即权利能力。[第 1217 条](../PhilosophyLean/HegelSpiritRight.lean#L2761)保留了双方对有权者应得此物的承认。[第 1221 条](../PhilosophyLean/HegelSpiritRight.lean#L2825)将犯罪否定权利能力列作第 95 节自己的规定。只从当事人否认某件财物的归属还推不到这一步。

### §135 附释所引的道德世界观和《哲学全书》初版

[第 131 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=156)从单说没有矛盾，转到一项行动与什么相矛盾。以盗窃为例，先得有一条确定的原则，财产应当存在且应受尊重。换到杀人，作同样用途的规定就是人的生命应当存在且应受尊重。行末又说到持续不断的应当，[第 132 页页首](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=157)写明《精神现象学》第 550 页以下、《哲学全书》第 420 节以下。

在《精神现象学》[第 550 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=653)中部，标题是 *Die moralische Weltanschauung*。自我意识知道义务是绝对本质，它也只受义务约束，义务对于它不能有外来者的形式。[第 551 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=654)随即写到，自我意识愈是自由地回到自身，意识所面对的对象也就愈显出有自己的规律和进程。道德世界观里的自然作为一个独立整体，同道德目的的关系由此展开。[第 552 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=655)说到行动。即使偶尔能实现目标，履行义务者仍未必有完成这事的幸福和享受。

《哲学全书》据[海德堡 1817 年本](https://archive.org/download/10045975/10045975_text.pdf#page=7)。[第 266 页第 420 节](https://archive.org/download/10045975/10045975_text.pdf#page=292)把自在自为的善称为主体的义务和世界的最终目的。[第 267 页第 421–423 节](https://archive.org/download/10045975/10045975_text.pdf#page=293)要求主体洞见善、以善为意图并把它做出来。善有许多特殊规定。一个具体场合也有许多方面，因而有多项义务同时与这一次行动有关。每一项凭普遍意志作它的本质，都要绝对有效。这时，分出从属次序和以某种方式结合它们的工作，落在主体身上。

[第 424–426 节](https://archive.org/download/10045975/10045975_text.pdf#page=294)写出接连几层应当。主体自己的福利应当是目的，善与它应当协调。外部世界自有其进程，合乎善的行动要在其中实行，好的主体也应当在其中获得幸福。这些要求的实现仍然有偶然性。到第 426 节，主体退回自身，知道是自己在选择和决定。第 135 节末的引文所指正包括这些具体的应当。

此处改用上面的扫描本，因 hegel.net 的 1817 年本在[印刷页 265 后](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=419)重出 258–261 页，随后[径接 270 页](https://hegel.net/hegelwerke/Hegel1817-Encyklopaedie-1Aufl.pdf#page=424)。

### §140 c 的或然论与主体的决断

在[初印本第 140 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=165)，黑格尔从对别人佯装虔敬写到主体能为自己把恶说成善。或然论是他在这里列出的第一种转法。找到一个好理由，哪怕只是一位神学家的意见，良心就可安稳。即使知道另有神学家的判断同它相去很远，这个理由仍然够用。黑格尔紧接着说，这种看法还承认所举的理由只有 *Probabilität*，旁边容得下至少同样好的别的理由。他在要求拿出理由这件事上还看见一丝客观性，原书写 *Spur von Objectivität*。

再往下读到[第 141 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=166)，理由很多又互相反对，到底采哪一条便落在主体自身。关键在下一句。此时并没有把由自己决定明说为原则，依然把一条理由说成起决定作用的东西。黑格尔因此还把这种做法归在伪善之内。到 d，写成「意欲善」就够，抽象的善本身不能把行动的内容规定下来，那一项内容又得由特殊的主体性给出。

[第 1267 条](entries/06-GPR.md#1267)从黑格尔转述的规则出发，保留主体同时知道其他相反理由的情形。在这一套说法中，理由只给出或然性，良心却可以安稳。[两处谓述](checks/GPR.lean#L53)各有其主语。第 141 页黑格尔自己的判断又多了一步。[实际作决断的是主体](checks/GPR.lean#L65)，它对这一决定所作的说明却把决定作用归给取出的那个理由。

三个附证细读「能找到」和「提出」的关联。[能找到](checks/GPR.lean#L192)只要求有一个已知的好理由。[说出所取的一项](checks/GPR.lean#L201)时还可能知道有跟它相反的好理由。这里仍然要求[有所根据](checks/GPR.lean#L211)，所取的理由须为主体所知，而且足以在所转述的意义下支持这次行动。这就能读出黑格尔何以在刚批评过的做法中还认出一点客观性。

### §140 附释末尾的悲剧、良心与美的灵魂

[第 151 页脚注](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=176)说到古代悲剧，两种伦理力量有同等的根据，卷入冲突，人物各自维护其中一种，也因这一行动而有负于另一种。到[下一页脚注](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=177)才见到黑格尔标出的两个页数。《精神现象学》[第 404 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=507)说，伦理意识依循它的义务，直接而不犹疑。前文刚说过，神的法和人的法连同它们在其中取得定在的自我意识，都被命运卷入毁灭的运动。回到这里看，冲突已经在这些行动中实现，在行动者自己看来却仍是一个确定的方向。[第 683 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=786)写这一内容在悲剧中的表现。英雄亲自说话，向兼为观众的听者说出他的法和目的。演员借面具把人物表现出来。

再看脚注上方的正文。第 152 页写黑格尔此处所说的反讽。主体熟知法律的内容，同时自恃也可以另作决定。他在这样对待法律时欣赏自己的优越。接着[第 153 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=178)提到这种自我欣赏还可以形成团体。彼此保证各人怎样凭良心、怀好意，大家又以相互的纯洁为乐。紧接着说到美的灵魂。这里的 *verwandte Wendungen* 指同这一阶段相近的形态，黑格尔还特意请读者注意《精神现象学》那一节的行文属于另有规定的较高阶段。

照他的指引翻到[第 605 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=708)，可以读到几乎相同的措辞。这里先说良心把自己知道和意欲的东西作为普遍的东西说出来，别人因这番话承认了说话者，也让他的行动有效。彼此保证自己有良心、怀着好意，在这段文字里有使自我确信取得共同存在的作用。[第 608 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=711)再写到自我意识所造成的世界只成了自己的言语，响声又回到自身。它害怕行动会玷污内心的纯洁，避开现实。[第 609 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=712)把这样的意识称为不幸的美的灵魂。紧接的一段转回行动中的良心，从原来相互承认的语言中展开行动者与旁人之间的差异。

### §166 读《安提戈涅》时的两处页码

在[初印本第 173 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=198)，黑格尔把国家、科学、面向外部世界的劳动等写在男子一边，把家庭写成妇女在其中有其实体性规定的地方。*Pietät* 是他在这个位置上归给妇女的伦理心境。附释说，索福克勒斯的《安提戈涅》把这种敬爱表现为妇女的法、古老诸神的法、地下的法。说到它同国家公开的法的对立，[下一页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=199)标了《精神现象学》383 页以下、417 页以下。

翻到 1807 年本[第 383 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=486)，页中是「伦理世界，人的法和神的法，男人和女人」的标题。上半页已经预叙，行动者归于其中一种力量，自己以为知道所做的事，却要在行为中经历自己的知识同这件事伦理上所是的冲突。

另一处要从[第 416 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=519)末段读起。城邦以为战胜了家庭。这个胜利已经冒犯了地下的法。到[第 417 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=520)，未葬者的遗体经犬鸟玷污其他城邦的祭坛，死者的权利就在那些现实的力量中找到了复仇的凭借。[第 418 页](https://hegel.net/hegelwerke/Hegel1807-Phaenomenologie.pdf#page=521)把前面在个别人物身上呈现的运动写到城邦同各家庭的关系中。家庭不断给城邦提供成员，城邦又须使家庭独立自存的生活归入它的普遍活动。回看第 417 页的 *Pietät der Familie*，这里说的正是被城邦毁伤的、维持城邦本身的力量。

### §241 所引的家族纽带

[初印本第 230 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=255)连续有三处回指。第 200 节说到获得技能和财产所受的偶然条件。第 217 节附释说，直接占有的原始取得方式到了市民社会一般只在有限情形下起作用。第三处紧接 *das weitere Band der Familie als eines Stammes aufhebt*，说市民社会解除了作为家族的家庭的较广纽带。

这第三处印作 §. 281.。另核 [bsb11273164](https://archive.org/download/11273164/11273164_text.pdf#page=262)、[bsb11706824](https://archive.org/download/11706824/11706824_text.pdf#page=262)、[bsb11706823](https://archive.org/download/11706823/11706823_text.pdf#page=264)、[bsb10926984](https://archive.org/download/10926984/10926984_text.pdf#page=262) 的同页，四处也都印作 281。[卷末勘误](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=380)未列此条。[第 281 节](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=316)跨到[下一页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=317)，说君主的威严、出生与继承。

[通行电子文本](https://www.hegel-system.de/de/werke/07/07-01.htm#P241)在这里作 181。[原书第 185 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=210)上半页还在第 180 节附释，讲一场婚姻如何建立了一个现实的家庭，家族作为抽象的 *stirps, gens* 随着世代更替越发疏远。下半页第 181 节就从各家成为彼此独立的具体人格写到向市民社会过渡。因而正文取 181，连同上一节末尾来读。再看第 241 节，被贫困所困的人还保有市民社会中的需要，原先有的谋生手段和家族照料却已改变。[第 231 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=256)第一句就把接替家庭的位置交给了公共力量。

### §245 以增加工作来救济贫困时的产品过剩

[初印本第 232 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=257)的第 243 节写到，劳动随着财富积累愈来愈局限于片面的一种活动，许多人的依赖和困苦也随之加深。第 244 节说，社会中自行形成了成员维持生活所必需的一定水准。大批人跌到这一水准以下，随之失去权利感、正直感和靠自己劳动维持生计的荣誉感。黑格尔在此处用 *Pöbel* 一词。[第 1359 条](../PhilosophyLean/HegelSpiritRight.lean#L5084)把这些规定留在同一个社会状况中，又保留黑格尔接下去说的后果，财富更加容易积聚到少数人手里。

第 245 节在本页起头，[第 233 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=258)才展开两种救济。直接供养能维持生活，却使生计失去劳动的中介。给工作又会增加产量，原来已有产品过剩和相应的、自己也生产的消费者不足。这里黑格尔把生产的增加作为加重过剩的理由。

[关于劳动和消费的证明](../RevisitHegel.lean#L68)把同一项工作供给和吸收的产品计入同一笔计算。起初产出不低于需求时，无论提供哪一种能让人维生的工作都会加重过剩，恰好等于说，对每一种这样的工作，新吸收的产品都比新产的少。有无这种工作、两项数量多少，均须另外查明。

[第 1362 条](entries/06-GPR.md#1362)依次写出两种救济和各自所遇的困难。接受黑格尔关于增产后果的判断，就能说明在所列的两种办法中，[没有一种能同时免于两项困难](../RevisitHegel.lean#L84)。接下来 *nicht reich genug* 一句说到的则是市民社会特有的全部财力和能力。黑格尔以他刚才的论述说明这一点。证明的量词只及本节分述的办法。

[第 246 节](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=258)由第 233 页跨入[第 234 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=259)。第 233 页最末一行的 *ihr* 回指这一特定的市民社会。下一页首行插入 *woran sie Ueberfluß hat*，把比较限定在同一种资料上。[第 1363 条](entries/06-GPR.md#1363)保留同一个变量。句尾的 *zu suchen* 统摄消费者和必要的生活资料。

### §270 同一条长注中的两件事

从[第 263 页末](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=288)的星号读到[第 264 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=289)。黑格尔先说贵格会、再洗礼派等在市民社会里活动，私人交往中的宣誓已给他们免除。接着才说到保卫国家这项他们直接拒绝的义务。此处的 *etwa zugegeben* 说的是有时容许他们以另一种给付来履行。[第 1384 条](../PhilosophyLean/HegelSpiritRight.lean#L5398)取的正是这项容许之下替代给付同原有义务的关系。下文将国家对这些团体的态度称为严格意义上的宽容。

再从第 264 页下半页读至[第 265 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=290)。这里换到了给予犹太人市民权利的争论。黑格尔从他们首先是人说起，明引[第 209 节附释](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=232)。第 209 节说的是人因其为人而受到看待。第 270 节的脚注接着写 *durch die zugestandenen bürgerlichen Rechte*。他所说的在市民社会中自觉地作为法权人格而有效，恰可由已经给予的市民权利促成。他又期待从这种自觉中生长出思想方式和心志的调和。[第 1385 条](../PhilosophyLean/HegelSpiritRight.lean#L5411)只取后两步。[与第 209 节合读](checks/GPR.lean#L92)，可以同时看到人作为普遍人格受到看待的根据、给予权利在心志上所起的作用。

脚注接下去改用虚拟式。照主张排斥者的办法去做，犹太人所受指责的分离状态反倒会延续。黑格尔说，是这个国家误解了自己的原则，误解了客观制度及其力量，因而它自己应受责备。[这条反事实判断](checks/GPR.lean#L105)的主词正是实行排斥的国家。见[本节转写](https://grundlinien.de/270/)。

### §270 附释第 267 页的一字勘误

[初印本第 267 页倒数第五行](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=292)印 *reflectiren*，依[书末勘误](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=380)读 *respectiren*。这里黑格尔在复述一种对国家的理解。只把保护生命、财产和个人任意当作国家的任务，就把较高的精神内容作为主观的宗教情怀或理论科学放到国家之外。照这种理解，国家成了外行，只须对这些内容表示尊重，伦理性的东西也就全从国家的规定里落掉了。下一段承认这样的历史局面确实有过。黑格尔反对把它当作符合国家理念的关系，[第 268 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=293)接着写国家如何知道自己的目的，依原则认识并实行它们。

### 国家之间的争执与和平的可能

[初印本第 339 页](<https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=364>)上半页是 §333 及附释。条约应当遵守，黑格尔随即说，国家之间没有一位 *Prätor*，至多有仲裁者和调停人，且要看有关国家的具体意愿。下半页接 §334，「insofern die besondern Willen keine Uebereinkunft finden」限定了后面的「nur durch Krieg entschieden werden」。按初印本的措辞转写，合并断行，长 s 改写为 s。前一处是特殊意志未能达成协议，后一处把解决争执的途径限定为战争。

[第 1411 条](entries/06-GPR.md#1411)把各国同意仲裁和就争执取得协议分别记下。[关于同一桩争执的证明](checks/GPR.lean#L124)以两个条件各自限定仲裁人能否介入、裁决能循哪些途径。若只看已经发生的事，未能协议的争执中确有一桩已决，依这项限定便有[一桩经战争裁决的争执](checks/GPR.lean#L116)。

原句中还有 *kann*。把它读成对这桩争执[可能结局](checks/GPR.lean#L276)的规定，未能协议时，有一种可行结局能了结争执，便有一种可行结局是经战争了结的。若逐项都能判定是否经战争，「只有」在这里也可以写成[排除一种结局](checks/GPR.lean#L283)，即找不到既可行又未达协议且已了结、却未经战争的情形。接着看[第 340 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=365)，第 334 节还说到哪些行为算违约或损害荣誉，第 335 节又加上另一国可能带来危险的表象，包括对其意图的推测。

到[第 341 页最末两行](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=366)，第 338 节重新说到国家相互承认。翻到[第 342 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=367)才读完这一句。即使在战争中，彼此的承认仍维持了一种纽带。*Vorübergehensollendes* 把战争规定为应当过去的状态，因而国际法要求交战中仍[保留和平的可能](checks/GPR.lean#L228)。把「可能」理解为仍有一种可达的和平后续，只有加入要求确实得到履行这一前提，才据此说[还有通往和平的途径](checks/GPR.lean#L250)。

黑格尔写 *somit z. B.*，把[尊重使节](checks/GPR.lean#L239)列作例子，接着列出内部制度、和平的家庭生活和私人生活以及私人，都不应成为战争针对的对象。第 339 节举了战时俘获敌军人员的例子。紧接的 *im Frieden* 把叙述移到和平时期，私人交往这句讲一国给予他国国民的权利。两处同用 *vornehmlich* 限定，交往行为所共有的方式主要靠[各民族的习俗](checks/GPR.lean#L260)维系。

## 椭圆的尺度和出发时的速度

[《哲学全书》自然哲学 §270 附释](<https://www.hegel-system.de/de/werke/09/09-01.htm#A620>)（GW 20，268–275 页）里有三条可以分别检查的线索。第一点算 A³/T²＝(A/T²)A²。第二点指名《原理》第一卷第二节命题一，随即谈到不同的圆锥曲线以及使一条轨道成为椭圆的条件。附释末段从自由运动中的时间规定和空间规定再讲回椭圆、等时扫过的面积和周期。下面页码按牛顿 1687 年伦敦初版印页，所链扫描件往后数十四幅。拉丁文 proportion 的项依原次序，字母连写有时指一条线段，计算时另标乘号。

### 由面积到周期

[命题一，37–38 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=51>)的前提是指向不动中心的力，三角形面积逐次相等，取极限才有沿弧运动的面积律。这里还没有反平方这个指数。在[命题四推论二和六，41–42 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=55>)的匀速圆周运动中，半径为 A 时，向心力按 A/T² 成比例。各圆的半径既给轨道的尺度，也是沿整圆到中心的距离，因而代入 A³/T² 为常数后，A 的两个用法合在一起。

到椭圆，[命题十四与推论，55 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=69>)给同一中心、同一反平方力下的几条轨道作比较。通径之比等于等时扫过的面积之比的平方。故整个椭圆的面积之比等于通径之比的平方根乘以周期之比。把长轴、短轴、通径和周期记成 X、B、L、T，另一椭圆记成 Y、D、M、U。椭圆面积跟两轴的积成正比，于是

~~~text
(X B)² M U² = (Y D)² L T²
B² = X L       D² = Y M
X³ L M U² = Y³ M L T²
X³ U² = Y³ T²
~~~

[命题十五，56 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=70>)说短轴是长轴与通径的比例中项，给出第二行。两条通径都为正，可以约去。[periodLaw](checks/Enz.lean#L241)在统一单位、取值为自然数时检验从第一行到第四行的等价。用半长轴代长轴，两边同除以八。要从这里倒回第一行，仍得用第二行。要把第一行读成物体怎样运动，又得回到命题十四。[1055](entries/05-Enz.md#1055)只沿第四行所给的尺度律再作伸缩。

### 命题十七的第二焦点

[命题十三推论一、二，55 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=69>)把前面三题的结果连起来。推论二末尾将圆算入椭圆，排除直向中心运动。黑格尔在这里偏要说明椭圆特有的规定，明确把圆另列出来。两处的「椭圆」外延已有分别。

[命题十七，58–59 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=72>)给定力心 S、初始点 P、速度的方向与大小和反平方力的绝对量。设 H 是另一焦点，从 S 向直线 PH 作垂线 SK。在原图的位置下，牛顿得到 (SP＋PH)∶PH＝(2SP＋2KP)∶L。记 p＝SP，c＝2SP＋2KP。沿图中方向取 PH 的长度 u/v，通分得 L·u＋L·p·v＝c·u。因 L 和 p 都为正，有正的有限解就要 L < c。反过来取 u＝L·p、v＝c−L 即可。若 H 换到切线另一侧，就把带方向的 PH 写成 −u/v，得到 c·u＋L·p·v＝L·u。这一次恰在 c < L 有解。

[scale](checks/Enz.lean#L257)和[conics](checks/Enz.lean#L269)验证两个方向的严格不等式。L＝c 时，两式都没有正的有限解。牛顿在第 59 页把这三种情形分别说成椭圆、双曲线和抛物线。说到等号，他让 PH 无限长，用平行于 PH 的轴来给出抛物线。这个关于曲线的步骤用到了几何构造，在两个代数等式的解集之外。

### 初版推论一的一处异文

[第 59 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=73>)的比例有「2 SP ＋ 2 KP」。接到[第 60 页](<https://archive.org/download/philosophiaenat00newt/philosophiaenat00newt.pdf#page=74>)，推论一重写这项时印的是「2 SP」，紧接着在顶点 D 却用「4 DS」。[1726 年第三版，64–65 页，牛顿项目整理本](<https://newtonproject.ox.ac.uk/view/texts/normalized/NATP00087#par150>)前一项作「2SP+2KP」。在主轴顶点取 P＝D，此时 K 与 S 重合，SP 和 KP 都等于 DS。于是 c＝4DS，和两版都给出的顶点比例相合。此处只比这两版，不能据此断定改字的时间或经手者。

推论二还给出速度的读法。记 p＝DS，给定速度为 v，同一距离处的圆周速度为 w，L/(2p)＝v²/w²。[speed](checks/Enz.lean#L278)通分后验得 L 与 4p 的大小次序就是 v² 与 2w² 的大小次序。取 v＝w，便有 L＝2p。用 4p 算得 DH＝p，两焦点重合。若沿用第 60 页重述的 2p，有限的 DH 就无解了。[vertex](checks/Enz.lean#L290)对任意正整数 p 作此核算。[threeSpeeds](checks/Enz.lean#L305)再取 p＝2、w＝2，把 v 分别取作 1、2、3，得到通径 1、4、9。第一和第二都小于 8，第三大于 8。

所以黑格尔所说特殊位置和初始冲击强度要从经验取得，可以在问题九里逐项找到数学上的作用。他在[附释末段](<https://www.hegel-system.de/de/werke/09/09-01.htm#seite-twa9-92>)要求空间表现出两重规定，由此走到椭圆。如何凭这个要求得出两焦点距离之和恒定之类足以确定曲线的条件，仍须另外说明。附释之后[补遗](<https://www.hegel-system.de/de/werke/09/09-01.htm#enz-270-zusatz>)谈两轴和卵形线，阅读时须另标出这层讲课材料。
