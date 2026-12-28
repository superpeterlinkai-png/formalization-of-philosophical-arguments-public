# 《算术基础》引文校读　加法、数列和复数的相等

[回到弗雷格](../systems/Frege.md) · [回到莱布尼茨](../systems/Leibniz.md) · [查看补证](checks/Frege.lean)

本文的连续注号沿用[电子转写](https://www.gutenberg.org/ebooks/48312)。1884 年本各页用星号等标注，读图时按本页的内容辨认。

## 中间一行的上下两道花括线

[埃尔德曼编《莱布尼茨哲学著作》1840 年本，第 363 页](https://archive.org/download/operaphilosophic00leibuoft/operaphilosophic00leibuoft.pdf#page=405) 正是弗雷格第 7 页注所指。看横穿左右两栏的一段。三条定义用法语的 *et*。下面的证明有两份并排的写法。左边按句子写，首行说二和二是二和一和一，紧邻的一行接着说二和一和一是三和一。右边用加号和花括线画出步骤。[《新论》学院版 A VI 6，第 413–414 页](https://www.uni-muenster.de/Leibniz/DatenVI6/A_VI_6.pdf#page=458) 也有这个图，印在第 414 页上端。若只在可搜索的文字层找式子，会在公理后面直接读到解释，整块表式可能漏掉。

```text
 2   +   2
       ╭─┴─╮
 2  +  1 + 1
 ╰──┬──╯
    3   +  1
    ╰───┬──╯
        4
```

图中重画各道括线覆盖的范围。第一道在第二行的上面，括住右边的 1＋1。它说明上一行的第二个 2 从哪里来。第二行下面却括住左边的 2＋1，预备在下一行把这一段写作 3。书中先列定义和等量代换的公理，证明之后说明何以可以省略两边相等的话，提到每一物与自身相等。斐拉莱特随即指出，结论虽已熟知，证明使人看见这项真理怎样依赖定义和公理。

[弗雷格《算术基础》1884 年本，第 7 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=30) 将两种写法合成连续等式，在各段下标出所用定义。等式里看不到括线了。把中间一行照上面的括线读作 2＋(1＋1)，再照下面的括线读作 (2＋1)＋1，正好是弗雷格在引文之后拆成两行写下的两端。他把每一处加法看成有两个位置的运算。要接续两行，须说明改变哪两项先相加不影响结果。

[leibnizStep](../PhilosophyLean/FregeRussellBooks.lean#L90) 用三条定义逐步代换，余下的条件恰是这一次移括号保值。按[第 8 页以一收尾的等式](../PhilosophyLean/FregeRussellBooks.lean#L97)，只要把 a 和 b 取作二和一，就可补入所缺的一步。[展开的推演](../PhilosophyLean/FregeRussellBooks.lean#L9893)用《概念文字》第 52 式代换相等的项。弗雷格在第 7–8 页指出，从一逐次得到每个数，有了一般结合律，便可由少数通则证明无穷多的加法式。沿这条生成次序，还能反过来[对第三项归纳](../systems/Construction.lean#L10)，由以一收尾的等式推出正整数上的一般结合律。

## 格拉斯曼从单位向两个方向生成的基本列

[第 8 页与注 13](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=31) 题作斯德丁 1860 年《高等学校数学教本》第一部《算术》。这里比对的扫描本[扉页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=6) 题 Hermann Grassmann, *Lehrbuch der Arithmetik für höhere Lehranstalten*, Berlin 1861, Th. Chr. Fr. Enslin。书名、地名、年份均照所据各本记录。第 4 页的语句及式子相合，印本关系暂不据此断定。

| 教材中的次序 | 读到的规定 | 证明中用到的条件 |
|---|---|---|
| [第 7 条，第 2–3 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=13) | 由单位向两边生成，假定各项互异，得双向无穷的基本列 | 同一条列，两侧都没有端点 |
| [第 8–12 条，第 3 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=14) | 加正单位取紧邻后项，加负单位取紧邻前项。正负单位之和记作零 | 就连在正单位以前的项也已规定怎样加正单位 |
| [第 13–16 条，第 4 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=15) | 先证前进、后退相抵，再给出 a＋(b＋e)＝(a＋b)＋e。第 16 条证明的 nach 8 回指前一页的式 (8) | 右项加 e 取它的直接后项，等式右端则取和的直接后项 |

弗雷格对第 15 条提出两点异议。照字面，若还不懂 a＋b，就也不懂用来解释它的 a＋(b＋e)。他让步说，可以把这句话读作规定整项加法运算。循此读法，尚须证明有且只有一个合式的规定，否则写下 a＋b 仍可能没有所指。要考察格拉斯曼的递推式能定下多少，得连同第 3 页「8–9. Erklärung」下关于加正单位的式 (8) 一起读。

从正单位起向前走，把单位记在下标 0 处。固定左项的下标 a，设和的下标为 f(a,b)。只按第 15 条，每向前一步便令和也向前一步，所以 [f(a,b)＝f(a,0)＋b](../PhilosophyLean/FregeRussellBooks.lean#L1723)。式 (8) 又说，加上正单位即取紧邻的后项，故 f(a,0)＝a＋1。这样的 f 确有一个，给出公式就能检验。再对 b 归纳可知[只有这一个](../PhilosophyLean/FregeRussellBooks.lean#L1735)。

教材的基本列向两边延伸。[第 17 条，第 5 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=16) 讲怎样给第二项加负单位。先把 a＋(b−e) 写成同一个和前进一步、又后退一步所得的项。按第 15 条把前进一步移到 b−e 上，便只剩把 a＋b 后退一步。见 [addingNegativeUnit](checks/Frege.lean#L115)。由此也看出，只要后继单射，各项都能从同一单位向前或向后得到，两种加法都满足第 15 条的递推条件且依式 (8) 在正单位处一致，便处处一致。见 [lineUnique](checks/Frege.lean#L101)。

[补证](checks/Frege.lean)以现代整数及其归纳法给出这样一条双向列上的实现。若第 a 行在 1 处的值是 c，递推向右每次增一，向左每次减一，故在 b 处的值只能是 c＋b−1。反过来每个这样的平移也满足递推，见 [translation](checks/Frege.lean#L46)。要求 c＝a＋1，所得恰是整数通常的加法，见 [unitFixes](checks/Frege.lean#L78)。在零和负单位处的取值以及同上文正数下标的换算见 [bothDirections](checks/Frege.lean#L90)。这个存在证明已用了整数运算。

## 康德逐次添单位的说明与弗雷格的大数例

[《纯粹理性批判》1787 年本 B15–16](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=63) 说，七与五的和这个概念中，只想到两数合成一个数。为得到十二，康德让人把五根手指或五个点所给的单位逐一添上，*nach und nach*。他接着说，取较大的数，这件事看得更清楚，任凭怎样分析概念，我们也找不出那个和。再看[直观的公理，AA III 150–151](https://www.korpora.org/Kant/aa03/150.html)，数式在这里还要同几何的普遍命题分别。一对给定的数依此合成，结果只有一个。所得的数却可以有很普遍的用处。

[《算术基础》第 6 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=29) 先问 135664＋37863＝173527 是不是一眼就明白。弗雷格说，康德恰用这点支持综合性，他自己却认为这给了要求证明的理由。接着他提出，37863 根手指的直观很难说是纯的。同样的十根手指摆法不同，也可以给出很不同的直观。他甚至假定三组手指的直观全有了，分别是 135664、37863、173527。若等式不可证明，至少就手指而言，它应当立刻明白，可是并不如此。

紧接着才说「Kant hat offenbar nur kleine Zahlen im Sinne gehabt」。若泛指康德所论的数，这句评语会漏掉 B16 明说的大数，也同弗雷格本页开头对康德理由的交代不合。把它限于用手指让等式立即显明的办法，便能接上翻页处的论证。若要把较小的等式交给直观，把较大的交给证明，界限何在。康德写的是逐一添上单位，弗雷格这一步却设想等式两边所说的三组手指全已给出。

[regroup 与 twoSizes](checks/KrV.lean) 给同一套十个一归为一十的规程。七加五用到一次进位。13566 个十另四个一，向前 37863 步，得到 17352 个十另七个一。一般证明用每一步都使总量增加一、余下的个数小于十且这种表示唯一。因此可用终态的总量验算，无须逐项写下三万多次操作。此处明确调用自然数加法和归纳，只表明较大和较小的整数都能依同一规程相加，就这两位作者各自所谓的直观与分析还没有给出裁决。

## 在全体奇数之后

[弗雷格第 97–99 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=120) 先对用语。自己称作 *Anzahl* 的，康托尔用 *Mächtigkeit*。康托尔在此书所引那篇文章里另用 *Anzahl* 谈指定良序之后的比较。第 98 页把奇数整段放在偶数之前，写的是有限正整数，随即用 0 排在 13 之后举例。两处均见初印。第 5 页注 7 把讨论范围同回答「有几个」相联，数零也在书中反复出现。这里保留第 98 页实际印出的零，另考察把正整数按今日常用意义从一算起时，例中的位置相当于二。

弗雷格注 97 指 1883 年莱比锡单行本。以下页码用同年[《数学年刊》卷 21 的连载第五篇，§2，第 548–549 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=5)。康托尔规定，每一个非末项之后有确定的紧邻项。再任取有限或无限多项，只要还有排在它们全体之后的项，就有确定的一项紧随这一整组。比较两个良序集合的 *Anzahl* 时，逐项配对既要双向唯一，也要保持每两项在各自次序中的先后关系。内直观在第 548 页谈表象时出现，[第 550 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=7)在 §3 又同运算规律的确定性相联。弗雷格在《算术基础》第 98 页谈的是接续中的跟随和康托尔所说的 Anzahl。他认为这两个概念尚缺精确的定义，康托尔诉诸内直观的地方，应当争取从定义给出证明。

弗雷格把奇数放在偶数前面，排成 1，3，5，…｜0，2，4，…。零是全体奇数之后的第一项。若单取十三，十五、十七都在它之后，每一个奇数加二仍在零以前。零便没有紧邻的前项。若按《算术基础》的定义说零「跟随」十三，能从末端取出最后一个直接前项，恰同刚才所得冲突。[afterTheOdds](checks/Frege.lean#L280) 将整组之后的第一项与单项的直接后项放在同一排列中比较。

[罗素《数学哲学导论》第二版，第 89–90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=101>) 从 1，2，3，… 开始，每回将尚在前面的第一个偶数挪到最后。下标从零起，数值因此要比下标大一。第 n 步挪动过的下标是 1，3，…，2n−1。把下标的奇偶当成书中数值的奇偶，图就会翻转。

| 要查的断言 | [补证中的名字](checks/Frege.lean) |
|---|---|
| 零是整组之后第一项，没有一个单独的紧邻前项 | `afterTheOdds` |
| 原序和新序都良序，元素等数，不存在保序的一一配对 | `wellOrderedDifference`、`noEnumeration` |
| 罗素表中第 i 号代表 i＋1，移走的恰为数值不超过 2n 的正偶数 | `labelConvention`、`detachedLabel` |
| 每个给定的二项比较最终稳定，没有任何一个有限阶段让所有比较同时稳定 | `agreementAfter`、`noFinalStage` |
| 在这种排列下任取一批项，只要还有更后项，就有最先的更后项 | `afterAny` |

[回查跟随关系的最后一步](../PhilosophyLean/FregeRussellBooks.lean#L407) · [比对两种起点](../PhilosophyLean/FregeRussellBooks.lean#L4422) · [查罗素移动各项的表](../PhilosophyLean/FregeRussellBooks.lean#L8791)

## 《算术基础》第 103 页指向《概念文字》第 133 式

[1884 年本第 103 页脚注双星号](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=126)印的是「Begriffsschrift, Halle a/S. 1879, S. 86, Formel 133.」。本次所读[电子本](https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_103)的连续注 106 在年份末位作 0。按初版的 9 可回到 [1879 年第 86 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=97)。此页印出第 133 式，德文释语的前半在页底，末半须翻页。1884 年的文字把三项比较逐个说出，1879 年的文字用「属于始于 m 的系列」包进相等与跟随两项。展开第 99 式的定义，正好得到后书的列举。

[新书第 104 页脚注单星号](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=127)即连续注 107，回指[旧书序言第 VII 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=8)。为看清根据的联系，初次建立演算时尽量少取简单过渡。实际使用时，对于本能经几步完成的推理，可以再把它放在一步里完成。新书说他「只用一种推理方式」，读此处要回到旧书的 §6 看分离，再看 §11 的字母普遍性。若在今天把局部概括也单列为规则，所得规则计数便不能冒充作者自己这句话的字面意思。见[逐式读法和省写试验](Replay.md)。

## 汉克尔从方程的解到单位元的规定

弗雷格在[《算术基础》§92](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=127>) 引了汉克尔关于数的可能性的几句话，到 [§95](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=129>) 又引了一段较早的文字。顺着汉克尔原书读，先遇到方程的记号和它所要求的运算，再读到数的可能性。

[汉克尔 1867 年《复数系统理论》第 5–7 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=21>)，先在 1，2，3，… 中给出 x＋b＝c 无解的场合。容许把 c−b 看成解题的记号。紧接着，他就要把数的概念扩开，试指一种要求作某项运算的记号，也指取数值单位作对象时实施这项要求所得的结果。负数的例子里，汉克尔把计量的方向也考虑进来。原来从 A 到 B 算正一，把两处对调，便有负一。第 5–6 页这段借自高斯，页脚标了出处。到了第 7 页，又把能否直观表现拿来区别几种可能的情形。

弗雷格说，写下符号总能得到几道墨迹，所求的数却须实有，且须为不同的人所共有。汉克尔第 5 页已经把运算的要求同在选定的数值单位上施行运算所得的结果分开。对照两段可把弗雷格的异议落到他紧接着讨论的一步，从概念所含的规定无矛盾，到确有一个对象满足这些规定。

[汉克尔第 18–20 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=34>) 的 §4 先拿 λ(a,b) 同 b 作 Θ 运算，要求还原 a。第 1 式是 Θ(λ(a,b),b)＝a。称 Θ 为 *thetisch*，λ 为 *lytisch*。书中又规定，两种运算用于任意给定的两个对象都可能、单义。第 19 页由此解方程 λ(x,b)＝a。

* 固定 b。若 λ(x,b)＝λ(y,b)，两边再同 b 作 Θ 运算，就有 x＝y。同样计算，方程 λ(x,b)＝a 的解只能是 x＝Θ(a,b)。将这个值代回去便是第 2 式 λ(Θ(a,b),b)＝a。因此第 2 式成立恰好说这个方程[确实有解](checks/Frege.lean#L379)。
* 换从 Θ 看。按第 1 式，方程 Θ(x,b)＝a 已有解 λ(a,b)。若「单义」要求它只有一解，便能将 Θ(λ(Θ(a,b),b),b)＝Θ(a,b) 的公共右项 b 消去，得第 2 式。反过来，按第 2 式，从 Θ(x,b)＝Θ(y,b) 就能得 x＝y。见 [secondLaw](checks/Frege.lean#L391)。把 λ 记成一个函数，只说明每对输入给一个输出。要让 λ 列出逆求的全部解，还须交代解的唯一性。

[第 21 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=37>)另取结合律为第 3 式。[第 22–23 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=38>)的第 4–6 式在[第 29 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=45>)用加减号重写，依次是 [a＋(b−c)＝(a＋b)−c](checks/Frege.lean#L441)、[(a−b)−c＝a−(c＋b)](checks/Frege.lean#L450)、[a−(b−c)＝(a＋c)−b](checks/Frege.lean#L459)。第二式右边先写 c，再写 b。把左边的差复原时，先加回后减去的 c，再加回 b。[第 30 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=46>)把第 25 页 §5 给出的一般交换条件用于加法。

第 22 页末到第 23 页再要求可以消去相同的左项，称「完全单义」。接着说 *Wir nehmen nun an*，设有 n 使 Θ(a,n)＝a，称为 *Modul*。由此得第 8–10 式 Θ(n,c)＝c、λ(a,n)＝a、λ(b,b)＝n，见 [consequencesOfModulus](checks/Frege.lean#L417)。单取第 10 式就知道，任一这样的 n 都等于同一个 λ(b,b)。到第 29 页写 *Ist 0 der Modul der Operation*，所引的正是这里的推论。

[弗雷格第 109 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=132>)责备汉克尔没有证明单位元有且只有一个。上文从第 10 式读出了唯一性。存在也能从前面的诸条件补出。以下用圈代表 Θ。给定域中一个 a，令 e＝λ(a,a)，于是 e○a＝a。任取 x，(x○e)○a 和 x○a 相等，消去右边的 a，得 x○e＝x。再在 a○(e○x)＝a○x 中消去左边的 a，得 e○x＝x。见 [modulus](checks/Frege.lean#L401)。这里一开始给定 a，已用到域非空。

弗雷格在 §98 还追问，在许多具备指定性质的运算中，哪一个是「那项加法」。他在 §99 举出把乘法叫作加法的情形，2＋3 便可能是五，也可能是六。汉克尔第 20 页恰好谈到乘法的例外。乘数为零，若结果非零就无解，若结果为零，各项都是解，见 [zeroMultiplier](checks/Frege.lean#L429)。为保留任取右项都能唯一逆求的条件，这里在整数上另举[两个运算](../PhilosophyLean/FregeRussellBooks.lean#L4574)。一个取普通的和，一个取普通的和再加一。二与三仍分别给出五和六，这就是 fiveOrSix 所证的两项取值。再代回两种运算可见，各自的单位元分别是零和负一。

## 科萨克以各类元素的数目判定复数相等

[科萨克 1872 年《算术原理》§2 第 16–17 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=17>)说，他很大程度上沿用魏尔斯特拉斯的讲授用语。数同种元素时，他暂把元素是什么撇开。若一个东西由多种元素组成，还要说有哪些种、每种多少。他把由几组异类、组内同类的元素合成的表象称作 *complexe Zahl*，下一句就说明何时称两个这样的数相等。

> Zwei complexe Zahlen werden gleich genannt, wenn die Elemente jeder einzelnen Art in gleicher Anzahl in ihnen vorkommen.

逐类比较，两个数含有的每一类元素都要一样多。这里的 *complexe Zahl* 比今天说的复数宽。[第 18–19 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=19>)转回一种基本元素及其等分，比较时允许逐组替换。由无限多项构成的两个数相对于所用单位都有界时，比较两者又须查两边所含的每一个有穷成分。项数无限仍容许数值有界。

[第 22–23 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=23>)允许添去彼此对消的元素后再比较。需要 x²＝−y 有解时，他明写 ii＝−1，列 1、i、−1、−i 及乘法。[第 24–26 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=25>)设各基本单位对加法独立，对乘积的各个系数写方程，考察在除数非零时能否从乘积求回另一因子。二维计算里取第一单位为正单位，第二单位经缩放可写成 i。[第 27 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=28>)研究三个单位，转而与高斯比较。这几页写出的具体计算限于两个、三个单位的情形。

[弗雷格 §§102–103](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=135>) 引科萨克关于复合表象的一句，追问 1＋i 究竟是一个苹果和一只梨的表象，还是牙痛和痛风的表象。若给出特别的规定就能作答，刚才那句话便仍是一条定义的指导。科萨克第 17 页的等号在种类已定之后可以用，第 23 页以后也规定了乘积。弗雷格关心的是，若把 i 定为一只梨的表象，凭 i 的存在所作的证明便会像§100 取一秒作 i、到 §103 开头又提起这个例子时 那样，把算术以外的材料带进证明。若再没有别的证明或别的解释，他要将这类判断归于后天的，至少也是综合的。

## 左右

[高斯 1831 年 4 月 23 日《哥廷根学术通报》第 64 号，第 635–638 页](<https://textgridrep.org/browse/4bjvv.0?lang=en&mode=xml>) 接续一列为许多列，纵横排列成正方格。下图以向右为 1，先选画面上方为 i。再让原来的 i 作 1，并且保持选侧的规矩。

```text
      i                   1
      ↑                   ↑
 −1 ← 0 → 1          i ← 0 → −i
      ↓                   ↓
     −i                  −1
```

从一沿同一方向走两个四分之一转，就到了负一。右图把原来标负一的方向标作 i。高斯把 i 称作正一与负一之间的比例中项，特别交代不用定冠词，理由是 −i 有同样的资格。图也可一开始就把 i 标在下方。[科萨克第 27–28 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=28>) 用四行表写出轮换。图为本稿重画。高斯正文与脚注据 TextGrid Repository 2025，Kolimo+，Gauß，*Anzeige von Theoria residuorum biquadraticorum, commentatio secunda*，[永久标识](https://hdl.handle.net/21.11113/4bjvv.0)，[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。此处译述并另加格点试验。

把整格关于实轴反射，所有实整数不动，加法和乘法都保留，两根却[相互交换](checks/Frege.lean#L476)。因而凡随反射保留的条件，都不能在这两根里[选中唯一一根](checks/Frege.lean#L490)。一旦给出转向，便可处处照同一办法使用。再看[第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)弗雷格希望从复数相等读出实部相等。若整格的编码保加、保乘，还让不同实整数有不同编码，这项要求可以证明。若 p、q 同码，分别加上 −q 可知差与零同码。两边再乘以差的共轭，得到两个实整数同码。差的两个坐标的平方和便等于零。见[逐步演算](checks/Frege.lean#L509)。

高斯第 637 页的注没有报康德的书名。他并列了两项观察。一旦规定了前后、上下，左右的区别也就确定了。要把对这一区别的直观传给别人，却须指给他看实际存在的物件。高斯认为后一件事正可支持空间有独立于我们直观方式的实在意义。可依次读康德[1768 年论方位](<https://www.korpora.org/Kant/aa02/383.html>)、[1783 年《导论》§13](<https://www.korpora.org/Kant/aa04/286.html>)、[1786 年论定向](<https://www.korpora.org/Kant/aa08/135.html>)。三处都动用左右，空间在论证里的地位却有变化。这里把它们作为比较，无法据原注指定高斯手上是哪一篇。

高斯在第 638 页认为能指出直观意义就够了。弗雷格在第 113 页也承认几何表示的长处。两条线段之间有确定的规则，可以从单位线段经过倍乘、等分和旋转得到另一线段。复数在这种表示里指明怎样作这些变换，「1」在各处所指仍同一。若一个定理的证明必须借助由几何直观给出的复数的存在，他就将这个定理列为综合的。

## 乘积里两个字母的顺序

把[弗雷格 §100 第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)和[罗素第七章第 75 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=87>)并排看。为便于核对，第二行把罗素的 x，y，x′，y′ 依次改写为 a，b，c，d。

| 书 | 第一项 | 第二项 | Lean |
|---|---|---|---|
| 弗雷格 | ac − bd | ad + bc | [fregeProduct](../PhilosophyLean/FregeRussellBooks.lean#L7629) |
| 罗素 | ac − bd | ad + cb | [pairProduct](../PhilosophyLean/FregeRussellBooks.lean#L6792) |

对实数，bc＝cb，两种写法得到同一个乘积。把两行分别写成有序对上的运算，可以逐步看清用到交换律的地方。例如[两个纯虚数相乘](checks/Frege.lean#L577)，都得 (0−bd,0)。第二项中每一项都带一个零因子，只用零的运算规律就够了。

若要求两种乘积对一切输入相同，取 (0,b) 乘 (c,0)，第二项分别为 0＋bc 和 0＋cb。用零为加法左单位，就得到 bc＝cb。见 [orderTest](checks/Frege.lean#L549)。第 101 节所说的从复数相等得实部相等，却能支持另一项推论。沿用保乘的编码，并设同码的两项实部相等。两项同时右乘 i，所得仍然同码，新实部分别是原虚部的负数。两次取负复原，便知原虚部也相等。这一步只用表中第一项，因此按[罗素的次序](checks/Frege.lean#L560)也能证明。

## 线段的两个字母

[《算术基础》第 106 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=129>) 同一段先说 AD 要等于小边 AB，后面给「点」的概念却印作到 A 的距离等于 B。此处保留异文，在正文依前句读作 AB。参看[《几何原本》I.18](<https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI18.html>)及所调用的 [I.3](<https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI3.html>)。先截取，再连线。∠ADB 是三角形 BCD 的外角，因而大于 ∠DCB。三角形 ABD 的两腰等长，∠ABD 等于 ∠ADB。整角 ABC 又大于其中的 ABD。由此得 ∠ABC 大于 ∠BCA。[euclidCutAndJoin](../PhilosophyLean/FregeRussellBooks.lean#L4515) 把截取、连线及各项几何关系逐一列在前提里，据此推出所要的角的比较。式中已把 ∠DCB 和 ∠BCA 都写作 ∠ACB，沿用三点在同一直线上的位置和相同两射线所成的角。
