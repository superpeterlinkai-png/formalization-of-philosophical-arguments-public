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

上图重画各道括线覆盖的范围，长度与字距只为排版。第一道在第二行的上面，后两道在相应行的下面。若将中间一行看成三个并列的数，它同时承接上一步、又准备下一步。书中先逐一列了定义和等量代换的公理，证明以后还说明为何可省略说两边相等的话，提到每一物与自身相等。斐拉莱特随即指出，结论纵然熟知，这个证明却能让人看见真理对定义和公理的依赖。问到这里，要给读者看的是何种依赖。

[弗雷格《算术基础》1884 年本，第 7 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=30) 将这两种写法合成连续等式，在各段下标出所用定义。等式没有照录右图。弗雷格把相邻两步重新断开，给每个加号指定一对输入。上方括线对应的读法是 2＋(1＋1)，下方括线对应的读法是 (2＋1)＋1。原图明确指了操作位置。若 + 仅给为二元运算，两个括法所指相等仍要有依据。若把 *et* 暂读作串接一列单位，就还要给出把串接解释成这种加法的根据。后一种是对照读法。

[leibnizStep](../PhilosophyLean/FregeRussellBooks.lean#L65) 精确到这一个实例。[Construction](../systems/Construction.lean#L10) 把两个可能的延伸各试一次。保留由一逐次得到二、三、四的定义仍能让二加二不等于四。保住二加二这一个式子，别处改变分组又可能改变值。对弗雷格来说，追到一般律另有理由，他要说明无穷多的数式如何从少量根据得来。

## 格拉斯曼从单位向两个方向生成的基本列

[第 8 页与注 13](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=31) 题作斯德丁 1860 年《高等学校数学教本》第一部《算术》。这里比对的扫描本[扉页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=6) 题 Hermann Grassmann, *Lehrbuch der Arithmetik für höhere Lehranstalten*, Berlin 1861, Th. Chr. Fr. Enslin。书名、地名、年份均照所据各本记录。第 4 页的语句及式子相合，印本关系暂不据此断定。

| 教材中的次序 | 读到的规定 | 证明中用到的条件 |
|---|---|---|
| [第 7 条，第 2–3 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=13) | 由单位向两边生成，假定各项互异，得双向无穷的基本列 | 同一条列，两侧都没有端点 |
| [第 8–12 条，第 3 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=14) | 加正单位取紧邻后项，加负单位取紧邻前项。正负单位之和记作零 | 就连在正单位以前的项也已规定怎样加正单位 |
| [第 13–16 条，第 4 页](https://archive.org/download/lehrbuchderarit00grasgoog/lehrbuchderarit00grasgoog.pdf#page=15) | 先证相邻两步可撤回，再给出 a＋(b＋e)＝a＋b＋e。第 16 条证明明引第 8 条 | 后项关系贯穿两处，须交代给定的加单位法怎样延伸到任意第二项 |

弗雷格先针对措辞问，用和来解释和如何理解。他自己又试着把它读成对整个运算的规定，接着问有且只有一个适合者的证明在哪里。说已经给过单位条款，只回答了重建要用什么条件。要回答第二个疑问，还须真正给出运算，再证明不会有两个。

[原有正数检验](../PhilosophyLean/FregeRussellBooks.lean#L1688) 约定下标零指向一，只考察从正单位起的那一段。把第 15 条单独取来，给什么左项都只返回右项也合式。补入加正单位须取后项，正数段上存在且唯一。这里的「补入」指给这项试验补条件，教材在前面已写到。

[补证](checks/Frege.lean) 先以整数列实现这条双向列。把后继预先给定为向右一步。若第 a 行在 1 处的值是 c，按递推向右每次增一，向左每次减一，所以在 b 处的值只能是 c＋b−1。反过来每个这样的平移也满足递推。这是 `translation`。要求 c＝a＋1，得到的恰是整数通常的加法，见 `unitFixes`。在零和负单位处的值以及同原有下标算法的换算见 `bothDirections`。这里借用现代整数及其归纳法，说明这一种解释的存在与唯一，并未借此归约整数自身的基础。

若再问唯一性靠的是哪条列的性质，`lineUnique` 只用后继单射和从同一单位向两边生成。两种运算在单位处相同，按递推可传到后一项，按单射可退回前一项。所有项由此得遍。另造两条彼此不通的整数列，后继在全域仍是一一对应。只在一条上钉住单位，在另一条上还可以改变输出所属的列，见 `extraLine`。这一例刻意撤掉了第 7 条给出的生成范围。

## 康德逐次添单位的说明与弗雷格的大数例

[《纯粹理性批判》1787 年本 B15–16](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=63) 问，想七与五合成一个数，是否已在这个想法中想到十二。康德让人把五根手指或五个点所给的单位逐一添上，*nach und nach*。他接着说，取较大的数，这件事看得更清楚，任凭怎样分析概念，我们也找不出那个和。再看[直观的公理，AA III 150–151](https://www.korpora.org/Kant/aa03/150.html)，数式在这里还要同几何的普遍命题分别。一对给定的数按这种方式合成，结果只有一个。得到的数用到别处却可以很普遍。

[《算术基础》第 6 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=29) 先问 135664＋37863＝173527 是不是一眼就明白。弗雷格说康德恰用这一点支持综合性，他自己却认为这给了要求证明的理由。接着，他把以手指或点帮助直观的办法搬到 37863，甚至假定有两组如此多的手指的直观，追问等式的正确性是否随之就会立即显明。随后才有「Kant hat offenbar nur kleine Zahlen im Sinne gehabt」。只摘这句会漏读弗雷格在同一页已经提到康德的大数理由，也会漏读康德在 B16 的明文。较窄的读法是，弗雷格怀疑能使等式立即显明的手指例所能达及的范围。康德写的逐次添单位，容许一次只添一个。把三万多根手指同时呈给直观，已经换了演示的办法。

[regroup 与 twoSizes](checks/KrV.lean) 给同一套十个一归为一十的规程。七加五用到一次进位。13566 个十另四个一，向前 37863 步，得到 17352 个十另七个一。一般证明用每一步都使总量增加一、余下的个数小于十且这种表示唯一。因此可用终态的总量验算，无须逐项写下三万多次操作。此处明确调用自然数加法和归纳，只表明较大和较小的整数都能依同一规程相加，就这两位作者各自所谓的直观与分析还没有给出裁决。

## 在全体奇数之后

[弗雷格第 97–99 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=120) 先对用语。自己称作 *Anzahl* 的，康托尔用 *Mächtigkeit*。康托尔在此书所引那篇文章里另用 *Anzahl* 谈指定良序之后的比较。第 98 页把奇数整段放在偶数之前，写的是有限正整数，随即用 0 排在 13 之后举例。两处均见初印。第 5 页注 7 把讨论范围同回答「有几个」相联，数零也在书中反复出现。这里保留第 98 页实际印出的零，另考察把正整数按今日常用意义从一算起时，例中的位置相当于二。

弗雷格注 97 指 1883 年莱比锡单行本。以下页码用同年 [《数学年刊》卷 21 的连载第五篇，§2，第 548–549 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=5)。康托尔写的不仅是每一个非末项之后有确定的项。他另问，任取有限或无限多项，若有排在它们全体之后的项，谁最靠前？比较两组给定次序的 *Anzahl* 时，他写出既要双向唯一，又要保留两项在各自次序中的位置关系。内直观在第 548 页谈表象时出现，[第 550 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=7) 又同运算规律的确定性相联。弗雷格希望还可以进一步从定义作证明。不能把他的保留意见读成康托尔没有给任何比较条件。

以数列 1，3，5，…｜0，2，4，… 来试。在全体奇数之后的项中，零最靠前。若单挑一个奇数，例如十三，往后还有十五、十七，一直到哪一项都能再走两格找到一个奇数。因而没有一个奇数紧挨在零的前面。用每步只走到紧邻项的「跟随」，一旦能从十三走到零，最后一步必来自某一个前项。这一步没有着落。于是可以同时肯定「零在全体奇数后面排第一」与「零没有一个紧邻前项」。这个排列例子取自弗雷格对康托尔的讨论。关于良序的两个条件请查康托尔自己的段落。

[罗素《数学哲学导论》第二版，第 89–90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=101>) 从 1，2，3，… 开始，每回将尚在前面的第一个偶数挪到最后。下标从零起，数值因此要比下标大一。第 n 步挪动过的下标是 1，3，…，2n−1。把下标的奇偶当成书中数值的奇偶，图就会翻转。

| 要查的断言 | [补证中的名字](checks/Frege.lean) |
|---|---|
| 零是整组之后第一项，没有一个单独的紧邻前项 | `afterTheOdds` |
| 原序和新序都良序，元素等数，不存在保序的一一配对 | `wellOrderedDifference`、`noEnumeration` |
| 罗素表中第 i 号代表 i＋1，移走的恰为数值不超过 2n 的正偶数 | `labelConvention`、`detachedLabel` |
| 每个给定的二项比较最终稳定，没有任何一个有限阶段让所有比较同时稳定 | `agreementAfter`、`noFinalStage` |
| 在这种排列下任取一批项，只要还有更后项，就有最先的更后项 | `afterAny` |

[回查《算术基础》的「跟随」](../PhilosophyLean/FregeRussellBooks.lean#L343) · [比对两种起点](../PhilosophyLean/FregeRussellBooks.lean#L4258) · [查罗素移动各项的表](../PhilosophyLean/FregeRussellBooks.lean#L8447)

## 《算术基础》第 103 页指向《概念文字》第 133 式

[1884 年本第 103 页脚注双星号](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=126)印的是「Begriffsschrift, Halle a/S. 1879, S. 86, Formel 133.」。本次所读[电子本](https://www.gutenberg.org/cache/epub/48312/pg48312-images.html#Seite_103)的连续注 106 在年份末位作 0。按初版的 9 可回到 [1879 年第 86 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=97)。此页印出第 133 式，德文释语的前半在页底，末半须翻页。新书的文字把三项比较逐个说出，旧书的文字用「属于始于 m 的系列」包进相等与跟随两项。要从一个版本转到另一个版本，得用到第 99 式。

[新书第 104 页脚注单星号](https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=127)即连续注 107，回指[旧书序言第 VII 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=8)。为看清根据的联系，初次建立演算时尽量少取简单过渡。实际使用时，对于本能经几步完成的推理，可以再把它放在一步里完成。新书说他「只用一种推理方式」，读此处要回到旧书的 §6 看分离，再看 §11 的字母普遍性。若在今天把局部概括也单列为规则，所得规则计数便不能冒充作者自己这句话的字面意思。见[逐式读法和省写试验](Replay.md)。

## 汉克尔从方程的解到单位元的规定

弗雷格从[《算术基础》§92](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=127>) 引了汉克尔关于数的可能性的几句话，到 [§95](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=129>) 又引了一段较早的文字。按原书的顺序连读，可以看见所问有过变化。

[汉克尔 1867 年《复数系统理论》第 5–7 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=21>)，先在 1，2，3，… 中给出 x＋b＝c 无解的场合。容许把 c−b 看成解题的记号。紧接着，他就要把数的概念扩开，试指一种要求作某项运算的记号，也指取数值单位作对象时实施这项要求所得的结果。负数的例子里，汉克尔把计量的方向也考虑进来。原来从 A 到 B 算正一，把两处对调，便有负一。第 5–6 页这段借自高斯，页脚标了出处。到了第 7 页，又把能否直观表现拿来区别几种可能的情形。

弗雷格关于墨迹的反驳能挡住一个推断，即既已写下式子就有了满足要求的东西。若要进一步说汉克尔自己始终只容许谈纸上的记号，第 5 页下半便读不通。汉克尔还提出要看关系在什么对象上出现。弗雷格质疑的是能否由概念没有矛盾就取得所需的对象，以及数怎样能为不同的人所共有。

[汉克尔第 18–20 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=34>) 另开一节，先写 Θ(λ(a,b),b)＝a。称 Θ 为 thetisch，λ 为 lytisch。到第 19 页，由「总可能、单义」往回推 λ(Θ(a,b),b)＝a。此处的「单义」得说明是对什么说的。

* 若任给 a、b，两张表各只填一个值，把 λ 定作给 a 加一，Θ 定作取 a 的自然数前驱，零的前驱仍记作零，第一式就总成立。第二式代零得到一等于零。
* 若任给 a、b，方程 Θ(x,b)＝a 对 x 有唯一解，第一式已经给了一解。代 Θ(a,b) 作所求结果，这次 a 本身就是一解，和算出的那个解相等。换言之，有第一式在先，第二式恰好等于允许消去相同的右项。[两个读法](checks/Frege.lean#L389)。

[第 21 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=37>) 并用两式，另取结合律。[第 22–23 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=38>) 再要求相同的左项可以消去，称「完全单义」。接着说 *Wir nehmen nun an*，设有 n 使 Θ(a,n)＝a，称为 *Modul*。他推出 Θ(n,c)＝c 和 λ(b,b)＝n。这一步显示即使没有直接写出「唯一」，若有两个 n，它们都等于同一个 λ(b,b)。[第 29 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=45>) 写 *Ist 0 der Modul der Operation*，并引用前面的结果。[第 30 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=46>) 才以另加交换律为条件列出更多公式。

[弗雷格第 109 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=132>) 责备没有证明有且只有一个。存在还可以补。以下用圈代表 Θ。给定域中一个 a，令 e＝λ(a,a)，于是 e○a＝a。任取 x，(x○e)○a 和 x○a 相等，消去 a，得 x○e＝x。再在 a○(e○x)＝a○x 中消去左侧的 a，得 e○x＝x。这样也可见每一右单位 n 都等于 e，因 e○n 一面是 e，另一面是 n。见 [modulus](checks/Frege.lean#L405)。域若空，第一步选不到 a。若准许只取前项作运算，给定的两个项都能作右单位，消去左侧那一步失败。两处各有反例。

现在固定一张表时找单位的问题有了回答。哪张表叫通常的加法？这是弗雷格的另一问。连「零就是旧的零」也加上，仍可在整数上对调 5 和 6 的名字，先换名再相加，最后换回来。这样算 1＋1 和 1＋2 都没变，算 2＋3 得 6，连 4＋1 也变了。[sharedZero](checks/Frege.lean#L446) 同时核对全域解的唯一性。这最后的变化正指出再认旧运算还有何用。拿乘法作例子也得看域，汉克尔第 20 页自己提醒了用零作乘数时的问题。

## 科萨克以各类元素的数目判定复数相等

[科萨克 1872 年《算术原理》§2 第 16–17 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=17>) 说明自己很大程度上沿用魏尔斯特拉斯的讲授用语。数同种元素时，他暂把元素是什么撇开。若一个东西由多种元素组成，还要说有哪些种、每种多少。他把由几组异类、组内同类的元素合成的表象称作 *complexe Zahl*。紧接的一整句是

> Zwei complexe Zahlen werden gleich genannt, wenn die Elemente jeder einzelnen Art in gleicher Anzahl in ihnen vorkommen.

对每一个单独的种类，都须在两数中出现一样多个该类元素。他称相等的条件包括逐类查数。这个用词比今天只说有实部和虚部的复数宽。[第 18–19 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=19>) 转回一种基本元素及其等分，比较时允许逐组替换。比较由无限多项构成的数，又须查两边所含的每一个有穷成分。对无限多项和数值有界所用的「有限」尤其要分清。

[第 22–23 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=23>) 允许添去彼此对消的元素后再比较。需要 x²＝−y 有解时，他明写 ii＝−1，列 1、i、−1、−i 及乘法。随后把单位的个数重开为问题。[第 24–26 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=25>) 设各基本单位对加法独立，对乘积的各个系数写方程，问非零除数下能否从乘积求回另一因子。二维计算里取第一单位为正单位，第二单位经缩放可写成 i。[第 27 页](<https://www.e-rara.ch/download/pdf/30517292.pdf#page=28>) 研究三个单位，转而与高斯比较。这里须区分三个单位的论证与不限维数的主张。到这页为止，三元以上的情形还不能由这项特例推出。

[弗雷格 §§102–103](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=135>) 问，1＋i 究竟是想象一个苹果和一只梨，还是牙痛加痛风？科萨克第 17 页的下一句已经能在种类选定之后进行比较。第 23 页以后还约束了怎样相乘。若把问话收紧为哪一项规定了 i 所指的那个对象，为什么选择这种材料能进入分析的证明，逐类数数就还没有回答。这是一个可以继续争的问题。若把弗雷格的话抄成「科萨克根本没有等号、没有 i 的运算」，已同引文的下文冲突。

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

把整格关于实轴反射，所有实整数不动，加法和乘法都保留，两根却交换。因而凡随反射保留的筛选条件，都不能在这些根里选中唯一一个。这不妨碍先选出一个方向，然后处处按同一办法使用。再看[第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)弗雷格希望从复数相等读出实部相等。若整格的编码保加、保乘，还让不同实整数有不同编码，这项要求可以证明。若 p、q 同码，分别加上 −q 可知差与零同码。两边再乘以差的共轭，得到两个实整数同码。差的两个坐标的平方和便等于零。[逐步演算](checks/Frege.lean#L480)。

高斯第 637 页的注没有报康德的书名。他并列了两项观察。一旦规定了前后、上下，左右的区别也就确定了。要把对这一区别的直观传给别人，却须指给他看实际存在的物件。高斯认为后一件事正可支持空间有独立于我们直观方式的实在意义。可依次读康德[1768 年论方位](<https://www.korpora.org/Kant/aa02/383.html>)、[1783 年《导论》§13](<https://www.korpora.org/Kant/aa04/286.html>)、[1786 年论定向](<https://www.korpora.org/Kant/aa08/135.html>)。三处都动用左右，空间在论证里的地位却有变化。这里把它们作为比较，无法据原注指定高斯手上是哪一篇。

高斯在第 638 页说能指出直观意义就够了。弗雷格在第 113 页承认两条线段之间的规则给几何表示以所长，又坚持「1」在各处都指同一件东西。若证明所用的存在依靠几何直观，他就仍要称这种证明为综合的。两人完全可以同意平方为负一的条件不能选出唯一的一根，另在什么足以承认一种数上继续分歧。

## 乘积里两个字母的顺序

把[弗雷格 §100 第 111 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=134>)和[罗素第七章第 75 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=87>)并排看。为便于核对，第二行把罗素的 x，y，x′，y′ 依次改写为 a，b，c，d。

| 书 | 第一项 | 第二项 | Lean |
|---|---|---|---|
| 弗雷格 | ac − bd | ad + bc | [fregeProduct](../PhilosophyLean/FregeRussellBooks.lean#L7308) |
| 罗素 | ac − bd | ad + cb | [pairProduct](../PhilosophyLean/FregeRussellBooks.lean#L6471) |

在实数上交换两个因子没有影响。原先项目把两式共写为第二行，又把标量的规律弱化到用多少列多少。到这个抽象程度，两行能否互换就成了一个有内容的问题。现已在 §101 的编码定理和反例中按弗雷格的次序改写乘积，保留罗素那一行再作一遍证明，并分别订正相应的逻辑式、英文和证明依赖。

若乘法可交换，当然可换序。若加法有左零元，在两式普遍相同的条件下，取 (0,b) 乘 (c,0)，便得到 bc＝cb。整数上另造一种乘法，乘数为零给零，其余时候只取第一项。右单位、取负两次还原乃至乘法结合律都成立，(0,2) 乘 (3,0) 在两行却分别给出 (0,2)、(0,3)。[orderTest、russellOrder 与 orderMatters](checks/Frege.lean#L553)。从同码推出两坐标相同的证明仍能通用，原因在于它只用右乘 i 后的实部，正好是表中未改的那一列。

## 线段的两个字母

[《算术基础》第 106 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN606796916/PPN606796916.pdf#page=129>) 同一段先说 AD 要等于小边 AB，后面给「点」的概念却印作到 A 的距离等于 B。此处保留异文，在正文依前句读作 AB。参看[《几何原本》I.18](<https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI18.html>) 及所调用的 [I.3](<https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI3.html>)。先截取，再连线。∠ADB 是三角形 BCD 的外角，因而大于 ∠DCB。三角形 ABD 的两腰等长，∠ABD 等于 ∠ADB。整角 ABC 自然大于其中的 ABD。由此方才得到关于 ABC 和 BCA 的结论。只讨论能否去掉辅助项的 [auxiliary](../PhilosophyLean/FregeRussellBooks.lean#L4339) 没有把这些几何前提也证明出来。
