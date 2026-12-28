# 两列正整数的排列与序数运算

[罗素章](../systems/Russell.md) · [版次与校读](Russell-editions.md) · [序列与幂的补证](checks/Exponents.lean) · [有限小数](checks/Decimals.lean)

把奇数写在一列，各数的下一位写在旁边。

| 行号 | 第一列 | 第二列 |
| --- | --- | --- |
| 1 | 1 | 2 |
| 2 | 3 | 4 |
| 3 | 5 | 6 |
| … | … | … |

逐行读，三紧跟在二后面。先读第一列，再读第二列，三在二之前。后一个指示规定任意两项怎样比较，没人需要等到奇数写完才开始填第二列。[《数学哲学导论》第 91 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=103>) 明说给出那种关系是要紧的。本页先看这两列的格子，再看往格子里填零和一得到的整张表。后一问关系到[第 95 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=107>)的幂律。

## 乘法记号中指定块数的因子

罗素用左边的因子数块，右边的因子给出每块内部怎样排。康托尔的写法有过变化。两个因子若都是有限的，两种写法会给同一个序型。表中可以看出无穷时哪一行需要另算。

| 读格子的方法 | 《导论》及《数学原理》 | 康托尔 1895 年 | 所得序型 |
| --- | --- | --- | --- |
| 每行两个格子，排成一列行 | ω·2 | 2·ω | 进列 ω |
| 每列无穷多个格子，先左列后右列 | 2·ω | ω·2 | ω＋ω |

第一行给第 i 行第 j 格编号 2i＋j，两个下标都从 0 算。第二行的第一整列有一个严格晚于它的格子，第二列第一格。在通常进列中无穷多项绝不会全在某一项以前。见 [couples 和 productOrder](../PhilosophyLean/FregeRussellBooks.lean#L8858)。

- [康托尔，1895 年第 502–503 页 §8，式 (3)–(5)](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=23>) 取序型为 β 的 N，把每个 n 换成一块序型为 α 的 Mₙ。各块按 n 排，他写 α·β。
- [1897 年第 231 页 §17 末段](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0049/LOG_0024.pdf#page=26>) 回指[1883 年第 585 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=42>)的式子。他说明如今把被乘数写在左、乘数写在右，早先恰好相反。这次对调只涉及乘法。第 502 页的和仍把先排的一项写在左边，1＋ω＝ω，ω＋1≠ω。
- [《数学原理》卷三第 144 页，*263 综述末](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=150>) 明说沿用康托尔早期的约定，并举 2 与 ω。合作者把选择的理由追到 *172 的多因子积。卷二 [*166 第 384 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=411>) 中 Q × P 的项写作有序对 (x,y)，x 在 P 的场中，y 在 Q 的场中，**先比 y**。本项目的 `lex Q P` 把要先比较的 y 写在有序对左边。这样改动坐标的位置，连同先看哪一位一起改，关系保留。

## 进列的最小性与序型的比较

[第 83 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=95>)和[第 89 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=101>)都用 *the smallest of infinite serial numbers*。若只考虑前面一列、尾上加有限项、尾上再加一整列这样的例子，这句话用得着。可是[第 90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=102>)给“大于”下的定义，要小的一方能在大的一方里面找到同序的部分，逆向又办不到。这里的部分可以隔项取。

把通常进列倒排便能试出范围。倒排后每个选中的数前面都还有数，整个载集没有首项。通常进列的任何非空部分都有首项，故倒排的进列不能放进去。若通常进列能放进倒排的进列，把两边一起倒过来又回到刚才的不可能。`opposed` 证明两方向都不通。此处“最小”取对所有别项都小的意思。若只说没有哪一种无穷序列数严格小于 ω，还得另作判断。

《数学原理》卷三有很好的内部对读。[第 143 页 *263 综述](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=149>)开头也宽说 *the smallest of infinite series*。查[本节提要第 108 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=114>)和[*263·54 所在的综述第 144 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=150>)，实际比较的是 **无穷序数**。这里每个非空部分有首项。康托尔[1897 年 §15 A，第 221 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0049/LOG_0024.pdf#page=16>)的命题则专指第二数类，即可数无穷良序的序数。他从 ω 的每个真初段都只有有限多项得到最小性。

`leastOrdinal` 给出后一种限制下的一个证明，范围包括任一载集的数不属归纳数的良序。逐次取余下的第一项。去掉有限项后始终还有项可取，否则原来的数也是归纳数。取出的项依次相接，全都取到就与通常进列同序。若有一项永远没取到，这项晚于每一项被取出的项。一个良序嵌入自身时，不能把任何一点搬到这点以前。否则第一个被往前搬的点的像又会被往前搬。这个观察排除了从原序向进列的反向嵌入。Lean 用经典选取写出取首项的函数，首项在数学上唯一。和[从没有给定次序的类中选项](Selections.md)比较，所凭的资料多了一条。

现在再把“最小”读成“没有严格更小的无穷序列数”。这层意思可以保留。凡比 ω 严格小的序列都能放入通常进列，故自己也是良序。若它的项有无穷多，刚才的证明又会把通常进列放进它里面，违反严格小于。见 `inheritWell` 和 `minimal`。对所有无穷序列都不比它们大，容许有些不能比较，和凡无穷序列都能在里面找出一个通常进列，逻辑上有别。

## 紧跟在一组选出的项之后

[康托尔 1883 年第 548–549 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=5>) 提出用一定的先后来给一个无穷总体以 *Anzahl*。到[1897 年 §12，第 207–209 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0049/LOG_0024.pdf#page=2>)，第一个条件是有首项，第二个条件是若还有同时居于所选各项之后的项，就有最先的这样一项。定理 A、B 给出与“每个非空子集都有首项”的联系。[罗素第 92–93 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=104>) 也是先讲紧跟选集的项，再正式下定义。

取非空的 F。把在 F **每一项之前**的项收为 D。D 可以空。所有 F 项都在 D 之后，故有紧跟 D 的 a。若 a 不在 F，当它早于 F 中每项时，a 自己也得归入 D。若某个 F 项早于 a，那个 F 项已是 D 的严格上界，a 就排不上第一。于是 a 在 F 中且为首项。反过来，能取任一非空子集的首项，就取全体严格上界的首项。`wellBySelection` 连空选集也许取，此时首项条款已放进同一条件。若载集本身也空，这个全称式空真。康托尔 §12 明列第一项，直接与其定义对照时须取非空载集。

这一点使超限归纳有了用场。ω 后添一项，从第一项总能把“我在第一段里”传给眼下这项的下一项，传不到末项。可选出第一整段，末项恰是紧跟这段的项。把性质从所选各项传给这个位置，才会遇到原先漏检的一步。见 [selectionInduction、successorOnly](../PhilosophyLean/FregeRussellBooks.lean#L8978)。

若只要求有首项和每项都有紧邻的下一项，考虑一条进列，接一条倒排进列，再接一条进列。所有单项都经得起检查，可是第一整段之后没有最先的一项。[firstAndNext](checks/Exponents.lean#L351) 把这三段接起来逐一验过。从任意非空选集走到紧接项的那条归纳法，也能反过来检验良序。若 F 非空却没有首项，拿“排在 F 的一切项以前”作试验性质。首项若存在就有这个性质。若一批有这个性质的项有紧接项，则它至多到 F 的每项为止，而且不可能等于某个 F 项，否则 F 有了首项。这个性质就会由归纳传给所有项，连 F 的成员也得排在自己以前。[byInduction](checks/Exponents.lean#L385) 由此补了逆推。

## 给正整数重排一个稠密的次序

[第 93–94 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=105>) 的小数是**有限的正小数**，末尾的零已删去。否则 .12 和 .120 是同一位置，抹去小数点后会留下两个数。先取从 .1 起到 1 为止而不含 1 的部分。抹点得到所有不被 10 整除的正整数。再把 .1 以下的添进来。窄的一步是把小数点后、第一位非零数字以前的零统统挪到末尾。

| 小数 | 去掉前导零的数字 | 添到右端的零数 | 正整数标签 |
| --- | --- | --- | --- |
| .0012 | 12 | 2 | 1200 |
| .12 | 12 | 0 | 12 |
| .2 | 2 | 0 | 2 |

所以现在 1200 在 12 之前，12 又在 2 之前。原书说首位较小者在前，接着讲逐位比较，已经回到没有前导零的那一族。把这一比较直接用于右栏三个整数会弄错前两项。

用 m 写去掉前导零后的数字，10^d ≤ m < 10^(d＋1)，又有 m 末位非零。小数的分母为 10^(d＋1＋z)，抹点后的标签为 m·10^z。标签里所有尾零都来自原来的 z，故可逐一还原。只须在两个小数公用的位数上把短缺位置补足，较小的数再往后添一位 1，便得到夹在当中的小数。保留右端，依次用新点作左端，就列出了无穷多项。

[Decimals.lean](checks/Decimals.lean) 的 `both` 检查抹点的配法，`endpoint` 说明从十分之一开始的作用，`onNumbers` 在正整数本身上检验这一严格全序稠密且非良序，`infinitelyBetween` 给出插入的进列。旧表 [denseCountable](../PhilosophyLean/FregeRussellBooks.lean#L9017) 用的是第 94 页的另一例，即正的有理比。

## 把表里的每一格填上一个值

[《导论》第 94 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=106>) 列三条幂律。先只数表的张数。若格子由两套下标 b、c 标记，把表分成一列列再合起来，填法没有丢。同样，每格要填一对值，可以把两值分写在两张表上。检查 [cardPowers](../PhilosophyLean/FregeRussellBooks.lean#L9121) 的最后一项，左边的函数 h 给 c 一个从 b 取值的函数，右边的函数在 (b,c) 的值就是 h(c)(b)。这里只证明配尽，条件里没有先后。

现在看[第 95 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=107>)。罗素说第二条不再一般成立，又说第一、第三条仍成立，并将读者指往《数学原理》卷二 *172–176。为免让底本换了乘法的写法，以下把**两处原文**和**所作解释**逐层分开。

1. 卷二 [*176 综述](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=471>)取从 Q 的场到 P 的场的所有函数。若它们在 b 处取值有 P 的先后，且在 Q 中先于 b 的每一个其他位置上都同值，前一函数便与后一函数有 P 的 Q 次幂这一关系。见 [*176·19](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=473>)。指标良序且值有严格全序时，可以说“找出第一处不同再比值”。`ordered` 证明这时任意两张不同的表确能比较。
2. 把 Q、R 两段指标接起来，先比 Q 表，再比 R 表，正好就是先比第一段的所有格子。第一条因而可以成立。卷二 [*176·42](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=474>) 用非空、场互不相交的指标关系。`powerSum` 对带载集的关系用左右标签分开指标。不要拿空指标来略去原来的条件。用函数表示时有唯一一个空函数，用关系的场却见不到这孤单的一项。见卷二 [*176·14、*176·151](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=473>)。
3. 再把外层 R 的各个位置排开，每个位置各放一张 Q 表。两张大表一有异同，先问外层哪张小表先不同，再问那张小表的哪一格先不同。把各格排成一个积，**先 R，后 Q**。卷二 [*176·57 第 455 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=482>) 原式将 (P^Q)^R 与 P^(R × Q) 配成同序。该命题写有外层 R 不自连的条件，`outerFirst` 在逐项展开时用到它。`powerPower` 给出配法和逆向。再看 [*186·15 第 493 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=520>)，关系数也按这个顺序写。

这里所用卷二为[第二版 1927](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=1>)。查[1912 年版的电子转写](<https://www.gutenberg.org/files/78255/78255-h/78255-h.htm#Page_458>)，[*176·57 第 470 页](<https://www.gutenberg.org/files/78255/78255-h/78255-h.htm#Page_470>) 与 [*186·15 第 508 页](<https://www.gutenberg.org/files/78255/78255-h/78255-h.htm#Page_508>) 指标先后相同。页码已有移动。这两次对照支持下表中的读法，未据此推断《导论》写作或排印的过程。

| 讨论的对象 | 再取一次幂 |
| --- | --- |
| 基数，《导论》第 94 页 | (α^β)^γ ＝ α^(β·γ)，交换两个指标不改张数 |
| 《导论》第 95 页照印本 | (α^β)^γ ＝ α^(β·γ) |
| 按第 91 页的积，读卷二 *176·57 的关系幂 | (α^β)^γ ＝ α^(γ·β)，外层指标在前，适用于上列条件 |
| [康托尔 1897 年第 233–234 页 §18 E](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0049/LOG_0024.pdf#page=28>)，以第一、第二数类为范围 | (γ^α)^β ＝ γ^(α·β)，他在此处把数块的因子写在右，幂按递推及极限规定，底数大于一 |

最后一行还须弄清幂的意义。康托尔的 γ^0＝1，走到下一项便再乘 γ，走到极限处取此前各幂的极限。取 γ＝2，在 ω 处得到 ω。卷二的做法把无穷二值串**全收进来**，有多少串由对角论证可知。再看只在一位写 1 的那些串，1 每往后挪一位，整串反而更早，这一族没有第一串。`notWell` 给出这个非空子类。卷三 [*251 第 18 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=24>)和 [*255 第 59 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=65>) 已特意区分成序与良序。后者还说明为什么序数的不等式在幂上不能照常使用。

## 第 95 页的幂与函数表的比较次序

取 α 为两项 0、1，β 为通常进列，γ 为两项序。用开头的表，把格子里的数擦去，每格任选 0 或 1。所有表都可以拿来，重复的行也可以。

- (2^ω)^2 先比完整的左列。左列相同时才用右列。Lean 中写作 `blocks`。
- 2^(ω·2) 按第 91 页约定逐行比，每行先左后右。Lean 中写作 `stream`。

只举两张表次序翻转，仍留下一问。也许另有一种配法，能不照原样搬格子，却把全部先后关系保住。以下论证把这种配法也排除。

固定一种左列 x。右列全写 0，得一张低表 L(x)。右列全写 1，得一张高表 H(x)。左列皆为 x 的表就在这两张之间，含端点。若 x 先于 y，H(x) 在 L(y) 前。这就给每一种左列分得了自己的一段。

假设有一个保序嵌入 f，把这些表嵌进逐行比较的表。f(L(x)) 和 f(H(x)) 有第一行不同，记作第 k 行。给 x 记一个号，写下 k 和 f(L(x)) 从开头到第 k 行为止的全部格子。这样的有限记录可用一个自然数写下。

两个左列 x、y 若共用一号，设 x 先于 y。f(L(y)) 和 f(L(x)) 连第 k 行也相同，故在 f(H(x)) **以前**。可保序要求 f(H(x)) 在 f(L(y)) **以前**。所以每种左列都得有不同号码。这迫使所有无穷二值串都能用自然数编上互异的号，与对角论证冲突。

[`noEmbedding`](checks/Exponents.lean) 检查这个较强的结论。`printedFails` 据此排除照印的第三条，条件是如第 95 页自己所指，取卷二的关系幂并沿用第 91 页的积。`unequal` 还检验第 95 页关于第二条的判断。取两个底数都为 2、指数为 ω，分成两表和每格写一对正好又是这个例子。所有表恰好配尽仍然成立。
