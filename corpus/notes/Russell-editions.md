# 罗素《数学哲学导论》与所引原书的公式校读

[回罗素章](../systems/Russell.md) · [逐条补证](checks/Russell.lean) · [弗雷格的计算](Frege-editions.md)

《数学哲学导论》首刊于 1919。下引页数用[伦敦 Allen & Unwin 标作第二版的 1920 年印本](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=8>)，在所链扫描中，正文印页加十二得 PDF 页。底本的[古腾堡电子转写](https://www.gutenberg.org/ebooks/41654)用页尾标识。例如两个页标 20、21 之间的文字在印本第 21 页。旧表的 page marker 保留为电子定位，新注直达印页。另查 [Kevin C. Klement 校订本的异文表](<https://courses.umass.edu/klement/imp/imp.html#appchanges>)。凡提到手稿字样，依据是该表所记的比勘，未直接检看手稿。以下几处要用例子来判断异文究竟改变哪些结论。

## 皮亚诺各版中零、数和后继的五条规定

[罗素第 5–6 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=17>) 的三项原始观念是零、数、后继。他在这一章用数指自然数类。五条说零是数，数的后继是数，后继相同的数相同，零不作数的后继，以及归纳。书上把逻辑另计。曾经以一开头的皮亚诺著作里能否找到这五条，得看年份、看符号的用法。

* [1889《算术原理》§1，第 1 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN618102493/PPN618102493.pdf#page=20>) 以 N 表正整数，1 表单位，a＋1 表 a 的后继。等号也列在解释栏中。公理共九条，2 至 5 谈相等和数域。1、6、7、8、9 中可辨出与罗素五条相应的内容，但以一为首，7 把后继同一和原数同一写成双向，9 在归纳步明列 x 属于 N。读到[第 2 页第 18 条](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN618102493/PPN618102493.pdf#page=21>) 的 a＋(b＋1)＝(a＋b)＋1，别再找 a＋0 的起步。a＋1 原已有解释。
* [1895 年第三部分第 23 页第 34 条](<https://www.asut.unito.it/peano/pdf/opere/1895g.pdf#page=1>)，皮亚诺与布拉利–福尔蒂在阶乘等式子之后，给 N 补进零，写作 N₀。这个记号的出现只能说明那里用到了含零的类。到 [1898《数学公式集》第二卷 §2，P001、P002](<https://www.asut.unito.it/peano/pdf/opere/1898f.pdf#page=5>) 才看得出这里要对照的整组次序。原始记号是 0、N₀、＋，后一个先读作后继，a＋ 末尾的加号后面没有缺字。P002·1 至 ·5 的顺序和罗素完全相合。[第 5 页 P010](<https://www.asut.unito.it/peano/pdf/opere/1898f.pdf#page=7>) 定义 1＝0＋ 等数码。[第 6 页 P011](<https://www.asut.unito.it/peano/pdf/opere/1898f.pdf#page=8>) 由 a＋0＝a 和 a＋(b＋)＝(a＋b)＋ 定义二元和，继而导出 a＋1＝a＋。此时才可通用两套写法。
* [1901 年本第 39–43 页](<https://archive.org/download/formulairedemath00pean/formulairedemath00pean.pdf#page=51>) 重新排列。第 39 页还点出 1889–1895 年 N 旧指从一起的数。第 40 页写和，41 页列 N₀ 是类、零属于 N₀、后继封闭、归纳。[第 43 页](<https://archive.org/download/formulairedemath00pean/formulairedemath00pean.pdf#page=55>) 才把同后继可消去和不回到零列为原始命题。各条被调用的时间不同，不能只数一个标题下印了几行。
* [1908 年第五版第二部第 27–28 页](<https://www.asut.unito.it/peano/pdf/opere/1908a.pdf#page=36>) 用 ·0 至 ·5，归纳居 ·3，·0 是 N₀ 属于类这一层的条件。现代 Lean 谓词 N 的类型已经给了它这个位置。[第 29 页](<https://www.asut.unito.it/peano/pdf/opere/1908a.pdf#page=37>) 和[第 32 页](<https://www.asut.unito.it/peano/pdf/opere/1908a.pdf#page=39>) 分别按右项递归写加、乘。乘法的后继式是 a×(b＋1)＝(a×b)＋a。罗素第 6 页只写加法一步，随即说积也可同样定义。主库 `timesRec` 把这一步补出，保留了加项的次序。

[1898 年第 2 页](<https://www.asut.unito.it/peano/pdf/opere/1898f.pdf#page=6>) 尤其重要。皮亚诺自己说，有无穷多个系统满足全部五条。例如把 N₀ 和零换成 N₁ 和一。他接着说这些系统都与数有双向对应，从它们抽象出数，或说这个系统有且仅有已说出的性质。他正在同时说明命题的独立性和系统之间的共同点。到[罗素第 7–10 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=19>)，一百起步、隔项取偶数、从一起逐次折半的例子，落在「怎样才算给数词以确定意义」这一问上。能让纯粹数学在各个解释下成立，仍须说明我们怎样知道有这样的系统，怎样用一和二来数鼻子和眼睛。不能由这个追问倒推皮亚诺未看出有众多解释。

### 归纳条件中全称量词的范围

记 A 为背景，N 为其中的数，z 为选定的零，s 为后继。为比较两种句法，暂让 s 在整个 A 上取值。写「对每个测试类 P，若 P 收 z，且满足传递条件，则 P 收遍 N」。传递条件有两种写法。

| 取哪一句 | 对 A 中每个 x 所查的条件 |
|---|---|
| 1898 年 P002·5 和 1908 年 ·3 所印的类式 | P(x) → P(sx) |
| 1889 年第 9 条的归纳步，以及罗素第 6 页的 every number which has the property | N(x) ∧ P(x) → P(sx) |

若 z 属 N，N 对后继封闭，用第一句检查 N 与 P 的交就得到第二种归纳。反过来可以直接忘掉 N(x)。看 [`inductionScope`](checks/Russell.lean#L19)。后继在数域之外的取值，对这组完整条件无影响。

拆开试独立性时就会看出差别。以下 [Lean 演算](checks/Russell.lean) 中，编号按 1898 年。每次验另外四条，再拿出一条失败的具体见证。

| 拿掉 | 解释 | 发生了什么 |
|---|---|---|
| 1 | N 只收正整数，z 仍是零，s 为加一 | `omitZero` 中，凡从零一直往后传的类仍收遍 N。若改为只从数传，只收零的 P 也合格，抵达不了一。 |
| 2 | N 收零、一、二，二的后继给三 | `missingThree` 中，抵达二以前的步数够用。若 N 改收零和二，`skipOne` 中只收零、一的 P 会卡在域外的一。这次两种归纳也分开了。 |
| 3 | 零之后是一，此后永为一 | `repeats` 中，零与一不同，后继相同。若把后面每个位置都当成新的数，就没有这个反例了。 |
| 4 | 二十四小时的钟 | `clock` 中，二十三的后继为零，各小时仍能从零出发逐个走到。 |
| 5 | N₀ 并上 i＋N₀，后继各自加一 | `addedCopy` 用两种记号区别原列和虚部为一的列。原列单独就含零且封闭。 |

后三例见 1898 年第 2 页。头两例的原型和钟面的逐项讨论见 [1908 年第 28 页](<https://www.asut.unito.it/peano/pdf/opere/1908a.pdf#page=37>)，`skipOne` 是另作的变例。1908 年第 28 页还有两项。第三例把数域改成非负有理数，仍加一。`half` 在主库的下段模型中按值识别有理数。含零而只收自然数的类对加一封闭，没收到二分之一。第六例保留「是数」，另规定所有类中惟独把数域排除在 Cls 之外。`omittedClass` 把数安在偶数位置，让所有背景位置构成的类仍能参加归纳，所以不靠清空测试类来取胜。这个例子要允许改变 Cls 的解释。若预先认定每个谓词都给一类，·0 早在所用逻辑内决定了。

## 用含零且对后继封闭的类定义归纳数

[第 21 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=33>) 说，从零走有限次这个说明，恰在要定义有限数的地方先用了它。罗素用「含零并对后继封闭的每个类都收它」来选出项。主库用已经有的 Lean 自然数作步数，证明这组项与有限步抵达的项相同。该比较有一个现成的计步者。书中提出定义的困难不能靠调用那个计步者化掉。

同页印着小于一千。取九百九十九，下一项就越界。[校订本](<https://courses.umass.edu/klement/imp/imp.html#notless>)据手稿补入 not。补字使中间的例子和前后两个一样都对后继封闭。它尚不能替这一段开头的「等价」决定量词范围。令 P 为自然数性质，逐次试读。

1. 若要求存在 k，所有不小于 k 的数都满足 P，空性质会被排除。它却从未违反传递条件。
2. 即使要求 P 有实例，只需把零单加到一百起的尾段上，整条尾段仍在，零到一却不再传递。
3. 若断言 P 处处不成立，或存在 k 使每个 n 满足 P **恰在** n 不小于 k 时，便与传递条件等价。对有实例的 P，取最小实例，依次传给它以上的项即可。

第 1 项连同印本的例子在主库 `hereditaryChecks`。补字、反方向的例子和完整等价见 `emended`、`loose`、`tails`。这是在已建成的自然数序上复算。第 3 项的「恰在」和空项说明都由此处加明。

## 单向试题看不见的漏号

[第 26 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=38>) 印的第一项是 −1。依次向右走，负半边绝对值减半，正半边翻倍。罗素问 −1/8 是否为 1/8 的祖先。负号一经有了就不丢，因而答否。反向同样不通。`eighthsSeparated` 与 `reversePrint` 分别验两个方向。

[古腾堡本第 25 页标之后](https://www.gutenberg.org/cache/epub/41654/pg41654-images.html#Page_25) 的首项少了负号。若按位置区分同样写着 1 的两处，关系图没改。若按同一数值合并两项，则出现一条新路。

> 1/8 → 1/4 → 1/2 → 1 → −1/2 → −1/4 → −1/8

`sameAnswer` 表明这时从 −1/8 出发仍到不了 1/8，恰好仍答对书里的题。`changedConverse` 用反方向才把两份文字区分开。这里证明的是漏号与两项按值合并一起造成的后果。

## 同一页上，个体换作了数

[《数学的原则》§120 第 124 页注](<https://archive.org/download/principlesofmath005807mbp/principlesofmath005807mbp.pdf#page=166>) 已经比较皮亚诺的版本。罗素明说知道 1901 年另列「数是类」，自己认为这已由零是数蕴涵，沿用早本。上方六例中 `omittedClass` 的变释恰好让这条蕴涵不成立。若规定只有类才有成员，变释便不再获准。这一分歧先涉及资格条件。

[§§120–122 第 125 页](<https://archive.org/download/principlesofmath005807mbp/principlesofmath005807mbp.pdf#page=167>) 的注直指[皮亚诺 1899 年本第 30 页](<https://www.asut.unito.it/peano/pdf/opere/1899b.pdf#page=16>)。这让我们能分辨「个体」和「数」在同一页上怎样轮换。回看[第 29 页 §20 第 2·5 条](<https://www.asut.unito.it/peano/pdf/opere/1899b.pdf#page=15>)，归纳步从 x 属于 s 过渡到 x 的后继也属于 s。第 30 页开头的解说写的是 un individu x。隔一行的换读却已写成 pour le nombre x。罗素第 125 页取了后一种，写 every number belonging to s，随即照搬第一例，删去零，零和后继仍照常解释，其余四条据说不动。

这句话若以改过的 N 来限 number，就过不了检验。测试类 s 只收零。它收了零，且其中没有一个 N，所以关于「属于 s 的每个数」的传递要求全过。要是归纳还能用，一切数都得落在这个 s 里。可是零已不是数。`mustBeEmpty` 证出以这一句归纳和零在域外为前提，N 只能为空。若允许空数域，第一条仍能独立。若依第 29 页的类式，取自然数背景且后继处处为加一，`omitZero` 证出原例可用。失效的是将第一个试验配给换读以后那句归纳。

同页还有两件值得分开算的事。第二例把数字限在零至九。罗素说可把十换作任一指定的有限整数。`shortList` 加上必要的正界要求。第五例把后继改成加二，却保留全体自然数作数域。偶数类含零并封闭，哪里也走不到一，见 `stepTwo`。在[《导论》第 7 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=19>) 再次见到加二，罗素这回连数域也改为偶数，五条全真。试验换了一个条件。

到 [§122 第 125–127 页](<https://courses.umass.edu/klement/pom/pom.html#sec122>)，罗素译出皮亚诺关于抽象的那一段，问满足同样五条的系统彼此靠什么区别。若像认出黄、蓝一般认出零和一，常项已经给定。若只规定一类满足条件的三元组，各项仍是变项，还须说明至少有一个实例。而且只要有了一个，把首项删掉、下一项当新首项，还会有别的。`dropOne` 和 `many` 展开这最后一步。这次删零连 z 也变，当然不与 `omitZero` 冲突。罗素本人提醒，用「无穷多个」讲这件事还得防止先行使用要说明的数的意义。

## 换用线上两点重新定线

[《导论》第 39 页注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=51>) 把读者引到《数学杂志》第四卷第 55 页起，以及[《数学的原则》§375](<https://courses.umass.edu/klement/pom/pom.html#sec375>)。对照皮亚诺 1894 年〈论几何学基础〉，可以把原理的重新取舍看得很清楚。记 B(a,x,b) 为 x 介于 a 与 b。皮亚诺写 x ∈ ab，ab 指开段。

| 1894 年条次 | 《导论》条次 | 角色 |
|---|---|---|
| [III、V、VI，第 55 页](<https://www.asut.unito.it/peano/pdf/opere/1894c.pdf#page=3>) | 1、2、3 | 有中项则两端有别，端点可交换，中项异于端点。 |
| [VIII，第 57 页](<https://www.asut.unito.it/peano/pdf/opere/1894c.pdf#page=4>) | 4 | x 在两端之间，从一端到 x 的开段仍落在原段中。 |
| [IX，第 58 页](<https://www.asut.unito.it/peano/pdf/opere/1894c.pdf#page=5>) | 6 | 比较同一段内两点。 |
| [X、XI，第 60 页](<https://www.asut.unito.it/peano/pdf/opere/1894c.pdf#page=6>) | 7、5 | 比较同一延长段上两点，及把前后叠合的两个三点判断接起来。 |
| IV、VII，第 55、56 页 | 未列入这七条 | 两异点之间还有点，过第二点后还可再取点。 |

[皮亚诺第 61 页](<https://www.asut.unito.it/peano/pdf/opere/1894c.pdf#page=6>) 把两个端点、中段、两侧延长部分合为直线。他说明换用线上任意两个不同的点都能定回原线。若 c 在 a 与 b 之间，则 (a,b)＝(a,c)，延长段上的点也可这样做。[第 63 页](<https://www.asut.unito.it/peano/pdf/opere/1894c.pdf#page=7>) 还举整数列和含端点的零一实区间来分别试去掉 IV、VII 的后果。§375 列九条，含这两条存在要求。《导论》第四章问三项关系如何产生一个有先后的系列，保留七条，且说任何有这些形式性质的关系都可用。

在[第 40 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=52>) 选定 a 先于 b。两侧延长部分、端点和中间合成五区。比较跨区的点看区序，区内再照原来的介于判断比较。主库的 `lineSerial` 只用了第 1 至 4、第 6 和第 7 条，已经能证明所得严格序不可自返、传递且相异点可比。换端点再定线，就能看见少掉第五条的后果。

给四点 w、a、b、e。只给 w–a–b 与 a–b–e 两项介于判断及各自的反向。六条全成立。用 a、b 划区，顺次排得 w、a、b、e。单看这个顺序，a 当然在 w 与 e 之间。原来给的三项关系里却没有这一条，以 w、e 定线，连 a 也不在上面。见 `changingAnchors`。

[补证](checks/Russell.lean)分两路。

* `shorter`、`slide`、`anyPair` 用七条证明，原线上任意两相异点定出的线相同。若中段有点可以移入，若在延长部分则可以移出。没有在证明中预先索取这样的点。
* `recoverAll` 对线上的任意三点证明，原关系 B(x,y,z) 恰当排成 x、y、z 或 z、y、x 的次序。`fifthExactly` 反过来从「左到右的任意三点都能读回 B」推出第五条。取外侧两点和第二个起始点即可。这一要求在其余六条上同第五条等价。

这个等价陈述是对原书几步论证的补充。它说明把所生的序用来解释原来的三项陈述，较之单问有无次序，多了什么要求。

## 环球路线上的苏伊士与旧金山

[《导论》第 40–41 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=52>) 让人沿同一条路线周游世界。从英国到新西兰，可以经过苏伊士，也可以从另一头经旧金山。单问苏伊士在不在英国和新西兰中间，尚未说定。若把英国和新西兰看成一对，苏伊士和旧金山看成另一对，则不论往哪个方向，在第一对两地之间总会经过第二对中的一地，反过来也一样。罗素要保留的是两对的交错。若已选好方向，三项就能说从哪一点先遇哪一点，那多出了一项原问题没有给的约定。

### §194 与 §203 中四个字母的配对次序

[《数学的原则》§194 第 205–206 页](<https://courses.umass.edu/klement/pom/pom.html#sec194>) 的 ab‖cd，左边成一对，右边成一对。在 [§203 第 214 页的图](<https://archive.org/download/principlesofmath005807mbp/principlesofmath005807mbp.pdf#page=256>) 旁，abcd 改表示 a 与 c 由 b 与 d 分隔。下表 S 用后者。换一种记法，第二项和第三项要交换位置。

| §194 | §203 |
|---|---|
| ab‖cd | S(a,c,b,d) |
| ac‖be | S(a,b,c,e) |
| ac‖de | S(a,d,c,e) |

表中前两项推出第三项是 §194 第五条。在 §203 先把第一行反读为 S(a,d,b,c)，再与第二行合用第五条，恰得第三行。反过来也行。见 [`letterOrder`](checks/Russell.lean)。

### 从圆周上的分隔得到线序并恢复分隔

§203 的五条按以下范围读。每对由两个相异点组成。说任取四个点总有一种分隔，只对四个相异点提出。若在这里把四个字母全换成同一点，第三条和第四条立即冲突，见 `coincident`。

1. S(a,b,c,d) 同 S(b,a,d,c) 等值。
2. S(a,b,c,d) 同 S(a,d,c,b) 等值。
3. S(a,b,c,d) 排除 S(a,c,b,d)。
4. 四点互异时，S(a,b,c,d)、S(a,c,d,b)、S(a,d,b,c) 至少一项成立。
5. S(a,b,c,d) 和 S(a,c,d,e) 合起来给 S(a,b,d,e)。

[§204](<https://courses.umass.edu/klement/pom/pom.html#sec204>) 要把五项作一次缩写。若第五条的两个前提都有了，他便把 abcde 写在一起，表示删去哪一个字母，余下四个都成分隔式。这一步书中注说略证。`omit` 用轮转、倒向和第五条三次所得的结果分别是 abde、abce、bcde。再加两前提，五项俱全。

以下走法由本项目给出。它和书上列十二种位置的办法共享三个定向的参照点。它直接复用前面的直线证明。

* 选 p 暂且拿开。在剩下的点上，让 B(x,y,z) 表示 S(p,x,y,z)。逐条推回直线的七个条件，见 `openAt`。分隔第五条立即给了介于第五条。证明其余几条时，四个位置的轮转和排他都要用到。
* 任选余下两点 b、c 使 b 在前、c 在后。每个别的点落在由它们定出的线上，见 `covers`。这一点需要四点分隔的三分条件。一般直线七条容许还有线外的点。应用五区排法，把 p 放回最前，`faithful` 和 `ordered` 分别检查逐点无遗漏无合并，所得的确是严格全序。
* 看四项依次递增。如果第一项就是 p，后面三项的介于判断正表示这四项分隔。若都在 p 后，分别取前三项和末三项，再用五项删一的结果。轮转和倒向给出八个可读的排列。其余配对会同排他条件冲突。`recover` 对任意四项证出交错与原分隔双向相合。
* 反过来，给任意严格全序，以那八个排列规定分隔。`produces` 证明五条。先从某一项出发，沿一个方向读余项。相邻两对先后合成仍有同方向的先后，因而两次分隔一旦共用三个位置，就不能在中途把方向换掉。

[§205](<https://courses.umass.edu/klement/pom/pom.html#sec205>) 称这种还原为形式的，提醒读者给定方向时所用的三点不可略去。`reversed` 表示倒转整条序后分隔判断无一改变。`journey` 把四个地点按一次行程排成英国、苏伊士、新西兰、旧金山。倒转以后，先遇到哪一地变了，互相分隔的两对没有变。因而从分隔恢复**某个**合用的序，同从分隔认出**原先采用的**方向，结论确有强弱。

## 第 44 页的谓词不相容与关系的方向

[第 44 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=56>) 试把某些关系判断改作给各项归属谓词的说法。两类一样多，便说它们有同一数谓词。若某个对称关系只能出现在相异者之间，罗素说可以用不相容的谓词来讲。随即他又说，谓词的同与异都是对称的，不能这样处置有方向的关系。读这一段要防止把不相容缩成写法各异，或将表述的对称性扩张到任意谓词语言。

* 一项只领一个标签，以异标签来定义 R。让零只同一发生关系，一只同零发生关系，二同谁都不发生关系。二的标签就得同时等于零、一的标签，和零、一相异的要求冲突。这是主库 `singleDifference`。
* 给各项一个谓词，把不相容解释为找不到两谓词共同适用的实例。允许另取实例域时，任意对称非自返关系都可这样表示。取对象对为实例，给 x 的谓词收下每一对含 x 且两端不发生 R 的实例。x 自己就有 (x,x) 可用。若 x、y 不发生 R，则 (x,y) 两边都收。若发生 R，则没有一对两边都收。见 `allSymmetric`。
* 若必须在原来那些对象中找实例，这一步会失败。把五点分为二点组、三点组。组内相异点不相容，组间相容。跨组有六种配对，各须共同实例，任何两对共用一个实例都会使某组的两个不同谓词相容。只有五个位置可用。`fiveObjects` 复用前面关于有限数与真部分的证明，连「每个对象须能满足自己的谓词」这一要求都不加。
* 不论实例放在哪里，「没有共同实例」总是对称的。`noDirection` 验的正是这句话。若「不相容」要说的是不能同时为真、有理由排除，或在一门科学中有内在冲突，单凭这些集合运算尚未解释那一层意思。

## 亲属称谓和相对积的次序

[第 47 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=59>) 的定义是，x 先以 R 对 y，y 再以 S 对 z，才有从 x 到 z 的相对积。[第 48 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=60>) 用亲属关系说明换序通常改变结果，却把先 parent 后 brother 称为 uncle，反过来称为 parent。对读 [1903 年《数学的原则》§29](<https://courses.umass.edu/klement/pom/pom.html#sec29>) 的外祖父例，先 father 后 mother。[怀特海与罗素《数学原理》第一卷第 269 页 *34](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_269>) 还明举 brother 后接 father 得 paternal uncle。两书在取积次序上与第 47 页相合。

取零、一为兄弟，二、三为零的两个儿子。先亲子再兄弟，零可以通过二到三。一可以通过零到三，这条却先走兄弟再走亲子。主库 `kinship` 因而保留了原书要说明的换序差别，并指出具体称谓的问题。

只将两句对调也需要补条件。假定一个人只要是某兄弟的亲长，就是那个兄弟的同胞的亲长。那么先亲子后兄弟，所得确实都是亲子。要收回所有亲子对，还要每个孩子都有一个同亲长的兄弟给第一步作见证。`family` 证明这条在前述假定下既必要又充分。`onlyChild` 只留一对亲子，谁也没有兄弟，两种积都空。现实亲属称谓、半同胞和姻亲需各自规定，例子只使用写出的两种边。

## 第六章图二的关系域和相似对应

[第 52 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=64>) 把城镇放在地图上。第一座城在第二座以北，第一点便在第二点的上面。到[第 54 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=66>) 要求双向对应，取的项是参加过关系的项。现实地图上有没有把路旁一所孤房画进去，同一个关系图里要不要把一个从未连线的点也算进去，必须先有说明。否则光是「有几项」也说不清楚。

一个容易被这个约定牵动的例子是系列的和。[第 57 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=69>) 要从第一个关系域的每一项连到第二个关系域的每一项。[第 58 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=70>) 顶端在 *the sum or product* 和 *which they are taken* 之间印有一整行 *of two relation-numbers generally depends upon the order in*，所查[电子转写](https://www.gutenberg.org/ebooks/41654) 此行脱落。正向自然数后接反向，与先反向后正向相比，有无第一项便能分辨两者。

把两块内部的关系各换成一个相似关系，原有的配对还能用于关系的和。[`fieldSum`](checks/Russell.lean#L1131) 先取两块的实际关系域，给出两和之间的同构。若把所有孤立项也拿来连新边，和的结构就不只看原来的关系数了。一项和两项的背景上都只取空关系，双方的关系域相同，都是空的。各自另接一个孤立项，把左块**背景**的每一项都连过去。前者成两项的序，后者左边两项仍不可比。见 [`joiningIsolated`](checks/Russell.lean#L1149)。照书里从边取域的办法，两块空域之和仍是空域。要讨论只有一项的严格序列，也须另行指定原来那一项。

![图二的七支箭和添加 ae 之后的八支箭](arrows.svg)

左图依[第 60 页图二](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=72>)重画，右图依[下一页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=73>)首句加一支弯箭。对着同名的五个点，所有旧有的边都保住了。可是「有一点指向其余每一点」现在真了。左图没有任何一点办得到。即使另想一种配点的办法也无效。主库 [`sourceInTheTwoMaps`](../PhilosophyLean/FregeRussellBooks.lean#L5345) 把这个判断写成一句完全不用 a 或 e 作专名的话。

罗素在第 61 页紧接着谈现象及其客观对应项。他说在他所说的假设之下，一切有可传达意义的命题应当在两个世界同真同假。[第 62 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=74>) 还提到有人根本不承认这样的对应。要把前一句当作可逐式查的判断，得说明所谓对应涉及哪些关系，「可传达」又收进哪些句子。

* 主库 [`translation`](../PhilosophyLean/FregeRussellBooks.lean#L4819) 选一个二元关系、同一号、否定、合取、全称量词。两个域之间若有一一且双向保边的满对应，变量的值一并送过去，每个式子真假不变。
* [`allFormulas`](checks/Russell.lean#L1063) 从另一头查。先给满射。如果凡式子在旧赋值下真，它就会在相应的新赋值下真，试不等式便知没有两项被合并。试原子关系和它的否定便知不仅旧边留下，原来不连线的也仍旧不连。这一步要能指定每个变量的值。没有声称两个结构只要同意一切闭句就同构。

## 从三英尺外和半英里外看同一次皱眉

[《物的分析》第二十四章第 250–251 页](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=259>) 谈到任意项数的关系。说「早于具有传递性」，其中「早于」从经验来，换成变量，剩下的式子就能由逻辑表达。这说明罗素此处如何使用「逻辑性质」一词。谈「只有结构能推出」时，他还没有把它限于本文选择的那种语言。

到[第 254–255 页](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=263>)，罗素已准备放宽一一条件。三英尺外看得出一个人皱眉，半英里外可能看不出来。近处的两种状态可以给远处同一种外观。原文把多对一的关联叫 *semi-similar*，半相似。[印本第 255 页](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) 有个很值得保留的配字问题。

| 保持书中的结论 y ≠ y′ → x ≠ x′ | 两条前提 | 检验 |
|---|---|---|
| 原句印法 | xSx′，ySy′ | S 把两种值都送到 0。取 x＝x′＝y′＝0，y＝1。两条前提都成立，结论失败 |
| 让 x、x′ 表刺激，y、y′ 表相应知觉 | xSy，x′Sy′ | 若 x＝x′，多对一条件迫使 y＝y′，与所给不同相冲突 |
| 仍用印出的前提，改读比较的位置 | xSx′，ySy′ | x′ ≠ y′ 才推出 x ≠ y，与上一行只差改名 |

第二行对应 [`stimulus`](../systems/arguments/Russell.lean#L815)，第一行的反例在同文件 `Scope.Russell.altered_stimulus`。这里校读的根据是该页紧邻前提那句不同知觉须有不同刺激。尚不能由此断定当年哪里发生讹误。只凭右边两项相同推不回左边相同，同一反例也表明了这一点。

还可以把第 250 页的逐对条件保留，单把对应换成允许合并若干项的满射 f。给定刺激之间的关系 P，在记录上寻找一个关系 Q，使 P(x,y) 与 Q(fx,fy) 完全相当。[`descends`](checks/Russell.lean#L1245) 查到只须并且必须一件事。两端各自记录相同，关系就不会一回有、一回无。此时所有不含同一号的式子仍可双向传译，甚至可以有否定和任意嵌套的全称量词。[`withoutEquality`](checks/Russell.lean#L1280) 给出等价条件。若恢复同一号，把两个刺激合做一个记录，哪怕每一对都有关系，闭句「至多有一项」也会改变真值。[`collapsed`](checks/Russell.lean#L1293) 显示损失在哪里。这里给出的是保留逐对条件的一种精确解释。远近观察的例子本身还没有许诺每个物理关系都能从远处记录读出。

## 纽曼对「以全体 A 为关系域」的限定

1928 年四月号《心灵》上，纽曼讨论[罗素的知觉因果论，第 137–148 页](<https://archive.org/download/sim_mind_1928-04_37_146/sim_mind_1928-04_37_146.pdf#page=1>)。只读他的反驳，容易漏掉他愿意拿结构说明的事。[第 143 页](<https://archive.org/download/sim_mind_1928-04_37_146/sim_mind_1928-04_37_146.pdf#page=7>) 举伦敦地铁。画一张站内通道图，再把整座车站当成线路图上的一点。他认为原子问题也可以这样提，物质的结构是否容许从各部分到整体作这种描述，有待证据回答。

他在[第 140 页](<https://archive.org/download/sim_mind_1928-04_37_146/sim_mind_1928-04_37_146.pdf#page=4>) 特别写出 *with A as field*。给定一个系统的关系结构，另有一群对象 A。纽曼考察的陈述只说「存在某种以全体 A 为关系域的关系，恰有这样的结构」。到[第 144 页](<https://archive.org/download/sim_mind_1928-04_37_146/sim_mind_1928-04_37_146.pdf#page=8>)，他引用《物的分析》第 254 页以及[第 270–271 页](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=279>) 跨页的那句，试把「只知结构」读成这个存在判断。把变量列清楚便于看出他的解释在哪一步起作用。

给定左边关系 P，下面只检验二元情形。表中「P 的域」指参与过关系的项所成的集合。等势只说有双射。

| 对右边 A 作何要求 | 恰好须满足 | 推演 |
|---|---|---|
| 可任取 Q，要求 P、Q 相似且 Q 的域恰为 A | A 与 P 的域等势 | [`wholeField`](checks/Russell.lean#L1215) |
| 可任取 Q，要求 P、Q 相似，A 可留孤立项 | P 的域可以单射地放入 A | [`freeField`](checks/Russell.lean#L1096) |
| 预先指定两边全部载体，连孤立项也参与对应，Q 可另挑 | 两个载体等势 | [`freeRelation`](checks/Russell.lean#L1080) |
| 同上，但某批有序对的关系真假已经测定 | 有一套双射，使那些位置全与所测相符 | [`withRecord`](checks/Russell.lean#L1167) |

第一行最贴近第 140 页。取双射 f，把每一对 xPy 送成一对 fx Q fy，只收这些。所要的 Q 就得到了。这允许按照左边的图给 A 重画关系。若 A 已有一个关系要考察，恰好是不是图中所画的那一个，不能再由两边点数断定。第四行把这一限制放在读者能指明的位置上，仍未说明哪些真值真的能观测到。

[第 145 页图一和式 (1)](<https://archive.org/download/sim_mind_1928-04_37_146/sim_mind_1928-04_37_146.pdf#page=9>) 有一处读法上的岔路。一个拉丁字母 a，三个希腊字母 α、β、γ，图上三条线都没有箭头。式 (1) 却把第一项写定为 a。下一页说，若想避免只把那三对名字列出来，可试用「以不同字母表中的字母表示」。按无向线读，恰是三条。若保留第一、第二位置之别，则后者也收 α 到 a 等三对。纵然再给四个点取名字也无济于事，一个关系对称，另一个不对称。[`twoAlphabets`](checks/Russell.lean#L1196) 各检一次。这个字母例是否足以说明排除「虚构」关系的困难，与前面允许自由指定 Q 的存在证明，可以分开判读。

[第 147–148 页](<https://archive.org/download/sim_mind_1928-04_37_146/sim_mind_1928-04_37_146.pdf#page=11>) 提出另一个要求。倘若原先就知道所说的关系是哪一种，例如有某种关于因果邻近的直接领会，才可能断定一些有关未感知事件的实在的事。这样还得说明，由知觉之间的邻近得到的「邻近」何以也适用于原子理论所涉及的事件。纽曼在末段明说他还没有讨论修订后的理论有什么支持，也注意到罗素第三部若干处像是已在按修订的读法做事。

## 罗素与纽曼 1928 年的通信

[1928 年 4 月 24 日，罗素致纽曼签名打字信，纽曼数字档案 2-15-4](<https://www.cdpa.co.uk/Newman/MHAN/view-item.php?Box=2&Folder=15&Item=4&Page=1>)。罗素承认，若只说物理世界容许某一结构，实际断定的是基数。他在括号里还说，基数若为有限，这项断定未必那么轻微。影像这里确印 *finite*。接着他说自己一直假定知觉与非知觉之间有时空连续性，可以经过有限步，由一个事件走到同它俱在的另一事件。他还把共点关系说成在知觉间可能出现且自身可被知觉。他尚未想清只承认这重关系足以抵住多少批评，又会给自己的形而上学带来什么困难。

读这封信不宜把 *co-punctuality* 和 *compresence* 到处替换。[书中第 376–377 页](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=385>) 先讲两两可说的俱在关系，对称且域中每一项对自身成立。接下去才讲五项的共点，借它构造点。[五件事件的一组怎样扩成一点](Points.md) 核对了第二十八章的条件。两件事能一同出现，还没给出整个五项关系的外延。

[5 月 29 日纽曼回信的手写件复制本，2-15-5，共六页](<https://www.cdpa.co.uk/Newman/MHAN/view-item.php?Box=2&Folder=15&Item=5&Page=1>)。纽曼在[第 2 页](<https://www.cdpa.co.uk/Newman/MHAN/view-item.php?Box=2&Folder=15&Item=5&Page=2>) 仍拿关于太阳系起源的信念作例，追问「未被知觉的事件之间的因果邻近」这个概念究竟有多清楚。[第 3–4 页](<https://www.cdpa.co.uk/Newman/MHAN/view-item.php?Box=2&Folder=15&Item=5&Page=3>) 从数纸上的字母会不会数完，转到运算这件事的完成，再试着把「事情发生」放在较原初的位置。[第 5–6 页](<https://www.cdpa.co.uk/Newman/MHAN/view-item.php?Box=2&Folder=15&Item=5&Page=5>) 又追问我们此刻在 1928 年五月这件事怎样进入物理描述，时间上已经过去同空间上距此地远有什么分别。他没有自称已有一套完整替说。这封回信所探的方向也不能径直当成四月论文已证明的主张。

## 从砝码的反复添加到加量之比

[《导论》第 64 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=76>) 把 m/n 定义为两个归纳数之间的关系。罗素随即说明合作者怀特海已经给出一种适合测量的理论，自己在这里选的是容易满足纯数学要求的简法。本页脚注（电子本注 14）指《数学原理》卷三 *300 以下，特别是 *303。以下对照用[剑桥第二版卷三 1927，1973 年重印](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=2>)，初版出于 1913。以下关于例子和印字的判断限于实际检看的版次。

设往一架秤上每次添一种确定的砝码，另一种操作添另一种。从相同的重量出发，第一个办法用四回，第二个用五回，恰好落在同一重量上。这给出了把第一种加量同第二种加量之比写成五比四的依据。[卷三第 260–261 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=265>) 把「添这么多」当作一个关系。要用到物体上，须先交代判别两物等量的办法和实际加量的操作。量为零的物体若一件也没有，文中据以构造零质量的物体类就成了空类。这些问法没有在分数的算术里自动得到答案。

把第一个关系记为 R，第二个记为 S。[卷三第 244–245 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=249>) 要求 R 的零次幂只在 R 的场中把各项同自己相联。在 [*302·01 至 ·03](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=257>) 取一对互素数 p、q，使 m = kp，n = kq，且 k 非零。[*303·01](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=265>) 要找一对 x、y，从 x 按 R 走 q 步，又能从 x 按 S 走 p 步，两次都走到 y。找到一对就够。注意 p 数的是 S 的步数。

[逐步证明](checks/Ratios.lean) 以自然数作幂指标，零步保留场的限制，不处理《原理》分型下每个数在何型中存在的细节。先在自然数上试每步加 a 或加 b。能会合恰当 qa = pb。将原来的倍数乘回去，得到 na = mb。于是两个写法在这类平移上接通了。证明 `measured` 还带一个条件，m、n 不同时为零。

- 《导论》直接问两个归纳数 x、y 是否满足 xn = ym。若 m、n 都是零，全体数对都满足。用交叉积去比，双零同任一分数都会算出两边相等。`completeTest` 表明还须两对原数在是否为双零上相合。
- [卷三 *303·14，第 266 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=271>) 明印 0/0 = Λ。没有共同的正倍数能把互素的两数一起变成零，约分这一步已经无解，得空关系。[*303·39，第 264 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=269>) 以交叉积判比相等时，明限两边各自不双零。原书另说到能用来辨别比的关系在哪一型中存在。`measuredSame` 固定在自然数上，靠平移这一批试例已足以区分。
- [《导论》第 65–66 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=77>) 给零比和无穷比分别留着序列第一、最后的位置。把它们也拿去试一遍加法，通分公式只在两个无穷比相加时又给双零。但若固定给每一项加一个无穷比，连原来的零和一也分不出了。这同给一个有限的正比加固定的有限正比，在两个方向都保住唯一性，结果不同。

### 四处会合的原步数和互素步数

[卷三第 261 页末](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=266>) 和[第 262 页首](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=267>) 想说明一个现象。取两条序列的相邻关系，允许它们走各自的路，只在几项上会合。这一对关系有了一个比，还可以另有一个。以下用 [卷二 *121，第 227 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=255>) 所定的位置数，从 **1** 数起。书里让两列恰好共用四项，依次记作 A、B、C、D。它们在两列中的位置为 A(1,1)、B(5,6)、C(11,9)、D(13,25)。例如 B 在第一列第五，在第二列第六。

| 同起同止 | 第一个关系的步数 q | 第二个关系的步数 p | 原步数互素吗 | 把 p/q 约简后，能再找出这样多步的一段吗 |
|---|---:|---:|---|---|
| A 到 B | 4 | 5 | 是 | 5/4，原段 |
| A 到 C | 10 | 8 | 否 | 4/5，没有 |
| A 到 D | 12 | 24 | 否 | 2/1，没有 |
| B 到 C | 6 | 3 | 否 | 1/2，没有 |
| B 到 D | 8 | 19 | 是 | 19/8，原段 |
| C 到 D | 2 | 16 | 否 | 8/1，没有 |

书里除 5/4 外还列出 8/10 和 24/12，并说因而有 4/5 和 2/1。前两组原步数确能会合。若依 *303·01 先取互素步数，就得有第一列走 5 步、第二列走 4 步的一段，以及第一列走 1 步、第二列走 2 步的一段。表里两段都没有。这个差异在平移模型中看不到，因为在那里可以用消去律。对一般的相邻关系，把一段路程同时除短，两条路中途未必碰头。

[`Crossings`](checks/Ratios.lean) 把两列都延长成无尽的列，在四处以外不再相交，明写各列到下一项的关系。`along` 从这种关系的幂回到位置差，`shared` 核对全部交点，`gaps` 穷尽六段和零步，`primeGaps` 检出两组互素步数。只用既定的四个交点，原来要说明的事仍然成立，可取 **5/4 和 19/8**。文中随后把实际测量另限在同一个向量族里。一般关系能有这两组比，不能据此断言同两段直线长度也能随意给两个比。

## 正比序列中的空段与零的加法

[《导论》第 74 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=86>) 说在这些定义中要去掉比的序列里的零与无穷。现在只剩正比，仍能取空下段和全下段，二者在段的序中各占一端。若用空段作零，照[第 73 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>) 的办法从两段各取一项再相加，和总为空。把两个原段一并收进和里，才可在这种表示中用空段作加法的单位。两种和得到相同结果，恰当两段都空或都不空，见 [`TwoSums.whenEqual`](checks/Frege.lean)。

罗素给过另一种明确的处理。[卷三 *310，第 316–317 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=321>) 先把空段和另一端都从正实数序里拿掉。要添上零，另取**只含零比的一元类**。[第 320–321 页 *311](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=325>) 对可以同列的两数仍逐对求和。此时可以从零中取出一项，取出的就是零比。[第 327 页 *312](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=332>) 再经差处理异号相加。[第 336 页 *314](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=341>) 又可用段中各关系的关系和来代表实数，零在这次变换后就由零比本身来担任。见到「零」字，须看现在拿来作数的究竟是哪一类对象。

这两种处理零的办法能精确换算。在仅含正比的写法中，若某段为空，把它改写成只含零比的一元类。原来有正比的段一律原样保留。[Marked](checks/Ratios.lean) 只给零比单设一个符号，证明从标记可恢复整个原段。若先在原表示里按上文补过的规则相加，再换写，与先换写、再逐对作和完全一致。理由是两段都非空时，给原来的任一项加上另一段中一个正比，结果更大。由和段向下封闭，原来那一项早已在其中了。一段空时，零比直接与另一段每一项相配。积也可如此换算。证明比较的是这项算术约定，未把正比以外的向量、阶型或物理量同时带过来。

[戴德金的切分和罗素的段](Cuts.md) 继续核对第七章第 69 页脚注，特别是两个加数各自的切分点都可改归另一类时，加法如何仍给出同一个数。

## 高阶复数中同一实数重复占位

[第 76 页脚注，电子本注 19](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=88>) 指到[《数学的原则》§360 第 379 页](<https://archive.org/download/principlesofmath005807mbp/principlesofmath005807mbp.pdf#page=421>)。早书有一句排作 “what defines a real number”，紧接着才把这些关系叫作复数。依本节说的高阶复数和《导论》的明文，读作定义复数。理由可以用一个重复值试出来。取两个不同的实数 a、b。三元组 (a,b,a) 让 a 同第一位、第三位相关。每一位置只有一个值，一个值却容许占两个位置。按书中的方向把值写在关系左边，便是一对多。换成 (a,b,b)，a 只占一个位置。两次排列已经用到同一个 a，变化的是它在各个复数中所占的位置。

## 「整体大于部分」的条件

[第八章第 80–81 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=92>) 说莱布尼茨曾用偶数来反对无穷数。可以把两个论证分开看。

* [为加卢瓦所写的稿本，第 349、352 页](<https://www.uni-muenster.de/Leibniz/DatenII1/ii1c_tl2.pdf#page=13>) 保留整体大于部分，因而不肯把所有数的数当成一个真正的整体。第 352 页同时限定这一结论对连续体和时空有何效力。[莱布尼茨章](../systems/Leibniz.md) 也对照了平方数与开方，另读了《人类理智新论》中绝对者和相加的关系。
* [康托尔 1878 年第 242–243 页](<https://www.maths.ed.ac.uk/~v1ranick/papers/cantor.pdf#page=2>) 先说正整数和其中的偶数能逐项相应。要由一方可配到另一方的一部分推出严格较小，另须知道两者不等势。只证能配到真部，还不能推出这个结论。这篇的卷号是 84，康托尔 1895 年回指时记作 1877。

罗素也提出证明的范围。把去掉一项所得的类逐次往下数，直到零，当然不能少了一项还数出同一个数。[另证 noRoom](checks/Selections.lean) 查明有限步数在何处用完。若可同真部配尽，数这个类的数便不能从零这样走到。

### 康托尔给超限基数和无穷集合下的定义

[《导论》第 79 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=91>) 说康托尔以加一不变定义超限基数，[第 88 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=100>) 又说他用与真部配尽来定义无穷。在有代表的数束上，这两个条件确能相互推出，见 [reflectionTest](../PhilosophyLean/FregeRussellBooks.lean#L8017)。一个命题可以用来认出某物。作者当初把哪句话写作定义，还得查行文的先后。把这一说法落到《超限集合论基础论稿》第一篇的第六节看，实际次序如下。

1. [1895 年第 492 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=13>) 把有有限基数的集合叫有限集，其余叫超限集，对应的基数叫超限基数。给全体有限基数的基数命名为 ℵ₀。再给这一列添一个新项，旧项各向后让一位，证明 ℵ₀＋1＝ℵ₀。用上一节已得的有限基数加一必变，推出 ℵ₀ 不等于任何有限基数。
2. [第 493 页命题 A](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=14>) 说每个超限集都有具 ℵ₀ 项的部分。他让人从 T 里按规则取有限多个不同的项，余者还多，接着写出一列。读者须问，任意给定一次所需的有限长度都能办到，是否已经取得一条共同的无尽列。命题 B 随后用所取得的列证明任一超限基数加一不变。
3. [第 495 页命题 C、D](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=16>) 才对举有限集不能与自己的部分等势、超限集却有这样的部分。D 引用的正是 A，从那条子列删去首项，其余部分不动。

这组文字不支持把加一不变或能与真部配尽当作这篇文章明列的定义。罗素没有在那两句话后给出康托尔作品的篇目，不能据这一次核对，替康托尔一生的全部用语作断言。第十二章问 A 从哪里来，另见[选择的两次使用](Selections.md)。

### 画图的目的

[罗伊斯《世界与个人》第一辑补论第 503–507 页](<https://en.wikisource.org/wiki/The_World_and_the_Individual%2C_First_Series/Supplementary_Essay#503>) 先规定何谓精确。自然的和人工的轮廓都要画出来。发现图中最后一幅，便知道这条要求没有贯彻到底。他承认人手不能实际画完，接着将逐步制作换成一个已经满足要求的系统来考察。说到聚到一个极限点时，他带上了投影的条件。到[第 532 页](<https://en.wikisource.org/wiki/The_World_and_the_Individual%2C_First_Series/Supplementary_Essay#532>) 又问一次的自我表示为什么能规定这整个序列。

[罗素第 80 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=92>) 明说这层兴趣暂时可以放下。他要人看，在给部分配项的同一规则下，部分也会配给更小的部分。[nestedMaps](../PhilosophyLean/FregeRussellBooks.lean#L8081) 说明一步漏掉 a 时，第 n＋1 次的像就在第 n 次的像中漏掉迭代 n 次的 a。若再问每一层都留下什么，加一和加倍的答案已经不同，见 [successorMisses、doubleKeeps](checks/Selections.lean)。两例只问集合交集。没有投影和距离，谈不上检验几何极限。

## 看起来隔得很远的紧邻

[第 82 页脚注，电子本注 20](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=94>) 指向[《数学原理》卷二 *123](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=288>)，那里从进列的域来规定 ℵ₀。进列本身见前面的 [*122，第 245–246 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=273>)。若从进列中删去一些项，容许删去无穷多项，前后关系还在，原先的紧邻关系可能一对也不剩。只留偶数时，紧跟零的原是一个被删掉的一。

[*122 第 254 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=282>) 给出三步办法。先由紧邻转到一切真后裔，限于选出的子类，再从这一关系 P 中去掉能经第三项走两步的那些对，即取 P 去掉 P²。[第 257 页 *122·45](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=285>) 明列子类非空的条件。这样再说第 84 页没有末项便仍是一条进列，就能排除空类这个例外。数字排列的另一处省笔见 [reducedCode](checks/Ratios.lean)。第 84 页一比三和三比一之间没有二比二，是将同一比只在第一次出现时计入。若按原书先看分子分母的和，再看分子，第一次出现恰好就是互素的那一对。

## 闭区间上的二值函数与对角线

[第 85 页脚注，电子本注 21](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=97>) 说证明取自康托尔并有简化。[所引第一卷第 77 页](<https://archive.org/download/jahresberichtder1218deut/jahresberichtder1218deut.pdf#page=87>) 让 L 为零到一闭区间。取 L 上只取零、一两值的一切单值函数。固定 x，让恰在 x 取一、其余地方取零的函数和 x 对应，便看出函数至少有点那么多。再假定用 z 排遍这些函数，把所排第 z 个函数在 x 的值记作 φ(x,z)。取 g(x) 总异于 φ(x,x)，那么对每个 z，函数 g 至少在自变量等于 z 的时候，与排作第 z 的函数不同。

[罗素第 85 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=97>) 把每一行取一的位置收成子类。若写 T(z,x) 表示 x 属于给 z 配的子类，方才那张表就读作 T(z,x) 当且仅当 φ(x,z)＝1。注意两个参数的先后。g 取一的位置，恰是罗素的 β，即使这类为空也照样漏配。原书要求所试的配对一一，实际在反证中只用它把每一行配给一个指标并把每个子类列到。重复列行也无济于事。

[diagonal](../PhilosophyLean/FregeRussellBooks.lean#L909) 只需命题与否定不能等价。[flipDiagonal、flipClass](checks/Selections.lean) 直接检查从二值表到这一子类的路。反过来要给任意谓词制成一张能逐项回答真假的表，原有 [powerSetSize](../PhilosophyLean/FregeRussellBooks.lean#L8341) 用到经典的判定。不能把制表所用的一切前提都归给对角反证。
## 无穷个对子和两条无穷的列

[第九章专页](Powers.md) 用同一张表查三处先后。两列前后相接，或在每行排两项，所得次序有别。把 2 乘 ω 写在表边，还须查罗素与康托尔 1895 年的记号各用哪个因子指块数。重读[第 95 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=107>)照印的幂律时，还得把卷二 [*176·57](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=482>) 的首异位手续做一遍。专页另核“最小的无穷序列数”的两种读法，并从 [第 93 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=105>)的十进小数重做正整数的一种稠密排列。

[第 92 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=104>) 说还不知道 2^ℵ₀ 是否与阿列夫系列中的数可比。这里的 *any one of the Alephs* 若连 ℵ₀ 一概算入，就会和[第 84 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=96>)、[第 86 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=98>)冲突。由集合与其子集全体的严格大小，直接有 ℵ₀ ＜ 2^ℵ₀。能否把这个幂恰好排进阿列夫系列，若有具体候选，它和候选谁大，以及它是否紧跟 ℵ₀，仍须逐个问。原文指往第十二章的乘法公理。若所有集合都可良序化，当然也可将这幂类良序化，取得它所属的无穷良序基数。由可良序化本身，尚未指定是这串基数中的哪一个。
