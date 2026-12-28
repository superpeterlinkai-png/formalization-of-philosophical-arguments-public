# 给两个稠密的表配号

[罗素章](../systems/Russell.md) · [第七章的下段](Cuts.md) · [逐步证明](checks/Cantor.lean) · [从事件取瞬间](Instants.md)

[《数学哲学导论》第 104 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=116>)先把康托尔的条件写成完美性加上一项要求，即有可列无穷多个点散布在任意两项之间。罗素把后者叫作可列无穷的中间类，随后把完美性换成戴德金条件。他还断定，所有这样连续的序列都相似。要落实这句话，须把两列的项一一配尽，使先后次序在两个方向都保持。康托尔的证明先给中间类配号，再处理表外的点。

## 两种次序

[康托尔 1895 年《论超穷集合论的奠基》第一篇 §9 第 504 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=25>)先取零和一之间的正真分数，约尽公因子。把 p/q 依 p＋q 从小到大登记。和数相同，依分数本身的大小排。开头是

| 号 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 和 | 3 | 4 | 5 | 5 | 6 | 7 | 7 | 7 | 8 |
| 分数 | 1/2 | 1/3 | 1/4 | 2/3 | 1/5 | 1/6 | 2/5 | 3/4 | 1/7 |

第 2 号的值比第 1 号小。登记次序让人可以逐个点名，比较分数仍按分数原来的大小。另一列也可列无穷，没有首末项且任两项之间有项。康托尔用号码决定每次轮到谁，用**值的先后**决定它可以和谁配。

让右表也用这批数作例，只调换登记的第 1、2 号。依[第 505 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=26>)，先给左表头一项配右表头一项。以后总配与已填各项位置相合的**最小号码**。

| 左号 | 左值 | 右号 | 右值 | 这一回要查的空位 |
| --- | --- | --- | --- | --- |
| 1 | 1/2 | 1 | 1/3 | 还没有限制 |
| 2 | 1/3 | 3 | 1/4 | 在 1/3 以前 |
| 3 | 1/4 | 5 | 1/5 | 在 1/4 以前 |
| 4 | 2/3 | 2 | 1/2 | 在 1/3 以后 |
| 5 | 1/5 | 6 | 1/6 | 在 1/5 以前 |
| 6 | 1/6 | 9 | 1/7 | 在 1/6 以前 |
| 7 | 2/5 | 12 | 2/7 | 在 1/4 和 1/3 之间 |

只从左表依次出发。右表第 2 号到了第 4 步才用上。每一步之所以还有位置，是因为此前只填了有限多项，凡是该排在新项前面的，若有就能找出最靠后的一项。另一边也同样找出最靠前的一项。中间有空位。若只余一边有限制，用无端点的条件。由此得到每一步的可行性和全程的保序。[room 至 agrees](checks/Cantor.lean#L87)

还须照[第 506 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=27>)另作一次归纳。待右表 j 号之前各号都已用过，看 j 号相对于已填各项在哪里。假如它还没用过，在左表里找能放到这个位置的最小号 i。到 i 号以前再填的项都落不到刚才的空位内，否则 i 就不该是最小号。已有的一对会把这样的新项和 i 隔开，于是右表上它和 j 也隔开，方向相同。轮到 i，j 仍合用，且再也没有比 j 小的可用号了。[separated 与 getsTurn](checks/Cantor.lean#L216) 分别检查“这段等待不会改变位置”和“轮到时恰好选它”。这次在左表寻找 i 是证明没有漏项的一步，配表的手续始终照原来的方向走。

取最小可用号的规定用在排除遗漏那一步。去掉它，左边取全体正比，右边取前后相接的两份正比。每次只到前一份中取同一个比。每一步都合用，可整条后一份永远没人来配。[notLeast](checks/Cantor.lean#L524)使两边仍各有一张无重号的全表。相反，若固定表和最小号规则，配法确定，见 [permutation 和 deterministic](checks/Cantor.lean#L280)。这不保证换张登记表仍得同一配法。

## 表上没有列出来的点

[§11 第 510–511 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=31>)原来的目标是含 0、1 两端的实数区间 X 的序型。假设 M 完美，又有一可列无穷子集 S，使 M 的任两项之间必有 S 的成员。若 S 有首项或末项，该项只能是 M 的端点。先从 S 去掉这种端点，仍能在原来每一对之间找到表项。去掉的是**表中**的端点，M 的端点仍在。这样 S 就能同上面的真分数表配好。

[第 511–512 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=32>)把 X 中表外一点写成一条基本列的极限，换成与它相属的表内基本列，送到 S，取 M 中相应的极限。还要检查换一条趋近它的列会不会改变结果，反过来能不能得到每个点，两个表外点的先后有没有保住。他用 §10 的相属关系和几条命题来办。

形式证明在这一步采用[第 99 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=111>)的边界，借已证的 [cantorTest](../PhilosophyLean/FregeRussellBooks.lean#L9705)换一种取法。给左列一点 x，抄下表里严格先于 x 的全部号，把右表同号各项收入一类，取其上边界 y。这样得到的 y 所在位置可由原来的号码认出。

* 若左表某项先于 x，中间还夹着一项表中点。右表对应的前一项就在这类的某项以前，因此严格早于 y。
* 若右表某项早于 y，它按边界的定义必早于该类某项。两张表的对应把这一步带回左边，得它早于 x。

两点若不同，总有表项夹在中间，所抄号码就会不同。因而 y 唯一。两边对换又给每个 y 找出 x。原来表上的配对也保持。[extendOne 至 extend](checks/Cantor.lean#L338)给出相对于指定配表的唯一延拓。这里允许只列内部点时用同一内部值补掉删除的格子，因而 [covers](checks/Cantor.lean#L262) 先只要求值配尽，表无重号才进一步说号码置换。

[allSimilar](checks/Cantor.lean#L387)由此补出相似性。[exactly](checks/Cantor.lean#L427)还把次序倒过来查，用本项目全部正比下段作代表。一个关系是满足第 104 页两条件的严格全序，当且仅当它同这一代表之间有保存并反映先后的双射。可对读怀特海和罗素[《数学原理》卷三第 218 页 *275·21、*275·32](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=224>)。后者用的是关系数。这里给出的是 Lean 类型上的重构，取满足存在证明的点作函数时使用经典选择。

## 第 103 页所猜的康托尔本意

[罗素第 102–103 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=114>)指出，若只在 M 中找极限点，则极限点都属于 M 的要求自然满足。把 M 放在更大的序列里，这个要求就能排除 M 遗漏的极限点。他还问康托尔多大程度上认识到只取进列、退列是个限制。这两件事各有文献可以核对。

[康托尔 1883 年 §10 第 575–576 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0021/LOG_0051.pdf#page=32>)是在周围空间中考察点集。他用点集与导集相等谈完美，另谈用任意小的步子走有限多步使两点联起来。两项合用才是那里的连续统。1895 年的考察对象换成按一种次序排列的集合。在[第 508 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=29>)他明写 *Fundamentalreihen erster Ordnung*，指序型为 ω 和 ω 的逆序的两类子列，括注更高阶的也将在以后研究中用到。足以查知他在这里有意限定第一阶。至于罗素另问按最小子列的性质怎样细分极限点，这句话没把问题一并解答。

[第 509 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=30>)要求上升基本列的每项都先于 x，且对每个先于 x 的 m，均有一号 k，从 k 起每项都在 m 以后。这样的 x 是该列的极限元素，也是 M 的一个主元素。下降的方向倒转。故[第 510 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0046/LOG_0044.pdf#page=31>)的两个条件中，“自身稠密”是每个点至少能从一边由这种列达到，“闭”是每一条这样的列都在 M 内有极限元素。主元素不必从两头都有列逼近。每条列都应有极限却要照顾两个方向。

[agreesWithLimit](checks/Cantor.lean#L503)把“从 k 起每项”同罗素的边界读法逐字接上。一次越过 m，后面便都越过 m。反向，在给定起号上取一项就够。[perfectMatch 与 sectionEleven](checks/Cantor.lean#L611)从这两款德文条件接回第 104 页和前面的序型刻画。这里没有把 1883 年式的周围空间偷偷带进去。

## 空类、全类和序列的两个端点

按[罗素第 101 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=113>)每一子类都有上边界的写法，空类要首项，全类要末项。故寻常无界实直线和不带末项的自然数列都通不过。若只问非空且有上界的子类，就换了条件。[ends、endpointTest、top](checks/Cantor.lean#L432)逐一说明差别。《数学原理》卷三[第 1 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=7>)特意保留了良序可能缺末项的例外，[第 179 页](<https://archive.org/download/PrincipiaMathematicaVol3/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol3.pdf#page=185>)也明确把这里的实数列写作包括 0 和 ∞。这些端点决定了为何上一节的表可以一个号也没抄下，或把所有号都抄下，仍能在另一边取到相应的点。

[第 100 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=112>)谈到以末项为某个子类的下极限时，空类能否作见证会影响结论。取两项 0、1，空类没有最大项，两个点都是它的严格后项，0 是最初的那个，故是空类的上极限。倒过来 1 就是空类的下极限。取上极限点时把首项列进去，就要留意末项在反方向的身份。规定见证非空，良序便确实没有下极限点，但首项也将从上极限点中退出。[empty 至 noLower](checks/Cantor.lean#L457)分别按这两种约定证明。

## 第 98 页说要重述的定义

[第七章第 70 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=82>) 已明说极限和极大项不以生成系列为必要条件。到[第十章第 98 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=110>)，罗素说要把定义更一般地重述一遍。把定义用于偏序，可以找出推导中用到可比性的地方。下面把在场的项写全，先排除 F 有极大项的情形。

* 第七章要求在场的每一个 F 项都早于 z，凡早于 z 的在场项 x，又都早于某一 F 项。
* 第十章先找出在场的、晚于全部在场 F 项的那些点。z 要是其中一个极小项。这里极小说的是没有更早的同类点。

假设关系中没有一对点能双向相通，且 z 在场。若第一种说法成立，取比 z 早的 x。某个 F 项还在 x 后面，故 x 不能也在全部 F 项之后，第二种说法就成立。要逆推，得从 x 后面找不到 F 项走到所有 F 项都在 x 前面。这一步用到 z 的前项中任二异项可比。若 x 自己是 F 项，这会使它成为极大项。若不同于每一个在场的 F 项，逐项比较就把所有这些 F 项放到 x 前面，与 z 为极小共同后项相悖。见 [`earlier` 和 `later`](checks/Cantor.lean#L631)。

以下一例让全部点都参与关系，F 也有成员。

`text
F 中的项       0 < 1 < 2 < …    每一项都早于 z
F 外的另一个点  s                也早于 z
               s 与所有自然数都不可比
`

严格偏序中 z 是唯一的共同后项，当然也是极小的一个。可 s 早于 z，没有一个 F 项在 s 后面。于是[`branched` 和 `fork`](checks/Cantor.lean#L680) 将两种读法分开。第 99 页转到系列时，[`sequentLimit`](../PhilosophyLean/FregeRussellBooks.lean#L9313) 已能接上两套定义。第 70 页若把「项」解作比关系场更广的背景项，另有一个空类与孤立点的差别，见 `isolated`。只谈在场项时宜略去后一个例子。
