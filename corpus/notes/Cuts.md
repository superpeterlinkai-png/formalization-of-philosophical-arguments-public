# 直线上缺一点，数里缺一个根

[罗素章](../systems/Russell.md) · [比与零的两种写法](Russell-editions.md) · [逐步证明](checks/Dedekind.lean) · [第七章的原有证明](../PhilosophyLean/FregeRussellBooks.lean#L6206)

[《数学哲学导论》第 69 页脚注，电子本注 17](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=81>) 指 Richard Dedekind, *Stetigkeit und irrationale Zahlen*, Braunschweig, 1892。以下据这本[题页注明第二版未改本的印本](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=8>)，页码用它的印页。同一馆藏中[另一份书目也题 1892 的扫描](<https://archive.org/download/stetigkeitundir00dedegoog/stetigkeitundir00dedegoog.pdf#page=8>)扉页印 1872，页码不同。例如下引第 14 页的分式在那里见[第 21 页](<https://archive.org/download/stetigkeitundir00dedegoog/stetigkeitundir00dedegoog.pdf#page=26>)。

## 罗素说的那条公理

在[第 71 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=83>)，罗素说，人受空间想象的影响，总觉得该有极限的地方就得有极限，甚至用盗取与辛劳作比。他还把缺处总得填上的公理归在戴德金名下。回到第 69 页脚注所指的书，须按所谈的数域分别理解。

- [戴德金 §3，第 11–12 页](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=24>) 说的是直线。若把线上所有点分成前后两类，第一类每一点都在第二类每一点左边，有且只有一点产生这样的分割。他把这看作一条不能证明的公理。只有承认它，才把连续性赋给直线。他甚至设想实际空间可以不连续。
- [§4，第 12–14 页](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=25>) 就有理数给相反情形。把平方大于 D 的**正**有理数放在上类，其他一律在下类。取 D 为正的非平方整数。以下计算表明，没有一个有理数能产生这个切分。他说这时我们造出一个新的无理数，认它完全由这个切分规定。
- [§5，第 18–19 页，定理 IV](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=31>) 讲已经有理数、无理数在内的数系。任作前后两个非空类的分割，恰有一个数产生它。此处书上有证明。

这留下一个值得细问的分歧。戴德金说造一个由切分充分规定的数，继而规定怎样判两个这样的数相同。罗素在[第 72–73 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)径取某种下段作数。若问「造」字是否已经给出了可充当对象的东西，可以在这里继续争论。若说戴德金先假定一切序列都已有边界，或只许愿实数连续，便读不出第 13–19 页为什么得写那两份证明。

## 对角线可通约的假设与奇偶相等

[亚里士多德《分析前篇》I.23，41a21–32](<https://aristotle.johnhboyer.com/APr/book/1/#L41a-21>) 只就反证举例。先认对角线可通约，会推出奇数与偶数相等。那里未逐行写出怎样转成数的等式。[I.31，46b26–37](<https://aristotle.johnhboyer.com/APr/book/1/#L46b-26>) 又用同一例说明为什么单凭分类得不到所求。另见[亚里士多德章](../systems/Aristotle.md)。

罗素在[第 67 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=79>) 指《几何原本》卷十。依所用版本，读者未必在正文找到这一条。海贝格 1886 年[第三卷题页](<https://www.wilbourhall.org/pdfs/HeibergEuclidVolume_3.pdf#page=10>)所明载的正是卷十。[第 408–410 页](<https://www.wilbourhall.org/pdfs/HeibergEuclidVolume_3.pdf#page=421>) 证明在附录 27，紧接着还有另一证明。取表示同一比的最小整数，彼此互素。对角线上的正方形二倍于边上的正方形，前项平方为后项平方的二倍，前项必偶，后项该奇。把前项平分再代回去，却知后项也偶。希思 [1908 年第三卷第 2 页](<https://archive.org/download/thirteenbookseu03heibgoog/thirteenbookseu03heibgoog.pdf#page=14>) 记旧编号为 X.117，还说明了自己对插入文字的看法。旧编号可帮助查找，不足以确定这一段出自哪一人，更不能据此认定由谁最先发现。

罗素在同一页给了两条路。由 m² = 2n² 得 m = 2p，接着 n² = 2p²，故 n = 2q，又有 p² = 2q²。用最简项开头就撞了矛盾。也可从任何正分母出发，得到更小的正分母，反复下去同样不行。原库 `bothEven`、`noRoot` 走后一条。[戴德金 §4 第 13–14 页](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=26>) 另取整数 λ 使 λ² < D < (λ+1)²。设取到了正分母 u 最小的一解 t² = Du²。则

> λu < t < (λ+1)u  
> u′ = t − λu，t′ = Du − λt

故 0 < u′ < u。再把式子代入，有 tu′ = ut′。由交叉积可知 t′ 也正，且仍有 t′² = Du′²。书上把后一式直接整理成 (λ² − D)(t² − Du²) = 0。[`Roots.shorter`](checks/Dedekind.lean) 保留同一换元，用交叉积避开自然数减法可能截去负值的问题。`bracketNat` 先找相邻的两个平方，`rationalIntegral` 在分母上归纳。不需要先有一个可开方的实数域。

## 平方趋近二的有理数列

在 2 的例子上，罗素[第 68 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=80>) 说取平方根的十进小数可以逐位算下去，任给精度，往后所有项的平方误差都可以小于它。项目用的具体递推是把 (m,n) 换成 (m+2n,m+n)。一步把 m²−2n² 变号，走两步又回到同一侧。从 (1,1) 起得到 1、3/2、7/5、17/12、41/29……隔项看，一列往上，一列往下。这只是提供一套达到所说精度的计算。第 68 页没有指定这条递推。

[戴德金第 14 页](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=27>) 就任意一个正的 x 写下另一套计算。

> y = x(x² + 3D)/(3x² + D)  
> y − x = 2x(D − x²)/(3x² + D)  
> y² − D = (x² − D)³/(3x² + D)²

若 x² < D，下一项 y 大些，平方仍小于 D。若 x² > D，下一项小些，平方仍大于 D。下类中还收有负数和零，它们已有例如 1 在前面等着，检验下类没有最大项时，只需把分式用于正的成员。若忘了 x 为正，代入零就一步也没动。`jump`、`direction` 和 `stays` 用整数分子分母核过方向和留在原侧这两件事。`boundary` 给出逆查，在正比中有界点恰在这点的平方正好等于 D 时。`gap` 对非平方数把两个方向都排除。

## 同一有理数给两种切分

把一放到下类，小于等于一的数全属下类。把一放到上类，下类中的数全都小于一。戴德金[第 12、15–16 页](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=25>) 明说这种差别不算本质差别。下类的一端是否包括一，取严格内部以后就看不出了。

对下类 F 取所有严格早于 F 某一项的项，写作 F°。两类都有项，原序稠密、两头没有端点，则 F° 仍有项，向下封闭且无最大项。[`Sections.identify`](checks/Dedekind.lean) 证明

> F° = G°　当且仅当　两种分法给出的归属至多在一个位置不同。

若在先后两处都不同，后一处还在其中一个下类里，就使前一处进入它的严格内部。两个严格内部若一样，前一处就也在另一下类里，矛盾。反过来，设某项 x 严格早于 F 中的 y。若 y 正好是那一个有差别的位置，就在 x、y 间取 z。这个 z 也在 F，且必在 G。于是 x 仍在 G°。此处用了稠密性。整数里让下类分别止于 0、1，只差一个位置，取严格内部后仍会不同。罗素排除有相邻项的第一种情形，在这种地方才显出用处。

## 实数上再切一次

按切分所定的同一条件，每一个数可用 F° 代表。两数不同就由下段的真包含判定先后。把原来有理数 x 所定的数记为 j(x)，它的下段是所有小于 x 的有理数。要点有两件。

1. 对任一数 α，j(x) < α 恰当 x 在 α 的开下段中。
2. 若 β < α，先取一个在 α 的下段却不在 β 的下段的项，再在 α 内取一个比它大的有理数 x。这样有 β < j(x) < α。只取第一个项，它也许正好代表 β。

戴德金 §5 的做法现在可以逐步跟随。假定所有新旧的数已分为前后两个非空类。在有理数上收恰好那些 j(x) 落入前类的 x。这就给有理数的一次切分，它所定的数记为 α。若 β < α，在中间取 j(x)，x 在 α 的下段，所以 j(x) 在前类。由此 β 在前类。若 α < β，取中间的 j(x)，它一定在后类，否则 α 不会是这次切分定出的数。由此 β 在后类。至于 α 自己，查原来怎么分，它可作前类最大项或后类最小项。若再有另一个数也能这样分开，中间的项就要同时属于两侧。参见 `member`、`interpolate`、`onBase`、`fourth`、`uniqueSeparator`。代码让输入可以是任一稠密、无端点的严格全序。两部分非空写入 `Proper`。用原项的下段代表有理数像，是为检查论证作的实现选择。

罗素[第 73 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>) 取一族段，把进入至少一段的项全收起来。这是包含序中的上确界。用全体开下段作域，空段与全段均可出现。想在只含非空真段的域里也这样求，原来这族得非空且有共同上界，或另证并段本身仍有两侧。

## 戴德金的加法与和的下类

[戴德金 §6 第 19–20 页](<https://archive.org/download/stetigkeitundir01dedegoog/stetigkeitundir01dedegoog.pdf#page=32>) 把 c 放入和的下类，只要可以在原来两个下类里各取 a、b，使 c ≤ a+b。两个下类都收了一，就能收进二。若先按罗素的办法把两个下类都改成严格小于一，再逐对相加，怎么也收不进二。这两种写法在端点二的归属上留下了与加数相同的差别。

[`closedEndpoint` 和 `sumComparison`](checks/Dedekind.lean) 在正比上证明，先按戴德金的规则算，再取严格内部，同先各取严格内部再逐对相加，结果一项不差。关键一步是若 0 < c < a+b，将 a、b 都乘以 c/(a+b)，两项都严格缩小，和又正好是 c。戴德金自己在两个有理数的例子里，是把与 c 所差的量对半，从两项各减去一半。他有负数和零可用。这里只在正比中计算，按比例缩小能避免从一个很小的正比减去太多。

第 20 页还举出 √2 · √3 = √6，谈怎样才算为这些算式给了真正的证明。下面是项目的推导。对任一自然数 D，以平方小于 D 的正比组成根段。用项目已有的有界段算术，空段是零。`grid` 取正比 z < D，找分母 n 足够大的分数 m/n，使 z < (m/n)² < D。在 Dn² 下取最靠近它的较小整数平方，差不超过 2m+1，而 m < Dn。取 n 大于 (2D+1) 乘 z 的分母，误差便小于 D−z。于是两个根段逐对相乘，能收尽小于 D 的正比。反向只需比较两因子与其中较大的因子。

`Product.recovers` 把这个平方同嵌入的自然数 D 接了起来。非负段若平方相同便相同，因为对每个正比 p，检查 p² 是否在平方段里就能知道 p 在不在原段。用结合律、交换律，两根的积与乘积的根平方相同，于是相等。`exampleOnPageTwenty` 代回 2、3、6，也分别检查三处都没有有理界点。这一证明用了下段算术的性质，与先把根式运算当作合法变形再来说明它的做法有别。

## 段与项的对应中漏掉的段

在[《导论》第 72 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)，罗素说有戴德金空隙的序列将给出比它的项更多的段。每个项已经给了一段，无界点的段就额外多了出来。这里的一次对应确有遗漏。如果把「更多」读成基数严格较大，便需要排除一切别的配法。

[Missing](checks/Dedekind.lean) 做了一个试验。由正比的非空真开下段得到正实数，抽掉 √2 这一项。所得序列两头都无端点，任意两项之间还有有理项。刚才抽去的地方，下边没有最后一项，上边没有第一项。把每一项配给它正下方的段，这个单射漏掉了所有位于 √2 以下的项组成的段。`missing` 和 `naturalMap` 分别验证这两件事。

换个配法。每个开下段，只要知道它含有哪些有理项，就能完全读回。因为段里的任意一项，上面还压着本段的一个有理项。按正比的可列名单，逐个记下收进没收进，便把所有段单射到二值序列里。反过来，随便在 2 以上取一个开区间，按二值逐次挑出小区间，在下端所定的段上取并，可以把二值序列全分辨开。这里用[第八章补证 §strictInterval](../PhilosophyLean/FregeRussellBooks.lean#L8483)，只要这一区间就足够，删去的 √2 根本不在其中。有两向的单射，就有别的一一配尽的方法。`equallyMany` 对全体开下段成立，`sameProper` 对只收非空真开下段也成立。这两个双射只问项数，不要求保持先后。

罗素举的正比自身确实比它们的全体段基数小。[`differentCardinals`](../PhilosophyLean/FregeRussellBooks.lean#L8504) 用到能把正比逐个列出、能把二值序列写入段中以及康托尔对角论证。这些事实合起来才给较强的结论。
