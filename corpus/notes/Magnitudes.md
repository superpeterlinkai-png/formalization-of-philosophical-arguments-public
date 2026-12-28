# 弗雷格的量域与关系合成的交换律

[弗雷格全章](../systems/Frege.md) · [早期数论校记](Frege-editions.md) · [本篇推演](Magnitudes.lean)

《算术基本规律》第二卷（1903）最后一条大定理是第 689 式。在一类关系组成的量域里，先合成这一个再合成那一个，结果不因次序而异。证明开始时，这两个量并没有给定数值。单凭它们是关系，合成的次序就可能要紧。在同一条数线上，先向右挪一格再把坐标加倍，原点到了二。反过来，原点到了一。

以下页数指卷二印页，链接指向包含两卷的[影印本](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=319>)。符号转成一行便于对读。本篇依次标出原书的证明构想、在今天的二元关系上补写的证明、独立的模型。原书用两重值程的办法把这些关系也作对象。本篇用二元谓词，以逐对等值作外延相等。量域的成员、关系所联结的点、量域上的关系各有类型。没有给基本律 V 建立模型。

## 高斯那一行的「整」字

| 原页 | 同一行里的用字 | 接着处理什么 |
|---|---|---|
| 高斯 1831 年书评，见[《全集》卷二，1863 年本第 176 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN23599524X/PPN23599524X.pdf#page=181>) | jede reelle **ganze** Zahl | 排成一列不够时，再看许多列排成的列 |
| [汉克尔 1867 年第 6 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=22>) | jede reelle **ganze** Zahl | 数所表达的操作使两个对象发生关系 |
| [弗雷格 §162 第 159 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=477>) | jede reelle Zahl | 下段明说放下「限于整数」的条件，把所数的改说成所量的 |

加粗为本篇所加。后两处都报卷二第 176 页。高斯从 A 到 B 记作加一，反过来记作负一。每次走相等的一步，向两头都能一直走下去，就有了整数的位置。若只凭弗雷格引文末句把任意实数塞进这条列，如何从整步得到半步就无从说明。第 159 页的引文和随后的评语宜一同保留。少一个字的原因，从这些印页还查不出。

弗雷格接着指出，高斯看起来把关系看成由发生关系的两物所确定，因而要另要求 A 对 B 的关系能与 B 对 C 的关系看作相同。弗雷格希望先给关于任意两物的条件。一经给定，哪几对满足就随之确定，甚至可能没有一对满足。[第 160 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=478>) 把 *Umfang einer Beziehung* 简称 *Relation*。此处说的关系取其外延。有同一距离的两对点可以互不重合。此时也已经看得出空关系的问题。所有没有一对满足的条件给的外延完全相同。拿一个这样的外延反转，再同原来合成，仍是空关系。

## 汉克尔的综合与合成结果的规定

[第 158 页 §160](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=476>) 引汉克尔两量经综合生成新量，问「综合」自身如何解释，有什么保证两物不能有几种综合。原句在[第 49 页 §14](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=65>) 还有后半，要求新的量把两者都包含在内。汉克尔随即区分此处实际进行的操作与前文形式的加号，又列出结合律与交换律，并请读者翻到第 54 页。

[第 54–55 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=70>) 确实返回这个问题。汉克尔还要求，把单位 e 的 A 倍与 B 倍相加，结果是 e 的一个确定倍数。把这番操作在另一种单位上重复，倍数相同。三条可以作为公理，也可以用来规定满足它们的一种运算。他还讨论度量上的加法如何给系数的形式加法提供应用，批评欧几里得的论证省了前提。若把他的话截在「综合」，这部分回答就听不到了。若仍问某一个具体综合为何可作这里的加法，或者同一底集上满足三条的运算是否只有一个，又不能仅凭列出这三条就回答。

| 对读 [《原本》卷五](<https://mathcs.clarku.edu/~djoyce/java/elements/bookV/defV5.html>) | 取任意正整数 m、n | 本篇 [末三式](Magnitudes.lean#L882) |
|---|---|---|
| [V.1](<https://mathcs.clarku.edu/~djoyce/java/elements/bookV/propV1.html>) | 两量各取 m 倍相加，是和的 m 倍 | `timesSum` |
| [V.2](<https://mathcs.clarku.edu/~djoyce/java/elements/bookV/propV2.html>) | 同一单位的 m 倍加 n 倍，换任一单位仍取相同倍数 m＋n | `plusTimes` 对两个单位各用一次 |
| [V.3](<https://mathcs.clarku.edu/~djoyce/java/elements/bookV/propV3.html>) | 先取 m 倍再取 n 倍，得 mn 倍 | `timesTimes` |

表中只取两项情形，检验的是本篇的平移。汉克尔第 55 页也提到后两种取倍数如何相接，以及他认为 V.1、V.2 仍待补足的根据。[第 56 页](<https://upload.wikimedia.org/wikipedia/commons/4/4b/Vorlesungen_%C3%BCber_die_complexen_Zahlen_und_ihre_Functionen_%28IA_bub_gb_tkU4AAAAMAAJ%29.pdf#page=72>) 又提醒这些短评并未穷尽量论的公理问题。

## 从两列成对的点到两种类

记 R⋄S 联结 x、z 当且仅当有 y 使 xRy、ySz。R⁻ 调换两端。以 P 表暂选的一类正量。以下定义随 P 而变，特别是零。不可先把零说成整个世界上所有东西的自同一关系。

| 影印本 | 读法 | [Lean 定义](Magnitudes.lean#L13) |
|---|---|---|
| [§173，X](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=487>) | D(P) 收入每一正量 R、R⁻ 和 R⋄R⁻ | `domain` |
| [§175，Ψ](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=489>) | 先规定 P 是 *Positivalklasse*，下文称初级的类 | `positival` |
| [§193，Ω、AA](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=505>) | 从左边检验到某项为止，并为类 Φ 规定相对于 P 的界 | `initial`、`grenze` |
| [§197，AB](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=508>) | 再规定 P 是 *Positivklasse*，下文称正类 | `positive` |

两德文词只差几个字母。这里的译名只为分清两个定义。Ψ 逐项要求如下。

1. R 是关系。R 与 R⁻ 都单值。R⋄R⁻ 不属于 P。
2. 对任意 R、S 属于 P，R⋄S 还在 P。R⋄S⁻ 与 R⁻⋄S 都在 D(P)。
3. 凡可作 R 的第一项的对象，正好是可作 S 的第二项的对象。这里 R、S 可以相同。

取 S＝R，再换掉 S，就得到共同的作用范围。每个 R⋄R⁻ 恰为这个范围上的恒等关系。于是无论从哪个正量出发作出的零都相同。这里以二元谓词为变量已经满足第一项的类型要求。使用 [§177 以下的零关系](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=494>) 时 [从域相等和单值性算起](Magnitudes.lean#L58)。空类让若干全称条件没有实例，后面的存在问题要另给见证。

比较时规定 A＜B 当 B⋄A⁻ 属于 P。对正量，这等价于能找到正量 T 使 B＝T⋄A。两个量都在右边合成同一个正量，大小不变，这由消去即可知道。若在左边做同一件事，不能先把 T 越过刚添的量。

## 一个缺口就能给出界

[第 187 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=505>) 的四条连在一起读。P 满足 Ψ。界 Δ 属于 P。小于它的每一个正量都在 Φ。凡正量 Y 大于 Δ，必已有某个正量 X 小于 Y 而不在 Φ。Δ 本身可在 Φ 内，也可在外。倘另有个更大的界，最后一条和另一个界的第三条就相冲突。这就是[唯一性](Magnitudes.lean#L139)。

把单位一从全部正量里拿掉。界是一，尽管二仍在其中，而且这批量连上界也没有。看 [oneHole](Magnitudes.lean#L706)。若 Φ 是正量里的初段，常用的上确界图景就容易辨认。对任意 Φ，此处截取的是从下面起连续留在其中的范围。把零散的更大成员也拿去取上确界会改动条件。

AB 另要两件事。每个正量之下还有更小的正量。只要存在一个正量，其下所有正量都在 Φ 里，并且有某个正量不在 Φ 里，便必须有上述意义的界。后一条的前件没有要求第一个量自己也在 Φ。代码中 `edge` 只记与界本身有关的后三项，`grenze` 补回 Ψ。`boundaries` 在定义 AB 的合取中已可用 Ψ，故其中只问 `edge`。下文删去 Ψ 的一行时，同样从界的条件里删掉这一行，避免暗中把它再引进来。

## 第 689 式的倍数比较

**用 b 的倍数严格超过给定的量。** [§§199–214](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=510>) 用的性质是能被 b 的某个倍数达到或超过。这里直接用能被超过。每个倍数再添 b 就严格增大，所以两种说法等效。Lean 内从下标零开始，写作 `mul b n` 的是第 n＋1 倍。倍数之间的交换来自同一种关系的反复合成。

假使有正量到不了，已能超过的那些量就有界 w。没有一个倍数能越过 w，否则从 w 到这个倍数之间按第四条必有一项到不了，恰与它在这个倍数之下矛盾。w 也不能恰是一个倍数。因而 b＜w，写 w＝d⋄b。如果 d＜w，就有某一倍超过 d，在右边再合成 b 就越过了 w。所以 w≤d。另一方面，若 w⋄b＜w，则有一倍超过 w⋄b。再取它的后一倍，同时消去右边的 b，就发现已有一倍越过 w。现在 w≤w⋄b≤d⋄b＝w。消去共同部分将得到 b 与两倍 b 相同，不可能。[补写的证明](Magnitudes.lean#L182) 直接比较 w 与 w⋄b。弗雷格在 [§§201、205、207](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=511>) 问的是移动起点后的列的界，最后还要用界的唯一性。两份证明的中间步骤有所不同。

**怎样换边。** [第 204 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=522>) 有了第 635 式便可继续准备交换律。在本篇中，假使 a⋄b≤a，在右边逐次添 b，就有 a⋄b⋄b≤a⋄b，依此类推。但每一个 nb 都小于 a⋄(nb)。这同 nb 终将超过 a 冲突。故 a⋄b＞a。把这步用到 B＝T⋄A，得任一正量 C 在左边合成也保持严格次序。[grow、left](Magnitudes.lean#L217)。

**怎样量出两种次序的差。** [§221 第 211–212 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=529>) 选同一把小尺。假使 q⋄p＝v⋄p⋄q，v 是正量。取 b 比 p 和 q 都小，并使 b⋄b＜v。[§231 以下](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=548>) 解释怎样把这几个要求合在一起。本篇先把 v 拆成两个正量的合成，再取比这两项和 p、q 都小的量。用 b 的相邻倍数分别夹住 p、q，以下用 ⋄ 连接倍数。

```text
mb < p ≤ (m+1)b          nb < q ≤ (n+1)b
mb ⋄ nb < p ⋄ q
q ⋄ p ≤ (n+1)b ⋄ (m+1)b = b ⋄ b ⋄ mb ⋄ nb
                              < v ⋄ p ⋄ q = q ⋄ p
```

矛盾出在末行。同一尺度的倍数可交换，尚待证明的 p 和 q 没有偷偷换过。反方向照做。最后才把结论推到逆和零，见 [squeeze 至 law689](Magnitudes.lean#L306)。[第 243 页 §245](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=561>) 与[公式总表末页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=570>) 都印了第 689 式。

## Ψ 的第七行

翻到 [第 174 页式 526](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=492>)。若 p、q 在 P 内，p⁻⋄q 在 D(P) 内。写成语词时，两种差似乎只是把同一件事说了两遍，p⁻ 究竟写在哪边却有影响。[第 207 页 §217](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=525>) 说明弗雷格试过不动用 526，又说明自己的尝试阻在哪里。[第 243 页页脚](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=561>) 重提第 172 页关于定义中各条独立性的一句话，设想为每一条造一个满足其他各条却恰在这条上失败的例子，也说明对彼时可以用什么材料造例的顾虑。

在二元关系上，把 Ψ 的其余要求合记为 M。令 N 表示总有更小的正量，B 表示上述界存在的条件。现在有两个结果。

* **M 加 N 不推出第七行。** [这个反例](Magnitudes.lean#L373) 只用整数序列。因而单就 Ψ 而论，在这里把这一行删掉确会多出例子。
* **M 加 N 和 B 推出第七行。** 上述证明直到正量交换全没有调用这一行。交换后移项，p⁻⋄q＝q⋄p⁻，而右式已在 D(P)。见 [restore](Magnitudes.lean#L333) 和 [seventh](Magnitudes.lean#L367)。所以在规定最终正类的整组条件里，它可以省去。不能把这个结论提前用于 Ψ。

以下是反例的细节。把一个点写成双向无穷的整数带 y。一条关系 G(n,f) 用下式联结 x 和 y，所有位置 i 同时满足

```text
x(i) = f(i) + y(i − n).
```

n 是非负整数。f 在负位置一律是零。n 为正时别无所求，n 为零时 f 还须有第一个非零项，且这项为正。这些关系各自都联结全体点，两个方向都单值。合成时移动的格数相加，扰动项是 f 加上向右移动 n 格的另一条扰动。第一处非零项规则保证两个零格移动的合成仍在类中。

计算 G(n,f)⋄G(k,g)⁻。若 n＞k，移动 n−k 格，扰动在位置 i 是 f(i)−g(i−(n−k))，仍在负位置取零。若 k＞n，看它的逆。若两数相同，就看 f−g 的第一处非零项，或得恒等。这就查完了未删的差条件。要找更小的正量，取一次不移格、只在足够靠右的一格加一的操作即可。

改查被删的次序。取 p＝G(1,0)，q＝G(1,δ₀)，其中 δⱼ 只在 j 处取一，其余皆零。p⁻⋄q 是在负一处加一。可以从合成保留的条件看出它落在所造的类以外。每个正量从 y 到 x 的读法都保持「负位置全零」。每个正量的逆沿相反方向保持这个性质，零则双向保持。在负一处加一，取 y 全零可以破坏前一个方向，取 x 全零可以破坏后一个方向。[两次代入与结论](Magnitudes.lean#L569)。因此这条关系落在 D(P) 外。这个例子用今天的整数和任意函数。它没有解决弗雷格在页脚对证明所能预支的材料提出的全部限制。

## 第 243 页留下的存在证明

[第 243 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=561>) 用的是将来时。接下去还要给出正类，定义量比，并证明实数本身也是某个正类的量域中的量。终式 689 给有条件的结论。另有存在问题。

[§164 第 161–162 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=479>) 有一个预演。先准许知道无理数，用 r 加上若干 1/2ⁿ 的和写一个正数。r 可以是零，正指数收进一个不含零的类。指数可取无限多个。比如 1/2 可从第二位开始把后面的位全取上。若让有限写法也入场，第一位单独一个一就写出同样的数。是否准许有限写法，关乎能否直接用那一对来认同一个数。

设 a＋b＝c，看看对应于 a、c 的两对之间的关系。b 固定，许多对之间可发生这种关系。再把每一对的方向反过来，就接上第 160 页的反转。接连加两个量，则用到合成。第 162 页马上提醒，类、对、对之间的关系都还不等于无理数，也不能在正式定义中预先调用实数加法。二进的说明是为了使计划容易看懂。

本篇另外拿[有界开下段的差](../PhilosophyLean/FregeRussellBooks.lean#L10238)来检验。取 D(a) 使 x＋a＝y。正的平移构成 P。[逐项验证](Magnitudes.lean#L639)中，比给定正量更小的正量可用段内一个正有理数作出。对任意 Φ，收齐「其下所有正量都在 Φ 中」的正量。它们非空，漏掉的任何正量都是这批量的上界。取这批量的上确界，恰满足原书的界条件。再给出一个单位平移，才有一个有成员的例子。此处已经可以使用 [complete](../PhilosophyLean/FregeRussellBooks.lean#L10973)。

### 量比作为关系之间的关系

取 r，令 R(r) 收齐 (D(u·r), D(u))，其中 u 取任意正值。于是先给被测的平移，再给单位平移。这里正负都能测，所取的单位限正。对任一被测量和正单位恰有一个 r。两者用同一正因子换算，配对仍属于 R(r)。把 R(x) 与 R(y) 合成，在 y 为正时得到 R(xy)。这个限制保证中间量可以作另一个比的单位。[定义和检验](Magnitudes.lean#L726)。

还可以用整倍比较来认出同一个比。这里把被测量限为非负量。比较被测量的 n 倍与单位的 m 倍，m、n 为任意正整数。前一项更大，恰在 m/n 落在表示 r 的开下段中。于是有两个版本可供检查。

1. 只记录每次「超过」是否成立。两对量的记录逐项相同，当且仅当两份量比关系相等。[allTests](Magnitudes.lean#L820)。
2. 像[《原本》卷五定义五](<https://mathcs.clarku.edu/~djoyce/java/elements/bookV/defV5.html>)那样，把超过、相等、不足三种判断都列出，仍有同一结论。[defFive](Magnitudes.lean#L863)。在本模型里允许被测量为零，故比原来的正量读法多容一项。

两项结论都量化到任意正整数倍，没有把有限抽测当作相等的保证。拿 §159 举的正平方根来试，R(√2) 合成自身是 R(2)，没有一个分数给出 R(√2)。[rootRatio](Magnitudes.lean#L831)。这里已依赖下段模型。两个不同单位也在一个给定标量域里，尚未把各种彼此独立的物理量域全部纳入。

最后回到 [§157 第 155–156 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=473>)。问「几个」所得的 Anzahl 与作度量的实数在这里分属不同的域。计数的直接后继关系走到零不能继续倒走，加一的关系则能。本项目的 [overlap](../PhilosophyLean/FregeRussellBooks.lean#L10811) 令 n、差 (n,0) 与分数 n/1 在同一坐标里给出相等的值。本篇 [distinct 与 transfer](Magnitudes.lean#L847) 把数和量比分别作为两类对象，使计数 n 和量比 R(n) 保持有别，证明把前者送到后者既保持也反映相等。两类对象的区分已写在定义里。转用时保留相等要靠配对条件。
