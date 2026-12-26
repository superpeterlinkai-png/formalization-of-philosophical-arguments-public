# 维特根斯坦　两格的译法与查表的箭头

## 从长方形读到方格，再从方格读回去

[《哲学研究》§64](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=57>) 从第 48 节的单色方格改到各占两格的长方形。U 半红半绿，V 半绿半白，原文还接着写「等等」。为检验[方格例](../systems/Wittgenstein.md#从给两格起名到游戏之间的亲缘)，先约定按一行读，每次从头取完整的两格，互不重叠。再约定左半、右半按文中提到颜色的次序摆。这样，[unpack](checks/WittgensteinStudy.lean#L7) 把 UV 展开为 RGGW。

[recoverNames](checks/WittgensteinStudy.lean#L18) 证明，能从任何展开结果唯一读回原字串，恰须不同的长方形名字对应不同的有序颜色对。若两个名字指同一对，只写一个名字就会读不回来。反过来，前两格确定第一个名字，去掉它们，对余串依次照办。这条判断只对已经写得出的色串提出要求。

[coverEven](checks/WittgensteinStudy.lean#L38) 从任给的一串方格出发。能把所有偶数长的色串都排成长方形串，恰须每个有序颜色对都有名字。必要性只看长为二的串。反向只须每次替头两格找一个名字，再给余串配好，不要求名字唯一。[twoNames](checks/WittgensteinStudy.lean#L81) 暂时只取 U 和 V。两者都能读回，可是 GR 没法写。这里刻意缩小了词表，原文那句「等等」没有排除另有一个表示 GR 的名字。

[squareCount](checks/WittgensteinStudy.lean#L11) 每用一个名字便添两格。即使填全词表，[§48 原图](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=45>) 的 RRSGGGRWW 仍多出一格，见 [nineSquares](checks/WittgensteinStudy.lean#L94)。若约定末尾另许报一个单格，读回的手续也要跟着改。这一限制来自我们给出的铺排方法。第 64 节谈两种游戏能在多大程度上互相替代，还举出配色整体的特点，单凭译写没有判定这一点。

## 左栏第四行指向右栏第一行

[§86 第一幅图](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=72>) 画四条水平箭头。建筑者出示一个记号，助手在表的左栏找到它，手指向右移到那件石料的图。[第二幅图](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=73>) 须按两端各自从上到下数。斜线把左四连到右一，上面三条平线因而把左一、二、三分别连到右二、三、四。[arrow](checks/WittgensteinStudy.lean#L110) 依次写出这四处落点。

![同一张表换读法和随读法重排右栏](reading-table.svg)

图中把两栏分别排齐，用一到四代替左栏记号，甲乙丙丁代替图画。前两幅按原书箭头的起点和终点重绘。第三幅改了表，是下面推论的一个例子。

固定同一张表，[sameColumn](checks/WittgensteinStudy.lean#L125) 证明两种读法在所有命令下所得相同，当且仅当右栏四项在所记的结果上全相同。第一条命令若无分别，右一和右二就得相同，接着查第二、三条即可。若换表时也换读法，[changeColumn](checks/WittgensteinStudy.lean#L139) 给出保住所有回答的唯一排法。把原表的第四张图移到第一行，原先前三张依次下移。此时每次从同一记号出发都拿对原来的石料，手指走的路却每次都变了。

[§§51–54](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=49>) 还提到从行为看出错误。为试一下只记拿来了什么能看出多少，另作一个受限的试验。右栏固定，四张图各指一种石料。每条受试命令只给一次，整份记录[至多容许拿错一次](checks/WittgensteinStudy.lean#L150)。只试头两条，助手先拿来右一的石料，再拿来右三的石料。平读错了第二回，按第二图读错了第一回。两种说法都容得下这份记录。再试第三条，无论拿来什么，两种读法至少有一种已解释不了这三次回答，见 [threeCommands](checks/WittgensteinStudy.lean#L178)。

[ambiguousTest](checks/WittgensteinStudy.lean#L155) 给出理由。若存在一份记录同时符合两种读法各错至多一次的要求，两种读法在受试行中至多有两处要求不同。每处不同总得由一方认作失误。反过来，至多有两处不同时，第一处照这边拿，第二处照那边拿，其他地方照共同的要求拿即可。能排除两种解释同时适用，也可能是两种解释都不合。原文没有规定容许几次失误。第 54 节还要看纠正的动作，第 86 节还说到人怎样学会照表移动手指。
