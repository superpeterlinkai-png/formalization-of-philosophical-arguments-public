# 弗雷格　概念的外延、证明的转写与反射构图

## 同一个例外何时可以只写一次

[《算术基本规律》卷二后记第 262 页右栏](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>)先用两句话说何时可把两个概念的外延认作一个，接着印出适用于值程的 V′。只取概念 P、Q，记它们的外延为 a、b。先查等号右边成立的条件。

| 读到的位置 | 要求 |
| --- | --- |
| [文字的两句](checks/FregeStudy.lean#L8) | 从 P 走到 Q 时略去 a，从 Q 走到 P 时略去 b。 |
| [印式 V′](checks/FregeStudy.lean#L15) | 取同时异于 a、b 的 x，在这个 x 上要 P、Q 同真同假。 |

f(x)＝g(x) 下方的条件枝还接着一枝。按从下往上读条件句的次序，检查相等的前提是 ¬(¬(x＝b) → x＝a)。[两道否定划的辖域](checks/FregeStudy.lean#L19)决定了这个前提。在经典逻辑中它等价于 x≠a 且 x≠b。只取概念时，比较两个值就可以写成比较落入两个概念的条件是否等价。

[逐项对读](checks/FregeStudy.lean#L29)可见，文字要求的两句合起来恰好等于印式右边的条件再加上两条。b≠a 时，b 落入 P 就得落入 Q。a≠b 时，a 落入 Q 就得落入 P。原来文字的第一句只让略去 a，因此在 b 处还要从 P 走到 Q。第二句同理。若已知 a＝b，便用不着这两条。但外延的同一正是 V′ 左边要断定的事。这里先分别写出右边条件在每个对象上所要求的内容。

[第 263 页左栏](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=581>)保留[卷一第 17 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=53>)的两个规定。把 a 取为真，b 取为假，P 只收 a，Q 只收 b。[singletonClash](checks/FregeStudy.lean#L51) 这次让两种检验都通过。无论用哪一种作同外延的充分条件，便要同时承认 a＝b 和 a≠b。这是我们把两页合读所得的推论。

[retainedDirections](checks/FregeStudy.lean#L63) 查这两个概念之间的 Va 及 V′b、V′c。若处处同判，特取 a 就有 a＝b。若已有 a＝b，则两条件在每一处都一样，略去任何一处都不碍事。因此，单核这三条不会暴露前一个冲突。换成给一切概念取外延，即使只保留其中部分方向，[移动对角位置的证明](../systems/arguments/Frege.lean#L707)还会用到别的概念。

## 左栏若有一份证明

[〈论几何学基础〉第三篇第 426–429 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN37721857X_0015/PPN37721857X_0015.pdf#page=433>)设想一份词表，按语法作用和阶配对，左右两栏的涵义一一对应。为看清他的理由，只取[一个小片段](checks/FregeStudy.lean#L246)，准许给出专名、一阶一元概念词、同一和条件句。用 f 换专名，用 g 换概念词。若 a 换为 b，P 换为 Q，P(a) 就换为 Q(b)。出现第二次时还要如此换。

[transfer](checks/FregeStudy.lean#L267) 对证明的构成逐项检查。前提有对应的前提。a＝a 译成 f(a)＝f(a)。若原来凭 a＝b 和 P(a) 得到 P(b)，译后就凭 f(a)＝f(b) 和 g(P)(f(a)) 得到 g(P)(f(b))。由条件句及其前件走到后件时，译前译后的前件也都对得上。从左转到右只用到同一词始终照同一办法替换，无须把右栏译回来。

[sound](checks/FregeStudy.lean#L281) 证明上述规则保持真。[independent](checks/FregeStudy.lean#L291) 于是能用右栏的真前提和假结论，排除左栏在这个片段内的证明。这里的证明可以只用给定前提中的一部分。第 426 页说从指定思想作一次推论时列入的各前提都须用上。片段中排除了前一种较宽的证明，也就排除了要求全用上的证明。片段外的规则还要另查。

[identityForced](checks/FregeStudy.lean#L307) 进一步让每个对象都有名字，每个一元条件都有概念词，试把同一读成任一关系 R。自同一先要求每个对象都对自己成 R。若 a 对 b 成 R，用只收 a 的条件替换一次，就得 b 也是 a。可见在这样的词项范围里，要保存这两条用法已经把 R 限定为同一。这里另加了可用一切单件条件的假定。第 429 页所说的逻辑究竟含哪些概念和关系，还需独立说明。

## 平行条件中重合的辅助点

[遗稿英译本第 280–281 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=148>)在 E 取点、直线和点关于直线对称的关系为基本项。F.1–9 依次规定用法，F.10 列出唯一性定理。M l u v 表示 u、v 关于 l 对称。[从点在线上到一个点对应一个比](checks/FregeStudy.lean#L73)，下面只取由这些条件得到的构图。

[fixedFirst](checks/FregeStudy.lean#L100) 在第一轴上取 V，自身关于此轴对称，再取 V 关于第二轴的像 W。U、V、W 取成 V、V、W，过 V、W 的一条线就能充当 F.5 所需的线。[anyAxes](checks/FregeStudy.lean#L106) 将这里所需的几何前提逐一列明。另若两次反射都移动了点，且连接互为像的两点的线垂直于反射轴，[commonNormal](checks/FregeStudy.lean#L117) 就能取出一条共同垂线。垂直平分线的性质是这里补入的前提。

F.8 的图里，两条线交于 M，第三条线与它们交于 A、B，第四条线与它们交于 C、D。按 F.6 取两条平行线时，英译文只列出了两次对称和三点共线。取 U＝V 就会有上面说的情形。[正文的坐标计算](../systems/Frege.md)给出两组不同的交点。这里另算两次反射都移动辅助点的情况，所添条件是 U≠V、V≠W。

这次补证直接用[有向线段的复坐标](checks/FregeStudy.lean#L130)。在坐标里，把一条线段的两个端点都关于 l 反射，所得坐标是原坐标的共轭乘上一个只依 l 而定的非零系数。另取过同一点的两条相异直线，要求它们的系数不同。第 280 页明说，引进比和复数时要说明这些概念的意义。这里预先使用坐标规律，所能复核的是在这些条件下 F.10 的推断。

用 O 记图中的 M。[平行线的截距](checks/FregeStudy.lean#L246)先由 U、V、W 共线得出。过这三点的直线关于自身反射，线段 UV 保持原向。关于第一条轴反射，UV 反向。两端既不重合，可约去 UV 坐标的共轭，得到两条直线的反射系数互为相反数。用 VW 对第二条轴作同一计算，两轴的系数便相等。把 A、B 及 C、D 所在的两条平行线分别代入，得到 OA·OD＝OB·OC。

按 F.2–4，三角形 OCD 经过两次反射成为 PQR。两次共轭抵消，[同一个非零因子](checks/FregeStudy.lean#L209)把 OC 变成 PQ，把 OD 变成 PR。于是 OA·PR＝OB·PQ。原文在 F.8 要求 O 与 C 相异，因而 PQ 非零。

[固定 O、A、P、Q、R](checks/FregeStudy.lean#L219)，若两个点都由这样的构图取得，它们从 O 起的有向线段乘 PQ 后相等，约去 PQ 便知是同一点。图里的 B 占 F.9 中待定点 C 的位置。这里证明了加上上述条件后的唯一性。每个比能否由这样的构图取得，还要另行证明。
