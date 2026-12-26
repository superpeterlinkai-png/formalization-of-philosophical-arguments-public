# 弗雷格　概念的外延、证明的转写与反射构图

## 同一个例外何时可以只写一次

[《算术基本规律》卷二后记第 262 页右栏](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=580>)先用两句话说何时可把两个概念的外延认作一个，接着印出适用于值程的 V′。只取概念 P、Q，记它们的外延为 a、b。先查等号右边成立的条件。

| 读到的位置 | 要求 |
| --- | --- |
| [文字的两句](checks/FregeStudy.lean#L8) | 从 P 走到 Q 时略去 a，从 Q 走到 P 时略去 b。 |
| [印式 V′](checks/FregeStudy.lean#L12) | 取同时异于 a、b 的 x，在这个 x 上要 P、Q 同真同假。 |

印式中 f(x)＝g(x) 下方的条件支还接着一支。按从下往上读条件句的次序，检查相等的前提是 ¬(¬(x＝b) → x＝a)，按经典真值即 x≠a 且 x≠b。代码从读出的条件起算。概念都只取真和假，比较两个值便可改写成比较落入两概念的条件是否等价。

[comparison](checks/FregeStudy.lean#L16) 说明，文字要求的两句合起来足以得到印式右边的条件。已知 a＝b，反过来也行。若尚在查可不可以推出 a＝b，先用相等就会漏掉一种情形。[beforeEquality](checks/FregeStudy.lean#L24) 暂取 a≠b，P 只收 b，Q 为空。印式把 b 略去了，文字的第一句却仍要在 b 上从 P 推到 Q。这只是对两个条件的比较，尚未给出一种满足 V′ 的外延指派。

[第 263 页左栏](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=581>)保留[卷一第 17 页](<https://archive.org/download/bub_gb_LZ5tAAAAMAAJ/bub_gb_LZ5tAAAAMAAJ.pdf#page=53>)的两个规定。把 a 取为真，b 取为假，P 只收 a，Q 只收 b。[singletonClash](checks/FregeStudy.lean#L32) 这次让两种检验都通过。无论用哪一种作同外延的充分条件，便要同时承认 a＝b 和 a≠b。这是我们把两页合读所得的推论。

[retainedDirections](checks/FregeStudy.lean#L44) 查这两个概念之间的 Va 及 V′b、V′c。若处处同判，特取 a 就有 a＝b。若已有 a＝b，则两条件在每一处都一样，略去任何一处都不碍事。因此，单核这三条不会暴露前一个冲突。换成给一切概念取外延，即使只保留其中部分方向，[移动对角位置的证明](../systems/arguments/Frege.lean#L311)还会用到别的概念。

## 左栏若有一份证明

[〈论几何学基础〉第三篇第 426–429 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN37721857X_0015/PPN37721857X_0015.pdf#page=433>)设想一份词表，按语法作用和阶配对，左右两栏的涵义一一对应。为看清他的理由，只取[一个小片段](checks/FregeStudy.lean#L172)，准许给出专名、一阶一元概念词、同一和条件句。用 f 换专名，用 g 换概念词。若 a 换为 b，P 换为 Q，P(a) 就换为 Q(b)。出现第二次时还要如此换。

[transfer](checks/FregeStudy.lean#L193) 对证明的构成逐项检查。前提有对应的前提。a＝a 译成 f(a)＝f(a)。若原来凭 a＝b 和 P(a) 得到 P(b)，译后就凭 f(a)＝f(b) 和 g(P)(f(a)) 得到 g(P)(f(b))。由条件句及其前件走到后件时，译前译后的前件也都对得上。从左转到右只用到同一词始终照同一办法替换，无须把右栏译回来。

[sound](checks/FregeStudy.lean#L207) 证明上述规则保持真。[independent](checks/FregeStudy.lean#L217) 于是能用右栏的真前提和假结论，排除左栏在这个片段内的证明。这里的证明可以只用给定前提中的一部分。第 426 页说从指定思想作一次推论时列入的各前提都须用上。片段中排除了前一种较宽的证明，也就排除了要求全用上的证明。片段外的规则还要另查。

[identityForced](checks/FregeStudy.lean#L233) 进一步让每个对象都有名字，每个一元条件都有概念词，试把同一读成任一关系 R。自同一先要求每个对象都对自己成 R。若 a 对 b 成 R，用只收 a 的条件替换一次，就得 b 也是 a。可见在这样的词项范围里，要保存这两条用法已经把 R 限定为同一。这里另加了可用一切单件条件的假定。第 429 页所说的逻辑究竟含哪些概念和关系，还需独立说明。

## 平行条件中重合的辅助点

[遗稿英译本第 280–281 页](<https://spaceofreasons.netlify.app/courses/frege2025/Frege_Posthumous%20Writings%20searchable.pdf#page=148>)在 E 列反射关系，在 F.1–9 由此给出一串用法，F.10 列唯一性命题。M l u v 表示 u、v 关于 l 对称。用[第 54–77 行](checks/FregeStudy.lean#L54)写下沿着各句的充分条件能取得的见证。检验中没有由「已相似」倒推出「必出自某一种构图」。

[fixedFirst](checks/FregeStudy.lean#L81) 在第一轴上取 V，自身关于此轴对称，再取 V 关于第二轴的像 W。U、V、W 取成 V、V、W，过 V、W 的一条线就能充当 F.5 所需的线。[anyAxes](checks/FregeStudy.lean#L87) 将这里所需的几何前提逐一列明。另若两次反射都移动了点，且连接互为像的两点的线垂直于反射轴，[commonNormal](checks/FregeStudy.lean#L98) 就能取出一条共同垂线。垂直平分线的性质是这里补入的前提。

数例只给[六条直线](checks/FregeStudy.lean#L118)，按 ax＋by＝c 写系数。验反射时查中点在轴上，点差与法向量平行。前一式乘二免去除法。只算所需的点对，整点格对任意反射并不封闭。

| F.8 的线 | 本次所取 | 同 CD 的交点 | 同纵轴的交点 B |
| --- | --- | --- | --- |
| 第一次的 l₃ | 2x＋y＝2 | (−3,8) | (0,2) |
| 第二次的 l₃ | 3x＋y＝3 | (−1,6) | (0,3) |

CD 为 x＋y＝5。两次都取 U＝V＝A＝(1,0)，W＝(5,4)。中点 (3,2) 在 CD 上，点差 (4,4) 沿法向，三点同在 y＝x−1 上。[nonparallel](checks/FregeStudy.lean#L137) 核两条截线各自既交 CD 又通过 F.6。[twice](checks/FregeStudy.lean#L149) 让 O、C、D 关于横轴反射两次，核对 F.4 所要的全等。[twoRepresentatives](checks/FregeStudy.lean#L154) 把两套交点放回 F.8。图中的 M 取 O，P、Q、R 取 O、C、D。图里的 B 正占 F.9 中待定点 C 的位置。两次得到的点都对应 OC∶OD，却不相同。

据此，只按英译写出的条件容许辅助点重复，F.10 就有上面的反例。若另有相异约定，这组见证便失效。由加强的条件证明唯一性还须别的几何推理。
