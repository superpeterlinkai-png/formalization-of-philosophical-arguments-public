# 从有限子类到无穷进列的两次选择

[罗素章](../systems/Russell.md) · [版本对读](Russell-editions.md) · [原有证明](../PhilosophyLean/FregeRussellBooks.lean#L12788) · [按关系重证](checks/Selections.lean)

[《数学哲学导论》第 88 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=100>) 说，一类若能和自己的某一真部分一一配尽，便不是归纳数那么多项。罗素在逆向推理中从类 F 的数不在零的后裔里出发。中间一步是从 F 排出一列互不重复的项。

先说明这列的用处。若有 a₀，a₁，a₂，……，将 a₀ 配给 a₁，a₁ 配给 a₂，依此类推。其余每项配给自己。这样 F 恰好配给少了 a₀ 的 F。反过来，若已有全类和真部的配对，取遗漏的一项作 a₀，沿配对反复往下走。若某一项再度出现，循一一关系向前退，终会发现 a₀ 也已经配给过某项，与遗漏相悖。[第 127 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=139>) 用这一往一返，把问题落到怎样取出这样一列上。

`relationTest` 采用原书惯用的关系写法。T(n,x) 表示第 n 位是 x。每一位有一项，没有两项。每项都来自 F，且不会占两个位置。证明只把排中律写在条件里，谈到没有被编号的项时要作分类。先用选择从 T 抽出一个取值函数，可以使一些步骤短得多，也容易使这段推理究竟需要什么变得难辨。

## 各个项数所对应的非空子类族

记 P(F) 为 F 的幂类。把 F 的所有 n 项子类合为一族 Cₙ。C₀ 只有一个成员，就是空类。所问的几个存在句可以逐个核对。

| 进列第 n 位上放什么 | 这些项属于何处 | 选择条件 | 证明名 |
| --- | --- | --- | --- |
| 全体 n 项子类 Cₙ | P(P(F)) | 无 | `higher` |
| 在各 Cₙ 中各选一类 αₙ，n 从一开始 | P(F) | 对可列多族子类同时选择 | `blocks`、`middle` |
| 每个有新项的 α 中，挑一个初次出现的成员 | F | 再对可列多类成员同时选择 | `points`、`twice` |

“无”专指没有选择假设。三行都明列排中律。我们将 P(F) 的成员表示成底域上满足包含条件的谓词，P(P(F)) 的成员则是只收这样一些谓词的族。原书在[第 128 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=140>) 写的是两次取二的幂。这一对照用幂类来指明每次数的是什么，没有另给所有谓词抽取一致的二值函数。

第一行的各项由给定项数确定。从 F 取走一点，余下的类若数得完，放回这一点原类也数得完。每次只需取得一个存在见证。给定 n，`finitePart` 由归纳取得

> 对每个 n，有一个 D，D 是 F 中恰有 n 项的子类。

再用 `sizeUnique`，同一个 D 不会属于两个不同大小的族。所以 Cₙ 互异。到此已有一一对应，指派 n 到 Cₙ 根本不需在 Cₙ 内选谁。下一行所要的却是

> 有一个共同的安排 D，使每个 D(n) 都是 F 中恰有 n 项的子类。

这才调用第一次选择。零位没有选择的困难，后面索性从一项的子类算起。代码用 D(0) 表示 α₁。

## 新项不断出现的计数根据

第二行得到的子类可以互相包含，也可以交叠，还可以不相交。不妨照[第 128–129 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=141>) 的数目把第三步试出来。

| 原位次 | 所取子类 | 头一次见到的成员 | 保留后位次 |
| --- | --- | --- | --- |
| 1 | 甲 | 甲 | 1 |
| 2 | 乙、丙 | 乙、丙 | 2 |
| 3 | 甲、乙、丙 | 空 | 跳过 |
| 4 | 丙、丁、戊、乙 | 丁、戊 | 3 |

保留的是整批中至少有一项新来的那些批次。还要从每批中删掉陈项。举例中第三个留下的子类 β₃ 有四项，而供第二次选择的 γ₃ 只有丁、戊。

`budget` 给前 n 批的并一个上界 B(n)＝1＋2＋…＋n。这是上界，前 n 批若有重复，实际见过的项就少。`byThen` 说第 n＋1 批到第 B(n)＋1 批之间至少有一批带来新项。因为第 B(n)＋1 批本身已有 B(n)＋1 项，其中必有前 n 批没见过的。取其中一项，问它最早在哪一批出现，便落在这个区间里。这样证明不会跳到某处就结束。

[第 129 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=141>) 举例把 β₁、β₂ 对回 α₁、α₂。随后一句在印本作 β_μ 对 α_ν，[古腾堡转写](https://www.gutenberg.org/ebooks/41654) 把 β 那边也排成 ν。照印本的两种下标，应有 ν ≥ μ。罗素说一般说来 ν 较大。从未跳过时则取等号。印本稍后取代表处又把 γ 排成了 y，本文依前面 γ 的定义读回，[Klement 异文表](https://courses.umass.edu/klement/imp/imp.html#appchanges) 也记有这处。`Stage` 是保留后位次同原位次间的关系。`stageExists` 证明每个位次有其原位次，`oneIndex` 保证唯一，`stageLT` 证明次序严格保存，`everyIndex` 保证每一个有新项的原位次都能回来。`newGroups` 再证明剩下的各批新项两两互斥。只有到 `points`，才要求在每批新项中各取出一个。最后用列首的移动法结束。

## 那一双袜子

[第 126–127 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=138>) 问能否逐只报出可列多双袜子的数。已经给各双编好号，仍要为每双定出先报的那一只。

在每双都有且只有两个成员、不同双互不重叠的条件下，给一个选择关系，把第 i 双中选中的一只编成 2i，另一只编成 2i＋1。双号从零起。`occupied` 和 `onePlace` 分别证每一位置不空且唯一。`countSocks` 在排中律下证全体恰被逐只报完。若原来就已经有逐只的编号关系，每双取编号较小的那只便得选择关系。`selectSocks` 只在一双之内比较两个数，连不同双互斥也不用。合起来是 `socks`。

另一个版本 [sockNumbers](../PhilosophyLean/FregeRussellBooks.lean#L12727) 给每只袜子附上双号。即使同一对象归到两双，附号后也算两份。所以两次定理的对象条件稍有不同。[原书](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=139>) 也设想到空间中选一点，比较两只袜子的质心离它多远。那会增加可供选择的资料。只给抽象的成双关系时，作者没有说自己已经找到了无法选择的一柜袜子。

## 两次应用乘法公理所用的对象域

`Multiplicative Nat B` 说，给一列 B 上的非空谓词，可以给出一个函数，在每个位置取一项满足该处谓词。第一处把 B 取成子类的类型，第二处把 B 取成对象类型。这两项是对这两个类型的可列族都有效的条件，强于只给眼前两个族配好选择。证明没有断定这些条件分别必要，也没有证明任何公理的独立性。[第 129–130 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=142>) 把这条路线同通过良序定理的路线比较，强调只需可列的指标集。

[原有 doubleSelection](../PhilosophyLean/FregeRussellBooks.lean#L12898) 也把这两个条件列进定理。其内部给筛后的位次编号时使用 Lean 提供的选择。`twice` 另走一遍，同样使用主库的数束、后继、归纳数、选取及配尽的定义。以下命令在 corpus 目录运行，打印的是内核追溯整个证明所得的依赖。

```sh
{
  cat notes/checks/Selections.lean
  echo '#print axioms PhilosophyLean.Russell.Book.Selections.doubleSelection'
  echo '#print axioms Recheck.Selections.relationTest'
  echo '#print axioms Recheck.Selections.twice'
  echo '#print axioms Recheck.Selections.socks'
} | lake env lean --stdin
```

原有定理列出 `Classical.choice`、`propext` 和 `Quot.sound`。新证明 `twice` 只列后两项，沿用了数束的外延等同。`relationTest`、`socks` 的列表为空。这些名单只记底层公理，不包含作为参数明列的假设。看名单时应同时读定理的类型。读成“什么前提都不需要便可从非归纳性推出同真部配尽”，会把这一章要查的那两步都删掉。