# 九个个体可以数出十一项吗

[罗素章](../systems/Russell.md) · [第十二章的选择问题](Selections.md) · [原有证明](../PhilosophyLean/FregeRussellBooks.lean#L977) · [增补证明](checks/Selections.lean#L759)

## 数谁

在纸上画九个点，约定这个世界的全部个体就是它们。小圈可以圈其中几个点，也可以一个也不圈。把所有只圈一个点的办法放在一起，叫作这个世界里的「一」。同样有「二」到「九」。圈法只看圈住了哪些点。同九个点上画圆圈和椭圆圈算同一种圈法。

现在问「零」和「十」各有几种圈法。前者恰好一种。后者一种也没有。把九个点看成全体个体，是给[第 132 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=144>)的假设一个图样。圈法相当于一个类。同一栏收的圈法合在一起叫一个类束。罗素要由类给出计数词的解释。为什么这个世界中根本没有十个点，还能问到「十」？因为在每一步，他都给出通到下一栏的同一个办法。

> 到下一栏找某类 C。要能在 C 中指出一项，删去这一项，余下的须在上一栏里。

「十」里一项也收不到，再问「十一」也收不到。按束里有哪些类来认束，它们相同。这里有三层写法。

| 记号 | 所问 | 九个点上 |
|---|---|---|
| n | 从零起，这条规则用了几次 | 外部步数 9、10、11 不同 |
| Nₙ | 这次收到了哪些类 | N₉ 只收全域，N₁₀ 和 N₁₁ 都空 |
| Nₙ(C) | 给定的类 C 落在这一栏吗 | N₀(∅) 成立，N₁₀(C) 对任何 C 都不成立 |

[第 138 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=150>)提醒读者，写成 n = n＋1，还可以是在谈一个无穷类添一个新项后能跟原来配尽。那时有原类，有新类，也有配法。这一页先谈的两个空束，连一个可拿来配的原类都找不出来。把同一个有限计数要求移到有足够多对象的层上，数到 n 项的类跟数到 n＋1 项的类就分开了。

## 把各栏本身列出来

罗素早年[《数学的原则》§339](<https://people.umass.edu/klement/pom/pom.html#sec339>)的一个证明取从零到 n 的所有数，连两头算有 n＋1 个。因此任一有限数都不足以数完整个数列。他在[《导论》第 137–138 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=149>)把这段旧证交给读者重新看。在核算这个「连两头」时，可以把差一步的情形单取出来。

* 从 N₀ 列到 N₉，得到十种不同的束。
* 再列 N₁₀，第一次列到空束。共十一种。
* 再列 N₁₁，重复。仍有十一种。

因而若只问列到 Nₙ 有没有重项，要求 Nᵢ 与 Nᵢ₊₁ 不同，查到 i < n 就够了。印本说 *up to and including n*。若连 i = n 都要求不同，已经管到再往后走的那一步。拿所有 n 来做旧证明时，迟早得走这一步。相差一格会改变一个给定初段的结果，救不了证明全世界有无穷多个体的打算。

[附证](checks/Selections.lean#L1062)中，`lost` 把相邻两束重合等价地换成前一束找不到代表。`prefixTest` 对给定末项证明上面的严格界。`eleven` 真的取了一个以这些束为对象的类，按删一项的办法数出十一项。对个体域 `Fin 9` 数出十一点的断言依旧为假。

## 够用到哪一层

[第 133–134 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=145>)改数所有类。上一层的每项入选或落选，穷尽圈法。逐层得到下表。

| 起初的个体数 | 全部个体类 | 全部个体类的类 | 再上一层 |
|---|---:|---:|---:|
| 0 | 1 | 2 | 4 |
| 9 | 512 | 2⁵¹² | 2 的 2⁵¹² 次幂 |

从零起的下一步是十六，再一步六万五千五百三十六。因而只要先报一个有限的要求，允许往上走，总能数到那么多。空的底域也一样。从九起，改数所有类，首先落空的是五百一十三。

书中估计 2⁵¹² 约有 153 位，再上一层的项数约有 3×10¹⁵² 位。[实际计数](checks/Selections.lean#L1014)给 2⁵¹² 共 **155 位**。再上一层，若记位数为 D，便有

> 4.035 × 10¹⁵³ < D ≤ 4.038 × 10¹⁵³。

做法是先验 10³⁰¹⁰ ≤ 2¹⁰⁰⁰⁰ ≤ 10³⁰¹¹，再看指数 2⁵¹² 可以分成多少个一万。下界只算整块，上界让剩余也占一整块。最后由十的幂读出位数。`digits` 和 `paper` 只校这两处估数。原来的推理只要每次严格增大。

[第 134 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=146>)问，若要有整个比的系列来作实数的分割呢？为任一个比单独寻到适合的一层，还没得到让所有这些比按大小相间的同一列。有限而至少有两项的严格全序总有挨着的两项。罗素这里说的 *compact* 要求任意两项之间还有一项。对照[第七章比与分割](Cuts.md)。

`noSingleLevel` 取每一层为前一层上所有一元谓词，给出

* ∀n ∃i ∃C，C 在第 i 层有 n 项。
* ¬∃i ∀n ∃C，C 在第 i 层有 n 项。

底域在这里取任意有限域。`capacityExact` 和 `exactLimit` 分别数一整层，并刻画在这一层能取多大的类。证明用明列的排中律把每个有限输入上的性质穷尽为真假两种。

`betweenMany` 从任意两个有先后的端点出发，在它们之间取一点 c，再在从 c 到右端的开区间里取所需的其余各点。严格次序保证不重复。`denseInfinity` 得到无穷公理，`neighbors` 在有限域上给出相邻的一对。若连起先的两项都没有，「任意两项之间还有一项」可以空真。这里无需先选出一条无穷列。

## 把层层所得合在一起行不行

[第 135 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=147>)让出借帽子的人看见一只活兔子从里面钻出来。惊讶会引人追查藏兔子的地方，不能充作逻辑理由。假如做一个包括一切可想对象的类，所有子类也都在里头，便碰上康托尔已证明的结果。罗素在[第 136 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=148>)回忆，他在 1901 年最先怀疑的是康托尔的证明。他对那个设想的总类再作同样的对角构造，才问起所有不以自己为成员的类。

`noUniversalMembership` 在同一域上试一项二元关系 M。给条件 P(x) = ¬M(x,x)。若能取到 y，使 M(x,y) ↔ P(x) 对每个 x 成立，代入 y 立刻矛盾。它排除了一种表示所有条件的办法。它并不禁止现代数学家作带有层号的并集。即使另给一个外部类型，把层号连同该层对象一起编码，首先也得说明层号从哪里来，编码能否按原用法充当个体。

[第 137 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=149>)多走了一步。类名是待消去的符号，所在的整句须能译成无此类名的说法。同层的两个类，把一个当另一个的成员，肯定句和否定句在这里一起失去解释。一本书里有两项不同的任务。前一项指出一组要求若同取便矛盾，后一项给可解释的表达式规定用法。还要读第十七章怎样翻译关于类的句子，才能判断这个解法够不够。

## 回去看罗素自己引的三部书

### 「一」有存在

[柏拉图《巴门尼德》143b–144b，Burnet 希腊文](https://github.com/PerseusDL/canonical-greekLit/blob/master/data/tlg0059/tlg009/tlg0059.tlg009.perseus-grc2.xml#L496-L549)在「若一是」的推演中分辨一、所分有的存在以及两者以之相异的「异」(ἕτερον)。可以挑其中两个称「两者」，能称两者就有二，且各是一。再合成三。由二与两次、三与三次，问到奇偶相乘以及是否还有什么数落在外面。数既分有存在，存在怎样分布在多者中？对话又回到一和多的问题上。这里从具体几例走到所有数有它自己的论证负担。

罗素在[1903 年第 357 页](<https://people.umass.edu/klement/pom/pom.html#page357>)说这段给他一个提示。**他的**办法是先取 1 到 n 的那些数，再添存在，声称又得一个新数，按归纳排除每个有限数作全体有限数的数。原对话里的「异」和奇偶倍数没有进入这套归纳。[《导论》第 138 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=150>)撤回这条路，首先问这里的「存在」到底标明哪一个项，又把数按逻辑虚构来分析。所谓数的用法可以消去，须接着交代类的用法。这个答复针对他自己要数的又一项。

### 说一条真理是真的

[波尔查诺《无穷的悖论》1851 年 §13，第 13–14 页](<https://archive.org/download/paradoxiendesune00bolz/paradoxiendesune00bolz.pdf#page=29>)问，已说清无穷一词的意思，这个概念有对象吗？取任一真命题 A，比如有真理。说「A 是真的」又给出 B。波尔查诺的辨别理由是，B 以整个 A 为主词。以同一办法从 B 到 C，反复下去。他拿这列跟 §8 的数列比较。无论指定多大一个有限数，都有相应数目的不同真命题，且尚有剩余。判据在这里是超过每个有限的数目。并没有先拿全体对象的一幅像，问它是不是全体对象的真部分。

[§14，第 15–16 页](<https://archive.org/download/paradoxiendesune00bolz/paradoxiendesune00bolz.pdf#page=31>)先举布拉格或北京的全体居民。一个人能想到这一全体，哪里需要给每个居民分别形成一个表象？接着他质疑另一个要求，仿佛必须真有谁在想一个集合，这个集合才在。他请读者考虑没有人在场观察时的物体相互作用，及陈述这些作用的真命题。若说人没办法把「苏格拉底的观念的观念……」无穷次实际想完，这两页已经提供了波尔查诺会怎样回答的线索。

在[形式复核](checks/Selections.lean#L1112)中，`Content` 只保留起点和「关于上一项断真」这两种构造。`depthTest` 数出有几层，`surplus` 对每个有限要求给出所需的真内容并指出余项。须说明代价。**以不同的构造深度区分内容**是模型采纳的解释。它在归纳类型中已经给出了不断造新项的条件。§13 所说每次主词改变，何以排除隔几步又重逢早先的内容，恰是这项解释要承担的地方。模型没有证明现实中一定有这种对象。

只把 A 写成 Lean 的命题 p 会怎样？在 Lean 里只要 p、q 都真，就有 p ↔ q，经命题外延性 `propext` 得 p = q。`truthAlone` 依书中的计数法算出，命题类型里满足「它为真」的项恰好**一个**。`noCollapse` 甚至只用头两项就表明，一种把每个真内容都译成真命题的映射，不能同时在这个目标类型里保留所有内容的差异。读者可以把这两条跟 `surplus` 放在一起试。逻辑上都能通过，唯有保留内容结构的版本还让人看得见 §13 所数的是什么。

### 我能想到什么

[戴德金《数是什么，数应当是什么》1888 年第 17–18 页](<https://www.e-rara.ch/zut/download/pdf/19451279#page=34>)第 64 条把能同自身一个真部分相似的系统叫无穷。第 66 条的脚注请人对读波尔查诺 §13，说那里有相似的考虑。要判断正文怎样论证，先留意 *sein können*。

1. S 是所有能成为我思想对象的东西。任给其中的 s，令 s′ 为「s 能成为我思想对象」这一思想。戴德金说 s′ 本身也在 S 中。这个「也」使同一个规则能够再用。
2. 全部这样的 s′ 只占一部分。他举我自己为例，说我与每一个这样的思想都不同。所以有一项被漏掉了。
3. 再看不同 a、b 的像 a′、b′。他认为这两个思想也必定不同。借此，从 S 到上述部分的对应才是一一的。

`properImage` 分别要求有这个自映射、能区别输入、有一项不在像里，得到书中判据。它连排中律也没有用。把戴德金对可能思想的判断变成这三个输入则仍需理由。即使每项各不等于自己的像，也不能就说有某项在所有的像之外。`exchanged` 让两个对象对换，每个都动了，谁也没漏掉。反过来，把零留着，正整数每个向后推一位，漏了一，零却等于自己的像，见 `fixedYetMissing`。在[第 139 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=151>)，罗素若设想「观念」处处就是对象本身，当然失去真部分。只在某一处重合，推不出同样的结果。

[1903 年 §339 及第 358 页脚注](<https://people.umass.edu/klement/pom/pom.html#fn358-1>)中罗素把两位作者合注在他的观念论证旁。他以前讲「每一项都有观念」时就说无须让这些观念实际存在或属于某个心灵，只须它们是实体。到了[《导论》第 139–140 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=151>)，排除心理经验读法之外，他也要求给一种逻辑的、保证每一对象有相应观念的理论。若换成描述，苏格拉底就有柏拉图的老师、饮下毒芹汁的哲学家等多种描述。**对象与一切正确描述间的关系**无法逐项唯一。戴德金却指定了一种造思想的方式。质疑者还可进一步问，这个特定方式对全部允许的对象都封闭吗？两个对象不同时，得到的思想依何标准算不同？我自己为什么在域内并且在这一切像之外？这些问题对应第 66 条各自的推理位置。

## 还能数什么作个体

[第 140 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=152>)请人进电影院。看得见流畅运动，不能凭眼力排除非常迅速的离散接续。罗素还设想物理学有朝一日能给反对连续性的证据。他在[下一页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=153>)特意把这些意见交给读者考虑，并以它们成立为条件再述结论。有限分辨率这个例子本身并未穷尽物理学所能给出的种种间接证据。「我们现在不知道」和「未来也不会有经验理由」的论证分量须分开。

结尾才说明开头的「个体」。[第 141–142 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=154>)把「布鲁图杀了恺撒」改用被动句。主格易位，关系的两端都还在。罗素让这两端在广义上都叫主体。「甲把乙给了丙」有三端。把「杀」写在语法主词的位置不能给这件事再添一端。某些看似主体的成分还会分析掉，换别的成分作主体。若分析能抵达只可作主体的项，他在这里通过专名指明那些最终对象。经院实体概念的历时持存没有进入这个说明。

[最后一页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=155>)把个体域和往上各层接起来。对任一给定的有限层次，`hierarchy` 证明无穷公理同真同假。由下往上，给每一个已取出的个体配它的单元类，有限要求逐个实现。反向，若下面可数完，用 `listing` 真把各项排出，便能按真假选择穷尽上面那层。两个方向都毋须调用一般选择。由此可见「同真同假」和「升一层能多容纳许多项」相容。

若分析无限退行，罗素在第 142 页另说这时无穷公理当然成立。上面的分层定理以已有一个底域为前提。若分析没有最后主体，还要另说明哪些项集在同一域，如何从一直能分析下去得到那么多不同的项。这里保留这个问题。

## 核对证明

在含 `lakefile.lean` 的语料目录构建后，可直接检查这一份文件。`EM` 是显式条件。下面的审计能看到有的论证用了命题外延性或函数外延性所依的商类型规则，未把一般选择藏进这些证明中。

```sh
{
  cat notes/checks/Selections.lean
  for t in world cancel eleven noSingleLevel paper surplus truthAlone properImage hierarchy denseInfinity; do
    echo "#print axioms Recheck.Selections.$t"
  done
} | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
```
