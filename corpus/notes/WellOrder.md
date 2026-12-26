# 谁选出了配对两边的那条关系

[回罗素章](../systems/Russell.md) · [袜子与两次选取](Selections.md) · [选择与良序的证明](checks/Zermelo.lean) · [基数可比的证明](checks/Hartogs.lean)

## 一句可以略去证明的话，怎样成了问题

[1903 年《数学的原则》§284–285，第 306 页](<https://people.umass.edu/klement/pom/pom.html#page306>)先讲直线上的点和通过定点的直线怎样相配。只须对任取的点和线说出对应，无须枚举。现在把目光移到两列类上。一列里的类彼此不重叠，另一列里也如此，两边对应的类都能一一配尽。罗素说一边的并同另一边的并也能配尽，这话对无穷情形仍成立，证明可以从略。同页还有一层保留。已经有双向单射，能够推出等势。若只知两个基数不同，哪有把握至少在一个方向上存在单射？[§300](<https://people.umass.edu/klement/pom/pom.html#sec300>)提到连续统，追问可否给它一个良序。

[1905 年 12 月 14 日报告，1906 年刊，开头第 29 页](https://fa.ewi.tudelft.nl/~hart/set_theory/material/russell-some-difficulties.pdf#page=1)，罗素把讨论分开来。让任一性质都有相应的类作一个东西，会推出明白的矛盾。至于策梅洛的假设，当时他只看见用得很多的一个原则尚可存疑。[第 47–49 页](https://fa.ewi.tudelft.nl/~hart/set_theory/material/russell-some-difficulties.pdf#page=19)谈的还是靴子。一双能辨出左右来，所有左靴和所有右靴按双相配。若各双都没有这个区别，能不能把靴子分成两个等势的类，证明总数为偶？这一问和后来给每只袜子编上号已经不同。即使每双挑一个的做法受阻，单凭这一点也还没有遍查总集合的所有分法。

第 48 页特地说，有这样一个类就够了，哪怕我们不能指明它。到[第 51–53 页](https://fa.ewi.tudelft.nl/~hart/set_theory/material/russell-some-difficulties.pdf#page=23)再问，什么性质容许我们说有这样一个类？若收窄准入的性质，断言关涉的类也少了。罗素在末页补记中表示有把握用「无类」的办法处理第一部分的困难，没说因此就解决了第二部分。这里的 Lean 在固定类型上用谓词指类，量化到这类型的所有谓词。那段有关准入条件的犹疑，不能从这个建模决定得到答案。

[论文第 49–50 页](https://fa.ewi.tudelft.nl/~hart/set_theory/material/russell-some-difficulties.pdf#page=21)还把几件事放回到同一个算术问题里。给一族中的每个类分别找一个良序，跟所有成员已经在同一个良序中，差在何处？后一个条件给每类最早项。前一个条件若只说各有若干种排法，每到一类又得从许多排法里选出一种。等势也有同样的困难。这就回到了 §285 略去的那句。

## 两列、一个配对和一族配对

[《数学原理》卷二第 69–70 页](<https://archive.org/download/PrincipiaMathematicaVol2/AlfredNorthWhiteheadBertrandRussell-PrincipiaMathematicaVol2.pdf#page=97>)有一幅图，顶上从 κ 到 λ 的弧线标 S，各横格中的箭头另标 S₁、S₂ 等。先照 S 把行对齐。给定任一行，知道存在一条横箭头。在这一行所有合格箭头中取一条，要让这个手续一次覆盖所有行。

| 手里已有的东西 | 可做的事 |
|---|---|
| 每行有某种配尽法，形式为 ∀i ∃r，r 配尽第 i 行 | 知道每行的候选类非空。 |
| 一个关系 T，使每一行恰有一个入选的 r | 把所有入选的 r 合在一处。行在左边不交，使一个左项不被派到两个右项。行在右边不交，使一个右项不收到两个左项。 |
| 每行的成员原已带着行号 | 允许两行里出现同一件东西，按两个出现位置计。去掉行号后，前一种合并要重新检查两边是否分别互斥。 |

[《导论》第 124 页印本末行](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=136>)把“选出一个……”直接接到“选取”上。[Klement 校记](<https://courses.umass.edu/klement/imp/imp.html#appchanges>)据手稿补回同 α 配 β 的那条对应、每对都照此做，以及下一句的开头。校记所说的漏行恰好在全称量词换位置的地方。此处依据校记，未直接阅手稿。

[`logicalSum`](checks/Zermelo.lean#L506)沿着图的读法，先用全称的乘法公理取 T，再以 `glue` 合并。另一个版本 [`choosePairs`](checks/Zermelo.lean#L350) 直接要求有能力从带行号的候选双射中同时选择，得到 ∃f ∀i，f(i) 配尽该行。主库 [`assemble`](../PhilosophyLean/FregeRussellBooks.lean#L12351) 从这里才开始，证明的是带行号的总和等势。有限行可用归纳完成选择。两条证明都没有从一个不保行的总双射反推出一个保行的总双射。罗素第 124 页把等势的应用放在「尚不知等价」一段里，逻辑强度须另外论证。

## 互斥的限制怎样拿掉

[1905 年报告第 52 页](https://fa.ewi.tudelft.nl/~hart/set_theory/material/russell-some-difficulties.pdf#page=24)只肯定从给一切非空子类配代表推出互斥族的乘法公理。他说就他所知，反向还没有证成。到[《数学原理》卷一第 558–559 页 *85·63](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_558>)和[第 564–565 页 *88·33](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_564>)，反向也有了。这里的 ∃!α 依 [*24·54](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#*24·54>) 读作类 α 非空。它允许有许多种选法。

拿 Fᵢ 作一族，可有交叠。改成「所有 (a,i)，其中 a 属 Fᵢ」，便成互斥族。从每个新类恰取一项的一个类 D，直接给出 a R i 当且仅当 (a,i) 属 D 且 a 属 Fᵢ。若 D 还含无关的东西，先截到所有新类的并，选中的各项都不变。倒过来，取一切有 a R i 的 (a,i) 就得 D。这是 [`disjointize`](checks/Zermelo.lean#L385)。若只许在原来那个成员域上用互斥族假设，这一步还须说明新造的有序对放在哪里。

[第 122–123 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=134>)的三个说法在这里分别写作 `Exclusive`、`Restricted` 和对各域存在 `Choice γ`。第二个说法先给一个关系和它右域中的一部分，再截出一个子关系，右端恰好取遍那一部分，每个右项恰有一个左项。取成员关系即得第三个说法。任给关系，反过来把每个右项所有可能的左项收成一类，依 γ 取代表即可。1905 年论文第 47 页把类 u 放在 B 的左边，所选的成员放在右边。《导论》把所选的成员放到 R 左边。术语 many-one、one-many 跟着调转。这里顺从后者。

## 「这样下去」走到哪里

[第 123–124 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=135>)先说取出 x₁，接着把它排除，取出 x₂。若已经取走一整条进列，还有剩下的项，就在所余中再选。原文把 α 无穷写在得到最初进列的地方。仅有这个前提，取走进列以后也可能什么都不剩。例如自然数域每次取最小项。此时再写 xω 就须加条件。那一页末尾所谓「直至取完」，又须说明凭什么能走到取完。这正是罗素自称只给提示处。

[策梅洛致希尔伯特的信，1904 年刊，第 514 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0059/LOG_0040.pdf#page=2>)先固定一个 γ，对每个非空子集都指定一员。令 M 是原集合。任取一部分，排成良序。要成为这封信里的 γ 集，对序中每一项 x 都有如下要求。把先于它的各项从 **M** 划去，余下那一类的指定项恰为 x。若从眼前的小序列里划去前项，任一单项序列都合格，连起点也不一定相同。

1. [第 514 页第 5 步至第 515 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0059/LOG_0040.pdf#page=3>)考虑两个 γ 集。原文先用良序与初段的比较，再说不可能有第一个不合处。`compareChains` 直接在第一条序里找第一处出问题的 x。以前各项连同它们的前项都在第二序中一一照旧，故组成第二序的初段。若第二序到此为止，它已是第一序的初段。若还有项，取初段以外最早的 y。x、y 的前项一样，所余相同，由 γ 得 x＝y，跟出问题的设想相冲突。
2. 把所有合规序里的成员和先后关系取并。相交处的前项已经一致。要从并里任一非空部分 P 取最早项，先取其中随便一项，找到含它的一条序。就在这条序内找最早属于 P 的项。若在别处还见过一个更早的 P 项，这条序早就该有它。于是并也良序，且遵守同一个 γ。
3. [第 515 页末至第 516 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0059/LOG_0040.pdf#page=4>)只需最后再尝试一次选取。并若有遗漏，在余部照 γ 取出一项，接到并的末尾。新序仍遵守规则，故这项早已在并中，矛盾。`exhausts` 的结论正是并遍及 M。若 M 为空，证明从头就不必指认 x₁。

同一个 γ 唯一确定这条良序，策梅洛紧接着却说两个 γ 未必给出不同良序。在三个字母 a、b、c 上按这个次序每次取头一个，问到的只有全体、{b,c}、{c}。把 {a,c} 上的选取从 a 改作 c，得到的序丝毫不变。见 [`sameOrder`](checks/Zermelo.lean#L293)。反向从任一良序取各非空子类的首项，就有一个代表关系。主库中另有 `Live A → A` 的函数版本。在 Lean 里，即使知道关系给每个输入一个唯一的输出，把命题中的存在逐项取成返回数据的函数，仍须核对用了什么手段。这里只取图，不作那个反向抽取。

## 任意两个基数可比的来路

[哈托格斯，1915 年，第 438 页及脚注](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0076/LOG_0037.pdf#page=2>)还要从可比推出良序。原文先说两个无穷集合的可比。下面把有限情形也写在全称式里。在证明里真正要用的可比，只有他在脚注点出的情形，而且对每个 M 我们可以指明要拿它同哪一个良序域比较。

* [第 439–441 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0076/LOG_0037.pdf#page=3>)让 M 的每一个子集按一切可能方式排成良序，空集也算。把序相似的归作一类，收集这些类为 L。并不要求 M 自己有良序。也没有从每一类同时选出一个代表。第 443 页附录改用余部的集合说明怎样得到所需的集合。这里直接量化到同一类型上的谓词与关系。
* 看两个良序中的位置 x、y。若把它们配在一起，能把各自的前项也向对方配回，且对所有配上的项同样如此，称这两处同位。`Twin` 用一条满足上述要求的关系表示。一个位置不可能同自己的前项同位，否则取最早的一处，就会从它的前项中找到更早的一处。由此两侧均唯一。若某一序有第一个配不到对面的项，它以前各项恰好配遍对面。若还剩对面第一个空位，它们两个正好又配上。这就给出 [`compareOrders`](checks/Hartogs.lean)。
* L 中的先后按真初段定。看 L 中一类 g，临时取出一个代表 G。g 以前各类正对应 G 内各个截口。故查 L 中某一部分有无最早项，只需看其中任意一类，若它还不是最早，就到它的一个代表中找最早合条件的截口。L 于是良序。
* [第 442 页](<https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0076/LOG_0037.pdf#page=6>)把上一步再用一次。若 L 能一一送入 M，像上可照搬 L 的序。这个像是 M 中的良序子集，本身归在 L 的某一类 g 中。它应当同 g 以前那一段相似。于是 L 与自己的真初段相似。取截口那一点，它就得同自己的前项同位，不可能。因此 L 不能一一送进 M。此刻还没有说 L 较大。
* 若 M、L 可比，只剩 M 可以送进 L。拉回它的次序便有 M 上的良序。反方向一旦两域都已良序，上述位置比较就给出从一个域到另一个域的单射。

为什么可以把“两个方向中至少有一个单射”写回[罗素第 124 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=136>)的“若不相等就有一个较大”？要排除双向都能单射而不同大的情形。`bernstein` 从回程达不到的项出发，反复按去程又按回程走。能这样到的部分沿去程配，别处把回程倒过来用。由去程和回程各自的单射性，两种配法不会抢同一个位置。最后的双方配尽直接用主库的 `Matching`。

## 可核查的合并命题

在 corpus 目录运行以下命令。`EM` 是排中律，列在类型中。第一行结论把互斥族的说法和罗素的严格大小说法连起来。后面的公理报告会列出 `Quot.sound` 和 `propext`。这标明按外延认类和关系所用的底层原则。两份文件都不用 `Classical.choice`。这种核查没有证明公理相对于某个集合论系统的独立性，也不能把书里的「目前」移到今天。

```sh
{
  cat notes/checks/Zermelo.lean
  tail -n +2 notes/checks/Hartogs.lean
  cat <<'END'
open Recheck PhilosophyLean.Frege
universe u
theorem whole (em : Zermelo.EM) :
    Zermelo.Exclusive.{u} ↔ ∀ A B : Type u,
      ¬ Nonempty (Matching A B) → Hartogs.Fewer A B ∨ Hartogs.Fewer B A :=
  (Zermelo.allOrders em).trans ((Hartogs.equivalence em).symm.trans
    ⟨fun h A B => (Hartogs.unequal em).mp (h A B),
     fun h A B => (Hartogs.unequal em).mpr (h A B)⟩)
#check whole
#print axioms whole
#print axioms Recheck.Zermelo.logicalSum
END
} | lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
```
