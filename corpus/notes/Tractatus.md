# 《逻辑哲学论》　字母、真值根据和连线的几处异文

[全书 526 个编号](Tractatus-lines.md) · [制表符分隔的索引](Tractatus.tsv) · [校读用的 Lean 证明](checks/Tractatus.lean) · [维特根斯坦的著述与例子](../systems/Wittgenstein.md)

1921 年[《自然哲学年鉴》第十四卷](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=1>)刊出德文本，刊页 185–262。[第 186 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=2>)上维特根斯坦的序言刚结束，紧接着另起罗素的序言。正文的 1 在[第 199 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=15>)。以下用这份扫描的铅字，另记图上能分辨出的手写痕迹，不认定书写者。[1922 年对页本](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=7>)和[1933 年重印本](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=7>)的页次，可以逐项相对。后者的英语也有改动。图书馆目录沿用的书名和初版年不足以辨别同一书的各次印本。

索引给每一号一则中文释读，保留它接续的语句、算例或停顿。表中 1921 和 1922 栏记起首刊页或德文书页。其余两个页码通向[古登堡电子重排本](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>)，按 PDF 自封面起计，这一份把英语放在德语前面。起页依据编号顺序和两种文字的起句定位，复查了跨页和识别异常处。页码便于回查，下列异文另据页图核读。索引中的 309 个主库号码各取一处作入口，一条推理往往还使用别号。未附号码处也可连读。释读与模型中的判断分列，方便从不同方向检查。

## 一句有意义所依赖的事　2.0211、2.0212

没有实体，句子有无意义就得依赖另一个句子是否为真。这是[原段](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=37>)陈述的条件关系。紧接着谈能否构成一个可以真也可以假的图像。先让 q 在某一赋值下为假。若原句有意义须 q 为真，就找到了原句不能有意义的一处。`necessaryOnly` 把这个方向单独取出。把它换成 q 为真足以让原句有意义，原句可在所有赋值下仍有意义，见 `sufficientOnly`。主库有用双条件来演算的地方，其中往回的一半可以省去。两条演算都把「依赖」解释到逐个赋值的条件，尚须从原段另读出实体与图像的关系。

2.02331 谈用共同的性质和描述提到特定对象。沿用主库的命题语言，每写完一个公式，只用过有限多个记号。反过来，若能列出有限项，在每项上照目标的情形取肯定或否定，再把它们合取，就能写出这幅描述。`byFiniteMarks` 把「能单独挑出」与「若干项合起来足以区别」相连。至少要给一个指标，因为这套语法没有零元常项。候选对象列得完时，可逐个取出一项区别，见 `finiteAlternatives`。若候选无穷，给每个对象单独一个记号，留目标一物在所有项上为假，目标同每个别物都有差异。写成的任一句只用了有限项，还能找到一物在这些项上全假。这一处正好显出从逐物区别到一句描述之间所需的条件。

## 两个 F 在式中各做什么　3.333

[1921 年第 209–210 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=25>)先假设 F(fx) 可以充当自己的自项。在 F(F(fx)) 内，一个位置写作 G(fz)，另一个位置写作 H(G(fz))。读末行时会遇到一次跳换。替掉的式子还带着 fx，替入的印成 `(Eg): E(gu) . gu=Fu` 一类的字样，另有括号和手写痕迹。[1922 年第 56–57 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=59>)用 φ(fx) 和 ψ(φ(fx)) 说明内外位置，最后改以 F(F(u)) 和 `(∃φ): F(φu) . φu=Fu` 相对。[1933 年第 56 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=60>)也可核看。

让内层从自项给出值，外层检验这个值。`print1921` 暂将前一 E 读成存在，另把 E(gu) 记为一个待定的检验。即使已经容许取到与 Fu 同值的 gu，等价仍取决于外层对 F(fx) 的检验和这个检验对 Fu 的结果是否相同。后印本让两边的自项与外层检验分别一致，见证又允许取内层那个函数，就得到 `print1922`。`threeReadings` 把这三处各放开一次。等值式能工作的条件到这里才写清。用两个有类型的位置重述原段，本身已经采纳了它对函数记号的分析。

## 词典和一条关系链　4.025、4.1252

[1922 年第 68–69 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=71>)的括号列出词典翻译的成分。德文的 Zeit-, Eigenschafts- und Bindewörter 包括动词、形容词和连词，英语列的是 adverbs 和 conjunctions。[1933 年英语第 69 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=73>)仍这样列。书中翻译一个新句子的论点在于能重用句子成分。若要从括号取词类实例，须说明读的是哪一面。

关系链的改动直接改变可达性。请依次读 [1921 年第 219 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=35>)、[1922 年德文第 82 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=85>)和[同版英文第 83 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=86>)。从 aRb 起，第二项经由 x，第三项在德文读 aRx、xRy、yRb。英文中间印 aRy。让 R 是自然数的直接后继关系，从 0 到 3 按德文正好三步。按英文，x 和 y 都必须等于 1，末步只能到 2。如果允许 x、y 同指，英文第三项与第二项等价。若按 5.532 那种以不同记号表示不同对象的写法处理，后继关系中连这个见证也没有。同版英文 [4.1273，第 87 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=90>)已用 xRy，[1933 年英文第 83 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=87>)也印 xRy。主库 2999–3007 的递归读法可从这几处逐项核实。

## 包含的方向　4.442、5.101、5.11、5.12

[4.442 的表](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=41>)第三格可以留空，写成 WW–W，也可补足成 WWFW。以 p、q 为次序，四行从上到下为 WW、FW、WF、FF。用这个行序通读 [1921 年第 228–229 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=44>)、[1922 年第 104–105 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=107>)和[1933 年相应两页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=108>)的 5.101。`printedColumns` 把十六个式子逐个算出的四个值，同另行录入的十六列比较。`columnsRead` 证明，只要查这四行就能判定这套二元语法中两句的真值根据有无包含关系。

5.12 先提结论 p，再提前提 q。[1921 年第 229 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=45>)印的是「wenn alle Wahrheitsgründe des ersten Wahrheitsgründe des zweiten sind」。按提到的先后读，得 p 的真行都在 q 中。让 p 是 x 与 y 的合取，让 q 是 x。所印条件满足，取 x 真、y 假，q 却推不出 p。紧前的 5.11 按从前提到结论来说明，5.1241 也说合取肯定其中每一句。[1922 年第 104–105 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=107>)把条件写为第二句的真行都在第一句中。`unequalDirections` 在同一例子上判定两个方向。书上用 wenn，`fromOnePremise` 的双向来自模型中对后承的规定。

把上述十六列各用作一次前提和一次结论就有 256 个有序对。`counts` 算出 16 对相互包含，65 对只按前一个方向包含，65 对只按反向包含，余下 110 对彼此都不包含。读到一组相互等值的例子，恰好看不出方向上的问题。

## 分子、分母和二分之一　5.15–5.156

5.15 的记数法让我们从 5.152 的用词看出问题。条件句 r 为真的行数作分母，r、s 同真的行数作分子。[1921 年第 231 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=47>)给独立的两句写「没有共同的 Wahrheitsgründe」。若照真值根据来读，分子正好为零，见 `noCommonGrounds`。只要分母为正，算出的概率就是零。这使得紧随其后的二分之一难以解释。

[1922 年第 110–111 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=113>)在这里写 Wahrheitsargumente 和 truth-arguments。现在让 r 只用 p，让 s 用 q、t 两项，取 q 或 t。两式没有共同的真值自项。给三个基本句列出全部八行，p 真有四行，q 或 t 真有六行，共同真有三行。以 p 为条件得 3/4，转过来得 3/6，见 `reversedCondition`。这一版仍把「任意两个基本句」放在括号中作独立句的例子。[1933 年第 110–111 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=114>)第二句已直接写「Zwei Elementarsätze geben einander die Wahrscheinlichkeit ½.」这个改动把给出二分之一的范围缩到基本句。还须沿用前句的独立条件，尤其不能把同一句给自己作条件。

`halfExactly` 把两个句子各自用的赋值表交叉配全。条件为真的每一行都配到同一份第二张表，约掉第一张表的命中数，留下第二张表中所求句为真的比例。分母为正时，这一比例恰在第二张表真、假等数时为一半。两个不同的基本句在全表上满足这个条件。读 5.154 的白球黑球时，`pairedColours` 以逐一换色构成等分的一例。再单独记实际抽取序列，`draws` 可以列出任给长度的一色序列。这个划分也说明了往下说「我们所知道的」在计算中起的作用。

## 「我」与语言的界限　5.6、5.62、5.631–5.641

[1921 年第 247 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=63>)、[1922 年德文第 150 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=153>)和[1933 年德文同页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=154>)，括号均见「der Sprache, die allein ich verstehe」。[1922 年第 151 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=154>)作「the language which only I understand」，[1933 年英语同页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=155>)省去 only。用通常「懂一门语言」的关系试译，排除别的懂者与排除我所懂的别种语言各有不同的量词，`focus` 给出两张小表。另见 `bareParenthesis`，省去限定后这两种排除都不能由余下的关系推出。这里用第二种量词校验汉译中「只」的位置，未把它当作德文另一版本。

`refinement` 讨论的是主库里能说到哪些赋值差异。较大词汇下无从分辨的每一对，在较小词汇下也无从分辨，恰好相当于后者能命名的每一项都能由前者命名。这个结果中没有表示「我」的变元。把它用回本段，仍要追到书中写《我所发现的世界》的例子、眼与视野的关系以及最后说的形而上学主体。把发声者作为世界内的一个对象直接代进去，会丢掉这一段的行文所向。

## 连线的外端　6.1203

先固定同一行序 WW、FW、WF、FF。看[1921 年第 250–251 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=66>)第一幅已接出外线的图。上方外弧连的是左 W 和右 F，端外读 W。这一对取真，余下三对取假，合成 FFWF。下一页的说明是 p 与非 q。[1922 年第 158 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=161>)该处外端为 F，合成 WWFW，说明跟着写了 p ⊃ q。[1933 年第 158 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=162>)可对看。

末图则须认清字母。[1922 年第 160 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=163>)左 q 右 p，左项先取否定，合取之后整层再反转。按图得到 ¬(¬q ∧ p)，按解说得到 ¬(p ∧ ¬q)。[1933 年同页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=164>)和[早印本第 251 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=67>)可循线回读。`readLines` 核对两版第一图与末图，`diagramFormula` 将任意两个公式放进去。最后照书把 q 换成 p，末图恒真，早印本的第一图恒假。`substitute` 保留了这一步的先后。书中在这里给的是不含一般性记号的检验法。

## 图形上的记号　6.36111

[1921 年第 258–259 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=74>)的 a、b 两图要留意铅字与手写线条。[1922 年第 178 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=181>)可以按圆和叉认出相应的端点。一维里两点间距相同，端点标记的先后却可以反过来。若允许进入平面，绕中点转半圈就能交换。读[康德关于左右手的几次论述](../systems/Kant.md)时要保留他对方向和外在关系的用法。维特根斯坦在这里又把可用的维数改变了一次。[两个标记的反射](../systems/arguments/Kant.lean)与[手套的例子](../systems/arguments/Wittgenstein.lean)各自写出允许使用的运动。
