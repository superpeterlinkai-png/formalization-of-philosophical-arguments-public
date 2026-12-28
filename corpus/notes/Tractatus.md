# 《逻辑哲学论》　字母、真值根据和连线的几处异文

[全书 526 个编号](Tractatus-lines.md) · [制表符分隔的索引](Tractatus.tsv) · [校读用的 Lean 证明](checks/Tractatus.lean) · [维特根斯坦的著述与例子](../systems/Wittgenstein.md)

1921 年[《自然哲学年鉴》第十四卷](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=1>)刊出德文本，刊页 185–262。[第 186 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=2>)上维特根斯坦的序言刚结束，紧接着另起罗素的序言。正文的 1 在[第 199 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=15>)。以下用这份扫描的铅字，另记图上能分辨出的手写痕迹，不认定书写者。[1922 年对页本](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=7>)和[1933 年重印本](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=7>)的页次，可以逐项相对。后者的英语也有改动。图书馆目录沿用的书名和初版年不足以辨别同一书的各次印本。

索引给每一号一则中文释读，保留它接续的语句、算例或停顿。表中 1921 和 1922 栏记起首刊页或德文书页。其余两个页码通向[古登堡电子重排本](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>)，按 PDF 自封面起计，这一份把英语放在德语前面。起页依据编号顺序和两种文字的起句定位，复查了跨页和识别异常处。页码便于回查，下列异文另据页图核读。索引中的 309 个主库号码各取一处作入口，一条推理往往还使用别号。未附号码处也可连读。释读与模型中的判断分列，方便从不同方向检查。

## 一句有意义所依赖的事　2.0211、2.0212

若世界没有实体，一个命题有无意义便依赖另一命题是否为真。[2.0211–2.0212](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=37>) 随即说，这样就无从构成一幅可真也可假的世界图像。依 2.22–2.222，拿图同实在相比较，已经预设了图所表现的意义。现在设这幅图须在另一命题 q 为真时才有意义。取使 q 为假的情形，图便在这里失去可供比较的意义。`necessaryOnly` 只取这一步。[2892](entries/10-Wittgenstein.md#2892) 把使 q 为假的情形和图像无论与实情相合与否都得有意义这两个条件一同写出。

再读 [3.24](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=51>)。说到一个复合物，即使复合物不存在，命题也只是为假。循 2.0201，取一句肯定陈述，拆成描述这复合物的 q 和对成分有所陈述的 p，把两句合取。这里 q 已在句中。它一旦落空，就有了整句的一个假例。只要另有 q、p 同真的情形，整句仍是有真有假的。`falseWithSense` 接用 [2897](entries/10-Wittgenstein.md#2897) 说明这两句话。现在随 q 而变的是整句的真假。

2.02331 说，一件东西有别物没有的性质，就可用描述把它挑出来。另有一物同它共有一切性质时，反倒指不出究竟是哪一件。用给定的一批性质作记号，`byFiniteMarks` 考察可凭哪些记号单独挑出一件。一个有限公式只用有限个记号。反过来，若有限多项已足以区别目标和其他各物，照目标在每一项上的情形取肯定或否定，再合取起来，就得到了描述。这套语法没有零元常项，至少得有一个记号可用。若候选物能列完，且每个其他候选物都至少在一项上同目标有别，就能把逐个区分它们所需的记号合成一张有限表，见 `finiteAlternatives`。

[2917](entries/10-Wittgenstein.md#2917) 再让目标有编号的全部性质，其余第 n 件物只缺第 n 项。每给一个有限公式，就能在它所用的编号之外找一个 n。这件物在用到的每一项上都与目标相合，公式也就分不开它们。这里限制了描述能用的手段。若可把「具有全部这些性质」用一句话说出，目标已被单独挑出。4.2211 谈无穷复杂的世界，5.501 也容许用一条法则给出一个系列。

## 函数式中两个 F 的不同位置　3.333

[1921 年第 209–210 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=25>)先假设 F(fx) 可以充当自己的自变量。在 F(F(fx)) 内，一个位置写作 G(fz)，另一个位置写作 H(G(fz))。读末行时会遇到一次跳换。替掉的式子还带着 fx，替入的印成 `(Eg): E(gu) . gu=Fu` 一类的字样，另有括号和手写痕迹。[1922 年第 56–57 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=59>)用 φ(fx) 和 ψ(φ(fx)) 说明内外位置，最后改以 F(F(u)) 和 `(∃φ): F(φu) . φu=Fu` 相对。[1933 年第 56 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=60>)也可核看。

让内层从自变量给出值，外层判定这个值是否满足条件。`print1921` 暂将前一 E 读成存在，另把 E(gu) 记为一个待定的检验。即使已经容许取到与 Fu 同值的 gu，等价仍取决于外层对 F(fx) 的检验和这个检验对 Fu 的结果是否相同。后印本让两边的自变量与外层检验分别一致，见证又允许取内层那个函数，就得到 `print1922`。`threeReadings` 把这三处各放开一次。等值式能工作的条件到这里才写清。用两个有类型的位置重述原段，本身已经采纳了它对函数记号的分析。

## 从总谱读出交响曲　4.014、4.0141

[1921 年第 213 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=29>) 已有 4.014，说唱片、乐思、乐谱、声波彼此处在摹画的内在关系中，逻辑构造相同。4.0141 在这里仅印「(Siehe Ergänzung Nr. 72.)」。从这份扫描的刊页 185–262 中没有找到所指的第 72 号补文。关于规则的措辞据 [1922 年德文第 64 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=67>)。

音乐家能依规则由总谱得到交响曲。书中又说，可由唱片刻纹得到交响曲，再照先前的规则（*nach der ersten Regel*）推出总谱。第二句称这条规则为把交响曲投射到音符语言的投射法则。末句说它是从音符语言到唱片语言的翻译规则。前一条路经交响曲，后一条路写明了翻译的方向。[2980](entries/10-Wittgenstein.md#2980) 按前一条路，给出由刻纹得到的那份谱和从这份谱再读出的交响曲。[3183](entries/10-Wittgenstein.md#3183) 按末句从谱译到唱片。两边都把依规则所得的表示当作比较的单位。为重构这里的往返，先假定乐曲依规则决定相应的谱和刻纹，且由两者各自都可读回原曲。

## 词典和一条关系链　4.025、4.1252

[1922 年第 68–69 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=71>)的括号列出词典翻译的成分。在名词（Substantiva，substantives）之后，德文的 Zeit-, Eigenschafts- und Bindewörter 列出动词、形容词和连词，英语接着列的是副词和连词（adverbs and conjunctions）。[1933 年英语第 69 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=73>)仍这样列。书中翻译一个新句子的论点在于能重用句子成分。若要从括号取词类实例，须说明读的是哪一面。

第三项里一个字母的改动，改变了这一项所说的关系。请依次读 [1921 年第 219 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=35>)、[1922 年德文第 82 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=85>)和[同版英文第 83 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=86>)。从 aRb 起，第二项经由 x，第三项在德文读 aRx、xRy、yRb。英文中间印 aRy。让 R 是自然数的直接后继关系，从 0 到 3 按德文正好三步。按英文，x 和 y 都必须等于 1，末步只能到 2。如果允许 x、y 同指，英文第三项与第二项等价。若按 5.532 那种以不同记号表示不同对象的写法处理，后继关系中连这个见证也没有。同版英文 [4.1273，第 87 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=90>)已用 xRy，[1933 年英文第 83 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=87>)也印 xRy。主库 2999–3007 的递归读法可从这几处逐项核实。

## 包含的方向　4.442、5.101、5.11、5.12

[4.442 的表](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=41>)第三格可以留空，写成 WW–W，也可补足成 WWFW。以 p、q 为次序，四行从上到下为 WW、FW、WF、FF。用这个行序通读 [1921 年第 228–229 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=44>)、[1922 年第 104–105 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=107>)和[1933 年相应两页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=108>)的 5.101。`printedColumns` 把十六个式子逐个算出的四个值，同另行录入的十六列比较。`columnsRead` 证明，只要查这四行就能判定这套二元语法中两句的真值根据有无包含关系。

5.12 先提结论 p，再提前提 q。[1921 年第 229 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=45>)印的是「wenn alle Wahrheitsgründe des ersten Wahrheitsgründe des zweiten sind」。按提到的先后读，得 p 的真行都在 q 中。让 p 是 x 与 y 的合取，让 q 是 x。所印条件满足，取 x 真、y 假，q 却推不出 p。紧前的 5.11 按从前提到结论来说明，5.1241 也说合取肯定其中每一句。[1922 年第 104–105 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=107>)把条件写为第二句的真行都在第一句中。`unequalDirections` 在同一例子上判定两个方向。书上用 wenn，`fromOnePremise` 的双向来自模型中对后承的规定。

把上述十六列各用作一次前提和一次结论就有 256 个有序对。`counts` 算出 16 对相互包含，65 对只按前一个方向包含，65 对只按反向包含，余下 110 对彼此都不包含。读到一组相互等值的例子，恰好看不出方向上的问题。

## 分子、分母和二分之一　5.15–5.156

5.15 的记数法让我们从 5.152 的用词看出问题。条件句 r 为真的行数作分母，r、s 同真的行数作分子。[1921 年第 231 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=47>)给独立的两句写「没有共同的 Wahrheitsgründe」。若照真值根据来读，分子正好为零，见 `noCommonGrounds`。只要分母为正，算出的概率就是零。这使得紧随其后的二分之一难以解释。

[1922 年第 110–111 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=113>)在这里写 Wahrheitsargumente 和 truth-arguments。现在让 r 只用 p，让 s 用 q、t 两项，取 q 或 t。两式没有共同的真值自项。给三个基本句列出全部八行，p 真有四行，q 或 t 真有六行，共同真有三行。以 p 为条件得 3/4，转过来得 3/6，见 `reversedCondition`。这一版仍把「任意两个基本句」放在括号中作独立句的例子。[1933 年第 110–111 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=114>)第二句已直接写「Zwei Elementarsätze geben einander die Wahrscheinlichkeit ½.」这个改动把给出二分之一的范围缩到基本句。还须沿用前句的独立条件，尤其不能把同一句给自己作条件。

`halfExactly` 把两个句子各自用的赋值表交叉配全。条件为真的每一行都配到同一份第二张表，约掉第一张表的命中数，留下第二张表中所求句为真的比例。分母为正时，这一比例恰在第二张表真、假等数时为一半。两个不同的基本句在全表上满足这个条件。读 5.154 的白球黑球时，`pairedColours` 以逐一换色构成等分的一例。再单独记实际抽取序列，`draws` 可以列出任给长度的一色序列。这个划分也说明了往下说「我们所知道的」在计算中起的作用。

## 「凡满足 f 的都是 a」的改写　5.532、5.5321

[1921 年第 242 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=58>) 的 5.532 要写出两个位置取不同对象的情形，前面所否定的等式却印成 x = p，量词约束的仍是 x、y。[1922 年德文第 138–140 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=141>) 在此作 x = y。由此才可以按同值和异值两种情形，把罗素准许两个位置取同一对象的存在句改写成一个析取，见 [3054](entries/10-Wittgenstein.md#3054)。

同一刊页下方 5.5321 的第一个改写式，铅字先写 fa，再排除两个不同的满足者。图上有划线，下面手写的式子在 fa 之前加上存在量词开头的条件。[1922 年德文第 140 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=143>) 由点号分组，改用括号是

> ((∃x fx) ⊃ fa) ∧ ¬(∃x,y)(fx ∧ fy)。

这里按 5.532 的记法，让 x、y 取不同值。[3055](entries/10-Wittgenstein.md#3055) 将此式同「凡满足 f 的都是 a」相对。已有一项满足时，条件句要求 fa，再由后一半排除其他满足者。若无一项满足，条件句与后一半仍同真。此时 1921 年的铅字式第一项 fa 为假，两个改写式就有区别了。紧接着的[第 243 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=59>) 和 1922 年德文第 140 页说「恰有一个 x 满足 f」，都把存在写成独立的一项。

## 自蕴涵作假设　5.5351

[5.5351](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=143>) 点明所谈的是罗素 1903 年 *The Principles of Mathematics*。[§14](<https://people.umass.edu/klement/pom/pom.html#sec14>) 以「苏格拉底是人」和「x 是人」为例。前者可填入要求命题的位置，后者只是命题函数。罗素在 [§16](<https://people.umass.edu/klement/pom/pom.html#sec16>) 又说，命题都蕴涵自身，不是命题的东西什么也不蕴涵，因而可用「p 蕴涵 p」来定义「p 是命题」。

[§41 第 37 页](<https://people.umass.edu/klement/pom/pom.html#page37>) 的一个例子是同时断言 k 类命题的全部成员。按罗素所列的式子，对一切 x，若 x 蕴涵 x，则「x 属于 k」蕴涵 x。他在这里特意说明主蕴涵是形式的，前件、后件中的两个从属蕴涵都是实质的。若 x 不是命题，两个从属蕴涵便都假，主蕴涵的要求在这个 x 处就满足了。若 x 是命题，第一个从属蕴涵为真，便需要第二个也真。因此只要 x 属于 k，x 就得真。反过来，若 k 中各命题都真，那条全称条件也满足。

与此直接相关的是罗素在同页写的「becomes false, but does not cease to be a proposition」。维特根斯坦在 5.5351 说的正是「nicht falsch, sondern unsinnig」。[3058](entries/10-Wittgenstein.md#3058) 先按罗素的规定把上面的推断写出来，再按 5.5351，规定蕴涵式的两个自变量都已经成句时，才能算出真值。在这种解释下，x 若没有命题的用法，前添的假设就没有真假可言，未加假设的「『x 属于 k』蕴涵 x」已是如此。

## 「我」与语言的界限　5.6、5.62、5.631–5.641

[1921 年第 247 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=63>)、[1922 年德文第 150 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=153>)和[1933 年德文同页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=154>)，括号均见「der Sprache, die allein ich verstehe」。[1922 年第 151 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=154>)作「the language which only I understand」，[1933 年英语同页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=155>)省去 only。用通常「懂一门语言」的关系试译，排除别的懂者与排除我所懂的别种语言各有不同的量词，`focus` 给出两张小表。另见 `bareParenthesis`，省去限定后这两种排除都不能由余下的关系推出。这里用第二种量词校验汉译中「只」的位置，未把它当作德文另一版本。

`refinement` 讨论的是主库里能说到哪些赋值差异。较大词汇下无从分辨的每一对，在较小词汇下也无从分辨，恰好相当于后者能命名的每一项都能由前者命名。这个结果中没有表示「我」的变元。把它用回本段，仍要追到书中写《我所发现的世界》的例子、眼与视野的关系以及最后说的形而上学主体。把发声者作为世界内的一个对象直接代进去，会丢掉这一段的行文所向。

## 连线的外端　6.1203

先固定同一行序 WW、FW、WF、FF。看[1921 年第 250–251 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=66>)第一幅已接出外线的图。上方外弧连的是左 W 和右 F，端外读 W。这一对取真，余下三对取假，合成 FFWF。下一页的说明是 p 与非 q。[1922 年第 158 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=161>)该处外端为 F，合成 WWFW，说明跟着写了 p ⊃ q。[1933 年第 158 页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=162>)可对看。

末图则须认清字母。[1922 年第 160 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=163>)左 q 右 p，左项先取否定，合取之后整层再反转。按图得到 ¬(¬q ∧ p)，按解说得到 ¬(p ∧ ¬q)。[1933 年同页](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=164>)和[早印本第 251 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=67>)可循线回读。`readLines` 核对两版第一图与末图，`diagramFormula` 将任意两个公式放进去。最后照书把 q 换成 p，末图恒真，早印本的第一图恒假。`substitute` 保留了这一步的先后。书中在这里给的是不含一般性记号的检验法。

## 数学方法和等式　6.2341、6.24、6.241

[1921 年第 256 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=72>) 6.2341 首句指名罗素、怀特海和弗雷格，说他们没有理解数学方法的要点在于用等式工作。[1922 年德文第 170 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=173>) 将首句直接写成对数学方法的说明。两版往下都说，每个数学命题必须不言自明，所依据的就是这一方法。6.24 说等式表示可替换性，依等式逐次替换就能得到新的等式。

[第 172 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=175>) 的 6.241 用先取 ν 次幂再取 μ 次幂来定义指数 ν×μ 所给的幂。一个乘积就此写成一个幂的幂。下面连续两行把同一个运算的两次又两次展成四次。[3119](entries/10-Wittgenstein.md#3119) 合写了其中几步。[3112–3116](entries/10-Wittgenstein.md#3112) 另把连写、取幂和替换各按规则写出，证明在所列的这些写法里，指数相同的两个式子确实能借逐步替换接起来。

## 图形上的记号　6.36111

[1921 年第 258–259 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=74>)的 a、b 两图要留意铅字与手写线条。[1922 年第 178 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=181>)可以按圆和叉认出相应的端点。一维里两点间距相同，端点标记的先后却可以反过来。若允许进入平面，绕中点转半圈就能交换。读[康德关于左右手的几次论述](../systems/Kant.md)时要保留他对方向和外在关系的用法。维特根斯坦在这里又把可用的维数改变了一次。[两个标记的反射](../systems/arguments/Kant.lean)与[手套的例子](../systems/arguments/Wittgenstein.lean)各自写出允许使用的运动。
