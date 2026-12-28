# 维特根斯坦　图像、语法与判断的实践

[《逻辑哲学论》德英两文](https://www.gutenberg.org/ebooks/5740) · [全书 526 条及原页](../notes/Tractatus-lines.md) · [三版异文](../notes/Tractatus.md) · [读谱、唱片和真值根据](../READINGS.md#c35) · [投射、推论与答复](../LANGUAGE.md#维特根斯坦逻辑哲学论) · [逐项对读与反例](parallel/Wittgenstein.md)

## 命题中的试排与图的真假

[1914 年 9 月 29 日的笔记](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=13>) 从命题同事态的配属谈起。维特根斯坦写道，命题里试着拼出一个世界。括号里的例子是巴黎法庭用人偶等物摆出一场车祸。紧接着，他认为真理的本性应当立刻从这里显出来。[翻过一页](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=14>)，纸上画着两名击剑者。让右边的人代表 A，左边的人代表 B，整幅图就可以说「A 与 B 击剑」。看图已能懂得它说什么，A 与 B 究竟交没交手，还得另查。次日他问，一幅图能表现实际上没有的关系，这是怎么可能的？

[10 月 2 日和 3 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=15>)的札记把图的真假同图中各部分的联系放在一起。一个无从分节的简单记号单独摆在那里，谈不上真或假。画上两个人各有所指，他们相对而立的姿势又有用处。到《逻辑哲学论》[4.031–4.032](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=112>)，「试着拼出」这几个字又出现了。这次拼出的是一个事境。一个名称代表一物，另一个名称代表另一物，它们的联结使整体如同一幅活画。

[《哲学研究》序言](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=8>)署于 1945 年 1 月。维特根斯坦记述自己重读早书、向人讲解其中的思想时，想到把新旧两书一同出版，让旧日的思路作背景，借两者的反差照亮新的思想。他承认旧书有严重错误，也记下拉姆齐和斯拉法的批评给他的帮助。他把新书比作一本画册，多次从不同方向走过相近的地方，各留下几幅速写。在《研究》§§46–54，他又请读者看一幅图和一串报图的字母。这一次，连什么时候一声「R」已报完了整幅图，也值得细看。

## 评科菲与《逻辑笔记》中的命题形式

[1913 年 3 月 6 日评科菲《逻辑科学》](<https://books.wittgensteinproject.org/pdf/english/Review%20of%20P.%20Coffey%2C%20%E2%80%9CThe%20Science%20of%20Logic%E2%80%9D.pdf#page=6>)，维特根斯坦列出几项他认为逻辑教本常犯的错误，特意说明例子由他自拟。「两乘二是四」的「是」表达同一，「苏格拉底是有死的」的「是」作系词。他接着分清个物和它所属的类，又分清类和复合物。人类以人为成员，一座图书馆却要书彼此处在一定的空间关系中，书才成为它的部分。对类来说，成员之间的关系无关紧要。

[shelf](arguments/Wittgenstein.lean#L266) 顺着原文的「只有……才」往下推。若同一批书原先构成图书馆，重新摆放后却缺了所需的空间关系，它们就不再构成图书馆。逐本核对，这些书所成的类倒还是原来那个类。至于什么样的摆放会破坏那种关系，书评没有作具体规定。

同年的[《逻辑笔记》](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=5>)开篇便反对把命题看成复合物的名称。[谈命题的两极时](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=6>)，他写道，懂得一句话，就知道它若真，实情怎样，若假，实情又怎样。我可以还不知道究竟是哪一种。笔记把这两极所给的叫作命题的 *sense*，把实际同它相应的事实叫作它的 *meaning*。知道命题的 *meaning*，得已经知道它是真是假。他还把「p 和非 p 有相同的 meaning」称作自己理论的主要特点。两句都可以拿同一实情核对，真假的方向却正好相反。

[poles](arguments/Wittgenstein.lean#L286) 顺着笔记把两极写成 T 和 F。凡 p 能以真、假分开的两种情形，非 p 也能分开。再对调一次，便逐项回到 p。[讲 a、b 记法时](<https://books.wittgensteinproject.org/pdf/english/Notes%20on%20Logic.pdf#page=18>)，笔记说要紧的是最外层的极同原子命题各极的配属。两次对调，这份配属已经还原。在这个记法里，双重否定同 p 就是同一符号。

给定 n 个命题，从每个命题各取一极，再给每种组合配上一个输出极。笔记说，a、b 函数利用自项已作出的区分来产生新的区分。以析取为例，p 真 q 假与 p 假 q 真都归到真这一边，p、q 都假归到假那一边。只看 p 或只看 q 都分开了的前两种情形，算到析取时却同属真的一边。[discriminate](arguments/Wittgenstein.lean#L297) 从两种指定的情形看这种配属。若每个自项在两处都取同一极，整个输入就相同，怎样配也分不开它们。只要有一项已经分开两处，照取那一项的极作输出就能保留这个区分。

[1914 年在挪威口授给摩尔的笔记](<https://books.wittgensteinproject.org/pdf/english/Notes%20Dictated%20to%20G.E.%20Moore%20in%20Norway.pdf#page=5>)说，逻辑命题把语言的逻辑性质显示出来。懂得一个主谓句，已经看得出主词和谓词怎样相接，即使还不知道这句话的真假。为了澄清 aRb 的写法，可以指明 R 写在两个名字之间这件事表达了一个关系。这里连解释者自己选的字眼也成了难处。[口授稿第 8 个 PDF 页面](<https://books.wittgensteinproject.org/pdf/english/Notes%20Dictated%20to%20G.E.%20Moore%20in%20Norway.pdf#page=8>)先试说「这个起表示作用，那个没有」，随即指出 *symbolizes* 一词用在不同类型上会有歧义。他于是分说，R 不是专名，R 处在 a 与 b 之间表达了一个关系。两个分句已属不同类型，却在解释里由一个「和」联在一起。

## 实情的全体与作为事实的命题记号

《逻辑哲学论》开篇把世界称作一切实情。「世界是事实的全体」，接着还说，世界由事实规定，又由「这些就是全部事实」这一点规定。[1.11–1.21](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>) 说到「全部」，立刻把没有发生的也包括进考虑。[2.04–2.062](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=98>) 才说得更细。哪些事态成立一经列尽，也就知道哪些事态不成立。维特根斯坦把前者叫作肯定事实，后者叫作否定事实。

列哪些事态成立，须有一个范围。2.01 称事态为对象的结合。把一切可能的结合列在一起，逐项看有没有成立，[列尽成立者](../PhilosophyLean/LanguageConstruction.lean#L35)就给出了其余各项的答案。若两份记录列出的肯定事实相同，一份还容许另一份根本没有列入考虑的结合，多出的可能在前一份里就是一个[否定事实](../PhilosophyLean/LanguageConstruction.lean#L8746)。1.13 的原话是「逻辑空间中的事实是世界」。

到 1.21，维特根斯坦单取一件事，它可以如此，也可以不如此，其余一切仍旧。把这句话用在事态上，从一种容许的情形出发，[只改其中一项](../PhilosophyLean/LanguageConstruction.lean#L25)，再对另一项这样做一遍。两个不同事态的成立与不成立就可以[有四种配合](../PhilosophyLean/LanguageConstruction.lean#L8768)。所以单知道一项成立或不成立，都[推不出另一项怎样](../PhilosophyLean/LanguageConstruction.lean#L8785)。这样逐次改变也能给出[有限多项的任意配合](../PhilosophyLean/LanguageConstruction.lean#L8795)，读到 4.27 列举各种真值组合时，还会用到这一点。

在 [2.14–2.1515](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=99>)，图本身就是一个事实。各个要素在图中实际怎样联系，构成它的结构。事物也可以这样联系，这种可能性就是图的摹写形式。维特根斯坦把图比作贴到实在上的一把尺，只有刻线最外端的点接触被量物。接着又把各要素同事物的配属比作触须，图借它们触到实在。按这段话，配属也属于图。保留图中各位置的标记，改变配属，[要核对的事态](../PhilosophyLean/LanguageConstruction.lean#L8918)就可能换了。证明先假定原配属下图与实情相合。改换配属后仍然相合，恰好要求每个位置先后所配到的事态在实际情形中真值相同。

[3.1431](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=102>) 请人把命题记号想成用桌子、椅子和书摆出来。印在纸上时，一句话看去跟一个词没多大分别。现在清点了桌椅和书，还须看它们彼此摆在什么位置。维特根斯坦说，表达命题意义的就是这相互的空间位置。正如 3.141 用乐曲主题作比，若调换两个不同的音而所记的东西[依然如旧](../PhilosophyLean/LanguageConstruction.lean#L9532)，便不能由所记的读出它们的次序。

[3.1432](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>) 把 aRb 的说明改写了一次。说出 aRb 的是「a」同「b」这两个记号处在某种关系中这件事。若 a 对 b 有某种关系，b 对 a 却没有，把两个记号[调换位置](../PhilosophyLean/LanguageConstruction.lean#L85)，句子便由真变假。也可以让两个位置的记号和指派全都不变，改变相应的事态成立与否，[同一幅图](../PhilosophyLean/LanguageConstruction.lean#L77)就有时相合，有时不合。

[2.22–2.225](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=100>) 说，图所表现的是它的意义，图是真是假须把它同实在相比较。[4.024](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=111>) 又说，理解一个命题就是知道它若真，事情怎样。回到笔记中的击剑图，我们已经知道要查 A 和 B 有没有交手。若图中还画出许多项，各项所画的结合都可能，对同一事态的几处表示也都一致，便有一种情形[同整幅图相合](../PhilosophyLean/LanguageConstruction.lean#L8857)。仍按 1.21 让各项可以单独变动，漏查图所说的任何一项，就有[两种情形](../PhilosophyLean/LanguageConstruction.lean#L8876)在查过的各项上完全一样，一种同图相合，一种不合。由此可以逐项指出[判定这幅图所需的事实](../PhilosophyLean/LanguageConstruction.lean#L8899)。

## 对象的形式与命题意义的确定

[2.0121](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=95>) 先以空间中的物、时间中的物作比。正如不能撇开空间来想空间中的物，想一个对象也不能撇开它同其他对象结合的可能。到 [2.013–2.0131](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=96>)，我们能设想一个可能事态的空间空着，[即使没有一项结合成立](../PhilosophyLean/LanguageConstruction.lean#L8678)，这件物仍有能在其中占据的位置。视野里的一块斑点[可以不红](../PhilosophyLean/LanguageConstruction.lean#L1299)，却得有某种颜色。维特根斯坦说，斑点仿佛有颜色空间围着它。音总有音高，触到的东西有硬度。

2.0141 把对象可能怎样出现在事态中称作它的形式。取 aRb 那样有两个位置的结合，先指明每件物作左项、作右项各能用哪些方式。让两项各就其位，有一种相合的方式就能结合。[可有的对象对](../PhilosophyLean/LanguageConstruction.lean#L1260)随之确定。2.0123 说认识一个对象也就知道它一切可能的出现方式，后来不能再发现一种新的可能。关于[先前对可能性的认识](../PhilosophyLean/LanguageConstruction.lean#L8666)，证明用逆否推理，从尚有未知的可能结合推出尚未认识其中的对象。再沿着这一区分来看，后来才发现某个结合果然成立，所增添的可以只是对事实的认识。

[2.022–2.0272](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>) 把想象中的世界和现实放在一起。哪怕相差再远，也得有某种共同的形式。下一句说，这个固定形式由对象构成。依 2.033，把形式读作结构的可能性。仍在只取两个位置的情形里，既然 2.011 要求物能作事态的成分，在[可能的结合](../PhilosophyLean/LanguageConstruction.lean#L8612)中找得到位置的就正好是这些物。于是，两边若有[同样的结合可能](../PhilosophyLean/LanguageConstruction.lean#L8649)，沿用同一批位置来指认对象，就会找到同一批物。至于哪些配置实际有，[哪些性质随配置而来](../PhilosophyLean/LanguageConstruction.lean#L8727)，还容许变动。

3 称事实的逻辑图像为思想。接着 [3.01](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=101>) 说，全部真思想是世界的一幅图。把每一幅图暂限为肯定一项结合，[真图的全体](../PhilosophyLean/LanguageConstruction.lean#L8927)能确定所有实情，就须每一项可能的结合都有这样的图。漏掉哪一项，仍可依 1.21 只改它是否成立，真图一幅都不会增减。说到一切真思想时，原书还给出了复杂得多的表示方法。

[2.0201–2.0212](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=97>) 先谈关于复合物的陈述怎样分析，随后说对象构成世界的实体，因而不能是复合的。2.024 说实体独立于什么事恰巧成立而存立。[罗素在导言中](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=13>) 补出中间一步。每个复合物都预设一个事实，它的成分确实这样相联。若成分间有一项[必需的结合可以落空](../PhilosophyLean/LanguageConstruction.lean#L8704)，这个复合物的存在就不能像[构成实体的对象](../PhilosophyLean/LanguageConstruction.lean#L8715)那样与实情无关。

2.0211 的条件句再进了一步。倘若世界没有实体，一个命题有无意义便会依赖另一个命题是否为真。2.0212 说，这就无从构成世界的图像，无论真图还是假图。依[罗素的读法](../PhilosophyLean/LanguageConstruction.lean#L1329)，暂把一个复合物放到名称直接指称的位置。让组成它的那个事实[不再成立](../PhilosophyLean/LanguageConstruction.lean#L1338)，这个名称便没有了所指。若分析到底，每个名称仍各自带有一项可能落空的条件，给定[两个名称组成的图](../PhilosophyLean/LanguageConstruction.lean#L1355)，只消让其中一项条件落空，就再无从比较这幅图与实情。原文所谓「无论真或假」在这个读法中要求图像先有[可供比较的意义](../PhilosophyLean/LanguageConstruction.lean#L46)，连实情与图不合的时候也是如此。

[3.23–3.24](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>) 说，谈到一个并不存在的复合物，句子只是假的。这里复合物由描述给出，描述本身可对可错。照 2.0201，把一句肯定陈述展开成[关于成分的陈述和完整的描述](../PhilosophyLean/LanguageConstruction.lean#L1369)。写作「q 且 p」，其中 q 描述各成分怎样联在一起。现在 q 假，[合取就假](../PhilosophyLean/LanguageConstruction.lean#L1381)，句中各记号仍各有所指。若否定整个合取，所得为真。若仍断定 q，只把 p 改为非 p，[所得却是假](../PhilosophyLean/LanguageConstruction.lean#L9225)。描述落在否定号以内还是以外，决定了在这里读到哪一个断言。

## 名称、定义和一个命题的完全分析

[3.25–3.261](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>) 说，每个命题有且只有一个完全分析。定义指出一条路。已定义的记号通过用来定义它的记号有所指，到了名称，便再不能依定义分解。到 [3.3442](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=108>)，维特根斯坦又说，一个复合物的记号在分析中并不任意解体，不会因所处的句子结构不同便各自另解。

沿「定义指出的路」来读，先让一个记号在句中由定义式替换。能一路走到末项，须有关于这条路的条件。比如给每种记号标上一个自然数，[每替换一次，所有记号的数值之和都减小](../PhilosophyLean/LanguageConstruction.lean#L9064)，便符合这里所用的良基条件。这时总能[展开到末项](../PhilosophyLean/LanguageConstruction.lean#L6406)，[再没有可用的定义](../PhilosophyLean/LanguageConstruction.lean#L9081)。到这一步仍要照 3.203 给作为名称的记号配上对象，才能保证[各个末项有所指](../PhilosophyLean/LanguageConstruction.lean#L9210)。

同一句有几处都能展开，先选哪里并没有定。若从两处分别动手，再各自展开另一处，所得相同。若从同一处动手而有两个定义式可用，就看这[两种展开能不能继续会合](../PhilosophyLean/LanguageConstruction.lean#L9113)。在良基条件下，每处分开的第一步都能会合，正好足以保证[终式处处唯一](../PhilosophyLean/LanguageConstruction.lean#L9027)。理由是，从第一步所得的两个式子出发，都能经过会合处走到同一个终式。在这两个式子上用归纳，各自可到达的终式就只有这一个。另一方向，从两个第一步各自走到终式，原句的终式既然唯一，至迟也就在这里会合。

这样读 3.25，是把「一个」落实到展开到底所得式子的写法。每个记号都只配一个定义式，是容易满足[会合条件](../PhilosophyLean/LanguageConstruction.lean#L9146)的一种办法。即使容许几个定义式，[分析所得也得相同](../PhilosophyLean/LanguageConstruction.lean#L9164)。把一个记号放在复合式左边，再在另一个复合式里放到右边。先把这个记号单独分析到底，再展开另一边，在两句里都能走通。由终式唯一，换一种次序展开，[这两处也仍给出同一个分析](../PhilosophyLean/LanguageConstruction.lean#L9187)。

## 从记号的用法辨认符号

在 [3.312–3.317](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=104>)，有个表达式保留不动，其余部分变动，便有一类都含这个表达式的句子。作者把这些句子称为句子变项的值。若一开始只许第二项变动，[第一项也放开](../PhilosophyLean/LanguageConstruction.lean#L9277)就可能得到原来那一类以外的句子。维特根斯坦说，把一切凭约定规定所指的记号都变成变项，仍有一类句子，这时它们所对应的是一种逻辑形式、一种原型。

[3.32](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=105>) 把符号中感官所能觉察的部分叫作记号。两个不同的符号可以共有一个书写记号，或共有一个语音记号。读出 [3.323](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=106>) 的 *Grün ist grün*，开头和结尾听到的是[同一个音](../PhilosophyLean/LanguageConstruction.lean#L6443)。译成「格林是绿的」，人名同形容词在译文里用上了两个词。原来要从句中用法认出的分别，译文的字面已经指明了。评科菲时说过的「是」，这里又添了表示存在的用法。3.325 要求一种遵守逻辑句法的记号语言把这些区别写出来。

[5.4733](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=137>) 举「苏格拉底是相同的」为例。*identisch* 用作等号已有规定，放在这里作形容词却还没有给它以所指。[同一记号的这两处用法](../PhilosophyLean/LanguageConstruction.lean#L6456)可逐处考察。即使照原样保留用作等号时的一切规定，形容词处要补上什么，仍待说明。

[3.333](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=107>) 把 F(F(fx)) 中的两个 F 分开写。内层的形式是 φ(fx)，用它作自变量，外层便已有 ψ(φ(fx)) 的形式。两个位置共有的是字母 F，这个字母单独并不指称什么。作者在这段开头说，函数记号已包含自变量的原型，它不能包含自己。若把这种包含写成[在有限的原型外再添一层](../PhilosophyLean/LanguageConstruction.lean#L6485)，添过的层数能从高度上数出来。要让一个函数取自身为自变量，原型便得[等于比它多一层的原型](../PhilosophyLean/LanguageConstruction.lean#L9383)。

末行的改写须看印本。[1922 年德文第 56 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=59>) 先换用 u，再把 F(F(u)) 写作「(∃φ) : F(φu) . φu = Fu」。由等号，可把外层对 φu 的要求[转到 Fu 上](../PhilosophyLean/LanguageConstruction.lean#L9299)。反过来，已有 Fu 满足这要求，还要让某个容许的 φ 在 u 处[取得这个值](../PhilosophyLean/LanguageConstruction.lean#L9311)。若 φ 遍取与内层函数同原型的函数，取内层函数本身就行，另给的候选函数 g 若比内层函数的原型高一层，就[不在这个量化范围之内](../PhilosophyLean/LanguageConstruction.lean#L9330)。这里 g 和上面施于 Fu 的条件分别给出。[1921 年刊页 209–210](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=25>) 的式子中，自变量和函数字母都还有出入，详见[逐字校读](../notes/Tractatus.md)。

维特根斯坦在此说，罗素的悖论就这样解决了。在同一个域中，若有一个条件 R，对任意 x，R 适用于 x 恰在 x 不适用于自身时，[代入 R 自己](../PhilosophyLean/LanguageConstruction.lean#L9375)，就会得到 R 适用于自己恰在 R 不适用于自己时。在这套按原型分层的记法里，代入这一步写不成。[5.251](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=132>) 重提函数不能作自己的自变量，随即说，一项运算的结果却能再作这项运算的基础。[5.254](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>) 举双重否定为例。否定一次，再否定所得的句子，纸上[多了一笔](../PhilosophyLean/LanguageConstruction.lean#L6498)，每一行的真假都回到了原句的值。若否定号也是某个对象的名字，双重否定句倒会比原句多谈到这个对象。这是 [5.43–5.44](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=134>) 的理由。

[3.343–3.3441](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=108>) 还把定义看作从一种语言译到另一种语言的规则。譬如，各种真值运算都可以换用否定和析取来表示。[5.42](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=134>) 特别指出，原来由「非 p 或 q」定义的 p ⊃ q，又能反过来配合否定[定义析取](../PhilosophyLean/LanguageConstruction.lean#L2531)。写「非 p 蕴涵 q」，按前一定义展开，得到「非非 p 或 q」。消去双重否定，正好是「p 或 q」。这些交叉定义使他断定，弗雷格、罗素所用的这几个逻辑记号不算原始记号。

## 新命题的意义和命题之间的推论

[4.011–4.014](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=110>) 先让人看纸上的印刷文字。命题初看不像所说的事，乐谱初看也不像音乐。说到 aRb，我们又很容易感到记号像它所表示的东西。维特根斯坦追究的是，即使像谱中的升降号那样看去不规则，也还在用另一种方式摹画它所表达的东西。唱片、乐思、记谱和声波都有共同的逻辑构造。他还提到童话中的两个少年、两匹马和百合花，说它们在某种意义上是一。

[1921 年刊页 213](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=29>) 的 4.0141 只指向「第 72 号补文」。[1922 年德文第 64 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=67>) 有一整段谈一条通则。音乐家从总谱读出交响曲。从唱片的线纹也能得到交响曲，然后照先前的规则再得到总谱。维特根斯坦在这里把各者的内在相似归给有这样一条规则，又称之为把交响曲投射到音符语言的法则。

能由谱读出交响曲，就要求同一份谱总是[给出同一首交响曲](../PhilosophyLean/LanguageConstruction.lean#L10051)。只就有没有读法来说，满足这要求也就够了。对每份实际给出的谱，从它出现的场合中取一次，配上那一回所记的乐曲即可。原文还给了读的办法。[从刻纹得到总谱](../PhilosophyLean/LanguageConstruction.lean#L10079)时，先读出交响曲，再按指定的投射规则把它写成谱。若这样写成的谱都能读回乐曲，读到的便是刚才从刻纹读出的交响曲。按这一规则写成的两份总谱相同，也就恰好对应于两首乐曲相同。

4.0141 末句还说，这条规则把音符语言译到唱片语言。给定交响曲怎样写成谱、怎样录在唱片上，只要两边都能读回乐曲，就有[从谱通到刻纹的译法](../PhilosophyLean/LanguageConstruction.lean#L9501)。两种记法各依什么算作相同，决定了它们[能否互译](../PhilosophyLean/LanguageConstruction.lean#L9494)。两首不同的交响曲，既已能分别读出，当然不能共用一份谱或一份刻纹。要逐项辨明的只剩记录[同一首交响曲](../PhilosophyLean/LanguageConstruction.lean#L10067)的各个场合，这时刻纹相同须能保证谱相同，反过来也一样。

### 旧的表达式和新的意思

[4.025–4.03](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=112>) 说，把一种语言译成另一种，是翻译句子的成分。德文举词典为例，在名词之后还列了[动词、形容词和连词](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=71>)。对页[英译](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=72>)列的是名词、副词和连词。这样的列举给「用旧的表达式传达新的意思」一层很具体的说明。会译这些成分，就可以动手译从来没见过的一整句。

先照 4.0311，拿两个名称各代表一物。若把两名[逐个译过去](../PhilosophyLean/LanguageConstruction.lean#L70)，各自所指的对象不变，组合的方法也相同，译成的 aRb 仍[说到同一个有序的对象对](../PhilosophyLean/LanguageConstruction.lean#L10115)。从这些基本句再作否定、析取和联合否定，原来同真同假的，在[逐层翻译](../PhilosophyLean/LanguageConstruction.lean#L104)后仍同真同假。连词也要翻译时，就连同[名称和谓词一起译](../PhilosophyLean/LanguageConstruction.lean#L10145)。译出的名字指同一物，谓词在同样的对象上成立，连词给同样的输入配同样的真值，已经足以保证每一句都译得同真同假。

一套译名所及的范围也决定了[译文所能分辨的差别](../PhilosophyLean/LanguageConstruction.lean#L274)。两种情形只要在译名所及的各项上一样，译过去的整句就没有一句会在这里真而在那里假。反过来，译得出的每一句都同值，自然也包括每个译得出的基本句。这给后来 5.6 里「我的语言的界限」的一种读法划出了范围，那里说到的「我」还没有出现在这项计算中。

4.032 用 *ambulo*（我行走）作例子。拉丁文在这里用一个词就说成一句话。保留词干另换词尾，或者保留词尾另换词干，两次都改变了意思。由此可知，[单看词干或词尾都不够](../PhilosophyLean/LanguageConstruction.lean#L10189)。[4.04–4.0411](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=113>) 说，命题和它所表现的事境须有同样多可以分辨的地方。他试了三种全称的写法。给 fx 冠上 Alg.，看不出概括了什么。在 x 上加个下标，又认不清管到哪里。往自变量的位置全填上同一个标志 A，便看不出哪几处原来是同一个变项。

这[第三种区别](../PhilosophyLean/LanguageConstruction.lean#L10204)在代入时起作用。同一变项在各处须[取得同一个值](../PhilosophyLean/LanguageConstruction.lean#L9237)。即使只让变项取真或假，两个位置若属于同一变项，就不能一真一假。若属于两个独立的基本命题，便可以让前一处真而后一处假。于是看前一处蕴涵后一处[是否恒真](../PhilosophyLean/LanguageConstruction.lean#L6512)，就能在这种记法里辨认重复的变项。

### 句子所显示的关系

[4.12–4.121](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=116>) 把说和显示的分别接回摹画的形式。若要把命题同实在共有的逻辑形式也描画出来，就得带着命题站到逻辑之外。4.1211 举 fa 和 ga 为例，a 在两处都出现，已经显示这两个命题说到同一个对象。这里重复的是名称。把 f、g 用在同一对象上所得的两个基本句[仍可一真一假](../PhilosophyLean/LanguageConstruction.lean#L6527)。

[4.123](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=117>) 以两种蓝作比。这一种蓝和那一种蓝原就有一明一暗的关系，维特根斯坦说，无法想象它们不在这种关系里。4.125 说，两种可能事境之间的内在关系，通过描画它们的两个句子间的内在关系表现出来。依这条来读，倘若[两个色调的表示方法](../PhilosophyLean/LanguageConstruction.lean#L2363)在且仅在所指色调一明一暗时按这个次序显示它们，那么在同一表示法内换用另两个分别指这些色调的记号，显示的次序仍相同。把这两个色调一定下来，就没有一项可随事实或真或假的明暗判断了。

在 [4.1272](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=119>)，「有书」可以用来陈述一种事实。给定非空的对象域，随着[哪些是书](../PhilosophyLean/LanguageConstruction.lean#L7122)而有真有假。说「有两个对象，它们……」，「对象」在概念文字里已经由[两个变名](../PhilosophyLean/LanguageConstruction.lean#L7130)表达了。这里的形式化按至少有两个彼此有别的对象满足条件来读。维特根斯坦把「对象」归入形式概念。他称「有一百个对象」为貌似命题。若已经固定可作变项值的整个范围，[这个范围恰有一百项](../PhilosophyLean/LanguageConstruction.lean#L7146)就不能像「有书」那样随着域内事实的变化而变换真假。

### 表上第三行的空格

[4.26–4.31](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=121>) 把世界的完全描述写成给出全部基本命题并指明其中哪些真、哪些假。也可只说哪些真，再说这些就是全部。从而知道[各个真值复合句](../PhilosophyLean/LanguageConstruction.lean#L112)的真假。4.27 先数 n 个事态成立与不成立的各种配合。每多给一个独立的事态，原有每一行都可分出两行，得到[二的 n 次方行](../PhilosophyLean/LanguageConstruction.lean#L2389)。4.42 接着数一个命题对这些行表示相合和不相合的种种方式。[第 92 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=95>)的三张表列出第一次数到的各种配合。

中间的表只取 p、q。按德文用 W 记真，F 记假，从上到下[四行依次为 WW、FW、WF、FF](../PhilosophyLean/LanguageConstruction.lean#L2436)。[4.442](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=97>) 在四行右侧再添一栏，第一、二、四行标 W，第三行空着。依 4.43，[没有标 W](../PhilosophyLean/LanguageConstruction.lean#L1910)就表示不合。第三行 p 真而 q 假，恰是「若 p 则 q」不成立的一行。行序一经固定，末栏就已表达真值条件。把 [WW–W 或 WWFW](../PhilosophyLean/LanguageConstruction.lean#L1888)同 p、q 的次序合写，命题记号为 (WW–W)(p,q) 或 (WWFW)(p,q)。

[5.101](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=127>) 逐项列出了[这十六种写法](../PhilosophyLean/LanguageConstruction.lean#L2048)。第四项正是 WWFW。写成 WFFF 的一项，只有 p、q 同真才真，德文写 q 与 p，英译写 p 与 q，读数相同。沿这张表，[四个位置任填 W 或 F](../PhilosophyLean/LanguageConstruction.lean#L2052)，都可以找到相应的一列，也就能找到在四行上给出这些值的[一个表达式](../PhilosophyLean/LanguageConstruction.lean#L2057)。

从头到尾全是 W 和从头到尾全是 F，便是 [4.46–4.463](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=124>) 所说真值条件的两个极端。知道[「下雨或不下雨」](../PhilosophyLean/LanguageConstruction.lean#L133)，仍不知道天气如何。重言式给现实留下整个逻辑空间，矛盾式连一点余地也不留。4.461 称两者为 *sinnlos*，4.4611 又强调它们并非 *unsinnig*，它们在符号体系中有位置，如同算术中的零。两者都能[列出整张表](../PhilosophyLean/LanguageConstruction.lean#L6673)，能真也能假的命题才会[留下某些行而排除另一些行](../PhilosophyLean/LanguageConstruction.lean#L6714)。

### 前提和结论的真值根据

5.101 末句把使一个命题为真的那些可能情形叫作它的真值根据。[5.11–5.12](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=107>) 从若干命题共有的真值根据说起。凡是使前提都真的行，也都使结论真，这就叫作从那些前提推出这个结论。单取 q 作前提、p 作结论，[q 的每个真值根据也是 p 的真值根据](../PhilosophyLean/Wittgenstein.lean#L42)。5.12 先写 p，再写 q，德文说的是第二句的真值根据都在第一句的真值根据之内。[1921 年第 229 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=45>) 两个序词的先后相反。顺着 5.11 和后文的合取例，这里依 1922 年的次序读。

[5.122](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=109>) 却说，p 的意义包含在 q 的意义里。看 4.463 所说命题留给事实的余地，可以理解这个转向。若把命题的内容写成它所排除的那些行，凡被结论排除的，[前提都已排除](../PhilosophyLean/LanguageConstruction.lean#L156)。两句若[相互推出](../PhilosophyLean/LanguageConstruction.lean#L190)，所留下的和所排除的就都一样。

5.124 说一个命题肯定从它推出的每一句。例子是「p 且 q」肯定 p 也肯定 q。即使合取实际上为假，[仍能由它推出 p](../PhilosophyLean/LanguageConstruction.lean#L10177)，因为凡合取为真的地方 p 必定真。5.1241 接着说，若没有一个有意义的句子同时肯定两句，这两句便相对立。暂以有真有假读这里的「有意义」。设 p 有真有假，只要 p、q 还能同真，[合取](../PhilosophyLean/LanguageConstruction.lean#L125)就有了一个真例。另取 p 的假例，合取便也有了假例。反过来，若有这样一句[同时肯定两者](../PhilosophyLean/LanguageConstruction.lean#L2077)，取它的一个真例就找到两者的共同根据。

[5.1311](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>) 写出从「p 或 q」和「非 p」[推出 q](../PhilosophyLean/Wittgenstein.lean#L66)的过程。原来的记法把两个前提的关系遮住了。让 p∣q 表示「既非 p 也非 q」，第一个前提便是 [(p∣q)∣(p∣q)](../PhilosophyLean/Wittgenstein.lean#L52)，第二个是 [p∣p](../PhilosophyLean/Wittgenstein.lean#L59)。第二个前提要求 p 假。照此读第一个前提，两个 p∣q 都取非 q 的值，外面再否定一次，得到 q 的值。[两前提的共同根据](../PhilosophyLean/Wittgenstein.lean#L96)就从它们的写法显了出来。5.131 说，句子一经给出，关系已经在了。把两个前提合成一个合取句，再把推论写成[一个恒真的蕴涵式](../PhilosophyLean/LanguageConstruction.lean#L376)，也能把这个关系显给人看。

## 真值根据的重合与概率

[5.15–5.152](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=130>) 把刚才的包含关系放到一张表上数。命题 r 给 s 的概率，分母是 r 为真的行数，分子是 r 和 s 同真的行数。以「p 或 q」为 r，以 p 为 s。r 给 s 的概率是三分之二。[倒过来](../PhilosophyLean/LanguageConstruction.lean#L2092)，两行 p 真，正好这两行又都让「p 或 q」为真，p 给「p 或 q」的概率便是一。

凡 r 能推出 s，[两次计数](../PhilosophyLean/LanguageConstruction.lean#L201)就都得同一个数。只要 r 有一行真，所得概率就是一。5.152 所谓推论的确定性是概率的一种极限情形，可以这样读。若 r 是矛盾式，两数仍相等，分母已经成了零。现在取[两个独立的基本命题](../PhilosophyLean/LanguageConstruction.lean#L222)。四行中第一项真有两行，两项同真一行，得二分之一。5.152 关于这个比值的论断，在几次印刷中先后改了两处。

[1921 年第 231 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=47>) 把独立的命题说成「没有共同的真值根据」（*Wahrheitsgründe*）。照 5.15 的用法，这两个命题没有一行同真，分子为零。[1922 年第 110 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=113>) 改作「没有共同的真值自项」（*Wahrheitsargumente*）。两句用到的基本命题各不相同，仍能同真。下一句还说独立的命题相互给予二分之一的概率，两个基本命题只在括号里作例。

试把 1922 年的两句话连着用。[给定 p，求「q 或 r」](../PhilosophyLean/LanguageConstruction.lean#L246)，三项都是不同的基本命题。p 真的四行里，只有 q、r 都假那一行不满足所求，所得是四分之三。第 3030 条证明核对了这里的两个计数。沿用这张表倒过来算，以「q 或 r」为条件，余下六行，正有三行 p 真，所得才是二分之一。两边的取值逐一配全，条件有真行，每个留下的条件取值都会配上所求一方的整张表，便保留了所求一方原有的比例。

[1933 年德文](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=114>)和[对页英文](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=115>)都把第二句的主语改成了「两个基本命题」。沿用前句的独立条件，这两项各有一半的行取真。刚才的析取例便落在改后句子的范围之外。

[三版逐字核读与证明](../notes/Tractatus.md)还接着读 5.154 的抽球。罐里只有黑球和白球，数量相同，每次抽完放回。说抽到黑白的机会相同，作者要看一切已知条件，包括假定的自然规律，怎样支持两种结果。我们的演算让每种情形都能配上一个反色的等权情形。不断抽取时两色的实际次数会怎样接近，5.154 明说要靠试验来查。

## 用记号的重复与区别表示同一和差异

[5.53–5.5303](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=84>) 提议以同一个记号表示同一个对象，以不同记号表示不同对象。5.5301 举「凡满足 f 的都是 a」为例。若把同一理解成某种关系，想补一句「只有 a 对 a 有这种关系」，就又要用到原拟解释的等号。紧接着，维特根斯坦明说他不满意罗素对等号的定义。按他的理解，那样就无法说出两个对象具有一切相同的性质。这句话即便从未说对，也有意义。

[罗素和怀特海](Russell.md)在[《数学原理》第一卷第 176 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_176>)下的定义有一个方向。凡 a 满足的谓词性函数，b 也满足，就称 a 与 b 同一。不同阶的函数不能由这里的同一个约束变项统摄，定义特地限于谓词性函数（*predicative functions*）。[第 177 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_177>)证明 ✸13·101 时再用可化归公理，为更高阶的性质找到外延相同的谓词性函数，藉此把从 a 到 b 的传递推到那些性质上。

[shared](arguments/Wittgenstein.lean#L366) 把这两步分开。「一切性质都共同具有」只取定义中的范围，已足以得到从 a 到 b 和从 b 到 a 两个方向的传递。若要说的是两个不同对象，用刚才定义的同一号加否定表示相异，就已经否定了前一方向的传递。在这个读法中，看得出维特根斯坦的例句在这一写法里会遇到什么困难。他还特地加了一句，即使这句话从来没有说对过，也有意义。能否说出有意义的话，是他批评定义的着眼处。演算只展开了哪些条件能一同成立。

[5.531–5.5321](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=85>) 给出改写的细节。关系的两处若要填同一个对象，就重复写 a，得到 f(a,a)。写成 f(a,b) 已经表示两处是不同对象。转到存在量词，罗素的「有 x 和 y 使 f(x,y)」容许两个位置取同一值。照新写法就得说，有两个不同的对象满足这个关系，或有一个对象同自身满足这个关系。[diagonal](arguments/Wittgenstein.lean#L315) 把这两种取值分开写。[onePlace](arguments/Wittgenstein.lean#L326) 再看其中的后一项。原来的「有 x 和 y 使 f(x,y)，且 x 等于 y」，把同一取值在式中写两次，正是「有 x 使 f(x,x)」。当找不到互异的一对而原存在句仍成立时，靠的全是这个分句。这里用 Lean 的等号与不等号交代新记法中变项的取值约定。

5.5321 又回到「凡满足 f 的都是 a」。[1921 年初刊第 242 页](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=58>) 的铅字直接写 fa，再排除两个不同的对象都满足 f。这样写，倘若没有什么满足 f，原句为真，fa 却为假。这一页可见删改和另写在行下的公式。[1922 年第 140 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=143>) 把 fa 改放在条件句里。若有对象满足 f，a 就满足 f。这一点和没有两个不同的满足者合在一起，[无论有无满足者](arguments/Wittgenstein.lean#L341)都与原句相当。紧接着的「恰好一个对象满足 f」则把[至少有一个](arguments/Wittgenstein.lean#L351)写成独立的断言。5.533 由这些改写断定，等号并非概念文字的必要组成部分。

### 「p 蕴涵 p」在罗素的式中

[5.5351](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=143>) 点出罗素《数学的原则》里的用法。罗素在 [§§14](<https://people.umass.edu/klement/pom/pom.html#sec14>)、[16](<https://people.umass.edu/klement/pom/pom.html#sec16>) 以「p 蕴涵 p」说明「p 是命题」。填进「苏格拉底是人」合乎这个条件，填进自变量还空着的「x 是人」就不合。到 [§41](<https://people.umass.edu/klement/pom/pom.html#page37>) 举了一个需要这项前提的例子。要同时断言一类 k 中的全部命题，他想写「对于一切 x，『x 属于 k』蕴涵 x」。若容许 x 也取命题以外的东西，罗素说，这时那句蕴涵就假了。只有命题才是能被蕴涵的。他便在这句蕴涵前再添一项，改成「对一切 x，若 x 蕴涵 x，则『x 属于 k』蕴涵 x」。

罗素随即说明，外面那个蕴涵是形式蕴涵，里面两个从属的蕴涵是实质蕴涵。x 取的若非命题，[两个从属的蕴涵都成了假命题](../PhilosophyLean/LanguageConstruction.lean#L2771)，外层条件就得到满足。x 取的是命题，前件真，凡属于 k 的 x 都得真。因此 k 中恰好每一句都得到了断言。维特根斯坦针对的正是第一种取值。在他看来，放进去的若非命题，「x 蕴涵 x」本身就[说不成一句有真假的话](../PhilosophyLean/LanguageConstruction.lean#L2755)。原来要保护的那句话也一样。能放在这个位置的记号须具有什么形式，早已见于该处的用法。

### 两件事实怎样相配

[5.54–5.5422](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=145>) 回到命题的一般形式。一个命题出现在另一个命题中，只作真值运算的基础。「A 相信 p」「A 想 p」「A 说 p」看上去都是例外，p 仿佛同一个对象 A 发生关系。维特根斯坦给这几句写出共同形式「‘p’说 p」。前一个 p 加了引号。要说明两件事实的配属，得说到它们各自的对象怎样相配。

把它同 3.1432 连起来读。记号处于某种关系之中，所说的是对象那样相联。沿各记号的指派[读出对象的配置](../PhilosophyLean/LanguageConstruction.lean#L2803)，只要每处都有所指，便能逐一读出，而这个配置是否实际有，仍须另查。5.5422 要求，说明「A 判断 p」的句形须能显示，根本说不成话的东西无从拿来判断。他认为[罗素](Russell.md)的判断论没有满足这一点。

[5.5423](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=144>) 随即谈知觉一个复合物。先看立方体线图上标 a 的那些角，目光在 b 处只一掠，a 面就显在前面。反过来看，b 面便显在前面。[逐点对调前后](../PhilosophyLean/LanguageConstruction.lean#L2836)，各角在深度上的位置都变了，沿棱相接的仍是原来那些角。他把两次看见的称为「两个不同的事实」。知觉复合物就是知觉它的成分彼此这样相联。说这或许还能解释一图两见，原文把表示推测的 *wohl* 用在这后一层解释上。

[5.55–5.557](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=144>) 谈到基本命题里名称的数目。维特根斯坦举有二十七个位置的关系记号为例。若这二十七处须以所指各不相同的名称来填，[每一处都得有相应的对象和名称可用](../PhilosophyLean/LanguageConstruction.lean#L2844)。[5.5541](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=145>) 说，应当能先天地指出自己会不会遇到非用这个记号不可的情形。5.5542 接着问，我们究竟可以这样问吗？能不能列出一种记号形式，却不知道是否可能有东西同它相应？他认为逻辑上要紧的是我们据以造出各种符号的体系。至于有哪些基本命题，则由逻辑的应用来定。

## 「我所遇到的世界」与主体的界限

[1915 年 5 月 23 日的笔记](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=84>)里，「我的语言的界限意味着我的世界的界限」后面紧跟着一条关于世界灵魂的笔记。他说只有一个世界灵魂，特别称它作我的灵魂，也只能以此把握他所称的他人的灵魂。他接着写道，前一条札记给了他一把钥匙，可以用来判定唯我论在多大程度上为真。

成书的 [5.6–5.61](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=146>) 仍从我的语言和世界的界限说起。[5.62–5.631](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=153>) 再谈唯我论时，紧接在「钥匙」前面的却是逻辑充满世界、不能越过界限再从另一边审视它的论述。原来写世界灵魂的那一行没有随之移入。现在他说唯我论所意指的完全正确，只是说不出来，而是显示出来。世界是我的世界，显示在我所懂的语言的界限意味着我的世界的界限。

若把这里的界限暂从词汇所及的范围来读，用这一套词汇造出的真值函数所能分辨的差别，全由基本表达式所能分辨的差别决定，见 [limitsOfVocabulary](../PhilosophyLean/LanguageConstruction.lean#L274)。少了一个基本位置，即使其他位置都能表达，只变动[没有说到的那一点](../PhilosophyLean/LanguageConstruction.lean#L2860)，所有这些句子仍旧同真同假。这样考察词汇时，我们还立足在一个两种情形都已列入的逻辑空间之中。5.61 所说的逻辑自身的界限，我们却无从这样跨过去看。

5.62 在「语言」后特加了括号。德文写 *der Sprache, die allein ich verstehe*。[1922 年英译](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=154>)作 *the language which only I understand*，[1933 年重印](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=155>)作 *the language which I understand*，同页对面的[德文](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=154>)还保留 *allein*。读前一译法会听出「只有我懂」，后一译法只明说「我懂」。若译成「我只懂这一种语言」，排除的范围就从别的理解者移到别的语言。[三种读法](../notes/Tractatus.md)逐一写出「只」的不同位置。

那则笔记早已设想写一本《我遇到了怎样一个世界》。到 5.631，书名变成《我所遇到的世界》。我的身体可以记进去，肢体中哪些受意志支配、哪些不受支配也可以记进去。维特根斯坦起初说这是一种把主体分离出来的办法，随即改口，说这样可以表明，在一种重要的意义上，主体根本没有。惟独它无从在这本书中谈到。5.632 称主体为世界的一条界限。

[5.633–5.641](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=147>) 把眼与视野作比。5.6331 画了一只眼睛，安在视野轮廓收尖的地方。图前的一行说视野并不长成这样。[1916 年 10 月 20 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=145>) 的札记曾说，我的视觉空间纵横有别，我总在其中一定的一点，因而仿佛有个形状。即便这样，我仍看不见主体。书中再从可见的事物都容许另样，走到严格贯彻的唯我论同纯粹实在论相合。唯我论的我缩成无广延的点，留下与之相配的实在。[9 月 2 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=138>) 的笔记也把这几句同「我要报告我所遇到的世界」写在一处。到 5.641，哲学中谈这个「我」的意义，是借世界是我的世界来谈它的界限。

关于意愿的主体，笔记里还留着一段变化。[8 月 5 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=135>)他肯定有意愿的主体，称「我」为伦理的承担者。[11 月 19 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=150>)却追问假定这样一个主体有什么根据，「我的世界」是否已经足够使之个别化。6.423 再谈意志时，也要区分作为伦理承担者的意志和作为现象的意志。

## 反复运算与命题的一般形式

[4.5](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=126>) 要求用一种描述给出命题最一般的形式。每种可能的意义都能用符合描述的符号表达。反过来，名称的指称选得适当，符合描述的每个符号也都能表达意义。维特根斯坦把这种形式写作「事情是如此这般」(*Es verhält sich so und so*)。到 [6–6.001](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=155>)，纸上有了一个式子「[p̄, ξ̄, N(ξ̄)]」。从基本命题出发，接连对一批批命题施行 N，就能得到每个命题。

[5.501](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=138>) 先解释括号中的横线。ξ 可以取 P、Q、R 三个值，ξ 上面加一横，便在括号里代表这三个值的全体。给出这些值，可以逐项列举，可以给出函数 fx 让 x 取遍一切值，还可以写出一个法则，由它造出一整个形式系列的句子。5.502 说明 N 否定的是这一切值。5.51 举一项和两项为例，所得分别是「非 p」和「既非 p 也非 q」。[只要取值范围相同](../PhilosophyLean/LanguageConstruction.lean#L2596)，无论先前怎样给出，这些值的联合否定就相同。

### 由首项和运算规定一个系列

[4.1252](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=85>) 的系列以 aRb 为首项。第二项经一个中项从 a 到 b，第三项经两个中项，要写成 aRx、xRy、yRb。[1922 年对页英文](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=86>) 中间却印作 aRy。若 x、y 可以同值，让两者都指第二项中的那个中项，便能使这一处英文本的第三式成立。反过来，光看 aRy 和 yRb，也就看出仍有一条经一个中项的路。这两个式子[说的便是同一件事](../notes/entries/10-Wittgenstein.md#2999)。同版英文在 [4.1273](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=90>) 重举此例时，已经排成 xRy，[1933 年英文](<https://archive.org/download/in.ernet.dli.2015.218466/2015.218466.Tractatus-Logico_text.pdf#page=87>) 在两处也都用 xRy。

若 R 是从一个自然数到紧接着的下一个数，德文第三式能从零[经一和二到三](../PhilosophyLean/LanguageConstruction.lean#L1877)。按 aRy 的印法，x 和 y 都得是一，最后只能到二。倘再依 5.532，要求两变项取不同的值，连[这两个中间位置都填不满](../PhilosophyLean/LanguageConstruction.lean#L1929)。而按 xRy 的印法，从零到三仍走得通。

维特根斯坦说，只要 b 同 a 有这一列关系中的一种，就称 b 是 a 的后继。这种说法已经略去了从 a 到 b 所走的步数。若有一条路上两次经过同一处，就能把两次之间的那段路[略去](../PhilosophyLean/LanguageConstruction.lean#L1966)。要求中间项互异，甚至再要求它们[也都异于两端](../PhilosophyLean/LanguageConstruction.lean#L2125)，在至少走一步的条件下，都不会改变谁是谁的后继。若仍要保留第三式的步数，遇到 x、y 同值，就该把[中间的 xRx](../PhilosophyLean/LanguageConstruction.lean#L1996) 写进去。

4.1273 说，要表达这个一般项，须用变项。给出首项，再给出从前一个句子产生后一个句子的运算的一般形式，就规定了它。按这种办法，每次再续一步，把整列各项合起来所得的关系包含 R，又可以把[两段接续起来](../PhilosophyLean/LanguageConstruction.lean#L1837)。因此它是[包含 R 的最小传递关系](../PhilosophyLean/LanguageConstruction.lean#L1849)。读 6.031 谈数学中的一般性时，还会遇到从首项按法则一路产生各项的办法。

### 函数的一切值

[5.52–5.521](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=140>) 让 ξ 取遍 fx 的值。对这些值施行 N，所得为「[没有任何 x 满足 f](../PhilosophyLean/LanguageConstruction.lean#L257)」。若先把每个值都否定，再施行 N，就成了「[每个 x 都满足 f](../PhilosophyLean/LanguageConstruction.lean#L2554)」。维特根斯坦说他把「一切」这个概念同真值函数分开。给出哪一批句子是一件事，指定它们怎样一起决定真值又是一件事。

[5.525](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=141>) 说，把「有 x 满足 f」照罗素的办法说成「fx 是可能的」不对。接着他把一个事境的确定、可能和不可能分别联系到表达式本身是重言式、有意义的句子或矛盾式。设 fx 给出一批基本命题，每一个都可真可假。[逐个看的这种可能](../PhilosophyLean/LanguageConstruction.lean#L2678)在整张表上看得出来。至于有无满足者，在表上这一行或许有，换一行却可以一个也没有。

这条没有注明罗素的出处。可同[《数理哲学导论》第十五章第 165 页](<https://archive.org/download/cu31924001598188/cu31924001598188.pdf#page=175>) 对读。罗素从袋中抽出一个球 x，只知道它是袋中的一个球。「x 是白的」若对袋中有些球为真，他就说是可能的。这里的 *sometimes true* 看的是 x 在这一袋球中取值时有没有一个真例。对照刚才的表，一边在给定的情形下取遍 x，一边看一个给定的句子在各种情形下能怎样。两处用「可能」时变动的东西不同。

### 接连施行 N

[5.3、5.31](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>) 承接 5.251 所说的运算可以再作用于自己的结果。真值运算的结果还可以继续用作运算的基础。还用表上的 WWFW，在 p、q 两处填上已经算出的句子，[只有前者真后者假](../PhilosophyLean/LanguageConstruction.lean#L2511)才使所得句为假。在各处先代入再算，和[先算出各处的值再代入](../PhilosophyLean/LanguageConstruction.lean#L2491)，合成的真值函数相同。

只用二元 N 时，可把已有的有限式[逐一改写成树](../PhilosophyLean/LanguageConstruction.lean#L300)。要否定一句，就把它放进两个位置。析取的写法已见于 5.1311。还可以[从任一张给定的真值表造出式子](../PhilosophyLean/LanguageConstruction.lean#L322)。任选一个字母，把它取真和取假时的两张小表分别写成式子，再让这个字母的真值决定采用哪一式。原子可判等，能列出穷尽它们的有限表，又有一个原子可用时，这样造出的式子[能写成二元 N 的树](../PhilosophyLean/LanguageConstruction.lean#L345)。依 6.01，从现成的一批命题产生另一句，便把那些句子的树[接到各个末端](../PhilosophyLean/LanguageConstruction.lean#L3087)。

5.501 还让我们用法则给出整列。对同一句依次施加零次、两次、四次乃至任意偶数次否定。[整列](../PhilosophyLean/LanguageConstruction.lean#L2611)中每一项都和原句同值，联合否定它们只须否定原句一次。现在取一列以自然数编号的独立的基本命题，逐项否定，再联合否定所有这些否定句。所得要求全部基本命题都真。[任何有限树](../PhilosophyLean/LanguageConstruction.lean#L2620)都会漏掉一些项。把没用到的一项由真改成假，其余全真，联合否定便由真变假，那棵树的值却没有变。

[有限表示的确切条件](Construction.lean#L73) 将两例接起来。在有一个原子可用的模型里，恰当的条件是能预先给出一份有限清单，任意两次赋值只要在清单上相同，整族的联合否定就同真同假。一个方向看树上用了哪些字母，另一个方向把清单以外的值暂时固定，[再对清单制表](Construction.lean#L54)，证明换掉清单外的值不会影响这张表。证明用了经典逻辑来取得每行的真值。有限性在这里限制的是我们选来表示运算结果的树。原文给 N 指定取值时仍可用一条法则给出全列。

## 数是运算的指数

[6.02–6.03](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=148>) 说，「这样我们就来到了数」。首项 x 写成施行零次运算的结果，再施行一次，给原来的指数加一。[第 154 页](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=157>) 连写了加三个一的情形。沿着这两条规则，就把[每一步该写什么](../PhilosophyLean/LanguageConstruction.lean#L3178)都定下来了。6.021 说数是运算的指数，6.022 称可变的数为数概念，6.03 以零作首项、添一作运算，写出「[0, ξ, ξ + 1]」。

从 p 起，每次把上一项同时填入二元 N 的两处。纸上每写出下一项，原有的 N 就[变成两份，外面再添一个](../PhilosophyLean/LanguageConstruction.lean#L3103)。照真值表看，每隔两步却已[回到原值](../PhilosophyLean/LanguageConstruction.lean#L3114)。在这列写出的式子上还能[认出做过多少次](../PhilosophyLean/LanguageConstruction.lean#L3160)。若只看运算结果，要由两个结果相同认定指数相同，就要使首项在列中没有前项，并且从[后继相同能认出前一项相同](../PhilosophyLean/LanguageConstruction.lean#L3136)。真值的翻转已不合第一条。

6.031 随即说，数学里根本用不上类论，又说这和数学所需的一般性并非偶然的一般性有关。沿前文的形式系列可以读出其中一步。若用类来划定系列的范围，一项须属于每一个含有首项、又对运算封闭的类。首项属于这样的类，往后多少步也都不出这个类。反过来，[从首项施行有限次运算能得到的那些项](../PhilosophyLean/LanguageConstruction.lean#L2444)本身就组成一个这样的类。

这样取遍这一列各项，就能改写成[让指数取遍自然数](../PhilosophyLean/LanguageConstruction.lean#L6776)。如果所得项相同还保证指数相同，连等号也能[直接按指数来读](../PhilosophyLean/LanguageConstruction.lean#L6806)。例如在[零起添一的数列](../PhilosophyLean/LanguageConstruction.lean#L6821)上是这样，在刚才逐次重写两份的[式子系列](../PhilosophyLean/LanguageConstruction.lean#L6834)上也是这样。这里从一类具体写法中消去了用封闭类限定范围的条件。

## 从符号认出重言式

[6.1–6.113](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=149>) 说，逻辑命题都是重言式，单看符号就能认出它们为真。6.1201 把 p 和非 p 合起来再否定，所得必真，这显示它们互相矛盾。又把「p 蕴涵 q」和 p 合取，用这个合取作前件、q 作后件，[整个蕴涵式是重言式](../PhilosophyLean/LanguageConstruction.lean#L3329)，这显示从两前提能推出 q。6.1202 补了一句，矛盾式也能有同样的用处。例如[把前提同结论的否定合取](../PhilosophyLean/LanguageConstruction.lean#L3315)，看它是否处处为假。

[6.1203](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=161>) 对没有一般性记号的情形，画图给出一种认重言式的办法。在 p、q 各自的两端放 W 和 F，画弧把两两搭配的情形连出来，再由线段指向整句的真和假。[1921 年刊页 250](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=66>) 第一张已接好外线的图，唯有左 W、右 F 的那条弧接到外端 W，读成「p 且非 q」。1922 年这一处外端改作 F，其余三条弧都通往 W，读成「p 蕴涵 q」。两处的解说也随之不同。

[末图](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=163>) 左边的字母是 q，右边才是 p。沿线先取非 q，再和 p 合取，末了否定全体，即 ¬(¬q ∧ p)。图上的文字写 ¬(p ∧ ¬q)，两种次序逐行读出来都是 WWFW。现在[依书把 q 换成 p](../PhilosophyLean/LanguageConstruction.lean#L3351)，两个位置只能同取 W 或同取 F。整式两次都读 W。那些外面接到 F 的线，内端的取值已经不能同时出现了。

这里用到的是同一个字母在不同位置上重复。若两种写法规定了[同样的重复位置](../PhilosophyLean/LanguageConstruction.lean#L6557)，把每个不同字母配成独立的基本命题，那么用一套写法能认出的重言式，另一套也全能认出。6.124 说，逻辑命题预设名称有所指、基本命题有意义，它们就在这里同世界相接。即便式样处处有效，要读出[一个有解释的重言式](../PhilosophyLean/LanguageConstruction.lean#L6586)，仍须给它用到的每个字母都配上基本命题。

[6.1222–6.1232](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=152>) 又从这种真看经验能证实什么。沿用 5.15 的计数法，凡已有经验留下的行，重言式一行也不排除。再拿一项经验来缩小范围，[保留下来的行](../PhilosophyLean/LanguageConstruction.lean#L3305)也仍是它的真值根据。两次都有行留下时，两次给它的概率都已是一。若说「人都有一死」，即使对每个人都说对了，还可以设想[有一人不死](../PhilosophyLean/LanguageConstruction.lean#L3364)。维特根斯坦用这个例子说明他所说的偶然的普遍性。

### 证明的过程

[6.126–6.1271](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=153>) 把辨认一个复杂的重言式写成演算。从一些逻辑命题开始，施行一定的运算，每次都[从重言式得到重言式](../PhilosophyLean/LanguageConstruction.lean#L3383)。起点自身得先显出它们是重言式。也可以沿上面的图法，在式子用到的每个字母处分出真、假两枝，把每一路算到底。[所有分枝都得真](../PhilosophyLean/LanguageConstruction.lean#L6900)，同列出表来每一行都真，给出的是同一个判定。

6.1263 特别区分从别的命题证明有意义的一句，同在逻辑中作证明。由「p 蕴涵 q」和 p 可证 q，若 q 可真可假，[撤去一切前提便证不得 q](../PhilosophyLean/LanguageConstruction.lean#L6969)。但若把从这两个前提到 q 的推论写成一个蕴涵式，那个式子自己的表就足以构成证明。沿这种做法，准许取用前提、合并和拆开合取、肯定前件，以及用分枝去认重言式，便能把[有限前提的一切逻辑后果](../PhilosophyLean/LanguageConstruction.lean#L6950)都写进证明。把几条基本律合取成一条，从[这一条](../PhilosophyLean/LanguageConstruction.lean#L6962)就能证明原来那几条所能证明的一切。最后这一步是 6.1271 用弗雷格的基本律举的例子。

## 从等号的一边换到另一边

[6.2–6.211](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=155>) 称数学为逻辑的方法。数学的命题是等式，是貌似命题的东西。用到它们的时候，我们从数学以外的一句话推到另一个同样在数学以外的句子。6.23 说等号两边的表达式可以互相替换。6.24 又说，数学得到新等式的方法正是以已有的等式为据，拿一些表达式替换另一些。

[6.241](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=175>) 要证 2 × 2 = 4。先按定义，把做二乘二次写成[将做两次这个运算再做两次](../PhilosophyLean/LanguageConstruction.lean#L368)。将外面的二写成一加一，展开成两段，每段做两次。再把每一段的二展开成一加一，便可接写成四个一，最后写成[做四次](../PhilosophyLean/LanguageConstruction.lean#L3492)。先前 6.231 已经说过，把四个一看成[两对](../PhilosophyLean/LanguageConstruction.lean#L7070)，是那个式子自身的一种性质。

把这些步骤里的接写、重复和替换写成等式规则，[每一步都保留两边的指数](../PhilosophyLean/LanguageConstruction.lean#L6999)。另外，每个式子都能[按指数展开](../PhilosophyLean/LanguageConstruction.lean#L7034)，写成连着做了多少次。指数相同，两个展开式便能一字不错地接上。这就从另一方向说明了[由计算得出等式](../PhilosophyLean/LanguageConstruction.lean#L7049)的办法。把一边换成另一边，结果所具有的性质也不变，因而能[从一个有关事实的陈述走到另一个](../PhilosophyLean/LanguageConstruction.lean#L3484)。

6.231 还并列了一例，肯定可以看作双重否定。若专取真值的翻转作运算，做零次和两次，[接写和重复以后](../PhilosophyLean/LanguageConstruction.lean#L3505)给出的真值仍没有分别。若等式要对任意自然数上的一元运算都能用，就可取自然数后继，从零起逐次添一来读出两边的指数。这时能[处处相互替换](../PhilosophyLean/LanguageConstruction.lean#L3470)恰好要求指数相同。反过来用相同指数保证结果相同，依靠的是把 run 化成指定次数的迭代，这一步对任意类型上的一元运算都适用。

## 力学给予世界描述的形式

[6.3–6.34](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=157>) 从逻辑所研究的一切合规律性说起。6.31 称归纳律为有意义的命题，依 4.46–4.463，就有[它不成立的情形](../PhilosophyLean/LanguageConstruction.lean#L4305)。6.32 又称因果律为一种律的形式。维特根斯坦举最小作用量为例。在知道这条律确切怎样说以前，已经想到要有一条这样的律。写出「作用量最小」，还得有相比较的[路径和各条路径的作用量](../PhilosophyLean/LanguageConstruction.lean#L4318)。同样，6.33 说先天地知道的是一种逻辑形式的可能性。取「某个量守恒」为例，若能在两个不同时刻任意配上两个状态，且这个量在两状态中的值可以不同，[要求它在各时刻相等](../PhilosophyLean/LanguageConstruction.lean#L4338)，就已经对物理过程作了限制。

[6.341–6.342](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=157>) 说牛顿力学使世界描述有统一的形式。白底上散着不规则的黑斑。用方格网盖住，每格写明黑或白。网取得够细，描述便能任意接近这幅图。也可用三角网或六角网。有时粗一点的三角网还能比更细的方格网描写得精确，有时恰好倒过来。什么图都可以盖网，这还没有说出眼前这幅图的特点。若说这一张网取这样粗细，恰能把它描写完全，就已说到这幅图了。

逐格只涂一种颜色，能把图[处处画准](../PhilosophyLean/LanguageConstruction.lean#L394)，恰须原图在每一格内都只有一色。为细看 6.341 说的接近，这里把一个正方形沿横纵两轴各平分，再把各个小方形这样分下去。模型用左闭右开的区间取坐标，二进制展开不取末尾无穷多个 1 的写法，使边界上的点在每层都只归入一格。选定其中一层，准许同一种颜色的点在本格以内错开。原来一色的格子照旧涂满。原来黑白都有的，各用一半涂黑，一半涂白。这样只要用到下一层的方格，就能做到[原图里有黑点的格子摹图也有黑点，反过来也一样](../PhilosophyLean/LanguageConstruction.lean#L4451)，白点亦然。哪一处只要在某层已落进一格纯色之中，往后取再细的精度，[这一点都画得准](../PhilosophyLean/LanguageConstruction.lean#L4530)。

沿对角线把正方形分成两个三角形，一黑一白，对角线归给上方。两格三角网已够。换用方格，每层都可按前面的办法逼近，原点所在的格子里却[总有黑白两色](../PhilosophyLean/LanguageConstruction.lean#L4484)。若把右半面涂黑、左半面涂白，照原来的两格三角网反倒画不准，[分过一次的方格](../PhilosophyLean/LanguageConstruction.lean#L4392)就够了。这是为原书的比喻选的两幅图。用方格能任意逼近，在这套约定下是[网所具的性质](../PhilosophyLean/LanguageConstruction.lean#L4542)。给定一层能否画准，[随图而异](../PhilosophyLean/LanguageConstruction.lean#L4551)。

[6.343–6.35](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=158>) 又把这层关系说回力学。力学给定一批公理和从公理构造句子的办法，试图依一个计划构造描述世界所需的一切真命题。物理的律通过整套逻辑工具谈的仍是世界中的对象。即便说的是[任意物质点](../PhilosophyLean/LanguageConstruction.lean#L4507)，只要有[一处不合](../PhilosophyLean/LanguageConstruction.lean#L4520)，普遍命题的真假就会受影响。至于几何，只从网的性质还说不出图上斑点实际的形状和位置。

## 四维空间里的手套

[6.3611](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=159>) 说，描述一个过程的时间进程，要把它同另一个过程相比，例如同计时器的走动相比。若单从读数来写[事件的先后](../PhilosophyLean/LanguageConstruction.lean#L4560)，那么把两个事件各换成读数相同的事件，先后判断须能保持。反过来，只要这个条件成立，把有先后关系的事件所给的读数对收在一起，就能用它们描述先后。

原文说到空间，接着引了一种说法。两个事件互相排斥，既无原因使其中一件比另一件更该发生，两件便都不可能发生。维特根斯坦把这说法转到描述的条件上。要能[单独描述其中一件](../PhilosophyLean/LanguageConstruction.lean#L4577)，须有某种不对称。有了这种不对称，便可以把它看作一件发生而另一件没有发生的原因。

[6.36111](<https://archive.org/download/in.ernet.dli.2015.221720/2015.221720.Tractatus-Logico_text.pdf#page=181>) 随即点出康德的左右手，把图简化到一条直线。a 左边是小圈，右边是叉。b 从左到右先是叉，再是小圈。两段等长。若把它们当作没有标志的两段，平移便可重合。把小圈移到小圈，另一个标志却还隔在相反一边。容许到平面里转半周，就能把两处标志一同对上。[这一转法](../PhilosophyLean/LanguageConstruction.lean#L4601)写成两个四分之一转再平移。

维特根斯坦接着说，要是能在四维空间把右手套翻过来，就能把它戴到左手上。[glove](arguments/Wittgenstein.lean#L667) 给这句写出一种转法。给三维空间的整点添一个初值为零的第四坐标。在第三、第四坐标构成的平面里转四分之一周，(x,y,z,0) 就到了 (x,y,0,z)。若 z 非零，这一步已离开原空间。再转四分之一周，每一点都回到原空间，成了 (x,y,−z,0)。两次转动各自保持所有整点间的距离平方。回到原空间时只翻转了一个坐标，得到的正是镜像。

[康德《导论》§13](<https://www.korpora.org/Kant/aa04/286.html>) 说双手不能围在同一边界内，括号里写 *sie können nicht congruiren*。[维特根斯坦](<https://pure.mpg.de/rest/items/item_2407573_3/component/file_2563973/content#page=75>)则在承认不能重叠的同时写 *vollkommen kongruent*。把两个用例都译成「全等」，很容易略去各自用这词时所指的操作。康德那句话着眼于能否把一物换到另一物的位置。维特根斯坦把图上各部分的全等和留在给定空间内叠合分开说。[康德章的镜像检验](Kant.md)用同一组标志算过为何距离不变仍有方位的差别。两处原文借此例往后走的方向也不同。康德在下一段说到部分空间怎样从整个空间得到规定，6.362 则回到什么能够描述、什么能够发生。

## 归纳、自然律与逻辑必然性

[6.363–6.36311](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>) 把归纳说成采用能和经验相合的最简单的规律。这个做法在维特根斯坦看来只有心理上的根据。即使选出了最简单的情形，也还没有理由相信偏偏是它会实现。明天太阳会升起仍是一个假设。

把经验同一条律能同时成立叫作[相合](../PhilosophyLean/LanguageConstruction.lean#L4639)，在所有相合的律中选一条没有更简单者的，便用上了 6.363 的两项规定。再有新的观察，假如候选的律和简繁次序不动，只要原来那一条[仍同观察相合](../PhilosophyLean/LanguageConstruction.lean#L4654)，它仍是最简单的相合律之一。原来已同观察冲突的那些更简单的律，加上一项观察也不会转成相合。

现在假定采纳的律推出明天日出。既然它同历次观察相合，明天日出便[也同观察相合](../PhilosophyLean/LanguageConstruction.lean#L4669)。若每日是否日出可以各自取值，就能写出另一份记录，[截至今天日日升起，明天却没有升起](../PhilosophyLean/LanguageConstruction.lean#L405)。因而历次观察[既推不出明天日出，也推不出采纳的那条律](../PhilosophyLean/LanguageConstruction.lean#L4684)。证明仍列有 Simplest 这一前提，其中只用到第一项，即所取的律和已有观察相合。从观察不能推出明天日出再推到不能推出所采纳的律，还用到了开头给定的蕴涵。

[6.37–6.375](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=160>) 把必然性限于逻辑。维特根斯坦接着批评把自然律当成自然现象的解释，尤其在意停在规律面前却仿佛一切都已解释了的态度。6.373–6.374 又说，即使所愿件件实现，意愿和世界之间也没有保证这种结果的逻辑联系。若从愿望推到一件事发生，还得[另外给出一项联系](../PhilosophyLean/LanguageConstruction.lean#L4699)。维特根斯坦紧接着说，所假定的物理联系本身又不能由我们意欲。6.375 把不可能性也限于逻辑。

## 从颜色的逻辑结构到世界的价值

[6.3751](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>) 把视野里一点同时具有两种不同颜色称为逻辑上不可能。维特根斯坦以物理学中的说法作比，开头用 *ungefähr so*，大致如此。一个粒子不能在同一时刻有两个速度。接着两次写「这就是说」，先说一个粒子不能同时在两处，后说[同一时刻在两处的粒子不能是同一个](../PhilosophyLean/LanguageConstruction.lean#L4803)。后两句话可以互推。从位置谈到速度，若逐时的位置给定了轨迹，且按轨迹求一个时刻的速度有唯一结果，才可照这条途径[推出速度的唯一性](../PhilosophyLean/LanguageConstruction.lean#L4814)。

括号里，维特根斯坦又把两句话写在一起。两个基本命题的逻辑积既不能是重言式，也不能是矛盾式。说视野的一点同时有两种不同颜色，却正是一个矛盾式。按独立赋值解释基本命题，两个基本命题的合取[有真例也有假例](../PhilosophyLean/LanguageConstruction.lean#L4717)。若把这两个颜色句径直用作基本命题，表中便有[两色同时同处](../PhilosophyLean/LanguageConstruction.lean#L416)的一行。

联同 [2.0131](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=96>) 来读，色斑总得有颜色，合起来便是[此处恰有一色](../PhilosophyLean/LanguageConstruction.lean#L4723)。若试用有限真值函数来分析颜色句，可以进一步说明，两句各自有真例又彼此排斥，便[至少有一个共同起作用的自变量](../PhilosophyLean/LanguageConstruction.lean#L4786)。所谓起作用，是指单改它的值就能在某种情形下使整句变值。原来让第一句真的那一行，保留[所有对它起作用的值](../PhilosophyLean/LanguageConstruction.lean#L4750)，其余各处改按第二句的一个真例来填。若没有共同起作用的自变量，新的一行就能使两句同真了。这是对这种分析所需条件的一项推论。维特根斯坦后来在〈逻辑形式略论〉里重审了表示程度的命题能否继续分析。

6.4 说所有命题价值相等。6.41 随即提出，世界中一切所是和所发生的都是偶然的。若有使这一切具有非偶然价值的东西，把它也列入世界，它便同样偶然。由此他在 6.42–6.421 写道，命题不能表达更高的东西，伦理学不可言说。6.432 又说，世界怎样对较高者全不相干。若将后一句读成改变事实也不改变一个条件是否成立，那么在所有事实赋值都能实现的范围里，[没有一个可真可假的句子](../PhilosophyLean/LanguageConstruction.lean#L4827)能表达这个条件。

6.422 在「你应当……」之后立即发问，假如我不做，又怎样呢？他先说，伦理和通常的赏罚无关。问到行动的后果，至少这些后果不能是事后发生的事件。这样发问总有一点道理，须有一种伦理上的奖惩，而它们须在行动自身中。若把行动固定，任意改变事后的事情，奖惩都不随之改变，就可以[只凭行动确定奖惩](../PhilosophyLean/LanguageConstruction.lean#L4841)。这是这里对「在行动自身中」所取的一种解释。

[6.423–6.43](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=162>) 把意志作为现象留给心理学，又说意志作为伦理的承担者无从言说。善或恶的意愿若改变世界，所改的只能是世界的界限。整个世界仿佛一同增大或缩小。幸福者的世界与不幸者的世界有别，这句话承接的正是这个条件。依 4.26 把基本命题的真假一一写出，若有两个世界在这些事实上完全相同，界限却不同，两份描述中[一切真值函数的值](../PhilosophyLean/LanguageConstruction.lean#L4852)都将相同。

6.431 写世界随死亡终止。接着说死亡不属于生命中的事件，[人经历不到死亡](../PhilosophyLean/LanguageConstruction.lean#L4865)。若永恒指无时间性，活在当下的人就活在永恒中。6.4312 接着谈灵魂在时间中继续存在。即使死后永远活下去，这样的生活岂不和眼前的生活一样令人费解？6.44 把神秘之处放在世界存在这件事上。6.45 说，从永恒的观点看世界，就是把它看作一个有界限的整体。

[6.5–6.522](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=163>) 先把可提出的问题系于可说出的回答。6.51 依次从[怀疑说到问题，又从问题说到答复](../PhilosophyLean/LanguageConstruction.lean#L4887)，最后说到有些东西可以说出来。6.53 把可说的句子归入自然科学。这里读 6.52 时再加一项前提，凡能有可说出的答复的问题都属于科学问题。于是当一切可能的科学问题都已回答时，[已经没有能提出却未回答的问题了](../PhilosophyLean/LanguageConstruction.lean#L4918)。维特根斯坦仍说，生活问题全未触及。6.521 说从生活问题的消失可以看出它已解决，6.522 又写下确有不可言说的东西，它显示自身。

[4.112](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=115>) 把哲学称为澄清思想的活动，哲学著作主要由阐明组成。6.53 所设想的做法很具体。对方想说形而上学的话时，就向他指明他没有给句中某些记号以指称。若一处记号的用法还空着，[即便否定整句](../PhilosophyLean/LanguageConstruction.lean#L7209)，那一处仍旧空着。维特根斯坦说，这样做会使对方觉得没有学到哲学。

[6.54](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>) 写的是「理解我的人」。他借着书中这些话，踩着它们，越过它们，最后认出它们是 *unsinnig*。原文说，维特根斯坦的句子正是这样起阐明作用的。他用登高后丢掉梯子作比。4.461 称重言式和矛盾式为 *sinnlos*，4.4611 明说它们仍属符号体系，并非 *unsinnig*。在这里所用的真值函数语言里，给出解释的式子总落在三类中，或可真可假，或恒真，或恒假。若 *unsinnig* 排除了这三类，便[没有一个式子能给出这些阐明句的读法](../PhilosophyLean/LanguageConstruction.lean#L7179)。6.54 还要求读者越过这些话，这样才能正确地看世界。书的[末句](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>)要求，对不能谈论的东西必须保持沉默。

## 伦理判断、世界的存在与信仰

[1916 年 6 月 11 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=122>)，维特根斯坦问自己，关于上帝和生活的目的，我知道什么？他先写下知道世界存在，自己立于其中，犹如眼睛之于视野。世界有一点令人困惑，我们称之为世界的意义。他接着写，这个意义在世界之外，可以把生命也即世界的意义叫作上帝，把祈祷叫作对生命意义的思考。[7 月 6 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=124>) 已有后来写进 6.521 的那句话，从生活问题的消失可以看出它已解决。随即他问，能不能活得让生活不再成问题，活在永恒之中？[7 月 8 日](<https://books.wittgensteinproject.org/pdf/german/Tageb%C3%BCcher%201914-1916.pdf#page=125>) 他又写，信上帝意味着懂得生活意义这个问题，意味着看出世界的事实还没有把事情说尽。

[〈伦理学讲演〉](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=7>) 先把探究善、探究真正重要的事、探究生活的意义和正当的生活方式等说法列在一起。维特根斯坦说，这些说法都能有相对和绝对两种用法。有人批评我网球打得不好，我说自己也知道，又不想打得更好，他可以就此作罢。假如我对他说了一个荒唐的大谎，又说自己不想做得好些，他会说「你就应该想做得好些」。这一次，连我愿意追求什么都在被质问。

说「这是[往格兰切斯特的正确走法](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=8>)」，维特根斯坦将它改说成「如果你想在最短时间里到格兰切斯特，就该这么走」。[routes](arguments/Wittgenstein.lean#L51) 把补出的条件再展开。只比较到得了那里的路，各条路的用时能分出长短或相等，这条路用时最短，就等于它能到，而没有别的路到得更快。最快的路也可能有几条。这样，是否合于赶路的目的，就可以拿有关路线和用时的事实来说明。

讲演接着设想一本写全世间事实的书。凶杀的经过、读者的痛苦和愤怒、当事人的心理状态都能记进去。维特根斯坦主张，这部书里既找不到一条绝对的价值判断，也找不到能从逻辑上推出这样的判断的事实陈述。

[讲演再次说到路](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=10>)时，他尝试说出「绝对正确的路」会是什么意思。那得是一条人人看见便在逻辑上非走不可、否则就非得感到羞愧的路。相应地，若绝对的善是可描述的事态，它就得使每个人无论好恶都非实现它不可，否则便会负疚。维特根斯坦说，并没有哪一种事态自身具有绝对裁判者那样的强制力。于是他问，像自己这样仍想说「绝对的善」「绝对的价值」的人，心里想的是什么，想表达什么？

他举自己惊异于世界存在的经验。我惊异一所老屋还在，是因为原以为它已经拆掉了。说惊异于世界存在，他却说自己无法设想世界不存在。说自己在屋里很安全，可以指出不会被公共汽车撞倒。说自己绝对安全，便要说无论发生什么都伤害不了我。[讲演又举负罪感](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=13>)。说上帝造了世界、说在上帝手中安然无恙、说上帝不赞同我的行为，初看都像在用比喻。若比喻描述了一件事实，应当也能撤去比喻把事实直说出来。这里可以直说的是那些经验何时发生、持续多久。它们作为经验都可描述，却在经历者看来具有超自然的价值。他把这叫作悖论。

[讲演末尾](<https://books.wittgensteinproject.org/pdf/english/Lecture%20on%20Ethics.pdf#page=14>)，他试着把惊异于世界存在改说成把世界看作奇迹，又想到表达这个奇迹的也许是语言本身的存在。此说仍没有把他要说的说出来。他预想听众会建议继续找一种恰当的逻辑分析。他的答复是，只要一种描述在通常意义上说得通，自己就会凭这一点拒绝它。那些表达之所以显得无意义，正在于借它们想说的超出了能用命题说出的事实。讲演把这种冲向语言界限的倾向作为人的一种倾向记录下来，末句说自己对它深怀敬意。

[《杂评》收录的 1937 年札记](<https://books.wittgensteinproject.org/pdf/german/Vermischte%20Bemerkungen.pdf#page=64>) 则用信仰者怎样领受福音的说法，来写一种确信。维特根斯坦说，福音书的叙述即使在历史意义上可证为假，信仰也可以毫无损失。在他看来，信仰者以信、也就是以爱领受这消息。这里的确信既不取自历史证明，也不取自一套普遍的理性真理。下一则谈到自己，他先说能称耶稣为「榜样」乃至「上帝」，又修正为能理解别人这样称呼。他说自己说不出一句有意义的「主」，因为他不信耶稣会来审判他。只有生活过得大不一样，这句话对自己才会有意义。

[下页](<https://books.wittgensteinproject.org/pdf/german/Vermischte%20Bemerkungen.pdf#page=65>) 他问，什么使我也倾向于相信基督复活？随即说自己仿佛在试想这个念头。基督若没有复活，也就和常人一样死了，在坟墓里腐朽了。他和别的教师一样，再也帮不了我们。我们又成了孤儿，只能独自面对自己的处境。要是我真的要得救，就需要确信。他说需要拯救的是带着激情、仿佛有血有肉的灵魂。这里有一连串试着说出的话，从「也许可以说，只有爱能信复活」，到「救人的爱也信复活，持守着对复活的信」。后一句里，持守信仰同持守已经得到的拯救联在了一起。他用一个比方来说明这种转变。一个脚立在地上，另一个身子悬在天上，看起来姿势可以相像，身上各种力的作用却全变了，原来做不到的事也就可能做到。

## 原子命题的形式与不同程度之间的排斥

[〈逻辑形式略论〉](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>)（1929 年，下引页码沿电子本所标的原刊页码）把找出原子命题、认清它怎样由词或符号构成列为认识论的任务。维特根斯坦明说，原子命题的形式不能预见。日常语言却能把许多不同的事情都写成主谓式或关系式。第 164 页上有两张平行的平面。从一张往另一张投影，可以先定下一个投影法，所有图形都照它去画。也可以约定，椭圆一律投成圆，长方形一律投成正方形。照后一种办法，看见圆，能知道原来有个椭圆，椭圆究竟有多扁还得知道这一次怎样投影。维特根斯坦把主谓式和关系式比作那些圆和正方形。要知道记号得容纳多少种变化，须去考察它所要描写的现象。

第 167–168 页从能分程度的性质入手。有人问室外的温度，答八十度。再问有没有九十度，回一句「我已经说了是八十度」就够了。这里一个程度已把别的程度排除在外。他说这类判断在某种意义上是重言式。维特根斯坦说，自己曾想照清点衣袋中物品的办法分析这种断言。先逐项列出钱币和两把钥匙，末了再加一句「没有别的」。

[twice](arguments/Wittgenstein.lean#L6) 沿他接着举的亮度例，分两步试这种分析。E(b) 说 E 有一单位的亮度。把 E(b) 写两次，用「并且」连起来，所得仍是 E(b)，恰有两单位亮度的情形便说不出。若给两单位分别起名，就改成用 E(b′) 和 E(b″) 同时成立来表示两单位亮度。这样一来，只有一单位就得是有 b′ 没有 b″，或有 b″ 没有 b′。这样就能追问，究竟具有这两个单位中的哪一个？维特根斯坦觉得这种分别十分荒唐。他转而主张，程度断言不能再这样拆开，数必须进入原子命题的形式。

维特根斯坦明说，不可再分析的程度断言相互排斥，这同自己早先发表过的意见相抵触。他刻意把「排斥」同「矛盾」分开。原子命题虽不能相互矛盾，却可以彼此排斥。他用 R P T 和 B P T 分别在同一时刻 T 给视野中的同一位置 P 指派颜色。每句都已占满「（　）P T」留下的空位。他拿「布朗现在坐在这把椅子上」和「琼斯现在坐在这把椅子上」来比。两句合起来要把两人一同安在座位上，碰撞就发生在此处。

[rows](arguments/Wittgenstein.lean#L26) 让 R、B 分别取红、蓝来读。除了能是红或蓝，这个位置还可以是别的颜色，于是真值表上留下红真蓝假、红假蓝真、两者都假三行。通常合取表最上面那一行「真、真、真」整个删去了。若只把最后一个真改成假，仍写出了一种两个自项都真的搭配。先前按日常说法暂称为「某种矛盾」的情形，在这份表上显出了排斥的特点。

前文配合 6.3751 作的演算也得出这三种结果。那里的四行表保留了两个独立原子的全部搭配，把各色写成复合条件。1929 年文章提出的改动落在原子命题本身容许哪些真值搭配上。

文章结尾回到最初的任务。完善的记法要能凭一定的符号特征，依句法规则排除某些真假的组合。要写出这类规则，还须先把有关现象分析到底，他说这一步尚未做到。后来[《关于颜色的札记》第一部 §§1–3](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=6>) 把一句「这个比那个亮」放进不同的语言游戏。说的是东西此刻看起来的明暗，还是两个色调在一套比较中的位置，会影响什么变化是可以设想的。

## 《小学词典》的选词、排词和独立订正

[《小学词典》序言稿 Ts-205](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=6>) 从孩子写作文、改作文时最急于知道一个词怎么拼说起。这时得能迅速查到，还要能把字形记住。频频问老师或同学会打扰别人，同学也常常说错，听来的字又不如看过的字记得牢。孩子若有一本词典在手，愿意找出错误时就有可靠的办法自己订正。维特根斯坦认为，孩子得觉得这篇作文从头到尾是自己写的，自己对它负全责。独自订正还使教师能从这篇作文看出这个学生的知识和才智。

[写到互换本子](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=7>)，维特根斯坦说，他想从 A 的作业看出 A 的本领，B 会什么，他要从 B 的作业看。有人以为互改至少能让教师看出全班的一般水平。他答道，那就得每个学生都批改所有同学的作业。[school](arguments/Wittgenstein.lean#L409) 依次看每份作业经了哪些人的手。A 写、B 改，A 的本子已经多了 B 的一份。只有把其余同学也都算进来，每一本才都有全班参与。仅在 A 和 B 之间交换，别的同学还未碰过这份作业。维特根斯坦认为全班这样互改办不到。他还接着说，要学会正确拼写的是每一个学生。

[序言稿后文](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=8>) 提到几部现成词典的缺项。大词典略去了 dann、wann、mir 等孩子常常写错的简易词。复合词还会有两种困难。把 Rauchfang 说成 Raufang 的孩子也许根本没想到去查组成它的词。知道 Einnahme 是复合词的孩子又会把它拆错，分头去查 ein 和 Name。维特根斯坦于是向自己班上的学生口授了一部约二千五百个词条的词典。为了让各人手里都有一份可靠的本子，他几乎得逐字检查每个学生记下的词。

[第 9 个 PDF 页面](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=9>)说明他为什么转而编这本可以直接买到的词典。全班自编太费时间。印成的词典又得顾到书价和孩子查词的难易。他只打算收奥地利小学生熟悉的词，在这范围里力求齐全。孩子若一再查不到要找的词，会失去把握，渐渐连词典也不用了。

[序言稿第 10–11 个 PDF 页面](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=10>) 进而问怎样排列 alt（老）、Altar（祭坛）、Alter（年龄）、Altertum（古代）和 altertümlich（古式的）。这已经是字母次序，意思无关的「祭坛」却插在「老」和「年龄」中间。把同族词收在一处有助于看出词义的联系，还能省版面。若贯彻到底，后两个词也得移到「祭坛」前面，孩子再找这些较复杂的派生词便困难了。维特根斯坦的排法分了三组。alt 后面紧接 das Alter，der Altar 单列。到它之后才把 das Altertum 和 altertümlich 排在一起。

翻到[1926 年的词表](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=20>)，alt 后还跟了比较级、最高级、ältlich、das Alter 和 altern。der Altar 后列复数 Altäre。下一行是 alterieren，再往下才是 das Altertum、-tümer、altertümlich。[dictionary](arguments/Wittgenstein.lean#L392) 依行摘出序言所举的五个词，略去冠词，便看得出编者怎样在这一处同时照顾了亲缘和查找的方便。[电子本编者](<https://books.wittgensteinproject.org/pdf/german/W%C3%B6rterbuch%20f%C3%BCr%20Volksschulen.pdf#page=4>)说明，序言稿和词表在初版时没有合印，词表转录也未保留原有黑体。

## 弗雷泽对仪式的解释和材料的排列

[评弗雷泽《金枝》的笔记](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=6>) 起头，维特根斯坦想在自己的书里先谈作为一种巫术的形而上学。自己一开口谈「世界」，而不谈这棵树或这张桌子，又何尝不想把某种更高的东西摄入言辞？

[下一页](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=7>) 说起弗雷泽怎样把人们的巫术和宗教观念写得像一桩桩错误。维特根斯坦问，奥古斯丁在《忏悔录》里页页呼求上帝，难道是在犯错误？他随即让一个不同意见接话，那么信奉另一种宗教、表达全然不同见解的佛教圣者总有错了吧。他的答复是，两者都没有错，除非在提出理论的地方。他接着谈在祭司王盛年时把他杀死的习俗。弗雷泽以为当地人怕王的灵魂失去活力，维特根斯坦却只肯说，在这个习俗和这种见解相伴的地方，两者都在。由见解生出习俗这一步还要另外交代。

[求雨一段](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=8>) 先承认，有些做法确实会因发现所据的错误而放弃。维特根斯坦特地说到，指出错误就足以让当事人罢手。他认为一个民族的宗教习俗并无这个特点。

在他转述的弗雷泽的说法里，施咒求雨，迟早会有一场雨让咒术显得灵验。这样，错误就很难察觉。维特根斯坦反问，人们怎么没早些想到，横竖迟早要下雨？[rain](arguments/Wittgenstein.lean#L429) 只展开「横竖」和「迟早」这几个字。只要从哪一天起等都能等到雨，选出施咒的日子来等，自然也会如此。维特根斯坦借以反问的，正是弗雷泽拿来说明人们为什么不易看出错误的那件事。

维特根斯坦自己也在修正对行为的说明。[亲吻爱人的画像](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=10>)，他先写这是为了求得满足，又改口说，原来什么目的也没有，我们就这样做，随后觉得满足。他还想到，可以亲吻爱人的名字。刺穿仇人画像的人要盖屋，却真的拿来木料，要制箭也懂得手艺。到这里，他把巫术说成把愿望表现出来、表达出来。[紧接着](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=11>) 他特意把另一类做法分开，比如把疾病想成流体，设法把病从身体一处引往另一处，这就可以说是对过程有了不合实情的图像。

[内米祭司王一段](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=9>) 把祭司王的生涯同「死亡的威严」这句话并置。维特根斯坦说，这一生把那句话所指的表现了出来。在这里他拿一个象征替换另一个象征，甚至说，拿一个仪式替换另一个仪式。[笔记第 16–17 个 PDF 页面](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20Frazers%20%E2%80%9CThe%20Golden%20Bough%E2%80%9D.pdf#page=16>) 把历史发展的假说也列为综观材料的一种方式。还可以只把材料排在一起，或假设一些中间环节，让联系显出来。

维特根斯坦举的例子是把椭圆渐渐变成圆。[intermediates](arguments/Wittgenstein.lean#L443) 给这个比喻补一种画法。画椭圆时固定两焦点到曲线上一点的距离之和，再让两个焦点逐渐靠拢。由三角不等式，从曲线上一点到两焦点的两段距离，相差至多就是两焦点的间距。间距越小，各段离总和的一半就越近。两焦点重合时，条件便成了到同一点的距离固定，正是一个圆。画的时候由椭圆转到圆，维特根斯坦特地排除的那种历史断言却是「某个椭圆实际从圆演变而来」。眼下要看见的是形状之间的内在关系。[《哲学研究》§122](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=87>) 也用「看出联系」说明综观式的呈现怎样使人理解，并列出「找到」和「发明」中间环节。

## 意义的解释与指示的用法

[《蓝皮书》开头](<https://books.wittgensteinproject.org/pdf/english/Blue%20Book.pdf#page=5>) 问「一个词的意义是什么」，接着提议先问「什么是对词义的解释，这样的解释是什么样的」。这好比从「什么是长度」转去看怎样量长度。若只盯住「意义」这个名词，很容易以为该指给人看一种东西。现在他先粗略区分用话解释和指给人看。指着一支铅笔说「这是 tove」，听者却可以把 tove 理解成铅笔、圆的、木头、一个，或硬的。

[接下来的一段](<https://books.wittgensteinproject.org/pdf/english/Blue%20Book.pdf#page=7>) 先听取一个异议。把 tove 逐个换成这几个英语词，预先用上了另一套语言。维特根斯坦认为，若把解释只当作翻译，这个异议就很重要。他转而拿 Buch 和 banjo 比。指着一本书告诉会英语的人「德国人把这个叫作 Buch」，他多半会想到 book。指着他从没见过的乐器说「这是一把班卓琴」，他可能想到吉他，也可能连一幅图像都没有想到。这时叫他从那堆东西里挑出一把班卓琴。若他选了另一件乐器，我们也许会说，他把 banjo 理解成弦乐器了。

[电子本 PDF 第 30–32 页](<https://books.wittgensteinproject.org/pdf/english/Blue%20Book.pdf#page=30>) 将急于求一般性的冲动同轻视个案连起来。即使一条定义只适用于有限基数，能给出这样的限定本身就使它值得研究。有限数和超限数不同在哪里，同它们共有的特点一样，都会改变我们怎样理解「数」这个词。

[《棕皮书》第一部练习 1–4](<https://books.wittgensteinproject.org/pdf/english/Brown%20Book.pdf#page=6>) 把指着东西教词的过程写得更细。建筑者喊出石料的名称，助手搬来相应的石料。[第二个练习](<https://books.wittgensteinproject.org/pdf/english/Brown%20Book.pdf#page=9>) 加入数词，助手先得背会从一到十。教「三」可以指着板、砖、柱子来教，教不同的数词又可以每次都指着同一种形状的石料。

现在建筑者喊「五块板！」。助手也开口，从一数到五，每说一数就取一块板，最后把板搬过去。[slabs](arguments/Wittgenstein.lean#L91) 逐步对着看他念的数和手上取的东西。从头读一遍，听到一、二、三、四、五。照取板次序看一遍，每一步都取了一块新板，先前取过的板不会再配上别的数词。到「五」停下，手上恰有五块。先前背熟的数列到这里同取物的动作一一接上了。

[第三个练习](<https://books.wittgensteinproject.org/pdf/english/Brown%20Book.pdf#page=10>) 给某一块石料起专名，教的时候指着它说出名字，以后只喊名字就能把它要来。第四个练习里，喊「这块板！」或「板，拿到那儿去！」，手势又成了当下发令的一部分。在前一回指给人看是教他此后听到名字该去拿哪一块，这一回若少了指点，助手还欠眼下该拿哪块、送去何处的指示。

[《哲学研究》§§1–8](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=10>) 先引奥古斯丁《忏悔录》I.8。幼年的奥古斯丁注意到大人说话时身体转向什么东西，借手势、眼神和语调体会他们的意图，在不同句子中反复听到这些词，渐渐学会自己说出愿望。维特根斯坦说，他在这段话里看见一种语言图景。词给对象命名，句子是这些名称的联结。在这幅图景里，各类词的差别还看不出来。

于是有了写着「五个红苹果」的纸条。店主拉开标着苹果的抽屉，查表找到与「红」相对的色样，从一数到五，每念一个数词就从抽屉里取一个同色的苹果。有人问「五」的意义是什么，答话人指出这里讲的只有它的用法。随后 §2 请读者把建筑者和助手只说四个石料名称的交往想成一门完整的原始语言。给奥古斯丁那幅图景安排一种它确实适用的情形，就能看出它描述的是哪一种交往。

[§§6–8](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=14>) 又让我们看孩子怎样学这门话。老师指着石板说「板」，孩子还不会问它叫什么，维特根斯坦把这一步叫作指着东西教词。同样一指，配上不同的训练，孩子就可能学会不同的用法。上课时孩子可以跟着念，也可以在老师指向石板时自己说「板」。到了工地，助手听到这一声就去搬石板。§7 把孩子学话的游戏叫作「语言游戏」，命名、跟读也都可以这样叫。他还把语言连同交织在其中的种种活动合称为「语言游戏」。§8 把买苹果时的计数办法也加了进来。建筑者喊「d、板、到那儿」，出示色样，指向工地一处。助手从 a 数到 d，每数一次就取一块合乎色样的板，送到指定的地方。

[§§19–23](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=21>) 把命令、报告、假设、编故事、祈祷等摆在一起。说话是活动的一部分。「板！」究竟是一词句，还是有所省略的长句，要看说话的人还怎样组合、怎样对比、怎样训练听者。[§28](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=29>) 指着两枚坚果说「这个叫二」。指点得很确切，听者却可能以为你在给这组东西命名。数词在这里起什么作用，得由他已经会做的事接应。[§43](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=41>) 把「词的意义是它在语言中的使用」限定在「意义」这个词的一大类用例上。接着还说，一个名称的意义有时可以通过指给人看它的承担者来解释。

## 简单成分、命名和描述

[§46 引《泰阿泰德》](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=42>)，苏格拉底转述听来的说法。原初成分只能逐一命名，不能再说它是或不是。由它们交织成的复合物，才有名称交织成的说明。[引文之后](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=43>)，维特根斯坦明说，罗素的「个体」还有自己《逻辑哲学论》的「对象」，都曾是这样的原初成分。§47 随即问，组成一把椅子的简单成分是几块木头、分子，还是原子？说「简单」是说没有复合，得先定下这里就哪一种组合而言。

[§48 的方格游戏](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=45>) 又用了一次 §2 的办法。替《泰阿泰德》里那种说法安排一个确实能照它行事的场合。彩图中每个方格只有一种颜色，每格的名字是一个字母。德文的 S 表黑。照编号从左到右，逐行读下来，第一行红红黑，中行全绿，末行红白白，连成书中那句 RRSGGGRWW。

在这场报图游戏中，称单色方格为简单成分，很自然。说到别的组合，一个方格可以分成两个长方形，也可以说它由形状和颜色组成。甚至可以先有一大片，再从中减去一片，把所得的小片说成由那两片组成。维特根斯坦随即问，图究竟由四个还是九个元素组成？[squares](arguments/Wittgenstein.lean#L137) 跟着他去数报图的那句话。九处各写一次字母，反复写到的只按种类计，就有 R、S、G、W 四种。

[§48 末尾和 §49](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=46>) 把读者从数字带回到这一回是在做什么。把图缩到只剩一个红方格。甲向乙描述眼前的图，单说一声 R 就已经报完了。若在背诵词和词义，或在教别人认这个词，也可以只说一声 R。指着红格这样教，才是这里所谓的命名。命名替描述作准备，犹如把棋子摆上棋盘，尚未走出一步棋。原来那句「元素只能命名」放在这一处便显得奇怪了。恰好是这个名称，在报图的时候独自成了一句完整的描述。

[§50](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=48>) 接着考察那段引文的另一半，所谓既不能说原初成分存在、也不能说它不存在。说到一个事物，似乎得先有它，才能给它起名。维特根斯坦拿巴黎的米原器作比。在以它规定一米的测量游戏里，说它长一米或不长一米都失去了通常量长度时的用处。再设想巴黎还保存着一块密封的深褐色色样，约定用它规定 *Sepia* 这个色名。此时样本是我们用来描绘别的东西的工具。指着红格教 R 时，也把这一格放到了样本的位置。要用它就得有它，到了 §50 末尾，这项必要性指向我们描述事物所用的语言。

## 从给两格起名到游戏之间的亲缘

[§§51–54](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=49>) 再查说 R 对应红色的根据。假如说这种对应就在于，报图时见红格总说 R，见黑格总说 S，那么有一回面对黑格说了 R，凭什么说这是报错了？不妨给双方一张字母和色样的对照表。可以只在教学和解决争执时把它取出来。也可以让甲随身带着，每报一格先从色样查到字母，乙接到消息再循表反查。维特根斯坦还让人看一场全靠旁观学会的游戏，教的时候没有讲过规则，玩的时候也没人查表。旁观者要从实际玩法读出规则，连玩家说错话以后怎样改口都值得看。他说，听不懂那种语言的人也可能看得出对方正在改口。同一张表有时记录怎样教，有时供人每次照着做。即使没有表，辨认出哪一步在纠错，也能帮助旁观者读出玩法。

[§§60–63](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=55>) 先让人说「把扫帚拿来」，再试说「把扫帚柄和装在它上面的刷子拿来」。后一种说法把各部分的关系讲明了。听者大概会反问，想要扫帚，何必说得这么别扭？[§61](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=56>) 里，维特根斯坦也会说两道命令有同一个意思。拿第一种玩法的一道命令来，他能指认第二种玩法中哪一道和它同义，哪些命令同它矛盾。到这里还没有一般地约定好，在什么情形下该说两种做法「做了同一件事」。倘若执行命令前照例要查表，一种玩法给整件东西起名，另一种只给零件起名，拿到手的虽是那把扫帚，查表这一步已经有别。柄和刷子可以拆开，单凭这件事还说不出第一道命令原先就含有第二道命令的各个部分。

到了[§64](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=57>)，维特根斯坦又取出方格，改给长方形命名。半红半绿的叫 U，半绿半白的叫 V。书上举到这里写「等等」。他请人设想，使用者能叫出这些配色，却没有单个颜色的名字。一提到法国三色旗，我们就知道他所谓配色自有一种面貌是什么意思。要说明单色方格的玩法在多大程度上能替代整块配色的玩法，就得顾到使用者能一眼认出、叫出名字的是什么。两种玩法很相近，他称之为有亲缘。

[两格的译法与查表的箭头](../notes/WittgensteinStudy.md) 取报图的一步往下推。按提到颜色的次序分左右两格，U 和 V 依次展开，便得到 RGGW。能从展开的色串唯一读回原来的名字，要求异名配异色对。能给任一偶数长的色串配上相应的长方形，则要求每个有序的颜色对都有名字。这里把左右的安排和读法都先定下了。[§86](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=72>) 把查表的动作画成箭头，连手指向右平移到同一行，还是斜着移到另一行，都有不同的教法。

在 [§65](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=58>)，对话者指出，举了这么多语言游戏，还没有交代什么是语言游戏的本质。维特根斯坦当年最伤脑筋的正是命题和语言的一般形式，如今却略过了这一部分。维特根斯坦承认这话说中了。§64 刚说过两种报图的玩法有亲缘。现在他要说明，种种现象所以都被我们叫作语言，正在于它们有许多不同的亲缘联系。

[§66](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=59>) 请读者从棋盘游戏看到纸牌，再看球类和围圈游戏。孩子独自把球掷到墙上再接住，还在玩球，输赢却没了。象棋和网球都讲技巧，技巧在两处又各是什么样的。竞争、输赢、技巧、逗乐一项项出现又消失。§67 把这些彼此交叠穿插的相似处比作一家人之间的身材、五官、眼睛颜色、步态和脾性，称之为家族相似。

说到数的种类，[§67](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=60>) 又讲了一遍这种亲缘是怎样扩展的。新称为「数」的东西同过去叫作数的某些东西直接相亲，借着它们同另外一些数又有了间接亲缘。[family](arguments/Wittgenstein.lean#L152) 依此把每一对已经看出的相似接续起来。这样的联系可以倒过来追溯，也可以由末项同新项的相似再接下去。若两端已经没有一项所举的特征为它们所共有，便也没有哪一项贯穿全列。

纺线时一根纤维接一根，许多纤维彼此交叠，纱线才结实。若改口说「把一切共同点作成析取，总算有了一项共同点」，维特根斯坦说，这就像把纤维一路交叠又叫作贯穿全线的「一个东西」。[§§68–69](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=61>) 还谈到界限。为某个目的，当然可以定下一步等于七十五厘米。早在这个规定以前，步量已经有用。

§§89–133 回顾对逻辑晶莹纯净的期待。[§107](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=82>) 说到冰面，那里没有摩擦，条件仿佛理想，人却走不动。§122 希望把词的用法排列得让人看清它们的联系。[§133](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=91>) 说，所求的清楚确实是完全的，意思是哲学的困难应当完全消失。他把能够在自己愿意时停止做哲学称为真正的发现。回想单说一声 R 的地方，能够指出哪一次在报告整幅图，哪一次在教人认颜色，「原初成分只能命名」造成的一处困难就有了解法。已经用例子展示了方法，例子的序列也可以就此停下。末句从一种方法走到许多方法，称它们仿佛是不同的疗法。

§134 随即把《逻辑哲学论》4.5 的「事情是如此这般」取出来，追问自己何以能称它为命题的一般形式。说到有人向我说明处境，说事情如此这般，因此需要一笔预支款，这里的「事情如此这般」替代了对方所说的具体内容。它有德语句子的构造，用起来却像变项 p。[§§135–136](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=92>) 再谈「能真能假」。只在句子上应用「真」和「假」，犹如只对棋王叫将军。要学会什么是王、什么叫将军，得看这些说法在下棋中怎样相连。「真」「假」的用法同样参与了句子的用法。

## 从接写数列到遵守规则

从 [§143](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=99>) 起，乙照甲的吩咐抄数，再接着写。说到忽然会接下去了，维特根斯坦举出许多情形。有时想到一个代数式，有时没有什么式子出现，手上却已顺畅地写了下去。[§§156–171](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=106>) 又谈读字。[§157](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=109>) 请读者设想，把人或别的生物训练成读字机器。一个原先还没有跟着学的学生，看见写出来的词，偶尔会发出大致对头的音。旁人听见说「他在读」。老师说碰巧而已。再给学生别的词，他却一个接一个都读对了。过了一阵，老师也说「现在他会读了！」

那第一个词呢？老师该说自己当时看错了，还是说学生后来才真正开始读？维特根斯坦认为，在这个例子里追问第一个真正读出的词，没有意义。双方对学生当时实际做了什么并无疑问。这里说他开始会读，指他对文字作反应的方式有了变化。若另外规定，把第一次连续读对五十个词当中的头一个算作第一个读出的词，才有了这样一条界线。[下一页](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=110>) 写到一架像自动钢琴的机器。把哪些零件用电线接上以后才开始读，此后第一个读出的记号是什么，这时就可以一一指出。

[§185](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>) 回到 §143 的学生。照通常的标准，他已会写基本数列。师生又在一千以内练习按「加 n」的口令接写，也在这个范围内抽查。让他把「加二」的数列续到一千以外，学生却写出一千、一千零四、一千零八、一千零一十二。叫他看看自己做了什么，他不明白。提醒他该加二，叫他回看开头，他回答「是呀！难道不对？我以为就该这么做」。维特根斯坦还给了一个可能的答话，学生指着数列说「我正是照同样的方式继续写的呀！」

照原样重复以前的说明和例子，这时也无济于事。维特根斯坦说，遇到这样的情形，我们或许会说，这个学生听过说明之后理解「加二」，就像我们理解「到一千每次加二，到两千加四，到三千加六，依此类推」。[pupil](arguments/Wittgenstein.lean#L174) 把比较用的口令算到书中列举的地方。从零开始，前五百步都和通常加二相同，越过一千才写出一千零四，接着是一千零八、一千零一十二。在先前练习所及的范围里，连回指开头也只能指给他看双方都认可的写法。这条分段口令是维特根斯坦拿来说明学生如何听懂指示的比方。另一个比方紧跟在后，见到指点的手势，目光却自然地从指尖向手腕方向移去。

[§§186–188](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=129>) 里，对话者先把前文复述成「每一步都得靠一种新的直觉」。答话者抓住他所谓的「正确地遵循」。哪一步算正确，依对话者的说法，要看它是否合乎发令时所指的意思。他又解释，当初的意思是每写下一个数就接着写它后面第二个数，各个特定的步骤便由此而出。可是，说某一步由这句话而出，正是师生在眼下这一处还要辨明的事。

到 §187，对话者说「我给出口令时已经知道他在一千后面要写一千零二！」维特根斯坦承认，这完全可以是说，当时若有人问，我就会这样回答。说「我那时已经知道」同说「我那时就想到了这一步」有别。若把当初的意思理解成已经逐一走完将来无数步，便仿佛心灵先于手飞奔在前。[§§193–194](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=133>) 又谈到机器。拿机器作象征时，可以从构造推演运动。要预言一架实物怎样运转，还要考虑零件变形、断裂等情形。把前一种用法带来的确定性说成一切可能的运动都以某种神秘方式预先存在于机器里，正是这个比方容易引出的误会。

[§198](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=137>) 以对话者的问话开始。一条规则怎样教我到了这里该做什么？接下来的话是，无论我做什么，总能借某种解释使它同规则相符。答话者纠正了这句话。悬而无着的是解释连同被解释的东西，单靠解释不能确定意义。对话者又问，那我无论做什么都同规则相符吗？

答话者请他看路标。我受过训练，见到这个记号便作出相应的反应。接着有人指出，这只说出了因果联系，解释了我们怎么会这样走，还没有说循着路标走到底是什么意思。回答是，刚才还暗示了另一件事。我们之所以能说在循路标走，是因为这里有一向如此的用法，有一种习惯。§199 把遵守规则、传递消息、发命令、下棋列在习惯和制度之中，把懂得一门语言说成掌握一门技术。

[§201](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=138>) 重提悖论。任何做法都能说成同规则相符，规则就决定不了怎样做。照此也能把任何做法说成同规则相违，于是连相符和相违都说不出了。误会显在解释接着解释的做法中。用另一个表达式替换原来的表达式，才叫作解释。还有一种领会规则的方式，就表现在一次次应用中我们所称的遵守和违背规则里。学生拿自己的续写给老师看，老师要他回看开头，两人争执的恰是这一回算不算「照样做」。

[§202](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=139>) 把遵守规则称作一种实践。自以为循了规则，同循了规则还分得开。这正是他说不能「私下」遵守规则的理由，若只凭自己觉得做对了便算做对，那项分别就会消失。[§217](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=145>) 转到理由说尽的时候，铲子已经碰到硬岩，自己会很想说「我就是这样做的」。

[§§241–242](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=150>) 又让人质问，难道人的一致决定什么对、什么错？维特根斯坦答，有对错的是人说的话。人们相合在所用的语言上。他特地把这种一致称为生活形式上的一致，同意见的一致区别开来。

§242 随即说，要能用语言相互了解，除了定义上的一致，还须有判断上的一致。接下来关于测量的两句话可以连在一起看。说明测量的方法是一件事，得出测量结果并报出来又是一件事。但连我们把什么叫作「测量」，也受测量结果在一定程度上保持稳定这一点的规定。说明方法，尚未报告量出的数。把这套做法当作测量来教、来用，已经依靠着结果中有一份稳定性。

## 公式怎样决定下一步，计算怎样用于交易

[《数学基础研究札记》第一部开头，Ts-222](<https://www.wittgensteinnachlass.com/w-rfm-1/>) 和[《哲学研究》§189](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=130>) 都列出「由公式决定」的两种用法。人经过训练，给 y = x² 中的 x 代入同一数总算出同一个 y，听见「加三」也都在同一步作相同的过渡。这里说的是这些人怎样使用公式。另一种说法给公式连同相应的用法分类。给定 x，《札记》举 y = x² + 1 和 y > x² + 1，前式决定 y，后式还留下选择。《研究》换成 y = x² 和 y ≠ x²。问写在这里的公式能否决定 y，有时是检查学生懂不懂「决定」的用法，有时是要求他在一定系统内证明 x 只有一个平方。下引《札记》依编本的次序读遗稿转录，转录保留的措辞、拼写和标点与印本有出入。

[第一部 §§147–151](<https://www.wittgensteinnachlass.com/w-rfm-1/>) 谈买卖木柴。买柴的人肯拿计算作自己该付多少钱的证明，已经说出他们怎样交易。按体积卖，按重量卖，甚至每个买主付同一个价钱，都可以设想。§149 让卖家把木柴堆得高低不一，按占地面积计价，还说「买得多就得多付」。我打算向他们表明，买下一堆占地较广的柴并不就真的多买了柴。我拿起按他们的说法叫作小堆的那堆柴，只挪动木柴的位置，把它摊成他们所说的大堆。

这也许能说服他们。维特根斯坦又替他们接上一句话，「是呀，现在柴多了，价钱更高」。[wood](arguments/Wittgenstein.lean#L223) 按这句答话和卖家的计价办法往下推。占地增大，价钱也上去。若要把价钱的高低完全归到各堆收有哪些木柴上，前后每根柴都在，便无从排出这个先后。摊开这堆柴之所以在我看来有说服力，在于我还把它算作原来那么多柴。遇到那句答话，维特根斯坦说，我们大概会认为他们说的「柴多」「柴少」和我们所指的不同，他们的支付办法也全然另有一套。

[第七部 Ms-124 113（3）至 114（1）](<https://www.wittgensteinnachlass.com/w-rfm-7/>) 中，建筑者量过一块地面的长和宽，叫助手「拿十五乘十八块板来」。助手受过训练，作乘法，照结果点出所需的板。这里有了《棕皮书》里取板的另一个用法。[floorTiles](arguments/Wittgenstein.lean#L243) 沿用每步另取一块的办法，照乘积点完就有二百七十块。用来发令的是「十五乘十八」，照着它算得的数随即用来点板。维特根斯坦说，「十五乘十八等于二百七十」这句话可以始终没有说出口。

紧接着的 114（3）设想，经过训练，一发问就得到一个数字，拿来还很管用。原文写下「这就是计算」，马上又接了一句「还不是！」维特根斯坦提出，凡算得正确的人都作出同样的计算图式。「算得正确」说的是照这样的方式算，他特地提到，神志清醒、没有受打扰这些话还没有说到这里。

[第一部附录三 §§5–11、14–17](<https://www.wittgensteinnachlass.com/w-rfm-1-app-3/>) 开头几节从说出一句话转到断言它。§5 问，在罗素的系统里有真的却在其中无法证明的命题吗？接着就问，什么叫这个系统中的真命题？§6 把在系统中作断言同念一句话练习语言、把它用在另一个句子中分开。断言一个命题，可在证明的结尾，也可把它写作基本律。§7 随即容许拿同样的符号去写物理学的句子。在那里断言它为真，理由就须由另一种用法来交代。

§8 里来求教的人说，他用罗素的符号造了一句 P，借若干定义和变换，可以解释为「P 在罗素的系统中不可证」。他这才问，岂不就该说 P 真而不可证？依他的推论，假定它假，便是真的可以证明它。若证明了它，又恰好证明了它不可证。

维特根斯坦请他给「真」也标明系统。照 §8 此处的说法，「在罗素系统中真」是说已在系统内证出，「在其中假」则是反面已在其中证出。若「假定它假」指的是反面已有证明，维特根斯坦说，这时恐怕就要放弃先前的解释，即把 P 译成那句德文。若真有了 P 的证明，他又请来人考虑，何妨承认证明，撤回「不可证」这个译法。§10 再把这两个动作摆在一起。

§14 把不可证性证明比作不能用尺规作某一构造的证明。他举出三等分角的例子。我们可以拿这样的证明劝人放下寻找尺规作法的工作。在他看来，要紧的正是这个用途。§15 说，拿什么作不可证的准则，要看证明。§17 叫人去看证明本身。也许证出的只是按某种形式作证明到不了 P。若 P 已经直接证出，纸上确有一个罗素证明以 ⊢ P 收尾，由我们对「可证」的说法写出的 ⊢ ~ P 却未必在这种证明的末尾出现。维特根斯坦要读者逐次交代所说的证明是哪一种，先前的德文译法在有了这份证明以后又怎样用。

## 对角法所得的数与证明的可综观性

[第二部 Ms-117，97（3）至 102（1）](<https://www.wittgensteinnachlass.com/w-rfm-2/>) 从对角法怎样证明有一个数不属于所列平方根谈起。要交出一个不同于每一个 √n 的数，可以举 ∛2 并证明它符合要求。倘若交出的答案却是一条对角规则，原来索取这个数的人为什么不能说「我的意思可不是这样」？§3 说到，所给的规则教他相继造出一些数，依次避开各行。另一句话随即追上来，为什么不愿意把这也叫作计算一个数的方法？维特根斯坦让答话者说，已经能说 D 比什么大、比什么小，能把它平方，等等。这样问 D 有什么用处，也就是问这个数所处的数学环境。

§7 建议，想明白用文字说出的计算结果是什么意思，就回去看那道计算。§8 先说「我来教你一种办法，让你在一次展开中依次避开所有这些展开」。有人接话，「那么它产生一个不同于所有这些序列的序列」。答话有一层保留，若你愿意把这句话用在刚才说明的情形，便可以说对。

[escape](arguments/Wittgenstein.lean#L468) 采用 §9 提到的加一或减一。取第 i 行的第 i 个十进数字，挑一种仍得十进数字的改法，把改过的数字写在新列第 i 位。要和哪一行比，就到那一位上去看。既然这一位不同，新列便不同于该行。这里逐位分开的是展开式。一个数可以有不同的十进展开，因此从这一步说到数值本身有别，还要对展开另作交代。

§9 给刚才的操作添上一个等候。原来那一行得再往后算几位，才知道对角上这一位该加一还是减一。接下去试说，对角列总也赶不上原列的展开，碰到哪一行都避开了，原列却又跑到前头去了。于是总还有一行，它和对角列究竟有别没有，尚未定下来。末尾又有人反问，规则已经伸到无穷远，岂不早就确知对角列会同每一行有别？这一则停在这句反问上。

[unfinished](arguments/Wittgenstein.lean#L483) 依这一则把要等到的位置记下来。先指定开头有限多行，各行要等多久都已有数，等到其中最晚的一处，便可把这些行一一核完。先指定原列已展开到哪一位，去看同号的那一行，却还得再等几位才能定下加减。依改写的规则，可以预先给出每一行都会出现差别的理由。逐行核对时，在当前已经动手计算的范围内，又总有一项尚未完成。这就是末尾两句话各自有所据的地方。

[第三部 Ms-122，5r–7v](<https://www.wittgensteinnachlass.com/w-rfm-3/>) 先说一道证明要像一幅能够确切重现的图，随即收窄到证明中要紧的部分能够确切重现。换笔迹、换墨色，还可以认出两次写下的是同一证明。欧几里得的证明中，直线画得不够直，圆弧画得不够圆，图证仍可以是严格的。图上要证成的是几何命题，笔、纸和圆规在这次作图中达到了怎样的精度，并不在证明的内容之内。

[visible](arguments/Wittgenstein.lean#L515) 把目光放在 §1 的「同一证明」上。从一次记录能重写出证明中要紧的部分，只在笔迹或颜色上有别的写法又归入同一份记录，那么两份记录相同恰好表示要紧的部分相同。照这样重写、记录，再重写，反复多少次都能重现这些部分。原稿可以张张有别。

§2 接着说，一份证明图式若是改了记法才看得清，到这时才有了证明。维特根斯坦让读者设想一个罗素式的加法证明，用几千个记号才写完。有人会说，看不看得清只是使用者的困难，数学上没有多大意思。在 7v（2），他指出这样想便把定义仅仅看成给算者行方便的简写，漏掉了定义参与计算的一面。借它能产生不用它就无法产生的表达式。

§3 接着把数写成 1、1 + 1、(1 + 1) + 1，一路接下去。用一套确定的方法从十进记法译出长串，译完时还能凭这个来历交代两份计算怎样相应。半小时以后再看，若长串长到无法综观，凭什么确信它仍是那一份？他随后写出 7034174 + 6594321 = 13628495。能不能靠前一种记法写成的证明使我们确信这句话，有没有这样的证明，他在这里明确答「没有」。这时回看 §1 的「重现」，还得有办法可靠地断定眼下所见和先前是不是同一道证明。

## 疼痛的表达与感觉记号的用法

[《蓝皮书》](<https://books.wittgensteinproject.org/pdf/english/Blue%20Book.pdf#page=102>) 把「我」或「我的」的两种用法叫作「用作对象」和「用作主体」。[事故的例子](<https://books.wittgensteinproject.org/pdf/english/Blue%20Book.pdf#page=103>) 里，我正感到手臂痛，看见身旁一条骨折的手臂，以为是我的，其实是邻人的。说「我手臂断了」，可能在认这是谁的手臂时弄错。说「我牙痛」时，却没有先认准痛的是谁的这一步。这就像痛得呻吟时也没有把别人当成自己而误发呻吟的情形。

[《哲学研究》§§243–246](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=151>) 从自己对自己说话开头。一群人可以只说独白，一边做事一边自言自语。研究者观察他们，听他们说话，可能译得出他们的语言。听见他们打算和决定做什么，甚至可能预告他们将怎样行动。§243 随后提出的设想把词所涉及的事限在只有说者自己才能知道的当下感觉上。别人原则上就无从理解这种语言。

§244 问，词和感觉怎样联系起来？他给出一种学习「痛」的办法。孩子受伤哭叫，成人跟他说话，教他感叹，后来教整句。插话的人问，这样说来「痛」这个词其实是指哭叫吗？答话是，孩子学会了一种新的表达，话语在这里接替哭叫，并没有描述哭叫。[§246](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=152>) 再谈「只有我知道自己痛，别人只能猜」。照通常的说法，别人常常知道我痛，也会有拿不准的时候。说我自己知道我痛，除了说我痛，又说了什么？「别人由我的表现才知道」这句话容易让人接着去找我自己是怎样知道的。维特根斯坦把这一头说得很短，我有这种感觉。

[§258](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=157>) 的日记里，某种感觉每次出现，我就在日历上写 E。不能把记号的定义说出来，能不能用指示的办法给自己下个定义？一边写，一边把注意力集中在感觉上，仿佛在内心指给自己看。说这样能把联系印在记忆里，意思是将来能正确记起这项联系。困难就在这里。此处没有据以判定记得对不对的标准。若凡将来看来正确的都算正确，也就无从谈「正确」。

[§§260–261](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=158>) 接着追究「记录」和「感觉」这两个字眼。往日历上写了个记号，能不能因此就说他记下了什么？记录有它的用途，迄今 E 还没有。叫它感觉的记号，「感觉」一词又取自我们通用的语言，要能给别人听得懂的理由。退一步说，写 E 时我有「某种东西」，便又用上了大家都懂的「有」和「东西」。

[§270](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>) 终于给写 E 添了一种用途。每当我有某种感觉，压力计就显示我的血压上升。此后，无须再靠仪表，我也能报出血压上升了。维特根斯坦让读者假定，我在辨认这感觉时一向弄错。这个假定对刚才的用处毫无影响。他把它比作机器上的旋钮，乍看可以调节什么，一转才知道同机构根本没有接上。

[diary](arguments/Wittgenstein.lean#L199) 把从压力计学到的对应沿用到据 E 作报告的场合。每当我觉得该写 E 就写下它，并据此报出上升。照已给的对应，这些报告说中了血压的变化。只要已有这样一笔记录，纵使依题意把每次重认都算错，这一回的上升仍报对了。

维特根斯坦由此再看所谓的「认错」，说先前假定的错误只是表象。他接着问，凭什么在这里把 E 叫作一种感觉的标记？也许就凭它在这场游戏里的用法。为什么又说是某种特定的感觉，每次都是同一种？他最后提醒读者，眼下设定的是每次都写 E。回头看最初定名的举动，日记有了实际用途，「每次写同一记号」在这个用途中也有了内容。要用「每次认出同一种感觉」说明我怎样保证记号用得对，仍然找不到相应的那一步。

[§293 开头](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=169>) 先说，假使我只从自己的情形知道「痛」的意义，我岂不也得对别人这样说？凭什么从一个情形推广开去？接下来的答话是，别人也都这样告诉我，各自只从自己的情形知道什么叫痛。

[盒中甲虫](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=170>) 把这项答复保留下来。每人都说，自己只凭看自己盒里的东西，才知道什么叫甲虫。谁也看不到别人的盒子。里面可以各不相同，还可以不断变化。若「甲虫」一词在这群人之间仍有用处，维特根斯坦说，这用处就不是指称一件东西。盒子甚至可以空着。照物件与名称的关系构造感觉表达的语法，物件本身反而可以从这种说明中约掉。

[boxes](arguments/Wittgenstein.lean#L214) 从盒中物怎样变都不影响这项用法说起。既然空盒也是容许的情形，就让盒子一概空着，原先凭其余条件得到的结果逐项保留。这就是约去盒中物的一种写法。各人看不见别人的盒内是原例的一项安排，证明还另外用到了盒内变化不影响玩法这个条件。

到 [§§303–304](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=173>)，对话者要他承认，确实在痛而有痛的表现，同没有痛却有这种表现，两者有别。他回答，再没有比这更大的区别了。对方才接着指责他把感觉化为乌有。维特根斯坦说，一个无从对它说出任何东西的「某物」，在这样的说明中同「无」能起一样的作用。他要放弃的是这套语法。

## 说出思想、期待和意向

[§§329–332](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=181>) 让读者说一句「笔尖大概钝了。唔，唔，还能用」。先边想边说，再漫不经心地说一遍，然后不用话只想这个思想。维特根斯坦说，可以检查笔尖，皱皱脸，带着无可奈何的神情接着写。这些动作在此处能让人看出所想。若把那句话用心说出来，却不必一面说一面做这些动作。

§332 换成歌唱。有表情地唱一遍，然后停下歌声，只重复方才的表情。确有东西可以重复，譬如身体的摇动、呼吸的快慢。这也是前面「带着理解说一句话，再单做伴随说话的那件事」的难处。即使有时把伴随说话的某个心理过程叫作「想」，那份伴随物却不叫作「思想」。

[§458](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=223>) 说命令和照办的联系是语法上的。发令说「做这件事」，做这件事就叫作照令行事。§459 写道，可以把口令转成一句话，示范出来，或者直接去做。到 §460，执行命令的人试着给出理由，「你说拿一朵黄花来，我听了这话，这一朵使我感到满意，所以我就把它拿来了」。发令者会回答，自己可没有叫他把听了这句话以后会使他满意的那朵花拿来。这里拿来说明为什么挑中这朵花的感受，若写进命令规定要拿的东西里，连命令也改了。

[§§580–583](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=256>) 再看期待从怎样的情境中生出来。正等着爆炸，低声说「马上就开始了」。这句话和语调可以流露此刻的感受，所说的内容却没有描述这种感受。

[§§621–622](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=269>) 提出一个问题。从「我抬起手臂」这件事里减去「我的手臂升起来」，还剩什么？平常抬起手臂，多半也说不上在尝试抬臂。[§627](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=271>) 把两种说法放在一起。开头都说我打定主意五点拉铃。接下去说，五点钟响了，我的手臂就做出这个动作。换个说法，五点钟响了，我就抬起手臂。前一种说法简直叫人想添上一声「瞧！」，仿佛我等着看自己手臂怎样动。自己举臂时，偏偏没有这声惊叹。[§659](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=280>) 又说，告诉你我当时打算做什么，是想让你多知道一点关于我的事，所说的超出了当时发生的事情。§660 还把「我当时想说……」同「我那时可以继续下去」的语法相连。回想当时的意向，同回想当时懂得怎样接着做，彼此颇为相近。

同一个等爆炸的例子在[《纸条集》§§53–57](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=20>) 展开得更细。我盯着书读不进去，显得心不在焉。听人问起缘故，我说我正等着爆炸。若这句话描述的就是这些举止，等爆炸和等一个特定信号的过程怎样分开？两个信号只稍有差别时，又怎样分开？若把举止看作伴随的现象，另说期待是一种特殊的精神过程，维特根斯坦就又追问，经历它的我怎么知道这是在等什么？

我也许会说，弄不清今天是不是只因为这次期待才这样心神不宁。在这里却不会说，我拿不准眼下这个心理状态究竟是在等爆炸还是等别的事。§53 将「我随时等着一声巨响」本身称作期待的表达。说出这句话就像指针偏转，直接指明所等的是什么。

[§§54–56](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=21>) 说到期待和满足期待的事实怎样相合。维特根斯坦先想到实体嵌进相应的空模里。试着描述两者，就它们相合的地方说，一份描述对两者都适用。[signal](arguments/Wittgenstein.lean#L559) 借这一点连起前后两节。所等的信号略有不同，表达中指明的内容也要跟着变。若两次表达指明的是同一件事，事实合于这一描述，也就同样满足两次期待。

到了 §57，眼下看见的是旁人在房里来回踱步，有人进门，他便安静下来，显出满意的样子。这才有我作出的推测，「看来他等的就是这个人」。把找到某物说成头一次揭示出自己在寻找什么，维特根斯坦说，正是照着这种从旁观察症候的办法在看自己的寻找。

## 听懂一段话和看出一个面相

[《哲学研究》§527](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=240>) 说，听懂一句话，比通常以为的更接近我们所说的听懂一个音乐主题。他问，强弱和速度为什么恰好循着这条线变化？很想回答「因为我知道这一切都是什么意思」。再问是什么意思，他却说自己说不出来。要作说明，倒可以找另一种有同样起伏的事情来比，譬如听着这里像在作结论，那里像是插进一句话。

[§531](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=241>) 把「理解一句话」用在两处。换一句话也能说出同一思想，我们懂的是两句话共有的东西。读懂一首诗时，所懂的却可以是只有这些词在这些位置上才能传达的东西。[phrase](arguments/Wittgenstein.lean#L540) 顺着「这些位置」往下读。另一句若能代替原句，总有哪一处换了词，或一句在这里已经结束，另一句还接着说。若逐处恰须用原来的词，连停在何处也相同，得到的仍是原来的那一串词。

§532 随即问，「理解」在这里有两个不同的意义吗？维特根斯坦宁可说，这些用法合起来构成「理解」的意义，因为他愿意把这个词用在所有这些地方。第二种用法里又怎样把理解传给别人？§533 叫人去看，我们怎样引人读懂一首诗，听懂一个主题。方才以插话和结论来比音乐，便是他自己举过的一种教法。§534 又把注意力带到听话的一刻。一句话这样分节、这样重读、这样听，会成为通往某些句子、图画和行动的起点。

[《纸条集》§§162–164](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=46>) 里，说「现在我听懂了」，接下去就能谈这段旋律，演奏它，把它同别的旋律作比较。听的时候，旁人也许已经看得出我听懂了。§163 提醒说，理解的迹象可以伴随聆听，却不宜把理解本身叫作伴随聆听的过程。拿理解的一种表现来说，有表情地演奏，就很难称作聆听的伴随物。要教人使用「有表情的演奏」这个说法，§164 还想到他在怎样的文化中长大，已经怎样对音乐作出反应。

[§§168–173](<https://books.wittgensteinproject.org/pdf/german/Zettel.pdf#page=47>) 问，要弄清听者是否享受音乐，我们会先问他胸口和脸上肌肉有什么感觉吗？§169 随即补问，这就等于说听音乐时没有一再出现的感觉吗？答话很明确，这些感觉尽可以有。§170 又写到读诗时浮现的感觉和表象。正是读这首诗、熟悉这种语言、格律和无数联系，才给了它们当时的分量。说不出伴随的感受，我们照样可以相信读者很享受。发现他不懂这里的某些联系，我们才会起疑。

1949 年的[手稿 Ms-144，24r–26v](<https://wittgensteinswritings.com/ms-144/>) 属于早先编作《研究》第二部分的材料。作者从「看」的两种用法开始。甲能把两张脸画得很像原样，乙却能在画里看出甲没有注意到的相似处。也可以是我自己看着一张脸，突然发现它像另一张脸。我看得出它并没有改变，却已经换了个看法。维特根斯坦把这次经验叫作「注意到一个面相」。

他从贾斯特罗取来的兔鸭图，还能把一直看见一种面相和它突然显现分开。若我从头到尾只见兔子，问起看见什么，我会说「一只画出来的兔子」。我会径直说看见兔子，连一个「现在」也用不着。26v 的藏形图里，「现在」却有了着落。方才只见树枝的地方忽然显出人形。若以精确的摹本呈现我先后所见，两张摹本却可以毫无变化。

35r–35v 比较几种说明面相的方法。双十字图的两种看法，可以轮流指向单独画出的白十字和黑十字来传达。兔头和鸭头就无法这样分别指给人看，还得认得这两种动物的样子。到了 42v–43r，维特根斯坦设想「面相盲」(*Aspektblindheit*)，逐项斟酌怎样描述这种情况。设想中的人应当仍能从几张图里挑出含有黑十字的图，却不会说「现在是白底上的黑十字了」。至于是否也看不出两张脸相似，他不愿规定。

再看《逻辑哲学论》5.5423 用过的那种立方体线图。手稿 43r 说，即使不能把线图看成立方体，也推不出他认不出这是立方体的图示，譬如施工图。在他眼里，面相不会从一个跳到另一个。这种逐项试定，维特根斯坦称为概念考察。

43r–43v 明说，这个概念的重要性在于看出面相同体验一个词的意义之间的联系。维特根斯坦先请人想想，听到同一个词连说十遍，它会不会失去原有的意味，只剩一串声音。又设想约定一种暗语，用「塔」（*Turm*）表示 *Bank*。「现在到塔那儿去！」听者听懂了命令，也照办了，用在此处的「塔」仍使他觉得生疏。维特根斯坦写道，这个词还没有「取得」这个意思。听懂吩咐并照办已经做到了，词在这个场合听起来怎样，还有话可说。

## 白色、透明和图中的亮度

[《关于颜色的札记》第一部 §§1–2](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=6>) 让同一句「这个比那个亮」去做两种事。报告两件东西眼下的亮度关系，好比比较两根棍子的长度。说两个色调在明暗次序中的位置，好比比较两个数。前者是外在的关系，随时间而定。后者是内在的关系，所说不限于某一时刻。《逻辑哲学论》[4.123](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=117>) 就曾拿两种蓝之间的明暗关系举内在关系的例子。

札记接着摆出一幅画。画中蓝天照亮白纸，天比纸亮。调色板上，白色却是最亮的颜色。[sky](arguments/Wittgenstein.lean#L579) 依次把「亮」放回各自比较的东西上。天比纸亮，仍可说蓝色比白色暗。白色比蓝色亮，也不等于画中那张纸就比天亮。同一句式里，先后填进去的是画中的天和纸、调色板上的蓝与白。[第一部 §32](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=13>) 说，有些话就在逻辑和经验的边界上使用，一时表达规则，一时表达经验。

[第一部 §§18–31](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=10>) 里，作者问，透明的东西可以是绿的，怎么却不能是白的？他把这里的任务称作研究颜色概念的逻辑。说想象不出清澈的白，也就是说不清楚这样的词要求我们画出怎样的东西。

指着纸样要一块同色的玻璃，一种办法是隔着玻璃看白物，像不像那张纸。若纸样是粉红色，玻璃可以想成有些浑浊，也可以清澈而只略带红色。透过绿玻璃看，白物也泛绿。循着这一条试想透明的白玻璃，白物仍白，黑物也得保持黑。

§25 转到电影院。有时看起来，事情仿佛发生在银幕后面，银幕本身成了一块透明玻璃。它拿掉了事物的颜色，只让白、灰、黑透过来。可是这就算给后面的东西染上白色了吗？再照别的有色玻璃看，玻璃吸收光线，东西会变暗。§30 又问，这块白玻璃也该使东西变暗吗？越厚就越暗吗？

[第三部 §§136–138](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=53>) 再试一遍。§136 只画白底上的黑图。照刚才的类比，黑仍黑，白仍白，隔着玻璃看，图画丝毫不变。§137 又设想，其余颜色一概显成深浅不同的灰，整个景象就像一张照片。[glass](arguments/Wittgenstein.lean#L600) 把两节放在一起。即使添上照片的效果，白纸和墨迹逐处都还是原来的颜色，所以整幅黑白图案同先前一样。第一部 §47 说，透过一种介质看黑白棋盘，棋盘这样原样保留，哪怕别的颜色都减了彩度，也不会就称这种介质为白色。第三部 §137 追问，为什么该把它叫作白玻璃？§138 把「透明的白色物体」同「正二边形」放在一起，问两种构词是不是同一回事。

[第一部 §§49–50](<https://books.wittgensteinproject.org/pdf/german/Bemerkungen%20%C3%BCber%20die%20Farben.pdf#page=15>) 让读者看身边两处地方。在一种意义下，我看这两处同色。放在各自的环境里，一处却显成照明不好的白，另一处显成照明好的灰。维特根斯坦在这里特意加了一句，这些话说的是「白」和「灰」的概念。

§50 紧接着写眼前一只涂着亮白漆的桶。高光处比桶身其余部分亮得多，桶面还有些地方朝向光，有些地方背着光。要说「我实际看见的是一种浅灰」，他觉得很荒唐。桶面看上去并没有换过颜色。[contextLevels](arguments/Wittgenstein.lean#L625) 顺着两节先后对照。前一回，局部同色的两处放在各自的环境里可以显出不同颜色。后一回，光亮有别的地方仍显为同色。作者特在括号里提醒读者，所谓同色，说的正是看起来也同色。

## 确信、查证和门轴

[《论确实性》§§1–10](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=5>) 从「如果你知道这里有一只手，我们就把其余的全都承认下来」着笔。若还拿不准，§3 说可以请对方凑近些看。[§§13–15](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=7>) 把摩尔所说的「我知道」分开来考察。由他知道这里有手，能推出这里有手。由他诚心说「我知道」，还推不出他知道。[§23](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=9>) 设想我不清楚对方的双手有没有被截去。听他保证双手都在，我信得过他，也认定他有机会亲自查明，譬如两臂已经没有被毯子和绷带遮住。说物质对象也许根本不存在的人，恰恰不肯承认这样就能查明。§24 因而提出，要先问这样的怀疑是个什么样子。

[§§94–99](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=24>) 把世界图景说成我们据以分辨真假的、承袭而来的背景。河里水流，河床也会移动，河岸有处是硬石，有处是沙。§98 特意说同一句话可以一时是拿经验来检验的对象，一时作检验的规则。河水在河床里的流动与河床自身的移动仍有分别，即使两者之间没有一条尖锐的分界。

[§115](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=28>) 说，要怀疑一切，连怀疑都无从着手。怀疑的游戏本身已预设确信。[§§203–204](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=43>) 写到「地球在我出生以前很久就已存在」。我们承认的一切证据都指向这句话。再问这句话是否一定与事实世界相合，维特根斯坦一度写道，倒是它给我们看什么叫作「相合」。札记这里还有《逻辑哲学论》的括注。§204 把为证据申述理由的尽头落在支撑语言游戏的行动上。

[§§341–345](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=67>) 把某些免于怀疑的命题比作门轴。门要转，轴得稳住。§343 特意分开这种情形和我们没有余力一一查明、只得姑且假定的情形。接着有了一个问句，「你现在看见什么颜色？」我要借回答知道那儿此刻是什么颜色。正这样问的时候，我不能同时还在怀疑对方懂不懂德语、有没有存心骗我，自己记得的色名意思靠不靠得住。

[report](arguments/Wittgenstein.lean#L252) 沿着答话读回去。听见一个德语色名，我记得这个词的意思。对方也照这个意思用词，并且如实说了自己所见。这样，对这个回答仍然容许的种种理解，在对方看到了什么颜色这一点上都相合。要由此再断定那里实际是什么颜色，还涉及此刻的知觉是否可靠。把所凭靠的几个条件逐项写出，便可以看清问颜色时，谈话双方已经沿用着什么。

[§§358–359](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=71>) 试把这种确信叫作一种生活形式，马上在括号里自评表达得很差，也许想得也差。下一条换个说法，想把它看成在有无理由可辩护之外，仿佛属于动物的东西。[§§609–612](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=122>) 设想在我们请教物理学家的地方，另一些人会去问神谕。维特根斯坦问，若把这叫作错，岂不已在从自己的语言游戏出发反对对方的游戏？又问，这样反对是对还是错？他说自己仍会向对方讲理由，又问理由能走多远，随即写下理由到头处便是劝服，括号里举传教士劝人改宗。

[§§613–614](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=123>) 换到两个出乎意料的场面。水在炉火上冻住了，我大吃一惊，会想到可能有尚未认识的影响，把事情交给物理学家判断。若四面八方的人却都说，眼前这位相识多年的老朋友根本不叫我一直以为的那个名字，动摇的仿佛是我据以作一切判断的基础。到 §673，他仍认为「这里不可能搞错」和「这里极难搞错」之间有时很难分清。

[§674 至末尾 §676](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=135>) 说，能列出有理由断定不会弄错的典型情形，给不出一般的刻画。当事人几天前才从美国飞到英国，或此刻正坐在桌边写字。对话者问，即使在这类事上不会弄错，我有没有可能正在麻醉中？若麻醉已使我失去意识，我此刻就没有在实际说话和思考。

[§383](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=75>) 已经写过，拿「也许我在做梦」作论据，连说出这句话、这些词有意义，也都在梦里。§676 末尾又写「我不能当真设想自己现在在做梦」。[翻到末页](<https://books.wittgensteinproject.org/pdf/german/%C3%9Cber%20Gewi%C3%9Fheit.pdf#page=136>)，两次说话都发生在梦里。梦中说「我在做梦」，即便旁人真能听见，维特根斯坦说，也和梦中说「下雨了」而外面确在下雨一样，谈不上说得对。即使这个梦果真同雨声有关，判断也一样。

[sleeping](arguments/Wittgenstein.lean#L648) 把前一句的「当真」（*im Ernst*）和后一句的「说得对」（*recht haben*）接起来读。若说得对须先有一项当真的断言，两句话所说的情形虽然都恰好属实，仍不足以算作两次说对了。原文一头保留梦中可以真的发出声音，另一头保留外面的雨声可以入梦。梦中所说的同实情相合，与梦者当真作了一个正确的判断，在这页的两句话里便分得开了。
