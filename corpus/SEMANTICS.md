# 回译与语义核对 · Checking the reconstructions

[原典、释义、公式与 Lean 的独立双评](review/README.md)按对应层次统计九组修订稿。下文保留各轮评阅时的版本和范围。

[56 条逐项对读](READINGS.md) · [康德的 21 项命题与 23 条论证](../studies/kant/correspondence/Index.md) · [原始评阅记录](data/back_translation_review.json) · [Lean 范围检验](TranslationTests.lean)

## 原书、回译与证明分别核对

[《道德相对主义的基础》首批修订的 12 处](REVISIONS.md)在旧题本中都曾两次获判相符。当时的题面只有公式、中文和定义摘录。中文可以把模型中多加的条件全部复述准确，原书却没有提出这些条件。读者可从[维勒曼篇](systems/Velleman.md)回到所据书页，沿[修订表](REVISIONS.md)逐项看哪些条件来自原书、哪些是为推演所作的取舍。原题面上的评语保存在评阅档案里。

[《精神现象学》第四章](systems/Hegel.md#生命欲望和自我意识的承认)重写了 46 条编号命题和 2 条附证。第五至第八章又改写了 58 条编号命题和 4 条附证。原第 0824 条把在物的形式中认出自身的活动，改写成凭作品可以辨出制作者。现行第 [0824](notes/entries/04-PhG.md#0824) 条保留劳动者自己给物赋形、形式持存和认出自身活动的条件。两种命题各自的变量和前提见[版本记录](data/revisions.jsonl)。

在[第 452 段](notes/entries/04-PhG.md#0882)里，黑格尔先说亲属从毁坏中夺回死者，随即用 *oder besser* 改说，因毁坏不可免，亲属自己接手毁坏这件事。若只把开头半句译成阻止毁坏，公式和回译可以完全吻合，仍会错过这次改口。第 0882 项取改说后的句子，保留安葬使有意识的活动参与自然终结这一步。

[《哲学科学全书》](notes/entries/05-Enz.md)的 [C16–C18](READINGS.md#c16) 旧式要求三个单值函数轮流作用，从任一处出发都逐项复原。这样的条件确实推出三者为双射。第 17 节说的是思维起初所取的立场应当成为科学的最后结果，第 574 节则说逻辑的普遍性已经在具体内容中得到证实。第 189 节中，第一格的两个前提分别在第三格和第二格中得到中介。第 577 节回指前两次推论，称它们为自知理性的两种显现。新证明分别追踪同一立场、同一对规定和这两次回指。旧题本所判的相符仍指原来的函数式。

[《法哲学原理》](notes/entries/06-GPR.md)依原书次序列 249 组，含 288 条编号命题。第 [1362 条](notes/entries/06-GPR.md#1362)的旧题把一单位劳动报酬当作一单位增产，又预设一个直接给付的上限。核读初印本第 232–233 页时撤去这两个条件，重写了第 245 节所列的两种办法和各自后果。第 [1363 条](notes/entries/06-GPR.md#1363)把第 246 节的「寻找」保留为行动，结论不含找到消费者的断言。论文 C20 和 C21 与这两项共用证明。评阅表按当时展示的旧式计分。

[布兰顿的第 3771 条](notes/entries/13-Brandom.md#3771)把第 61 页的两段推论分开。原文明确排除塞拉斯持有其中一个前提。Lean 所验证的仍然包括给定该前提能推出什么。要辨明谁主张这一点，还须看引文前后的转述和评议。[第 3944 条](notes/entries/13-Brandom.md#3944)保留布兰顿自己的解释所限的单称用法。两条都在[修订表](REVISIONS.md)中。

[韦瑟森第 4298 条](notes/entries/15-Weatherson.md#4298)的旧式把第 n 层以内成立写进了层数定义。第 232 页的异议关心能否到达让 A 严格占优的收益状态。新版从表 9.5 的信号取值求出相邻收益之差的上限，构造下一层确实走到负收益的路径。相邻只要求信号相容。这个补算不能确定帕尔温知道哪些事实，也没有替她指定实际的信号。第 [4284–4287 条](notes/entries/15-Weatherson.md#4284)按第 227 页的行动规则计算概率，另列第 231 页的印式与差额。

[麦克法兰第 3708 条](notes/entries/12-MacFarlane.md#3708)所据的印本第 265 页在 FAK 的真值条件中写 *some*，紧接的雨例用 *every*。若现有信息既容许下雨又容许天晴，前一种读法真，后一种假。第 266 页注 20 的推导再用 *some*，同页例 34、35 的等值说明也支持存在读法。两种量化各自导致的结果可在证明中核对，选择的根据在书页上。

[609 条的后续判读](FOLLOWUP_REVIEW.md)包括 547 条改过的题面和 62 条首次参加成对评阅的题面。600 条两次均判回译与公式相符，9 条出现差异或疑点。下文各项比例的分母是相应版本的题目。它们只计中文与公式的合读结果，不能据此给原典解释计算正确率。

## 两次均判一致的比例

[按原编号合并两轮判读](RETAINED_REVIEW.md)，最初的 4,737 条回译有 **4,419 条（93.3%）两次都判一致**。另有 180 条两次都判有差异，8 条两次都存疑，130 条两次的判断不同。若统计两次作出相同判断的比例，前面三类都要计入，得到 4,607/4,737（97.3%）。换上早先改过的 250 条，两次都判语义一致的变成 4,551 条（96.1%）。这些数值按所评版本保留。此后再改动的回译在报告中与旧稿并列。

## 同题两次判读

[逐项报告](REPEATED_REVIEW.md)保留 1,240 组题面和 2,480 份判词。每组的公式和中文，交给两个分开的同模型会话。各题保留判为一致、有差异或存疑的具体理由。给同一条换回译或换公式时另换评阅会话。

* 原编号里曾改过回译的 250 条，在这次复评中，旧稿有 117 条两次都判一致，修订稿有 249 条。两稿都获两次一致的有 116 条。第 2179 条修订稿仍以「上述」指代条件，单独阅读时有一次存疑。现行文字已把条件展开。这批按是否曾修订选出，不能用来估计全书的提高幅度。
* 《道德经》《论语》和宋明四家当时送评的 157 条中，152 条两次都判一致。重读这三组原文后，[112 条的公式已更换](REVISIONS.md)，其余 45 条沿用原式。读本当时送评的 548 条中有 530 条两次都判一致。另有 35 条特意换成有 Lean 反例的公式，均两次辨出差异。上述统计保留送评时的题面。
* [〈阳货〉的「性相近也，習相遠也」](../catalog/texts/Analects.md#lyu-033)一条，旧公式在同一把量尺上先后比较两人，两次评语都指出旧回译漏了比较的方向。重读本章时，还须检查量尺本身的根据。原句在说性相近、习相远，未说二人之中谁的性或习在上。新式把「近」「遠」分别用于性和习，仅从「相遠」推出所习有别。

## 4,737 条编号命题的评阅

[逐书结果和修订](NUMBERED_REVIEW.md)把原来 4,391 条基础命题与七章 346 条主命题逐一交给 25 个分开的同模型 AI 会话。**修订前 4,625 条判为相符（97.6%），103 条有差异，9 条存疑**。每条只评一次。评阅时能查定义摘录，未给原段和范围说明。这个分母适合回答「这些中文回译有多少条被判为保留了所给公式的意思」。它不衡量原文诠释的准确率。现行回译改动后仍保留旧判词。

[第 4071 条的旧题面](NUMBERED_REVIEW.md#4071)给了两组时间记录。回译把旧证明里举例时的先后带进了只涉及重叠的命题。[现行第 4071 条](notes/entries/14-Velleman.md#4071)依第 121–122 页改写的发言，保留发言者得知结果以后还继续发言的条件。[演说者何时获悉表决结果](notes/Inquiry.md#在话说完以前获悉表决结果)再将 *they coexist* 和 *after having realized* 分别写出。获悉的时刻若恰是说完最后一句的时刻，知道结果与发言在时间上重叠，得知以后却已没有发言。

## 校记里的公式怎样取得

[校读证明逐条读法](notes/COMPANION.md)把声明、中文回译和适用条件排在一起。[康德论改过的苦](notes/companion/KantStudy.md#s2)中的 `person` 只认当事人。把它换成 `id` 后，还须保留他是作为旧人还是新人来看的标记。同一份记录在两个要求下结果不同。哪一处在说心术，哪一处在说同一当事人，可循[校记](notes/KantStudy.md)读《宗教》AA VI 74 及长注。

校记的公式直接取 Lean 4.8.0 为每项证明报告的类型。运行 `python3 -B tools/check_notes.py`，会逐文件复核证明、公理依赖、声明顺序、命题文本和对照页，并核实所引编号存在。另写的中文和每处解释仍须回原段判断。由同一处原文引出的辅助引理与试改各按一条计，不作独立的原文样本。

[测量比的同一性](notes/companion/Ratios.md#s13)说明通常的显示会省去什么。四个数 a、b、c、d 属于自然数，测量关系又取在哪一域上，是两件事。普通显示只写 `measures a b`，展开隐含参数可读到 `@Recheck.Ratios.measures Nat`。因此中文须写明关系也在自然数上取。离线读本里可以逐项展开，[35 条正文检验和 4 项分章附证](systems/VARIANTS.md)也保留了两种显示。

[校读证明的两轮复核](COMPANION_REVIEW.md)中，首批 1,188 条有 880 条两次都判一致（74.1%），有 1,115 条两次给出相同判词（93.9%）。后一个数包括 227 条两次都判有差异和 8 条两次都存疑的记录。旧题本用普通显示。2684 号下关于可化归性的证明，原句把一个已构造出来的反例写成了假设句，改句明说这个例子里可化归性失败。可循记录对看原句和现行文字。

## 从声明追到它用的定义

例如[弗雷格第 689 式的重构](notes/Magnitudes.lean#L364)要证同一量域里的两项复合可交换。读 `positive P` 要展开它对这个关系族的要求。读证明又要看 `MinusOne.archimedean` 怎样从边界条件取得阿基米德性质，[再看](notes/Magnitudes.lean#L356) `MinusOne.full` 怎样用它和细分条件。前一个问题在命题本身，后两个见于证明项。[声明索引](data/terms.jsonl)分开记录这几类引用。[离线读本](systems/Reader.zip)中能从命题读定义，也能从定义回查用过它的命题。复查工具直接读取 Lean 检验后的表达式，参见 [terms.py](tools/terms.py)。引用关系只能指出解读这一步须看的定义或证明。关系族的公设怎样取自书中，仍须对读[该卷校记](notes/Magnitudes.md)。

## 怎样读一条记录

[逐条核读](notes/README.md)把一个段落里的发言者、例子、推导和异议放回上下文。[十七篇读本](systems/README.md)沿著述追溯概念和论证的变化。读到一个重构，可以从原典位置进入本段，读回译时核对条件限制谁，前后两次所指是否须是同一对象，原句说的是可能、应当还是已经发生。再看 Lean 声明中写了哪些条件，证明为满足存在量词具体选了什么。

**康德，A115–117 及 A117 注**　康德在此谈分散的经验意识归属于一个意识的条件。[C01](READINGS.md#c01) 已假定一个主体统摄所有经验意识。首稿把另一条归属规则也只说成对这个主体成立。公式却对任意主体要求这条规则。只对选定的主体要求它，仍能推出同一结论。设一个意识归于两名主体，其中只有一名能把相关表象算作自己的，便可分开这两种前提。[前两项证明](TranslationTests.lean#L16) 给出推导和反例。[第三项](TranslationTests.lean#L38) 另检验结论中换置量词会丢掉什么。原段关于综合的论证仍在这个模型的前提之外。

**黑格尔，GW 11，44–45**　[有与无](READINGS.md#c24) 各已过渡到对方。黑格尔接着写一方直接消逝在另一方中。原证明给两处名称都配了空内容。把证明中选的例子写进命题，就会误以为公式要求内容为空。[另一个见证](TranslationTests.lean#L49) 给两处同一个非空内容。即使只许连接内容相同的位置，两个方向的过渡仍可同时具备，也可同时缺少。单从内容相同还读不出原文所说的运动。

## 中文回译的首次盲测

[C51–C53](READINGS.md#c51) 已重写。初次评阅所见的三条谈性情何时养成，使用的是另拟的采样模型。新版分别讨论玩家通过化身行动、从举止推想性情的类比和同一心灵的自我构想。下表保留初次评阅的题面与分母。可循编号 4087、3958、4088 查[旧式、现式和两版回译](data/revisions.jsonl)。

两个隔离的同模型 AI 会话各自收到乱序的 56 对符号式和中文回译，可以查阅定义。评阅者看不到原段解读、改动表或对方评语。32 条两边均见原样文本，另 24 条各有一边看到故意改动的回译，两边各分到 12 条。每次可选一致、有差异或存疑。公开记录保存了当时的文字、置换、顺序、判断和理由。

| Measure before revision | Count | Rate |
| --- | ---: | ---: |
| Unaltered presentations rated equivalent | 87/88 | 98.9% |
| Cases with all available unaltered ratings equivalent | 55/56 | 98.2% |
| Deliberate edits identified | 24/24 | 100.0% |
| Identical ratings on shared unaltered pairs | 32/32 | 100.0% |

Uncertain ratings 0. Revised after review C01.

按案例计，55 条在得到的原样评阅中均判为一致。另 1 条是 C01。修订保留在原始记录的 revision 字段里，未重算成绩。C01 的另一份试题还故意交换了结论中两个量词的次序，评阅者也识别了这个改动。用表中的 88 次呈现作分母，会让重复评阅的 32 条获得双倍权重。

这次只比较选集回译与符号式。两次会话可能共有盲点，设计出来的改动也不能代表自然发生的全部误读。55/56 只计当时的选集，不外推到 [4,737 条编号记录](notes/README.md)、读本或康德专题。

## 后续核对

[十七位作者各抽五条](SECOND_REVIEW.md)这次保留中文，改动其中一边的公式。85 条中 73 条在所有原样呈现中均获判一致。按每一次评阅计算，原样呈现共 136 次，其中 117 次判为一致。51 条在两边都按原样出现，48 条判词相同，其中有 7 条都判有差异。两次判断相同与两次都判一致是不同的计数。

[读本逐项核对](READER_REVIEW.md)检查 548 条中文回译和各自的式子，另对照有 Lean 反证的 35 个改式。读本中许多项与上一轮样本重叠，评阅前的文字有些已经修订。各轮单列，不合并计算。

同一条命题的原文解释、公式回译和 Lean 类型分别需要文本根据、语义判断和形式检查。两次会话若都接受一种误读，仍会得到一致的判词。项目没有独立人类对全库原典解释给出的通过率。

## Reproducing the checks

From `corpus/`, run `python3 -B tools/repeated_review.py --packets /tmp/paired` to reproduce the 24 anonymous groups and their common instructions. Run `python3 -B tools/retained_review.py --packets /tmp/paired` to include 60 further groups covering the other 4,487 entries. The tool checks their assignments and exact wording against the archive. It does not ask a model to rejudge them.

Run `make check` at the repository root with Lean 4.8.0. From `corpus/`, use `python3 -B tools/numbered_review.py --packets /tmp/numbered` to reconstruct the 25 numbered packets. Use [reader_review.py](tools/reader_review.py) for the 548 readings in the essays and [review_rounds.py](tools/review_rounds.py) for the 85-item sample with the same flag. These scripts verify the original packet digests. The [review script](tools/semantic_review.py) recounts the fixed judgments and checks the current wording against the logged revisions. It never assigns semantic scores to new prose. To reconstruct a presentation, follow the reviewer's order in the JSON file. Use the baseline text and apply the specified replacement only for the named group.

The [notation reader](tools/logic_check.py) translates the 4,391 base formulas with the [15 editorial corrections](../catalog/annotations.json). For each translated proposition Lean checks the current theorem as a proof of that type. The inventory supplies namespace information. The archived signature is checked separately. Eight well-typed alterations test sensitivity to changed conditions, direction and scope. Type agreement cannot tell whether a premise captures an author's argument.

The [Kant reader](../studies/kant/correspondence/check_formulas.py) decodes the symbolic column of the 21 targets. Nineteen comparisons use definitional equality. Q14 and Q16 require both implications because the printed antecedent joins conditions which Lean takes as successive arguments. The [proof routes](../studies/kant/correspondence/Index.md) show where the premises enter. Q07 has two routes. The Third Analogy has a separate entry outside the 21.

## Chapter concordances

[The chapter concordances](../catalog/INDEX.md) pair 579 propositions with their textual locations, readings, English or Chinese back-translations, scope notes and Lean proofs. The [chapter check](chapters/check.py) elaborates each formula and checks the 583 named proofs, including four related results. The [233 Chinese philosophy entries](../catalog/CHINESE.md) have their own source readings and scope notes. Neither earlier review exercise covered these entries. The first 56-case exercise used only the base corpus. The later 85-item exercise included numbered chapter entries.

[Descartes, Principles I §§45–46](../catalog/texts/Descartes.md#dsc-022) distinguishes the clarity of pain from the judgment mixed with it. [Marx on compensation](../catalog/texts/Marx.md#mrx-025) holds the mass constant when the number of workers falls from 100 to 50 and surplus labour rises from three hours to six. [Leibniz on marks](../catalog/texts/Leibniz.md#lbn-018) allows the distinguishing mark to depend on the rival in each comparison.
