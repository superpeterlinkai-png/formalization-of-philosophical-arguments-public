# 校读证明逐条读法

[逐条核读与版本校记](README.md) · [Lean 输出](types.jsonl) · [公理依赖](axioms.csv)

维勒曼写医生和护士时，先给出说手术室就送去手术室的情形。医生若改说化验室，护士也会照办，还须另有根据。[两种可能的反应](companion/VellemanStudy.md#s3)把已知的安排保持不变，只在化验室这一项给出两个答案。可回到[预告与传记的原段](VellemanStudy.md)查看作者的条件与校读所添的条件。

共 1,219 项。750 项在 Lean 源文件中注明所补的原编号，其余 469 项由校记的论证引出。每页依声明顺序列出中文回译、适用条件和 Lean 读出的命题。同一原段可能需要多次计算、引理或反例，计数按证明声明。

公式取自 Lean 4.8.0 的 `#check @定理名`。花括号标出可由 Lean 补出的参数。默认印法还会隐藏可以推知的实参。例如[测量比的两个关系](companion/Ratios.md#s13)，展开后可见它们都取自然数作载体。可在各式下方展开同一声明开启 `pp.explicit` 后的读数，其中还可见相等关系两边的类型和运算使用的实例。出现 ⋯ 时，Lean 略写了证明项，可再查声明。模型里的例子、试改和必要条件都依各篇交代的取法来读。

| 校记与原典位置 | 回译、公式与 Lean 证明 | 条数 | 关联编号的条数 |
| --- | --- | ---: | ---: |
| [《道德经》　万物的生成、百姓的生活与王弼的读法](DaodejingStudy.md) | [DaodejingStudy](companion/DaodejingStudy.md) | 30 | 0 |
| [宋明理学　周敦颐、张载、朱熹、王守仁的著述与讲学](SongMingStudy.md) | [SongMingStudy](companion/SongMingStudy.md) | 19 | 0 |
| [韦瑟森　内在性质的组合与真度的次序](WeathersonStudy.md) | [WeathersonStudy](companion/WeathersonStudy.md) | 12 | 0 |
| [《论语》　师弟之间的问答、礼的实行和从政的条件](AnalectsStudy.md) | [AnalectsStudy](companion/AnalectsStudy.md) | 11 | 0 |
| [马克思　再生产表的前后两年与利润的计算基数](MarxStudy.md) | [MarxStudy](companion/MarxStudy.md) | 7 | 0 |
| [莱布尼茨　睡者的状态与两栏的相应](Leibniz.md) | [Leibniz](companion/Leibniz.md) | 5 | 0 |
| [休谟　颜色的次序、未具名的死讯与探病时见到的征象](Hume.md) | [Hume](companion/Hume.md) | 13 | 0 |
| [斯宾诺莎　事物的持续、立约与表决、爱神和理解情感](Spinoza.md) | [Spinoza](companion/Spinoza.md) | 15 | 0 |
| [笛卡尔　两道虹弧的细表与内接三角形](Descartes.md) | [Descartes](companion/Descartes.md) | 7 | 0 |
| [亚里士多德　虹的弧、锯的材料与呼吸的条件](Aristotle.md) | [Aristotle](companion/Aristotle.md) | 9 | 0 |
| [胡塞尔　大小关系与判断的主词](Husserl.md) | [Husserl](companion/Husserl.md) | 3 | 0 |
| [康德　刑罚的归算、幸福的份额与钟声](KantStudy.md) | [KantStudy](companion/KantStudy.md) | 8 | 0 |
| [康德的版本异文、转录与推理条件](Kant-editions.md) | [KrV](companion/KrV.md) | 16 | 12 |
| [康德的版本异文、转录与推理条件](Kant-editions.md) | [KpV](companion/KpV.md) | 8 | 7 |
| [康德的版本异文、转录与推理条件](Kant-editions.md) | [KU](companion/KU.md) | 13 | 13 |
| [黑格尔　次切线的作图与按序背诵](HegelStudy.md) | [HegelStudy](companion/HegelStudy.md) | 7 | 0 |
| [黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记](Hegel-editions.md) | [PhG](companion/PhG.md) | 18 | 18 |
| [黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记](Hegel-editions.md) | [Enz](companion/Enz.md) | 23 | 22 |
| [黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记](Hegel-editions.md) | [GPR](companion/GPR.md) | 23 | 20 |
| [黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记](Hegel-editions.md) | [WdL](companion/WdL.md) | 49 | 47 |
| [弗雷格　概念的外延、证明的转写与反射构图](FregeStudy.md) | [FregeStudy](companion/FregeStudy.md) | 14 | 0 |
| [《算术基础》引文校读　加法、数列和复数的相等](Frege-editions.md) | [Frege](companion/Frege.md) | 51 | 49 |
| [弗雷格的量域与关系合成的交换律](Magnitudes.md) | [Magnitudes](companion/Magnitudes.md) | 93 | 0 |
| [罗素　记号与先后关系](RussellOrder.md) | [RussellOrder](companion/RussellOrder.md) | 3 | 0 |
| [罗素《数学哲学导论》与所引原书的公式校读](Russell-editions.md) | [Russell](companion/Russell.md) | 74 | 74 |
| [直线上缺一点，数里缺一个根](Cuts.md) | [Ratios](companion/Ratios.md) | 30 | 30 |
| [直线上缺一点，数里缺一个根](Cuts.md) | [Dedekind](companion/Dedekind.md) | 40 | 40 |
| [从有限子类到无穷进列的两次选择](Selections.md) | [Selections](companion/Selections.md) | 87 | 87 |
| [两列正整数的排列与序数运算](Powers.md) | [Exponents](companion/Exponents.md) | 22 | 22 |
| [两列正整数的排列与序数运算](Powers.md) | [Decimals](companion/Decimals.md) | 17 | 17 |
| [给两个稠密的表配号](Continuity.md) | [Cantor](companion/Cantor.md) | 43 | 43 |
| [说到“三”时一道闪电](Instants.md) | [Instants](companion/Instants.md) | 43 | 43 |
| [罗素的函数极限和连续性](Limits.md) | [Limits](companion/Limits.md) | 27 | 27 |
| [齐美洛的良序证明与罗素的乘法公理](WellOrder.md) | [Zermelo](companion/Zermelo.md) | 26 | 26 |
| [齐美洛的良序证明与罗素的乘法公理](WellOrder.md) | [Hartogs](companion/Hartogs.md) | 33 | 33 |
| [罗素的蕴涵推理与尼科德的单一原始命题](Deduction.md) | [Nicod](companion/Nicod.md) | 33 | 33 |
| [罗素的蕴涵推理与尼科德的单一原始命题](Deduction.md) | [Implication](companion/Implication.md) | 12 | 12 |
| [罗素的归纳证明与命题函数的范围](Functions.md) | [Functions](companion/Functions.md) | 63 | 63 |
| [《物的分析》中的事件组与点](Points.md) | [Points](companion/Points.md) | 42 | 0 |
| [维特根斯坦　两格的译法与查表的箭头](WittgensteinStudy.md) | [WittgensteinStudy](companion/WittgensteinStudy.md) | 9 | 0 |
| [《逻辑哲学论》　字母、真值根据和连线的几处异文](Tractatus.md) | [Tractatus](companion/Tractatus.md) | 32 | 0 |
| [卡尔纳普　从物理条件到感觉、从测量到推论](CarnapExamples.md) | [CarnapExamples](companion/CarnapExamples.md) | 4 | 0 |
| [卡尔纳普　把外延记号译回去](ExtensionSigns.md) | [ExtensionSigns](companion/ExtensionSigns.md) | 17 | 12 |
| [卡尔纳普的相似圈、质类和视野位置](Aufbau.md) | [Aufbau](companion/Aufbau.md) | 15 | 0 |
| [麦克法兰　预言中的历史、身高的门槛与说话的人](MacFarlaneStudy.md) | [MacFarlaneStudy](companion/MacFarlaneStudy.md) | 12 | 0 |
| [麦克法兰的评估语境、撤回与态度内容](Assess.md) | [Assess](companion/Assess.md) | 24 | 0 |
| [布兰顿　知觉的来历、承诺的撤回和序列中的推论](BrandomStudy.md) | [BrandomStudy](companion/BrandomStudy.md) | 13 | 0 |
| [布兰顿的火柴例子与理由的重查](Brandom.md) | [Brandom](companion/Brandom.md) | 8 | 0 |
| [维勒曼　医生的预告、护士的传记与合作的起点](VellemanStudy.md) | [VellemanStudy](companion/VellemanStudy.md) | 10 | 0 |
| [维勒曼的交往条件与韦瑟森的决策表](Inquiry.md) | [Inquiry](companion/Inquiry.md) | 26 | 0 |
