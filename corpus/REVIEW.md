# 原文对读与证明范围

[回译盲测及反例](SEMANTICS.md) · [4,737 条回译评阅](NUMBERED_REVIEW.md) · [读本 548 条回译](READER_REVIEW.md) · [4,391 条基础声明逐条索引](data/reading_index.csv) · [56 个原文案例](READINGS.md) · [康德](KANT.md) · [黑格尔](HEGEL.md) · [弗雷格、罗素、维特根斯坦与卡尔纳普](LANGUAGE.md) · [康德专论 23 项对读](../studies/kant/correspondence/Index.md)

一段文字可能在交代例子、转述异议、限定某一主张，或引出下一个困难。读者可先看作者的上下文，再看哪一步使用了模型的约定。若两种情形可以说明一项区别，仍须另查作者是否声称这些情形已经穷尽可能性。引用另一部著作时应指出它在这里提供的论据、异文或解释根据。

## 逐条索引怎样读

索引中每行对应一条基础声明。沿 `reading_note` 进入[中文逐条核读](notes/README.md)，可同页看到原文定位、上下文、回译、适用条件和证明。沿 `argument_in_context` 回到该作者的[整篇论述](systems/README.md)。`essay_paragraphs` 列只记正文直接引用这条声明的段落，`earlier_reading` 保留早期选读的入口。`archived_locator` 是原有定位，新订的版本、页号或节号列在 `location`。有些辅助引理服务于多处论证。[1150](notes/entries/05-Enz.md#1150) 单列数学步骤，使用它的证明可在 [proofs.csv](proofs.csv) 的 `called_by` 栏追查。

条目编号沿用旧版。随命题更换的 Lean 名称见[修订对照表](REVISIONS.md)。涉及含义的修订也进入了 Lean 的定义、声明和证明，见[校订说明](EDITORIAL.md)。`make verify` 对照编译后的类型、依赖、标准公理和符号式。另查[七章的 346 条](chapters/README.md)、[读本的 548 条](systems/README.md)、[校读证明](notes/axioms.csv)和各次回译记录。索引的生成程序见 [reading_index.py](tools/reading_index.py)。

## 读例

**卡尔纳普《世界的逻辑构造》§§11–12，原页 13–14。** [原文](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=24)从箭头图走到任意编号的有序对清单，再由清单画回图。读者因此知道结构描述保留了什么。[symmetry_iff](PhilosophyLean/Carnap.lean#L34)在双射给定时沿着一条边和反向边检查对称性。卡尔纳普把哪些形式性质足够确定结构留给具体研究。[第二条证明](PhilosophyLean/Carnap.lean#L48)选取有自环与无自环的两个例子，只排除单凭对称性确定结构的猜测。

**麦克法兰《评估敏感性》第三章，原页 63–66。** [例 24–28](https://www.johnmacfarlane.net/reltruth.pdf#page=80)用苏格拉底坐着说明同一个时间参数在句中能承担哪些作用。now 把求值时间移到使用时刻，设想的词 noy 则移到评估时刻。[第一条证明](PhilosophyLean/Contemporary.lean#L39)要求坐姿确有变化，才有真值变化的见证。[第二条](PhilosophyLean/Contemporary.lean#L57)检验两个时刻重合的特例。[第三条](PhilosophyLean/Contemporary.lean#L61)是编者关于怎样区分这两种算子的推论。读到例 27–28 的复合句，还要看外层时间算子改动了哪个参数。

**韦瑟森《知识与人的关切》§§9.6–9.7。** [作者版](https://brian.weatherson.org/kahis/evidence.html)先考察推到四英里的结论能否继续充作根据，随后谈到遗忘。一个人由 A 得知 B，后来只记得 B，又得知 C，仍可据此断定 B 和 C。[增补证明](Passages.lean)分别考虑可用根据限于 A、B 和另有其他根据的场合。后一种情形只允许断言有某项不同于 A 的根据。原有 [C56](READINGS.md#c56) 考察的是刚推出的结论能否复用。

**维勒曼《道德相对主义的基础》第二章，原页 5–21。** [原书](https://doi.org/10.11647/OBP.0086)开篇写学生自述课后走上前去找教授。学生还坐在电脑前。维勒曼追究这个「我」同画面上的动作有什么关系。熟练的玩家借化身行动，意向里已经略去了按键的细节。说到玩家自述害羞时，他要说明虚拟身体怎样同真实心灵结合。在 [C51–53](READINGS.md#c51) 中，第 52 条把从外表和举止推到性情所靠的类比单列为前提。第 53 条与[附证](Passages.lean#L145)分别说明两种自我构想的对象和自述中所指的身体。
