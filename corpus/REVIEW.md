# 原文对读与证明范围

[4,391 条基础声明逐条索引](data/reading_index.csv) · [56 个原文案例](READINGS.md) · [康德](KANT.md) · [黑格尔](HEGEL.md) · [弗雷格、罗素、维特根斯坦与卡尔纳普](LANGUAGE.md) · [康德专论 23 项对读](../studies/kant/correspondence/Index.md)

一段文字可能在交代例子、转述异议、限定某一主张，或引出下一个困难。读者可先看作者的上下文，再看哪一步使用了模型的约定。若两种情形可以说明一项区别，仍须另查作者是否声称这些情形已经穷尽可能性。引用另一部著作时应指出它在这里提供的论据、异文或解释根据。

## 逐条索引怎样读

每行列出一条基础声明、声明所在行、著作、原有定位和本次能直接指给读者的对读记录。reading_note 列中有原文案例编号、所列段落直接链接的声明或已通读的短模块。open 表示尚未在这些对读文件中得到逐条定位。它也可能在相关段落中被一起讨论。每条的旧解读仍可在 [theorems.jsonl](data/theorems.jsonl) 按名称查找。档案里某项解读没有单列原文位置时，索引保留缺项。若一条辅助引理服务于多处论证，可在 [proofs.csv](proofs.csv) 的 called_by 栏追查使用它的证明。

基础声明沿用原有命题和行号，修订后的注释指出其中的解释约定。另写的 46 项证明有各自的名称，读者可以同时检查先后两种表述。运行 `make verify` 会核对 4,391 项编译后的类型显示、位置、依赖与标准公理，检查 46 项增补、独立论文的证明和本索引。类型一致无法判定原文解释是否成立。索引的生成程序在 [reading_index.py](tools/reading_index.py)。

## 读例

**卡尔纳普《世界的逻辑构造》§§11–12，原页 13–14。** [原文](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=24)从箭头图走到任意编号的有序对清单，再由清单画回图。读者因此知道结构描述保留了什么。[symmetry_iff](PhilosophyLean/Carnap.lean#L34)在双射给定时沿着一条边和反向边检查对称性。卡尔纳普把哪些形式性质足够确定结构留给具体研究。[第二条证明](PhilosophyLean/Carnap.lean#L48)选取有自环与无自环的两个例子，只排除单凭对称性确定结构的猜测。

**麦克法兰《评估敏感性》第三章，原页 63–66。** [例 24–28](https://www.johnmacfarlane.net/reltruth.pdf#page=80)用苏格拉底坐着说明同一个时间参数在句中能承担哪些作用。now 把求值时间移到使用时刻，设想的词 noy 则移到评估时刻。[第一条证明](PhilosophyLean/Contemporary.lean#L39)要求坐姿确有变化，才有真值变化的见证。[第二条](PhilosophyLean/Contemporary.lean#L57)检验两个时刻重合的特例。[第三条](PhilosophyLean/Contemporary.lean#L61)是编者关于怎样区分这两种算子的推论。原文还用例 27–28 考察嵌入时间算子时发生的变化，这三条没有覆盖那一步。

**韦瑟森《知识与人的关切》§§9.6–9.7。** [作者版](https://brian.weatherson.org/kahis/evidence.html)先考察推到四英里的结论能否继续充作根据，随后谈到遗忘。一个人由 A 得知 B，后来只记得 B，又得知 C，仍可据此断定 B 和 C。[增补证明](Passages.lean)分别考虑可用根据限于 A、B 和另有其他根据的场合。后一种情形只允许断言有某项不同于 A 的根据。原有 [C56](READINGS.md#c56) 考察的是刚推出的结论能否复用。

**维勒曼《道德相对主义的基础》第二章，原页 18–21。** [原书](https://www.openbookpublishers.com/books/10.11647/obp.0086)写到一个人穿上某种衣服，逐渐有了与这身打扮相应的举止和感受。玩家说自己害羞，对解释谁在虚拟世界中感到害羞有用。[新增证明](Passages.lean)追踪同一心灵在两具身体中的自我描述。若还要判定某种性情第一次出现的时刻，就引入了 [C51–53](READINGS.md#c51) 讨论的观察记录问题。
