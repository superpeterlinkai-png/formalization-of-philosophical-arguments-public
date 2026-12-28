# 哲学原典形式化

[繁體中文](README.zh-TW.md)　·　[English](README.en.md)

这二十篇文章顺着原典的论证，写出作者从哪些规定出发，先前所得的结论怎样参与后面的推理。每篇把这条思路写成一组相互衔接的逻辑式，用 Lean 4 证明各步推论。文字中注明原典出处、采用的读法和推演所需的条件。

**[作品与论证导读](corpus/synthesis/README.md)**　·　[离线推导读本](corpus/synthesis/Reader.html)　·　[全库目录](catalog/GUIDE.md)

## 著作与论证

点书名读正文，展开篇首的推导图可看全篇。点作者名可查阅相关著述和原文材料。

| 作者或注家 | 著作 | 论证主线 |
| --- | --- | --- |
| [亚里士多德](corpus/systems/Aristotle.md) | [《尼各马可伦理学》](corpus/synthesis/Aristotle.md) | 诸目的的次序、人的特有工作与合乎德性的活动 |
| [笛卡尔](corpus/systems/Descartes.md) | [《第一哲学沉思集》](corpus/synthesis/Descartes.md) | 怀疑中的我、无限者的观念与清楚分明的判断 |
| [斯宾诺莎](corpus/systems/Spinoza.md) | [《伦理学》](corpus/synthesis/Spinoza.md) | 实体的唯一性、人人可以享有的最高善与理智之爱 |
| [莱布尼茨](corpus/systems/Leibniz.md) | [《单子论》](corpus/synthesis/Leibniz.md) | 单子的内在变化、世界的选择与身心的相应 |
| [休谟](corpus/systems/Hume.md) | [《人类理解研究》](corpus/synthesis/Hume.md) | 习惯形成的期待、必然联系与证言的分量 |
| [康德](corpus/systems/Kant.md) | [三大批判](corpus/synthesis/Kant.md) | 经验的条件、自由的实践实在性与自然的合目的性 |
| [黑格尔](corpus/systems/Hegel.md) | [《逻辑学》](corpus/synthesis/Hegel.md) | 从开端的纯有到经过中介而重得的直接性 |
| [马克思](corpus/systems/Marx.md) | [《资本论》第一卷](corpus/synthesis/Marx.md) | 价值的表现与增殖、剩余价值的积累和资本关系的再生产 |
| [弗雷格](corpus/systems/Frege.md) | [《算术基础》](corpus/synthesis/Frege.md) | 从等数关系到全体有限数的数 |
| [胡塞尔](corpus/systems/Husserl.md) | [《观念》第一卷](corpus/synthesis/Husserl.md) | 同一事物在各侧面的显现与充分给予的理念 |
| [罗素](corpus/systems/Russell.md) | [《数学哲学导论》](corpus/synthesis/Russell.md) | 数、后继关系和类名的消去 |
| [维特根斯坦](corpus/systems/Wittgenstein.md) | [《逻辑哲学论》](corpus/synthesis/Wittgenstein.md) | 图的配属、命题的真值条件与推论的显示 |
| [卡尔纳普](corpus/systems/Carnap.md) | [《世界的逻辑构造》](corpus/synthesis/Carnap.md) | 从相似回忆构造视觉，再将色体的三维性译回基本关系 |
| [麦克法兰](corpus/systems/MacFarlane.md) | [《评估敏感性》](corpus/synthesis/MacFarlane.md) | 评估语境中的真值与撤回断言的条件 |
| [布兰顿](corpus/systems/Brandom.md) | [《使之明晰》](corpus/synthesis/Brandom.md) | 断言的推论后果、承诺与知识归属 |
| [维勒曼](corpus/systems/Velleman.md) | [《实践理性的可能性》](corpus/synthesis/Velleman.md) | 自我理解、欲望与行动者对动机的支持 |
| [韦瑟森](corpus/systems/Weatherson.md) | [《知识》](corpus/synthesis/Weatherson.md) | 决策中可排除的情形、探究的起点与归纳证据 |
| [王弼](catalog/texts/Daodejing.md) | [《道德经》与王弼注](corpus/synthesis/Daodejing.md) | 道生德畜、万物归根与自化 |
| [孔子与弟子](catalog/texts/Analects.md) | [《论语》](corpus/synthesis/Analects.md) | 慎言慎行、行仁与正名章论政的次序 |
| [周敦颐、张载、朱熹、王守仁](catalog/texts/SongMing.md) | [《通书》《正蒙》《大学章句》《大学问》](corpus/synthesis/SongMing.md) | 学圣、气的聚散与格物致知的工夫 |

## 专题与论文

| 项目 | 内容 | 查阅 |
| --- | --- | --- |
| [哲学论证的三种表述](corpus/paper/Philosophical_Arguments_56.pdf) | 56 组原典解读、逻辑公式和 Lean 证明 | [逐条对读](corpus/READINGS.md) |
| [康德三大批判中的系统统一](studies/kant/README.md) | 21 个命题的德文出处、推导及所用前提 | [中文论文](studies/kant/preprints/kant-unity-zh.pdf) · [证明索引](studies/kant/correspondence/Index.md) |
| [记录与判断的可恢复性](corpus/paper/Recoverability.pdf) | 从给定记录恢复一项判断所需的信息 | [证明](corpus/Recoverability.lean) |

## 资料与索引

[作者专文](corpus/systems/README.md) · [中国哲学三章](catalog/CHINESE.md) · [按编号查阅](corpus/notes/README.md)

[全库检索读本](corpus/systems/Reader.zip)收录 **4,970 条**编号命题。解压后用浏览器打开 `Reader.html`，可按编号、词句或定理名搜索。

[原典与版本](catalog/SOURCES.md) · [论证关系](catalog/STRUCTURE.md) · [回译与语义核对](corpus/SEMANTICS.md) · [修订记录](corpus/REVISIONS.md)  
[Lean 工程](corpus/README.md) · [数据库](catalog/README.md) · [复现检查](catalog/GUIDE.md#本地核验) · [AI 使用与引用](catalog/ABOUT.md)
