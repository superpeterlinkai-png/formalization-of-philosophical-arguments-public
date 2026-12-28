# 哲学原典形式化

[繁體中文](README.zh-TW.md)　·　[English](README.en.md)

从原典中的一段论证出发，列明它的前提、推理和结论。每条记录把原文出处、中文解读、逻辑公式和 Lean 4 证明放在一起，标明形式化时补入的条件。

**[全库目录](catalog/GUIDE.md)**　·　[按编号查阅](corpus/notes/README.md)　·　[下载离线读本](corpus/systems/Reader.zip)

## 作者与原典

[十七位哲学家的著作与论证](corpus/systems/README.md)按作者成篇。各篇附原文、公式与证明的逐项对读。

[亚里士多德](corpus/systems/Aristotle.md) · [笛卡尔](corpus/systems/Descartes.md) · [斯宾诺莎](corpus/systems/Spinoza.md) · [莱布尼茨](corpus/systems/Leibniz.md) · [休谟](corpus/systems/Hume.md)  
[康德](corpus/systems/Kant.md) · [黑格尔](corpus/systems/Hegel.md) · [马克思](corpus/systems/Marx.md)  
[弗雷格](corpus/systems/Frege.md) · [胡塞尔](corpus/systems/Husserl.md) · [罗素](corpus/systems/Russell.md) · [维特根斯坦](corpus/systems/Wittgenstein.md) · [卡尔纳普](corpus/systems/Carnap.md)  
[麦克法兰](corpus/systems/MacFarlane.md) · [布兰顿](corpus/systems/Brandom.md) · [维勒曼](corpus/systems/Velleman.md) · [韦瑟森](corpus/systems/Weatherson.md)

[中国哲学三章](catalog/CHINESE.md)按原书篇章编排，收录[《道德经》与王弼注](catalog/texts/Daodejing.md)、[《论语》](catalog/texts/Analects.md)和[宋明理学](catalog/texts/SongMing.md)。宋明部分收周敦颐、张载、朱熹和王守仁。

## 专题与论文

| 项目 | 内容 | 查阅 |
| --- | --- | --- |
| [哲学论证的三种表述](corpus/paper/Philosophical_Arguments_56.pdf) | 56 组原典解读、逻辑公式和 Lean 证明 | [逐条对读](corpus/READINGS.md) |
| [康德三大批判中的系统统一](studies/kant/README.md) | 21 个命题的德文出处、推导及所用前提 | [中文论文](studies/kant/preprints/kant-unity-zh.pdf) · [证明索引](studies/kant/correspondence/Index.md) |
| [记录与判断的可恢复性](corpus/paper/Recoverability.pdf) | 从给定记录恢复一项判断所需的信息 | [证明](corpus/Recoverability.lean) |

## 查阅与核验

离线读本收录 **4,970 条**编号命题。解压后用浏览器打开 `Reader.html`，可按编号、词句或定理名搜索。

[原典与版本](catalog/SOURCES.md) · [论证关系](catalog/STRUCTURE.md) · [回译与语义核对](corpus/SEMANTICS.md) · [修订记录](corpus/REVISIONS.md)  
[Lean 工程](corpus/README.md) · [数据库](catalog/README.md) · [复现检查](catalog/GUIDE.md#本地核验) · [AI 使用与引用](catalog/ABOUT.md)
