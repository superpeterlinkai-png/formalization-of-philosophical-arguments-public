# 哲学原典形式化

[繁體中文](README.zh-TW.md)　·　[English](README.en.md)

十四篇文章沿着原典追踪同一论证在不同著作中的展开和修订，另收康德、马克思两个专题。各篇把原文出处、中文解读、逻辑式和 Lean 4 证明放在一起。篇首的推导图标出后文实际用到的前文结论。

**[跨著作联读目录](corpus/synthesis/README.md)**　·　[离线推导读本](corpus/synthesis/Reader.html)　·　[全库目录](catalog/GUIDE.md)

## 著作与论证

点书名读正文，展开篇首的推导图可看全篇。点作者名可查阅相关著述和原文材料。

### 亚里士多德至黑格尔

| 作者或注家 | 著作 | 论证主线 |
| --- | --- | --- |
| [亚里士多德](corpus/systems/Aristotle.md) | [《伦理学》《论灵魂》《政治学》等](corpus/synthesis/Aristotle.md) | 目的与审议、沉思的生活与公民的养成 |
| [笛卡尔](corpus/systems/Descartes.md) | [《沉思集》《哲学原理》《论灵魂的激情》等](corpus/synthesis/Descartes.md) | 判断的根据、心身结合与意志的运用 |
| [斯宾诺莎](corpus/systems/Spinoza.md) | [《伦理学》《神学政治论》《政治论》](corpus/synthesis/Spinoza.md) | 自存的努力、共同的善与公民生活 |
| [莱布尼茨](corpus/systems/Leibniz.md) | [《单子论》《形而上学谈》《新体系》等](corpus/synthesis/Leibniz.md) | 个体概念、世界的选择、身心相应与上帝之城 |
| [休谟](corpus/systems/Hume.md) | [《人类理解研究》《人性论》《道德原则研究》](corpus/synthesis/Hume.md) | 因果推断、行动的动机与正义规则的形成 |
| [黑格尔](corpus/systems/Hegel.md) | [《精神现象学》《逻辑学》《法哲学原理》《百科全书》](corpus/synthesis/Hegel.md) | 意识的经验、科学的开端与体系中的中介 |

### 弗雷格至卡尔纳普

| 作者或注家 | 著作 | 论证主线 |
| --- | --- | --- |
| [弗雷格](corpus/systems/Frege.md) | [《概念文字》《算术基础》《函数与概念》等](corpus/synthesis/Frege.md) | 沿关系传递的性质、数与真值 |
| [胡塞尔](corpus/systems/Husserl.md) | [《观念》第一卷、《逻辑研究》第六研究](corpus/synthesis/Husserl.md) | 同一对象的显现、意指的充实与充分给予 |
| [罗素](corpus/systems/Russell.md) | [《数学哲学导论》《论指称》《数学原理》](corpus/synthesis/Russell.md) | 计数、进列、摹状词与类名的消去 |
| [维特根斯坦](corpus/systems/Wittgenstein.md) | [《逻辑哲学论》《论逻辑形式的几点意见》《哲学研究》](corpus/synthesis/Wittgenstein.md) | 图的配属、真值表与颜色记号的用法 |
| [卡尔纳普](corpus/systems/Carnap.md) | [《世界的逻辑构造》《可检验性与意义》](corpus/synthesis/Carnap.md) | 色体的构造、定义与有条件的还原 |

### 中国哲学

| 作者或注家 | 著作 | 论证主线 |
| --- | --- | --- |
| [王弼](catalog/texts/Daodejing.md) | [《道德经》及王弼注、《老子指略》](corpus/synthesis/Daodejing.md) | 生养与玄德、知常与守母 |
| [孔子、弟子与朱熹](catalog/texts/Analects.md) | [《论语》与朱熹《四书章句集注》](corpus/synthesis/Analects.md) | 时习、推己、正名与絜矩 |
| [周敦颐、张载、朱熹、王守仁](catalog/texts/SongMing.md) | [《通书》《正蒙》《大学章句》《大学问》等](corpus/synthesis/SongMing.md) | 主静、知化、格物致知与知行 |

### 康德与马克思专题

| 作者或注家 | 著作 | 论证主线 |
| --- | --- | --- |
| [康德](corpus/systems/Kant.md) | [三大批判](corpus/synthesis/Kant.md) | 经验的条件、自由的实践实在性与自然的合目的性 |
| [马克思](corpus/systems/Marx.md) | [《资本论》第一卷](corpus/synthesis/Marx.md) | 价值的表现与增殖、剩余价值的积累和资本关系的再生产 |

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

[拒绝 Anthropic 抓取和使用数据](ANTHROPIC-OPT-OUT.md)
