# 数的重认、描述的用法、投射规则与知识领域

[新增的 15 个证明](RevisitLanguage.lean) · [C25–C44 对读](READINGS.md#frege--the-foundations-of-arithmetic) · [投射与苹果例的另一组证明](Passages.lean)

## 弗雷格《算术基础》

[1884 年德文版](https://www.gutenberg.org/ebooks/48312) · [等数与数外延](PhilosophyLean/FregeRussell.lean#L11) · [整句与对象等式](PhilosophyLean/FregeRussellBooks.lean#L3758)

| 原文 | 论证与检验 |
| --- | --- |
| §§46–47、55–57、106 | 看同一片树木，可以说一丛树，也可以说五棵树。换了哪个概念？说金星有零颗卫星时，什么东西得到了规定？§46 把这句话解释为“金星的卫星”概念下没有对象。§57 又要说明零何以单独出现在等式中。[sameAggregate](PhilosophyLean/FregeRussellBooks.lean#L299) 只数两种分组。[saysOne](PhilosophyLean/FregeRussellBooks.lean#L3764) 解释含“一”的整句。[saysIffCount](PhilosophyLean/FregeRussellBooks.lean#L3792) 用到后来引入的同域计数和后继定理，无法单凭 §55 的尝试取得对象等式。 |
| §§62–67、107 | “地轴的方向等于英国吗？”§66 的困难在于，等式右边没有以某条线的方向给出。若另知它就是直线 b 的方向，[knownDirection](RevisitLanguage.lean#L17) 可把问题交给平行判准。[england](PhilosophyLean/FregeRussellBooks.lean#L3932) 改变哪些对象算方向。[directionWithoutIdentification](RevisitLanguage.lean#L25) 让两种解释对方向范围也取得一致，再互换两条线所配的方向。这个例子说明，知道某物属于方向的范围，还须能把它与待比较的线联系起来。 |
| §§68–73，注 88、90 | §71 对两个概念各要求一次覆盖，空概念这一侧自动满足。§72 对任意关系项提出唯一性。[restrictOneRelation](RevisitLanguage.lean#L47) 让一个关系在两端受限时合格，在全域上分叉。允许另选关系时，[unrestricted](PhilosophyLean/FregeRussellBooks.lean#L4052) 才把两种存在断言接起来。§73 的合成公式没有写中项须落在 F 下，[middle](PhilosophyLean/FregeRussellBooks.lean#L4094) 从覆盖条件取得这个见证。注 88 明说先假定理解外延。Lean 中的谓词相等尚未解释这个外延怎样充当原域的一个对象。 |
| §§88–90 | §88 先问单称判断和存在判断有没有可供分解的主词概念，再举函数连续性说明诸规定如何共同起作用。§90 回到算术证明能否逐步交代逻辑根据。[邻域计算](PhilosophyLean/FregeRussellBooks.lean#L11911) 中的函数、邻域和向上封闭条件均由重建者给出。 |

## 罗素《数学哲学导论》

[1920 年英文第二版](https://www.gutenberg.org/ebooks/41654) · [三项条件与合式](PhilosophyLean/FregeRussell.lean#L105)

| 原文 | 论证与检验 |
| --- | --- |
| 第一章，页 6–8 | 从 100 起算、只取偶数、从 1 开始逐次减半，都给出进列。罗素随后问怎样把数用来数手指、眼睛和鼻子。[alternativeInterpretations](PhilosophyLean/FregeRussellBooks.lean#L514) 比较了两种解释对 0 的后继赋值。0 在第一种解释的数域以外，五条命题没有约束它在那里怎样取值。[commonNumber](RevisitLanguage.lean#L69) 改在双方都承认是数的 100 处比较，并比较各自第一项的后继。选哪个值来数日常对象仍要说明。 |
| 第十六章，页 167–176 | “我遇到一个人”没有点明琼斯。说司各特是《威弗利》的作者，则加入了关于谁写这部小说的历史断言。第 176 页的三个条件可以合并，罗素又专门说任意两项都不够。[eachClauseMatters](RevisitLanguage.lean#L85) 分别让作者缺席、多人合著、唯一作者不符合述谓。 |
| 第十六章，页 177 | 侦探可以积累关于作案者的线索，却仍不知道作案者是谁。[clues](PhilosophyLean/FregeRussellBooks.lean#L12077) 所用的线索对人人都真。[informativeClue](RevisitLanguage.lean#L102) 要求线索能排除一人，同时存在两种尚未排除的案情，作案者各异。这里以所有保留案情都满足来模拟已知，暂未处理侦查中获取证据的过程。 |
| 第十六至十七章，页 178–180 | 法国现任国王的例子要求标明先代入描述还是先否定述谓。[kingScope](PhilosophyLean/FregeRussellBooks.lean#L1135) 处理空描述。[scopeForEveryPredicate](RevisitLanguage.lean#L114) 取一个永不满足的述谓，证明若对所有述谓都可交换辖域，就必须存在唯一满足描述者。第十七章又要求定义单元类时避免预先用到数一。[descriptionByNumber](PhilosophyLean/FregeRussellBooks.lean#L1122) 借已经建立的计数结果重写描述句。 |

## 维特根斯坦《逻辑哲学论》

[1922 年德英对照本](https://www.gutenberg.org/ebooks/5740) · [真值根据与记法](PhilosophyLean/Wittgenstein.lean)

| 原文 | 论证与检验 |
| --- | --- |
| 2.021–2.024、3.42、4.023–4.0311 | 若无实体，一个命题是否有意义就要依赖另一命题是否真，怎么还能作出世界的图像？[dependentSenseFails](PhilosophyLean/LanguageConstruction.lean#L40) 已把这种依赖放在前提中。3.42 说否定、逻辑和、逻辑积无须添入新坐标。[extraCoordinate](PhilosophyLean/LanguageConstruction.lean#L9004) 主动扩大坐标域。[recoverNames](PhilosophyLean/LanguageConstruction.lean#L9653) 又从真值反求名称指派，需额外保证每个名字出现、可比较的世界足以区别对象对。 |
| 4.011–4.016 | 谱中的升降号看似不规则，依然能表出所要表的东西。乐谱、乐思、声波和刻纹有怎样的内在相似？4.0141 说可以从谱取得交响曲，也可从刻纹取得交响曲，再依前述规则推出谱。[notationFromRule](RevisitLanguage.lean#L129) 用指定的读盘与记谱规则直接构造读法。[Passages.Projection](Passages.lean#L51) 还检查重写后能否读回作品。两者都只抽取这条路径，尚未解释共同的逻辑构造。 |
| 从 4.0141 引出的编辑问题 | [criterion](PhilosophyLean/LanguageConstruction.lean#L9039) 与 [usableRule](PhilosophyLean/LanguageConstruction.lean#L9598) 只问是否存在某种读法。[twoWays](PhilosophyLean/LanguageConstruction.lean#L9053) 又要求两个方向都精确复原选定资料。C37 的刻纹没有保留原稿标记。[recoverableByAnotherRule](RevisitLanguage.lean#L142) 让刻纹另存这个标记，因而另有办法找回原稿。即使如此，按作品重新记谱仍可能改掉标记。哪份手稿是原稿，是编辑者加问的。 |
| 5.101–5.132 | 共同真值根据确定推论方向。5.1311 的问题是为何改换记法能显出原已存在的联系。竖线在该段表示“既非 p 亦非 q”。[consequenceAfterRewriting](RevisitLanguage.lean#L152) 检验改写前后每一项结论都保留。真值相同本身没有解释哪种记法更能显示这种关系。 |
| 6.5–6.522 | [yesOrNo](PhilosophyLean/LanguageConstruction.lean#L366) 已给一个句子和完整赋值。[doubtNeedsExpression](RevisitLanguage.lean#L168) 回到 6.51 由怀疑追问问题、答复和可说性的次序，容许答复有任意多种。6.521 说从生活问题的消失看出它得到解决。给世界另添一个真假标记，只产生一个新问题。 |

## 卡尔纳普《世界的逻辑构造》

[1928 年德文，页 1–109](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf) · [页 110–290](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf)

| 原文 | 论证与检验 |
| --- | --- |
| §§2、35、51 | 从逐句变换到命题函数的外延相等，再到写出普遍适用的翻译规则。§35 说即使已经知道可以还原，给出一般规则仍是单独的工作。[translationSound](PhilosophyLean/LanguageConstruction.lean#L455) 先取一个原子替换规则，再证明保真。§51 所说的认识价值另有要求。 |
| §§78、109–110 | 比较较早体验的记忆与现在的体验时，方向关系为构造时间次序提供依据。§78 的初步说明从两个方向取并，§110 还补上关系项自身。[memoryAndIdentity](RevisitLanguage.lean#L184) 检查两条说明在异项上相合。若 Er 不对称，对角线便须另补。只有实际出现在清单中的项才取自身对，见 [onActualField](PhilosophyLean/LanguageConstruction.lean#L5284)。 |
| §§81、111–113 | §81 用不同视野位置上的蓝、红色调解释偶然重叠。§112 公式写严格过半，文字写至少一半。[exactHalfSeparates](PhilosophyLean/LanguageConstruction.lean#L605) 比较的是交叉相乘后的式子，连零也能代入。[occupiedQuality](RevisitLanguage.lean#L194) 借成员见证排除分母为零。见证和被一个相似圈包住的条件都另列在 Quality 中。 |
| §§170–172、180 | 是否适用现实性问题、能否纳入经验系统、现有资料是否足够判定，须分步考察。§180 明说在严格逻辑意义下问题是断定一句或其否定，并列出合法概念已获构造、基本关系可知和体验有限等条件。[decideAfterReduction](PhilosophyLean/LanguageConstruction.lean#L1120) 使用已经给齐的翻译和清单。 |
| §§181–183 | 争论双方可以承认三项报告都属于经验检验的范围，而对它们的真假有争议。在两批苹果没有重叠的约定下，[jointConflict](RevisitLanguage.lean#L232) 给出三种缺一条报告的相容情形，证明三项合起来才同“三加二得五”的应用抵触。[admitByConflict](RevisitLanguage.lean#L251) 由这个抵触进入知识领域。[fieldOf](PhilosophyLean/LanguageConstruction.lean#L9999) 只处理单项之间的链。§183 关于死亡的例子把生物学问题放回遭受丧亲之痛的人所面对的处境中。[sameAnswers](PhilosophyLean/LanguageConstruction.lean#L1128) 的结论限于给相同输入就有相同答复。 |

## 核对范围

四个基础文件共 1,754 条命名定理，含 C25–C44。以上按所列段落核读，两个短文件的 11 条均在相应段落范围内。长文件中的计算、级数、构造空间等其余推演尚未逐证核对原文。四个文件保留原命题和定位行号。新增证明在基础库建好后可用 `lake env lean -DwarningAsError=true RevisitLanguage.lean` 检查。
