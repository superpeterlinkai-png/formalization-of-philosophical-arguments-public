# 数的重认、描述的用法、投射规则与知识领域

[新增的 15 个证明](RevisitLanguage.lean) · [C25–C44 对读](READINGS.md#frege--the-foundations-of-arithmetic) · [投射与苹果例的另一组证明](Passages.lean)

## 弗雷格《算术基础》

[1884 年德文版](https://www.gutenberg.org/ebooks/48312) · [等数与数外延](PhilosophyLean/FregeRussell.lean#L11) · [整句与对象等式](PhilosophyLean/FregeRussellBooks.lean#L3888)

| 原文 | 论证与检验 |
| --- | --- |
| §§46–47、55–57、106 | 同样的树木，按树丛数是一丛，按单棵数是五棵。§46 还以德意志帝国为例，把所属时间写进所数的概念。固定为[柏林时间 1883 年年初](PhilosophyLean/FregeRussellBooks.lean#L3178)，日后谈的仍是当时的国民。§55 先解释归给概念一个数的整句话。[saysOne](PhilosophyLean/FregeRussellBooks.lean#L3892) 取出一项后查有无余项。[saysIffCount](PhilosophyLean/FregeRussellBooks.lean#L3926) 要把整句话写成对象等式，还用到了后来引进的计数和紧接关系。 |
| §§62–67、107 | §66 以英格兰和地轴方向为例，指出平行判准要求两端都按直线的方向给出。若另知 q 就是 b 的方向，[knownDirection](RevisitLanguage.lean#L17) 可将 q 与地轴方向相同改写成两线平行。若还须先说 q 是某条直线的方向，[右边的存在条件](PhilosophyLean/FregeRussellBooks.lean#L4079)又用到了这种对象等式。[directionWithoutIdentification](RevisitLanguage.lean#L25) 是本项目的补算。它保留相同的方向范围和线间关系，在两种指派下核对一个普通名字同方向项组成的等式。 |
| §§68–73，注 88、90 | §71 对两个概念各要求一次覆盖，空概念这一侧自动满足。§72 对任意关系项提出唯一性。[restrictOneRelation](RevisitLanguage.lean#L47) 让一个关系在两端受限时合格，在全域上分叉。允许另选关系时，[unrestricted](PhilosophyLean/FregeRussellBooks.lean#L4191) 才把两种存在断言接起来。§73 的合成公式没有写中项须落在 F 下，[middle](PhilosophyLean/FregeRussellBooks.lean#L4234) 从覆盖条件取得这个见证。注 88 明说先假定理解外延。Lean 中的谓词相等尚未解释这个外延怎样充当原域的一个对象。 |
| §§88–91 | §88 考察以谓词概念包含在主词概念里来说明分析判断的办法。谈到存在判断，书中指出已经不能照全称肯定判断的方式说主词概念。[C26](READINGS.md#c26) 依 §53 将两种判断分别写成反例的数为零、共同实例的数非零。两个区域各自边界的一部分可以围出它们共有的区域，[C25](READINGS.md#c25) 按第 100 页及脚注检验取交、并时的边界。弗雷格还以函数的连续性为例，说定义中的各项可以结合得更紧。回用「等数」「紧接」「跟随」的规定，[C27](READINGS.md#c27) 至 [C29](READINGS.md#c29) 分别推算从指定的概念下删一项、数紧接自身和两个有限初段的包含关系。 |

## 罗素《数学哲学导论》

[1920 年英文第二版](https://www.gutenberg.org/ebooks/41654) · [三项条件与合式](PhilosophyLean/FregeRussell.lean#L105)

| 原文 | 论证与检验 |
| --- | --- |
| 第一章，页 6–10 | 罗素把零解释为一百，此后逐次加一。另一次保留通常的零，只取偶数为数。[numbersFromOneHundred](PhilosophyLean/FregeRussellBooks.lean#L583) 验明九十九在第一列之外，一百在两列中都有后继，分别是一百零一和一百零二。[commonNumber](RevisitLanguage.lean#L69) 也比较各列首项的后继。第 9–10 页转到数的应用，罗素列出十根手指、两只眼睛和一个鼻子。 |
| 第十六章，页 167–177 | 「我遇见了一个人」没有点明琼斯。到「《威弗利》的作者是苏格兰人」，第 177 页把存在、唯一和凡作者皆为苏格兰人三项合在一起，并说任取两项都不够。[eachClauseMatters](RevisitLanguage.lean#L85) 分别检验没有作者、多人合著、唯一作者不符合述谓的情形。 |
| 第十六章，页 178 | 侦探可以积累关于作案者的线索，却仍不知道作案者是谁。[clues](PhilosophyLean/FregeRussellBooks.lean#L12418) 所用的线索对人人都真。[informativeClue](RevisitLanguage.lean#L102) 要求线索能排除一人，同时存在两种尚未排除的案情，作案者各异。这里以所有保留案情都满足来模拟已知，暂未处理侦查中获取证据的过程。 |
| 第十六至十七章，页 179–181 | 罗素用当今法国国王的例子说明否定整句和否定述谓各自的范围。[kingScope](PhilosophyLean/FregeRussellBooks.lean#L1209) 处理空描述。[scopeForEveryPredicate](RevisitLanguage.lean#L114) 取一个永不满足的述谓，证明若对所有述谓都可交换辖域，就必须存在唯一满足描述者。第十七章又要求定义单元类时避免预先用到数一。[descriptionByNumber](PhilosophyLean/FregeRussellBooks.lean#L1196) 借已经建立的计数结果重写描述句。 |

## 维特根斯坦《逻辑哲学论》

[1922 年德英对照本](https://www.gutenberg.org/ebooks/5740) · [真值根据与记法](PhilosophyLean/Wittgenstein.lean)

| 原文 | 论证与检验 |
| --- | --- |
| 2.021–2.024、3.42、4.023–4.0311 | 2.0211 说，倘若世界没有实体，一个句子有无意义便会依赖另一句是否为真。[senseBeforeComparison](PhilosophyLean/LanguageConstruction.lean#L46) 把这种依赖写成有意义就要求另一句为真，又假定那句可能为假。再给定图像无论与实情相合或不合都有意义，就能从否认实体推出矛盾，结论写作 ¬¬substance。3.42 说否定、逻辑和、逻辑积无须给逻辑空间增添新元素。[sameLogicalSpace](PhilosophyLean/LanguageConstruction.lean#L9434) 在同一赋值空间里取补、并、交。[namesInThePicture](PhilosophyLean/LanguageConstruction.lean#L10115) 从 aRb 中的两个名称所代表的对象读起，写出重译时保留这两个位置所及的真值条件。 |
| 4.011–4.015 | 谱中的升降号看似不规则，各自仍能摹画所要表达的东西。乐谱、乐思、声波和唱片有共同的逻辑构造。4.0141 先说音乐家从谱读出交响曲，又说从刻纹也能得到交响曲，再依先前的规则写成谱。[notationFromRule](RevisitLanguage.lean#L129) 由指定的读盘与记谱规则直接构造读法。C37 [scoreFromTheSymphony](PhilosophyLean/LanguageConstruction.lean#L10079) 还说明循谱读回的是哪一首交响曲。 |
| 4.0141 末句 | 原文最后从音符语言译向唱片语言。[Passages.Projection](Passages.lean#L50) 的 exactOnProjected 列出从谱出发经过刻纹重新得到原谱的条件。[projectionBackToGrooves](RevisitLanguage.lean#L142) 从刻纹出发，所得同样取决于它是否出自给定的投射与翻译。[criterion](PhilosophyLean/LanguageConstruction.lean#L9477) 与 [usableRule](PhilosophyLean/LanguageConstruction.lean#L10051) 给出读法存在的条件。[twoWays](PhilosophyLean/LanguageConstruction.lean#L9494) 才把这个条件用在两个方向上。 |
| 5.101–5.132 | 5.1311 把 p ∨ q 和非 p 改用竖线写出。p∣q 读作「既非 p 亦非 q」。[grounds_in_stroke_notation](PhilosophyLean/Wittgenstein.lean#L96) 顺着第二个前提把 p 取假。在第一个前提里，两个 p∣q 都成了非 q，再由外层竖线得到 q。[consequenceAfterRewriting](RevisitLanguage.lean#L152) 说明改写前后共同的真值根据完全相同，每一项后承都保留。 |
| 6.5–6.522 | [yesOrNo](PhilosophyLean/LanguageConstruction.lean#L429) 在已经给定赋值的条件下，处理一句话的真假。6.51 从怀疑说到能有问题，从能有问题说到能有答复，再从答复说到能说出些什么。[doubtNeedsExpression](RevisitLanguage.lean#L168) 允许答复有多种，依次用这三个条件。6.52 在一切可能的科学问题都获解答后写道，生活问题还全未触及。6.521 又说，从生活问题的消失看出它得到解决。 |

## 卡尔纳普《世界的逻辑构造》

[1928 年德文，页 1–109](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf) · [页 110–290](https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf)

| 原文 | 论证与检验 |
| --- | --- |
| §§2、35、51 | 从逐句变换到命题函数的外延相等，再到写出普遍适用的翻译规则。§35 说即使已经知道可以还原，给出一般规则仍是单独的工作。[translationSound](PhilosophyLean/LanguageConstruction.lean#L519) 先取一个原子替换规则，再证明保真。§51 所说的认识价值另有要求。 |
| §§43–45 | [lettersOfPredicate](PhilosophyLean/LanguageConstruction.lean#L2895) 核对三种命题函数字样的字母数。德语和拉丁语两种「人」的表达同义，字母数分别为十三和八。[beliefBySense](PhilosophyLean/LanguageConstruction.lean#L2324) 以相信有东西满足这个条件为例。把「人」换成同义的拉丁语表达可保持报告的值，换成在模型中与「人」同外延而异义的「有理性的动物」则未必。证明给出一个按意义取值、能区分二者的信念谓词。 |
| §§78、109–110 | 比较较早体验的记忆与现在的体验时，方向关系为构造时间次序提供依据。§78 的初步说明从两个方向取并，§110 还补上关系项自身。[memoryAndIdentity](RevisitLanguage.lean#L184) 检查两条说明在异项上相合。若 Er 不对称，对角线便须另补。只有实际出现在清单中的项才取自身对，见 [onActualField](PhilosophyLean/LanguageConstruction.lean#L5681)。 |
| §§81、111–113 | §81 用不同视野位置上的蓝、红色调解释偶然重叠。§112 公式写严格过半，文字写至少一半。[exactHalfSeparates](PhilosophyLean/LanguageConstruction.lean#L669) 比较的是交叉相乘后的式子，连零也能代入。[occupiedQuality](RevisitLanguage.lean#L194) 借成员见证排除分母为零。见证和被一个相似圈包住的条件都另列在 Quality 中。 |
| §§170–172、180 | §172 先限定现实性判别适用的对象，再考察对象在经验系统中的位置。§180 明说在严格逻辑意义下问题是断定一句或其否定，并设想科学已能构造一切合法概念，另列基本关系可知和体验有限等条件。[decideAfterReduction](PhilosophyLean/LanguageConstruction.lean#L1179) 使用已经给齐的翻译和清单。 |
| §§181–183 | 争论双方可以承认三项报告都属于经验检验的范围，而对它们的真假有争议。在两批苹果没有重叠的约定下，[jointConflict](RevisitLanguage.lean#L232) 给出三种缺一条报告的相容情形，证明三项合起来才同“三加二得五”的应用抵触。[admitByConflict](RevisitLanguage.lean#L251) 由这个抵触进入知识领域。[fieldOf](PhilosophyLean/LanguageConstruction.lean#L10504) 只处理单项之间的链。§183 所说的死亡之谜在于他人去世带来的震动或对自己死亡的恐惧。有关死亡的生物学问题则原则上可以作答。[biologicalAnswers](PhilosophyLean/LanguageConstruction.lean#L10538) 把有限片段的通用判定用于标为生物学的判断。证明给出肯定或否定的答复同真值的对应，推导中没有用到学科标记。 |

## 核对范围

四个基础文件共 1,754 条命名定理，含 C25–C44。以上按所列段落核读，两个短文件的 11 条均在相应段落范围内。长文件中的计算、级数、构造空间等其余推演尚未逐证核对原文。四个文件保留原命题和定位行号。新增证明在基础库建好后可用 `lake env lean -DwarningAsError=true RevisitLanguage.lean` 检查。
