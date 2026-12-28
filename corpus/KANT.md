# 康德三部批判的段落对读

三个底稿共有 740 条定理。[原有十二案](READINGS.md)另有逐案说明。本页追查其余条目中下列段落及相互调用的证明，覆盖两份短稿的六条定理和长稿的若干组论证。未逐段校完长稿的全部条目。底稿沿用原行号和命题类型，改订只涉及注释。另见 [十一项补充证明](RevisitKant.lean)。

AA 指学院版卷、页及行。康德有时亲自提出穷尽的分类，有时还要说明何以如此分类。区分这两点，可以看清 Lean 在哪一步开始使用他的主张。尤其要留意三处等价关系。

| 底稿中的前提 | 等价关系成立的范围 | 补充证明 |
| --- | --- | --- |
| [质料原则](PhilosophyLean/KantCritiques.lean#L767) | 允许自由选择欲求谓词时，`Material valid` 恰好等于存在一处 `valid` 不成立。 | [materialRange](RevisitKant.lean#L67) |
| [配称的来源](PhilosophyLean/KantCritiques.lean#L5451) | 给定一对资料相同、配得不同的个案，且许可域内都精确配称时，`alternatives` 等价于要求每个许可情形都有理知作者。 | [alternativesOnFittingCases](RevisitKant.lean#L101) |
| [鉴赏判断的归摄](PhilosophyLean/KantCritiques.lean#L1090) | 给定 `Pure` 时，`correct` 等价于本人的 `OughtAssent`。后者按定义表示协调，另需说明为何能向他人要求赞同。 | [applicationUnderPurity](RevisitKant.lean#L122) |

## 《纯粹理性批判》

**广延与重量。** 导论 IV，[AA III 33.13–29](https://www.korpora.org/Kant/aa03/033.html)、[34](https://www.korpora.org/Kant/aa03/034.html)、[35.1–13](https://www.korpora.org/Kant/aa03/035.html)。康德分析物体概念时还列出不可入性与形状。他回看从中抽出概念的经验，发现重量与这些标志相联，遂把重量添作谓词。[短稿](PhilosophyLean/Kant.lean#L21)让概念自身也算一种描述，因而得到 `forced_iff_contained`。`marksOfBody` 逐一取出广延、不可入性和形状。`weightAddedFromExperience` 在同一份描述中另给一条从经验取得的重量记录。[empiricalAddition](RevisitKant.lean#L20) 保留任意多个概念标志，另给非空的经验记录，明确指出新增谓词的联系从哪里取得。经验材料是否可信仍在模型之外。

**世界的安排与材料。** A626–627/B654–655，[德文正文](https://www.gutenberg.org/cache/epub/6343/pg6343.txt)，检索 *Weltbaumeister*。从安排推论到成形者之后，仍须说明何以材料本身若非由最高智慧所造便无从适合这种秩序。[architectLimit](PhilosophyLean/KantCritiques.lean#L700) 先给一项未造的材料，当然可排除一切都由它所造。[sameOrder](RevisitKant.lean#L44) 则把成形、适用的记录固定，给同一材料两种来源说明。能自由改变来源是试例的假设。康德在此追问证明力，这个试例也没有断定材料实际未经创造。

**唯批判之路尚开。** A852–856/B880–884，同一德文版末节，检索 *Der kritische Weg*。康德先谈当时的方法，在科学方法中评说独断与怀疑的路，最后请读者判断批判能达到什么。[onlyCritical](PhilosophyLean/KantCritiques.lean#L8323) 已经传入旧路不通、批判有一路可通。`tried` 在 `leftOpen` 的定义体里没有使用。[AA III 552](https://www.korpora.org/Kant/aa03/552.html)明说采取科学方法者都有义务按系统行事。`systematicProcedure` 沿用这句话的范围。

## 《实践理性批判》

**准则与法则。** §1，[AA V 19.7–23](https://www.korpora.org/Kant/aa05/019.html)、[20.21–40](https://www.korpora.org/Kant/aa05/020.html)。康德以受辱必报为例。[revengeAsAPersonalMaxim](PhilosophyLean/KantPracticalJudgment.lean#L32) 把采纳这条准则与认识到它普遍化时的冲突都系于同一主体。[saving](PhilosophyLean/KantCritiques.lean#L2268) 以养老为目的，另设一例，同时给定无需自筹和没有储蓄。这样才有反例表明，省去“须靠自己筹措”这项条件，储蓄的要求便不能通用于所有情形。

**质料何以不能立法。** §§2–3，[AA V 21.14–36](https://www.korpora.org/Kant/aa05/021.html)、[22.1–25](https://www.korpora.org/Kant/aa05/022.html)、[26.7–23](https://www.korpora.org/Kant/aa05/026.html)。若对象带来的快感先于规则而成为采纳它的条件，规定根据就依赖经验。[contingentAgreementOnObjectsAndMeans](PhilosophyLean/KantCritiques.lean#L777) 依康德的假定，把所有人对对象和手段的选择都写成一致。这种一致仍然是偶然的，不能由它得到客观必然性。[variableGround](PhilosophyLean/KantCritiques.lean#L2282) 另给欲求和快感的变化。[agreementAndGround](RevisitKant.lean#L79) 在意见一致的条件下，假定至少有一份支持该判断的论据，且每一份都用到某项只能由经验获知的快感前提。由此推出所给论据没有一份能仅凭先天前提支持这一判断。结论只及这些论据。同一行动能否另有理由仍然开放。

**寄存与决定根据。** §§4–6、8，[AA V 27.7–32](https://www.korpora.org/Kant/aa05/027.html)、[29.14–22](https://www.korpora.org/Kant/aa05/029.html)、[33.12–18](https://www.korpora.org/Kant/aa05/033.html)。康德在寄存物主已死、未留字据的例子中说普遍许可否认会消灭寄存。[selfDefeat](PhilosophyLean/KantCritiques.lean#L800) 加入两项行为假设，寄存依赖返还预期，许可会消除预期。`aDepositNoOneCanProve` 把“有一笔无人能举证的寄存”列作前提，拟议的许可适用于这种寄存。物主去世和未留字据是康德所举事例的细节。至于[质料与形式](PhilosophyLean/KantCritiques.lean#L815)，康德明说撇去质料作为决定根据后，法则只余立法形式。底稿以两个构造子落实这一步，再以 `determinate` 保证确有根据。`autonomy` 用 `byDesire` 把质料决定连到某处无效。仅仅排除质料，仍欠理性给自己立法的说明。

**六项根据和四格。** §8 附注二，[AA V 39.5–13](https://www.korpora.org/Kant/aa05/039.html)、[第 40 页原表](https://www.korpora.org/Kant/aa05/040.html)、[41.1–38](https://www.korpora.org/Kant/aa05/041.html)。教育、民政制度、身体感受、道德感受、完善、上帝意志分布在主观或客观、外在或内在形成的四格。康德明说这些原则穷尽可能的质料原则。他逐项追问完善和上帝意志何以须有先给的目的。[eachCellRepresented](PhilosophyLean/KantCritiques.lean#L2807) 只为每格给出一个名称。[populatedCells](RevisitKant.lean#L200) 保持原来六项的位置，在任意一格留一个未列名的成员。这个逻辑可能性没有认定历史上有第七家学说。`namedMaterialGroundsCannotLegislate` 另行输入六项的 `Material`，其论证负担见第一张表。

**理知作者。** 辩证论第二章第五节，[AA V 124.21–35](https://www.korpora.org/Kant/aa05/124.html)、[125.1–37](https://www.korpora.org/Kant/aa05/125.html)、[126.1–13](https://www.korpora.org/Kant/aa05/126.html)。有限行动者不能凭自己的力量使自然处处配合道德意向。康德从促进最高善的任务转到这种配合的可能根据，又从依照法则的表象行动说到知性与意志。他把接受这一悬设说成实践需要，强调义务落在促进最高善上。[postulates](PhilosophyLean/KantCritiques.lean#L968) 直接取 `source` 为前提。[sourceInRange](PhilosophyLean/KantCritiques.lean#L5460) 换成资料与作者的分支。去掉分支后仍能排除只靠给定资料精确配给，尚须说明何以要按依照法则表象行动的作者来理解这种配合。

## 《判断力批判》

**反思判断。** 导论 IV，[AA V 179.19–35](https://www.korpora.org/Kant/aa05/179.html)、[180.1–30](https://www.korpora.org/Kant/aa05/180.html)。反思要给特殊者寻找一般者。其原则要为经验法则能系统从属奠基，故不能借自经验。从别处取得规定它的法则会把任务改成规定判断。反思又须依自然而行。[seekingTheUniversal](PhilosophyLean/KantCritiques.lean#L1042) 说明只给出特殊者时判断力的反思使用。[finiteCriterion](PhilosophyLean/KantCritiques.lean#L1662) 另以传递的从属关系和一个起始项说明有限归并。

**这朵玫瑰与他人的声音。** §8，[AA V 214.15–29](https://www.korpora.org/Kant/aa05/214.html)、[215.14–30](https://www.korpora.org/Kant/aa05/215.html)、[216.9–22](https://www.korpora.org/Kant/aa05/216.html)。评判者称这朵玫瑰美，向每人期待赞同。比较许多朵才另有关于一类对象的逻辑判断。[assentForThisRose](PhilosophyLean/KantPracticalJudgment.lean#L52) 把对象固定为这朵玫瑰，量词遍及判断者。

**范例、朋友和批评家。** §§32–34，[AA V 282.21–37](https://www.korpora.org/Kant/aa05/282.html)、[283.6–33](https://www.korpora.org/Kant/aa05/283.html)、[284.5–35](https://www.korpora.org/Kant/aa05/284.html)、[286.3–21](https://www.korpora.org/Kant/aa05/286.html)。青年诗人会为博取赞许而附和，日后练习才可能使他自己改变判断。康德还说前人的做法能引人自己寻找原则，异议可促人反省，批评家可用实例说明认识能力如何配合。[youngPoet](PhilosophyLean/KantCritiques.lean#L6197) 把公开表态和诗人自己的判断分开记录。[studyAndReconsider](RevisitKant.lean#L131) 固定从范例学来的方法和外界意见。练习前后若亲自判断确有变化，给定方法和听众意见就不能代作判断。变化是这项检验的条件，何种练习有助于改进尚待说明。

**归摄与要求赞同。** §§37–38，[AA V 289.22–34](https://www.korpora.org/Kant/aa05/289.html)、[290 正文及注](https://www.korpora.org/Kant/aa05/290.html)、[291.1–13](https://www.korpora.org/Kant/aa05/291.html)。康德把先天的声称放在快感的普遍有效性上，允许具体归摄出错。底稿的 [Pure](PhilosophyLean/KantCritiques.lean#L1064) 已给出快感并排除刺激、目的和规定概念，故 `Accounted` 的四项只余协调。[deduction](PhilosophyLean/KantCritiques.lean#L1139) 再以共有条件把同一协调推广到他人。这里仍需论证把协调解释成有权要求赞同的根据。

**技法和天赋。** §§46–48，[AA V 307.22–35](https://www.korpora.org/Kant/aa05/307.html)、[309.28–37](https://www.korpora.org/Kant/aa05/309.html)、[310.6–23](https://www.korpora.org/Kant/aa05/310.html)、[311.3–28](https://www.korpora.org/Kant/aa05/311.html)。§46 追问美的艺术如何得到规则。§47 又明确要求按规则学习的工艺。[geniusAndTaste](PhilosophyLean/KantCritiques.lean#L1165) 和 [sourceOfRule](PhilosophyLean/KantCritiques.lean#L2470) 的排除只适用于足以由概念判定美的制作程序。[trainedWork](RevisitKant.lean#L149) 在同一作品保留禀赋和可教步骤。禀赋如何给出规则仍由前提承担。

**文化与终极目的。** §§83–84，[AA V 431.12–37](https://www.korpora.org/Kant/aa05/431.html)、[432.1–12](https://www.korpora.org/Kant/aa05/432.html)、[434.7–23](https://www.korpora.org/Kant/aa05/434.html)、[435.15–35](https://www.korpora.org/Kant/aa05/435.html)、[436 注](https://www.korpora.org/Kant/aa05/436.html)。文化使人能设定目的。问及终极目的时，康德就同一人考察其自然条件和道德立法。[finalEndUnconditioned](PhilosophyLean/KantCritiques.lean#L1288) 与 [cultureAndFinalEnd](PhilosophyLean/KantCritiques.lean#L8861) 从以另一目的为条件的规定排除终极目的的资格。[samePerson](RevisitKant.lean#L165) 把人和考察目的分开。[legislatorOfAnEnd](RevisitKant.lean#L182) 只沿已知目的追到立法条件，把从双重否定作肯定判断的步骤明列。何以只在道德主体上辨认无条件立法，仍是康德须支持的主张。
