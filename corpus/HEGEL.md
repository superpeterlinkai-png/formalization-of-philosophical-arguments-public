## 黑格尔四书

C13 至 C24 依四部原著编排。[逐案对读](READINGS.md)和[八项补证](RevisitHegel.lean)注明各自取用的段落和前提。各书的上下文见[黑格尔篇](systems/Hegel.md)。

### 《精神现象学》

[德文正文，第一章及第四章 A，GW 9, 64–65、109–114](https://www.hegel-system.de/de/werke/03/03-01.htm)

| 条目 | 原文、建模选择与复核结果 |
| --- | --- |
| C13 · `actingAndSeeing` | 第 182–184 段，GW 9，110 页。第 182 段有两个「每一方」在式中分开用。各自只在对方也这样做时才做成，又各自看见对方这样做。第 184 段说各自都是对方的中项。`eachIsTheOthersMiddle` 以同一对自我意识写出各自通过对方同自身相接的两条路。 |
| C14 · `acknowledgementInService` | 第 191 段，GW 9，113 页。服役者在加工物和依附一定的定在这两方面把自己当作非本质的，主人由此得到承认。段末说真正的承认仍缺一个环节，涉及主人对自己、服役者对主人的做法。[两处分开考察](systems/Transitions.lean#L99)时另取每一项都欠缺为前提。 |
| C15 · `certaintyInTheTrial` | 第 188 段，GW 9，112 页。双方拿生命冒险一事已得到确定，这份确定性却没有为参与争斗者而成立。证明把各自通过意识从对方收回自己当作取得这种确定性的条件。`survivalThroughNegation` 接着读段末所说的存续。 |
| `Hegel.lean` 五项 | [第 95–97 段](https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95)，GW 9，64–65 页。[0907–0911](notes/entries/04-PhG.md#0907) 先写「现在是夜」经书写和保存应仍成立的条件，再看正午的判断。夜过去而「现在」作为非夜保留，对眼下的白日又作为非日保留。经由这两重否定维持自身，又仍然可以是日或夜，黑格尔把这样的单纯者叫作普遍者，随即用来说明说出的「这个」。 |

### 《哲学全书》

[第一部 §§14–17、183–189](https://hegel-system.de/de/werke/08/08-01.htm) 和 [第三部 §§574–577](https://hegel-system.de/de/werke/10/10-01.htm) 以正文及作者附释为准。

| 条目 | 原文、建模选择与复核结果 |
| --- | --- |
| C16 · `theStandpointRecoveredInScience` | §17 中以思维自身为对象的立场起初显为直接的。§574 中科学已回到开端，逻辑的普遍性在具体内容中得到证实。把这两处的立场连起来，才有在同一立场上分说开端和结果的推论。 |
| C17 · `theCircleOfMediations` | §189 第一格 E–B–A 的前提 E–B、B–A 依次在第三格、第二格中得到中介。任取一格，追踪它的两个前提各由哪一格来中介，三格便都牵涉在内。 |
| C18 · `natureAndSpiritInTheThreeSyllogisms` | §§575–577 的中项依次为自然、精神、自知的理性。自然又是第二次推论的前提，精神是第三次的前提。末节括注把前两次推论一同指为自知理性的显现。附证 `spiritAsPresupposition` 读 [1817 年初版 §477，287–288 页](<https://archive.org/download/10045975/10045975_text.pdf#page=313>) 就精神自身所作的补充。 |
| `HegelSyllogism.lean` 五项 | [§§183–185](https://www.hegel-system.de/de/werke/08/08-01.htm#enz-183)，GW 20，193–195 页。[1151–1155](notes/entries/05-Enz.md#1151) 区分改变中项和同一中项联结不同普遍项。取不同方面可以分别给相反的判断作推论。再为每个直接前提索求两项前提，逐处计算，需求每轮加倍。[§189](notes/entries/05-Enz.md#1150) 另按三格辨明两项前提分别在哪里得到中介。 |

### 《法哲学原理》

[德文正文及作者附释](https://www.hegel-system.de/de/werke/07/07-01.htm) · [初印本第 232–234 页](https://hegel.net/hegelwerke/Hegel1821-Grundlinien_der_Philosophie_des_Rechts.pdf#page=257) · [用字、出处和推演范围](notes/Hegel-editions.md#245-以增加工作来救济贫困时的产品过剩)

| 条目 | 原文、建模选择与复核结果 |
| --- | --- |
| C19 · `excess_grows` | §245 的消费者自己也生产。新增生产与新增吸收量要放回同一就业安排中比较。若原已有过剩或供需持平，前者超过后者时过剩才增加。 |
| C20 · `provisionAndItsConsequences` | 第 245 节从直接供养说到提供工作。前者保住生计却同自立和荣誉的感受相冲突。后者使产量增加，在黑格尔所述的情形下又会加重困难。`consequencesForTheExpedients` 只及这两种办法。 |
| C21 · `thePeoplesAmongWhomConsumersAreSought` | 第 246 节指明这一市民社会寻找消费者的去向。比较的或是这里过剩而其他民族较少的某种资料，或是一般的工艺。两处写的都是寻找。 |
| `HegelRight.lean` 两项 | §§36–38 先撇开个人利益，再说许可与禁止。另须一次合规的不行使作为见证，才排得掉必须行使。 |

### 《逻辑学》

[1812 年初版，开端论证，第 11–14 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=53) 及 [有、无与变，第 24–25 页](https://hegel.net/hegelwerke/Hegel1812-Wissenschaft_der_Logik-Bd1-ohne_suche.pdf#page=66)。

| 条目 | 原文、建模选择与复核结果 |
| --- | --- |
| C22 · `unmediatedBeginning` | 分析开端的熟悉表象已经预取具体统一。外部与内部两种区分见纯有一节。`beginningWithOpenModes` 放开区分的种数，仍须说明每项规定何以引入开端所排除的中介。 |
| C23 · `fromOpeningToSameness` | 纯无一节另论思维或直观无。纯无缺少规定是独立前提。所证相同限于所列规定的外延。空的思维何以回到纯有仍待说明。 |
| C24 · `transitionUnderdetermined` | 原文说已经过渡，又说差别立即消逝。旧命题允许独立给定关系，现将两个见证都限制在同内容的位置上。`twoPositions` 说明只要必须有去处又不得在原位停留，两个位置就已强制双向箭头。`forcedDestination` 放开位置数目，给出唯一去处的条件。各自消逝的根据仍不能由关系图给出。 |

### 逐段校读

五个黑格尔模块的 1,047 项具名定理按原书分列。各条可从[《精神现象学》](notes/entries/04-PhG.md)、[《哲学全书》](notes/entries/05-Enz.md)、[《法哲学原理》](notes/entries/06-GPR.md)和[《逻辑学》](notes/entries/07-WdL.md)查到原文、回译、推演依据与范围。C20 和 C21 的旧题及判词仍见[回译档案](data/back_translation_review.json)。现行式的对应记录在[修订表](REVISIONS.md)。
