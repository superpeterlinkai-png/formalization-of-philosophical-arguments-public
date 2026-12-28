# 补证、正文附证与论文选例 · 独立双评

[各组与判词说明](README.md) · [评阅底本](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/tree/7707a405e08ca9fcd2b50824e46a5bd0b5449b4f/corpus) · [完整记录](../data/source_pairs.jsonl)

每组三个字母从左到右表示原典与释义、自然语言与公式、公式与 Lean。E 吻合，Q 有限定，D 偏差，U 待查，N 不适用。两份判词均针对底本，条目链接指向修订稿。

| 对应层次 | 两评同判 | 两评均 E | 至少一评 D | 至少一评 U | 任一评 N |
| --- | ---: | ---: | ---: | ---: | ---: |
| 原典与释义 | 72 / 101（71.3%） | 18 / 101（17.8%） | 0 | 0 | 0 |
| 自然语言与公式 | 92 / 101（91.1%） | 81 / 101（80.2%） | 5 | 0 | 0 |
| 公式与 Lean | 101 / 101（100.0%） | 101 / 101（100.0%） | 0 | 0 | 0 |

补证的 S 号按本轮顺序分配。点入编号可见原文件的补证号和 Lean 名。

| 条目 | 评阅 A | 评阅 B | 复核与改动 |
| --- | --- | --- | --- |
| [C02](../READINGS.md#c02)<br>rulesOfTimeDetermination | **A · QEE**　类比原理的时间统一作为前提，规则在逐项量词之内。 | **B · EEE**　时间关系统一及经验时间规定从属规则双前提，每项各取一规则。 | — |
| [C08](../READINGS.md#c08)<br>groundsForAssumingFreedom | **A · QEE**　AA V4认识根据的反事实降为条件句，未把可能克制当预测。 | **B · QEE**　V4注让步无矛盾，反事实压作条件，证言迟疑列假定，意识义务给能力判断。 | — |
| [C09](../READINGS.md#c09)<br>oneSubjectOfBothCausalities | **A · QEE**　两种因果性在同一主体上已设，分别以纯粹和经验意识谓词表示。 | **B · EEE**　V6注同一主体兼具两因果性，同一见证两种意识表象。 | — |
| [C10](../READINGS.md#c10)<br>conceptsInThesisAndAntithesis | **A · EEE**　§57按改述排确定概念，仍有根据故可取未定者。 | **B · EEE**　据V340末重述排确定根据，取任一根据即得未确定者。 | — |
| [C11](../READINGS.md#c11)<br>determinationByIntuition | **A · QEE**　由完善概念推广至任一可直观规定的根据，保留证明可能。 | **B · QEE**　从完善概念的可配直观扩大至所有可规定根据，明确保留证明可能性。 | — |
| [C12](../READINGS.md#c12)<br>compatibilityOfTheTwoClaims | **A · QEE**　给定未定概念取单元素为根据，限相容性展示。 | **B · QEE**　只列指定未确定概念为根据构造相容例，未推出超感性基底。 | — |
| [C22](../READINGS.md#c22)<br>unmediatedBeginning | **A · QEE**　GW11页33外在、内在区别皆须中介，按两种情形排尽。 | **B · QEE**　对外和内部之分是给定分析，任一规定均经区别致中介。 | — |
| [C23](../READINGS.md#c23)<br>fromOpeningToSameness | **A · QEE**　纯无的空另给，同规定限于所列内容，无由此事直接推出消逝。 | **B · EEE**　有空由开端推得，无空另取作前提，同只逐项比较所列内容。 | — |
| [C24](../READINGS.md#c24)<br>transitionUnderdetermined | **A · QEE**　消逝关系独立赋值，结论只是否定双向合取，构造取同位。 | **B · QEE**　两空位置分别给自环与异位关系，证内容同不强制双向，原文消逝另立。 | — |
| [C25](../READINGS.md#c25)<br>boundaryFromConstituentMarks | **A · QEE**　§88交并图示改用任意可取交邻域，边界定义已标出。 | **B · QEE**　§88界线比喻以邻域变值重构，用交封闭回溯合取与析取的实际标志。 | — |
| [C26](../READINGS.md#c26)<br>universalAndExistentialJudgments | **A · QEE**　以§53零数转写§88的两种判断，非全称本身有存在承诺。 | **B · QEE**　§53零数判准移入§88，两种计数分别找反例及共同实例。 | — |
| [C27](../READINGS.md#c27)<br>successionByDeletingFromTheGivenConcept | **A · QEE**　§76见证可异，配对后两侧各删一点移至指定概念。 | **B · EEE**　§76见证概念可异于G，由两域配对删除相应项，再按数同判准转回。 | — |
| [C28](../READINGS.md#c28)<br>selfSuccessionAndInfinity | **A · QEE**　自接排除有限据§83，∞₁紧接自身尚须构造删零配对。 | **B · QEE**　§84说跟随，紧接系借删项加强，删零应用另需同域计数。 | 《弗雷格》§84 的对读已并列链接 shiftFinite、C28 与 infiniteCount。保留论文选例原有的通则，在作者篇中指向同域的应用。 |
| [C29](../READINGS.md#c29)<br>nestedSegmentsOfFiniteNumbers | **A · QEE**　以133比较同起点后项，零项另处置，串接得末段包含。 | **B · QEE**　式133比较共同起点后两项，等零两案另判，Reach传递给包含。 | — |
| [C30](../READINGS.md#c30)<br>incompatibilityBasis | **A · EEE**　不相容取同项得否定，其余三式经经典分情况核对。 | **B · EEE**　第148页以不相容重复同参作否定，四真值函数经典分支逐验。 | — |
| [C31](../READINGS.md#c31)<br>fourth | **A · EEE**　原则4交换前两项而保留末项与右结合方向。 | **B · EEE**　第149页第四条保留末项，交换外项与内首项，按材料蕴涵读。 | — |
| [C32](../READINGS.md#c32)<br>fifth | **A · EEE**　原则5两端加同析取项，外层亦为书中蕴涵。 | **B · EEE**　第150页第五条左添同一析取项，代入非p正得A。 | — |
| [C33](../READINGS.md#c33)<br>ordered_chain | **A · EEE**　页150–151先取第五式得A，第四式给B，再由二者分离。 | **B · EEE**　第五条实例A及第四条实例B交给分离，结论嵌套次序正确。 | — |
| [C34](../READINGS.md#c34)<br>implicationChain | **A · QEE**　两个蕴涵已作独立输入，少了书中取得嵌套式一步。 | **B · QEE**　两条已证蕴涵分别传入，与书中从原则导出嵌套式的差别已明示。 | — |
| [C35](../READINGS.md#c35)<br>usableRule | **A · QEE**　4.0141读谱通则按存在恢复函数解释，选择代表未给实际规则。 | **B · QEE**　4.0141读谱通则缩为实际记录可恢复，选择代表仅保证函数存在。 | — |
| [C36](../READINGS.md#c36)<br>discAndScore | **A · QEE**　双向恢复额外要求同曲内两种记录同异一致。 | **B · QEE**　同曲才须比较两记法的同一性，异曲由各自可读排除同记号。 | — |
| [C37](../READINGS.md#c37)<br>scoreFromTheSymphony | **A · QEE**　按指定投射由刻纹经曲写谱，读回律保证所写谱的单射。 | **B · QEE**　核1921页213仅指增补72，1922页64循纹读曲再得谱，规则另要求读回。 | — |
| [C38](../READINGS.md#c38)<br>senseInclusion | **A · QEE**　1922年5.12真根据方向取补转为内容包含，双条件另依定义。 | **B · QEE**　1922取q真根据包含于p，排除集方向反转，双向来自定义。 | — |
| [C39](../READINGS.md#c39)<br>commonAssertion | **A · QEE**　有意义取双极，借p的假例及共同真例使合取双极。 | **B · QEE**　5.1241合取肯定双项，以p假例及共同真例构成有两极的合取。 | — |
| [L01](../RevisitLanguage.lean)<br>projectionBackToGrooves | **A · QEE**　4.0141末句方向合文，原刻纹复得须已在译出像中。 | **B · QEE**　4.0141末句谱到唱片，添读回与翻译保曲后刻纹不变点恰为复合映射像。 | — |
| [R01](../systems/parallel/Hegel.md#foundation)<br>foundation | **A · QEE**　房屋的基础与根据据页309区分，规定外在即不说明另作普遍前提。 | **B · EEE**　GW11页309重性支撑立稳，居室特定安排同它外在，故可作有基础无该根据的实例。 | — |
| [R02](../systems/parallel/Hegel.md#practical)<br>practical | **A · QEE**　页234–235实行后重置预设，反思排除忘却是条件读法。 | **B · QEE**　GW12页234忘却已扬弃而重设未实行，235反思破除主观立场，形式化为排斥重复。 | — |
| [R03](../systems/parallel/Hegel.md#together)<br>together | **A · QEE**　页321全事在条件中按内容逐项覆盖写，未由此推出实存。 | **B · QEE**　GW11页321事情在全部条件中，取各条件与此事相关内容，只核逐项覆盖。 | — |
| [S001](../notes/companion/Frege.md#s1)<br>fromInitialTruths | **A · QEE**　§3追到初始真理，以定义准许根据为第二支，保真作前提。 | **B · QEE**　§3追至起点并核定义所据，另设两规则保真后归纳。 | — |
| [S002](../notes/companion/Frege.md#s2)<br>factInTrace | **A · QEE**　查见个别事实是存在一支命中初始事实，定义理由也计入。 | **B · EEE**　定义与推理双分枝取或，恰有一初始事实可引。 | 校读 |
| [S003](../notes/companion/Frege.md#s3)<br>factsOnEachRoute | **A · QEE**　§3不免诉诸事实按有证明且每证有某事实读，事实可变。 | **B · EEE**　每份证明各有事实支路，非一事实用于所有证明，保留有证明。 | — |
| [S004](../notes/companion/Frege.md#s5)<br>unitFixes | **A · QEE**　1861本8、15条移入整数列，用平移公式补唯一性。 | **B · QEE**　第3页8–9条合排，式(8)明列b=a+e，第15条递推配此初值在整数上唯一确定加法。 | 校读<br>复核 1861 年本第 3 页，原印合题「8–9. Erklärung」，取后项是式 (8)，取前项是式 (9)。第 4 页的 nach 8 回指前一式。已统一注明合题和式号。 |
| [S005](../notes/companion/Frege.md#s6)<br>bothDirections | **A · QEE**　从整数模型回到正数下标及零、负单位，区分下标与值。 | **B · QEE**　由单位条件回推零和负一，正段自然数下标另加一。 | — |
| [S006](../notes/companion/Frege.md#s8)<br>addingNegativeUnit | **A · EEE**　第17条确依13、15、14次序取前后步互消。 | **B · EEE**　§17依13添正负单位、15移前进、14相消。 | — |
| [S007](../notes/companion/Frege.md#s12)<br>rightAngleAndZero | **A · EEE**　§53直角作标志，概念数零靠zeroIff重述无例。 | **B · EEE**　直角为标志，零属合成概念，经计数零律排直角实例。 | — |
| [S008](../notes/companion/Frege.md#s13)<br>fourMarks | **A · QEE**　Zahl四位置各自成组，§55删除规则应用于§54实例。 | **B · QEE**　Zahl四位置各成单元组，按§55递删，限该整句定义。 | — |
| [S009](../notes/companion/Frege.md#s14)<br>goldAndFourPips | **A · QEE**　§58两例联用§72，四字形互异故可用字符值配对。 | **B · QEE**　Gold四个字形各异，联读§72用四索引配骰点。 | — |
| [S010](../notes/companion/Frege.md#s24)<br>extensionalShortcut | **A · QEE**　D接受propext换命题，可把第27式转为任意真句，属实现限制。 | **B · QEE**　借propext把真式替换入自蕴涵，只核外延，未冒称原推演。 | — |
| [S011](../notes/companion/Frege.md#s25)<br>scopeOf75 | **A · QEE**　第75式印作外a内d，据69及德文校为外d内a可复得遗传。 | **B · EEE**　第60页75式据69式校为先d后a，遗传性质前提辖域保留。 | 校读 |
| [S012](../notes/companion/Frege.md#s26)<br>closeBoth | **A · QEE**　两个全称前置保同一d约束，等价于69的遗传性。 | **B · QEE**　保持d两现同约束，两全称前移后可交换。 | — |
| [S013](../notes/companion/Frege.md#s27)<br>generalizing74 | **A · QEE**　第80式接受概括后的74式得81，页64小图F(x)依74校读。 | **B · EEE**　74式末项F(y)，与关系式共用y，80式给跟随闭包。 | 校读 |
| [S014](../notes/companion/Frege.md#s28)<br>endpointOf107 | **A · QEE**　第106式上下支同终点v，借102、107得108所说归属。 | **B · EEE**　106式代换落v，102式一步由y到v，107式推回系列内。 | — |
| [S015](../notes/companion/Frege.md#s29)<br>cycleThroughNext | **A · QEE**　第124式给始于y的归属，异项条件排除等同，再借98拼环。 | **B · QEE**　单值及异项条件下由124式移环至y，98合接。 | — |
| [S016](../notes/companion/Frege.md#s30)<br>noFirstStep | **A · QEE**　第76式取恒假为遗传性质排除跟随者，无需单值性。 | **B · EEE**　无直接后项时恒假性质满足遗传和首步要求，91给逆向。 | — |
| [S017](../notes/companion/Frege.md#s31)<br>solutionOfLambda | **A · QEE**　汉克尔19页由式1解出候选值，补上代回方才有解。 | **B · EEE**　汉克尔式1给λ右参数固定时消去，候选解仍须代回。 | — |
| [S018](../notes/companion/Frege.md#s33)<br>modulus | **A · QEE**　23页单位另设，这里以任一a构造λ(a,a)并借双侧消去证明。 | **B · QEE**　由非空、可消、结合及两互逆式补证单位存在唯一。 | — |
| [S019](../notes/companion/Frege.md#s34)<br>consequencesOfModulus | **A · EEE**　式7设右单位，式8借结合与消去，9、10分别用1、2。 | **B · EEE**　右单位对所有a取定，结合及消去得左单位再定两差。 | 校读 |
| [S020](../notes/companion/Frege.md#s35)<br>zeroMultiplier | **A · QEE**　20页举乘零不单义，给异于零的数又可检验无解。 | **B · EEE**　乘零吸收，非零积无解且零积反有多个解。 | — |
| [S021](../notes/companion/Frege.md#s36)<br>addDifference | **A · EEE**　22页式4先合c再用互逆，29页加减次序一致。 | **B · EEE**　与c合复原，式1、2及结合给加差式。 | — |
| [S022](../notes/companion/Frege.md#s37)<br>successiveDifferences | **A · EEE**　式5先复c后复b，写成c+b保留非交换情形。 | **B · EEE**　先还c再还b，次序c+b无需交换。 | — |
| [S023](../notes/companion/Frege.md#s38)<br>subtractDifference | **A · EEE**　式6以(a+c)−b复回a，不交换b、c。 | **B · EEE**　先取右边以加差规则和互逆求回a，减差因子未交换。 | — |
| [S024](../notes/companion/Frege.md#s42)<br>orderTest | **A · QEE**　ad+bc与ad+cb差别以非交换标量凸显，另需零的左单位律。 | **B · QEE**　弗111作ad+bc，罗75作ad+cb，纯虚乘纯实及左零单位检出交换律。 | — |
| [S025](../notes/companion/Frege.md#s43)<br>russellOrder | **A · QEE**　依罗素次序右乘i比较实部，需同码同实部与双重负号律。 | **B · QEE**　右乘i后读出负虚部，二次取负复原，限保乘与同码同实部。 | — |
| [S026](../notes/companion/Frege.md#s44)<br>twoImaginaryFactors | **A · EEE**　两书次序相异，纯虚相乘时第二项各零，得实数副本。 | **B · EEE**　两种次序纯虚相乘第二项含零，第一项均为零减bd。 | — |
| [S027](../notes/companion/FregeStudy.md#s1)<br>twoNegationStrokes | **A · QEE**　V′右两否定划在概念取值下化为排除两个外延。 | **B · EEE**　第262页V′右方下支两短划分别否定下端等值及条件式，经典化简保留两例外。 | — |
| [S028](../notes/companion/FregeStudy.md#s2)<br>exceptionClauses | **A · QEE**　262页文字先排第一外延、反向排第二，异项时多两项。 | **B · EEE**　右栏两从句只各除己外延，异时仍须在另一个外延单向成立。 | — |
| [S029](../notes/companion/FregeStudy.md#s8)<br>parallelIntercepts | **A · QEE**　F.6共线另加两次移动，消共轭后得截距式，依坐标公设。 | **B · QEE**　F.6添两次移动才能消去两段，交点条件另供系数差非零。 | — |
| [S030](../notes/companion/FregeStudy.md#s9)<br>sameFactorForTwoSides | **A · QEE**　F.2–4的两次反射按坐标规律合为同一非零倍数。 | **B · QEE**　F.2–4连作两次对称，复坐标两次共轭后两边同因子。 | — |
| [S031](../notes/companion/FregeStudy.md#s10)<br>uniquenessWithMovedPoints | **A · QEE**　O异于C给PQ非零，在增设移动与坐标规律后只证F.10唯一。 | **B · QEE**　F.8交点异于原点使PQ可消，附加坐标与移动后才得F.10。 | — |
| [S032](../notes/companion/KU.md#s1)<br>palaceAndPossession | **A · QEE**　宫殿例的无意占有与观看满意并列作前提，检验推不出占有欲。 | **B · QEE**　V205原问对存在漠然仍喜表象，求占有是具体化条件。 | 校读 |
| [S033](../notes/companion/KU.md#s2)<br>impartialAppraisal | **A · EEE**　利害参与即偏私而失纯粹性，AA V205照此逆推。 | **B · QEE**　V205原文并列偏私与不纯，式另置偏私排纯为桥梁。 | — |
| [S034](../notes/companion/KU.md#s4)<br>attunementByFeeling | **A · QQE**　最适调谐由感受规定，式中只以byFeeling表之，未单列排除概念。 | **B · EQE**　V239说只能凭感受且非依概念，式中byFeeling未单列排除项。 | 校读 |
| [S035](../notes/companion/KU.md#s5)<br>comparisonAtOnePoint | **A · QEE**　共同最优及个人并列同感另设，非由普遍可传达性直接推出。 | **B · QQE**　为调谐增设共同最优与并列条件，命题等值只比某种感受有无。 | 校读 |
| [S036](../notes/companion/KU.md#s6)<br>vocationAndPleasure | **A · EQE**　AA V258不快与使命之感关系合文，式末seen须实际觉察。 | **B · EEE**　V258不相称的不快唤起超感性使命，依使命看又生快，两路同始。 | 校读 |
| [S037](../notes/companion/KU.md#s7)<br>correspondenceToIntuition | **A · QEE**　相应直观指可能相应的感性直观，可规定蕴涵可证明作附款。 | **B · QEE**　V340若能配直观则原则上可证，式经可规定性拆为两项条件。 | — |
| [S038](../notes/companion/KU.md#s10)<br>moralResolve | **A · EEE**　斯宾诺莎为设想中同一正直者，存在见证取其自身。 | **B · EEE**　V452设想正直者否认神与来世且无私向善，以同一人作见证。 | — |
| [S039](../notes/companion/KpV.md#s1)<br>adviceAndMeans | **A · QQE**　以advised双向界定范围已含劝告的充分与必要条件。 | **B · QEE**　V20–21有别的财源可无须自备，劝告与目标自备之合取等价是设限。 | 校读 |
| [S040](../notes/companion/KpV.md#s2)<br>expectationOfReturn | **A · QEE**　无证许可经返还预期消失排除此类寄存，两中介另给。 | **B · QEE**　V27以预期消失解释普遍化后果，证明限无证寄存。 | — |
| [S041](../notes/companion/KpV.md#s3)<br>meansPresupposeDeposit | **A · QQE**　式末排除使用该手段与普遍法则并存，中文却说保留使用条件。 | **B · EDE**　由使用需寄存及法则令寄存消失，式排除的是使用且作法则，中文排除的是条件保留且作法则。 | 校读<br>usesDeposit 指实际使用寄存这一手段。已把仅涉及其使用条件的措辞改为实际使用。 |
| [S042](../notes/companion/KpV.md#s6)<br>characterAndPlight | **A · EEE**　AA V156括注不愿处其境，愿望对象可分。 | **B · EEE**　V156括注不愿同境而愿具其品格，用同一愿望谓词区分。 | — |
| [S043](../notes/companion/KpV.md#s7)<br>theMaximOfRevenge | **A · EEE**　复仇准则已采纳与不成法则可并存，冲突作前提。 | **B · EEE**　V19采纳复仇准则与洞见其普遍冲突可以并存。 | — |
| [S044](../notes/companion/KpV.md#s8)<br>categoriesOfModality | **A · QEE**　模态栏含义务，过渡仅problematisch，按每项分配整体规定。 | **B · EQE**　V66表列义务，67说过渡只属或然。Lean论每一义务所属类。 | 校读 |
| [S045](../notes/companion/KrV.md#s6)<br>effectsOfSunlight | **A · QEE**　光照蜡与泥的异效另给，先行条件不指认经验原因。 | **B · QEE**　III500蜡与泥之不同由经验给出，先行条件仅作另设的一般要求。 | — |
| [S046](../notes/companion/KrV.md#s9)<br>countDots | **A · QEE**　数的图型只取逐次加一的计数部分，以十进制合计。 | **B · QEE**　由逐一添加扩至任意两段，另用十进位计数，未从图像推出图式。 | — |
| [S047](../notes/companion/Limits.md#s18)<br>positionWithLeftLimit | **A · QEE**　警察消失例另设内点及两侧逼近，左极限固定后须同右极限。 | **B · QQE**　罗114左极限异于当时值，改点连续是全序全函数补证。 | 校读 |
| [S048](../notes/companion/Tractatus.md#s2)<br>falseWithSense | **A · QEE**　2.0201、3.24按描述合取读，假值见证已给，双极另需同真。 | **B · QEE**　2.0201及3.24限肯定复合物句，描述不真给一假赋值，能同真才有两极。 | — |
| [S049](../notes/companion/WdL.md#s1)<br>theOppositeIncludedInTheRicherConcept | **A · QEE**　GW11页25把丰富解释为另含对立面，原项不含作为前提。 | **B · QEE**　多出对立面读作先前未列，指定该对立面作见证。 | — |
| [S050](../notes/companion/WdL.md#s2)<br>vanishingInTheOther | **A · QQE**　仅同规定不推出无规定，式另要求两项各空且彼此有异。 | **B · EQE**　GW11页44分别说二者无规定、相异及彼此消逝，式以前两项为前提。 | 校读 |
| [S051](../notes/companion/WdL.md#s3)<br>immediacyOfTheUnity | **A · QEE**　页57–58环节失直接性和统一自身有直接性分用谓词，后者已给。 | **B · EQE**　统一的直接性与环节独立性分开，但前者是给定的。 | 校读 |
| [S052](../notes/companion/WdL.md#s4)<br>manifoldInAnyAdmissibleIntuition | **A · EEE**　AA III303所需排除遍及可能直观，留一容许杂多者即可阻断。 | **B · EEE**　反题说任何直观中不可能有杂多，另一直观作反证，不等于未意识到。 | — |
| [S053](../notes/companion/WdL.md#s5)<br>oneNumberAndItsUnits | **A · QEE**　一个十与十个一用嵌套列长拆看，未重构数的界限。 | **B · QEE**　Ein Zehen用一列内包十个一，取扁平长度核算。 | — |
| [S054](../notes/companion/WdL.md#s6)<br>equidistanceWhenTheUnitChanges | **A · QEE**　圆周等距比较附加整数长度模型和正倍数消去。 | **B · QEE**　圆周等距另转自然数换单位，同乘正数及消去双向成立。 | — |
| [S055](../notes/companion/WdL.md#s7)<br>namingADegreeAndCountingItsUnits | **A · QQE**　单件表和十、二十项表可比长度，却未规定degree就是第n度。 | **B · QQE**　第十度是一个度，式只比较任一单元素列和十或二十项列的长度。 | 校读 |
| [S056](../notes/companion/WdL.md#s8)<br>pitchAndLoudness | **A · QEE**　音高的振动数与音量的可听范围分别比较，同期与严格增加为条件。 | **B · EEE**　第137页音高对振数、响度对空间，各取严格增加的逆否。 | — |
| [S057](../notes/companion/WdL.md#s11)<br>sameEndpoints | **A · QEE**　对应GW11页172末否定，另改中点而保持端点，倍量用整数检验。 | **B · QEE**　同端点时以双倍中点消分母，原等式字母相同却非同端点。 | — |
| [S058](../notes/companion/WdL.md#s21)<br>propagateRatio | **A · QEE**　取任意沿边不变的判断全域恒定，再以约去正因子传比例。 | **B · QEE**　引入边上保持判断的全局条件，消中间列正数传比。 | — |
| [S059](../notes/companion/WdL.md#s26)<br>commonSeriesThroughActualSeparations | **A · QQE**　分离见证量化含i=k且平衡式施于一切分离，较一般两行用语强。 | **B · QQE**　第213页有分离才中和，式另要连通及正量见证。 | 校读、Lean 源码<br>表的一行同自身成比例由乘法交换给出，已将实际分离的见证限于不同行。 |
| [S060](../notes/companion/WdL.md#s32)<br>theNegativeItPositsAndSublates | **A · QQE**　页281反思设定自己，式以外域某d代自己，并要求所设者均扬弃。 | **B · EQE**　第281页设为否定的正是所扬弃者，同一d有保留，own仅保证存在。 | 校读 |
| [S061](../notes/companion/WdL.md#s33)<br>bothDeterminationsInTheReturnToGround | **A · QEE**　同一x取为根据，两端被设且失独立作扬弃的条件读法。 | **B · QEE**　正负项失分离独立性，借同一x表统一与根据，归属由posited保留。 | — |
| [S062](../notes/companion/WdL.md#s34)<br>aboveAndBelowInOneRelation | **A · QQE**　页288上与下互为条件，式另有非对称，强于两端有别。 | **B · EQE**　第288页上下以对方为条件，式还要求非对称，强于两端有别。 | 校读 |
| [S063](../notes/companion/WdL.md#s35)<br>theImplementBearsTheMechanicalAction | **A · QDE**　页166工具承受作用，中文「直接投入才有磨损」是必要条件，式由工作推磨损且目的仅未直接投入。 | **B · EDE**　工具受磨损而目的免直接投入，中文「直接投入才有磨损」与式works→wear方向倒转。 | 校读<br>GW 12 第 166 页说被置入的客体经受消磨。条件写作由工作推出磨损，目的的保存只取免受直接机械作用这一层。 |
| [S064](../notes/companion/WdL.md#s36)<br>finishedPurposeServingAFurtherPurpose | **A · QDE**　页169说只有在用与损耗中才尽其规定，式却令凡制成者已被使用，p和q仍可同一。 | **B · QDE**　第169页成品只在使用磨损中实现其规定，式却预设每个成品都得到使用，且未要求用途相异。 | 校读、Lean 源码<br>GW 12 第 169 页 nur durch ihren Gebrauch und Abnutzung 限定的是实现自身规定。已在 Lean 中补明这一前提及磨损条件，撤去两种目的必定不同的读法。 |
| [S065](../notes/companion/WdL.md#s37)<br>appropriationTransformsTheObject | **A · QDE**　同化同一对象已由takes设定，式由原有规定存在推丧失，文字却把丧失置于前件。 | **B · EDE**　第189页同化剥去特殊性，式由占有、旧规定存在推丧失，中文把丧失放前件。 | 校读<br>GW 12 第 189 页从占有说到同化。已改成从原有特殊规定的存在推出其中有规定丧失。 |
| [S066](../notes/companion/WdL.md#s38)<br>externalConflictInTheInternalProcess | **A · QQE**　主词保持，productOf只连外物与产物，且被规定就维持生命作额外前提。 | **B · QQE**　同一生命支配产物而再生产，产物仅属外物o，维持由result补设。 | 校读、Lean 源码<br>产物关系加上个体参数，同一外物卷入其他个体的活动时不再混用两次活动的产物。 |
| [S067](../notes/companion/WdL.md#s39)<br>anotherLivingIndividualAsObject | **A · QDE**　页190与另一活物的自我关系缩为同类，独立只写单向，式已设有这样的他者。 | **B · EQE**　第190页另一个活的个体与同类，式只保留类同与单向独立。 | 校读<br>原段还谈个体在对方中的自我关系。证明只用同类、单向独立与相异，已收窄结论并注明省略处。 |
| [S068](../notes/companion/WdL.md#s45)<br>theRestOfTheNeutralProduct | **A · EEE**　页273中性静止只标示所缺的返回，不是过程自身维持。 | **B · EEE**　第273页中性静止只表示缺少的返回环节，反证不能自我维持。 | — |
| [S069](../notes/companion/WdL.md#s46)<br>oppositionPreservedInRest | **A · QEE**　同一规定保持而具对立力量，未刻画对立双方。 | **B · QEE**　保存且未失去对立力量各列前提，同一规定同时见证。 | — |
| [S070](../notes/companion/WdL.md#s47)<br>returnWithinTheOrganicShape | **A · QEE**　页275返回即自我维持，按同一外向活动的诸规定合取。 | **B · EEE**　第275页机械化学行为又是回归和自保，取同一向外活动。 | — |
| [V01](../systems/VARIANTS.md#v12)<br>reassociatePositiveSums | **A · QEE**　§6以结合律补例中缺步，正段单位归纳是追加的证明。 | **B · QEE**　弗§6所缺等式由加一递推特例补足，再添生成原则归纳第三加项。 | — |
| [V02](../systems/VARIANTS.md#v8)<br>survivesUse | **A · QQE**　页166犁较享用耐久，能逆推消磨时仍存还靠先时存续。 | **B · QQE**　犁久于一次享用，式另需存留向前封闭且至少一次受损不晚于结束。 | 已在《黑格尔》一文列明 earlier 所用的条件，补出存留从较晚时刻推回较早时刻的前提。 |
| [V03](../systems/VARIANTS.md#v9)<br>workingParts | **A · QEE**　页169梁与轴分别受力磨损，抽为至少一部件经受并磨损。 | **B · EQE**　石梁受压、轮轴摩擦，式以至少一部件承受为前提。 | 依 workingParts 明列从承受作用到磨损这一前提，补明证明中的存在结论和逆否推论。 |
