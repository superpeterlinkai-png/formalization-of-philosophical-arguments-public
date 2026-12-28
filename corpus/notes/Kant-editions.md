# 康德的版本异文、转录与推理条件

读影印时先看纸面页码。下列链接在 PDF 中另给影像序号。A、B 分指《纯粹理性批判》1781、1787 年印本，AA 指《康德全集》学院版的电子文本。另列的[项目所用 B 转录](https://www.gutenberg.org/cache/epub/6343/pg6343.txt)按本次查阅的文本行号索引，在线文本如有改动宜按词查找。行号和 OCR 都不能单独用来判定是否改版。这里记录读到的差别，未推断改动出自作者还是编辑。

## 物体可变与物体可分

翻到 [A68](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=100) 和 [B93](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=141)。两处从物体可变（veränderlich）说起，接着却讲可分者（Theilbaren）的概念。对读 [AA IV 58](https://www.korpora.org/Kant/aa04/058.html) 至 [59](https://www.korpora.org/Kant/aa04/059.html) 及 [III 85](https://www.korpora.org/Kant/aa03/085.html) 至 [86](https://www.korpora.org/Kant/aa03/086.html)，前项也用了可分（theilbar）。

对金属通过物体这个中项取得谓词的例子，[第 68 项](../PhilosophyLean/KantCritiques.lean#L3153)用一个谓词贯穿。[第 69 项](../PhilosophyLean/KantCritiques.lean#L3161)分列印本与学院版的文字。读初印本的前一句，可把「可变」用于金属。依学院版的前一句，则可把「可分」用于金属。两次推演各自沿用前提中的谓词。

## 连比例与四项比例

[A179](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=211) 与 [B222](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=270) 在数学类比处印给两项而得第三项。[AA IV 123](https://www.korpora.org/Kant/aa04/123.html)、[III 160](https://www.korpora.org/Kant/aa03/160.html) 至 [161](https://www.korpora.org/Kant/aa03/161.html) 写给三项而得第四项。纸本读法若按连比例理解，中项复用。学院版读法允许两个中间位置不同。两处都要接着看哲学类比怎样以关系引导经验中的寻找。

|读法|交叉乘积|自然数解的条件|检验|
|---|---|---|---|
|两项求三|a × c = b × b|取正整数 a、k，令 b = a × k。在三项求四中取第三项等于 b，得唯一正整数解|[第 160 项](../PhilosophyLean/KantCritiques.lean#L6371)|
|三项求四|a × d = b × c|a 正且 a 整除 b × c 时有唯一解|[补证 fourthTerm](checks/KrV.lean)|

这两式不直接用除法。若解释成相等比值，须逐一排除作为分母的零。即使在原式里，也不能把任意三项自然数都有自然数第四项当作已证。

## 一个短语会改变论证的方向

|纸面|读到的差别|所涉推理|
|---|---|---|
|[A131](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=163) 与 [B170](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=218)|两处均为 rein **oder** empirisch。[AA III 130](https://www.korpora.org/Kant/aa03/130.html) 同。转录第 4991 行为 und|[第 112 项](../PhilosophyLean/KantCritiques.lean#L4544) 所依的抽去内容涵盖纯的认识，也涵盖经验的认识|
|[A176](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=208) 与 [B218](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=266)|两印本在感觉作为感觉的给予处用 a priori。[AA IV 121](https://www.korpora.org/Kant/aa04/121.html) 和 [III 158](https://www.korpora.org/Kant/aa03/158.html) 用 a posteriori|[第 153 项](../PhilosophyLean/KantCritiques.lean#L5007) 依学院版说明感觉之质的经验给予，把经验给予作为原文背景。式中以每一感觉有程度为前提，检验有某种性质的感觉也有某个程度|
|[A177](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=209) 与 [B220](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=268)|两处为 allgemeinen。[AA III 159](https://www.korpora.org/Kant/aa03/159.html) 同。转录第 6168 行作 angeben|[第 158 项](../PhilosophyLean/KantCritiques.lean#L6350) 涉及经验的时间规定在一般时间规定的规则之下|
|《判断力批判》[1790 年第 97 页](https://archive.org/download/00074320bsb/00074320bsb_text.pdf#page=163)|同段前文为理性法则，末句印 Ideen des **Verstandes**。[AA V 258 第 9 行](https://www.korpora.org/Kant/aa05/258.html) 为 Ideen der **Vernunft**|[第 613、614 项](../PhilosophyLean/KantCritiques.lean#L6012) 依上下文写理性要求。[补证 vocationAndPleasure](checks/KU.lean) 依学院版逐步写出不快、使命之感和愉快之间的联系。印本异文另列|

## 乐声打断邻人的思考与附注的起点

[1790 年第 218 页](https://archive.org/download/00074320bsb/00074320bsb_text.pdf#page=284) 至 [219 页](https://archive.org/download/00074320bsb/00074320bsb_text.pdf#page=285) 由不同艺术的比较转入无节号的 Anmerkung。邻居不得不停下思考那一段及注在 [AA V 330](https://www.korpora.org/Kant/aa05/330.html) 可查。故[第 663 项](../PhilosophyLean/KantCritiques.lean#L7721) 的邻人例请按 AA 查。初版第 219 页可定位后面的附注开头，学院版编为 §54。[第 664 项](../PhilosophyLean/KantCritiques.lean#L7748) 享受、痛苦、认可、不认可的四种搭配见 [AA V 331](https://www.korpora.org/Kant/aa05/331.html)。

## 红色可以再淡一点

[AA IV 117，第 10–16 行](https://www.korpora.org/Kant/aa04/117.html#z10)先写实在与否定之间还有可能的更弱的知觉。康德随即举红色为例。无论取多小的一度，它都绝非最小（「niemals der kleinste ist」）。把「还可减弱」写成「给定零以上的 d，能找出 c，使零低于 c，c 低于 d」。这个式子允许怎样的 c，取决于对「低于」有哪些约束。

[0125](../PhilosophyLean/KantCritiques.lean#L4682)从这条规则得出任意有限长度的链。把刻度减成零与红两项，凡第二项是红，都把这一对记进关系里。于是零与红、红与红都入表。每次取 c 为红，[repeatedMark](checks/KrV.lean#L155) 也能一步一步走下去，盘面上却再没有别的红。回译因而只说找到满足该关系的项。

按此段通常的强弱次序理解，[0148](../PhilosophyLean/KantCritiques.lean#L399)所用的非对称性已经足以排除最小正度。再用传递性，[distinctDegrees](checks/KrV.lean#L168) 就能把任意有限条彼此不同的正度逐项写出。证明从 d 选一个较弱的 c，接上从 c 得到的链。靠传递性才知道链尾各项也都低于 d。靠非对称性可知它们无一等于 d。这两项推导都没有给出实际可分辨的色阶数。

## 空时间各部分的条件

[第一组反题，AA III 295，第 7–15 行](https://www.korpora.org/Kant/aa03/295.html#z07)先说开端前必须有世界还不存在的时间，接着说空时间里各部分自身没有能使存在优先于不存在的区别性条件。原文由此谈世界的开始，仍为世界中个别系列的开始留了位置。

[0245](../PhilosophyLean/KantCritiques.lean#L9311)把条件相同的要求写给每一个此前全空的时刻 t。它允许 t 自己仍然是空的。证明真正用到的是，有一个比假定的开端更早、条件同它相同的时刻。如果开端上有什么标志足以保证世界存在，同样的标志就会让世界在这个更早时刻存在。[oneEarlierMatch](checks/KrV.lean#L208)只取这一处相同。

若给定开端，且时刻先后可比、关系可传递，又可从开端同全部更早时刻的条件相同，推出整段的要求。每一个此前全空的时刻都在开端或开端之前。它和它更早的时刻可以借开端作共同参照。[emptyPrefix](checks/KrV.lean#L219)给出往返两步。单独读 0245 时，不能默添这些次序假设。

## 自由范畴表的量和模态

[AA V 66](https://www.korpora.org/Kant/aa05/066.html)说明，次序从感性制约、在道德上还未规定之处进到只由道德法则规定之处。量这一栏由个人的准则写到规诫和法则。[0393](../PhilosophyLean/KantCritiques.lean#L2019)依第三项列出法则的规定，法则是先天的、既客观又主观的自由原则。[模态一栏](https://www.korpora.org/Kant/aa05/066.html)列有许可与不许可、义务与违反义务、完全与不完全义务。补证[以义务为例](checks/KpV.lean#L64)。[第 67 页](https://www.korpora.org/Kant/aa05/067.html)说明，模态范畴只把向道德原则的过渡作为可能引入，须由道德法则才能使之得到独断的规定。

## 亲见与传闻

[《判断力批判》§91，AA V 469，第 14–22 行](https://www.korpora.org/Kant/aa05/469.html#z14)说，借他人见证学到的事，对其中一位见证者原是自己的经验，或至少被预设为这样的经验。下一句才说，走历史信受这条路，必须有可能达到知识。康德以历史和地理上的对象说明何以这类事情仍列在事实一边。

[0733](../PhilosophyLean/KantCritiques.lean#L8970)已把亲见者放在传递链的开头。单从末端有一份报告往回推，情况就变了。[rootlessReport](checks/KU.lean#L130) 中两方互传，谁也没有亲见。[testimony](checks/KU.lean#L142) 另将合格的报告限为从亲见起经有限次转述得到的报告，这时确能找回一名亲见者。认出传递的起点与查明所报为真仍有距离。
