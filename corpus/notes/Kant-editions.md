# 康德两处论证中的版本问题与几处转录误差

读影印时先看纸面页码。下列链接在 PDF 中另给影像序号。A、B 分指《纯粹理性批判》1781、1787 年印本，AA 指《康德全集》学院版的电子文本。另列的[项目所用 B 转录](https://www.gutenberg.org/cache/epub/6343/pg6343.txt)按本次查阅的文本行号索引，在线文本如有改动宜按词查找。行号和 OCR 都不能单独用来判定是否改版。这里记录读到的差别，未推断改动出自作者还是编辑。

## 同一个三段论中途换了谓词吗

翻到 [A68](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=100) 和 [B93](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=141)。两处从物体可变（veränderlich）说起，接着却讲可分者（Theilbaren）的概念。对读 [AA IV 58](https://www.korpora.org/Kant/aa04/058.html) 至 [59](https://www.korpora.org/Kant/aa04/059.html) 及 [III 85](https://www.korpora.org/Kant/aa03/085.html) 至 [86](https://www.korpora.org/Kant/aa03/086.html)，前项也用了可分（theilbar）。

对金属通过物体这个中项取得谓词的例子，[第 68 项](../PhilosophyLean/KantCritiques.lean#L3541)用一个谓词贯穿。若把两种谓词分别记下来，金属都是物体、物体都可变、金属都可变，仍容许有金属不可分。[第 69 项](../PhilosophyLean/KantCritiques.lean#L3546)正是这一逻辑反例。它不提供关于实际金属的材料学结论。

## 比例给几项，能求第几项

[A179](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=211) 与 [B222](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=270) 在数学类比处印给两项而得第三项。[AA IV 123](https://www.korpora.org/Kant/aa04/123.html)、[III 160](https://www.korpora.org/Kant/aa03/160.html) 至 [161](https://www.korpora.org/Kant/aa03/161.html) 写给三项而得第四项。纸本读法若按连比例理解，中项复用。学院版读法允许两个中间位置不同。两处都要接着看哲学类比怎样以关系引导经验中的寻找。

|读法|交叉乘积|自然数解的条件|检验|
|---|---|---|---|
|两项求三|a × c = b × b|a 正且 b 为 a 的倍数时有唯一解。这里给充分条件|[第 160 项](../PhilosophyLean/KantCritiques.lean#L7333)|
|三项求四|a × d = b × c|a 正且 a 整除 b × c 时有唯一解|[补证 fourthTerm](checks/KrV.lean)|

这两式不直接用除法。若解释成相等比值，须逐一排除作为分母的零。即使在原式里，也不能把任意三项自然数都有自然数第四项当作已证。

## 一个短语会改变论证的方向

|纸面|读到的差别|所涉推理|
|---|---|---|
|[A131](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=163) 与 [B170](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=218)|两处均为 rein **oder** empirisch。[AA III 130](https://www.korpora.org/Kant/aa03/130.html) 同。转录第 4991 行为 und|[第 112 项](../PhilosophyLean/KantCritiques.lean#L5222) 所依的抽去内容涵盖纯的认识，也涵盖经验的认识|
|[A176](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=208) 与 [B218](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=266)|两印本在感觉作为感觉的给予处用 a priori。[AA IV 121](https://www.korpora.org/Kant/aa04/121.html) 和 [III 158](https://www.korpora.org/Kant/aa03/158.html) 用 a posteriori|[第 153 项](../PhilosophyLean/KantCritiques.lean#L5733) 只检验程度相同能否判定性质，不靠模型校定这个词|
|[A177](https://archive.org/download/00073694bsb/00073694bsb_text.pdf#page=209) 与 [B220](https://archive.org/download/10702868bsb/10702868bsb_text.pdf#page=268)|两处为 allgemeinen。[AA III 159](https://www.korpora.org/Kant/aa03/159.html) 同。转录第 6168 行作 angeben|[第 158 项](../PhilosophyLean/KantCritiques.lean#L7314) 涉及经验的时间规定在一般时间规定的规则之下|
|《判断力批判》[1790 年第 97 页](https://archive.org/download/00074320bsb/00074320bsb_text.pdf#page=163)|同段前文为理性法则，末句印 Ideen des **Verstandes**。[AA V 258 第 9 行](https://www.korpora.org/Kant/aa05/258.html) 为 Ideen der **Vernunft**|[第 613、614 项](../PhilosophyLean/KantCritiques.lean#L6897) 依上下文写理性要求。[补证 fixedCapacity](checks/KU.lean) 固定容量，检验承认这项法则对解释愉快有何影响。代码不能判定印本应否改字|

## 乐声传到邻人那里，段落在哪里

[1790 年第 218 页](https://archive.org/download/00074320bsb/00074320bsb_text.pdf#page=284) 至 [219 页](https://archive.org/download/00074320bsb/00074320bsb_text.pdf#page=285) 由不同艺术的比较转入无节号的 Anmerkung。邻居不得不停下思考那一段及注在 [AA V 330](https://www.korpora.org/Kant/aa05/330.html) 可查。故[第 663 项](../PhilosophyLean/KantCritiques.lean#L9113) 的邻人例请按 AA 查。初版第 219 页可定位后面的附注开头，学院版编为 §54。[第 664 项](../PhilosophyLean/KantCritiques.lean#L9144) 享受、痛苦、认可、不认可的四种搭配见 [AA V 331](https://www.korpora.org/Kant/aa05/331.html)。
