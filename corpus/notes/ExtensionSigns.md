# 卡尔纳普　把外延记号译回去

[《世界的逻辑构造》§§32–33](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=53>) · [体系中的位置](../systems/Carnap.md#两张铁路图) · [第 3210 条](entries/11-Carnap.md#3210)

## d 属于人的类

[第 44 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=55>)把「d ε me」写回「d ist ein Mensch」，也写回「d ist ein zweifüßiges Tier ohne Federn」。第二句说 d 是无羽的两足动物。转写这句话以前，卡尔纳普插了一句「so nehmen wir beispielshalber an」，表明他为举例作出假定。连同「x ist ein vernunftbegabtes Tier」，恰好同一批对象满足这三个命题函数。

[三种译文](checks/ExtensionSigns.lean#L114)据此把谓词直接用于 d。原文这里写出首尾两种，中间一种循同一规则补出。即使三者都恰好适用于同一批对象，首尾两个译出的[式子有别](checks/ExtensionSigns.lean#L129)。直到比较两句的真假，才用到同外延的假定。若以 me 为唯一的基本类记号，这两项假定也保证[每一种所列句式的三份译文同真](checks/ExtensionSigns.lean#L121)。

## 一般蕴涵的两端

[第 42–43 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=53>)先取两个命题函数。凡满足第一个的论元也满足第二个，就称前者一般地蕴涵后者。论元可以是单个对象，也可以是有序的二项、三项等。双向的一般蕴涵给出 *umfangsgleich*。卡尔纳普给这些命题函数配同一个外延记号，随即说这类记号「haben keine selbständige Bedeutung」。要用这些记号，得交代凡是打算采用的句式，怎样改写成不用它们的句子。

式子 a ⊂ b 把这个要求落实在[一般蕴涵](checks/ExtensionSigns.lean#L61)上。逐一考察论元，使我们可以[单独换去任一端](checks/ExtensionSigns.lean#L141)。还可以先写 [me ⊂ me](checks/ExtensionSigns.lean#L82)，左边还原成「有理性的动物」，右边还原成「无羽的两足动物」，就得到[凡有理性的动物都是无羽的两足动物](checks/ExtensionSigns.lean#L148)。这一步沿用第 44 页的假定，句子是这里依规则造的。若把 ⊂ 读成真包含，起首一步就会失效。

## 能使用的句式

[原式与译式](checks/ExtensionSigns.lean#L5)分开写。原式允许说某项属于某类，或一类包含在另一类中，进而说两句都成立，或否定一句。类可以取补、交和并。[翻译所得的式子](checks/ExtensionSigns.lean#L40)只留谓词应用、命题联结、对准许论元的一般蕴涵。解释 v 直接给出每个谓词在每项上的真假。没有一道手续要先求 me 单独指什么。

固定一张给各记号选取代表谓词的表，依表译完整句。换一张表，先逐层检查补、交和并，得到[同一项在两种译法中通过检验的条件相同](checks/ExtensionSigns.lean#L52)。再看原式是哪一类句子，包含句的前件和后件分别用这一步，便得到[整句同真](checks/ExtensionSigns.lean#L66)。反过来，若要求所列句式无一例外地同真，只须把「x 属于 a」逐项代入，便知[两张表在每个记号上都得给出同外延的谓词](checks/ExtensionSigns.lean#L77)。[第 3210 条](entries/11-Carnap.md#3210)只从映射值相同的输入取得一项不变性判准。此处又给出了怎样改写式子，哪些语法成分在改写中消失。

## 补类的范围

[§33 第 44 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=55>)把补类的成员限定为「die zulässigen, aber nicht befriedigenden Argumente」，即准许代入、却不满足该函数的论元。因而要先取准许代入的范围 X。对其中的 x，译出归属句，再否定它。若把 X 放回较大的域 U，对其中一项要先拿到它属于 X 的根据，才能用这句话。[不准代入的项](checks/ExtensionSigns.lean#L97)两边都进不去。对于准许的项，原类的检验成立或不成立，足以推出[原类与补类合起来恰是 X](checks/ExtensionSigns.lean#L91)。[第 3207 条](entries/11-Carnap.md#3207)用有值与无值记录准入，这里改在论元的类型上作同一限制。

## 肢体、细胞和原子

第 44 页结尾，卡尔纳普说一个整体同它的部分属于同一对象域，类相对于它的元素却是准对象。[§37 第 49 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=60>)把这种区分追到「相应」的关系上。一次分解所得的部分恰好是类的成员，便说这一个整体和这一个类相应。若两个整体都与该类相应，它们便各有一种分解，所得部分逐项相同。卡尔纳普在这里用到了由同样部分组成的两个对象相同，故[给定类至多对应一个整体](checks/ExtensionSigns.lean#L166)。到这里还没有理由说每个类都对应一个整体。

[第 50 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=61>)拿一只狗作例。同一只狗，可以把它的肢体看作部分，也可以取细胞或原子。由此得到三个类，各有别的成员。他又提到三类的基数不同。只取成员的差别就够了。若其中两类都和这只狗相同，便彼此相同，成员也就逐项相同。由此知[至多一类](checks/ExtensionSigns.lean#L190)能这样说，当然[不能三者皆然](checks/ExtensionSigns.lean#L198)。这里特意把类的表示和这只狗放到同一个域里，才有机会按他所作的假定检验同一性。

例子的末句又用了两次 *logisch gleichberechtigt*。分解的着眼点在逻辑上同等，借这些分解得到的类亦同等。若据「该类的成员就是这只狗的部分」判它与狗相同，这个理由适用于三者。把这项理由换到另两种分解上，才得到矛盾，因而[每一种分解都不能给出这样的同一性](checks/ExtensionSigns.lean#L208)。这里的 `alike` 只把这个判断的可转用性写成条件。

[一个有限检验](checks/ExtensionSigns.lean#L214)保留三个类的差别，让每个类只有一个不同的标记，再取第一个单元素类本身作为比较对象。此时可以单独挑出第一类，恰因另给了挑出它的根据。这个检验说明末句用了哪些理由。它没有把「逻辑上同等」一般地定义成三个类在任意判断中都可互换。
