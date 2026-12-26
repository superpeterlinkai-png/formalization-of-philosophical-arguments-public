# 麦克法兰　预言中的历史、身高的门槛与说话的人

## 预言重评时该查的历史

[《评估敏感性》第 226 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=240>)的分段式说，若评估处的历史严格少于使用处且都在原范围内，就取评估处的历史，其余情形取使用处的历史。这里沿用主库的 `horizons`，把使用集记为 U、评估集记为 A。

[comparable](checks/MacFarlaneStudy.lean#L12) 证明，书中的范围恰等于 U 与 A 的交集，当且仅当 A 包含在 U 内或 U 包含在 A 内。若 A 真包含于 U，两式都取 A。其余场合书中取 U，只有 U 的每个成员也在 A 内时交集才同样大。譬如两集合分别含甲乙、乙丙，虽都有乙，书中取甲乙，交集却只取乙。
[commonHistory](checks/MacFarlaneStudy.lean#L37) 再用[第 203–204 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=217>)的树形条件解释为什么前一例不会出现在共享历史的两个时刻。将历史记为按自然数时刻排的记录，重合到某时构成等价关系。若有一条历史贯穿两处，凡和它重合到较晚时刻的也重合到较早时刻，故两集可比。这补出逐项读本 `AtBoth` 取交集的根据。两个节点已经分处不同枝条时，仍用书中分段式。

## 理查德量出 193 厘米以后

[《词与计划》第 40–41 页](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=52>)的身高范围是 190 至 195，门槛范围是 185 至 195。书中第 67 页另给一组范围。这里按整数厘米验第一组，假定事前没有别的配对限制，按第 66 页式 (16) 把恰好达到门槛算作高。

[beforeMeasurement](checks/MacFarlaneStudy.lean#L61) 将「所有读法都真」写作给定身高不低于每一道原先容许的门槛。取最高门槛即可推出身高为 195。若改为保留合格的搭配，每个身高、每道门槛却都在某一对中出现。
[afterMeasurement](checks/MacFarlaneStudy.lean#L75)、[measured193](checks/MacFarlaneStudy.lean#L93) 给出后续检验。得知身高为 m 后，留下的门槛恰为 185 至 m。把此前还各自可能的选项任意配回去，只有 m 为 195 时才不多放入搭配。m 为 193 时会错放门槛 195。反过来先定门槛 194，则身高只剩 194 至 195。这个反向试算是由配对条件推出的。

## 两道门槛放在几份计划里

[第 69–71 页](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=81>)先区分两种选牙膏的态度，继而试把区别用于形容词。这里抽取两道门槛，暂把一份计划限于它在当前场合许可哪些门槛。

[permittedCuts](checks/MacFarlaneStudy.lean#L116) 比较尚可挑一份只许低门槛或一份只许高门槛的计划，与已经选定一份两条都许可的计划。逐一问哪道门槛曾获某份计划许可，答卷完全相同。追加「只许低门槛」的要求，前者尚有一份计划可以保留，后者一份也没有。
[levelOfChoice](checks/MacFarlaneStudy.lean#L134) 让身高达到低门槛而不到高门槛。按式 (22)，一份计划许可的所有门槛都达到才得肯定，全未达到才得否定。若各计划只留一条，每份都能肯定或否定，大家却既没共同肯定也没共同否定。若一份计划容许两条，连这一份内部也没有哪个方向通过。在书中举出的强克林尼方案下，「高或不高」这时也取中间值。程序只检查这个析取取真的条件，未把三值方案当成作者处理一切模糊性的前提。
[sixFeet](checks/MacFarlaneStudy.lean#L151) 检验[第 71 页注 24](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=83>)末行，和[讲座第 74 页注 20](<https://johnmacfarlane.net/woodbridge.pdf#page=74>)同文。试取门槛 73 英寸，六英尺即 72 英寸。所有保留计划都判不高，照印文作「计划把他算作高」就正好相反。这个数值是校读所取，未代作者确定应补哪一个英文词。

## 隔壁的声音

[第 132–133 页例 67](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=144>)把三个世界按隔壁说话人来区分。依注 64 固定人名，只改变「那位」的赋值。[nextRoom](checks/MacFarlaneStudy.lean#L170) 列出九种搭配的检验条件。句义许可嘉宝和安斯康姆两个赋值，每个都能和任何一个世界相配。理解指示意图以后，谈话者已只容许赋值与说话人相同的三对。接受原句再排掉考克斯这一对，留下嘉宝与嘉宝、安斯康姆与安斯康姆。这个顺序保留了听懂与赞同之间的一步。
