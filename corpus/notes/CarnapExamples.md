# 卡尔纳普　从物理条件到感觉、从测量到推论

## 颜色感觉与相应的物理条件

[〈空间的三维性与因果性〉第 126 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=22>)从某种感觉逆查物理条件，按物理决定律求出结果，最后再看结果配到哪一种感觉。相位或振动方向不同，仍可有同样的颜色感觉。一开始就得把各种可能的条件都列入考虑。

从条件到起始感觉记作 z，条件到结果记作 p，结果到感觉记作 r。感觉 a 能接上感觉 b，意即有物理条件 i，使 z(i) = a 且 r(p(i)) = b。这个存在式只限于有配属的物理项。[sensoryDetermination](checks/CarnapExamples.lean#L9)说明，每种 a 至多接上一种 b，恰好当 z(i) = z(j) 总能保证 r(p(i)) = r(p(j))。即使满足这一点，某些 a 也可能无项可配。

[第 128 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=24>)的反证只需代入后还有一种组合被排除。为说明[正文所述的配属关系](../systems/Carnap.md#三维空间与一阶决定关系)在这一步的作用，本篇另作了一个算例。[sameAssignment](checks/CarnapExamples.lean#L20)把物理条件和结果各记成两位数码，每位取零或一。配属时只读第一位，于是每种起始感觉各有两项物理条件。交换两位的物理运算一一可逆，代回感觉后却容许所有组合。只翻转首位的运算同样可逆，代回去却连结果感觉也能唯一决定。要用反证，还须从物理规律和配属的实际内容说明哪些组合会被排除。

## 质量与轻重

[〈理论概念的方法论性质〉第 48、51–52 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1956-4.pdf#page=11>)用可观察的轻重约束理论语言里的质量值。[massAndWeight](checks/CarnapExamples.lean#L45)的第一格记掂起来甲比乙重，第二格记甲的质量值更高。两件东西均能拿在手中。这里暂时只用从第一格到第二格的单向规则。

第二格为假同规则相容。加上它就能排除第一格为真，原来的规则单独做不到。再看第 52 页另议的要求。任取两项只涉及第二格、各自可满足的假设，都能把第一格填成假来满足这条规则。若想单凭这两项假设分别逼出相反的观察判断，同一个第一格便须使那判断既真又假。这一步对别的测量规则、更多物体组成的比较网络还未作检验。

## 把八十人算回来

[1947 年的芝加哥例](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1947-1.pdf#page=5>)设样本八十人中有六十人符合，给下一位的预测值为 0.73。[1952 年 §6](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-1.pdf#page=23>)把式 (6–3) 的适用范围限定在证据未提及的有限非空人群。将后一条件用到前例，得先把未调查的 N − 80 人与已知的八十人分别计算。

[chicagoEstimate](checks/CarnapExamples.lean#L62)取 N 大于八十。在共同分母 100N 下，全体估计的分子为 6000 + 73(N − 80)，也就是 73N + 160。它严格大于 73N，又严格小于 75N。因而合并估计在 0.73 与 0.75 之间。证明只复算这个差额。0.73 由例子给定，合并的读法来自两文对读。
