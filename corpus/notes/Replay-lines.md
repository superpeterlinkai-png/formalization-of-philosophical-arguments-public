# 1879 年本逐式读法

[读图、校记和复核范围](Replay.md) · [弗雷格](../systems/Frege.md) · [横排转写](lines-1879.tsv) · [原书用表](table-1879.tsv)

[1 条件的次序](#n1) · [28 否定与分情形推论](#n28) · [52 内容同一、取实例和概括](#n52) · [69 性质沿关系的遗传性](#n69) · [76 跟随的定义和归纳](#n76) · [89 延长与传递](#n89) · [99 把首项收入系列](#n99) · [115 单值与同一起点以后的两个成员](#n115)

式号跟从初版。箭头先读条件，黑体花字表示局部约束。H 是遗传，S(x,y) 读作 y 跟随 x，W(x,y) 把 x 自身也收入，U 是单值。每式后列出在原书中倒查可见的后续用途。

## 条件的次序

### n1

起点 · [初版 26 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=37) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6941) · [保留构式](Replay.lean#L98)

`(a → (b → a))`

已肯定 a，即使另加 b 作条件，a 仍成立。正文用三角形内角和及其中一个角举例。

重演 k　｜　后用 [3](#n3)、[5](#n5)、[11](#n11)、[24](#n24)、[26](#n26)、[27](#n27)、[36](#n36)

### n2

起点 · [初版 26 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=37) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6942) · [保留构式](Replay.lean#L99)

`((c → (b → a)) → ((c → b) → (c → a)))`

已有 c、b 联合担保 a，若单凭 c 又足以得 b，便能只凭 c 得 a。第 27–29 页逐层排除反例。

重演 s　｜　后用 [3](#n3)、[4](#n4)、[39](#n39)、[73](#n73)、[79](#n79)

### n3

推得 · [初版 29 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=40) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6943) · [保留构式](Replay.lean#L100)

`((b → a) → ((c → (b → a)) → ((c → b) → (c → a))))`

在整条 2 的外面添上「b 则 a」作条件。这里保留 2 的全部前件，稍后才能分离。

重演 mp([1](#n1),[2](#n2))　｜　后用 [4](#n4)

### n4

推得 · [初版 31 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=42) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6944) · [保留构式](Replay.lean#L101)

`(((b → a) → (c → (b → a))) → ((b → a) → ((c → b) → (c → a))))`

用 2 整理 3。若 b 足保 a，外添 c 仍然足保，再有 c 足保 b，便可收束到 c 足保 a。

重演 mp([2](#n2),[3](#n3))　｜　后用 [5](#n5)

### n5

推得 · [初版 32 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=43) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6945) · [保留构式](Replay.lean#L102)

`((b → a) → ((c → b) → (c → a)))`

用 1 满足上式末端的整条分枝。书举按键、通电、铁块磁化为例，只有放入相应情境才有因果读法。

重演 mp([4](#n4),[1](#n1))　｜　后用 [6](#n6)、[7](#n7)、[9](#n9)、[12](#n12)、[14](#n14)、[16](#n16)、[18](#n18)、[22](#n22)、[25](#n25)、[29](#n29)、[34](#n34)、[45](#n45)、[80](#n80)、[90](#n90)

### n6

推得 · [初版 33 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=44) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6946) · [保留构式](Replay.lean#L103)

`((c → (b → a)) → (c → ((d → b) → (d → a))))`

两次用 5，把「给定 c 后从 b 得 a」接到「从 d 得 b」上，保留 c 这个条件。

重演 mp([5](#n5),[5](#n5))　｜　后用 [7](#n7)

### n7

推得 · [初版 34 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=45) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6947) · [保留构式](Replay.lean#L104)

`((b → a) → ((d → (c → b)) → (d → (c → a))))`

由 b 推 a 的联系可续在 d、c 两条件之后。抽气机例中活塞行程与阀门位置都得保留。

重演 mp([6](#n6),[5](#n5))　｜　后用 [32](#n32)、[67](#n67)、[94](#n94)、[107](#n107)、[113](#n113)

### n8

起点 · [初版 35 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=46) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6948) · [保留构式](Replay.lean#L105)

`((d → (b → a)) → (b → (d → a)))`

d、b 作为同一个后件 a 的两个条件可以交换，给出一种由全句到全句的推理。

重演 exchange　｜　后用 [9](#n9)、[10](#n10)、[12](#n12)、[17](#n17)、[26](#n26)、[38](#n38)、[53](#n53)、[62](#n62)、[66](#n66)、[74](#n74)、[84](#n84)、[96](#n96)

### n9

推得 · [初版 35 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=46) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6949) · [保留构式](Replay.lean#L106)

`((c → b) → ((b → a) → (c → a)))`

先交给推理的是由 c 到 b 的一句。与 5 相比，两条条件句调换了位置。

重演 mp([8](#n8),[5](#n5))　｜　后用 [10](#n10)、[11](#n11)、[19](#n19)、[21](#n21)、[37](#n37)、[56](#n56)、[61](#n61)、[117](#n117)、[130](#n130)、[132](#n132)

### n10

推得 · [初版 36 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=47) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6950) · [保留构式](Replay.lean#L107)

`(((e → (d → b)) → a) → ((d → (e → b)) → a))`

若「给 e、d 得 b」足以推出 a，把 e、d 对调后也可作同一推理的根据。交换发生在条件之内。

重演 mp([9](#n9),[8](#n8))　｜　后用 [30](#n30)

### n11

推得 · [初版 36 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=47) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6951) · [保留构式](Replay.lean#L108)

`(((c → b) → a) → (b → a))`

只要「c 则 b」足以得到 a，直接给出 b 也够，因为可以对 b 加条件 c。

重演 mp([9](#n9),[1](#n1))　｜　后用 [112](#n112)

### n12

推得 · [初版 37 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=48) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6952) · [保留构式](Replay.lean#L109)

`((d → (c → (b → a))) → (d → (b → (c → a))))`

留最外层 d 不动，把其余两项由 c、b 调成 b、c。下文 60 借此换一个全称式实例中的两项。

重演 mp([5](#n5),[8](#n8))　｜　后用 [13](#n13)、[15](#n15)、[16](#n16)、[24](#n24)、[35](#n35)、[49](#n49)、[60](#n60)、[85](#n85)、[127](#n127)

### n13

推得 · [初版 37 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=48) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6953) · [保留构式](Replay.lean#L110)

`((d → (c → (b → a))) → (b → (d → (c → a))))`

两次取用同一个第 12 式，把最近于结论的 b 移到三项之首，d、c 相对次序保留。

重演 mp([12](#n12),[12](#n12))　｜　后用 [14](#n14)

### n14

推得 · [初版 37 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=48) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6954) · [保留构式](Replay.lean#L111)

`((e → (d → (c → (b → a)))) → (e → (b → (d → (c → a)))))`

在 13 两侧都保留 e，使 b 位于 e 之后、d 之前。

重演 mp([5](#n5),[13](#n13))　｜　后用 [15](#n15)

### n15

推得 · [初版 38 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=49) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6955) · [保留构式](Replay.lean#L112)

`((e → (d → (c → (b → a)))) → (b → (e → (d → (c → a)))))`

从 e、d、c、b 移成 b、e、d、c，88 用来先取一条直接关系。

重演 mp([12](#n12),[14](#n14))　｜　后用 [88](#n88)

### n16

推得 · [初版 38 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=49) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6956) · [保留构式](Replay.lean#L113)

`((e → (d → (c → (b → a)))) → (e → (d → (b → (c → a)))))`

只交换临近结论的 c、b，留下 e 和 d。给 12 多保留一重条件即可做到。

重演 mp([5](#n5),[12](#n12))　｜　后用 [17](#n17)、[18](#n18)、[22](#n22)

### n17

推得 · [初版 39 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=50) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6957) · [保留构式](Replay.lean#L114)

`((d → (c → (b → a))) → (c → (b → (d → a))))`

把原来居首的 d 移到最后。第 78 式据此把跟随关系放到继承性和第一步之后。

重演 mp([16](#n16),[8](#n8))　｜　后用 [50](#n50)、[78](#n78)

### n18

推得 · [初版 39 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=50) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6958) · [保留构式](Replay.lean#L115)

`((c → (b → a)) → ((d → c) → (b → (d → a))))`

若 d 足保 c，原来 c、b 得 a 的推理可按 b、d 的次序使用。

重演 mp([16](#n16),[5](#n5))　｜　后用 [19](#n19)、[20](#n20)、[23](#n23)、[51](#n51)、[64](#n64)、[82](#n82)

### n19

推得 · [初版 39 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=50) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6959) · [保留构式](Replay.lean#L116)

`((d → (c → b)) → ((b → a) → (d → (c → a))))`

先取 d、c 得 b，再续 b 得 a。与 7 取同样两句作根据，交给推理的次序不同。

重演 mp([18](#n18),[9](#n9))　｜　后用 [20](#n20)、[21](#n21)、[71](#n71)、[86](#n86)、[103](#n103)、[119](#n119)、[123](#n123)

### n20

推得 · [初版 40 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=51) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6960) · [保留构式](Replay.lean#L117)

`((e → (d → (c → b))) → ((b → a) → (e → (d → (c → a)))))`

连续保留 e、d、c 三项，把最后所得 b 换成由 b 推得的 a。

重演 mp([18](#n18),[19](#n19))　｜　后用 [121](#n121)、[125](#n125)

### n21

推得 · [初版 40 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=51) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6961) · [保留构式](Replay.lean#L118)

`(((d → b) → a) → ((d → c) → ((c → b) → a)))`

当整个「d 则 b」是取得 a 的条件，可以把这一条件拆成 d 到 c、c 到 b 两段。

重演 mp([19](#n19),[9](#n9))　｜　后用 [44](#n44)、[47](#n47)

### n22

推得 · [初版 41 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=52) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6962) · [保留构式](Replay.lean#L119)

`((f → (e → (d → (c → (b → a))))) → (f → (e → (d → (b → (c → a))))))`

保持 f、e、d，交换 c、b。下一步这些字母有的要用整条条件句来填。

重演 mp([5](#n5),[16](#n16))　｜　后用 [23](#n23)

### n23

推得 · [初版 42 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=53) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6963) · [保留构式](Replay.lean#L120)

`((d → (c → (b → a))) → ((e → d) → (c → (b → (e → a)))))`

先给 e 蕴涵 d，把原推理中最外的 d 换成最内的 e，c、b 仍依次给出。

重演 mp([22](#n22),[18](#n18))　｜　后用 [48](#n48)

### n24

推得 · [初版 42 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=53) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6964) · [保留构式](Replay.lean#L121)

`((c → a) → (c → (b → a)))`

已能从 c 得 a，还可以在 c 后插入 b。给概括准备一处稍后要用的条件位置。

重演 mp([12](#n12),[1](#n1))　｜　后用 [25](#n25)、[63](#n63)

### n25

推得 · [初版 42 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=53) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6965) · [保留构式](Replay.lean#L122)

`((d → (c → a)) → (d → (c → (b → a))))`

在 d、c 后添 b，保留原来的 a。第 111 式添入的正是一个否定判断。

重演 mp([5](#n5),[24](#n24))　｜　后用 [111](#n111)

### n26

推得 · [初版 42 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=53) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6966) · [保留构式](Replay.lean#L123)

`(b → (a → a))`

只要给 a 就可得 a，前面还带着一个 b。此处尚未撤掉 b。

重演 mp([8](#n8),[1](#n1))　｜　后用 [27](#n27)

### n27

推得 · [初版 43 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=54) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6967) · [保留构式](Replay.lean#L124)

`(a → a)`

把 26 的 b 换成已得的 1，再分离。原书 1 中还有 b，分离后不留在结论中。

重演 mp([26](#n26),[1](#n1))　｜　后用 [42](#n42)

## 否定与分情形推论

### n28

起点 · [初版 43 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=54) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6971) · [保留构式](Replay.lean#L130)

`((b → a) → (¬a → ¬b))`

若从 b 得 a，由否定 a 可否定 b。人的存活和呼吸给出这个推论的材料。

重演 contra　｜　后用 [29](#n29)、[33](#n33)

### n29

推得 · [初版 43 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=54) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6972) · [保留构式](Replay.lean#L131)

`((c → (b → a)) → (c → (¬a → ¬b)))`

留住 c，否定合成推理的结论 a 后就排除 b。详解接在第 44 页开头。

重演 mp([5](#n5),[28](#n28))　｜　后用 [30](#n30)

### n30

推得 · [初版 44 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=55) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6973) · [保留构式](Replay.lean#L132)

`((b → (c → a)) → (c → (¬a → ¬b)))`

改动原推理的两条件次序，从 b、c 足以得 a 和肯定 c、否定 a 推出否定 b。

重演 mp([10](#n10),[29](#n29))　｜　后用 [59](#n59)

### n31

起点 · [初版 44 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=55) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6974) · [保留构式](Replay.lean#L133)

`(¬¬a → a)`

双重否定消去列为独立起点。由肯定到两重否定在 41 另列。

重演 remove　｜　后用 [32](#n32)

### n32

推得 · [初版 44 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=55) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6975) · [保留构式](Replay.lean#L134)

`(((¬b → a) → (¬a → ¬¬b)) → ((¬b → a) → (¬a → b)))`

印本前两项是「非 b 则 a」与「非 a」。把它们填回 Lean 保留的两个空位，31 消去的是最里层 b 的两重否定。

重演 mp([7](#n7),[31](#n31))　｜　后用 [33](#n33)

### n33

推得 · [初版 44 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=55) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6976) · [保留构式](Replay.lean#L135)

`((¬b → a) → (¬a → b))`

以 28 满足 32 所等候的条件。原书把结果读成 a 或 b 发生便有 b 或 a 发生。

重演 mp([32](#n32),[28](#n28))　｜　后用 [34](#n34)、[46](#n46)

### n34

推得 · [初版 45 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=56) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6977) · [保留构式](Replay.lean#L136)

`((c → (¬b → a)) → (c → (¬a → b)))`

设 c 发生且无阻碍 b 就足以使 a 发生。有 c 而无 a，于是可推知阻碍 b 存在。

重演 mp([5](#n5),[33](#n33))　｜　后用 [35](#n35)、[36](#n36)

### n35

推得 · [初版 45 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=56) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6978) · [保留构式](Replay.lean#L137)

`((c → (¬b → a)) → (¬a → (c → b)))`

34 的后半改成先否定 a 再取 c，为 40 留好次序。

重演 mp([12](#n12),[34](#n34))　｜　后用 [40](#n40)

### n36

推得 · [初版 45 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=56) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6979) · [保留构式](Replay.lean#L138)

`(a → (¬a → b))`

肯定 a 再假定它的否定，任何 b 都可推出。第 46 页还读成 a 发生就有 a 或 b。

重演 mp([34](#n34),[1](#n1))　｜　后用 [37](#n37)、[38](#n38)、[83](#n83)

### n37

推得 · [初版 46 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=57) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6980) · [保留构式](Replay.lean#L139)

`(((¬c → b) → a) → (c → a))`

由「b 或 c」足以得 a，可知仅凭 c 也够。乘积例中任取第二因子为零。

重演 mp([9](#n9),[36](#n36))　｜　后用 [106](#n106)

### n38

推得 · [初版 46 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=57) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6981) · [保留构式](Replay.lean#L140)

`(¬a → (a → b))`

先否定 a 再肯定 a 仍得任意 b。这里倒换顺序是为使同一前件能在 2 中两次出现。

重演 mp([8](#n8),[36](#n36))　｜　后用 [39](#n39)

### n39

推得 · [初版 46 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=57) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6982) · [保留构式](Replay.lean#L141)

`((¬a → a) → (¬a → b))`

假定非 a 足以得 a，若再有非 a，就可以借 38 推出任意 b。

重演 mp([2](#n2),[38](#n38))　｜　后用 [40](#n40)

### n40

推得 · [初版 46 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=57) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6983) · [保留构式](Replay.lean#L142)

`(¬b → ((¬a → a) → a))`

用 35 转换 39，把「非 b」放在最外。它留给 42 满足。

重演 mp([35](#n35),[39](#n39))　｜　后用 [43](#n43)

### n41

起点 · [初版 47 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6984) · [保留构式](Replay.lean#L143)

`(a → ¬¬a)`

肯定 a，就否定它的否定。方向与 31 分开提出。

重演 put　｜　后用 [42](#n42)

### n42

推得 · [初版 47 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6985) · [保留构式](Replay.lean#L144)

`¬¬(a → a)`

给 27 的整个条件句加两重否定。两个否定记号都管到 a 的两次出现。

重演 mp([41](#n41),[27](#n27))　｜　后用 [43](#n43)

### n43

推得 · [初版 47 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6986) · [保留构式](Replay.lean#L145)

`((¬a → a) → a)`

若只剩 a 或 a 这两个选择，可直接得 a。代入 40 时，b 取第 27 式的否定。

重演 mp([40](#n40),[42](#n42))　｜　后用 [44](#n44)

### n44

推得 · [初版 47 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6987) · [保留构式](Replay.lean#L146)

`((¬a → c) → ((c → a) → a))`

从否定 a 可得 c，从 c 又可得 a。借 21 把这一段接入 43。

重演 mp([21](#n21),[43](#n43))　｜　后用 [45](#n45)

### n45

推得 · [初版 47 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=58) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6988) · [保留构式](Replay.lean#L147)

`(((¬c → a) → (¬a → c)) → ((¬c → a) → ((c → a) → a)))`

复合条件取「非 c 则 a」。如果由它又可推出「非 a 则 c」，结合「c 则 a」就得到 a。

重演 mp([5](#n5),[44](#n44))　｜　后用 [46](#n46)

### n46

推得 · [初版 48 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=59) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6989) · [保留构式](Replay.lean#L148)

`((¬c → a) → ((c → a) → a))`

c 成立与否定 c 各能推出 a，故得 a。前页末的双冒号把 33 交给 45。

重演 mp([45](#n45),[33](#n33))　｜　后用 [47](#n47)

### n47

推得 · [初版 48 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=59) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6990) · [保留构式](Replay.lean#L149)

`((¬c → b) → ((b → a) → ((c → a) → a)))`

有 b 或 c，两项都足以得 a。作者说更多情形可先分出一个，再把余下的合在一起继续分。

重演 mp([21](#n21),[46](#n46))　｜　后用 [48](#n48)、[49](#n49)

### n48

推得 · [初版 49 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=60) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6991) · [保留构式](Replay.lean#L150)

`((d → (¬c → b)) → ((b → a) → ((c → a) → (d → a))))`

只在 d 下得到 b 或 c，分两路走完仍须保留 d。第 101 式用它区分跟随与同一。

重演 mp([23](#n23),[47](#n47))　｜　后用 [101](#n101)

### n49

推得 · [初版 49 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=60) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6992) · [保留构式](Replay.lean#L151)

`((¬c → b) → ((c → a) → ((b → a) → a)))`

把 47 中 c、b 各自足以得 a 的两句调序，保留析取的读法。

重演 mp([12](#n12),[47](#n47))　｜　后用 [50](#n50)

### n50

推得 · [初版 49 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=60) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6993) · [保留构式](Replay.lean#L152)

`((c → a) → ((b → a) → ((¬c → b) → a)))`

先给两种情形各自的推论，最后用「非 c 则 b」合起来。

重演 mp([17](#n17),[49](#n49))　｜　后用 [51](#n51)

### n51

推得 · [初版 50 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L6994) · [保留构式](Replay.lean#L153)

`((d → (c → a)) → ((b → a) → (d → ((¬c → b) → a))))`

第一支从 c 得 a 还需 d，第二支由 b 得 a。第 128 式把这里的 d 取作关于关系的条件。

重演 mp([18](#n18),[50](#n50))　｜　后用 [128](#n128)

## 内容同一、取实例和概括

### n52

起点 · [初版 50 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7000) · [保留构式](Replay.lean#L158)

`(c=d → (f(c) → f(d)))`

由 c 与 d 内容相同，给出 f(c) 即得 f(d)。正文特许 c 在别处继续出现，变量位置由函数划定。

重演 replace　｜　后用 [53](#n53)、[57](#n57)、[75](#n75)、[89](#n89)、[105](#n105)

### n53

推得 · [初版 50 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7001) · [保留构式](Replay.lean#L159)

`(f(c) → (c=d → f(d)))`

调成先给 f(c) 再用同一。下一步据此可拿已经肯定的自同一作小前提。

重演 mp([8](#n8),[52](#n52))　｜　后用 [55](#n55)、[92](#n92)

### n54

起点 · [初版 50 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7002) · [保留构式](Replay.lean#L160)

`c=c`

单列自同一。此处选项的位置，涉及两个完整可判断内容的地方另取内容类型。

重演 refl　｜　后用 [55](#n55)

### n55

推得 · [初版 50 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7003) · [保留构式](Replay.lean#L161)

`(c=d → d=c)`

用 53 对「与 c 同一」这项性质作代入，只改第一个位置，得对称性。

重演 mp([53](#n53),[54](#n54))　｜　后用 [56](#n56)、[104](#n104)

### n56

推得 · [初版 50 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=61) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7004) · [保留构式](Replay.lean#L162)

`((d=c → (f(d) → f(c))) → (c=d → (f(d) → f(c))))`

用 55 接上一条 d 换成 c 的规则，只待 52 的换字实例来满足条件。

重演 mp([9](#n9),[55](#n55))　｜　后用 [57](#n57)

### n57

推得 · [初版 51 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=62) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7006) · [保留构式](Replay.lean#L164)

`(c=d → (f(d) → f(c)))`

仍从 c 与 d 同一出发，给 f(d) 即可回到 f(c)。推导跨了 50、51 两页。

重演 mp([56](#n56),[52](#n52))　｜　后用 [68](#n68)、[100](#n100)

### n58

起点 · [初版 51 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=62) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7007) · [保留构式](Replay.lean#L169)

`((∀𝔞 f(𝔞)) → f(c))`

由普遍断定取一个实例。括在凹口内的德文字母只占 f 的自变量位置。

重演 instanceOf　｜　后用 [59](#n59)、[60](#n60)、[61](#n61)、[62](#n62)、[67](#n67)、[72](#n72)、[118](#n118)、[120](#n120)

### n59

推得 · [初版 51 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=62) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7008) · [保留构式](Replay.lean#L170)

`(g(b) → (¬f(b) → ¬(∀𝔞 (g(𝔞) → f(𝔞)))))`

鸵鸟 b 是鸟且不能飞，可以否定「凡鸟能飞」。最外面的否定只否定全称句。

重演 mp([30](#n30),[58](#n58))　｜　后用 书末用表中无后用

### n60

推得 · [初版 52 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=63) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7010) · [保留构式](Replay.lean#L172)

`((∀𝔞 (h(𝔞) → (g(𝔞) → f(𝔞)))) → (g(b) → (h(b) → f(b))))`

全称句内先 h 后 g，取 b 以后先 g(b) 后 h(b)。第 93 式还要把同一做法用于性质。

重演 mp([12](#n12),[58](#n58))　｜　后用 [93](#n93)

### n61

推得 · [初版 52 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=63) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7012) · [保留构式](Replay.lean#L174)

`((f(c) → a) → ((∀𝔞 f(𝔞)) → a))`

若由 f(c) 得 a，给出凡物皆 f 便足够。两个字体的 a 各有职务，拉丁 a 是整句。

重演 mp([9](#n9),[58](#n58))　｜　后用 [65](#n65)

### n62

推得 · [初版 52 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=63) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7013) · [保留构式](Replay.lean#L175)

`(g(x) → ((∀𝔞 (g(𝔞) → f(𝔞))) → f(x)))`

给定 g(x) 后，用任一 g 都是 f 即得 f(x)。原书把它同有单称小前提的 Barbara 相联。

重演 mp([8](#n8),[58](#n58))　｜　后用 [63](#n63)、[64](#n64)

### n63

推得 · [初版 52 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=63) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7015) · [保留构式](Replay.lean#L177)

`(g(x) → (m → ((∀𝔞 (g(𝔞) → f(𝔞))) → f(x))))`

从 g(x) 出发，即使添 m 也能用全称句得 f(x)。91 把 m 取作继承性。

重演 mp([24](#n24),[62](#n62))　｜　后用 [91](#n91)

### n64

推得 · [初版 53 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=64) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7016) · [保留构式](Replay.lean#L178)

`((h(y) → g(x)) → ((∀𝔞 (g(𝔞) → f(𝔞))) → (h(y) → f(x))))`

从 h(y) 能到 g(x)，便可借全称句把这段接到 f(x)。此时允许 x、y 各异。

重演 mp([18](#n18),[62](#n62))　｜　后用 [65](#n65)

### n65

推得 · [初版 53 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=64) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7017) · [保留构式](Replay.lean#L179)

`((∀𝔞 (h(𝔞) → g(𝔞))) → ((∀𝔞 (g(𝔞) → f(𝔞))) → (h(x) → f(x))))`

先在 64 中取 y 为 x，再把小前提普遍化。两处德文 a 各有独立辖域，原书明说一处可改用别字。

重演 mp([61](#n61),[64](#n64))　｜　后用 [66](#n66)

### n66

推得 · [初版 54 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=65) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7019) · [保留构式](Replay.lean#L181)

`((∀𝔞 (g(𝔞) → f(𝔞))) → ((∀𝔞 (h(𝔞) → g(𝔞))) → (∀𝔞 (h(𝔞) → f(𝔞)))))`

印本第 54 页由式 8 调换前提，结论仍用拉丁字母 x。重演利用两前提均不含 x，按 §11 先在式 65 的后件补一次概括，再调序，得到凡 h 都是 f。

重演 mp([8](#n8),g₂([65](#n65)))　｜　后用 书末用表中无后用

### n67

推得 · [初版 54 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=65) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7021) · [保留构式](Replay.lean#L183)

`((((∀𝔞 f(𝔞)) ≡ b) → (b → (∀𝔞 f(𝔞)))) → (((∀𝔞 f(𝔞)) ≡ b) → (b → f(c))))`

印本把「全称 f 与 b 内容同一」代入第一位置，若据此及 b 得到全称 f，便也得到 f(c)。

重演 mp([7](#n7),[58](#n58))　｜　后用 [68](#n68)

### n68

推得 · [初版 54 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=65) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7022) · [保留构式](Replay.lean#L184)

`(((∀𝔞 f(𝔞)) ≡ b) → (b → f(c)))`

对 57 取恒等的内容位置，由 b 换回全称式，再取 c。三次在后文从新定义拆出实例。

重演 mp([67](#n67),[57](#n57))　｜　后用 [70](#n70)、[77](#n77)、[116](#n116)

## 性质沿关系的遗传性

### n69

规定缩写 · [初版 55 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=66) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7032) · [保留构式](Replay.lean#L197)

`((∀𝔡 (F(𝔡) → (∀𝔞 (f(𝔡,𝔞) → F(𝔞))))) ≡ H(F))`

规定缩写。若任一个 d 有 F，d 的每个直接结果也有 F，就说 F 在 f 系列中遗传。第 56 页交代规定和规定后重用的区别。

重演 [54](#n54)　｜　后用 [70](#n70)、[75](#n75)

### n70

推得 · [初版 58 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=69) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7033) · [保留构式](Replay.lean#L198)

`(H(F) → (F(x) → (∀𝔞 (f(x,𝔞) → F(𝔞)))))`

以 x 代外层的 d。从遗传及 x 有 F，推出 x 的所有直接结果都有 F。

重演 mp([68](#n68),[69](#n69))　｜　后用 [71](#n71)

### n71

推得 · [初版 59 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=70) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7035) · [保留构式](Replay.lean#L200)

`(((∀𝔞 (f(x,𝔞) → F(𝔞))) → (f(x,y) → F(y))) → (H(F) → (F(x) → (f(x,y) → F(y)))))`

把从「所有直接结果」到「特定 y」所需的实例规则先留作条件。

重演 mp([19](#n19),[70](#n70))　｜　后用 [72](#n72)

### n72

推得 · [初版 59 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=70) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7037) · [保留构式](Replay.lean#L202)

`(H(F) → (F(x) → (f(x,y) → F(y))))`

58 补上这条规则。f 把 x 联系到 y 时，遗传和 F(x) 足以得 F(y)。

重演 mp([71](#n71),[58](#n58))　｜　后用 [73](#n73)、[74](#n74)

### n73

推得 · [初版 59 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=70) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7039) · [保留构式](Replay.lean#L204)

`((H(F) → F(x)) → (H(F) → (f(x,y) → F(y))))`

若给定继承性就能推出 F(x)，仍须实际给出继承性，才能把 F 传向 y。86 取 x、y 为 y、z。

重演 mp([2](#n2),[72](#n72))　｜　后用 [87](#n87)

### n74

推得 · [初版 60 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=71) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7040) · [保留构式](Replay.lean#L205)

`(F(x) → (H(F) → (f(x,y) → F(y))))`

最先把 F(x) 给出。固定它和继承性，y 便只出现在从直接关系到 F(y) 的一段。

重演 mp([8](#n8),[72](#n72))　｜　后用 [81](#n81)

### n75

推得 · [初版 60 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=71) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7041) · [保留构式](Replay.lean#L206)

`((∀𝔡 (F(𝔡) → (∀𝔞 (f(𝔡,𝔞) → F(𝔞))))) → H(F))`

由展开式收回继承性记号。照同页上栏 69 及左侧代入表读 d、a。印本结果下枝作 a、d，详见校记。

重演 mp([52](#n52),[69](#n69))　｜　后用 [97](#n97)、[109](#n109)、[131](#n131)

## 跟随的定义和归纳

### n76

规定缩写 · [初版 60 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=71) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7043) · [保留构式](Replay.lean#L208)

`((∀𝔉 (H(𝔉) → ((∀𝔞 (f(x,𝔞) → 𝔉(𝔞))) → 𝔉(y)))) ≡ S(x,y))`

若对每种能遗传且已遍及 x 的直接结果的性质，y 都有它，就说 y 在 f 系列中跟随 x。第 62 页脚注列出分枝、合流和回环。

重演 [54](#n54)　｜　后用 [77](#n77)、[89](#n89)

### n77

推得 · [初版 62 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=73) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7044) · [保留构式](Replay.lean#L209)

`(S(x,y) → (H(F) → ((∀𝔞 (f(x,𝔞) → F(𝔞))) → F(y))))`

在 76 所管的性质中取任意给定的 F，跟随、遗传、第一步三项齐备就有 F(y)。

重演 mp([68](#n68),[76](#n76))　｜　后用 [78](#n78)、[85](#n85)

### n78

推得 · [初版 63 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=74) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7046) · [保留构式](Replay.lean#L211)

`(H(F) → ((∀𝔞 (f(x,𝔞) → F(𝔞))) → (S(x,y) → F(y))))`

把遗传移到外层。第 110 式借此直接代入一项已知会遗传的性质。

重演 mp([17](#n17),[77](#n77))　｜　后用 [79](#n79)、[110](#n110)

### n79

推得 · [初版 63 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=74) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7047) · [保留构式](Replay.lean#L212)

`((H(F) → (∀𝔞 (f(x,𝔞) → F(𝔞)))) → (H(F) → (S(x,y) → F(y))))`

若遗传就能保证 x 的每个直接结果有 F，可在给定遗传后从跟随推出 F(y)。左侧代入表有异文。

重演 mp([2](#n2),[78](#n78))　｜　后用 [80](#n80)

### n80

推得 · [初版 63 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=74) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7048) · [保留构式](Replay.lean#L213)

`((F(x) → (H(F) → (∀𝔞 (f(x,𝔞) → F(𝔞))))) → (F(x) → (H(F) → (S(x,y) → F(y)))))`

先留出从 F(x)、继承性取得第一层的推理，让后半以 F(x) 起步。

重演 mp([5](#n5),[79](#n79))　｜　后用 [81](#n81)

### n81

推得 · [初版 63 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=74) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7050) · [保留构式](Replay.lean#L215)

`(F(x) → (H(F) → (S(x,y) → F(y))))`

74 概括后填入 80。64 页豆堆例指出逐次少一豆时「还是一堆」有些地方无从判断，继承条件有待说明。

重演 mp([80](#n80),g₂([74](#n74)))　｜　后用 [82](#n82)、[84](#n84)

### n82

推得 · [初版 64 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=75) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7052) · [保留构式](Replay.lean#L217)

`((a → F(x)) → (H(F) → (a → (S(x,y) → F(y)))))`

把起点条件 F(x) 追溯到可推出它的另一句 a。下一步会取复合性质。

重演 mp([18](#n18),[81](#n81))　｜　后用 [83](#n83)

### n83

推得 · [初版 65 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=76) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7053) · [保留构式](Replay.lean#L218)

`(H(λt.(¬h(t) → g(t))) → (h(x) → (S(x,y) → (¬h(y) → g(y)))))`

遗传的是「若无 h 则有 g」这整条性质。由 h(x)、跟随及非 h(y)，可得 g(y)。末式正要用这点。

重演 mp([82](#n82),[36](#n36))　｜　后用 [133](#n133)

### n84

推得 · [初版 65 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=76) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7055) · [保留构式](Replay.lean#L220)

`(H(F) → (F(x) → (S(x,y) → F(y))))`

将遗传放到 F(x) 之前。98 所需的第一项便可用 97 直接满足。

重演 mp([8](#n8),[81](#n81))　｜　后用 [98](#n98)

### n85

推得 · [初版 66 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=77) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7059) · [保留构式](Replay.lean#L223)

`(S(x,y) → ((∀𝔞 (f(x,𝔞) → F(𝔞))) → (H(F) → F(y))))`

保留跟随在前，把第一层置于遗传之前。给 86 准备「遗传则 F(y)」这整句话。

重演 mp([12](#n12),[77](#n77))　｜　后用 [86](#n86)

### n86

推得 · [初版 66 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=77) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7060) · [保留构式](Replay.lean#L224)

`(((H(F) → F(y)) → (H(F) → (f(y,z) → F(z)))) → (S(x,y) → ((∀𝔞 (f(x,𝔞) → F(𝔞))) → (H(F) → (f(y,z) → F(z))))))`

把 73 的 y、z 实例放在条件上，得到从 x 的第一层越过 y 去到 z 的办法。

重演 mp([19](#n19),[85](#n85))　｜　后用 [87](#n87)

### n87

推得 · [初版 66 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=77) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7062) · [保留构式](Replay.lean#L226)

`(S(x,y) → ((∀𝔞 (f(x,𝔞) → F(𝔞))) → (H(F) → (f(y,z) → F(z)))))`

第 67 页把推理拆成五项。先用跟随和两项性质条件得 F(y)，再沿 f(y,z) 走一步。

重演 mp([86](#n86),[73](#n73))　｜　后用 [88](#n88)

### n88

推得 · [初版 67 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=78) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7063) · [保留构式](Replay.lean#L227)

`(f(y,z) → (S(x,y) → ((∀𝔞 (f(x,𝔞) → F(𝔞))) → (H(F) → F(z)))))`

先固定 y 与 z 的直接关系、x 与 y 的跟随。余下部分可对 F 概括。

重演 mp([15](#n15),[87](#n87))　｜　后用 [95](#n95)

## 延长与传递

### n89

推得 · [初版 68 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=79) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7064) · [保留构式](Replay.lean#L228)

`((∀𝔉 (H(𝔉) → ((∀𝔞 (f(x,𝔞) → 𝔉(𝔞))) → 𝔉(y)))) → S(x,y))`

从 76 的完整展开式回到跟随。52 在这里取内容同一，恰好替换整句。

重演 mp([52](#n52),[76](#n76))　｜　后用 [90](#n90)

### n90

推得 · [初版 68 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=79) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7066) · [保留构式](Replay.lean#L230)

`((c → (∀𝔉 (H(𝔉) → ((∀𝔞 (f(x,𝔞) → 𝔉(𝔞))) → 𝔉(y))))) → (c → S(x,y)))`

任何条件 c 若已保证那句遍及一切性质的判断，也就保证跟随。91 和 93 给 c 不同内容。

重演 mp([5](#n5),[89](#n89))　｜　后用 [91](#n91)、[93](#n93)

### n91

推得 · [初版 68 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=79) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7067) · [保留构式](Replay.lean#L231)

`(f(x,y) → S(x,y))`

每一个直接结果都跟随其起点。证明借 63 插入继承性，眼前这一步只需第一层已涵盖 y。

重演 mp([90](#n90),g₁([63](#n63)))　｜　后用 [92](#n92)

### n92

推得 · [初版 69 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=80) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7069) · [保留构式](Replay.lean#L233)

`(x=z → (f(x,y) → S(z,y)))`

若 x 与 z 同一，从 f(x,y) 得 y 跟随 z。仅替换跟随句里的起点，f(x,y) 照旧。

重演 mp([53](#n53),[91](#n91))　｜　后用 [102](#n102)

### n93

推得 · [初版 70 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=81) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7071) · [保留构式](Replay.lean#L235)

`((∀𝔉 ((∀𝔞 (f(x,𝔞) → 𝔉(𝔞))) → (H(𝔉) → 𝔉(y)))) → S(x,y))`

利用 60 交换全称句内部两个条件的顺序。概括的是性质，直至全句合于 76 的展开式。

重演 mp([90](#n90),g₁([60](#n60)))　｜　后用 [94](#n94)

### n94

推得 · [初版 70 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=81) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7073) · [保留构式](Replay.lean#L237)

`((f(y,z) → (S(x,y) → (∀𝔉 ((∀𝔞 (f(x,𝔞) → 𝔉(𝔞))) → (H(𝔉) → 𝔉(z)))))) → (f(y,z) → (S(x,y) → S(x,z))))`

接续 93，留下一个在 f(y,z)、S(x,y) 下须对所有性质成立的条件。

重演 mp([7](#n7),[93](#n93))　｜　后用 [95](#n95)

### n95

推得 · [初版 70 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=81) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7075) · [保留构式](Replay.lean#L239)

`(f(y,z) → (S(x,y) → S(x,z)))`

对 88 概括 F，得到 y 一步达 z 且 y 跟随 x，则 z 跟随 x。

重演 mp([94](#n94),g₂([88](#n88)))　｜　后用 [96](#n96)

### n96

推得 · [初版 71 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7076) · [保留构式](Replay.lean#L240)

`(S(x,y) → (f(y,z) → S(x,z)))`

交换两项，改成先有 y 跟随 x，再有从 y 到 z 的一步。

重演 mp([8](#n8),[95](#n95))　｜　后用 [97](#n97)、[102](#n102)

### n97

推得 · [初版 71 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7077) · [保留构式](Replay.lean#L241)

`H(λt.S(x,t))`

固定 x，从内到外概括 z 和 y。由 75 得「跟随 x」本身是能沿 f 遗传的性质。此处原图两凹口为 d、a。

重演 mp([75](#n75),g₀(g₁([96](#n96))))　｜　后用 [98](#n98)

### n98

推得 · [初版 71 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7078) · [保留构式](Replay.lean#L242)

`(S(x,y) → (S(y,z) → S(x,z)))`

在 84 代入 97，把原来的一步推进加长为两段跟随的传递。此式不假定 f 单值。

重演 mp([84](#n84),[97](#n97))　｜　后用 书末用表中无后用

## 把首项收入系列

### n99

规定缩写 · [初版 71 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=82) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7084) · [保留构式](Replay.lean#L247)

`((¬S(x,z) → z=x) ≡ W(x,z))`

规定「z 属于始于 x 的系列」。若 z 并未跟随 x，须有 z 与 x 同一。同一者在有环时也可能跟随。

重演 [54](#n54)　｜　后用 [100](#n100)、[105](#n105)

### n100

推得 · [初版 72 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=83) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7085) · [保留构式](Replay.lean#L248)

`(W(x,z) → (¬S(x,z) → z=x))`

展开 99。已知 z 属于始于 x 的系列，若否认跟随，就只剩 z 同于 x。

重演 mp([57](#n57),[99](#n99))　｜　后用 [101](#n101)、[103](#n103)

### n101

推得 · [初版 72 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=83) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7086) · [保留构式](Replay.lean#L249)

`((z=x → (f(z,v) → S(x,v))) → ((S(x,z) → (f(z,v) → S(x,v))) → (W(x,z) → (f(z,v) → S(x,v)))))`

要从 z 直接到 v，再断定 v 跟随 x，就要对同一、跟随分别给出论证。此式尚保留两项要求。

重演 mp([48](#n48),[100](#n100))　｜　后用 [102](#n102)

### n102

推得 · [初版 72 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=83) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7088) · [保留构式](Replay.lean#L251)

`(W(x,z) → (f(z,v) → S(x,v)))`

同一情形用 92，跟随情形用 96，依次填入 101。印本把两次分离并成一处记号。

重演 mp(mp([101](#n101),[92](#n92)),[96](#n96))　｜　后用 [108](#n108)

### n103

推得 · [初版 73 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=84) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7089) · [保留构式](Replay.lean#L252)

`((z=x → x=z) → (W(x,z) → (¬S(x,z) → x=z)))`

将 100 中结论的两边倒置所需要的规则单独列出来。

重演 mp([19](#n19),[100](#n100))　｜　后用 [104](#n104)

### n104

推得 · [初版 73 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=84) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7090) · [保留构式](Replay.lean#L253)

`(W(x,z) → (¬S(x,z) → x=z))`

补入同一的对称性。为后面交换 x、z 后套用 112 保留正确方向。

重演 mp([103](#n103),[55](#n55))　｜　后用 [114](#n114)

### n105

推得 · [初版 73 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=84) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7091) · [保留构式](Replay.lean#L254)

`((¬S(x,z) → z=x) → W(x,z))`

给定否定跟随即可推出同一的判断，便可用始于 x 的系列所用的记号。

重演 mp([52](#n52),[99](#n99))　｜　后用 [106](#n106)、[112](#n112)

### n106

推得 · [初版 73 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=84) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7092) · [保留构式](Replay.lean#L255)

`(S(x,z) → W(x,z))`

已知 z 跟随 x，便可说 z 在始于 x 的系列中，毋须排除 z 与 x 同一。

重演 mp([37](#n37),[105](#n105))　｜　后用 [107](#n107)

### n107

推得 · [初版 74 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=85) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7093) · [保留构式](Replay.lean#L256)

`((W(z,y) → (f(y,v) → S(z,v))) → (W(z,y) → (f(y,v) → W(z,v))))`

以 z 作起点，给定 y 在系列中及 y 到 v 的一步。若由此能得 v 跟随 z，就能把 v 收入系列。

重演 mp([7](#n7),[106](#n106))　｜　后用 [108](#n108)

### n108

推得 · [初版 74 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=85) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7095) · [保留构式](Replay.lean#L258)

`(W(z,y) → (f(y,v) → W(z,v)))`

用 102 补上 107 的条件，得到对一次应用 f 的封闭性。

重演 mp([107](#n107),[102](#n102))　｜　后用 [109](#n109)、[111](#n111)

### n109

推得 · [初版 74 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=85) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7096) · [保留构式](Replay.lean#L259)

`H(λt.W(x,t))`

把 108 换字后概括，得到「属于始于 x 的系列」也会遗传。它和 97 说的性质各有起点处理。

重演 mp([75](#n75),g₀(g₁([108](#n108))))　｜　后用 [110](#n110)

### n110

推得 · [初版 75 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=86) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7097) · [保留构式](Replay.lean#L260)

`((∀𝔞 (f(y,𝔞) → W(x,𝔞))) → (S(y,m) → W(x,m)))`

若 y 的所有直接结果都在始于 x 的系列中，m 又跟随 y，则 m 也在那里。

重演 mp([78](#n78),[109](#n109))　｜　后用 [124](#n124)

### n111

推得 · [初版 75 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=86) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7098) · [保留构式](Replay.lean#L261)

`(W(z,y) → (f(y,v) → (¬S(v,z) → W(z,v))))`

给 108 的结尾添上「z 不跟随 v」。按析取读，v 属于始于 z 的系列，或在 z 之前。

重演 mp([25](#n25),[108](#n108))　｜　后用 [129](#n129)

### n112

推得 · [初版 76 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=87) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7099) · [保留构式](Replay.lean#L262)

`(z=x → W(x,z))`

由同一即可纳入系列。这保证首项可收入，无需任何直接关系。

重演 mp([11](#n11),[105](#n105))　｜　后用 [113](#n113)、[122](#n122)

### n113

推得 · [初版 76 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=87) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7100) · [保留构式](Replay.lean#L263)

`((W(z,x) → (¬S(z,x) → z=x)) → (W(z,x) → (¬S(z,x) → W(x,z))))`

为了从 x 属于始于 z 的系列进到 z 与 x 可比较，留下从前者且无跟随得同一的条件。

重演 mp([7](#n7),[112](#n112))　｜　后用 [114](#n114)

### n114

推得 · [初版 76 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=87) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7102) · [保留构式](Replay.lean#L265)

`(W(z,x) → (¬S(z,x) → W(x,z)))`

把 104 两个字母对换后代入。若 x 属于始于 z 的系列，z 就属于始于 x 的系列，或 x 跟随 z。

重演 mp([113](#n113),[104](#n104))　｜　后用 [126](#n126)

## 单值与同一起点以后的两个成员

### n115

规定缩写 · [初版 77 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=88) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7108) · [保留构式](Replay.lean#L271)

`((∀𝔢 (∀𝔡 (f(𝔡,𝔢) → (∀𝔞 (f(𝔡,𝔞) → 𝔞=𝔢))))) ≡ U(f))`

同一个输入 d 若有一个结果 e，它的每个结果都同于 e。先管结果 e，再管输入，保留可能无结果的情形。

重演 [54](#n54)　｜　后用 [116](#n116)

### n116

推得 · [初版 77 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=88) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7109) · [保留构式](Replay.lean#L272)

`(U(f) → (∀𝔡 (f(𝔡,x) → (∀𝔞 (f(𝔡,𝔞) → 𝔞=x)))))`

先以 x 代 e，所有输入仍由 d 的凹口约束。

重演 mp([68](#n68),[115](#n115))　｜　后用 [117](#n117)

### n117

推得 · [初版 78 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=89) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7111) · [保留构式](Replay.lean#L274)

`(((∀𝔡 (f(𝔡,x) → (∀𝔞 (f(𝔡,𝔞) → 𝔞=x)))) → (f(y,x) → (∀𝔞 (f(y,𝔞) → 𝔞=x)))) → (U(f) → (f(y,x) → (∀𝔞 (f(y,𝔞) → 𝔞=x)))))`

保留从「任意输入」落到 y 所需的那一整句，接在 116 上。

重演 mp([9](#n9),[116](#n116))　｜　后用 [118](#n118)

### n118

推得 · [初版 78 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=89) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7114) · [保留构式](Replay.lean#L277)

`(U(f) → (f(y,x) → (∀𝔞 (f(y,𝔞) → 𝔞=x))))`

以 58 取输入 y，若 f(y,x)，则 y 的每个直接结果都同于 x。

重演 mp([117](#n117),[58](#n58))　｜　后用 [119](#n119)

### n119

推得 · [初版 78 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=89) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7116) · [保留构式](Replay.lean#L279)

`(((∀𝔞 (f(y,𝔞) → 𝔞=x)) → (f(y,a) → a=x)) → (U(f) → (f(y,x) → (f(y,a) → a=x))))`

剩下的全称句也得取实例。游离的拉丁 a 对应 Lean 的 v，凹口中的是德文 a。

重演 mp([19](#n19),[118](#n118))　｜　后用 [120](#n120)

### n120

推得 · [初版 78 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=89) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7118) · [保留构式](Replay.lean#L281)

`(U(f) → (f(y,x) → (f(y,a) → a=x)))`

在 f 单值且 x、a 都是 y 的结果时，得 a 与 x 同一。

重演 mp([119](#n119),[58](#n58))　｜　后用 [121](#n121)

### n121

推得 · [初版 79 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=90) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7120) · [保留构式](Replay.lean#L283)

`((a=x → W(x,a)) → (U(f) → (f(y,x) → (f(y,a) → W(x,a)))))`

先保留「与 x 同一则在始于 x 的系列内」。前面关于 y 两个结果的条件不减。

重演 mp([20](#n20),[120](#n120))　｜　后用 [122](#n122)

### n122

推得 · [初版 79 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=90) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7122) · [保留构式](Replay.lean#L285)

`(U(f) → (f(y,x) → (f(y,a) → W(x,a))))`

用 112 接续 120。已知 y 的一个结果是 x，就把 y 的任意直接结果收入始于 x 的系列。

重演 mp([121](#n121),[112](#n112))　｜　后用 [123](#n123)

### n123

推得 · [初版 79 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=90) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7123) · [保留构式](Replay.lean#L286)

`(((∀𝔞 (f(y,𝔞) → W(x,𝔞))) → (S(y,m) → W(x,m))) → (U(f) → (f(y,x) → (S(y,m) → W(x,m)))))`

先单独概括 122 的另一结果，再把从 y 第一层到跟随者 m 的规则列在条件中。

重演 mp([19](#n19),g₂([122](#n122)))　｜　后用 [124](#n124)

### n124

推得 · [初版 80 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=91) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7125) · [保留构式](Replay.lean#L288)

`(U(f) → (f(y,x) → (S(y,m) → W(x,m))))`

110 让第一层的断定扩到任意跟随者。此时既知 m 跟随 y，也知道那确定的一步到 x。

重演 mp([123](#n123),[110](#n110))　｜　后用 [125](#n125)

### n125

推得 · [初版 81 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=92) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7126) · [保留构式](Replay.lean#L289)

`((W(x,m) → (¬S(x,m) → W(m,x))) → (U(f) → (f(y,x) → (S(y,m) → (¬S(x,m) → W(m,x))))))`

待 114 把 m 属于始于 x 的系列换作 x 相对 m 的两种可能。单值符号内一处留白，按上下式补。

重演 mp([20](#n20),[124](#n124))　｜　后用 [126](#n126)

### n126

推得 · [初版 81 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=92) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7128) · [保留构式](Replay.lean#L291)

`(U(f) → (f(y,x) → (S(y,m) → (¬S(x,m) → W(m,x)))))`

x 是 y 的直接结果，m 跟随 y，则 x 属于始于 m 的系列，或 x 在 m 之前。

重演 mp([125](#n125),[114](#n114))　｜　后用 [127](#n127)

### n127

推得 · [初版 82 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=93) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7129) · [保留构式](Replay.lean#L292)

`(U(f) → (S(y,m) → (f(y,x) → (¬S(x,m) → W(m,x)))))`

调序为先假定 m 跟随 y，再谈以 y 为输入的一个结果 x。

重演 mp([12](#n12),[126](#n126))　｜　后用 [128](#n128)

### n128

推得 · [初版 83 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=94) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7130) · [保留构式](Replay.lean#L293)

`((W(m,y) → (f(y,x) → (¬S(x,m) → W(m,x)))) → (U(f) → ((¬S(y,m) → W(m,y)) → (f(y,x) → (¬S(x,m) → W(m,x))))))`

在 127 给出的一路之外，仍须处理 y 已在始于 m 的系列中的一路。51 把两路接在一起。

重演 mp([51](#n51),[127](#n127))　｜　后用 [129](#n129)

### n129

推得 · [初版 83 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=94) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7132) · [保留构式](Replay.lean#L295)

`(U(f) → ((¬S(y,m) → W(m,y)) → (f(y,x) → (¬S(x,m) → W(m,x)))))`

用 111 收束第二路。以 m 为准，y 能与 m 比较时，y 的每一直接结果也能与 m 比较。

重演 mp([128](#n128),[111](#n111))　｜　后用 [130](#n130)

### n130

推得 · [初版 84 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=95) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7133) · [保留构式](Replay.lean#L296)

`(((∀𝔡 ((¬S(𝔡,m) → W(m,𝔡)) → (∀𝔞 (f(𝔡,𝔞) → (¬S(𝔞,m) → W(m,𝔞)))))) → H(λt.(¬S(t,m) → W(m,t)))) → (U(f) → H(λt.(¬S(t,m) → W(m,t)))))`

固定单值条件，先概括输出再概括输入，形成 75 所需的展开式。印本下枝两凹口先 d 后 a。

重演 mp([9](#n9),g₁(g₂([129](#n129))))　｜　后用 [131](#n131)

### n131

推得 · [初版 85 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=96) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7135) · [保留构式](Replay.lean#L298)

`(U(f) → H(λt.(¬S(t,m) → W(m,t))))`

在 f 单值的条件下，「属于始于 m 的系列或在 m 之前」这个复合性质会遗传。

重演 mp([130](#n130),[75](#n75))　｜　后用 [132](#n132)

### n132

推得 · [初版 86 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=97) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7136) · [保留构式](Replay.lean#L299)

`((H(λt.(¬S(t,m) → W(m,t))) → (S(x,m) → (S(x,y) → (¬S(y,m) → W(m,y))))) → (U(f) → (S(x,m) → (S(x,y) → (¬S(y,m) → W(m,y))))))`

用 9 接出最后一步的所需条件。它要从 131 给的遗传性质和两项跟随到达结论。

重演 mp([9](#n9),[131](#n131))　｜　后用 [133](#n133)

### n133

推得 · [初版 86 页](https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=97) · [原声明](../PhilosophyLean/FregeRussellBooks.lean#L7138) · [保留构式](Replay.lean#L301)

`(U(f) → (S(x,m) → (S(x,y) → (¬S(y,m) → W(m,y)))))`

在 83 取 h(t) 为 m 跟随 t，g(t) 为 t 属于始于 m 的系列。若 m、y 均跟随 x，又有单值性，那么 y 属于始于 m 的系列或在 m 之前。

重演 mp([132](#n132),[83](#n83))　｜　后用 书末用表中无后用
