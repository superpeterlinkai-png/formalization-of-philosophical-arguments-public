# 黑格尔《精神现象学》　逐条核读

[著述与体系](../../systems/Hegel.md) · [总目](../README.md) · [数据](../readings/04-PhG.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 花蕾、花、果实和植物生命的整体

[序言 ¶¶1–3，GW 9，9–11 页，参 ¶¶24–25](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-2>)

> das Leben des Ganzen

花朵排挤花蕾，果实又让花朵显得只是过渡。同一植物的生命却需要这些环节。黑格尔据此说明序言单列目的、结果和各家差别容易遗漏的生成过程。以下检验只留结果时遗漏的内容和判定某一环节不可缺少的条件。

### 0741

反例　[`result_without_becoming`](../../PhilosophyLean/HegelSpiritRight.lean#L44)

若有一项满足某规定，另一项不满足，则单看末项无法判定在包括末项的整段历程中有没有出现过这规定。

~~~text
∀(X : 𝒰) (p : X → Prop) (a, b : X) . p(a) ⟶ ¬p(b) ⟶ ¬Expresses(result, Retains(p))
~~~

**范围**　用以后一项结尾的两段记录，一段在先经历前一项，一段没有。历程暂可任编，尚未证明哪一环在事情中真正必要。

**相关校读证明**　[PhG.differentRoutes](../companion/PhG.md#s1)

### 0742

概念与条件　[`indispensable`](../../PhilosophyLean/HegelSpiritRight.lean#L1154)

若起点异于待检验的环节，则从起点到终点没有避开该环节的路径，恰好当可划出一个含起点而不含终点的范围，凡从中出去的一步都只能落在该环节上。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b, c : X) . a ≠ b ⟶ (¬Develops(Avoid(n, b), a, c) ↔ (∃(before : X → Prop) . before(a) ∧ ¬before(c) ∧ (∀(x, y : X) . before(x) ⟶ n(x, y) ⟶ ¬before(y) ⟶ y = b)))
~~~

**范围**　若终点本就不可达，避不开也会成立。要说某一环是已能实现的生成所必需，得核实有一条能实现的路线。

**相关校读证明**　[PhG.throughStage](../companion/PhG.md#s2) · [PhG.unreachable](../companion/PhG.md#s3)

## 填入同一公式与内容自身的展开

[序言 ¶¶15–17、20–24，GW 9，16–21、27 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-15>)

> das Material

黑格尔质疑把同一形式从外面套在现成材料上的做法。下列模型另给一组内容之间的关联，按这些关联一次添入一个缺项。检验涉及展开的完整性，各项关联仍须从内容本身说明。

### 0743

概念与条件　[`exhaustion`](../../PhilosophyLean/HegelSpiritRight.lean#L1074)

对一组已纳入考察的项，再没有可按规定关联添入的新项，恰好当这组项对关联封闭。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (s : X → Prop) . ¬(∃(u : X → Prop) . OpenOne(n, s, u)) ↔ ClosedUnder(n, s)
~~~

**范围**　加入一项只表示必须考察它。各项在自身孤立的说法上可能冲突，没有假定它们都是真的。

### 0744

反例　[`external_addition`](../../PhilosophyLean/HegelSpiritRight.lean#L1143)

若目的并未要求某项，就有一个把它和开端一起收进来、再也无缺可补的集合，却不能从开端逐项展开得到。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, c : X) . ¬ImpliedByPurpose(n, a, c) ⟶ (∃(s : X → Prop) . s(a) ∧ s(c) ∧ ¬(∃(u : X → Prop) . OpenOne(n, s, u)) ∧ ¬Develops(OpenOne(n), Begun(a), s))
~~~

**范围**　可取全域为例。封闭容许多收，区别在有没有给每一项展出内在的来路。

## 活的实体在成为他者的中介中恢复自身的同一

[序言 ¶¶17–22，GW 9，18–20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-18>)

> die Vermittlung des Sichanderswerdens mit sich selbst

把真实的东西既把握为实体又同样把握为主体，要说出它怎样成为另一个又在这个过程里恢复自身的同一。将目的先试读为一切含开端的封闭整体都应保有的内容，可以检查哪些结论只靠路径，哪些另须给出返回条件。

### 0745

概念与条件　[`execution_and_purpose`](../../PhilosophyLean/HegelSpiritRight.lean#L72)

从开端经零步或有限多步能达到某项，恰好当凡含开端又对规定关联封闭的整体都含该项。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) . Develops(n, a, b) ↔ ImpliedByPurpose(n, a, b)
~~~

**范围**　一次取可达项本身为整体，反向沿展开归纳。目的的闭包读法已经选定，程序没有由这一定理推出目的论。

### 0746

推论　[`reflection_iff`](../../PhilosophyLean/HegelSpiritRight.lean#L89)

若甲可发展到乙，二者能发展到的范围完全相同，恰好当乙能发展回甲。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) . Develops(n, a, b) ⟶ ((∀(c : X) . Develops(n, a, c) ↔ Develops(n, b, c)) ↔ Develops(n, b, a))
~~~

**范围**　相同限于向后可展开的内容。取终点为甲检验返回，既不要求倒放每一步也未要求两节点相等。

### 0747

概念与条件　[`self_mediation`](../../PhilosophyLean/HegelSpiritRight.lean#L99)

凡从开端可达者都能返回开端，等价于从任一这样的项都能到达开端所及的任何项。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) . (∀(b : X) . Develops(n, a, b) ⟶ Develops(n, b, a)) ↔ (∀(b, c : X) . Develops(n, a, b) ⟶ Develops(n, a, c) ⟶ Develops(n, b, c))
~~~

**范围**　由经开端的路径拼接即可。把中介按可达解释，比说明他者之中如何辨认自身抽象得多。

### 0748

推论　[`resting_substance`](../../PhilosophyLean/HegelSpiritRight.lean#L109)

若由开端直接能走到的都只等于开端，任意有限展开能到的也恰是开端。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) . (∀(b : X) . n(a, b) ⟶ b = a) ⟶ (∀(b : X) . Develops(n, a, b) ↔ b = a)
~~~

**范围**　没有第一步时前提也真。零步给出返回，却没有产生差别。

## 整体须经展开才完成

[序言 ¶¶18–25、31–32，GW 9，18–22、25–27 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-20>)

> Das Wahre ist das Ganze

整体要经展开才完成。这里把已经辨明的环节保存起来，一次纳入当前某项要求的一个新项。所得记录可以不可逆，即使内容关系自身准许返回。

### 0749

概念与条件　[`differentiation`](../../PhilosophyLean/HegelSpiritRight.lean#L1129)

从只记开端的状态能添一次新项，且添完不能再走回原记录，恰好当开端有一步能到某个异于自身的项。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) . (∃(s : X → Prop) . OpenOne(n, Begun(a), s) ∧ ¬Develops(OpenOne(n), s, Begun(a))) ↔ (∃(b : X) . n(a, b) ∧ b ≠ a)
~~~

**范围**　记录只增不减，故不可逆。所检验的是首次分化，不是每一项都将继续分化。

### 0750

推论　[`justified`](../../PhilosophyLean/HegelSpiritRight.lean#L1092)

若从只记开端出发按要求逐次扩充，则所得记录中的每项都可以从开端展开到。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) . Develops(OpenOne(n), Begun(a), s) ⟶ (∀(z : X) . s(z) ⟶ Develops(n, a, z))
~~~

**范围**　证明逐次追溯所添的项。预定的关联若夹有外在指定的边，这道检验不会自行识别。

### 0751

推论　[`attainable`](../../PhilosophyLean/HegelSpiritRight.lean#L1107)

若眼前记录已按要求展开，且目的蕴含某一项，那么可以继续到一份包含这项的记录。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) (s : X → Prop) . Develops(OpenOne(n), Begun(a), s) ⟶ ImpliedByPurpose(n, a, b) ⟶ (∃(t : X → Prop) . Develops(OpenOne(n), s, t) ∧ t(b))
~~~

**范围**　所得是存在一条延伸。若已经包含便不必再走，也没有要求每种选取次序都终将选到它。

### 0752

推论　[`completed`](../../PhilosophyLean/HegelSpiritRight.lean#L1120)

若一份记录已从开端展开得到，又穷尽了可添的内容，则其中各项恰好是目的所蕴含的各项。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) . Develops(OpenOne(n), Begun(a), s) ⟶ ¬(∃(u : X → Prop) . OpenOne(n, s, u)) ⟶ (∀(z : X) . s(z) ↔ ImpliedByPurpose(n, a, z))
~~~

**范围**　来路排除多收，穷尽排除遗漏。至于是否总有这样一个有限完成点，本条未断言。

## 回复同一与保存展开的记录

[序言 ¶¶18–22，GW 9，18–20 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-21>)

> die sich bewegende Sichselbstgleichheit

下例先试把回复自身理解为沿步骤走回原处，再分别保存可展开的范围、每一步都能认出的目的和已经完成的记录，检验这条返回要求对三种记录的影响。

### 0753

推论　[`restored_equality`](../../PhilosophyLean/HegelSpiritRight.lean#L124)

若开端直接引向不同的乙，凡可达者又都能返回，那么目的所要求的各项恰为乙能达到的各项，开端确能到一异项，但只看最后一项仍判不出历程是否含乙。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) . n(a, b) ⟶ b ≠ a ⟶ (∀(z : X) . Develops(n, a, z) ⟶ Develops(n, z, a)) ⟶ (∀(c : X) . ImpliedByPurpose(n, a, c) ↔ Develops(n, b, c)) ∧ (∃(c : X) . Develops(n, a, c) ∧ c ≠ a) ∧ ¬Expresses(result, Retains(λ(x : X) . x = b))
~~~

**范围**　末项反例仍在任取历程的域内，没有要求这两段记录都沿同一发展关系生成。

### 0754

推论　[`irreversible_yet_recognisable`](../../PhilosophyLean/HegelSpiritRight.lean#L153)

若甲到乙的过程中出现一种在甲没有、到乙已有且以后不失的规定，另有目的沿每一步都保持，则两端对目的同真同假，乙却回不到甲。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) (p, purpose : X → Prop) . Develops(n, a, b) ⟶ ClosedUnder(n, p) ⟶ p(b) ⟶ ¬p(a) ⟶ (∀(x, y : X) . n(x, y) ⟶ (purpose(x) ↔ purpose(y))) ⟶ (purpose(a) ↔ purpose(b)) ∧ ¬Develops(n, b, a)
~~~

**范围**　目的获保留已由逐步不变保证。用已成的新规定排除返回，不能反过来把每种同一都读成可逆。

### 0755

例证　[`fulfilled_without_reversal`](../../PhilosophyLean/HegelSpiritRight.lean#L170)

固定任一目标，从未完成能走到已完成，一切可达状态都保留同一目标，但完成后无法再走回未完成。

~~~text
∀(goal : 𝔹) . Develops(Fulfil, ⟨goal, false⟩, ⟨goal, true⟩) ∧ (∀(z : 𝔹 × 𝔹) . Develops(Fulfil, ⟨goal, false⟩, z) ⟶ π₁(z) = goal) ∧ ¬Develops(Fulfil, ⟨goal, true⟩, ⟨goal, false⟩)
~~~

**范围**　两个坐标分别保存目标和实现。这个例子让完成不可逆，仅为试验对“恢复”一词的要求。

## 把绝对者放在句子的主词位置

[序言 ¶23，GW 9，20–21 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-23>)

> Gott ist das Ewige

黑格尔举“上帝是永恒者”等句式。开头的名字还很空，谓词才给它内容。若把联结只交给作出判断的认识者，主词自身向谓词的运动便留在句外。

### 0756

推论　[`external_predication`](../../PhilosophyLean/HegelSpiritRight.lean#L188)

若两次给出的起点相同，所断谓词却一真一假，则任何只从该起点取得结果的函数，都不能使结果判明这项谓词。

~~~text
∀(X, Y, A : 𝒰) (point : A → X) (predicate : A → Prop) (i, j : A) . point(i) = point(j) ⟶ predicate(i) ⟶ ¬predicate(j) ⟶ (∀(develop : X → Y) . ¬Expresses(λ(t : A) . develop(point(t)), predicate))
~~~

**范围**　函数没有其他输入。要反驳这条批评，至少要说明主词怎样已有足以分辨的内在规定。

## 有限展开中取得完成记录的条件

[序言 ¶¶21–25，GW 9，21–22、25 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-24>)

> als Wissenschaft oder als System

以下在先前的展开模型中加入可逐项核对的有限性条件，据此给出完成记录。

### 0757

推论　[`finite_completion`](../../PhilosophyLean/HegelSpiritRight.lean#L1241)

若从开端能达的一切项都在一个有限清单里，则存在一份从开端逐步扩充而成、再无可添项的记录。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (xs : List(X)) . (∀(x : X) . Develops(n, a, x) ⟶ x ∈ xs) ⟶ (∃(u : X → Prop) . Develops(OpenOne(n), Begun(a), u) ∧ ¬(∃(t : X → Prop) . OpenOne(n, u, t)))
~~~

**范围**　清单可以另有多余项。有限界是这条存在证明的输入，尚未把黑格尔的体系定成有限个命题。

## 意识中所知与尺度的不等

[序言 ¶¶37–39，GW 9，29–31 页，参导论 ¶85](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-37>)

> Die Ungleichheit, die im Bewußtsein

意识把自己与对象区别开，所知与它当作自在的东西可以不相称。若先只把差别记为两张表上的不一致，找出差别并不等于已经知道应怎样改变对象和知。

### 0758

概念与条件　[`discrepancy`](../../PhilosophyLean/HegelSpiritRight.lean#L1176)

从空标记能展开出一个不能撤销的差异记录，恰好当知与尺度未逐项相符。

~~~text
∀(X : 𝒰) (trial : Trial(X)) . (∃(u : Option(X) → Prop) . OpenOne(Contrast(trial), Begun(none), u) ∧ ¬Develops(OpenOne(Contrast(trial)), u, Begun(none))) ↔ ¬Fits(trial)
~~~

**范围**　none 是起始标记，表中确有一项左右不合才添入。不能撤销来自只增不减的记录法。

### 0759

推论　[`exact_differences`](../../PhilosophyLean/HegelSpiritRight.lean#L1193)

若由起始标记展开出的记录再无可加，则逐项看，有该项的标记恰好当知与尺度在它上面不相符。

~~~text
∀(X : 𝒰) (trial : Trial(X)) (u : Option(X) → Prop) . Develops(OpenOne(Contrast(trial)), Begun(none), u) ⟶ ¬(∃(v : Option(X) → Prop) . OpenOne(Contrast(trial), u, v)) ⟶ (∀(x : X) . u(some(x)) ↔ ¬(knows(trial, x) ↔ measure(trial, x)))
~~~

**范围**　所知与尺度均固定到这次比较结束。记录不一致没有自动生成下一种意识形态。

### 0760

推论　[`two_repairs`](../../PhilosophyLean/HegelSpiritRight.lean#L1210)

若两表不符，既能使之相符且保留原尺度，也能使之相符且保留原知，这两种改法所得的尺度不同。

~~~text
∀(X : 𝒰) (trial : Trial(X)) . ¬Fits(trial) ⟶ (∃(left, right : Trial(X)) . Fits(left) ∧ Fits(right) ∧ measure(left) = measure(trial) ∧ knows(right) = knows(trial) ∧ measure(left) ≠ measure(right))
~~~

**范围**　让一边逐项抄另一边就够了。若意识的经验要排除任意修补，必须追问尺度如何依存于知。

## 直角三角形在辅助作图中的拆分

[序言 ¶¶40–44，GW 9，31–33 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-43>)

> Das Dreieck wird in dem obigen Beispiele zerrissen

能复述直角三角形的边长关系与知道证明如何进行有别。黑格尔还问，作图把原形拆开放到别的图中，为什么偏作这一条线。以下射影、拼方和具体数值均为检验所添。

### 0761

推论　[`two_constructions`](../../PhilosophyLean/HegelSpiritRight.lean#L1395)

若斜边分成两段，两直角边的平方各等于相应段与斜边的积，则两平方之和等于斜边平方。若两直角边和的平方等于斜边平方加两倍直角边之积，也得同一结果。

~~~text
∀(a, b, c : ℕ) . (Projection(a, b, c) ⟶ a · a + b · b = c · c) ∧ (Assembly(a, b, c) ⟶ a · a + b · b = c · c)
~~~

**范围**　长度取自然数。所给是两组面积等式，核算代数后果仍须几何构造另证它们适用。

### 0762

例证　[`dispensable_choice`](../../PhilosophyLean/HegelSpiritRight.lean#L1422)

对边长十五、二十、二十五的算例，有从问题到结果而不取垂足的路线，也有不取拼方的路线。

~~~text
Develops(Avoid(Pass(15, 20, 25), foot), problem, result) ∧ Develops(Avoid(Pass(15, 20, 25), square), problem, result)
~~~

**范围**　分两次避开不同环节，不能合成有一条同时避开二者的路线。

**相关校读证明**　[PhG.jointOmission](../companion/PhG.md#s4)

## 意识检验自己的知时，对象也随之改变

[导论 ¶¶84–86，GW 9，57–61 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-85>)

> der Maßstab und das zu Prüfende

意识自己提供尺度与待检验者。黑格尔说，知改变时，对象本身对意识也变了。下例先让对象和知可以独立改动，检验从不合到符合的记录还容许哪些变化。

### 0763

推论　[`repair_changes_object`](../../PhilosophyLean/HegelSpiritRight.lean#L203)

若检验从不符变为相符，且保持尺度逐项相同必使知也逐项相同，就不可能保持尺度逐项相同。

~~~text
∀(X : 𝒰) (t, u : Trial(X)) . ¬Fits(t) ⟶ Fits(u) ⟶ ((∀(x : X) . measure(t, x) ↔ measure(u, x)) ⟶ (∀(x : X) . knows(t, x) ↔ knows(u, x))) ⟶ ¬(∀(x : X) . measure(t, x) ↔ measure(u, x))
~~~

**范围**　关键的依存条件把“尺度不变而只换知”排除。仍须说明在这种意识中为何必须有此依存。

### 0764

例证　[`stable_measure_repair`](../../PhilosophyLean/HegelSpiritRight.lean#L210)

给定任一知与尺度的配对，总能换成一个符合而尺度完全没换的配对。

~~~text
∀(X : 𝒰) (t : Trial(X)) . ∃(u : Trial(X)) . Fits(u) ∧ measure(u) = measure(t)
~~~

**范围**　把知重新指定成旧尺度即可。构造没有服从意识自身的经验路径，正为检验前条依存条件。

## 写下“现在是夜”，到中午再读

[感性确定性 ¶¶95–97、106–110，GW 9，64–71 页，参导论 ¶85](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95>)

> Wir schreiben diese Wahrheit auf

黑格尔问“现在是什么”，举“现在是夜”作答。真理既能写下且经得住保存，正午再看这句话，夜却已过去。到实际指出现在时，刚才指的现在又成了已经过去的现在。以下保留指示中出现的各项，考察最初的规定还能涵盖哪些项。

### 0765

概念与条件　[`test_immediate`](../../PhilosophyLean/HegelSpiritRight.lean#L1447)

从最初位置能指示出的各值，恰好与最初这个值所定的单项尺度符合，当且仅当一切可达位置都给出与起点相同的值。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i : I) . Fits(Immediate(r, v, i)) ↔ (∀(j : I) . Develops(r, i, j) ⟶ v(j) = v(i))
~~~

**范围**　零步保证初值也曾出现。“现在”的全部内容被初值穷尽是待检验的读法。

### 0766

推论　[`revision_required`](../../PhilosophyLean/HegelSpiritRight.lean#L1460)

若从起点能到达一个给出不同值的位置，则起点的直接检验不符。任一符合的方案，只要承认这个新值，它的尺度就与起点的尺度不同。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i, j : I) . Develops(r, i, j) ⟶ v(j) ≠ v(i) ⟶ ¬Fits(Immediate(r, v, i)) ∧ (∀(u : Trial(X)) . Fits(u) ⟶ knows(u, v(j)) ⟶ measure(u) ≠ measure(Immediate(r, v, i)))
~~~

**范围**　须保留所示新项才迫使改尺度。不能任意抹掉它再取旧知。

### 0767

推论　[`pointing`](../../PhilosophyLean/HegelSpiritRight.lean#L216)

若两次说的是同一个词，所指却不同，那么单据词形判不出是否指向第一次所指的那个。

~~~text
∀(X, Y, Z : 𝒰) (word : X → Y) (referent : X → Z) (a, b : X) . word(a) = word(b) ⟶ referent(a) ≠ referent(b) ⟶ ¬Expresses(word, λ(x : X) . referent(x) = referent(a))
~~~

**范围**　语境、手势和说话时间都没有放进词形。这个结论只涉及词形能否独自承担识别。

### 0768

反例　[`variable_now`](../../PhilosophyLean/HegelSpiritRight.lean#L221)

若夜间确是夜、中午已非夜，则同一个不变标记判不出是不是夜，单看历程末项也判不出是不是曾经有夜。

~~~text
∀(X : 𝒰) (night : X → Prop) (atNight, noon : X) . night(atNight) ⟶ ¬night(noon) ⟶ ¬Expresses(λ(x : X) . ⋆, night) ∧ ¬Expresses(result, Retains(night))
~~~

**范围**　前一问逐时判定，后一问查经历。若固定在书写时刻解释记录，应另查保存下来的那一句。

### 0769

概念与条件　[`movement_and_object`](../../PhilosophyLean/HegelSpiritRight.lean#L1474)

沿指示过程所呈现的值，与每一份含起点又封闭的清单里都能找到的呈现值逐项相符。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i : I) . Fits(mk(Shown(r, v, i), Collected(r, v, i)))
~~~

**范围**　后式取所有这类清单的共同内容。并未把逐次呈现写成同一瞬间诸规定一起成立。

## 指示中的现在、曾是与再度否定

[感性确定性 ¶¶106–108、知觉 ¶111，GW 9，65–71 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-107>)

> in diesem Aufzeigen

指出这个现在时它已经过去。黑格尔逐步追踪指示者所说的“是”、刚才的“曾是”以及这个曾是本身的过去。形式重构将位置的先后和所示规定的再现分开记录。

### 0770

推论　[`determinate_result`](../../PhilosophyLean/HegelSpiritRight.lean#L1485)

若初次指示的差异清单已从开端展开到无可再添，则某值属运动的共同内容，恰好当它是初值或已在差异清单中。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i : I) (s : Option(X) → Prop) . Develops(OpenOne(Contrast(Immediate(r, v, i))), Begun(none), s) ⟶ ¬(∃(t : Option(X) → Prop) . OpenOne(Contrast(Immediate(r, v, i)), s, t)) ⟶ (∀(x : X) . Collected(r, v, i, x) ↔ x = v(i) ∨ s(some(x)))
~~~

**范围**　这里的确定结果由原值和后来实际显出的差异组成。集合不记出现次序和重复次数。

### 0771

推论　[`remains_through_change`](../../PhilosophyLean/HegelSpiritRight.lean#L1515)

若从甲能到乙，两处出发展开的值全相同，恰好当甲所及的每一位置，都有乙所及的某位置重现它的值。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i, j : I) . Develops(r, i, j) ⟶ ((∀(x : X) . Collected(r, v, i, x) ↔ Collected(r, v, j, x)) ↔ (∀(k : I) . Develops(r, i, k) ⟶ (∃(l : I) . Develops(r, j, l) ∧ v(l) = v(k))))
~~~

**范围**　后来相同的值可以出现在别处，并未要求后来重新回到早先那一刻。

### 0772

例证　[`successive_now`](../../PhilosophyLean/HegelSpiritRight.lean#L1536)

自然数时刻不断递增，内容每次交替。只拿起始值作尺度就检验失败，下一刻回不到这一刻，两处能展开的内容却完全相同。

~~~text
∀(s : ℕ × 𝔹) . [t : ℕ × 𝔹 ≔ ⟨π₁(s) + 1, notᵦ(π₂(s))⟩] ¬Fits(Immediate(Turn, π₂, s)) ∧ ¬Develops(Turn, t, s) ∧ (∀(x : 𝔹) . Collected(Turn, π₂, s, x) ↔ Collected(Turn, π₂, t, x))
~~~

**范围**　两种规定交替为所造例子。交替本身没有解释原文从直接性到普遍性的过渡。

## 一个“这里”中的性质分布

[感性确定性末、知觉 ¶¶111–115，GW 9，67–73 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-113>)

> Dies Salz ist einfaches Hier

感性确定性中所指的这里展开成许多这里。进入知觉，盐的白、辛、立方形和重量在这个简单的这里共存。把一个性质在某处有与在整个范围都有分开来读，才能看出单有许多位置能给出什么。

### 0773

概念与条件　[`retained_content`](../../PhilosophyLean/HegelSpiritRight.lean#L1576)

某性质在收集起来的内容中有一处成立，恰好当沿指示运动可达的一处呈现具有它。

~~~text
∀(I, P, D : 𝒰) (r : I → I → Prop) (v : I → D) (i : I) (h : D → P → Prop) (p : P) . Somewhere(Collected(r, v, i), h, p) ↔ (∃(j : I) . Develops(r, i, j) ∧ h(v(j), p))
~~~

**范围**　把内容的间接规定还原为可以指明的位置。没有说任何具有这性质的值都曾出现。

### 0774

反例　[`separated_parts`](../../PhilosophyLean/HegelSpiritRight.lean#L1589)

可以从每一位置收集到的内容相同，两种性质各有所在，却没有一个位置两者兼有。

~~~text
[r : 𝔹 → 𝔹 → Prop ≔ λ(x, x′ : 𝔹) . ⊤] [h : 𝔹 → 𝔹 → Prop ≔ λ(d, p : 𝔹) . d = p] (∀(i, j, p : 𝔹) . Collected(r, id, i, p) ↔ Collected(r, id, j, p)) ∧ (∀(i, p : 𝔹) . Somewhere(Collected(r, id, i), h, p)) ∧ ¬(∃(d : 𝔹) . h(d, true) ∧ h(d, false))
~~~

**范围**　两位置都可互达，性质按位置分开。各处合看见到二者还不能解释同一处的并有。

### 0775

推论　[`distributed`](../../PhilosophyLean/HegelSpiritRight.lean#L1604)

若所及位置都能回到起点，且某性质沿每一步保留，那么该性质在收集范围内有一处成立就等于处处成立。

~~~text
∀(I, P, D : 𝒰) (r : I → I → Prop) (v : I → D) (i : I) (h : D → P → Prop) (p : P) . (∀(j : I) . Develops(r, i, j) ⟶ Develops(r, j, i)) ⟶ ClosedUnder(r, λ(j : I) . h(v(j), p)) ⟶ (Somewhere(Collected(r, v, i), h, p) ↔ Throughout(Collected(r, v, i), h, p))
~~~

**范围**　反向用起点确保范围非空。返回与性质传递共同给出遍在，二者都非单由“物”一词得到。

## 白而且辛与白排斥黑

[知觉 ¶¶113–115、119–121，GW 9，72–76 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-119>)

> des Dings als Eines

白、辛等性质由“也”联在同一块盐里。这个物又被知觉为一，凭自己的规定排斥别的规定。白和辛相异，白同黑的关系还多一项相斥。

### 0776

推论　[`salt`](../../PhilosophyLean/HegelSpiritRight.lean#L1622)

若白遍及整个范围，辛至少见于一处，白与辛各异，且白排斥黑，则范围内无一处黑，白不排斥辛，也不能说同处的两种性质必相同。

~~~text
∀(P, D : 𝒰) (region : D → Prop) (h : D → P → Prop) (white, sharp, black : P) . Throughout(region, h, white) ⟶ Somewhere(region, h, sharp) ⟶ white ≠ sharp ⟶ Excludes(h, white, black) ⟶ ¬Somewhere(region, h, black) ∧ ¬Excludes(h, white, sharp) ∧ ¬(∀(d : D) (p, q : P) . h(d, p) ⟶ h(d, q) ⟶ p = q)
~~~

**范围**　比原文每一性质遍在所需的前提少。白黑相斥先给出，没有从两个词不同来推。

### 0777

推论　[`one_and_also`](../../PhilosophyLean/HegelSpiritRight.lean#L233)

若同一块盐白且辛，二者有别，白又排黑，则这盐不黑，白不排辛，给一个物也不能唯一指定它的性质。

~~~text
∀(X, Y : 𝒰) (has : X → Y → Prop) (salt : X) (white, sharp, black : Y) . has(salt, white) ⟶ has(salt, sharp) ⟶ white ≠ sharp ⟶ Excludes(has, white, black) ⟶ ¬has(salt, black) ∧ ¬Excludes(has, white, sharp) ∧ ¬(∀(x : X) (p, q : Y) . has(x, p) ⟶ has(x, q) ⟶ p = q)
~~~

**范围**　以整块盐为承载者。第 776 项还辨认每种性质在各部位的分布。

## 知觉先把物的性质分派给不同的感觉器官

[知觉 ¶¶119–123，GW 9，74–77 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-120>)

> die eigene Eigenschaft des Dinges

意识试过让物保持一，把差异交给不同的感觉器官，又发现物自己要有区别于别物的规定。下面只检验报告能否完全由其中一端决定。

### 0778

概念与条件　[`two_attributions`](../../PhilosophyLean/HegelSpiritRight.lean#L1636)

若把物与感受一端配成报告，单看物和单看感受一端两种办法都能判明报告，恰好当任意一份报告成立就使任一别的配对也成立。

~~~text
∀(D, S : 𝒰) (report : D → S → Prop) . Expresses(π₁, Report(report)) ∧ Expresses(π₂, Report(report)) ↔ (∀(d, e : D) (s, t : S) . report(d, s) ⟶ report(e, t))
~~~

**范围**　两项单独足够须同时成立，且容许任意交叉配对。后一条件也容许从无报告成立。

### 0779

推论　[`crossed_tests`](../../PhilosophyLean/HegelSpiritRight.lean#L1649)

若一配对有肯定报告，固定一端分别换掉另一端两次都不再肯定，那么任一端都不够判明，保留整个配对则足够。

~~~text
∀(D, S : 𝒰) (report : D → S → Prop) (d, e : D) (s, t : S) . report(d, s) ⟶ ¬report(e, s) ⟶ ¬report(d, t) ⟶ ¬Expresses(π₂, Report(report)) ∧ ¬Expresses(π₁, Report(report)) ∧ Expresses(id, Report(report))
~~~

**范围**　整个配对足够是按原报告直接查表。两次有差别的检验才给出否定结论。

## 物通过同别物的关系获得自己的特性

[知觉 ¶¶123–131，GW 9，77–81 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-124>)

> an verschiedene Dinge verteilt

把冲突分摊给不同的物以后，各物的特性仍须在同别物的关系中才显出。下例把这个规定对物的不可缺少和它对物的特征所起的作用写成两个条件。

### 0780

推论　[`character_and_relation`](../../PhilosophyLean/HegelSpiritRight.lean#L1663)

若甲具有某性质而乙没有，则在全域中甲可就此与人相对，仅在甲自身的域内却不能。固定甲的属性记录，不能读出任取范围内有无这种对立。

~~~text
∀(P, D : 𝒰) (h : D → P → Prop) (d, e : D) (p : P) . h(d, p) ⟶ ¬h(e, p) ⟶ Opposed(λ(x : D) . ⊤, h, d, p) ∧ ¬Opposed(λ(x : D) . x = d, h, d, p) ∧ ¬Expresses(λ(x : D → Prop) . h(d), λ(scope : D → Prop) . Opposed(scope, h, d, p))
~~~

**范围**　对立取为域内有缺少同一性质的对照项。没有把所有否定关系都化成集合补集。

### 0781

例证　[`necessary_without_characterising`](../../PhilosophyLean/HegelSpiritRight.lean#L1677)

可有实际非空的类别，该类每项均有某细节，依第一坐标能识别该类，单据细节的有无却不能识别。

~~~text
∃(kind, detail : 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . kind(x)) ∧ (∀(x : 𝔹 × 𝔹) . kind(x) ⟶ detail(x)) ∧ Expresses(π₁, kind) ∧ ¬Expresses(detail, kind)
~~~

**范围**　非本质在此仅试读为不足以区分。若取为可有可无，结论会改变。

### 0782

推论　[`return_to_object`](../../PhilosophyLean/HegelSpiritRight.lean#L1692)

若可达之处显出异于初始的内容，则拿初值作尺度会失败，且仅取末项判不出历程中有过那个新内容。

~~~text
∀(I, D : 𝒰) (r : I → I → Prop) (v : I → D) (i, j : I) . Develops(r, i, j) ⟶ v(j) ≠ v(i) ⟶ ¬Fits(Immediate(r, v, i)) ∧ ¬Expresses(result, Retains(λ(x : D) . x = v(j)))
~~~

**范围**　后半的历程域允许任取记录。它提醒保存差别，尚未从知觉冲突推导出力的概念。

## 力退回自身与表现为诸质的媒介

[力与知性 ¶¶132–137，GW 9，82–85 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-136>)

> allgemeines Medium

知觉中物的一与多进入无条件的普遍者，显作力退回自身的统一和力展开为诸质自立的媒介。下例分别记下统一和展开的规定，再考察同一运动中的两项记录。

### 0783

推论　[`both_moments`](../../PhilosophyLean/HegelSpiritRight.lean#L1714)

若从每一位置都能走一步换到另一形态，则在任何起点只取当前形态都不能符合，收集起来的内容则含两种形态。

~~~text
∀(I : 𝒰) (r : I → I → Prop) (phase : I → 𝔹) . Moves(r, phase) ⟶ (∀(i : I) . ¬Fits(Immediate(r, phase, i)) ∧ (∀(b : 𝔹) . Collected(r, phase, i, b)))
~~~

**范围**　限定恰两种形态，要求可转到另一种，没有说每条边都必须改变或在物理时间中交替。

### 0784

推论　[`no_private_invariant`](../../PhilosophyLean/HegelSpiritRight.lean#L1730)

在上述可变换两面的条件下，若一项规定沿边保留且只靠目前是哪一面就能认出，那么任一处有它就处处有它。

~~~text
∀(I : 𝒰) (r : I → I → Prop) (phase : I → 𝔹) (P : I → Prop) . Moves(r, phase) ⟶ ClosedUnder(r, P) ⟶ Expresses(phase, P) ⟶ (∀(i, j : I) . P(i) ⟶ P(j))
~~~

**范围**　先有一例才推出全域成立。限定只看两面那一位，专属某一处的其他信息未在内。

### 0785

反例　[`residue`](../../PhilosophyLean/HegelSpiritRight.lean#L1742)

在带标签的两面表中，每处都可换面，从每处都能收集到两面，单凭收集结果却不能判准标签是否为真。从标签真、面假的位置不能走到标签假、面假的位置。

~~~text
Moves(Tagged, π₂) ∧ (∀(i : 𝔹 × 𝔹) (b : 𝔹) . Collected(Tagged, π₂, i, b)) ∧ ¬Expresses(Collected(Tagged, π₂), λ(i : 𝔹 × 𝔹) . π₁(i) = true) ∧ ¬Develops(Tagged, ⟨true, false⟩, ⟨false, false⟩)
~~~

**范围**　这给出第 784 项依赖的读取限制，不能据两面都出现就说力之间的一切区别已经消除。

## 激发者与被激发者的交换

[力与知性 ¶¶137–141，GW 9，85–87 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-138>)

> zur Rückkehr in sich selbst sollizitiert

使力表现的激发，接着又表现为促使力退回自身的激发。激发者起初像是从外面来的另一项，在相互作用中却同被激发者交换职分。

### 0786

推论　[`counterpart`](../../PhilosophyLean/HegelSpiritRight.lean#L1764)

若第一列每处能沿关系换到另一面，第二列在每处都与第一列相反，则第二列也每处能换面，每处出发都可收集到两面。

~~~text
∀(I : 𝒰) (r : I → I → Prop) (p, q : I → 𝔹) . Moves(r, p) ⟶ (∀(i : I) . q(i) ≠ p(i)) ⟶ Moves(r, q) ∧ (∀(i : I) (b : 𝔹) . Collected(r, q, i, b))
~~~

**范围**　两列共用同一条边且始终相反，靠两值穷尽才能传给另一列。

### 0787

反例　[`two_separate_sources`](../../PhilosophyLean/HegelSpiritRight.lean#L1777)

对每一面都找得到不同于它的另一面，却找不到一个固定的面同时异于所有面。

~~~text
(∀(i : 𝔹) . ∃(k : 𝔹) . k ≠ i) ∧ ¬(∃(k : 𝔹) . ∀(i : 𝔹) . k ≠ i)
~~~

**范围**　先分别寻找激发来源不能指定同一个对方。允许对方随之变换时，才有上一条的构造。

### 0788

概念与条件　[`reciprocal_support`](../../PhilosophyLean/HegelSpiritRight.lean#L1784)

原关系中每个对称的子关系都含在双向关系中。双向关系本身可换位。若原关系不容反向，则这种相互支持全无实例。

~~~text
∀(A : 𝒰) (r : A → A → Prop) . (∀(d : A → A → Prop) . (∀(a, b : A) . d(a, b) ⟶ r(a, b)) ⟶ (∀(a, b : A) . d(a, b) ⟶ d(b, a)) ⟶ (∀(a, b : A) . d(a, b) ⟶ Mutual(r, a, b))) ∧ (∀(a, b : A) . Mutual(r, a, b) ⟶ Mutual(r, b, a)) ∧ ((∀(a, b : A) . r(a, b) ⟶ ¬r(b, a)) ⟶ (∀(a, b : A) . ¬Mutual(r, a, b)))
~~~

**范围**　双向关系只取同一对的两向同时成立，不表示两种行为谁先谁后，亦未要求对方异于自己。

## 力的游戏中的内容差别与职分差别

[力与知性 ¶¶139–141、149，GW 9，86–87、90–91 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-140>)

> die Unterschiede selbst

一条差别关乎展开的媒介与退回的统一，另一条关乎激发与被激发。盯住一端，记录它在这两个方面的位置。交换两端，与只把一种职分改配到另一端，会给不同的结果。

### 0789

概念与条件　[`exact_invariant`](../../PhilosophyLean/HegelSpiritRight.lean#L1800)

一项规定在同时翻转两位时总被保留，恰好当仅看两位相同与否就能认出这项规定。

~~~text
∀(P : 𝔹 × 𝔹 → Prop) . (∀(q : 𝔹 × 𝔹) . P(q) ⟶ P(Reverse(q))) ↔ Expresses(Aligned, P)
~~~

**范围**　第一位读作媒介，第二位读作激发者。同时翻转两次复原，故单向保留已足够。

### 0790

推论　[`two_pairings`](../../PhilosophyLean/HegelSpiritRight.lean#L1821)

只靠同时翻转，不能从两位都肯定走到第一位否定第二位肯定。若某规定既经得住同时翻转又经得住单独翻转第二位，那么一处有它就处处有它。

~~~text
¬Develops(λ(x, y : 𝔹 × 𝔹) . y = Reverse(x), ⟨true, true⟩, ⟨false, true⟩) ∧ (∀(P : 𝔹 × 𝔹 → Prop) . (∀(q : 𝔹 × 𝔹) . P(q) ⟶ P(Reverse(q))) ⟶ (∀(q : 𝔹 × 𝔹) . P(q) ⟶ P(ChangeForm(q))) ⟶ (∀(x, y : 𝔹 × 𝔹) . P(x) ⟶ P(y)))
~~~

**范围**　第二种变换是否合于文本需要分段核对。它把仅靠换端还保留的配对差别也抹去了。

## 纯粹彼岸的空与黑暗中无所见

[力与知性 ¶¶145–147，GW 9，88–90 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-146>)

> das Innere reines Jenseits

把内里只当作现象的否定，它起初显得空。黑格尔让人想象把盲人带到一个据称丰富的世界，或把有眼者放到一片黑暗里。两例都无所见，失去区别的条件却各在一处。

### 0791

反例　[`empty_and_unseen`](../../PhilosophyLean/HegelSpiritRight.lean#L1843)

若有的项合某规定而有的不合，则可造两套前后相接的呈现和读取，终报完全相同。一套在呈现处失去区别而读取本可分辨，另一套在呈现处保留却在读取处失去。

~~~text
∀(X : 𝒰) (P : X → Prop) (a, b : X) . P(a) ⟶ ¬P(b) ⟶ (∃(empty, full, sight, blind : X → X) . (∀(x : X) . sight(empty(x)) = blind(full(x))) ∧ ¬Expresses(empty, P) ∧ Expresses(full, P) ∧ Expresses(sight, P) ∧ ¬Expresses(blind, P))
~~~

**范围**　用恒等与常值函数交换次序。这个限度检验未断言现象背后实有一套不可见内容。

## 现象中的变换和法则保留的关系

[力与知性 ¶¶149–151，GW 9，90–93 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-149>)

> die absolut wechselnde Erscheinung

法则在变动中把握安静的差别。如果说出配对关系就以为能交代某次现象中各方承担哪种职分，须先看这个关系保存了多少信息。把多条法则统一为一条，也有几种做法。

### 0792

推论　[`law_and_instance`](../../PhilosophyLean/HegelSpiritRight.lean#L1854)

两位相同在换端前后等价，单看任一位都读不出相同与否，而只看相同与否又读不出第一位是否肯定。

~~~text
[same : 𝔹 × 𝔹 → Prop ≔ λ(q : 𝔹 × 𝔹) . Aligned(q) = true] (∀(q : 𝔹 × 𝔹) . same(q) ↔ same(Reverse(q))) ∧ ¬Expresses(π₁, same) ∧ ¬Expresses(π₂, same) ∧ ¬Expresses(Aligned, λ(q : 𝔹 × 𝔹) . π₁(q) = true)
~~~

**范围**　法则式的配合和某一端的具体规定不能彼此重建。两位只是对这一小段的试读。

### 0793

推论　[`exchange_obscures_role`](../../PhilosophyLean/HegelSpiritRight.lean#L245)

只要有两个不同的项，给出一对中有哪些成员而不保留顺序，就判不出第一个位置是不是指定的甲。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ ¬Expresses(UnorderedView, λ(q : A × A) . π₁(q) = a)
~~~

**范围**　换位不改成员集合。若资料中另有主动者标记，这个反例就不再同资料。

### 0794

概念与条件　[`bundled_laws_retain_each`](../../PhilosophyLean/HegelSpiritRight.lean#L2570)

某事例符合捆在一起的法则，恰好当它逐条符合所列法则。

~~~text
∀(I, X : 𝒰) (law : I → X → Prop) (x : X) . Bundle(law, x) ↔ (∀(i : I) . law(i, x))
~~~

**范围**　Bundle 直接如此定义。合取保存各项限制，还未说明为什么它们来自同一原理。

### 0795

反例　[`general_attraction_does_not_fix_determinate_law`](../../PhilosophyLean/HegelSpiritRight.lean#L2581)

可有两个不同的量值规律，都使每对不同对象之间的吸引量为正。

~~~text
∃(first, second : 𝔹 → 𝔹 → ℕ) . GeneralAttraction(first) ∧ GeneralAttraction(second) ∧ first ≠ second
~~~

**范围**　常值一与二作证。“普遍吸引”在这里仅取正性，未纳入距离和质量怎样规定量值。

## 电力的统一与法则所列的正负两极

[力与知性 ¶152 及下文，GW 9，93–94 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-152>)

> als selbständige Momente

法则分别说出正负，力则被说成这两个环节的单纯统一。由两极相待到电力本身必然以这种差别表现，还缺少推导。下例把成对出现的条件与实际出现分开记录。

### 0796

推论　[`opposite_is_necessary_only_conditionally`](../../PhilosophyLean/HegelSpiritRight.lean#L2599)

若任一极出现都带来相反一极，则肯定极出现可推出另一极出现。也有满足这种配对规则却无一极出现的例子。

~~~text
(∀(appears : 𝔹 → Prop) . PairedAppearance(appears) ⟶ appears(true) ⟶ appears(false)) ∧ (∃(appears : 𝔹 → Prop) . PairedAppearance(appears) ∧ ¬(∃(pole : 𝔹) . appears(pole)))
~~~

**范围**　前件无人满足时规则空真。要说现实的力有所表现还须存在或发生的条件。

### 0797

反例　[`simple_force_does_not_determine_internal_pairing`](../../PhilosophyLean/HegelSpiritRight.lean#L2619)

只知两项怎样配对，判不出第一项是哪一面。只称为同一简单的力，又判不出内部配对是否一致。

~~~text
¬Expresses(Aligned, λ(q : 𝔹 × 𝔹) . π₁(q) = true) ∧ ¬Expresses(SimpleForce, λ(q : 𝔹 × 𝔹) . Aligned(q) = true)
~~~

**范围**　简单力用完全不作区分的常值来读。这个赋值本身没有任何内在结构，不能代替对力的概念的考察。

## 运动的时空区分与用力解释法则

[力与知性 ¶¶153–155，GW 9，94–95 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-153>)

> die Bewegung in Zeit und Raum

把运动分成时间和空间，或分成距离和速度，尚须说明这些环节的联系。说到用力解释法则，若本已列在法则中的差别又在力中重复一遍，运动便只显在知性所作的解释里。

### 0798

反例　[`mere_division_does_not_fix_relation`](../../PhilosophyLean/HegelSpiritRight.lean#L2634)

仅有已分作两方面的记录，判不出两方面的取值是否相同。

~~~text
¬Expresses(TwoMoments, λ(q : 𝔹 × 𝔹) . π₁(q) = π₂(q))
~~~

**范围**　TwoMoments 舍去两面各自的值。未写出具体运动，特别没有把速度当成只可取两值的量。

### 0799

推论　[`tautological_explanation_adds_no_content`](../../PhilosophyLean/HegelSpiritRight.lean#L2648)

若被称为力的谓词与被称为法则的谓词在每个事例上等价，则二者作为命题函数相等。

~~~text
∀(X : 𝒰) (law, force : X → Prop) . SameContent(law, force) ⟶ force = law
~~~

**范围**　用命题外延与函数外延。没有判定解释活动对理解者全无改变，也没有把任何同外延的概念在意义上等同。

## 颠倒世界中差别的内在变换

[力与知性 ¶¶156–160，GW 9，96–99 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-158>)

> dieser verkehrten Welt

从静止的法则领域转到其中的变换，出现同名者与自己不等、异名者彼此相合的说法。若只另摆一个世界来安放相反性质，差别仍在两边的现成东西之间。惩罚的例子尤其要看一种运动怎样在恢复中止息。

### 0800

推论　[`second_law_reverses_and_returns`](../../PhilosophyLean/HegelSpiritRight.lean#L3135)

若第二法则规定对每一值都取它的相反值，则一步异于自身，连做两次回到原值。

~~~text
∀(turn : 𝔹 → 𝔹) . SecondLaw(turn) ⟶ (∀(b : 𝔹) . turn(b) ≠ b ∧ turn(turn(b)) = b)
~~~

**范围**　取值限于两项，运算逐点给定。任一较宽的转化关系没有自动取得周期二。

### 0801

反例　[`inversion_does_not_choose_two_worlds`](../../PhilosophyLean/HegelSpiritRight.lean#L3149)

有一种反转和两份不同的世界安排，两份都满足所定义的相容条件。

~~~text
∃(turn, first, second : 𝔹 → 𝔹) . CompatiblePresentation(first, turn) ∧ CompatiblePresentation(second, turn) ∧ first ≠ second
~~~

**范围**　相容的定义完全没有使用安排参数。这只暴露规定不足，未证明两种实质解释都能合于黑格尔的行文。

**相关校读证明**　[PhG.oppositeSides](../companion/PhG.md#s5)

### 0802

概念与条件　[`punishment_restores_and_ends_its_own_motion`](../../PhilosophyLean/HegelSpiritRight.lean#L3172)

任何起态一经处置都到平复态，重复处置也不给出新状态。

~~~text
∀(s : LegalMotion) . settle(s) = settled ∧ settle(settle(s)) = settle(s)
~~~

**范围**　处置是常值，已把成功和止息写进去。没有表示侵害、复仇、法同自身的恢复关系。

## 在区别中与自己相关

[力与知性 ¶¶160–165，GW 9，98–103 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-164>)

> in dem inneren Unterschiede

黑格尔要求把差别放在统一自身里考察。接下来的困难是，知性在解释时所做的分别与复归，何时对它自己也成为对象。把这种运动写成翻转，能给出什么，还缺什么。

### 0803

例证　[`bool_internal_difference`](../../PhilosophyLean/HegelSpiritRight.lean#L3182)

在两值域上，取相反值处处有别且做两次复原，符合这里的内在差别条件。

~~~text
InternalDifference(opposite)
~~~

**范围**　定义只取无不动点的对合。没有表达每一项须经另一项才有其自身规定。

### 0804

反例　[`bare_unity_loses_which_opposite`](../../PhilosophyLean/HegelSpiritRight.lean#L3189)

若两端只留下同一个统一标记，就不能据此指出处在哪一端。

~~~text
¬Expresses(bareUnity, λ(b : 𝔹) . b = true)
~~~

**范围**　失去差别由常值映射造成。要保留有区别的统一需要更多结构。

### 0805

反例　[`internal_difference_does_not_yet_give_reflection`](../../PhilosophyLean/HegelSpiritRight.lean#L3207)

同一反转既能配上未觉察标记也能配上觉察标记，两标记有别。

~~~text
ReflectiveReading(false, opposite) ∧ ReflectiveReading(true, opposite) ∧ false ≠ true
~~~

**范围**　ReflectiveReading 没有使用觉察参数。因而这里只说明现有公式没有回答反思如何发生。

### 0806

例证　[`distinguished_positions_same_subject`](../../PhilosophyLean/HegelSpiritRight.lean#L3220)

可以有两个不同的位置，主体却相同。

~~~text
∃(a, b : SelfPosition) . a ≠ b ∧ subject(a) = subject(b)
~~~

**范围**　位置由不同极标记，主体域只有一项。没有给出由知性活动到主体自知的过渡理由。

## “我就是我”的同语反复与对象的独立性

[自我意识 ¶¶166–168，GW 9，103–105 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-167>)

> Tautologie des: Ich bin Ich

若区别一经出现便直接消失，留下“我就是我”，自身的确定性还没有经由一个有独立面貌的对象来实现。此前感性世界的规定仍作为环节在场，自我意识面对自己和眼前的对象。

### 0807

推论　[`tautology_has_no_existing_difference`](../../PhilosophyLean/HegelSpiritRight.lean#L3894)

没有一个项在同一相等意义下既与给定项不同又等于它。

~~~text
∀(A : 𝒰) (a : A) . ¬(∃(x : A) . x ≠ a ∧ x = a)
~~~

**范围**　只排除把区别与同一写成同一层上的矛盾。第 806 项已把位置和主体分开。

### 0808

例证　[`two_objects_of_desire`](../../PhilosophyLean/HegelSpiritRight.lean#L3909)

给定一个对象和一个主体，可以分别给谓词使前者算作直接对象、后者算作本质。

~~~text
∀(A, O : 𝒰) (o : O) (a : A) . ∃(immediate : O → Prop) (essence : A → Prop) . immediate(o) ∧ essence(a)
~~~

**范围**　两谓词均可恒真，甚至两域也不必互异。这里容纳了两个称谓，没有给出欲望如何把它们联系起来。

## 生命的形态、解体与作为类的对象

[自我意识 ¶¶168–174，GW 9，105–107 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-170>)

> Die selbständigen Glieder

有区别的形体各有存续，又在生命过程中被消解。这个过程在解体中重新作出区分。黑格尔由此转到类的统一，它以这个循环为对象，在自我意识中才成为自觉的统一。

### 0809

概念与条件　[`life_cycle_reverses`](../../PhilosophyLean/HegelSpiritRight.lean#L3921)

按生命循环的定义，每处有向外的成形恰好当有指向它的消解，有向外的消解恰好当有指向它的成形。

~~~text
∀(S : 𝒰) (shape, dissolves : S → S → Prop) . LifeCycle(shape, dissolves) ⟶ (∀(x : S) . ((∃(y : S) . shape(x, y)) ↔ (∃(y : S) . dissolves(y, x))) ∧ ((∃(y : S) . dissolves(x, y)) ↔ (∃(y : S) . shape(y, x))))
~~~

**范围**　原定义已逐项要求两式。它只匹配有没有某条边，未要求同一对相互逆转，两个空关系也满足。

**相关校读证明**　[PhG.cyclesWithoutReversal](../companion/PhG.md#s6)

## 欲望的对象须在场

[自我意识 ¶¶174–175，GW 9，107–108 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-174>)

> daß dies Aufheben sei

自我意识以取消独立的对象来取得自身的确定性。要取消它，须先有这个对象。满足使这一依赖关系显现出来。

### 0810

推论　[`desire_depends_on_its_object`](../../PhilosophyLean/HegelSpiritRight.lean#L3931)

若取消一个对象总要有这个对象，则满足恰好在确有一个对象被取消时发生。这里以取消一个在场对象来表示欲望的满足。

~~~text
∀(O : 𝒰) (present, cancelled : O → Prop) . (∀(o : O) . cancelled(o) ⟶ present(o)) ⟶ (Satisfaction(present, cancelled) ↔ (∃(o : O) . cancelled(o)))
~~~

**范围**　第 175 段用「要有这种取消，就得有这个他物」说明满足对对象的依赖。定义只取这里的满足。

## 欲望在满足中经验到对象的独立

[自我意识 ¶¶175–177，GW 9，107–109 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-175>)

> Selbständigkeit seines Gegenstandes

自我意识在取消对象之后重新产生对象和欲望。要得到满足，对象自身须实施否定，又能在否定中保持独立。到此处黑格尔才说，自我意识只在另一个自我意识中得到满足。

### 0811

推论　[`independent_object_regenerates`](../../PhilosophyLean/HegelSpiritRight.lean#L3937)

设欲望由取消在场的对象得到满足，并且每次取消之后欲望又生，也又有对象。于是欲望复起，先前有对象在场并被取消，后来又有对象。

~~~text
∀(O : 𝒰) (present, cancelled, later : O → Prop) (desire : Prop) . Satisfaction(present, cancelled) ⟶ (∀(o : O) . cancelled(o) ⟶ desire ∧ (∃(y : O) . later(y))) ⟶ desire ∧ (∃(x, y : O) . present(x) ∧ cancelled(x) ∧ later(y))
~~~

**范围**　再生产对象和欲望是第 175 段给出的条件。先后的对象各有一个量词，原句没有规定两者在数上同一。

### 0812

反例　[`another_is_not_already_recognition`](../../PhilosophyLean/HegelSpiritRight.lean#L3962)

即使面前有一个不同的人，也可有一种承认关系使二人没有相互承认。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(recognizes : A → A → Prop) . ¬MutualRecognition(recognizes, a, b))
~~~

**范围**　例中各自只承认自己。另一主体的存在与彼此承认的活动须分开说。

### 0813

推论　[`consumed_is_not_yet_self_negating`](../../PhilosophyLean/HegelSpiritRight.lean#L3950)

若被消费就不再在场，那么没有一物能在场、已被消费又同时自行否定。

~~~text
∀(O : 𝒰) (present, consumed, negates : O → Prop) . (∀(o : O) . consumed(o) ⟶ ¬present(o)) ⟶ ¬(∃(o : O) . present(o) ∧ consumed(o) ∧ negates(o))
~~~

**范围**　只用前两项冲突就得结论。第三项可任取，因而公式还未说明何种对象能作这种否定。

## 承认中的双向行动与随后出现的不对等

[自我意识 A，¶¶178–185，GW 9，109–110 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-178>)

> für ein Anderes an und für sich

对方也为自己而存在，我对它所做的事还要由它自己去做。黑格尔把双方各自对自己和对对方的行动交织起来，随后却先呈现一个承认、一个被承认的不等局面。

### 0814

概念与条件　[`recognition_requires_both`](../../PhilosophyLean/HegelSpiritRight.lean#L3971)

甲乙相互承认恰好当甲承认乙且乙承认甲。

~~~text
∀(A : 𝒰) (recognizes : A → A → Prop) (a, b : A) . MutualRecognition(recognizes, a, b) ↔ recognizes(a, b) ∧ recognizes(b, a)
~~~

**范围**　双向是定义。没有展出承认者还须看到自己的行动也是对方的行动。

**相关校读证明**　[PhG.mutualUnseen](../companion/PhG.md#s7) · [PhG.noticeEach](../companion/PhG.md#s8)

### 0815

例证　[`unequal_appearance`](../../PhilosophyLean/HegelSpiritRight.lean#L3990)

对两个不同的人，可安排甲承认乙、乙却不承认甲，于是二人没有相互承认。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(recognizes : A → A → Prop) . recognizes(a, b) ∧ ¬recognizes(b, a) ∧ ¬MutualRecognition(recognizes, a, b))
~~~

**范围**　存在这样一种关系尚不说明争斗何以形成主奴关系。

## 拿性命担保自身的结果

[自我意识 A，¶¶186–189，GW 9，110–112 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-188>)

> Bewährung aber durch den Tod

双方各以性命担保自己能脱离直接的生命。一旦到死亡，彼此失去了可以通过对方回到自身的两个端项。第 189 段因而把生命也列为自我意识的本质环节。

### 0816

推论　[`death_defeats_recognition`](../../PhilosophyLean/HegelSpiritRight.lean#L4006)

若乙已不活，甲乙间就不具备这份定义中的承认条件。

~~~text
∀(A : 𝒰) (alive : A → Prop) (recognizes : A → A → Prop) (a, b : A) . ¬alive(b) ⟶ ¬RecognitionAvailable(alive, recognizes, a, b)
~~~

**范围**　可用的承认定义为双方活着又双向承认。此处不讨论记忆中先前的承认。第 823 项另从施行者须活着来证。

## 主人、服役者与物的中介

[自我意识 A，¶¶190–193，GW 9，112–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-190>)

> Der Herr ist das für sich seiende Bewußtsein

主人借服役者与物发生关系，物的独立一面留给后者去加工，他自己得到享用。给他确证的意识又恰好被他当作不独立者，所得承认因而同主人要求的独立性不相称。

### 0817

推论　[`mediated_enjoyment`](../../PhilosophyLean/HegelSpiritRight.lean#L4031)

设主人享用某物，所享用的都经过服役者的加工，物在加工中对服役者仍有独立性。于是就此次享用，可以指出经他加工、为这次享用作中介而对他仍有独立性的物。

~~~text
∀(O : 𝒰) (enjoys, works, resists : O → Prop) (via : O → O → Prop) (o : O) . enjoys(o) ⟶ (∀(x : O) . enjoys(x) ⟶ (∃(y : O) . via(x, y) ∧ works(y))) ⟶ (∀(y : O) . works(y) ⟶ resists(y)) ⟶ (∃(y : O) . via(o, y) ∧ works(y) ∧ resists(y))
~~~

**范围**　第 190 段还说主人也通过物与服役者发生关系。此式只写通过服役者而及于物的这一重中介。via 连接物在享用和加工中的两个规定。

**相关校读证明**　[PhG.workAsMiddle](../companion/PhG.md#s9) · [PhG.workedObject](../companion/PhG.md#s10)

### 0818

推论　[`dependent_confirmation`](../../PhilosophyLean/HegelSpiritRight.lean#L4041)

在这段主奴关系内，若主人确实得到确证，而作出这份确证的意识都不独立，则确有不独立的意识给他确证，这份确证没有来自独立的意识。

~~~text
∀(A : 𝒰) (confirms, independent : A → Prop) . (∃(s : A) . confirms(s)) ⟶ (∀(s : A) . confirms(s) ⟶ ¬independent(s)) ⟶ (∃(s : A) . confirms(s) ∧ ¬independent(s)) ∧ ¬(∃(s : A) . confirms(s) ∧ independent(s))
~~~

**范围**　量词只及第 192 段所述关系中的确证。给出这种确证的意识如何成了不独立的意识，要回看争斗和服役的过程。

## 劳动延缓对象的消逝，使活动的形式持存

[自我意识 A，¶¶194–196，GW 9，114–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-195>)

> Das Gefühl der absoluten Macht

欲望得到满足，对象随即消逝。劳动把这种消逝延缓，活动的形状留在对象中，劳动者才有机会在异己对象里看到自己。赋形也取消原来同自己对立的形状，意识曾为之战栗的异己力量，如今在自己的活动中呈现。

### 0819

推论　[`consumption_cannot_leave_form`](../../PhilosophyLean/HegelSpiritRight.lean#L4051)

若被消费就不再在场，且凡被塑形者全被消费，则不存在既已塑形又还在场的对象。

~~~text
∀(O : 𝒰) (present, consumed, formed : O → Prop) . (∀(o : O) . consumed(o) ⟶ ¬present(o)) ⟶ (∀(o : O) . formed(o) ⟶ consumed(o)) ⟶ ¬LastingForm(present, formed)
~~~

**范围**　第二个条件把塑形全数落在消耗上。结论只查反面情形，尚未给出持存的成品。

**相关校读证明**　[PhG.enduringAndRecognized](../companion/PhG.md#s18)

### 0820

推论　[`fear_service_formation_are_jointly_required`](../../PhilosophyLean/HegelSpiritRight.lean#L4061)

设在自己的活动中重新找到自己，需要为整个存在而恐惧，需要这种震动贯彻到现实生活，还需要自身的活动向自己显现。若贯彻到生活需要服役，活动显现需要赋形，则这种反思需要恐惧、服役和赋形。

~~~text
∀(reflection, fear, service, forming, lived, visible : Prop) . (reflection ⟶ fear) ⟶ (reflection ⟶ lived) ⟶ (reflection ⟶ visible) ⟶ (lived ⟶ service) ⟶ (visible ⟶ forming) ⟶ reflection ⟶ fear ∧ service ∧ forming
~~~

**范围**　第 196 段明说必要。此处把服役和赋形各自的作用列成条件，未给出充分性。

**相关校读证明**　[PhG.discipline](../companion/PhG.md#s17)

## 从双向行动反查单边承认

[自我意识 A，¶¶178–192，GW 9，109–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-184>)

> Spiel der Kräfte

承认一段回指力的游戏，又要求双方对各自的活动有意识。下列模型只记录行动方向，检查把双方写成无序的一对时丢失的内容。

### 0821

推论　[`mutual_maximal`](../../PhilosophyLean/HegelSpiritRight.lean#L260) · [C13](../../READINGS.md#c13)

若候选关系只收进实际的承认且每一对都可换位，那么候选的每一对都已双向承认。

~~~text
∀(A : 𝒰) (r, d : A → A → Prop) . (∀(a, b : A) . d(a, b) ⟶ r(a, b)) ⟶ (∀(a, b : A) . d(a, b) ⟶ d(b, a)) ⟶ (∀(a, b : A) . d(a, b) ⟶ Mutual(r, a, b))
~~~

**范围**　给的是包含方向。双向关系自身也在原关系内且可换位，才合成“最大”一说。没有把任意对称关系算成承认。

### 0822

推论　[`one_sided`](../../PhilosophyLean/HegelSpiritRight.lean#L268) · [C14](../../READINGS.md#c14)

若甲承认乙而乙不承认甲，则不成立双向承认，且从不计次序的成员集合无法判定第一人是否承认第二人。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (a, b : A) . r(a, b) ⟶ ¬r(b, a) ⟶ ¬Mutual(r, a, b) ∧ ¬Expresses(UnorderedView, λ(q : A × A) . r(π₁(q), π₂(q)))
~~~

**范围**　同一对换位后成员不变、行动却不同。题中的一方施行承认仍然保留。

### 0823

推论　[`death_breaks_recognition`](../../PhilosophyLean/HegelSpiritRight.lean#L275) · [C15](../../READINGS.md#c15)

若施行承认的必须活着，乙不活便不能同甲双向承认。

~~~text
∀(A : 𝒰) (alive : A → Prop) (r : A → A → Prop) . (∀(a, b : A) . r(a, b) ⟶ alive(a)) ⟶ (∀(a, b : A) . ¬alive(b) ⟶ ¬Mutual(r, a, b))
~~~

**范围**　只用乙不能再实施指向甲的那一边。另一方向及先前记录没有被一并否认。

## 在作品中认出自己的形式

[自我意识 A 末，¶¶194–196，GW 9，114–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-196>)

> Ohne die Zucht des Dienstes

成形的物使劳动者能在自身以外认出自己的活动。若恐惧只震动一部分存在，黑格尔说，这种本领仍只支配某些东西。下文分别检验认出形式和本领所及的范围。

### 0824

推论　[`labour_preserves_form`](../../PhilosophyLean/HegelSpiritRight.lean#L281)

设劳动者赋予物以形式 x，由他赋予的形式能保存下来，而他能在这样保存下来的形式中认出自己的活动。则有一个形式，既由他赋予，又持续存在，并且为他认作自己的活动。

~~~text
∀(X, A : 𝒰) (gives : A → X → Prop) (remains : X → Prop) (own : A → X → Prop) (a : A) (x : X) . gives(a, x) ⟶ (∀(y : X) . gives(a, y) ⟶ remains(y)) ⟶ (∀(y : X) . gives(a, y) ⟶ remains(y) ⟶ own(a, y)) ⟶ (∃(y : X) . gives(a, y) ∧ remains(y) ∧ own(a, y))
~~~

**范围**　量词所指是这里劳动给予物的形式。能在成形的物中认出自己已作前提。第 196 段还写到，赋形也取消了原来同自己相对的形状。

### 0825

推论　[`skill_over_some_is_not_universal`](../../PhilosophyLean/HegelSpiritRight.lean#L5190)

若确有 a 能够驾驭的东西，也有 a 不能驾驭的东西，就可找出相异的两项，一项能驾驭，一项不能，因而这本领未及全部。

~~~text
∀(A, O : 𝒰) (masters : A → O → Prop) (a : A) . (∃(o : O) . masters(a, o)) ⟶ (∃(o : O) . ¬masters(a, o)) ⟶ (∃(x, y : O) . masters(a, x) ∧ ¬masters(a, y) ∧ x ≠ y) ∧ ¬(∀(o : O) . masters(a, o))
~~~

**范围**　第 196 段末所说的技能有其所能，也有其所限。用对象范围表示这层限制。

### 0826

推论　[`partial_fear`](../../PhilosophyLean/HegelSpiritRight.lean#L5199)

设为整个存在而恐惧时，意识中一切原先固定的规定都动摇。若 a 有些固定的规定已动摇，有些仍未动摇，则 a 确有固定的规定动摇了，恐惧尚未触及他的整个存在。

~~~text
∀(A, D : 𝒰) (fixed, shaken : A → D → Prop) (a : A) (whole : A → Prop) . (∀(p : A) . whole(p) ⟶ (∀(d : D) . fixed(p, d) ⟶ shaken(p, d))) ⟶ (∃(d : D) . fixed(a, d) ∧ shaken(a, d)) ⟶ (∃(d : D) . fixed(a, d) ∧ ¬shaken(a, d)) ⟶ (∃(d : D) . fixed(a, d) ∧ shaken(a, d)) ∧ ¬whole(a)
~~~

**范围**　第 194 段说为整个存在而恐惧。全称量词管的是意识中原先固定的规定。第 196 段说，尚有未动摇之处便仍依附于特定存在。

## 从成形的物到思维中的自由

[自我意识 B，¶¶197–201，GW 9，116–119 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-197>)

> Dem selbständigen Selbstbewußtsein

服役的意识在物中见到自己赋予的形式，在主人身上见到作为意识的自为存在。在概念里，把握对象的思想又是我自己的活动。斯多亚主义由此说人在王座上和锁链中都能自由。要说出何者真实、何者善，到了第 200 段还须看思维对内容能作出哪些规定。

### 0827

推论　[`form_for_us`](../../PhilosophyLean/HegelSpiritRight.lean#L5210)

设形式见于成形的物，自为存在见于主人。若形式和自为存在是同一的，便有同一内容两处都能见到，对这两者应用任一谓词也会得到同样的真值。

~~~text
∀(C : 𝒰) (form, self : C) (inThing, inLord : C → Prop) . inThing(form) ⟶ inLord(self) ⟶ form = self ⟶ (∃(c : C) . inThing(c) ∧ inLord(c)) ∧ (∀(description : C → Prop) . description(form) ↔ description(self))
~~~

**范围**　同一是第 197 段「对我们或自在地」给出的前提。形式化采用相等代换。服役意识此时仍把两者分开。

### 0828

推论　[`owned_concept_is_not_alien`](../../PhilosophyLean/HegelSpiritRight.lean#L5228)

若对某人而言概念之为异己恰等于它不属自己，那么属自己的概念对他不异己。

~~~text
∀(A, C : 𝒰) (owns, alien : A → C → Prop) (a : A) (c : C) . ConceptualFreedom(owns, alien, a) ⟶ owns(a, c) ⟶ ¬alien(a, c)
~~~

**范围**　作为前提的自由定义已使两个谓词互补。还须展开思维怎样在对象中与自身相处。

### 0829

推论　[`stoic_freedom`](../../PhilosophyLean/HegelSpiritRight.lean#L289)

设 a 身在服役的依附处境，b 不在此处境，二者都在思维中行使自由。于是思维中的自由在这两种处境中都有，仅从它的行使推不出处境上已经脱离依附。

~~~text
∀(A : 𝒰) (thinking, dependent : A → Prop) (a, b : A) . dependent(a) ⟶ ¬dependent(b) ⟶ thinking(a) ⟶ thinking(b) ⟶ (∃(x : A) . thinking(x) ∧ dependent(x)) ∧ (∃(x : A) . thinking(x) ∧ ¬dependent(x)) ∧ ¬(∀(x : A) . thinking(x) ⟶ ¬dependent(x))
~~~

**范围**　第 199 段说「在王座上如同在锁链中」。dependent 只记后者的依附处境，thinking 取这里退回思想的自由活动之义。

### 0830

推论　[`constant_criterion_has_no_determinate_contrast`](../../PhilosophyLean/HegelSpiritRight.lean#L5237)

若准则对一切内容都给出相同判值，则不能在一处肯定、另一处否定。

~~~text
∀(C : 𝒰) (criterion : C → 𝔹) . (∀(x, y : C) . criterion(x) = criterion(y)) ⟶ (∀(x, y : C) . ¬(criterion(x) = true ∧ criterion(y) = false))
~~~

**范围**　抽象等于处处同值是检验的设定。何以一般的思维形式单独不能给出具体标准，不能只靠这项设定回答。

### 0831

例证　[`abstraction_can_preserve_arbitrary_content`](../../PhilosophyLean/HegelSpiritRight.lean#L5247)

任给一种内容划分，总能指定一个“思想”谓词逐项同它相合。

~~~text
∀(C : 𝒰) (content : C → Prop) . ∃(thought : C → Prop) . ∀(c : C) . thought(c) ↔ content(c)
~~~

**范围**　照录即可。外来的内容可以原样留下，但这里没有从思维的一般规定中生出这些区别。

## 怀疑者既说差别无效又实际按差别行动

[自我意识 B，¶¶202–206，GW 9，119–122 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-205>)

> Das skeptische Selbstbewußtsein

怀疑主义让此前抽象的否定自由在一项一项否定中实现。意识确知自身的自由，又不断发现自己在看、在听、在依偶然处境行动。一端安静自同，一端在变，哪一项说法以何为对象尤其要分清。

### 0832

推论　[`self_negation_supplies_the_act`](../../PhilosophyLean/HegelSpiritRight.lean#L5257)

若某人否定的内容恰是所有固定规定，那么每一固定规定都会被他否定。

~~~text
∀(A, C : 𝒰) (denies : A → C → Prop) (fixed : C → Prop) (a : A) . SelfNegation(denies, fixed, a) ⟶ (∀(c : C) . fixed(c) ⟶ denies(a, c))
~~~

**范围**　取双条件的一向。它把行动归给怀疑者，未把对规定的否定自动变为他也否定自己。

### 0833

推论　[`nullity_of_every_present_act_conflicts_with_performance`](../../PhilosophyLean/HegelSpiritRight.lean#L5266)

若确有当下的活动，凡当下活动都无效，无效者又都不能当下发生，便有矛盾。

~~~text
∀(A : 𝒰) (present, null : A → Prop) (a : A) . present(a) ⟶ (∀(x : A) . present(x) ⟶ null(x)) ⟶ (∀(x : A) . null(x) ⟶ ¬present(x)) ⟶ ⊥
~~~

**范围**　最后一步把有效性问题换成发生问题。若承认活动发生而否认它有真理性，这一前提不能照用。

### 0834

推论　[`unchanging_and_changed_are_incompatible`](../../PhilosophyLean/HegelSpiritRight.lean#L5276)

若对任两处境主体的状态都相同，又给出两处状态不同，则矛盾。

~~~text
∀(A, C : 𝒰) (state : A → C) (x, y : A) . Unchanging(state) ⟶ state(x) ≠ state(y) ⟶ ⊥
~~~

**范围**　只考察同一状态描述。安静的自我确定与变易的经验若分属不同规定，须另查两者的关系。

### 0835

概念与条件　[`oscillation_can_return_without_rest`](../../PhilosophyLean/HegelSpiritRight.lean#L5283)

若每项两转复原且无一项一转后不变，则在每项上回复与不停驻两种性质兼有。

~~~text
∀(C : 𝒰) (turn : C → C) . (∀(c : C) . turn(turn(c)) = c) ⟶ (∀(c : C) . turn(c) ≠ c) ⟶ (∀(c : C) . turn(turn(c)) = c ∧ turn(c) ≠ c)
~~~

**范围**　这是两条全称式逐点合并。如何从一次否定转到另一次，尚未有发生机制。

### 0836

推论　[`skeptical_split`](../../PhilosophyLean/HegelSpiritRight.lean#L299)

若在某事上言辞否定而行动肯定，则把言辞与行动当作两端来检验时不能逐项符合。

~~~text
∀(X : 𝒰) (speech, practice : X → Prop) (x : X) . ¬speech(x) ⟶ practice(x) ⟶ ¬Fits(mk(speech, practice))
~~~

**范围**　同一事项的指认很关键。该例只给不合的见证，没有推出一方必真。

## 不幸意识在克服个别性的努力中重新遇到自己

[自我意识 B，¶¶207–212，GW 9，122–124 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-209>)

> ein Kampf gegen einen Feind

两种相冲的意识被带进一个意识，它把自己看作变易而不本质的个别者，把不变者看作本质。努力摆脱个别的正是这个个别意识，因而它还会在这种努力中发现自己。

### 0837

推论　[`victory_can_be_defeat`](../../PhilosophyLean/HegelSpiritRight.lean#L5291)

若这一方仍属可变者，任何取胜者都必须不再可变，又说这一方已经取胜，便有矛盾。

~~~text
∀(A : 𝒰) (mutable, wins : A → Prop) (a : A) . mutable(a) ⟶ (∀(x : A) . wins(x) ⟶ ¬mutable(x)) ⟶ wins(a) ⟶ ⊥
~~~

**范围**　胜利的定义已排除可变性。未表示胜利这次活动本身怎样使个别者重新出现。

### 0838

校读　[`opposition_does_not_supply_identification`](../../PhilosophyLean/HegelSpiritRight.lean#L5298)

若给定对立，则可保留对立并说，认同或者不认同。

~~~text
∀(A : 𝒰) (opposed, identified : A → Prop) (a : A) . opposed(a) ⟶ opposed(a) ∧ (identified(a) ∨ ¬identified(a))
~~~

**范围**　后半是经典排中律，对任何谓词都成立。它没有证明同一前提下两种情况分别可行。若要主张未决定，仍须两种见证。

**相关校读证明**　[PhG.opposedAndIdentified](../companion/PhG.md#s11)

### 0839

推论　[`past_location_does_not_make_present`](../../PhilosophyLean/HegelSpiritRight.lean#L5315)

若给定对象曾在另一时刻出现，而且出现只能在那一刻，则它当时出现、现在不出现。

~~~text
∀(O : 𝒰) (atTime : O → ℕ → Prop) (o : O) (past, now : ℕ) . past ≠ now ⟶ atTime(o, past) ⟶ (∀(t : ℕ) . atTime(o, t) ⟶ t = past) ⟶ atTime(o, past) ∧ ¬atTime(o, now)
~~~

**范围**　时刻只须不同，未规定何者早。对显现限制到唯一时刻是附加的读法。

## 生命的坟墓与不可寻回的活的在场

[自我意识 B，¶¶212–218，GW 9，123–126 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-217>)

> das Grab seines Lebens

不变者具有个别形象，一度可以在此时此地寻找。意识寻到生命的坟墓，寻得的当下痕迹却不能给它所求的活的在场。

### 0840

推论　[`traceToday`](../../PhilosophyLean/HegelSpiritRight.lean#L6606)

若所寻者只在确定的过去时刻在场，坟墓今日在场，则坟墓不同于所寻者，没有与他同一而今日在场的项。

~~~text
∀(X : 𝒰) (located : X → ℕ → Prop) (past, now : ℕ) (x, grave : X) . past < now ⟶ located(x, past) ⟶ (∀(t : ℕ) . located(x, t) ⟶ t = past) ⟶ located(grave, now) ⟶ grave ≠ x ∧ ¬(∃(y : X) . y = x ∧ located(y, now))
~~~

**范围**　现在明确要求过去早于现在。两者在场时间已作输入，并未用坟墓证明一切关于不变者的断言。

## 感恩、舍弃自己的决定与执著于个别

[自我意识 B，¶¶219–230，GW 9，126–131 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-223>)

> das dankende Anerkennen

意识把劳动所得归谢于赐予者，感谢却仍是一件自己做出的事。它愈敌视自己的个别生命，还可能愈把心放在它上面。接着出现一个中介，个人把决定交给他，牵涉的还有所得和享用。

### 0841

推论　[`thanksAndCounsel`](../../PhilosophyLean/HegelSpiritRight.lean#L6619)

若凭作品能辨出行动者，则两人归谢同一赐予者，记录仍可分。听从同一建议又各自保留作品，结果也可分。若所留作品也换成同一件，则结果相同。

~~~text
∀(A, X, Y : 𝒰) (work : A → Y) (mark : Y → A) . (∀(a : A) . mark(work(a)) = a) ⟶ (∀(a, b : A) . a ≠ b ⟶ (∀(advice : X) (choose : A → X) (donor : A) . ⟨a, donor⟩ ≠ ⟨b, donor⟩ ∧ following(advice, ⟨choose(a), work(a)⟩) ≠ following(advice, ⟨choose(b), work(b)⟩) ∧ following(advice, ⟨choose(a), work(b)⟩) = following(advice, ⟨choose(b), work(b)⟩)))
~~~

**范围**　听从只替换选择这一位。作品保留还是交出会改变可读出的内容，未穷尽中介对双方的作用。

### 0842

推论　[`fixation`](../../PhilosophyLean/HegelSpiritRight.lean#L6630)

若起初注意某物，注意就反对，反对又使下一刻继续注意，那么没有一个起点可保证此后都不注意。

~~~text
∀(attend, oppose : ℕ → Prop) . attend(0) ⟶ (∀(t : ℕ) . attend(t) ⟶ oppose(t)) ⟶ (∀(t : ℕ) . oppose(t) ⟶ attend(t + 1)) ⟶ ¬(∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ ¬attend(t))
~~~

**范围**　两条心理联系是假设。结论说不断延续的可能结构，未把否定某物一概说成执著。

### 0843

概念与条件　[`adviceRange`](../../PhilosophyLean/HegelSpiritRight.lean#L6645)

人人依各自所听而得相同建议，恰好当建议函数在所有确实有人听取的输入上都给出同一回答。

~~~text
∀(A, X, Y : 𝒰) (hear : A → X) (counsel : X → Y) . (∀(a, b : A) . counsel(hear(a)) = counsel(hear(b))) ↔ (∀(x, y : X) . (∃(a : A) . hear(a) = x) ⟶ (∃(b : A) . hear(b) = y) ⟶ counsel(x) = counsel(y))
~~~

**范围**　范围是意见的实际来源。没有对从来无人听取的意见作要求。

### 0844

反例　[`distinctAdviser`](../../PhilosophyLean/HegelSpiritRight.lean#L6653)

可使每人的意见来源都是别人，按来源原样给出的建议却没有人人相同。

~~~text
∃(hear : 𝔹 → 𝔹) . (∀(a : 𝔹) . hear(a) ≠ a) ∧ ¬(∀(a, b : 𝔹) . id(hear(a)) = id(hear(b)))
~~~

**范围**　两人互换作来源。交出个人决定并不保证意见呈现为普遍意志，须交代中介的资格。

## 理性确信自己是一切实在

[理性开头及观察的理性，¶¶231–240，GW 9，132–138 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-231>)

> die Gewißheit, alle Wahrheit zu sein

从不幸意识的中介经过来，意识把自身确信为全部实在。黑格尔指出，抽去这段来路而径直断言这种确定性，就会遇到同样直接的相反确信。随后还须由简单的范畴表现出一切差别。

### 0845

反例　[`twoCertainties`](../../PhilosophyLean/HegelSpiritRight.lean#L6661)

若一项规定在前者有而后者无，则仅据历程末项不能判定是否曾有这规定，也没有总报同一值却对已有和没有都判得对的判词。

~~~text
∀(X : 𝒰) (p : X → Prop) (first, last : X) . p(first) ⟶ ¬p(last) ⟶ ¬Expresses(result, Retains(p)) ∧ ¬(∃(verdict : X → 𝔹) . (∀(x : X) . p(x) ⟶ verdict(x) = true) ∧ (∀(x : X) . ¬p(x) ⟶ verdict(x) = false) ∧ (∀(x, y : X) . verdict(x) = verdict(y)))
~~~

**范围**　两次检验分别丢掉经历和丢掉当前差别。没有把两种哲学立场本身规定成一真一假。

### 0846

推论　[`abstractMine`](../../PhilosophyLean/HegelSpiritRight.lean#L6671)

若每样东西都只得同一个“我的”标记，任何能从这标记读出的细节也处处相同。

~~~text
∀(X, Y, Z : 𝒰) (mine : X → Y) . (∀(x, y : X) . mine(x) = mine(y)) ⟶ (∀(detail : X → Z) . (∃(obtainDetail : Y → Z) . ∀(x : X) . obtainDetail(mine(x)) = detail(x)) ⟶ (∀(a, b : X) . detail(a) = detail(b)))
~~~

**范围**　该模型以常值代表抽象归己。要展出范畴的多样规定必须允许更多内容。

## 描述、标志与法则的观察

[观察自然 ¶¶245–250，GW 9，139–143 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-246>)

> die Merkmale

拿某个特征辨别事物，先遇到哪些差别才算重要，又遇到特征会随处境而变。观察还要从已经看见的事例走到有普遍意义的法则。

### 0847

反例　[`changingMark`](../../PhilosophyLean/HegelSpiritRight.lean#L6681)

可让一个环境里的标志足以辨认每件东西，换环境后各自的标志都变，因而在这两值例中没有跨环境只看标志的读法。

~~~text
∃(mark : 𝔹 → 𝔹 → 𝔹) . (∀(a, b : 𝔹) . mark(false, a) = mark(false, b) ↔ a = b) ∧ (∀(a : 𝔹) . mark(true, a) ≠ mark(false, a)) ∧ ¬(∃(read : 𝔹 → 𝔹) . ∀(c, a : 𝔹) . read(mark(c, a)) = a)
~~~

**范围**　两组各自可以分辨，混在一起却有同标异物。没有概括为一切变动都妨碍识别。

### 0848

反例　[`observation_not_necessity`](../../PhilosophyLean/HegelSpiritRight.lean#L309)

只要有一项未检验，就有一种性质在全部已检项成立却不遍及全域。

~~~text
∀(X : 𝒰) (tested : X → Prop) (x : X) . ¬tested(x) ⟶ (∃(holds : X → Prop) . (∀(y : X) . tested(y) ⟶ holds(y)) ∧ ¬(∀(y : X) . holds(y)))
~~~

**范围**　可直接取“受过检验”为性质。尚未触及法则以概念把握必然性的根据，也没有把这个反例当成反驳经验研究。

## 从玻璃电、树脂电到电性的相对规定

[观察自然 ¶251，GW 9，143–145 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-251>)

> als Glaselektrizität

起初把负电称作树脂电，正电称作玻璃电。试验改变两物的条件，原先依附在材料上的区别逐渐显为相对的规定。

### 0849

推论　[`changingPoles`](../../PhilosophyLean/HegelSpiritRight.lean#L6693)

若对应物在各条件上都显相反的极，且同一物在两种条件下极性不同，则对应物在每种条件下都异极，也不能为每个物各指定一个跨条件有效的固定极性。

~~~text
∀(X, Y : 𝒰) (pole : X → Y → 𝔹) (opposite : X → X) . (∀(x : X) (y : Y) . pole(opposite(x), y) = notᵦ(pole(x, y))) ⟶ (∀(x : X) (u, v : Y) . pole(x, u) ≠ pole(x, v) ⟶ (∀(y : Y) . pole(opposite(x), y) ≠ pole(x, y)) ∧ ¬(∃(fixed : X → 𝔹) . ∀(a : X) (y : Y) . fixed(a) = pole(a, y)))
~~~

**范围**　后一个结论仅须同一物的两次差别。极性反转和对应物的指定是模型条件。

## 有机物在活动中保持形式

[观察自然 ¶254 及下文，GW 9，145–149 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-254>)

> diese absolute Flüssigkeit

观察来到有机物时，个别规定不像孤立的物性那样自立。一个组织可在摄取和改变外物时保存自己。要是只记录被保存的形式，还能看见怎样的活动。

### 0850

概念与条件　[`throughActivity`](../../PhilosophyLean/HegelSpiritRight.lean#L6711)

每一状态经任一单步活动都保持所选形式，等价于每一状态沿任意有限串活动都保持它。

~~~text
∀(A, X, Y : 𝒰) (step : X → A → X) (form : X → Y) . (∀(x : X) (a : A) . form(step(x, a)) = form(x)) ↔ (∀(x : X) (actions : List(A)) . form(process(step, x, actions)) = form(x))
~~~

**范围**　反向取只做一次。形式是预先选定的观察量，并没有要求状态的其他部分不变。

### 0851

推论　[`concealedActivity`](../../PhilosophyLean/HegelSpiritRight.lean#L6721)

若每步都保持形式且至少有两种不同活动，则从同一起态出发，不存在只读最后形式就能认出所做的任一单步活动的办法。

~~~text
∀(A, X, Y : 𝒰) (step : X → A → X) (form : X → Y) . (∀(x : X) (a : A) . form(step(x, a)) = form(x)) ⟶ (∀(a, b : A) . a ≠ b ⟶ (∀(x : X) . ¬(∃(read : Y → A) . ∀(act : A) . read(form(process(step, x, act ∷ []))) = act)))
~~~

**范围**　固定初态仍不能辨认。若还看过程或别的痕迹，所需信息可能保留下来。

## 面相、头骨和所做的事

[个体与外在现实的观察，¶¶309–340，尤 ¶322，GW 9，169–171、178–179、188–192 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-322>)

> vielmehr seine Tat

脸色与身体可以被解释为内心的征象，行动中这个人却把自己的规定做成现实。黑格尔随后把对头骨的解释推到“精神是骨头”的难题。此处只检验征象如何读出行动。

### 0852

推论　[`observation_limit`](../../PhilosophyLean/HegelSpiritRight.lean#L314)

若两个事例外在征象相同而行为不同，就无一条只读征象而能对每一例说出其行为的规则。

~~~text
∀(X, Y, Z : 𝒰) (sign : X → Y) (act : X → Z) (a, b : X) . sign(a) = sign(b) ⟶ act(a) ≠ act(b) ⟶ ¬(∃(rule : Y → Z) . ∀(x : X) . rule(sign(x)) = act(x))
~~~

**范围**　同征异行要有见证。即便给出反例也只排除这种无误的读法，没有对统计相关作出判断。

## 把心的法则做成现实以后

[心的法则与自大之狂，¶¶370–375，GW 9，203–206 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-374>)

> Gesetz aller Herzen

个人把内心所认定的法则说成众人本有的东西。一旦实行，它就以公共秩序出现，又面对别人的心及其自认的法则。要求一项秩序原样体现每颗心会怎样。

### 0853

推论　[`hearts_clash`](../../PhilosophyLean/HegelSpiritRight.lean#L326)

若甲的要求包括某事而乙的不包括，就没有一项秩序对每个人都逐事恰好体现其全部要求。

~~~text
∀(X, A : 𝒰) (d : A → X → Prop) (a, b : A) (x : X) . d(a, x) ⟶ ¬d(b, x) ⟶ ¬(∃(order : X → Prop) . Embodies(d, order))
~~~

**范围**　体现按双条件取义。不包括比明确禁止弱，已经足以妨碍完全相同，却不排除能兼顾各方的安排。

## 德性在世道的个别活动中遇见自己的手段

[德性与世道，¶386 及下文，GW 9，211–213 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-386>)

> das tugendhafte Bewußtsein

德性要排去个别性造成的颠倒，好让善自己显现。在斗争中它却发现，所要维护的能力已在个别者的活动中起作用。下例检验撤去个别活动对善的实现有何影响。

### 0854

推论　[`virtue_and_world`](../../PhilosophyLean/HegelSpiritRight.lean#L334)

若善的实现须至少一个个体活动，而无一个体活动，则善没有实现。

~~~text
∀(A : 𝒰) (active : A → Prop) (good : Prop) . (good ⟶ (∃(i : A) . active(i))) ⟶ (∀(i : A) . ¬active(i)) ⟶ ¬good
~~~

**范围**　“须有个体活动”已写成条件，未说明哪些个体行为会实现善，更没有宣布世道凡事都好。

## 说实话的命令添上“按各人所知和所信”之后

[立法的理性 ¶424，GW 9，226–230 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-424>)

> Jeder soll die Wahrheit sprechen

“人人须说真话”一出口，就要加上知道真相的条件。声称自己本来就指依各人当时的知识和确信说话，又等于承认原先说的和心里所指不合。下文检验按所信说话与所言为真的联系。

### 0855

反例　[`truthful_speech`](../../PhilosophyLean/HegelSpiritRight.lean#L342)

若一切且仅是自己确信的都说出口，而确有一件确信却不真的事，则所言并非件件真。

~~~text
∀(X : 𝒰) (trueOf, convinced, says : X → Prop) . (∀(x : X) . says(x) ↔ convinced(x)) ⟶ (∃(x : X) . convinced(x) ∧ ¬trueOf(x)) ⟶ ¬(∀(x : X) . says(x) ⟶ trueOf(x))
~~~

**范围**　用到了确信必说的方向。只要求不说违心之言时，还可能对那些误信的事保持沉默。

**相关校读证明**　[PhG.withholdingAnError](../companion/PhG.md#s12) · [PhG.errorsKeptBack](../companion/PhG.md#s13)

## 把财产制度及其取消分别作无矛盾检验

[审核法律的理性 ¶430，GW 9，233–234 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-430>)

> daß Eigentum sei

黑格尔让财产制度和它的取消各自单独受检。若两种规定孤立来看都可以无矛盾地设想，这项检查就没有给出应当实行其一的根据。

### 0856

例证　[`law_test_underdetermines`](../../PhilosophyLean/HegelSpiritRight.lean#L353)

有人有物时，可给所有东西各配一名所有人，也能另配成样样无主，但没有同一份分配能兼合这两条全称规则。

~~~text
∀(X, A : 𝒰) (person : A) (thing : X) . (∃(title : X → Option(A)) . Private(title)) ∧ (∃(title : X → Option(A)) . Ownerless(title)) ∧ ¬(∃(title : X → Option(A)) . Private(title) ∧ Ownerless(title))
~~~

**范围**　每物至多一主来自函数表示。无主与全体共同所有不能直接互换，例子未处理共同使用的制度。

## 行动使另一项法则也显出效力

[精神 A，伦理行动，¶¶463–472，GW 9，251–256 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-468>)

> durch die Tat zur Schuld

在人的法与神的法各自要求的行动中，一方遵奉自己所知的法，做出来的事却会触动被它搁在一边的权力。行动、过错以及对另一方法的认识怎样相继显露，是这段的重心。

### 0857

推论　[`ethical_collision`](../../PhilosophyLean/HegelSpiritRight.lean#L368)

若凡合人的法者都不合神的法，且有一行动合前者，则这个行动不合后者，也没有逐项同两套法都等值的秩序。

~~~text
∀(X : 𝒰) (human, divine : X → Prop) (act : X) . (∀(x : X) . human(x) ⟶ ¬divine(x)) ⟶ human(act) ⟶ ¬divine(act) ∧ ¬(∃(order : X → Prop) . Embodies(λ(b : 𝔹) . if b = true then human else divine, order))
~~~

**范围**　把个案冲突加重为全域相斥。此条件远强于原段所需，不能把两个法的内容到处都写成互斥。

**相关校读证明**　[PhG.conflictInOneAct](../companion/PhG.md#s14)

## 从伦理位置到人格的普遍有效性

[精神 A，法权状态，¶¶476–479，GW 9，260–262 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-477>)

> als Personen gelten

法权状态中，每个人都作为人格有效。这一抽象普遍性还容得下偶然的具体内容。下例检验只给人格身份时，先前的伦理规定还可以认出多少。

### 0858

反例　[`bare_person`](../../PhilosophyLean/HegelSpiritRight.lean#L374)

若一人负某义务而另一人不负，则凭处处相同的人格标记不能辨出这项义务。

~~~text
∀(A : 𝒰) (duty : A → Prop) (a, b : A) . duty(a) ⟶ ¬duty(b) ⟶ ¬Expresses(λ(x : A) . ⋆, duty)
~~~

**范围**　把人格抽象为不变的一位。并没有由此否认人格本身可以给人共同权利。

## 信仰者看见的对象与启蒙指出的木石

[精神 B，信仰与纯粹识见、启蒙与迷信的斗争，¶552，GW 9，282–284、300–301 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-552>)

> ein Steinstück, ein Holzblock

启蒙指着木块石块质问信仰者所敬奉的究竟是什么。黑格尔让人听到信仰的答复，辨明对方是在说对象的感性材料，还是它在信仰中所是的东西。

### 0859

推论　[`faith_and_insight`](../../PhilosophyLean/HegelSpiritRight.lean#L380)

若材料相同而意义有别的两例确实存在，就不能由材料一项总是还原其意义。

~~~text
∀(X, Y, Z : 𝒰) (material : X → Y) (meaning : X → Z) (a, b : X) . material(a) = material(b) ⟶ meaning(a) ≠ meaning(b) ⟶ ¬(∃(read : Y → Z) . ∀(x : X) . read(material(x)) = meaning(x))
~~~

**范围**　相同材料和不同意义均作条件。没有据此替任何一种意义的真实性背书。

## 普遍工作取得确定内容时出现的职分区别

[精神 B，绝对自由与恐怖，¶¶583–590，GW 9，314–322 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-585>)

> das allgemeine Werk

个人要求在普遍工作中直接看见自己的整个行动。工作一旦有确定内容，就要形成特定职分，出现执掌和未执掌的分别。下例把执掌集中到唯一行动者，是为检验人人直接行动而加的限制。

### 0860

推论　[`absolute_freedom`](../../PhilosophyLean/HegelSpiritRight.lean#L386)

若至少有两个不同的人，凡行动者又必须彼此相同，则不可能人人都行动。

~~~text
∀(A : 𝒰) (acts : A → Prop) (a, b : A) . a ≠ b ⟶ (∀(i, j : A) . acts(i) ⟶ acts(j) ⟶ i = j) ⟶ ¬(∀(i : A) . acts(i))
~~~

**范围**　把行动者限为至多一人是很强的缩写。没有证明公共行动一定排斥分工与代表，也没有由人数推出恐怖。

## 道德意识把完成推到无限远处

[精神 C，道德世界观，¶¶603–605 及下文，GW 9，328、335 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-603>)

> Die Vollendung

现实的道德行动还要面对感性倾向。道德意识要求意志与感性完全和谐，可一旦达到这种状态，克服感性阻碍的道德活动就失去了条件。它于是把完成推到无限远处。

### 0861

推论　[`moral_completion`](../../PhilosophyLean/HegelSpiritRight.lean#L392)

若凡还在行动就尚未完成，那么凡已完成就不再行动。

~~~text
∀(X : 𝒰) (complete, active : X → Prop) . (∀(x : X) . active(x) ⟶ ¬complete(x)) ⟶ (∀(x : X) . complete(x) ⟶ ¬active(x))
~~~

**范围**　只是互斥条件换向。没有规定已完成的例子，更未处理无穷进展可能有何意义。

## 行动者的坦白、判断者的拒绝与宽恕

[精神 C，恶及其宽恕，¶¶667–671，GW 9，359–362 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-670>)

> Die Verzeihung

行动者坦白后，期待判断者也说出自身。判断者先以冷硬的心拒绝回应。说到宽恕，黑格尔写普遍意识放弃自己脱离实际行动的本质，在行动者身上认出自身。下例只检验双方回应的方向。

### 0862

推论　[`reconciliation`](../../PhilosophyLean/HegelSpiritRight.lean#L400)

若甲已对乙坦白，乙没有向甲坦白，而回应只按坦白或宽恕来计，那么双向回应成立恰好当乙宽恕甲。

~~~text
∀(A : 𝒰) (c, f : A → A → Prop) (a, b : A) . c(a, b) ⟶ ¬c(b, a) ⟶ (Mutual(Response(c, f), a, b) ↔ f(b, a))
~~~

**范围**　乙不能反向坦白是这个条件句的情境限制。宽恕的意义、双方怎样相认，未被两条有向边穷尽。

## 精神以表象的形象把自己当作对象

[宗教导论 ¶678 及下文，GW 9，365–368 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-678>)

> das Kleid seiner Vorstellung

精神在它所描绘的形象中把自己当作对象。若把某种形象能承载一项内容直接理解为见到形象就可认出内容，要检查一个形象可以由多少不同的处境呈现。

### 0863

推论　[`image_surplus`](../../PhilosophyLean/HegelSpiritRight.lean#L414)

若甲乙形象相同而某内容只在甲有，则乙所呈的形象确曾承载这一内容，乙本身却没有它，故形象不足以判定该内容。

~~~text
∀(X, Y : 𝒰) (s : X → Y) (p : X → Prop) (a, b : X) . s(a) = s(b) ⟶ p(a) ⟶ ¬p(b) ⟶ Presented(s, p, s(b)) ∧ ¬p(b) ∧ ¬Expresses(s, p)
~~~

**范围**　能呈示只要求有一个来源满足。反向逐例读回时会把别的来源也算进去。

## 晨光下的石像

[自然宗教，工匠，¶695，GW 9，373–375 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-695>)

> des Strahls der aufgehenden Sonne bedarf

石像要靠朝阳的光线才有声音。发声若仰赖外来的条件，这个形体本身在多大程度上已经把生命和言说据为己有。

### 0864

推论　[`dependent_sound`](../../PhilosophyLean/HegelSpiritRight.lean#L422)

若日出和黑暗中形状相同，仅日出时发声，就不能凭形状判定是否发声，暗中所见的形状仍是曾与发声并见的那一种。

~~~text
∀(X, Y : 𝒰) (form : X → Y) (sounds : X → Prop) (dawn, dark : X) . form(dawn) = form(dark) ⟶ sounds(dawn) ⟶ ¬sounds(dark) ⟶ ¬Expresses(form, sounds) ∧ Presented(form, sounds, form(dark))
~~~

**范围**　两种情形给出对照。声音的物理原因和是否说出自身意义都未由公式推出。

## 喜剧演员与面具

[艺术宗教，精神的艺术作品，¶744，GW 9，379、398 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-744>)

> und läßt die Maske fallen

演员戴上面具成为某个人物，又能在扮演中露出本人。若同一个演员可以变换面具，用演员的名字认出角色就会遇到困难。

### 0865

推论　[`actor_changes_mask`](../../PhilosophyLean/HegelSpiritRight.lean#L428)

若同一演员两次所用面具不同，则单凭是谁在演，不能判定他是否戴着第一次那张面具。

~~~text
∀(X, Y, A : 𝒰) (actor : X → A) (mask : X → Y) (x, y : X) . actor(x) = actor(y) ⟶ mask(x) ≠ mask(y) ⟶ ¬Expresses(actor, λ(z : X) . mask(z) = mask(x))
~~~

**范围**　两次换面具是便于检验的读法。喜剧中角色的普遍权力如何被个别自我消解还须回到剧情中的行动。

## 和解作为表象与当下的相互回应

[启示宗教末至绝对知识 ¶¶787–793，GW 9，411、420–427 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-787>)

> Vorstellung seiner Versöhnung

共同体已经有了和解的表象，现实中的和解仍须发生在各自的行动里。卷末回顾精神在宗教与行动意识两方面的历程。下面借第 862 项的坦白和宽恕检验从表象重建双方关系的条件。

### 0866

推论　[`represented_reconciliation`](../../PhilosophyLean/HegelSpiritRight.lean#L438)

若各场合甲都已向乙坦白而乙从未反向坦白，两处表象相同，乙却先宽恕甲、后未宽恕，则单据表象判不定双方是否相互回应。

~~~text
∀(X, Y, A : 𝒰) (s : X → Y) (c, f : X → A → A → Prop) (past, now : X) (a, b : A) . s(past) = s(now) ⟶ (∀(t : X) . c(t, a, b)) ⟶ (∀(t : X) . ¬c(t, b, a)) ⟶ f(past, b, a) ⟶ ¬f(now, b, a) ⟶ ¬Expresses(s, λ(t : X) . Mutual(Response(c(t), f(t)), a, b))
~~~

**范围**　名为过去、现在的两个参数没有时间次序约束。这个读法只比较回应是否发生，未把宗教内容等同于一次人际事件。

### 0867

概念与条件　[`two_reconciliations`](../../PhilosophyLean/HegelSpiritRight.lean#L449)

在坦白一向固定、逆向没有坦白时，能由表象读出相互回应，恰好当凡同一表象下乙对甲的宽恕可从一例传到任一例。

~~~text
∀(X, Y, A : 𝒰) (s : X → Y) (c, f : X → A → A → Prop) (a, b : A) . (∀(t : X) . c(t, a, b)) ⟶ (∀(t : X) . ¬c(t, b, a)) ⟶ (Expresses(s, λ(t : X) . Mutual(Response(c(t), f(t)), a, b)) ↔ (∀(x, y : X) . s(x) = s(y) ⟶ f(x, b, a) ⟶ f(y, b, a)))
~~~

**范围**　表象辨不出的情形必须在宽恕上也无别。用这一条件说明何时可以合并两种记录，还未说实际都满足。

## 结尾的回忆与开头所说的结果

[绝对知识 ¶808，GW 9，433–434 页，对读序言 ¶3](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> die begriffene Geschichte

精神把经历过的形态交给回忆。黑格尔把历史和对其中组织的概念把握一同写在结尾。若形式上保留每个环节的呈示，可以判定哪些曾经有过的内容。

### 0868

概念与条件　[`recollect`](../../PhilosophyLean/HegelSpiritRight.lean#L466)

由逐项呈示的整段记录能判定某规定是否曾出现，恰好当单项呈示就能判定该规定。

~~~text
∀(X, Y : 𝒰) (s : X → Y) (p : X → Prop) . Expresses(organise(s), Retains(p)) ↔ Expresses(s, p)
~~~

**范围**　逆向考察只含一个末项的历程。organise 保留顺序，却没有说明各环节在概念上的必然组织。

### 0869

推论　[`recollected_recognition`](../../PhilosophyLean/HegelSpiritRight.lean#L491)

若坦白方向始终固定而反向宽恕有时有、有时无，则仅看末项判不出是否曾经和解。逐项保存表象能判定曾经和解，恰好当同一表象下反向宽恕总可传递。

~~~text
∀(X, Y, A : 𝒰) (s : X → Y) (c, f : X → A → A → Prop) (a, b : A) . (∀(t : X) . c(t, a, b)) ⟶ (∀(t : X) . ¬c(t, b, a)) ⟶ (∀(x, y : X) . f(x, b, a) ⟶ ¬f(y, b, a) ⟶ ([reconciled : X → Prop ≔ λ(t : X) . Mutual(Response(c(t), f(t)), a, b)] ¬Expresses(result, Retains(reconciled)) ∧ (Expresses(organise(s), Retains(reconciled)) ↔ (∀(i, j : X) . s(i) = s(j) ⟶ f(i, b, a) ⟶ f(j, b, a)))))
~~~

**范围**　和解在此仍按第 862 项的双向回应读。将回忆理解为逐项保存，只测试记录能否挽回结尾所遗漏的东西。

## 回看感谢者亲自作出的放弃

[自我意识 B，¶¶222–223，GW 9，127–129 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-222>)

> einzelne Bewußtsein dankt

把能力和果实归功于赐予者，是在一件由自己实施的事情上作这种放弃。若把这次感谢也算作放弃的行动，怎样看“自己不再是行动者”。

### 0870

推论　[`gratitude_retains_agency`](../../PhilosophyLean/HegelSpiritRight.lean#L6119)

若感谢这件事由甲亲自做且属于放弃，则不能说所有放弃的事都由别人做。

~~~text
∀(X, A : 𝒰) (actor : X → A) (a : A) (thanks : X) . actor(thanks) = a ⟶ (∀(renounce : X → Prop) . renounce(thanks) ⟶ ¬(∀(x : X) . renounce(x) ⟶ actor(x) ≠ a))
~~~

**范围**　一项见证已够。让出功劳并没有使发出感谢的人从这次行动中消失。

## 中介者的指示与个别意志的放弃

[自我意识 B 末至理性，¶¶227–231，GW 9，130–132 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-228>)

> Dieser Vermittler

不幸意识把决定交给中介者，照他所说的去做。以下分别记录听取、执行和建议的内容，检验服从指示与所行具有普遍性的关系。

### 0871

推论　[`counsel_transfer`](../../PhilosophyLean/HegelSpiritRight.lean#L6125)

若行动逐项执行建议，则行动逐项合于规则，恰好当建议本身逐项合于规则。

~~~text
∀(X, Y : 𝒰) (rule, advice, deed : X → Y) . Enacts(advice, deed) ⟶ (Enacts(rule, deed) ↔ Enacts(rule, advice))
~~~

**范围**　用的是同一输入域上的相等。唯有建议的内容已有此性质才能传过来。

### 0872

例证　[`borrowed_rule`](../../PhilosophyLean/HegelSpiritRight.lean#L6131)

对任一两值规则及至少一个个案，可令建议照该规则、行动照建议，故行动照该规则又不照另一条私人规则。

~~~text
∀(X : 𝒰) (rule : X → 𝔹) (x : X) . ∃(advice, deed, privateRule : X → 𝔹) . Enacts(advice, deed) ∧ Enacts(rule, advice) ∧ Enacts(rule, deed) ∧ ¬Enacts(privateRule, deed)
~~~

**范围**　私人规则特意在给定处与原规则不同。模型并没有证明这个被借来的规则一定普遍有效。

## 再看正负电和有机活动的量

[观察自然 ¶¶251、267，GW 9，143–144、151–152 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-251>)

> Harzelektrizität

电性不能始终钉在材料种类上。再到有机体，感受性与刺激反应是否同时出现，与两者之间可立什么量的规律，也是两种要求。

### 0873

推论　[`context_matters`](../../PhilosophyLean/HegelSpiritRight.lean#L6142)

若两例同类却一处显出标志另一处没有，则类名不足以判定标志。把类名同标志本身一并给出就能判定。

~~~text
∀(X, Y : 𝒰) (kind : X → Y) (sign : X → Prop) (x, y : X) . kind(x) = kind(y) ⟶ sign(x) ⟶ ¬sign(y) ⟶ ¬Expresses(kind, sign) ∧ Expresses(λ(t : X) . ⟨kind(t), sign(t)⟩, sign)
~~~

**范围**　后半把答案也列入记录，只为对照信息有无。要作解释还应找出独立的条件。

### 0874

反例　[`cooccurrence_without_equal_measure`](../../PhilosophyLean/HegelSpiritRight.lean#L6147)

可使两种量在每项上同时为正或同时不为正，第一种却总比第二种小。

~~~text
∃(feel, react : ℕ → ℕ) . (∀(n : ℕ) . 0 < feel(n) ↔ 0 < react(n)) ∧ (∀(n : ℕ) . feel(n) < react(n))
~~~

**范围**　构造取 n 加一和 n 加二，两项实际都一直为正。没检验共同消失，也未排除其他数量关系。

## 头骨的部位与尚未显出的才能

[观察个体 ¶¶335–337，GW 9，185–187 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-335>)

> eine Menge ruhender Schädelstellen

一边是一组头骨部位，另一边是诸精神性质。除了要说它们一一对应，还得说明何处对应何种规定。若改说骨相只表示潜能，还须知道什么条件使潜能实际发挥。

### 0875

反例　[`two_site_assignments`](../../PhilosophyLean/HegelSpiritRight.lean#L6155)

两项之间可有两套配法，各自配两遍都还原，每一点的配法却都不一样。

~~~text
∃(f, g : 𝔹 → 𝔹) . (∀(b : 𝔹) . f(f(b)) = b ∧ g(g(b)) = b) ∧ (∀(b : 𝔹) . f(b) ≠ g(b))
~~~

**范围**　恒等和对调同样是一一对应。未给出把某个实际部位配给某种才能的证据。

### 0876

概念与条件　[`hidden_talent`](../../PhilosophyLean/HegelSpiritRight.lean#L6160)

能令潜能恰由该部位标记，实绩恰为潜能加实现条件，当且仅当凡有实绩处都有该部位标记。

~~~text
∀(X : 𝒰) (site, actual : X → Prop) . (∃(latent, enabled : X → Prop) . (∀(x : X) . site(x) ↔ latent(x)) ∧ (∀(x : X) . actual(x) ↔ latent(x) ∧ enabled(x))) ↔ (∀(x : X) . actual(x) ⟶ site(x))
~~~

**范围**　实现条件本身任取，甚至可照抄实绩。能挡住有标记无实绩的反例，挡不住有实绩无标记。

## 享乐中实现的是两个独立自我意识的统一

[理性 B，享乐与必然性，¶¶360–364，GW 9，198–201 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-362>)

> Einheit beider

个别者追求在另一个自我意识中实现自己。目的达到时，现实给它看到的却是两个独立自我意识的统一。下例检验只记录起初追求享乐的个别者时遗漏的内容。

### 0877

推论　[`union_exceeds_singleton`](../../PhilosophyLean/HegelSpiritRight.lean#L6173)

若甲乙有别，则由甲乙共同组成的范围不可能逐项等于只含甲的范围。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ ¬(∀(c : A) . c = a ∨ c = b ↔ c = a)
~~~

**范围**　借成员资格保留双方。没有表述欲望、消逝和必然性为何成为个别者的命运。

## “事情本身”随行动结果而改变所指

[理性 C，精神的动物王国，¶¶411–415，GW 9，224–225 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-414>)

> der leere Zweck

个人可把目的、行动、事情的现实轮流算成自己真正在意的“事情本身”。若成败以后再换所要的东西，就算每回都说成功，也要问先前是否已有同一个目的。

### 0878

反例　[`retrospective_success`](../../PhilosophyLean/HegelSpiritRight.lean#L6179)

每种结果都能另选一项与它相合，却无同一项能与两种结果都相合。

~~~text
(∀(outcome : 𝔹) . ∃(chosen : 𝔹) . outcome = chosen) ∧ ¬(∃(chosen : 𝔹) . ∀(outcome : 𝔹) . outcome = chosen)
~~~

**范围**　把成功压缩成等值，选择的先后只由量词次序体现。未直接归给行动者欺骗的意图。

## 按需、均分与某物的排他归属

[审核法律的理性 ¶430，GW 9，233–234 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-430>)

> jedem nach seinem Bedürfnisse

全体共有以后仍有分配问题。每个人需要的与每个人同样多的，在哪些场合才能兼得。再说到财产，彼此平等承认与某件物的归属是否必然冲突，也须看所指的平等是什么。

### 0879

概念与条件　[`need_and_equality`](../../PhilosophyLean/HegelSpiritRight.lean#L6190)

存在一份既人人相等又逐人正好符合所需的分配，恰好当每个人需要的数目相等。

~~~text
∀(A : 𝒰) (need : A → ℕ) . (∃(alloc : A → ℕ) . EqualShares(alloc) ∧ (∀(a : A) . alloc(a) = need(a))) ↔ EqualShares(need)
~~~

**范围**　数量用自然数，未计总量约束。若按需只要求至少给够，就不能用此充要条件。

**相关校读证明**　[PhG.enoughForEach](../companion/PhG.md#s15)

### 0880

例证　[`equal_status_exclusive_title`](../../PhilosophyLean/HegelSpiritRight.lean#L6199)

任给不同的两人，可以人人两两相互承认，同时一项权利只归前者、后者没有，任两位有此权利者都须相同。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(accepts : A → A → Prop) (title : A → Prop) . (∀(x, y : A) . Mutual(accepts, x, y)) ∧ title(a) ∧ ¬title(b) ∧ (∀(x, y : A) . title(x) ⟶ title(y) ⟶ x = y))
~~~

**范围**　承认与归属未规定相互限制。这里说明形式相容，未以相容性裁断何种财产安排正当。

## 寄存已包含对他人所有的承认

[审核法律的理性 ¶437，GW 9，236–237 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-437>)

> ein Depositum bei mir gemacht

东西交给我保管时，我已承认它属于别人。如果先把这种承认悬置再问现在归谁才不矛盾，时间前后的归属关系可能一并被抹去。

### 0881

例证　[`deposit_transition`](../../PhilosophyLean/HegelSpiritRight.lean#L6206)

若物主与保管人不同，可让各时点的归属都存在而且唯一，前一点属物主，后一点属保管人，两时归属不同。

~~~text
∀(A : 𝒰) (owner, keeper : A) . owner ≠ keeper ⟶ (∃(changes : 𝔹 → A) . (∀(t : 𝔹) . ∃(a : A) . changes(t) = a ∧ (∀(b : A) . changes(t) = b ⟶ a = b)) ∧ changes(false) = owner ∧ changes(true) = keeper ∧ ¬(changes(false) = changes(true)))
~~~

**范围**　只满足每一时刻的唯一性。这个变化是否为寄存关系所许、要归还给谁，式子本身没有判决。

## 亲属以安葬把自然死亡纳入有意识的行动

[精神 A，伦理世界，¶452 及下文，GW 9，244–245 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-452>)

> der Tod

死亡作为自然发生的完成落在死者自身活动之外。亲属承担安葬，使这最后的事也成为有意识的行动。只凭已经死去，不能认出这样的行动有没有发生。

### 0882

例证　[`burial_requires_history`](../../PhilosophyLean/HegelSpiritRight.lean#L6215)

可以有一种自然终局记录，读不出表示另一项行动的第二位是否肯定。

~~~text
∃(naturalEnd : 𝔹 × 𝔹 → 𝔹) . ¬Expresses(naturalEnd, λ(event : 𝔹 × 𝔹) . π₂(event) = true)
~~~

**范围**　证明取第一坐标为记录，第二坐标解释作安葬。存在式没有规定记录必须以死亡为义，也未表述家族义务。

## 犯过与知道自己犯过

[精神 A，伦理行动，¶¶468–471，GW 9，254–255 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-468>)

> die Schuld erhält

伦理行动者只把一方当作自己的法，却在自己的行动中触及另一方。是否知道自己冒犯了另一权力，与做出的事情在那一方看来是什么，要逐项分辨。

### 0883

推论　[`ethical_knowledge`](../../PhilosophyLean/HegelSpiritRight.lean#L6223)

若行动合一方，且合这一方就不合另一方，则按另一方法有过。可使两处对过错的认识有异，各处“不兼有过错和自知”都恰好等于没有自知。

~~~text
∀(X : 𝒰) (one, other : X → Prop) (x : X) . one(x) ⟶ (∀(y : X) . one(y) ⟶ ¬other(y)) ⟶ Guilty(other, x) ∧ (∃(aware : 𝔹 → Prop) . aware(true) ∧ ¬aware(false) ∧ (∀(t : 𝔹) . ¬(Guilty(other, x) ∧ aware(t)) ↔ ¬aware(t)))
~~~

**范围**　有过只记为不合另一方的法。意识的改变另配，未由遭遇的后果推得。全域互斥可弱化为此案两法相冲。

## 两兄弟以相等权利要求执掌

[精神 A，伦理行动 ¶473，GW 9，257 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-473>)

> zweier Brüder

同等资格在两个兄弟身上分开出现，执掌共同体却要求统一。接着发生的争执又把城邦和家族的权力都带了进来。

### 0884

推论　[`two_claimants`](../../PhilosophyLean/HegelSpiritRight.lean#L6232)

若两人不同而同有资格，现实执掌者至多一人，则不能使每个有资格者都实际执掌。

~~~text
∀(A : 𝒰) (entitled, rules : A → Prop) (a, b : A) . a ≠ b ⟶ entitled(a) ⟶ entitled(b) ⟶ (∀(x, y : A) . rules(x) ⟶ rules(y) ⟶ x = y) ⟶ ¬(∀(x : A) . entitled(x) ⟶ rules(x))
~~~

**范围**　没有说其中必有一人执掌，也未规定由谁承继或能否轮流。

### 0885

例证　[`possible_joint_office`](../../PhilosophyLean/HegelSpiritRight.lean#L6238)

若两人有别，总能设置一个恰由二人执掌的安排，因而违反一时最多一人执掌的限制。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(rules : A → Prop) . rules(a) ∧ rules(b) ∧ (∀(x : A) . rules(x) ⟶ x = a ∨ x = b) ∧ ¬(∀(x, y : A) . rules(x) ⟶ rules(y) ⟶ x = y))
~~~

**范围**　撤掉排他限制才有这份构造。它试探第 884 项前提，不是城邦已经采行共治的历史记载。

## 国家权力与财富在两次衡量中的位置

[精神 B，教化及其现实王国，¶¶495–499，GW 9，271–273 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-497>)

> in der Staatsmacht

个人在国家权力中见到自己得以存立的普遍本质，又可能在那里感到自己的个别行动受到压制。看财富时，取自己能否享用与取普遍性为根据也会分歧。先把两次衡量所依据的方面摆明。

### 0886

例证　[`neither_row_suffices`](../../PhilosophyLean/HegelSpiritRight.lean#L6258)

按所给的四格表，无论固定普遍还是个别这一个根据，都不会两项权力全与自身相合，也不会两项全不合。

~~~text
∀(b : Basis) . ¬(∀(p : Power) . matchesSelf(b, p)) ∧ ¬(∀(p : Power) . ¬matchesSelf(b, p))
~~~

**范围**　表中只有普遍与国家、个别与财富两格为真。各格为何转变还得回看主体怎样评价自身。

### 0887

概念与条件　[`diagonal`](../../PhilosophyLean/HegelSpiritRight.lean#L6264)

若对两种权力分别挑选衡量根据，则要使两项都相合，恰须为国家选普遍，为财富选个别。

~~~text
∀(choose : Power → Basis) . (∀(p : Power) . matchesSelf(choose(p), p)) ↔ choose(state) = universal ∧ choose(wealth) = individual
~~~

**范围**　穷尽两种根据才有唯一搭配。临时换标准不等于从同一立场获得两项肯定。

## 共同体的活动是信仰中精神的一个必要环节

[精神 B，启蒙与信仰的争执，¶549，GW 9，297–298 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-549>)

> der Geist der Gemeinde

启蒙指责信仰的对象是意识造出来的。黑格尔说，信仰的绝对本质是共同体的精神，其中确有共同体自身的活动。下例只检验从离不开这种活动推到凭它就足够的一步。

### 0888

例证　[`necessary_participation`](../../PhilosophyLean/HegelSpiritRight.lean#L6284)

可让有精神的情况都须有共同体，并有精神在场的实例，却并非一有共同体就有精神。

~~~text
∃(community, spirit : 𝔹 × 𝔹 → Prop) . (∀(x : 𝔹 × 𝔹) . spirit(x) ⟶ community(x)) ∧ (∃(x : 𝔹 × 𝔹) . spirit(x)) ∧ ¬(∀(x : 𝔹 × 𝔹) . community(x) ⟶ spirit(x))
~~~

**范围**　两个标记间只规定必要性的一向。共同体如何认识或产生对象的因果解释均未入式。

## 一次禁食与对享用的关系

[精神 B，启蒙对信仰的批评，¶570，GW 9，302–309 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-570>)

> es ist zu naiv zu fasten

启蒙以禁食为例，批评一次外在的克制还消除不了内在而普遍的欲求。黑格尔随即指出，把要紧的全放在意图里，也就省去了实际摆脱自然目的的行动。下例只检查一次禁食同每次禁食的区别。

### 0889

例证　[`particular_renunciation`](../../PhilosophyLean/HegelSpiritRight.lean#L6294)

给定两次不同机会，可以在指定一次禁食，既非次次禁食，也非从不禁食。

~~~text
∀(X : 𝒰) (a, b : X) . a ≠ b ⟶ (∃(fast : X → Prop) . fast(a) ∧ ¬(∀(t : X) . fast(t)) ∧ ¬(∀(t : X) . ¬fast(t)))
~~~

**范围**　没有把摆脱依赖规定成每一餐都不吃。一次行为对整个意向有何意义仍开放。

## 每人参与全部事业与各有一件亲自作主的事业

[精神 B，绝对自由与恐怖，¶¶585–590，GW 9，317–320 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-585>)

> sein Werk das allgemeine Werk

回看第 860 项。每个人要求在每一个特定事业中都亲自作主，与在许多事业中人人都有自己作主的一件事，对公共行动的要求不同。

### 0890

推论　[`every_office`](../../PhilosophyLean/HegelSpiritRight.lean#L6300)

若有两个不同的人，每事最多一人主事，就不能每人主每事。却可以每人都主某事，且每事仍最多一人。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ ¬(∃(lead : A → A → Prop) . (∀(act, x : A) . lead(act, x)) ∧ (∀(act, x, y : A) . lead(act, x) ⟶ lead(act, y) ⟶ x = y)) ∧ (∃(lead : A → A → Prop) . (∀(x : A) . ∃(act : A) . lead(act, x)) ∧ (∀(act, x, y : A) . lead(act, x) ⟶ lead(act, y) ⟶ x = y))
~~~

**范围**　事务与人用同一域编号，故能一一安排。若只有一个职位，后一种可行性还要另看。

## 道德的现实与完善的时点

[精神 C，道德世界观与移置，¶603、¶617 前后，GW 9，325–336 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-603>)

> ins Unendliche hinauszuschieben

道德意识既确信实际行动，又把感性和意志的完全和谐推到无限远处。把现实行动算不算道德，与行动本身发生时完满状态是否已经到来，这两个问题要分开。

### 0891

推论　[`purity_test`](../../PhilosophyLean/HegelSpiritRight.lean#L6312)

若有既现实又道德的一例，而现实者均未达完善，则确有道德却未完善者，不能把一切道德者都算作完善。

~~~text
∀(X : 𝒰) (real, moral, perfect : X → Prop) . (∃(x : X) . real(x) ∧ moral(x)) ⟶ (∀(x : X) . real(x) ⟶ ¬perfect(x)) ⟶ (∃(x : X) . moral(x) ∧ ¬perfect(x)) ∧ ¬(∀(x : X) . moral(x) ⟶ perfect(x))
~~~

**范围**　“现实者均未完善”是很强的假设。为否定全称式其实只须有一个合适的反例。

### 0892

例证　[`completion_in_time`](../../PhilosophyLean/HegelSpiritRight.lean#L6320)

可令工作发生时尚未和谐，下个时点已和谐，确有一次工作，并从某一时点起永久和谐且无工作。

~~~text
∃(aligned, works : ℕ → Prop) . (∀(t : ℕ) . works(t) ⟶ ¬aligned(t)) ∧ (∀(t : ℕ) . works(t) ⟶ aligned(t + 1)) ∧ (∃(t : ℕ) . works(t)) ∧ (∃(n : ℕ) . ∀(t : ℕ) . n ≤ t ⟶ aligned(t) ∧ ¬works(t))
~~~

**范围**　让完成在有限时间到来，检验哪些局部要求能并存。该例不足以说明为何还要把完善推到无限。

## 侍从眼中的英雄与判断者的心

[精神 C，良心、美的灵魂、恶与宽恕，¶¶665–670，GW 9，347–362 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-665>)

> Helden für den Kammerdiener

判断者可以把追求声誉或别的特殊动机从行动的普遍方面分离出来。侍从眼中的英雄一例引人留意判断者本身的活动。行动者坦白时，判断者拒绝以同样的坦白相答，冷硬的心也就显露出来。

### 0893

反例　[`attendant`](../../PhilosophyLean/HegelSpiritRight.lean#L6331)

只保留公开结果，读不出是否有某种私人目的。把这两个方面都记下则能读出。

~~~text
¬Expresses(π₁, λ(x : 𝔹 × 𝔹) . π₂(x) = true) ∧ Expresses(λ(x : 𝔹 × 𝔹) . ⟨π₁(x), π₂(x)⟩, λ(x : 𝔹 × 𝔹) . π₂(x) = true)
~~~

**范围**　后式直接包含目的。没有从“私心也许有”推出所有人的功绩都可用私心说明。

### 0894

推论　[`hard_heart`](../../PhilosophyLean/HegelSpiritRight.lean#L6339)

若甲已坦白，乙既不坦白也不宽恕，就没有双向回应，“每次坦白都得到回答”也不成立。

~~~text
∀(A : 𝒰) (c, f : A → A → Prop) (a, b : A) . c(a, b) ⟶ ¬c(b, a) ⟶ ¬f(b, a) ⟶ ¬Mutual(Response(c, f), a, b) ∧ ¬(∀(i, j : A) . c(i, j) ⟶ Response(c, f, j, i))
~~~

**范围**　回应限定为坦白或宽恕，甲的坦白提供反例。没有穷尽乙可能说出的句子。

### 0895

推论　[`pardoning_without_repetition`](../../PhilosophyLean/HegelSpiritRight.lean#L6347)

若甲已坦白，乙不作同样坦白，而每次坦白都得到所定义的反向回应，则乙必须宽恕甲，双方也已相互回应。

~~~text
∀(A : 𝒰) (c, f : A → A → Prop) (a, b : A) . c(a, b) ⟶ ¬c(b, a) ⟶ (∀(i, j : A) . c(i, j) ⟶ Response(c, f, j, i)) ⟶ f(b, a) ∧ Mutual(Response(c, f), a, b)
~~~

**范围**　回答的保证是预设的。不能从一次坦白必然引来实际宽恕，也未限定宽恕是原样重复对方的话。

## 各种宗教形态共有的表象

[宗教导论 ¶681 前后，GW 9，365–370 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-681>)

> welche Bestimmtheit

把光、植物、动物、人的形象逐一列出来，未必能看出哪一个规定在这一形态里表现精神对自己的认识。哪些东西出现过和哪一个是主导项是两种记录。

### 0896

反例　[`common_stock`](../../PhilosophyLean/HegelSpiritRight.lean#L6354)

有两个不同的候选时，可以两种形态中出现的项目完全相同，各自主导项也都在其中，却不能由出现清单读出某一候选是否居主导。

~~~text
∀(X : 𝒰) (p, q : X) . p ≠ q ⟶ (∃(appears : 𝔹 → X → Prop) (principal : 𝔹 → X) . (∀(t : 𝔹) . appears(t, principal(t))) ∧ (∀(x : X) . appears(false, x) ↔ appears(true, x)) ∧ ¬Expresses(appears, λ(t : 𝔹) . principal(t) = p))
~~~

**范围**　主导者另由函数指定。未说明一种宗教形态为什么转成下一种。

## 发声与自己说出意义

[自然宗教，工匠 ¶695，GW 9，373–376 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-695>)

> um Ton zu haben

石像受初升太阳的照射才发声，所发仍只是声响。下例给声音一个完全确定的外部原因，检验这项规定对作品自己说出意义的作用。

### 0897

反例　[`sound_without_speech`](../../PhilosophyLean/HegelSpiritRight.lean#L6368)

可让是否发声恰由第一项光照标记决定，仍无法据声音判定第二项言说标记。

~~~text
∃(sounds : 𝔹 × 𝔹 → 𝔹) . (∀(x : 𝔹 × 𝔹) . sounds(x) = true ↔ π₁(x) = true) ∧ ¬Expresses(sounds, λ(x : 𝔹 × 𝔹) . π₂(x) = true)
~~~

**范围**　第二项完全开放。第 864 项讨论由形到声，这次查由声到言说。

## 祭献中的毁弃和宴饮

[艺术宗教，抽象艺术作品，¶¶717–718，GW 9，383–385 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-718>)

> zum Mahle

献祭把自然物交付和否定，同时成了献祭者自己享受的宴饮。若把否定严格读成祭品全数毁去，先要解释留作享用的一份。

### 0898

推论　[`feast`](../../PhilosophyLean/HegelSpiritRight.lean#L6375)

若所献数量恰为毁去与享用两份之和，且享用量为正，则所毁比所献少，不会等于全部。

~~~text
∀(offered, destroyed, enjoyed : ℕ) . offered = destroyed + enjoyed ⟶ 0 < enjoyed ⟶ destroyed < offered ∧ ¬(destroyed = offered)
~~~

**范围**　按相加计数，假定没有重叠或其他去向。享用本身也可被说成消耗，须先固定所取的意义。

## 史诗从神和英雄两处复述同一行动

[艺术宗教，精神的艺术作品，¶¶729–731，GW 9，389–391 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-730>)

> die Handlung überflüssigerweise

史诗把同一行动归给神，又归给英雄，叙事因而显出重复。下例另把二者到场和完成行动须有二者分别列出，检验关于各自作用的推断。

### 0899

反例　[`epic_agency`](../../PhilosophyLean/HegelSpiritRight.lean#L6381)

可有两种作用关系，都在神与人齐备时成立。一种任一方在就足够，另一种只有一方时都不成立。

~~~text
∃(all, one : 𝔹 → 𝔹 → Prop) . all(true, true) ∧ one(true, true) ∧ (∀(h : 𝔹) . one(true, h)) ∧ (∀(d : 𝔹) . one(d, true)) ∧ ¬all(true, false) ∧ ¬all(false, true)
~~~

**范围**　公式没有规定双方都缺场的两格。构造虽分别用且与或，结论只比较明列的三种情况。

## 悲剧中的两种差别

[艺术宗教，精神的艺术作品，¶¶736–739，GW 9，393–396 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-737>)

> dem Wissen nach

家族和国家表现相冲的伦理力量，行动者对所做的事还有知道与不知道的差别。若按各人承认的一方把人整齐分作知和不知两群，第二种差别便丢了。

### 0900

例证　[`two_axes`](../../PhilosophyLean/HegelSpiritRight.lean#L6392)

给定不同的两人、两事，可使甲知第一事乙不知，乙知第二事甲不知，而且每个人都既有所知又有所不知。

~~~text
∀(X, A : 𝒰) (a, b : A) . a ≠ b ⟶ (∀(p, q : X) . p ≠ q ⟶ (∃(known : A → X → Prop) . (known(a, p) ∧ ¬known(b, p)) ∧ (known(b, q) ∧ ¬known(a, q)) ∧ (∀(x : A) . (∃(y : X) . known(x, y)) ∧ (∃(y : X) . ¬known(x, y)))))
~~~

**范围**　包括给定两人以外的人。逻辑例未将某一特定悲剧人物的见闻预先填进两格。

## 最初显现与共同体精神

[启示宗教 ¶¶761–765，GW 9，407–409 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-765>)

> der wahre Inhalt

宗教的对象以个别的人显现出来，直接见证如何进入精神对自身的理解。仅记录最初所见，能否决定后来共同体中所达到的内容。

### 0901

反例　[`first_witness`](../../PhilosophyLean/HegelSpiritRight.lean#L6411)

若后续可能的两项对某规定一有一无，只看最初一项不能判定第二项有没有该规定。

~~~text
∀(X : 𝒰) (seed : X) (p : X → Prop) (a, b : X) . p(a) ⟶ ¬p(b) ⟶ ¬Expresses(λ(development : X × X) . π₁(development), λ(development : X × X) . p(π₂(development)))
~~~

**范围**　证明把两对的第一项都固定为给定的起点。发展暂取任意二元组，并没有施加共同体如何从见证形成的限制。

## 善与恶的内转在运动形式上的对应

[启示宗教 ¶777 及前后，GW 9，414–417 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-777>)

> Insichgehen des natürlichen Daseins

善进入现实、恶作为自然存在的内转，叙述中有运动形式的对应。只留下共有的方式，能否还分出互相对立的内容。

### 0902

推论　[`opposed`](../../PhilosophyLean/HegelSpiritRight.lean#L6418)

若两例运动方式相同而善的断言一真一假，则方式不足以判定善。任何仅依这种方式可判定的规定在两例上都等价。

~~~text
∀(X, Y : 𝒰) (way : X → Y) (good : X → Prop) (a, b : X) . way(a) = way(b) ⟶ good(a) ⟶ ¬good(b) ⟶ ¬Expresses(way, good) ∧ (∀(p : X → Prop) . Expresses(way, p) ⟶ (p(a) ↔ p(b)))
~~~

**范围**　这里先给出同方式异内容的两例作为条件。相反规定的生成及化解没有化成同一个谓词。

## 过去的和解和未来的期望之间

[启示宗教末 ¶787，GW 9，418–422 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-787>)

> ein Fernes der Zukunft

共同体把他者所实现的和解表象为遥远的过去，又把自身的和解放到遥远的将来。两头的叙述都齐全时，眼前在做什么却可能还读不出来。

### 0903

反例　[`distant_resolution`](../../PhilosophyLean/HegelSpiritRight.lean#L6428)

可让每处叙述都肯定过去与未来两项，眼前的情形却不能由叙述决定，另把眼前情形也记下便能决定。

~~~text
∃(story : 𝔹 → 𝔹 × 𝔹) (now : 𝔹 → Prop) . (∀(x : 𝔹) . story(x) = ⟨true, true⟩) ∧ ¬Expresses(story, now) ∧ Expresses(λ(x : 𝔹) . ⟨story(x), now(x)⟩, now)
~~~

**范围**　两端用相同常值。加上第三项只是示范信息缺口，不能代替和解的实际完成。

## 分散出现的环节与精神对整个历程的认识

[绝对知识 ¶¶788–793，GW 9，422–427 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-789>)

> in seinen Momenten

到了绝对知识，需把已经分散出现的各个环节放回同一次运动。下例把知识按环节分配给认识者，检验只要求每项分别有人知道的后果。

### 0904

反例　[`several_standpoints`](../../PhilosophyLean/HegelSpiritRight.lean#L6438)

若至少两项不同，可有一种知道关系，使每项都有人知道，却没有一个知道全部的人。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(knows : A → A → Prop) . (∀(x : A) . ∃(who : A) . knows(who, x)) ∧ ¬(∃(who : A) . ∀(x : A) . knows(who, x)))
~~~

**范围**　人和所知使用同一个域，取各自只知自身即可。没有把绝对知识规定成某个人的百科全知。

## 两种次序中的回忆

[绝对知识 ¶808，GW 9，432–434 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> ihrer begriffenen Organisation

黑格尔把诸精神在自由而显得偶然的定在中的保存称为历史，按其得到概念把握的组织来保存，便是关于显现着的知识的科学。两者合在一起才构成得到概念把握的历史。以下同第 868 项合读，取调换两项先后的例子检验记录方式能保存多少历程。

### 0905

概念与条件　[`transposed`](../../PhilosophyLean/HegelSpiritRight.lean#L6448)

固定结尾而对调此前两项，凡只问有没有过某个规定，答案全相同。按次序逐项呈示的两段记录完全相同，则恰好要求那两项的呈示相同。

~~~text
∀(X, Y : 𝒰) (a, b, stop : X) (s : X → Y) . [forward : History(X) ≔ mk(a ∷ b ∷ [], stop)] [swapped : History(X) ≔ mk(b ∷ a ∷ [], stop)] (∀(p : X → Prop) . Retains(p, forward) ↔ Retains(p, swapped)) ∧ (organise(s, forward) = organise(s, swapped) ↔ s(a) = s(b))
~~~

**范围**　先前两项允许相等。只查出现与否既不辨顺序也不计次数。

### 0906

概念与条件　[`full_recovery`](../../PhilosophyLean/HegelSpiritRight.lean#L6476)

由逐项呈示的记录能区分任意两段不同历程，恰好当单项呈示从不混淆两个不同项。

~~~text
∀(X, Y : 𝒰) (s : X → Y) . (∀(u, v : History(X)) . organise(s, u) = organise(s, v) ⟶ u = v) ↔ (∀(x, y : X) . s(x) = s(y) ⟶ x = y)
~~~

**范围**　恢复按不丢区别来读。保全整个有序列表比保全某一项内容强，仍未说明怎样理解各形态间的过渡。

## 同一张纸在夜间和中午的两种读法

[感性确定性 ¶¶95–97，GW 9，64–65 页，参第 768 项](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-95>)

> Wir schreiben diese Wahrheit auf

现在是夜。写下这一句后，到正午重读。若让“现在”跟着阅读时刻走，和把整句话作为写作时断言的记录，会给出两种判断。以下五项特意把书写与阅读的参数标出。

### 0907

例证　[`night_assertion`](../../PhilosophyLean/Hegel.lean#L29)

把“现在是夜”用于夜里阅读的场合，断言成立。

~~~text
reapplied(night)
~~~

**范围**　夜里被规定为两时刻之一。只检查指向阅读时刻的用法。

### 0908

例证　[`noon_rereading`](../../PhilosophyLean/Hegel.lean#L31)

把同一句重新用于中午，断言不成立。

~~~text
¬reapplied(noon)
~~~

**范围**　未否定夜里曾经是夜。重用“现在”时改动的是所指时刻。

### 0909

推论　[`no_constant_truth_of_reapplication`](../../PhilosophyLean/Hegel.lean#L36)

不存在一个固定命题，在每次阅读中都与就那次阅读重作的断言等价。

~~~text
¬(∃(fixed : Prop) . ∀(reading : Moment) . reapplied(reading) ↔ fixed)
~~~

**范围**　夜和中午给真值不同的一对。没有说书面符号本身无法保持。

### 0910

概念与条件　[`recorded_content_stable`](../../PhilosophyLean/Hegel.lean#L43)

固定书写时刻，同一记录在任意两次阅读中的真值相同。

~~~text
∀(writing, first, second : Moment) . recorded(writing, first) ↔ recorded(writing, second)
~~~

**范围**　定义把“现在”固定在书写时，完全不读第二参数。记录稳定在这一解释中是设定的结果。

### 0911

例证　[`readings_diverge_at_noon`](../../PhilosophyLean/Hegel.lean#L46)

夜里写下的记录到中午仍真，但把话用于中午这一次就不真。

~~~text
recorded(night, noon) ∧ ¬reapplied(noon)
~~~

**范围**　同一文字上两项解释在此分歧。形式检验未替作者裁决这两种解释何者为语言的一般语义。

## 从裸露的结果重建生成环节的限度

[序言 ¶3、结尾 ¶808，供第 741、868 项等使用](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-3>)

> das nackte Resultat

黑格尔把脱离生成过程的“裸露的结果”比作尸体。下例把结果所保留的内容逐项写成判断，检验只据给出的展示能否认回这些判断的真假。

### 0912

辅助引理　[`expresses_iff`](../../PhilosophyLean/HegelSpiritRight.lean#L20)

一种展示能表达给定内容，恰好当从任何一例到展示相同的另一例，该内容成立总能传递。

~~~text
∀(X, Y : 𝒰) (s : X → Y) (p : X → Prop) . Expresses(s, p) ↔ (∀(x, y : X) . s(x) = s(y) ⟶ p(x) ⟶ p(y))
~~~

**范围**　调换两例便有反向。恢复真值不要求能写出有效算法，亦不等于理解展示的意义。

### 0913

辅助引理　[`lost_distinction`](../../PhilosophyLean/HegelSpiritRight.lean#L32)

两例展示相同而内容在一例成立另一例不成立时，展示就不能表达这项内容。

~~~text
∀(X, Y : 𝒰) (s : X → Y) (p : X → Prop) (a, b : X) . s(a) = s(b) ⟶ p(a) ⟶ ¬p(b) ⟶ ¬Expresses(s, p)
~~~

**范围**　第 912 项的否定用法。每次引用还要看举出的两例是否都符合那一节的要求。

## 中介、不可逆与目的的读取

[序言 ¶¶18–22，供第 745–756 项使用](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-22>)

> das zweckmäßige Tun

目的与结果的同一若由经过他物的活动来解释，哪些区别须在中介里得到保存。以下先给路径拼接和两项必要条件。

### 0914

辅助引理　[`follow_path`](../../PhilosophyLean/HegelSpiritRight.lean#L82)

若可从甲展开到乙，又能由乙到丙，就能由甲到丙。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b, c : X) . Develops(n, a, b) ⟶ Develops(n, b, c) ⟶ Develops(n, a, c)
~~~

**范围**　按同一发展关系接起两条有限路径。没有增加任何一步的内在依据。

### 0915

推论　[`irreversible_difference`](../../PhilosophyLean/HegelSpiritRight.lean#L137)

若甲能到乙，某规定沿边保持，在乙有而甲无，则两处后续可达的范围不会全相同。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) (p : X → Prop) . Develops(n, a, b) ⟶ ClosedUnder(n, p) ⟶ p(b) ⟶ ¬p(a) ⟶ ¬(∀(c : X) . Develops(n, a, c) ↔ Develops(n, b, c))
~~~

**范围**　乙若能返回甲就要把该规定带回，造成矛盾。即使仍能认出原来的目的也如此。

### 0916

推论　[`purpose_through_other`](../../PhilosophyLean/HegelSpiritRight.lean#L146)

若经过同一收尾函数后能判明原来目的，那么凡在中介处已无法区分的两例，其中一例有此目的就能传给另一例。

~~~text
∀(X, Y, A : 𝒰) (other : A → X) (purpose : A → Prop) . (∃(finish : X → Y) . Expresses(λ(i : A) . finish(other(i)), purpose)) ⟶ (∀(i, j : A) . other(i) = other(j) ⟶ purpose(i) ⟶ purpose(j))
~~~

**范围**　不给收尾另加资料。要保住的只是一项目的，未要求整个中介过程可逆。

## 交换两端仍保留的双向关系

[力与知性 ¶¶138–140，承认 ¶184，参第 788、821 项](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-184>)

> Spiel der Kräfte

承认一段回指力的游戏。为说明交换两端的形式作用，先看两个方向都成立这项规定如何经得住交换，暂且不说两个领域的内容也相同。

### 0917

辅助引理　[`survives_exchange`](../../PhilosophyLean/HegelSpiritRight.lean#L251)

一对中原关系在两个方向都成立，恰好当把这对倒过来后仍在两个方向成立。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (q : A × A) . r(π₁(q), π₂(q)) ∧ r(π₂(q), π₁(q)) ↔ r(π₁(flip(q)), π₂(flip(q))) ∧ r(π₂(flip(q)), π₁(flip(q)))
~~~

**范围**　换序只交换合取项。未把任一单向关系说成对称。

### 0918

辅助引理　[`mutual_exchange`](../../PhilosophyLean/HegelSpiritRight.lean#L265)

甲乙有模型中的相互关系，恰好当乙甲有这一相互关系。

~~~text
∀(A : 𝒰) (r : A → A → Prop) (a, b : A) . Mutual(r, a, b) ↔ Mutual(r, b, a)
~~~

**范围**　第 917 项在双向关系名称下的重写。没有要求相互者必为二人。

## 由面具倒推演员的限制

[艺术宗教 ¶744，参第 865 项](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-744>)

> die Maske fallen

前面保持演员不变而换面具。再由面具向演员追溯，须查是否容许同一角色由不同的人扮演。

### 0919

推论　[`mask_and_actor`](../../PhilosophyLean/HegelSpiritRight.lean#L432)

若甲乙不同却戴相同面具，则乙所戴面具确能呈示甲，乙却仍异于甲。

~~~text
∀(Y, A : 𝒰) (mask : A → Y) (a, b : A) . mask(a) = mask(b) ⟶ a ≠ b ⟶ Presented(mask, λ(who : A) . who = a, mask(b)) ∧ b ≠ a
~~~

**范围**　能呈示甲只要求甲戴过这种面具。没有把所有戴它的人都认作甲。

## 展开清单与收集所示内容

[序言 ¶¶20–24，感性确定性 ¶107，供第 751、757、771 项使用](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-20>)

> durch seine Entwicklung

检验有限展示能否覆盖所要求的环节时，须先证明已经收进来的东西不会在后来失去。这是清单操作的性质，不能直接替代原文谈到的扬弃。

### 0920

辅助引理　[`inherited`](../../PhilosophyLean/HegelSpiritRight.lean#L1084)

经逐项添加的有限展开，原清单的每一项都还在新清单中。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (s, t : X → Prop) . Develops(OpenOne(n), s, t) ⟶ (∀(x : X) . s(x) ⟶ t(x))
~~~

**范围**　记录在场不等于原规定的独立效力仍被承认。

### 0921

辅助引理　[`finite_list`](../../PhilosophyLean/HegelSpiritRight.lean#L1222)

给定由开端展开所得的一份清单，任给一张有限表，都可以把原清单再展开，使表中凡为目的所要求的项全在所得的新清单内。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) (xs : List(X)) . Develops(OpenOne(n), Begun(a), s) ⟶ (∃(u : X → Prop) . Develops(OpenOne(n), s, u) ∧ (∀(x : X) . x ∈ xs ⟶ ImpliedByPurpose(n, a, x) ⟶ u(x)))
~~~

**范围**　这份后续清单可依有限表而变，并未保证把所有无限多要求一次收齐。

### 0922

推论　[`same_collection`](../../PhilosophyLean/HegelSpiritRight.lean#L1505)

若两个位置能彼此展开到达，则从两边收集的呈现值逐项等价。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i, j : I) . Develops(r, i, j) ⟶ Develops(r, j, i) ⟶ (∀(x : X) . Collected(r, v, i, x) ↔ Collected(r, v, j, x))
~~~

**范围**　返回足以给出值的再现。第 772 项说明返回并非必要。

## 把颠倒试写成取反

[力与知性 ¶¶158–164，供第 800、803 项使用](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-158>)

> dieser verkehrten Welt

在那一段的诸种例子中，以下只提取换到另一端与再换一次这两个操作。可核查二值选择事先保证了什么。

### 0923

辅助引理　[`same_becomes_unequal`](../../PhilosophyLean/HegelSpiritRight.lean#L3129)

任一两值标记取反后与本身不同。

~~~text
∀(b : 𝔹) . opposite(b) ≠ b
~~~

**范围**　没有不动点由所选取反表决定。

### 0924

辅助引理　[`unequal_becomes_same`](../../PhilosophyLean/HegelSpiritRight.lean#L3132)

任一两值标记取反两次都回到原值。

~~~text
∀(b : 𝔹) . opposite(opposite(b)) = b
~~~

**范围**　一次不同与两次复原在多值域可以分离。

### 0925

例证　[`division_and_return_are_one_cycle`](../../PhilosophyLean/HegelSpiritRight.lean#L3197)

同一个取反运算使每项一步有别、两步复原。

~~~text
∀(b : 𝔹) . opposite(b) ≠ b ∧ opposite(opposite(b)) = b
~~~

**范围**　两步由第 923、924 项合并而来，未从算术循环导出无限性或自我意识。

## 感性与知觉的对象在自我意识中保留为环节

[自我意识 ¶167，GW 9，104 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-167>)

> Mit dem Selbstbewußtsein

此前的对象在自我意识中仍是它所面对的环节。下例检验把这种保留进一步理解为对象仍具有自在的独立地位所加的条件。

### 0926

例证　[`retained_without_independence`](../../PhilosophyLean/HegelSpiritRight.lean#L3901)

任取一物，可以给保留和独立两项规定，使这物被保留却不独立。

~~~text
∀(O : 𝒰) (o : O) . ∃(retained, independent : O → Prop) . retained(o) ∧ ¬independent(o)
~~~

**范围**　两个谓词的取值互不限制。它没有追踪保留经过了何种转变。

## 双方各自对自己和对方的行动

[自我意识 A，¶¶178–193，GW 9，109–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-183>)

> Das Tun ist also

承认中的行动有双重意义。下例把相互作用简写成两条有方向的关系，分别检查缺一方向、只冒险和只有服役者承认的情形。

### 0927

推论　[`one_sided_action_fails`](../../PhilosophyLean/HegelSpiritRight.lean#L3975)

若甲承认乙而乙没有承认甲，则甲的承认仍成立，二人却没有相互承认。

~~~text
∀(A : 𝒰) (recognizes : A → A → Prop) (a, b : A) . recognizes(a, b) ⟶ ¬recognizes(b, a) ⟶ recognizes(a, b) ∧ ¬MutualRecognition(recognizes, a, b)
~~~

**范围**　分开已经做出的单边行为与双边完成，未说单边行为无效。

### 0928

推论　[`missing_mediation`](../../PhilosophyLean/HegelSpiritRight.lean#L3984)

若给定的中介作用仅从甲到乙、没有从乙到甲，前一方向仍成立，模型中的相互中介则不成立。

~~~text
∀(A : 𝒰) (m : A → A → Prop) (a, b : A) . m(a, b) ⟶ ¬m(b, a) ⟶ m(a, b) ∧ ¬Mediates(m, a, b)
~~~

**范围**　Mediates 也直接定义成两向合取。它没有表示各自通过他者返回自身的细节。

### 0929

反例　[`risk_is_not_recognition`](../../PhilosophyLean/HegelSpiritRight.lean#L4014)

若甲乙不同，可两人都冒过险却没有相互承认。

~~~text
∀(A : 𝒰) (a, b : A) . a ≠ b ⟶ (∃(risked : A → Prop) (recognizes : A → A → Prop) . risked(a) ∧ risked(b) ∧ ¬MutualRecognition(recognizes, a, b))
~~~

**范围**　冒险与承认分别给值。尚未要求两人曾彼此交锋或在冒险后生还。

### 0930

推论　[`lordship_is_one_sided`](../../PhilosophyLean/HegelSpiritRight.lean#L4023)

若服役者承认主人，主人没有承认服役者，则前一行动发生而双方未获相互承认。

~~~text
∀(A : 𝒰) (recognizes : A → A → Prop) (lord, servant : A) . recognizes(servant, lord) ⟶ ¬recognizes(lord, servant) ⟶ recognizes(servant, lord) ∧ ¬MutualRecognition(recognizes, lord, servant)
~~~

**范围**　两个角色依输入指定。为何有此地位差异、承认者的独立性有何影响都要另看。

## 恐惧怎样贯彻到生活并向意识显现

[自我意识 A 末 ¶196，GW 9，115–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-196>)

> Ohne die Zucht des Dienstes

没有服役和服从的约束，恐惧停在形式上。没有赋形，恐惧停在内心，缄默无声。两处都说恐惧已有，分别指出它还缺少什么。

### 0931

推论　[`fear_alone_is_formal`](../../PhilosophyLean/HegelSpiritRight.lean#L4069)

若确有恐惧，恐惧贯彻到现实生活中需要服役的约束，而此种约束缺失，就有恐惧却没有贯彻到现实生活中。

~~~text
∀(fear, service, lived : Prop) . fear ⟶ (lived ⟶ service) ⟶ ¬service ⟶ fear ∧ ¬lived
~~~

**范围**　第 196 段用「停留在形式上」写这种情形。此式取紧接着说的未能遍及有意识的现实生活。

### 0932

推论　[`fear_without_formation`](../../PhilosophyLean/HegelSpiritRight.lean#L4073)

若确有恐惧，自己的活动要向自己显现需要给物赋形，而赋形缺失，就有恐惧却没有这种显现。

~~~text
∀(fear, forming, visible : Prop) . fear ⟶ (visible ⟶ forming) ⟶ ¬forming ⟶ fear ∧ ¬visible
~~~

**范围**　第 196 段称这时的恐惧「停在内心而无声」。visible 指自为存在在成形的物中作为意识自己的活动向它显现。

## 不变者采取个别形象以后

[自我意识 B，¶¶210–217，GW 9，123–126 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-212>)

> das unwandelbare Bewußtsein

意识看见不变者也具有个别的形象。所见的个别是否已与正在寻求统一的这个人相属，是下一层问题。

### 0933

概念与条件　[`shaped_immutable_can_remain_other`](../../PhilosophyLean/HegelSpiritRight.lean#L5306)

若某物有这种形象，且给定它不属于这个人，则它有形象而不属此人。

~~~text
∀(A, O : 𝒰) (isShape : O → Prop) (belongs : A → O → Prop) (a : A) (o : O) . isShape(o) ⟶ ¬belongs(a, o) ⟶ isShape(o) ∧ ¬belongs(a, o)
~~~

**范围**　两项直接合取，尚未证明这种情形可实现。需给一例同样承认不变者显现却没有归属的安排，才能检验未决定之处。

**相关校读证明**　[PhG.shapeAndOwner](../companion/PhG.md#s16)
