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

概念与条件　[`indispensable`](../../PhilosophyLean/HegelSpiritRight.lean#L1267)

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

概念与条件　[`exhaustion`](../../PhilosophyLean/HegelSpiritRight.lean#L1187)

对一组已纳入考察的项，再没有可按规定关联添入的新项，恰好当这组项对关联封闭。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (s : X → Prop) . ¬(∃(u : X → Prop) . OpenOne(n, s, u)) ↔ ClosedUnder(n, s)
~~~

**范围**　加入一项只表示必须考察它。各项在自身孤立的说法上可能冲突，没有假定它们都是真的。

### 0744

反例　[`external_addition`](../../PhilosophyLean/HegelSpiritRight.lean#L1256)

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

概念与条件　[`differentiation`](../../PhilosophyLean/HegelSpiritRight.lean#L1242)

从只记开端的状态能添一次新项，且添完不能再走回原记录，恰好当开端有一步能到某个异于自身的项。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) . (∃(s : X → Prop) . OpenOne(n, Begun(a), s) ∧ ¬Develops(OpenOne(n), s, Begun(a))) ↔ (∃(b : X) . n(a, b) ∧ b ≠ a)
~~~

**范围**　记录只增不减，故不可逆。所检验的是首次分化，不是每一项都将继续分化。

### 0750

推论　[`justified`](../../PhilosophyLean/HegelSpiritRight.lean#L1205)

若从只记开端出发按要求逐次扩充，则所得记录中的每项都可以从开端展开到。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) . Develops(OpenOne(n), Begun(a), s) ⟶ (∀(z : X) . s(z) ⟶ Develops(n, a, z))
~~~

**范围**　证明逐次追溯所添的项。预定的关联若夹有外在指定的边，这道检验不会自行识别。

### 0751

推论　[`attainable`](../../PhilosophyLean/HegelSpiritRight.lean#L1220)

若眼前记录已按要求展开，且目的蕴含某一项，那么可以继续到一份包含这项的记录。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a, b : X) (s : X → Prop) . Develops(OpenOne(n), Begun(a), s) ⟶ ImpliedByPurpose(n, a, b) ⟶ (∃(t : X → Prop) . Develops(OpenOne(n), s, t) ∧ t(b))
~~~

**范围**　所得是存在一条延伸。若已经包含便不必再走，也没有要求每种选取次序都终将选到它。

### 0752

推论　[`completed`](../../PhilosophyLean/HegelSpiritRight.lean#L1233)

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

推论　[`finite_completion`](../../PhilosophyLean/HegelSpiritRight.lean#L1354)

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

概念与条件　[`discrepancy`](../../PhilosophyLean/HegelSpiritRight.lean#L1289)

从空标记能展开出一个不能撤销的差异记录，恰好当知与尺度未逐项相符。

~~~text
∀(X : 𝒰) (trial : Trial(X)) . (∃(u : Option(X) → Prop) . OpenOne(Contrast(trial), Begun(none), u) ∧ ¬Develops(OpenOne(Contrast(trial)), u, Begun(none))) ↔ ¬Fits(trial)
~~~

**范围**　none 是起始标记，表中确有一项左右不合才添入。不能撤销来自只增不减的记录法。

### 0759

推论　[`exact_differences`](../../PhilosophyLean/HegelSpiritRight.lean#L1306)

若由起始标记展开出的记录再无可加，则逐项看，有该项的标记恰好当知与尺度在它上面不相符。

~~~text
∀(X : 𝒰) (trial : Trial(X)) (u : Option(X) → Prop) . Develops(OpenOne(Contrast(trial)), Begun(none), u) ⟶ ¬(∃(v : Option(X) → Prop) . OpenOne(Contrast(trial), u, v)) ⟶ (∀(x : X) . u(some(x)) ↔ ¬(knows(trial, x) ↔ measure(trial, x)))
~~~

**范围**　所知与尺度均固定到这次比较结束。记录不一致没有自动生成下一种意识形态。

### 0760

推论　[`two_repairs`](../../PhilosophyLean/HegelSpiritRight.lean#L1323)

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

推论　[`two_constructions`](../../PhilosophyLean/HegelSpiritRight.lean#L1508)

若斜边分成两段，两直角边的平方各等于相应段与斜边的积，则两平方之和等于斜边平方。若两直角边和的平方等于斜边平方加两倍直角边之积，也得同一结果。

~~~text
∀(a, b, c : ℕ) . (Projection(a, b, c) ⟶ a · a + b · b = c · c) ∧ (Assembly(a, b, c) ⟶ a · a + b · b = c · c)
~~~

**范围**　长度取自然数。所给是两组面积等式，核算代数后果仍须几何构造另证它们适用。

### 0762

例证　[`dispensable_choice`](../../PhilosophyLean/HegelSpiritRight.lean#L1535)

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

概念与条件　[`test_immediate`](../../PhilosophyLean/HegelSpiritRight.lean#L1560)

从最初位置能指示出的各值，恰好与最初这个值所定的单项尺度符合，当且仅当一切可达位置都给出与起点相同的值。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i : I) . Fits(Immediate(r, v, i)) ↔ (∀(j : I) . Develops(r, i, j) ⟶ v(j) = v(i))
~~~

**范围**　零步保证初值也曾出现。“现在”的全部内容被初值穷尽是待检验的读法。

### 0766

推论　[`revision_required`](../../PhilosophyLean/HegelSpiritRight.lean#L1573)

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

概念与条件　[`movement_and_object`](../../PhilosophyLean/HegelSpiritRight.lean#L1587)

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

推论　[`determinate_result`](../../PhilosophyLean/HegelSpiritRight.lean#L1598)

若初次指示的差异清单已从开端展开到无可再添，则某值属运动的共同内容，恰好当它是初值或已在差异清单中。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i : I) (s : Option(X) → Prop) . Develops(OpenOne(Contrast(Immediate(r, v, i))), Begun(none), s) ⟶ ¬(∃(t : Option(X) → Prop) . OpenOne(Contrast(Immediate(r, v, i)), s, t)) ⟶ (∀(x : X) . Collected(r, v, i, x) ↔ x = v(i) ∨ s(some(x)))
~~~

**范围**　这里的确定结果由原值和后来实际显出的差异组成。集合不记出现次序和重复次数。

### 0771

推论　[`remains_through_change`](../../PhilosophyLean/HegelSpiritRight.lean#L1628)

若从甲能到乙，两处出发展开的值全相同，恰好当甲所及的每一位置，都有乙所及的某位置重现它的值。

~~~text
∀(I, X : 𝒰) (r : I → I → Prop) (v : I → X) (i, j : I) . Develops(r, i, j) ⟶ ((∀(x : X) . Collected(r, v, i, x) ↔ Collected(r, v, j, x)) ↔ (∀(k : I) . Develops(r, i, k) ⟶ (∃(l : I) . Develops(r, j, l) ∧ v(l) = v(k))))
~~~

**范围**　后来相同的值可以出现在别处，并未要求后来重新回到早先那一刻。

### 0772

例证　[`successive_now`](../../PhilosophyLean/HegelSpiritRight.lean#L1649)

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

概念与条件　[`retained_content`](../../PhilosophyLean/HegelSpiritRight.lean#L1689)

某性质在收集起来的内容中有一处成立，恰好当沿指示运动可达的一处呈现具有它。

~~~text
∀(I, P, D : 𝒰) (r : I → I → Prop) (v : I → D) (i : I) (h : D → P → Prop) (p : P) . Somewhere(Collected(r, v, i), h, p) ↔ (∃(j : I) . Develops(r, i, j) ∧ h(v(j), p))
~~~

**范围**　把内容的间接规定还原为可以指明的位置。没有说任何具有这性质的值都曾出现。

### 0774

反例　[`separated_parts`](../../PhilosophyLean/HegelSpiritRight.lean#L1702)

可以从每一位置收集到的内容相同，两种性质各有所在，却没有一个位置两者兼有。

~~~text
[r : 𝔹 → 𝔹 → Prop ≔ λ(x, x′ : 𝔹) . ⊤] [h : 𝔹 → 𝔹 → Prop ≔ λ(d, p : 𝔹) . d = p] (∀(i, j, p : 𝔹) . Collected(r, id, i, p) ↔ Collected(r, id, j, p)) ∧ (∀(i, p : 𝔹) . Somewhere(Collected(r, id, i), h, p)) ∧ ¬(∃(d : 𝔹) . h(d, true) ∧ h(d, false))
~~~

**范围**　两位置都可互达，性质按位置分开。各处合看见到二者还不能解释同一处的并有。

### 0775

推论　[`distributed`](../../PhilosophyLean/HegelSpiritRight.lean#L1717)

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

推论　[`salt`](../../PhilosophyLean/HegelSpiritRight.lean#L1735)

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

概念与条件　[`two_attributions`](../../PhilosophyLean/HegelSpiritRight.lean#L1749)

若把物与感受一端配成报告，单看物和单看感受一端两种办法都能判明报告，恰好当任意一份报告成立就使任一别的配对也成立。

~~~text
∀(D, S : 𝒰) (report : D → S → Prop) . Expresses(π₁, Report(report)) ∧ Expresses(π₂, Report(report)) ↔ (∀(d, e : D) (s, t : S) . report(d, s) ⟶ report(e, t))
~~~

**范围**　两项单独足够须同时成立，且容许任意交叉配对。后一条件也容许从无报告成立。

### 0779

推论　[`crossed_tests`](../../PhilosophyLean/HegelSpiritRight.lean#L1762)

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

推论　[`character_and_relation`](../../PhilosophyLean/HegelSpiritRight.lean#L1776)

若甲具有某性质而乙没有，则在全域中甲可就此与人相对，仅在甲自身的域内却不能。固定甲的属性记录，不能读出任取范围内有无这种对立。

~~~text
∀(P, D : 𝒰) (h : D → P → Prop) (d, e : D) (p : P) . h(d, p) ⟶ ¬h(e, p) ⟶ Opposed(λ(x : D) . ⊤, h, d, p) ∧ ¬Opposed(λ(x : D) . x = d, h, d, p) ∧ ¬Expresses(λ(x : D → Prop) . h(d), λ(scope : D → Prop) . Opposed(scope, h, d, p))
~~~

**范围**　对立取为域内有缺少同一性质的对照项。没有把所有否定关系都化成集合补集。

### 0781

例证　[`necessary_without_characterising`](../../PhilosophyLean/HegelSpiritRight.lean#L1790)

可有实际非空的类别，该类每项均有某细节，依第一坐标能识别该类，单据细节的有无却不能识别。

~~~text
∃(kind, detail : 𝔹 × 𝔹 → Prop) . (∃(x : 𝔹 × 𝔹) . kind(x)) ∧ (∀(x : 𝔹 × 𝔹) . kind(x) ⟶ detail(x)) ∧ Expresses(π₁, kind) ∧ ¬Expresses(detail, kind)
~~~

**范围**　非本质在此仅试读为不足以区分。若取为可有可无，结论会改变。

### 0782

推论　[`return_to_object`](../../PhilosophyLean/HegelSpiritRight.lean#L1805)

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

推论　[`both_moments`](../../PhilosophyLean/HegelSpiritRight.lean#L1827)

若从每一位置都能走一步换到另一形态，则在任何起点只取当前形态都不能符合，收集起来的内容则含两种形态。

~~~text
∀(I : 𝒰) (r : I → I → Prop) (phase : I → 𝔹) . Moves(r, phase) ⟶ (∀(i : I) . ¬Fits(Immediate(r, phase, i)) ∧ (∀(b : 𝔹) . Collected(r, phase, i, b)))
~~~

**范围**　限定恰两种形态，要求可转到另一种，没有说每条边都必须改变或在物理时间中交替。

### 0784

推论　[`no_private_invariant`](../../PhilosophyLean/HegelSpiritRight.lean#L1843)

在上述可变换两面的条件下，若一项规定沿边保留且只靠目前是哪一面就能认出，那么任一处有它就处处有它。

~~~text
∀(I : 𝒰) (r : I → I → Prop) (phase : I → 𝔹) (P : I → Prop) . Moves(r, phase) ⟶ ClosedUnder(r, P) ⟶ Expresses(phase, P) ⟶ (∀(i, j : I) . P(i) ⟶ P(j))
~~~

**范围**　先有一例才推出全域成立。限定只看两面那一位，专属某一处的其他信息未在内。

### 0785

反例　[`residue`](../../PhilosophyLean/HegelSpiritRight.lean#L1855)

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

推论　[`counterpart`](../../PhilosophyLean/HegelSpiritRight.lean#L1877)

若第一列每处能沿关系换到另一面，第二列在每处都与第一列相反，则第二列也每处能换面，每处出发都可收集到两面。

~~~text
∀(I : 𝒰) (r : I → I → Prop) (p, q : I → 𝔹) . Moves(r, p) ⟶ (∀(i : I) . q(i) ≠ p(i)) ⟶ Moves(r, q) ∧ (∀(i : I) (b : 𝔹) . Collected(r, q, i, b))
~~~

**范围**　两列共用同一条边且始终相反，靠两值穷尽才能传给另一列。

### 0787

反例　[`two_separate_sources`](../../PhilosophyLean/HegelSpiritRight.lean#L1890)

对每一面都找得到不同于它的另一面，却找不到一个固定的面同时异于所有面。

~~~text
(∀(i : 𝔹) . ∃(k : 𝔹) . k ≠ i) ∧ ¬(∃(k : 𝔹) . ∀(i : 𝔹) . k ≠ i)
~~~

**范围**　先分别寻找激发来源不能指定同一个对方。允许对方随之变换时，才有上一条的构造。

### 0788

概念与条件　[`reciprocal_support`](../../PhilosophyLean/HegelSpiritRight.lean#L1897)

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

概念与条件　[`exact_invariant`](../../PhilosophyLean/HegelSpiritRight.lean#L1913)

一项规定在同时翻转两位时总被保留，恰好当仅看两位相同与否就能认出这项规定。

~~~text
∀(P : 𝔹 × 𝔹 → Prop) . (∀(q : 𝔹 × 𝔹) . P(q) ⟶ P(Reverse(q))) ↔ Expresses(Aligned, P)
~~~

**范围**　第一位读作媒介，第二位读作激发者。同时翻转两次复原，故单向保留已足够。

### 0790

推论　[`two_pairings`](../../PhilosophyLean/HegelSpiritRight.lean#L1934)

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

反例　[`empty_and_unseen`](../../PhilosophyLean/HegelSpiritRight.lean#L1956)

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

推论　[`law_and_instance`](../../PhilosophyLean/HegelSpiritRight.lean#L1967)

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

概念与条件　[`bundled_laws_retain_each`](../../PhilosophyLean/HegelSpiritRight.lean#L2683)

某事例符合捆在一起的法则，恰好当它逐条符合所列法则。

~~~text
∀(I, X : 𝒰) (law : I → X → Prop) (x : X) . Bundle(law, x) ↔ (∀(i : I) . law(i, x))
~~~

**范围**　Bundle 直接如此定义。合取保存各项限制，还未说明为什么它们来自同一原理。

### 0795

反例　[`general_attraction_does_not_fix_determinate_law`](../../PhilosophyLean/HegelSpiritRight.lean#L2694)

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

推论　[`opposite_is_necessary_only_conditionally`](../../PhilosophyLean/HegelSpiritRight.lean#L2712)

若任一极出现都带来相反一极，则肯定极出现可推出另一极出现。也有满足这种配对规则却无一极出现的例子。

~~~text
(∀(appears : 𝔹 → Prop) . PairedAppearance(appears) ⟶ appears(true) ⟶ appears(false)) ∧ (∃(appears : 𝔹 → Prop) . PairedAppearance(appears) ∧ ¬(∃(pole : 𝔹) . appears(pole)))
~~~

**范围**　前件无人满足时规则空真。要说现实的力有所表现还须存在或发生的条件。

### 0797

反例　[`simple_force_does_not_determine_internal_pairing`](../../PhilosophyLean/HegelSpiritRight.lean#L2732)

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

反例　[`mere_division_does_not_fix_relation`](../../PhilosophyLean/HegelSpiritRight.lean#L2747)

仅有已分作两方面的记录，判不出两方面的取值是否相同。

~~~text
¬Expresses(TwoMoments, λ(q : 𝔹 × 𝔹) . π₁(q) = π₂(q))
~~~

**范围**　TwoMoments 舍去两面各自的值。未写出具体运动，特别没有把速度当成只可取两值的量。

### 0799

推论　[`tautological_explanation_adds_no_content`](../../PhilosophyLean/HegelSpiritRight.lean#L2761)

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

推论　[`second_law_reverses_and_returns`](../../PhilosophyLean/HegelSpiritRight.lean#L3248)

若第二法则规定对每一值都取它的相反值，则一步异于自身，连做两次回到原值。

~~~text
∀(turn : 𝔹 → 𝔹) . SecondLaw(turn) ⟶ (∀(b : 𝔹) . turn(b) ≠ b ∧ turn(turn(b)) = b)
~~~

**范围**　取值限于两项，运算逐点给定。任一较宽的转化关系没有自动取得周期二。

### 0801

反例　[`inversion_does_not_choose_two_worlds`](../../PhilosophyLean/HegelSpiritRight.lean#L3262)

有一种反转和两份不同的世界安排，两份都满足所定义的相容条件。

~~~text
∃(turn, first, second : 𝔹 → 𝔹) . CompatiblePresentation(first, turn) ∧ CompatiblePresentation(second, turn) ∧ first ≠ second
~~~

**范围**　相容的定义完全没有使用安排参数。这只暴露规定不足，未证明两种实质解释都能合于黑格尔的行文。

**相关校读证明**　[PhG.oppositeSides](../companion/PhG.md#s5)

### 0802

概念与条件　[`punishment_restores_and_ends_its_own_motion`](../../PhilosophyLean/HegelSpiritRight.lean#L3285)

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

例证　[`bool_internal_difference`](../../PhilosophyLean/HegelSpiritRight.lean#L3295)

在两值域上，取相反值处处有别且做两次复原，符合这里的内在差别条件。

~~~text
InternalDifference(opposite)
~~~

**范围**　定义只取无不动点的对合。没有表达每一项须经另一项才有其自身规定。

### 0804

反例　[`bare_unity_loses_which_opposite`](../../PhilosophyLean/HegelSpiritRight.lean#L3302)

若两端只留下同一个统一标记，就不能据此指出处在哪一端。

~~~text
¬Expresses(bareUnity, λ(b : 𝔹) . b = true)
~~~

**范围**　失去差别由常值映射造成。要保留有区别的统一需要更多结构。

### 0805

反例　[`internal_difference_does_not_yet_give_reflection`](../../PhilosophyLean/HegelSpiritRight.lean#L3320)

同一反转既能配上未觉察标记也能配上觉察标记，两标记有别。

~~~text
ReflectiveReading(false, opposite) ∧ ReflectiveReading(true, opposite) ∧ false ≠ true
~~~

**范围**　ReflectiveReading 没有使用觉察参数。因而这里只说明现有公式没有回答反思如何发生。

### 0806

例证　[`distinguished_positions_same_subject`](../../PhilosophyLean/HegelSpiritRight.lean#L3333)

可以有两个不同的位置，主体却相同。

~~~text
∃(a, b : SelfPosition) . a ≠ b ∧ subject(a) = subject(b)
~~~

**范围**　位置由不同极标记，主体域只有一项。没有给出由知性活动到主体自知的过渡理由。

## 从他在返回的自我意识与有生命的对象

[自我意识 ¶¶166–168，GW 9，103–105 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-167>)

> Tautologie des: Ich bin Ich

「我就是我」里，差别一经作出便已消失。要有从他在返回自身的运动，差别对意识还得有存在的形态。意识把眼前的对象看作有待取消的东西。黑格尔接着写，这个对象自在地也已经返回自身，因而是有生命的。

### 0807

推论　[`returnFromOtherness`](../../PhilosophyLean/HegelSpiritRight.lean#L4008)

若自我意识是从他在返回自身的运动，这种返回又要求意识区分出来的某个差别对它也具有存在的形态，那么每个差别都一经区分便失去这种形态的场合，既没有这种返回，也还没有自我意识。

~~~text
∀(S, D : 𝒰) (selfAware, returns : S → Prop) (distinguishes, subsists : S → D → Prop) (s : S) . (∀(x : S) . selfAware(x) ⟶ returns(x)) ⟶ (∀(x : S) . returns(x) ⟶ (∃(d : D) . distinguishes(x,d) ∧ subsists(x,d))) ⟶ (∀(d : D) . distinguishes(s,d) ⟶ ¬subsists(s,d)) ⟶ ¬returns(s) ∧ ¬selfAware(s)
~~~

**范围**　S 取意识的形态，D 取它所作的区别。第 167 段把一经区分就已取消的情形称作静止的同语反复。这里的存续只要求差别对意识也有存在的形态。

### 0808

推论　[`objectOfDesireIsLiving`](../../PhilosophyLean/HegelSpiritRight.lean#L4034)

设欲望已有直接对象。若每个这样的对象对自我意识都带着否定的标记，而自在地又已反思回自身，这种反思使它成为有生命的东西，作为有生命的东西它又有独立性，那么有同一直接对象对欲望带着否定的标记，又有生命和独立性。

~~~text
∀(A, O : 𝒰) (immediate, negativeFor : A → O → Prop) (reflects, living, independent : O → Prop) (a : A) . (∃(o : O) . immediate(a,o)) ⟶ (∀(o : O) . immediate(a,o) ⟶ negativeFor(a,o) ∧ reflects(o)) ⟶ (∀(o : O) . reflects(o) ⟶ living(o)) ⟶ (∀(o : O) . living(o) ⟶ independent(o)) ⟶ (∃(o : O) . immediate(a,o) ∧ negativeFor(a,o) ∧ living(o) ∧ independent(o))
~~~

**范围**　第 167 段先说有双重对象，第二个是自我意识自己。这里接读第 168 段对第一个对象的说明。自在的独立性先是对我们而言，欲望在满足中才经验到它。

## 个体在耗用他物中维持自身

[自我意识 ¶¶169–173，GW 9，105–107 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-171>)

> das Aufheben des individuellen Bestehens

个体形态从普遍的生命中分出，靠耗用与它相对的东西来维持自己。恰在这样做时，它也消解了赖以自立的对立。生命在消解中又分出形态。返回的统一把这些环节都包含在自身中。

### 0809

推论　[`lifeArticulatesItself`](../../PhilosophyLean/HegelSpiritRight.lean#L4050)

在同一生命过程中，设有个体形态维持自身。若这种维持要耗用与之相对的他物，由此也就消解了它赖以自立的对立，而这种消解又使生命本身分化，分化便有形态产生，则在维持某一形态、消解其独立对立的这个过程中也有形态生成。

~~~text
∀(P, F : 𝒰) (maintains, consumesOther, dissolves, takesShape : P → F → Prop) (divides : P → Prop) (p : P) . (∃(f : F) . maintains(p,f)) ⟶ (∀(f : F) . maintains(p,f) ⟶ consumesOther(p,f)) ⟶ (∀(f : F) . consumesOther(p,f) ⟶ dissolves(p,f)) ⟶ (∀(f : F) . dissolves(p,f) ⟶ divides(p)) ⟶ (∀(q : P) . divides(q) ⟶ (∃(g : F) . takesShape(q,g))) ⟶ (∃(f, g : F) . maintains(p,f) ∧ dissolves(p,f) ∧ takesShape(p,g))
~~~

**范围**　第 171 段把前一层转折放在耗用他物的活动里，再从同一生命实体的分化说明后一层转折。两个形态各有一个量词，所要求的是过程相同。没有预定重新出现的就是原有的个体。

**相关校读证明**　[PhG.reflectedUnity](../companion/PhG.md#s6)

## 欲望的对象须在场

[自我意识 ¶¶174–175，GW 9，107–108 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-174>)

> daß dies Aufheben sei

自我意识以取消独立的对象来取得自身的确定性。要取消它，须先有这个对象。满足使这一依赖关系显现出来。

### 0810

推论　[`desire_depends_on_its_object`](../../PhilosophyLean/HegelSpiritRight.lean#L4066)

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

推论　[`independent_object_regenerates`](../../PhilosophyLean/HegelSpiritRight.lean#L4072)

设欲望由取消在场的对象得到满足，并且每次取消之后欲望又生，也又有对象。于是欲望复起，先前有对象在场并被取消，后来又有对象。

~~~text
∀(O : 𝒰) (present, cancelled, later : O → Prop) (desire : Prop) . Satisfaction(present, cancelled) ⟶ (∀(o : O) . cancelled(o) ⟶ desire ∧ (∃(y : O) . later(y))) ⟶ desire ∧ (∃(x, y : O) . present(x) ∧ cancelled(x) ∧ later(y))
~~~

**范围**　再生产对象和欲望是第 175 段给出的条件。先后的对象各有一个量词，原句没有规定两者在数上同一。

## 在自行否定中仍独立的对象

[自我意识 ¶¶175–177，GW 9，107–109 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-176>)

> Die unterschiedene, nur lebendige Gestalt

生命形态在生命的过程中也自行取消独立性，随它的差别而消失。要让欲望得到所求的满足，对象须在自行否定中仍独立。黑格尔从这一规定说到有生命的自我意识。

### 0812

推论　[`satisfactionInAnotherSelf`](../../PhilosophyLean/HegelSpiritRight.lean#L4098)

若自我意识要在某一他物中达到满足，须由这个他物自己实行否定，并且它在这一否定中仍独立，而能自行否定又在其中独立的对象是自我意识，那么自我意识只能在一个对它为他者的自我意识中得到这种满足。

~~~text
∀(A : 𝒰) (satisfiedIn, otherFor : A → A → Prop) (negatesItself, independentInNegation, selfConscious : A → Prop) (a : A) . (∀(x : A) . satisfiedIn(a,x) ⟶ otherFor(a,x) ∧ negatesItself(x)) ⟶ (∀(x : A) . satisfiedIn(a,x) ⟶ negatesItself(x) ⟶ independentInNegation(x)) ⟶ (∀(x : A) . negatesItself(x) ⟶ independentInNegation(x) ⟶ selfConscious(x)) ⟶ (∀(x : A) . satisfiedIn(a,x) ⟶ otherFor(a,x) ∧ selfConscious(x))
~~~

**范围**　取欲望已经经验到自己依赖对象之后的要求。otherFor 指对象相对于这一自我意识的他在。第 176 段把保持独立的自行否定同生命形态的消解分开。到第 177 段，另一个自我意识正是对象。

### 0813

推论　[`disappearanceOfTheLivingShape`](../../PhilosophyLean/HegelSpiritRight.lean#L4083)

设有仅仅有生命的形态在生命过程中取消自己的独立性，且这种形态随其差别的取消便不再是原来那个独立形态。若这里要求的对象须自行取消差别而在其中仍独立，就既有自行取消差别而不能保持独立的实例，又可知凡满足这一要求的对象都超出了仅仅有生命的形态。

~~~text
∀(O : 𝒰) (merelyLiving, cancels, remains, adequate : O → Prop) . (∀(x : O) . merelyLiving(x) ⟶ cancels(x) ⟶ ¬remains(x)) ⟶ (∀(x : O) . adequate(x) ⟶ cancels(x) ∧ remains(x)) ⟶ (∃(x : O) . merelyLiving(x) ∧ cancels(x)) ⟶ (∃(x : O) . cancels(x) ∧ ¬remains(x)) ∧ (∀(x : O) . adequate(x) ⟶ ¬merelyLiving(x))
~~~

**范围**　第 176 段让生命形态也有自己的否定。remains 所指是在否定中保持这一独立性。这里比较的是两种自行否定，前者也有能动的一面。

## 各自做出向对方所要求的事

[自我意识 A，¶¶178–184，GW 9，109–110 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-178>)

> für ein Anderes an und für sich

自我意识要为另一个自我意识所承认。到第 182 段，双方各自做出向对方要求的事，都能看见对方也在做。第 184 段回指力的游戏，先前只对我们显出的活动，现在双方自己也看到了。

### 0814

推论　[`actionAskedOfTheOther`](../../PhilosophyLean/HegelSpiritRight.lean#L4111)

在承认的运动实现时，若每一方自己都做它要求对方做的事，又看见对方也做自己做的事，而这里的看见要求对方确实这样做了，那么就每一项这样的要求而言，双方都做了所要求的事，提出要求的一方也看见了对方这样做。

~~~text
∀(A, D : 𝒰) (enacted : A → A → Prop) (asks, sees : A → A → D → Prop) (does : A → D → Prop) . (∀(x, y : A) (d : D) . enacted(x,y) ⟶ asks(x,y,d) ⟶ does(x,d)) ⟶ (∀(x, y : A) (d : D) . enacted(x,y) ⟶ does(x,d) ⟶ sees(x,y,d)) ⟶ (∀(x, y : A) (d : D) . sees(x,y,d) ⟶ does(y,d)) ⟶ (∀(a, b : A) (d : D) . enacted(a,b) ⟶ asks(a,b,d) ⟶ does(a,d) ∧ does(b,d) ∧ sees(a,b,d))
~~~

**范围**　D 记所做的事的内容。两方的活动各归各自，内容同一。第 182 段用「每一方」逐句回指两者。第 184 段又说，先前在力的游戏中对我们才有的东西，在这里对两端自身也有了。

**相关校读证明**　[PhG.eachSeesTheOther](../companion/PhG.md#s7) · [PhG.whatEachDoesOnItself](../companion/PhG.md#s8)

## 彼此相遇时各自的确定性

[自我意识 A，¶¶185–186，GW 9，110–111 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-186>)

> Gewißheit von sich noch keine Wahrheit

第 185 段预告承认者和被承认者将各居一端。第 186 段从两者最初怎样见到对方写起。双方各自确信自己，出现在对方眼前却还只是沉浸于生命中的独立形体。

### 0815

推论　[`certaintyBeforeTheTest`](../../PhilosophyLean/HegelSpiritRight.lean#L4151)

设双方各自确信自己，彼此却都还只以寻常对象的样子出现。若在这种直接相遇中各自还没有向对方显出纯粹的自为存在，而每一方的确定性取得真理又须对方向它这样显示自己，那么双方虽各自确信自己，各自的确定性却都还没有取得这种真理。

~~~text
∀(A : 𝒰) (certain : A → Prop) (appearsAsThing, showsIndependence, verified : A → A → Prop) (a, b : A) . certain(a) ⟶ certain(b) ⟶ appearsAsThing(a,b) ⟶ appearsAsThing(b,a) ⟶ (∀(x, y : A) . appearsAsThing(x,y) ⟶ ¬showsIndependence(x,y)) ⟶ (∀(x, y : A) . verified(x,y) ⟶ showsIndependence(y,x)) ⟶ (certain(a) ∧ ¬verified(a,b)) ∧ (certain(b) ∧ ¬verified(b,a))
~~~

**范围**　第 185 段先提示承认将显出不平等的一面。到第 186 段写最初相遇，双方还处在同样的情形。showsIndependence 的前项是作出显示的一方，后项是向谁显示。

## 死亡所取消的确证

[自我意识 A，¶¶187–189，GW 9，111–112 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-188>)

> Bewährung aber durch den Tod

双方拿生命作担保，要向彼此表明自己能超出直接的生命。真的死了，也就中断了借对方回到自己的活动。这场经验使意识看出，生命同纯粹的自我意识一样是它的本质环节。

### 0816

推论　[`deathEndsTheExchange`](../../PhilosophyLean/HegelSpiritRight.lean#L4163)

若争斗中死亡的一方不能存续，而各自经对方回到自身须双方都经受住这次否定继续存在，所求的承认又须有这种返回，那么任一方在争斗中死去，两方都不能再经对方回到自己，也都得不到这次考验所求的承认。

~~~text
∀(A : 𝒰) (falls, survives : A → Prop) (returnsThrough, achieved : A → A → Prop) (a, b : A) . (∀(x : A) . falls(x) ⟶ ¬survives(x)) ⟶ (∀(x, y : A) . returnsThrough(x,y) ⟶ survives(x) ∧ survives(y)) ⟶ (∀(x, y : A) . achieved(x,y) ⟶ returnsThrough(x,y)) ⟶ (falls(a) ∨ falls(b)) ⟶ ¬returnsThrough(a,b) ∧ ¬returnsThrough(b,a) ∧ ¬achieved(a,b) ∧ ¬achieved(b,a)
~~~

**范围**　第 188 段说双方不能再通过意识把自己交还给对方并从对方收回自身。这里把每一方向的返回都需两端存续作为前提。所考察的是这次争斗能否成就承认。

## 主人、服役者与物的中介

[自我意识 A，¶¶190–193，GW 9，112–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-190>)

> Der Herr ist das für sich seiende Bewußtsein

主人借服役者与物发生关系，物的独立一面留给后者去加工，他自己得到享用。给他确证的意识又恰好被他当作不独立者，所得承认因而同主人要求的独立性不相称。

### 0817

推论　[`mediated_enjoyment`](../../PhilosophyLean/HegelSpiritRight.lean#L4206)

设主人享用某物，所享用的都经过服役者的加工，物在加工中对服役者仍有独立性。于是就此次享用，可以指出经他加工、为这次享用作中介而对他仍有独立性的物。

~~~text
∀(O : 𝒰) (enjoys, works, resists : O → Prop) (via : O → O → Prop) (o : O) . enjoys(o) ⟶ (∀(x : O) . enjoys(x) ⟶ (∃(y : O) . via(x, y) ∧ works(y))) ⟶ (∀(y : O) . works(y) ⟶ resists(y)) ⟶ (∃(y : O) . via(o, y) ∧ works(y) ∧ resists(y))
~~~

**范围**　第 190 段还说主人也通过物与服役者发生关系。此式只写通过服役者而及于物的这一重中介。via 连接物在享用和加工中的两个规定。

**相关校读证明**　[PhG.workAsMiddle](../companion/PhG.md#s9) · [PhG.workedObject](../companion/PhG.md#s10)

### 0818

推论　[`dependent_confirmation`](../../PhilosophyLean/HegelSpiritRight.lean#L4216)

在这段主奴关系内，若主人确实得到确证，而作出这份确证的意识都不独立，则确有不独立的意识给他确证，这份确证没有来自独立的意识。

~~~text
∀(A : 𝒰) (confirms, independent : A → Prop) . (∃(s : A) . confirms(s)) ⟶ (∀(s : A) . confirms(s) ⟶ ¬independent(s)) ⟶ (∃(s : A) . confirms(s) ∧ ¬independent(s)) ∧ ¬(∃(s : A) . confirms(s) ∧ independent(s))
~~~

**范围**　量词只及第 192 段所述关系中的确证。给出这种确证的意识如何成了不独立的意识，要回看争斗和服役的过程。

## 物对劳动者的独立性与形式的持存

[自我意识 A，¶¶190、195–196，GW 9，112–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-195>)

> gehemmte Begierde, aufgehaltenes Verschwinden

服役者加工的物对他仍有独立性。主人因此能把加工留给他，自己获得享用。黑格尔转过来写服役者，这时正因为物仍独立，他对物的否定才能作为物的形式留在眼前。赋形也取消原先同他相对的形状。

### 0819

推论　[`labourHoldsBackDisappearance`](../../PhilosophyLean/HegelSpiritRight.lean#L4225)

设劳动者确有加工的物。他否定自己加工的物，物对他却仍有独立性。若这种否定在物仍独立时赋予它形式，物的独立性又使所赋形式得以留存，就有同一件物，受劳动者加工和否定，对他仍独立，承受并保有他赋予的形式。

~~~text
∀(A, O, F : 𝒰) (works, negates, stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O → F → Prop) (a : A) . (∃(o : O) . works(a,o)) ⟶ (∀(o : O) . works(a,o) ⟶ negates(a,o) ∧ stands(a,o)) ⟶ (∀(o : O) . negates(a,o) ⟶ stands(a,o) ⟶ (∃(f : F) . gives(a,o,f))) ⟶ (∀(o : O) (f : F) . stands(a,o) ⟶ gives(a,o,f) ⟶ lasts(o,f)) ⟶ (∃(o : O) (f : F) . works(a,o) ∧ negates(a,o) ∧ stands(a,o) ∧ gives(a,o,f) ∧ lasts(o,f))
~~~

**范围**　第 190 段说主人把物独立的一面留给服役者。第 195 段恰以这一面说明否定何以在对象中持存。第 824 项再写劳动者怎样在形式中认出自己的活动。

**相关校读证明**　[PhG.formAndRemoval](../companion/PhG.md#s18)

### 0820

推论　[`fear_service_formation_are_jointly_required`](../../PhilosophyLean/HegelSpiritRight.lean#L4240)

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

推论　[`skill_over_some_is_not_universal`](../../PhilosophyLean/HegelSpiritRight.lean#L5369)

若确有 a 能够驾驭的东西，也有 a 不能驾驭的东西，就可找出相异的两项，一项能驾驭，一项不能，因而这本领未及全部。

~~~text
∀(A, O : 𝒰) (masters : A → O → Prop) (a : A) . (∃(o : O) . masters(a, o)) ⟶ (∃(o : O) . ¬masters(a, o)) ⟶ (∃(x, y : O) . masters(a, x) ∧ ¬masters(a, y) ∧ x ≠ y) ∧ ¬(∀(o : O) . masters(a, o))
~~~

**范围**　第 196 段末所说的技能有其所能，也有其所限。用对象范围表示这层限制。

### 0826

推论　[`partial_fear`](../../PhilosophyLean/HegelSpiritRight.lean#L5378)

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

推论　[`form_for_us`](../../PhilosophyLean/HegelSpiritRight.lean#L5389)

设形式见于成形的物，自为存在见于主人。若形式和自为存在是同一的，便有同一内容两处都能见到，对这两者应用任一谓词也会得到同样的真值。

~~~text
∀(C : 𝒰) (form, self : C) (inThing, inLord : C → Prop) . inThing(form) ⟶ inLord(self) ⟶ form = self ⟶ (∃(c : C) . inThing(c) ∧ inLord(c)) ∧ (∀(description : C → Prop) . description(form) ↔ description(self))
~~~

**范围**　同一是第 197 段「对我们或自在地」给出的前提。形式化采用相等代换。服役意识此时仍把两者分开。

### 0828

推论　[`atHomeInTheConcept`](../../PhilosophyLean/HegelSpiritRight.lean#L5400)

若思维一个对象时把握它的确定内容，所把握的概念又直接就是自己的概念，因而在对象中仍与自己同在，且这样思维就是自由的，那么每当这样思维时，意识都是自由的，并有同一个确定内容，既是对象的内容，又被把握且直接被意识为自己的。

~~~text
∀(A, O, C : 𝒰) (thinks, atHome, freeIn : A → O → Prop) (content : O → C → Prop) (grasps, immediatelyOwn : A → C → Prop) . (∀(a : A) (o : O) . thinks(a,o) ⟶ (∃(c : C) . content(o,c) ∧ grasps(a,c))) ⟶ (∀(a : A) (c : C) . grasps(a,c) ⟶ immediatelyOwn(a,c)) ⟶ (∀(a : A) (o : O) (c : C) . content(o,c) ⟶ immediatelyOwn(a,c) ⟶ atHome(a,o)) ⟶ (∀(a : A) (o : O) . thinks(a,o) ⟶ atHome(a,o) ⟶ freeIn(a,o)) ⟶ (∀(a : A) (o : O) . thinks(a,o) ⟶ freeIn(a,o) ∧ (∃(c : C) . content(o,c) ∧ grasps(a,c) ∧ immediatelyOwn(a,c)))
~~~

**范围**　第 197 段的「我的概念」有直接性。若是表象，意识还须另行想起这是自己的表象。这里以概念活动中仍与自己同在为自由的根据。

### 0829

推论　[`stoic_freedom`](../../PhilosophyLean/HegelSpiritRight.lean#L289)

设 a 身在服役的依附处境，b 不在此处境，二者都在思维中行使自由。于是思维中的自由在这两种处境中都有，仅从它的行使推不出处境上已经脱离依附。

~~~text
∀(A : 𝒰) (thinking, dependent : A → Prop) (a, b : A) . dependent(a) ⟶ ¬dependent(b) ⟶ thinking(a) ⟶ thinking(b) ⟶ (∃(x : A) . thinking(x) ∧ dependent(x)) ∧ (∃(x : A) . thinking(x) ∧ ¬dependent(x)) ∧ ¬(∀(x : A) . thinking(x) ⟶ ¬dependent(x))
~~~

**范围**　第 199 段说「在王座上如同在锁链中」。dependent 只记后者的依附处境，thinking 取这里退回思想的自由活动之义。

## 斯多亚主义论行动的善和思想的真

[自我意识 B，¶¶200–201，GW 9，118–119 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-200>)

> Kriterium der Wahrheit überhaupt

把内容纳入思想，内容便不再以异己存在的面目出现。到要说明某一思想的具体内容，思维却还得接受给定的规定。黑格尔由此说明，拿思维同自身的一致回答何者为真、何者为善，斯多亚主义会遇到困难。

### 0830

推论　[`contentForActionAndThought`](../../PhilosophyLean/HegelSpiritRight.lean#L5416)

若要单凭思维指导行动，须从思维自身得出善的内容，要把握活的世界为思想体系，须从思维自身得出真的内容，而这里涉及的善或真的内容都从外部得到，其规定性又都未从思维自身产生，那么单凭这种抽象思维，两项要求都无法满足。

~~~text
∀(C : 𝒰) (suppliedByThought, givenFromOutside, good, trueContent : C → Prop) (guidesAction, graspsWorld : Prop) . (guidesAction ⟶ (∃(c : C) . good(c) ∧ suppliedByThought(c))) ⟶ (graspsWorld ⟶ (∃(c : C) . trueContent(c) ∧ suppliedByThought(c))) ⟶ (∀(c : C) . good(c) ∨ trueContent(c) ⟶ givenFromOutside(c)) ⟶ (∀(c : C) . givenFromOutside(c) ⟶ ¬suppliedByThought(c)) ⟶ ¬guidesAction ∧ ¬graspsWorld
~~~

**范围**　第 200 段先分别列出行动者和思维者的要求。说抽象思维的内容是给定的，指它脱离事物的多样性以后，自身只有思维的形式。结论限于用这个形式单独回答何者为善、何者为真。

### 0831

推论　[`determinacyOfTheGivenConcept`](../../PhilosophyLean/HegelSpiritRight.lean#L5435)

设这里涉及的善与真的内容都已纳入思维。内容一经思维就不再作为异己存在同意识相对，概念却总有规定性，且规定性仍是给定的。若规定性从外面取得，内容便不能单由思维产生。按第 830 项对行动和思想的要求，所思内容虽已失去异己存在的地位，却仍带有给定的规定，单凭抽象思维仍不能指导行动、把握活的世界。

~~~text
∀(C, D : 𝒰) (thought, alienBeing, good, trueContent, suppliedByThought : C → Prop) (determinedBy : C → D → Prop) (given : D → Prop) (guidesAction, graspsWorld : Prop) . (∀(c : C) . good(c) ∨ trueContent(c) ⟶ thought(c)) ⟶ (∀(c : C) . thought(c) ⟶ ¬alienBeing(c)) ⟶ (∀(c : C) . thought(c) ⟶ (∃(d : D) . determinedBy(c,d))) ⟶ (∀(c : C) (d : D) . thought(c) ⟶ determinedBy(c,d) ⟶ given(d)) ⟶ (∀(c : C) (d : D) . determinedBy(c,d) ⟶ given(d) ⟶ ¬suppliedByThought(c)) ⟶ (guidesAction ⟶ (∃(c : C) . good(c) ∧ suppliedByThought(c))) ⟶ (graspsWorld ⟶ (∃(c : C) . trueContent(c) ∧ suppliedByThought(c))) ⟶ (∀(c : C) . thought(c) ⟶ ¬alienBeing(c) ∧ (∃(d : D) . determinedBy(c,d) ∧ given(d))) ∧ ¬guidesAction ∧ ¬graspsWorld
~~~

**范围**　第 200 段先说在思维中消除内容作为异己存在的地位，再把异己性归到概念本身所带的规定性上。C 记所思内容，D 记规定性。这里从给定的规定性说明第 830 项中内容的来历。第 201 段据此说否定他在尚未完成。

## 怀疑者对自己的知觉和确信所作的否定

[自我意识 B，¶¶202–204，GW 9，119–120 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-204>)

> sein eigenes Verhalten zu ihm

怀疑者亲自使那些自称实在的东西消失。它也否定自己的知觉，否定自己为保住所信为真之物而作的诡辩。怀疑者由这样的活动亲自取得了自由的确信。

### 0832

推论　[`negatingHowTheObjectCounts`](../../PhilosophyLean/HegelSpiritRight.lean#L5460)

若怀疑者所否定的每个对象都有一种由他自己使之算作实在的方式，而怀疑的否定也及于使这个对象有效的方式，那么就每个这样的对象，都有怀疑者自己对待它的一种方式也被他否定。

~~~text
∀(A, O, R : 𝒰) (questions : A → O → Prop) (takesAsReal : A → O → R → Prop) (setsAside : A → R → Prop) (a : A) . (∀(o : O) . questions(a,o) ⟶ (∃(r : R) . takesAsReal(a,o,r))) ⟶ (∀(o : O) (r : R) . questions(a,o) ⟶ takesAsReal(a,o,r) ⟶ setsAside(a,r)) ⟶ (∀(o : O) . questions(a,o) ⟶ (∃(r : R) . takesAsReal(a,o,r) ∧ setsAside(a,r)))
~~~

**范围**　第 204 段列出自己的知觉和对行将失去的真理的固守。takesAsReal 将主体、对象和使对象算作实在的活动连在一起。取曾以这种方式对待它的对象来考察。

## 怀疑意识在自己的言行中往复

[自我意识 B，¶¶204–206，GW 9，119–121 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-205>)

> das Aussprechen ist

怀疑者说出绝对的消逝，这句发言本身却存在。它说看和听虚妄，自己还在看、在听。它在否定一切固定规定中自觉自由，恰在这种否定中又不断和偶然的个别事物打交道。黑格尔还写到它怎样应答别人的话。

### 0833

推论　[`speakingAndSeeing`](../../PhilosophyLean/HegelSpiritRight.lean#L5472)

设怀疑者说出绝对的消逝，说出这话是他自己的活动，凡他做的事都确实发生。他又把看和听都说成虚妄，自己却在看也在听。由此可见，说出绝对消逝这件事本身就发生了。就看和听分别说来，他都亲自在做那件被他说成虚妄的事。

~~~text
∀(A, E, K : 𝒰) (proclaimsVanishing : A → E → Prop) (declaresNull : A → K → Prop) (engages : A → K → Prop) (does : A → E → Prop) (occurs : E → Prop) (a : A) (seeing, hearing : K) . (∃(e : E) . proclaimsVanishing(a,e)) ⟶ (∀(e : E) . proclaimsVanishing(a,e) ⟶ does(a,e)) ⟶ (∀(e : E) . does(a,e) ⟶ occurs(e)) ⟶ (declaresNull(a,seeing) ∧ declaresNull(a,hearing)) ⟶ (engages(a,seeing) ∧ engages(a,hearing)) ⟶ (∃(e : E) . proclaimsVanishing(a,e) ∧ does(a,e) ∧ occurs(e)) ∧ (∀(k : K) . k = seeing ∨ k = hearing ⟶ declaresNull(a,k) ∧ engages(a,k))
~~~

**范围**　第 205 段从「说出这件事存在」接着举出看和听。occurs 说发言这件事发生，declaresNull 说怀疑者如何评断所说到的活动。两句的主语都是这个正在活动的意识。

### 0834

推论　[`tranquillityInNegation`](../../PhilosophyLean/HegelSpiritRight.lean#L5492)

若怀疑者得以维持自由的确信，是由于他在否定某种偶然的个别规定，而否定某个规定本身就得同它打交道，那么在这种确信中就能指出一项偶然规定，怀疑者正以否定它的活动同它打交道。

~~~text
∀(A, D : 𝒰) (assured : A → Prop) (negates, occupiedWith : A → D → Prop) (contingent : D → Prop) . (∀(a : A) . assured(a) ⟶ (∃(d : D) . contingent(d) ∧ negates(a,d))) ⟶ (∀(a : A) (d : D) . negates(a,d) ⟶ occupiedWith(a,d)) ⟶ (∀(a : A) . assured(a) ⟶ (∃(d : D) . contingent(d) ∧ negates(a,d) ∧ occupiedWith(a,d)))
~~~

**范围**　第 205 段的安静是思维自己的安静。黑格尔说明，由此又会落回偶然性，因为活动着的否定性所周旋的总是个别的东西。

### 0835

推论　[`answeringWhatWasJustSaid`](../../PhilosophyLean/HegelSpiritRight.lean#L5504)

有人向怀疑者指出相等。设他听到这样的话便指出不相等，他用以作答的那句不相等又被人摆到他面前，遇到这样的质问他便指出相等。这样就有先后两次回答，头一次指出不相等，第二次恰好针对自己刚才说出的那句不相等又指出相等。

~~~text
∀(U : 𝒰) (equalClaim, unequalClaim, putToSceptic : U → Prop) (answer : U → U → Prop) (u : U) . equalClaim(u) ⟶ putToSceptic(u) ⟶ (∀(x : U) . equalClaim(x) ⟶ putToSceptic(x) ⟶ (∃(y : U) . answer(y,x) ∧ unequalClaim(y))) ⟶ (∀(y : U) . answer(y,u) ⟶ unequalClaim(y) ⟶ putToSceptic(y)) ⟶ (∀(y : U) . unequalClaim(y) ⟶ putToSceptic(y) ⟶ (∃(z : U) . answer(z,y) ∧ equalClaim(z))) ⟶ (∃(v, w : U) . answer(v,u) ∧ unequalClaim(v) ∧ putToSceptic(v) ∧ answer(w,v) ∧ equalClaim(w))
~~~

**范围**　第 205 段用「它刚才说出的」连接两次答话。answer 的前项是回答，后项是对方拿来质问的话。把头一次回答再摆到他面前，才有第二次回答。

### 0836

推论　[`whatMovesTheSceptic`](../../PhilosophyLean/HegelSpiritRight.lean#L299)

若怀疑者所说的某个虚妄的伦理规定恰在支配他的一项行动，而言行相合要求不把自己奉行的规定宣布为虚妄，那么他在这里言行不合。

~~~text
∀(A, D, E : 𝒰) (denies : A → D → Prop) (acts : A → E → Prop) (moves : D → E → Prop) (inAccord : A → Prop) (a : A) . (∃(e : E) (d : D) . acts(a,e) ∧ moves(d,e) ∧ denies(a,d)) ⟶ (∀(x : A) (e : E) (d : D) . inAccord(x) ⟶ acts(x,e) ⟶ moves(d,e) ⟶ ¬denies(x,d)) ⟶ ¬inAccord(a)
~~~

**范围**　第 205 段写怀疑者自己把宣布为虚妄的伦理规定当作行动的力量。第二项前提说明这里怎样从这种实践关系读出言行相抵。同一项规定既是他说到的，也是他自己奉行的。

## 不幸意识向不变者上升

[自我意识 B，¶¶206–209，GW 9，121–123 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-209>)

> ein Kampf gegen einen Feind

在怀疑意识那里轮番出现的两种意识，如今在一个意识里彼此对立。它把自己看作变易而无关本质的个别者，把本质安置在不变者一边。想要超出这种个别性，向不变者上升的却仍是它自己。

### 0837

推论　[`individualityInTheAscent`](../../PhilosophyLean/HegelSpiritRight.lean#L5521)

若这个意识向不变者上升时仍意识到自己，此时它所意识到的自己又正是同不变者相对的个别者，且不变者在这里正是经这样的上升向它呈现，那么只要确有这种呈现，就有一次不变者与它自己的个别性一道呈现，没有一次不变者呈现而个别性消失。

~~~text
∀(A, E : 𝒰) (rises, consciousOfSelf : A → E → Prop) (presentTo, asIndividual : A → E → Prop) (a : A) . (∀(e : E) . rises(a,e) ⟶ consciousOfSelf(a,e)) ⟶ (∀(e : E) . rises(a,e) ⟶ consciousOfSelf(a,e) ⟶ asIndividual(a,e)) ⟶ (∀(e : E) . presentTo(a,e) ⟶ rises(a,e)) ⟶ (∃(e : E) . presentTo(a,e)) ⟶ (∃(e : E) . presentTo(a,e) ∧ asIndividual(a,e)) ∧ ¬(∃(e : E) . presentTo(a,e) ∧ ¬asIndividual(a,e))
~~~

**范围**　第 209 段把「胜利倒是失败」落在上升的活动上。E 只取这里的不幸意识在上升中的经验。presentTo 记不变者向它呈现，asIndividual 记它意识到自己是这个个别者。

## 个别性在不变者身上出现

[自我意识 B，¶¶210–212，GW 9，123–124 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-210>)

> Gestalt des Unwandelbaren

第 210 段列出三种关系。个别者最初同不变者相对，继而在不变者身上也见到个别形象，最后才在其中认出自己。黑格尔接着细写第二种关系，那个形象一旦作为感性现实出现，便有了时间和空间上的距离。

### 0838

推论　[`thisIndividualInTheUnchangeable`](../../PhilosophyLean/HegelSpiritRight.lean#L5537)

设在一种经验中，不变者身上已有个别性呈现，所见还不是寻求者自己的个别性。在另一种经验中，寻求者已在不变者中找到自己。若找到自己便在其中见到自己的个别性并意识到和解，那么前一种经验中出现的是另一个个别者，寻求者还没有在那里找到自己。两种经验有别，后一种才具有这里所说的自我发现与和解意识。

~~~text
∀(A, E : 𝒰) (appearsIn : E → A → Prop) (findsSelf, reconciled : A → E → Prop) (a : A) (u, v : E) . (∃(b : A) . appearsIn(u,b)) ⟶ ¬appearsIn(u,a) ⟶ findsSelf(a,v) ⟶ (∀(x : A) (e : E) . findsSelf(x,e) ⟶ appearsIn(e,x) ∧ reconciled(x,e)) ⟶ (∃(b : A) . b ≠ a ∧ appearsIn(u,b)) ∧ ¬findsSelf(a,u) ∧ u ≠ v ∧ appearsIn(v,a) ∧ reconciled(a,v)
~~~

**范围**　第 210 段分说三种关系，取其中后两种。把第二种的「像它自己一样」读作仍是另一个个别者，依据第 211 段「自己成为个别者而同另一个个别者相对」。各项都记分裂的意识如何经验不变者。

**相关校读证明**　[PhG.feelingOnReturn](../companion/PhG.md#s11)

### 0839

推论　[`distanceOfTheSensibleIndividual`](../../PhilosophyLean/HegelSpiritRight.lean#L5565)

设这里所寻的感性个别者曾在早先某时出现，那时就在远方。若曾经出现的这位个别者如今已消逝，原先的距离也一直保持到现在，而在此要求不在远处，当下呈现要求尚未消逝，那么同一位个别者确曾出现，如今已经消逝且仍在远方，于此地找不到，于此刻也已无从把握。

~~~text
∀(O, T : 𝒰) (sensible : O → Prop) (appeared, vanished, remote, presentHere, presentNow : O → T → Prop) (before : T → T → Prop) (now : T) . (∀(x : O) . sensible(x) ⟶ (∃(t : T) . before(t,now) ∧ appeared(x,t) ∧ remote(x,t))) ⟶ (∀(x : O) (t : T) . sensible(x) ⟶ before(t,now) ⟶ appeared(x,t) ⟶ vanished(x,now)) ⟶ (∀(x : O) (t : T) . sensible(x) ⟶ before(t,now) ⟶ remote(x,t) ⟶ remote(x,now)) ⟶ (∀(x : O) . presentHere(x,now) ⟶ ¬remote(x,now)) ⟶ (∀(x : O) . presentNow(x,now) ⟶ ¬vanished(x,now)) ⟶ (∀(x : O) . sensible(x) ⟶ (∃(t : T) . before(t,now) ∧ appeared(x,t)) ∧ vanished(x,now) ∧ remote(x,now) ∧ ¬presentHere(x,now) ∧ ¬presentNow(x,now))
~~~

**范围**　第 212 段末分别说它在时间中消逝，在空间中曾经遥远且一直遥远。这里限于意识想要亲自把握的不变者的感性形象。时间上的消逝与空间上的距离各自都有原文依据。

## 生命的坟墓

[自我意识 B，¶¶215–218，GW 9，124–127 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-217>)

> das Grab seines Lebens

虔敬的渴望要把握作为个别者的不变者。若寻求的是感性确定性里的这个个别者，来到眼前的只能是他生命的坟墓。连坟墓也不能为意识长久保有。经历这番丧失，意识才放弃循此寻找已消逝的个别者。

### 0840

推论　[`relinquishingTheGrave`](../../PhilosophyLean/HegelSpiritRight.lean#L7071)

设生命的坟墓确实在场，坟墓本身又是感性的现实，这种现实不能让意识长久占有。若经历坟墓虽在却不能长久占有的落空，使意识放弃按这种方式寻找和执守个别者，这次放弃使它有能力找到作为普遍者的个别性，那么坟墓虽能呈现却无法长久占有，意识也由放弃这种追寻而获得了这种能力。

~~~text
∀(O : 𝒰) (present, sensible, lasting : O → Prop) (grave : O) (relinquishes, canFindUniversal : Prop) . present(grave) ⟶ sensible(grave) ⟶ (∀(x : O) . sensible(x) ⟶ ¬lasting(x)) ⟶ (present(grave) ⟶ ¬lasting(grave) ⟶ relinquishes) ⟶ (relinquishes ⟶ canFindUniversal) ⟶ (present(grave) ∧ ¬lasting(grave)) ∧ relinquishes ∧ canFindUniversal
~~~

**范围**　第 217 段的 relinquishes 包括放弃寻求现实的那个个别者和放弃执守已经消逝的他。把「这样它才有能力」读作这次经验使它获得了能力，所说到的止于能找到。

## 劳动中所受的两项赐予

[自我意识 B，¶¶218–221，GW 9，126–128 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-220>)

> die Fähigkeiten und Kräfte, eine fremde Gabe

在不幸意识看来，眼前现实也是不变者的形态。它能改变现实、享用劳动所得，须由不变者先把这现实让给它。动手改变的是它自己，用来工作的能力和力量又是不变者交给它使用的。

### 0841

推论　[`powersAndWorldAsGifts`](../../PhilosophyLean/HegelSpiritRight.lean#L7085)

若个别意识能改变某物，须不变者把这物交给它，而改变这物又用到一种力量，所用的力量在它看来也都是赐予的，那么每当它改变一物，便既有不变者交给它的这件物，又有一种由不变者赐予而实际用于改变这件物的力量。

~~~text
∀(A, O, K : 𝒰) (changes : A → O → Prop) (uses : A → O → K → Prop) (relinquished : O → Prop) (granted : A → K → Prop) (a : A) . (∀(x : O) . changes(a,x) ⟶ relinquished(x)) ⟶ (∀(x : O) . changes(a,x) ⟶ (∃(k : K) . uses(a,x,k))) ⟶ (∀(x : O) (k : K) . uses(a,x,k) ⟶ granted(a,k)) ⟶ (∀(x : O) . changes(a,x) ⟶ relinquished(x) ∧ (∃(k : K) . uses(a,x,k) ∧ granted(a,k)))
~~~

**范围**　第 219 段说世界也有神圣的一面。第 220 段把改变归给个别意识，把能力和力量归给不变者。两项赐予都按这个意识的理解来写。

## 对付身体活动时同不变者的联系

[自我意识 B，¶¶224–226，GW 9，129 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-225>)

> Gegenstand des ernstlichen Bemühens

意识在身体活动中察觉到自己就是这个现实的个别者。它一心想摆脱这样的自己，反复盯着要克服的事，倒使这些事对自己变得最要紧。下一段把这种努力同它对不变者的思想联系起来。

### 0842

推论　[`absorbedInCombatingItself`](../../PhilosophyLean/HegelSpiritRight.lean#L7099)

不幸意识在某种身体活动中看到它要克服的那个个别的自己，因而竭力对付这项活动。设这种努力把心思钉在所要对付的事上，又须经由对不变者的思想才能进行。若这样牵住它心思的事便变得要紧，而想到不变者也就同它发生了关系，那么在对付同一项身体活动的努力中，这项活动占住了意识的心思，成了要紧的事，意识也同不变者发生了关系。

~~~text
∀(F : 𝒰) (bodily, seesEnemy, combats, dwellsOn, important, thinksOfUnchangeable, related : F → Prop) . (∃(f : F) . bodily(f) ∧ seesEnemy(f)) ⟶ (∀(f : F) . bodily(f) ⟶ seesEnemy(f) ⟶ combats(f)) ⟶ (∀(f : F) . combats(f) ⟶ dwellsOn(f) ∧ thinksOfUnchangeable(f)) ⟶ (∀(f : F) . dwellsOn(f) ⟶ important(f)) ⟶ (∀(f : F) . thinksOfUnchangeable(f) ⟶ related(f)) ⟶ (∃(f : F) . bodily(f) ∧ combats(f) ∧ dwellsOn(f) ∧ important(f) ∧ related(f))
~~~

**范围**　第 225 段说「敌人」在身体活动中现身。第 226 段说企图直接消灭自己现实存在的努力以不变者的思想为中介。related 记意识在这次努力中与不变者的联系，黑格尔把这联系称作自在地积极的。

## 从交出决定到实际牺牲

[自我意识 B，¶¶228–229，GW 9，130 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-228>)

> die Frucht seiner Arbeit und der Genuß

听从中介者的决定，改变了行动中属于意愿的一面。劳动所得和享用却还留在自己手里。黑格尔接着列出让出一部分所得、禁食苦行，也列出积极去做自己不理解的事。

### 0843

推论　[`renouncingMoreThanDecision`](../../PhilosophyLean/HegelSpiritRight.lean#L7115)

设听从别人的决定便交出了自己的决定，保留全部所得就还没有让出财物。若要证实已放弃自己，必须实际作出牺牲，其中包括交出决定、让出财物、放弃享用和从事自己不理解的事，那么只要劳动所得仍全数保留，听命行事虽已交出决定，却还没有证实放弃了自己。凡已证实的放弃，四个环节都在其中。

~~~text
∀(E : 𝒰) (obeys, yieldsDecision, keepsFruit, yieldsPossession, forgoesEnjoyment, unfamiliarWork, complete, relinquished : E → Prop) . (∀(e : E) . obeys(e) ⟶ yieldsDecision(e)) ⟶ (∀(e : E) . keepsFruit(e) ⟶ ¬yieldsPossession(e)) ⟶ (∀(e : E) . complete(e) ⟶ yieldsDecision(e) ∧ yieldsPossession(e) ∧ forgoesEnjoyment(e) ∧ unfamiliarWork(e)) ⟶ (∀(e : E) . relinquished(e) ⟶ complete(e)) ⟶ (∀(e : E) . obeys(e) ⟶ keepsFruit(e) ⟶ yieldsDecision(e) ∧ ¬relinquished(e)) ∧ (∀(e : E) . relinquished(e) ⟶ yieldsDecision(e) ∧ yieldsPossession(e) ∧ forgoesEnjoyment(e) ∧ unfamiliarWork(e))
~~~

**范围**　第 228 段说从所得中让出一些，并提到禁食。keepsFruit 指依然全数保留。第 229 段还列出从事自己不懂的事这个积极环节。这里取四项必要条件，relinquished 专指已经得到证实的放弃。

## 理性开头回看的中项

[自我意识 B 末至理性，¶¶227、230–231，GW 9，129–132 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-231>)

> die beide unmittelbar wissende und sie beziehende Einheit

在不幸意识看来，两端要靠第三者才能相接。理性开头回看这段经过。那个向不变者说明个别意识已放弃自己、又向个别意识传达和解的中项，自己知道两端，也使两端相互联系。

### 0844

推论　[`whatTheMiddleSaysToEach`](../../PhilosophyLean/HegelSpiritRight.lean#L7130)

若两端有一个中项相接，中项向不变者说出个别意识已放弃自己，向个别意识说出不变者已与它和解，并直接知道它所面对的每一端，那么有同一中项，把两端联系起来，分别向两端说出这两件事，也直接知道两端。

~~~text
∀(A, C : 𝒰) (speaksTo : A → A → C → Prop) (knows : A → A → Prop) (mediates : A → A → A → Prop) (i, u : A) (renunciation, reconciliation : C) . (∃(m : A) . mediates(m,i,u)) ⟶ (∀(m : A) . mediates(m,i,u) ⟶ speaksTo(m,u,renunciation) ∧ speaksTo(m,i,reconciliation)) ⟶ (∀(m, a : A) (c : C) . mediates(m,i,u) ⟶ speaksTo(m,a,c) ⟶ knows(m,a)) ⟶ (∃(m : A) . mediates(m,i,u) ∧ speaksTo(m,u,renunciation) ∧ speaksTo(m,i,reconciliation) ∧ knows(m,i) ∧ knows(m,u))
~~~

**范围**　第 227 段说中项在这一方那里替另一方服务。第 231 段在理性开头写明向各方说出的内容，并把直接知道两端而使它们发生关系的统一置于中项。knows 的后项是它所知道的那一端。

## 以直接的自我意识为根据

[理性 ¶¶233–234，GW 9，133–134 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-234>)

> Mit gleichem Rechte

理性把「我是一切实在」当作已经到手的确信。黑格尔让它回头看自己成为理性的经过。开头那种只知对象的意识也曾同样直接地确信，对象在它之外。

### 0845

推论　[`immediacyOfTheTwoAssurances`](../../PhilosophyLean/HegelSpiritRight.lean#L7146)

「我的对象和本质是我」同「另一个东西是我的对象和本质」是两份有别的直接确信。若直接性足以给确信提供根据，那么这两份确信就都有了根据，不能只许第一份有这样的根据。

~~~text
∀(C : 𝒰) (immediate, warranted : C → Prop) (i, other : C) . i ≠ other ⟶ immediate(i) ⟶ immediate(other) ⟶ (∀(c : C) . immediate(c) ⟶ warranted(c)) ⟶ warranted(i) ∧ warranted(other) ∧ ¬(∀(c : C) . warranted(c) ⟶ c = i)
~~~

**范围**　第 234 段说，理性诉诸每个意识的自我意识，同时也就认可了另一份确信。warranted 只说在这种诉诸中有同等理由提出。第 233 段先回顾了理性作为结果所经过的路。

## 「我的」与感受的多样内容

[理性 ¶¶238–239，GW 9，136–137 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-239>)

> das leere Mein zu erfüllen

各种感受和表象都可以说成「我的」。若只靠这一点来说明它们，仍得从外来的刺激接过一个个不同的内容。理性于是走向观察，去求自己这份确信的真理。

### 0846

推论　[`contentOfTheEmptyMine`](../../PhilosophyLean/HegelSpiritRight.lean#L7158)

设已有分化的内容，而这种内容每一项都须有对于抽象的「我」而言异己的刺激。若单从这个「我」得出的内容无须异己的刺激，那么就能指出一项内容及其所需的异己刺激，这项内容无法单从「我」得出。因而也不能单凭这个「我」推出一切差别。

~~~text
∀(C, S : 𝒰) (differentiated, derivesFromI : C → Prop) (requires : C → S → Prop) (foreign : S → Prop) . (∃(c : C) . differentiated(c)) ⟶ (∀(c : C) . differentiated(c) ⟶ (∃(s : S) . requires(c,s) ∧ foreign(s))) ⟶ (∀(c : C) (s : S) . derivesFromI(c) ⟶ requires(c,s) ⟶ ¬foreign(s)) ⟶ (∃(c : C) (s : S) . differentiated(c) ∧ requires(c,s) ∧ foreign(s) ∧ ¬derivesFromI(c)) ∧ ¬(∀(c : C) . differentiated(c) ⟶ derivesFromI(c))
~~~

**范围**　第 238 段把感受与表象的多样性放在刺激一边。这里的 derivesFromI 特指由「都是我的」这一抽象规定本身取得内容。黑格尔据内容的来历说这种唯心主义也必是绝对经验主义。

## 自然界中标志的过渡

[观察自然 ¶¶246–248，GW 9，140–142 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-247>)

> was das Tier, die Pflanze

描述追求能把事物本身分开的标志。观察愈深入动植物的不同种类，愈会遇到原来以为分开的标志相互过渡，原来以为相随的标志分开出现。

### 0847

推论　[`transitionsAmongMarks`](../../PhilosophyLean/HegelSpiritRight.lean#L7174)

观察在事物中看到，原判为相互排斥的标志可以同现，原归在一起的标志又可以只见其一。若要坚持这番划分固定有效，就得在各事物上保持所定的相斥和相随。两项要求已各有反证，原来的划分也就不能这样维持。

~~~text
∀(M, O : 𝒰) (separated, grouped : M → M → Prop) (bears : O → M → Prop) (fixed : Prop) . (∃(a, b : M) (x : O) . separated(a,b) ∧ bears(x,a) ∧ bears(x,b)) ⟶ (∃(c, d : M) (y : O) . grouped(c,d) ∧ bears(y,c) ∧ ¬bears(y,d)) ⟶ (fixed ⟶ (∀(a, b : M) (x : O) . separated(a,b) ⟶ bears(x,a) ⟶ ¬bears(x,b)) ∧ (∀(c, d : M) (y : O) . grouped(c,d) ⟶ bears(y,c) ⟶ bears(y,d))) ⟶ ¬(∀(a, b : M) (x : O) . separated(a,b) ⟶ bears(x,a) ⟶ ¬bears(x,b)) ∧ ¬(∀(c, d : M) (y : O) . grouped(c,d) ⟶ bears(y,c) ⟶ bears(y,d)) ∧ ¬fixed
~~~

**范围**　第 246 段要找事物自身据以区别的标志。第 247 段以动植物为例写出过渡。separated 记原判为绝对分开的标志，grouped 记原来以为相随的标志，后者只取从前项到后项这一方向。

## 石头下落的规律

[观察自然 ¶¶249–250，GW 9，142–143 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-250>)

> das Sein des Gesetzes

观察者说自己只凭经验。谈到石头落向地面，他并没有等每块石头都试过才承认规律。由此黑格尔反观他在承认为规律时已经承认的普遍性。

### 0848

推论　[`validityOfTheLawOfFalling`](../../PhilosophyLean/HegelSpiritRight.lean#L312)

设观察者已把石头举起后放手就会下落当作规律接受，仍有石头没有拿来试过。若规律的有效性包含它在现象中呈现和它自在地是概念这两方面，而仅仅或然的根据还缺后者，那么这条规律有这两个方面，不能归结为或然性。观察者既承认它，也没有因此就已试过所有石头。

~~~text
∀(O : 𝒰) (stone, tried : O → Prop) (accepted, appears, concept, probabilityAlone : Prop) . accepted ⟶ (∃(x : O) . stone(x) ∧ ¬tried(x)) ⟶ (accepted ⟶ appears ∧ concept) ⟶ (probabilityAlone ⟶ ¬concept) ⟶ appears ∧ concept ∧ ¬probabilityAlone ∧ ¬(accepted ⟶ (∀(x : O) . stone(x) ⟶ tried(x)))
~~~

**范围**　第 250 段把观察者实际承认规律为真，同诉诸类比时只能说极为可能的辩解连起来。accepted 取按规律承认为真。概念的规定取自段末，观察者自己还未洞见这种必然性。

## 玻璃电和树脂电

[观察自然 ¶251，GW 9，143–144 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-251>)

> als Glaselektrizität

实验改变带电物及其所处的情形。电性的区别起初仿佛就在玻璃、树脂这些特定物体上，实验越过这种结合，才显出两种电性彼此的规定。

### 0849

推论　[`electricityReleasedFromItsMaterial`](../../PhilosophyLean/HegelSpiritRight.lean#L7192)

正电、负电是规律的两个环节，起初分别作为玻璃电、树脂电出现。若实验能把规律的各环节提纯，解开它们同特定种类物体的固定联系，那么正电虽先见于玻璃却不专属玻璃，负电虽先见于树脂却不专属树脂，也没有哪一种物体独占这两种电的任何一种。

~~~text
∀(P, K : 𝒰) (moment, purified : P → Prop) (firstAppearsIn, tiedTo : P → K → Prop) (positive, negative : P) (glass, resin : K) . moment(positive) ⟶ moment(negative) ⟶ firstAppearsIn(positive,glass) ⟶ firstAppearsIn(negative,resin) ⟶ (∀(p : P) . moment(p) ⟶ purified(p)) ⟶ (∀(p : P) (k : K) . purified(p) ⟶ ¬tiedTo(p,k)) ⟶ (firstAppearsIn(positive,glass) ∧ ¬tiedTo(positive,glass)) ∧ (firstAppearsIn(negative,resin) ∧ ¬tiedTo(negative,resin)) ∧ ¬(∃(k : K) . tiedTo(positive,k) ∨ tiedTo(negative,k))
~~~

**范围**　第 251 段先说实验察看不同情形下会发生什么，随即指出这样做的内在意义是求得规律的纯粹条件。tiedTo 指某一电性专属某类物体。

## 有机体所产生的已经在那里

[观察自然 ¶¶254–257，GW 9，145–147 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-256>)

> Das Organische bringt nicht etwas hervor

有机物同环境相接，经历变化。活动的结果是维持这个有机物本身。黑格尔据此把发端、结果和目的连在一起。

### 0850

推论　[`organismAsItsOwnEnd`](../../PhilosophyLean/HegelSpiritRight.lean#L7210)

若有机体在与他物发生关系的活动中维持自身，维持自身就意味着发动这场运动的有机体也正是运动的结果，而同一个有机体既是开端又是结果，就实现了作为目的的自己，那么有机体在这样的活动中自己发动运动，以自身为结果，也实现自己这个目的。

~~~text
∀(O, E : 𝒰) (organic : O → Prop) (acts, maintains, begins, results, realizesItself : O → E → Prop) . (∀(x : O) (e : E) . organic(x) ⟶ acts(x,e) ⟶ maintains(x,e)) ⟶ (∀(x : O) (e : E) . maintains(x,e) ⟶ begins(x,e) ∧ results(x,e)) ⟶ (∀(x : O) (e : E) . begins(x,e) ⟶ results(x,e) ⟶ realizesItself(x,e)) ⟶ (∀(x : O) (e : E) . organic(x) ⟶ acts(x,e) ⟶ begins(x,e) ∧ results(x,e) ∧ realizesItself(x,e))
~~~

**范围**　第 254 段把有机体向他物敞开的各项规定归到有机的统一中。第 256 段说它所产生的已经在那里。E 只取有机体在这里同他物发生关系的活动。

## 观察者眼中的有机目的

[观察自然 ¶¶258–260，GW 9，147–149 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-259>)

> zwischen dem Zweckbegriffe und dem Fürsichsein

观察者看见有机物在活动中保持自己，却把目的放在另一知性里。这样，活动同它所达到的结果便显得只有偶然的关系。

### 0851

推论　[`purposeInWhatIsObserved`](../../PhilosophyLean/HegelSpiritRight.lean#L7224)

沿用第 850 项对有机体活动的说明。设观察意识看见有机体在活动中维持自己，却把目的安放在另一个知性那里，因而没有在这活动本身中认出目的。那么有机体实现自身目的的这次活动，观察者确实看到了其中的自我维持，还没有在其中认出目的。

~~~text
∀(O, E : 𝒰) (organic : O → Prop) (acts, maintains, begins, results, realizesItself, observesMaintenance, putsEndOutside, graspsEndWithin : O → E → Prop) . (∀(x : O) (e : E) . organic(x) ⟶ acts(x,e) ⟶ maintains(x,e)) ⟶ (∀(x : O) (e : E) . maintains(x,e) ⟶ begins(x,e) ∧ results(x,e)) ⟶ (∀(x : O) (e : E) . begins(x,e) ⟶ results(x,e) ⟶ realizesItself(x,e)) ⟶ (∀(x : O) (e : E) . observesMaintenance(x,e) ⟶ putsEndOutside(x,e)) ⟶ (∀(x : O) (e : E) . putsEndOutside(x,e) ⟶ ¬graspsEndWithin(x,e)) ⟶ (∃(x : O) (e : E) . organic(x) ∧ acts(x,e) ∧ observesMaintenance(x,e)) ⟶ (∃(x : O) (e : E) . observesMaintenance(x,e) ∧ realizesItself(x,e) ∧ ¬graspsEndWithin(x,e))
~~~

**范围**　第 258 段说目的落在另一知性中。第 259 段明说有机体返回自身是感性地在场、可以观察的。putsEndOutside 只记这段观察意识对自己所见的理解。

## 从相面转到所做的事

[观察个体与外在现实的关系 ¶322，GW 9，178–179 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-322>)

> vielmehr seine Tat

利希滕贝格把相面者依相貌而下的判断，放到当事人当面作出的反应中去。黑格尔顺此转向行动。谋杀、盗窃、善举和勇敢的行动都给个体以公开而可说出的规定。

### 0852

推论　[`actualityInTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L326)

设个体已做成一件事。若个体在做成的事中才有这里所说的现实性，所做的事又有确定的普遍规定，因而能说出它是什么，那么可以指出同一件已经做成的事，个体在其中获得现实性，它有确定的规定，可以说出是什么，越出了意谓中那种不可言说性。

~~~text
∀(A, D, K : 𝒰) (done, actualIn : A → D → Prop) (isKind : D → K → Prop) (sayable, ineffable : D → Prop) (a : A) . (∃(d : D) . done(a,d)) ⟶ (∀(d : D) . done(a,d) ⟶ actualIn(a,d) ∧ (∃(k : K) . isKind(d,k))) ⟶ (∀(d : D) (k : K) . isKind(d,k) ⟶ sayable(d)) ⟶ (∀(d : D) . sayable(d) ⟶ ¬ineffable(d)) ⟶ (∃(d : D) (k : K) . done(a,d) ∧ actualIn(a,d) ∧ isKind(d,k) ∧ sayable(d) ∧ ¬ineffable(d))
~~~

**范围**　第 322 段引利希滕贝格论相面的话，随即举谋杀、偷窃、善举和勇敢的行动。K 记这样能说出的规定。黑格尔说行动是事情本身，个体就在其中实际存在。

## 心的法则取得公共的现实

[心的法则与自大之狂 ¶¶373–374，GW 9，204–205 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-373>)

> jedes Herz sich selbst erkennen muß

相信心的法则的人要使每颗心都能在法则中认出自己。等他把自己的法则实行出来，别的心看见的是他这个个体的心。先前推动他实行的要求也推动别人反对。

### 0853

推论　[`oppositionOfTheOtherHearts`](../../PhilosophyLean/HegelSpiritRight.lean#L341)

甲实行了自己心中的法则，只有甲在这次实现中见到自己的心。若普遍法则须让每颗心都能在其中认出自己，而见不到自己的心就会起来反对，那么同甲有别的乙在这项法则中见不到自己的心，也就反对它。这项法则没有达到自己所要求的普遍性。

~~~text
∀(A, L : 𝒰) (enacts, findsOwn, resists : A → L → Prop) (universal : L → Prop) (a, b : A) (l : L) . a ≠ b ⟶ enacts(a,l) ⟶ (∀(x : A) . enacts(a,l) ⟶ findsOwn(x,l) ⟶ x = a) ⟶ (universal(l) ⟶ (∀(x : A) . findsOwn(x,l))) ⟶ (∀(x : A) . ¬findsOwn(x,l) ⟶ resists(x,l)) ⟶ ¬findsOwn(b,l) ∧ resists(b,l) ∧ ¬universal(l)
~~~

**范围**　第 373 段说，成为法律的应是每颗心都能在法律中认出自己这一思想。别人的反对正循着这个普遍要求而来。resists 依本段对其他人的说明取义。

## 德性在世道的个别活动中遇见自己的手段

[德性与世道，¶386 及下文，GW 9，211–213 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-386>)

> das tugendhafte Bewußtsein

德性要排去个别性造成的颠倒，好让善自己显现。在斗争中它却发现，所要维护的能力已在个别者的活动中起作用。下例检验撤去个别活动对善的实现有何影响。

### 0854

推论　[`virtue_and_world`](../../PhilosophyLean/HegelSpiritRight.lean#L353)

若善的实现须至少一个个体活动，而无一个体活动，则善没有实现。

~~~text
∀(A : 𝒰) (active : A → Prop) (good : Prop) . (good ⟶ (∃(i : A) . active(i))) ⟶ (∀(i : A) . ¬active(i)) ⟶ ¬good
~~~

**范围**　“须有个体活动”已写成条件，未说明哪些个体行为会实现善，更没有宣布世道凡事都好。

## 说真话的命令及其宣布

[立法的理性 ¶424，GW 9，229–230 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-424>)

> Jeder soll die Wahrheit sprechen

宣布这条命令的健全理性补充说，它原本就是指照各人所知所信说话。这番补充使黑格尔把命令用回宣布命令时的那一句话。

### 0855

推论　[`truthfulnessOfTheCommand`](../../PhilosophyLean/HegelSpiritRight.lean#L363)

说出「人人都应当讲真话」时，原意已有「依他当时所知和所信」这一条件。若带条件和不带条件的命令内容有别，说真话又要求说出的正是原意，而服从这道命令就应当说真话，那么就连这次宣布命令也没有说真话，已经违背了自己所宣布的命令。

~~~text
∀(U, C : 𝒰) (utters : U → C → Prop) (intends : U → C → Prop) (speaksTruly, conforms : U → Prop) (u : U) (unqualified, qualified : C) . unqualified ≠ qualified ⟶ utters(u,unqualified) ⟶ intends(u,qualified) ⟶ (∀(x : U) (c, d : C) . speaksTruly(x) ⟶ utters(x,c) ⟶ intends(x,d) ⟶ c = d) ⟶ (∀(x : U) . conforms(x) ⟶ speaksTruly(x)) ⟶ ¬speaksTruly(u) ∧ ¬conforms(u)
~~~

**范围**　第 424 段先让健全理性答称，原意已经带有这一条件。黑格尔抓住这句话，把说真话的要求用在宣布命令这次发言上。这里取的是他说「说的与想的不同」的判断。

**相关校读证明**　[PhG.speakingAccordingToConviction](../companion/PhG.md#s12) · [PhG.knowledgeAddedToTheCommand](../companion/PhG.md#s13)

## 把财产制度及其取消分别作无矛盾检验

[审核法律的理性 ¶430，GW 9，233–234 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-430>)

> daß Eigentum sei

黑格尔让财产制度和它的取消各自单独受检。若两种规定孤立来看都可以无矛盾地设想，这项检查就没有给出应当实行其一的根据。

### 0856

例证　[`law_test_underdetermines`](../../PhilosophyLean/HegelSpiritRight.lean#L377)

有人有物时，可给所有东西各配一名所有人，也能另配成样样无主，但没有同一份分配能兼合这两条全称规则。

~~~text
∀(X, A : 𝒰) (person : A) (thing : X) . (∃(title : X → Option(A)) . Private(title)) ∧ (∃(title : X → Option(A)) . Ownerless(title)) ∧ ¬(∃(title : X → Option(A)) . Private(title) ∧ Ownerless(title))
~~~

**范围**　每物至多一主来自函数表示。无主与全体共同所有不能直接互换，例子未处理共同使用的制度。

## 行动唤起受侵犯的一方

[伦理行动 ¶¶468–469，GW 9，253–255 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-469>)

> die von ihm verletzte und feindlich erregte Macht

行动者把自己所奉行的法当作整个伦理本质。事情做成，显出来的还有与这项法相联、在行动中受了侵犯的另一项法。它已经在行动者本人的行为之中。

### 0857

推论　[`theOtherLawRousedByTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L392)

两项法则在伦理实体中相连。设这次行动是针对另一项法则去实行一项法则，因而履行前者、侵犯后者。若正由于两者相连，履行一方而侵犯另一方会把受侵犯者唤起，那么同一次行动便既履行了一项法则，又侵犯了另一项，还使后者作为受侵犯的力量起来反对它。

~~~text
∀(D, L : 𝒰) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils, injures, rouses : D → L → Prop) (d : D) (l, m : L) . united(l,m) ⟶ executesAgainst(d,l,m) ⟶ (∀(x : D) (a, b : L) . executesAgainst(x,a,b) ⟶ fulfils(x,a) ∧ injures(x,b)) ⟶ (∀(x : D) (a, b : L) . united(a,b) ⟶ fulfils(x,a) ⟶ injures(x,b) ⟶ rouses(x,b)) ⟶ fulfils(d,l) ∧ injures(d,m) ∧ rouses(d,m)
~~~

**范围**　第 469 段说无论奉行神法还是人法，行动者都从做成的事上有这种经验。executesAgainst 取这里以一方反对另一方的行动，rouses 指被侵犯的一方作为索取报偿的力量出现。

**相关校读证明**　[PhG.theHiddenPowerAfterTheDeed](../companion/PhG.md#s14)

## 人格与占有的财物

[法权状态 ¶¶477–480，GW 9，260–262 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-480>)

> die der Zufall und die Willkür ist

法权状态承认每个人都有人格。财物已经有人占有，法权给这种占有以所有权的普遍形式。至于各人所占的是些什么，法权在这里碰到它所没有规定的内容。

### 0858

推论　[`possessionInTheWorldOfPersons`](../../PhilosophyLean/HegelSpiritRight.lean#L406)

若人人都作为人格而有效，法权又给各人已有的占有加上普遍形式，使占有成为所有，那么各人的占有便取得了所有权的地位。设已有的占有究竟含有什么，并不由这一形式规定，又因此付诸偶然。那么这些已取得所有权地位的占有，其实际内容仍然没有由法权形式规定，仍取决于偶然。

~~~text
∀(A, O : 𝒰) (member, person : A → Prop) (possesses, givenContent, receivesForm, property, determinedByForm, contingent : A → O → Prop) . (∀(a : A) . member(a) ⟶ person(a)) ⟶ (∀(a : A) (x : O) . person(a) ⟶ possesses(a,x) ⟶ givenContent(a,x) ∧ receivesForm(a,x)) ⟶ (∀(a : A) (x : O) . possesses(a,x) ⟶ receivesForm(a,x) ⟶ property(a,x)) ⟶ (∀(a : A) (x : O) . givenContent(a,x) ⟶ ¬determinedByForm(a,x)) ⟶ (∀(a : A) (x : O) . possesses(a,x) ⟶ ¬determinedByForm(a,x) ⟶ contingent(a,x)) ⟶ (∀(a : A) . member(a) ⟶ person(a) ∧ (∀(x : O) . possesses(a,x) ⟶ property(a,x) ∧ ¬determinedByForm(a,x) ∧ contingent(a,x)))
~~~

**范围**　第 477 段说所有人都作为人格有效。第 480 段把占有（Besitz）同加上普遍形式而称为所有（Eigentum）的关系连起来。contingent 据段末所说，内容落在偶然和任性的力量之下，限于这里描写的法权状态。

## 敬拜中的形象与木石

[启蒙与迷信的斗争 ¶¶552–553，GW 9，299–300 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-552>)

> ein Steinstück, ein Holzblock

启蒙把敬拜的对象指给信仰者看，说这只是石头、木块。信仰者也知道它是木石。黑格尔顺着「也是」说下去，把信仰者对材料的认识放在敬拜之外。

### 0859

推论　[`theMaterialOutsideWorship`](../../PhilosophyLean/HegelSpiritRight.lean#L426)

取启蒙所举的木石等物。设信仰者也知道眼前之物是木石，这一考虑在敬拜活动之外。启蒙却把敬拜这材料本身的看法归给了他。若真以材料本身为敬拜对象，这一考虑就会进入敬拜。那么信仰者确实知道材料是什么，启蒙归给他的看法却不合他的敬拜，不能把这一归说当成信仰者自己的看法。

~~~text
∀(O : 𝒰) (material, knowsMaterial, outsideWorship, adorersView, ascribedView : O → Prop) (o : O) . material(o) ⟶ (∀(x : O) . material(x) ⟶ knowsMaterial(x) ∧ outsideWorship(x)) ⟶ (∀(x : O) . material(x) ⟶ ascribedView(x)) ⟶ (∀(x : O) . adorersView(x) ⟶ ¬outsideWorship(x)) ⟶ knowsMaterial(o) ∧ ascribedView(o) ∧ ¬adorersView(o) ∧ ¬(∀(x : O) . ascribedView(x) ⟶ adorersView(x))
~~~

**范围**　第 552 段列举石头、木块和面团。第 553 段承认信仰者也知道这个「也」，随即说它在敬拜之外。outsideWorship 专记后一层。ascribedView 和 adorersView 分别记启蒙的归说与信仰者是否把这一感性事物本身当作所敬奉者。

## 普遍意志集中于一项行动

[绝对自由与恐怖 ¶¶584–589，GW 9，317–319 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-589>)

> von dem Ganzen dieser Tat ausgeschlossen

每个人都要在整个行动中直接认出自己的意志。黑格尔先写有职分之别的制度容不下这个要求，又设想全体一同决定的一项行动，追到决断和实行落在一处的时候。

### 0860

推论　[`theUniversalWillInAParticularDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L441)

若要完成一件积极的事，普遍意志须集中于一个居首的个体。设总还有别的成员，居首者一经确定，其他成员对这次行动的参与便受限制，只做一部分也就没有亲自实行这整件事。若绝对自由要求整体的行动是每个成员直接实行的整个行动，那么每次这样的积极行动都有参与受限的成员，达不到绝对自由的这项要求。

~~~text
∀(A, D : 𝒰) (member : A → Prop) (positive, whole : D → Prop) (heads, restricted, actsEntirely : A → D → Prop) . (∀(d : D) . positive(d) ⟶ (∃(a : A) . member(a) ∧ heads(a,d))) ⟶ (∀(a : A) . member(a) ⟶ (∃(b : A) . member(b) ∧ b ≠ a)) ⟶ (∀(a, b : A) (d : D) . heads(a,d) ⟶ member(b) ⟶ b ≠ a ⟶ restricted(b,d)) ⟶ (∀(b : A) (d : D) . restricted(b,d) ⟶ ¬actsEntirely(b,d)) ⟶ (∀(d : D) (a : A) . whole(d) ⟶ member(a) ⟶ actsEntirely(a,d)) ⟶ (∀(d : D) . positive(d) ⟶ (∃(b : A) . member(b) ∧ restricted(b,d)) ∧ ¬whole(d))
~~~

**范围**　第 584 段把普遍意志说成每个个体的意志。第 589 段说其余个体只有受限制的一份。restricted 记这种参与。whole 只取绝对自由据以要求行动属于全体的意义。

## 道德意识对自身提出的任务

[道德世界观 ¶603，GW 9，326–328 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-603>)

> Die Vollendung derselben aber ist ins Unendliche hinauszuschieben

道德意识要求自身的感性合乎纯粹义务。它有这项任务，正在于二者还没有达到和谐。完成的要求和它把完成推到无限远处的做法，就从这同一项任务中生出。

### 0861

推论　[`harmonyAndMoralConsciousness`](../../PhilosophyLean/HegelSpiritRight.lean#L457)

若道德意识在感性与纯粹义务的对立中存在，同时要求自己使二者和谐，而一旦完善便达到和谐、取消对立，那么这种道德意识存在时，完善仍是它的任务，尚未实现。若完善实现，这种形态的道德意识也就消失了。

~~~text
∀(A : 𝒰) (moralConsciousness, opposition, harmony, required, completed : A → Prop) . (∀(a : A) . moralConsciousness(a) ⟶ opposition(a) ∧ required(a)) ⟶ (∀(a : A) . harmony(a) ⟶ ¬opposition(a)) ⟶ (∀(a : A) . completed(a) ⟶ harmony(a)) ⟶ (∀(a : A) . moralConsciousness(a) ⟶ required(a) ∧ ¬completed(a)) ∧ (∀(a : A) . completed(a) ⟶ ¬moralConsciousness(a))
~~~

**范围**　第 603 段说的是行动者自身的感性同纯粹意识的和谐。required 记它自己有达成这一和谐的任务。完善被推到无限远处，黑格尔紧接着说任务的内容又必须实现。

## 宽恕与相互承认

[恶及其宽恕 ¶¶669–671，GW 9，360–362 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-670>)

> Die Verzeihung

说出过错的意识放下了对自己这一次行动的坚持。评判者由此在它身上认出自己，放下自己对那次行动所作的确定判断。双方的放弃在和解的话里得到共同的表达。

### 0862

推论　[`theWordOfReconciliation`](../../PhilosophyLean/HegelSpiritRight.lean#L471)

若行动者在坦白中放下自己对行动的片面规定，评判者在宽恕中放下自己所作的规定性判断，这两种放弃在和解的话语中构成相互承认，那么甲向乙坦白、乙宽恕甲时，甲放下对行动的片面规定，乙放下判断，两者彼此承认。

~~~text
∀(A : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes : A → A → Prop) . (∀(a, b : A) . confesses(a,b) ⟶ givesUpDeed(a,b)) ⟶ (∀(b, a : A) . pardons(b,a) ⟶ givesUpJudgment(b,a)) ⟶ (∀(a, b : A) . givesUpDeed(a,b) ⟶ givesUpJudgment(b,a) ⟶ recognizes(a,b) ∧ recognizes(b,a)) ⟶ (∀(a, b : A) . confesses(a,b) ⟶ pardons(b,a) ⟶ givesUpDeed(a,b) ∧ givesUpJudgment(b,a) ∧ recognizes(a,b) ∧ recognizes(b,a))
~~~

**范围**　第 669 段把硬心的破裂同坦白者的运动连起来。第 670 段说评判者承认对方是善的，紧接着修正为放下这个确定的区分和判断。这里把相互承认的根据放在双方各自放弃了什么上。

## 现实成为表象的衣裳

[宗教导论 ¶¶678–679，GW 9，364–366 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-678>)

> das Kleid seiner Vorstellung

精神生活在现实世界里，又在宗教中把自己的本质当作对象。它把现实借来表现自己时，现实还只给表象作衣裳。黑格尔由此规定精神在对象中认识自己所要达到的形态。

### 0863

推论　[`actualityAsTheGarmentOfRepresentation`](../../PhilosophyLean/HegelSpiritRight.lean#L489)

设精神已有表象自己的形态，其中的现实还只是表象的衣裳，尚无独立自由的实存。若形态要表达自觉的精神本身就须有自由的现实，宗教的完成又要求这样表达精神，那么当下这形态虽已有精神的自我表象，却还没有自由的现实，未能充分表达精神自身，宗教也尚未完成。

~~~text
∀(F : 𝒰) (represents, garmentOnly, freeActuality, expressesSpirit, complete : F → Prop) . (∃(f : F) . represents(f) ∧ garmentOnly(f)) ⟶ (∀(f : F) . garmentOnly(f) ⟶ ¬freeActuality(f)) ⟶ (∀(f : F) . expressesSpirit(f) ⟶ freeActuality(f)) ⟶ (∀(f : F) . complete(f) ⟶ expressesSpirit(f)) ⟶ (∃(f : F) . represents(f) ∧ ¬freeActuality(f) ∧ ¬expressesSpirit(f) ∧ ¬complete(f))
~~~

**范围**　第 678 段先说处在现实世界中的精神与在宗教中自知为精神的精神，对我们说来是同一精神。expressesSpirit 指形态已表达精神本身，精神以自由的现实为对象，在其中也仍自知。

## 日光使石像发声

[自然宗教，工匠 ¶¶695–697，GW 9，374–375 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-695>)

> des Strahls der aufgehenden Sonne bedarf

工匠雕成了完整的人形，声音却要等日光照来才发出。作品的外形、它发出的声音和它自己说出意义之间还有一段距离。

### 0864

推论　[`theSoundOfTheStatue`](../../PhilosophyLean/HegelSpiritRight.lean#L504)

人形雕像须借初升的日光才发声。设它已经发声，这样产生的声响来自外面，还没有把作品的内在意义从自身说出，而语言要求这种内在的表达。那么这件作品有人的形象，也有外力唤起的声响，却还没有语言。

~~~text
∀(W : 𝒰) (humanShape, needsSun, sounds, externalSound, speaks, innerVoice : W → Prop) . (∃(w : W) . humanShape(w) ∧ needsSun(w) ∧ sounds(w)) ⟶ (∀(w : W) . needsSun(w) ⟶ sounds(w) ⟶ externalSound(w)) ⟶ (∀(w : W) . externalSound(w) ⟶ ¬innerVoice(w)) ⟶ (∀(w : W) . speaks(w) ⟶ innerVoice(w)) ⟶ (∃(w : W) . humanShape(w) ∧ sounds(w) ∧ externalSound(w) ∧ ¬speaks(w))
~~~

**范围**　第 695 段说，形象即使已全然脱去动物形态，仍要靠日光才有声音。innerVoice 指作品自己说出所含的意义，第 697 段据此说这尊人形雕像的灵魂还没有从内部出来。

## 悲剧英雄在观众眼前的分开

[艺术宗教，精神的艺术作品 ¶¶742–743，GW 9，397 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-742>)

> in seine Maske und in den Schauspieler

观众在舞台上看见的是悲剧英雄。演出同时把英雄分作面具所示的人物和扮演他的现实自我。对台下的观众，神圣生活还在面前上演，激起恐惧和怜悯。

### 0865

推论　[`theTragicHeroOnStage`](../../PhilosophyLean/HegelSpiritRight.lean#L518)

设悲剧中的现实自我意识还同实体和命运分开。若这种分离使观众怀有恐惧或不参与行动的怜悯，使演员与角色只从外面结合，而这种结合又使台上的英雄分作面具和演员，那么在这场演出中，感到恐惧或怜悯的观众就在所见的英雄身上同时看到面具和扮演角色的演员。

~~~text
∀(S, A, R : 𝒰) (stillDivided : Prop) (spectator, fears, pities : S → Prop) (watches : S → R → Prop) (plays, joinedOutwardly : A → R → Prop) (seesActor : S → A → Prop) (seesMask : S → R → Prop) . stillDivided ⟶ (∃(s : S) (a : A) (r : R) . spectator(s) ∧ watches(s,r) ∧ plays(a,r)) ⟶ (∀(s : S) . stillDivided ⟶ spectator(s) ⟶ fears(s) ∨ pities(s)) ⟶ (∀(a : A) (r : R) . stillDivided ⟶ plays(a,r) ⟶ joinedOutwardly(a,r)) ⟶ (∀(s : S) (a : A) (r : R) . watches(s,r) ⟶ joinedOutwardly(a,r) ⟶ seesActor(s,a) ∧ seesMask(s,r)) ⟶ (∃(s : S) (a : A) (r : R) . (fears(s) ∨ pities(s)) ∧ plays(a,r) ∧ joinedOutwardly(a,r) ∧ seesActor(s,a) ∧ seesMask(s,r))
~~~

**范围**　第 742 段从现实自我意识尚与实体和命运分开，分别说到观看和出演。joinedOutwardly 取这里尚属外在的结合。第 743 段进一步要求英雄的自我意识从面具中走出来。

## 中介者之死在共同体中的意义

[启示宗教 ¶¶784–785，GW 9，418–419 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-785>)

> die reine Subjektivität der Substanz

这一个人的死亡，在共同体中取得了精神的意义。黑格尔又把死亡说到神圣本质本身上，连同它作为抽象的彼岸那一面也在这里死去。

### 0866

推论　[`theDeathOfTheMediator`](../../PhilosophyLean/HegelSpiritRight.lean#L550)

设共同体在精神的自我意识中把握中介者之死。若这次死亡既扬弃了特殊的自为存在，也使神圣本质的抽象性消亡，前一面由共同体把握便成为普遍的自我意识，普遍的自我意识在神圣本质的抽象性消亡时又使精神成为现实，那么两种消亡和这两方面的结果就同属共同体所把握的这次死亡。

~~~text
∀(E, C : 𝒰) (death, endsSeparateSelf, endsAbstractEssence : E → Prop) (grasps, universalSelf, actualityOfSpirit : C → E → Prop) (c : C) (e : E) . death(e) ⟶ grasps(c,e) ⟶ (∀(x : E) . death(x) ⟶ grasps(c,x) ⟶ endsSeparateSelf(x) ∧ endsAbstractEssence(x)) ⟶ (∀(x : E) . grasps(c,x) ⟶ endsSeparateSelf(x) ⟶ universalSelf(c,x)) ⟶ (∀(x : E) . universalSelf(c,x) ⟶ endsAbstractEssence(x) ⟶ actualityOfSpirit(c,x)) ⟶ endsSeparateSelf(e) ∧ endsAbstractEssence(e) ∧ universalSelf(c,e) ∧ actualityOfSpirit(c,e)
~~~

**范围**　第 784 段先说死亡直接意味着这一个人不再存在，再说它在共同体的精神生活中取得的意义。第 785 段又说神圣本质的抽象性也死去。grasps 取共同体在精神上把握这个表象。

## 完整的内容取得自我的形式

[绝对知识 ¶¶794–798，GW 9，425–428 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-798>)

> die Form des Selbsts gibt

黑格尔回看宗教里表象出来的和解和意识自己实行的和解。前者已有完整的内容，后者使意识在自己的行动中知道自己。在绝对知识中取得自我形式的正是这同一内容。

### 0867

推论　[`theContentInTheFormOfTheSelf`](../../PhilosophyLean/HegelSpiritRight.lean#L567)

沿用第 862 项，设甲向乙坦白，乙宽恕甲。设宗教中有作为他者来表象的完整内容，概念使人认出这内容就是双方相互承认中自我本身的活动。若这样取得的自我形式使完整内容成为概念所知的内容，那么在宗教中作为他者表象出来的，正是在这次和解中作为自我活动而得到概念把握的同一内容。

~~~text
∀(A, C : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes : A → A → Prop) (religiousContent, representedAsOther, formOfSelf, conceptuallyKnown : C → Prop) (ownActivity : A → A → C → Prop) (a, b : A) . (∀(x, y : A) . confesses(x,y) ⟶ givesUpDeed(x,y)) ⟶ (∀(y, x : A) . pardons(y,x) ⟶ givesUpJudgment(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ recognizes(x,y) ∧ recognizes(y,x)) ⟶ confesses(a,b) ⟶ pardons(b,a) ⟶ (∃(c : C) . religiousContent(c) ∧ representedAsOther(c)) ⟶ (∀(c : C) . religiousContent(c) ⟶ representedAsOther(c) ⟶ recognizes(a,b) ⟶ recognizes(b,a) ⟶ ownActivity(a,b,c)) ⟶ (∀(c : C) . ownActivity(a,b,c) ⟶ formOfSelf(c)) ⟶ (∀(c : C) . religiousContent(c) ⟶ formOfSelf(c) ⟶ conceptuallyKnown(c)) ⟶ (∃(c : C) . religiousContent(c) ∧ representedAsOther(c) ∧ ownActivity(a,b,c) ∧ formOfSelf(c) ∧ conceptuallyKnown(c))
~~~

**范围**　第 794 段以自在和自为区分和解的两面。第 796 段复述坦白和放下坚执的普遍性的运动。把第 670 段的相互承认同宗教内容联系起来，另据第 797 段列为前提。第 798 段把真实完整的内容取得自我的形式称为绝对知识。

## 消逝的实存在回忆中保存

[绝对知识 ¶808，GW 9，433 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> Nacht seines Selbstbewußtseins

一个精神形态完成了对自己的认识，便离开了它的直接实存。接下来的形态可以重新从头开始，黑格尔却在新开端的深处写出先前实存的保存。

### 0868

推论　[`theVanishedExistencePreserved`](../../PhilosophyLean/HegelSpiritRight.lean#L589)

若精神充分知道自己的实体就是返回自身，在这一返回中它离开原先的实存，把自己的形态交给回忆，而交给回忆的形态在其中得到保存，那么精神充分知道自己的实体时，离开的是自己原先所在的形态，保存的也是这一形态。

~~~text
∀(S, F : 𝒰) (knowsSubstance, returns : S → Prop) (inhabits, leaves, entrusts, preserved : S → F → Prop) . (∀(s : S) . knowsSubstance(s) ⟶ returns(s)) ⟶ (∀(s : S) (f : F) . returns(s) ⟶ inhabits(s,f) ⟶ leaves(s,f) ∧ entrusts(s,f)) ⟶ (∀(s : S) (f : F) . entrusts(s,f) ⟶ preserved(s,f)) ⟶ (∀(s : S) (f : F) . knowsSubstance(s) ⟶ inhabits(s,f) ⟶ leaves(s,f) ∧ preserved(s,f))
~~~

**范围**　第 808 段说精神沉入自我意识的夜里，已消逝的实存在其中保存。leaves 记离开这形态的直接实存，preserved 记这一实存作为已扬弃的实存而被保存。

## 被把握了的历史

[绝对知识 ¶808，GW 9，433–434 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> beide zusammen, die begriffene Geschichte

末段以两种说法说明对诸精神的保存。显现在时间里的自由实存有偶然的形式，显现着的知识的科学则把握诸形态的组织。黑格尔合说二者时，仍说的是这些精神的回忆。

### 0869

推论　[`historyAndTheScienceOfAppearingKnowledge`](../../PhilosophyLean/HegelSpiritRight.lean#L603)

对诸精神的保存，就它们以偶然形式显现的自由实存而言是历史，就其已由概念把握的组织而言是显现着的知识的科学。若两面合起来构成被把握了的历史，从而构成绝对精神的回忆，那么一一保存这些精神的实存及其在组织中的位置，也就同时有了历史和科学，二者合起来构成被把握了的历史和回忆。

~~~text
∀(S, R : 𝒰) (spirit : S → Prop) (preserves, contingentExistence, conceptualOrganization : R → S → Prop) (history, science, comprehendedHistory, recollection : R → Prop) . (∀(r : R) . (∀(s : S) . spirit(s) ⟶ preserves(r,s) ∧ contingentExistence(r,s)) ⟶ history(r)) ⟶ (∀(r : R) . (∀(s : S) . spirit(s) ⟶ preserves(r,s) ∧ conceptualOrganization(r,s)) ⟶ science(r)) ⟶ (∀(r : R) . history(r) ⟶ science(r) ⟶ comprehendedHistory(r)) ⟶ (∀(r : R) . comprehendedHistory(r) ⟶ recollection(r)) ⟶ (∀(r : R) . (∀(s : S) . spirit(s) ⟶ preserves(r,s) ∧ contingentExistence(r,s) ∧ conceptualOrganization(r,s)) ⟶ history(r) ∧ science(r) ∧ comprehendedHistory(r) ∧ recollection(r))
~~~

**范围**　第 808 段末用两次「就……一面而言」说明对诸精神的保存。R 记保存，S 记为后继者留下一个世界的诸精神。两次说明始终说到同一批精神。末项「合起来」取黑格尔本人的说法，另见第 906 项关于新开端的说明。

## 归功于不变者的致谢也是自己的事

[自我意识 B，¶¶222–223，GW 9，128–129 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-222>)

> Sein Danken ebenso

不变者让出自己的形象，个别意识也以感谢把行动的本质归给不变者。它已经意愿、劳动和享用过，连说出感谢也是自己的活动。它在感谢中又感到自己这个个别者。

### 0870

推论　[`givingThanksIsAnAct`](../../PhilosophyLean/HegelSpiritRight.lean#L6375)

设个别意识为自己完成的事向不变者致谢。若致谢时它把功劳归给不变者，而致谢本身又由它自己实行，并且它能在所做的事中感到自己的活动，那么就有一件事由它完成，功劳归于不变者，连为这件事致谢也是它自己做的，它也在致谢中感到自己的活动。

~~~text
∀(A, E : 𝒰) (thanksFor : A → A → E → E → Prop) (performed, credited, feelsOwnActivity : A → E → Prop) (a, u : A) . (∀(e, t : E) . thanksFor(a,u,e,t) ⟶ credited(u,e) ∧ performed(a,t)) ⟶ (∀(e : E) . performed(a,e) ⟶ feelsOwnActivity(a,e)) ⟶ (∃(e, t : E) . performed(a,e) ∧ thanksFor(a,u,e,t)) ⟶ (∃(e, t : E) . performed(a,e) ∧ credited(u,e) ∧ thanksFor(a,u,e,t) ∧ performed(a,t) ∧ feelsOwnActivity(a,t))
~~~

**范围**　第 222 段说它已经意愿、劳动、享用，连感谢也是自己的作为。thanksFor 的末两项分别是所谢的事和为此而谢的活动。感到自己的活动限于这段说明的情形。

## 听从劝告与放弃自己的意志

[自我意识 B 末至理性，¶¶227–231，GW 9，129–132 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-228>)

> Dieser Vermittler

个别意识把决定连同行动之责交给中介者。放弃这个个别意志，按概念说就已设定了普遍意志。不幸意识自己还只从另一端领受这个意志，听到的是由中介者传来的劝告。

### 0871

推论　[`decisionAndResponsibility`](../../PhilosophyLean/HegelSpiritRight.lean#L6389)

若个别意识在这里听从中介者的指示便把决定交给中介者，交出决定也就不再自己拿主意，并把这次行动的罪责推给他，那么每次这样听命行事，个别意识都不再为此事自行作主，它听命于谁也就把罪责推给谁。

~~~text
∀(A, E : 𝒰) (follows, entrusts, shiftsGuilt : A → A → E → Prop) (decidesForItself : A → E → Prop) (i : A) . (∀(m : A) (e : E) . follows(i,m,e) ⟶ entrusts(i,m,e)) ⟶ (∀(m : A) (e : E) . entrusts(i,m,e) ⟶ ¬decidesForItself(i,e) ∧ shiftsGuilt(i,m,e)) ⟶ (∀(e : E) . (∃(m : A) . follows(i,m,e)) ⟶ ¬decidesForItself(i,e) ∧ (∃(m : A) . follows(i,m,e) ∧ shiftsGuilt(i,m,e)))
~~~

**范围**　第 228 段说交出决定的自由，并且把行动的罪责也推给中介者。这里按不幸意识的理解记下这种转移。劳动的果实和享用是行动的对象性一面，第 843 项另写对此的舍弃。

### 0872

推论　[`universalWillAsCounsel`](../../PhilosophyLean/HegelSpiritRight.lean#L6404)

若完成牺牲时放弃了自己的个别意志，这一放弃自在地就是设定普遍意志，而在当事意识看来却是另一个意志，须由中介者以劝告传来，也还没有被它认作自己的作为，那么就同一次牺牲而言，普遍意志已自在地得到设定，意识却仍未认出这是自己的作为，得到的是中介者的劝告。

~~~text
∀(E, M : 𝒰) (sacrifices, givesUpWill, universalInItself, takenAsAnothers, seesAsOwn : E → Prop) (advises : M → E → Prop) . (∀(e : E) . sacrifices(e) ⟶ givesUpWill(e)) ⟶ (∀(e : E) . givesUpWill(e) ⟶ universalInItself(e) ∧ takenAsAnothers(e)) ⟶ (∀(e : E) . takenAsAnothers(e) ⟶ ¬seesAsOwn(e) ∧ (∃(m : M) . advises(m,e))) ⟶ (∀(e : E) . sacrifices(e) ⟶ universalInItself(e) ∧ ¬seesAsOwn(e) ∧ (∃(m : M) . advises(m,e)))
~~~

**范围**　第 230 段说放弃自身意志按概念有积极意义。takenAsAnothers 记不幸意识把这积极意义归于另一端。这里的普遍性依黑格尔对放弃的解释取得。

## 酸和碱在过程中的规定

[观察自然 ¶¶251–252，GW 9，143–144 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-251>)

> das Verhältnis von Säure

酸和碱起初像两种现成的物体。黑格尔却要追到它们彼此发生作用而过渡到中性产物时，才从这个过程里说出酸与碱各自的规定。

### 0873

推论　[`acidAndBaseInTheProcess`](../../PhilosophyLean/HegelSpiritRight.lean#L6417)

取黑格尔所说的酸与碱这对相对的规定。若这两项进入同一过程而生成中性产物，进入这种生成的各项都在其中失去原来分立的存在，那么可以指明同一过程，酸与碱都进入其中，都随中性产物的生成而失去那种分立的存在。

~~~text
∀(M, P : 𝒰) (opposed : M → M → Prop) (enters : M → P → Prop) (neutralProduct : P → Prop) (remainsSeparate : M → P → Prop) (acid, base : M) . opposed(acid,base) ⟶ (∀(a, b : M) . opposed(a,b) ⟶ (∃(p : P) . enters(a,p) ∧ enters(b,p) ∧ neutralProduct(p))) ⟶ (∀(x : M) (p : P) . enters(x,p) ⟶ neutralProduct(p) ⟶ ¬remainsSeparate(x,p)) ⟶ (∃(p : P) . enters(acid,p) ∧ enters(base,p) ∧ neutralProduct(p) ∧ ¬remainsSeparate(acid,p) ∧ ¬remainsSeparate(base,p))
~~~

**范围**　第 251 段在玻璃电、树脂电之后举酸与碱。黑格尔把过渡到中性产物说成它们的本质。所述限于这段化学例证中规定的意义。

## 感受性和激惹性

[观察自然 ¶¶267–271，GW 9，151–153 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-270>)

> ebensosehr irritabel

在有机活动中，感受已经含有反应，反应也含有返回自身的反思。正当观察想把两项特性分开来量的时候，黑格尔先指出两者各须以同一有机活动为条件。

### 0874

推论　[`reflectionAndReaction`](../../PhilosophyLean/HegelSpiritRight.lean#L6432)

若感受性与激惹性都要求反思和反应结合，两者的结合构成有机活动，又若从感受性和激惹性两面所量的分别就是这同一活动的大小，那么无论从哪一面描述这一活动，两项大小都相等。对前后两次有机活动，就感受性而言有增长，当且仅当就激惹性而言有增长。

~~~text
∀(E, M : 𝒰) (sensitive, irritable, reflects, reacts, organic : E → Prop) (sensitivity, irritability, magnitude : E → M) (grows : M → M → Prop) . (∀(e : E) . sensitive(e) ⟶ reflects(e) ∧ reacts(e)) ⟶ (∀(e : E) . irritable(e) ⟶ reacts(e) ∧ reflects(e)) ⟶ (∀(e : E) . reflects(e) ⟶ reacts(e) ⟶ organic(e)) ⟶ (∀(e : E) . organic(e) ⟶ sensitivity(e) = magnitude(e)) ⟶ (∀(e : E) . organic(e) ⟶ irritability(e) = magnitude(e)) ⟶ (∀(e : E) . sensitive(e) ∨ irritable(e) ⟶ organic(e) ∧ sensitivity(e) = irritability(e)) ∧ (∀(e, f : E) . organic(e) ⟶ organic(f) ⟶ (grows(sensitivity(e),sensitivity(f)) ↔ grows(irritability(e),irritability(f))))
~~~

**范围**　第 270 段论反思与反应相互包含。第 271 段用洞的扩大与取出填充物的增多打比方。两种大小都取自同一现实的同一个量，是这里从环节的不可分走到数量结论时另外写出的前提。grows 记前后两量的增长关系。

## 据同现把性情配给头骨部位

[观察个体与外在现实的关系 ¶335，GW 9，185–186 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-335>)

> eine Menge ruhender Schädelstellen

颅相观察面对头骨上许多静止的部位，又从现实生活中得知许多性情。单凭它们出现于同一个人身上，一处凸起所能配给的性情和一种性情所能配给的部位都还很多。

### 0875

推论　[`freedomOfPairingSitesAndTraits`](../../PhilosophyLean/HegelSpiritRight.lean#L6456)

被观察的行凶者身上有两处不同的骨相，除杀人的性情外也有别的性情。若仅凭同见于此人身上便可把性情同骨相配在一起，那么就杀人的性情而言，可配的不限于选定的那一处。就这处骨相而言，可配的也不限于这一种性情。

~~~text
∀(A, S, T : 𝒰) (hasSite : A → S → Prop) (hasTrait : A → T → Prop) (eligible : T → S → Prop) (a : A) (s, r : S) (murderous, other : T) . s ≠ r ⟶ murderous ≠ other ⟶ hasSite(a,s) ⟶ hasSite(a,r) ⟶ hasTrait(a,murderous) ⟶ hasTrait(a,other) ⟶ (∀(t : T) (p : S) . hasTrait(a,t) ⟶ hasSite(a,p) ⟶ eligible(t,p)) ⟶ ¬(∀(p : S) . eligible(murderous,p) ⟶ p = s) ∧ ¬(∀(t : T) . eligible(t,s) ⟶ t = murderous)
~~~

**范围**　第 335 段一面说杀人的性情可以配到哪一个突起或凹陷上，另一面又由突起或凹陷说回各项性情。eligible 只记在同现这个根据下可供挑选，并不表示两者已有必然联系。

## 用尚未实现的禀赋解释反例

[观察个体与外在现实的关系 ¶¶337–338，GW 9，186–187 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-338>)

> durch diesen Knochen irgend etwas angedeutet

观察者从实际表现出来的性情立下规律。遇到性情没有表现的情形，他把骨形改说成只标出一种可能。黑格尔随即把同一辩解用回原来的观察。

### 0876

推论　[`unfulfilledDispositionAndTheLaw`](../../PhilosophyLean/HegelSpiritRight.lean#L6470)

颅相观察者凭实际见到的性情和某种骨相立下规律，随后又见到有这种骨相而没有这种性情的情形。设他对后一种情形都诉诸尚未发展的禀赋。那么同一种骨相在两人身上，一次配着实际的性情，一次配着所谓未发展的禀赋，所说的性情并不存在。凭这种骨相一律推出现实性情的原说仍不成立。

~~~text
∀(A, M : 𝒰) (marked : A → M → Prop) (actual, disposition, undeveloped : A → Prop) (m : M) . (∃(a : A) . marked(a,m) ∧ actual(a)) ⟶ (∃(a : A) . marked(a,m) ∧ ¬actual(a)) ⟶ (∀(a : A) . marked(a,m) ⟶ ¬actual(a) ⟶ disposition(a) ∧ undeveloped(a)) ⟶ (∃(a, b : A) . a ≠ b ∧ marked(a,m) ∧ marked(b,m) ∧ actual(a) ∧ disposition(b) ∧ undeveloped(b) ∧ ¬actual(b)) ∧ ¬(∀(a : A) . marked(a,m) ⟶ actual(a))
~~~

**范围**　第 337 段把立下规律所据的现实性情同反例出现后所说的空洞可能性连在一起。第 338 段说这番辩解反过来可以用来反驳所要维护的说法。m 是两次观察认定的同种骨相，disposition 属于观察者的辩解。

## 享乐中的目的及其实现

[享乐与必然性 ¶¶362–363，GW 9，199–200 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-362>)

> Einheit beider

个体要在另一个独立的自我意识里享有自己。达到了这个目的，他所看见的已是两个自我意识的统一。目的就在其实现中改变了起初那种孤立的形式。

### 0877

推论　[`theEndAttainedInEnjoyment`](../../PhilosophyLean/HegelSpiritRight.lean#L6486)

若个体在享乐中于另一个独立的自我意识里实现自己，眼前呈现的是双方的统一，而在这统一中它把自己看作普遍者，不再只是孤立的这个个别者，那么这次享乐既让它实现了自己，也使它不再以起初所求的孤立个别者的样子成为自己的对象。

~~~text
∀(A, E : 𝒰) (enjoysWith, united : A → A → E → Prop) (realized, appearsAlone, universal : A → E → Prop) . (∀(a, b : A) (e : E) . enjoysWith(a,b,e) ⟶ realized(a,e) ∧ united(a,b,e)) ⟶ (∀(a, b : A) (e : E) . united(a,b,e) ⟶ ¬appearsAlone(a,e) ∧ universal(a,e)) ⟶ (∀(a, b : A) (e : E) . enjoysWith(a,b,e) ⟶ realized(a,e) ∧ ¬appearsAlone(a,e) ∧ universal(a,e))
~~~

**范围**　第 362 段用「目的的实现本身就是目的的扬弃」说明这次经验。realized 记在他者中实现自己，appearsAlone 记只把自己作为这个独立个别者当成对象，两个谓词分承原文的两个方面。

## 作品消失时仍然得到的满足

[精神的动物王国 ¶¶413–414，GW 9，224–225 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-413>)

> in der Ohrfeige

个体做成的作品被别人毁掉。只要他还能说是自己招来了这次毁坏，消失这件事也能算在自己头上。「事情本身」又从做成的东西移到了引起毁坏的活动上。

### 0878

推论　[`satisfactionInTheVanishingWork`](../../PhilosophyLean/HegelSpiritRight.lean#L6499)

设个体做成的作品被毁，毁掉它的那些人又是个体自己惹来的。若正因为是自己招来的，作品的消失也被它算作自己的行动，并因此使自己感到满意，那么就有同一件作品，自己做成，后来毁掉，它连作品的消失也算作自己的行动，并从中得到满足。

~~~text
∀(A, W : 𝒰) (produces, provokesOthers, countsAsOwn, satisfied : A → W → Prop) (destroyed : W → Prop) (a : A) . (∃(w : W) . produces(a,w) ∧ destroyed(w) ∧ provokesOthers(a,w)) ⟶ (∀(w : W) . destroyed(w) ⟶ provokesOthers(a,w) ⟶ countsAsOwn(a,w)) ⟶ (∀(w : W) . countsAsOwn(a,w) ⟶ satisfied(a,w)) ⟶ (∃(w : W) . produces(a,w) ∧ destroyed(w) ∧ countsAsOwn(a,w) ∧ satisfied(a,w))
~~~

**范围**　第 413 段说个体挑起他人毁掉作品，在作品消失中仍能感到满意。黑格尔把这种满足比作淘气的孩子挨了耳光，觉得这一巴掌毕竟是自己招来的。countsAsOwn 的宾语是作品的消失。

## 为整个生活作准备与公有财物的分取

[审核法律的理性 ¶430，GW 9，233 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-430>)

> jedem nach seinem Bedürfnisse

黑格尔先沿着「无所有权」来想。东西无人占有，便就一时的需要拿来用。有意识者还要为整个生活打算。财物若为大家共有，就得分取。按需和均分这两种安排也就都进入了审查。

### 0879

推论　[`divisionInTheCommunityOfGoods`](../../PhilosophyLean/HegelSpiritRight.lean#L6514)

设甲乙所需各异，没有同一份额能正合两人的所需。若每人都按所需分取，甲乙分到的就不相等。若让甲乙均分，就不能使分给每人的都正合所需。

~~~text
∀(A, S : 𝒰) (fits : A → S → Prop) (share : A → S) (a, b : A) . (∀(s : S) . fits(a,s) ⟶ ¬fits(b,s)) ⟶ ((∀(x : A) . fits(x,share(x))) ⟶ share(a) ≠ share(b)) ∧ (share(a) = share(b) ⟶ ¬(∀(x : A) . fits(x,share(x))))
~~~

**范围**　第 430 段先说有意识者要为整个生活作打算，再在财物公有的设想下讨论分取。fits 取「恰如其所需」。要从按需分取推出黑格尔所说的不平等，须有甲乙所需份额不同这一条件。

**相关校读证明**　[PhG.provisionForTheWholeOfLife](../companion/PhG.md#s15)

## 所有权所含的承认和排除

[审核法律的理性 ¶431，GW 9，233–234 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-431>)

> meine Gleichheit mit allen

审查法则的理性已经把无所有权展开为需要、持久的财物和分取。黑格尔照样展开所有权，写出所有者彼此承认的关系，以及别人承认这东西归我、也就把自己排除在这东西之外的关系。

### 0880

推论　[`recognitionAndExclusionInProperty`](../../PhilosophyLean/HegelSpiritRight.lean#L6529)

甲所有的一件物，别人承认它属于甲，同时把自己排除在这件物之外。若这种承认蕴含甲同承认者的平等，那么有别于甲的乙便同甲平等，又把自己排除在物之外。若把这里的平等理解成不容这种排除，两项规定便相抵。

~~~text
∀(A, O : 𝒰) (owns, excluded : A → O → Prop) (acknowledges : A → A → O → Prop) (equalStanding : A → A → Prop) (a, b : A) (o : O) . a ≠ b ⟶ owns(a,o) ⟶ (∀(x : A) . x ≠ a ⟶ owns(a,o) ⟶ acknowledges(x,a,o) ∧ excluded(x,o)) ⟶ (∀(x : A) . acknowledges(x,a,o) ⟶ equalStanding(a,x)) ⟶ (equalStanding(a,b) ∧ excluded(b,o)) ∧ ((∀(x : A) . equalStanding(a,x) ⟶ ¬excluded(x,o)) ⟶ False)
~~~

**范围**　第 431 段把我受到承认所包含的平等称为排除的反面。式中 equalStanding 所说的平等在人与人之间，excluded 所说的排除涉及这一件物。末项把使两层规定相抵的读法单列出来。

## 寄存物与看法的改变

[审核法律的理性 ¶437，GW 9，236–237 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-437>)

> ein Depositum bei mir gemacht

把自己的东西送给别人，原先看作自己的也就改看作别人的。黑格尔说，看法这样变动本身并无矛盾，反过来改也一样。寄存却已经以东西属于别人为根据。把这项归属也交给看法来决定，连寄存本身也就动摇了。

### 0881

推论　[`changeOfViewAboutADeposit`](../../PhilosophyLean/HegelSpiritRight.lean#L6544)

寄存物原属他人。设保管者已不把它看作别人的，因而据为己有同他改过的看法相合，但扣下别人的财物归自己却违背原有的归属。在这次寄存中，物原属他人，扣下它同新看法相合，仍然违背所有关系。可见同自己的看法相合不足以保证尊重这项归属。

~~~text
∀(D : 𝒰) (deposit, belongsToOther, treatsAsOthers, keeps, consistentWithView, respectsTitle : D → Prop) . (∀(x : D) . deposit(x) ⟶ belongsToOther(x)) ⟶ (∀(x : D) . keeps(x) ⟶ ¬treatsAsOthers(x) ⟶ consistentWithView(x)) ⟶ (∀(x : D) . belongsToOther(x) ⟶ keeps(x) ⟶ ¬respectsTitle(x)) ⟶ (∃(x : D) . deposit(x) ∧ keeps(x) ∧ ¬treatsAsOthers(x)) ⟶ (∃(x : D) . belongsToOther(x) ∧ consistentWithView(x) ∧ ¬respectsTitle(x)) ∧ ¬(∀(x : D) . consistentWithView(x) ⟶ respectsTitle(x))
~~~

**范围**　第 437 段举把自己的东西送给别人的例子，说明改换看法本身没有矛盾，接着说他人的所有是这里既有的根据。keeps 指保管者据为己有，consistentWithView 只就他改换以后的看法说。

## 安葬使亲属承担死者身上的最后行动

[伦理世界 ¶¶452–453，GW 9，244–245 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-452>)

> das reine Sein, der Tod

死亡是个体为共同体所能作的最后一件事，又会作为自然事件发生在他身上。亲属在这里接手，亲自去做原要由自然的力量完成的事情。

### 0882

推论　[`theFamilyTakesOverTheDeed`](../../PhilosophyLean/HegelSpiritRight.lean#L6562)

死者自然终结，形体的毁坏不可免。设亲属为他安葬，因毁坏不可免便自己承担了这一行动，从而在死者的终局中加入有意识的活动。若这样承担使死者上升为普遍的个体，那么同一终局既是死者的自然终结，也由亲属自觉承担，死者由此上升为普遍的个体。

~~~text
∀(A, E : 𝒰) (kin : A → A → Prop) (naturalEnd, necessaryDissolution, raised : A → E → Prop) (buries, takesOver : A → A → E → Prop) (consciousAct : A → E → Prop) (r, d : A) (e : E) . kin(r,d) ⟶ naturalEnd(d,e) ⟶ necessaryDissolution(d,e) ⟶ buries(r,d,e) ⟶ (∀(x, y : A) (t : E) . kin(x,y) ⟶ buries(x,y,t) ⟶ necessaryDissolution(y,t) ⟶ takesOver(x,y,t)) ⟶ (∀(x, y : A) (t : E) . takesOver(x,y,t) ⟶ consciousAct(x,t)) ⟶ (∀(x, y : A) (t : E) . naturalEnd(y,t) ⟶ takesOver(x,y,t) ⟶ consciousAct(x,t) ⟶ raised(y,t)) ⟶ naturalEnd(d,e) ∧ takesOver(r,d,e) ∧ consciousAct(r,e) ∧ raised(d,e)
~~~

**范围**　第 452 段先说亲属把死者从毁坏中夺回，随即用「或者说得更好些」改成亲属自己承担毁坏的行动。e 指死者归于纯粹存在这一过程，亲属所做的是安葬。

## 从已做成的事承认过错

[伦理行动 ¶¶469–471，GW 9，255–256 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-470>)

> es muß seine Schuld anerkennen

儿子杀了侮辱他的人，事后才认出那是父亲。安提戈涅事前已经知道禁令。黑格尔仍写她从所受的痛苦承认犯过。承认在这里涉及对方的法也有其现实的效力。

### 0883

推论　[`acknowledgingTheInjuredLaw`](../../PhilosophyLean/HegelSpiritRight.lean#L6579)

行动者事先知道对立的法，却把它看作强力。设她所做的事侵犯这项法，也由此显出它的现实力量。若行动者必须承认行动所显出的这项法也是自己的法，侵犯自己的法又须承认自己的过错，那么她事先知道而曾看作强力的那项法，正是事后所承认的法。她也须承认自己在这件事上的过错。

~~~text
∀(A, L, D : 𝒰) (knowsBefore, regardsAsForce, ownsAsLaw : A → L → Prop) (does, acknowledgesGuilt : A → D → Prop) (injures, revealsPower : D → L → Prop) (a : A) (l : L) (d : D) . knowsBefore(a,l) ⟶ regardsAsForce(a,l) ⟶ does(a,d) ⟶ injures(d,l) ⟶ (∀(x : D) (m : L) . injures(x,m) ⟶ revealsPower(x,m)) ⟶ (∀(b : A) (x : D) (m : L) . does(b,x) ⟶ revealsPower(x,m) ⟶ ownsAsLaw(b,m)) ⟶ (∀(b : A) (x : D) (m : L) . does(b,x) ⟶ injures(x,m) ⟶ ownsAsLaw(b,m) ⟶ acknowledgesGuilt(b,x)) ⟶ knowsBefore(a,l) ∧ regardsAsForce(a,l) ∧ ownsAsLaw(a,l) ∧ acknowledgesGuilt(a,d)
~~~

**范围**　第 469 段先举儿子杀死侮辱他的人，却不知对方是父亲。第 470 段转到安提戈涅，她已经知道自己将违反的禁令。knowsBefore 指预先知道，ownsAsLaw 指在行动做成之后承认对立面也属于自身的伦理本质。

## 兄弟对同一执掌权的要求

[伦理行动 ¶473，GW 9，256–257 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-473>)

> zweier Brüder

兄弟离开家庭，同样有资格进入共同体的生活。民族精神的政府要由一个个体来体现，这就使两个同有根据的要求无法一同实现。

### 0884

推论　[`equalRightOfTheBrothers`](../../PhilosophyLean/HegelSpiritRight.lean#L6595)

兄弟二人出生有先后，兄长有理由要求执政。若先后使二人有别，在他们进入伦理生活时却不给任何一人优先的权利，因而兄长有理由提出的要求，弟弟也同样有理由提出，而政府的执掌者只能有一人，那么弟弟也有同等权利要求执政，两人的要求却不能都成为现实。

~~~text
∀(A : 𝒰) (brothers, earlier, equalRight : A → A → Prop) (claims, governs : A → Prop) (a, b : A) . brothers(a,b) ⟶ earlier(a,b) ⟶ claims(a) ⟶ (∀(x, y : A) . earlier(x,y) ⟶ x ≠ y) ⟶ (∀(x, y : A) . brothers(x,y) ⟶ earlier(x,y) ⟶ equalRight(x,y)) ⟶ (∀(x, y : A) . equalRight(x,y) ⟶ claims(x) ⟶ claims(y)) ⟶ (∀(x, y : A) . governs(x) ⟶ governs(y) ⟶ x = y) ⟶ equalRight(a,b) ∧ claims(b) ∧ ¬(∀(x : A) . claims(x) ⟶ governs(x))
~~~

**范围**　第 473 段说政府是民族精神单一的自我，容不下双重的个体性。这里把这一点明列为条件。claims 指有根据的要求，governs 指现实执掌。

## 拒绝安葬损及城邦的力量

[伦理行动 ¶¶473–474，GW 9，257–258 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-474>)

> die Pietät der Familie

政府以保卫和攻打城邦来区别两兄弟。它不肯把最后的敬礼给其中一人，恰好毁伤了给自己以力量的家庭敬爱。未归入地下的死者也在地上找到报复的力量。

### 0885

推论　[`denialOfTheLastHonour`](../../PhilosophyLean/HegelSpiritRight.lean#L6610)

在两兄弟互相毁灭以后，共同体以其中一人曾进攻自己为由，拒绝给他最后的荣誉。若这样做侵犯了家族对死者的敬奉，而共同体的力量恰以这种敬奉为根基，那么政府拒绝给进攻者最后的荣誉，便在侵犯家族义务的同时损伤了自己力量的根基。

~~~text
∀(C, A : 𝒰) (attacks : A → C → Prop) (deniesHonour, violatesPiety : C → A → Prop) (restsOnPiety, underminesItself : C → Prop) (city : C) (brother : A) . attacks(brother,city) ⟶ restsOnPiety(city) ⟶ (∀(a : A) . attacks(a,city) ⟶ deniesHonour(city,a)) ⟶ (∀(a : A) . deniesHonour(city,a) ⟶ violatesPiety(city,a)) ⟶ (∀(a : A) . restsOnPiety(city) ⟶ violatesPiety(city,a) ⟶ underminesItself(city)) ⟶ deniesHonour(city,brother) ∧ violatesPiety(city,brother) ∧ underminesItself(city)
~~~

**范围**　第 473 段从人法一面交代政府对两人的不同处置。第 474 段转到公开的精神如何失去自己的根基。deniesHonour 只取这次拒绝安葬的处罚，后文另述遭尸骸玷污祭坛的其他共同体起而报复。

## 对国家权力与财富先后作出的判断

[教化及其现实王国 ¶¶496–498，GW 9，271–272 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-497>)

> in der Staatsmacht

意识从自己能否作为个别者享用和活动来看，又从使众人工作得以维系的普遍性来看。对国家权力和财富的好坏判断，都随它取作尺度的那个方面而变。

### 0886

推论　[`twoJudgmentsOfStateAndWealth`](../../PhilosophyLean/HegelSpiritRight.lean#L6626)

从个别的自为存在看，国家权力使个别行动服从，财富让自己得到享用，意识在前者看到自己的反面，在后者找到自己。从普遍本质看，意识在国家权力中找到自己，在财富的享用中看到自己的反面。若凡从中找到自己的便判为善，看到自己反面的便判为恶，那么前一次判国家权力为恶、财富为善，后一次判国家权力为善、财富为恶。

~~~text
∀(P, S : 𝒰) (findsSelf, findsOpposite, good, bad : S → P → Prop) (individual, substantial : S) (state, wealth : P) . findsOpposite(individual,state) ⟶ findsSelf(individual,wealth) ⟶ findsSelf(substantial,state) ⟶ findsOpposite(substantial,wealth) ⟶ (∀(s : S) (p : P) . findsSelf(s,p) ⟶ good(s,p)) ⟶ (∀(s : S) (p : P) . findsOpposite(s,p) ⟶ bad(s,p)) ⟶ (bad(individual,state) ∧ good(individual,wealth)) ∧ (good(substantial,state) ∧ bad(substantial,wealth))
~~~

**范围**　第 496 段先说出判断的根据。第 497–498 段分别交代从服从和享用、从公共活动的组织与个别享用的短暂性所得的判断。S 指意识取自己的哪一方面作尺度。

## 从所评之物转到评判者的行动

[教化及其现实王国 ¶¶499–501，GW 9，272–273 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-500>)

> als Wohltäter anerkennt

现实的自我意识既有自己的个别生活，又有普遍的本质。黑格尔接着看它在国家权力与财富里是否认出自身。这时服役、感恩、憎恨与轻视都成了判断的内容。

### 0887

推论　[`judgingTheRelationItself`](../../PhilosophyLean/HegelSpiritRight.lean#L6641)

高贵意识在国家权力和财富中都找到自身，卑贱意识则坚持两者都同自己不相等。若从公共权力中找到自己便服役，从财富中找到自己便感到应当致谢，在公共权力中看到自己的反面便憎恨它，在财富中看到自己的反面便轻视它，那么高贵意识服役并感恩，卑贱意识憎恨统治权力并轻视自己所享用的财富。

~~~text
∀(A, P : 𝒰) (findsSelf, findsOpposite, serves, thanks, hates, despises : A → P → Prop) (noble, base : A → Prop) (state, wealth : P) . (∀(a : A) . noble(a) ⟶ findsSelf(a,state) ∧ findsSelf(a,wealth)) ⟶ (∀(a : A) . base(a) ⟶ findsOpposite(a,state) ∧ findsOpposite(a,wealth)) ⟶ (∀(a : A) . findsSelf(a,state) ⟶ serves(a,state)) ⟶ (∀(a : A) . findsSelf(a,wealth) ⟶ thanks(a,wealth)) ⟶ (∀(a : A) . findsOpposite(a,state) ⟶ hates(a,state)) ⟶ (∀(a : A) . findsOpposite(a,wealth) ⟶ despises(a,wealth)) ⟶ (∀(a : A) . noble(a) ⟶ serves(a,state) ∧ thanks(a,wealth)) ∧ (∀(a : A) . base(a) ⟶ hates(a,state) ∧ despises(a,wealth))
~~~

**范围**　第 499 段转而判断意识自身与这两种力量的关系，实际意识兼有自为存在和普遍本质这两个环节。第 500 段的 thanks 指向施惠者致谢。第 501 段还说卑贱意识爱财富又轻视它。

## 信仰中的共同体及其活动

[启蒙与迷信的斗争 ¶549，GW 9，297–298 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-549>)

> der Geist der Gemeinde

启蒙说信仰所朝向的本质出于意识自己的活动。黑格尔在这一说法中认出了共同体的活动，又特意改写了它同信仰的对象之间的关系。

### 0888

推论　[`activityOfTheCommunity`](../../PhilosophyLean/HegelSpiritRight.lean#L6662)

若绝对本质作为共同体的精神，包含由共同体的意识产生出来这一面，同时又是自在自为的，而产生这一面须有共同体的活动，自在自为又使共同体的活动不能成为唯一根据，那么这种精神必有共同体的活动参与，活动却并非它的唯一根据。若缺少共同体的活动，也就说不上是共同体的精神。

~~~text
∀(E, A : 𝒰) (asSpirit : E → Prop) (produces, acts, soleGround : A → E → Prop) (alsoInItself : E → Prop) (community : A) . (∀(e : E) . asSpirit(e) ⟶ produces(community,e) ∧ alsoInItself(e)) ⟶ (∀(e : E) . produces(community,e) ⟶ acts(community,e)) ⟶ (∀(e : E) . alsoInItself(e) ⟶ ¬soleGround(community,e)) ⟶ (∀(e : E) . asSpirit(e) ⟶ acts(community,e) ∧ ¬soleGround(community,e)) ∧ (∀(e : E) . ¬acts(community,e) ⟶ ¬asSpirit(e))
~~~

**范围**　第 549 段先写「只通过」意识的产生，随即改口说「或者毋宁说，不能没有」这种产生。soleGround 取本段所说的唯一根据。产生所涉及的是本质作为共同体的精神这一规定。

## 禁食、意向与实际的舍弃

[启蒙与迷信的斗争 ¶¶569–571，GW 9，308–310 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-570>)

> es ist zu naiv zu fasten

启蒙指出，少吃一顿饭还达不到从一切享用中独立出来的目的。黑格尔接着转向启蒙自己所推重的内在意向，指出只留意向，恰好省去了把它做出来这一步。

### 0889

推论　[`theScopeOfRenunciation`](../../PhilosophyLean/HegelSpiritRight.lean#L6677)

设要表明已经摆脱享用的支配，须解除依恋，也须实际实行这种解脱。若舍弃一次享用仍留下根深蒂固的欲求，那么虽有这个目的，禁食这件事还没有表明已达到所求的自由。若只看内在意向又省去了实际实行这一步，那么即使意向如此，也还没有表明已达到自由。

~~~text
∀(A, E : 𝒰) (renounces, merelyParticular : A → E → Prop) (aims, remainsAttached, showsFreedom, intentionAlone, carriedOut : A → Prop) . (∀(a : A) (e : E) . renounces(a,e) ⟶ merelyParticular(a,e) ⟶ remainsAttached(a)) ⟶ (∀(a : A) . showsFreedom(a) ⟶ ¬remainsAttached(a) ∧ carriedOut(a)) ⟶ (∀(a : A) . intentionAlone(a) ⟶ ¬carriedOut(a)) ⟶ (∀(a : A) (e : E) . aims(a) ⟶ renounces(a,e) ⟶ merelyParticular(a,e) ⟶ aims(a) ∧ remainsAttached(a) ∧ ¬showsFreedom(a)) ∧ (∀(a : A) . aims(a) ⟶ intentionAlone(a) ⟶ aims(a) ∧ ¬carriedOut(a) ∧ ¬showsFreedom(a))
~~~

**范围**　第 570 段是启蒙批评信仰者禁食的手段与目的不相称。第 571 段是黑格尔指出启蒙突出意向，反而省去实际的解脱。这里把两段放回「表明自己已自由」这同一目的来读。merelyParticular 限定舍弃只及于个别享用。

## 获胜的一派与怀疑的效力

[绝对自由与恐怖 ¶591，GW 9，320 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-591>)

> Verdächtigwerden

政府所意愿和实行的事情有确定的内容。绝对自由原来把政府当作普遍意志集中处，它在行动中却显为获胜的一派。对它的反对还只在意图里，政府的反应已经落在这个人的实存上。

### 0890

推论　[`governmentAsTheVictoriousFaction`](../../PhilosophyLean/HegelSpiritRight.lean#L6699)

若政府必实行一项确定的安排，因而排除其余个体，显出特定意志，这两面使它显为一派，就能指出使它显为一派的那次行动。再设同它对立的意志还只有意图，未见外在的罪证，而在这种情形下执政的一派使怀疑发生判罪的效力，那么受怀疑的反对者虽没有外在罪证，也已经受到有罪的处置。

~~~text
∀(G, D, A : 𝒰) (governs, faction : G → Prop) (orders, excludes, particularWill : G → D → Prop) (opposes, intentionOnly, outwardGround, suspected, treatedAsGuilty : G → A → Prop) . (∀(g : G) . governs(g) ⟶ (∃(d : D) . orders(g,d))) ⟶ (∀(g : G) (d : D) . orders(g,d) ⟶ excludes(g,d) ∧ particularWill(g,d)) ⟶ (∀(g : G) (d : D) . excludes(g,d) ⟶ particularWill(g,d) ⟶ faction(g)) ⟶ (∀(g : G) (a : A) . governs(g) ⟶ opposes(g,a) ⟶ intentionOnly(g,a)) ⟶ (∀(g : G) (a : A) . intentionOnly(g,a) ⟶ ¬outwardGround(g,a)) ⟶ (∀(g : G) (a : A) . faction(g) ⟶ opposes(g,a) ⟶ ¬outwardGround(g,a) ⟶ suspected(g,a) ⟶ treatedAsGuilty(g,a)) ⟶ (∀(g : G) . governs(g) ⟶ faction(g) ∧ (∃(d : D) . orders(g,d) ∧ excludes(g,d) ∧ particularWill(g,d)) ∧ (∀(a : A) . opposes(g,a) ⟶ suspected(g,a) ⟶ ¬outwardGround(g,a) ∧ treatedAsGuilty(g,a)))
~~~

**范围**　第 591 段说政府已有现实行动，面对的反对意志却还只在意图里。怀疑取得判罪的效力，是黑格尔在绝对自由这一节进一步写出的关系。这里把它单列为前提。treatedAsGuilty 只说实际处置。

## 完善的道德被放到现实之外

[道德世界观 ¶¶612–615，GW 9，331–332 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-614>)

> als die vollendete Moralität

道德意识先从自己现实存在出发，按纯粹义务来衡量现实，又只肯把完善的道德承认为道德现实。它由此走到一个在现实之外却应当是现实的对象。

### 0891

推论　[`actualityAndTheDemandForPerfection`](../../PhilosophyLean/HegelSpiritRight.lean#L6723)

设现实的自我意识还处在义务与现实的不和谐之中，而完善就要求和谐，那么没有完善的现实自我意识。再加上只有完善才算道德这一条件，就连现实的道德自我意识也没有了，同起初所说有现实的道德自我意识相抵。

~~~text
∀(A : 𝒰) (actual, moral, perfect, harmonious : A → Prop) . (∀(a : A) . actual(a) ⟶ ¬harmonious(a)) ⟶ (∀(a : A) . perfect(a) ⟶ harmonious(a)) ⟶ ¬(∃(a : A) . actual(a) ∧ perfect(a)) ∧ ((∀(a : A) . moral(a) ⟶ perfect(a)) ⟶ ¬(∃(a : A) . actual(a) ∧ moral(a)))
~~~

**范围**　第 612 段先给出起点。第 613 段以纯粹义务为准才从没有完善推到没有道德的现实。第 615 段恢复起点时加上了「只在表象中」这一限定。

## 个别行动与至善

[移置 ¶¶618–621，GW 9，333–335 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-620>)

> der absolute Zweck

个别行动做成了，就把道德目的带进现实。若已实现的至善使自然全都合乎道德法则，改变现状的那种道德行动也就失去了必要的条件。

### 0892

推论　[`actionAndTheHighestGood`](../../PhilosophyLean/HegelSpiritRight.lean#L6738)

已有一项道德行动完成，完成的行动使这项目的同现实的和谐当下呈现。若道德行动须有违背道德法则的东西有待改变，而至善实现时自然已经合乎道德法则，那么在个别行动中已有当下的和谐，在至善实现的状态中却不再有这种道德行动。

~~~text
∀(D, S : 𝒰) (accomplished, presentHarmony : D → Prop) (highestGood, requiresChange, moralAction : S → Prop) . (∃(d : D) . accomplished(d)) ⟶ (∀(d : D) . accomplished(d) ⟶ presentHarmony(d)) ⟶ (∀(s : S) . moralAction(s) ⟶ requiresChange(s)) ⟶ (∀(s : S) . highestGood(s) ⟶ ¬requiresChange(s)) ⟶ (∃(d : D) . accomplished(d) ∧ presentHarmony(d)) ∧ (∀(s : S) . highestGood(s) ⟶ ¬moralAction(s))
~~~

**范围**　第 618 段从已完成的行动说目的和现实的统一。第 620 段说若自然本已合乎道德法则，再扬弃现有的东西反会破坏法则。D 指个别行动，S 指世界的状态，两处和谐所及的范围有别。

## 道德侍从看见的动机

[恶及其宽恕 ¶¶665–666，GW 9，358–359 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-665>)

> Helden für den Kammerdiener

行动也给行动者带来名声，给他以自己的感受。评判者取出行动里总有的这个个别方面，便把它说成行动的动机。黑格尔把这种眼光称作道德侍从的眼光。

### 0893

推论　[`theValetOfMorality`](../../PhilosophyLean/HegelSpiritRight.lean#L6752)

若每个具体行动都有可以当作义务来看的方面，也有行动者个人参与的一面，个人在自己做的事情中享有自我感受，那么评判者只要把这种享受一概说成求自己的幸福，便能给每个行动安上这种动机，哪怕它也可从义务一面来看。若他还从名声说到好名，那么遇到伴有名声的行动，便又会说它出于好名。

~~~text
∀(D, A : 𝒰) (acts : A → D → Prop) (dutyAspect, particular, selfEnjoyment, fame, ascribedHappiness, ascribedAmbition : D → Prop) . (∀(a : A) (d : D) . acts(a,d) ⟶ dutyAspect(d) ∧ particular(d)) ⟶ (∀(a : A) (d : D) . acts(a,d) ⟶ particular(d) ⟶ selfEnjoyment(d)) ⟶ (∀(d : D) . selfEnjoyment(d) ⟶ ascribedHappiness(d)) ⟶ (∀(d : D) . particular(d) ⟶ fame(d) ⟶ ascribedAmbition(d)) ⟶ (∀(a : A) (d : D) . acts(a,d) ⟶ dutyAspect(d) ∧ selfEnjoyment(d) ∧ ascribedHappiness(d) ∧ (fame(d) ⟶ ascribedAmbition(d)))
~~~

**范围**　第 665 段先说评判者不能否认行动可以从义务来看，接着举出名声和自我感受的例子。dutyAspect 记行动可从义务一面来考察，ascribedHappiness 和 ascribedAmbition 记道德侍从的归因。行动者真实的动机留在这里的判断之外。

## 硬心拒绝回应坦白

[恶及其宽恕 ¶¶666–667，GW 9，359–360 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-667>)

> in der Rede seines Urteils

评判者以自己的话说出内心对义务的确信，却只按对方已经做成的事来定他，拒绝听取对方从行动返回自身的那句话。两人之间还剩下的不平等在这里产生。

### 0894

推论　[`refusalOfTheConfession`](../../PhilosophyLean/HegelSpiritRight.lean#L6767)

甲说出坦白，乙作出评判。乙承认自己的判断之辞能表明内在确信，却不承认甲已在言辞中作出放弃。若坦白确已放下行动者孤立的自为存在，而且一贯看待这两次发言就应当也承认坦白成就的放弃，那么甲虽已放弃，乙仍拒绝承认，乙对这两次发言的看待也就不一致。

~~~text
∀(A, U : 𝒰) (confession, judgment : A → U → Prop) (acknowledges : A → U → Prop) (relinquishes : A → U → Prop) (sameMeasure : A → Prop) (a, b : A) (u, v : U) . confession(a,u) ⟶ judgment(b,v) ⟶ acknowledges(b,v) ⟶ ¬acknowledges(b,u) ⟶ (∀(x : A) (w : U) . confession(x,w) ⟶ relinquishes(x,w)) ⟶ (∀(x, y : A) (w, z : U) . sameMeasure(y) ⟶ judgment(y,z) ⟶ acknowledges(y,z) ⟶ relinquishes(x,w) ⟶ acknowledges(y,w)) ⟶ relinquishes(a,u) ∧ ¬acknowledges(b,u) ∧ ¬sameMeasure(b)
~~~

**范围**　第 667 段写评判者拒绝作出相应的坦白。sameMeasure 限于这两次发言体现各自内在态度的效力。这里把黑格尔据以判定硬心自相矛盾的要求明列出来。

## 评判者在坦白者身上看见自己

[恶及其宽恕 ¶¶669–670，GW 9，360–361 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-669>)

> durch die Anschauung seiner selbst im Anderen

行动者已经放下自己对那一次行动的坚持，作为普遍者站在评判者面前。黑格尔由普遍的意识在对方身上认出自己，说明它怎样也能放下自己作出的那个判断。

### 0895

推论　[`theJudgeRecognizesItself`](../../PhilosophyLean/HegelSpiritRight.lean#L6782)

沿用第 862 项写和解的条件。若行动者放下对自己行动的片面坚持，评判者便在他身上认出自己，因而宽恕他，那么甲向乙坦白后，乙就在甲身上认出自己，宽恕甲，放下自己的判断。两人由此彼此承认。

~~~text
∀(A : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes, seesSelfIn : A → A → Prop) (a, b : A) . (∀(x, y : A) . confesses(x,y) ⟶ givesUpDeed(x,y)) ⟶ (∀(y, x : A) . pardons(y,x) ⟶ givesUpJudgment(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ recognizes(x,y) ∧ recognizes(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ seesSelfIn(y,x)) ⟶ (∀(y, x : A) . seesSelfIn(y,x) ⟶ pardons(y,x)) ⟶ confesses(a,b) ⟶ seesSelfIn(b,a) ∧ pardons(b,a) ∧ givesUpJudgment(b,a) ∧ recognizes(a,b) ∧ recognizes(b,a)
~~~

**范围**　第 670 段说，行动者放下自己特殊的现实性，把自己呈现为普遍者，普遍的意识因而在这里认出自己。这里取硬心破裂这一步。第 667 段的拒绝尚未经过这种自我认识。

## 一种表象成为宗教规定的条件

[宗教导论与自然宗教 ¶¶681–684，GW 9，366–370 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-681>)

> welche Bestimmtheit

读者回看各种宗教形态，可以在一种宗教里找到另一种的表象。黑格尔要进一步看，精神自己借哪一种形态认识自己的本质，又在怎样的现实生活中证实它。

### 0896

推论　[`religionAndItsDeterminingShape`](../../PhilosophyLean/HegelSpiritRight.lean#L6799)

若一种形态要成为某一宗教的原则，须经它的现实精神证实，现实精神本身也就须具有这种规定，那么只要在某一宗教里有一项表象出现，而相应的规定并未在现实精神中实现，就有在这宗教中出现却未得到证实、也未成为其原则的表象。可见仅仅出现还不足以成为原则。

~~~text
∀(R, F : 𝒰) (occurs, enacted, principle, borneOut : R → F → Prop) . (∀(r : R) (f : F) . principle(r,f) ⟶ borneOut(r,f)) ⟶ (∀(r : R) (f : F) . borneOut(r,f) ⟶ enacted(r,f)) ⟶ (∃(r : R) (f : F) . occurs(r,f) ∧ ¬enacted(r,f)) ⟶ (∃(r : R) (f : F) . occurs(r,f) ∧ ¬borneOut(r,f) ∧ ¬principle(r,f)) ∧ ¬(∀(r : R) (f : F) . occurs(r,f) ⟶ principle(r,f))
~~~

**范围**　第 681 段把对我们而言所含的各形态同精神自己据以知道本质的形态分开。第 684 段举他所谓「东方宗教」中的神成为人为例，认为相应的和解尚未实现。存在前提依黑格尔的说法列出，这个史实判断没有在这里得到独立论证。

## 工匠制作会说话的形象

[从工匠到艺术宗教 ¶¶696–699，GW 9，375–376 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-698>)

> Der Geist ist Künstler

工匠把自然形态与自我意识的形态结合起来。作品一度说出艰深的智慧，内在意义同表达它的外形还彼此为谜。等到精神从自己给自己以相应的形态，工匠就走到了艺术家的位置。

### 0897

推论　[`theArtificerMeetsAnExpressiveInterior`](../../PhilosophyLean/HegelSpiritRight.lean#L6814)

设工匠在这件作品中结合自然形态与自觉的形态。若这样结合的形象开始自己说出内在的意义，制作者在自己所做的作品中便遇到一个也有自我意识的内心，而这一相遇使工匠成为艺术家，那么工匠就在自己的制作中遇到了能自行表达的内心，由此成为艺术家。

~~~text
∀(A, W : 𝒰) (makes, encounters : A → W → Prop) (combines, expressesItself : W → Prop) (artist : A → Prop) (a : A) . (∃(w : W) . makes(a,w) ∧ combines(w)) ⟶ (∀(w : W) . combines(w) ⟶ expressesItself(w)) ⟶ (∀(x : A) (w : W) . makes(x,w) ⟶ expressesItself(w) ⟶ encounters(x,w)) ⟶ (∀(x : A) (w : W) . encounters(x,w) ⟶ artist(x)) ⟶ artist(a) ∧ (∃(w : W) . makes(a,w) ∧ expressesItself(w) ∧ encounters(a,w))
~~~

**范围**　第 697 段说混合的形象道出艰深的智慧，第 698 段称这一相遇为精神遇到精神。combines 限于黑格尔接合第 695–696 段两种呈现方式所得的作品。

## 祭品与共同的宴饮

[艺术宗教，抽象艺术作品 ¶¶717–718，GW 9，383–384 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-718>)

> zum Mahle

祭献要把财物献给神。黑格尔从作祭品的牲畜、果实说到神的自我给予，又顺着备餐的细节，写出祭献者在舍弃自己财物之际所享用的东西。

### 0898

推论　[`offeringAndTheSacrificialMeal`](../../PhilosophyLean/HegelSpiritRight.lean#L6830)

在为宴饮作准备的献祭中，祭献者献出财物，放下对它的占有要求，神圣本质也已经在这份祭品里给了自己一个实存。若把祭品备作餐食而加以享用，使祭献者在享用中意识到自己同本质的统一，那么同一祭品既经过献出和舍弃，又被享用，祭献者在其中自知同本质相合。

~~~text
∀(A, O : 𝒰) (offers, relinquishes, prepares, enjoys, knowsUnity : A → O → Prop) (embodied : O → Prop) (a : A) . (∃(x : O) . offers(a,x) ∧ prepares(a,x)) ⟶ (∀(x : O) . offers(a,x) ⟶ relinquishes(a,x) ∧ embodied(x)) ⟶ (∀(x : O) . prepares(a,x) ⟶ enjoys(a,x)) ⟶ (∀(x : O) . embodied(x) ⟶ enjoys(a,x) ⟶ knowsUnity(a,x)) ⟶ (∃(x : O) . offers(a,x) ∧ relinquishes(a,x) ∧ embodied(x) ∧ enjoys(a,x) ∧ knowsUnity(a,x))
~~~

**范围**　第 718 段先从牲畜、果实说神圣本质已经作出献身。黑格尔另说地下的抽象本质所得的祭物会整个交出。这里取把可用部分留下来备餐的另一种祭献，enjoys 只取对该部分的享用。

## 史诗复述神与人的同一行动

[艺术宗教，精神的艺术作品 ¶¶729–731，GW 9，389–391 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-730>)

> die Handlung überflüssigerweise

神以个体的面貌进入史诗，便也有主动作为。于是英雄自己所做的事又由神来做。黑格尔在同一行动的两次叙述里看到两边都能独立行动，又各自显得多余。

### 0899

推论　[`oneDeedOfGodsAndMortals`](../../PhilosophyLean/HegelSpiritRight.lean#L6846)

史诗把同一行动既写作凡人承担的事业，又写作神的支配，双方都显得完全从自己出发而行动。若从人的主动看，神的干预显为多余，从神的主动看，人的辛劳又显为白费，那么史诗在说人神都作了同一件事时，也就让双方的努力分别在另一种叙述中显得多余。

~~~text
∀(D : 𝒰) (epic, undertakenByMortals, directedByGods, ownHumanAct, ownDivineAct, humanEffortRedundant, divineEffortRedundant : D → Prop) . (∀(d : D) . epic(d) ⟶ undertakenByMortals(d) ∧ directedByGods(d)) ⟶ (∀(d : D) . undertakenByMortals(d) ⟶ ownHumanAct(d)) ⟶ (∀(d : D) . directedByGods(d) ⟶ ownDivineAct(d)) ⟶ (∀(d : D) . ownHumanAct(d) ⟶ divineEffortRedundant(d)) ⟶ (∀(d : D) . ownDivineAct(d) ⟶ humanEffortRedundant(d)) ⟶ (∀(d : D) . epic(d) ⟶ ownHumanAct(d) ∧ ownDivineAct(d) ∧ divineEffortRedundant(d) ∧ humanEffortRedundant(d))
~~~

**范围**　第 730 段先说普遍的力量取得个体形态，由此也有了行动的原则。ownHumanAct 与 ownDivineAct 记两边各以主动者的面貌出现。多余是黑格尔对史诗分派同一行动方式的评语。

## 悲剧行动中显露的另一方

[艺术宗教，精神的艺术作品 ¶¶736–738，GW 9，393–395 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-737>)

> dem Wissen nach

从行动的内容看，是家庭和国家各自的力量。从行动者所知来看，又有显露和隐蔽的区别。行动实行其中一方，便把另一方也唤醒，使它从隐蔽处显现。

### 0900

推论　[`disclosureInTragicAction`](../../PhilosophyLean/HegelSpiritRight.lean#L6864)

沿用第 857 项中两项法则相连而行动履行一方、侵犯另一方的说明。设悲剧人物按自己的性格只知道其中一种力量，另一种原来隐而不见，而受侵犯的力量一经唤起便会显出。那么人物所知的法在行动中得以实行，原先隐而不见的力量又在同一次行动中受侵犯，由此显出自己。

~~~text
∀(D, L : 𝒰) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils, injures, rouses, known, hidden, revealed : D → L → Prop) (d : D) (l, m : L) . united(l,m) ⟶ executesAgainst(d,l,m) ⟶ (∀(x : D) (a, b : L) . executesAgainst(x,a,b) ⟶ fulfils(x,a) ∧ injures(x,b)) ⟶ (∀(x : D) (a, b : L) . united(a,b) ⟶ fulfils(x,a) ⟶ injures(x,b) ⟶ rouses(x,b)) ⟶ known(d,l) ⟶ hidden(d,m) ⟶ (∀(x : D) (b : L) . rouses(x,b) ⟶ revealed(x,b)) ⟶ (known(d,l) ∧ fulfils(d,l)) ∧ (hidden(d,m) ∧ injures(d,m) ∧ revealed(d,m))
~~~

**范围**　第 736 段明说回到伦理实体的内容，指家庭和国家的两种力量。第 737 段再就知识说显露和隐蔽。第 738 段在行动中写出转变。hidden 取行动前，revealed 取行动唤起另一方之时。

## 神的初次显现与共同体的精神生活

[启示宗教 ¶¶763–766，GW 9，407–409 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-765>)

> der wahre Inhalt

黑格尔回顾神显现为一个现实的人。这一个人的直接显现消逝了，共同体在自己的活动中才把它知道为精神。若只追溯初次显现时的话，恰把后来展开的生活拆掉了。

### 0901

推论　[`theFirstAppearanceAndTheLifeOfSpirit`](../../PhilosophyLean/HegelSpiritRight.lean#L6879)

若把精神的生活还原为起初的直接显现就抽去了共同体对自己表象的活动，而理解这种生活须保留这一活动，把握精神的概念又须理解这种生活，那么这样的还原既没有把握共同体中精神的生活，也没有把握精神的概念。

~~~text
∀(A : 𝒰) (reducesToOrigin, retainsCommunityActivity, graspsLife, graspsConcept : A → Prop) . (∀(a : A) . reducesToOrigin(a) ⟶ ¬retainsCommunityActivity(a)) ⟶ (∀(a : A) . graspsLife(a) ⟶ retainsCommunityActivity(a)) ⟶ (∀(a : A) . graspsConcept(a) ⟶ graspsLife(a)) ⟶ (∀(a : A) . reducesToOrigin(a) ⟶ ¬graspsLife(a) ∧ ¬graspsConcept(a))
~~~

**范围**　第 766 段说，把共同体丰富的生活拆回最初的一根线，追到早期共同体的表象甚至那位现实的人所说的话，是把初次显现的直接起源同概念的单纯性混在一起。reducesToOrigin 专指抽去了后来活动的还原。

## 从恶的表象到自我意识知道恶

[启示宗教 ¶¶777，782–783，GW 9，413–418 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-777>)

> Insichgehen des natürlichen Daseins

表象把内返说成恶，自我意识则把自己的自然实存知道为恶，正由此离开自然的直接性。在这一步中产生的是恶的思想，进一步的变化还要展开。

### 0902

推论　[`knowingEvilAsTheFirstMoment`](../../PhilosophyLean/HegelSpiritRight.lean#L6892)

在自我意识这一环节里，若内返是认识到自然的直接存在为恶，在这种认识中内返便离开了这种直接性，由此向罪而死，而这正是和解的第一个环节，那么这一次内返既是对恶的认识，也是向罪而死和和解的开始。

~~~text
∀(E : 𝒰) (turnsInward, knowsNaturalAsEvil, leavesImmediacy, dyingToSin, firstMoment : E → Prop) . (∀(e : E) . turnsInward(e) ⟶ knowsNaturalAsEvil(e)) ⟶ (∀(e : E) . turnsInward(e) ⟶ knowsNaturalAsEvil(e) ⟶ leavesImmediacy(e)) ⟶ (∀(e : E) . leavesImmediacy(e) ⟶ dyingToSin(e)) ⟶ (∀(e : E) . dyingToSin(e) ⟶ firstMoment(e)) ⟶ (∀(e : E) . turnsInward(e) ⟶ knowsNaturalAsEvil(e) ∧ dyingToSin(e) ∧ firstMoment(e))
~~~

**范围**　第 777 段在表象中把精神的自然实存的内返说成恶。第 783 段转到自我意识，强调在这里产生的是恶的思想。leavesImmediacy 特指离开已被认识为恶的自然实存这一直接状态。

## 共同体把和解表象为遥远的事

[启示宗教 ¶787，GW 9，420–421 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-787>)

> ein Fernes der Zukunft

和解已经在共同体心里。它把和解说出来，却说成另一个自我过去所做的事和自己将来要达到的事。当下现实在它的意识中还没有精神的形态。

### 0903

推论　[`reconciliationAsDistant`](../../PhilosophyLean/HegelSpiritRight.lean#L6906)

设共同体自在地已同本质和解，却把和解的积极意义归给另一个自我过去所做的事，在自己的活动中没有认出这层意义。若因此把自己的和解看成尚在将来，眼前的世界对它便还没有精神的形态。那么另一自我的和解在它看来远在过去，它自己的和解远在将来，眼前世界仍有待转化。

~~~text
∀(C : 𝒰) (reconciledInItself, ascribesToOther, recognizesInOwnAct, otherInPast, ownInFuture, presentAsSpirit : C → Prop) . (∀(c : C) . ascribesToOther(c) ⟶ ¬recognizesInOwnAct(c) ∧ otherInPast(c)) ⟶ (∀(c : C) . reconciledInItself(c) ⟶ ¬recognizesInOwnAct(c) ⟶ ownInFuture(c)) ⟶ (∀(c : C) . ownInFuture(c) ⟶ ¬presentAsSpirit(c)) ⟶ (∀(c : C) . reconciledInItself(c) ⟶ ascribesToOther(c) ⟶ otherInPast(c) ∧ ownInFuture(c) ∧ ¬presentAsSpirit(c))
~~~

**范围**　第 787 段同时说和解在共同体心里。这里两处远近都说和解怎样进入它的意识。presentAsSpirit 指当下现实对这个自我意识已具有精神的形态。

## 宽恕中重新出现的各个环节

[绝对知识 ¶¶789–793，GW 9，422–425 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-793>)

> In der Verzeihung sahen wir

黑格尔依次回顾观察、教化、有用性、道德和良心。他从宽恕中读出个别的自我与普遍的知识怎样在相互承认中相遇，并把这最后的环节看成先前诸环节的统一。

### 0904

推论　[`forgivenessAndTheUnityOfTheMoments`](../../PhilosophyLean/HegelSpiritRight.lean#L6921)

沿用第 862 项，设甲坦白，乙宽恕。若双方的放弃使直接实存在这里有了纯粹知识的意义，相互承认使每一方在另一方那里知道这个个别自我，而彼此这样知道又使普遍本质对每一方都作为知识而有效，那么这同一次和解就同时显出三个环节。直接实存有知识的意义，彼此的关系是对个别自我的知，双方都把普遍本质知道为知识。

~~~text
∀(A : 𝒰) (confesses, givesUpDeed, pardons, givesUpJudgment, recognizes, knowsSelf, knowsUniversal, existenceAsKnowing : A → A → Prop) (a, b : A) . (∀(x, y : A) . confesses(x,y) ⟶ givesUpDeed(x,y)) ⟶ (∀(y, x : A) . pardons(y,x) ⟶ givesUpJudgment(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ recognizes(x,y) ∧ recognizes(y,x)) ⟶ (∀(x, y : A) . givesUpDeed(x,y) ⟶ givesUpJudgment(y,x) ⟶ existenceAsKnowing(x,y)) ⟶ (∀(x, y : A) . recognizes(x,y) ⟶ knowsSelf(x,y)) ⟶ (∀(x, y : A) . knowsSelf(x,y) ⟶ knowsSelf(y,x) ⟶ knowsUniversal(x,y)) ⟶ confesses(a,b) ⟶ pardons(b,a) ⟶ existenceAsKnowing(a,b) ∧ (knowsSelf(a,b) ∧ knowsSelf(b,a)) ∧ (knowsUniversal(a,b) ∧ knowsUniversal(b,a))
~~~

**范围**　第 789 段分说物、关系与本质。第 790–792 段依观察、有用性和道德意识回顾这些环节。第 793 段把三者重新读进宽恕。由相互承认到彼此知道个别自我、再到普遍者对双方的意义，是这里据第 793 段末尾另列的两步。

## 科学的环节与显现着的精神形态

[绝对知识 ¶¶805–806，GW 9，431–433 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-805>)

> eine Gestalt des erscheinenden Geistes

科学在概念中陈述自己的内容。黑格尔说，每一个抽象环节又同显现着的精神的一种形态相应。到下一段，他循着概念走回最初的感性意识。

### 0905

推论　[`aShapeForEachMomentOfScience`](../../PhilosophyLean/HegelSpiritRight.lean#L6940)

若科学中每一抽象环节都有显现着的精神的一种形态与之相应，这一环节的内容又在相应形态中表现出来，那么凡属科学某个环节的内容，都能在显现着的精神的一种形态中见到。

~~~text
∀(M, F, C : 𝒰) (moment : M → Prop) (corresponds : M → F → Prop) (content : M → C → Prop) (appears : F → C → Prop) . (∀(m : M) . moment(m) ⟶ (∃(f : F) . corresponds(m,f))) ⟶ (∀(m : M) (f : F) (c : C) . corresponds(m,f) ⟶ content(m,c) ⟶ appears(f,c)) ⟶ (∀(c : C) . (∃(m : M) . moment(m) ∧ content(m,c)) ⟶ (∃(f : F) . appears(f,c)))
~~~

**范围**　第 805 段说实存着的精神在内容上同科学一样丰富，这里取从科学的抽象环节到精神形态的方向。corresponds 只记相应，第 806 段再由纯概念向意识的过渡说到原先的感性意识。

## 在更高的阶段重新开始

[绝对知识 ¶808，GW 9，433–434 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-808>)

> auf einer höheren Stufe

新形态尚须从自己的直接性开始，仿佛没有从过去的精神那里学到什么。回忆保存了那些经验，使新精神得以接过先前的世界。重头开始因而有了更高的起点。

### 0906

推论　[`beginningAnewInRecollection`](../../PhilosophyLean/HegelSpiritRight.lean#L6954)

沿用第 868 项对回忆所保存的形态的说明。设新的精神接替前一个精神时，前一精神离开而仍保存在回忆中的形态使后继者接过原有世界，同时从自己眼前的直接性重新开始。若带着这份承继重新开始，就在较高的阶段开始，那么后继的精神便既接过前一精神的世界，又从头开始，且这开端已在较高的阶段。

~~~text
∀(S, F : 𝒰) (knowsSubstance, returns : S → Prop) (inhabits, leaves, entrusts, preserved : S → F → Prop) (succeeds, inherits : S → S → Prop) (startsAnew, higher : S → Prop) . (∀(s : S) . knowsSubstance(s) ⟶ returns(s)) ⟶ (∀(s : S) (f : F) . returns(s) ⟶ inhabits(s,f) ⟶ leaves(s,f) ∧ entrusts(s,f)) ⟶ (∀(s : S) (f : F) . entrusts(s,f) ⟶ preserved(s,f)) ⟶ (∀(s, t : S) (f : F) . succeeds(t,s) ⟶ leaves(s,f) ⟶ preserved(s,f) ⟶ inherits(t,s) ∧ startsAnew(t)) ⟶ (∀(s, t : S) . inherits(t,s) ⟶ startsAnew(t) ⟶ higher(t)) ⟶ (∀(s, t : S) (f : F) . knowsSubstance(s) ⟶ inhabits(s,f) ⟶ succeeds(t,s) ⟶ inherits(t,s) ∧ startsAnew(t) ∧ higher(t))
~~~

**范围**　第 808 段说旧的实存从知识中重生，成为新的世界和精神形态。succeeds 的前项是后继者。higher 依据黑格尔把回忆说成实体的内部和更高形式，所指是开端已包含以往的教养。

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

## 喜剧中演员摆弄自己的面具

[艺术宗教，精神的艺术作品 ¶¶744–747，GW 9，397–400 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-744>)

> und läßt die Maske fallen

喜剧演员自己戴上角色的面具，又把它放下，以日常的样子走出来。观众接着看到，神圣力量在戏里失去独立地位，能扮演这些力量的自我却在这场消失中保存了自己。

### 0919

推论　[`theSelfPlaysWithTheMask`](../../PhilosophyLean/HegelSpiritRight.lean#L535)

喜剧的自我戴上一副面具，面具所代表的力量自称能独立存在。若自我戴着面具就能说出这种自命不凡的可笑，随后又在游戏中放下面具，使那种力量失去独立的外观，而自我在这场消解中仍保持自己，那么这同一副面具既由它戴上，又由它加以嘲弄，角色的独立外观消失，扮演的自我仍在。

~~~text
∀(A, M : 𝒰) (assumes, laysAside, outlives, mocks : A → M → Prop) (claimsIndependence, losesIndependence : M → Prop) (a : A) . (∃(m : M) . assumes(a,m) ∧ claimsIndependence(m) ∧ laysAside(a,m)) ⟶ (∀(m : M) . assumes(a,m) ⟶ claimsIndependence(m) ⟶ mocks(a,m)) ⟶ (∀(m : M) . mocks(a,m) ⟶ laysAside(a,m) ⟶ losesIndependence(m) ∧ outlives(a,m)) ⟶ (∃(m : M) . assumes(a,m) ∧ mocks(a,m) ∧ losesIndependence(m) ∧ outlives(a,m))
~~~

**范围**　第 744 段写演员戴上面具又在自己的寻常样子里走出来。第 747 段把神的消失同个别自我在这种消失中的自我保持连起来。outlives 记自我在这场表演中仍然存在。

## 展开清单与收集所示内容

[序言 ¶¶20–24，感性确定性 ¶107，供第 751、757、771 项使用](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-20>)

> durch seine Entwicklung

检验有限展示能否覆盖所要求的环节时，须先证明已经收进来的东西不会在后来失去。这是清单操作的性质，不能直接替代原文谈到的扬弃。

### 0920

辅助引理　[`inherited`](../../PhilosophyLean/HegelSpiritRight.lean#L1197)

经逐项添加的有限展开，原清单的每一项都还在新清单中。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (s, t : X → Prop) . Develops(OpenOne(n), s, t) ⟶ (∀(x : X) . s(x) ⟶ t(x))
~~~

**范围**　记录在场不等于原规定的独立效力仍被承认。

### 0921

辅助引理　[`finite_list`](../../PhilosophyLean/HegelSpiritRight.lean#L1335)

给定由开端展开所得的一份清单，任给一张有限表，都可以把原清单再展开，使表中凡为目的所要求的项全在所得的新清单内。

~~~text
∀(X : 𝒰) (n : X → X → Prop) (a : X) (s : X → Prop) (xs : List(X)) . Develops(OpenOne(n), Begun(a), s) ⟶ (∃(u : X → Prop) . Develops(OpenOne(n), s, u) ∧ (∀(x : X) . x ∈ xs ⟶ ImpliedByPurpose(n, a, x) ⟶ u(x)))
~~~

**范围**　这份后续清单可依有限表而变，并未保证把所有无限多要求一次收齐。

### 0922

推论　[`same_collection`](../../PhilosophyLean/HegelSpiritRight.lean#L1618)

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

辅助引理　[`same_becomes_unequal`](../../PhilosophyLean/HegelSpiritRight.lean#L3242)

任一两值标记取反后与本身不同。

~~~text
∀(b : 𝔹) . opposite(b) ≠ b
~~~

**范围**　没有不动点由所选取反表决定。

### 0924

辅助引理　[`unequal_becomes_same`](../../PhilosophyLean/HegelSpiritRight.lean#L3245)

任一两值标记取反两次都回到原值。

~~~text
∀(b : 𝔹) . opposite(opposite(b)) = b
~~~

**范围**　一次不同与两次复原在多值域可以分离。

### 0925

例证　[`division_and_return_are_one_cycle`](../../PhilosophyLean/HegelSpiritRight.lean#L3310)

同一个取反运算使每项一步有别、两步复原。

~~~text
∀(b : 𝔹) . opposite(b) ≠ b ∧ opposite(opposite(b)) = b
~~~

**范围**　两步由第 923、924 项合并而来，未从算术循环导出无限性或自我意识。

## 先前的规定作为环节留在自我意识中

[自我意识 ¶167，GW 9，103–104 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-167>)

> seine Momente haben sich zugleich ebenso aufbewahrt

意谓的存在、知觉的个别性和普遍性、知性的内在，都还留在自我意识中。黑格尔逐项列出这些规定，说它们失去的是各自独立充当本质的地位。随后才写差别对意识仍须有存在的形态。

### 0926

推论　[`preservedAsMoments`](../../PhilosophyLean/HegelSpiritRight.lean#L4023)

若前几种意识形态的规定在自我意识中保存下来，保存下来便作为它的环节，而作为这种环节的规定已经不再独立地充当本质，那么这些规定一一得到保存，同时又失去了原有的本质地位。

~~~text
∀(D : 𝒰) (earlier, retained, moment, essential : D → Prop) . (∀(d : D) . earlier(d) ⟶ retained(d)) ⟶ (∀(d : D) . earlier(d) ⟶ retained(d) ⟶ moment(d)) ⟶ (∀(d : D) . moment(d) ⟶ ¬essential(d)) ⟶ (∀(d : D) . earlier(d) ⟶ retained(d) ∧ ¬essential(d))
~~~

**范围**　第 167 段列出意谓的存在、知觉的个别性及与之对立的普遍性、知性的空洞内在。这里的 essential 指这些规定各自独立地充当本质。第 168 段转而说明生命作为对象的独立性。

## 各自回到自身又使对方自由

[自我意识 A，¶¶179–184，GW 9，109–110 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-183>)

> Das Tun ist also

自我意识在他者身上发现自己。它扬弃自己在他者中的存在，就把自己收回，也让他者自由。这样的活动还得由对方亲自实行。第 183 段把对自己和对对方的行动都写成双方的事。

### 0927

推论　[`onePartyCannotPerformForBoth`](../../PhilosophyLean/HegelSpiritRight.lean#L4125)

按第 814 项的三个条件，若甲已做了自己要求乙做的事，乙却没有做，那么承认的运动未能实现，甲也没有看见乙照所要求的那样做。

~~~text
∀(A, D : 𝒰) (enacted : A → A → Prop) (asks, sees : A → A → D → Prop) (does : A → D → Prop) (a, b : A) (d : D) . (∀(x, y : A) (u : D) . enacted(x,y) ⟶ asks(x,y,u) ⟶ does(x,u)) ⟶ (∀(x, y : A) (u : D) . enacted(x,y) ⟶ does(x,u) ⟶ sees(x,y,u)) ⟶ (∀(x, y : A) (u : D) . sees(x,y,u) ⟶ does(y,u)) ⟶ asks(a,b,d) ⟶ does(a,d) ⟶ ¬does(b,d) ⟶ does(a,d) ∧ ¬enacted(a,b) ∧ ¬sees(a,b,d)
~~~

**范围**　第 182 段称单方面的行动徒劳，因为对方作为独立的一方，还须自己去做。这里保留甲已经做了这件事，所缺的是乙自己的活动。

### 0928

推论　[`returnAlsoReleasesTheOther`](../../PhilosophyLean/HegelSpiritRight.lean#L4138)

设甲在乙身上发现自己，因而甲扬弃自己的他在也就是扬弃自己在乙中的存在。若扬弃他在使甲经乙回到自身，扬弃自己在乙中的存在又使乙得到自由，那么甲这一次扬弃既使自己经乙回到自身，也把乙放还给乙自己。

~~~text
∀(A : 𝒰) (findsSelfIn, cancelsOtherness, cancelsBeingIn, returnsThrough, releases : A → A → Prop) . (∀(x, y : A) . findsSelfIn(x,y) ⟶ cancelsOtherness(x,y) ⟶ cancelsBeingIn(x,y)) ⟶ (∀(x, y : A) . cancelsOtherness(x,y) ⟶ returnsThrough(x,y)) ⟶ (∀(x, y : A) . cancelsBeingIn(x,y) ⟶ releases(x,y)) ⟶ (∀(a, b : A) . findsSelfIn(a,b) ⟶ cancelsOtherness(a,b) ⟶ returnsThrough(a,b) ∧ releases(a,b))
~~~

**范围**　第 181 段从一方写出返回的双重意义。第 182 段继而说这也是对方自己的活动，第 184 段才说彼此都为对方充当中项。

## 作为人格受到承认的限度

[自我意识 A，¶¶186–188，GW 9，110–112 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-187>)

> kann wohl als Person anerkannt werden

黑格尔承认，未经生命的冒险也可以作为人格得到承认。他把冒险的必要性放在这里所求的确证上。要显出独立的自为存在，须向自己和对方表明，自由能超出对直接生命的依恋。

### 0929

推论　[`riskingLifeAndBeingRecognizedAsAPerson`](../../PhilosophyLean/HegelSpiritRight.lean#L4179)

若取得作为独立自我意识而被承认的真理须证实自由，证实自由又须冒生命之险，那么只要容许有未经这种冒险而作为人格得到承认的情形，就有作为人格被承认却未取得这种真理的情形。凡取得这种真理者，都曾冒生命之险。

~~~text
∀(A : 𝒰) (asPerson, asIndependent, provedFreedom, risked : A → Prop) . (∀(x : A) . asIndependent(x) ⟶ provedFreedom(x)) ⟶ (∀(x : A) . provedFreedom(x) ⟶ risked(x)) ⟶ (∃(x : A) . asPerson(x) ∧ ¬risked(x)) ⟶ (∃(x : A) . asPerson(x) ∧ ¬asIndependent(x)) ∧ (∀(x : A) . asIndependent(x) ⟶ risked(x))
~~~

**范围**　第 187 段用「可以作为人格得到承认」限定冒险的必要性。量词容纳这项可能情形。第 188 段才考察争斗真的以死亡告终会怎样。

## 主人所得的片面承认

[自我意识 A，¶¶190–192，GW 9，112–114 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-191>)

> dies Moment des Anerkennens

服役者把自己当作无关本质的，做了主人对他做的事。黑格尔又指出两处缺失。主人没有把自己对服役者做的事也用在自己身上，服役者也没有把自己对自己做的事用到主人身上。

### 0930

推论　[`unequalActionInLordship`](../../PhilosophyLean/HegelSpiritRight.lean#L4193)

设主人取消服役者的独立自为，服役者也这样对待自己。若严格意义的承认要求各方对自己和对方都作相应的事，它便要求主人也这样对自己、服役者也这样对主人。这两步少了哪一步，都还没有成就严格意义的承认。

~~~text
∀(A : 𝒰) (setsAside, proper : A → A → Prop) (lord, servant : A) . setsAside(lord,servant) ⟶ setsAside(servant,servant) ⟶ (∀(x, y : A) . proper(x,y) ⟶ setsAside(x,y) ⟶ setsAside(x,x)) ⟶ (∀(x, y : A) . proper(x,y) ⟶ setsAside(y,y) ⟶ setsAside(y,x)) ⟶ (proper(lord,servant) ⟶ setsAside(lord,lord) ∧ setsAside(servant,lord)) ∧ (¬setsAside(lord,lord) ∨ ¬setsAside(servant,lord) ⟶ ¬proper(lord,servant))
~~~

**范围**　setsAside 的前项是行动者，后项是他所对待的一方。第 191 段先指出主人对服役者所做的事也是服役者自己所做的，再说主人的自我否定和服役者针对主人的行动两者都缺少。

## 恐惧怎样贯彻到生活并向意识显现

[自我意识 A 末 ¶196，GW 9，115–116 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-196>)

> Ohne die Zucht des Dienstes

没有服役和服从的约束，恐惧停在形式上。没有赋形，恐惧停在内心，缄默无声。两处都说恐惧已有，分别指出它还缺少什么。

### 0931

推论　[`fear_alone_is_formal`](../../PhilosophyLean/HegelSpiritRight.lean#L4248)

若确有恐惧，恐惧贯彻到现实生活中需要服役的约束，而此种约束缺失，就有恐惧却没有贯彻到现实生活中。

~~~text
∀(fear, service, lived : Prop) . fear ⟶ (lived ⟶ service) ⟶ ¬service ⟶ fear ∧ ¬lived
~~~

**范围**　第 196 段用「停留在形式上」写这种情形。此式取紧接着说的未能遍及有意识的现实生活。

### 0932

推论　[`fear_without_formation`](../../PhilosophyLean/HegelSpiritRight.lean#L4252)

若确有恐惧，自己的活动要向自己显现需要给物赋形，而赋形缺失，就有恐惧却没有这种显现。

~~~text
∀(fear, forming, visible : Prop) . fear ⟶ (visible ⟶ forming) ⟶ ¬forming ⟶ fear ∧ ¬visible
~~~

**范围**　第 196 段称这时的恐惧「停在内心而无声」。visible 指自为存在在成形的物中作为意识自己的活动向它显现。

## 给合一以希望的形象

[自我意识 B，¶¶210–213，GW 9，123–124 页](<https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-212>)

> die Hoffnung, mit ihm eins zu werden

不变者也有了个别形象，似乎离个别意识近了。这个形象给合一以希望。作为感性现实，它又带有偶然性。横在希望和当下实现之间的正是形象本身带有的这种偶然性。

### 0933

推论　[`hopeAndDistanceInOneShape`](../../PhilosophyLean/HegelSpiritRight.lean#L5552)

设不变者已有个别的形象。若这样的形象既给同它合一的希望以根据，又带着感性现实的偶然性，而这种偶然性阻隔所盼的当下实现，那么有同一形象，既寄托希望又不能使希望实现。循着这种形象去求，也找不到能这样实现希望的形象。

~~~text
∀(F : 𝒰) (shape, groundsHope, contingent, fulfils : F → Prop) . (∃(f : F) . shape(f)) ⟶ (∀(f : F) . shape(f) ⟶ groundsHope(f) ∧ contingent(f)) ⟶ (∀(f : F) . contingent(f) ⟶ ¬fulfils(f)) ⟶ (∃(f : F) . shape(f) ∧ groundsHope(f) ∧ ¬fulfils(f)) ∧ ¬(∃(f : F) . shape(f) ∧ fulfils(f))
~~~

**范围**　第 212 段把横在希望与实现之间的偶然性放在给希望以根据的形象之中。这里只取把感性个别者当下握在手里的实现方式。第 213 段接着要求改变自己同这个形象的关系。

**相关校读证明**　[PhG.individualAndGrave](../companion/PhG.md#s16)
