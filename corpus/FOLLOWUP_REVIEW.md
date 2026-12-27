# 改过的句子重新读过以后

[核对方法](SEMANTICS.md) · [编号命题](RETAINED_REVIEW.md) · [分章与逐项对读](REPEATED_REVIEW.md) · [校读证明](COMPANION_REVIEW.md) · [本轮题本与评语](data/followup_review.json) · [复算及重建题本](tools/followup_review.py)

以下记录的是同一模型分两次读公式和中文的结果。两次都判相符，只说明评阅者同意那份回译。例如[维勒曼篇改写的命题](REVISIONS.md)曾有回译准确复述了公式，公式的条件却偏离了原书。这里保留旧题本上的判断。复核原书、公式和 Lean 须另查每项依据。

## 同一条目只计一次

表中每项取截至本轮最后一份有两次判读的题面。原有编号的 4,737 条，中国哲学三章的 157 条，十七篇的 548 条对读，校记中的 1,211 条证明，正文检验和莱布尼茨附证的 39 条，均按不同的命题编号或声明计数。一处材料可引出多项证明，不能用这个分母数原典段落。

合计 6,692 项，6,683 项两次都判中文和公式相符（99.87%）。有 9 项至少一次判有差异或存疑。之后另有 92 项的中文或符号说明发生过变化，其中 38 个位置已更换命题。8 项新增证明未收入这些题本。原来的判断只对应当时的题面。

| 所评材料 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 合计 | 6692 | 6683（99.9%） | 2 | 0 | 7 | 6685/6692（99.9%） |
| 中国哲学三章 | 157 | 157（100.0%） | 0 | 0 | 0 | 157/157（100.0%） |
| 原有编号命题 | 4737 | 4731（99.9%） | 0 | 0 | 6 | 4731/4737（99.9%） |
| 校读证明 | 1211 | 1208（99.8%） | 2 | 0 | 1 | 1210/1211（99.9%） |
| 正文检验和分章附证 | 39 | 39（100.0%） | 0 | 0 | 0 | 39/39（100.0%） |
| 著述与体系的逐项对读 | 548 | 548（100.0%） | 0 | 0 | 0 | 548/548（100.0%） |

## 哪些条目重新给了两份评语

本轮共 609 项，各自交给两个分开的同模型会话，合用 12 个会话。题序、定义摘录、两个会话读到的句子和给出的理由都可以逐项核查。没有附上先前的判词、范围注、证明或原书。题面有变动的 547 项中，544 项改过回译，另 3 项只改了符号说明。这 547 项中有 298 项校读证明还并列给出 Lean 展开隐参后的同一命题。因题面所给的线索也会变动，前后差别不能全归于改写中文。

| 所评材料 | 项数 | 均判一致 | 均判有差异 | 均存疑 | 异判 | 两次同判 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 改前 | 547 | 30（5.5%） | 331 | 8 | 178 | 369/547（67.5%） |
| 改后 | 547 | 539（98.5%） | 2 | 0 | 6 | 541/547（98.9%） |
| 首次作成对判读 | 62 | 61（98.4%） | 0 | 0 | 1 | 61/62（98.4%） |
| 本轮题本 | 609 | 600（98.5%） | 2 | 0 | 7 | 602/609（98.9%） |

同样这 547 项，改前 30 项、改后 539 项两次都判相符。其中 509 项在改后才两次均判相符，0 项在改后有一次或两次未判相符。下面把每一项前后的两次判词并列计数。

| 改前两次判词 | 改后均判一致 | 改后均判有差异 | 改后均存疑 | 改后异判 |
| --- | ---: | ---: | ---: | ---: |
| 均判一致 | 30 | 0 | 0 | 0 |
| 均判有差异 | 326 | 2 | 0 | 3 |
| 均存疑 | 8 | 0 | 0 | 0 |
| 异判 | 175 | 0 | 0 | 3 |

此外还保留对照题的独立结果。把 35 道题的公式改成已有反例的式子，仍给原来的回译，35 道两次均判有差异。这批改式未计入上表。一次评阅可以辨认出量词或否定的位置，也可能漏掉中文和公式共同省略的原典条件。两次判读使用同一模型和相同释义，原典上的解释应按所引版本和语境另行判断。

## 仍有疑点或又改了文字的记录

以下按题面保留两份理由。后续修改另列。

**[1262](notes/entries/06-GPR.md#1262)**

~~~text
∀(A : 𝒰) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∃(rule : Option(A) → A → Prop) . (∀(f : Option(A)) (b : A) . rule(f, b) ↔ f = some(b)) ∧ Resolves(h, rule(hands(h))) ∧ ¬Resolves(k, rule(hands(k))) ∧ ¬Expresses(hands, λ(v : Holding(A)) . Resolves(v, rule(hands(v)))))
~~~

所读回译　物原在卖方手中，买卖双方不同，转让说定却尚未交付。把物恰判给持有者的规则起初判对，转让后判错。于是不能造出只凭谁持有物就总能判定这条规则是否判对的办法。

Z05-071　一致　契约转移权属却保留原持有人。两态的持有记录相同，按持有人判归属的正误相反，故该记录不能总判正误。

Z08-094　有差异　中文说卖方持有且转让说定。按定义，合意之外还须卖方原有权属且物可转让，否则仅凭持有不能保证起初判对。

现行回译　设物原归卖方所有，也由卖方持有。买卖双方不同，双方同意并已声明，标的可转让。现依约把所有权转给买方，仍由卖方持有。存在一条规则，只把物判给实际持有它的人。这条规则起初判对，转让后判错，单凭持有记录不能总是判出这条规则是否判对。

**[1371](notes/entries/06-GPR.md#1371)**

~~~text
∀(A : 𝒰) (inst : DecidableEq(A)) (h, k : Holding(A)) (d : Pact(A)) . Transfer(h, d, k) ⟶ hands(h) = some(seller(d)) ⟶ seller(d) ≠ buyer(d) ⟶ (∃(vote : A → Option(A)) (rank : A → ℕ) . (∀(a : A) . vote(a) = some(seller(d))) ∧ rank(buyer(d)) < rank(seller(d)) ∧ ¬(∃(rule : Option(A) → (A → Option(A)) → (A → ℕ) → A → Prop) . Resolves(h, rule(hands(h), vote, rank)) ∧ Resolves(k, rule(hands(k), vote, rank))))
~~~

所读回译　对一项有效转让，若原由卖方持物且买卖双方相异，就能安排意见和强弱，使人人主张财物归卖方，卖方比买方强，而仅据持有、各人意见和强弱作判断的规则没有一种能在说定前后都判对。

Z02-088　一致　给定卖方持物且双方相异的转让，共用一致拥护卖方的意见与卖方较强的排序，排除同一规则前后都判对。

Z10-090　有差异　公式给定 DecidableEq(A)，可判定域内任意两人是否相同。中文只给出买卖双方相异，遗漏了这项一般条件。

现行回译　设能判定任意两位当事人是否为同一人。对一项有效转让，若原由卖方持物且买卖双方相异，就能安排意见和强弱，使人人主张财物归卖方，卖方比买方强，而仅据持有、各人意见和强弱作判断的规则没有一种能在说定前后都判对。

**[3275](notes/entries/11-Carnap.md#3275)**

~~~text
∀(E : 𝒰) (m : Threshold) (c : Census(E)) (r : Rel(E)) . IsSymmetric(r) ⟶ (∀(dim : ClassOf(Quality(m, c, r)) → Quality(m, c, r) → ℕ) (v : Quality(m, c, r)) . (∀(a, q : Quality(m, c, r)) . dim(Sense(a), q) = 5 ⟶ Sense(a, q)) ⟶ (∀(q : Quality(m, c, r)) . Sense(v, q) ⟶ dim(Sense(v), q) = 5) ⟶ (∀(a, q : Quality(m, c, r)) . dim(Sense(a), q) = 5 ⟶ Sense(v, a)) ⟶ Visual(dim) = Sense(v) ∧ (∀(p : ClassOf(Quality(m, c, r)) → Prop) . p(Visual(dim)) ↔ p(Sense(v))))
~~~

所读回译　设相似关系对称。任取质 a、q，若以 a 为起点的感觉类在 q 处测得五维，则 q 属于该类，且 a 属于以 v 为起点的指定视觉类。若该视觉类在每个成员处都为五维，按点选出的视觉域就等于该类，两者在任一关于类的谓词中可以互换。

Z02-006　有差异　中文在设定对称性后即断言五维就有两项归属。公式把这两项归属规则也当作前提，才推出视觉域等同与互换。

Z12-090　一致　五维时 q 属原类、a 属指定类是两项合写的前提，再加指定类内处处五维，结论同时断言类相等和谓词互换。

现行回译　设相似关系对称。任取维数函数和质 v，指定从 v 出发的感觉类作视觉类。再作三项假定。凡质 a 的感觉类在 q 处测得五维，q 都属于 a 的感觉类。指定视觉类在其每个成员处都为五维。只要 a 的感觉类在某个 q 处测得五维，a 就属于指定视觉类。在这些条件下，按点选出的视觉域等于指定视觉类，二者在任何关于类的谓词中都可以互换。

**[4289](notes/entries/15-Weatherson.md#4289)**

~~~text
∀(two : 𝔹) (k, h, y, t : ℤ) . 0 < k ⟶ 0 ≤ h ⟶ y ≤ h ⟶ 8 · h < 9 · t ⟶ plusA(two, k, y − t) < t · (4 · k) ∧ −t · (4 · k) < plusA(two, k, −y − −t)
~~~

所读回译　在单、双噪声两种算法中，设 k\>0，对方实际偏移 y≤h 且 h 非负。信号满足 9t\>8h 时，取兔严格较佳。把 y、t 同时反号后，猎鹿严格较佳。

Z05-011　一致　按回译中兔、鹿的收益记法，8h\<9t 时 4kt 严格大于 plusA 的值，y、t 同时反号后这两个量的大小关系反转。

Z09-060　存疑　可核实两种算法下同时反号会翻转严格不等式，但所给 plusA 定义未指明哪一侧较大对应取兔或猎鹿。

现行回译　单、双噪声均取整数 k、h、y、t，设 k\>0、h≥0、y≤h、9t\>8h。取兔的超额 t·(4k) 严格大于猎鹿的超额 plusA(two,k,y−t)。将 y 和 t 同时反号，取兔的超额 (−t)·(4k) 就严格小于猎鹿的超额 plusA(two,k,−y−(−t))。

**[4299](notes/entries/15-Weatherson.md#4299)**

~~~text
(∀(a, e : 𝔹) . screened(15, a, e) ↔ a = true ∧ e = true) ∧ betReturn(15, true, false) = −6 ∧ betReturn(15, true, false) < betReturn(15, false, false) ∧ screened(19, true, true) ∧ screened(19, false, false)
~~~

所读回译　输 15 时，按总分筛选恰好只有接受并纳入这一格通过。确定排除 p 时下注的收益按十分之一单位计为 −6，即 −0.6，严格低于拒赌。输 19 时，接受并纳入、拒赌并排除都通过。

Z06-081　有差异　中文只提总分筛选，输15时接受并排除也过总分关。公式还要求固定对方选择时各自最优，故排除此格。

Z07-016　一致　输 15 时的筛选是双条件，排除后接受得 −6 而拒绝得零。输 19 时仅列出两格通过。

现行回译　每一格要通过筛选，双方的选择都须在固定对方选择时最优，各自在对方两种选择下所得分数的合计也须不低于改选后的合计。输 15 时，恰好只有接受并纳入 p 这一格通过。固定排除 p 时，接受赌注的收益按十分之一单位计为 −6，即 −0.6，严格低于拒赌。输 19 时，接受并纳入、拒赌并排除都通过。

**[4302](notes/entries/15-Weatherson.md#4302)**

~~~text
∀(k, h, a, b : ℤ) . 0 < k ⟶ h ≤ 9 · k ⟶ b ≤ h ⟶ 8 · h ≤ 9 · a ⟶ a < b ⟶ (∀(y : ℤ) . −h ≤ y ⟶ y ≤ h ⟶ 0 < gain(false, k, y, a, b) ∧ 0 < gain(false, k, y, −a, −b)) ∧ (∀(y : ℤ) . −a ≤ y ⟶ y ≤ a ⟶ matchArea(k, a − y) < matchArea(k, b − y) ∧ matchArea(k, a + y) < matchArea(k, b + y))
~~~

所读回译　取 k\>0、a\<b≤h≤9k 且 8h≤9a。对方偏移 y 位于 −h 到 h 之间时，人的切换点由 b 改到 a 和由 −b 改到 −a 都严格获益。若 y 位于 −a 到 a 之间，则配合差额的累积面积在 a−y 处小于 b−y 处，在 a+y 处也小于 b+y 处。两个区间都含端点。

Z04-095　有差异　两次增益都固定取单噪声 false，中文未交代这一限制。取 k=1、h=b=9、a=y=8，两种模型的正向增益分别为300和284。

Z11-064　一致　两个增益在闭区间 \[−h,h\] 检验，面积比较换成 \[−a,a\]，减 y、加 y 两式都是 a 侧严格较小。

现行回译　在只有一方信号带噪声的模型中，取整数 k、h、a、b，令 k\>0、a\<b≤h≤9k 且 8h≤9a。对方偏移 y 位于 −h 到 h 之间时，人的切换点由 b 改到 a 和由 −b 改到 −a 都严格获益。若 y 位于 −a 到 a 之间，则配合差额的累积面积在 a−y 处小于 b−y 处，在 a+y 处也小于 b+y 处。偏移取整数，两个区间都含端点。

**[Read.Frege.cato](systems/parallel/Frege.md#cato)**

~~~text
∃ S : Nat → Nat → Prop, S 0 0 ∧ (∃ a, S a 0 ∧ ¬ S 0 a ∧ ¬ S a a) ∧ ∃ b, S 0 b ∧ ¬ S b 0 ∧ ¬ S b b
~~~

所读回译　某个二元关系在原来两处都填零时成立。还有两个试值，各使一种单换成立、另一种单换和同换失败。

T03-019　一致　关系在 (0,0) 处成立。用 a 只换首位成功，用 b 只换末位成功，反向单换及各自同换均失败。

T11-096　一致　在零零成立之外，一试值只换首位成功，另一只换末位成功。两者各自同换两位都失败。

现行回译　存在一个二元关系 S，使 S(0,0) 成立。另有一个试值只在单换第一处时使关系成立，还有一个只在单换第二处时使它成立。

**[Read.Frege.divided](systems/parallel/Frege.md#divided)**

~~~text
(∃ f : Fin 24 → Fin 1, ∀ z, ∃ j, f j = z) ∧ ¬(∃ g : Fin 24 → Fin 1, ∀ i j, g i = g j → i = j)
~~~

所读回译　从二十四个卷号到一个诗号有覆盖全部诗号的对应，找不到将不同卷号都保留为不同诗号的对应。

T02-068　一致　每个诗号都可有卷号对应，故能满射。不同卷号必落在同一个诗号上，故不能单射。

T10-001　一致　前项要求唯一的诗号有卷号对应，后项否认能把二十四个卷号彼此区分地映入这个单元素集。

现行回译　把二十四个歌号都配给同一诗号，能覆盖诗号，却无从使不同歌号仍配到不同诗号。

**[Read.Frege.roots](systems/parallel/Frege.md#roots)**

~~~text
(∃ n : Int, n * n = 4) ∧ ¬ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

所读回译　整数域里四的平方根概念有实例，任何一个实例都不能排尽其他实例。

T03-082　一致　第一项保证有整数根，第二项否定有某个根等于其余所有根，合起来正是有实例而无唯一实例。

T11-024　一致　整数平方等于四有解，正二和负二使任何一个候选都无法成为唯一解。

现行回译　在整数中二和负二都是四的平方根，因而有根且根不唯一。

**[Read.Hegel.paint](systems/parallel/Hegel.md#paint)**

~~~text
wall true false = Hue.blue ∧ wall false true = Hue.yellow ∧ wall true true = Hue.green ∧ (∀ read : Bool → Hue, (∃ b y, read b ≠ wall b y) ∧ (∃ b y, read y ≠ wall b y))
~~~

所读回译　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只问有无一层的读色规则，就蓝层或就黄层使用，各会有失误的场合。

T05-038　一致　单蓝、单黄、叠色三格吻合，任取单输入规则，读蓝层与读黄层分别都能找到误判。

T11-095　一致　单蓝、单黄和叠色取值分别为蓝、黄、绿。只读蓝层或只读黄层都各有反例，两次反例可不同。

现行回译　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只据有无蓝漆判色的规则都有失误之处，只据有无黄漆也一样。

**[Read.Husserl.beyond](systems/parallel/Husserl.md#beyond)**

~~~text
∀ n : Nat, ∃ f g : Nat → Bool, (∀ j, j < n → f j = true ∧ g j = true) ∧ (∀ j, f j = true) ∧ g n = false
~~~

所读回译　给定任意有限长度，有两份列举在这以前处处都肯定。一份始终肯定，另一份到下一个位置就否定。

T03-007　一致　前 n 个位置两列同真。第一列始终为真，第二列在编号 n 处为假，随后取值未作规定。

T08-054　一致　两份列举在小于 n 的位置同为肯定。第一份始终肯定，第二份在编号 n 处否定，后续取值未定。

现行回译　只记一项特征有无。无论给定多长的有限开头，都有两列在这段开头处处肯定。一列始终肯定，另一列紧接着就否定。

**[Read.Husserl.carry](systems/parallel/Husserl.md#carry)**

~~~text
∀ l : List Nat, digits l → digits (addOne l) ∧ numeral (addOne l) = numeral l + 1
~~~

所读回译　对由合法十进数字组成的任意有限串，以低位在先写下。按逢九置零向高位进一的规则变换，所得仍是一串合法数字，所表示的数恰好增加一。

T04-046　一致　数值递归把首位当个位，遇九置零并递归进位。结论同时保证新串各位合法及数值恰增加一。

T09-029　一致　数值定义把表头作个位，遇九置零后向表尾递归。结论同时保证各位仍合法和全串数值加一。

现行回译　把任意有限串合法的十进制数字从低位写起。给它加一，逢九置零进位，结果仍是合法数字串，所表示的数恰好增加一。

**[Read.Husserl.colour](systems/parallel/Husserl.md#colour)**

~~~text
∀ t : Bool, appears (!t) false = appears t true ∧ appears (!t) false ≠ appears t false ∧ ¬(∀ x y a b, appears x a = appears y b → x = y)
~~~

所读回译　在这套简化对应中，换物的状态和换一个感官条件会给出同样的显现。保持另一感官条件不动，两种物态又可有别。跨条件的相同读数不足以认定物态相同。

T04-019　一致　异或使只换物态与只换感官得到相同读数，固定感官再换物态则读数不同，故跨条件读数不能唯一确定物态。

T09-019　一致　异或中只翻转物态与只翻转感官条件读数相同，固定条件时两物态读数不同，跨条件无法由读数认定物态。

现行回译　在一次读数里，物的状态变动和感官条件变动能有同样的结果。让另一种查验条件保持不变，就能分辨两种物态。

**[Read.Husserl.correction](systems/parallel/Husserl.md#correction)**

~~~text
∀ {I A : Type} [DecidableEq I] (s : I → A) (i k : I) (a : A), a ≠ s i → k ≠ i → (∀ j, amend s i a j ≠ s j ↔ j = i) ∧ amend s i a k = s k ∧ amend (amend s i a) i (s i) = s
~~~

所读回译　改换一个位置原有的预期，且新旧不同。只在该处预期被改写，另一个位置仍旧。若另存旧值，还可把原表恢复出来。

T02-026　一致　新旧值不同使改动位置恰为 i，异位 k 的值不变，把旧值写回 i 就恢复整个函数。

T12-044　一致　新旧值有别使改变恰发生在指定位置，另一个位置取值不动。在原位置写回旧值就恢复整张表。

现行回译　把一处预期换成不同的值，改动恰在这一处，别处保持。若有原值，再写回去就能复原这张表。

**[Read.Husserl.cover](systems/parallel/Husserl.md#cover)**

~~~text
∀ {I D : Type} (p : I → Option D) (x : I → D), confirms p x → ∀ i y, p i = none → y ≠ x i → ∀ [DecidableEq I], confirms p (amend x i y) ∧ x ≠ amend x i y ∧ (∀ a b : I → D, confirms (fun j => some (a j)) b → ∀ j, a j = b j)
~~~

所读回译　一个未提出要求的位置若可换值，改变那里仍满足全部原要求，所给的两份内容却不同。若每一位置都有指定值且全都满足，就有逐点相同的保证。

T04-023　一致　原内容已满足要求，改动未指定处且换成异值，仍满足要求而内容有别。每处都指定时则逐点相同。

T09-066　一致　未指定处改成异值不影响已有要求，却使函数不同。最后一项另说明处处指定时，满足要求就逐点等于指定函数。

现行回译　一张完整记录满足原先各项要求。若有一处原未作要求，改填另一值，所得记录仍满足所有要求。若每处都已指定，则满足要求的记录与原指定逐项相等。

**[Read.Husserl.doll](systems/parallel/Husserl.md#doll)**

~~~text
stairs.lady = exposed.lady ∧ stairs.posited ≠ exposed.posited ∧ exposed.model = true ∧ exposed.depicts = false ∧ ¬(∃ f : Bool → Bool, ∀ x, (x = stairs ∨ x = exposed) → f x.lady = x.posited)
~~~

所读回译　两次可保留女士形象，对她在此的确信却不同。后一次认出人偶且不按某人的肖像使用。只凭女士形象在不在，无法重建两次的确信。

T01-029　一致　两次女士形象相同而确信相反，后次人偶为真、肖像为假，所以形象一项不能决定确信。

T10-044　一致　两次都有女士形象而确信不同，后一次认作人偶且未用于描绘他人。同一形象值无法经单一函数给出两种确信。

现行回译　前后都显现一位女士，确信眼前有真人这一项却改变了。后一刻已经认出人偶，也没有把它当成某人的画像。只记女士是否显现，就读不出前后不同的确信。

**[Read.Husserl.doubt](systems/parallel/Husserl.md#doubt)**

~~~text
∀ {D : Type} (p : D → Prop) (a b : D), p a → p b → a ≠ b → ∃ f g : Field D, f.possible = p ∧ g.possible = p ∧ (¬∃ i, f.urged i) ∧ ¬contends f ∧ contends g
~~~

所读回译　只要候选中至少有两个不同者，就能造出候选全同的两个状态。一处没有单项突出主张自己，两项也不争持。另一处有两项相争。

T02-044　一致　两个状态的候选都等于 p。前者无突出者且无争持，后者有两个相异的突出者同时争持。

T07-031　一致　两个状态的候选都固定为 p。第一处没有被突出的一项，第二处则存在两个不同且都被突出的候选。

现行回译　给定一个至少有两项的候选范围。可以让其中没有一项得到特别支持，也可以让两项各获支持。两份记录所容许的候选相同，争持的情形有别。

**[Read.Husserl.elapsed](systems/parallel/Husserl.md#elapsed)**

~~~text
∀ i w : Nat, 0 < w → ¬ still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

所读回译　取一段任意正长度的保留区间。刚出现的一项尚不算过去，下一刻留在区间，期后离开。可以另有一种回忆只对过去发生，下一刻没有回忆这一项，待区间过了却能再想起。

T05-031　一致　保留从出现之后算至区间末端，另取的回忆关系只向过去，下一刻与期后的两个取值相反。

T11-008　一致　保留区间左开右闭，出现时不在内，下一刻在内。另设的回忆关系只及过去，可先无而期后有。

现行回译　给保留区间取任意一个正整数长度。刚出现的一项在下一刻算作刚逝，区间过后退出。还可以另设一种回忆，所忆总在过去，下一刻尚未回忆这一项，等区间过后才又想起它。

**[Read.Husserl.engraving](systems/parallel/Husserl.md#engraving)**

~~~text
∀ {X : Type} (a : X) (k : Nat), (∀ p : Bool, suspend (some p) = some none ∧ (suspend (some p)).bind suspend = none) ∧ depth (nest a k) = k ∧ nest a (k+1) ≠ nest a k
~~~

所读回译　给定一次肯定或否定立场，可中性化，所得状态无立场再供同一操作。对同一材料逐层想象，第 k 层深度为 k，再加一层结构有变。

T03-079　一致　中性化先成功给出空立场，再次操作无结果。另对同一材料，嵌套深度等于层数，相邻层构造不同。

T11-017　一致　肯定和否定经一次中性化都无立场可再处理。想象的深度等于层数，相邻两层结构不同。

现行回译　给定一次肯定或否定的立场，中性化以后已无原立场可供再次操作。把同一材料逐层放进想象，第 k 层深度为 k，再加一层结构就改变。

**[Read.Husserl.finitude](systems/parallel/Husserl.md#finitude)**

~~~text
(∀ n, ∃ b, retrace b n) ∧ ¬(∃ b, ∀ n, retrace b n) ∧ (∀ a b, ∃ n, ¬retrace (a+b) n)
~~~

所读回译　每一给定的有限长度都有足够大的有限容量。没有一个固定有限容量足以包揽一切长度。任取两个有限容量相加，仍有超出的长度。

T02-087　一致　每个长度可单独配足容量，却没有统一容量适合全部长度，任意两容量之和也仍可被某个长度超过。

T10-010　一致　每个长度可单配容量，量词互换后的统一容量被否定。两容量相加仍可取比和大一的长度。

现行回译　每一条给定的有限链都有足够大的有限容量可供重作。先固定一份容量，总有一条更长的链。任取两份有限容量相加，仍有超出的长度。

**[Read.Husserl.genus](systems/parallel/Husserl.md#genus)**

~~~text
hue .red ∧ form .triangle ∧ ¬(∃ p : Kind → Prop, p .red ∧ p .triangle ∧ ((∀ x, p x → hue x) ∨ (∀ x, p x → form x))) ∧ (∃ q : Kind → Prop, ∀ x, q x)
~~~

所读回译　红落在颜色项，三角形落在形状项。只收颜色或只收形状的条件无法兼收二者。形式上全收的条件却写得出来。

T06-059　一致　红和三角形分属颜色与形状。限制在其中任一类就不能兼收二者，同时仍存在包含所有项的条件。

T12-093　一致　红与三角形分属颜色和形状。给同一谓词整体加上任一种类限制都无法兼收两者，另取恒真谓词则可全收。

现行回译　红属于颜色，三角形属于形状。只容颜色或只容形状的条件不能兼收两者。在统一的变量范围里却能写出对每一项都成立的条件。

**[Read.Husserl.horizon](systems/parallel/Husserl.md#horizon)**

~~~text
∃ c p : Bool → Prop, (∀ i, c i) ∧ (∃ i, p i) ∧ (∃ j, ¬p j) ∧ ¬(∀ q : Bool → Prop, (∃ i, c i ∧ q i) → ∀ i, q i)
~~~

所读回译　有两种描述可同保一项核心判断，却在一件过去的事上分开。不能把同这一核心相容的每一项内容都推作两份描述共有。

T03-072　一致　核心判断在两份描述中都真，过去事项却一真一假。取该事项就能反驳凡与核心相容者都共有。

T09-009　一致　两个布尔位置都保留核心，过去事项有真有假。它在一处与核心同真，已足以反驳向两处推广的规则。

现行回译　两种叙述能保留共同的核心，却在一件往事上有所出入。与核心相容的内容中，有些只属于一份叙述。

**[Read.Husserl.intervals](systems/parallel/Husserl.md#intervals)**

~~~text
∀ k : Nat, (∀ i j, graduation k i = graduation k j ↔ i = j) ∧ (∀ i j, graduation k i < graduation k j ↔ i < j) ∧ (graduation k 1 - graduation k 0 = graduation k 2 - graduation k 1 ↔ k = 0)
~~~

所读回译　保留零点，把序号为正的刻线都向右移 k 个单位。重合和严格先后关系完全保留，头两段间距相等当且仅当 k 为零。

T05-094　一致　零点不动、正刻线同移使相等和次序双向保留，头两段分别长一加 k 与一，恰在 k 为零时相等。

T08-003　一致　刻度零不动，正序号加 k，前两段长分别为 1+k 和 1，故恰在 k 为零时相等，次序始终保持。

现行回译　保留零点，把序号为正的刻线都向右移 k 个单位。重合和严格先后关系仍旧，头两段间距相等当且仅当 k 为零。

**[Read.Husserl.letterI](systems/parallel/Husserl.md#letteri)**

~~~text
∀ {E W X : Type} (sign : E → W) (who : E → X) (i j : E), sign i = sign j → who i ≠ who j → ¬(∃ r : W → X, ∀ e, r (sign e) = who e) ∧ (∃ f : W → E → X, ∀ e, f (sign e) e = who e)
~~~

所读回译　若两个场合字样相同、说者不同，就没有只按字样识别每个场合说者的函数。把场合也作为输入，便有一个函数能逐次给出说者。

T06-054　一致　字样相同而说者不同使只取字样的函数无法逐次正确，加入场合后要求同一函数在每个场合都答对。

T08-071　一致　相同字样不能由同一个函数值给出两个不同说者。加上场合后，逐次取该场合的说者就可满足要求。

现行回译　两个场合的字样相同，写者有别，单从字样便无法逐次给出写者。加进写明作者的场合记录，就能逐次指明。

**[Read.Husserl.norm](systems/parallel/Husserl.md#norm)**

~~~text
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∃ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

所读回译　好例中有符合也有不符合某性质的，照好例必须全都具备来读，该性质既不必具备也不被禁止。若把范围缩到现实中的好例，可以把现实范围取空，使两项全称式一同成立。

T05-023　一致　好例中正反实例使两种必然性都失败。取空的现实范围正可见证末尾两个全称式同真。

T08-046　一致　两种好例分别排除全都具备和全都不具备。现实范围取空时，两项限制后的全称式都真。

现行回译　按一切好例都须具备来读「应当」，这项性质既不必具备，也可以具备。若再加一道限制，把所取的现实范围置空，要求具备和要求不具备的两个全称式就同时成立。

**[Read.Husserl.orientation](systems/parallel/Husserl.md#orientation)**

~~~text
∀ c d x k : Int, fromHere c c = 0 ∧ fromHere (c+k) (x+k) = fromHere c x ∧ (fromHere c x = fromHere d x ↔ c = d) ∧ (fromHere (c+k) x = fromHere c x ↔ k = 0)
~~~

所读回译　自身相对位置为零。中心与对象同移保持相对位置。对同一固定点，同轴读数相同恰须中心相同，单移中心保持读数恰须位移为零。

T04-043　一致　相对读数是对象位置减中心位置，故同点为零、同移不变。对象固定时读数相等恰需中心相同，单移量因此只能为零。

T09-085　一致　读数取对象减中心，自身为零，同移相消。固定对象后读数相等恰须中心相同，单移中心则恰须位移为零。

现行回译　自身相对位置为零。中心与对象同移，相对位置不变。在同一条轴上，同一固定点的两个读数相等恰好在两个中心重合时。单移中心而不改读数，位移只能是零。

**[Read.Husserl.other](systems/parallel/Husserl.md#other)**

~~~text
∀ {S X : Type} (M : S → S → Prop) (D C : S → X → Prop) (s : S) (b a : X), C s b → C s a → canPresent M D s b → (∀ t, M s t → ¬ D t a) → b ≠ a ∧ ¬ (∀ x, C s x → canPresent M D s x) ∧ ¬ (∀ x, C s x → ¬ canPresent M D s x)
~~~

所读回译　两项都随当前经验一同被意指。一项可以由本人换位亲见，另一项在任何这样的换位中都不能。两者有别，因而对全部共同意指的内容一律肯定或一律排除可亲见性，都不成立。

T03-092　一致　两项都被共同意指，b 可以由本人换位亲见，a 在每次允许的换位中都不可见，所以两者不同且两种全称判断皆假。

T09-005　一致　同一经验中，前项有可到达且能亲见的情形，后项在一切可达情形都不见，故两项有别且各驳倒一种全称说法。

现行回译　在同一出发点，两项都一同被意指。我能移到一个位置亲见其中一项，对另一项却没有这样的去处。因而两项有别，共同被意指的范围既有能由我亲见的，也有不能的。

**[Read.Husserl.piano](systems/parallel/Husserl.md#piano)**

~~~text
performs true false true = performs false true true ∧ performs true true false = false ∧ performs true true true = true ∧ ¬(∀ u v a b c d, performs u a b = performs v c d → u = v)
~~~

所读回译　按具备技巧、有意愿、当时条件允许三项合取，能而不愿同愿而不会均没有演奏。前两项都有仍可受阻。三项都给时才按例约演奏。仅由表现相同不能推出技巧相同。

T05-073　一致　演奏按三项合取，缺技巧或缺意愿时表现同为假，缺条件也失败，三项齐才成功，故表现相同未必技巧相同。

T11-051　一致　演奏须三项俱真。不愿、不会、当时受阻都会不演奏，前两种即给出表现相同而技巧不同的实例。

现行回译　另取一刻的演奏，假定有技巧、有意愿、条件允许三项齐备才奏响。会弹却不想弹、想弹却不会、两者都有而条件不许，三种情形都没有演奏。单凭这一次的表现，无法辨明技巧。

**[Read.Husserl.pole](systems/parallel/Husserl.md#pole)**

~~~text
∀ i : Nat, (side i true 0).1 = (side i false 1).1 ∧ (side i true 0).2.1 ≠ (side i false 1).2.1 ∧ (side i true 0).2.1 = (side i true 1).2.1 ∧ (side i true 0).2.2 ≠ (side i true 1).2.2 ∧ (side i true 0).1 ≠ (side (i+1) true 0).1
~~~

所读回译　例中可留同一对象记号改其规定，留同一规定改其给予方式，也可以同规定同方式配不同对象记号。

T04-093　一致　三元组依次比较对象、规定和给予方式。前两组各保留一项而改变另一项，最后一组只将对象编号加一。

T08-090　一致　三组比较依次固定对象改规定、固定规定改方式，再保持规定与方式而把对象编号从 i 改为 i+1。

现行回译　保留对象记号可以改变规定，保留对象和规定又可以改变给予方式。两项规定内容和给予方式相同的记录也可以标给两个对象。

**[Read.Husserl.qualities](systems/parallel/Husserl.md#qualities)**

~~~text
(∀ b n, track b (n+1) = advance (track b n)) ∧ (∀ n, (track true n).1 = (track false n).1 ∧ (track true n).2 ≠ (track false n).2) ∧ ¬(∃ f : (Nat → Bool) → Bool, ∀ u, f (fun n => (track u n).1) = (track u 0).2)
~~~

所读回译　两份记录按同一确定规则延续，每时形态相同、质项有别。给出全部形态记录也找不到一个对两案都能恢复起始质项的函数。

T05-011　一致　同一推进规则保持形态、翻转质项，两案形态全程相同而起始质项不同，故无统一恢复函数。

T07-078　一致　同一推进规则保留第一坐标、翻转第二坐标。两案始终形态相同而质项有别，故整条形态序列也不能识别起始质项。

现行回译　两份记录遵守同一条后继规则。每一刻形态相同、质项有别。只给出形态的全部记录，也没有一个函数能在两案中都找回最初的质项。

**[Read.Husserl.response](systems/parallel/Husserl.md#response)**

~~~text
answered (some .refuses) = true ∧ answered (some .counters) = true ∧ ¬(∀ a, answered a = true → a = some .accepts) ∧ ¬(∀ a, a ≠ some .accepts → answered a = false)
~~~

所读回译　拒绝和另提一案都算回应。有回应不足以推出赞同，未表赞同也未必没有回应。

T01-028　一致　拒绝和还价都属于有内容的回应，也都不等于接受，分别足以否定由回应推接受和由未接受推未回应。

T07-081　一致　拒绝和另提方案都是有回应而未赞同的实例，同时反驳有回应必赞同及不赞同便无回应。

现行回译　回绝和另提一案都有回答。于是，即使没有赞同，对方也可以已经给了答复。

**[Read.Husserl.shifting](systems/parallel/Husserl.md#shifting)**

~~~text
∀ w : Nat, (∀ t, ∃ i, ∀ n, t ≤ n → n ≤ t+w → attended w n i) ∧ (∀ i, attended w i i ∧ ∀ n, i < n → ¬attended w n i) ∧ ¬ (∃ i, ∀ n, attended w n i)
~~~

所读回译　第 n 次注意第 n 到第 n＋w 项。任取从 t 到 t＋w 的连续各次，都有一项贯穿其间。每项在与自己同号的那次受到注意，随后退出。没有一项始终受注意。

T02-022　一致　从 t 到 t＋w 的各次都关注第 t＋w 项。每项在同号那次仍在，之后退出，故无永久共同项。

T11-077　一致　每个长度为 w＋1 的连续时段可共取末项 t＋w。各项到同号时仍受注意，之后退出，所以无贯穿全程者。

现行回译　第 n 次注意第 n 到第 n＋w 项。从 t 到 t＋w 的连续各次，都有一项贯穿其间。每项在与自己同号的那次受到注意，随后退出。没有一项始终受注意。

**[Read.Husserl.species](systems/parallel/Husserl.md#species)**

~~~text
∀ {S C : Type} (J : S → C → Prop) (u v : S) (p : C), J u p → ¬J v p → ¬(∃ T : C → Prop, ∀ s q, J s q ↔ T q) ∧ ¬(J v p ∧ ¬J v p) ∧ u ≠ v
~~~

所读回译　同一项有一方承认而另一方不承认，就没有一张去掉判断者的承认记录能原样代表各方。第二方自己并未既承认又不承认。两方不同。

T05-019　一致　分歧针对同一项，排除统一记录，同时保留第二方自身无矛盾以及双方有别两项结论。

T10-040　一致　同一内容在两方记录中真假不同，去掉判断者就不能逐项复原。这也区分两方，并未使第二方自身记录矛盾。

现行回译　同一内容甲承认而乙没有承认，逐项保留两者的答案就得区别甲乙。乙的记录本身没有同时写下承认和不承认。

**[Read.Husserl.stance](systems/parallel/Husserl.md#stance)**

~~~text
∀ b p : Bool, ∀ n : Nat, holding b (some p :: List.replicate n none) = p ∧ holding b (some p :: (List.replicate n none ++ [some (!p)])) ≠ p
~~~

所读回译　一次表态后，不管经历多少个未再表态的位置，按此记法所持仍为那次判断。接上一次相反的判断，原判断便不再是最后所持。

T03-038　一致　holding 遇空位保留先前取值，任意多个空位都不改 p。末尾再表相反判断，所持改为 p 的反值。

T10-061　一致　新判断覆盖先前所持，随后任意多个空位都不改动它。末尾再添相反判断，最终所持便与第一次所判有别。

现行回译　作出一次判断，此后任意多步都没有就同一件事作新决定，所持仍是这次判断。若再接受相反的判断，所持便改变。

**[Read.Husserl.stream](systems/parallel/Husserl.md#stream)**

~~~text
∀ {A : Type} (z : A) (i j : Nat), recede (recede (z,0) i) j = recede (z,0) (i+j) ∧ (recede (z,0) (i+1)).1 = (recede (z,0) i).1 ∧ recede (z,0) (i+1) ≠ recede (z,0) i
~~~

所读回译　已后退 i 步再后退 j 步，同合计的步数相合。多一步保留所指音相，带着退移方式一起看已不同。

T03-015　一致　退移只给第二分量加步数，连退可相加。再退一步时音相不变，含步数的有序对已变。

T12-066　一致　退移只在有序对的第二项上累加步数，先后两次等于步数相加。再多一步第一项不变而整个有序对已变。

现行回译　后退 i 步再后退 j 步，与合计步数相合。再过一步，音相的标记仍旧，连同已退过的步数一并看，记录已有变化。

**[Read.Husserl.tolerance](systems/parallel/Husserl.md#tolerance)**

~~~text
(∀ k : Nat, 0 < k → ∃ i : Nat, ∀ j : Nat, i ≤ j → k < j+1) ∧ ¬(∃ i : Nat, ∀ k : Nat, 0 < k → k < i+1)
~~~

所读回译　令第 j 步误差为1/(j＋1)。对任何正整数 k，此误差终会小于 k 的倒数且此后保持。但没有一个固定步骤能一次低于所有正的这种界。

T02-090　一致　对每个正 k 可取起点使其后 j＋1 恒大于 k，取倒数即得误差界。后半否定同一步适合所有 k。

T12-080　一致　分母都为正，k 小于 j+1 就是误差小于 k 的倒数。起始步可依 k 而定，却没有一步能同时满足所有正整数界。

现行回译　取第 j 步误差为 1/(j＋1)。对任一正整数 k，误差终会小于 1/k，此后保持。可在任何一次指定的步骤上，都还找得到那次误差未达到的界。

**[Read.Husserl.touching](systems/parallel/Husserl.md#touching)**

~~~text
(∀ p, sites .left .glass p ↔ p = .left) ∧ (∀ p, sites .left .right p ↔ p = .left ∨ p = .right) ∧ (∀ p, sites .left .right p ↔ sites .right .left p)
~~~

所读回译　假定只有两手是此人的感觉部位。左手触玻璃，部位只有左手。两手相触，两处皆在内。交换触与被触的位置不改变这份名单。

T01-040　一致　感觉部位取触及两端中能感觉者，玻璃被排除，两手同触则都保留，交换两手不改变结果。

T10-096　一致　部位须参与接触又能感觉，玻璃被排除，左右手均可入列。两手交换次序不改变任一部位是否在列。

现行回译　只把两手列作有感觉的部位。左手触玻璃，部位只有左手。两手相触，两处都在内。互换触与被触的位置，仍是这两处。

**[Read.Marx.claims](systems/parallel/Marx.md#claims)**

~~~text
∀ g d : Nat, d < g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

所读回译　从同一正额中作相同且少于总额的扣除。剩余为 n，按二口和三口平均分的交叉乘积严格不等，也就没有一个相同的自然数份额可同时分尽两家所得。

T06-020　一致　同额扣除且扣额小于总额保证余额 n 为正，故三倍大于二倍，无法用同一自然数份额分别分尽。

T08-060　一致　扣除后 n 仍为正，三倍 n 严格大于二倍 n，因而同一自然数 r 无法同时满足两种分尽等式。

现行回译　两名劳动者交付同量劳动，各作同样的扣除，扣除额小于原额。所余同为正数 n，按二口和三口均分，交叉相乘有 3n 大于 2n，也找不到一个相同的整数份额能让两户都恰好分尽。

**[Read.Marx.costs](systems/parallel/Marx.md#costs)**

~~~text
∀ o n m p : Nat, p = m → (n + p = o + m ↔ n = o) ∧ (n + p < o + m ↔ n < o)
~~~

所读回译　给定总利润同总剩余价值相等，按两种成本口径算得的两种总额相等，恰好要求成本合计不变。后者成本较低也恰好使相应总额较低。

T06-087　一致　利润与剩余价值相等，比较两种总额时可消去同额加项，故总额相等与较低分别对应成本相等与较低。

T09-083　一致　利润与剩余价值相等时，可在两种总额中消去相等的加项。总额相等和严格较小分别与成本的同向比较等价。

现行回译　假定总利润等于总剩余价值，则生产价格合计等于价值合计，恰好要求按两种办法算出的成本合计相同。生产价格合计低于价值合计，也恰好要求用来算生产价格的成本合计更低。

**[Read.Marx.currency](systems/parallel/Marx.md#currency)**

~~~text
∀ m : Nat, (4*2 ≤ m ↔ 8 ≤ m) ∧ (4*2 ≤ 4*m ↔ 2 ≤ m) ∧ (2 ≤ m ∧ m < 8 → 4*2 ≤ 4*m ∧ ¬4*2 ≤ m)
~~~

所读回译　现金同时够用须至少八镑。若能全额周转四次，总支付能力达到八镑只须备足二镑。二至不足八镑时只有后一不等式成立。

T06-090　一致　同时支付四笔二镑要达到八镑，全额周转四次则二镑即可。含二而不含八的区间恰只通过周转条件。

T08-070　一致　同时支付与四次周转的门槛分别是八和二，故从二到不足八的范围只满足四倍现金足额这一式。

现行回译　同时付款须有八镑。让同一笔现金周转四次，备足两镑就能支付八镑。现金已有两镑却不到八镑时，只够后一种用法。

**[Read.Marx.eight](systems/parallel/Marx.md#eight)**

~~~text
2 + 6 = 8 ∧ 6 + 2 = 8 ∧ ¬∀ a b c d : Nat, a+b = 8 → c+d = 8 → a = c
~~~

所读回译　二加六与六加二都得八。两组的和都是八，不能保证各组的第一项相等。

T01-081　一致　二与六互换后同得八，第一加数却不同，正是一对推翻同和必同首项的例子。

T09-067　一致　两式交换加数仍都得八，第一项分别为二和六，正好给出两个和同为八而首项不同的见证。

现行回译　二加六与六加二都得八。两组分配的总数同为八，分给工资的第一项却可以不同。

**[Read.Marx.exchange](systems/parallel/Marx.md#exchange)**

~~~text
∀ c v m d w n : Nat, (bothMarkets c v m d w n ↔ v + m = d) ∧ (c+v+m)+(d+w+n) = (c+d)+((v+m)+(w+n)) ∧ bothMarkets 4000 1000 1000 2000 500 500 ∧ ¬ bothMarkets 4000 1000 1000 1900 600 500
~~~

所读回译　两类产品分项的供求都相等，恰好要求第一部类新增价值等于第二部类需补偿的不变部分。两边总数相等却无须这条件。原例分项都合，改动第二部类内部一百单位的构成，总数仍合，分项已不合。

T04-084　一致　分项同时平衡等价于第一部类新增价值等于第二部类不变资本。后者减一百并将另一项加一百，保持总额却破坏分项平衡。

T07-080　一致　两项市场等式都归结为 v 加 m 等于 d，总数等式则恒成立。把第二部类的一百从 d 移到 w 后仅分项失衡。

现行回译　两类产品各自供求相等，恰好要求第一部类的可变资本与剩余价值之和等于第二部类要补偿的不变资本。把两类合并，只比总数，等式总能成立。原例两类分开算也都相等，另把第二部类不变资本减一百、可变资本增一百，分项就不再相等。

**[Read.Marx.family](systems/parallel/Marx.md#family)**

~~~text
∀ w : Nat, 0 < w → ∃ v, w < v ∧ v < 4*w
~~~

所读回译　对正的原工资，存在一种全家合计工资，高于原工资又低于其四倍。每人各给一天，四天合计的每工作日平均数便低于原来。

T02-067　一致　合计工资 v 严格介于原工资与其四倍之间。将上界不等式两边同除以四，正得每工作日平均工资低于原工资。

T08-087　一致　合计 v 满足原工资小于 v 且 v 小于原工资四倍，后一个界正可改写为四个工作日的平均工资低于原工资。

现行回译　原工资取正数。存在一种全家的合计工资，比原来多，又不到原来的四倍。按每人各做一天算，平均每个工作日的工资就低于原来的日额。

**[Read.Marx.machine](systems/parallel/Marx.md#machine)**

~~~text
∀ p u k : Nat, (k < p + u ∧ ¬ k < p ↔ p ≤ k ∧ k < p + u) ∧ ((∃ b, b < p + u ∧ ¬ b < p) ↔ 0 < u) ∧ (0 < u → p < p + u ∧ ¬ p < p)
~~~

所读回译　用同一尺度记已付部分、未付部分和机器耗费。省总劳动而不省工资成本的范围，从已付部分起，到两部分之和以前。恰在未付部分为正时这个范围非空，机器费等于工资即为一例。

T01-100　一致　机器费下界含已付额，上界不含劳动总额。未付额为正时下界本身即可取，否则区间为空。

T10-029　一致　机器耗费不得低于已付额，又须严格低于总额。未付额为正恰使区间非空，取已付额就落在其中。

现行回译　用同一尺度记有酬劳动、无酬劳动和机器耗费。机器耗费至少等于有酬部分，又低于两部分之和时，用机器能省劳动，却省不了工资这笔开支。只要有无酬部分，就有这样的机价，等于工资的机价即为一例。反过来，有这样的机价就必有无酬部分。

**[Read.Marx.plots](systems/parallel/Marx.md#plots)**

~~~text
∀ {X V : Type} (v : X → V) (R : X → X → Prop), (∀ x y, R x y → v x = v y) → ∀ a b, v a ≠ v b → ¬ Chain R a b ∧ ∃ f : X → Nat, (∀ i j, f i = f j) ∧ ¬ Chain R a b
~~~

所读回译　每条联系都只在村内时，两个不同村的家庭之间没有任意有限长的这种联系链。所有家庭都可取同一利益标号，而这条链仍不存在。

T01-030　一致　沿有限链每一步都保持村号，跨村便没有这类链。另给全体相同利益号不影响原联系。

T09-015　一致　每步保留村别，有限链也保留村别。另给全体家庭同一自然数标号，仍不能连起异村两家。

现行回译　若每一条联系都只在同村各户之间，经过任意有限次传递也联系不到别村。即使另给所有家庭标上同一种利益，两个不同村的家庭仍无这样的联系链。

**[Read.Marx.remaining](systems/parallel/Marx.md#remaining)**

~~~text
∀ w : Nat, (30*w = 6*20 ↔ w = 4) ∧ (10*w = 2*20 ↔ w = 4) ∧ 10*16 = 8*20 ∧ 10*4 ≠ 8*20
~~~

所读回译　按全批单价代表六先令的恰为四磅，正占十分之二。十六磅才是十分之八，四磅不符。

T06-057　一致　全批三十先令对应二十磅，六先令和十分之二都唯一对应四磅，十分之八则对应十六磅并排除四磅。

T10-077　一致　以三十先令对应二十磅，六先令与总量的十分之二各自恰对应四磅。十分之八对应十六磅，四磅确实不符。

现行回译　照全批单价算，四磅恰好代表六先令，占全批十分之二。十六磅才是十分之八。

**[Read.Marx.senior](systems/parallel/Marx.md#senior)**

~~~text
∀ d : Nat, 23 ≤ d → (d-23 = 0 ↔ d = 23) ∧ 46-23 = 23 ∧ (52-23)*100 = 126*23 + 2 ∧ (42-23)*100 = 82*23 + 14 ∧ 52-23 < 2*(46-23) ∧ 0 < 42-23
~~~

所读回译　必要劳动固定二十三格。原日剩二十三格。延至五十二格，率为百分之一百二十六又二十三分之二，剩余劳动未加倍。缩为四十二格，率仍有百分之八十二又二十三分之十四。刚好二十三格才归零。

T02-050　一致　限于日长至少二十三格，归零恰在下限。两个百分率的余数分别为二与十四，延长后也未达原剩余的两倍。

T08-092　一致　日长至少二十三时，唯有等于二十三才无剩余。剩余二十九和十九乘百除以二十三，商余依次为 126 余 2、82 余 14。

现行回译　每格十五分钟，必要劳动固定二十三格。原工作日的剩余劳动为二十三格。延至五十二格，剩余劳动二十九格，剩余价值率为百分之一百二十六又二十三分之二。缩为四十二格，仍有十九格，率为百分之八十二又二十三分之十四。工作日只够二十三格时剩余劳动归零。

**[Read.Marx.shares](systems/parallel/Marx.md#shares)**

~~~text
∀ x y : Nat, x ≠ y → ∃ a b c d : Nat, a+b = 2*(x+y) ∧ c+d = a+b ∧ a = 2*x ∧ b = 2*y ∧ c = d ∧ a ≠ c
~~~

所读回译　两人时数不同，可取两份总额相同的分配表。第一张按工时各给两倍单位，第二张对分，第一人的所得会改变。

T01-026　一致　首份给两人各自时数的两倍，次份平分同一总额，各得两人时数之和，时数有别使第一人的份额改变。

T10-057　一致　第一份按各自工时的两倍分配，第二份总额相同且均分。两人工时不等保证第一人的两次所得有别。

现行回译　两人劳动时数不同，可列两份总额相同的分配表。一份给每个人相当于其工时两倍的单位，另一份让两人均分，两表中第一人的所得有差别。

**[Read.Marx.timber](systems/parallel/Marx.md#timber)**

~~~text
¬ ∃ f : Bool → Prop, ∀ x, f (detached x) ↔ takesProperty x
~~~

所读回译　按论辩中给定的分类，若只看木头在行为之前是否已经脱离树，就没有一条规则能逐案还原取走它是否侵害所有权的判断。

T04-070　一致　砍下的和自然掉落的木头都已脱离树，取走二者的判断却相反，因此只以脱离与否为输入无法逐案判准。

T09-039　一致　砍下与自行掉落的木头都已脱离树，侵害所有权的分类却相反，故仅以脱离与否为输入无法逐案还原。

现行回译　按马克思对三种行为所作的判断，只查拾取以前木头是否已离树，无法逐案辨出取走它是否侵害所有权。

**[Read.Marx.transport](systems/parallel/Marx.md#transport)**

~~~text
∀ {E : Type} (travel deal : E → Prop), (∃ x, deal x ∧ ¬travel x) → (∃ x, travel x ∧ ¬deal x) → ¬(∀ x, deal x → travel x) ∧ ¬(∀ x, travel x → deal x)
~~~

所读回译　给定成交而未移位、移位而未成交的两个事例，两种全称蕴涵分别失败。

T03-008　一致　成交而未移位否定成交必移位，移位而未成交否定移位必成交，两个反例各有对应。

T10-037　一致　成交却未移位直接反驳成交必移位，移位却未成交反驳移位必成交，两条全称断言分别被否定。

现行回译　若有成交却未移位的货物，也有移位却未成交的货物，就既不能从成交推定货物已经运送，也不能从运送推定已经成交。

**[Read.Marx.yarn](systems/parallel/Marx.md#yarn)**

~~~text
∀ n : Int, 15*n-(12*n+3) = 3*(n-1) ∧ (15*n > 12*n+3 ↔ 1 < n) ∧ 15*1 = 12*1+3 ∧ 15*2 = 12*2+3+3
~~~

所读回译　按批数乘十五，扣每批十二和整日一次的三，差为批数减一的三倍。超过一批才有正差。一批恰偿支出，两批多三。

T01-089　一致　固定的三只扣一次，差等于批数减一之后再乘三，超过一批才为正。一批正好抵偿，两批剩三。

T10-095　一致　收入扣除两类支出，差额为批数减一后再乘三。差额为正恰在批数大于一，一批和两批分别得到零和三。

现行回译　每批十五先令，扣去每批的十二和整日只付一次的三，余额等于批数减一再乘三。超过一批才有正余额。一批恰好补回预付，两批多出三先令。

**[Recheck.ExtensionSigns.threeReadings](notes/companion/ExtensionSigns.md#s9)**

~~~text
∀ {X : Type} (v : Recheck.ExtensionSigns.Word → X → Prop), (∀ (x : X), v Recheck.ExtensionSigns.Word.human x ↔ v Recheck.ExtensionSigns.Word.rationalAnimal x) → (∀ (x : X), v Recheck.ExtensionSigns.Word.human x ↔ v Recheck.ExtensionSigns.Word.featherlessBiped x) → ∀ (p : Recheck.ExtensionSigns.Sentence X Recheck.ExtensionSigns.Mark), (Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.rationalAnimal) p)) ∧ (Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) p))
~~~

所读回译　假定「人」逐项与「有理性的动物」等值，也逐项与「无羽的两足动物」等值。对每个只用 me 作基本记号的句子，第一种译文与第二种同真，也与第三种同真。

题面符号　∀ {X : Type} (v : Recheck.ExtensionSigns.Word → X → Prop), (∀ (x : X), Iff (v Recheck.ExtensionSigns.Word.human x) (v Recheck.ExtensionSigns.Word.rationalAnimal x)) → (∀ (x : X), Iff (v Recheck.ExtensionSigns.Word.human x) (v Recheck.ExtensionSigns.Word.featherlessBiped x)) → ∀ (p : Recheck.ExtensionSigns.Sentence X Recheck.ExtensionSigns.Mark), And (Iff (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p)) (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.rationalAnimal) p))) (Iff (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p)) (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) p)))

Z04-087　有差异　两个双条件允许三译全假，中文「同真」通常指都真。例如取非空对象域而三词外延均空，肯定成员句的三译就都假。

Z09-042　一致　Mark 仅有 me。两组逐项等值假设分别保证「人」的译文与另两种译文真值相同，同假也符合等价式。

现行回译　任给词项解释，假定「人」逐项与「有理性的动物」等值，也逐项与「无羽的两足动物」等值。对每个只用 me 作基本记号的句子，按「人」翻译的句子与分别按另两个词翻译的句子真值相同。

**[Recheck.Functions.shrink](notes/companion/Functions.md#s9)**

~~~text
∀ {A : Type u_1}, (∀ (F G white : A → Prop), (∀ (x : A), F x → G x) → Recheck.Functions.Must G white → Recheck.Functions.Must F white) ∧ ∃ (F : Bool → Prop), ∃ (G : Bool → Prop), ∃ (white : Bool → Prop), (∀ (x : Bool), F x → G x) ∧ (∃ (x : Bool), F x) ∧ Recheck.Functions.May G white ∧ Recheck.Functions.Cannot F white
~~~

所读回译　若 F 包含在 G 中，则在 G 中必为白，在 F 中也必为白。又可在两个布尔对象上取 F、G 和白色条件，使 F 包含在 G 中且 F 非空，在 G 中可能取到白球，在 F 中却不可能取到白球。

题面符号　∀ {A : Type u\_1}, And (∀ (F G white : A → Prop), (∀ (x : A), F x → G x) → @Recheck.Functions.Must A G white → @Recheck.Functions.Must A F white) (@Exists (Bool → Prop) fun (F : Bool → Prop) =\> @Exists (Bool → Prop) fun (G : Bool → Prop) =\> @Exists (Bool → Prop) fun (white : Bool → Prop) =\> And (∀ (x : Bool), F x → G x) (And (@Exists Bool fun (x : Bool) =\> F x) (And (@Recheck.Functions.May Bool G white) (@Recheck.Functions.Cannot Bool F white))))

Z02-074　有差异　中文从包含关系推出 G、F 都必白。公式还须假设 G 必白才推出 F 必白。后半的布尔例子相符。

Z07-058　有差异　中文将 G 中必白放在“则”后，与 F 中必白并列。公式把 G 中必白列为另一前提，仅凭包含关系推不出它。

现行回译　若 F 包含在 G 中，且在 G 中必为白，则在 F 中也必为白。又可在两个布尔对象上取 F、G 和白色条件，使 F 包含在 G 中且 F 非空，在 G 中可能取到白球，在 F 中却不可能取到白球。

**[Recheck.Hartogs.single](notes/companion/Hartogs.md#s7)**

~~~text
∀ {A B : Type u_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y b : B}, Recheck.Hartogs.EM → D.dom y → D.dom b → Recheck.Hartogs.Twin C x D y → Recheck.Hartogs.Twin C x D b → y = b
~~~

所读回译　假定排中律。若 y、b 均在良序代表 D 的域内，且两者在 D 中都与 C 中的 x 同位，则 y 等于 b。

题面符号　∀ {A B : Type u\_1} {C : Recheck.Hartogs.W A} {D : Recheck.Hartogs.W B} {x : A} {y b : B}, Recheck.Hartogs.EM → @Recheck.Hartogs.W.dom B D y → @Recheck.Hartogs.W.dom B D b → @Recheck.Hartogs.Twin A B C x D y → @Recheck.Hartogs.Twin A B C x D b → @Eq B y b

Z03-078　有差异　中文“C 中的 x”预设 x 在 C 域内，公式只要求 y、b 在 D 域内。C 域外无前项的 x 也可与 D 的首项同位。

Z07-089　有差异　“C 中的 x”限定了 x 的归属。公式只要求 y、b 在 D 的域内，Twin 比较前项，即使 C 的域为空也可成立。

现行回译　假定排中律。若 y、b 都在良序代表 D 的域内，相对于 C、D，x 与 y 同位，x 也与 b 同位，则 y 等于 b。

## 更换命题的记录

见[修订对照表](REVISIONS.md)。旧公式、旧回译与评语保存在原题本中。

## 本轮题本之外的新增证明

* [Recheck.AristotleStudy.Drama.consistent](notes/companion/Aristotle.md#s4)
* [Recheck.AristotleStudy.Drama.knowledgeAlone](notes/companion/Aristotle.md#s7)
* [Recheck.AristotleStudy.Drama.omission](notes/companion/Aristotle.md#s6)
* [Recheck.AristotleStudy.Drama.preserves](notes/companion/Aristotle.md#s9)
* [Recheck.AristotleStudy.Drama.recover](notes/companion/Aristotle.md#s8)
* [Recheck.AristotleStudy.Drama.switches](notes/companion/Aristotle.md#s5)
* [Recheck.WdL.constantAtDoubleRoot](notes/companion/WdL.md#s48)
* [Recheck.WdL.constantExample](notes/companion/WdL.md#s49)
