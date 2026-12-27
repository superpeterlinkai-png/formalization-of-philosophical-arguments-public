# 改过的句子重新读过以后

[核对方法](SEMANTICS.md) · [编号命题](RETAINED_REVIEW.md) · [分章与逐项对读](REPEATED_REVIEW.md) · [校读证明](COMPANION_REVIEW.md) · [本轮题本与评语](data/followup_review.json) · [复算及重建题本](tools/followup_review.py)

以下记录的是同一模型分两次读公式和中文的结果。两次都判相符，只说明评阅者同意那份回译。例如[维勒曼篇改写的命题](REVISIONS.md)曾有回译准确复述了公式，公式的条件却偏离了原书。这里保留旧题本上的判断。复核原书、公式和 Lean 须另查每项依据。

## 同一条目只计一次

表中每项取截至本轮最后一份有两次判读的题面。原有编号的 4,737 条，中国哲学三章的 157 条，十七篇的 548 条对读，校记中的 1,211 条证明，正文检验和莱布尼茨附证的 39 条，均按不同的命题编号或声明计数。一处材料可引出多项证明，不能用这个分母数原典段落。

合计 6,692 项，6,683 项两次都判中文和公式相符（99.87%）。有 9 项至少一次判有差异或存疑。之后另有 36 项的中文或符号说明发生过变化，其中 26 个位置已更换命题。8 项新增证明未收入这些题本。原来的判断只对应当时的题面。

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

**[Read.Hegel.paint](systems/parallel/Hegel.md#paint)**

~~~text
wall true false = Hue.blue ∧ wall false true = Hue.yellow ∧ wall true true = Hue.green ∧ (∀ read : Bool → Hue, (∃ b y, read b ≠ wall b y) ∧ (∃ b y, read y ≠ wall b y))
~~~

所读回译　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只问有无一层的读色规则，就蓝层或就黄层使用，各会有失误的场合。

T05-038　一致　单蓝、单黄、叠色三格吻合，任取单输入规则，读蓝层与读黄层分别都能找到误判。

T11-095　一致　单蓝、单黄和叠色取值分别为蓝、黄、绿。只读蓝层或只读黄层都各有反例，两次反例可不同。

现行回译　按所给色表，单蓝得蓝，单黄得黄，二者俱在得绿。任何只据有无蓝漆判色的规则都有失误之处，只据有无黄漆也一样。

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
