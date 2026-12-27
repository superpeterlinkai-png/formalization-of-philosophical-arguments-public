# 麦克法兰　逐条核读

[著述与体系](../../systems/MacFarlane.md) · [总目](../README.md) · [数据](../readings/12-MacFarlane.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 有第一手味觉知识时怎样用「可口」

[§1.1，第 2–7 页，TP 与例 1–3](<https://www.johnmacfarlane.net/reltruth.pdf#page=18>)

> If you know first-hand how something tastes

感冒时尝东西未必尝得准，美食评论家的话又只给了间接的知识。麦克法兰把 TP 限于亲自尝过并知道滋味的场合。已经说讨厌浓缩咖啡的味道，还拿不准它可不可口，听起来很奇怪。即使同样长大的兄弟姐妹，所爱的食物也会有别。

### 3544

推论　[`matched_tasters`](../../PhilosophyLean/Assessment.lean#L326)

同样的客观条件下，两次判断都以亲尝所得的味觉知识为据，若一方喜欢而另一方不喜欢，就没有一套只依这些条件定真值的标准，能让结果逐次都符合这里的 TP。

~~~text
∀(C, K : 𝒰) (kind : C → K) (known, likes : C → Prop) (u, v : C) . kind(u) = kind(v) ⟶ known(u) ⟶ known(v) ⟶ likes(u) ⟶ ¬likes(v) ⟶ ¬(∃(standard : K → Prop) . firstHandTP(known, likes, λ(x, x′ : C) . standard(kind(x))))
~~~

**范围**　这里把依 TP 该作的判断同当下判真联系起来，并要求逐次相合。第 4 页的实际论点是口味分歧会使 TP 成为很不可靠的判据。

## 甘草糖与听者的口味

[§§1.2–1.2.1，第 7–13 页，例 4–9](<https://www.johnmacfarlane.net/reltruth.pdf#page=26>)

> everyone in the group likes the taste of licorice

甲说甘草糖可口，乙可以直接说「你错了」。若补成「对我可口」，各说各的口味，乙就没有否认甲说的话。若补成「大家都喜欢」，乙一句「我不喜欢」已经推翻甲的话。可是甲明知乙不喜欢也可以坚持原来的判断。

### 3545

例证　[`individual_or_group`](../../PhilosophyLean/Assessment.lean#L345)

甲有第一手的味觉知识，也喜欢甘草糖。乙在群体里却不喜欢。若「可口」只说发言人自己喜欢，这项解释符合这里的 TP。任谁评估，甲说可口都真，乙说可口都不真。若「可口」说全员都喜欢，甲说可口就总不真，也就不能处处符合 TP。

~~~text
∀(C : 𝒰) (known, likes, group : C → Prop) (u, v : C) . known(u) ⟶ group(v) ⟶ likes(u) ⟶ ¬likes(v) ⟶ firstHandTP(known, likes, personal(likes)) ∧ (∀(a : C) . personal(likes, u, a) ∧ ¬personal(likes, v, a)) ∧ (∀(a : C) . ¬collectively(group, likes, u, a)) ∧ ¬firstHandTP(known, likes, collectively(group, likes))
~~~

**范围**　第 12 页解释例 8 的开头多一个否定，和第 9 页例句及第 12 页末段不合。这里按肯定的全称句读。要否定全员喜欢，只用乙是其中一员。

## 同意葡萄干可口

[§1.2.1，第 13 页，例 14–15c](<https://www.johnmacfarlane.net/reltruth.pdf#page=27>)

> Sal and Sam agree that raisins are tasty

萨姆和萨尔都喜欢葡萄干，因而都可以说葡萄干可口。谁也没认定对方喜欢。作者依次把他们同意的内容补成对萨尔可口、对萨姆可口、对双方都可口。

### 3546

推论　[`agreement_on_raisins`](../../PhilosophyLean/Assessment.lean#L363)

按例 15，萨姆和萨尔都赞同葡萄干可口。两人都没认定对方喜欢葡萄干。若萨姆认定双方都喜欢就会认定萨尔喜欢，那么他们赞同的内容同例 15a–c 的三种解释各不相同。

~~~text
∀(P : 𝒰) (sam, sal : P → Prop) (tasty, toSam, toSal, toBoth : P) . sam(tasty) ⟶ sal(tasty) ⟶ ¬sam(toSal) ⟶ ¬sal(toSam) ⟶ (sam(toBoth) ⟶ sam(toSal)) ⟶ ¬(tasty = toSal ∨ tasty = toSam ∨ tasty = toBoth)
~~~

**范围**　两人实际都喜欢葡萄干。这里把他们赞同的内容当作同一项，并承认萨姆能从合取中取出后一项。原文只说各自没认定对方喜欢。

## 鱼条的滋味与品苹果的课程

[§1.2.2，第 13–15 页，回看第 6–7 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=28>)

> which would best please his future, more educated palate

麦克法兰小时候说鱼条可口，长大了会收回，却不愿说鱼条的味道变了。若当初是在预测较有鉴赏力的自己会喜欢什么，这次撤回便好解释了。可是萨姆刚上品苹果课，明知一个月后口味可能大变，仍会依今天的口味回答哪只最好吃。

### 3547

推论　[`sam_at_the_apple_course`](../../PhilosophyLean/Assessment.lean#L377)

若萨姆还不能排除结课时最喜欢另一只苹果的可能，就没有哪一只既是他今天的首选，又在他看来结课时仍肯定是首选。

~~~text
∀(A, T : 𝒰) (best : T → A) (openToSam : T → Prop) (now : T) . (∃(later : T) . openToSam(later) ∧ best(later) ≠ best(now)) ⟶ ¬(∃(apple : A) . apple = best(now) ∧ (∀(later : T) . openToSam(later) ⟶ apple = best(later)))
~~~

**范围**　四只苹果中眼下最喜欢哪只，萨姆答得很有把握。证明把未决的变化具体到首选可能更换，并按各种可能都选中同一只解释有把握的预测。

## 表示喜欢和断言可口

[§§1.3–1.3.2，第 15–19 页，例 17–23，参看第 23 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=31>)

> An assertion can be retracted

饭后满意地咂嘴可以表示喜欢。向主人说自己喜欢那顿饭，语气却可能只是尽礼。再看例 18，尝出了泥煤味威士忌的好处，可以收回去年说它不太好喝的那句话。麦克法兰据此说明，收回断言这件事还需要解释。

### 3548

例证　[`display_report_verdict`](../../PhilosophyLean/Assessment.lean#L418)

若原来喜欢，后来不喜欢，起初的表态就可以是真诚的，当时说「我喜欢」或「这可口」也都真。表态没有断言内容，后来只有「这可口」满足撤回规则的条件。

~~~text
∀(C : 𝒰) (likes : C → Prop) (u, a : C) . likes(u) ⟶ ¬likes(a) ⟶ passes(likes, u, u, display(true)) ∧ passes(likes, u, u, state(personal(likes))) ∧ passes(likes, u, u, state(assessed(likes))) ∧ asserted(display[C:=C](true)) = none ∧ ¬retractAct(display(true), u, a) ∧ ¬retractAct(state(personal(likes)), u, a) ∧ retractAct(state(assessed(likes)), u, a)
~~~

**范围**　这里以表态时确实喜欢为真诚，以断言在所取评估处为真作准确的条件。原来那句「我喜欢」仍在说当时的感受。

## 关于这条鱼的共同信念

[§1.3.2，第 19–20 页，例 24–26](<https://www.johnmacfarlane.net/reltruth.pdf#page=34>)

> Sally believes that too

例 24 说这条鱼好吃，例 25 的「那是真的」「萨姆也那么说」都用到回指。例 26 把第一句改成「萨姆相信这条鱼好吃」，第二句说萨莉也这么相信。由此推出有一件事是两人都相信的。

### 3549

推论　[`anaphora_witness`](../../PhilosophyLean/Assessment.lean#L436)

萨姆和萨莉各自相信的内容若都由同一个回指项选出，便有一项共同的内容是两人都信的。

~~~text
∀(P : 𝒰) (sam, sally : P → Prop) (target : Option(P)) . (∃(p : P) . target = some(p) ∧ sam(p)) ⟶ (∃(q : P) . target = some(q) ∧ sally(q)) ⟶ (∃(p : P) . sam(p) ∧ sally(p))
~~~

**范围**　例 26 中「萨莉也这么相信」的 that 回指上句说萨姆相信的那个命题。这里取它的所指唯一。

## 嵌入句里的「可口」

[§1.3.2，第 20 页，例 27–30](<https://www.johnmacfarlane.net/reltruth.pdf#page=34>)

> in none of them is anything being called

「如果这可口，他就会吃」「东西会好吃，否则厨师就退钱」「这也许好吃」「那只罐里没有好吃的饼干」都用到这个谓词。说完整句话，未必是在表示自己喜欢哪样食物。

### 3550

概念与条件　[`predication_in_embedded_occurrences`](../../PhilosophyLean/Assessment.lean#L448)

就「可口」的各次用法说，若嵌入的几处都用来述谓，未独立断言相应内容，而断言某物可口总要用「可口」述谓它，那么只要有一处这样的嵌入，带断言力的用法就只是述谓用法的一部分。

~~~text
∀(O : 𝒰) (predicates, asserted : O → Prop) (embedded : O → Prop) . (∀(o : O) . embedded(o) ⟶ predicates(o) ∧ ¬asserted(o)) ⟶ (∀(o : O) . asserted(o) ⟶ predicates(o)) ⟶ (∃(o : O) . embedded(o)) ⟶ (∀(o : O) . asserted(o) ⟶ predicates(o)) ∧ ¬(∀(o : O) . predicates(o) ⟶ asserted(o))
~~~

**范围**　例 27 的前件和例 28–30 里析取、情态、量化之内的用法提供了实例。此处只取这些例子里的嵌入。

## 吉奇论述谓和断言

[§1.3.2，第 20–21 页，例 27、31](<https://www.johnmacfarlane.net/reltruth.pdf#page=35>)

> have a common content

从「如果这可口，他就会吃」和「这可口」推出「他就会吃」。吉奇把「这可口」两处相同的东西说成共同的内容，断言力只在独立说出这句话时加上去。

### 3551

推论　[`content_in_geachs_inference`](../../PhilosophyLean/Assessment.lean#L461)

若「这可口」独立出现和在前件里出现有相同的真值条件，且可以用前件本身和条件句推出后件，那么由「如果这可口，他就会吃」和独立断言的「这可口」也能推出「他就会吃」。

~~~text
∀(P, I : 𝒰) (holds : P → I → Prop) (conditional : P → P → P) (inside, alone, eats : P) . (∀(i : I) . holds(conditional(inside, eats), i) ⟶ holds(inside, i) ⟶ holds(eats, i)) ⟶ (∀(i : I) . holds(alone, i) ↔ holds(inside, i)) ⟶ (∀(i : I) . holds(conditional(inside, eats), i) ⟶ holds(alone, i) ⟶ holds(eats, i))
~~~

**范围**　判断两处同义时取共同的真值条件。证明预设可对同一前件用肯定前件式。

### 3552

推论　[`equivocation_at_the_antecedent`](../../PhilosophyLean/Assessment.lean#L472)

若用前件本身能有效分离出后件，那么要使例 31 在某处两前提都真而结论不真，就得让独立句在那里真，前件里的「这可口」在那里不真，两者内容有别。

~~~text
∀(P, I : 𝒰) (holds : P → I → Prop) (conditional : P → P → P) (inside, alone, eats : P) (i : I) . (∀(j : I) . holds(conditional(inside, eats), j) ⟶ holds(inside, j) ⟶ holds(eats, j)) ⟶ holds(conditional(inside, eats), i) ⟶ holds(alone, i) ⟶ ¬holds(eats, i) ⟶ holds(alone, i) ∧ ¬holds(inside, i) ∧ alone ≠ inside
~~~

**范围**　这是从反例应满足的条件倒推，作者认定例 31 有效。原页下标标第二次为断言，后一句却写成第一次。按下标和第 20 页的引文解释。

## 同一次使用在断言和重评时的外延

[§1.4，第 21–23 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=36>)

> an occurrence of “tasty”

原话所评的仍是食物当时的味道。说那句话时，依据发言时的口味。后来要不要收回，依据现时的口味。麦克法兰据此重新考察原来的一次使用怎样取得外延，并把它同解释分歧、表态以及复杂句中的用法联系起来。

### 3554

推论　[`extension_obstruction`](../../PhilosophyLean/Assessment.lean#L31) · [C45](../../READINGS.md#c45)

有喜欢也有不喜欢的语境。若按发言时的口味，喜欢就在原处自评为真，不喜欢就不真，又要求后来不再喜欢原有的风味时，重评早先为真的肯定就得改判不真，那么必有一次使用的真值会随评估改变。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(p : Claim(C)) . tracksAssertion(p, likes) ⟶ tracksRetraction(p, likes) ⟶ ¬fixedExtension(p))
~~~

**范围**　固定原来的食物和风味。这两项要求把第 21–22 页有关断言和撤回的两项条件分别落实到原处自评和后来重评的真值。

### 3555

推论　[`taste_comparison`](../../PhilosophyLean/Assessment.lean#L43) · [C46](../../READINGS.md#c46)

既有喜欢也有不喜欢时，处处取同一真值就不能逐次反映当下判断。取使用处的口味，原处自评符合当下喜恶，重评却不随喜恶转变。取评估处的口味，两项都能兼顾。按后一读法，原处判真便是喜欢，两次肯定在同一处评也不能一真一假。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(constant : Prop) . ¬tracksAssertion(λ(x, x′ : C) . constant, likes)) ∧ (tracksAssertion(personal(likes), likes) ∧ ¬tracksRetraction(personal(likes), likes)) ∧ tracksAssertion(assessed(likes), likes) ∧ tracksRetraction(assessed(likes), likes) ∧ (∀(u : C) . assessed(likes, u, u) ⟶ likes(u)) ∧ (∀(u, v, a : C) . ¬(assessed(likes, u, a) ∧ ¬assessed(likes, v, a)))
~~~

**范围**　这里固定食物原有的风味。常值代表在所论各处都给这个风味同一个评价的说法。末项把两人放在同一个评估语境里看。

### 3556

推论　[`diagonal_fragment`](../../PhilosophyLean/Assessment.lean#L72) · [C47](../../READINGS.md#c47)

使用与评估同在一处时，「可口」取使用处口味或取评估处口味，只要其余原子的解释相同，用否定、合取反复组成的句子就都同值。

~~~text
∀(C : 𝒰) (likes : C → Prop) (rest : ℕ → Claim(C)) (q : TasteForm) (u : C) . interpret(personal(likes), rest, q, u, u) ↔ interpret(assessed(likes), rest, q, u, u)
~~~

**范围**　第 21 页要求说明「可口」在各类嵌入中有什么作用。这个归纳证明只处理否定和合取。

## 黑尔斯的前提与可及框架

[§2.1，第 30 页，式 1 及注 2–3](<https://www.johnmacfarlane.net/reltruth.pdf#page=44>)

> truth in every accessible framework

全局相对主义若承认自身处处为真，便承认至少有一项绝对真理。若容许别处否定自己的主张，黑尔斯的驳论便用到式 1。按注 3 的读法，先从某一可及框架看 p 在它可及的每一框架为真，再断定从原框架看 p 已在所有可及框架为真。麦克法兰追问相对主义者为何要接受这一步。

### 3557

概念与条件　[`hales_frame_criterion`](../../PhilosophyLean/Assessment.lean#L493)

任取命题的外延，从某个可及点看处处真就从起点看处处真，这条推论成立，恰在同一起点可及的任两点彼此可及时。

~~~text
∀(C : 𝒰) (R : C → C → Prop) . halesStep(R) ↔ (∀(x, y, z : C) . R(x, y) ⟶ R(x, z) ⟶ R(y, z))
~~~

**范围**　每一次说「处处」都限定在相应点可及之处。反推时，取从其中一点可及的全部框架作命题的外延。注 3 末句提到传递性。这里直接从式 1 推出的条件通常叫欧几里得性。

### 3558

推论　[`accessibility_from_the_relativists_framework`](../../PhilosophyLean/Assessment.lean#L504)

从相对主义者的框架可以通到自身和绝对主义者的框架，从后者却通不回前者。在这样的可及关系上，黑尔斯所用的式 1 不能普遍成立。

~~~text
∀(F : 𝒰) (R : F → F → Prop) (relativist, absolutist : F) . R(relativist, relativist) ⟶ R(relativist, absolutist) ⟶ ¬R(absolutist, relativist) ⟶ ¬halesStep(R)
~~~

**范围**　注 3 转述本尼格森的模型，明说两框架之间的单向可及。证明补明前一框架可及自身，借此在上条所需的两点之间找到缺少的那条联系。

## 「我只把它作为对我为真来提出」

[§§2.1.1–2.1.2，第 31–33 页，例 2–3](<https://www.johnmacfarlane.net/reltruth.pdf#page=46>)

> they are of equal complexity

帕斯莫尔认为，作出断言本身就承诺所说的绝对为真。相对主义者若说自己只把所言作为对自己为真来提出，反对者又可以就这次说明追问。第 32 页回应伯恩耶特，第 33 页另论博戈西安。后一处把限定语放在作断言的方式上，原来所断言的仍可以就是「雪是白的」。

### 3559

推论　[`burnyeat_on_the_next_reply`](../../PhilosophyLean/Assessment.lean#L517)

只有已提出可理解的追问，才需要再作答。若能理解这种追问便能理解下一层的回答，那么一旦下一层的回答因过于复杂而不能理解，这一层的追问也不能理解，相对主义者便无须再答。

~~~text
∀(asked, intelligibleQuestion, intelligibleReply, mustReply : ℕ → Prop) . (∀(k : ℕ) . mustReply(k + 1) ⟶ asked(k) ∧ intelligibleQuestion(k)) ⟶ (∀(k : ℕ) . intelligibleQuestion(k) ⟶ intelligibleReply(k + 1)) ⟶ (∀(k : ℕ) . ¬intelligibleReply(k + 1) ⟶ ¬intelligibleQuestion(k) ∧ ¬mustReply(k + 1))
~~~

**范围**　例 2、3 是逐次对自己的断言作说明。伯恩耶特强调理解能力有限。麦克法兰认为问题与可能的回答一样复杂。证明只用由前者可理解推到后者可理解这一步。

## 对某人为真与他信以为真

[§§2.1.3、2.5，第 34、40 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=48>)

> being right and thinking he is right

普特南担心相对主义者无从分清判断正确和自以为正确。麦克法兰把这项困难限于特定的主观主义。日常说「在约翰看来」这双袜子同色，可以只报告有色盲的约翰怎么看。相对的真还须容许他本人也会看错。

### 3560

推论　[`error_for_the_believer`](../../PhilosophyLean/Assessment.lean#L529)

只要有可能出现某人所信的命题对他自己并不真的情形，「对他为真」就不能在所有可能情形里都跟「他相信」等值。

~~~text
∀(A, P, W : 𝒰) (possible : W → Prop) (believes, trueFor : A → P → W → Prop) . (∃(a : A) (p : P) (w : W) . possible(w) ∧ believes(a, p, w) ∧ ¬trueFor(a, p, w)) ⟶ ¬(∀(a : A) (p : P) (w : W) . possible(w) ⟶ (trueFor(a, p, w) ↔ believes(a, p, w)))
~~~

**范围**　前提取第 40 页所引梅兰德和克劳斯的话，允许 X 相信的 p 对 X 为假。第 34 页答普特南时还多说了一层，「p 对 X 为真」这件事也可以对 X 为假。

## 比利说过的都是真的

[§2.4，第 37–38 页，例 4–8](<https://www.johnmacfarlane.net/reltruth.pdf#page=52>)

> Billy asserted that snow is white

英语可以量化到比利说过的各个命题，再用一元真谓词总括地表示赞同。若认可比利说的都是真的，又知他说雪是白的，先得到「雪是白的这个命题是真的」，再由等值式得到「雪是白的」。

### 3561

推论　[`billy_endorsement`](../../PhilosophyLean/Assessment.lean#L539)

若真谓词在每处都与内容同值，固定使用和评估以后，认可比利说过的都是真的，恰好等于逐项认可他说的。

~~~text
∀(C : 𝒰) (truth : Claim(C) → Claim(C)) . locallyTransparent(truth) ⟶ (∀(said : Claim(C) → Prop) (u, a : C) . (∀(p : Claim(C)) . said(p) ⟶ truth(p, u, a)) ↔ (∀(p : Claim(C)) . said(p) ⟶ p(u, a)))
~~~

**范围**　例 5–8 要用的那一步对比利说过的每个命题都适用。量词遍及这些命题。

## 福克斯的量词与一元真谓词

[§2.4，第 38–39 页，例 9–11，参看 §4.8](<https://www.johnmacfarlane.net/reltruth.pdf#page=53>)

> the relativization to x looks like an idle wheel

「甘草糖可口」同「甘草糖可口这个命题是真的」可以随视角一同改变。福克斯另把「对 x 为真」中的 x 量化，让等值式另一边保持原值。若量化后的式子仍普遍成立，改变 x 就不会影响结果。

### 3562

推论　[`fox_uniformity`](../../PhilosophyLean/Assessment.lean#L547)

若对每次使用，从任意地方评估都须同在原处自评得出相同真值，就没有同一次使用随评估而改变真值的例子。

~~~text
∀(C : 𝒰) (p : Claim(C)) . (∀(u, a : C) . p(u, a) ↔ p(u, u)) ⟶ ¬varies(p)
~~~

**范围**　例 11 中 x 只出现在等值式左边。这里用原处自评的真值来表示右边不随 x 改变的取值。

### 3564

例证　[`transparency_permits_variation`](../../PhilosophyLean/Assessment.lean#L90)

有喜欢也有不喜欢时，可以让「甘草糖可口」和「甘草糖可口这个命题是真的」在每一处等值，同时让后一句随评估改变真值。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∃(truth : Claim(C) → Claim(C)) . locallyTransparent(truth) ∧ varies(truth(assessed(likes))))
~~~

**范围**　把原命题的真值条件原样交给真谓词，便得到一个合乎要求的解释。两边都依评估语境的口味取值。

## 赋值与闭句

[§3.1.1，第 44–46 页，式 1–7′ 及注 2](<https://www.johnmacfarlane.net/reltruth.pdf#page=59>)

> there exists an integer y

「对每个整数 x 都有整数 y 使 x 加 y 等于零」把一个全称量词接在含自由变元 x 的式子前面。塔尔斯基的办法先相对于赋值给出递归条款。直到整个句子没有自由变元，才按式 7 消去赋值。

### 3565

概念与条件　[`assignment_clause`](../../PhilosophyLean/Assessment.lean#L581)

对 x 全称量化的公式在赋值 a 下为真，恰好要求量词内的公式在每个至多只在 x 处同 a 不同的赋值下都真。

~~~text
∀(x : ℕ) (φ : ScopeTree) (a : Assignment) . holdsOn(all(x, φ), a) ↔ (∀(b : Assignment) . (∀(z : ℕ) . z ≠ x ⟶ b(z) = a(z)) ⟶ holdsOn(φ, b))
~~~

**范围**　像例 2 那样，变元以整数为值。让 x 逐个取遍整数，也包括仍取原值。

### 3566

推论　[`only_free_positions`](../../PhilosophyLean/Assessment.lean#L600)

两个赋值在公式中自由出现的变元上相同，便使该式同真同假。

~~~text
∀(φ : ScopeTree) (a, b : Assignment) . (∀(z : ℕ) . exposed(z, φ) ⟶ a(z) = b(z)) ⟶ (holdsOn(φ, a) ↔ holdsOn(φ, b))
~~~

**范围**　对公式的构成作归纳。遇到量词，给两个赋值中被量词约束的变元都填入同一个新值。

## 闭句的真与赋值

[§3.1.1，第 46 页，式 7 及注 2](<https://www.johnmacfarlane.net/reltruth.pdf#page=60>)

> the same truth value on every assignment

闭句没有自由变元。式 7 取遍一切赋值。注 2 说这一量化还可改作取某一赋值，甚至任取一个固定赋值。

### 3567

推论　[`sentence_assignments`](../../PhilosophyLean/Assessment.lean#L620)

闭句在所有赋值下为真、在某个赋值下为真，各自等价于它在指定赋值下为真。

~~~text
∀(φ : ScopeTree) . (∀(z : ℕ) . ¬exposed(z, φ)) ⟶ (∀(a : Assignment) . ((∀(b : Assignment) . holdsOn(φ, b)) ↔ holdsOn(φ, a)) ∧ ((∃(b : Assignment) . holdsOn(φ, b)) ↔ holdsOn(φ, a)))
~~~

**范围**　指定的赋值可以见证「在某个赋值下」。闭句没有自由变元，由上一条就能把所得推到每一赋值。

## 一次发言所属的语境

[§§3.1.1–2，第 47–49 页，式 8](<https://www.johnmacfarlane.net/reltruth.pdf#page=62>)

> a concrete event can belong to multiple possible worlds

式 8 先假定每一次发言都有唯一的发生语境，凭这个语境里的句真来定义发言的真。第 48 页考虑另一种形而上学看法。若同一发言事件可属几个世界，每个语境又只定出一个世界，原先的唯一性就成了问题。

### 3568

概念与条件　[`occurrence_value`](../../PhilosophyLean/Assessment.lean#L631)

已知一次发言至少有一个发生语境。能给这次发言一个在各个发生语境都相合的真值，恰好要求句子在这些语境中同真同假。

~~~text
∀(C : 𝒰) (occurs, truthAt : C → Prop) . (∃(c : C) . occurs(c)) ⟶ ((∃(value : Prop) . ∀(c : C) . occurs(c) ⟶ (value ↔ truthAt(c))) ↔ (∀(c, d : C) . occurs(c) ⟶ occurs(d) ⟶ (truthAt(c) ↔ truthAt(d))))
~~~

**范围**　式 8 原取唯一的发生语境。这里放宽唯一性，先取一个发生语境给出候选的真值。

### 3569

推论　[`one_event_in_several_worlds`](../../PhilosophyLean/Assessment.lean#L644)

同一个发言事件若发生在两个各自确定不同世界的语境，就没有唯一的发生语境。还能不能给它一个统一的真值，恰取决于句子在各个发生语境中是否同真同假。

~~~text
∀(C, W : 𝒰) (world : C → W) (occurs, sentenceTrue : C → Prop) (c, d : C) . occurs(c) ⟶ occurs(d) ⟶ world(c) ≠ world(d) ⟶ ¬(∃(u : C) . ∀(v : C) . occurs(v) ⟶ v = u) ∧ ((∃(p : Prop) . ∀(v : C) . occurs(v) ⟶ (p ↔ sentenceTrue(v))) ↔ (∀(u, v : C) . occurs(u) ⟶ occurs(v) ⟶ (sentenceTrue(u) ↔ sentenceTrue(v))))
~~~

**范围**　第 48 页所列的形而上学假设影响式 8 中「它发生的那个语境」的唯一性。后半句承接上条，另列各处判定是否一致。

## 两点钟坐着的苏格拉底

[§3.1.3，第 49–52 页，参看 §3.3 第 66 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=65>)

> at 2 p.m. I assert that Socrates is sitting

两点断言苏格拉底坐着，三点他站着。时间论者可以始终按发言时的姿势衡量原话。麦克法兰另设一种他认为荒唐的说法，改按重新评估时的姿势衡量。两说所用的命题都相对于世界和时间取真值。

### 3570

概念与条件　[`sitting_criterion`](../../PhilosophyLean/Assessment.lean#L657)

在原处自评，两种读法相同。按使用时间取坐姿，重评不改原值。按评估时间取坐姿，真值随评估改变恰在有时坐着、有时没坐着的情形。

~~~text
∀(T : 𝒰) (sits : T → Prop) . (∀(u : T) . personal(sits, u, u) ↔ assessed(sits, u, u)) ∧ ¬varies(personal(sits)) ∧ (varies(assessed(sits)) ↔ (∃(t, s : T) . sits(t) ∧ ¬sits(s)))
~~~

**范围**　这里固定世界和苏格拉底这个人，只改变用来判断坐姿的时间。

## 「一直」所及的时间

[§3.2.2，第 55–57 页，式 15–17](<https://www.johnmacfarlane.net/reltruth.pdf#page=70>)

> yesterday was the 15th of March

「一直是星期一」要能逐日回看。三月十六日说「一直都如此，昨天是三月十五日」，「昨天」却要留在使用处解释。把整个语境往前移还会漏掉发言人出生以前的时刻。刘易斯的办法是移动索引里的时间坐标。

### 3571

例证　[`monday_and_march_sixteenth`](../../PhilosophyLean/Assessment.lean#L667)

在周一说「一直是周一」。若回看每一天都只问「今天是周一」在原语境中真不真，答案总是肯定的。若逐日看当天是星期几，过去有一天不是周一就足以判原话为假。三月十六日说「一直都如此，昨天是三月十五日」，若只改索引中的时间，「昨天」始终指十五日。若连使用语境也换，只要有一天可以说这句话而前一天不是十五日，整句便假。

~~~text
∀(T : 𝒰) (noLater : T → T → Prop) (monday, available : T → Prop) (yesterday : T → T) (m, march15, march16 : T) . monday(m) ⟶ (∃(d : T) . noLater(d, m) ∧ ¬monday(d)) ⟶ yesterday(march16) = march15 ⟶ (∃(d : T) . noLater(d, march16) ∧ available(d) ∧ yesterday(d) ≠ march15) ⟶ (∀(d : T) . noLater(d, m) ⟶ monday(m)) ∧ ¬(∀(d : T) . noLater(d, m) ⟶ monday(d)) ∧ (∀(d : T) . noLater(d, march16) ⟶ yesterday(march16) = march15) ∧ ¬(∀(d : T) . noLater(d, march16) ⟶ available(d) ⟶ yesterday(d) = march15)
~~~

**范围**　式 15 对每一天都沿用原来那个语境的真值。式 16 另取语境，连指示词的所指也跟着移。式 17 只移动索引中的时间。

### 3572

推论　[`times_before_the_speaker_was_born`](../../PhilosophyLean/Assessment.lean#L682)

一个语境能容许某人作发言人，须有此人在该世界、该时刻存在。若一直回溯到他出生以前，便有「一直」应当包括的时刻，任取同一世界里仍由他说话的语境也到不了。

~~~text
∀(C, T : 𝒰) (time : C → T) (noLater : T → T → Prop) (sameSpeakerAndWorld : C → Prop) (alive : T → Prop) (u : C) . (∀(c : C) . sameSpeakerAndWorld(c) ⟶ alive(time(c))) ⟶ (∃(t : T) . noLater(t, time(u)) ∧ ¬alive(t)) ⟶ (∃(t : T) . noLater(t, time(u)) ∧ ¬(∃(c : C) . sameSpeakerAndWorld(c) ∧ time(c) = t))
~~~

**范围**　这是第 56 页对式 16 的第二条异议。即使被嵌入的句子不含指示词，发言语境本身也有这样的限制。

## 重合的世界和赋值

[§3.2.2，第 58–59 页，图 3.2 及式 18](<https://www.johnmacfarlane.net/reltruth.pdf#page=73>)

> one of the worlds overlapping at c

由在语境和索引处的真，转到在语境处的真，是后语义学的一步。原使用语境给出时间。它未给变元赋值，也可能只选出一组仍重合的世界。式 18 对这些世界和所有赋值量化。

### 3573

推论　[`overlapping_worlds`](../../PhilosophyLean/Assessment.lean#L696)

若在每个世界得到的都是闭句，那么要在一切重合的世界中遍取赋值判真，只须在每一个这样的世界中取同一个指定赋值判真。

~~~text
∀(W : 𝒰) (overlap : W → Prop) (body : W → ScopeTree) . (∀(w : W) (z : ℕ) . ¬exposed(z, body(w))) ⟶ (∀(a : Assignment) . (∀(w : W) . overlap(w) ⟶ (∀(b : Assignment) . holdsOn(body(w), b))) ↔ (∀(w : W) . overlap(w) ⟶ holdsOn(body(w), a)))
~~~

**范围**　可以逐个世界消去赋值量词。对重合世界的全称量化仍然保留。

## 吉姆饿着的时刻与评估的时刻

[§3.2.3，第 60–63 页，图 3.3、式 19–22，参看第 66 页例 25–26](<https://www.johnmacfarlane.net/reltruth.pdf#page=77>)

> Jim is hungry

吉姆先饿，后来不饿。now 把索引时间改写为使用时刻，作者造的 noy 则改写为评估时刻。这两项在词本身的语义条款里就起作用。例 25–26 用苏格拉底坐着再作说明。

### 3574

例证　[`now_noy_hunger`](../../PhilosophyLean/Assessment.lean#L710)

吉姆在前一刻饿，后一刻不饿。前一刻说的 now 句何时评都真，noy 句在前一刻评为真，后一刻评便不真。

~~~text
∀(T : 𝒰) (hungry : T → Prop) (t₁, t₂ : T) . hungry(t₁) ⟶ ¬hungry(t₂) ⟶ (∀(a : T) . personal(hungry, t₁, a)) ∧ assessed(hungry, t₁, t₁) ∧ ¬assessed(hungry, t₁, t₂) ∧ varies(assessed(hungry))
~~~

**范围**　这里固定世界。now 和作者造的 noy 各有语义条款，直接说明如何改动索引里的时间。

### 3757

推论　[`sitting_time_sensitivity`](../../PhilosophyLean/Contemporary.lean#L39)

若有两个时刻，一个坐着，一个没有坐着，那么给“坐着”这一原子句加 now 只对使用时间敏感，加 noy 只对评估时间敏感。

~~~text
∀(Time : 𝒰) (sitting : Time → 𝔹) . (∃(t₁, t₂ : Time) . sitting(t₁) ≠ sitting(t₂)) ⟶ (useTimeVaries(atUse(temporalAtom(sitting))) ∧ ¬assessmentTimeVaries(atUse(temporalAtom(sitting)))) ∧ assessmentTimeVaries(atAssessment(temporalAtom(sitting))) ∧ ¬useTimeVaries(atAssessment(temporalAtom(sitting)))
~~~

**范围**　一次只换一个输入，原子句本来只读索引时间。

### 3758

推论　[`agree_on_coincident_times`](../../PhilosophyLean/Contemporary.lean#L57)

使用和评估同一时，任意时间公式加这两个算子所得同值，无论原索引时间如何。

~~~text
∀(Time : 𝒰) (φ : TemporalFormula(Time)) (t, i : Time) . atUse(φ, t, t, i) = atAssessment(φ, t, t, i)
~~~

**范围**　两条规则把同一个值填入第三位置。这里不限于坐姿。

### 3759

推论　[`diagonal_agreement_with_off_diagonal_difference`](../../PhilosophyLean/Contemporary.lean#L61)

若坐姿随时间不同，两种坐姿句在两时重合处全同值，在两时分开的某处异值。

~~~text
∀(Time : 𝒰) (sitting : Time → 𝔹) . (∃(t₁, t₂ : Time) . sitting(t₁) ≠ sitting(t₂)) ⟶ (∀(t, i : Time) . atUse(temporalAtom(sitting), t, t, i) = atAssessment(temporalAtom(sitting), t, t, i)) ∧ (∃(u, a, i : Time) . atUse(temporalAtom(sitting), u, a, i) ≠ atAssessment(temporalAtom(sitting), u, a, i))
~~~

**范围**　给出一个能分辨的时刻组合，并未要求任意两时分开就有差异。

## 评估语境在后语义学中的作用

[§3.2.3，第 63–64 页，式 23 及注 27](<https://www.johnmacfarlane.net/reltruth.pdf#page=77>)

> one of the worlds overlapping at c

若语言里没有 noy 一类词，递归的语义条款可以始终只用使用语境和索引。式 23 把使用处的时间与评估处仍然重合的世界配在一起。评估语境由此影响整句的真值。

### 3575

推论　[`assessed_sentence`](../../PhilosophyLean/Assessment.lean#L730)

若每个世界中按原使用解释所得都是闭句，那么在选定的每个世界中对一切赋值为真，恰好等同于在同一批世界中对一个指定赋值为真。

~~~text
∀(C, W : 𝒰) (r : C → C → W → Prop) (body : C → W → ScopeTree) . (∀(u : C) (w : W) (z : ℕ) . ¬exposed(z, body(u, w))) ⟶ (∀(u, a : C) (f : Assignment) . (∀(w : W) . r(u, a, w) ⟶ (∀(g : Assignment) . holdsOn(body(u, w), g))) ↔ post(r, λ(w : W) . holdsOn(body(u, w), f), u, a))
~~~

**范围**　式 23 从使用处取时间，从评估处取重合世界。每个世界里所判的句子只依原使用和那个世界而定。

### 3576

推论　[`overlapping_worlds_at_the_assessment`](../../PhilosophyLean/Assessment.lean#L720)

若在后一评估处重合的世界都在前一评估处重合，则固定原先的使用，前一评估处判真的句子到后一处仍真。

~~~text
∀(C, W : 𝒰) (overlap : C → W → Prop) (content : C → W → Prop) (u, a, b : C) . (∀(w : W) . overlap(b, w) ⟶ overlap(a, w)) ⟶ post(λ(_v, c : C) . overlap(c), content(u), u, a) ⟶ post(λ(_v, c : C) . overlap(c), content(u), u, b)
~~~

**范围**　式 23 由使用处给时间，由评估处给重合世界。这里明列世界范围的包含关系，适用于沿同一历史往后看的情形。

### 3577

推论　[`overlap_and_a_new_verdict`](../../PhilosophyLean/Assessment.lean#L740)

后一评估处的世界非空，包含在前一处的范围内，且全都支持原句。若前一处还含有反例，则它也含有正例。前一处未能判真，后一处却已判真。

~~~text
∀(C, W : 𝒰) (overlap : C → W → Prop) (content : C → W → Prop) (u, a, b : C) . (∀(w : W) . overlap(b, w) ⟶ overlap(a, w)) ⟶ (∃(w : W) . overlap(b, w)) ⟶ (∀(w : W) . overlap(b, w) ⟶ content(u, w)) ⟶ (∃(w : W) . overlap(a, w) ∧ ¬content(u, w)) ⟶ (∃(w : W) . overlap(a, w) ∧ content(u, w)) ∧ ¬post(λ(_v, c : C) . overlap(c), content(u), u, a) ∧ post(λ(_v, c : C) . overlap(c), content(u), u, b)
~~~

**范围**　句子在各世界的真值条件只取决于原使用和该世界。改变的是后语义学所取的范围。前一处尚不能由此判假。

## 美国股市大跌的日期

[§3.2.3，第 64 页及注 29](<https://www.johnmacfarlane.net/reltruth.pdf#page=78>)

> The US stock market plunged on 22 October 2008

麦克法兰说，这个句子对使用世界敏感，对使用时间却不敏感。两个语境若恰好时间不同，句子真值也不同，造成这种差异的还可能是随之变动的其他特征。

### 3578

例证　[`the_market_on_october_twenty_second`](../../PhilosophyLean/Assessment.lean#L754)

「二〇〇八年十月二十二日美国股市大跌」这句话按使用世界中那一天的行情判真。若在一个使用世界大跌，在另一个没有，则无论从哪里评估，两次使用都一真一不真。同一世界里的使用，无论何时说、何时评都同值。

~~~text
∀(C, W : 𝒰) (world : C → W) (plungedOnThatDate : W → Prop) (claim : Claim(C)) (u, v : C) . (∀(c, a : C) . claim(c, a) ↔ plungedOnThatDate(world(c))) ⟶ plungedOnThatDate(world(u)) ⟶ ¬plungedOnThatDate(world(v)) ⟶ (∀(a, b : C) . claim(u, a) ∧ ¬claim(v, b)) ∧ (∀(c, d, a, b : C) . world(c) = world(d) ⟶ (claim(c, a) ↔ claim(d, b)))
~~~

**范围**　注 29 要求从语义解释中看出依赖的来源。这里把日期写定，把使用语境选出的世界放进判真条款。

## 从现在坐着说到明年

[§3.3，第 65–66 页，例 24–28](<https://www.johnmacfarlane.net/reltruth.pdf#page=80>)

> Everyone who is now sitting is sitting

「现在坐着的人都坐着」在初始索引上恒真。嵌入「明年将会」之后，「现在」仍回到使用时刻，后一次「坐着」却要到明年才看。这一处变化表明原句对索引的时间敏感。

### 3579

概念与条件　[`seated_under_shift`](../../PhilosophyLean/Assessment.lean#L778)

使用处给出的初始索引上，例 27 对所有使用和评估都真。若把求值时间移到明年，处处仍真恰好要求，任何时刻坐着的人，到明年的相应时刻都还坐着。

~~~text
∀(C, A : 𝒰) (sits : A → C → Prop) (next : C → C) . (∀(u, a : C) . stillSeated(sits, u, a, u)) ∧ ((∀(u, a : C) . stillSeated(sits, u, a, next(u))) ↔ (∀(x : A) (u : C) . sits(x, u) ⟶ sits(x, next(u))))
~~~

**范围**　式中 next 表示从使用时刻到明年相应时刻的移动。评估时间没有进入坐姿条件。

### 3580

推论　[`sitting_next_year`](../../PhilosophyLean/Assessment.lean#L788)

若现在坐着的人中有一位到明年的相应时刻不坐着，例 27 在每一对语境的初始索引上仍然成立。此刻说例 28，索引移到明年，按任一评估语境都不成立。

~~~text
∀(A, T : 𝒰) (sits : A → T → Prop) (nextYear : T → T) (today : T) . (∃(x : A) . sits(x, today) ∧ ¬sits(x, nextYear(today))) ⟶ (∀(u, a : T) . stillSeated(sits, u, a, u)) ∧ (∀(a : T) . ¬stillSeated(sits, today, a, nextYear(today)))
~~~

**范围**　「现在」仍指使用时刻。移到明年的是后一次「坐着」的求值时间。

## 审美标准这个坐标

[§3.3，第 66–68 页，式 29](<https://www.johnmacfarlane.net/reltruth.pdf#page=81>)

> God’s aesthetic standard

算子「按任何审美标准」要求索引有可改换的标准。对独立说出的「那幅画很美」，后语义学可以取上帝的标准、发言人的标准或评估人的标准。只有第三种使评估处的标准参与判真。

### 3581

概念与条件　[`aesthetic_parameter`](../../PhilosophyLean/Assessment.lean#L803)

取上帝或发言人的标准，改变评估处不影响真值。取评估人的标准，真值随评估变化恰好要求有两处按各自的标准评出相反结果。用「按任何审美标准」遍取标准，三种初值都得出相同判断。

~~~text
∀(C, S : 𝒰) (beautiful : S → Prop) (god : S) (standard : C → S) . ¬varies(λ(x, x′ : C) . beautiful(god)) ∧ ¬varies(personal(λ(c : C) . beautiful(standard(c)))) ∧ (varies(assessed(λ(c : C) . beautiful(standard(c)))) ↔ (∃(a, b : C) . beautiful(standard(a)) ∧ ¬beautiful(standard(b)))) ∧ (∀(u, a : C) . (everyStandard(beautiful, god) ↔ everyStandard(beautiful, standard(u))) ∧ (everyStandard(beautiful, standard(u)) ↔ everyStandard(beautiful, standard(a))))
~~~

**范围**　同一幅画、同一个世界，改变的只是审美标准。例 29 中的算子会重新给索引里的标准赋值。

## 逻辑蕴涵、绝对后承和对角后承

[§3.4，第 68–70 页及注 30–31](<https://www.johnmacfarlane.net/reltruth.pdf#page=82>)

> truth preservation at every context

卡普兰分开在所有求值点保真和在所有语境保真。加上评估语境后，后一项还可以遍取各语境对，或只取使用和评估重合的情形。注 30 另交代，对不同结构的量化在正文省写。

### 3582

推论　[`implication_chain`](../../PhilosophyLean/Assessment.lean#L836)

给定任意一组前提，若对每一结构中的全部求值点保真，就在每对语境选定的起始索引上保真，进而在使用与评估重合时保真。

~~~text
∀(M, S : 𝒰) (f : M → Frame(S)) (Γ : S → Prop) (p : S) . (consequence(f, Γ, p, λ(x : M) (x′, x′′ : Ctx(f(x))) (x′′′ : Idx(f(x))) . ⊤) ⟶ allPairs(f, Γ, p)) ∧ (allPairs(f, Γ, p) ⟶ sameContext(f, Γ, p))
~~~

**范围**　这里一对语境只选一个起始索引。注 30 要求遍历结构，注 31 把语境后承限于闭句。

### 3583

概念与条件　[`empty_and_singleton`](../../PhilosophyLean/Assessment.lean#L844)

在同一范围内，从空前提推出一句，等同于该句处处为真。两句各自作为单一前提推出对方，等同于两句逐点同值。

~~~text
∀(M, S : 𝒰) (f : M → Frame(S)) (p, q : S) (t : Π(m : M) . Ctx(f(m)) → Ctx(f(m)) → Idx(f(m)) → Prop) . (consequence(f, λ(x : S) . ⊥, p, t) ↔ (∀(m : M) (u, a : Ctx(f(m))) (i : Idx(f(m))) . t(m, u, a, i) ⟶ eval(f(m), p, u, a, i))) ∧ (consequence(f, λ(x : S) . x = p, q, t) ∧ consequence(f, λ(x : S) . x = q, p, t) ↔ (∀(m : M) (u, a : Ctx(f(m))) (i : Idx(f(m))) . t(m, u, a, i) ⟶ (eval(f(m), p, u, a, i) ↔ eval(f(m), q, u, a, i))))
~~~

**范围**　遍历结构后，可以把这条推论分别用于所有求值点、所有语境对或使用与评估重合的语境。

## 只看自评的逻辑后承

[§3.4，第 69 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=83>)

> the context of use and context of assessment are the same

绝对后承允许使用语境和评估语境各自改变。对角后承在这些配对中只取使用与评估恰好同处的那些。

### 3734

推论　[`absolute_to_diagonal`](../../PhilosophyLean/Assessment.lean#L102)

固定解释，若从 p 到 q 在每一对使用与评估语境下都保真，就在两语境相同时保真。

~~~text
∀(C : 𝒰) (p, q : Claim(C)) . absolute(p, q) ⟶ diagonal(p, q)
~~~

**范围**　这里取一条前提。在绝对后承定义里取评估点等于使用点，就得到对角后承。

## 现实、此刻和此地

[§3.4，第 69 页，例 30–32，参照第 62 页式 19](<https://www.johnmacfarlane.net/reltruth.pdf#page=83>)

> I am here now

按每个语境给出的初始索引，由 P 总能推出「现实中现在 P」，「我现在在这里」也总真。卡普兰另把同一使用放到别的索引，借此区别逻辑后承与逻辑蕴涵、逻辑真与逻辑必然。

### 3584

推论　[`actually_now_in_kaplans_logic`](../../PhilosophyLean/Assessment.lean#L877)

若有对 P 的解释使它在某索引真，在某次使用的世界和时间却不真，那么遍取对 P 的解释，从 P 到「现实中现在 P」在各语境对的初始索引上都保真，却不能遍及任意索引。

~~~text
∀(C, W, T : 𝒰) (world : C → W) (time : C → T) . (∃(u : C) (w : W) (t : T) (p : W → T → Prop) . p(w, t) ∧ ¬p(world(u), time(u))) ⟶ allPairs(kaplanFrame(world, time), λ(q : Phrase) . q = Phrase.atom, Phrase.actualNow) ∧ ¬consequence(kaplanFrame(world, time), λ(q : Phrase) . q = Phrase.atom, Phrase.actualNow, λ(_p : W → T → Prop) (_u, _a : C) (_i : W × T) . ⊤)
~~~

**范围**　Actually 把世界定回使用世界，Now 把时间定回使用时刻。结构中的语境域和索引域先给定，原子句的解释可变。

### 3585

概念与条件　[`present_here`](../../PhilosophyLean/Assessment.lean#L932)

只取发言人在场的使用语境，他在使用世界当然在场。若要求他在一切求值世界中也在场，就恰好得要求凡在某一世界在场者，在哪个世界都在场。

~~~text
∀(C, A : 𝒰) (present : A → C → Prop) . (∀(u : {z : A × C | present(π₁(z), π₂(z))}) . present(π₁(val(u)), π₂(val(u)))) ∧ ((∀(u : {z : A × C | present(π₁(z), π₂(z))}) (i : C) . present(π₁(val(u)), i)) ↔ (∀(x : A) (t : C) . present(x, t) ⟶ (∀(i : C) . present(x, i))))
~~~

**范围**　例 32 的「我」「这里」「现在」固定说话人、地点与时刻。另变求值世界的例子见 Assess.lean。

## 「对我可口」和「可口」

[§3.4，第 70 页，例 33–35，参看 §7.2.5 第 153–154 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=84>)

> If this is tasty to me

眼下考虑要不要断言，通常从当前语境评估当前的使用。由「对我可口」到「可口」在这种场合总能保真。给定同一次使用，再由另一种口味衡量，便能看出这项后承的范围。

### 3586

推论　[`tasty_and_tasty_to_me`](../../PhilosophyLean/Assessment.lean#L906)

若有一套口味分布使发言人喜欢而评估人不喜欢，那么遍取口味分布，「对我可口」与「可口」在使用与评估重合时能互相推出。遍取所有语境对，从「对我可口」到「可口」就有反例。

~~~text
∀(C : 𝒰) . (∃(likes : C → Prop) (u, a : C) . likes(u) ∧ ¬likes(a)) ⟶ sameContext(tasteFrame(C), λ(q : TastePhrase) . q = TastePhrase.toMe, TastePhrase.tasty) ∧ sameContext(tasteFrame(C), λ(q : TastePhrase) . q = TastePhrase.tasty, TastePhrase.toMe) ∧ ¬allPairs(tasteFrame(C), λ(q : TastePhrase) . q = TastePhrase.toMe, TastePhrase.tasty)
~~~

**范围**　按第 153–154 页，明说「对我」就取发言人的口味，单用「可口」则取评估人的口味。这里看第 70 页例 33 所涉及的推论。

### 3587

推论　[`tasty_to_me`](../../PhilosophyLean/Assessment.lean#L108)

若有喜欢和不喜欢两种口味，从「对我可口」到「可口」在自评处保真，却未能在所有使用与评估的配对下保真。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ diagonal(personal(likes), assessed(likes)) ∧ ¬absolute(personal(likes), assessed(likes))
~~~

**范围**　取喜欢的语境为使用处，取不喜欢的语境为评估处，便得到例 33 失效的一种配对。这里固定一种解释。

## Yum 回说自己断言过什么

[§§4.1–4.2，第 71–74 页，例 1–2](<https://www.johnmacfarlane.net/reltruth.pdf#page=87>)

> I asserted that licorice is pleasing to my tastes

Yum 喜欢甘草糖，Yuk 讨厌它。设 Yum 直说甘草糖好吃，按两处口味一真一假。若坚持每一命题从哪里评都同值，就得解释两人各自把什么命题归给她。她再说「我断言的是甘草糖合我的口味」，Yuk 听这话时，「我的」仍然指 Yum 的。

### 3588

推论　[`first_report`](../../PhilosophyLean/Assessment.lean#L948)

同一次发言在两处评估，一真一不真。若每处所得都同那一处认为发言人所断言的命题同值，而每个命题的真值都不随评估改变，两处认作发言人所断言的命题就得有别。

~~~text
∀(C, P : 𝒰) (v : C → Prop) (said : C → P) (judge : P → C → Prop) . coordinates(v, said, judge) ⟶ (∀(y, n : C) . v(y) ⟶ ¬v(n) ⟶ (∀(p : P) (a, b : C) . judge(p, a) ↔ judge(p, b)) ⟶ said(y) ≠ said(n))
~~~

**范围**　按第 72–73 页的设想，每一评估处都给这次发言归出一个命题。这是从绝对的命题真值走向内容相对主义的那一步。

### 3589

推论　[`yums_report_of_her_assertion`](../../PhilosophyLean/Assessment.lean#L960)

Yum 判例 1 真，Yuk 判它不真。例 2 报告 Yum 原先所断言的就是她自己理解的那个命题。若两句话各自的真值都跟所归的命题相合，而命题一概不随评估改变真值，那么对原话和转述，两人都得分别归给它不同的命题。

~~~text
∀(C, P : 𝒰) (verdict : C → Prop) (original, report : C → P) (judge : P → C → Prop) (yum, yuk : C) . verdict(yum) ⟶ ¬verdict(yuk) ⟶ coordinates(verdict, original, judge) ⟶ coordinates(λ(a : C) . original(a) = original(yum), report, judge) ⟶ (∀(p : P) (a, b : C) . judge(p, a) ↔ judge(p, b)) ⟶ original(yum) ≠ original(yuk) ∧ report(yum) ≠ report(yuk)
~~~

**范围**　在第 73 页给出的内容相对主义解释里，Yum 所认的原命题是甘草糖合她自己的口味。转述的真假正取决于对原断言归给哪一个命题。

### 3590

推论　[`my_tastes_in_the_report`](../../PhilosophyLean/Assessment.lean#L972)

仍按上条解释两次发言。若转述内容的变化只能来自「我的」改变所指，而从 Yum 和 Yuk 两处听，这个词都指 Yum，就不能再坚持每个命题从哪里评都同值。

~~~text
∀(C, P, A : 𝒰) (verdict : C → Prop) (original : C → P) (refers : C → A) (reportAbout : A → P) (judge : P → C → Prop) (yum, yuk : C) . verdict(yum) ⟶ ¬verdict(yuk) ⟶ coordinates(verdict, original, judge) ⟶ coordinates(λ(a : C) . original(a) = original(yum), λ(a : C) . reportAbout(refers(a)), judge) ⟶ refers(yum) = refers(yuk) ⟶ ¬(∀(p : P) (a, b : C) . judge(p, a) ↔ judge(p, b))
~~~

**范围**　第 74 页指出，把 Yum 口中的「我的」解释为指 Yuk 不合英语用法。这里把转述的其余内容固定，限于这一种改换所指的办法。

## 对着一百名新兵说「你母亲」

[§4.2，第 74 页，例 3](<https://www.johnmacfarlane.net/reltruth.pdf#page=88>)

> one hundred assembled recruits

教官说，若是你母亲知道我会让你吃那么多苦，她绝不会让你来参军。新兵各有自己的母亲，这句话可以逐人各说一件事。一百项都是教官所断言的，每名新兵都可以同意这份清单。

### 3591

例证　[`plural_address`](../../PhilosophyLean/Assessment.lean#L985)

若两名新兵各自听到对自己说的一项内容，两项有别，他们仍可同意军士长断言的全部命题有哪些。每项针对某一新兵的话都在其中，有一项对前一名说而没有对后一名说。

~~~text
∀(P, A : 𝒰) (point : A → P) (x, y : A) . point(x) ≠ point(y) ⟶ ([allSaid : A → P → Prop ≔ λ(x′ : A) (p : P) . ∃(t : A) . point(t) = p] [directed : A → P → Prop ≔ λ(a : A) (p : P) . point(a) = p] (∀(a, b : A) (p : P) . allSaid(a, p) ↔ allSaid(b, p)) ∧ (∀(a : A) (p : P) . directed(a, p) ⟶ allSaid(a, p)) ∧ (∃(p : P) . directed(x, p) ∧ ¬directed(y, p)))
~~~

**范围**　例 3 有一百名新兵。把针对各人的内容汇在一起，就是整次发言所断言的内容。本条只须其中两项不同。

## 白衬衫、午夜航班和布鲁诺·马利的鞋

[§4.2，第 74–76 页，例 4–8 及注 5](<https://www.johnmacfarlane.net/reltruth.pdf#page=89>)

> I didn’t call the shoes fancy

转述安德鲁出门的经过，可以只提白衬衫，也可以只说他几时穿戴好、赶上了哪班飞机。例 7 却添了一句「穿了双很讲究的鞋」。若安德鲁指出「讲究」是转述者的评语，转述者会愿意收回，改说他穿了布鲁诺·马利的鞋。

### 3592

例证　[`andrews_white_shirt_and_his_flight`](../../PhilosophyLean/Assessment.lean#L996)

安德鲁原话的内容既推出穿了白衬衫，又推出十一点左右穿戴好、到了机场、赶上去芝加哥的午夜航班。只要穿了白衬衫仍可能没赶上飞机，这两段摘报的内容就不等值。

~~~text
∀(W : 𝒰) (whiteShirt, dressedAtEleven, wentToAirport, caughtFlight, furtherDetails : W → Prop) . (∃(w : W) . whiteShirt(w) ∧ ¬caughtFlight(w)) ⟶ (∀(w : W) . whiteShirt(w) ∧ dressedAtEleven(w) ∧ wentToAirport(w) ∧ caughtFlight(w) ∧ furtherDetails(w) ⟶ whiteShirt(w) ∧ (dressedAtEleven(w) ∧ wentToAirport(w) ∧ caughtFlight(w))) ∧ ¬(∀(w : W) . whiteShirt(w) ↔ dressedAtEleven(w) ∧ wentToAirport(w) ∧ caughtFlight(w))
~~~

**范围**　例 5 和例 6 各取例 4 的一部分。证明所取的可能情形解释两段话何以不等值。这里只比较转述的内容。

### 3593

推论　[`the_brand_and_the_reporters_description`](../../PhilosophyLean/Assessment.lean#L1011)

安德鲁说了牌子。转述者说鞋很讲究，安德鲁却没有这样说。那么转述中的细节就未必全出自安德鲁。可以退回到一种说法，留下牌子，去掉这句评语，所归给他的全是他说过的。

~~~text
∀(D : 𝒰) (stated, loose : D → Prop) (brand, fancy : D) . stated(brand) ⟶ loose(fancy) ⟶ ¬stated(fancy) ⟶ ¬(∀(d : D) . loose(d) ⟶ stated(d)) ∧ (∃(precise : D → Prop) . precise(brand) ∧ ¬precise(fancy) ∧ (∀(d : D) . precise(d) ⟶ stated(d)))
~~~

**范围**　例 8 明指「讲究」是转述者添的。这里只取鞋的描述。撤回例 7，仍可转述他说穿了布鲁诺·马利的鞋。

## 「人」在侏罗纪初期的外延

[§4.3，第 76 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=90>)

> At the beginning of the Jurassic period

「是人」这个属性在侏罗纪初期不适用于任何东西，在今天适用于几十亿人。「至少有一个人」这个命题的真假也须相对于世界和时间来定。

### 3595

例证　[`humans_in_the_jurassic`](../../PhilosophyLean/Assessment.lean#L1040)

若侏罗纪之初没有人，而今天有人，则「人」在这两个情形的外延不同，「至少有一个人」在前一情形为假，在后一情形为真。

~~~text
∀(I, A : 𝒰) (human : I → A → Prop) (jurassic, today : I) . (∀(x : A) . ¬human(jurassic, x)) ⟶ (∃(x : A) . human(today, x)) ⟶ human(jurassic) ≠ human(today) ∧ ¬(∃(x : A) . human(jurassic, x)) ∧ (∃(x : A) . human(today, x))
~~~

**范围**　第 76 页在两个世界与时间的配对上考察同一个属性。证明只用今天至少有一人这一点。

## 一个语境容许多个求值情形

[§4.3，第 76–78 页，式 9–14](<https://www.johnmacfarlane.net/reltruth.pdf#page=91>)

> all circumstances of evaluation compatible with the context

卡普兰让一个使用语境给定一个世界和时间。麦克法兰为容纳世界重合的情形，把判真条件推广到与语境相容的所有情形。同一做法也适用于谓词。书中就「人」的外延说明给定内容后还要给哪些条件。

### 3594

概念与条件　[`common_iff`](../../PhilosophyLean/Assessment.lean#L1028)

若至少有一个相容情形，要有唯一的共同外延，恰好要求任意两个相容情形给出的外延相同。

~~~text
∀(W, X : 𝒰) (r : W → Prop) (ext : W → X) . (∃(w : W) . r(w)) ⟶ ((∃(x : X) . common(r, ext, x) ∧ (∀(y : X) . common(r, ext, y) ⟶ y = x)) ↔ (∀(w, v : W) . r(w) ⟶ r(v) ⟶ ext(w) = ext(v)))
~~~

**范围**　取一个相容情形读出候选值，就可按式 12 比较其余情形。外延的类型不限于真值。

## 表达式在使用语境中的外延

[§4.3，第 77–78 页，式 9–14](<https://www.johnmacfarlane.net/reltruth.pdf#page=92>)

> the proposition expressed by S

式 13 让句子在语境中的真取决于所表达的命题在该语境中的真。式 14 再就一般表达式的外延作同样的说明。这一步用到式 11、12 对相容情形的量化。

### 3596

推论　[`extension_through_expressed_content`](../../PhilosophyLean/Assessment.lean#L1053)

若一个表达式在给定语境中的这次使用，在每个相容情形都取得它所表达的内容的外延，则说这次使用在该语境有外延 x，等价于说它的内容在该语境有外延 x。

~~~text
∀(C, E, P, I, X : 𝒰) (compatible : C → I → Prop) (content : E → C → P) (extension : P → I → X) (ofUse : E → C → I → X) . (∀(e : E) (u : C) (i : I) . compatible(u, i) ⟶ ofUse(e, u, i) = extension(content(e, u), i)) ⟶ (∀(e : E) (u : C) (x : X) . common(compatible(u), ofUse(e, u), x) ↔ common(compatible(u), extension(content(e, u)), x))
~~~

**范围**　把式 10 和式 12 的量词都限在相容情形中，就得到式 14。取句子、命题和真值分别作表达式、内容和外延，便是式 9、11、13 的情形。

## 「如果现在下雨，就在下雨」

[§4.4，第 78–79 页，例 15](<https://www.johnmacfarlane.net/reltruth.pdf#page=93>)

> If it is raining now, it is raining

使用语境既参与决定表达什么内容，又参与选定求值情形。「现在」取说话时刻。换时刻说话可以换了内容，而在每处用该处自己的时刻求值，整句都真。

### 3597

例证　[`rain_now_and_rain_at_a_time`](../../PhilosophyLean/Assessment.lean#L1081)

若有一个世界在第一处的使用时间下雨，第二处的使用时间没下雨，那么「如果现在下雨，就在下雨」在每一处按使用世界和使用时间都真，两个时刻说这句话得到的内涵却不同。

~~~text
∀(C, W, T : 𝒰) (world : C → W) (time : C → T) (rains : W → T → Prop) (u, v : C) . (∃(w : W) . rains(w, time(u)) ∧ ¬rains(w, time(v))) ⟶ (∀(c : C) . rainConditional(rains, time(c), world(c), time(c))) ∧ rainConditional(rains, time(u)) ≠ rainConditional(rains, time(v))
~~~

**范围**　「现在」定在使用时刻，后件取求值时刻。为说明例 15 的内涵差别，这里按逐点蕴涵计算条件句。

## 奥巴马就职和苏格拉底坐着

[§4.4，第 80–81 页，例 16–17](<https://www.johnmacfarlane.net/reltruth.pdf#page=94>)

> Barack Obama was inaugurated on 20 January 2009

例 16 各次使用都说奥巴马在同一天就职。在他败选的世界说，结果却不真。按时间论，例 17 的「苏格拉底坐着」也可以始终表达同一命题，由使用时间参与决定它的真值。

### 3738

例证　[`the_world_of_obamas_inauguration`](../../PhilosophyLean/Assessment.lean#L1098)

各处说的都是奥巴马在二〇〇九年一月二十日就职，命题在任一世界里的真假依那里的就职事实而定。若在现实世界他如期就职，在一个败选的世界没有就职，那么两次使用分属不同世界，表达的内容相同，前一次真而后一次不真。

~~~text
∀(C, W, P : 𝒰) (world : C → W) (content : C → P) (truth : P → W → Prop) (inaugurated : W → Prop) (actual, lost : C) . (∀(u, v : C) . content(u) = content(v)) ⟶ (∀(c : C) (w : W) . truth(content(c), w) ↔ inaugurated(w)) ⟶ inaugurated(world(actual)) ⟶ ¬inaugurated(world(lost)) ⟶ world(actual) ≠ world(lost) ∧ content(actual) = content(lost) ∧ truth(content(actual), world(actual)) ∧ ¬truth(content(lost), world(lost))
~~~

**范围**　例 16 的日期已经给定。使用世界影响求值，句子所说的事始终相同。

## 卡普兰的时态算子论证

[§4.5.1，第 82–84 页，K1–K4](<https://www.johnmacfarlane.net/reltruth.pdf#page=96>)

> Joe will bake a cake

卡普兰把「将」看作作用于内容的算子。要看它给「乔烤蛋糕」添了什么，就把这项内容移到后来的时刻求值。麦克法兰指出，即使论证成立，时间坐标也还可能从失忆者林根斯的自我定位、情景记忆等处获得支持。

### 3598

推论　[`will_joe_bake_a_cake`](../../PhilosophyLean/Assessment.lean#L1110)

给定时刻之后还有时间。若「乔将烤蛋糕」按此后有某一时刻乔烤蛋糕来解释，且在该处同「乔烤蛋糕」真值有别，就不能让后一句的内容在一切时刻同值。

~~~text
∀(T : 𝒰) (later : T → T → Prop) (bakes : T → Prop) (t : T) . (∃(s : T) . later(t, s)) ⟶ ¬((∃(s : T) . later(t, s) ∧ bakes(s)) ↔ bakes(t)) ⟶ ¬(∀(r, s : T) . bakes(r) ↔ bakes(s))
~~~

**范围**　这是卡普兰论证中 K3 的一个情形。先有 K1、K2 对时态和算子所作用的内容的解释。移时算子是可以支持引入时间坐标的一项理由。

## 信念的准确性与给定情形下的真

[§4.5.2，第 84–88 页，参看第 92 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=100>)

> the base of the Eiffel Tower

弗雷格强调思想本身不随时间变。麦克法兰说明，函数本身不变，仍可在不同时间取不同值。至于信念内容是否完整，他让萨姆把地点和时刻说得很准，再看他的信念是否准确还同哪一个世界有关。

### 3599

例证　[`sam_at_the_eiffel_tower`](../../PhilosophyLean/Assessment.lean#L1125)

萨姆相信二〇〇五年二月二十二日当地正午埃菲尔铁塔脚下气温是零摄氏度。若这项信念在各次持有时都有这一真值条件，而在一个使用世界气温正好如此，在另一个却不然，则两次所信的内容在任一给定世界都同值，各自放回所处世界，前一次准确，后一次不准确。

~~~text
∀(C, W : 𝒰) (world : C → W) (freezing : W → Prop) (belief : C → W → Prop) (u, v : C) . (∀(c : C) (w : W) . belief(c, w) ↔ freezing(w)) ⟶ freezing(world(u)) ⟶ ¬freezing(world(v)) ⟶ (∀(w : W) . belief(u, w) ↔ belief(v, w)) ∧ belief(u, world(u)) ∧ ¬belief(v, world(v))
~~~

**范围**　地点与时间都已写进内容。为了显示仍需哪一个世界的气温，证明设两处在这一点上有别。

### 3739

推论　[`fixing_the_world_in_the_content`](../../PhilosophyLean/Assessment.lean#L1139)

在上条的气温条件下，原来两项内容逐世界同值，第二次信念不准确，第一次所信的事也未必然为真。若把「在这个世界」一并写进所信的内容，第一次那句话就在哪个世界求值都真，两次的内涵也有了差别。

~~~text
∀(C, W : 𝒰) (world : C → W) (freezing : W → Prop) (belief : C → W → Prop) (u, v : C) . (∀(c : C) (w : W) . belief(c, w) ↔ freezing(w)) ⟶ freezing(world(u)) ⟶ ¬freezing(world(v)) ⟶ (∀(w : W) . belief(u, w) ↔ belief(v, w)) ∧ ¬belief(v, world(v)) ∧ ¬(∀(w : W) . belief(u, w)) ∧ (∀(w : W) . inThisWorld(world, freezing, u, w)) ∧ ¬(∀(w : W) . inThisWorld(world, freezing, u, w) ↔ inThisWorld(world, freezing, v, w))
~~~

**范围**　佩里的区分用到两种判断。原信念是否准确，关乎持有信念的世界。在任一情形给原内容求真，看的是该情形的天气。改说「在这个世界」，内容才特指持有信念的世界。

## 用发言处的标准看《蒙娜丽莎》

[§4.6，第 88–89 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=102>)

> The Mona Lisa is beautiful

按非指示语境主义，内容中不必指明发言人的审美标准。同一命题相对于世界和标准取真值。一次使用供给这两个坐标，便能评定这次使用，毋须再问评估人在什么处境。

### 3600

例证　[`the_mona_lisa_by_the_users_standard`](../../PhilosophyLean/Assessment.lean#L1155)

若在同一世界，照前一处使用的审美标准《蒙娜丽莎》很美，照后一处的标准却不美，那么世界与标准都由使用处给定时，前一次使用真，后一次不真，任换评估处也一样。

~~~text
∀(C, W, S : 𝒰) (world : C → W) (standard : C → S) (beautiful : W → S → Prop) (u, v : C) . world(u) = world(v) ⟶ beautiful(world(u), standard(u)) ⟶ ¬beautiful(world(u), standard(v)) ⟶ ¬varies(artAtUse(world, standard, beautiful)) ∧ (∀(a : C) . artAtUse(world, standard, beautiful, u, a) ∧ ¬artAtUse(world, standard, beautiful, v, a))
~~~

**范围**　非指示语境主义保留同一内容。它在一对世界和标准上取值，使用语境给出这两个坐标。

## 泰德对《蒙娜丽莎》的评语

[§4.7，第 90–91 页，式 18–21](<https://www.johnmacfarlane.net/reltruth.pdf#page=104>)

> made yesterday by Ted

泰德昨天说《蒙娜丽莎》很美。今天我们评这次发言，两套条款都取他发言的世界。式 20 取我们评估时的标准，式 21 取他使用时的标准。两套条款都列有使用和评估两个语境。

### 3601

例证　[`ted_and_the_assessor_of_his_assertion`](../../PhilosophyLean/Assessment.lean#L1175)

若在泰德昨天发言的世界里，这幅画合他的标准，却不合今天评估者的标准，式 20 和 21 在各次自评时仍同值。今天回评这次断言，取使用者标准为真，取评估者标准不真，后一办法就使这次使用的真值随评估改变。

~~~text
∀(C, W, S : 𝒰) (world : C → W) (standard : C → S) (beautiful : W → S → Prop) (ted, today : C) . beautiful(world(ted), standard(ted)) ⟶ ¬beautiful(world(ted), standard(today)) ⟶ (∀(u : C) . artAtUse(world, standard, beautiful, u, u) ↔ artAtAssessment(world, standard, beautiful, u, u)) ∧ artAtUse(world, standard, beautiful, ted, today) ∧ ¬artAtAssessment(world, standard, beautiful, ted, today) ∧ varies(artAtAssessment(world, standard, beautiful))
~~~

**范围**　两个条款都保留泰德发言的世界。第 90 页说要按哪一处的标准看《蒙娜丽莎》，证明为显示差别另设两项标准下结果相反。

### 3602

推论　[`unused_assessor`](../../PhilosophyLean/Assessment.lean#L121)

若须遍取的求值情形只随使用语境而定，那么给定内容在这些情形中是否处处为真，就不随评估而变。

~~~text
∀(C, W : 𝒰) (range : C → W → Prop) (p : W → Prop) . ¬varies(post(λ(u, x : C) . range(u), p))
~~~

**范围**　按式 21，世界和审美标准都取自使用处。改换评估处，式 18 要遍取的情形原封未动。

## 命题本身对评估敏感

[§4.7，第 91–92 页，式 22–23](<https://www.johnmacfarlane.net/reltruth.pdf#page=106>)

> the proposition that licorice is tasty

回到本章第一例，真值相对主义者可以处处承认 Yum 断言的是同一件事。这个命题从不同处境评估，会依评估者的口味取得不同真值。麦克法兰用佩里的区分说明，按此说法，断言是否准确也没有系于某一种特定的口味。

### 3740

推论　[`one_proposition_about_licorice`](../../PhilosophyLean/Assessment.lean#L1187)

「甘草糖可口」处处表达同一命题。若它真恰在评估者喜欢这种滋味时，Yum 喜欢而 Yuk 不喜欢，那么从两处评同一次使用，所归的内容相同，前一处真，后一处不真。随评估变动真值的是这个命题本身。

~~~text
∀(C, P : 𝒰) (expresses : C → C → P) (truth : P → Claim(C)) (licorice : P) (likes : C → Prop) (u, yum, yuk : C) . (∀(v, a : C) . expresses(v, a) = licorice) ⟶ (∀(v, a : C) . truth(licorice, v, a) ↔ likes(a)) ⟶ likes(yum) ⟶ ¬likes(yuk) ⟶ expresses(u, yum) = expresses(u, yuk) ∧ truth(expresses(u, yum), u, yum) ∧ ¬truth(expresses(u, yuk), u, yuk) ∧ varies(truth(licorice))
~~~

**范围**　按式 22 由内容的真假取得句子的真假。第 92 页用这个例子说明真值相对主义如何解释例 1。

### 3741

推论　[`no_particular_taste_of_the_assertion`](../../PhilosophyLean/Assessment.lean#L1205)

同一次断言是否准确，处处按评估者的口味判定。若有两种评估口味，一种喜欢而另一种不喜欢，就没有一种特定口味能给出这次断言从各处评估是否准确的全部结果。

~~~text
∀(C, S : 𝒰) (taste : C → S) (pleases : S → Prop) (accurate : Claim(C)) (u, a, b : C) . (∀(v, c : C) . accurate(v, c) ↔ pleases(taste(c))) ⟶ pleases(taste(a)) ⟶ ¬pleases(taste(b)) ⟶ ¬(∃(s : S) . ∀(c : C) . accurate(u, c) ↔ pleases(s))
~~~

**范围**　第 92 页回用佩里的「关乎」一词。非指示语境主义让断言的准确性关乎发言人的口味。真值相对主义容许依据不同口味评估这同一次断言。

## 一元真谓词的外延

[§4.8，第 93–94 页及注 27–28](<https://www.johnmacfarlane.net/reltruth.pdf#page=107>)

> the set of propositions that are true at e

麦克法兰把日常的一元真谓词放入要说明的语言。在每个求值情形，先给出该谓词在那里适用于哪些命题，再看「Φ 这个命题为真」同 Φ 的等值如何在每一对语境都得到保证。

### 3603

推论　[`equivalence_at_compatible_circumstances`](../../PhilosophyLean/Assessment.lean#L1236)

若一元谓词「真」在各情形的外延恰含在那里为真的命题，「这个命题」又在各情形都指 p，则任取使用和评估两个语境，等值式在所有相容情形都成立。在这一对语境中，说 p 为真与 p 本身也同值。

~~~text
∀(C, W, P : 𝒰) (compatible : C → C → W → Prop) (truth : P → W → Prop) (inExtension : W → P → Prop) (denotes : W → P) (p : P) . (∀(w : W) (q : P) . inExtension(w, q) ↔ truth(q, w)) ⟶ (∀(w : W) . denotes(w) = p) ⟶ (∀(u, a : C) . post(compatible, λ(w : W) . inExtension(w, denotes(w)) ↔ truth(p, w), u, a) ∧ (post(compatible, λ(w : W) . inExtension(w, denotes(w)), u, a) ↔ post(compatible, truth(p), u, a)))
~~~

**范围**　注 28 对「Φ 这个命题」采用严格指称。先逐情形给出谓词外延，再用式 18 遍取所有相容情形。注 27 把语义悖论留在讨论之外。

### 3742

推论　[`truth_ascription_follows_the_proposition`](../../PhilosophyLean/Assessment.lean#L1253)

沿用上条对一元真谓词和命题指称的解释。若 p 经重评会改变真值，那么说 p 为真的句子也随评估改变真值。

~~~text
∀(C, W, P : 𝒰) (compatible : C → C → W → Prop) (truth : P → W → Prop) (inExtension : W → P → Prop) (denotes : W → P) (p : P) . (∀(w : W) (q : P) . inExtension(w, q) ↔ truth(q, w)) ⟶ (∀(w : W) . denotes(w) = p) ⟶ varies(post(compatible, truth(p))) ⟶ varies(post(compatible, λ(w : W) . inExtension(w, denotes(w))))
~~~

**范围**　例 9、10 把这一步用在甘草糖上。两句话在每一对语境都同值，换评估处时便一起变。

## 牛顿－史密斯论证中一次使用的内涵

[§4.9，第 94–96 页，N1–N7、N2†、N4†](<https://www.johnmacfarlane.net/reltruth.pdf#page=109>)

> the tensed proposition that Socrates is sitting

「我现在在这里」和「他当时在那里」两个句型的成真条件有别，恰当的两次使用却可说同一件事。麦克法兰把真值条件改读成一次使用的内涵，以此保留 N2†，再检验从真值差异推到内涵差异的 N4†。

### 3743

反例　[`socrates_sitting_in_two_uses`](../../PhilosophyLean/Assessment.lean#L1274)

若苏格拉底在 Ψ 的使用时刻坐着，在 Θ 的使用时刻却不坐着，就有逐时同值的两个内涵，在 Ψ 使用为真，在 Θ 使用不真。两次的使用时间必有别。

~~~text
∀(C, T : 𝒰) (time : C → T) (sitting : Intension(T)) (psi, theta : C) . sitting(time(psi)) ⟶ ¬sitting(time(theta)) ⟶ (∃(p, q : Intension(T)) . sameIntension(p, q) ∧ trueAsUsed(time, p, psi) ∧ ¬trueAsUsed(time, q, theta)) ∧ time(psi) ≠ time(theta)
~~~

**范围**　内涵两次都取「苏格拉底坐着」的同一时间函数。这里固定世界，按 N4† 的读法检验该推论。

## 两次使用各从原处评估

[§4.9，第 96 页，N4‡](<https://www.johnmacfarlane.net/reltruth.pdf#page=110>)

> as used at and assessed from

把「在 Ψ」解释为「从 Ψ 评估」，麦克法兰在 N4‡ 里取了两对语境。第一句在 Ψ 使用并从 Ψ 评估，第二句在 Θ 使用并从 Θ 评估。两次自评所取的情形可以有别。

### 3604

反例　[`the_two_self_assessments_in_N4`](../../PhilosophyLean/Assessment.lean#L1289)

若同一内涵在 Ψ 使用并从 Ψ 评估所选的情形中为真，在 Θ 使用并从 Θ 评估所选的情形中不真，那么这两个自评位置可以有相同内涵和不同真值。两对语境所选的情形有别。

~~~text
∀(C, I : 𝒰) (select : C → C → I) (p : Intension(I)) (psi, theta : C) . p(select(psi, psi)) ⟶ ¬p(select(theta, theta)) ⟶ (∃(q, r : Intension(I)) . sameIntension(q, r) ∧ trueAsUsedAndAssessed(select, q, psi, psi) ∧ ¬trueAsUsedAndAssessed(select, r, theta, theta)) ∧ select(psi, psi) ≠ select(theta, theta)
~~~

**范围**　N4‡ 两次都把使用和评估放在同一处，再将两处作比较。每对语境选一个情形。这里依第 96 页保留两个自评位置。

## 达米特的火星人所懂得的胜局

[§5.1，第 98–100 页，式 1 及注 2–3](<https://www.johnmacfarlane.net/reltruth.pdf#page=113>)

> one aims to avoid reaching a “winning” position

火星人能从合法的走法、将军和有无解将办法来认出胜局，却以为下棋要避免达到这些局面。达米特把同一想法用于语言。即便知道哪些句子在哪些场合为真，还须懂得人们用这些句子作断言时，真起怎样的作用。

### 3605

例证　[`dummetts_martian_and_checkmate`](../../PhilosophyLean/Assessment.lean#L1301)

火星人认得白方获胜的局面，即合法走到的、黑王受将又无合法解将办法的局面。若这些局面是白方按惯例所求的目标，火星人却以为应当避免，且确有这种局面，他就能正确认出一处胜局，却把下棋所求的目标弄错了。

~~~text
∀(B : 𝒰) (legallyReached, check, escape, martianWin, conventionalAim, martianAim : B → Prop) . (∀(b : B) . martianWin(b) ↔ legallyReached(b) ∧ check(b) ∧ ¬escape(b)) ⟶ (∀(b : B) . legallyReached(b) ∧ check(b) ∧ ¬escape(b) ⟶ conventionalAim(b)) ⟶ (∀(b : B) . martianWin(b) ⟶ ¬martianAim(b)) ⟶ (∃(b : B) . legallyReached(b) ∧ check(b) ∧ ¬escape(b)) ⟶ (∃(b : B) . martianWin(b) ∧ conventionalAim(b) ∧ ¬martianAim(b)) ∧ conventionalAim ≠ martianAim
~~~

**范围**　第 98–99 页用胜局的定义说明还需懂得获胜在棋局中有什么作用。注 2 区别惯常目标和某位棋手的实际意图。

## 断言的真规则

[§5.2，第 101–102 页，图 5.1，参看第 103 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=115>)

> assert that p only if p is true at c

在语境 c，只有 p 在 c 为真才可断言 p。麦克法兰区分构成这种行动的规则和礼貌、证据、审慎、切题等方面的要求。违反前一条仍算作出了断言，正如网球发球可以犯规。

### 3606

概念与条件　[`reflexivePermissionSatisfies`](../../PhilosophyLean/Assessment.lean#L1326)

若在自评为真时一律给出断言许可，这套许可就满足反身真规则。

~~~text
∀(C : 𝒰) (p : Claim(C)) . satisfiesTruthRule(p, reflexivePermission(p))
~~~

**范围**　这是单取这一条必要条件所容许的最大许可范围。原书另列礼貌、证据、审慎和切题等规范。

## 真规则里的评估语境

[§5.3，第 103–104 页及注 9–11](<https://www.johnmacfarlane.net/reltruth.pdf#page=117>)

> some/all/most contexts

第一条建议让断言受哪条规则约束也随评估而变。第二条在规则内量化到某些、所有或多数评估语境。第三条指定反身评估，取发言人作断言时所处的语境。

### 3607

推论　[`truth_at_some_and_at_every_assessment`](../../PhilosophyLean/Assessment.lean#L1338)

若同一次使用从一处评为真，从另一处评为不真，就满足「在某处真」，不满足「在每处真」。若断言获准必须在每处真，这一次就不能获准。

~~~text
∀(C : 𝒰) (p : Claim(C)) (permit : C → Prop) (u, a, b : C) . p(u, a) ⟶ ¬p(u, b) ⟶ (∀(c : C) . permit(c) ⟶ everyAssessment(p, c)) ⟶ someAssessment(p, u) ∧ ¬everyAssessment(p, u) ∧ ¬permit(u)
~~~

**范围**　第 104 页认为要求在某处真太容易，要求处处真又会排除这样的使用。「多数处」另有怎样计数的问题。满足某处真这一项必要条件还未给足断言许可。

## 用 T 的原处自评来构造 T\*

[§5.3，第 104–106 页，T\* 的构造及表 5.1–2](<https://www.johnmacfarlane.net/reltruth.pdf#page=118>)

> Construction of T

T\* 每次都给出 T 在这句话使用时自评所得的结果。这样会消去重评带来的变化，同时保住反身真规则所涉及的全部位置。

### 3744

概念与条件　[`projectionAgreesOnDiagonal`](../../PhilosophyLean/Assessment.lean#L1353)

T\* 在使用与评估重合的每一处，都与 T 同值。

~~~text
∀(C : 𝒰) (p : Claim(C)) (c : C) . reflexiveProjection(p, c, c) ↔ p(c, c)
~~~

**范围**　按第 104 页的定义，T\* 取 T 原处自评的结果。

### 3745

概念与条件　[`projectionIgnoresAssessment`](../../PhilosophyLean/Assessment.lean#L1359)

同一次使用无论从哪两处评估，T\* 都给同一结果。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a, b : C) . reflexiveProjection(p, u, a) ↔ reflexiveProjection(p, u, b)
~~~

**范围**　两次都取原处自评，所以原有的评估敏感性在 T\* 中消失。

### 3608

推论　[`same_constraints_on_assertion_in_the_projection`](../../PhilosophyLean/Assessment.lean#L1366)

任给一种断言许可的安排，它在 T 下满足反身真规则，当且仅当在 T\* 下也满足。T\* 对同一次使用从哪里评都同值。

~~~text
∀(C : 𝒰) (p : Claim(C)) (permit : C → Prop) . (satisfiesTruthRule(p, permit) ↔ satisfiesTruthRule(reflexiveProjection(p), permit)) ∧ ¬varies(reflexiveProjection(p))
~~~

**范围**　原规则只把自评为真列作许可的必要条件。两种理论在每个自评位置都相合，因而给许可的约束完全相同。

## 重评杰克原来的断言和现在说它真

[§5.3，第 106–107 页，表 5.1–2、例 5](<https://www.johnmacfarlane.net/reltruth.pdf#page=121>)

> What Jake said

同一人前两次喜欢甘草糖，第三次不喜欢。表 5.1 与表 5.2 对第一处的断言到第三处怎样评判有不同结果。若第三处再说「杰克当时说的是真的」，这句话本身有新的使用处。

### 3609

例证　[`what_jake_said_is_true`](../../PhilosophyLean/Assessment.lean#L1378)

同一个人在前两个时刻喜欢甘草糖，第三个时刻不喜欢。按 R，任取使用处，从前两处评都真，从第三处评不真。按 C，任取评估处，头两次使用都真，第三次使用不真。到第三处回评杰克第一处的发言，R 判不真，C 判真。此刻另说「杰克当时说的是真的」并从此处评估，两说却都判不真。

~~~text
∀(C : 𝒰) (likes : C → Prop) (first, second, third : C) . likes(first) ⟶ likes(second) ⟶ ¬likes(third) ⟶ (∀(u : C) . assessed(likes, u, first) ∧ assessed(likes, u, second) ∧ ¬assessed(likes, u, third)) ∧ (∀(a : C) . personal(likes, first, a) ∧ personal(likes, second, a) ∧ ¬personal(likes, third, a)) ∧ ¬assessed(likes, first, third) ∧ personal(likes, first, third) ∧ ¬monadicTrue(assessed(likes), third, third) ∧ ¬monadicTrue(personal(likes), third, third)
~~~

**范围**　表 5.1 的变化按列，表 5.2 的变化按行。例 5 的一元真谓词用于杰克所断言的命题。这次说它真，本身又是一次新的使用。

## 撤回言语行为所解除的承诺

[§5.4，第 108–109 页及注 15–16](<https://www.johnmacfarlane.net/reltruth.pdf#page=122>)

> one disavows the assertoric commitment

收回问题可免去听者的回答义务，收回提议可撤去曾给的许可。撤回断言则解除了那次发言的承诺。发言人即便仍以为真，也可因不愿再让别人凭自己这句话行事而收回它。

### 3746

推论　[`retracting_disavows_commitment`](../../PhilosophyLean/Assessment.lean#L1417)

撤回断言，原来的承诺已不再有效。若答复质疑的义务和听者据此援引的资格各自都要以这项承诺仍在为条件，两者都随之解除。

~~~text
∀(standing, answerable, reliance : Prop) . ¬standing ⟶ (answerable ⟶ standing) ⟶ (reliance ⟶ standing) ⟶ EffectsUndone(answerable, reliance)
~~~

**范围**　只涉及源于这项承诺的义务和资格。听者得知撤回以前已经据此行事，原说话人还可能负有道德责任。

### 3747

推论　[`reliance_before_notice`](../../PhilosophyLean/Assessment.lean#L1457)

若听者在得知撤回以前曾凭这次断言行事，凭此行事的资格又以那次承诺仍在为条件，现时承诺一经解除，听者就失去这份资格，此前确有过的援引仍在。

~~~text
∀(T : 𝒰) (before : T → T → Prop) (relied, entitled, standing : T → Prop) (heard, now : T) . (∃(t : T) . before(t, heard) ∧ relied(t)) ⟶ (∀(t : T) . entitled(t) ⟶ standing(t)) ⟶ ¬standing(now) ⟶ ¬entitled(now) ∧ (∃(t : T) . before(t, heard) ∧ relied(t))
~~~

**范围**　麦克法兰把界线放在听者得知撤回的时候。这里保留此前的行动，是否还须负道德责任另论。

### 3611

推论　[`withdrawal_while_still_believing`](../../PhilosophyLean/Assessment.lean#L1467)

若撤回解除那次断言的承诺，由那次断言而来的答辩义务又以承诺仍在为条件，在发言人收回某次断言而仍信其内容时，就有一项他仍信其内容、却已解除承诺和答辩义务的发言。

~~~text
∀(I : 𝒰) (believes, withdrew, committed, owesReply : I → Prop) . (∀(i : I) . withdrew(i) ⟶ ¬committed(i)) ⟶ (∀(i : I) . owesReply(i) ⟶ committed(i)) ⟶ (∃(i : I) . believes(i) ∧ withdrew(i)) ⟶ (∃(i : I) . believes(i) ∧ ¬committed(i) ∧ ¬owesReply(i))
~~~

**范围**　第 109 页说的是仍以为真。不愿再负答辩义务是这里给出的一个理由。证明以实际撤回为条件。

## 作出和撤回同一次断言

[§5.4，第 108–109 页及注 15–16](<https://www.johnmacfarlane.net/reltruth.pdf#page=123>)

> the fault lies in omission

作断言时，过失在断言了不真的话。到应当撤回时，过失在没有收回。原来说话时的情形决定用哪一次发言作对象，考虑撤回的场合才给出现时评估的位置。

### 3610

概念与条件　[`making_and_failing_to_withdraw`](../../PhilosophyLean/Assessment.lean#L1425)

已作的断言原处自评为真，重评时不真，迄今尚未收回。那么说出它时没有犯下断言不真的话这一过失。现在却已满足须撤回的条件，而且尚未撤回。

~~~text
∀(C : 𝒰) (p : Claim(C)) (made, withdrawn : Prop) (u, a : C) . made ⟶ p(u, u) ⟶ ¬p(u, a) ⟶ ¬withdrawn ⟶ ¬(made ∧ ¬p(u, u)) ∧ Required(p, made ∧ ¬withdrawn, u, a) ∧ ¬withdrawn
~~~

**范围**　第 109 页把两种过失分别落在作出不真的断言和未按要求收回旧断言上。这里只到要求撤回的时刻，是否履行还要看下文的行动。

## 从现在看原来那一次使用

[§5.4，第 108–109 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=123>)

> some specific speech act

撤回总指向某次言语行为。麦克法兰由此说明，两处语境各有用处。要看的是原来所断言的命题按原使用语境、从现在评估是否为真。

### 3612

推论　[`a_retraction_targets_an_earlier_act`](../../PhilosophyLean/Assessment.lean#L1479)

某次断言仍在，原使用处自评为真，从当前处评估不真。用原语义就满足撤回条件，若把评估一律换回原使用处，就不满足。这次发言的使用语境必与当前评估语境有别。

~~~text
∀(I, C : 𝒰) (claim : I → Claim(C)) (atUse : I → C) (standing : I → Prop) (i : I) (a : C) . standing(i) ⟶ claim(i, atUse(i), atUse(i)) ⟶ ¬claim(i, atUse(i), a) ⟶ Required(claim(i), standing(i), atUse(i), a) ∧ ¬Required(PhilosophyLean.Assessment.TruthNorms.reflexiveProjection(claim(i)), standing(i), atUse(i), a) ∧ atUse(i) ≠ a
~~~

**范围**　第 109 页以撤回总指向某次既往发言为据。使用语境由那次发言给定，评估语境由考虑撤回的场合给定。

## 乔伊十岁爱吃鱼条

[§5.4，第 109–110 页及注 17](<https://www.johnmacfarlane.net/reltruth.pdf#page=123>)

> ten-year-old Joey

十岁的乔伊说鱼条好吃，二十岁已不喜欢。非指示语境主义也可以让他现在认为「鱼条好吃」这个命题是假的，却把十岁时那次断言的准确性系于当时的口味。真值相对主义让撤回旧话取决于现时口味。

### 3613

例证　[`diagonal_agreement_off_diagonal_retraction`](../../PhilosophyLean/Assessment.lean#L1435)

十岁时喜欢鱼条，二十岁时不喜欢了。当年的肯定在原处自评，按两种读法都真。若还没收回，按评估时的口味重评便须收回，按发言时的口味重评就没有触发这条规则。

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ personal(likes, early, early) ∧ assessed(likes, early, early) ∧ Required(assessed(likes), ⊤, early, late) ∧ ¬Required(personal(likes), ⊤, early, late)
~~~

**范围**　第 109 页注 17 还让乔伊现在判断「鱼条可口」这个命题为假。判当年那次断言失准，还须看重评它时怎样选取口味。

### 3622

例证　[`assertion_and_retraction`](../../PhilosophyLean/Assessment.lean#L133)

原来喜欢、现在不喜欢，若同一次断言还未收回，则按使用和按评估选取口味，两种读法原处自评都真，只有按评估时口味回看旧话会触发撤回条件。

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ personal(likes, early, early) ∧ assessed(likes, early, early) ∧ triggersRetraction(assessed(likes), early, late, ⊤) ∧ ¬triggersRetraction(personal(likes), early, late, ⊤)
~~~

**范围**　这里用基本定义给出第 3613 项的结果，供第 3548 项区别表态和断言。原来的承诺仍在，所以可以谈论撤回它的义务。

## 杰克叔叔会来吃午饭

[§5.4，第 110 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=124>)

> Uncle Jack has broken his leg

当初有充分证据说杰克叔叔要来吃午饭。萨莉姨妈说他摔断了腿，他来吃饭已不大可能。于是收回了原话。麦克法兰用这个例子解释，撤回一项断言的人仍可以认为当时作断言合乎情理。

### 3614

推论　[`lunch_evidence_and_reasonable_assertion`](../../PhilosophyLean/Assessment.lean#L1446)

若当时的充分根据使这次断言合理，作出合理的断言便无可指摘，起初有这样的根据，后来已失去，并且确实收回了原话，那么在有别于撤回时的一个时刻，有过一次无可指摘而现已撤回的断言。

~~~text
∀(C : 𝒰) (goodGrounds, reasonable, atFault : C → Prop) (withdraw : C → C → Prop) (early, late : C) . (∀(u : C) . goodGrounds(u) ⟶ reasonable(u)) ⟶ (∀(u : C) . reasonable(u) ⟶ ¬atFault(u)) ⟶ goodGrounds(early) ⟶ ¬goodGrounds(late) ⟶ withdraw(early, late) ⟶ (∃(u : C) . u ≠ late ∧ withdraw(u, late) ∧ ¬atFault(u))
~~~

**范围**　姨妈来电说杰克叔叔摔断了腿，他来吃午饭已不大可能。失去原有根据和实际收回是例中给出的两件事。这里没有推算来不来的真值。

## 拒斥萨曼莎昨天的发言

[§5.5，第 110–111 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=124>)

> Samantha

拒斥针对萨曼莎昨天作断言那件事。假使增设这条拒斥规则，它在所给条件下准许拒斥，撤回规则在相应条件下却要求发言者收回自己的旧话。第 111 页明说本书没有另采拒斥规则。

### 3615

反例　[`permission_does_not_require_withdrawal`](../../PhilosophyLean/Assessment.lean#L1491)

旧断言尚未撤回，按原使用处从现在评估不真。即使每项义务都伴有许可，仍可安排一套许可和义务，在每个评估处满足所提的拒斥规则，现在也准许拒斥，却不满足撤回规则。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a : C) (live : Prop) . live ⟶ ¬p(u, a) ⟶ (∃(may, owe : C → Prop) . (∀(c : C) . ¬p(u, c) ⟶ may(c)) ∧ (∀(c : C) . owe(c) ⟶ may(c)) ∧ may(a) ∧ ¬(∀(c : C) . Required(p, live, u, c) ⟶ owe(c)))
~~~

**范围**　按第 111 页的设想，撤回是拒斥自己的旧话。让不真时准许拒斥，处处都不强制，就在原话仍有效的这个评估处违反了撤回规则。作者在本书中未另采拒斥规则。

### 3616

概念与条件　[`same_act_in_rejection_and_retraction`](../../PhilosophyLean/Assessment.lean#L1502)

若按书中的提议把撤回看成拒斥自己先前作出的断言，那么对已经拒斥了某次旧断言的人，这一拒斥算作撤回，恰在那次断言出自他本人时。

~~~text
∀(I, A : 𝒰) (speaker : I → A) (reject : A → I → Prop) (retract : A → I → Prop) . (∀(x : A) (i : I) . retract(x, i) ↔ reject(x, i) ∧ speaker(i) = x) ⟶ (∀(i : I) (x : A) . reject(x, i) ⟶ (retract(x, i) ↔ speaker(i) = x))
~~~

**范围**　第 110 页所指的是萨曼莎昨天作断言这件事。这里的每一项都表示一次先前的发言。第 111 页的解释是有条件采用的。

## 彩票和「你怎么知道」

[§5.6，第 111–114 页，例 6–7](<https://www.johnmacfarlane.net/reltruth.pdf#page=126>)

> lottery

即便这张彩票果真不中，也未必有资格相信自己能断言它不中。第 112 页明确把这个较弱的判断同不许断言分开。第 113 页再问，受到知识方面的质疑能否直接认定断言以知识为构成规范。

### 3748

例证　[`lottery_and_belief_about_permission`](../../PhilosophyLean/Assessment.lean#L1513)

若彩票实际落空，而证据尚未排除中奖，便有一套符合真规则的许可，在实际结果下准许断言不中，却没有在证据尚容许的每个结果下都准许。

~~~text
∀(W : 𝒰) (openOnEvidence, loses : W → Prop) (actual : W) . loses(actual) ⟶ (∃(w : W) . openOnEvidence(w) ∧ ¬loses(w)) ⟶ (∃(permit : W → Prop) . (∀(w : W) . permit(w) ⟶ loses(w)) ∧ permit(actual) ∧ ¬(∀(w : W) . openOnEvidence(w) ⟶ permit(w)))
~~~

**范围**　第 112 页式 6 讲凭这些根据该相信什么。这里以所有未排除的结果都许可来检验断言许可有无保证，例中取真规则容许的最大许可。未把这一检验当作「相信」的定义。

### 3617

推论　[`second_conjunct_and_entitlement`](../../PhilosophyLean/Assessment.lean#L1524)

若相信而且有资格这样信就须知道，说话人承认自己不知道 p，便排除了有资格地相信 p。倘若他确实信 p，就没有资格这样信。

~~~text
∀(believes, entitled, knows : Prop) . (believes ⟶ entitled ⟶ knows) ⟶ ¬knows ⟶ ¬(believes ∧ entitled) ∧ (believes ⟶ ¬entitled)
~~~

**范围**　式 7 的后半句是「但我不知道 p」。麦克法兰在信念的知识规范下考察这项让步对前半句的影响。实际相信仍是一项独立条件。

## 知识的事实性和反身知识规则

[§5.6，第 113–114 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=127>)

> the factivity of “knows”

若 p 在某一评估处不真，在那里就不能说发言人知道 p。麦克法兰让知识归属本身也可以随评估改变，并仿照反身真规则改写断言的知识规则。

### 3618

推论　[`factivity_across_assessments`](../../PhilosophyLean/Assessment.lean#L1533)

固定同一次使用，若每处评估都要求知道 p 就有 p，在甲处评为知道，在乙处 p 不真，则甲处 p 真，乙处评为不知道，知识归属不能处处保持甲处的值。

~~~text
∀(C : 𝒰) (knows, p : Claim(C)) (u, a, b : C) . (∀(c : C) . knows(u, c) ⟶ p(u, c)) ⟶ knows(u, a) ⟶ ¬p(u, b) ⟶ p(u, a) ∧ ¬knows(u, b) ∧ ¬(∀(c : C) . knows(u, c) ↔ knows(u, a))
~~~

**范围**　原段借事实性说明「知道」也可随评估而变。推导用到至少有一处知道。单给 p 随评估而变，知识归属还可能处处不成立。

### 3619

推论　[`reflexive_knowledge_requires_reflexive_truth`](../../PhilosophyLean/Assessment.lean#L1543)

若获准作断言要求在使用处自评为知道，知道在每对语境下又都要求其内容为真，就只有在使用处自评为真时才获准作断言。

~~~text
∀(C : 𝒰) (permit : C → Prop) (knows, p : Claim(C)) . (∀(c : C) . permit(c) ⟶ knows(c, c)) ⟶ (∀(u, a : C) . knows(u, a) ⟶ p(u, a)) ⟶ (∀(c : C) . permit(c) ⟶ p(c, c))
~~~

**范围**　第 114 页给出知识规则的反身形式，供采用这条规则的读者沿用。书中随后采用反身的真规则与撤回规则。

## 沿路留下的旗子与手中的旗子

[§§5.7–8，第 114–117 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=129>)

> Alberto

阿尔贝托沿路插旗，换了心意须回头收旗。贝尔纳多只把手上一面改写。信念改变常只涉及现时状态，撤回旧断言却要找到先前那件事。

### 3749

例证　[`jim_refuses_a_fresh_assertion`](../../PhilosophyLean/Assessment.lean#L1552)

若吉姆那次断言仍在案，这次已不愿再说，便有两种可能的行动。可以让旧承诺继续有效，也可以另行收回。两者都保留他眼下不愿再说这一点。

~~~text
∀(I : 𝒰) (live : I → Prop) (i : I) (willing : Prop) . live(i) ⟶ ¬willing ⟶ (∃(takesBack : I → Prop) . ¬willing ∧ (live(i) ∧ ¬takesBack(i))) ∧ (∃(takesBack : I → Prop) . ¬willing ∧ ¬(live(i) ∧ ¬takesBack(i)))
~~~

**范围**　第 115 页说吉姆再次被问到番茄。更新后仍在案指更新前在案且这次没有收回。麦克法兰还说到保持融贯的要求，这里只记录行动。

### 3620

概念与条件　[`flags_after_the_change`](../../PhilosophyLean/Assessment.lean#L1563)

若一面旧旗只在没有取回时仍留原地，那么写着薇奥拉的旧旗一面也没留下，恰在每一面这样的旗都已取回时。

~~~text
∀(I : 𝒰) (viola, picked : I → Prop) . (∀(i : I) . ¬(viola(i) ∧ ¬picked(i))) ↔ (∀(i : I) . viola(i) ⟶ picked(i))
~~~

**范围**　阿尔贝托沿路插了许多面旗。这里逐面记取回，正向用经典反证。贝尔纳多手里只有一面，改写了就够了。

## 信念以真为目标

[§5.7，第 116 页及注 24–25](<https://www.johnmacfarlane.net/reltruth.pdf#page=130>)

> truth is a norm for belief

信念以真为目标，所信的命题在相信者当时的语境里自评为真，便达到了这个目标。说真是信念的规范，就是要求相信者只信在这个意义上真的命题。

### 3750

概念与条件　[`belief_rule_on_the_projection`](../../PhilosophyLean/Assessment.lean#L1576)

给定一套相信许可。若只要求获准相信的内容在当处使用、当处评估为真，那么这套许可符合原表的要求，恰在它符合一律按使用处自评的表的要求时。

~~~text
∀(C : 𝒰) (p : Claim(C)) (mayBelieve : C → Prop) . (∀(c : C) . mayBelieve(c) ⟶ p(c, c)) ↔ (∀(c : C) . mayBelieve(c) ⟶ TruthNorms.reflexiveProjection(p, c, c))
~~~

**范围**　式中两项规范所读的值由定义相同。把信念看作持续的状态以及为什么没有另一次收回行为，见此前第 115 页。

## 全部内容都不随评估改变时

[§5.8，第 117 页，回看 §5.4](<https://www.johnmacfarlane.net/reltruth.pdf#page=131>)

> if all contents are assessment-invariant

第 117 页用断言的诸种解释说明，若一切内容的真值都不随评估改变，增列评估处所得到的规范判断便和从前一致。第 108 页的撤回规则可以单独作这项比较。

### 3621

推论　[`retraction_for_invariant_contents`](../../PhilosophyLean/Assessment.lean#L1585)

若每项内容从任何地方评估都与原处自评同值，给定的撤回义务安排满足按现处重评的规则，恰在它满足只按原处自评的规则时。两条规则都限于尚未撤回的断言。

~~~text
∀(I, C : 𝒰) (p : I → Claim(C)) (use : I → C) (live : I → Prop) (owe : I → C → Prop) . (∀(i : I) (u, a : C) . p(i, u, a) ↔ p(i, u, u)) ⟶ ((∀(i : I) (a : C) . Required(p(i), live(i), use(i), a) ⟶ owe(i, a)) ↔ (∀(i : I) (a : C) . live(i) ∧ ¬p(i, use(i), use(i)) ⟶ owe(i, a)))
~~~

**范围**　第 117 页把结论说到全部规范预测。这里只证撤回规则。对断言规则和假设另加的拒斥规则，见 Assess.lean。

## 持有异议和当面争论

[第六章起首及 §6.1，第 118–120 页，式 1–4](<https://www.johnmacfarlane.net/reltruth.pdf#page=133>)

> ancient Greeks

彼此不认识也能意见相左。双方看法一致，却可能因误会或代另一方立论而争执。作者于是把分析对象收窄到某人同处在特定语境中的某一态度或发言之间的关系。

### 3623

推论　[`disagreement_before_contact`](../../PhilosophyLean/Assessment.lean#L1602)

若同对方争论须知道有对方，按书中叙述，古希腊人和古印度人在还不相知时对死者的处置已有不同态度，就有态度相左而没有在争论的情形。

~~~text
∀(A : 𝒰) (differs, disputes, aware : A → A → Prop) (greeks, indians : A) . (∀(x, y : A) . disputes(x, y) ⟶ aware(x, y)) ⟶ differs(greeks, indians) ⟶ ¬aware(greeks, indians) ⟶ (∃(x, y : A) . differs(x, y) ∧ ¬disputes(x, y))
~~~

**范围**　式中沿用原例的叙述，未另作史实考证。第 119 页另举因误会而争论的情形，论证只取前一项。

## 语境和持有态度的人

[§6.1，第 120 页，式 3–4](<https://www.johnmacfarlane.net/reltruth.pdf#page=134>)

> a context includes the agent

式 3 说到一个人在某一语境所持的态度。式 4 保留那个语境，态度的持有者也就已经确定，无须再把他单列出来。

### 3624

概念与条件　[`context_supplies_the_agent`](../../PhilosophyLean/Assessment.lean#L1612)

固定态度描述和语境。若所说的持有者就是该语境中的行动者，指明有这样一位持有者而同其态度有分歧，等同于直接把语境给出的人代入。

~~~text
∀(A, H, C : 𝒰) (agent : C → A) (d : A → A → H → C → Prop) (x : A) (h : H) (c : C) . (∃(y : A) . y = agent(c) ∧ d(x, y, h, c)) ↔ d(x, agent(c), h, c)
~~~

**范围**　从式 3 到式 4，省去的是对持有者的另一次指称。语境仍在，态度一项也可代入对葡萄果冻味道的厌恶。

## 两种态度的兼持与原有冲突

[§6.2，第 121–122 页及注 4–5](<https://www.johnmacfarlane.net/reltruth.pdf#page=135>)

> banker

要不改主意而连同对方的态度一起持有，内容和态度方式都得考虑。作者从银行家例转到律师的陈词、气象预报员的信度和对鲍勃的喜恶。

### 3751

推论　[`incoherence_already_present`](../../PhilosophyLean/Assessment.lean#L1624)

若融贯的态度集合不能同时包含互相冲突的两项，而现有态度中已有这样一对，那么在保留原有各项时，添入任何态度所得的整体都不融贯。

~~~text
∀(H : 𝒰) (holds : H → Prop) (conflict : H → H → Prop) (coherent : (H → Prop) → Prop) . (∀(s : H → Prop) (a, b : H) . coherent(s) ⟶ s(a) ⟶ s(b) ⟶ ¬conflict(a, b)) ⟶ (∃(a, b : H) . holds(a) ∧ holds(b) ∧ conflict(a, b)) ⟶ (∀(h : H) . ¬coherent(λ(t : H) . holds(t) ∨ t = h))
~~~

**范围**　第 121 页注 4 指出，按增添后的整体判定，会连同旧冲突无关的新态度也算进去。证明取已有一对冲突的情形。

### 3625

例证　[`counsel_and_their_beliefs`](../../PhilosophyLean/Assessment.lean#L1636)

若当事人有罪这一判断有可能成立，两位律师各主张无罪和有罪，两项陈词不能同真。若二人私下都相信有罪，这两项信念的内容可以同真。

~~~text
∀(W : 𝒰) (guilty : W → Prop) . (∃(w : W) . guilty(w)) ⟶ ¬(∃(w : W) . ¬guilty(w) ∧ guilty(w)) ∧ (∃(w : W) . guilty(w) ∧ guilty(w))
~~~

**范围**　第 121 页注 5 把针对态度的考察引到陈词上。这里只把无罪读作有罪的否定，检查所列内容能否同时成立。

## 两位天气预报员对明天下雨的信度

[§6.2，第 122 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=136>)

> Ned could not adopt Ted’s attitude

第四频道的内德给明天下雨的信度是 0.7。第五频道的特德给 0.8。二人都觉得明天很可能下雨，可要接受特德的信度，内德还得改变自己原来的信度。

### 3752

例证　[`adopting_a_precise_credence`](../../PhilosophyLean/Assessment.lean#L1649)

若内德和特德对明天下雨的信度分别为十分之七和十分之八，并且两者在这里都算很有可能，那么二人都判断很有可能，却没有一个精确信度能同时等于两人的数值。

~~~text
∀(A : 𝒰) (tenths : A → ℕ) (likely : ℕ → Prop) (ned, ted : A) . tenths(ned) = 7 ⟶ tenths(ted) = 8 ⟶ likely(7) ⟶ likely(8) ⟶ likely(tenths(ned)) ∧ likely(tenths(ted)) ∧ ¬(∃(n : ℕ) . n = tenths(ned) ∧ n = tenths(ted))
~~~

**范围**　第 122 页的两项数值都用十分位记。这里只要求同一时刻对同一件事给出一个信度，没有设定从多大数值起就应全信。

## 简喜欢鲍勃，萨拉讨厌他

[§6.2，第 122 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=136>)

> Jane likes Bob, but Sarah hates him

简和萨拉对鲍勃的看法可以完全一致。麦克法兰仍在喜恶上承认一种分歧，两种态度不能融贯地兼持。

### 3626

推论　[`attitudes_toward_bob`](../../PhilosophyLean/Assessment.lean#L1662)

若简喜欢鲍勃，萨拉厌恶鲍勃，两人关于他的信念逐项一致，而且在所考察的融贯立场中不能兼有这两种态度，那么没有一项关于他的信念是简有而萨拉没有的，喜爱与厌恶却分属不同的持有者。

~~~text
∀(A, P : 𝒰) (likes, hates : A → Prop) (believes : A → P → Prop) (jane, sarah : A) . likes(jane) ⟶ hates(sarah) ⟶ (∀(p : P) . believes(jane, p) ↔ believes(sarah, p)) ⟶ (∀(x : A) . ¬(likes(x) ∧ hates(x))) ⟶ ¬(∃(p : P) . believes(jane, p) ∧ ¬believes(sarah, p)) ∧ (∃(x, y : A) . likes(x) ∧ hates(y) ∧ x ≠ y)
~~~

**范围**　把原段所说的实践上的不融贯列为兼持的限制。信念所及的范围限于关于鲍勃的命题。

## 分吃纸杯蛋糕，兼持愿望与分别如愿

[§6.3，第 123–125 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=138>)

> cupcake

阿尔文和梅尔文各想吃掉整个蛋糕。梅格只想吃糖霜，佩格只想吃糕体。将「想吃」的内容放在行动者的位置上读，能否由同一主体兼持，和两位当事人能否都如愿，有不同答案。

### 3627

概念与条件　[`whole_cupcake`](../../PhilosophyLean/Assessment.lean#L1679)

若糖霜和糕体各给一位食客，能让两项吃整只的要求都得到满足，恰在两项要求所指的是同一位食客时。

~~~text
∀(A : 𝒰) (x, y : A) . (∃(f, c : A) . Whole(x, f, c) ∧ Whole(y, f, c)) ↔ x = y
~~~

**范围**　第 124 页先按「吃掉那只蛋糕」来写阿尔文和梅尔文的欲望。糖霜和糕体各一份，吃整只就得两份都归自己。

### 3753

概念与条件　[`frosting_only_and_cake_only`](../../PhilosophyLean/Assessment.lean#L1693)

若糖霜和糕体各给一位食客，能让前一位只吃糖霜、后一位只吃糕体，恰在两人有别时。

~~~text
∀(A : 𝒰) (x, y : A) . (∃(f, c : A) . FrostingOnly(x, f, c) ∧ CakeOnly(y, f, c)) ↔ x ≠ y
~~~

**范围**　梅格只要糖霜，佩格只要糕体。「只」还排除了另一份。把两项都放到同一位食客身上时，这个限制就会起作用。

### 3628

推论　[`shifting_the_eaters`](../../PhilosophyLean/Assessment.lean#L1708)

取两位不同的食客。两次要整只，放在同一位身上便可满足，分属两位就不能都满足。只要糖霜与只要糕体，放在同一位身上无法满足，分属两位就可以都满足。

~~~text
∀(A : 𝒰) (x, y : A) . x ≠ y ⟶ Together(Whole, Whole, x, x) ∧ ¬Together(Whole, Whole, x, y) ∧ ¬Together(FrostingOnly, CakeOnly, x, x) ∧ Together(FrostingOnly, CakeOnly, x, y)
~~~

**范围**　按这一段用不定式表达的欲望内容，这里借同一位能否同时如愿来检验能否兼持。第 124 页另有把姓名写进内容的读法，换中心时谁吃就不跟着变了。

## 三明治例中的信念主体和时间

[§6.4，第 125–128 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=139>)

> sandwich

安迪相信自己在吃，大卫相信自己没吃。两项带中心的信念不能由同一人同期照单全收，却可分别准确。再把大卫的话放到三点，改成一小时前没人在吃，就会指到安迪两点的情形。

### 3629

推论　[`sandwiches_at_two_centers`](../../PhilosophyLean/Assessment.lean#L1721)

若当时安迪在吃三明治，大卫没吃，就有两个不同的中心分别使「我正在吃」和「我没在吃」成立，却没有一个中心能使两项同时成立。

~~~text
∀(A : 𝒰) (eats : A → Prop) (andy, david : A) . eats(andy) ⟶ ¬eats(david) ⟶ (∃(x, y : A) . x ≠ y ∧ eats(x) ∧ ¬eats(y)) ∧ ¬(∃(z : A) . eats(z) ∧ ¬eats(z))
~~~

**范围**　时间和世界固定，所换的是「我」所指的人。两项信念的准确性分别取各自语境的行动者。

### 3754

例证　[`earlier_hour_in_the_second_belief`](../../PhilosophyLean/Assessment.lean#L1733)

有一种安排，安迪三点在吃，两点没人吃。没有一种安排，安迪两点在吃，两点又没人吃。

~~~text
∀(A : 𝒰) (andy : A) . (∃(eats : A → ℕ → Prop) . eats(andy, 3) ∧ (∀(x : A) . ¬eats(x, 2))) ∧ ¬(∃(eats : A → ℕ → Prop) . eats(andy, 2) ∧ (∀(x : A) . ¬eats(x, 2)))
~~~

**范围**　大卫三点相信「一小时前没人在吃」，说到的正是两点。把「我正在吃」也放在三点，两项可以同真。把第一项放回安迪原来的两点，结果便改变了。

## 大卫昨天相信「我在吃三明治」

[§6.4，第 126–127 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=140>)

> the content believed by David yesterday

从我此刻看，「我在吃三明治」这个带中心的命题为假。要判大卫昨天持有这项信念是否准确，中心须取当时的大卫。

### 3631

推论　[`davids_belief_yesterday`](../../PhilosophyLean/Assessment.lean#L1767)

若大卫昨天当时在吃，评估者现在没吃，那么「我正在吃」不能对所有人和时间都取同一真值。两处中心也不能在人和时间上都相同。

~~~text
∀(A, T : 𝒰) (eats : A → T → Prop) (david, assessor : A) (thenTime, now : T) . eats(david, thenTime) ⟶ ¬eats(assessor, now) ⟶ ¬(∀(x, y : A) (t, s : T) . eats(x, t) ↔ eats(y, s)) ∧ ¬(david = assessor ∧ thenTime = now)
~~~

**范围**　第 126–127 页以昨天的大卫为中心判断那次信念是否准确。重用同一内容说眼下的自己，所取中心已经改变。

## 本来就不可能准确的信念

[§6.4，第 126 页及注 11](<https://www.johnmacfarlane.net/reltruth.pdf#page=140>)

> anti-reflexive

作者暂把排除关系留作初始概念。若后项自己就不可能准确，单问两项能否都准确，会把毫不相关的前项也算作排除它。

### 3630

推论　[`impossible_accuracy_in_every_circumstance`](../../PhilosophyLean/Assessment.lean#L1744)

若没有一种可能情形使后一项准确，任给前一项，就没有让两者都准确的可能情形。

~~~text
∀(W : 𝒰) (b : W → Prop) . ¬(∃(w : W) . b(w)) ⟶ (∀(a : W → Prop) . ¬(∃(w : W) . a(w) ∧ b(w)))
~~~

**范围**　给定后一项本来就不可能准确，结果便与前一项无关。因此，第 126 页没有用这种模态条件来定义排除。

### 3755

推论　[`common_enlargement_of_precluding_attitudes`](../../PhilosophyLean/Assessment.lean#L1754)

若排除关系对称、不自反，并且在第一项增添别项后仍保持，那么原来彼此排除的两项不能同有一项，既算作前者的扩充，又算作后者的扩充。

~~~text
∀(A : 𝒰) (precludes, extendsByAdding : A → A → Prop) . (∀(x, y : A) . precludes(x, y) ⟶ precludes(y, x)) ⟶ (∀(x : A) . ¬precludes(x, x)) ⟶ (∀(x, y, z : A) . precludes(x, y) ⟶ extendsByAdding(z, x) ⟶ precludes(z, y)) ⟶ (∀(x, y : A) . precludes(x, y) ⟶ ¬(∃(z : A) . extendsByAdding(z, x) ∧ extendsByAdding(z, y)))
~~~

**范围**　这是据第 126 页注 11 所列性质作的推论。若同一组合对两端都算扩充，先扩充一端，再用对称性扩充另一端，就得到自我排除。哪些组合可以这样使用，须看所选的论域。

## 简和琼各自所在的世界

[§6.4，第 128 页及注 13](<https://www.johnmacfarlane.net/reltruth.pdf#page=142>)

> in June’s world Mars does have just one moon

在简的世界里火星有两颗卫星。在琼的世界里它只有一颗。两个信念不能在一处兼信，各自在本人的世界却都准确。麦克法兰在这里还交代了把世界与时间类比引起的疑虑。

### 3632

例证　[`mars_in_two_circumstances`](../../PhilosophyLean/Assessment.lean#L1780)

按第 128 页的设想，这个世界里火星有两颗卫星，另一个世界里有一颗。两个数目可分别在不同的世界算对，放在同一世界就不能都对。

~~~text
∀(W : 𝒰) (moons : W → ℕ) (here, there : W) . moons(here) = 2 ⟶ moons(there) = 1 ⟶ (∃(w, v : W) . w ≠ v ∧ moons(w) = 2 ∧ moons(v) = 1) ∧ ¬(∃(w : W) . moons(w) = 2 ∧ moons(w) = 1)
~~~

**范围**　简和琼各自的信念关涉不同世界。作者说这段直觉很难稳定。这里仅核对计数和求值的世界。

## 世界和口味在准确性条件中的位置

[§6.5，第 129–130 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=143>)

> the taste of the agent

三说都承认 Yum 所信的是甘草糖可口。客观主义给定世界就能定真值，非指示语境主义和相对主义还要给定口味。两说在判断信念准确时所取的口味有别。麦克法兰分别考虑从同一处评两人和让两人各在原处评自己。

### 3636

推论　[`divergent_accuracy`](../../PhilosophyLean/Assessment.lean#L145)

若 Yum 喜欢、Yuk 不喜欢，从任一处用评估人的口味来评，两人的肯定与否定不能同时准确。各在自己原处评却都准确。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(a : C) . ¬(assessed(likes, y, a) ∧ ¬assessed(likes, n, a))) ∧ assessed(likes, y, y) ∧ ¬assessed(likes, n, n)
~~~

**范围**　第 126 页留下了「排除」的确切含义，这里只推同一处不能都准确。

### 3633

推论　[`three_accounts_of_licorice`](../../PhilosophyLean/Assessment.lean#L1796)

Yum 和 Yuk 在同一个世界，按两人各自的口味，一人评为可口，一人评为不可口。若真值全由世界决定，两个相反的判断不能都准确。若采用同一评估者的口味，也不能都准确。用 Yum 的口味评 Yuk 所处世界，甘草糖仍可口，反过来评就不可口，两人口味有别。

~~~text
∀(C, W, G : 𝒰) (world : C → W) (taste : C → G) (plain : W → Prop) (tasty : W → G → Prop) (yum, yuk : C) . world(yum) = world(yuk) ⟶ tasty(world(yum), taste(yum)) ⟶ ¬tasty(world(yuk), taste(yuk)) ⟶ ¬(plain(world(yum)) ∧ ¬plain(world(yuk))) ∧ (∀(a : C) . ¬(tasty(world(yum), taste(a)) ∧ ¬tasty(world(yuk), taste(a)))) ∧ tasty(world(yuk), taste(yum)) ∧ ¬tasty(world(yum), taste(yuk)) ∧ taste(yum) ≠ taste(yuk)
~~~

**范围**　三说都承认「甘草糖可口」这个内容。客观主义只看世界，另两说还看口味。非指示语境主义按各自说话时的口味评，便能让两项判断都准确。

## 准确性不随评估改变的情形

[§6.5，第 129–130 页，参看 §6.8](<https://www.johnmacfarlane.net/reltruth.pdf#page=144>)

> because accuracy is absolute

在客观主义解释下，既往判断从哪里评都一样准确或一样不准确。在这种条件下，给两项判断各取自己的评估位置，能否都准确的结果也不变。

### 3640

推论　[`invarianceTest`](../../PhilosophyLean/Assessment.lean#L2792)

若两项判断各自都不随评估而变，有一处能把两者都评为准确，当且仅当各自回到原处评都准确。

~~~text
∀(C : 𝒰) (p, q : Claim(C)) (u, v : C) . fixedExtension(p) ⟶ fixedExtension(q) ⟶ ((∃(a : C) . p(u, a) ∧ q(v, a)) ↔ p(u, u) ∧ q(v, v))
~~~

**范围**　从共同评估移回各处，或把第二项移到第一项的评估位置，都只用准确性不变这一条件。

## 「我喜欢」与「我不信你说的」

[§6.6，第 130–131 页，例 6–7](<https://www.johnmacfarlane.net/reltruth.pdf#page=145>)

> What you’re saying is false!

Yum 可以指出甘草糖的某些特点，试着改变 Yuk 的口味。「我喜欢」和「我讨厌」也能这样争论。可是 Yuk 直接答「不」，或用代词回指对方说过的内容，似乎还得有信念上的分歧。

### 3634

推论　[`avowals_about_licorice`](../../PhilosophyLean/Assessment.lean#L1811)

若 Yum 喜爱甘草糖，Yuk 厌恶它，同一融贯立场又不能兼有这两种态度，那么有人喜欢、有人厌恶可以同属一个情形，两种态度却不能由同一立场兼持。

~~~text
∀(A : 𝒰) (likes, hates : A → Prop) (yum, yuk : A) . likes(yum) ⟶ hates(yuk) ⟶ (∀(x : A) . ¬(likes(x) ∧ hates(x))) ⟶ (∃(x, y : A) . likes(x) ∧ hates(y)) ∧ ¬(∃(x : A) . likes(x) ∧ hates(x))
~~~

**范围**　作者说明语境论也能容纳这一点。式 6 用「不」应答是否自然，式 7 怎样回指对方所说的内容，都还要另外解释。

## 德萨所说的共同口味预设

[§6.6，第 131–132 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=145>)

> presupposition of shared taste

若 Yum 所说的仅仅是她自己喜欢，Yuk 关于两人口味相合的预设就能解释他为什么难以照单全收。这种说明能否适用于每一场争论，取决于当事人对彼此口味已经知道些什么。

### 3637

概念与条件　[`accepting_yums_personal_report`](../../PhilosophyLean/Assessment.lean#L2753)

若 Yuk 原来认定两人对甘草糖同好同恶，后来接受 Yum 说她自己喜欢，又仍认定自己不喜欢，修订后保留的每一种可能都在原来的范围之外。只要还有可能留下，他便已放弃原来那项认定。

~~~text
∀(W : 𝒰) (before, after, yumLikes, yukLikes : W → Prop) . (∀(w : W) . before(w) ⟶ (yumLikes(w) ↔ yukLikes(w))) ⟶ (∀(w : W) . after(w) ⟶ yumLikes(w) ∧ ¬yukLikes(w)) ⟶ (∃(w : W) . after(w)) ⟶ (∀(w : W) . after(w) ⟶ ¬before(w)) ∧ ¬(∀(w : W) . after(w) ⟶ (yumLikes(w) ↔ yukLikes(w)))
~~~

**范围**　这是德萨为通常的语境主义提出的解释。麦克法兰接着让两人都知道彼此的饮食口味向来大不相同，原来的争论仍然很自然。

## 对方的信念准确与他所信的是真的

[§6.6，第 132 页及注 16](<https://www.johnmacfarlane.net/reltruth.pdf#page=146>)

> acknowledge that Yum’s belief is accurate

非指示语境主义把甘草糖可口当作 Yum 相信、Yuk 不信的同一个命题。两人可以各自信得准确，Yuk 仍须放弃自己的一个信念才能接受 Yum 所信的内容。

### 3635

推论　[`disagreement_quantifiers`](../../PhilosophyLean/Assessment.lean#L1832)

按使用处的口味，Yum 的肯定和 Yuk 的否定从哪里评都各自准确。按评估处的口味，两项在同一评估下无法都准确，各自回到原处评仍都准确。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(a : C) . personal(likes, y, a) ∧ ¬personal(likes, n, a)) ∧ (∀(a : C) . ¬(assessed(likes, y, a) ∧ ¬assessed(likes, n, a))) ∧ assessed(likes, y, y) ∧ ¬assessed(likes, n, n)
~~~

**范围**　第 132 页认为非指示语境主义已经能说明不能兼信。至于能否都准确，还要看语义学怎样定下评估所用的口味。

### 3638

概念与条件　[`acknowledging_accuracy_without_accepting_the_content`](../../PhilosophyLean/Assessment.lean#L2766)

按使用处的口味，Yuk 可以承认 Yum 的信念准确，自己却不能说她所信的是真的。若按评估处的口味，Yuk 从自己的立场连她那项信念准确也不能承认。在同一处肯定内容为真，就不能仍给它否定的评语。

~~~text
∀(C : 𝒰) (likes : C → Prop) (yum, yuk : C) . likes(yum) ⟶ ¬likes(yuk) ⟶ personal(likes, yum, yuk) ∧ ¬TruthNorms.monadicTrue(personal(likes), yuk, yuk) ∧ ¬assessed(likes, yum, yuk) ∧ (∀(x : C) . TruthNorms.monadicTrue(personal(likes), x, x) ⟶ ¬¬likes(x))
~~~

**范围**　判断原信念准确，所评的是 Yum 当时有的信念。Yuk 说「她所信的是真的」，却是 Yuk 现在使用那个一元真谓词。非指示语境主义给这两次使用各取各的口味。

## Yuk 的反驳与 Yum 的撤回

[§6.6，第 132–133 页，参看 §2.3](<https://www.johnmacfarlane.net/reltruth.pdf#page=147>)

> As long as what she asserted remains true

Yuk 认为 Yum 的话不准确。麦克法兰设想他终于使 Yum 也厌恶甘草糖。原先的喜好若还在，Yuk 从自己的口味作出的批评就还没有把 Yum 带到须收回原话的处境。

### 3563

概念与条件　[`change_not_challenge`](../../PhilosophyLean/Assessment.lean#L1844)

Yum 喜欢而 Yuk 不喜欢时，从 Yuk 处评，Yum 的肯定不准确。从原处评，不触发撤回规则。若原话仍有效，现在触发这条规则的条件就是 Yum 已不再喜欢。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ ¬assessed(likes, y, n) ∧ ¬Required(assessed(likes), ⊤, y, y) ∧ (∀(now : C) . Required(assessed(likes), ⊤, y, now) ↔ ¬likes(now))
~~~

**范围**　最后一句中的现在是 Yum 重新考虑自己原话的时刻。

## 两人都遵守作出和撤回断言的规则

[§6.7，第 133–136 页，表 6.1](<https://www.johnmacfarlane.net/reltruth.pdf#page=149>)

> the Reflexive Truth Rule

麦克法兰把有认识上的根据、内容为真、判断准确、遵守信念和断言的构成性规范分为四义。Yuk 可以认为 Yum 的话不准确，同时承认她说的时候遵守了反身真规则，后来也没有违背撤回规则。

### 3639

推论　[`faultless_under_the_two_rules`](../../PhilosophyLean/Assessment.lean#L2779)

Yum 说甘草糖可口，Yuk 说不可口。在任一共同评估下两句不能都准确。两句在说出时却都满足反身真规则。只要两人的喜恶各自延续到现在，尚未撤回的这两句就都不触发撤回规则。

~~~text
∀(C : 𝒰) (likes : C → Prop) (yum, yuk, nowYum, nowYuk : C) . likes(yum) ⟶ ¬likes(yuk) ⟶ likes(nowYum) ⟶ ¬likes(nowYuk) ⟶ (∀(a : C) . ¬(assessed(likes, yum, a) ∧ ¬assessed(likes, yuk, a))) ∧ assessed(likes, yum, yum) ∧ ¬assessed(likes, yuk, yuk) ∧ ¬Retraction.Required(assessed(likes), ⊤, yum, nowYum) ∧ ¬Retraction.Required(tasteDenial(likes), ⊤, yuk, nowYuk)
~~~

**范围**　按第 134–135 页第三种读法，「无过失」就两条构成性规范说。说话时与考虑撤回时各取当事人当时的立场。信念有无充分根据是书中另列的一义。

## 麝香葡萄酒配甜点和配牛排

[§7.1，第 142–143 页及注 1](<https://www.johnmacfarlane.net/reltruth.pdf#page=156>)

> a particular bottle of Muscatel

阿里和本喝同一瓶酒。阿里配甜点，觉得可口。对本来说，酒的甜味和牛排太不相配。作者列出两种可能受搭配影响的品评对象，一是配着某种食物的酒，二是吃喝时受到其他滋味和气味影响的风味。

### 3641

推论　[`pairing`](../../PhilosophyLean/Assessment.lean#L2809)

若阿里和本口味相同而一个喜欢、一个不喜欢，两人品评的对象就须有别。

~~~text
∀(F, G : 𝒰) (likes : G → F → Prop) (g : G) (dessert, steak : F) . likes(g, dessert) ⟶ ¬likes(g, steak) ⟶ dessert ≠ steak
~~~

**范围**　第 143 页保留了按搭配和按风味理解的两种可能。本章随后按在一定世界和时间每种食物只有一种风味来讲。

## 从中午到下午的那盘意面

[§7.1.2，第 144–146 页，例 1](<https://www.johnmacfarlane.net/reltruth.pdf#page=159>)

> the pasta has hardened

中午说面好吃，三个小时后它已经晒硬，还开始招苍蝇。看原来那句话准不准确，仍取中午的风味。若这时重新对盘中的面作判断，才取它现在的风味。

### 3642

例证　[`pasta`](../../PhilosophyLean/Assessment.lean#L2816)

中午喜欢，口味一直没变，下午却不喜欢这盘面现在的味道。重评午间的话，它仍然为真，无须撤回。现在再说这盘面好吃，结果却不真。

~~~text
∀(C, F, G : 𝒰) (f : C → F) (g : C → G) (L : G → F → Prop) (u, a : C) . L(g(u), f(u)) ⟶ g(u) = g(a) ⟶ ¬L(g(a), f(a)) ⟶ verdict(f, g, L, u, a) ∧ ¬verdict(f, g, L, a, a) ∧ ¬Required(verdict(f, g, L), ⊤, u, a)
~~~

**范围**　口味一直相同，原来喜欢的风味现在仍喜欢。结论另用了不喜欢眼下风味这一条件。

### 3684

推论　[`pasta`](../../PhilosophyLean/Assessment.lean#L1855)

若现在还喜欢中午的风味，已不喜欢眼下的风味，那么中午的话无须撤回，现在重作的肯定不真，两时的风味也有别。

~~~text
∀(C, F : 𝒰) (flavor : C → F) (favors : C → F → Prop) (u, a : C) . favors(a, flavor(u)) ⟶ ¬favors(a, flavor(a)) ⟶ ¬Required(flavorVerdict(flavor, favors), ⊤, u, a) ∧ ¬flavorVerdict(flavor, favors, a, a) ∧ flavor(u) ≠ flavor(a)
~~~

**范围**　在意面例中，只要中午的风味现在仍合口味，就足以判断旧话准确，其他喜好怎样变化都无关。

## Yuk 收回「一点也不好吃」

[§7.1.2，第 146 页，例 2](<https://www.johnmacfarlane.net/reltruth.pdf#page=160>)

> after extended discussion

这里麦克法兰假定经过长时间讨论和进一步品尝，Yuk 开始喜欢上这种食物。他除了改口，还会觉得原先的否定应当收回。Yum 可以认为自己驳倒了他。

### 3643

例证　[`yuk_changes_his_taste`](../../PhilosophyLean/Assessment.lean#L2827)

两人评的是同一种风味，Yum 喜欢，Yuk 不喜欢。从任一处评，两人的肯定与否定不能都准确。Yuk 当时无须收回否定。若他后来也喜欢上这种风味，尚未撤回的否定就须收回，前后口味已有变化。

~~~text
∀(C, F, G : 𝒰) (f : C → F) (g : C → G) (likes : G → F → Prop) (yum, yuk, later : C) . f(yum) = f(yuk) ⟶ likes(g(yum), f(yum)) ⟶ ¬likes(g(yuk), f(yuk)) ⟶ likes(g(later), f(yuk)) ⟶ (∀(a : C) . ¬(verdict(f, g, likes, yum, a) ∧ ¬verdict(f, g, likes, yuk, a))) ∧ ¬PhilosophyLean.Assessment.Retraction.Required(λ(u, a : C) . ¬verdict(f, g, likes, u, a), ⊤, yuk, yuk) ∧ PhilosophyLean.Assessment.Retraction.Required(λ(u, a : C) . ¬verdict(f, g, likes, u, a), ⊤, yuk, later) ∧ g(yuk) ≠ g(later)
~~~

**范围**　后来重评旧话的是 Yuk 自己。只要求他后来在这一种风味上同意 Yum。食物后来变成什么味道与此无关。

## 世界、时间、口味与变量赋值

[§§7.2.1–4，第 149–152 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=165>)

> for all assignments

先在一个索引上给词项、谓词和句子定外延，再从使用语境取世界和时间，从评估语境取口味，遍取变量赋值。否定和合取都在一个索引内先运算，然后才遍取赋值。

### 3644

概念与条件　[`licorice_at_the_selected_index`](../../PhilosophyLean/Assessment.lean#L159)

「甘草糖可口」在一对使用和评估语境下为真，恰在甘草糖属于按使用处世界、使用处时间、评估处口味确定的「可口」的外延时。

~~~text
∀(C, W, T, G, X : 𝒰) (world : C → W) (time : C → T) (taste : C → G) (tasty : W → T → G → X → Prop) (licorice : X) (u, a : C) . (indexedSentence(world, time, taste, λ(w : W) (t : T) (g : G) (_assign : ℕ → X) . tasty(w, t, g, licorice), u, a) ↔ tasty(world(u), time(u), taste(a), licorice))
~~~

**范围**　注 9 暂把甘草糖当作专名。原子句的真取决于这个对象是不是谓词外延的成员。再遍取赋值时，给每个变量都指派甘草糖就有了一组可用的赋值。

### 3645

推论　[`closedNegation`](../../PhilosophyLean/Assessment.lean#L2853)

若在任一世界、时间和口味下，句子的真值都不随赋值改变，那么先逐点否定再遍取赋值，恰好等同于先遍取赋值再取否定。

~~~text
∀(C, W, T, G, X : 𝒰) (w : C → W) (t : C → T) (g : C → G) (p : W → T → G → X → Prop) (x₀ : X) . (∀(i : W) (j : T) (r : G) (x : X) . p(i, j, r, x) ↔ p(i, j, r, x₀)) ⟶ (∀(u, a : C) . close(w, t, g, λ(i : W) (j : T) (r : G) (x : X) . ¬p(i, j, r, x), u, a) ↔ ¬close(w, t, g, p, u, a))
~~~

**范围**　给定一项赋值保证赋值域非空。原文对句子给出遍取赋值的条件。这里把句子不含自由变量的效果写成不随赋值改变。

### 3646

推论　[`conjunction_at_one_index`](../../PhilosophyLean/Assessment.lean#L2863)

合取句在这对语境下为真，恰在两个分句都在这对语境下为真时。

~~~text
∀(C, W, T, G, X : 𝒰) (w : C → W) (t : C → T) (g : C → G) (p, q : W → T → G → X → Prop) (u, a : C) . close(w, t, g, λ(i : W) (j : T) (r : G) (x : X) . p(i, j, r, x) ∧ q(i, j, r, x), u, a) ↔ close(w, t, g, p, u, a) ∧ close(w, t, g, q, u, a)
~~~

**范围**　每次给变量赋值，两分句都取这同一赋值，也取同一世界、时间、口味。对赋值的全称量化可直接分到两个合取项上。

## 约翰讲比尔玩得怎样

[§§7.2.5–6，第 153–156 页，例 9–11](<https://www.johnmacfarlane.net/reltruth.pdf#page=169>)

> How did Bill like the rides

约翰只说旋转木马好玩，水滑梯有点太吓人。听者从玛丽的提问已经知道讲的是比尔。麦克法兰用例 11 补明两处「对比尔」，把要采用的标准放进所说的内容里。

### 3647

例证　[`fun_for_bill`](../../PhilosophyLean/Assessment.lean#L2876)

玛丽问比尔玩得怎样。按例 11 明说的读法，「旋转木马好玩，水滑梯有点太吓人」的两个分句都以比尔为准。固定世界和时间，换评估者的标准也不改变这句合取的真值。

~~~text
∀(W, T, A, G : 𝒰) (standard : W → T → A → G) (funRide, tooScary : W → T → G → Prop) (bill : A) (w : W) (t : T) (g, h : G) . (forRider(standard, funRide, bill, w, t, g) ∧ forRider(standard, tooScary, bill, w, t, g) ↔ funRide(w, t, standard(w, t, bill)) ∧ tooScary(w, t, standard(w, t, bill))) ∧ (forRider(standard, funRide, bill, w, t, g) ∧ forRider(standard, tooScary, bill, w, t, g) ↔ forRider(standard, funRide, bill, w, t, h) ∧ forRider(standard, tooScary, bill, w, t, h))
~~~

**范围**　麦克法兰认为约翰在例 9 里省去的「对比尔」可以由谈话补明。两处修饰语都让谓词改用该时地比尔的标准。证明以这种读法为前提。

## 琼相信这种狗粮对狗可口

[§§7.2.6–7，第 155–158 页，例 10、12](<https://www.johnmacfarlane.net/reltruth.pdf#page=171>)

> tasty to the dog

买狗粮时问哪种最可口，通常想着狗爱吃哪种。拉瑟松借琼的信念说明他给相信关系另设立场位置的理由。麦克法兰则看日常说法把「对狗」放在哪里。

### 3648

推论　[`joans_beliefs_about_dog_food`](../../PhilosophyLean/Assessment.lean#L2888)

若琼相信这种狗粮对狗可口，却不相信这种狗粮可口，那么这两项内容有别。用人与内容之间的二元相信关系，若人和内容全都固定，就无法分别给这两句信念报告配上所需的真值。

~~~text
∀(A, P : 𝒰) (believes : A → P → Prop) (joan : A) (tasty, tastyForDog : P) . believes(joan, tastyForDog) ⟶ ¬believes(joan, tasty) ⟶ tastyForDog ≠ tasty ∧ ¬(∃(p : P) . (believes(joan, p) ↔ believes(joan, tastyForDog)) ∧ (believes(joan, p) ↔ believes(joan, tasty)))
~~~

**范围**　拉瑟松考虑给相信关系再添一个标明立场的论元。麦克法兰让「对狗」进入琼所信的内容。这一例只用琼信什么。

## 「约翰认识到甘草糖可口」

[§7.2.8，第 158 页，例 13](<https://www.johnmacfarlane.net/reltruth.pdf#page=172>)

> John recognizes that licorice is tasty

拉瑟松认为这句话使说话人承诺甘草糖对约翰、对自己都可口。第 158 页先分别沿约翰所信和「认识到」的事实性推出这两点。第 160 页再追问把约翰的判断当作认识还须有什么根据。

### 3685

概念与条件　[`two_commitments_of_recognition`](../../PhilosophyLean/Assessment.lean#L1865)

约翰认识到甘草糖可口，就把它当作真。若这样判断就表明约翰喜欢，再由「认识到」的事实性得到说话人自评时甘草糖可口，便可合推出约翰喜欢、说话人也喜欢。

~~~text
∀(C : 𝒰) (likes : C → Prop) (john, speaker : C) (recognizes, takesTrue : Prop) . (recognizes ⟶ takesTrue) ⟶ (takesTrue ⟶ likes(john)) ⟶ (recognizes ⟶ assessed(likes, speaker, speaker)) ⟶ recognizes ⟶ personal(likes, john, speaker) ∧ personal(likes, speaker, speaker)
~~~

**范围**　从约翰的判断读出喜好，原文明说须排除意外的认知错误。说话人的喜好由事实性和自评条件得出。这是第 158 页先转述的论证，后两页再问何以算获得了认识。

## 约翰关于自己所属群体的误信

[§7.2.8，第 158–159 页及注 18](<https://www.johnmacfarlane.net/reltruth.pdf#page=173>)

> the only member

约翰以为只有自己喜欢甘草糖。若他谈的是在味觉能力上同自己相像的人，他也可以指到一个包括说话人在内的群体。麦克法兰接着看他凭什么相信有关这个群体的那句话。

### 3649

例证　[`the_group_john_takes_to_be_his_alone`](../../PhilosophyLean/Assessment.lean#L2914)

约翰和说话人都属于这个群体，约翰却以为群体中只有自己。他据此形成的群体判断碰巧为真。若循这一根据获得认识要求所据的假定无误，就算有了真信念，他也没有认识到这一点。

~~~text
∀(A : 𝒰) (member : A → Prop) (john, speaker : A) (believesGroup, groupVerdict, recognizesGroup : Prop) . member(john) ⟶ member(speaker) ⟶ speaker ≠ john ⟶ believesGroup ⟶ groupVerdict ⟶ (recognizesGroup ⟶ (∀(x : A) . member(x) ⟶ x = john)) ⟶ ¬(∃(y : A) . ∀(x : A) . member(x) ⟶ x = y) ∧ believesGroup ∧ groupVerdict ∧ ¬recognizesGroup ∧ ¬((believesGroup ∧ groupVerdict) ⟶ recognizesGroup)
~~~

**范围**　群体可以用「在有关的味觉能力上和我相像的人」来指称。约翰知道自己在内，也可能不知道说话人也在内。由所据假定有误推到没有获得认识，用的是麦克法兰对此例所下的认识论判断。

## 作出认识归属所需的口味联系

[§7.2.8，第 158–160 页，例 13](<https://www.johnmacfarlane.net/reltruth.pdf#page=174>)

> John’s tastes track my own

第 160 页把约翰突然喜欢上炸蚱蜢的情形同甘草糖并提。约翰按自己的口味改了判断，从说话人处评，食物是否可口却未因此改变。能把约翰的判断说成认识，还得有理由把约翰的口味同自己的口味联系起来。

### 3756

推论　[`recognition_on_the_tracking_assumption`](../../PhilosophyLean/Assessment.lean#L2901)

先设说话人能作出这项认识归属就须承认约翰喜欢。若在相关风味上约翰喜欢的说话人也喜欢，便能由约翰认识到甘草糖可口推出两人都喜欢。说话人自己若不喜欢，就不能作此归属。

~~~text
∀(F : 𝒰) (johnLikes, speakerLikes, relevant, canAscribe : F → Prop) (licorice : F) . relevant(licorice) ⟶ (∀(f : F) . canAscribe(f) ⟶ johnLikes(f)) ⟶ (∀(f : F) . relevant(f) ⟶ johnLikes(f) ⟶ speakerLikes(f)) ⟶ (canAscribe(licorice) ⟶ johnLikes(licorice) ∧ speakerLikes(licorice)) ∧ (¬speakerLikes(licorice) ⟶ ¬canAscribe(licorice))
~~~

**范围**　第 160 页在 §7.2.8 结尾指出，在口味跟随这一假定下，承诺 a 已经带出 b。这里只取由 a 到 b 的方向。作者对于认识所需的敏感性仍只作粗略说明。

## 每人拿到一些可口的饼干

[§7.2.9，第 160–162 页，例 14–18](<https://www.johnmacfarlane.net/reltruth.pdf#page=175>)

> The green cookies

儿童各领两块绿饼干，成人各领两块红的。若依照成人的口味，儿童就没有拿到可口的饼干。第 161 页有一句说到发出的每一块，例 14 的明写式和下文对例 15 的解释都只要求每人分到一些合口味的。

### 3686

例证　[`green_and_red_cookies`](../../PhilosophyLean/Assessment.lean#L1875)

每个人都是儿童或成人，至少有一名儿童，而且每人都领到了饼干。儿童只拿绿的，喜欢绿的。成人只拿红的，喜欢红的，不喜欢绿的。于是每人都拿到了自己觉得可口的饼干。若按任一成人的口味来评，「每人都拿到可口的饼干」便不成立。

~~~text
∀(P, K : 𝒰) (child, adult : P → Prop) (green, red : K → Prop) (gets, likes : P → K → Prop) . (∃(c : P) . child(c)) ⟶ (∀(x : P) . child(x) ∨ adult(x)) ⟶ (∀(x : P) . ∃(k : K) . gets(x, k)) ⟶ (∀(x : P) (k : K) . gets(x, k) ⟶ (child(x) ⟶ green(k)) ∧ (adult(x) ⟶ red(k))) ⟶ (∀(x : P) (k : K) . child(x) ⟶ green(k) ⟶ likes(x, k)) ⟶ (∀(x : P) (k : K) . adult(x) ⟶ (red(k) ⟶ likes(x, k)) ∧ (green(k) ⟶ ¬likes(x, k))) ⟶ (∀(x : P) . ∃(k : K) . gets(x, k) ∧ likes(x, k)) ∧ (∀(a : P) . adult(a) ⟶ ¬(∀(x : P) . ∃(k : K) . gets(x, k) ∧ likes(a, k)))
~~~

**范围**　原例每人领两块，证明只须各得至少一块，并且所领的全是指定颜色。给成人的读法举反例，只要取一个儿童，看他领到的每一块都是绿的。

### 3650

推论　[`binding_the_recipient_in_tasty_to_x`](../../PhilosophyLean/Assessment.lean#L2933)

先给变量 x 指派人，再给不同的变量 y 指派饼干，x 仍指原先那个人。按例 18，「对 x 可口」就用领饼干者的口味，整句恰说每人都拿到至少一块对自己可口的饼干。

~~~text
∀(X, G : 𝒰) (person, cookie : X → Prop) (gets : X → X → Prop) (taste : X → G) (tasty : G → X → Prop) (a : ℕ → X) (x, y : ℕ) . x ≠ y ⟶ ((∀(p : X) . person(p) ⟶ (∃(k : X) . cookie(k) ∧ tasty(taste(bindValue(bindValue(a, x, p), y, k, x)), bindValue(bindValue(a, x, p), y, k, y)) ∧ gets(bindValue(bindValue(a, x, p), y, k, x), bindValue(bindValue(a, x, p), y, k, y)))) ↔ (∀(p : X) . person(p) ⟶ (∃(k : X) . cookie(k) ∧ tasty(taste(p), k) ∧ gets(p, k))))
~~~

**范围**　量词只改赋值。让口味随领用者变的是修饰语「对 x」。这里推演的是例 18 的明写式，麦克法兰认为例 14 也可用来传达这个内容。

## 去年的甘草糖

[§7.2.10，第 163–165 页，例 19–22、25–28](<https://www.johnmacfarlane.net/reltruth.pdf#page=177>)

> the taste coordinate untouched

过了一年，甘草糖还是那个味道，喜欢的人却不再喜欢了。「一年前」把食物的风味放回一年前来取，仍按今天的口味判断。明说「一年前对我可口」，才要看当时我喜不喜欢。

### 3687

推论　[`constant_flavor`](../../PhilosophyLean/Assessment.lean#L1898)

风味不变，原来喜欢，现在不喜欢。原先说可口，在原处评为真，如今重评不真，原话尚未撤回便须收回。

~~~text
∀(C, F : 𝒰) (flavor : C → F) (favors : C → F → Prop) (u, a : C) . flavor(u) = flavor(a) ⟶ favors(u, flavor(u)) ⟶ ¬favors(a, flavor(a)) ⟶ flavorVerdict(flavor, favors, u, u) ∧ ¬flavorVerdict(flavor, favors, u, a) ∧ Required(flavorVerdict(flavor, favors), ⊤, u, a)
~~~

**范围**　第 165 页把重评例 27 的断言同例 21「甘草糖去年可口」连起来。若都取现在的口味，两项判断相合。

## 若没喝过那么多好酒

[§7.2.11，第 165–166 页，例 30–31 及注 24](<https://www.johnmacfarlane.net/reltruth.pdf#page=180>)

> trained my palate

两句反事实条件句都设想说话人没用许多好酒训练自己的口味。在那个世界里，Two Buck Chuck 这款酒味道照旧。「对我可口」按那里的口味，单说「可口」仍取这里的评估口味。

### 3651

例证　[`two_buck_chuck_without_training`](../../PhilosophyLean/Assessment.lean#L2960)

在最接近的、说话人没有喝过许多更好的酒来训练味觉的世界里，若这款酒的风味照旧，未经训练的口味喜欢它，实际口味却不喜欢它，那么「这酒对我可口」的后件真，「这酒可口」的后件不真，两种口味有别。

~~~text
∀(W, F, G : 𝒰) (wine : W → F) (taste : W → G) (likes : G → F → Prop) (actual, closestUntrained : W) . wine(closestUntrained) = wine(actual) ⟶ ¬likes(taste(actual), wine(actual)) ⟶ likes(taste(closestUntrained), wine(closestUntrained)) ⟶ verdict(wine, taste, likes, closestUntrained, closestUntrained) ∧ ¬verdict(wine, taste, likes, closestUntrained, actual) ∧ taste(closestUntrained) ≠ taste(actual)
~~~

**范围**　例 30 和 31 都转到同一个世界。例 30 的「对我」指令到那里查说话人的口味。例 31 保持实际评估口味。证明从已选好那个世界并给定酒味未变算起。

## 没有感知者的世界

[§7.2.11，第 166 页，例 32，参看第 164 页例 23–24](<https://www.johnmacfarlane.net/reltruth.pdf#page=180>)

> If no sentient beings had ever existed

设想从来没有过能感受滋味的生物。照这套语义学，那里有没有可口的东西，仍取决于那里的某种风味能否讨评估者喜欢。第 164 页先用五十年后的甘草糖说过相近的理由。

### 3652

推论　[`uninhabited`](../../PhilosophyLean/Assessment.lean#L2974)

假定要喜欢某物的风味，能感受它的生物须还活着。若那里没有这类生物活着，便没有谁在那里喜欢这种风味。可若风味同这里一样，正合我们口味，从这里评它便仍然可口。

~~~text
∀(C, F, G, X : 𝒰) (live, likes : C → X → Prop) . (∀(i : C) (x : X) . likes(i, x) ⟶ live(i, x)) ⟶ (∀(f : C → F) (g : C → G) (L : G → F → Prop) (there, here : C) . ¬(∃(x : X) . live(there, x)) ⟶ f(there) = f(here) ⟶ L(g(here), f(here)) ⟶ ¬(∃(x : X) . likes(there, x)) ∧ verdict(f, g, L, there, here))
~~~

**范围**　第 164 页给出活着的条件。例 32 所设的是从来没有过感知者的世界。先选定这个世界，再以一样风味未变、我们喜欢的东西作例子。

## 再看表达主义对肯定前件式的说明

[§7.3.1，第 168–169 页，例 33–35 及注 27，参看第 20–21 页例 31 及注 18](<https://www.johnmacfarlane.net/reltruth.pdf#page=182>)

> other sensibilities than her own

布莱克本把接受「如果赌博不对，帮人赌博也不对」解释成赞成某一类心性。麦克法兰在注 27 追问，若照此说法，接受前提却拒绝结论的人究竟有何不连贯之处。他建议改用反对某一类心性来说明。

### 3553

推论　[`blackburn_on_gambling`](../../PhilosophyLean/Assessment.lean#L1909)

接受「赌博不对」却不接受「帮人赌博不对」，按此说就是反对赌博，却没有反对帮人赌博。照布莱克本对条件句的解释，凡是反对赌博就也反对帮人赌博的心性，自己都赞成，而这类心性都跟自己的有别。若把条件句改释为反对一切反对赌博却不反对帮人赌博的心性，自己反对的就包括自己的心性。

~~~text
∀(S : 𝒰) (againstGambling, againstHelping, approved, disapproved : S → Prop) (own : S) . againstGambling(own) ⟶ ¬againstHelping(own) ⟶ ((∀(s : S) . (againstGambling(s) ⟶ againstHelping(s)) ⟶ approved(s)) ⟶ (∀(s : S) . (againstGambling(s) ⟶ againstHelping(s)) ⟶ approved(s) ∧ s ≠ own)) ∧ ((∀(s : S) . againstGambling(s) ∧ ¬againstHelping(s) ⟶ disapproved(s)) ⟶ disapproved(own))
~~~

**范围**　注 27 的两条读法各有前提。第一条只说赞成哪一类心性。第二条才把所反对的那一类明说出来。

## 同样的品酒口味与不同的酒价判断

[§7.3.1，第 168 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=182>)

> the price of a particular bottle

对「没有一瓶酒既便宜又好喝」意见不一，可以是对某一瓶酒的价格意见不一。麦克法兰用这类判断说明，单看两人喜欢什么滋味还说不清他们对于整句话的态度。

### 3654

推论　[`a_bottle_both_cheap_and_tasty`](../../PhilosophyLean/Assessment.lean#L3008)

两人品酒的口味相同。若按第一人认定的价格，没有一瓶酒既便宜又好喝，那么按第二人的看法有这样的酒，恰在有一瓶两人都觉得好喝、却只有第二人认为便宜的酒时。

~~~text
∀(B : 𝒰) (tasty, cheapFirst, cheapSecond : B → Prop) . (∀(b : B) . ¬(cheapFirst(b) ∧ tasty(b))) ⟶ ((∃(b : B) . cheapSecond(b) ∧ tasty(b)) ↔ (∃(b : B) . tasty(b) ∧ ¬cheapFirst(b) ∧ cheapSecond(b)))
~~~

**范围**　「没有一瓶酒既便宜又好喝」牵涉酒价和喜好。在两人口味相同的条件下，要让价格判断的差异影响整句判断，差异须落在两人都喜欢的酒上。

## 火车与收拾行李的计划

[§7.3.2，第 170–171 页及注 29](<https://www.johnmacfarlane.net/reltruth.pdf#page=185>)

> unless the train has already come

吉巴德用完备的事实判断和完备计划配成一个状态。混合判断会限制两者的搭配。普通判断还有多种可以继续确定的方式，只要两项判断保留某一共同的完备状态，就相容。

### 3653

概念与条件　[`packing_unless_the_train_has_come`](../../PhilosophyLean/Assessment.lean#L2990)

照第 171 页的说法，事实部分表明火车还没来，就计划收拾行李，车已来便不作这项计划。「车没来，又不计划收拾」无从同这个混合判断相容。它与「计划收拾」相容，恰在有一种车还没来的可能、也有一种要收拾的完备计划时。

~~~text
∀(W, H : 𝒰) (arrived : W → Prop) (pack : H → Prop) . (∀(w : W) (h : H) . packUnless(arrived, pack, w, h) ⟶ (¬arrived(w) ⟶ pack(h)) ∧ (arrived(w) ⟶ ¬pack(h))) ∧ ¬(∃(w : W) (h : H) . packUnless(arrived, pack, w, h) ∧ ¬arrived(w) ∧ ¬pack(h)) ∧ ((∃(w : W) (h : H) . packUnless(arrived, pack, w, h) ∧ pack(h)) ↔ (∃(w : W) . ¬arrived(w)) ∧ (∃(h : H) . pack(h)))
~~~

**范围**　一个完备状态由事实与完备计划配成。相容要求有共同的完备状态。逆向推理就用两边分别给出的见证组成一对。

## 亚历克斯喜欢甘草糖的味道

[§7.3.3，第 173–174 页及注 33](<https://www.johnmacfarlane.net/reltruth.pdf#page=188>)

> Alex might find herself

亚历克斯一心要出人头地，却从书上得知只有没受过教育的人才认为甘草糖可口。她喜欢甘草糖的味道，始终不能让自己相信它可口。麦克法兰借此说明，用同样的理由解答两问，还可以有两种心理状态。

### 3688

例证　[`alex_has_reason_to_believe`](../../PhilosophyLean/Assessment.lean#L1924)

假定应该相信甘草糖可口恰在喜欢它的味道时。亚历克斯喜欢，却无法相信它可口。于是她应该这样相信，而实际的相信既不总同喜欢相合，也不总能照着应当相信的去做。

~~~text
∀(A : 𝒰) (likes, oughtBelieve, believes : A → Prop) (alex : A) . (∀(a : A) . oughtBelieve(a) ↔ likes(a)) ⟶ likes(alex) ⟶ ¬believes(alex) ⟶ oughtBelieve(alex) ∧ ¬(∀(a : A) . believes(a) ↔ likes(a)) ∧ ¬(∀(a : A) . oughtBelieve(a) ⟶ believes(a))
~~~

**范围**　麦克法兰让同一理由解答第一人称考虑中的两问。第一项前提是他给出的规范联系。亚历克斯可能有这样的反应，是他另作的心理判断。

## 在不同时刻相信苏格拉底坐着或站着

[§7.3.4，第 175 页及注 35](<https://www.johnmacfarlane.net/reltruth.pdf#page=189>)

> Socrates is sitting

吉巴德以不改主意能否从一种状态进入另一种状态说明分歧。麦克法兰借时间论指出，不能同时持有两项信念，同两人在各自原来的时地意见相左还有距离。回评早先的断言正涉及这种时地差别。

### 3655

例证　[`socrates_sitting_and_standing`](../../PhilosophyLean/Assessment.lean#L3023)

假定苏格拉底不能同时坐着和站着，前时坐着，后时站着。这就必须是两个时刻。两项内容无从同刻为真，前时相信他坐着、后时相信他站着，却可从哪里评都准确。若前时还断言了他坐着，后时也不因此触发撤回。

~~~text
∀(T : 𝒰) (sits, stands : T → Prop) (first, second : T) . (∀(t : T) . sits(t) ⟶ ¬stands(t)) ⟶ sits(first) ⟶ stands(second) ⟶ first ≠ second ∧ ¬(∃(t : T) . sits(t) ∧ stands(t)) ∧ (∀(a : T) . personal(sits, first, a) ∧ personal(stands, second, a)) ∧ ¬Retraction.Required(personal(sits), ⊤, first, second)
~~~

**范围**　第 175 页以这两项信念说明，不能兼信还不足以说明有关撤回的那种分歧。按时间论，原信念按原时刻定准确性。末项把撤回规则用于相应的断言。

## 两美元与闭合原则

[第八章开头，第 176–178 页，例 1–2，参看 §8.3，第 188–189 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=191>)

> without further empirical investigation

凭早餐时找零的记忆说知道有两美元。若有这两美元，钱就没被扒手掏走，但我好像还要摸一摸口袋才能知道这一点。第 177 页的闭合原则说，从已知的事及它明显蕴涵的结论，应能不再作经验调查而获知这个结论。

### 3656

推论　[`closure`](../../PhilosophyLean/Assessment.lean#L3035)

若已知 p，每个可能点上 p 都蕴涵 q，再给定已相信 q，就满足 q 的知识条件。

~~~text
∀(W : 𝒰) (p, q : W → Prop) (w : W) (b : Prop) (ruled, relevant : W → Prop) . knows(p, w, b, ruled, relevant) ⟶ (∀(x : W) . p(x) ⟶ q(x)) ⟶ knows(q, w, ⊤, ruled, relevant)
~~~

**范围**　仍用原来的相关可能和排除能力。使 q 不真的点也会使 p 不真。这一步预先给了结论的信念，能否由推论形成这种信念见下一条。

### 3689

推论　[`knowledge_without_further_investigation`](../../PhilosophyLean/Assessment.lean#L1936)

若 p 蕴涵 q，而且一旦知道 p 就有办法不再作经验调查而经推论相信 q，那么知道 p 就能循这样的途径获知 q。若这样无从获知 q，便也不知道 p。

~~~text
∀(W, D : 𝒰) (p, q : W → Prop) (actual : W) (believesP : Prop) (ruled, relevant : W → Prop) (available, believesQ : D → Prop) . (∀(w : W) . p(w) ⟶ q(w)) ⟶ (knows(p, actual, believesP, ruled, relevant) ⟶ (∃(d : D) . available(d) ∧ believesQ(d))) ⟶ (knows(p, actual, believesP, ruled, relevant) ⟶ (∃(d : D) . available(d) ∧ knows(q, actual, believesQ(d), ruled, relevant))) ∧ (¬(∃(d : D) . available(d) ∧ knows(q, actual, believesQ(d), ruled, relevant)) ⟶ ¬knows(p, actual, believesP, ruled, relevant))
~~~

**范围**　第 177 页的闭合原则说的是能获知。证明把明显蕴涵可供主体据以推论的条件另列为前提。可用的推论途径随主体而定，相关可能和排除它们的根据保持不变。

## A 到 C 之间的两次变化

[第八章开头，第 176–178 页，例 1–2](<https://www.johnmacfarlane.net/reltruth.pdf#page=192>)

> the bills I see are counterfeit

先问钱还在不在，再问口袋有没有被掏，再问眼前的钞票是不是真的。后两个问题各使一种可能成为相关的。中间摸过口袋，是在失窃已经相关以后另添了一项根据。

### 3657

例证　[`memory_theft_and_counterfeits`](../../PhilosophyLean/Assessment.lean#L3056)

在 A，凭记忆知道口袋里有两美元。在 B，查看以前不知道钱没被偷，查看后又知道有两美元。转入 C，还须排除假钞，查看口袋已不足以知道有两美元。

~~~text
knows(money, genuine, ⊤, remembered, breakfastRange) ∧ ¬knows(λ(w : Pocket) . w ≠ stolen, genuine, ⊤, remembered, theftRange) ∧ knows(money, genuine, ⊤, inspected, theftRange) ∧ ¬knows(money, genuine, ⊤, inspected, billRange)
~~~

**范围**　A 先虑及早餐把钱花光、花得只剩一美元、早上根本没带钱。B 再虑及失窃，C 又添假钞。实有两张真钞的情形始终在内。各处先给定相应的信念。

### 3690

推论　[`standards_shift`](../../PhilosophyLean/Assessment.lean#L1952)

若按原标准知道 p，且 p 逐点蕴涵 q，另一个标准又纳入了尚未排除的非 q 情形，那么原标准下知道 q，改用后一标准，两项都不知道。

~~~text
∀(W : 𝒰) (p, q : W → Prop) (w : W) (r, s, t : W → Prop) . knows(p, w, ⊤, r, s) ⟶ (∀(x : W) . p(x) ⟶ q(x)) ⟶ (∃(x : W) . t(x) ∧ ¬q(x) ∧ ¬r(x)) ⟶ knows(q, w, ⊤, r, s) ∧ ¬knows(p, w, ⊤, r, t) ∧ ¬knows(q, w, ⊤, r, t)
~~~

**范围**　这里先给定两项信念。把 A 中知道有两美元同 B 中不知道没失窃连起来，才有违背闭合原则的表象。

## 查过口袋后多了哪一项根据

[第八章开头，第 177–178 页，语境 B，参看 §8.3](<https://www.johnmacfarlane.net/reltruth.pdf#page=192>)

> by checking my pockets

失窃已经相关。说话人凭原有的记忆排除不了它，摸一摸口袋找到了早上的两张钞票，这才把失窃排除。假钞此时尚未列入。

### 3671

例证　[`looking_in_ones_pocket`](../../PhilosophyLean/Assessment.lean#L3255)

失窃已经相关时，只靠记忆还不知道有两美元，看过口袋就知道了。失窃前后一直相关，先排除不了，查看后才排除。

~~~text
¬knows(money, genuine, ⊤, remembered, theftRange) ∧ knows(money, genuine, ⊤, inspected, theftRange) ∧ theftRange(stolen) ∧ ¬remembered(stolen) ∧ inspected(stolen)
~~~

**范围**　两次都在 B 中，变的是根据。否定原先知道这一步用到，有这两美元就没有被扒手掏走。

## 断言可能误导与实际出言否定

[§8.1，第 179 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=193>)

> misleading implicatures

说从旧金山去洛杉矶四百英里，别人指出公路里程是三百八十二英里，说话人尽可承认自己说的是约数。谈到知道有两美元，怀疑论者诉诸这种宽松说法。独断论者则说，怕听者以为自己能辨假钞，可以解释人们迟疑着不肯说知道。

### 3658

概念与条件　[`misleading_an_audience_about_counterfeits`](../../PhilosophyLean/Assessment.lean#L3091)

假定我确实知道口袋里有两美元，尽管我还排除不了是假钞的可能。假钞会使「我有两美元」不真，依眼下的知识标准，这一项就只能算无关。若为免误导听者，只有能排除假钞才可说自己知道，而说不知道又须确实不知道，那么两句话我都不该说。

~~~text
∀(W : 𝒰) (p : W → Prop) (actual, fake : W) (r, s : W → Prop) (belief, mayAffirm, mayDeny : Prop) . knows(p, actual, belief, r, s) ⟶ ¬p(fake) ⟶ ¬r(fake) ⟶ (mayAffirm ⟶ r(fake)) ⟶ (mayDeny ⟶ ¬knows(p, actual, belief, r, s)) ⟶ ¬s(fake) ∧ ¬mayAffirm ∧ ¬mayDeny
~~~

**范围**　第 179 页考虑独断论者的解释。怕听者以为我能辨别假钞，足以说明我不肯说自己知道。可我还会说「我不知道」，这句否定的真值条件另须满足。

## 对方追问时能补明的限定

[§8.1，第 179–181 页及注 4](<https://www.johnmacfarlane.net/reltruth.pdf#page=194>)

> the standards of the courtroom

说曼努埃尔个子高，遇到追问可以补一句「我是说在秘鲁人中」。说知道签过合同，听者若问是按日常标准还是法庭标准知道的，答「我只指前一种」就听来不大自然。斯蒂芬·希弗在这里被引来说明说话人对自己所说内容的了解。

### 3659

概念与条件　[`explaining_ones_own_knowledge_claim`](../../PhilosophyLean/Assessment.lean#L3337)

假定若一句话的内容取决于语境所给的标准，说话人又知道这一点，他就能在必要时把所用的标准说出来。若他确实说不出来，那么坚持内容有这种依赖，就得承认他并未察觉。反过来，若他确实明白自己的意思，就得放弃这项解释。

~~~text
∀(U : 𝒰) (depends, aware, canClarify : U → Prop) (claim : U) . (∀(u : U) . aware(u) ⟶ depends(u) ⟶ canClarify(u)) ⟶ ¬canClarify(claim) ⟶ (depends(claim) ⟶ ¬aware(claim)) ∧ (aware(claim) ⟶ ¬depends(claim)) ∧ ¬(depends(claim) ∧ aware(claim))
~~~

**范围**　第 180 页谈签合同和两美元的两段对话里，澄清自己所用的标准听来不自然。证明另把说话人确实不能澄清列为条件。麦克法兰随后指出，主张说话人有这种语义盲点，须解释它何以偏偏在这里出现。

## 基亚拉与五年级学生的身高

[§8.1，第 181 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=195>)

> tall for a fifth-grader

乔说基亚拉高，是以五年级学生作比较。萨拉说她不高，是同美国女性比。乔可以承认萨拉说得对。麦克法兰接着让人反驳「我知道口袋里有两美元」，发言人会认为须答辩或收回原话。

### 3660

例证　[`chiara_and_the_two_comparison_classes`](../../PhilosophyLean/Assessment.lean#L3348)

若基亚拉在五年级学生中算高，在美国女性中却不算高，乔和萨拉说话时所用的比较范围就有别。无论从哪里评，他们一肯定一否定，仍都说得准确。乔接受萨拉的否定，原来的肯定也无须收回。

~~~text
∀(C, K : 𝒰) (comparison : C → K) (tall : K → Prop) (joe, sarah : C) . tall(comparison(joe)) ⟶ ¬tall(comparison(sarah)) ⟶ comparison(joe) ≠ comparison(sarah) ∧ (∀(a : C) . personal(λ(c : C) . tall(comparison(c)), joe, a) ∧ ¬personal(λ(c : C) . tall(comparison(c)), sarah, a)) ∧ ¬Retraction.Required(personal(λ(c : C) . tall(comparison(c))), ⊤, joe, sarah)
~~~

**范围**　乔说的是在五年级学生中高。换到萨拉所在的语境回评，比较范围仍由乔那次使用确定。第 181 页紧接着让人质疑先前那句「我知道我有两美元」。

## 谈话中两种标准各得一个结果

[§8.1，第 181–182 页注 5](<https://www.johnmacfarlane.net/reltruth.pdf#page=196>)

> a split decision

德罗斯让参与同一场谈话的人共用一套认识标准。双方都试图改变交谈所用的标准，若一直说不拢，就须分别按有争议的两套标准看结果。

### 3661

概念与条件　[`split_standards_in_one_conversation`](../../PhilosophyLean/Assessment.lean#L3107)

同一场谈话中，两种标准下一个判知道，一个判不知道。按德罗斯的办法，原归属既不满足真的条件，也不满足假的条件。若两边继续断言各须所断为真，两边都没有满足这项要求。

~~~text
∀(C : 𝒰) (k : C → Prop) (first, second : C) (mayAffirm, mayDeny : Prop) . k(first) ⟶ ¬k(second) ⟶ (mayAffirm ⟶ positive(k, first, second)) ⟶ (mayDeny ⟶ negative(k, first, second)) ⟶ ¬positive(k, first, second) ∧ ¬negative(k, first, second) ∧ ¬mayAffirm ∧ ¬mayDeny
~~~

**范围**　两种标准都判知道才真，都判不知道才假。注 5 追问双方明知说不拢为什么仍各说各的。这个办法又只限于同一场谈话，私下的判断或几个月后听录音还须另说。

## 按归属者的标准与按主体的标准

[§8.2，第 182–184 页，参看 §8.3，第 188 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=197>)

> the subject’s circumstances

依主体敏感的不变论，「知道」始终表达同一性质。为满足这个性质该排除哪些可能，要看主体在求值情形中面对的实际问题。第一人称现在时的自我归属把这个处境和使用语境合在了一起。

### 3662

概念与条件　[`first_person_present_attributions`](../../PhilosophyLean/Assessment.lean#L3126)

固定所信的事、信念和排除能力。若对主体、归属者和评估者相关的可能情形分别相合，按三处任何一处来定标准，知道与否的结果都一样。

~~~text
∀(W, C : 𝒰) (p : W → Prop) (actual : W) (belief : Prop) (ruled : W → Prop) (rangeAt : C → W → Prop) (subject, useAt, assessment : C) . (∀(v : W) . rangeAt(subject, v) ↔ rangeAt(useAt, v)) ⟶ (∀(v : W) . rangeAt(useAt, v) ↔ rangeAt(assessment, v)) ⟶ (knows(p, actual, belief, ruled, rangeAt(subject)) ↔ knows(p, actual, belief, ruled, rangeAt(useAt))) ∧ (knows(p, actual, belief, ruled, rangeAt(useAt)) ↔ knows(p, actual, belief, ruled, rangeAt(assessment)))
~~~

**范围**　第 183 页先让发言者现在谈自己，主体的处境和使用语境便重合。第 188 页再说，自己考虑能不能这样断言时，也正从这个语境评估。这里仅需三处所取的范围相合。

## 弗雷德口袋里的钱

[§8.2，第 183–184 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=197>)

> Fred

弗雷德已经排除失窃，却辨别不了假钞。我们知道他口袋里的钞票是真的。先设我们顾虑假钞，他不顾虑。再设税局会仔细查验他的钞票，我们自己却没有这层顾虑。连谈起他的情况本身也可能使假钞成为谈话中须考虑的可能。

### 3663

例证　[`what_fred_can_rule_out`](../../PhilosophyLean/Assessment.lean#L3141)

弗雷德相信口袋里有两美元，钞票确实是真的。他能排除失窃和前面几项失误，排除不了假钞。在这些可能情形中，他知道有两美元恰在假钞不算相关时。

~~~text
∀(s : Pocket → Prop) . (knows(money, genuine, ⊤, inspected, s) ↔ ¬s(counterfeit))
~~~

**范围**　沿用开头的情形。逐项看，假钞是余下唯一既不符合所信、他又无法排除的情形。

### 3664

例证　[`discussing_freds_tax_payment`](../../PhilosophyLean/Assessment.lean#L3162)

若我们顾虑假钞而弗雷德不顾虑，按他处境的标准，他知道自己有两美元，按我们的标准，他不知道。再看向税局缴款的情形。若有一种假钞情形使钱不够付，弗雷德还排除不了，而这件事对缴款和对我们谈论缴款都相关，那么按这两处的标准，他都不知道钱够付。

~~~text
∀(W : 𝒰) (ordinary, concerned : Pocket → Prop) (enough, ruled, tax, discussion : W → Prop) (actual, fake : W) (belief : Prop) . ¬ordinary(counterfeit) ⟶ concerned(counterfeit) ⟶ ¬enough(fake) ⟶ ¬ruled(fake) ⟶ tax(fake) ⟶ discussion(fake) ⟶ knows(money, genuine, ⊤, inspected, ordinary) ∧ ¬knows(money, genuine, ⊤, inspected, concerned) ∧ ¬knows(enough, actual, belief, ruled, tax) ∧ ¬knows(enough, actual, belief, ruled, discussion)
~~~

**范围**　第 183 页说的是两美元，第 184 页说的是够不够缴款。德罗斯指出，考虑弗雷德的处境就可能使假钞在谈话中变得相关。最后一条前提写明这层影响。

## 「即使那时的根据同现在一样」

[§8.2，第 184–185 页，例 3–7](<https://www.johnmacfarlane.net/reltruth.pdf#page=199>)

> on the same grounds

例 4 把自己放回早上，例 5 设想辨认假钞关系到自己的切身利益。两例都明说相信的根据和眼下一样。麦克法兰从这些话的生硬之处推想，改换时间或反事实情形，知识归属所用的标准仍保持原样。

### 3665

推论　[`embedding`](../../PhilosophyLean/Assessment.lean#L3189)

固定所信、信念和根据，处境的变化使原先够用的根据变得不够用。按主体在各个情形所处的标准，归属结果跟着改变。固定使用处或评估处选出的标准，结果保持原样。

~~~text
∀(C : 𝒰) (k : C → Prop) (lo, hi : C) . k(lo) ⟶ ¬k(hi) ⟶ (∀(u, a : C) . subjectRule(k, lo, u, a) ∧ ¬subjectRule(k, hi, u, a)) ∧ (∀(u, a : C) . useRule(k, lo, u, a) ↔ useRule(k, hi, u, a)) ∧ (∀(u, a : C) . assessorRule(k, lo, u, a) ↔ assessorRule(k, hi, u, a))
~~~

**范围**　例 4、5 分别移动时间和设想中的实际处境。两例的可接受程度是作者另据说话习惯作的判断。

## 斯坦利对咖啡店例的改说

[§8.2，第 184–187 页，例 3、8–9](<https://www.johnmacfarlane.net/reltruth.pdf#page=200>)

> were they in my practical situation

斯坦利说，我们关心别人有没有知识，往往是关心他们的根据放在我们自己的处境够不够用。谢弗把这条解释用在处境恰好倒过来的缴款例上。

### 3666

推论　[`in_the_attributors_situation`](../../PhilosophyLean/Assessment.lean#L3178)

弗雷德相信钱够付，钱也确实够付。他能排除在我们的处境里相关的每一种钱不够的情形。可有一种假钞情形也使钱不够付，关系到他的缴款，他却排除不了。可见这项可能性在我们的处境里并不相关。若把他放在我们的处境里，他算知道钱够付。在他本人的处境里，他却不知道。

~~~text
∀(W : 𝒰) (enough, ruled, speaker, payer : W → Prop) (actual, fake : W) (belief : Prop) . enough(actual) ⟶ belief ⟶ (∀(v : W) . speaker(v) ⟶ ¬enough(v) ⟶ ruled(v)) ⟶ payer(fake) ⟶ ¬enough(fake) ⟶ ¬ruled(fake) ⟶ ¬speaker(fake) ∧ knows(enough, actual, belief, ruled, speaker) ∧ ¬knows(enough, actual, belief, ruled, payer)
~~~

**范围**　斯坦利用例 8 解释人们对咖啡店例 3 的反应。谢弗把这条思路用回弗雷德缴款的情形，指出它会削弱支持主体敏感说的理由。两处都用弗雷德自己的根据。

## 在一条世界历史中辨认时间

[§8.3，第 188 页注 10](<https://www.johnmacfarlane.net/reltruth.pdf#page=202>)

> one’s location in time

一项可能性得把时刻也指定下来。要知道现在是下午两点，须排除现在是下午一点。把某一个时刻排除，还用不着排除任何整条世界历史。

### 3667

例证　[`one_and_two_in_the_same_world`](../../PhilosophyLean/Assessment.lean#L3198)

若同一世界的一点钟算相关，要知道现在是两点钟，就必须排除那个点。却可以不排除任何一整条世界历史而知道现在两点。

~~~text
∀(W, T : 𝒰) (actual : W) (one, two : T) (s : W × T → Prop) . one ≠ two ⟶ s(⟨actual,one⟩) ⟶ (∀(r : W × T → Prop) . knows(λ(x : W × T) . π₂(x) = two, ⟨actual,two⟩, ⊤, r, s) ⟶ r(⟨actual,one⟩)) ∧ (∃(r : W × T → Prop) . knows(λ(x : W × T) . π₂(x) = two, ⟨actual,two⟩, ⊤, r, s) ∧ (∀(w : W) . ¬(∀(t : T) . r(⟨w,t⟩))))
~~~

**范围**　一项可能性是世界和时间的配对。取排除一切非两点的配对为例，每个世界仍留有在两点的那个配对。先给定相信现在两点。

## 相关可能的范围与排除能力

[§8.3，第 188–189 页，参看第 177–178 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=202>)

> rule out all members of s

知道 p 要求排除相关范围内一切使 p 不真的可能。补语和信念都保持不动时，扩大范围要看添进来的反例是否在排除能力之内。本章开头查看口袋的例子还让我们看见，改变排除能力也能改变答案。

### 3735

推论　[`stricter_standard`](../../PhilosophyLean/Assessment.lean#L176)

若较宽标准下相关的可能，在较严标准下都还相关，那么在严处知道 p，就有 p 实际为真，并且在宽处也知道 p。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) (b : Prop) (ruled, low, high : W → Prop) . (∀(x : W) . low(x) ⟶ high(x)) ⟶ knows(p, w, b, ruled, high) ⟶ p(w) ∧ knows(p, w, b, ruled, low)
~~~

**范围**　这里固定补语的真值条件、信念和排除能力。书中第 314 页也用到相关范围的这一包含方向。

### 3678

推论　[`new_alternative`](../../PhilosophyLean/Assessment.lean#L183)

原先知道 p，后来有一个相关的反例无法排除，p 实际仍真，后来却已经不满足知道 p 的条件。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) (b : Prop) (ruled, low, high : W → Prop) . knows(p, w, b, ruled, low) ⟶ (∃(x : W) . high(x) ∧ ¬p(x) ∧ ¬ruled(x)) ⟶ p(w) ∧ ¬knows(p, w, b, ruled, high)
~~~

**范围**　这个反例原来必不相关。其余可能在新旧两处是否相关，可以各自不同。

### 3673

概念与条件　[`exactLoss`](../../PhilosophyLean/Assessment.lean#L3269)

原先知道 p，改换标准后不再满足知道 p 的条件，恰在有一项新近相关的可能使 p 不真而又未被排除时。

~~~text
∀(W : 𝒰) (p : W → Prop) (actual : W) (b : Prop) (ruled, old, later : W → Prop) . knows(p, actual, b, ruled, old) ⟶ (¬knows(p, actual, b, ruled, later) ↔ (∃(z : W) . later(z) ∧ ¬old(z) ∧ ¬p(z) ∧ ¬ruled(z)))
~~~

**范围**　这一逆推固定实际点、信念、补语真值条件和排除能力。即便另有些可能后来不再相关，结论仍成立。

### 3674

推论　[`ruling_out_the_newly_relevant_possibility`](../../PhilosophyLean/Assessment.lean#L3288)

失窃在 B 相关，在 A 无关。看过口袋后，按 A、B 两处的标准都知道有两美元。

~~~text
theftRange(stolen) ∧ ¬breakfastRange(stolen) ∧ knows(money, genuine, ⊤, inspected, breakfastRange) ∧ knows(money, genuine, ⊤, inspected, theftRange)
~~~

**范围**　固定查看以后才有的根据，再比较这两处。多出的一项正是这时已经能排除的。

## 知识归属里固定不动的相关可能

[§8.3，第 188–189 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=203>)

> Relativist postsemantics

「知道」的外延同时取决于世界、时间和相关可能的集合。前两者由使用处给出，后者由评估处给出。求补语在备选点的真值时也保留这同一个集合。时间和世界的变动本身不会挪动标准。

### 3668

概念与条件　[`closedReport`](../../PhilosophyLean/Assessment.lean#L3221)

知识归属是个闭句时，遍取赋值，恰好等同于在使用处取世界与时间、在评估处取相关范围来判断知识归属。

~~~text
∀(W, C, D : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (exclude : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop) (d : D) (u, a : C) . close(point, λ(x : C) . ⋆, rangeAt, λ(x : W) (x′ : 𝟙) (s : W → Prop) (x′′ : D) . atIndex(p, bel, exclude, x, s), u, a) ↔ report(p, bel, exclude, point, rangeAt, u, a)
~~~

**范围**　给定一个可用的赋值。每一项可能性都将世界和时间合在一起。补语和相信条件都可以随相关范围变动。

### 3669

推论　[`indexedClosure`](../../PhilosophyLean/Assessment.lean#L3232)

若在标准 s 下知道 p，且每个点都在 s 下由 p 推得 q，先给定相信 q，便满足在 s 下知道 q 的条件。

~~~text
∀(W : 𝒰) (p, q : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x : W) (s : W → Prop) . atIndex(p, bel, ex, x, s) ⟶ (∀(y : W) . p(s, y) ⟶ q(s, y)) ⟶ atIndex(q, λ(x′ : W) (x′′ : W → Prop) . ⊤, ex, x, s)
~~~

**范围**　这里准许 p 和 q 自身也随标准改变。只须它们在所用的这个标准下有上述蕴涵。

### 3670

推论　[`fixedStandard`](../../PhilosophyLean/Assessment.lean#L3241)

同用标准 s，若两处补语实际同真同假、相信与否相合，又同样能排除或同样不能排除 s 中每一个使补语为假的点，两处便同样知道或同样不知道。

~~~text
∀(W : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x, y : W) (s : W → Prop) . (p(s, x) ↔ p(s, y)) ⟶ (bel(x, s) ↔ bel(y, s)) ⟶ (∀(z : W) . s(z) ⟶ ¬p(s, z) ⟶ (ex(x, z) ↔ ex(y, z))) ⟶ (atIndex(p, bel, ex, x, s) ↔ atIndex(p, bel, ex, y, s))
~~~

**范围**　这些是保持归属结果相同的一组充分条件。移到另一世界或时刻，固定 s 之外还要考虑实情、信念和排除能力。

## 补语的真值也取决于标准时

[§8.3，第 188–189 页及 §8.5，第 194–196 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=203>)

> a set of relevant possibilities

第 189 页容许内容相对于相关可能的集合取真值。这样一来，换标准会同时影响有哪些备选须考虑和补语在各点是不是真的。第 195 页约翰和汉娜说知道谁有知识，内外两层都须保留评估所用的集合。

### 3675

概念与条件　[`indexedLoss`](../../PhilosophyLean/Assessment.lean#L3360)

原先知道，改用另一套相关可能后不再知道，恰在以下情形中至少发生一种。实际点上补语已不真，信念条件已不满足，或有未排除的相关反例，而这一点原先不相关或原先使补语为真。

~~~text
∀(W : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x : W) (s, t : W → Prop) . atIndex(p, bel, ex, x, s) ⟶ (¬atIndex(p, bel, ex, x, t) ↔ ¬p(t, x) ∨ ¬bel(x, t) ∨ (∃(z : W) . t(z) ∧ ¬p(t, z) ∧ ¬ex(x, z) ∧ (¬s(z) ∨ p(s, z))))
~~~

**范围**　实际点和排除能力固定。与上文固定补语的情形相比，同一个备选也可能从使补语为真的点变成反例。

### 3676

推论　[`factivity_of_nested_knowledge`](../../PhilosophyLean/Assessment.lean#L3298)

在同一实际点和同一套相关可能下，约翰知道自己知道 p 就能推出 p。在这里不能既有约翰知道自己知道 p，又有汉娜知道约翰不知道 p。

~~~text
∀(W : 𝒰) (p : (W → Prop) → W → Prop) (johnBelieves, johnBelievesHeKnows, hannahBelieves : W → (W → Prop) → Prop) (johnExcludes, hannahExcludes : W → W → Prop) (actual : W) (s : W → Prop) . (atIndex(λ(t : W → Prop) (v : W) . atIndex(p, johnBelieves, johnExcludes, v, t), johnBelievesHeKnows, johnExcludes, actual, s) ⟶ p(s, actual)) ∧ ¬(atIndex(λ(t : W → Prop) (v : W) . atIndex(p, johnBelieves, johnExcludes, v, t), johnBelievesHeKnows, johnExcludes, actual, s) ∧ atIndex(λ(t : W → Prop) (v : W) . ¬atIndex(p, johnBelieves, johnExcludes, v, t), hannahBelieves, hannahExcludes, actual, s))
~~~

**范围**　高阶归属以约翰知道 p 或它的否定为补语。内外两层都使用同一个标准。约翰相信 p、相信自己知道 p，分别给出。这一步推理只取每层知识里的事实性。

## 萨姆昨天说自己知道

[§8.4.1，第 190–192 页，例 10–12 及注 12](<https://www.johnmacfarlane.net/reltruth.pdf#page=204>)

> Nonindexical contextualist postsemantics

非指示语境主义仍用一个知道关系，按使用语境来取相关可能。萨姆昨天的根据足以排除昨天相关的失误，排除不了今天又算相关的一项。今天说「他所说的不真」与重评他昨天那次断言，在这套解释里各有其使用位置。

### 3677

概念与条件　[`useProjection`](../../PhilosophyLean/Assessment.lean#L3326)

把评估位置换回使用处，便按使用处取实际点和相关范围。固定使用之后，无论从哪里评都同值。

~~~text
∀(W, C : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop) . (∀(u, a : C) . reflexiveProjection(report(p, bel, ex, point, rangeAt), u, a) ↔ atIndex(p, bel, ex, point(u), rangeAt(u))) ∧ fixedExtension(reflexiveProjection(report(p, bel, ex, point, rangeAt)))
~~~

**范围**　这里用第五章的反身投影写第 190 页的非指示语境主义。关系本身仍只一个，外延仍按所取范围变化。

### 3691

推论　[`sam`](../../PhilosophyLean/Assessment.lean#L1965)

萨姆昨天的根据足以排除当时相关的失误，今天另有一项相关反例排除不了。按使用处取标准，今天重作的肯定不真，昨天那次肯定仍无须收回。按评估处取标准，昨天还在案的肯定也须收回。

~~~text
∀(C, W : 𝒰) (p : W → Prop) (w : W) (r : W → Prop) (std : C → W → Prop) (u, a : C) . knows(p, w, ⊤, r, std(u)) ⟶ (∃(x : W) . std(a, x) ∧ ¬p(x) ∧ ¬r(x)) ⟶ ([verdict : Claim(C) ≔ λ(x, j : C) . knows(p, w, ⊤, r, std(j))] ¬reflexiveProjection(verdict, a, a) ∧ Required(verdict, ⊤, u, a) ∧ ¬Required(reflexiveProjection(verdict), ⊤, u, a))
~~~

**范围**　固定要评的是萨姆昨天的根据。新作判断和回看昨天的断言分别有自己的使用位置。

### 3672

推论　[`sams_assertion_and_its_present_content`](../../PhilosophyLean/Assessment.lean#L3312)

萨姆昨天的根据按昨天的标准够，按今天的不够。两说都支持今天说「他所说的不真」。按使用处选标准，昨天的肯定同今天的否定可以都准确，旧话也无须撤回。按评估处选标准，两句没有一处能都准确，今天重评就须收回还在案的旧话。

~~~text
∀(C : 𝒰) (k : C → Prop) (yesterday, today : C) . k(yesterday) ⟶ ¬k(today) ⟶ ¬monadicTrue(personal(k), today, today) ∧ ¬monadicTrue(assessed(k), today, today) ∧ (∀(a : C) . personal(k, yesterday, a) ∧ ¬personal(k, today, a)) ∧ ¬(∃(a : C) . assessed(k, yesterday, a) ∧ ¬assessed(k, today, a)) ∧ ¬Retraction.Required(personal(k), ⊤, yesterday, today) ∧ Retraction.Required(assessed(k), ⊤, yesterday, today)
~~~

**范围**　例 10–12 说的都是萨姆昨天所处的认识境地。回评那次断言，标准的来源有别。今天新作的一元真假判断，两说都取今天的标准。

## 萨姆的根据与三人认可的标准

[§8.4.2，第 192–194 页，A1–C2](<https://www.johnmacfarlane.net/reltruth.pdf#page=208>)

> Candace agrees with Alex

克里斯曼说，归属知识同时表达对所用标准的认可和关于是否达标的信念。亚历克斯和贝丝各认可一套标准，坎迪丝认可贝丝的标准，却同亚历克斯一样否定萨姆知道。麦克法兰就此考察三人在哪一点有分歧。

### 3692

例证　[`alex_beth_and_candace`](../../PhilosophyLean/Assessment.lean#L1982)

贝丝和坎迪丝认同的标准相同。亚历克斯认可的标准同贝丝的冲突，便也同坎迪丝的冲突。贝丝肯定萨姆知道，另两人否认。若各人没有既肯定又否认，亚历克斯同贝丝的回答相反，同坎迪丝的回答却相合。单凭各人认可的标准，无法分别给出这两个结果。

~~~text
∀(P, S : 𝒰) (standard : P → S) (clash : S → S → Prop) (grants, denies : P → Prop) (alex, beth, candace : P) . standard(beth) = standard(candace) ⟶ clash(standard(alex), standard(beth)) ⟶ denies(alex) ⟶ grants(beth) ⟶ denies(candace) ⟶ (∀(x : P) . denies(x) ⟶ ¬grants(x)) ⟶ clash(standard(alex), standard(candace)) ∧ oppositeAnswers(grants, denies, alex, beth) ∧ ¬oppositeAnswers(grants, denies, alex, candace) ∧ ¬(∃(d : S → S → Prop) . ∀(x, y : P) . d(standard(x), standard(y)) ↔ oppositeAnswers(grants, denies, x, y))
~~~

**范围**　A2、B2、C2 记各人认可的标准。A1、B1、C1 记各人认为萨姆的真信念是否达标。这里只比较三人对萨姆知道与否给出的肯定和否定。亚历克斯和坎迪丝在认可哪种标准上仍有分歧。

## 由「知道」推出补语

[§8.5，第 194–196 页，例 14](<https://www.johnmacfarlane.net/reltruth.pdf#page=208>)

> absolute logical consequence

斯坦利怀疑相对主义能否保留事实性。麦克法兰从真值条件逐层退回到补语，一直用同一对使用和评估语境。随后再看约翰和汉娜能否各自知道自己判断得对。

### 3693

推论　[`factivity_all_pairs`](../../PhilosophyLean/Assessment.lean#L2008)

任取使用语境和评估语境，知识归属若真，补语就在同一对语境下为真。

~~~text
∀(C, W : 𝒰) (p : (W → Prop) → W → Prop) (spot : C → W) (bel : C → C → Prop) (ruled, std : C → W → Prop) . absolute(knowledgeAt(p, spot, bel, ruled, std), λ(u, a : C) . p(std(a), spot(u)))
~~~

**范围**　事实性从知识条件中的实际真这一步得到。补语自己含有「知道」时，求值也用原来那套相关可能。

## 斯坦利设想的中立旁观者

[§8.5，第 195–196 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=210>)

> there will be no single context

旁观者若同时肯定「约翰知道自己知道」和「汉娜知道约翰不知道」，凭事实性便会得出矛盾。相对主义者容许两人各自知道自己符合断言规范。两项更强的知识归属却须从不同处评才会分别成立。

### 3694

推论　[`no_neutral_observer`](../../PhilosophyLean/Assessment.lean#L2017)

若在每一处评估中，由「约翰知道自己知道」推出「约翰知道」，由「汉娜知道约翰不知道」推出「约翰不知道」，便没有一处评估能同时肯定这两项高阶知识。

~~~text
∀(C : 𝒰) (p, j, h : C → Prop) . (∀(a : C) . j(a) ⟶ p(a)) ⟶ (∀(a : C) . h(a) ⟶ ¬p(a)) ⟶ ¬(∃(a : C) . j(a) ∧ h(a))
~~~

**范围**　式中的 p 表示约翰知道有关的命题。说两人都能知道自己遵守了反身真规范，仍是分别保留各自的评估位置。

## 登月、鲍勃的回答与汉娜的否定

[§8.6，第 196–200 页，例 15–20](<https://www.johnmacfarlane.net/reltruth.pdf#page=210>)

> Neil Armstrong

约翰说自己和鲍勃都知道阿姆斯特朗第一个登月。鲍勃答「这是真的」。汉娜把政府伪造登月也当作有关的可能。麦克法兰分别考察她怎样看鲍勃的回答、怎样看明说原使用和评估位置的报告，以及日后她会不会收回自己对约翰的否定。

### 3695

例证　[`bob_hannah_and_the_moon_landing`](../../PhilosophyLean/Assessment.lean#L2027)

在 Low，约翰和鲍勃都知道阿姆斯特朗第一个登月。按汉娜的 High，约翰还排除不了登月造假的可能。从 High 评，鲍勃说「这是真的」说错了，明说按 Low 评为真却说对了。即使假设利害不大，也没人提起可能出错，只要约翰仍排除不了造假，按 High 评「我们俩都知道」仍不真。汉娜说约翰不知道，在 High 尚不触发撤回规则。若约翰达到后来的 Lower 标准，她就须收回还在案的否定。

~~~text
∀(W : 𝒰) (landing, johnBelieves, bobBelieves : W → Prop) (johnRules, bobRules : W → W → Prop) (actual, supposition, staged : W) (low, high, lower : W → Prop) . knows(landing, actual, johnBelieves(actual), johnRules(actual), low) ⟶ knows(landing, actual, bobBelieves(actual), bobRules(actual), low) ⟶ high(staged) ⟶ ¬landing(staged) ⟶ ¬johnRules(actual, staged) ⟶ ¬johnRules(supposition, staged) ⟶ knows(landing, actual, johnBelieves(actual), johnRules(actual), lower) ⟶ ([john : W → (W → Prop) → Prop ≔ λ(w : W) (s : W → Prop) . knows(landing, w, johnBelieves(w), johnRules(w), s)] [both : W → (W → Prop) → Prop ≔ λ(w : W) (s : W → Prop) . john(w, s) ∧ knows(landing, w, bobBelieves(w), bobRules(w), s)] [denial : Claim(W → Prop) ≔ λ(_u, s : W → Prop) . (¬john(actual, s))] ¬TruthNorms.monadicTrue(assessed(both(actual)), low, high) ∧ fixedReport(assessed(both(actual)), low, high) ∧ ¬both(supposition, high) ∧ ¬Retraction.Required(denial, ⊤, high, high) ∧ Retraction.Required(denial, ⊤, high, lower))
~~~

**范围**　例 16 的一元真谓词用于「我们俩都知道」这个合取。例 17 定下了原来的评估处。例 18 移动世界，相关的可能仍由 High 给出。例 19、20 里汉娜只谈约翰。

## 到一个时刻为止的历史可及性

[§§9.1.1–4，第 202–204 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=217>)

> a common past and present

麦克法兰设想天一亮就出发，天黑前能到死亡谷，拖到中午就只能到贝克斯菲尔德。给定物理上可能的世界，逐时比较它们的对象域和各原子谓词的外延。一直到这个时刻都相同的世界，才在这个时刻彼此可及。

### 3696

推论　[`history_equivalence`](../../PhilosophyLean/Assessment.lean#L2053)

一直到 t 都有相同记录，是世界之间的等价关系。若 s 不晚于 t，那么在 t 可及，在 s 也可及。

~~~text
∀(W, X : 𝒰) (trace : W → ℕ → X) (s, t : ℕ) . s ≤ t ⟶ Equivalence(access(trace, t)) ∧ (∀(w, v : W) . access(trace, t, w, v) ⟶ access(trace, s, w, v))
~~~

**范围**　用自然数表示一列时刻，把该时对象域和所有原子外延合为一份记录。第 202 页原设定容许更一般的全序时间。

## 图 9.1 的三个世界

[§§9.4.2、9.7.1、9.8.1–2，第 210、223、226–228 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=224>)

> Tomorrow Berkeley will be sunny

图 9.1 里周一的三个世界经过语境 c₀。周二在 c₁ 下雨，只有 w₀ 经过这里。晴天的 c₂ 则有 w₁、w₂。图中的细红线选 w₁ 为周一的实际历史。第 223 页重评时明列经过 c₂ 的两个世界。

### 3699

例证　[`jake_branches`](../../PhilosophyLean/Assessment.lean#L2091)

周一三条历史还在一起。周二从晴天处评，周一的预报真。从雨天处评，它的否定真。周一还没有处处晴。若只选一个世界来定周一发言的真值，就无法兼顾两次评估。

~~~text
allAt(horizons(monday, sunnyCase), sunnyCase) ∧ allAt(horizons(monday, rainyCase), λ(w : Branch) . ¬sunnyCase(w)) ∧ ¬allAt(monday, sunnyCase) ∧ ¬(∃(w : Branch) . (sunnyCase(w) ↔ allAt(sunnyCase, sunnyCase)) ∧ (sunnyCase(w) ↔ allAt(rainyCase, sunnyCase)))
~~~

**范围**　雨的一条、晴的两条和语境编号据图 9.1，第 223 页也明列晴天的两个世界。图 9.2 另画一般的使用处和评估处。

## 「明天不会晴」里的否定

[§9.5，第 215–217 页，例 12–19](<https://www.johnmacfarlane.net/reltruth.pdf#page=230>)

> Missing scope ambiguities

按皮尔士式解释，「明天」把明日此时的天气放在历史必然性之下。否定整个预报，和预报明天不晴，就可能一真一假。例 17 又让晴和不晴都保持可能，并对两种预报作析取。

### 3697

推论　[`peirce_scope`](../../PhilosophyLean/Assessment.lean#L2065)

明天晴与不晴各有一种延续时，「并非每种延续都晴」真，「每种延续都不晴」假。若在每条历史中先作「晴或不晴」的析取，则每条都真。

~~~text
∀(W : 𝒰) (s, p : W → Prop) . (∃(w : W) . s(w) ∧ p(w)) ⟶ (∃(w : W) . s(w) ∧ ¬p(w)) ⟶ ¬allAt(s, p) ∧ ¬allAt(s, λ(w : W) . ¬p(w)) ∧ allAt(s, λ(w : W) . p(w) ∨ ¬p(w))
~~~

**范围**　最后一步是逐世界用排中律。皮尔士式「明天」分别用于晴和不晴再作析取，却会把两项都判为假。

## 两种未定的析取支

[§9.6，第 218–221 页，例 25–26](<https://www.johnmacfarlane.net/reltruth.pdf#page=235>)

> fine-tune the truth tables

晴与有风是彼此独立的未来偶然事。例 25 说有风或不晴，例 26 说晴或不晴。若只把每个析取支的未定值送入真值表，两式都只给了相同的一对输入。

### 3698

反例　[`truth_table_limit`](../../PhilosophyLean/Assessment.lean#L2074)

有风、晴和不晴都取同一未定值，便没有一张只读两项输入值的表，能同时让「有风或不晴」未定，让「晴或不晴」为真。

~~~text
∀(X : 𝒰) (i, t : X) . i ≠ t ⟶ (∀(combine : X → X → X) (wind, sun, noSun : X) . wind = i ⟶ sun = i ⟶ noSun = i ⟶ ¬(combine(wind, noSun) = i ∧ combine(sun, noSun) = t))
~~~

**范围**　前一析取因还有晴而无风的可能，才是未定的一例。后一析取的两项互为否定。

## 今天给昨天的预报重新定准确性

[§§9.7.2–9.8.1，第 224–227 页，图 9.2](<https://www.johnmacfarlane.net/reltruth.pdf#page=240>)

> Jake still accepts its conclusion

局长证明，杰克周一预报时周二未必晴。周二晴了，杰克仍接受这项证明，仍可坚持预报准确。第 226 页的规则保留发言时间，评估处的世界集严格缩小时才改取那一集。

### 3679

推论　[`future_settled`](../../PhilosophyLean/Assessment.lean#L201)

评估处的世界集严格缩小，余下每条都使预报为真，原来又有一条不真。那么从评估处看，预报为真，按原来全体看却不真。

~~~text
∀(W : 𝒰) (base, later, p : W → Prop) . narrows(base, later) ⟶ (∀(w : W) . later(w) ⟶ p(w)) ⟶ (∃(w : W) . base(w) ∧ ¬p(w)) ⟶ (∀(w : W) . horizons(base, later, w) ⟶ p(w)) ∧ ¬(∀(w : W) . base(w) ⟶ p(w))
~~~

**范围**　要让天气原来确实未定，原集里还须有一条支持预报。评估处至少留有一条历史就够了。

## 第 226 页分段式的后一项

[§9.8.1，第 226–227 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=240>)

> otherwise

正文说要看在两处重合的世界。分段式另行规定，评估范围若未严格缩小使用范围，就仍取使用范围。把它用于已经分开的枝条，可以看出后一项的作用。

### 3700

概念与条件　[`disjoint_not_intersection`](../../PhilosophyLean/Assessment.lean#L2111)

若两处各有经过的世界，彼此却不相交，取交集会使连荒谬式都处处成立。按第 226 页的分段式，荒谬式在所取范围内不能处处成立。

~~~text
∀(W : 𝒰) (s, t : W → Prop) . (∃(w : W) . s(w)) ⟶ (∃(w : W) . t(w)) ⟶ (∀(w : W) . s(w) ⟶ ¬t(w)) ⟶ allAt(update(s, t), λ(x : W) . ⊥) ∧ ¬allAt(horizons(s, t), λ(x : W) . ⊥)
~~~

**范围**　这是把两种写法应用到互不相交处所得的结果。若两处有共同历史，后来场合的每条历史都经过早处，两种写法相合。

## 按情形推理的元规则

[§9.8.3，第 229–230 页，式 40–43](<https://www.johnmacfarlane.net/reltruth.pdf#page=243>)

> Semantic case argument

从自己的语境评，「将发生」有「已定将发生」这一对角后承。若在排中句的两个支项中都用这一步，就会推出「已定发生或已定不发生」。麦克法兰要求子证明中每一步都给出在各个求值点成立的蕴涵。

### 3701

反例　[`cases_rule_limit`](../../PhilosophyLean/Assessment.lean#L2124)

有正反两种延续时，对任意命题，处处真与必然式处处真等价。排中句处处真，「已定会发生，或已定不会发生」却没有处处真。

~~~text
∀(W : 𝒰) (s, p : W → Prop) . (∃(w : W) . s(w) ∧ p(w)) ⟶ (∃(w : W) . s(w) ∧ ¬p(w)) ⟶ (∀(q : W → Prop) . allAt(s, q) ↔ allAt(s, settledAt(s, q))) ∧ allAt(s, λ(w : W) . p(w) ∨ ¬p(w)) ∧ ¬allAt(s, λ(w : W) . settledAt(s, p, w) ∨ settledAt(s, λ(v : W) . ¬p(v), w))
~~~

**范围**　在一个节点上的各个世界取同一个可及范围。由命题逐处真推到必然式逐处真，不能在子证明里改当一处真就推出各处真。

## 相信命题的否定与给命题的信度

[§9.10，第 233–236 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=249>)

> Negative Belief and Credence

公平硬币还没落地。花一美元押正面，中了得一百美元，放弃这机会并不合理。从「按现处使用和评估不真」直接得到零信度，就会放弃这个赌注。第 235 页把这一推理同「若相信非 p，就应给 p 很低信度」分开。

### 3702

概念与条件　[`outright_belief_and_credence_in_heads`](../../PhilosophyLean/Assessment.lean#L2138)

正面和非正面都有可能。若断然相信的事都在仍然开放的每条历史上真，两边就都没有得到断然相信。再按去引号的理解，把相信「出正面不真」等同于相信不会出正面，当事人便没有相信「出正面不真」。她却可以看出「出正面」在现下使用和评估不真。以这种看法作条件的原则就会要求给正面很低的信度，以相信不会出正面作条件的原则在这里却没有加上限制。

~~~text
∀(W : 𝒰) (s, heads : W → Prop) (believes, takesUntrue : (W → Prop) → Prop) (takesUntrueHere : (W → Prop) → (W → Prop) → Prop) . (∃(w : W) . s(w) ∧ heads(w)) ⟶ (∃(w : W) . s(w) ∧ ¬heads(w)) ⟶ (∀(p : W → Prop) . believes(p) ⟶ allAt(s, p)) ⟶ (takesUntrue(heads) ↔ believes(λ(w : W) . ¬heads(w))) ⟶ takesUntrueHere(s, heads) ⟶ ¬allAt(s, heads) ∧ ¬allAt(s, λ(w : W) . ¬heads(w)) ∧ ¬believes(heads) ∧ ¬believes(λ(w : W) . ¬heads(w)) ∧ ¬takesUntrue(heads) ∧ (∀(oughtLow : Prop) . (takesUntrue(heads) ⟶ oughtLow) ∧ ((takesUntrueHere(s, heads) ⟶ oughtLow) ↔ oughtLow))
~~~

**范围**　两项结果都没有在每条历史上为真。当事人看出前一项依当前语境不真，是另给的信念。末项指应当给正面很低的信度。第 236 页说，一半的信度仍是可以的。

## 萨莉、乔治和偶然听见他们谈话的人

[§§10.1、10.2.1，第 240–245 页，尤见第 243 页注 5、第 244 页 Eavesdropping](<https://www.johnmacfarlane.net/reltruth.pdf#page=258>)

> nobody within earshot

乔治也没见到乔。偶然听见两人谈话的人说，乔还没有签证，去不了中国。麦克法兰让持群体读法的人把这位听者也算进去，随即指出，萨莉说话时根本没注意到此人在场。

### 3703

例证　[`joe_and_the_eavesdropper`](../../PhilosophyLean/Assessment.lean#L2159)

萨莉知道的事容许乔在中国。旁听者知道乔还没有签证，据此便能排除中国。「凡听得见的人都还不能排除中国」不成立。若群体算是知道每一位听者知道的事，依群体所知也就排除了中国。

~~~text
∀(A, W : 𝒰) (hears : A → Prop) (openTo : A → W → Prop) (sally, china, visa : W → Prop) (listener : A) . might(sally, china) ⟶ hears(listener) ⟶ (∀(w : W) . openTo(listener, w) ⟶ ¬visa(w)) ⟶ (∀(w : W) . china(w) ⟶ visa(w)) ⟶ might(sally, china) ∧ ¬(∀(a : A) . hears(a) ⟶ might(openTo(a), china)) ∧ (∀(group : W → Prop) . (∀(a : A) . hears(a) ⟶ (∀(w : W) . group(w) ⟶ openTo(a, w))) ⟶ ¬might(group, china))
~~~

**范围**　对整个群体仍可能的情形，每一位听者都还没有排除。这项要求已足够用到那位旁听者的消息。第 243 页注 5 还容许合并各人所知后排除更多情形。

## 亚历克斯说钥匙可能在抽屉里

[§10.4.3，第 258–260 页，例 27、28，参照 §10.5.2 第 264 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=273>)

> for all I knew then

比利打开抽屉，没找到钥匙，着急地问亚历克斯为何那样说。亚历克斯可以申明她说的是「可能在」。麦克法兰区分当初有根据这样说和现在仍可坚持原来的断言。

### 3680

推论　[`eliminate_possibility`](../../PhilosophyLean/Assessment.lean#L217)

原来的信息容许钥匙在抽屉里。添上当时钥匙不在里面这条消息，就没有那样的可能世界了。

~~~text
∀(W : 𝒰) (i, p : W → Prop) . might(i, p) ⟶ might(i, p) ∧ ¬might(update(i, λ(w : W) . ¬p(w)), p)
~~~

**范围**　这里更新的是钥匙的位置。对还要依据信息集求值的句子，收缩以后须用新集合再算。

### 3704

例证　[`alex_and_the_keys`](../../PhilosophyLean/Assessment.lean#L2175)

亚历克斯原有的消息容许钥匙在抽屉里。获知当时钥匙不在里面后，按评估敏感的读法，原话虽满足自评的真值要求，现在若还在案就须收回。只报告当时所知，今天重评仍真，撤回规则便没有这项要求。

~~~text
∀(W : 𝒰) (before, inDrawer : W → Prop) . might(before, inDrawer) ⟶ ([possible : Claim(W → Prop) ≔ assessed(λ(i : W → Prop) . might(i, inDrawer))] [after : W → Prop ≔ update(before, λ(w : W) . ¬inDrawer(w))] possible(before, before) ∧ Retraction.Required(possible, ⊤, before, after) ∧ fixedReport(possible, before, after) ∧ ¬Retraction.Required(fixedReport(possible), ⊤, before, after))
~~~

**范围**　例 28 可以是在解释当初那样说的根据。若当初所断言的全部内容便是当时的信息容许钥匙在里面，她也能坚持原话。这两种理解都须看说话人的用意。

## 昨天的证明和今天的探究

[§10.4.4，第 260–261 页，例 29，参照 §§10.5.1–2 第 262–264 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=274>)

> I don’t remember whether I proved it, refuted it, or did neither

昨天证出定理 X，说它必定真，今天连昨天是否证成也忘了。按今天手里的消息，X 还有假的可能。但在批评昨天的断言时，通常会顾到昨天已有的证明。

### 3705

推论　[`forgotten`](../../PhilosophyLean/Assessment.lean#L2187)

昨天的消息保证 X 在每个未排除的世界都真。今天还容许 X 假，就有一个今天未排除、昨天已排除的世界。照今天的消息，「X 必定为真」不成立。

~~~text
∀(W : 𝒰) (before, now, p : W → Prop) . allAt(before, p) ⟶ might(now, λ(w : W) . ¬p(w)) ⟶ allAt(before, p) ∧ ¬allAt(now, p) ∧ (∃(w : W) . now(w) ∧ ¬before(w))
~~~

**范围**　两组信息取自例 29。究竟选取哪一组，第 261 页要看此次评估的用意。

## 「可能」与「必定」的否定

[§§10.5.2–3，第 264–265 页，式 30、31](<https://www.johnmacfarlane.net/reltruth.pdf#page=279>)

> this account of negation vindicates the equivalences

「可能」在信息集里找一个满足内句的世界，「必定」要求每一个世界都满足。否定在同一个索引上翻转真值。三项条款合用就有这两条等值式。

### 3706

推论　[`modal_duals`](../../PhilosophyLean/Assessment.lean#L2202)

「不可能 p」同「必定非 p」等值。「并非必定 p」同「可能非 p」等值。

~~~text
∀(W : 𝒰) (i, p : W → Prop) . (¬might(i, p) ↔ allAt(i, λ(w : W) . ¬p(w))) ∧ (¬allAt(i, p) ↔ might(i, λ(w : W) . ¬p(w)))
~~~

**范围**　第二个等值式由否定全称判断取出反例，用到经典反证。固定索引里的信息集，内句在该集的各世界上求值。

## 「据我所知」移到谁的消息上求值

[§10.5.4，第 265–267 页，FAK、例 32–35、注 19–22](<https://www.johnmacfarlane.net/reltruth.pdf#page=279>)

> in every possible world not excluded by what I know now

指定一个人或群体，改在他于求值时刻、求值世界所掌握的信息中求值。第 265 页展示式用 some，雨例却说 every。例 34、35 的等值和第 266 页注 20 的证明都支持展示式。

### 3707

推论　[`fak_absorbs_might`](../../PhilosophyLean/Assessment.lean#L2217)

先把信息换成指定者所知的情形，再看内句，「据我所知，p」与「据我所知，可能 p」等值。

~~~text
∀(W : 𝒰) (info : W → W → Prop) (φ : Sentence(W)) (i : W → Prop) (w : W) . fak(info, possibleAt(φ), i, w) ↔ fak(info, φ, i, w)
~~~

**范围**　按展示式，两次都在同一范围中找见证。同一个世界就可以用两次。内句也能读取这份信息，范围为空时两式同假。

### 3708

校读　[`rain_and_the_quantifier_in_fak`](../../PhilosophyLean/Assessment.lean#L2228)

据说话人所知，雨和无雨都还有可能。按第 265 页公式，「据我所知，正在下雨」和「据我所知，可能正在下雨」都真。若依同页雨例的 every，只有后一句为真。

~~~text
∀(W : 𝒰) (info : W → W → Prop) (rain, i : W → Prop) (w : W) . might(info(w), rain) ⟶ might(info(w), λ(v : W) . ¬rain(v)) ⟶ fak(info, fact(rain), i, w) ∧ fak(info, possibleAt(fact(rain)), i, w) ∧ ¬accept(fact(rain), info(w)) ∧ accept(possibleAt(fact(rain)), info(w))
~~~

**范围**　后两项把内句放到新信息集的每个世界上求值。公式和第 266 页注 20 用 some，正文还说例 34 和 35 在每个求值点都同真同假，宜依公式。

## 先假定乔在中国，再看还能否在波士顿

[§10.5.5，第 267–271 页，图 10.1、10.2，例 36–45，注 25](<https://www.johnmacfarlane.net/reltruth.pdf#page=284>)

> there is no world in the shifted information state at which Joe is in Boston

图中六处都还可能。假定乔在中国后留下上海和北京，才排除波士顿。通常要检查原信息内每个接受前件的极大子集，看其中是否也接受后件。注 25 容许有几个这样的子集，也容许空集。

### 3709

推论　[`factual_update`](../../PhilosophyLean/Assessment.lean#L2248)

若前件的真值只依所取世界而定，那么条件句在给定索引上为真，恰在原信息和前件外延的交集接受后件时。

~~~text
∀(W : 𝒰) (i, p : W → Prop) (ψ : Sentence(W)) (w : W) . indicative(fact(p), ψ, i, w) ↔ accept(ψ, update(i, p))
~~~

**范围**　在原信息内找极大子集，交集自己接受前件，又包含所有接受前件的子集，因而是唯一的极大者。这里据图 10.2 和注 25 限定比较范围。

### 3710

例证　[`boston_china`](../../PhilosophyLean/Assessment.lean#L2265)

假定乔有可能在中国，也有可能在波士顿，却不能同时在两地。原信息不接受「乔不可能在波士顿」，却接受「若乔在中国，他就不可能在波士顿」。

~~~text
∀(W : 𝒰) (i, china, boston : W → Prop) . might(i, china) ⟶ might(i, boston) ⟶ (∀(w : W) . china(w) ⟶ ¬boston(w)) ⟶ might(i, china) ∧ might(i, boston) ∧ ¬accept(impossibleAt(boston), i) ∧ accept(indicative(fact(china), impossibleAt(boston)), i)
~~~

**范围**　假定乔在中国，图中只留下上海、北京两处。后件用这时的信息重评。

## 乔在波士顿，同时也许不在波士顿

[§§10.3.3、10.5.5，第 253、269–271 页，例 21、22、42–45](<https://www.johnmacfarlane.net/reltruth.pdf#page=285>)

> the empty set of possibilities

两句条件句用同一前件，一句说乔就可能在中国，另一句说他就带着冬衣。要接受这个前件，信息集须处处满足乔在波士顿，又要容许他不在。书中用直陈语气的预设解释两句听来都难懂。

### 3711

推论　[`yalcin`](../../PhilosophyLean/Assessment.lean#L2280)

信息集接受「乔在波士顿，同时也许不在波士顿」，当且仅当它是空集。

~~~text
∀(W : 𝒰) (p, i : W → Prop) . accept(λ(j : W → Prop) (w : W) . p(w) ∧ might(j, λ(v : W) . ¬p(v)), i) ↔ (∀(w : W) . ¬i(w))
~~~

**范围**　若还有一个世界留下，按前半句，每个留下的世界都要把乔放在波士顿。按后半句，其中又得有一处把他放在别处。

## 尼科在办公室里没看窗外

[§§10.3.3、10.5.5，第 252–253、271 页，例 19、20，注 26](<https://www.johnmacfarlane.net/reltruth.pdf#page=285>)

> a good inference in the sense of being acceptance-preserving

例 19 由下雨则街面不干、街面干推出没下雨。例 20 把后件改成街面不可能干，第二前提改为街面可能干。尼科拉着百叶窗，若照例 20 推理，不看窗外就能断定没下雨。

### 3712

推论　[`dry_streets`](../../PhilosophyLean/Assessment.lean#L2291)

若原信息接受「下雨则街面不干」，又在每个未排除的世界都街面干，就在每个这样的世界都没有下雨。

~~~text
∀(W : 𝒰) (i, rain, dry : W → Prop) . accept(indicative(fact(rain), fact(λ(w : W) . ¬dry(w))), i) ⟶ allAt(i, dry) ⟶ allAt(i, λ(w : W) . ¬rain(w))
~~~

**范围**　若还有下雨的世界，假定下雨后它也保留下来。按街面干这一前提，那里街面干。按条件句的后件，那里街面不干。因而例 19 的推论能保持接受。

### 3713

校读　[`rain_and_possibly_dry_streets`](../../PhilosophyLean/Assessment.lean#L2301)

雨还可能，街面干也还可能，未排除的情形中两者不同时出现。于是原信息接受「若下雨，街面就不可能干」和「街面可能干」。原信息容许没有下雨，却不接受「没有下雨」。

~~~text
∀(W : 𝒰) (i, rain, dry : W → Prop) . might(i, rain) ⟶ might(i, dry) ⟶ (∀(w : W) . i(w) ⟶ rain(w) ⟶ ¬dry(w)) ⟶ accept(indicative(fact(rain), impossibleAt(dry)), i) ∧ accept(possibleAt(fact(dry)), i) ∧ might(i, λ(w : W) . ¬rain(w)) ∧ ¬allAt(i, λ(w : W) . ¬rain(w))
~~~

**范围**　第 271 页末步指出有不下雨的世界，取街面干的世界即可。要让结论「没有下雨」不在每处都真，还得保留一个下雨的世界。两条前提容许这样做。

## 莱特说「若他意识到你可能在苏黎世」

[§10.5.7，第 276–277 页，例 59–62](<https://www.johnmacfarlane.net/reltruth.pdf#page=290>)

> for all he knows

邦德在伦敦和莱特一起窃听布洛菲尔德。两人知道邦德在哪里。莱特希望布洛菲尔德发现那条指向苏黎世的假线索。例 61、62 把「据他所知」说全，补语就能满足「意识到」的事实性要求。

### 3714

例证　[`blofelds_information_about_bond`](../../PhilosophyLean/Assessment.lean#L2319)

据布洛菲尔德所知，邦德可能在苏黎世。莱特知道邦德在伦敦，两地又不可能同在。于是明说「据布洛菲尔德所知，邦德可能在苏黎世」，无论外层取谁的信息都真。直接用莱特的信息说可能在苏黎世却不真。至少有一种布洛菲尔德没排除的可能已被莱特排除。

~~~text
∀(W : 𝒰) (blofeld : W → W → Prop) (leiter, london, zurich : W → Prop) (w : W) . might(blofeld(w), zurich) ⟶ allAt(leiter, london) ⟶ (∀(v : W) . london(v) ⟶ ¬zurich(v)) ⟶ (∀(i : W → Prop) . fak(blofeld, possibleAt(fact(zurich)), i, w)) ∧ ¬possibleAt(fact(zurich), leiter, w) ∧ (∃(v : W) . blofeld(w, v) ∧ ¬leiter(v))
~~~

**范围**　例 61、62 中，「意识到」的补语把「可能」放在「据他所知」之内。证明调用第 3707 条。麦克法兰认为例 59、60 也在表达这个内容，谈话已经使省掉的限定可以听出来。

## 乔相信的事有一件是真的

[§10.6，第 277–279 页，例 63，注 32、33](<https://www.johnmacfarlane.net/reltruth.pdf#page=292>)

> Joe believes something true

从可能下雨过到「可能下雨」这件事是真的，再用乔相信可能下雨推出乔相信一件真事。即使同意把补语当作内容，关于相信可能下雨与尚未排除下雨的心理关系，还有不同看法。

### 3715

推论　[`something_true`](../../PhilosophyLean/Assessment.lean#L2335)

若按所给信息有可能下雨，乔又相信可能下雨，就有一件他相信的事在这个世界和这份信息下为真。

~~~text
∀(W : 𝒰) (believes : Sentence(W) → Prop) (rain, i : W → Prop) (w : W) . might(i, rain) ⟶ believes(possibleAt(fact(rain))) ⟶ (∃(φ : Sentence(W)) . believes(φ) ∧ φ(i, w))
~~~

**范围**　取「可能下雨」作那件事即可。例 63 用的是补语指明的内容。

## 该扔掉三只橡皮鸭

[§§11.1.2–3，第 282–284 页，Objective Ought](<https://www.johnmacfarlane.net/reltruth.pdf#page=297>)

> we would not risk a child’s life for the price of three rubber duckies

厂里每一百只橡皮鸭有一只渗毒，给孩子买回的三只是否安全还不知道。若知道全部事实，只消扔掉有毒的。即使极有可能三只都安全，为这点钱让孩子冒险也不值得。

### 3716

推论　[`the_three_rubber_duckies`](../../PhilosophyLean/Assessment.lean#L2343)

三只橡皮鸭每只渗出毒物的概率都是百分之一。若按全部事实只该扔掉有毒的，客观上该把三只全留下的概率就至少有百分之九十七，超过该全扔掉的概率。考虑孩子要冒的风险，若我们该全扔掉，就不能一概选择最可能符合客观要求的行动。

~~~text
∀(W, A : 𝒰) (mass : (W → Prop) → ℕ) (u : ℕ) (first, second, third : W → Prop) (objective : A → W → Prop) (deliberative : A → Prop) (keepAll, throwAll : A) . 0 < u ⟶ mass(λ(_w : W) . ⊤) = 100 · u ⟶ mass(first) = u ⟶ mass(second) = u ⟶ mass(third) = u ⟶ (∀(p, q : W → Prop) . (∀(w : W) . p(w) ⟶ q(w)) ⟶ mass(p) ≤ mass(q)) ⟶ (∀(p, q : W → Prop) . mass(λ(w : W) . p(w) ∨ q(w)) ≤ mass(p) + mass(q)) ⟶ (∀(w : W) . first(w) ∨ second(w) ∨ third(w) ∨ objective(keepAll, w)) ⟶ (∀(w : W) . objective(throwAll, w) ⟶ first(w) ∧ second(w) ∧ third(w)) ⟶ deliberative(throwAll) ⟶ 97 · u ≤ mass(objective(keepAll)) ∧ mass(objective(throwAll)) < mass(objective(keepAll)) ∧ ¬(∀(a : A) . deliberative(a) ⟶ (∀(b : A) . mass(objective(b)) ≤ mass(objective(a))))
~~~

**范围**　第 283 页只说「极有可能」。这里用同分母的分数计算，只须事件包含和并集上界，无须假定毒性风险彼此独立。全扔掉的理由取自原例中对孩子安危的判断。

## 押哪匹马与听取建议

[§§11.1.1、11.1.3、11.2–3，第 281–286 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=298>)

> ought not bet on Blue Blazer

押注人看往绩，要押 Blue Blazer。知情者知道它今晚会受药物影响，劝押 Exploder。押注人听说内情之后会赞同建议。两人商量的始终是这一次该押哪匹马。

### 3717

例证　[`advice_about_blue_blazer`](../../PhilosophyLean/Assessment.lean#L2387)

按押注人起初的消息该押 Blue Blazer。按建议人的消息、也按押注人后来得到的消息，都该避开这匹马。若各按发言时掌握的信息，两个判断可以都准确。若用同一评估处的信息衡量，两句就不能都准确。各自在说话时自评为真，押注人后来会赞同建议，并须收回仍在案的旧断言。

~~~text
∀(C : 𝒰) (backBlue, avoidBlue : C → Prop) (bettor, adviser, informed : C) . (∀(c : C) . avoidBlue(c) ⟶ ¬backBlue(c)) ⟶ backBlue(bettor) ⟶ avoidBlue(adviser) ⟶ avoidBlue(informed) ⟶ (∀(a : C) . personal(backBlue, bettor, a) ∧ personal(avoidBlue, adviser, a)) ∧ (∀(a : C) . ¬(assessed(backBlue, bettor, a) ∧ assessed(avoidBlue, adviser, a))) ∧ assessed(backBlue, bettor, bettor) ∧ assessed(avoidBlue, adviser, adviser) ∧ assessed(avoidBlue, adviser, informed) ∧ Retraction.Required(assessed(backBlue), ⊤, bettor, informed)
~~~

**范围**　建议人知道马被下了药。劝他别押这匹马和把下药的事告诉他，是两件事。末一步取押注人自己已经获悉消息的场合。证明以同处不能既该押又该避开为条件。

## 俄狄浦斯打了路上的老人

[§11.4，第 288–291 页，Choices、Ranking、Requires、Optimal、注 10](<https://www.johnmacfarlane.net/reltruth.pdf#page=304>)

> striking his father

俄狄浦斯选了打老人，因而也打了自己的父亲。他不知道老人是谁，打父亲就不在他的选择之中。麦克法兰让最优选择所要求的事也成为义务，注 10 点明科洛德尼在此处与他分歧。

### 3718

推论　[`inherited_duty`](../../PhilosophyLean/Assessment.lean#L2403)

若行动之间的要求关系传递，且应做甲、做甲就须做乙，则也应当做乙。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) . (∀(x, y, z : A) . needs(d, x, y) ⟶ needs(d, y, z) ⟶ needs(d, x, z)) ⟶ (∀(x, y : A) . duty(d, x) ⟶ needs(d, x, y) ⟶ duty(d, y))
~~~

**范围**　每项最优选择都要求做甲，因而也都要求做乙。乙即使不能直接选也一样。第 290 页注 10 明说科洛德尼不同意这项义务推论。

## 救湖里的孩子

[§11.4，第 290–291 页，Deliberative Ought](<https://www.johnmacfarlane.net/reltruth.pdf#page=305>)

> suppose that two children, A and B, are drowning in a lake

救甲、救乙和救其中一人是书里列出的三项最优行动，每一项都免不了下水。假如两个孩子其实是双胞胎，救其中一人就救了一名双胞胎，救人者也许一辈子不知道。

### 3719

推论　[`rescue`](../../PhilosophyLean/Assessment.lean#L2411)

救甲和救乙都是最优行动，救了其中一个仍可不救另一个。若每项最优行动都要求救人，就应当救人，却没有一定要救甲或一定要救乙的义务。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (x, y, one : A) . topChoice(d, x) ⟶ topChoice(d, y) ⟶ ¬needs(d, x, y) ⟶ ¬needs(d, y, x) ⟶ (∀(z : A) . topChoice(d, z) ⟶ needs(d, z, one)) ⟶ duty(d, one) ∧ ¬duty(d, x) ∧ ¬duty(d, y)
~~~

**范围**　拿救乙这个最优选择即可看出救甲并非每项最优选择都要求的事。用救甲也可说明救乙的情形。

### 3720

例证　[`saving_a_twin`](../../PhilosophyLean/Assessment.lean#L2422)

救甲、救乙、救其中一人是全部最优选择。没有指定救甲或指定救乙的义务，却应救其中一人，也应下水。若两个孩子恰是双胞胎，便还应当救一名双胞胎。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (a, b, one, enter, twin : A) . (∀(x : A) . topChoice(d, x) ↔ x = a ∨ x = b ∨ x = one) ⟶ (∀(x, y, z : A) . Deliberation.needs(d, x, y) ⟶ Deliberation.needs(d, y, z) ⟶ Deliberation.needs(d, x, z)) ⟶ Deliberation.needs(d, a, one) ⟶ Deliberation.needs(d, b, one) ⟶ Deliberation.needs(d, one, one) ⟶ ¬Deliberation.needs(d, a, b) ⟶ ¬Deliberation.needs(d, b, a) ⟶ Deliberation.needs(d, one, enter) ⟶ Deliberation.needs(d, one, twin) ⟶ ¬duty(d, a) ∧ ¬duty(d, b) ∧ duty(d, one) ∧ duty(d, enter) ∧ duty(d, twin)
~~~

**范围**　每项最优选择都要求救一人，救一人又免不了下水、免不了救一名双胞胎。这里用到行动要求的传递性。两个孩子的亲属关系是否为救人者所知，不影响这项要求。

## 「两口都不堵」与式 9 中的两项否定

[§11.5.1，第 291–293 页，式 8、9](<https://www.johnmacfarlane.net/reltruth.pdf#page=306>)

> The right conclusion to draw is the negation of (8)

眼下不知十名矿工都在哪口井，沙袋只够堵一口。堵错了十人全死，两口都不堵就能救出九人。第 292 页用式 9 否定两项具体义务，次页用「应当两口都不堵」说明原信息下的判断。

### 3681

概念与条件　[`blocking_neither_and_the_two_negations`](../../PhilosophyLean/Assessment.lean#L260)

设有最优选择，凡采取了就得两口都不堵的行动，都不要求堵甲井，也不要求堵乙井。若应当两口都不堵，便没有堵甲井的义务，也没有堵乙井的义务。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (blockA, blockB, neither : A) . (∃(x : A) . topChoice(d, x)) ⟶ (∀(x : A) . Deliberation.needs(d, x, neither) ⟶ ¬Deliberation.needs(d, x, blockA) ∧ ¬Deliberation.needs(d, x, blockB)) ⟶ duty(d, neither) ⟶ ¬duty(d, blockA) ∧ ¬duty(d, blockB)
~~~

**范围**　第 292 页式 9 在两个「应当」外面分别取否定，第 293 页说的是应当两口都不堵。由后一句推出前两项否定，取一个最优选择，利用行动要求的不相容。

## 分别假定矿工在甲井和在乙井

[§§10.5.5、11.5.1，第 269–270、291–294 页，式 5–11](<https://www.johnmacfarlane.net/reltruth.pdf#page=307>)

> the contracted state

已知矿工必在两井之一。假定在甲井，只留下甲井世界来评「应当堵甲井」。假定在乙井就只留下乙井世界。结论的析取又用最初位置未明的信息来评。

### 3721

推论　[`what_the_miner_premises_require`](../../PhilosophyLean/Assessment.lean#L2445)

接受例 5–7，恰好要求原信息中的每处情形都把矿工放在甲井或乙井，只保留甲井的情形便接受应堵甲井，只保留乙井的情形便接受应堵乙井。

~~~text
∀(W : 𝒰) (s, inA, inB : W → Prop) (oughtA, oughtB : Sentence(W)) . (accept(indicative(fact(inA), oughtA), s) ∧ accept(indicative(fact(inB), oughtB), s) ∧ accept(fact(λ(w : W) . inA(w) ∨ inB(w)), s)) ↔ ((∀(w : W) . s(w) ⟶ inA(w) ∨ inB(w)) ∧ accept(oughtA, update(s, inA)) ∧ accept(oughtB, update(s, inB)))
~~~

**范围**　矿工的位置只随世界变。两句义务判断各用收缩后的信息求值。从原信息中被接受的条件句推出收缩后的后件，对收缩后留下的每个世界应用一次第 270 页的条款。

### 3722

推论　[`miners_with_the_original_information`](../../PhilosophyLean/Assessment.lean#L2473)

矿工必居一井，缩到甲井便应堵甲井，缩到乙井便应堵乙井，位置未明则应两口都不堵。若原信息非空、有最优选择，且行动不能既要求不堵又要求堵其中一口，原信息便接受例 5–7 和 9，却不接受例 8 的义务析取。

~~~text
∀(W, A : 𝒰) (s, inA, inB : W → Prop) (situation : Situation(W, A)) (blockA, blockB, neither : A) . (∃(w : W) . s(w)) ⟶ (∀(w : W) . s(w) ⟶ inA(w) ∨ inB(w)) ⟶ accept(obligation(situation, blockA), update(s, inA)) ⟶ accept(obligation(situation, blockB), update(s, inB)) ⟶ accept(obligation(situation, neither), s) ⟶ (∀(w : W) . s(w) ⟶ (∃(x : A) . topChoice(choicesAt(situation, s, w), x))) ⟶ (∀(w : W) . s(w) ⟶ (∀(x : A) . Situation.requires(situation, w, x, neither) ⟶ ¬Situation.requires(situation, w, x, blockA) ∧ ¬Situation.requires(situation, w, x, blockB))) ⟶ accept(indicative(fact(inA), obligation(situation, blockA)), s) ∧ accept(indicative(fact(inB), obligation(situation, blockB)), s) ∧ accept(fact(λ(w : W) . inA(w) ∨ inB(w)), s) ∧ accept(λ(i : W → Prop) (w : W) . ¬obligation(situation, blockA, i, w) ∧ ¬obligation(situation, blockB, i, w), s) ∧ ¬accept(λ(i : W → Prop) (w : W) . obligation(situation, blockA, i, w) ∨ obligation(situation, blockB, i, w), s)
~~~

**范围**　固定行动者和时刻，可选项与行动的要求随世界定，排序还随信息变。三处该怎么做取第 293 页的实质判断。末步用原信息中的一个世界说明例 8 未被接受。

## 由下雨到应当相信下雨

[§§3.4、11.5.2，第 68–70、294–296 页，式 12–17、注 14–16](<https://www.johnmacfarlane.net/reltruth.pdf#page=310>)

> ignorant about whether it is raining

吉巴德以为由下雨能推出应当相信下雨。麦克法兰同意下雨一经接受，应当相信下雨也就得到接受，并解释例 17 的条件句为何成立。例 12 在实际处为真还可能伴随无知。

### 3723

推论　[`ought_conditional`](../../PhilosophyLean/Assessment.lean#L2498)

设凡信息集中的世界都在下雨，便该相信下雨。这样，每个求值点上「若下雨，就该相信下雨」都真，每个接受下雨的信息集也都接受该相信下雨。

~~~text
∀(W : 𝒰) (p : W → Prop) (oughtBelieve : Sentence(W)) . (∀(j : W → Prop) . allAt(j, p) ⟶ accept(oughtBelieve, j)) ⟶ (∀(i : W → Prop) . (∀(w : W) . indicative(fact(p), oughtBelieve, i, w)) ∧ (accept(fact(p), i) ⟶ accept(oughtBelieve, i)))
~~~

**范围**　假定下雨，就只留下下雨的世界。由清一色下雨的信息得到相信义务，是这里用到的规范判断。

### 3724

反例　[`rain_at_an_ignorant_context`](../../PhilosophyLean/Assessment.lean#L2509)

实际在下雨，当事人的消息还容许没下雨。在这种无知情形下没有相信下雨的义务，而清一色下雨的信息足以支持这项义务。于是例 17 的条件句在每个索引上都真，当下却没有接受下雨。由例 12 到 13 的推论在逐点、绝对、对角三种意义下都不保真。

~~~text
∀(C, W : 𝒰) (world : C → W) (info : C → W → Prop) (rain : W → Prop) (shouldBelieve : Sentence(W)) (c : C) . info(c, world(c)) ⟶ rain(world(c)) ⟶ might(info(c), λ(w : W) . ¬rain(w)) ⟶ (∀(i : W → Prop) . allAt(i, rain) ⟶ accept(shouldBelieve, i)) ⟶ (might(info(c), λ(w : W) . ¬rain(w)) ⟶ ¬shouldBelieve(info(c), world(c))) ⟶ ([r : Claim(C) ≔ personal(λ(u : C) . rain(world(u)))] [o : Claim(C) ≔ λ(u, a : C) . shouldBelieve(info(a), world(u))] (∀(i : W → Prop) (w : W) . indicative(fact(rain), shouldBelieve, i, w)) ∧ ¬accept(fact(rain), info(c)) ∧ ¬(∀(i : W → Prop) (w : W) . rain(w) ⟶ shouldBelieve(i, w)) ∧ ¬absolute(r, o) ∧ ¬diagonal(r, o))
~~~

**范围**　两处相信义务的判断取作前提。使用语境给世界，评估语境给信息。只须让两处都是这个雨中不知雨的场合，三种后承就都有了反例。

## 简还没拿到化验结果

[§11.7，第 299–302 页，例 25–30，J1–J5](<https://www.johnmacfarlane.net/reltruth.pdf#page=315>)

> It is possible that the printout says Negative

约翰的化验单已打印好，没人看过。阴性排除患癌，阳性还得再查。简觉得，若她现在就有把握知道约翰可能患癌，似乎就能排除报告写着阴性。这一步是 J2。

### 3725

反例　[`janes_negative_test_result`](../../PhilosophyLean/Assessment.lean#L2532)

阴性会排除约翰患癌。简尚未看报告，阴性和患癌各有可能。她的例 28、29 都得到接受，例 30 却没有。取尚未排除的一处报告为阴性的世界，J2 的两条前提都真，结论「报告上没写阴性」却假。

~~~text
∀(W : 𝒰) (i, negative, cancer : W → Prop) . might(i, negative) ⟶ might(i, cancer) ⟶ (∀(w : W) . i(w) ⟶ negative(w) ⟶ ¬cancer(w)) ⟶ accept(indicative(fact(negative), impossibleAt(cancer)), i) ∧ accept(possibleAt(fact(cancer)), i) ∧ ¬accept(fact(λ(w : W) . ¬negative(w)), i) ∧ (∃(w : W) . i(w) ∧ indicative(fact(negative), impossibleAt(cancer), i, w) ∧ possibleAt(fact(cancer), i, w) ∧ negative(w))
~~~

**范围**　推法同第 252 页的例 20。阳性还得再查，不要求阳性就一定患病。证明只查 J2 用到的推论，简还不知道报告写的什么。

## 两口井的堵法与井下的工具

[§11.7，第 302–303 页，E1–E4、F1–F4](<https://www.johnmacfarlane.net/reltruth.pdf#page=317>)

> If the miners are in shaft A, they have a jackhammer

E 由所在的井口推断可能负有的义务。F 换成工具，甲井对应风镐，乙井对应喷灯。把假定位置后所得的判断带回原信息，工具还在，义务却得重评。

### 3726

反例　[`the_two_possibilities_in_E`](../../PhilosophyLean/Assessment.lean#L2558)

矿工必在且只在一口井，两井都尚有可能。可以给出一套排序，既让 E1、E2 的两条条件句和 E3 的两个可能判断成立，又使原信息下应当两口都不堵。于是 E4 说的「可能应堵甲井」和「可能应堵乙井」都不成立。

~~~text
∀(W : 𝒰) (s, inA, inB : W → Prop) . might(s, inA) ⟶ might(s, inB) ⟶ (∀(w : W) . s(w) ⟶ inA(w) ∨ inB(w)) ⟶ (∀(w : W) . s(w) ⟶ inA(w) ⟶ ¬inB(w)) ⟶ (∃(d : Situation(W, ShaftAction)) . accept(indicative(fact(inA), obligation(d, ShaftAction.blockA)), s) ∧ accept(indicative(fact(inB), obligation(d, ShaftAction.blockB)), s) ∧ might(s, inA) ∧ might(s, inB) ∧ accept(obligation(d, ShaftAction.neither), s) ∧ ¬might(s, obligation(d, ShaftAction.blockA, s)) ∧ ¬might(s, obligation(d, ShaftAction.blockB, s)))
~~~

**范围**　只取三种互不相容的堵井决定。在原信息及两种收缩中，分别把第 293 页指定的选择排在其余两项之上。其余两项不作比较。这是说明原书的判断可以共存，三处的优劣仍取自原例。

### 3727

推论　[`F_valid`](../../PhilosophyLean/Assessment.lean#L2618)

若矿工可能在甲井，且接受「若在甲井就有风镐」，则他们可能有风镐。

~~~text
∀(W : 𝒰) (i, p, q : W → Prop) . might(i, p) ⟶ accept(indicative(fact(p), fact(q)), i) ⟶ might(i, q)
~~~

**范围**　在甲井的世界也在收缩后的信息中，那里有风镐，放回原信息，风镐也还在。同一步用于乙井和喷灯便得 F4。

## 救出十人胜过其他选择

[§§11.4、11.7，第 289–291、304 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=318>)

> That action outranks all others

若届时知道矿工都在甲井，救出全体就是能选择的行动。即便按原先的消息衡量，它也优于其他方案。在这种情形下，查明这项行动要求什么，就能知道应做什么。

### 3736

推论　[`requirements_of_the_best_available_action`](../../PhilosophyLean/Assessment.lean#L243)

在能选择的行动中，若有一项胜过其余每一项，它就是唯一的最优选择。当事人应当做某件事，当且仅当采取这一行动免不了做那件事。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (x : A) . outranksOthers(d, x) ⟶ topChoice(d, x) ∧ (∀(z : A) . topChoice(d, z) ⟶ z = x) ∧ (∀(y : A) . duty(d, y) ↔ Deliberation.needs(d, x, y))
~~~

**范围**　第 304 页假定届时能选择救出全体，且这项行动胜过其余各项。其余行动之间仍可有无从比较的情形。最优行动所要求的事也未必都是能直接选择的。

## 听井里的响动和一小时后的选择

[§11.7，第 303–304 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=318>)

> Ought I to close shaft A in an hour?

一小时后才需动手。现在可以先听一听哪口井里有响动。未来能否选择救出全体，得看到了那时掌握的知识和能力。即使仍用现在的信息给各行动排序，这一项也会影响届时的义务。

### 3728

例证　[`an_hour_before_the_flood`](../../PhilosophyLean/Assessment.lean#L2627)

现在无法选择救出全体，不堵是一个最优选择，做它不必堵甲井。因而现在没有堵甲井的义务。一小时后若能选择救出全体，这项行动又胜过其余各项、要求堵甲井，就应当救出全体，也应当堵甲井。

~~~text
∀(W, A : 𝒰) (now, later : Situation(W, A)) (i : W → Prop) (w : W) (saveAll, neither, blockA : A) . ¬Situation.available(now, w, saveAll) ⟶ topChoice(choicesAt(now, i, w), neither) ⟶ ¬Situation.requires(now, w, neither, blockA) ⟶ outranksOthers(choicesAt(later, i, w), saveAll) ⟶ Situation.requires(later, w, saveAll, saveAll) ⟶ Situation.requires(later, w, saveAll, blockA) ⟶ ¬obligation(now, blockA, i, w) ∧ ¬Situation.available(now, w, saveAll) ∧ Situation.available(later, w, saveAll) ∧ obligation(later, saveAll, i, w) ∧ obligation(later, blockA, i, w)
~~~

**范围**　固定世界和现下的信息参数，改变求值时间。后来能否选择救出全体取决于届时的知识与能力。这里只论届时已弄清人在甲井的情形。

## 怀孕之初可以预见的撤回

[§12.1，第 306–310 页，Reflection-Assertion I、II，Reflection-Belief I、II(a)、II(b)、III](<https://www.johnmacfarlane.net/reltruth.pdf#page=320>)

> It might be a boy and it might be a girl

初闻有孕，两种可能都还在，约九个月后会排除其中一种。麦克法兰先考察预见撤回和现在作断言的关系，再谈信念。第 309 页分开预计以后会看出原先自评就不真，和预计按后来的消息重评会不真。

### 3729

例证　[`the_prediction_of_later_retraction`](../../PhilosophyLean/Assessment.lean#L2645)

怀孕之初，「可能是男孩，也可能是女孩」自评为真，尚无须收回。预见的每一种后来信息都会排除至少一项可能。到了那时，原来的合取断言若仍在案，便须收回。同一次使用随评估而变。

~~~text
∀(W : 𝒰) (initial, boy, girl : W → Prop) (anticipated : (W → Prop) → Prop) . might(initial, boy) ⟶ might(initial, girl) ⟶ (∃(i : W → Prop) . anticipated(i)) ⟶ (∀(i : W → Prop) . anticipated(i) ⟶ ¬might(i, boy) ∨ ¬might(i, girl)) ⟶ ([both : Claim(W → Prop) ≔ assessed(λ(i : W → Prop) . might(i, boy) ∧ might(i, girl))] both(initial, initial) ∧ ¬Retraction.Required(both, ⊤, initial, initial) ∧ (∀(i : W → Prop) . anticipated(i) ⟶ Retraction.Required(both, ⊤, initial, i)) ∧ ¬fixedExtension(both))
~~~

**范围**　只给定预计分娩后会掌握的信息所满足的条件。两处真值对应第 309 页 II(a)、II(b) 所说的不同评估位置。能否预期日后有充分根据这样判断、现在相信是否合理，另要用到反思原则。

## 为了眼下的事找能听取意见的人

[§12.2，第 311–313 页，参照 §8.3 第 188–189 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=325>)

> a small retaining wall to hold a garden

筑花园挡土墙，听有经验的承包商就够了。建造耗资数百万的大坝，得问专业土木工程师。按麦克法兰的设想，查一项知识归属，是为了找到在手头这件事上可以信赖的消息来源。

### 3730

概念与条件　[`gaps_suffice`](../../PhilosophyLean/Assessment.lean#L2665)

要说主体知道 p，三个条件合起来正好够用。p 真，主体也相信 p，且现行标准涉及的备选之中没有他仍排除不了的反例。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) (b : Prop) (r, s : W → Prop) . knows(p, w, b, r, s) ↔ p(w) ∧ b ∧ ¬might(s, gaps(p, r))
~~~

**范围**　由不存在这种反例推出每个反例都能排除，证明用了经典反证。这是把第 188–189 页的知识条款用于解释当前要查什么。

## 约翰和斯坦的两条记录

[§12.2，第 312–314 页，CURRENT\_STANDARD](<https://www.johnmacfarlane.net/reltruth.pdf#page=326>)

> by STANDARD{high}

计算机记下谁在何时知道什么。一种办法把归属时的标准随每条记录存入，另一种让现行标准管所有记录。当前取低标准，约翰原在高标准下知道雪是白的，斯坦原在低标准下知道自己有十美元。

### 3737

例证　[`john_and_stan_under_the_current_standard`](../../PhilosophyLean/Assessment.lean#L273)

约翰知道雪是白的，原记录取高标准。斯坦知道自己有十美元，原记录取低标准。若高标准把低标准的要求都包括在内，两条记录按现在的低标准都能留下。斯坦若要通过高标准，只须也必须能排除新增的、他没有十美元的情形。

~~~text
∀(W : 𝒰) (snow, ten, johnExcludes, stanExcludes, low, high : W → Prop) (johnTime, stanTime : W) (johnBelieves, stanBelieves : Prop) . (∀(v : W) . low(v) ⟶ high(v)) ⟶ knows(snow, johnTime, johnBelieves, johnExcludes, high) ⟶ knows(ten, stanTime, stanBelieves, stanExcludes, low) ⟶ knows(snow, johnTime, johnBelieves, johnExcludes, low) ∧ knows(ten, stanTime, stanBelieves, stanExcludes, low) ∧ (knows(ten, stanTime, stanBelieves, stanExcludes, high) ↔ (∀(v : W) . high(v) ⟶ ¬low(v) ⟶ ¬ten(v) ⟶ stanExcludes(v)))
~~~

**范围**　每个点包含记录中的时间。高低标准的包含关系取第 314 页先行考虑的分级办法。改用高标准查斯坦，仍查他在所记时刻相信什么、能排除什么。

## 牌局里谁先满一百分

[§12.2，第 313–314 页，Score per round、Running total](<https://www.johnmacfarlane.net/reltruth.pdf#page=327>)

> The first player to gain 100 points total wins

程序每局要查有没有人满一百分。逐局保存每人的得分，得把存下来的数重新相加。只存每人的总分，每打一局，每人加一次便够。书中列出比尔和萨拉前五局的分数。

### 3682

推论　[`running_total_and_score_per_round`](../../PhilosophyLean/Assessment.lean#L299)

逐局更新所得的总分，等于起分加上各局得分之和。两种算法对是否已有一百分给出相同结果。

~~~text
∀(rounds : List(ℕ)) (start : ℕ) . runningTotal(start, rounds) = start + roundSum(rounds) ∧ (100 ≤ runningTotal(start, rounds) ↔ 100 ≤ start + roundSum(rounds))
~~~

**范围**　把截至任何一局的得分表代进去，就能在那一局结束时判断是否有人胜出。书中只用得分表来算总分。

### 3683

例证　[`bills_and_saras_scores`](../../PhilosophyLean/Assessment.lean#L2676)

按书中五局的记录，比尔二十三分，萨拉五十三分，都还没赢。此后各人的总分只须在各自已有的总分上加上后来的得分。

~~~text
[bill : List(ℕ) ≔ [0, 4, 17, 2, 0]] [sara : List(ℕ) ≔ [15, 13, 3, 10, 12]] roundSum(bill) = 23 ∧ roundSum(sara) = 53 ∧ runningTotal(0, bill) < 100 ∧ runningTotal(0, sara) < 100 ∧ (∀(more : List(ℕ)) . runningTotal(0, bill ++ more) = 23 + roundSum(more) ∧ runningTotal(0, sara ++ more) = 53 + roundSum(more))
~~~

**范围**　同一后续得分表放在全称量词下，分别取出两条等式时，比尔和萨拉往后的得分可以分别代入。

## 旧标准下所知怎样推到新标准

[§12.2，第 314–315 页，Low、Medium、High，参照 §8.3 第 188–189 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=328>)

> an inferential base for conclusions

若标准只有高、中、低三级，旧记录有时能直接回答现下的询问。若标准由必须排除的备选给出，两个集合可能互不包含，可作的推断就少了。

### 3731

推论　[`transfer_exact`](../../PhilosophyLean/Assessment.lean#L2690)

给定一个真的、已相信的 p，容许各种排除能力。按第一标准知道 p，总能推出按第二标准也知道 p，恰在第二标准里的每个反例也都在第一标准之中。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) . p(w) ⟶ (∀(s, t : W → Prop) . (∀(r : W → Prop) . knows(p, w, ⊤, r, s) ⟶ knows(p, w, ⊤, r, t)) ↔ (∀(v : W) . t(v) ⟶ ¬p(v) ⟶ s(v)))
~~~

**范围**　要证必要性，只让主体能排除第一标准里使 p 为假的情形。第 314 页谈所有需要排除的备选。这里固定 p，只比较那些会使 p 假的备选。

### 3732

例证　[`johns_driveway_and_texas`](../../PhilosophyLean/Assessment.lean#L2703)

按中标准，约翰不知道车停在自家车道上，按高标准也不知道。按高标准，他知道自己出生在得克萨斯，按中标准也知道。

~~~text
∀(W : 𝒰) (car, texas, medium, high, carEvidence, texasEvidence : W → Prop) (carTime, birthReportTime : W) (believesCar, believesTexas : Prop) . (∀(v : W) . medium(v) ⟶ high(v)) ⟶ ¬knows(car, carTime, believesCar, carEvidence, medium) ⟶ knows(texas, birthReportTime, believesTexas, texasEvidence, high) ⟶ ¬knows(car, carTime, believesCar, carEvidence, high) ∧ knows(texas, birthReportTime, believesTexas, texasEvidence, medium)
~~~

**范围**　若高标准包括中标准要求排除的备选，就可以把肯定判断往下推，把否定判断往上推。这是第 314 页考虑保留旧记录时提出的一项理由。

## 约翰不再维护星期一的断言

[§§12.3.1–2，第 317–319 页，The upward path、The downward path](<https://www.johnmacfarlane.net/reltruth.pdf#page=332>)

> lazy retraction

约翰星期一为做精算，连苏回家路上遭剑齿虎袭击也须考虑。星期二放宽标准，还能维护旧话。星期三累了，索性收回。另一段故事从固定标准讲起，大型工程的风险使人渐渐提高要求，过去与现在的断言仍一道评。

### 3733

例证　[`johns_denial_and_the_new_building_projects`](../../PhilosophyLean/Assessment.lean#L2717)

星期一精算时，须考虑苏遭剑齿虎袭击而回不了家的可能，苏排除不了。若按星期二和星期三的标准她当时知道能到家，两天便都不再计这种可能。按使用处的标准，约翰星期二能维护星期一的否定，同时说苏当时知道。星期三原来不必撤回否定，改按当天的标准重评便须撤回。若建筑者凭同一根据，照日常标准知道支撑须多厚，照大型工程的标准却不知道，后一标准就有超出原来范围的要求。原来的固定标准不要求撤回，改按现行标准一同评新旧断言，就须收回旧的知识归属。

~~~text
∀(W, C : 𝒰) (getsHome, sueRules, support, builderRules : W → Prop) (suePoint, tiger, builderPoint : W) (sueBelief, builderBelief : Prop) (alternatives : C → W → Prop) (monday, tuesday, wednesday, ordinary, project : C) . alternatives(monday, tiger) ⟶ ¬getsHome(tiger) ⟶ ¬sueRules(tiger) ⟶ knows(getsHome, suePoint, sueBelief, sueRules, alternatives(tuesday)) ⟶ knows(getsHome, suePoint, sueBelief, sueRules, alternatives(wednesday)) ⟶ knows(support, builderPoint, builderBelief, builderRules, alternatives(ordinary)) ⟶ ¬knows(support, builderPoint, builderBelief, builderRules, alternatives(project)) ⟶ ([sueKnows : C → Prop ≔ λ(c : C) . knows(getsHome, suePoint, sueBelief, sueRules, alternatives(c))] [denial : C → Prop ≔ λ(c : C) . (¬sueKnows(c))] [builderKnows : C → Prop ≔ λ(c : C) . knows(support, builderPoint, builderBelief, builderRules, alternatives(c))] [invariantClaim : Claim(C) ≔ λ(_u, _a : C) . builderKnows(ordinary)] ¬alternatives(tuesday, tiger) ∧ ¬alternatives(wednesday, tiger) ∧ personal(denial, monday, tuesday) ∧ personal(sueKnows, tuesday, tuesday) ∧ ¬Retraction.Required(personal(denial), ⊤, monday, wednesday) ∧ Retraction.Required(assessed(denial), ⊤, monday, wednesday) ∧ ¬(∀(v : W) . alternatives(project, v) ⟶ alternatives(ordinary, v)) ∧ ¬Retraction.Required(invariantClaim, ⊤, ordinary, project) ∧ Retraction.Required(assessed(builderKnows), ⊤, ordinary, project) ∧ (∀(u, v, a : C) . assessed(builderKnows, u, a) ↔ assessed(builderKnows, v, a)))
~~~

**范围**　第一段始终谈苏星期一所知。原规则没有要求撤回，约翰还是自愿收回了。第二段取一个有关承重的判断，用第 3735 项说明新标准所及的范围为何不能全都在原来之内。两段都是作者设想的来历。
