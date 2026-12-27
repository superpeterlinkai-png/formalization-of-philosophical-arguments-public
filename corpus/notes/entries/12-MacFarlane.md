# 麦克法兰　逐条核读

[著述与体系](../../systems/MacFarlane.md) · [总目](../README.md) · [数据](../readings/12-MacFarlane.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 亲尝之后的断言

[§1.1，第 2–7 页，TP 与例 1–3](<https://www.johnmacfarlane.net/reltruth.pdf#page=18>)

> TP

亲口尝过，知道味道，喜欢就说可口，不喜欢就说不可口。作者列举浓缩咖啡、榴莲、两样果汁，考察明说喜恶同时又拿不准能否如此判断听起来有多奇怪。客观论仍可让物种和程度阈值随场合而变。

### 3544

推论　[`matched_tasters`](../../PhilosophyLean/Assessment.lean#L310)

同属一类的两次亲尝，若一喜欢一不喜欢，就没有只按该类取真值的标准能逐次符合这里的 TP。

~~~text
∀(C, K : 𝒰) (kind : C → K) (known, likes : C → Prop) (u, v : C) . kind(u) = kind(v) ⟶ known(u) ⟶ known(v) ⟶ likes(u) ⟶ ¬likes(v) ⟶ ¬(∃(standard : K → Prop) . firstHandTP(known, likes, λ(x, x′ : C) . standard(kind(x))))
~~~

**范围**　加了同类反应相异的实例，并把断言资格与当下判真相接。原文第 4 页说仅凭 TP 尚不足以排除客观论。

## 甘草糖和葡萄干

[§§1.2–1.2.1，第 7–13 页，例 4–15c](<https://www.johnmacfarlane.net/reltruth.pdf#page=23>)

> Licorice

说甘草糖可口，听者径直否定。改说自己喜欢，接同样的否定就显得奇怪。葡萄干那一例从同意入手，查把体验者补成哪一方能保住同意报告。

### 3545

例证　[`individual_or_group`](../../PhilosophyLean/Assessment.lean#L325)

甲亲尝且喜欢，群内乙不喜欢。个人读法符合 TP，任谁评估都是甲处真乙处假。全员喜欢的读法在甲处总假，违背 TP。

~~~text
∀(C : 𝒰) (known, likes, group : C → Prop) (u, v : C) . known(u) ⟶ group(v) ⟶ likes(u) ⟶ ¬likes(v) ⟶ firstHandTP(known, likes, personal(likes)) ∧ (∀(a : C) . personal(likes, u, a) ∧ ¬personal(likes, v, a)) ∧ (∀(a : C) . ¬collectively(group, likes, u, a)) ∧ ¬firstHandTP(known, likes, collectively(group, likes))
~~~

**范围**　第 12 页解释例 8 开头多一个否定，与第 9 页例句及第 12 页末段不合。这里按肯定全称读。假设只要求乙在群内。

### 3546

例证　[`raisins_agreement`](../../PhilosophyLean/Assessment.lean#L340)

两人实际都喜欢葡萄干是可能的。各自只认定自己喜欢，对任一方喜欢或双方都喜欢这三项，都没有共同信念。

~~~text
(∃(actual : 𝔹 → Prop) . actual(true) ∧ actual(false)) ∧ ¬eachBelieves(λ(v : 𝔹 → Prop) . v(true)) ∧ ¬eachBelieves(λ(v : 𝔹 → Prop) . v(false)) ∧ ¬eachBelieves(λ(v : 𝔹 → Prop) . v(true) ∧ v(false))
~~~

**范围**　第 13 页说谁也没认定对方喜欢。模型让每人对另一方留着两种可能。两人同意葡萄干可口是文中的判断。

## 鱼条的味道与受训后的预计

[§1.2.2，第 13–15 页，例 16 前后](<https://www.johnmacfarlane.net/reltruth.pdf#page=28>)

> educated palate

作者长大后愿收回对鱼条的赞许，又不愿说鱼条味道变了。若把当初的话解释成对受训后口味的预计，就要回到山姆上品苹果课的例子。明知口味可能改变，他眼下仍按自己的喜好说。

### 3547

推论　[`ideal_prediction`](../../PhilosophyLean/Assessment.lean#L354)

在 u 处有第一手味觉知识且喜欢这种味道。若从 u 看仍有未排除的情形 v，在 v 处并不喜欢它，则把“在所有未排除的情形中都喜欢”作为味美的充要条件，便不满足这里的 TP。

~~~text
∀(C : 𝒰) (known, likes : C → Prop) (possible : C → C → Prop) (u, v : C) . known(u) ⟶ likes(u) ⟶ possible(u, v) ⟶ ¬likes(v) ⟶ ¬firstHandTP(known, likes, λ(x, x′ : C) . ∀(y : C) . possible(x, y) ⟶ likes(y))
~~~

**范围**　要求预计在每种未排除情形中成立是重构采用的证据标准。

## 表示喜爱、报告喜爱和评说食物

[§§1.3–1.3.2，第 15–19 页，例 17–23，另见第 23 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=31>)

> Force and content

态度有别能说明一部分冲突。作者接着看人们怎样说对方错了，怎样撤回先前的断言，以及疑问、命令、祈愿里同一词还起什么作用。

### 3548

例证　[`display_report_verdict`](../../PhilosophyLean/Assessment.lean#L388)

原来喜欢后来不喜欢。直接表态、报告当时喜欢、按评估时的口味判可口，起初都合格。表态没有断言内容，表态与旧报告都不触发所设撤回要求，可口判断触发。

~~~text
∀(C : 𝒰) (likes : C → Prop) (u, a : C) . likes(u) ⟶ ¬likes(a) ⟶ passes(likes, u, u, display(true)) ∧ passes(likes, u, u, state(personal(likes))) ∧ passes(likes, u, u, state(assessed(likes))) ∧ asserted(display[C:=C](true)) = none ∧ ¬retractAct(display(true), u, a) ∧ ¬retractAct(state(personal(likes)), u, a) ∧ retractAct(state(assessed(likes)), u, a)
~~~

**范围**　只检验诚实表态和仍有效的断言。其余语气虽有构造子，还没给出独立的合格条件。

## 回指和前件

[§1.3.2，第 19–21 页，例 24–31](<https://www.johnmacfarlane.net/reltruth.pdf#page=33>)

> propositional anaphora

说这条鱼可口，接着说另一人也这样相信。回指沿用前一内容。换成「如果这可口，他就会吃」，整句被断言时，前件里的「可口」仍有作用。

### 3549

推论　[`anaphora_witness`](../../PhilosophyLean/Assessment.lean#L406)

两个信念报告各自有一内容满足各自的相信条件，又都由同一单值回指项给出，就有一内容双方都相信。

~~~text
∀(P : 𝒰) (sam, sally : P → Prop) (target : Option(P)) . (∃(p : P) . target = some(p) ∧ sam(p)) ⟶ (∃(q : P) . target = some(q) ∧ sally(q)) ⟶ (∃(p : P) . sam(p) ∧ sally(p))
~~~

**范围**　证明用到同一回指目标。不由两句同真推得内容相同。

### 3550

例证　[`embedded_without_liking`](../../PhilosophyLean/Assessment.lean#L420)

在使用当下不喜欢，取恒假后件，条件句可通过检验。表喜欢与独立断言可口都通不过。

~~~text
∀(C : 𝒰) (likes : C → Prop) (u : C) . ¬likes(u) ⟶ passes(likes, u, u, ifAct(assessed(likes), λ(x, x′ : C) . ⊥)) ∧ ¬passes(likes, u, u, display(true)) ∧ ¬passes(likes, u, u, state(assessed(likes)))
~~~

**范围**　按同一点的蕴涵计算。第 20 页例 28–30 的析取、情态和量词要另作分析。

### 3551

概念与条件　[`detachment_test`](../../PhilosophyLean/Assessment.lean#L434)

给定使用和评估两处，对任意后件都能保住肯定前件式的结论，恰好要求独立用法合格就足以使嵌入前件成立。

~~~text
∀(C : 𝒰) (likes : C → Prop) (act : TasteAct(C)) (p : Claim(C)) (u, a : C) . detaches(likes, act, p, u, a) ↔ passes(likes, u, a, act) ⟶ p(u, a)
~~~

**范围**　以原前件自己当后件即可见必要方向。单向足够条件还容许两种用法有不同内容。

### 3552

例证　[`geach_contrast`](../../PhilosophyLean/Assessment.lean#L441)

设在使用处 u 喜欢，在评估处 a 不喜欢。用表示喜欢的表态作小前提，评估者读法在使用处和评估处相同时总可分离推出，在给定的 u、a 配对下推不出。使用者读法在任意两处都可推出。任一内容改以同内容断言作小前提，在任意两处也都可推出。

~~~text
∀(C : 𝒰) (likes : C → Prop) (u, a : C) . likes(u) ⟶ ¬likes(a) ⟶ (∀(x : C) . detaches(likes, display(true), assessed(likes), x, x)) ∧ (∀(x, y : C) . detaches(likes, display(true), personal(likes), x, y)) ∧ ¬detaches(likes, display(true), assessed(likes), u, a) ∧ (∀(p : Claim(C)) (x, y : C) . detaches(likes, state(p), p, x, y))
~~~

**范围**　例 31 标签把第一处标作述谓、第二处标作断言。紧接的文字却说第一处有断言力，这里按式子读。

### 3553

概念与条件　[`hyperstate_tests`](../../PhilosophyLean/Assessment.lean#L1669)

两个条件同每一个测试相容与否完全一致，当且仅当两者在每一点同真同假。

~~~text
∀(W : 𝒰) (p, q : W → Prop) . (∀(s : W → Prop) . compatibleWith(p, s) ↔ compatibleWith(q, s)) ↔ (∀(w : W) . p(w) ↔ q(w))
~~~

**范围**　§§7.3.1–2 第 167–171 页引入事实与计划的配对。证明容许对整个空间取任意子集作测试，用到了单点。

## 当下的判断与后来重评

[§1.4，第 21–23 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=36>)

> particular occurrence

作者把一般用法、断言、撤回、意见冲突和表达态度的要求列在一起。固定同一食物和它当时的味道，将当时是否喜欢与重评时是否喜欢分别代入。

### 3554

推论　[`extension_obstruction`](../../PhilosophyLean/Assessment.lean#L29) · [C45](../../READINGS.md#c45)

有喜欢和不喜欢两种语境。若当下为真恰随喜欢，且原先真而重评时不喜欢就须改判不真，则不可能每次使用的真值都对评估变化免疫。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(p : Claim(C)) . tracksAssertion(p, likes) ⟶ tracksRetraction(p, likes) ⟶ ¬fixedExtension(p))
~~~

**范围**　以当下真值和重评失真分别拟合两项要求。只需找出一次使用的不同结果。

### 3555

推论　[`taste_comparison`](../../PhilosophyLean/Assessment.lean#L39) · [C46](../../READINGS.md#c46)

两种喜恶都有时，常值跟不上当下判断。按使用者可跟上当下却跟不上撤回。按评估者两项皆可，当下判真蕴含喜欢，且同一评估下两次使用不能一真一不真。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(constant : Prop) . ¬tracksAssertion(λ(x, x′ : C) . constant, likes)) ∧ (tracksAssertion(personal(likes), likes) ∧ ¬tracksRetraction(personal(likes), likes)) ∧ tracksAssertion(assessed(likes), likes) ∧ tracksRetraction(assessed(likes), likes) ∧ (∀(u : C) . assessed(likes, u, u) ⟶ likes(u)) ∧ (∀(u, v, a : C) . ¬(assessed(likes, u, a) ∧ ¬assessed(likes, v, a)))
~~~

**范围**　常值只代表一种客观化方案。末项固定评估，未建模实际争论过程。

### 3556

推论　[`diagonal_fragment`](../../PhilosophyLean/Assessment.lean#L66) · [C47](../../READINGS.md#c47)

其余原子解释相同，把可口分别按使用者与评估者解释。使用与评估同一时，任意层否定、合取所得句子都同值。

~~~text
∀(C : 𝒰) (likes : C → Prop) (rest : ℕ → Claim(C)) (q : TasteForm) (u : C) . interpret(personal(likes), rest, q, u, u) ↔ interpret(assessed(likes), rest, q, u, u)
~~~

**范围**　这里限制两语境相同。量词与信念报告不在这套构式里。

## 全局相对主义自我驳倒论证中的两层量化

[§2.1，第 30 页，式 1、注 2–3](<https://www.johnmacfarlane.net/reltruth.pdf#page=44>)

> S5 axiom

作者考察全局相对主义自我驳倒论证所倚的一项前提。按注 3，让「相对」取某个可及框架，「绝对」取全部可及框架，检验先取某个再取全部能否直接改成取全部。

### 3557

概念与条件　[`hales_frame_criterion`](../../PhilosophyLean/Assessment.lean#L460)

对任意命题外延，从某个可及点看处处真就从起点看处处真，等价于同一起点可及的任两点彼此可及。

~~~text
∀(C : 𝒰) (R : C → C → Prop) . halesStep(R) ↔ (∀(x, y, z : C) . R(x, y) ⟶ R(x, z) ⟶ R(y, z))
~~~

**范围**　这里的「处处」都限定在相应点可及之处。反推取某点可及的点集为外延。

### 3558

反例　[`asymmetric_frames`](../../PhilosophyLean/Assessment.lean#L472)

两点都可及自身，另有一条单向边。关系传递，上述推论仍失败。

~~~text
(∀(x : 𝔹) . oneWay(x, x)) ∧ (∀(x, y, z : 𝔹) . oneWay(x, y) ⟶ oneWay(y, z) ⟶ oneWay(x, z)) ∧ ¬halesStep(oneWay)
~~~

**范围**　注 3 末提传递性。补上自反边后，这个例子说明不能单凭传递性解释推论为何失效。

## 断言力、限定语与相信者

[§§2.1.1–2.1.3，第 31–35 页，参看 §2.5 第 40 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=45>)

> Pragmatic inconsistency

把「对当时的我为真」说进内容，和从自己的处境作出断言，在回看旧话时有不同后果。还要给误信留下余地，才不致把相对真解释为恰被相信。

### 3559

推论　[`force_versus_report`](../../PhilosophyLean/Assessment.lean#L493)

内容若随评估而变，原断言与固定在使用时取值的报告当下总同样合格，但跨全部使用和评估点至少一个方向的保真推断失败。

~~~text
∀(C : 𝒰) (p : Claim(C)) . varies(p) ⟶ (∀(u : C) . passes(λ(x : C) . ⊤, u, u, state(p)) ↔ passes(λ(x : C) . ⊤, u, u, state(fixedReport(p)))) ∧ (¬absolute(p, fixedReport(p)) ∨ ¬absolute(fixedReport(p), p))
~~~

**范围**　把限定语读成冻结取值，这个模型没有把断言行为的规范全部写进内容。

### 3560

例证　[`fallible_taker`](../../PhilosophyLean/Assessment.lean#L505)

同一使用有两种评估结果时，可选一个非空的认可情形集合，内容在其中全真，却有另一评估点不真。

~~~text
∀(C : 𝒰) (p : Claim(C)) . varies(p) ⟶ (∃(u, a : C) (accepted : C → Prop) . (∃(b : C) . accepted(b)) ∧ (∀(b : C) . accepted(b) ⟶ p(u, b)) ∧ ¬p(u, a))
~~~

**范围**　只收一个判真点就够。把集合看作主体信念范围、另一点看作实际，才得到误信的读法。

## 比利说过的都是真的

[§2.4，第 37–39 页，例 4–11](<https://www.johnmacfarlane.net/reltruth.pdf#page=52>)

> Billy asserted

用一元真谓词总括比利的断言，就能从中取出他所说的雪是白的。若改用「对某人真」，让等值式的一边随人而移、另一边固定，要求就变了。

### 3561

推论　[`billy_endorsement`](../../PhilosophyLean/Assessment.lean#L513)

若真谓词在每处都与内容同值，固定使用与评估后，比利说过的都为真，等价于逐项认可他所说的。

~~~text
∀(C : 𝒰) (truth : Claim(C) → Claim(C)) . locallyTransparent(truth) ⟶ (∀(said : Claim(C) → Prop) (u, a : C) . (∀(p : Claim(C)) . said(p) ⟶ truth(p, u, a)) ↔ (∀(p : Claim(C)) . said(p) ⟶ p(u, a)))
~~~

**范围**　量化的是内容，语境对固定。未从自然语言句法导出这种量化手段。

### 3562

推论　[`fox_uniformity`](../../PhilosophyLean/Assessment.lean#L521)

若任何评估下的值都等于在使用处自评的值，就没有随评估而变的例子。

~~~text
∀(C : 𝒰) (p : Claim(C)) . (∀(u, a : C) . p(u, a) ↔ p(u, u)) ⟶ ¬varies(p)
~~~

**范围**　硬把等值式一边固定才有这项后果。

### 3564

例证　[`transparency_permits_variation`](../../PhilosophyLean/Assessment.lean#L81)

两种喜恶俱有，以原内容原样返回作真谓词。逐点等值成立，关于可口之真的说法仍随评估而变。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∃(truth : Claim(C) → Claim(C)) . locallyTransparent(truth) ∧ varies(truth(assessed(likes))))
~~~

**范围**　两边一同移动。试算没有把语言自身的全部真句收进该语言。

## 异议和自己的口味改变

[§§6.6–6.8，第 132–137 页，回看 §§2.2–2.6](<https://www.johnmacfarlane.net/reltruth.pdf#page=146>)

> Yum’s

第二章留下的分歧问题，在第六章用 Yum 和 Yuk 的相反判断再处理。听者否定，发言者仍能保持原判断。发言者日后自己改变口味，又涉及仍有效的旧断言。

### 3563

概念与条件　[`change_not_challenge`](../../PhilosophyLean/Assessment.lean#L1624)

Yum 喜欢、Yuk 不喜欢。按 Yuk 评估，Yum 的肯定不成立，按 Yum 原立场无需撤回。旧话仍有效时，现时须撤回当且仅当现时不再喜欢。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ ¬assessed(likes, y, n) ∧ ¬Required(assessed(likes), ⊤, y, y) ∧ (∀(now : C) . Required(assessed(likes), ⊤, y, now) ↔ ¬likes(now))
~~~

**范围**　把现时参数交还给原发言者才读出自己的变化。未从对方异议推出她已改变。

## 开式在一次赋值下的真

[§3.1.1，第 44–46 页，式 1–7′ 与注 2](<https://www.johnmacfarlane.net/reltruth.pdf#page=59>)

> integer

「我」由使用场合定所指。含自由变元的算术式要给变元取值才谈得上真假。把这项参数一直带过量词和否定，到闭句再消去，就能看到为何以赋值为参量还不说明真理是相对的。

### 3565

概念与条件　[`assignment_clause`](../../PhilosophyLean/Assessment.lean#L553)

对 x 全称量化后为真，当且仅当对只许在 x 处有别的每一赋值，量词内的式子都真。

~~~text
∀(x : ℕ) (φ : ScopeTree) (a : Assignment) . holdsOn(all(x, φ), a) ↔ (∀(b : Assignment) . (∀(z : ℕ) . z ≠ x ⟶ b(z) = a(z)) ⟶ holdsOn(φ, b))
~~~

**范围**　取值域为整数，允许 x 仍取旧值。其余位置固定。

### 3566

推论　[`only_free_positions`](../../PhilosophyLean/Assessment.lean#L569)

两赋值在公式自由出现的变元上相同，便使该式同真同假。

~~~text
∀(φ : ScopeTree) (a, b : Assignment) . (∀(z : ℕ) . exposed(z, φ) ⟶ a(z) = b(z)) ⟶ (holdsOn(φ, a) ↔ holdsOn(φ, b))
~~~

**范围**　在量词下用相同的新值替代被约束者，处理同名变元再次被绑定的情形。

### 3567

推论　[`sentence_assignments`](../../PhilosophyLean/Assessment.lean#L587)

闭句在所有赋值下为真、在某赋值下为真，分别等价于它在指定赋值下为真。

~~~text
∀(φ : ScopeTree) . (∀(z : ℕ) . ¬exposed(z, φ)) ⟶ (∀(a : Assignment) . ((∀(b : Assignment) . holdsOn(φ, b)) ↔ holdsOn(φ, a)) ∧ ((∃(b : Assignment) . holdsOn(φ, b)) ↔ holdsOn(φ, a)))
~~~

**范围**　由给定赋值提供存在见证。只对无自由变元的式子消去参数。

## 一次发言与多个世界

[§§3.1.1–2，第 47–49 页，式 8](<https://www.johnmacfarlane.net/reltruth.pdf#page=61>)

> post-it

式 8 按一句话发生的那一语境给这次发言定真。若未来可以分岔，同一发言可属于不止一个世界，语境唯一的前提便有疑义。

### 3568

概念与条件　[`occurrence_value`](../../PhilosophyLean/Assessment.lean#L597)

已知至少一发生语境。能给发言一个在各发生语境都相合的真值，等价于各发生语境判句子真与否一致。

~~~text
∀(C : 𝒰) (occurs, truthAt : C → Prop) . (∃(c : C) . occurs(c)) ⟶ ((∃(value : Prop) . ∀(c : C) . occurs(c) ⟶ (value ↔ truthAt(c))) ↔ (∀(c, d : C) . occurs(c) ⟶ occurs(d) ⟶ (truthAt(c) ↔ truthAt(d))))
~~~

**范围**　允许发生语境不唯一。要紧的是这些语境给出的值。

### 3569

反例　[`multiple_worlds_without_reassessment`](../../PhilosophyLean/Assessment.lean#L609)

两处都算发生点而一真一假，没有统一值。改成每次只读使用处，固定使用后评估怎么变也不会变值。

~~~text
¬(∃(v : Prop) . ∀(w : 𝔹) . ⊤ ⟶ (v ↔ w = true)) ∧ ¬varies(personal(λ(w : 𝔹) . w = true))
~~~

**范围**　发生点有别与对同一次使用改换评估者，在这里可分开。

## 两点钟坐着的苏格拉底

[§3.1.3，第 49–52 页，参看 §3.3 第 66 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=65>)

> Socrates is sitting

若两点坐着，三点站起，再评价两点的发言，究竟取哪一时刻的姿势就有后果。作者用他认为并不可取的一种说法来辨明相对主义的划界。

### 3570

概念与条件　[`sitting_criterion`](../../PhilosophyLean/Assessment.lean#L620)

当下自评两种读法同值。取使用时不随评估而变，取评估时则恰在有时坐有时不坐的条件下发生变化。

~~~text
∀(T : 𝒰) (sits : T → Prop) . (∀(u : T) . personal(sits, u, u) ↔ assessed(sits, u, u)) ∧ ¬varies(personal(sits)) ∧ (varies(assessed(sits)) ↔ (∃(t, s : T) . sits(t) ∧ ¬sits(s)))
~~~

**范围**　固定世界、人物和所检验的谓词，只比时间选取。

## 时态算子改变求值时间

[§3.2.2，第 55–59 页，式 15–18、图 3.2](<https://www.johnmacfarlane.net/reltruth.pdf#page=70>)

> yesterday

周一说「今天是周一」涉及使用日，判断是否一直是周一要能换求值时间。全换语境又会带走「昨天」的指称，甚至漏掉发言人出生以前的日子。接着书中让语境只给定时间，仍对重叠世界和赋值量化。

### 3571

反例　[`two_bad_shifts`](../../PhilosophyLean/Assessment.lean#L635)

16 日说昨天是 15 日，保留使用日则历次都真，全移语境则不成立。第 8 日为周一，反复只查第 8 日每次都真，逐日查却并非一直周一。

~~~text
[yesterday : ℕ → ℕ → Prop ≔ λ(u, x : ℕ) . u = 15 + 1] [monday : ℕ → ℕ → Prop ≔ λ(x, i : ℕ) . i mod 7 = 1] (soFar(yesterday, 16, 16) ∧ ¬shiftUse(λ(x : ℕ) . ⊤, yesterday, 16)) ∧ (∀(j : ℕ) . j ≤ 8 ⟶ monday(8, 8)) ∧ ¬soFar(monday, 8, 8)
~~~

**范围**　用日序号对 7 取余，两个失败分别来自移动过多和过少。

### 3572

概念与条件　[`shift_domain_exact`](../../PhilosophyLean/Assessment.lean#L645)

若被查日期性质不含指示词，两种移动对所有这类性质同效，当且仅当截至使用日的每一日都有可用语境。

~~~text
∀(available : ℕ → Prop) (u : ℕ) . (∀(p : ℕ → Prop) . shiftUse(available, λ(x : ℕ) . p, u) ↔ soFar(λ(x : ℕ) . p, u, u)) ↔ (∀(j : ℕ) . j ≤ u ⟶ available(j))
~~~

**范围**　反向检验能否覆盖全部日期时，把有可用语境本身也当作可查性质。

### 3573

推论　[`overlapping_worlds`](../../PhilosophyLean/Assessment.lean#L656)

每一世界的句子都闭合时，遍查重叠世界内全部赋值与在每个重叠世界只查同一指定赋值等效。

~~~text
∀(W : 𝒰) (overlap : W → Prop) (body : W → ScopeTree) . (∀(w : W) (z : ℕ) . ¬exposed(z, body(w))) ⟶ (∀(a : Assignment) . (∀(w : W) . overlap(w) ⟶ (∀(b : Assignment) . holdsOn(body(w), b))) ↔ (∀(w : W) . overlap(w) ⟶ holdsOn(body(w), a)))
~~~

**范围**　保留对世界的全称量化。不同世界可以给出不同结果。

## 吉姆饿了，评估时已经不饿

[§3.2.3，第 60–63 页，图 3.3、式 19–22，另见第 66 页例 25–26](<https://www.johnmacfarlane.net/reltruth.pdf#page=77>)

> Jim

作者造出 noy 同 now 比较。两者都把求值索引的时间改写，分别取评估时间与使用时间。把两时拆开才能看出两条语义规则的差别。

### 3574

例证　[`now_noy_hunger`](../../PhilosophyLean/Assessment.lean#L669)

吉姆在前一刻饿，后一刻不饿。前一刻说的 now 句任时评都真，noy 句在前一刻评为真，后一刻评便不真。

~~~text
∀(T : 𝒰) (hungry : T → Prop) (t₁, t₂ : T) . hungry(t₁) ⟶ ¬hungry(t₂) ⟶ (∀(a : T) . personal(hungry, t₁, a)) ∧ assessed(hungry, t₁, t₁) ∧ ¬assessed(hungry, t₁, t₂) ∧ varies(assessed(hungry))
~~~

**范围**　世界固定。造词的语义给出差别，尚未说明何时该说或该收回。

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

## 评估选择世界范围

[§3.2.3，第 63–64 页，式 23、注 27](<https://www.johnmacfarlane.net/reltruth.pdf#page=77>)

> (23)

同一句话的时间还在使用处，须检验的世界却取重评时仍重叠的那些。这样评估可以只影响最后从各点取句真那一步，词本身用不着读取评估者。

### 3575

推论　[`assessed_sentence`](../../PhilosophyLean/Assessment.lean#L687)

给定使用与评估，每个世界都给出闭句时，对所选各世界遍查赋值，等价于对同一范围用任一指定赋值。

~~~text
∀(C, W : 𝒰) (r : C → C → W → Prop) (body : C → W → ScopeTree) . (∀(u : C) (w : W) (z : ℕ) . ¬exposed(z, body(u, w))) ⟶ (∀(u, a : C) (f : Assignment) . (∀(w : W) . r(u, a, w) ⟶ (∀(g : Assignment) . holdsOn(body(u, w), g))) ↔ post(r, λ(w : W) . holdsOn(body(u, w), f), u, a))
~~~

**范围**　使用点进句子解释，评估点经选域关系起作用。关系本身未被要求来自真实历史树。

### 3576

概念与条件　[`post_range_test`](../../PhilosophyLean/Assessment.lean#L678)

固定使用，任一世界性质在前一评估全真都保证后一评估全真，当且仅当后一范围包含于前一范围。

~~~text
∀(C, W : 𝒰) (r : C → C → W → Prop) (u, a, b : C) . (∀(p : W → Prop) . post(r, p, u, a) ⟶ post(r, p, u, b)) ↔ (∀(w : W) . r(u, b, w) ⟶ r(u, a, w))
~~~

**范围**　取前一范围本身作性质来证必要性。两评估的先后是应用时的解释。

### 3577

例证　[`later_overlap`](../../PhilosophyLean/Assessment.lean#L696)

前次还查两世界，后次只查其一。各次范围都非空，全真会保持，有一性质前次未全真而后次全真。

~~~text
[r : ℕ → ℕ → 𝔹 → Prop ≔ λ(x, a : ℕ) (w : 𝔹) . a ≤ 1 ∨ w = true] [p : 𝔹 → Prop ≔ λ(w : 𝔹) . w = true] (∀(a : ℕ) . ∃(w : 𝔹) . r(0, a, w)) ∧ (∀(q : 𝔹 → Prop) . post(r, q, 0, 1) ⟶ post(r, q, 0, 2)) ∧ ¬post(r, p, 0, 1) ∧ post(r, p, 0, 2)
~~~

**范围**　前次有反例只否定全真，若用有空缺的语义还不能据此报假。

## 从同变记录识别依赖

[§§3.2.3–3.3，第 64–65 页，注 29](<https://www.johnmacfarlane.net/reltruth.pdf#page=78>)

> causal

作者说明，某个特征变化伴随真值变化尚需解释这种依赖。试验只给时间、世界两项特征，看现有记录能排除哪些读法。

### 3578

反例　[`covarying_features`](../../PhilosophyLean/Assessment.lean#L711)

只看时间与世界同号的记录，两项各读一个坐标总同值。固定世界改时间，读世界者总不变，读时间者可以变。

~~~text
[atTime : 𝔹 × 𝔹 → Prop ≔ λ(a : 𝔹 × 𝔹) . π₁(a) = true] [atWorld : 𝔹 × 𝔹 → Prop ≔ λ(a : 𝔹 × 𝔹) . π₂(a) = true] (∀(b : 𝔹) . atTime(⟨b, b⟩) ↔ atWorld(⟨b, b⟩)) ∧ (∀(t, s, w : 𝔹) . atWorld(⟨t, w⟩) ↔ atWorld(⟨s, w⟩)) ∧ ¬(∀(t, s, w : 𝔹) . atTime(⟨t, w⟩) ↔ atTime(⟨s, w⟩))
~~~

**范围**　示例检验记录的辨别力。对实际语句还须拿出对应的语义条款。

## 从初始索引转到下一年

[§3.3，第 65–66 页，例 24–28](<https://www.johnmacfarlane.net/reltruth.pdf#page=80>)

> Next year

「现在坐着的都坐着」在初始索引成立。嵌在「明年」下面，前一处仍看说话当下，后一处看明年。独立成句时恒真，未保证嵌入后仍真。

### 3579

概念与条件　[`seated_under_shift`](../../PhilosophyLean/Assessment.lean#L730)

初始索引下任意使用与评估都满足该句。移到下一时刻后处处成立，当且仅当人人在任一时刻坐着就也在它的下一时刻坐着。

~~~text
∀(C, A : 𝒰) (sits : A → C → Prop) (next : C → C) . (∀(u, a : C) . stillSeated(sits, u, a, u)) ∧ ((∀(u, a : C) . stillSeated(sits, u, a, next(u))) ↔ (∀(x : A) (u : C) . sits(x, u) ⟶ sits(x, next(u))))
~~~

**范围**　下一时刻由任意函数给出。评估点没有进入坐姿条件。

### 3580

反例　[`seated_counterexample`](../../PhilosophyLean/Assessment.lean#L737)

一人只在第一刻坐，原句在所有初始点成立，第一刻使用、索引换到第二刻便不成立。

~~~text
[sits : 𝟙 → 𝔹 → Prop ≔ λ(x : 𝟙) (i : 𝔹) . i = false] (∀(u, a : 𝔹) . stillSeated(sits, u, a, u)) ∧ ¬stillSeated(sits, false, true, true)
~~~

**范围**　此处改的是索引。即使让评估者时间与使用时间相同也能出现差别。

## 对所有审美标准量化

[§3.3，第 66–68 页，式 29](<https://www.johnmacfarlane.net/reltruth.pdf#page=80>)

> aesthetic standard

评画时，语义可以留一个审美标准的位置。最后由谁初始化它，以及句内能否用「按任何标准」覆盖它，是两个实际步骤。

### 3581

概念与条件　[`aesthetic_parameter`](../../PhilosophyLean/Assessment.lean#L746)

取上帝或使用者标准时评估变化无效。取评估者标准时发生变化恰需两人标准给出相反结果。先遍取所有标准，三种初值同效。

~~~text
∀(C, S : 𝒰) (beautiful : S → Prop) (god : S) (standard : C → S) . ¬varies(λ(x, x′ : C) . beautiful(god)) ∧ ¬varies(personal(λ(c : C) . beautiful(standard(c)))) ∧ (varies(assessed(λ(c : C) . beautiful(standard(c)))) ↔ (∃(a, b : C) . beautiful(standard(a)) ∧ ¬beautiful(standard(b)))) ∧ (∀(u, a : C) . (everyStandard(beautiful, god) ↔ everyStandard(beautiful, standard(u))) ∧ (everyStandard(beautiful, standard(u)) ↔ everyStandard(beautiful, standard(a))))
~~~

**范围**　固定画和世界。后一算子把传入的标准换成遍历标准。

## 保真要求的取值范围

[§3.4，第 68–70 页，注 30–31](<https://www.johnmacfarlane.net/reltruth.pdf#page=82>)

> logical consequence

书中在任意索引、任意使用与评估语境对、二者重合的语境上分别考察保真。重合点在书中叫对角线。跨结构量化时，各结构可有自己的语境和索引。

### 3582

推论　[`implication_chain`](../../PhilosophyLean/Assessment.lean#L776)

任意前提集下，遍历所有结构及求值点保真，就在所有语境对的初始索引保真，进而在对角线上保真。

~~~text
∀(M, S : 𝒰) (f : M → Frame(S)) (Γ : S → Prop) (p : S) . (consequence(f, Γ, p, λ(x : M) (x′, x′′ : Ctx(f(x))) (x′′′ : Idx(f(x))) . ⊤) ⟶ allPairs(f, Γ, p)) ∧ (allPairs(f, Γ, p) ⟶ sameContext(f, Γ, p))
~~~

**范围**　这里一对语境选一个起始索引。第 59 页重叠世界的全称检验需另处理。

### 3583

概念与条件　[`empty_and_singleton`](../../PhilosophyLean/Assessment.lean#L782)

任取测试范围，从空前提推出一句等价于该句在范围内全真。两句单前提互推等价于在范围内逐点同值。

~~~text
∀(M, S : 𝒰) (f : M → Frame(S)) (p, q : S) (t : Π(m : M) . Ctx(f(m)) → Ctx(f(m)) → Idx(f(m)) → Prop) . (consequence(f, λ(x : S) . ⊥, p, t) ↔ (∀(m : M) (u, a : Ctx(f(m))) (i : Idx(f(m))) . t(m, u, a, i) ⟶ eval(f(m), p, u, a, i))) ∧ (consequence(f, λ(x : S) . x = p, q, t) ∧ consequence(f, λ(x : S) . x = q, p, t) ↔ (∀(m : M) (u, a : Ctx(f(m))) (i : Idx(f(m))) . t(m, u, a, i) ⟶ (eval(f(m), p, u, a, i) ↔ eval(f(m), q, u, a, i))))
~~~

**范围**　结构也在量化范围内。将语境后承用于原书时限于闭句。

### 3734

推论　[`absolute_to_diagonal`](../../PhilosophyLean/Assessment.lean#L91)

在固定解释里，任意使用与评估配对下由 p 保真到 q，就在同一语境自评时保真。

~~~text
∀(C : 𝒰) (p, q : Claim(C)) . absolute(p, q) ⟶ diagonal(p, q)
~~~

**范围**　单前提特例，取评估点等于使用点即可。

## 现实、此刻和此地

[§3.4，第 69 页，例 30–32，参照第 62 页式 19](<https://www.johnmacfarlane.net/reltruth.pdf#page=83>)

> I am here now

由 P 转到「现实中现在 P」，在初始索引可以回到使用点，在偏离初始索引处就须细看。例 32 还涉及发言者本人在场这一语境条件。

### 3584

例证　[`actually_now`](../../PhilosophyLean/Assessment.lean#L814)

在这族两点模型中，从 P 到「现实中现在 P」在每一语境对的初始索引上都保真。允许另取索引，便能找到前提真而结论假的情形。

~~~text
allPairs(fragment, λ(x : Phrase) . x = atom, actualNow) ∧ ¬consequence(fragment, λ(x : Phrase) . x = atom, actualNow, λ(x : (𝔹 → Prop) × (𝔹 → Prop)) (x′, x′′ : Ctx(fragment(x))) (x′′′ : Idx(fragment(x))) . ⊤)
~~~

**范围**　把世界和时间合成一个坐标。原子在改过的索引可真，退回使用点却不真。

### 3585

概念与条件　[`present_here`](../../PhilosophyLean/Assessment.lean#L846)

只接纳发言者在场的使用语境，便在使用世界在场。再要求所有索引世界都在场，当且仅当凡在某一世界在场者在每个世界都在场。

~~~text
∀(C, A : 𝒰) (present : A → C → Prop) . (∀(u : {z : A × C | present(π₁(z), π₂(z))}) . present(π₁(val(u)), π₂(val(u)))) ∧ ((∀(u : {z : A × C | present(π₁(z), π₂(z))}) (i : C) . present(π₁(val(u)), i)) ↔ (∀(x : A) (t : C) . present(x, t) ⟶ (∀(i : C) . present(x, i))))
~~~

**范围**　「我」「这里」「现在」依使用处固定说话人、地点与时刻。另变求值世界，例 32 的反例见 Assess.lean。

## 「对我可口」与「可口」

[§3.4，第 70 页，例 33–35](<https://www.johnmacfarlane.net/reltruth.pdf#page=84>)

> (33)

在眼前一说一评重合时很难看出两句差异。将同一使用递到另一口味处评，能直接看见原推断依赖了什么。

### 3586

推论　[`taste_two_tests`](../../PhilosophyLean/Assessment.lean#L826)

遍取两点模型的口味分布，两句在对角线上互推。允许两语境各取，从对我可口到可口未必保真。

~~~text
sameContext(fragment, λ(x : Phrase) . x = toMe, tasty) ∧ sameContext(fragment, λ(x : Phrase) . x = tasty, toMe) ∧ ¬allPairs(fragment, λ(x : Phrase) . x = toMe, tasty)
~~~

**范围**　量化到整个两点模型族。失败的一向足以否定跨语境互推。

### 3587

推论　[`tasty_to_me`](../../PhilosophyLean/Assessment.lean#L94)

任一固定口味分布若有喜欢和不喜欢两种情形，则从个人读法到评估者读法只保对角推断，保不住所有配对的推断。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ diagonal(personal(likes), assessed(likes)) ∧ ¬absolute(personal(likes), assessed(likes))
~~~

**范围**　给定解释就有见证，未另用跨结构的逻辑有效性。

## Yum 对自己先前断言的转述

[§§4.1–4.2，第 71–74 页，例 1–2](<https://www.johnmacfarlane.net/reltruth.pdf#page=86>)

> disgusted

书中把可断言、可相信的内容称作命题，暂不定命题内部结构。Yum 说甘草糖可口，Yuk 不以为然。若把评估差异移到所归给她的内容上，她再说自己当时指的是自己的口味，转述中「我的」怎样理解便成了问题。

### 3588

推论　[`first_report`](../../PhilosophyLean/Assessment.lean#L859)

同一发言两处判为一真一不真，若各处发言值与所归内容的值协调，且每一命题自身跨评估都同值，则两处所归命题有别。

~~~text
∀(C, P : 𝒰) (v : C → Prop) (said : C → P) (judge : P → C → Prop) . coordinates(v, said, judge) ⟶ (∀(y, n : C) . v(y) ⟶ ¬v(n) ⟶ (∀(p : P) (a, b : C) . judge(p, a) ↔ judge(p, b)) ⟶ said(y) ≠ said(n))
~~~

**范围**　每处只取一个命题，先有直述与内容的协调条件。

### 3589

推论　[`report_iteration`](../../PhilosophyLean/Assessment.lean#L871)

若每层都报告上层所归内容等于原发言者所认的内容，仍逐次协调且命题值不变，初次的两处分歧会传到每一层。

~~~text
∀(C, P : 𝒰) (v : C → Prop) (said : ℕ → C → P) (judge : P → C → Prop) (y, n : C) . v(y) ⟶ ¬v(n) ⟶ coordinates(v, said(0), judge) ⟶ (∀(k : ℕ) . coordinates(λ(a : C) . said(k, a) = said(k, y), said(k + 1), judge)) ⟶ (∀(p : P) (a, b : C) . judge(p, a) ↔ judge(p, b)) ⟶ (∀(k : ℕ) . said(k, y) ≠ said(k, n))
~~~

**范围**　把例 2 迭代到任意自然数层是本项目的推演。

### 3590

例证　[`free_report_model`](../../PhilosophyLean/Assessment.lean#L883)

给两个真值各固定的命题，每一层按评估点选其中一个，可以既满足全部协调式又使两处的归属始终不同。

~~~text
[said : ℕ → 𝔹 → 𝔹 ≔ λ(x : ℕ) (a : 𝔹) . a] [judge : 𝔹 → 𝔹 → Prop ≔ λ(p, x : 𝔹) . p = true] (∀(p, a, b : 𝔹) . judge(p, a) ↔ judge(p, b)) ∧ coordinates(λ(x : 𝔹) . x = true, said(0), judge) ∧ (∀(k : ℕ) . coordinates(λ(a : 𝔹) . said(k, a) = said(k, true), said(k + 1), judge)) ∧ (∀(k : ℕ) . said(k, true) ≠ said(k, false))
~~~

**范围**　形式上可以迭代。原文关于英语「我的」的指称及发言者澄清的异议仍在。

## 对新兵讲话与转述安德鲁

[§4.2，第 74–76 页，例 3–8](<https://www.johnmacfarlane.net/reltruth.pdf#page=88>)

> assembled recruits

教官对百名新兵用单数「你」，每名新兵都能同意教官对大家逐个说了哪些话。安德鲁出门一例则有省略部分内容和把鞋的牌子改说成讲究两种转述办法。

### 3591

例证　[`plural_address`](../../PhilosophyLean/Assessment.lean#L895)

若对两名听者所指派的内容不同，全体说出的内容集合仍可处处相同，各人收到的都在其中，有一项只向这两人中的前者说。

~~~text
∀(P, A : 𝒰) (point : A → P) (x, y : A) . point(x) ≠ point(y) ⟶ ([allSaid : A → P → Prop ≔ λ(x′ : A) (p : P) . ∃(t : A) . point(t) = p] [directed : A → P → Prop ≔ λ(a : A) (p : P) . point(a) = p] (∀(a, b : A) (p : P) . allSaid(a, p) ↔ allSaid(b, p)) ∧ (∀(a : A) (p : P) . directed(a, p) ⟶ allSaid(a, p)) ∧ (∃(p : P) . directed(x, p) ∧ ¬directed(y, p)))
~~~

**范围**　对谁说由单值指派给出，总集合取全部指派的像。

### 3592

概念与条件　[`partial_reports`](../../PhilosophyLean/Assessment.lean#L906)

若允许任意两套内容清单，在所检项目上一致总能确定全清单一致，当且仅当每一项都列入检验。

~~~text
∀(P : 𝒰) (tested : P → Prop) . (∀(u, v : P → Prop) . (∀(p : P) . tested(p) ⟶ (u(p) ↔ v(p))) ⟶ (∀(p : P) . u(p) ↔ v(p))) ↔ (∀(p : P) . tested(p))
~~~

**范围**　允许清单只差一项，才有逐项覆盖的必要性。实际转述常只取相关部分。

### 3593

例证　[`fancy_shoes`](../../PhilosophyLean/Assessment.lean#L916)

原话只提品牌。两种场合都能转述品牌，只有允许宽说的一处能改报成鞋很讲究，而原话没有明说讲究。

~~~text
[stated : 𝔹 → Prop ≔ λ(fancy : 𝔹) . fancy = false] [loose : 𝔹 → 𝔹 → Prop ≔ λ(permit, fancy : 𝔹) . stated(fancy) ∨ stated(false) ∧ permit = true ∧ fancy = true] (∀(a : 𝔹) . loose(a, false)) ∧ loose(true, true) ∧ ¬loose(false, true) ∧ ¬stated(true)
~~~

**范围**　fancy 在这里是转述者加上的评语。许可的来源没有另作分析。

## 一个语境容许多个求值情形

[§4.3，第 76–78 页，式 9–14，回看 §3.2.3 式 23](<https://www.johnmacfarlane.net/reltruth.pdf#page=91>)

> overlapping worlds

语境先定所表达的内容，再给与之相容的求值情形。书中把各情形都给同一外延作为语境中取得这一外延的条件。可能情形有几项会影响统一值是否存在、是否唯一。

### 3594

概念与条件　[`common_iff`](../../PhilosophyLean/Assessment.lean#L932)

相容情形至少有一个时，存在唯一统一外延，当且仅当任意两个相容情形的外延相等。

~~~text
∀(W, X : 𝒰) (r : W → Prop) (ext : W → X) . (∃(w : W) . r(w)) ⟶ ((∃(x : X) . common(r, ext, x) ∧ (∀(y : X) . common(r, ext, y) ⟶ y = x)) ↔ (∀(w, v : W) . r(w) ⟶ r(v) ⟶ ext(w) = ext(v)))
~~~

**范围**　外延不限于真假。先从非空范围里取一项才有候选值。

### 3595

反例　[`incompatible_extremes`](../../PhilosophyLean/Assessment.lean#L942)

没有相容情形时，两种布尔值都满足统一条件。两情形都相容而取值相反时，任何统一值都没有。

~~~text
(common(λ(x : 𝔹) . ⊥, id, false) ∧ common(λ(x : 𝔹) . ⊥, id, true)) ∧ ¬(∃(x : 𝔹) . common(λ(x′ : 𝔹) . ⊤, id, x))
~~~

**范围**　前者失去唯一性，后者失去存在性。

### 3596

概念与条件　[`testing_content`](../../PhilosophyLean/Assessment.lean#L952)

若有一个命题正好刻画第一次可及范围，则一切可表达命题由前评全真到后评全真，等价于后评范围包含于前评范围。

~~~text
∀(C, P, W : 𝒰) (r : C → C → W → Prop) (truth : P → W → Prop) (u, a, b : C) . (∃(p : P) . ∀(w : W) . truth(p, w) ↔ r(u, a, w)) ⟶ ((∀(p : P) . post(r, truth(p), u, a) ⟶ post(r, truth(p), u, b)) ↔ (∀(w : W) . r(u, b, w) ⟶ r(u, a, w)))
~~~

**范围**　比 3576 少要求任意性质皆可表达，仍需能测出初始范围本身。

## 「现在下雨就下雨」的内容

[§4.4，第 78–81 页，例 15–17](<https://www.johnmacfarlane.net/reltruth.pdf#page=93>)

> raining now

例 15 里的「现在」随使用处选时间，整句在各次使用都真。反过来，奥巴马就职的日期句可表达同一内容，使用世界有别仍会改变结果。时间中立地读苏格拉底坐着也有后一种结构。

### 3597

例证　[`indexicalWithoutUseSensitivity`](../../PhilosophyLean/Assessment.lean#L980)

两次使用选出不同内容，却可以给出恒定真值。

~~~text
∃(content, value : 𝔹 → 𝔹) . UseIndexical(content) ∧ ¬UseSensitive(value)
~~~

**范围**　以两个内容标签和一张常值表记录例 15 的特征，未建条件句的组合语义。

### 3738

例证　[`useSensitivityWithoutIndexicality`](../../PhilosophyLean/Assessment.lean#L990)

两次使用不改变内容，仍可给出两个真值。

~~~text
∃(content, value : 𝔹 → 𝔹) . ¬UseIndexical(content) ∧ UseSensitive(value)
~~~

**范围**　例 16 换世界，例 17 按时间论换时刻。这里只有两项输入输出。

## 算子论证与内容的完整性

[§§4.5.1–2，第 81–88 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=97>)

> Lingens

若某算子能移时间，求值就要留时间位置。作者指出，图书馆失忆者的自我定位、记忆和态度归属也可能给出留位置的理由。考察内容能否完整时，他转向准确性还取决于实际世界这一熟悉情形。

### 3598

反例　[`operatorArgumentIsNotConverse`](../../PhilosophyLean/Assessment.lean#L1001)

可让每个有移动算子的项目都有相应坐标，又有一个坐标没有算子去移动。

~~~text
∃(hasOperator, hasCoordinate : 𝔹 → Prop) . (∀(i : 𝔹) . hasOperator(i) ⟶ hasCoordinate(i)) ∧ (∃(i : 𝔹) . hasCoordinate(i) ∧ ¬hasOperator(i))
~~~

**范围**　只检验从充分条件倒推必要条件的效力。记忆等独立理由须另行论证。

### 3599

反例　[`contextCompletesAccuracy`](../../PhilosophyLean/Assessment.lean#L1012)

两个场合给同一内容，准确性随场合不同，就没有只读内容的函数恢复两处准确性。

~~~text
∃(content : 𝔹 → 𝟙) (accurate : 𝟙 → 𝔹 → 𝔹) . (∀(c, d : 𝔹) . content(c) = content(d)) ∧ accurate(⋆, false) ≠ accurate(⋆, true) ∧ ¬(∃(read : 𝟙 → 𝔹) . ∀(c : 𝔹) . read(content(c)) = accurate(content(c), c))
~~~

**范围**　把内容压到单项，准确性另取一个输入。

### 3739

例证　[`concernsWithoutBeingAbout`](../../PhilosophyLean/Assessment.lean#L1026)

内容不变，正确性仍可随场合变。

~~~text
∃(content : 𝔹 → 𝟙) (correct : 𝔹 → 𝔹) . (∀(c, d : 𝔹) . content(c) = content(d)) ∧ correct(false) ≠ correct(true)
~~~

**范围**　第 87 页还要求考察任意求值情形下内容的真依赖什么。此例没有形式化那个判据的全貌。

## 同一内容与标准选择

[§§4.6–4.7，第 88–92 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=102>)

> Mona Lisa

评画用的标准可以由使用处选，即使内容中不指定它。换成由评估处选，同一使用的真值才可能随复评而变。两套做法都可以把语境对写进记法。

### 3600

例证　[`nonindexicalContextualism`](../../PhilosophyLean/Assessment.lean#L1034)

内容恒定，每次使用的值都不随评估变，仍有两个使用的值不同。

~~~text
∃(content : 𝔹 → 𝟙) (value : 𝔹 → 𝔹 → 𝔹) . (∀(u, v : 𝔹) . content(u) = content(v)) ∧ (∀(u, a, b : 𝔹) . value(u, a) = value(u, b)) ∧ value(false, false) ≠ value(true, false)
~~~

**范围**　非指示语境主义的两点实例。值表直接读取使用项。

### 3601

例证　[`doubleRelativizationDoesNotDecide`](../../PhilosophyLean/Assessment.lean#L1046)

同样两个输入，可有一张表只随使用变，另一张只随评估变。

~~~text
∃(contextual, relativist : 𝔹 → 𝔹 → 𝔹) . (∀(u, a, b : 𝔹) . contextual(u, a) = contextual(u, b)) ∧ contextual(false, false) ≠ contextual(true, false) ∧ (∀(a, u, v : 𝔹) . relativist(u, a) = relativist(v, a)) ∧ relativist(false, false) ≠ relativist(false, true)
~~~

**范围**　两个布尔投影已给出见证。实际采用哪种兼容规则留给具体表达式。

### 3602

推论　[`unused_assessor`](../../PhilosophyLean/Assessment.lean#L104)

若选定须遍查的情形范围只依赖使用点，则任何给定性质在该范围是否全真都不随评估变。

~~~text
∀(C, W : 𝒰) (range : C → W → Prop) (p : W → Prop) . ¬varies(post(λ(u, x : C) . range(u), p))
~~~

**范围**　结论依赖选域规则忽略评估点，内容自身也没读这个参数。

### 3740

例证　[`assessmentSensitiveWithoutAssessmentIndexicality`](../../PhilosophyLean/Assessment.lean#L1058)

同一使用在各评估点的内容都不变，仍有一次使用的值因评估有别。

~~~text
∃(content : 𝔹 → 𝔹 → 𝟙) (value : 𝔹 → 𝔹 → 𝔹) . (∀(u, a, b : 𝔹) . content(u, a) = content(u, b)) ∧ value(false, false) ≠ value(false, true)
~~~

**范围**　这里用唯一内容和读取评估点的值表来示范。

### 3741

反例　[`assessmentIndexicalWithoutAssessmentSensitivity`](../../PhilosophyLean/Assessment.lean#L1067)

可让一次使用在两处评估得到不同内容，值却对每次使用都不随评估变。

~~~text
∃(content, value : 𝔹 → 𝔹 → 𝔹) . content(false, false) ≠ content(false, true) ∧ (∀(u, a, b : 𝔹) . value(u, a) = value(u, b))
~~~

**范围**　换内容未必换值。这个可能性检验不替第 73–74 页的内容相对论作语言学辩护。

## 一元真谓词

[§4.8，第 93–94 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=107>)

> Equivalence Schema

日常说一个命题真，用一元谓词。语义理论却要说明哪次使用、从哪儿评。逐处把一元谓词用于该命题，便能查两种说法可否并行。

### 3603

概念与条件　[`equivalenceSchema`](../../PhilosophyLean/Assessment.lean#L1094)

在给定的使用与评估处，说 p 为真与 p 同值。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a : C) . monadicTrue(p, u, a) ↔ p(u, a)
~~~

**范围**　把一元真解释为原样返回，等值由定义给出。作者在此搁置语义悖论。

### 3742

例证　[`transparentTruthCanVary`](../../PhilosophyLean/Assessment.lean#L1098)

若有口味相异的评估者，可口按评估者判，则说「可口是真的」也随评估而变。

~~~text
∀(C : 𝒰) (likes : C → Prop) (yes, no : C) . likes(yes) ⟶ ¬likes(no) ⟶ varies(monadicTrue(assessed(likes)))
~~~

**范围**　与 3564 的存在结论相比，这里已经指定真谓词。

## 牛顿－史密斯推理中的真值条件

[§4.9，第 94–96 页，N1–N7、N2†、N4†、N4‡](<https://www.johnmacfarlane.net/reltruth.pdf#page=110>)

> N4‡

将一次出现的真值条件读作从情形到真值的内涵，承认相同命题有相同内涵。要从两次结果相反推出内涵有别，须看结果是不是在同一情形取得。

### 3743

反例　[`newtonSmith_N4_countermodel`](../../PhilosophyLean/Assessment.lean#L1113)

两内涵逐情形同值，两个使用却可各选不同情形，使一处真一处不真。

~~~text
∃(select : 𝔹 → 𝔹) (p, q : Intension(𝔹)) . sameIntension(p, q) ∧ trueAsUsed(select, p, false) ∧ ¬trueAsUsed(select, q, true)
~~~

**范围**　对应 N4†。仅换世界即可产生差异。

### 3604

反例　[`newtonSmith_N4_double_countermodel`](../../PhilosophyLean/Assessment.lean#L1126)

两内涵逐情形同值，在第一处使用并自评为真，在第二处使用并自评可不真。

~~~text
∃(select : 𝔹 → 𝔹 → 𝔹) (p, q : Intension(𝔹)) . sameIntension(p, q) ∧ trueAsUsedAndAssessed(select, p, false, false) ∧ ¬trueAsUsedAndAssessed(select, q, true, true)
~~~

**范围**　对应 N4‡ 的两个自评点。选域可只读第二参数。固定同一使用另换评估的检验见 Assess.lean。

## 达米特的火星棋手与断言的真规则

[§§5.1–2，第 97–102 页，图 5.1](<https://www.johnmacfarlane.net/reltruth.pdf#page=113>)

> Martian

达米特的火星人会认出赢棋的局面，却以为下棋要避开这些局面。同样，知道各句哪时真，还要说明真怎样约束断言。书中把真规则写成许可的必要条件。

### 3605

例证　[`truthConditionsDoNotFixPractice`](../../PhilosophyLean/Assessment.lean#L1137)

给一张处处真的表，另给两种许可安排，第一种在某处准许，第二种在该处不准许。

~~~text
∃(truth, permitted₁, permitted₂ : 𝔹 → Prop) . (∀(c : 𝔹) . truth(c)) ∧ permitted₁(false) ∧ ¬permitted₂(false)
~~~

**范围**　三表起初没有联系。这个例子展示规范联系还须给出。

### 3606

概念与条件　[`reflexivePermissionSatisfies`](../../PhilosophyLean/Assessment.lean#L1150)

把许可定为使用点自评为真，就满足获准断言须在该点为真的要求。

~~~text
∀(C : 𝒰) (p : Claim(C)) . satisfiesTruthRule(p, reflexivePermission(p))
~~~

**范围**　用等值定义实现单向规则，所给许可已放到该规则容许的最大范围。证据、礼貌等另计。

## 断言的真规则与评估语境的选取

[§5.3，第 103–104 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=117>)

> privilege

同一断言有些人判真，有些人判假。作者分别试取某处、所有处、多数处和发言者所在处。多数意见还面对以什么方式数语境的问题。

### 3607

例证　[`quantifiedRulesDiverge`](../../PhilosophyLean/Assessment.lean#L1159)

存在喜恶相反的评估时，在喜欢处作肯定，某处真与自评真两项成立，所有处真这项失败。

~~~text
∀(C : 𝒰) (likes : C → Prop) (yes, no : C) . likes(yes) ⟶ ¬likes(no) ⟶ someAssessment(assessed(likes), yes) ∧ ¬everyAssessment(assessed(likes), yes) ∧ reflexivePermission(assessed(likes), yes)
~~~

**范围**　这里只算三种规则要求的真值条件，未把多数化成一项比例。

## 把评估位置换回使用位置

[§5.3，第 104–108 页，T 的改写 T\*](<https://www.johnmacfarlane.net/reltruth.pdf#page=118>)

> Construction of T∗

将每一重评都退回使用时自评，能抹去后来变化，又保住作出断言时真规则所能看到的全部差别。第 107 页还检验了说杰克所言为真能否弥补。

### 3744

概念与条件　[`projectionAgreesOnDiagonal`](../../PhilosophyLean/Assessment.lean#L1170)

原本就在同一处使用和评估，换回使用位置后值相同。

~~~text
∀(C : 𝒰) (p : Claim(C)) (c : C) . reflexiveProjection(p, c, c) ↔ p(c, c)
~~~

**范围**　适用于任意两参数内容表。

### 3745

概念与条件　[`projectionIgnoresAssessment`](../../PhilosophyLean/Assessment.lean#L1173)

固定使用，改写后的表在任意两处评估同值。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a, b : C) . reflexiveProjection(p, u, a) ↔ reflexiveProjection(p, u, b)
~~~

**范围**　新表仍有评估参数，但求值时不读它。

### 3608

推论　[`reflexiveRuleCannotDistinguish`](../../PhilosophyLean/Assessment.lean#L1178)

原表和改写表对每一处的自评许可相同，改写表又完全不随评估改变。

~~~text
∀(C : 𝒰) (p : Claim(C)) . (∀(c : C) . reflexivePermission(reflexiveProjection(p), c) ↔ reflexivePermission(p, c)) ∧ (∀(u, a, b : C) . reflexiveProjection(p, u, a) ↔ reflexiveProjection(p, u, b))
~~~

**范围**　只查自评的规则无法借这些许可识别哪张表有评估差异。

### 3609

例证　[`offDiagonalDifference`](../../PhilosophyLean/Assessment.lean#L1186)

口味由喜转厌，按评估口味读的旧话当时真、后来不真。改写表后来仍给真。

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ assessed(likes, early, early) ∧ ¬assessed(likes, early, late) ∧ reflexiveProjection(assessed(likes), early, late)
~~~

**范围**　后一次仍在重评先前的使用，并非新说一句话。

## 撤回断言与放弃那次承诺

[§5.4，第 108–109 页与注 15–16](<https://www.johnmacfarlane.net/reltruth.pdf#page=122>)

> unretracted

收回问题可解除回答义务，收回提议可撤去许可。撤回断言则放弃那次断言的承诺。书中以尚未撤回、按现时重评不真作为要求撤回的充分条件，承认不真和实际撤回也可以分开。

### 3610

推论　[`permitted_then_required`](../../PhilosophyLean/Assessment.lean#L1225)

若先喜欢后不喜欢，按评估者口味作的肯定原处真，旧断言仍在时，后来满足撤回条件。

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ assessed(likes, early, early) ∧ Required(assessed(likes), ⊤, early, late)
~~~

**范围**　这项证明给原处真和后来触发要求。在场者能否再依赖发言另见 3746。

### 3746

推论　[`retracting_disavows_commitment`](../../PhilosophyLean/Assessment.lean#L1218)

该承诺已不成立，若答复质疑的义务与听者据此援引的资格分别都以它仍在为必要条件，则两者都不再成立。

~~~text
∀(standing, answerable, reliance : Prop) . ¬standing ⟶ (answerable ⟶ standing) ⟶ (reliance ⟶ standing) ⟶ EffectsUndone(answerable, reliance)
~~~

**范围**　只涉及源于这一承诺的义务和资格。每一项对承诺的依赖都列作前提。

### 3747

推论　[`reliance_before_notice`](../../PhilosophyLean/Assessment.lean#L1255)

若听者在得知撤回以前曾凭这次断言行事，凭此行事的资格又以那次承诺仍在为条件，现时承诺一经解除，听者就失去这份资格，此前确有过的援引仍在。

~~~text
∀(T : 𝒰) (before : T → T → Prop) (relied, entitled, standing : T → Prop) (heard, now : T) . (∃(t : T) . before(t, heard) ∧ relied(t)) ⟶ (∀(t : T) . entitled(t) ⟶ standing(t)) ⟶ ¬standing(now) ⟶ ¬entitled(now) ∧ (∃(t : T) . before(t, heard) ∧ relied(t))
~~~

**范围**　麦克法兰把界线放在听者得知撤回的时候。这里保留此前的行动，是否还须负道德责任另论。

### 3611

推论　[`withdrawal_while_still_believing`](../../PhilosophyLean/Assessment.lean#L1265)

若撤回解除那次断言的承诺，由那次断言而来的答辩义务又以承诺仍在为条件，在发言人收回某次断言而仍信其内容时，就有一项他仍信其内容、却已解除承诺和答辩义务的发言。

~~~text
∀(I : 𝒰) (believes, withdrew, committed, owesReply : I → Prop) . (∀(i : I) . withdrew(i) ⟶ ¬committed(i)) ⟶ (∀(i : I) . owesReply(i) ⟶ committed(i)) ⟶ (∃(i : I) . believes(i) ∧ withdrew(i)) ⟶ (∃(i : I) . believes(i) ∧ ¬committed(i) ∧ ¬owesReply(i))
~~~

**范围**　第 109 页说的是仍以为真。不愿再负答辩义务是这里给出的一个理由。证明以实际撤回为条件。

### 3612

推论　[`two_contexts_are_needed`](../../PhilosophyLean/Assessment.lean#L1277)

同一使用原处真，另一个评估处不真，则不能把所有重评都等同于原处自评。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a : C) . p(u, u) ⟶ ¬p(u, a) ⟶ ¬(∀(x : C) . p(u, x) ↔ p(u, u))
~~~

**范围**　有一次这种分歧即足够，不要求所有后来评估都否定。

## 乔伊十岁爱吃鱼条

[§5.4，第 109–110 页与注 17](<https://www.johnmacfarlane.net/reltruth.pdf#page=123>)

> Joey

乔伊十岁作断言，二十岁已不喜欢。非指示语境主义也能让他现在不接受「鱼条可口」，但给旧发言定值时仍按当时标准。两种读法对那一次发言的撤回有不同预判。

### 3613

例证　[`diagonal_agreement_off_diagonal_retraction`](../../PhilosophyLean/Assessment.lean#L1233)

假定起初喜欢、后来不喜欢，旧断言仍有效。两种读法在原处都给真。重评时，按评估时的口味读就满足撤回条件，按发言时的口味读就不满足。

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ personal(likes, early, early) ∧ assessed(likes, early, early) ∧ Required(assessed(likes), ⊤, early, late) ∧ ¬Required(personal(likes), ⊤, early, late)
~~~

**范围**　这里 Required 取书中这项条件本身，不涵盖其他撤回理由。

### 3622

例证　[`assertion_and_retraction`](../../PhilosophyLean/Assessment.lean#L113)

同一次使用先喜后厌。两表自评都真，持续有效时只有按评估处口味取值的表满足撤回触发条件。

~~~text
∀(C : 𝒰) (likes : C → Prop) (early, late : C) . likes(early) ⟶ ¬likes(late) ⟶ personal(likes, early, early) ∧ assessed(likes, early, early) ∧ triggersRetraction(assessed(likes), early, late, ⊤) ∧ ¬triggersRetraction(personal(likes), early, late, ⊤)
~~~

**范围**　本条用基础定义重做 3613 的四项。是否真有撤回行动尚未列入结论。

### 3614

推论　[`lunch_evidence_and_reasonable_assertion`](../../PhilosophyLean/Assessment.lean#L1244)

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

反例　[`permission_does_not_require_withdrawal`](../../PhilosophyLean/Assessment.lean#L1286)

旧断言尚未撤回，按原使用处从现在评估不真。即使每项义务都伴有许可，仍可安排一套许可和义务，在每个评估处满足所提的拒斥规则，现在也准许拒斥，却不满足撤回规则。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a : C) (live : Prop) . live ⟶ ¬p(u, a) ⟶ (∃(may, owe : C → Prop) . (∀(c : C) . ¬p(u, c) ⟶ may(c)) ∧ (∀(c : C) . owe(c) ⟶ may(c)) ∧ may(a) ∧ ¬(∀(c : C) . Required(p, live, u, c) ⟶ owe(c)))
~~~

**范围**　按第 111 页的设想，撤回是拒斥自己的旧话。让不真时准许拒斥，处处都不强制，就在原话仍有效的这个评估处违反了撤回规则。作者在本书中未另采拒斥规则。

### 3616

概念与条件　[`same_act_in_rejection_and_retraction`](../../PhilosophyLean/Assessment.lean#L1297)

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

例证　[`lottery_and_belief_about_permission`](../../PhilosophyLean/Assessment.lean#L1308)

若彩票实际落空，而证据尚未排除中奖，便有一套符合真规则的许可，在实际结果下准许断言不中，却没有在证据尚容许的每个结果下都准许。

~~~text
∀(W : 𝒰) (openOnEvidence, loses : W → Prop) (actual : W) . loses(actual) ⟶ (∃(w : W) . openOnEvidence(w) ∧ ¬loses(w)) ⟶ (∃(permit : W → Prop) . (∀(w : W) . permit(w) ⟶ loses(w)) ∧ permit(actual) ∧ ¬(∀(w : W) . openOnEvidence(w) ⟶ permit(w)))
~~~

**范围**　第 112 页式 6 讲凭这些根据该相信什么。这里以所有未排除的结果都许可来检验断言许可有无保证，例中取真规则容许的最大许可。未把这一检验当作「相信」的定义。

### 3617

推论　[`second_conjunct_and_entitlement`](../../PhilosophyLean/Assessment.lean#L1319)

若相信而且有资格这样信就须知道，说话人承认自己不知道 p，便排除了有资格地相信 p。倘若他确实信 p，就没有资格这样信。

~~~text
∀(believes, entitled, knows : Prop) . (believes ⟶ entitled ⟶ knows) ⟶ ¬knows ⟶ ¬(believes ∧ entitled) ∧ (believes ⟶ ¬entitled)
~~~

**范围**　式 7 的后半句是「但我不知道 p」。麦克法兰在信念的知识规范下考察这项让步对前半句的影响。实际相信仍是一项独立条件。

### 3618

推论　[`factivity_across_assessments`](../../PhilosophyLean/Assessment.lean#L1328)

固定同一次使用，若每处评估都要求知道 p 就有 p，在甲处评为知道，在乙处 p 不真，则甲处 p 真，乙处评为不知道，知识归属不能处处保持甲处的值。

~~~text
∀(C : 𝒰) (knows, p : Claim(C)) (u, a, b : C) . (∀(c : C) . knows(u, c) ⟶ p(u, c)) ⟶ knows(u, a) ⟶ ¬p(u, b) ⟶ p(u, a) ∧ ¬knows(u, b) ∧ ¬(∀(c : C) . knows(u, c) ↔ knows(u, a))
~~~

**范围**　原段借事实性说明「知道」也可随评估而变。推导用到至少有一处知道。单给 p 随评估而变，知识归属还可能处处不成立。

### 3619

推论　[`reflexive_knowledge_requires_reflexive_truth`](../../PhilosophyLean/Assessment.lean#L1338)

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

例证　[`jim_refuses_a_fresh_assertion`](../../PhilosophyLean/Assessment.lean#L1347)

若吉姆那次断言仍在案，这次已不愿再说，便有两种可能的行动。可以让旧承诺继续有效，也可以另行收回。两者都保留他眼下不愿再说这一点。

~~~text
∀(I : 𝒰) (live : I → Prop) (i : I) (willing : Prop) . live(i) ⟶ ¬willing ⟶ (∃(takesBack : I → Prop) . ¬willing ∧ (live(i) ∧ ¬takesBack(i))) ∧ (∃(takesBack : I → Prop) . ¬willing ∧ ¬(live(i) ∧ ¬takesBack(i)))
~~~

**范围**　第 115 页说吉姆再次被问到番茄。更新后仍在案指更新前在案且这次没有收回。麦克法兰还说到保持融贯的要求，这里只记录行动。

### 3620

概念与条件　[`flags_after_the_change`](../../PhilosophyLean/Assessment.lean#L1358)

若一面旧旗只在没有取回时仍留原地，那么写着薇奥拉的旧旗一面也没留下，恰在每一面这样的旗都已取回时。

~~~text
∀(I : 𝒰) (viola, picked : I → Prop) . (∀(i : I) . ¬(viola(i) ∧ ¬picked(i))) ↔ (∀(i : I) . viola(i) ⟶ picked(i))
~~~

**范围**　阿尔贝托沿路插了许多面旗。这里逐面记取回，正向用经典反证。贝尔纳多手里只有一面，改写了就够了。

### 3750

概念与条件　[`belief_rule_on_the_projection`](../../PhilosophyLean/Assessment.lean#L1371)

给定一套相信许可。若只要求获准相信的内容在当处使用、当处评估为真，那么这套许可符合原表的要求，恰在它符合一律按使用处自评的表的要求时。

~~~text
∀(C : 𝒰) (p : Claim(C)) (mayBelieve : C → Prop) . (∀(c : C) . mayBelieve(c) ⟶ p(c, c)) ↔ (∀(c : C) . mayBelieve(c) ⟶ TruthNorms.reflexiveProjection(p, c, c))
~~~

**范围**　式中两项规范所读的值由定义相同。把信念看作持续的状态以及为什么没有另一次收回行为，见此前第 115 页。

### 3621

推论　[`retraction_for_invariant_contents`](../../PhilosophyLean/Assessment.lean#L1380)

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

推论　[`disagreement_before_contact`](../../PhilosophyLean/Assessment.lean#L1397)

若同对方争论须知道有对方，按书中叙述，古希腊人和古印度人在还不相知时对死者的处置已有不同态度，就有态度相左而没有在争论的情形。

~~~text
∀(A : 𝒰) (differs, disputes, aware : A → A → Prop) (greeks, indians : A) . (∀(x, y : A) . disputes(x, y) ⟶ aware(x, y)) ⟶ differs(greeks, indians) ⟶ ¬aware(greeks, indians) ⟶ (∃(x, y : A) . differs(x, y) ∧ ¬disputes(x, y))
~~~

**范围**　式中沿用原例的叙述，未另作史实考证。第 119 页另举因误会而争论的情形，论证只取前一项。

### 3624

概念与条件　[`context_supplies_the_agent`](../../PhilosophyLean/Assessment.lean#L1407)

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

推论　[`incoherence_already_present`](../../PhilosophyLean/Assessment.lean#L1419)

若融贯的态度集合不能同时包含互相冲突的两项，而现有态度中已有这样一对，那么在保留原有各项时，添入任何态度所得的整体都不融贯。

~~~text
∀(H : 𝒰) (holds : H → Prop) (conflict : H → H → Prop) (coherent : (H → Prop) → Prop) . (∀(s : H → Prop) (a, b : H) . coherent(s) ⟶ s(a) ⟶ s(b) ⟶ ¬conflict(a, b)) ⟶ (∃(a, b : H) . holds(a) ∧ holds(b) ∧ conflict(a, b)) ⟶ (∀(h : H) . ¬coherent(λ(t : H) . holds(t) ∨ t = h))
~~~

**范围**　第 121 页注 4 指出，按增添后的整体判定，会连同旧冲突无关的新态度也算进去。证明取已有一对冲突的情形。

### 3625

例证　[`counsel_and_their_beliefs`](../../PhilosophyLean/Assessment.lean#L1431)

若当事人有罪这一判断有可能成立，两位律师各主张无罪和有罪，两项陈词不能同真。若二人私下都相信有罪，这两项信念的内容可以同真。

~~~text
∀(W : 𝒰) (guilty : W → Prop) . (∃(w : W) . guilty(w)) ⟶ ¬(∃(w : W) . ¬guilty(w) ∧ guilty(w)) ∧ (∃(w : W) . guilty(w) ∧ guilty(w))
~~~

**范围**　第 121 页注 5 把针对态度的考察引到陈词上。这里只把无罪读作有罪的否定，检查所列内容能否同时成立。

### 3752

例证　[`adopting_a_precise_credence`](../../PhilosophyLean/Assessment.lean#L1444)

若内德和特德对明天下雨的信度分别为十分之七和十分之八，并且两者在这里都算很有可能，那么二人都判断很有可能，却没有一个精确信度能同时等于两人的数值。

~~~text
∀(A : 𝒰) (tenths : A → ℕ) (likely : ℕ → Prop) (ned, ted : A) . tenths(ned) = 7 ⟶ tenths(ted) = 8 ⟶ likely(7) ⟶ likely(8) ⟶ likely(tenths(ned)) ∧ likely(tenths(ted)) ∧ ¬(∃(n : ℕ) . n = tenths(ned) ∧ n = tenths(ted))
~~~

**范围**　第 122 页的两项数值都用十分位记。这里只要求同一时刻对同一件事给出一个信度，没有设定从多大数值起就应全信。

### 3626

推论　[`attitudes_toward_bob`](../../PhilosophyLean/Assessment.lean#L1457)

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

概念与条件　[`whole_cupcake`](../../PhilosophyLean/Assessment.lean#L1474)

若糖霜和糕体各给一位食客，能让两项吃整只的要求都得到满足，恰在两项要求所指的是同一位食客时。

~~~text
∀(A : 𝒰) (x, y : A) . (∃(f, c : A) . Whole(x, f, c) ∧ Whole(y, f, c)) ↔ x = y
~~~

**范围**　第 124 页先按「吃掉那只蛋糕」来写阿尔文和梅尔文的欲望。糖霜和糕体各一份，吃整只就得两份都归自己。

### 3753

概念与条件　[`frosting_only_and_cake_only`](../../PhilosophyLean/Assessment.lean#L1488)

若糖霜和糕体各给一位食客，能让前一位只吃糖霜、后一位只吃糕体，恰在两人有别时。

~~~text
∀(A : 𝒰) (x, y : A) . (∃(f, c : A) . FrostingOnly(x, f, c) ∧ CakeOnly(y, f, c)) ↔ x ≠ y
~~~

**范围**　梅格只要糖霜，佩格只要糕体。「只」还排除了另一份。把两项都放到同一位食客身上时，这个限制就会起作用。

### 3628

推论　[`shifting_the_eaters`](../../PhilosophyLean/Assessment.lean#L1503)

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

推论　[`sandwiches_at_two_centers`](../../PhilosophyLean/Assessment.lean#L1516)

若当时安迪在吃三明治，大卫没吃，就有两个不同的中心分别使「我正在吃」和「我没在吃」成立，却没有一个中心能使两项同时成立。

~~~text
∀(A : 𝒰) (eats : A → Prop) (andy, david : A) . eats(andy) ⟶ ¬eats(david) ⟶ (∃(x, y : A) . x ≠ y ∧ eats(x) ∧ ¬eats(y)) ∧ ¬(∃(z : A) . eats(z) ∧ ¬eats(z))
~~~

**范围**　时间和世界固定，所换的是「我」所指的人。两项信念的准确性分别取各自语境的行动者。

### 3754

例证　[`earlier_hour_in_the_second_belief`](../../PhilosophyLean/Assessment.lean#L1528)

有一种安排，安迪三点在吃，两点没人吃。没有一种安排，安迪两点在吃，两点又没人吃。

~~~text
∀(A : 𝒰) (andy : A) . (∃(eats : A → ℕ → Prop) . eats(andy, 3) ∧ (∀(x : A) . ¬eats(x, 2))) ∧ ¬(∃(eats : A → ℕ → Prop) . eats(andy, 2) ∧ (∀(x : A) . ¬eats(x, 2)))
~~~

**范围**　大卫三点相信「一小时前没人在吃」，说到的正是两点。把「我正在吃」也放在三点，两项可以同真。把第一项放回安迪原来的两点，结果便改变了。

### 3631

推论　[`davids_belief_yesterday`](../../PhilosophyLean/Assessment.lean#L1562)

若大卫昨天当时在吃，评估者现在没吃，那么「我正在吃」不能对所有人和时间都取同一真值。两处中心也不能在人和时间上都相同。

~~~text
∀(A, T : 𝒰) (eats : A → T → Prop) (david, assessor : A) (thenTime, now : T) . eats(david, thenTime) ⟶ ¬eats(assessor, now) ⟶ ¬(∀(x, y : A) (t, s : T) . eats(x, t) ↔ eats(y, s)) ∧ ¬(david = assessor ∧ thenTime = now)
~~~

**范围**　第 126–127 页以昨天的大卫为中心判断那次信念是否准确。重用同一内容说眼下的自己，所取中心已经改变。

### 3632

例证　[`mars_in_two_circumstances`](../../PhilosophyLean/Assessment.lean#L1575)

按第 128 页的设想，这个世界里火星有两颗卫星，另一个世界里有一颗。两个数目可分别在不同的世界算对，放在同一世界就不能都对。

~~~text
∀(W : 𝒰) (moons : W → ℕ) (here, there : W) . moons(here) = 2 ⟶ moons(there) = 1 ⟶ (∃(w, v : W) . w ≠ v ∧ moons(w) = 2 ∧ moons(v) = 1) ∧ ¬(∃(w : W) . moons(w) = 2 ∧ moons(w) = 1)
~~~

**范围**　简和琼各自的信念关涉不同世界。作者说这段直觉很难稳定。这里仅核对计数和求值的世界。

## 本来就不可能准确的信念

[§6.4，第 126 页及注 11](<https://www.johnmacfarlane.net/reltruth.pdf#page=140>)

> anti-reflexive

作者暂把排除关系留作初始概念。若后项自己就不可能准确，单问两项能否都准确，会把毫不相关的前项也算作排除它。

### 3630

推论　[`impossible_accuracy_in_every_circumstance`](../../PhilosophyLean/Assessment.lean#L1539)

若没有一种可能情形使后一项准确，任给前一项，就没有让两者都准确的可能情形。

~~~text
∀(W : 𝒰) (b : W → Prop) . ¬(∃(w : W) . b(w)) ⟶ (∀(a : W → Prop) . ¬(∃(w : W) . a(w) ∧ b(w)))
~~~

**范围**　给定后一项本来就不可能准确，结果便与前一项无关。因此，第 126 页没有用这种模态条件来定义排除。

### 3755

推论　[`common_enlargement_of_precluding_attitudes`](../../PhilosophyLean/Assessment.lean#L1549)

若排除关系对称、不自反，并且在第一项增添别项后仍保持，那么原来彼此排除的两项不能同有一项，既算作前者的扩充，又算作后者的扩充。

~~~text
∀(A : 𝒰) (precludes, extendsByAdding : A → A → Prop) . (∀(x, y : A) . precludes(x, y) ⟶ precludes(y, x)) ⟶ (∀(x : A) . ¬precludes(x, x)) ⟶ (∀(x, y, z : A) . precludes(x, y) ⟶ extendsByAdding(z, x) ⟶ precludes(z, y)) ⟶ (∀(x, y : A) . precludes(x, y) ⟶ ¬(∃(z : A) . extendsByAdding(z, x) ∧ extendsByAdding(z, y)))
~~~

**范围**　这是据第 126 页注 11 所列性质作的推论。若同一组合对两端都算扩充，先扩充一端，再用对称性扩充另一端，就得到自我排除。哪些组合可以这样使用，须看所选的论域。

## 共同评估与各自按自己的口味评估

[§§6.4–6.6，第 125–132 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=144>)

> joint reflexive accuracy

Yum 和 Yuk 对甘草糖作相反判断。同一评估处只用一种口味，两判断难以都准确。各自据自己的口味判断，结果又可以都准确。这里必须看清评估者是不是同一个。

### 3636

推论　[`divergent_accuracy`](../../PhilosophyLean/Assessment.lean#L122)

两人喜恶相反时，任一个评估处都不能使肯定与否定同时准确，分别在各自原处评却两项都准确。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(a : C) . ¬(assessed(likes, y, a) ∧ ¬assessed(likes, n, a))) ∧ assessed(likes, y, y) ∧ ¬assessed(likes, n, n)
~~~

**范围**　全称量词只管同一处评。后半分别取两处。

### 3633

推论　[`joint_and_reflexive_accuracy_come_apart`](../../PhilosophyLean/Assessment.lean#L1590)

第一处喜欢、第二处不喜欢。按评估者的口味定值，给两次使用同一评估时，不能前一次为真而后一次不真。各在原处自评时，前一次为真，后一次为假。

~~~text
∀(C : 𝒰) (likes : C → Prop) (yum, yuk : C) . likes(yum) ⟶ ¬likes(yuk) ⟶ (∀(a : C) . ¬(assessed(likes, yum, a) ∧ ¬assessed(likes, yuk, a))) ∧ assessed(likes, yum, yum) ∧ ¬assessed(likes, yuk, yuk)
~~~

**范围**　此处复用 3636。两判断客观不变时的结论另见 3640。

## 接受对方说过的话

[§6.6，第 130–133 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=145>)

> self-avowals

有人希望对方改口味，也有人明确反驳对方所说的内容。作者考虑过双方默认口味相近的解释，再让双方都知道口味不同，看反驳还自然不自然。

### 3634

推论　[`avowals_about_licorice`](../../PhilosophyLean/Assessment.lean#L1600)

若 Yum 喜爱甘草糖，Yuk 厌恶它，同一融贯立场又不能兼有这两种态度，那么有人喜欢、有人厌恶可以同属一个情形，两种态度却不能由同一立场兼持。

~~~text
∀(A : 𝒰) (likes, hates : A → Prop) (yum, yuk : A) . likes(yum) ⟶ hates(yuk) ⟶ (∀(x : A) . ¬(likes(x) ∧ hates(x))) ⟶ (∃(x, y : A) . likes(x) ∧ hates(y)) ∧ ¬(∃(x : A) . likes(x) ∧ hates(x))
~~~

**范围**　作者说明语境论也能容纳这一点。式 6 用「不」应答是否自然，式 7 怎样回指对方所说的内容，都还要另外解释。

### 3637

推论　[`sharedSupposition`](../../PhilosophyLean/Assessment.lean#L2190)

两处有别时，若预设喜恶相同，一喜欢一不喜欢就不可能。去掉预设，可以给出这样的分布。

~~~text
∀(C : 𝒰) (u, v : C) . u ≠ v ⟶ ¬(∃(L : C → Prop) . (L(u) ↔ L(v)) ∧ L(u) ∧ ¬L(v)) ∧ (∃(L : C → Prop) . L(u) ∧ ¬L(v))
~~~

**范围**　只需用是否等于第一处作检验。原文还考察已知两人口味不同的谈话。

### 3635

推论　[`disagreement_quantifiers`](../../PhilosophyLean/Assessment.lean#L1616)

按使用处口味，异议双方的判断从哪里评都各自准确。按评估处口味，同一评估下不能同时准确，各自自评却都准确。

~~~text
∀(C : 𝒰) (likes : C → Prop) (y, n : C) . likes(y) ⟶ ¬likes(n) ⟶ (∀(a : C) . personal(likes, y, a) ∧ ¬personal(likes, n, a)) ∧ (∀(a : C) . ¬(assessed(likes, y, a) ∧ ¬assessed(likes, n, a))) ∧ assessed(likes, y, y) ∧ ¬assessed(likes, n, n)
~~~

**范围**　只是一张表的三种读法。说「不」作答是否合适还取决于对话。

### 3638

推论　[`sharedContent`](../../PhilosophyLean/Assessment.lean#L2200)

设 u 处喜欢，v 处不喜欢。没有哪一种口味能使喜欢和不喜欢同真。各随使用处取口味时，无论从何处评，u 的肯定和 v 的否定都准确。随评估处取口味时，没有一个评估处让两个答复都准确，各在原处自评却都准确。

~~~text
∀(C : 𝒰) (L : C → Prop) (u, v : C) . L(u) ⟶ ¬L(v) ⟶ ¬(∃(g : C) . L(g) ∧ ¬L(g)) ∧ (∀(a : C) . personal(L, u, a) ∧ ¬personal(L, v, a)) ∧ ¬(∃(a : C) . assessed(L, u, a) ∧ ¬assessed(L, v, a)) ∧ assessed(L, u, u) ∧ ¬assessed(L, v, v)
~~~

**范围**　第 132 页由此区分承认原信念准确和认可其内容。在模型中只检验同点能否同真。

## 原话仍在与无过失分歧

[§§6.6–6.8，第 132–137 页，表 6.1](<https://www.johnmacfarlane.net/reltruth.pdf#page=147>)

> faultless

书中分开有证据、内容真、判断准确和没有违反构成规范。Yuk 认为 Yum 判断失准，却仍可承认她按自己原来的口味有权说，也尚未到她自己该收回的时候。

### 3639

推论　[`standing`](../../PhilosophyLean/Assessment.lean#L2212)

旧话仍在，按评估处口味，触发撤回恰在不喜欢时。原处不触发，在口味相反处触发。按使用处口味则后者也不触发。

~~~text
∀(C : 𝒰) (L : C → Prop) (u, v : C) . L(u) ⟶ ¬L(v) ⟶ (∀(a : C) . Required(assessed(L), ⊤, u, a) ↔ ¬L(a)) ∧ ¬Required(assessed(L), ⊤, u, u) ∧ Required(assessed(L), ⊤, u, v) ∧ ¬Required(personal(L), ⊤, u, v)
~~~

**范围**　把第二处当 Yum 自己后的立场才产生她的撤回要求，Yuk 的异议本身不替她改味。

### 3640

推论　[`invarianceTest`](../../PhilosophyLean/Assessment.lean#L2223)

若两判断都不随评估改变，则有一个评估点可兼使两者准确，当且仅当各自自评都准确。

~~~text
∀(C : 𝒰) (p, q : Claim(C)) (u, v : C) . fixedExtension(p) ⟶ fixedExtension(q) ⟶ ((∃(a : C) . p(u, a) ∧ q(v, a)) ↔ p(u, u) ∧ q(v, v))
~~~

**范围**　反向可直接取第一处。结论说明评估不变时两项测试重合，未断定各自证据充分。

## 搭配和风味

[§§7.1–7.1.1，第 141–144 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=156>)

> Muscatel

同一瓶麝香葡萄酒，阿里配甜点，本配牛排。作者考虑品评的对象究竟是酒与食物的搭配，还是受所吃所闻影响的风味。随后暂按每物在给定世界和时间有一种风味来算。

### 3641

推论　[`pairing`](../../PhilosophyLean/Assessment.lean#L2239)

标准相同而一项喜欢一项不喜欢，两次拿来评的就不是同一项。

~~~text
∀(F, G : 𝒰) (likes : G → F → Prop) (g : G) (dessert, steak : F) . likes(g, dessert) ⟶ ¬likes(g, steak) ⟶ dessert ≠ steak
~~~

**范围**　同一二元关系不能给同一对参数相反的值。把第二项解释为搭配或风味都合式。

## 晒硬的意面

[§7.1.2，第 144–146 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=159>)

> hardened

中午说面可口。三小时后这盘面晒硬了。眼下评旧话时，口味取眼下，风味取中午。对着盘子新说一句又以眼下风味为对象。

### 3642

例证　[`pasta`](../../PhilosophyLean/Assessment.lean#L2246)

原先喜欢，口味未改，如今不喜欢这盘面的现味，则旧话现在仍真、新的肯定不真，旧话尚在也未触发撤回。

~~~text
∀(C, F, G : 𝒰) (f : C → F) (g : C → G) (L : G → F → Prop) (u, a : C) . L(g(u), f(u)) ⟶ g(u) = g(a) ⟶ ¬L(g(a), f(a)) ⟶ verdict(f, g, L, u, a) ∧ ¬verdict(f, g, L, a, a) ∧ ¬Required(verdict(f, g, L), ⊤, u, a)
~~~

**范围**　先给标准相同，再由此得旧风味仍获肯定。

### 3684

推论　[`pasta`](../../PhilosophyLean/Assessment.lean#L1634)

只要现时标准接受原味而拒绝现味，旧话就未触发撤回，新的肯定不真，且两个风味有别。

~~~text
∀(C, F : 𝒰) (flavor : C → F) (favors : C → F → Prop) (u, a : C) . favors(a, flavor(u)) ⟶ ¬favors(a, flavor(a)) ⟶ ¬Required(flavorVerdict(flavor, favors), ⊤, u, a) ∧ ¬flavorVerdict(flavor, favors, a, a) ∧ flavor(u) ≠ flavor(a)
~~~

**范围**　这里直接给评估结果，用不着口味一直相同。

### 3643

推论　[`sameFlavor`](../../PhilosophyLean/Assessment.lean#L2256)

两次指着同一风味，前一处喜欢后一处不喜欢。任何共同评估都不能让一肯定一否定同时准确。若在前种口味下重评后者仍有效的否定，便须收回。

~~~text
∀(C, F, G : 𝒰) (f : C → F) (g : C → G) (L : G → F → Prop) (u, v : C) . f(u) = f(v) ⟶ L(g(u), f(u)) ⟶ ¬L(g(v), f(v)) ⟶ (∀(a : C) . ¬(verdict(f, g, L, u, a) ∧ ¬verdict(f, g, L, v, a))) ∧ Required(λ(b, a : C) . ¬verdict(f, g, L, b, a), ⊤, v, u)
~~~

**范围**　用于 Yuk 时取他后来也喜欢的情形。原式把后来口味放在与 Yum 一样的位置，未编码人的身份或时序。

## 把赋值从句真中消去

[§§7.2.1–4，第 149–152 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=165>)

> all assignments

简单语言把世界、时间、口味和赋值分别保留。使用处给世界与时间，评估处给口味，闭句可以遍取赋值。把否定放在遍取之前还是之后，开式会让差别显出来。

### 3644

概念与条件　[`realize_taste`](../../PhilosophyLean/Assessment.lean#L129)

只选与评估处一致的那个标准，要求所选标准都喜欢，恰同直接读取评估处的喜好。

~~~text
∀(C : 𝒰) (likes : C → Prop) (u, a : C) . post(λ(x, a', w : C) . w = a', likes, u, a) ↔ assessed(likes, u, a)
~~~

**范围**　按一点评估简化，省去固定的世界、时间及食物。

### 3645

推论　[`closedNegation`](../../PhilosophyLean/Assessment.lean#L2274)

若式子在每组世界、时间、口味下对所有赋值都同指定赋值等值，逐点否定再遍查赋值，等同遍查后否定。

~~~text
∀(C, W, T, G, X : 𝒰) (w : C → W) (t : C → T) (g : C → G) (p : W → T → G → X → Prop) (x₀ : X) . (∀(i : W) (j : T) (r : G) (x : X) . p(i, j, r, x) ↔ p(i, j, r, x₀)) ⟶ (∀(u, a : C) . close(w, t, g, λ(i : W) (j : T) (r : G) (x : X) . ¬p(i, j, r, x), u, a) ↔ ¬close(w, t, g, p, u, a))
~~~

**范围**　给定一项赋值保证赋值域非空，条件要求与赋值无关。

### 3646

反例　[`openFailure`](../../PhilosophyLean/Assessment.lean#L2281)

让变量遍取两个真值。并非每次都等于真，也并非每次都不等于真。

~~~text
¬(∀(x : 𝔹) . x = true) ∧ ¬(∀(x : 𝔹) . ¬(x = true))
~~~

**范围**　开式可以一处成立一处不成立，逐点否定后遍取便不等于对遍取的结果否定。

## 用狗的口味评说狗粮

[§§7.2.5–7，第 153–158 页，例 10–12](<https://www.johnmacfarlane.net/reltruth.pdf#page=169>)

> dog food

给狗挑食物时，说可口可以意指对这条狗可口。作者再问琼相信什么，考察把评判者明说进所信的内容，能否表达把狗当作评判者的读法。

### 3647

例证　[`judge`](../../PhilosophyLean/Assessment.lean#L2287)

若我喜欢而狗不喜欢，个人读法与裸谓词自评同值，跨全部配对却无保真保证。按我评的肯定与「对狗可口」有不同结果，两项内容表也不同。

~~~text
∀(C : 𝒰) (L : C → Prop) (me, dog : C) . L(me) ⟶ ¬L(dog) ⟶ (∀(c : C) . assessed(L, c, c) ↔ personal(L, c, c)) ∧ ¬absolute(personal(L), assessed(L)) ∧ (assessed(L, me, me) ∧ ¬personal(L, dog, me)) ∧ (λ(a : C) . assessed(L, me, a)) ≠ (λ(a : C) . personal(L, dog, a))
~~~

**范围**　特选主客口味相反以分开两种内容，不是对实际狗粮的判断。

### 3648

例证　[`twoContents`](../../PhilosophyLean/Assessment.lean#L2298)

若琼喜欢这种食物而狗不喜欢，就能给出一种信念关系，使琼相信食物对狗可口，却不相信裸谓词「可口」所表达的内容。

~~~text
∀(C : 𝒰) (L : C → Prop) (me, dog : C) . L(me) ⟶ ¬L(dog) ⟶ (∃(B : C → (C → Prop) → Prop) . B(me, personal(L, dog)) ∧ ¬B(me, assessed(L, me)))
~~~

**范围**　以恰为第一项内容作相信的判据。沿用上一例的喜恶，两项中琼相信的这一项实际为假。信念未被要求为真。

## 约翰认识到甘草糖可口

[§7.2.8，第 158–160 页，例 13](<https://www.johnmacfarlane.net/reltruth.pdf#page=172>)

> recognizes

说约翰认识到了，似乎自己也承认可口。仅仅两人碰巧都喜欢，还没有说明约翰的判断怎样跟得上从发言者立场看来的真。原文有意对这种敏感性保留余地。

### 3756

概念与条件　[`tracking`](../../PhilosophyLean/Assessment.lean#L2304)

指定范围内凡约翰肯定者发言者也肯定，等价于没有约翰肯定而发言者不肯定的例子。

~~~text
∀(X : 𝒰) (john, speaker : X → Prop) . (∀(x : X) . john(x) ⟶ speaker(x)) ↔ ¬(∃(x : X) . john(x) ∧ ¬speaker(x))
~~~

**范围**　这是单向的简化检查。由不存在反例回到逐项肯定用了经典反证。

### 3649

反例　[`trueButUntracked`](../../PhilosophyLean/Assessment.lean#L2311)

可以让两人在实际点都肯定，另有一点只约翰肯定，因而未必逐项跟随。

~~~text
∃(john, speaker : 𝔹 → Prop) . john(true) ∧ speaker(true) ∧ ¬(∀(x : 𝔹) . john(x) ⟶ speaker(x))
~~~

**范围**　两项外延的一次相交不足以给出包含关系。未把认识到定义成这种包含。

### 3685

反例　[`same_verdict_not_tracking`](../../PhilosophyLean/Assessment.lean#L1641)

在两点上安排约翰处处肯定、我只肯定一点，实际点一致却不能保证约翰每次肯定我都肯定。

~~~text
∃(john, me : 𝔹 → Prop) . john(true) ∧ me(true) ∧ ¬(∀(w : 𝔹) . john(w) ⟶ me(w))
~~~

**范围**　与 3649 同一结构。没有把事实性本身当作可靠性的证据。

## 儿童的绿饼干和成人的红饼干

[§7.2.9，第 160–162 页，例 14–18](<https://www.johnmacfarlane.net/reltruth.pdf#page=175>)

> green cookies

儿童只得绿饼干，成人只得红饼干，各喜欢自己所得的颜色。全称量词带动领用者改变时，标准能否跟着换决定例 14 的读法。第 161 页的文字还把每人分到一些说成每块都合口味。

### 3686

例证　[`distributed_cookies`](../../PhilosophyLean/Assessment.lean#L1649)

按各领用者的标准，每组都拿到合口味的饼干。固定用任一组的标准则无法都满足。

~~~text
cookies(Eq[α:=𝔹], Eq[α:=𝔹], id) ∧ ¬(∃(j : 𝔹) . cookies(Eq[α:=𝔹], Eq[α:=𝔹], λ(x : 𝔹) . j))
~~~

**范围**　两组各用一个值，颜色也各用一个值。例 18 明说「对该人」，这个试算无法判定是否另有隐去的代词。

### 3650

反例　[`cookies`](../../PhilosophyLean/Assessment.lean#L2321)

按组分色时，变标准成功，固定标准都失败。若两色都分给每组，固定一种也能使每组至少有一块合意，却仍有发出去的饼干不合意。

~~~text
ration(λ(x, y : 𝔹) . x = y, id) ∧ (∀(g : 𝔹) . ¬ration(λ(x, y : 𝔹) . x = y, λ(x : 𝔹) . g)) ∧ ration(λ(x, x′ : 𝔹) . ⊤, λ(x : 𝔹) . true) ∧ ¬(∀(x, y : 𝔹) . (λ(x′, x′′ : 𝔹) . ⊤)(x, y) ⟶ y = true)
~~~

**范围**　后一分法另加，用来查例 14 的存在量词和「每块」究竟涵盖哪些情况。

## 去年的甘草糖与没有受训的口味

[§§7.2.10–11，第 162–166 页，例 19–32](<https://www.johnmacfarlane.net/reltruth.pdf#page=177>)

> One year ago

移到去年或另一世界可以改变所评风味。作者保留评估标准，除非句子另指定对谁可口。葡萄酒例还假定在最接近的未受训世界里酒味没变。

### 3651

推论　[`shifted`](../../PhilosophyLean/Assessment.lean#L2335)

若风味相同而两地各自评一喜一厌，则从任一共同标准看两地同值。先前的肯定原处真，移到不喜欢处重评便不真，仍在的话触发撤回。

~~~text
∀(C, F, G : 𝒰) (f : C → F) (g : C → G) (L : G → F → Prop) (there, here : C) . f(there) = f(here) ⟶ L(g(there), f(there)) ⟶ ¬L(g(here), f(here)) ⟶ (∀(a : C) . verdict(f, g, L, there, a) ↔ verdict(f, g, L, here, a)) ∧ verdict(f, g, L, there, there) ∧ ¬verdict(f, g, L, there, here) ∧ Required(verdict(f, g, L), ⊤, there, here)
~~~

**范围**　同一标准下只换对象所处时间，不会把评估口味也换回去。

### 3687

推论　[`constant_flavor`](../../PhilosophyLean/Assessment.lean#L1658)

风味不变，原先喜欢，现时不喜欢，则原处肯定真，按现时标准重评旧肯定不真，原话仍有效就满足撤回条件。

~~~text
∀(C, F : 𝒰) (flavor : C → F) (favors : C → F → Prop) (u, a : C) . flavor(u) = flavor(a) ⟶ favors(u, flavor(u)) ⟶ ¬favors(a, flavor(a)) ⟶ flavorVerdict(flavor, favors, u, u) ∧ ¬flavorVerdict(flavor, favors, u, a) ∧ Required(flavorVerdict(flavor, favors), ⊤, u, a)
~~~

**范围**　这里实际更换了评估标准。明说「对我」的局部口味和反事实接近关系没有写入此式。

### 3652

推论　[`uninhabited`](../../PhilosophyLean/Assessment.lean#L2346)

若喜欢者必须活着，彼处无居民，就不会有人在那里喜欢。若风味仍同此处，且此处标准肯定它，彼处的可口按此评却成立。

~~~text
∀(C, F, G, X : 𝒰) (live, likes : C → X → Prop) . (∀(i : C) (x : X) . likes(i, x) ⟶ live(i, x)) ⟶ (∀(f : C → F) (g : C → G) (L : G → F → Prop) (there, here : C) . ¬(∃(x : X) . live(there, x)) ⟶ f(there) = f(here) ⟶ L(g(here), f(here)) ⟶ ¬(∃(x : X) . likes(there, x)) ∧ verdict(f, g, L, there, here))
~~~

**范围**　无人世界仍给出某物的风味是补设。形式化没有选定最近世界。

## 事实与计划的配对

[§§7.3.1–3，第 167–173 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=184>)

> hyperplan

遇到混合了事实与计划的条件句，逐个指定态度还要交代它们怎样组合。作者转述吉巴德以完备事实状态和完备计划成对，再据与其他状态相容与否表征内容的做法。

### 3653

概念与条件　[`recover`](../../PhilosophyLean/Assessment.lean#L2359)

两个内容同任意测试能否在一点共存的答案全相同，等价于逐点同值。

~~~text
∀(X : 𝒰) (p, q : X → Prop) . (∀(r : X → Prop) . compatible(p, r) ↔ compatible(q, r)) ↔ (∀(x : X) . p(x) ↔ q(x))
~~~

**范围**　同 3553，取单点作测试。下面另限测试种类。

### 3654

反例　[`pureTests`](../../PhilosophyLean/Assessment.lean#L2378)

两维各两值，取两坐标相等的一组和不等的一组。两组互不相容，却对只查第一维或只查第二维的任意测试给同样答案。

~~~text
¬compatible(equalPair, unequalPair) ∧ (∀(r : 𝔹 → Prop) . compatible(equalPair, λ(z : 𝔹 × 𝔹) . r(π₁(z))) ↔ compatible(unequalPair, λ(z : 𝔹 × 𝔹) . r(π₁(z)))) ∧ (∀(r : 𝔹 → Prop) . compatible(equalPair, λ(z : 𝔹 × 𝔹) . r(π₂(z))) ↔ compatible(unequalPair, λ(z : 𝔹 × 𝔹) . r(π₂(z))))
~~~

**范围**　纯事实与纯口味测试各自都看不出搭配差别。原文还容许混合测试。

## 亚历克斯的喜好与她相信的事

[§§7.3.3–4，第 173–175 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=188>)

> Alex

亚历克斯喜欢甘草糖，却因读到只有没教养的人才会觉得它可口，不肯这样相信。原文用这种情形检查判断与喜好的心理关系，随后转回不同时地怎样算同意或反对。

### 3688

例证　[`alex`](../../PhilosophyLean/Assessment.lean#L1688)

可让一切理性点上相信都与喜欢等值，确有理性点，另有一点喜欢却不相信。

~~~text
∃(rational, likes, believes : 𝔹 → Prop) . (∀(a : 𝔹) . rational(a) ⟶ (believes(a) ↔ likes(a))) ∧ rational(true) ∧ likes(false) ∧ ¬believes(false)
~~~

**范围**　最后一点必不理性。给出理性条件下的配合，不自动得到两种心理状态等同。

### 3655

推论　[`disagreementGap`](../../PhilosophyLean/Assessment.lean#L2393)

喜欢与不喜欢两内容不能同处成立。按各自使用处评，两方可各自准确。肯定仍有效而转到相反口味时，只有按评估处重评才触发撤回。

~~~text
∀(C : 𝒰) (L : C → Prop) (u, v : C) . L(u) ⟶ ¬L(v) ⟶ ¬compatible(L, λ(a : C) . ¬L(a)) ∧ (∀(a : C) . personal(L, u, a) ∧ ¬personal(L, v, a)) ∧ Required(assessed(L), ⊤, u, v) ∧ ¬Required(personal(L), ⊤, u, v)
~~~

**范围**　把相容性与撤回条件分别给出。单凭内容互斥还没有选择旧断言该按哪处口味检验。

## 口袋里还有两美元

[第八章开头，第 176–178 页，例 1–2 与 Closure](<https://www.johnmacfarlane.net/reltruth.pdf#page=190>)

> Pickpockets

能说自己知道口袋里还有两美元，却不能排除刚才被偷。摸过口袋又要考虑钞票会不会是假的。书中的闭合原则说，已知之事若明显蕴涵另一事，就能不作进一步经验调查而获知后者。

### 3656

推论　[`closure`](../../PhilosophyLean/Assessment.lean#L2404)

固定相关可能和排除能力，已知 p 且每个可能点上 p 蕴涵 q，把相信 q 设为成立，就满足 q 的知识条件。

~~~text
∀(W : 𝒰) (p, q : W → Prop) (w : W) (b : Prop) (ruled, relevant : W → Prop) . knows(p, w, b, ruled, relevant) ⟶ (∀(x : W) . p(x) ⟶ q(x)) ⟶ knows(q, w, ⊤, ruled, relevant)
~~~

**范围**　用到 q 的反例也是 p 的反例。没有从蕴涵本身推出相信，也没有检验明显性。

### 3689

推论　[`closure_capacity`](../../PhilosophyLean/Assessment.lean#L1696)

在同一限制下，给定任何针对 q 的信念条件，只要它满足，就可从已知 p 与逐点蕴涵得到知道 q。

~~~text
∀(W : 𝒰) (p, q : W → Prop) (actual : W) (b : Prop) (r, s : W → Prop) . knows(p, actual, b, r, s) ⟶ (∀(w : W) . p(w) ⟶ q(w)) ⟶ (∀(bq : Prop) . bq ⟶ knows(q, actual, bq, r, s))
~~~

**范围**　把相信 q 明列为前提。能否无需调查便形成这项信念还需说明。

### 3657

例证　[`pockets`](../../PhilosophyLean/Assessment.lean#L2419)

只考虑已花掉时知道有钱。把失窃列入就还不知道没被偷。摸过口袋后又知道有钱，再加入假钞就不知道。

~~~text
knows(money, genuine, ⊤, beforeCheck, beforeCheck) ∧ ¬knows(λ(w : Pocket) . w ≠ stolen, genuine, ⊤, beforeCheck, afterCheck) ∧ knows(money, genuine, ⊤, afterCheck, afterCheck) ∧ ¬knows(money, genuine, ⊤, afterCheck, λ(x : Pocket) . ⊤)
~~~

**范围**　实际持有真钞，相信已给定。前几张表只列反面可能，实际真另查。

### 3690

推论　[`standards_shift`](../../PhilosophyLean/Assessment.lean#L1702)

设两项信念都已具备。按原标准知道 p，p 逐点蕴涵 q，另一个标准收入了尚未排除的非 q 情形。则按原标准也知道 q，改用后一标准，两项都不知道。

~~~text
∀(W : 𝒰) (p, q : W → Prop) (w : W) (r, s, t : W → Prop) . knows(p, w, ⊤, r, s) ⟶ (∀(x : W) . p(x) ⟶ q(x)) ⟶ (∃(x : W) . t(x) ∧ ¬q(x) ∧ ¬r(x)) ⟶ knows(q, w, ⊤, r, s) ∧ ¬knows(p, w, ⊤, r, t) ∧ ¬knows(q, w, ⊤, r, t)
~~~

**范围**　两项信念均按已具备处理。跨标准拼接这两个判断会掩盖标准内的闭合。

## 近似、误导与澄清

[§8.1，第 179–181 页，参看第 188–189 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=193>)

> San Francisco

从旧金山到洛杉矶说四百英里，可以承认是约数。被质疑知道口袋有钱时，人们却未必同样承认只是说个大概，也不轻易补上一套所用标准。借此试验从判断反推标准能看到多少。

### 3658

推论　[`restraint`](../../PhilosophyLean/Assessment.lean#L2449)

若自评为真却有误导风险，就不满足真且无风险的联合检验，反面断言也不通过自评真条件。

~~~text
∀(C : 𝒰) (p : Claim(C)) (risk : C → Prop) (c : C) . p(c, c) ⟶ risk(c) ⟶ ¬(reflexivePermission(p, c) ∧ ¬risk(c)) ∧ ¬reflexivePermission(λ(u, a : C) . ¬p(u, a), c)
~~~

**范围**　风险抑制肯定，没有替否定提供真值。这里只处理这个推断。

### 3659

概念与条件　[`probe`](../../PhilosophyLean/Assessment.lean#L2676)

取非实际点 z，给定相信实际情形有别于 z。说不知道这一点，当且仅当 z 相关且未被排除。

~~~text
∀(W : 𝒰) (actual, z : W) (excluded, s : W → Prop) . z ≠ actual ⟶ (¬knows(λ(x : W) . x ≠ z, actual, ⊤, excluded, s) ↔ residual(actual, excluded, s, z))
~~~

**范围**　前提固定实际点与排除能力，并许可单独指明这个备选。

### 3660

概念与条件　[`recoverRange`](../../PhilosophyLean/Assessment.lean#L2688)

固定实际点和排除的范围，并把两张表的相信条件都设为真。对每个补语 p，两表对 p 的知识判定相同，当且仅当两表各自相关、未排除且非实际的点恰好相同。

~~~text
∀(W : 𝒰) (actual : W) (excluded, s, t : W → Prop) . (∀(p : W → Prop) . knows(p, actual, ⊤, excluded, s) ↔ knows(p, actual, ⊤, excluded, t)) ↔ (∀(z : W) . residual(actual, excluded, s, z) ↔ residual(actual, excluded, t, z))
~~~

**范围**　补语任取且相信条件已满足。已排除的项不再妨碍知识，实际点另由事实性处理。

## 一场谈话尚未定下统一标准

[§8.1，第 181–182 页及注 5](<https://www.johnmacfarlane.net/reltruth.pdf#page=195>)

> Chiara

说基娅拉对五年级学生算高，对美国成年女性不高，明确了各自的比较范围。谈知识时，若把谈话双方交给一个尚未解决分歧的共同标准，肯定和否定都会遇到条件。

### 3661

例证　[`splitDecision`](../../PhilosophyLean/Assessment.lean#L2461)

宽处满足、严处不满足，按两处都认可的条件，肯定和否定各自失败。各按使用处则都可得相应值，同一评估处不能同时得二相反值。

~~~text
∀(C : 𝒰) (k : C → Prop) (lo, hi : C) . k(lo) ⟶ ¬k(hi) ⟶ ¬positive(k, lo, hi) ∧ ¬negative(k, lo, hi) ∧ (∀(a : C) . personal(k, lo, a) ∧ ¬personal(k, hi, a)) ∧ ¬(∃(a : C) . assessed(k, lo, a) ∧ ¬assessed(k, hi, a))
~~~

**范围**　每处的判定仍二值。双方未协调时怎样取共同结果是另给的规则。

## 弗雷德口袋里的钱

[§8.2，第 182–184 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=197>)

> Fred

弗雷德能排除失窃，不能排除假钞。我们考虑假钞而他没有，或他要向税局缴款而我们自己利害甚小。把三处标准分开，才看得出第一人称现在时例子的限制。

### 3662

概念与条件　[`firstPerson`](../../PhilosophyLean/Assessment.lean#L2475)

主体、说话者和评估者的情境重合时，三种规则同答。若任由主体与使用处分开仍要求前两规则同答，恰好要求各标准下结论不变。

~~~text
∀(C : 𝒰) (k : C → Prop) . (∀(c : C) . (subjectRule(k, c, c, c) ↔ useRule(k, c, c, c)) ∧ (useRule(k, c, c, c) ↔ assessorRule(k, c, c, c))) ∧ ((∀(s, u : C) . subjectRule(k, s, u, u) ↔ useRule(k, s, u, u)) ↔ (∀(x, y : C) . k(x) ↔ k(y)))
~~~

**范围**　后一比较把评估点留在使用处。规则都给同一张知识表选入口。

### 3663

例证　[`fredTable`](../../PhilosophyLean/Assessment.lean#L2488)

宽标准下弗雷德知道有钱，严标准下不知道。

~~~text
fred(false) ∧ ¬fred(true)
~~~

**范围**　宽表含实际、花掉、被偷，两个反例均已排除。严表另加未排除的假钞。

### 3664

例证　[`fredCrossings`](../../PhilosophyLean/Assessment.lean#L2503)

主体宽、发言者严，按主体肯定，按发言者否定。两人对换便反过来，两处都严则两者都否定。

~~~text
(subjectRule(fred, false, true, true) ∧ ¬useRule(fred, false, true, true)) ∧ (¬subjectRule(fred, true, false, false) ∧ useRule(fred, true, false, false)) ∧ ¬subjectRule(fred, true, true, true) ∧ ¬useRule(fred, true, true, true)
~~~

**范围**　书中还说仅仅谈论弗雷德的税务就可能抬高谈话标准，表里未让标准相互影响。

## 谈论他人、过去与假设情形

[§8.2，第 184–187 页，例 3–9](<https://www.johnmacfarlane.net/reltruth.pdf#page=198>)

> IRS

咖啡馆里进出的人、早上的自己、假如假钞成为切身威胁时的自己，依次让主体处境变动。作者再检验把当下关注投向别人，以及代入我的处境来回答，能保住哪些判断。

### 3665

推论　[`embedding`](../../PhilosophyLean/Assessment.lean#L2522)

两种主体标准给相反值时，只换主体处境，按主体的规则跟着改变。使用和评估处各自固定的规则都保持原值。

~~~text
∀(C : 𝒰) (k : C → Prop) (lo, hi : C) . k(lo) ⟶ ¬k(hi) ⟶ (∀(u, a : C) . subjectRule(k, lo, u, a) ∧ ¬subjectRule(k, hi, u, a)) ∧ (∀(u, a : C) . useRule(k, lo, u, a) ↔ useRule(k, hi, u, a)) ∧ (∀(u, a : C) . assessorRule(k, lo, u, a) ↔ assessorRule(k, hi, u, a))
~~~

**范围**　把其他知识条件固定，只换标准。没有用表中差异替代读者对原句的判断。

### 3666

反例　[`substitutionCost`](../../PhilosophyLean/Assessment.lean#L2512)

若回答一律按发言者本人的处境取值，就不能同时在主体宽而我严、主体严而我宽两种情形都否定知道。

~~~text
¬(∃(response : 𝔹 → 𝔹 → Prop) . (∀(s, u : 𝔹) . response(s, u) ↔ subjectRule(fred, u, u, u)) ∧ ¬response(false, true) ∧ ¬response(true, false))
~~~

**范围**　后一情形会被判为知道。两个指定否定来自待解释的判断，并未从函数推出。

## 时间位置也要辨认

[§8.3，第 187–189 页及注 10](<https://www.johnmacfarlane.net/reltruth.pdf#page=202>)

> world/time pairs

知道已到两点，要能排除现在才一点。即便只取一条世界历史，也有不同的世界与时间配对。书中用 s 记相关配对的集合，在实际点和被检查的可能点上都以同一 s 读补语。

### 3667

例证　[`locationInTime`](../../PhilosophyLean/Assessment.lean#L2530)

一个世界有两时。排除另一时，就能知道正处指定时刻，且未排除整条历史。若哪时都不排除便不知道。

~~~text
∃(excluded : 𝟙 × 𝔹 → Prop) . knows(λ(x : 𝟙 × 𝔹) . π₂(x) = true, ⟨⋆, true⟩, ⊤, excluded, λ(x : 𝟙 × 𝔹) . ⊤) ∧ ¬(∀(t : 𝔹) . excluded(⟨⋆, t⟩)) ∧ ¬knows(λ(x : 𝟙 × 𝔹) . π₂(x) = true, ⟨⋆, true⟩, ⊤, λ(x : 𝟙 × 𝔹) . ⊥, λ(x : 𝟙 × 𝔹) . ⊤)
~~~

**范围**　两时都列作相关，相信条件已给。

### 3668

概念与条件　[`closedReport`](../../PhilosophyLean/Assessment.lean#L2554)

给定一个可用的赋值 d。把世界与时间合成一点，对任一使用语境和评估语境，闭合的知识报告遍取赋值，与在使用处取实际点、评估处取相关范围直接检验等价。

~~~text
∀(W, C, D : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (exclude : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop) (d : D) (u, a : C) . close(point, λ(x : C) . ⋆, rangeAt, λ(x : W) (x′ : 𝟙) (s : W → Prop) (x′′ : D) . atIndex(p, bel, exclude, x, s), u, a) ↔ report(p, bel, exclude, point, rangeAt, u, a)
~~~

**范围**　给了一个可用赋值。实际处的相信也允许对 s 敏感。

### 3669

推论　[`indexedClosure`](../../PhilosophyLean/Assessment.lean#L2565)

同一 s 下若知道 p，且在所有点 p 蕴涵 q，则假定已相信 q 就满足知道 q 的条件。

~~~text
∀(W : 𝒰) (p, q : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x : W) (s : W → Prop) . atIndex(p, bel, ex, x, s) ⟶ (∀(y : W) . p(s, y) ⟶ q(s, y)) ⟶ atIndex(q, λ(x′ : W) (x′′ : W → Prop) . ⊤, ex, x, s)
~~~

**范围**　蕴涵只要求在这套 s 下成立。换标准后补语本身可能变值。

### 3670

推论　[`fixedStandard`](../../PhilosophyLean/Assessment.lean#L2574)

固定 s，两处实际真与否、相信与否分别相同，且在 s 内使补语不真的各点排除能力相同，则两处知道与否相同。

~~~text
∀(W : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x, y : W) (s : W → Prop) . (p(s, x) ↔ p(s, y)) ⟶ (bel(x, s) ↔ bel(y, s)) ⟶ (∀(z : W) . s(z) ⟶ ¬p(s, z) ⟶ (ex(x, z) ↔ ex(y, z))) ⟶ (atIndex(p, bel, ex, x, s) ↔ atIndex(p, bel, ex, y, s))
~~~

**范围**　只给充分条件，其他点的排除能力仍可变化。

### 3671

例证　[`evidenceShift`](../../PhilosophyLean/Assessment.lean#L2586)

失窃已经相关。查看口袋前不满足知道有钱的条件，查看后满足。

~~~text
¬knows(money, genuine, ⊤, beforeCheck, afterCheck) ∧ knows(money, genuine, ⊤, afterCheck, afterCheck)
~~~

**范围**　这里换的是证据，区别于例 4 保持证据相同而转移时间。

## 相关可能性扩大后的知识归属

[§8.3，第 188–189 页，参照 §8.5](<https://www.johnmacfarlane.net/reltruth.pdf#page=203>)

> relevant possibilities

固定实际点、信念、排除能力和补语在每一点的值，只换相关范围，可以精确找出原来成功的知识归属在哪些条件下失效。

### 3735

推论　[`stricter_standard`](../../PhilosophyLean/Assessment.lean#L143)

宽表是严表的子集，严处知道，则补语实际真，宽处也知道。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) (b : Prop) (ruled, low, high : W → Prop) . (∀(x : W) . low(x) ⟶ high(x)) ⟶ knows(p, w, b, ruled, high) ⟶ p(w) ∧ knows(p, w, b, ruled, low)
~~~

**范围**　没有改动所信内容和排除能力。嵌套补语另见 3676。

### 3678

推论　[`new_alternative`](../../PhilosophyLean/Assessment.lean#L148)

宽处知识成立，另一表列入一个未排除的反例，则补语实际仍真，另一表下已谈不上知道。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) (b : Prop) (ruled, low, high : W → Prop) . knows(p, w, b, ruled, low) ⟶ (∃(x : W) . high(x) ∧ ¬p(x) ∧ ¬ruled(x)) ⟶ p(w) ∧ ¬knows(p, w, b, ruled, high)
~~~

**范围**　反例不可能原先即相关，无须假设新表整体包含旧表。

### 3673

概念与条件　[`exactLoss`](../../PhilosophyLean/Assessment.lean#L2599)

原本知道，后来不再满足条件，当且仅当至少有一点后来相关、以前无关、补语在那里不真又尚未被排除。

~~~text
∀(W : 𝒰) (p : W → Prop) (actual : W) (b : Prop) (ruled, old, later : W → Prop) . knows(p, actual, b, ruled, old) ⟶ (¬knows(p, actual, b, ruled, later) ↔ (∃(z : W) . later(z) ∧ ¬old(z) ∧ ¬p(z) ∧ ¬ruled(z)))
~~~

**范围**　其余条件各自固定。新表可以同时删去别的项。

### 3674

例证　[`harmlessAddition`](../../PhilosophyLean/Assessment.lean#L2617)

查过口袋，相关范围从花掉扩大到还考虑失窃。确有新增项，但两种标准下都知道有钱。

~~~text
(∃(z : Pocket) . afterCheck(z) ∧ ¬beforeCheck(z)) ∧ knows(money, genuine, ⊤, afterCheck, beforeCheck) ∧ knows(money, genuine, ⊤, afterCheck, afterCheck)
~~~

**范围**　失窃已被排除。新添反例并不总产生知识损失。

## 知识报告里再嵌进知识报告

[§8.3，第 189 页，参看 §8.5](<https://www.johnmacfarlane.net/reltruth.pdf#page=203>)

> Relativist postsemantics

把所信内容也解释在相关范围 s 下，换标准时，旧表上的同一点就可能成为反例。用旁观者相信「弗雷德不知道」检验这一层变化。

### 3675

概念与条件　[`indexedLoss`](../../PhilosophyLean/Assessment.lean#L2712)

旧处知道，新处失效当且仅当实际补语不真、信念条件不再成立，或新表有未排除反例且该点旧时无关或旧时满足补语，三项至少有一。

~~~text
∀(W : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x : W) (s, t : W → Prop) . atIndex(p, bel, ex, x, s) ⟶ (¬atIndex(p, bel, ex, x, t) ↔ ¬p(t, x) ∨ ¬bel(x, t) ∨ (∃(z : W) . t(z) ∧ ¬p(t, z) ∧ ¬ex(x, z) ∧ (¬s(z) ∨ p(s, z))))
~~~

**范围**　世界与排除能力未动，补语和相信可以随标准变。

### 3676

反例　[`nestedReversal`](../../PhilosophyLean/Assessment.lean#L2632)

严表严格扩大宽表，旁观者在宽处不知道弗雷德无知，在严处反倒知道。

~~~text
(∀(z : Pocket) . stakes(false, z) ⟶ stakes(true, z)) ∧ (∃(z : Pocket) . stakes(true, z) ∧ ¬stakes(false, z)) ∧ ¬atIndex(ignorant, λ(x : Pocket) (x′ : Pocket → Prop) . ⊤, λ(x, x′ : Pocket) . ⊥, genuine, stakes(false)) ∧ atIndex(ignorant, λ(x : Pocket) (x′ : Pocket → Prop) . ⊤, λ(x, x′ : Pocket) . ⊥, genuine, stakes(true))
~~~

**范围**　设旁观者一直相信这一否定，且不能排除任何点。严处弗雷德在所有点都不满足知识条件，故外层没有反例。

## 山姆昨天说自己知道

[§§8.3–8.4.1，第 189–192 页，例 10–12](<https://www.johnmacfarlane.net/reltruth.pdf#page=205>)

> Sam said

沿用同一知识关系，换成按使用处定相关范围，就得到非指示语境主义。今天可以不承认山姆昨天所说的内容为真，对昨天那次发言需要收回与否仍会有不同判断。

### 3677

概念与条件　[`useProjection`](../../PhilosophyLean/Assessment.lean#L2662)

把评估换回使用处，知识报告就只按使用处选实际点和相关范围。固定使用后值不再随评估变。

~~~text
∀(W, C : 𝒰) (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop) . (∀(u, a : C) . reflexiveProjection(report(p, bel, ex, point, rangeAt), u, a) ↔ atIndex(p, bel, ex, point(u), rangeAt(u))) ∧ fixedExtension(reflexiveProjection(report(p, bel, ex, point, rangeAt)))
~~~

**范围**　知识关系内部仍读取相关范围，改的是初始化的来源。

### 3691

推论　[`sam`](../../PhilosophyLean/Assessment.lean#L1711)

山姆在旧标准合格，新标准收入未排除反例。按新处自评的投影不真，未撤的旧话按评估处读触发撤回，按原处读却不触发。

~~~text
∀(C, W : 𝒰) (p : W → Prop) (w : W) (r : W → Prop) (std : C → W → Prop) (u, a : C) . knows(p, w, ⊤, r, std(u)) ⟶ (∃(x : W) . std(a, x) ∧ ¬p(x) ∧ ¬r(x)) ⟶ ([verdict : Claim(C) ≔ λ(x, j : C) . knows(p, w, ⊤, r, std(j))] ¬reflexiveProjection(verdict, a, a) ∧ Required(verdict, ⊤, u, a) ∧ ¬Required(reflexiveProjection(verdict), ⊤, u, a))
~~~

**范围**　旧证据固定。今天新作的判断和重评昨天那一次在表上位置不同。

### 3672

推论　[`fredRetraction`](../../PhilosophyLean/Assessment.lean#L2649)

弗雷德例中两表自评同值。两处都肯定和两处都否定均失败，同一评估也不能兼取相反判断。升到严处，只有重评表触发撤回。

~~~text
(∀(c : 𝔹) . reflexivePermission(reflexiveProjection(assessed(fred)), c) ↔ reflexivePermission(assessed(fred), c)) ∧ (¬positive(fred, false, true) ∧ ¬negative(fred, false, true)) ∧ ¬(∃(a : 𝔹) . assessed(fred, false, a) ∧ ¬assessed(fred, true, a)) ∧ Required(assessed(fred), ⊤, false, true) ∧ ¬Required(reflexiveProjection(assessed(fred)), ⊤, false, true)
~~~

**范围**　以那次肯定仍有效为条件。形式上复用第五章的规则。

## 亚历克斯、贝丝和坎迪丝

[§8.4.2，第 192–194 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=207>)

> Beth

贝丝和坎迪丝赞同同一套标准，对山姆的根据够不够却一肯定一否定。亚历克斯用另一套标准，与坎迪丝一样否定。这让单凭标准立场来说明争论的做法受到限制。

### 3692

反例　[`three_attributors`](../../PhilosophyLean/Assessment.lean#L1721)

用自然数给人编号，只有 0 号采用严格标准，只有 1 号作肯定回答。无法给出一个只读双方是否严格的关系，使它对任意两人都恰在两人实际回答一肯定一否定时成立。

~~~text
[strict : ℕ → Prop ≔ λ(person : ℕ) . person = 0] [affirms : ℕ → Prop ≔ λ(person : ℕ) . person = 1] ¬(∃(clash : Prop → Prop → Prop) . ∀(i, j : ℕ) . clash(strict(i), strict(j)) ↔ ¬(affirms(i) ↔ affirms(j)))
~~~

**范围**　标签 0 严、1 肯定、2 宽且否定。比较 0 与 1、0 与 2 两组已足够。

## 汉娜重评约翰与鲍勃

[§§8.5–6，第 194–200 页，例 15–20](<https://www.johnmacfarlane.net/reltruth.pdf#page=209>)

> Hannah

约翰与汉娜各自判断有没有知识。由「知道」推出补语时，求值位置不能悄悄换掉。鲍勃答「那是真的」，汉娜再评这句话，和鲍勃明说按原来语境评有别。

### 3693

推论　[`factivity_all_pairs`](../../PhilosophyLean/Assessment.lean#L1738)

任一使用和评估对上，知识归属成立就推出同一评估范围、同一实际点下补语成立。

~~~text
∀(C, W : 𝒰) (p : (W → Prop) → W → Prop) (spot : C → W) (bel : C → C → Prop) (ruled, std : C → W → Prop) . absolute(knowledgeAt(p, spot, bel, ruled, std), λ(u, a : C) . p(std(a), spot(u)))
~~~

**范围**　补语仍可嵌套知识。推断全程保持语境对。

### 3694

推论　[`no_neutral_observer`](../../PhilosophyLean/Assessment.lean#L1744)

若每一处约翰一方的高阶判断推出 p，汉娜一方的高阶判断推出非 p，就没有一处能同时认可两者。

~~~text
∀(C : 𝒰) (p, j, h : C → Prop) . (∀(a : C) . j(a) ⟶ p(a)) ⟶ (∀(a : C) . h(a) ⟶ ¬p(a)) ⟶ ¬(∃(a : C) . j(a) ∧ h(a))
~~~

**范围**　未要求两人在各自处实际满足那些高阶判断。

### 3695

推论　[`bob_report`](../../PhilosophyLean/Assessment.lean#L1751)

原处自评真、重评不真时，一元真谓词随重评变成不真。明说固定原评估的报告仍真。

~~~text
∀(C : 𝒰) (p : Claim(C)) (u, a : C) . p(u, u) ⟶ ¬p(u, a) ⟶ ¬monadicTrue(p, u, a) ∧ fixedReport(p, u, a)
~~~

**范围**　用共同的原语境代表两人当时的位置。关于标准的技术说法见例 15、17。

## 世界在一个时刻以前重合

[§§9.1.1–4，第 202–204 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=217>)

> Death Valley

分支世界的过去与现在相同，以后可以分开。作者逐时核对个体域和每个原子谓词的外延，以此定义从某世界在某时可及的世界。

### 3696

推论　[`history_equivalence`](../../PhilosophyLean/Assessment.lean#L1759)

到时刻 t 为止记录相同是等价关系。s 不晚于 t 时，直到 t 仍相同的记录直到 s 也相同。

~~~text
∀(W, X : 𝒰) (trace : W → ℕ → X) (s, t : ℕ) . s ≤ t ⟶ Equivalence(access(trace, t)) ∧ (∀(w, v : W) . access(trace, t, w, v) ⟶ access(trace, s, w, v))
~~~

**范围**　以自然数编号时间，把一时的全部记录打包为任意类型。两段记录以后真会分开还需实例。

## 明天会晴或不会晴

[§§9.5–6，第 215–221 页，例 12–19、25–26](<https://www.johnmacfarlane.net/reltruth.pdf#page=231>)

> tautology

皮尔士式读法把「明天」读成对所有延续的量化。晴天尚未确定时，外层否定和内层否定由此分开。给未来偶然句一律标上未定值又遇到析取问题，例 25、26 里只有后一式的两项互为否定。

### 3697

推论　[`peirce_scope`](../../PhilosophyLean/Assessment.lean#L1769)

晴与不晴各有延续时，不能说各支都晴，也不能说各支都不晴。逐支看，晴或不晴却处处成立。

~~~text
∀(W : 𝒰) (s, p : W → Prop) . (∃(w : W) . s(w) ∧ p(w)) ⟶ (∃(w : W) . s(w) ∧ ¬p(w)) ⟶ ¬allAt(s, p) ∧ ¬allAt(s, λ(w : W) . ¬p(w)) ∧ allAt(s, λ(w : W) . p(w) ∨ ¬p(w))
~~~

**范围**　末步逐世界用排中律。「并非全晴」与「全不晴」在此取值相反。

### 3698

反例　[`truth_table_limit`](../../PhilosophyLean/Assessment.lean#L1776)

风、晴、不晴同取未定值，任何只读两输入的表都无法把「风或不晴」判作未定又把「晴或不晴」判作真。

~~~text
∀(X : 𝒰) (i, t : X) . i ≠ t ⟶ (∀(combine : X → X → X) (wind, sun, noSun : X) . wind = i ⟶ sun = i ⟶ noSun = i ⟶ ¬(combine(wind, noSun) = i ∧ combine(sun, noSun) = t))
~~~

**范围**　假定两种目标值有别。前一析取也须确实留有晴而无风的可能，才能在书中担当未定的一例。

## 杰克回看周一的预报

[§§9.7–9.8.2，第 224–228 页，图 9.2](<https://www.johnmacfarlane.net/reltruth.pdf#page=240>)

> Jake still accepts

主任证明周一还没定下周二的天气。杰克周二见到晴天仍接受这个证明，也仍认为自己昨天说对了。第 226 页的规则保留使用时间，评估处的世界集严格缩小时才改用那个集合。

### 3679

推论　[`future_settled`](../../PhilosophyLean/Assessment.lean#L163)

新集严格缩小且其上处处成立，旧集有反例，则按新处评估为真，按旧集并非处处真。

~~~text
∀(W : 𝒰) (base, later, p : W → Prop) . narrows(base, later) ⟶ (∀(w : W) . later(w) ⟶ p(w)) ⟶ (∃(w : W) . base(w) ∧ ¬p(w)) ⟶ (∀(w : W) . horizons(base, later, w) ⟶ p(w)) ∧ ¬(∀(w : W) . base(w) ⟶ p(w))
~~~

**范围**　要把起点说成正反皆开放，还须有一条支持旧话的历史。新集非空就足够，单凭严格缩小容许空集。

### 3699

例证　[`jake_branches`](../../PhilosophyLean/Assessment.lean#L1791)

周一三条历史在一起，周二晴侧保留两条，雨侧一条。晴侧判周一预报准确，雨侧判其否定成立。周一还没有全晴，也选不出一个世界兼顾两次评估。

~~~text
allAt(horizons(monday, sunnyCase), sunnyCase) ∧ allAt(horizons(monday, rainyCase), λ(w : Branch) . ¬sunnyCase(w)) ∧ ¬allAt(monday, sunnyCase) ∧ ¬(∃(w : Branch) . (sunnyCase(w) ↔ allAt(sunnyCase, sunnyCase)) ∧ (sunnyCase(w) ↔ allAt(rainyCase, sunnyCase)))
~~~

**范围**　条数是模型的选择。最后否定的是固定一条历史后用其晴雨同时给出两次结果的做法。

### 3700

反例　[`disjoint_not_intersection`](../../PhilosophyLean/Assessment.lean#L1809)

两处的世界集非空且不相交时，交集上连荒谬式也处处成立，书中规则下却做不到。

~~~text
∀(W : 𝒰) (s, t : W → Prop) . (∃(w : W) . s(w)) ⟶ (∃(w : W) . t(w)) ⟶ (∀(w : W) . s(w) ⟶ ¬t(w)) ⟶ allAt(update(s, t), λ(x : W) . ⊥) ∧ ¬allAt(horizons(s, t), λ(x : W) . ⊥)
~~~

**范围**　两处分支已分开，评估集没有包含在使用集内，规则仍取原集。

## 按情形推理与历史必然性

[§9.8.3，第 229–230 页，式 40–43](<https://www.johnmacfarlane.net/reltruth.pdf#page=243>)

> meta-rule

在使用和评估相合处，从 p 到历史必然 p 是对角后承。宿命论推理把这样的后承用到排中式的各个支项，须检查换到逐世界推理后能否沿用。

### 3701

反例　[`cases_rule_limit`](../../PhilosophyLean/Assessment.lean#L1820)

固定一个有正反分支的节点，任意命题遍及该节点当且仅当它的必然式也遍及。排中遍及节点，「必然 p 或必然非 p」却不遍及。

~~~text
∀(W : 𝒰) (s, p : W → Prop) . (∃(w : W) . s(w) ∧ p(w)) ⟶ (∃(w : W) . s(w) ∧ ¬p(w)) ⟶ (∀(q : W → Prop) . allAt(s, q) ↔ allAt(s, settledAt(s, q))) ∧ allAt(s, λ(w : W) . p(w) ∨ ¬p(w)) ∧ ¬allAt(s, λ(w : W) . settledAt(s, p, w) ∨ settledAt(s, λ(v : W) . ¬p(v), w))
~~~

**范围**　节点内每一世界都以整节点为可及域。单个分支上 p 成立不保证遍及。

## 硬币落地前下注

[§9.10，第 233–236 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=248>)

> payoff

若据当前自评不真就把可信度压到零，会错过拿一元赌正面赢一百元的机会。作者把相信非 p 对可信度的约束同当前没有资格全信 p 分开。

### 3702

例证　[`fair_coin`](../../PhilosophyLean/Assessment.lean#L1830)

两条历史一正一反，两种结果都没有遍及。按各一份权重，一百加零大于两份赌金之和。

~~~text
¬allAt(λ(x : 𝔹) . ⊤, λ(b : 𝔹) . b = true) ∧ ¬allAt(λ(x : 𝔹) . ⊤, λ(b : 𝔹) . b ≠ true) ∧ 1 · 100 + 1 · 0 > 2 · 1
~~~

**范围**　将期望收益同乘二比较，按金额线性计效用。等权来自公平币设定，不能从分支数本身读出。

## 咖啡馆里听见的消息

[§§10.1–2，第 240、242–245 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=258>)

> Eavesdropping

萨莉说乔可能在中国。插话的旁听者知道乔还没拿到签证。若每次都把旁听者算进原先的知情群体，萨莉能据自己知道的事作出哪些判断便成了问题。

### 3703

推论　[`eavesdropper`](../../PhilosophyLean/Assessment.lean#L1837)

把两方信息取交后仍保留说话者对每个普通命题的可能性判断，当且仅当旁听者没有排除原来任何一处可能世界。

~~~text
∀(W : 𝒰) (s, g : W → Prop) . (∀(p : W → Prop) . might(s, p) ⟶ might(update(s, g), p)) ↔ (∀(w : W) . s(w) ⟶ g(w))
~~~

**范围**　逆查每一世界时都能取只在该处成立的命题。若谈论的命题较少，差异可能不显。

## 抽屉里找钥匙

[§10.4.3，第 258–260 页，例 27–28，另见第 264 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=272>)

> drawer

亚历克斯说钥匙可能在抽屉，等比利看过后仍能辩解当时那样说有根据。书中细辨这番辩解是否还要坚持原话，以及明说只据当时所知会怎样。

### 3680

推论　[`eliminate_possibility`](../../PhilosophyLean/Assessment.lean#L176)

原信息容许 p 时，补入非 p 后已没有支持 p 的世界。

~~~text
∀(W : 𝒰) (i, p : W → Prop) . might(i, p) ⟶ might(i, p) ∧ ¬might(update(i, λ(w : W) . ¬p(w)), p)
~~~

**范围**　固定普通命题，更新只剔除世界。嵌套模态还会重新读取信息集。

### 3704

推论　[`keys`](../../PhilosophyLean/Assessment.lean#L1847)

原先里外都可能，不能否定在内的可能性。补入不在内后，尚未撤回的「可能在内」满足撤回条件，固定在原信息上的报告不满足。

~~~text
∀(W : 𝒰) (s, p : W → Prop) . might(s, p) ⟶ might(s, λ(w : W) . ¬p(w)) ⟶ ¬(¬might(s, p)) ∧ might(s, λ(w : W) . ¬p(w)) ∧ ([possible : Claim(W → Prop) ≔ λ(x, i : W → Prop) . might(i, p)] Required(possible, ⊤, s, update(s, λ(w : W) . ¬p(w))) ∧ ¬Required(fixedReport(possible), ⊤, s, update(s, λ(w : W) . ¬p(w))))
~~~

**范围**　第二种报告一直按原信息算。这里没有判断亚历克斯当时实际想说哪一个。

## 忘掉昨天做过的证明

[§10.4.4，第 260–261 页，参看 §§10.5.1–2](<https://www.johnmacfarlane.net/reltruth.pdf#page=274>)

> Theorem

昨天证出定理 X，今天连当时证实还是证伪都忘了。批评昨天的发言和眼下重新探究时，用得上的信息可以不同。

### 3705

推论　[`forgotten`](../../PhilosophyLean/Assessment.lean#L1855)

旧信息全支持 X，今有非 X 的可能，今已不能说处处有 X，且至少新增一处旧信息排除的可能。

~~~text
∀(W : 𝒰) (before, now, p : W → Prop) . allAt(before, p) ⟶ might(now, λ(w : W) . ¬p(w)) ⟶ allAt(before, p) ∧ ¬allAt(now, p) ∧ (∃(w : W) . now(w) ∧ ¬before(w))
~~~

**范围**　两组信息只受这两个条件约束。何时选哪组依赖评估目的。

## 认知情态词的否定

[§§10.5.2–3，第 264–265 页，式 30–31](<https://www.johnmacfarlane.net/reltruth.pdf#page=279>)

> (30)

在同一索引上，「可能」搜寻未排除的见证，「必须」检查所有未排除世界。否定仍逐点运算。

### 3706

推论　[`modal_duals`](../../PhilosophyLean/Assessment.lean#L1869)

不可能 p 等价于必须非 p，并非必须 p 等价于可能非 p。

~~~text
∀(W : 𝒰) (i, p : W → Prop) . (¬might(i, p) ↔ allAt(i, λ(w : W) . ¬p(w))) ∧ (¬allAt(i, p) ↔ might(i, λ(w : W) . ¬p(w)))
~~~

**范围**　从否定全称抽出反例使用经典反证。空信息集也符合这两式。

## 据我所知的量词

[§10.5.4，第 265–266 页，FAK 公式、雨例及注 20](<https://www.johnmacfarlane.net/reltruth.pdf#page=279>)

> FAK

FAK 先取指定者在求值世界与时刻掌握的信息。第 265 页公式在新集里找一个见证，紧接的雨例却写每个世界。第 266 页注 20 的推演和正文的强等值支持按公式读。

### 3707

推论　[`fak_absorbs_might`](../../PhilosophyLean/Assessment.lean#L1882)

依存在式，先切到指定者的信息，再看 p 还是可能 p，FAK 的结果相同。

~~~text
∀(W : 𝒰) (info : W → W → Prop) (φ : Sentence(W)) (i : W → Prop) (w : W) . fak(info, possibleAt(φ), i, w) ↔ fak(info, φ, i, w)
~~~

**范围**　内外层在同一个新信息集内找见证。即使 p 也读该集合，或集合空，等值仍成立。

### 3708

校读　[`fak_readings`](../../PhilosophyLean/Assessment.lean#L1891)

两个世界仅一处有雨。存在读法给真，全称读法给假，而「可能下雨」在两处都真。

~~~text
[rain : 𝔹 → Prop ≔ λ(w : 𝔹) . w = true] fak(λ(x : 𝔹) . unknown, fact(rain), unknown, true) ∧ ¬allAt(unknown, rain) ∧ accept(possibleAt(fact(rain)), unknown)
~~~

**范围**　末项正好是把全称读法套在「可能下雨」上的结果。这样读不能再消去内层「可能」。

## 乔若在中国就不可能在波士顿

[§10.5.5，第 267–271 页，图 10.1–2，例 36–45、注 25](<https://www.johnmacfarlane.net/reltruth.pdf#page=284>)

> Boston

两地各自开放。条件句要在足以接受前件、又尽量保留原有可能的信息集上接受后件。书中逐一检查这样的极大子集，并借直陈语气的预设解释有些前件何以难懂。

### 3709

推论　[`factual_update`](../../PhilosophyLean/Assessment.lean#L1904)

若前件只看世界，条件句在某点为真当且仅当后件在原信息与前件外延之交上被接受。

~~~text
∀(W : 𝒰) (i, p : W → Prop) (ψ : Sentence(W)) (w : W) . indicative(fact(p), ψ, i, w) ↔ accept(ψ, update(i, p))
~~~

**范围**　此时交集包含每个合格子集，因而是唯一极大者。一般的前件也可读信息集。

### 3710

例证　[`boston_china`](../../PhilosophyLean/Assessment.lean#L1919)

两地都可能且不能同在，原集不接受「不可能在波士顿」，却接受「若在中国就不可能在波士顿」。

~~~text
∀(W : 𝒰) (i, china, boston : W → Prop) . might(i, china) ⟶ might(i, boston) ⟶ (∀(w : W) . china(w) ⟶ ¬boston(w)) ⟶ might(i, china) ∧ might(i, boston) ∧ ¬accept(impossibleAt(boston), i) ∧ accept(indicative(fact(china), impossibleAt(boston)), i)
~~~

**范围**　更新保留中国的可能且排除波士顿，后件在更新后重新求值。

### 3711

推论　[`yalcin`](../../PhilosophyLean/Assessment.lean#L1931)

接受「在波士顿，同时可能不在波士顿」当且仅当信息集为空。

~~~text
∀(W : 𝒰) (p, i : W → Prop) . accept(λ(j : W → Prop) (w : W) . p(w) ∧ might(j, λ(v : W) . ¬p(v)), i) ↔ (∀(w : W) . ¬i(w))
~~~

**范围**　逐点为真和整集接受在这里有别。解释例 43、44 还用到前件未被排除的预设。

## 街面干燥与否后式

[§§10.3.3、10.5.5，第 252、271 页，例 19–20 及注 26](<https://www.johnmacfarlane.net/reltruth.pdf#page=285>)

> streets

例 19 从下雨则街面不干与街面干推出不下雨。例 20 把后件改成不可能干，第二前提改成可能干。第 271 页检查的是前提都被接受时结论是否也被接受。

### 3712

推论　[`dry_streets`](../../PhilosophyLean/Assessment.lean#L1940)

若原集接受下雨则不干，且每处都干，原集每处都不下雨。

~~~text
∀(W : 𝒰) (i, rain, dry : W → Prop) . accept(indicative(fact(rain), fact(λ(w : W) . ¬dry(w))), i) ⟶ allAt(i, dry) ⟶ allAt(i, λ(w : W) . ¬rain(w))
~~~

**范围**　若有下雨的世界，其街面在条件化后仍要干，就同后件相抵。这里的干与雨均只读世界。

### 3713

校读　[`modal_tollens_fails`](../../PhilosophyLean/Assessment.lean#L1947)

一处无雨且街面干，一处有雨且街面不干。这个信息集接受例 20 的两项前提「若下雨，街面就不可能干」和「街面可能干」，却不接受「没有下雨」。

~~~text
[rain : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [dry : 𝔹 → Prop ≔ λ(b : 𝔹) . b = false] accept(indicative(fact(rain), impossibleAt(dry)), unknown) ∧ accept(possibleAt(fact(dry)), unknown) ∧ ¬allAt(unknown, λ(w : 𝔹) . ¬rain(w))
~~~

**范围**　第 271 页末步只指出存在无雨的世界。要使「不下雨」不获接受还需有下雨的世界，第二点补足了这一步。

## 时态和态度补语里的信息来源

[§§10.5.6–7，第 271–277 页，尤见例 62](<https://www.johnmacfarlane.net/reltruth.pdf#page=290>)

> (62)

时态移动索引时间，信息参数可独立保持。莱特提到对方可能在苏黎世时，补上按追踪者所知来读，就能让「意识到」的补语获得相应的真值。

### 3714

推论　[`shifted_informant`](../../PhilosophyLean/Assessment.lean#L1958)

指定者未排除 p，当前已排除 p。固定世界后带 FAK 的普通报告在任意外层信息下都真，按当前信息直接说可能 p 却不真。

~~~text
∀(W : 𝒰) (info : W → W → Prop) (now, p : W → Prop) (w : W) . might(info(w), p) ⟶ ¬might(now, p) ⟶ (∀(j : W → Prop) . fak(info, fact(p), j, w)) ∧ ¬possibleAt(fact(p), now, w)
~~~

**范围**　指定者信息已给定。自然语言补语有无隐含的 FAK 仍需语境证据。

## 乔相信一件真事

[§10.6，第 277–279 页，例 63](<https://www.johnmacfarlane.net/reltruth.pdf#page=292>)

> (63)

从可能下雨以及乔相信可能下雨，推出乔相信的某事是真的。作者用这一推断考察把「可能」只放在相信方式中的做法，继而讨论相信可能与尚未排除之间的心理关系。

### 3715

推论　[`something_true`](../../PhilosophyLean/Assessment.lean#L1964)

若下雨在所给信息下可能，乔又相信这个可能命题，则有一项乔相信的内容在当前信息和世界下真。

~~~text
∀(W : 𝒰) (believes : Sentence(W) → Prop) (rain, i : W → Prop) (w : W) . might(i, rain) ⟶ believes(possibleAt(fact(rain))) ⟶ (∃(φ : Sentence(W)) . believes(φ) ∧ φ(i, w))
~~~

**范围**　见证就是可能下雨。模型把相信当作内容上的关系，未分析乔是否关注雨情。

## 投注的考虑和建议

[第十一章开头、§§11.1–3，第 280–286 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=295>)

> Blue Blazer

押哪匹马得看胜算。押注人按往绩看好 Blue Blazer，知情者却知道它被下了药。建议之所以切合原来的考虑，在于双方都在谈这次该押哪匹马。

### 3716

推论　[`decisive_change`](../../PhilosophyLean/Assessment.lean#L1969)

若同一策略在两处对估计值一取一舍，按评估处估计的判断随之改变，两估计值也必不同。

~~~text
∀(C, X : 𝒰) (estimate : C → X) (policy : X → Prop) (a, b : C) . policy(estimate(a)) ⟶ ¬policy(estimate(b)) ⟶ varies(assessed(λ(c : C) . policy(estimate(c)))) ∧ estimate(a) ≠ estimate(b)
~~~

**范围**　策略已经对两值给出不同结果。仅有概率差异仍可能留下相同选择。

### 3717

推论　[`advice`](../../PhilosophyLean/Assessment.lean#L1975)

两处对押这匹马给出相反判断，统一评估时没法一同准确。按知情处评估，押注人未撤的旧话满足撤回条件。

~~~text
∀(C : 𝒰) (backs : C → Prop) (bettor, adviser : C) . backs(bettor) ⟶ ¬backs(adviser) ⟶ (∀(a : C) . ¬(assessed(backs, bettor, a) ∧ ¬assessed(backs, adviser, a))) ∧ Required(assessed(backs), ⊤, bettor, adviser)
~~~

**范围**　用支持该选择来代表判断，未模拟跑马结果。各自在原处满足断言的真值条件可从两前提读出。

## 可选行动与做了就免不了做的事

[§11.4，第 288–291 页，Optimal、Deliberative Ought、注 10](<https://www.johnmacfarlane.net/reltruth.pdf#page=304>)

> father

俄狄浦斯能选择打路上的老人，打老人就打了自己的父亲，这一点不取决于他知不知道。作者先在可选项中找没有更好选项的行动，再看这些行动都要求做什么。

### 3718

推论　[`inherited_duty`](../../PhilosophyLean/Assessment.lean#L1993)

如果行动之间的要求关系传递，该做甲且做甲须做乙，便也该做乙。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) . (∀(x, y, z : A) . needs(d, x, y) ⟶ needs(d, y, z) ⟶ needs(d, x, z)) ⟶ (∀(x, y : A) . duty(d, x) ⟶ needs(d, x, y) ⟶ duty(d, y))
~~~

**范围**　乙可以不在可选项内。第 290 页注 10 明说科洛德尼不同意这条义务推论。

### 3719

推论　[`rescue`](../../PhilosophyLean/Assessment.lean#L1999)

若救甲、救乙各为最优行动，彼此互不要求，且每一种最优行动都要求救人，则救人是义务，指定救甲和指定救乙这两项都不构成义务。

~~~text
∀(A : 𝒰) (d : Deliberation(A)) (x, y, one : A) . topChoice(d, x) ⟶ topChoice(d, y) ⟶ ¬needs(d, x, y) ⟶ ¬needs(d, y, x) ⟶ (∀(z : A) . topChoice(d, z) ⟶ needs(d, z, one)) ⟶ duty(d, one) ∧ ¬duty(d, x) ∧ ¬duty(d, y)
~~~

**范围**　各自都找到了反例，故两个指定对象的义务都不成立。还可能有别的最优行动。

### 3720

反例　[`empty_optima`](../../PhilosophyLean/Assessment.lean#L2007)

让每个自然数都可选，数越大越好。没有最优项，于是即使每项只要求自身，也会推出项项都该做。

~~~text
[d : Deliberation(ℕ) ≔ mk(λ(x : ℕ) . ⊤, λ(x, y : ℕ) . y ≤ x, Eq)] (∀(x : ℕ) . ¬topChoice(d, x)) ∧ (∀(x : ℕ) . duty(d, x))
~~~

**范围**　全称条件在空域上成立。这是在检查无限选项的边界，湖中救人的例子有最优项。

## 矿工的位置与堵井的选择

[§11.5.1，第 291–294 页，式 5–9，另见第 270 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=306>)

> shaft

十名矿工都在同一条井道。堵对了全救，堵错了全失，两边都不堵则救九名。两个条件句各按已知位置来算，析取结论却回到位置未明的情形。

### 3736

辅助引理　[`unique_best`](../../PhilosophyLean/Assessment.lean#L205)

某方案保证救到 n 名，其他各案都有一种开放情形救不到 n 名，则该方案最优且应当选。

~~~text
∀(i : 𝔹 → Prop) (x : Move) (n : ℕ) . guarantee(i, x, n) ⟶ (∀(y : Move) . y ≠ x ⟶ (∃(w : 𝔹) . i(w) ∧ saves(y, w) < n)) ⟶ optimal(i, x) ∧ ought(i, x)
~~~

**范围**　每个竞争方案都可有自己的坏情形。优劣按保底人数排。

### 3681

例证　[`miners`](../../PhilosophyLean/Assessment.lean#L230)

若已知在 A 就应堵 A，已知在 B 就应堵 B。位置未明应两边都不堵，堵 A、堵 B 都不成其为义务。

~~~text
ought(inA, a) ∧ ought(inB, b) ∧ ought(unknown, neither) ∧ ¬(ought(unknown, a) ∨ ought(unknown, b))
~~~

**范围**　数值模型比较最坏结果。第 289 页未指定这种排序方式。

### 3721

推论　[`old_ranking_exact`](../../PhilosophyLean/Assessment.lean#L2018)

在三案全可选且每项只要求自身时，通用义务定义与上述保底模型对每个方案给出的结果相同。

~~~text
∀(i : 𝔹 → Prop) (x : Move) . duty(mk(λ(x′ : Move) . ⊤, betterEq(i), Eq), x) ↔ ought(i, x)
~~~

**范围**　保底数相同的两案可以相互不劣，关系容许并列。第 289 页的偏序在此按预序实现。

### 3722

例证　[`miners_whole`](../../PhilosophyLean/Assessment.lean#L2023)

位置未明时可同时接受两个条件句、位置析取和两边都不堵的义务，仍不接受「应堵 A 或应堵 B」。

~~~text
accept(indicative(fact(λ(b′ : 𝔹) . b′ = true), moveDuty(a)), unknown) ∧ accept(indicative(fact(λ(b′ : 𝔹) . b′ = false), moveDuty(b)), unknown) ∧ accept(fact(λ(b′ : 𝔹) . b′ = true ∨ b′ = false), unknown) ∧ accept(moveDuty(neither), unknown) ∧ ¬accept(λ(i : 𝔹 → Prop) (w : 𝔹) . moveDuty(a, i, w) ∨ moveDuty(b, i, w), unknown)
~~~

**范围**　式 9 的符号对义务取外否定。积极要求两边都不堵用到了额外的数值排序。

## 下雨与该相信下雨

[§11.5.2，第 294–296 页，式 12–13、17](<https://www.johnmacfarlane.net/reltruth.pdf#page=310>)

> raining

下雨的事实和足以让人接受下雨的信息有别。将二者分别带入同一条相信规范，便能看出条件句成立与从事实直接推出该信什么各需要哪些条件。

### 3723

推论　[`ought_conditional`](../../PhilosophyLean/Assessment.lean#L2039)

设凡信息集全支持 p 就接受该相信 p，则「若 p 就该相信 p」逐点成立，各集上接受 p 也推出接受该相信 p。

~~~text
∀(W : 𝒰) (p : W → Prop) (oughtBelieve : Sentence(W)) . (∀(j : W → Prop) . allAt(j, p) ⟶ accept(oughtBelieve, j)) ⟶ (∀(i : W → Prop) . (∀(w : W) . indicative(fact(p), oughtBelieve, i, w)) ∧ (accept(fact(p), i) ⟶ accept(oughtBelieve, i)))
~~~

**范围**　把全支持接到相信义务是前提，对可选行动求最优本身还给不出这一步。

### 3724

反例　[`rain_not_duty`](../../PhilosophyLean/Assessment.lean#L2047)

实际下雨，无雨仍开放，把全支持规定为相信义务的充要条件。下雨与条件句在实际点都真，后件却不真。

~~~text
[p : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [oughtBelieve : Sentence(𝔹) ≔ λ(i : 𝔹 → Prop) (x : 𝔹) . allAt(i, p)] p(true) ∧ indicative(fact(p), oughtBelieve, unknown, true) ∧ ¬oughtBelieve(unknown, true)
~~~

**范围**　条件句在缩小后的信息上查后件。原集没有接受下雨，上一条的推论仍成立。

## 简等候化验结果

[§11.7，第 300–302 页，例 25–30、J2](<https://www.johnmacfarlane.net/reltruth.pdf#page=315>)

> printout

简还没读到约翰的报告，知道阴性会排除患病。若从眼下仍可能患病推出报告不会写阴性，就把读了阴性报告后的信息和眼下的信息混用了。

### 3725

反例　[`jane`](../../PhilosophyLean/Assessment.lean#L2056)

阴性和患病各自可能，接受「若为阴性就不可能患病」，仍不接受报告非阴性。

~~~text
[neg : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [sick : 𝔹 → Prop ≔ λ(b : 𝔹) . b = false] might(unknown, neg) ∧ might(unknown, sick) ∧ accept(indicative(fact(neg), impossibleAt(sick)), unknown) ∧ ¬accept(fact(λ(w : 𝔹) . ¬neg(w)), unknown)
~~~

**范围**　给定两个点，恰好一阴性一患病。这个最小表省去了阳性而健康等其他情形。

## 探听井下的动静

[§11.7，第 302–304 页，论证 E、F](<https://www.johnmacfarlane.net/reltruth.pdf#page=317>)

> jackhammer

按矿工所在推出他们带着风镐或喷灯，与依所在推出堵哪口井的义务，用到的后件不同。探明位置还可能使现在没法选的「救全体」进入可选范围。

### 3726

反例　[`E_fails`](../../PhilosophyLean/Assessment.lean#L2065)

在 A 仍可能，且接受若在 A 就应堵 A。按眼前信息，没有一处可能世界要求堵 A。

~~~text
might(unknown, λ(w : 𝔹) . w = true) ∧ accept(indicative(fact(λ(w : 𝔹) . w = true), moveDuty(a)), unknown) ∧ ¬might(unknown, moveDuty(a, unknown))
~~~

**范围**　论证 E 的 A 支已足以反驳合取结论。外层可能性沿用原信息。

### 3727

推论　[`F_valid`](../../PhilosophyLean/Assessment.lean#L2074)

位置和工具都只随世界变。位置可能且接受若在该处便有工具，则有工具也可能。

~~~text
∀(W : 𝒰) (i, p, q : W → Prop) . might(i, p) ⟶ accept(indicative(fact(p), fact(q)), i) ⟶ might(i, q)
~~~

**范围**　位置的见证在交集内仍是见证。对两井各用一次就得 F4。

### 3728

例证　[`changing_capacity`](../../PhilosophyLean/Assessment.lean#L2080)

固定救全体优于救九人，先只能选后者，再可选两者，救全体的义务由无变有。

~~~text
[d : Prop → Deliberation(𝔹) ≔ λ(informed : Prop) . mk(λ(b : 𝔹) . b = false ∨ informed, λ(x, y : 𝔹) . y = true ⟶ x = true, Eq)] ¬duty(d(⊥), true) ∧ duty(d(⊤), true)
~~~

**范围**　只变可选项。调查本身应否进行还要看时间等条件。

## 预先知道会收回的话

[§12.1，第 306–310 页，尤见第 307 页和 II(a)、II(b)](<https://www.johnmacfarlane.net/reltruth.pdf#page=323>)

> Reflection-Belief II(a)

孕初把两种结果都说成可能，知道后来会排除其一。反思原则若问将来是否有理由认为原来就违反了相信规范，须回到当时的自评位置。

### 3729

例证　[`foreseen_retraction`](../../PhilosophyLean/Assessment.lean#L2097)

「两种结果都可能」在原处自评成立，后来无论得知哪一种结果，仍在案的断言都满足撤回条件。

~~~text
[both : Claim(𝔹 → Prop) ≔ λ(x, i : 𝔹 → Prop) . might(i, λ(b : 𝔹) . b = true) ∧ might(i, λ(b : 𝔹) . b = false)] both(unknown, unknown) ∧ (∀(outcome : 𝔹) . Required(both, ⊤, unknown, λ(w : 𝔹) . w = outcome))
~~~

**范围**　模拟了两种求值位置。第 309 页两条原则还含对日后将有何理由的预期，模型没给出心理或理性判断。

## 更新知识记录时留存的信息

[§12.2，第 311–316 页，另见 §8.3，第 188–189 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=327>)

> Score per round

为当前行动查找可靠消息来源时，作者比较存入原标准与只照当前标准维护名单的开销。以下固定相关备选项模型，计算日后重新判断所需的区分。这涉及重查根据的条件。

### 3730

概念与条件　[`gaps_suffice`](../../PhilosophyLean/Assessment.lean#L2112)

知道 p 当且仅当 p 实际为真、相信 p，且当前相关的世界中没有尚未排除的反例。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) (b : Prop) (r, s : W → Prop) . knows(p, w, b, r, s) ↔ p(w) ∧ b ∧ ¬might(s, gaps(p, r))
~~~

**范围**　待查反例同时满足非 p 与未被排除。若失去实际或信念资料，这张表就只解决了一部分。

### 3737

例证　[`old_verdict_loses_information`](../../PhilosophyLean/Assessment.lean#L265)

对同一真信念，两种排除能力在宽标准都够用，标准上调后只有一种够用。

~~~text
∃(low, high, r, s : 𝔹 → Prop) . (∀(x : 𝔹) . low(x) ⟶ high(x)) ∧ knows(λ(w : 𝔹) . w = true, true, ⊤, r, low) ∧ knows(λ(w : 𝔹) . w = true, true, ⊤, s, low) ∧ knows(λ(w : 𝔹) . w = true, true, ⊤, r, high) ∧ ¬knows(λ(w : 𝔹) . w = true, true, ⊤, s, high)
~~~

**范围**　宽标准只看真点，严标准再看一个反例。

### 3682

反例　[`no_binary_reassessment`](../../PhilosophyLean/Assessment.lean#L284)

有一对由宽到严的标准，任何只收一个旧判断真值的函数都不能为每种排除能力算对新判断。

~~~text
∃(low, high : 𝔹 → Prop) . (∀(x : 𝔹) . low(x) ⟶ high(x)) ∧ ¬(∃(f : 𝔹 → 𝔹) . ∀(r : 𝔹 → Prop) (input : 𝔹) . (input = true ↔ knows(λ(w : 𝔹) . w = true, true, ⊤, r, low)) ⟶ (f(input) = true ↔ knows(λ(w : 𝔹) . w = true, true, ⊤, r, high)))
~~~

**范围**　两个旧输入完全相同。若还能重查原证据，函数的输入便增多了。

### 3683

推论　[`exact_summary`](../../PhilosophyLean/Assessment.lean#L2121)

固定真信念，两份记录对所有标准给出同一知识判断，当且仅当它们尚未排除的反例逐个相同。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) . p(w) ⟶ (∀(r, r' : W → Prop) . (∀(s : W → Prop) . knows(p, w, ⊤, r, s) ↔ knows(p, w, ⊤, r', s)) ↔ (∀(x : W) . gaps(p, r, x) ↔ gaps(p, r', x)))
~~~

**范围**　每个世界都可单独列成一种标准，借此逐项查异。实际可用的标准若少，记录可以合并得更多。

### 3731

推论　[`transfer_exact`](../../PhilosophyLean/Assessment.lean#L2138)

固定真信念，无论排除能力怎样，从第一标准下知道总能推出第二标准下知道，当且仅当第二标准所含的反例都在第一标准中。

~~~text
∀(W : 𝒰) (p : W → Prop) (w : W) . p(w) ⟶ (∀(s, t : W → Prop) . (∀(r : W → Prop) . knows(p, w, ⊤, r, s) ⟶ knows(p, w, ⊤, r, t)) ↔ (∀(v : W) . t(v) ⟶ ¬p(v) ⟶ s(v)))
~~~

**范围**　必要性取恰能排除第一集合的能力。第 314 页的包含关系在这里只需检查反例部分。

### 3732

反例　[`lost_on_deletion`](../../PhilosophyLean/Assessment.lean#L2147)

严标准删掉两条记录后，单凭保留结果无法在标准放宽时还原谁能上榜。

~~~text
[p : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [weak : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [strong : 𝔹 → Prop ≔ λ(x : 𝔹) . ⊤] [kept : Prop → Prop ≔ λ(b : Prop) . knows(p, true, b, λ(x : 𝔹) . ⊥, strong)] [recovered : Prop → Prop ≔ λ(b : Prop) . knows(p, true, b, λ(x : 𝔹) . ⊥, weak)] ¬(∃(f : Prop → Prop) . ∀(b : Prop) . f(kept(b)) ↔ recovered(b))
~~~

**范围**　事实与排除能力相同，仅信与不信有别。在严处都不通过，在宽处只有相信者通过。

## 知识归属的两段假想历史

[§§12.3.1–2，第 317–319 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=331>)

> upward path

一则故事从沿用原标准回看旧话讲起，逐步免去这笔负担。另一则从固定标准讲起，生活环境改变后开始按眼前需要调整标准。作者把两者当作可能的说明。

### 3733

例证　[`origin_not_determined`](../../PhilosophyLean/Assessment.lean#L2163)

两张不同起表可以分别与目标表共享当下自评，或共享固定评估时新旧说法一同取值这个性质。

~~~text
[likes : 𝔹 → Prop ≔ λ(b : 𝔹) . b = true] [contextual : Claim(𝔹) ≔ personal(likes)] [fixed : Claim(𝔹) ≔ λ(x, x′ : 𝔹) . ⊤] [target : Claim(𝔹) ≔ assessed(likes)] contextual ≠ fixed ∧ (∀(u : 𝔹) . contextual(u, u) ↔ target(u, u)) ∧ (∀(u, v, a : 𝔹) . (fixed(u, a) ↔ fixed(v, a)) ∧ (target(u, a) ↔ target(v, a)))
~~~

**范围**　借两点真值表写出故事中保留下来的关系。哪些习惯曾实际流行要靠历史材料。
