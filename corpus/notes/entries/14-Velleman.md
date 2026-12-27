# 维勒曼　逐条核读

[著述与体系](../../systems/Velleman.md) · [总目](../README.md) · [数据](../readings/14-Velleman.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 地方风习的约束力与道德题材

[2015 年增订第二版，第一章第 1–3 页、注 2，参第五章第 76–77 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=14>)

> subject matter

维勒曼要说明多种道德何以可能各在当地有效。他暂把因近居而不得不经常交往的人们称为共同体。地方道德要约束不怕制裁、不想合群的成员。各地的道德还要有相认的题材，尽管他们对一项具体选择未必谈得上赞成或反对。

### 3951

推论　[`extrinsic_motives_insufficient`](../../PhilosophyLean/RelativityBooks.lean#L870)

若要求约束全体成员，而成员中有既不怕制裁也不求合群者，「受约束的成员总有这两种动机之一」便不成立。

~~~text
∀(Person : 𝒰) (member, fear, fit, binds : Person → Prop) . (∃(p : Person) . member(p) ∧ ¬fear(p) ∧ ¬fit(p)) ⟶ (∀(p : Person) . member(p) ⟶ binds(p)) ⟶ ¬(∀(p : Person) . member(p) ⟶ binds(p) ⟶ fear(p) ∨ fit(p))
~~~

**范围**　这位成员的存在以及要求确实约束他，都是前提。

### 3952

推论　[`unimagined_option`](../../PhilosophyLean/RelativityBooks.lean#L27)

设对一项选择已有意见和有根据形成意见，都要求能想到它涉及的每种做法。若选择 q 涉及做法 a，而 a 从未想到，则对 q 既没有意见，也没有形成意见的根据。

~~~text
∀(A, Q : 𝒰) (issue : Q → A → Prop) (grasp : A → Prop) (opinion, grounds : Q → Prop) . presupposes(issue, grasp, opinion) ⟶ presupposes(issue, grasp, grounds) ⟶ ∀(q : Q) (a : A) . issue(q, a) ⟶ ¬grasp(a) ⟶ ¬opinion(q) ∧ ¬grounds(q)
~~~

**范围**　把第 2 页说的限制列作两项前提。这里的「想到」指已有这种行动概念。

### 3953

推论　[`shared_theme_without_clash`](../../PhilosophyLean/RelativityBooks.lean#L882)

设对一项选择已有意见和有根据形成意见，都要求能想到所涉的每种做法。q 与 r 属同一题材，对 r 已有意见，q 却涉及未曾想到的 a。于是同题材中有已有意见的事项，q 与 r 相异，对 q 既没有意见，也没有形成意见的根据。

~~~text
∀(A, Q, T : 𝒰) (issue : Q → A → Prop) (grasp : A → Prop) (opinion, grounds : Q → Prop) (topic : Q → T) . presupposes(issue, grasp, opinion) ⟶ presupposes(issue, grasp, grounds) ⟶ ∀(q, r : Q) (a : A) . topic(q) = topic(r) ⟶ opinion(r) ⟶ issue(q, a) ⟶ ¬grasp(a) ⟶ (∃(x : Q) . opinion(x) ∧ topic(x) = topic(q)) ∧ q ≠ r ∧ ¬opinion(q) ∧ ¬grounds(q)
~~~

**范围**　共同题材是前提。第五章另须说明怎样的共同题材有道德意义。

## 海盗游戏里的一刀

[第二章第 7–9 页、注 3](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=22>)

> fatal wound

孩子扮海盗，动手比划了一刀，回放动作仍可争论是擦伤还是致死。在书中所取的虚拟游戏里，按键先使化身动作，再依那里的规则发生后果。

### 3954

推论　[`woundNeedsSettlement`](../../PhilosophyLean/RelativityBooks.lean#L898)

若伤势确定须有约定或相应表演，而孩子曾比划了一刀，既未约定伤势也未作相应表演，就有比划了一刀而伤势未定的场合，故不能由每一次比划都推出伤势已定。

~~~text
∀(S : 𝒰) (blow, settled, stipulated, enacted : S → Prop) . (∀(s : S) . settled(s) ⟶ stipulated(s) ∨ enacted(s)) ⟶ (∃(s : S) . blow(s) ∧ ¬stipulated(s) ∧ ¬enacted(s)) ⟶ (∃(s : S) . blow(s) ∧ ¬settled(s)) ∧ ¬(∀(s : S) . blow(s) ⟶ settled(s))
~~~

**范围**　enacted 指接着装死之类足以交代伤势的表演。第 7 页注 3 取儿童自发游戏，容许别的游戏另有规矩。

## 交谈中显出的理解

[第二章第 17–20 页、注 13–17](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=33>)

> spam-bot

动画师说荧幕上那只狗朝镜头哼了一声，像是活过来了。维勒曼把这声哼读成有意让观众听出的轻蔑。接着转到即时通信，来信显出对方把上句话听成了什么。我作答时既照顾到他的理解，也显出自己怎样读了他的来信。

### 3955

推论　[`intelligibleSpam`](../../PhilosophyLean/RelativityBooks.lean#L46)

若显出参与相互理解的消息也显出发信者自觉在参与，又有一条可懂的消息没有显出这种自觉，就有可懂的消息没有显出参与相互理解。可懂本身不保证显示这种参与。

~~~text
∀(M : 𝒰) (intelligible, showsAwareness, inExchange : M → Prop) . (∀(m : M) . inExchange(m) ⟶ showsAwareness(m)) ⟶ (∃(m : M) . intelligible(m) ∧ ¬showsAwareness(m)) ⟶ (∃(m : M) . intelligible(m) ∧ ¬inExchange(m)) ∧ ¬(∀(m : M) . intelligible(m) ⟶ inExchange(m))
~~~

**范围**　维勒曼举垃圾消息。这里考察通讯中显出的迹象，暂不推论发信者实际上怎样想。

### 3956

推论　[`deliberationOnScreen`](../../PhilosophyLean/RelativityBooks.lean#L911)

若有一幕显出盘算而还不显得真在想，又有一幕显得真在想且像是觉察到自己的状态，则显出盘算尚不足以使角色显得真在想。可取相异的两幕，一幕显出盘算，另一幕显得真在想且有这份自觉。

~~~text
∀(S : 𝒰) (showsDeliberation, seemsToThink, seemsAware : S → Prop) . (∃(s : S) . showsDeliberation(s) ∧ ¬seemsToThink(s)) ⟶ (∃(s : S) . seemsToThink(s) ∧ seemsAware(s)) ⟶ ¬(∀(s : S) . showsDeliberation(s) ⟶ seemsToThink(s)) ∧ (∃(x, y : S) . x ≠ y ∧ showsDeliberation(x) ∧ seemsToThink(y) ∧ seemsAware(y))
~~~

**范围**　两幕都见于维勒曼转引的动画师回忆。「真在想」指观感。把狗朝镜头哼一声解作自觉的表现，是维勒曼的解释。

### 3957

推论　[`adaptingWhatIsSaid`](../../PhilosophyLean/RelativityBooks.lean#L4924)

设在相互迁就的交谈中，乙的来信 b 显出他把甲的前信 a 读作 r，甲答 b 的信 c 便照顾到 r，也显出甲怎样读 b。若 b 显出某种读法而甲作了这种回复，则 c 显出甲怎样读 b，也有一种 b 所显出的对 a 的读法为 c 所照顾。

~~~text
∀(M, R : 𝒰) (indicates : M → M → R → Prop) (answers : M → M → Prop) (adjusts : M → R → Prop) (showsReading : M → M → Prop) . (∀(a, b, c : M) (r : R) . indicates(b,a,r) ⟶ answers(c,b) ⟶ adjusts(c,r) ∧ showsReading(c,b)) ⟶ (∀(a, b, c : M) . (∃(r : R) . indicates(b,a,r)) ⟶ answers(c,b) ⟶ showsReading(c,b) ∧ (∃(r : R) . indicates(b,a,r) ∧ adjusts(c,r)))
~~~

**范围**　取书中所述调整成功的一轮。最后一封信有两处关联，各有所指。读法可有多种，公式未要求对方能由一条回信复原全部经过。

## 玩家说自己在游戏里做了什么

[第二章第 5–15 页，参第 7 页注 3、第 8 页注 5](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=27>)

> one’s entire body

学生下课后操纵化身走近教授的化身，事后说的是自己走上前去。转身去看、打字、用球拍击球几段分别说明动作对界面的依赖、细部动作怎样退出明确的意向、身体的协调范围怎样延伸。维勒曼说化身可代行整个身体的职能。

### 3959

推论　[`lookingAroundCorner`](../../PhilosophyLean/RelativityBooks.lean#L4883)

若看见拐角那边须有化身转身去看的动作，化身这样转又须玩家给出能促成该动作的输入，则凡玩家得以看见的这类场合，都有一次转身和玩家促成它的输入。

~~~text
∀(S, I, M : 𝒰) (sees : S → Prop) (turns : S → M → Prop) (supplies : S → I → Prop) (moves : I → M → Prop) . (∀(s : S) . sees(s) ⟶ (∃(m : M) . turns(s,m))) ⟶ (∀(s : S) (m : M) . turns(s,m) ⟶ (∃(i : I) . supplies(s,i) ∧ moves(i,m))) ⟶ (∀(s : S) . sees(s) ⟶ (∃(m : M) (i : I) . turns(s,m) ∧ supplies(s,i) ∧ moves(i,m)))
~~~

**范围**　依第 7 页注 3 所限的游戏取例。第 8 页注 5 说视点有时稍在化身的后上方。这里无需把视点固定在化身眼睛的位置。

### 3960

推论　[`skilledManipulation`](../../PhilosophyLean/RelativityBooks.lean#L4896)

设熟练运用化身时意在游戏中有所作为，仍要用到手上的动作，这些细部动作已不逐项列入明确意向。只要有这种熟练操作，就有一次行动是有意做的，所用的某个手上动作却不曾明确打算。并非凡有意为之的行动都要逐项打算用到的动作。

~~~text
∀(A, K : 𝒰) (skilled, intendsAct : A → Prop) (uses, explicitlyIntends : A → K → Prop) . (∀(a : A) . skilled(a) ⟶ intendsAct(a) ∧ (∃(k : K) . uses(a,k))) ⟶ (∀(a : A) (k : K) . skilled(a) ⟶ uses(a,k) ⟶ ¬explicitlyIntends(a,k)) ⟶ (∃(a : A) . skilled(a)) ⟶ (∃(a : A) (k : K) . intendsAct(a) ∧ uses(a,k) ∧ ¬explicitlyIntends(a,k)) ∧ ¬(∀(a : A) (k : K) . intendsAct(a) ⟶ uses(a,k) ⟶ explicitlyIntends(a,k))
~~~

**范围**　K 仅取打字时各指的移动这类细部。第 12 页注 8 在这里保留 intention 作为规划和瞄准的两种用法。

### 3961

推论　[`firstPersonReference`](../../PhilosophyLean/RelativityBooks.lean#L4911)

设此类指着说「那就是我」的话，按具身的读法为真，恰当所指是说话者自己的身体。若 b 是 p 的身体，p 以这句话指向 b，这句话依此读法为真。

~~~text
∀(P, B, U : 𝒰) (speaker : U → P) (pointsTo : U → B) (bodyOf : P → B → Prop) (saysMe, trueOfBody : U → Prop) . (∀(u : U) . saysMe(u) ⟶ (trueOfBody(u) ↔ bodyOf(speaker(u),pointsTo(u)))) ⟶ (∀(p : P) (b : B) (u : U) . bodyOf(p,b) ⟶ speaker(u) = p ⟶ pointsTo(u) = b ⟶ saysMe(u) ⟶ trueOfBody(u))
~~~

**范围**　第 14 页末地铁里的乘客在说自己的手肘。第 15 页把化身处的说法解释为「那是我的虚构身体」。公式取后一用法，发话者与所指的身体分别记下。

## 化身的性情和玩家的自我构想

[第二章第 11–15、19–21 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=34>)

> nebbish

玩家带着自己的信念和欲望，通过化身行动，又会为交往而让举止同外表相称。维勒曼从乐手逐渐习惯了西装，连想法和感受也跟着变了，推到玩家也会养成相应的性情。玩家自述在《第二人生》里害羞，维勒曼以此印证他的推断，继而说明同一心灵对自身的不同构想。

### 4087

推论　[`actingWithAvatar`](../../PhilosophyLean/RelativityBooks.lean#L6387) · [C51](../../READINGS.md#c51)

若在所取的每次化身行动中，都有一项由玩家自己的信念和欲望促成的意向直接支配它，而这样的支配足以使动作具有身体行动中有关施事的特征，则所取的每次化身行动都具有这一特征。

~~~text
∀(I, A : 𝒰) (ownMotive : I → Prop) (directs : I → A → Prop) (withAvatar, bodilyAgency : A → Prop) . (∀(a : A) . withAvatar(a) ⟶ (∃(i : I) . ownMotive(i) ∧ directs(i,a))) ⟶ (∀(i : I) (a : A) . ownMotive(i) ⟶ directs(i,a) ⟶ bodilyAgency(a)) ⟶ (∀(a : A) . withAvatar(a) ⟶ bodilyAgency(a))
~~~

**范围**　这里取长时间使用同一化身、已经熟练的玩家。两处都指同一项意向。第二项前提采用第 14 页对身体行动的分析。

### 3958

推论　[`growingIntoTheSuit`](../../PhilosophyLean/RelativityBooks.lean#L6400) · [C52](../../READINGS.md#c52)

若有一种性情与化身的外表相称，且已在举止中表现出来，若据此可以预期玩家会养成相应性情，进而可以预期它会引导后来的行动，就有这样一种性情，与外表相称，见于举止，两项预期也都关乎它。

~~~text
∀(T : 𝒰) (fits, enacted, expectAcquisition, expectToGuide : T → Prop) . (∃(t : T) . fits(t) ∧ enacted(t)) ⟶ (∀(t : T) . fits(t) ⟶ enacted(t) ⟶ expectAcquisition(t)) ⟶ (∀(t : T) . expectAcquisition(t) ⟶ expectToGuide(t)) ⟶ (∃(t : T) . fits(t) ∧ enacted(t) ∧ expectAcquisition(t) ∧ expectToGuide(t))
~~~

**范围**　第 21 页从乐手穿上西装说到玩家，原文用 should。第二项前提写入这个类比所许可的预期。后文玩家说自己害羞，维勒曼用这句话印证推断。这里没有把所有玩家都已养成相应性情写进结论。

### 4088

推论　[`selvesOfOneMind`](../../PhilosophyLean/RelativityBooks.lean#L6413) · [C53](../../READINGS.md#c53)

若 x 与 y 是不同的生灵，同属一个心灵，这心灵对每一位都有以其为对象的自我构想，而每项构想都指向特定的一位，则有同一心灵持有相异的两项构想，分别关于 x 与 y。

~~~text
∀(M, C, V : 𝒰) (mind : C → M) (ofCreature : V → C) (holds : M → V → Prop) (x, y : C) . x ≠ y ⟶ mind(x) = mind(y) ⟶ (∀(z : C) . z = x ∨ z = y ⟶ (∃(v : V) . holds(mind(z),v) ∧ ofCreature(v) = z)) ⟶ (∃(m : M) (v, w : V) . holds(m,v) ∧ holds(m,w) ∧ ofCreature(v) = x ∧ ofCreature(w) = y ∧ v ≠ w)
~~~

**范围**　x、y 在第 21 页分别指虚拟身体与真实心灵结合的生灵、生活在现实中的人。ofCreature 把每项构想的对象记为一个。两项构想即使所述性情相同，也能依对象区分。

## 角色说明留下的余地

[第三章第一节第 23–27、32–33 页，注 1、20–21](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=36>)

> throwing dice

维勒曼依保罗的转述，把一件以掷骰结案的纠纷放在争执双方还要一起生活的处境里。后文提到用角色与场面交代举动的习惯。由少谈内心到判定实际按什么承诺行事，还有证据上的距离。

### 3962

反例　[`roleRecordAmbiguity`](../../PhilosophyLean/RelativityBooks.lean#L1231)

可有两种计划都要求合乎角色，只有其一还要求提出普遍法则。只记可接受表现是否合乎角色，记录完全相同，却有一种表现前一计划接受而后一计划不收。

~~~text
∃(p, q : Performance → Prop) . aimsAt(p, role) ∧ aimsAt(q, role) ∧ ¬aimsAt(p, autonomy) ∧ aimsAt(q, autonomy) ∧ (∀(b : 𝔹) . roleRecord(p, b) ↔ roleRecord(q, b)) ∧ (∃(x : Performance) . p(x) ∧ ¬q(x))
~~~

**范围**　这两种计划是检验推论的构造。案例经转引，计划也未由当事人的说法直接证实。

## 从所在地到第一人称的指引

[第三章第一节第 28–30 页，特别是第 29 页注 18](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=42>)

> indexical terms

情形有异，一条规范也能给出不同判定。维勒曼进一步考察完全相同的事实能否给不同视角下的行动者不同理由。B 在 A 以北的例子先说明，事实要指引当下行动，还得同自己的位置联系起来。

### 3963

概念与条件　[`situationalFit`](../../PhilosophyLean/RelativityBooks.lean#L1255)

有一条只看给定事实就能重现全部许可判断的规则，当且仅当凡事实相同的两例所得许可判断也相同。

~~~text
∀(Case, Facts : 𝒰) (facts : Case → Facts) (permit : Case → Prop) . (∃(norm : Facts → Prop) . ∀(c : Case) . permit(c) ↔ norm(facts(c))) ↔ (∀(i, j : Case) . facts(i) = facts(j) ⟶ (permit(i) ↔ permit(j)))
~~~

**范围**　把曾获许可的情形收拢即可构造规则。与记录相合没有说明何者在根据上居先。

### 3964

例证　[`locationLeavesOrientation`](../../PhilosophyLean/RelativityBooks.lean#L1271)

有两种情形所在之点相同，却找不到一个转向指令对该点的两种情形都适用。

~~~text
∃(here : 𝔹 → 𝟙) (turn : 𝔹 → 𝔹) . (∀(i, j : 𝔹) . here(i) = here(j)) ∧ ¬(∃(d : 𝔹) . ∀(i : 𝔹) . here(i) = ⋆ ⟶ turn(i) = d)
~~~

**范围**　依注 18，知道这里是 A，还要知道北在前后左右哪边。身体朝向在模型里只留两种。

## 能据以行动的考虑

[第三章第一节第 31 页，参第五章第 91 页注 15](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=44>)

> clear our throats

清嗓时主动咳一声和喉头发痒引起的咳嗽引出三项要求。其中一项要求，给某人行动的理由须可能成为他据以行动的理由。本条只试这一可能性约束。

### 3965

概念与条件　[`unique_reason_extension`](../../PhilosophyLean/RelativityBooks.lean#L4946)

让实际作为根据的考虑必须计入理由，所有理由又都须能在许可情形下成为根据。若每个情形都许可自身，所有合此两限的理由表逐项相同，当且仅当每个可充根据者当前已充根据。

~~~text
∀(C, W : 𝒰) (possible : W → W → Prop) (basis : W → C → Prop) . (∀(w : W) . possible(w, w)) ⟶ ((∀(p, q : W → C → Prop) . withinBounds(possible, basis, p) ⟶ withinBounds(possible, basis, q) ⟶ (∀(w : W) (c : C) . p(w, c) ↔ q(w, c))) ↔ (∀(w, v : W) (c : C) . possible(w, v) ⟶ basis(v, c) ⟶ basis(w, c)))
~~~

**范围**　下限是重构所添。唯一性来自上下限重合，还没有分析「因其为理由而致行为」的因果条件。

## 行动所依的提议和制止行为的动机

[第三章第一节第 31–32 页，注 20，参第 41 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=45>)

> self-consistent proposal

按维勒曼在本节采用的康德读法，欲望要能作为足够理由向一切理性行动者提出。试验把不合格时出于敬重而停止、因外部约束而停止写成两条途径，并给反射另留一个触发动作的入口。

### 3966

概念与条件　[`sensitive_to_eligibility`](../../PhilosophyLean/RelativityBooks.lean#L4994)

只改提议是否合格能改变动作，恰须欲望在场，敬重或外部约束至少有一项，且没有反射触发。

~~~text
∀(d, r, e, f : 𝔹) . movement(d, true, r, e, f) ≠ movement(d, false, r, e, f) ↔ d = true ∧ (r = true ∨ e = true) ∧ f = false
~~~

**范围**　两种制止因素挡住的是同一类提议。从这种敏感性分辨不出哪一种在起作用。

### 3967

例证　[`matching_inhibition`](../../PhilosophyLean/RelativityBooks.lean#L5006)

单有敬重与单有外部约束在各种输入下动作相同。有欲望、提议不合格且无反射时，单有敬重与两者俱无所得不同。有欲望又有反射则总有动作。

~~~text
(∀(d, q, f : 𝔹) . movement(d, q, true, false, f) = movement(d, q, false, true, f)) ∧ movement(true, false, true, false, false) ≠ movement(true, false, false, false, false) ∧ (∀(q, r, e : 𝔹) . movement(true, q, r, e, true) = true)
~~~

**范围**　可以把这些动因逐个撤去是试算约定。撤去后是否仍是同一种行动者须看行动理论。

### 3968

概念与条件　[`sensitive_to_respect`](../../PhilosophyLean/RelativityBooks.lean#L4999)

只改是否敬重能改变动作，恰须有欲望，提议不合格，无外部约束，也无反射。

~~~text
∀(d, q, e, f : 𝔹) . movement(d, q, true, e, f) ≠ movement(d, q, false, e, f) ↔ d = true ∧ q = false ∧ e = false ∧ f = false
~~~

**范围**　据此读的是动作差异出现的条件。动作相同仍容得下不同动因。

## 为达目的而承认的手段

[第三章第一节第 34–35 页与第 29 页注 18](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=47>)

> going north

维勒曼把从这里去 B 所需的方向引入行动分析。承诺以某种方式成为行动者，会把通向这一目标的要求带入自己的打算。模型以计划承认的成功路径表述这种约束。

### 3969

概念与条件　[`necessary_means`](../../PhilosophyLean/RelativityBooks.lean#L5022)

所有允许且以某事为目标的计划都要求某手段，当且仅当这些计划各自纳入的每一条成功路径都经过该手段。

~~~text
∀(X : 𝒰) (allowed : (X → Prop) → Prop) (target, means : X → Prop) . (∀(p : X → Prop) . allowed(p) ⟶ aims(p, target) ⟶ aims(p, means)) ↔ (∀(x : X) . usedBy(allowed, target, x) ⟶ means(x))
~~~

**范围**　以目标为准的计划至少有一条成功路径。没有哪项计划接纳的路径不在右边检查之列。

### 3970

推论　[`one_path_plans`](../../PhilosophyLean/RelativityBooks.lean#L5032)

若每条达成目标的路径都可单独成为获准计划，全部目标计划要求这手段，便等价于每次达成目标都须有它。

~~~text
∀(X : 𝒰) (allowed : (X → Prop) → Prop) (target, means : X → Prop) . (∀(x : X) . target(x) ⟶ allowed(λ(y : X) . y = x)) ⟶ ((∀(p : X → Prop) . allowed(p) ⟶ aims(p, target) ⟶ aims(p, means)) ↔ (∀(x : X) . target(x) ⟶ means(x)))
~~~

**范围**　单条路径能成计划确保无遗漏。两条都未把手段的必要性直接算成道德义务。

## 承诺做自己的事时所取的行动者形象

[第三章第一节第 33–36 页，参第二节第 42–43、47–49 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=46>)

> commitment to agency

从「总要在某种理解下把行为作为自己的行动来做」不能省去具体所取的理解。维勒曼先论自律与角色，又谈适度与礼仪。下面给这四项分别设标准，允许一次表现同时合乎多项。

### 3971

反例　[`unspecified_end`](../../PhilosophyLean/RelativityBooks.lean#L5046)

可有一种表现既尽角色又合自律，也有一个计划只要求二者得一，逐项看却没有哪项是这计划必求的。

~~~text
[goal : Performance → Prop ≔ λ(x : Performance) . meets(role, x) ∨ meets(autonomy, x)] (∃(x : Performance) . meets(role, x) ∧ meets(autonomy, x)) ∧ (∃(p : Performance → Prop) . aims(p, goal) ∧ ¬aimsAt(p, role) ∧ ¬aimsAt(p, autonomy))
~~~

**范围**　把两项的析取写成目标，尚未落实各自依哪一理解行动。

### 4089

辅助引理　[`standard_in_plan`](../../PhilosophyLean/RelativityBooks.lean#L96)

把合乎甲的全部表现恰当作一个计划的成功项，该计划要求乙，恰当合甲者全合乙。

~~~text
∀(s, t : Standard) . aimsAt(idealPlan(s), t) ↔ (∀(x : Performance) . meets(s, x) ⟶ meets(t, x))
~~~

**范围**　这里每一标准都有达标例，故右边不会因没有合甲者而空真。

### 3972

例证　[`shared_aim_distinct_specs`](../../PhilosophyLean/RelativityBooks.lean#L106)

四套理想计划各要求某标准，无一标准为各计划共同要求，却有表现四项全合。角色计划不必求自律，礼仪计划也不必求适度。

~~~text
(∀(s : Standard) . ∃(t : Standard) . aimsAt(idealPlan(s), t)) ∧ ¬(∃(t : Standard) . ∀(s : Standard) . aimsAt(idealPlan(s), t)) ∧ (∃(x : Performance) . ∀(s : Standard) . meets(s, x)) ∧ ¬aimsAt(idealPlan(role), autonomy) ∧ ¬aimsAt(idealPlan(ceremony), mean)
~~~

**范围**　量词遍及四套计划。没有给民族或其成员分类。

### 3973

概念与条件　[`enactedTest`](../../PhilosophyLean/RelativityBooks.lean#L1289)

有做法既达标又受指定动机驱动，另有做法达标却没有该动机，当且仅当附加这一动机的计划仍以该标准为目标，且排除了至少一项原先的成功。

~~~text
∀(s : Standard) (motivates : Performance → Prop) . aimsAt(enacted(s, motivates), s) ∧ (∃(x : Performance) . idealPlan(s, x) ∧ ¬enacted(s, motivates, x)) ↔ (∃(x : Performance) . meets(s, x) ∧ motivates(x)) ∧ (∃(y : Performance) . meets(s, y) ∧ ¬motivates(y))
~~~

**范围**　动机关系另外给出。加上的限制须有一次真的把某项排除。

## 受损者和服务员对所任角色的担当

[第三章第一节第 35–36 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=49>)

> Sartre’s famous waiter

受损者角色能规定该怎样做，还包括部分出于对这个角色的承诺来做。维勒曼据此重读萨特的服务员。回指角色本身时，角色里另有具体的举止要求。

### 3974

推论　[`same_role`](../../PhilosophyLean/RelativityBooks.lean#L5071)

若动机所指总回到原角色，那么任意有限层展开都满足，恰好是举动达标且有对这一角色的担当在起作用。

~~~text
∀(X, R : 𝒰) (b : RoleBook(R, X)) (r : R) . target(b, r) = r ⟶ (∀(x : X) . (∀(n : ℕ) . unfoldRole(b, x, n, r)) ↔ deed(b, r, x) ∧ movedBy(b, x, r))
~~~

**范围**　每一层说的都是当下这一项举动。没有先行扮演成功的要求。

### 3975

例证　[`waiter_cases`](../../PhilosophyLean/RelativityBooks.lean#L5093)

一个自己回指自己的服务员角色可以有两例都尽职，一例此前未在职却满足每层要求，另一例原已在职却未满足全部要求。

~~~text
∃(onDuty, already : 𝔹 → Prop) (b : RoleBook(𝟙, 𝔹)) . (∀(x : 𝔹) . deed(b, ⋆, x) ↔ onDuty(x)) ∧ target(b, ⋆) = ⋆ ∧ (∃(x : 𝔹) . onDuty(x) ∧ ¬already(x) ∧ (∀(n : ℕ) . unfoldRole(b, x, n, ⋆))) ∧ (∃(x : 𝔹) . onDuty(x) ∧ already(x) ∧ ¬(∀(n : ℕ) . unfoldRole(b, x, n, ⋆)))
~~~

**范围**　把「原已是」暂取为已在职。这项重构只辨认有无先前身份与当下担当。

### 3976

概念与条件　[`enacted_by_reference`](../../PhilosophyLean/RelativityBooks.lean#L5085)

取四项标准各自回指，以给定动机关系解释担当，所有展开层都合格，等价于符合标准且是出于对它的承诺。

~~~text
∀(m : Performance → Standard → Prop) (s : Standard) (x : Performance) . (∀(n : ℕ) . unfoldRole(mk(meets, id, m), x, n, s)) ↔ enacted(s, λ(y : Performance) . m(y, s), x)
~~~

**范围**　角色展开能恢复前面那两项约束。承诺如何产生仍未进入构造。

## 登机时的叮嘱与抵达后的交谈

[第三章第二节第 37–40 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=52>)

> board the plane

朋友在 Podunk 叮嘱到 Quintopino 就说西班牙语，当地人开口请你在这里说西班牙语。维勒曼用这两句辨认要求的辖域。在外地同样能说准那里的语言，是否在外地也受一条关于那里的要求约束，就是两种读法的分歧。

### 4094

例证　[`fact_stable_requirement_local`](../../PhilosophyLean/RelativityBooks.lean#L1720)

Quintopino 的语言是西班牙语。关于在该地说这种语言的要求在那里生效，在 Podunk 不生效。

~~~text
linguisticFact(quintopino, spanish) ∧ inForceAt(quintopino, quintopino, spanish) ∧ ¬inForceAt(podunk, quintopino, spanish)
~~~

**范围**　模型把说话地点同要求所针对的地点相同写进生效条件，采用了地方性读法。

### 3977

反例　[`no_universal_background`](../../PhilosophyLean/RelativityBooks.lean#L1731)

在这个模型中，某地的语言事实为真，并不总使针对该地的语言要求在任一发话地都生效。

~~~text
¬(∀(utterance, target : Place) (language : Language) . linguisticFact(target, language) ⟶ inForceAt(utterance, target, language))
~~~

**范围**　反例是人在 Podunk 谈抵达后的要求。这里未从两地的用语习惯推出规范生效的范围。

### 4095

例证　[`named_truth_without_self_location`](../../PhilosophyLean/RelativityBooks.lean#L1762)

有关 Quintopino 的语言报告为真，若两处都还可能是听者当下位置，固定改说西班牙语就不能保证处处用对当地语言。

~~~text
linguisticFact(quintopino, spanish) ∧ ¬ReportGuides(λ(x : Place) . ⊤, spanish)
~~~

**范围**　地名本身没有标明「这里」。

### 3978

概念与条件　[`spanish_guides_iff_located`](../../PhilosophyLean/RelativityBooks.lean#L1749)

在所有尚可能的位置上说西班牙语都合用，恰当这些位置全是 Quintopino。

~~~text
∀(live : Place → Prop) . ReportGuides(live, spanish) ↔ LocatedAt(live, quintopino)
~~~

**范围**　模型中仅此一地通行西班牙语。若不剩任何可能位置，两边都空真。原书另说明以求理解为目的这一层。

### 3979

例证　[`locality_depends_on_contact`](../../PhilosophyLean/RelativityBooks.lean#L1778)

同地才交谈时，两地各说自己的语言能使交谈双方同语。改为各地都能互通，这一安排就不再满足要求。

~~~text
Coordinates(λ(x, y : Place) . x = y, localLanguage) ∧ ¬Coordinates(λ(x, x′ : Place) . ⊤, localLanguage)
~~~

**范围**　按作者明列的单语与接触范围两项简化来检验。多语者可选交谈语言，须另建模。

## 故意输球与把事情做好

[第三章第二节第 41–47 页，注 24–32](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=56>)

> tennis with a child

陪孩子打网球而故意输，维勒曼把此举描述成努力把逗孩子开心这件事做好。随后从亚里士多德谈适度转到格尔茨笔下的巴厘礼仪，说明如何给「做好」填进具体内容。第 47 页注 31 还记录了基勒对怯场解释的异议。

### 3980

例证　[`underperformance_redescription`](../../PhilosophyLean/RelativityBooks.lean#L1802)

可以有一次尝试，外在项目是打网球，真正想做好的是逗孩子开心，未以打好网球为所求。

~~~text
∃(a : Attempt) . outwardProject(a) = playTennis ∧ ¬authoredAs(a, playTennis) ∧ authoredAs(a, entertainChild)
~~~

**范围**　例子容许重述这次行动。作者在第 43 页接着作的一般化并未随此得证。

### 3981

例证　[`mean_and_ceremony_share_form_not_content`](../../PhilosophyLean/RelativityBooks.lean#L1813)

可给出适度与合礼兼备的表现，另有适度而未合礼、合礼而未适度的表现各一。

~~~text
(∃(x : Performance) . meets(mean, x) ∧ meets(ceremony, x)) ∧ (∃(x : Performance) . meets(mean, x) ∧ ¬meets(ceremony, x)) ∧ (∃(x : Performance) . meets(ceremony, x) ∧ ¬meets(mean, x))
~~~

**范围**　四项布尔记录容许这样组合。它们取自作者叙写的两种标准，不能用来估计两地的实际行为分布。

## 使同伴读懂行动的图式

[第三章第二节第 48–50 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=62>)

> shared schema

看不出何谓把孩子逗好，就可能连场上做的是什么也没认出。作者把塑造自身举止与解释同伴的举止放在一起，说明经常交往的群体怎样形成共用的解释图式。模型要求照图式表现后能读回行动。

### 3982

概念与条件　[`anticipated_uptake`](../../PhilosophyLean/RelativityBooks.lean#L1829)

设图式 s 对每一项依它作出的表现，预想的读法都符合对方实际的读法。则 s 能逐项读回本意，恰好在对方从每项表现都能认出原来行动时成立。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) (other : S → A) . (∀(a : A) . interpret(s, perform(s, a)) = other(perform(s, a))) ⟶ (Coordinated(s) ↔ ∀(a : A) . other(perform(s, a)) = a)
~~~

**范围**　前提限于这套图式实际用到的表现。维勒曼还说明人怎样逐渐学会从将要解读自己的人那里看自己的举止。

### 3992

推论　[`public_distinctions`](../../PhilosophyLean/RelativityBooks.lean#L66)

若从表现能读回原来的行动，则不同的行动一定有不同的表现。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) . Coordinated(s) ⟶ (∀(a, b : A) . a ≠ b ⟶ perform(s, a) ≠ perform(s, b))
~~~

**范围**　表现包含了解读可用的全部线索，不能径直缩成孤立的肢体动作。

### 4096

推论　[`private_collapse_breaks_interpretation`](../../PhilosophyLean/RelativityBooks.lean#L1842)

同样要求读回时，若事先区分做得好与做得差，却又让两者的表现相同，就会矛盾。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) . Coordinated(s) ⟶ (∀(well, badly : A) . well ≠ badly ⟶ perform(s, well) = perform(s, badly) ⟶ ⊥)
~~~

**范围**　把两者先列作有别的行动是这里的条件，定理没有制定好坏标准。

### 3983

概念与条件　[`only_one_way`](../../PhilosophyLean/RelativityBooks.lean#L5107)

在能读回且行动可判等时，所有能读回的表现方案逐项相同，恰当任意两种同解的表现原就相同。

~~~text
∀(A, S : 𝒰) (inst : DecidableEq(A)) (s : Schema(A, S)) . Coordinated(s) ⟶ ((∀(doIt : A → S) . (∀(a : A) . interpret(s, doIt(a)) = a) ⟶ (∀(a : A) . doIt(a) = perform(s, a))) ↔ (∀(x, y : S) . interpret(s, x) = interpret(s, y) ⟶ x = y))
~~~

**范围**　解释允许两种表现表达同一内容时，只须改这一个位置就另有方案。

### 3984

例证　[`two_styles`](../../PhilosophyLean/RelativityBooks.lean#L5127)

两套图式可对同一表现读得完全一样，彼此都读得懂对方，还能在每项行动的表现上都不同。

~~~text
∃(s, t : Schema(𝔹, 𝔹 × 𝔹)) . Coordinated(s) ∧ Coordinated(t) ∧ (∀(x : 𝔹 × 𝔹) . interpret(s, x) = interpret(t, x)) ∧ (∀(a : 𝔹) . perform(s, a) ≠ perform(t, a)) ∧ readsAcross(s, t, id) ∧ readsAcross(t, s, id)
~~~

**范围**　给信号加上解读不用的风格位即可。此处只谈可理解性。

## 预想同伴对举止的解读

[第三章第二节第 49 页，参第二章第 20 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=62>)

> acting unintelligibly

维勒曼还提到有意显得难以捉摸的做法。连要使别人猜不透，也得摸清他们会怎样猜。先指定一种要引出的读法，就能考察当事人选择举止需要的线索。

### 3985

概念与条件　[`hidden_readings`](../../PhilosophyLean/RelativityBooks.lean#L5143)

存在按线索与行动列出的办法，处处有可选表现且凡获准者均引出预期解读，恰当每处每项行动各有一种表现在一切同线索场合都引出该解读。

~~~text
∀(C, W, A, S : 𝒰) (cue : W → C) (read : W → S → A) (aim : A → A) . (∃(allow : C → A → S → Prop) . answers(cue, read, aim, allow)) ↔ (∀(w : W) (a : A) . ∃(s : S) . ∀(v : W) . cue(v) = cue(w) ⟶ read(v, s) = aim(a))
~~~

**范围**　同一线索下必须挑得到一个通用表现。只求扰乱解读未必需要这样的保证。

### 3986

概念与条件　[`deliberate_opacity`](../../PhilosophyLean/RelativityBooks.lean#L5165)

给定各场合的线索、对各种表现的读法和要隐瞒的意图。有一种按线索准许表现的办法，每个场合都有可用的表现，凡获准的表现都不会让对方认出该意图，恰当每个场合都有某种表现，能在所有线索相同的场合保住这项秘密。

~~~text
∀(C, W, A, S : 𝒰) (cue : W → C) (read : W → S → A) (secret : A) . (∃(allow : C → S → Prop) . keepsHidden(cue, read, secret, allow)) ↔ ∀(w : W) . ∃(s : S) . ∀(v : W) . cue(v) = cue(w) ⟶ read(v, s) ≠ secret
~~~

**范围**　只取有意不让人看懂某项意图的情形。要求每次都能隐瞒是这里加的检验条件。

## 由学会解读到成为行动者

[第三章第二节第 50–51 页，参第 41 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=63>)

> prospective interpreter

若要亲历做主才形成做主的明确观念，承诺做主又先要有这个观念，第一次做主就成了难题。维勒曼回溯到先从预期解释者的眼光看自己，按共有图式塑造行为。下列时间从零开始，各处的「先」都取严格在先。

### 4108

辅助引理　[`before_twice`](../../PhilosophyLean/RelativityBooks.lean#L5190)

某时之前已有甲，且每一次甲之前都有乙，则该时之前已有乙。

~~~text
∀(p, q : ℕ → Prop) (n : ℕ) . before(p, n) ⟶ (∀(t : ℕ) . p(t) ⟶ before(q, t)) ⟶ before(q, n)
~~~

**范围**　把两个有先后的具体时点接起来，未要求紧邻。

### 4109

辅助引理　[`no_first`](../../PhilosophyLean/RelativityBooks.lean#L5196)

若某事每次发生都须在更早时已发生过，则它在任何时点都不发生。

~~~text
∀(p : ℕ → Prop) . (∀(n : ℕ) . p(n) ⟶ before(p, n)) ⟶ (∀(n : ℕ) . ¬p(n))
~~~

**范围**　用自然数的良基性。时间容许无穷向前回溯时这一步须重查。

### 3987

推论　[`explicit_only`](../../PhilosophyLean/RelativityBooks.lean#L5222)

设先有行动经验才有明确观念，先有观念才有承诺。每次行动若还须先有明确承诺，则从未有行动。

~~~text
∀(h : History) . learned(h) ⟶ (∀(n : ℕ) . action(h, n) ⟶ before(pledge(h), n)) ⟶ (∀(n : ℕ) . ¬action(h, n))
~~~

**范围**　困难来自时间次序。角色概念回指本身没有规定这种先后。

### 3988

推论　[`aiming_too_late`](../../PhilosophyLean/RelativityBooks.lean#L5227)

仍保留这套学习次序。每次行动可由先前承诺或由先有换位与图式后照图式塑造行为来解释。若塑造本身还须已有行动，就仍无任何行动。

~~~text
∀(h : History) . learned(h) ⟶ (∀(n : ℕ) . action(h, n) ⟶ before(pledge(h), n) ∨ firstRoute(h, n)) ⟶ (∀(n : ℕ) . directed(h, n) ⟶ before(action(h), n)) ⟶ (∀(n : ℕ) . ¬action(h, n))
~~~

**范围**　借有意操纵化身的熟手来说明施事的开端，会带回这项限制。

### 3989

概念与条件　[`first_action`](../../PhilosophyLean/RelativityBooks.lean#L5239)

在上述学习次序与两条途径穷尽的设定下，若可判定此前是否已有行动，且后一途径足以构成行动，则有行动等价于有一次通过该途径而此前无行动。

~~~text
∀(h : History) (inst : DecidablePred(before(action(h)))) . learned(h) ⟶ (∀(n : ℕ) . action(h, n) ⟶ before(pledge(h), n) ∨ firstRoute(h, n)) ⟶ (∀(n : ℕ) . firstRoute(h, n) ⟶ action(h, n)) ⟶ ((∃(n : ℕ) . action(h, n)) ↔ (∃(n : ℕ) . firstRoute(h, n) ∧ ¬before(action(h), n)))
~~~

**范围**　从准备齐全到确已成为行动者，靠的是充分性前提。

### 3990

例证　[`preparing_and_becoming`](../../PhilosophyLean/RelativityBooks.lean#L5264)

两段历程都满足学习次序和途径限制，都在第 1 步已有后一途径。一段中它足以构成行动，第 1 步即首次行动。另一段始终没有行动。

~~~text
(∀(c : 𝔹) . learned(sampleHistory(c)) ∧ firstRoute(sampleHistory(c), 1) ∧ (∀(n : ℕ) . action(sampleHistory(c), n) ⟶ before(pledge(sampleHistory(c)), n) ∨ firstRoute(sampleHistory(c), n))) ∧ (∀(n : ℕ) . firstRoute(sampleHistory(true), n) ⟶ action(sampleHistory(true), n)) ∧ action(sampleHistory(true), 1) ∧ ¬before(action(sampleHistory(true)), 1) ∧ (∀(n : ℕ) . ¬action(sampleHistory(false), n))
~~~

**范围**　相同的早期准备和取向可以配两种构成解释。这里没有推算人类历史的时序。

### 3991

推论　[`better_schema_not_yet_available`](../../PhilosophyLean/RelativityBooks.lean#L1853)

若新图式保留当前能解读的所有项，还新增至少一项，则当前尚未掌握它的全部资源。

~~~text
∀(current, candidate : Outlook) . Improves(current, candidate) ⟶ ¬AvailableFrom(current, candidate)
~~~

**范围**　交通枢纽可成为迁居理由，未到之前不能全照那里的路线走。改进在此只取严格扩充这一种情形。

## 日常交往中能彼此领会的举止

[第四章第 53–58、68–69 页，参第三章第 49–51 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=67>)

> evening of TV

萨克斯所说的开电视，还牵涉知道在这种情形下人们通常怎样过一晚。维勒曼由此说明可进入意向的描述怎样在交往中形成。第 69 页乘客察觉别人以为自己在盯着他看，这时才注意到他的脸。要让对方明白这个先后，需要他们都能分辨几种看人的方式。

### 3993

例证　[`matching_and_anticipating`](../../PhilosophyLean/RelativityBooks.lean#L1987)

任取两项之一，双方都这样做又都预期如此，就都做了自己准确预期对方会做的事。也能让双方做法一样却不满足这种预期关系。

~~~text
(∀(a : 𝔹) . followsOthers(λ(x : 𝔹) . a, λ(x : 𝔹) . a)) ∧ (∃(act, expect : 𝔹 → 𝔹) . act(false) = act(true) ∧ ¬followsOthers(act, expect))
~~~

**范围**　模型记录了行为和预期的相合。行动因这种预期而发生还须另证。

### 3994

推论　[`gaze_needs_context`](../../PhilosophyLean/RelativityBooks.lean#L1999)

设解读者 t 能从 s 的每种表现认出原来的行动。若两种不同行动 a、b 表现出来的目光朝向相同，就没有仅凭朝向的函数能对 s 的所有表现给出 t 的读法。

~~~text
∀(A, S, W : 𝒰) (s, t : Schema(A, S)) (direction : S → W) . readsAcross(s, t, id) ⟶ ∀(a, b : A) . a ≠ b ⟶ direction(perform(s, a)) = direction(perform(s, b)) ⟶ ¬(∃(decode : W → A) . ∀(x : A) . decode(direction(perform(s, x))) = interpret(t, perform(s, x)))
~~~

**范围**　第 69 页写先前有没有招来对方的注意、何时才见到对方的脸。把完整表现都能读对和有两种朝向相同写成前提。

## 新做法进入共同的行动分类

[第四章第 57–58、68–69 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=70>)

> invent new things

发明一种新做法是一回事，让同伴认出这件事又要看他们能取得什么线索。街上无意望向一张脸与应邀把目光投过去，不能只看目光的方向来分。

### 3995

概念与条件　[`extension_criterion`](../../PhilosophyLean/RelativityBooks.lean#L2015)

给定可判等的信号和已协调的图式。保留所有旧表现还能增添一种能被认出的行动，恰当还剩至少一个原来没用的信号。

~~~text
∀(A, S : 𝒰) (inst : DecidableEq(S)) (s : Schema(A, S)) . Coordinated(s) ⟶ ((∃(t : Schema(Option(A), S)) . publicExtension(s, t)) ↔ (∃(z : S) . ∀(a : A) . perform(s, a) ≠ z))
~~~

**范围**　信号范围固定，新旧都须能解读。没有排除先做出别人认不出的新事。

### 3996

推论　[`ambiguous_signal`](../../PhilosophyLean/RelativityBooks.lean#L137)

在图式 s 中，若不同行动 a、b 的完整表现相同，则 s 未达成逐项协调，而且这两项不能都按原意被认出。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) (a, b : A) . a ≠ b ⟶ perform(s, a) = perform(s, b) ⟶ ¬Coordinated(s) ∧ ¬(recognized(s, a) ∧ recognized(s, b))
~~~

**范围**　只把解读时用得到的线索算进表现。每种表现只赋一种读法。

### 3997

例证　[`context_reopens_extension`](../../PhilosophyLean/RelativityBooks.lean#L2041)

两个信号已由两项分别占用，旧域内容不下扩充。另加一位情境记录后能协调地容下三项，旧表现第一位保持不动。

~~~text
[s : Schema(𝔹, 𝔹) ≔ directSchema] ¬(∃(t : Schema(Option(𝔹), 𝔹)) . publicExtension(s, t)) ∧ (∃(t : Schema(Option(𝔹), 𝔹 × 𝔹)) . Coordinated(t) ∧ (∀(a : 𝔹) . π₁(perform(t, some(a))) = perform(s, a)))
~~~

**范围**　保住的是投影到原信号的结果。情境位能被看见是新增条件。

## 同一动作所归入的类

[第四章第 58 页注 9、第 59、65–68 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=72>)

> Ibo ji aka

书中转引阿德纳对握手与握臂的描述，又谈俄语对几种不实言说的区分。即便研究者能把若干做法并列在一类下，交往者据以形成意向的概念还要从每种做法中辨认。

### 3998

例证　[`shared_category_not_shared_concept`](../../PhilosophyLean/RelativityBooks.lean#L2078)

可以每地每例各有概念可归。一地有单个概念覆盖两例，另一地却找不到这种概念。

~~~text
∃(recognizes : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(place, token : 𝔹) . ∃(concept : 𝔹) . recognizes(place, concept, token)) ∧ (∃(concept : 𝔹) . ∀(token : 𝔹) . recognizes(true, concept, token)) ∧ ¬(∃(concept : 𝔹) . ∀(token : 𝔹) . recognizes(false, concept, token))
~~~

**范围**　概念归类只给了二例二地。一个词的有无并不能穷尽描述办法。

### 3999

推论　[`collapse_blocks_recovery`](../../PhilosophyLean/RelativityBooks.lean#L2063)

若细分把两例分开、粗分把它们合并，则单由粗分无法处处还原细分，也无法重现细分之上的一切判定。

~~~text
∀(A, B, S : 𝒰) (fine : S → A) (coarse : S → B) (x, y : S) . fine(x) ≠ fine(y) ⟶ coarse(x) = coarse(y) ⟶ ¬(∃(decode : B → A) . ∀(z : S) . decode(coarse(z)) = fine(z)) ∧ ¬(∀(p : A → Prop) . ∃(q : B → Prop) . ∀(z : S) . p(fine(z)) ↔ q(coarse(z)))
~~~

**范围**　只需举出一个判定把两例判得不同。仍可能有不少判定在合并后保留。

## 传闻来源、说话者的判断与听者的应答

[第四章第 62–63 页及注 18–19，第 65–67 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=75>)

> reportative evidential

维勒曼采用对克丘亚语传闻标记的一种分析，比较能否直接反驳来源、能否接说自己知道内容为假、能否拒绝考虑。转到莫潘语的 tus 时，问题又落在话被当作假与说话者是否有意说假之间的距离。

### 4000

推论　[`presentation_not_among_candidates`](../../PhilosophyLean/RelativityBooks.lean#L2110)

按给定的应答表，裸断言、明说有人报告、表示可能、请人考虑，各自至少有一项应答的适当性与传闻式呈示不同。

~~~text
∀(m : Move) . m ≠ reportative ⟶ (∃(q : Probe) . ¬(felicitous(reportative, q) ↔ felicitous(m, q)))
~~~

**范围**　先给定五种说法与三种应答的判定。没有穷尽英语说法，也未直接检验塞尔的全部分类。

### 4001

反例　[`perceived_falsity_underdetermines_intent`](../../PhilosophyLean/RelativityBooks.lean#L2121)

两个可分的情形若只留下同一个标记，便有对原情形的判定无法单凭标记重现。

~~~text
¬(∀(p : 𝔹 → Prop) . ∃(q : 𝟙 → Prop) . ∀(z : 𝔹) . p(id(z)) ↔ q((λ(x : 𝔹) . ⋆)(z)))
~~~

**范围**　把两情形读作故意与误说是对应用例。形式里没有给任何群体作诚实程度的评定。

## 街上相让所需的相互知情

[第四章第 69–70 页及注 36–37](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=82>)

> invited gaze

各自愿意让别人走自己的路，还以对方也持类似的条件意向为前提。维勒曼说行人能靠举止默示。先把共同知识取作经任意有限次换位、逐次保留该人所见仍成立，考察看见的线索能支持到哪一步。

### 4002

反例　[`each_knows_but_not_common`](../../PhilosophyLean/RelativityBooks.lean#L2159)

街上确有共用分类，双方也各自知道，却没有关于它的共同知识。

~~~text
[shared : Scene → Prop ≔ λ(x : Scene) . x ≠ gathering] shared(street) ∧ everyone(indistinguishable, street, shared) ∧ ¬common(indistinguishable, street, shared)
~~~

**范围**　甲还容许是门口，乙在门口还容许是聚会，而聚会时分类不再共用。失败出现在两步之后。

### 4003

概念与条件　[`signal_criterion`](../../PhilosophyLean/RelativityBooks.lean#L5305)

各人以自身线索相同为不可辨时，共同知识等价于各有一组认可线索，当下双方都认出，且任何地方一方认出就保证事实成立和双方都认出。

~~~text
∀(C, W : 𝒰) (see : 𝔹 → W → C) (w : W) (p : W → Prop) . common(sameCue(see), w, p) ↔ sharedSignal(see, w, p)
~~~

**范围**　不要求双方亲见同一信号。可用经有限次换位可达处出现的线索构造这两组。

### 4004

反例　[`tacit_without_assurance`](../../PhilosophyLean/RelativityBooks.lean#L5325)

各人用他当下所见单独就能保证分类共用，却不存在上述相互保证的认可办法。

~~~text
[p : Scene → Prop ≔ λ(x : Scene) . x ≠ gathering] (∀(i : 𝔹) (x : Scene) . cue(i, x) = cue(i, street) ⟶ p(x)) ∧ ¬sharedSignal(cue, street, p)
~~~

**范围**　仍用街上、门口和聚会。这种严格排除错误的解释与作者容许有根据而不确定的信心须分开。

### 4097

辅助引理　[`common_transfer`](../../PhilosophyLean/RelativityBooks.lean#L2140)

若每一情形下甲都推出乙，且甲在此为共同知识，则乙在此真，双方各自知道乙，乙也为共同知识。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (p, q : W → Prop) . (∀(x : W) . p(x) ⟶ q(x)) ⟶ common(r, w, p) ⟶ q(w) ∧ everyone(r, w, q) ∧ common(r, w, q)
~~~

**范围**　分别取零步、一步和任意有限步。蕴涵须在各处适用。

### 4005

推论　[`taxonomy_for_joint_plans`](../../PhilosophyLean/RelativityBooks.lean#L2177)

若双方各持条件意向是共同知识，且每处双方都有这些意向便要求各自识别行动，则双方都识别行动也是共同知识。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (conditional, identifies : W → 𝔹 → Prop) . common(r, w, λ(x : W) . ∀(i : 𝔹) . conditional(x, i)) ⟶ (∀(x : W) (i : 𝔹) . conditional(x, i) ⟶ conditional(x, notᵦ(i)) ⟶ identifies(x, i)) ⟶ common(r, w, λ(x : W) . ∀(i : 𝔹) . identifies(x, i))
~~~

**范围**　识别与意向的联系单列为前提。形式中以谓词记录条件意向，未构造它的心理机制。

## 有根据的信心和层层换位

[第四章第 70 页，参第六章第 108–109 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=83>)

> confidence is justified

行人并不确信彼此意向。维勒曼认为有根据的信心若经事实印证可以构成共同知识。试算给街上、门口、聚会以 1、d、1 的权数。每升一层，要求本处事实为真，且两人在各自线索下对上一层成立的支持权数都至少是反面权数的 k 倍。

### 4006

概念与条件　[`firstLayer`](../../PhilosophyLean/RelativityBooks.lean#L6522)

第一层在街上成立，在门口成立恰当 k 不大于 d，在聚会不成立。

~~~text
∀(k, d : ℕ) . layer(k, d, 1, street) ∧ (layer(k, d, 1, doorway) ↔ k ≤ d) ∧ ¬layer(k, d, 1, gathering)
~~~

**范围**　甲混同街上与门口，乙混同门口与聚会。自然数不等式容许零值，读成通常的正权数时另取 d 大于零。

### 4007

推论　[`exactThreshold`](../../PhilosophyLean/RelativityBooks.lean#L6550)

当 k 大于 1、d 大于零时，街上第二层成立与各层全成立分别等价于 k 不大于 d。

~~~text
∀(k, d : ℕ) . 1 < k ⟶ 0 < d ⟶ (layer(k, d, 2, street) ↔ k ≤ d) ∧ ((∀(n : ℕ) . layer(k, d, n, street)) ↔ k ≤ d)
~~~

**范围**　若门口第一层失手，甲在街上对第一层的支持与反对权数之比只剩 1 比 d。

### 4008

推论　[`stableLayers`](../../PhilosophyLean/RelativityBooks.lean#L6533)

只要 d 至少为 k，每一层认定的情形集都正好是最初的街上和门口。

~~~text
∀(k, d : ℕ) . k ≤ d ⟶ (∀(n : ℕ) . layer(k, d, n) = shared)
~~~

**范围**　线索与权数不变，逐层更换受评的事件。

### 4009

反例　[`confidentAtEveryDepth`](../../PhilosophyLean/RelativityBooks.lean#L6570)

每给一个大于 1 的 k，都能选正 d 让街上各层信心检验通过，严格共同知识仍失败，逐层的严格认知也有一层失败。

~~~text
∀(k : ℕ) . 1 < k ⟶ (∃(d : ℕ) . 0 < d ∧ (∀(n : ℕ) . layer(k, d, n, street)) ∧ ¬common(indistinguishable, street, shared) ∧ ¬(∀(n : ℕ) . depth(indistinguishable, shared, n, street)))
~~~

**范围**　可取 d 等于 k。先给门槛再选权数。若反过来固定权数，补证 Assurance.fixedWeights 取 k 等于 d 加 2，街上第二层便失败。

## 公开修正后的意向与分类

[第四章第 70–71 页，参第六章第 108 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=83>)

> implicitly signaled

认错所在的场合会把下一步举止也读错。试把矫正理解成公开排除一些场合，保留真实的街景，再分开检查共同认得行动与共同知道彼此怎样打算。

### 4010

概念与条件　[`publicCorrection`](../../PhilosophyLean/RelativityBooks.lean#L6584)

若公开更新保留街上的情形，共用分类在街上成为共同知识，恰好当门口与聚会没有同时被保留。

~~~text
∀(live : Scene → Prop) . live(street) ⟶ (common(afterNews(live), street, shared) ↔ ¬(live(doorway) ∧ live(gathering)))
~~~

**范围**　去掉门口也能切断通往聚会的路。行人自己注意到了握手等提示，还须区别私下会意与公开更新。

### 4011

反例　[`sharedTaxonomyAlone`](../../PhilosophyLean/RelativityBooks.lean#L6613)

有一例中双方有意向就各自认得行动，双方认得行动是共同知识，双方有意向却非共同知识。

~~~text
(∀(x : Scene) (i : 𝔹) . intends(x, i) ⟶ intends(x, notᵦ(i)) ⟶ readsAction(x, i)) ∧ common(indistinguishable, street, λ(x : Scene) . ∀(i : 𝔹) . readsAction(x, i)) ∧ ¬common(indistinguishable, street, λ(x : Scene) . ∀(i : 𝔹) . intends(x, i))
~~~

**范围**　在聚会仍可认得行动，却有一方不再持该意向。借此核对 4005 的方向。

### 4012

概念与条件　[`correctedPlans`](../../PhilosophyLean/RelativityBooks.lean#L6627)

设公开修正保留了街上这一场景。在三个场景中，双方若都有意向，便都能识别该行动。修正后从街上看，「双方都有意向」与「双方都能识别」同时成为共同知识，当且仅当门口与聚会没有同时保留。

~~~text
∀(live : Scene → Prop) . live(street) ⟶ (∀(identifies : Scene → 𝔹 → Prop) . (∀(x : Scene) (i : 𝔹) . intends(x, i) ⟶ intends(x, notᵦ(i)) ⟶ identifies(x, i)) ⟶ (common(afterNews(live), street, λ(x : Scene) . ∀(i : 𝔹) . intends(x, i)) ∧ common(afterNews(live), street, λ(x : Scene) . ∀(i : 𝔹) . identifies(x, i)) ↔ ¬(live(doorway) ∧ live(gathering))))
~~~

**范围**　正向只需意向一项便能排除那条路径，反向须借识别条件。

## 观光、登山、待在家里的偏好次序

[第四章第 72–73 页，注 40–42](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=85>)

> mountaineering

布鲁姆的例子里，观光胜过登山，登山胜过待在家里，待在家里又胜过观光。改把放弃哪项也写进选择，能让顾及教养、勇气或疲劳等差异显出来。这样的细分也能造出只有排序合要求的结果。

### 4013

推论　[`splitting_rationalizes`](../../PhilosophyLean/RelativityBooks.lean#L2196)

对任一非对称偏好，把所选与放弃项配对，以原先能胜过所弃项的对排在不能的对之前。新关系非对称且传递，比较正反两对重现原偏好。

~~~text
∀(A : 𝒰) (p : A → A → Prop) . asymmetric(p) ⟶ asymmetric(splitPreference(p)) ∧ transitive(splitPreference(p)) ∧ reproduces(p, splitPreference(p))
~~~

**范围**　所造关系容许不可比。数学上能如此整理，没有挑出合理的细分。

### 4098

概念与条件　[`indifference_test`](../../PhilosophyLean/RelativityBooks.lean#L2207)

存在传递的细分关系，既重现原来全部两两比较，又在任意比较中都不受所弃项变化影响，当且仅当原关系已经传递。

~~~text
∀(A : 𝒰) (p : A → A → Prop) . (∃(q : A × A → A × A → Prop) . transitive(q) ∧ reproduces(p, q) ∧ ignoresForgone(q)) ↔ transitive(p)
~~~

**范围**　一概忽略所弃项是特设的强条件。布鲁姆所说的无差别原则须看区别是否相关。

### 4014

例证　[`broome_cycle`](../../PhilosophyLean/RelativityBooks.lean#L2228)

三项循环能在细分后由传递关系重现。若还要求比较一律忽略所弃项，就办不到。

~~~text
(∃(q : Outing × Outing → Outing × Outing → Prop) . transitive(q) ∧ reproduces(prefers, q)) ∧ ¬(∃(q : Outing × Outing → Outing × Outing → Prop) . transitive(q) ∧ reproduces(prefers, q) ∧ ignoresForgone(q))
~~~

**范围**　将观光等三项填入前两条，单看这组原比较已不传递。

## 发明、移居和当地可选的行动

[第四章第 73–74 页，回看第 55 页和第三章第 51 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=87>)

> our emigrating

没有观光这一行动类型时，连放弃观光去登山都还谈不上。维勒曼又请读者设想已懂得爪哇一种说话方式的各种替代办法。真要在这些办法间争取舍，便已进入当地的选择范围。

### 4015

例证　[`search_without_specifying_result`](../../PhilosophyLean/RelativityBooks.lean#L3540)

同一初始图式有两种试验结果，都严格增广理解且超出现有资源。二者没有同一个发现，连共同新学会的一项也没有。

~~~text
[o : Outlook ≔ stage(true, 1)] [e : Opportunities ≔ λ(k, n : ℕ) . k = 0 ∧ (∃(b : 𝔹) . discovery(b) = n)] (∀(b : 𝔹) . Change(trial(e), o, adjoin(o, discovery(b))) ∧ ¬AvailableFrom(o, adjoin(o, discovery(b)))) ∧ ¬(∃(n : ℕ) . ∀(b : 𝔹) . discovery(b) = n) ∧ ¬(∃(n : ℕ) . ¬canInterpret(o, n) ∧ (∀(b : 𝔹) . canInterpret(adjoin(o, discovery(b)), n)))
~~~

**范围**　从事后列出可能结果，只能说明尝试有可能在各种结果下都扩展理解。未假定当事人事前能给发明命名。

### 4016

推论　[`missing_alternative`](../../PhilosophyLean/RelativityBooks.lean#L149)

若某种做法尚不可选，则无论选择哪一项，都不符合这里给出的「放弃那种做法而做这一项」的条件。

~~~text
∀(A : 𝒰) (doable : A → Prop) (newAct : A) . ¬doable(newAct) ⟶ ∀(a : A) . ¬insteadOf(doable, a, newAct)
~~~

**范围**　第 73 页谈观光与登山。这里要求被放弃的做法也在可选范围内。

### 4017

推论　[`invention_changes_frame`](../../PhilosophyLean/RelativityBooks.lean#L156)

若原来的做法全都保留，另有一项原来不可选的做法变得可选，则从前可以说成「放弃某项而做另一项」的情形现在都还可以这样说。对每个原有选项，还可说成「放弃新增的做法而选这一项」，从前不具备这样说的条件。

~~~text
∀(A : 𝒰) (before, after : A → Prop) (newAct : A) . (∀(a : A) . before(a) ⟶ after(a)) ⟶ ¬before(newAct) ⟶ after(newAct) ⟶ (∀(a, b : A) . insteadOf(before, a, b) ⟶ insteadOf(after, a, b)) ∧ ∀(a : A) . before(a) ⟶ insteadOf(after, a, newAct) ∧ ¬insteadOf(before, a, newAct)
~~~

**范围**　保留全部旧选项是补设。新描述有多大实践分量，仍须考察具体情形。

### 4018

概念与条件　[`understanding_and_local_dispute`](../../PhilosophyLean/RelativityBooks.lean#L2246)

设已理解当地每一种可选做法。固定被批评的行动和批评所援引的替代做法，则在当地可选范围内存在这样的异议，恰当在当地可选且已被理解的范围内存在这样的异议。

~~~text
∀(A : 𝒰) (options, understands : A → Prop) (act : A) (objects : A → Prop) . (∀(a : A) . options(a) ⟶ understands(a)) ⟶ (localObjection(options, act, objects) ↔ localObjection((λ(a : A) . options(a) ∧ understands(a)), act, objects))
~~~

**范围**　这里只核对暂许已完全理解时异议的范围。把依当地实际选项展开的争论称为当地内部的分歧，是维勒曼接着作的解释。

## 实践上的分歧与许可判断的内容

[第五章第 75–80 页，参第一章第 2 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=89>)

> wrong-for-the-Mbuti

维勒曼说，基库尤人和姆布蒂人在实际怎样对待年轻女性上有分歧。照他对相对主义的表述，两地的人说到当地是否许可某种做法时，各自发话的语境为「对我们」给出所指。第 77–79 页借问路说明把所指明说出来怎样影响话语对行动的指引。这里核对他所举的例子。

### 4019

概念与条件　[`opposite_reports_iff`](../../PhilosophyLean/RelativityBooks.lean#L3360)

就固定做法，存在一张许可表使甲处许可、乙处不许可恰当甲乙有别。

~~~text
∀(C, Q : 𝒰) (a, b : C) (q : Q) . consistentReports(a, b, q) ↔ a ≠ b
~~~

**范围**　这是可安排性，未要求两处照一条共同规则填写。

### 4020

推论　[`indexed_contents`](../../PhilosophyLean/RelativityBooks.lean#L3372)

给定许可关系。若做法 q 在 a 获准，在 b 不获准，则 (a,q) 和 (b,q) 不同。只对 a 或只对 b，都不存在一个许可关系能使对 q 的肯定和否定同时为真。

~~~text
∀(C, Q : 𝒰) (permit : C → Q → Prop) (a, b : C) (q : Q) . permit(a, q) ⟶ ¬permit(b, q) ⟶ ⟨a, q⟩ ≠ ⟨b, q⟩ ∧ ¬consistentReports(a, a, q) ∧ ¬consistentReports(b, b, q)
~~~

**范围**　第 76 页明确承认实践上的分歧。这一步只把「对我们」所指的共同体写入命题内容。

### 4021

概念与条件　[`fixed_report_guides_iff`](../../PhilosophyLean/RelativityBooks.lean#L981)

若至少还可能处在一个位置，且每处有唯一所需方向，则存在一条处处合用的固定指示，恰当余下位置两两所需方向一致。

~~~text
∀(Position, Direction : 𝒰) (live : Position → Prop) (turn : Position → Direction) . (∃(p : Position) . live(p)) ⟶ ((∃(d : Direction) . ∀(p : Position) . live(p) ⟶ turn(p) = d) ↔ (∀(p, q : Position) . live(p) ⟶ live(q) ⟶ turn(p) = turn(q)))
~~~

**范围**　问路者误记姓名或年份仍可照「正前方」走。固定地名事实怎样联系当前朝向，还须结合位置。

## 要来得及读懂对方

[第五章第 84–87 页，参第 93–94 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=98>)

> real-time interpretation

交往常须当下会意。维勒曼从就手可用的自己所信所欲，说到既要据此理解同伴，也得让同伴这样理解自己。收藏瓶盖之类爱好还给例外留出了地方。

### 4022

推论　[`ordinary_attitudes_align`](../../PhilosophyLean/RelativityBooks.lean#L925)

两位解释者若都准确预期同一对象的态度，且各自在例外之外以自己的态度推想，则凡不在双方例外中的场合，两位的态度相同。

~~~text
∀(Occasion, Attitude : 𝒰) (other, left, right, readL, readR : Occasion → Attitude) (exceptL, exceptR : Occasion → Prop) . Tracks(other, readL) ⟶ Tracks(other, readR) ⟶ (∀(x : Occasion) . ¬exceptL(x) ⟶ readL(x) = left(x)) ⟶ (∀(x : Occasion) . ¬exceptR(x) ⟶ readR(x) = right(x)) ⟶ (∀(x : Occasion) . ¬(exceptL(x) ∨ exceptR(x)) ⟶ left(x) = right(x))
~~~

**范围**　例外有多少未定。要说大体相合还须有关于例外范围的说明。

### 4023

反例　[`opposite_defaults_interpretable`](../../PhilosophyLean/RelativityBooks.lean#L938)

两方可以每次反应都相反，却各用同一个反转办法从自身反应准确读出对方反应。

~~~text
∃(left, right, read : 𝔹 → 𝔹) . Tracks(right, read ∘ left) ∧ Tracks(left, read ∘ right) ∧ (∀(x : 𝔹) . left(x) ≠ right(x))
~~~

**范围**　这里只看预测正误。原文还要解释这种办法能否在互动中就手、及时地用上。

## 敬佩学者的理由

[第五章第 87–90 页，参第 79–80 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=101>)

> Hannah Arendt

第 88 页的富人例容许提出异议。转到格林尼治村，阿伦特和安斯康姆广受征引，正是维勒曼列出的敬佩理由。当地通常敬佩学者，使这个特征在此有分量。作者把理由的完整与罗列所属共同体区别开。

### 4024

概念与条件　[`local_reason`](../../PhilosophyLean/RelativityBooks.lean#L185)

若一地看重学问而另一地不看重，则广受征引在前处支持敬佩，其他人敬佩本身不算同类理由，广受征引在后处也不作此支持。

~~~text
∀(o, u : Outlook) . appreciatesScholarship(o) = true ⟶ appreciatesScholarship(u) = false ⟶ supportsAdmiration(o, cited) ∧ ¬supportsAdmiration(o, othersAdmire) ∧ ¬supportsAdmiration(u, cited)
~~~

**范围**　按给定支持关系展开。没有从当地人的行为独立推出其规范效力。

### 4025

反例　[`rival_orders_agree_observationally`](../../PhilosophyLean/RelativityBooks.lean#L965)

在任一地方、就任一考虑，解释先定分量和分量先定解释这两种模型给出的常态解读及分量都相同。有两地，在前一地征引有分量、他人赞赏没有，后一地征引没有分量。给前一地换入后一地对征引的解读，先定解释的模型撤去征引的分量，先定分量的模型仍保留。

~~~text
(∀(o : Outlook) (c : Consideration) . (reading(readingFirst, o, c) ↔ reading(weightFirst, o, c)) ∧ (observedWeight(readingFirst, o, c) ↔ observedWeight(weightFirst, o, c))) ∧ (∃(o, u : Outlook) . observedWeight(readingFirst, o, cited) ∧ ¬observedWeight(readingFirst, o, othersAdmire) ∧ ¬observedWeight(readingFirst, u, cited) ∧ ¬weightGiven(readingFirst, o, cited, reading(readingFirst, u, cited)) ∧ weightGiven(weightFirst, o, cited, reading(weightFirst, u, cited)))
~~~

**范围**　单独改变解读是另加的检验。作者在第 89–90 页为解释次序给出的是对现象的解释。

### 4026

概念与条件　[`citationBound`](../../PhilosophyLean/RelativityBooks.lean#L1307)

在看重学问的前提下，按逐项比较且平手阻断的算法，征引具有决定力恰当每项适用异议的分量都严格低于它。

~~~text
∀(D : 𝒰) (o : Outlook) . appreciatesScholarship(o) = true ⟶ (∀(force : ℕ) (relevant : D → Prop) (weight : D → ℕ) . decisiveCitation(o, force, relevant, weight) ↔ (∀(d : D) . relevant(d) ⟶ weight(d) < force))
~~~

**范围**　比较的是单项，以自然数衡量。把理由完整说出仍可有反对理由。

### 4027

例证　[`completeYetDefeasible`](../../PhilosophyLean/RelativityBooks.lean#L1320)

任给正整数 n，在保留征引算理由、他人敬佩不算理由的同一处，让征引重 n＋1。唯一适用的异议重 n 时征引能决定，改重为两倍 n 就不能。

~~~text
∀(n : ℕ) . 0 < n ⟶ ([o : Outlook ≔ stage(true, n)] supportsAdmiration(o, cited) ∧ ¬supportsAdmiration(o, othersAdmire) ∧ decisiveCitation(o, n + 1, λ(x : 𝟙) . ⊤, λ(x : 𝟙) . n) ∧ ¬decisiveCitation(o, n + 1, λ(x : 𝟙) . ⊤, λ(x : 𝟙) . n + n))
~~~

**范围**　同一项理由、同一种异议，改变后者分量就能换结果。当 n 为 1，平手已经足够。

## 行动、态度和整套解释

[第五章第 90–91 页，注 14–16](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=104>)

> holistic reasoning

要解释所作所为，常须把多项行动与态度连起来看，连过去和当前的举止也得一齐安放。这里把一项要求理解成在各种未被胜过的解释里都不能少的条件。

### 4028

概念与条件　[`fit_test`](../../PhilosophyLean/RelativityBooks.lean#L3396)

若至少有一套解释未被胜过，这一要求在所有未被胜过者中都成立，恰当凡省去它的解释各有更好的对手。

~~~text
∀(S : 𝒰) (better : S → S → Prop) (callsFor : S → Prop) . (∃(s : S) . unbeaten(better, s)) ⟶ (requiredByFit(better, callsFor) ↔ (∀(s : S) . ¬callsFor(s) ⟶ (∃(t : S) . better(t, s))))
~~~

**范围**　各套解释可有不同对手。只要求未被胜过，无须能胜过其余所有解释。

### 4029

反例　[`no_best_no_requirement`](../../PhilosophyLean/RelativityBooks.lean#L3407)

以较大的自然数代表更好的解释，则凡不接受某要求者都能被胜过，可任一要求都通不过整体检验。

~~~text
∀(a : ℕ → Prop) . (∀(s : ℕ) . ¬a(s) ⟶ (∃(t : ℕ) . s < t)) ∧ ¬requiredByFit(λ(t, s : ℕ) . s < t, a)
~~~

**范围**　没有哪套解释能留在未被胜过者之列。存在条件不可省。

### 4030

推论　[`single_support`](../../PhilosophyLean/RelativityBooks.lean#L3433)

当地看重学问时，设只有一套解释要求敬佩，各项异议各成一套对手。按适用性和分量比较，敬佩在整体检验下不可少，等价于征引有决定力。

~~~text
∀(D : 𝒰) (o : Outlook) . appreciatesScholarship(o) = true ⟶ (∀(force : ℕ) (relevant : D → Prop) (weight : D → ℕ) . requiredByFit(stronger(force, relevant, weight), λ(x : Option(D)) . x = none) ↔ decisiveCitation(o, force, relevant, weight))
~~~

**范围**　适用者胜过不适用者，适用者之间比分量。若有多套支持解释，这个模型须另调。

### 4031

例证　[`public_and_private`](../../PhilosophyLean/RelativityBooks.lean#L3471)

只算同伴一项检验时，一种做法不可少。把自己也算入后，两种做法各满足一项，均未被胜过，哪一种都非必选。

~~~text
[fits : 𝔹 → 𝔹 → Prop ≔ λ(x, t : 𝔹) . x = t] [publicOnly : 𝔹 → 𝔹 → Prop ≔ λ(x, t : 𝔹) . fits(x, t) ∧ t = true] requiredByFit(moreTests(publicOnly), λ(s : 𝔹) . s = true) ∧ (∀(s : 𝔹) . unbeaten(moreTests(fits), s)) ∧ (∀(a : 𝔹) . ¬requiredByFit(moreTests(fits), λ(s : 𝔹) . s = a))
~~~

**范围**　比较用满足项目的严格包含。书中保密的例子说明让自己懂得何以如此也有分量。

## 炖菜加鼠尾草的例子

[第五章第 91 页注 15，参第三章第 31、33 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=104>)

> adding sage

想改善味道并相信添香草能奏效，与改善味道可欲且添香草有效，在注 15 中被分开说明。维勒曼在这里表明自己把理由看成态度，也说明此处未作辩护。他对戴维森是否持异议保留判断。

### 4032

推论　[`transfer_kind`](../../PhilosophyLean/RelativityBooks.lean#L4968)

若每项行动理由都可能成为据以行动的根据，而各情形中的实际根据都属某类，则每项行动理由也属此类。

~~~text
∀(C, W : 𝒰) (possible : W → W → Prop) (basis, reason : W → C → Prop) . (∀(w : W) (c : C) . reason(w, c) ⟶ mayGuide(possible, basis, w, c)) ⟶ (∀(kind : C → Prop) . (∀(w : W) (c : C) . basis(w, c) ⟶ kind(c)) ⟶ (∀(w : W) (c : C) . reason(w, c) ⟶ kind(c)))
~~~

**范围**　分类只对考虑项取值，不随情形变。实际根据都属态度这一前提须另给。

### 4033

例证　[`one_kind_two_extensions`](../../PhilosophyLean/RelativityBooks.lean#L4977)

在两情形、两项考虑之间，实际每处只用一项。只取实际项和两项全取都合理由的上下限。在首种情形未用的另一项，仍有可能成为根据。

~~~text
[actual : 𝔹 → 𝔹 → Prop ≔ λ(w, c : 𝔹) . w = c] [possible : 𝔹 → 𝔹 → Prop ≔ λ(x, x′ : 𝔹) . ⊤] withinBounds(possible, actual, actual) ∧ withinBounds(possible, actual, λ(x, x′ : 𝔹) . ⊤) ∧ ¬actual(false, true) ∧ mayGuide(possible, actual, false, true)
~~~

**范围**　两项可取自同一类型。判明类型没有决定眼前哪几项应算理由。

## 各处都有道德生活

[第五章第 93–96 页，参第 99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=109>)

> recognizably moral

维勒曼把各个视角里分别起作用和独立于视角起作用分开，又把各处有可辨的道德生活与某一套道德必然处处通行分开。以下只把有效或可辨记为满足关系。

### 4034

反例　[`local_grounds`](../../PhilosophyLean/RelativityBooks.lean#L195)

可给每处各一个根据，仍没有哪一个根据在所有地方都成立。

~~~text
∃(ground : 𝔹 → 𝔹 → Prop) . (∀(f : 𝔹) . ∃(g : 𝔹) . ground(f, g)) ∧ ¬(∃(g : 𝔹) . ∀(f : 𝔹) . ground(f, g))
~~~

**范围**　纵能找到处处成立者，它是否独立于一切视角还需另一层根据。

### 4035

反例　[`convergence_not_necessity`](../../PhilosophyLean/RelativityBooks.lean#L3754)

在每个设想情形中各处都有规范，且每个情形都可找到当地各方一致的那一条，仍无一条在所有情形所有地方都成立。

~~~text
[holds : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(w, c, n : 𝔹) . n = w] necessaryEverywhere(holds) ∧ (∀(w : 𝔹) . ∃(n : 𝔹) . ∀(c : 𝔹) . holds(w, c, n)) ∧ ¬(∃(n : 𝔹) . ∀(w, c : 𝔹) . holds(w, c, n))
~~~

**范围**　此例让一致同意哪一条随情形改换。第 99 页的全球趋同也还涉及先前走的路。

### 4036

例证　[`diverse_yet_recognizable`](../../PhilosophyLean/RelativityBooks.lean#L3764)

也可以每个情形每处都有规范，而每个情形下都没有各处共持的那一条。

~~~text
[holds : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(w, c, n : 𝔹) . n = (if w = true then c else notᵦ(c))] necessaryEverywhere(holds) ∧ (∀(w : 𝔹) . ¬(∃(n : 𝔹) . ∀(c : 𝔹) . holds(w, c, n)))
~~~

**范围**　将有规范当作能认出某种道德生活的形式标志。原书还得靠共同的人性与协调需要说明所认出的具体题材。

## 划船和合抬沙发

[第五章第 95–96 页、注 20–22](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=109>)

> move a sofa

两人抬沙发既须同速同高，又希望把事办成而不扭到腰。维勒曼说到双方都明显偏好的用力程度，还一再保留有这样一个程度的条件。

### 4037

反例　[`coordination_not_selection`](../../PhilosophyLean/RelativityBooks.lean#L998)

能有两种配合办法，无论从哪种出发，单方偏离时双方所得都更低，但一起改到第二种比第一种都好。

~~~text
(∀(u, v : 𝔹) . v ≠ u ⟶ pairBenefit(v, u) < pairBenefit(u, u) ∧ pairBenefit(u, v) < pairBenefit(u, u)) ∧ pairBenefit(false, false) < pairBenefit(true, true)
~~~

**范围**　试算同取两种水平的收益分别为 1 和 2，不合时为 0。稳定性尚未挑出显著且双方更愿取的水平。

### 4038

推论　[`joint_best_unique`](../../PhilosophyLean/RelativityBooks.lean#L3779)

若两人的严格偏好各自非对称，双方都把它排在所有不同选项之前的选项至多一个。

~~~text
∀(A : 𝒰) (pref : 𝔹 → A → A → Prop) . (∀(i : 𝔹) . asymmetric(pref(i))) ⟶ (∀(a, b : A) . jointBest(pref, a) ⟶ jointBest(pref, b) ⟶ a = b)
~~~

**范围**　没有断定存在、双方都看得出或实际会遵从。

## 相互理解范围的改进

[第五章第 97–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=110>)

> mutual interpretability

维勒曼看人们多大程度能借一套行动和反应的理由，既懂彼此又懂自身。先取便于比较的一种改进，旧有会意的情形一项不失，还能多懂一些。再让不同情形轮流优先。

### 4090

辅助引理　[`improvement_trans`](../../PhilosophyLean/RelativityBooks.lean#L212)

若第二种视角保留第一种能懂的全部情形并有所增加，第三种对第二种也如此，第三种就同样严格扩充了第一种。

~~~text
∀(o, u, v : Outlook) . Improves(o, u) ⟶ Improves(u, v) ⟶ Improves(o, v)
~~~

**范围**　用前一步新增而后一步仍保留的情形作见证。

### 4039

推论　[`path_improves`](../../PhilosophyLean/RelativityBooks.lean#L221)

在任意准许改变的规则下，循一段每步都是严格改进的非空有限行程，终点严格优于起点。

~~~text
∀(allowed : Outlook → Outlook → Prop) (o, u : Outlook) . Journey(allowed, o, u) ⟶ Improves(o, u)
~~~

**范围**　只保证首尾有改进关系。未断定按原规则可一步直达。

### 4040

推论　[`priority_order`](../../PhilosophyLean/RelativityBooks.lean#L3700)

任选一项优先看能否读懂它，平手再看整体是否严格扩充。得到的次序不自胜、可传递且保留原先所有严格改进。

~~~text
∀(k : ℕ) . extendsImprovement(priority(k))
~~~

**范围**　哪些情形优先由检验者指定，尚有可能两边都排不前。

### 4041

概念与条件　[`robust_comparison`](../../PhilosophyLean/RelativityBooks.lean#L3716)

轮遍优先项都认作改进，恰当后一视角保留全部旧理解并有所增加。

~~~text
∀(o, u : Outlook) . (∀(k : ℕ) . priority(k, o, u)) ↔ Improves(o, u)
~~~

**范围**　凡有一项旧理解失去，就可让它优先而挡住一致通过。

### 4042

推论　[`mixed_reverses`](../../PhilosophyLean/RelativityBooks.lean#L3730)

一处有所得，另一处有所失时，原比较两个方向都不成立。却可给出两套都保留旧次序的传递比较，各把不同的一方排前。

~~~text
∀(o, u : Outlook) . (∃(n : ℕ) . canInterpret(u, n) ∧ ¬canInterpret(o, n)) ⟶ (∃(n : ℕ) . canInterpret(o, n) ∧ ¬canInterpret(u, n)) ⟶ (¬Improves(o, u) ∧ ¬Improves(u, o)) ∧ (∃(r, s : Outlook → Outlook → Prop) . extendsImprovement(r) ∧ extendsImprovement(s) ∧ r(o, u) ∧ s(u, o))
~~~

**范围**　未能由包含关系判先后，不能直接记为同等。第 99 页还提醒实际差别常不易由外人辨认。

## 出发处留下的痕迹

[第五章第 98–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=111>)

> path-dependent

即便理由指向改变，给出改变之理由的仍是眼下的生活方式。下面另取一条很窄的变迁规则，每步都维持是否看重学问的旧标准，所懂情形则可增加。

### 4091

例证　[`next_stage`](../../PhilosophyLean/RelativityBooks.lean#L233)

任取对学问的态度，把能懂的范围从编号小于 n 推到小于 n＋1，就是一次维持该态度的严格改进。

~~~text
∀(b : 𝔹) (n : ℕ) . Change(preservesPractice, stage(b, n), stage(b, n + 1))
~~~

**范围**　新增一项，编号为 n，允许从空集开始。

### 4092

推论　[`iterated_change`](../../PhilosophyLean/RelativityBooks.lean#L237)

任取上述态度和自然数 n，都有一段维持该态度的行程从空范围走到第 n＋1 阶段。

~~~text
∀(b : 𝔹) (n : ℕ) . Journey(preservesPractice, stage(b, 0), stage(b, n + 1))
~~~

**范围**　每次只取有限行程，终点随 n 指定。

### 4093

推论　[`path_preserves`](../../PhilosophyLean/RelativityBooks.lean#L243)

凡每一步都维持态度的改进行程，首尾对学问的态度相同。

~~~text
∀(o, u : Outlook) . Journey(preservesPractice, o, u) ⟶ preservesPractice(o, u)
~~~

**范围**　这里只保留一项，其他特征未要求不变。

### 4043

推论　[`no_shared_destination`](../../PhilosophyLean/RelativityBooks.lean#L249)

若某终点从看重学问的空范围能照此到达，便不能从相反态度的空范围也照此到达。

~~~text
∀(u : Outlook) . Journey(preservesPractice, stage(true, 0), u) ⟶ ¬Journey(preservesPractice, stage(false, 0), u)
~~~

**范围**　共同终点要求连态度都相同。两方都能增加相同的理解，不合流靠的是特设保留条件。

## 从能懂的事出发试着改变

[第五章第 98 页、注 24，参第三章第 51 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=111>)

> social change

把一次尝试的出发处记成已懂的情形，把事后确认的所得记成新懂的情形。一条机会把这两端接在一起。这里试渐进的改变，只从可作起点的地方出发。

### 4103

辅助引理　[`one_new_test`](../../PhilosophyLean/RelativityBooks.lean#L3507)

保留原有理解并加入指定的一项，恰在原来不懂这一项时构成严格改进。

~~~text
∀(o : Outlook) (n : ℕ) . Improves(o, adjoin(o, n)) ↔ ¬canInterpret(o, n)
~~~

**范围**　同一项再加入一次不增加范围。

### 4044

概念与条件　[`trial_iff`](../../PhilosophyLean/RelativityBooks.lean#L3515)

有一次获准尝试能改进，恰当存在一条机会从已懂的项通向未懂的项。

~~~text
∀(e : Opportunities) (o : Outlook) . (∃(u : Outlook) . Change(trial(e), o, u)) ↔ frontier(e, o)
~~~

**范围**　机会关系另外给定。书中容许的剧烈变革未被这一小步条件穷尽。

### 4045

反例　[`room_without_entry`](../../PhilosophyLean/RelativityBooks.lean#L3525)

初始只懂第 0 项，范围尚有余地，也有从 1 到 2 的机会且不懂 2，仍不能成功迈出第一步。

~~~text
[o : Outlook ≔ stage(true, 1)] [e : Opportunities ≔ λ(k, n : ℕ) . k = 1 ∧ n = 2] FurtherProgress(o) ∧ e(1, 2) ∧ ¬canInterpret(o, 2) ∧ ¬(∃(u : Outlook) . Change(trial(e), o, u))
~~~

**范围**　唯一试验要求先懂 1。旁观者列得出机会，并不供给当地出发点。

### 4104

辅助引理　[`trial_sound`](../../PhilosophyLean/RelativityBooks.lean#L3570)

沿一连串成功试验走到终点，终点所懂的每一项都能由起初所懂者沿机会逐步学到。

~~~text
∀(e : Opportunities) (o, u : Outlook) . Journey(trial(e), o, u) ⟶ (∀(n : ℕ) . canInterpret(u, n) ⟶ Learnable(e, o, n))
~~~

**范围**　可学范围把原已懂的也算在内。

### 4046

概念与条件　[`learnable_iff`](../../PhilosophyLean/RelativityBooks.lean#L3586)

某一项能沿机会从已有理解逐步学得，恰当有一条容许零步的有限试验路线，到达能理解此项的视角。

~~~text
∀(e : Opportunities) (o : Outlook) (n : ℕ) . Learnable(e, o, n) ↔ (∃(u : Outlook) . afterTrials(e, o, u) ∧ canInterpret(u, n))
~~~

**范围**　重复遇到已懂者就跳过。是每项各有一条路，不保证一条有限路线学完全部。

### 4105

辅助引理　[`retains_practice`](../../PhilosophyLean/RelativityBooks.lean#L3609)

凡按上述试验作的改进行程，也是保持原有学问评价标准的改进行程。

~~~text
∀(e : Opportunities) (o, u : Outlook) . Journey(trial(e), o, u) ⟶ Journey(preservesPractice, o, u)
~~~

**范围**　保持来自每次试验只添一项的定义。

### 4047

例证　[`local_learning_no_consensus`](../../PhilosophyLean/RelativityBooks.lean#L3621)

两种态度下都可从只懂 0 起逐步学到 2，均无法一步做到，却无同一视角可从两处都到达。

~~~text
(∀(b : 𝔹) . ∃(u : Outlook) . Journey(trial(successive), stage(b, 1), u) ∧ canInterpret(u, 2) ∧ ¬(∃(v : Outlook) . Change(trial(successive), stage(b, 1), v) ∧ canInterpret(v, 2))) ∧ ¬(∃(u : Outlook) . Journey(trial(successive), stage(true, 1), u) ∧ Journey(trial(successive), stage(false, 1), u))
~~~

**范围**　可先学 1 再学 2。虽同走两步，学问评价照旧不同。

## 从别人的讲述取得新线索

[第五章第 99 页，参第 92 页与第四章第 74 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=112>)

> respective experiments

各自说明怎样理解自己的生活，听过对方再回去试。把谈话所得加在旧机会之上，就可以考察一项提醒是否真能把原来学不到的事带进来。

### 4048

概念与条件　[`dialogue_test`](../../PhilosophyLean/RelativityBooks.lean#L3648)

交谈前后最终可学的项目逐项相同，恰当从原先可学的任一项出发，所有新线索指向的仍是原先可学的项目。

~~~text
∀(e, talk : Opportunities) (o : Outlook) . (∀(n : ℕ) . Learnable(exchange(e, talk), o, n) ↔ Learnable(e, o, n)) ↔ (∀(k, n : ℕ) . Learnable(e, o, k) ⟶ talk(k, n) ⟶ Learnable(e, o, n))
~~~

**范围**　原先可学不限于眼下已知。即使终能学到的没增加，路线也可能缩短。

### 4049

例证　[`same_suggestion_different_reach`](../../PhilosophyLean/RelativityBooks.lean#L3668)

同从只懂 0 开始。原有 0 到 1 的机会时，听到 1 到 2 的线索会让原先学不到的 2 也能学到。原无机会的一方添上同一线索，所能学到的全不变。

~~~text
[first : Opportunities ≔ λ(k, n : ℕ) . k = 0 ∧ n = 1] [talk : Opportunities ≔ λ(k, n : ℕ) . k = 1 ∧ n = 2] [empty : Opportunities ≔ λ(x, x′ : ℕ) . ⊥] [o : Outlook ≔ stage(true, 1)] ¬Learnable(first, o, 2) ∧ Learnable(exchange(first, talk), o, 2) ∧ (∀(n : ℕ) . Learnable(exchange(empty, talk), o, n) ↔ Learnable(empty, o, n))
~~~

**范围**　谈话的内容相同，能接上它的先前经验各异。

## 自我表象里的此人和此念

[第六章第 103–104 页，尤注 4–5，参第 107、111 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=116>)

> this very thought

维勒曼着眼于这样一种客观的自我表象，思考者在世界中把自己表象成正在有此念者，注 4 又强调对这一念本身的回指。他从一些典型活动寻找这些活动共需的能力，明说所举功能没有列尽。

### 4050

反例　[`same_thinker`](../../PhilosophyLean/RelativityBooks.lean#L5338)

两念可归于同一主体。每念指自己与两念彼此指涉，追任意多步所得主体相同，后一法却每步都换念头、两步才回到原念。

~~~text
∃(owner, aboutThought : 𝔹 → 𝔹) . (∀(t : 𝔹) (n : ℕ) . owner(mentions(id, t, n)) = owner(mentions(aboutThought, t, n))) ∧ (∀(t : 𝔹) . aboutThought(t) ≠ t) ∧ (∀(t : 𝔹) . aboutThought(aboutThought(t)) = t)
~~~

**范围**　同一主体不足以辨明究竟回指什么。只记录指涉去向。

### 4051

概念与条件　[`function_test`](../../PhilosophyLean/RelativityBooks.lean#L5359)

能凭所列功能给出不因多具功能而失格的人格判准，恰当凡拥有某位人格者全部登记功能者也都有人格。

~~~text
∀(P, F : 𝒰) (has : P → F → Prop) (person : P → Prop) . classifies(has, person) ↔ (∀(p, q : P) . person(p) ⟶ includesAll(has(p), has(q)) ⟶ person(q))
~~~

**范围**　判准须重现先给定的人格判断。能归类尚未说明人格怎样由这些功能构成。

### 4052

推论　[`no_display`](../../PhilosophyLean/RelativityBooks.lean#L5377)

若两例均未表现任何登记功能，其中一例有能力另一例没有，则靠同表同判的功能测验不能准确认出这种能力。

~~~text
∀(P, F : 𝒰) (has : P → F → Prop) (capacity : P → Prop) (x, y : P) . capacity(x) ⟶ ¬capacity(y) ⟶ (∀(f : F) . ¬has(x, f)) ⟶ (∀(f : F) . ¬has(y, f)) ⟶ ¬(∃(test : (F → Prop) → Prop) . (∀(a, b : F → Prop) . (∀(f : F) . a(f) ↔ b(f)) ⟶ (test(a) ↔ test(b))) ∧ (∀(p : P) . capacity(p) ↔ test(has(p))))
~~~

**范围**　忘我时仍可有第一人称经验。暂时没显出客观的自我觉察，不足以判作无此能力。

## 挂画的计划与口试的应答

[第六章第 104–107 页，注 6–14](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=117>)

> hang a picture

要挂画、要画挂起来、要跟对方一起挂，分别规定了谁在行动。作者还要求行动受这一计划引导，并在注 8 限定未来的开放只是在认识上说。口试中考官请应试者说大声些，又牵涉怎样认出这句话是冲着自己说的。

### 4099

推论　[`hangingTogether`](../../PhilosophyLean/RelativityBooks.lean#L2270)

你我有别，计划 p 是你我一起挂画。若每个一起挂画的计划都把共同挂画的各方列为挂画者，p 就把我列入，也把一位有别于我的人列入，因而也包含有人挂画。

~~~text
∀(P, A : 𝒰) (hangsIn : P → A → Prop) (jointly : P → A → A → Prop) (me, you : A) (p : P) . me ≠ you ⟶ jointly(p,me,you) ⟶ (∀(q : P) (a, b : A) . jointly(q,a,b) ⟶ hangsIn(q,a) ∧ hangsIn(q,b)) ⟶ hangsIn(p,me) ∧ (∃(x : A) . hangsIn(p,x) ∧ x ≠ me) ∧ (∃(x : A) . hangsIn(p,x))
~~~

**范围**　公式取「你我一起挂」向「我参与挂」和「有人挂」的推演。hangsIn 记计划里写进的行动者，未断言后来挂成了，也未把「我挂」限为独自挂。

### 4053

推论　[`planGuidesFuture`](../../PhilosophyLean/RelativityBooks.lean#L2283)

挂画和卖画的计划表象了不同的未来。若各计划都能引导行动而实现所表象的未来，这种可能性又容许该计划的表象为真，则各自都有可能为真，不存在一个未来是一切可能为真的计划都须表象的。

~~~text
∀(P, F : 𝒰) (represents : P → F) (canGuide : P → F → Prop) (canBeCorrect : P → Prop) (hang, sell : P) . represents(hang) ≠ represents(sell) ⟶ canGuide(hang,represents(hang)) ⟶ canGuide(sell,represents(sell)) ⟶ (∀(p : P) . canGuide(p,represents(p)) ⟶ canBeCorrect(p)) ⟶ canBeCorrect(hang) ∧ canBeCorrect(sell) ∧ ¬(∃(f : F) . ∀(p : P) . canBeCorrect(p) ⟶ represents(p) = f)
~~~

**范围**　canGuide 指依该计划而促成所想的结果。两个可能分别成立。第 105 页说计划在多数场合奏效，注 8 把这里的开放限定在计划者的认识上。

### 4054

推论　[`tellingRecognised`](../../PhilosophyLean/RelativityBooks.lean#L2299)

若告知须有让听者通过认出该意向而相信所告之事的意向，这种意向中既表象自己是说话者，又表象这项意向本身，而前一层须有客观的自我构想，则告知时有这种构想，也有一项包括其自身在内的上述意向。

~~~text
∀(U, I : 𝒰) (tells, conceivesSelf : U → Prop) (aimsByRecognition, representsSpeaker, representsItself : U → I → Prop) . (∀(u : U) . tells(u) ⟶ (∃(i : I) . aimsByRecognition(u,i))) ⟶ (∀(u : U) (i : I) . aimsByRecognition(u,i) ⟶ representsSpeaker(u,i) ∧ representsItself(u,i)) ⟶ (∀(u : U) (i : I) . representsSpeaker(u,i) ⟶ conceivesSelf(u)) ⟶ (∀(u : U) . tells(u) ⟶ conceivesSelf(u) ∧ (∃(i : I) . aimsByRecognition(u,i) ∧ representsItself(u,i)))
~~~

**范围**　听者相信所告之事是说话者所求，是否实现另论。注 13 说明维勒曼在告知时采用这项分析，有些断言并无要对方相信的意向。

## 可以一再展开的共同意向

[第六章第 108–109 页、注 15，参第四章第 69–70 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=121>)

> incompletable contents

地铁乘客彼此避开目光，以对方也有相应意向为条件。书中拿转售仍须附带类似条件的出版声明比拟这种回指。以下先检验用有限层级安排相互引用，再另算关于意向的共同知识。

### 4055

推论　[`no_decreasing_rank`](../../PhilosophyLean/RelativityBooks.lean#L2401)

给两方各派一个自然数层级，无法让每方指到另一方时层级都严格下降。

~~~text
¬(∃(rank : 𝔹 → ℕ) . ∀(i : 𝔹) . rank(notᵦ(i)) < rank(i))
~~~

**范围**　两次就会要求同一数小于自身。失败的是严格递降的表示法。

### 4056

概念与条件　[`all_depths`](../../PhilosophyLean/RelativityBooks.lean#L2318)

从当前事实起，每层再要求双方各自可达处具备上一层。每个有限层都成立，等价于沿任何有限换位路径都保持该事实。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (p : W → Prop) (w : W) . (∀(n : ℕ) . depth(r, p, n, w)) ↔ common(r, w, p)
~~~

**范围**　用可达性解释共同知识。没有要求形成意向者实际完成无穷次推理。

### 4100

辅助引理　[`pair_information`](../../PhilosophyLean/RelativityBooks.lean#L2345)

两人轮流把相邻编号归在一起时，每个人自己的不可分辨关系都自反、对称且传递。

~~~text
∀(i : 𝔹) . (∀(x : ℕ) . adjacent(i, x, x)) ∧ (∀(x, y : ℕ) . adjacent(i, x, y) ⟶ adjacent(i, y, x)) ∧ transitive(adjacent(i))
~~~

**范围**　甲配 0 与 1、2 与 3，依此类推。乙从 1 与 2 起，留下 0 单独成类。

### 4059

反例　[`no_fixed_cutoff`](../../PhilosophyLean/RelativityBooks.lean#L2370)

任给层数 n，从 0 出发，对「位置不超过 n」的检验可通过第 n 层，仍没有共同知识。

~~~text
∀(n : ℕ) . depth(adjacent, λ(x : ℕ) . x ≤ n, n, 0) ∧ ¬common(adjacent, 0, λ(x : ℕ) . x ≤ n)
~~~

**范围**　再走一步能到 n＋1。随着指定层数改变的是待检验的条件。

## 博物馆里并肩看画

[第六章第 109–110 页，尤第 109 页注 16](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=122>)

> viewing a painting

看画者也许只看见邻人站在画前，连他是在看画还是读标签也分不清。共同观看时，自己所见还包括画正由对方与自己同看。对方移开眼睛，画面色形未必变，经验所表象的关系却会变。

### 4057

概念与条件　[`joint_criterion`](../../PhilosophyLean/RelativityBooks.lean#L283)

在这个画廊模型中，各自开始、交替展开任意有限层都满足，恰当双方都看画，且都认出对方也看见自己在看。

~~~text
∀(g : Gallery) . joint(g) ↔ (∀(i : 𝔹) . seesPainting(g, i) ∧ seesOtherLookingBack(g, i))
~~~

**范围**　每层复用两人的同一组观察事实。故特别简短，前述任意换位模型并无这一简化。

### 4058

例证　[`side_by_side`](../../PhilosophyLean/RelativityBooks.lean#L293)

双方都看同一幅画，仍可没有共同观看。

~~~text
∃(g : Gallery) . (∀(i : 𝔹) . seesPainting(g, i)) ∧ ¬joint(g)
~~~

**范围**　例中只有一方认出对方的回看。

### 4101

概念与条件　[`both_gazes`](../../PhilosophyLean/RelativityBooks.lean#L2411)

若各自观看由各自视线确定，对对方观看的识别又完全透明，共同观看恰当两道视线都还在画上。

~~~text
∀(gaze : 𝔹 → 𝔹) . joint(gallery(gaze)) ↔ gaze(false) = true ∧ gaze(true) = true
~~~

**范围**　透明性出自特设的画廊构造，解释了这里为何可以省掉另查识别的一步。

### 4060

例证　[`unchanged_field_changed_relation`](../../PhilosophyLean/RelativityBooks.lean#L2421)

能固定第一人的视线与一项视野记录，在两种视线配置中一次共同看画，一次没有。

~~~text
∃(field : (𝔹 → 𝔹) → 𝔹) (a, b : 𝔹 → 𝔹) . field(a) = field(b) ∧ a(false) = b(false) ∧ joint(gallery(a)) ∧ ¬joint(gallery(b))
~~~

**范围**　证明让视野记录只依第一人的视线。它表示色形可不变的可能，未模拟实际视觉。

## 独处、自伴与孤寂

[第六章第 107、110–111、115–117 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=123>)

> keeping oneself company

从孩子能在别人在场时独自玩，到躺在楼上知道楼下轻声交谈的父母惦记自己，维勒曼沿温尼科特的观察说明自伴。能独处也仍可能想有更多人相伴。书中以这些反应追索人们看重的人格能力。

### 4061

例证　[`attention_and_company`](../../PhilosophyLean/RelativityBooks.lean#L2441)

可以有三种独自看落日的状态，都有经验而没把注意集中在自己身上。沉浸者不自伴，其余两种都自伴，只有其中一种还想有人相伴。

~~~text
∃(absorbed, solitary, lonely : Sunset) . (∀(x : Sunset) . x = absorbed ∨ x = solitary ∨ x = lonely ⟶ experiencing(x) = true ∧ alone(x) = true ∧ selfFocused(x) = false) ∧ ¬ownCompany(absorbed) ∧ ownCompany(solitary) ∧ ownCompany(lonely) ∧ wantsMoreCompany(solitary) = false ∧ wantsMoreCompany(lonely) = true
~~~

**范围**　模型以有反身觉察配合独自经验表示自伴，未给孤寂下充要定义。

### 4062

反例　[`valuation_needs_a_bridge`](../../PhilosophyLean/RelativityBooks.lean#L2455)

相伴必有相伴能力时，可让看重实际相伴和看重能力的评价在所列事例中完全相合。二者俱有者获肯定，俱无者不获肯定，到了有能力而未相伴的一格，两评价可以不同。

~~~text
∃(ability, companionship : 𝔹 → 𝔹) (valueFunction, valueCapacity : 𝔹 → 𝔹 → 𝔹) . (∀(x : 𝔹) . companionship(x) = true ⟶ ability(x) = true) ∧ (∀(x : 𝔹) . valueFunction(ability(x), companionship(x)) = valueCapacity(ability(x), companionship(x))) ∧ valueFunction(true, true) = true ∧ valueFunction(false, false) = false ∧ valueFunction(true, false) ≠ valueCapacity(true, false)
~~~

**范围**　先选事例令能力与相伴恰同现，再比较没有显出的差别。书中独行者仍可有这种能力。

### 4063

推论　[`capacity_and_use`](../../PhilosophyLean/RelativityBooks.lean#L5406)

若结伴、自伴、保留机会都需要相应能力，以三者得一为目标的计划就都要求保有能力。反向对所有计划成立，恰当有能力总有三者之一。

~~~text
∀(X : 𝒰) (v : Company(X)) . (∀(p : X → Prop) . aims(p, byUse(v)) ⟶ aims(p, capable(v))) ∧ ((∀(p : X → Prop) . aims(p, capable(v)) ⟶ aims(p, byUse(v))) ↔ (∀(x : X) . capable(v, x) ⟶ byUse(v, x)))
~~~

**范围**　只用计划的成功条件理解珍视的一层含义。没有把情感化约为计划。

### 4064

概念与条件　[`distinguish_value`](../../PhilosophyLean/RelativityBooks.lean#L5419)

若结伴和自伴都可判定，则在观察到的各例中有能力与三种用途之一等价，恰当其中有能力而既未结伴也未自伴者都仍有机会。

~~~text
∀(X : 𝒰) (v : Company(X)) (seen : X → Prop) (inst : DecidablePred(withOther(v))) (inst′ : DecidablePred(withSelf(v))) . (∀(x : X) . seen(x) ⟶ (capable(v, x) ↔ byUse(v, x))) ↔ (∀(x : X) . seen(x) ⟶ capable(v, x) ⟶ ¬withOther(v, x) ⟶ ¬withSelf(v, x) ⟶ prospects(v, x))
~~~

**范围**　必须还能分清是否留有机会，单添几个独处例未必分得出两种评价。

### 4065

例证　[`solitary_evidence`](../../PhilosophyLean/RelativityBooks.lean#L5447)

独处一例没有同伴却能自伴。除能力仍在而无从运用的一例外，有能力均等价于三项用途得一。但存在只求能力而未要求有用途的计划。

~~~text
¬withOther(visits, solitary) ∧ withSelf(visits, solitary) ∧ (∀(c : Case) . c ≠ barred ⟶ (capable(visits, c) ↔ byUse(visits, c))) ∧ (∃(plan : Case → Prop) . aims(plan, capable(visits)) ∧ ¬aims(plan, byUse(visits)))
~~~

**范围**　用最后这一例构造单项计划。现实中能否把能力和一切机会如此分离须另查。

## 珍视人格和可辨的道德区分

[第六章第 101–102、117 页及注 28，对读第五章第 96 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=130>)

> moral black holes

维勒曼认为，若得自发协调，人们会偏向适宜珍视人格的生活，其中全然没有可辨道德区分的情形不大可能。先用等权样本中的多数模拟这句话，再与前章有关必然遍在的表述逐项核对。

### 4066

推论　[`sufficient_link`](../../PhilosophyLean/RelativityBooks.lean#L2479)

若适宜珍视人格的例子过半，且其中没有一例缺少可辨的道德区分，则有这种区分的例子也过半。

~~~text
∀(s : Cases) . hospitableMajority(s) ⟶ openDark(s) = 0 ⟶ moralMajority(s)
~~~

**范围**　过半的门槛和每一有利例都能通到道德区分的假设是试算所加。

### 4067

反例　[`frequency_not_necessity`](../../PhilosophyLean/RelativityBooks.lean#L2490)

两份各四例的表里，都有三例适宜珍视人格，一份有道德区分的过半，另一份不过半。前一份仍有一例两项俱无。

~~~text
[a : Cases ≔ mk(3, 0, 0, 1)] [b : Cases ≔ mk(1, 2, 0, 1)] hospitableMajority(a) ∧ hospitableMajority(b) ∧ moralMajority(a) ∧ ¬moralMajority(b) ∧ 0 < closedDark(a)
~~~

**范围**　第一份有三例具备道德区分，第二份只有一例。数据为构例，未作频率调查。

### 4068

概念与条件　[`remaining_cases`](../../PhilosophyLean/RelativityBooks.lean#L3787)

若自由协调且有共同首选就都照此做，照共同首选做又保证有可辨道德，则一切情形各地都有可辨道德，等价于非自由者与自由却无共同首选者也全都具备。

~~~text
∀(C, W, N, A : 𝒰) (holds : W → C → N → Prop) (free : W → C → Prop) (pref : W → C → 𝔹 → A → A → Prop) (act : W → C → 𝔹 → A) . (∀(w : W) (c : C) (a : A) . free(w, c) ⟶ jointBest(pref(w, c), a) ⟶ (∀(i : 𝔹) . act(w, c, i) = a)) ⟶ (∀(w : W) (c : C) (a : A) . jointBest(pref(w, c), a) ⟶ (∀(i : 𝔹) . act(w, c, i) = a) ⟶ recognizable(holds, w, c)) ⟶ (necessaryEverywhere(holds) ↔ (∀(w : W) (c : C) . ¬free(w, c) ⟶ recognizable(holds, w, c)) ∧ (∀(w : W) (c : C) . free(w, c) ⟶ ¬(∃(a : A) . jointBest(pref(w, c), a)) ⟶ recognizable(holds, w, c)))
~~~

**范围**　把两条倾向都加强为保证，才可先处理有共同首选的自由情形。

### 4069

反例　[`free_cases_insufficient`](../../PhilosophyLean/RelativityBooks.lean#L3808)

在这张二值表中，真是共同首选。凡协调自由之处，若某项是共同首选，人人都照此行动。凡有共同首选且人人照此行动之处，就有可辨的道德。因此凡自由处都有可辨的道德，却并非每种情形各地都具备。

~~~text
[holds : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(w, c, n : 𝔹) . w = true ∧ n = true] [free : 𝔹 → 𝔹 → Prop ≔ λ(w, c : 𝔹) . w = true] [pref : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(i, a, b : 𝔹) . a = true ∧ b = false] [act : 𝔹 → 𝔹 → 𝔹 → 𝔹 ≔ λ(w, c, i : 𝔹) . w] jointBest(pref, true) ∧ (∀(w, c, a : 𝔹) . free(w, c) ⟶ jointBest(pref, a) ⟶ (∀(i : 𝔹) . act(w, c, i) = a)) ∧ (∀(w, c, a : 𝔹) . jointBest(pref, a) ⟶ (∀(i : 𝔹) . act(w, c, i) = a) ⟶ recognizable(holds, w, c)) ∧ (∀(w, c : 𝔹) . free(w, c) ⟶ recognizable(holds, w, c)) ∧ ¬necessaryEverywhere(holds)
~~~

**范围**　例中受制者未照共同首选做。此例没有断定凡受制都丧失道德区分。

## 百万年以后与持续百万年

[第七章第 119–122 页，注 1–2](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=133>)

> million-year-long fact

纳格尔把百万年后的看法反转过来。维勒曼设想这篇文章到时还有人读，眼下使他高兴的会是文字流传之久。谈到演说例时，他又把已经知道提案通过却继续发言的情形加进来。

### 4070

例证　[`interval_not_remote_state`](../../PhilosophyLean/RelativityBooks.lean#L2512)

在只看评价时刻是否是所谈起点或终点的规则下，单说现在与单说远期彼此无涉，起于现在延至远期的事却同现在相关。

~~~text
¬relevantAt(remote, now, now) ∧ ¬relevantAt(now, remote, remote) ∧ relevantAt(now, now, remote)
~~~

**范围**　把一段延续当作与两端有关的事实。未声称任何长久存在的东西都重要。

### 4071

例证　[`simultaneous_not_alternating`](../../PhilosophyLean/RelativityBooks.lean#L2526)

存在一段有过认真投入的历程，以及两种记录认出问题的方式。一种记录至少有一次认出，却从不与投入同时发生。另一种记录至少有一次认出与投入同时发生。

~~~text
∃(p, first, later : ℕ → Prop) . (∃(t : ℕ) . p(t)) ∧ (∃(t : ℕ) . later(t)) ∧ ¬collision(p, later) ∧ collision(p, first)
~~~

**范围**　证明取第 0、1 刻投入。一种记录从第 2 刻起认出，另一种从第 1 刻起认出。命题本身只比较是否重叠，两种记录孰先孰后要另加时间条件。

## 选择范围与理由的终点

[第七章第 122–126 页，注 3–5，参第六章第 112–114 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=135>)

> one to ten

任取一到十中的一个数，划定了可取的范围，并未指定有哪一个才对。由此维勒曼分辨无根据与有待说明，再回到人类构造为何能让追问停止，和纳格尔所说生活样态的特殊性。

### 4072

例证　[`two_kinds_of_baselessness`](../../PhilosophyLean/RelativityBooks.lean#L2551)

同是十个选项一概没有交出根据。一种情形下每项都没有欠下解释，另一种情形下每项都欠解释。

~~~text
∃(free, assessed : Justification(Fin(10))) . (∀(x : Fin(10)) . ¬supplied(free, x) ∧ ¬supplied(assessed, x)) ∧ (∀(x : Fin(10)) . ¬challenge(free, x) ∧ challenge(assessed, x))
~~~

**范围**　差别在要求说明是否适用。十个编号只代表获准挑选的选项。

### 4073

推论　[`stopping_without_a_gap`](../../PhilosophyLean/RelativityBooks.lean#L2544)

若凡要求给根据处皆已给出，而止点没有给出根据，则止点无此要求，处处都没有未满足的要求，但确有未给根据之项。

~~~text
∀(A : 𝒰) (j : Justification(A)) . (∀(x : A) . required(j, x) ⟶ supplied(j, x)) ⟶ (∀(stop : A) . ¬supplied(j, stop) ⟶ ¬required(j, stop) ∧ (∀(x : A) . ¬challenge(j, x)) ∧ (∃(x : A) . ¬supplied(j, x)))
~~~

**范围**　前提已假定一切要求得到满足。人的实际构造何以令人知足由原文讨论。

### 4074

例证　[`particular_and_peculiar`](../../PhilosophyLean/RelativityBooks.lean#L2560)

两项本来有别，粗看特征相同，细看可逐项分辨，却没有一个细分特征被判为古怪。

~~~text
∃(coarse, fine : 𝔹 → 𝔹) (odd : 𝔹 → Prop) . false ≠ true ∧ coarse(false) = coarse(true) ∧ (∀(x, y : 𝔹) . fine(x) = fine(y) ⟶ x = y) ∧ (∀(x : 𝔹) . ¬odd(fine(x)))
~~~

**范围**　把个体有别、凭某种性状可辨和感到奇特分开。作者还要看严肃追求中是否含有超出特殊性的抱负。

## 不同道德所做的事和继续改进的余地

[第七章第 126–127 页，回看第一章第 3 页、第五章第 97–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=140>)

> common function

维勒曼提出，既然称为道德，也许各地道德有共同功能，因而各可把自己的事情做得更好。第一章讲家族相似。这里分开检验两两相似、共同功能与仍可改进，沿用前章相互理解的读法。

### 4075

反例　[`family_need_not_supply_function`](../../PhilosophyLean/RelativityBooks.lean#L2575)

三种生活每两种都能找到共具的一项特征，却没有一项三者共具。

~~~text
(∀(x, y : Way) . ∃(f : Way) . shares(x, f) ∧ shares(y, f)) ∧ ¬(∃(f : Way) . ∀(x : Way) . shares(x, f))
~~~

**范围**　各缺一项即可。若要据社会交往说明共同功能，还得用第五章另给的理由。

### 4076

例证　[`progress_without_consensus`](../../PhilosophyLean/RelativityBooks.lean#L306)

任一正阶段，两条路径都比各自开端多懂一些，两方逐项能懂的相同且都还可改进。征引在一方是敬佩理由，在另一方却不是。

~~~text
∀(n : ℕ) . [l : Outlook ≔ stage(true, n + 1)] [r : Outlook ≔ stage(false, n + 1)] Improves(stage(true, 0), l) ∧ Improves(stage(false, 0), r) ∧ (∀(i : ℕ) . canInterpret(l, i) ↔ canInterpret(r, i)) ∧ FurtherProgress(l) ∧ FurtherProgress(r) ∧ supportsAdmiration(l, cited) ∧ ¬supportsAdmiration(r, cited)
~~~

**范围**　每个有限阶段都留有下一项。持续差异源于保留评价标准的试算约定。

### 4077

反例　[`common_function_no_room`](../../PhilosophyLean/RelativityBooks.lean#L258)

两种视角可有不同的学问评价而所懂逐项相同，并且任何视角都不能再严格扩充其中任何一方。

~~~text
∃(o, u : Outlook) . appreciatesScholarship(o) ≠ appreciatesScholarship(u) ∧ (∀(i : ℕ) . canInterpret(o, i) ↔ canInterpret(u, i)) ∧ ¬(∃(v : Outlook) . Improves(o, v)) ∧ ¬(∃(v : Outlook) . Improves(u, v))
~~~

**范围**　两边都取已经全懂。共同用一把尺度仍可到顶。

### 4078

概念与条件　[`progress_iff_room`](../../PhilosophyLean/RelativityBooks.lean#L2602)

若只要求保留学问评价、严格扩充所懂，则还有进步可能当且仅当有至少一项尚不懂。

~~~text
∀(o : Outlook) . FurtherProgress(o) ↔ room(o)
~~~

**范围**　可把缺的一项直接加入。这一步没有要求交代从现状怎样走得到。

### 4079

反例　[`too_strong_a_starting_constraint`](../../PhilosophyLean/RelativityBooks.lean#L2611)

可有视角尚有空缺，按上一条确能改进。但若要求新视角的一切资源在旧处都已可用，就没有一次合格改进。

~~~text
∃(o : Outlook) . room(o) ∧ FurtherProgress(o) ∧ ¬(∃(u : Outlook) . Change(AvailableFrom, o, u))
~~~

**范围**　第 98 页要求当下能理解改变的理由。预先掌握一切所得比这更严。

## 相信还有进步的可能

[第七章第 127 页前半，参第五章第 98–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=140>)

> possibility of progress

这一页先把相信进步可能说成足以认真对待道德的条件。将仍视为可能的情形逐个列出，就能把实际上有余地、相信有余地、还相信有着手之处分别检查。

### 4102

概念与条件　[`belief_test`](../../PhilosophyLean/RelativityBooks.lean#L2625)

相信还可进步，恰当仍视为可能的视角至少一个，并且每个都有尚不懂的事。

~~~text
∀(live : Outlook → Prop) . believesProgress(live) ↔ (∃(o : Outlook) . live(o)) ∧ (∀(o : Outlook) . live(o) ⟶ room(o))
~~~

**范围**　信念取可能范围非空且所信处处成立。进步取 4078 的宽读法。

### 4080

例证　[`room_and_belief_come_apart`](../../PhilosophyLean/RelativityBooks.lean#L2633)

有一个仍可改进的实际起点和两套都含它的可能范围，第一套支持相信能进步，第二套不支持。另有一个已无改进余地的视角，第一套将它排除。

~~~text
∃(actual, full : Outlook) (narrow, wide : Outlook → Prop) . FurtherProgress(actual) ∧ narrow(actual) ∧ wide(actual) ∧ believesProgress(narrow) ∧ ¬believesProgress(wide) ∧ ¬FurtherProgress(full) ∧ ¬narrow(full)
~~~

**范围**　例中较宽的一套还考虑已经全懂的情形。实际能改进与相信能改进可分别成立。

### 4081

推论　[`seriousness_without_a_single_standard`](../../PhilosophyLean/RelativityBooks.lean#L2655)

若相信进步可能就足以认真对待道德，则把两种同一正阶段视角当作尚可能者时，可以有这种认真。两者能懂的逐项相同，对征引的评价仍不同。

~~~text
∀(serious : (Outlook → Prop) → Prop) . (∀(live : Outlook → Prop) . believesProgress(live) ⟶ serious(live)) ⟶ (∀(n : ℕ) . [l : Outlook ≔ stage(true, n + 1)] [r : Outlook ≔ stage(false, n + 1)] [live : Outlook → Prop ≔ λ(o : Outlook) . o = l ∨ o = r] serious(live) ∧ (∀(i : ℕ) . canInterpret(l, i) ↔ canInterpret(r, i)) ∧ supportsAdmiration(l, cited) ∧ ¬supportsAdmiration(r, cited))
~~~

**范围**　认真来自作者的充分条件，前面各条只提供这项信念的对象。

### 4082

推论　[`stronger_belief`](../../PhilosophyLean/RelativityBooks.lean#L3843)

相信每个可能起点都有旧有理解可接上一项尚不懂的事，就相信还可进步。

~~~text
∀(e : Opportunities) (live : Outlook → Prop) . believesOpening(e, live) ⟶ believesProgress(live)
~~~

**范围**　由机会找到未懂项。仅知有未懂项未必能找出机会，参 4045。

## 已有的进步与继续改进的决心

[第七章第 127 页后半，对读第一章第 4 页、第五章第 98–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=140>)

> progress to date

末段还说到把已有道德看成迄今进步所成，并立志继续。先在只能从当前项目学下一项的例子里找起点，再把认可已有进步和决意着手写成一个较具体的充分事例。

### 4106

辅助引理　[`last_known`](../../PhilosophyLean/RelativityBooks.lean#L3851)

恰已懂编号 0 到 n 的各项时，能从它走到新项的旧项恰是 n。

~~~text
∀(b : 𝔹) (n, k : ℕ) . opening(successive, stage(b, n + 1), k) ↔ k = n
~~~

**范围**　从更早一项只能走到已懂者。此处把机会限为紧邻后继。

### 4107

例证　[`possible_from_either`](../../PhilosophyLean/RelativityBooks.lean#L3867)

若尚可能一处只懂 0，另一处还懂 1，就可以相信总有着手处。

~~~text
believesOpening(successive, twoStarts)
~~~

**范围**　两种起点各有所接，选出的旧项可以不同。

### 4083

反例　[`belief_without_uniform_plan`](../../PhilosophyLean/RelativityBooks.lean#L3889)

这两处都支持相信能改进，也都支持相信有着手处。若得到的线索完全一样，便没有能在两处都奏效的选点方案。

~~~text
believesProgress(twoStarts) ∧ believesOpening(successive, twoStarts) ∧ ¬planFrom(successive, twoStarts, λ(x : Outlook) . ⋆)
~~~

**范围**　一个须从 0 走，一个须从 1 走。先分情形找办法与先定一个通用办法不同。

### 4084

概念与条件　[`plan_iff_distinguish`](../../PhilosophyLean/RelativityBooks.lean#L3876)

线索可判等时，能凭它在这两个起点间选对出发项，恰当两处给出的线索有别。

~~~text
∀(T : 𝒰) (inst : DecidableEq(T)) (cue : Outlook → T) . planFrom(successive, twoStarts, cue) ↔ cue(stage(true, 1)) ≠ cue(stage(true, 2))
~~~

**范围**　这里所需只是选中开始的地方，未规定要事先描述整个改革结果。

### 4085

例证　[`undertake_or_defer`](../../PhilosophyLean/RelativityBooks.lean#L3913)

改取两种评价有别、都只懂 0 的视角。无论打算如何都有机会信念。对任一打算，构成这里所说的积极承担，当且仅当已决意从 0 入手。

~~~text
(∀(a : Option(ℕ)) . believesOpening(successive, live(outlookOnProgress(a)))) ∧ (∀(a : Option(ℕ)) . engaged(outlookOnProgress(a)) ↔ a = some(0))
~~~

**范围**　还要求在每种可能情形中都认可一段已经走过的改进。未落实到方案的志向可以比此宽。

### 4086

推论　[`compatibility_needs_less`](../../PhilosophyLean/RelativityBooks.lean#L3936)

凡把上述承担视作足够认真的解释，都能给出一个认真且相信进步可能、仍容纳相反学问评价的事例。另有满足此充分条件的解释，不能从相信进步可能一概推出认真。

~~~text
(∀(serious : Resolution → Prop) . (∀(r : Resolution) . engaged(r) ⟶ serious(r)) ⟶ (∃(r : Resolution) . serious(r) ∧ believesProgress(live(r)) ∧ (∃(o, u : Outlook) . live(r, o) ∧ live(r, u) ∧ supportsAdmiration(o, cited) ∧ ¬supportsAdmiration(u, cited)))) ∧ (∃(serious : Resolution → Prop) . (∀(r : Resolution) . engaged(r) ⟶ serious(r)) ∧ ¬(∀(r : Resolution) . believesProgress(live(r)) ⟶ serious(r)))
~~~

**范围**　后一例把认真限定到这种承担。它检验两种说法的逻辑关系，没有裁定现实中哪位行动者不认真。
