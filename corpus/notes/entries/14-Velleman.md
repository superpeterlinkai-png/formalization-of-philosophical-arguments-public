# 维勒曼　逐条核读

[著述与体系](../../systems/Velleman.md) · [总目](../README.md) · [数据](../readings/14-Velleman.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 地方风习的约束力与道德题材

[2015 年增订第二版，第一章第 1–3 页、注 2，参第五章第 76–77 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=14>)

> subject matter

维勒曼要说明多种道德何以可能各在当地有效。他暂把因近居而不得不经常交往的人们称为共同体。地方道德要约束不怕制裁、不想合群的成员。各地的道德还要有相认的题材，尽管他们对一项具体选择未必谈得上赞成或反对。

### 3951

推论　[`extrinsic_motives_insufficient`](../../PhilosophyLean/RelativityBooks.lean#L820)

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

推论　[`shared_theme_without_clash`](../../PhilosophyLean/RelativityBooks.lean#L832)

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

推论　[`woundNeedsSettlement`](../../PhilosophyLean/RelativityBooks.lean#L845)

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

推论　[`intelligibleSpam`](../../PhilosophyLean/RelativityBooks.lean#L45)

若显出参与相互理解的消息也显出发信者自觉在参与，又有一条可懂的消息没有显出这种自觉，就有可懂的消息没有显出参与相互理解。可懂本身不保证显示这种参与。

~~~text
∀(M : 𝒰) (intelligible, showsAwareness, inExchange : M → Prop) . (∀(m : M) . inExchange(m) ⟶ showsAwareness(m)) ⟶ (∃(m : M) . intelligible(m) ∧ ¬showsAwareness(m)) ⟶ (∃(m : M) . intelligible(m) ∧ ¬inExchange(m)) ∧ ¬(∀(m : M) . intelligible(m) ⟶ inExchange(m))
~~~

**范围**　维勒曼举垃圾消息。这里考察通讯中显出的迹象，暂不推论发信者实际上怎样想。

### 3956

推论　[`deliberationOnScreen`](../../PhilosophyLean/RelativityBooks.lean#L858)

若有一幕显出盘算而还不显得真在想，又有一幕显得真在想且像是觉察到自己的状态，则显出盘算尚不足以使角色显得真在想。可取相异的两幕，一幕显出盘算，另一幕显得真在想且有这份自觉。

~~~text
∀(S : 𝒰) (showsDeliberation, seemsToThink, seemsAware : S → Prop) . (∃(s : S) . showsDeliberation(s) ∧ ¬seemsToThink(s)) ⟶ (∃(s : S) . seemsToThink(s) ∧ seemsAware(s)) ⟶ ¬(∀(s : S) . showsDeliberation(s) ⟶ seemsToThink(s)) ∧ (∃(x, y : S) . x ≠ y ∧ showsDeliberation(x) ∧ seemsToThink(y) ∧ seemsAware(y))
~~~

**范围**　两幕都见于维勒曼转引的动画师回忆。「真在想」指观感。把狗朝镜头哼一声解作自觉的表现，是维勒曼的解释。

### 3957

推论　[`adaptingWhatIsSaid`](../../PhilosophyLean/RelativityBooks.lean#L4348)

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

推论　[`lookingAroundCorner`](../../PhilosophyLean/RelativityBooks.lean#L4307)

若看见拐角那边须有化身转身去看的动作，化身这样转又须玩家给出能促成该动作的输入，则凡玩家得以看见的这类场合，都有一次转身和玩家促成它的输入。

~~~text
∀(S, I, M : 𝒰) (sees : S → Prop) (turns : S → M → Prop) (supplies : S → I → Prop) (moves : I → M → Prop) . (∀(s : S) . sees(s) ⟶ (∃(m : M) . turns(s,m))) ⟶ (∀(s : S) (m : M) . turns(s,m) ⟶ (∃(i : I) . supplies(s,i) ∧ moves(i,m))) ⟶ (∀(s : S) . sees(s) ⟶ (∃(m : M) (i : I) . turns(s,m) ∧ supplies(s,i) ∧ moves(i,m)))
~~~

**范围**　依第 7 页注 3 所限的游戏取例。第 8 页注 5 说视点有时稍在化身的后上方。这里无需把视点固定在化身眼睛的位置。

### 3960

推论　[`skilledManipulation`](../../PhilosophyLean/RelativityBooks.lean#L4320)

设熟练运用化身时意在游戏中有所作为，仍要用到手上的动作，这些细部动作已不逐项列入明确意向。只要有这种熟练操作，就有一次行动是有意做的，所用的某个手上动作却不曾明确打算。并非凡有意为之的行动都要逐项打算用到的动作。

~~~text
∀(A, K : 𝒰) (skilled, intendsAct : A → Prop) (uses, explicitlyIntends : A → K → Prop) . (∀(a : A) . skilled(a) ⟶ intendsAct(a) ∧ (∃(k : K) . uses(a,k))) ⟶ (∀(a : A) (k : K) . skilled(a) ⟶ uses(a,k) ⟶ ¬explicitlyIntends(a,k)) ⟶ (∃(a : A) . skilled(a)) ⟶ (∃(a : A) (k : K) . intendsAct(a) ∧ uses(a,k) ∧ ¬explicitlyIntends(a,k)) ∧ ¬(∀(a : A) (k : K) . intendsAct(a) ⟶ uses(a,k) ⟶ explicitlyIntends(a,k))
~~~

**范围**　K 仅取打字时各指的移动这类细部。第 12 页注 8 在这里保留 intention 作为规划和瞄准的两种用法。

### 3961

推论　[`firstPersonReference`](../../PhilosophyLean/RelativityBooks.lean#L4335)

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

推论　[`actingWithAvatar`](../../PhilosophyLean/RelativityBooks.lean#L5630) · [C51](../../READINGS.md#c51)

若在所取的每次化身行动中，都有一项由玩家自己的信念和欲望促成的意向直接支配它，而这样的支配足以使动作具有身体行动中有关施事的特征，则所取的每次化身行动都具有这一特征。

~~~text
∀(I, A : 𝒰) (ownMotive : I → Prop) (directs : I → A → Prop) (withAvatar, bodilyAgency : A → Prop) . (∀(a : A) . withAvatar(a) ⟶ (∃(i : I) . ownMotive(i) ∧ directs(i,a))) ⟶ (∀(i : I) (a : A) . ownMotive(i) ⟶ directs(i,a) ⟶ bodilyAgency(a)) ⟶ (∀(a : A) . withAvatar(a) ⟶ bodilyAgency(a))
~~~

**范围**　这里取长时间使用同一化身、已经熟练的玩家。两处都指同一项意向。第二项前提采用第 14 页对身体行动的分析。

### 3958

推论　[`growingIntoTheSuit`](../../PhilosophyLean/RelativityBooks.lean#L5643) · [C52](../../READINGS.md#c52)

若有一种性情与化身的外表相称，且已在举止中表现出来，若据此可以预期玩家会养成相应性情，进而可以预期它会引导后来的行动，就有这样一种性情，与外表相称，见于举止，两项预期也都关乎它。

~~~text
∀(T : 𝒰) (fits, enacted, expectAcquisition, expectToGuide : T → Prop) . (∃(t : T) . fits(t) ∧ enacted(t)) ⟶ (∀(t : T) . fits(t) ⟶ enacted(t) ⟶ expectAcquisition(t)) ⟶ (∀(t : T) . expectAcquisition(t) ⟶ expectToGuide(t)) ⟶ (∃(t : T) . fits(t) ∧ enacted(t) ∧ expectAcquisition(t) ∧ expectToGuide(t))
~~~

**范围**　第 21 页从乐手穿上西装说到玩家，原文用 should。第二项前提写入这个类比所许可的预期。后文玩家说自己害羞，维勒曼用这句话印证推断。这里没有把所有玩家都已养成相应性情写进结论。

### 4088

推论　[`selvesOfOneMind`](../../PhilosophyLean/RelativityBooks.lean#L5656) · [C53](../../READINGS.md#c53)

若 x 与 y 是不同的生灵，同属一个心灵，这心灵对每一位都有以其为对象的自我构想，而每项构想都指向特定的一位，则有同一心灵持有相异的两项构想，分别关于 x 与 y。

~~~text
∀(M, C, V : 𝒰) (mind : C → M) (ofCreature : V → C) (holds : M → V → Prop) (x, y : C) . x ≠ y ⟶ mind(x) = mind(y) ⟶ (∀(z : C) . z = x ∨ z = y ⟶ (∃(v : V) . holds(mind(z),v) ∧ ofCreature(v) = z)) ⟶ (∃(m : M) (v, w : V) . holds(m,v) ∧ holds(m,w) ∧ ofCreature(v) = x ∧ ofCreature(w) = y ∧ v ≠ w)
~~~

**范围**　x、y 在第 21 页分别指虚拟身体与真实心灵结合的生灵、生活在现实中的人。ofCreature 把每项构想的对象记为一个。两项构想即使所述性情相同，也能依对象区分。

## 争执平息以后还要在一起生活

[第三章第一节第 23–27 页，尤第 26 页注 14](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=39>)

> everyone must live with everyone else

维勒曼转引保罗对纠纷的解释。双方起先各执一词，结案后仍要一起生活，把一方永久隔开会使这种生活难以为继。保罗从这里说明和解的地位，维勒曼接着讨论为达成和解而动用鞭打在道德上是否可许。

### 3962

推论　[`continuingToLiveTogether`](../../PhilosophyLean/RelativityBooks.lean#L1138)

若长久留下罪犯的名目会使当事人被隔开，而在双方还得共居的地方，隔开一方的处理办法行不通，那么须继续共居时，行得通的处理就不能给一方留下这样的名目。

~~~text
∀(D : 𝒰) (neighbours, lastingMark, setsApart, workable : D → Prop) . (∀(d : D) . lastingMark(d) ⟶ setsApart(d)) ⟶ (∀(d : D) . neighbours(d) ⟶ setsApart(d) ⟶ ¬workable(d)) ⟶ ∀(d : D) . neighbours(d) ⟶ workable(d) ⟶ ¬lastingMark(d)
~~~

**范围**　依维勒曼第 26 页转引保罗的说明。所论是这样处理之后双方还能否一起生活。第 27 页才转问为求和解而鞭打双方是否可许。

## 在 A 以北和从这里往北走

[第三章第一节第 28–30 页，尤第 29 页注 18](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=42>)

> translated into indexical terms

知道 B 在 A 以北，要能依此动身，得知道自己此刻就在 A，还得能在自己面对的方向下认出北向。维勒曼说到一条规范对眼下行动的指引时也要求能用第一人称来表述。

### 3964

推论　[`northFromHere`](../../PhilosophyLean/RelativityBooks.lean#L1160)

若 B 在 A 之北，此处即 A，且去北边的目的地可以按身体所辨认出的北向走，那么一旦辨出了北向，便有一个方向既是所辨认的北向，又是从这里去 B 的走法。

~~~text
∀(P R : 𝒰) (north : P → P → Prop) (route : P → P → R → Prop) (a b here : P) (facing : R → Prop) . north(b,a) ⟶ here = a ⟶ (∀(x y : P) (r : R) . north(y,x) ⟶ facing(r) ⟶ route(x,y,r)) ⟶ (∃(r : R) . facing(r)) ⟶ ∃(r : R) . facing(r) ∧ route(here,b,r)
~~~

**范围**　第 29 页注 18 还须把北译成相对于自己身体的方向。facing 记此人已正确地把某一方向认作北。走法按原例给定。

## 各自都考虑到全部事实

[第三章第一节第 30–31 页，尤注 19](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=43>)

> all of the facts are taken into account from both

原文先说以理由为根据说明行动的对错，继而说明何种意义上的视角差异才足以表述相对主义。连所据的全部事实也保持不变，仍可能在某一视角下有反对这类行动的压倒性理由，在另一视角下却没有。

### 3963

推论　[`reasonsWithAllFacts`](../../PhilosophyLean/RelativityBooks.lean#L1148)

若全部事实 f 在某个视角下构成反对做 a 的压倒性理由，在另一视角下却不构成，就没有一条只取事实和行动类型为参数的规则能逐项给出这样的理由判断。

~~~text
∀(P F A : 𝒰) (overrides : P → F → A → Prop) (f : F) (a : A) . (∃(p q : P) . overrides(p,f,a) ∧ ¬overrides(q,f,a)) ⟶ ¬(∃(rule : F → A → Prop) . ∀(p : P) (g : F) (b : A) . overrides(p,g,b) ↔ rule(g,b))
~~~

**范围**　第 30 页注 19 要求从所谈视角都把全部事实计入。这里写的是维勒曼对相对主义主张的要求。第 23 页的纠纷记述本身没有给出这项前提。

## 能据以行动的考虑

[第三章第一节第 31 页，参第五章第 91 页注 15](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=44>)

> clear our throats

做出清嗓的动作可以是因为相信这样能止痒。维勒曼借咳嗽说明，一项考虑如何作为理由促成一次举动。说它是行动的理由，先要它能成为这样行事的根据。

### 3965

推论　[`potentialBasisOfAnAction`](../../PhilosophyLean/RelativityBooks.lean#L4361)

设每一理由都有可能成为行事的根据，成为所据的考虑便是作为理由而促成这一行为，这样促成的行为就是行动。那么对每一理由，都有一种可能的场合，行动者据此而行，它以理由的身份促成该行为，行为也是行动。

~~~text
∀(C W : 𝒰) (reason : C → Prop) (based causedAsReason : C → W → Prop) (acting : W → Prop) . (∀(c : C) . reason(c) ⟶ ∃(w : W) . based(c,w)) ⟶ (∀(c : C) (w : W) . based(c,w) ⟶ causedAsReason(c,w)) ⟶ (∀(c : C) (w : W) . causedAsReason(c,w) ⟶ acting(w)) ⟶ ∀(c : C) . reason(c) ⟶ ∃(w : W) . based(c,w) ∧ causedAsReason(c,w) ∧ acting(w)
~~~

**范围**　固定行动者和所论的举动，w 取可能的场合。第 31 页只要求本可据此行动。维勒曼明说他在这里径取这些条件。

## 欲望成为行动理由的条件

[第三章第一节第 32–33 页，尤注 20](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=45>)

> self-consistent proposal

在维勒曼对康德的解释中，敬重自己的自主使欲望要经过一项考验才能推动自己行事。转回保罗所描写的人们如何理解他们所做的事时，维勒曼保留了行动者对行动的一种理解，放宽了这份理解的具体内容。

### 3966

推论　[`proposalForAnyAgent`](../../PhilosophyLean/RelativityBooks.lean#L4399)

设一项欲望合格须有所说行动有助于满足它，也须能照章中所说一致地提出它作充分理由。若按这项提议，任何理性行动者都能认出它有这样的资格，那么欲望合格时，该行动有助于满足它，也没有哪位理性行动者认不出这份提议所说的理由资格。

~~~text
∀(D R : 𝒰) (tends, proposal, admissible : D → Prop) (canRecognize : R → D → Prop) . (∀(d : D) . admissible(d) ⟶ tends(d) ∧ proposal(d)) ⟶ (∀(d : D) . proposal(d) ⟶ ∀(r : R) . canRecognize(r,d)) ⟶ ∀(d : D) . admissible(d) ⟶ tends(d) ∧ ¬(∃(r : R) . ¬canRecognize(r,d))
~~~

**范围**　固定这项行动。canRecognize 指按提议可以承认欲望是充分理由。提议能否自洽另由 proposal 记下。依第 32 页注 20，本条采用维勒曼在此处选取的康德读法。

### 3967

推论　[`respectBlocksTheDesire`](../../PhilosophyLean/RelativityBooks.lean#L4424)

设在所取的反事实场合中，欲望不合理由条件时，敬重自主便会制止该欲望起作用，而受到制止的欲望不能促成所论举动。那么在每一个这样的场合，欲望不合条件就不会由它促成该举动。

~~~text
∀(W : 𝒰) (related : W → Prop) (moves fits inhibits : W → Prop) . (∀(w : W) . related(w) ⟶ ¬fits(w) ⟶ inhibits(w)) ⟶ (∀(w : W) . inhibits(w) ⟶ ¬moves(w)) ⟶ ∀(w : W) . related(w) ⟶ ¬fits(w) ⟶ ¬moves(w)
~~~

**范围**　related 限定维勒曼反设欲望与行动之间缺少这种理由关系时所考察的场合。moves 指这项欲望的因果作用。

### 3968

推论　[`agencyWithoutThisConception`](../../PhilosophyLean/RelativityBooks.lean#L4412)

若行动者都依某种对行动的理解而行，且有一位行动者并不依这里的康德式理解而行，就有行动者依另一种理解而行，因而并非行动者全都依这种康德式理解行事。

~~~text
∀(P C : 𝒰) (acts : P → Prop) (under : P → C → Prop) (k : C) . (∀(p : P) . acts(p) ⟶ ∃(c : C) . under(p,c)) ⟶ (∃(p : P) . acts(p) ∧ ¬under(p,k)) ⟶ (∃(p : P) (c : C) . acts(p) ∧ under(p,c) ∧ c ≠ k) ∧ ¬(∀(p : P) . acts(p) ⟶ under(p,k))
~~~

**范围**　under 含有按这种理解使行为出于自己的承诺。后一前提是维勒曼对所引民族志的判断。第 32 页特意保留了当事人有欲望也知道自己有欲望的情形。

## 在长屋内外跺脚申诉

[第三章第一节第 33 页和注 21，参第 35–36 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=46>)

> the Kaluli of Papua-New Guinea

维勒曼引席费林笔下的卡卢利人。按引文，受损者要得到赔偿，旁人的支持也有作用。维勒曼把跺脚陈说损失读作受损者发怒的方式，进而讨论把这种举止做成自己的行动需要什么。

### 4089

推论　[`claimInReciprocity`](../../PhilosophyLean/RelativityBooks.lean#L73)

依所引互惠习俗，若蒙受损失便应得相应回报，应得回报便有根据期待补偿，那么就同一项损失，受损者既应得回报，也有根据期待补偿。

~~~text
∀(P L : 𝒰) (suffers owed expects : P → L → Prop) . (∀(p : P) (l : L) . suffers(p,l) ⟶ owed(p,l)) ⟶ (∀(p : P) (l : L) . owed(p,l) ⟶ expects(p,l)) ⟶ ∀(p : P) (l : L) . suffers(p,l) ⟶ owed(p,l) ∧ expects(p,l)
~~~

**范围**　据维勒曼转引席费林对卡卢利人的记述。expects 指有根据期待补偿。引文说，得到补偿的希望往往极为渺茫。

### 3972

推论　[`angerAfterLoss`](../../PhilosophyLean/RelativityBooks.lean#L84)

依前条互惠关系所给的两项条件，再依维勒曼对跺脚申诉的解释，蒙受损失而有根据期待补偿者在这样申诉时，损失本身给了他这样做的理由。于是对所举的申诉，受损者应得回报，所说的损失也就是申诉的理由。

~~~text
∀(P L : 𝒰) (suffers owed expects stamps grounds : P → L → Prop) . (∀(p : P) (l : L) . suffers(p,l) ⟶ owed(p,l)) ⟶ (∀(p : P) (l : L) . owed(p,l) ⟶ expects(p,l)) ⟶ (∀(p : P) (l : L) . suffers(p,l) ⟶ expects(p,l) ⟶ stamps(p,l) ⟶ grounds(p,l)) ⟶ ∀(p : P) (l : L) . suffers(p,l) ⟶ stamps(p,l) ⟶ owed(p,l) ∧ grounds(p,l)
~~~

**范围**　stamps 限于引文中肇事者已经避开，受损者跺脚叫喊以求旁人支持的情形。由损失说到行动的理由这一步出自维勒曼。席费林所记的说法是 may。

### 3973

推论　[`enactingTheInjuredRole`](../../PhilosophyLean/RelativityBooks.lean#L1172)

若履行角色须有角色规定的举动，且部分出于承担该角色的承诺，在所举情形中又把向众人求助列作受损者的举动，那么这样履行受损者的角色，就既有求助的举动，也有对同一角色的承诺在起作用。

~~~text
∀(R X : 𝒰) (fulfils does moved : R → X → Prop) (hurt : R) (calls : X → Prop) . (∀(r : R) (x : X) . fulfils(r,x) ⟶ does(r,x) ∧ moved(r,x)) ⟶ (∀(x : X) . does(hurt,x) ⟶ calls(x)) ⟶ ∀(x : X) . fulfils(hurt,x) ⟶ calls(x) ∧ moved(hurt,x)
~~~

**范围**　第 36 页回提受损者时，说的是规定中既有举动，也有部分地出于承诺这一项。求助取自第 33 页这一回的表现。

## 从行动者的位置来说做法

[第三章第一节第 34–35 页，尤第 35 页注 23](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=47>)

> The way for me to be the agent

维勒曼重提从 A 去 B 的路向。关于行动的同一项说明，从要亲自做这件事的立场说出来，就给出了使这件事成为自己行动的办法。已经立意这样行动的人因自己的承诺而受约束。

### 3969

推论　[`guidanceInFirstPerson`](../../PhilosophyLean/RelativityBooks.lean#L4434)

若把关于某种行动者的说明用于持此理解的自己，就得到怎样行动的指引，而要按这种理解行动的承诺使该指引对自己有约束力，则这样理解自己并作出相应承诺的行动者，在有所说说明时既有指引，也受其约束。

~~~text
∀(P C : 𝒰) (held : P → C → Prop) (account : C → Prop) (direction committed binds : P → C → Prop) . (∀(p : P) (c : C) . held(p,c) ⟶ account(c) ⟶ direction(p,c)) ⟶ (∀(p : P) (c : C) . committed(p,c) ⟶ direction(p,c) ⟶ binds(p,c)) ⟶ ∀(p : P) (c : C) . held(p,c) ⟶ account(c) ⟶ committed(p,c) ⟶ direction(p,c) ∧ binds(p,c)
~~~

**范围**　held 指行动者持有这一理解，account 记相应的行动说明，direction 取这份说明的第一人称用法。第 34 页说到「应当」时已用上行动者本有的承诺。

### 3970

推论　[`proposingLawAsAnUndertaking`](../../PhilosophyLean/RelativityBooks.lean#L4446)

沿用前条从自我理解到指引、从承诺到约束两项条件。设有关普遍法则之提议的行动说明成立，且持这种理解者决意使举动出于自己时，便决意按这种理解行事。那么决意使举动出于自己又持这种理解者，就得照相应的指引去做。

~~~text
∀(P C : 𝒰) (held : P → C → Prop) (account : C → Prop) (direction committed binds : P → C → Prop) (law : C) (undertakes : P → Prop) . (∀(p : P) (c : C) . held(p,c) ⟶ account(c) ⟶ direction(p,c)) ⟶ (∀(p : P) (c : C) . committed(p,c) ⟶ direction(p,c) ⟶ binds(p,c)) ⟶ account(law) ⟶ (∀(p : P) . undertakes(p) ⟶ held(p,law) ⟶ committed(p,law)) ⟶ ∀(p : P) . undertakes(p) ⟶ held(p,law) ⟶ binds(p,law)
~~~

**范围**　law 指维勒曼采用的康德式理解。undertakes 记要使举动出于自己的承诺，committed 另记按所持的具体理解行动的承诺。这里把这一步的根据写明。

### 3971

推论　[`perspectiveOfShould`](../../PhilosophyLean/RelativityBooks.lean#L4458)

若「应当」只有从某一立场出发才有约束力，而撇开一切立场提出的要求不借助任何立场，那么以后一种方式提出的要求没有所说的约束力。

~~~text
∀(Q P : 𝒰) (hasForce independent : Q → Prop) (fromView : Q → P → Prop) . (∀(q : Q) . hasForce(q) ⟶ ∃(p : P) . fromView(q,p)) ⟶ (∀(q : Q) . independent(q) ⟶ ¬(∃(p : P) . fromView(q,p))) ⟶ ∀(q : Q) . independent(q) ⟶ ¬hasForce(q)
~~~

**范围**　第 35 页注 23 是维勒曼对伊诺克的答复。他容许站在现有立场内考虑是否转到另一立场。这里把「撇开一切立场」限于提出要求所据的立场。

## 担任角色的承诺也写在角色里

[第三章第一节第 35–36 页，参第 48 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=49>)

> hereby being a waiter

角色规定了怎样举动，还要求这样做部分出于担任这个角色的承诺。维勒曼据此重读萨特的服务员，进而说明为何出于对自主的承诺而约束自己就可以是自主的。

### 3974

概念与条件　[`commitmentInTheRole`](../../PhilosophyLean/RelativityBooks.lean#L4468)

若角色 r 所规定的承诺对象就是 r，那么对每次举动，既合于 r 又部分出于对所指角色的承诺，恰好就是既合于 r 又部分出于对 r 的承诺。

~~~text
∀(R X : 𝒰) (deed moved : R → X → Prop) (ref : R → R) (r : R) . ref(r) = r ⟶ ∀(x : X) . (deed(r,x) ∧ moved(ref(r),x)) ↔ (deed(r,x) ∧ moved(r,x))
~~~

**范围**　deed 记内容具体的行为要求，moved 记这份承诺对该次举动起了作用。ref 只管承诺的对象。按第 36 页，角色正因另有举动的规定才有实质内容。

### 3975

概念与条件　[`beingAWaiterHereby`](../../PhilosophyLean/RelativityBooks.lean#L4487)

服务员角色若指回本身，且真正履行这一角色就是按其规定行事，又部分地出于承担所指角色的承诺，那么在已经有了规定的举动时，真正履行角色就取决于对服务员角色的这份承诺是否参与促成举动。

~~~text
∀(R X : 𝒰) (deed moved authentic : R → X → Prop) (ref : R → R) (waiter : R) . ref(waiter) = waiter ⟶ (∀(x : X) . authentic(waiter,x) ↔ deed(waiter,x) ∧ moved(ref(waiter),x)) ⟶ ∀(x : X) . deed(waiter,x) ⟶ (authentic(waiter,x) ↔ moved(waiter,x))
~~~

**范围**　第 36 页的 hereby 指由于自己这样承担和行事而成为服务员。这里照维勒曼的分析给出履行条件，不涉及受雇的日期。

### 3976

推论　[`autonomyOutOfCommitment`](../../PhilosophyLean/RelativityBooks.lean#L4477)

设自主的构想指回自身。若所取的这一番实践使举动受普遍法则的提议约束，部分地也正出于对自主的承诺，那么举动和承诺的作用都合于这一构想所指的要求。

~~~text
∀(R X : 𝒰) (law motive : R → X → Prop) (ref : R → R) (autonomy : R) (undertaking : X → Prop) . ref(autonomy) = autonomy ⟶ (∀(x : X) . undertaking(x) ⟶ law(autonomy,x) ∧ motive(autonomy,x)) ⟶ ∀(x : X) . undertaking(x) ⟶ law(autonomy,x) ∧ motive(ref(autonomy),x)
~~~

**范围**　undertaking 只取承诺已能作用于行为的实践。维勒曼说的是可以借着这份承诺成为这种行动者。第 48 页重述他从康德读出的这层关系。

## 「在罗马时」这句话在哪里生效

[第三章第二节第 37、39 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=50>)

> When in Rome, do as the Romans do

「到了一地就依当地习俗」这项通则可以在别处就约束旅人。维勒曼还设想连带着「在罗马时」的整个要求只在罗马生效。第 39 页用登机时的叮嘱和抵达后的当地交谈来辨认要求的范围。

### 3977

推论　[`forceOutsideRome`](../../PhilosophyLean/RelativityBooks.lean#L1579)

若「在罗马时照罗马人的做法行事」这项要求只在罗马有效，且有罗马以外的地方，就不能在任何地方都对每一处规定，到了那一处便须依当地习俗行事。

~~~text
∀(P : 𝒰) (holds : P → P → Prop) (rome : P) . (∀(x : P) . holds(x,rome) ⟶ x = rome) ⟶ (∃(x : P) . x ≠ rome) ⟶ ¬(∀(x y : P) . holds(x,y))
~~~

**范围**　holds 的第一项是要求生效之地，第二项是条件句说到的地方。第 37 页特意把「在罗马时」留在条件句内。

## 「这里」所指和谈话所用的语言

[第三章第二节第 37–40 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=51>)

> someone who wants to be understood

谁在何处说「我们这里讲西班牙语」，会影响这句话所说的事实。想让当地谈话人听懂时，这句话足以告诉听者接下去该怎么说。原文第 40 页又把交谈限在只会一种语言、只和近邻来往的条件下解释语言的趋同。

### 4094

推论　[`languageHereAndThere`](../../PhilosophyLean/RelativityBooks.lean#L1568)

若「这里」指发话地，某处讲西班牙语这句话的真假在任何评定地点都由该处讲不讲西班牙语而定，又有 Quintopino 讲西班牙语、Podunk 不讲，那么在两处说「这里讲西班牙语」所指不同。无论在哪儿评定，前一处说出的命题都真，后一处说出的命题都假。

~~~text
∀(P : 𝒰) (speaks : P → Prop) (content : P → P) (truth : P → P → Prop) (q p : P) . (∀(x : P) . content(x) = x) ⟶ (∀(x y : P) . truth(x,y) ↔ speaks(x)) ⟶ speaks(q) ⟶ ¬speaks(p) ⟶ content(q) ≠ content(p) ∧ ∀(y : P) . truth(content(q),y) ∧ ¬truth(content(p),y)
~~~

**范围**　content 仅记命题中由「这里」给出的地点。truth 的第二个参数记作判断时身在何处。两地的语言取自维勒曼为这一类比所作的简化。

### 3978

推论　[`locatingAConversation`](../../PhilosophyLean/RelativityBooks.lean#L1589)

若 Quintopino 讲西班牙语，此处便是 Quintopino，那么所指的语言只要是西班牙语，就在此处通行。

~~~text
∀(P L : 𝒰) (localSpeech : P → L → Prop) (here q : P) (spanish : L) . localSpeech(q,spanish) ⟶ here = q ⟶ ∀(l : L) . l = spanish ⟶ localSpeech(here,l)
~~~

**范围**　第 38 页把认出此处就是那个有名称的地方写作听者所需的知识。公式只取听者据此所做的代换。要让当地人听懂这一点留给下一步。

### 4095

推论　[`languageOfInterlocutors`](../../PhilosophyLean/RelativityBooks.lean#L1599)

若 Quintopino 讲西班牙语，眼下就在当地，而想让这里的听者听懂就得讲他们的语言，那么要使他们听懂，就得讲西班牙语。

~~~text
∀(P L : 𝒰) (localSpeech : P → L → Prop) (here q : P) (spanish : L) (aim : Prop) (required : L → Prop) . localSpeech(q,spanish) ⟶ here = q ⟶ (∀(l : L) . aim ⟶ localSpeech(here,l) ⟶ required(l)) ⟶ (aim ⟶ required(spanish))
~~~

**范围**　原文第 38 页保留想让当地人听懂这个条件。这里取第 40 页双方各只会一种语言的简化情形。required 就这次交谈的目的说。

### 3979

推论　[`languageAlongEncounters`](../../PhilosophyLean/RelativityBooks.lean#L1609)

若每人至多会一种语言，交谈成功的双方又有共同语言，那么在两场有同一人参加的交谈里，所涉及的人就有一种都会的语言。

~~~text
∀(P L : 𝒰) (speaks : P → L → Prop) (talks : P → P → Prop) . (∀(p : P) (l k : L) . speaks(p,l) ⟶ speaks(p,k) ⟶ l = k) ⟶ (∀(p q : P) . talks(p,q) ⟶ ∃(l : L) . speaks(p,l) ∧ speaks(q,l)) ⟶ ∀(p q r : P) . talks(p,q) ⟶ talks(q,r) ⟶ ∃(l : L) . speaks(p,l) ∧ speaks(q,l) ∧ speaks(r,l)
~~~

**范围**　第 40 页为说明地理上的趋同，暂取只在近邻中交谈且各只会一种语言。这里展开共同参加者怎样把两次交谈连起来。推广到区域全体还须交代哪些人彼此有来往。

## 想把哪件事做好

[第三章第二节第 41–47 页，注 24–32](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=56>)

> tennis with a child

讲好一课要写好讲稿，把讲稿念好，又要让讲述清晰而有精神。故意把球打差时，大人仍在用心把孩子逗好。接下去从亚里士多德的适度到格尔茨笔下巴厘的仪节，维勒曼讨论怎样给「做好」填上具体内容。

### 3981

推论　[`readingALectureWell`](../../PhilosophyLean/RelativityBooks.lean#L1636)

就维勒曼这一次讲课而言，若他想把某项活动做好时，也想把为此安排的各项工作做好，讲课要先撰稿再朗读，朗读又要说得清楚而有精神，那么他想讲好这一课，就也想写好、念好，并把话说得清楚而有精神。

~~~text
∀(A : 𝒰) (aim : A → Prop) (byWayOf : A → A → Prop) (lecture write read speak : A) . (∀(x y : A) . aim(x) ⟶ byWayOf(x,y) ⟶ aim(y)) ⟶ byWayOf(lecture,write) ⟶ byWayOf(lecture,read) ⟶ byWayOf(read,speak) ⟶ aim(lecture) ⟶ aim(write) ∧ aim(read) ∧ aim(speak)
~~~

**范围**　aim 记想做好，byWayOf 只取他为讲课安排的工作。式中留着朗读这一层。第 42 页各处说的都是他试图做到的事。

### 3980

推论　[`entertainingOnCourt`](../../PhilosophyLean/RelativityBooks.lean#L1623)

若按这次想做好的事来说明所做的活动，想做差一件事又排除了想把同一件事做好，那么故意把球打差而想把孩子逗好的大人，依此是在逗孩子，打网球并非这样认出的活动，两项所指也不同。

~~~text
∀(A : 𝒰) (triesWell triesPoorly doing : A → Prop) (tennis entertain : A) . (∀(a : A) . doing(a) ↔ triesWell(a)) ⟶ (∀(a : A) . triesPoorly(a) ⟶ ¬triesWell(a)) ⟶ triesPoorly(tennis) ⟶ triesWell(entertain) ⟶ doing(entertain) ∧ ¬doing(tennis) ∧ entertain ≠ tennis
~~~

**范围**　第 43 页说大人在假装打球。这里采用维勒曼对这次活动的说明。doing 取这个意思，保留打差的用意和逗好孩子的用意各自所向。

## 让人能懂和故意使人难懂

[第三章第二节第 49 页，参第二章第 20 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=62>)

> acting unintelligibly

人用同一套解释图式理解旁人和安排自己的举动。第 49 页设想有时得显得危险，即使这时还得让旁人看不懂，仍须掌握旁人会怎样尝试解读。

### 3985

推论　[`interpretingAndMakingInterpretable`](../../PhilosophyLean/RelativityBooks.lean#L4520)

设同用一套图式的人能照它把自己的举动做得让对方能懂，也能照它解读对方。凡有共用图式的双方，就有同一套图式，能供每一方向对方表明所做的事，也能供对方解读。

~~~text
∀(P S : 𝒰) (uses : P → S → Prop) (canRead canShow : P → P → S → Prop) . (∀(p q : P) (s : S) . uses(p,s) ⟶ uses(q,s) ⟶ canShow(p,q,s) ∧ canRead(p,q,s)) ⟶ ∀(p q : P) . (∃(s : S) . uses(p,s) ∧ uses(q,s)) ⟶ ∃(s : S) . canShow(p,q,s) ∧ canRead(q,p,s) ∧ canShow(q,p,s) ∧ canRead(p,q,s)
~~~

**范围**　canShow 和 canRead 依原段分别指安排行为和理解行为的能力。这里只写图式能用来做什么。下条另论故意不让人看懂。

### 3986

推论　[`intendingToBeUnintelligible`](../../PhilosophyLean/RelativityBooks.lean#L4534)

若在所论情形中，要显得危险得让人看不懂自己的举动，而有意使人看不懂又得预想别人会怎样试着解读，便是要显得危险也仍须作此预想。

~~~text
∀(P : 𝒰) (needsDangerous mustObscure needsAnticipation : P → Prop) . (∀(p : P) . needsDangerous(p) ⟶ mustObscure(p)) ⟶ (∀(p : P) . mustObscure(p) ⟶ needsAnticipation(p)) ⟶ ∀(p : P) . needsDangerous(p) ⟶ needsAnticipation(p)
~~~

**范围**　第 49 页连用两个 even if。首项条件只限于作者让步考虑的情形，后项说的是为此需要预想什么。

## 懂得怎样逗孩子才看得懂场上在做的事

[第三章第二节第 48–50 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=63>)

> entertaining a child well

看网球的人也得懂得怎样算把孩子逗乐。维勒曼从相互理解所需的共同分寸，说明行动者何以受这种分寸约束。末三项另取一种可以逐项读回本意的情形，追踪在此条件下表现中须能分辨的差别。

### 3983

推论　[`tellingWhatIsBeingDone`](../../PhilosophyLean/RelativityBooks.lean#L4498)

若依行动者想把什么做好来辨认活动，需要看的人也懂得怎样算做好，那么不懂怎样算把孩子逗好的人，便不能据此在球场上辨认出大人这一次是在逗孩子。

~~~text
∀(P A : 𝒰) (canTell senseOfWell : P → A → Prop) (entertain : A) . (∀(p : P) (a : A) . canTell(p,a) ⟶ senseOfWell(p,a)) ⟶ ∀(p : P) . ¬senseOfWell(p,entertain) ⟶ ¬canTell(p,entertain)
~~~

**范围**　第 50 页这里说的是看出大人在做哪件事。entertain 指大人装作打网球来逗孩子。

### 3984

推论　[`sharedDistinctionAndCommitment`](../../PhilosophyLean/RelativityBooks.lean#L4508)

设用来把举动做成自己的行动的这项共同区分，在这种行动理解下不可缺，而不可缺的区分会因行动者的承诺而有约束力。那么已有这份承诺且依这样的区分行事者，有一项他切实依据而又对他有约束力的区分。

~~~text
∀(P D : 𝒰) (committed : P → Prop) (uses indispensable binds : P → D → Prop) . (∀(p : P) (d : D) . uses(p,d) ⟶ indispensable(p,d)) ⟶ (∀(p : P) (d : D) . committed(p) ⟶ indispensable(p,d) ⟶ binds(p,d)) ⟶ ∀(p : P) . committed(p) ⟶ (∃(d : D) . uses(p,d)) ⟶ ∃(d : D) . uses(p,d) ∧ binds(p,d)
~~~

**范围**　uses 取维勒曼对亚里士多德的读法，指靠共同养成的分寸来区分做得好坏。前项说行动中少不了这项区分，后项说明这份约束力同自己的承诺的关系。

### 3982

概念与条件　[`anticipated_uptake`](../../PhilosophyLean/RelativityBooks.lean#L1647)

设图式 s 对每一项依它作出的表现，预想的读法都符合对方实际的读法。则 s 能逐项读回本意，恰好在对方从每项表现都能认出原来行动时成立。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) (other : S → A) . (∀(a : A) . interpret(s, perform(s, a)) = other(perform(s, a))) ⟶ (Coordinated(s) ↔ ∀(a : A) . other(perform(s, a)) = a)
~~~

**范围**　前提限于这套图式实际用到的表现。维勒曼还说明人怎样逐渐学会从将要解读自己的人那里看自己的举止。

### 3992

推论　[`public_distinctions`](../../PhilosophyLean/RelativityBooks.lean#L65)

若从表现能读回原来的行动，则不同的行动一定有不同的表现。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) . Coordinated(s) ⟶ (∀(a, b : A) . a ≠ b ⟶ perform(s, a) ≠ perform(s, b))
~~~

**范围**　表现包含了解读可用的全部线索，不能径直缩成孤立的肢体动作。

### 4096

推论　[`private_collapse_breaks_interpretation`](../../PhilosophyLean/RelativityBooks.lean#L1660)

同样要求读回时，若事先区分做得好与做得差，却又让两者的表现相同，就会矛盾。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) . Coordinated(s) ⟶ (∀(well, badly : A) . well ≠ badly ⟶ perform(s, well) = perform(s, badly) ⟶ ⊥)
~~~

**范围**　把两者先列作有别的行动是这里的条件，定理没有制定好坏标准。

## 原为互相理解而有的图式

[第三章第二节第 50–51 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=63>)

> prospective interpreter

若形成明确的行动观念要靠以往的经验，最初的行动又需事先已有这项明确的观念，先后次序便交代不通。维勒曼从能站在可能来解释自己的人所在的位置看自己，说到人们有意让行为合于共有的解释图式。章末比较这些图式时，还用到原来相互理解的需要。

### 4108

辅助引理　[`before_twice`](../../PhilosophyLean/RelativityBooks.lean#L4547)

某时之前已有甲，且每一次甲之前都有乙，则该时之前已有乙。

~~~text
∀(p, q : ℕ → Prop) (n : ℕ) . before(p, n) ⟶ (∀(t : ℕ) . p(t) ⟶ before(q, t)) ⟶ before(q, n)
~~~

**范围**　把两个有先后的具体时点接起来，未要求紧邻。

### 4109

辅助引理　[`no_first`](../../PhilosophyLean/RelativityBooks.lean#L4553)

若某事每次发生都须在更早时已发生过，则它在任何时点都不发生。

~~~text
∀(p : ℕ → Prop) . (∀(n : ℕ) . p(n) ⟶ before(p, n)) ⟶ (∀(n : ℕ) . ¬p(n))
~~~

**范围**　用自然数的良基性。时间容许无穷向前回溯时这一步须重查。

### 3987

推论　[`explicit_only`](../../PhilosophyLean/RelativityBooks.lean#L4579)

设先有行动经验才有明确观念，先有观念才有承诺。每次行动若还须先有明确承诺，则从未有行动。

~~~text
∀(h : History) . learned(h) ⟶ (∀(n : ℕ) . action(h, n) ⟶ before(pledge(h), n)) ⟶ (∀(n : ℕ) . ¬action(h, n))
~~~

**范围**　困难来自时间次序。角色概念回指本身没有规定这种先后。

### 3988

推论　[`firstDeedAndIdea`](../../PhilosophyLean/RelativityBooks.lean#L4586)

若形成明确观念以前须有行动经验，明确承诺以前又须有这项观念，那么在首次行动以前，既未有这样的明确观念，也未有这样的明确承诺。

~~~text
∀(h : History) (n : ℕ) . learned(h) ⟶ History.action(h,n) ⟶ ¬before(History.action(h),n) ⟶ ¬before(History.explicitIdea(h),n) ∧ ¬before(History.pledge(h),n)
~~~

**范围**　before 指严格在先。这里从第 50 页开头设想的学习次序看第一次行动。下一段回到解释人类举止的需要。

### 3989

推论　[`actingByASharedSchema`](../../PhilosophyLean/RelativityBooks.lean#L4596)

保留前述形成明确观念的次序，另设先已有从解释者的位置看自己的能力和共有图式，继而以符合图式为目标，便成了行动者。若在这样做以前还没有行动，就有这次行动，先前却没有把成为行动者明说为目标的承诺。

~~~text
∀(h : History) . learned(h) ⟶ (∀(n : ℕ) . firstRoute(h,n) ⟶ History.action(h,n)) ⟶ ∀(n : ℕ) . firstRoute(h,n) ⟶ ¬before(History.action(h),n) ⟶ History.action(h,n) ∧ ¬before(History.pledge(h),n)
~~~

**范围**　由图式到行动采用第 50–51 页维勒曼自己的推想。firstRoute 记这几项条件。用先后次序写出解释，未给这些变化断代。

### 3990

推论　[`purposeOfTheSchema`](../../PhilosophyLean/RelativityBooks.lean#L4607)

设原来用来互相解读的图式一经人们用作塑造举止的目标，就成为对如何行动的理解。若已有一套这样使用的共有图式，那么同一图式既曾供人彼此解读，也已成为对行动的理解，并在塑造行为。

~~~text
∀(S : 𝒰) (shared moulds conception : S → Prop) . (∀(s : S) . shared(s) ⟶ moulds(s) ⟶ conception(s)) ⟶ (∃(s : S) . shared(s) ∧ moulds(s)) ⟶ ∃(s : S) . shared(s) ∧ conception(s) ∧ moulds(s)
~~~

**范围**　原文第 51 页说的是已有的解释图式获得了这样的作用。shared 按图式原来供人相互理解的用途说。比较图式时维勒曼还会用到这个用途。

### 3991

推论　[`directionsFromWhereOneIs`](../../PhilosophyLean/RelativityBooks.lean#L1668)

从 A 往 B 的路线指定 A 为起点。若一套指路的话照原样使用，须从它所指定的地点出发，而 C 与 A 有别，那么这条路线虽通往 B，在 C 却不能照它原样走。

~~~text
∀(L D : 𝒰) (startsAt usable : D → L → Prop) (toB : D → Prop) (a c : L) (route : D) . a ≠ c ⟶ toB(route) ⟶ startsAt(route,a) ⟶ (∀(d : D) (l k : L) . usable(d,l) ⟶ startsAt(d,k) ⟶ k = l) ⟶ toB(route) ∧ ¬usable(route,c)
~~~

**范围**　第 51 页先让旅人在 C，手里拿的是从 A 往 B 的路线。C 是交通枢纽这项考虑随后才引入。比较两处交通之便和照一条具体路线走所需的条件各有用处。

## 萨克斯说的寻常晚间

[第四章第 53–55 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=67>)

> the way to do

萨克斯说到打开电视。照他在这里的说法，过一个寻常晚间，包括知道在这样的场合怎样做就算是在过一个寻常晚间。维勒曼由此说到，共同体形成通常做法的时候，也在形成其中的人可以有意去做的事。

### 3993

推论　[`aUsualEvening`](../../PhilosophyLean/RelativityBooks.lean#L1799)

按萨克斯在这里的说法，照自己熟知的通常办法过这样的晚间，算是在做一个平常人所做的事。若知道过寻常晚间的办法是打开电视，也照做了，便是在这样过一个寻常的晚间，而且确有自己熟知又实行了的做法。

~~~text
∀(P A E : 𝒰) (enacts : P → A → Prop) (knowsHow : P → A → E → Prop) (ordinary : P → E → Prop) (television : A) (evening : E) . (∀(p : P) (a : A) (e : E) . enacts(p,a) ⟶ knowsHow(p,a,e) ⟶ ordinary(p,e)) ⟶ ∀(p : P) . enacts(p,television) ⟶ knowsHow(p,television,evening) ⟶ ordinary(p,evening) ∧ ∃(a : A) . knowsHow(p,a,evening) ∧ enacts(p,a)
~~~

**范围**　第 53–54 页引萨克斯论看电视。knowsHow 指知道对处在这种场合的这类人来说，怎样做就是寻常地过晚间。萨克斯留意的是这种知道。

## 做一件事时所用的描述

[第四章第 56–58 页、注 7](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=70>)

> enacting some act-description

能做哪些事，和能将哪些描述放进意向有关。维勒曼先引斯威德勒说到安排行动时已经有的环节，再引舒茨说到同一套典型化既用来理解旁人，也用来安排自己要做的事。

### 3995

推论　[`enactingADescription`](../../PhilosophyLean/RelativityBooks.lean#L1825)

若采取一项行动要实行某种行动描述，而实行的描述须是行动者能够采用的，那么每次采取行动都有一种当事人能用并实际照着做的描述。

~~~text
∀(P A D : 𝒰) (acts : P → A → Prop) (under : P → A → D → Prop) (available : P → D → Prop) . (∀(p : P) (a : A) . acts(p,a) ⟶ ∃(d : D) . under(p,a,d)) ⟶ (∀(p : P) (a : A) (d : D) . under(p,a,d) ⟶ available(p,d)) ⟶ ∀(p : P) (a : A) . acts(p,a) ⟶ ∃(d : D) . available(p,d) ∧ under(p,a,d)
~~~

**范围**　第 57 页把行动者能做的事同能进入意向的行动概念联系起来。available 包括社会已有的做法，也容得下偶有的发明。

### 3997

推论　[`typificationsForPlansAndUptake`](../../PhilosophyLean/RelativityBooks.lean#L1836)

依舒茨的说明，同一群体的成员理解同伴的举动时要用群体接受的典型化系统，打算使同伴明白自己时也要用它。若一位成员对同伴既有这样的理解又有这样的打算，就有同一系统用在解读和计划两处。

~~~text
∀(P S : 𝒰) (interprets projects : P → P → Prop) (usesForReading usesForPlanning : P → P → S → Prop) (system : S) . (∀(p q : P) . interprets(p,q) ⟶ usesForReading(p,q,system)) ⟶ (∀(p q : P) . projects(p,q) ⟶ usesForPlanning(p,q,system)) ⟶ ∀(p q : P) . interprets(p,q) ⟶ projects(p,q) ⟶ ∃(s : S) . usesForReading(p,q,s) ∧ usesForPlanning(p,q,s)
~~~

**范围**　第 58 页开头引舒茨，projects 指为了使自己能被对方理解而筹划自己的行动。群体和已有的典型化系统依原引文给定。

## 动词的范围和握手的幅度

[第四章第 58–59 页、注 8–11](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=72>)

> degrees of intensity

先说到一个动词能统摄哪些做法，随后引阿德纳谈彼此招呼时伸出的手。在后一例中，手这一身体部位划到哪里，同哪些问候方式算作一类有关系。两条分别考察只听到动词、只留下问候的类别时能分辨到哪里。

### 3999

推论　[`aSingleVerb`](../../PhilosophyLean/RelativityBooks.lean#L1847)

就维勒曼举出的吃和喝，若两者有别却共用一个动词，仅由这个动词读出行动的办法，在吃的场合读出吃，便不能同时在喝的场合读出喝。

~~~text
∀(A V : 𝒰) (verb : A → V) (eating drinking : A) . eating ≠ drinking ⟶ verb(eating) = verb(drinking) ⟶ ∀(read : V → A) . read(verb(eating)) = eating ⟶ read(verb(drinking)) ≠ drinking
~~~

**范围**　第 58 页及注 8–9 谈这些动词使哪种动作容易受到留意。公式只取孤立的动词，语境和补充说明仍能使听者明白所做的事。

### 3998

推论　[`aHandAndAnArmGrip`](../../PhilosophyLean/RelativityBooks.lean#L1857)

若照阿德纳引文，对握手和握臂，英语的分类分作两种问候，伊博的分类归入同一种问候，那么只凭后一种分类中所得的问候种类，没有一种对应能把这两项各自还原为英语所分的种类。

~~~text
∀(G E I : 𝒰) (english : G → E) (ibo : G → I) (hand arm : G) . english(hand) ≠ english(arm) ⟶ ibo(hand) = ibo(arm) ⟶ ¬(∃(f : I → E) . f(ibo(hand)) = english(hand) ∧ f(ibo(arm)) = english(arm))
~~~

**范围**　第 59 页还说到动作幅度和亲热程度。ibo 只记问候的种类。这里检查只留下这种类时丢掉的分别，材料限于所引记述。

## 说到打猎的消息以后

[第四章第 61–63 页、注 18](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=75>)

> He’s out hunting-si

维勒曼根据接下来可以说什么、对方怎样反驳才切题，分辨克丘亚语传闻式使说话者能够做的事。第 62 页用出猎作例。第 63 页才接到塞尔所列的言语行为。

### 4000

推论　[`reportingAndDenying`](../../PhilosophyLean/RelativityBooks.lean#L1868)

依维勒曼对出猎一例的说明，用传闻式说过以后，可以接着否认所说的内容，甚至说自己知道这件事不真，直接用没人这样说过来反驳却不切题。若英语中表示可能的说法不容接着否认内容，而明说听人说的说法又容许这项来源反驳，那么传闻式的这套用法与二者都有别，且可接上知道其不真的话。

~~~text
∀(U : 𝒰) (allowsDenial allowsKnownFalse sourceChallenge : U → Prop) (si modal told : U) . allowsDenial(si) ⟶ allowsKnownFalse(si) ⟶ ¬sourceChallenge(si) ⟶ ¬allowsDenial(modal) ⟶ sourceChallenge(told) ⟶ si ≠ modal ∧ si ≠ told ∧ allowsKnownFalse(si)
~~~

**范围**　si、modal、told 记第 62 页所说的三种用法。sourceChallenge 是这一次应答能否直接反驳原话。第 62–63 页据此谈呈示命题的言语行为。

## 复述别人的话也可以被称为 tus

[第四章第 65 页、注 27](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=78>)

> the perceived truth value

维勒曼引莫潘语材料说明，说话者即使在翻译或复述，也可能受到这一评价。引文把判断依据放在所说的话看来是否属实。

### 4001

推论　[`tusInTheReportedUse`](../../PhilosophyLean/RelativityBooks.lean#L1878)

在所引记述内，若称作 tus 只随话语被看作真还是假而定，一句话被看作不实，称作 tus，另一句即使只是复述别人的话，只要也被看作不实，便同样称作 tus。

~~~text
∀(U : 𝒰) (seenAsFalse calledTus repeats : U → Prop) . (∀(u v : U) . (seenAsFalse(u) ↔ seenAsFalse(v)) ⟶ (calledTus(u) ↔ calledTus(v))) ⟶ ∀(u v : U) . calledTus(u) ⟶ seenAsFalse(u) ⟶ repeats(v) ⟶ seenAsFalse(v) ⟶ repeats(v) ∧ calledTus(v)
~~~

**范围**　第 65 页引文特别提到翻译、复述和可能另归入错误的事例。seenAsFalse 指评价者看来不实。此项归类不取说话人的意图为条件。

## 目光的朝向与彼此会意

[第四章第 68–69 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=82>)

> an invited gaze

视线落在对方脸上，注意到他误以为自己在盯着看，再设法让他明白刚才还没注意到他。这里既有朝向，又有彼此察觉的先后。两条把只见朝向同可以用来辨认的全部表现分开。

### 3994

推论　[`gaze_needs_context`](../../PhilosophyLean/RelativityBooks.lean#L1813)

设解读者 t 能从 s 的每种表现认出原来的行动。若两种不同行动 a、b 表现出来的目光朝向相同，就没有仅凭朝向的函数能对 s 的所有表现给出 t 的读法。

~~~text
∀(A, S, W : 𝒰) (s, t : Schema(A, S)) (direction : S → W) . readsAcross(s, t, id) ⟶ ∀(a, b : A) . a ≠ b ⟶ direction(perform(s, a)) = direction(perform(s, b)) ⟶ ¬(∃(decode : W → A) . ∀(x : A) . decode(direction(perform(s, x))) = interpret(t, perform(s, x)))
~~~

**范围**　第 69 页写先前有没有招来对方的注意、何时才见到对方的脸。把完整表现都能读对和有两种朝向相同写成前提。

### 3996

推论　[`ambiguous_signal`](../../PhilosophyLean/RelativityBooks.lean#L103)

在图式 s 中，若不同行动 a、b 的完整表现相同，则 s 未达成逐项协调，而且这两项不能都按原意被认出。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) (a, b : A) . a ≠ b ⟶ perform(s, a) = perform(s, b) ⟶ ¬Coordinated(s) ∧ ¬(recognized(s, a) ∧ recognized(s, b))
~~~

**范围**　只把解读时用得到的线索算进表现。每种表现只赋一种读法。

## 街头行人怎样示意愿意互不打扰

[第四章第 69–70 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=83>)

> a similarly contingent intention

行人以对方有同样的有条件意向为条件。彼此站多近、跟多紧、看多久，都能传达这份意向。维勒曼说行人颇有信心，信心有根据，还说谁都没有十足把握。

### 4002

推论　[`leavingOneAnotherAlone`](../../PhilosophyLean/RelativityBooks.lean#L1906)

两位行人都有互不打扰的意向，每一份意向都以对方有那另一份意向为条件。那么从其中任一份意向出发，它所指向的那份意向也是要互不打扰，又以先说的这份意向为条件。

~~~text
∀(I : 𝒰) (leaveAlone : I → Prop) (condition : I → I → Prop) (first second : I) . leaveAlone(first) ⟶ leaveAlone(second) ⟶ condition(first,second) ⟶ condition(second,first) ⟶ ∀(i : I) . i = first ∨ i = second ⟶ ∃(j : I) . leaveAlone(j) ∧ condition(i,j) ∧ condition(j,i)
~~~

**范围**　condition 记一份意向的内容里，以对方有哪一份意向为条件。第 70 页特别写到的 similarly contingent 就在这层回指。

### 4006

推论　[`implicitSignalsOnTheStreet`](../../PhilosophyLean/RelativityBooks.lean#L5744)

这次街头相遇中，各人都有举动示意愿意互不打扰，谁也没有把这份意向明说出来。那么就各人而言，都有一种他用来示意的举动，同时他没有作那项口头表示。

~~~text
∀(P G : 𝒰) (uses : P → G → Prop) (signals : G → Prop) (saysSo : P → Prop) . (∀(p : P) . ∃(g : G) . uses(p,g) ∧ signals(g)) ⟶ (∀(p : P) . ¬saysSo(p)) ⟶ ∀(p : P) . ∃(g : G) . signals(g) ∧ uses(p,g) ∧ ¬saysSo(p)
~~~

**范围**　第 70 页说到避免盯得太久、站得太近、跟得太紧等。signals 是这些举动在这一场合的意思。维勒曼还写了举止中防备和礼让的意味。

### 4007

推论　[`justifiedConfidenceOnTheStreet`](../../PhilosophyLean/RelativityBooks.lean#L5765)

每位行人都把一项意向归给对方。照这一段的描述，他们对此颇有信心，信心也有根据，却没有十足的把握。因而各人对他所归给对方的同一项意向，既有根据地抱有信心，也还未到确信无疑的地步。

~~~text
∀(P I : 𝒰) (otherIntention confident justified certain : P → I → Prop) . (∀(p : P) . ∃(i : I) . otherIntention(p,i)) ⟶ (∀(p : P) (i : I) . otherIntention(p,i) ⟶ confident(p,i) ∧ justified(p,i)) ⟶ (∀(p : P) (i : I) . otherIntention(p,i) ⟶ ¬certain(p,i)) ⟶ ∀(p : P) . ∃(i : I) . otherIntention(p,i) ∧ justified(p,i) ∧ confident(p,i) ∧ ¬certain(p,i)
~~~

**范围**　第 70 页原文的 fairly confident、justified 和 certain 都针对他们对彼此意向的看法。原文随后还说到事情的发展是否印证了信心。

## 知道彼此的意向，知道双方都知道

[第四章第 69–70 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=82>)

> know that they know

知道对方的意向，还要知道对方也知道，依此类推。维勒曼将这条对共同意向的要求用于人们能意向哪些事，提出共用相关的行动分类也须是共同知识。

### 4003

推论　[`bothKnowTheIntentions`](../../PhilosophyLean/RelativityBooks.lean#L4627)

若两人的有条件意向一同是共同知识，那么各人都知道第一人的意向，也都知道第二人的意向。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (one other : W → Prop) . common(r,w,λ(x : W) . one(x) ∧ other(x)) ⟶ everyone(r,w,one) ∧ everyone(r,w,other)
~~~

**范围**　依第 69 页所列知晓的层次，common 沿双方认为可能的处境逐步展开，everyone 取各人直接认为可能的处境。布尔值在这里仅用来指代两位参与者。

### 4004

推论　[`knowingThatTheOtherKnows`](../../PhilosophyLean/RelativityBooks.lean#L4636)

若这些意向是共同知识，那么双方都知道双方知道这些意向。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (intentions : W → Prop) . common(r,w,intentions) ⟶ everyone(r,w,λ(x : W) . everyone(r,x,intentions))
~~~

**范围**　第 69 页说两人知道各自有这份意向，还知道两人都知道。这里顺两人所能设想的处境接着再走一步，仍取同一内容。

### 4097

辅助引理　[`common_transfer`](../../PhilosophyLean/RelativityBooks.lean#L1898)

若每一情形下甲都推出乙，且甲在此为共同知识，则乙在此真，双方各自知道乙，乙也为共同知识。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (p, q : W → Prop) . (∀(x : W) . p(x) ⟶ q(x)) ⟶ common(r, w, p) ⟶ q(w) ∧ everyone(r, w, q) ∧ common(r, w, q)
~~~

**范围**　分别取零步、一步和任意有限步。蕴涵须在各处适用。

### 4005

推论　[`knownDoablesForAJointIntention`](../../PhilosophyLean/RelativityBooks.lean#L1919)

若双方相互理解的那一对意向是共同知识，而在所考察的每一处境中这样理解它们都须共用有关行动分类，那么双方共用这套分类，各自知道共用它，共用它也是共同知识。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (intentions shared : W → Prop) . common(r,w,intentions) ⟶ (∀(x : W) . intentions(x) ⟶ shared(x)) ⟶ shared(w) ∧ everyone(r,w,shared) ∧ common(r,w,shared)
~~~

**范围**　第 70 页从知道彼此的意向说到知道能意向哪些行动。把共用分类列为理解这些意向的条件是维勒曼的论断。这里明列它在各有关处境下的适用。

## 得到事态印证的信心

[第四章第 70 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=83>)

> if vindicated in the event

第 70 页先写有根据的信心，接着说若得到事态印证，回头看就已构成共同知识。两条将这句话列作条件，用第 4056 项逐层展开知晓的内容。

### 4008

推论　[`vindicatedInTheEvent`](../../PhilosophyLean/RelativityBooks.lean#L5755)

依维勒曼在此所说，行人有根据的信心若得到事态印证，就构成对彼此意向的共同知识。在这次相遇中，给定这种信心及其得到印证，彼此的意向便是共同知识，也满足每一有限层的相互知晓。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (intentions grounded vindicated : W → Prop) . (∀(x : W) . grounded(x) ⟶ vindicated(x) ⟶ common(r,x,intentions)) ⟶ grounded(w) ⟶ vindicated(w) ⟶ common(r,w,intentions) ∧ ∀(n : ℕ) . depth(r,intentions,n,w)
~~~

**范围**　grounded 指这次相遇中双方有根据的信心。首项条件限在原段所写的举止和意向内。第 4056 项把共同知识展开到各有限层。得到印证这一步另列为条件。

### 4009

推论　[`sharingTheClassification`](../../PhilosophyLean/RelativityBooks.lean#L5778)

依街头一例，若有根据的信心得到印证就构成对彼此意向的共同知识，且相互理解这些意向须共用有关行动分类，那么给定这种信心及其印证，在每一有限层上，彼此的意向和共用这套分类都为双方所知。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (intentions shared grounded vindicated : W → Prop) . (∀(x : W) . grounded(x) ⟶ vindicated(x) ⟶ common(r,x,intentions)) ⟶ (∀(x : W) . intentions(x) ⟶ shared(x)) ⟶ grounded(w) ⟶ vindicated(w) ⟶ (∀(n : ℕ) . depth(r,intentions,n,w)) ∧ ∀(n : ℕ) . depth(r,shared,n,w)
~~~

**范围**　第 70 页先写行人，随后写能进入意向的行动分类。这里在同一场合沿用这两个条件。两处 depth 的零层都只记事实，之后各层才展开知晓。

## 进餐、点菜和钱包的交接

[第四章第 70–72 页、注 38](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=84>)

> the restaurant scenario

到门口问人也有一套问法，点菜要知道先后次序。维勒曼再写到交出钱包和接过钱包，指明在这次遭遇里双方共同做成的是哪一个动作。第 72 页将这样的整套交往过程也列入可用的做法。

### 4010

推论　[`restaurantAndDirections`](../../PhilosophyLean/RelativityBooks.lean#L5791)

限于原段提到的做法，进餐馆办成这件事，或已熟悉在餐馆用餐的一套程序，或开口请人指点，开口求助也要知道求助的程序。那么原先不懂用餐程序而照此行事的顾客，开口请人指点，也懂得怎样求助。

~~~text
∀(P S : 𝒰) (knows : P → S → Prop) (participates asks : P → Prop) (meal directions : S) . (∀(p : P) . participates(p) ⟶ knows(p,meal) ∨ asks(p)) ⟶ (∀(p : P) . asks(p) ⟶ knows(p,directions)) ⟶ ∀(p : P) . participates(p) ⟶ ¬knows(p,meal) ⟶ asks(p) ∧ knows(p,directions)
~~~

**范围**　第 71 页说到可以在门口求教。两项选择限于这几句所提的办法，并未穷举顾客可能怎样学会点餐。

### 4011

推论　[`aMenuAndAnOrder`](../../PhilosophyLean/RelativityBooks.lean#L5802)

在这段用餐程序中，点菜前有一段考虑，考虑以前店家递上菜单、口头报上能点的菜，或两者都做。若先后次序可传递，点菜以前就至少已有一种这样的告知。

~~~text
∀(T : 𝒰) (before : T → T → Prop) (menu told deliberates orders : T → Prop) . (∀(x y z : T) . before(x,y) ⟶ before(y,z) ⟶ before(x,z)) ⟶ (∀(t : T) . orders(t) ⟶ ∃(u : T) . deliberates(u) ∧ before(u,t)) ⟶ (∀(u : T) . deliberates(u) ⟶ ∃(v : T) . (menu(v) ∨ told(v)) ∧ before(v,u)) ⟶ ∀(t : T) . orders(t) ⟶ ∃(v : T) . (menu(v) ∨ told(v)) ∧ before(v,t)
~~~

**范围**　第 71 页的 or both 容许两种做法都有。此处的点菜只取眼下这一次。桌上已有的调料和以后才点的甜食另说。

### 4012

推论　[`handingOverTheWallet`](../../PhilosophyLean/RelativityBooks.lean#L5816)

在这次劫财的遭遇中，受害者交出钱包，劫匪接过它。若这两项举动合在一起构成该次交接，就有两名有别的参与者，交出和接过的是同一只钱包，共同完成的是这次交接。

~~~text
∀(P O : 𝒰) (gives takes : P → O → Prop) (handoff : P → P → O → Prop) (wallet : O) (victim robber : P) . victim ≠ robber ⟶ gives(victim,wallet) ⟶ takes(robber,wallet) ⟶ (∀(p q : P) . gives(p,wallet) ⟶ takes(q,wallet) ⟶ handoff(p,q,wallet)) ⟶ ∃(p q : P) . p ≠ q ∧ gives(p,wallet) ∧ takes(q,wallet) ∧ handoff(p,q,wallet)
~~~

**范围**　第 71 页末只把交接这个动作说成双方有意一同做的事。gives 和 takes 限在同一次遭遇，结论只涉及递交和接取钱包。

## 观光、登山和留在家里

[第四章第 72–73 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=85>)

> alternatives rejected

布鲁姆列出一圈偏好，再把每次放弃的做法写进描述。这一改写可以重现三次选择。他举风雅、怯懦和疲累来解释这些分别在此例里为什么可能有道理。

### 4098

推论　[`threePreferencesInACircle`](../../PhilosophyLean/RelativityBooks.lean#L1946)

若严格偏好是非对称的，观光胜过登山，登山胜过留在家里，留在家里又胜过观光，那么这个偏好关系不传递。

~~~text
∀(A : 𝒰) (p : A → A → Prop) (sightseeing mountain home : A) . asymmetric(p) ⟶ p(sightseeing,mountain) ⟶ p(mountain,home) ⟶ p(home,sightseeing) ⟶ ¬transitive(p)
~~~

**范围**　第 72 页转述布鲁姆的次序。此时尚未把放弃的另一种做法写入描述。

### 4013

推论　[`splitting_rationalizes`](../../PhilosophyLean/RelativityBooks.lean#L1938)

对任一非对称偏好，把所选与放弃项配对，以原先能胜过所弃项的对排在不能的对之前。新关系非对称且传递，比较正反两对重现原偏好。

~~~text
∀(A : 𝒰) (p : A → A → Prop) . asymmetric(p) ⟶ asymmetric(splitPreference(p)) ∧ transitive(splitPreference(p)) ∧ reproduces(p, splitPreference(p))
~~~

**范围**　所造关系容许不可比。数学上能如此整理，没有挑出合理的细分。

### 4014

例证　[`broomeSubdividesTheOutings`](../../PhilosophyLean/RelativityBooks.lean#L1965)

布鲁姆列出的偏好不传递。把所做和所弃一起写进描述以后，有一种非对称而传递的关系，逐对重现原来的选择。

~~~text
¬transitive(prefers) ∧ ∃(q : (Outing × Outing) → (Outing × Outing) → Prop) . asymmetric(q) ∧ transitive(q) ∧ reproduces(prefers,q)
~~~

**范围**　prefers 依原书登记观光、登山、在家三项之间的比较。所构造的关系只表明可以重现这些选择。哪些分别有助于解释选择还要看第 72 页所举的考虑。

## 发明一种做法、移居和评价当地的说法

[第四章第 73–74 页、注 42](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=87>)

> under an act-description

观光成为可做的事以后，登山就可能是放弃观光去登山。考虑移居也用到眼下可用的行动描述。章末维勒曼暂且承认读者已了解爪哇的各种说法，让读者就其中的实际选择提出异议。

### 4016

推论　[`missing_alternative`](../../PhilosophyLean/RelativityBooks.lean#L115)

若某种做法尚不可选，则无论选择哪一项，都不符合这里给出的「放弃那种做法而做这一项」的条件。

~~~text
∀(A : 𝒰) (doable : A → Prop) (newAct : A) . ¬doable(newAct) ⟶ ∀(a : A) . ¬insteadOf(doable, a, newAct)
~~~

**范围**　第 73 页谈观光与登山。这里要求被放弃的做法也在可选范围内。

### 4017

推论　[`invention_changes_frame`](../../PhilosophyLean/RelativityBooks.lean#L122)

若原来的做法全都保留，另有一项原来不可选的做法变得可选，则从前可以说成「放弃某项而做另一项」的情形现在都还可以这样说。对每个原有选项，还可说成「放弃新增的做法而选这一项」，从前不具备这样说的条件。

~~~text
∀(A : 𝒰) (before, after : A → Prop) (newAct : A) . (∀(a : A) . before(a) ⟶ after(a)) ⟶ ¬before(newAct) ⟶ after(newAct) ⟶ (∀(a, b : A) . insteadOf(before, a, b) ⟶ insteadOf(after, a, b)) ∧ ∀(a : A) . before(a) ⟶ insteadOf(after, a, newAct) ∧ ¬insteadOf(before, a, newAct)
~~~

**范围**　保留全部旧选项是补设。新描述有多大实践分量，仍须考察具体情形。

### 4015

推论　[`consideringARelocation`](../../PhilosophyLean/RelativityBooks.lean#L3109)

若考虑移居须在某种行动描述下考虑，而且所用描述须在现居的共同体中可用，那么居民考虑移往另一地时，就有一种当前居处能用、自己也用来考虑这次迁移的描述。

~~~text
∀(P C D : 𝒰) (home considers : P → C → Prop) (under : P → C → D → Prop) (available : C → D → Prop) . (∀(p : P) (c : C) . considers(p,c) ⟶ ∃(d : D) . under(p,c,d)) ⟶ (∀(p : P) (c h : C) (d : D) . home(p,h) ⟶ under(p,c,d) ⟶ available(h,d)) ⟶ ∀(p : P) (c h : C) . home(p,h) ⟶ considers(p,c) ⟶ ∃(d : D) . available(h,d) ∧ under(p,c,d)
~~~

**范围**　第 74 页说，移居本身也可能是带有地方特点的行动类型。home 指考虑时的居处，considers 的后项才是考虑移往的地方。

### 4018

概念与条件　[`understanding_and_local_dispute`](../../PhilosophyLean/RelativityBooks.lean#L1981)

设已理解当地每一种可选做法。固定被批评的行动和批评所援引的替代做法，则在当地可选范围内存在这样的异议，恰当在当地可选且已被理解的范围内存在这样的异议。

~~~text
∀(A : 𝒰) (options, understands : A → Prop) (act : A) (objects : A → Prop) . (∀(a : A) . options(a) ⟶ understands(a)) ⟶ (localObjection(options, act, objects) ↔ localObjection((λ(a : A) . options(a) ∧ understands(a)), act, objects))
~~~

**范围**　这里只核对暂许已完全理解时异议的范围。把依当地实际选项展开的争论称为当地内部的分歧，是维勒曼接着作的解释。

## 实践上的分歧与许可判断所关涉的事实

[第五章第 75–77、79 页，注 2–4](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=89>)

> a practical disagreement

维勒曼在第 76 页明确说到怎样对待年轻女子的实践分歧。他同时说，判断中隐含的「我们」指向不同共同体，两句话可能各自说出了一件事实。以下就他已给的许可判断考察这层所指。

### 4019

推论　[`theReferenceOfUs`](../../PhilosophyLean/RelativityBooks.lean#L3011)

若同一做法在第一个共同体中许可，在第二个共同体中不许可，那么两份这样说的真实报告里，「我们」指的共同体有别。

~~~text
∀(C Q : 𝒰) (permitted : C → Q → Prop) (a b : C) (q : Q) . permitted(a,q) ⟶ ¬permitted(b,q) ⟶ a ≠ b
~~~

**范围**　第 76 页说两个判断可以都真。这里给定许可关系和两项判断的真，考察「我们」的所指。没有凭地域有别就给出两地的判断。

### 4020

推论　[`differentFactsAndPracticalDisagreement`](../../PhilosophyLean/RelativityBooks.lean#L3020)

若一项做法对前一共同体许可、对后一共同体不许可，双方在实践上有分歧，那么把共同体和做法合起来看，两个判断所涉及的组合不同，实践分歧仍在，也没有一个共同体在同一许可关系下对这件事既许可又不许可。

~~~text
∀(C Q : 𝒰) (permitted : C → Q → Prop) (disagreeInPractice : C → C → Q → Prop) (a b : C) (q : Q) . permitted(a,q) ⟶ ¬permitted(b,q) ⟶ disagreeInPractice(a,b,q) ⟶ (a,q) ≠ (b,q) ∧ disagreeInPractice(a,b,q) ∧ ¬(∃(c : C) . permitted(c,q) ∧ ¬permitted(c,q))
~~~

**范围**　第 76 页明说怎样对待年轻女子有实践分歧，这一点据原文另列。对共同体的简化沿用注 2。把共同体和做法配在一起是为指明两份报告分别谈什么。

## 华盛顿广场在正前方

[第五章第 77–79 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=91>)

> straight ahead of me then

问路的维勒曼即使误以为自己是华顿，仍能照着「一直往前」走。听到说全人名和日期的那句话，要由这句话推到自己的眼下处境，还须认出说到的就是自己和此时。

### 4021

推论　[`theNamedPedestrianAndTheTime`](../../PhilosophyLean/RelativityBooks.lean#L904)

若华盛顿广场在指明的那个人于指明时刻的正前方，问路人又能认出那就是自己、那个时刻就是现在，便可推得广场在自己眼下的正前方。

~~~text
∀(P T : 𝒰) (ahead : P → T → Prop) (traveller named : P) (now date : T) . ahead(named,date) ⟶ traveller = named ⟶ now = date ⟶ ahead(traveller,now)
~~~

**范围**　第 78 页点出戴维·维勒曼和 2020 年元旦正午。两个等式是问路人从具名报告推到眼下方向时可以使用的认同。原段另说直接听到「一直往前」的情形。

## 需要住处和支持不同做法的理由

[第五章第 79–81 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=93>)

> determining what qualifies as a reason

维勒曼要说明同一事实如何在不同地方支持不同做法。需要住处这项考虑照旧，搭斜棚和盖小屋这些描述里也没有附加条件。共同体的不同落在事实怎样成为行动理由的关系上。

### 4090

推论　[`needingShelter`](../../PhilosophyLean/RelativityBooks.lean#L158)

按维勒曼要求说明的情形，同一项需要住处的事实，在一处是搭斜棚的完整理由，在另一处是盖小屋的完整理由。若做法有别，那么有同一项事实，在各自所处的情境下支持不同的做法。

~~~text
∀(C F A : 𝒰) (favours : C → F → A → Prop) (m k : C) (shelter : F) (leanTo hut : A) . leanTo ≠ hut ⟶ favours(m,shelter,leanTo) ⟶ favours(k,shelter,hut) ⟶ ∃(f : F) (u v : A) . favours(m,f,u) ∧ favours(k,f,v) ∧ u ≠ v
~~~

**范围**　第 79–80 页把所属共同体留给理由关系的第一项。需要住处这件事和两项行动描述各自保留。这个例子说明一种理论须解释什么。

## 亲自考虑一项有分量的事实

[第五章第 81–83 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=95>)

> hefting a heavy rock

亲自考虑这项事实，像手里拿起一块石头掂量。维勒曼接着用引力规定了哪里算下方，说明规范的力量怎样使某个行动或态度成为应当采取的。

### 4091

推论　[`guidedFromAPerspective`](../../PhilosophyLean/RelativityBooks.lean#L184)

依维勒曼对直接指引的说明，若一项事实在当事人所处的某个视角中具有支持某项行动或态度的分量，当事人在那里考虑它，这项事实就对采取该行动或态度起指引作用。

~~~text
∀(P F A : 𝒰) (weight : P → F → A → Prop) (occupies : P → Prop) (considers : F → Prop) (guided : F → A → Prop) . (∀(p : P) (f : F) (a : A) . occupies(p) ⟶ weight(p,f,a) ⟶ considers(f) ⟶ guided(f,a)) ⟶ ∀(f : F) (a : A) . (∃(p : P) . occupies(p) ∧ weight(p,f,a)) ⟶ considers(f) ⟶ guided(f,a)
~~~

**范围**　第 82 页以手里掂着石头感到重量来比当事人亲自考虑理由。occupies 指当事人正处在那个视角。这里把直接指引怎样发生列作前提。

## 当场理解他人和让人理解自己

[第五章第 83–85、93–94 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=97>)

> on the fly

从第 83 页末开始，维勒曼给出一种社会学推想。日常交往中要来得及看明白对方，解读者从自己熟悉的信念和愿望着手，自己也须让对方这样揣摩时能大体猜得准。

### 4092

推论　[`socialityAndInterpretation`](../../PhilosophyLean/RelativityBooks.lean#L196)

若交往的冲动要求人参与相互解读，而参与相互解读既要解读他人又要使自己能被理解，那么这份交往的冲动就带来两项要求。

~~~text
∀(P : 𝒰) (social interpretEachOther interprets interpretable : P → Prop) . (∀(p : P) . social(p) ⟶ interpretEachOther(p)) ⟶ (∀(p : P) . interpretEachOther(p) ⟶ interprets(p) ∧ interpretable(p)) ⟶ ∀(p : P) . social(p) ⟶ interprets(p) ∧ interpretable(p)
~~~

**范围**　维勒曼在第 83 页末标出从理论轮廓转到社会学推想的地方。这里记参与交往所需做的事。这些要求怎样得到满足要看具体交往。

### 4022

推论　[`beingUnderstoodOnTheFly`](../../PhilosophyLean/RelativityBooks.lean#L872)

在以自己的态度来理解对方的场合，若一次切合的初步解读用了某项态度，而对方确有这项态度，解读所据的态度又是解读者自己持有的，那么这次解读所用的态度就是双方共有的。

~~~text
∀(P A : 𝒰) (startsFrom holds : P → A → Prop) (fits : P → P → A → Prop) . (∀(p q : P) (a : A) . fits(p,q,a) ⟶ startsFrom(p,a) ∧ holds(q,a)) ⟶ (∀(p : P) (a : A) . startsFrom(p,a) ⟶ holds(p,a)) ⟶ ∀(p q : P) (a : A) . fits(p,q,a) ⟶ holds(p,a) ∧ holds(q,a)
~~~

**范围**　fits 只取第 84–85 页说的善意推想在这次交往中确实合适的情形。第 85 页允许人还有独特的爱好和反应。

### 4093

推论　[`charityAndGenerosity`](../../PhilosophyLean/RelativityBooks.lean#L206)

若交往要求相互解读，参与相互解读要能理解他人并让自己能被理解，解读者须怀有善意，被解读者须使对方的善意推想有所着落，那么承担这两重工作的参与者就有后面两项要求。

~~~text
∀(P : 𝒰) (social interpretEachOther interprets interpretable charity generosity : P → Prop) . (∀(p : P) . social(p) ⟶ interpretEachOther(p)) ⟶ (∀(p : P) . interpretEachOther(p) ⟶ interprets(p) ∧ interpretable(p)) ⟶ (∀(p : P) . interprets(p) ⟶ charity(p)) ⟶ (∀(p : P) . interpretable(p) ⟶ generosity(p)) ⟶ ∀(p : P) . social(p) ⟶ charity(p) ∧ generosity(p)
~~~

**范围**　第 84–85 页说到怎样来得及初步看懂对方和怎样回应对方的善意。第 93–94 页将后者称作 generosity。四个条件连用，取原段的实践要求。

## 表示自己是认真的

[第五章第 86–87 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=99>)

> just saying so

连说自己是认真的，也须让人听得出说这句话的认真。维勒曼接着说，哪些事通常须当真，哪些事通常会让人生气，彼此得有所了解。他也给不必当场让人理解的爱好留下余地。

### 4023

推论　[`whenSeriousnessIsRecognized`](../../PhilosophyLean/RelativityBooks.lean#L883)

若说自己是认真的，须这句话本身被当真才能起到说明作用，那么说了这句话而听者没听出认真时，便起不到这项作用。

~~~text
∀(U : 𝒰) (declares readSeriously helps : U → Prop) . (∀(u : U) . declares(u) ⟶ helps(u) ⟶ readSeriously(u)) ⟶ ∀(u : U) . declares(u) ⟶ ¬readSeriously(u) ⟶ ¬helps(u)
~~~

**范围**　第 86 页先说到「我是认真的」这句话本身要能被当真，随后说当地有哪些事通常须当真。helps 只指这句话在这里能否使对方明白说话人是认真的。

## 在设想中钦佩富人的地方提出异议

[第五章第 87–88 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=101>)

> somehow ordinary

异议者举出大家平常钦佩什么人、不钦佩什么人，或说大家都钦佩错了人。说到为什么时，又要谈平常希望从榜样那里学到什么，缺了什么会遗憾。维勒曼由此说明这里的钦佩为何还有待申辩和修正。

### 4025

推论　[`theDissenterOnWealth`](../../PhilosophyLean/RelativityBooks.lean#L892)

依持异议者所举的事例，若有富而不受大家钦佩的，也有穷而受大家钦佩的，而穷人不算富人，那么凡是富人都受大家钦佩和凡是受大家钦佩的都是富人，这两句话都说不通。

~~~text
∀(P : 𝒰) (rich poor admired : P → Prop) . (∃(p : P) . rich(p) ∧ ¬admired(p)) ⟶ (∃(p : P) . poor(p) ∧ admired(p)) ⟶ (∀(p : P) . poor(p) ⟶ ¬rich(p)) ⟶ ¬(∀(p : P) . rich(p) ⟶ admired(p)) ∧ ¬(∀(p : P) . admired(p) ⟶ rich(p))
~~~

**范围**　第 87 页在设想中的共同体里提出这两项观察，由此才开始讨论平常钦佩什么人，以及是否有理由钦佩。admired 只记设想中实际的钦佩。

### 4026

推论　[`whereAnExplanationOfDissentLeads`](../../PhilosophyLean/RelativityBooks.lean#L1183)

按维勒曼的说明，异议者的辩护须最终引到在某种意义上寻常的态度。若沿着这番说明所能找到的态度都不具备这一点，这番辩护就没有成立。

~~~text
∀(D A : 𝒰) (justified : D → Prop) (leadsTo : D → A → Prop) (ordinary : A → Prop) . (∀(d : D) . justified(d) ⟶ ∃(a : A) . leadsTo(d,a) ∧ ordinary(a)) ⟶ ∀(d : D) . (∀(a : A) . leadsTo(d,a) ⟶ ¬ordinary(a)) ⟶ ¬justified(d)
~~~

**范围**　第 87–88 页先后谈到期望从榜样那里学到什么，留意什么，缺了什么会觉得遗憾。ordinary 依第 88 页 somehow ordinary 的宽度来读。

## 在格林尼治村说到阿伦特和安斯康姆

[第五章第 88–90 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=102>)

> widely cited scholars

维勒曼让当地人说出钦佩的理由，指到二人是著述广受征引的学者。惯常钦佩学者这一点构成这个理由的参照背景。接下来维勒曼才解释，日常相互理解的需要如何使这项考虑有了分量。

### 4024

推论　[`widelyCitedScholars`](../../PhilosophyLean/RelativityBooks.lean#L135)

在维勒曼所说的视角中，若著述广受征引的学者有这一点值得钦佩，而阿伦特和安斯康姆都是这样的学者，那么有这条理由钦佩阿伦特，也有这条理由钦佩安斯康姆。

~~~text
∀(P : 𝒰) (widelyCited reasonToAdmire : P → Prop) (arendt anscombe : P) . (∀(p : P) . widelyCited(p) ⟶ reasonToAdmire(p)) ⟶ widelyCited(arendt) ⟶ widelyCited(anscombe) ⟶ reasonToAdmire(arendt) ∧ reasonToAdmire(anscombe)
~~~

**范围**　第 88–89 页用格林尼治村居民的口吻说到二人。首项条件依维勒曼对当地视角的理解。广受征引沿用原文的说法。

### 4027

推论　[`referenceFrameAndReason`](../../PhilosophyLean/RelativityBooks.lean#L1194)

若平常钦佩学者这一点在此构成参照背景，本身没有给出钦佩他们的理由，而学问给出了理由，那么这两项考虑有别，其中前一项提供背景，在这里并不充当那条理由。

~~~text
∀(F : 𝒰) (isFrame isReason : F → Prop) (admiringScholars scholarship : F) . isFrame(admiringScholars) ⟶ ¬isReason(admiringScholars) ⟶ isReason(scholarship) ⟶ admiringScholars ≠ scholarship ∧ ∃(f : F) . isFrame(f) ∧ ¬isReason(f)
~~~

**范围**　第 89 页把这两种作用分别说出。isFrame 记构成参照背景的一项。学问在这种背景里何以有理由的分量，须再看第 89–90 页给的解释。

## 从整个行为经过读出态度和行动

[第五章第 90–91 页、注 14、16](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=103>)

> Interpretation is holistic

解释者将以往和眼下的行为合起来揣摩。当事人较能调整的是自己的举止。照惯例行事、偏离惯例和保守秘密，在第 91 页分别用来说明人在这些情形下所顾及的事。

### 4028

推论　[`interpretingTheWhole`](../../PhilosophyLean/RelativityBooks.lean#L3031)

若有整套描述最切合当事人以往和眼下的行为，且每套这样的描述都说明他持怎样的态度、做什么事，那么可以从同一套切合这些行为的解释中，找出一项归给他的态度和一种行动描述。

~~~text
∀(S H A D : 𝒰) (best : S → H → Prop) (ascribes : S → A → Prop) (describes : S → D → Prop) (h : H) . (∃(s : S) . best(s,h)) ⟶ (∀(s : S) . best(s,h) ⟶ (∃(a : A) . ascribes(s,a)) ∧ ∃(d : D) . describes(s,d)) ⟶ ∃(s : S) (a : A) (d : D) . best(s,h) ∧ ascribes(s,a) ∧ describes(s,d)
~~~

**范围**　第 90 页说解释者要一起揣摩所感、所信和所做。ascribes 指解释者归给当事人的态度。第 91 页注 14 留下了所归的态度同实情不符的可能。

### 4029

推论　[`actingByConvention`](../../PhilosophyLean/RelativityBooks.lean#L3044)

在照惯例行事的场合，若从处境就能读出所做之事，而两次处境依惯例都指向同一行动描述，那么在这两次照办的场合中所做的事也同属这一描述。

~~~text
∀(H D : 𝒰) (situation : H → D) (relevant : H → Prop) (action : H → D) . (∀(h : H) . relevant(h) ⟶ action(h) = situation(h)) ⟶ ∀(h k : H) . relevant(h) ⟶ relevant(k) ⟶ situation(h) = situation(k) ⟶ action(h) = action(k)
~~~

**范围**　situation 给出处境按惯例提示的行动描述。relevant 限于遵从惯例的场合。第 91 页随后还说到怎样理解偏离惯例的举动。

### 4030

推论　[`accountingForADeparture`](../../PhilosophyLean/RelativityBooks.lean#L3053)

若同伴要看得懂偏离惯例的举动，须能理解当事人何以有强烈的动机这样做，那么在找不到一项他们能理解的强烈动机时，他们就看不懂这次偏离。

~~~text
∀(A M : 𝒰) (departs intelligible : A → Prop) (understood : A → M → Prop) (strong : M → Prop) . (∀(a : A) . departs(a) ⟶ intelligible(a) ⟶ ∃(m : M) . strong(m) ∧ understood(a,m)) ⟶ ∀(a : A) . departs(a) ⟶ (∀(m : M) . strong(m) ⟶ ¬understood(a,m)) ⟶ ¬intelligible(a)
~~~

**范围**　第 91 页的 only if 给出必要条件。understood 记同伴能理解当事人有这种动机，同当事人有没有这种动机分开。

### 4031

推论　[`keepingASecret`](../../PhilosophyLean/RelativityBooks.lean#L3064)

依维勒曼的解释，若有强烈的动机要隐瞒，忽略这个动机自己就无法理解自己的举动，这个动机便给人隐瞒的理由。遇到具备这些条件的情形，便有同一项动机，既催人隐瞒，又给出隐瞒的理由。

~~~text
∀(P M : 𝒰) (motive forConcealment wouldLoseSelfUnderstanding reason : P → M → Prop) . (∀(p : P) (m : M) . motive(p,m) ⟶ forConcealment(p,m) ⟶ wouldLoseSelfUnderstanding(p,m) ⟶ reason(p,m)) ⟶ ∀(p : P) . (∃(m : M) . motive(p,m) ∧ forConcealment(p,m) ∧ wouldLoseSelfUnderstanding(p,m)) ⟶ ∃(m : M) . forConcealment(p,m) ∧ reason(p,m)
~~~

**范围**　第 91 页末说到保密。motive 限于所论的强烈动机，wouldLoseSelfUnderstanding 指忽略它对理解自己所作所为的影响。原文说有理由在某一方面不让旁人看懂。

## 添鼠尾草的欲望、信念和理由

[第五章第 91 页注 15，参第三章第 31 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=104>)

> adding sage to a stew

维勒曼列出戴维森的例子，说自己拿不准戴维森怎样看行动的理由和实践推理的前提。维勒曼自己认为，行动理由须能成为据以行动的理由，二者都是态度。他说明此处还无法为后一项主张辩护。

### 4033

推论　[`addingSageToTheStew`](../../PhilosophyLean/RelativityBooks.lean#L4385)

把想让味道变好和相信鼠尾草会改善味道都当作添香料的理由。若理由是态度，又都能成为据以行动的理由，那么分别就这两项内容而言，各有一种以它为内容的态度，能成为当事人据以行动的理由。

~~~text
∀(A F W : 𝒰) (attitude reason : A → Prop) (content : A → F) (actsOn : A → W → Prop) (desire belief : A) (better sage : F) . content(desire) = better ⟶ content(belief) = sage ⟶ reason(desire) ⟶ reason(belief) ⟶ (∀(a : A) . reason(a) ⟶ attitude(a)) ⟶ (∀(a : A) . reason(a) ⟶ ∃(w : W) . actsOn(a,w)) ⟶ (∃(a : A) (w : W) . attitude(a) ∧ content(a) = better ∧ actsOn(a,w)) ∧ ∃(b : A) (v : W) . attitude(b) ∧ content(b) = sage ∧ actsOn(b,v)
~~~

**范围**　第 91 页注 15 引戴维森的例子。维勒曼不确定戴维森会如何回答争论中的问题。理由是态度这一说由维勒曼自己提出，他明说这里不能为它辩护。两项可能各自给出。

### 4032

推论　[`possibleReasonForActing`](../../PhilosophyLean/RelativityBooks.lean#L4374)

若一项行动理由必须能够成为当事人据以行动的理由，那么在所有可能场合都不可能据以这样做的考虑，就不能是这样做的理由。

~~~text
∀(C W : 𝒰) (reason : C → Prop) (actsOn : C → W → Prop) . (∀(c : C) . reason(c) ⟶ ∃(w : W) . actsOn(c,w)) ⟶ ∀(c : C) . (∀(w : W) . ¬actsOn(c,w)) ⟶ ¬reason(c)
~~~

**范围**　W 只取这位行动者做这件事的可能场合。第 91 页注 15 说出这项要求，第三章第 31 页也用到它。公式只用这一个方向。

## 本地可能已经有的废除理由

[第五章第 92 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=105>)

> other Kikuyu mores

原段给出一种可能，现有做法同当地别的风习相抵触，由此就有了废除的理由。交谈时能请对方留意这些考虑。末段仍然允许谈完也没有找到共同根据。

### 4103

推论　[`otherMoresWithinTheSameWayOfLife`](../../PhilosophyLean/RelativityBooks.lean#L3076)

设当地另一些风习在受到这项做法违反时会给人废除它的理由。若确有一项这样的本地风习受到违反，就有一项本地风习给出废除这项做法的理由。

~~~text
∀(C M A : 𝒰) (localMores : C → M → Prop) (violates : A → M → Prop) (reasonToAbolish : C → A → M → Prop) . (∀(c : C) (a : A) (m : M) . localMores(c,m) ⟶ violates(a,m) ⟶ reasonToAbolish(c,a,m)) ⟶ ∀(c : C) (a : A) . (∃(m : M) . localMores(c,m) ∧ violates(a,m)) ⟶ ∃(m : M) . localMores(c,m) ∧ reasonToAbolish(c,a,m)
~~~

**范围**　第 92 页用 may 说到基库尤人的其他风习可能与该做法抵触。抵触是否存在、这种风习能否给出废除理由都列为条件。

### 4044

推论　[`drawingAttentionToThoseReasons`](../../PhilosophyLean/RelativityBooks.lean#L3087)

若做法与当地另一些风习抵触时这些风习给出废除它的理由，又能把这类理由指给当地的成员看，那么在确有抵触时，就有一项本地的考虑，既是废除理由，也可以指给当事人看。

~~~text
∀(C M A : 𝒰) (localMores : C → M → Prop) (violates : A → M → Prop) (reason : C → A → M → Prop) (canIndicate : C → M → Prop) . (∀(c : C) (a : A) (m : M) . localMores(c,m) ⟶ violates(a,m) ⟶ reason(c,a,m)) ⟶ (∀(c : C) (a : A) (m : M) . reason(c,a,m) ⟶ canIndicate(c,m)) ⟶ ∀(c : C) (a : A) . (∃(m : M) . localMores(c,m) ∧ violates(a,m)) ⟶ ∃(m : M) . localMores(c,m) ∧ reason(c,a,m) ∧ canIndicate(c,m)
~~~

**范围**　第 92 页从能够报告某处有理由废除一种做法，写到能把有关考虑提到对方眼前。能指出来这一点也须列入条件，原文还留着谈话的结果。

### 4045

推论　[`aConversationMayEndWithoutAgreement`](../../PhilosophyLean/RelativityBooks.lean#L3100)

若容许带着希望去交谈，想找到共同根据，谈到最后却仍找不到的可能，交谈和这份希望合起来便不能保证找到共同根据。

~~~text
∀(T : 𝒰) (discuss hopes shared : T → Prop) . (∃(t : T) . discuss(t) ∧ hopes(t) ∧ ¬shared(t)) ⟶ ¬(∀(t : T) . discuss(t) ⟶ hopes(t) ⟶ shared(t))
~~~

**范围**　第 92 页末明确留下这一可能。范围只及谈论这项做法的可能交谈。shared 指就这里说的改变找到了共同根据。

## 每一种视角内各自起作用的要求

[第五章第 93–94 页、注 17–19](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=106>)

> independently within each one

各处分别起作用，原文称作 ubiquitous。维勒曼据自己的交往学说把善意和回应善意说成必然处处起作用。他接着申明，没有哪项道德规范也必有这种地位。注 18 将论述限于实践规范。

### 4034

推论　[`normsOperativeWithinEachPerspective`](../../PhilosophyLean/RelativityBooks.lean#L145)

依维勒曼的说明，若每种实践视角都由交往的冲动建立，交往又须相互解读，而解读者须有善意，被解读者须回应善意，那么这两项要求在每种实践视角中都起作用。

~~~text
∀(C : 𝒰) (frame social interpretEachOther asReader asRead charity generosity : C → Prop) . (∀(c : C) . frame(c) ⟶ social(c)) ⟶ (∀(c : C) . social(c) ⟶ interpretEachOther(c)) ⟶ (∀(c : C) . interpretEachOther(c) ⟶ asReader(c) ∧ asRead(c)) ⟶ (∀(c : C) . asReader(c) ⟶ charity(c)) ⟶ (∀(c : C) . asRead(c) ⟶ generosity(c)) ⟶ ∀(c : C) . frame(c) ⟶ charity(c) ∧ generosity(c)
~~~

**范围**　第 93–94 页说这两项要求各自在每种视角内成立。量词所及是可能的实践视角，第 93 页注 18 把认识规范另置。

### 4035

推论　[`noMoralNormOfThatStatus`](../../PhilosophyLean/RelativityBooks.lean#L3234)

若没有哪一项道德规范必定在每种实践视角内起作用，而这项解释原则在每一种可能的实践视角内都起作用，那么按这里的划分它不在那些道德规范之列。

~~~text
∀(C N : 𝒰) (frame : C → Prop) (operative : C → N → Prop) (moral : N → Prop) (principle : N) . (∀(n : N) . moral(n) ⟶ ¬(∀(c : C) . frame(c) ⟶ operative(c,n))) ⟶ (∀(c : C) . frame(c) ⟶ operative(c,principle)) ⟶ ¬moral(principle)
~~~

**范围**　任一具体道德规范都没有这种必然性，是维勒曼在第 94 页申明的立场。c 及于可能的实践视角。只看已考察的各处不能满足第二个前提。

## 钦佩所带来的倾向和其他态度

[第五章第 94–95 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=108>)

> disposes one to emulate

钦佩使人倾向于效法和赞同被钦佩者。维勒曼把所钦佩者持何意见、有什么爱好、与哪些人相像也列进考察，说明哪些钦佩可以让人更容易理解，哪些钦佩会和其他态度抵触。

### 4040

推论　[`theRoleOfAdmiration`](../../PhilosophyLean/RelativityBooks.lean#L3198)

若钦佩使我们倾向于听从、效法被钦佩者并赞同他的言论，而我们所钦佩的人说出一项我们平常不赞成的意见，那么除了倾向于听从和效法他，还有一项我们平常不赞成的意见，因为由他说出而使我们有了赞同的倾向。

~~~text
∀(P O : 𝒰) (admire defer emulate : P → Prop) (holds inclinedToApprove : P → O → Prop) (reject : O → Prop) . (∀(p : P) . admire(p) ⟶ defer(p) ∧ emulate(p) ∧ ∀(o : O) . holds(p,o) ⟶ inclinedToApprove(p,o)) ⟶ ∀(p : P) . admire(p) ⟶ (∃(o : O) . holds(p,o) ∧ reject(o)) ⟶ defer(p) ∧ emulate(p) ∧ ∃(o : O) . reject(o) ∧ inclinedToApprove(p,o)
~~~

**范围**　第 94–95 页先谈态度对行为的影响，再说到所钦佩者的意见同平日看法如何相合。defer、emulate 也只记倾向。这一步说明彼此理解的困难可能从何而来。

### 4041

推论　[`harmonizingWithOtherAttitudes`](../../PhilosophyLean/RelativityBooks.lean#L3211)

就维勒曼所写的这类人，若平常不赞成他们的意见、鄙弃他们的志趣、厌恶与他们相像的人，合在一起使共同钦佩他们同其余态度难以相合，而这样的不合又妨碍相互理解，那么共同钦佩他们就无助于相互理解。

~~~text
∀(P : 𝒰) (rejectOpinions disdainInterests dislikeResemblances illFits assistsUnderstanding : P → Prop) . (∀(p : P) . rejectOpinions(p) ⟶ disdainInterests(p) ⟶ dislikeResemblances(p) ⟶ illFits(p)) ⟶ (∀(p : P) . illFits(p) ⟶ ¬assistsUnderstanding(p)) ⟶ ∀(p : P) . rejectOpinions(p) ⟶ disdainInterests(p) ⟶ dislikeResemblances(p) ⟶ ¬assistsUnderstanding(p)
~~~

**范围**　第 95 页把三项考虑连用。结论限于这种钦佩能否起到帮助理解的作用。

## 划船和抬沙发

[第五章第 95–96 页、注 20–22](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=109>)

> without straining anyone’s back

划船要两桨出力一样，直接抬沙发要两头同高同速。再谈出力多少，维勒曼一再用 if there is one 限定双方都看得出的合适程度。由这种自发配合说到有利于彼此受益的风习，原段说的是一种趋向。

### 4037

推论　[`travellingByRowboat`](../../PhilosophyLean/RelativityBooks.lean#L913)

在一人一支桨的情形，若两边出力不等船就打转，而船顺利前行时没有打转，那么要这样前行，两人须出力相等。

~~~text
∀(T E : 𝒰) (left right : T → E) (forward circles : T → Prop) . (∀(t : T) . left(t) ≠ right(t) ⟶ circles(t)) ⟶ (∀(t : T) . forward(t) ⟶ ¬circles(t)) ⟶ ∀(t : T) . forward(t) ⟶ left(t) = right(t)
~~~

**范围**　第 95 页维勒曼用休谟的划船例说明要配合的事项。出力不等使船打转，依这一页给的情形列作条件。

### 4038

推论　[`liftingTheSofa`](../../PhilosophyLean/RelativityBooks.lean#L3254)

若两人各抬沙发一头，这样抬起来须两头同样快、同样高，那么把抬升速度和高度合起来记，两端的记录也相同。

~~~text
∀(T V H : 𝒰) (lifting : T → Prop) (leftSpeed rightSpeed : T → V) (leftHeight rightHeight : T → H) . (∀(t : T) . lifting(t) ⟶ leftSpeed(t) = rightSpeed(t)) ⟶ (∀(t : T) . lifting(t) ⟶ leftHeight(t) = rightHeight(t)) ⟶ ∀(t : T) . lifting(t) ⟶ (leftSpeed(t),leftHeight(t)) = (rightSpeed(t),rightHeight(t))
~~~

**范围**　第 96 页的这两项要求限于直接抬起沙发。原段还要另看有没有一个出力程度显然最合两人的心意。

### 4039

推论　[`aSalientLevelOfEffort`](../../PhilosophyLean/RelativityBooks.lean#L168)

若办成这件事又不使谁伤腰的用力程度显然合两人的心意，因而特别突出，足以使两人自发配合，这样合力办成事又对双方有益，那么只要有这种用力程度，就有双方都看得出合意又突出的配合办法，实行起来双方受益。

~~~text
∀(E : 𝒰) (worksWithoutStrain preferred salient coordinate benefit : E → Prop) . (∀(e : E) . worksWithoutStrain(e) ⟶ preferred(e)) ⟶ (∀(e : E) . preferred(e) ⟶ salient(e)) ⟶ (∀(e : E) . salient(e) ⟶ coordinate(e)) ⟶ (∀(e : E) . worksWithoutStrain(e) ⟶ coordinate(e) ⟶ benefit(e)) ⟶ (∃(e : E) . worksWithoutStrain(e)) ⟶ ∃(e : E) . preferred(e) ∧ salient(e) ∧ coordinate(e) ∧ benefit(e)
~~~

**范围**　第 96 页一再加上 if there is one。worksWithoutStrain 取这一例中能办成事且不使人伤腰的程度，salient 指特别突出到只此一项。随后对风习的推想仍要另读。

## 每处都能认出道德生活

[第五章第 94–96 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=109>)

> a recognizably moral way of life

相近的题材可以有彼此不相容的表现。维勒曼说每处必有能够辨认的道德生活。第 94 页另有他对任一道德规范都未必处处生效的申明。这里把两句话的量词范围并列。

### 4036

概念与条件　[`recognizablyMoralWaysOfLife`](../../PhilosophyLean/RelativityBooks.lean#L3244)

若每个可能的共同体都体现了某种我们认得出的道德规范，又没有哪项特定的道德规范必定在所有可能的共同体都体现出来，那么每处都有这样的道德规范，却不存在一项必须处处体现出来的道德规范。

~~~text
∀(C N : 𝒰) (community : C → Prop) (norm : N → Prop) (embodies : C → N → Prop) . (∀(c : C) . community(c) ⟶ ∃(n : N) . norm(n) ∧ embodies(c,n)) ⟶ (∀(n : N) . norm(n) ⟶ ¬(∀(c : C) . community(c) ⟶ embodies(c,n))) ⟶ (∀(c : C) . community(c) ⟶ ∃(n : N) . norm(n) ∧ embodies(c,n)) ∧ ¬(∃(n : N) . norm(n) ∧ ∀(c : C) . community(c) ⟶ embodies(c,n))
~~~

**范围**　第 96 页说有可辨认的道德生活，这里只取其中至少可辨认出一项道德规范。前提的另一半据第 94 页。把存在量词留在各处之内，每处体现的内容可以有别。

## 就相互理解比较生活方式

[第五章第 97–98 页、注 23](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=110>)

> the degree to which they facilitate mutual interpretability

维勒曼把实践视角放在共同生活赖以成立的条件上作比较。人能否彼此明白这样做和这样反应的理由，也能否更懂得自己身为人的特点，都在他所说的相互理解之内。

### 4042

推论　[`theSocialAimOfWaysOfLife`](../../PhilosophyLean/RelativityBooks.lean#L3223)

若所比的生活方式都要使人能相互理解，在共有的用途上做得更好便算在这一点上发展得更远，那么比较之下更能促成相互理解的生活方式就在这方面发展得更远。

~~~text
∀(L F : 𝒰) (serves : L → F → Prop) (better advanced : F → L → L → Prop) (interpretation : F) . (∀(l : L) . serves(l,interpretation)) ⟶ (∀(f : F) (l m : L) . serves(l,f) ⟶ serves(m,f) ⟶ better(f,l,m) ⟶ advanced(f,l,m)) ⟶ ∀(l m : L) . better(interpretation,l,m) ⟶ advanced(interpretation,l,m)
~~~

**范围**　第 97 页把人能否理解自己作为人的特点也算在内。advanced 始终带着在哪一点上比较的参数。第 98 页说明这个限度，第 99 页接着说实际辨认差别的困难。

## 依已有生活中说得通的理由而改变

[第五章第 98 页、注 24](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=111>)

> what the community is already like

一项改变的理由要能让当时的成员明白这样改变的道理。将这一点逐次用于相接的改变，可以分别指出最初一步和最后一步前面已有的生活。注 24 另置革命性的改变。

### 4043

推论　[`interpretableFromTheStart`](../../PhilosophyLean/RelativityBooks.lean#L218)

若使共同体有理由改变生活方式的情形，须也使成员能据此理解这项改变，那么凡有这种理由的改变，便有同一情形，既给出了理由，也能让成员据以理解改变。

~~~text
∀(L F : 𝒰) (reason : L → F → L → Prop) (intelligible : L → F → L → Prop) . (∀(l m : L) (f : F) . reason(l,f,m) ⟶ intelligible(l,f,m)) ⟶ ∀(l m : L) . (∃(f : F) . reason(l,f,m)) ⟶ ∃(f : F) . reason(l,f,m) ∧ intelligible(l,f,m)
~~~

**范围**　reason 与 intelligible 的首项都指已有的生活方式。第 98 页注 24 把革命性的改变另置。

### 4104

推论　[`eachRevisionFromWhereItStarts`](../../PhilosophyLean/RelativityBooks.lean#L3126)

若给出改变理由的情形都使成员能从已有的生活理解这项改变，那么在一连串各有根据的改变中，每一步都能保留原来所据的情形，并且从该步的出发处理解它。

~~~text
∀(L F : 𝒰) (reason intelligible : L → F → L → Prop) . (∀(l m : L) (f : F) . reason(l,f,m) ⟶ intelligible(l,f,m)) ⟶ ∀(l m : L) . revisionPath(reason,l,m) ⟶ revisionPath(λ(x : L) (f : F) (y : L) . reason(x,f,y) ∧ intelligible(x,f,y),l,m)
~~~

**范围**　revisionPath 把第 98 页的条件用于一次或相接的若干次改变。论证沿用原来的中间环节。每次改变都回到当时的生活，注 24 所说的革命性改变不在此列。

### 4046

推论　[`theFirstReasonForChange`](../../PhilosophyLean/RelativityBooks.lean#L3138)

若每次改变都能从给出理由的情形来理解，那么循理由而有一次或多次改变时，从原来的生活方式出发，至少有一项改变，在原处就有理由也能据此理解。

~~~text
∀(L F : 𝒰) (reason intelligible : L → F → L → Prop) . (∀(l m : L) (f : F) . reason(l,f,m) ⟶ intelligible(l,f,m)) ⟶ ∀(l m : L) . revisionPath(reason,l,m) ⟶ ∃(f : F) (n : L) . reason(l,f,n) ∧ intelligible(l,f,n)
~~~

**范围**　归纳时一直取最先那一步。公式里的 n 可以是中间一站，结论只及从原处可以作何改变。

### 4105

推论　[`howTheLastChangeIsUnderstood`](../../PhilosophyLean/RelativityBooks.lean#L3151)

若每次依理由所作的改变都能据其理由来理解，那么在这样一段经过的末次改变以前，有一种生活方式，或者就是起初那种，或者经先前的改变而来，末次改变在这里有理由也可理解。

~~~text
∀(L F : 𝒰) (reason intelligible : L → F → L → Prop) . (∀(l m : L) (f : F) . reason(l,f,m) ⟶ intelligible(l,f,m)) ⟶ ∀(l m : L) . revisionPath(reason,l,m) ⟶ ∃(n : L) (f : F) . (l = n ∨ revisionPath(reason,l,n)) ∧ reason(n,f,m) ∧ intelligible(n,f,m)
~~~

**范围**　只对最后一次改变用第 98 页的条件，指明用来理解它的生活方式在何时已成立。

## 全球共同生活怎样形成

[第五章第 98–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=112>)

> a global way of life

交通和交流的发达也可能使每个人都得准备好同几乎任何人交往。维勒曼暂且设想形成了全球共同体，说明即便如此，人们有什么理由仍取决于实际形成的生活方式。

### 4047

推论　[`aWayOfLifeBecomingGlobal`](../../PhilosophyLean/RelativityBooks.lean#L3163)

设以后有一种生活方式通行于世界，人们有什么理由仍取决于自己身在其中的生活。那么届时任何人有的这类理由，都在实际通行于世界的那一种生活方式里有根据。

~~~text
∀(P L F : 𝒰) (lives : P → L → Prop) (reason : P → F → Prop) (ground : L → F → Prop) (global : L) . (∀(p : P) . lives(p,global)) ⟶ (∀(p : P) (l : L) (f : F) . lives(p,l) ⟶ reason(p,f) ⟶ ground(l,f)) ⟶ ∀(p : P) (f : F) . reason(p,f) ⟶ ground(global,f)
~~~

**范围**　第 98–99 页因交通和交往范围的扩大，设想可能形成全球共同体。结论指一旦出现这种生活方式，理由在哪里成立。究竟是哪一种生活方式通行开来仍与此前的经历有关。

## 说出自己怎样理解自己，再回到日常生活

[第五章第 99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=112>)

> collective experiment in living

维勒曼让哲学家回到共同生活中细看自己如何理解别人、如何让自己能被理解。听过对方的说明，各自试着作些改变，从中才看得出这番交谈使自己学到了什么。

### 4048

概念与条件　[`articulatingOurSelfUnderstanding`](../../PhilosophyLean/RelativityBooks.lean#L3173)

在维勒曼建议的这种交谈里，一方作出说明，是说出自己怎样理解自己，由对方听取。若双方都这样交谈，便有各自的说明，就每一方而言，自己说出的由对方听取，自己听取的由对方说出。

~~~text
∀(P A : 𝒰) (speaks listens : P → P → A → Prop) (converses : P → P → Prop) . (∀(p q : P) . converses(p,q) ⟶ ∃(a : A) . speaks(p,q,a) ∧ listens(q,p,a)) ⟶ ∀(p q : P) . converses(p,q) ⟶ converses(q,p) ⟶ ∃(a b : A) . speaks(p,q,a) ∧ listens(p,q,b) ∧ speaks(q,p,b) ∧ listens(q,p,a)
~~~

**范围**　第 99 页将各自说出的内容同对方听取的内容联系起来。converses 限于此处所建议的往来。听取以后有无所得，仍须回到生活中试。

### 4049

推论　[`learningByLivingDifferently`](../../PhilosophyLean/RelativityBooks.lean#L3186)

若听取对方的说明，回去试着改变生活，由此所得能增进对自己的理解，那么在听取之后确有这样一项尝试并且确实有所学时，就有一项自己试过而能更好理解自己的改变。

~~~text
∀(P A L : 𝒰) (hears : P → A → Prop) (tries learns : P → A → L → Prop) (better : P → L → Prop) . (∀(p : P) (a : A) (l : L) . hears(p,a) ⟶ tries(p,a,l) ⟶ learns(p,a,l) ⟶ better(p,l)) ⟶ ∀(p : P) (a : A) . hears(p,a) ⟶ (∃(l : L) . tries(p,a,l) ∧ learns(p,a,l)) ⟶ ∃(l : L) . tries(p,a,l) ∧ better(p,l)
~~~

**范围**　第 99 页说回到各自的共同生活中，看看是否学到能藉改变生活增进自我理解的东西。learns 表示确实有了这种收获。这一步在公式中仍是条件。

## 一种生活中还辨认得出的道德区分

[第六章第 101–102 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=114>)

> no distinctions remotely like our distinction

若一项令人反感的做法在当地得到道德上的许可，这里已经可以谈道德上的许可。维勒曼用「道德黑洞」形容在某种生活中这种区分全然消失。他由此着手考察人们通常怎样珍视人格。

### 4066

概念与条件　[`absenceOfMoralDistinctions`](../../PhilosophyLean/RelativityBooks.lean#L2163)

在一种生活中，找不到一件事可在能认作道德的意义上说成许可或禁止，恰好是每一件事都既无这样的许可地位也无这样的禁止地位。

~~~text
∀(W A : 𝒰) (permitted forbidden : W → A → Prop) (w : W) . (¬(∃(a : A) . permitted(w,a) ∨ forbidden(w,a))) ↔ (∀(a : A) . ¬permitted(w,a) ∧ ¬forbidden(w,a))
~~~

**范围**　第 101 页担心的是全无这类区分。两个谓词均限于能认作道德的许可和禁止。在这里把其中一个定义为另一个的否定，就会先行取消原文要说的可能性。

### 4069

推论　[`permittingAnUnsavoryPractice`](../../PhilosophyLean/RelativityBooks.lean#L3276)

若有一项令人反感的做法在这种生活中确实得到道德上的许可，那么就不能说这种生活中每件事都既无可辨的道德许可地位也无可辨的道德禁止地位。

~~~text
∀(W A : 𝒰) (permitted forbidden : W → A → Prop) (unsavory : A → Prop) (w : W) . (∃(a : A) . unsavory(a) ∧ permitted(w,a)) ⟶ ¬(∀(a : A) . ¬permitted(w,a) ∧ ¬forbidden(w,a))
~~~

**范围**　第 101 页开篇谈到两种担心。前提用了道德上可许这一层，单单有人在做这件事，还用不上这里的推论。

## 在同一思想中表象此人和此念

[第六章第 102–104 页，尤第 103 页注 4–5](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=116>)

> this very thought

维勒曼在纳格尔的惊异中读出一种自我构想。我把自己想到世界当中，正是有我这一念的人。他选了几项人所特有的活动，看它们如何表现出这一能力。注 5 还将他的主张用于高等猿类的假设情形。

### 4050

概念与条件　[`referenceToThisVeryThought`](../../PhilosophyLean/RelativityBooks.lean#L4645)

若一种思想把自己的主体表象为怀有这一思想的人，那么有一人既是其主体，又被它表象为怀有这一思想的人。凡与主体相同的人都可以代入，而所指的仍是这一思想。

~~~text
∀(T P : 𝒰) (subject : T → P) (represents : T → P → T → Prop) (t : T) . represents(t,subject(t),t) ⟶ (∃(p : P) . p = subject(t) ∧ represents(t,p,t)) ∧ (∀(q : P) . subject(t) = q ⟶ represents(t,q,t))
~~~

**范围**　represents(t,p,u) 记思想 t 把 p 表象为思想 u 的主体。第 103 页注 4 特别强调所指思想也是这一次思想。末项只按同一对象作代换。

### 4051

推论　[`whatFunctionsManifest`](../../PhilosophyLean/RelativityBooks.lean#L4655)

设本章所选活动在实际进行时都显出客观的自我构想，而显出这种构想须有相应能力。那么只要确实从事其中某项活动，就有这种能力。

~~~text
∀(P F : 𝒰) (exercises manifests : P → F → Prop) (capacity : P → Prop) (covered : F → Prop) . (∀(p : P) (f : F) . covered(f) ⟶ exercises(p,f) ⟶ manifests(p,f)) ⟶ (∀(p : P) (f : F) . manifests(p,f) ⟶ capacity(p)) ⟶ ∀(p : P) . (∃(f : F) . covered(f) ∧ exercises(p,f)) ⟶ capacity(p)
~~~

**范围**　covered 只取本章考察的计划、交谈、共同意向、独处等活动。原文说在其中寻找共同之处，第 111 页重列这些活动。由活动说到能力是其中一步。

### 4052

推论　[`higherApesConditional`](../../PhilosophyLean/RelativityBooks.lean#L4666)

若有客观的自我构想便具有人格，又若有高等猿类具有这种构想，那就有高等猿类具有人格。

~~~text
∀(X : 𝒰) (ape selfAware person : X → Prop) . (∀(x : X) . selfAware(x) ⟶ person(x)) ⟶ (∃(x : X) . ape(x) ∧ selfAware(x)) ⟶ ∃(x : X) . ape(x) ∧ person(x)
~~~

**范围**　第 103 页注 5，维勒曼认为后一前提有可能满足，并接受在这一条件下得出的结论。这里沿用 person 一词在这一论证中的意思。

## 挂画的计划和口试中的应答

[第六章第 104–107 页，注 6–14](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=117>)

> hang a picture

要画挂起来、要自己动手挂画、要跟别人一起挂画，计划里给自己留下的位置已有区别。自己这项打算还要引导自己去做。下一步看在告知别人某事时，说话者如何把自己的意向也放进要传达的内容里。

### 4099

推论　[`hangingTogether`](../../PhilosophyLean/RelativityBooks.lean#L2003)

你我有别，计划 p 是你我一起挂画。若每个一起挂画的计划都把共同挂画的各方列为挂画者，p 就把我列入，也把一位有别于我的人列入，因而也包含有人挂画。

~~~text
∀(P, A : 𝒰) (hangsIn : P → A → Prop) (jointly : P → A → A → Prop) (me, you : A) (p : P) . me ≠ you ⟶ jointly(p,me,you) ⟶ (∀(q : P) (a, b : A) . jointly(q,a,b) ⟶ hangsIn(q,a) ∧ hangsIn(q,b)) ⟶ hangsIn(p,me) ∧ (∃(x : A) . hangsIn(p,x) ∧ x ≠ me) ∧ (∃(x : A) . hangsIn(p,x))
~~~

**范围**　公式取「你我一起挂」向「我参与挂」和「有人挂」的推演。hangsIn 记计划里写进的行动者，未断言后来挂成了，也未把「我挂」限为独自挂。

### 4053

推论　[`planGuidesFuture`](../../PhilosophyLean/RelativityBooks.lean#L2016)

挂画和卖画的计划表象了不同的未来。若各计划都能引导行动而实现所表象的未来，这种可能性又容许该计划的表象为真，则各自都有可能为真，不存在一个未来是一切可能为真的计划都须表象的。

~~~text
∀(P, F : 𝒰) (represents : P → F) (canGuide : P → F → Prop) (canBeCorrect : P → Prop) (hang, sell : P) . represents(hang) ≠ represents(sell) ⟶ canGuide(hang,represents(hang)) ⟶ canGuide(sell,represents(sell)) ⟶ (∀(p : P) . canGuide(p,represents(p)) ⟶ canBeCorrect(p)) ⟶ canBeCorrect(hang) ∧ canBeCorrect(sell) ∧ ¬(∃(f : F) . ∀(p : P) . canBeCorrect(p) ⟶ represents(p) = f)
~~~

**范围**　canGuide 指依该计划而促成所想的结果。两个可能分别成立。第 105 页说计划在多数场合奏效，注 8 把这里的开放限定在计划者的认识上。

### 4054

推论　[`tellingRecognised`](../../PhilosophyLean/RelativityBooks.lean#L2032)

若告知须有让听者通过认出该意向而相信所告之事的意向，这种意向中既表象自己是说话者，又表象这项意向本身，而前一层须有客观的自我构想，则告知时有这种构想，也有一项包括其自身在内的上述意向。

~~~text
∀(U, I : 𝒰) (tells, conceivesSelf : U → Prop) (aimsByRecognition, representsSpeaker, representsItself : U → I → Prop) . (∀(u : U) . tells(u) ⟶ (∃(i : I) . aimsByRecognition(u,i))) ⟶ (∀(u : U) (i : I) . aimsByRecognition(u,i) ⟶ representsSpeaker(u,i) ∧ representsItself(u,i)) ⟶ (∀(u : U) (i : I) . representsSpeaker(u,i) ⟶ conceivesSelf(u)) ⟶ (∀(u : U) . tells(u) ⟶ conceivesSelf(u) ∧ (∃(i : I) . aimsByRecognition(u,i) ∧ representsItself(u,i)))
~~~

**范围**　听者相信所告之事是说话者所求，是否实现另论。注 13 说明维勒曼在告知时采用这项分析，有些断言并无要对方相信的意向。

## 共同意向里的「也这样打算」

[第六章第 108–109 页，注 15](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=121>)

> incompletable contents

地铁乘客有意避免盯着对方，条件是对方也这样打算。把人称换过来，相应的意向中又含有原先的意向。维勒曼引用一家出版社对书籍转手的要求，说明条款中有能读完的规定，同时还有可以反复展开的内容。

### 4055

推论　[`likewiseInJointIntention`](../../PhilosophyLean/RelativityBooks.lean#L2097)

若对我这一意向而言，换了人称以后相应的是你的意向，对你那一意向而言相应的又是我的，而这样的意向在内容上有赖于相应的意向，那么两者的内容彼此相依，从我的意向沿此关系取两次又回到我的意向。

~~~text
∀(I : 𝒰) (counterpart : I → I) (requires : I → I → Prop) (mine yours : I) . counterpart(mine) = yours ⟶ counterpart(yours) = mine ⟶ (∀(i : I) . requires(i,counterpart(i))) ⟶ requires(mine,yours) ∧ requires(yours,mine) ∧ counterpart(counterpart(mine)) = mine
~~~

**范围**　按第 108 页 likewise 和 mutatis mutandis 的说法。requires 指内容如何规定。这里没有给两人拿定主意的时刻排先后。

### 4100

推论　[`uponResale`](../../PhilosophyLean/RelativityBooks.lean#L2072)

若首位购买者受该条件约束，受约束者每次按规定转手时又把相似条件加给下一位购买者，那么不论转手多少次，只要到这一回为止次次按规定转手，受让者就也受这类条件约束。

~~~text
∀(X : 𝒰) (recipient : ℕ → X) (valid : ℕ → Prop) (under : X → Prop) . under(recipient(0)) ⟶ (∀(n : ℕ) . under(recipient(n)) ⟶ valid(n) ⟶ under(recipient(n + 1))) ⟶ ∀(k : ℕ) . (∀(n : ℕ) . n < k ⟶ valid(n)) ⟶ under(recipient(k))
~~~

**范围**　第 108 页引一家英国出版社的版权页。首位购买者记作第零位，valid 包括每次转手履行所需的规定。证明只追踪相似条件的传递。

### 4059

推论　[`passingOnTheCondition`](../../PhilosophyLean/RelativityBooks.lean#L2086)

沿用购买者所受条件与合规转手的规定，在任何一段有限的合规转手之后，现有购买者仍受这类条件约束。他再按规定转手，下一位就也受约束。

~~~text
∀(X : 𝒰) (recipient : ℕ → X) (valid : ℕ → Prop) (under : X → Prop) . under(recipient(0)) ⟶ (∀(n : ℕ) . under(recipient(n)) ⟶ valid(n) ⟶ under(recipient(n + 1))) ⟶ ∀(k : ℕ) . (∀(n : ℕ) . n < k ⟶ valid(n)) ⟶ under(recipient(k)) ∧ (valid(k) ⟶ under(recipient(k + 1)))
~~~

**范围**　维勒曼以一条能写完的规定来比照可以不断展开的内容。最后一次转手写在条件中，没有断言这本书实际上会不断转手。

## 对彼此意向的共同知识

[第四章第 69–70 页，对读第六章第 108 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=83>)

> know that the other knows

第四章还讲到大家须知道别人怎样打算，并知道别人也知道自己的打算，如此下去。这里用可达路径检验这一层层的知道。第六章讲的是意向内容中的相互指涉，见前一组。

### 4056

概念与条件　[`all_depths`](../../PhilosophyLean/RelativityBooks.lean#L2051)

从当前事实起，每层再要求双方各自可达处具备上一层。每个有限层都成立，等价于沿任何有限换位路径都保持该事实。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (p : W → Prop) (w : W) . (∀(n : ℕ) . depth(r, p, n, w)) ↔ common(r, w, p)
~~~

**范围**　用可达性解释共同知识。没有要求形成意向者实际完成无穷次推理。

## 博物馆里并肩看画

[第六章第 109–110 页，尤第 109 页注 16](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=122>)

> viewing a painting

也许只看见身边的人站在画前，连他是在看画还是读说明牌都分不清。共同观看时，自己所见还包括画正由对方与自己同看。对方移开眼睛，画面色形未必变，经验所表象的关系却会变。

### 4057

推论　[`sharingTheView`](../../PhilosophyLean/RelativityBooks.lean#L241)

设共同观看时，看画者既看见对方也在看这幅画，又看见对方看着自己在看这幅画。若共同观看的关系是相互的，那么换到每一方的位置上，这两层所见都以同一幅画为对象。

~~~text
∀(P X : 𝒰) (joint seesOther seesAnotherSee : P → P → X → Prop) . (∀(p q : P) (x : X) . joint(p,q,x) ⟶ seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ⟶ (∀(p q : P) (x : X) . joint(p,q,x) ⟶ joint(q,p,x)) ⟶ ∀(p q : P) (x : X) . joint(p,q,x) ⟶ (seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ∧ (seesOther(q,p,x) ∧ seesAnotherSee(q,p,x))
~~~

**范围**　seesOther(p,q,x) 指 p 看见 q 在看 x。seesAnotherSee 还包含 q 看见 p 正在看 x。原书说的是经验中表象出来的关系。

### 4058

推论　[`readingTheLabel`](../../PhilosophyLean/RelativityBooks.lean#L252)

沿用共同观看时相互看见的两项要求。若两人都在看画，其中一人却没有看到对方在看画，或没有看到对方也看见自己在看画，那么两人虽都看这幅画，却还没有共同观看它。

~~~text
∀(P X : 𝒰) (joint seesOther seesAnotherSee : P → P → X → Prop) (looking : P → X → Prop) . (∀(p q : P) (x : X) . joint(p,q,x) ⟶ seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ⟶ (∀(p q : P) (x : X) . joint(p,q,x) ⟶ joint(q,p,x)) ⟶ ∀(p q : P) (x : X) . looking(p,x) ⟶ looking(q,x) ⟶ (¬seesOther(p,q,x) ∨ ¬seesAnotherSee(p,q,x)) ⟶ looking(p,x) ∧ looking(q,x) ∧ ¬joint(p,q,x)
~~~

**范围**　第 109 页让陌生人实际也在看画。可能在读说明牌，是从看画者的余光所及说。第二项容许看不清对方怎样看自己。

### 4101

推论　[`lookingAway`](../../PhilosophyLean/RelativityBooks.lean#L2111)

若共同看画时，所见内容包含这幅画正由彼此同看，同伴移开目光时所见便不再包含这一层，那么从共同观看到同伴移开目光，经验所表象的内容有了改变。

~~~text
∀(T C : 𝒰) (lookingTogether gaze : T → Prop) (content : T → C) (representsJoint : C → Prop) (u v : T) . (∀(t : T) . lookingTogether(t) ⟶ representsJoint(content(t))) ⟶ (∀(t : T) . ¬gaze(t) ⟶ ¬representsJoint(content(t))) ⟶ lookingTogether(u) ⟶ ¬gaze(v) ⟶ content(u) ≠ content(v)
~~~

**范围**　固定同一位看画者和同一幅画，gaze 指同伴的视线还落在画上。两处关于经验的前提取自第 109 页的叙述。

### 4060

推论　[`coloursAndShapes`](../../PhilosophyLean/RelativityBooks.lean#L2124)

沿用同伴移开目光前后共同观看在所见内容中的变化。若这时视野的色形排列保持不变，便不能用一个只依这种排列而定的函数给出各时刻经验所表象的内容。

~~~text
∀(T C F : 𝒰) (lookingTogether gaze : T → Prop) (content : T → C) (field : T → F) (representsJoint : C → Prop) (u v : T) . (∀(t : T) . lookingTogether(t) ⟶ representsJoint(content(t))) ⟶ (∀(t : T) . ¬gaze(t) ⟶ ¬representsJoint(content(t))) ⟶ lookingTogether(u) ⟶ ¬gaze(v) ⟶ field(u) = field(v) ⟶ ¬(∃(f : F → C) . ∀(t : T) . content(t) = f(field(t)))
~~~

**范围**　第 109 页注 16 说改变可以不涉及色形排列。这里正取这一可能，再推出只给色形时的表示限制。

## 独处时看落日

[第六章第 107、110–111 页，参第 103–104 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=124>)

> undivided attention

躺在床上的孩子从父母对自己的惦念中体会到自己也能给自己作伴。独自在落日下留心看落日，也还能觉察自己独自在此。第 111 页后半开始追究我们在这类活动中珍视的东西。

### 4061

推论　[`attentionOnTheSunset`](../../PhilosophyLean/RelativityBooks.lean#L2138)

若在独处中看落日须觉察到自己独自在此，而又有可能在这样看落日时不专注于自己，那么这种觉察可以伴着全未放在自己身上的注意。不能说有这种觉察就必定在注意自己。

~~~text
∀(X : 𝒰) (solitude attendsSelf aware : X → Prop) . (∀(x : X) . solitude(x) ⟶ aware(x)) ⟶ (∃(x : X) . solitude(x) ∧ ¬attendsSelf(x)) ⟶ (∃(x : X) . aware(x) ∧ ¬attendsSelf(x)) ∧ ¬(∀(x : X) . aware(x) ⟶ attendsSelf(x))
~~~

**范围**　取看落日的可能场合。第 111 页说，独自在这里以及自己正觉察到这一点，都可以只在默会之中。attendsSelf 指专把注意投向自己。

### 4062

推论　[`valuingWhatEnables`](../../PhilosophyLean/RelativityBooks.lean#L2151)

设本章所举的各项活动都以形成客观自我构想的能力为所依。再依维勒曼的主张，珍视这类活动也就理当珍视其中显出的那项能力。那么珍视其中一项活动者也就理当珍视这种能力。

~~~text
∀(P F C : 𝒰) (values : P → F → Prop) (restsOn : F → C → Prop) (committed : P → C → Prop) (functions : F → Prop) (objective : C) . (∀(f : F) . functions(f) ⟶ restsOn(f,objective)) ⟶ (∀(p : P) (f : F) (c : C) . values(p,f) ⟶ restsOn(f,c) ⟶ committed(p,c)) ⟶ ∀(p : P) . (∃(f : F) . functions(f) ∧ values(p,f)) ⟶ committed(p,objective)
~~~

**范围**　restsOn 限于本章所说既使活动可能又在活动中显出的能力。第二项前提是第 103–104 页所说的评价关系。第 115–117 页以友谊、独处等处的感受来说明。

## 具体的人所显出的自我意识

[第六章第 112–116 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=127>)

> a component of love

维勒曼从纳格尔的惊异谈到目光相接，借帕辛斯基对康德崇高论的运用解释他辨认出的爱的一种成分。他又回到看画，相处投契的陌生人也能使人觉得一同看展很可贵。

### 4063

推论　[`wonderAtThePerson`](../../PhilosophyLean/RelativityBooks.lean#L4676)

若留意到某人身上这层张力就有了崇高的体验，且这一体验是爱的一种成分，那么在此人身上察觉到这层张力时，便既有这种体验，也已有对他的爱中的这一成分。

~~~text
∀(P : 𝒰) (noticesTension sublime strand : P → Prop) . (∀(p : P) . noticesTension(p) ⟶ sublime(p)) ⟶ (∀(p : P) . sublime(p) ⟶ strand(p)) ⟶ ∀(p : P) . noticesTension(p) ⟶ sublime(p) ∧ strand(p)
~~~

**范围**　张力指思想内含无尽的自我指涉，而又能从一位具体的人那里把握它的整体。第 114 页讲过帕辛斯基的说法后，维勒曼自己说的是爱的一种成分。

### 4064

推论　[`companyWithAStranger`](../../PhilosophyLean/RelativityBooks.lean#L4687)

若陌生人与看画者原来没有私人交情，而有可能看重一位可相伴的陌生人身上使相伴成为可能的那份人格，那么在可相伴者身上看重这项能力，并不一概须有原来的交情。

~~~text
∀(P : 𝒰) (stranger eligible valued relationship : P → Prop) . (∀(p : P) . stranger(p) ⟶ ¬relationship(p)) ⟶ (∃(p : P) . stranger(p) ∧ eligible(p) ∧ valued(p)) ⟶ ¬(∀(p : P) . eligible(p) ⟶ valued(p) ⟶ relationship(p))
~~~

**范围**　此处取可能的相伴者。第 116 页先说同一位合得来的陌生人结伴也许胜于独游，继而以此说明尚无私人交往时也会看重的东西。

## 孤寂所盼的陪伴和朋友之间的相伴

[第六章第 115–117 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=129>)

> an enlargement of one’s own

只有自己作伴已经不够，便会盼望有更多陪伴。让自己有这份盼望的能力，也使人能够参与所盼望的相伴。维勒曼还注意到，爱一个人会增进同这个人的友谊和相伴之情。

### 4065

推论　[`longingForCompany`](../../PhilosophyLean/RelativityBooks.lean#L4698)

若感到只有自己作伴已经不够的孤寂会使人盼望有更多陪伴，而这份盼望既让人珍视他人的人格，又让人珍视自己尚未实现的可能，那么在这种孤寂中就有这份盼望及其所及的两项珍视。

~~~text
∀(X : 𝒰) (lonely longs valuesOthers valuesOwn : X → Prop) . (∀(x : X) . lonely(x) ⟶ longs(x)) ⟶ (∀(x : X) . longs(x) ⟶ valuesOthers(x) ∧ valuesOwn(x)) ⟶ ∀(x : X) . lonely(x) ⟶ longs(x) ∧ valuesOthers(x) ∧ valuesOwn(x)
~~~

**范围**　第 116 页的扩大，是把独处中的自我觉察扩及共同注意、共同意向等彼此相通的情形。x 只取这里所述的感受。

### 4067

推论　[`friendshipWithTheBeloved`](../../PhilosophyLean/RelativityBooks.lean#L2178)

若爱某人增进同他的友谊，也增进与他的相伴之情，那么对有所爱者，可以指出同一位所爱之人，这两种增益都关乎与他的关系。

~~~text
∀(P : 𝒰) (loves friendship company : P → P → Prop) . (∀(p q : P) . loves(p,q) ⟶ friendship(p,q)) ⟶ (∀(p q : P) . loves(p,q) ⟶ company(p,q)) ⟶ ∀(p : P) . (∃(q : P) . loves(p,q)) ⟶ ∃(q : P) . loves(p,q) ∧ friendship(p,q) ∧ company(p,q)
~~~

**范围**　friendship、company 分别记友谊、相伴得到增益。第 116 页用 with him 承接 someone in particular。所说的爱限于这段在谈的情形。

## 人们能够自发协调时倾向的生活方式

[第六章第 117 页和注 28，对读第五章第 96 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=130>)

> free to converge spontaneously

维勒曼相信这些珍视人格的反应植根于人性。能自发协调时，人们倾向于促成让这些反应得以舒展的生活方式。在这样的生活中完全没有可辨认的道德区分，他判断是不大可能的。

### 4068

推论　[`freeConvergence`](../../PhilosophyLean/RelativityBooks.lean#L3265)

若社群自发协调时所倾向的生活方式适合人们照日常的方式珍视人格，而在这样的生活中，完全没有可辨道德区分的情形不大可能，那么在社群得以自发协调时所偏向的生活里，完全没有这类区分也就不大可能。

~~~text
∀(G W : 𝒰) (free : G → Prop) (favour : G → W → Prop) (hospitable : W → Prop) (unlikelyDark : W → Prop) . (∀(g : G) . free(g) ⟶ ∀(w : W) . favour(g,w) ⟶ hospitable(w)) ⟶ (∀(w : W) . hospitable(w) ⟶ unlikelyDark(w)) ⟶ ∀(g : G) (w : W) . free(g) ⟶ favour(g,w) ⟶ unlikelyDark(w)
~~~

**范围**　free 取第 117 页明写的自发协调条件。favour 记作者所说的偏好。unlikelyDark 保留末句 unlikely 的语气，未给出数值。

## 麦克白的故事和长久流传的文章

[第七章第 119–120 页，注 1](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=132>)

> the tale itself

维勒曼从麦克白说故事毫无所指读起。纳格尔所举的情形显出的是想要做的和实际做到的相去多远。接着维勒曼读纳格尔关于百万年以后的说法，提醒读者注意，若自己的文章能流传那样久，令人高兴的将是一件从眼下就已开始的事。

### 4077

推论　[`theTaleAndItsTelling`](../../PhilosophyLean/RelativityBooks.lean#L229)

就麦克白所说的故事，若毫无所指使故事在这个比喻中显得荒诞，讲它时也就说了通没有意义的话，而想讲故事却说了通无意义的话使这番尝试可笑，那么在这个比喻中故事荒诞，这番尝试可笑。

~~~text
∀(T A : 𝒰) (tells : A → T → Prop) (signifies : T → Prop) (aspires nonsense ridiculous : A → Prop) (emptyTale : T → Prop) (a : A) (t : T) . tells(a,t) ⟶ aspires(a) ⟶ ¬signifies(t) ⟶ (∀(u : T) . ¬signifies(u) ⟶ emptyTale(u)) ⟶ (∀(x : A) (u : T) . tells(x,u) ⟶ ¬signifies(u) ⟶ nonsense(x)) ⟶ (∀(x : A) . aspires(x) ⟶ nonsense(x) ⟶ ridiculous(x)) ⟶ emptyTale(t) ∧ ridiculous(a)
~~~

**范围**　t 记故事，a 记讲它的尝试，emptyTale 取维勒曼在这里对比喻的解释。到第 121 页他才重读纳格尔自己后来所说的荒诞。

### 4070

推论　[`lastingFromNow`](../../PhilosophyLean/RelativityBooks.lean#L2195)

若现在和百万年后是不同的时间，文章一直有人读这一事实既涉及现在又涉及百万年后，而所论事实中关涉现在的在当下就有分量，那么文章的持久流传关涉远期，在当下就有分量，所关涉的时间也不限于百万年后。

~~~text
∀(F T : 𝒰) (concerns : F → T → Prop) (matters : F → Prop) (now later : T) (lasts : F) . now ≠ later ⟶ concerns(lasts,now) ⟶ concerns(lasts,later) ⟶ (∀(f : F) . concerns(f,now) ⟶ matters(f)) ⟶ concerns(lasts,later) ∧ matters(lasts) ∧ ¬(∀(t : T) . concerns(lasts,t) ⟶ t = later)
~~~

**范围**　原文第 120 页说，令他高兴的是从此刻开始的持久。matters 以现在为评价时点。关于现在的事实当下就有分量，依维勒曼在这段答复中的说法列作前提。

## 服阿司匹林和有了自我意识的老鼠

[第七章第 120–121 页、注 2](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=134>)

> a collision within ourselves

维勒曼先后引纳格尔说缓解头痛已足以说明服药的理由，又说还可以追问自己为什么要顾及舒适。纳格尔所设想的老鼠，带着自己放不下的目的和回答不了的疑虑回到原来的生活。这使维勒曼留意到它们在同一个经历者那里可以并存。

### 4078

推论　[`takingAspirin`](../../PhilosophyLean/RelativityBooks.lean#L2270)

若服阿司匹林为的是缓解头痛，缓解不适在这里已足以说明服药有道理，而照顾自己的舒适本身又是可以追问的，那么这次服药有它的根据，而且用来说明它的目的本身正可以追问。

~~~text
∀(A E : 𝒰) (pursues : A → E → Prop) (enough : E → A → Prop) (justified : A → Prop) (canQuestion : E → Prop) (pill : A) (relief : E) . pursues(pill,relief) ⟶ enough(relief,pill) ⟶ (∀(a : A) (e : E) . pursues(a,e) ⟶ enough(e,a) ⟶ justified(a)) ⟶ canQuestion(relief) ⟶ justified(pill) ∧ ∃(e : E) . pursues(pill,e) ∧ enough(e,pill) ∧ canQuestion(e)
~~~

**范围**　第 120 页先后引纳格尔原文第 12、19 页。canQuestion 指可以追问顾及这种舒适的理由，第三项前提说明已给的目的怎样用于这次服药。

### 4079

推论　[`theMouseRemainsAMouse`](../../PhilosophyLean/RelativityBooks.lean#L2281)

在纳格尔的设想中，老鼠有了自我意识，仍得继续过老鼠的生活。有了这种意识便有无法解答的疑虑，继续这种生活又有放不下的目的。于是有一项疑虑和一项目的，同一只老鼠回到自己的生活时，既解答不了这项疑虑，也放不下这项目的。

~~~text
∀(P D A : 𝒰) (becomesAware remains : P → Prop) (cannotAnswer : P → D → Prop) (cannotAbandon : P → A → Prop) (m : P) . becomesAware(m) ⟶ (∀(p : P) . becomesAware(p) ⟶ remains(p)) ⟶ (∀(p : P) . becomesAware(p) ⟶ ∃(d : D) . cannotAnswer(p,d)) ⟶ (∀(p : P) . remains(p) ⟶ ∃(a : A) . cannotAbandon(p,a)) ⟶ ∃(d : D) (a : A) . remains(m) ∧ cannotAnswer(m,d) ∧ cannotAbandon(m,a)
~~~

**范围**　这里的对象只取原设想中带着新得的自我意识回到原来生活中的老鼠。第 121 页维勒曼引它来说明疑虑和认真可以并存。

## 继续支持已经通过的议案

[第七章第 119、121–122 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=134>)

> after having realized

纳格尔原先的听众知道议案已经通过。维勒曼让台上的发言者也已明白这件事，明白以后还在为通过提案说话。电话一例也增入了认出录音的时刻。两条只取改写后的时间关系。

### 4071

推论　[`stillSpeakingAware`](../../PhilosophyLean/RelativityBooks.lean#L2211)

发言者得知议案已经通过，在这段发言里始终记着所知的结果，得知以后还有支持这项议案的话说出口。那么有一个晚于得知的时刻，他既在发言，也知道议案已经通过。

~~~text
∀(speaking aware : ℕ → Prop) (learn : ℕ) . aware(learn) ⟶ (∀(u v : ℕ) . u < v ⟶ aware(u) ⟶ aware(v)) ⟶ (∃(t : ℕ) . learn < t ∧ speaking(t)) ⟶ ∃(t : ℕ) . learn < t ∧ speaking(t) ∧ aware(t)
~~~

**范围**　speaking 指继续为通过这项议案发言。维勒曼在第 121 页末加上当事人已经意识到表决结果，再在第 122 页写听众反应的变化。时间只给这段发言中的事件排序。

### 4106

推论　[`theRecordedVoice`](../../PhilosophyLean/RelativityBooks.lean#L3298)

在通话中，听出是录音以后一直知道这是录音。若听出以后还在求婚，就有一个仍在求婚且知道这是录音的时刻，并有一个更早的时刻已经辨认出录音。

~~~text
∀(T : 𝒰) (after : T → T → Prop) (heardRecording proposes : T → Prop) (knows : T → Prop) . (∀(u t : T) . heardRecording(u) ⟶ after(t,u) ⟶ knows(t)) ⟶ (∃(u t : T) . heardRecording(u) ∧ after(t,u) ∧ proposes(t)) ⟶ ∃(t : T) . proposes(t) ∧ knows(t) ∧ ∃(u : T) . heardRecording(u) ∧ after(t,u)
~~~

**范围**　原文第 119 页引纳格尔时说表白爱情，第 122 页维勒曼改说求婚。heardRecording 指认出了这是录音，after 的第一项在后。

## 任挑一个数和不再需要理由的地方

[第七章第 122–124 页，注 3](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=135>)

> one to ten

从一到十任挑一个数，无所谓答对。需要交代理由而交不出来，才留下这里说的可疑处。维勒曼再引纳格尔写审慎考虑过的选择和理由的终点，谈到我们的构造使我们在哪里觉得已经满足。

### 4072

推论　[`noCorrectNumber`](../../PhilosophyLean/RelativityBooks.lean#L2234)

从一到十任挑一个数，在此范围内没有哪一个数才对的标准。若要求说明为何偏挑这个数须有这种标准，而这里的可疑之处以存在这种要求为前提，那么在范围内任挑一个数，既无须给出这样的理由，也不会因此留下可疑之处。

~~~text
∀(standard required inDoubt : ℕ → Prop) . (∀(n : ℕ) . 1 ≤ n ⟶ n ≤ 10 ⟶ ¬standard(n)) ⟶ (∀(n : ℕ) . required(n) ⟶ standard(n)) ⟶ (∀(n : ℕ) . inDoubt(n) ⟶ required(n)) ⟶ ∀(n : ℕ) . 1 ≤ n ⟶ n ≤ 10 ⟶ ¬required(n) ∧ ¬inDoubt(n)
~~~

**范围**　范围出自第 122 页的邀请语。inDoubt 只指需要交代理由而未能交代所留下的可疑之处。

### 4073

推论　[`atTheEndOfReasons`](../../PhilosophyLean/RelativityBooks.lean#L2222)

依纳格尔的说明，理由到了由人的构造决定的止处，人们便已满足，看不出再找理由的必要。若维勒曼此处说的可疑须有这样的要求，那么到了这里，人们已满足，无须再找理由，也没有这一层可疑。

~~~text
∀(A : 𝒰) (reached satisfied requiresMore doubtful : A → Prop) . (∀(a : A) . reached(a) ⟶ satisfied(a)) ⟶ (∀(a : A) . satisfied(a) ⟶ ¬requiresMore(a)) ⟶ (∀(a : A) . doubtful(a) ⟶ requiresMore(a)) ⟶ ∀(a : A) . reached(a) ⟶ satisfied(a) ∧ ¬requiresMore(a) ∧ ¬doubtful(a)
~~~

**范围**　reached 指考量到了人依自身构造就已知足之处。requiresMore 就当事人觉得有必要继续找而言。维勒曼在第 124 页回用第 122 页所说的未满足的要求。

## 自己生活的特殊性

[第七章第 124–126 页，注 4–5](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=138>)

> The rituals of an alien religion

维勒曼先分辨是一个特定的个体、具有特有的性状、看上去奇异的几层意思，随后再读纳格尔谈局外人眼中的宗教仪式。第 125 页末给出一种确实想超出自身特殊性的志向，第 126 页写他自己怎样看自己的生活。

### 4074

推论　[`fromAParticularStandpoint`](../../PhilosophyLean/RelativityBooks.lean#L2245)

就纳格尔所比的陌生仪式而言，若其中有它特有的细节，而这类细节使这里的外人觉得奇特，那么这里的外人各自都会遇到一个觉得奇特的、这个仪式特有的细节。

~~~text
∀(R D P : 𝒰) (feature : R → D → Prop) (peculiar : R → D → Prop) (outsider : P → R → Prop) (odd : P → D → Prop) (r : R) . (∃(d : D) . feature(r,d) ∧ peculiar(r,d)) ⟶ (∀(p : P) (d : D) . outsider(p,r) ⟶ peculiar(r,d) ⟶ odd(p,d)) ⟶ ∀(p : P) . outsider(p,r) ⟶ ∃(d : D) . feature(r,d) ∧ peculiar(r,d) ∧ odd(p,d)
~~~

**范围**　第 124 页先谈个体、具体的性状与独特的性状。第 125 页写仪式时才有局外人眼里的奇特。odd 留下了觉得奇特的是谁。从特有到显得奇特采用这一段的说明。

### 4075

推论　[`theReachOfTheAspiration`](../../PhilosophyLean/RelativityBooks.lean#L2257)

若这里所说的冲突须有超出自身特殊性的志向，又怀疑这件事能否办到，还须无法相应地调低这份志向，那么确信能够办到而没有这种疑虑的人，或能够相应调低志向的人，都没有这里所说的冲突。

~~~text
∀(P : 𝒰) (aspires doubts canModerate collisionHere trusts : P → Prop) . (∀(p : P) . collisionHere(p) ⟶ aspires(p) ∧ doubts(p)) ⟶ (∀(p : P) . collisionHere(p) ⟶ ¬canModerate(p)) ⟶ (∀(p : P) . trusts(p) ⟶ ¬doubts(p)) ⟶ ∀(p : P) . trusts(p) ∨ canModerate(p) ⟶ ¬collisionHere(p)
~~~

**范围**　第 125 页说到不受评价者偶然特点左右而珍视事物的志向。第 126 页开头的 only 和 if 限定可能有这种冲突的人。trusts 取原句中对这种可能性深信不疑的意思。

### 4102

推论　[`beingThisParticularPerson`](../../PhilosophyLean/RelativityBooks.lean#L2296)

若维勒曼知道自己的生活有它的特殊之处，并不想成为代表所有人的 Everyman，而这层认识同认真之间的冲突须有这种志向，那么他既知道自己生活的特殊之处，也没有这里说的冲突。

~~~text
∀(P : 𝒰) (knowsPeculiarity wantsToBeEveryman clash : P → Prop) (d : P) . knowsPeculiarity(d) ⟶ ¬wantsToBeEveryman(d) ⟶ (∀(p : P) . clash(p) ⟶ wantsToBeEveryman(p)) ⟶ knowsPeculiarity(d) ∧ ¬clash(d)
~~~

**范围**　第 126 页的 Everyman 留在这个人对自己生活的说明里。clash 专指一面看见这种特殊性、一面又有超出特殊性的志向所生的冲突。

## 认真对待道德所需的确信

[第七章第 126–127 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=139>)

> moral seriousness requires

第一条依维勒曼所述的归谬论证，须确信我们所说的道德效力超出地方风习。第二条取维勒曼接着给的充分条件，相信道德进步有可能。两条的主张者和推论方向都不同。

### 4080

推论　[`theReductioHeReports`](../../PhilosophyLean/RelativityBooks.lean#L2306)

若认真对待道德就有一项要求，须确信它有超出当地的效力，而相信只有地方效力的人没有这种确信，再假定有这项要求却无相应的确信会发生文中所说的冲突，那么坚持认真的相对主义者便有这项要求、无相应的确信，因而有这种冲突。

~~~text
∀(P : 𝒰) (serious demandsConviction persuaded localOnly conflict : P → Prop) . (∀(p : P) . serious(p) ⟶ demandsConviction(p)) ⟶ (∀(p : P) . localOnly(p) ⟶ ¬persuaded(p)) ⟶ (∀(p : P) . demandsConviction(p) ⟶ ¬persuaded(p) ⟶ conflict(p)) ⟶ ∀(p : P) . localOnly(p) ⟶ serious(p) ⟶ demandsConviction(p) ∧ ¬persuaded(p) ∧ conflict(p)
~~~

**范围**　第 126 页末把第一项要求归给许多哲学家。要求具有某种确信和实际具有这种确信分别记录。这里先重述维勒曼将要回应的归谬。

### 4081

推论　[`theBeliefThatSuffices`](../../PhilosophyLean/RelativityBooks.lean#L2319)

依维勒曼在此提出的充分条件，只要有一套自己所持的道德，而自己相信这套道德还有进步的可能，便足以认真对待道德。

~~~text
∀(P M : 𝒰) (own believesFurther : P → M → Prop) (serious : P → Prop) . (∀(p : P) (m : M) . own(p,m) ⟶ believesFurther(p,m) ⟶ serious(p)) ⟶ ∀(p : P) . (∃(m : M) . own(p,m) ∧ believesFurther(p,m)) ⟶ serious(p)
~~~

**范围**　第 127 页开头提出相信道德进步可能这一充分条件，随后用于我们自己的道德。believesFurther 记信念，进步的可能属于所信的内容。

## 每种道德从自身发展

[第七章第 127 页，参第一章第 3 页、第五章第 98–99 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=140>)

> serving that function better

维勒曼从各地的道德都称作道德这一点想到共同的作用。要说各自能更好地发挥这种作用，还须承认各自有发展的可能。原文说改进以已有的道德为起点，后来仍可能各有地方特点。

### 4107

推论　[`theQuestionOfAFunction`](../../PhilosophyLean/RelativityBooks.lean#L3310)

若有一种作用构成把这些生活规范都称作道德的根据，因而凡在这个名称所及之列的都起着这样的作用，就有一项作用是这些道德共有的。

~~~text
∀(M F : 𝒰) (countsAsMorality : M → Prop) (serves : M → F → Prop) (ground : F → Prop) . (∃(f : F) . ground(f)) ⟶ (∀(f : F) . ground(f) ⟶ ∀(m : M) . countsAsMorality(m) ⟶ serves(m,f)) ⟶ ∃(f : F) . ∀(m : M) . countsAsMorality(m) ⟶ serves(m,f)
~~~

**范围**　第 127 页说的是由多种道德想到共同的功能，语气是 suggests，随后说 may even entail。ground 记作者在此考虑的功能上的根据。第一章第 3 页还说到家族相似。

### 4076

推论　[`fromEachExistingMorality`](../../PhilosophyLean/RelativityBooks.lean#L266)

若各地的道德都起着某一共同作用，且每一种起这种作用的道德都能从自身发展成更能发挥这种作用的样子，那么对每一种现有的道德，都有一种从它发展出来的可能形态，前后都起该作用，后者把这件事做得更好。

~~~text
∀(M F : 𝒰) (moral : M → Prop) (serves : M → F → Prop) (canDevelop : M → M → Prop) (better : F → M → M → Prop) (f : F) . (∀(m : M) . moral(m) ⟶ serves(m,f)) ⟶ (∀(m : M) . moral(m) ⟶ serves(m,f) ⟶ ∃(n : M) . canDevelop(m,n) ∧ serves(n,f) ∧ better(f,n,m)) ⟶ ∀(m : M) . moral(m) ⟶ ∃(n : M) . serves(m,f) ∧ canDevelop(m,n) ∧ serves(n,f) ∧ better(f,n,m)
~~~

**范围**　维勒曼说，各有地方性的多种道德提示人想到共同作用。共同作用和各自能改进分作前提。可能达到的形态在每一处分别取得。

### 4085

推论　[`developingWithoutConvergence`](../../PhilosophyLean/RelativityBooks.lean#L3346)

若各道德共同起一种作用，又各能从自身发展得更能发挥这种作用，同时还保有本地的特点，那么逐一看来，前后的道德起着同一作用，后者既有改进，又仍可以是当地特有的。

~~~text
∀(M F : 𝒰) (moral : M → Prop) (serves : M → F → Prop) (develops : M → M → Prop) (better : F → M → M → Prop) (f : F) (remainsSpecific : M → M → Prop) . (∀(m : M) . moral(m) ⟶ serves(m,f)) ⟶ (∀(m : M) . moral(m) ⟶ serves(m,f) ⟶ ∃(n : M) . develops(m,n) ∧ serves(n,f) ∧ better(f,n,m) ∧ remainsSpecific(m,n)) ⟶ ∀(m : M) . moral(m) ⟶ ∃(n : M) . serves(m,f) ∧ develops(m,n) ∧ remainsSpecific(m,n) ∧ serves(n,f) ∧ better(f,n,m)
~~~

**范围**　第 4076 项中的发展关系在这里限于仍有地方性的那些发展。维勒曼用 may 说到这项可能，故保留作前提。每处都只同它自身的一种可能发展相比较。

## 结成共同体，分享规范和价值

[第七章第 127 页后半](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=140>)

> particular aspects of our humanity

若拿道德所起的这种作用本身的价值来说明各地的进步，这项价值就得超出各地的界限。维勒曼在这里说到人们怎样结成共同体，以共同的规范和价值表现人性的某些方面。

### 4083

推论　[`aFunctionAndItsValue`](../../PhilosophyLean/RelativityBooks.lean#L3336)

若用道德所起的这种作用本身的价值说明各地为何都应如此改进，须给这种价值以超越各地界限的效力，那么不承认有这份超越效力时，就不能这样说明改进。

~~~text
∀(F : 𝒰) (groundedInValue acrossBoundaries : F → Prop) (f : F) . (∀(u : F) . groundedInValue(u) ⟶ acrossBoundaries(u)) ⟶ ¬acrossBoundaries(f) ⟶ ¬groundedInValue(f)
~~~

**范围**　第 127 页说，这样提出的价值就得跨越任一共同体的界限。groundedInValue 仅指把这种价值用作各处道德进步的共同根据。

### 4084

推论　[`normsInACommunity`](../../PhilosophyLean/RelativityBooks.lean#L3321)

若人们结成共同体，这样的共同体有共同的价值和规范，而这些价值和规范表现人性的某些方面，那么从结成共同体的人们出发，可以指出他们结成的共同体、共有的规范与价值，及其所表现的人性中的某一方面。

~~~text
∀(P C N H : 𝒰) (forms : P → C → Prop) (shares : C → N → Prop) (expresses : N → H → Prop) (aspect : H → Prop) . (∀(p : P) . ∃(c : C) . forms(p,c)) ⟶ (∀(p : P) (c : C) . forms(p,c) ⟶ ∃(n : N) . shares(c,n)) ⟶ (∀(c : C) (n : N) . shares(c,n) ⟶ ∃(h : H) . aspect(h) ∧ expresses(n,h)) ⟶ ∀(p : P) . ∃(c : C) (n : N) (h : H) . forms(p,c) ∧ shares(c,n) ∧ aspect(h) ∧ expresses(n,h)
~~~

**范围**　p 就原段所说结成共同体的人们合在一起取值，n 指其共有的一套规范与价值。它们所表现的人性中的方面随之取出。人有这种生活形式是维勒曼在此接受的前提。

## 已有的进步与继续改进的志向

[第七章第 127 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=140>)

> progress to date

前一项考察把自己已有的道德当作迄今进步的体现，又希望继续改进。后一项回到这一页开头的信念，看相信道德进步可能就足以认真这一说法用到相对主义者身上，怎样回应上一页末所述的归谬。

### 4082

推论　[`aspiringToProgress`](../../PhilosophyLean/RelativityBooks.lean#L3286)

若把本地道德看作迄今进步的体现，又立志继续改进，就足以认真对待道德，那么对同一套道德既有这两种态度又知道它为本地所特有的人，认真对待道德，同时知道自己还望改进的这套道德有其地方性。

~~~text
∀(P M : 𝒰) (embodies hopesForMore peculiar : P → M → Prop) (serious : P → Prop) . (∀(p : P) (m : M) . embodies(p,m) ⟶ hopesForMore(p,m) ⟶ serious(p)) ⟶ ∀(p : P) . (∃(m : M) . embodies(p,m) ∧ hopesForMore(p,m) ∧ peculiar(p,m)) ⟶ serious(p) ∧ ∃(m : M) . peculiar(p,m) ∧ hopesForMore(p,m)
~~~

**范围**　embodies 和 peculiar 都指当事人怎样看待自己的道德。三种态度共处的可能依原段列明，这里考察它们既已同在时能说到哪一步。

### 4086

推论　[`seriousnessWithLocalValidity`](../../PhilosophyLean/RelativityBooks.lean#L3366)

若相信自己的道德能够改进足以认真对待道德，且容许有人有这种信念而没有超出地方效力的确信，那么就可以有认真对待道德而没有那种确信的情形。因而，具有那种确信并非认真的必要条件。

~~~text
∀(P M : 𝒰) (own believesFurther : P → M → Prop) (serious persuaded : P → Prop) . (∀(p : P) (m : M) . own(p,m) ⟶ believesFurther(p,m) ⟶ serious(p)) ⟶ (∃(p : P) (m : M) . own(p,m) ∧ believesFurther(p,m) ∧ ¬persuaded(p)) ⟶ (∃(p : P) . serious(p) ∧ ¬persuaded(p)) ∧ ¬(∀(p : P) . serious(p) ⟶ persuaded(p))
~~~

**范围**　p 取维勒曼认为可能有的立场。存在前提据他对相对主义者所能有的信念的说明。末一项正针对第 126 页末他所转述的必要条件。
