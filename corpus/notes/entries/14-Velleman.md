# 维勒曼　逐条核读

[著述与体系](../../systems/Velleman.md) · [总目](../README.md) · [数据](../readings/14-Velleman.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 地方风习的约束力与道德题材

[2015 年增订第二版，第一章第 1–3 页、注 2，参第五章第 76–77 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=14>)

> subject matter

维勒曼要说明多种道德何以可能各在当地有效。他暂把因近居而不得不经常交往的人们称为共同体。地方道德要约束不怕制裁、不想合群的成员。各地的道德还要有相认的题材，尽管他们对一项具体选择未必谈得上赞成或反对。

### 3951

推论　[`extrinsic_motives_insufficient`](../../PhilosophyLean/RelativityBooks.lean#L831)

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

推论　[`shared_theme_without_clash`](../../PhilosophyLean/RelativityBooks.lean#L843)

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

推论　[`woundNeedsSettlement`](../../PhilosophyLean/RelativityBooks.lean#L859)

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

推论　[`deliberationOnScreen`](../../PhilosophyLean/RelativityBooks.lean#L872)

若有一幕显出盘算而还不显得真在想，又有一幕显得真在想且像是觉察到自己的状态，则显出盘算尚不足以使角色显得真在想。可取相异的两幕，一幕显出盘算，另一幕显得真在想且有这份自觉。

~~~text
∀(S : 𝒰) (showsDeliberation, seemsToThink, seemsAware : S → Prop) . (∃(s : S) . showsDeliberation(s) ∧ ¬seemsToThink(s)) ⟶ (∃(s : S) . seemsToThink(s) ∧ seemsAware(s)) ⟶ ¬(∀(s : S) . showsDeliberation(s) ⟶ seemsToThink(s)) ∧ (∃(x, y : S) . x ≠ y ∧ showsDeliberation(x) ∧ seemsToThink(y) ∧ seemsAware(y))
~~~

**范围**　两幕都见于维勒曼转引的动画师回忆。「真在想」指观感。把狗朝镜头哼一声解作自觉的表现，是维勒曼的解释。

### 3957

推论　[`adaptingWhatIsSaid`](../../PhilosophyLean/RelativityBooks.lean#L4734)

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

推论　[`lookingAroundCorner`](../../PhilosophyLean/RelativityBooks.lean#L4693)

若看见拐角那边须有化身转身去看的动作，化身这样转又须玩家给出能促成该动作的输入，则凡玩家得以看见的这类场合，都有一次转身和玩家促成它的输入。

~~~text
∀(S, I, M : 𝒰) (sees : S → Prop) (turns : S → M → Prop) (supplies : S → I → Prop) (moves : I → M → Prop) . (∀(s : S) . sees(s) ⟶ (∃(m : M) . turns(s,m))) ⟶ (∀(s : S) (m : M) . turns(s,m) ⟶ (∃(i : I) . supplies(s,i) ∧ moves(i,m))) ⟶ (∀(s : S) . sees(s) ⟶ (∃(m : M) (i : I) . turns(s,m) ∧ supplies(s,i) ∧ moves(i,m)))
~~~

**范围**　依第 7 页注 3 所限的游戏取例。第 8 页注 5 说视点有时稍在化身的后上方。这里无需把视点固定在化身眼睛的位置。

### 3960

推论　[`skilledManipulation`](../../PhilosophyLean/RelativityBooks.lean#L4706)

设熟练运用化身时意在游戏中有所作为，仍要用到手上的动作，这些细部动作已不逐项列入明确意向。只要有这种熟练操作，就有一次行动是有意做的，所用的某个手上动作却不曾明确打算。并非凡有意为之的行动都要逐项打算用到的动作。

~~~text
∀(A, K : 𝒰) (skilled, intendsAct : A → Prop) (uses, explicitlyIntends : A → K → Prop) . (∀(a : A) . skilled(a) ⟶ intendsAct(a) ∧ (∃(k : K) . uses(a,k))) ⟶ (∀(a : A) (k : K) . skilled(a) ⟶ uses(a,k) ⟶ ¬explicitlyIntends(a,k)) ⟶ (∃(a : A) . skilled(a)) ⟶ (∃(a : A) (k : K) . intendsAct(a) ∧ uses(a,k) ∧ ¬explicitlyIntends(a,k)) ∧ ¬(∀(a : A) (k : K) . intendsAct(a) ⟶ uses(a,k) ⟶ explicitlyIntends(a,k))
~~~

**范围**　K 仅取打字时各指的移动这类细部。第 12 页注 8 在这里保留 intention 作为规划和瞄准的两种用法。

### 3961

推论　[`firstPersonReference`](../../PhilosophyLean/RelativityBooks.lean#L4721)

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

推论　[`actingWithAvatar`](../../PhilosophyLean/RelativityBooks.lean#L6047) · [C51](../../READINGS.md#c51)

若在所取的每次化身行动中，都有一项由玩家自己的信念和欲望促成的意向直接支配它，而这样的支配足以使动作具有身体行动中有关施事的特征，则所取的每次化身行动都具有这一特征。

~~~text
∀(I, A : 𝒰) (ownMotive : I → Prop) (directs : I → A → Prop) (withAvatar, bodilyAgency : A → Prop) . (∀(a : A) . withAvatar(a) ⟶ (∃(i : I) . ownMotive(i) ∧ directs(i,a))) ⟶ (∀(i : I) (a : A) . ownMotive(i) ⟶ directs(i,a) ⟶ bodilyAgency(a)) ⟶ (∀(a : A) . withAvatar(a) ⟶ bodilyAgency(a))
~~~

**范围**　这里取长时间使用同一化身、已经熟练的玩家。两处都指同一项意向。第二项前提采用第 14 页对身体行动的分析。

### 3958

推论　[`growingIntoTheSuit`](../../PhilosophyLean/RelativityBooks.lean#L6060) · [C52](../../READINGS.md#c52)

若有一种性情与化身的外表相称，且已在举止中表现出来，若据此可以预期玩家会养成相应性情，进而可以预期它会引导后来的行动，就有这样一种性情，与外表相称，见于举止，两项预期也都关乎它。

~~~text
∀(T : 𝒰) (fits, enacted, expectAcquisition, expectToGuide : T → Prop) . (∃(t : T) . fits(t) ∧ enacted(t)) ⟶ (∀(t : T) . fits(t) ⟶ enacted(t) ⟶ expectAcquisition(t)) ⟶ (∀(t : T) . expectAcquisition(t) ⟶ expectToGuide(t)) ⟶ (∃(t : T) . fits(t) ∧ enacted(t) ∧ expectAcquisition(t) ∧ expectToGuide(t))
~~~

**范围**　第 21 页从乐手穿上西装说到玩家，原文用 should。第二项前提写入这个类比所许可的预期。后文玩家说自己害羞，维勒曼用这句话印证推断。这里没有把所有玩家都已养成相应性情写进结论。

### 4088

推论　[`selvesOfOneMind`](../../PhilosophyLean/RelativityBooks.lean#L6073) · [C53](../../READINGS.md#c53)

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

推论　[`continuingToLiveTogether`](../../PhilosophyLean/RelativityBooks.lean#L1187)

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

推论　[`northFromHere`](../../PhilosophyLean/RelativityBooks.lean#L1209)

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

推论　[`reasonsWithAllFacts`](../../PhilosophyLean/RelativityBooks.lean#L1197)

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

推论　[`potentialBasisOfAnAction`](../../PhilosophyLean/RelativityBooks.lean#L4757)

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

推论　[`proposalForAnyAgent`](../../PhilosophyLean/RelativityBooks.lean#L4791)

设一项欲望合格须有所说行动有助于满足它，也须能照章中所说一致地提出它作充分理由。若按这项提议，任何理性行动者都能认出它有这样的资格，那么欲望合格时，该行动有助于满足它，也没有哪位理性行动者认不出这份提议所说的理由资格。

~~~text
∀(D R : 𝒰) (tends, proposal, admissible : D → Prop) (canRecognize : R → D → Prop) . (∀(d : D) . admissible(d) ⟶ tends(d) ∧ proposal(d)) ⟶ (∀(d : D) . proposal(d) ⟶ ∀(r : R) . canRecognize(r,d)) ⟶ ∀(d : D) . admissible(d) ⟶ tends(d) ∧ ¬(∃(r : R) . ¬canRecognize(r,d))
~~~

**范围**　固定这项行动。canRecognize 指按提议可以承认欲望是充分理由。提议能否自洽另由 proposal 记下。依第 32 页注 20，本条采用维勒曼在此处选取的康德读法。

### 3967

推论　[`respectBlocksTheDesire`](../../PhilosophyLean/RelativityBooks.lean#L4816)

设在所取的反事实场合中，欲望不合理由条件时，敬重自主便会制止该欲望起作用，而受到制止的欲望不能促成所论举动。那么在每一个这样的场合，欲望不合条件就不会由它促成该举动。

~~~text
∀(W : 𝒰) (related : W → Prop) (moves fits inhibits : W → Prop) . (∀(w : W) . related(w) ⟶ ¬fits(w) ⟶ inhibits(w)) ⟶ (∀(w : W) . inhibits(w) ⟶ ¬moves(w)) ⟶ ∀(w : W) . related(w) ⟶ ¬fits(w) ⟶ ¬moves(w)
~~~

**范围**　related 限定维勒曼反设欲望与行动之间缺少这种理由关系时所考察的场合。moves 指这项欲望的因果作用。

### 3968

推论　[`agencyWithoutThisConception`](../../PhilosophyLean/RelativityBooks.lean#L4804)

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

推论　[`claimInReciprocity`](../../PhilosophyLean/RelativityBooks.lean#L74)

依所引互惠习俗，若蒙受损失便应得相应回报，应得回报便有根据期待补偿，那么就同一项损失，受损者既应得回报，也有根据期待补偿。

~~~text
∀(P L : 𝒰) (suffers owed expects : P → L → Prop) . (∀(p : P) (l : L) . suffers(p,l) ⟶ owed(p,l)) ⟶ (∀(p : P) (l : L) . owed(p,l) ⟶ expects(p,l)) ⟶ ∀(p : P) (l : L) . suffers(p,l) ⟶ owed(p,l) ∧ expects(p,l)
~~~

**范围**　据维勒曼转引席费林对卡卢利人的记述。expects 指有根据期待补偿。引文说，得到补偿的希望往往极为渺茫。

### 3972

推论　[`angerAfterLoss`](../../PhilosophyLean/RelativityBooks.lean#L85)

依前条互惠关系所给的两项条件，再依维勒曼对跺脚申诉的解释，蒙受损失而有根据期待补偿者在这样申诉时，损失本身给了他这样做的理由。于是对所举的申诉，受损者应得回报，所说的损失也就是申诉的理由。

~~~text
∀(P L : 𝒰) (suffers owed expects stamps grounds : P → L → Prop) . (∀(p : P) (l : L) . suffers(p,l) ⟶ owed(p,l)) ⟶ (∀(p : P) (l : L) . owed(p,l) ⟶ expects(p,l)) ⟶ (∀(p : P) (l : L) . suffers(p,l) ⟶ expects(p,l) ⟶ stamps(p,l) ⟶ grounds(p,l)) ⟶ ∀(p : P) (l : L) . suffers(p,l) ⟶ stamps(p,l) ⟶ owed(p,l) ∧ grounds(p,l)
~~~

**范围**　stamps 限于引文中肇事者已经避开，受损者跺脚叫喊以求旁人支持的情形。由损失说到行动的理由这一步出自维勒曼。席费林所记的说法是 may。

### 3973

推论　[`enactingTheInjuredRole`](../../PhilosophyLean/RelativityBooks.lean#L1221)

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

推论　[`guidanceInFirstPerson`](../../PhilosophyLean/RelativityBooks.lean#L4826)

若把关于某种行动者的说明用于持此理解的自己，就得到怎样行动的指引，而要按这种理解行动的承诺使该指引对自己有约束力，则这样理解自己并作出相应承诺的行动者，在有所说说明时既有指引，也受其约束。

~~~text
∀(P C : 𝒰) (held : P → C → Prop) (account : C → Prop) (direction committed binds : P → C → Prop) . (∀(p : P) (c : C) . held(p,c) ⟶ account(c) ⟶ direction(p,c)) ⟶ (∀(p : P) (c : C) . committed(p,c) ⟶ direction(p,c) ⟶ binds(p,c)) ⟶ ∀(p : P) (c : C) . held(p,c) ⟶ account(c) ⟶ committed(p,c) ⟶ direction(p,c) ∧ binds(p,c)
~~~

**范围**　held 指行动者持有这一理解，account 记相应的行动说明，direction 取这份说明的第一人称用法。第 34 页说到「应当」时已用上行动者本有的承诺。

### 3970

推论　[`proposingLawAsAnUndertaking`](../../PhilosophyLean/RelativityBooks.lean#L4838)

沿用前条从自我理解到指引、从承诺到约束两项条件。设有关普遍法则之提议的行动说明成立，且持这种理解者决意使举动出于自己时，便决意按这种理解行事。那么决意使举动出于自己又持这种理解者，就得照相应的指引去做。

~~~text
∀(P C : 𝒰) (held : P → C → Prop) (account : C → Prop) (direction committed binds : P → C → Prop) (law : C) (undertakes : P → Prop) . (∀(p : P) (c : C) . held(p,c) ⟶ account(c) ⟶ direction(p,c)) ⟶ (∀(p : P) (c : C) . committed(p,c) ⟶ direction(p,c) ⟶ binds(p,c)) ⟶ account(law) ⟶ (∀(p : P) . undertakes(p) ⟶ held(p,law) ⟶ committed(p,law)) ⟶ ∀(p : P) . undertakes(p) ⟶ held(p,law) ⟶ binds(p,law)
~~~

**范围**　law 指维勒曼采用的康德式理解。undertakes 记要使举动出于自己的承诺，committed 另记按所持的具体理解行动的承诺。这里把这一步的根据写明。

### 3971

推论　[`perspectiveOfShould`](../../PhilosophyLean/RelativityBooks.lean#L4850)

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

概念与条件　[`commitmentInTheRole`](../../PhilosophyLean/RelativityBooks.lean#L4860)

若角色 r 所规定的承诺对象就是 r，那么对每次举动，既合于 r 又部分出于对所指角色的承诺，恰好就是既合于 r 又部分出于对 r 的承诺。

~~~text
∀(R X : 𝒰) (deed moved : R → X → Prop) (ref : R → R) (r : R) . ref(r) = r ⟶ ∀(x : X) . (deed(r,x) ∧ moved(ref(r),x)) ↔ (deed(r,x) ∧ moved(r,x))
~~~

**范围**　deed 记内容具体的行为要求，moved 记这份承诺对该次举动起了作用。ref 只管承诺的对象。按第 36 页，角色正因另有举动的规定才有实质内容。

### 3975

概念与条件　[`beingAWaiterHereby`](../../PhilosophyLean/RelativityBooks.lean#L4879)

服务员角色若指回本身，且真正履行这一角色就是按其规定行事，又部分地出于承担所指角色的承诺，那么在已经有了规定的举动时，真正履行角色就取决于对服务员角色的这份承诺是否参与促成举动。

~~~text
∀(R X : 𝒰) (deed moved authentic : R → X → Prop) (ref : R → R) (waiter : R) . ref(waiter) = waiter ⟶ (∀(x : X) . authentic(waiter,x) ↔ deed(waiter,x) ∧ moved(ref(waiter),x)) ⟶ ∀(x : X) . deed(waiter,x) ⟶ (authentic(waiter,x) ↔ moved(waiter,x))
~~~

**范围**　第 36 页的 hereby 指由于自己这样承担和行事而成为服务员。这里照维勒曼的分析给出履行条件，不涉及受雇的日期。

### 3976

推论　[`autonomyOutOfCommitment`](../../PhilosophyLean/RelativityBooks.lean#L4869)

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

推论　[`forceOutsideRome`](../../PhilosophyLean/RelativityBooks.lean#L1640)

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

推论　[`languageHereAndThere`](../../PhilosophyLean/RelativityBooks.lean#L1629)

若「这里」指发话地，某处讲西班牙语这句话的真假在任何评定地点都由该处讲不讲西班牙语而定，又有 Quintopino 讲西班牙语、Podunk 不讲，那么在两处说「这里讲西班牙语」所指不同。无论在哪儿评定，前一处说出的命题都真，后一处说出的命题都假。

~~~text
∀(P : 𝒰) (speaks : P → Prop) (content : P → P) (truth : P → P → Prop) (q p : P) . (∀(x : P) . content(x) = x) ⟶ (∀(x y : P) . truth(x,y) ↔ speaks(x)) ⟶ speaks(q) ⟶ ¬speaks(p) ⟶ content(q) ≠ content(p) ∧ ∀(y : P) . truth(content(q),y) ∧ ¬truth(content(p),y)
~~~

**范围**　content 仅记命题中由「这里」给出的地点。truth 的第二个参数记作判断时身在何处。两地的语言取自维勒曼为这一类比所作的简化。

### 3978

推论　[`locatingAConversation`](../../PhilosophyLean/RelativityBooks.lean#L1650)

若 Quintopino 讲西班牙语，此处便是 Quintopino，那么所指的语言只要是西班牙语，就在此处通行。

~~~text
∀(P L : 𝒰) (localSpeech : P → L → Prop) (here q : P) (spanish : L) . localSpeech(q,spanish) ⟶ here = q ⟶ ∀(l : L) . l = spanish ⟶ localSpeech(here,l)
~~~

**范围**　第 38 页把认出此处就是那个有名称的地方写作听者所需的知识。公式只取听者据此所做的代换。要让当地人听懂这一点留给下一步。

### 4095

推论　[`languageOfInterlocutors`](../../PhilosophyLean/RelativityBooks.lean#L1660)

若 Quintopino 讲西班牙语，眼下就在当地，而想让这里的听者听懂就得讲他们的语言，那么要使他们听懂，就得讲西班牙语。

~~~text
∀(P L : 𝒰) (localSpeech : P → L → Prop) (here q : P) (spanish : L) (aim : Prop) (required : L → Prop) . localSpeech(q,spanish) ⟶ here = q ⟶ (∀(l : L) . aim ⟶ localSpeech(here,l) ⟶ required(l)) ⟶ (aim ⟶ required(spanish))
~~~

**范围**　原文第 38 页保留想让当地人听懂这个条件。这里取第 40 页双方各只会一种语言的简化情形。required 就这次交谈的目的说。

### 3979

推论　[`languageAlongEncounters`](../../PhilosophyLean/RelativityBooks.lean#L1670)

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

推论　[`readingALectureWell`](../../PhilosophyLean/RelativityBooks.lean#L1697)

就维勒曼这一次讲课而言，若他想把某项活动做好时，也想把为此安排的各项工作做好，讲课要先撰稿再朗读，朗读又要说得清楚而有精神，那么他想讲好这一课，就也想写好、念好，并把话说得清楚而有精神。

~~~text
∀(A : 𝒰) (aim : A → Prop) (byWayOf : A → A → Prop) (lecture write read speak : A) . (∀(x y : A) . aim(x) ⟶ byWayOf(x,y) ⟶ aim(y)) ⟶ byWayOf(lecture,write) ⟶ byWayOf(lecture,read) ⟶ byWayOf(read,speak) ⟶ aim(lecture) ⟶ aim(write) ∧ aim(read) ∧ aim(speak)
~~~

**范围**　aim 记想做好，byWayOf 只取他为讲课安排的工作。式中留着朗读这一层。第 42 页各处说的都是他试图做到的事。

### 3980

推论　[`entertainingOnCourt`](../../PhilosophyLean/RelativityBooks.lean#L1684)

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

推论　[`interpretingAndMakingInterpretable`](../../PhilosophyLean/RelativityBooks.lean#L4912)

设同用一套图式的人能照它把自己的举动做得让对方能懂，也能照它解读对方。凡有共用图式的双方，就有同一套图式，能供每一方向对方表明所做的事，也能供对方解读。

~~~text
∀(P S : 𝒰) (uses : P → S → Prop) (canRead canShow : P → P → S → Prop) . (∀(p q : P) (s : S) . uses(p,s) ⟶ uses(q,s) ⟶ canShow(p,q,s) ∧ canRead(p,q,s)) ⟶ ∀(p q : P) . (∃(s : S) . uses(p,s) ∧ uses(q,s)) ⟶ ∃(s : S) . canShow(p,q,s) ∧ canRead(q,p,s) ∧ canShow(q,p,s) ∧ canRead(p,q,s)
~~~

**范围**　canShow 和 canRead 依原段分别指安排行为和理解行为的能力。这里只写图式能用来做什么。下条另论故意不让人看懂。

### 3986

推论　[`intendingToBeUnintelligible`](../../PhilosophyLean/RelativityBooks.lean#L4926)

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

推论　[`tellingWhatIsBeingDone`](../../PhilosophyLean/RelativityBooks.lean#L4890)

若依行动者想把什么做好来辨认活动，需要看的人也懂得怎样算做好，那么不懂怎样算把孩子逗好的人，便不能据此在球场上辨认出大人这一次是在逗孩子。

~~~text
∀(P A : 𝒰) (canTell senseOfWell : P → A → Prop) (entertain : A) . (∀(p : P) (a : A) . canTell(p,a) ⟶ senseOfWell(p,a)) ⟶ ∀(p : P) . ¬senseOfWell(p,entertain) ⟶ ¬canTell(p,entertain)
~~~

**范围**　第 50 页这里说的是看出大人在做哪件事。entertain 指大人装作打网球来逗孩子。

### 3984

推论　[`sharedDistinctionAndCommitment`](../../PhilosophyLean/RelativityBooks.lean#L4900)

设用来把举动做成自己的行动的这项共同区分，在这种行动理解下不可缺，而不可缺的区分会因行动者的承诺而有约束力。那么已有这份承诺且依这样的区分行事者，有一项他切实依据而又对他有约束力的区分。

~~~text
∀(P D : 𝒰) (committed : P → Prop) (uses indispensable binds : P → D → Prop) . (∀(p : P) (d : D) . uses(p,d) ⟶ indispensable(p,d)) ⟶ (∀(p : P) (d : D) . committed(p) ⟶ indispensable(p,d) ⟶ binds(p,d)) ⟶ ∀(p : P) . committed(p) ⟶ (∃(d : D) . uses(p,d)) ⟶ ∃(d : D) . uses(p,d) ∧ binds(p,d)
~~~

**范围**　uses 取维勒曼对亚里士多德的读法，指靠共同养成的分寸来区分做得好坏。前项说行动中少不了这项区分，后项说明这份约束力同自己的承诺的关系。

### 3982

概念与条件　[`anticipated_uptake`](../../PhilosophyLean/RelativityBooks.lean#L1711)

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

推论　[`private_collapse_breaks_interpretation`](../../PhilosophyLean/RelativityBooks.lean#L1724)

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

辅助引理　[`before_twice`](../../PhilosophyLean/RelativityBooks.lean#L4943)

某时之前已有甲，且每一次甲之前都有乙，则该时之前已有乙。

~~~text
∀(p, q : ℕ → Prop) (n : ℕ) . before(p, n) ⟶ (∀(t : ℕ) . p(t) ⟶ before(q, t)) ⟶ before(q, n)
~~~

**范围**　把两个有先后的具体时点接起来，未要求紧邻。

### 4109

辅助引理　[`no_first`](../../PhilosophyLean/RelativityBooks.lean#L4949)

若某事每次发生都须在更早时已发生过，则它在任何时点都不发生。

~~~text
∀(p : ℕ → Prop) . (∀(n : ℕ) . p(n) ⟶ before(p, n)) ⟶ (∀(n : ℕ) . ¬p(n))
~~~

**范围**　用自然数的良基性。时间容许无穷向前回溯时这一步须重查。

### 3987

推论　[`explicit_only`](../../PhilosophyLean/RelativityBooks.lean#L4975)

设先有行动经验才有明确观念，先有观念才有承诺。每次行动若还须先有明确承诺，则从未有行动。

~~~text
∀(h : History) . learned(h) ⟶ (∀(n : ℕ) . action(h, n) ⟶ before(pledge(h), n)) ⟶ (∀(n : ℕ) . ¬action(h, n))
~~~

**范围**　困难来自时间次序。角色概念回指本身没有规定这种先后。

### 3988

推论　[`firstDeedAndIdea`](../../PhilosophyLean/RelativityBooks.lean#L4982)

若形成明确观念以前须有行动经验，明确承诺以前又须有这项观念，那么在首次行动以前，既未有这样的明确观念，也未有这样的明确承诺。

~~~text
∀(h : History) (n : ℕ) . learned(h) ⟶ History.action(h,n) ⟶ ¬before(History.action(h),n) ⟶ ¬before(History.explicitIdea(h),n) ∧ ¬before(History.pledge(h),n)
~~~

**范围**　before 指严格在先。这里从第 50 页开头设想的学习次序看第一次行动。下一段回到解释人类举止的需要。

### 3989

推论　[`actingByASharedSchema`](../../PhilosophyLean/RelativityBooks.lean#L4992)

保留前述形成明确观念的次序，另设先已有从解释者的位置看自己的能力和共有图式，继而以符合图式为目标，便成了行动者。若在这样做以前还没有行动，就有这次行动，先前却没有把成为行动者明说为目标的承诺。

~~~text
∀(h : History) . learned(h) ⟶ (∀(n : ℕ) . firstRoute(h,n) ⟶ History.action(h,n)) ⟶ ∀(n : ℕ) . firstRoute(h,n) ⟶ ¬before(History.action(h),n) ⟶ History.action(h,n) ∧ ¬before(History.pledge(h),n)
~~~

**范围**　由图式到行动采用第 50–51 页维勒曼自己的推想。firstRoute 记这几项条件。用先后次序写出解释，未给这些变化断代。

### 3990

推论　[`purposeOfTheSchema`](../../PhilosophyLean/RelativityBooks.lean#L5003)

设原来用来互相解读的图式一经人们用作塑造举止的目标，就成为对如何行动的理解。若已有一套这样使用的共有图式，那么同一图式既曾供人彼此解读，也已成为对行动的理解，并在塑造行为。

~~~text
∀(S : 𝒰) (shared moulds conception : S → Prop) . (∀(s : S) . shared(s) ⟶ moulds(s) ⟶ conception(s)) ⟶ (∃(s : S) . shared(s) ∧ moulds(s)) ⟶ ∃(s : S) . shared(s) ∧ conception(s) ∧ moulds(s)
~~~

**范围**　原文第 51 页说的是已有的解释图式获得了这样的作用。shared 按图式原来供人相互理解的用途说。比较图式时维勒曼还会用到这个用途。

### 3991

推论　[`better_schema_not_yet_available`](../../PhilosophyLean/RelativityBooks.lean#L1735)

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

例证　[`matching_and_anticipating`](../../PhilosophyLean/RelativityBooks.lean#L1869)

任取两项之一，双方都这样做又都预期如此，就都做了自己准确预期对方会做的事。也能让双方做法一样却不满足这种预期关系。

~~~text
(∀(a : 𝔹) . followsOthers(λ(x : 𝔹) . a, λ(x : 𝔹) . a)) ∧ (∃(act, expect : 𝔹 → 𝔹) . act(false) = act(true) ∧ ¬followsOthers(act, expect))
~~~

**范围**　模型记录了行为和预期的相合。行动因这种预期而发生还须另证。

### 3994

推论　[`gaze_needs_context`](../../PhilosophyLean/RelativityBooks.lean#L1881)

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

概念与条件　[`extension_criterion`](../../PhilosophyLean/RelativityBooks.lean#L1897)

给定可判等的信号和已协调的图式。保留所有旧表现还能增添一种能被认出的行动，恰当还剩至少一个原来没用的信号。

~~~text
∀(A, S : 𝒰) (inst : DecidableEq(S)) (s : Schema(A, S)) . Coordinated(s) ⟶ ((∃(t : Schema(Option(A), S)) . publicExtension(s, t)) ↔ (∃(z : S) . ∀(a : A) . perform(s, a) ≠ z))
~~~

**范围**　信号范围固定，新旧都须能解读。没有排除先做出别人认不出的新事。

### 3996

推论　[`ambiguous_signal`](../../PhilosophyLean/RelativityBooks.lean#L104)

在图式 s 中，若不同行动 a、b 的完整表现相同，则 s 未达成逐项协调，而且这两项不能都按原意被认出。

~~~text
∀(A, S : 𝒰) (s : Schema(A, S)) (a, b : A) . a ≠ b ⟶ perform(s, a) = perform(s, b) ⟶ ¬Coordinated(s) ∧ ¬(recognized(s, a) ∧ recognized(s, b))
~~~

**范围**　只把解读时用得到的线索算进表现。每种表现只赋一种读法。

### 3997

例证　[`context_reopens_extension`](../../PhilosophyLean/RelativityBooks.lean#L1923)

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

例证　[`shared_category_not_shared_concept`](../../PhilosophyLean/RelativityBooks.lean#L1960)

可以每地每例各有概念可归。一地有单个概念覆盖两例，另一地却找不到这种概念。

~~~text
∃(recognizes : 𝔹 → 𝔹 → 𝔹 → Prop) . (∀(place, token : 𝔹) . ∃(concept : 𝔹) . recognizes(place, concept, token)) ∧ (∃(concept : 𝔹) . ∀(token : 𝔹) . recognizes(true, concept, token)) ∧ ¬(∃(concept : 𝔹) . ∀(token : 𝔹) . recognizes(false, concept, token))
~~~

**范围**　概念归类只给了二例二地。一个词的有无并不能穷尽描述办法。

### 3999

推论　[`collapse_blocks_recovery`](../../PhilosophyLean/RelativityBooks.lean#L1945)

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

推论　[`presentation_not_among_candidates`](../../PhilosophyLean/RelativityBooks.lean#L1992)

按给定的应答表，裸断言、明说有人报告、表示可能、请人考虑，各自至少有一项应答的适当性与传闻式呈示不同。

~~~text
∀(m : Move) . m ≠ reportative ⟶ (∃(q : Probe) . ¬(felicitous(reportative, q) ↔ felicitous(m, q)))
~~~

**范围**　先给定五种说法与三种应答的判定。没有穷尽英语说法，也未直接检验塞尔的全部分类。

### 4001

反例　[`perceived_falsity_underdetermines_intent`](../../PhilosophyLean/RelativityBooks.lean#L2003)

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

反例　[`each_knows_but_not_common`](../../PhilosophyLean/RelativityBooks.lean#L2041)

街上确有共用分类，双方也各自知道，却没有关于它的共同知识。

~~~text
[shared : Scene → Prop ≔ λ(x : Scene) . x ≠ gathering] shared(street) ∧ everyone(indistinguishable, street, shared) ∧ ¬common(indistinguishable, street, shared)
~~~

**范围**　甲还容许是门口，乙在门口还容许是聚会，而聚会时分类不再共用。失败出现在两步之后。

### 4003

概念与条件　[`signal_criterion`](../../PhilosophyLean/RelativityBooks.lean#L5033)

各人以自身线索相同为不可辨时，共同知识等价于各有一组认可线索，当下双方都认出，且任何地方一方认出就保证事实成立和双方都认出。

~~~text
∀(C, W : 𝒰) (see : 𝔹 → W → C) (w : W) (p : W → Prop) . common(sameCue(see), w, p) ↔ sharedSignal(see, w, p)
~~~

**范围**　不要求双方亲见同一信号。可用经有限次换位可达处出现的线索构造这两组。

### 4004

反例　[`tacit_without_assurance`](../../PhilosophyLean/RelativityBooks.lean#L5053)

各人用他当下所见单独就能保证分类共用，却不存在上述相互保证的认可办法。

~~~text
[p : Scene → Prop ≔ λ(x : Scene) . x ≠ gathering] (∀(i : 𝔹) (x : Scene) . cue(i, x) = cue(i, street) ⟶ p(x)) ∧ ¬sharedSignal(cue, street, p)
~~~

**范围**　仍用街上、门口和聚会。这种严格排除错误的解释与作者容许有根据而不确定的信心须分开。

### 4097

辅助引理　[`common_transfer`](../../PhilosophyLean/RelativityBooks.lean#L2022)

若每一情形下甲都推出乙，且甲在此为共同知识，则乙在此真，双方各自知道乙，乙也为共同知识。

~~~text
∀(W : 𝒰) (r : 𝔹 → W → W → Prop) (w : W) (p, q : W → Prop) . (∀(x : W) . p(x) ⟶ q(x)) ⟶ common(r, w, p) ⟶ q(w) ∧ everyone(r, w, q) ∧ common(r, w, q)
~~~

**范围**　分别取零步、一步和任意有限步。蕴涵须在各处适用。

### 4005

推论　[`taxonomy_for_joint_plans`](../../PhilosophyLean/RelativityBooks.lean#L2059)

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

概念与条件　[`firstLayer`](../../PhilosophyLean/RelativityBooks.lean#L6182)

第一层在街上成立，在门口成立恰当 k 不大于 d，在聚会不成立。

~~~text
∀(k, d : ℕ) . layer(k, d, 1, street) ∧ (layer(k, d, 1, doorway) ↔ k ≤ d) ∧ ¬layer(k, d, 1, gathering)
~~~

**范围**　甲混同街上与门口，乙混同门口与聚会。自然数不等式容许零值，读成通常的正权数时另取 d 大于零。

### 4007

推论　[`exactThreshold`](../../PhilosophyLean/RelativityBooks.lean#L6210)

当 k 大于 1、d 大于零时，街上第二层成立与各层全成立分别等价于 k 不大于 d。

~~~text
∀(k, d : ℕ) . 1 < k ⟶ 0 < d ⟶ (layer(k, d, 2, street) ↔ k ≤ d) ∧ ((∀(n : ℕ) . layer(k, d, n, street)) ↔ k ≤ d)
~~~

**范围**　若门口第一层失手，甲在街上对第一层的支持与反对权数之比只剩 1 比 d。

### 4008

推论　[`stableLayers`](../../PhilosophyLean/RelativityBooks.lean#L6193)

只要 d 至少为 k，每一层认定的情形集都正好是最初的街上和门口。

~~~text
∀(k, d : ℕ) . k ≤ d ⟶ (∀(n : ℕ) . layer(k, d, n) = shared)
~~~

**范围**　线索与权数不变，逐层更换受评的事件。

### 4009

反例　[`confidentAtEveryDepth`](../../PhilosophyLean/RelativityBooks.lean#L6230)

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

概念与条件　[`publicCorrection`](../../PhilosophyLean/RelativityBooks.lean#L6244)

若公开更新保留街上的情形，共用分类在街上成为共同知识，恰好当门口与聚会没有同时被保留。

~~~text
∀(live : Scene → Prop) . live(street) ⟶ (common(afterNews(live), street, shared) ↔ ¬(live(doorway) ∧ live(gathering)))
~~~

**范围**　去掉门口也能切断通往聚会的路。行人自己注意到了握手等提示，还须区别私下会意与公开更新。

### 4011

反例　[`sharedTaxonomyAlone`](../../PhilosophyLean/RelativityBooks.lean#L6273)

有一例中双方有意向就各自认得行动，双方认得行动是共同知识，双方有意向却非共同知识。

~~~text
(∀(x : Scene) (i : 𝔹) . intends(x, i) ⟶ intends(x, notᵦ(i)) ⟶ readsAction(x, i)) ∧ common(indistinguishable, street, λ(x : Scene) . ∀(i : 𝔹) . readsAction(x, i)) ∧ ¬common(indistinguishable, street, λ(x : Scene) . ∀(i : 𝔹) . intends(x, i))
~~~

**范围**　在聚会仍可认得行动，却有一方不再持该意向。借此核对 4005 的方向。

### 4012

概念与条件　[`correctedPlans`](../../PhilosophyLean/RelativityBooks.lean#L6287)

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

推论　[`splitting_rationalizes`](../../PhilosophyLean/RelativityBooks.lean#L2078)

对任一非对称偏好，把所选与放弃项配对，以原先能胜过所弃项的对排在不能的对之前。新关系非对称且传递，比较正反两对重现原偏好。

~~~text
∀(A : 𝒰) (p : A → A → Prop) . asymmetric(p) ⟶ asymmetric(splitPreference(p)) ∧ transitive(splitPreference(p)) ∧ reproduces(p, splitPreference(p))
~~~

**范围**　所造关系容许不可比。数学上能如此整理，没有挑出合理的细分。

### 4098

概念与条件　[`indifference_test`](../../PhilosophyLean/RelativityBooks.lean#L2089)

存在传递的细分关系，既重现原来全部两两比较，又在任意比较中都不受所弃项变化影响，当且仅当原关系已经传递。

~~~text
∀(A : 𝒰) (p : A → A → Prop) . (∃(q : A × A → A × A → Prop) . transitive(q) ∧ reproduces(p, q) ∧ ignoresForgone(q)) ↔ transitive(p)
~~~

**范围**　一概忽略所弃项是特设的强条件。布鲁姆所说的无差别原则须看区别是否相关。

### 4014

例证　[`broome_cycle`](../../PhilosophyLean/RelativityBooks.lean#L2110)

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

例证　[`search_without_specifying_result`](../../PhilosophyLean/RelativityBooks.lean#L3377)

同一初始图式有两种试验结果，都严格增广理解且超出现有资源。二者没有同一个发现，连共同新学会的一项也没有。

~~~text
[o : Outlook ≔ stage(true, 1)] [e : Opportunities ≔ λ(k, n : ℕ) . k = 0 ∧ (∃(b : 𝔹) . discovery(b) = n)] (∀(b : 𝔹) . Change(trial(e), o, adjoin(o, discovery(b))) ∧ ¬AvailableFrom(o, adjoin(o, discovery(b)))) ∧ ¬(∃(n : ℕ) . ∀(b : 𝔹) . discovery(b) = n) ∧ ¬(∃(n : ℕ) . ¬canInterpret(o, n) ∧ (∀(b : 𝔹) . canInterpret(adjoin(o, discovery(b)), n)))
~~~

**范围**　从事后列出可能结果，只能说明尝试有可能在各种结果下都扩展理解。未假定当事人事前能给发明命名。

### 4016

推论　[`missing_alternative`](../../PhilosophyLean/RelativityBooks.lean#L116)

若某种做法尚不可选，则无论选择哪一项，都不符合这里给出的「放弃那种做法而做这一项」的条件。

~~~text
∀(A : 𝒰) (doable : A → Prop) (newAct : A) . ¬doable(newAct) ⟶ ∀(a : A) . ¬insteadOf(doable, a, newAct)
~~~

**范围**　第 73 页谈观光与登山。这里要求被放弃的做法也在可选范围内。

### 4017

推论　[`invention_changes_frame`](../../PhilosophyLean/RelativityBooks.lean#L123)

若原来的做法全都保留，另有一项原来不可选的做法变得可选，则从前可以说成「放弃某项而做另一项」的情形现在都还可以这样说。对每个原有选项，还可说成「放弃新增的做法而选这一项」，从前不具备这样说的条件。

~~~text
∀(A : 𝒰) (before, after : A → Prop) (newAct : A) . (∀(a : A) . before(a) ⟶ after(a)) ⟶ ¬before(newAct) ⟶ after(newAct) ⟶ (∀(a, b : A) . insteadOf(before, a, b) ⟶ insteadOf(after, a, b)) ∧ ∀(a : A) . before(a) ⟶ insteadOf(after, a, newAct) ∧ ¬insteadOf(before, a, newAct)
~~~

**范围**　保留全部旧选项是补设。新描述有多大实践分量，仍须考察具体情形。

### 4018

概念与条件　[`understanding_and_local_dispute`](../../PhilosophyLean/RelativityBooks.lean#L2128)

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

概念与条件　[`opposite_reports_iff`](../../PhilosophyLean/RelativityBooks.lean#L3197)

就固定做法，存在一张许可表使甲处许可、乙处不许可恰当甲乙有别。

~~~text
∀(C, Q : 𝒰) (a, b : C) (q : Q) . consistentReports(a, b, q) ↔ a ≠ b
~~~

**范围**　这是可安排性，未要求两处照一条共同规则填写。

### 4020

推论　[`indexed_contents`](../../PhilosophyLean/RelativityBooks.lean#L3209)

给定许可关系。若做法 q 在 a 获准，在 b 不获准，则 (a,q) 和 (b,q) 不同。只对 a 或只对 b，都不存在一个许可关系能使对 q 的肯定和否定同时为真。

~~~text
∀(C, Q : 𝒰) (permit : C → Q → Prop) (a, b : C) (q : Q) . permit(a, q) ⟶ ¬permit(b, q) ⟶ ⟨a, q⟩ ≠ ⟨b, q⟩ ∧ ¬consistentReports(a, a, q) ∧ ¬consistentReports(b, b, q)
~~~

**范围**　第 76 页明确承认实践上的分歧。这一步只把「对我们」所指的共同体写入命题内容。

### 4021

概念与条件　[`fixed_report_guides_iff`](../../PhilosophyLean/RelativityBooks.lean#L942)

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

推论　[`ordinary_attitudes_align`](../../PhilosophyLean/RelativityBooks.lean#L886)

两位解释者若都准确预期同一对象的态度，且各自在例外之外以自己的态度推想，则凡不在双方例外中的场合，两位的态度相同。

~~~text
∀(Occasion, Attitude : 𝒰) (other, left, right, readL, readR : Occasion → Attitude) (exceptL, exceptR : Occasion → Prop) . Tracks(other, readL) ⟶ Tracks(other, readR) ⟶ (∀(x : Occasion) . ¬exceptL(x) ⟶ readL(x) = left(x)) ⟶ (∀(x : Occasion) . ¬exceptR(x) ⟶ readR(x) = right(x)) ⟶ (∀(x : Occasion) . ¬(exceptL(x) ∨ exceptR(x)) ⟶ left(x) = right(x))
~~~

**范围**　例外有多少未定。要说大体相合还须有关于例外范围的说明。

### 4023

反例　[`opposite_defaults_interpretable`](../../PhilosophyLean/RelativityBooks.lean#L899)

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

概念与条件　[`local_reason`](../../PhilosophyLean/RelativityBooks.lean#L152)

若一地看重学问而另一地不看重，则广受征引在前处支持敬佩，其他人敬佩本身不算同类理由，广受征引在后处也不作此支持。

~~~text
∀(o, u : Outlook) . appreciatesScholarship(o) = true ⟶ appreciatesScholarship(u) = false ⟶ supportsAdmiration(o, cited) ∧ ¬supportsAdmiration(o, othersAdmire) ∧ ¬supportsAdmiration(u, cited)
~~~

**范围**　按给定支持关系展开。没有从当地人的行为独立推出其规范效力。

### 4025

反例　[`rival_orders_agree_observationally`](../../PhilosophyLean/RelativityBooks.lean#L926)

在任一地方、就任一考虑，解释先定分量和分量先定解释这两种模型给出的常态解读及分量都相同。有两地，在前一地征引有分量、他人赞赏没有，后一地征引没有分量。给前一地换入后一地对征引的解读，先定解释的模型撤去征引的分量，先定分量的模型仍保留。

~~~text
(∀(o : Outlook) (c : Consideration) . (reading(readingFirst, o, c) ↔ reading(weightFirst, o, c)) ∧ (observedWeight(readingFirst, o, c) ↔ observedWeight(weightFirst, o, c))) ∧ (∃(o, u : Outlook) . observedWeight(readingFirst, o, cited) ∧ ¬observedWeight(readingFirst, o, othersAdmire) ∧ ¬observedWeight(readingFirst, u, cited) ∧ ¬weightGiven(readingFirst, o, cited, reading(readingFirst, u, cited)) ∧ weightGiven(weightFirst, o, cited, reading(weightFirst, u, cited)))
~~~

**范围**　单独改变解读是另加的检验。作者在第 89–90 页为解释次序给出的是对现象的解释。

### 4026

概念与条件　[`citationBound`](../../PhilosophyLean/RelativityBooks.lean#L1237)

在看重学问的前提下，按逐项比较且平手阻断的算法，征引具有决定力恰当每项适用异议的分量都严格低于它。

~~~text
∀(D : 𝒰) (o : Outlook) . appreciatesScholarship(o) = true ⟶ (∀(force : ℕ) (relevant : D → Prop) (weight : D → ℕ) . decisiveCitation(o, force, relevant, weight) ↔ (∀(d : D) . relevant(d) ⟶ weight(d) < force))
~~~

**范围**　比较的是单项，以自然数衡量。把理由完整说出仍可有反对理由。

### 4027

例证　[`completeYetDefeasible`](../../PhilosophyLean/RelativityBooks.lean#L1250)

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

概念与条件　[`fit_test`](../../PhilosophyLean/RelativityBooks.lean#L3233)

若至少有一套解释未被胜过，这一要求在所有未被胜过者中都成立，恰当凡省去它的解释各有更好的对手。

~~~text
∀(S : 𝒰) (better : S → S → Prop) (callsFor : S → Prop) . (∃(s : S) . unbeaten(better, s)) ⟶ (requiredByFit(better, callsFor) ↔ (∀(s : S) . ¬callsFor(s) ⟶ (∃(t : S) . better(t, s))))
~~~

**范围**　各套解释可有不同对手。只要求未被胜过，无须能胜过其余所有解释。

### 4029

反例　[`no_best_no_requirement`](../../PhilosophyLean/RelativityBooks.lean#L3244)

以较大的自然数代表更好的解释，则凡不接受某要求者都能被胜过，可任一要求都通不过整体检验。

~~~text
∀(a : ℕ → Prop) . (∀(s : ℕ) . ¬a(s) ⟶ (∃(t : ℕ) . s < t)) ∧ ¬requiredByFit(λ(t, s : ℕ) . s < t, a)
~~~

**范围**　没有哪套解释能留在未被胜过者之列。存在条件不可省。

### 4030

推论　[`single_support`](../../PhilosophyLean/RelativityBooks.lean#L3270)

当地看重学问时，设只有一套解释要求敬佩，各项异议各成一套对手。按适用性和分量比较，敬佩在整体检验下不可少，等价于征引有决定力。

~~~text
∀(D : 𝒰) (o : Outlook) . appreciatesScholarship(o) = true ⟶ (∀(force : ℕ) (relevant : D → Prop) (weight : D → ℕ) . requiredByFit(stronger(force, relevant, weight), λ(x : Option(D)) . x = none) ↔ decisiveCitation(o, force, relevant, weight))
~~~

**范围**　适用者胜过不适用者，适用者之间比分量。若有多套支持解释，这个模型须另调。

### 4031

例证　[`public_and_private`](../../PhilosophyLean/RelativityBooks.lean#L3308)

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

推论　[`transfer_kind`](../../PhilosophyLean/RelativityBooks.lean#L4769)

若每项行动理由都可能成为据以行动的根据，而各情形中的实际根据都属某类，则每项行动理由也属此类。

~~~text
∀(C, W : 𝒰) (possible : W → W → Prop) (basis, reason : W → C → Prop) . (∀(w : W) (c : C) . reason(w, c) ⟶ mayGuide(possible, basis, w, c)) ⟶ (∀(kind : C → Prop) . (∀(w : W) (c : C) . basis(w, c) ⟶ kind(c)) ⟶ (∀(w : W) (c : C) . reason(w, c) ⟶ kind(c)))
~~~

**范围**　分类只对考虑项取值，不随情形变。实际根据都属态度这一前提须另给。

### 4033

例证　[`one_kind_two_extensions`](../../PhilosophyLean/RelativityBooks.lean#L4778)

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

反例　[`local_grounds`](../../PhilosophyLean/RelativityBooks.lean#L162)

可给每处各一个根据，仍没有哪一个根据在所有地方都成立。

~~~text
∃(ground : 𝔹 → 𝔹 → Prop) . (∀(f : 𝔹) . ∃(g : 𝔹) . ground(f, g)) ∧ ¬(∃(g : 𝔹) . ∀(f : 𝔹) . ground(f, g))
~~~

**范围**　纵能找到处处成立者，它是否独立于一切视角还需另一层根据。

### 4035

反例　[`convergence_not_necessity`](../../PhilosophyLean/RelativityBooks.lean#L3591)

在每个设想情形中各处都有规范，且每个情形都可找到当地各方一致的那一条，仍无一条在所有情形所有地方都成立。

~~~text
[holds : 𝔹 → 𝔹 → 𝔹 → Prop ≔ λ(w, c, n : 𝔹) . n = w] necessaryEverywhere(holds) ∧ (∀(w : 𝔹) . ∃(n : 𝔹) . ∀(c : 𝔹) . holds(w, c, n)) ∧ ¬(∃(n : 𝔹) . ∀(w, c : 𝔹) . holds(w, c, n))
~~~

**范围**　此例让一致同意哪一条随情形改换。第 99 页的全球趋同也还涉及先前走的路。

### 4036

例证　[`diverse_yet_recognizable`](../../PhilosophyLean/RelativityBooks.lean#L3601)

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

反例　[`coordination_not_selection`](../../PhilosophyLean/RelativityBooks.lean#L959)

能有两种配合办法，无论从哪种出发，单方偏离时双方所得都更低，但一起改到第二种比第一种都好。

~~~text
(∀(u, v : 𝔹) . v ≠ u ⟶ pairBenefit(v, u) < pairBenefit(u, u) ∧ pairBenefit(u, v) < pairBenefit(u, u)) ∧ pairBenefit(false, false) < pairBenefit(true, true)
~~~

**范围**　试算同取两种水平的收益分别为 1 和 2，不合时为 0。稳定性尚未挑出显著且双方更愿取的水平。

### 4038

推论　[`joint_best_unique`](../../PhilosophyLean/RelativityBooks.lean#L3616)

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

辅助引理　[`improvement_trans`](../../PhilosophyLean/RelativityBooks.lean#L179)

若第二种视角保留第一种能懂的全部情形并有所增加，第三种对第二种也如此，第三种就同样严格扩充了第一种。

~~~text
∀(o, u, v : Outlook) . Improves(o, u) ⟶ Improves(u, v) ⟶ Improves(o, v)
~~~

**范围**　用前一步新增而后一步仍保留的情形作见证。

### 4039

推论　[`path_improves`](../../PhilosophyLean/RelativityBooks.lean#L188)

在任意准许改变的规则下，循一段每步都是严格改进的非空有限行程，终点严格优于起点。

~~~text
∀(allowed : Outlook → Outlook → Prop) (o, u : Outlook) . Journey(allowed, o, u) ⟶ Improves(o, u)
~~~

**范围**　只保证首尾有改进关系。未断定按原规则可一步直达。

### 4040

推论　[`priority_order`](../../PhilosophyLean/RelativityBooks.lean#L3537)

任选一项优先看能否读懂它，平手再看整体是否严格扩充。得到的次序不自胜、可传递且保留原先所有严格改进。

~~~text
∀(k : ℕ) . extendsImprovement(priority(k))
~~~

**范围**　哪些情形优先由检验者指定，尚有可能两边都排不前。

### 4041

概念与条件　[`robust_comparison`](../../PhilosophyLean/RelativityBooks.lean#L3553)

轮遍优先项都认作改进，恰当后一视角保留全部旧理解并有所增加。

~~~text
∀(o, u : Outlook) . (∀(k : ℕ) . priority(k, o, u)) ↔ Improves(o, u)
~~~

**范围**　凡有一项旧理解失去，就可让它优先而挡住一致通过。

### 4042

推论　[`mixed_reverses`](../../PhilosophyLean/RelativityBooks.lean#L3567)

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

例证　[`next_stage`](../../PhilosophyLean/RelativityBooks.lean#L200)

任取对学问的态度，把能懂的范围从编号小于 n 推到小于 n＋1，就是一次维持该态度的严格改进。

~~~text
∀(b : 𝔹) (n : ℕ) . Change(preservesPractice, stage(b, n), stage(b, n + 1))
~~~

**范围**　新增一项，编号为 n，允许从空集开始。

### 4092

推论　[`iterated_change`](../../PhilosophyLean/RelativityBooks.lean#L204)

任取上述态度和自然数 n，都有一段维持该态度的行程从空范围走到第 n＋1 阶段。

~~~text
∀(b : 𝔹) (n : ℕ) . Journey(preservesPractice, stage(b, 0), stage(b, n + 1))
~~~

**范围**　每次只取有限行程，终点随 n 指定。

### 4093

推论　[`path_preserves`](../../PhilosophyLean/RelativityBooks.lean#L210)

凡每一步都维持态度的改进行程，首尾对学问的态度相同。

~~~text
∀(o, u : Outlook) . Journey(preservesPractice, o, u) ⟶ preservesPractice(o, u)
~~~

**范围**　这里只保留一项，其他特征未要求不变。

### 4043

推论　[`no_shared_destination`](../../PhilosophyLean/RelativityBooks.lean#L216)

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

辅助引理　[`one_new_test`](../../PhilosophyLean/RelativityBooks.lean#L3344)

保留原有理解并加入指定的一项，恰在原来不懂这一项时构成严格改进。

~~~text
∀(o : Outlook) (n : ℕ) . Improves(o, adjoin(o, n)) ↔ ¬canInterpret(o, n)
~~~

**范围**　同一项再加入一次不增加范围。

### 4044

概念与条件　[`trial_iff`](../../PhilosophyLean/RelativityBooks.lean#L3352)

有一次获准尝试能改进，恰当存在一条机会从已懂的项通向未懂的项。

~~~text
∀(e : Opportunities) (o : Outlook) . (∃(u : Outlook) . Change(trial(e), o, u)) ↔ frontier(e, o)
~~~

**范围**　机会关系另外给定。书中容许的剧烈变革未被这一小步条件穷尽。

### 4045

反例　[`room_without_entry`](../../PhilosophyLean/RelativityBooks.lean#L3362)

初始只懂第 0 项，范围尚有余地，也有从 1 到 2 的机会且不懂 2，仍不能成功迈出第一步。

~~~text
[o : Outlook ≔ stage(true, 1)] [e : Opportunities ≔ λ(k, n : ℕ) . k = 1 ∧ n = 2] FurtherProgress(o) ∧ e(1, 2) ∧ ¬canInterpret(o, 2) ∧ ¬(∃(u : Outlook) . Change(trial(e), o, u))
~~~

**范围**　唯一试验要求先懂 1。旁观者列得出机会，并不供给当地出发点。

### 4104

辅助引理　[`trial_sound`](../../PhilosophyLean/RelativityBooks.lean#L3407)

沿一连串成功试验走到终点，终点所懂的每一项都能由起初所懂者沿机会逐步学到。

~~~text
∀(e : Opportunities) (o, u : Outlook) . Journey(trial(e), o, u) ⟶ (∀(n : ℕ) . canInterpret(u, n) ⟶ Learnable(e, o, n))
~~~

**范围**　可学范围把原已懂的也算在内。

### 4046

概念与条件　[`learnable_iff`](../../PhilosophyLean/RelativityBooks.lean#L3423)

某一项能沿机会从已有理解逐步学得，恰当有一条容许零步的有限试验路线，到达能理解此项的视角。

~~~text
∀(e : Opportunities) (o : Outlook) (n : ℕ) . Learnable(e, o, n) ↔ (∃(u : Outlook) . afterTrials(e, o, u) ∧ canInterpret(u, n))
~~~

**范围**　重复遇到已懂者就跳过。是每项各有一条路，不保证一条有限路线学完全部。

### 4105

辅助引理　[`retains_practice`](../../PhilosophyLean/RelativityBooks.lean#L3446)

凡按上述试验作的改进行程，也是保持原有学问评价标准的改进行程。

~~~text
∀(e : Opportunities) (o, u : Outlook) . Journey(trial(e), o, u) ⟶ Journey(preservesPractice, o, u)
~~~

**范围**　保持来自每次试验只添一项的定义。

### 4047

例证　[`local_learning_no_consensus`](../../PhilosophyLean/RelativityBooks.lean#L3458)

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

概念与条件　[`dialogue_test`](../../PhilosophyLean/RelativityBooks.lean#L3485)

交谈前后最终可学的项目逐项相同，恰当从原先可学的任一项出发，所有新线索指向的仍是原先可学的项目。

~~~text
∀(e, talk : Opportunities) (o : Outlook) . (∀(n : ℕ) . Learnable(exchange(e, talk), o, n) ↔ Learnable(e, o, n)) ↔ (∀(k, n : ℕ) . Learnable(e, o, k) ⟶ talk(k, n) ⟶ Learnable(e, o, n))
~~~

**范围**　原先可学不限于眼下已知。即使终能学到的没增加，路线也可能缩短。

### 4049

例证　[`same_suggestion_different_reach`](../../PhilosophyLean/RelativityBooks.lean#L3505)

同从只懂 0 开始。原有 0 到 1 的机会时，听到 1 到 2 的线索会让原先学不到的 2 也能学到。原无机会的一方添上同一线索，所能学到的全不变。

~~~text
[first : Opportunities ≔ λ(k, n : ℕ) . k = 0 ∧ n = 1] [talk : Opportunities ≔ λ(k, n : ℕ) . k = 1 ∧ n = 2] [empty : Opportunities ≔ λ(x, x′ : ℕ) . ⊥] [o : Outlook ≔ stage(true, 1)] ¬Learnable(first, o, 2) ∧ Learnable(exchange(first, talk), o, 2) ∧ (∀(n : ℕ) . Learnable(exchange(empty, talk), o, n) ↔ Learnable(empty, o, n))
~~~

**范围**　谈话的内容相同，能接上它的先前经验各异。

## 一种生活中还辨认得出的道德区分

[第六章第 101–102 页](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=114>)

> no distinctions remotely like our distinction

若一项令人反感的做法在当地得到道德上的许可，这里已经可以谈道德上的许可。维勒曼用「道德黑洞」形容在某种生活中这种区分全然消失。他由此着手考察人们通常怎样珍视人格。

### 4066

概念与条件　[`absenceOfMoralDistinctions`](../../PhilosophyLean/RelativityBooks.lean#L2312)

在一种生活中，找不到一件事可在能认作道德的意义上说成许可或禁止，恰好是每一件事都既无这样的许可地位也无这样的禁止地位。

~~~text
∀(W A : 𝒰) (permitted forbidden : W → A → Prop) (w : W) . (¬(∃(a : A) . permitted(w,a) ∨ forbidden(w,a))) ↔ (∀(a : A) . ¬permitted(w,a) ∧ ¬forbidden(w,a))
~~~

**范围**　第 101 页担心的是全无这类区分。两个谓词均限于能认作道德的许可和禁止。在这里把其中一个定义为另一个的否定，就会先行取消原文要说的可能性。

### 4069

推论　[`permittingAnUnsavoryPractice`](../../PhilosophyLean/RelativityBooks.lean#L3636)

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

概念与条件　[`referenceToThisVeryThought`](../../PhilosophyLean/RelativityBooks.lean#L5062)

若一种思想把自己的主体表象为怀有这一思想的人，那么有一人既是其主体，又被它表象为怀有这一思想的人。凡与主体相同的人都可以代入，而所指的仍是这一思想。

~~~text
∀(T P : 𝒰) (subject : T → P) (represents : T → P → T → Prop) (t : T) . represents(t,subject(t),t) ⟶ (∃(p : P) . p = subject(t) ∧ represents(t,p,t)) ∧ (∀(q : P) . subject(t) = q ⟶ represents(t,q,t))
~~~

**范围**　represents(t,p,u) 记思想 t 把 p 表象为思想 u 的主体。第 103 页注 4 特别强调所指思想也是这一次思想。末项只按同一对象作代换。

### 4051

推论　[`whatFunctionsManifest`](../../PhilosophyLean/RelativityBooks.lean#L5072)

设本章所选活动在实际进行时都显出客观的自我构想，而显出这种构想须有相应能力。那么只要确实从事其中某项活动，就有这种能力。

~~~text
∀(P F : 𝒰) (exercises manifests : P → F → Prop) (capacity : P → Prop) (covered : F → Prop) . (∀(p : P) (f : F) . covered(f) ⟶ exercises(p,f) ⟶ manifests(p,f)) ⟶ (∀(p : P) (f : F) . manifests(p,f) ⟶ capacity(p)) ⟶ ∀(p : P) . (∃(f : F) . covered(f) ∧ exercises(p,f)) ⟶ capacity(p)
~~~

**范围**　covered 只取本章考察的计划、交谈、共同意向、独处等活动。原文说在其中寻找共同之处，第 111 页重列这些活动。由活动说到能力是其中一步。

### 4052

推论　[`higherApesConditional`](../../PhilosophyLean/RelativityBooks.lean#L5083)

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

推论　[`hangingTogether`](../../PhilosophyLean/RelativityBooks.lean#L2152)

你我有别，计划 p 是你我一起挂画。若每个一起挂画的计划都把共同挂画的各方列为挂画者，p 就把我列入，也把一位有别于我的人列入，因而也包含有人挂画。

~~~text
∀(P, A : 𝒰) (hangsIn : P → A → Prop) (jointly : P → A → A → Prop) (me, you : A) (p : P) . me ≠ you ⟶ jointly(p,me,you) ⟶ (∀(q : P) (a, b : A) . jointly(q,a,b) ⟶ hangsIn(q,a) ∧ hangsIn(q,b)) ⟶ hangsIn(p,me) ∧ (∃(x : A) . hangsIn(p,x) ∧ x ≠ me) ∧ (∃(x : A) . hangsIn(p,x))
~~~

**范围**　公式取「你我一起挂」向「我参与挂」和「有人挂」的推演。hangsIn 记计划里写进的行动者，未断言后来挂成了，也未把「我挂」限为独自挂。

### 4053

推论　[`planGuidesFuture`](../../PhilosophyLean/RelativityBooks.lean#L2165)

挂画和卖画的计划表象了不同的未来。若各计划都能引导行动而实现所表象的未来，这种可能性又容许该计划的表象为真，则各自都有可能为真，不存在一个未来是一切可能为真的计划都须表象的。

~~~text
∀(P, F : 𝒰) (represents : P → F) (canGuide : P → F → Prop) (canBeCorrect : P → Prop) (hang, sell : P) . represents(hang) ≠ represents(sell) ⟶ canGuide(hang,represents(hang)) ⟶ canGuide(sell,represents(sell)) ⟶ (∀(p : P) . canGuide(p,represents(p)) ⟶ canBeCorrect(p)) ⟶ canBeCorrect(hang) ∧ canBeCorrect(sell) ∧ ¬(∃(f : F) . ∀(p : P) . canBeCorrect(p) ⟶ represents(p) = f)
~~~

**范围**　canGuide 指依该计划而促成所想的结果。两个可能分别成立。第 105 页说计划在多数场合奏效，注 8 把这里的开放限定在计划者的认识上。

### 4054

推论　[`tellingRecognised`](../../PhilosophyLean/RelativityBooks.lean#L2181)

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

推论　[`likewiseInJointIntention`](../../PhilosophyLean/RelativityBooks.lean#L2246)

若对我这一意向而言，换了人称以后相应的是你的意向，对你那一意向而言相应的又是我的，而这样的意向在内容上有赖于相应的意向，那么两者的内容彼此相依，从我的意向沿此关系取两次又回到我的意向。

~~~text
∀(I : 𝒰) (counterpart : I → I) (requires : I → I → Prop) (mine yours : I) . counterpart(mine) = yours ⟶ counterpart(yours) = mine ⟶ (∀(i : I) . requires(i,counterpart(i))) ⟶ requires(mine,yours) ∧ requires(yours,mine) ∧ counterpart(counterpart(mine)) = mine
~~~

**范围**　按第 108 页 likewise 和 mutatis mutandis 的说法。requires 指内容如何规定。这里没有给两人拿定主意的时刻排先后。

### 4100

推论　[`uponResale`](../../PhilosophyLean/RelativityBooks.lean#L2221)

若首位购买者受该条件约束，受约束者每次按规定转手时又把相似条件加给下一位购买者，那么不论转手多少次，只要到这一回为止次次按规定转手，受让者就也受这类条件约束。

~~~text
∀(X : 𝒰) (recipient : ℕ → X) (valid : ℕ → Prop) (under : X → Prop) . under(recipient(0)) ⟶ (∀(n : ℕ) . under(recipient(n)) ⟶ valid(n) ⟶ under(recipient(n + 1))) ⟶ ∀(k : ℕ) . (∀(n : ℕ) . n < k ⟶ valid(n)) ⟶ under(recipient(k))
~~~

**范围**　第 108 页引一家英国出版社的版权页。首位购买者记作第零位，valid 包括每次转手履行所需的规定。证明只追踪相似条件的传递。

### 4059

推论　[`passingOnTheCondition`](../../PhilosophyLean/RelativityBooks.lean#L2235)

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

概念与条件　[`all_depths`](../../PhilosophyLean/RelativityBooks.lean#L2200)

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

推论　[`sharingTheView`](../../PhilosophyLean/RelativityBooks.lean#L239)

设共同观看时，看画者既看见对方也在看这幅画，又看见对方看着自己在看这幅画。若共同观看的关系是相互的，那么换到每一方的位置上，这两层所见都以同一幅画为对象。

~~~text
∀(P X : 𝒰) (joint seesOther seesAnotherSee : P → P → X → Prop) . (∀(p q : P) (x : X) . joint(p,q,x) ⟶ seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ⟶ (∀(p q : P) (x : X) . joint(p,q,x) ⟶ joint(q,p,x)) ⟶ ∀(p q : P) (x : X) . joint(p,q,x) ⟶ (seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ∧ (seesOther(q,p,x) ∧ seesAnotherSee(q,p,x))
~~~

**范围**　seesOther(p,q,x) 指 p 看见 q 在看 x。seesAnotherSee 还包含 q 看见 p 正在看 x。原书说的是经验中表象出来的关系。

### 4058

推论　[`readingTheLabel`](../../PhilosophyLean/RelativityBooks.lean#L250)

沿用共同观看时相互看见的两项要求。若两人都在看画，其中一人却没有看到对方在看画，或没有看到对方也看见自己在看画，那么两人虽都看这幅画，却还没有共同观看它。

~~~text
∀(P X : 𝒰) (joint seesOther seesAnotherSee : P → P → X → Prop) (looking : P → X → Prop) . (∀(p q : P) (x : X) . joint(p,q,x) ⟶ seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ⟶ (∀(p q : P) (x : X) . joint(p,q,x) ⟶ joint(q,p,x)) ⟶ ∀(p q : P) (x : X) . looking(p,x) ⟶ looking(q,x) ⟶ (¬seesOther(p,q,x) ∨ ¬seesAnotherSee(p,q,x)) ⟶ looking(p,x) ∧ looking(q,x) ∧ ¬joint(p,q,x)
~~~

**范围**　第 109 页让陌生人实际也在看画。可能在读说明牌，是从看画者的余光所及说。第二项容许看不清对方怎样看自己。

### 4101

推论　[`lookingAway`](../../PhilosophyLean/RelativityBooks.lean#L2260)

若共同看画时，所见内容包含这幅画正由彼此同看，同伴移开目光时所见便不再包含这一层，那么从共同观看到同伴移开目光，经验所表象的内容有了改变。

~~~text
∀(T C : 𝒰) (lookingTogether gaze : T → Prop) (content : T → C) (representsJoint : C → Prop) (u v : T) . (∀(t : T) . lookingTogether(t) ⟶ representsJoint(content(t))) ⟶ (∀(t : T) . ¬gaze(t) ⟶ ¬representsJoint(content(t))) ⟶ lookingTogether(u) ⟶ ¬gaze(v) ⟶ content(u) ≠ content(v)
~~~

**范围**　固定同一位看画者和同一幅画，gaze 指同伴的视线还落在画上。两处关于经验的前提取自第 109 页的叙述。

### 4060

推论　[`coloursAndShapes`](../../PhilosophyLean/RelativityBooks.lean#L2273)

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

推论　[`attentionOnTheSunset`](../../PhilosophyLean/RelativityBooks.lean#L2287)

若在独处中看落日须觉察到自己独自在此，而又有可能在这样看落日时不专注于自己，那么这种觉察可以伴着全未放在自己身上的注意。不能说有这种觉察就必定在注意自己。

~~~text
∀(X : 𝒰) (solitude attendsSelf aware : X → Prop) . (∀(x : X) . solitude(x) ⟶ aware(x)) ⟶ (∃(x : X) . solitude(x) ∧ ¬attendsSelf(x)) ⟶ (∃(x : X) . aware(x) ∧ ¬attendsSelf(x)) ∧ ¬(∀(x : X) . aware(x) ⟶ attendsSelf(x))
~~~

**范围**　取看落日的可能场合。第 111 页说，独自在这里以及自己正觉察到这一点，都可以只在默会之中。attendsSelf 指专把注意投向自己。

### 4062

推论　[`valuingWhatEnables`](../../PhilosophyLean/RelativityBooks.lean#L2300)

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

推论　[`wonderAtThePerson`](../../PhilosophyLean/RelativityBooks.lean#L5093)

若留意到某人身上这层张力就有了崇高的体验，且这一体验是爱的一种成分，那么在此人身上察觉到这层张力时，便既有这种体验，也已有对他的爱中的这一成分。

~~~text
∀(P : 𝒰) (noticesTension sublime strand : P → Prop) . (∀(p : P) . noticesTension(p) ⟶ sublime(p)) ⟶ (∀(p : P) . sublime(p) ⟶ strand(p)) ⟶ ∀(p : P) . noticesTension(p) ⟶ sublime(p) ∧ strand(p)
~~~

**范围**　张力指思想内含无尽的自我指涉，而又能从一位具体的人那里把握它的整体。第 114 页讲过帕辛斯基的说法后，维勒曼自己说的是爱的一种成分。

### 4064

推论　[`companyWithAStranger`](../../PhilosophyLean/RelativityBooks.lean#L5104)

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

推论　[`longingForCompany`](../../PhilosophyLean/RelativityBooks.lean#L5115)

若感到只有自己作伴已经不够的孤寂会使人盼望有更多陪伴，而这份盼望既让人珍视他人的人格，又让人珍视自己尚未实现的可能，那么在这种孤寂中就有这份盼望及其所及的两项珍视。

~~~text
∀(X : 𝒰) (lonely longs valuesOthers valuesOwn : X → Prop) . (∀(x : X) . lonely(x) ⟶ longs(x)) ⟶ (∀(x : X) . longs(x) ⟶ valuesOthers(x) ∧ valuesOwn(x)) ⟶ ∀(x : X) . lonely(x) ⟶ longs(x) ∧ valuesOthers(x) ∧ valuesOwn(x)
~~~

**范围**　第 116 页的扩大，是把独处中的自我觉察扩及共同注意、共同意向等彼此相通的情形。x 只取这里所述的感受。

### 4067

推论　[`friendshipWithTheBeloved`](../../PhilosophyLean/RelativityBooks.lean#L2327)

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

推论　[`freeConvergence`](../../PhilosophyLean/RelativityBooks.lean#L3625)

若社群自发协调时所倾向的生活方式适合人们照日常的方式珍视人格，而在这样的生活中，完全没有可辨道德区分的情形不大可能，那么在社群得以自发协调时所偏向的生活里，完全没有这类区分也就不大可能。

~~~text
∀(G W : 𝒰) (free : G → Prop) (favour : G → W → Prop) (hospitable : W → Prop) (unlikelyDark : W → Prop) . (∀(g : G) . free(g) ⟶ ∀(w : W) . favour(g,w) ⟶ hospitable(w)) ⟶ (∀(w : W) . hospitable(w) ⟶ unlikelyDark(w)) ⟶ ∀(g : G) (w : W) . free(g) ⟶ favour(g,w) ⟶ unlikelyDark(w)
~~~

**范围**　free 取第 117 页明写的自发协调条件。favour 记作者所说的偏好。unlikelyDark 保留末句 unlikely 的语气，未给出数值。

## 百万年以后与持续百万年

[第七章第 119–122 页，注 1–2](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=133>)

> million-year-long fact

纳格尔把百万年后的看法反转过来。维勒曼设想这篇文章到时还有人读，眼下使他高兴的会是文字流传之久。谈到演说例时，他又把已经知道提案通过却继续发言的情形加进来。

### 4070

例证　[`interval_not_remote_state`](../../PhilosophyLean/RelativityBooks.lean#L2349)

在只看评价时刻是否是所谈起点或终点的规则下，单说现在与单说远期彼此无涉，起于现在延至远期的事却同现在相关。

~~~text
¬relevantAt(remote, now, now) ∧ ¬relevantAt(now, remote, remote) ∧ relevantAt(now, now, remote)
~~~

**范围**　把一段延续当作与两端有关的事实。未声称任何长久存在的东西都重要。

### 4071

例证　[`simultaneous_not_alternating`](../../PhilosophyLean/RelativityBooks.lean#L2363)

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

例证　[`two_kinds_of_baselessness`](../../PhilosophyLean/RelativityBooks.lean#L2388)

同是十个选项一概没有交出根据。一种情形下每项都没有欠下解释，另一种情形下每项都欠解释。

~~~text
∃(free, assessed : Justification(Fin(10))) . (∀(x : Fin(10)) . ¬supplied(free, x) ∧ ¬supplied(assessed, x)) ∧ (∀(x : Fin(10)) . ¬challenge(free, x) ∧ challenge(assessed, x))
~~~

**范围**　差别在要求说明是否适用。十个编号只代表获准挑选的选项。

### 4073

推论　[`stopping_without_a_gap`](../../PhilosophyLean/RelativityBooks.lean#L2381)

若凡要求给根据处皆已给出，而止点没有给出根据，则止点无此要求，处处都没有未满足的要求，但确有未给根据之项。

~~~text
∀(A : 𝒰) (j : Justification(A)) . (∀(x : A) . required(j, x) ⟶ supplied(j, x)) ⟶ (∀(stop : A) . ¬supplied(j, stop) ⟶ ¬required(j, stop) ∧ (∀(x : A) . ¬challenge(j, x)) ∧ (∃(x : A) . ¬supplied(j, x)))
~~~

**范围**　前提已假定一切要求得到满足。人的实际构造何以令人知足由原文讨论。

### 4074

例证　[`particular_and_peculiar`](../../PhilosophyLean/RelativityBooks.lean#L2397)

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

反例　[`family_need_not_supply_function`](../../PhilosophyLean/RelativityBooks.lean#L2412)

三种生活每两种都能找到共具的一项特征，却没有一项三者共具。

~~~text
(∀(x, y : Way) . ∃(f : Way) . shares(x, f) ∧ shares(y, f)) ∧ ¬(∃(f : Way) . ∀(x : Way) . shares(x, f))
~~~

**范围**　各缺一项即可。若要据社会交往说明共同功能，还得用第五章另给的理由。

### 4076

例证　[`progress_without_consensus`](../../PhilosophyLean/RelativityBooks.lean#L267)

任一正阶段，两条路径都比各自开端多懂一些，两方逐项能懂的相同且都还可改进。征引在一方是敬佩理由，在另一方却不是。

~~~text
∀(n : ℕ) . [l : Outlook ≔ stage(true, n + 1)] [r : Outlook ≔ stage(false, n + 1)] Improves(stage(true, 0), l) ∧ Improves(stage(false, 0), r) ∧ (∀(i : ℕ) . canInterpret(l, i) ↔ canInterpret(r, i)) ∧ FurtherProgress(l) ∧ FurtherProgress(r) ∧ supportsAdmiration(l, cited) ∧ ¬supportsAdmiration(r, cited)
~~~

**范围**　每个有限阶段都留有下一项。持续差异源于保留评价标准的试算约定。

### 4077

反例　[`common_function_no_room`](../../PhilosophyLean/RelativityBooks.lean#L225)

两种视角可有不同的学问评价而所懂逐项相同，并且任何视角都不能再严格扩充其中任何一方。

~~~text
∃(o, u : Outlook) . appreciatesScholarship(o) ≠ appreciatesScholarship(u) ∧ (∀(i : ℕ) . canInterpret(o, i) ↔ canInterpret(u, i)) ∧ ¬(∃(v : Outlook) . Improves(o, v)) ∧ ¬(∃(v : Outlook) . Improves(u, v))
~~~

**范围**　两边都取已经全懂。共同用一把尺度仍可到顶。

### 4078

概念与条件　[`progress_iff_room`](../../PhilosophyLean/RelativityBooks.lean#L2439)

若只要求保留学问评价、严格扩充所懂，则还有进步可能当且仅当有至少一项尚不懂。

~~~text
∀(o : Outlook) . FurtherProgress(o) ↔ room(o)
~~~

**范围**　可把缺的一项直接加入。这一步没有要求交代从现状怎样走得到。

### 4079

反例　[`too_strong_a_starting_constraint`](../../PhilosophyLean/RelativityBooks.lean#L2448)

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

概念与条件　[`belief_test`](../../PhilosophyLean/RelativityBooks.lean#L2462)

相信还可进步，恰当仍视为可能的视角至少一个，并且每个都有尚不懂的事。

~~~text
∀(live : Outlook → Prop) . believesProgress(live) ↔ (∃(o : Outlook) . live(o)) ∧ (∀(o : Outlook) . live(o) ⟶ room(o))
~~~

**范围**　信念取可能范围非空且所信处处成立。进步取 4078 的宽读法。

### 4080

例证　[`room_and_belief_come_apart`](../../PhilosophyLean/RelativityBooks.lean#L2470)

有一个仍可改进的实际起点和两套都含它的可能范围，第一套支持相信能进步，第二套不支持。另有一个已无改进余地的视角，第一套将它排除。

~~~text
∃(actual, full : Outlook) (narrow, wide : Outlook → Prop) . FurtherProgress(actual) ∧ narrow(actual) ∧ wide(actual) ∧ believesProgress(narrow) ∧ ¬believesProgress(wide) ∧ ¬FurtherProgress(full) ∧ ¬narrow(full)
~~~

**范围**　例中较宽的一套还考虑已经全懂的情形。实际能改进与相信能改进可分别成立。

### 4081

推论　[`seriousness_without_a_single_standard`](../../PhilosophyLean/RelativityBooks.lean#L2492)

若相信进步可能就足以认真对待道德，则把两种同一正阶段视角当作尚可能者时，可以有这种认真。两者能懂的逐项相同，对征引的评价仍不同。

~~~text
∀(serious : (Outlook → Prop) → Prop) . (∀(live : Outlook → Prop) . believesProgress(live) ⟶ serious(live)) ⟶ (∀(n : ℕ) . [l : Outlook ≔ stage(true, n + 1)] [r : Outlook ≔ stage(false, n + 1)] [live : Outlook → Prop ≔ λ(o : Outlook) . o = l ∨ o = r] serious(live) ∧ (∀(i : ℕ) . canInterpret(l, i) ↔ canInterpret(r, i)) ∧ supportsAdmiration(l, cited) ∧ ¬supportsAdmiration(r, cited))
~~~

**范围**　认真来自作者的充分条件，前面各条只提供这项信念的对象。

### 4082

推论　[`stronger_belief`](../../PhilosophyLean/RelativityBooks.lean#L3653)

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

辅助引理　[`last_known`](../../PhilosophyLean/RelativityBooks.lean#L3661)

恰已懂编号 0 到 n 的各项时，能从它走到新项的旧项恰是 n。

~~~text
∀(b : 𝔹) (n, k : ℕ) . opening(successive, stage(b, n + 1), k) ↔ k = n
~~~

**范围**　从更早一项只能走到已懂者。此处把机会限为紧邻后继。

### 4107

例证　[`possible_from_either`](../../PhilosophyLean/RelativityBooks.lean#L3677)

若尚可能一处只懂 0，另一处还懂 1，就可以相信总有着手处。

~~~text
believesOpening(successive, twoStarts)
~~~

**范围**　两种起点各有所接，选出的旧项可以不同。

### 4083

反例　[`belief_without_uniform_plan`](../../PhilosophyLean/RelativityBooks.lean#L3699)

这两处都支持相信能改进，也都支持相信有着手处。若得到的线索完全一样，便没有能在两处都奏效的选点方案。

~~~text
believesProgress(twoStarts) ∧ believesOpening(successive, twoStarts) ∧ ¬planFrom(successive, twoStarts, λ(x : Outlook) . ⋆)
~~~

**范围**　一个须从 0 走，一个须从 1 走。先分情形找办法与先定一个通用办法不同。

### 4084

概念与条件　[`plan_iff_distinguish`](../../PhilosophyLean/RelativityBooks.lean#L3686)

线索可判等时，能凭它在这两个起点间选对出发项，恰当两处给出的线索有别。

~~~text
∀(T : 𝒰) (inst : DecidableEq(T)) (cue : Outlook → T) . planFrom(successive, twoStarts, cue) ↔ cue(stage(true, 1)) ≠ cue(stage(true, 2))
~~~

**范围**　这里所需只是选中开始的地方，未规定要事先描述整个改革结果。

### 4085

例证　[`undertake_or_defer`](../../PhilosophyLean/RelativityBooks.lean#L3723)

改取两种评价有别、都只懂 0 的视角。无论打算如何都有机会信念。对任一打算，构成这里所说的积极承担，当且仅当已决意从 0 入手。

~~~text
(∀(a : Option(ℕ)) . believesOpening(successive, live(outlookOnProgress(a)))) ∧ (∀(a : Option(ℕ)) . engaged(outlookOnProgress(a)) ↔ a = some(0))
~~~

**范围**　还要求在每种可能情形中都认可一段已经走过的改进。未落实到方案的志向可以比此宽。

### 4086

推论　[`compatibility_needs_less`](../../PhilosophyLean/RelativityBooks.lean#L3746)

凡把上述承担视作足够认真的解释，都能给出一个认真且相信进步可能、仍容纳相反学问评价的事例。另有满足此充分条件的解释，不能从相信进步可能一概推出认真。

~~~text
(∀(serious : Resolution → Prop) . (∀(r : Resolution) . engaged(r) ⟶ serious(r)) ⟶ (∃(r : Resolution) . serious(r) ∧ believesProgress(live(r)) ∧ (∃(o, u : Outlook) . live(r, o) ∧ live(r, u) ∧ supportsAdmiration(o, cited) ∧ ¬supportsAdmiration(u, cited)))) ∧ (∃(serious : Resolution → Prop) . (∀(r : Resolution) . engaged(r) ⟶ serious(r)) ∧ ¬(∀(r : Resolution) . believesProgress(live(r)) ⟶ serious(r)))
~~~

**范围**　后一例把认真限定到这种承担。它检验两种说法的逻辑关系，没有裁定现实中哪位行动者不认真。
