# 维勒曼　逐项对读与反例

[回到本章](../Velleman.md) · [总目](../README.md) · [定义与证明](../arguments/Velleman.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 积怨、绝交的动机与行动者的参与

### reinforcement

[《实践理性的可能性》第二版，〈一个人行动时发生了什么〉页 123](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=130>) · [正文第 17 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L17) · [Lean 第 5 行](../arguments/Velleman.lean#L5)

> the weaker motive

较弱的动机

较弱的动机得到行动者的支持后可以获胜。比较力量时，维勒曼把这份支持也算进获胜的动机组合。

~~~lean
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r ≤ k
~~~

**回译**　强度相加且用自然数记，弱的一边所获增援有一个刚好足以反超的最小值。

**范围**　设了可以相加的量和严格胜出。数字不能衡量一个理由该不该接受，也未辨出什么干预才算行动者参与。

**编者另设的条件检验**　把刚好达到最小增援量也算成未反超。

~~~lean
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r < k
~~~

[反例与反证](../arguments/Velleman.lean#L593)　按定义最小量本身已足以反超。把它代回严格不等式，就要求一个数严格小于自己。

## 按照对行动的理解把事情做出来

### aim

[《实践理性的可能性》第二版新导言页 4，参页 5](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=11>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L23) · [Lean 第 20 行](../arguments/Velleman.lean#L20)

> doesn’t represent it

并没有把它表象出来

维勒曼把追求理解同解除困惑联系起来。这里考察行动者没有预先表象理解这一目标，动作仍能符合随场合而异的自我描述的情形。

~~~lean
∀ {S : Type} (d : S → Bool) (imagineGoal : S → Prop), (∀ s, ¬imagineGoal s) → (∃ s t, d s ≠ d t) → (∃ act, Directed d act ∧ ¬∃ s, imagineGoal s) ∧ ∀ act, Directed d act → ¬∃ k, ∀ s, act s = k
~~~

**回译**　假定每个场合都未另行表象「理解」这一目标，且有两个场合的自我描述不同。就有一种能逐处符合描述的行动安排，仍没有哪个场合表象了该目标。凡逐处相符的安排，动作都不会处处固定不变。

**范围**　相符只作最低限度的试验。它没说明什么引起变化，没从没有明说目标推出行动无目的。

### diversion

[同书第十章〈信念的目的〉页 249](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=256>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L29) · [Lean 第 32 行](../arguments/Velleman.lean#L32)

> a biased belief

一个受偏见影响的信念

偏见可以妨碍信念随证据调整。移去偏见后，受阻的纠正倾向才有机会显出来。

~~~lean
∃ f g : Bool → Bool → Bool, (∀ e, f true e = g true e) ∧ f true true = true ∧ Revises f ∧ ¬Revises g ∧ ¬∃ p : (Bool → Bool) → Prop, ∀ h, Revises h ↔ p (h true)
~~~

**回译**　有干扰时两套反应逐项相同，明有反证也照旧坚持。只在去除干扰时才显示其中一套能改。观察受阻一栏不足以分辨。

**范围**　把反证定得足够强，纠正定成两项反应。偶有改口仍不足以定义作者所谓以真为调节方向。

## 医生的预告同时给护士下了指示

### nurse

[〈认识上的自由〉页 50、54–55，安斯康姆的医生和护士](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=57>) · [正文第 35 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L35) · [Lean 第 312 行](../arguments/Velleman.lean#L312)

> lab

化验室

医生说出目的地，护士就把话当指示。固定先行原因只会有一种预告，改变预告的内容却会改变护士的去向。

~~~lean
∀ {D : Type} (go : D → D) (say : D → Prop) (s l : D), s ≠ l → (∀ x, go x = x) → (∀ x, say x ↔ x = s) → (go s = s ∧ go l = l) ∧ ¬say l ∧ ¬(∃ x, go x = s ∧ go x = l) ∧ ¬(∃ y, ∀ x, go x = y)
~~~

**回译**　设手术室和化验室不同，护士总按预告去相应地点，医生实际只说手术室。说手术室就去手术室，说化验室就去化验室，尽管后者没有说出。同一答话不能让去处既是手术室又是化验室，也没有对所有答话固定不变的去处。

**范围**　把可合理指示的地点当作输入域，按指示行动另作条件。反事实地换输入不表示完整先行原因相同而能有两个实际发言。

### flight

[〈实践知识札记〉页 346–350](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=353>) · [正文第 49 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L49) · [Lean 第 327 行](../arguments/Velleman.lean#L327)

> only by believing

只有通过相信

彼得·潘先说只有相信才能飞。故事接着让孩子们知道，一旦相信就能飞。

~~~lean
(∃ f, OnlyIf f ∧ ¬IfBelieved f) ∧ ∀ g, OnlyIf g → IfBelieved g → g true = true ∧ g false = false
~~~

**回译**　能飞须先相信，仍容许一概飞不起来。再给相信就能飞，才得到在相信和不信两种输入上各自应验。

**范围**　只试真假依赖。没有把某句话会使自己成真当成已经有证据相信它，也没有证明人能随意相信任何事。

## 实践思考对动作的监督与接管

### leaving

[《从自我到自我》第二版，〈作为叙述者的自我〉页 301](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=318>) · [正文第 55 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L55) · [Lean 第 87 行](../arguments/Velleman.lean#L87)

> I’m leaving

我这就走

「我这就走」可以给行动添一分力量。发话以前已有的动机强弱，也影响这句话能否改变结果。

~~~lean
∀ strength say cost : Nat, ((Goes strength say cost true ∧ ¬Goes strength say cost false) ↔ strength < cost ∧ cost ≤ strength + say) ∧ ((∀ t, Goes strength say cost t) ↔ cost ≤ strength) ∧ ((∀ t, ¬Goes strength say cost t) ↔ strength + say < cost)
~~~

**回译**　发话才走、沉默就不走，恰好是原有动力不足而加上发话的力量便达到门槛。两种情况下都走，恰好是原动力已经足够。两种情况下都不走，恰好是合力仍不足。

**范围**　用固定门槛，发言只能增力。原文没有给心理量定单位，模型也不含越说越不愿走的情形。

### awards

[《实践理性的可能性》第八章〈怎样分享一个意向〉页 190](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=197>) · [正文第 57 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L57) · [Lean 第 46 行](../arguments/Velleman.lean#L46)

> research fellowship

研究奖助职位

修订履历时既可想争取研究奖助，也可想争取访问教职。例中同年无法同时得到两项。

~~~lean
∀ {U : Type} (grant visit : U → Prop), (∃ u, grant u) → (∃ u, visit u) → (∀ u, grant u → ¬visit u) → (∀ g : Bool, ∃ u, if g then grant u else visit u) ∧ ¬∃ u, ∀ g : Bool, if g then grant u else visit u
~~~

**回译**　假定两项各有取得的可能，得到研究奖助的场合都得不到访问教职。于是先挑任一项，都能找到实现的场合，却没有一个场合能使两项同时实现。

**范围**　没有替行动者决定哪些结果受他控制。知道不相容且要制定一致的计划，是从可行性到计划限制另需的条件。

### walks

[同书第八章页 208](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=215>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L59) · [Lean 第 66 行](../arguments/Velleman.lean#L66)

> both of us

我们两个

各自说要散步，或一人提出「你去我就去」、对方应允，都可能使两人出门。后一种说法把自己出门的条件系于对方现在也立下相应意向。撤去一句话，能看出另一句在各自安排中的作用。

~~~lean
separate true true = conditional true true ∧ Mutual conditional ∧ ¬ Mutual separate ∧ ¬∃ p : Result → Prop, ∀ f, Mutual f ↔ p (f true true)
~~~

**回译**　双方的话都有效时全都出门。抽走对方的那句话，自己是否仍出门在两种安排下不同。仅看完整情形的结果不能判定这种相依性。

**范围**　把条件依赖作为试验。还未要求双方各自表述这种共同的因果效力，因而不足以定义共享意向。

### reception

[同书第八章页 206](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=213>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L59) · [Lean 第 79 行](../arguments/Velleman.lean#L79)

> I must recognize

我得认出

提议者须听懂对方的答复并相信对方当真同意。这里对说话的双方都检查这一条件。

~~~lean
∀ {p q : Prop}, p → q → ∀ heardP heardQ : Prop, triggered p q heardP heardQ ↔ heardP ∧ heardQ
~~~

**回译**　在两句都说妥的条件下，按此互认办法，两头都被激活还须且只须各自领会对方。

**范围**　把领会并相信合写为一项。没有假定日常谈话必然真诚，也没有保证一定走成。

## 合作的收益和选择推理原则的根据

### interrogate

[〈决定怎样决定〉页 212–213](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=219>) · [正文第 63 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L63) · [Lean 第 365 行](../arguments/Velleman.lean#L365)

> one year

一年

警察的提议。供出对方给自己减一年，给对方加两年。

~~~lean
∀ k : Int, (∀ y, years k true y + 1 = years k false y) ∧ years k true true = years k false false + 1
~~~

**回译**　无论对方供不供，自己供出对方都少一年。双方都供比双方都沉默，自己却多一年。

**范围**　把基础年数当带符号的量来平移，没有把实际刑期允许为负的主张归给作者，也未把供述好坏简化为年限的道德判断。

### bothSpeak

[〈决定怎样决定〉页 213](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=220>) · [正文第 63 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L63) · [Lean 第 378 行](../arguments/Velleman.lean#L378)

> irrespective

不论对方怎么做

警方分开审问两名嫌疑人。两人各自只计自己的刑期，能单方面改动的也只有自己的供述。

~~~lean
∀ a b : Int, ∀ x y : Bool, StablePair a b x y ↔ x = true ∧ y = true
~~~

**回译**　固定双方基准刑期，谁都不能单方面改成更短刑期，恰在两人都供述时。

**范围**　两人同时改变仍能改善。协议产生新的理由或改变对方如何应答时，此判准未计入这些改变。

### fuse

[〈决定怎样决定〉页 231–232，前后决定与自主](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=238>) · [正文第 69 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L69) · [Lean 第 395 行](../arguments/Velleman.lean#L395)

> lit fuse

点着的引线

引线点燃后照常烧下去。维勒曼用这幅图景考察，较早的决定在后来还有重审余地时所起的作用。

~~~lean
let D := fun p (_ : Bool) => p; let R := fun p q : Bool => p && q; let N := fun (_ : Bool) x => x; D true true = R true true ∧ N true true = R true true ∧ Keeps R ∧ ¬ Keeps N ∧ ¬ Keeps D
~~~

**回译**　先有决定，后来也同意，三种办法都做。只有两项相合才做的办法通过三种指定情形的检验。只靠今天决定和只靠明天意愿的办法各有一次失败。

**范围**　只试决定既有效又容许重审的局部要求。后来可以不执行，不等于后来在任何处境下都可以不顾先前承诺。

### mirror

[〈决定怎样决定〉页 236 注 35](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=243>) · [正文第 71 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L71) · [Lean 第 410 行](../arguments/Velleman.lean#L410)

> commitments

承诺

把自己的行动系于对方行动，或系于对方已作的承诺，会给两人的决定留下不同的余地。

~~~lean
(∃ x y : Bool, (x = y ∧ y = x) ∧ x = true) ∧ (∃ x y : Bool, (x = y ∧ y = x) ∧ x = false) ∧ ∀ a b, ∃ z, Meets a b z ∧ ∀ u, Meets a b u → u = z
~~~

**回译**　两人都且仅在对方做时才做，既可都做也可都不做。另把两人是否已作相应承诺给定，若各人行动恰随对方有无该承诺，行动组合就唯一。

**范围**　双方行动同真同假，还没有谁先做的限制。若要各等对方先做，便遇到第 234 页所说无从开始的困难。后半项另把承诺是否相应设为可预先判别。

## 记忆和预期中的第一人称

### fission

[《从自我到自我》第八章〈从自我到自我〉页 251](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=268>) · [正文第 81 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L81) · [Lean 第 110 行](../arguments/Velleman.lean#L110)

> two different perspectives

两个不同的视角

分裂后两位继承者都能接续原来的预期。指称随后接续的那一位，在此失去单一的指向。

~~~lean
∀ {P : Type} (follows : P → Prop) (x y : P), follows x → follows y → x ≠ y → (¬∃ z, Alone follows z) ∧ ∃ r, (∀ s, r s → follows s) ∧ Alone r x ∧ ¬r y
~~~

**回译**　两名不同继承者都满足原条件，便无唯一人选。可以另加限制只取第一人，却已把第二人排掉。

**范围**　新增限制人为指定。作者追问未经另行指定的第一人称预期，未否认分别想象两种后来的经历。

## 表扬中的羞耻和爱中的情感防备

### partnership

[同书第四章〈作为道德情感的爱〉页 135](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=152>) · [正文第 95 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L95) · [Lean 第 130 行](../arguments/Velleman.lean#L130)

> What about us?

我们之间呢？

威廉斯例中，妻子同陌生人同时遇险。维勒曼认为丈夫应当先救妻子。他借雷尔顿的措辞，让妻子诉诸两人之间的承诺和依赖。

~~~lean
∀ {P V : Type} (dignity : P → V) (history : P → Prop) (w s : P), dignity w = dignity s → history w → ¬history s → (¬∃ f : V → Prop, ∀ p, history p ↔ f (dignity p)) ∧ ∃ g : V → Prop → Prop, g (dignity w) (history w) ∧ ¬g (dignity s) (history s)
~~~

**回译**　两人在人格价值这一标记上相同。只读它找不出谁与当事人有特定关系。把共同经历也给出便能分开。

**范围**　标记相同表示模型不按尊严分级。多了一项分别两人的根据，尚未作出应当先救谁的总裁决。

### exemplar

[同书第六章〈理性的超我〉页 191](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=208>) · [正文第 97 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L97) · [Lean 第 119 行](../arguments/Velleman.lean#L119)

> reevaluating the instances

回过头来评价那些范例

孩子从父母那里学得判断的尺度，后来还会回头评判父母，发现别人做得更好。

~~~lean
∀ {P : Type} (now : P → Nat) (parent other : P), now parent < now other → ¬(∀ x, now x ≤ now parent) ∧ ∀ old : P → Nat, (∀ x, old x ≤ old parent) → ¬(∀ x y, old x ≤ old y ↔ now x ≤ now y)
~~~

**回译**　只要有一人优于父母，就不能仍以父母作无可超过的标尺，也绝不可能把这种旧标尺的全部高下关系原样保留。

**范围**　只取一个可排序的方面。没给出儿童发展规律，也没有把人作为目的的价值排成高低。

## 内疚中的失信之忧和幸存者的经验

### thirdParty

[〈别担心，感到内疚吧〉页 210–212](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=228>) · [正文第 103 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L103) · [Lean 第 578 行](../arguments/Velleman.lean#L578)

> third parties

第三人

死者已经无法怨幸存者。幸存者所顾虑的，还有他人替死者感到不平的可能。

~~~lean
∀ {P : Type} (d t s : P) (alive responds : P → Prop), ¬ alive d → (∀ x, responds x → alive x) → t ≠ s → responds t → ¬ responds d ∧ ∃ y, y ≠ d ∧ y ≠ s ∧ alive y ∧ responds y
~~~

**回译**　若只有活着的人能表达这种反应，另有一位有此反应且有别于幸存者的人，那么受害人既已死亡便不能作此反应，另有一个与两者都不同的活人能。

**范围**　给第三人的反应作条件，未把反应必然出现、怨有正当理由或幸存者有过错写进式子。

## 暂时搁置既有身份和练习一种理想

### stepOut

[《从自我到自我》〈意愿法则〉页 413–414](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=430>) · [正文第 109 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L109) · [Lean 第 493 行](../arguments/Velleman.lean#L493)

> step out

退出那种处境

退出某种身份的理由，须在本人仍有该身份时衡量。此时那一身份所给的理由仍在起作用。

~~~lean
∀ {R : Type} (all base : R → Prop) (supports : (R → Prop) → Prop), (∀ r, base r → all r) → supports base → ¬supports all → (∃ r, all r ∧ ¬base r) ∧ ¬ (∀ x y, (∀ r, x r → y r) → supports x → supports y)
~~~

**回译**　基本身份给的理由都列在当下理由里。若只看前者支持退出，看全体却不支持，全体里必有前者之外的理由，添理由一概不改变原有支持的规则不成立。

**范围**　两种判断是维勒曼所考察情形的前提。没有据此替任何身份保证道德效力，也没有从形式结果推出哪种判断值得采纳。

### pulled

[〈理想的激励〉页 425–427](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=442>) · [正文第 111 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L111) · [Lean 第 510 行](../arguments/Velleman.lean#L510)

> pull a punch

出拳而收住

出拳时仍可以收住。这里用力度上限模拟临场监督，再考察按固定比例减力能否给出同样的反应。

~~~lean
∀ a b : Nat, 0 < a → a < b → (∀ x, x ≤ a → Limited a x = x) ∧ Limited a b = a ∧ ¬ (∃ n d : Nat, 0 < d ∧ ∀ x, d * Limited a x = n*x)
~~~

**回译**　给定正的力度上限和高于上限的一次出力。不超过上限的任一力度都维持原值，这次超限出力则收在界上。无法将所有力度一律乘以同一个非负有理数就得到这些反应。

**范围**　上限法是项目给的一种简化，原文还允许中止游戏。行为向量模型的一切可能形式并未被排除。

## 《我们怎样相处》讨论中关于目的、意志和情感的三处争论

### search

[菲尔·克拉克〈不可逃避性与行动者的分析〉页 14](<https://abstracta.journals.hhu.de/article/download/219/236#page=12>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L121) · [Lean 第 447 行](../arguments/Velleman.lean#L447)

> Local Search

寻找某物须有找到该物的动机

克拉克以寻找为例。每次寻找都得有找到某物的动机。校读只比较所找的对象，逐次都有，仍可能各异。

~~~lean
∃ seek : Bool → Bool → Prop, (∀ x, ∃ y, seek x y) ∧ ¬ ∃ y, ∀ x, seek x y
~~~

**回译**　可让两次寻找各有对象，又没有同一个对象两次都寻找。

**范围**　这是克拉克提出的量词疑问，不能据此断定维勒曼所说的共同动力不存在。两个寻找者即使找不同东西也可能同求理解自己的行为。

### considered

[〈答《我们怎样相处》的批评者〉页 33–34，答克拉克](<https://abstracta.journals.hhu.de/article/download/222/239#page=4>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L123) · [Lean 第 457 行](../arguments/Velleman.lean#L457)

> as soon as

问题一经提出

维勒曼把进入考虑的行动也列入检验。这里让判准可以任取，追查只检验已选行动所需的条件。

~~~lean
∀ {A : Type} (menu done : A → Prop), (∀ p q, Tests done p q → Tests menu p q) ↔ ∀ a, menu a → done a
~~~

**回译**　只检验已经选定的项目就能代替对所有备选作检验，对任意条件和判断都可靠，恰在没有一个备选漏查时。

**范围**　没有把不合宜的行动在事实上也绝不发生当成共同目的。反向允许挑专门区别遗漏项的判准。

### brave

[〈答批评者〉页 36，答沙皮罗](<https://abstracta.journals.hhu.de/article/download/222/239#page=6>) · [正文第 125 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L125) · [Lean 第 468 行](../arguments/Velleman.lean#L468)

> self-fulfilling

自己促成应验

尚不勇敢时先设想自己勇敢。这种自我描述日后会不会应验，取决于它怎样影响行动。

~~~lean
∃ f g : Bool → Bool, f false = g false ∧ CatchesUp f ∧ ¬ CatchesUp g ∧ ¬ ∃ j : Bool → Prop, ∀ k, CatchesUp k ↔ j (k false)
~~~

**回译**　可以有两种反应，在没有采用新自我描述时相同。一种会在采用后做到，另一种做不到。原来的一条记录不能担保能否做到。

**范围**　输入表示是否采用这种自我描述。行动一回不等于性情已经稳固，也没有把一切意志软弱都说成错误描述。

### disgust

[〈答批评者〉页 38，答达姆斯](<https://abstracta.journals.hhu.de/article/download/222/239#page=8>) · [正文第 127 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L127) · [Lean 第 482 行](../arguments/Velleman.lean#L482)

> disgusting meal

令人作呕的一餐

对晚餐的反感会妨碍听者发笑。若笑话本身就令人反感，换一顿晚餐仍留下原有的理由。

~~~lean
∀ s i m : Prop, (LaughFits s i False ∧ ¬ LaughFits s i m ↔ s ∧ ¬i ∧ ¬¬m) ∧ (i → ¬∃ d, LaughFits s i d)
~~~

**回译**　在这个阻断模型里，移去晚餐因素后笑才合适，恰在已有可笑处、笑话本身无令人恶心处、且不能否认晚餐干扰时。若令人作呕的正是笑话，换餐也无用。

**范围**　把两处反感都定作足够强，模型只处理作者给的强例。笑是否说得过去同实际上笑没笑也还可分开。

## 夏尔巴人的纠纷与行动者怎样说明自己的行为

### distinction

[《道德相对主义的基础》增订版第三章页 36](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=49>) · [正文第 155 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L155) · [Lean 第 216 行](../arguments/Velleman.lean#L216)

> self-referential role

把担当本角色的承诺也写入的角色

维勒曼认为，真正的服务员至少有一部分举止出于担任这一角色的承诺。校读先查承诺所指是否恰是这个角色。

~~~lean
∀ {A R : Type} (does : A → R → Prop) (asks : R → R) (a : A) (r : R), does a r → ((∀ avow, LivesRole does avow asks a r ↔ avow a r) ↔ asks r = r)
~~~

**回译**　在已经做出相应行为时，对任意承诺记录，角色条件都与承担该角色相同，恰好要求所指回的是本角色。

**范围**　只有在所有记录都能试时才推出指向相同。此处没有把实际行为由承诺引出的因果要求做进去。

## 传闻式说法中的消息与来源

### hearsay

[《道德相对主义的基础》第四章页 62](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=75>) · [正文第 183 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L183) · [Lean 第 228 行](../arguments/Velleman.lean#L228)

> reportative evidential

标明传闻来源的语法形式

把消息 p 和有人这样报告过的事实 r 一同断言，否认 r 就同整个断言冲突。单独的 p 仍有为真的可能。

~~~lean
∀ {W : Type} (p r : W → Prop), Denies (fun w => p w ∧ r w) (fun w => ¬r w) ∧ ((¬Denies p (fun w => ¬r w)) ↔ ∃ w, p w ∧ ¬r w)
~~~

**回译**　合取同报告不存在相冲突。单取 p 能避开这种冲突，当且仅当有事情如此但并无该报告的情形。

**范围**　只比真假条件。可否用一句“不对”直接反驳，另受当下谈论的事与发话责任约束。

### reported

[交叉复查，Martina Faller〈转述的言语行为承诺〉2019 年作者稿例 2、19 和 §7](<https://pure.manchester.ac.uk/ws/portalfiles/portal/82760228/Faller_Reportatives_and_Commitments_final.pdf#page=12>) · [正文第 185 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L185) · [Lean 第 299 行](../arguments/Velleman.lean#L299)

> direct denials

对当前话题直接说不

法勒以例 19 说明，直接反驳针对所传的消息。她又区分第三方对消息的责任和转述者对证据的责任。转述者是否当即提出异议，也影响其从属承诺。

~~~lean
(∀ d, record d .source .primary ∧ record d .teller .evidential ∧ ¬record d .teller .primary) ∧ record False .teller .dependent ∧ ¬record True .teller .dependent ∧ ¬∃ f : Prop → Prop, ∀ d, record d .teller .dependent ↔ f (record d .source .primary)
~~~

**回译**　转述者无论是否当即表示异议，第三方对消息内容负原始责任，转述者对证据负责，不负原始责任。转述者未表示异议就有从属承诺，表示异议就没有。只看第三方是否负原始责任，决定不了转述者的从属承诺。

**范围**　后出的语用分析，限于指定的对话。没有把法勒的解释追记为维勒曼的原话，也没有按听说的消息定真假。

## 各地道德涉及的共同题材

### exchange

[《道德相对主义的基础》第五章页 97](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=110>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L231) · [Lean 第 243 行](../arguments/Velleman.lean#L243)

> mutual interpretability

彼此能理解

比较生活方式时，维勒曼看重互相理解。这里分别记下各自理解自己的行动和相互读懂对方的情形。

~~~lean
∃ x y : Bool → Bool → Prop, (∀ a, x a a ∧ y a a) ∧ (∀ a b, x a b → y a b) ∧ ¬Both x true false ∧ Both y true false ∧ ¬∃ test : (Bool → Prop) → Prop, ∀ r, Both r true false ↔ test (fun i => r i i)
~~~

**回译**　两人的自我理解都没变，每一项原能理解的都保留，相互理解仍能从无到有。只读各自能否理解自己，判不了双方能否相互理解。

**范围**　只取两个人对一项做法的理解。能读出别人做什么与能一起认可同一理由还差一步。

### meeting

[同书第五章页 98–99](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=112>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L231) · [Lean 第 263 行](../arguments/Velleman.lean#L263)

> path-dependent

要看从哪里出发，经过哪些改变

维勒曼说，生活方式即使日后趋同，结果也同各自走过的路有关。这里假设在两份记录中都补入同一批互相理解的关系，其中有些可以早已存在。

~~~lean
∀ {P : Type} (a b learn : P → P → Prop), (∀ i j, Learn a learn i j ↔ Learn b learn i j) ↔ ∀ i j, ¬learn i j → (a i j ↔ b i j)
~~~

**回译**　两个起点都补上同一批关系，结果相同，恰好要求不在这批关系之内的各处原先就相同。

**范围**　设共同新增且不损失。作者允许不同社会从各自处境学到不同的东西，没有承诺这种共同课程一定存在。

## 客观自我意识、相伴与独处

### alongside

[同书第六章页 111，转述温尼科特](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=124>) · [正文第 237 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L237) · [Lean 第 277 行](../arguments/Velleman.lean#L277)

> alone in the presence

有人在场时独处

孩子和陪伴者各忙各的，又互相意识到对方在场。

~~~lean
∀ {A T : Type} (attend : A → T → Prop) (a b : A) (i j : T), i ≠ j → (∀ t, attend a t ↔ t = i) → (∀ t, attend b t ↔ t = j) → a ≠ b ∧ ¬(∃ t, attend a t ∧ attend b t) ∧ ∃ aware : A → A → Prop, aware a b ∧ aware b a
~~~

**回译**　二人各自只专注于不同的一项，因而不是同一主体也没有共同专注的对象。另记彼此在场的意识仍相容。

**范围**　意识关系是给出的可行记录，未从分头专注推出确实互知，更没有验证儿童成长过程。

## 选择之间的联系与够用的界限

### pump

[〈理性行动的故事〉页 132–135、138](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=139>) · [正文第 253 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L253) · [Lean 第 558 行](../arguments/Velleman.lean#L558)

> money pump

凭循环交易不断收钱的办法

按三个固定对象和每次所放弃的另一项组成的六个描述，各试一次数值表示。

~~~lean
∀ w a b c d : Nat, 0 < d → Trade w d a → Trade a d b → Trade b d c → c + 3*d = w ∧ c < w ∧ (¬∃ u : Prize → Nat, ∀ p q, Beats p q → u q < u p) ∧ ∃ r : Prize → Prize → Nat, ∀ p q, Beats p q → r q p < r p q
~~~

**回译**　三次交易确实完成、每次收同一正费用，最后钱少三份。循环次序无法给三个对象各配一数来表示。若容许按所放弃者另定数值，三组比较却能一起表示。

**范围**　三次都肯付费是前提。偏好循环本身没推出付过一次钱还愿意再付。六种描述能拟合记录，也可能失去跨场合的约束。

### odds

[〈理性行动的故事〉页 126 注 3，参次页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=133>) · [正文第 255 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L255) · [Lean 第 338 行](../arguments/Velleman.lean#L338)

> proportion

比值

取确定选项以上的收益 g，以下的损失 d。胜负权重 w、l 不须已归一。

~~~lean
∀ g d w l : Nat, 0 < d → 0 < l → (w*g = l*d ↔ w*(g+d) = (w+l)*d) ∧ (w*g = l*d → w*g < (w+l)*d)
~~~

**回译**　损失和负方权重为正。两面加权损益相等恰在胜方权重乘收益损失之和等于总权重乘损失时。此时胜方权重乘收益却严格小于总权重乘损失。

**范围**　第一项给出从赔率到概率的换算，第二项排除把概率直接写作反比。没有从一场赌局恢复整套信度与效用函数。

### tickets

[〈理性行动的故事〉页 127，连续性一段](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=134>) · [正文第 255 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L255) · [Lean 第 354 行](../arguments/Velleman.lean#L354)

> continuity

连续性

项目另配三项效用 7、3、1，检验上一页等式在两种读法下的结果。

~~~lean
1*(7-3 : Nat) = 2*(3-1 : Nat) ∧ 1*7 + 2*1 = (1+2 : Nat)*3 ∧ 1*(7-3 : Nat) ≠ (1+2 : Nat)*(3-1) ∧ 1*7 + 1*1 ≠ (1+1 : Nat)*3
~~~

**回译**　胜负一比二，收益四和损失二正好抵消，赌局与确定的三同值。胜率却不等于二除四，胜负各半时赌局也不与三同值。

**范围**　数字仅供辨认原文中比例的两个分母，不能代替连续性公理。

### sufficient

[〈理性行动的故事〉页 148–149](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=155>) · [正文第 257 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L257) · [Lean 第 422 行](../arguments/Velleman.lean#L422)

> two million

两百万

宁取稳得的一百万，即使赢两百万的胜算任意高也不愿放弃它。有限的效用损失会在足够高的胜算下被抵消。

~~~lean
∀ g l : Nat, 0 < g → ∀ n : Nat, ∃ w, n < w ∧ l < w*g ∧ w < w+1
~~~

**回译**　只要胜出的额外效用为正，用同一整数刻度记有限损益，给定任一界都能找到比它多的胜签，再放一张负签。期望净收益已正，风险仍未消失。

**范围**　可放大有理数刻度。须允许这样一系列胜算，且按相同比例的主观权重评定。没有把实际人对小概率的态度写成效用定理。

### sameToss

[〈理性行动的故事〉页 149 注 33](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=156>) · [正文第 259 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L259) · [Lean 第 435 行](../arguments/Velleman.lean#L435)

> the same toss

同一次掷币

两张赌票押的是同一次掷币的相反两面。合并收益时能实现的结果取决于这项联系。

~~~lean
(∀ s, (∃ r, coupon s r < 2) ∧ ∃ r, 2 < coupon s r) ∧ (∀ r, coupon true r + coupon false r = 5 ∧ 2+2 < coupon true r + coupon false r) ∧ ¬ (∀ x y, 2+2 < coupon true x + coupon false y)
~~~

**回译**　以五十万美元为单位。两张票单独各有低于二和高于二的结果。押同一次掷币的相反两面，合计总是五，超过两份确定的二。结果若能独立指定便无此保证。

**范围**　按两笔可累加、每次都可取确定款处理，正文另同最初单笔一百万比较。只证明收入，不曾把收入等同于人的效用。

## 晚宴邀请、患者的选择与一生的福祉

### invitation

[《无价》第二章〈反对死亡权〉页 10–11](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=17>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L271) · [Lean 第 145 行](../arguments/Velleman.lean#L145)

> absent

缺席

晚宴邀请让人能选择出席或缺席，却使他失去了原来无须作选择就可缺席的处境。

~~~lean
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ ¬ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

**回译**　受邀后能到也能不到，原来未受邀便自然缺席这一项已不在其中。若此人最喜欢未受邀，其次赴宴，最后谢绝，每个新选项都更差。只算到场与否无法复原偏好。

**范围**　本例限定可用的回应。未必所有人都如此排序，没有由此算出临床上应怎样做。

**编者另设的条件检验**　把受邀后可以不到场，读成仍保有未获邀请而缺席这一选项。

~~~lean
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

[反例与反证](../arguments/Velleman.lean#L600)　赴宴与拒绝都要回应邀请。即使偏好依次为原样缺席、赴宴、拒绝，受邀之后第一种行动已经消失。

### ascent

[同书第七章〈福祉与时间〉页 144](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=151>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L277) · [Lean 第 172 行](../arguments/Velleman.lean#L172)

> an upward trend

向好的势头

让两段历程的各时福祉逐一配上，顺序倒过来。

~~~lean
∀ l h : Nat, l < h → ∃ a b : Life, total a = total b ∧ climbs a ∧ ¬climbs b ∧ ¬∃ p : Nat → Prop, ∀ z, climbs z ↔ p (total z)
~~~

**回译**　总和相同的两段人生可以一段上升、一段下降。只读总和不能判断是否上升。

**范围**　只有两期。上升本身应否评价得更好，书中另有理由和保留。

### careers

[同书第七章页 150](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=157>) · [正文第 277 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L277) · [Lean 第 185 行](../arguments/Velleman.lean#L185)

> electoral victory

竞选胜利

竞选的辛劳有所成，或碰巧中彩票，可能有相同的福祉曲线。

~~~lean
∀ {T : Type} (v : Life → T), (∃ f : Nat → Nat → T, ∀ l, v l = f l.early l.later) ↔ ∀ i j, v ⟨i,j,true⟩ = v ⟨i,j,false⟩
~~~

**回译**　在只再区分成就是否与前期努力相连的三项记录中，评价仅靠两期福祉就能给出，恰好要求无论两期各值如何都忽略那项联系。

**范围**　正反两边都要检查所有配对记录。未断定努力有成一定胜过意外之喜。

## 出生、回顾与前人留下的生活条件

### beforeBirth

[同书第六章第一部页 97，参该章页 79 注 1](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=104>) · [正文第 281 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L281) · [Lean 第 202 行](../arguments/Velleman.lean#L202)

> prenatal selves

出生前的自我

维勒曼姑且让两条历史中出生的孩子在数上同一，再追查出生以前能把两个结果都当作自己将来的过去自我。

~~~lean
∀ {S I : Type} (person : S → I) (prior : S → Prop) (link : S → S → Prop) (a b : S), person a = person b → (∀ z, prior z → link z a → ¬link z b) → ¬Lost prior link a b ∧ ¬(∀ x y, person x = person y → Lost prior link x y)
~~~

**回译**　两种后来的经历归于同一人。若分歧之前无人同时有通向二者的第一人称联系，便不能仅凭同人判有这类被剥夺者。

**范围**　把维勒曼需要的联系列为条件。没有证明一切伤害都须有这种联系，也没有从缺少个人抱怨推出可任意耗费资源。

### retrospect

[《无价》〈前景中的人〉第三部分页 122–124](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=130>) · [正文第 285 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L285) · [Lean 第 523 行](../arguments/Velleman.lean#L523)

> fourteen

十四岁

「十四岁时生下的孩子」和眼前亲自相识的这个孩子是同一人。两种想到孩子的方式，使母亲可以有不同的回顾态度。

~~~lean
∀ {D P : Type} (child : D → P) (regret : D → Prop) (a b : D), child a = child b → regret a → ¬regret b → a ≠ b ∧ ¬∃ f : P → Prop, ∀ d, regret d ↔ f (child d)
~~~

**回译**　若两种呈现方式指向同一个孩子，母亲在前一种方式下后悔，在后一种方式下并不后悔，两种呈现方式必有别。后悔与否不能只由所指的孩子决定。

**范围**　不后悔还没有说出爱或庆幸。第 124 页的母亲当初须决定要不要生一个孩子，日后因熟识这个孩子而有的爱还不能给当时的决定提供理由。

### extension

[《无价》页 125，比较继续一段人生与开始一段人生](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=132>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L287) · [Lean 第 535 行](../arguments/Velleman.lean#L535)

> continuing

继续

没有受益或受损者时不配效用数，把这情形同已有两段可比较的生活分开。

~~~lean
∀ {L : Type} (v : L → Option Nat) (n s l : L) (a b : Nat), v n = none → v s = some a → v l = some b → (Better v l s ↔ a < b) ∧ ¬ Better v l n ∧ ¬ Better v n l
~~~

**回译**　前项未赋值，短、长两段生活各有数值。长的较好恰在第二个数较大。它同未赋值项之间两个方向的更好都不成立。

**范围**　未赋值并非给零。两段使用数值只为试比较有没有双方，未假设延长必有益，也未把一生的好坏当作时段数值的和。
