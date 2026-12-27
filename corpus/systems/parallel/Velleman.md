# 维勒曼　逐项对读与反例

[回到本章](../Velleman.md) · [总目](../README.md) · [定义与证明](../arguments/Velleman.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 动机怎样起作用，行动者怎样参与

### reinforcement

[《实践理性的可能性》第二版，〈一个人行动时发生了什么〉页 122–123](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=130>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L21) · [Lean 第 7 行](../arguments/Velleman.lean#L7)

> the agent makes the weaker motive prevail

行动者使较弱的动机获胜

想依理由行事的愿望使人审查动机，也会支持看来给出最强理由的那一项。维勒曼在这里取的是该项单独不能取胜，得到这样一份支持以后，合起来能够取胜的情形。

~~~lean
∀ {M : Type} (best : M → Prop) (backs : M → M → Prop) (wins : (M → Prop) → Prop) (m d : M), best m → (∀ x, best x → backs d x) → ¬ wins (fun x => x = m) → (backs d m → wins (Backed m d)) → d ≠ m ∧ backs d m ∧ ∃ g, wins g ∧ g m ∧ g d
~~~

**回译**　若在所举场合，依理由行事的愿望支持了给出最好理由的动机，这项动机单独不能取胜，得到该愿望的支持后两者合力便能取胜，那么提供支持的是另一个动机，获胜的组合中既有原来的弱动机，又有支持它的动机。

**范围**　以同一场合中哪些动机能合力取胜来比较。得到支持足以取胜只就第 123 页所举的场合而说。把评判、抉择和支持的活动归给行动者，依第 122 页的功能解释。

**编者另设的条件检验**　把支持它的动机从获胜组合中去掉。

~~~lean
∀ {M : Type} (best : M → Prop) (backs : M → M → Prop) (wins : (M → Prop) → Prop) (m d : M), best m → (∀ x, best x → backs d x) → ¬ wins (fun x => x = m) → (backs d m → wins (Backed m d)) → d ≠ m ∧ backs d m ∧ ∃ g, wins g ∧ g m ∧ ¬ g d
~~~

[反例与反证](../arguments/Velleman.lean#L610)　只取原来的弱动机和推动评判的愿望两项，分别标为 0 和 1。规定须两者都在才能获胜。原条件全部满足，去掉后者便没有获胜的组合。

## 实践知识与行动的理由

### aim

[《实践理性的可能性》第二版新导言页 4，参页 5](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=11>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L29) · [Lean 第 25 行](../arguments/Velleman.lean#L25)

> doesn’t represent it as an end in view

没有把理解设想成眼前要实现的目标

第二版导言把智性动机称为驱力。理解之所以能充当求知的目的，在于它可以解除不理解所带来的不安。

~~~lean
∀ {D X : Type} (release directs represents : D → X → Prop) (d : D) (u : X), (∀ x, release d x → directs d x) → release d u → ¬ represents d u → directs d u ∧ ∃ x, directs d x ∧ ¬ represents d x
~~~

**回译**　若驱力因某种结果而得到满足，这结果便是该驱力所指的目的。若理解解除求知驱力带来的不安，而驱力没有把理解表象为要实现的目标，就有一种目的由驱力给出，驱力本身却未表象这个目标。

**范围**　按第 4 页所说，限于摆脱困惑的驱力。假定理解能满足这份驱力。关于自己将做什么的判断怎样促成相应行动，还要结合随后所说的第一人称处境。

### diversion

[同书第十章〈信念的目的〉页 249](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=256>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L43) · [Lean 第 34 行](../arguments/Velleman.lean#L34)

> a biased belief is diverted from the truth

偏见使信念偏离真相

信念即使暂时听不进证据，也可能是求真的倾向受了阻碍。幻想自己备受欢迎，原本就没有随证据追踪真相的倾向。

~~~lean
∀ {A : Type} (tracks diverted : A → Prop) (belief fantasy : A), (∀ x, diverted x → tracks x) → diverted belief → ¬ tracks fantasy → (diverted belief ∧ tracks belief) ∧ ¬ diverted fantasy
~~~

**回译**　若唯有原本有追踪真相倾向的态度才可能受到误导，偏见使这份信念偏离真相，而幻想并无追踪真相的倾向，那么信念虽已偏离，仍有这份倾向。幻想无从在这个意义上受到误导。

**范围**　倾向受阻时仍可存在。这里按维勒曼所举的两种态度来读「误导」，没有规定遇到哪一项证据就必然改信。

## 作决定时感到未来敞开

### nurse

[〈认识上的自由〉页 50、54–55，安斯康姆的医生和护士](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=57>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L51) · [Lean 第 295 行](../arguments/Velleman.lean#L295)

> the nurse stands ready to do whatever the doctor says

医生怎样说，护士就准备照办

护士在合理范围内照医生的话做。病人听见医生预告去手术室，护士照办，使预告成真。医生本来也可以说对另一个去处。

~~~lean
∀ {D : Type} (go : D → D) (reasonable say : D → Prop) (s l : D), s ≠ l → reasonable s → reasonable l → (∀ d, reasonable d → go d = d) → (∀ d, say d ↔ d = s) → (∀ d, say d → go d = d) ∧ say s ∧ ¬say l ∧ go l = l ∧ go s ≠ go l
~~~

**回译**　在先行条件使医生只会说手术室的情形下，他实际所说的符合护士随后所做的。化验室也在护士愿意照办的范围内。医生不会这样说，但假若说了，护士的去向就会符合这句预告，同她实际要去的地方有别。

**范围**　随预告而变的去向由响应函数给出。第 50 页注 6 明说这种关系限于护士肯照办的地点。

### flight

[〈实践知识札记〉页 346–347，参页 349–350](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=353>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L65) · [Lean 第 311 行](../arguments/Velleman.lean#L311)

> Peter is a reliable authority

彼得在这件事上的话靠得住

彼得·潘告诉孩子们，相信自己会飞就能飞，只有这样才飞得起来。他们在这件事上信得过彼得。

~~~lean
∀ {S : Type} (yes no fly groundsYes groundsNo : S → Prop), (∀ s, yes s → fly s) → (∀ s, fly s → yes s) → (∀ s, no s → ¬yes s) → (∀ s, yes s → groundsYes s) → (∀ s, no s → groundsNo s) → (∀ s, yes s → fly s ∧ groundsYes s) ∧ (∀ s, no s → ¬fly s ∧ groundsNo s)
~~~

**回译**　把两种相信各自会有的后果写在相应场合里。相信会飞便飞起来。若相信不会飞就不会同时相信会飞，而飞行又以相信会飞为条件，于是他们果真不会飞。再给出彼得的话为两种相信分别提供的根据，两种情形中的信念便都既真又有可靠根据。

**范围**　彼得的话在故事里可信，相反的信念不能并持，也都作为前提。两种相信分别考察。第 347 页再用这个结果回答两位怀疑者。

## 叙述行动与共同作决定

### leaving

[《从自我到自我》第二版，〈作为叙述者的自我〉页 301](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=318>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L89) · [Lean 第 91 行](../arguments/Velleman.lean#L91)

> Even if he is already determined to leave the office

即使他已非离开办公室不可

维勒曼说，发话有时能促使自己离开，有时说过仍坐着。即使已经非走不可，去哪里也可能随自己怎样接着说而改变。

~~~lean
∀ {S D : Type} (leaves : S → Prop) (narrated actual : S → D) (s t : S), (∀ u, leaves u) → narrated s ≠ narrated t → actual s = narrated s → actual t = narrated t → (leaves s ∧ leaves t ∧ actual s ≠ actual t) ∧ ¬ ∃ d, ∀ u, actual u = d
~~~

**回译**　若在所说的几种叙述下都将离开，写进叙述的两种不同去处又各能照说的实现，那么就有两种叙述都会使离开这句话应验，却带来不同的去处。因而这些叙述下没有一个共同固定的去处。

**范围**　取第 301 页所说非走不可而去处尚能自定的一种可能。分别写下叙述和随之实现的去处。离开已定，回家、喝一杯或散步中哪些仍做得到，要按当时的动机来定。

### awards

[《实践理性的可能性》第八章〈怎样分享一个意向〉页 190–191](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=197>) · [正文第 93 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L93) · [Lean 第 43 行](../arguments/Velleman.lean#L43)

> aim to win a research fellowship

以取得研究奖助职位为目标

更新履历可同时为求得奖助和访问教职。维勒曼沿用布拉特曼所说的狭义意向，指用计划及类似的承诺把要做的事定下来。

~~~lean
∀ {A W : Type} (goal plan : A → Prop) (gets : W → A → Prop) (f v : A), goal f → goal v → (∀ w, gets w f → ¬ gets w v) → (∀ x y, plan x → plan y → ∃ w, gets w x ∧ gets w y) → (goal f ∧ goal v) ∧ ¬ (plan f ∧ plan v)
~~~

**回译**　若更新履历为的是争取两项机会，申请人明知两项不能兼得，理性的计划又只容许把能同时实现的结果一起定下来，那么两项可以同是他的目标，却不能同是他已经定下要取得的结果。

**范围**　可实现的情形按当事人所知来取。把计划中的结果可以实现于同一情形，列作理性上的要求。争取某一职位是他可决定的事，能否得到还取决于有关机构。

### reception

[同书第八章页 206](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=213>) · [正文第 101 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L101) · [Lean 第 74 行](../arguments/Velleman.lean#L74)

> I must recognize that you have issued it

我得认出你已经立下了这个意向

提议者本还得认出对方已立意去走。会话中默认彼此听懂并相信所说的话，对方又在话里明说了这份意向，因而这层要求可以不另说。

~~~lean
∀ {U : Type} (issued understood credited recognized : U → Prop) (u v : U), (∀ x, issued x → understood x ∧ credited x) → (∀ x, issued x → understood x → credited x → recognized x) → ((issued u ∧ issued v) ↔ (issued u ∧ issued v ∧ recognized v ∧ recognized u))
~~~

**回译**　若双方每次听到对方表明意向，都会听懂并相信，听懂而相信便能认出对方已立意，那么双方各自表明意向，就等于双方表明意向而且彼此认出对方已立意。

**范围**　依第 206 页，把话语限于自称已经立意的说法。双方各有理解、相信和认出的条件。此处给出何以可以省说认出这一层，接着还须读第 207 页如何从认出到动身。

### walks

[同书第八章页 207–208](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=215>) · [正文第 103 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L103) · [Lean 第 59 行](../arguments/Velleman.lean#L59)

> we jointly make up both minds simultaneously

两个人同时拿定主意，都是双方一起定的

说「你去我就去」和「那我就去」时，双方各自表明自己的意向，也说出这两句话合起来将怎样催自己动身。对方的说法正好给出了各自话中的条件。

~~~lean
∀ {U A : Type} (says : U → Prop → Prop) (prompt : U → U → A → Prop) (u v : U) (a b : A) (p q : Prop), says u p → says v q → says u (q → prompt u v a) → says v (p → prompt u v b) → (PairSays says u v (prompt u v a) → prompt u v a) → (PairSays says v u (prompt u v b) → prompt u v b) → (PairSays says u v (prompt u v a) ∧ PairSays says v u (prompt u v b)) ∧ (prompt u v a ∧ prompt u v b)
~~~

**回译**　若各自都表明自己的意向，且都说出在对方有相应意向时两句话将合力催自己出门，那么对双方各有一条由这两句话推出的结论，说明这番话会催自己动身。若双方各自都因不愿让所说落空而照此行动，就同有这一番话在促成各自的散步。

**范围**　PairSays 取一方说出的条件句和另一方说出的条件。prompt 用同一对话语指明所说的促动和实际的促动。由合说的内容到实际效力，须补入双方听懂、相信并会据此动身等条件。

## 选择推理原则的根据与跨时的自主

### interrogate

[〈决定怎样决定〉页 212–213](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=219>) · [正文第 109 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L109) · [Lean 第 360 行](../arguments/Velleman.lean#L360)

> his sentence (whatever it otherwise would have been) will be shortened by one year

无论原先会判多久，他的刑期都缩短一年

警察告诉每名嫌疑人，供出对方，自己少坐一年牢，对方多坐两年。

~~~lean
∀ k : Int, (∀ y, years k true y + 1 = years k false y) ∧ years k true true = years k false false + 1
~~~

**回译**　给定各自原定的刑期，无论对方供不供，自己单独改口供出对方，都少一年。双方都供却比双方都缄口各多一年。

**范围**　用带符号的整数记录刑期增减，只算警方给出的得失。真实刑期的下限和供述的道德评价都留在算式外。

### bothSpeak

[〈决定怎样决定〉页 213](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=220>) · [正文第 109 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L109) · [Lean 第 373 行](../arguments/Velleman.lean#L373)

> irrespective of what the other does

无论对方怎么做

两名嫌疑人分开受讯时，各自只算自己的刑期，并把对方的答话固定下来。

~~~lean
∀ a b : Int, ∀ x y : Bool, StablePair a b x y ↔ x = true ∧ y = true
~~~

**回译**　即使两人原定的刑期不同，双方都不能靠自己改口再减刑，也恰好只在两人都供述时成立。

**范围**　两人一起改口仍能改善处境。若事先作的承诺本身能给出理由，只算刑期就漏掉这项理由。

### fuse

[〈决定怎样决定〉页 230–232，参页 230 注 30](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=237>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L121) · [Lean 第 387 行](../arguments/Velleman.lean#L387)

> giving them reason to do it

给日后的自己一条这样做的理由

今天的决定要使明天的我仍能自主地去做，就得引出明天的我自己愿作的选择。维勒曼主张，决定本身必须能给出一条理由，经由这条理由影响后来的选择。

~~~lean
∀ {D R : Type} (controls free voluntary : D → Prop) (provides actsFor : D → R → Prop) (d : D), (∀ x, controls x → free x → voluntary x) → (∀ x, voluntary x → ∃ r, provides x r ∧ actsFor x r) → ((controls d ∧ free d → ∃ r, provides d r ∧ actsFor d r) ∧ ((¬ ∃ r, provides d r) → ¬ (controls d ∧ free d)))
~~~

**回译**　若今天的决定既能支配明天的行动，又保有明天的自主，就必能经由明天自愿的选择生效。再依维勒曼的主张，凡这样生效的决定，都给明天的选择提供了一条起作用的理由。于是两种自主并存须有这样的理由。若原决定给不出任何理由，两者就不能兼得。

**范围**　把前后两层「只有这样才」作为维勒曼提出的必要条件。指出同一条理由由原决定给出，又进入后来的选择。第 230 页注 30 特意留下理由有分量却未必足够的可能。

### mirror

[〈决定怎样决定〉附录页 234–236，参页 236 注 35](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=241>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L123) · [Lean 第 404 行](../arguments/Velleman.lean#L404)

> or action will never get started

否则行动就永远开始不了

阿方斯若等加斯东先做，加斯东就不能也等他先做。双方换成查对方是否已作出相应承诺，就有可能在行动以前查明。注 35 说，这时还要判明两份承诺各自的内容。

~~~lean
∀ (a g : Prop) (t u : Nat), (a → g ∧ u < t) → (g → a ∧ t < u) → ¬ a ∧ ¬ g
~~~

**回译**　若阿方斯只有在加斯东已经先动手的情形才动手，加斯东也只有在阿方斯已经先动手的情形才动手，则两人谁都动不了手。

**范围**　t、u 是两人各自开始行动的时刻，只有在相应行动确实发生时才据以比较。所推的是第 234 页两人都等对方先动手的后果。第 236 页辨认同样的承诺还要比较已定的内容与可能未定之处。

## 自我形象、跨时的第一人称和行动中的我

### fission

[《从自我到自我》第八章〈从自我到自我〉页 251](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=268>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L143) · [Lean 第 104 行](../arguments/Velleman.lean#L104)

> two different perspectives tomorrow

明日两个不同的视角

今日的预期可能影响明日两位继承者，也可能同时为两人记住。

~~~lean
∀ {P : Type} (follows remembers : P → Prop) (a b : P), a ≠ b → follows a → follows b → remembers a → remembers b → ¬ (∃ z, Alone follows z) ∧ ¬ (∃ z, Alone remembers z) ∧ ¬ (∃ z, Alone (fun x => follows x ∧ remembers x) z)
~~~

**回译**　若两个不同视角都接续今日的预期，也都记得这番预期，无论以接续为条件、以记得为条件，还是同时要求接续和记得，都选不出唯一的视角。

**范围**　取两人日后都记得的可能情形。唯一性只关乎这一幅想象中的图景，今日的我仍可分别想象两人明日所见。

## 羞耻、爱与敬重

### partnership

[同书第四章〈作为道德情感的爱〉页 135](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=152>) · [正文第 175 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L175) · [Lean 第 127 行](../arguments/Velleman.lean#L127)

> What about us?

我们之间呢？

在威廉斯举的例子中，其他遇险者同样值得活下来。维勒曼从夫妻间的承诺和依赖找出妻子可以诉诸的优先施救理由。

~~~lean
∀ {P : Type} (commit rely : P → P → Prop) (worthier : P → P → Prop) (ground : P → P → P → Prop) (h w s : P), ¬ worthier w s → (commit h w ∧ commit w h) → (rely h w ∧ rely w h) → (∀ x, commit h x → commit x h → rely h x → rely x h → ground h x s) → ¬ worthier w s ∧ ground h w s
~~~

**回译**　妻子并不比另一位遇险者更值得活下来。若彼此的承诺和依赖足以给出优先救助伴侣的理由，那么夫妻间既有这些承诺与依赖，丈夫也就有这段关系给他的理由先救妻子。

**范围**　按第 135 页，关系本身提供优先施救的理由。谁更值得活下来和丈夫因何先救谁分别记下。这一理由的分量及丈夫对妻子的依恋另论。

## 良心的声音与自我理想

### exemplar

[同书第六章〈理性的超我〉页 191](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=208>) · [正文第 181 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L181) · [Lean 第 117 行](../arguments/Velleman.lean#L117)

> reevaluating the instances from which he first learned them

重新评价当初借以学到这些概念的范例

维勒曼读弗洛伊德时追问，若高尚的标准就是理想化的父亲形象，孩子怎样会发现别的大人更高尚。他从孩子能重新评价原来的榜样，说到独立运用评价概念的本领。

~~~lean
∀ {P : Type} (surpasses : P → P → Prop) (parent other : P) (imageIsStandard independent : Prop), (imageIsStandard → ∀ x, ¬ surpasses x parent) → (∀ x, surpasses x parent → independent) → surpasses other parent → ¬ imageIsStandard ∧ independent
~~~

**回译**　若标准就是父母在心中的形象，便不会发现有人比他们更符合这一标准。孩子既能发现另有成人更符合标准，就不能把所用的标准等同于那幅形象。若这样的重新评价有赖于独立判断，孩子就已有这份能力。

**范围**　只比较书中所举的一项品质。发现另有人更高尚是这一推论所据的事实。重新评价原先的范例须有独立判断，是维勒曼接着提出的解释。

## 内疚中的失信之忧和幸存者的经验

### thirdParty

[〈别担心，感到内疚吧〉页 211，参页 210、212](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=228>) · [正文第 195 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L195) · [Lean 第 591 行](../arguments/Velleman.lean#L591)

> third parties can feel resentment on behalf of the deceased

旁人可以替死者抱不平

维勒曼讨论只因活下来便有的内疚。死者本人虽不能再怨幸存者，别人仍可能替死者抱不平。内疚还关涉这份不平是否有理。

~~~lean
∀ {P : Type} (alive canResent grounds : P → Prop) (dead survivor : P) (anxietyRational : Prop), ¬ alive dead → (∀ x, canResent x → alive x) → (∃ x, x ≠ survivor ∧ canResent x) → (∀ x, canResent x → grounds x → anxietyRational) → ¬ canResent dead ∧ ∃ x, x ≠ dead ∧ x ≠ survivor ∧ canResent x ∧ (grounds x → anxietyRational)
~~~

**回译**　若死者已无法作出反应，有旁人可能替他抱不平，那么能够作这种反应的就另有其人。若这位旁人有理由这样反应，而这样的根据能使幸存者的担心成为合理，则幸存者有理由担心自己招致这样的怨恨。

**范围**　canResent 记可能替死者抱不平，grounds 另记有无根据。只在理由成立的条件下说幸存者的焦虑有根据。第 211 页把对方的好运看成不应得，列作嫉妒转为怨恨所需的判断。

## 实践身份与理想怎样影响眼下的选择

### stepOut

[《从自我到自我》〈意愿法则〉页 413–414](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=430>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L203) · [Lean 第 513 行](../arguments/Velleman.lean#L513)

> step out of his bind

摆脱眼下的困境

黑帮成员放下枪，一走了之。他暂且把自己仅仅看作理性的人，搁置帮会的承诺，借以考虑是否彻底放弃黑帮成员的身份。

~~~lean
∀ {R : Type} (current base : R → Prop) (supports : (R → Prop) → Prop), (∀ r, base r → current r) → supports base → ¬supports current → (∃ r, heldBack current base r) ∧ supports (fun r => current r ∧ ¬heldBack current base r)
~~~

**回译**　作为理性的人所有的理由也在当下的理由之内。若只凭这些理由权衡，足以支持退出，而原有的理由合在一起却不支持，那么暂且搁置的理由中至少有一条确是自己现在所有的。把这些理由一并搁置后，余下的理由支持退出。

**范围**　把第 414 页所说的暂时搁置解释成只留下出自基本身份的理由。哪一方得到支持取自第 413 页的两项判断，不能单凭理由的数目算出。

### pulled

[〈理想的激励〉页 427，参页 425–426](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=444>) · [正文第 209 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L209) · [Lean 第 535 行](../arguments/Velleman.lean#L535)

> without either restraint or interruption

既未受到约束，也没有被打断

对练时，攻击在自己正在演出的故事里，对同伴的敬重仍能在一旁约束举止。维勒曼讲到两种约束办法，或在暗中收住，或重新进入注意而打断对练。

~~~lean
∀ (supervises restrains noticed interrupts : Prop), (supervises → restrains ∨ (noticed ∧ interrupts)) → (supervises → ¬ interrupts → restrains) ∧ (supervises → ¬ restrains → noticed ∧ interrupts) ∧ (¬ restrains → ¬ interrupts → ¬ supervises)
~~~

**回译**　若敬重起监督作用时，或能使人收住，或会重回心头并打断对练，那么对练没有中断而监督仍起作用时，出拳便有所收敛。若已经收不住而监督仍起作用，敬重就得重回心头并打断对练。两样都没发生，便是监督失灵。

**范围**　取第 427 页所举的两种监督办法，合在一起当作这段对练中监督奏效的必要条件。两种办法各在什么场合出现，要看当时的动机和对自己所做的事的理解。

## 三位评论者与维勒曼的答复

### search

[菲尔·克拉克〈不可逃避性与行动者的分析〉页 14，参页 8–10](<https://abstracta.journals.hhu.de/article/download/219/236#page=12>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L229) · [Lean 第 448 行](../arguments/Velleman.lean#L448)

> It does not follow, though, that there is any motive that they share.

不过，由此并不能推出有一个他们共有的动机。

克拉克所说的局部要求是每找一件东西都有找到它的动机。第 14 页提醒，有这种属性同大家都有某一个动机，量词次序不同。

~~~lean
∀ {P X M : Type} (seek : P → X → Prop) (locate : X → M), (∀ has, LocalSearch seek locate has → SharedMotive seek has) ↔ ∃ m, ∀ p x, seek p x → ∃ y, seek p y ∧ locate y = m
~~~

**回译**　若仅靠局部要求就能保证所有寻找者都有某一个动机，恰须有一个动机，每位寻找者所找的东西中至少有一件对应这个动机。反过来，若有这样的动机，局部要求就保证每位寻找者都有它。

**范围**　用 seek 记谁找什么，用 locate 记找到该物的动机。要检验能否单凭局部要求推出共有动机，须让结论对每一种满足要求的动机归属都成立。证明中包括只具有寻物所需动机的最小情形。这里没有假定不同物件必有不同动机。

### considered

[〈答《我们怎样相处》的批评者〉页 33–34，答克拉克](<https://abstracta.journals.hhu.de/article/download/222/239#page=4>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L235) · [Lean 第 465 行](../arguments/Velleman.lean#L465)

> as soon as the question arises whether to do a

才一考虑要不要做 a

答克拉克时，维勒曼说，考虑要不要做某事时就已有一个目的，只有做得说得通才做。放弃说不通的选项也合乎这个目的。

~~~lean
∀ {A : Type} (weigh aimAt act sense : A → Prop), (∀ a, weigh a → aimAt a) → (∀ a, aimAt a → act a → sense a) → (∃ a, weigh a ∧ ¬ sense a) → (∃ b, weigh b ∧ act b) → ∃ a b, a ≠ b ∧ (weigh a ∧ aimAt a ∧ ¬ sense a ∧ ¬ act a) ∧ (weigh b ∧ aimAt b ∧ act b ∧ sense b)
~~~

**回译**　若审议中的各项做法都受这一目的约束，行动者也依此而行，且有一项说不通、另有一项实际选来做，那么可以指出两项不同的做法。前一项已受目的约束而未做，后一项已受目的约束，做了而且做得说得通。

**范围**　四项分别记考虑、已有相应目的、实际做了、做得说得通。已照目的行事另作前提。这里说明这个目的能在选择以前约束被放弃的做法。把各项约束解释成同一求知驱力的运用，是维勒曼在第 34 页另给的理由。

### brave

[〈答批评者〉页 36，答沙皮罗](<https://abstracta.journals.hhu.de/article/download/222/239#page=6>) · [正文第 239 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L239) · [Lean 第 482 行](../arguments/Velleman.lean#L482)

> relying on them to catch up

指望事实随后赶上来

维勒曼重引《我们怎样相处》第 92 页。先相信自己勇敢，或许能鼓起勇气。他说的失败是照旧指望设想会应验，却没察觉这回已经做不到。

~~~lean
∀ {T : Type} (rely enact acquireThrough notice : T → Prop) (past now : T), rely past → MadeGood enact acquireThrough past → rely now → ¬ enact now → ¬ notice now → past ≠ now ∧ (∃ t, rely t ∧ MadeGood enact acquireThrough t) ∧ (rely now ∧ ¬ MadeGood enact acquireThrough now ∧ ¬ notice now)
~~~

**回译**　若一向有过凭着自我设想去做并由此养成相应性情的经验，这回仍指望如此，却没能照着做，又没发觉自己做不到，那么这回有别于往日的成功。这回虽仍有所期待，却既没能通过实行而使设想应验，也没觉察到这项落空。

**范围**　应验限于按所设想的性情行事并由此使性情相合。未能实行与未察觉分列。维勒曼说的是可能出现的意志软弱，沙皮罗所说预见自己会软弱，还涉及对自己行为的预测。

### disgust

[〈答批评者〉页 38，答达姆斯](<https://abstracta.journals.hhu.de/article/download/222/239#page=8>) · [正文第 247 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L247) · [Lean 第 497 行](../arguments/Velleman.lean#L497)

> the dampening effect on laughter

对发笑的抑制作用

达姆斯区分反应是否合宜与兼顾诸种价值以后怎样反应更说得通。维勒曼则先扣除有规律地左右多种反应的外来干扰，再看笑话本身。

~~~lean
∀ {F : Type} (regular intrinsic : F → Prop) (meal joke : F) (makesSense : (F → Prop) → Prop) (funny : Prop), regular meal → ¬ intrinsic meal → intrinsic joke → (funny → makesSense (Retained regular intrinsic)) → (Retained regular intrinsic joke → ¬ makesSense (Retained regular intrinsic)) → ¬ Retained regular intrinsic meal ∧ Retained regular intrinsic joke ∧ ¬ funny
~~~

**回译**　只扣去有规律地影响多种反应且不属于笑话本身的因素。若饭菜引起的反感合乎这两项，另一份反感出自笑话本身，前者便可扣去，后者仍须计入。就所举笑话而言，若计入后者便使发笑说不通，而笑话本身好笑要求扣除干扰后发笑仍说得通，那么这则笑话本身便不好笑。

**范围**　维勒曼认为，在所举的例子里，计入对笑话本身的反感，发笑就说不通了。这里用这项判断作前提。达姆斯第 28 页另有一个考虑。冒犯性可能让人宁可不笑，笑话仍值得笑。

## 夏尔巴人的纠纷与行动者怎样说明自己的行为

### distinction

[《道德相对主义的基础》增订版第三章页 36](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=49>) · [正文第 289 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L289) · [Lean 第 206 行](../arguments/Velleman.lean#L206)

> self-referential role

把担当本角色的承诺也写入的角色

第 36 页把承诺如何引出举止写进角色。照服务员的样子行动，还得看行动是否至少部分出于担任这个角色的承诺。

~~~lean
∀ {A R : Type} (perform commit genuine : A → R → Prop) (movedBy : A → R → R → Prop) (a : A) (r : R), (∀ x s, genuine x s → OutOf perform movedBy x s) → (∀ x s t, movedBy x s t → commit x t) → (genuine a r → commit a r ∧ movedBy a r r) ∧ (perform a r ∧ ¬ movedBy a r r → ¬ genuine a r)
~~~

**回译**　若真正履行角色要求照角色的规定行事，并且至少部分出于担任同一角色的承诺，所据的承诺又确已作出，那么真正履行者既承担这角色，也因此而行动。即使举止已经相合，倘若举止全然不出于这份承诺，仍未达到这个要求。

**范围**　OutOf 明记举止部分出于哪项承诺，不能由承诺与举止恰好并存推得。取作者为角色所加的一项必要条件。萨特笔下的服务员与实际是否受雇还要分开。

## 传闻式说法中的消息与来源

### hearsay

[《道德相对主义的基础》第四章页 62](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=75>) · [正文第 325 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L325) · [Lean 第 224 行](../arguments/Velleman.lean#L224)

> reportative evidential

标明传闻来源的语法形式

维勒曼比较英语的「听说」、表示可能的「也许」同克丘亚语的转述后缀 -si。说话人用了后缀，还可以接着说「我知道他没去打猎」。

~~~lean
∀ {W : Type} (hunt report mayHunt knowsNot present : W → Prop), (∀ w, knowsNot w → ¬hunt w) → (∀ w, knowsNot w → ¬mayHunt w) → (∃ w, present w ∧ knowsNot w) → Denies (fun w => hunt w ∧ report w) (fun w => ¬report w) ∧ ¬ (∀ w, present w → hunt w) ∧ ¬ (∀ w, present w → mayHunt w)
~~~

**回译**　若断言中也含有报告已经发生这项内容，否认有过报告便同断言冲突。若同已知情形相容才可说「也许」，知道他没去打猎便排除了「他也许在打猎」。凡能同这份知识一起成立的转述，既不能一概算作对打猎的断言，也不能一概算作对其可能性的断言。

**范围**　取能转述而又知道事情不实的场合为前提。第一项只检查断言内容的冲突。哪种应答在实际谈话里接得上，依据维勒曼转述的语例。

### reported

[交叉复查，Martina Faller〈转述的言语行为承诺〉2019 年作者稿例 2、19 和 §7](<https://pure.manchester.ac.uk/ws/portalfiles/portal/82760228/Faller_Reportatives_and_Commitments_final.pdf#page=12>) · [正文第 327 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L327) · [Lean 第 282 行](../arguments/Velleman.lean#L282)

> direct denials

对当前话题直接说不

法勒例 19 表明别人可以否认那人到了哪里，直接否认有人这样报告过却接不上话。她在第七节把第三方对消息的承诺同转述者的从属承诺分开。

~~~lean
∀ {P : Type} (principal animator : P) (committed : P → Prop) (introduces : P → P → Prop) (dissent dependent : P → Prop), principal ≠ animator → committed principal → introduces animator principal → (∀ p a, p ≠ a → committed p → introduces a p → ¬ dissent a → dependent a) → committed principal ∧ (¬ dissent animator → dependent animator) ∧ (¬ dependent animator → dissent animator)
~~~

**回译**　第三方为消息担保，转述者把这份承诺带进谈话。依照法勒所说的协作原则，若转述者没有立即表示异议，就负有从属承诺。反过来，若他没有这项从属承诺，便须已立即表示异议。

**范围**　只取法勒所说的库斯科克丘亚语转述，固定第三方与转述者不同。反推用经典反证。立即提出异议之后的承诺情况没有由反向条件预定。

## 各地道德涉及的共同题材

### exchange

[《道德相对主义的基础》第五章页 97](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=110>) · [正文第 373 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L373) · [Lean 第 236 行](../arguments/Velleman.lean#L236)

> mutual interpretability

彼此能理解

第五章说，相互理解是共同生活所需的条件。各地生活方式都要帮助人们理解彼此的行动与反应。

~~~lean
∀ {C G : Type} (aims : C → G → Prop) (needs : G → G → Prop) (better ahead : C → C → G → Prop) (social shared : G) (a b : C), (∀ c, aims c social) → needs social shared → (∀ c x y, aims c x → needs x y → aims c y) → (∀ x, (∀ c, aims c x) → better a b x → ahead a b x) → (∀ c, aims c shared) ∧ (better a b shared → ahead a b shared)
~~~

**回译**　若共同生活有赖于彼此能理解，而各地生活方式都以维持共同生活为目的，也以达成此目的所需的条件为所求，那么彼此能理解是它们共有的目的。若按促进这个共同目的的程度比较，其中做得更好的在这方面就更先进。

**范围**　把共同生活的必要条件纳入共同目的，依据第 97 页的功能解释。比较仅限促进相互理解这一点。第 98 页另说这项差别对当地理由的影响。

### meeting

[同书第五章页 98–99](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=112>) · [正文第 373 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L373) · [Lean 第 253 行](../arguments/Velleman.lean#L253)

> path-dependent

要看从哪里出发，经过哪些改变

维勒曼说，即便是改变自己生活方式的理由，也须在当地已有的生活中找得到。若双方有理由向同一处改变，改变须在两处各自说得通。

~~~lean
∀ {C W R : Type} (localTo : C → R → Prop) (explains : R → C → W → Prop) (reason : C → W → Prop) (a b : C), (∀ c w, reason c w → LocalGround localTo explains c w) → ((∃ w, reason a w ∧ reason b w) → ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w) ∧ ((¬ ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w) → ¬ ∃ w, reason a w ∧ reason b w)
~~~

**回译**　若一地有理由改行某种生活方式，需要有当地人依据现有处境能理解这一改变的理由，那么两地都有理由走向同一处，须两地都能各自找到相应根据。若没有一处去向满足这个条件，便没有双方都有理由采取的共同去向。

**范围**　一地的根据可以不同于另一地。去向不一定相同，也还可能相同。最后一项是条件推演，作者没有断言两地一定找不到共同的去向。

## 客观自我意识、相伴与独处

### alongside

[同书第六章页 111，转述温尼科特](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=124>) · [正文第 393 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L393) · [Lean 第 270 行](../arguments/Velleman.lean#L270)

> alone in the presence

有人在场时独处

孩子躺在楼上，意识到楼下的父母也正意识到自己躺在楼上。维勒曼说，这一来孩子就能意识到那里有他，可以陪伴他自己。

~~~lean
∀ {P : Type} (aware : P → Prop → Prop) (present : P → Prop) (canKeepCompany : P → P → Prop) (child parents : P), aware child (aware parents (present child)) → (aware child (aware parents (present child)) → aware child (present child)) → (aware child (present child) → canKeepCompany child child) → aware child (present child) ∧ canKeepCompany child child
~~~

**回译**　若孩子意识到父母正意识到他在场，这份察觉能使他注意到自己在场，而能这样意识到自己又让他学会陪伴自己，那么他既意识到自己在那里，也能够自己陪伴自己。

**范围**　aware 的第二项是所察觉的事。由嵌套的察觉到意识到自己在场，再到能独处，是作者给的两步发展解释。经验证据不在这里检验。

## 偏好的形式合理性与人的需要

### pump

[〈理性行动的故事〉页 132–135、138](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=139>) · [正文第 423 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L423) · [Lean 第 577 行](../arguments/Velleman.lean#L577)

> can be turned into a “money pump”

可以让他在循环交易中一再掏钱

由 H 换到 G，再换到 F，最后换回 H，三回各添一笔钱。第 134 页注 15 指出，当事人起初舍 G 留 H，末了舍 F 得 H。

~~~lean
∀ (w a b c x y z : Nat) (first second third : Prize × Prize), 0 < x → 0 < y → 0 < z → Trade w x a .g .h first → Trade a y b .f .g second → Trade b z c .h .f third → c + x + y + z = w ∧ c < w ∧ third ≠ forgoing .h .g ∧ (∀ d t fourth, 0 < t → Trade c t d .g .h fourth → fourth = first ∧ d + y + z + t = a ∧ d < a)
~~~

**回译**　只要三回都肯付钱成交，末了就比起初少了三笔费用。手中虽又有 H，若所得物还要连同放弃的东西一起记，终点和起点便有别。若再舍 H 换回 G 并付费，才重回第一次成交后舍 H 得 G 的处境，手里的钱却比那时少了。

**范围**　只把本次放弃的那一件记入所得，四次出价分别计费。第 134 页正文还容许把历次选择逐层记下。注 16 转述布鲁姆对再度出价的异议。

### odds

[〈理性行动的故事〉页 126 注 3，参次页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=133>) · [正文第 431 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L431) · [Lean 第 324 行](../arguments/Velleman.lean#L324)

> his probability for p and that for not-p

他给 p 和非 p 各自的概率

以确定所得为准，多得的效用记为 g，少得的记为 d。胜负的权重分别记为 w、l。正文说的是两种概率之比。

~~~lean
∀ g d w l : Nat, 0 < d → 0 < l → (w*g = l*d ↔ w*(g+d) = (w+l)*d) ∧ (w*g = l*d → w*g < (w+l)*d)
~~~

**回译**　假定损失和负方权重都大于零。加权收益同加权损失相等，等价于胜方权重乘以损益之和等于总权重乘损失。此时胜方权重若只乘收益，结果严格偏小。

**范围**　核对的是赔率 d/g 同胜率 d/(g+d) 的换算。第 126 页注 3 的两项效用差须按正文先各自求差。

### tickets

[〈理性行动的故事〉页 127，连续性一段](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=134>) · [正文第 431 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L431) · [Lean 第 342 行](../arguments/Velleman.lean#L342)

> whose probability is the inverse of this proportion

其概率是这一比值的倒数

若稳得乙与赢得甲、输得丙的赌局在当事人看来一样好，按期望效用计算，赌局的加权均值应当等于乙的效用。

~~~lean
∀ a b c w l : Nat, c < b → b < a → 0 < l → (w*a + l*c = (w+l)*b ↔ w*(a-b) = l*(b-c)) ∧ (w*a + l*c = (w+l)*b → w*(a-b) < (w+l)*(b-c))
~~~

**回译**　甲、乙、丙的效用依次递减，负方权重为正。赌局均值等于乙，当且仅当胜方权重乘赢时多得的效用等于负方权重乘输时少得的效用。若把后一项的负方权重换成总权重，等式右边就过大。

**范围**　沿用 odds 的整数权重，在同一刻度上求两项效用差。第 127 页从效用差的比例说到概率时，要把赔率换成胜率。

### sufficient

[〈理性行动的故事〉页 148–149](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=155>) · [正文第 433 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L433) · [Lean 第 416 行](../arguments/Velleman.lean#L416)

> prefer one million dollars to any gamble

宁取一百万美元，也不肯拿它去赌

当事人宁取两百万也不取一百万。若改在稳得一百万与可能得两百万也可能一无所得之间选择，他总选稳当的。

~~~lean
∀ (preferSure : Nat → Prop), (∀ w, 0 < w → preferSure w) → ¬ ∃ gain loss : Nat, 0 < gain ∧ ∀ w, 0 < w → (preferSure w ↔ w*gain < loss)
~~~

**回译**　取一张负签、若干胜签，数目记作 w。若每次都严格偏好确定款，就没有一对有限的整数效用差，既使赢时的增益为正，又能把每次偏好表示成输时的损失大于 w 倍的增益。

**范围**　只取一张负签的赌局已足以给出困难。整数刻度也能用于可通分的有理数效用差。书中的够用标准用来解释这种偏好。

### sameToss

[〈理性行动的故事〉页 149 注 33](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=156>) · [正文第 437 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L437) · [Lean 第 431 行](../arguments/Velleman.lean#L431)

> if the same toss comes up tails

若同一次掷币掷出反面

两次选择都可以稳得一百万，或者改拿一张赌票。两张赌票押同一次掷币，一张押正面，一张押反面，各自猜对得二百五十万。

~~~lean
(∀ s, (∃ r, coupon s r = 0) ∧ (∃ r, coupon s r = 5)) ∧ (∀ r, coupon true r + coupon false r = 5 ∧ 2 < coupon true r + coupon false r)
~~~

**回译**　以五十万美元为一份。单拿任何一张赌票，都可能一无所得，也可能得五份。两张同拿，合计必得五份，稳稳超过单次可得的两份。

**范围**　只核对同一次掷币怎样使合拿两票变成稳得。第 149 页原注以一百万为比较项。个人怎样评价机会和确定款，还要读正文。

## 《无价》论患者的选择、尊严和福祉

### invitation

[《无价》第二章〈反对死亡权〉页 10–11](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=17>) · [正文第 457 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L457) · [Lean 第 142 行](../arguments/Velleman.lean#L142)

> being absent from my table by default

无须作决定就不来赴宴

收到邀请以后，宁可出席也不愿谢绝，同时仍巴不得当初没有收到请柬。第 11 页说明，即便挑了现在最好的结果，也不能补回受邀时已失去的那一种缺席。

~~~lean
∀ (pref : Dinner → Dinner → Prop), (∀ x y z, pref x y → pref y z → pref x z) → pref .absent .attend → pref .attend .decline → after .attend ∧ after .decline ∧ ¬ after .absent ∧ (∀ d, after d → d ≠ .attend → pref .attend d) ∧ (∀ d, after d → pref .absent d)
~~~

**回译**　若原本不受邀而缺席优于出席，出席又优于谢绝，且这几项偏好可以传递，那么受邀后可以选出席或谢绝，原本的缺席已经选不到。出席优于余下的另一项，原本的缺席却优于现在每一个可选的结果。

**范围**　只记三种结果之间的偏好次序。邀请使缺席也需要作决定。病人面对选择时，须另看提供选择对病人和亲友意味着什么。

**编者另设的条件检验**　把受邀后可以不到场，读成仍保有未获邀请而缺席这一选项。

~~~lean
∀ (pref : Dinner → Dinner → Prop), (∀ x y z, pref x y → pref y z → pref x z) → pref .absent .attend → pref .attend .decline → after .attend ∧ after .decline ∧ after .absent ∧ (∀ d, after d → d ≠ .attend → pref .attend d) ∧ (∀ d, after d → pref .absent d)
~~~

[反例与反证](../arguments/Velleman.lean#L621)　若未获邀请而缺席优于赴宴，赴宴优于谢绝，这两项偏好可以相容。但受邀后只能赴宴或谢绝，二者都已经收到了邀请。

## 一生过得怎样，各个时刻过得怎样

### ascent

[同书第七章〈福祉与时间〉页 144](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=151>) · [正文第 481 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L481) · [Lean 第 161 行](../arguments/Velleman.lean#L161)

> begins in the depths but takes an upward trend

起初处境很糟，后来渐入佳境

维勒曼让两段人生各时期的福祉相加一样多，一段渐入佳境，一段日趋困顿。他要求为可能有别的整体评价留出余地。

~~~lean
∀ {V : Type} (assess : Nat → Nat → V) (low high : Nat), low < high → assess low high ≠ assess high low → (low,high) ≠ (high,low) ∧ low + high = high + low ∧ ¬ ∃ rate : Nat → V, ∀ x y, assess x y = rate (x + y)
~~~

**回译**　一段人生先苦后甜，另一段先甜后苦。两段各期加总相同。若对两段人生的总评有别，那么这项评价就无法单由各期之和给出。

**范围**　只将书中逐期对应的想象简写成早晚两期，低处和高处各取一次。对两段人生作不同总评是作者容许的一种判断。这里取可加的自然数记录各期，整体评价另用任意类型记。

### careers

[同书第七章页 150 及注 19](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=157>) · [正文第 485 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L485) · [Lean 第 174 行](../arguments/Velleman.lean#L174)

> his years of toil were capped by electoral victory

多年的辛劳以竞选胜利告终

多年奔走终于当选，往日的奔走显得值得。若因彩票中奖而退休，先前的奔走对这份意外之财便无所贡献。维勒曼说，后一件好事与前事的关系也能影响对一生的评价。

~~~lean
∀ {L T W V : Type} (profile : L → T → W) (worth : L → V) (election lottery : L), (∀ t, profile election t = profile lottery t) → worth election ≠ worth lottery → ¬ ∃ rate : (T → W) → V, ∀ l, worth l = rate (profile l)
~~~

**回译**　若当选与中奖这两段人生逐时的福祉相同，整体评价却有别，那么即便保留各个时刻的次序，单靠每个时刻过得怎样也不能给出这两次评价。

**范围**　依第 150 页和注 19，保留每一时刻的记录。两生各时都相当、总评有别，取作检验该段可能性主张的条件。先前努力怎样因当选而值得，是作者为这种判断给出的解释。

## 出生、回顾与前人留下的生活条件

### beforeBirth

[同书第六章第一部页 97，参页 96、98 和页 79 注 1](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=104>) · [正文第 499 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L499) · [Lean 第 189 行](../arguments/Velleman.lean#L189)

> prenatal selves who might have looked forward to alternative futures

出生以前就能展望不同前程的自我

第 96 页说，小偷使从前的我失去一条原本可能享有的前程。到了第 97 页，维勒曼把这个要求用到出生前的行为上。

~~~lean
∀ {S P : Type} (person : S → P) (thenSelf : S → Prop) (foresees deprived : S → S → Prop) (a b : S) (resentmentGrounded : Prop), person a = person b → (∀ z, ¬ thenSelf z) → (resentmentGrounded → LostFuture thenSelf foresees deprived a b) → person a = person b ∧ ¬ LostFuture thenSelf foresees deprived a b ∧ ¬ resentmentGrounded
~~~

**回译**　若因过去的行为而有理由怨恨，须有一个当时的自我，能够展望实际与另一个可能的将来，又被剥夺后一种前程。若有关行为发生在出生以前，当时还没有这样的过去自我，即便两种历史中出生的人数上同一，也找不到这样一份损失，因而无从据此怨恨。

**范围**　把第 97 页所说的剥夺作为这类怨恨的必要条件。证明保留跨历史的数上同一。第 98 页进一步把出生时的条件视作衡量得失的起点，另须接受他的损害观。

### retrospect

[《无价》〈前景中的人〉第三部分页 122–124](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=130>) · [正文第 505 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L505) · [Lean 第 549 行](../arguments/Velleman.lean#L549)

> the child she had when she was fourteen

她十四岁时生下的孩子

回顾时，母亲后悔十四岁便有了孩子，又庆幸有这个她亲手抱过的孩子。选择生育时，她还未同孩子相识。

~~~lean
∀ {D P : Type} (child : D → P) (regret glad : D → Prop) (a b : D) (metThen reasonFromMeeting : Prop), child a = child b → regret a → glad b → ¬ regret b → (reasonFromMeeting → metThen) → ¬ metThen → (child a = child b ∧ a ≠ b ∧ regret a ∧ glad b) ∧ ¬ reasonFromMeeting
~~~

**回译**　若两种呈现指向同一孩子，母亲后悔在十四岁生下孩子，却庆幸有相识中的孩子，又不后悔有他，那么后悔与庆幸分别落在不同的呈现上。若以相识为根据的理由须先有相识，生育前这份根据还不能用来作决定。

**范围**　记下母亲实际说的庆幸。对同一个孩子既庆幸又不后悔是本例的两项判断。只就相识所生的理由说明时间限制，当时就生育是否合宜另论。

### extension

[《无价》页 125，比较继续一段人生与开始一段人生](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=132>) · [正文第 509 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L509) · [Lean 第 560 行](../arguments/Velleman.lean#L560)

> whether a life is worth continuing

一生值不值得继续

工作已经开了头。维勒曼比较把工作做完的一生和没来得及做完的一生。若从未出生，这项工作连开头也没有。

~~~lean
∀ {H : Type} (started improves reason : H → Prop) (life unborn : H), started life → improves life → ¬ started unborn → (∀ h, started h → improves h → reason h) → (∀ h, reason h → started h) → reason life ∧ ¬ reason unborn
~~~

**回译**　若把工作做完能令一生作为整体更好，因而给开了头的人一条继续活下去的理由，那么在工作已经开头的情形中有这条理由。若这条理由以开头为条件，未曾出生也就无从开头，在未曾出生的情形中便没有这条理由。

**范围**　只取第 125 页所说完成工作的价值可能以开头为条件的一例。比较的是同一人长短不同的两种人生。判断一生是否值得开始，不能直接沿用已经着手的事实。
