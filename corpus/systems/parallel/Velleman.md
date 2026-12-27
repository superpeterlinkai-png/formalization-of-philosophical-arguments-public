# 维勒曼　逐项对读与反例

[回到本章](../Velleman.md) · [总目](../README.md) · [定义与证明](../arguments/Velleman.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 动机怎样起作用，行动者怎样参与

### reinforcement

[《实践理性的可能性》第二版，〈一个人行动时发生了什么〉页 123](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=130>) · [正文第 21 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L21) · [Lean 第 5 行](../arguments/Velleman.lean#L5)

> the agent makes the weaker motive prevail

行动者使较弱的动机获胜

在行动者审查的几项动机中，看来给出最强理由的那一项，原本的推动力可能最弱。依理由行事的愿望会给它增力。

~~~lean
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r ≤ k
~~~

**回译**　若把各项力量用自然数相加，原先较弱的一方要严格反超，所获增力至少要比原来的差额多一。达到这个数就够。

**范围**　数值相加是这里加的条件。维勒曼从审查、选择和支持的作用来辨认行动者的参与，未给动机的力量定单位。

**编者另设的条件检验**　把刚好达到最小增援量也算成未反超。

~~~lean
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r < k
~~~

[反例与反证](../arguments/Velleman.lean#L593)　按定义最小量本身已足以反超。把它代回严格不等式，就要求一个数严格小于自己。

## 实践知识与行动的理由

### aim

[《实践理性的可能性》第二版新导言页 4，参页 5](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=11>) · [正文第 29 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L29) · [Lean 第 20 行](../arguments/Velleman.lean#L20)

> doesn’t represent it as an end in view

没有把理解设想成眼前要实现的目标

维勒曼改称求理解的欲望为驱力。困惑解除时，产生于不理解的不安便平息了。

~~~lean
∀ {S : Type} (d : S → Bool) (imagineGoal : S → Prop), (∀ s, ¬imagineGoal s) → (∃ s t, d s ≠ d t) → (∃ act, Directed d act ∧ ¬∃ s, imagineGoal s) ∧ ∀ act, Directed d act → ¬∃ k, ∀ s, act s = k
~~~

**回译**　假定从未把理解本身设想为目标，而且至少有两次对动作的描述不同。让举动逐一符合描述，便得到了一个举动随场合而变的例子。凡是逐一符合这些描述的举动，都不会固定不变。

**范围**　从两栏吻合，分不出是动作照着想法走，还是想法跟着动作走。驱力怎样引导行动还要另作解释。

### diversion

[同书第十章〈信念的目的〉页 249](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=256>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L43) · [Lean 第 32 行](../arguments/Velleman.lean#L32)

> a biased belief is diverted from the truth

偏见使信念偏离真相

信念即使暂时听不进证据，也可能是求真的倾向受阻。幻想自己备受欢迎，原就可以全然不理会证据。

~~~lean
∃ f g : Bool → Bool → Bool, (∀ e, f true e = g true e) ∧ f true true = true ∧ Revises f ∧ ¬Revises g ∧ ¬∃ p : (Bool → Bool) → Prop, ∀ h, Revises h ↔ p (h true)
~~~

**回译**　有干扰时，两种反应处处一样，遇到反证也照旧坚持。去掉干扰，其中一种才显出无反证时维持、有反证时修正的倾向。仅凭受阻时的表现辨不出这种差别。

**范围**　假定所举的反证足以使人改正。维勒曼所说的以真为目标还涉及什么机制调节信念。

## 作决定时感到未来敞开

### nurse

[〈认识上的自由〉页 50、54–55，安斯康姆的医生和护士](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=57>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L51) · [Lean 第 312 行](../arguments/Velleman.lean#L312)

> the nurse stands ready to do whatever the doctor says

医生怎样说，护士就准备照办

医生对患者预告护士会送他去手术室。护士听作指示，医生换说另一个合理的地点，她也会照办。

~~~lean
∀ {D : Type} (go : D → D) (say : D → Prop) (s l : D), s ≠ l → (∀ x, go x = x) → (∀ x, say x ↔ x = s) → (go s = s ∧ go l = l) ∧ ¬say l ∧ ¬(∃ x, go x = s ∧ go x = l) ∧ ¬(∃ y, ∀ x, go x = y)
~~~

**回译**　医生实际只说手术室。按护士照办的条件，说手术室便去手术室，若改说化验室就会去化验室。同一预告不能同时说对两个不同的去向，去向又随预告内容而变。

**范围**　换掉预告所说的地点，是在问假若这样说会怎样。维勒曼仍容许固定全部先行原因后，医生实际只会说出其中一句。

### flight

[〈实践知识札记〉页 346–350](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=353>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L65) · [Lean 第 327 行](../arguments/Velleman.lean#L327)

> only by believing you will

只有相信自己会飞才行

彼得·潘说只有相信会飞才能飞。故事还让孩子们知道，只要相信便能飞。

~~~lean
(∃ f, OnlyIf f ∧ ¬IfBelieved f) ∧ ∀ g, OnlyIf g → IfBelieved g → g true = true ∧ g false = false
~~~

**回译**　单有“飞得起就一定信”，总也飞不起来仍合条件。再给“一信就能飞”，才同时得到相信便飞、不信便飞不起来的结果。

**范围**　这里只核对两句话各自说了什么。从自我应验到有根据的实践知识，仍须知道自己的相信会怎样促成事实。

## 叙述行动与共同作决定

### leaving

[《从自我到自我》第二版，〈作为叙述者的自我〉页 301](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=318>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L89) · [Lean 第 87 行](../arguments/Velleman.lean#L87)

> tip the balance of his antecedent motives

改变原先各项动机的力量对比

坐在办公室里说“我这就走”，有时能把催人动身的力量添到足够，也有说了照旧不动的时候。

~~~lean
∀ strength say cost : Nat, ((Goes strength say cost true ∧ ¬Goes strength say cost false) ↔ strength < cost ∧ cost ≤ strength + say) ∧ ((∀ t, Goes strength say cost t) ↔ cost ≤ strength) ∧ ((∀ t, ¬Goes strength say cost t) ↔ strength + say < cost)
~~~

**回译**　只有说了才走，恰在原有动力不足、加上发话的力量便足够时。说不说都走，恰在起初就已足够时。说不说都不走，恰在合力仍不足时。

**范围**　这里设动身所需的力量固定，发话只可能增力。书中讨论发话怎样改变动机，并未为动机设定数值。

### awards

[《实践理性的可能性》第八章〈怎样分享一个意向〉页 190](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=197>) · [正文第 93 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L93) · [Lean 第 46 行](../arguments/Velleman.lean#L46)

> aim to win a research fellowship

以取得研究奖助职位为目标

更新履历时可以同时争取研究奖助职位和访问教职。即使两项各有希望，申请人也知道同年无法兼得。

~~~lean
∀ {U : Type} (grant visit : U → Prop), (∃ u, grant u) → (∃ u, visit u) → (∀ u, grant u → ¬visit u) → (∀ g : Bool, ∃ u, if g then grant u else visit u) ∧ ¬∃ u, ∀ g : Bool, if g then grant u else visit u
~~~

**回译**　假定每一项都有可能得到，得到研究奖助职位就得不到访问教职。任挑一项，都有可能实现。若要一次实现两项，却找不到可行的情形。

**范围**　按布拉特曼的狭义用法，把获得两项都列入计划还受计划一致性的约束。是否有能力自己决定获得哪一项，也要另看。

### walks

[同书第八章页 208](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=215>) · [正文第 101 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L101) · [Lean 第 66 行](../arguments/Velleman.lean#L66)

> we jointly make up both minds simultaneously

两个人同时拿定主意，都是双方一起定的

“我也去”和“那我就去”都可能说完便走。后一段对话里，双方各自用对方立下的意向作自己出门的条件。

~~~lean
separate true true = conditional true true ∧ Mutual conditional ∧ ¬ Mutual separate ∧ ¬∃ p : Result → Prop, ∀ f, Mutual f ↔ p (f true true)
~~~

**回译**　两句话都说妥时，两种安排下两人都出门。撤去一方的话，另一方是否照走，才看出安排有别。只凭两人都出门，认不出双方的行动是否这样相依。

**范围**　维勒曼还要求双方表明正是这两句话合起来促成自己出门。这里只试相依的情形。

### reception

[同书第八章页 206](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=213>) · [正文第 101 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L101) · [Lean 第 79 行](../arguments/Velleman.lean#L79)

> I must recognize that you have issued it

我得认出你已经立下了这个意向

“你去我就去”所等的答话，得由提议者听懂并信以为真。答话者也把提议当真。

~~~lean
∀ {p q : Prop}, p → q → ∀ heardP heardQ : Prop, triggered p q heardP heardQ ↔ heardP ∧ heardQ
~~~

**回译**　两句话都已经说出。若各自的话要等到自己认出对方立意照办才生效，双方的话都生效，就恰好要求各自领会对方。

**范围**　这里把领会和相信记在一起。把这两项列为条件，尚未说明话语怎样促使人起身。

## 选择推理原则的根据与跨时的自主

### interrogate

[〈决定怎样决定〉页 212–213](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=219>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L107) · [Lean 第 365 行](../arguments/Velleman.lean#L365)

> his sentence (whatever it otherwise would have been) will be shortened by one year

无论原先会判多久，他的刑期都缩短一年

警察告诉每名嫌疑人，供出对方，自己少坐一年牢，对方多坐两年。

~~~lean
∀ k : Int, (∀ y, years k true y + 1 = years k false y) ∧ years k true true = years k false false + 1
~~~

**回译**　给定各自原定的刑期，无论对方供不供，自己单独改口供出对方，都少一年。双方都供却比双方都缄口各多一年。

**范围**　用带符号的整数记录刑期增减，只算警方给出的得失。真实刑期的下限和供述的道德评价都留在算式外。

### bothSpeak

[〈决定怎样决定〉页 213](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=220>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L107) · [Lean 第 378 行](../arguments/Velleman.lean#L378)

> irrespective of what the other does

无论对方怎么做

两名嫌疑人分开受讯时，各自只算自己的刑期，并把对方的答话固定下来。

~~~lean
∀ a b : Int, ∀ x y : Bool, StablePair a b x y ↔ x = true ∧ y = true
~~~

**回译**　即使两人原定的刑期不同，双方都不能靠自己改口再减刑，也恰好只在两人都供述时成立。

**范围**　两人一起改口仍能改善处境。若事先作的承诺本身能给出理由，只算刑期就漏掉这项理由。

### fuse

[〈决定怎样决定〉页 231–232，前后决定与自主](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=238>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L119) · [Lean 第 395 行](../arguments/Velleman.lean#L395)

> a lit fuse leading to action

一根已经点燃、会引发行动的引线

今天的决定要能支配明天的行动，到明天行动时又要仍然由自己作主。维勒曼用点燃的引线来写对后来思量全无反应的情形。

~~~lean
let D := fun p (_ : Bool) => p; let R := fun p q : Bool => p && q; let N := fun (_ : Bool) x => x; D true true = R true true ∧ N true true = R true true ∧ Keeps R ∧ ¬ Keeps N ∧ ¬ Keeps D
~~~

**回译**　先作决定，后来也认可时，三种办法都会照做。分别撤去原决定或后来认可，只有要求两项兼备的办法才会两次都停下来。

**范围**　这里只查三种组合，先前的决定和后来的认可分别给定。原决定怎样给后来选择提供一条理由，正是此处尚待解释的联系。

### mirror

[〈决定怎样决定〉页 236 注 35](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=243>) · [正文第 121 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L121) · [Lean 第 410 行](../arguments/Velleman.lean#L410)

> conditional on one another’s commitments

各以对方相应的承诺为条件

把自己的行动系于对方的行动，或系于对方已经作出的承诺，难处分别在决定何时行动和辨认承诺的内容。

~~~lean
(∃ x y : Bool, (x = y ∧ y = x) ∧ x = true) ∧ (∃ x y : Bool, (x = y ∧ y = x) ∧ x = false) ∧ ∀ a b, ∃ z, Meets a b z ∧ ∀ u, Meets a b u → u = z
~~~

**回译**　若各自都在对方做且仅在对方做时才做，两人都做、都不做都可相合。若预先给定双方是否已作相应承诺，各人行动恰随对方有无该承诺，组合便唯一。

**范围**　前一项没有先后要求。若各等对方先做，便有第 234 页无从开始的困难。后一项假定已能判明什么算相应的承诺。

## 自我形象、跨时的第一人称和行动中的我

### fission

[《从自我到自我》第八章〈从自我到自我〉页 251](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=268>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L139) · [Lean 第 110 行](../arguments/Velleman.lean#L110)

> two different perspectives tomorrow

明日两个不同的视角

分裂之后，两位继承者都能受到今日预期的影响，甚至记起这番预期。困难出在用第一人称指称明日经验的唯一主体。

~~~lean
∀ {P : Type} (follows : P → Prop) (x y : P), follows x → follows y → x ≠ y → (¬∃ z, Alone follows z) ∧ ∃ r, (∀ s, r s → follows s) ∧ Alone r x ∧ ¬r y
~~~

**回译**　有两个不同的继承者符合条件，便无唯一人选。可以缩小范围只取第一位，这样就把同样合条件的第二位排除在外。

**范围**　只取一位的限制是另加的。维勒曼仍容许今日的我预先设想两位日后各自的经历。

## 羞耻、爱与敬重

### partnership

[同书第四章〈作为道德情感的爱〉页 135](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=152>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L171) · [Lean 第 130 行](../arguments/Velleman.lean#L130)

> What about us?

我们之间呢？

丈夫犹豫该先救谁，妻子可以诉诸两人间的承诺和依赖。维勒曼借雷尔顿的措辞说出这一点。

~~~lean
∀ {P V : Type} (dignity : P → V) (history : P → Prop) (w s : P), dignity w = dignity s → history w → ¬history s → (¬∃ f : V → Prop, ∀ p, history p ↔ f (dignity p)) ∧ ∃ g : V → Prop → Prop, g (dignity w) (history w) ∧ ¬g (dignity s) (history s)
~~~

**回译**　给妻子和陌生人相同的人格价值标记，单看标记辨不出谁与丈夫有这段共同经历。把关系一并记下就能辨别。

**范围**　相同标记表示这里不按尊严分等。优先施救的理由如何来自共同生活，仍要读第 135 页的论证。

## 良心的声音与自我理想

### exemplar

[同书第六章〈理性的超我〉页 191](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=208>) · [正文第 177 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L177) · [Lean 第 119 行](../arguments/Velleman.lean#L119)

> reevaluating the instances from which he first learned them

重新评价当初借以学到这些概念的范例

孩子从理想化的父母那里学会怎样评价人，后来能运用这些概念回头评判父母。

~~~lean
∀ {P : Type} (now : P → Nat) (parent other : P), now parent < now other → ¬(∀ x, now x ≤ now parent) ∧ ∀ old : P → Nat, (∀ x, old x ≤ old parent) → ¬(∀ x y, old x ≤ old y ↔ now x ≤ now y)
~~~

**回译**　一个方面上，只要现在评出有谁超过父母，父母就不再居首。原来把父母排在最前的任何排序，至少有一对高下关系已经改变。

**范围**　这里只看能排高下的一项特征。孩子怎样获得独立评价的本领，维勒曼另从父母的日常照料追究。

## 内疚中的失信之忧和幸存者的经验

### thirdParty

[〈别担心，感到内疚吧〉页 210–212](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=228>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L191) · [Lean 第 578 行](../arguments/Velleman.lean#L578)

> third parties can feel resentment on behalf of the deceased

旁人可以替死者抱不平

死者已经无法怨幸存者，幸存者却仍可能怕有人替死者抱不平。

~~~lean
∀ {P : Type} (d t s : P) (alive responds : P → Prop), ¬ alive d → (∀ x, responds x → alive x) → t ≠ s → responds t → ¬ responds d ∧ ∃ y, y ≠ d ∧ y ≠ s ∧ alive y ∧ responds y
~~~

**回译**　假定只有活人能有这种反应，另有一位不同于幸存者的人已经有了这种反应。那么死者不能作此反应，这个有反应的活人也有别于死者和幸存者。

**范围**　另有一人的反应已列为前提。他会不会真的抱不平、这份怨有没有根据、幸存者有没有过错，式子都未判定。

## 实践身份与理想怎样影响眼下的选择

### stepOut

[《从自我到自我》〈意愿法则〉页 413–414](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=430>) · [正文第 199 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L199) · [Lean 第 493 行](../arguments/Velleman.lean#L493)

> step out of his bind

摆脱眼下的困境

黑手党成员突然放下枪离开，舍弃了原有身份带来的一些理由。变更身份这一步，还得在那些理由仍生效时衡量。

~~~lean
∀ {R : Type} (all base : R → Prop) (supports : (R → Prop) → Prop), (∀ r, base r → all r) → supports base → ¬supports all → (∃ r, all r ∧ ¬base r) ∧ ¬ (∀ x y, (∀ r, x r → y r) → supports x → supports y)
~~~

**回译**　设出自基本身份的理由都属于当下的理由。若只看前者，权衡下来支持退出，看全体却不支持，就必有另外的理由。这个例子也足以推翻“添入理由总能保留原先的支持”这项规则。

**范围**　基本身份和全部理由支持什么都已给定。全部理由不支持退出，分量还弱于所有理由权衡下来更支持留下。

### pulled

[〈理想的激励〉页 425–427](<https://www.fulcrum.org/ebooks/ff365735w/download?locale=en#page=442>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L205) · [Lean 第 510 行](../arguments/Velleman.lean#L510)

> to strike at half-strength

只使一半力气出拳

跆拳道中可以真有攻击性，也仍在顾及对手。维勒曼指出，出拳而收得住，很难解释成两股相反的动机折中。

~~~lean
∀ a b : Nat, 0 < a → a < b → (∀ x, x ≤ a → Limited a x = x) ∧ Limited a b = a ∧ ¬ (∃ n d : Nat, 0 < d ∧ ∀ x, d * Limited a x = n*x)
~~~

**回译**　设一个正的力度上限。界内照原样出力，有一次越界便收在界上。找不到一个固定比例，能让各次力度都乘上它就得到这样的结果。

**范围**　上限是这里试的一种办法。维勒曼还说可以中止对练。计算只排除固定比例缩减这一种解释。

## 三位评论者与维勒曼的答复

### search

[菲尔·克拉克〈不可逃避性与行动者的分析〉页 14](<https://abstracta.journals.hhu.de/article/download/219/236#page=12>) · [正文第 225 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L225) · [Lean 第 447 行](../arguments/Velleman.lean#L447)

> It does not follow, though, that there is any motive that they share.

不过，由此并不能推出有一个他们共有的动机。

克拉克否认从所有寻找者各有想找到的东西，可以直接推出大家共有一个动机。第 14 页区分了共有的属性和共有的动机。

~~~lean
∃ seek : Bool → Bool → Prop, (∀ x, ∃ y, seek x y) ∧ ¬ ∃ y, ∀ x, seek x y
~~~

**回译**　可以有两次寻找，各有对象，却没有一个对象两次都在找。

**范围**　这里只让所找的东西各异。对象不同的人仍可能出于共同的动机寻找。克拉克问的是由每次各有所求能否推出共有的动力。

### considered

[〈答《我们怎样相处》的批评者〉页 33–34，答克拉克](<https://abstracta.journals.hhu.de/article/download/222/239#page=4>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L231) · [Lean 第 457 行](../arguments/Velleman.lean#L457)

> as soon as the question arises whether to do a

才一考虑要不要做 a

维勒曼答克拉克，考虑几种行动时，只有说得通才做的目的已经起作用，放弃一项行动也可能合乎这个目的。

~~~lean
∀ {A : Type} (menu done : A → Prop), (∀ p q, Tests done p q → Tests menu p q) ↔ ∀ a, menu a → done a
~~~

**回译**　让检验条件和判断任取。只查已选项足以代替查全部备选项，当且仅当所有备选项都已经列在已选项中。若漏了一项，可以专挑一个在该项失效的判断。

**范围**　这只比较两次检查的范围。能否说明同一个目的在选择之前已起作用，还要分清有条件地具有一个目的和具有一个内容带条件的目的。

### brave

[〈答批评者〉页 36，答沙皮罗](<https://abstracta.journals.hhu.de/article/download/222/239#page=6>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L235) · [Lean 第 468 行](../arguments/Velleman.lean#L468)

> relying on them to catch up

指望事实随后赶上来

维勒曼重引《我们怎样相处》第 92 页。先相信自己勇敢，或许能鼓起勇气。他说的失败，是照旧指望设想会应验，却没察觉这回已经做不到。

~~~lean
∃ f g : Bool → Bool, f false = g false ∧ CatchesUp f ∧ ¬ CatchesUp g ∧ ¬ ∃ j : Bool → Prop, ∀ k, CatchesUp k ↔ j (k false)
~~~

**回译**　可以有两种反应，都在未采用这种自我设想时没有做到。一种采用后做到了，一种仍做不到。只看未采用时的表现，分辨不出两种反应。

**范围**　一回做到了，还未必养成勇敢的性情。辨不出将来是否应验，同当事人有没有察觉自己这一次失败，也要分开。

### disgust

[〈答批评者〉页 38，答达姆斯](<https://abstracta.journals.hhu.de/article/download/222/239#page=8>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L243) · [Lean 第 482 行](../arguments/Velleman.lean#L482)

> the dampening effect on laughter

对发笑的抑制作用

若让人作呕的是那顿饭，撇开饭菜，仍可评断同一个笑话。若反感来自笑话本身，就不能照样扣掉。

~~~lean
∀ s i m : Prop, (LaughFits s i False ∧ ¬ LaughFits s i m ↔ s ∧ ¬i ∧ ¬¬m) ∧ (i → ¬∃ d, LaughFits s i d)
~~~

**回译**　去掉晚餐的影响以后发笑才合适，恰在已有可笑处、笑话本身没有引起反感而且不能否认晚餐有干扰时。若笑话本身令人作呕，换餐也无用。

**范围**　这里把两种反感都设得足以使笑不合宜。达姆斯还区分值得笑和兼顾其他价值之后该不该笑，一项合宜性判断未能分出这两层。

## 夏尔巴人的纠纷与行动者怎样说明自己的行为

### distinction

[《道德相对主义的基础》增订版第三章页 36](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=49>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L271) · [Lean 第 216 行](../arguments/Velleman.lean#L216)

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

[《道德相对主义的基础》第四章页 62](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=75>) · [正文第 299 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L299) · [Lean 第 228 行](../arguments/Velleman.lean#L228)

> reportative evidential

标明传闻来源的语法形式

把消息 p 和有人这样报告过的事实 r 一同断言，否认 r 就同整个断言冲突。单独的 p 仍有为真的可能。

~~~lean
∀ {W : Type} (p r : W → Prop), Denies (fun w => p w ∧ r w) (fun w => ¬r w) ∧ ((¬Denies p (fun w => ¬r w)) ↔ ∃ w, p w ∧ ¬r w)
~~~

**回译**　合取同报告不存在相冲突。单取 p 能避开这种冲突，当且仅当有事情如此但并无该报告的情形。

**范围**　只比真假条件。可否用一句“不对”直接反驳，另受当下谈论的事与发话责任约束。

### reported

[交叉复查，Martina Faller〈转述的言语行为承诺〉2019 年作者稿例 2、19 和 §7](<https://pure.manchester.ac.uk/ws/portalfiles/portal/82760228/Faller_Reportatives_and_Commitments_final.pdf#page=12>) · [正文第 301 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L301) · [Lean 第 299 行](../arguments/Velleman.lean#L299)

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

[《道德相对主义的基础》第五章页 97](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=110>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L347) · [Lean 第 243 行](../arguments/Velleman.lean#L243)

> mutual interpretability

彼此能理解

比较生活方式时，维勒曼看重互相理解。这里分别记下各自理解自己的行动和相互读懂对方的情形。

~~~lean
∃ x y : Bool → Bool → Prop, (∀ a, x a a ∧ y a a) ∧ (∀ a b, x a b → y a b) ∧ ¬Both x true false ∧ Both y true false ∧ ¬∃ test : (Bool → Prop) → Prop, ∀ r, Both r true false ↔ test (fun i => r i i)
~~~

**回译**　两人的自我理解都没变，每一项原能理解的都保留，相互理解仍能从无到有。只读各自能否理解自己，判不了双方能否相互理解。

**范围**　只取两个人对一项做法的理解。能读出别人做什么与能一起认可同一理由还差一步。

### meeting

[同书第五章页 98–99](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=112>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L347) · [Lean 第 263 行](../arguments/Velleman.lean#L263)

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

[同书第六章页 111，转述温尼科特](<https://archive.org/download/00766beb-0597-48a8-ba70-dd2b8382ec37/00766beb-0597-48a8-ba70-dd2b8382ec37.pdf#page=124>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L353) · [Lean 第 277 行](../arguments/Velleman.lean#L277)

> alone in the presence

有人在场时独处

孩子和陪伴者各忙各的，又互相意识到对方在场。

~~~lean
∀ {A T : Type} (attend : A → T → Prop) (a b : A) (i j : T), i ≠ j → (∀ t, attend a t ↔ t = i) → (∀ t, attend b t ↔ t = j) → a ≠ b ∧ ¬(∃ t, attend a t ∧ attend b t) ∧ ∃ aware : A → A → Prop, aware a b ∧ aware b a
~~~

**回译**　二人各自只专注于不同的一项，因而不是同一主体也没有共同专注的对象。另记彼此在场的意识仍相容。

**范围**　意识关系是给出的可行记录，未从分头专注推出确实互知，更没有验证儿童成长过程。

## 偏好的形式合理性与人的需要

### pump

[〈理性行动的故事〉页 132–135、138](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=139>) · [正文第 371 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L371) · [Lean 第 558 行](../arguments/Velleman.lean#L558)

> can be turned into a “money pump”

可以让他在循环交易中一再掏钱

拿 H 加钱换 G，拿 G 加钱换 F，再拿 F 加钱换回 H。若所得物也按放弃了哪一件来区分，三个名字便分成六种。

~~~lean
∀ w a b c d : Nat, 0 < d → Trade w d a → Trade a d b → Trade b d c → c + 3*d = w ∧ c < w ∧ (¬∃ u : Prize → Nat, ∀ p q, Beats p q → u q < u p) ∧ ∃ r : Prize → Prize → Nat, ∀ p q, Beats p q → r q p < r p q
~~~

**回译**　三次都成交，每次同收一笔正费用，最后少了三笔钱。循环的偏好给三个对象各配一个数无法表示，容许按所放弃者另配数值，三组比较就都能表示。

**范围**　肯一再付钱是另设的条件。细分六种结果，虽能表示眼下的三次比较，却未必能看出这些偏好之间的联系。

### odds

[〈理性行动的故事〉页 126 注 3，参次页](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=133>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L379) · [Lean 第 338 行](../arguments/Velleman.lean#L338)

> his probability for p and that for not-p

他给 p 和非 p 各自的概率

以确定所得为准，多得的效用记为 g，少得的记为 d。胜负的权重分别记为 w、l。正文说的是两种概率之比。

~~~lean
∀ g d w l : Nat, 0 < d → 0 < l → (w*g = l*d ↔ w*(g+d) = (w+l)*d) ∧ (w*g = l*d → w*g < (w+l)*d)
~~~

**回译**　假定损失和负方权重都大于零。加权收益同加权损失相等，等价于胜方权重乘以损益之和等于总权重乘损失。此时胜方权重若只乘收益，结果严格偏小。

**范围**　核对的是赔率 d/g 同胜率 d/(g+d) 的换算。第 126 页注 3 的两项效用差须按正文先各自求差。

### tickets

[〈理性行动的故事〉页 127，连续性一段](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=134>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L379) · [Lean 第 354 行](../arguments/Velleman.lean#L354)

> whose probability is the inverse of this proportion

其概率是这一比值的倒数

第 127 页由效用差的比值转说概率。取三项效用 7、3、1，复算第 126 页的等式。

~~~lean
1*(7-3 : Nat) = 2*(3-1 : Nat) ∧ 1*7 + 2*1 = (1+2 : Nat)*3 ∧ 1*(7-3 : Nat) ≠ (1+2 : Nat)*(3-1) ∧ 1*7 + 1*1 ≠ (1+1 : Nat)*3
~~~

**回译**　赢比确定所得多四，输少二。一胜两负时均值正好是三。若以二除四所得的二分之一作胜率，一胜一负的均值却是四。

**范围**　数值是为核对分母所配。例子只纠正概率和赔率的混用，连续性公理的内容须另读。

### sufficient

[〈理性行动的故事〉页 148–149](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=155>) · [正文第 381 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L381) · [Lean 第 422 行](../arguments/Velleman.lean#L422)

> prefer one million dollars to any gamble

宁取一百万美元，也不肯拿它去赌

给定两百万和一百万，宁取两百万。若改在稳得一百万与可能得两百万也可能一无所得之间选择，却无论胜算多好都选稳当的。

~~~lean
∀ g l : Nat, 0 < g → ∀ n : Nat, ∃ w, n < w ∧ l < w*g ∧ w < w+1
~~~

**回译**　胜出能多得的效用为正，落空的损失有限。取一张负签，可以让胜签比任意给定数还多，使期望净收益为正，又仍有落空的可能。

**范围**　用同一整数刻度记损益，并按签数配权重。计算说明常规表示遇到的困难，够用之后为何不肯再冒险，须回到需要和偏好的关系。

### sameToss

[〈理性行动的故事〉页 149 注 33](<https://www.fulcrum.org/ebooks/12579v49t/download?locale=en#page=156>) · [正文第 385 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L385) · [Lean 第 435 行](../arguments/Velleman.lean#L435)

> if the same toss comes up tails

若同一次掷币掷出反面

两张票各押一面。逐张看都有落空的风险，能同时拿到两张时，还须留意它们押的是不是同一次掷币。

~~~lean
(∀ s, (∃ r, coupon s r < 2) ∧ ∃ r, 2 < coupon s r) ∧ (∀ r, coupon true r + coupon false r = 5 ∧ 2+2 < coupon true r + coupon false r) ∧ ¬ (∀ x y, 2+2 < coupon true x + coupon false y)
~~~

**回译**　以五十万美元为一份。每张票或得五份或一份也没有。押同一次掷币，总能得五份，超过两笔各两份的确定款。若可分别指定两次结果，就可能两张都落空。

**范围**　这里让两次所得可以相加，书中另同稳得一百万比较。美元收入同个人效用之间的关系尚未给定。

## 《无价》论患者的选择、尊严和福祉

### invitation

[《无价》第二章〈反对死亡权〉页 10–11](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=17>) · [正文第 405 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L405) · [Lean 第 145 行](../arguments/Velleman.lean#L145)

> being absent from my table by default

无须作决定就不来赴宴

收到邀请以后，宁可出席也不愿谢绝，同时仍巴不得当初没有收到请柬。

~~~lean
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ ¬ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

**回译**　受邀后能去也能不去。假定原来无须推辞就能缺席最好，其次赴宴，最后谢绝，那么收到请柬后，剩下的两种结果都变差了。只看去不去，表示不出这组偏好。

**范围**　这项偏好说明选择机会怎样改变原有结果。用到病人身上，还得看提供选择怎样影响病人和亲友的关系。

**编者另设的条件检验**　把受邀后可以不到场，读成仍保有未获邀请而缺席这一选项。

~~~lean
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

[反例与反证](../arguments/Velleman.lean#L600)　赴宴与拒绝都要回应邀请。即使偏好依次为原样缺席、赴宴、拒绝，受邀之后第一种行动已经消失。

## 一生过得怎样，各个时刻过得怎样

### ascent

[同书第七章〈福祉与时间〉页 144](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=151>) · [正文第 429 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L429) · [Lean 第 172 行](../arguments/Velleman.lean#L172)

> begins in the depths but takes an upward trend

起初处境很糟，后来渐入佳境

维勒曼使两段人生中各期福祉的总和相等，调换好日子和苦日子的先后。

~~~lean
∀ l h : Nat, l < h → ∃ a b : Life, total a = total b ∧ climbs a ∧ ¬climbs b ∧ ¬∃ p : Nat → Prop, ∀ z, climbs z ↔ p (total z)
~~~

**回译**　取一高一低两期，先低后高和先高后低，总和相同。知道总和，辨别不出人生是否在好转。

**范围**　只读到两期的顺序。后来过得好对前半生有什么意义，第 150 页另用两种同在好转的人生辨明。

### careers

[同书第七章页 150](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=157>) · [正文第 433 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L433) · [Lean 第 185 行](../arguments/Velleman.lean#L185)

> his years of toil were capped by electoral victory

多年的辛劳以竞选胜利告终

当选和中彩票都使生活好转。即使各期一样好，后来的好处同早先辛劳的关系仍有差别。

~~~lean
∀ {T : Type} (v : Life → T), (∃ f : Nat → Nat → T, ∀ l, v l = f l.early l.later) ↔ ∀ i j, v ⟨i,j,true⟩ = v ⟨i,j,false⟩
~~~

**回译**　只记两期福祉和成就是否接续早先的努力。要仅凭两期福祉给出总评，必要且充分的条件是，无论两期各取何值，单改这项联系都不影响总评。

**范围**　这个条件涉及每一对取值。书中判断努力有所成可能比意外得财更好，还要说明后来成就怎样使先前的辛劳值得。

## 出生、回顾与前人留下的生活条件

### beforeBirth

[同书第六章第一部页 97，参该章页 79 注 1](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=104>) · [正文第 447 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L447) · [Lean 第 202 行](../arguments/Velleman.lean#L202)

> prenatal selves who might have looked forward to alternative futures

出生以前就能展望不同前程的自我

维勒曼姑且承认不同历史里出生的是同一个人，追查何时有过一个能把两路前程都看成自己将来的自我。

~~~lean
∀ {S I : Type} (person : S → I) (prior : S → Prop) (link : S → S → Prop) (a b : S), person a = person b → (∀ z, prior z → link z a → ¬link z b) → ¬Lost prior link a b ∧ ¬(∀ x y, person x = person y → Lost prior link x y)
~~~

**回译**　假定两路未来属于同一人，又没有较早的自我同时同两者相连。便找不到这样一个被剥夺了其中一路的过去自我。单凭是同一人，不能保证有这种联系。

**范围**　没有共同的过去自我是前提。把出生时的条件作为个人得失的起点，还要说明损害为什么需要这种第一人称联系。

### retrospect

[《无价》〈前景中的人〉第三部分页 122–124](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=130>) · [正文第 453 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L453) · [Lean 第 523 行](../arguments/Velleman.lean#L523)

> the child she had when she was fourteen

她十四岁时生下的孩子

母亲后悔太早有了孩子，却庆幸有眼前这个从小抱在怀里的孩子。孩子追问的是自己能否确信母亲爱他。

~~~lean
∀ {D P : Type} (child : D → P) (regret : D → Prop) (a b : D), child a = child b → regret a → ¬regret b → a ≠ b ∧ ¬∃ f : P → Prop, ∀ d, regret d ↔ f (child d)
~~~

**回译**　若想到同一个孩子时，一种呈现下后悔，另一种呈现下不后悔，两种呈现必有差别。只看所指的孩子，恢复不了母亲的两种态度。

**范围**　不后悔还没有说出爱或庆幸。两种态度能在回顾时并存，当初尚未与孩子相识，日后的爱不能预先充作那次决定的理由。

### extension

[《无价》页 125，比较继续一段人生与开始一段人生](<https://library.oapen.org/bitstream/handle/20.500.12657/30338/646661.pdf?sequence=1&isAllowed=y#page=132>) · [正文第 457 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Velleman.md?plain=1#L457) · [Lean 第 535 行](../arguments/Velleman.lean#L535)

> whether a life is worth continuing

一生值不值得继续

已经开了头的工作值得做完，可以成为继续生活的理由。若从未出生，这项工作连开头也没有。

~~~lean
∀ {L : Type} (v : L → Option Nat) (n s l : L) (a b : Nat), v n = none → v s = some a → v l = some b → (Better v l s ↔ a < b) ∧ ¬ Better v l n ∧ ¬ Better v n l
~~~

**回译**　给较短和较长的两段人生各配一个数，较长的更好恰在对应数较大时。对于从未存在那一项，保留未赋值。它同较长人生之间，朝哪个方向都得不出更好。

**范围**　未赋值不同于零。数字只为核对比较有没有双方，延长生命的价值取决于延长的那一段使整个一生有何不同。
