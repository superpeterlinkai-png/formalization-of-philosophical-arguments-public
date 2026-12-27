# 麦克法兰　逐项对读与反例

[回到本章](../MacFarlane.md) · [总目](../README.md) · [定义与证明](../arguments/MacFarlane.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 逻辑的形式性、一般性与对象内容

### cows

[《哲学逻辑》修订稿 §2.1.3，第 38 页](<https://johnmacfarlane.net/MacFarlane_Philosophical_Logic_revised_2024_11_06_web.pdf#page=54>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L23) · [Lean 第 6 行](../arguments/MacFarlane.lean#L6)

> Most cows eat grass

大多数牛吃草

「大多数牛吃草」只在牛中比较数量。改在全域里数过半者，条件句会把非牛都计入，合取则要求吃草的牛在全域也占多数。

~~~lean
∀ n c : Nat, 0 < c → 2*c < n → (Most n (n-c+0) ∧ ¬ Most c 0) ∧ Most c c ∧ ¬ Most n c
~~~

**回译**　牛非空且不到全域一半。没有牛吃草时，条件式在全域过半，牛中并未过半。牛全吃草时，合取在全域不过半，牛中却过半。

**范围**　两种译法都把「过半」用在全域上。计数给定无重复的有限域，检验限于这两种译法。

### tonk

[《哲学逻辑》第六章，页 147–149，讨论普赖尔的连接词](<https://johnmacfarlane.net/MacFarlane_Philosophical_Logic_revised_2024_11_06_web.pdf#page=163>) · [正文第 25 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L25) · [Lean 第 168 行](../arguments/MacFarlane.lean#L168)

> we can derive anything from anything

任何一句都能从任意一句推出

普赖尔给 tonk 规定一对规则。从 A 引入 A tonk B，再消去为 B。由此可以检查，只列出引入和消去规则对确定一个逻辑词的意义是否已经足够。

~~~lean
∀ {F : Type} (R : F → F → Prop), (∀ x y z, R x y → R y z → R x z) → ((∃ k : F → F → F, (∀ x y, R x (k x y)) ∧ ∀ x y, R (k x y) y) ↔ ∀ x y, R x y)
~~~

**回译**　设推导关系具有传递性。存在这样的二元运算 k，任取 x、y，均可从 x 推出 k(x,y)，又可从 k(x,y) 推出 y，当且仅当从任一式都可推出任一式。

**范围**　正向用到推导关系的传递性。逆向另造一个满足两条规则的运算，未要求结果能唯一分解成原来的两个子式。

## 阿伯拉尔论三段论凭构造成立的根据

### barbara

[〈阿伯拉尔为形式性所作的论证〉§§4.1–2，例 16–17](<https://johnmacfarlane.net/abelard.pdf#page=11>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L31) · [Lean 第 188 行](../arguments/MacFarlane.lean#L188)

> All men are stones. All stones are asses.

所有人都是石头。所有石头都是驴。

这组有意采用的假前提也能推出「所有人都是驴」。阿伯拉尔借此考察，事物间的实际从属关系如何能为这种三段论的推移作保证。

~~~lean
∀ {X : Type} (H S : X → Prop), (∀ D, Accept S D → Accept H D) ↔ Accept H S
~~~

**回译**　固定人和石头的外延。从所有石头都属某类，能对任意类都推出所有人也属该类，恰在所有人都是石头时。

**范围**　只在一个解释内比较外延。第 12–13 页注 26 专门指出，把两项前提联合的推移改写成层层嵌套的条件句，在阿伯拉尔那里不保等值。这里的箭头用 Lean 的蕴涵。

## 《双重视觉》向新弗雷格主义提出的两问

### numerals

[〈双重视觉〉作者稿页 8，HP2](<https://johnmacfarlane.net/doublevision.pdf#page=8>) · [正文第 39 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L39) · [Lean 第 199 行](../arguments/MacFarlane.lean#L199)

> taking numerical definite descriptions as quantifiers

把数的定描述当作量词

麦克法兰问，新逻辑主义是否一定要把数的定描述算作单称项。若保留经典逻辑而改用量词，关系版休谟原则 HP2 带入唯一存在的要求。取 F 与自身等数便可检验这一步。

~~~lean
∀ {C N : Type} (R : N → C → Prop) (E : C → C → Prop), (∀ f, E f f) → (HP2 R E ↔ (∀ f, UniqueNumber R f) ∧ ∀ f g x y, R x f → R y g → (x = y ↔ E f g))
~~~

**回译**　若每个概念都与自身等数，关系版原则等价于每个概念恰有一个数，且任两概念的数相同恰在概念等数时。

**范围**　只假定等数关系自反。这个等价式说明 HP2 的存在承诺，隐定义能否赋予词项意义还得另行论证。

## 记分规则、推论关系与逻辑的规范性

### mustInference

[〈逻辑是一门规范学科吗？〉作者预印本页 9，(VP)n 后](<https://johnmacfarlane.net/normative.pdf#page=9>) · [正文第 57 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L57) · [Lean 第 16 行](../arguments/MacFarlane.lean#L16)

> preservation of acceptance at an information state

在一个信息状态中保持接受

第 9 页用这项有效性标准检验菲尔德的信度要求。即使「必定 P」的信度为零，P 的信度仍可很高。若从 P 推到「必定 P」保持接受，这种推法按上述标准就有效。

~~~lean
∀ {W : Type} (I P : W → Prop), (∃ x, I x ∧ P x) → (∃ x, I x ∧ ¬ P x) → (∀ J, Accept J P → Accept J (Must J P)) ∧ ¬ (∀ x, I x → P x → Must I P x)
~~~

**回译**　凡在整个状态中接受 P，便同样接受“必定 P”。若所给状态既容许 P 也容许非 P，P 为真的那一点未必满足“必定 P”。

**范围**　只核对保持接受与逐点保真的差别。文章反驳菲尔德的论证另用到信度及其规范。

## 坎普对混淆者的推理评价

### crossed

[〈混淆的逻辑〉页 9–11，参 §§3–4](<https://johnmacfarlane.net/CampSymposium.pdf#page=10>) · [正文第 67 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L67) · [Lean 第 239 行](../arguments/MacFarlane.lean#L239)

> each would say No to A&B if asked

若问到 A 与 B 的合取，两人都会答否

萨姆对 A 答是、对 B 答否，萨尔恰好相反。麦克法兰指出，按贝尔纳普的运算表，合取会同时有赞成和反对的意见，两位顾问却都会反对。

~~~lean
¬ ∃ v : Prop, ∀ a b, Reports a → Reports b → (v ↔ Joined a b)
~~~

**回译**　若每道题都恰有一人答是、一人答否，仍没有一个固定答案说明有没有人会对两题都答是。

**范围**　原例只直接询问原子句。这里另取两题由同一个人答是的情形，同原例具有相同的逐题汇总值，合取的回答却不同。论证限于两人总会作答的情形。

## 句子、一次使用和所说的内容

### chiara

[〈语义极简主义与非指示语境主义〉页 1、10](<https://johnmacfarlane.net/semantic-minimalism.pdf#page=10>) · [正文第 107 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L107) · [Lean 第 259 行](../arguments/MacFarlane.lean#L259)

> even if the same proposition is expressed by both

即使两次发言表达同一命题

两次说「基亚拉个子高」，谈论的女孩、时间和性质相同。两处使用场合各自给出评价情形，算作高的标准可随之改变。

~~~lean
∀ h s t : Nat, s ≤ h → h < t → let P := Tall h; P s ∧ ¬ P t ∧ ¬ (∀ x y, P x ↔ P y)
~~~

**回译**　若身高达到第一标准而未到第二标准，同一个依标准给出真值的函数在两处先真后假，因而并非常值。

**范围**　数值门槛是对算作函数的一个实现。这里没有固定一次发言再让日后的评估人改判。

## 《什么是断言？》中的言语行为和承诺

### silence

[〈什么是断言？〉作者稿页 12，两条候选撤回规则](<https://johnmacfarlane.net/assertion.pdf#page=12>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L119) · [Lean 第 253 行](../arguments/MacFarlane.lean#L253)

> retract a previous assertion A only when one knows

只有在知道……时才撤回先前的断言 A

第一条候选规则接着要求知道 A 原先违反知识规则。第二条则在知道时要求撤回。让发言人已经知道当初违规却保持沉默，两条规则就有不同后果。

~~~lean
∀ k r : Prop, k → ¬r → (r → k) ∧ ¬ (k → r)
~~~

**回译**　若已知道当初违反知识规则却没有撤回，以知道违规为撤回的必要条件，这一行为符合。以它为充分触发条件，这一行为违反。

**范围**　这里刻画在一次记录中合不合规则，没有把义务直接当作实际行为，也没有替作者采纳其中任一条。

## 断言的真规则和撤回旧话的义务

### delay

[《评估敏感性》§5.4，页 108 括注](<https://www.johnmacfarlane.net/reltruth.pdf#page=122>) · [正文第 141 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L141) · [Lean 第 29 行](../arguments/MacFarlane.lean#L29)

> before they knew that it was retracted

在听者知道原断言已撤回之前

发言人收回断言时已放弃这项承诺，听者却可能尚未知情，仍据原断言行事。原文就这段时间保留了发言人负道德责任的可能。

~~~lean
∀ s r k : Nat, s < r → r ≤ k → (∀ t, Standing s r t → BeforeNotice s k t) ∧ (∀ t, BeforeNotice s k t ∧ ¬ Standing s r t ↔ r ≤ t ∧ t < k) ∧ ((∃ t, BeforeNotice s k t ∧ ¬ Standing s r t) ↔ r < k)
~~~

**回译**　发言早于撤回，听者获知不早于撤回。承诺仍然有效的每一刻，听者都还没有获知撤回。自发言起，听者尚未知情而承诺已失效的时段从撤回时刻开始，止于获知之前。这个时段非空当且仅当听者获知晚于撤回。

**范围**　按离散时间记录一次发言、一次撤回和一次获知。时间差说明责任问题在何时可能出现，听者是否真的据此行动还得另查。

**编者另设的条件检验**　把听者未获知而话已撤回的时段，在立即获知时也算成非空。

~~~lean
∀ s r k : Nat, s < r → r ≤ k → (∀ t, Standing s r t → BeforeNotice s k t) ∧ (∀ t, BeforeNotice s k t ∧ ¬ Standing s r t ↔ r ≤ t ∧ t < k) ∧ ((∃ t, BeforeNotice s k t ∧ ¬ Standing s r t) ↔ r ≤ k)
~~~

[反例与反证](../arguments/MacFarlane.lean#L489)　时刻一同时撤回并获知。该时段既须不早于一又须早于一。

## 第八章的知识归属与相关可能性

### standards

[《评估敏感性》§8.3，页 188–189](<https://www.johnmacfarlane.net/reltruth.pdf#page=202>) · [正文第 171 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L171) · [Lean 第 48 行](../arguments/MacFarlane.lean#L48)

> the relevant alternatives to be determined by the context of assessment

由评估语境决定哪些备选情形相关

真和相信之外，知识归属还要求主体排除有关的出错可能。原书的备选情形是世界与时间的配对。检验补语时，沿用评估语境给的同一标准。

~~~lean
∀ {W : Type} (l h : W → Prop), (∀ openForAgent p, Clears h openForAgent p → Clears l openForAgent p) ↔ ∀ w, l w → h w
~~~

**回译**　所有可能集、所有内容上，从通过 h 的排除检验都能转到通过 l，恰在 l 要求考虑的备选全在 h 内时。

**范围**　实际为真和主体相信两项另行处理。这里还固定同一内容在各备选处的真值，不让它随所比标准改变。反向允许任取可能集与谓词，不保证自然语言恰有每种内容可用。

## 未来偶然句的真值与重评

### openBranch

[《评估敏感性》§§9.8–9.9，页 226–232](<https://www.johnmacfarlane.net/reltruth.pdf#page=240>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L187) · [Lean 第 69 行](../arguments/MacFarlane.lean#L69)

> worlds that overlap at the context of use and the context of assessment

贯穿使用语境与评估语境的世界

星期一尚有晴雨两种延续。先在每条历史中求析取的真值，再对所有历史作检验，和分别要求每个分句遍及所有历史所得有别。

~~~lean
∀ {H : Type} (u p : H → Prop), (∃ h, u h ∧ p h) → (∃ h, u h ∧ ¬p h) → ¬ AtBoth u u p ∧ ¬ AtBoth u u (fun h => ¬p h) ∧ AtBoth u u (fun h => p h ∨ ¬p h) ∧ AtBoth u p p ∧ ¬ AtBoth u p (fun _ => Accept u p)
~~~

**回译**　原有两路时正反两句都未通过全称检验，逐史作出的析取却通过。留下正路后原判断通过，“当时已经确定”仍未通过。

**范围**　p 兼作后来留下的历史范围。末项仍按使用时的全部历史检验「已定」。这里采用第 226 页的条款，第 232 页另有修改案。

### settled

[《评估敏感性》§9.8.3，页 229](<https://www.johnmacfarlane.net/reltruth.pdf#page=243>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L187) · [Lean 第 60 行](../arguments/MacFarlane.lean#L60)

> a diagonal consequence, but not an absolute consequence

是对角逻辑后承，却非绝对逻辑后承

每次从使用语境自评，p 都能推出已定 p。若从晴朗的星期二回评星期一的预言，「会晴」可以准确，「当时已定会晴」却仍须回查当时的下雨分支。

~~~lean
∀ {H : Type} (u a : H → Prop), (∃ h, u h ∧ a h) → ((∀ p, AtBoth u a p → AtBoth u a (fun _ => Accept u p)) ↔ ∀ h, u h → a h)
~~~

**回译**　有共同历史时，每个在交集上为真的内容都已在原先全体历史上确定，当且仅当评估没有排除任何原先的历史。

**范围**　固定使用时刻，用任意历史谓词作内容。第 226 页原式在评估集严格缩小时取评估集，否则取使用集。按第 204 页的分支树，有共同历史便可用交集。若只给任意集合，还须两集按包含关系可比，才保证交集符合原式。

### anticipation

[〈未来偶然句为何并非全假〉2025，作者稿页 11–13](<https://johnmacfarlane.net/todd.pdf#page=12>) · [正文第 197 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L197) · [Lean 第 81 行](../arguments/MacFarlane.lean#L81)

> Open Future and Retro-closure

开放的未来与从现在所见回推先前的预言

麦克法兰逐项列出托德的全知者论证所需的条件。若每条历史里预信海战同后来发生海战相配，且当初信什么也已确定，海战便不能仍是开放的。

~~~lean
∀ {H : Type} (u p b : H → Prop), (∃ x, u x ∧ p x) → (∃ x, u x ∧ ¬p x) → (∀ x, u x → (b x ↔ p x)) → ¬ (∀ x, u x → b x → Accept u b)
~~~

**回译**　若正反两路都开放，且在每条原有历史上当下预信与未来事件相符，预信就不能一旦成立便遍及全部历史。

**范围**　用 b 与 p 在每条历史上一致，概括原论证中有关这一件事的预信与应验。文章还要考察全知是否要求这样强的准确性。

## 「也许」所依据的消息

### japan

[〈答拉夫曼、斯坦利与赖特〉页 2，例 5–6](<https://johnmacfarlane.net/ppr_replies.pdf#page=2>) · [正文第 209 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L209) · [Lean 第 266 行](../arguments/MacFarlane.lean#L266)

> No, he is just as likely to be in Japan.

不，他同样可能在日本。

乔治说乔同样可能在日本，仍给乔在中国留有余地。这声反对可以针对「很可能」，同时保留内句的可能性。

~~~lean
∀ c j n : Nat, 0 < c → c = j → c + j ≤ n → ¬ Most n c ∧ c ≠ 0 ∧ j < n
~~~

**回译**　在中国与在日本两组情形互斥等多，且在中国仍有可能。此时在中国的份额不过半，在日本也未占全部。

**范围**　用等权有限可能和严格过半试译这一次 probably。没有规定概率词的一般词义，也没有把未排除写成实际在中国。

## 〈如果与应当〉对假言推理的限制

### restrict

[〈如果与应当〉页 29–30，定理 3 证明第二项](<https://johnmacfarlane.net/ifs-and-oughts.pdf#page=30>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L229) · [Lean 第 329 行](../arguments/MacFarlane.lean#L329)

> the antecedent is either world-invariant or information-invariant

前件或者不随世界改变，或者不随信息改变

只取定理 3 的第二种情形。前件不随信息改变，可以直接构造证明所需的包含给定世界的极大收缩。

~~~lean
∀ {W : Type} (P : Sentence W) (I K : State W), Fixed P → (MaxAt P I K ↔ ∀ w, K w ↔ I w ∧ P I w)
~~~

**回译**　前件不随信息变化时，一个收缩合格且极大，恰在它保留原范围内所有且仅有前件成真的世界时。

**范围**　没有用有限性。前件也问信息状态时，直接逐点筛选就可能不再保住前件。

### incomparable

[〈如果与应当〉§4.3 例 31–32](<https://johnmacfarlane.net/ifs-and-oughts.pdf#page=24>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L229) · [Lean 第 369 行](../arguments/MacFarlane.lean#L369)

> all of the maximal contracted information states

收缩所得的所有极大信息状态

依矿井例的行动排序，只在位置已知时才接受「应当恰好封一口井」。分别保留甲井或乙井的情形都能满足要求。

~~~lean
∀ {W : Type} (I A : State W), (∃ x, I x ∧ A x) → (∃ y, I y ∧ ¬ A y) → let J := fun w => I w ∧ A w; let K := fun w => I w ∧ ¬ A w; let P := KnownShaft A; MaxAt P I J ∧ MaxAt P I K ∧ ¬ Accept J K ∧ ¬ Accept K J ∧ ¬ Later P (fun _ => A) I ∧ ¬ Later P (fun _ v => ¬ A v) I
~~~

**回译**　若两井均未排除，只留甲和只留乙都是极大收缩，互不包含。用要求接受后件的读法，条件后接在甲、接在乙都不成立。

**范围**　末两项按 2014 条款，等同于给 2010 版本后件加认知必然。没有给两个收缩附上概率。

### boston

[《评估敏感性》页 271，例 45](<https://www.johnmacfarlane.net/reltruth.pdf#page=285>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L231) · [Lean 第 397 行](../arguments/MacFarlane.lean#L397)

> Joe is in Boston but might not be in Boston

乔在波士顿，却可能不在波士顿

前件说人就在波士顿，又保留了不在的可能。分别检查能否接受和条件句真值。

~~~lean
∀ {W : Type} (B I : State W) (Q : Sentence W), (Throughout (InDoubt B) I ↔ ∀ x, ¬ I x) ∧ Later (InDoubt B) Q I
~~~

**回译**　这个前件仅在空状态被接受。只按书面真值条款，把它放在任一后件前都得到真。

**范围**　直陈语气预设前件没有被排除。空真不能用来表示说这句话合适。

### ceiling

[《评估敏感性》页 270，[if φ]，对照合著稿页 24](<https://www.johnmacfarlane.net/reltruth.pdf#page=284>) · [正文第 233 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L233) · [Lean 第 314 行](../arguments/MacFarlane.lean#L314)

> a unique maximal subset of i

i 的唯一一个极大子集

注 25 明说不假设极大子集唯一。展示式在第二次比较时没有重写「在 i 之内」。这里据注释和合著稿检验比较范围对真值的影响。

~~~lean
∀ {W : Type} (I : State W), (∃ w, I w) → (∃ v, ¬ I v) → let T : Sentence W := fun _ _ => True; let F : Sentence W := fun _ _ => False; MaxAt T I I ∧ ¬ Later T F I ∧ (∀ K, Unbounded T I K → Throughout F K)
~~~

**回译**　若当前信息既非空又未涵盖一切，恒真前件在原范围内以自身为极大，接恒假后件得到假。若后续比较不受原范围限制，要求恒假后件遍及所有合格收缩却空真。

**范围**　用来核查第 270 页公式的省略范围。无界比较只作试读，正文依上下文限定在当前信息之内。

### unchangedWorld

[《评估敏感性》页 270 注 25](<https://www.johnmacfarlane.net/reltruth.pdf#page=284>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L235) · [Lean 第 407 行](../arguments/MacFarlane.lean#L407)

> accepted, rather than just true, at the shifted information state

在改换后的信息状态中被接受，仅仅为真还不够

取恒真前件，按旧版保留未加认知算子的事实后件，在实际世界为真与在信息状态中处处为真可以分开。

~~~lean
∀ {W : Type} (I B : State W) (w : W), I w → B w → (∃ v, I v ∧ ¬ B v) → let P : Sentence W := fun _ _ => True; let Q : Sentence W := fun _ => B; I w ∧ Earlier P Q I w ∧ ¬ Later P Q I
~~~

**回译**　取恒真前件。给定世界属于信息状态，事实后件在这个世界为真，在同一信息状态中的另一个世界为假。把事实后件直接代入，早期定义在给定世界判真，后期定义在这份信息状态下不予接受。

**范围**　这个构造比较两条明文递归定义，不能跳过早期论文对裸陈述的隐含模态分析。

### boxed

[《评估敏感性》页 270 注 25，比较合著稿页 24](<https://www.johnmacfarlane.net/reltruth.pdf#page=284>) · [正文第 235 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L235) · [Lean 第 301 行](../arguments/MacFarlane.lean#L301)

> we no longer need to require that ψ be modalized

我们不再需要要求 ψ 带有模态算子

2014 年直接在收缩后的信息状态上要求接受后件。将 2010 年的后件先放进认知必然算子，便能看出这处改写的效果。

~~~lean
∀ {W : Type} (P Q : Sentence W) (I : State W) (x : W), Later P Q I ↔ Earlier P (Boxed Q) I x
~~~

**回译**　新条款要求在每个极大收缩上接受后件。旧条款在指定世界检查加了必然算子的后件，得出同一条件。

**范围**　这是固定时间、语境、赋值以后的定义展开。并非一切自然语言后件都暗带该算子。

### shaft

[〈如果与应当〉§4.4 例 33](<https://johnmacfarlane.net/ifs-and-oughts.pdf#page=26>) · [正文第 237 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L237) · [Lean 第 356 行](../arguments/MacFarlane.lean#L356)

> We ought to block shaft A.

我们应当封住甲井。

矿工实际在甲井与已经知道矿工在甲井对行动的影响有别。只给前件实际成立，不能把条件句在缩小信息后支持的选择直接搬回原处。

~~~lean
∀ {W : Type} (I A : State W) (w : W), I w → A w → (∃ v, I v ∧ ¬ A v) → let P : Sentence W := fun _ => A; let Q : Sentence W := Boxed P; I w ∧ P I w ∧ Earlier P Q I w ∧ Later P Q I ∧ ¬ Q I w
~~~

**回译**　实际在甲井而乙井仍未排除时，前件真，两个版本的条件句都真，原状态却不支持只可能在甲井。

**范围**　只在这组非空状态借只可能在甲井代记应封甲的取值。没有把义务算子一般定义为知道位置。

### quasi

[科洛德尼、麦克法兰〈如果与应当〉作者稿 §4.5 定理 1](<https://johnmacfarlane.net/ifs-and-oughts.pdf#page=27>) · [正文第 239 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L239) · [Lean 第 304 行](../arguments/MacFarlane.lean#L304)

> Theorem 1 MP2 is quasi-valid.

定理 1　MP2 准有效。

依 2010 年合著稿的条件句修订式，给两项前提各加一个认知必然算子，检验 MP2 的准有效性。

~~~lean
∀ {W : Type} (P Q : Sentence W) (I : State W), Throughout P I → (∀ x, I x → Earlier P Q I x) → Throughout Q I
~~~

**回译**　若在给定信息内前件处处真，条件句处处真，后件也处处真。

**范围**　原定理从两个带必然算子的前提取出实际世界的后件，要求实际世界在该状态内。公式汇总状态内所有点。空状态只满足全称式，取不出实际世界。

### restrictedMP

[〈如果与应当〉§4.5 定理 3](<https://johnmacfarlane.net/ifs-and-oughts.pdf#page=29>) · [正文第 239 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L239) · [Lean 第 341 行](../arguments/MacFarlane.lean#L341)

> Theorem 3 (Restricted modus ponens)

定理 3（受限的肯定前件）

重作合著者的两个适用条件，保留后件前的认知算子。

~~~lean
∀ {W : Type} (P Q : Sentence W) (I : State W) (w : W), (Uniform P ∨ Fixed P) → Fixed Q → I w → P I w → Earlier P (Boxed Q) I w → Q I w
~~~

**回译**　若前件不随世界变或不随信息变，后件不随信息变，在当前信息容许的世界，前件和带必然后件的条件句都真可推出后件真。

**范围**　结论取未加必然的后件。不能直接替入依信息决定的行动要求。

## 可选择的行动与行动所必需的条件

### liftPossible

[《评估敏感性》§11.7，页 302–303，E 与 F](<https://www.johnmacfarlane.net/reltruth.pdf#page=317>) · [正文第 255 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L255) · [Lean 第 95 行](../arguments/MacFarlane.lean#L95)

> the consequents of the conditionals are not informationally sensitive

条件句的后件不随信息状态改变

第 303 页以风镐和喷灯说明从两井各有可能推出两种工具各有可能的推理。若换回第 302 页的封井义务，补回乙井的可能就会改变封甲井的判断。

~~~lean
∀ {W : Type} (i p : W → Prop) (q : (W → Prop) → W → Prop), (∃ x, i x ∧ p x) → (∀ x, i x ∧ p x → q (fun y => i y ∧ p y) x) → (∀ x, i x ∧ p x → q (fun y => i y ∧ p y) x → q i x) → Possible i q
~~~

**回译**　前件在原信息中有可能，缩到前件情形时后件普遍成立。若在这些点上将信息放宽不破坏后件，原信息就容许后件。

**范围**　公式只取一支，以事实前件限定信息，给出一个比后件完全不随信息改变更弱的充分条件。

## 预见日后撤回和利用旧知识

### irreversible

[《评估敏感性》§12.2，页 313–314](<https://www.johnmacfarlane.net/reltruth.pdf#page=327>) · [正文第 267 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L267) · [Lean 第 106 行](../arguments/MacFarlane.lean#L106)

> The computer would simply delete records

计算机会直接删除记录

第十二章比较储存知识归属的办法。若只存符合当前标准的记录，旧标准删去的记录在放宽标准后可能重新有用。

~~~lean
∀ {X : Type} (f g : X → Prop), (∀ r x, Filtered (Filtered r f) g x ↔ Filtered r g x) ↔ ∀ x, g x → f x
~~~

**回译**　任何记录先过前一道再过后一道，都等于只过后一道，恰在后者放行的前者也放行时。

**范围**　量化到任意初始名单，假定没有补录或重新调查。只算保留下来的记录，储存和检索的代价留待另估。

## 相信、押注与相互协调

### familyBet

[〈信念有什么用？〉§2，Family shame](<https://johnmacfarlane.net/belief.pdf#page=7>) · [正文第 275 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L275) · [Lean 第 180 行](../arguments/MacFarlane.lean#L180)

> your credence, while high, is not above 0.99

虽然很有把握，信度却不超过 0.99

欧文斯例中的当事人为祖先蓄奴感到羞耻，已相信家里确有此事。赢一美元、输一百美元的赌注仍可以令人有理由拒绝。

~~~lean
∀ x n : Nat, 0 < n → x ≤ n → 100*x ≤ 99*n → x < 100*(n-x) ∧ (x > 100*(n-x) ↔ 100*n < 101*x)
~~~

**回译**　n 份等权机会中有 x 份赢一元，其余各输一百元，n 为正，0 ≤ x ≤ n。若赢面至多百分之九十九，那么总赢额小于总输额。在这个范围内，总赢额严格大于总输额与 101x > 100n 等价。

**范围**　按钱数线性计。原式把百分之九十九的限制放在整个结论前。一般赔率和去掉上界后的门槛另见专文「祖先的家业和一美元的赌注」。

### startingPoints

[〈博戈西安、贝拉明与贝叶斯〉页 9–10](<https://johnmacfarlane.net/boghossian.pdf#page=9>) · [正文第 283 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L283) · [Lean 第 274 行](../arguments/MacFarlane.lean#L274)

> Bellarmine is no less justified, given his starting points

就贝拉明自己的出发点而言，他所持的理由并不更差

在共同的更新要求下，贝拉明与伽利略从不同的先验出发，获得同一证据后仍可能有不同的判断。这里另配一组数，观察更新后是否过半。

~~~lean
∀ f a : Nat, (Most (f + 4*a) f ↔ 4*a < f) ∧ Most (9+4*1) 9 ∧ ¬ Most (3+4*1) 3
~~~

**回译**　证据给反面的相对权重为正面的四倍，更新后正面仍过半恰在先前正面权重大于反面四倍时。九比一够，三比一不够。

**范围**　把权重读成概率比时，正反两边不可同时为零。这个例子没有反推历史人物的实际概率，也没有把信念有正当理由定义成概率过半。

## 对事实的判断与用词的计划

### richard

[《词与计划》§3.2 页 66，式 (16) 下两条，参页 193](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=78>) · [正文第 307 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L307) · [Lean 第 119 行](../arguments/MacFarlane.lean#L119)

> set the threshold for tall at exactly 189 cm

把「高」的界线恰好定在 189 厘米

式 (16) 采用大于等于号。门槛已定为 189 厘米时，理查德的身高可以正好达到也可以超过它。

~~~lean
(∀ t, Tall 189 t ↔ t ≤ 189) ∧ (∀ h, Tall h 189 ↔ 189 ≤ h) ∧ (∀ h, h = 189 → Tall h 189) ∧ ¬ (∀ h, Tall h 189 → h = 189)
~~~

**回译**　身高为 189 厘米时，算高当且仅当界线不超过 189。界线为 189 时，算高当且仅当身高至少 189。此时恰好 189 足以算高，190 也算高，故不能从算高反推身高恰好为 189。

**范围**　依注 14 固定比较人群。第 66 页第二条用无修饰数词写身高。若按下限读，便同式 (16) 及第 193 页的平行例相容。

**编者另设的条件检验**　把这一定义中的至少一百八十九读成严格高于一百八十九。

~~~lean
(∀ t, Tall 189 t ↔ t ≤ 189) ∧ (∀ h, Tall h 189 ↔ 189 < h) ∧ (∀ h, h = 189 → Tall h 189) ∧ ¬ (∀ h, Tall h 189 → h = 189)
~~~

[反例与反证](../arguments/MacFarlane.lean#L496)　刚好一百八十九厘米的那个人符合定义，却不符合严格比较。

### mixed

[《词与计划》§3.2 页 67，第三种共同背景](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=79>) · [正文第 309 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L309) · [Lean 第 128 行](../arguments/MacFarlane.lean#L128)

> a conditional commitment that ties together plans and factual beliefs

把计划同事实信念联系起来的条件性承诺

身高和门槛都未定时，接受「理查德个子高」会限制二者可以怎样配合。这层约束也能影响后来量准身高以后还容许哪些门槛。

~~~lean
∀ l u : Nat, l < u → let g := fun h t => l ≤ h ∧ h ≤ u ∧ l ≤ t ∧ t ≤ u; (∀ h, (∃ t, Update g h t) ↔ l ≤ h ∧ h ≤ u) ∧ (∀ t, (∃ h, Update g h t) ↔ l ≤ t ∧ t ≤ u) ∧ g l u ∧ ¬ Update g l u
~~~

**回译**　两坐标先各取同一个非退化区间，接受“高”后每个身高仍有可能，每道门槛也仍有可能，最低身高配最高门槛却不再有可能。

**范围**　项目把两段范围特意取齐。书中 185–195 与 180–200 不同，某些门槛自身也会被排除。

## 二值原则和连锁悖论

### sorites

[《词与计划》§3.4 页 72–73，式 (23)–(26)](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=84>) · [正文第 323 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L323) · [Lean 第 142 行](../arguments/MacFarlane.lean#L142)

> There is an 𝑛 such that people whose net worth is 𝑛 dollars are rich

存在某个 n，净资产为 n 美元的人算富有

式 (26) 续说，少一美元的人却不富有。每份完整计划都有分界点，足以共同接受这个存在句。要共同接受某一个具体数值，还需所有计划选定同一门槛。

~~~lean
∀ g : Nat → Prop, (∀ t, g t → 1 < t) → (∀ t, g t → ∃ n, Boundary t n) ∧ ((∃ n, ∀ t, g t → Boundary t n) ↔ ∃ n, ∀ t, g t → t = n)
~~~

**回译**　把门槛取作自然数，且保留的门槛都大于一。每个保留的门槛都有跨界点。存在一个数同时是所有保留门槛的跨界点，当且仅当存在一个数与每个保留门槛都相等。

**范围**　按整元、单调、门槛大于一处理。只测每个完整计划都作出精确划定的版本，不预断有意不分的情形。

## 争论中的用词和事实判断

### pay

[《词与计划》页 157–158，含 rich and happy 的例 24](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=170>) · [正文第 341 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L341) · [Lean 第 431 行](../arguments/MacFarlane.lean#L431)

> Fred is happy and makes $400,000 a year

弗雷德很快乐，年薪四十万美元

接受「弗雷德肯定不在又富有又快乐的人之列」时，已知收入和门槛上限的背景与已知收入和快乐的背景，会让这句话各有用处。

~~~lean
∀ t : Nat, ∀ p : Prop, (t ≤ 300 → (Fred p t ↔ ¬p)) ∧ (p → (Fred p t ↔ 400 < t))
~~~

**回译**　若门槛不高于三十万，余下条件恰为不快乐。若已知他快乐，余下条件恰为门槛高于四十万。

**范围**　金额按千美元记。边界按达到即可，固定收入，省去 certainly 的单独分析。

### linked

[《词与计划》页 157，含 rich and happy 的例 24 前后](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=169>) · [正文第 341 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L341) · [Lean 第 438 行](../arguments/MacFarlane.lean#L438)

> Fred certainly isn’t one of the rich and happy people.

弗雷德肯定不在又富有又快乐的人之列。

普伦克特与桑德尔的解释把对世界的判断和对用词的态度分开。麦克法兰用此例说明，一次断言可以只约束二者怎样搭配。

~~~lean
(∀ t, ∃ h, Fred h t) ∧ (∀ h, ∃ t, Fred h t) ∧ ¬ ∃ (W : Prop → Prop) (V : Nat → Prop), ∀ h t, Fred h t ↔ W h ∧ V t
~~~

**回译**　每个门槛都能配一个快乐状况，每个快乐状况也都有门槛可配。却无法把合格的搭配写成两项独立条件的合取。

**范围**　让全部门槛可选，快乐与否都开着。在先已固定其中一边的交谈中，结论不能沿用。

## 模糊的断言怎样传达概率信息

### menu

[《词与计划》页 178–180，三种菜，参页 176–177 式 6.1 至 6.3](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=191>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L347) · [Lean 第 463 行](../arguments/MacFarlane.lean#L463)

> Pr(“meat”) = (0.06/3) + (0.84/3) + (0/3)

说「肉」的概率按三种菜各占三分之一来加权

第 179 页使用已取近似的三项数值。这里依同一等先验和参数四，直接用四次方整数权重重算说「肉」和听到「肉」两种概率。

~~~lean
let b : Nat := 3^4+6^4+2^4; let c : Nat := 3^4+0^4+2^4; let u := 3^4*c; let v := 3^4*b; b = 1393 ∧ c = 97 ∧ 297*(3*b*c) < 1000*(u+v) ∧ 1000*(u+v) < 298*(3*b*c) ∧ 1490*u = 97*(u+v) ∧ 65*(u+v) < 1000*u ∧ 1000*u < 66*(u+v)
~~~

**回译**　两种肉菜对应的整数权重总和各为 1393、97。说肉的概率在 0.297 与 0.298 之间，听到肉后是牛肉的概率恰为 97/1490，在 0.065 与 0.066 之间。

**范围**　先把字面概率统一放大六倍再取四次方，Lean 核对交叉乘。未在 Lean 里定义指数或对数，也没假定听到泛称总有这种效应。

### normalize

[《词与计划》页 177，式 6.2 下方，参页 179 三个分母](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=189>) · [正文第 349 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L349) · [Lean 第 452 行](../arguments/MacFarlane.lean#L452)

> derive new probabilities for states of affairs by exploiting Bayes’ theorem

借助贝叶斯定理求出各事态的新概率

按印本原式和同章例解各算一遍，检验后验总和。各状态等可能且必说同一句。

~~~lean
∀ n : Nat, 1 < n → let d := n; let c : Nat := 1; 1+0 < d ∧ n < n*d ∧ n = n*c
~~~

**回译**　状态数超过一时，不加先验的和为 n，大于一。把共同分母写成 n 乘该和，后验分子总和 n 偏小。用加权和一，分子总和与分母相等。

**范围**　这里只作正分母下的交叉乘。偏差出在式下给分母的求和，例解实际乘了先验。

### marginals

[《词与计划》页 189 注 12](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=201>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L353) · [Lean 第 476 行](../arguments/MacFarlane.lean#L476)

> they will not be independent after an assertion has been made

断言作出以后，二者就不再独立

身高和门槛各取高低两值，四组原本等可能。接受「高」后只剩三组，下一次计算须保留二者已有的关联。

~~~lean
∀ a b : Nat, a < b → let l := keepPair a a + keepPair a b; let h := keepPair a b + keepPair b b; let n := l + keepPair b a + keepPair b b; n = 3 ∧ l = 1 ∧ h = 1 ∧ keepPair a b*n ≠ l*h
~~~

**回译**　任取两个自然数 a、b，a 小于 b。用它们分别作身高和门槛，接受「高」后四种配对留下三种。身高 a 和门槛 b 各出现一次。两者共同出现的次数乘三，不等于它们各自出现次数的乘积。

**范围**　按联合分布删去不合句义的配对，检验注 12 所说的关联。图 6.5 还另算了听者如何从说话人的用词推断身高。

### repeatAssertion

[《词与计划》§6.7 页 193](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=205>) · [正文第 355 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L355) · [Lean 第 153 行](../arguments/MacFarlane.lean#L153)

> Asserting “Bill is tall” twice in a row

接连两次断言「比尔个子高」

第 189 页两个概率模型中，重复断言会使听者对比尔身高的估计继续上升。第 193 页检查的是共同背景里接受同一提议两次会有什么变化。

~~~lean
∀ (c : Nat → Nat → Prop) (x t : Nat), Update (Update c) x t ↔ Update c x t
~~~

**回译**　同一判准筛两次，与只筛一次留下的每对身高和门槛完全相同。

**范围**　固定提案和中间背景。重复说话的语气、可信度、另寻证人的信息都不在筛选之中。

### bill

[《词与计划》§6.7 页 195–196，(10)、(11) 及图 6.6 后](<https://johnmacfarlane.net/MacFarlane_Word_and_Plan.pdf#page=207>) · [正文第 357 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L357) · [Lean 第 159 行](../arguments/MacFarlane.lean#L159)

> Bill is at least 185 cm tall.

比尔身高至少 185 厘米。

作者比较「比尔个子高」与这句分别留下哪些身高，又允许日后怎样决定门槛。额外的承诺有时让听者把身高估得更高。

~~~lean
(∀ h, (∃ t, options t ∧ Tall h t) ↔ 185 ≤ h) ∧ options 200 ∧ 185 ≤ 195 ∧ ¬ Tall 195 200
~~~

**回译**　门槛在 185 到 200 之间自由选择时，两句留下相同的可能身高，195 配 200 却只符合身高下限句。

**范围**　默认各身高都可先同最低门槛配对。以厘米整数化，不从集合运算推出听者概率会变多少。

## 《诗学》中的辨认与福祸变化

### turning

[〈亚里士多德论辨认的定义〉页 376，参页 378 和 381](<https://johnmacfarlane.net/anagnorisis-offprint.pdf#page=10>) · [正文第 369 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/MacFarlane.md?plain=1#L369) · [Lean 第 419 行](../arguments/MacFarlane.lean#L419)

> the change of fortune will be both a reversal and a recognition

这次福祸转变既是突转也是辨认

麦克法兰把《诗学》第十一章辨认定义末尾的属格解释为部分属格。辨认同突转以福祸变化为共同的属，两个种差可以恰好在同一事件中具备。

~~~lean
∀ {X : Type} (F L C : X → Prop), (∀ x, (F x ∧ L x) ↔ (F x ∧ C x)) ↔ ∀ x, F x → (L x ↔ C x)
~~~

**回译**　若把两类事件的外延都取成一样，就要求在每次福祸变化上，从无知到知而导向友爱或敌对，和出自情节本身的构造，两项总是同时具备或同时缺少。反过来也成立。

**范围**　第 381 页图 1 另标有「其他辨认」。作者说的是一次变化可兼具两种描述。公式另算两类处处重合需要什么条件。
