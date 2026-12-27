# 正文中的检验和莱布尼茨分章附证

[论述各篇](README.md) · [对读数据](alignments.json) · [Lean 命题类型](variant-types.jsonl) · [中文与范围](variants.jsonl)

《判断力批判》§65 说到部分彼此产生。若把形成关系画出来，每一部分都参与形成别的部分，这张图还可以分成互不往来的两组。下面前两项分别写明连通的条件和两组各自相连的例子。它们所检验的只是这张图。康德在同一段还谈到整体的理念，见[正文](Kant.md)。

以下 35 个检验随正文各段阅读，另 4 个附证随莱布尼茨分章的原编号阅读。展开可看 Lean 通常略去的类型、实例和参数。⋯ 表示略去的证明项。

## V1

`SystemTransitions.Parts.linkedIffOutgoing`　[康德正文第 117 行](Kant.md#L117) · [Lean 声明与证明](../systems/Transitions.lean#L28)

对给定产物 d，每一部分都能经至少一步参与形成任何另一部分，当且仅当没有一个非空真子类对 d 的直接形成关系向外封闭。

**范围**　康德《判断力批判》§§64–65。链条可以经过中介。这个判准只读形成关系，不表示整体理念的作用。

~~~text
∀ {X : Type} (d : PhilosophyLean.KantCritiques.KU.Product X), SystemTransitions.Parts.Linked d ↔ SystemTransitions.Parts.Outgoing d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (d : PhilosophyLean.KantCritiques.KU.Product X), Iff (@SystemTransitions.Parts.Linked X d) (@SystemTransitions.Parts.Outgoing X d)
~~~

</details>

## V2

`SystemTransitions.Parts.localPartnersOnly`　[康德正文第 117 行](Kant.md#L117) · [Lean 声明与证明](../systems/Transitions.lean#L46)

给定的两对部分构成的 pairs 满足组织条件，却不满足每个非空真子类都有形成关系通到外面的条件。

**范围**　每一部分都有相互形成的伙伴。各对之间没有联系。

~~~text
PhilosophyLean.KantCritiques.KU.Organized PhilosophyLean.KantCritiques.KU.NaturalEnds.pairs ∧ ¬SystemTransitions.Parts.Outgoing PhilosophyLean.KantCritiques.KU.NaturalEnds.pairs
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@PhilosophyLean.KantCritiques.KU.Organized (Prod Bool Bool) PhilosophyLean.KantCritiques.KU.NaturalEnds.pairs) (Not (@SystemTransitions.Parts.Outgoing (Prod Bool Bool) PhilosophyLean.KantCritiques.KU.NaturalEnds.pairs))
~~~

</details>

## V3

`SystemTransitions.Parts.fromWhole`　[康德正文第 117 行](Kant.md#L117) · [Lean 声明与证明](../systems/Transitions.lean#L53)

若任意相异部分之间都有形成的通路，每一部分都有其用途，而且每一部分都有另一部分与它相异，则该产物满足组织条件。

**范围**　最后一个条件保证每个部分都有可指给它的别的部分。

~~~text
∀ {X : Type} {d : PhilosophyLean.KantCritiques.KU.Product X}, SystemTransitions.Parts.Linked d → (∀ (x : X), d.serves x) → (∀ (x : X), ∃ (y : X), y ≠ x) → PhilosophyLean.KantCritiques.KU.Organized d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} {d : PhilosophyLean.KantCritiques.KU.Product X}, @SystemTransitions.Parts.Linked X d → (∀ (x : X), @PhilosophyLean.KantCritiques.KU.Product.serves X d x) → (∀ (x : X), @Exists X fun (y : X) => @Ne X y x) → @PhilosophyLean.KantCritiques.KU.Organized X d
~~~

</details>

## V4

`SystemTransitions.Desire.renewedKind`　[黑格尔正文第 35 行](Hegel.md#L35) · [Lean 声明与证明](../systems/Transitions.lean#L72)

若有一个在场的对象被消去，每个被消去者都有同类对象随后在场，且被消去者自身都不再在场，则存在原先在场而被消去的 x 和后来在场的 y，二者同类且相异。

**范围**　黑格尔讲欲望及满足。种类由给定的归类办法判定。在这个读法中，再度出现与原物存续分别检验。

~~~text
∀ {O K : Type} {kind : O → K} {present cancelled later : O → Prop}, PhilosophyLean.Spirit.SelfConsciousness.Satisfaction present cancelled → SystemTransitions.Desire.Renewal kind cancelled later → (∀ (x : O), cancelled x → ¬later x) → ∃ (x : O), ∃ (y : O), present x ∧ cancelled x ∧ later y ∧ kind x = kind y ∧ x ≠ y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {O K : Type} {kind : O → K} {present cancelled later : O → Prop}, @PhilosophyLean.Spirit.SelfConsciousness.Satisfaction O present cancelled → @SystemTransitions.Desire.Renewal O K kind cancelled later → (∀ (x : O), cancelled x → Not (later x)) → @Exists O fun (x : O) => @Exists O fun (y : O) => And (present x) (And (cancelled x) (And (later y) (And (@Eq K (kind x) (kind y)) (@Ne O x y))))
~~~

</details>

## V5

`SystemTransitions.Desire.renewalWithoutSurvival`　[黑格尔正文第 35 行](Hegel.md#L35) · [Lean 声明与证明](../systems/Transitions.lean#L81)

在两个对象、一个种类的安排中，可有在场对象被消去，每个被消去者都有同类后来在场，自己则后来不在场，而且没有任何原先在场者后来还在场。

**范围**　这一例让同类再现与原物消失同时成立。

~~~text
∃ (kind : Bool → Unit), ∃ (present : Bool → Prop), ∃ (cancelled : Bool → Prop), ∃ (later : Bool → Prop), PhilosophyLean.Spirit.SelfConsciousness.Satisfaction present cancelled ∧ SystemTransitions.Desire.Renewal kind cancelled later ∧ (∀ (x : Bool), cancelled x → ¬later x) ∧ ¬∃ (x : Bool), present x ∧ later x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Unit) fun (kind : Bool → Unit) => @Exists (Bool → Prop) fun (present : Bool → Prop) => @Exists (Bool → Prop) fun (cancelled : Bool → Prop) => @Exists (Bool → Prop) fun (later : Bool → Prop) => And (@PhilosophyLean.Spirit.SelfConsciousness.Satisfaction Bool present cancelled) (And (@SystemTransitions.Desire.Renewal Bool Unit kind cancelled later) (And (∀ (x : Bool), cancelled x → Not (later x)) (Not (@Exists Bool fun (x : Bool) => And (present x) (later x)))))
~~~

</details>

## V6

`SystemTransitions.Desire.scopeOfConfirmation`　[黑格尔正文第 39 行](Hegel.md#L39) · [Lean 声明与证明](../systems/Transitions.lean#L95)

若仆人算在内、作了确认却不独立，且凡算在内又作确认的都是这名仆人，则有人算在内且作确认，算在内的确认者却无一独立。

**范围**　结论限于所考察的承认关系。唯一性只约束在此关系内作确认者。

~~~text
∀ {A : Type} (counts confirms independent : A → Prop) (servant : A), counts servant → confirms servant → ¬independent servant → (∀ (x : A), counts x → confirms x → x = servant) → (∃ (x : A), counts x ∧ confirms x) ∧ ¬∃ (x : A), counts x ∧ confirms x ∧ independent x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (counts confirms independent : A → Prop) (servant : A), counts servant → confirms servant → Not (independent servant) → (∀ (x : A), counts x → confirms x → @Eq A x servant) → And (@Exists A fun (x : A) => And (counts x) (confirms x)) (Not (@Exists A fun (x : A) => And (counts x) (And (confirms x) (independent x))))
~~~

</details>

## V7

`SystemTransitions.Desire.secondWitness`　[黑格尔正文第 39 行](Hegel.md#L39) · [Lean 声明与证明](../systems/Transitions.lean#L105)

可以用两个布尔值表示两方，使 false 作确认却不独立，同时存在一个既确认又独立的主体。

**范围**　这次允许别的主体提供独立的确认。

~~~text
∃ (confirms : Bool → Prop), ∃ (independent : Bool → Prop), confirms false ∧ ¬independent false ∧ ∃ (x : Bool), confirms x ∧ independent x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (confirms : Bool → Prop) => @Exists (Bool → Prop) fun (independent : Bool → Prop) => And (confirms false) (And (Not (independent false)) (@Exists Bool fun (x : Bool) => And (confirms x) (independent x)))
~~~

</details>

## V8

`SystemTransitions.Tools.selection`　[黑格尔正文第 153 行](Hegel.md#L153) · [Lean 声明与证明](../systems/Transitions.lean#L122)

给定备选关系、使用关系、起点和目标。每个起点都能选到一个可用且凡使用都达到目标的备选项，当且仅当备选关系中有一个子关系与某一工具条件一起满足手段的各项要求。

**范围**　黑格尔《逻辑学》目的论。选取落实为一个准备关系，在一个起点可保留多个合用项。

~~~text
∀ {X : Type} (stock act : X → X → Prop) (start goal : X → Prop), SystemTransitions.Tools.CanChoose stock act start goal ↔ ∃ (prepare : X → X → Prop), ∃ (tool : X → Prop), (∀ (x y : X), prepare x y → stock x y) ∧ PhilosophyLean.HegelLogic.Means prepare act start tool goal
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (stock act : X → X → Prop) (start goal : X → Prop), Iff (@SystemTransitions.Tools.CanChoose X stock act start goal) (@Exists (X → X → Prop) fun (prepare : X → X → Prop) => @Exists (X → Prop) fun (tool : X → Prop) => And (∀ (x y : X), prepare x y → stock x y) (@PhilosophyLean.HegelLogic.Means X prepare act start tool goal))
~~~

</details>

## V9

`SystemTransitions.Tools.oneSuitable`　[黑格尔正文第 153 行](Hegel.md#L153) · [Lean 声明与证明](../systems/Transitions.lean#L138)

在两项的域中，可让每个起点都有合用的备选项，且每项都至少有一种使用结果，却找不到一个工具条件，能以整个备选关系作为准备关系而满足手段的全部要求。

**范围**　有可选取的工具，仍须分清实际选用的范围和全部库存。

~~~text
∃ (stock : Bool → Bool → Prop), ∃ (act : Bool → Bool → Prop), ∃ (start : Bool → Prop), ∃ (goal : Bool → Prop), SystemTransitions.Tools.CanChoose stock act start goal ∧ (∀ (y : Bool), ∃ (z : Bool), act y z) ∧ ¬∃ (tool : Bool → Prop), PhilosophyLean.HegelLogic.Means stock act start tool goal
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (stock : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (act : Bool → Bool → Prop) => @Exists (Bool → Prop) fun (start : Bool → Prop) => @Exists (Bool → Prop) fun (goal : Bool → Prop) => And (@SystemTransitions.Tools.CanChoose Bool stock act start goal) (And (∀ (y : Bool), @Exists Bool fun (z : Bool) => act y z) (Not (@Exists (Bool → Prop) fun (tool : Bool → Prop) => @PhilosophyLean.HegelLogic.Means Bool stock act start tool goal)))
~~~

</details>

## V10

`SystemTransitions.Witness.localJudgment`　[康德正文第 91 行](Kant.md#L91) · [Lean 声明与证明](../systems/Transitions.lean#L161)

若这名当事人和两个威胁下的行动满足 PairOfThreats，则他能在第二种威胁下拒绝，但并未预言自己会拒绝。并非对他来说凡能做的都有助益，而且第一种威胁下克制与第二种威胁下拒绝是不同的情形与行动组合。

**范围**　康德《实践理性批判》AA V 30。对行动能力的结论在第二个例子里从应当取得。

~~~text
∀ {P T A : Type} {duty can predict : P → T → A → Prop} {helps : T → A → Prop} {i : P} {first second : T} {abstain refuse : A}, SystemTransitions.Witness.PairOfThreats duty can predict helps i first second abstain refuse → can i second refuse ∧ ¬predict i second refuse ∧ (¬∀ (t : T) (a : A), can i t a → helps t a) ∧ (first, abstain) ≠ (second, refuse)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P T A : Type} {duty can predict : P → T → A → Prop} {helps : T → A → Prop} {i : P} {first second : T} {abstain refuse : A}, @SystemTransitions.Witness.PairOfThreats P T A duty can predict helps i first second abstain refuse → And (can i second refuse) (And (Not (predict i second refuse)) (And (Not (∀ (t : T) (a : A), can i t a → helps t a)) (@Ne (Prod T A) (@Prod.mk T A first abstain) (@Prod.mk T A second refuse))))
~~~

</details>

## V11

`SystemTransitions.Witness.aSecondSpeaker`　[康德正文第 91 行](Kant.md#L91) · [Lean 声明与证明](../systems/Transitions.lean#L174)

可以让人、情形和行动各取两个值。甲（false）满足从第一情形中克制到第二情形中拒绝的两例条件，而乙（true）有在第二情形中拒绝的义务，却不具备拒绝的能力。

**范围**　PairOfThreats 只给第一位说话者在此事上由应当到能够的条件。

~~~text
∃ (duty : Bool → Bool → Bool → Prop), ∃ (can : Bool → Bool → Bool → Prop), ∃ (predict : Bool → Bool → Bool → Prop), ∃ (helps : Bool → Bool → Prop), SystemTransitions.Witness.PairOfThreats duty can predict helps false false true false true ∧ duty true true true ∧ ¬can true true true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Bool → Prop) fun (duty : Bool → Bool → Bool → Prop) => @Exists (Bool → Bool → Bool → Prop) fun (can : Bool → Bool → Bool → Prop) => @Exists (Bool → Bool → Bool → Prop) fun (predict : Bool → Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (helps : Bool → Bool → Prop) => And (@SystemTransitions.Witness.PairOfThreats Bool Bool Bool duty can predict helps false false true false true) (And (duty true true true) (Not (can true true true)))
~~~

</details>

## V12

`SystemConstruction.parenthesesAtFour`　[弗雷格正文第 58 行](Frege.md#L58) · [Lean 声明与证明](../systems/Construction.lean#L10)

在自然数上可以两次选取运算 ⊕，都使 1⊕1=2、2⊕1=3、3⊕1=4。第一种有 2⊕2≠4，第二种有 2⊕2=4 但 1⊕(1⊕1)≠(1⊕1)⊕1。

**范围**　弗雷格《算术基础》§6。检验把连续加一的几条等式用到另一种括号位置时所需的条件。

~~~text
(∃ (op : Nat → Nat → Nat), 2 = op 1 1 ∧ 3 = op 2 1 ∧ 4 = op 3 1 ∧ op 2 2 ≠ 4) ∧ ∃ (op : Nat → Nat → Nat), 2 = op 1 1 ∧ 3 = op 2 1 ∧ 4 = op 3 1 ∧ op 2 2 = 4 ∧ op 1 (op 1 1) ≠ op (op 1 1) 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Exists (Nat → Nat → Nat) fun (op : Nat → Nat → Nat) => And (@Eq Nat 2 (op 1 1)) (And (@Eq Nat 3 (op 2 1)) (And (@Eq Nat 4 (op 3 1)) (@Ne Nat (op 2 2) 4)))) (@Exists (Nat → Nat → Nat) fun (op : Nat → Nat → Nat) => And (@Eq Nat 2 (op 1 1)) (And (@Eq Nat 3 (op 2 1)) (And (@Eq Nat 4 (op 3 1)) (And (@Eq Nat (op 2 2) 4) (@Ne Nat (op 1 (op 1 1)) (op (op 1 1) 1))))))
~~~

</details>

## V13

`SystemConstruction.numberAtOneClass`　[罗素正文第 233 行](Russell.md#L233) · [Lean 声明与证明](../systems/Construction.lean#L25)

给定表示关系 sat 和类 G。对每个 F，「有表示 G 的 d 且 d 所表的类同 F 等势」与「G 和 F 的数外延相等」等价，这项全称判断当且仅当 G 有表示者才成立。

**范围**　罗素以代表谈类的办法。反推只须把 F 取成 G 本身。

~~~text
∀ {D A : Type} (sat : D → A → Prop) (G : A → Prop), (∀ (F : A → Prop), PhilosophyLean.Russell.Book.ClassPred sat (fun (d : D) => PhilosophyLean.Frege.Equinumerous (sat d) F) G ↔ PhilosophyLean.Frege.numberExtension G = PhilosophyLean.Frege.numberExtension F) ↔ ∃ (d : D), PhilosophyLean.Russell.Book.Presents sat G d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D A : Type} (sat : D → A → Prop) (G : A → Prop), Iff (∀ (F : A → Prop), Iff (@PhilosophyLean.Russell.Book.ClassPred A D sat (fun (d : D) => @PhilosophyLean.Frege.Equinumerous A (sat d) F) G) (@Eq ((A → Prop) → Prop) (@PhilosophyLean.Frege.numberExtension A G) (@PhilosophyLean.Frege.numberExtension A F))) (@Exists D fun (d : D) => @PhilosophyLean.Russell.Book.Presents A D sat G d)
~~~

</details>

## V14

`SystemConstruction.allClassComparisons`　[罗素正文第 233 行](Russell.md#L233) · [Lean 声明与证明](../systems/Construction.lean#L45)

给定表示关系 sat。任意 G、F 都满足「有表示 G 的 d 且所表的类同 F 等势，当且仅当 G、F 的数外延相同」，这恰好要求每个类都有表示者。

**范围**　此处才让被表示的 G 也遍历所有类。还原条件的范围相应扩大。

~~~text
∀ {D A : Type} (sat : D → A → Prop), (∀ (G F : A → Prop), PhilosophyLean.Russell.Book.ClassPred sat (fun (d : D) => PhilosophyLean.Frege.Equinumerous (sat d) F) G ↔ PhilosophyLean.Frege.numberExtension G = PhilosophyLean.Frege.numberExtension F) ↔ PhilosophyLean.Russell.Book.Reducible sat
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D A : Type} (sat : D → A → Prop), Iff (∀ (G F : A → Prop), Iff (@PhilosophyLean.Russell.Book.ClassPred A D sat (fun (d : D) => @PhilosophyLean.Frege.Equinumerous A (sat d) F) G) (@Eq ((A → Prop) → Prop) (@PhilosophyLean.Frege.numberExtension A G) (@PhilosophyLean.Frege.numberExtension A F))) (@PhilosophyLean.Russell.Book.Reducible A D sat)
~~~

</details>

## V15

`SystemConstruction.tableUsesKeys`　[维特根斯坦正文第 83 行](Wittgenstein.md#L83) · [Lean 声明与证明](../systems/Construction.lean#L54)

若字母的相等可判定，给定种子字母、布尔检验和有限字母表，两个赋值在所列字母上逐一相同，则不论制表的初始赋值是什么，它们对所制公式都给出同一值。

**范围**　这里的表列出实际依赖的字母。没有要求两赋值在表外也相同。

~~~text
∀ {A : Type} [inst : DecidableEq A] (seed : A) (f : (A → Bool) → Bool) (keys : List A) (u v : A → Bool), (∀ (a : A), a ∈ keys → u a = v a) → ∀ (init : A → Bool), PhilosophyLean.Wittgenstein.eval u (PhilosophyLean.Tractatus.tabulate seed f keys init) = PhilosophyLean.Wittgenstein.eval v (PhilosophyLean.Tractatus.tabulate seed f keys init)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} [inst : DecidableEq A] (seed : A) (f : (A → Bool) → Bool) (keys : List A) (u v : A → Bool), (∀ (a : A), @Membership.mem A (List A) (@List.instMembership A) a keys → @Eq Bool (u a) (v a)) → ∀ (init : A → Bool), @Eq Bool (@PhilosophyLean.Wittgenstein.eval A u (@PhilosophyLean.Tractatus.tabulate A inst seed f keys init)) (@PhilosophyLean.Wittgenstein.eval A v (@PhilosophyLean.Tractatus.tabulate A inst seed f keys init))
~~~

</details>

## V16

`SystemConstruction.finiteDenialCriterion`　[维特根斯坦正文第 83 行](Wittgenstein.md#L83) · [Lean 声明与证明](../systems/Construction.lean#L73)

给定一个字母及一族公式。有一棵有限的 N 运算树在每个赋值下都表达这一族的共同否定，当且仅当有一张有限字母表，使在表上逐项相同的任意两赋值对这一共同否定给出相同真假。

**范围**　维特根斯坦《逻辑哲学论》。公式族的指标域未限为有限。形式化限定的是表示它的树。

~~~text
∀ {A I : Type}, A → ∀ (ps : I → PhilosophyLean.Wittgenstein.Formula A), (∃ (t : PhilosophyLean.Tractatus.NTree A), ∀ (w : A → Bool), PhilosophyLean.Wittgenstein.Ground (PhilosophyLean.Tractatus.readN t) w ↔ PhilosophyLean.Tractatus.jointDenial ps w) ↔ ∃ (keys : List A), ∀ (u v : A → Bool), (∀ (i : A), i ∈ keys → u i = v i) → (PhilosophyLean.Tractatus.jointDenial ps u ↔ PhilosophyLean.Tractatus.jointDenial ps v)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A I : Type}, A → ∀ (ps : I → PhilosophyLean.Wittgenstein.Formula A), Iff (@Exists (PhilosophyLean.Tractatus.NTree A) fun (t : PhilosophyLean.Tractatus.NTree A) => ∀ (w : A → Bool), Iff (@PhilosophyLean.Wittgenstein.Ground A (@PhilosophyLean.Tractatus.readN A t) w) (@PhilosophyLean.Tractatus.jointDenial A I ps w)) (@Exists (List A) fun (keys : List A) => ∀ (u v : A → Bool), (∀ (i : A), @Membership.mem A (List A) (@List.instMembership A) i keys → @Eq Bool (u i) (v i)) → Iff (@PhilosophyLean.Tractatus.jointDenial A I ps u) (@PhilosophyLean.Tractatus.jointDenial A I ps v))
~~~

</details>

## V17

`SystemConstruction.bodyRole`　[卡尔纳普正文第 87 行](Carnap.md#L87) · [Lean 声明与证明](../systems/Construction.lean#L104)

给定各套图与同一底图的关系同构，每套图各指定一具身体。存在对配准类的判准能从每一项的配准类恰好认出该项是不是本图指定的身体，当且仅当任意两图所指定的身体彼此配准。

**范围**　卡尔纳普《构造》§§146–149。图上的第一人称位置由各图先给。后件要求这些位置都落到同一个物理对象上。

~~~text
∀ {I A B : Type} {base : PhilosophyLean.Aufbau.Rel B} {branches : I → PhilosophyLean.Aufbau.Rel A} (charts : (i : I) → PhilosophyLean.Carnap.RelationIso base (branches i)) (body : I → A), (∃ (F : PhilosophyLean.Aufbau.ClassOf (PhilosophyLean.Aufbau.ClassOf (I × A))), ∀ (p : I × A), p.snd = body p.fst ↔ F (PhilosophyLean.AufbauOthers.align charts p)) ↔ ∀ (i j : I), PhilosophyLean.AufbauOthers.align charts (i, body i) (j, body j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I A B : Type} {base : PhilosophyLean.Aufbau.Rel B} {branches : I → PhilosophyLean.Aufbau.Rel A} (charts : (i : I) → @PhilosophyLean.Carnap.RelationIso B A base (branches i)) (body : I → A), Iff (@Exists (PhilosophyLean.Aufbau.ClassOf (PhilosophyLean.Aufbau.ClassOf (Prod I A))) fun (F : PhilosophyLean.Aufbau.ClassOf (PhilosophyLean.Aufbau.ClassOf (Prod I A))) => ∀ (p : Prod I A), Iff (@Eq A (@Prod.snd I A p) (body (@Prod.fst I A p))) (F (@PhilosophyLean.AufbauOthers.align A B I base (fun (i : I) => branches i) charts p))) (∀ (i j : I), @PhilosophyLean.AufbauOthers.align A B I base (fun (i : I) => branches i) charts (@Prod.mk I A i (body i)) (@Prod.mk I A j (body j)))
~~~

</details>

## V18

`SystemPractice.Speech.oldRuleImpossible`　[麦克法兰正文第 93 行](MacFarlane.md#L93) · [Lean 声明与证明](../systems/Practice.lean#L14)

「对任意两个命题 a、r，都同时有 a 不成立且 r 不成立」不能成立。

**范围**　麦克法兰的撤回。把一项断言的后效代成任意义务、任意依赖资格，原有前提就不可能满足。

~~~text
¬∀ (a r : Prop), PhilosophyLean.Assessment.Retraction.EffectsUndone a r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (∀ (a r : Prop), PhilosophyLean.Assessment.Retraction.EffectsUndone a r)
~~~

</details>

## V19

`SystemPractice.Speech.oneAct`　[麦克法兰正文第 3 行](MacFarlane.md#L3) · [麦克法兰正文第 93 行](MacFarlane.md#L93) · [Lean 声明与证明](../systems/Practice.lean#L38)

从任意记录撤回行动 i 后，与 i 相连的答辩责任和凭它行事的资格均告解除。先前是否已被人依据的记录保持原样，对每项不同于 i 的行动，承诺、答辩责任和依赖资格各自保持。

**范围**　按断言行动的编号撤回，同内容的另一项行动也有独立编号。

~~~text
∀ {Act : Type} (r : SystemPractice.Speech.Record Act) (i : Act), let s := SystemPractice.Speech.withdraw r i; PhilosophyLean.Assessment.Retraction.EffectsUndone (s.answers i) (s.authority i) ∧ s.reliedBefore = r.reliedBefore ∧ ∀ (j : Act), j ≠ i → (s.stands j ↔ r.stands j) ∧ (s.answers j ↔ r.answers j) ∧ (s.authority j ↔ r.authority j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Act : Type} (r : SystemPractice.Speech.Record Act) (i : Act), let s := @SystemPractice.Speech.withdraw Act r i; And (PhilosophyLean.Assessment.Retraction.EffectsUndone (@SystemPractice.Speech.Record.answers Act s i) (@SystemPractice.Speech.Record.authority Act s i)) (And (@Eq (Act → Prop) (@SystemPractice.Speech.Record.reliedBefore Act s) (@SystemPractice.Speech.Record.reliedBefore Act r)) (∀ (j : Act), @Ne Act j i → And (Iff (@SystemPractice.Speech.Record.stands Act s j) (@SystemPractice.Speech.Record.stands Act r j)) (And (Iff (@SystemPractice.Speech.Record.answers Act s j) (@SystemPractice.Speech.Record.answers Act r j)) (Iff (@SystemPractice.Speech.Record.authority Act s j) (@SystemPractice.Speech.Record.authority Act r j)))))
~~~

</details>

## V20

`SystemPractice.Speech.stillStanding`　[麦克法兰正文第 93 行](MacFarlane.md#L93) · [Lean 声明与证明](../systems/Practice.lean#L53)

若第 i 项承诺还在，p 在使用处 u 据 u 评为真、据 a 评为假，则按 u 评不要求撤回，按 a 评要求撤回。撤去第 i 项后，按 a 评也不再要求撤回这一项。

**范围**　两次评估保持同一使用处，最后一步改变承诺的存续状态。

~~~text
∀ {Act C : Type} (r : SystemPractice.Speech.Record Act) (i : Act) (p : PhilosophyLean.Assessment.Claim C) (u a : C), r.stands i → p u u → ¬p u a → ¬PhilosophyLean.Assessment.Retraction.Required p (r.stands i) u u ∧ PhilosophyLean.Assessment.Retraction.Required p (r.stands i) u a ∧ ¬PhilosophyLean.Assessment.Retraction.Required p ((SystemPractice.Speech.withdraw r i).stands i) u a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Act C : Type} (r : SystemPractice.Speech.Record Act) (i : Act) (p : PhilosophyLean.Assessment.Claim C) (u a : C), @SystemPractice.Speech.Record.stands Act r i → p u u → Not (p u a) → And (Not (@PhilosophyLean.Assessment.Retraction.Required C p (@SystemPractice.Speech.Record.stands Act r i) u u)) (And (@PhilosophyLean.Assessment.Retraction.Required C p (@SystemPractice.Speech.Record.stands Act r i) u a) (Not (@PhilosophyLean.Assessment.Retraction.Required C p (@SystemPractice.Speech.Record.stands Act (@SystemPractice.Speech.withdraw Act r i) i) u a)))
~~~

</details>

## V21

`SystemPractice.Speech.twoLiveActs`　[麦克法兰正文第 93 行](MacFarlane.md#L93) · [Lean 声明与证明](../systems/Practice.lean#L59)

以自然数编号，可以有记录和一项主张，使第零项承诺在撤回前有效，该主张在使用处零据零评为真、据一评为假。撤回第零项后仍有它先前被人依据的记录，第一项仍有答辩责任和依赖资格。

**范围**　这条存在命题明列保留的记录，不要求两项断言谈同一内容。

~~~text
∃ (r : SystemPractice.Speech.Record Nat), ∃ (p : PhilosophyLean.Assessment.Claim Nat), r.stands 0 ∧ p 0 0 ∧ ¬p 0 1 ∧ (SystemPractice.Speech.withdraw r 0).reliedBefore 0 ∧ (SystemPractice.Speech.withdraw r 0).answers 1 ∧ (SystemPractice.Speech.withdraw r 0).authority 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (SystemPractice.Speech.Record Nat) fun (r : SystemPractice.Speech.Record Nat) => @Exists (PhilosophyLean.Assessment.Claim Nat) fun (p : PhilosophyLean.Assessment.Claim Nat) => And (@SystemPractice.Speech.Record.stands Nat r 0) (And (p 0 0) (And (Not (p 0 1)) (And (@SystemPractice.Speech.Record.reliedBefore Nat (@SystemPractice.Speech.withdraw Nat r 0) 0) (And (@SystemPractice.Speech.Record.answers Nat (@SystemPractice.Speech.withdraw Nat r 0) 1) (@SystemPractice.Speech.Record.authority Nat (@SystemPractice.Speech.withdraw Nat r 0) 1)))))
~~~

</details>

## V22

`SystemPractice.Reporting.lightMatters`　[布兰顿正文第 125 行](Brandom.md#L125) · [Lean 声明与证明](../systems/Practice.lean#L74)

若日光下的回答与是否绿色逐项相符，且有一次在日光之外回答绿色而实际并非绿色，则这套以回答为反应及认可、处于理由关系中的报告记录，限在日光下是可靠的，通看全部情形却不可靠。

**范围**　布兰顿转述塞拉斯的领带店例。这里只检验反应与颜色符合的范围。

~~~text
∀ {X : Type} (day green answer : X → Prop), (∀ (x : X), day x → (answer x ↔ green x)) → (∃ (x : X), ¬day x ∧ answer x ∧ ¬green x) → (PhilosophyLean.Brandom.reliable { soundsRed := fun (x : { x : X // day x }) => answer x.val, inReasons := True, endorses := fun (x : { x : X // day x }) => answer x.val } fun (x : { x : X // day x }) => green x.val) ∧ ¬PhilosophyLean.Brandom.reliable { soundsRed := answer, inReasons := True, endorses := answer } green
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (day green answer : X → Prop), (∀ (x : X), day x → Iff (answer x) (green x)) → (@Exists X fun (x : X) => And (Not (day x)) (And (answer x) (Not (green x)))) → And (@PhilosophyLean.Brandom.reliable (@Subtype X fun (x : X) => day x) (@PhilosophyLean.Brandom.Reporter.mk (@Subtype X fun (x : X) => day x) (fun (x : @Subtype X fun (x : X) => day x) => answer (@Subtype.val X (fun (x : X) => day x) x)) True fun (x : @Subtype X fun (x : X) => day x) => answer (@Subtype.val X (fun (x : X) => day x) x)) fun (x : @Subtype X fun (x : X) => day x) => green (@Subtype.val X (fun (x : X) => day x) x)) (Not (@PhilosophyLean.Brandom.reliable X (@PhilosophyLean.Brandom.Reporter.mk X answer True answer) green))
~~~

</details>

## V23

`SystemPractice.Reporting.shopRestriction`　[布兰顿正文第 125 行](Brandom.md#L125) · [Lean 声明与证明](../systems/Practice.lean#L84)

在四个布尔对表示的情形中，可安排日光、绿色和回答，使日光下既有答绿又有不答绿的例子。以回答为反应及认可、处于理由关系中的报告记录，对绿色的识别限于日光就可靠，考察全部情形就不可靠。

**范围**　给日光范围内的正反反应各留一个见证。

~~~text
∃ (day : Bool × Bool → Prop), ∃ (green : Bool × Bool → Prop), ∃ (answer : Bool × Bool → Prop), (∃ (x : Bool × Bool), day x ∧ answer x) ∧ (∃ (y : Bool × Bool), day y ∧ ¬answer y) ∧ (PhilosophyLean.Brandom.reliable { soundsRed := fun (x : { x : Bool × Bool // day x }) => answer x.val, inReasons := True, endorses := fun (x : { x : Bool × Bool // day x }) => answer x.val } fun (x : { x : Bool × Bool // day x }) => green x.val) ∧ ¬PhilosophyLean.Brandom.reliable { soundsRed := answer, inReasons := True, endorses := answer } green
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Prod Bool Bool → Prop) fun (day : Prod Bool Bool → Prop) => @Exists (Prod Bool Bool → Prop) fun (green : Prod Bool Bool → Prop) => @Exists (Prod Bool Bool → Prop) fun (answer : Prod Bool Bool → Prop) => And (@Exists (Prod Bool Bool) fun (x : Prod Bool Bool) => And (day x) (answer x)) (And (@Exists (Prod Bool Bool) fun (y : Prod Bool Bool) => And (day y) (Not (answer y))) (And (@PhilosophyLean.Brandom.reliable (@Subtype (Prod Bool Bool) fun (x : Prod Bool Bool) => day x) (@PhilosophyLean.Brandom.Reporter.mk (@Subtype (Prod Bool Bool) fun (x : Prod Bool Bool) => day x) (fun (x : @Subtype (Prod Bool Bool) fun (x : Prod Bool Bool) => day x) => answer (@Subtype.val (Prod Bool Bool) (fun (x : Prod Bool Bool) => day x) x)) True fun (x : @Subtype (Prod Bool Bool) fun (x : Prod Bool Bool) => day x) => answer (@Subtype.val (Prod Bool Bool) (fun (x : Prod Bool Bool) => day x) x)) fun (x : @Subtype (Prod Bool Bool) fun (x : Prod Bool Bool) => day x) => green (@Subtype.val (Prod Bool Bool) (fun (x : Prod Bool Bool) => day x) x)) (Not (@PhilosophyLean.Brandom.reliable (Prod Bool Bool) (@PhilosophyLean.Brandom.Reporter.mk (Prod Bool Bool) answer True answer) green))))
~~~

</details>

## V24

`SystemPractice.Alternatives.matchMatters`　[维勒曼正文第 3 行](Velleman.md#L3) · [维勒曼正文第 147 行](Velleman.md#L147) · [Lean 声明与证明](../systems/Practice.lean#L98)

设同一选择框架中的偏好不允许反向偏好，a、b 都可选，a 优先于 b。若有一个映射交换 a 和 b，则把框架与自身按原项相配不会有正面冲突，按该映射相配就有正面冲突。

**范围**　维勒曼跨群体的选择。映射只要求对指定两项作交换。

~~~text
∀ {A : Type} (f : PhilosophyLean.Velleman.Frame A), (∀ (a b : A), f.prefer a b → ¬f.prefer b a) → ∀ (perm : A → A) (a b : A), f.available a → f.available b → f.prefer a b → perm a = b → perm b = a → ¬PhilosophyLean.Velleman.Clash f f Eq ∧ PhilosophyLean.Velleman.Clash f f fun (x y : A) => perm x = y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (f : PhilosophyLean.Velleman.Frame A), (∀ (a b : A), @PhilosophyLean.Velleman.Frame.prefer A f a b → Not (@PhilosophyLean.Velleman.Frame.prefer A f b a)) → ∀ (perm : A → A) (a b : A), @PhilosophyLean.Velleman.Frame.available A f a → @PhilosophyLean.Velleman.Frame.available A f b → @PhilosophyLean.Velleman.Frame.prefer A f a b → @Eq A (perm a) b → @Eq A (perm b) a → And (Not (@PhilosophyLean.Velleman.Clash A A f f (@Eq A))) (@PhilosophyLean.Velleman.Clash A A f f fun (x y : A) => @Eq A (perm x) y)
~~~

</details>

## V25

`SystemPractice.Alternatives.oppositePair`　[维勒曼正文第 147 行](Velleman.md#L147) · [Lean 声明与证明](../systems/Practice.lean#L112)

可取一个以自然数为项的框架，使自身按相同项配对时没有正面冲突，而按自然数减法 y=1−x 配对时有。对每个可选的 x，1−x 也可选，再换一次又得 x。

**范围**　这一有限安排检验同一框架上两种配对的后果。只在可选项上要求换两次复原。

~~~text
∃ (f : PhilosophyLean.Velleman.Frame Nat), ¬PhilosophyLean.Velleman.Clash f f Eq ∧ (PhilosophyLean.Velleman.Clash f f fun (x y : Nat) => Nat.succ 0 - x = y) ∧ ∀ (x : Nat), f.available x → f.available (1 - x) ∧ 1 - (1 - x) = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.Velleman.Frame Nat) fun (f : PhilosophyLean.Velleman.Frame Nat) => And (Not (@PhilosophyLean.Velleman.Clash Nat Nat f f (@Eq Nat))) (And (@PhilosophyLean.Velleman.Clash Nat Nat f f fun (x y : Nat) => @Eq Nat (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) (Nat.succ 0) x) y) (∀ (x : Nat), @PhilosophyLean.Velleman.Frame.available Nat f x → And (@PhilosophyLean.Velleman.Frame.available Nat f (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 1 x)) (@Eq Nat (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 1 (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) 1 x)) x)))
~~~

</details>

## V26

`SystemPractice.Inquiry.extraQuestion`　[韦瑟森正文第 187 行](Weatherson.md#L187) · [Lean 声明与证明](../systems/Practice.lean#L132)

把 q 也列为必问的问题后，p 对所有当前或必问的问题免于风险，当且仅当 p 在原来免于这类风险，且 q 对 p 不构成风险。

**范围**　韦瑟森谈实际在考虑和应当考虑的问题。这里只增列 q，原有问题和风险关系不变。

~~~text
∀ {Q P : Type} (i : PhilosophyLean.Weatherson.Inquiry Q P) (p : P) (q : Q), PhilosophyLean.Weatherson.Immune (SystemPractice.Inquiry.requireOne i q) p ↔ PhilosophyLean.Weatherson.Immune i p ∧ ¬i.risky q p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Q P : Type} (i : PhilosophyLean.Weatherson.Inquiry Q P) (p : P) (q : Q), Iff (@PhilosophyLean.Weatherson.Immune Q P (@SystemPractice.Inquiry.requireOne Q P i q) p) (And (@PhilosophyLean.Weatherson.Immune Q P i p) (Not (@PhilosophyLean.Weatherson.Inquiry.risky Q P i q p)))
~~~

</details>

## V27

`SystemPractice.Inquiry.neglectedQuestion`　[韦瑟森正文第 187 行](Weatherson.md#L187) · [Lean 声明与证明](../systems/Practice.lean#L148)

可以用自然数标问题，只给一个命题。零号问题在当前或必问之列，一号问题未被实际考虑。这个命题原先免于风险，增列一号为必问后失去这种豁免。

**范围**　分别记录实际兴趣与要求。此例的变化发生在必问范围。

~~~text
∃ (i : PhilosophyLean.Weatherson.Inquiry Nat Unit), PhilosophyLean.Weatherson.Live i 0 ∧ ¬i.active 1 ∧ PhilosophyLean.Weatherson.Immune i () ∧ ¬PhilosophyLean.Weatherson.Immune (SystemPractice.Inquiry.requireOne i 1) ()
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.Weatherson.Inquiry Nat Unit) fun (i : PhilosophyLean.Weatherson.Inquiry Nat Unit) => And (@PhilosophyLean.Weatherson.Live Nat Unit i 0) (And (Not (@PhilosophyLean.Weatherson.Inquiry.active Nat Unit i 1)) (And (@PhilosophyLean.Weatherson.Immune Nat Unit i Unit.unit) (Not (@PhilosophyLean.Weatherson.Immune Nat Unit (@SystemPractice.Inquiry.requireOne Nat Unit i 1) Unit.unit))))
~~~

</details>

## V28

`SystemPractice.Inquiry.forgetReasons`　[韦瑟森正文第 173 行](Weatherson.md#L173) · [Lean 声明与证明](../systems/Practice.lean#L191)

若对每个感兴趣的问题，直接回答与假定 p 后回答的结果相同，除了给定的那项理由，其他理由在辩护和实际促成回答两方面也逐项相符，那么只取回答结果时，所有感兴趣的问题在两种问法下答案相同。

**范围**　在日期例中可分别追踪回答、辩护和动机。删去后两项只保留所答内容。

~~~text
∀ {Q W A G : Type} (d : PhilosophyLean.Weatherson.Dispositions Q W (SystemPractice.Inquiry.Report A G)) (p : W → Prop) (given : G), SystemPractice.Inquiry.SameAnswers d p given → PhilosophyLean.Weatherson.RCQ (SystemPractice.Inquiry.results d) p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Q W A G : Type} (d : PhilosophyLean.Weatherson.Dispositions Q W (SystemPractice.Inquiry.Report A G)) (p : W → Prop) (given : G), @SystemPractice.Inquiry.SameAnswers Q W A G d p given → @PhilosophyLean.Weatherson.RCQ Q W A (@SystemPractice.Inquiry.results Q W A G d) p
~~~

</details>

## V29

`SystemPractice.Inquiry.sameNumeral`　[韦瑟森正文第 173 行](Weatherson.md#L173) · [Lean 声明与证明](../systems/Practice.lean#L197)

可以只有一个问题、一个情形，报告以自然数为结果，用两个布尔值标记理由。问题受关注，p 满足 Given 条件，两种问法结果相同。日期 false 在直接回答中既是辩护又是动机，在假定 p 后均不再充当这两种理由。其余辩护相符，但除日期外还要求动机也相符的 SameAnswers 不成立。

**范围**　严格保留 Given 的列条件。动机与辩护各用一组理由表示。

~~~text
∃ (d : PhilosophyLean.Weatherson.Dispositions Unit Unit (SystemPractice.Inquiry.Report Nat Bool)), ∃ (p : Unit → Prop), d.interested () ∧ PhilosophyLean.Weatherson.Given d p ∧ PhilosophyLean.Weatherson.RCQ (SystemPractice.Inquiry.results d) p ∧ SystemPractice.Inquiry.UsesDate false (d.plain ()) (d.supposing p ()) ∧ (∀ (g : Bool), g ≠ false → ((d.plain ()).justifies g ↔ (d.supposing p ()).justifies g)) ∧ ¬SystemPractice.Inquiry.SameAnswers d p false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.Weatherson.Dispositions Unit Unit (SystemPractice.Inquiry.Report Nat Bool)) fun (d : PhilosophyLean.Weatherson.Dispositions Unit Unit (SystemPractice.Inquiry.Report Nat Bool)) => @Exists (Unit → Prop) fun (p : Unit → Prop) => And (@PhilosophyLean.Weatherson.Dispositions.interested Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d Unit.unit) (And (@PhilosophyLean.Weatherson.Given Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d p) (And (@PhilosophyLean.Weatherson.RCQ Unit Unit Nat (@SystemPractice.Inquiry.results Unit Unit Nat Bool d) p) (And (@SystemPractice.Inquiry.UsesDate Nat Bool false (@PhilosophyLean.Weatherson.Dispositions.plain Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d Unit.unit) (@PhilosophyLean.Weatherson.Dispositions.supposing Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d p Unit.unit)) (And (∀ (g : Bool), @Ne Bool g false → Iff (@SystemPractice.Inquiry.Report.justifies Nat Bool (@PhilosophyLean.Weatherson.Dispositions.plain Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d Unit.unit) g) (@SystemPractice.Inquiry.Report.justifies Nat Bool (@PhilosophyLean.Weatherson.Dispositions.supposing Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d p Unit.unit) g)) (Not (@SystemPractice.Inquiry.SameAnswers Unit Unit Nat Bool d p false))))))
~~~

</details>

## V30

`SystemPractice.Inquiry.dateSupplied`　[韦瑟森正文第 173 行](Weatherson.md#L173) · [Lean 声明与证明](../systems/Practice.lean#L213)

在只有一个问题和一个情形的模型中，可以有一个受关注的问题，使日期 false 在直接回答中既作辩护又作动机，在假定 p 后均不再作理由。回答的自然数结果相同，其余各项辩护和动机仍相符，比较整份报告时 RCQ 却不成立。

**范围**　把题面已经给出的日期扣除之后再比较理由，结果同要求报告逐项完全相同有别。

~~~text
∃ (d : PhilosophyLean.Weatherson.Dispositions Unit Unit (SystemPractice.Inquiry.Report Nat Bool)), ∃ (p : Unit → Prop), d.interested () ∧ SystemPractice.Inquiry.UsesDate false (d.plain ()) (d.supposing p ()) ∧ SystemPractice.Inquiry.SameAnswers d p false ∧ ¬PhilosophyLean.Weatherson.RCQ d p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.Weatherson.Dispositions Unit Unit (SystemPractice.Inquiry.Report Nat Bool)) fun (d : PhilosophyLean.Weatherson.Dispositions Unit Unit (SystemPractice.Inquiry.Report Nat Bool)) => @Exists (Unit → Prop) fun (p : Unit → Prop) => And (@PhilosophyLean.Weatherson.Dispositions.interested Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d Unit.unit) (And (@SystemPractice.Inquiry.UsesDate Nat Bool false (@PhilosophyLean.Weatherson.Dispositions.plain Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d Unit.unit) (@PhilosophyLean.Weatherson.Dispositions.supposing Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d p Unit.unit)) (And (@SystemPractice.Inquiry.SameAnswers Unit Unit Nat Bool d p false) (Not (@PhilosophyLean.Weatherson.RCQ Unit Unit (SystemPractice.Inquiry.Report Nat Bool) d p))))
~~~

</details>

## V31

`SystemChapters.respectsOfKnowledge`　[斯宾诺莎正文第 83 行](Spinoza.md#L83) · [Lean 声明与证明](../systems/ChapterTests.lean#L12)

设情感都有肯定内容，单就真实不能消除肯定内容，若单就真实能制约就须能消除，且凭力量制约须自身是情感、与所制约者相反且更强。则对任何认识 k 和情感 f，单就真实 k 不能制约 f。若凭力量能制约 f，两种考察方面必有别，且 k 是与 f 相反而更强的情感。

**范围**　斯宾诺莎《伦理学》IV 命题 1、7、8、14。用同一个 k 分别考察两个方面。强度条件只用于必要方向。

~~~text
∀ {F R : Type} (affect positive : F → Prop) (removes restrains : R → F → F → Prop) (stronger opposed : F → F → Prop) (truth force : R), (∀ (f : F), affect f → positive f) → (∀ (k f : F), positive f → ¬removes truth k f) → (∀ (k f : F), restrains truth k f → removes truth k f) → (∀ (k f : F), restrains force k f → affect k ∧ opposed k f ∧ stronger k f) → ∀ (k f : F), affect f → ¬restrains truth k f ∧ (restrains force k f → truth ≠ force ∧ affect k ∧ opposed k f ∧ stronger k f)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {F R : Type} (affect positive : F → Prop) (removes restrains : R → F → F → Prop) (stronger opposed : F → F → Prop) (truth force : R), (∀ (f : F), affect f → positive f) → (∀ (k f : F), positive f → Not (removes truth k f)) → (∀ (k f : F), restrains truth k f → removes truth k f) → (∀ (k f : F), restrains force k f → And (affect k) (And (opposed k f) (stronger k f))) → ∀ (k f : F), affect f → And (Not (restrains truth k f)) (restrains force k f → And (@Ne R truth force) (And (affect k) (And (opposed k f) (stronger k f))))
~~~

</details>

## V32

`SystemChapters.oneCognition`　[斯宾诺莎正文第 83 行](Spinoza.md#L83) · [Lean 声明与证明](../systems/ChapterTests.lean#L35)

以自然数标各项，可以让情感都有肯定内容，真实不能消除肯定内容，凭真实制约须能消除，凭力量制约须自身是相反且数值更大的情感。同时存在正确的 k 和情感 f，k 自身也是情感，单就真实不能制约 f，凭力量却能制约 f。

**范围**　同一认识在两方面的条件可以同时满足。这里用自然数的大小记强度。

~~~text
∃ (k : Nat), ∃ (f : Nat), ∃ (correct : Nat → Prop), ∃ (affect : Nat → Prop), ∃ (positive : Nat → Prop), ∃ (removes : SystemChapters.Respect → Nat → Nat → Prop), ∃ (restrains : SystemChapters.Respect → Nat → Nat → Prop), ∃ (opposed : Nat → Nat → Prop), (∀ (x : Nat), affect x → positive x) ∧ (∀ (x y : Nat), positive y → ¬removes SystemChapters.Respect.truth x y) ∧ (∀ (x y : Nat), restrains SystemChapters.Respect.truth x y → removes SystemChapters.Respect.truth x y) ∧ (∀ (x y : Nat), restrains SystemChapters.Respect.force x y → affect x ∧ opposed x y ∧ x > y) ∧ correct k ∧ affect k ∧ affect f ∧ ¬restrains SystemChapters.Respect.truth k f ∧ restrains SystemChapters.Respect.force k f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists Nat fun (k : Nat) => @Exists Nat fun (f : Nat) => @Exists (Nat → Prop) fun (correct : Nat → Prop) => @Exists (Nat → Prop) fun (affect : Nat → Prop) => @Exists (Nat → Prop) fun (positive : Nat → Prop) => @Exists (SystemChapters.Respect → Nat → Nat → Prop) fun (removes : SystemChapters.Respect → Nat → Nat → Prop) => @Exists (SystemChapters.Respect → Nat → Nat → Prop) fun (restrains : SystemChapters.Respect → Nat → Nat → Prop) => @Exists (Nat → Nat → Prop) fun (opposed : Nat → Nat → Prop) => And (∀ (x : Nat), affect x → positive x) (And (∀ (x y : Nat), positive y → Not (removes SystemChapters.Respect.truth x y)) (And (∀ (x y : Nat), restrains SystemChapters.Respect.truth x y → removes SystemChapters.Respect.truth x y) (And (∀ (x y : Nat), restrains SystemChapters.Respect.force x y → And (affect x) (And (opposed x y) (@GT.gt Nat instLTNat x y))) (And (correct k) (And (affect k) (And (affect f) (And (Not (restrains SystemChapters.Respect.truth k f)) (restrains SystemChapters.Respect.force k f))))))))
~~~

</details>

## V33

`SystemChapters.finiteLists`　[莱布尼茨正文第 19 行](Leibniz.md#L19) · [Lean 声明与证明](../systems/ChapterTests.lean#L57)

给性质和对象各用自然数编号，可以使每个异于零的对象都缺少零所具有的一项性质。对任一有限性质表，仍有异于零的对象具备表上零所有的性质。却没有异于零的对象具备零的一切性质。

**范围**　莱布尼茨的个体区别。有限清单给定后才找另一个对象，见证可以随表改变。

~~~text
∃ (has : Nat → Nat → Prop), (∀ (y : Nat), y ≠ 0 → ∃ (k : Nat), has k 0 ∧ ¬has k y) ∧ (∀ (ks : List Nat), ∃ (y : Nat), y ≠ 0 ∧ ∀ (k : Nat), k ∈ ks → has k 0 → has k y) ∧ ¬∃ (y : Nat), y ≠ 0 ∧ ∀ (k : Nat), has k 0 → has k y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (has : Nat → Nat → Prop) => And (∀ (y : Nat), @Ne Nat y 0 → @Exists Nat fun (k : Nat) => And (has k 0) (Not (has k y))) (And (∀ (ks : List Nat), @Exists Nat fun (y : Nat) => And (@Ne Nat y 0) (∀ (k : Nat), @Membership.mem Nat (List Nat) (@List.instMembership Nat) k ks → has k 0 → has k y)) (Not (@Exists Nat fun (y : Nat) => And (@Ne Nat y 0) (∀ (k : Nat), has k 0 → has k y))))
~~~

</details>

## V34

`SystemChapters.localNovelty`　[胡塞尔正文第 69 行](Husserl.md#L69) · [Lean 声明与证明](../systems/ChapterTests.lean#L81)

可以取两个位置、两个侧面来安排显现、视域和可到达性。视域中的侧面尚未显现，每一位置都能到达另一位置看见自己视域中的某一侧面。每走两步即回原位，每一步相连的两位置合起来已显现所有侧面。

**范围**　胡塞尔的换位。局部可以不断有新显现，这个例子的侧面总数仍有限。

~~~text
∃ (shown : Bool → Bool → Prop), ∃ (horizon : Bool → Bool → Prop), ∃ (accessible : Bool → Bool → Prop), (∀ (a s : Bool), horizon a s → ¬shown a s) ∧ (∀ (a : Bool), ∃ (b : Bool), ∃ (s : Bool), accessible a b ∧ horizon a s ∧ shown b s) ∧ (∀ (a b c : Bool), accessible a b → accessible b c → c = a) ∧ ∀ (a b : Bool), accessible a b → ∀ (s : Bool), shown a s ∨ shown b s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (shown : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (horizon : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (accessible : Bool → Bool → Prop) => And (∀ (a s : Bool), horizon a s → Not (shown a s)) (And (∀ (a : Bool), @Exists Bool fun (b : Bool) => @Exists Bool fun (s : Bool) => And (accessible a b) (And (horizon a s) (shown b s))) (And (∀ (a b c : Bool), accessible a b → accessible b c → @Eq Bool c a) (∀ (a b : Bool), accessible a b → ∀ (s : Bool), Or (shown a s) (shown b s))))
~~~

</details>

## V35

`SystemChapters.changingSellers`　[马克思正文第 146 行](Marx.md#L146) · [Lean 声明与证明](../systems/ChapterTests.lean#L96)

可用自然数记时期和人。初期有人能处置自己的劳动力而不能独立取得生产条件。有这样的人则下期仍有，且每期确有。每个处于这一地位的人下一期都已取得生产条件，没有谁每期都处于这一地位。

**范围**　马克思《资本论》第一卷论再生产。此例改变占据这一地位的人，只检验各期的存在量词。

~~~text
∃ (disposal : Nat → Nat → Prop), ∃ (access : Nat → Nat → Prop), (∃ (x : Nat), disposal 0 x ∧ ¬access 0 x) ∧ (∀ (t x : Nat), disposal t x → ¬access t x → ∃ (y : Nat), disposal (t + 1) y ∧ ¬access (t + 1) y) ∧ (∀ (t : Nat), ∃ (x : Nat), disposal t x ∧ ¬access t x) ∧ (∀ (t x : Nat), disposal t x → ¬access t x → access (t + 1) x) ∧ ¬∃ (x : Nat), ∀ (t : Nat), disposal t x ∧ ¬access t x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (disposal : Nat → Nat → Prop) => @Exists (Nat → Nat → Prop) fun (access : Nat → Nat → Prop) => And (@Exists Nat fun (x : Nat) => And (disposal 0 x) (Not (access 0 x))) (And (∀ (t x : Nat), disposal t x → Not (access t x) → @Exists Nat fun (y : Nat) => And (disposal (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) t 1) y) (Not (access (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) t 1) y))) (And (∀ (t : Nat), @Exists Nat fun (x : Nat) => And (disposal t x) (Not (access t x))) (And (∀ (t x : Nat), disposal t x → Not (access t x) → access (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) t 1) x) (Not (@Exists Nat fun (x : Nat) => ∀ (t : Nat), And (disposal t x) (Not (access t x)))))))
~~~

</details>

## V36

`Roundtrip.Leibniz.millWithoutLocalization`　[莱布尼茨 LBN-012](../../catalog/texts/Leibniz.md#lbn-012) · [Lean 声明与证明](../chapters/Leibniz.lean#L163)

可以安排 M、S 和只有一个待查项的解释条件 E，使「在单纯实体中寻求解释或有机械解释」成立，所查各项均不能解释，机械解释 M 仍成立，前一选项 S 却不成立。

**范围**　《单子论》§17。此项删去由机械解释推出至少能查到一项解释者的前提。

~~~text
∃ (M : Prop), ∃ (S : Prop), ∃ (E : Unit → Prop), (S ∨ M) ∧ (∀ (p : Unit), ¬E p) ∧ M ∧ ¬S
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists Prop fun (M : Prop) => @Exists Prop fun (S : Prop) => @Exists (Unit → Prop) fun (E : Unit → Prop) => And (Or S M) (And (∀ (p : Unit), Not (E p)) (And M (Not S)))
~~~

</details>

## V37

`Roundtrip.Leibniz.mistakenTestimony`　[莱布尼茨 LBN-007](../../catalog/texts/Leibniz.md#lbn-007) · [Lean 声明与证明](../chapters/Leibniz.lean#L93)

在两项的布尔域上可有一套证言关系，使 false 到 true 有有限证言链，但按恒等映射归属时，首尾并非同一人。

**范围**　把证言连接起来不等于另行保证每一环的归属都正确。

~~~text
∃ (T : Bool → Bool → Prop), Roundtrip.Leibniz.Chain T false true ∧ id false ≠ id true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (T : Bool → Bool → Prop) => And (@Roundtrip.Leibniz.Chain Bool T false true) (@Ne Bool (@id Bool false) (@id Bool true))
~~~

</details>

## V38

`Roundtrip.Leibniz.tiedPlans`　[莱布尼茨 LBN-008](../../catalog/texts/Leibniz.md#lbn-008) · [Lean 声明与证明](../chapters/Leibniz.lean#L113)

可给两个布尔值表示的世界评定自然数等级，使 true 和 false 都不低于任意世界而彼此不同。

**范围**　以数值不低于任何一项来读最优，检验同分情形。

~~~text
∃ (q : Bool → Nat), (∀ (w : Bool), q w ≤ q true) ∧ (∀ (w : Bool), q w ≤ q false) ∧ true ≠ false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Nat) fun (q : Bool → Nat) => And (∀ (w : Bool), @LE.le Nat instLENat (q w) (q true)) (And (∀ (w : Bool), @LE.le Nat instLENat (q w) (q false)) (@Ne Bool true false))
~~~

</details>

## V39

`Roundtrip.Leibniz.unobservedNext`　[莱布尼茨 LBN-006](../../catalog/texts/Leibniz.md#lbn-006) · [Lean 声明与证明](../chapters/Leibniz.lean#L73)

任给自然数 n，都可以找到一个自然数上的谓词 P，使前 n 个位置（从零算起）全都满足它，第 n 号位置却不满足它。

**范围**　从已见例子推广到下一例的检验。每个 n 可以配给不同的 P。

~~~text
∀ (n : Nat), ∃ (P : Nat → Prop), (∀ (i : Nat), i < n → P i) ∧ ¬P n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), @Exists (Nat → Prop) fun (P : Nat → Prop) => And (∀ (i : Nat), @LT.lt Nat instLTNat i n → P i) (Not (P n))
~~~

</details>
