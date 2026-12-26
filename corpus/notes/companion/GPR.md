# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　GPR

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/GPR.lean)

## S1

`Recheck.GPR.twoDecisions`　[Lean 声明与证明](../checks/GPR.lean#L8) · [原条 1163](../entries/06-GPR.md#1163)

若同一人有两个不同内容可自设，则可从同一空位分别设定它们再撤回。两条路的每一步都合法，终点相同，是否曾设第一项的答案不同。

**范围**　两条都恰经两步。反例不再需要随手删去某次经历。

~~~text
∀ {A X : Type} {can : A → X → Prop} (a : A) (x y : X), can a x → can a y → x ≠ y → let empty := { self := a, content := none }; let w := { self := a, content := some x }; let u := { self := a, content := some y }; PhilosophyLean.RightDevelopment.Volition can empty w ∧ PhilosophyLean.RightDevelopment.Volition can w empty ∧ PhilosophyLean.RightDevelopment.Volition can empty u ∧ PhilosophyLean.RightDevelopment.Volition can u empty ∧ PhilosophyLean.Spirit.Retains (fun (x : PhilosophyLean.RightDevelopment.Will A X) => x = w) { earlier := [empty, w], result := empty } ∧ ¬PhilosophyLean.Spirit.Retains (fun (x : PhilosophyLean.RightDevelopment.Will A X) => x = w) { earlier := [empty, u], result := empty }
~~~

## S2

`Recheck.GPR.serialGrants`　[Lean 声明与证明](../checks/GPR.lean#L26) · [原条 1202](../entries/06-GPR.md#1202)

即使各约定都到期且任一时点至多有一份约定仍有效，一份接一份也可以使全部工作时刻都受约束。

**范围**　增加同一时间不得重叠的条件，仍不足以替代对全过程的审查。

~~~text
∃ (grant : Nat → Nat → Prop), (∀ (i : Nat), ∃ (n : Nat), ∀ (t : Nat), n ≤ t → ¬grant i t) ∧ ∀ (t : Nat), ∃ (i : Nat), grant i t ∧ ∀ (j : Nat), grant j t → j = i
~~~

## S3

`Recheck.GPR.twoCompletePaths`　[Lean 声明与证明](../checks/GPR.lean#L38) · [原条 1240](../entries/06-GPR.md#1240)

两位行动者可从同一点各经两步达到同一未先满足的目的。即使严格检查两段记录内每一步，仅凭终点仍判不出是不是第一人做的。

**范围**　另一个行动者有自己的可行路径。没有把空白记录直接当作替代行动。

~~~text
∃ (r : Bool → Nat → Nat → Prop), ∃ (goal : Nat → Prop), ∃ (a : PhilosophyLean.Spirit.History Nat), ∃ (b : PhilosophyLean.Spirit.History Nat), ¬goal 0 ∧ a.result = b.result ∧ goal a.result ∧ Recheck.GPR.follows (r false) 0 a.earlier a.result ∧ Recheck.GPR.follows (r true) 0 b.earlier b.result ∧ ¬Recheck.GPR.follows (r false) 0 b.earlier b.result
~~~

## S4

`Recheck.GPR.oneAnswerWrong`　[Lean 声明与证明](../checks/GPR.lean#L49) · [原条 1267](../entries/06-GPR.md#1267)

人人援引同一份持有记载且只支持一个答案，仍可一致判错权利人。

**范围**　双方已完成权属转让而尚未交付时，旧持有人与新权利人不同。错误按本书对约定效力的解释判定。

~~~text
∃ (h : PhilosophyLean.RightDevelopment.Holding Bool), ∃ (d : PhilosophyLean.RightDevelopment.Pact Bool), ∃ (k : PhilosophyLean.RightDevelopment.Holding Bool), ∃ (cite : Bool → Bool → Prop), PhilosophyLean.RightDevelopment.Transfer h d k ∧ (∀ (i b : Bool), cite i b ↔ k.hands = some b) ∧ (∀ (i : Bool), cite i false) ∧ (∀ (j : Bool), PhilosophyLean.RightDevelopment.Conscience.Defensible cite j ↔ j = false) ∧ k.title = some true ∧ ¬PhilosophyLean.RightDevelopment.Resolves k (PhilosophyLean.RightDevelopment.Conscience.Defensible cite)
~~~

## S5

`Recheck.GPR.defensibleAndSound`　[Lean 声明与证明](../checks/GPR.lean#L71) · [原条 1267](../entries/06-GPR.md#1267)

如果每一个被引用的理由所支持者都确实符合独立判准，那么能找到理由的回答才有这一保证。反过来这种保证恰要求每一项支持都可靠。

**范围**　结论没有凭人数或名望赋予理由可靠性，也未要求没有记载的答案一定错。

~~~text
∀ {I : Type} (cite : I → Bool → Prop) (correct : Bool → Prop), (∀ (b : Bool), PhilosophyLean.RightDevelopment.Conscience.Defensible cite b → correct b) ↔ ∀ (i : I) (b : Bool), cite i b → correct b
~~~

## S6

`Recheck.GPR.correlated`　[Lean 声明与证明](../checks/GPR.lean#L81) · [原条 1382](../entries/06-GPR.md#1382)

只保留两项相符的情形，世俗与信仰各可读出同一内容，原先给定的共同项却读不出它。

**范围**　以三元组的子类型明确删去交叉组合。两个领域若相互制约，须重新查验可行组合。

~~~text
let X := { w : Unit × Bool × Bool // w.snd.fst = w.snd.snd }; let content := fun (w : X) => w.val.snd.fst = true; PhilosophyLean.Spirit.Expresses (fun (w : X) => PhilosophyLean.RightDevelopment.PublicFaith.civilView w.val) content ∧ PhilosophyLean.Spirit.Expresses (fun (w : X) => PhilosophyLean.RightDevelopment.PublicFaith.faithView w.val) content ∧ ¬PhilosophyLean.Spirit.Expresses (fun (w : X) => w.val.fst) content
~~~

## S7

`Recheck.GPR.otherWay`　[Lean 声明与证明](../checks/GPR.lean#L95) · [原条 1385](../entries/06-GPR.md#1385)

若另许从两者皆无先到有自觉却无权利，则即使保留先有自觉的要求，也有一条路到达两者俱有。

**范围**　只添这一步。检验原必要条件的依赖，未主张历史上发生过这一步。

~~~text
PhilosophyLean.Spirit.Develops (fun (s t : Bool × Bool) => PhilosophyLean.RightDevelopment.PublicFaith.Recognition true s t ∨ s = (false, false) ∧ t = (false, true)) (false, false) (true, true)
~~~

## S8

`Recheck.GPR.delayed`　[Lean 声明与证明](../checks/GPR.lean#L101) · [原条 1385](../entries/06-GPR.md#1385)

不要求事先自觉时，从既无授权又无自觉可走到已获授权而尚无自觉，再走到两者俱全。从已获授权而尚无自觉出发，也有逐步合规、无限延续且始终保持该状态的历程。

**范围**　等待没有期限。可达和必经的区分同时在同一规则中验证。

~~~text
PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (false, false) (true, false) ∧ PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (true, false) (true, true) ∧ ∃ (h : Nat → Bool × Bool), h 0 = (true, false) ∧ ∀ (t : Nat), PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (h t) (h (t + 1)) ∧ (h t).fst = true ∧ (h t).snd = false
~~~

## S9

`Recheck.GPR.warIfDecided`　[Lean 声明与证明](../checks/GPR.lean#L109) · [原条 1411](../entries/06-GPR.md#1411)

若未达协议而得到裁决就只能经由战争，则在所有争执未获协议时，只要有一桩争执得到裁决，就有一桩诉诸战争。

**范围**　以争执为单位对齐条件。没有从未达协议单独推出得到裁决，也未从战争反推一定能裁决。

~~~text
∀ {D : Type} (agree decide war : D → Prop), (∀ (d : D), ¬agree d → decide d → war d) → (∀ (d : D), ¬agree d) → (∃ (d : D), decide d) → ∃ (d : D), decide d ∧ war d
~~~

## S10

`Recheck.GPR.openDispute`　[Lean 声明与证明](../checks/GPR.lean#L117) · [原条 1411](../entries/06-GPR.md#1411)

两桩争执同样都没有协议，一桩经战争裁决，一桩始终悬置。每次在没有协议时得到的裁决都经过战争，仍不能推出每桩都走向战争。

**范围**　使「只有」条件有实例，避免让其前件处处落空。未提出任何战争的正当性条件。

~~~text
∃ (agree : Bool → Prop), ∃ (decide : Bool → Prop), ∃ (war : Bool → Prop), (∀ (d : Bool), ¬agree d → decide d → war d) ∧ (∀ (d : Bool), ¬agree d) ∧ (∃ (d : Bool), decide d ∧ war d) ∧ ∃ (d : Bool), ¬decide d ∧ ¬war d
~~~

## S11

`Recheck.GPR.lostBill`　[Lean 声明与证明](../checks/GPR.lean#L127) · [原条 1429](../entries/06-GPR.md#1429)

即使两院共同通过能挡住一项误准，也能同时挡掉一项正确议案。

**范围**　只算误准会漏记误拒。模型中第二院一律否决，便于检验，原著另有中介理由。

~~~text
∃ (first : Bool → Prop), ∃ (second : Bool → Prop), ∃ (sound : Bool → Prop), (∃ (x : Bool), first x ∧ ¬sound x ∧ ¬second x) ∧ ∃ (y : Bool), first y ∧ sound y ∧ ¬second y
~~~

## S12

`Recheck.GPR.misplacedBlame`　[Lean 声明与证明](../checks/GPR.lean#L137) · [原条 1433](../entries/06-GPR.md#1433)

在同一个案中能从报告确定确有需要，报告中的具体归责却错误。另一个案中，同样的报告恰好说对了。

**范围**　把指称固定为报告的第二项，并同实际责任相较，避免使用可任取的存在谓词来代替归错责任。

~~~text
let view := fun (x : Bool × Bool) => (x.fst, true); let need := fun (x : Bool × Bool) => x.fst = true; let responsible := fun (x : Bool × Bool) => x.snd = true; ∃ (x : Bool × Bool), ∃ (y : Bool × Bool), PhilosophyLean.RightDevelopment.Deputation.Established view need x ∧ view x = view y ∧ (view x).snd = true ∧ ¬responsible x ∧ responsible y
~~~

## S13

`Recheck.GPR.threeWays`　[Lean 声明与证明](../checks/GPR.lean#L148) · [原条 1439](../entries/06-GPR.md#1439)

三种呈现都能分别读出同一项内容，恰在国家或宗教相同所连成的链上能传递该内容，且科学呈现相同的情形也能传递。

**范围**　多加一种呈现，须再查一组不变条件。为比较媒介能力而建的模型没有重演三种形态的历史发展。

~~~text
∀ {X Y Z S : Type} (state : X → Y) (faith : X → Z) (science : X → S) (truth : X → Prop), PhilosophyLean.Spirit.Expresses state truth ∧ PhilosophyLean.Spirit.Expresses faith truth ∧ PhilosophyLean.Spirit.Expresses science truth ↔ (∀ (a b : X), PhilosophyLean.RightDevelopment.Connected state faith a b → truth a → truth b) ∧ ∀ (a b : X), science a = science b → truth a → truth b
~~~

## S14

`Recheck.GPR.independentView`　[Lean 声明与证明](../checks/GPR.lean#L156) · [原条 1439](../entries/06-GPR.md#1439)

前两项分别充分不能保证第三项充分，即使第三项并非常值且每种呈现都略去一种区别。

**范围**　取独立的两个真假坐标。这里故意给科学呈现不足的资料，只检验条件的独立性。

~~~text
let content := fun (x : Bool × Bool) => x.fst = true; PhilosophyLean.Spirit.Expresses Prod.fst content ∧ PhilosophyLean.Spirit.Expresses (fun (x : Bool × Bool) => !x.fst) content ∧ ¬PhilosophyLean.Spirit.Expresses Prod.snd content
~~~

## S15

`Recheck.GPR.Grounds.selection`　[Lean 声明与证明](../checks/GPR.lean#L181)

某个回答有已知的理由支持，当且仅当存在一条理由，使仅选它时所选集非空，且所选的每条都已知并支持这个回答。

**范围**　每个回答可由各自的理由支持，没要求所有场合选同一条。

~~~text
∀ {G A : Type} (known : G → Prop) (supports : G → A → Prop) (a : A), Recheck.GPR.Grounds.usable known supports a ↔ ∃ (g : G), Recheck.GPR.Grounds.followsOne known (fun (h : G) => h = g) supports a
~~~

## S16

`Recheck.GPR.Grounds.incompatible`　[Lean 声明与证明](../checks/GPR.lean#L191)

任给不同的回答 a、b，能让理由全都已知，每条至多支持一个回答，并给出左右两份选择。左边实际有所选且所选都支持 a，对 b 不满足此条件。右边对 b 满足同一要求，对 a 却不满足。

**范围**　变动的是选用的理由。每条至多支持一项，还容许有理由不支持任何一项。

~~~text
∀ {A : Type} (a b : A), a ≠ b → ∃ (known : A → Prop), ∃ (left : A → Prop), ∃ (right : A → Prop), ∃ (supports : A → A → Prop), (∀ (g : A), known g) ∧ (∀ (g x y : A), supports g x → supports g y → x = y) ∧ Recheck.GPR.Grounds.followsOne known left supports a ∧ Recheck.GPR.Grounds.followsOne known right supports b ∧ ¬Recheck.GPR.Grounds.followsOne known left supports b ∧ ¬Recheck.GPR.Grounds.followsOne known right supports a
~~~

## S17

`Recheck.GPR.Grounds.excludes`　[Lean 声明与证明](../checks/GPR.lean#L202)

若没有一条已知理由支持回答 a，则不可能既确实选了理由又使每条所选理由都已知且支持 a。

**范围**　选集非空的条件使无根据的回答不能通过。

~~~text
∀ {G A : Type} {known chosen : G → Prop} {supports : G → A → Prop} {a : A}, (∀ (g : G), known g → ¬supports g a) → ¬Recheck.GPR.Grounds.followsOne known chosen supports a
~~~
