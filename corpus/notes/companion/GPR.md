# 黑格尔《逻辑学》《哲学全书》和《法哲学原理》校记　·　GPR

[校记与原典位置](../Hegel-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/GPR.lean)

## S1

`Recheck.GPR.twoDecisions`　[Lean 声明与证明](../checks/GPR.lean#L8) · [原条 1163](../entries/06-GPR.md#1163)

若同一人有两个不同内容可自设，则可从同一空位分别设定它们再撤回。两条路的每一步都合法，终点相同，是否曾设第一项的答案不同。

**范围**　两条都恰经两步。反例不再需要随手删去某次经历。

~~~text
∀ {A X : Type} {can : A → X → Prop} (a : A) (x y : X), can a x → can a y → x ≠ y → let empty := { self := a, content := none }; let w := { self := a, content := some x }; let u := { self := a, content := some y }; PhilosophyLean.RightDevelopment.Volition can empty w ∧ PhilosophyLean.RightDevelopment.Volition can w empty ∧ PhilosophyLean.RightDevelopment.Volition can empty u ∧ PhilosophyLean.RightDevelopment.Volition can u empty ∧ PhilosophyLean.Spirit.Retains (fun (x : PhilosophyLean.RightDevelopment.Will A X) => x = w) { earlier := [empty, w], result := empty } ∧ ¬PhilosophyLean.Spirit.Retains (fun (x : PhilosophyLean.RightDevelopment.Will A X) => x = w) { earlier := [empty, u], result := empty }
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A X : Type} {can : A → X → Prop} (a : A) (x y : X), can a x → can a y → @Ne X x y → let empty := @PhilosophyLean.RightDevelopment.Will.mk A X a (@none X); let w := @PhilosophyLean.RightDevelopment.Will.mk A X a (@some X x); let u := @PhilosophyLean.RightDevelopment.Will.mk A X a (@some X y); And (@PhilosophyLean.RightDevelopment.Volition A X can empty w) (And (@PhilosophyLean.RightDevelopment.Volition A X can w empty) (And (@PhilosophyLean.RightDevelopment.Volition A X can empty u) (And (@PhilosophyLean.RightDevelopment.Volition A X can u empty) (And (@PhilosophyLean.Spirit.Retains (PhilosophyLean.RightDevelopment.Will A X) (fun (x : PhilosophyLean.RightDevelopment.Will A X) => @Eq (PhilosophyLean.RightDevelopment.Will A X) x w) (@PhilosophyLean.Spirit.History.mk (PhilosophyLean.RightDevelopment.Will A X) (@List.cons (PhilosophyLean.RightDevelopment.Will A X) empty (@List.cons (PhilosophyLean.RightDevelopment.Will A X) w (@List.nil (PhilosophyLean.RightDevelopment.Will A X)))) empty)) (Not (@PhilosophyLean.Spirit.Retains (PhilosophyLean.RightDevelopment.Will A X) (fun (x : PhilosophyLean.RightDevelopment.Will A X) => @Eq (PhilosophyLean.RightDevelopment.Will A X) x w) (@PhilosophyLean.Spirit.History.mk (PhilosophyLean.RightDevelopment.Will A X) (@List.cons (PhilosophyLean.RightDevelopment.Will A X) empty (@List.cons (PhilosophyLean.RightDevelopment.Will A X) u (@List.nil (PhilosophyLean.RightDevelopment.Will A X)))) empty)))))))
~~~

</details>

## S2

`Recheck.GPR.serialGrants`　[Lean 声明与证明](../checks/GPR.lean#L26) · [原条 1202](../entries/06-GPR.md#1202)

即使各约定都到期且任一时点至多有一份约定仍有效，一份接一份也可以使全部工作时刻都受约束。

**范围**　增加同一时间不得重叠的条件，仍不足以替代对全过程的审查。

~~~text
∃ (grant : Nat → Nat → Prop), (∀ (i : Nat), ∃ (n : Nat), ∀ (t : Nat), n ≤ t → ¬grant i t) ∧ ∀ (t : Nat), ∃ (i : Nat), grant i t ∧ ∀ (j : Nat), grant j t → j = i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (grant : Nat → Nat → Prop) => And (∀ (i : Nat), @Exists Nat fun (n : Nat) => ∀ (t : Nat), @LE.le Nat instLENat n t → Not (grant i t)) (∀ (t : Nat), @Exists Nat fun (i : Nat) => And (grant i t) (∀ (j : Nat), grant j t → @Eq Nat j i))
~~~

</details>

## S3

`Recheck.GPR.twoCompletePaths`　[Lean 声明与证明](../checks/GPR.lean#L38) · [原条 1240](../entries/06-GPR.md#1240)

两位行动者可从同一点各经两步达到同一未先满足的目的。即使严格检查两段记录内每一步，仅凭终点仍判不出是不是第一人做的。

**范围**　另一个行动者有自己的可行路径。没有把空白记录直接当作替代行动。

~~~text
∃ (r : Bool → Nat → Nat → Prop), ∃ (goal : Nat → Prop), ∃ (a : PhilosophyLean.Spirit.History Nat), ∃ (b : PhilosophyLean.Spirit.History Nat), ¬goal 0 ∧ a.result = b.result ∧ goal a.result ∧ Recheck.GPR.follows (r false) 0 a.earlier a.result ∧ Recheck.GPR.follows (r true) 0 b.earlier b.result ∧ ¬Recheck.GPR.follows (r false) 0 b.earlier b.result
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Nat → Nat → Prop) fun (r : Bool → Nat → Nat → Prop) => @Exists (Nat → Prop) fun (goal : Nat → Prop) => @Exists (PhilosophyLean.Spirit.History Nat) fun (a : PhilosophyLean.Spirit.History Nat) => @Exists (PhilosophyLean.Spirit.History Nat) fun (b : PhilosophyLean.Spirit.History Nat) => And (Not (goal 0)) (And (@Eq Nat (@PhilosophyLean.Spirit.History.result Nat a) (@PhilosophyLean.Spirit.History.result Nat b)) (And (goal (@PhilosophyLean.Spirit.History.result Nat a)) (And (@Recheck.GPR.follows Nat (r false) 0 (@PhilosophyLean.Spirit.History.earlier Nat a) (@PhilosophyLean.Spirit.History.result Nat a)) (And (@Recheck.GPR.follows Nat (r true) 0 (@PhilosophyLean.Spirit.History.earlier Nat b) (@PhilosophyLean.Spirit.History.result Nat b)) (Not (@Recheck.GPR.follows Nat (r false) 0 (@PhilosophyLean.Spirit.History.earlier Nat b) (@PhilosophyLean.Spirit.History.result Nat b)))))))
~~~

</details>

## S4

`Recheck.GPR.oneAnswerWrong`　[Lean 声明与证明](../checks/GPR.lean#L49) · [原条 1267](../entries/06-GPR.md#1267)

在两人之间可有一次依契约的转让，各证据来源都按同一规则作判断。每一来源支持某人恰好因为转让后持有栏记着此人。各来源都支持 false，唯一有证据支持的也是 false，产权栏却记 true，故据此判的权利人同产权记载不合。

**范围**　双方已完成权属转让而尚未交付时，旧持有人与新权利人不同。错误按本书对约定效力的解释判定。

~~~text
∃ (h : PhilosophyLean.RightDevelopment.Holding Bool), ∃ (d : PhilosophyLean.RightDevelopment.Pact Bool), ∃ (k : PhilosophyLean.RightDevelopment.Holding Bool), ∃ (cite : Bool → Bool → Prop), PhilosophyLean.RightDevelopment.Transfer h d k ∧ (∀ (i b : Bool), cite i b ↔ k.hands = some b) ∧ (∀ (i : Bool), cite i false) ∧ (∀ (j : Bool), PhilosophyLean.RightDevelopment.Conscience.Defensible cite j ↔ j = false) ∧ k.title = some true ∧ ¬PhilosophyLean.RightDevelopment.Resolves k (PhilosophyLean.RightDevelopment.Conscience.Defensible cite)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.RightDevelopment.Holding Bool) fun (h : PhilosophyLean.RightDevelopment.Holding Bool) => @Exists (PhilosophyLean.RightDevelopment.Pact Bool) fun (d : PhilosophyLean.RightDevelopment.Pact Bool) => @Exists (PhilosophyLean.RightDevelopment.Holding Bool) fun (k : PhilosophyLean.RightDevelopment.Holding Bool) => @Exists (Bool → Bool → Prop) fun (cite : Bool → Bool → Prop) => And (@PhilosophyLean.RightDevelopment.Transfer Bool h d k) (And (∀ (i b : Bool), Iff (cite i b) (@Eq (Option Bool) (@PhilosophyLean.RightDevelopment.Holding.hands Bool k) (@some Bool b))) (And (∀ (i : Bool), cite i false) (And (∀ (j : Bool), Iff (@PhilosophyLean.RightDevelopment.Conscience.Defensible Bool cite j) (@Eq Bool j false)) (And (@Eq (Option Bool) (@PhilosophyLean.RightDevelopment.Holding.title Bool k) (@some Bool true)) (Not (@PhilosophyLean.RightDevelopment.Resolves Bool k (@PhilosophyLean.RightDevelopment.Conscience.Defensible Bool cite)))))))
~~~

</details>

## S5

`Recheck.GPR.defensibleAndSound`　[Lean 声明与证明](../checks/GPR.lean#L71) · [原条 1267](../entries/06-GPR.md#1267)

如果每一个被引用的理由所支持者都确实符合独立判准，那么能找到理由的回答才有这一保证。反过来这种保证恰要求每一项支持都可靠。

**范围**　结论没有凭人数或名望赋予理由可靠性，也未要求没有记载的答案一定错。

~~~text
∀ {I : Type} (cite : I → Bool → Prop) (correct : Bool → Prop), (∀ (b : Bool), PhilosophyLean.RightDevelopment.Conscience.Defensible cite b → correct b) ↔ ∀ (i : I) (b : Bool), cite i b → correct b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (cite : I → Bool → Prop) (correct : Bool → Prop), Iff (∀ (b : Bool), @PhilosophyLean.RightDevelopment.Conscience.Defensible I cite b → correct b) (∀ (i : I) (b : Bool), cite i b → correct b)
~~~

</details>

## S6

`Recheck.GPR.correlated`　[Lean 声明与证明](../checks/GPR.lean#L81) · [原条 1382](../entries/06-GPR.md#1382)

只保留两项相符的情形，世俗与信仰各可读出同一内容，原先给定的共同项却读不出它。

**范围**　以三元组的子类型明确删去交叉组合。两个领域若相互制约，须重新查验可行组合。

~~~text
let X := { w : Unit × Bool × Bool // w.snd.fst = w.snd.snd }; let content := fun (w : X) => w.val.snd.fst = true; PhilosophyLean.Spirit.Expresses (fun (w : X) => PhilosophyLean.RightDevelopment.PublicFaith.civilView w.val) content ∧ PhilosophyLean.Spirit.Expresses (fun (w : X) => PhilosophyLean.RightDevelopment.PublicFaith.faithView w.val) content ∧ ¬PhilosophyLean.Spirit.Expresses (fun (w : X) => w.val.fst) content
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let X := @Subtype (Prod Unit (Prod Bool Bool)) fun (w : Prod Unit (Prod Bool Bool)) => @Eq Bool (@Prod.fst Bool Bool (@Prod.snd Unit (Prod Bool Bool) w)) (@Prod.snd Bool Bool (@Prod.snd Unit (Prod Bool Bool) w)); let content := fun (w : X) => @Eq Bool (@Prod.fst Bool Bool (@Prod.snd Unit (Prod Bool Bool) (@Subtype.val (Prod Unit (Prod Bool Bool)) (fun (w : Prod Unit (Prod Bool Bool)) => @Eq Bool (@Prod.fst Bool Bool (@Prod.snd Unit (Prod Bool Bool) w)) (@Prod.snd Bool Bool (@Prod.snd Unit (Prod Bool Bool) w))) w))) true; And (@PhilosophyLean.Spirit.Expresses X (Prod Unit Bool) (fun (w : X) => @PhilosophyLean.RightDevelopment.PublicFaith.civilView Unit Bool Bool (@Subtype.val (Prod Unit (Prod Bool Bool)) (fun (w : Prod Unit (Prod Bool Bool)) => @Eq Bool (@Prod.fst Bool Bool (@Prod.snd Unit (Prod Bool Bool) w)) (@Prod.snd Bool Bool (@Prod.snd Unit (Prod Bool Bool) w))) w)) content) (And (@PhilosophyLean.Spirit.Expresses X (Prod Unit Bool) (fun (w : X) => @PhilosophyLean.RightDevelopment.PublicFaith.faithView Unit Bool Bool (@Subtype.val (Prod Unit (Prod Bool Bool)) (fun (w : Prod Unit (Prod Bool Bool)) => @Eq Bool (@Prod.fst Bool Bool (@Prod.snd Unit (Prod Bool Bool) w)) (@Prod.snd Bool Bool (@Prod.snd Unit (Prod Bool Bool) w))) w)) content) (Not (@PhilosophyLean.Spirit.Expresses X Unit (fun (w : X) => @Prod.fst Unit (Prod Bool Bool) (@Subtype.val (Prod Unit (Prod Bool Bool)) (fun (w : Prod Unit (Prod Bool Bool)) => @Eq Bool (@Prod.fst Bool Bool (@Prod.snd Unit (Prod Bool Bool) w)) (@Prod.snd Bool Bool (@Prod.snd Unit (Prod Bool Bool) w))) w)) content)))
~~~

</details>

## S7

`Recheck.GPR.otherWay`　[Lean 声明与证明](../checks/GPR.lean#L95) · [原条 1385](../entries/06-GPR.md#1385)

若另许从两者皆无先到有自觉却无权利，则即使保留先有自觉的要求，也有一条路到达两者俱有。

**范围**　只添这一步。检验原必要条件的依赖，未主张历史上发生过这一步。

~~~text
PhilosophyLean.Spirit.Develops (fun (s t : Bool × Bool) => PhilosophyLean.RightDevelopment.PublicFaith.Recognition true s t ∨ s = (false, false) ∧ t = (false, true)) (false, false) (true, true)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@PhilosophyLean.Spirit.Develops (Prod Bool Bool) (fun (s t : Prod Bool Bool) => Or (PhilosophyLean.RightDevelopment.PublicFaith.Recognition true s t) (And (@Eq (Prod Bool Bool) s (@Prod.mk Bool Bool false false)) (@Eq (Prod Bool Bool) t (@Prod.mk Bool Bool false true)))) (@Prod.mk Bool Bool false false) (@Prod.mk Bool Bool true true)
~~~

</details>

## S8

`Recheck.GPR.delayed`　[Lean 声明与证明](../checks/GPR.lean#L101) · [原条 1385](../entries/06-GPR.md#1385)

不要求事先自觉时，从既无授权又无自觉可走到已获授权而尚无自觉，再走到两者俱全。从已获授权而尚无自觉出发，也有逐步合规、无限延续且始终保持该状态的历程。

**范围**　等待没有期限。可达和必经的区分同时在同一规则中验证。

~~~text
PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (false, false) (true, false) ∧ PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (true, false) (true, true) ∧ ∃ (h : Nat → Bool × Bool), h 0 = (true, false) ∧ ∀ (t : Nat), PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (h t) (h (t + 1)) ∧ (h t).fst = true ∧ (h t).snd = false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (@Prod.mk Bool Bool false false) (@Prod.mk Bool Bool true false)) (And (PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (@Prod.mk Bool Bool true false) (@Prod.mk Bool Bool true true)) (@Exists (Nat → Prod Bool Bool) fun (h : Nat → Prod Bool Bool) => And (@Eq (Prod Bool Bool) (h 0) (@Prod.mk Bool Bool true false)) (∀ (t : Nat), And (PhilosophyLean.RightDevelopment.PublicFaith.Recognition false (h t) (h (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) t 1))) (And (@Eq Bool (@Prod.fst Bool Bool (h t)) true) (@Eq Bool (@Prod.snd Bool Bool (h t)) false)))))
~~~

</details>

## S9

`Recheck.GPR.warIfDecided`　[Lean 声明与证明](../checks/GPR.lean#L109) · [原条 1411](../entries/06-GPR.md#1411)

若每桩未达协议却得到裁决的争执都诉诸战争，且争执全未达成协议，那么只要有一桩得到裁决，就有一桩既得到裁决又诉诸战争。

**范围**　以争执为单位对齐条件。没有从未达协议单独推出得到裁决，也未从战争反推一定能裁决。

~~~text
∀ {D : Type} (agree decide war : D → Prop), (∀ (d : D), ¬agree d → decide d → war d) → (∀ (d : D), ¬agree d) → (∃ (d : D), decide d) → ∃ (d : D), decide d ∧ war d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} (agree decide war : D → Prop), (∀ (d : D), Not (agree d) → decide d → war d) → (∀ (d : D), Not (agree d)) → (@Exists D fun (d : D) => decide d) → @Exists D fun (d : D) => And (decide d) (war d)
~~~

</details>

## S10

`Recheck.GPR.openDispute`　[Lean 声明与证明](../checks/GPR.lean#L117) · [原条 1411](../entries/06-GPR.md#1411)

可以安排两桩争执都未达协议。任何一桩若未达协议却得到裁决，必经战争。其中有一桩得到裁决且经过战争，另有一桩既未裁决也未经过战争。

**范围**　每桩只记当前给定的结果，尚未交代将来会如何。保留一桩确经战争决定的争执，使「只有」条件有实例。

~~~text
∃ (agree : Bool → Prop), ∃ (decide : Bool → Prop), ∃ (war : Bool → Prop), (∀ (d : Bool), ¬agree d → decide d → war d) ∧ (∀ (d : Bool), ¬agree d) ∧ (∃ (d : Bool), decide d ∧ war d) ∧ ∃ (d : Bool), ¬decide d ∧ ¬war d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (agree : Bool → Prop) => @Exists (Bool → Prop) fun (decide : Bool → Prop) => @Exists (Bool → Prop) fun (war : Bool → Prop) => And (∀ (d : Bool), Not (agree d) → decide d → war d) (And (∀ (d : Bool), Not (agree d)) (And (@Exists Bool fun (d : Bool) => And (decide d) (war d)) (@Exists Bool fun (d : Bool) => And (Not (decide d)) (Not (war d)))))
~~~

</details>

## S11

`Recheck.GPR.lostBill`　[Lean 声明与证明](../checks/GPR.lean#L127) · [原条 1429](../entries/06-GPR.md#1429)

即使两院共同通过能挡住一项误准，也能同时挡掉一项正确议案。

**范围**　只算误准会漏记误拒。模型中第二院一律否决，便于检验，原著另有中介理由。

~~~text
∃ (first : Bool → Prop), ∃ (second : Bool → Prop), ∃ (sound : Bool → Prop), (∃ (x : Bool), first x ∧ ¬sound x ∧ ¬second x) ∧ ∃ (y : Bool), first y ∧ sound y ∧ ¬second y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (first : Bool → Prop) => @Exists (Bool → Prop) fun (second : Bool → Prop) => @Exists (Bool → Prop) fun (sound : Bool → Prop) => And (@Exists Bool fun (x : Bool) => And (first x) (And (Not (sound x)) (Not (second x)))) (@Exists Bool fun (y : Bool) => And (first y) (And (sound y) (Not (second y))))
~~~

</details>

## S12

`Recheck.GPR.misplacedBlame`　[Lean 声明与证明](../checks/GPR.lean#L137) · [原条 1433](../entries/06-GPR.md#1433)

在同一个案中能从报告确定确有需要，报告中的具体归责却错误。另一个案中，同样的报告恰好说对了。

**范围**　把指称固定为报告的第二项，并同实际责任相较，避免使用可任取的存在谓词来代替归错责任。

~~~text
let view := fun (x : Bool × Bool) => (x.fst, true); let need := fun (x : Bool × Bool) => x.fst = true; let responsible := fun (x : Bool × Bool) => x.snd = true; ∃ (x : Bool × Bool), ∃ (y : Bool × Bool), PhilosophyLean.RightDevelopment.Deputation.Established view need x ∧ view x = view y ∧ (view x).snd = true ∧ ¬responsible x ∧ responsible y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let view := fun (x : Prod Bool Bool) => @Prod.mk Bool Bool (@Prod.fst Bool Bool x) true; let need := fun (x : Prod Bool Bool) => @Eq Bool (@Prod.fst Bool Bool x) true; let responsible := fun (x : Prod Bool Bool) => @Eq Bool (@Prod.snd Bool Bool x) true; @Exists (Prod Bool Bool) fun (x : Prod Bool Bool) => @Exists (Prod Bool Bool) fun (y : Prod Bool Bool) => And (@PhilosophyLean.RightDevelopment.Deputation.Established (Prod Bool Bool) (Prod Bool Bool) view need x) (And (@Eq (Prod Bool Bool) (view x) (view y)) (And (@Eq Bool (@Prod.snd Bool Bool (view x)) true) (And (Not (responsible x)) (responsible y))))
~~~

</details>

## S13

`Recheck.GPR.threeWays`　[Lean 声明与证明](../checks/GPR.lean#L148) · [原条 1439](../entries/06-GPR.md#1439)

三种呈现都能分别读出同一项内容，恰在国家或宗教相同所连成的链上能传递该内容，且科学呈现相同的情形也能传递。

**范围**　多加一种呈现，须再查一组不变条件。为比较媒介能力而建的模型没有重演三种形态的历史发展。

~~~text
∀ {X Y Z S : Type} (state : X → Y) (faith : X → Z) (science : X → S) (truth : X → Prop), PhilosophyLean.Spirit.Expresses state truth ∧ PhilosophyLean.Spirit.Expresses faith truth ∧ PhilosophyLean.Spirit.Expresses science truth ↔ (∀ (a b : X), PhilosophyLean.RightDevelopment.Connected state faith a b → truth a → truth b) ∧ ∀ (a b : X), science a = science b → truth a → truth b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X Y Z S : Type} (state : X → Y) (faith : X → Z) (science : X → S) (truth : X → Prop), Iff (And (@PhilosophyLean.Spirit.Expresses X Y state truth) (And (@PhilosophyLean.Spirit.Expresses X Z faith truth) (@PhilosophyLean.Spirit.Expresses X S science truth))) (And (∀ (a b : X), @PhilosophyLean.RightDevelopment.Connected X Y Z state faith a b → truth a → truth b) (∀ (a b : X), @Eq S (science a) (science b) → truth a → truth b))
~~~

</details>

## S14

`Recheck.GPR.independentView`　[Lean 声明与证明](../checks/GPR.lean#L156) · [原条 1439](../entries/06-GPR.md#1439)

前两项分别充分不能保证第三项充分，即使第三项并非常值且每种呈现都略去一种区别。

**范围**　取独立的两个真假坐标。这里故意给科学呈现不足的资料，只检验条件的独立性。

~~~text
let content := fun (x : Bool × Bool) => x.fst = true; PhilosophyLean.Spirit.Expresses Prod.fst content ∧ PhilosophyLean.Spirit.Expresses (fun (x : Bool × Bool) => !x.fst) content ∧ ¬PhilosophyLean.Spirit.Expresses Prod.snd content
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let content := fun (x : Prod Bool Bool) => @Eq Bool (@Prod.fst Bool Bool x) true; And (@PhilosophyLean.Spirit.Expresses (Prod Bool Bool) Bool (@Prod.fst Bool Bool) content) (And (@PhilosophyLean.Spirit.Expresses (Prod Bool Bool) Bool (fun (x : Prod Bool Bool) => not (@Prod.fst Bool Bool x)) content) (Not (@PhilosophyLean.Spirit.Expresses (Prod Bool Bool) Bool (@Prod.snd Bool Bool) content)))
~~~

</details>

## S15

`Recheck.GPR.Grounds.selection`　[Lean 声明与证明](../checks/GPR.lean#L181)

某个回答有已知的理由支持，当且仅当存在一条理由，使仅选它时所选集非空，且所选的每条都已知并支持这个回答。

**范围**　每个回答可由各自的理由支持，没要求所有场合选同一条。

~~~text
∀ {G A : Type} (known : G → Prop) (supports : G → A → Prop) (a : A), Recheck.GPR.Grounds.usable known supports a ↔ ∃ (g : G), Recheck.GPR.Grounds.followsOne known (fun (h : G) => h = g) supports a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {G A : Type} (known : G → Prop) (supports : G → A → Prop) (a : A), Iff (@Recheck.GPR.Grounds.usable G A known supports a) (@Exists G fun (g : G) => @Recheck.GPR.Grounds.followsOne G A known (fun (h : G) => @Eq G h g) supports a)
~~~

</details>

## S16

`Recheck.GPR.Grounds.incompatible`　[Lean 声明与证明](../checks/GPR.lean#L191)

任给不同的回答 a、b，能让理由全都已知，每条至多支持一个回答，并给出左右两份选择。左边实际有所选且所选都支持 a，对 b 不满足此条件。右边对 b 满足同一要求，对 a 却不满足。

**范围**　变动的是选用的理由。每条至多支持一项，还容许有理由不支持任何一项。

~~~text
∀ {A : Type} (a b : A), a ≠ b → ∃ (known : A → Prop), ∃ (left : A → Prop), ∃ (right : A → Prop), ∃ (supports : A → A → Prop), (∀ (g : A), known g) ∧ (∀ (g x y : A), supports g x → supports g y → x = y) ∧ Recheck.GPR.Grounds.followsOne known left supports a ∧ Recheck.GPR.Grounds.followsOne known right supports b ∧ ¬Recheck.GPR.Grounds.followsOne known left supports b ∧ ¬Recheck.GPR.Grounds.followsOne known right supports a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (a b : A), @Ne A a b → @Exists (A → Prop) fun (known : A → Prop) => @Exists (A → Prop) fun (left : A → Prop) => @Exists (A → Prop) fun (right : A → Prop) => @Exists (A → A → Prop) fun (supports : A → A → Prop) => And (∀ (g : A), known g) (And (∀ (g x y : A), supports g x → supports g y → @Eq A x y) (And (@Recheck.GPR.Grounds.followsOne A A known left supports a) (And (@Recheck.GPR.Grounds.followsOne A A known right supports b) (And (Not (@Recheck.GPR.Grounds.followsOne A A known left supports b)) (Not (@Recheck.GPR.Grounds.followsOne A A known right supports a))))))
~~~

</details>

## S17

`Recheck.GPR.Grounds.excludes`　[Lean 声明与证明](../checks/GPR.lean#L202)

若没有一条已知理由支持回答 a，则不可能既确实选了理由又使每条所选理由都已知且支持 a。

**范围**　选集非空的条件使无根据的回答不能通过。

~~~text
∀ {G A : Type} {known chosen : G → Prop} {supports : G → A → Prop} {a : A}, (∀ (g : G), known g → ¬supports g a) → ¬Recheck.GPR.Grounds.followsOne known chosen supports a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {G A : Type} {known chosen : G → Prop} {supports : G → A → Prop} {a : A}, (∀ (g : G), known g → Not (supports g a)) → Not (@Recheck.GPR.Grounds.followsOne G A known chosen supports a)
~~~

</details>

## S18

`Recheck.GPR.Interstate.retained`　[Lean 声明与证明](../checks/GPR.lean#L236) · [原条 1411](../entries/06-GPR.md#1411)

若给定情形 s 处于战争中、双方仍相互承认且行为满足所列国际法要求，则有一个可能的后续情形达成和平，s 中使节受尊重，攻击也不针对内部制度、和平的家庭生活、私人生活或私人。

**范围**　§338 初印本第 341–342 页。order 是检验是否遵守的条件。没有从战争状态直接推出现实行为遵守这些要求。

~~~text
∀ {S : Type} (d : Recheck.GPR.Interstate.Act S) (r : S → S → Prop) (peace : S → Prop) (s : S), d.atWar s → d.recognized s → Recheck.GPR.Interstate.order d r peace s → (∃ (t : S), r s t ∧ peace t) ∧ d.envoysRespected s ∧ ¬d.attacksInstitutions s ∧ ¬d.attacksPeacefulFamilyLife s ∧ ¬d.attacksPrivateLife s ∧ ¬d.attacksPrivatePersons s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (d : Recheck.GPR.Interstate.Act S) (r : S → S → Prop) (peace : S → Prop) (s : S), @Recheck.GPR.Interstate.Act.atWar S d s → @Recheck.GPR.Interstate.Act.recognized S d s → @Recheck.GPR.Interstate.order S d r peace s → And (@Exists S fun (t : S) => And (r s t) (peace t)) (And (@Recheck.GPR.Interstate.Act.envoysRespected S d s) (And (Not (@Recheck.GPR.Interstate.Act.attacksInstitutions S d s)) (And (Not (@Recheck.GPR.Interstate.Act.attacksPeacefulFamilyLife S d s)) (And (Not (@Recheck.GPR.Interstate.Act.attacksPrivateLife S d s)) (Not (@Recheck.GPR.Interstate.Act.attacksPrivatePersons S d s))))))
~~~

</details>

## S19

`Recheck.GPR.Interstate.envoys`　[Lean 声明与证明](../checks/GPR.lean#L247) · [原条 1411](../entries/06-GPR.md#1411)

若从 s 可能达成和平的每一种后续安排都要求当前尊重使节，且从 s 确有一种后续安排能达成和平，则当前尊重使节。

**范围**　用一种明列的途径条件来读 §338 的 somit。此条件由重构加入，书中没有逐项穷举谈和途径。

~~~text
∀ {S : Type} (d : Recheck.GPR.Interstate.Act S) (r : S → S → Prop) (peace : S → Prop) (s : S), Recheck.GPR.Interstate.throughEnvoys d r peace s → Recheck.GPR.Interstate.openPeace r peace s → d.envoysRespected s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (d : Recheck.GPR.Interstate.Act S) (r : S → S → Prop) (peace : S → Prop) (s : S), @Recheck.GPR.Interstate.throughEnvoys S d r peace s → @Recheck.GPR.Interstate.openPeace S r peace s → @Recheck.GPR.Interstate.Act.envoysRespected S d s
~~~

</details>

## S20

`Recheck.GPR.Interstate.remainsOpen`　[Lean 声明与证明](../checks/GPR.lean#L267) · [原条 1411](../entries/06-GPR.md#1411)

在两个情形的安排中，起点 false 处于战争中，仍相互承认，尊重使节的行为符合所列要求。按 next 有一种后续情形达成和平，另有一种后续情形没有达成和平。

**范围**　用两个可能后续给出「和平的可能」的读法。起点仍可接回自身，不规定何时结束战争。

~~~text
(Recheck.GPR.Interstate.conduct true).atWar false ∧ (Recheck.GPR.Interstate.conduct true).recognized false ∧ Recheck.GPR.Interstate.order (Recheck.GPR.Interstate.conduct true) Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false ∧ Recheck.GPR.Interstate.openPeace Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false ∧ ∃ (t : Bool), Recheck.GPR.Interstate.next false t ∧ ¬Recheck.GPR.Interstate.outcome t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.GPR.Interstate.Act.atWar Bool (Recheck.GPR.Interstate.conduct true) false) (And (@Recheck.GPR.Interstate.Act.recognized Bool (Recheck.GPR.Interstate.conduct true) false) (And (@Recheck.GPR.Interstate.order Bool (Recheck.GPR.Interstate.conduct true) Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false) (And (@Recheck.GPR.Interstate.openPeace Bool Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false) (@Exists Bool fun (t : Bool) => And (Recheck.GPR.Interstate.next false t) (Not (Recheck.GPR.Interstate.outcome t))))))
~~~

</details>

## S21

`Recheck.GPR.Interstate.changedConduct`　[Lean 声明与证明](../checks/GPR.lean#L276) · [原条 1411](../entries/06-GPR.md#1411)

在起点 false，若行为改为不尊重使节，交战和相互承认仍成立，按 next 仍有达成和平的可能，但所列要求未获遵守，所有谈和途径都依赖当前尊重使节的条件也不成立。

**范围**　这是对同一语义模型的改动。两种安排对后续情形给出相同的可能性，区别在使节的待遇。

~~~text
(Recheck.GPR.Interstate.conduct false).atWar false ∧ (Recheck.GPR.Interstate.conduct false).recognized false ∧ Recheck.GPR.Interstate.openPeace Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false ∧ ¬(Recheck.GPR.Interstate.conduct false).envoysRespected false ∧ ¬Recheck.GPR.Interstate.order (Recheck.GPR.Interstate.conduct false) Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false ∧ ¬Recheck.GPR.Interstate.throughEnvoys (Recheck.GPR.Interstate.conduct false) Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.GPR.Interstate.Act.atWar Bool (Recheck.GPR.Interstate.conduct false) false) (And (@Recheck.GPR.Interstate.Act.recognized Bool (Recheck.GPR.Interstate.conduct false) false) (And (@Recheck.GPR.Interstate.openPeace Bool Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false) (And (Not (@Recheck.GPR.Interstate.Act.envoysRespected Bool (Recheck.GPR.Interstate.conduct false) false)) (And (Not (@Recheck.GPR.Interstate.order Bool (Recheck.GPR.Interstate.conduct false) Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false)) (Not (@Recheck.GPR.Interstate.throughEnvoys Bool (Recheck.GPR.Interstate.conduct false) Recheck.GPR.Interstate.next Recheck.GPR.Interstate.outcome false))))))
~~~

</details>

## S22

`Recheck.GPR.Interstate.possibility`　[Lean 声明与证明](../checks/GPR.lean#L291) · [原条 1411](../entries/06-GPR.md#1411)

若每一种允许的结局中，未达协议而了结争执都须经战争，且允许的结局一概未达协议，那么存在允许的已决结局，当且仅当存在允许的、既已决又经战争的结局。

**范围**　只谈同一桩争执，遍历其可能结局。反向取同一见证。这里没有说一定实际出现其中哪一种。

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), Recheck.GPR.Interstate.viaWar admissible settled agree war → (∀ (s : S), admissible s → ¬agree s) → ((∃ (s : S), admissible s ∧ settled s) ↔ ∃ (s : S), admissible s ∧ settled s ∧ war s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), @Recheck.GPR.Interstate.viaWar S admissible settled agree war → (∀ (s : S), admissible s → Not (agree s)) → Iff (@Exists S fun (s : S) => And (admissible s) (settled s)) (@Exists S fun (s : S) => And (admissible s) (And (settled s) (war s)))
~~~

</details>

## S23

`Recheck.GPR.Interstate.noException`　[Lean 声明与证明](../checks/GPR.lean#L298) · [原条 1411](../entries/06-GPR.md#1411)

所有允许的结局都要求未达协议而已决须经战争，这等价于不存在既允许、又未达协议且已决、却未经战争的结局。这里假定对每个结局都能判定是否经战争。

**范围**　在给定结局集上分别检查必要条件和对例外的排除。反推时只用关于战争这一谓词的逐项排中。

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), (∀ (s : S), war s ∨ ¬war s) → (Recheck.GPR.Interstate.viaWar admissible settled agree war ↔ ¬∃ (s : S), admissible s ∧ ¬agree s ∧ settled s ∧ ¬war s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (admissible settled agree war : S → Prop), (∀ (s : S), Or (war s) (Not (war s))) → Iff (@Recheck.GPR.Interstate.viaWar S admissible settled agree war) (Not (@Exists S fun (s : S) => And (admissible s) (And (Not (agree s)) (And (settled s) (Not (war s))))))
~~~

</details>
