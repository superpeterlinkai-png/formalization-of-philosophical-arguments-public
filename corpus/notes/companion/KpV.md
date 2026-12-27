# 康德的版本异文、转录与推理条件　·　KpV

[校记与原典位置](../Kant-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/KpV.lean)

## S1

`Recheck.KpV.counsel`　[Lean 声明与证明](../checks/KpV.lean#L10) · [原条 0343](../entries/02-KpV.md#0343)

同一条劝告可以准确适用于有该目的且须自备的所有人，同时有人符合这两个条件却没照办，也有人有该目的、无需自备、未受此要求。

**范围**　把劝告的适用与照办分别记录。这里故意只保留无须自备与须自备两种处境，未声称储蓄能保证免于贫乏。

~~~text
∃ (aim : PhilosophyLean.KantPracticalJudgment.Person → Prop), ∃ (needsOwn : PhilosophyLean.KantPracticalJudgment.Person → Prop), ∃ (advised : PhilosophyLean.KantPracticalJudgment.Person → Prop), ∃ (saves : PhilosophyLean.KantPracticalJudgment.Person → Prop), (∀ (a : PhilosophyLean.KantPracticalJudgment.Person), advised a ↔ aim a ∧ needsOwn a) ∧ (∃ (a : PhilosophyLean.KantPracticalJudgment.Person), aim a ∧ needsOwn a ∧ advised a ∧ ¬saves a) ∧ ∃ (b : PhilosophyLean.KantPracticalJudgment.Person), aim b ∧ ¬needsOwn b ∧ ¬advised b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (aim : PhilosophyLean.KantPracticalJudgment.Person → Prop) => @Exists (PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (needsOwn : PhilosophyLean.KantPracticalJudgment.Person → Prop) => @Exists (PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (advised : PhilosophyLean.KantPracticalJudgment.Person → Prop) => @Exists (PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (saves : PhilosophyLean.KantPracticalJudgment.Person → Prop) => And (∀ (a : PhilosophyLean.KantPracticalJudgment.Person), Iff (advised a) (And (aim a) (needsOwn a))) (And (@Exists PhilosophyLean.KantPracticalJudgment.Person fun (a : PhilosophyLean.KantPracticalJudgment.Person) => And (aim a) (And (needsOwn a) (And (advised a) (Not (saves a))))) (@Exists PhilosophyLean.KantPracticalJudgment.Person fun (b : PhilosophyLean.KantPracticalJudgment.Person) => And (aim b) (And (Not (needsOwn b)) (Not (advised b)))))
~~~

</details>

## S2

`Recheck.KpV.knownToEach`　[Lean 声明与证明](../checks/KpV.lean#L21) · [原条 0353](../entries/02-KpV.md#0353)

可以给二人安排寄存与知情关系，使每人都获准抵赖，每人都恰好知道所有获准者有此许可，人人向他人寄存，无人向自己寄存，而且并非凡获准抵赖者都无人期待他返还寄存物。

**范围**　知道许可按如实通报填写。保留返还预期以检验“众所周知”是否已经包含 Public 所要求的预期消失。

~~~text
∃ (d : PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person), ∃ (knows : PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop), (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), knows a b ↔ d.mayDeny b) ∧ (∀ (b : PhilosophyLean.KantPracticalJudgment.Person), d.mayDeny b) ∧ (∀ (a : PhilosophyLean.KantPracticalJudgment.Person), ¬d.entrusts a a) ∧ (∀ (a : PhilosophyLean.KantPracticalJudgment.Person), ∃ (b : PhilosophyLean.KantPracticalJudgment.Person), d.entrusts a b) ∧ ¬PhilosophyLean.KantCritiques.KpV.Public d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person) fun (d : PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person) => @Exists (PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (knows : PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop) => And (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), Iff (knows a b) (@PhilosophyLean.KantCritiques.KpV.Deposit.mayDeny PhilosophyLean.KantPracticalJudgment.Person d b)) (And (∀ (b : PhilosophyLean.KantPracticalJudgment.Person), @PhilosophyLean.KantCritiques.KpV.Deposit.mayDeny PhilosophyLean.KantPracticalJudgment.Person d b) (And (∀ (a : PhilosophyLean.KantPracticalJudgment.Person), Not (@PhilosophyLean.KantCritiques.KpV.Deposit.entrusts PhilosophyLean.KantPracticalJudgment.Person d a a)) (And (∀ (a : PhilosophyLean.KantPracticalJudgment.Person), @Exists PhilosophyLean.KantPracticalJudgment.Person fun (b : PhilosophyLean.KantPracticalJudgment.Person) => @PhilosophyLean.KantCritiques.KpV.Deposit.entrusts PhilosophyLean.KantPracticalJudgment.Person d a b) (Not (@PhilosophyLean.KantCritiques.KpV.Public PhilosophyLean.KantPracticalJudgment.Person d)))))
~~~

</details>

## S3

`Recheck.KpV.proofOfDeposit`　[Lean 声明与证明](../checks/KpV.lean#L34) · [原条 0354](../entries/02-KpV.md#0354)

若每个保管人都可抵赖，可抵赖而无凭据时返还预期消失，且有无凭据可判，就有每一笔寄存都有凭据。另有一种安排，确有寄存，每笔寄存都有凭据，仍有相异的甲、乙，乙可抵赖、甲对乙无凭据却预期乙返还。

**范围**　“有据”可以随一对当事人而变。后半举一例仍有预期但没有相应交付，并保留另一笔有据的交付。

~~~text
∀ (d : PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person) (recorded : PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop), (∀ (b : PhilosophyLean.KantPracticalJudgment.Person), d.mayDeny b) → (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), d.mayDeny b → ¬recorded a b → ¬d.expectsReturn a b) → ∀ [dRec : (a b : PhilosophyLean.KantPracticalJudgment.Person) → Decidable (recorded a b)], (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), d.entrusts a b → recorded a b) ∧ ∃ (e : PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person), ∃ (doc : PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop), PhilosophyLean.KantCritiques.KpV.Viable e ∧ (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), e.entrusts a b → doc a b) ∧ ∃ (a : PhilosophyLean.KantPracticalJudgment.Person), ∃ (b : PhilosophyLean.KantPracticalJudgment.Person), a ≠ b ∧ e.mayDeny b ∧ ¬doc a b ∧ e.expectsReturn a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (d : PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person) (recorded : PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop), (∀ (b : PhilosophyLean.KantPracticalJudgment.Person), @PhilosophyLean.KantCritiques.KpV.Deposit.mayDeny PhilosophyLean.KantPracticalJudgment.Person d b) → (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), @PhilosophyLean.KantCritiques.KpV.Deposit.mayDeny PhilosophyLean.KantPracticalJudgment.Person d b → Not (recorded a b) → Not (@PhilosophyLean.KantCritiques.KpV.Deposit.expectsReturn PhilosophyLean.KantPracticalJudgment.Person d a b)) → ∀ [dRec : (a b : PhilosophyLean.KantPracticalJudgment.Person) → Decidable (recorded a b)], And (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), @PhilosophyLean.KantCritiques.KpV.Deposit.entrusts PhilosophyLean.KantPracticalJudgment.Person d a b → recorded a b) (@Exists (PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person) fun (e : PhilosophyLean.KantCritiques.KpV.Deposit PhilosophyLean.KantPracticalJudgment.Person) => @Exists (PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (doc : PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop) => And (@PhilosophyLean.KantCritiques.KpV.Viable PhilosophyLean.KantPracticalJudgment.Person e) (And (∀ (a b : PhilosophyLean.KantPracticalJudgment.Person), @PhilosophyLean.KantCritiques.KpV.Deposit.entrusts PhilosophyLean.KantPracticalJudgment.Person e a b → doc a b) (@Exists PhilosophyLean.KantPracticalJudgment.Person fun (a : PhilosophyLean.KantPracticalJudgment.Person) => @Exists PhilosophyLean.KantPracticalJudgment.Person fun (b : PhilosophyLean.KantPracticalJudgment.Person) => And (@Ne PhilosophyLean.KantPracticalJudgment.Person a b) (And (@PhilosophyLean.KantCritiques.KpV.Deposit.mayDeny PhilosophyLean.KantPracticalJudgment.Person e b) (And (Not (doc a b)) (@PhilosophyLean.KantCritiques.KpV.Deposit.expectsReturn PhilosophyLean.KantPracticalJudgment.Person e a b))))))
~~~

</details>

## S4

`Recheck.KpV.remainingIsNotAdvancing`　[Lean 声明与证明](../checks/KpV.lean#L54) · [原条 0453](../entries/02-KpV.md#0453)

在这个模型中，持续追求与始终在场等价。而且可以一直在场，只达到第一项，始终没有达到第二项。

**范围**　第一半反读原证明，第二半保留第零项和成果不失，用不进展的情形检验第 456 项的额外前提。

~~~text
∀ (r : PhilosophyLean.KantCritiques.KpV.Progress Unit), (PhilosophyLean.KantCritiques.KpV.Pursuit r () ↔ PhilosophyLean.KantCritiques.KpV.Continuance r ()) ∧ ∃ (s : PhilosophyLean.KantCritiques.KpV.Progress Unit), ∃ (met : Nat → Nat → Prop), PhilosophyLean.KantCritiques.KpV.Pursuit s () ∧ met 0 0 ∧ (∀ (i n m : Nat), met i n → n ≤ m → met i m) ∧ (∀ (n : Nat), ¬met 1 n) ∧ ¬PhilosophyLean.KantCritiques.KpV.Progression.EventuallyAll met
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (r : PhilosophyLean.KantCritiques.KpV.Progress Unit), And (Iff (@PhilosophyLean.KantCritiques.KpV.Pursuit Unit r Unit.unit) (@PhilosophyLean.KantCritiques.KpV.Continuance Unit r Unit.unit)) (@Exists (PhilosophyLean.KantCritiques.KpV.Progress Unit) fun (s : PhilosophyLean.KantCritiques.KpV.Progress Unit) => @Exists (Nat → Nat → Prop) fun (met : Nat → Nat → Prop) => And (@PhilosophyLean.KantCritiques.KpV.Pursuit Unit s Unit.unit) (And (met 0 0) (And (∀ (i n m : Nat), met i n → @LE.le Nat instLENat n m → met i m) (And (∀ (n : Nat), Not (met 1 n)) (Not (PhilosophyLean.KantCritiques.KpV.Progression.EventuallyAll met))))))
~~~

</details>

## S5

`Recheck.KpV.incentiveCoverage`　[Lean 声明与证明](../checks/KpV.lean#L67) · [原条 0474](../entries/02-KpV.md#0474)

在考察的行为全都合规的条件下，没有一件具有道德价值，当且仅当每件都由求福动机规定。

**范围**　反向用经典逻辑消去双重否定，并沿用模型仅列两类根据的限制。仍不能指认具体是怕受罚或求报偿。

~~~text
∀ {X : Type} (scene : X → PhilosophyLean.KantCritiques.KpV.Deed), (∀ (x : X), (scene x).conforms) → ((¬∃ (x : X), PhilosophyLean.KantCritiques.KpV.Worth (scene x)) ↔ ∀ (x : X), PhilosophyLean.KantCritiques.KpV.HappinessMotive (scene x))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (scene : X → PhilosophyLean.KantCritiques.KpV.Deed), (∀ (x : X), (scene x).conforms) → Iff (Not (@Exists X fun (x : X) => PhilosophyLean.KantCritiques.KpV.Worth (scene x))) (∀ (x : X), PhilosophyLean.KantCritiques.KpV.HappinessMotive (scene x))
~~~

</details>

## S6

`Recheck.KpV.completeTable`　[Lean 声明与证明](../checks/KpV.lean#L81) · [原条 0485](../entries/02-KpV.md#0485)

在每一私利都有独立候选解释的表里，筛选对全部候选都等价于有道德价值，恰好当每个利益都已排除。

**范围**　必要性逐个用只依赖这一项的解释来测试。若几个利益须联合作用或没有对应的候选解释，整表都须排除的结论便须重审。

~~~text
∀ (lost : PhilosophyLean.KantCritiques.KpV.Examples.Interest → Prop), (∀ (x : Option PhilosophyLean.KantCritiques.KpV.Examples.Interest), PhilosophyLean.KantCritiques.KpV.Examples.Survives PhilosophyLean.KantCritiques.KpV.Examples.singleStake lost x ↔ PhilosophyLean.KantCritiques.KpV.Worth (PhilosophyLean.KantCritiques.KpV.Examples.refusal x)) ↔ ∀ (i : PhilosophyLean.KantCritiques.KpV.Examples.Interest), lost i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (lost : PhilosophyLean.KantCritiques.KpV.Examples.Interest → Prop), Iff (∀ (x : Option PhilosophyLean.KantCritiques.KpV.Examples.Interest), Iff (@PhilosophyLean.KantCritiques.KpV.Examples.Survives (Option PhilosophyLean.KantCritiques.KpV.Examples.Interest) PhilosophyLean.KantCritiques.KpV.Examples.Interest PhilosophyLean.KantCritiques.KpV.Examples.singleStake lost x) (PhilosophyLean.KantCritiques.KpV.Worth (PhilosophyLean.KantCritiques.KpV.Examples.refusal x))) (∀ (i : PhilosophyLean.KantCritiques.KpV.Examples.Interest), lost i)
~~~

</details>

## S7

`Recheck.KpV.conflicted`　[Lean 声明与证明](../checks/KpV.lean#L96) · [原条 0516](../entries/02-KpV.md#0516)

可安排两条要求和两种行动。说话者采纳报复（true），只承认它约束自己，报复并无普遍效力，另一条（false）有普遍效力。两条中，说话者承认它对所有人有效当且仅当它有普遍效力。两条各有行动可满足，却没有同一行动能兼顾两条。

**范围**　把采纳和承认效力分成两个关系。冲突由这一次必须报复和必须克制的行动条件构成。另一个要求的具体内容是为显示相容性而设的。

~~~text
∃ (adopted : Bool → Prop), ∃ (lawful : Bool → Prop), ∃ (recognizes : Bool → PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop), ∃ (fulfills : Bool → Bool → Prop), adopted true ∧ ¬lawful true ∧ (∀ (k : Bool), PhilosophyLean.KantPracticalJudgment.Practical.RecognizesUniversalScope (recognizes k) PhilosophyLean.KantPracticalJudgment.Person.speaker ↔ lawful k) ∧ PhilosophyLean.KantPracticalJudgment.Practical.OwnWillOnly (recognizes true) PhilosophyLean.KantPracticalJudgment.Person.speaker ∧ lawful false ∧ (∀ (k : Bool), ∃ (act : Bool), fulfills k act) ∧ ¬∃ (act : Bool), fulfills true act ∧ fulfills false act
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (adopted : Bool → Prop) => @Exists (Bool → Prop) fun (lawful : Bool → Prop) => @Exists (Bool → PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop) fun (recognizes : Bool → PhilosophyLean.KantPracticalJudgment.Person → PhilosophyLean.KantPracticalJudgment.Person → Prop) => @Exists (Bool → Bool → Prop) fun (fulfills : Bool → Bool → Prop) => And (adopted true) (And (Not (lawful true)) (And (∀ (k : Bool), Iff (@PhilosophyLean.KantPracticalJudgment.Practical.RecognizesUniversalScope PhilosophyLean.KantPracticalJudgment.Person (recognizes k) PhilosophyLean.KantPracticalJudgment.Person.speaker) (lawful k)) (And (@PhilosophyLean.KantPracticalJudgment.Practical.OwnWillOnly PhilosophyLean.KantPracticalJudgment.Person (recognizes true) PhilosophyLean.KantPracticalJudgment.Person.speaker) (And (lawful false) (And (∀ (k : Bool), @Exists Bool fun (act : Bool) => fulfills k act) (Not (@Exists Bool fun (act : Bool) => And (fulfills true act) (fulfills false act))))))))
~~~

</details>

## S8

`Recheck.KpV.oneSubject`　[Lean 声明与证明](../checks/KpV.lean#L120)

可用真、假标出主体和场合。具有这项好恶的只能是真主体，且他在两场合都有。v 对他在真场合有效、假场合无效，因而未覆盖所有有此好恶的场合。w 覆盖所有有此好恶的场合，却未对所有主体和场合有效。

**范围**　只固定同一个有此偏好的主体，改变他的处境就能检出 v 的不足。

~~~text
∃ (likes : Bool → Bool → Prop), ∃ (v : Bool → Bool → Prop), ∃ (w : Bool → Bool → Prop), likes true true ∧ v true true ∧ ¬PhilosophyLean.KantCritiques.KpV.Reading.Shared likes v ∧ PhilosophyLean.KantCritiques.KpV.Reading.Shared likes w ∧ ¬PhilosophyLean.KantCritiques.KpV.Universal w ∧ (∀ (a i : Bool), likes a i → a = true) ∧ likes true false ∧ ¬v true false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (likes : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (v : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (w : Bool → Bool → Prop) => And (likes true true) (And (v true true) (And (Not (@PhilosophyLean.KantCritiques.KpV.Reading.Shared Bool Bool likes v)) (And (@PhilosophyLean.KantCritiques.KpV.Reading.Shared Bool Bool likes w) (And (Not (@PhilosophyLean.KantCritiques.KpV.Universal Bool Bool w)) (And (∀ (a i : Bool), likes a i → @Eq Bool a true) (And (likes true false) (Not (v true false))))))))
~~~

</details>
