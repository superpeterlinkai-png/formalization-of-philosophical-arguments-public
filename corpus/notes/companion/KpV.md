# 康德的版本异文、转录与推理条件　·　KpV

[校记与原典位置](../Kant-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/KpV.lean)

## S1

`Recheck.KpV.adviceAndMeans`　[Lean 声明与证明](../checks/KpV.lean#L8) · [原条 0343](../entries/02-KpV.md#0343)

把这项劝告的适用范围规定为同时具有免于晚年匮乏的目的和须自己预备的条件。二者具备时便适用年轻时工作储蓄的劝告。无须自备时就不能沿用这项理由。

**范围**　AA V 20–21、25。advised 限于以须自备为由的这项劝告。

~~~text
∀ {A : Type} (aim mustProvide advised : A → Prop), (∀ (a : A), advised a ↔ aim a ∧ mustProvide a) → (∀ (a : A), aim a → mustProvide a → advised a) ∧ ∀ (a : A), ¬mustProvide a → ¬advised a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (aim mustProvide advised : A → Prop), (∀ (a : A), Iff (advised a) (And (aim a) (mustProvide a))) → And (∀ (a : A), aim a → mustProvide a → advised a) (∀ (a : A), Not (mustProvide a) → Not (advised a))
~~~

</details>

## S2

`Recheck.KpV.expectationOfReturn`　[Lean 声明与证明](../checks/KpV.lean#L15) · [原条 0353](../entries/02-KpV.md#0353)

若凡无人能举证的寄存都可否认，且否认的许可使返还预期消失，则任何一笔依赖返还预期的寄存都不可能同时无人能举证。

**范围**　AA V 27。许可对预期的作用和寄存对预期的依赖是为说明寄存消失而列出的两个前提。

~~~text
∀ {D : Type} (entrusted unprovable mayDeny expects : D → Prop), (∀ (d : D), unprovable d → mayDeny d) → (∀ (d : D), mayDeny d → ¬expects d) → (∀ (d : D), entrusted d → expects d) → ¬∃ (d : D), entrusted d ∧ unprovable d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} (entrusted unprovable mayDeny expects : D → Prop), (∀ (d : D), unprovable d → mayDeny d) → (∀ (d : D), mayDeny d → Not (expects d)) → (∀ (d : D), entrusted d → expects d) → Not (@Exists D fun (d : D) => And (entrusted d) (unprovable d))
~~~

</details>

## S3

`Recheck.KpV.meansPresupposeDeposit`　[Lean 声明与证明](../checks/KpV.lean#L24) · [原条 0354](../entries/02-KpV.md#0354)

康德所举寄存使增加财产的准则在这里取得一项可用的手段。若普遍化使这种手段的使用条件消失，就不能既实际使用这项手段，又把该准则当作普遍法则。

**范围**　AA V 27。这里只检验这种以寄存为条件的手段。

~~~text
∀ (usesDeposit depositViable asLaw : Prop), (usesDeposit → depositViable) → (asLaw → ¬depositViable) → ¬(usesDeposit ∧ asLaw)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (usesDeposit depositViable asLaw : Prop), (usesDeposit → depositViable) → (asLaw → Not depositViable) → Not (And usesDeposit asLaw)
~~~

</details>

## S4

`Recheck.KpV.remainingIsNotAdvancing`　[Lean 声明与证明](../checks/KpV.lean#L29) · [原条 0453](../entries/02-KpV.md#0453)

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

`Recheck.KpV.incentiveCoverage`　[Lean 声明与证明](../checks/KpV.lean#L42) · [原条 0474](../entries/02-KpV.md#0474)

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

`Recheck.KpV.characterAndPlight`　[Lean 声明与证明](../checks/KpV.lean#L54) · [原条 0485](../entries/02-KpV.md#0485)

听者想成为有这种品格的人，却不愿处在他遭受痛苦的境地。因此在这次效法愿望中可区分品格和境况。

**范围**　AA V 156 的括注。两个对象都依同一听者的愿望来区别。

~~~text
∀ {X : Type} (wishes : X → Prop) (character situation : X), wishes character → ¬wishes situation → character ≠ situation
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (wishes : X → Prop) (character situation : X), wishes character → Not (wishes situation) → @Ne X character situation
~~~

</details>

## S7

`Recheck.KpV.theMaximOfRevenge`　[Lean 声明与证明](../checks/KpV.lean#L59) · [原条 0516](../entries/02-KpV.md#0516)

若一项准则作为人人的规则会自相冲突，而实践法则须能作为人人的规则，则虽已采纳这项准则，它也不具备实践法则的效力。

**范围**　AA V 19。这里在同一条复仇准则上说明冲突对法则地位的影响。

~~~text
∀ (adopted coherentForAll isLaw : Prop), (isLaw → coherentForAll) → adopted → ¬coherentForAll → adopted ∧ ¬isLaw
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (adopted coherentForAll isLaw : Prop), (isLaw → coherentForAll) → adopted → Not coherentForAll → And adopted (Not isLaw)
~~~

</details>

## S8

`Recheck.KpV.categoriesOfModality`　[Lean 声明与证明](../checks/KpV.lean#L64)

若凡属义务的规定都归入自由的模态范畴，而模态规定都只把向道德原则的过渡作为可能引入，则每项义务规定既属模态，也只在这一范围内引入过渡。

**范围**　依 AA V 66–67，表中的位置和紧随表后的过渡说明分别列作前提。

~~~text
∀ {X : Type} (duty modality problematic : X → Prop), (∀ (x : X), duty x → modality x) → (∀ (x : X), modality x → problematic x) → ∀ (x : X), duty x → modality x ∧ problematic x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (duty modality problematic : X → Prop), (∀ (x : X), duty x → modality x) → (∀ (x : X), modality x → problematic x) → ∀ (x : X), duty x → And (modality x) (problematic x)
~~~

</details>
