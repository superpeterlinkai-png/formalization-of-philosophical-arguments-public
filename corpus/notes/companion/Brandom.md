# 布兰顿的火柴例子与理由的重查　·　Brandom

[校记与原典位置](../Brandom.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Brandom.lean)

## S1

`Recheck.Brandom.throughoutCons`　[Lean 声明与证明](../checks/Brandom.lean#L31)

从状态 s 起先做 e、再做余下各步，整个过程逐段合格，当且仅当 s 合格，且从做完 e 的状态起，余下过程逐段合格。

**范围**　逐段检查包括空前缀和整个序列，因而起点与终点都算在内。

~~~text
∀ {S E : Type} (step : S → E → S) (ok : S → Prop) (s : S) (e : E) (es : List E), Recheck.Brandom.throughout step ok s (e :: es) ↔ ok s ∧ Recheck.Brandom.throughout step ok (step s e) es
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S E : Type} (step : S → E → S) (ok : S → Prop) (s : S) (e : E) (es : List E), Iff (@Recheck.Brandom.throughout S E step ok s (@List.cons E e es)) (And (ok s) (@Recheck.Brandom.throughout S E step ok (step s e) es))
~~~

</details>

## S2

`Recheck.Brandom.safePaths`　[Lean 声明与证明](../checks/Brandom.lean#L47)

任何合格状态做一次获准的改变后仍合格，当且仅当从任何合格起点出发，凡逐步查表都获准的有限序列，每个前缀结束时都合格。

**范围**　反向取单步序列。这个条件容许表格把一些原可通过的改变留下复查。

~~~text
∀ {S E : Type} (step : S → E → S) (ok : S → Prop) (clear : S → E → Prop), (∀ (s : S) (e : E), ok s → clear s e → ok (step s e)) ↔ ∀ (s : S) (es : List E), ok s → Recheck.Brandom.passes step clear s es → Recheck.Brandom.throughout step ok s es
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S E : Type} (step : S → E → S) (ok : S → Prop) (clear : S → E → Prop), Iff (∀ (s : S) (e : E), ok s → clear s e → ok (step s e)) (∀ (s : S) (es : List E), ok s → @Recheck.Brandom.passes S E step clear s es → @Recheck.Brandom.throughout S E step ok s es)
~~~

</details>

## S3

`Recheck.Brandom.exactPaths`　[Lean 声明与证明](../checks/Brandom.lean#L66)

若在每一合格状态上，一步获准恰好等于改变后仍合格，那么从合格起点出发，任何有限序列逐步查表都获准，当且仅当每个前缀结束时都合格。

**范围**　每步用走到的当前状态查表。起点合格才能开始沿用单步等价。

~~~text
∀ {S E : Type} (step : S → E → S) (ok : S → Prop) (clear : S → E → Prop), (∀ (s : S) (e : E), ok s → (clear s e ↔ ok (step s e))) → ∀ (s : S) (es : List E), ok s → (Recheck.Brandom.passes step clear s es ↔ Recheck.Brandom.throughout step ok s es)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S E : Type} (step : S → E → S) (ok : S → Prop) (clear : S → E → Prop), (∀ (s : S) (e : E), ok s → Iff (clear s e) (ok (step s e))) → ∀ (s : S) (es : List E), ok s → Iff (@Recheck.Brandom.passes S E step clear s es) (@Recheck.Brandom.throughout S E step ok s es)
~~~

</details>

## S4

`Recheck.Brandom.listCriterion`　[Lean 声明与证明](../checks/Brandom.lean#L123)

在火柴推论可用的任意背景下，六种改动中的任一种获准，当且仅当作了该项改动后推论仍可用。

**范围**　可加入或撤去关于磁场、法拉第笼、缺氧的前提。判准按书中设例给定。

~~~text
∀ (s : Recheck.Brandom.Background) (e : Recheck.Brandom.Edit), Recheck.Brandom.usable s → (Recheck.Brandom.cleared s e ↔ Recheck.Brandom.usable (Recheck.Brandom.change s e))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s : Recheck.Brandom.Background) (e : Recheck.Brandom.Edit), Recheck.Brandom.usable s → Iff (Recheck.Brandom.cleared s e) (Recheck.Brandom.usable (Recheck.Brandom.change s e))
~~~

</details>

## S5

`Recheck.Brandom.pathCriterion`　[Lean 声明与证明](../checks/Brandom.lean#L131)

从推论可用的背景出发，六种改动所成的任意有限序列逐步查表都获准，当且仅当每段改动结束后推论都可用。

**范围**　每次加减前提都随即更新查表所用的背景。

~~~text
∀ (s : Recheck.Brandom.Background) (es : List Recheck.Brandom.Edit), Recheck.Brandom.usable s → (Recheck.Brandom.passes Recheck.Brandom.change Recheck.Brandom.cleared s es ↔ Recheck.Brandom.throughout Recheck.Brandom.change Recheck.Brandom.usable s es)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s : Recheck.Brandom.Background) (es : List Recheck.Brandom.Edit), Recheck.Brandom.usable s → Iff (@Recheck.Brandom.passes Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.cleared s es) (@Recheck.Brandom.throughout Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.usable s es)
~~~

</details>

## S6

`Recheck.Brandom.sequence`　[Lean 声明与证明](../checks/Brandom.lean#L141)

起初火柴推论可用，加入强磁场后暂停，再加入笼内条件后可用。此后加入缺氧或撤去笼内条件，都会使推论暂停。

**范围**　最后两项分别从已有磁场和笼内条件的同一背景出发。所查的是还能否凭当前理由推出点燃。

~~~text
Recheck.Brandom.usable Recheck.Brandom.basic ∧ ¬Recheck.Brandom.usable (Recheck.Brandom.change Recheck.Brandom.basic Recheck.Brandom.Edit.addField) ∧ Recheck.Brandom.usable (Recheck.Brandom.run Recheck.Brandom.change Recheck.Brandom.basic [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.addCage]) ∧ ¬Recheck.Brandom.usable (Recheck.Brandom.run Recheck.Brandom.change Recheck.Brandom.basic [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.addCage, Recheck.Brandom.Edit.addLow]) ∧ ¬Recheck.Brandom.usable (Recheck.Brandom.run Recheck.Brandom.change Recheck.Brandom.basic [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.addCage, Recheck.Brandom.Edit.dropCage])
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.Brandom.usable Recheck.Brandom.basic) (And (Not (Recheck.Brandom.usable (Recheck.Brandom.change Recheck.Brandom.basic Recheck.Brandom.Edit.addField))) (And (Recheck.Brandom.usable (@Recheck.Brandom.run Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.nil Recheck.Brandom.Edit))))) (And (Not (Recheck.Brandom.usable (@Recheck.Brandom.run Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addLow (@List.nil Recheck.Brandom.Edit))))))) (Not (Recheck.Brandom.usable (@Recheck.Brandom.run Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.dropCage (@List.nil Recheck.Brandom.Edit))))))))))
~~~

</details>

## S7

`Recheck.Brandom.frozen`　[Lean 声明与证明](../checks/Brandom.lean#L150)

原有笼内条件时推论可用，加入磁场、撤去笼内条件各自单查都获准。加入磁场后再查，撤去笼内条件就不获准。按此顺序都做完，推论不可用。

**范围**　一直沿用起初的表，会漏掉后来撤去保护条件的影响。

~~~text
Recheck.Brandom.usable Recheck.Brandom.protectedNow ∧ (∀ (e : Recheck.Brandom.Edit), e ∈ [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.dropCage] → Recheck.Brandom.cleared Recheck.Brandom.protectedNow e) ∧ ¬Recheck.Brandom.cleared Recheck.Brandom.protectedField Recheck.Brandom.Edit.dropCage ∧ ¬Recheck.Brandom.usable (Recheck.Brandom.run Recheck.Brandom.change Recheck.Brandom.protectedNow [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.dropCage])
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.Brandom.usable Recheck.Brandom.protectedNow) (And (∀ (e : Recheck.Brandom.Edit), @Membership.mem Recheck.Brandom.Edit (List Recheck.Brandom.Edit) (@List.instMembership Recheck.Brandom.Edit) e (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.dropCage (@List.nil Recheck.Brandom.Edit))) → Recheck.Brandom.cleared Recheck.Brandom.protectedNow e) (And (Not (Recheck.Brandom.cleared Recheck.Brandom.protectedField Recheck.Brandom.Edit.dropCage)) (Not (Recheck.Brandom.usable (@Recheck.Brandom.run Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.protectedNow (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.dropCage (@List.nil Recheck.Brandom.Edit))))))))
~~~

</details>

## S8

`Recheck.Brandom.order`　[Lean 声明与证明](../checks/Brandom.lean#L169)

从初始背景出发，先加笼内再加磁场与次序颠倒得到相同的最终背景。前一路径每一步推论都可用，后一路径中途曾经不可用。

**范围**　终点相同，第一步所能使用的理由随加入的先后而异。

~~~text
Recheck.Brandom.run Recheck.Brandom.change Recheck.Brandom.basic [Recheck.Brandom.Edit.addCage, Recheck.Brandom.Edit.addField] = Recheck.Brandom.run Recheck.Brandom.change Recheck.Brandom.basic [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.addCage] ∧ Recheck.Brandom.throughout Recheck.Brandom.change Recheck.Brandom.usable Recheck.Brandom.basic [Recheck.Brandom.Edit.addCage, Recheck.Brandom.Edit.addField] ∧ ¬Recheck.Brandom.throughout Recheck.Brandom.change Recheck.Brandom.usable Recheck.Brandom.basic [Recheck.Brandom.Edit.addField, Recheck.Brandom.Edit.addCage]
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq Recheck.Brandom.Background (@Recheck.Brandom.run Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.nil Recheck.Brandom.Edit)))) (@Recheck.Brandom.run Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.nil Recheck.Brandom.Edit))))) (And (@Recheck.Brandom.throughout Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.usable Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.nil Recheck.Brandom.Edit)))) (Not (@Recheck.Brandom.throughout Recheck.Brandom.Background Recheck.Brandom.Edit Recheck.Brandom.change Recheck.Brandom.usable Recheck.Brandom.basic (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addField (@List.cons Recheck.Brandom.Edit Recheck.Brandom.Edit.addCage (@List.nil Recheck.Brandom.Edit))))))
~~~

</details>
