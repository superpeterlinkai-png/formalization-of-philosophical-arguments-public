# 《物的分析》中的事件组与点　·　Points

[校记与原典位置](../Points.md) · [逐条读法总目](../COMPANION.md) · [源文件](../Points.lean)

## S1

`Recheck.Points.Sub.trans`　[Lean 声明与证明](../Points.lean#L29)

若事件组 F 包含于 G，G 又包含于 L，则 F 包含于 L。

**范围**　对每一个事件传递一次成员关系。

~~~text
∀ {A : Type u_1} {F G L : Recheck.Points.Group A}, Recheck.Points.Sub F G → Recheck.Points.Sub G L → Recheck.Points.Sub F L
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G L : Recheck.Points.Group A}, @Recheck.Points.Sub A F G → @Recheck.Points.Sub A G L → @Recheck.Points.Sub A F L
~~~

</details>

## S2

`Recheck.Points.enough.larger`　[Lean 声明与证明](../Points.lean#L31)

若 F 至少有五件不同的事件且包含于 G，则 G 也至少有五件不同的事件。

**范围**　在大组里沿用同一个五元组。

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A}, Recheck.Points.enough F → Recheck.Points.Sub F G → Recheck.Points.enough G
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A}, @Recheck.Points.enough A F → @Recheck.Points.Sub A F G → @Recheck.Points.enough A G
~~~

</details>

## S3

`Recheck.Points.compatible.smaller`　[Lean 声明与证明](../Points.lean#L35)

若 G 的每个五项子组都满足 K 且 F 包含于 G，则 F 的每个五项子组也满足 K。

**范围**　没有另要求 F 已有五项，项目不足时检验条件空真。

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.compatible K G → Recheck.Points.Sub F G → Recheck.Points.compatible K F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.compatible A K G → @Recheck.Points.Sub A F G → @Recheck.Points.compatible A K F
~~~

</details>

## S4

`Recheck.Points.decreasing`　[Lean 声明与证明](../Points.lean#L38)

若 F 包含于 G，则能同 G 内任选四件异于自己的事件通过五项检验的事件，都能对 F 做到这一点，即 R(G) 包含于 R(F)。

**范围**　候选事件增多要逐一检查更多组合，故所得包含方向倒转。

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.Sub F G → Recheck.Points.Sub (Recheck.Points.R K G) (Recheck.Points.R K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.Sub A F G → @Recheck.Points.Sub A (@Recheck.Points.R A K G) (@Recheck.Points.R A K F)
~~~

</details>

## S5

`Recheck.Points.test`　[Lean 声明与证明](../Points.lean#L41)

F 的每个五项子组都满足 K，当且仅当 F 包含于 R(F)。

**范围**　将五项中的任一件单独取出来，与同组其余四项配对检查。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.compatible K F ↔ Recheck.Points.Sub F (Recheck.Points.R K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Iff (@Recheck.Points.compatible A K F) (@Recheck.Points.Sub A F (@Recheck.Points.R A K F))
~~~

</details>

## S6

`Recheck.Points.add`　[Lean 声明与证明](../Points.lean#L51)

若 F 的五项检验全通过，且 x 属于 R(F)，则在 F 中加入 x 后五项检验仍全通过。

**范围**　新增的五项组合都含 x。若 x 本就在组中，结论也适用。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {x : A}, Recheck.Points.compatible K F → Recheck.Points.R K F x → Recheck.Points.compatible K fun (y : A) => F y ∨ y = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {x : A}, @Recheck.Points.compatible A K F → @Recheck.Points.R A K F x → @Recheck.Points.compatible A K fun (y : A) => Or (F y) (@Eq A y x)
~~~

</details>

## S7

`Recheck.Points.fixed`　[Lean 声明与证明](../Points.lean#L59)

事件组 F 是一个点，当且仅当它至少有五项且 R(F) 与 F 相等。

**范围**　点按极大共点组定义。至少五项的要求单列。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.point K F ↔ Recheck.Points.enough F ∧ Recheck.Points.R K F = F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Iff (@Recheck.Points.point A K F) (And (@Recheck.Points.enough A F) (@Eq (A → Prop) (@Recheck.Points.R A K F) F))
~~~

</details>

## S8

`Recheck.Points.incomparable`　[Lean 声明与证明](../Points.lean#L76)

若 F、G 都是点，且 F 包含于 G，则 F 等于 G。

**范围**　极大性排除了一个点严格包含另一个点的可能。

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.point K F → Recheck.Points.point K G → Recheck.Points.Sub F G → F = G
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.point A K F → @Recheck.Points.point A K G → @Recheck.Points.Sub A F G → @Eq (Recheck.Points.Group A) F G
~~~

</details>

## S9

`Recheck.Points.insidePoint`　[Lean 声明与证明](../Points.lean#L80)

若 G 是点，F 包含于 G 且 F 至少有五项，则 F 共点。

**范围**　从组成一个点的事件中取足五项，检验条件随取子组保留。

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.point K G → Recheck.Points.Sub F G → Recheck.Points.enough F → Recheck.Points.co K F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.point A K G → @Recheck.Points.Sub A F G → @Recheck.Points.enough A F → @Recheck.Points.co A K F
~~~

</details>

## S10

`Recheck.Points.containsPoint`　[Lean 声明与证明](../Points.lean#L83)

若点 G 包含于 F，则 R(F) 也包含于 F。

**范围**　先得 R(F) 包含于 R(G)，再用 G 为不动点。

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.point K G → Recheck.Points.Sub G F → Recheck.Points.Sub (Recheck.Points.R K F) F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.point A K G → @Recheck.Points.Sub A G F → @Recheck.Points.Sub A (@Recheck.Points.R A K F) F
~~~

</details>

## S11

`Recheck.Points.withBoth`　[Lean 声明与证明](../Points.lean#L88)

若 F 共点且 R(F) 包含于 F，则 F 已是点。

**范围**　共点同时给出反向包含和足够多的成员。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.co K F → Recheck.Points.Sub (Recheck.Points.R K F) F → Recheck.Points.point K F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.co A K F → @Recheck.Points.Sub A (@Recheck.Points.R A K F) F → @Recheck.Points.point A K F
~~~

</details>

## S12

`Recheck.Points.Scan.lastAdded`　[Lean 声明与证明](../Points.lean#L106)

给定候选域 D 上的良序和 D 中任意有限一列事件。这些事件或全在 F 中，或列里有一件不在 F 中，列中凡不同于它的事件都在 F 中或排在它以前。

**范围**　在有限列里挑最后加入的一件。允许同一事件在列中多次出现。

~~~text
∀ {A : Type u_1} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D) (F : Recheck.Points.Group A) (n : Nat) (t : Fin n → A), (∀ (i : Fin n), D (t i)) → (∀ (i : Fin n), F (t i)) ∨ ∃ (i : Fin n), ¬F (t i) ∧ ∀ (j : Fin n), t j ≠ t i → F (t j) ∨ s.before (t j) (t i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D) (F : Recheck.Points.Group A) (n : Nat) (t : Fin n → A), (∀ (i : Fin n), D (t i)) → Or (∀ (i : Fin n), F (t i)) (@Exists (Fin n) fun (i : Fin n) => And (Not (F (t i))) (∀ (j : Fin n), @Ne A (t j) (t i) → Or (F (t j)) (@Recheck.Points.Scan.before A D s (t j) (t i))))
~~~

</details>

## S13

`Recheck.Points.Scan.rule`　[Lean 声明与证明](../Points.lean#L149)

给定 D 上的良序，事件 x 属于扩充所得的组，恰在 x 原属 F，或 x 在 D 中且能同原有和此前已纳入的事件通过 R 检验时。

**范围**　判定新事件时只回看较早的入选事件和初始组。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D) (x : A), s.build K F x ↔ F x ∨ D x ∧ Recheck.Points.R K (s.past K F x) x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D) (x : A), Iff (@Recheck.Points.Scan.build A D s K F x) (Or (F x) (And (D x) (@Recheck.Points.R A K (@Recheck.Points.Scan.past A D s K F x) x)))
~~~

</details>

## S14

`Recheck.Points.Scan.starts`　[Lean 声明与证明](../Points.lean#L160)

给定 D 上的良序，初始组 F 总包含于依此顺序扩充而得的组。

**范围**　保留初始项是构造的第一项约定。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D), Recheck.Points.Sub F (s.build K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D), @Recheck.Points.Sub A F (@Recheck.Points.Scan.build A D s K F)
~~~

</details>

## S15

`Recheck.Points.Scan.earlier`　[Lean 声明与证明](../Points.lean#L161)

给定 D 上的良序，对任一 x，考察 x 时已有的事件全在扩充后的组内。

**范围**　已有的事件包括 F 中每一项和较早入选的各项。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D) (x : A), Recheck.Points.Sub (s.past K F x) (s.build K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D) (x : A), @Recheck.Points.Sub A (@Recheck.Points.Scan.past A D s K F x) (@Recheck.Points.Scan.build A D s K F)
~~~

</details>

## S16

`Recheck.Points.Scan.within`　[Lean 声明与证明](../Points.lean#L164)

给定 D 上的良序，若初始组包含于 D，则扩充后仍包含于 D。

**范围**　初始成员以外的事件只从给定候选域选出。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D), Recheck.Points.Sub F D → Recheck.Points.Sub (s.build K F) D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D), @Recheck.Points.Sub A F D → @Recheck.Points.Sub A (@Recheck.Points.Scan.build A D s K F) D
~~~

</details>

## S17

`Recheck.Points.Scan.noBadFive`　[Lean 声明与证明](../Points.lean#L167)

给定 D 上的良序，若 F 包含于 D 且全部五项检验通过，则沿此良序扩充所得的组也通过全部五项检验。

**范围**　有限的五项若有新增成员，检查其中最后加入的一件就够。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D), Recheck.Points.Sub F D → Recheck.Points.compatible K F → Recheck.Points.compatible K (s.build K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D), @Recheck.Points.Sub A F D → @Recheck.Points.compatible A K F → @Recheck.Points.compatible A K (@Recheck.Points.Scan.build A D s K F)
~~~

</details>

## S18

`Recheck.Points.Scan.noMore`　[Lean 声明与证明](../Points.lean#L178)

给定 D 上的良序，若 R(F) 包含于 D，令 G 是沿此序扩充 F 的结果，则 R(G) 包含于 G。

**范围**　最初可能入选的事件都在考察范围内，结束时没有遗漏仍合格的新成员。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D), Recheck.Points.Sub (Recheck.Points.R K F) D → Recheck.Points.Sub (Recheck.Points.R K (s.build K F)) (s.build K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D), @Recheck.Points.Sub A (@Recheck.Points.R A K F) D → @Recheck.Points.Sub A (@Recheck.Points.R A K (@Recheck.Points.Scan.build A D s K F)) (@Recheck.Points.Scan.build A D s K F)
~~~

</details>

## S19

`Recheck.Points.Scan.reachesPoint`　[Lean 声明与证明](../Points.lean#L182)

给定 D 上的良序，若 R(F) 包含于 D 且 F 共点，则沿此序扩充 F 得到一个点。

**范围**　前条的反向包含同保留至少五项及通过五项检验合用。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : Recheck.Points.Scan D), Recheck.Points.Sub (Recheck.Points.R K F) D → Recheck.Points.co K F → Recheck.Points.point K (s.build K F)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop} {D : Recheck.Points.Group A} (s : @Recheck.Points.Scan A D), @Recheck.Points.Sub A (@Recheck.Points.R A K F) D → @Recheck.Points.co A K F → @Recheck.Points.point A K (@Recheck.Points.Scan.build A D s K F)
~~~

</details>

## S20

`Recheck.Points.restrictOrder`　[Lean 声明与证明](../Points.lean#L191)

若全体事件有给定的良序，则对于每个由五件互异事件组成且满足 K 的组 T，都存在 R(T) 上的良序。

**范围**　局部条件只向已通过检验的五项组索取良序。

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, (Recheck.Points.Scan fun (x : A) => True) → Recheck.Points.localOrder K
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, (@Recheck.Points.Scan A fun (x : A) => True) → @Recheck.Points.localOrder A K
~~~

</details>

## S21

`Recheck.Points.commonPoint`　[Lean 声明与证明](../Points.lean#L194)

设每个合格五项组 T 的 R(T) 都可良序。对至少有五项的 F，F 包含于 R(F)，当且仅当有一个包含 F 的点。

**范围**　条件给出点的存在，F 位于这个点之内。

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, Recheck.Points.localOrder K → Recheck.Points.enough F → (Recheck.Points.Sub F (Recheck.Points.R K F) ↔ ∃ (G : Recheck.Points.Group A), Recheck.Points.point K G ∧ Recheck.Points.Sub F G)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : Recheck.Points.Group A} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.localOrder A K → @Recheck.Points.enough A F → Iff (@Recheck.Points.Sub A F (@Recheck.Points.R A K F)) (@Exists (Recheck.Points.Group A) fun (G : Recheck.Points.Group A) => And (@Recheck.Points.point A K G) (@Recheck.Points.Sub A F G))
~~~

</details>

## S22

`Recheck.Points.throughEvent`　[Lean 声明与证明](../Points.lean#L205)

设每个合格五项组 T 的 R(T) 都可良序。任一事件 x 属于某个点，当且仅当它属于某个共点组。

**范围**　由事件所在的共点组扩充，不预先指定所得点。

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, Recheck.Points.localOrder K → ∀ (x : A), (∃ (G : Recheck.Points.Group A), Recheck.Points.point K G ∧ G x) ↔ ∃ (F : Recheck.Points.Group A), Recheck.Points.co K F ∧ F x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.localOrder A K → ∀ (x : A), Iff (@Exists (Recheck.Points.Group A) fun (G : Recheck.Points.Group A) => And (@Recheck.Points.point A K G) (G x)) (@Exists (Recheck.Points.Group A) fun (F : Recheck.Points.Group A) => And (@Recheck.Points.co A K F) (F x))
~~~

</details>

## S23

`Recheck.Points.exhaust`　[Lean 声明与证明](../Points.lean#L215)

任给自然数 k，在 k 个序号上取一个从该集合到自身的单射，则每个序号都在像中。

**范围**　用于比较两个列出五件事件的表。k 等于零时没有待取原像的序号。

~~~text
∀ (k : Nat) (f : Fin k → Fin k), (∀ (i j : Fin k), f i = f j → i = j) → ∀ (z : Fin k), ∃ (i : Fin k), f i = z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (k : Nat) (f : Fin k → Fin k), (∀ (i j : Fin k), @Eq (Fin k) (f i) (f j) → @Eq (Fin k) i j) → ∀ (z : Fin k), @Exists (Fin k) fun (i : Fin k) => @Eq (Fin k) (f i) z
~~~

</details>

## S24

`Recheck.Points.sameFive`　[Lean 声明与证明](../Points.lean#L245)

任取两份各列五项的表。若第一份的五项互异，且第一份所列的事件都在第二份里，则两份的成员类相同。

**范围**　对第二份没有预加互异的条件，表中顺序也可以不同。

~~~text
∀ {A : Type u_1} {q t : Recheck.Points.Five A}, Recheck.Points.distinct q → Recheck.Points.Sub (Recheck.Points.members q) (Recheck.Points.members t) → Recheck.Points.members q = Recheck.Points.members t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {q t : Recheck.Points.Five A}, @Recheck.Points.distinct A q → @Recheck.Points.Sub A (@Recheck.Points.members A q) (@Recheck.Points.members A t) → @Eq (A → Prop) (@Recheck.Points.members A q) (@Recheck.Points.members A t)
~~~

</details>

## S25

`Recheck.Points.covers`　[Lean 声明与证明](../Points.lean#L259)

若每个合格五项组的 R 值都可良序，则事件 x 属于某个点，当且仅当有一组五件互异的事件满足 K 并含有 x。

**范围**　从较大的组里选足五件时须把 x 本身选进来。

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, Recheck.Points.localOrder K → ∀ (x : A), (∃ (G : Recheck.Points.Group A), Recheck.Points.point K G ∧ G x) ↔ ∃ (t : Recheck.Points.Five A), Recheck.Points.distinct t ∧ K (Recheck.Points.members t) ∧ Recheck.Points.members t x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.localOrder A K → ∀ (x : A), Iff (@Exists (Recheck.Points.Group A) fun (G : Recheck.Points.Group A) => And (@Recheck.Points.point A K G) (G x)) (@Exists (Recheck.Points.Five A) fun (t : Recheck.Points.Five A) => And (@Recheck.Points.distinct A t) (And (K (@Recheck.Points.members A t)) (@Recheck.Points.members A t x)))
~~~

</details>

## S26

`Recheck.Points.Sites.shared`　[Lean 声明与证明](../Points.lean#L299)

在五处、十一件事件的例子里，F 中每五件不同的事件都有共同位置，当且仅当 F 中所有事件有一个共同位置。

**范围**　这个结论用了每个事件至多漏掉一处的安排。

~~~text
∀ {F : Recheck.Points.Group Recheck.Points.Sites.E}, Recheck.Points.compatible Recheck.Points.Sites.meet F ↔ Recheck.Points.Sites.meet F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {F : Recheck.Points.Group Recheck.Points.Sites.E}, Iff (@Recheck.Points.compatible Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (Recheck.Points.Sites.meet F)
~~~

</details>

## S27

`Recheck.Points.Sites.five`　[Lean 声明与证明](../Points.lean#L322)

对每个位置 i，指定给 i 的五项互异，全部在 i 发生，又全部属于六项组 oneEach。

**范围**　五项取处处发生的那件和四件各漏掉 i 以外一处的事件。

~~~text
∀ (i : Recheck.Points.Sites.I), Recheck.Points.distinct (Recheck.Points.Sites.quintet i) ∧ Recheck.Points.Sub (Recheck.Points.members (Recheck.Points.Sites.quintet i)) (Recheck.Points.Sites.allAt i) ∧ Recheck.Points.Sub (Recheck.Points.members (Recheck.Points.Sites.quintet i)) Recheck.Points.Sites.oneEach
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i : Recheck.Points.Sites.I), And (@Recheck.Points.distinct Recheck.Points.Sites.E (Recheck.Points.Sites.quintet i)) (And (@Recheck.Points.Sub Recheck.Points.Sites.E (@Recheck.Points.members Recheck.Points.Sites.E (Recheck.Points.Sites.quintet i)) (Recheck.Points.Sites.allAt i)) (@Recheck.Points.Sub Recheck.Points.Sites.E (@Recheck.Points.members Recheck.Points.Sites.E (Recheck.Points.Sites.quintet i)) Recheck.Points.Sites.oneEach))
~~~

</details>

## S28

`Recheck.Points.Sites.site`　[Lean 声明与证明](../Points.lean#L342)

任取五处中的一处，在该处发生的全部事件构成一个点。

**范围**　固定一处后，十一件事件中恰有两件不在这一处发生。

~~~text
∀ (i : Recheck.Points.Sites.I), Recheck.Points.point Recheck.Points.Sites.meet (Recheck.Points.Sites.allAt i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i : Recheck.Points.Sites.I), @Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet (Recheck.Points.Sites.allAt i)
~~~

</details>

## S29

`Recheck.Points.Sites.allSites`　[Lean 声明与证明](../Points.lean#L353)

在这个事件表中，F 是点恰在有一处使 F 等于在那里发生的全部事件所成的组时。

**范围**　由共处性找到这一处，再由点的极大性取到该处的整列。

~~~text
∀ (F : Recheck.Points.Group Recheck.Points.Sites.E), Recheck.Points.point Recheck.Points.Sites.meet F ↔ ∃ (i : Recheck.Points.Sites.I), F = Recheck.Points.Sites.allAt i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (F : Recheck.Points.Group Recheck.Points.Sites.E), Iff (@Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (@Exists Recheck.Points.Sites.I fun (i : Recheck.Points.Sites.I) => @Eq (Recheck.Points.Group Recheck.Points.Sites.E) F (Recheck.Points.Sites.allAt i))
~~~

</details>

## S30

`Recheck.Points.Sites.everywhere`　[Lean 声明与证明](../Points.lean#L361)

在这张表内，每件事件都属于至少一个点。

**范围**　点可随事件而变，公式没有要求它是唯一的。

~~~text
∀ (x : Recheck.Points.Sites.E), ∃ (F : Recheck.Points.Group Recheck.Points.Sites.E), Recheck.Points.point Recheck.Points.Sites.meet F ∧ F x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Points.Sites.E), @Exists (Recheck.Points.Group Recheck.Points.Sites.E) fun (F : Recheck.Points.Group Recheck.Points.Sites.E) => And (@Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (F x)
~~~

</details>

## S31

`Recheck.Points.Sites.residual`　[Lean 声明与证明](../Points.lean#L374)

任取事件 x，它能与六项组 oneEach 通过 R 检验，当且仅当 x 是处处出现的事件 none。

**范围**　其余事件各漏一处，再选四件漏掉其他位置的事件即可检出。

~~~text
∀ (x : Recheck.Points.Sites.E), Recheck.Points.R Recheck.Points.Sites.meet Recheck.Points.Sites.oneEach x ↔ x = none
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Points.Sites.E), Iff (@Recheck.Points.R Recheck.Points.Sites.E Recheck.Points.Sites.meet Recheck.Points.Sites.oneEach x) (@Eq Recheck.Points.Sites.E x (@none (Prod Recheck.Points.Sites.I Bool)))
~~~

</details>

## S32

`Recheck.Points.Sites.noInner`　[Lean 声明与证明](../Points.lean#L411)

没有一个点作为事件组被包含在六项组 oneEach 中。

**范围**　每个点都收进了六项组遗漏的事件。

~~~text
¬∃ (F : Recheck.Points.Group Recheck.Points.Sites.E), Recheck.Points.point Recheck.Points.Sites.meet F ∧ Recheck.Points.Sub F Recheck.Points.Sites.oneEach
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@Exists (Recheck.Points.Group Recheck.Points.Sites.E) fun (F : Recheck.Points.Group Recheck.Points.Sites.E) => And (@Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (@Recheck.Points.Sub Recheck.Points.Sites.E F Recheck.Points.Sites.oneEach))
~~~

</details>

## S33

`Recheck.Points.Sites.finiteOrder`　[Lean 声明与证明](../Points.lean#L427)

对表中每个有共同位置的五项组 T，R(T) 都能良序。

**范围**　按事件的有限编号继承顺序。

~~~text
Recheck.Points.localOrder Recheck.Points.Sites.meet
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Points.localOrder Recheck.Points.Sites.E Recheck.Points.Sites.meet
~~~

</details>

## S34

`Recheck.Points.Sites.conditionNotSufficient`　[Lean 声明与证明](../Points.lean#L439)

在这张表中，每个合格五项组的 R 值都可良序，每件事件都在某个合格五项组中。六项组 oneEach 至少有五项，R(oneEach) 非空并且包含于 oneEach，但 oneEach 内没有点。

**范围**　单看 R(F) 包含于 F，会漏掉寻找内部共点组时仍需满足的条件。

~~~text
Recheck.Points.localOrder Recheck.Points.Sites.meet ∧ (∀ (x : Recheck.Points.Sites.E), ∃ (t : Recheck.Points.Five Recheck.Points.Sites.E), Recheck.Points.distinct t ∧ Recheck.Points.Sites.meet (Recheck.Points.members t) ∧ Recheck.Points.members t x) ∧ Recheck.Points.enough Recheck.Points.Sites.oneEach ∧ (∃ (x : Recheck.Points.Sites.E), Recheck.Points.R Recheck.Points.Sites.meet Recheck.Points.Sites.oneEach x) ∧ Recheck.Points.Sub (Recheck.Points.R Recheck.Points.Sites.meet Recheck.Points.Sites.oneEach) Recheck.Points.Sites.oneEach ∧ ¬∃ (F : Recheck.Points.Group Recheck.Points.Sites.E), Recheck.Points.point Recheck.Points.Sites.meet F ∧ Recheck.Points.Sub F Recheck.Points.Sites.oneEach
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Points.localOrder Recheck.Points.Sites.E Recheck.Points.Sites.meet) (And (∀ (x : Recheck.Points.Sites.E), @Exists (Recheck.Points.Five Recheck.Points.Sites.E) fun (t : Recheck.Points.Five Recheck.Points.Sites.E) => And (@Recheck.Points.distinct Recheck.Points.Sites.E t) (And (Recheck.Points.Sites.meet (@Recheck.Points.members Recheck.Points.Sites.E t)) (@Recheck.Points.members Recheck.Points.Sites.E t x))) (And (@Recheck.Points.enough Recheck.Points.Sites.E Recheck.Points.Sites.oneEach) (And (@Exists Recheck.Points.Sites.E fun (x : Recheck.Points.Sites.E) => @Recheck.Points.R Recheck.Points.Sites.E Recheck.Points.Sites.meet Recheck.Points.Sites.oneEach x) (And (@Recheck.Points.Sub Recheck.Points.Sites.E (@Recheck.Points.R Recheck.Points.Sites.E Recheck.Points.Sites.meet Recheck.Points.Sites.oneEach) Recheck.Points.Sites.oneEach) (Not (@Exists (Recheck.Points.Group Recheck.Points.Sites.E) fun (F : Recheck.Points.Group Recheck.Points.Sites.E) => And (@Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (@Recheck.Points.Sub Recheck.Points.Sites.E F Recheck.Points.Sites.oneEach)))))))
~~~

</details>

## S35

`Recheck.Points.Sites.reversedConclusion`　[Lean 声明与证明](../Points.lean#L450)

对每个位置 i，指定的五项组共点，有一个点包含这个组，组内却没有任何点。

**范围**　在同一组上直接比较两个包含方向。

~~~text
∀ (i : Recheck.Points.Sites.I), Recheck.Points.co Recheck.Points.Sites.meet (Recheck.Points.members (Recheck.Points.Sites.quintet i)) ∧ (∃ (F : Recheck.Points.Group Recheck.Points.Sites.E), Recheck.Points.point Recheck.Points.Sites.meet F ∧ Recheck.Points.Sub (Recheck.Points.members (Recheck.Points.Sites.quintet i)) F) ∧ ¬∃ (F : Recheck.Points.Group Recheck.Points.Sites.E), Recheck.Points.point Recheck.Points.Sites.meet F ∧ Recheck.Points.Sub F (Recheck.Points.members (Recheck.Points.Sites.quintet i))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (i : Recheck.Points.Sites.I), And (@Recheck.Points.co Recheck.Points.Sites.E Recheck.Points.Sites.meet (@Recheck.Points.members Recheck.Points.Sites.E (Recheck.Points.Sites.quintet i))) (And (@Exists (Recheck.Points.Group Recheck.Points.Sites.E) fun (F : Recheck.Points.Group Recheck.Points.Sites.E) => And (@Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (@Recheck.Points.Sub Recheck.Points.Sites.E (@Recheck.Points.members Recheck.Points.Sites.E (Recheck.Points.Sites.quintet i)) F)) (Not (@Exists (Recheck.Points.Group Recheck.Points.Sites.E) fun (F : Recheck.Points.Group Recheck.Points.Sites.E) => And (@Recheck.Points.point Recheck.Points.Sites.E Recheck.Points.Sites.meet F) (@Recheck.Points.Sub Recheck.Points.Sites.E F (@Recheck.Points.members Recheck.Points.Sites.E (Recheck.Points.Sites.quintet i))))))
~~~

</details>

## S36

`Recheck.Points.innerCriterion`　[Lean 声明与证明](../Points.lean#L462)

若每个合格五项组的 R 值都可良序，则任一 F 内有一个点，当且仅当存在一个共点组 L，使 L 和 R(L) 都包含于 F。

**范围**　从 L 开始扩充。新增者只能来自 R(L)，于是整个点仍在 F 中。

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, Recheck.Points.localOrder K → ∀ (F : Recheck.Points.Group A), (∃ (G : Recheck.Points.Group A), Recheck.Points.point K G ∧ Recheck.Points.Sub G F) ↔ ∃ (L : Recheck.Points.Group A), Recheck.Points.co K L ∧ Recheck.Points.Sub L F ∧ Recheck.Points.Sub (Recheck.Points.R K L) F
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.localOrder A K → ∀ (F : Recheck.Points.Group A), Iff (@Exists (Recheck.Points.Group A) fun (G : Recheck.Points.Group A) => And (@Recheck.Points.point A K G) (@Recheck.Points.Sub A G F)) (@Exists (Recheck.Points.Group A) fun (L : Recheck.Points.Group A) => And (@Recheck.Points.co A K L) (And (@Recheck.Points.Sub A L F) (@Recheck.Points.Sub A (@Recheck.Points.R A K L) F)))
~~~

</details>

## S37

`Recheck.Points.commonAny`　[Lean 声明与证明](../Points.lean#L472)

若每个合格五项组的 R 值都可良序，则 F 被某个点包含，当且仅当能找出五件互异的事件，使它们同 F 合起来后每五项都满足 K。

**范围**　这五件可以同 F 已有的成员重合，因而也适用于原来不足五项的组。

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, Recheck.Points.localOrder K → ∀ (F : Recheck.Points.Group A), (∃ (G : Recheck.Points.Group A), Recheck.Points.point K G ∧ Recheck.Points.Sub F G) ↔ ∃ (t : Recheck.Points.Five A), Recheck.Points.distinct t ∧ Recheck.Points.compatible K fun (x : A) => F x ∨ Recheck.Points.members t x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {K : Recheck.Points.Group A → Prop}, @Recheck.Points.localOrder A K → ∀ (F : Recheck.Points.Group A), Iff (@Exists (Recheck.Points.Group A) fun (G : Recheck.Points.Group A) => And (@Recheck.Points.point A K G) (@Recheck.Points.Sub A F G)) (@Exists (Recheck.Points.Five A) fun (t : Recheck.Points.Five A) => And (@Recheck.Points.distinct A t) (@Recheck.Points.compatible A K fun (x : A) => Or (F x) (@Recheck.Points.members A t x)))
~~~

</details>

## S38

`Recheck.Points.Pair.order`　[Lean 声明与证明](../Points.lean#L489)

在两排各五件的例子里，若五件互异的事件同排，它们的 R 值便可良序。

**范围**　由行号和列号给出十项次序，再限于所需范围。

~~~text
Recheck.Points.localOrder Recheck.Points.Pair.oneSide
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Points.localOrder Recheck.Points.Pair.E Recheck.Points.Pair.oneSide
~~~

</details>

## S39

`Recheck.Points.Pair.allEvents`　[Lean 声明与证明](../Points.lean#L502)

在两排事件的例子中，每件事件都在某个点里。

**范围**　完整的一排给出了这样的点。

~~~text
∀ (x : Recheck.Points.Pair.E), ∃ (G : Recheck.Points.Group Recheck.Points.Pair.E), Recheck.Points.point Recheck.Points.Pair.oneSide G ∧ G x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Points.Pair.E), @Exists (Recheck.Points.Group Recheck.Points.Pair.E) fun (G : Recheck.Points.Group Recheck.Points.Pair.E) => And (@Recheck.Points.point Recheck.Points.Pair.E Recheck.Points.Pair.oneSide G) (G x)
~~~

</details>

## S40

`Recheck.Points.Pair.together`　[Lean 声明与证明](../Points.lean#L507)

在两排的模型里，凡组成一个点的事件都在同一排。

**范围**　五项检验要求它们同排，点又至少有五项。

~~~text
∀ (G : Recheck.Points.Group Recheck.Points.Pair.E), Recheck.Points.point Recheck.Points.Pair.oneSide G → Recheck.Points.Pair.oneSide G
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (G : Recheck.Points.Group Recheck.Points.Pair.E), @Recheck.Points.point Recheck.Points.Pair.E Recheck.Points.Pair.oneSide G → Recheck.Points.Pair.oneSide G
~~~

</details>

## S41

`Recheck.Points.Pair.tooSmall`　[Lean 声明与证明](../Points.lean#L533)

在两排的模型里，每件事件都在某个点里。由两排第 0 项组成的组包含于自己的 R 值，却没有一个点同时包含这两件事件。

**范围**　两项还不够做五项检验，因而组内检验条件空真。

~~~text
(∀ (x : Recheck.Points.Pair.E), ∃ (G : Recheck.Points.Group Recheck.Points.Pair.E), Recheck.Points.point Recheck.Points.Pair.oneSide G ∧ G x) ∧ Recheck.Points.Sub Recheck.Points.Pair.two (Recheck.Points.R Recheck.Points.Pair.oneSide Recheck.Points.Pair.two) ∧ ¬∃ (G : Recheck.Points.Group Recheck.Points.Pair.E), Recheck.Points.point Recheck.Points.Pair.oneSide G ∧ Recheck.Points.Sub Recheck.Points.Pair.two G
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x : Recheck.Points.Pair.E), @Exists (Recheck.Points.Group Recheck.Points.Pair.E) fun (G : Recheck.Points.Group Recheck.Points.Pair.E) => And (@Recheck.Points.point Recheck.Points.Pair.E Recheck.Points.Pair.oneSide G) (G x)) (And (@Recheck.Points.Sub Recheck.Points.Pair.E Recheck.Points.Pair.two (@Recheck.Points.R Recheck.Points.Pair.E Recheck.Points.Pair.oneSide Recheck.Points.Pair.two)) (Not (@Exists (Recheck.Points.Group Recheck.Points.Pair.E) fun (G : Recheck.Points.Group Recheck.Points.Pair.E) => And (@Recheck.Points.point Recheck.Points.Pair.E Recheck.Points.Pair.oneSide G) (@Recheck.Points.Sub Recheck.Points.Pair.E Recheck.Points.Pair.two G))))
~~~

</details>

## S42

`Recheck.Points.separated`　[Lean 声明与证明](../Points.lean#L557)

任取五件互异的事件，若没有一处同时发生头两件事，则该组至少有五项，对要求有共同位置的 R 检验没有任何事件合格，而且该组内没有点。

**范围**　这里保留事件所占位置的任意关系，只规定头两件不相交。

~~~text
∀ {A : Type u_1} {X : Type u_2} (atSite : A → X → Prop) (t : Recheck.Points.Five A), Recheck.Points.distinct t → (∀ (p : X), atSite (t 0) p → ¬atSite (t 1) p) → Recheck.Points.enough (Recheck.Points.members t) ∧ (∀ (x : A), ¬Recheck.Points.R (Recheck.Points.share atSite) (Recheck.Points.members t) x) ∧ ¬∃ (G : Recheck.Points.Group A), Recheck.Points.point (Recheck.Points.share atSite) G ∧ Recheck.Points.Sub G (Recheck.Points.members t)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {X : Type u_2} (atSite : A → X → Prop) (t : Recheck.Points.Five A), @Recheck.Points.distinct A t → (∀ (p : X), atSite (t 0) p → Not (atSite (t 1) p)) → And (@Recheck.Points.enough A (@Recheck.Points.members A t)) (And (∀ (x : A), Not (@Recheck.Points.R A (@Recheck.Points.share A X atSite) (@Recheck.Points.members A t) x)) (Not (@Exists (Recheck.Points.Group A) fun (G : Recheck.Points.Group A) => And (@Recheck.Points.point A (@Recheck.Points.share A X atSite) G) (@Recheck.Points.Sub A G (@Recheck.Points.members A t)))))
~~~

</details>
