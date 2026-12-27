# 布兰顿　知觉的来历、承诺的撤回和序列中的推论　·　BrandomStudy

[校记与原典位置](../BrandomStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/BrandomStudy.lean)

## S1

`Recheck.BrandomStudy.developmentLaw`　[Lean 声明与证明](../checks/BrandomStudy.lean#L10)

产生关系 G 可传递，当且仅当无论取哪类内容、怎样给各知觉配表达范围，「由前项产生且能表达前项所能表达的一切」这层发展关系都可传递。

**范围**　反向让每项知觉都只表出同一内容，便能单独检验来历的传递。

~~~text
∀ {P : Type} (G : P → P → Prop), (∀ (x y z : P), G x y → G y z → G x z) ↔ ∀ {F : Type} (C : P → F → Prop) (x y z : P), Recheck.BrandomStudy.Develop G C x y → Recheck.BrandomStudy.Develop G C y z → Recheck.BrandomStudy.Develop G C x z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P : Type} (G : P → P → Prop), Iff (∀ (x y z : P), G x y → G y z → G x z) (∀ {F : Type} (C : P → F → Prop) (x y z : P), @Recheck.BrandomStudy.Develop P F G C x y → @Recheck.BrandomStudy.Develop P F G C y z → @Recheck.BrandomStudy.Develop P F G C x z)
~~~

</details>

## S2

`Recheck.BrandomStudy.lateNotice`　[Lean 声明与证明](../checks/BrandomStudy.lean#L22)

任给自然数 n，可以给依代次先后排列的知觉分派两种内容，使各代都表出第一种，第 1 至 n+1 代都不构成第 0 代的发展，第 n+2 代却构成它的发展。

**范围**　可以让另一项内容在中间各代都未被辨出。「发展」逐次与第 0 代比。

~~~text
∀ (n : Nat), ∃ (C : Nat → Bool → Prop), (∀ (i : Nat), C i false) ∧ (∀ (k : Nat), 0 < k → k < n + 2 → ¬Recheck.BrandomStudy.Develop Nat.lt C 0 k) ∧ Recheck.BrandomStudy.Develop Nat.lt C 0 (n + 2)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), @Exists (Nat → Bool → Prop) fun (C : Nat → Bool → Prop) => And (∀ (i : Nat), C i false) (And (∀ (k : Nat), @LT.lt Nat instLTNat 0 k → @LT.lt Nat instLTNat k (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2) → Not (@Recheck.BrandomStudy.Develop Nat Bool Nat.lt C 0 k)) (@Recheck.BrandomStudy.Develop Nat Bool Nat.lt C 0 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 2)))
~~~

</details>

## S3

`Recheck.BrandomStudy.noReturn`　[Lean 声明与证明](../checks/BrandomStudy.lean#L34)

可以让每一代 i 都表出编号 i 的内容，却在任意两代之间都没有既较晚又保留前项全部表达范围的发展关系。

**范围**　取每代只表出自己编号的内容即可。先后关系照旧可传递。

~~~text
∃ (C : Nat → Nat → Prop), (∀ (i : Nat), C i i) ∧ ∀ (i j : Nat), ¬Recheck.BrandomStudy.Develop Nat.lt C i j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (C : Nat → Nat → Prop) => And (∀ (i : Nat), C i i) (∀ (i j : Nat), Not (@Recheck.BrandomStudy.Develop Nat Nat Nat.lt C i j))
~~~

</details>

## S4

`Recheck.BrandomStudy.allSupports`　[Lean 声明与证明](../checks/BrandomStudy.lean#L51)

若完整保留任一套支持前提便须承担目标，撤回目标成功，当且仅当每套支持前提中至少有一项没有保留。

**范围**　要逐套检查，但各套漏去的项可以不同。

~~~text
∀ {X : Type} (S : Recheck.BrandomStudy.Family X) (K : X → Prop), Recheck.BrandomStudy.Withdrawn S K ↔ ∀ (A : X → Prop), S A → ∃ (q : X), A q ∧ ¬K q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (S : Recheck.BrandomStudy.Family X) (K : X → Prop), Iff (@Recheck.BrandomStudy.Withdrawn X S K) (∀ (A : X → Prop), S A → @Exists X fun (q : X) => And (A q) (Not (K q)))
~~~

</details>

## S5

`Recheck.BrandomStudy.greatestCriterion`　[Lean 声明与证明](../checks/BrandomStudy.lean#L70)

存在一份成功撤回目标且包含其他每一份成功保留清单的清单，当且仅当每套支持中都有一项，单留这一项就足以让人仍承担目标。

**范围**　要求的是一份能收全其他各份所留条目的清单。可以有多份各自已不能再添项的清单。

~~~text
∀ {X : Type} (S : Recheck.BrandomStudy.Family X), (∃ (K : X → Prop), Recheck.BrandomStudy.Greatest S K) ↔ ∀ (A : X → Prop), S A → ∃ (q : X), A q ∧ Recheck.BrandomStudy.Owed S fun (t : X) => t = q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (S : Recheck.BrandomStudy.Family X), Iff (@Exists (X → Prop) fun (K : X → Prop) => @Recheck.BrandomStudy.Greatest X S K) (∀ (A : X → Prop), S A → @Exists X fun (q : X) => And (A q) (@Recheck.BrandomStudy.Owed X S fun (t : X) => @Eq X t q))
~~~

</details>

## S6

`Recheck.BrandomStudy.cityTest`　[Lean 声明与证明](../checks/BrandomStudy.lean#L96)

在三城例里，撤回「费城在匹兹堡以东」成功，当且仅当既不保留直接的向东说法，也不保留逆向的向西说法，同时不把经哈里斯堡相接的两段都留下。

**范围**　前两项各自就足够，后两项合用才足够。第三座城是为检验合用而增设的。

~~~text
∀ (K : Recheck.BrandomStudy.Entry → Prop), Recheck.BrandomStudy.Withdrawn Recheck.BrandomStudy.citySupports K ↔ ¬K Recheck.BrandomStudy.Entry.east ∧ ¬K Recheck.BrandomStudy.Entry.west ∧ ¬(K Recheck.BrandomStudy.Entry.firstLeg ∧ K Recheck.BrandomStudy.Entry.lastLeg)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (K : Recheck.BrandomStudy.Entry → Prop), Iff (@Recheck.BrandomStudy.Withdrawn Recheck.BrandomStudy.Entry Recheck.BrandomStudy.citySupports K) (And (Not (K Recheck.BrandomStudy.Entry.east)) (And (Not (K Recheck.BrandomStudy.Entry.west)) (Not (And (K Recheck.BrandomStudy.Entry.firstLeg) (K Recheck.BrandomStudy.Entry.lastLeg)))))
~~~

</details>

## S7

`Recheck.BrandomStudy.noGreatest`　[Lean 声明与证明](../checks/BrandomStudy.lean#L117)

在三城的三套支持下，没有一份成功撤回的清单能把别的成功清单所保留的条目全收进来。

**范围**　分别保留东行的两段都可撤回，一并留下就会再次承担目标。

~~~text
¬∃ (K : Recheck.BrandomStudy.Entry → Prop), Recheck.BrandomStudy.Greatest Recheck.BrandomStudy.citySupports K
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@Exists (Recheck.BrandomStudy.Entry → Prop) fun (K : Recheck.BrandomStudy.Entry → Prop) => @Recheck.BrandomStudy.Greatest Recheck.BrandomStudy.Entry Recheck.BrandomStudy.citySupports K)
~~~

</details>

## S8

`Recheck.BrandomStudy.emptyRightLaw`　[Lean 声明与证明](../checks/BrandomStudy.lean#L128)

对任意 A，「A 推出空结论」与「A 不融贯」等价，当且仅当任一不融贯集合的每一个超集都不融贯。

**范围**　空结论要求无论加进哪些前提都不融贯。取空集作添加项可读出其中一向。

~~~text
∀ {X : Type} (inc : Recheck.BrandomStudy.Family X), (∀ (A : X → Prop), Recheck.BrandomStudy.EmptyRight inc A ↔ inc A) ↔ ∀ (A B : X → Prop), (∀ (q : X), A q → B q) → inc A → inc B
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (inc : Recheck.BrandomStudy.Family X), Iff (∀ (A : X → Prop), Iff (@Recheck.BrandomStudy.EmptyRight X inc A) (inc A)) (∀ (A B : X → Prop), (∀ (q : X), A q → B q) → inc A → inc B)
~~~

</details>

## S9

`Recheck.BrandomStudy.finiteWitnessAlone`　[Lean 声明与证明](../checks/BrandomStudy.lean#L147)

在自然数上把有界且含零的集判作不融贯。不融贯在有界集之间向上保持，每个不融贯集都含有界的不融贯子集。{0} 不融贯，却推不出空结论。

**范围**　把全体自然数加到 {0} 后，集合不再有界。有限见证的存在没有限制这类扩大。

~~~text
(∀ (A B : Nat → Prop), Recheck.BrandomStudy.Bounded A → Recheck.BrandomStudy.Bounded B → (∀ (q : Nat), A q → B q) → Recheck.BrandomStudy.limited A → Recheck.BrandomStudy.limited B) ∧ (∀ (A : Nat → Prop), Recheck.BrandomStudy.limited A → ∃ (Y : Nat → Prop), Recheck.BrandomStudy.Bounded Y ∧ (∀ (i : Nat), Y i → A i) ∧ Recheck.BrandomStudy.limited Y) ∧ (Recheck.BrandomStudy.limited fun (q : Nat) => q = 0) ∧ ¬Recheck.BrandomStudy.EmptyRight Recheck.BrandomStudy.limited fun (q : Nat) => q = 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (A B : Nat → Prop), Recheck.BrandomStudy.Bounded A → Recheck.BrandomStudy.Bounded B → (∀ (q : Nat), A q → B q) → Recheck.BrandomStudy.limited A → Recheck.BrandomStudy.limited B) (And (∀ (A : Nat → Prop), Recheck.BrandomStudy.limited A → @Exists (Nat → Prop) fun (Y : Nat → Prop) => And (Recheck.BrandomStudy.Bounded Y) (And (∀ (i : Nat), Y i → A i) (Recheck.BrandomStudy.limited Y))) (And (Recheck.BrandomStudy.limited fun (q : Nat) => @Eq Nat q 0) (Not (@Recheck.BrandomStudy.EmptyRight Nat Recheck.BrandomStudy.limited fun (q : Nat) => @Eq Nat q 0))))
~~~

</details>

## S10

`Recheck.BrandomStudy.deletion`　[Lean 声明与证明](../checks/BrandomStudy.lean#L164)

固定前提标准 L 和结论标准 R。任何通过检验的序列都可删去右面加上的 a，当且仅当 a 不达 R。任何通过检验的序列都可删去左面加上的 a，当且仅当 a 达到 L。

**范围**　检验规定左边全合格时右边须有一项合格。两次删除分别对所有背景量化。

~~~text
∀ {X : Type} (L R : X → Prop) (a : X), ((∀ (Γ Δ : X → Prop), Recheck.BrandomStudy.Good L R Γ (Recheck.BrandomStudy.WithItem Δ a) → Recheck.BrandomStudy.Good L R Γ Δ) ↔ ¬R a) ∧ ((∀ (Γ Δ : X → Prop), Recheck.BrandomStudy.Good L R (Recheck.BrandomStudy.WithItem Γ a) Δ → Recheck.BrandomStudy.Good L R Γ Δ) ↔ L a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (L R : X → Prop) (a : X), And (Iff (∀ (Γ Δ : X → Prop), @Recheck.BrandomStudy.Good X L R Γ (@Recheck.BrandomStudy.WithItem X Δ a) → @Recheck.BrandomStudy.Good X L R Γ Δ) (Not (R a))) (Iff (∀ (Γ Δ : X → Prop), @Recheck.BrandomStudy.Good X L R (@Recheck.BrandomStudy.WithItem X Γ a) Δ → @Recheck.BrandomStudy.Good X L R Γ Δ) (L a))
~~~

</details>

## S11

`Recheck.BrandomStudy.cutCriterion`　[Lean 声明与证明](../checks/BrandomStudy.lean#L194)

固定两侧标准，在 a 处可以对任意两组背景作切，当且仅当 a 一旦够格作结论也够格作前提。

**范围**　把第一步作结论的 a 与第二步作前提的 a 切去，合并各自剩下的背景。

~~~text
∀ {X : Type} (L R : X → Prop) (a : X), Recheck.BrandomStudy.CutAt L R a ↔ R a → L a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (L R : X → Prop) (a : X), Iff (@Recheck.BrandomStudy.CutAt X L R a) (R a → L a)
~~~

</details>

## S12

`Recheck.BrandomStudy.cutAndDeletion`　[Lean 声明与证明](../checks/BrandomStudy.lean#L218)

设 c 达到 R 恰好在 a 达到 R 而未达到 L 时，d 达到 L 恰好在 a 达到 L 或未达到 R 时。则在 a 处可以作切，分别等价于在任意背景可删右侧增添的 c、可删左侧增添的 d。

**范围**　只用 c 在结论处、d 在前提处的这两条约定。取矛盾式和排中式时须先核对取值条件。

~~~text
∀ {X : Type} (L R : X → Prop) (a c d : X), (R c ↔ R a ∧ ¬L a) → (L d ↔ L a ∨ ¬R a) → (Recheck.BrandomStudy.CutAt L R a ↔ ∀ (Γ Δ : X → Prop), Recheck.BrandomStudy.Good L R Γ (Recheck.BrandomStudy.WithItem Δ c) → Recheck.BrandomStudy.Good L R Γ Δ) ∧ (Recheck.BrandomStudy.CutAt L R a ↔ ∀ (Γ Δ : X → Prop), Recheck.BrandomStudy.Good L R (Recheck.BrandomStudy.WithItem Γ d) Δ → Recheck.BrandomStudy.Good L R Γ Δ)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (L R : X → Prop) (a c d : X), Iff (R c) (And (R a) (Not (L a))) → Iff (L d) (Or (L a) (Not (R a))) → And (Iff (@Recheck.BrandomStudy.CutAt X L R a) (∀ (Γ Δ : X → Prop), @Recheck.BrandomStudy.Good X L R Γ (@Recheck.BrandomStudy.WithItem X Δ c) → @Recheck.BrandomStudy.Good X L R Γ Δ)) (Iff (@Recheck.BrandomStudy.CutAt X L R a) (∀ (Γ Δ : X → Prop), @Recheck.BrandomStudy.Good X L R (@Recheck.BrandomStudy.WithItem X Γ d) Δ → @Recheck.BrandomStudy.Good X L R Γ Δ))
~~~

</details>

## S13

`Recheck.BrandomStudy.sameBackground`　[Lean 声明与证明](../checks/BrandomStudy.lean#L237)

固定两侧标准，在 a 处每次都用同一组前提与结论作背景的切成立，当且仅当容许两步各带背景、切后合并背景的切成立。

**范围**　在这里的赋值检验中，两种切都归结为 R(a) 蕴含 L(a)。

~~~text
∀ {X : Type} (L R : X → Prop) (a : X), Recheck.BrandomStudy.CommonCut L R a ↔ Recheck.BrandomStudy.CutAt L R a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (L R : X → Prop) (a : X), Iff (@Recheck.BrandomStudy.CommonCut X L R a) (@Recheck.BrandomStudy.CutAt X L R a)
~~~

</details>
