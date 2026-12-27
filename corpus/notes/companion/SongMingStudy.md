# 宋明理学　周敦颐、张载、朱熹、王守仁的著述与讲学　·　SongMingStudy

[校记与原典位置](../SongMingStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/SongMingStudy.lean)

## S1

`Recheck.SongMingStudy.twoWordings`　[Lean 声明与证明](../checks/SongMingStudy.lean#L5)

由公于己能推到公于人，由公于人能推到能公于人，又排除了不公于己却能公于人的情形。若对公于己可以消去双重否定，则公于己与公于人、公于人与能公于人、能公于人与公于己，三组各自等价。

**范围**　《通书》〈公明〉两处分别写「公于人」和「能公于人」。从已经做到推到能做到是补入的一步。

~~~text
∀ (A B C : Prop), (A → B) → (B → C) → ¬(¬A ∧ C) → (¬¬A → A) → (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ A)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (A B C : Prop), (A → B) → (B → C) → Not (And (Not A) C) → (Not (Not A) → A) → And (Iff A B) (And (Iff B C) (Iff C A))
~~~

</details>

## S2

`Recheck.SongMingStudy.doubleNegation`　[Lean 声明与证明](../checks/SongMingStudy.lean#L12)

固定 A。若对任意 B、C，给定 A 推 B、B 推 C 及不能兼有非 A 与 C 后，总能从 C 推到 A，这条通则恰好等价于对 A 可以消去双重否定。

**范围**　A 指公于己。在通则中放开 B、C 的取值，才能反查这条逻辑条件。

~~~text
∀ (A : Prop), (∀ (B C : Prop), (A → B) → (B → C) → ¬(¬A ∧ C) → C → A) ↔ ¬¬A → A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (A : Prop), Iff (∀ (B C : Prop), (A → B) → (B → C) → Not (And (Not A) C) → C → A) (Not (Not A) → A)
~~~

</details>

## S3

`Recheck.SongMingStudy.withoutBridge`　[Lean 声明与证明](../checks/SongMingStudy.lean#L21)

可分别给 A「公于己」、B「公于人」、C「能公于人」赋值，使 A 蕴涵 B，也排除了 A 假而 C 真的情形，同时 B 真而 A 假。

**范围**　〈公明〉的两个说法在这里各占一项。所给赋值令 A、C 假而 B 真，因而没有保留从实际做到推出能做到的条件。

~~~text
∃ (A : Prop), ∃ (B : Prop), ∃ (C : Prop), (A → B) ∧ ¬(¬A ∧ C) ∧ B ∧ ¬A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists Prop fun (A : Prop) => @Exists Prop fun (B : Prop) => @Exists Prop fun (C : Prop) => And (A → B) (And (Not (And (Not A) C)) (And B (Not A)))
~~~

</details>

## S4

`Recheck.SongMingStudy.arbitrarilyMany`　[Lean 声明与证明](../checks/SongMingStudy.lean#L39)

设每一有气处沿 R 可以聚为物，每一聚处沿 R 可以散入太虚，散入太虚仍有气。由任一有气的起点，给定任意自然数 n，都有做完 n 轮聚散仍有气的终点。

**范围**　给定轮数再取一段历程，终点随轮数而定。零轮取起点。

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V : T → Prop), Recheck.SongMingStudy.Change R Q F V → ∀ (start : T), Q start → ∀ (n : Nat), ∃ (t : T), Recheck.SongMingStudy.Rounds R F V start n t ∧ Q t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V : T → Prop), @Recheck.SongMingStudy.Change T R Q F V → ∀ (start : T), Q start → ∀ (n : Nat), @Exists T fun (t : T) => And (@Recheck.SongMingStudy.Rounds T R F V start n t) (Q t)
~~~

</details>

## S5

`Recheck.SongMingStudy.laterStage`　[Lean 声明与证明](../checks/SongMingStudy.lean#L50)

若循 R 每一步的自然数序号都严格增加，则从起点经历 n 轮聚散，终点序号至少等于起点序号加 2n。

**范围**　每轮含聚、散两步。这里另给了严格增加的序号。

~~~text
∀ {T : Type} (R : T → T → Prop) (F V : T → Prop) (start t : T) (n : Nat) (rank : T → Nat), (∀ (u v : T), R u v → rank u < rank v) → Recheck.SongMingStudy.Rounds R F V start n t → rank start + 2 * n ≤ rank t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (F V : T → Prop) (start t : T) (n : Nat) (rank : T → Nat), (∀ (u v : T), R u v → @LT.lt Nat instLTNat (rank u) (rank v)) → @Recheck.SongMingStudy.Rounds T R F V start n t → @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (rank start) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 n)) (rank t)
~~~

</details>

## S6

`Recheck.SongMingStudy.noLastFormless`　[Lean 声明与证明](../checks/SongMingStudy.lean#L60)

设有气能聚、聚能散、散后仍有气，从有气处出发。若散入太虚时无形，每一步的自然数序号又严格增加，则任给一个界数，界数以后仍有一处有气而无形。

**范围**　任意晚仍能找到无形处，所用的序号条件和无形条件都须另列。

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V H : T → Prop), Recheck.SongMingStudy.Change R Q F V → ∀ (start : T), Q start → (∀ (v : T), V v → ¬H v) → ∀ (rank : T → Nat), (∀ (u v : T), R u v → rank u < rank v) → ∀ (n : Nat), ∃ (v : T), n < rank v ∧ Q v ∧ ¬H v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T : Type} (R : T → T → Prop) (Q F V H : T → Prop), @Recheck.SongMingStudy.Change T R Q F V → ∀ (start : T), Q start → (∀ (v : T), V v → Not (H v)) → ∀ (rank : T → Nat), (∀ (u v : T), R u v → @LT.lt Nat instLTNat (rank u) (rank v)) → ∀ (n : Nat), @Exists T fun (v : T) => And (@LT.lt Nat instLTNat n (rank v)) (And (Q v) (Not (H v)))
~~~

</details>

## S7

`Recheck.SongMingStudy.repeatedIndex`　[Lean 声明与证明](../checks/SongMingStudy.lean#L72)

可以只取一个位置，让聚散三项要求都成立，该处有气，任给 n 都能经过 n 轮又回到该处。此时不存在循 R 每步都严格增加的自然数序号。

**范围**　同一位置被反复使用。这份赋值检验聚散条件本身有没有写进严格先后。

~~~text
∃ (R : Unit → Unit → Prop), ∃ (Q : Unit → Prop), ∃ (F : Unit → Prop), ∃ (V : Unit → Prop), Recheck.SongMingStudy.Change R Q F V ∧ Q () ∧ (∀ (n : Nat), Recheck.SongMingStudy.Rounds R F V () n ()) ∧ ¬∃ (rank : Unit → Nat), ∀ (u v : Unit), R u v → rank u < rank v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Unit → Prop) fun (R : Unit → Unit → Prop) => @Exists (Unit → Prop) fun (Q : Unit → Prop) => @Exists (Unit → Prop) fun (F : Unit → Prop) => @Exists (Unit → Prop) fun (V : Unit → Prop) => And (@Recheck.SongMingStudy.Change Unit R Q F V) (And (Q Unit.unit) (And (∀ (n : Nat), @Recheck.SongMingStudy.Rounds Unit R F V Unit.unit n Unit.unit) (Not (@Exists (Unit → Nat) fun (rank : Unit → Nat) => ∀ (u v : Unit), R u v → @LT.lt Nat instLTNat (rank u) (rank v)))))
~~~

</details>

## S8

`Recheck.SongMingStudy.possiblePlan`　[Lean 声明与证明](../checks/SongMingStudy.lean#L100)

在每处有两种候选记法的模型中，有一份全图合乎所取邻契的全部记载，当且仅当任何两项同指一界的记载都相合。

**范围**　同一契内也可能有两项相抵。无契可查之处可以另填。

~~~text
∀ {D S : Type} (m : D → S → Bool → Prop), (∃ (f : S → Bool), Recheck.SongMingStudy.fits m f) ↔ Recheck.SongMingStudy.compatible m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S : Type} (m : D → S → Bool → Prop), Iff (@Exists (S → Bool) fun (f : S → Bool) => @Recheck.SongMingStudy.fits D S m f) (@Recheck.SongMingStudy.compatible D S m)
~~~

</details>

## S9

`Recheck.SongMingStudy.settledHere`　[Lean 声明与证明](../checks/SongMingStudy.lean#L120)

设 f 已是合乎众契的全图。任一界在所有合图中的填法都与 f 相同，当且仅当至少有一契的一条记载及于该界。

**范围**　若无记载，单改这一处仍可合乎众契。此处各界之间未添形状限制。

~~~text
∀ {D S : Type} (m : D → S → Bool → Prop) (f : S → Bool), Recheck.SongMingStudy.fits m f → ∀ (s : S), (∀ (g : S → Bool), Recheck.SongMingStudy.fits m g → g s = f s) ↔ ∃ (d : D), ∃ (b : Bool), m d s b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S : Type} (m : D → S → Bool → Prop) (f : S → Bool), @Recheck.SongMingStudy.fits D S m f → ∀ (s : S), Iff (∀ (g : S → Bool), @Recheck.SongMingStudy.fits D S m g → @Eq Bool (g s) (f s)) (@Exists D fun (d : D) => @Exists Bool fun (b : Bool) => m d s b)
~~~

</details>

## S10

`Recheck.SongMingStudy.onePlan`　[Lean 声明与证明](../checks/SongMingStudy.lean#L138)

有且只有一份合乎全部记载的全图，当且仅当同指各界的记载彼此相合，且每一处都有记载可据。

**范围**　相合保证能填成一图，各处有据又逐处固定了填法。

~~~text
∀ {D S : Type} (m : D → S → Bool → Prop), (∃ (f : S → Bool), Recheck.SongMingStudy.fits m f ∧ ∀ (g : S → Bool), Recheck.SongMingStudy.fits m g → g = f) ↔ Recheck.SongMingStudy.compatible m ∧ Recheck.SongMingStudy.covered m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S : Type} (m : D → S → Bool → Prop), Iff (@Exists (S → Bool) fun (f : S → Bool) => And (@Recheck.SongMingStudy.fits D S m f) (∀ (g : S → Bool), @Recheck.SongMingStudy.fits D S m g → @Eq (S → Bool) g f)) (And (@Recheck.SongMingStudy.compatible D S m) (@Recheck.SongMingStudy.covered D S m))
~~~

</details>

## S11

`Recheck.SongMingStudy.addRecord`　[Lean 声明与证明](../checks/SongMingStudy.lean#L150)

把新旧两批记录合在一起，给定的图合乎合并记录，当且仅当它既合旧记录又合新记录。

**范围**　合并保留两批中的每条记录。哪些契可信另须判断。

~~~text
∀ {D S : Type} (m n : D → S → Bool → Prop) (g : S → Bool), Recheck.SongMingStudy.fits (fun (d : D) (s : S) (b : Bool) => m d s b ∨ n d s b) g ↔ Recheck.SongMingStudy.fits m g ∧ Recheck.SongMingStudy.fits n g
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D S : Type} (m n : D → S → Bool → Prop) (g : S → Bool), Iff (@Recheck.SongMingStudy.fits D S (fun (d : D) (s : S) (b : Bool) => Or (m d s b) (n d s b)) g) (And (@Recheck.SongMingStudy.fits D S m g) (@Recheck.SongMingStudy.fits D S n g))
~~~

</details>

## S12

`Recheck.SongMingStudy.commonStage`　[Lean 声明与证明](../checks/SongMingStudy.lean#L160)

若每一项在某个阶段都会明白，已经明白的到下一阶段又不会失去，那么任给一张有限清单，都有一个阶段，使从此以后的每个阶段对清单上各项都已明白。

**范围**　可对这张清单取各自阶段的上界。换一张清单，所需阶段可以改变。

~~~text
∀ {X : Type} (know : Nat → X → Prop), (∀ (i : Nat) (x : X), know i x → know (i + 1) x) → (∀ (x : X), ∃ (i : Nat), know i x) → ∀ (items : List X), ∃ (n : Nat), ∀ (i : Nat), n ≤ i → ∀ (x : X), x ∈ items → know i x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (know : Nat → X → Prop), (∀ (i : Nat) (x : X), know i x → know (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i 1) x) → (∀ (x : X), @Exists Nat fun (i : Nat) => know i x) → ∀ (items : List X), @Exists Nat fun (n : Nat) => ∀ (i : Nat), @LE.le Nat instLENat n i → ∀ (x : X), @Membership.mem X (List X) (@List.instMembership X) x items → know i x
~~~

</details>

## S13

`Recheck.SongMingStudy.twice`　[Lean 声明与证明](../checks/SongMingStudy.lean#L193)

从上、下、前、后、左、右任一面转到相对的一面，再转一次，都回到原面。

**范围**　依《大学章句》絜矩六句逐对记录相应方向。

~~~text
∀ (p : Recheck.SongMingStudy.Side), Recheck.SongMingStudy.across (Recheck.SongMingStudy.across p) = p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Recheck.SongMingStudy.Side), @Eq Recheck.SongMingStudy.Side (Recheck.SongMingStudy.across (Recheck.SongMingStudy.across p)) p
~~~

</details>

## S14

`Recheck.SongMingStudy.requiredBans`　[Lean 声明与证明](../checks/SongMingStudy.lean#L198)

给定 q 与一件事 a，凡遵守絜矩六句的禁条安排都须禁止我把 a 施于 q，当且仅当我不愿从与 q 相对的一面受到 a。

**范围**　遍查所有合要求的安排，才可认出六句本身一定要求哪条禁令。个别安排还可另禁别项。

~~~text
∀ {A : Type} (bad : Recheck.SongMingStudy.Side → A → Prop) (q : Recheck.SongMingStudy.Side) (a : A), (∀ (ban : Recheck.SongMingStudy.Side → A → Prop), Recheck.SongMingStudy.measure bad ban → ban q a) ↔ bad (Recheck.SongMingStudy.across q) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (bad : Recheck.SongMingStudy.Side → A → Prop) (q : Recheck.SongMingStudy.Side) (a : A), Iff (∀ (ban : Recheck.SongMingStudy.Side → A → Prop), @Recheck.SongMingStudy.measure A bad ban → ban q a) (bad (Recheck.SongMingStudy.across q) a)
~~~

</details>

## S15

`Recheck.SongMingStudy.particularDirection`　[Lean 声明与证明](../checks/SongMingStudy.lean#L207)

可以有一项所恶和一份合乎絜矩要求的禁条，使我恶其自上而来、不得用以使下，却没有同一条向上的禁令。

**范围**　「所恶于上，毋以使下」从所受的方向换到所施的方向。

~~~text
∃ (bad : Recheck.SongMingStudy.Side → Unit → Prop), ∃ (ban : Recheck.SongMingStudy.Side → Unit → Prop), Recheck.SongMingStudy.measure bad ban ∧ bad Recheck.SongMingStudy.Side.above () ∧ ban Recheck.SongMingStudy.Side.below () ∧ ¬ban Recheck.SongMingStudy.Side.above ()
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Recheck.SongMingStudy.Side → Unit → Prop) fun (bad : Recheck.SongMingStudy.Side → Unit → Prop) => @Exists (Recheck.SongMingStudy.Side → Unit → Prop) fun (ban : Recheck.SongMingStudy.Side → Unit → Prop) => And (@Recheck.SongMingStudy.measure Unit bad ban) (And (bad Recheck.SongMingStudy.Side.above Unit.unit) (And (ban Recheck.SongMingStudy.Side.below Unit.unit) (Not (ban Recheck.SongMingStudy.Side.above Unit.unit))))
~~~

</details>

## S16

`Recheck.SongMingStudy.coveredObjects`　[Lean 声明与证明](../checks/SongMingStudy.lean#L229)

无论怎样记各事完成与否，只要选定各念所向之事都已完成，就能推出考察范围内每件事都已完成，恰以范围内每件事都有某一选定的念指向它为条件。

**范围**　这里由意及事再核对哪些事进入了视野。取完成范围恰等于所指范围，就能检验必要性。

~~~text
∀ {I X : Type} (r : I → X → Prop) (w : I → Prop) (domain : X → Prop), (∀ (a : X → Prop), Recheck.SongMingStudy.doneOn r w a → ∀ (x : X), domain x → a x) ↔ ∀ (x : X), domain x → Recheck.SongMingStudy.inView r w x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (r : I → X → Prop) (w : I → Prop) (domain : X → Prop), Iff (∀ (a : X → Prop), @Recheck.SongMingStudy.doneOn I X r w a → ∀ (x : X), domain x → a x) (∀ (x : X), domain x → @Recheck.SongMingStudy.inView I X r w x)
~~~

</details>

## S17

`Recheck.SongMingStudy.oneIntention`　[Lean 声明与证明](../checks/SongMingStudy.lean#L239)

可以只取一念、两件事，使每念都有所指，这一念已被选定，凡其所向的事都做到了，却仍有事未做到。

**范围**　所指的一件和未指的一件分开，就能查出「意有所向」的量词方向。

~~~text
∃ (r : Unit → Bool → Prop), ∃ (w : Unit → Prop), ∃ (a : Bool → Prop), (∀ (i : Unit), ∃ (x : Bool), r i x) ∧ w () ∧ Recheck.SongMingStudy.doneOn r w a ∧ ¬∀ (x : Bool), a x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Bool → Prop) fun (r : Unit → Bool → Prop) => @Exists (Unit → Prop) fun (w : Unit → Prop) => @Exists (Bool → Prop) fun (a : Bool → Prop) => And (∀ (i : Unit), @Exists Bool fun (x : Bool) => r i x) (And (w Unit.unit) (And (@Recheck.SongMingStudy.doneOn Unit Bool r w a) (Not (∀ (x : Bool), a x))))
~~~

</details>

## S18

`Recheck.SongMingStudy.everyMatter`　[Lean 声明与证明](../checks/SongMingStudy.lean#L256)

若选定的念在所指某事上未照所向去做便不诚，而每个选定的念都诚，又可对每项践履消去双重否定，那么每个选定的念都在它所指的每件事上照所向实行。

**范围**　所向为行便查有没有行，所向为去便查有没有去。两项各随这一念的所向而定。

~~~text
∀ {I X : Type} (r : I → X → Prop) (w honest : I → Prop) (aim : I → Recheck.SongMingStudy.Aim) (carry remove : I → X → Prop), (∀ (i : I) (x : X), w i → r i x → ¬Recheck.SongMingStudy.enacted aim carry remove i x → ¬honest i) → (∀ (i : I), w i → honest i) → (∀ (i : I) (x : X), ¬¬Recheck.SongMingStudy.enacted aim carry remove i x → Recheck.SongMingStudy.enacted aim carry remove i x) → ∀ (i : I) (x : X), w i → r i x → Recheck.SongMingStudy.enacted aim carry remove i x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (r : I → X → Prop) (w honest : I → Prop) (aim : I → Recheck.SongMingStudy.Aim) (carry remove : I → X → Prop), (∀ (i : I) (x : X), w i → r i x → Not (@Recheck.SongMingStudy.enacted I X aim carry remove i x) → Not (honest i)) → (∀ (i : I), w i → honest i) → (∀ (i : I) (x : X), Not (Not (@Recheck.SongMingStudy.enacted I X aim carry remove i x)) → @Recheck.SongMingStudy.enacted I X aim carry remove i x) → ∀ (i : I) (x : X), w i → r i x → @Recheck.SongMingStudy.enacted I X aim carry remove i x
~~~

</details>

## S19

`Recheck.SongMingStudy.moreThanOneMatter`　[Lean 声明与证明](../checks/SongMingStudy.lean#L266)

可取一念两事，使每念至少在所指的一件事上做到，却没有在其所指的每件事上都做到。

**范围**　这一念可以兼指两事。核过其中一件仍有另一件待查。

~~~text
∃ (r : Unit → Bool → Prop), ∃ (a : Unit → Bool → Prop), (∀ (i : Unit), ∃ (x : Bool), r i x ∧ a i x) ∧ ¬∀ (i : Unit) (x : Bool), r i x → a i x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Bool → Prop) fun (r : Unit → Bool → Prop) => @Exists (Unit → Bool → Prop) fun (a : Unit → Bool → Prop) => And (∀ (i : Unit), @Exists Bool fun (x : Bool) => And (r i x) (a i x)) (Not (∀ (i : Unit) (x : Bool), r i x → a i x))
~~~

</details>
