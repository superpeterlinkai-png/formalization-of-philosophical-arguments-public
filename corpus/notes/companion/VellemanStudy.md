# 维勒曼　医生的预告、护士的传记与合作的起点　·　VellemanStudy

[校记与原典位置](../VellemanStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/VellemanStudy.lean)

## S1

`Recheck.VellemanStudy.cautiousFits`　[Lean 声明与证明](../checks/VellemanStudy.lean#L17)

地点相等和是否在证据表 E 中可判定时，以下护士反应符合记录。医生沉默就不动，说手术室 s 或 E 内地点就照办，其他地点一概不动。

**范围**　这给出一种相容的反应。记录已把沉默时的结果定为原地不动。

~~~text
∀ {D : Type} [inst : DecidableEq D] (s : D) (E : D → Prop) [inst_1 : DecidablePred E], Recheck.VellemanStudy.Fits s E (Recheck.VellemanStudy.cautious s E)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} [inst : DecidableEq D] (s : D) (E : D → Prop) [inst_1 : @DecidablePred D E], @Recheck.VellemanStudy.Fits D s E (@Recheck.VellemanStudy.cautious D inst s E inst_1)
~~~

</details>

## S2

`Recheck.VellemanStudy.supported`　[Lean 声明与证明](../checks/VellemanStudy.lean#L22)

地点相等与表 E 的归属可判定。所有符合记录的护士在医生说 d 时都送病人去 d，当且仅当 d 是手术室或已列入 E。

**范围**　表外可以用谨慎反应作检验，医生预告该处时护士并不转送。

~~~text
∀ {D : Type} [inst : DecidableEq D] (s : D) (E : D → Prop) [inst : DecidablePred E] (d : D), (∀ (f : Option D → Option D), Recheck.VellemanStudy.Fits s E f → f (some d) = some d) ↔ d = s ∨ E d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} [inst : DecidableEq D] (s : D) (E : D → Prop) [inst : @DecidablePred D E] (d : D), Iff (∀ (f : Option D → Option D), @Recheck.VellemanStudy.Fits D s E f → @Eq (Option D) (f (@some D d)) (@some D d)) (Or (@Eq D d s) (E d))
~~~

</details>

## S3

`Recheck.VellemanStudy.untried`　[Lean 声明与证明](../checks/VellemanStudy.lean#L36)

地点相等可判定，化验室有别于手术室，E 为空。可以有两种符合记录的反应，医生改说化验室时，前一种送去化验室，后一种原地不动。

**范围**　两种反应都在医生沉默时不动，在他说手术室时送去手术室。

~~~text
∀ {D : Type} [inst : DecidableEq D] (s lab : D), lab ≠ s → ∃ (f : Option D → Option D), ∃ (g : Option D → Option D), Recheck.VellemanStudy.Fits s (fun (x : D) => False) f ∧ Recheck.VellemanStudy.Fits s (fun (x : D) => False) g ∧ f (some lab) = some lab ∧ g (some lab) = none
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} [inst : DecidableEq D] (s lab : D), @Ne D lab s → @Exists (Option D → Option D) fun (f : Option D → Option D) => @Exists (Option D → Option D) fun (g : Option D → Option D) => And (@Recheck.VellemanStudy.Fits D s (fun (x : D) => False) f) (And (@Recheck.VellemanStudy.Fits D s (fun (x : D) => False) g) (And (@Eq (Option D) (f (@some D lab)) (@some D lab)) (@Eq (Option D) (g (@some D lab)) (@none D))))
~~~

</details>

## S4

`Recheck.VellemanStudy.entry`　[Lean 声明与证明](../checks/VellemanStudy.lean#L49)

地点相等与 E 的归属可判定。传记写 d，医生据此作答。所有合记录的护士反应都能使这句记载准确，当且仅当医生读到 d 就说 d，且 d 是手术室或已列入 E。

**范围**　从传记所写到医生所说，再到病人所去，经过两次取值。

~~~text
∀ {D : Type} [inst : DecidableEq D] (s : D) (E : D → Prop) [inst : DecidablePred E] (readBack : D → Option D) (d : D), Recheck.VellemanStudy.Assured s E readBack d ↔ readBack d = some d ∧ (d = s ∨ E d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} [inst : DecidableEq D] (s : D) (E : D → Prop) [inst : @DecidablePred D E] (readBack : D → Option D) (d : D), Iff (@Recheck.VellemanStudy.Assured D s E readBack d) (And (@Eq (Option D) (readBack d) (@some D d)) (Or (@Eq D d s) (E d)))
~~~

</details>

## S5

`Recheck.VellemanStudy.twoReaders`　[Lean 声明与证明](../checks/VellemanStudy.lean#L63)

设化验室有别于手术室且已列入可判定的 E，地点相等可判定。传记写手术室时，照读者与总说手术室者说法相同，记载都有保证。改写化验室，照读者仍有保证。后者恰在写手术室时有保证，写化验室则没有。

**范围**　两位医生在手术室这一条记录上的表现相同。改写传记时，第二位仍坚持原有愿望。

~~~text
∀ {D : Type} [inst : DecidableEq D] (s lab : D), lab ≠ s → ∀ (E : D → Prop) [inst : DecidablePred E], E lab → let echo := fun (d : D) => some d; let want := fun (x : D) => some s; echo s = want s ∧ Recheck.VellemanStudy.Assured s E echo s ∧ Recheck.VellemanStudy.Assured s E want s ∧ Recheck.VellemanStudy.Assured s E echo lab ∧ (∀ (d : D), Recheck.VellemanStudy.Assured s E want d ↔ d = s) ∧ ¬Recheck.VellemanStudy.Assured s E want lab
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} [inst : DecidableEq D] (s lab : D), @Ne D lab s → ∀ (E : D → Prop) [inst : @DecidablePred D E], E lab → let echo := fun (d : D) => @some D d; let want := fun (x : D) => @some D s; And (@Eq (Option D) (echo s) (want s)) (And (@Recheck.VellemanStudy.Assured D s E echo s) (And (@Recheck.VellemanStudy.Assured D s E want s) (And (@Recheck.VellemanStudy.Assured D s E echo lab) (And (∀ (d : D), Iff (@Recheck.VellemanStudy.Assured D s E want d) (@Eq D d s)) (Not (@Recheck.VellemanStudy.Assured D s E want lab))))))
~~~

</details>

## S6

`Recheck.VellemanStudy.contrarian`　[Lean 声明与证明](../checks/VellemanStudy.lean#L80)

只给两处可选，护士对医生说的每处都照办。若医生总说传记所写的另一处，就没有一个预先写下的地点能与最后所去相同。

**范围**　取反发生在读完预告以后，护士随后仍按医生说的转送。

~~~text
∀ (f : Option Bool → Option Bool), (∀ (d : Bool), f (some d) = some d) → ¬∃ (d : Bool), f (some !d) = some d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Option Bool → Option Bool), (∀ (d : Bool), @Eq (Option Bool) (f (@some Bool d)) (@some Bool d)) → Not (@Exists Bool fun (d : Bool) => @Eq (Option Bool) (f (@some Bool (not d))) (@some Bool d))
~~~

</details>

## S7

`Recheck.VellemanStudy.earlierBelief`　[Lean 声明与证明](../checks/VellemanStudy.lean#L89)

化验室有别于手术室且已列入 E。对任何相容的护士反应，先前「不会去化验室」的信念，在医生说手术室所得的结果上为真，在他说化验室所得的结果上为假。

**范围**　两次代入都保持先前信念的内容。

~~~text
∀ {D : Type} (s lab : D), lab ≠ s → ∀ (E : D → Prop), E lab → ∀ (f : Option D → Option D), Recheck.VellemanStudy.Fits s E f → let earlier := fun (outcome : Option D) => outcome ≠ some lab; earlier (f (some s)) ∧ ¬earlier (f (some lab))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D : Type} (s lab : D), @Ne D lab s → ∀ (E : D → Prop), E lab → ∀ (f : Option D → Option D), @Recheck.VellemanStudy.Fits D s E f → let earlier := fun (outcome : Option D) => @Ne (Option D) outcome (@some D lab); And (earlier (f (@some D s))) (Not (earlier (f (@some D lab))))
~~~

</details>

## S8

`Recheck.VellemanStudy.cannotStart`　[Lean 声明与证明](../checks/VellemanStudy.lean#L102)

从第零刻起计时。若甲每次行动都要求乙较早行动过，乙每次行动也要求甲较早行动过，则每个时刻二人都不行动。

**范围**　只要有行动就可取最早一次。相互等待会要求有更早一次。

~~~text
∀ (a b : Nat → Prop), Recheck.VellemanStudy.Waits a b → Recheck.VellemanStudy.Waits b a → ∀ (t : Nat), ¬a t ∧ ¬b t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b : Nat → Prop), Recheck.VellemanStudy.Waits a b → Recheck.VellemanStudy.Waits b a → ∀ (t : Nat), And (Not (a t)) (Not (b t))
~~~

</details>

## S9

`Recheck.VellemanStudy.oneGoesFirst`　[Lean 声明与证明](../checks/VellemanStudy.lean#L117)

可以安排两条自然数时间上的行动记录，使甲有行动当且仅当乙有行动，甲确有行动，乙每次行动前都已有甲的行动，而甲并非每次行动前都已有乙的行动。

**范围**　两人都行动这一点，和谁要先等到对方行动，得分别检查。

~~~text
∃ (a : Nat → Prop), ∃ (b : Nat → Prop), ((∃ (t : Nat), a t) ↔ ∃ (t : Nat), b t) ∧ (∃ (t : Nat), a t) ∧ Recheck.VellemanStudy.Waits b a ∧ ¬Recheck.VellemanStudy.Waits a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Prop) fun (a : Nat → Prop) => @Exists (Nat → Prop) fun (b : Nat → Prop) => And (Iff (@Exists Nat fun (t : Nat) => a t) (@Exists Nat fun (t : Nat) => b t)) (And (@Exists Nat fun (t : Nat) => a t) (And (Recheck.VellemanStudy.Waits b a) (Not (Recheck.VellemanStudy.Waits a b))))
~~~

</details>

## S10

`Recheck.VellemanStudy.withoutFirst`　[Lean 声明与证明](../checks/VellemanStudy.lean#L130)

在整数时刻上，两条记录可以让甲确有行动，又让甲每次行动都有更早的乙的行动，乙每次行动都有更早的甲的行动。

**范围**　两人每刻都行动就满足条件。这份记录没有最早一次行动。

~~~text
∃ (a : Int → Prop), ∃ (b : Int → Prop), (∃ (t : Int), a t) ∧ (∀ (t : Int), a t → ∃ (u : Int), u < t ∧ b u) ∧ ∀ (t : Int), b t → ∃ (u : Int), u < t ∧ a u
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Int → Prop) fun (a : Int → Prop) => @Exists (Int → Prop) fun (b : Int → Prop) => And (@Exists Int fun (t : Int) => a t) (And (∀ (t : Int), a t → @Exists Int fun (u : Int) => And (@LT.lt Int Int.instLTInt u t) (b u)) (∀ (t : Int), b t → @Exists Int fun (u : Int) => And (@LT.lt Int Int.instLTInt u t) (a u)))
~~~

</details>
