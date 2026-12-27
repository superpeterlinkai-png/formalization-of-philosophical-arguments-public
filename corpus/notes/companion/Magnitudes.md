# 弗雷格的量域与关系合成的交换律　·　Magnitudes

[校记与原典位置](../Magnitudes.md) · [逐条读法总目](../COMPANION.md) · [源文件](../Magnitudes.lean)

## S1

`Recheck.Magnitudes.assoc`　[Lean 声明与证明](../Magnitudes.lean#L47)

任给三个关系 a、b、c，(a⋄b)⋄c 等于 a⋄(b⋄c)。

**范围**　先走 a 再走 b 写作 a⋄b。改变括号只改写两个中间项的见证。

~~~text
∀ {A : Type u_1} (a b c : Recheck.Magnitudes.Rel A), Recheck.Magnitudes.seq (Recheck.Magnitudes.seq a b) c = Recheck.Magnitudes.seq a (Recheck.Magnitudes.seq b c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a b c : Recheck.Magnitudes.Rel A), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.seq A a b) c) (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.seq A b c))
~~~

</details>

## S2

`Recheck.Magnitudes.turn`　[Lean 声明与证明](../Magnitudes.lean#L54)

任给两个关系，先合成再取逆，等于先将二者各自取逆再按相反顺序合成。

**范围**　合成时次序倒转，沿同一中间项走回去。

~~~text
∀ {A : Type u_1} (a b : Recheck.Magnitudes.Rel A), Recheck.Magnitudes.rev (Recheck.Magnitudes.seq a b) = Recheck.Magnitudes.seq (Recheck.Magnitudes.rev b) (Recheck.Magnitudes.rev a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a b : Recheck.Magnitudes.Rel A), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.rev A (@Recheck.Magnitudes.seq A a b)) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.rev A b) (@Recheck.Magnitudes.rev A a))
~~~

</details>

## S3

`Recheck.Magnitudes.twice`　[Lean 声明与证明](../Magnitudes.lean#L58)

对任一关系连续取逆两次，仍是原关系。

**范围**　逆关系由交换首项和末项定义。

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A), Recheck.Magnitudes.rev (Recheck.Magnitudes.rev a) = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.rev A (@Recheck.Magnitudes.rev A a)) a
~~~

</details>

## S4

`Recheck.Magnitudes.diag`　[Lean 声明与证明](../Magnitudes.lean#L60)

若 a 的逆是单值的，则先走 a 再走它的逆能从 x 到 y，恰在 x 等于 y 且 x 是 a 的一个首项时。

**范围**　须先保证从 x 能沿 a 走出一步。

~~~text
∀ {A : Type u_1} {a : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.single (Recheck.Magnitudes.rev a) → ∀ (x y : A), Recheck.Magnitudes.seq a (Recheck.Magnitudes.rev a) x y ↔ x = y ∧ Recheck.Magnitudes.first a x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {a : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.single A (@Recheck.Magnitudes.rev A a) → ∀ (x y : A), Iff (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.rev A a) x y) (And (@Eq A x y) (@Recheck.Magnitudes.first A a x))
~~~

</details>

## S5

`Recheck.Magnitudes.MinusOne.same`　[Lean 声明与证明](../Magnitudes.lean#L67)

若 P 满足 Ψ 除第七行外的条件 M，a、b 都在 P 中，则 a⋄a⁻＝b⁻⋄b。

**范围**　左边取 a 的首项，右边取 b 的末项，用到二者范围相同。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.seq a (Recheck.Magnitudes.rev a) = Recheck.Magnitudes.seq (Recheck.Magnitudes.rev b) b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.rev A a)) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.rev A b) b)
~~~

</details>

## S6

`Recheck.Magnitudes.MinusOne.zero`　[Lean 声明与证明](../Magnitudes.lean#L72)

若 P 满足 M，a、b 都在 P 中，则 a⋄a⁻＝b⋄b⁻。

**范围**　由此可用任一成员表示同一个零关系。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.seq a (Recheck.Magnitudes.rev a) = Recheck.Magnitudes.seq b (Recheck.Magnitudes.rev b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.rev A a)) (@Recheck.Magnitudes.seq A b (@Recheck.Magnitudes.rev A b))
~~~

</details>

## S7

`Recheck.Magnitudes.MinusOne.unitL`　[Lean 声明与证明](../Magnitudes.lean#L75)

若 P 满足 M，a、b 都在 P 中，则 (a⋄a⁻)⋄b＝b。

**范围**　检验用 a 得到的零关系放在 b 左面。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.seq (Recheck.Magnitudes.seq a (Recheck.Magnitudes.rev a)) b = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.rev A a)) b) b
~~~

</details>

## S8

`Recheck.Magnitudes.MinusOne.unitR`　[Lean 声明与证明](../Magnitudes.lean#L84)

若 P 满足 M，a、b 都在 P 中，则 a⋄(b⋄b⁻)＝a。

**范围**　这次零关系放在 a 右面，取零所用的 b 可以与 a 不同。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.seq a (Recheck.Magnitudes.seq b (Recheck.Magnitudes.rev b)) = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.seq A b (@Recheck.Magnitudes.rev A b))) a
~~~

</details>

## S9

`Recheck.Magnitudes.MinusOne.cancelR`　[Lean 声明与证明](../Magnitudes.lean#L88)

若 P 满足 M，a、b、c 都在 P 中且 a⋄c＝b⋄c，则 a＝b。

**范围**　消去在右边共同合成的关系。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → P c → Recheck.Magnitudes.seq a c = Recheck.Magnitudes.seq b c → a = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → P c → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a c) (@Recheck.Magnitudes.seq A b c) → @Eq (Recheck.Magnitudes.Rel A) a b
~~~

</details>

## S10

`Recheck.Magnitudes.MinusOne.cancelL`　[Lean 声明与证明](../Magnitudes.lean#L92)

若 P 满足 M，a、b、c 都在 P 中且 c⋄a＝c⋄b，则 a＝b。

**范围**　在左边消去 c，未交换另两项。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → P c → Recheck.Magnitudes.seq c a = Recheck.Magnitudes.seq c b → a = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → P c → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A c a) (@Recheck.Magnitudes.seq A c b) → @Eq (Recheck.Magnitudes.Rel A) a b
~~~

</details>

## S11

`Recheck.Magnitudes.MinusOne.factor`　[Lean 声明与证明](../Magnitudes.lean#L96)

若 P 满足 M 且 a、b 都在 P 中，则 a 小于 b，当且仅当 P 中有 r 使 b＝r⋄a。

**范围**　较大者在这里由左边添入的一个正量给出。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → (Recheck.Magnitudes.smaller P a b ↔ ∃ (r : Recheck.Magnitudes.Rel A), P r ∧ b = Recheck.Magnitudes.seq r a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → Iff (@Recheck.Magnitudes.smaller A P a b) (@Exists (Recheck.Magnitudes.Rel A) fun (r : Recheck.Magnitudes.Rel A) => And (P r) (@Eq (Recheck.Magnitudes.Rel A) b (@Recheck.Magnitudes.seq A r a)))
~~~

</details>

## S12

`Recheck.Magnitudes.MinusOne.up`　[Lean 声明与证明](../Magnitudes.lean#L104)

若 P 满足 M 且 a、b 都在 P 中，则 a 小于 b⋄a。

**范围**　所需的左因子可直接取 b。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.smaller P a (Recheck.Magnitudes.seq b a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → @Recheck.Magnitudes.smaller A P a (@Recheck.Magnitudes.seq A b a)
~~~

</details>

## S13

`Recheck.Magnitudes.MinusOne.irr`　[Lean 声明与证明](../Magnitudes.lean#L107)

若 P 满足 M 且 a 在 P 中，则 a 不小于自身。

**范围**　按定义，严格小于自身会使零也在 P 中。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → ¬Recheck.Magnitudes.smaller P a a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → Not (@Recheck.Magnitudes.smaller A P a a)
~~~

</details>

## S14

`Recheck.Magnitudes.MinusOne.trans`　[Lean 声明与证明](../Magnitudes.lean#L109)

若 P 满足 M，a、b、c 都是它的成员，且 a 小于 b，b 小于 c，则 a 小于 c。

**范围**　先后添上的两个正量可以合成。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → P c → Recheck.Magnitudes.smaller P a b → Recheck.Magnitudes.smaller P b c → Recheck.Magnitudes.smaller P a c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → P c → @Recheck.Magnitudes.smaller A P a b → @Recheck.Magnitudes.smaller A P b c → @Recheck.Magnitudes.smaller A P a c
~~~

</details>

## S15

`Recheck.Magnitudes.MinusOne.asymm`　[Lean 声明与证明](../Magnitudes.lean#L115)

若 P 满足 M 且 a、b 都在 P 中，则 a 小于 b 和 b 小于 a 不可能同时成立。

**范围**　传递性加上禁止自小就能排除。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.smaller P a b → Recheck.Magnitudes.smaller P b a → False
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → @Recheck.Magnitudes.smaller A P a b → @Recheck.Magnitudes.smaller A P b a → False
~~~

</details>

## S16

`Recheck.Magnitudes.MinusOne.tri`　[Lean 声明与证明](../Magnitudes.lean#L118)

若 P 满足 M 且 a、b 都在 P 中，则 a 小于 b，或相等，或 b 小于 a。

**范围**　两项的比较由合成与逆所得的关系在量域中所处的位置给出。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → Recheck.Magnitudes.smaller P a b ∨ a = b ∨ Recheck.Magnitudes.smaller P b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → Or (@Recheck.Magnitudes.smaller A P a b) (Or (@Eq (Recheck.Magnitudes.Rel A) a b) (@Recheck.Magnitudes.smaller A P b a))
~~~

</details>

## S17

`Recheck.Magnitudes.MinusOne.right`　[Lean 声明与证明](../Magnitudes.lean#L131)

若 P 满足 M，a、b、c 都在 P 中，则 a⋄c 小于 b⋄c 当且仅当 a 小于 b。

**范围**　同在右边合成一个量时保持并反映次序。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → P b → P c → (Recheck.Magnitudes.smaller P (Recheck.Magnitudes.seq a c) (Recheck.Magnitudes.seq b c) ↔ Recheck.Magnitudes.smaller P a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → P b → P c → Iff (@Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.seq A a c) (@Recheck.Magnitudes.seq A b c)) (@Recheck.Magnitudes.smaller A P a b)
~~~

</details>

## S18

`Recheck.Magnitudes.edgeUnique`　[Lean 声明与证明](../Magnitudes.lean#L139)

若 P 满足 M，a 和 b 都是同一性质 Φ 在 P 中按 edge 定义的界，则 a＝b。

**范围**　假设两界有先后，较小界的条件会在较大者之下找出一个不具 Φ 的成员。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → ∀ {Φ : Recheck.Magnitudes.Family A}, Recheck.Magnitudes.edge P Φ a → Recheck.Magnitudes.edge P Φ b → a = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → ∀ {Φ : Recheck.Magnitudes.Family A}, @Recheck.Magnitudes.edge A P Φ a → @Recheck.Magnitudes.edge A P Φ b → @Eq (Recheck.Magnitudes.Rel A) a b
~~~

</details>

## S19

`Recheck.Magnitudes.oneMore`　[Lean 声明与证明](../Magnitudes.lean#L153)

对任一关系 a 和自然数 n，第 n＋1 项倍量等于 a⋄第 n 项倍量。

**范围**　从第 0 项为 a 算起。按定义本在右边添 a，结合律也容许添在左边。

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A) (n : Nat), Recheck.Magnitudes.mul a (n + 1) = Recheck.Magnitudes.seq a (Recheck.Magnitudes.mul a n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A) (n : Nat), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.mul A a (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.mul A a n))
~~~

</details>

## S20

`Recheck.Magnitudes.combine`　[Lean 声明与证明](../Magnitudes.lean#L158)

同一关系的第 n 项倍量与第 k 项倍量合成，等于第 n＋k＋1 项倍量。

**范围**　两项实际各取 n＋1 倍、k＋1 倍，所以结果的序号多一。

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A) (n k : Nat), Recheck.Magnitudes.seq (Recheck.Magnitudes.mul a n) (Recheck.Magnitudes.mul a k) = Recheck.Magnitudes.mul a (n + k + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A) (n k : Nat), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.mul A a n) (@Recheck.Magnitudes.mul A a k)) (@Recheck.Magnitudes.mul A a (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n k) 1))
~~~

</details>

## S21

`Recheck.Magnitudes.exchange`　[Lean 声明与证明](../Magnitudes.lean#L163)

任一关系的第 n 项和第 k 项倍量相合成，互换这两项，结果不变。

**范围**　这里限于用同一个关系反复合成的倍量。

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A) (n k : Nat), Recheck.Magnitudes.seq (Recheck.Magnitudes.mul a n) (Recheck.Magnitudes.mul a k) = Recheck.Magnitudes.seq (Recheck.Magnitudes.mul a k) (Recheck.Magnitudes.mul a n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (a : Recheck.Magnitudes.Rel A) (n k : Nat), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.mul A a n) (@Recheck.Magnitudes.mul A a k)) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.mul A a k) (@Recheck.Magnitudes.mul A a n))
~~~

</details>

## S22

`Recheck.Magnitudes.MinusOne.many`　[Lean 声明与证明](../Magnitudes.lean#L171)

若 P 满足 M，且 a 属于 P，则 a 的每一项倍量都属于 P。

**范围**　第 0 项就是 a，以后各次用合成的封闭性。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → ∀ (n : Nat), P (Recheck.Magnitudes.mul a n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → ∀ (n : Nat), P (@Recheck.Magnitudes.mul A a n)
~~~

</details>

## S23

`Recheck.Magnitudes.MinusOne.advances`　[Lean 声明与证明](../Magnitudes.lean#L176)

若 P 满足 M，a 在 P 中，那么对每个自然数 n，a 的第 n 项倍量都严格小于下一项。

**范围**　在原倍量左边再合成一次 a。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → P a → ∀ (n : Nat), Recheck.Magnitudes.smaller P (Recheck.Magnitudes.mul a n) (Recheck.Magnitudes.mul a (n + 1))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → P a → ∀ (n : Nat), @Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.mul A a n) (@Recheck.Magnitudes.mul A a (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))
~~~

</details>

## S24

`Recheck.Magnitudes.MinusOne.archimedean`　[Lean 声明与证明](../Magnitudes.lean#L182)

若 P 满足 M 和界存在条件 B，那么任给 P 中的 p 和 x，都有 p 的一个正整数倍严格超过 x。

**范围**　界存在只对已含某一初段且遗漏某正量的性质作要求。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.boundaries P → Recheck.Magnitudes.arch P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.boundaries A P → @Recheck.Magnitudes.arch A P
~~~

</details>

## S25

`Recheck.Magnitudes.MinusOne.grow`　[Lean 声明与证明](../Magnitudes.lean#L217)

若 P 满足 M 和阿基米德条件，a、b 属于 P，则 a 小于 a⋄b。

**范围**　阿基米德条件指任一正量都有倍量可严格超过给定正量。这里从右面添 b。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → P a → P b → Recheck.Magnitudes.smaller P a (Recheck.Magnitudes.seq a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → P a → P b → @Recheck.Magnitudes.smaller A P a (@Recheck.Magnitudes.seq A a b)
~~~

</details>

## S26

`Recheck.Magnitudes.MinusOne.left`　[Lean 声明与证明](../Magnitudes.lean#L236)

若 P 满足 M 和阿基米德条件，a、b、c 在 P 内，且 a 小于 b，则 c⋄a 小于 c⋄b。

**范围**　共同在左边合成 c，尚未预设合成可交换。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → P a → P b → P c → Recheck.Magnitudes.smaller P a b → Recheck.Magnitudes.smaller P (Recheck.Magnitudes.seq c a) (Recheck.Magnitudes.seq c b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → P a → P b → P c → @Recheck.Magnitudes.smaller A P a b → @Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.seq A c a) (@Recheck.Magnitudes.seq A c b)
~~~

</details>

## S27

`Recheck.Magnitudes.MinusOne.both`　[Lean 声明与证明](../Magnitudes.lean#L246)

若 P 满足 M 和阿基米德条件，a、b、c、d 都在 P 内，且 a 小于 b，c 小于 d，则 a⋄c 小于 b⋄d。

**范围**　分别改变第一项和第二项，再用次序传递。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c d : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → P a → P b → P c → P d → Recheck.Magnitudes.smaller P a b → Recheck.Magnitudes.smaller P c d → Recheck.Magnitudes.smaller P (Recheck.Magnitudes.seq a c) (Recheck.Magnitudes.seq b d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c d : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → P a → P b → P c → P d → @Recheck.Magnitudes.smaller A P a b → @Recheck.Magnitudes.smaller A P c d → @Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.seq A a c) (@Recheck.Magnitudes.seq A b d)
~~~

</details>

## S28

`Recheck.Magnitudes.MinusOne.cap`　[Lean 声明与证明](../Magnitudes.lean#L251)

若 P 满足 M 和阿基米德条件，a、b、c、d 都在 P 内，b 不小于 a，d 不小于 c，则 b⋄d 不小于 a⋄c。

**范围**　这里容许两组比较中出现相等。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c d : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → P a → P b → P c → P d → ¬Recheck.Magnitudes.smaller P b a → ¬Recheck.Magnitudes.smaller P d c → ¬Recheck.Magnitudes.smaller P (Recheck.Magnitudes.seq b d) (Recheck.Magnitudes.seq a c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c d : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → P a → P b → P c → P d → Not (@Recheck.Magnitudes.smaller A P b a) → Not (@Recheck.Magnitudes.smaller A P d c) → Not (@Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.seq A b d) (@Recheck.Magnitudes.seq A a c))
~~~

</details>

## S29

`Recheck.Magnitudes.MinusOne.common`　[Lean 声明与证明](../Magnitudes.lean#L265)

若 P 满足 M 且每一成员之下都有更小的成员，则任给 P 中两项，都有同一个 P 中的量严格小于二者。

**范围**　无需假定两项相异。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.steps P → P a → P b → ∃ (r : Recheck.Magnitudes.Rel A), P r ∧ Recheck.Magnitudes.smaller P r a ∧ Recheck.Magnitudes.smaller P r b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.steps A P → P a → P b → @Exists (Recheck.Magnitudes.Rel A) fun (r : Recheck.Magnitudes.Rel A) => And (P r) (And (@Recheck.Magnitudes.smaller A P r a) (@Recheck.Magnitudes.smaller A P r b))
~~~

</details>

## S30

`Recheck.Magnitudes.MinusOne.fine`　[Lean 声明与证明](../Magnitudes.lean#L276)

若 P 满足 M、阿基米德条件和总有更小正量的条件，则对 P 中的 a、b、c，有正量 u 既小于 b 又小于 c，且 u⋄u 小于 a。

**范围**　给出一把能同时满足三个限制的小尺。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → P a → P b → P c → ∃ (u : Recheck.Magnitudes.Rel A), P u ∧ Recheck.Magnitudes.smaller P u b ∧ Recheck.Magnitudes.smaller P u c ∧ Recheck.Magnitudes.smaller P (Recheck.Magnitudes.seq u u) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b c : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → P a → P b → P c → @Exists (Recheck.Magnitudes.Rel A) fun (u : Recheck.Magnitudes.Rel A) => And (P u) (And (@Recheck.Magnitudes.smaller A P u b) (And (@Recheck.Magnitudes.smaller A P u c) (@Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.seq A u u) a)))
~~~

</details>

## S31

`Recheck.Magnitudes.MinusOne.bracket`　[Lean 声明与证明](../Magnitudes.lean#L286)

若 P 满足 M 和阿基米德条件，a、b 在 P 中且 b 小于 a，则有自然数 n 使 b 的第 n 项倍量小于 a，下一项倍量却不小于 a。

**范围**　上面的一项可恰好等于 a，下端须严格小于。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → P a → P b → Recheck.Magnitudes.smaller P b a → ∃ (n : Nat), Recheck.Magnitudes.smaller P (Recheck.Magnitudes.mul b n) a ∧ ¬Recheck.Magnitudes.smaller P (Recheck.Magnitudes.mul b (n + 1)) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → P a → P b → @Recheck.Magnitudes.smaller A P b a → @Exists Nat fun (n : Nat) => And (@Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.mul A b n) a) (Not (@Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.mul A b (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) a))
~~~

</details>

## S32

`Recheck.Magnitudes.MinusOne.width`　[Lean 声明与证明](../Magnitudes.lean#L300)

任取关系 p 和自然数 n、k。p 的第 n＋1 项与第 k＋1 项倍量合成，等于先取 p⋄p，再接第 k 项与第 n 项倍量的合成。

**范围**　两次被取出的增量都是 p，其余倍量仍来自 p。

~~~text
∀ {A : Type u_1} (p : Recheck.Magnitudes.Rel A) (n k : Nat), Recheck.Magnitudes.seq (Recheck.Magnitudes.mul p (n + 1)) (Recheck.Magnitudes.mul p (k + 1)) = Recheck.Magnitudes.seq (Recheck.Magnitudes.seq p p) (Recheck.Magnitudes.seq (Recheck.Magnitudes.mul p k) (Recheck.Magnitudes.mul p n))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (p : Recheck.Magnitudes.Rel A) (n k : Nat), @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.mul A p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (@Recheck.Magnitudes.mul A p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) k 1))) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.seq A p p) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.mul A p k) (@Recheck.Magnitudes.mul A p n)))
~~~

</details>

## S33

`Recheck.Magnitudes.MinusOne.squeeze`　[Lean 声明与证明](../Magnitudes.lean#L306)

若 P 满足 M、阿基米德条件和总有更小正量的条件，则任取 P 中的 a、b，a⋄b 不小于 b⋄a。

**范围**　用同一把小尺量两项，以两次余量限制次序所能造成的差。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → P a → P b → ¬Recheck.Magnitudes.smaller P (Recheck.Magnitudes.seq a b) (Recheck.Magnitudes.seq b a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → P a → P b → Not (@Recheck.Magnitudes.smaller A P (@Recheck.Magnitudes.seq A a b) (@Recheck.Magnitudes.seq A b a))
~~~

</details>

## S34

`Recheck.Magnitudes.MinusOne.abelian`　[Lean 声明与证明](../Magnitudes.lean#L318)

若 P 满足 M、阿基米德条件和总有更小正量的条件，则任取 P 中两项，合成次序可交换。

**范围**　对同一对正量两度使用严格不等不成立的结论。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → P a → P b → Recheck.Magnitudes.seq a b = Recheck.Magnitudes.seq b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → P a → P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a b) (@Recheck.Magnitudes.seq A b a)
~~~

</details>

## S35

`Recheck.Magnitudes.MinusOne.mixed`　[Lean 声明与证明](../Magnitudes.lean#L326)

若 P 满足 M、阿基米德条件和总有更小正量的条件，a、b 在 P 中，则 a⁻⋄b＝b⋄a⁻。

**范围**　先证正量交换，才将一项换成它的逆。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → P a → P b → Recheck.Magnitudes.seq (Recheck.Magnitudes.rev a) b = Recheck.Magnitudes.seq b (Recheck.Magnitudes.rev a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → P a → P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.rev A a) b) (@Recheck.Magnitudes.seq A b (@Recheck.Magnitudes.rev A a))
~~~

</details>

## S36

`Recheck.Magnitudes.MinusOne.restore`　[Lean 声明与证明](../Magnitudes.lean#L333)

若 P 满足 M、阿基米德条件和总有更小正量的条件，则对每个 a、b 属于 P，a⁻⋄b 都在 D(P) 中。

**范围**　这正是 Ψ 中先行留出的第七条。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → Recheck.Magnitudes.other P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → @Recheck.Magnitudes.other A P
~~~

</details>

## S37

`Recheck.Magnitudes.MinusOne.oneSign`　[Lean 声明与证明](../Magnitudes.lean#L338)

若 P 满足 M、阿基米德条件和总有更小正量的条件，则 P 中任一 a 与 D(P) 中任一 b 合成，a⋄b＝b⋄a。

**范围**　b 还可以取某个成员的逆或零关系。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → P a → Recheck.Magnitudes.domain P b → Recheck.Magnitudes.seq a b = Recheck.Magnitudes.seq b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → P a → @Recheck.Magnitudes.domain A P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a b) (@Recheck.Magnitudes.seq A b a)
~~~

</details>

## S38

`Recheck.Magnitudes.MinusOne.inverseSign`　[Lean 声明与证明](../Magnitudes.lean#L345)

若 P 满足 M、阿基米德条件和总有更小正量的条件，b 在 P 中，a 属于 D(P)，则 a⋄b⁻＝b⁻⋄a。

**范围**　把交换律推到正量的逆同域内任一量的合成。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → P b → Recheck.Magnitudes.domain P a → Recheck.Magnitudes.seq a (Recheck.Magnitudes.rev b) = Recheck.Magnitudes.seq (Recheck.Magnitudes.rev b) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → P b → @Recheck.Magnitudes.domain A P a → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a (@Recheck.Magnitudes.rev A b)) (@Recheck.Magnitudes.seq A (@Recheck.Magnitudes.rev A b) a)
~~~

</details>

## S39

`Recheck.Magnitudes.MinusOne.full`　[Lean 声明与证明](../Magnitudes.lean#L356)

若 P 满足 M、阿基米德条件和总有更小正量的条件，则 D(P) 中任意两项合成均可交换。

**范围**　此处直接给阿基米德条件，界存在只在其他步骤用来得到这一条件。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.MinusOne P → Recheck.Magnitudes.arch P → Recheck.Magnitudes.steps P → Recheck.Magnitudes.domain P a → Recheck.Magnitudes.domain P b → Recheck.Magnitudes.seq a b = Recheck.Magnitudes.seq b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.MinusOne A P → @Recheck.Magnitudes.arch A P → @Recheck.Magnitudes.steps A P → @Recheck.Magnitudes.domain A P a → @Recheck.Magnitudes.domain A P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a b) (@Recheck.Magnitudes.seq A b a)
~~~

</details>

## S40

`Recheck.Magnitudes.law689`　[Lean 声明与证明](../Magnitudes.lean#L364)

若 P 是正类，且 a、b 都属于 D(P)，则 a⋄b＝b⋄a。

**范围**　第 689 式涉及整个量域。正类条件在这里按 AB 取。

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, Recheck.Magnitudes.positive P → Recheck.Magnitudes.domain P a → Recheck.Magnitudes.domain P b → Recheck.Magnitudes.seq a b = Recheck.Magnitudes.seq b a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {P : Recheck.Magnitudes.Family A} {a b : Recheck.Magnitudes.Rel A}, @Recheck.Magnitudes.positive A P → @Recheck.Magnitudes.domain A P a → @Recheck.Magnitudes.domain A P b → @Eq (Recheck.Magnitudes.Rel A) (@Recheck.Magnitudes.seq A a b) (@Recheck.Magnitudes.seq A b a)
~~~

</details>

## S41

`Recheck.Magnitudes.seventh`　[Lean 声明与证明](../Magnitudes.lean#L367)

对任意关系类 P，它是正类，当且仅当它满足 Ψ 除第七行外的条件 M、总有更小正量的条件 N 和界存在条件 B。

**范围**　由 B 可得阿基米德条件，再补回第七行。

~~~text
∀ {A : Type u_1} (P : Recheck.Magnitudes.Family A), Recheck.Magnitudes.positive P ↔ Recheck.Magnitudes.MinusOne P ∧ Recheck.Magnitudes.steps P ∧ Recheck.Magnitudes.boundaries P
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : Recheck.Magnitudes.Family A), Iff (@Recheck.Magnitudes.positive A P) (And (@Recheck.Magnitudes.MinusOne A P) (And (@Recheck.Magnitudes.steps A P) (@Recheck.Magnitudes.boundaries A P)))
~~~

</details>

## S42

`Recheck.Magnitudes.Shift.firstDiff`　[Lean 声明与证明](../Magnitudes.lean#L385)

若整数序列 f 在每一负位置都取零，则它全零，或首个非零项为正，或逐项取负后的序列首个非零项为正。

**范围**　先保证非零位置有最小项，才据符号分类。

~~~text
∀ {f : Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.Shift.supported f → f = Recheck.Magnitudes.Shift.blank ∨ Recheck.Magnitudes.Shift.lead f ∨ Recheck.Magnitudes.Shift.lead (Recheck.Magnitudes.Shift.neg f)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {f : Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.Shift.supported f → Or (@Eq Recheck.Magnitudes.Shift.Line f Recheck.Magnitudes.Shift.blank) (Or (Recheck.Magnitudes.Shift.lead f) (Recheck.Magnitudes.Shift.lead (Recheck.Magnitudes.Shift.neg f)))
~~~

</details>

## S43

`Recheck.Magnitudes.Shift.addLead`　[Lean 声明与证明](../Magnitudes.lean#L412)

若两条整数序列都有首个非零项且各自该项为正，则逐项相加所得也有首个非零项，且该项为正。

**范围**　两条序列的首个非零位置可以不同。

~~~text
∀ {f g : Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.Shift.lead f → Recheck.Magnitudes.Shift.lead g → Recheck.Magnitudes.Shift.lead fun (i : Int) => f i + g i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {f g : Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.Shift.lead f → Recheck.Magnitudes.Shift.lead g → Recheck.Magnitudes.Shift.lead fun (i : Int) => @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (f i) (g i)
~~~

</details>

## S44

`Recheck.Magnitudes.Shift.prod`　[Lean 声明与证明](../Magnitudes.lean#L424)

任取整数 n、k 和序列 f、g，G(n,f)⋄G(k,g)＝G(n＋k,h)，其中 h(i)＝f(i)＋g(i−n)。

**范围**　第二个扰动的下标受第一次平移影响。

~~~text
∀ (n k : Int) (f g : Recheck.Magnitudes.Shift.Line), Recheck.Magnitudes.seq (Recheck.Magnitudes.Shift.G n f) (Recheck.Magnitudes.Shift.G k g) = Recheck.Magnitudes.Shift.G (n + k) fun (i : Int) => f i + g (i - n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n k : Int) (f g : Recheck.Magnitudes.Shift.Line), @Eq (Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line) (@Recheck.Magnitudes.seq Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G n f) (Recheck.Magnitudes.Shift.G k g)) (Recheck.Magnitudes.Shift.G (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) n k) fun (i : Int) => @HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (f i) (g (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i n)))
~~~

</details>

## S45

`Recheck.Magnitudes.Shift.back`　[Lean 声明与证明](../Magnitudes.lean#L436)

任取整数 n 和序列 f，G(n,f) 的逆为 G(−n,h)，其中 h(i)＝−f(i＋n)。

**范围**　倒转移动时同时改变所加序列的指标与符号。

~~~text
∀ (n : Int) (f : Recheck.Magnitudes.Shift.Line), Recheck.Magnitudes.rev (Recheck.Magnitudes.Shift.G n f) = Recheck.Magnitudes.Shift.G (-n) fun (i : Int) => -f (i + n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Int) (f : Recheck.Magnitudes.Shift.Line), @Eq (Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line) (@Recheck.Magnitudes.rev Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G n f)) (Recheck.Magnitudes.Shift.G (@Neg.neg Int Int.instNegInt n) fun (i : Int) => @Neg.neg Int Int.instNegInt (f (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i n)))
~~~

</details>

## S46

`Recheck.Magnitudes.Shift.diff`　[Lean 声明与证明](../Magnitudes.lean#L449)

对任意整数 n、k 和序列 f、g，G(n,f)⋄G(k,g)⁻＝G(n−k,h)，其中 h(i)＝f(i)−g(i−(n−k))。

**范围**　先合成再比较负位置上的取值。

~~~text
∀ (n k : Int) (f g : Recheck.Magnitudes.Shift.Line), Recheck.Magnitudes.seq (Recheck.Magnitudes.Shift.G n f) (Recheck.Magnitudes.rev (Recheck.Magnitudes.Shift.G k g)) = Recheck.Magnitudes.Shift.G (n - k) fun (i : Int) => f i - g (i - (n - k))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n k : Int) (f g : Recheck.Magnitudes.Shift.Line), @Eq (Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line) (@Recheck.Magnitudes.seq Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G n f) (@Recheck.Magnitudes.rev Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G k g))) (Recheck.Magnitudes.Shift.G (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) n k) fun (i : Int) => @HSub.hSub Int Int Int (@instHSub Int Int.instSub) (f i) (g (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) n k))))
~~~

</details>

## S47

`Recheck.Magnitudes.Shift.ident`　[Lean 声明与证明](../Magnitudes.lean#L456)

任意 G(n,f) 与其逆依此次序合成，等于 G(0,零序列)。

**范围**　未对 n 的符号或 f 的支集加限制。

~~~text
∀ (n : Int) (f : Recheck.Magnitudes.Shift.Line), Recheck.Magnitudes.seq (Recheck.Magnitudes.Shift.G n f) (Recheck.Magnitudes.rev (Recheck.Magnitudes.Shift.G n f)) = Recheck.Magnitudes.Shift.G 0 Recheck.Magnitudes.Shift.blank
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Int) (f : Recheck.Magnitudes.Shift.Line), @Eq (Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line) (@Recheck.Magnitudes.seq Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G n f) (@Recheck.Magnitudes.rev Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G n f))) (Recheck.Magnitudes.Shift.G 0 Recheck.Magnitudes.Shift.blank)
~~~

</details>

## S48

`Recheck.Magnitudes.Shift.away`　[Lean 声明与证明](../Magnitudes.lean#L460)

G(0,零序列) 不属于这里构造的正向关系类 good。

**范围**　位移为零时，入类还要求扰动的首个非零项为正。

~~~text
¬Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G 0 Recheck.Magnitudes.Shift.blank)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G 0 Recheck.Magnitudes.Shift.blank))
~~~

</details>

## S49

`Recheck.Magnitudes.Shift.unit`　[Lean 声明与证明](../Magnitudes.lean#L474)

G(1,零序列) 属于关系类 good。

**范围**　位移已经为正，扰动可以为零。

~~~text
Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G 1 Recheck.Magnitudes.Shift.blank)
~~~

## S50

`Recheck.Magnitudes.Shift.inside`　[Lean 声明与证明](../Magnitudes.lean#L476)

若 f 在负位置全为零且 n 非负，则 G(n,f) 在由 good 生成的域中。

**范围**　进入整个域还容许取逆和零关系。

~~~text
∀ {f : Recheck.Magnitudes.Shift.Line} {n : Int}, Recheck.Magnitudes.Shift.supported f → 0 ≤ n → Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G n f)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {f : Recheck.Magnitudes.Shift.Line} {n : Int}, Recheck.Magnitudes.Shift.supported f → @LE.le Int Int.instLEInt 0 n → @Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G n f)
~~~

</details>

## S51

`Recheck.Magnitudes.Shift.direct`　[Lean 声明与证明](../Magnitudes.lean#L487)

若 f、g 在负位置都取零，整数 k 不大于 n，则 G(n,f)⋄G(k,g)⁻ 属于 D(good)。

**范围**　只要求相对位移非负，两个位移各自可为负。

~~~text
∀ {f g : Recheck.Magnitudes.Shift.Line} (n k : Int), Recheck.Magnitudes.Shift.supported f → Recheck.Magnitudes.Shift.supported g → k ≤ n → Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.seq (Recheck.Magnitudes.Shift.G n f) (Recheck.Magnitudes.rev (Recheck.Magnitudes.Shift.G k g)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {f g : Recheck.Magnitudes.Shift.Line} (n k : Int), Recheck.Magnitudes.Shift.supported f → Recheck.Magnitudes.Shift.supported g → @LE.le Int Int.instLEInt k n → @Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good (@Recheck.Magnitudes.seq Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G n f) (@Recheck.Magnitudes.rev Recheck.Magnitudes.Shift.Line (Recheck.Magnitudes.Shift.G k g)))
~~~

</details>

## S52

`Recheck.Magnitudes.Shift.bothSides`　[Lean 声明与证明](../Magnitudes.lean#L492)

若关系 a 在 D(good) 中，它的逆也在 D(good) 中。

**范围**　依次查正向关系、逆向关系和零关系。

~~~text
∀ {a : Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.good a → Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.rev a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a : Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line}, @Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good a → @Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good (@Recheck.Magnitudes.rev Recheck.Magnitudes.Shift.Line a)
~~~

</details>

## S53

`Recheck.Magnitudes.Shift.rest`　[Lean 声明与证明](../Magnitudes.lean#L498)

由整数带构造的关系类 good 满足 M，即 Ψ 除第七行以外的各项。

**范围**　这只确定初级条件的一部分，完整的 Ψ 另有一种合成次序。

~~~text
Recheck.Magnitudes.MinusOne Recheck.Magnitudes.Shift.good
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Magnitudes.MinusOne Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good
~~~

</details>

## S54

`Recheck.Magnitudes.Shift.delta`　[Lean 声明与证明](../Magnitudes.lean#L534)

对任一非负整数 j，零位移、只在第 j 处加一的 G(0,δⱼ) 属于 good。

**范围**　该处就是第一个非零位置。

~~~text
∀ {j : Int}, 0 ≤ j → Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G 0 (Recheck.Magnitudes.Shift.hit j))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {j : Int}, @LE.le Int Int.instLEInt 0 j → Recheck.Magnitudes.Shift.good (Recheck.Magnitudes.Shift.G 0 (Recheck.Magnitudes.Shift.hit j))
~~~

</details>

## S55

`Recheck.Magnitudes.Shift.manySmall`　[Lean 声明与证明](../Magnitudes.lean#L538)

对 good 的每一个成员，总有另一个属于 good 的成员严格小于它。

**范围**　所用次序以两关系合成逆后的结果是否在 good 中定义。

~~~text
Recheck.Magnitudes.steps Recheck.Magnitudes.Shift.good
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Magnitudes.steps Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good
~~~

</details>

## S56

`Recheck.Magnitudes.Shift.preserve`　[Lean 声明与证明](../Magnitudes.lean#L556)

若关系 a 属于 good，对于它所联系的任一对整数带 x、y，y 在负位置全零，就能保证 x 在负位置也全零。

**范围**　从第二项向第一项检查负位置的取值。

~~~text
∀ {a : Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.Shift.good a → Recheck.Magnitudes.Shift.inward a
~~~

## S57

`Recheck.Magnitudes.Shift.invariant`　[Lean 声明与证明](../Magnitudes.lean#L561)

若 a 属于 D(good)，则 a 或其逆至少有一个保证，所联系的两带中只要第二带在负位置全零，第一带也如此。

**范围**　依成员类型选取方向，同一关系只须有一个方向满足。

~~~text
∀ {a : Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line}, Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.good a → Recheck.Magnitudes.Shift.inward a ∨ Recheck.Magnitudes.Shift.inward (Recheck.Magnitudes.rev a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {a : Recheck.Magnitudes.Rel Recheck.Magnitudes.Shift.Line}, @Recheck.Magnitudes.domain Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good a → Or (Recheck.Magnitudes.Shift.inward a) (Recheck.Magnitudes.Shift.inward (@Recheck.Magnitudes.rev Recheck.Magnitudes.Shift.Line a))
~~~

</details>

## S58

`Recheck.Magnitudes.Shift.misses`　[Lean 声明与证明](../Magnitudes.lean#L569)

并非对 good 中任意两项 a、b，a⁻⋄b 都属于 D(good)。

**范围**　这项否定针对 Ψ 第七行。给定的两次移动会把增量留在一个负位置。

~~~text
¬Recheck.Magnitudes.other Recheck.Magnitudes.Shift.good
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@Recheck.Magnitudes.other Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good)
~~~

</details>

## S59

`Recheck.Magnitudes.Shift.independent`　[Lean 声明与证明](../Magnitudes.lean#L588)

good 满足 M，也满足总有更小成员的条件，却不满足 Ψ 第七行，也不满足界存在条件 B。

**范围**　若有 B，就能恢复第七行。这个例子只表明保留 M 和 N 时仍可失去它。

~~~text
Recheck.Magnitudes.MinusOne Recheck.Magnitudes.Shift.good ∧ Recheck.Magnitudes.steps Recheck.Magnitudes.Shift.good ∧ ¬Recheck.Magnitudes.other Recheck.Magnitudes.Shift.good ∧ ¬Recheck.Magnitudes.boundaries Recheck.Magnitudes.Shift.good
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Magnitudes.MinusOne Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good) (And (@Recheck.Magnitudes.steps Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good) (And (Not (@Recheck.Magnitudes.other Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good)) (Not (@Recheck.Magnitudes.boundaries Recheck.Magnitudes.Shift.Line Recheck.Magnitudes.Shift.good))))
~~~

</details>

## S60

`Recheck.Magnitudes.Model.zeroL`　[Lean 声明与证明](../Magnitudes.lean#L600)

任取 S 中的 x，0＋x＝x。

**范围**　这里的 S 用有界开下段的差表示有号量。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), 0 + x = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), @Eq PhilosophyLean.Frege.Book.Signed.S (@HAdd.hAdd PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHAdd PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instAddS) 0 x) x
~~~

</details>

## S61

`Recheck.Magnitudes.Model.forward`　[Lean 声明与证明](../Magnitudes.lean#L601)

平移 D(x) 与 D(y) 依次合成，所得为平移 D(x＋y)。

**范围**　D(x) 将一项 a 同满足 a＋x＝b 的 b 关联。

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.seq (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y) = Recheck.Magnitudes.Model.D (x + y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), @Eq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (@Recheck.Magnitudes.seq PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y)) (Recheck.Magnitudes.Model.D (@HAdd.hAdd PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHAdd PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instAddS) x y))
~~~

</details>

## S62

`Recheck.Magnitudes.Model.back`　[Lean 声明与证明](../Magnitudes.lean#L607)

任意平移 D(x) 的逆关系为 D(−x)。

**范围**　对有号量取加法逆元。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.rev (Recheck.Magnitudes.Model.D x) = Recheck.Magnitudes.Model.D (-x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), @Eq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (@Recheck.Magnitudes.rev PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x)) (Recheck.Magnitudes.Model.D (@Neg.neg PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instNegS x))
~~~

</details>

## S63

`Recheck.Magnitudes.Model.unique`　[Lean 声明与证明](../Magnitudes.lean#L616)

两平移 D(x)、D(y) 相等，当且仅当 x、y 相等。

**范围**　相等按整条关系的外延判断。

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Model.D x = Recheck.Magnitudes.Model.D y ↔ x = y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Iff (@Eq (PhilosophyLean.Frege.Book.Signed.S → PhilosophyLean.Frege.Book.Signed.S → Prop) (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y)) (@Eq PhilosophyLean.Frege.Book.Signed.S x y)
~~~

</details>

## S64

`Recheck.Magnitudes.Model.test`　[Lean 声明与证明](../Magnitudes.lean#L620)

任取 x，D(x) 属于 Cone 恰在 x 不满足 x ≤ 0 时。

**范围**　Cone 取所有正位移所给的平移。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D x) ↔ ¬PhilosophyLean.Frege.Book.Signed.le x 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), Iff (Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D x)) (Not (PhilosophyLean.Frege.Book.Signed.le x 0))
~~~

</details>

## S65

`Recheck.Magnitudes.Model.compare`　[Lean 声明与证明](../Magnitudes.lean#L624)

在 Cone 所给的比较中，D(x) 小于 D(y)，当且仅当 y ≤ x 不成立。

**范围**　右边是对 y ≤ x 整体取否定，亦即 x 严格小于 y。

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.smaller Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y) ↔ ¬PhilosophyLean.Frege.Book.Signed.le y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Iff (@Recheck.Magnitudes.smaller PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y)) (Not (PhilosophyLean.Frege.Book.Signed.le y x))
~~~

</details>

## S66

`Recheck.Magnitudes.Model.weak`　[Lean 声明与证明](../Magnitudes.lean#L627)

若 y ≤ x 不成立，则 x ≤ y。

**范围**　有号量的次序可比较，这里只取一个方向。

~~~text
∀ {x y : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le y x → PhilosophyLean.Frege.Book.Signed.le x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le y x) → PhilosophyLean.Frege.Book.Signed.le x y
~~~

</details>

## S67

`Recheck.Magnitudes.Model.pos1`　[Lean 声明与证明](../Magnitudes.lean#L628)

在有号量 S 中，1 ≤ 0 不成立。

**范围**　这给出一个可作正单位的位移。

~~~text
¬PhilosophyLean.Frege.Book.Signed.le 1 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (PhilosophyLean.Frege.Book.Signed.le 1 0)
~~~

</details>

## S68

`Recheck.Magnitudes.Model.allD`　[Lean 声明与证明](../Magnitudes.lean#L630)

每个 x 所给的平移 D(x) 都在由 Cone 所生成的量域中。

**范围**　量域还包括负位移和零位移。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.domain Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S), @Recheck.Magnitudes.domain PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D x)
~~~

</details>

## S69

`Recheck.Magnitudes.Model.classD`　[Lean 声明与证明](../Magnitudes.lean#L639)

正平移类 Cone 满足 Ψ，构成初级的类。

**范围**　这一步包括两种含逆的合成次序。

~~~text
Recheck.Magnitudes.positival Recheck.Magnitudes.Model.Cone
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Magnitudes.positival PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone
~~~

</details>

## S70

`Recheck.Magnitudes.Model.stepD`　[Lean 声明与证明](../Magnitudes.lean#L666)

每个正平移之下都有更小的正平移。

**范围**　只在正平移中找较小者。

~~~text
Recheck.Magnitudes.steps Recheck.Magnitudes.Model.Cone
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Magnitudes.steps PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone
~~~

</details>

## S71

`Recheck.Magnitudes.Model.limitD`　[Lean 声明与证明](../Magnitudes.lean#L682)

在 Cone 中，若某一正平移之下的正平移全有性质 Φ，又有一个正平移没有 Φ，则 Φ 在 Cone 中有界点。

**范围**　取所有其下正量皆有 Φ 的正平移，再求这些位移的上确界。这里用 §193 对界的规定。

~~~text
Recheck.Magnitudes.boundaries Recheck.Magnitudes.Model.Cone
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Magnitudes.boundaries PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone
~~~

</details>

## S72

`Recheck.Magnitudes.Model.realExample`　[Lean 声明与证明](../Magnitudes.lean#L702)

Cone 是正类，而且单位平移 D(1) 属于它。

**范围**　这里给出一个非空实例，使用了本项目中开下段的构造。

~~~text
Recheck.Magnitudes.positive Recheck.Magnitudes.Model.Cone ∧ Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Magnitudes.positive PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone) (Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D 1))
~~~

</details>

## S73

`Recheck.Magnitudes.Model.oneHole`　[Lean 声明与证明](../Magnitudes.lean#L706)

在正平移类中，D(1) 是“不等于 D(1)”这一性质的界，而且仍有大于 D(1) 的正平移不等于 D(1)。

**范围**　这个性质在一个位置留下空缺，空缺以上仍有满足它的成员。

~~~text
Recheck.Magnitudes.grenze Recheck.Magnitudes.Model.Cone (fun (r : Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) => r ≠ Recheck.Magnitudes.Model.D 1) (Recheck.Magnitudes.Model.D 1) ∧ ∃ (r : Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Model.Cone r ∧ r ≠ Recheck.Magnitudes.Model.D 1 ∧ Recheck.Magnitudes.smaller Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D 1) r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Magnitudes.grenze PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone (fun (r : Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) => @Ne (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) r (Recheck.Magnitudes.Model.D 1)) (Recheck.Magnitudes.Model.D 1)) (@Exists (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) fun (r : Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) => And (Recheck.Magnitudes.Model.Cone r) (And (@Ne (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) r (Recheck.Magnitudes.Model.D 1)) (@Recheck.Magnitudes.smaller PhilosophyLean.Frege.Book.Signed.S Recheck.Magnitudes.Model.Cone (Recheck.Magnitudes.Model.D 1) r)))
~~~

</details>

## S74

`Recheck.Magnitudes.Measure.unitTest`　[Lean 声明与证明](../Magnitudes.lean#L728)

对任意 r、x、u，量比 R(r) 联系 D(x) 和 D(u)，当且仅当 u 为正且 u·r＝x。

**范围**　先列所测的平移，后列单位平移。

~~~text
∀ (r x u : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D u) ↔ ¬PhilosophyLean.Frege.Book.Signed.le u 0 ∧ u * r = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (r x u : PhilosophyLean.Frege.Book.Signed.S), Iff (Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D u)) (And (Not (PhilosophyLean.Frege.Book.Signed.le u 0)) (@Eq PhilosophyLean.Frege.Book.Signed.S (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u r) x))
~~~

</details>

## S75

`Recheck.Magnitudes.Measure.reference`　[Lean 声明与证明](../Magnitudes.lean#L735)

任给有号量 r，R(r) 联系 D(r) 和单位平移 D(1)。

**范围**　用固定单位可在量比关系中直接找回 r。

~~~text
∀ (r : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D r) (Recheck.Magnitudes.Model.D 1)
~~~

## S76

`Recheck.Magnitudes.Measure.identify`　[Lean 声明与证明](../Magnitudes.lean#L738)

量比关系 R(x) 与 R(y) 相等，当且仅当 x 与 y 相等。

**范围**　由取单位为一的那一对关系来认出相同的量比。

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio x = Recheck.Magnitudes.Measure.ratio y ↔ x = y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Iff (@Eq (Recheck.Magnitudes.Rel (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S)) (Recheck.Magnitudes.Measure.ratio x) (Recheck.Magnitudes.Measure.ratio y)) (@Eq PhilosophyLean.Frege.Book.Signed.S x y)
~~~

</details>

## S77

`Recheck.Magnitudes.Measure.measure`　[Lean 声明与证明](../Magnitudes.lean#L744)

若单位 u 为正，则对任一 x，恰有一个 r 使 R(r) 联系 D(x) 与 D(u)。

**范围**　对所测的 x 没有正值限制。

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le u 0 → ∀ (x : PhilosophyLean.Frege.Book.Signed.S), ∃ (r : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D u) ∧ ∀ (t : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio t (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D u) → r = t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le u 0) → ∀ (x : PhilosophyLean.Frege.Book.Signed.S), @Exists PhilosophyLean.Frege.Book.Signed.S fun (r : PhilosophyLean.Frege.Book.Signed.S) => And (Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D u)) (∀ (t : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio t (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D u) → @Eq PhilosophyLean.Frege.Book.Signed.S r t)
~~~

</details>

## S78

`Recheck.Magnitudes.Measure.order`　[Lean 声明与证明](../Magnitudes.lean#L751)

若 u 为正，则对任意 x、y，u·x ≤ u·y 当且仅当 x ≤ y。

**范围**　由正单位作同倍伸缩，弱序在两个方向都保留。

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le u 0 → ∀ (x y : PhilosophyLean.Frege.Book.Signed.S), PhilosophyLean.Frege.Book.Signed.le (u * x) (u * y) ↔ PhilosophyLean.Frege.Book.Signed.le x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le u 0) → ∀ (x y : PhilosophyLean.Frege.Book.Signed.S), Iff (PhilosophyLean.Frege.Book.Signed.le (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u x) (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u y)) (PhilosophyLean.Frege.Book.Signed.le x y)
~~~

</details>

## S79

`Recheck.Magnitudes.Measure.unitChange`　[Lean 声明与证明](../Magnitudes.lean#L765)

若 u 为正，则对任意 x、y、r，R(r) 联系 D(u·x) 与 D(u·y)，当且仅当它联系 D(x) 与 D(y)。

**范围**　这里比较两边是否都属于同一关系。若 y 不能作正单位，两边都不成立。

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le u 0 → ∀ (x y r : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D (u * x)) (Recheck.Magnitudes.Model.D (u * y)) ↔ Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le u 0) → ∀ (x y r : PhilosophyLean.Frege.Book.Signed.S), Iff (Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u x)) (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u y))) (Recheck.Magnitudes.Measure.ratio r (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y))
~~~

</details>

## S80

`Recheck.Magnitudes.Measure.product`　[Lean 声明与证明](../Magnitudes.lean#L774)

任取 x 和正的 y，量比关系 R(x) 与 R(y) 依次合成得到 R(x·y)。

**范围**　中间项也要能用作正单位，因而条件落在第二个量比上。

~~~text
∀ {y : PhilosophyLean.Frege.Book.Signed.S} (x : PhilosophyLean.Frege.Book.Signed.S), ¬PhilosophyLean.Frege.Book.Signed.le y 0 → Recheck.Magnitudes.seq (Recheck.Magnitudes.Measure.ratio x) (Recheck.Magnitudes.Measure.ratio y) = Recheck.Magnitudes.Measure.ratio (x * y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {y : PhilosophyLean.Frege.Book.Signed.S} (x : PhilosophyLean.Frege.Book.Signed.S), Not (PhilosophyLean.Frege.Book.Signed.le y 0) → @Eq (Recheck.Magnitudes.Rel (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S)) (@Recheck.Magnitudes.seq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (Recheck.Magnitudes.Measure.ratio x) (Recheck.Magnitudes.Measure.ratio y)) (Recheck.Magnitudes.Measure.ratio (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) x y))
~~~

</details>

## S81

`Recheck.Magnitudes.Measure.iterations`　[Lean 声明与证明](../Magnitudes.lean#L786)

平移 D(x) 的第 n 项倍量等于 D(x·t(n))，其中 t(n) 表示 n＋1。

**范围**　把反复合成的序号换回通常倍数。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S) (n : Nat), Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) n = Recheck.Magnitudes.Model.D (x * Recheck.Magnitudes.Measure.t n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S) (n : Nat), @Eq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) n) (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) x (Recheck.Magnitudes.Measure.t n)))
~~~

</details>

## S82

`Recheck.Magnitudes.Measure.sample`　[Lean 声明与证明](../Magnitudes.lean#L800)

任给开下段 X 及自然数 m、n，分数 (m＋1)/(n＋1) 在 X 中，当且仅当 X 嵌入有号量后的值严格大于该分数所定开下段嵌入后的值。

**范围**　这里把开下段的成员关系转成有号量的次序。

~~~text
∀ (X : PhilosophyLean.Frege.Book.Signed.M) (m n : Nat), PhilosophyLean.Frege.Book.Signed.has X (Recheck.Magnitudes.Measure.step m n) ↔ ¬PhilosophyLean.Frege.Book.Signed.le (PhilosophyLean.Frege.Book.Signed.inc X) (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.below (Recheck.Magnitudes.Measure.step m n)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (X : PhilosophyLean.Frege.Book.Signed.M) (m n : Nat), Iff (PhilosophyLean.Frege.Book.Signed.has X (Recheck.Magnitudes.Measure.step m n)) (Not (PhilosophyLean.Frege.Book.Signed.le (PhilosophyLean.Frege.Book.Signed.inc X) (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.below (Recheck.Magnitudes.Measure.step m n)))))
~~~

</details>

## S83

`Recheck.Magnitudes.Measure.scale`　[Lean 声明与证明](../Magnitudes.lean#L804)

任给自然数 m、n，t(n) 乘由 (m＋1)/(n＋1) 的开下段嵌入得到的值，等于 t(m)。

**范围**　t(n) 与 t(m) 各是相应序号加一后得到的正整数值。

~~~text
∀ (m n : Nat), Recheck.Magnitudes.Measure.t n * PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.below (Recheck.Magnitudes.Measure.step m n)) = Recheck.Magnitudes.Measure.t m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (m n : Nat), @Eq PhilosophyLean.Frege.Book.Signed.S (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) (Recheck.Magnitudes.Measure.t n) (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.below (Recheck.Magnitudes.Measure.step m n)))) (Recheck.Magnitudes.Measure.t m)
~~~

</details>

## S84

`Recheck.Magnitudes.Measure.positiveT`　[Lean 声明与证明](../Magnitudes.lean#L810)

对每个自然数 m，t(m) 都严格大于零。

**范围**　t(0) 取一，因而从最初一项起就能作为倍数。

~~~text
∀ (m : Nat), ¬PhilosophyLean.Frege.Book.Signed.le (Recheck.Magnitudes.Measure.t m) 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (m : Nat), Not (PhilosophyLean.Frege.Book.Signed.le (Recheck.Magnitudes.Measure.t m) 0)
~~~

</details>

## S85

`Recheck.Magnitudes.Measure.recover`　[Lean 声明与证明](../Magnitudes.lean#L815)

任取正单位 u、开下段 X 和自然数 m、n。平移 D(u·inc X) 的 n＋1 倍严格超过 D(u) 的 m＋1 倍，当且仅当分数 (m＋1)/(n＋1) 属于 X。

**范围**　inc 将开下段放进有号量。倍数比较的每一个答案对应一个分数的成员资格。

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le u 0 → ∀ (X : PhilosophyLean.Frege.Book.Signed.M) (m n : Nat), Recheck.Magnitudes.Measure.profile (Recheck.Magnitudes.Model.D (u * PhilosophyLean.Frege.Book.Signed.inc X)) (Recheck.Magnitudes.Model.D u) m n ↔ PhilosophyLean.Frege.Book.Signed.has X (Recheck.Magnitudes.Measure.step m n)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {u : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le u 0) → ∀ (X : PhilosophyLean.Frege.Book.Signed.M) (m n : Nat), Iff (Recheck.Magnitudes.Measure.profile (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u (PhilosophyLean.Frege.Book.Signed.inc X))) (Recheck.Magnitudes.Model.D u) m n) (PhilosophyLean.Frege.Book.Signed.has X (Recheck.Magnitudes.Measure.step m n))
~~~

</details>

## S86

`Recheck.Magnitudes.Measure.allTests`　[Lean 声明与证明](../Magnitudes.lean#L820)

任取正单位 u、z 和开下段 X、Y。两对平移 (D(u·inc X),D(u)) 和 (D(z·inc Y),D(z)) 的每一项正整倍严格超过检验同真同假，当且仅当 R(inc X)＝R(inc Y)。

**范围**　两个单位可以不同，比较时两边使用同一对倍数。这里只保留是否超过。

~~~text
∀ {u z : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le u 0 → ¬PhilosophyLean.Frege.Book.Signed.le z 0 → ∀ (X Y : PhilosophyLean.Frege.Book.Signed.M), (∀ (m n : Nat), Recheck.Magnitudes.Measure.profile (Recheck.Magnitudes.Model.D (u * PhilosophyLean.Frege.Book.Signed.inc X)) (Recheck.Magnitudes.Model.D u) m n ↔ Recheck.Magnitudes.Measure.profile (Recheck.Magnitudes.Model.D (z * PhilosophyLean.Frege.Book.Signed.inc Y)) (Recheck.Magnitudes.Model.D z) m n) ↔ Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc X) = Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc Y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {u z : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le u 0) → Not (PhilosophyLean.Frege.Book.Signed.le z 0) → ∀ (X Y : PhilosophyLean.Frege.Book.Signed.M), Iff (∀ (m n : Nat), Iff (Recheck.Magnitudes.Measure.profile (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u (PhilosophyLean.Frege.Book.Signed.inc X))) (Recheck.Magnitudes.Model.D u) m n) (Recheck.Magnitudes.Measure.profile (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) z (PhilosophyLean.Frege.Book.Signed.inc Y))) (Recheck.Magnitudes.Model.D z) m n)) (@Eq (Recheck.Magnitudes.Rel (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc X)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc Y)))
~~~

</details>

## S87

`Recheck.Magnitudes.Measure.rootRatio`　[Lean 声明与证明](../Magnitudes.lean#L831)

由 2 的正平方根给出的量比与自身合成，等于由 2 给出的量比。对每个分数，该平方根量比都不同于分数的量比。

**范围**　root 和 fractionValue 由有号量模型给定，结论写成关系的合成与不等。

~~~text
Recheck.Magnitudes.seq (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc PhilosophyLean.Frege.Book.Signed.root)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc PhilosophyLean.Frege.Book.Signed.root)) = Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.whole 2)) ∧ ∀ (p : PhilosophyLean.Frege.Book.NewNumbers.Pair), Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc PhilosophyLean.Frege.Book.Signed.root) ≠ Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.fractionValue p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq (Recheck.Magnitudes.Rel (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S)) (@Recheck.Magnitudes.seq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc PhilosophyLean.Frege.Book.Signed.root)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc PhilosophyLean.Frege.Book.Signed.root))) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.whole 2)))) (∀ (p : PhilosophyLean.Frege.Book.NewNumbers.Pair), @Ne (Recheck.Magnitudes.Rel (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc PhilosophyLean.Frege.Book.Signed.root)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.fractionValue p)))
~~~

</details>

## S88

`Recheck.Magnitudes.Measure.distinct`　[Lean 声明与证明](../Magnitudes.lean#L847)

对任一自然数 n 和有号量 x，计数名称 count(n) 与度量名称 amount(x) 总不相同。

**范围**　两类名称以和类型的两个注入表示，区分由该项解释给定。

~~~text
∀ (n : Nat) (x : PhilosophyLean.Frege.Book.Signed.S), Recheck.Magnitudes.Measure.count n ≠ Recheck.Magnitudes.Measure.amount x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat) (x : PhilosophyLean.Frege.Book.Signed.S), @Ne Recheck.Magnitudes.Measure.Name (Recheck.Magnitudes.Measure.count n) (Recheck.Magnitudes.Measure.amount x)
~~~

</details>

## S89

`Recheck.Magnitudes.Measure.transfer`　[Lean 声明与证明](../Magnitudes.lean#L848)

任取自然数 m、n，它们嵌入有号量后的度量名称相同，当且仅当原来的计数名称相同。

**范围**　两侧各在自己的一类中作相等判断。

~~~text
∀ (m n : Nat), Recheck.Magnitudes.Measure.amount (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.whole m)) = Recheck.Magnitudes.Measure.amount (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.whole n)) ↔ Recheck.Magnitudes.Measure.count m = Recheck.Magnitudes.Measure.count n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (m n : Nat), Iff (@Eq Recheck.Magnitudes.Measure.Name (Recheck.Magnitudes.Measure.amount (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.whole m))) (Recheck.Magnitudes.Measure.amount (PhilosophyLean.Frege.Book.Signed.inc (PhilosophyLean.Frege.Book.Signed.whole n)))) (@Eq Recheck.Magnitudes.Measure.Name (Recheck.Magnitudes.Measure.count m) (Recheck.Magnitudes.Measure.count n))
~~~

</details>

## S90

`Recheck.Magnitudes.Measure.defFive`　[Lean 声明与证明](../Magnitudes.lean#L863)

取任意正单位 u、z 和开下段 X、Y。对平移对 (D(u·inc X),D(u)) 和 (D(z·inc Y),D(z))，每对正整数倍下的超过、相等与不足三种判断都逐项一致，当且仅当 R(inc X)＝R(inc Y)。

**范围**　对读《原本》卷五定义五，第一与第三项取同倍，第二与第四项另取同倍。

~~~text
∀ {u z : PhilosophyLean.Frege.Book.Signed.S}, ¬PhilosophyLean.Frege.Book.Signed.le u 0 → ¬PhilosophyLean.Frege.Book.Signed.le z 0 → ∀ (X Y : PhilosophyLean.Frege.Book.Signed.M), Recheck.Magnitudes.Measure.three (Recheck.Magnitudes.Model.D (u * PhilosophyLean.Frege.Book.Signed.inc X)) (Recheck.Magnitudes.Model.D u) (Recheck.Magnitudes.Model.D (z * PhilosophyLean.Frege.Book.Signed.inc Y)) (Recheck.Magnitudes.Model.D z) ↔ Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc X) = Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc Y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {u z : PhilosophyLean.Frege.Book.Signed.S}, Not (PhilosophyLean.Frege.Book.Signed.le u 0) → Not (PhilosophyLean.Frege.Book.Signed.le z 0) → ∀ (X Y : PhilosophyLean.Frege.Book.Signed.M), Iff (Recheck.Magnitudes.Measure.three (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) u (PhilosophyLean.Frege.Book.Signed.inc X))) (Recheck.Magnitudes.Model.D u) (Recheck.Magnitudes.Model.D (@HMul.hMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.S (@instHMul PhilosophyLean.Frege.Book.Signed.S PhilosophyLean.Frege.Book.Signed.instMulS) z (PhilosophyLean.Frege.Book.Signed.inc Y))) (Recheck.Magnitudes.Model.D z)) (@Eq (Recheck.Magnitudes.Rel (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc X)) (Recheck.Magnitudes.Measure.ratio (PhilosophyLean.Frege.Book.Signed.inc Y)))
~~~

</details>

## S91

`Recheck.Magnitudes.Measure.timesSum`　[Lean 声明与证明](../Magnitudes.lean#L882)

任意两平移先合成再取 m＋1 倍，等于各自取 m＋1 倍再合成。

**范围**　只检验两项相加，量取平移。

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S) (m : Nat), Recheck.Magnitudes.mul (Recheck.Magnitudes.seq (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y)) m = Recheck.Magnitudes.seq (Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) m) (Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D y) m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : PhilosophyLean.Frege.Book.Signed.S) (m : Nat), @Eq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (@Recheck.Magnitudes.seq PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) (Recheck.Magnitudes.Model.D y)) m) (@Recheck.Magnitudes.seq PhilosophyLean.Frege.Book.Signed.S (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) m) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D y) m))
~~~

</details>

## S92

`Recheck.Magnitudes.Measure.timesTimes`　[Lean 声明与证明](../Magnitudes.lean#L887)

把同一个平移先取 m＋1 倍再取 n＋1 倍，结果是原平移的第 (m＋1)n＋m 项倍量。

**范围**　序号再加一，所得实际倍数为 (m＋1)(n＋1)。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S) (m n : Nat), Recheck.Magnitudes.mul (Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) m) n = Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) ((m + 1) * n + m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S) (m n : Nat), @Eq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) m) n) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) m 1) n) m))
~~~

</details>

## S93

`Recheck.Magnitudes.Measure.plusTimes`　[Lean 声明与证明](../Magnitudes.lean#L893)

同一平移的第 m 项与第 n 项倍量合成，等于该平移的第 m＋n＋1 项倍量。

**范围**　把序号还原成取倍次数，正好是 m＋1 与 n＋1 之和。

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S) (m n : Nat), Recheck.Magnitudes.seq (Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) m) (Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) n) = Recheck.Magnitudes.mul (Recheck.Magnitudes.Model.D x) (m + n + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : PhilosophyLean.Frege.Book.Signed.S) (m n : Nat), @Eq (Recheck.Magnitudes.Rel PhilosophyLean.Frege.Book.Signed.S) (@Recheck.Magnitudes.seq PhilosophyLean.Frege.Book.Signed.S (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) m) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) n)) (@Recheck.Magnitudes.mul PhilosophyLean.Frege.Book.Signed.S (Recheck.Magnitudes.Model.D x) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) m n) 1))
~~~

</details>
