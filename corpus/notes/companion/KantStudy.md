# 康德　刑罚的归算、幸福的份额与钟声　·　KantStudy

[校记与原典位置](../KantStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/KantStudy.lean)

## S1

`Recheck.KantStudy.penaltyByAspect`　[Lean 声明与证明](../checks/KantStudy.lean#L11)

设每一应受的苦都由同一人承担，并且从他乐意承担的这一方面看，这项苦不应算作刑罚。只凭当事人和苦就能对每一方面都判准是否应罚，当且仅当没有哪一方面有哪项苦应算作刑罚。

**范围**　同一人承担同一项苦时，从哪一方面归算仍会影响判定。这里给出了略去这一项的确切条件。

~~~text
∀ {R P H : Type} (person : R → P) (due takes : R → H → Prop), Recheck.KantStudy.personal person due takes → (∀ (s : R) (h : H), takes s h → ¬due s h) → ((∃ (verdict : P → H → Prop), ∀ (r : R) (h : H), verdict (person r) h ↔ due r h) ↔ ¬∃ (r : R), ∃ (h : H), due r h)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {R P H : Type} (person : R → P) (due takes : R → H → Prop), @Recheck.KantStudy.personal R P H person due takes → (∀ (s : R) (h : H), takes s h → Not (due s h)) → Iff (@Exists (P → H → Prop) fun (verdict : P → H → Prop) => ∀ (r : R) (h : H), Iff (verdict (person r) h) (due r h)) (Not (@Exists R fun (r : R) => @Exists H fun (h : H) => due r h))
~~~

</details>

## S2

`Recheck.KantStudy.sameBearer`　[Lean 声明与证明](../checks/KantStudy.lean#L27)

任给非空的旧债表，可以给同一人标出旧人与新人两个方面。以旧人看应受的苦、以新人看承担的苦都恰好照表列出。每项应受的苦都有本人承担，且就其承担的方面看不应受罚。若还要求两方面标记相同，承担条件就不成立。

**范围**　以表中一项旧债即可检验最后一层。布尔标记随方面改变，当事人标记始终不变。

~~~text
∀ {P H : Type} (oldDebt : P → H → Prop), (∃ (p : P), ∃ (h : H), oldDebt p h) → ∃ (due : P × Bool → H → Prop), ∃ (takes : P × Bool → H → Prop), Recheck.KantStudy.personal Prod.fst due takes ∧ (∀ (s : P × Bool) (h : H), takes s h → ¬due s h) ∧ (∀ (p : P) (h : H), due (p, false) h ↔ oldDebt p h) ∧ (∀ (p : P) (h : H), takes (p, true) h ↔ oldDebt p h) ∧ ¬Recheck.KantStudy.personal id due takes
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P H : Type} (oldDebt : P → H → Prop), (@Exists P fun (p : P) => @Exists H fun (h : H) => oldDebt p h) → @Exists (Prod P Bool → H → Prop) fun (due : Prod P Bool → H → Prop) => @Exists (Prod P Bool → H → Prop) fun (takes : Prod P Bool → H → Prop) => And (@Recheck.KantStudy.personal (Prod P Bool) P H (@Prod.fst P Bool) due takes) (And (∀ (s : Prod P Bool) (h : H), takes s h → Not (due s h)) (And (∀ (p : P) (h : H), Iff (due (@Prod.mk P Bool p false) h) (oldDebt p h)) (And (∀ (p : P) (h : H), Iff (takes (@Prod.mk P Bool p true) h) (oldDebt p h)) (Not (@Recheck.KantStudy.personal (Prod P Bool) (Prod P Bool) H (@id (Prod P Bool)) due takes)))))
~~~

</details>

## S3

`Recheck.KantStudy.sameTotalAndOrder`　[Lean 声明与证明](../checks/KantStudy.lean#L54)

存在两张各有三份正整数的应得与获赠表，总量相同、首份相同，任两份的严格大小关系也相同，却没有一个分母为正、分子非负的统一有理数能将每项应得份额换成对应的获赠份额。

**范围**　检验的是逐项成比例的条件。保持排序和总量仍留有改动其余两份的余地。

~~~text
∃ (due : Fin 3 → Nat), ∃ (gift : Fin 3 → Nat), (∀ (i : Fin 3), 0 < due i ∧ 0 < gift i) ∧ Recheck.KantStudy.total due = Recheck.KantStudy.total gift ∧ due 0 = gift 0 ∧ (∀ (i j : Fin 3), due i < due j ↔ gift i < gift j) ∧ ¬∃ (p : Nat), ∃ (q : Nat), 0 < q ∧ ∀ (i : Fin 3), q * gift i = p * due i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Fin 3 → Nat) fun (due : Fin 3 → Nat) => @Exists (Fin 3 → Nat) fun (gift : Fin 3 → Nat) => And (∀ (i : Fin 3), And (@LT.lt Nat instLTNat 0 (due i)) (@LT.lt Nat instLTNat 0 (gift i))) (And (@Eq Nat (Recheck.KantStudy.total due) (Recheck.KantStudy.total gift)) (And (@Eq Nat (due 0) (gift 0)) (And (∀ (i j : Fin 3), Iff (@LT.lt Nat instLTNat (due i) (due j)) (@LT.lt Nat instLTNat (gift i) (gift j))) (Not (@Exists Nat fun (p : Nat) => @Exists Nat fun (q : Nat) => And (@LT.lt Nat instLTNat 0 q) (∀ (i : Fin 3), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) q (gift i)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) p (due i))))))))
~~~

</details>

## S4

`Recheck.KantStudy.disjointErrors`　[Lean 声明与证明](../checks/KantStudy.lean#L80)

在无钟声的试验表里，若二人从未同时误听，则按频数乘积检验二人的误听相互独立，当且仅当至少一人一次也没误听。

**范围**　独立用交叉相乘的计数式表示，不须先作除法。

~~~text
∀ (s : Recheck.KantStudy.SilentTrials), s.both = 0 → (Recheck.KantStudy.independent s ↔ s.leftOnly = 0 ∨ s.rightOnly = 0)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s : Recheck.KantStudy.SilentTrials), @Eq Nat s.both 0 → Iff (Recheck.KantStudy.independent s) (Or (@Eq Nat s.leftOnly 0) (@Eq Nat s.rightOnly 0))
~~~

</details>

## S5

`Recheck.KantStudy.sameErrorRates`　[Lean 声明与证明](../checks/KantStudy.lean#L86)

可以有两张各十六次的无钟声试验表，两张上每人都各误听四次。第一张二人误听独立且确有同误，第二张不独立且一次也没有同误。

**范围**　固定每人的误听次数，变动共同误听的次数即可分开两种情形。

~~~text
∃ (a : Recheck.KantStudy.SilentTrials), ∃ (b : Recheck.KantStudy.SilentTrials), a.neither + a.leftOnly + a.rightOnly + a.both = 16 ∧ b.neither + b.leftOnly + b.rightOnly + b.both = 16 ∧ a.leftOnly + a.both = 4 ∧ a.rightOnly + a.both = 4 ∧ b.leftOnly + b.both = 4 ∧ b.rightOnly + b.both = 4 ∧ Recheck.KantStudy.independent a ∧ 0 < a.both ∧ ¬Recheck.KantStudy.independent b ∧ b.both = 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists Recheck.KantStudy.SilentTrials fun (a : Recheck.KantStudy.SilentTrials) => @Exists Recheck.KantStudy.SilentTrials fun (b : Recheck.KantStudy.SilentTrials) => And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a.neither a.leftOnly) a.rightOnly) a.both) 16) (And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) b.neither b.leftOnly) b.rightOnly) b.both) 16) (And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a.leftOnly a.both) 4) (And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a.rightOnly a.both) 4) (And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) b.leftOnly b.both) 4) (And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) b.rightOnly b.both) 4) (And (Recheck.KantStudy.independent a) (And (@LT.lt Nat instLTNat 0 a.both) (And (Not (Recheck.KantStudy.independent b)) (@Eq Nat b.both 0)))))))))
~~~

</details>

## S6

`Recheck.KantStudy.threeObjects`　[Lean 声明与证明](../checks/KantStudy.lean#L99)

设凡直接受命之事都能听命做到，倾向之爱可以发生却不能听命做到，乐意践履的心意不直接受命，为此努力则直接受命。那么有可以发生而不直接受命的事，努力能听命做到，且努力既不同于倾向之爱也不同于那种心意。

**范围**　AA V 83 三处用语各有位置。要分开努力与心意，用到了心意不直接受命这一明列的前提。

~~~text
∀ {X : Type} (possible atWill direct : X → Prop) (feeling temper tryFor : X), (∀ (x : X), direct x → atWill x) → possible feeling → ¬atWill feeling → ¬direct temper → direct tryFor → (∃ (x : X), possible x ∧ ¬direct x) ∧ atWill tryFor ∧ tryFor ≠ feeling ∧ tryFor ≠ temper
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (possible atWill direct : X → Prop) (feeling temper tryFor : X), (∀ (x : X), direct x → atWill x) → possible feeling → Not (atWill feeling) → Not (direct temper) → direct tryFor → And (@Exists X fun (x : X) => And (possible x) (Not (direct x))) (And (atWill tryFor) (And (@Ne X tryFor feeling) (@Ne X tryFor temper)))
~~~

</details>

## S7

`Recheck.KantStudy.stillOpen`　[Lean 声明与证明](../checks/KantStudy.lean#L111)

可以在自然数上安排可发生、能听命做到、直接受命三种谓词。直接受命都能听命做到，0 可以发生却不能听命做到，2 和 1 都直接受命，且 0 与 1、1 与 2 各不相同。

**范围**　依次以 0 指倾向之爱，1 指乐意践履的心意，2 指为此努力。只保留对倾向之爱的条件，就容许这份赋值。

~~~text
∃ (possible : Nat → Prop), ∃ (atWill : Nat → Prop), ∃ (direct : Nat → Prop), (∀ (x : Nat), direct x → atWill x) ∧ possible 0 ∧ ¬atWill 0 ∧ direct 2 ∧ direct 1 ∧ 0 ≠ 1 ∧ 1 ≠ 2
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Prop) fun (possible : Nat → Prop) => @Exists (Nat → Prop) fun (atWill : Nat → Prop) => @Exists (Nat → Prop) fun (direct : Nat → Prop) => And (∀ (x : Nat), direct x → atWill x) (And (possible 0) (And (Not (atWill 0)) (And (direct 2) (And (direct 1) (And (@Ne Nat 0 1) (@Ne Nat 1 2))))))
~~~

</details>

## S8

`Recheck.KantStudy.noExtraOrder`　[Lean 声明与证明](../checks/KantStudy.lean#L120)

若已乐意践履时无须另命，只因敬重而践履时另命的驱动办法又同所求心意相抵，则在这两种践履中找不到既须另命又无此抵触的情形。

**范围**　量词只在两种条件至少满足其一的情形上排除这样的另命。

~~~text
∀ {S : Type} (glad justRespect needed opposed : S → Prop), (∀ (s : S), glad s → ¬needed s) → (∀ (s : S), justRespect s → opposed s) → ¬∃ (s : S), (glad s ∨ justRespect s) ∧ needed s ∧ ¬opposed s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (glad justRespect needed opposed : S → Prop), (∀ (s : S), glad s → Not (needed s)) → (∀ (s : S), justRespect s → opposed s) → Not (@Exists S fun (s : S) => And (Or (glad s) (justRespect s)) (And (needed s) (Not (opposed s))))
~~~

</details>
