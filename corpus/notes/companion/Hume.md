# 休谟　颜色的次序、未具名的死讯与探病时见到的征象　·　Hume

[校记与原典位置](../Hume.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Hume.lean)

## S1

`Recheck.HumeStudy.loss`　[Lean 声明与证明](../checks/Hume.lean#L10)

设甲乙为不同的儿子，想到其中任何一位遇害都使父亲悲痛。从只知死者为二人之一到知其为甲，姓名由未定到确定。悲痛与否两次都有定论，每种可能的悲痛答复在一条消息下能出现，当且仅当它在另一条下也能出现。

**范围**　两条消息分别留下两种和一种情形。这个答复只记是否悲痛。

~~~text
∀ {S : Type} (son other : S), son ≠ other → ∀ (grief : S → Bool), (∀ (s : S), s = son ∨ s = other → grief s = true) → let news := fun (s : S) => s = son ∨ s = other; let named := fun (s : S) => s = son; ¬Recheck.HumeStudy.settled news id ∧ Recheck.HumeStudy.settled named id ∧ Recheck.HumeStudy.settled news grief ∧ Recheck.HumeStudy.settled named grief ∧ ∀ (b : Bool), (∃ (s : S), news s ∧ grief s = b) ↔ ∃ (s : S), named s ∧ grief s = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {S : Type} (son other : S), @Ne S son other → ∀ (grief : S → Bool), (∀ (s : S), Or (@Eq S s son) (@Eq S s other) → @Eq Bool (grief s) true) → let news := fun (s : S) => Or (@Eq S s son) (@Eq S s other); let named := fun (s : S) => @Eq S s son; And (Not (@Recheck.HumeStudy.settled S S news (@id S))) (And (@Recheck.HumeStudy.settled S S named (@id S)) (And (@Recheck.HumeStudy.settled S Bool news grief) (And (@Recheck.HumeStudy.settled S Bool named grief) (∀ (b : Bool), Iff (@Exists S fun (s : S) => And (news s) (@Eq Bool (grief s) b)) (@Exists S fun (s : S) => And (named s) (@Eq Bool (grief s) b))))))
~~~

</details>

## S2

`Recheck.HumeStudy.bedside`　[Lean 声明与证明](../checks/Hume.lean#L30)

任取床边观察所得的一种征象。远处保留生死和征象的一切组合，近处只保留与所见征象相符的组合。任意只涉及生死的条件，在远处尚可能成立，当且仅当在近处也可能成立。征象本身从未定变为已定。

**范围**　把存活与否和可见的细节各取两值，未给四种组合配上权重。

~~~text
∀ (seen : Bool), let away := fun (x : Bool × Bool) => True; let near := fun (x : Bool × Bool) => x.snd = seen; (∀ (p : Bool → Prop), (∃ (x : Bool × Bool), away x ∧ p x.fst) ↔ ∃ (x : Bool × Bool), near x ∧ p x.fst) ∧ ¬Recheck.HumeStudy.settled away Prod.snd ∧ Recheck.HumeStudy.settled near Prod.snd
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (seen : Bool), let away := fun (x : Prod Bool Bool) => True; let near := fun (x : Prod Bool Bool) => @Eq Bool (@Prod.snd Bool Bool x) seen; And (∀ (p : Bool → Prop), Iff (@Exists (Prod Bool Bool) fun (x : Prod Bool Bool) => And (away x) (p (@Prod.fst Bool Bool x))) (@Exists (Prod Bool Bool) fun (x : Prod Bool Bool) => And (near x) (p (@Prod.fst Bool Bool x)))) (And (Not (@Recheck.HumeStudy.settled (Prod Bool Bool) Bool away (@Prod.snd Bool Bool))) (@Recheck.HumeStudy.settled (Prod Bool Bool) Bool near (@Prod.snd Bool Bool)))
~~~

</details>

## S3

`Recheck.HumeStudy.condition`　[Lean 声明与证明](../checks/Hume.lean#L52)

任取四个自然数 a、b、c、d，给定征象不改变生还比重的交叉乘积等式成立，当且仅当 ad＝bc。

**范围**　按比重理解时还要总重和符合这一征象的总重都为正。

~~~text
∀ (a b c d : Nat), Recheck.HumeStudy.unchanged a b c d ↔ a * d = b * c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (a b c d : Nat), Iff (Recheck.HumeStudy.unchanged a b c d) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) a d) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) b c))
~~~

</details>

## S4

`Recheck.HumeStudy.samePossibilities`　[Lean 声明与证明](../checks/Hume.lean#L60)

两组权重 (2,2,2,2) 和 (1,3,3,1) 的前两项之和相同，四项之和也相同。给定征象后，第一组满足比重不变的等式，第二组不满足。

**范围**　前两项是生还，第一和第三项是见此征象。两组中每一项都有正权重。

~~~text
2 + 2 = 1 + 3 ∧ 2 + 2 + 2 + 2 = 1 + 3 + 3 + 1 ∧ Recheck.HumeStudy.unchanged 2 2 2 2 ∧ ¬Recheck.HumeStudy.unchanged 1 3 3 1
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 2 2) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 1 3)) (And (@Eq Nat (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 2 2) 2) 2) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) 1 3) 3) 1)) (And (Recheck.HumeStudy.unchanged 2 2 2 2) (Not (Recheck.HumeStudy.unchanged 1 3 3 1))))
~~~

</details>

## S5

`Recheck.HumeStudy.linkedShades`　[Lean 声明与证明](../checks/Hume.lean#L67)

任取一列观念和序号 n。若从第 0 项到第 n 项每对相邻者相同，则第 0 项与第 n 项相同。

**范围**　这里比较同一性，相邻者很难分辨是另一个条件。

~~~text
∀ {I : Type} (idea : Nat → I) (n : Nat), (∀ (j : Nat), j < n → idea j = idea (j + 1)) → idea 0 = idea n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (idea : Nat → I) (n : Nat), (∀ (j : Nat), @LT.lt Nat instLTNat j n → @Eq I (idea j) (idea (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1))) → @Eq I (idea 0) (idea n)
~~~

</details>

## S6

`Recheck.HumeStudy.oneDifference`　[Lean 声明与证明](../checks/Hume.lean#L77)

任取一列观念，若第 0 项与第 n 项不同，便有 j 小于 n，使第 j 项与其后一项不同。

**范围**　所给论证用经典逻辑保证有这样一对，没有指定位置。

~~~text
∀ {I : Type} (idea : Nat → I) (n : Nat), idea 0 ≠ idea n → ∃ (j : Nat), j < n ∧ idea j ≠ idea (j + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (idea : Nat → I) (n : Nat), @Ne I (idea 0) (idea n) → @Exists Nat fun (j : Nat) => And (@LT.lt Nat instLTNat j n) (@Ne I (idea j) (idea (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1)))
~~~

</details>

## S7

`Recheck.HumeStudy.twoAtStart`　[Lean 声明与证明](../checks/Hume.lean#L85)

存在一列只有两种取值的观念，第 0 项和第 2 项不同，第 0 项和第 1 项相同，因而前三项中相邻者并非每对都不同。

**范围**　让前两格相同，以检验从首尾有别能得到多强的结论。

~~~text
∃ (idea : Nat → Bool), idea 0 ≠ idea 2 ∧ idea 0 = idea 1 ∧ ¬∀ (j : Nat), j < 2 → idea j ≠ idea (j + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Bool) fun (idea : Nat → Bool) => And (@Ne Bool (idea 0) (idea 2)) (And (@Eq Bool (idea 0) (idea 1)) (Not (∀ (j : Nat), @LT.lt Nat instLTNat j 2 → @Ne Bool (idea j) (idea (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j 1)))))
~~~

</details>

## S8

`Recheck.HumeStudy.singleGap`　[Lean 声明与证明](../checks/Hume.lean#L93)

任取连续三格，若两端都看见，中间没有看见，则有个严格居中的未见位置，三格中任一未见位置都等于它。

**范围**　深浅已用连续的整数编号。辨认空位时尚未写入对那种蓝的想象。

~~~text
∀ (before : Nat) (seen : Nat → Prop), seen before → seen (before + 2) → ¬seen (before + 1) → ∃ (x : Nat), before < x ∧ x < before + 2 ∧ ¬seen x ∧ ∀ (y : Nat), before ≤ y → y ≤ before + 2 → ¬seen y → y = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (before : Nat) (seen : Nat → Prop), seen before → seen (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 2) → Not (seen (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 1)) → @Exists Nat fun (x : Nat) => And (@LT.lt Nat instLTNat before x) (And (@LT.lt Nat instLTNat x (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 2)) (And (Not (seen x)) (∀ (y : Nat), @LE.le Nat instLENat before y → @LE.le Nat instLENat y (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 2) → Not (seen y) → @Eq Nat y x)))
~~~

</details>

## S9

`Recheck.HumeStudy.locatedGap`　[Lean 声明与证明](../checks/Hume.lean#L104)

从任一自然数起，都能排出一张所见表和两张想象能力表。所见表中连续三格两端可见、中间缺失。两张能力表在中间这一格以外都与所见表一致。在这一格，甲表能想出，乙表不能。

**范围**　两张表只改变一个位置。哪张表合乎观看者实际的能力，仍要读休谟对例子的说明。

~~~text
∀ (before : Nat), ∃ (seen : Nat → Prop), ∃ (canA : Nat → Prop), ∃ (canB : Nat → Prop), seen before ∧ seen (before + 2) ∧ ¬seen (before + 1) ∧ (∀ (y : Nat), y ≠ before + 1 → (canA y ↔ seen y) ∧ (canB y ↔ seen y)) ∧ canA (before + 1) ∧ ¬canB (before + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (before : Nat), @Exists (Nat → Prop) fun (seen : Nat → Prop) => @Exists (Nat → Prop) fun (canA : Nat → Prop) => @Exists (Nat → Prop) fun (canB : Nat → Prop) => And (seen before) (And (seen (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 2)) (And (Not (seen (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 1))) (And (∀ (y : Nat), @Ne Nat y (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 1) → And (Iff (canA y) (seen y)) (Iff (canB y) (seen y))) (And (canA (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 1)) (Not (canB (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) before 1)))))))
~~~

</details>

## S10

`Recheck.HumeStudy.possibleImage`　[Lean 声明与证明](../checks/Hume.lean#L116)

有一种未见过的色调能在某次可行活动中被想出。指定的一次实际活动中所想出的色调却全都见过。因此“凡能想出的都见过”不成立。

**范围**　色调和活动各用两个值。活动的编号本身没有时间含义。

~~~text
∃ (seen : Bool → Prop), ∃ (formed : Bool → Bool → Prop), ∃ (actual : Bool), ∃ (a : Bool), ¬seen a ∧ (∃ (c : Bool), formed c a) ∧ (∀ (x : Bool), formed actual x → seen x) ∧ ¬∀ (x : Bool), (∃ (c : Bool), formed c x) → seen x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (seen : Bool → Prop) => @Exists (Bool → Bool → Prop) fun (formed : Bool → Bool → Prop) => @Exists Bool fun (actual : Bool) => @Exists Bool fun (a : Bool) => And (Not (seen a)) (And (@Exists Bool fun (c : Bool) => formed c a) (And (∀ (x : Bool), formed actual x → seen x) (Not (∀ (x : Bool), (@Exists Bool fun (c : Bool) => formed c x) → seen x))))
~~~

</details>

## S11

`Recheck.HumeStudy.correspondingOrigin`　[Lean 声明与证明](../checks/Hume.lean#L134)

若每次摹写都保留所表性质，且每次的来源都比所得者出现得早，那么经一次或多次有限摹写相连的任意两项，起项与末项所表性质相同，起项也严格在先。

**范围**　从相应的性质和时间两方面检验，不要求起项本身已经判明为印象。

~~~text
∀ {I X : Type} (copy : I → I → Prop) (content : I → X) (time : I → Nat), (∀ (x y : I), copy x y → content x = content y) → (∀ (x y : I), copy x y → time x < time y) → ∀ {p y : I}, Recheck.HumeStudy.Origin copy p y → content p = content y ∧ time p < time y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (copy : I → I → Prop) (content : I → X) (time : I → Nat), (∀ (x y : I), copy x y → @Eq X (content x) (content y)) → (∀ (x y : I), copy x y → @LT.lt Nat instLTNat (time x) (time y)) → ∀ {p y : I}, @Recheck.HumeStudy.Origin I copy p y → And (@Eq X (content p) (content y)) (@LT.lt Nat instLTNat (time p) (time y))
~~~

</details>

## S12

`Recheck.HumeStudy.anotherImage`　[Lean 声明与证明](../checks/Hume.lean#L147)

可令第 1 项直接摹写第 0 项，第 2 项直接摹写第 1 项。第 2 项的来源可追溯到第 0 项，却没有直接摹写第 0 项。

**范围**　0、1、2 依次表示印象、初次观念、对先前观念的观念。

~~~text
∃ (copy : Nat → Nat → Prop), copy 0 1 ∧ copy 1 2 ∧ Recheck.HumeStudy.Origin copy 0 2 ∧ ¬copy 0 2
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Nat → Nat → Prop) fun (copy : Nat → Nat → Prop) => And (copy 0 1) (And (copy 1 2) (And (@Recheck.HumeStudy.Origin Nat copy 0 2) (Not (copy 0 2))))
~~~

</details>

## S13

`Recheck.HumeStudy.noCorrespondingImpression`　[Lean 声明与证明](../checks/Hume.lean#L154)

设每次摹写均保留所表性质，来源都严格在先。若在某一项出现之前的任何印象都与它所表性质不同，就没有一个印象能经一次或多次有限摹写产生这一项。

**范围**　这一步把缺失的印象放回第二层观念的说明，沿途相应的性质始终固定。

~~~text
∀ {I X : Type} (copy : I → I → Prop) (content : I → X) (time : I → Nat) (impression : I → Prop) (y : I), (∀ (x z : I), copy x z → content x = content z) → (∀ (x z : I), copy x z → time x < time z) → (∀ (p : I), impression p → time p < time y → content p ≠ content y) → ¬∃ (p : I), impression p ∧ Recheck.HumeStudy.Origin copy p y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I X : Type} (copy : I → I → Prop) (content : I → X) (time : I → Nat) (impression : I → Prop) (y : I), (∀ (x z : I), copy x z → @Eq X (content x) (content z)) → (∀ (x z : I), copy x z → @LT.lt Nat instLTNat (time x) (time z)) → (∀ (p : I), impression p → @LT.lt Nat instLTNat (time p) (time y) → @Ne X (content p) (content y)) → Not (@Exists I fun (p : I) => And (impression p) (@Recheck.HumeStudy.Origin I copy p y))
~~~

</details>
