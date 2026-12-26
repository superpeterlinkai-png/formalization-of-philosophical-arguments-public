# 斯宾诺莎　事物的持续、立约与表决、爱神和理解情感　·　Spinoza

[校记与原典位置](../Spinoza.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Spinoza.lean)

## S1

`Recheck.SpinozaStudy.firstInterruption`　[Lean 声明与证明](../checks/Spinoza.lean#L7)

若此物起初存在，且每步只要存在而未受外来毁坏就延续到下一步，则任取末步 t，或一直到 t 都存在，或有一步 n 早于 t，此前直到 n 都在，n 到下一步间有外来毁坏，下一步已不在。

**范围**　按离散的观察步检验首次消失，允许有外因而未毁灭。

~~~text
∀ (alive hit : Nat → Prop), alive 0 → (∀ (n : Nat), alive n → ¬hit n → alive (n + 1)) → ∀ (t : Nat), (∀ (j : Nat), j ≤ t → alive j) ∨ ∃ (n : Nat), n < t ∧ (∀ (j : Nat), j ≤ n → alive j) ∧ hit n ∧ ¬alive (n + 1)
~~~

## S2

`Recheck.SpinozaStudy.adviceAtEveryPact`　[Lean 声明与证明](../checks/Spinoza.lean#L36)

对一切在当事人遇险时劝其行诈的准则，每次可能的缔约都至少有一位当事人被劝行诈，恰在每次可能的缔约都有一位当事人遇险时成立。

**范围**　所有符合条件的劝告都列入。遇险包括可借失信脱险这一条件。

~~~text
∀ {P C : Type} (possible : C → Prop) (party urgent : P → C → Prop), (∀ (advise : P → C → Prop), (∀ (p : P) (c : C), party p c → urgent p c → advise p c) → ∀ (c : C), possible c → ∃ (p : P), party p c ∧ advise p c) ↔ ∀ (c : C), possible c → ∃ (p : P), party p c ∧ urgent p c
~~~

## S3

`Recheck.SpinozaStudy.distinctOccasions`　[Lean 声明与证明](../checks/Spinoza.lean#L51)

给定非空的一群人，可以安排两个场合，使遇险者总受劝行诈。在一处人人遇险且受劝，另一处人人都既未遇险也未受劝。于是确实有人受过劝，却并非每次都有人受劝。

**范围**　同一批人参加两次，按场合分别记录危险和劝告。

~~~text
∀ {P : Type}, P → ∃ (urgent : P → Bool → Prop), ∃ (advise : P → Bool → Prop), (∀ (p : P) (c : Bool), urgent p c → advise p c) ∧ (∀ (p : P), urgent p true ∧ advise p true) ∧ (∀ (p : P), ¬urgent p false ∧ ¬advise p false) ∧ (∃ (p : P), ∃ (c : Bool), advise p c) ∧ ¬∀ (c : Bool), ∃ (p : P), advise p c
~~~

## S4

`Recheck.SpinozaStudy.oneCouncillor`　[Lean 声明与证明](../checks/Spinoza.lean#L72)

一位顾问把反对改为赞成，票数从不足一百变为至少一百，当且仅当其他各族已给九十九票，本族其余顾问全都赞成。

**范围**　全族一致才给指定一案投一票。这里把这位顾问原先不支持记成反对。

~~~text
∀ (other : Nat) (rest : List Bool), other + Recheck.SpinozaStudy.familyVote false rest < 100 ∧ 100 ≤ other + Recheck.SpinozaStudy.familyVote true rest ↔ other = 99 ∧ ∀ (v : Bool), v ∈ rest → v = true
~~~

## S5

`Recheck.SpinozaStudy.togetherOnList`　[Lean 声明与证明](../checks/Spinoza.lean#L92)

若可达到的场合非空，每个形象都有可建立联系的场合，又能将任意两个场合已建立的联系一同保留到某个场合，则任意给定的有限形象清单都可在一个场合中全部建立联系。

**范围**　联系指同神的观念相联。保存条件另加，空清单也须有场合。

~~~text
∀ {I S : Type} (tie : S → I → Prop), S → (∀ (i : I), ∃ (s : S), tie s i) → (∀ (s t : S), ∃ (u : S), ∀ (i : I), tie s i ∨ tie t i → tie u i) → ∀ (images : List I), ∃ (s : S), ∀ (i : I), i ∈ images → tie s i
~~~

## S6

`Recheck.SpinozaStudy.withoutLastImage`　[Lean 声明与证明](../checks/Spinoza.lean#L110)

可用自然数编号场合和形象，使每个形象都能建立联系，任意两场合的联系也都能在一个场合里保留。任意有限清单都能在一次思考中全部建立联系，却没有一次思考能把所有形象都联系起来。

**范围**　第 n 次只保留编号小于 n 的形象，这给出了一个具体的赋值。

~~~text
∃ (tie : Nat → Nat → Prop), (∀ (i : Nat), ∃ (s : Nat), tie s i) ∧ (∀ (s t : Nat), ∃ (u : Nat), ∀ (i : Nat), tie s i ∨ tie t i → tie u i) ∧ (∀ (images : List Nat), ∃ (s : Nat), ∀ (i : Nat), i ∈ images → tie s i) ∧ ¬∃ (s : Nat), ∀ (i : Nat), tie s i
~~~

## S7

`Recheck.SpinozaStudy.degreesOfLove`　[Lean 声明与证明](../checks/Spinoza.lean#L130)

设理解自己和情感会使人喜悦并伴有神作原因的观念，二者合起来恰是爱神的条件。又设两次都有此理解时，理解更多则喜悦更大，两次都伴有神作原因的观念时，喜悦更大则爱更深。若两次都理解而后一次理解更多，则两次都爱神且后一次爱得更深。

**范围**　只取相比较时次序的传递，没有固定两种强度的比值。

~~~text
∀ {S : Type} (understands cause joy loves : S → Prop) (more joyAbove loveAbove : S → S → Prop), (∀ (s : S), understands s → joy s ∧ cause s) → (∀ (s : S), loves s ↔ joy s ∧ cause s) → (∀ (y x : S), understands y → understands x → more y x → joyAbove y x) → (∀ (y x : S), cause y → cause x → joyAbove y x → loveAbove y x) → ∀ (x y : S), understands x → understands y → more y x → loves x ∧ loves y ∧ loveAbove y x
~~~

## S8

`Recheck.SpinozaStudy.fullSupport`　[Lean 声明与证明](../checks/Spinoza.lean#L147)

若凡能滋养乙的形象都能滋养甲，另有形象能滋养甲却不能滋养乙时，甲就比乙更占据心灵，那么由所有形象都能滋养爱神，可知它比任何一种漏掉至少一个形象的情感都更占据心灵。

**范围**　以严格包含说明形象较多，并将对活跃频率的比较收进前提。

~~~text
∀ {I A : Type} (support : A → I → Prop) (occupiesMore : A → A → Prop) (love : A), (∀ (i : I), support love i) → (∀ (a b : A), (∀ (i : I), support b i → support a i) → (∃ (i : I), support a i ∧ ¬support b i) → occupiesMore a b) → ∀ (b : A), (∃ (i : I), ¬support b i) → occupiesMore love b
~~~

## S9

`Recheck.SpinozaStudy.equalSupports`　[Lean 声明与证明](../checks/Spinoza.lean#L157)

可使两种情感都受全部两个形象滋养，满足“所受滋养的形象范围严格包含另一种时就占据心灵更多”，同时没有任何一种比其余所有情感都更占据心灵。

**范围**　两种情感所联系的形象一样。命题没有要求在范围相同时分出高下。

~~~text
∃ (support : Bool → Bool → Prop), ∃ (more : Bool → Bool → Prop), (∀ (a i : Bool), support a i) ∧ (∀ (a b : Bool), (∀ (i : Bool), support b i → support a i) → (∃ (i : Bool), support a i ∧ ¬support b i) → more a b) ∧ ¬∃ (a : Bool), ∀ (b : Bool), b ≠ a → more a b
~~~

## S10

`Recheck.SpinozaStudy.sadnessAsUnderstood`　[Lean 声明与证明](../checks/Spinoza.lean#L171)

设某一面已被理解就不再受动，悲哀须是被动的，恨须有悲哀，而且理解带来喜悦。于是就每一已理解的方面都没有悲哀，也都没有恨且有喜悦。

**范围**　所有推论保持同一方面。肯定喜悦另用理解带来喜悦这一项。

~~~text
∀ {I : Type} (understood passive sad hate joy : I → Prop), (∀ (i : I), understood i → ¬passive i) → (∀ (i : I), sad i → passive i) → (∀ (i : I), hate i → sad i) → (∀ (i : I), understood i → joy i) → (∀ (i : I), understood i → ¬sad i) ∧ ∀ (i : I), understood i → ¬hate i ∧ joy i
~~~

## S11

`Recheck.SpinozaStudy.activeDesire`　[Lean 声明与证明](../checks/Spinoza.lean#L183)

可以让理解排除受动，悲哀必为受动，凡不受动必有喜悦或欲望。在标为真的一面已理解，不再悲哀，有欲望却没有喜悦，标为假的另一面仍有悲哀。

**范围**　只取第三部命题 59 的分类，未加上理解本身令人喜悦。

~~~text
∃ (clear : Bool → Prop), ∃ (passive : Bool → Prop), ∃ (sad : Bool → Prop), ∃ (desire : Bool → Prop), ∃ (joy : Bool → Prop), (∀ (i : Bool), clear i → ¬passive i) ∧ (∀ (i : Bool), sad i → passive i) ∧ (∀ (i : Bool), ¬passive i → joy i ∨ desire i) ∧ clear true ∧ ¬sad true ∧ desire true ∧ ¬joy true ∧ sad false
~~~

## S12

`Recheck.SpinozaStudy.reciprocalAim`　[Lean 声明与证明](../checks/Spinoza.lean#L198)

若求神回爱就至少设想一种实现，每种设想的实现都有回爱，且在这些设想中回爱会使所爱者毁灭，毁灭又带来悲哀。再设只要有设想的实现而每一种都带来悲哀，就不会去求，则不会求神回爱。

**范围**　从回爱想到所爱者毁灭的条件只施于设想中的实现。

~~~text
∀ {W : Type} (aim : Prop) (candidates returned destroyed sad : W → Prop), (aim → ∃ (w : W), candidates w) → (∀ (w : W), candidates w → returned w) → (∀ (w : W), candidates w → returned w → destroyed w) → (∀ (w : W), destroyed w → sad w) → ((∃ (w : W), candidates w) → (∀ (w : W), candidates w → sad w) → ¬aim) → ¬aim
~~~

## S13

`Recheck.SpinozaStudy.consequencesInView`　[Lean 声明与证明](../checks/Spinoza.lean#L212)

可使可能情形都没有回爱，求回爱须设想至少一种实现，设想的实现都有回爱，毁灭都引致悲哀，有设想的实现且每种都引致悲哀便不会去求。仍可以既有可能情形，又有毁灭的情形，且确实求回爱。

**范围**　只保留对可能情形的限制，未要求在所设想的情形也承认回爱会使所爱者毁灭。

~~~text
∃ (possible : Bool → Prop), ∃ (candidates : Bool → Prop), ∃ (returned : Bool → Prop), ∃ (destroyed : Bool → Prop), ∃ (sad : Bool → Prop), ∃ (aim : Prop), (∀ (w : Bool), possible w → ¬returned w) ∧ (aim → ∃ (w : Bool), candidates w) ∧ (∀ (w : Bool), candidates w → returned w) ∧ (∀ (w : Bool), destroyed w → sad w) ∧ ((∃ (w : Bool), candidates w) → (∀ (w : Bool), candidates w → sad w) → ¬aim) ∧ (∃ (w : Bool), possible w) ∧ (∃ (w : Bool), destroyed w) ∧ aim
~~~

## S14

`Recheck.SpinozaStudy.fixedInadequate`　[Lean 声明与证明](../checks/Spinoza.lean#L229)

设两边各有 a、b 个充分观念，同有 n 个不充分观念且 n 为正。第一边充分观念的份额小于第二边，恰好在 a 小于 b 时。第二边不充分观念的份额小于第一边，也恰好在 a 小于 b 时。

**范围**　份额比较写成交叉乘积的不等式。观念按件等重是这项解释的约定。

~~~text
∀ (a b n : Nat), 0 < n → (a * (b + n) < b * (a + n) ↔ a < b) ∧ (n * (a + n) < n * (b + n) ↔ a < b)
~~~

## S15

`Recheck.SpinozaStudy.smallShare`　[Lean 声明与证明](../checks/Spinoza.lean#L240)

任取正整数 n 和 k，都有正数 a 等于 kn，并且 kn 严格小于总数 a 加 n。

**范围**　取 n 个不充分观念与 a 个充分观念，即能使前者的份额小于 1/k。

~~~text
∀ (n k : Nat), 0 < n → 0 < k → ∃ (a : Nat), a = k * n ∧ 0 < a ∧ k * n < a + n
~~~
