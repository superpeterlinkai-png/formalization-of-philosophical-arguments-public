# 罗素的蕴涵推理与尼科德的单一原始命题　·　Implication

[校记与原典位置](../Deduction.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Implication.lean)

## S1

`Recheck.Implication.exchange`　[Lean 声明与证明](../checks/Implication.lean#L12) · [原条 2709](../entries/09-Russell.md#2709)

若已知 r 蕴涵非 s，可以换得 s 蕴涵非 r。

**范围**　第 153 页。靠析取换序便知道这条推理保真，不必先决定 r、s 的真假。

~~~text
∀ {r s : Prop}, PhilosophyLean.Russell.Book.implies r ¬s → PhilosophyLean.Russell.Book.implies s ¬r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {r s : Prop}, PhilosophyLean.Russell.Book.implies r (Not s) → PhilosophyLean.Russell.Book.implies s (Not r)
~~~

</details>

## S2

`Recheck.Implication.easy`　[Lean 声明与证明](../checks/Implication.lean#L16) · [原条 2709](../entries/09-Russell.md#2709)

p 假或 q 真时，实质蕴涵都可成立。

**范围**　第 153 页。第一种情况下用不上真前件。第二种情形若靠已知的 q 才建立蕴涵，q 就非由此新知。

~~~text
∀ (p q : Prop), (¬p → PhilosophyLean.Russell.Book.implies p q) ∧ (q → PhilosophyLean.Russell.Book.implies p q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Prop), And (Not p → PhilosophyLean.Russell.Book.implies p q) (q → PhilosophyLean.Russell.Book.implies p q)
~~~

</details>

## S3

`Recheck.Implication.allCases`　[Lean 声明与证明](../checks/Implication.lean#L28) · [原条 2709](../entries/09-Russell.md#2709)

假定排中律。每个情形中从 p 到 q 的实质蕴涵都成立，当且仅当 p 严格蕴涵 q。

**范围**　反向取经典排中。限制在给定情形集合，不判断情形集合本身是否穷尽可能。

~~~text
∀ {W : Type u_1} {p q : W → Prop}, (∀ (a : Prop), a ∨ ¬a) → ((∀ (w : W), Recheck.Implication.Material p q w) ↔ Recheck.Implication.Strict p q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type u_1} {p q : W → Prop}, (∀ (a : Prop), Or a (Not a)) → Iff (∀ (w : W), @Recheck.Implication.Material W p q w) (@Recheck.Implication.Strict W p q)
~~~

</details>

## S4

`Recheck.Implication.unknownSide`　[Lean 声明与证明](../checks/Implication.lean#L33) · [原条 2709](../entries/09-Russell.md#2709)

每一情形实质蕴涵都真，未必能断定前件处处假或后件处处真。

**范围**　前后件都取「此处为真位」。只知道条件式并没有交付同一个在所有情形都成立的选支。

~~~text
∃ (p : Bool → Prop), ∃ (q : Bool → Prop), (∀ (w : Bool), Recheck.Implication.Material p q w) ∧ (¬∀ (w : Bool), ¬p w) ∧ ¬∀ (w : Bool), q w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (p : Bool → Prop) => @Exists (Bool → Prop) fun (q : Bool → Prop) => And (∀ (w : Bool), @Recheck.Implication.Material Bool p q w) (And (Not (∀ (w : Bool), Not (p w))) (Not (∀ (w : Bool), q w)))
~~~

</details>

## S5

`Recheck.Implication.oneCase`　[Lean 声明与证明](../checks/Implication.lean#L43) · [原条 2709](../entries/09-Russell.md#2709)

在两个布尔情形上，可取 p、q 使命名为 true 的情形中 p、q 以及从 p 到 q 的实质蕴涵都真，但 p 不严格蕴涵 q。

**范围**　把两个不同的情形同时收入。现实处可以已有真前件和真后件。

~~~text
∃ (p : Bool → Prop), ∃ (q : Bool → Prop), p true ∧ q true ∧ Recheck.Implication.Material p q true ∧ ¬Recheck.Implication.Strict p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (p : Bool → Prop) => @Exists (Bool → Prop) fun (q : Bool → Prop) => And (p true) (And (q true) (And (@Recheck.Implication.Material Bool p q true) (Not (@Recheck.Implication.Strict Bool p q))))
~~~

</details>

## S6

`Recheck.Implication.extremes`　[Lean 声明与证明](../checks/Implication.lean#L49) · [原条 2709](../entries/09-Russell.md#2709)

若 q 是处处成立的，任给 p 都严格蕴涵 q。若 p 无处成立，也能严格蕴涵每个 q。

**范围**　1914 年第 246 页。这里比第一处的真假多管了其余各处。左右两路各自成立。

~~~text
∀ {W : Type u_1} (p q : W → Prop), ((∀ (w : W), ¬p w) → Recheck.Implication.Strict p q) ∧ ((∀ (w : W), q w) → Recheck.Implication.Strict p q)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type u_1} (p q : W → Prop), And ((∀ (w : W), Not (p w)) → @Recheck.Implication.Strict W p q) ((∀ (w : W), q w) → @Recheck.Implication.Strict W p q)
~~~

</details>

## S7

`Recheck.Implication.denial`　[Lean 声明与证明](../checks/Implication.lean#L54) · [原条 2709](../entries/09-Russell.md#2709)

在排中律下，p 的否定严格蕴涵 p，当且仅当 p 在每个情形中为真。

**范围**　1914 年第 245 页。双重否定消去在第一方向显式使用。

~~~text
∀ {W : Type u_1} {p : W → Prop}, (∀ (a : Prop), a ∨ ¬a) → (Recheck.Implication.Strict (Recheck.Implication.neg p) p ↔ ∀ (w : W), p w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type u_1} {p : W → Prop}, (∀ (a : Prop), Or a (Not a)) → Iff (@Recheck.Implication.Strict W (@Recheck.Implication.neg W p) p) (∀ (w : W), p w)
~~~

</details>

## S8

`Recheck.Implication.s9`　[Lean 声明与证明](../checks/Implication.lean#L59) · [原条 2673](../entries/09-Russell.md#2673)

两层析取里，若外层要求遍及情形而里层只在当前位置取析取，交换前两项可行。

**范围**　试读 1914 年第 243 页 S9。每个位置都能单独重新分组。

~~~text
∀ {W : Type u_1} (p q r : W → Prop), Recheck.Implication.Strict (Recheck.Implication.either p (Recheck.Implication.plus q r)) (Recheck.Implication.either q (Recheck.Implication.plus p r))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type u_1} (p q r : W → Prop), @Recheck.Implication.Strict W (@Recheck.Implication.either W p (@Recheck.Implication.plus W q r)) (@Recheck.Implication.either W q (@Recheck.Implication.plus W p r))
~~~

</details>

## S9

`Recheck.Implication.s8Test`　[Lean 声明与证明](../checks/Implication.lean#L71) · [原条 2673](../entries/09-Russell.md#2673)

假定排中律。对情形域 W 而言，1914 年的 S8 式普遍成立，当且仅当 W 至多有一个情形。

**范围**　第 243 页。这里明列命题取遍所有谓词和经典排中。只检验这个模型，并未证明作者原演算自身推出这个结论。

~~~text
∀ {W : Type u_1}, (∀ (a : Prop), a ∨ ¬a) → (Recheck.Implication.Eight W ↔ ∀ (a b : W), a = b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type u_1}, (∀ (a : Prop), Or a (Not a)) → Iff (Recheck.Implication.Eight W) (∀ (a b : W), @Eq W a b)
~~~

</details>

## S10

`Recheck.Implication.twoCases`　[Lean 声明与证明](../checks/Implication.lean#L86) · [原条 2673](../entries/09-Russell.md#2673)

两个真假位置，外项总假，中项在一个位置真，末项为中项的否定，S8 的换位即失败。

**范围**　给出具体赋值。内层析取在所有情形都满足，换位后失掉这项条件。

~~~text
¬Recheck.Implication.Eight Bool
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (Recheck.Implication.Eight Bool)
~~~

</details>

## S11

`Recheck.Implication.joint`　[Lean 声明与证明](../checks/Implication.lean#L98) · [原条 2673](../entries/09-Russell.md#2673)

先让后两项共同为真，再问能否和第一项相容，前两项可以交换。

**范围**　1918 年第 300–301 页 3·02、3·14。这里列出交换前两项的方向，证人仍是同一处。

~~~text
∀ {W : Type u_1} (p q r : W → Prop), Recheck.Implication.Strict (Recheck.Implication.together p (Recheck.Implication.both q r)) (Recheck.Implication.together q (Recheck.Implication.both p r))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type u_1} (p q r : W → Prop), @Recheck.Implication.Strict W (@Recheck.Implication.together W p (@Recheck.Implication.both W q r)) (@Recheck.Implication.together W q (@Recheck.Implication.both W p r))
~~~

</details>

## S12

`Recheck.Implication.calendar`　[Lean 声明与证明](../checks/Implication.lean#L111) · [原条 2673](../entries/09-Russell.md#2673)

在星期二这一处，星期二与「星期四和明天是星期五相容」相容，却与「星期四且明天是星期五」不相容。星期四与「星期二和明天是星期五相容」也不相容。

**范围**　1918 年第 300 页。取两个候选日已经够用。最后一项顺便检验把两层都当相容时不可随便换序。

~~~text
Recheck.Implication.together Recheck.Implication.tuesday (Recheck.Implication.together Recheck.Implication.thursday Recheck.Implication.fridayTomorrow) Recheck.Implication.Day.tue ∧ ¬Recheck.Implication.together Recheck.Implication.tuesday (Recheck.Implication.both Recheck.Implication.thursday Recheck.Implication.fridayTomorrow) Recheck.Implication.Day.tue ∧ ¬Recheck.Implication.together Recheck.Implication.thursday (Recheck.Implication.together Recheck.Implication.tuesday Recheck.Implication.fridayTomorrow) Recheck.Implication.Day.tue
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Implication.together Recheck.Implication.Day Recheck.Implication.tuesday (@Recheck.Implication.together Recheck.Implication.Day Recheck.Implication.thursday Recheck.Implication.fridayTomorrow) Recheck.Implication.Day.tue) (And (Not (@Recheck.Implication.together Recheck.Implication.Day Recheck.Implication.tuesday (@Recheck.Implication.both Recheck.Implication.Day Recheck.Implication.thursday Recheck.Implication.fridayTomorrow) Recheck.Implication.Day.tue)) (Not (@Recheck.Implication.together Recheck.Implication.Day Recheck.Implication.thursday (@Recheck.Implication.together Recheck.Implication.Day Recheck.Implication.tuesday Recheck.Implication.fridayTomorrow) Recheck.Implication.Day.tue)))
~~~

</details>
