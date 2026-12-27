# 罗素的归纳证明与命题函数的范围　·　Functions

[校记与原典位置](../Functions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Functions.lean)

## S1

`Recheck.Functions.sometimes`　[Lean 声明与证明](../checks/Functions.lean#L11) · [原条 2711](../entries/09-Russell.md#2711)

若存在满足 F 的项或不存在这样的项，则 F 至少一次为真，当且仅当 F 并非处处为假。

**范围**　第 160 页。反向所用的排中只涉及存在判断本身。取值域可空。

~~~text
∀ {A : Type u_1} {F : A → Prop}, ((∃ (x : A), F x) ∨ ¬∃ (x : A), F x) → ((∃ (x : A), F x) ↔ ¬∀ (x : A), ¬F x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : A → Prop}, Or (@Exists A fun (x : A) => F x) (Not (@Exists A fun (x : A) => F x)) → Iff (@Exists A fun (x : A) => F x) (Not (∀ (x : A), Not (F x)))
~~~

</details>

## S2

`Recheck.Functions.none`　[Lean 声明与证明](../checks/Functions.lean#L16) · [原条 2712](../entries/09-Russell.md#2712)

若每一项都属于 F 或不属于 F，则「没有一个 F 是 G」与「F 和 G 没有共同实例」等价。

**范围**　第 162 页。由没有共同实例转成逐项的实质蕴涵，用到逐处判定前件的条件。

~~~text
∀ {A : Type u_1} {F G : A → Prop}, (∀ (x : A), F x ∨ ¬F x) → ((PhilosophyLean.Russell.Book.AllAre F fun (x : A) => ¬G x) ↔ ¬PhilosophyLean.Russell.Book.SomeAre F G)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : A → Prop}, (∀ (x : A), Or (F x) (Not (F x))) → Iff (@PhilosophyLean.Russell.Book.AllAre A F fun (x : A) => Not (G x)) (Not (@PhilosophyLean.Russell.Book.SomeAre A F G))
~~~

</details>

## S3

`Recheck.Functions.someNot`　[Lean 声明与证明](../checks/Functions.lean#L22) · [原条 2712](../entries/09-Russell.md#2712)

假定排中律。有些 F 不是 G，当且仅当并非所有 F 都是 G。

**范围**　第 162–164 页。先反设无见证，再逐处得到后件的双重否定。这里把排中列明。

~~~text
∀ {A : Type u_1} {F G : A → Prop}, (∀ (P : Prop), P ∨ ¬P) → ((PhilosophyLean.Russell.Book.SomeAre F fun (x : A) => ¬G x) ↔ ¬PhilosophyLean.Russell.Book.AllAre F G)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : A → Prop}, (∀ (P : Prop), Or P (Not P)) → Iff (@PhilosophyLean.Russell.Book.SomeAre A F fun (x : A) => Not (G x)) (Not (@PhilosophyLean.Russell.Book.AllAre A F G))
~~~

</details>

## S4

`Recheck.Functions.conversion`　[Lean 声明与证明](../checks/Functions.lean#L31) · [原条 2661](../entries/09-Russell.md#2661)

设对每一项 x 都有 F 适用于 x 或不适用于 x。「无论 G 如何，若所有 F 都是 G 则有些 G 是 F」成立，当且仅当 F 有实例。

**范围**　第 164 页。正向拿自身作另一词项，需实质自蕴涵。反向交付见证。

~~~text
∀ {A : Type u_1} {F : A → Prop}, (∀ (x : A), F x ∨ ¬F x) → ((∀ (G : A → Prop), PhilosophyLean.Russell.Book.AllAre F G → PhilosophyLean.Russell.Book.SomeAre G F) ↔ ∃ (x : A), F x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : A → Prop}, (∀ (x : A), Or (F x) (Not (F x))) → Iff (∀ (G : A → Prop), @PhilosophyLean.Russell.Book.AllAre A F G → @PhilosophyLean.Russell.Book.SomeAre A G F) (@Exists A fun (x : A) => F x)
~~~

</details>

## S5

`Recheck.Functions.accident`　[Lean 声明与证明](../checks/Functions.lean#L41) · [原条 2661](../entries/09-Russell.md#2661)

两端有共同实例，还可以中项空缺。

**范围**　第 164 页。要反驳一条普遍规则，空中项本身只照顾前提，还要安排结论失败。

~~~text
∃ (M : Unit → Prop), ∃ (F : Unit → Prop), ∃ (G : Unit → Prop), PhilosophyLean.Russell.Book.AllAre M F ∧ PhilosophyLean.Russell.Book.AllAre M G ∧ (¬∃ (x : Unit), M x) ∧ PhilosophyLean.Russell.Book.SomeAre F G
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Prop) fun (M : Unit → Prop) => @Exists (Unit → Prop) fun (F : Unit → Prop) => @Exists (Unit → Prop) fun (G : Unit → Prop) => And (@PhilosophyLean.Russell.Book.AllAre Unit M F) (And (@PhilosophyLean.Russell.Book.AllAre Unit M G) (And (Not (@Exists Unit fun (x : Unit) => M x)) (@PhilosophyLean.Russell.Book.SomeAre Unit F G)))
~~~

</details>

## S6

`Recheck.Functions.hasBall`　[Lean 声明与证明](../checks/Functions.lean#L51) · [原条 2711](../entries/09-Russell.md#2711)

从所有球都白得出可能是白球，对任意颜色条件皆有效，恰好当袋里有球。

**范围**　第 165 页的抽球已给了一个见证。这里把它从普遍条件中分开。

~~~text
∀ {A : Type u_1} (bag : A → Prop), (∀ (white : A → Prop), Recheck.Functions.Must bag white → Recheck.Functions.May bag white) ↔ ∃ (x : A), bag x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (bag : A → Prop), Iff (∀ (white : A → Prop), @Recheck.Functions.Must A bag white → @Recheck.Functions.May A bag white) (@Exists A fun (x : A) => bag x)
~~~

</details>

## S7

`Recheck.Functions.overlap`　[Lean 声明与证明](../checks/Functions.lean#L61) · [原条 2711](../entries/09-Russell.md#2711)

若 a 在袋中且袋中球必白，则可能取到白球，且「不可能取到白球」不成立。

**范围**　第 165 页的 sometimes 包括 always 在内。若想要互斥的第三种，要另要求也有不白的球。

~~~text
∀ {A : Type u_1} {bag white : A → Prop} {a : A}, bag a → Recheck.Functions.Must bag white → Recheck.Functions.May bag white ∧ ¬Recheck.Functions.Cannot bag white
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {bag white : A → Prop} {a : A}, bag a → @Recheck.Functions.Must A bag white → And (@Recheck.Functions.May A bag white) (Not (@Recheck.Functions.Cannot A bag white))
~~~

</details>

## S8

`Recheck.Functions.mixed`　[Lean 声明与证明](../checks/Functions.lean#L66) · [原条 2711](../entries/09-Russell.md#2711)

在排中律下，袋中可能取到白球而不一定取到白球，当且仅当袋中有白球也有非白球。

**范围**　从非全称取得另一个见证时用经典排中。没有要求白球和非白球机会一样大。

~~~text
∀ {A : Type u_1}, (∀ (p : Prop), p ∨ ¬p) → ∀ (bag white : A → Prop), Recheck.Functions.May bag white ∧ ¬Recheck.Functions.Must bag white ↔ Recheck.Functions.May bag white ∧ Recheck.Functions.May bag fun (x : A) => ¬white x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, (∀ (p : Prop), Or p (Not p)) → ∀ (bag white : A → Prop), Iff (And (@Recheck.Functions.May A bag white) (Not (@Recheck.Functions.Must A bag white))) (And (@Recheck.Functions.May A bag white) (@Recheck.Functions.May A bag fun (x : A) => Not (white x)))
~~~

</details>

## S9

`Recheck.Functions.shrink`　[Lean 声明与证明](../checks/Functions.lean#L75) · [原条 2711](../entries/09-Russell.md#2711)

若 F 包含在 G 中，且在 G 中必为白，则在 F 中也必为白。又可在两个布尔对象上取 F、G 和白色条件，使 F 包含在 G 中且 F 非空，在 G 中可能取到白球，在 F 中却不可能取到白球。

**范围**　第 165 页。限制在仍有对象的新域也能失去白球。这里变化的是未定的 x 可取哪些值。

~~~text
∀ {A : Type u_1}, (∀ (F G white : A → Prop), (∀ (x : A), F x → G x) → Recheck.Functions.Must G white → Recheck.Functions.Must F white) ∧ ∃ (F : Bool → Prop), ∃ (G : Bool → Prop), ∃ (white : Bool → Prop), (∀ (x : Bool), F x → G x) ∧ (∃ (x : Bool), F x) ∧ Recheck.Functions.May G white ∧ Recheck.Functions.Cannot F white
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, And (∀ (F G white : A → Prop), (∀ (x : A), F x → G x) → @Recheck.Functions.Must A G white → @Recheck.Functions.Must A F white) (@Exists (Bool → Prop) fun (F : Bool → Prop) => @Exists (Bool → Prop) fun (G : Bool → Prop) => @Exists (Bool → Prop) fun (white : Bool → Prop) => And (∀ (x : Bool), F x → G x) (And (@Exists Bool fun (x : Bool) => F x) (And (@Recheck.Functions.May Bool G white) (@Recheck.Functions.Cannot Bool F white))))
~~~

</details>

## S10

`Recheck.Functions.asName`　[Lean 声明与证明](../checks/Functions.lean#L86) · [原条 2680](../entries/09-Russell.md#2680)

任给 a。把由 F 作出的摹状词放进任一谓词 G，结果都与 G(a) 等值，当且仅当 a 是唯一满足 F 的项。

**范围**　第 176–178 页。反方向只要取「等于 a」，不必给空描述补一个默认对象。

~~~text
∀ {A : Type u_1} {F : A → Prop} (a : A), (∀ (G : A → Prop), PhilosophyLean.Russell.descriptionHolds F G ↔ G a) ↔ Recheck.Functions.Only F a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : A → Prop} (a : A), Iff (∀ (G : A → Prop), Iff (@PhilosophyLean.Russell.descriptionHolds A F G) (G a)) (@Recheck.Functions.Only A F a)
~~~

</details>

## S11

`Recheck.Functions.father`　[Lean 声明与证明](../checks/Functions.lean#L95) · [原条 2686](../entries/09-Russell.md#2686)

「y 的父亲有钱」这类说法能对每个 y 用某个对象来代，当且仅当对每个 y 相关者有且只有一个。

**范围**　第 180 页。这还没要求一个函数一次取齐所有 y 的父亲。

~~~text
∀ {A : Type u_1} {B : Type u_2} (R : A → B → Prop), (∀ (y : B), ∃ (x : A), ∀ (G : A → Prop), PhilosophyLean.Russell.descriptionHolds (fun (a : A) => R a y) G ↔ G x) ↔ ∀ (y : B), ∃ (x : A), Recheck.Functions.Only (fun (a : A) => R a y) x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} (R : A → B → Prop), Iff (∀ (y : B), @Exists A fun (x : A) => ∀ (G : A → Prop), Iff (@PhilosophyLean.Russell.descriptionHolds A (fun (a : A) => R a y) G) (G x)) (∀ (y : B), @Exists A fun (x : A) => @Recheck.Functions.Only A (fun (a : A) => R a y) x)
~~~

</details>

## S12

`Recheck.Functions.graph`　[Lean 声明与证明](../checks/Functions.lean#L102) · [原条 2686](../entries/09-Russell.md#2686)

若先交来整条函数，它处处可以代入描述的充要条件是原关系恰为其图。

**范围**　第 180 页。R 把被描述的一端放在左边，函数从右边的 y 出发。

~~~text
∀ {A : Type u_1} {B : Type u_2} (R : A → B → Prop) (f : B → A), (∀ (y : B) (G : A → Prop), PhilosophyLean.Russell.descriptionHolds (fun (a : A) => R a y) G ↔ G (f y)) ↔ ∀ (y : B) (x : A), R x y ↔ x = f y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {B : Type u_2} (R : A → B → Prop) (f : B → A), Iff (∀ (y : B) (G : A → Prop), Iff (@PhilosophyLean.Russell.descriptionHolds A (fun (a : A) => R a y) G) (G (f y))) (∀ (y : B) (x : A), Iff (R x y) (@Eq A x (f y)))
~~~

</details>

## S13

`Recheck.Functions.tooMany`　[Lean 声明与证明](../checks/Functions.lean#L108) · [原条 2663](../entries/09-Russell.md#2663)

多于一个满足者时，整句外否定为真，把否定放进述谓所得的描述句为假。

**范围**　第 179 页用没有国王的例子。这里检验同样缺乏唯一指称的另一端。

~~~text
∀ {A : Type u_1} {F : A → Prop} {a b : A}, F a → F b → a ≠ b → ∀ (P : A → Prop), ¬PhilosophyLean.Russell.descriptionHolds F P ∧ ¬PhilosophyLean.Russell.descriptionHolds F fun (x : A) => ¬P x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F : A → Prop} {a b : A}, F a → F b → @Ne A a b → ∀ (P : A → Prop), And (Not (@PhilosophyLean.Russell.descriptionHolds A F P)) (Not (@PhilosophyLean.Russell.descriptionHolds A F fun (x : A) => Not (P x)))
~~~

</details>

## S14

`Recheck.Functions.scopeIff`　[Lean 声明与证明](../checks/Functions.lean#L115) · [原条 2713](../entries/09-Russell.md#2713)

固定一个述谓，在其肯定描述句真伪可分的条件下，两种否定互推恰当描述有唯一满足者。

**范围**　第 179 页。若连这个判定前提也不想给，对全部述谓量化，见 RevisitLanguage 的另一证。

~~~text
∀ {A : Type u_1} {F G : A → Prop}, PhilosophyLean.Russell.descriptionHolds F G ∨ ¬PhilosophyLean.Russell.descriptionHolds F G → ((¬PhilosophyLean.Russell.descriptionHolds F G ↔ PhilosophyLean.Russell.descriptionHolds F fun (x : A) => ¬G x) ↔ ∃ (a : A), Recheck.Functions.Only F a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {F G : A → Prop}, Or (@PhilosophyLean.Russell.descriptionHolds A F G) (Not (@PhilosophyLean.Russell.descriptionHolds A F G)) → Iff (Iff (Not (@PhilosophyLean.Russell.descriptionHolds A F G)) (@PhilosophyLean.Russell.descriptionHolds A F fun (x : A) => Not (G x))) (@Exists A fun (a : A) => @Recheck.Functions.Only A F a)
~~~

</details>

## S15

`Recheck.Functions.twoClues`　[Lean 声明与证明](../checks/Functions.lean#L125) · [原条 2681](../entries/09-Russell.md#2681)

在两种案情和四名候选者上，可安排每案都有唯一作案者且他满足两条线索。有一名候选者只符合第一条，另有一名只符合第二条，没有谁是两案共同的作案者。

**范围**　第 178 页。这回没有把线索取作真常项。A、B 是人身上的两个特征，两个布尔坐标合起来标记四个嫌疑人。

~~~text
∃ (who : Bool → Bool × Bool → Prop), ∃ (a : Bool × Bool → Prop), ∃ (b : Bool × Bool → Prop), (∀ (w : Bool), PhilosophyLean.Russell.descriptionHolds (who w) fun (x : Bool × Bool) => a x ∧ b x) ∧ (∃ (x : Bool × Bool), a x ∧ ¬b x) ∧ (∃ (y : Bool × Bool), ¬a y ∧ b y) ∧ ¬∃ (x : Bool × Bool), ∀ (w : Bool), who w x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prod Bool Bool → Prop) fun (who : Bool → Prod Bool Bool → Prop) => @Exists (Prod Bool Bool → Prop) fun (a : Prod Bool Bool → Prop) => @Exists (Prod Bool Bool → Prop) fun (b : Prod Bool Bool → Prop) => And (∀ (w : Bool), @PhilosophyLean.Russell.descriptionHolds (Prod Bool Bool) (who w) fun (x : Prod Bool Bool) => And (a x) (b x)) (And (@Exists (Prod Bool Bool) fun (x : Prod Bool Bool) => And (a x) (Not (b x))) (And (@Exists (Prod Bool Bool) fun (y : Prod Bool Bool) => And (Not (a y)) (b y)) (Not (@Exists (Prod Bool Bool) fun (x : Prod Bool Bool) => ∀ (w : Bool), who w x))))
~~~

</details>

## S16

`Recheck.Functions.fewer`　[Lean 声明与证明](../checks/Functions.lean#L148) · [原条 2714](../entries/09-Russell.md#2714)

对一切性质作后裔检验通过，在任意选定的代表范围内也通过。

**范围**　第 185 页。缩小可用的性质范围，所认下的后裔只会增多。

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop} {a x : A} {s : A → A}, PhilosophyLean.Russell.Book.Posterity a s x → Recheck.Functions.Restricted sat a s x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop} {a x : A} {s : A → A}, @PhilosophyLean.Russell.Book.Posterity A a s x → @Recheck.Functions.Restricted A D sat a s x
~~~

</details>

## S17

`Recheck.Functions.restore`　[Lean 声明与证明](../checks/Functions.lean#L152) · [原条 2714](../entries/09-Russell.md#2714)

可化归足以把限制了范围的后裔检验还原。

**范围**　第 191 页。用同一外延代表传递起点、后继条件和结论，不需要同时指定所有代表。

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop}, PhilosophyLean.Russell.Book.Reducible sat → ∀ (a : A) (s : A → A) (x : A), Recheck.Functions.Restricted sat a s x ↔ PhilosophyLean.Russell.Book.Posterity a s x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop}, @PhilosophyLean.Russell.Book.Reducible A D sat → ∀ (a : A) (s : A → A) (x : A), Iff (@Recheck.Functions.Restricted A D sat a s x) (@PhilosophyLean.Russell.Book.Posterity A a s x)
~~~

</details>

## S18

`Recheck.Functions.localTest`　[Lean 声明与证明](../checks/Functions.lean#L160) · [原条 2714](../entries/09-Russell.md#2714)

在固定起点、后继下，能表示后裔这一性质本身就足以还原这次检验。

**范围**　第 185 页的具体用途。无需从这一个用途倒推出全域可化归。

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop} (a : A) (s : A → A) (x : A) (d : D), PhilosophyLean.Russell.Book.Presents sat (PhilosophyLean.Russell.Book.Posterity a s) d → (Recheck.Functions.Restricted sat a s x ↔ PhilosophyLean.Russell.Book.Posterity a s x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop} (a : A) (s : A → A) (x : A) (d : D), @PhilosophyLean.Russell.Book.Presents A D sat (@PhilosophyLean.Russell.Book.Posterity A a s) d → Iff (@Recheck.Functions.Restricted A D sat a s x) (@PhilosophyLean.Russell.Book.Posterity A a s x)
~~~

</details>

## S19

`Recheck.Functions.barriers`　[Lean 声明与证明](../checks/Functions.lean#L168) · [原条 2714](../entries/09-Russell.md#2714)

假定排中律。给定始项 a 和后继操作 s，受限的遗传性质检验逐项认准 a 的全部后裔，当且仅当每个非后裔都可被某个可用的性质排除，这个性质须适用于 a 并在取后继时保持。

**范围**　通常无须同一个性质排除全部非后裔。列明排中律，用于把反例化成存在见证。

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop}, (∀ (C : Prop), C ∨ ¬C) → ∀ (a : A) (s : A → A), (∀ (x : A), Recheck.Functions.Restricted sat a s x ↔ PhilosophyLean.Russell.Book.Posterity a s x) ↔ ∀ (x : A), ¬PhilosophyLean.Russell.Book.Posterity a s x → ∃ (d : D), sat d a ∧ (∀ (b : A), sat d b → sat d (s b)) ∧ ¬sat d x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop}, (∀ (C : Prop), Or C (Not C)) → ∀ (a : A) (s : A → A), Iff (∀ (x : A), Iff (@Recheck.Functions.Restricted A D sat a s x) (@PhilosophyLean.Russell.Book.Posterity A a s x)) (∀ (x : A), Not (@PhilosophyLean.Russell.Book.Posterity A a s x) → @Exists D fun (d : D) => And (sat d a) (And (∀ (b : A), sat d b → sat d (s b)) (Not (sat d x))))
~~~

</details>

## S20

`Recheck.Functions.successive`　[Lean 声明与证明](../checks/Functions.lean#L206) · [原条 2684](../entries/09-Russell.md#2684)

两列的后继没有相撞，没有前项到达首项，其他每一项都有前项。

**范围**　这使下面的差异不能简单归因于多一个起点。第二列没有第一项。

~~~text
(∀ (x y : Recheck.Functions.Place), Recheck.Functions.step x = Recheck.Functions.step y → x = y) ∧ (∀ (x : Recheck.Functions.Place), Recheck.Functions.step x ≠ Recheck.Functions.Place.a 0) ∧ ∀ (y : Recheck.Functions.Place), y ≠ Recheck.Functions.Place.a 0 → ∃ (x : Recheck.Functions.Place), Recheck.Functions.step x = y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x y : Recheck.Functions.Place), @Eq Recheck.Functions.Place (Recheck.Functions.step x) (Recheck.Functions.step y) → @Eq Recheck.Functions.Place x y) (And (∀ (x : Recheck.Functions.Place), @Ne Recheck.Functions.Place (Recheck.Functions.step x) (Recheck.Functions.Place.a 0)) (∀ (y : Recheck.Functions.Place), @Ne Recheck.Functions.Place y (Recheck.Functions.Place.a 0) → @Exists Recheck.Functions.Place fun (x : Recheck.Functions.Place) => @Eq Recheck.Functions.Place (Recheck.Functions.step x) y))
~~~

</details>

## S21

`Recheck.Functions.singleton`　[Lean 声明与证明](../checks/Functions.lean#L231) · [原条 2684](../entries/09-Russell.md#2684)

这个性质库能单独挑出任何给定的一项。

**范围**　取严格超过它下标的界。远端同假的性质足够。

~~~text
∀ (x : Recheck.Functions.Place), Recheck.Functions.Available fun (y : Recheck.Functions.Place) => y = x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Functions.Place), Recheck.Functions.Available fun (y : Recheck.Functions.Place) => @Eq Recheck.Functions.Place y x
~~~

</details>

## S22

`Recheck.Functions.separated`　[Lean 声明与证明](../checks/Functions.lean#L235) · [原条 2684](../entries/09-Russell.md#2684)

对库中所有性质都无差别的两个个体相同。

**范围**　直接用只认第二个个体的性质。

~~~text
∀ (x y : Recheck.Functions.Place), (∀ (d : Recheck.Functions.Test), Recheck.Functions.see d x ↔ Recheck.Functions.see d y) → x = y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x y : Recheck.Functions.Place), (∀ (d : Recheck.Functions.Test), Iff (Recheck.Functions.see d x) (Recheck.Functions.see d y)) → @Eq Recheck.Functions.Place x y
~~~

</details>

## S23

`Recheck.Functions.constant`　[Lean 声明与证明](../checks/Functions.lean#L239) · [原条 2684](../entries/09-Russell.md#2684)

真、假常项都在库内。

**范围**　这里还排除了仅仅遗漏空类造成的差异。

~~~text
∀ (c : Prop), Recheck.Functions.Available fun (x : Recheck.Functions.Place) => c
~~~

## S24

`Recheck.Functions.boolean`　[Lean 声明与证明](../checks/Functions.lean#L242) · [原条 2684](../entries/09-Russell.md#2684)

库中取两个性质作任意二元真值运算，仍留在库中。

**范围**　取两个界之和作新界，用命题外延性传递真值。包括补、交和并。

~~~text
∀ {P Q : Recheck.Functions.Place → Prop}, Recheck.Functions.Available P → Recheck.Functions.Available Q → ∀ (op : Prop → Prop → Prop), Recheck.Functions.Available fun (x : Recheck.Functions.Place) => op (P x) (Q x)
~~~

## S25

`Recheck.Functions.onlyFirst`　[Lean 声明与证明](../checks/Functions.lean#L257) · [原条 2684](../entries/09-Russell.md#2684)

若性质取遍，零的后裔恰好落在第一列。

**范围**　这里仍用书里的遗传条件定义后裔。反向逐次取后继。

~~~text
∀ (x : Recheck.Functions.Place), PhilosophyLean.Russell.Book.Posterity (Recheck.Functions.Place.a 0) Recheck.Functions.step x ↔ Recheck.Functions.First x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Functions.Place), Iff (@PhilosophyLean.Russell.Book.Posterity Recheck.Functions.Place (Recheck.Functions.Place.a 0) Recheck.Functions.step x) (Recheck.Functions.First x)
~~~

</details>

## S26

`Recheck.Functions.noFirst`　[Lean 声明与证明](../checks/Functions.lean#L274) · [原条 2684](../entries/09-Russell.md#2684)

只收下标够大后取同一真值的性质，第一列就没有同外延代表。

**范围**　这次失掉的是一整列，尽管每个单项都可以表示。

~~~text
¬∃ (d : Recheck.Functions.Test), PhilosophyLean.Russell.Book.Presents Recheck.Functions.see Recheck.Functions.First d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@Exists Recheck.Functions.Test fun (d : Recheck.Functions.Test) => @PhilosophyLean.Russell.Book.Presents Recheck.Functions.Place Recheck.Functions.Test Recheck.Functions.see Recheck.Functions.First d)
~~~

</details>

## S27

`Recheck.Functions.missingFirst`　[Lean 声明与证明](../checks/Functions.lean#L280) · [原条 2684](../entries/09-Russell.md#2684)

在这两列上，不能给每一种性质都在允许的检验项中找到外延相同的代表。

**范围**　下面换掉第二列的后继，仍使用这个库。

~~~text
¬PhilosophyLean.Russell.Book.Reducible Recheck.Functions.see
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (@PhilosophyLean.Russell.Book.Reducible Recheck.Functions.Place Recheck.Functions.Test Recheck.Functions.see)
~~~

</details>

## S28

`Recheck.Functions.bothTracks`　[Lean 声明与证明](../checks/Functions.lean#L283) · [原条 2684](../entries/09-Russell.md#2684)

受限检验把两条列上的每一项都当作第一列首项的后裔。

**范围**　含首项的遗传性质已含全部第一列成员。界后同真，遂含第二列任意远的左端。沿后继可以从那里走回任一处。

~~~text
∀ (x : Recheck.Functions.Place), Recheck.Functions.Restricted Recheck.Functions.see (Recheck.Functions.Place.a 0) Recheck.Functions.step x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Functions.Place), @Recheck.Functions.Restricted Recheck.Functions.Place Recheck.Functions.Test Recheck.Functions.see (Recheck.Functions.Place.a 0) Recheck.Functions.step x
~~~

</details>

## S29

`Recheck.Functions.extra`　[Lean 声明与证明](../checks/Functions.lean#L306) · [原条 2684](../entries/09-Russell.md#2684)

仅用可用性质时，第二列的 r₀ 通过了后裔检验，用全部性质时通不过。

**范围**　第 185 页和第 191 页的关系。此反例只排除以个体分离和有限布尔封闭来保证那项归纳。

~~~text
Recheck.Functions.Restricted Recheck.Functions.see (Recheck.Functions.Place.a 0) Recheck.Functions.step (Recheck.Functions.Place.r 0) ∧ ¬PhilosophyLean.Russell.Book.Posterity (Recheck.Functions.Place.a 0) Recheck.Functions.step (Recheck.Functions.Place.r 0)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Functions.Restricted Recheck.Functions.Place Recheck.Functions.Test Recheck.Functions.see (Recheck.Functions.Place.a 0) Recheck.Functions.step (Recheck.Functions.Place.r 0)) (Not (@PhilosophyLean.Russell.Book.Posterity Recheck.Functions.Place (Recheck.Functions.Place.a 0) Recheck.Functions.step (Recheck.Functions.Place.r 0)))
~~~

</details>

## S30

`Recheck.Functions.preimage`　[Lean 声明与证明](../checks/Functions.lean#L311) · [原条 2684](../entries/09-Russell.md#2684)

旧后继的原像也留在性质库里。

**范围**　即使允许把 P(x) 改写成 P(后继 x)，这个反例仍然成立。只须把界调高一格。

~~~text
∀ {P : Recheck.Functions.Place → Prop}, Recheck.Functions.Available P → Recheck.Functions.Available fun (x : Recheck.Functions.Place) => P (Recheck.Functions.step x)
~~~

## S31

`Recheck.Functions.alternate`　[Lean 声明与证明](../checks/Functions.lean#L328) · [原条 2684](../entries/09-Russell.md#2684)

保留每个位置，改把第二列同下标的两项互换，所得后继仍是单射，仍恰好漏掉首项，也没有不动点。

**范围**　只改变第二列的后继关系，供下条比较。

~~~text
(∀ (x y : Recheck.Functions.Place), Recheck.Functions.paired x = Recheck.Functions.paired y → x = y) ∧ (∀ (x : Recheck.Functions.Place), Recheck.Functions.paired x ≠ Recheck.Functions.Place.a 0) ∧ (∀ (y : Recheck.Functions.Place), y ≠ Recheck.Functions.Place.a 0 → ∃ (x : Recheck.Functions.Place), Recheck.Functions.paired x = y) ∧ ∀ (x : Recheck.Functions.Place), Recheck.Functions.paired x ≠ x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (x y : Recheck.Functions.Place), @Eq Recheck.Functions.Place (Recheck.Functions.paired x) (Recheck.Functions.paired y) → @Eq Recheck.Functions.Place x y) (And (∀ (x : Recheck.Functions.Place), @Ne Recheck.Functions.Place (Recheck.Functions.paired x) (Recheck.Functions.Place.a 0)) (And (∀ (y : Recheck.Functions.Place), @Ne Recheck.Functions.Place y (Recheck.Functions.Place.a 0) → @Exists Recheck.Functions.Place fun (x : Recheck.Functions.Place) => @Eq Recheck.Functions.Place (Recheck.Functions.paired x) y) (∀ (x : Recheck.Functions.Place), @Ne Recheck.Functions.Place (Recheck.Functions.paired x) x)))
~~~

</details>

## S32

`Recheck.Functions.skipPair`　[Lean 声明与证明](../checks/Functions.lean#L350) · [原条 2684](../entries/09-Russell.md#2684)

每一对可以由一个包含起点的可用遗传性质排除。

**范围**　不同的成对位置可以用不同的性质。没有一条性质必须将它们全排掉。

~~~text
∀ (k : Nat), Recheck.Functions.Available (Recheck.Functions.exceptPair k) ∧ Recheck.Functions.exceptPair k (Recheck.Functions.Place.a 0) ∧ ∀ (y : Recheck.Functions.Place), Recheck.Functions.exceptPair k y → Recheck.Functions.exceptPair k (Recheck.Functions.paired y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (k : Nat), And (Recheck.Functions.Available (Recheck.Functions.exceptPair k)) (And (Recheck.Functions.exceptPair k (Recheck.Functions.Place.a 0)) (∀ (y : Recheck.Functions.Place), Recheck.Functions.exceptPair k y → Recheck.Functions.exceptPair k (Recheck.Functions.paired y)))
~~~

</details>

## S33

`Recheck.Functions.enough`　[Lean 声明与证明](../checks/Functions.lean#L359) · [原条 2684](../entries/09-Russell.md#2684)

任取位置 x。以 a(0) 为起点、paired 为后继，x 通过性质库 see 的受限检验当且仅当 x 是真正的后裔，而 x 是这一后裔当且仅当它位于第一列。

**范围**　第一列本身仍无代表。把能表示全部性质、能表示这个后裔类、能得到恰当检验结果三个要求分别检查。

~~~text
∀ (x : Recheck.Functions.Place), (Recheck.Functions.Restricted Recheck.Functions.see (Recheck.Functions.Place.a 0) Recheck.Functions.paired x ↔ PhilosophyLean.Russell.Book.Posterity (Recheck.Functions.Place.a 0) Recheck.Functions.paired x) ∧ (PhilosophyLean.Russell.Book.Posterity (Recheck.Functions.Place.a 0) Recheck.Functions.paired x ↔ Recheck.Functions.First x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.Functions.Place), And (Iff (@Recheck.Functions.Restricted Recheck.Functions.Place Recheck.Functions.Test Recheck.Functions.see (Recheck.Functions.Place.a 0) Recheck.Functions.paired x) (@PhilosophyLean.Russell.Book.Posterity Recheck.Functions.Place (Recheck.Functions.Place.a 0) Recheck.Functions.paired x)) (Iff (@PhilosophyLean.Russell.Book.Posterity Recheck.Functions.Place (Recheck.Functions.Place.a 0) Recheck.Functions.paired x) (Recheck.Functions.First x))
~~~

</details>

## S34

`Recheck.Functions.parameter`　[Lean 声明与证明](../checks/Functions.lean#L389) · [原条 2667](../entries/09-Russell.md#2667)

全称实例化与从实例推出存在，各自写成带自由参数的函数时，空域上也成立。

**范围**　对照原理 10·1 和 10·24。这里把任取 y 明写成一个输入。还没有提供一个 y。

~~~text
∀ {A : Type u_1} (P : A → Prop), (∀ (y : A), (∀ (x : A), P x) → P y) ∧ ∀ (y : A), P y → ∃ (x : A), P x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : A → Prop), And (∀ (y : A), (∀ (x : A), P x) → P y) (∀ (y : A), P y → @Exists A fun (x : A) => P x)
~~~

</details>

## S35

`Recheck.Functions.through`　[Lean 声明与证明](../checks/Functions.lean#L394) · [原条 2667](../entries/09-Russell.md#2667)

任取一个实参，将上两步接起来，可把每一个全称真送到至少一次真。

**范围**　第 149 页 10·25。若要取消对象前提，须另论是否允许没有取值。

~~~text
∀ {A : Type u_1}, A → Recheck.Functions.Passage A
~~~

## S36

`Recheck.Functions.needsOne`　[Lean 声明与证明](../checks/Functions.lean#L398) · [原条 2667](../entries/09-Russell.md#2667)

对所有谓词都准从全称推出存在，等价于该类型非空。

**范围**　用真常项就读出必要条件。没有把非空放入量词定义。

~~~text
∀ {A : Type u_1}, Recheck.Functions.Passage A ↔ Nonempty A
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Iff (Recheck.Functions.Passage A) (Nonempty A)
~~~

</details>

## S37

`Recheck.Functions.incompatibleUniversals`　[Lean 声明与证明](../checks/Functions.lean#L403) · [原条 2667](../entries/09-Russell.md#2667)

如果有全称到存在的过渡，处处为假就排掉处处为真。

**范围**　原理 10·251。拿到一个实例才会有矛盾。

~~~text
∀ {A : Type u_1}, Recheck.Functions.Passage A → Recheck.Functions.NotBoth A
~~~

## S38

`Recheck.Functions.notOwnComplement`　[Lean 声明与证明](../checks/Functions.lean#L409) · [原条 2667](../entries/09-Russell.md#2667)

由两个全称不能并存得到任一类与补类不同。

**范围**　原理 22·351。把不可能逐点成立的条件当作待检验的谓词。

~~~text
∀ {A : Type u_1}, Recheck.Functions.NotBoth A → Recheck.Functions.Diff A
~~~

## S39

`Recheck.Functions.distinctTop`　[Lean 声明与证明](../checks/Functions.lean#L417) · [原条 2667](../entries/09-Russell.md#2667)

若域 A 上任一谓词都不与其否定处处等值，则空类和全类在 A 上不处处等值。

**范围**　原理 24·1。从补类那条取全类为例。空个体域上不能省去前提。

~~~text
∀ {A : Type u_1}, Recheck.Functions.Diff A → ¬(A → (False ↔ True))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Functions.Diff A → Not (A → Iff False True)
~~~

</details>

## S40

`Recheck.Functions.emptyIff`　[Lean 声明与证明](../checks/Functions.lean#L422) · [原条 2667](../entries/09-Russell.md#2667)

没有成员与外延恰好是空类等价。

**范围**　原理 24·51。无需先断言类型中有个体。

~~~text
∀ {A : Type u_1} (P : A → Prop), (¬∃ (x : A), P x) ↔ ∀ (x : A), P x ↔ False
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (P : A → Prop), Iff (Not (@Exists A fun (x : A) => P x)) (∀ (x : A), Iff (P x) False)
~~~

</details>

## S41

`Recheck.Functions.universalHasMember`　[Lean 声明与证明](../checks/Functions.lean#L426) · [原条 2667](../entries/09-Russell.md#2667)

若域 A 上任一谓词从全称成立都能推出存在实例，且「A 至少有一项」满足排中律，则 A 至少有一项。

**范围**　原理 24·52 回指的较长路线。末步明列对这个存在句作双重否定消去的条件。

~~~text
∀ {A : Type u_1}, Recheck.Functions.Passage A → ((∃ (x : A), True) ∨ ¬∃ (x : A), True) → ∃ (x : A), True
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, Recheck.Functions.Passage A → Or (@Exists A fun (x : A) => True) (Not (@Exists A fun (x : A) => True)) → @Exists A fun (x : A) => True
~~~

</details>

## S42

`Recheck.Functions.noArgument`　[Lean 声明与证明](../checks/Functions.lean#L432) · [原条 2667](../entries/09-Russell.md#2667)

在空域上，任一谓词都容许对给定的 y 从全称得到该例，也可从该例推出存在。「全称蕴含存在」「全都不满足就不可能全都满足」「谓词和它的否定不可能处处等价」这三条通则却都不成立。

**范围**　对原理第 239 页实变项的解释作对照。参数位置量化后，与有名称可填的情形不同。

~~~text
(∀ (P : Empty → Prop), (∀ (y : Empty), (∀ (x : Empty), P x) → P y) ∧ ∀ (y : Empty), P y → ∃ (x : Empty), P x) ∧ ¬Recheck.Functions.Passage Empty ∧ ¬Recheck.Functions.NotBoth Empty ∧ ¬Recheck.Functions.Diff Empty
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (P : Empty → Prop), And (∀ (y : Empty), (∀ (x : Empty), P x) → P y) (∀ (y : Empty), P y → @Exists Empty fun (x : Empty) => P x)) (And (Not (Recheck.Functions.Passage Empty)) (And (Not (Recheck.Functions.NotBoth Empty)) (Not (Recheck.Functions.Diff Empty))))
~~~

</details>

## S43

`Recheck.Functions.oneObject`　[Lean 声明与证明](../checks/Functions.lean#L440) · [原条 2667](../entries/09-Russell.md#2667)

个体只有一个时，过渡成立，能找到两个外延不同的类。

**范围**　卷一第 220 页。上层的两个取值可以共用同一个个体域。再多的个体不能单凭这条过渡取出。

~~~text
Recheck.Functions.Passage Unit ∧ (∀ (a b : Unit), a = b) ∧ ∃ (P : Unit → Prop), ∃ (Q : Unit → Prop), ¬∀ (x : Unit), P x ↔ Q x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.Functions.Passage Unit) (And (∀ (a b : Unit), @Eq Unit a b) (@Exists (Unit → Prop) fun (P : Unit → Prop) => @Exists (Unit → Prop) fun (Q : Unit → Prop) => Not (∀ (x : Unit), Iff (P x) (Q x))))
~~~

</details>

## S44

`Recheck.Functions.manyObjects`　[Lean 声明与证明](../checks/Functions.lean#L446) · [原条 2667](../entries/09-Russell.md#2667)

过渡也容许至少两个不同的个体。

**范围**　特意换成布尔域，检验 24·52 不能读成恰好一个。

~~~text
Recheck.Functions.Passage Bool ∧ ∃ (a : Bool), ∃ (b : Bool), a ≠ b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.Functions.Passage Bool) (@Exists Bool fun (a : Bool) => @Exists Bool fun (b : Bool) => @Ne Bool a b)
~~~

</details>

## S45

`Recheck.Functions.onePredicate`　[Lean 声明与证明](../checks/Functions.lean#L450) · [原条 2685](../entries/09-Russell.md#2685)

空域的谓词仍有且只有一个外延。

**范围**　第 204 页。把谓词视作函数，按外延认同。「没有个体」不等于一个性质变量的值也没有。

~~~text
∃ (f : Empty → Prop), ∀ (g : Empty → Prop), g = f
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Empty → Prop) fun (f : Empty → Prop) => ∀ (g : Empty → Prop), @Eq (Empty → Prop) g f
~~~

</details>

## S46

`Recheck.Functions.printedThree`　[Lean 声明与证明](../checks/Functions.lean#L465) · [原条 2714](../entries/09-Russell.md#2714)

α 有成员在 β 外，α 包含在 β 加 y 里面，α 仍可能不等于 β 加 y。

**范围**　二版 654 页 89·16 证明第 (3) 行。两种颜色各取一个，令 y 是红色。这里的包含容许相等。

~~~text
∃ (p : Bool → Prop), ∃ (q : Bool → Prop), ∃ (y : Bool), Recheck.Functions.misses p q ∧ Recheck.Functions.part p (Recheck.Functions.addOne q y) ∧ p ≠ Recheck.Functions.addOne q y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (p : Bool → Prop) => @Exists (Bool → Prop) fun (q : Bool → Prop) => @Exists Bool fun (y : Bool) => And (@Recheck.Functions.misses Bool p q) (And (@Recheck.Functions.part Bool p (@Recheck.Functions.addOne Bool q y)) (@Ne (Bool → Prop) p (@Recheck.Functions.addOne Bool q y)))
~~~

</details>

## S47

`Recheck.Functions.conditionThree`　[Lean 声明与证明](../checks/Functions.lean#L475) · [原条 2714](../entries/09-Russell.md#2714)

若 α 有成员不属 β，且 α 包含在 β 添入 y 所得的类中，则 y 属于 α，并且 α 等于 β 添入 y 所得的类当且仅当 β 包含于 α。

**范围**　加上这个条件能补这一步。若只想说 y 在 α 中，则无须加。

~~~text
∀ {A : Type u_1} {p q : A → Prop} {y : A}, Recheck.Functions.misses p q → Recheck.Functions.part p (Recheck.Functions.addOne q y) → p y ∧ (p = Recheck.Functions.addOne q y ↔ Recheck.Functions.part q p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {p q : A → Prop} {y : A}, @Recheck.Functions.misses A p q → @Recheck.Functions.part A p (@Recheck.Functions.addOne A q y) → And (p y) (Iff (@Eq (A → Prop) p (@Recheck.Functions.addOne A q y)) (@Recheck.Functions.part A q p))
~~~

</details>

## S48

`Recheck.Functions.growsAvailable`　[Lean 声明与证明](../checks/Functions.lean#L490) · [原条 2714](../entries/09-Russell.md#2714)

远处取同一真值的性质组成的那一族含空类，任一成员添一点后还在族中。

**范围**　第 653 页给出这两项要求。这里把上一节用过的性质拿来作类。

~~~text
Recheck.Functions.grows Recheck.Functions.Available
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Functions.grows Recheck.Functions.Place Recheck.Functions.Available
~~~

</details>

## S49

`Recheck.Functions.printedFour`　[Lean 声明与证明](../checks/Functions.lean#L494) · [原条 2714](../entries/09-Russell.md#2714)

远处取同一真值的类组成的族含空类，容许逐点添加。族中不收第一列 α，收去掉第一列起点后的全域 β。α 有成员在 β 外。把这一点添回 β，所得的类仍在族中，含尽 α 且不等于 α。

**范围**　二版 654 页第 (4) 行的遗传步骤。这里 μ 取 Available，α 是第一列，β 是只缺首项的全体。没有声称可在分支类型论的指定阶写出这个 μ。

~~~text
Recheck.Functions.grows Recheck.Functions.Available ∧ ¬Recheck.Functions.Available Recheck.Functions.First ∧ Recheck.Functions.Available Recheck.Functions.exceptStart ∧ Recheck.Functions.misses Recheck.Functions.First Recheck.Functions.exceptStart ∧ Recheck.Functions.Available (Recheck.Functions.addOne Recheck.Functions.exceptStart (Recheck.Functions.Place.a 0)) ∧ Recheck.Functions.First ≠ Recheck.Functions.addOne Recheck.Functions.exceptStart (Recheck.Functions.Place.a 0) ∧ ¬Recheck.Functions.misses Recheck.Functions.First (Recheck.Functions.addOne Recheck.Functions.exceptStart (Recheck.Functions.Place.a 0))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Functions.grows Recheck.Functions.Place Recheck.Functions.Available) (And (Not (Recheck.Functions.Available Recheck.Functions.First)) (And (Recheck.Functions.Available Recheck.Functions.exceptStart) (And (@Recheck.Functions.misses Recheck.Functions.Place Recheck.Functions.First Recheck.Functions.exceptStart) (And (Recheck.Functions.Available (@Recheck.Functions.addOne Recheck.Functions.Place Recheck.Functions.exceptStart (Recheck.Functions.Place.a 0))) (And (@Ne (Recheck.Functions.Place → Prop) Recheck.Functions.First (@Recheck.Functions.addOne Recheck.Functions.Place Recheck.Functions.exceptStart (Recheck.Functions.Place.a 0))) (Not (@Recheck.Functions.misses Recheck.Functions.Place Recheck.Functions.First (@Recheck.Functions.addOne Recheck.Functions.Place Recheck.Functions.exceptStart (Recheck.Functions.Place.a 0)))))))))
~~~

</details>

## S50

`Recheck.Functions.cutGrows`　[Lean 声明与证明](../checks/Functions.lean#L521) · [原条 2714](../entries/09-Russell.md#2714)

若对每一项都有它属于 α 或不属于 α，且 K 收空类、对添加一点封闭，则由「与 α 的交属于 K」选出的类族也有这两项性质。

**范围**　每一点先分它在不在 α 中。只用 α 在逐点的可判性。

~~~text
∀ {A : Type u_1} (p : A → Prop), (∀ (x : A), p x ∨ ¬p x) → ∀ (K : (A → Prop) → Prop), Recheck.Functions.grows K → Recheck.Functions.grows (Recheck.Functions.testOn K p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} (p : A → Prop), (∀ (x : A), Or (p x) (Not (p x))) → ∀ (K : (A → Prop) → Prop), @Recheck.Functions.grows A K → @Recheck.Functions.grows A (@Recheck.Functions.testOn A K p)
~~~

</details>

## S51

`Recheck.Functions.subsetTest`　[Lean 声明与证明](../checks/Functions.lean#L550) · [原条 2714](../entries/09-Russell.md#2714)

若 p 是 q 的子类，每一项都属于 p 或不属于 p，性质库中每个含空类且对添加一点封闭的检验 K 换成「与 p 的交属于 K」后仍在库内，且 q 对该库归纳，那么 p 对该库也归纳。

**范围**　二版 654 页 89·17 的一种条件证明。只须确保原来就准用且容许添加的 K，可以同 α 取交来检验。未消除阶的限制。

~~~text
∀ {A : Type u_1} {bank : ((A → Prop) → Prop) → Prop} {p q : A → Prop}, Recheck.Functions.part p q → (∀ (x : A), p x ∨ ¬p x) → (∀ (K : (A → Prop) → Prop), bank K → Recheck.Functions.grows K → bank (Recheck.Functions.testOn K p)) → Recheck.Functions.inductiveIn bank q → Recheck.Functions.inductiveIn bank p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {bank : ((A → Prop) → Prop) → Prop} {p q : A → Prop}, @Recheck.Functions.part A p q → (∀ (x : A), Or (p x) (Not (p x))) → (∀ (K : (A → Prop) → Prop), bank K → @Recheck.Functions.grows A K → bank (@Recheck.Functions.testOn A K p)) → @Recheck.Functions.inductiveIn A bank q → @Recheck.Functions.inductiveIn A bank p
~~~

</details>

## S52

`Recheck.Functions.fullTest`　[Lean 声明与证明](../checks/Functions.lean#L561) · [原条 2714](../entries/09-Russell.md#2714)

假定排中律，并允许使用所有检验。若 p 非归纳而 q 归纳，便至少有一项属于 p 而不属于 q。

**范围**　二版 654 页 89·16 的全域外延读法。用排中律找出不在 γ 中的见证。

~~~text
∀ {A : Type u_1}, (∀ (b : Prop), b ∨ ¬b) → ∀ {p q : A → Prop}, ¬Recheck.Functions.inductiveIn (fun (x : (A → Prop) → Prop) => True) p → Recheck.Functions.inductiveIn (fun (x : (A → Prop) → Prop) => True) q → Recheck.Functions.misses p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1}, (∀ (b : Prop), Or b (Not b)) → ∀ {p q : A → Prop}, Not (@Recheck.Functions.inductiveIn A (fun (x : (A → Prop) → Prop) => True) p) → @Recheck.Functions.inductiveIn A (fun (x : (A → Prop) → Prop) => True) q → @Recheck.Functions.misses A p q
~~~

</details>

## S53

`Recheck.Functions.represented`　[Lean 声明与证明](../checks/Functions.lean#L570) · [原条 2714](../entries/09-Russell.md#2714)

若可表示的子类包括空类并对添加一点封闭，且「可表示」属于所选的性质库，那么按该库检验为归纳的任一类 p 都可由某个 d 表示。

**范围**　设低层类含空类而且对添一项封闭，高层能检验「有低层代表」。那么通过高层归纳的类都有低层代表。

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop} {bank : ((A → Prop) → Prop) → Prop} {p : A → Prop}, (Recheck.Functions.grows fun (q : A → Prop) => ∃ (d : D), PhilosophyLean.Russell.Book.Presents sat q d) → (bank fun (q : A → Prop) => ∃ (d : D), PhilosophyLean.Russell.Book.Presents sat q d) → Recheck.Functions.inductiveIn bank p → ∃ (d : D), PhilosophyLean.Russell.Book.Presents sat p d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type u_1} {D : Type u_2} {sat : D → A → Prop} {bank : ((A → Prop) → Prop) → Prop} {p : A → Prop}, (@Recheck.Functions.grows A fun (q : A → Prop) => @Exists D fun (d : D) => @PhilosophyLean.Russell.Book.Presents A D sat q d) → (bank fun (q : A → Prop) => @Exists D fun (d : D) => @PhilosophyLean.Russell.Book.Presents A D sat q d) → @Recheck.Functions.inductiveIn A bank p → @Exists D fun (d : D) => @PhilosophyLean.Russell.Book.Presents A D sat p d
~~~

</details>

## S54

`Recheck.Functions.lookHere`　[Lean 声明与证明](../checks/Functions.lean#L583) · [原条 2714](../entries/09-Russell.md#2714)

任一位置是否入类，都是可用的检验。

**范围**　把这个位置列入名单就够。名单不要求互异。

~~~text
∀ (x : Recheck.Functions.Place), Recheck.Functions.Visible fun (p : Recheck.Functions.Place → Prop) => p x
~~~

## S55

`Recheck.Functions.visibleAvailable`　[Lean 声明与证明](../checks/Functions.lean#L587) · [原条 2714](../entries/09-Russell.md#2714)

有无低层代表也是可用的检验。

**范围**　这里只需在有代表的两个类上答案相同，故取空名单。低层正是远处取同一真值的类。

~~~text
Recheck.Functions.Visible Recheck.Functions.Available
~~~

## S56

`Recheck.Functions.logic`　[Lean 声明与证明](../checks/Functions.lean#L591) · [原条 2714](../entries/09-Russell.md#2714)

对这批检验作任意二元真值运算仍可用。

**范围**　同时给出两份有限名单。

~~~text
∀ {K H : (Recheck.Functions.Place → Prop) → Prop}, Recheck.Functions.Visible K → Recheck.Functions.Visible H → ∀ (op : Prop → Prop → Prop), Recheck.Functions.Visible fun (p : Recheck.Functions.Place → Prop) => op (K p) (H p)
~~~

## S57

`Recheck.Functions.afterAdd`　[Lean 声明与证明](../checks/Functions.lean#L603) · [原条 2714](../entries/09-Russell.md#2714)

若在可用的类中，检验 K 的结果由某张有限位置名单上的取值决定，则对任意固定位置 x，「给类添上 x 再作 K 检验」的结果也由某张有限位置名单上的取值决定。

**范围**　所加的位置任给，与是否在名单中无关。

~~~text
∀ {K : (Recheck.Functions.Place → Prop) → Prop}, Recheck.Functions.Visible K → ∀ (x : Recheck.Functions.Place), Recheck.Functions.Visible fun (p : Recheck.Functions.Place → Prop) => K (Recheck.Functions.addOne p x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {K : (Recheck.Functions.Place → Prop) → Prop}, Recheck.Functions.Visible K → ∀ (x : Recheck.Functions.Place), Recheck.Functions.Visible fun (p : Recheck.Functions.Place → Prop) => K (@Recheck.Functions.addOne Recheck.Functions.Place p x)
~~~

</details>

## S58

`Recheck.Functions.visibleCut`　[Lean 声明与证明](../checks/Functions.lean#L613) · [原条 2714](../entries/09-Russell.md#2714)

限制到任何有低层代表的 α，所得的新检验仍在范围中。

**范围**　正是用这条性质调用 subsetTest。它未必容许任意的 α。

~~~text
∀ {K : (Recheck.Functions.Place → Prop) → Prop}, Recheck.Functions.Visible K → ∀ {p : Recheck.Functions.Place → Prop}, Recheck.Functions.Available p → Recheck.Functions.Visible (Recheck.Functions.testOn K p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {K : (Recheck.Functions.Place → Prop) → Prop}, Recheck.Functions.Visible K → ∀ {p : Recheck.Functions.Place → Prop}, Recheck.Functions.Available p → Recheck.Functions.Visible (@Recheck.Functions.testOn Recheck.Functions.Place K p)
~~~

</details>

## S59

`Recheck.Functions.passAll`　[Lean 声明与证明](../checks/Functions.lean#L622) · [原条 2714](../entries/09-Russell.md#2714)

任意可用检验若收空类且容许逐项添加，就得收下全体位置。

**范围**　同它观察的那张有限名单上的项全都添完，所见已同全体相同。没有用归纳数遍历全体位置。

~~~text
Recheck.Functions.inductiveIn Recheck.Functions.Visible Recheck.Functions.allPlaces
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.Functions.inductiveIn Recheck.Functions.Place Recheck.Functions.Visible Recheck.Functions.allPlaces
~~~

</details>

## S60

`Recheck.Functions.firstFails`　[Lean 声明与证明](../checks/Functions.lean#L640) · [原条 2714](../entries/09-Russell.md#2714)

全体通过而子类第一列不通过。把「有低层代表」改问到第一列的交上，新检验已超出范围。

**范围**　二版 654 页。反例只针对这里指定的有限观察范围，不能代替对书中三阶类全体的分析。

~~~text
Recheck.Functions.inductiveIn Recheck.Functions.Visible Recheck.Functions.allPlaces ∧ Recheck.Functions.part Recheck.Functions.First Recheck.Functions.allPlaces ∧ ¬Recheck.Functions.inductiveIn Recheck.Functions.Visible Recheck.Functions.First ∧ ¬Recheck.Functions.Visible (Recheck.Functions.testOn Recheck.Functions.Available Recheck.Functions.First)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.Functions.inductiveIn Recheck.Functions.Place Recheck.Functions.Visible Recheck.Functions.allPlaces) (And (@Recheck.Functions.part Recheck.Functions.Place Recheck.Functions.First Recheck.Functions.allPlaces) (And (Not (@Recheck.Functions.inductiveIn Recheck.Functions.Place Recheck.Functions.Visible Recheck.Functions.First)) (Not (Recheck.Functions.Visible (@Recheck.Functions.testOn Recheck.Functions.Place Recheck.Functions.Available Recheck.Functions.First)))))
~~~

</details>

## S61

`Recheck.Functions.exactRange`　[Lean 声明与证明](../checks/Functions.lean#L656) · [原条 2714](../entries/09-Russell.md#2714)

对逐点可判的 α，通过这批归纳检验恰好等于 α 有低层代表，也恰好等于允许把所有检验限制到它上面。

**范围**　「允许」是说限制后仍可用。取全体位置作 γ，故不指定有限大小的上界。

~~~text
∀ (p : Recheck.Functions.Place → Prop), (∀ (x : Recheck.Functions.Place), p x ∨ ¬p x) → (Recheck.Functions.inductiveIn Recheck.Functions.Visible p ↔ Recheck.Functions.Available p) ∧ (Recheck.Functions.Available p ↔ ∀ (K : (Recheck.Functions.Place → Prop) → Prop), Recheck.Functions.Visible K → Recheck.Functions.Visible (Recheck.Functions.testOn K p))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Recheck.Functions.Place → Prop), (∀ (x : Recheck.Functions.Place), Or (p x) (Not (p x))) → And (Iff (@Recheck.Functions.inductiveIn Recheck.Functions.Place Recheck.Functions.Visible p) (Recheck.Functions.Available p)) (Iff (Recheck.Functions.Available p) (∀ (K : (Recheck.Functions.Place → Prop) → Prop), Recheck.Functions.Visible K → Recheck.Functions.Visible (@Recheck.Functions.testOn Recheck.Functions.Place K p)))
~~~

</details>

## S62

`Recheck.Functions.relay`　[Lean 声明与证明](../checks/Functions.lean#L668) · [原条 2714](../entries/09-Russell.md#2714)

同一层检验下，从 a 到 b 再从 b 到 c，可以直接传给 c。

**范围**　二版 650 页 90·17 的处理。R 可有分支。这里仅看遗传条件，按导言暂省起点在关系域中的条件。

~~~text
∀ {A : Type u_1} (family : (A → Prop) → Prop) (R : A → A → Prop) (a b c : A), let reaches := fun (x y : A) => ∀ (P : A → Prop), family P → (∀ (i j : A), R i j → P i → P j) → P x → P y; reaches a b → reaches b c → reaches a c
~~~

## S63

`Recheck.Functions.combined`　[Lean 声明与证明](../checks/Functions.lean#L676) · [原条 2714](../entries/09-Russell.md#2714)

一个并可以对后继封闭，每一个组成部分却都不封闭。

**范围**　二版新导言第 xliv 页。0 和 1 对调时，取两个单元类为例。

~~~text
let holds := fun (P : Bool → Prop) => ∀ (i : Bool), P i → P !i; (¬holds fun (i : Bool) => i = false) ∧ (¬holds fun (i : Bool) => i = true) ∧ holds fun (i : Bool) => i = false ∨ i = true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let holds := fun (P : Bool → Prop) => ∀ (i : Bool), P i → P (not i); And (Not (holds fun (i : Bool) => @Eq Bool i false)) (And (Not (holds fun (i : Bool) => @Eq Bool i true)) (holds fun (i : Bool) => Or (@Eq Bool i false) (@Eq Bool i true)))
~~~

</details>
