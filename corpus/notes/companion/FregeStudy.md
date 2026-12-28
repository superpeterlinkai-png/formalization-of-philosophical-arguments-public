# 弗雷格　概念的外延、证明的转写与反射构图　·　FregeStudy

[校记与原典位置](../FregeStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/FregeStudy.lean)

## S1

`Recheck.FregeStudy.twoNegationStrokes`　[Lean 声明与证明](../checks/FregeStudy.lean#L19)

只看概念 P、Q，各自的外延记作 a、b。印式右边说，对每个 x，若「x 不等于 b 就有 x 等于 a」为假，则 P(x) 与 Q(x) 同值。它等价于在 a、b 以外处处同值。

**范围**　第 262 页 V′。取值相同在这里读为落入条件等价。把否定条件句化简用经典逻辑。

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), Recheck.FregeStudy.printed P Q a b ↔ Recheck.FregeStudy.displayed P Q a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), Iff (@Recheck.FregeStudy.printed X P Q a b) (@Recheck.FregeStudy.displayed X P Q a b)
~~~

</details>

## S2

`Recheck.FregeStudy.exceptionClauses`　[Lean 声明与证明](../checks/FregeStudy.lean#L29)

按文字的两个从句逐向检查，恰好等于印式右边的条件，再加上 a 与 b 相异时由 P(b) 得 Q(b)、由 Q(a) 得 P(a)。

**范围**　若 a＝b，余下两项的前件都不成立。若用这些条件判定外延相同，比较条件时须保留两种可能。

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), Recheck.FregeStudy.wording P Q a b ↔ Recheck.FregeStudy.printed P Q a b ∧ (b ≠ a → P b → Q b) ∧ (a ≠ b → Q a → P a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), Iff (@Recheck.FregeStudy.wording X P Q a b) (And (@Recheck.FregeStudy.printed X P Q a b) (And (@Ne X b a → P b → Q b) (@Ne X a b → Q a → P a)))
~~~

</details>

## S3

`Recheck.FregeStudy.singletonClash`　[Lean 声明与证明](../checks/FregeStudy.lean#L51)

a、b 不同，P 只收 a，Q 只收 b。文字检验与印式检验都通过。声称前一种通过就有 a=b、或后一种通过就有 a=b，这两个条件句都不成立。

**范围**　用外延各为所收唯一对象的两项约定检验卷二后记。相异这一条件在此已给出。

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), a ≠ b → (∀ (x : X), P x ↔ x = a) → (∀ (x : X), Q x ↔ x = b) → Recheck.FregeStudy.wording P Q a b ∧ Recheck.FregeStudy.displayed P Q a b ∧ ¬(Recheck.FregeStudy.wording P Q a b → a = b) ∧ ¬(Recheck.FregeStudy.displayed P Q a b → a = b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), @Ne X a b → (∀ (x : X), Iff (P x) (@Eq X x a)) → (∀ (x : X), Iff (Q x) (@Eq X x b)) → And (@Recheck.FregeStudy.wording X P Q a b) (And (@Recheck.FregeStudy.displayed X P Q a b) (And (Not (@Recheck.FregeStudy.wording X P Q a b → @Eq X a b)) (Not (@Recheck.FregeStudy.displayed X P Q a b → @Eq X a b))))
~~~

</details>

## S4

`Recheck.FregeStudy.retainedDirections`　[Lean 声明与证明](../checks/FregeStudy.lean#L63)

对以 a 和 b 为唯一成员的两个概念，若每处同值就有 a=b。反过来 a=b 足以保证在 a 以外处处同值，也足以保证在 b 以外处处同值。

**范围**　只查这类单件概念上的三个方向。没有为其他概念指定外延。

~~~text
∀ {X : Type} (a b : X), ((∀ (x : X), x = a ↔ x = b) → a = b) ∧ (a = b → ∀ (x : X), x ≠ a → (x = a ↔ x = b)) ∧ (a = b → ∀ (x : X), x ≠ b → (x = a ↔ x = b))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (a b : X), And ((∀ (x : X), Iff (@Eq X x a) (@Eq X x b)) → @Eq X a b) (And (@Eq X a b → ∀ (x : X), @Ne X x a → Iff (@Eq X x a) (@Eq X x b)) (@Eq X a b → ∀ (x : X), @Ne X x b → Iff (@Eq X x a) (@Eq X x b)))
~~~

</details>

## S5

`Recheck.FregeStudy.fixedFirst`　[Lean 声明与证明](../checks/FregeStudy.lean#L100)

v 在轴 l 上，沿轴 m 把 v 映到 w，且 v、w 同在直线 k 上，则 l、m 通过 F.6 的平行检验。

**范围**　在轴上即经该轴反射仍为自身。允许辅助点重复时，可用 v、v、w 三个位置。

~~~text
∀ {X L : Type} (M : L → X → X → Prop) (l m k : L) (v w : X), Recheck.FregeStudy.onLine M v l → M m v w → Recheck.FregeStudy.onLine M v k → Recheck.FregeStudy.onLine M w k → Recheck.FregeStudy.parallel M l m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X L : Type} (M : L → X → X → Prop) (l m k : L) (v w : X), @Recheck.FregeStudy.onLine X L M v l → M m v w → @Recheck.FregeStudy.onLine X L M v k → @Recheck.FregeStudy.onLine X L M w k → @Recheck.FregeStudy.parallel X L M l m
~~~

</details>

## S6

`Recheck.FregeStudy.anyAxes`　[Lean 声明与证明](../checks/FregeStudy.lean#L106)

若每条轴上有点、每一点都有关于每条轴的像、每对点共处某条直线，则每两条轴都通过这里的 F.6 检验。

**范围**　先在第一条轴上取不动点，重复它作相邻两点，再按第二条轴取像。共线条件随即满足。

~~~text
∀ {X L : Type} (M : L → X → X → Prop), (∀ (l : L), ∃ (v : X), Recheck.FregeStudy.onLine M v l) → (∀ (m : L) (v : X), ∃ (w : X), M m v w) → (∀ (v w : X), ∃ (k : L), Recheck.FregeStudy.onLine M v k ∧ Recheck.FregeStudy.onLine M w k) → ∀ (l m : L), Recheck.FregeStudy.parallel M l m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X L : Type} (M : L → X → X → Prop), (∀ (l : L), @Exists X fun (v : X) => @Recheck.FregeStudy.onLine X L M v l) → (∀ (m : L) (v : X), @Exists X fun (w : X) => M m v w) → (∀ (v w : X), @Exists L fun (k : L) => And (@Recheck.FregeStudy.onLine X L M v k) (@Recheck.FregeStudy.onLine X L M w k)) → ∀ (l m : L), @Recheck.FregeStudy.parallel X L M l m
~~~

</details>

## S7

`Recheck.FregeStudy.commonNormal`　[Lean 声明与证明](../checks/FregeStudy.lean#L117)

设反射把一点移到不同的像时，反射轴垂直于每条通过这两点的线。若沿 l 将 u 映到 v，沿 m 将 v 映到 w，u、v 和 v、w 各不相同且三点共线，则 l、m 有一条共同的垂线。

**范围**　两次都必须实际移动，才能把已给的垂直条件在同一条线上用两次。u 与 w 可以重合。

~~~text
∀ {X L : Type} (M : L → X → X → Prop) (perp : L → L → Prop), (∀ (l k : L) (u v : X), M l u v → u ≠ v → Recheck.FregeStudy.onLine M u k → Recheck.FregeStudy.onLine M v k → perp l k) → ∀ (l m : L) (u v w : X), M l u v → M m v w → u ≠ v → v ≠ w → Recheck.FregeStudy.collinear M u v w → ∃ (k : L), perp l k ∧ perp m k
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X L : Type} (M : L → X → X → Prop) (perp : L → L → Prop), (∀ (l k : L) (u v : X), M l u v → @Ne X u v → @Recheck.FregeStudy.onLine X L M u k → @Recheck.FregeStudy.onLine X L M v k → perp l k) → ∀ (l m : L) (u v w : X), M l u v → M m v w → @Ne X u v → @Ne X v w → @Recheck.FregeStudy.collinear X L M u v w → @Exists L fun (k : L) => And (perp l k) (perp m k)
~~~

</details>

## S8

`Recheck.FregeStudy.parallelIntercepts`　[Lean 声明与证明](../checks/FregeStudy.lean#L172)

按所列有向线段的坐标及反射规律，令两相交线的交点为 O，l 交两线于 A、B，m 交两线于 C、D。F.6 的两次反射若都使点移动，则 OA·OD＝OB·OC。

**范围**　每一段都以复坐标表示。两次以不同的相邻点为证，才可各消去一个非零量，得 l、m 的反射系数相同。再由 A 是第一线与 l 的交点，得两者系数之差不为零。

~~~text
∀ {X L : Type} (M : L → X → X → Prop) {K : Type} (T : Recheck.FregeStudy.Coordinates M K) {i j l m : L} {o a b c d : X}, Recheck.FregeStudy.intersection M a i l → Recheck.FregeStudy.intersection M c i m → Recheck.FregeStudy.intersection M b j l → Recheck.FregeStudy.intersection M d j m → Recheck.FregeStudy.moved M l m → Recheck.FregeStudy.intersection M o i j → T.mul (T.z o a) (T.z o d) = T.mul (T.z o b) (T.z o c)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X L : Type} (M : L → X → X → Prop) {K : Type} (T : @Recheck.FregeStudy.Coordinates X L M K) {i j l m : L} {o a b c d : X}, @Recheck.FregeStudy.intersection X L M a i l → @Recheck.FregeStudy.intersection X L M c i m → @Recheck.FregeStudy.intersection X L M b j l → @Recheck.FregeStudy.intersection X L M d j m → @Recheck.FregeStudy.moved X L M l m → @Recheck.FregeStudy.intersection X L M o i j → @Eq K (@Recheck.FregeStudy.Coordinates.mul X L M K T (@Recheck.FregeStudy.Coordinates.z X L M K T o a) (@Recheck.FregeStudy.Coordinates.z X L M K T o d)) (@Recheck.FregeStudy.Coordinates.mul X L M K T (@Recheck.FregeStudy.Coordinates.z X L M K T o b) (@Recheck.FregeStudy.Coordinates.z X L M K T o c))
~~~

</details>

## S9

`Recheck.FregeStudy.sameFactorForTwoSides`　[Lean 声明与证明](../checks/FregeStudy.lean#L209)

按所列坐标规律，若由连续两次轴反射使三角形 OCD 成为 PQR，则有同一非零因子 t，使 PQ＝t·OC、PR＝t·OD。

**范围**　以复坐标记线段。两次取共轭回到原值，t 是第二轴的反射系数与第一轴系数的共轭的积。

~~~text
∀ {X L : Type} (M : L → X → X → Prop) {K : Type} (T : Recheck.FregeStudy.Coordinates M K) {o c d p q r : X}, Recheck.FregeStudy.congruent M o c d p q r → ∃ (t : K), t ≠ T.zero ∧ T.z p q = T.mul t (T.z o c) ∧ T.z p r = T.mul t (T.z o d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X L : Type} (M : L → X → X → Prop) {K : Type} (T : @Recheck.FregeStudy.Coordinates X L M K) {o c d p q r : X}, @Recheck.FregeStudy.congruent X L M o c d p q r → @Exists K fun (t : K) => And (@Ne K t (@Recheck.FregeStudy.Coordinates.zero X L M K T)) (And (@Eq K (@Recheck.FregeStudy.Coordinates.z X L M K T p q) (@Recheck.FregeStudy.Coordinates.mul X L M K T t (@Recheck.FregeStudy.Coordinates.z X L M K T o c))) (@Eq K (@Recheck.FregeStudy.Coordinates.z X L M K T p r) (@Recheck.FregeStudy.Coordinates.mul X L M K T t (@Recheck.FregeStudy.Coordinates.z X L M K T o d))))
~~~

</details>

## S10

`Recheck.FregeStudy.uniquenessWithMovedPoints`　[Lean 声明与证明](../checks/FregeStudy.lean#L219)

给定 O、A 和三角形 PQR。若 F.6 的两次反射都移动辅助点，按 F.8、F.9 得到的每个表示点 B 都满足 PQ≠0 及 OA·PR＝OB·PQ。由同样的条件得到的点都相同。

**范围**　这次用已有的复坐标检验构图，并把坐标运算和反射规律列作前提。消去的是 PQ，非零由 F.8 的 O≠C 与两次反射得到。没有据此给复数奠基。

~~~text
∀ {X L : Type} (M : L → X → X → Prop) {K : Type} (o a p q r : X) (T : Recheck.FregeStudy.Coordinates M K), (∀ (b : X), Recheck.FregeStudy.representsWithMovement M o a p q r b → T.z p q ≠ T.zero ∧ T.mul (T.z o a) (T.z p r) = T.mul (T.z o b) (T.z p q)) ∧ ∀ (b e : X), Recheck.FregeStudy.representsWithMovement M o a p q r b → Recheck.FregeStudy.representsWithMovement M o a p q r e → e = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X L : Type} (M : L → X → X → Prop) {K : Type} (o a p q r : X) (T : @Recheck.FregeStudy.Coordinates X L M K), And (∀ (b : X), @Recheck.FregeStudy.representsWithMovement X L M o a p q r b → And (@Ne K (@Recheck.FregeStudy.Coordinates.z X L M K T p q) (@Recheck.FregeStudy.Coordinates.zero X L M K T)) (@Eq K (@Recheck.FregeStudy.Coordinates.mul X L M K T (@Recheck.FregeStudy.Coordinates.z X L M K T o a) (@Recheck.FregeStudy.Coordinates.z X L M K T p r)) (@Recheck.FregeStudy.Coordinates.mul X L M K T (@Recheck.FregeStudy.Coordinates.z X L M K T o b) (@Recheck.FregeStudy.Coordinates.z X L M K T p q)))) (∀ (b e : X), @Recheck.FregeStudy.representsWithMovement X L M o a p q r b → @Recheck.FregeStudy.representsWithMovement X L M o a p q r e → @Eq X e b)
~~~

</details>

## S11

`Recheck.FregeStudy.Vocabulary.transfer`　[Lean 声明与证明](../checks/FregeStudy.lean#L267)

用 f 换名称、g 换概念。若 H 中每条前提的译句都在 K 中，那么凡有 H 下证明的 s，其译句都有 K 下的证明。

**范围**　按证明逐步改写，保持同一词的替换一致。这里无需反向词表。

~~~text
∀ {Name Concept : Type} {H K : Recheck.FregeStudy.Vocabulary.Sentence Name Concept → Prop} {s : Recheck.FregeStudy.Vocabulary.Sentence Name Concept} (f : Name → Name) (g : Concept → Concept), (∀ (t : Recheck.FregeStudy.Vocabulary.Sentence Name Concept), H t → K (Recheck.FregeStudy.Vocabulary.translate f g t)) → Recheck.FregeStudy.Vocabulary.Proof H s → Recheck.FregeStudy.Vocabulary.Proof K (Recheck.FregeStudy.Vocabulary.translate f g s)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Name Concept : Type} {H K : Recheck.FregeStudy.Vocabulary.Sentence Name Concept → Prop} {s : Recheck.FregeStudy.Vocabulary.Sentence Name Concept} (f : Name → Name) (g : Concept → Concept), (∀ (t : Recheck.FregeStudy.Vocabulary.Sentence Name Concept), H t → K (@Recheck.FregeStudy.Vocabulary.translate Name Concept f g t)) → @Recheck.FregeStudy.Vocabulary.Proof Name Concept H s → @Recheck.FregeStudy.Vocabulary.Proof Name Concept K (@Recheck.FregeStudy.Vocabulary.translate Name Concept f g s)
~~~

</details>

## S12

`Recheck.FregeStudy.Vocabulary.sound`　[Lean 声明与证明](../checks/FregeStudy.lean#L281)

给定名称与概念的解释，若 K 中各前提都真，且 t 有该片段中以 K 为前提的证明，则 t 在该解释下也真。

**范围**　逐步检查取前提、自同一、以同一对象替换和分离规则。

~~~text
∀ {X Name Concept : Type} {K : Recheck.FregeStudy.Vocabulary.Sentence Name Concept → Prop} {t : Recheck.FregeStudy.Vocabulary.Sentence Name Concept} (n : Name → X) (p : Concept → X → Prop), (∀ (s : Recheck.FregeStudy.Vocabulary.Sentence Name Concept), K s → Recheck.FregeStudy.Vocabulary.holds n p s) → Recheck.FregeStudy.Vocabulary.Proof K t → Recheck.FregeStudy.Vocabulary.holds n p t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X Name Concept : Type} {K : Recheck.FregeStudy.Vocabulary.Sentence Name Concept → Prop} {t : Recheck.FregeStudy.Vocabulary.Sentence Name Concept} (n : Name → X) (p : Concept → X → Prop), (∀ (s : Recheck.FregeStudy.Vocabulary.Sentence Name Concept), K s → @Recheck.FregeStudy.Vocabulary.holds X Name Concept n p s) → @Recheck.FregeStudy.Vocabulary.Proof Name Concept K t → @Recheck.FregeStudy.Vocabulary.holds X Name Concept n p t
~~~

</details>

## S13

`Recheck.FregeStudy.Vocabulary.independent`　[Lean 声明与证明](../checks/FregeStudy.lean#L291)

若按给定两张词表和一份解释，H 中每一前提的译句都真而 s 的译句假，则原句 s 在这一片段中没有从 H 出发的证明。

**范围**　把可能的证明逐步译过去后，上一项的保真条件可直接用于译句。

~~~text
∀ {X Name Concept : Type} {H : Recheck.FregeStudy.Vocabulary.Sentence Name Concept → Prop} {s : Recheck.FregeStudy.Vocabulary.Sentence Name Concept} (f : Name → Name) (g : Concept → Concept) (n : Name → X) (p : Concept → X → Prop), (∀ (t : Recheck.FregeStudy.Vocabulary.Sentence Name Concept), H t → Recheck.FregeStudy.Vocabulary.holds n p (Recheck.FregeStudy.Vocabulary.translate f g t)) → ¬Recheck.FregeStudy.Vocabulary.holds n p (Recheck.FregeStudy.Vocabulary.translate f g s) → ¬Recheck.FregeStudy.Vocabulary.Proof H s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X Name Concept : Type} {H : Recheck.FregeStudy.Vocabulary.Sentence Name Concept → Prop} {s : Recheck.FregeStudy.Vocabulary.Sentence Name Concept} (f : Name → Name) (g : Concept → Concept) (n : Name → X) (p : Concept → X → Prop), (∀ (t : Recheck.FregeStudy.Vocabulary.Sentence Name Concept), H t → @Recheck.FregeStudy.Vocabulary.holds X Name Concept n p (@Recheck.FregeStudy.Vocabulary.translate Name Concept f g t)) → Not (@Recheck.FregeStudy.Vocabulary.holds X Name Concept n p (@Recheck.FregeStudy.Vocabulary.translate Name Concept f g s)) → Not (@Recheck.FregeStudy.Vocabulary.Proof Name Concept H s)
~~~

</details>

## S14

`Recheck.FregeStudy.Vocabulary.identityForced`　[Lean 声明与证明](../checks/FregeStudy.lean#L307)

用所有对象作名称、所有一元谓词作概念。若把同一号读作关系 R 时，每一份从真前提出发的片段证明仍保真，则任意 a、b 满足 R 当且仅当 a=b。

**范围**　自同一给出一向。另一向把只收 a 的谓词从 a 换到 b，用到了概念词表的范围。

~~~text
∀ {X : Type} (R : X → X → Prop), (∀ (H : Recheck.FregeStudy.Vocabulary.Sentence X (X → Prop) → Prop) (s : Recheck.FregeStudy.Vocabulary.Sentence X (X → Prop)), (∀ (t : Recheck.FregeStudy.Vocabulary.Sentence X (X → Prop)), H t → Recheck.FregeStudy.Vocabulary.readAs R t) → Recheck.FregeStudy.Vocabulary.Proof H s → Recheck.FregeStudy.Vocabulary.readAs R s) → ∀ (a b : X), R a b ↔ a = b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (R : X → X → Prop), (∀ (H : Recheck.FregeStudy.Vocabulary.Sentence X (X → Prop) → Prop) (s : Recheck.FregeStudy.Vocabulary.Sentence X (X → Prop)), (∀ (t : Recheck.FregeStudy.Vocabulary.Sentence X (X → Prop)), H t → @Recheck.FregeStudy.Vocabulary.readAs X R t) → @Recheck.FregeStudy.Vocabulary.Proof X (X → Prop) H s → @Recheck.FregeStudy.Vocabulary.readAs X R s) → ∀ (a b : X), Iff (R a b) (@Eq X a b)
~~~

</details>
