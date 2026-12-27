# 弗雷格　概念的外延、证明的转写与反射构图　·　FregeStudy

[校记与原典位置](../FregeStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/FregeStudy.lean)

## S1

`Recheck.FregeStudy.comparison`　[Lean 声明与证明](../checks/FregeStudy.lean#L16)

若除 a 外 P 都推出 Q，除 b 外 Q 都推出 P，则在既非 a 又非 b 的对象上 P、Q 同值。若再有 a=b，后一个检验也能推出前一个检验。

**范围**　逐向适用文字中的例外，便能分辨两个例外在印式里怎样合在一起。

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), (Recheck.FregeStudy.wording P Q a b → Recheck.FregeStudy.displayed P Q a b) ∧ (a = b → Recheck.FregeStudy.displayed P Q a b → Recheck.FregeStudy.wording P Q a b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (P Q : X → Prop) (a b : X), And (@Recheck.FregeStudy.wording X P Q a b → @Recheck.FregeStudy.displayed X P Q a b) (@Eq X a b → @Recheck.FregeStudy.displayed X P Q a b → @Recheck.FregeStudy.wording X P Q a b)
~~~

</details>

## S2

`Recheck.FregeStudy.beforeEquality`　[Lean 声明与证明](../checks/FregeStudy.lean#L24)

a、b 不同时，令 P 只收 b，Q 为空。在两者以外逐点核对的印式通过，分别除去 a 和 b 作两个方向的文字检验却不通过。

**范围**　在 b 处仍须检查由 P 到 Q 的方向，这一项恰好失败。

~~~text
∀ {X : Type} (a b : X), a ≠ b → Recheck.FregeStudy.displayed (fun (x : X) => x = b) (fun (x : X) => False) a b ∧ ¬Recheck.FregeStudy.wording (fun (x : X) => x = b) (fun (x : X) => False) a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (a b : X), @Ne X a b → And (@Recheck.FregeStudy.displayed X (fun (x : X) => @Eq X x b) (fun (x : X) => False) a b) (Not (@Recheck.FregeStudy.wording X (fun (x : X) => @Eq X x b) (fun (x : X) => False) a b))
~~~

</details>

## S3

`Recheck.FregeStudy.singletonClash`　[Lean 声明与证明](../checks/FregeStudy.lean#L32)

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

`Recheck.FregeStudy.retainedDirections`　[Lean 声明与证明](../checks/FregeStudy.lean#L44)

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

`Recheck.FregeStudy.fixedFirst`　[Lean 声明与证明](../checks/FregeStudy.lean#L81)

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

`Recheck.FregeStudy.anyAxes`　[Lean 声明与证明](../checks/FregeStudy.lean#L87)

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

`Recheck.FregeStudy.commonNormal`　[Lean 声明与证明](../checks/FregeStudy.lean#L98)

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

`Recheck.FregeStudy.nonparallel`　[Lean 声明与证明](../checks/FregeStudy.lean#L137)

在给定的整点反射例中，2x+y=2 和 3x+y=3 分别在 (−3,8)、(−1,6) 与 x+y=5 相交，两条线却各自与这条目标线通过 F.6 的平行检验。

**范围**　交点与反射见证都按给定坐标验算。F.6 在这次代入中容许辅助点重复。

~~~text
Recheck.FregeStudy.intersection Recheck.FregeStudy.mirror (-3, 8) Recheck.FregeStudy.Axis.first Recheck.FregeStudy.Axis.target ∧ Recheck.FregeStudy.intersection Recheck.FregeStudy.mirror (-1, 6) Recheck.FregeStudy.Axis.second Recheck.FregeStudy.Axis.target ∧ Recheck.FregeStudy.parallel Recheck.FregeStudy.mirror Recheck.FregeStudy.Axis.first Recheck.FregeStudy.Axis.target ∧ Recheck.FregeStudy.parallel Recheck.FregeStudy.mirror Recheck.FregeStudy.Axis.second Recheck.FregeStudy.Axis.target
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.FregeStudy.intersection Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror (@Prod.mk Int Int (-3) 8) Recheck.FregeStudy.Axis.first Recheck.FregeStudy.Axis.target) (And (@Recheck.FregeStudy.intersection Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror (@Prod.mk Int Int (-1) 6) Recheck.FregeStudy.Axis.second Recheck.FregeStudy.Axis.target) (And (@Recheck.FregeStudy.parallel Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror Recheck.FregeStudy.Axis.first Recheck.FregeStudy.Axis.target) (@Recheck.FregeStudy.parallel Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror Recheck.FregeStudy.Axis.second Recheck.FregeStudy.Axis.target)))
~~~

</details>

## S9

`Recheck.FregeStudy.twice`　[Lean 声明与证明](../checks/FregeStudy.lean#L149)

按以两次轴对称定义的全等，三点 O、C、D 与自己按原次序全等。

**范围**　取 O=(0,0)、C=(5,0)、D=(0,5)。先关于横轴反射，再按原轴反射回来。

~~~text
Recheck.FregeStudy.congruent Recheck.FregeStudy.mirror Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Recheck.FregeStudy.congruent Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D
~~~

</details>

## S10

`Recheck.FregeStudy.twoRepresentatives`　[Lean 声明与证明](../checks/FregeStudy.lean#L154)

O 与 A 不同。对给定的 O、A 和三点 O、C、D，(0,2) 与 (0,3) 都满足 F.9 中比的表示条件，且两点不同。

**范围**　每个三角形的三个顶点都不共线。辅助构造中仍准许 F.6 的相邻两点重合。

~~~text
Recheck.FregeStudy.O ≠ Recheck.FregeStudy.A ∧ Recheck.FregeStudy.represents Recheck.FregeStudy.mirror Recheck.FregeStudy.O Recheck.FregeStudy.A Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D (0, 2) ∧ Recheck.FregeStudy.represents Recheck.FregeStudy.mirror Recheck.FregeStudy.O Recheck.FregeStudy.A Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D (0, 3) ∧ (0, 2) ≠ (0, 3)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Ne Recheck.FregeStudy.Pt Recheck.FregeStudy.O Recheck.FregeStudy.A) (And (@Recheck.FregeStudy.represents Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror Recheck.FregeStudy.O Recheck.FregeStudy.A Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D (@Prod.mk Int Int 0 2)) (And (@Recheck.FregeStudy.represents Recheck.FregeStudy.Pt Recheck.FregeStudy.Axis Recheck.FregeStudy.mirror Recheck.FregeStudy.O Recheck.FregeStudy.A Recheck.FregeStudy.O Recheck.FregeStudy.C Recheck.FregeStudy.D (@Prod.mk Int Int 0 3)) (@Ne (Prod Int Int) (@Prod.mk Int Int 0 2) (@Prod.mk Int Int 0 3))))
~~~

</details>

## S11

`Recheck.FregeStudy.Vocabulary.transfer`　[Lean 声明与证明](../checks/FregeStudy.lean#L193)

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

`Recheck.FregeStudy.Vocabulary.sound`　[Lean 声明与证明](../checks/FregeStudy.lean#L207)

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

`Recheck.FregeStudy.Vocabulary.independent`　[Lean 声明与证明](../checks/FregeStudy.lean#L217)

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

`Recheck.FregeStudy.Vocabulary.identityForced`　[Lean 声明与证明](../checks/FregeStudy.lean#L233)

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
