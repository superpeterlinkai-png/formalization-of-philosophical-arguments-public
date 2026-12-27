# 胡塞尔　大小关系与判断的主词　·　Husserl

[校记与原典位置](../Husserl.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Husserl.lean)

## S1

`Recheck.HusserlStudy.Comparison.sameTerms`　[Lean 声明与证明](../checks/Husserl.lean#L25)

任取两句大小比较，依较大者在先排出的对象对相同，当且仅当第二句与第一句相同，或由第一句交换两项并倒转比较词而得。

**范围**　这里的较大者指话中被说成较大的那一项。

~~~text
∀ {X : Type} (p q : Recheck.HusserlStudy.Comparison X), p.ordered = q.ordered ↔ q = p ∨ q = p.converse
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (p q : Recheck.HusserlStudy.Comparison X), Iff (@Eq (Prod X X) (@Recheck.HusserlStudy.Comparison.ordered X p) (@Recheck.HusserlStudy.Comparison.ordered X q)) (Or (@Eq (Recheck.HusserlStudy.Comparison X) q p) (@Eq (Recheck.HusserlStudy.Comparison X) q (@Recheck.HusserlStudy.Comparison.converse X p)))
~~~

</details>

## S2

`Recheck.HusserlStudy.directionOfComparison`　[Lean 声明与证明](../checks/Husserl.lean#L35)

在对象相等可判定的域中，若第一句比较的是两个不同对象，则它与交换两项并倒转比较词所得的句子有别。第二句同第一句在每一种自然数大小赋值下都同真同假，恰在它就是第一句或上述倒换句时。

**范围**　只容许“大于”“小于”两种式样，保持主词在句首。

~~~text
∀ {X : Type} [inst : DecidableEq X] (p q : Recheck.HusserlStudy.Comparison X), p.ordered.fst ≠ p.ordered.snd → p ≠ p.converse ∧ ((∀ (m : X → Nat), Recheck.HusserlStudy.Comparison.holds m p ↔ Recheck.HusserlStudy.Comparison.holds m q) ↔ q = p ∨ q = p.converse)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} [inst : DecidableEq X] (p q : Recheck.HusserlStudy.Comparison X), @Ne X (@Prod.fst X X (@Recheck.HusserlStudy.Comparison.ordered X p)) (@Prod.snd X X (@Recheck.HusserlStudy.Comparison.ordered X p)) → And (@Ne (Recheck.HusserlStudy.Comparison X) p (@Recheck.HusserlStudy.Comparison.converse X p)) (Iff (∀ (m : X → Nat), Iff (@Recheck.HusserlStudy.Comparison.holds X m p) (@Recheck.HusserlStudy.Comparison.holds X m q)) (Or (@Eq (Recheck.HusserlStudy.Comparison X) q p) (@Eq (Recheck.HusserlStudy.Comparison X) q (@Recheck.HusserlStudy.Comparison.converse X p))))
~~~

</details>

## S3

`Recheck.HusserlStudy.selfComparisons`　[Lean 声明与证明](../checks/Husserl.lean#L62)

可在两个对象上写出两句比较，使它们在所有自然数大小赋值下都同真同假，第二句却既非第一句也非第一句调换两项并倒转比较词所得。

**范围**　各用一个不同对象同自身作严格比较，两句都恒假。

~~~text
∃ (p : Recheck.HusserlStudy.Comparison Bool), ∃ (q : Recheck.HusserlStudy.Comparison Bool), (∀ (m : Bool → Nat), Recheck.HusserlStudy.Comparison.holds m p ↔ Recheck.HusserlStudy.Comparison.holds m q) ∧ q ≠ p ∧ q ≠ p.converse
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Recheck.HusserlStudy.Comparison Bool) fun (p : Recheck.HusserlStudy.Comparison Bool) => @Exists (Recheck.HusserlStudy.Comparison Bool) fun (q : Recheck.HusserlStudy.Comparison Bool) => And (∀ (m : Bool → Nat), Iff (@Recheck.HusserlStudy.Comparison.holds Bool m p) (@Recheck.HusserlStudy.Comparison.holds Bool m q)) (And (@Ne (Recheck.HusserlStudy.Comparison Bool) q p) (@Ne (Recheck.HusserlStudy.Comparison Bool) q (@Recheck.HusserlStudy.Comparison.converse Bool p)))
~~~

</details>
