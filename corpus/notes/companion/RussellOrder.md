# 罗素　记号与先后关系　·　RussellOrder

[校记与原典位置](../RussellOrder.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/RussellOrder.lean)

## S1

`Recheck.RussellStudy.recoverOrder`　[Lean 声明与证明](../checks/RussellOrder.lean#L5)

设原先后关系反自反且可传递。能在记录上规定一个也反自反、可传递并逐对准确复原先后的关系，当且仅当把被比较的前后两项各自换成记录相同的项，原来的先后判断总不变。

**范围**　更换两项可以彼此独立。记录相同者在比较中的两个位置都须可替换。

~~~text
∀ {T D : Type} (record : T → D) (before : T → T → Prop), (∀ (i : T), ¬before i i) → (∀ (i j k : T), before i j → before j k → before i k) → ((∃ (R : D → D → Prop), (∀ (a : D), ¬R a a) ∧ (∀ (a b c : D), R a b → R b c → R a c) ∧ ∀ (i j : T), R (record i) (record j) ↔ before i j) ↔ ∀ (i i' j j' : T), record i = record i' → record j = record j' → (before i j ↔ before i' j'))
~~~

## S2

`Recheck.RussellStudy.noReflection`　[Lean 声明与证明](../checks/RussellOrder.lean#L32)

只令 0 先于 1，并只把 1 记为真。凡有先后的两项，记录各异，却没有布尔值上的关系能逐对复原原先后关系。

**范围**　0 和 2 的记录都为假。把它们分别与 1 比较，原判断有别。

~~~text
let before := fun (i j : Nat) => i = 0 ∧ j = 1; let record := fun (i : Nat) => decide (i = 1); (∀ (i j : Nat), before i j → record i ≠ record j) ∧ ¬∃ (R : Bool → Bool → Prop), ∀ (i j : Nat), R (record i) (record j) ↔ before i j
~~~

## S3

`Recheck.RussellStudy.orderedStrokes`　[Lean 声明与证明](../checks/RussellOrder.lean#L47)

设先后关系反自反、可传递，任意两项或前先、或相等、或后先。能在记录上用反自反、可传递的关系逐对复原先后，当且仅当凡有先后的两项都有不同记录。

**范围**　可比性使不同的两次出现总有一个在先。在这个条件下，分开有先后的两项便也分开了所有不同出现。

~~~text
∀ {T D : Type} (record : T → D) (before : T → T → Prop), (∀ (i : T), ¬before i i) → (∀ (i j k : T), before i j → before j k → before i k) → (∀ (i j : T), before i j ∨ i = j ∨ before j i) → ((∃ (R : D → D → Prop), (∀ (a : D), ¬R a a) ∧ (∀ (a b c : D), R a b → R b c → R a c) ∧ ∀ (i j : T), R (record i) (record j) ↔ before i j) ↔ ∀ (i j : T), before i j → record i ≠ record j)
~~~
