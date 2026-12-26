# 黑格尔　次切线的作图与按序背诵　·　HegelStudy

[校记与原典位置](../HegelStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/HegelStudy.lean)

## S1

`Recheck.HegelStudy.pictureTable`　[Lean 声明与证明](../checks/HegelStudy.lean#L5)

两篇文字都按图上位置 i 编排，各另有提示 a(i)、b(i)。能用同一张按位置和提示读词的表把两篇都读回，当且仅当同一位置上凡提示相同，两篇的词也相同。

**范围**　只核对位置与提示相同处会不会冲突。没有出现过的组合可以另定读法。

~~~text
∀ {I C W : Type} (first second : I → W) (a b : I → C), (∃ (read : I → C → W), (∀ (i : I), read i (a i) = first i) ∧ ∀ (i : I), read i (b i) = second i) ↔ ∀ (i : I), a i = b i → first i = second i
~~~

## S2

`Recheck.HegelStudy.recitation`　[Lean 声明与证明](../checks/HegelStudy.lean#L29)

设从第 n 号起恰好都是停止记号。仅凭刚念出的词就能决定下一词或停止，当且仅当 n 以前的同一词从未出现在两个不同位置。

**范围**　一旦同词有相同的接续，两次出现之后到停止的步数也应相同。这里用到了有限词列的终点。

~~~text
∀ {W : Type} (s : Nat → Option W) (n : Nat), (∀ (i : Nat), s i = none ↔ n ≤ i) → (Recheck.HegelStudy.FollowsName s ↔ ∀ (i j : Nat), i < n → j < n → s i = s j → i = j)
~~~

## S3

`Recheck.HegelStudy.repeatedPair`　[Lean 声明与证明](../checks/HegelStudy.lean#L68)

依次念甲、乙、甲、乙即停。第 0 号与第 2 号相同，第 1 号与第 3 号相同。不存在仅凭当前词决定下一词或停止的规则。

**范围**　第一次念乙后须念甲，第二次念乙后须停止。

~~~text
let s := fun (i : Nat) => if i < 4 then some (i % 2 == 0) else none; s 0 = s 2 ∧ s 1 = s 3 ∧ ¬Recheck.HegelStudy.FollowsName s
~~~

## S4

`Recheck.HegelStudy.withoutStop`　[Lean 声明与证明](../checks/HegelStudy.lean#L82)

存在仅由当前词决定接续的布尔词列，每处都有词，每隔两步复现原词，相邻两词总不同。

**范围**　让两词交替下去。这个例子没有停止位置。

~~~text
∃ (s : Nat → Option Bool), Recheck.HegelStudy.FollowsName s ∧ ∀ (i : Nat), s i ≠ none ∧ s (i + 2) = s i ∧ s (i + 1) ≠ s i
~~~

## S5

`Recheck.HegelStudy.withCues`　[Lean 声明与证明](../checks/HegelStudy.lean#L102)

词列恰从第 n 号起停止。任给逐处提示，靠当前的词与提示决定下一对或停止，当且仅当 n 之前凡词和提示都相同的位置必相同。直接用位置作提示总能接续。

**范围**　要求同一词的各次出现能被提示分开。不同词可以有相同提示。

~~~text
∀ {W C : Type} (s : Nat → Option W) (n : Nat), (∀ (i : Nat), s i = none ↔ n ≤ i) → ∀ (cue : Nat → C), ((Recheck.HegelStudy.FollowsName fun (i : Nat) => Option.map (fun (w : W) => (w, cue i)) (s i)) ↔ ∀ (i j : Nat), i < n → j < n → s i = s j → cue i = cue j → i = j) ∧ Recheck.HegelStudy.FollowsName fun (i : Nat) => Option.map (fun (w : W) => (w, i)) (s i)
~~~

## S6

`Recheck.HegelStudy.unequalSides`　[Lean 声明与证明](../checks/HegelStudy.lean#L135)

对自然数 s、t，若 s 小于 t，则两倍的 st 严格小于 s²+t²。

**范围**　在次切线计算中把 u 与 yv 较小的一项放在 s 的位置，就能排除二者不等。

~~~text
∀ (s t : Nat), s < t → s * t + s * t < s * s + t * t
~~~

## S7

`Recheck.HegelStudy.subtangent`　[Lean 声明与证明](../checks/HegelStudy.lean#L149)

设 p、y 为正、px=y²，横轴截点为 (−a,0)。y 与 pa/y 都满足交点纵坐标条件。任意分母为正的 u/v 满足此条件便有 u=yv，当且仅当 a=x。等式 p(x+a)=2y² 也恰好在 a=x 成立。

**范围**　p、x、y、a、u、v 取自然数。以第二交点重合作切触判据，此时次切线长 x+a=2x。

~~~text
∀ (p x y a : Nat), 0 < p → 0 < y → p * x = y * y → Recheck.HegelStudy.onCut p x y a y 1 ∧ Recheck.HegelStudy.onCut p x y a (p * a) y ∧ ((∀ (u v : Nat), 0 < v → Recheck.HegelStudy.onCut p x y a u v → u = y * v) ↔ a = x) ∧ (p * (x + a) = 2 * y * y ↔ a = x)
~~~
