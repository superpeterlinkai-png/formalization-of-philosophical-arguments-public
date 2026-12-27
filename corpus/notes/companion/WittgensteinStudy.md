# 维特根斯坦　两格的译法与查表的箭头　·　WittgensteinStudy

[校记与原典位置](../WittgensteinStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/WittgensteinStudy.lean)

## S1

`Recheck.WittgensteinStudy.squareCount`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L11)

任给长方形名称与两格颜色的配属，沿一行展开任意名称串，所得方格数是名称数的两倍。

**范围**　从头逐个取完整长方形，每个都贡献相邻两格。

~~~text
∀ {Name Colour : Type} (tile : Name → Colour × Colour) (s : List Name), (Recheck.WittgensteinStudy.unpack tile s).length = 2 * s.length
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Name Colour : Type} (tile : Name → Prod Colour Colour) (s : List Name), @Eq Nat (@List.length Colour (@Recheck.WittgensteinStudy.unpack Name Colour tile s)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@List.length Name s))
~~~

</details>

## S2

`Recheck.WittgensteinStudy.recoverNames`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L18)

任意两串名称展开成相同的颜色串就一定原串相同，当且仅当任意两个名称配到相同的有序色对就必为同名。

**范围**　固定从头每两格断一次。只取单个名称的串一项就能检验必要性。

~~~text
∀ {Name Colour : Type} (tile : Name → Colour × Colour), (∀ (s t : List Name), Recheck.WittgensteinStudy.unpack tile s = Recheck.WittgensteinStudy.unpack tile t → s = t) ↔ ∀ (b c : Name), tile b = tile c → b = c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Name Colour : Type} (tile : Name → Prod Colour Colour), Iff (∀ (s t : List Name), @Eq (List Colour) (@Recheck.WittgensteinStudy.unpack Name Colour tile s) (@Recheck.WittgensteinStudy.unpack Name Colour tile t) → @Eq (List Name) s t) (∀ (b c : Name), @Eq (Prod Colour Colour) (tile b) (tile c) → @Eq Name b c)
~~~

</details>

## S3

`Recheck.WittgensteinStudy.coverEven`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L38)

对每一个颜色串，能由名称串展开恰好等于格数为偶数，这条判准成立当且仅当每个有序色对都至少有一个名称。

**范围**　把任意两格单列可检验覆盖。一个色对可有几个名称。

~~~text
∀ {Name Colour : Type} (tile : Name → Colour × Colour), (∀ (t : List Colour), (∃ (s : List Name), Recheck.WittgensteinStudy.unpack tile s = t) ↔ ∃ (k : Nat), t.length = 2 * k) ↔ ∀ (x y : Colour), ∃ (b : Name), tile b = (x, y)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Name Colour : Type} (tile : Name → Prod Colour Colour), Iff (∀ (t : List Colour), Iff (@Exists (List Name) fun (s : List Name) => @Eq (List Colour) (@Recheck.WittgensteinStudy.unpack Name Colour tile s) t) (@Exists Nat fun (k : Nat) => @Eq Nat (@List.length Colour t) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 k))) (∀ (x y : Colour), @Exists Name fun (b : Name) => @Eq (Prod Colour Colour) (tile b) (@Prod.mk Colour Colour x y))
~~~

</details>

## S4

`Recheck.WittgensteinStudy.twoNames`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L81)

只让 U 表红绿、V 表绿白，UV 展开得红绿绿白。任何两串名称只要展开相同就原串相同，却没有一串能展开成绿红。

**范围**　这里只用 §64 明列的两种长方形。原文的「等等」留下了继续命名的余地。

~~~text
Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.sample [Recheck.WittgensteinStudy.PairName.U, Recheck.WittgensteinStudy.PairName.V] = [Recheck.WittgensteinStudy.Swatch.R, Recheck.WittgensteinStudy.Swatch.G, Recheck.WittgensteinStudy.Swatch.G, Recheck.WittgensteinStudy.Swatch.W] ∧ (∀ (s t : List Recheck.WittgensteinStudy.PairName), Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.sample s = Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.sample t → s = t) ∧ ¬∃ (s : List Recheck.WittgensteinStudy.PairName), Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.sample s = [Recheck.WittgensteinStudy.Swatch.G, Recheck.WittgensteinStudy.Swatch.R]
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq (List Recheck.WittgensteinStudy.Swatch) (@Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.PairName Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.sample (@List.cons Recheck.WittgensteinStudy.PairName Recheck.WittgensteinStudy.PairName.U (@List.cons Recheck.WittgensteinStudy.PairName Recheck.WittgensteinStudy.PairName.V (@List.nil Recheck.WittgensteinStudy.PairName)))) (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.R (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.G (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.G (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.W (@List.nil Recheck.WittgensteinStudy.Swatch)))))) (And (∀ (s t : List Recheck.WittgensteinStudy.PairName), @Eq (List Recheck.WittgensteinStudy.Swatch) (@Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.PairName Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.sample s) (@Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.PairName Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.sample t) → @Eq (List Recheck.WittgensteinStudy.PairName) s t) (Not (@Exists (List Recheck.WittgensteinStudy.PairName) fun (s : List Recheck.WittgensteinStudy.PairName) => @Eq (List Recheck.WittgensteinStudy.Swatch) (@Recheck.WittgensteinStudy.unpack Recheck.WittgensteinStudy.PairName Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.sample s) (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.G (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.R (@List.nil Recheck.WittgensteinStudy.Swatch))))))
~~~

</details>

## S5

`Recheck.WittgensteinStudy.nineSquares`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L94)

任给名称与两格颜色的配属，都没有一串名称能展开成 R、R、S、G、G、G、R、W、W 这九格。

**范围**　每个名称沿行占满两格，九是奇数。结论依赖这一铺排约定。

~~~text
∀ {Name : Type} (tile : Name → Recheck.WittgensteinStudy.Swatch × Recheck.WittgensteinStudy.Swatch), ¬∃ (s : List Name), Recheck.WittgensteinStudy.unpack tile s = [Recheck.WittgensteinStudy.Swatch.R, Recheck.WittgensteinStudy.Swatch.R, Recheck.WittgensteinStudy.Swatch.S, Recheck.WittgensteinStudy.Swatch.G, Recheck.WittgensteinStudy.Swatch.G, Recheck.WittgensteinStudy.Swatch.G, Recheck.WittgensteinStudy.Swatch.R, Recheck.WittgensteinStudy.Swatch.W, Recheck.WittgensteinStudy.Swatch.W]
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Name : Type} (tile : Name → Prod Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch), Not (@Exists (List Name) fun (s : List Name) => @Eq (List Recheck.WittgensteinStudy.Swatch) (@Recheck.WittgensteinStudy.unpack Name Recheck.WittgensteinStudy.Swatch tile s) (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.R (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.R (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.S (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.G (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.G (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.G (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.R (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.W (@List.cons Recheck.WittgensteinStudy.Swatch Recheck.WittgensteinStudy.Swatch.W (@List.nil Recheck.WittgensteinStudy.Swatch)))))))))))
~~~

</details>

## S6

`Recheck.WittgensteinStudy.sameColumn`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L125)

四行表里，沿循环箭头查到的结果在每一行都与直查此行相同，当且仅当任两行结果都相同。

**范围**　箭头依次从一到二、二到三、三到四、四到一。

~~~text
∀ {Result : Type} (r : Recheck.WittgensteinStudy.Row → Result), (∀ (i : Recheck.WittgensteinStudy.Row), r (Recheck.WittgensteinStudy.arrow i) = r i) ↔ ∀ (i j : Recheck.WittgensteinStudy.Row), r i = r j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Result : Type} (r : Recheck.WittgensteinStudy.Row → Result), Iff (∀ (i : Recheck.WittgensteinStudy.Row), @Eq Result (r (Recheck.WittgensteinStudy.arrow i)) (r i)) (∀ (i j : Recheck.WittgensteinStudy.Row), @Eq Result (r i) (r j))
~~~

</details>

## S7

`Recheck.WittgensteinStudy.changeColumn`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L139)

新表沿箭头查到的结果逐行等于原表直查的结果，当且仅当新表每一行填的是原表逆箭头所指行的结果。

**范围**　用相反方向移列可保住每条命令的应答。

~~~text
∀ {Result : Type} (old fresh : Recheck.WittgensteinStudy.Row → Result), (∀ (i : Recheck.WittgensteinStudy.Row), fresh (Recheck.WittgensteinStudy.arrow i) = old i) ↔ ∀ (i : Recheck.WittgensteinStudy.Row), fresh i = old (Recheck.WittgensteinStudy.back i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Result : Type} (old fresh : Recheck.WittgensteinStudy.Row → Result), Iff (∀ (i : Recheck.WittgensteinStudy.Row), @Eq Result (fresh (Recheck.WittgensteinStudy.arrow i)) (old i)) (∀ (i : Recheck.WittgensteinStudy.Row), @Eq Result (fresh i) (old (Recheck.WittgensteinStudy.back i)))
~~~

</details>

## S8

`Recheck.WittgensteinStudy.ambiguousTest`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L155)

给定试过的各行与两套规则，能有一份答卷对两套规则各至多错一行，当且仅当试过且两规则给出不同结果的行都落在某两个行号中。

**范围**　两个例外行号允许重合。两套规则各自容许的那一次失误可以落在不同的行。

~~~text
∀ {Result : Type} (tested : Recheck.WittgensteinStudy.Row → Prop) (a b : Recheck.WittgensteinStudy.Row → Result), (∃ (reply : Recheck.WittgensteinStudy.Row → Result), Recheck.WittgensteinStudy.withinOne tested reply a ∧ Recheck.WittgensteinStudy.withinOne tested reply b) ↔ ∃ (i : Recheck.WittgensteinStudy.Row), ∃ (j : Recheck.WittgensteinStudy.Row), ∀ (k : Recheck.WittgensteinStudy.Row), tested k → a k ≠ b k → k = i ∨ k = j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Result : Type} (tested : Recheck.WittgensteinStudy.Row → Prop) (a b : Recheck.WittgensteinStudy.Row → Result), Iff (@Exists (Recheck.WittgensteinStudy.Row → Result) fun (reply : Recheck.WittgensteinStudy.Row → Result) => And (@Recheck.WittgensteinStudy.withinOne Result tested reply a) (@Recheck.WittgensteinStudy.withinOne Result tested reply b)) (@Exists Recheck.WittgensteinStudy.Row fun (i : Recheck.WittgensteinStudy.Row) => @Exists Recheck.WittgensteinStudy.Row fun (j : Recheck.WittgensteinStudy.Row) => ∀ (k : Recheck.WittgensteinStudy.Row), tested k → @Ne Result (a k) (b k) → Or (@Eq Recheck.WittgensteinStudy.Row k i) (@Eq Recheck.WittgensteinStudy.Row k j))
~~~

</details>

## S9

`Recheck.WittgensteinStudy.threeCommands`　[Lean 声明与证明](../checks/WittgensteinStudy.lean#L178)

若四行结果互异，只试第一、二行，可以有一份答卷对直查和沿箭头查各至多错一行。把第四行以外的三行全试过，就没有这样的答卷。

**范围**　每试一行，两种读法就多出一个不合点。允许的两次失误合起来至多遮住两处。

~~~text
∀ {Result : Type} (r : Recheck.WittgensteinStudy.Row → Result), (∀ (i j : Recheck.WittgensteinStudy.Row), r i = r j → i = j) → (∃ (reply : Recheck.WittgensteinStudy.Row → Result), Recheck.WittgensteinStudy.withinOne (fun (k : Recheck.WittgensteinStudy.Row) => k = Recheck.WittgensteinStudy.Row.one ∨ k = Recheck.WittgensteinStudy.Row.two) reply r ∧ Recheck.WittgensteinStudy.withinOne (fun (k : Recheck.WittgensteinStudy.Row) => k = Recheck.WittgensteinStudy.Row.one ∨ k = Recheck.WittgensteinStudy.Row.two) reply fun (k : Recheck.WittgensteinStudy.Row) => r (Recheck.WittgensteinStudy.arrow k)) ∧ ¬∃ (reply : Recheck.WittgensteinStudy.Row → Result), Recheck.WittgensteinStudy.withinOne (fun (k : Recheck.WittgensteinStudy.Row) => k ≠ Recheck.WittgensteinStudy.Row.four) reply r ∧ Recheck.WittgensteinStudy.withinOne (fun (k : Recheck.WittgensteinStudy.Row) => k ≠ Recheck.WittgensteinStudy.Row.four) reply fun (k : Recheck.WittgensteinStudy.Row) => r (Recheck.WittgensteinStudy.arrow k)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Result : Type} (r : Recheck.WittgensteinStudy.Row → Result), (∀ (i j : Recheck.WittgensteinStudy.Row), @Eq Result (r i) (r j) → @Eq Recheck.WittgensteinStudy.Row i j) → And (@Exists (Recheck.WittgensteinStudy.Row → Result) fun (reply : Recheck.WittgensteinStudy.Row → Result) => And (@Recheck.WittgensteinStudy.withinOne Result (fun (k : Recheck.WittgensteinStudy.Row) => Or (@Eq Recheck.WittgensteinStudy.Row k Recheck.WittgensteinStudy.Row.one) (@Eq Recheck.WittgensteinStudy.Row k Recheck.WittgensteinStudy.Row.two)) reply r) (@Recheck.WittgensteinStudy.withinOne Result (fun (k : Recheck.WittgensteinStudy.Row) => Or (@Eq Recheck.WittgensteinStudy.Row k Recheck.WittgensteinStudy.Row.one) (@Eq Recheck.WittgensteinStudy.Row k Recheck.WittgensteinStudy.Row.two)) reply fun (k : Recheck.WittgensteinStudy.Row) => r (Recheck.WittgensteinStudy.arrow k))) (Not (@Exists (Recheck.WittgensteinStudy.Row → Result) fun (reply : Recheck.WittgensteinStudy.Row → Result) => And (@Recheck.WittgensteinStudy.withinOne Result (fun (k : Recheck.WittgensteinStudy.Row) => @Ne Recheck.WittgensteinStudy.Row k Recheck.WittgensteinStudy.Row.four) reply r) (@Recheck.WittgensteinStudy.withinOne Result (fun (k : Recheck.WittgensteinStudy.Row) => @Ne Recheck.WittgensteinStudy.Row k Recheck.WittgensteinStudy.Row.four) reply fun (k : Recheck.WittgensteinStudy.Row) => r (Recheck.WittgensteinStudy.arrow k))))
~~~

</details>
