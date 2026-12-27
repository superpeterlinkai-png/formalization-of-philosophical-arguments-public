# 罗素的蕴涵推理与尼科德的单一原始命题　·　Nicod

[校记与原典位置](../Deduction.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Nicod.lean)

## S1

`Recheck.Nicod.substitute`　[Lean 声明与证明](../checks/Nicod.lean#L37) · [原条 2676](../entries/09-Russell.md#2676)

对可推的式中各个字母作统一代入，所得仍可推。

**范围**　尼科德第 35 页已按图式理解 III，非只断言一串固定的字。对读罗素第 151 页注 36。

~~~text
∀ {x : Recheck.Nicod.Form} (f : Nat → Recheck.Nicod.Form), Recheck.Nicod.Ded x → Recheck.Nicod.Ded (Recheck.Nicod.subst f x)
~~~

## S2

`Recheck.Nicod.sound`　[Lean 声明与证明](../checks/Nicod.lean#L43) · [原条 2677](../entries/09-Russell.md#2677)

凡按这两条构造推得的式，在每一个二值赋值下为真。

**范围**　只在这个方向用原库的两条真值检查。下文的演绎不借此返回可推性。

~~~text
∀ {x : Recheck.Nicod.Form} (v : Nat → Bool), Recheck.Nicod.Ded x → Recheck.Nicod.eval v x = true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x : Recheck.Nicod.Form} (v : Nat → Bool), Recheck.Nicod.Ded x → @Eq Bool (Recheck.Nicod.eval v x) true
~~~

</details>

## S3

`Recheck.Nicod.mp`　[Lean 声明与证明](../checks/Nicod.lean#L49) · [原条 2677](../entries/09-Russell.md#2677)

可以把前件和通常的蕴涵式分两次提交，取得后件。

**范围**　规则 II 的 r 取成 q。一般的规则 II 只取嵌套右边的最后一项。

~~~text
∀ {x y : Recheck.Nicod.Form}, Recheck.Nicod.Ded (Recheck.Nicod.I x y) → Recheck.Nicod.Ded x → Recheck.Nicod.Ded y
~~~

## S4

`Recheck.Nicod.twist`　[Lean 声明与证明](../checks/Nicod.lean#L52) · [原条 2676](../entries/09-Russell.md#2676)

若可推出 p｜(q｜r)，则对任一式 s，都可推出「(s｜q) 蕴涵 (p｜s)」。

**范围**　第 35 页。此时还不能用一般三段论。r 从后式消失。

~~~text
∀ {x y z : Recheck.Nicod.Form} (s : Recheck.Nicod.Form), Recheck.Nicod.Ded (x ⋏ y ⋏ z) → Recheck.Nicod.Ded (Recheck.Nicod.I (s ⋏ y) (x ⋏ s))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y z : Recheck.Nicod.Form} (s : Recheck.Nicod.Form), Recheck.Nicod.Ded (x.stroke (y.stroke z)) → Recheck.Nicod.Ded (Recheck.Nicod.I (s.stroke y) (x.stroke s))
~~~

</details>

## S5

`Recheck.Nicod.movePi`　[Lean 声明与证明](../checks/Nicod.lean#L56) · [原条 2676](../entries/09-Russell.md#2676)

对任意 s、u、t，把 t 对自身的蕴涵式写作 I(t,t)，则从 u ⋏ (I(t,t) ⋏ s) 到 (s ⋏ I(t,t)) ⋏ u 的整个蕴涵式可证。

**范围**　第 36 页 a 至 c。每处小写字母都可代任意式。a 由 III 的前三个位置同放 t 取得。

~~~text
∀ (s u t : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (u ⋏ Recheck.Nicod.I t t ⋏ s) ((s ⋏ Recheck.Nicod.I t t) ⋏ u))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s u t : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (u.stroke ((Recheck.Nicod.I t t).stroke s)) ((s.stroke (Recheck.Nicod.I t t)).stroke u))
~~~

</details>

## S6

`Recheck.Nicod.swing`　[Lean 声明与证明](../checks/Nicod.lean#L63) · [原条 2676](../entries/09-Russell.md#2676)

对任意 p、q、r、s、t，令 A 为 p ⋏ (q ⋏ r)，B 为「(s ⋏ q) 蕴涵 (p ⋏ s)」，则笔画式 (B ⋏ I(t,t)) ⋏ A 可证，其中 I(t,t) 是 t 蕴涵自身。

**范围**　第 36 页 d。这里只改变嵌套位置，未抽出任何一个合取项。

~~~text
∀ (p q r s t : Recheck.Nicod.Form), Recheck.Nicod.Ded ((Recheck.Nicod.B p q s ⋏ Recheck.Nicod.I t t) ⋏ Recheck.Nicod.A p q r)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q r s t : Recheck.Nicod.Form), Recheck.Nicod.Ded (((Recheck.Nicod.B p q s).stroke (Recheck.Nicod.I t t)).stroke (Recheck.Nicod.A p q r))
~~~

</details>

## S7

`Recheck.Nicod.identity`　[Lean 声明与证明](../checks/Nicod.lean#L67) · [原条 2676](../entries/09-Russell.md#2676)

从 III 和规则 II 推出任一式蕴涵自身。

**范围**　第 36–37 页 e 至 f。显式构造 T 和 P，填掉作者寻找证明时暂留的变量，未预借恒等、换位或真值检查。

~~~text
∀ (t : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I t t)
~~~

## S8

`Recheck.Nicod.perm`　[Lean 声明与证明](../checks/Nicod.lean#L81) · [原条 2676](../entries/09-Russell.md#2676)

任给 s 和 p，整个蕴涵式「若 s ⋏ p，则 p ⋏ s」可证。

**范围**　第 37 页 Permutation。先取得蕴涵本身。

~~~text
∀ (s p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (s ⋏ p) (p ⋏ s))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (s.stroke p) (p.stroke s))
~~~

</details>

## S9

`Recheck.Nicod.turn`　[Lean 声明与证明](../checks/Nicod.lean#L84) · [原条 2677](../entries/09-Russell.md#2677)

若笔画式 x ⋏ y 可证，则 y ⋏ x 也可证。

**范围**　区分证明换序公式和以它处理眼前的一式。

~~~text
∀ {x y : Recheck.Nicod.Form}, Recheck.Nicod.Ded (x ⋏ y) → Recheck.Nicod.Ded (y ⋏ x)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y : Recheck.Nicod.Form}, Recheck.Nicod.Ded (x.stroke y) → Recheck.Nicod.Ded (y.stroke x)
~~~

</details>

## S10

`Recheck.Nicod.contraction`　[Lean 声明与证明](../checks/Nicod.lean#L87) · [原条 2676](../entries/09-Russell.md#2676)

两个相同项的析取蕴涵该项。

**范围**　第 37 页 Tautology，对应《原理》第一条形式命题。对否定式作恒等，再倒换。

~~~text
∀ (p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O p p) p)
~~~

## S11

`Recheck.Nicod.add`　[Lean 声明与证明](../checks/Nicod.lean#L90) · [原条 2676](../entries/09-Russell.md#2676)

s 蕴涵 p 与 s 的否定所作的笔画式。

**范围**　第 37 页 Addition。给 p 代入否定式可得通常的析取添加。

~~~text
∀ (s p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I s (p ⋏ Recheck.Nicod.N s))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (s p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I s (p.stroke (Recheck.Nicod.N s)))
~~~

</details>

## S12

`Recheck.Nicod.negative`　[Lean 声明与证明](../checks/Nicod.lean#L96) · [原条 2676](../entries/09-Russell.md#2676)

由 p 的否定可推出任意 s 与 p 构成的笔画式。

**范围**　第 37 页底部的引理，须用两次倒换和一次恒等。

~~~text
∀ (p s : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.N p) (s ⋏ p))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p s : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.N p) (s.stroke p))
~~~

</details>

## S13

`Recheck.Nicod.last`　[Lean 声明与证明](../checks/Nicod.lean#L102) · [原条 2676](../entries/09-Russell.md#2676)

已经推得 p｜(q｜r)，就能推出 p 蕴涵 r。

**范围**　第 38 页在 III 上做的化简，这里让中间项任取。没有把去左合取当成现成的规则。

~~~text
∀ {p q r : Recheck.Nicod.Form}, Recheck.Nicod.Ded (p ⋏ q ⋏ r) → Recheck.Nicod.Ded (Recheck.Nicod.I p r)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {p q r : Recheck.Nicod.Form}, Recheck.Nicod.Ded (p.stroke (q.stroke r)) → Recheck.Nicod.Ded (Recheck.Nicod.I p r)
~~~

</details>

## S14

`Recheck.Nicod.twisted`　[Lean 声明与证明](../checks/Nicod.lean#L107) · [原条 2676](../entries/09-Russell.md#2676)

任给 p、q、r、s，从 p ⋏ (q ⋏ r) 到「(s ⋏ q) 蕴涵 (p ⋏ s)」的整个蕴涵式可证。

**范围**　第 38 页 S′。此处不再要求事先有 P 的证明。

~~~text
∀ (p q r s : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.A p q r) (Recheck.Nicod.B p q s))
~~~

## S15

`Recheck.Nicod.straight`　[Lean 声明与证明](../checks/Nicod.lean#L111) · [原条 2676](../entries/09-Russell.md#2676)

任给 q、s、u，令 A 为 (q ⋏ s) ⋏ u，B 为 (s ⋏ q) ⋏ u，则笔画式 N(A) ⋏ B 可证。

**范围**　第 38 页 a、b。以两次 S′ 和换位来理顺 S′ 中倒着的项。

~~~text
∀ (q s u : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.N ((q ⋏ s) ⋏ u) ⋏ (s ⋏ q) ⋏ u)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (q s u : Recheck.Nicod.Form), Recheck.Nicod.Ded ((Recheck.Nicod.N ((q.stroke s).stroke u)).stroke ((s.stroke q).stroke u))
~~~

</details>

## S16

`Recheck.Nicod.syll`　[Lean 声明与证明](../checks/Nicod.lean#L118) · [原条 2676](../entries/09-Russell.md#2676)

任给 p、q、r、s，从 p ⋏ (q ⋏ r) 到「(q ⋏ s) 蕴涵 (p ⋏ s)」的整个蕴涵式可证。

**范围**　去掉原来 s、q 的倒序。r 任取，后式只用 q。

~~~text
∀ (p q r s : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.A p q r) (Recheck.Nicod.I (q ⋏ s) (p ⋏ s)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q r s : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.A p q r) (Recheck.Nicod.I (q.stroke s) (p.stroke s)))
~~~

</details>

## S17

`Recheck.Nicod.chain`　[Lean 声明与证明](../checks/Nicod.lean#L126) · [原条 2675](../entries/09-Russell.md#2675)

任给 p、q、r，整个式子「若 p 蕴涵 q，则若 q 蕴涵 r 就有 p 蕴涵 r」可证。

**范围**　把第三项换成 q，末项换成 r 与自身的笔画式。这里还保留蕴涵和析取在本语言中各自的展开。

~~~text
∀ (p q r : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I p q) (Recheck.Nicod.I (Recheck.Nicod.I q r) (Recheck.Nicod.I p r)))
~~~

## S18

`Recheck.Nicod.compose`　[Lean 声明与证明](../checks/Nicod.lean#L130) · [原条 2660](../entries/09-Russell.md#2660)

若从 x 到 y 和从 y 到 z 的蕴涵式都可证，则从 x 到 z 的蕴涵式也可证。

**范围**　不是直接借用 Lean 函数复合。

~~~text
∀ {x y z : Recheck.Nicod.Form}, Recheck.Nicod.Ded (Recheck.Nicod.I x y) → Recheck.Nicod.Ded (Recheck.Nicod.I y z) → Recheck.Nicod.Ded (Recheck.Nicod.I x z)
~~~

## S19

`Recheck.Nicod.lemmaL`　[Lean 声明与证明](../checks/Nicod.lean#L134) · [原条 2676](../entries/09-Russell.md#2676)

任给 q 和 p，整个蕴涵式「若 q，则 (q ⋏ p) ⋏ p」可证。

**范围**　第 38–39 页引理 L。把 L 从「q 蕴涵 L」中取出需要第二段和收缩。

~~~text
∀ (q p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I q ((q ⋏ p) ⋏ p))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (q p : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I q ((q.stroke p).stroke p))
~~~

</details>

## S20

`Recheck.Nicod.association`　[Lean 声明与证明](../checks/Nicod.lean#L147) · [原条 2673](../entries/09-Russell.md#2673)

p 蕴涵 q 与 r 的笔画式，由此可换得 q 蕴涵 p 与 r 的笔画式。

**范围**　第 39 页正式给出的 Association，两边共用 r。第 36 页提纲右边印作 s，不能独立另取。

~~~text
∀ (p q r : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I p (q ⋏ r)) (Recheck.Nicod.I q (p ⋏ r)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q r : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I p (q.stroke r)) (Recheck.Nicod.I q (p.stroke r)))
~~~

</details>

## S21

`Recheck.Nicod.second`　[Lean 声明与证明](../checks/Nicod.lean#L153) · [原条 2676](../entries/09-Russell.md#2676)

对任意 p、q，蕴涵式「若 q，则 p 或 q」可证。

**范围**　第 37 页。添加式中用 p 的否定替换那个任取的式。

~~~text
∀ (p q : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I q (Recheck.Nicod.O p q))
~~~

## S22

`Recheck.Nicod.third`　[Lean 声明与证明](../checks/Nicod.lean#L156) · [原条 2676](../entries/09-Russell.md#2676)

任给 p、q，蕴涵式「若 p 或 q，则 q 或 p」可证。

**范围**　代入两个否定式。颠倒式在语法上还得单独给出。

~~~text
∀ (p q : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O p q) (Recheck.Nicod.O q p))
~~~

## S23

`Recheck.Nicod.fourth`　[Lean 声明与证明](../checks/Nicod.lean#L159) · [原条 2673](../entries/09-Russell.md#2673)

对任意 p、q、r，整个蕴涵式「若 p 或（q 或 r），则 q 或（p 或 r）」可证。

**范围**　第 39 页。三处都用相应的否定式，末项仍然同一。

~~~text
∀ (p q r : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O p (Recheck.Nicod.O q r)) (Recheck.Nicod.O q (Recheck.Nicod.O p r)))
~~~

## S24

`Recheck.Nicod.fifth`　[Lean 声明与证明](../checks/Nicod.lean#L163) · [原条 2674](../entries/09-Russell.md#2674)

任取 p、q、r，整个蕴涵式「若 q 蕴涵 r，则 (p 或 q) 蕴涵 (p 或 r)」可证。

**范围**　第 39 页 Summation。第一项代入否定，后两项在中间式中各重复。

~~~text
∀ (p q r : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I q r) (Recheck.Nicod.I (Recheck.Nicod.O p q) (Recheck.Nicod.O p r)))
~~~

## S25

`Recheck.Nicod.outline`　[Lean 声明与证明](../checks/Nicod.lean#L168) · [原条 2673](../entries/09-Russell.md#2673)

提纲里的末字若另取变量 s，那个式不由这套规则推出。

**范围**　第 36 页顶行。四个位置分别取真、真、假、真时，前件真而后件假。

~~~text
¬Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I (Recheck.Nicod.Form.letter 0) (Recheck.Nicod.Form.letter 1 ⋏ Recheck.Nicod.Form.letter 2)) (Recheck.Nicod.I (Recheck.Nicod.Form.letter 1) (Recheck.Nicod.Form.letter 0 ⋏ Recheck.Nicod.Form.letter 3)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
Not (Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I (Recheck.Nicod.Form.letter 0) ((Recheck.Nicod.Form.letter 1).stroke (Recheck.Nicod.Form.letter 2))) (Recheck.Nicod.I (Recheck.Nicod.Form.letter 1) ((Recheck.Nicod.Form.letter 0).stroke (Recheck.Nicod.Form.letter 3)))))
~~~

</details>

## S26

`Recheck.Nicod.definingI`　[Lean 声明与证明](../checks/Nicod.lean#L175) · [原条 2676](../entries/09-Russell.md#2676)

罗素和尼科德对蕴涵的两种定义能互推。

**范围**　第 39 页。左边直接由两种笔画嵌套，右边先否定再作析取，含有另一个双重否定。

~~~text
∀ (p q : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I p q) (Recheck.Nicod.O (Recheck.Nicod.N p) q)) ∧ Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O (Recheck.Nicod.N p) q) (Recheck.Nicod.I p q))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Recheck.Nicod.Form), And (Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.I p q) (Recheck.Nicod.O (Recheck.Nicod.N p) q))) (Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O (Recheck.Nicod.N p) q) (Recheck.Nicod.I p q)))
~~~

</details>

## S27

`Recheck.Nicod.against`　[Lean 声明与证明](../checks/Nicod.lean#L181) · [原条 2659](../entries/09-Russell.md#2659)

蕴涵已知时，在笔画式任一侧把后件换回前件，原式蕴涵所得式。

**范围**　第 39 页下至第 40 页。两侧要分别用到三段式及排列，未预设语法对称。

~~~text
∀ {x y : Recheck.Nicod.Form}, Recheck.Nicod.Ded (Recheck.Nicod.I x y) → ∀ (r : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (y ⋏ r) (x ⋏ r)) ∧ Recheck.Nicod.Ded (Recheck.Nicod.I (r ⋏ y) (r ⋏ x))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x y : Recheck.Nicod.Form}, Recheck.Nicod.Ded (Recheck.Nicod.I x y) → ∀ (r : Recheck.Nicod.Form), And (Recheck.Nicod.Ded (Recheck.Nicod.I (y.stroke r) (x.stroke r))) (Recheck.Nicod.Ded (Recheck.Nicod.I (r.stroke y) (r.stroke x)))
~~~

</details>

## S28

`Recheck.Nicod.definingBar`　[Lean 声明与证明](../checks/Nicod.lean#L187) · [原条 2659](../entries/09-Russell.md#2659)

原始笔画同「否定前项或否定后项」在系统内双向可推。

**范围**　第 39–40 页。先各处理一侧，再用三段式。没有让两个公式成为同一个字串。

~~~text
∀ (p q : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (p ⋏ q) (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q))) ∧ Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q)) (p ⋏ q))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Recheck.Nicod.Form), And (Recheck.Nicod.Ded (Recheck.Nicod.I (p.stroke q) (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q)))) (Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q)) (p.stroke q)))
~~~

</details>

## S29

`Recheck.Nicod.opposite`　[Lean 声明与证明](../checks/Nicod.lean#L193) · [原条 2659](../entries/09-Russell.md#2659)

若已有从一式到另一式的蕴涵，也能推出后二者否定间的逆向蕴涵。

**范围**　在同一笔画的两侧依次使用上条换项规则。

~~~text
∀ {x y : Recheck.Nicod.Form}, Recheck.Nicod.Ded (Recheck.Nicod.I x y) → Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.N y) (Recheck.Nicod.N x))
~~~

## S30

`Recheck.Nicod.definingC`　[Lean 声明与证明](../checks/Nicod.lean#L197) · [原条 2659](../entries/09-Russell.md#2659)

用原始笔画定义的合取与「非（非 p 或非 q）」双向可推。

**范围**　第 40 页。把笔画的两条蕴涵分别逆否。

~~~text
∀ (p q : Recheck.Nicod.Form), Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.C p q) (Recheck.Nicod.N (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q)))) ∧ Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.N (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q))) (Recheck.Nicod.C p q))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Recheck.Nicod.Form), And (Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.C p q) (Recheck.Nicod.N (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q))))) (Recheck.Nicod.Ded (Recheck.Nicod.I (Recheck.Nicod.N (Recheck.Nicod.O (Recheck.Nicod.N p) (Recheck.Nicod.N q))) (Recheck.Nicod.C p q)))
~~~

</details>

## S31

`Recheck.Nicod.justOne`　[Lean 声明与证明](../checks/Nicod.lean#L214) · [原条 2676](../entries/09-Russell.md#2676)

若从恰好一串固定的字出发，只准用规则 II，那就只能得到它本身。

**范围**　这是删掉代入后的对照。它不会把只印出一个式的作者解释成有意禁用代入。

~~~text
∀ {x : Recheck.Nicod.Form}, Recheck.Nicod.Literal x ↔ x = Recheck.Nicod.printed
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x : Recheck.Nicod.Form}, Iff (Recheck.Nicod.Literal x) (@Eq Recheck.Nicod.Form x Recheck.Nicod.printed)
~~~

</details>

## S32

`Recheck.Nicod.explicitIff`　[Lean 声明与证明](../checks/Nicod.lean#L222) · [原条 2676](../entries/09-Russell.md#2676)

逐次明写统一代入，从固定印式可推的恰为原图式演绎可推的。

**范围**　代入一个式时，同一字母在各处代同一式。反方向依赖 substitute。

~~~text
∀ {x : Recheck.Nicod.Form}, Recheck.Nicod.Explicit x ↔ Recheck.Nicod.Ded x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {x : Recheck.Nicod.Form}, Iff (Recheck.Nicod.Explicit x) (Recheck.Nicod.Ded x)
~~~

</details>

## S33

`Recheck.Nicod.separates`　[Lean 声明与证明](../checks/Nicod.lean#L242) · [原条 2676](../entries/09-Russell.md#2676)

第零个字母对自身的蕴涵式，按明许代入的 Explicit 读法可得，按 Literal 的字面读法不可得。

**范围**　图式允许任意代入时可推。从只准用规则 II 的固定印式推不出来。

~~~text
Recheck.Nicod.Explicit (Recheck.Nicod.I (Recheck.Nicod.Form.letter 0) (Recheck.Nicod.Form.letter 0)) ∧ ¬Recheck.Nicod.Literal (Recheck.Nicod.I (Recheck.Nicod.Form.letter 0) (Recheck.Nicod.Form.letter 0))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (Recheck.Nicod.Explicit (Recheck.Nicod.I (Recheck.Nicod.Form.letter 0) (Recheck.Nicod.Form.letter 0))) (Not (Recheck.Nicod.Literal (Recheck.Nicod.I (Recheck.Nicod.Form.letter 0) (Recheck.Nicod.Form.letter 0))))
~~~

</details>
