# 《逻辑哲学论》　字母、真值根据和连线的几处异文　·　Tractatus

[校记与原典位置](../Tractatus.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Tractatus.lean)

## S1

`Recheck.Tractatus.necessaryOnly`　[Lean 声明与证明](../checks/Tractatus.lean#L16)

若对每种赋值，语句有意义都要求 q 真，而至少有一种赋值使 q 不真，则至少有一种赋值使语句没有意义。

**范围**　从必要条件的一处落空得到见证。

~~~text
∀ {A : Type} (hasSense : (A → Bool) → Prop) (q : PhilosophyLean.Wittgenstein.Formula A), (∀ (v : A → Bool), hasSense v → PhilosophyLean.Wittgenstein.Ground q v) → (∃ (v : A → Bool), ¬PhilosophyLean.Wittgenstein.Ground q v) → ∃ (v : A → Bool), ¬hasSense v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (hasSense : (A → Bool) → Prop) (q : PhilosophyLean.Wittgenstein.Formula A), (∀ (v : A → Bool), hasSense v → @PhilosophyLean.Wittgenstein.Ground A q v) → (@Exists (A → Bool) fun (v : A → Bool) => Not (@PhilosophyLean.Wittgenstein.Ground A q v)) → @Exists (A → Bool) fun (v : A → Bool) => Not (hasSense v)
~~~

</details>

## S2

`Recheck.Tractatus.falseWithSense`　[Lean 声明与证明](../checks/Tractatus.lean#L23)

若在赋值 w 下，描述 q 不真，那么 q 与 p 的合取在 w 下为假。这一合取可真可假，恰在另有一种赋值使 q、p 都真的时候。

**范围**　2.0201、3.24，1922 年德文第 34、48 页。取关于复合物的一句肯定陈述，分析为描述 q 与关于成分的陈述 p 的合取。这里 q 已是句子的一个成分。

~~~text
∀ {A : Type} (q p : PhilosophyLean.Wittgenstein.Formula A) (w : A → Bool), ¬PhilosophyLean.Wittgenstein.Ground q w → PhilosophyLean.Wittgenstein.eval w (PhilosophyLean.Tractatus.both q p) = false ∧ (PhilosophyLean.Tractatus.Bipolar (PhilosophyLean.Tractatus.both q p) ↔ ∃ (u : A → Bool), PhilosophyLean.Wittgenstein.Ground q u ∧ PhilosophyLean.Wittgenstein.Ground p u)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (q p : PhilosophyLean.Wittgenstein.Formula A) (w : A → Bool), Not (@PhilosophyLean.Wittgenstein.Ground A q w) → And (@Eq Bool (@PhilosophyLean.Wittgenstein.eval A w (@PhilosophyLean.Tractatus.both A q p)) false) (Iff (@PhilosophyLean.Tractatus.Bipolar A (@PhilosophyLean.Tractatus.both A q p)) (@Exists (A → Bool) fun (u : A → Bool) => And (@PhilosophyLean.Wittgenstein.Ground A q u) (@PhilosophyLean.Wittgenstein.Ground A p u)))
~~~

</details>

## S3

`Recheck.Tractatus.determinedByUsed`　[Lean 声明与证明](../checks/Tractatus.lean#L37)

对任一公式，若两份赋值在它用到的每个原子上相同，则算出的真值相同。

**范围**　只要求所用原子一致，不要求两份赋值处处相同。

~~~text
∀ {I : Type} (p : PhilosophyLean.Wittgenstein.Formula I) (v w : I → Bool), (∀ (i : I), i ∈ Recheck.Tractatus.used p → v i = w i) → PhilosophyLean.Wittgenstein.eval v p = PhilosophyLean.Wittgenstein.eval w p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (p : PhilosophyLean.Wittgenstein.Formula I) (v w : I → Bool), (∀ (i : I), @Membership.mem I (List I) (@List.instMembership I) i (@Recheck.Tractatus.used I p) → @Eq Bool (v i) (w i)) → @Eq Bool (@PhilosophyLean.Wittgenstein.eval I v p) (@PhilosophyLean.Wittgenstein.eval I w p)
~~~

</details>

## S4

`Recheck.Tractatus.bitCheck`　[Lean 声明与证明](../checks/Tractatus.lean#L59)

按赋值 v 给原子 i 造出的核对式在 w 下为真，当且仅当 w 与 v 给 i 的值相同。

**范围**　v 给真时用该原子，给假时用它的否定。

~~~text
∀ {I : Type} (v w : I → Bool) (i : I), PhilosophyLean.Wittgenstein.Ground (Recheck.Tractatus.matchAt v i) w ↔ w i = v i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (v w : I → Bool) (i : I), Iff (@PhilosophyLean.Wittgenstein.Ground I (@Recheck.Tractatus.matchAt I v i) w) (@Eq Bool (w i) (v i))
~~~

</details>

## S5

`Recheck.Tractatus.together`　[Lean 声明与证明](../checks/Tractatus.lean#L63)

任取公式 p、q 和赋值 v，两式合取在 v 下为真，当且仅当 p、q 在 v 下都真。

**范围**　这里的合取由现有构式定义。

~~~text
∀ {I : Type} (p q : PhilosophyLean.Wittgenstein.Formula I) (v : I → Bool), PhilosophyLean.Wittgenstein.Ground (PhilosophyLean.Tractatus.both p q) v ↔ PhilosophyLean.Wittgenstein.Ground p v ∧ PhilosophyLean.Wittgenstein.Ground q v
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (p q : PhilosophyLean.Wittgenstein.Formula I) (v : I → Bool), Iff (@PhilosophyLean.Wittgenstein.Ground I (@PhilosophyLean.Tractatus.both I p q) v) (And (@PhilosophyLean.Wittgenstein.Ground I p v) (@PhilosophyLean.Wittgenstein.Ground I q v))
~~~

</details>

## S6

`Recheck.Tractatus.profileCheck`　[Lean 声明与证明](../checks/Tractatus.lean#L67)

按 v 检查指定的 i 和清单 js 所造的公式在 w 下为真，恰在 w 与 v 对 i 以及 js 所列每一项都取值相同时。

**范围**　即使清单为空，仍查 i。

~~~text
∀ {I : Type} (v w : I → Bool) (i : I) (js : List I), PhilosophyLean.Wittgenstein.Ground (Recheck.Tractatus.profile v i js) w ↔ w i = v i ∧ ∀ (j : I), j ∈ js → w j = v j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I : Type} (v w : I → Bool) (i : I) (js : List I), Iff (@PhilosophyLean.Wittgenstein.Ground I (@Recheck.Tractatus.profile I v i js) w) (And (@Eq Bool (w i) (v i)) (∀ (j : I), @Membership.mem I (List I) (@List.instMembership I) j js → @Eq Bool (w j) (v j)))
~~~

</details>

## S7

`Recheck.Tractatus.byFiniteMarks`　[Lean 声明与证明](../checks/Tractatus.lean#L76)

用各对象的二值特征作赋值。存在一个恰好选出 a 的公式，当且仅当能给出一个指标 i 和一份有限指标清单 js，使凡在 i 及清单各项都同 a 相符的对象必为 a。

**范围**　现有句法不含无原子的常式，故另外要求一个指标。

~~~text
∀ {I O : Type} (f : O → I → Bool) (a : O), (∃ (p : PhilosophyLean.Wittgenstein.Formula I), PhilosophyLean.TractatusReview.Singles (fun (o : O) => PhilosophyLean.Wittgenstein.Ground p (f o)) a) ↔ ∃ (i : I), ∃ (js : List I), ∀ (b : O), f b i = f a i → (∀ (j : I), j ∈ js → f b j = f a j) → b = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I O : Type} (f : O → I → Bool) (a : O), Iff (@Exists (PhilosophyLean.Wittgenstein.Formula I) fun (p : PhilosophyLean.Wittgenstein.Formula I) => @PhilosophyLean.TractatusReview.Singles O (fun (o : O) => @PhilosophyLean.Wittgenstein.Ground I p (f o)) a) (@Exists I fun (i : I) => @Exists (List I) fun (js : List I) => ∀ (b : O), @Eq Bool (f b i) (f a i) → (∀ (j : I), @Membership.mem I (List I) (@List.instMembership I) j js → @Eq Bool (f b j) (f a j)) → @Eq O b a)
~~~

</details>

## S8

`Recheck.Tractatus.shortlist`　[Lean 声明与证明](../checks/Tractatus.lean#L89)

若一份有限备选表中每个对象或等于 a，或至少有一项特征与 a 不同，就能选出一份有限指标清单，使表内对象只要在这些项上都与 a 相同便等于 a。

**范围**　结论只管给定备选表，指标可逐项挑出。

~~~text
∀ {I O : Type} (f : O → I → Bool) (a : O) (ls : List O), (∀ (b : O), b ∈ ls → b = a ∨ ∃ (i : I), f b i ≠ f a i) → ∃ (js : List I), ∀ (b : O), b ∈ ls → (∀ (j : I), j ∈ js → f b j = f a j) → b = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I O : Type} (f : O → I → Bool) (a : O) (ls : List O), (∀ (b : O), @Membership.mem O (List O) (@List.instMembership O) b ls → Or (@Eq O b a) (@Exists I fun (i : I) => @Ne Bool (f b i) (f a i))) → @Exists (List I) fun (js : List I) => ∀ (b : O), @Membership.mem O (List O) (@List.instMembership O) b ls → (∀ (j : I), @Membership.mem I (List I) (@List.instMembership I) j js → @Eq Bool (f b j) (f a j)) → @Eq O b a
~~~

</details>

## S9

`Recheck.Tractatus.finiteAlternatives`　[Lean 声明与证明](../checks/Tractatus.lean#L108)

在有可用指标的前提下，若一份有限表列出所有对象，又每个对象或等于 a 或有一项指标异于 a，就存在一个公式在对象的特征赋值中恰好选出 a。

**范围**　有限列举提供了上一条所需的备选范围。

~~~text
∀ {I O : Type} (f : O → I → Bool) (a : O), I → ∀ (ls : List O), (∀ (b : O), b ∈ ls) → (∀ (b : O), b = a ∨ ∃ (j : I), f b j ≠ f a j) → ∃ (p : PhilosophyLean.Wittgenstein.Formula I), PhilosophyLean.TractatusReview.Singles (fun (o : O) => PhilosophyLean.Wittgenstein.Ground p (f o)) a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I O : Type} (f : O → I → Bool) (a : O), I → ∀ (ls : List O), (∀ (b : O), @Membership.mem O (List O) (@List.instMembership O) b ls) → (∀ (b : O), Or (@Eq O b a) (@Exists I fun (j : I) => @Ne Bool (f b j) (f a j))) → @Exists (PhilosophyLean.Wittgenstein.Formula I) fun (p : PhilosophyLean.Wittgenstein.Formula I) => @PhilosophyLean.TractatusReview.Singles O (fun (o : O) => @PhilosophyLean.Wittgenstein.Ground I p (f o)) a
~~~

</details>

## S10

`Recheck.Tractatus.print1921`　[Lean 声明与证明](../checks/Tractatus.lean#L126)

设有获准的 g 在 u 处与 inner 同值。左项是对 inner 在 fx 处的值作 outer 检验。它与右边所写的存在式等价，当且仅当它与对 inner 在 u 处的值作 e 检验等价。

**范围**　按 1921 年印字留住 fx 和 u。存在式要求获准的 g 在 u 处既通过 e 又与 inner 同值。

~~~text
∀ {A K B : Type} (allowed : K → Prop) (app : K → A → B) (inner : K) (outer e : B → Prop) (fx u : A), (∃ (g : K), allowed g ∧ app g u = app inner u) → ((outer (app inner fx) ↔ Recheck.Tractatus.version allowed app e inner u) ↔ (outer (app inner fx) ↔ e (app inner u)))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A K B : Type} (allowed : K → Prop) (app : K → A → B) (inner : K) (outer e : B → Prop) (fx u : A), (@Exists K fun (g : K) => And (allowed g) (@Eq B (app g u) (app inner u))) → Iff (Iff (outer (app inner fx)) (@Recheck.Tractatus.version A K B allowed app e inner u)) (Iff (outer (app inner fx)) (e (app inner u)))
~~~

</details>

## S11

`Recheck.Tractatus.print1922`　[Lean 声明与证明](../checks/Tractatus.lean#L141)

若 inner 本身获准，则对它在 u 处的值作 outer 检验，等价于存在获准的 g，在 u 处与它同值且通过 outer。

**范围**　按 1922 年的读法统一自变量和谓词字母，可以取 inner 作见证。

~~~text
∀ {A K B : Type} (allowed : K → Prop) (app : K → A → B) (inner : K) (outer : B → Prop) (u : A), allowed inner → (outer (app inner u) ↔ Recheck.Tractatus.version allowed app outer inner u)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A K B : Type} (allowed : K → Prop) (app : K → A → B) (inner : K) (outer : B → Prop) (u : A), allowed inner → Iff (outer (app inner u)) (@Recheck.Tractatus.version A K B allowed app outer inner u)
~~~

</details>

## S12

`Recheck.Tractatus.threeReadings`　[Lean 声明与证明](../checks/Tractatus.lean#L147)

在二值恒等映射上，以真为输入、以结果为真作检验，左项为真。允许所有函数时，存在式若改用假输入或改检验结果为假，各自都不成立。若输入和检验都保持原样，只准用在真处给假的函数，存在式也不成立。

**范围**　三次各变一处，原先对恒等函数在真处的检验始终不变。

~~~text
let app := fun (g : Bool → Bool) => g; let all := fun (x : Bool → Bool) => True; let outer := fun (b : Bool) => b = true; (outer (app id true) ∧ ¬Recheck.Tractatus.version all app outer id false) ∧ (outer (app id true) ∧ ¬Recheck.Tractatus.version all app (fun (b : Bool) => b = false) id true) ∧ outer (app id true) ∧ ¬Recheck.Tractatus.version (fun (g : Bool → Bool) => g true = false) app outer id true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let app := fun (g : Bool → Bool) => g; let all := fun (x : Bool → Bool) => True; let outer := fun (b : Bool) => @Eq Bool b true; And (And (outer (app (@id Bool) true)) (Not (@Recheck.Tractatus.version Bool (Bool → Bool) Bool all app outer (@id Bool) false))) (And (And (outer (app (@id Bool) true)) (Not (@Recheck.Tractatus.version Bool (Bool → Bool) Bool all app (fun (b : Bool) => @Eq Bool b false) (@id Bool) true))) (And (outer (app (@id Bool) true)) (Not (@Recheck.Tractatus.version Bool (Bool → Bool) Bool (fun (g : Bool → Bool) => @Eq Bool (g true) false) app outer (@id Bool) true))))
~~~

</details>

## S13

`Recheck.Tractatus.fromOnePremise`　[Lean 声明与证明](../checks/Tractatus.lean#L168)

单以 q 为前提能推出 p，恰在每一个使 q 真的赋值都使 p 真时。

**范围**　included 的第一个参数是取真范围较小或相等的一方。

~~~text
∀ {A : Type} (p q : PhilosophyLean.Wittgenstein.Formula A), PhilosophyLean.Wittgenstein.Consequence [q] p ↔ Recheck.Tractatus.included q p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (p q : PhilosophyLean.Wittgenstein.Formula A), Iff (@PhilosophyLean.Wittgenstein.Consequence A (@List.cons (PhilosophyLean.Wittgenstein.Formula A) q (@List.nil (PhilosophyLean.Wittgenstein.Formula A))) p) (@Recheck.Tractatus.included A q p)
~~~

</details>

## S14

`Recheck.Tractatus.unequalDirections`　[Lean 声明与证明](../checks/Tractatus.lean#L171)

取 x、y 为标作假和真的两个原子，p 为二者合取，q 为 x。p 的真域包含于 q 的真域，从 q 却推不出 p。从 p 能推出 q，q 的真域却不包含于 p 的真域。

**范围**　两个原子的标签固定，赋值仍可变。

~~~text
let x := PhilosophyLean.Wittgenstein.Formula.atom false; let y := PhilosophyLean.Wittgenstein.Formula.atom true; let p := PhilosophyLean.Tractatus.both x y; let q := x; (Recheck.Tractatus.included p q ∧ ¬PhilosophyLean.Wittgenstein.Consequence [q] p) ∧ PhilosophyLean.Wittgenstein.Consequence [p] q ∧ ¬Recheck.Tractatus.included q p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let x := @PhilosophyLean.Wittgenstein.Formula.atom Bool false; let y := @PhilosophyLean.Wittgenstein.Formula.atom Bool true; let p := @PhilosophyLean.Tractatus.both Bool x y; let q := x; And (And (@Recheck.Tractatus.included Bool p q) (Not (@PhilosophyLean.Wittgenstein.Consequence Bool (@List.cons (PhilosophyLean.Wittgenstein.Formula Bool) q (@List.nil (PhilosophyLean.Wittgenstein.Formula Bool))) p))) (And (@PhilosophyLean.Wittgenstein.Consequence Bool (@List.cons (PhilosophyLean.Wittgenstein.Formula Bool) p (@List.nil (PhilosophyLean.Wittgenstein.Formula Bool))) q) (Not (@Recheck.Tractatus.included Bool q p)))
~~~

</details>

## S15

`Recheck.Tractatus.bothDirections`　[Lean 声明与证明](../checks/Tractatus.lean#L187)

任取两个公式，二者的真域相互包含，当且仅当它们在每一种赋值下真值相同。

**范围**　这里比较全部赋值，未要求两个式子的写法相同。

~~~text
∀ {A : Type} (p q : PhilosophyLean.Wittgenstein.Formula A), Recheck.Tractatus.included p q ∧ Recheck.Tractatus.included q p ↔ ∀ (w : A → Bool), PhilosophyLean.Wittgenstein.eval w p = PhilosophyLean.Wittgenstein.eval w q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (p q : PhilosophyLean.Wittgenstein.Formula A), Iff (And (@Recheck.Tractatus.included A p q) (@Recheck.Tractatus.included A q p)) (∀ (w : A → Bool), @Eq Bool (@PhilosophyLean.Wittgenstein.eval A w p) (@PhilosophyLean.Wittgenstein.eval A w q))
~~~

</details>

## S16

`Recheck.Tractatus.printedColumns`　[Lean 声明与证明](../checks/Tractatus.lean#L205)

依目录次序求每个公式的真值列，将真、假记为 W、F，所得清单与录入的德文印本各列相同。

**范围**　按 1922 年第 104 页的十六个字符串逐列核对。版面转录由编者负责。

~~~text
List.map (fun (p : PhilosophyLean.Wittgenstein.Formula Bool) => Recheck.Tractatus.encode (PhilosophyLean.TractatusTable.col p)) PhilosophyLean.TractatusTable.catalogue = Recheck.Tractatus.german
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Eq (List String) (@List.map (PhilosophyLean.Wittgenstein.Formula Bool) String (fun (p : PhilosophyLean.Wittgenstein.Formula Bool) => Recheck.Tractatus.encode (PhilosophyLean.TractatusTable.col p)) PhilosophyLean.TractatusTable.catalogue) Recheck.Tractatus.german
~~~

</details>

## S17

`Recheck.Tractatus.columnsRead`　[Lean 声明与证明](../checks/Tractatus.lean#L212)

任取两个二原子公式，逐行检查前列为真的位置后列是否也真，结果为真当且仅当前一公式的真域包含于后一公式的真域。

**范围**　把二原子的全部四行列出，使列比较和量化到所有赋值相接。

~~~text
∀ (p q : PhilosophyLean.Wittgenstein.Formula Bool), Recheck.Tractatus.subset (PhilosophyLean.TractatusTable.col p) (PhilosophyLean.TractatusTable.col q) = true ↔ Recheck.Tractatus.included p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : PhilosophyLean.Wittgenstein.Formula Bool), Iff (@Eq Bool (Recheck.Tractatus.subset (PhilosophyLean.TractatusTable.col p) (PhilosophyLean.TractatusTable.col q)) true) (@Recheck.Tractatus.included Bool p q)
~~~

</details>

## S18

`Recheck.Tractatus.counts`　[Lean 声明与证明](../checks/Tractatus.lean#L239)

对表中各列组成的有序对，双向包含有 16 对，只按正向包含有 65 对，只按反向包含有 65 对，两个方向都不包含有 110 对。

**范围**　一列与自身配成一对也计入。

~~~text
(Recheck.Tractatus.pairsWith fun (a b : Bool) => a && b) = 16 ∧ (Recheck.Tractatus.pairsWith fun (a b : Bool) => a && !b) = 65 ∧ (Recheck.Tractatus.pairsWith fun (a b : Bool) => !a && b) = 65 ∧ (Recheck.Tractatus.pairsWith fun (a b : Bool) => !a && !b) = 110
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Eq Nat (Recheck.Tractatus.pairsWith fun (a b : Bool) => and a b) 16) (And (@Eq Nat (Recheck.Tractatus.pairsWith fun (a b : Bool) => and a (not b)) 65) (And (@Eq Nat (Recheck.Tractatus.pairsWith fun (a b : Bool) => and (not a) b) 65) (@Eq Nat (Recheck.Tractatus.pairsWith fun (a b : Bool) => and (not a) (not b)) 110)))
~~~

</details>

## S19

`Recheck.Tractatus.noCommonGrounds`　[Lean 声明与证明](../checks/Tractatus.lean#L247)

若在一切赋值下 r 真都使 s 不真，则对任一赋值清单，r 与 s 的合取为真的次数是零。

**范围**　对清单没有列全或不重复的要求。

~~~text
∀ {A : Type} (r s : PhilosophyLean.Wittgenstein.Formula A), (∀ (v : A → Bool), PhilosophyLean.Wittgenstein.Ground r v → ¬PhilosophyLean.Wittgenstein.Ground s v) → ∀ (vs : List (A → Bool)), PhilosophyLean.Tractatus.countTrue (PhilosophyLean.Tractatus.both r s) vs = 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (r s : PhilosophyLean.Wittgenstein.Formula A), (∀ (v : A → Bool), @PhilosophyLean.Wittgenstein.Ground A r v → Not (@PhilosophyLean.Wittgenstein.Ground A s v)) → ∀ (vs : List (A → Bool)), @Eq Nat (@PhilosophyLean.Tractatus.countTrue A (@PhilosophyLean.Tractatus.both A r s) vs) 0
~~~

</details>

## S20

`Recheck.Tractatus.plusHits`　[Lean 声明与证明](../checks/Tractatus.lean#L270)

对任意二值检验，拼接两份清单后的命中次数等于两份清单各自命中次数之和。

**范围**　同一项若再次列出仍再数一次。

~~~text
∀ {A : Type} (f : A → Bool) (xs ys : List A), Recheck.Tractatus.hits f (xs ++ ys) = Recheck.Tractatus.hits f xs + Recheck.Tractatus.hits f ys
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (f : A → Bool) (xs ys : List A), @Eq Nat (@Recheck.Tractatus.hits A f (@HAppend.hAppend (List A) (List A) (List A) (@instHAppendOfAppend (List A) (@List.instAppend A)) xs ys)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Recheck.Tractatus.hits A f xs) (@Recheck.Tractatus.hits A f ys))
~~~

</details>

## S21

`Recheck.Tractatus.productHits`　[Lean 声明与证明](../checks/Tractatus.lean#L278)

两份清单逐项交叉配对。第一项通过 r 且第二项通过 s 的对数，等于第一份通过 r 的次数乘第二份通过 s 的次数。

**范围**　每个第一项都配上同样一份第二项清单。

~~~text
∀ {A B : Type} (r : A → Bool) (s : B → Bool) (xs : List A) (ys : List B), Recheck.Tractatus.hits (fun (z : A × B) => r z.fst && s z.snd) (Recheck.Tractatus.grid xs ys) = Recheck.Tractatus.hits r xs * Recheck.Tractatus.hits s ys
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (r : A → Bool) (s : B → Bool) (xs : List A) (ys : List B), @Eq Nat (@Recheck.Tractatus.hits (Prod A B) (fun (z : Prod A B) => and (r (@Prod.fst A B z)) (s (@Prod.snd A B z))) (@Recheck.Tractatus.grid A B xs ys)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Recheck.Tractatus.hits A r xs) (@Recheck.Tractatus.hits B s ys))
~~~

</details>

## S22

`Recheck.Tractatus.givenRows`　[Lean 声明与证明](../checks/Tractatus.lean#L292)

两份清单逐项交叉配对，只看第一项是否通过 r，合格对数等于第一份通过 r 的次数乘第二份的长度。

**范围**　分母所数的配对只受第一项限制。

~~~text
∀ {A B : Type} (r : A → Bool) (xs : List A) (ys : List B), Recheck.Tractatus.hits (fun (z : A × B) => r z.fst) (Recheck.Tractatus.grid xs ys) = Recheck.Tractatus.hits r xs * ys.length
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (r : A → Bool) (xs : List A) (ys : List B), @Eq Nat (@Recheck.Tractatus.hits (Prod A B) (fun (z : Prod A B) => r (@Prod.fst A B z)) (@Recheck.Tractatus.grid A B xs ys)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Recheck.Tractatus.hits A r xs) (@List.length B ys))
~~~

</details>

## S23

`Recheck.Tractatus.halfExactly`　[Lean 声明与证明](../checks/Tractatus.lean#L300)

在两份清单的全部交叉配对中，若有第一项通过 r 的对，则在这些对中第二项通过 s 的恰占一半，当且仅当第二份清单本身通过 s 的恰占一半。

**范围**　正数前提保证条件行非空，等式中可以消去第一项通过 r 的次数。

~~~text
∀ {A B : Type} (r : A → Bool) (s : B → Bool) (xs : List A) (ys : List B), 0 < Recheck.Tractatus.hits (fun (z : A × B) => r z.fst) (Recheck.Tractatus.grid xs ys) → (2 * Recheck.Tractatus.hits (fun (z : A × B) => r z.fst && s z.snd) (Recheck.Tractatus.grid xs ys) = Recheck.Tractatus.hits (fun (z : A × B) => r z.fst) (Recheck.Tractatus.grid xs ys) ↔ 2 * Recheck.Tractatus.hits s ys = ys.length)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A B : Type} (r : A → Bool) (s : B → Bool) (xs : List A) (ys : List B), @LT.lt Nat instLTNat 0 (@Recheck.Tractatus.hits (Prod A B) (fun (z : Prod A B) => r (@Prod.fst A B z)) (@Recheck.Tractatus.grid A B xs ys)) → Iff (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@Recheck.Tractatus.hits (Prod A B) (fun (z : Prod A B) => and (r (@Prod.fst A B z)) (s (@Prod.snd A B z))) (@Recheck.Tractatus.grid A B xs ys))) (@Recheck.Tractatus.hits (Prod A B) (fun (z : Prod A B) => r (@Prod.fst A B z)) (@Recheck.Tractatus.grid A B xs ys))) (@Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@Recheck.Tractatus.hits B s ys)) (@List.length B ys))
~~~

</details>

## S24

`Recheck.Tractatus.reversedCondition`　[Lean 声明与证明](../checks/Tractatus.lean#L314)

在三个原子的八行赋值中，取 r 为第一项，s 为后两项的析取。s 与 r 合取真三行，s 真六行。r 与 s 合取真三行，r 真四行。

**范围**　交换给定项和所求项时，分子相同，分母有别。

~~~text
let r := PhilosophyLean.Wittgenstein.Formula.atom PhilosophyLean.Tractatus.Three.first; let s := (PhilosophyLean.Wittgenstein.Formula.atom PhilosophyLean.Tractatus.Three.second).disj (PhilosophyLean.Wittgenstein.Formula.atom PhilosophyLean.Tractatus.Three.third); PhilosophyLean.Tractatus.countTrue (PhilosophyLean.Tractatus.both s r) PhilosophyLean.Tractatus.tripleRows = 3 ∧ PhilosophyLean.Tractatus.countTrue s PhilosophyLean.Tractatus.tripleRows = 6 ∧ PhilosophyLean.Tractatus.countTrue (PhilosophyLean.Tractatus.both r s) PhilosophyLean.Tractatus.tripleRows = 3 ∧ PhilosophyLean.Tractatus.countTrue r PhilosophyLean.Tractatus.tripleRows = 4
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let r := @PhilosophyLean.Wittgenstein.Formula.atom PhilosophyLean.Tractatus.Three PhilosophyLean.Tractatus.Three.first; let s := @PhilosophyLean.Wittgenstein.Formula.disj PhilosophyLean.Tractatus.Three (@PhilosophyLean.Wittgenstein.Formula.atom PhilosophyLean.Tractatus.Three PhilosophyLean.Tractatus.Three.second) (@PhilosophyLean.Wittgenstein.Formula.atom PhilosophyLean.Tractatus.Three PhilosophyLean.Tractatus.Three.third); And (@Eq Nat (@PhilosophyLean.Tractatus.countTrue PhilosophyLean.Tractatus.Three (@PhilosophyLean.Tractatus.both PhilosophyLean.Tractatus.Three s r) PhilosophyLean.Tractatus.tripleRows) 3) (And (@Eq Nat (@PhilosophyLean.Tractatus.countTrue PhilosophyLean.Tractatus.Three s PhilosophyLean.Tractatus.tripleRows) 6) (And (@Eq Nat (@PhilosophyLean.Tractatus.countTrue PhilosophyLean.Tractatus.Three (@PhilosophyLean.Tractatus.both PhilosophyLean.Tractatus.Three r s) PhilosophyLean.Tractatus.tripleRows) 3) (@Eq Nat (@PhilosophyLean.Tractatus.countTrue PhilosophyLean.Tractatus.Three r PhilosophyLean.Tractatus.tripleRows) 4)))
~~~

</details>

## S25

`Recheck.Tractatus.pairedColours`　[Lean 声明与证明](../checks/Tractatus.lean#L322)

若一次变换总翻转是否为白的判定，则任一清单后接它逐项变换所得的清单，白项数的两倍都等于总长度。

**范围**　可取空清单。这里只数配好的情形，没有限制实际抽取的记录。

~~~text
∀ {A : Type} (white : A → Bool) (swap : A → A), (∀ (x : A), white (swap x) = !white x) → ∀ (xs : List A), 2 * Recheck.Tractatus.hits white (xs ++ List.map swap xs) = (xs ++ List.map swap xs).length
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (white : A → Bool) (swap : A → A), (∀ (x : A), @Eq Bool (white (swap x)) (not (white x))) → ∀ (xs : List A), @Eq Nat (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) 2 (@Recheck.Tractatus.hits A white (@HAppend.hAppend (List A) (List A) (List A) (@instHAppendOfAppend (List A) (@List.instAppend A)) xs (@List.map A A swap xs)))) (@List.length A (@HAppend.hAppend (List A) (List A) (List A) (@instHAppendOfAppend (List A) (@List.instAppend A)) xs (@List.map A A swap xs)))
~~~

</details>

## S26

`Recheck.Tractatus.draws`　[Lean 声明与证明](../checks/Tractatus.lean#L332)

任给自然数 n，连列 n 个真值真，命中次数为 n。连列 n 个真值假，命中次数为零。

**范围**　允许空记录，用实际序列同配对的可能情形对读。

~~~text
∀ (n : Nat), Recheck.Tractatus.hits id (List.replicate n true) = n ∧ Recheck.Tractatus.hits id (List.replicate n false) = 0
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), And (@Eq Nat (@Recheck.Tractatus.hits Bool (@id Bool) (@List.replicate Bool n true)) n) (@Eq Nat (@Recheck.Tractatus.hits Bool (@id Bool) (@List.replicate Bool n false)) 0)
~~~

</details>

## S27

`Recheck.Tractatus.refinement`　[Lean 声明与证明](../checks/Tractatus.lean#L345)

在原子相等可判定的条件下，凡两种赋值对大词表能写成的全部公式都同值时，也对小词表的全部公式同值，恰在小词表中每个名称都有大词表中的名称和它指向同一原子时。

**范围**　两个词表按名称映到原子的范围比较，允许几个名称指向同一原子。

~~~text
∀ {A I K : Type} [inst : DecidableEq A] (small : I → A) (large : K → A), (∀ (v w : A → Bool), Recheck.Tractatus.agree large v w → Recheck.Tractatus.agree small v w) ↔ ∀ (i : I), ∃ (j : K), large j = small i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A I K : Type} [inst : DecidableEq A] (small : I → A) (large : K → A), Iff (∀ (v w : A → Bool), @Recheck.Tractatus.agree A K large v w → @Recheck.Tractatus.agree A I small v w) (∀ (i : I), @Exists K fun (j : K) => @Eq A (large j) (small i))
~~~

</details>

## S28

`Recheck.Tractatus.focus`　[Lean 声明与证明](../checks/Tractatus.lean#L370)

用假标记第一人和第一种语言。若两人都只懂第一种语言，它是第一人唯一懂的语言，第一人却非唯一懂它的人。若只有第一人懂语言而他两种都懂，他是唯一懂第一种语言的人，第一种却非他唯一懂的语言。

**范围**　在简单的语言知识关系中分别限定说话者与所懂的语言。

~~~text
let eachReadsFirst := fun (x l : Bool) => l = false; let oneReadsBoth := fun (s x : Bool) => s = false; (Recheck.Tractatus.soleLanguage eachReadsFirst false false ∧ ¬Recheck.Tractatus.soleSpeaker eachReadsFirst false false) ∧ Recheck.Tractatus.soleSpeaker oneReadsBoth false false ∧ ¬Recheck.Tractatus.soleLanguage oneReadsBoth false false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let eachReadsFirst := fun (x l : Bool) => @Eq Bool l false; let oneReadsBoth := fun (s x : Bool) => @Eq Bool s false; And (And (@Recheck.Tractatus.soleLanguage Bool Bool eachReadsFirst false false) (Not (@Recheck.Tractatus.soleSpeaker Bool Bool eachReadsFirst false false))) (And (@Recheck.Tractatus.soleSpeaker Bool Bool oneReadsBoth false false) (Not (@Recheck.Tractatus.soleLanguage Bool Bool oneReadsBoth false false)))
~~~

</details>

## S29

`Recheck.Tractatus.bareParenthesis`　[Lean 声明与证明](../checks/Tractatus.lean#L378)

让两人都懂两种语言。第一人懂第一种语言，它却非他唯一懂的语言，他也非唯一懂它的人。

**范围**　只留下括号里的肯定关系，两个唯一条件就都能失败。

~~~text
let all := fun (x x : Bool) => True; all false false ∧ ¬Recheck.Tractatus.soleLanguage all false false ∧ ¬Recheck.Tractatus.soleSpeaker all false false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
let all := fun (x x : Bool) => True; And (all false false) (And (Not (@Recheck.Tractatus.soleLanguage Bool Bool all false false)) (Not (@Recheck.Tractatus.soleSpeaker Bool Bool all false false)))
~~~

</details>

## S30

`Recheck.Tractatus.readLines`　[Lean 声明与证明](../checks/Tractatus.lean#L398)

任给 p、q 两真值，1921 年首式读作 p 且非 q，1922 年首式读作非 p 或 q。按 q、p 次序取值的末图，等于 1921 年首式的否定，也等于 1922 年首式。

**范围**　式中以布尔值代入。印字和图中左右位置的核对应回到校记。

~~~text
∀ (p q : Bool), Recheck.Tractatus.first1921 p q = (p && !q) ∧ Recheck.Tractatus.first1922 p q = (!p || q) ∧ Recheck.Tractatus.lastDiagram q p = !Recheck.Tractatus.first1921 p q ∧ Recheck.Tractatus.lastDiagram q p = Recheck.Tractatus.first1922 p q
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p q : Bool), And (@Eq Bool (Recheck.Tractatus.first1921 p q) (and p (not q))) (And (@Eq Bool (Recheck.Tractatus.first1922 p q) (or (not p) q)) (And (@Eq Bool (Recheck.Tractatus.lastDiagram q p) (not (Recheck.Tractatus.first1921 p q))) (@Eq Bool (Recheck.Tractatus.lastDiagram q p) (Recheck.Tractatus.first1922 p q))))
~~~

</details>

## S31

`Recheck.Tractatus.substitute`　[Lean 声明与证明](../checks/Tractatus.lean#L404)

两个输入均取同一个真值 p 时，1921 年首式为假，1922 年首式与末图均为真。

**范围**　同一项在两个位置重复，不再任意组合输入。

~~~text
∀ (p : Bool), Recheck.Tractatus.first1921 p p = false ∧ Recheck.Tractatus.first1922 p p = true ∧ Recheck.Tractatus.lastDiagram p p = true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (p : Bool), And (@Eq Bool (Recheck.Tractatus.first1921 p p) false) (And (@Eq Bool (Recheck.Tractatus.first1922 p p) true) (@Eq Bool (Recheck.Tractatus.lastDiagram p p) true))
~~~

</details>

## S32

`Recheck.Tractatus.diagramFormula`　[Lean 声明与证明](../checks/Tractatus.lean#L409)

任给公式 p、q 和赋值，记相应真值为 x、y。p 且非 q 的值等于 1921 年首式在 x、y 上的值。该合取的否定等于 1922 年首式在 x、y 上的值。非 q 与 p 合取再取否定，等于末图在 y、x 上的值。

**范围**　允许代入的两个式子共用原子，始终在同一赋值下求值。

~~~text
∀ {A : Type} (p q : PhilosophyLean.Wittgenstein.Formula A) (w : A → Bool), let x := PhilosophyLean.Wittgenstein.eval w p; let y := PhilosophyLean.Wittgenstein.eval w q; PhilosophyLean.Wittgenstein.eval w (PhilosophyLean.Tractatus.both p q.neg) = Recheck.Tractatus.first1921 x y ∧ PhilosophyLean.Wittgenstein.eval w (PhilosophyLean.Tractatus.both p q.neg).neg = Recheck.Tractatus.first1922 x y ∧ PhilosophyLean.Wittgenstein.eval w (PhilosophyLean.Tractatus.both q.neg p).neg = Recheck.Tractatus.lastDiagram y x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (p q : PhilosophyLean.Wittgenstein.Formula A) (w : A → Bool), let x := @PhilosophyLean.Wittgenstein.eval A w p; let y := @PhilosophyLean.Wittgenstein.eval A w q; And (@Eq Bool (@PhilosophyLean.Wittgenstein.eval A w (@PhilosophyLean.Tractatus.both A p (@PhilosophyLean.Wittgenstein.Formula.neg A q))) (Recheck.Tractatus.first1921 x y)) (And (@Eq Bool (@PhilosophyLean.Wittgenstein.eval A w (@PhilosophyLean.Wittgenstein.Formula.neg A (@PhilosophyLean.Tractatus.both A p (@PhilosophyLean.Wittgenstein.Formula.neg A q)))) (Recheck.Tractatus.first1922 x y)) (@Eq Bool (@PhilosophyLean.Wittgenstein.eval A w (@PhilosophyLean.Wittgenstein.Formula.neg A (@PhilosophyLean.Tractatus.both A (@PhilosophyLean.Wittgenstein.Formula.neg A q) p))) (Recheck.Tractatus.lastDiagram y x)))
~~~

</details>
