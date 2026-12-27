# 卡尔纳普　把外延记号译回去　·　ExtensionSigns

[校记与原典位置](../ExtensionSigns.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/ExtensionSigns.lean)

## S1

`Recheck.ExtensionSigns.membership`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L52) · [原条 3210](../entries/11-Carnap.md#3210)

若每个外延记号按 r 和 s 取得的谓词逐项同真，则任取准许的 x，对每个类式做归属检验的两种译文都同真。

**范围**　类式用基本记号、取补、交和并递归构成。这个引理只需每处替换都满足同外延要求。

~~~text
∀ {M L X : Type} {r s : M → L} {v : L → X → Prop}, Recheck.ExtensionSigns.SameRange v r s → ∀ (x : X) (a : Recheck.ExtensionSigns.Classes M), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.test r x a) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.test s x a)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L X : Type} {r s : M → L} {v : L → X → Prop}, @Recheck.ExtensionSigns.SameRange M L X v r s → ∀ (x : X) (a : Recheck.ExtensionSigns.Classes M), Iff (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.test M L X r x a)) (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.test M L X s x a))
~~~

</details>

## S2

`Recheck.ExtensionSigns.general`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L61) · [原条 3210](../entries/11-Carnap.md#3210)

任取记号的译法 r 和类式 a、b，包含句的译文成立当且仅当每个通过 a 的归属检验的准许论元也通过 b 的检验。

**范围**　此处依 §32 把 ⊂ 读作一般蕴涵，容许两个谓词同外延。

~~~text
∀ {M L X : Type} (v : L → X → Prop) (r : M → L) (a b : Recheck.ExtensionSigns.Classes M), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate r (Recheck.ExtensionSigns.Sentence.included a b)) ↔ ∀ (x : X), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.test r x a) → Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.test r x b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L X : Type} (v : L → X → Prop) (r : M → L) (a b : Recheck.ExtensionSigns.Classes M), Iff (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.translate M L X r (@Recheck.ExtensionSigns.Sentence.included X M a b))) (∀ (x : X), @Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.test M L X r x a) → @Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.test M L X r x b))
~~~

</details>

## S3

`Recheck.ExtensionSigns.invariant`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L66) · [原条 3210](../entries/11-Carnap.md#3210)

若 r、s 为每个记号选的谓词逐项同真，则每个句子的两种译文在 v 下同真。

**范围**　可用句式为归属、包含及其合取和否定。证明对句式递归，未先给外延记号单独的指称。

~~~text
∀ {M L X : Type} {r s : M → L} {v : L → X → Prop}, Recheck.ExtensionSigns.SameRange v r s → ∀ (p : Recheck.ExtensionSigns.Sentence X M), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate r p) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate s p)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L X : Type} {r s : M → L} {v : L → X → Prop}, @Recheck.ExtensionSigns.SameRange M L X v r s → ∀ (p : Recheck.ExtensionSigns.Sentence X M), Iff (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.translate M L X r p)) (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.translate M L X s p))
~~~

</details>

## S4

`Recheck.ExtensionSigns.exactCondition`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L77) · [原条 3210](../entries/11-Carnap.md#3210)

对固定的 v、r、s，所有句子的两种译文同真，当且仅当每个记号在两种译法中所得谓词逐项同真。

**范围**　必要方向只需每个基本归属句都在可用句式内。这是对所列语法的反推。

~~~text
∀ {M L X : Type} (v : L → X → Prop) (r s : M → L), (∀ (p : Recheck.ExtensionSigns.Sentence X M), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate r p) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate s p)) ↔ Recheck.ExtensionSigns.SameRange v r s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L X : Type} (v : L → X → Prop) (r s : M → L), Iff (∀ (p : Recheck.ExtensionSigns.Sentence X M), Iff (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.translate M L X r p)) (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.translate M L X s p))) (@Recheck.ExtensionSigns.SameRange M L X v r s)
~~~

</details>

## S5

`Recheck.ExtensionSigns.reflexive`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L82) · [原条 3210](../entries/11-Carnap.md#3210)

对任意解释 v 和译法 r，把任一类式 a 放在包含号两端，所得句子的译文总成立。

**范围**　用同一个类检验包含号是否暗中加入真包含。

~~~text
∀ {M L X : Type} (v : L → X → Prop) (r : M → L) (a : Recheck.ExtensionSigns.Classes M), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate r (Recheck.ExtensionSigns.Sentence.included a a))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L X : Type} (v : L → X → Prop) (r : M → L) (a : Recheck.ExtensionSigns.Classes M), @Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.translate M L X r (@Recheck.ExtensionSigns.Sentence.included X M a a))
~~~

</details>

## S6

`Recheck.ExtensionSigns.sphere`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L91) · [原条 3207](../entries/11-Carnap.md#3207)

给定准入条件、论元域内的谓词解释 v 和译法 r，若类式 a 的归属检验在域内逐项满足排中律，则任取大域中的 x，x 属于 a 与其补类之并当且仅当 x 准许代入。

**范围**　§33 第 44 页。准入条件外的项不能作检验。排中条件只对准入后这一个类式的检验提出。

~~~text
∀ {M L U : Type} {ok : U → Prop} (v : L → Subtype ok → Prop) (r : M → L) (a : Recheck.ExtensionSigns.Classes M), (∀ (y : Subtype ok), Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.test r y a) ∨ ¬Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.test r y a)) → ∀ (x : U), Recheck.ExtensionSigns.admitted v r (a.join a.compl) x ↔ ok x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L U : Type} {ok : U → Prop} (v : L → @Subtype U ok → Prop) (r : M → L) (a : Recheck.ExtensionSigns.Classes M), (∀ (y : @Subtype U ok), Or (@Recheck.ExtensionSigns.holds L (@Subtype U ok) v (@Recheck.ExtensionSigns.test M L (@Subtype U ok) r y a)) (Not (@Recheck.ExtensionSigns.holds L (@Subtype U ok) v (@Recheck.ExtensionSigns.test M L (@Subtype U ok) r y a)))) → ∀ (x : U), Iff (@Recheck.ExtensionSigns.admitted M L U ok v r (@Recheck.ExtensionSigns.Classes.join M a (@Recheck.ExtensionSigns.Classes.compl M a)) x) (ok x)
~~~

</details>

## S7

`Recheck.ExtensionSigns.outside`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L97) · [原条 3207](../entries/11-Carnap.md#3207)

若 x 不准代入，任给域内的解释 v、译法 r 和类式 a，x 既不以准许的论元身份属于 a，也不以此身份属于 a 的补类。

**范围**　结论否定的是存在一项准入证明使归属检验成立。句中的谓词没有在域外取假。

~~~text
∀ {M L U : Type} {ok : U → Prop} (v : L → Subtype ok → Prop) (r : M → L) (a : Recheck.ExtensionSigns.Classes M) (x : U), ¬ok x → ¬Recheck.ExtensionSigns.admitted v r a x ∧ ¬Recheck.ExtensionSigns.admitted v r a.compl x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {M L U : Type} {ok : U → Prop} (v : L → @Subtype U ok → Prop) (r : M → L) (a : Recheck.ExtensionSigns.Classes M) (x : U), Not (ok x) → And (Not (@Recheck.ExtensionSigns.admitted M L U ok v r a x)) (Not (@Recheck.ExtensionSigns.admitted M L U ok v r (@Recheck.ExtensionSigns.Classes.compl M a) x))
~~~

</details>

## S8

`Recheck.ExtensionSigns.threeVersions`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L114) · [原条 3210](../entries/11-Carnap.md#3210)

用「人」「有理性的动物」「无羽的两足动物」分别译唯一的记号 me 时，d ε me 分别译成相应谓词直接用于 d 的式子。

**范围**　三项等式只按语法展开，不要求谓词恰好适用于同一批对象。

~~~text
∀ {X : Type} (d : X), Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) (Recheck.ExtensionSigns.exampleOf d) = Recheck.ExtensionSigns.Plain.pred Recheck.ExtensionSigns.Word.human d ∧ Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.rationalAnimal) (Recheck.ExtensionSigns.exampleOf d) = Recheck.ExtensionSigns.Plain.pred Recheck.ExtensionSigns.Word.rationalAnimal d ∧ Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) (Recheck.ExtensionSigns.exampleOf d) = Recheck.ExtensionSigns.Plain.pred Recheck.ExtensionSigns.Word.featherlessBiped d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (d : X), And (@Eq (Recheck.ExtensionSigns.Plain X Recheck.ExtensionSigns.Word) (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) (@Recheck.ExtensionSigns.exampleOf X d)) (@Recheck.ExtensionSigns.Plain.pred X Recheck.ExtensionSigns.Word Recheck.ExtensionSigns.Word.human d)) (And (@Eq (Recheck.ExtensionSigns.Plain X Recheck.ExtensionSigns.Word) (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.rationalAnimal) (@Recheck.ExtensionSigns.exampleOf X d)) (@Recheck.ExtensionSigns.Plain.pred X Recheck.ExtensionSigns.Word Recheck.ExtensionSigns.Word.rationalAnimal d)) (@Eq (Recheck.ExtensionSigns.Plain X Recheck.ExtensionSigns.Word) (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) (@Recheck.ExtensionSigns.exampleOf X d)) (@Recheck.ExtensionSigns.Plain.pred X Recheck.ExtensionSigns.Word Recheck.ExtensionSigns.Word.featherlessBiped d)))
~~~

</details>

## S9

`Recheck.ExtensionSigns.threeReadings`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L121) · [原条 3210](../entries/11-Carnap.md#3210)

任给词项解释，假定「人」逐项与「有理性的动物」等值，也逐项与「无羽的两足动物」等值。对每个只用 me 作基本记号的句子，按「人」翻译的句子与分别按另两个词翻译的句子真值相同。

**范围**　§33 明说为举例而假定。此处保留两项假定，不作生物学断言。

~~~text
∀ {X : Type} (v : Recheck.ExtensionSigns.Word → X → Prop), (∀ (x : X), v Recheck.ExtensionSigns.Word.human x ↔ v Recheck.ExtensionSigns.Word.rationalAnimal x) → (∀ (x : X), v Recheck.ExtensionSigns.Word.human x ↔ v Recheck.ExtensionSigns.Word.featherlessBiped x) → ∀ (p : Recheck.ExtensionSigns.Sentence X Recheck.ExtensionSigns.Mark), (Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.rationalAnimal) p)) ∧ (Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) p))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (v : Recheck.ExtensionSigns.Word → X → Prop), (∀ (x : X), Iff (v Recheck.ExtensionSigns.Word.human x) (v Recheck.ExtensionSigns.Word.rationalAnimal x)) → (∀ (x : X), Iff (v Recheck.ExtensionSigns.Word.human x) (v Recheck.ExtensionSigns.Word.featherlessBiped x)) → ∀ (p : Recheck.ExtensionSigns.Sentence X Recheck.ExtensionSigns.Mark), And (Iff (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p)) (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.rationalAnimal) p))) (Iff (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) p)) (@Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) p)))
~~~

</details>

## S10

`Recheck.ExtensionSigns.different`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L129) · [原条 3210](../entries/11-Carnap.md#3210)

给定 d，把同一句 d ε me 分别用「人」与「无羽的两足动物」回译，所得两个式子不相等。

**范围**　检验的是式子的字面身份。两种谓词满足同外延假定时，字面差异仍在。

~~~text
∀ {X : Type} (d : X), Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) (Recheck.ExtensionSigns.exampleOf d) ≠ Recheck.ExtensionSigns.translate (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) (Recheck.ExtensionSigns.exampleOf d)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (d : X), @Ne (Recheck.ExtensionSigns.Plain X Recheck.ExtensionSigns.Word) (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.human) (@Recheck.ExtensionSigns.exampleOf X d)) (@Recheck.ExtensionSigns.translate Recheck.ExtensionSigns.Mark Recheck.ExtensionSigns.Word X (Recheck.ExtensionSigns.fromWord Recheck.ExtensionSigns.Word.featherlessBiped) (@Recheck.ExtensionSigns.exampleOf X d))
~~~

</details>

## S11

`Recheck.ExtensionSigns.separateChoices`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L141) · [原条 3210](../entries/11-Carnap.md#3210)

若 a 与 c、b 与 d 各自适用于完全相同的论元，则从 a 到 b 的一般蕴涵成立，当且仅当从 c 到 d 的一般蕴涵成立。

**范围**　只换一端时，另一端取原谓词。即便两边原是同一谓词，也可在两处各选一个同外延的替代词。

~~~text
∀ {L X : Type} (v : L → X → Prop) (a b c d : L), (∀ (x : X), v a x ↔ v c x) → (∀ (x : X), v b x ↔ v d x) → (Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.implication a b) ↔ Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.implication c d))
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {L X : Type} (v : L → X → Prop) (a b c d : L), (∀ (x : X), Iff (v a x) (v c x)) → (∀ (x : X), Iff (v b x) (v d x)) → Iff (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.implication L X a b)) (@Recheck.ExtensionSigns.holds L X v (@Recheck.ExtensionSigns.implication L X c d))
~~~

</details>

## S12

`Recheck.ExtensionSigns.twoPlaces`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L148) · [原条 3210](../entries/11-Carnap.md#3210)

若每项是人当且仅当它是有理性的动物，且每项是人当且仅当它是无羽的两足动物，则每个有理性的动物都是无羽的两足动物。

**范围**　把 me ⊂ me 两处分别还原。这里的论元只取同一论域 X 中的项。

~~~text
∀ {X : Type} (v : Recheck.ExtensionSigns.Word → X → Prop), (∀ (x : X), v Recheck.ExtensionSigns.Word.human x ↔ v Recheck.ExtensionSigns.Word.rationalAnimal x) → (∀ (x : X), v Recheck.ExtensionSigns.Word.human x ↔ v Recheck.ExtensionSigns.Word.featherlessBiped x) → Recheck.ExtensionSigns.holds v (Recheck.ExtensionSigns.implication Recheck.ExtensionSigns.Word.rationalAnimal Recheck.ExtensionSigns.Word.featherlessBiped)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (v : Recheck.ExtensionSigns.Word → X → Prop), (∀ (x : X), Iff (v Recheck.ExtensionSigns.Word.human x) (v Recheck.ExtensionSigns.Word.rationalAnimal x)) → (∀ (x : X), Iff (v Recheck.ExtensionSigns.Word.human x) (v Recheck.ExtensionSigns.Word.featherlessBiped x)) → @Recheck.ExtensionSigns.holds Recheck.ExtensionSigns.Word X v (@Recheck.ExtensionSigns.implication Recheck.ExtensionSigns.Word X Recheck.ExtensionSigns.Word.rationalAnimal Recheck.ExtensionSigns.Word.featherlessBiped)
~~~

</details>

## S13

`Recheck.ExtensionSigns.Whole.atMostOne`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L166)

假定只要两整体各有一种分解使部分逐项相同，两整体便相同。若类 k 分别对应整体 w 和 z，便有 w 等于 z。

**范围**　第 49 页。对应指某次分解所得的部分逐项恰为该类的元素。没有保证每个类都有相应整体。

~~~text
∀ {X W I : Type} {pieces : W → I → X → Prop}, Recheck.ExtensionSigns.Whole.sameParts pieces → ∀ {k : X → Prop} {w z : W}, Recheck.ExtensionSigns.Whole.corresponds pieces k w → Recheck.ExtensionSigns.Whole.corresponds pieces k z → w = z
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X W I : Type} {pieces : W → I → X → Prop}, @Recheck.ExtensionSigns.Whole.sameParts X W I pieces → ∀ {k : X → Prop} {w z : W}, @Recheck.ExtensionSigns.Whole.corresponds X W I pieces k w → @Recheck.ExtensionSigns.Whole.corresponds X W I pieces k z → @Eq W w z
~~~

</details>

## S14

`Recheck.ExtensionSigns.Whole.noTwo`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L190)

三种分解所得的类两两都有成员上的差别，并且同一对象表示的类必有相同成员。在这些条件下，若按 i 与 j 所得的类都表示这只狗，则 i 和 j 相同。

**范围**　以共同的比较域 U 写出假设的同一性。只要求这三类的表示保留成员上的区别。

~~~text
∀ {X U : Type} {view : Recheck.ExtensionSigns.Whole.Cut → X → Prop} {asObject : (X → Prop) → U} {dog : U}, Recheck.ExtensionSigns.Whole.diverse view → Recheck.ExtensionSigns.Whole.distinguishes view asObject → ∀ {i j : Recheck.ExtensionSigns.Whole.Cut}, Recheck.ExtensionSigns.Whole.Identity view asObject dog i → Recheck.ExtensionSigns.Whole.Identity view asObject dog j → i = j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X U : Type} {view : Recheck.ExtensionSigns.Whole.Cut → X → Prop} {asObject : (X → Prop) → U} {dog : U}, @Recheck.ExtensionSigns.Whole.diverse X view → @Recheck.ExtensionSigns.Whole.distinguishes X U view asObject → ∀ {i j : Recheck.ExtensionSigns.Whole.Cut}, @Recheck.ExtensionSigns.Whole.Identity X U view asObject dog i → @Recheck.ExtensionSigns.Whole.Identity X U view asObject dog j → @Eq Recheck.ExtensionSigns.Whole.Cut i j
~~~

</details>

## S15

`Recheck.ExtensionSigns.Whole.notAll`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L198)

若三种分解所得的类两两都有成员上的差别，且同一对象表示的类必有相同成员，那么对任意给定的狗，三类的表示不可能全都等于它。

**范围**　第 50 页例子。仅取肢体、细胞两种分解就足以证明。

~~~text
∀ {X U : Type} {view : Recheck.ExtensionSigns.Whole.Cut → X → Prop} {asObject : (X → Prop) → U}, Recheck.ExtensionSigns.Whole.diverse view → Recheck.ExtensionSigns.Whole.distinguishes view asObject → ∀ (dog : U), ¬∀ (i : Recheck.ExtensionSigns.Whole.Cut), Recheck.ExtensionSigns.Whole.Identity view asObject dog i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X U : Type} {view : Recheck.ExtensionSigns.Whole.Cut → X → Prop} {asObject : (X → Prop) → U}, @Recheck.ExtensionSigns.Whole.diverse X view → @Recheck.ExtensionSigns.Whole.distinguishes X U view asObject → ∀ (dog : U), Not (∀ (i : Recheck.ExtensionSigns.Whole.Cut), @Recheck.ExtensionSigns.Whole.Identity X U view asObject dog i)
~~~

</details>

## S16

`Recheck.ExtensionSigns.Whole.none`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L208)

假定三种分解所得的类两两有成员差别，同一对象表示的类有相同成员，且任何一类的表示等于这只狗都蕴涵另外各类也如此。则无论取哪一种分解，所得类的表示都不等于这只狗。

**范围**　这里把各分解在逻辑上同等用于一次同一性判断的条件写成 alike。这是对末句所用推理的解释。

~~~text
∀ {X U : Type} {view : Recheck.ExtensionSigns.Whole.Cut → X → Prop} {asObject : (X → Prop) → U} {dog : U}, Recheck.ExtensionSigns.Whole.diverse view → Recheck.ExtensionSigns.Whole.distinguishes view asObject → Recheck.ExtensionSigns.Whole.alike view asObject dog → ∀ (i : Recheck.ExtensionSigns.Whole.Cut), ¬Recheck.ExtensionSigns.Whole.Identity view asObject dog i
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X U : Type} {view : Recheck.ExtensionSigns.Whole.Cut → X → Prop} {asObject : (X → Prop) → U} {dog : U}, @Recheck.ExtensionSigns.Whole.diverse X view → @Recheck.ExtensionSigns.Whole.distinguishes X U view asObject → @Recheck.ExtensionSigns.Whole.alike X U view asObject dog → ∀ (i : Recheck.ExtensionSigns.Whole.Cut), Not (@Recheck.ExtensionSigns.Whole.Identity X U view asObject dog i)
~~~

</details>

## S17

`Recheck.ExtensionSigns.Whole.oneCandidate`　[Lean 声明与证明](../checks/ExtensionSigns.lean#L214)

用三个分解标记各自的单元素类作三种分解的结果，按原类本身表示，比较对象取肢体标记的单元素类。三类两两有成员差别，表示保留成员区别，第一类恰和比较对象相同，同一性判断不能随分解任意转移。

**范围**　这个有限例仅检验 §37 末句中同等条件的作用，三个标记代替了实际的部分。

~~~text
Recheck.ExtensionSigns.Whole.diverse Recheck.ExtensionSigns.Whole.singlePart ∧ Recheck.ExtensionSigns.Whole.distinguishes Recheck.ExtensionSigns.Whole.singlePart id ∧ Recheck.ExtensionSigns.Whole.Identity Recheck.ExtensionSigns.Whole.singlePart id (Recheck.ExtensionSigns.Whole.singlePart Recheck.ExtensionSigns.Whole.Cut.limbs) Recheck.ExtensionSigns.Whole.Cut.limbs ∧ ¬Recheck.ExtensionSigns.Whole.alike Recheck.ExtensionSigns.Whole.singlePart id (Recheck.ExtensionSigns.Whole.singlePart Recheck.ExtensionSigns.Whole.Cut.limbs)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (@Recheck.ExtensionSigns.Whole.diverse Recheck.ExtensionSigns.Whole.Cut Recheck.ExtensionSigns.Whole.singlePart) (And (@Recheck.ExtensionSigns.Whole.distinguishes Recheck.ExtensionSigns.Whole.Cut (Recheck.ExtensionSigns.Whole.Cut → Prop) Recheck.ExtensionSigns.Whole.singlePart (@id (Recheck.ExtensionSigns.Whole.Cut → Prop))) (And (@Recheck.ExtensionSigns.Whole.Identity Recheck.ExtensionSigns.Whole.Cut (Recheck.ExtensionSigns.Whole.Cut → Prop) Recheck.ExtensionSigns.Whole.singlePart (@id (Recheck.ExtensionSigns.Whole.Cut → Prop)) (Recheck.ExtensionSigns.Whole.singlePart Recheck.ExtensionSigns.Whole.Cut.limbs) Recheck.ExtensionSigns.Whole.Cut.limbs) (Not (@Recheck.ExtensionSigns.Whole.alike Recheck.ExtensionSigns.Whole.Cut (Recheck.ExtensionSigns.Whole.Cut → Prop) Recheck.ExtensionSigns.Whole.singlePart (@id (Recheck.ExtensionSigns.Whole.Cut → Prop)) (Recheck.ExtensionSigns.Whole.singlePart Recheck.ExtensionSigns.Whole.Cut.limbs)))))
~~~

</details>
