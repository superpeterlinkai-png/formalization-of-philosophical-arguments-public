# 《道德经》　万物的生成、百姓的生活与王弼的读法　·　DaodejingStudy

[校记与原典位置](../DaodejingStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/DaodejingStudy.lean)

## S1

`Recheck.DaodejingStudy.twoUses`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L12)

任凭各处怎样填空，只要甲用途所需的空处都留着，乙用途所需的也都留着，当且仅当乙所需的每一处也是甲所需的。

**范围**　按第十一章分别指定毂、器、室的一种用途。若只空出甲所需的地方，便可反查乙的要求。

~~~text
∀ {K S : Type} (need : K → S → Prop) (a b : K), (∀ (free : S → Prop), Recheck.DaodejingStudy.roomFor need free a → Recheck.DaodejingStudy.roomFor need free b) ↔ ∀ (s : S), need b s → need a s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {K S : Type} (need : K → S → Prop) (a b : K), Iff (∀ (free : S → Prop), @Recheck.DaodejingStudy.roomFor K S need free a → @Recheck.DaodejingStudy.roomFor K S need free b) (∀ (s : S), need b s → need a s)
~~~

</details>

## S2

`Recheck.DaodejingStudy.otherOpening`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L21)

可以取两个位置、一项用途，有地方空着，这项用途也确有须空着的地方，却仍未把它所需的地方全留空。

**范围**　把空处和所需之处取在不同位置即可。毂的轴孔、器的中空各有所在。

~~~text
∃ (need : Unit → Bool → Prop), ∃ (free : Bool → Prop), (∃ (s : Bool), free s) ∧ (∃ (s : Bool), need () s) ∧ ¬Recheck.DaodejingStudy.roomFor need free ()
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Bool → Prop) fun (need : Unit → Bool → Prop) => @Exists (Bool → Prop) fun (free : Bool → Prop) => And (@Exists Bool fun (s : Bool) => free s) (And (@Exists Bool fun (s : Bool) => need Unit.unit s) (Not (@Recheck.DaodejingStudy.roomFor Unit Bool need free Unit.unit)))
~~~

</details>

## S3

`Recheck.DaodejingStudy.differentApplications`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L35)

「始」与「母」两处施用若所出相同而所称不同，就没有一个只凭所出便能在两处都给对称谓的办法。

**范围**　循第一章注「所施不可同」展开。单用同一个输入，不能同时读出两个不同称谓。

~~~text
∀ {X N : Type} (fromWhat : Recheck.DaodejingStudy.Office → X) (called : Recheck.DaodejingStudy.Office → N), fromWhat Recheck.DaodejingStudy.Office.outset = fromWhat Recheck.DaodejingStudy.Office.nurture → called Recheck.DaodejingStudy.Office.outset ≠ called Recheck.DaodejingStudy.Office.nurture → ¬∃ (which : X → N), ∀ (j : Recheck.DaodejingStudy.Office), called j = which (fromWhat j)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X N : Type} (fromWhat : Recheck.DaodejingStudy.Office → X) (called : Recheck.DaodejingStudy.Office → N), @Eq X (fromWhat Recheck.DaodejingStudy.Office.outset) (fromWhat Recheck.DaodejingStudy.Office.nurture) → @Ne N (called Recheck.DaodejingStudy.Office.outset) (called Recheck.DaodejingStudy.Office.nurture) → Not (@Exists (X → N) fun (which : X → N) => ∀ (j : Recheck.DaodejingStudy.Office), @Eq N (called j) (which (fromWhat j)))
~~~

</details>

## S4

`Recheck.DaodejingStudy.nameAtWork`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L44)

任给两处的所出与所称，总可以按所出连同施用之处，逐处给出相应称谓。

**范围**　仅凭施用之别查表就已经够用。此处没有规定所出也必须影响结果。

~~~text
∀ {X N : Type} (fromWhat : Recheck.DaodejingStudy.Office → X) (called : Recheck.DaodejingStudy.Office → N), ∃ (f : X → Recheck.DaodejingStudy.Office → N), ∀ (j : Recheck.DaodejingStudy.Office), called j = f (fromWhat j) j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X N : Type} (fromWhat : Recheck.DaodejingStudy.Office → X) (called : Recheck.DaodejingStudy.Office → N), @Exists (X → Recheck.DaodejingStudy.Office → N) fun (f : X → Recheck.DaodejingStudy.Office → N) => ∀ (j : Recheck.DaodejingStudy.Office), @Eq N (called j) (f (fromWhat j) j)
~~~

</details>

## S5

`Recheck.DaodejingStudy.titleAndForm`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L50)

若凡可名者都有形，所论者无形而字之曰道，则它没有这样的名，却有所字。于是有字便有名并非普遍成立。

**范围**　依据第二十五章注文分别记录依形定名和取字。所论者本身就是检验通则的例子。

~~~text
∀ {X N : Type} (shaped : X → Prop) (names styles : X → N → Prop) (d : X) (tao : N), (∀ (x : X) (n : N), names x n → shaped x) → ¬shaped d → styles d tao → (¬∃ (n : N), names d n) ∧ (∃ (n : N), styles d n) ∧ ¬∀ (x : X), (∃ (n : N), styles x n) → ∃ (n : N), names x n
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X N : Type} (shaped : X → Prop) (names styles : X → N → Prop) (d : X) (tao : N), (∀ (x : X) (n : N), names x n → shaped x) → Not (shaped d) → styles d tao → And (Not (@Exists N fun (n : N) => names d n)) (And (@Exists N fun (n : N) => styles d n) (Not (∀ (x : X), (@Exists N fun (n : N) => styles x n) → @Exists N fun (n : N) => names x n)))
~~~

</details>

## S6

`Recheck.DaodejingStudy.traceBack`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L70)

同一物由成溯形、由形溯畜、由畜溯生，每一步都有相应的所由关系，便可逐步从成追溯到生。

**范围**　按第五十一章注「推而极之」接起三步。追溯始终以这一物为准。

~~~text
∀ {X : Type} (via : X → Recheck.DaodejingStudy.Work → Recheck.DaodejingStudy.Work → Prop) (x : X), via x Recheck.DaodejingStudy.Work.finish Recheck.DaodejingStudy.Work.shape → via x Recheck.DaodejingStudy.Work.shape Recheck.DaodejingStudy.Work.nourish → via x Recheck.DaodejingStudy.Work.nourish Recheck.DaodejingStudy.Work.begin → Recheck.DaodejingStudy.ByWay via x Recheck.DaodejingStudy.Work.finish Recheck.DaodejingStudy.Work.begin
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (via : X → Recheck.DaodejingStudy.Work → Recheck.DaodejingStudy.Work → Prop) (x : X), via x Recheck.DaodejingStudy.Work.finish Recheck.DaodejingStudy.Work.shape → via x Recheck.DaodejingStudy.Work.shape Recheck.DaodejingStudy.Work.nourish → via x Recheck.DaodejingStudy.Work.nourish Recheck.DaodejingStudy.Work.begin → @Recheck.DaodejingStudy.ByWay X via x Recheck.DaodejingStudy.Work.finish Recheck.DaodejingStudy.Work.begin
~~~

</details>

## S7

`Recheck.DaodejingStudy.precedenceAlone`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L79)

可以只取一物，让生、畜、形、成的时刻严格相继，却没有一条循所由从成回到生的路径。

**范围**　设时间有序而未给任何所由关系，便能分别检验这两层材料。

~~~text
∃ (t : Unit → Recheck.DaodejingStudy.Work → Nat), ∃ (via : Unit → Recheck.DaodejingStudy.Work → Recheck.DaodejingStudy.Work → Prop), Recheck.DaodejingStudy.orderOf t ∧ ¬Recheck.DaodejingStudy.ByWay via () Recheck.DaodejingStudy.Work.finish Recheck.DaodejingStudy.Work.begin
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Recheck.DaodejingStudy.Work → Nat) fun (t : Unit → Recheck.DaodejingStudy.Work → Nat) => @Exists (Unit → Recheck.DaodejingStudy.Work → Recheck.DaodejingStudy.Work → Prop) fun (via : Unit → Recheck.DaodejingStudy.Work → Recheck.DaodejingStudy.Work → Prop) => And (@Recheck.DaodejingStudy.orderOf Unit t) (Not (@Recheck.DaodejingStudy.ByWay Unit via Unit.unit Recheck.DaodejingStudy.Work.finish Recheck.DaodejingStudy.Work.begin))
~~~

</details>

## S8

`Recheck.DaodejingStudy.separateRhythms`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L91)

可以取两物，各自都依生、畜、形、成严格相继，第一物却在第二物开始生以前已经成。

**范围**　物各有其先后。这里没有另定一个所有东西同时齐进的时刻表。

~~~text
∃ (t : Bool → Recheck.DaodejingStudy.Work → Nat), Recheck.DaodejingStudy.orderOf t ∧ t false Recheck.DaodejingStudy.Work.finish < t true Recheck.DaodejingStudy.Work.begin
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Recheck.DaodejingStudy.Work → Nat) fun (t : Bool → Recheck.DaodejingStudy.Work → Nat) => And (@Recheck.DaodejingStudy.orderOf Bool t) (@LT.lt Nat instLTNat (t false Recheck.DaodejingStudy.Work.finish) (t true Recheck.DaodejingStudy.Work.begin))
~~~

</details>

## S9

`Recheck.DaodejingStudy.employEach`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L109)

能给每人各派一件他能做的事，当且仅当每人都至少有一件自己能做的事。

**范围**　从各有其能到一份分派要逐人作选择。各人可以从事同一种事。

~~~text
∀ {P A : Type} (doable : P → A → Prop), (∃ (assignment : P → A), Recheck.DaodejingStudy.givenWork doable assignment) ↔ ∀ (p : P), ∃ (a : A), doable p a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P A : Type} (doable : P → A → Prop), Iff (@Exists (P → A) fun (assignment : P → A) => @Recheck.DaodejingStudy.givenWork P A doable assignment) (∀ (p : P), @Exists A fun (a : A) => doable p a)
~~~

</details>

## S10

`Recheck.DaodejingStudy.restrictingWork`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L121)

能在准许的事务内给每人分派力所能及的事，当且仅当每人至少有一件既能做又在准许范围内的事。

**范围**　两项条件须落在同一件事上。

~~~text
∀ {P A : Type} (doable : P → A → Prop) (permitted : A → Prop), Recheck.DaodejingStudy.allows doable permitted ↔ ∀ (p : P), ∃ (a : A), doable p a ∧ permitted a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P A : Type} (doable : P → A → Prop) (permitted : A → Prop), Iff (@Recheck.DaodejingStudy.allows P A doable permitted) (∀ (p : P), @Exists A fun (a : A) => And (doable p a) (permitted a))
~~~

</details>

## S11

`Recheck.DaodejingStudy.singleWork`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L131)

若只许派定某一件事 a，仍能人人各得所能，当且仅当人人都能做 a。

**范围**　可派范围缩到一项时，分派给每人的事都已定下。

~~~text
∀ {P A : Type} (doable : P → A → Prop) (a : A), (Recheck.DaodejingStudy.allows doable fun (b : A) => b = a) ↔ ∀ (p : P), doable p a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {P A : Type} (doable : P → A → Prop) (a : A), Iff (@Recheck.DaodejingStudy.allows P A doable fun (b : A) => @Eq A b a) (∀ (p : P), doable p a)
~~~

</details>

## S12

`Recheck.DaodejingStudy.ownAbility`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L137)

可设两人两事，按各人所能可以人人有事可做，却找不到任何一件事能在只派这一件的条件下仍让人人称任。

**范围**　令两人各能做不同的一项，便能逐一检验两种单项限制。

~~~text
∃ (doable : Bool → Bool → Prop), (∃ (g : Bool → Bool), Recheck.DaodejingStudy.givenWork doable g) ∧ ¬∃ (a : Bool), Recheck.DaodejingStudy.allows doable fun (b : Bool) => b = a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (doable : Bool → Bool → Prop) => And (@Exists (Bool → Bool) fun (g : Bool → Bool) => @Recheck.DaodejingStudy.givenWork Bool Bool doable g) (Not (@Exists Bool fun (a : Bool) => @Recheck.DaodejingStudy.allows Bool Bool doable fun (b : Bool) => @Eq Bool b a))
~~~

</details>

## S13

`Recheck.DaodejingStudy.withoutFame`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L148)

可以取两人两事，所任都在其能力以内，每个人都至少受任一事，而没有一人得到声名上的嘉显。

**范围**　把能、任、尚名分记，检验王注所写任其所能与显其名的关系。

~~~text
∃ (able : Bool → Bool → Prop), ∃ (hired : Bool → Bool → Prop), ∃ (honored : Bool → Prop), (∀ (p a : Bool), hired p a → able p a) ∧ (∀ (p : Bool), ∃ (a : Bool), hired p a) ∧ ∀ (p : Bool), ¬honored p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (able : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (hired : Bool → Bool → Prop) => @Exists (Bool → Prop) fun (honored : Bool → Prop) => And (∀ (p a : Bool), hired p a → able p a) (And (∀ (p : Bool), @Exists Bool fun (a : Bool) => hired p a) (∀ (p : Bool), Not (honored p)))
~~~

</details>

## S14

`Recheck.DaodejingStudy.eachDevice`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L159)

可以有两种防法都已为人得知，每一种都能找到相应的避法，却没有一种避法能通用于全部已知防法。

**范围**　一术一避足以构成这个例子，逐项的应对可以不同。

~~~text
∃ (known : Bool → Prop), ∃ (escapes : Bool → Bool → Prop), (∀ (d : Bool), known d) ∧ Recheck.DaodejingStudy.evadable known escapes ∧ ¬∃ (r : Bool), ∀ (d : Bool), known d → escapes d r
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Prop) fun (known : Bool → Prop) => @Exists (Bool → Bool → Prop) fun (escapes : Bool → Bool → Prop) => And (∀ (d : Bool), known d) (And (@Recheck.DaodejingStudy.evadable Bool Bool known escapes) (Not (@Exists Bool fun (r : Bool) => ∀ (d : Bool), known d → escapes d r)))
~~~

</details>

## S15

`Recheck.DaodejingStudy.oneByOne`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L172)

若每种已知防法各有避法，那么给出任一张只列已知防法的有限清单，就有一张避法单能逐项依次应对。

**范围**　清单可以有重复。每项都有相应避法即可，未给出事先预知下一术的能力。

~~~text
∀ {D R : Type} (known : D → Prop) (escapes : D → R → Prop), Recheck.DaodejingStudy.evadable known escapes → ∀ (ds : List D), (∀ (d : D), d ∈ ds → known d) → ∃ (rs : List R), Recheck.DaodejingStudy.Answers escapes ds rs
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {D R : Type} (known : D → Prop) (escapes : D → R → Prop), @Recheck.DaodejingStudy.evadable D R known escapes → ∀ (ds : List D), (∀ (d : D), @Membership.mem D (List D) (@List.instMembership D) d ds → known d) → @Exists (List R) fun (rs : List R) => @Recheck.DaodejingStudy.Answers D R escapes ds rs
~~~

</details>

## S16

`Recheck.DaodejingStudy.bothDirections`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L191)

任给大国 b、小国 s，约定大国下小国则小国附之，小国下大国则大国纳之。所有遵守这两条的依附和接纳关系都能使双方各得其所，当且仅当大国下小国、小国也下大国。

**范围**　「下」记录向对方所行的事。必要一向要求结论对所有合这两条的关系都成立。

~~~text
∀ {Country : Type} (low : Country → Country → Prop) (b s : Country), (∀ (join takeIn : Country → Country → Prop), (low b s → join s b) → (low s b → takeIn b s) → Recheck.DaodejingStudy.accepts join takeIn b s) ↔ low b s ∧ low s b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Country : Type} (low : Country → Country → Prop) (b s : Country), Iff (∀ (join takeIn : Country → Country → Prop), (low b s → join s b) → (low s b → takeIn b s) → @Recheck.DaodejingStudy.accepts Country join takeIn b s) (And (low b s) (low s b))
~~~

</details>

## S17

`Recheck.DaodejingStudy.noLowerRank`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L204)

任给大国和小国各自的数值位次，不能同时有大国位次严格低于小国、小国位次严格低于大国。

**范围**　用以检验把两次「下」都按同一固定等第理解的后果。

~~~text
∀ {Country : Type} (b s : Country) (rank : Country → Nat), ¬(rank b < rank s ∧ rank s < rank b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Country : Type} (b s : Country) (rank : Country → Nat), Not (And (@LT.lt Nat instLTNat (rank b) (rank s)) (@LT.lt Nat instLTNat (rank s) (rank b)))
~~~

</details>

## S18

`Recheck.DaodejingStudy.recordedResults`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L209)

可以设大小两国，保留大国下则小国附、小国下则大国纳两条条件，两项结果都已出现，双方却都没有向对方处下。

**范围**　两条条件各给出一条足以成事的途径。已记下的结果还可有别的来源。

~~~text
∃ (low : Bool → Bool → Prop), ∃ (join : Bool → Bool → Prop), ∃ (takeIn : Bool → Bool → Prop), (low true false → join false true) ∧ (low false true → takeIn true false) ∧ Recheck.DaodejingStudy.accepts join takeIn true false ∧ ¬low true false ∧ ¬low false true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (low : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (join : Bool → Bool → Prop) => @Exists (Bool → Bool → Prop) fun (takeIn : Bool → Bool → Prop) => And (low true false → join false true) (And (low false true → takeIn true false) (And (@Recheck.DaodejingStudy.accepts Bool join takeIn true false) (And (Not (low true false)) (Not (low false true)))))
~~~

</details>

## S19

`Recheck.DaodejingStudy.differentHosts`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L218)

取两国供依附、两国求依附，可以使每个小国都各有可附的大国，却没有一个大国可为所有小国共同所附。

**范围**　各取其所附者时，所取可以随小国而变。

~~~text
∃ (a : Bool → Bool → Prop), (∀ (s : Bool), ∃ (b : Bool), a b s) ∧ ¬∃ (b : Bool), ∀ (s : Bool), a b s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (a : Bool → Bool → Prop) => And (∀ (s : Bool), @Exists Bool fun (b : Bool) => a b s) (Not (@Exists Bool fun (b : Bool) => ∀ (s : Bool), a b s))
~~~

</details>

## S20

`Recheck.DaodejingStudy.manyNeighbors`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L226)

若对任一大小国的配对，都有大国处下则小国附之、小国处下则大国纳之，那么给定一大国，凡它对每个小国都处下、每个小国也各向它处下时，所有小国便都附它，它也一一接纳。

**范围**　把第六十一章的两条条件逐对代入，同一大国在各次代入中保持不变。

~~~text
∀ {B Small : Type} (down : B → Small → Prop) (defer join : Small → B → Prop) (takeIn : B → Small → Prop), (∀ (b : B) (s : Small), down b s → join s b) → (∀ (b : B) (s : Small), defer s b → takeIn b s) → ∀ (b : B), (∀ (s : Small), down b s) → (∀ (s : Small), defer s b) → ∀ (s : Small), join s b ∧ takeIn b s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {B Small : Type} (down : B → Small → Prop) (defer join : Small → B → Prop) (takeIn : B → Small → Prop), (∀ (b : B) (s : Small), down b s → join s b) → (∀ (b : B) (s : Small), defer s b → takeIn b s) → ∀ (b : B), (∀ (s : Small), down b s) → (∀ (s : Small), defer s b) → ∀ (s : Small), And (join s b) (takeIn b s)
~~~

</details>

## S21

`Recheck.DaodejingStudy.remainingHurt`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L238)

设每件已经和解的大怨都有人所受之伤未复，伤未复便留怨。若确有大怨已和且处置得当，就有处置得当、已经和解而仍有人留怨的事，因而并非凡处置得当且已和解便人人无余怨。

**范围**　分清对事情的处置和受伤者的恢复。给出的存在前提使两项判断可以在同一件事上查验。

~~~text
∀ {Case Person : Type} (large settled proper : Case → Prop) (hurt repair left : Case → Person → Prop), (∀ (c : Case), large c → settled c → ∃ (p : Person), hurt c p ∧ ¬repair c p) → (∀ (c : Case) (p : Person), hurt c p → ¬repair c p → left c p) → (∃ (c : Case), large c ∧ settled c ∧ proper c) → (∃ (c : Case), ∃ (p : Person), proper c ∧ settled c ∧ left c p) ∧ ¬∀ (c : Case), proper c → settled c → ∀ (p : Person), ¬left c p
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Case Person : Type} (large settled proper : Case → Prop) (hurt repair left : Case → Person → Prop), (∀ (c : Case), large c → settled c → @Exists Person fun (p : Person) => And (hurt c p) (Not (repair c p))) → (∀ (c : Case) (p : Person), hurt c p → Not (repair c p) → left c p) → (@Exists Case fun (c : Case) => And (large c) (And (settled c) (proper c))) → And (@Exists Case fun (c : Case) => @Exists Person fun (p : Person) => And (proper c) (And (settled c) (left c p))) (Not (∀ (c : Case), proper c → settled c → ∀ (p : Person), Not (left c p)))
~~~

</details>

## S22

`Recheck.DaodejingStudy.keepTally`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L252)

若每件大怨都至少有一处生怨的缘由未能防住，而谨守左契的事又能把所有这样的缘由逐一防住，则凡能这样谨守的事都不至于成为大怨。

**范围**　按王注「防怨之所由生」展开。先假设大怨已成，找出一处疏漏，就与逐一防住相抵。

~~~text
∀ {Case Origin : Type} (care : Case → Prop) (source checked : Case → Origin → Prop) (large : Case → Prop), (∀ (c : Case), large c → ∃ (o : Origin), source c o ∧ ¬checked c o) → (∀ (c : Case), care c → ∀ (o : Origin), source c o → checked c o) → ∀ (c : Case), care c → ¬large c
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Case Origin : Type} (care : Case → Prop) (source checked : Case → Origin → Prop) (large : Case → Prop), (∀ (c : Case), large c → @Exists Origin fun (o : Origin) => And (source c o) (Not (checked c o))) → (∀ (c : Case), care c → ∀ (o : Origin), source c o → checked c o) → ∀ (c : Case), care c → Not (large c)
~~~

</details>

## S23

`Recheck.DaodejingStudy.sizeAndResponse`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L271)

可以为各案定一份处置，使小怨不报、大怨都按众所同欲作处分，当且仅当没有一事同时归为小怨和大怨，且每件大怨都有至少一种合众所欲的处分。

**范围**　据第六十三章注展开。未列入大小的事情在这两条下可另行处置。

~~~text
∀ {Case Measure : Type} (small great : Case → Prop) (common : Case → Measure → Prop), (∃ (reply : Case → Option Measure), ∀ (c : Case), Recheck.DaodejingStudy.answer small great common reply c) ↔ (∀ (c : Case), ¬(small c ∧ great c)) ∧ ∀ (c : Case), great c → ∃ (m : Measure), common c m
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {Case Measure : Type} (small great : Case → Prop) (common : Case → Measure → Prop), Iff (@Exists (Case → Option Measure) fun (reply : Case → Option Measure) => ∀ (c : Case), @Recheck.DaodejingStudy.answer Case Measure small great common reply c) (And (∀ (c : Case), Not (And (small c) (great c))) (∀ (c : Case), great c → @Exists Measure fun (m : Measure) => common c m))
~~~

</details>

## S24

`Recheck.DaodejingStudy.attention`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L302)

从起初到第 n 时刻都尽到照料，等价于在这期间凡安时都持守，凡微时都消散。

**范围**　把时间逐处代入第六十四章注的两项要求。每项只在自己的时机来时适用。

~~~text
∀ (calm slight hold disperse : Nat → Prop) (n : Nat), Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n ↔ (∀ (j : Nat), j ≤ n → calm j → hold j) ∧ ∀ (j : Nat), j ≤ n → slight j → disperse j
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (calm slight hold disperse : Nat → Prop) (n : Nat), Iff (Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n) (And (∀ (j : Nat), @LE.le Nat instLENat j n → calm j → hold j) (∀ (j : Nat), @LE.le Nat instLENat j n → slight j → disperse j))
~~~

</details>

## S25

`Recheck.DaodejingStudy.nearTheEnd`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L312)

任给 n，都能取一段情形，起初安，到 n 为止始终尽到照料，却在 n+1 时事已微而未散，因而照料没有贯穿到 n+1。

**范围**　前段可以任意长。多算最后一个时点，就须把它当时应有的处置也算进来。

~~~text
∀ (n : Nat), ∃ (calm : Nat → Prop), ∃ (slight : Nat → Prop), ∃ (hold : Nat → Prop), ∃ (disperse : Nat → Prop), Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n ∧ calm 0 ∧ slight (n + 1) ∧ ¬disperse (n + 1) ∧ ¬Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) (n + 1)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (n : Nat), @Exists (Nat → Prop) fun (calm : Nat → Prop) => @Exists (Nat → Prop) fun (slight : Nat → Prop) => @Exists (Nat → Prop) fun (hold : Nat → Prop) => @Exists (Nat → Prop) fun (disperse : Nat → Prop) => And (Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) n) (And (calm 0) (And (slight (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1)) (And (Not (disperse (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))) (Not (Recheck.DaodejingStudy.throughout (Recheck.DaodejingStudy.watch calm slight hold disperse) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n 1))))))
~~~

</details>

## S26

`Recheck.DaodejingStudy.ObjectsOfKnowing.gap`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L338)

若当前情形本身仍在所容许者中，且知道自己不知道 p，那么在当前情形下确实不知道 p。

**范围**　知按所容许的各情形都成立来读。前一层知所及的对象是「不知 p」。

~~~text
∀ {W : Type} (can : W → W → Prop) (p : W → Prop) (w : W), can w w → Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can p w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (p : W → Prop) (w : W), can w w → @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can p w)
~~~

</details>

## S27

`Recheck.DaodejingStudy.ObjectsOfKnowing.twoCircumstances`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L345)

可取两种情形，各容许自身，两处都知道自己不知 p。一处 p 真，另一处 p 假，在后一处也不知道非 p。

**范围**　两处可以彼此都不排除。承认自己不知 p 仍容许 p 本身有不同真值。

~~~text
∃ (can : Bool → Bool → Prop), ∃ (p : Bool → Prop), (∀ (w : Bool), can w w) ∧ (∀ (w : Bool), Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w) ∧ p true ∧ ¬p false ∧ ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can (fun (v : Bool) => ¬p v) false
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (can : Bool → Bool → Prop) => @Exists (Bool → Prop) fun (p : Bool → Prop) => And (∀ (w : Bool), can w w) (And (∀ (w : Bool), @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap Bool can p w) (And (p true) (And (Not (p false)) (Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows Bool can (fun (v : Bool) => Not (p v)) false)))))
~~~

</details>

## S28

`Recheck.DaodejingStudy.ObjectsOfKnowing.firstReading`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L355)

若每处都容许自身，则在每处知自己不知 p 时，排除「不知 p 又自称知」与直接排除自称知两条通则等价。

**范围**　先从知道自己的不知得到不知 p，才可以在这个前提下略去合取中的一项。

~~~text
∀ {W : Type} (can : W → W → Prop) (p claims : W → Prop), (∀ (w : W), can w w) → ((∀ (w : W), Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬(¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can p w ∧ claims w)) ↔ ∀ (w : W), Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p w → ¬claims w)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (p claims : W → Prop), (∀ (w : W), can w w) → Iff (∀ (w : W), @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (And (Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can p w)) (claims w))) (∀ (w : W), @Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap W can p w → Not (claims w))
~~~

</details>

## S29

`Recheck.DaodejingStudy.ObjectsOfKnowing.wangNote`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L365)

若凡不知道 q 就有病，则任一无病处必知道 q。

**范围**　就王弼注取 q 为「知之不足任」。由不知则病和无病先得到不能不知，再按经典逻辑得知。

~~~text
∀ {W : Type} (can : W → W → Prop) (q ill : W → Prop), (∀ (w : W), ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can q w → ill w) → ∀ (w : W), ¬ill w → Recheck.DaodejingStudy.ObjectsOfKnowing.knows can q w
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {W : Type} (can : W → W → Prop) (q ill : W → Prop), (∀ (w : W), Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can q w) → ill w) → ∀ (w : W), Not (ill w) → @Recheck.DaodejingStudy.ObjectsOfKnowing.knows W can q w
~~~

</details>

## S30

`Recheck.DaodejingStudy.ObjectsOfKnowing.twoObjects`　[Lean 声明与证明](../checks/DaodejingStudy.lean#L373)

可有两种各容许自身的情形，在指定一处知道自己不知 p，q₁ 与 q₂ 在此都真，却知道 q₁ 而不知道 q₂。

**范围**　把第二层所知的对象另写出来，便能查出单凭两句在本处同真能否替换。

~~~text
∃ (can : Bool → Bool → Prop), ∃ (p : Bool → Prop), ∃ (q₁ : Bool → Prop), ∃ (q₂ : Bool → Prop), (∀ (w : Bool), can w w) ∧ Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap can p true ∧ q₁ true ∧ q₂ true ∧ Recheck.DaodejingStudy.ObjectsOfKnowing.knows can q₁ true ∧ ¬Recheck.DaodejingStudy.ObjectsOfKnowing.knows can q₂ true
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Bool → Bool → Prop) fun (can : Bool → Bool → Prop) => @Exists (Bool → Prop) fun (p : Bool → Prop) => @Exists (Bool → Prop) fun (q₁ : Bool → Prop) => @Exists (Bool → Prop) fun (q₂ : Bool → Prop) => And (∀ (w : Bool), can w w) (And (@Recheck.DaodejingStudy.ObjectsOfKnowing.knowsGap Bool can p true) (And (q₁ true) (And (q₂ true) (And (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows Bool can q₁ true) (Not (@Recheck.DaodejingStudy.ObjectsOfKnowing.knows Bool can q₂ true))))))
~~~

</details>
