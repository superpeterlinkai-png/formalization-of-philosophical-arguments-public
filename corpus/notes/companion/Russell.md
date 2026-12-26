# 罗素《数学哲学导论》与所引原书的公式校读　·　Russell

[校记与原典位置](../Russell-editions.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Russell.lean)

## S1

`Recheck.Russell.Peano.inductionScope`　[Lean 声明与证明](../checks/Russell.lean#L19) · [原条 2365](../entries/09-Russell.md#2365)

首项属于数域、数域对后继封闭时，两种归纳条款等值。

**范围**　在较宽的传递条款上取数域与测试类的交。证明可直接构造。

~~~text
∀ {A : Type u_1} (N : A → Prop) (z : A) (s : A → A), N z → (∀ (x : A), N x → N (s x)) → (Recheck.Russell.Peano.classInd N z s ↔ Recheck.Russell.Peano.onNumbers N z s)
~~~

## S2

`Recheck.Russell.Peano.omitZero`　[Lean 声明与证明](../checks/Russell.lean#L30) · [原条 2365](../entries/09-Russell.md#2365)

删去零，仍令后继为加一。按测试类中每一项来传递，除零属于数域外其余四条成立。只对数传递则归纳也失效。

**范围**　皮亚诺 1908 年第 28 页第五个试验。测试类只收零即能看出差别。

~~~text
let N := fun (n : Nat) => 0 < n; ¬N 0 ∧ (∀ (n : Nat), N n → N (n + 1)) ∧ (∀ (n m : Nat), N n → N m → n + 1 = m + 1 → n = m) ∧ (∀ (n : Nat), N n → n + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ ¬Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

## S3

`Recheck.Russell.Peano.missingThree`　[Lean 声明与证明](../checks/Russell.lean#L44) · [原条 2365](../entries/09-Russell.md#2365)

零、一、二的域保留起点、后继单射、首项不在像中和两种归纳。只有后继封闭失败。

**范围**　令二的后继仍取域外的三，故环境不能只用三元型。

~~~text
let N := fun (n : Nat) => n < 3; N 0 ∧ (¬∀ (n : Nat), N n → N (n + 1)) ∧ (∀ (n m : Nat), N n → N m → n + 1 = m + 1 → n = m) ∧ (∀ (n : Nat), N n → n + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

## S4

`Recheck.Russell.Peano.addedCopy`　[Lean 声明与证明](../checks/Russell.lean#L63) · [原条 2365](../entries/09-Russell.md#2365)

并排放两条自然进列，给定第一列的零。前四条成立，归纳失败。

**范围**　1898 年所举 N₀ 与 i＋N₀。只用到两列不交和逐列取后继。

~~~text
let N := fun (x : Bool × Nat) => True; let z := (false, 0); N z ∧ (∀ (x : Bool × Nat), N x → N (Recheck.Russell.Peano.next x)) ∧ (∀ (x y : Bool × Nat), N x → N y → Recheck.Russell.Peano.next x = Recheck.Russell.Peano.next y → x = y) ∧ (∀ (x : Bool × Nat), N x → Recheck.Russell.Peano.next x ≠ z) ∧ ¬Recheck.Russell.Peano.classInd N z Recheck.Russell.Peano.next
~~~

## S5

`Recheck.Russell.Peano.repeats`　[Lean 声明与证明](../checks/Russell.lean#L80) · [原条 2365](../entries/09-Russell.md#2365)

零、一、一、……用两项和常值后继实现。起点、封闭、不回到零、归纳均保留，后继不能消去。

**范围**　把两次出现的一算同一项。若每个位置另算一项就失去这个反例。

~~~text
let N := fun (x : Bool) => True; N false ∧ (∀ (x : Bool), N x → N (Recheck.Russell.Peano.one x)) ∧ (¬∀ (x y : Bool), N x → N y → Recheck.Russell.Peano.one x = Recheck.Russell.Peano.one y → x = y) ∧ (∀ (x : Bool), N x → Recheck.Russell.Peano.one x ≠ false) ∧ Recheck.Russell.Peano.classInd N false Recheck.Russell.Peano.one
~~~

## S6

`Recheck.Russell.Peano.clock`　[Lean 声明与证明](../checks/Russell.lean#L97) · [原条 2365](../entries/09-Russell.md#2365)

二十四小时按钟面循环，只破坏零不是后继这一条。

**范围**　证明归纳时只走到给定时刻，未把钟面拉成一条不重复的无尽序列。

~~~text
let N := fun (n : Nat) => n < 24; N 0 ∧ (∀ (x : Nat), N x → N (Recheck.Russell.Peano.tick x)) ∧ (∀ (x y : Nat), N x → N y → Recheck.Russell.Peano.tick x = Recheck.Russell.Peano.tick y → x = y) ∧ (¬∀ (x : Nat), N x → Recheck.Russell.Peano.tick x ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Recheck.Russell.Peano.tick
~~~

## S7

`Recheck.Russell.Peano.skipOne`　[Lean 声明与证明](../checks/Russell.lean#L119) · [原条 2365](../entries/09-Russell.md#2365)

取零和二，后继仍为加一。全域传递的归纳成立，只从数走的归纳失败。

**范围**　这个反例保留零和后继的两条不相混条件，缺少数域的封闭。与删去零的例子分开。

~~~text
let N := fun (n : Nat) => n = 0 ∨ n = 2; N 0 ∧ (∀ (n m : Nat), N n → N m → n + 1 = m + 1 → n = m) ∧ (∀ (n : Nat), N n → n + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ ¬Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

## S8

`Recheck.Russell.Peano.half`　[Lean 声明与证明](../checks/Russell.lean#L135) · [原条 2365](../entries/09-Russell.md#2365)

用非负有理数和加一，只有归纳失败。

**范围**　皮亚诺 1908 年第三例。在开下段模型里按值辨认分数，测试类收所有自然数的像，漏掉二分之一。

~~~text
Recheck.Russell.Peano.nonnegativeRat 0 ∧ (∀ (x : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → Recheck.Russell.Peano.nonnegativeRat (x + 1)) ∧ (∀ (x y : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → Recheck.Russell.Peano.nonnegativeRat y → x + 1 = y + 1 → x = y) ∧ (∀ (x : PhilosophyLean.Frege.Book.Signed.M), Recheck.Russell.Peano.nonnegativeRat x → x + 1 ≠ 0) ∧ ¬Recheck.Russell.Peano.classInd Recheck.Russell.Peano.nonnegativeRat 0 fun (x : PhilosophyLean.Frege.Book.Signed.M) => x + 1
~~~

## S9

`Recheck.Russell.Peano.omittedClass`　[Lean 声明与证明](../checks/Russell.lean#L161) · [原条 2365](../entries/09-Russell.md#2365)

把所有谓词中恰好表示数域的那个从「类」中去掉，余五条按 1908 年字面仍成立。

**范围**　第六例。这里改变「类」这个谓词，保留「是数」的解释。若论理系统已规定每个谓词都给一类，便不可照搬。

~~~text
¬Recheck.Russell.Peano.listed Recheck.Russell.Peano.evenSlot ∧ Recheck.Russell.Peano.evenSlot 0 ∧ (∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → Recheck.Russell.Peano.evenSlot (x + 2)) ∧ (∀ (P : Nat → Prop), Recheck.Russell.Peano.listed P → P 0 → (∀ (x : Nat), P x → P (x + 2)) → ∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → P x) ∧ (∀ (x y : Nat), Recheck.Russell.Peano.evenSlot x → Recheck.Russell.Peano.evenSlot y → x + 2 = y + 2 → x = y) ∧ (∀ (x : Nat), Recheck.Russell.Peano.evenSlot x → x + 2 ≠ 0) ∧ ∃ (P : Nat → Prop), Recheck.Russell.Peano.listed P ∧ P 0 ∧ ∀ (x : Nat), P x → P (x + 2)
~~~

## S10

`Recheck.Russell.Peano.mustBeEmpty`　[Lean 声明与证明](../checks/Russell.lean#L184) · [原条 2365](../entries/09-Russell.md#2365)

在只从数传递的归纳下，若零不是数，数域只能是空的。反过来空数域满足这条归纳。

**范围**　与罗素《数学的原理》§§120–121 对读。零外置时用单元素测试类，未用其他三条。

~~~text
∀ {A : Type u_1} (N : A → Prop) (z : A) (s : A → A), ¬N z → (Recheck.Russell.Peano.onNumbers N z s ↔ ∀ (x : A), ¬N x)
~~~

## S11

`Recheck.Russell.Peano.shortList`　[Lean 声明与证明](../checks/Russell.lean#L194) · [原条 2365](../entries/09-Russell.md#2365)

任取正整数 k，只以小于 k 者作数域，后继仍加一，则恰好丢掉封闭。

**范围**　皮亚诺 1899 年第二例 k＝10，罗素 §121 允许换界。须留意 k＝0 会连首项也排掉。

~~~text
∀ (k : Nat), 0 < k → let N := fun (x : Nat) => x < k; N 0 ∧ (¬∀ (x : Nat), N x → N (x + 1)) ∧ (∀ (x y : Nat), N x → N y → x + 1 = y + 1 → x = y) ∧ (∀ (x : Nat), N x → x + 1 ≠ 0) ∧ Recheck.Russell.Peano.classInd N 0 Nat.succ ∧ Recheck.Russell.Peano.onNumbers N 0 Nat.succ
~~~

## S12

`Recheck.Russell.Peano.stepTwo`　[Lean 声明与证明](../checks/Russell.lean#L212) · [原条 2365](../entries/09-Russell.md#2365)

保留从零起的全体自然数，每次加二，则归纳失效，其余条件全成立。

**范围**　1899 年第五例。若连数域也换成偶数，主库的步幅二进列说明五条一同恢复。

~~~text
let N := fun (x : Nat) => True; let s := fun (n : Nat) => n + 2; N 0 ∧ (∀ (n : Nat), N n → N (s n)) ∧ (∀ (n m : Nat), N n → N m → s n = s m → n = m) ∧ (∀ (n : Nat), N n → s n ≠ 0) ∧ ¬Recheck.Russell.Peano.classInd N 0 s ∧ ¬Recheck.Russell.Peano.onNumbers N 0 s
~~~

## S13

`Recheck.Russell.Peano.dropOne`　[Lean 声明与证明](../checks/Russell.lean#L251) · [原条 2365](../entries/09-Russell.md#2365)

任一进列去掉首项，保留后继，用下一项作新首项，又得到满足五条的系统。

**范围**　罗素《数学的原理》§122 的做法。只删掉零而不改零的解释，结果不同。

~~~text
∀ {A : Type u_1} (H : PhilosophyLean.Russell.Book.Arithmetic A) (x : A), (Recheck.Russell.Peano.shift H 1).numbers x ↔ H.numbers x ∧ x ≠ H.first
~~~

## S14

`Recheck.Russell.Peano.many`　[Lean 声明与证明](../checks/Russell.lean#L265) · [原条 2365](../entries/09-Russell.md#2365)

只要给一个进列，背景里就能找出一列首项互异的进列，后继函数保持原样。

**范围**　索引在现代自然数里。罗素自己指出，在要说明数的意义时仍得把「无穷多个」改写。

~~~text
∀ {A : Type u_1} (H : PhilosophyLean.Russell.Book.Arithmetic A), ∃ (f : Nat → PhilosophyLean.Russell.Book.Arithmetic A), (∀ (i : Nat), (f i).succ = H.succ) ∧ ∀ (i j : Nat), (f i).first = (f j).first → i = j
~~~

## S15

`Recheck.Russell.Heredity.emended`　[Lean 声明与证明](../checks/Russell.lean#L278) · [原条 2373](../entries/09-Russell.md#2373)

补回校订本所记的不小于一千，该例对后继封闭。

**范围**　只判断该实例，未据此认定概括句等值。

~~~text
Recheck.Russell.Heredity.closed fun (n : Nat) => 1000 ≤ n
~~~

## S16

`Recheck.Russell.Heredity.loose`　[Lean 声明与证明](../checks/Russell.lean#L282) · [原条 2373](../entries/09-Russell.md#2373)

把「等于零或至少为一百」看作自然数的性质。零有此性质，某一项起的整个尾段也有此性质，它却不随取后继而保持。

**范围**　令它在零以及一百起的全体上成立。在零到一这一步断掉。

~~~text
let P := fun (n : Nat) => n = 0 ∨ 100 ≤ n; P 0 ∧ Recheck.Russell.Heredity.containsTail P ∧ ¬Recheck.Russell.Heredity.closed P
~~~

## S17

`Recheck.Russell.Heredity.tails`　[Lean 声明与证明](../checks/Russell.lean#L289) · [原条 2373](../entries/09-Russell.md#2373)

自然数性质遗传，当且仅当它处处不成立或它的外延恰为一个含首项的尾段。

**范围**　现代补足。把「恰为」改成「包含」或去掉空项都会失效。对任意后继系统不能径用自然数的序。

~~~text
∀ (P : Nat → Prop), Recheck.Russell.Heredity.closed P ↔ (∀ (n : Nat), ¬P n) ∨ ∃ (k : Nat), ∀ (n : Nat), P n ↔ k ≤ n
~~~

## S18

`Recheck.Russell.Dyadic.reversePrint`　[Lean 声明与证明](../checks/Russell.lean#L317) · [原条 2377](../entries/09-Russell.md#2377)

按印本，正八分之一也到不了负八分之一。

**范围**　与主库的正向不达合用，得到两个方向都分开。

~~~text
¬PhilosophyLean.Russell.Book.ancestorOf PhilosophyLean.Russell.Book.dyadicStep (true, 3) (false, 3)
~~~

## S19

`Recheck.Russell.Dyadic.sameAnswer`　[Lean 声明与证明](../checks/Russell.lean#L325) · [原条 2377](../entries/09-Russell.md#2377)

若照漏负号的电子本并按数值合并两个一，负八分之一仍到不了正八分之一。

**范围**　负数且指数为正这一性质沿边保留。若按位置读，根本无需合并。

~~~text
¬PhilosophyLean.Russell.Book.ancestorOf Recheck.Russell.Dyadic.viaValues (false, 3) (true, 3)
~~~

## S20

`Recheck.Russell.Dyadic.changedConverse`　[Lean 声明与证明](../checks/Russell.lean#L339) · [原条 2377](../entries/09-Russell.md#2377)

按这一数值合并读法，正八分之一反倒能到负八分之一。

**范围**　六步穿过同一个正一。原书提出的单向试题不能识别这个转录错误。

~~~text
PhilosophyLean.Russell.Book.ancestorOf Recheck.Russell.Dyadic.viaValues (true, 3) (false, 3)
~~~

## S21

`Recheck.Russell.Line.tighten`　[Lean 声明与证明](../checks/Russell.lean#L356) · [原条 2392](../entries/09-Russell.md#2392)

若居间关系 B 满足所列六条公理，c 在 a 与 d 之间，b 在 a 与 c 之间，则 c 在 b 与 d 之间。

**范围**　皮亚诺 1894 年第 59 页的推论。用中段比较排掉另两种情形。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c d : A}, PhilosophyLean.Russell.Book.Orders.SixLaws B → B a c d → B a b c → B b c d
~~~

## S22

`Recheck.Russell.Line.splice`　[Lean 声明与证明](../checks/Russell.lean#L363) · [原条 2399](../entries/09-Russell.md#2399)

a、b、c、d 相邻三项按此顺序有介于关系时，删去中间任一项，余下三项仍按此顺序有介于关系。

**范围**　用到第 5 条。这里不要求点间另有新点。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c d : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → B a b c → B b c d → B a b d ∧ B a c d
~~~

## S23

`Recheck.Russell.Line.swapAnchors`　[Lean 声明与证明](../checks/Russell.lean#L367) · [原条 2401](../entries/09-Russell.md#2401)

按介于关系定义的直线不随给定两点的交换而变。

**范围**　只要求介于关系允许交换两端，所生的方向尚未比较。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop}, (∀ {r s t : A}, B r s t → B t s r) → ∀ (a b : A), PhilosophyLean.Russell.Book.Orders.line B a b = PhilosophyLean.Russell.Book.Orders.line B b a
~~~

## S24

`Recheck.Russell.Line.shorter`　[Lean 声明与证明](../checks/Russell.lean#L380) · [原条 2401](../entries/09-Russell.md#2401)

两点之间若有第三点，可以用这个中间点替换第二点，整条线不变。

**范围**　皮亚诺 1894 年第 61 页。由分段及相邻三项的接合证明，仍未假定一定能找到中间点。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b c : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → B a b c → PhilosophyLean.Russell.Book.Orders.line B a c = PhilosophyLean.Russell.Book.Orders.line B a b
~~~

## S25

`Recheck.Russell.Line.slide`　[Lean 声明与证明](../checks/Russell.lean#L408) · [原条 2401](../entries/09-Russell.md#2401)

保持第一点，沿线另取异于它的第二点，得到同一直线。

**范围**　两点在原来线上的相对方向没有限制。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → a ≠ x → PhilosophyLean.Russell.Book.Orders.line B a b x → PhilosophyLean.Russell.Book.Orders.line B a b = PhilosophyLean.Russell.Book.Orders.line B a x
~~~

## S26

`Recheck.Russell.Line.anyPair`　[Lean 声明与证明](../checks/Russell.lean#L421) · [原条 2401](../entries/09-Russell.md#2401)

只用七条，直线上任意一对相异点都能重新定出整条线。

**范围**　复原皮亚诺 1894 年第 61 页的断言。若去掉第 5 条，主库四点例表明这一步不再稳妥。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x y : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → PhilosophyLean.Russell.Book.Orders.line B a b x → PhilosophyLean.Russell.Book.Orders.line B a b y → x ≠ y → PhilosophyLean.Russell.Book.Orders.line B a b = PhilosophyLean.Russell.Book.Orders.line B x y
~~~

## S27

`Recheck.Russell.Line.relativeTo`　[Lean 声明与证明](../checks/Russell.lean#L436) · [原条 2398](../entries/09-Russell.md#2398)

从左向右一对点若都在 a 之前、都在 a 之后或分居两侧，三点的中间项依次为右点、左点或 a。

**范围**　按五区的原定义逐区推出。a 本身为所取一点时三项条件均不触发。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b x y : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → ∀ {i j : Nat}, PhilosophyLean.Russell.Book.Orders.Zone B a b x i → PhilosophyLean.Russell.Book.Orders.Zone B a b y j → i < j ∨ i = j ∧ PhilosophyLean.Russell.Book.Orders.localLeft B a b i x y → Recheck.Russell.Line.Relative B a x y i j
~~~

## S28

`Recheck.Russell.Line.orderedTriple`　[Lean 声明与证明](../checks/Russell.lean#L464) · [原条 2398](../entries/09-Russell.md#2398)

若 B 满足居间公理，且定线的两点 a、b 不同，在这条线上 l 在 m 左边、m 在 r 左边，就有 m 在 l 和 r 之间。

**范围**　将两对点相对 a 的位置拼接。第五条用于跨段。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → a ≠ b → ∀ {l m r : Subtype (PhilosophyLean.Russell.Book.Orders.line B a b)}, PhilosophyLean.Russell.Book.Orders.leftOf B a b l m → PhilosophyLean.Russell.Book.Orders.leftOf B a b m r → B l.val m.val r.val
~~~

## S29

`Recheck.Russell.Line.recoverAll`　[Lean 声明与证明](../checks/Russell.lean#L506) · [原条 2398](../entries/09-Russell.md#2398)

对任意三个线上点，介于关系恰好是所生次序中先后夹住的两种方向。

**范围**　一边由相邻位置推出。另一边排掉把 x 或 z 放在中间的排列。与只收回两起始点之间的开段有别。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop} {a b : A}, PhilosophyLean.Russell.Book.Orders.BetweenLaws B → a ≠ b → ∀ (l m r : Subtype (PhilosophyLean.Russell.Book.Orders.line B a b)), B l.val m.val r.val ↔ PhilosophyLean.Russell.Book.Orders.leftOf B a b l m ∧ PhilosophyLean.Russell.Book.Orders.leftOf B a b m r ∨ PhilosophyLean.Russell.Book.Orders.leftOf B a b r m ∧ PhilosophyLean.Russell.Book.Orders.leftOf B a b m l
~~~

## S30

`Recheck.Russell.Line.fifthExactly`　[Lean 声明与证明](../checks/Russell.lean#L537) · [原条 2400](../entries/09-Russell.md#2400)

在六条之上，要求每次定向后，线上按序的任意三点都能读回原介于关系，正好等于补上第 5 条。

**范围**　来回的必要性只需试取最外各一点和其中一个初始点。

~~~text
∀ {A : Type u_1} {B : A → A → A → Prop}, PhilosophyLean.Russell.Book.Orders.SixLaws B → (PhilosophyLean.Russell.Book.Orders.BetweenLaws B ↔ ∀ (a b : A), a ≠ b → ∀ (l m r : Subtype (PhilosophyLean.Russell.Book.Orders.line B a b)), PhilosophyLean.Russell.Book.Orders.leftOf B a b l m → PhilosophyLean.Russell.Book.Orders.leftOf B a b m r → B l.val m.val r.val)
~~~

## S31

`Recheck.Russell.Circle.Laws.rot`　[Lean 声明与证明](../checks/Russell.lean#L572) · [原条 2395](../entries/09-Russell.md#2395)

分隔的四个点可将第一点转到末尾。

**范围**　把交换两对与倒向各用一次。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → S b c d a
~~~

## S32

`Recheck.Russell.Circle.Laws.back`　[Lean 声明与证明](../checks/Russell.lean#L575) · [原条 2395](../entries/09-Russell.md#2395)

分隔的四个点可将末点转到开头。

**范围**　上述两步交换次序。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → S d a b c
~~~

## S33

`Recheck.Russell.Circle.Laws.half`　[Lean 声明与证明](../checks/Russell.lean#L578) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理且 S(a,b,c,d) 成立，则 S(c,d,a,b) 也成立。

**范围**　保留的仍是第一、三项与第二、四项分隔。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → S c d a b
~~~

## S34

`Recheck.Russell.Circle.Laws.near`　[Lean 声明与证明](../checks/Russell.lean#L581) · [原条 2395](../entries/09-Russell.md#2395)

分隔式里相邻的两点也必须相异。

**范围**　若重合，第 3 条会把同一判断排掉。对角两点相异另有明文假设。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d : A}, Recheck.Russell.Circle.Laws S → S a b c d → b ≠ c
~~~

## S35

`Recheck.Russell.Circle.Laws.omit`　[Lean 声明与证明](../checks/Russell.lean#L586) · [原条 2395](../entries/09-Russell.md#2395)

设 S 满足分隔公理。若 a、b、c、d 以及 a、c、d、e 各成分隔式，则 a、b、d、e 和 a、b、c、e 以及 b、c、d、e 也各成分隔式。

**范围**　§204 省去的中间推演。保留原排列，五种分别由两前提和三个结论给出。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {a b c d e : A}, Recheck.Russell.Circle.Laws S → S a b c d → S a c d e → S a b d e ∧ S a b c e ∧ S b c d e
~~~

## S36

`Recheck.Russell.Circle.three`　[Lean 声明与证明](../checks/Russell.lean#L597) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理，固定一点 p 后，对 p 以外任意三个相异点 x、y、z，切开所得的三项关系至少在 (x,y,z)、(y,z,x)、(z,x,y) 之一成立。

**范围**　这条先给出至少一种，排他性由紧接的推演取得。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A}, Recheck.Russell.Circle.Laws S → ∀ {x y z : Recheck.Russell.Circle.Rest p}, x ≠ y → x ≠ z → y ≠ z → Recheck.Russell.Circle.cut S p x y z ∨ Recheck.Russell.Circle.cut S p y z x ∨ Recheck.Russell.Circle.cut S p z x y
~~~

## S37

`Recheck.Russell.Circle.openAt`　[Lean 声明与证明](../checks/Russell.lean#L603) · [原条 2395](../entries/09-Russell.md#2395)

从分隔式固定第一点，剩下三点的中项关系满足罗素七条。

**范围**　这是一个剪开圆周的办法。区分点对内部相异与另外五条公理。尚未选定方向。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, Recheck.Russell.Circle.Laws S → ∀ (p : A), PhilosophyLean.Russell.Book.Orders.BetweenLaws (Recheck.Russell.Circle.cut S p)
~~~

## S38

`Recheck.Russell.Circle.rotate`　[Lean 声明与证明](../checks/Russell.lean#L641) · [原条 2395](../entries/09-Russell.md#2395)

只按四点从小到大、轮转及逆向来认的分隔不受起读位置影响。

**范围**　把序列写下后，循环移动一次，八种排列只是改换所在格。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, Recheck.Russell.Circle.round4 R j k l i → Recheck.Russell.Circle.round4 R i j k l
~~~

## S39

`Recheck.Russell.Circle.earliest`　[Lean 声明与证明](../checks/Russell.lean#L656) · [原条 2395](../entries/09-Russell.md#2395)

严格序中四个不同点必有一个最早的点。

**范围**　逐对比较，未使用良序或选择。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → Recheck.Russell.Circle.front R i j k l ∨ Recheck.Russell.Circle.front R j k l i ∨ Recheck.Russell.Circle.front R k l i j ∨ Recheck.Russell.Circle.front R l i j k
~~~

## S40

`Recheck.Russell.Circle.fromFront`　[Lean 声明与证明](../checks/Russell.lean#L677) · [原条 2395](../entries/09-Russell.md#2395)

若每个递增四项都给分隔，且一组已分隔的四点中第一项最早，则只剩两个方向。

**范围**　选定起点后，第三项必须在第二、第四项之间，否则与分隔的排他性冲突。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {D : Type u_1} {R : D → D → Prop} {i j k l : D} (f : D → A), Recheck.Russell.Circle.Laws S → PhilosophyLean.Russell.Book.Serial R → (∀ (a b c d : D), Recheck.Russell.Circle.order4 R a b c d → S (f a) (f b) (f c) (f d)) → S (f i) (f j) (f k) (f l) → Recheck.Russell.Circle.front R i j k l → Recheck.Russell.Circle.round4 R i j k l
~~~

## S41

`Recheck.Russell.Circle.exactOn`　[Lean 声明与证明](../checks/Russell.lean#L696) · [原条 2395](../entries/09-Russell.md#2395)

设 S 满足分隔公理，R 是严格全序。若每组严格递增的四项经 f 映到满足 S 的四项，则任意四项的像满足 S，当且仅当原四项具备由 R 定出的八种圆周排列之一。

**范围**　译回分隔式要准许转动次序和反过来读。单向兼容配上排他及对称条件才有这里的等价。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {D : Type u_1} {R : D → D → Prop} (f : D → A), Recheck.Russell.Circle.Laws S → PhilosophyLean.Russell.Book.Serial R → (∀ (a b c d : D), Recheck.Russell.Circle.order4 R a b c d → S (f a) (f b) (f c) (f d)) → ∀ (i j k l : D), S (f i) (f j) (f k) (f l) ↔ Recheck.Russell.Circle.round4 R i j k l
~~~

## S42

`Recheck.Russell.Circle.covers`　[Lean 声明与证明](../checks/Russell.lean#L725) · [原条 2395](../entries/09-Russell.md#2395)

固定起点 p 和余下两个不同点，所生直线含 p 之外的每一点。

**范围**　一般直线七条未必使别处的点也在线上，此处还用了分隔三分。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → ∀ (x : Recheck.Russell.Circle.Rest p), PhilosophyLean.Russell.Book.Orders.line (Recheck.Russell.Circle.cut S p) b₀ c₀ x
~~~

## S43

`Recheck.Russell.Circle.faithful`　[Lean 声明与证明](../checks/Russell.lean#L752) · [原条 2395](../entries/09-Russell.md#2395)

若 S 满足分隔公理，且在切点 p 之外另取两点 b₀、c₀ 彼此不同，则从剪开并将 p 放回开头所得的域读回原域的映射是单射也是满射。

**范围**　用空位编码起点，其余编码只取与它相异的点。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → (∀ (x y : Recheck.Russell.Circle.View S p b₀ c₀), Recheck.Russell.Circle.read x = Recheck.Russell.Circle.read y → x = y) ∧ ∀ (a : A), ∃ (x : Recheck.Russell.Circle.View S p b₀ c₀), Recheck.Russell.Circle.read x = a
~~~

## S44

`Recheck.Russell.Circle.ordered`　[Lean 声明与证明](../checks/Russell.lean#L767) · [原条 2395](../entries/09-Russell.md#2395)

起点在先，将固定的另两点按给定方向排入，其余点按五区顺序排，得到严格序。

**范围**　三点必须预先指定。后两点的位置只规定其相对方向，不要求紧邻。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → PhilosophyLean.Russell.Book.Serial Recheck.Russell.Circle.before
~~~

## S45

`Recheck.Russell.Circle.recover`　[Lean 声明与证明](../checks/Russell.lean#L783) · [原条 2395](../entries/09-Russell.md#2395)

任取四个位置，原分隔关系恰好等于三参照点所生的序给出的交错。

**范围**　含起点时用三点介于，不含时用五项删一。复原分隔不依赖哪一处被指定为起点或哪个方向被选中。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop} {p : A} {b₀ c₀ : Recheck.Russell.Circle.Rest p}, Recheck.Russell.Circle.Laws S → b₀ ≠ c₀ → ∀ (i j k l : Recheck.Russell.Circle.View S p b₀ c₀), S (Recheck.Russell.Circle.read i) (Recheck.Russell.Circle.read j) (Recheck.Russell.Circle.read k) (Recheck.Russell.Circle.read l) ↔ Recheck.Russell.Circle.round4 Recheck.Russell.Circle.before i j k l
~~~

## S46

`Recheck.Russell.Circle.coincident`　[Lean 声明与证明](../checks/Russell.lean#L805) · [原条 2395](../entries/09-Russell.md#2395)

若不区别重合，把三分条件也套到四个同一点，立即同排他条件抵牾。

**范围**　以有一点为前提。四点相异是解释公式时须标出的限定。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, Recheck.Russell.Circle.Laws S → ∀ (x : A), ¬(S x x x x ∨ S x x x x ∨ S x x x x)
~~~

## S47

`Recheck.Russell.Circle.together`　[Lean 声明与证明](../checks/Russell.lean#L816) · [原条 2395](../entries/09-Russell.md#2395)

设 R 为严格全序。从 i 看依次见到 j、k，同时从 i 看也依次见到 k、l，当且仅当 i、j、k、l 按 R 形成同向的四种轮转之一。

**范围**　起点落在原序的哪一段不固定。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → (Recheck.Russell.Circle.sees R i j k ∧ Recheck.Russell.Circle.sees R i k l ↔ Recheck.Russell.Circle.direct R i j k l)
~~~

## S48

`Recheck.Russell.Circle.onward`　[Lean 声明与证明](../checks/Russell.lean#L836) · [原条 2395](../entries/09-Russell.md#2395)

从固定起点沿同一方向的先后关系可传递。

**范围**　分四种起读位置检查。起点不需要是原序中的最小项。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → Recheck.Russell.Circle.sees R i j k → Recheck.Russell.Circle.sees R i k l → Recheck.Russell.Circle.sees R i j l
~~~

## S49

`Recheck.Russell.Circle.cannot`　[Lean 声明与证明](../checks/Russell.lean#L845) · [原条 2395](../entries/09-Russell.md#2395)

已选方向时，固定起点后不能同时先见 j 后见 k 和先见 k 后见 j。

**范围**　这里的方向来自给定严格序。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k : D}, PhilosophyLean.Russell.Book.Serial R → Recheck.Russell.Circle.sees R i j k → Recheck.Russell.Circle.sees R i k j → False
~~~

## S50

`Recheck.Russell.Circle.oneWay`　[Lean 声明与证明](../checks/Russell.lean#L852) · [原条 2395](../entries/09-Russell.md#2395)

三个不同点，从第一点出发按既给方向，总能先遇到另两点中的一个。

**范围**　六种线性排列归成两种定向。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k : D}, PhilosophyLean.Russell.Book.Serial R → i ≠ j → i ≠ k → j ≠ k → Recheck.Russell.Circle.sees R i j k ∨ Recheck.Russell.Circle.sees R i k j
~~~

## S51

`Recheck.Russell.Circle.eitherWay`　[Lean 声明与证明](../checks/Russell.lean#L865) · [原条 2395](../entries/09-Russell.md#2395)

两对分隔等价于从一点看另三点，第三项在第二与第四项之间。

**范围**　可沿两个方向读，合起来是八种排列。

~~~text
∀ {D : Type u_1} {R : D → D → Prop} {i j k l : D}, PhilosophyLean.Russell.Book.Serial R → (Recheck.Russell.Circle.round4 R i j k l ↔ Recheck.Russell.Circle.sees R i j k ∧ Recheck.Russell.Circle.sees R i k l ∨ Recheck.Russell.Circle.sees R i l k ∧ Recheck.Russell.Circle.sees R i k j)
~~~

## S52

`Recheck.Russell.Circle.produces`　[Lean 声明与证明](../checks/Russell.lean#L872) · [原条 2395](../entries/09-Russell.md#2395)

不论原严格序的端点、稠密性和长度，按两对交错所得关系都满足分隔诸条。

**范围**　§§203–204 的一个充分条件。若点少于四个，三分条件没有实例可试。

~~~text
∀ {D : Type u_1} {R : D → D → Prop}, PhilosophyLean.Russell.Book.Serial R → Recheck.Russell.Circle.Laws (Recheck.Russell.Circle.round4 R)
~~~

## S53

`Recheck.Russell.Circle.letterOrder`　[Lean 声明与证明](../checks/Russell.lean#L918) · [原条 2395](../entries/09-Russell.md#2395)

把成对记法送回交错记法，两处的第五条在反转条件下等值。

**范围**　§194 的 ab 与 cd 分隔，在 §203 须写成 acbd。按四个字母照抄会换掉配对。

~~~text
∀ {A : Type u_1} {S : A → A → A → A → Prop}, (∀ (a b c d : A), S a b c d → S a d c b) → ((∀ (a b c d e : A), Recheck.Russell.Circle.sep S a b c d → Recheck.Russell.Circle.sep S a c b e → Recheck.Russell.Circle.sep S a c d e) ↔ ∀ (a b c d e : A), S a b c d → S a c d e → S a b d e)
~~~

## S54

`Recheck.Russell.Circle.reversed`　[Lean 声明与证明](../checks/Russell.lean#L925) · [原条 2395](../entries/09-Russell.md#2395)

把给定次序整个倒过来，四项交错完全不变。

**范围**　只由所选读法推出，不用严格序前提。

~~~text
∀ {D : Type u_1} (R : D → D → Prop) (i j k l : D), Recheck.Russell.Circle.round4 (fun (a b : D) => R b a) i j k l ↔ Recheck.Russell.Circle.round4 R i j k l
~~~

## S55

`Recheck.Russell.Circle.journey`　[Lean 声明与证明](../checks/Russell.lean#L931) · [原条 2395](../entries/09-Russell.md#2395)

按英国、苏伊士、新西兰、旧金山的次序读，英国与新西兰由另两地分隔，换错一对便没有分隔。

**范围**　用四个位置标记一次周游。反方向保持这一分隔，却改变从英国先到哪里。

~~~text
let R := fun (i j : Nat) => i < j; let Q := fun (i j : Nat) => j < i; Recheck.Russell.Circle.sep (Recheck.Russell.Circle.round4 R) 0 2 1 3 ∧ ¬Recheck.Russell.Circle.sep (Recheck.Russell.Circle.round4 R) 0 1 2 3 ∧ Recheck.Russell.Circle.sep (Recheck.Russell.Circle.round4 Q) 0 2 1 3 ∧ Recheck.Russell.Circle.sees R 0 1 3 ∧ ¬Recheck.Russell.Circle.sees Q 0 1 3
~~~

## S56

`Recheck.Russell.Predicates.allSymmetric`　[Lean 声明与证明](../checks/Russell.lean#L948) · [原条 2408](../entries/09-Russell.md#2408)

允许另取谓词的适用域，每个对称非自返关系都可以写作两谓词没有共同实例，且各谓词都有自己的实例。

**范围**　把任意相容的一对作为一个可能的承载者。这里只按外延解释不相容。

~~~text
∀ {A : Type u_1} (R : A → A → Prop), (∀ (x y : A), R x y → R y x) → (∀ (x : A), ¬R x x) → ∃ (P : A → A × A → Prop), (∀ (x : A), P x (x, x)) ∧ ∀ (x y : A), R x y ↔ Recheck.Russell.Predicates.apart P x y
~~~

## S57

`Recheck.Russell.Predicates.noDirection`　[Lean 声明与证明](../checks/Russell.lean#L965) · [原条 2409](../entries/09-Russell.md#2409)

只由两谓词不能在同一项上成立来判断关系，必然得到对称关系。

**范围**　即使任意扩展实例域也不能靠这一项判据表达有边的非对称关系。

~~~text
∀ {A D : Type u_1} (P : A → D → Prop) (x y : A), Recheck.Russell.Predicates.apart P x y ↔ Recheck.Russell.Predicates.apart P y x
~~~

## S58

`Recheck.Russell.Predicates.coverFinite`　[Lean 声明与证明](../checks/Russell.lean#L970) · [原条 2408](../entries/09-Russell.md#2408)

有限域全体到自身的单射满射。

**范围**　复用主库归纳数的严格部分不等数性质。下条用来计算所需实例数目。

~~~text
∀ {k : Nat} (f : Fin k → Fin k), (∀ (x y : Fin k), f x = f y → x = y) → ∀ (z : Fin k), ∃ (i : Fin k), f i = z
~~~

## S59

`Recheck.Russell.Predicates.fiveObjects`　[Lean 声明与证明](../checks/Russell.lean#L990) · [原条 2408](../entries/09-Russell.md#2408)

指定的五点冲突关系对称且无自环。若实例也限于这五点，就无法给各点配上谓词，使任意两点冲突恰好等于两谓词没有共同实例。

**范围**　两组各二点、三点，组内异点不相容。跨组的六种相容各需不同见证。此处甚至没有要求每点满足分给自己的谓词。

~~~text
(∀ (x y : Fin 5), Recheck.Russell.Predicates.conflict x y → Recheck.Russell.Predicates.conflict y x) ∧ (∀ (x : Fin 5), ¬Recheck.Russell.Predicates.conflict x x) ∧ ¬∃ (P : Fin 5 → Fin 5 → Prop), ∀ (x y : Fin 5), Recheck.Russell.Predicates.conflict x y ↔ Recheck.Russell.Predicates.apart P x y
~~~

## S60

`Recheck.Russell.Predicates.family`　[Lean 声明与证明](../checks/Russell.lean#L1025) · [原条 2417](../entries/09-Russell.md#2417)

如果兄弟关系总把给定亲子关系带到另一个孩子身上，先亲子后兄弟所得恰是亲子关系的充要条件是每个孩子都有同一亲长的兄弟作见证。

**范围**　换正第 48 页的次序后仍缺存在条件。这里「兄弟」从兄弟指向其同胞。

~~~text
∀ {A : Type u_1} (parent brother : A → A → Prop), (∀ (x y z : A), parent x y → brother y z → parent x z) → (PhilosophyLean.Russell.Book.Kinds.product parent brother = parent ↔ ∀ (x z : A), parent x z → ∃ (y : A), parent x y ∧ brother y z)
~~~

## S61

`Recheck.Russell.Predicates.onlyChild`　[Lean 声明与证明](../checks/Russell.lean#L1038) · [原条 2417](../entries/09-Russell.md#2417)

若只给一个亲子对，没有兄弟边，两种次序的积都空，亲子关系却不空。

**范围**　只把两个亲属名对调还不能使关于亲子关系的等式普遍成立。

~~~text
let p := fun (x y : Bool) => x = false ∧ y = true; let b := fun (x x : Bool) => False; PhilosophyLean.Russell.Book.Kinds.product p b = b ∧ PhilosophyLean.Russell.Book.Kinds.product b p = b ∧ p ≠ b
~~~

## S62

`Recheck.Russell.Maps.allFormulas`　[Lean 声明与证明](../checks/Russell.lean#L1063) · [原条 2436](../entries/09-Russell.md#2436)

对固定的满射，所有带赋值的式子都向前保真，当且仅当映射单射且逐对保持和反映关系。

**范围**　必要方向只用关系原子、它的否定和不等式。未从无自由变元的句子推出同构。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), PhilosophyLean.Russell.Book.Infinite.Onto f → (Recheck.Russell.Maps.Carries P Q f ↔ PhilosophyLean.Russell.Book.Infinite.Inj f ∧ ∀ (i j : A), P i j ↔ Q (f i) (f j))
~~~

## S63

`Recheck.Russell.Maps.freeRelation`　[Lean 声明与证明](../checks/Russell.lean#L1080) · [原条 2454](../entries/09-Russell.md#2454)

已给左边的关系，右边的关系可随意挑选。能使两个全底域同构，恰须底域等势。

**范围**　构造取左边各有向对的像。若右边已有待考察的物理关系，这个量词次序不适用。

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), (∃ (Q : B → B → Prop), Nonempty (PhilosophyLean.Russell.Book.Correlator P Q)) ↔ PhilosophyLean.Russell.Book.Infinite.Same A B
~~~

## S64

`Recheck.Russell.Maps.freeField`　[Lean 声明与证明](../checks/Russell.lean#L1096) · [原条 2454](../entries/09-Russell.md#2454)

只要求罗素意义下的相似时，右边有地方单射地容下左边每个参关系项便够了，反过来也必要。

**范围**　允许右边未被用到的项保持孤立。左边的关系域也可以为空。

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), (∃ (Q : B → B → Prop), PhilosophyLean.Russell.Book.Likeness.Like P Q) ↔ ∃ (f : Subtype (PhilosophyLean.Russell.Book.inField P) → B), PhilosophyLean.Russell.Book.Infinite.Inj f
~~~

## S65

`Recheck.Russell.Maps.fieldSum`　[Lean 声明与证明](../checks/Russell.lean#L1131) · [原条 2445](../entries/09-Russell.md#2445)

两对相似关系先分别限到实际关系域，再作有向和，两和有全底域同构。

**范围**　两边类型可不同。和中允许保留因另一块为空而没有跨块箭头的情形。

~~~text
∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} {D : Type u_4} {P : A → A → Prop} {Q : B → B → Prop} {R : C → C → Prop} {S : D → D → Prop}, PhilosophyLean.Russell.Book.Likeness.Like P R → PhilosophyLean.Russell.Book.Likeness.Like Q S → Nonempty (PhilosophyLean.Russell.Book.Correlator (PhilosophyLean.Russell.Book.Likeness.join True (PhilosophyLean.Russell.Book.Likeness.onField P) (PhilosophyLean.Russell.Book.Likeness.onField Q)) (PhilosophyLean.Russell.Book.Likeness.join True (PhilosophyLean.Russell.Book.Likeness.onField R) (PhilosophyLean.Russell.Book.Likeness.onField S)))
~~~

## S66

`Recheck.Russell.Maps.noSingleton`　[Lean 声明与证明](../checks/Russell.lean#L1140) · [原条 2441](../entries/09-Russell.md#2441)

若关系 P 无自环，则对每个属于 P 的关系场的 i，都还有一个也在该场内且异于 i 的 j。

**范围**　这解释了单项系列为什么需要指定载体。只使用非自返性。

~~~text
∀ {A : Type u_1} {P : A → A → Prop}, (∀ (i : A), ¬P i i) → ∀ {i : A}, PhilosophyLean.Russell.Book.inField P i → ∃ (j : A), PhilosophyLean.Russell.Book.inField P j ∧ j ≠ i
~~~

## S67

`Recheck.Russell.Maps.joiningIsolated`　[Lean 声明与证明](../checks/Russell.lean#L1149) · [原条 2445](../entries/09-Russell.md#2445)

若把新箭头从整个背景连到另一块，左块的一项和两项空关系本来相似，各加一项后却不再相似。

**范围**　随意保留旧孤立点会使它们参与关系，不能照搬按关系域给的加法。

~~~text
PhilosophyLean.Russell.Book.Likeness.Like (Recheck.Russell.Maps.blank Unit) (Recheck.Russell.Maps.blank Bool) ∧ ¬PhilosophyLean.Russell.Book.Likeness.Like (PhilosophyLean.Russell.Book.Likeness.join True (Recheck.Russell.Maps.blank Unit) (Recheck.Russell.Maps.blank Unit)) (PhilosophyLean.Russell.Book.Likeness.join True (Recheck.Russell.Maps.blank Bool) (Recheck.Russell.Maps.blank Unit))
~~~

## S68

`Recheck.Russell.Maps.withRecord`　[Lean 声明与证明](../checks/Russell.lean#L1167) · [原条 2454](../entries/09-Russell.md#2454)

若指定一批有序对 U 的真值，存在满足记录又同构的关系，恰当存在一套双射在这些位置上已符合记录。

**范围**　其余对仍可依同构填写。只固定观测范围，未解答人怎样认识外界。

~~~text
∀ {A : Type u_1} {B : Type u_2} (P : A → A → Prop) (U R : B → B → Prop), (∃ (Q : B → B → Prop), Recheck.Russell.Maps.Agrees U R Q ∧ Nonempty (PhilosophyLean.Russell.Book.Correlator P Q)) ↔ ∃ (f : A → B), PhilosophyLean.Russell.Book.Infinite.Inj f ∧ PhilosophyLean.Russell.Book.Infinite.Onto f ∧ ∀ (i j : A), U (f i) (f j) → (R (f i) (f j) ↔ P i j)
~~~

## S69

`Recheck.Russell.Maps.twoAlphabets`　[Lean 声明与证明](../checks/Russell.lean#L1196) · [原条 2454](../entries/09-Russell.md#2454)

纽曼的四个名字中，异字母表恰好给出星形图的无向边。若照式一只从 a 连出去，纵使改名也不可能同构。

**范围**　1928 年论文第 145–146 页。图一没有箭头，式一却指定两端的次序。保留两种读法。

~~~text
(∀ (a b : Fin 4), Recheck.Russell.Maps.different a b ↔ Recheck.Russell.Maps.star a b ∨ Recheck.Russell.Maps.star b a) ∧ ¬PhilosophyLean.Russell.Book.Likeness.Like Recheck.Russell.Maps.star Recheck.Russell.Maps.different
~~~

## S70

`Recheck.Russell.Maps.wholeField`　[Lean 声明与证明](../checks/Russell.lean#L1215) · [原条 2454](../entries/09-Russell.md#2454)

要求目标全体恰为关系域，能赋予它与 P 相似的关系，当且仅当它同 P 的实际关系域等势。

**范围**　纽曼第 140 页明写 with A as field。这里验一个二元谓词，容许按配对指定关系的外延。

~~~text
∀ {A : Type u_1} (P : A → A → Prop) (B : Type u_2), (∃ (Q : B → B → Prop), (∀ (b : B), PhilosophyLean.Russell.Book.inField Q b) ∧ PhilosophyLean.Russell.Book.Likeness.Like P Q) ↔ PhilosophyLean.Russell.Book.Infinite.Same (Subtype (PhilosophyLean.Russell.Book.inField P)) B
~~~

## S71

`Recheck.Russell.Maps.descends`　[Lean 声明与证明](../checks/Russell.lean#L1245) · [原条 2454](../entries/09-Russell.md#2454)

要在记录 f 上读回关系 P，恰须两端各自记录相同的两对，总给出同一判断。

**范围**　f 可把多项合一。目标域中未实际取得的记录不受限制。

~~~text
∀ {A : Type u_1} {B : Type u_2} (P : A → A → Prop) (f : A → B), (∃ (Q : B → B → Prop), ∀ (a b : A), P a b ↔ Q (f a) (f b)) ↔ Recheck.Russell.Maps.Stable P f
~~~

## S72

`Recheck.Russell.Maps.coarseTranslation`　[Lean 声明与证明](../checks/Russell.lean#L1259) · [原条 2454](../entries/09-Russell.md#2454)

把各项映到全部实际取得的记录，假定关系实例双向相合。未写同一号的每个式子，按相应赋值保真也保假。

**范围**　这是一种具体的半相似读法，正反都用到关系条件，量词用到满射。未说任一观测都有这一性质。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), PhilosophyLean.Russell.Book.Infinite.Onto f → (∀ (i j : A), P i j ↔ Q (f i) (f j)) → ∀ (p : PhilosophyLean.Russell.Book.Likeness.SentencePart), Recheck.Russell.Maps.withoutSame p → ∀ (e : Nat → A), PhilosophyLean.Russell.Book.Likeness.readAs P e p ↔ PhilosophyLean.Russell.Book.Likeness.readAs Q (f ∘ e) p
~~~

## S73

`Recheck.Russell.Maps.withoutEquality`　[Lean 声明与证明](../checks/Russell.lean#L1280) · [原条 2454](../entries/09-Russell.md#2454)

对满射，所有不含同一号的式子能向前传，恰当关系在各对上双向一致。

**范围**　必要性只需检验关系原子及否定。允许全称量词与自由变量，仍不强迫单射。

~~~text
∀ {A : Type u_1} {B : Type u_2} {P : A → A → Prop} {Q : B → B → Prop} (f : A → B), PhilosophyLean.Russell.Book.Infinite.Onto f → ((∀ (p : PhilosophyLean.Russell.Book.Likeness.SentencePart), Recheck.Russell.Maps.withoutSame p → ∀ (e : Nat → A), PhilosophyLean.Russell.Book.Likeness.readAs P e p → PhilosophyLean.Russell.Book.Likeness.readAs Q (f ∘ e) p) ↔ ∀ (i j : A), P i j ↔ Q (f i) (f j))
~~~

## S74

`Recheck.Russell.Maps.collapsed`　[Lean 声明与证明](../checks/Russell.lean#L1293) · [原条 2454](../entries/09-Russell.md#2454)

把两项都映到唯一项。即使所有有序对的关系都成立，闭句「至多一项」在两边仍有不同的真值。

**范围**　原子关系及其否定在两边一致。结论只保证这套语言里确有受损的式子。

~~~text
let P := fun (x x : Bool) => True; let Q := fun (x x : Unit) => True; let f := fun (x : Bool) => (); PhilosophyLean.Russell.Book.Infinite.Onto f ∧ (∀ (i j : Bool), P i j ↔ Q (f i) (f j)) ∧ ∀ (e : Nat → Bool), ¬PhilosophyLean.Russell.Book.Likeness.readAs P e Recheck.Russell.Maps.atMostOne ∧ PhilosophyLean.Russell.Book.Likeness.readAs Q (f ∘ e) Recheck.Russell.Maps.atMostOne
~~~
