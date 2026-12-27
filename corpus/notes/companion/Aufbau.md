# 卡尔纳普的相似圈、质类和视野位置　·　Aufbau

[校记与原典位置](../Aufbau.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/Aufbau.lean)

## S1

`Recheck.Aufbau.intersectionCriterion`　[Lean 声明与证明](../checks/Aufbau.lean#L21)

对 a 以外的每一点，都有一个包含 a 而不含该点的圈，当且仅当 a 恰为所有包含它的圈的交。

**范围**　没有圈包含 a 时，全称条件对每一点都成立，交按全域理解。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} (a : PhilosophyLean.Aufbau.ClassOf E), Recheck.Aufbau.excludes r a a ↔ ∀ (x : E), a x ↔ ∀ (d : PhilosophyLean.Aufbau.ClassOf E), PhilosophyLean.Aufbau.Circle r d → PhilosophyLean.Aufbau.Included a d → d x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} (a : PhilosophyLean.Aufbau.ClassOf E), Iff (@Recheck.Aufbau.excludes E r a a) (∀ (x : E), Iff (a x) (∀ (d : PhilosophyLean.Aufbau.ClassOf E), @PhilosophyLean.Aufbau.Circle E r d → @PhilosophyLean.Aufbau.Included E a d → d x))
~~~

</details>

## S2

`Recheck.Aufbau.mixedExclusion`　[Lean 声明与证明](../checks/Aufbau.lean#L41)

设 a 以外的每一点都能用包含 a 的圈逐一排除。要让 z 以外的每一点也能用包含 a 的圈逐一排除，充要条件是 a 包含于 z。

**范围**　圈须包住哪个类、哪一类决定外项，在此可以分开读。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} (a z : PhilosophyLean.Aufbau.ClassOf E), Recheck.Aufbau.excludes r a a → (Recheck.Aufbau.excludes r a z ↔ PhilosophyLean.Aufbau.Included a z)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} (a z : PhilosophyLean.Aufbau.ClassOf E), @Recheck.Aufbau.excludes E r a a → Iff (@Recheck.Aufbau.excludes E r a z) (@PhilosophyLean.Aufbau.Included E a z)
~~~

</details>

## S3

`Recheck.Aufbau.localBinding`　[Lean 声明与证明](../checks/Aufbau.lean#L55)

把候选类和排除外项的圈须包住的类都取为 a，合并检验就等价于 a 通过 §112 的两项质类检验。

**范围**　两项分别约束交叠比例达标的圈与每个外项。另加的非空和被圈覆盖条件没有写入这两项。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a : PhilosophyLean.Aufbau.ClassOf E), Recheck.Aufbau.checkWith m c r a a ↔ PhilosophyLean.Aufbau.QualityTest m c r a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a : PhilosophyLean.Aufbau.ClassOf E), Iff (@Recheck.Aufbau.checkWith E m c r a a) (@PhilosophyLean.Aufbau.QualityTest E m c r a)
~~~

</details>

## S4

`Recheck.Aufbau.printedTest`　[Lean 声明与证明](../checks/Aufbau.lean#L65)

依印字检验 a、b，等价于四项同时成立。a 通过质类检验，凡与 b 的交在 b 中占比达标的圈都包住 b，a 包含于 b，且从 a、b 各取一项都依次有关系 r。

**范围**　把 b 代入时，排除外项的圈仍须包住 a。第三项正从这里得出。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : PhilosophyLean.Aufbau.ClassOf E), Recheck.Aufbau.printed m c r a b ↔ PhilosophyLean.Aufbau.QualityTest m c r a ∧ (∀ (g : PhilosophyLean.Aufbau.ClassOf E), PhilosophyLean.Aufbau.Circle r g → PhilosophyLean.AufbauObjects.significant m c b g → PhilosophyLean.Aufbau.Included b g) ∧ PhilosophyLean.Aufbau.Included a b ∧ ∀ (x y : E), a x → b y → r x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : PhilosophyLean.Aufbau.ClassOf E), Iff (@Recheck.Aufbau.printed E m c r a b) (And (@PhilosophyLean.Aufbau.QualityTest E m c r a) (And (∀ (g : PhilosophyLean.Aufbau.ClassOf E), @PhilosophyLean.Aufbau.Circle E r g → @PhilosophyLean.AufbauObjects.significant E m c b g → @PhilosophyLean.Aufbau.Included E b g) (And (@PhilosophyLean.Aufbau.Included E a b) (∀ (x y : E), a x → b y → r x y))))
~~~

</details>

## S5

`Recheck.Aufbau.printedOnQualities`　[Lean 声明与证明](../checks/Aufbau.lean#L78)

限定 a、b 都已是库中构成的质类，依印字由 a 到 b 的检验成立，当且仅当 a 的成员全是 b 的成员。

**范围**　b 已有覆盖，且其内部两两相关。a 包含于 b 就能保证交叉检验。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : PhilosophyLean.Aufbau.Quality m c r), Recheck.Aufbau.asPrinted a b ↔ PhilosophyLean.Aufbau.Included a.members b.members
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : @PhilosophyLean.Aufbau.Quality E m c r), Iff (@Recheck.Aufbau.asPrinted E r c m a b) (@PhilosophyLean.Aufbau.Included E (@PhilosophyLean.Aufbau.Quality.members E m c r a) (@PhilosophyLean.Aufbau.Quality.members E m c r b))
~~~

</details>

## S6

`Recheck.Aufbau.printedChain`　[Lean 声明与证明](../checks/Aufbau.lean#L85)

在已构成的质类之间，有一条从 a 到 b 的印字关系链，当且仅当 a 包含于 b。

**范围**　每步传递包含，反过来一次包含就能给出一步链。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : PhilosophyLean.Aufbau.Quality m c r), PhilosophyLean.Aufbau.Chain Recheck.Aufbau.asPrinted a b ↔ PhilosophyLean.Aufbau.Included a.members b.members
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : @PhilosophyLean.Aufbau.Quality E m c r), Iff (@PhilosophyLean.Aufbau.Chain (@PhilosophyLean.Aufbau.Quality E m c r) (@Recheck.Aufbau.asPrinted E r c m) a b) (@PhilosophyLean.Aufbau.Included E (@PhilosophyLean.Aufbau.Quality.members E m c r a) (@PhilosophyLean.Aufbau.Quality.members E m c r b))
~~~

</details>

## S7

`Recheck.Aufbau.restored`　[Lean 声明与证明](../checks/Aufbau.lean#L96)

在已构成的质类上，两次检验各用自己的成员类来定外项与覆盖，再要求所有从 a 到 b 的交叉对都有 r，恰好等价于质类相似关系 Aq。

**范围**　由代入范围决定末项中的圈应包住哪一类。这里检验了把该范围限制在各次代入里的读法。

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : PhilosophyLean.Aufbau.Quality m c r), (Recheck.Aufbau.checkWith m c r a.members a.members ∧ Recheck.Aufbau.checkWith m c r b.members b.members ∧ ∀ (x y : E), a.members x → b.members y → r x y) ↔ PhilosophyLean.Aufbau.Aq a b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} {r : PhilosophyLean.Aufbau.Rel E} {c : PhilosophyLean.Aufbau.Census E} {m : PhilosophyLean.Aufbau.Threshold} (a b : @PhilosophyLean.Aufbau.Quality E m c r), Iff (And (@Recheck.Aufbau.checkWith E m c r (@PhilosophyLean.Aufbau.Quality.members E m c r a) (@PhilosophyLean.Aufbau.Quality.members E m c r a)) (And (@Recheck.Aufbau.checkWith E m c r (@PhilosophyLean.Aufbau.Quality.members E m c r b) (@PhilosophyLean.Aufbau.Quality.members E m c r b)) (∀ (x y : E), @PhilosophyLean.Aufbau.Quality.members E m c r a x → @PhilosophyLean.Aufbau.Quality.members E m c r b y → r x y))) (@PhilosophyLean.Aufbau.Aq E m c r a b)
~~~

</details>

## S8

`Recheck.Aufbau.asymmetricReading`　[Lean 声明与证明](../checks/Aufbau.lean#L103)

无论门槛取超过半数或至少半数，六点例中都有成员为 {0,1,2} 的左质类和成员为 {2} 的交心质类。两者按 Aq 双向相似，按印字从交心能到左类，从左类却连一条到交心的链也没有。

**范围**　两种读法的差别在这个例子中不随半数门槛改变。

~~~text
∀ (mode : PhilosophyLean.Aufbau.Threshold), ∃ (left : PhilosophyLean.AufbauObjects.Sample mode), ∃ (core : PhilosophyLean.AufbauObjects.Sample mode), left.members = PhilosophyLean.AufbauBasis.leftSet ∧ core.members = PhilosophyLean.AufbauBasis.coreSet ∧ PhilosophyLean.Aufbau.Aq left core ∧ PhilosophyLean.Aufbau.Aq core left ∧ Recheck.Aufbau.asPrinted core left ∧ ¬PhilosophyLean.Aufbau.Chain Recheck.Aufbau.asPrinted left core
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (mode : PhilosophyLean.Aufbau.Threshold), @Exists (PhilosophyLean.AufbauObjects.Sample mode) fun (left : PhilosophyLean.AufbauObjects.Sample mode) => @Exists (PhilosophyLean.AufbauObjects.Sample mode) fun (core : PhilosophyLean.AufbauObjects.Sample mode) => And (@Eq (PhilosophyLean.Aufbau.ClassOf (Fin 6)) (@PhilosophyLean.Aufbau.Quality.members (Fin 6) mode PhilosophyLean.Aufbau.six (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory) left) PhilosophyLean.AufbauBasis.leftSet) (And (@Eq (PhilosophyLean.Aufbau.ClassOf (Fin 6)) (@PhilosophyLean.Aufbau.Quality.members (Fin 6) mode PhilosophyLean.Aufbau.six (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory) core) PhilosophyLean.AufbauBasis.coreSet) (And (@PhilosophyLean.Aufbau.Aq (Fin 6) mode PhilosophyLean.Aufbau.six (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory) left core) (And (@PhilosophyLean.Aufbau.Aq (Fin 6) mode PhilosophyLean.Aufbau.six (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory) core left) (And (@Recheck.Aufbau.asPrinted (Fin 6) (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory) PhilosophyLean.Aufbau.six mode core left) (Not (@PhilosophyLean.Aufbau.Chain (@PhilosophyLean.Aufbau.Quality (Fin 6) mode PhilosophyLean.Aufbau.six (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory)) (@Recheck.Aufbau.asPrinted (Fin 6) (@PhilosophyLean.Aufbau.Ae (Fin 6) PhilosophyLean.AufbauBasis.memory) PhilosophyLean.Aufbau.six mode) left core))))))
~~~

</details>

## S9

`Recheck.Aufbau.enlarge`　[Lean 声明与证明](../checks/Aufbau.lean#L122)

给定自反对称关系、一张有限清单和一个内部两两相关的类 a，可以把 a 扩到仍内部两两相关的 b，使清单中凡与 b 每项都有关系的点都已在 b 中。

**范围**　极大性只对清单内的候选点检验。清单可以未列全域。

~~~text
∀ {A : Type} (p : PhilosophyLean.Aufbau.Rel A), (∀ (x y : A), p x y → p y x) → (∀ (x : A), p x x) → ∀ (xs : List A) (a : PhilosophyLean.Aufbau.ClassOf A), PhilosophyLean.AufbauObjects.clique p a → ∃ (b : PhilosophyLean.Aufbau.ClassOf A), PhilosophyLean.Aufbau.Included a b ∧ PhilosophyLean.AufbauObjects.clique p b ∧ ∀ (x : A), x ∈ xs → (∀ (y : A), b y → p x y) → b x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A : Type} (p : PhilosophyLean.Aufbau.Rel A), (∀ (x y : A), p x y → p y x) → (∀ (x : A), p x x) → ∀ (xs : List A) (a : PhilosophyLean.Aufbau.ClassOf A), @PhilosophyLean.AufbauObjects.clique A p a → @Exists (PhilosophyLean.Aufbau.ClassOf A) fun (b : PhilosophyLean.Aufbau.ClassOf A) => And (@PhilosophyLean.Aufbau.Included A a b) (And (@PhilosophyLean.AufbauObjects.clique A p b) (∀ (x : A), @Membership.mem A (List A) (@List.instMembership A) x xs → (∀ (y : A), b y → p x y) → b x))
~~~

</details>

## S10

`Recheck.Aufbau.pairInCircle`　[Lean 声明与证明](../checks/Aufbau.lean#L151)

若有限清单列全每一项，那么任意两项只要相同或从不同现，就同属某个按「相同或从不同现」构成的圈。

**范围**　以这一对为起点扩张到极大类。覆盖全域的清单保证没有漏试的候选项。

~~~text
∀ {A T : Type} (xs : List A), (∀ (x : A), x ∈ xs) → ∀ (seen : A → T → Prop) (x y : A), PhilosophyLean.Aufbau.SeparateOrSame seen x y → ∃ (k : PhilosophyLean.Aufbau.ClassOf A), PhilosophyLean.Aufbau.Circle (PhilosophyLean.Aufbau.SeparateOrSame seen) k ∧ k x ∧ k y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A T : Type} (xs : List A), (∀ (x : A), @Membership.mem A (List A) (@List.instMembership A) x xs) → ∀ (seen : A → T → Prop) (x y : A), @PhilosophyLean.Aufbau.SeparateOrSame A T seen x y → @Exists (PhilosophyLean.Aufbau.ClassOf A) fun (k : PhilosophyLean.Aufbau.ClassOf A) => And (@PhilosophyLean.Aufbau.Circle A (@PhilosophyLean.Aufbau.SeparateOrSame A T seen) k) (And (k x) (k y))
~~~

</details>

## S11

`Recheck.Aufbau.circlesWithinPlaces`　[Lean 声明与证明](../checks/Aufbau.lean#L169)

若有限清单列全各质，则每个按「相同或从不同现」构成的圈内部位置一致，当且仅当任意不同位置的两质至少同现过一次。

**范围**　用给定的位置标记检验从观察得到的圈。不同位置的共现是这里的条件，同位异质互斥另行检验。

~~~text
∀ {A T S : Type} (xs : List A), (∀ (x : A), x ∈ xs) → ∀ (seen : A → T → Prop) (loc : A → S), (∀ (k : PhilosophyLean.Aufbau.ClassOf A), PhilosophyLean.Aufbau.Circle (PhilosophyLean.Aufbau.SeparateOrSame seen) k → ∀ (a b : A), k a → k b → loc a = loc b) ↔ ∀ (a b : A), loc a ≠ loc b → ∃ (t : T), seen a t ∧ seen b t
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A T S : Type} (xs : List A), (∀ (x : A), @Membership.mem A (List A) (@List.instMembership A) x xs) → ∀ (seen : A → T → Prop) (loc : A → S), Iff (∀ (k : PhilosophyLean.Aufbau.ClassOf A), @PhilosophyLean.Aufbau.Circle A (@PhilosophyLean.Aufbau.SeparateOrSame A T seen) k → ∀ (a b : A), k a → k b → @Eq S (loc a) (loc b)) (∀ (a b : A), @Ne S (loc a) (loc b) → @Exists T fun (t : T) => And (seen a t) (seen b t))
~~~

</details>

## S12

`Recheck.Aufbau.noProperSubcircle`　[Lean 声明与证明](../checks/Aufbau.lean#L188)

设同一位置的两种不同性质从不同现。任给一个按「相同或从不同现」构成的圈，若全圈落在位置 s，则属于该圈就等价于位于 s。

**范围**　同位互斥保证每个同位项都可加入，圈的闭合条件使它已在圈内。

~~~text
∀ {A T S : Type} (seen : A → T → Prop) (loc : A → S), (∀ (x y : A), loc x = loc y → PhilosophyLean.Aufbau.SeparateOrSame seen x y) → ∀ (k : PhilosophyLean.Aufbau.ClassOf A), PhilosophyLean.Aufbau.Circle (PhilosophyLean.Aufbau.SeparateOrSame seen) k → ∀ (s : S), (∀ (x : A), k x → loc x = s) → ∀ (x : A), k x ↔ loc x = s
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {A T S : Type} (seen : A → T → Prop) (loc : A → S), (∀ (x y : A), @Eq S (loc x) (loc y) → @PhilosophyLean.Aufbau.SeparateOrSame A T seen x y) → ∀ (k : PhilosophyLean.Aufbau.ClassOf A), @PhilosophyLean.Aufbau.Circle A (@PhilosophyLean.Aufbau.SeparateOrSame A T seen) k → ∀ (s : S), (∀ (x : A), k x → @Eq S (loc x) s) → ∀ (x : A), Iff (k x) (@Eq S (loc x) s)
~~~

</details>

## S13

`Recheck.Aufbau.mixedCircle`　[Lean 声明与证明](../checks/Aufbau.lean#L199)

三种质各出现过，同位异质互斥，位置 false 每时都有质出现。仍有一个圈同时含 none 和 some true，二者位置各异。按专属条件构成的位置中，没有一个可把 none 作为专属项。

**范围**　none 与 some false 同位，又与另一位置的 some true 从不同现。仅靠已有观察会把 none 收入交叉的圈。

~~~text
(∀ (a : Option Bool), ∃ (t : Bool), PhilosophyLean.AufbauObjects.observed a t) ∧ (∀ (a b : Option Bool), Recheck.Aufbau.seatOf a = Recheck.Aufbau.seatOf b → PhilosophyLean.Aufbau.SeparateOrSame PhilosophyLean.AufbauObjects.observed a b) ∧ (∀ (t : Bool), ∃ (a : Option Bool), Recheck.Aufbau.seatOf a = false ∧ PhilosophyLean.AufbauObjects.observed a t) ∧ (∃ (k : PhilosophyLean.Aufbau.ClassOf (Option Bool)), PhilosophyLean.Aufbau.Circle (PhilosophyLean.Aufbau.SeparateOrSame PhilosophyLean.AufbauObjects.observed) k ∧ k none ∧ k (some true) ∧ Recheck.Aufbau.seatOf none ≠ Recheck.Aufbau.seatOf (some true)) ∧ ¬∃ (p : PhilosophyLean.Aufbau.Place (PhilosophyLean.Aufbau.SeparateOrSame PhilosophyLean.AufbauObjects.observed)), PhilosophyLean.Aufbau.AtPlace p none
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
And (∀ (a : Option Bool), @Exists Bool fun (t : Bool) => PhilosophyLean.AufbauObjects.observed a t) (And (∀ (a b : Option Bool), @Eq Bool (Recheck.Aufbau.seatOf a) (Recheck.Aufbau.seatOf b) → @PhilosophyLean.Aufbau.SeparateOrSame (Option Bool) Bool PhilosophyLean.AufbauObjects.observed a b) (And (∀ (t : Bool), @Exists (Option Bool) fun (a : Option Bool) => And (@Eq Bool (Recheck.Aufbau.seatOf a) false) (PhilosophyLean.AufbauObjects.observed a t)) (And (@Exists (PhilosophyLean.Aufbau.ClassOf (Option Bool)) fun (k : PhilosophyLean.Aufbau.ClassOf (Option Bool)) => And (@PhilosophyLean.Aufbau.Circle (Option Bool) (@PhilosophyLean.Aufbau.SeparateOrSame (Option Bool) Bool PhilosophyLean.AufbauObjects.observed) k) (And (k (@none Bool)) (And (k (@some Bool true)) (@Ne Bool (Recheck.Aufbau.seatOf (@none Bool)) (Recheck.Aufbau.seatOf (@some Bool true)))))) (Not (@Exists (@PhilosophyLean.Aufbau.Place (Option Bool) (@PhilosophyLean.Aufbau.SeparateOrSame (Option Bool) Bool PhilosophyLean.AufbauObjects.observed)) fun (p : @PhilosophyLean.Aufbau.Place (Option Bool) (@PhilosophyLean.Aufbau.SeparateOrSame (Option Bool) Bool PhilosophyLean.AufbauObjects.observed)) => @PhilosophyLean.Aufbau.AtPlace (Option Bool) (@PhilosophyLean.Aufbau.SeparateOrSame (Option Bool) Bool PhilosophyLean.AufbauObjects.observed) p (@none Bool))))))
~~~

</details>

## S14

`Recheck.Aufbau.onlyUniversalCase`　[Lean 声明与证明](../checks/Aufbau.lean#L221)

只用 §112 两项检验，「凡通过者都内部两两相关」等价于「若全域通过，则原关系在全域上处处成立」。

**范围**　真子类尚有外项可供排除，从一次排除即可得到覆盖它的圈。全域须另查。

~~~text
∀ {E : Type} (m : PhilosophyLean.Aufbau.Threshold) (c : PhilosophyLean.Aufbau.Census E) (r : PhilosophyLean.Aufbau.Rel E), (∀ (a : PhilosophyLean.Aufbau.ClassOf E), PhilosophyLean.Aufbau.QualityTest m c r a → PhilosophyLean.AufbauObjects.clique r a) ↔ (PhilosophyLean.Aufbau.QualityTest m c r fun (x : E) => True) → ∀ (x y : E), r x y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} (m : PhilosophyLean.Aufbau.Threshold) (c : PhilosophyLean.Aufbau.Census E) (r : PhilosophyLean.Aufbau.Rel E), Iff (∀ (a : PhilosophyLean.Aufbau.ClassOf E), @PhilosophyLean.Aufbau.QualityTest E m c r a → @PhilosophyLean.AufbauObjects.clique E r a) ((@PhilosophyLean.Aufbau.QualityTest E m c r fun (x : E) => True) → ∀ (x y : E), r x y)
~~~

</details>

## S15

`Recheck.Aufbau.noLargeCircle`　[Lean 声明与证明](../checks/Aufbau.lean#L238)

若给定两项 x、y 不具关系 r，则全域能通过 §112 两项检验，当且仅当没有一个圈与全域的交在全域中所占比例达到规定门槛。

**范围**　这里以全域总数作分母。一个达标的圈若按第一项包住全域，就会同时包含 x 和 y。

~~~text
∀ {E : Type} (m : PhilosophyLean.Aufbau.Threshold) (c : PhilosophyLean.Aufbau.Census E) (r : PhilosophyLean.Aufbau.Rel E) (x y : E), ¬r x y → ((PhilosophyLean.Aufbau.QualityTest m c r fun (x : E) => True) ↔ ∀ (g : PhilosophyLean.Aufbau.ClassOf E), PhilosophyLean.Aufbau.Circle r g → ¬PhilosophyLean.AufbauObjects.significant m c (fun (x : E) => True) g)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} (m : PhilosophyLean.Aufbau.Threshold) (c : PhilosophyLean.Aufbau.Census E) (r : PhilosophyLean.Aufbau.Rel E) (x y : E), Not (r x y) → Iff (@PhilosophyLean.Aufbau.QualityTest E m c r fun (x : E) => True) (∀ (g : PhilosophyLean.Aufbau.ClassOf E), @PhilosophyLean.Aufbau.Circle E r g → Not (@PhilosophyLean.AufbauObjects.significant E m c (fun (x : E) => True) g))
~~~

</details>
