# 《论语》　师弟之间的问答、礼的实行和从政的条件　·　AnalectsStudy

[校记与原典位置](../AnalectsStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/AnalectsStudy.lean)

## S1

`Recheck.AnalectsStudy.forEachTime`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L13)

在每个时点都不以当时自己所不欲者施于人，等价于找不到一个时点、一位受者和一件事，使自己当时不欲这件事又在当时把它施于这位受者。

**范围**　「己所不欲」和「施于人」共用一个时点。这里检验按时点记录的遵行情形。

~~~text
∀ {T X Y : Type} (u : T → X → Prop) (d : T → Y → X → Prop), Recheck.AnalectsStudy.observe u d ↔ ¬∃ (t : T), ∃ (b : Y), ∃ (x : X), u t x ∧ d t b x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T X Y : Type} (u : T → X → Prop) (d : T → Y → X → Prop), Iff (@Recheck.AnalectsStudy.observe T X Y u d) (Not (@Exists T fun (t : T) => @Exists Y fun (b : Y) => @Exists X fun (x : X) => And (u t x) (d t b x)))
~~~

</details>

## S2

`Recheck.AnalectsStudy.forgettingTime`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L22)

把受者限为一个，任意行动记录按时点检查和合并各时点检查都等价，当且仅当任一时点所不欲者在其他任一时点也都不欲。

**范围**　合并后，曾经不欲的一件事只要在任意时点施过，就被计为违背。对任意记录的量化使时点间的差异可以显出。

~~~text
∀ {T X : Type} (u : T → X → Prop), (∀ (d : T → Unit → X → Prop), Recheck.AnalectsStudy.observe u d ↔ Recheck.AnalectsStudy.joinTimes u d) ↔ ∀ (t s : T) (x : X), u t x → u s x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T X : Type} (u : T → X → Prop), Iff (∀ (d : T → Unit → X → Prop), Iff (@Recheck.AnalectsStudy.observe T X Unit u d) (@Recheck.AnalectsStudy.joinTimes T X Unit u d)) (∀ (t s : T) (x : X), u t x → u s x)
~~~

</details>

## S3

`Recheck.AnalectsStudy.forcedOrder`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L58)

若把先去的次序记为 r，则满足以下要求恰等于按兵 0、食 1、信 2 的严格小于关系排列。任何先后都不能倒转，兵先于另两项，食先于余下的信。

**范围**　模型限定三项，并把问答读作固定的先后关系。反向也从这三个序数复得各项要求。

~~~text
∀ (r : Recheck.AnalectsStudy.Provision → Recheck.AnalectsStudy.Provision → Prop), Recheck.AnalectsStudy.ranked r ↔ ∀ (x y : Recheck.AnalectsStudy.Provision), r x y ↔ Recheck.AnalectsStudy.stage x < Recheck.AnalectsStudy.stage y
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (r : Recheck.AnalectsStudy.Provision → Recheck.AnalectsStudy.Provision → Prop), Iff (Recheck.AnalectsStudy.ranked r) (∀ (x y : Recheck.AnalectsStudy.Provision), Iff (r x y) (@LT.lt Nat instLTNat (Recheck.AnalectsStudy.stage x) (Recheck.AnalectsStudy.stage y)))
~~~

</details>

## S4

`Recheck.AnalectsStudy.unaskedPair`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L102)

可以有两种去取法，都在三项俱存时去兵、剩食与信时去食，而且有可选项就只取现存项。在只剩兵与信时，前一种去兵，后一种去信。

**范围**　子贡的两次追问没有出现这一组余项。此例保留这两次回答，查明它们对别种余项的约束。

~~~text
∃ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), ∃ (g : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f ∧ Recheck.AnalectsStudy.responses g ∧ f { hasArms := true, hasFood := false, hasTrust := true } = Recheck.AnalectsStudy.Provision.arms ∧ g { hasArms := true, hasFood := false, hasTrust := true } = Recheck.AnalectsStudy.Provision.trust
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision) fun (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision) => @Exists (Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision) fun (g : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision) => And (Recheck.AnalectsStudy.responses f) (And (Recheck.AnalectsStudy.responses g) (And (@Eq Recheck.AnalectsStudy.Provision (f (Recheck.AnalectsStudy.Left.mk true false true)) Recheck.AnalectsStudy.Provision.arms) (@Eq Recheck.AnalectsStudy.Provision (g (Recheck.AnalectsStudy.Left.mk true false true)) Recheck.AnalectsStudy.Provision.trust)))
~~~

</details>

## S5

`Recheck.AnalectsStudy.preservingTrust`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L119)

对符合两次回答且有余项便从中选取的去取法，「有信且还有兵或食时不去信」当且仅当凡有信时都按有兵先去兵、余下有食去食、只剩信才去信的次序选。

**范围**　两次回答已约束其中两种余项，保信要求再决定兵与信并存而无食的一种。

~~~text
∀ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f → (Recheck.AnalectsStudy.savesTrust f ↔ ∀ (m : Recheck.AnalectsStudy.Left), m.hasTrust = true → f m = Recheck.AnalectsStudy.ordinary m)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f → Iff (Recheck.AnalectsStudy.savesTrust f) (∀ (m : Recheck.AnalectsStudy.Left), @Eq Bool m.hasTrust true → @Eq Recheck.AnalectsStudy.Provision (f m) (Recheck.AnalectsStudy.ordinary m))
~~~

</details>

## S6

`Recheck.AnalectsStudy.withoutTrust`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L140)

有一种去取法遵守两次回答，有余项便从中选取，有信且有别项时保信，却在只有兵和食时去食。

**范围**　没有信时，保信条件不再限制兵食的去取。

~~~text
∃ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f ∧ Recheck.AnalectsStudy.savesTrust f ∧ f { hasArms := true, hasFood := true, hasTrust := false } = Recheck.AnalectsStudy.Provision.food
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision) fun (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision) => And (Recheck.AnalectsStudy.responses f) (And (Recheck.AnalectsStudy.savesTrust f) (@Eq Recheck.AnalectsStudy.Provision (f (Recheck.AnalectsStudy.Left.mk true true false)) Recheck.AnalectsStudy.Provision.food))
~~~

</details>

## S7

`Recheck.AnalectsStudy.useSameSpeech`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L162)

若每个名都有说法，每个名下的每种说法又都有可行之事，则每个名都能找到一种说法和一件据此可行的事。

**范围**　由名到言、由言到事，两步共用刚才取到的那一说法。

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), Recheck.AnalectsStudy.bothSteps say doable → Recheck.AnalectsStudy.throughSpeech say doable
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), @Recheck.AnalectsStudy.bothSteps N W A say doable → @Recheck.AnalectsStudy.throughSpeech N W A say doable
~~~

</details>

## S8

`Recheck.AnalectsStudy.alternateSpeech`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L170)

设每个名已有一条由言及事的通路。每名有言且其每种说法均可行，当且仅当同一名下任取两种说法，只要第一种可行，第二种也有可行之事。

**范围**　由第一种换到第二种时可以另取一件事。保留的是可行性。

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), Recheck.AnalectsStudy.throughSpeech say doable → (Recheck.AnalectsStudy.bothSteps say doable ↔ ∀ (n : N) (w v : W), say n w → say n v → (∃ (a : A), doable w a) → ∃ (b : A), doable v b)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), @Recheck.AnalectsStudy.throughSpeech N W A say doable → Iff (@Recheck.AnalectsStudy.bothSteps N W A say doable) (∀ (n : N) (w v : W), say n w → say n v → (@Exists A fun (a : A) => doable w a) → @Exists A fun (b : A) => doable v b)
~~~

</details>

## S9

`Recheck.AnalectsStudy.twoWaysToSpeak`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L186)

可以只设一个名、两种说法和一件事，安排名、言、事的关系，使每个名都能经某种说法通到可行之事，但「每名有言，且每个名下实际有的每种说法都通到可行之事」不成立。

**范围**　同一名的两种说法中只有一种通到那件事，就足以使两个条件分开。

~~~text
∃ (s : Unit → Bool → Prop), ∃ (d : Bool → Unit → Prop), Recheck.AnalectsStudy.throughSpeech s d ∧ ¬Recheck.AnalectsStudy.bothSteps s d
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
@Exists (Unit → Bool → Prop) fun (s : Unit → Bool → Prop) => @Exists (Bool → Unit → Prop) fun (d : Bool → Unit → Prop) => And (@Recheck.AnalectsStudy.throughSpeech Unit Bool Unit s d) (Not (@Recheck.AnalectsStudy.bothSteps Unit Bool Unit s d))
~~~

</details>

## S10

`Recheck.AnalectsStudy.sameRecord`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L204)

一份处置记录同时符合一概以德相报与以德报德、以直报怨两种办法，当且仅当每次报德的处置都合乎德，每次报怨的同一处置都兼合德与直。

**范围**　逐次检验准则容许哪种行为。准则在这次处置上相容，仍可各自容许别的做法。

~~~text
∀ {I R B : Type} (d z : R) (k : I → Bool) (p : I → R → B → Prop) (f : I → B), Recheck.AnalectsStudy.explained (fun (x : Bool) => d) p k f ∧ Recheck.AnalectsStudy.explained (fun (b : Bool) => if b = true then d else z) p k f ↔ (∀ (i : I), k i = true → p i d (f i)) ∧ ∀ (i : I), k i = false → p i d (f i) ∧ p i z (f i)
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I R B : Type} (d z : R) (k : I → Bool) (p : I → R → B → Prop) (f : I → B), Iff (And (@Recheck.AnalectsStudy.explained I R B (fun (x : Bool) => d) p k f) (@Recheck.AnalectsStudy.explained I R B (fun (b : Bool) => @ite R (@Eq Bool b true) (instDecidableEqBool b true) d z) p k f)) (And (∀ (i : I), @Eq Bool (k i) true → p i d (f i)) (∀ (i : I), @Eq Bool (k i) false → And (p i d (f i)) (p i z (f i))))
~~~

</details>

## S11

`Recheck.AnalectsStudy.canCoincide`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L225)

有一份完整处置记录同时合于两种办法，当且仅当每次遭遇都有至少一种处置既合乎德，又合乎此次按所遇之德或怨分别采用的德或直。

**范围**　反向须为每次遭遇各选一种相容处置。同一记录逐次选取，可以随所遇而变。

~~~text
∀ {I R B : Type} (d z : R) (k : I → Bool) (p : I → R → B → Prop), (∃ (f : I → B), Recheck.AnalectsStudy.explained (fun (x : Bool) => d) p k f ∧ Recheck.AnalectsStudy.explained (fun (b : Bool) => if b = true then d else z) p k f) ↔ ∀ (i : I), ∃ (b : B), p i d b ∧ p i (if k i = true then d else z) b
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {I R B : Type} (d z : R) (k : I → Bool) (p : I → R → B → Prop), Iff (@Exists (I → B) fun (f : I → B) => And (@Recheck.AnalectsStudy.explained I R B (fun (x : Bool) => d) p k f) (@Recheck.AnalectsStudy.explained I R B (fun (b : Bool) => @ite R (@Eq Bool b true) (instDecidableEqBool b true) d z) p k f)) (∀ (i : I), @Exists B fun (b : B) => And (p i d b) (p i (@ite R (@Eq Bool (k i) true) (instDecidableEqBool (k i) true) d z) b))
~~~

</details>
