# 《论语》　师弟之间的问答、礼的实行和从政的条件　·　AnalectsStudy

[校记与原典位置](../AnalectsStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/AnalectsStudy.lean)

## S1

`Recheck.AnalectsStudy.forEachTime`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L13)

在每个时点都不以当时自己所不欲者施于人，等价于找不到一个时点、一位受者和一件事，使自己当时不欲这件事又在当时把它施于这位受者。

**范围**　「己所不欲」和「施于人」共用一个时点。这里检验按时点记录的遵行情形。

~~~text
∀ {T X Y : Type} (u : T → X → Prop) (d : T → Y → X → Prop), Recheck.AnalectsStudy.observe u d ↔ ¬∃ (t : T), ∃ (b : Y), ∃ (x : X), u t x ∧ d t b x
~~~

## S2

`Recheck.AnalectsStudy.forgettingTime`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L22)

把受者限为一个，任意行动记录按时点检查和合并各时点检查都等价，当且仅当任一时点所不欲者在其他任一时点也都不欲。

**范围**　合并后，曾经不欲的一件事只要在任意时点施过，就被计为违背。对任意记录的量化使时点间的差异可以显出。

~~~text
∀ {T X : Type} (u : T → X → Prop), (∀ (d : T → Unit → X → Prop), Recheck.AnalectsStudy.observe u d ↔ Recheck.AnalectsStudy.joinTimes u d) ↔ ∀ (t s : T) (x : X), u t x → u s x
~~~

## S3

`Recheck.AnalectsStudy.forcedOrder`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L58)

若把先去的次序记为 r，则满足以下要求恰等于按兵 0、食 1、信 2 的严格小于关系排列。任何先后都不能倒转，兵先于另两项，食先于余下的信。

**范围**　模型限定三项，并把问答读作固定的先后关系。反向也从这三个序数复得各项要求。

~~~text
∀ (r : Recheck.AnalectsStudy.Provision → Recheck.AnalectsStudy.Provision → Prop), Recheck.AnalectsStudy.ranked r ↔ ∀ (x y : Recheck.AnalectsStudy.Provision), r x y ↔ Recheck.AnalectsStudy.stage x < Recheck.AnalectsStudy.stage y
~~~

## S4

`Recheck.AnalectsStudy.unaskedPair`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L102)

可以有两种去取法，都在三项俱存时去兵、剩食与信时去食，而且有可选项就只取现存项。在只剩兵与信时，前一种去兵，后一种去信。

**范围**　子贡的两次追问没有出现这一组余项。此例保留这两次回答，查明它们对别种余项的约束。

~~~text
∃ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), ∃ (g : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f ∧ Recheck.AnalectsStudy.responses g ∧ f { hasArms := true, hasFood := false, hasTrust := true } = Recheck.AnalectsStudy.Provision.arms ∧ g { hasArms := true, hasFood := false, hasTrust := true } = Recheck.AnalectsStudy.Provision.trust
~~~

## S5

`Recheck.AnalectsStudy.preservingTrust`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L119)

对符合两次回答且有余项便从中选取的去取法，「有信且还有兵或食时不去信」当且仅当凡有信时都按有兵先去兵、余下有食去食、只剩信才去信的次序选。

**范围**　两次回答已约束其中两种余项，保信要求再决定兵与信并存而无食的一种。

~~~text
∀ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f → (Recheck.AnalectsStudy.savesTrust f ↔ ∀ (m : Recheck.AnalectsStudy.Left), m.hasTrust = true → f m = Recheck.AnalectsStudy.ordinary m)
~~~

## S6

`Recheck.AnalectsStudy.withoutTrust`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L140)

有一种去取法遵守两次回答，有余项便从中选取，有信且有别项时保信，却在只有兵和食时去食。

**范围**　没有信时，保信条件不再限制兵食的去取。

~~~text
∃ (f : Recheck.AnalectsStudy.Left → Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.responses f ∧ Recheck.AnalectsStudy.savesTrust f ∧ f { hasArms := true, hasFood := true, hasTrust := false } = Recheck.AnalectsStudy.Provision.food
~~~

## S7

`Recheck.AnalectsStudy.useSameSpeech`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L162)

若每个名都有说法，每个名下的每种说法又都有可行之事，则每个名都能找到一种说法和一件据此可行的事。

**范围**　由名到言、由言到事，两步共用刚才取到的那一说法。

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), Recheck.AnalectsStudy.bothSteps say doable → Recheck.AnalectsStudy.throughSpeech say doable
~~~

## S8

`Recheck.AnalectsStudy.alternateSpeech`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L170)

设每个名已有一条由言及事的通路。每名有言且其每种说法均可行，当且仅当同一名下任取两种说法，只要第一种可行，第二种也有可行之事。

**范围**　由第一种换到第二种时可以另取一件事。保留的是可行性。

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), Recheck.AnalectsStudy.throughSpeech say doable → (Recheck.AnalectsStudy.bothSteps say doable ↔ ∀ (n : N) (w v : W), say n w → say n v → (∃ (a : A), doable w a) → ∃ (b : A), doable v b)
~~~

## S9

`Recheck.AnalectsStudy.twoWaysToSpeak`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L186)

可以只设一个名、两种说法和一件事，安排名、言、事的关系，使每个名都能经某种说法通到可行之事，但「每名有言，且每个名下实际有的每种说法都通到可行之事」不成立。

**范围**　同一名的两种说法中只有一种通到那件事，就足以使两个条件分开。

~~~text
∃ (s : Unit → Bool → Prop), ∃ (d : Bool → Unit → Prop), Recheck.AnalectsStudy.throughSpeech s d ∧ ¬Recheck.AnalectsStudy.bothSteps s d
~~~

## S10

`Recheck.AnalectsStudy.sameRecord`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L204)

一份处置记录同时符合一概以德相报与以德报德、以直报怨两种办法，当且仅当每次报德的处置都合乎德，每次报怨的同一处置都兼合德与直。

**范围**　逐次检验准则容许哪种行为。准则在这次处置上相容，仍可各自容许别的做法。

~~~text
∀ {I R B : Type} (d z : R) (k : I → Bool) (p : I → R → B → Prop) (f : I → B), Recheck.AnalectsStudy.explained (fun (x : Bool) => d) p k f ∧ Recheck.AnalectsStudy.explained (fun (b : Bool) => if b = true then d else z) p k f ↔ (∀ (i : I), k i = true → p i d (f i)) ∧ ∀ (i : I), k i = false → p i d (f i) ∧ p i z (f i)
~~~

## S11

`Recheck.AnalectsStudy.canCoincide`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L225)

有一份完整处置记录同时合于两种办法，当且仅当每次遭遇都有至少一种处置既合乎德，又合乎此次按所遇之德或怨分别采用的德或直。

**范围**　反向须为每次遭遇各选一种相容处置。同一记录逐次选取，可以随所遇而变。

~~~text
∀ {I R B : Type} (d z : R) (k : I → Bool) (p : I → R → B → Prop), (∃ (f : I → B), Recheck.AnalectsStudy.explained (fun (x : Bool) => d) p k f ∧ Recheck.AnalectsStudy.explained (fun (b : Bool) => if b = true then d else z) p k f) ↔ ∀ (i : I), ∃ (b : B), p i d b ∧ p i (if k i = true then d else z) b
~~~
