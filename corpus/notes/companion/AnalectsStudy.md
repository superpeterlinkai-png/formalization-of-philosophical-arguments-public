# 《论语》　师弟之间的问答、礼的实行和从政的条件　·　AnalectsStudy

[校记与原典位置](../AnalectsStudy.md) · [逐条读法总目](../COMPANION.md) · [源文件](../checks/AnalectsStudy.lean)

## S1

`Recheck.AnalectsStudy.forEachTime`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L10)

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

`Recheck.AnalectsStudy.practisingShu`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L20)

设每逢自己不愿受某事，就不该施给他人，每次又都依此而行，则找不到一时一事是当时自己不愿受而又曾在那时施于他人的。

**范围**　两处答语都有「勿施」。公式中说应当怎样做是一层，确实照做又是一项前提。

~~~text
∀ {T X Y : Type} (averse : T → X → Prop) (forbidden act : T → Y → X → Prop), (∀ (t : T) (b : Y) (x : X), averse t x → forbidden t b x) → (∀ (t : T) (b : Y) (x : X), forbidden t b x → ¬act t b x) → ¬∃ (t : T), ∃ (b : Y), ∃ (x : X), averse t x ∧ act t b x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {T X Y : Type} (averse : T → X → Prop) (forbidden act : T → Y → X → Prop), (∀ (t : T) (b : Y) (x : X), averse t x → forbidden t b x) → (∀ (t : T) (b : Y) (x : X), forbidden t b x → Not (act t b x)) → Not (@Exists T fun (t : T) => @Exists Y fun (b : Y) => @Exists X fun (x : X) => And (averse t x) (act t b x))
~~~

</details>

## S3

`Recheck.AnalectsStudy.afterArms`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L40)

原有兵、食、信三项，撤去兵后，留下的恰是食与信。

**范围**　retain 取原有的项目而除去答语所指的一项。三者在此是不同的项目。

~~~text
∀ (x : Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms x ↔ x = Recheck.AnalectsStudy.Provision.food ∨ x = Recheck.AnalectsStudy.Provision.trust
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.AnalectsStudy.Provision), Iff (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms x) (Or (@Eq Recheck.AnalectsStudy.Provision x Recheck.AnalectsStudy.Provision.food) (@Eq Recheck.AnalectsStudy.Provision x Recheck.AnalectsStudy.Provision.trust))
~~~

</details>

## S4

`Recheck.AnalectsStudy.afterFood`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L45)

把去兵所余的两项再去掉食，留下的恰是信。

**范围**　「二者」承接第一答，此式用到 afterArms。

~~~text
∀ (x : Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.retain (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) Recheck.AnalectsStudy.Provision.food x ↔ x = Recheck.AnalectsStudy.Provision.trust
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (x : Recheck.AnalectsStudy.Provision), Iff (Recheck.AnalectsStudy.retain (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) Recheck.AnalectsStudy.Provision.food x) (@Eq Recheck.AnalectsStudy.Provision x Recheck.AnalectsStudy.Provision.trust)
~~~

</details>

## S5

`Recheck.AnalectsStudy.twoNecessities`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L53)

设三项中非去一项不可时答去兵，去兵后所余各项中非再去一项不可时答去食。若两次情势各如所问，就有前后两答，后一答针对前一答所余的项目，两次之后只留下信。

**范围**　第一个不得已与第二个不得已分别给出。这里只沿子贡问过的两步走。

~~~text
∀ (forced : (Recheck.AnalectsStudy.Provision → Prop) → Prop) (r : (Recheck.AnalectsStudy.Provision → Prop) → Recheck.AnalectsStudy.Provision → Prop), (forced Recheck.AnalectsStudy.three → r Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) → (forced (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) → r (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) Recheck.AnalectsStudy.Provision.food) → forced Recheck.AnalectsStudy.three → forced (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) → ∃ (a : Recheck.AnalectsStudy.Provision), ∃ (b : Recheck.AnalectsStudy.Provision), r Recheck.AnalectsStudy.three a ∧ r (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three a) b ∧ ∀ (x : Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.retain (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three a) b x ↔ x = Recheck.AnalectsStudy.Provision.trust
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (forced : (Recheck.AnalectsStudy.Provision → Prop) → Prop) (r : (Recheck.AnalectsStudy.Provision → Prop) → Recheck.AnalectsStudy.Provision → Prop), (forced Recheck.AnalectsStudy.three → r Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) → (forced (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) → r (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) Recheck.AnalectsStudy.Provision.food) → forced Recheck.AnalectsStudy.three → forced (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) → @Exists Recheck.AnalectsStudy.Provision fun (a : Recheck.AnalectsStudy.Provision) => @Exists Recheck.AnalectsStudy.Provision fun (b : Recheck.AnalectsStudy.Provision) => And (r Recheck.AnalectsStudy.three a) (And (r (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three a) b) (∀ (x : Recheck.AnalectsStudy.Provision), Iff (Recheck.AnalectsStudy.retain (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three a) b x) (@Eq Recheck.AnalectsStudy.Provision x Recheck.AnalectsStudy.Provision.trust)))
~~~

</details>

## S6

`Recheck.AnalectsStudy.whatRemains`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L64)

若没有信便不能立，又有能立这一条件，则先去兵再去食所余的各项条件都具备。

**范围**　留下的只有信。取「不立」为不能立，立须有信一层用经典反证。

~~~text
∀ (inPlace : Recheck.AnalectsStudy.Provision → Prop) (stand : Prop), (¬inPlace Recheck.AnalectsStudy.Provision.trust → ¬stand) → stand → ∀ (x : Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.retain (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) Recheck.AnalectsStudy.Provision.food x → inPlace x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ (inPlace : Recheck.AnalectsStudy.Provision → Prop) (stand : Prop), (Not (inPlace Recheck.AnalectsStudy.Provision.trust) → Not stand) → stand → ∀ (x : Recheck.AnalectsStudy.Provision), Recheck.AnalectsStudy.retain (Recheck.AnalectsStudy.retain Recheck.AnalectsStudy.three Recheck.AnalectsStudy.Provision.arms) Recheck.AnalectsStudy.Provision.food x → inPlace x
~~~

</details>

## S7

`Recheck.AnalectsStudy.useSameSpeech`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L80)

若每个名都有说法，每个名下的每种说法又都有可行之事，则每个名都能找到一种说法和一件据此可行的事。

**范围**　取君子实际采用的说法，下句「言之」仍指这一说法。可行指有办法落实。

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), Recheck.AnalectsStudy.bothSteps say doable → Recheck.AnalectsStudy.throughSpeech say doable
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {N W A : Type} (say : N → W → Prop) (doable : W → A → Prop), @Recheck.AnalectsStudy.bothSteps N W A say doable → @Recheck.AnalectsStudy.throughSpeech N W A say doable
~~~

</details>

## S8

`Recheck.AnalectsStudy.whereKnowledgeEnds`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L89)

若凡自己不知的事都应存而不论，又确实对这些事不加断言，就没有一件事是自己所不知而竟作了断言的。

**范围**　存而不论是对「闕如」的取义。孔子这句话是在回答子路。

~~~text
∀ {X : Type} (knows leaveOpen asserts : X → Prop), (∀ (x : X), ¬knows x → leaveOpen x) → (∀ (x : X), leaveOpen x → ¬asserts x) → ¬∃ (x : X), ¬knows x ∧ asserts x
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {X : Type} (knows leaveOpen asserts : X → Prop), (∀ (x : X), Not (knows x) → leaveOpen x) → (∀ (x : X), leaveOpen x → Not (asserts x)) → Not (@Exists X fun (x : X) => And (Not (knows x)) (asserts x))
~~~

</details>

## S9

`Recheck.AnalectsStudy.ranYouAtCourt`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L98)

若属国政的，孔子都该与闻，而他未与闻冉有所说的那件事，则此事不属国政。

**范围**　「其與聞之」有推测语气，公式取作条件句。未与闻是从对答中补出的前提。

~~~text
∀ {E : Type} (government informed : E → Prop), (∀ (e : E), government e → informed e) → ∀ (e : E), ¬informed e → ¬government e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} (government informed : E → Prop), (∀ (e : E), government e → informed e) → ∀ (e : E), Not (informed e) → Not (government e)
~~~

</details>

## S10

`Recheck.AnalectsStudy.judgingResentment`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L107)

若凡遇怨时采用的处置都合乎直，而合乎直的处置都出于公心且不循私意，那么每次遇怨所取的处置都出于公心且不循私意。

**范围**　依朱熹的解释，爱憎取舍都在直的要求之下。首项前提限定为依答语而行。

~~~text
∀ {E A : Type} (resent : E → Prop) (adopt straight impartial privateAim : E → A → Prop), (∀ (e : E) (a : A), resent e → adopt e a → straight e a) → (∀ (e : E) (a : A), straight e a → impartial e a ∧ ¬privateAim e a) → ∀ (e : E) (a : A), resent e → adopt e a → impartial e a ∧ ¬privateAim e a
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E A : Type} (resent : E → Prop) (adopt straight impartial privateAim : E → A → Prop), (∀ (e : E) (a : A), resent e → adopt e a → straight e a) → (∀ (e : E) (a : A), straight e a → And (impartial e a) (Not (privateAim e a))) → ∀ (e : E) (a : A), resent e → adopt e a → And (impartial e a) (Not (privateAim e a))
~~~

</details>

## S11

`Recheck.AnalectsStudy.repayingKindness`　[Lean 声明与证明](../checks/AnalectsStudy.lean#L116)

若有一件怨可以不报，所有恩惠又都不许不报，就有一件可以不报的怨不属于这里说的受恩。

**范围**　把朱熹的结语按许可和要求读，所指的是同一件事。

~~~text
∀ {E : Type} (resent favour mayOmit : E → Prop), (∃ (e : E), resent e ∧ mayOmit e) → (∀ (e : E), favour e → ¬mayOmit e) → ∃ (e : E), resent e ∧ mayOmit e ∧ ¬favour e
~~~

<details><summary>显示 Lean 隐含的参数与实例</summary>

~~~text
∀ {E : Type} (resent favour mayOmit : E → Prop), (@Exists E fun (e : E) => And (resent e) (mayOmit e)) → (∀ (e : E), favour e → Not (mayOmit e)) → @Exists E fun (e : E) => And (resent e) (And (mayOmit e) (Not (favour e)))
~~~

</details>
