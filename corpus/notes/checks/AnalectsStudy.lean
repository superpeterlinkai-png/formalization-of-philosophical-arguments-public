namespace Recheck.AnalectsStudy

/- 〈衛靈公〉的「終身行之」。
行事者固定，T 是场合，Y 是对方，X 是所施的事。 -/
variable {T X Y : Type}

def observe (averse : T → X → Prop) (act : T → Y → X → Prop) : Prop :=
  ∀ t b x, averse t x → ¬ act t b x

theorem forEachTime (u : T → X → Prop) (d : T → Y → X → Prop) :
    observe u d ↔ ¬ ∃ t b x, u t x ∧ d t b x := by
  constructor
  · rintro h ⟨t,b,x,hu,hd⟩
    exact h t b x hu hd
  · intro h t b x hu hd
    exact h ⟨t,b,x,hu,hd⟩

/-- 仲弓、子贡所得答语中同一句「勿施於人」。
    这里逐次写出所当戒与确有遵行，后者单列为前提。 -/
theorem practisingShu (averse : T → X → Prop) (forbidden act : T → Y → X → Prop)
    (saying : ∀ t b x, averse t x → forbidden t b x)
    (abide : ∀ t b x, forbidden t b x → ¬act t b x) :
    ¬ ∃ t b x, averse t x ∧ act t b x := by
  apply (forEachTime averse act).mp
  exact fun t b x h => abide t b x (saying t b x h)

/- 〈顏淵〉十二之七。三项为政所需。
   retain 只记在答语中还留下哪些条件。 -/
inductive Provision where
  | arms | food | trust
  deriving DecidableEq
open Provision

def retain (haveNow : Provision → Prop) (giveUp : Provision) :=
  fun x => haveNow x ∧ x ≠ giveUp

def three (x : Provision) := x = food ∨ x = arms ∨ x = trust

/-- 「於斯三者」的第一次回答。 -/
theorem afterArms (x : Provision) :
    retain three arms x ↔ x = food ∨ x = trust := by
  cases x <;> simp [retain, three]

/-- 「於斯二者」承接去兵后的食与信。 -/
theorem afterFood (x : Provision) :
    retain (retain three arms) food x ↔ x = trust := by
  change (retain three arms x ∧ x ≠ food) ↔ x = trust
  rw [afterArms]
  cases x <;> simp

/-- 两答各有一次「必不得已」。r 记录在相应范围内如何作答。
    第二次不得已由子贡续问给出。 -/
theorem twoNecessities (forced : (Provision → Prop) → Prop)
    (r : (Provision → Prop) → Provision → Prop)
    (first : forced three → r three arms)
    (again : forced (retain three arms) → r (retain three arms) food)
    (must : forced three) (mustAgain : forced (retain three arms)) :
    ∃ a b, r three a ∧ r (retain three a) b ∧
      ∀ x, retain (retain three a) b x ↔ x = trust :=
  ⟨arms,food,first must,again mustAgain,afterFood⟩

/-- 「民無信不立」限定的是立所需的信。把两答留下的项目同
    这项必要条件联读。未以「去食」断言饥饿者可免一死。 -/
theorem whatRemains (inPlace : Provision → Prop) (stand : Prop)
    (need : ¬inPlace trust → ¬stand) (standing : stand) :
    ∀ x, retain (retain three arms) food x → inPlace x := by
  intro x left
  rw [(afterFood x).mp left]
  exact Classical.byContradiction (fun h => need h standing)

/- 「名之必可言也，言之必可行也」。言语作中介，分别保留其两边。 -/
variable {N W A : Type}

def throughSpeech (say : N → W → Prop) (doable : W → A → Prop) :=
  ∀ n, ∃ w a, say n w ∧ doable w a

def bothSteps (say : N → W → Prop) (doable : W → A → Prop) :=
  (∀ n, ∃ w, say n w) ∧ ∀ n w, say n w → ∃ a, doable w a

theorem useSameSpeech (say : N → W → Prop) (doable : W → A → Prop) :
    bothSteps say doable → throughSpeech say doable := by
  rintro ⟨h,k⟩ n
  obtain ⟨w,hw⟩ := h n
  obtain ⟨a,ha⟩ := k n w hw
  exact ⟨w,a,hw,ha⟩

/-- 〈子路〉十三之三，孔子先以「闕如」责由。
    leaveOpen 记应当存而不论，restrained 记发言时做到了这一点。 -/
theorem whereKnowledgeEnds {X : Type} (knows leaveOpen asserts : X → Prop)
    (caution : ∀ x, ¬knows x → leaveOpen x)
    (restrained : ∀ x, leaveOpen x → ¬asserts x) :
    ¬ ∃ x, ¬knows x ∧ asserts x := by
  rintro ⟨x,unknown,stated⟩
  exact restrained x (caution x unknown) stated

/-- 〈子路〉十三之十四。「如有政，雖不吾以，吾其與聞之」。
    若依这一反问读出孔子未与闻，还可循此排除「政」的说法。 -/
theorem ranYouAtCourt {E : Type} (government informed : E → Prop)
    (wouldHear : ∀ e, government e → informed e) (e : E)
    (unheard : ¬informed e) : ¬government e :=
  fun h => unheard (wouldHear e h)

/- 〈憲問〉十四之三六，依《論語集注》卷七所載「以直報怨」。
   直、德以下取朱熹釋義。 -/

/-- 「愛憎取捨，一以至公而無私」。 -/
theorem judgingResentment {E A : Type} (resent : E → Prop)
    (adopt straight impartial privateAim : E → A → Prop)
    (reply : ∀ e a, resent e → adopt e a → straight e a)
    (gloss : ∀ e a, straight e a → impartial e a ∧ ¬privateAim e a) :
    ∀ e a, resent e → adopt e a → impartial e a ∧ ¬privateAim e a :=
  fun e a h take => gloss e a (reply e a h take)

/-- 朱注「怨有不讎，而德無不報」。以可否不報來讀，
    同一套答語中，恩惠和怨各自對省去回報所作的規定有別。 -/
theorem repayingKindness {E : Type} (resent favour mayOmit : E → Prop)
    (someResentment : ∃ e, resent e ∧ mayOmit e)
    (repay : ∀ e, favour e → ¬mayOmit e) :
    ∃ e, resent e ∧ mayOmit e ∧ ¬favour e := by
  obtain ⟨e,h,allowed⟩ := someResentment
  exact ⟨e,h,allowed,fun good => repay e good allowed⟩

end Recheck.AnalectsStudy
