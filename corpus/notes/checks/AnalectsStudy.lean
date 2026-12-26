namespace Recheck.AnalectsStudy

/- 〈衛靈公〉的「終身行之」。
行事者固定，T 是场合，Y 是对方，X 是所施的事。 -/
variable {T X Y : Type}

def observe (averse : T → X → Prop) (act : T → Y → X → Prop) : Prop :=
  ∀ t b x, averse t x → ¬ act t b x

def joinTimes (averse : T → X → Prop) (act : T → Y → X → Prop) : Prop :=
  ∀ x, (∃ t, averse t x) → ¬ ∃ t b, act t b x

theorem forEachTime (u : T → X → Prop) (d : T → Y → X → Prop) :
    observe u d ↔ ¬ ∃ t b x, u t x ∧ d t b x := by
  constructor
  · rintro h ⟨t,b,x,hu,hd⟩
    exact h t b x hu hd
  · intro h t b x hu hd
    exact h ⟨t,b,x,hu,hd⟩

/-- 抹去行动与不欲的日期，何时仍能评断任一行动记录？ -/
theorem forgettingTime (u : T → X → Prop) :
    (∀ d : T → Unit → X → Prop, observe u d ↔ joinTimes u d) ↔
    (∀ t s x, u t x → u s x) := by
  constructor
  · intro all t s x ht
    apply Classical.byContradiction
    intro hs
    have ok : observe (Y := Unit) u (fun r _ y => r = s ∧ y = x) := by
      rintro r _ y hu ⟨rfl,rfl⟩
      exact hs hu
    exact (all _).mp ok x ⟨t, ht⟩ ⟨s, (), rfl, rfl⟩
  · intro same d
    constructor
    · rintro h x ⟨t,hu⟩ ⟨s,b,hd⟩
      exact h s b x (same t s x hu) hd
    · intro h t b x hu hd
      exact h x ⟨t,hu⟩ ⟨t,b,hd⟩

/- 〈顏淵〉「必不得已而去，於斯三者何先？」 -/
inductive Provision where
  | arms | food | trust
  deriving DecidableEq
open Provision

/-- r a b 表示若非舍弃不可，则应先舍 a 后舍 b。
这是把两回答读作固定严格先后的附加假设。 -/
def ranked (r : Provision → Provision → Prop) : Prop :=
  (∀ a b, r a b → ¬ r b a) ∧
  (∀ x, x ≠ arms → r arms x) ∧
  (∀ x, x ≠ arms → x ≠ food → r food x)

def stage : Provision → Nat
  | arms => 0
  | food => 1
  | trust => 2

theorem forcedOrder (r : Provision → Provision → Prop) :
    ranked r ↔ ∀ x y, r x y ↔ stage x < stage y := by
  constructor
  · rintro ⟨ha,hb,hf⟩
    have no (a) : ¬ r a a := fun p => ha a a p p
    have af := hb food (by decide)
    have at' := hb trust (by decide)
    have ft := hf trust (by decide) (by decide)
    have fa := ha _ _ af
    have ta := ha _ _ at'
    have tf := ha _ _ ft
    intro x y
    cases x <;> cases y <;> simp [stage, no, af, at', ft, fa, ta, tf]
  · intro h
    refine ⟨fun a b hab hba => ?_, ?_, ?_⟩
    · exact Nat.lt_asymm ((h a b).mp hab) ((h b a).mp hba)
    · intro x hx
      apply (h _ _).mpr
      cases x <;> simp_all [stage]
    · intro x hx hy
      apply (h _ _).mpr
      cases x <;> simp_all [stage]

/-- 只记录不得已时从手头几项中去掉哪一项，未问到的二选仍未确定。 -/
structure Left where
  hasArms : Bool
  hasFood : Bool
  hasTrust : Bool

def Left.has (menu : Left) : Provision → Bool
  | arms => menu.hasArms
  | food => menu.hasFood
  | trust => menu.hasTrust

def responses (choose : Left → Provision) : Prop :=
  choose ⟨true,true,true⟩ = arms ∧ choose ⟨false,true,true⟩ = food ∧
  ∀ m : Left, (∃ x, m.has x = true) → m.has (choose m) = true

def ordinary (m : Left) : Provision :=
  if m.hasArms then arms else if m.hasFood then food else trust

def afterLossOfFood (m : Left) : Provision :=
  if !m.hasFood && m.hasTrust then trust else ordinary m

theorem unaskedPair :
    ∃ f g : Left → Provision, responses f ∧ responses g ∧
      f ⟨true,false,true⟩ = arms ∧ g ⟨true,false,true⟩ = trust := by
  have hf : responses ordinary := by
    refine ⟨rfl,rfl,?_⟩
    rintro ⟨a,b,c⟩ ⟨x,h⟩
    cases a <;> cases b <;> cases c <;> first | rfl | cases x <;> contradiction
  have hg : responses afterLossOfFood := by
    refine ⟨rfl,rfl,?_⟩
    rintro ⟨a,b,c⟩ ⟨x,h⟩
    cases a <;> cases b <;> cases c <;> first | rfl | cases x <;> contradiction
  exact ⟨ordinary,afterLossOfFood,hf,hg,rfl,rfl⟩

/-- 如果另有一项可去便保留信。这里只约束仍有信可保的场合。 -/
def savesTrust (f : Left → Provision) :=
  ∀ m : Left, m.hasTrust = true → (m.hasArms = true ∨ m.hasFood = true) → f m ≠ trust

theorem preservingTrust (f : Left → Provision) (ok : responses f) :
    savesTrust f ↔ ∀ m : Left, m.hasTrust = true → f m = ordinary m := by
  constructor
  · rintro stay ⟨a,b,c⟩ hc
    change c = true at hc
    subst c
    have valid := ok.2.2 ⟨a,b,true⟩ ⟨trust,rfl⟩
    cases a <;> cases b
    · cases e : f ⟨false,false,true⟩ <;> rw [e] at valid <;> first | rfl | contradiction
    · exact ok.2.1
    · have keep := stay ⟨true,false,true⟩ rfl (Or.inl rfl)
      cases e : f ⟨true,false,true⟩
      · rfl
      · rw [e] at valid; contradiction
      · exact False.elim (keep e)
    · exact ok.1
  · rintro h ⟨a,b,c⟩ hc hor
    rw [h _ hc]
    cases a <;> cases b <;> simp_all [ordinary]

/-- 剩兵与食而无信时，保信条件没有适用。 -/
theorem withoutTrust :
    ∃ f : Left → Provision, responses f ∧ savesTrust f ∧ f ⟨true,true,false⟩ = food := by
  let f := fun m : Left => if !m.hasTrust && m.hasFood then food else ordinary m
  have h : responses f := by
    refine ⟨rfl,rfl,?_⟩
    rintro ⟨a,b,c⟩ ⟨x,hx⟩
    cases a <;> cases b <;> cases c <;> first | rfl | cases x <;> contradiction
  refine ⟨f,h,(preservingTrust f h).mpr ?_,rfl⟩
  rintro ⟨a,b,c⟩ hc
  change c = true at hc
  subst c
  rfl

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

/-- 从每名有一种可施行的说法回推每一种说法皆可行，须有关于同名说法的条件。 -/
theorem alternateSpeech (say : N → W → Prop) (doable : W → A → Prop)
    (one : throughSpeech say doable) :
    bothSteps say doable ↔
    (∀ n w v, say n w → say n v → (∃ a, doable w a) → ∃ b, doable v b) := by
  constructor
  · rintro ⟨_,h⟩ n _ v _ hv _
    exact h n v hv
  · intro pass
    constructor
    · intro n
      obtain ⟨w,_,hw,_⟩ := one n
      exact ⟨w,hw⟩
    · intro n v hv
      obtain ⟨w,a,hw,ha⟩ := one n
      exact pass n w v hw hv ⟨a,ha⟩

theorem twoWaysToSpeak :
    ∃ s : Unit → Bool → Prop, ∃ d : Bool → Unit → Prop,
      throughSpeech s d ∧ ¬ bothSteps s d := by
  refine ⟨fun _ _ => True,fun w _ => w = true,fun _ => ⟨true,(),trivial,rfl⟩,?_⟩
  rintro ⟨_,h⟩
  obtain ⟨_,bad⟩ := h () false trivial
  contradiction

/- 〈憲問〉两种答语。准则的名称、许可的做法与观察记录分三层。
false 指有怨，true 指受德。每次遭遇仍可有自己的情形 i。 -/
variable {I R B : Type}

def explained (reason : Bool → R) (allows : I → R → B → Prop)
    (kind : I → Bool) (done : I → B) :=
  ∀ i, allows i (reason (kind i)) (done i)

/-- 同一批处置可以同时符合两个读法，确切地说是每次报怨皆见两准则重合，
每次报德都合共同的准则。 -/
theorem sameRecord (d z : R) (k : I → Bool)
    (p : I → R → B → Prop) (f : I → B) :
    (explained (fun _ => d) p k f ∧ explained (fun b => if b then d else z) p k f) ↔
    (∀ i, k i = true → p i d (f i)) ∧
    (∀ i, k i = false → p i d (f i) ∧ p i z (f i)) := by
  constructor
  · rintro ⟨hd,hz⟩
    exact ⟨fun i _ => hd i, fun i h => ⟨hd i, by simpa [h] using hz i⟩⟩
  · rintro ⟨hb,hr⟩
    constructor
    · intro i
      cases h : k i with
      | false => exact (hr i h).1
      | true => exact hb i h
    · intro i
      cases h : k i with
      | false => exact (hr i h).2
      | true => exact hb i h

/-- 一份只记处置的记录对每次遭遇都留下一种两可的做法。反之，
若每处都能选出兼容的做法，就能按处作选择得到这样一份记录。 -/
theorem canCoincide (d z : R) (k : I → Bool) (p : I → R → B → Prop) :
    (∃ f, explained (fun _ => d) p k f ∧ explained (fun b => if b then d else z) p k f) ↔
    (∀ i, ∃ b, p i d b ∧ p i (if k i then d else z) b) := by
  constructor
  · rintro ⟨f,hd,hz⟩ i
    exact ⟨f i,hd i,hz i⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i), fun i => (Classical.choose_spec (h i)).1,
      fun i => (Classical.choose_spec (h i)).2⟩

end Recheck.AnalectsStudy
