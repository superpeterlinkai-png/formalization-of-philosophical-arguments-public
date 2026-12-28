import chapters.Analects

namespace Synthesis.Analects
open Roundtrip.Analects

-- The interpretive steps are taken from the notes to 1.1 and 2.11.
structure Study (X : Type) where
  learned : X → Prop
  rehearsed : X → Prop
  fluent : X → Prop
  glad : X → Prop
  own : X → Prop
  fluency : ∀ x, learned x ∧ rehearsed x → fluent x
  pleasure : ∀ x, fluent x → glad x

theorem practiseWhatWasLearned {X : Type} (s : Study X) :
    ∀ x, s.learned x ∧ s.rehearsed x → s.fluent x ∧ s.glad x :=
  fun x h => ⟨s.fluency x h,s.pleasure x (s.fluency x h)⟩

theorem oneOwnLearning {X : Type} (s : Study X)
    (mastery : ∀ x, s.learned x ∧ s.rehearsed x → s.own x) :
    ∀ x, s.learned x ∧ s.rehearsed x → s.own x ∧ s.fluent x ∧ s.glad x :=
  fun x h => ⟨mastery x h,practiseWhatWasLearned s x h⟩

-- Zhu Xi's 每有新得 concerns the renewed study of these particular old lessons.
def newInReview {X : Type} (s : Study X) (recurrent : (X → Prop) → Prop) :=
  (∃ x, s.learned x ∧ s.rehearsed x) ∧ recurrent (fun x => s.learned x ∧ s.rehearsed x)

theorem oldAndNew {X : Type} (s : Study X)
    (mastery : ∀ x, s.learned x ∧ s.rehearsed x → s.own x)
    (recurrent : (X → Prop) → Prop) {answer teach : Prop}
    (old : ∀ x, s.learned x ∧ s.rehearsed x)
    (fresh : newInReview s recurrent)
    (response : (∀ x, s.own x) ∧ newInReview s recurrent → answer)
    (canTeach : answer → teach) :
    (∀ x, s.own x ∧ s.fluent x ∧ s.glad x) ∧ answer ∧ teach := by
  have gained := fun x => oneOwnLearning s mastery x (old x)
  have ample := response ⟨fun x => (gained x).1,fresh⟩
  exact ⟨gained,ample,canTeach ample⟩

/- The two occurrences of 其餘 in 2.18 have different domains. -/
def Remainder {X : Type} (encountered setAside careful : X → Prop) :=
  ∀ x, encountered x ∧ ¬ setAside x → careful x

theorem scopeOfCare {X : Type} (encountered setAside careful : X → Prop) :
    Remainder encountered setAside careful ↔
    ¬ ∃ x, encountered x ∧ ¬ setAside x ∧ ¬ careful x := by
  constructor
  · rintro h ⟨x,u,v,w⟩
    exact w (h x ⟨u,v⟩)
  · intro h x hx
    exact Classical.byContradiction fun bad => h ⟨x,hx.1,hx.2,bad⟩

theorem zizhangInstruction {X : Type} (hear doubt speak see risk act : X → Prop)
    (heard seen blameRare regretRare emolument : Prop)
    (speech : heard → (∀ x, hear x → ¬ doubt x → speak x) → blameRare)
    (deed : seen → (∀ x, see x → ¬ risk x → act x) → regretRare)
    (together : blameRare → regretRare → emolument) (h : heard) (s : seen)
    (hs : ¬ ∃ x, hear x ∧ ¬ doubt x ∧ ¬ speak x)
    (ha : ¬ ∃ x, see x ∧ ¬ risk x ∧ ¬ act x) :
    blameRare ∧ regretRare ∧ emolument :=
  whatRemainsOfHearingAndSeeing X hear doubt speak see risk act heard seen blameRare
    regretRare emolument speech deed together h s
    ((scopeOfCare _ _ _).mpr hs) ((scopeOfCare _ _ _).mpr ha)

/- In 12.1 the injunction and acting on it are two distinct premises. -/
theorem respectingTheBan {C : Type} (offence prohibited done : C → Prop)
    (injunction : ∀ c, offence c → prohibited c)
    (kept : ∀ c, prohibited c → ¬ done c) :
    ¬ ∃ c, offence c ∧ done c := by
  rintro ⟨c,bad,did⟩
  exact kept c (injunction c bad) did

theorem fourPractices {X : Type} (against forbid act : Fin 4 → X → Prop)
    (rule : ∀ i x, against i x → forbid i x)
    (kept : ∀ i x, forbid i x → ¬ act i x) :
    ∀ i x, act i x → ¬ against i x := by
  intro i x did bad
  exact respectingTheBan (against i) (forbid i) (act i) (rule i) (kept i) ⟨x,bad,did⟩

theorem toAnother {P X : Type} (a : P) (unwanted : X → Prop) (forbid act : P → X → Prop)
    (rule : ∀ b x, b ≠ a → unwanted x → forbid b x)
    (kept : ∀ b x, forbid b x → ¬ act b x) :
    ¬ ∃ b x, b ≠ a ∧ unwanted x ∧ act b x := by
  rintro ⟨b,x,other,h,did⟩
  exact respectingTheBan unwanted (forbid b) (act b)
    (fun y => rule b y other) (kept b) ⟨x,h,did⟩

inductive Aim where
  | stand
  | attain

theorem enableAnother {ren : Prop} (want help : Aim → Prop)
    (stand : ren → want .stand → help .stand)
    (attain : ren → want .attain → help .attain) :
    ren → ∀ i, want i → help i := by
  intro h i
  cases i with
  | stand => exact stand h
  | attain => exact attain h

theorem conductTowardsOthers {ren : Prop} (want help : Aim → Prop)
    (stand : ren → want .stand → help .stand)
    (attain : ren → want .attain → help .attain)
    {P X : Type} (a : P) (unwanted : X → Prop) (forbid act : P → X → Prop)
    (rule : ∀ b x, b ≠ a → unwanted x → forbid b x)
    (kept : ∀ b x, forbid b x → ¬ act b x) (h : ren) :
    (∀ i, want i → help i) ∧ ¬ ∃ b x, b ≠ a ∧ unwanted x ∧ act b x :=
  ⟨enableAnother want help stand attain h,toAnother a unwanted forbid act rule kept⟩

/- Analects 13.3. Each conditional is local to the reply to Zilu. -/
variable {N W A L P D : Prop}

theorem speechAndAffairs (word : ¬ N → ¬ W) (work : ¬ W → ¬ A) :
    ¬ N → ¬ W ∧ ¬ A := fun n => ⟨word n,work (word n)⟩

theorem ritesAndPenalties (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L) (penalty : ¬ L → ¬ P) :
    ¬ N → ¬ A ∧ ¬ L ∧ ¬ P := by
  intro n
  have failed := (speechAndAffairs word work n).2
  exact ⟨failed, rites failed, penalty (rites failed)⟩

theorem peopleAtALoss (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L) (penalty : ¬ L → ¬ P) (people : ¬ P → D) :
    ¬ N → D := fun n => people (ritesAndPenalties word work rites penalty n).2.2

theorem indispensableNames (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L) (penalty : ¬ L → ¬ P) (people : ¬ P → D) :
    ¬ D → N := by
  intro ok
  exact Classical.byContradiction fun bad => ok (peopleAtALoss word work rites penalty people bad)

theorem namedAndPracticable {X : Type} (named sayable said feasible : X → Prop)
    (speak : ∀ x, named x → sayable x)
    (doable : ∀ x, said x → feasible x) :
    ∀ x, named x → sayable x ∧ (said x → feasible x) :=
  fun x h => ⟨speak x h,doable x⟩

theorem appointments {upright assent influence : Prop}
    (ai : upright → assent) (fan : upright → influence) :
    upright → assent ∧ influence := fun h => ⟨ai h,fan h⟩

theorem orderOfAppointment {upright assent influence reverse : Prop}
    (ai : upright → assent) (fan : upright → influence) (loss : reverse → ¬ assent) :
    upright → influence ∧ ¬ reverse := by
  intro h
  obtain ⟨accept,rectify⟩ := appointments ai fan h
  exact ⟨rectify, fun r => loss r accept⟩

-- The options in Zigong's exchange are the three items named in 12.7.
inductive Item where
  | food
  | arms
  | trust

def afterArms (x : Item) := x ≠ .arms
def afterFood (x : Item) := afterArms x ∧ x ≠ .food

theorem setAsideArms : ∀ x, afterArms x ↔ x = .food ∨ x = .trust := by
  intro x
  cases x <;> simp [afterArms]

theorem remainingTrust {trusted stand : Prop} (loss : ¬ trusted → ¬ stand) :
    (∀ x, afterFood x ↔ x = .trust) ∧ (stand → trusted) := by
  constructor
  · intro x
    unfold afterFood
    rw [setAsideArms x]
    cases x <;> simp
  · exact fun h => Classical.byContradiction fun missing => loss missing h

theorem forLife {Person X T : Type} (a : Person)
    (unwanted : T → X → Prop) (forbid act : T → Person → X → Prop)
    (rule : ∀ t b x, b ≠ a → unwanted t x → forbid t b x)
    (kept : ∀ t b x, forbid t b x → ¬ act t b x) :
    ¬ ∃ t b x, b ≠ a ∧ unwanted t x ∧ act t b x := by
  rintro ⟨t,h⟩
  exact toAnother a (unwanted t) (forbid t) (act t) (rule t) (kept t) h

theorem fatherAndSon {Poetry Study Speak Stand : Prop}
    (poems : ¬ Poetry → ¬ Speak) (rites : ¬ Study → ¬ Stand) :
    (Speak → Poetry) ∧ (Stand → Study) :=
  let h := courtInstruction Poetry Study Speak Stand poems rites
  ⟨h.1,h.2.1⟩

theorem standing {Poetry Study Speak Stand Know : Prop}
    (poems : ¬ Poetry → ¬ Speak) (rites : ¬ Study → ¬ Stand)
    (knowledge : ¬ Know → ¬ Stand) :
    (Speak → Poetry) ∧ (Stand → Study ∧ Know) := by
  have h := fatherAndSon poems rites
  exact ⟨h.1,fun t => ⟨h.2 t,Classical.byContradiction fun n => knowledge n t⟩⟩

variable {X : Type}

theorem reviewedLesson (s : Study X)
    (mastery : ∀ x, s.learned x ∧ s.rehearsed x → s.own x)
    (review : X → Prop)
    (meaning : ∀ x, review x ↔ s.learned x ∧ s.rehearsed x) :
    ∀ x, review x → s.own x ∧ s.fluent x ∧ s.glad x :=
  fun x h => oneOwnLearning s mastery x ((meaning x).mp h)

theorem studyAndTeaching (s : Study X)
    (mastery : ∀ x, s.learned x ∧ s.rehearsed x → s.own x)
    (review : X → Prop)
    (meaning : ∀ x, review x ↔ s.learned x ∧ s.rehearsed x)
    (recurrent : (X → Prop) → Prop)
    {answer teach immerse newTruth preserve extend : Prop}
    (allOld : ∀ x, review x)
    (fresh : newInReview s recurrent)
    (response : (∀ x, s.own x) ∧ newInReview s recurrent → answer)
    (canTeach : answer → teach)
    (keep : immerse → preserve) (learn : newTruth → extend) :
    immerse ∧ newTruth → answer ∧ teach ∧ preserve ∧ extend := by
  rintro ⟨i,n⟩
  have old := fun x => (meaning x).mp (allOld x)
  have result := oldAndNew s mastery recurrent old fresh response canTeach
  exact ⟨result.2.1,result.2.2,keep i,learn n⟩

structure Dealings (Person X T : Type) where
  self : Person
  unwelcome : T → X → Prop
  unwanted : T → X → Prop
  forbid : T → Person → X → Prop
  act : T → Person → X → Prop
  readAs : ∀ t x, unwelcome t x → unwanted t x
  rule : ∀ t b x, b ≠ self → unwanted t x → forbid t b x
  kept : ∀ t b x, forbid t b x → ¬ act t b x

variable {Person T : Type} (r : Dealings Person X T)

theorem turnedBackOnOneself :
    ¬ ∃ t b x, b ≠ r.self ∧ r.unwelcome t x ∧ r.act t b x := by
  rintro ⟨t,b,x,other,h,did⟩
  exact forLife r.self r.unwanted r.forbid r.act r.rule r.kept
    ⟨t,b,x,other,r.readAs t x h,did⟩

theorem measureDownwards (below : Person) (rudeness : X) (other : below ≠ r.self) :
    ∀ t, r.unwelcome t rudeness → ¬ r.act t below rudeness :=
  fun t h did => turnedBackOnOneself r ⟨t,below,rudeness,other,h,did⟩

inductive Side where
  | above | below | ahead | behind | right | left

def across : Side → Side
  | .above => .below
  | .below => .above
  | .ahead => .behind
  | .behind => .ahead
  | .left => .right
  | .right => .left

theorem measureAllSides (resent forbid act : Side → X → Prop)
    (rule : ∀ d x, resent d x → forbid (across d) x)
    (kept : ∀ d x, forbid d x → ¬ act d x) :
    ¬ ∃ d x, resent d x ∧ act (across d) x := by
  rintro ⟨d,x,h,did⟩
  exact respectingTheBan (resent d) (forbid (across d)) (act (across d))
    (rule d) (kept (across d)) ⟨x,h,did⟩

theorem sharedLikes (resent forbid act : Side → X → Prop)
    (rule : ∀ d x, resent d x → forbid (across d) x)
    (kept : ∀ d x, forbid d x → ¬ act d x)
    {canMeasure shared asChildren asParents noMonopoly proper peace : Prop}
    (asFamily : canMeasure ∧ shared → asChildren ∧ asParents)
    (endOfChapter : shared ∧ noMonopoly → proper ∧ peace) :
    (¬ ∃ d x, resent d x ∧ act (across d) x) ∧
      (canMeasure ∧ shared → asChildren ∧ asParents ∧ (noMonopoly → proper ∧ peace)) := by
  refine ⟨measureAllSides resent forbid act rule kept,?_⟩
  intro h
  obtain ⟨c,p⟩ := asFamily h
  exact ⟨c,p,fun n => endOfChapter ⟨h.2,n⟩⟩


variable {selfRight order act follow contrary : Prop}
  (withoutOrder : selfRight ∧ ¬ order → act)
  (againstOrder : ¬ selfRight ∧ order → ¬ follow)

theorem commandFollowed :
    (order ∧ follow → selfRight) ∧ (selfRight → ¬ order → act) := by
  constructor
  · exact fun h => Classical.byContradiction (fun n => againstOrder ⟨n,h.1⟩ h.2)
  · exact fun h n => withoutOrder ⟨h,n⟩

theorem exampleAndOrder (reverse : contrary → ¬ follow) :
    order ∧ follow → selfRight ∧ ¬ contrary :=
  fun h => ⟨(commandFollowed withoutOrder againstOrder).1 h,fun c => reverse c h.2⟩

theorem correctingOthers {self others : Prop} (ask correct has : X → Prop)
    (needed : ¬ self → ¬ others)
    (good : ∀ x, ask x → has x) (bad : ∀ x, correct x → ¬ has x) :
    others → self ∧ ¬ ∃ x, (ask x ∧ ¬ has x) ∨ (correct x ∧ has x) := by
  intro h
  refine ⟨Classical.byContradiction (fun n => needed n h),?_⟩
  rintro ⟨x,⟨a,n⟩|⟨b,y⟩⟩
  · exact n (good x a)
  · exact bad x b y

variable {parents friends superior govern sincere clear : Prop}

theorem confidenceAbove (f : ¬ parents → ¬ friends) (s : ¬ friends → ¬ superior)
    (g : ¬ superior → ¬ govern) :
    ¬ parents → ¬ friends ∧ ¬ superior ∧ ¬ govern :=
  fun p => ⟨f p,s (f p),g (s (f p))⟩

theorem seeingTheGood (f : ¬ parents → ¬ friends) (s : ¬ friends → ¬ superior)
    (g : ¬ superior → ¬ govern) (p : ¬ sincere → ¬ parents) (i : ¬ clear → ¬ sincere) :
    ¬ clear → ¬ sincere ∧ ¬ parents ∧ ¬ friends ∧ ¬ superior ∧ ¬ govern :=
  fun n => ⟨i n,p (i n),confidenceAbove f s g (p (i n))⟩

theorem governFromBelow (f : ¬ parents → ¬ friends) (s : ¬ friends → ¬ superior)
    (g : ¬ superior → ¬ govern) (p : ¬ sincere → ¬ parents) (i : ¬ clear → ¬ sincere) :
    govern → clear ∧ sincere ∧ parents ∧ friends ∧ superior := by
  intro gov
  have pa := Classical.byContradiction fun n => (confidenceAbove f s g n).2.2 gov
  exact ⟨Classical.byContradiction fun n => (seeingTheGood f s g p i n).2.2.2.2 gov,
    Classical.byContradiction fun n => p n pa,pa,
    Classical.byContradiction fun n => g (s n) gov,
    Classical.byContradiction fun n => g n gov⟩


inductive Endeavour where
  | learn | ask | think | discern | act

theorem notLayingAside (begun achieved forbidden cease : Endeavour → Prop)
    (rule : ∀ i, begun i ∧ ¬ achieved i → forbidden i)
    (kept : ∀ i, forbidden i → ¬ cease i) :
    ∀ i, begun i ∧ cease i → achieved i := by
  have n := respectingTheBan (fun i => begun i ∧ ¬ achieved i) forbidden cease rule kept
  exact fun i h => Classical.byContradiction fun missing => n ⟨i,⟨h.1,missing⟩,h.2⟩

theorem discernAndHold (begun achieved forbidden cease : Endeavour → Prop)
    (rule : ∀ i, begun i ∧ ¬ achieved i → forbidden i)
    (kept : ∀ i, forbidden i → ¬ cease i) :
    (∀ i, begun i ∧ cease i) →
      (achieved .learn ∧ achieved .ask ∧ achieved .think ∧ achieved .discern) ∧ achieved .act := by
  intro all
  have result := fun i => notLayingAside begun achieved forbidden cease rule kept i (all i)
  exact ⟨⟨result .learn,result .ask,result .think,result .discern⟩,result .act⟩

end Synthesis.Analects
