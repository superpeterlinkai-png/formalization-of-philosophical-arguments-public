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

theorem fatherAndSon :
    (∀ Poetry Speak : Prop, (¬ Poetry → ¬ Speak) → Speak → Poetry) ∧
    (∀ Study Stand : Prop, (¬ Study → ¬ Stand) → Stand → Study) :=
  ⟨fun _ _ poems h => Classical.byContradiction fun n => poems n h,
   fun _ _ rites h => Classical.byContradiction fun n => rites n h⟩

theorem standing {Study Stand Know : Prop}
    (rites : ¬ Study → ¬ Stand) (knowledge : ¬ Know → ¬ Stand) :
    Stand → Study ∧ Know := by
  intro h
  exact ⟨fatherAndSon.2 _ _ rites h,Classical.byContradiction fun n => knowledge n h⟩

variable {X : Type}

theorem steadfastThroughRites {Study Stand Know Firm Stable : Prop}
    (rites : ¬ Study → ¬ Stand)
    (knowledge : ¬ Know → ¬ Stand) (sense : Firm → Stand ∧ Stable) :
    Firm → Study ∧ Know ∧ Stable := by
  intro h
  obtain ⟨s,k⟩ := standing rites knowledge (sense h).1
  exact ⟨s,k,(sense h).2⟩

theorem orderInMusic {join blend distinct connected harmony clear continuous complete : Prop}
    (mix : blend → harmony) (sound : distinct → clear) (thread : connected → continuous)
    (finish : join ∧ harmony ∧ clear ∧ continuous → complete) :
    join ∧ blend ∧ distinct ∧ connected → complete :=
  fun h => finish ⟨h.1,mix h.2.1,sound h.2.2.1,thread h.2.2.2⟩

theorem learningThroughMusic {Study Stand Know Firm Stable Mature L M : Prop}
    (rites : ¬ Study → ¬ Stand)
    (knowledge : ¬ Know → ¬ Stand) (sense : Firm → Stand ∧ Stable)
    (source : Firm → L) (endOfStudy : Mature → M) :
    Firm ∧ Mature → Study ∧ Know ∧ L ∧ M := by
  rintro ⟨s,m⟩
  obtain ⟨a,b,_⟩ := steadfastThroughRites rites knowledge sense s
  exact ⟨a,b,source s,endOfStudy m⟩

inductive Dance where
  | shao | wu

theorem musicForGovernment (beautiful good : Dance → Prop)
    (shao : beautiful .shao ∧ good .shao) (wu : beautiful .wu ∧ ¬ good .wu) :
    (∀ x, beautiful x) ∧ ∀ x, (beautiful x ∧ good x) ↔ x = .shao := by
  constructor
  · intro x
    cases x with
    | shao => exact shao.1
    | wu => exact wu.1
  · intro x
    cases x with
    | shao => exact ⟨fun _ => rfl,fun _ => shao⟩
    | wu => exact ⟨fun h => False.elim (wu.2 h.2),fun h => by cases h⟩

theorem orderAndHarmony {disorder discord err : Prop}
    (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (damaged : ¬ A → disorder ∧ discord) (lost : disorder ∧ discord → ¬ L)
    (politics : ¬ L → err) (punish : err → ¬ P) :
    ¬ N → ¬ A ∧ ¬ L ∧ ¬ P :=
  ritesAndPenalties word work (fun f => lost (damaged f)) (fun l => punish (politics l))

inductive Rank where
  | king | lord | minister | officer

def rows : Rank → Nat
  | .king => 8
  | .lord => 6
  | .minister => 4
  | .officer => 2

theorem rowsOfDancers (position : Rank) (actual : Nat)
    (ji : position = .minister) (eight : actual = 8) :
    actual > rows position ∧ ∀ r, rows r = actual ↔ r = .king := by
  subst position
  subst actual
  constructor
  · decide
  · intro r
    cases r with
    | king => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | lord | minister | officer =>
      exact ⟨fun h => False.elim (by contradiction),fun h => by contradiction⟩

theorem illicitDance (position : Rank) (actual : Nat)
    (ji : position = .minister) (eight : actual = 8)
    {Y : Type} (against forbid act : Fin 4 → Y → Prop)
    (i : Fin 4) (x : Y) (excess : actual > rows position → against i x)
    (rule : ∀ j y, against j y → forbid j y) (did : act i x) :
    against i x ∧ ¬ (∀ j y, forbid j y → ¬ act j y) := by
  have bad := excess (rowsOfDancers position actual ji eight).1
  exact ⟨bad,fun kept => fourPractices against forbid act rule kept i x did bad⟩

theorem hymnAtRemoval (fits occasion sings : Fin 3 → Prop)
    (words : ∀ h, fits h → occasion h)
    (houses : ∀ h, sings h ∧ ¬ occasion h) :
    ∀ h, sings h ∧ ¬ fits h :=
  fun h => ⟨(houses h).1,fun f => (houses h).2 (words h f)⟩

theorem properService {Y : Type} {filial : Prop} (due done : Y → Prop)
    (omit : ∀ x, due x ∧ ¬ done x → ¬ filial)
    (exceed : ∀ x, ¬ due x ∧ done x → ¬ filial) :
    filial → ∀ x, due x ↔ done x :=
  fun h x => ⟨fun d => Classical.byContradiction (fun n => omit x ⟨d,n⟩ h),
             fun a => Classical.byContradiction (fun n => exceed x ⟨n,a⟩ h)⟩

theorem sacrificeWithinOnePlace {Y : Type} {filial : Prop} (due offer : Y → Prop)
    (omit : ∀ x, due x ∧ ¬ offer x → ¬ filial)
    (exceed : ∀ x, ¬ due x ∧ offer x → ¬ filial)
    (h : filial) :
    (∀ x, due x → offer x) ∧ ¬ ∃ x, ¬ due x ∧ offer x := by
  have both := properService due offer omit exceed h
  exact ⟨fun x => (both x).mp,fun ⟨x,n,a⟩ => n ((both x).mpr a)⟩

theorem atMountTai {minister offer due usurps accepted : Prop}
    (ji : minister) (performed : offer) (rank : minister → ¬ due)
    (over : ¬ due ∧ offer → usurps) (reject : usurps → ¬ accepted) :
    usurps ∧ ¬ accepted ∧ (¬ due ∧ offer) := by
  have out := And.intro (rank ji) performed
  exact ⟨over out,reject (over out),out⟩

theorem stoppingTheOffering {minister due usurps accepted : Prop}
    {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4) (x : Y)
    (ji : minister) (performed : act i x) (rank : minister → ¬ due)
    (over : ¬ due ∧ act i x → usurps) (reject : usurps → ¬ accepted)
    (breach : usurps → against i x)
    (rule : ∀ j y, against j y → forbid j y) :
    forbid i x ∧ ¬ accepted ∧ ¬ (∀ j y, forbid j y → ¬ act j y) := by
  obtain ⟨u,n,_⟩ := atMountTai ji performed rank over reject
  have bad := breach u
  exact ⟨rule i x bad,n,fun kept => fourPractices against forbid act rule kept i x performed bad⟩

theorem offeringInPerson {proxy held absent sincere asIfNot : Prop}
    (other : proxy → held ∧ absent) (lack : absent → ¬ sincere)
    (miss : held ∧ ¬ sincere → asIfNot) :
    proxy → held ∧ ¬ sincere ∧ asIfNot := by
  intro h
  obtain ⟨a,b⟩ := other h
  exact ⟨a,lack b,miss ⟨a,lack b⟩⟩

theorem preservingTheRite {attend sheep known restore : Prop}
    (stopped : ¬ attend) (kept : sheep) (trace : sheep → known) (can : known → restore) :
    ¬ attend ∧ known ∧ restore :=
  ⟨stopped,trace kept,can (trace kept)⟩

inductive Mourning where
  | formal | grieved

theorem substanceOfGrief (sorrow adequate fitting : Mourning → Prop)
    (empty : ¬ sorrow .formal)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x) :
    ¬ fitting .formal ∧ ¬ fitting .grieved :=
  ⟨fun f => empty (both _ f).1,fun f => short (both _ f).2⟩

theorem zaiWoOnPractice {neglectRites neglectMusic ruin decline : Prop}
    (ritual : neglectRites → ruin) (music : neglectMusic → decline) :
    ¬ ruin ∧ ¬ decline → ¬ neglectRites ∧ ¬ neglectMusic :=
  fun h => ⟨fun r => h.1 (ritual r),fun m => h.2 (music m)⟩

theorem practiceWithinThreeYears {T : Type} (rite music : T → Prop)
    {ruin collapse : Prop} (first : (∀ t, ¬rite t) → ruin)
    (second : (∀ t, ¬music t) → collapse) :
    ¬ruin ∧ ¬collapse → (∃ t, rite t) ∧ (∃ u, music u) := by
  intro intact
  obtain ⟨r,m⟩ := zaiWoOnPractice first second intact
  exact ⟨Classical.byContradiction (fun n => r (fun t a => n ⟨t,a⟩)),
         Classical.byContradiction (fun n => m (fun u a => n ⟨u,a⟩))⟩

theorem whileMourning {T Y : Type} (rite music : T → Prop) {ruin collapse : Prop}
    (first : (∀ t, ¬rite t) → ruin) (second : (∀ t, ¬music t) → collapse)
    (against forbid speak : T → Fin 4 → Y → Prop)
    (rule : ∀ u j y, against u j y → forbid u j y)
    (kept : ∀ u j y, forbid u j y → ¬ speak u j y)
    (i : Fin 4) (x : Y) (proscription : ∀ u, against u i x) :
    ¬ruin ∧ ¬collapse → (∃ t, rite t) ∧ (∃ u, music u ∧ ¬speak u i x) := by
  intro h
  obtain ⟨r,u,m⟩ := practiceWithinThreeYears rite music first second h
  exact ⟨r,u,m,fun a =>
    fourPractices (against u) (forbid u) (speak u) (rule u) (kept u) i x a (proscription u)⟩

theorem theFullTurnOfTheYear {old fresh harvest fire alters stop : Prop}
    (grain : old ∧ fresh → harvest) (cycle : fire)
    (season : harvest ∧ fire → alters) (proposal : alters → stop) :
    old ∧ fresh → alters ∧ stop := by
  intro h
  have v := season ⟨grain h,cycle⟩
  exact ⟨v,proposal v⟩

theorem mourningInConduct {mourn taste sound rest resume : Prop}
    (experience : mourn → taste ∧ sound ∧ rest)
    (forgo : taste ∧ sound ∧ rest → ¬ resume) :
    mourn → sound ∧ ¬ resume :=
  fun h => ⟨(experience h).2.1,forgo (experience h)⟩

theorem renAndTheRites {Person : Type} (yu : Person)
    (ren lost intend rite music : Person → Prop)
    (judgement : ¬ ren yu) (heart : ∀ x, ¬ ren x → lost x)
    (use : ∀ x, lost x → intend x → ¬ rite x ∧ ¬ music x) :
    intend yu → ¬ rite yu ∧ ¬ music yu :=
  use yu (heart yu judgement)

theorem followingTheDeparted {proxy held absent sincere asIfNot recall : Prop}
    (other : proxy → held ∧ absent) (lack : absent → ¬ sincere)
    (miss : held ∧ ¬ sincere → asIfNot) (heart : recall → sincere) :
    proxy → held ∧ asIfNot ∧ ¬ recall := by
  intro p
  obtain ⟨a,n,r⟩ := offeringInPerson other lack miss p
  exact ⟨a,r,fun h => n (heart h)⟩

theorem depthOfVirtue {rites sincerity last far self : Prop}
    (endRites : rites → last) (ancestry : sincerity → far)
    (own : last ∧ far → self) :
    rites ∧ sincerity → last ∧ far ∧ self :=
  fun h => ⟨endRites h.1,ancestry h.2,own ⟨endRites h.1,ancestry h.2⟩⟩

-- 學而一之九，集注「以此自為」及「下民化之」。
theorem depthAmongThePeople {rites sincerity last far self transformed people : Prop}
    (endRites : rites → last) (ancestry : sincerity → far)
    (own : last ∧ far → self)
    (shared : last ∧ far → transformed → people) :
    rites ∧ sincerity → self ∧ (transformed → people) := by
  intro h
  obtain ⟨l,f,mine⟩ := depthOfVirtue endRites ancestry own h
  exact ⟨mine,shared ⟨l,f⟩⟩

theorem ascendingInCourt (p a d b r : Nat) (reverent relaxed : Nat → Prop)
    (up : p < a) (down : a < d) (endSteps : d < b) (back : b < r)
    (emptyPlace : reverent p) (ease : relaxed d) (ownPlace : reverent r) :
    p < d ∧ d < r ∧ reverent p ∧ relaxed d ∧ reverent r :=
  ⟨Nat.lt_trans up down,Nat.lt_trans endSteps back,emptyPlace,ease,ownPlace⟩

theorem atTheGate {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    (trespass heedless : Y → Prop) (x y : Y) (centre : trespass x) (step : heedless y)
    (improper : ∀ z, trespass z ∨ heedless z → against i z) :
    ¬ act i x ∧ ¬ act i y := by
  have h := fourPractices against forbid act rule kept i
  exact ⟨fun a => h x a (improper x (.inl centre)),fun a => h y a (improper y (.inr step))⟩

theorem hostingAndVisiting (a b c p q r : Nat) (report ease cheerful : Nat → Prop)
    (bow : a < b) (gone : b < c) (jade : p < q) (gifts : q < r)
    (answer : report c) (present : ease q) (privateVisit : cheerful r) :
    (a < c ∧ report c) ∧ p < r ∧ ease q ∧ cheerful r :=
  ⟨⟨Nat.lt_trans bow gone,answer⟩,Nat.lt_trans jade gifts,present,privateVisit⟩

inductive Fur where | lamb | fawn | fox
inductive Garment where | dark | plain | yellow
inductive CoatColour where | black | white | yellow

def worn : Fur → Garment
  | .lamb => .dark
  | .fawn => .plain
  | .fox => .yellow

def furTone : Fur → CoatColour
  | .lamb => .black
  | .fawn => .white
  | .fox => .yellow

def garmentTone : Garment → CoatColour
  | .dark => .black
  | .plain => .white
  | .yellow => .yellow

theorem clothesForTheFur (x : Fur) (y : Garment) :
    garmentTone y = furTone x ↔ worn x = y := by
  cases x <;> cases y <;> simp [worn, garmentTone, furTone]

theorem newMoon {attend sheep known restore moon robed : Prop}
    (stopped : ¬ attend) (kept : sheep) (trace : sheep → known) (can : known → restore)
    (court : moon → robed) :
    moon → robed ∧ ¬ attend ∧ known ∧ restore :=
  fun h => ⟨court h,preservingTheRite stopped kept trace can⟩

theorem eatingAndOffering {G : Type} (little worship reverence : G → Prop)
    (portion : ∀ x, little x → worship x) (respect : ∀ x, worship x → reverence x) :
    ∀ x, little x → reverence x :=
  fun x h => respect x (portion x h)

theorem ritualInTheHouse {Y : Type} (fits occasion sings : Fin 3 → Prop)
    (words : ∀ h, fits h → occasion h) (houses : ∀ h, sings h ∧ ¬ occasion h)
    (ritual : Fin 3 → Y) (due : Fin 3 → Y → Prop)
    (done : Fin 3 → Fin 4 → Y → Prop) (i : Fin 4) (filial : Fin 3 → Prop)
    (exceed : ∀ h, ¬ due h (ritual h) ∧ done h i (ritual h) → ¬ filial h)
    (used : ∀ h, sings h → done h i (ritual h)) (limit : ∀ h, ¬ fits h → ¬ due h (ritual h))
    (against forbid : Fin 3 → Fin 4 → Y → Prop)
    (improper : ∀ h, ¬ due h (ritual h) → against h i (ritual h))
    (rule : ∀ h j x, against h j x → forbid h j x) :
    ∀ h, done h i (ritual h) ∧ forbid h i (ritual h) ∧ ¬ filial h ∧
      ¬ (∀ j y, forbid h j y → ¬ done h j y) := by
  intro h
  obtain ⟨song,no⟩ := hymnAtRemoval fits occasion sings words houses h
  have did := used h song
  have outside := limit h no
  have bad := improper h outside
  exact ⟨did,rule h i _ bad,exceed h ⟨outside,did⟩,
    fun kept => fourPractices (against h) (forbid h) (done h) (rule h) kept i _ did bad⟩

theorem inheritedRites {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x) :
    ∀ n x, basis x → observes n x := by
  intro n x b
  induction n with
  | zero => exact xia x b
  | succ n ih => exact transmit n x ⟨b,ih⟩

inductive Dynasty where | xia | shang | zhou
inductive FirstMonth where | yin | chou | zi
def newYear : Dynasty → FirstMonth
  | .xia => .yin
  | .shang => .chou
  | .zhou => .zi

theorem selectingTheCalendar : ∀ d, newYear d = .yin ↔ d = .xia := by
  intro d
  cases d <;> simp [newYear]

theorem chariotCapAndDance (beautiful good : Dance → Prop)
    (shao : beautiful .shao ∧ good .shao) (wu : beautiful .wu ∧ ¬ good .wu)
    {solid ranks elegant measured chariot cap : Prop}
    (wood : solid ∧ ranks → chariot) (crown : elegant ∧ measured → cap) :
    solid ∧ ranks ∧ elegant ∧ measured → chariot ∧ cap ∧
      ∀ d m, (newYear d = .yin ∧ beautiful m ∧ good m) ↔ d = .xia ∧ m = .shao := by
  rintro ⟨s,r,e,h⟩
  have first := selectingTheCalendar
  exact ⟨wood ⟨s,r⟩,crown ⟨e,h⟩,fun d m =>
    and_congr (first d) ((musicForGovernment beautiful good shao wu).2 m)⟩

theorem mourningAndProportion (sorrow adequate fitting excess pare supply : Mourning → Prop)
    (empty : ¬ sorrow .formal) (real : sorrow .grieved)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x)
    (tooMuch : excess .formal) (reduce : ∀ x, excess x → pare x)
    (fill : ∀ x, ¬ adequate x → supply x) :
    ¬ fitting .formal ∧ pare .formal ∧ sorrow .grieved ∧ ¬ fitting .grieved ∧ supply .grieved := by
  obtain ⟨e,g⟩ := substanceOfGrief sorrow adequate fitting empty short both
  exact ⟨e,reduce _ tooMuch,real,g,fill _ short⟩

inductive Usage where | silk | upper
theorem capAndBowing (allowed harms : Usage → Prop) :
    ((∀ x, ¬ harms x → allowed x) → ¬ harms .silk → allowed .silk) ∧
    ((∀ x, harms x → ¬ allowed x) → harms .upper → ¬ allowed .upper) :=
  ⟨fun proper silk => proper _ silk,fun rule pride => rule _ pride⟩

theorem conditionsOfRemembrance (sorrow adequate fitting : Mourning → Prop)
    (empty : ¬ sorrow .formal)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x)
    {proxy absent sincere recall rites sincerity last self e g : Prop}
    (other : proxy → absent) (lack : absent → ¬ sincere)
    (heart : recall → sincere)
    (endRites : rites → last) (ancestry : sincerity → recall)
    (own : last ∧ recall → self)
    (first : rites ∧ e → fitting .formal) (second : rites ∧ g → fitting .grieved) :
    rites ∧ sincerity → ¬ e ∧ ¬ g ∧ ¬ proxy ∧ self := by
  intro h
  obtain ⟨_,r,mine⟩ := depthOfVirtue endRites ancestry own h
  obtain ⟨n,m⟩ := substanceOfGrief sorrow adequate fitting empty short both
  exact ⟨fun u => n (first ⟨h.1,u⟩),fun v => m (second ⟨h.1,v⟩),
    fun p => lack (other p) (heart r),mine⟩

theorem whatMayBeOffered {meal fresh seat taste cook offer : Prop}
    (e : meal → seat ∧ taste ∧ ¬ offer) (r : fresh → cook ∧ offer) :
    (meal → taste ∧ ¬ offer) ∧ (fresh → cook ∧ offer ∧ ¬ meal) :=
  ⟨fun h => (e h).2, fun h => ⟨(r h).1,(r h).2,fun a => (e a).2.2 (r h).2⟩⟩

theorem tastingForTheRuler {serving guest offer first : Prop}
    (place : serving → ¬ guest) (deed : serving ∧ ¬ guest → ¬ offer ∧ first) :
    serving → ¬ guest ∧ first ∧ ¬ offer := by
  intro h
  obtain ⟨n,f⟩ := deed ⟨h,place h⟩
  exact ⟨place h,f,n⟩

theorem robesInIllness {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    {visit east dress cover belt : Prop} (x : Y)
    (ill : visit → east ∧ ¬ dress ∧ against i x)
    (arrange : visit ∧ ¬ dress ∧ ¬ act i x → cover ∧ belt) :
    visit → east ∧ ¬ act i x ∧ cover ∧ belt := by
  intro h
  obtain ⟨e,n,b⟩ := ill h
  have no : ¬ act i x := fun a => fourPractices against forbid act rule kept i x a b
  exact ⟨e,no,arrange ⟨h,n,no⟩⟩

theorem kinglySacrifice {Y : Type} (king celebrates entitled : Y → Prop)
    (r : Y) {gift : Prop} (given : gift) (use : gift → celebrates r)
    (rank : ¬ king r) (only : ∀ x, entitled x → king x) :
    celebrates r ∧ ¬ entitled r ∧ ¬ ∀ x, celebrates x → entitled x :=
  ⟨use given,fun a => rank (only r a),fun all => rank (only r (all r (use given)))⟩

theorem afterLibation {Y : Type} (king celebrates entitled : Y → Prop)
    (r : Y) {gift : Prop} (given : gift) (use : gift → celebrates r)
    (rank : ¬ king r) (only : ∀ x, entitled x → king x)
    {sincere slack early late : Prop} (course : celebrates r → sincere ∧ slack)
    (first : sincere → early) (after : slack → ¬ late) :
    ¬ entitled r ∧ early ∧ ¬ late := by
  obtain ⟨done,n,_⟩ := kinglySacrifice king celebrates entitled r given use rank only
  exact ⟨n,first (course done).1,after (course done).2⟩

theorem understandingDi :
    (∀ know light reaches easy : Prop, (know → light ∧ reaches) → (light ∧ reaches → easy) →
      know → light ∧ easy) ∧
    (∀ participate complete : Prop, (participate → complete) → ¬ complete → ¬ participate) :=
  ⟨fun _ _ _ _ grasp govern k => ⟨(grasp k).1,govern (grasp k)⟩,
    fun _ _ needed n p => n (needed p)⟩

theorem rememberingWithinOnesDue {Y : Type} (due done : Y → Prop) (x : Y)
    {filial king rites sincerity last far self : Prop}
    (exceed : ¬ due x ∧ done x → ¬ filial)
    (endRites : rites → last) (ancestry : sincerity → far)
    (own : last ∧ far → self) (only : due x → king) :
    rites ∧ sincerity ∧ filial → far ∧ self ∧ (done x → king) := by
  rintro ⟨a,b,c⟩
  have h := (depthOfVirtue endRites ancestry own ⟨a,b⟩).2
  have within : done x → due x :=
    fun u => Classical.byContradiction fun n => exceed ⟨n,u⟩ c
  exact ⟨h.1,h.2,fun d => only (within d)⟩

theorem dressInMourning {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    {mourn taste sound rest stage : Prop} (x : Y)
    (experience : mourn → taste ∧ sound ∧ rest)
    (forgo : taste ∧ sound ∧ rest → ¬ act i x) (time : stage → against i x) :
    (stage ∨ mourn → ¬ act i x) ∧ (mourn → sound) := by
  have h := mourningInConduct experience forgo
  exact ⟨fun q => q.elim (fun t d => fourPractices against forbid act rule kept i x d (time t))
    (fun j => (h j).2),fun j => (h j).1⟩

theorem oneRoundAndTwo {old fresh harvest fire alters stop year raised twice : Prop}
    (grain : old ∧ fresh → harvest) (cycle : fire)
    (season : harvest ∧ fire → alters) (proposal : alters → stop)
    (image : alters → year) (longer : year ∧ raised → twice) :
    old ∧ fresh → stop ∧ year ∧ (raised → twice) := by
  intro h
  obtain ⟨v,p⟩ := theFullTurnOfTheYear grain cycle season proposal h
  have y := image v
  exact ⟨p,y,fun l => longer ⟨y,l⟩⟩

theorem yearWithinMourning {old fresh harvest fire alters stop year raised twice : Prop}
    (grain : old ∧ fresh → harvest) (cycle : fire)
    (season : harvest ∧ fire → alters) (proposal : alters → stop)
    (image : alters → year) (longer : year ∧ raised → twice)
    {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    {stage : Prop} (x : Y) (time : stage → against i x)
    (first : twice → stage) (a : old) (b : fresh) (l : raised) :
    stop ∧ stage ∧ ¬act i x := by
  obtain ⟨p,_,f⟩ := oneRoundAndTwo grain cycle season proposal image longer ⟨a,b⟩
  have h := first (f l)
  exact ⟨p,h,fun a => fourPractices against forbid act rule kept i x a (time h)⟩

theorem dutiesAtTheEnd (sorrow adequate fitting : Mourning → Prop)
    (empty : ¬ sorrow .formal)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x)
    {proxy absent sincere recall rites sincerity last self e g : Prop}
    (other : proxy → absent) (lack : absent → ¬ sincere)
    (heart : recall → sincere)
    (endRites : rites → last) (ancestry : sincerity → recall)
    (own : last ∧ recall → self)
    (first : rites ∧ e → fitting .formal) (second : rites ∧ g → fitting .grieved)
    {Y : Type} {filial : Prop} (due done : Y → Prop) (x : Y)
    (omit : due x ∧ ¬ done x → ¬ filial) :
    rites ∧ sincerity ∧ filial ∧ due x → done x ∧ ¬ e ∧ ¬ g ∧ ¬ proxy ∧ self := by
  rintro ⟨a,b,c,d⟩
  have performed : done x := Classical.byContradiction fun v => omit ⟨d,v⟩ c
  exact ⟨performed,conditionsOfRemembrance sorrow adequate fitting empty short both
    other lack heart endRites ancestry own first second ⟨a,b⟩⟩

theorem howRitesAreUsed {Person : Type} (x : Person)
    (ren lost intend rite music participate complete : Person → Prop)
    (heart : ∀ y, ¬ ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬ rite y ∧ ¬ music y)
    (need : participate x → complete x) (part : complete x → ren x) :
    ¬ ren x → ¬ participate x ∧ (intend x → ¬ rite x ∧ ¬ music x) :=
  fun n => ⟨fun p => n (part (need p)),renAndTheRites x ren lost intend rite music n heart use⟩

theorem nameOfTheRite {attend sheep known restore moon robed name possible : Prop}
    (stopped : ¬ attend) (kept : sheep) (trace : sheep → known) (can : known → restore)
    (court : moon → robed) (remains : sheep → name)
    (revive : sheep ∧ name → possible) :
    moon → robed ∧ restore ∧ name ∧ possible ∧ ¬ (possible → attend) := by
  intro m
  obtain ⟨c,n,_,r⟩ := newMoon stopped kept trace can court m
  have p := revive ⟨kept,remains kept⟩
  exact ⟨c,r,remains kept,p,fun h => n (h p)⟩

theorem bronzeAndJade {join blend distinct connected harmony clear continuous complete : Prop}
    (mix : blend → harmony) (sound : distinct → clear) (thread : connected → continuous)
    (finish : join ∧ harmony ∧ clear ∧ continuous → complete)
    (b s e q : Nat) {full whole : Prop} (beginning : b < s)
    (close : complete → s < e ∧ e < q) (unite : b < s ∧ e < q ∧ full → whole) :
    join ∧ blend ∧ distinct ∧ connected → complete ∧ b < e ∧ s < q ∧ (full → whole) := by
  intro h
  have t := orderInMusic mix sound thread finish h
  obtain ⟨a,z⟩ := close t
  exact ⟨t,Nat.lt_trans beginning a,Nat.lt_trans a z,fun u => unite ⟨beginning,z,u⟩⟩

theorem capacityForGovernment (beautiful good : Dance → Prop)
    (shao : beautiful .shao ∧ good .shao) (wu : beautiful .wu ∧ ¬ good .wu)
    (carry : Dynasty → Dance → Prop) (d : Dynasty) (m : Dance)
    {able : Prop} (take : carry d m → newYear d = .yin ∧ beautiful m ∧ good m)
    (requiresAbility : carry .xia .shao → able) :
    carry d m → d = .xia ∧ m = .shao ∧ able := by
  intro h
  obtain ⟨j,a,z⟩ := take h
  have cal := (selectingTheCalendar d).mp j
  have song := ((musicForGovernment beautiful good shao wu).2 m).mp ⟨a,z⟩
  exact ⟨cal,song,requiresAbility (cal ▸ song ▸ h)⟩

theorem fourRanksAtTheOffering (position : Rank) (actual : Nat)
    (ji : position = .minister) (eight : actual = 8)
    {Y : Type} (against : Fin 4 → Y → Prop)
    (i : Fin 4) (x : Y) (excess : actual > rows position → against i x)
    {Person : Type} (j : Person) (ren lost : Person → Prop)
    (intend rite music : Nat → Person → Prop)
    (judgement : ¬ ren j) (heart : ∀ a, ¬ ren a → lost a)
    (use : ∀ a, lost a → intend 4 a → ¬ rite 4 a ∧ ¬ music 4 a) :
    against i x ∧ rows position = 4 ∧ (intend 4 j → ¬ rite 4 j ∧ ¬ music 4 j) := by
  have bad := excess (rowsOfDancers position actual ji eight).1
  have count : rows position = 4 := by rw [ji]; rfl
  exact ⟨bad,count,renAndTheRites j ren lost (intend 4) (rite 4) (music 4) judgement heart use⟩

theorem toPutMusicToUse {Person : Type}
    (ren lost intend rite music : Person → Prop)
    (heart : ∀ x, ¬ ren x → lost x)
    (use : ∀ x, lost x → intend x → ¬ rite x ∧ ¬ music x) :
    ∀ x, intend x ∧ music x → ren x := by
  intro x h
  exact Classical.byContradiction fun n =>
    (renAndTheRites x ren lost intend rite music n heart use h.1).2 h.2

theorem enactingTheFourTraditions (beautiful good : Dance → Prop)
    (shao : beautiful .shao ∧ good .shao) (wu : beautiful .wu ∧ ¬ good .wu)
    (carry : Dynasty → Dance → Prop) (d : Dynasty) (m : Dance)
    {able : Prop} (take : carry d m → newYear d = .yin ∧ beautiful m ∧ good m)
    (requiresAbility : carry .xia .shao → able)
    {Person : Type} (x : Person) (ren lost intend rite music : Person → Prop)
    (heart : ∀ y, ¬ ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬ rite y ∧ ¬ music y)
    (enacted : carry .xia .shao → intend x ∧ music x) :
    carry d m → d = .xia ∧ m = .shao ∧ able ∧ ren x := by
  intro h
  obtain ⟨c,s,b⟩ := capacityForGovernment beautiful good shao wu
    carry d m take requiresAbility h
  exact ⟨c,s,b,toPutMusicToUse ren lost intend rite music heart use x (enacted (c ▸ s ▸ h))⟩

theorem awaitingThePairs {Pair : Type} (down : Pair → Nat) (invite drink : Nat)
    (waitForAll : ∀ p, down p < invite) (cup : invite < drink) :
    ∀ p, down p < drink :=
  fun p => Nat.lt_trans (waitForAll p) cup

theorem lookingAtConduct {judge firm aim body : Prop}
    (judgeHit : judge → firm) (hold : firm → aim ∧ body) :
    judge → firm ∧ aim ∧ body :=
  fun h => ⟨judgeHit h, hold (judgeHit h)⟩

theorem theShotThatMisses {Person : Type} {miss returnSelf : Prop}
    (other blame : Person → Prop) (j : Person)
    (look : miss → returnSelf) (notBlame : miss → ∀ y, other y → ¬ blame y)
    (prevails : other j) : miss → returnSelf ∧ ¬ blame j :=
  fun h => ⟨look h,notBlame h j prevails⟩

theorem aSingleStrayingSound {join blend distinct connected harmony clear continuous complete : Prop}
    (mix : blend → harmony) (sound : distinct → clear) (thread : connected → continuous)
    (finish : join ∧ harmony ∧ clear ∧ continuous → complete)
    {Voice : Type} (strays : Voice → Prop) (fails : ∀ x, strays x → ¬ complete) :
    join ∧ blend ∧ distinct ∧ connected → complete ∧ ∀ x, ¬ strays x := by
  intro h
  have done := orderInMusic mix sound thread finish h
  exact ⟨done,fun x bad => fails x bad done⟩

theorem musicAndTheArrow {join blend distinct connected harmony clear continuous complete : Prop}
    (mix : blend → harmony) (sound : distinct → clear) (thread : connected → continuous)
    (finish : join ∧ harmony ∧ clear ∧ continuous → complete)
    (b s e q : Nat) {full whole understanding attainment skill strength : Prop} (beginning : b < s)
    (close : complete → s < e ∧ e < q) (unite : b < s ∧ e < q ∧ full → whole)
    (first : whole → understanding ∧ attainment)
    (wit : understanding → skill) (sage : attainment → strength) :
    join ∧ blend ∧ distinct ∧ connected ∧ full → whole ∧ skill ∧ strength := by
  rintro ⟨j,a,d,k,f⟩
  have w := (bronzeAndJade mix sound thread finish b s e q beginning close unite ⟨j,a,d,k⟩).2.2.2 f
  exact ⟨w,wit (first w).1,sage (first w).2⟩

theorem bowingInService (allowed harms : Usage → Prop)
    (rule : ∀ x, harms x → ¬ allowed x) (pride : harms .upper)
    {atFoot full judged : Prop} (below : atFoot) (fulfil : atFoot → full)
    (readAs : full → judged) : ¬ allowed .upper ∧ full ∧ judged :=
  ⟨(capAndBowing allowed harms).2 rule pride,fulfil below,readAs (fulfil below)⟩

theorem theTwoOffices {lord minister rite loyalty : Prop}
    (send : lord → rite) (serve : minister → loyalty) :
    (lord ∨ minister → rite ∨ loyalty) ∧
    (∀ peace : Prop, (lord ∧ minister → peace) → lord ∧ minister → rite ∧ loyalty ∧ peace) :=
  ⟨fun h => h.imp send serve,fun _ both h => ⟨send h.1,serve h.2,both h⟩⟩

theorem toOfferInTheTemple {meal fresh seat taste cook filial : Prop}
    {Y : Type} (due done : Y → Prop) (x : Y)
    (omit : ∀ y, due y ∧ ¬ done y → ¬ filial)
    (exceed : ∀ y, ¬ due y ∧ done y → ¬ filial)
    (e : meal → seat ∧ taste ∧ ¬ done x) (r : fresh → cook ∧ done x) :
    filial → (fresh → cook ∧ done x ∧ due x) ∧ (meal → taste ∧ ¬ done x ∧ ¬ due x) := by
  intro h
  have a := properService due done omit exceed h x
  obtain ⟨f,g⟩ := whatMayBeOffered e r
  exact ⟨fun s => ⟨(g s).1,(g s).2.1,a.mpr (g s).2.1⟩,
    fun s => ⟨(f s).1,(f s).2,fun d => (f s).2 (a.mp d)⟩⟩

theorem aGuestAtTheMeal {Occasion : Type} (serving guest command offer first : Occasion → Prop)
    (place : ∀ x, serving x → ¬ guest x)
    (deed : ∀ x, serving x ∧ ¬ guest x → ¬ offer x ∧ first x)
    (invited : ∀ x, guest x ∧ command x → offer x ∧ first x) :
    ∀ x, guest x ∧ command x → offer x ∧ first x ∧ ¬ serving x ∧ ¬ (first x → serving x) := by
  intro x h
  obtain ⟨j,f⟩ := invited x h
  have n : ¬ serving x := fun s => (tastingForTheRuler (place x) (deed x) s).2.2 j
  exact ⟨j,f,n,fun u => n (u f)⟩

theorem meatFromAFriend {Gift : Type} (bow meat honour : Gift → Prop)
    (common : ∀ y, ¬ meat y → ¬ bow y) (ancestors : ∀ y, meat y → bow y ∧ honour y) :
    ∀ y, (bow y ↔ meat y) ∧ (bow y → honour y) := by
  intro y
  have a : bow y → meat y := fun b => Classical.byContradiction fun n => common y n b
  exact ⟨⟨a,fun j => (ancestors y j).1⟩,fun b => (ancestors y (a b)).2⟩

theorem burialForAFriend {friend noHome due promise : Prop}
    (duty : friend ∧ noHome → due) (offer : friend ∧ noHome → promise) :
    friend → noHome → due ∧ promise :=
  fun f g => ⟨duty ⟨f,g⟩,offer ⟨f,g⟩⟩

theorem thePlaceOfDi {Y : Type} (king celebrates entitled : Y → Prop)
    (r : Y) {gift : Prop} (given : gift) (use : gift → celebrates r)
    (rank : ¬ king r) (only : ∀ x, entitled x → king x)
    {sincere slack early late : Prop} (filialAt : Y → Prop) (course : celebrates r → sincere ∧ slack)
    (first : sincere → early) (after : slack → ¬ late)
    (exceed : ¬ entitled r ∧ celebrates r → ¬ filialAt r) :
    early ∧ ¬ late ∧ ¬ filialAt r ∧ ¬ (early → filialAt r) := by
  obtain ⟨wrong,a,b⟩ := afterLibation king celebrates entitled r given use rank only course first after
  have n := exceed ⟨wrong,use given⟩
  exact ⟨a,b,n,fun h => n (h a)⟩

theorem riteAfterThePouring {gift held slack participate complete : Prop}
    (given : gift) (use : gift → held) (course : held → slack)
    (needed : participate → complete) (less : slack → ¬ complete) : ¬ participate :=
  understandingDi.2 _ _ needed (less (course (use given)))

theorem theSheepInTheTemple {Y : Type} (due done : Y → Prop) (x : Y)
    {filial sheep known restore moon robed : Prop}
    (omit : due x ∧ ¬ done x → ¬ filial)
    (stopped : ¬ done x) (kept : sheep) (trace : sheep → known) (can : known → restore)
    (court : moon → robed) (atTemple : moon → due x) :
    moon → robed ∧ restore ∧ ¬ done x ∧ ¬ filial := by
  intro m
  obtain ⟨c,n,_,r⟩ := newMoon stopped kept trace can court m
  exact ⟨c,r,n,omit ⟨atTemple m,n⟩⟩

theorem thePerformanceAndItsUse {join blend distinct connected harmony clear continuous complete : Prop}
    (mix : blend → harmony) (sound : distinct → clear) (thread : connected → continuous)
    (finish : join ∧ harmony ∧ clear ∧ continuous → complete)
    {Person : Type} (x : Person) (ren lost intend rite music : Person → Prop)
    (heart : ∀ y, ¬ ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬ rite y ∧ ¬ music y) :
    join ∧ blend ∧ distinct ∧ connected ∧ ¬ ren x ∧ intend x →
    complete ∧ ¬ music x ∧ ¬ (complete → music x) := by
  rintro ⟨a,b,c,d,n,h⟩
  have t := orderInMusic mix sound thread finish ⟨a,b,c,d⟩
  have u := (renAndTheRites x ren lost intend rite music n heart use h).2
  exact ⟨t,u,fun f => u (f t)⟩

theorem notTakingTheGuestsPlace {Y : Type} (against forbid act : Fin 4 → Y → Prop)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    (i : Fin 4) (x : Y) {serving offer first : Prop}
    (rank : serving → against i x)
    (deed : serving ∧ ¬ act i x → ¬ offer ∧ first) :
    serving → ¬ act i x ∧ first ∧ ¬ offer :=
  tastingForTheRuler (fun h g => fourPractices against forbid act rule kept i x g (rank h)) deed

theorem whiteGround (colour base : Nat → Prop)
    (first : ∀ t, colour t → ∃ u, u < t ∧ base u) :
    ∀ t, (∀ u, u < t → ¬ base u) → ¬ colour t := by
  intro t none h
  obtain ⟨u,m,b⟩ := first t h
  exact none u m b

theorem faithAndTheRite (rite base canStudy : Nat → Prop)
    (first : ∀ t, rite t → ∃ u, u < t ∧ base u)
    (learn : ∀ u, base u → canStudy u) :
    ∀ t, (rite t → ∃ u, u < t ∧ base u ∧ canStudy u) ∧ ((∀ u, u < t → ¬ base u) → ¬ rite t) := by
  intro t
  have without := whiteGround rite base first t
  refine ⟨?_,without⟩
  intro h
  obtain ⟨u,i,g⟩ := first t h
  exact ⟨u,i,g,learn u g⟩

theorem testimonyOfTheTwoStates (speak evidence verify : Fin 2 → Prop)
    (can : ∀ d, speak d) (short : ∀ d, ¬ evidence d)
    (reason : ∀ d, ¬ evidence d → ¬ verify d) :
    (∀ d, speak d ∧ ¬ evidence d ∧ ¬ verify d) ∧ ¬ ∀ d, speak d → verify d :=
  ⟨fun d => ⟨can d,short d,reason d (short d)⟩,fun h => reason 0 (short 0) (h 0 (can 0))⟩

theorem whatRemainsInSong (speak evidence verify : Fin 2 → Prop)
    (can : ∀ d, speak d) (short : ∀ d, ¬ evidence d)
    (reason : ∀ d, ¬ evidence d → ¬ verify d)
    {kept current : Prop} (remains : kept) (past : ¬ current) :
    kept ∧ speak 1 ∧ ¬ evidence 1 ∧ ¬ verify 1 ∧ ¬ current := by
  obtain ⟨s,w,v⟩ := (testimonyOfTheTwoStates speak evidence verify can short reason).1 1
  exact ⟨remains,s,w,v,past⟩

theorem theThreeDynasties {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x)
    (x : Y) (basic : basis x) : observes 0 x ∧ observes 1 x ∧ observes 2 x := by
  have fromXia := inheritedRites basis observes xia transmit
  have shang := fromXia 1 x basic
  exact ⟨xia x basic,shang,transmit 1 x ⟨basic,shang⟩⟩

theorem zhouCulturalForm {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x) :
    (∀ x, basis x → observes 0 x ∧ observes 1 x ∧ observes 2 x) ∧
    ∀ x, (observes 0 x ∨ observes 1 x) ∧ ¬observes 2 x → ¬basis x := by
  have shared := theThreeDynasties basis observes xia transmit
  exact ⟨shared,fun x h b => h.2 (shared x b).2.2⟩

theorem aGroundForFollowingZhou {complete admire follow : Prop}
    (praise : complete → admire) (adopt : admire → follow) :
    complete → follow := fun h => adopt (praise h)

theorem whatCanBeVerified (evidence verify trust follow : Fin 2 → Prop)
    (needs : ∀ d, verify d → evidence d)
    (belief : ∀ d, ¬ verify d → ¬ trust d)
    (accept : ∀ d, ¬ trust d → ¬ follow d) :
    ∀ d, (trust d → evidence d) ∧ (follow d → evidence d) := by
  intro d
  have h : trust d → evidence d := fun t =>
    needs d (Classical.byContradiction (fun n => belief d n t))
  exact ⟨h,fun p => h (Classical.byContradiction (fun n => accept d n p))⟩

theorem earlierRitesAndAssent (speak evidence verify trust follow : Fin 2 → Prop)
    (can : ∀ d, speak d) (short : ∀ d, ¬ evidence d)
    (needs : ∀ d, verify d → evidence d)
    (belief : ∀ d, ¬ verify d → ¬ trust d)
    (accept : ∀ d, ¬ trust d → ¬ follow d)
    {kept current : Prop} (remains : kept) (past : ¬ current) :
    kept ∧ speak 1 ∧ ¬ current ∧ ¬ trust 1 ∧ ¬ follow 1 := by
  obtain ⟨r,s,w,v,n⟩ :=
    whatRemainsInSong speak evidence verify can short (fun d nw e => nw (needs d e)) remains past
  have required := (whatCanBeVerified evidence verify trust follow needs belief accept 1).2
  exact ⟨r,s,n,belief 1 v,fun h => w (required h)⟩

theorem thePresentRites {rank trust people establish current follow : Prop}
    (below : ¬rank) (belief : ¬rank → ¬trust) (accept : ¬trust → ¬people)
    (office : ¬rank → ¬establish) (used : current) (custom : current ∧ ¬rank → follow) :
    ¬people ∧ ¬establish ∧ follow :=
  ⟨accept (belief below),office below,custom ⟨used,below⟩⟩

theorem theAnswerAboutTheCalendar {complete admire follow : Prop}
    (praise : complete → admire) (adopt : admire → follow)
    (w : complete) (d : Dynasty) (calendar : newYear d = .yin) :
    follow ∧ d = .xia ∧ d ≠ .zhou := by
  have h := (selectingTheCalendar d).mp calendar
  exact ⟨aGroundForFollowingZhou praise adopt w,h,by rw [h]; intro bad; cases bad⟩

theorem allPairsBeforeTheCup {Pair : Type} (down : Pair → Nat) (invite drink : Nat)
    (waitForAll : ∀ p, down p < invite) (cup : invite < drink)
    (p : Pair) (t : Nat) (early : t ≤ down p) : t < drink :=
  Nat.lt_of_le_of_lt early (awaitingThePairs down invite drink waitForAll cup p)

theorem composureOfTheArcher {Person : Type} {judge firm hit returnSelf : Prop}
    (judgeHit : judge → firm) (hold : firm → hit)
    (other blame : Person → Prop) (j : Person)
    (look : ¬hit → returnSelf) (notBlame : ¬hit → ∀ y, other y → ¬ blame y)
    (prevails : other j) :
    ¬hit → ¬firm ∧ ¬judge ∧ returnSelf ∧ ¬ blame j := by
  intro b
  have n : ¬firm := fun f => b (hold f)
  exact ⟨n,fun c => n (judgeHit c),theShotThatMisses other blame j look notBlame prevails b⟩

theorem theWinnerAndTheLoser {Person Pair : Type} {judge firm hit returnSelf : Prop}
    (judgeHit : judge → firm) (hold : firm → hit)
    (other blame : Person → Prop) (winner : Pair → Person) (p : Pair)
    (look : ¬hit → returnSelf) (notBlame : ¬hit → ∀ y, other y → ¬ blame y)
    (prevails : other (winner p)) (down : Pair → Nat) (invite drink : Nat)
    (waitForAll : ∀ q, down q < invite) (cup : invite < drink)
    (h : ¬hit) : ¬firm ∧ ¬judge ∧ returnSelf ∧ ¬ blame (winner p) ∧ down p < drink := by
  have a := composureOfTheArcher judgeHit hold other blame (winner p) look notBlame prevails h
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,
    awaitingThePairs down invite drink waitForAll cup p⟩

theorem theArcherAndHisConduct {Y Pair Person : Type} (against forbid act : Fin 4 → Y → Prop)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    (i : Fin 4) (x : Y) (down : Pair → Nat) (invite drink : Nat)
    (early : ∀ q, invite ≤ down q → against i x)
    (does : act i x) (cup : invite < drink)
    {judge firm hit returnSelf : Prop}
    (judgeHit : judge → firm) (hold : firm → hit)
    (other blame : Person → Prop) (winner : Pair → Person) (p : Pair)
    (look : ¬hit → returnSelf) (notBlame : ¬hit → ∀ y, other y → ¬ blame y)
    (prevails : other (winner p))
    (h : ¬hit) : ¬firm ∧ ¬judge ∧ returnSelf ∧ ¬ blame (winner p) ∧ down p < drink := by
  have ready : ∀ q, down q < invite :=
    fun q => Nat.lt_of_not_ge (fun a => fourPractices against forbid act rule kept i x does (early q a))
  exact theWinnerAndTheLoser judgeHit hold other blame winner p look notBlame prevails
    down invite drink ready cup h

theorem onSeeingMourning {meet pass hasten quick : Prop}
    (walk : meet ∧ pass → hasten) (gloss : hasten → quick) :
    meet ∧ pass → quick :=
  fun h => gloss (walk h)

theorem onTheCarriage {meet funeral lean : Prop}
    (clothes : meet → funeral) (honour : funeral → lean) : meet → lean :=
  fun h => honour (clothes h)

theorem aChangeOfDress {Y : Type} (against forbid act : Fin 4 → Y → Prop)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    (i : Fin 4) (x : Y) {condole change : Prop}
    (dress : condole → change) (improper : change → against i x) :
    condole → change ∧ ¬ act i x :=
  fun h => ⟨dress h,fun a => fourPractices against forbid act rule kept i x a (improper (dress h))⟩

theorem aFriendWithoutAHome {friend noHome due promise place : Prop}
    (duty : friend ∧ noHome → due) (offer : friend ∧ noHome → promise)
    (mourn : friend → place) (dead : friend) :
    (noHome → place ∧ due ∧ promise) ∧ (¬ due → ¬ noHome) := by
  have h := burialForAFriend duty offer dead
  exact ⟨fun g => ⟨mourn dead,h g⟩,fun n g => n (h g).1⟩

theorem meatGivenByAFriend {Gift : Type} (bow meat honour likeOwn : Gift → Prop)
    (common : ∀ y, ¬ meat y → ¬ bow y) (ancestors : ∀ y, meat y → bow y ∧ honour y)
    (same : ∀ y, honour y → likeOwn y) : ∀ y, bow y → meat y ∧ likeOwn y := by
  intro y h
  obtain ⟨a,b⟩ := meatFromAFriend bow meat honour common ancestors y
  exact ⟨a.mp h,same _ (b h)⟩

theorem whereOneMayHasten {Y : Type} (against forbid act : Fin 4 → Y → Prop)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬act j y)
    (i : Fin 4) (x : Y) {meet pass hasten hall jade : Prop}
    (walk : meet ∧ pass → hasten) (gloss : hasten → act i x)
    (inside : hall → against i x) (holding : jade → against i x) :
    meet ∧ pass → ¬hall ∧ ¬jade := by
  intro occasion
  have h := onSeeingMourning walk gloss occasion
  have allowed := fourPractices against forbid act rule kept i x h
  exact ⟨fun a => allowed (inside a),fun b => allowed (holding b)⟩

theorem lookingWhenBowed {meet funeral lean tail : Prop}
    (clothes : meet → funeral) (honour : funeral → lean) (look : lean → tail) :
    meet → tail :=
  fun h => look (onTheCarriage clothes honour h)

theorem censusToTheKing {X : Type} (count report submit receive : X → Prop)
    {festival : Prop} (inform : ∀ x, count x → report x)
    (offer : ∀ x, report x ∧ festival → submit x) (bow : ∀ x, submit x → receive x)
    (x : X) : count x ∧ festival → receive x :=
  fun h => bow x (offer x ⟨inform x h.1,h.2⟩)

theorem carryingTheRegisters {X : Type} (count report submit receive : X → Prop)
    {festival : Prop} (inform : ∀ x, count x → report x)
    (offer : ∀ x, report x ∧ festival → submit x) (bow : ∀ x, submit x → receive x)
    (x : X) {respect meeting lean tail : Prop}
    (below : receive x → respect) (gesture : meeting ∧ respect → lean) (look : lean → tail) :
    count x ∧ festival → meeting → tail := by
  intro assembly encounter
  have honoured := censusToTheKing count report submit receive inform offer bow x assembly
  exact look (gesture ⟨encounter,below honoured⟩)

theorem sightWhenBowing {X : Type} (count report submit receive : X → Prop) {festival : Prop}
    (inform : ∀ x, count x → report x) (offer : ∀ x, report x ∧ festival → submit x)
    (bow : ∀ x, submit x → receive x) (x : X)
    {respect meeting meet funeral lean tail : Prop}
    (below : receive x → respect) (gesture : meeting ∧ respect → lean)
    (clothes : meet → funeral) (honour : funeral → lean) (look : lean → tail)
    {Y : Type} (against forbid act : Fin 4 → Y → Prop)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    (i : Fin 4) (inView : Y → Prop) (bound : ∀ y, tail ∧ ¬inView y → against i y) :
    meet ∨ (count x ∧ festival ∧ meeting) → ∀ y, act i y → inView y := by
  intro h y seen
  have t : tail := by
    rcases h with q|⟨d,f,b⟩
    · exact lookingWhenBowed clothes honour look q
    · exact carryingTheRegisters count report submit receive inform offer bow x below gesture look ⟨d,f⟩ b
  exact Classical.byContradiction fun n =>
    fourPractices against forbid act rule kept i y seen (bound y ⟨t,n⟩)

theorem fulfillingThePromise {friend noHome due promise fitting performable : Prop}
    (duty : friend ∧ noHome → due) (offer : friend ∧ noHome → promise)
    (dead : friend) (alone : noHome)
    (inAccord : due ∧ promise → fitting) (word : fitting → performable) : due ∧ performable := by
  have joint := burialForAFriend duty offer dead alone
  exact ⟨joint.1,word (inAccord joint)⟩

theorem actingOnTheDuty {friend noHome due promise fitting performable knows done brave : Prop}
    (duty : friend ∧ noHome → due) (offer : friend ∧ noHome → promise)
    (dead : friend) (alone : noHome)
    (inAccord : due ∧ promise → fitting) (word : fitting → performable)
    (fails : due ∧ knows ∧ ¬done → ¬brave)
    {Person : Type} (x : Person) (ren lost intend rite music : Person → Prop)
    (courage : ren x → brave) (heart : ∀ y, ¬ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬rite y ∧ ¬music y) :
    performable ∧ (knows ∧ ¬done → ¬ren x ∧ (intend x → ¬rite x ∧ ¬music x)) := by
  obtain ⟨d,w⟩ := fulfillingThePromise duty offer dead alone inAccord word
  refine ⟨w,?_⟩
  intro h
  have n : ¬ren x := fun r => fails ⟨d,h⟩ (courage r)
  exact ⟨n,renAndTheRites x ren lost intend rite music n heart use⟩

theorem respectInTheGift {Gift : Type} (bow meat honour likeOwn : Gift → Prop)
    (common : ∀ y, ¬meat y → ¬bow y) (ancestors : ∀ y, meat y → bow y ∧ honour y)
    (same : ∀ y, honour y → likeOwn y) (x : Gift)
    (rite : Gift → Nat → Prop) (base canStudy : Nat → Prop) (t : Nat)
    (first : ∀ n, rite x n → ∃ u, u < n ∧ base u) (learn : ∀ u, base u → canStudy u)
    (given : bow x) :
    meat x ∧ likeOwn x ∧ (rite x t → ∃ u, u < t ∧ base u ∧ canStudy u) := by
  obtain ⟨j,h⟩ := meatGivenByAFriend bow meat honour likeOwn common ancestors same x given
  exact ⟨j,h,(faithAndTheRite (rite x) base canStudy first learn t).1⟩

theorem dailyReviewAndTrust {Gift : Type} (bow meat honour likeOwn : Gift → Prop)
    (common : ∀ y, ¬meat y → ¬bow y) (ancestors : ∀ y, meat y → bow y ∧ honour y)
    (same : ∀ y, honour y → likeOwn y) (x : Gift)
    {Person : Type} (a : Person) (ren lost intend : Person → Prop)
    (observance : Person → Gift → Nat → Prop) (base canStudy conscientious sincere : Nat → Prop) (t : Nat)
    (first : ∀ n, observance a x n → ∃ u, u < n ∧ base u) (learn : ∀ u, base u → canStudy u)
    (given : bow x) (acted : observance a x t)
    (read : ∀ u, base u → conscientious u ∧ sincere u)
    (music : Person → Prop)
    (heart : ∀ y, ¬ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬observance y x t ∧ ¬music y)
    (aim : intend a) :
    meat x ∧ likeOwn x ∧ ren a ∧ ∃ u, u < t ∧ conscientious u ∧ sincere u ∧ canStudy u := by
  obtain ⟨j,h,requires⟩ := respectInTheGift bow meat honour likeOwn common ancestors same x
    (observance a) base canStudy t first learn given
  obtain ⟨u,e,b,k⟩ := requires acted
  have r : ren a := Classical.byContradiction fun n =>
    (renAndTheRites a ren lost intend (fun y => observance y x t) music n heart use aim).1 acted
  exact ⟨j,h,r,u,e,(read u b).1,(read u b).2,k⟩

theorem warningToTheRuler {lord minister rite loyalty : Prop}
    (send : lord → rite) (serve : minister → loyalty) (yin : rite → loyalty) :
    lord ∨ minister → loyalty :=
  fun h => ((theTwoOffices send serve).1 h).elim yin id

theorem theRulerAndTheRite {Person : Type} (a : Person)
    (ren lost intend rite music : Person → Prop)
    (heart : ∀ y, ¬ ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬ rite y ∧ ¬ music y)
    {lord minister loyalty peace : Prop}
    (send : lord → rite a) (serve : minister → loyalty) (both : lord ∧ minister → peace) :
    lord ∧ minister → rite a ∧ loyalty ∧ peace ∧ (intend a → ren a) := by
  intro fulfilled
  obtain ⟨l,z,t⟩ := (theTwoOffices send serve).2 peace both fulfilled
  exact ⟨l,z,t,fun aim => Classical.byContradiction fun n =>
    (renAndTheRites a ren lost intend rite music n heart use aim).1 l⟩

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

theorem theMinisterServingAbove (resent forbid act : Side → X → Prop)
    (rule : ∀ d x, resent d x → forbid (across d) x)
    (kept : ∀ d x, forbid d x → ¬ act d x) (x : X)
    {conscientious loyalty : Prop} (dislike : resent .below x)
    (offence : act .above x ↔ ¬conscientious) (means : loyalty ↔ conscientious) : loyalty := by
  apply means.mpr
  apply Classical.byContradiction
  intro n
  exact measureAllSides resent forbid act rule kept ⟨.below,x,dislike,offence.mpr n⟩

theorem serviceAndExertion {lord minister rite loyalty conscientious : Prop}
    (send : lord → rite) (serve : minister → loyalty)
    (yin : rite → loyalty) (act : Side → X → Prop) (x : X) (means : loyalty ↔ conscientious)
    (offence : act .above x ↔ ¬conscientious) :
    lord ∨ minister → ¬ act .above x := by
  have duty := warningToTheRuler send serve yin
  exact fun m h => offence.mp h (means.mp (duty m))

theorem sharedLikes {canMeasure shared asChildren asParents noMonopoly proper peace : Prop}
    (asFamily : canMeasure ∧ shared → asChildren ∧ asParents)
    (endOfChapter : shared ∧ noMonopoly → proper ∧ peace) :
    canMeasure ∧ shared → asChildren ∧ asParents ∧ (noMonopoly → proper ∧ peace) := by
  intro h
  obtain ⟨c,p⟩ := asFamily h
  exact ⟨c,p,fun n => endOfChapter ⟨h.2,n⟩⟩


variable {selfRight order act follow contrary : Prop}
  (againstOrder : ¬ selfRight ∧ order → ¬ follow)

theorem commandFollowed :
    order ∧ follow → selfRight :=
  fun h => Classical.byContradiction (fun n => againstOrder ⟨n,h.1⟩ h.2)

theorem exampleAndOrder (reverse : contrary → ¬ follow) :
    order ∧ follow → selfRight ∧ ¬ contrary :=
  fun h => ⟨commandFollowed againstOrder h,fun c => reverse c h.2⟩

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
