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

theorem steadfastThroughRites {Poetry Study Speak Stand Know Firm Stable : Prop}
    (poems : ¬ Poetry → ¬ Speak) (rites : ¬ Study → ¬ Stand)
    (knowledge : ¬ Know → ¬ Stand) (sense : Firm → Stand ∧ Stable) :
    Firm → Study ∧ Know ∧ Stable := by
  intro h
  obtain ⟨s,k⟩ := (standing poems rites knowledge).2 (sense h).1
  exact ⟨s,k,(sense h).2⟩

theorem orderInMusic {join blend distinct connected harmony clear continuous complete : Prop}
    (mix : blend → harmony) (sound : distinct → clear) (thread : connected → continuous)
    (finish : join ∧ harmony ∧ clear ∧ continuous → complete) :
    join ∧ blend ∧ distinct ∧ connected → complete :=
  fun h => finish ⟨h.1,mix h.2.1,sound h.2.2.1,thread h.2.2.2⟩

theorem learningThroughMusic {Poetry Study Speak Stand Know Firm Stable Mature L M : Prop}
    (poems : ¬ Poetry → ¬ Speak) (rites : ¬ Study → ¬ Stand)
    (knowledge : ¬ Know → ¬ Stand) (sense : Firm → Stand ∧ Stable)
    (source : Firm → L) (endOfStudy : Mature → M) :
    Firm ∧ Mature → Study ∧ Know ∧ L ∧ M := by
  rintro ⟨s,m⟩
  obtain ⟨a,b,_⟩ := steadfastThroughRites poems rites knowledge sense s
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

theorem atMountTai {minister offer due usurps accepted flatter : Prop}
    (ji : minister) (performed : offer) (rank : minister → ¬ due)
    (over : ¬ due ∧ offer → usurps) (reject : usurps → ¬ accepted)
    (seek : ¬ due ∧ offer → flatter) :
    usurps ∧ ¬ accepted ∧ flatter := by
  have out := And.intro (rank ji) performed
  exact ⟨over out,reject (over out),seek out⟩

theorem stoppingTheOffering {minister due usurps accepted flatter : Prop}
    {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4) (x : Y)
    (ji : minister) (performed : act i x) (rank : minister → ¬ due)
    (over : ¬ due ∧ act i x → usurps) (reject : usurps → ¬ accepted)
    (seek : ¬ due ∧ act i x → flatter) (breach : usurps → against i x)
    (rule : ∀ j y, against j y → forbid j y) :
    forbid i x ∧ ¬ accepted ∧ ¬ (∀ j y, forbid j y → ¬ act j y) := by
  obtain ⟨u,n,_⟩ := atMountTai ji performed rank over reject seek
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
    (empty : ¬ sorrow .formal) (real : sorrow .grieved)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x) :
    sorrow .grieved ∧ ¬ fitting .formal ∧ ¬ fitting .grieved :=
  ⟨real,fun f => empty (both _ f).1,fun f => short (both _ f).2⟩

theorem zaiWoOnPractice {neglectRites neglectMusic ruin decline : Prop}
    (ritual : neglectRites → ruin) (music : neglectMusic → decline) :
    ¬ ruin ∧ ¬ decline → ¬ neglectRites ∧ ¬ neglectMusic :=
  fun h => ⟨fun r => h.1 (ritual r),fun m => h.2 (music m)⟩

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

theorem depthOfVirtue {rites sincerity last far self transformed people : Prop}
    (endRites : rites → last) (ancestry : sincerity → far)
    (own : last ∧ far → self) (shared : transformed → people) :
    rites ∧ sincerity → last ∧ far ∧ self ∧ (transformed → people) :=
  fun h => ⟨endRites h.1,ancestry h.2,own ⟨endRites h.1,ancestry h.2⟩,shared⟩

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

theorem eatingAndOffering {food honour worship gift ancestors bow : Prop}
    (little : food → worship) (respect : worship → honour)
    (meat : gift → ancestors) (salute : ancestors → bow) :
    food ∧ gift → honour ∧ bow :=
  fun h => ⟨respect (little h.1),salute (meat h.2)⟩

theorem ritualInTheHouse {Y : Type} (fits occasion sings : Fin 3 → Prop)
    (words : ∀ h, fits h → occasion h) (houses : ∀ h, sings h ∧ ¬ occasion h)
    (ritual : Fin 3 → Y) (due : Fin 3 → Y → Prop)
    (done : Fin 3 → Fin 4 → Y → Prop) (i : Fin 4) (filial : Fin 3 → Prop)
    (omit : ∀ h x, due h x ∧ ¬ done h i x → ¬ filial h)
    (exceed : ∀ h x, ¬ due h x ∧ done h i x → ¬ filial h)
    (used : ∀ h, sings h → done h i (ritual h)) (limit : ∀ h, ¬ fits h → ¬ due h (ritual h))
    (against forbid : Fin 3 → Fin 4 → Y → Prop)
    (improper : ∀ h, ¬ due h (ritual h) → against h i (ritual h))
    (rule : ∀ h j x, against h j x → forbid h j x) :
    ∀ h, done h i (ritual h) ∧ forbid h i (ritual h) ∧ ¬ filial h ∧
      ¬ (∀ j y, forbid h j y → ¬ done h j y) := by
  intro h
  obtain ⟨song,no⟩ := hymnAtRemoval fits occasion sings words houses h
  have did := used h song
  refine ⟨did,rule h i _ (improper h (limit h no)),?_,?_⟩
  · intro p
    exact (sacrificeWithinOnePlace (due h) (done h i) (omit h) (exceed h) p).2
      ⟨_,limit h no,did⟩
  · intro kept
    exact fourPractices (against h) (forbid h) (done h) (rule h) kept i _ did
      (improper h (limit h no))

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

theorem selectingTheCalendar {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x) :
    (∀ x, basis x → observes 2 x) ∧ ∀ d, newYear d = .yin ↔ d = .xia := by
  refine ⟨inheritedRites basis observes xia transmit 2,?_⟩
  intro d
  cases d <;> simp [newYear]

theorem chariotCapAndDance (beautiful good : Dance → Prop)
    (shao : beautiful .shao ∧ good .shao) (wu : beautiful .wu ∧ ¬ good .wu)
    {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x)
    {solid ranks elegant measured chariot cap : Prop}
    (wood : solid ∧ ranks → chariot) (crown : elegant ∧ measured → cap) :
    solid ∧ ranks ∧ elegant ∧ measured → chariot ∧ cap ∧
      ∀ d m, (newYear d = .yin ∧ beautiful m ∧ good m) ↔ d = .xia ∧ m = .shao := by
  rintro ⟨s,r,e,h⟩
  have first := (selectingTheCalendar basis observes xia transmit).2
  exact ⟨wood ⟨s,r⟩,crown ⟨e,h⟩,fun d m =>
    and_congr (first d) ((musicForGovernment beautiful good shao wu).2 m)⟩

theorem mourningAndProportion (sorrow adequate fitting excess pare supply : Mourning → Prop)
    (empty : ¬ sorrow .formal) (real : sorrow .grieved)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x)
    (tooMuch : excess .formal) (reduce : ∀ x, excess x → pare x)
    (fill : ∀ x, ¬ adequate x → supply x) :
    ¬ fitting .formal ∧ pare .formal ∧ sorrow .grieved ∧ ¬ fitting .grieved ∧ supply .grieved := by
  obtain ⟨a,e,g⟩ := substanceOfGrief sorrow adequate fitting empty real short both
  exact ⟨e,reduce _ tooMuch,a,g,fill _ short⟩

inductive Usage where | silk | upper
theorem capAndBowing (allowed harms : Usage → Prop)
    (silk : ¬ harms .silk) (proper : ∀ x, ¬ harms x → allowed x)
    (rule : ∀ x, harms x → ¬ allowed x) (pride : harms .upper) :
    allowed .silk ∧ ¬ allowed .upper :=
  ⟨proper _ silk,rule _ pride⟩

theorem conditionsOfRemembrance (sorrow adequate fitting : Mourning → Prop)
    (empty : ¬ sorrow .formal) (real : sorrow .grieved)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x)
    {proxy held absent sincere asIfNot recall rites sincerity last self transformed people e g : Prop}
    (other : proxy → held ∧ absent) (lack : absent → ¬ sincere)
    (miss : held ∧ ¬ sincere → asIfNot) (heart : recall → sincere)
    (endRites : rites → last) (ancestry : sincerity → recall)
    (own : last ∧ recall → self) (shared : transformed → people)
    (first : rites ∧ e → fitting .formal) (second : rites ∧ g → fitting .grieved) :
    rites ∧ sincerity → ¬ e ∧ ¬ g ∧ ¬ proxy ∧ self ∧ (transformed → people) := by
  intro h
  obtain ⟨_,r,d,p⟩ := depthOfVirtue endRites ancestry own shared h
  obtain ⟨_,n,m⟩ := substanceOfGrief sorrow adequate fitting empty real short both
  exact ⟨fun u => n (first ⟨h.1,u⟩),fun v => m (second ⟨h.1,v⟩),
    fun t => (followingTheDeparted other lack miss heart t).2.2 r,d,p⟩

theorem whatMayBeOffered {meal fresh live seat taste cook offer kill : Prop}
    (e : meal → seat ∧ taste ∧ ¬ offer) (r : fresh → cook ∧ offer)
    (l : live → ¬ kill) :
    (meal → taste ∧ ¬ offer) ∧ (fresh → cook ∧ offer ∧ ¬ meal) ∧ (live → ¬ kill) :=
  ⟨fun h => (e h).2, fun h => ⟨(r h).1,(r h).2,fun a => (e a).2.2 (r h).2⟩,l⟩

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

theorem understandingDi {know light reaches easy participate complete : Prop}
    (grasp : know → light ∧ reaches) (govern : light ∧ reaches → easy)
    (needed : participate → complete) :
    (know → light ∧ easy) ∧ (¬ complete → ¬ participate) :=
  ⟨fun k => ⟨(grasp k).1,govern (grasp k)⟩,fun n p => n (needed p)⟩

theorem rememberingWithinOnesDue {Y : Type} (due done : Y → Prop) (x : Y)
    {filial king rites sincerity last far self transformed people : Prop}
    (omit : ∀ y, due y ∧ ¬ done y → ¬ filial)
    (exceed : ∀ y, ¬ due y ∧ done y → ¬ filial)
    (endRites : rites → last) (ancestry : sincerity → far)
    (own : last ∧ far → self) (shared : transformed → people) (only : due x → king) :
    rites ∧ sincerity ∧ filial → far ∧ self ∧ (transformed → people) ∧ (done x → king) := by
  rintro ⟨a,b,c⟩
  have h := (depthOfVirtue endRites ancestry own shared ⟨a,b⟩).2
  exact ⟨h.1,h.2.1,h.2.2,fun d => only ((properService due done omit exceed c x).mpr d)⟩

theorem dressInMourning {Y : Type} (against forbid act : Fin 4 → Y → Prop) (i : Fin 4)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    {mourn taste sound rest stage : Prop} (x : Y)
    (experience : mourn → taste ∧ sound ∧ rest)
    (forgo : taste ∧ sound ∧ rest → ¬ act i x) (time : stage → against i x) :
    (stage ∨ mourn → ¬ act i x) ∧ (mourn → sound) := by
  have h := mourningInConduct experience forgo
  exact ⟨fun q => q.elim (fun t d => fourPractices against forbid act rule kept i x d (time t))
    (fun j => (h j).2),fun j => (h j).1⟩

theorem dutiesAtTheEnd (sorrow adequate fitting : Mourning → Prop)
    (empty : ¬ sorrow .formal) (real : sorrow .grieved)
    (short : ¬ adequate .grieved) (both : ∀ x, fitting x → sorrow x ∧ adequate x)
    {proxy held absent sincere asIfNot recall rites sincerity last self transformed people e g : Prop}
    (other : proxy → held ∧ absent) (lack : absent → ¬ sincere)
    (miss : held ∧ ¬ sincere → asIfNot) (heart : recall → sincere)
    (endRites : rites → last) (ancestry : sincerity → recall)
    (own : last ∧ recall → self) (shared : transformed → people)
    (first : rites ∧ e → fitting .formal) (second : rites ∧ g → fitting .grieved)
    {Y : Type} {filial : Prop} (due done : Y → Prop) (x : Y)
    (omit : ∀ y, due y ∧ ¬ done y → ¬ filial)
    (exceed : ∀ y, ¬ due y ∧ done y → ¬ filial) :
    rites ∧ sincerity ∧ filial ∧ due x → done x ∧ ¬ e ∧ ¬ g ∧ ¬ proxy ∧ self := by
  rintro ⟨a,b,c,d⟩
  obtain ⟨f,k,n,h,_⟩ := conditionsOfRemembrance sorrow adequate fitting empty real short both
    other lack miss heart endRites ancestry own shared first second ⟨a,b⟩
  exact ⟨(properService due done omit exceed c x).mp d,f,k,n,h⟩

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
    {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x)
    (carry : Dynasty → Dance → Prop) (d : Dynasty) (m : Dance)
    {able : Prop} (take : carry d m → newYear d = .yin ∧ beautiful m ∧ good m)
    (requiresAbility : carry .xia .shao → able) :
    carry d m → d = .xia ∧ m = .shao ∧ able := by
  intro h
  obtain ⟨j,a,z⟩ := take h
  have cal := ((selectingTheCalendar basis observes xia transmit).2 d).mp j
  have song := ((musicForGovernment beautiful good shao wu).2 m).mp ⟨a,z⟩
  exact ⟨cal,song,requiresAbility (cal ▸ song ▸ h)⟩

theorem fourRanksAtTheOffering (position : Rank) (actual : Nat)
    (ji : position = .minister) (eight : actual = 8)
    {Y : Type} (against forbid act : Fin 4 → Y → Prop)
    (i : Fin 4) (x : Y) (excess : actual > rows position → against i x)
    (rule : ∀ j y, against j y → forbid j y) (did : act i x)
    {Person : Type} (j : Person) (ren lost : Person → Prop)
    (intend rite music : Nat → Person → Prop)
    (judgement : ¬ ren j) (heart : ∀ a, ¬ ren a → lost a)
    (use : ∀ a, lost a → intend 4 a → ¬ rite 4 a ∧ ¬ music 4 a) :
    against i x ∧ rows position = 4 ∧ (intend 4 j → ¬ rite 4 j ∧ ¬ music 4 j) := by
  have bad := (illicitDance position actual ji eight against forbid act i x excess rule did).1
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
    {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x)
    (carry : Dynasty → Dance → Prop) (d : Dynasty) (m : Dance)
    {able : Prop} (take : carry d m → newYear d = .yin ∧ beautiful m ∧ good m)
    (requiresAbility : carry .xia .shao → able)
    {Person : Type} (x : Person) (ren lost intend rite music : Person → Prop)
    (heart : ∀ y, ¬ ren y → lost y)
    (use : ∀ y, lost y → intend y → ¬ rite y ∧ ¬ music y)
    (enacted : carry .xia .shao → intend x ∧ music x) :
    carry d m → d = .xia ∧ m = .shao ∧ able ∧ ren x := by
  intro h
  obtain ⟨c,s,b⟩ := capacityForGovernment beautiful good shao wu basis observes xia transmit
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
    (silk : ¬ harms .silk) (proper : ∀ x, ¬ harms x → allowed x)
    (rule : ∀ x, harms x → ¬ allowed x) (pride : harms .upper)
    {atFoot full judged : Prop} (below : atFoot) (fulfil : atFoot → full)
    (readAs : full → judged) : ¬ allowed .upper ∧ full ∧ judged :=
  ⟨(capAndBowing allowed harms silk proper rule pride).2,fulfil below,readAs (fulfil below)⟩

theorem theTwoOffices {lord minister rite loyalty peace : Prop}
    (send : lord → rite) (serve : minister → loyalty) (both : lord ∧ minister → peace) :
    (lord → rite) ∧ (minister → loyalty) ∧ (lord ∧ minister → rite ∧ loyalty ∧ peace) :=
  ⟨send,serve,fun h => ⟨send h.1,serve h.2,both h⟩⟩

theorem toOfferInTheTemple {meal fresh live seat taste cook kill filial : Prop}
    {Y : Type} (due done : Y → Prop) (x : Y)
    (omit : ∀ y, due y ∧ ¬ done y → ¬ filial)
    (exceed : ∀ y, ¬ due y ∧ done y → ¬ filial)
    (e : meal → seat ∧ taste ∧ ¬ done x) (r : fresh → cook ∧ done x)
    (l : live → ¬ kill) :
    filial → (fresh → cook ∧ done x ∧ due x) ∧ (meal → taste ∧ ¬ done x ∧ ¬ due x) := by
  intro h
  have a := properService due done omit exceed h x
  obtain ⟨f,g,_⟩ := whatMayBeOffered e r l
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
    (common : ∀ y, ¬ meat y → ¬ bow y) (ancestors : ∀ y, meat y → honour y)
    (respect : ∀ y, honour y → bow y) :
    ∀ y, (bow y ↔ meat y) ∧ (bow y → honour y) := by
  intro y
  have a : bow y → meat y := fun b => Classical.byContradiction fun n => common y n b
  exact ⟨⟨a,fun j => respect y (ancestors y j)⟩,fun b => ancestors y (a b)⟩

theorem burialForAFriend {friend noHome due promise place : Prop}
    (duty : friend ∧ noHome → due) (offer : friend ∧ noHome → promise)
    (mourn : friend → place) : friend → place ∧ (noHome → due ∧ promise) :=
  fun f => ⟨mourn f,fun g => ⟨duty ⟨f,g⟩,offer ⟨f,g⟩⟩⟩

theorem thePlaceOfDi {Y : Type} (king celebrates entitled : Y → Prop)
    (r : Y) {gift : Prop} (given : gift) (use : gift → celebrates r)
    (rank : ¬ king r) (only : ∀ x, entitled x → king x)
    {sincere slack early late : Prop} (filialAt : Y → Prop) (course : celebrates r → sincere ∧ slack)
    (first : sincere → early) (after : slack → ¬ late)
    (omit : ∀ x, entitled x ∧ ¬ celebrates x → ¬ filialAt x)
    (exceed : ∀ x, ¬ entitled x ∧ celebrates x → ¬ filialAt x) :
    early ∧ ¬ late ∧ ¬ filialAt r ∧ ¬ (early → filialAt r) := by
  obtain ⟨wrong,a,b⟩ := afterLibation king celebrates entitled r given use rank only course first after
  have n : ¬ filialAt r := fun f => wrong ((properService (fun _ : Unit => entitled r)
    (fun _ => celebrates r) (fun _ => omit r) (fun _ => exceed r) f ()).mpr (use given))
  exact ⟨a,b,n,fun h => n (h a)⟩

theorem riteAfterThePouring {Y : Type} (king celebrates entitled : Y → Prop)
    (r : Y) {gift : Prop} (given : gift) (use : gift → celebrates r)
    (rank : ¬ king r) (only : ∀ x, entitled x → king x)
    {sincere slack know light reaches easy participate complete : Prop}
    (course : celebrates r → sincere ∧ slack)
    (grasp : know → light ∧ reaches) (govern : light ∧ reaches → easy)
    (needed : participate → complete) (less : slack → ¬ complete) : ¬ participate := by
  have held := (kinglySacrifice king celebrates entitled r given use rank only).1
  exact (understandingDi grasp govern needed).2 (less (course held).2)

theorem theSheepInTheTemple {Y : Type} (due done : Y → Prop) (x : Y)
    {filial sheep known restore moon robed : Prop}
    (omit : ∀ y, due y ∧ ¬ done y → ¬ filial)
    (exceed : ∀ y, ¬ due y ∧ done y → ¬ filial)
    (stopped : ¬ done x) (kept : sheep) (trace : sheep → known) (can : known → restore)
    (court : moon → robed) (atTemple : moon → due x) :
    moon → robed ∧ restore ∧ ¬ done x ∧ ¬ filial := by
  intro m
  obtain ⟨c,n,_,r⟩ := newMoon stopped kept trace can court m
  exact ⟨c,r,n,fun f => n ((properService due done omit exceed f x).mp (atTemple m))⟩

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
    ∀ t, (rite t → ∃ u, u < t ∧ canStudy u) ∧ ((∀ u, u < t → ¬ base u) → ¬ rite t) := by
  intro t
  refine ⟨?_,whiteGround rite base first t⟩
  intro h
  obtain ⟨u,i,g⟩ := first t h
  exact ⟨u,i,learn u g⟩

theorem testimonyOfTheTwoStates (speak evidence verify : Fin 2 → Prop)
    (can : ∀ d, speak d) (lack : ∀ d, ¬ verify d)
    (enough : ∀ d, evidence d → verify d) :
    (∀ d, speak d ∧ ¬ evidence d) ∧ ¬ ∀ d, speak d → verify d :=
  ⟨fun d => ⟨can d,fun w => lack d (enough d w)⟩,fun h => lack 0 (h 0 (can 0))⟩

theorem whatRemainsInSong (speak evidence verify : Fin 2 → Prop)
    (can : ∀ d, speak d) (lack : ∀ d, ¬ verify d)
    (enough : ∀ d, evidence d → verify d)
    {kept current : Prop} (remains : kept) (past : ¬ current) :
    kept ∧ speak 1 ∧ ¬ evidence 1 ∧ ¬ current := by
  have h := (testimonyOfTheTwoStates speak evidence verify can lack enough).1 1
  exact ⟨remains,h.1,h.2,past⟩

theorem theThreeDynasties {Y : Type} (basis : Y → Prop) (observes : Nat → Y → Prop)
    (xia : ∀ x, basis x → observes 0 x)
    (transmit : ∀ n x, basis x ∧ observes n x → observes (n+1) x)
    (speak evidence verify : Fin 2 → Prop)
    (can : ∀ d, speak d) (lack : ∀ d, ¬ verify d)
    (enough : ∀ d, evidence d → verify d)
    {kept current : Prop} (remains : kept) (past : ¬ current)
    (x : Y) (basic : basis x) :
    observes 1 x ∧ observes 2 x ∧ kept ∧ speak 1 ∧ ¬ evidence 1 ∧ ¬ current := by
  have a := inheritedRites basis observes xia transmit
  exact ⟨a 1 x basic,a 2 x basic,whatRemainsInSong speak evidence verify can lack enough remains past⟩

theorem allPairsBeforeTheCup {Pair : Type} (down : Pair → Nat) (invite drink : Nat)
    (waitForAll : ∀ p, down p < invite) (cup : invite < drink)
    (p : Pair) (t : Nat) (early : t ≤ down p) : t < drink :=
  Nat.lt_of_le_of_lt early (awaitingThePairs down invite drink waitForAll cup p)

theorem composureOfTheArcher {Person : Type} {judge firm aim body miss returnSelf : Prop}
    (judgeHit : judge → firm) (hold : firm → aim ∧ body)
    (other blame : Person → Prop) (j : Person)
    (look : miss → returnSelf) (notBlame : miss → ∀ y, other y → ¬ blame y)
    (prevails : other j) :
    judge ∧ miss → firm ∧ aim ∧ body ∧ returnSelf ∧ ¬ blame j := by
  rintro ⟨a,b⟩
  obtain ⟨h,i,g⟩ := lookingAtConduct judgeHit hold a
  exact ⟨h,i,g,theShotThatMisses other blame j look notBlame prevails b⟩

theorem theWinnerAndTheLoser {Person Pair : Type} {judge firm aim body miss returnSelf : Prop}
    (judgeHit : judge → firm) (hold : firm → aim ∧ body)
    (other blame : Person → Prop) (winner : Pair → Person) (p : Pair)
    (look : miss → returnSelf) (notBlame : miss → ∀ y, other y → ¬ blame y)
    (prevails : other (winner p)) (down : Pair → Nat) (invite drink : Nat)
    (waitForAll : ∀ q, down q < invite) (cup : invite < drink)
    (h : judge ∧ miss) : aim ∧ body ∧ returnSelf ∧ ¬ blame (winner p) ∧ down p < drink := by
  have a := composureOfTheArcher judgeHit hold other blame (winner p) look notBlame prevails h
  exact ⟨a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,
    allPairsBeforeTheCup down invite drink waitForAll cup p _ (Nat.le_refl _)⟩

theorem theArcherAndHisConduct {Y Pair Person : Type} (against forbid act : Fin 4 → Y → Prop)
    (rule : ∀ j y, against j y → forbid j y) (kept : ∀ j y, forbid j y → ¬ act j y)
    (i : Fin 4) (x : Y) (down : Pair → Nat) (invite drink : Nat)
    (early : ∀ q, invite ≤ down q → against i x)
    (does : act i x) (cup : invite < drink)
    {judge firm aim body miss returnSelf : Prop}
    (judgeHit : judge → firm) (hold : firm → aim ∧ body)
    (other blame : Person → Prop) (winner : Pair → Person) (p : Pair)
    (look : miss → returnSelf) (notBlame : miss → ∀ y, other y → ¬ blame y)
    (prevails : other (winner p))
    (h : judge ∧ miss) : aim ∧ body ∧ returnSelf ∧ ¬ blame (winner p) ∧ down p < drink := by
  have ready : ∀ q, down q < invite :=
    fun q => Nat.lt_of_not_ge (fun a => fourPractices against forbid act rule kept i x does (early q a))
  exact theWinnerAndTheLoser judgeHit hold other blame winner p look notBlame prevails
    down invite drink ready cup h

theorem onSeeingMourning {meet pass familiar rise hasten change : Prop}
    (stand : meet → rise) (walk : meet ∧ pass → hasten)
    (face : meet ∧ familiar → change) :
    meet ∧ pass ∧ familiar → rise ∧ hasten ∧ change :=
  fun h => ⟨stand h.1,walk ⟨h.1,h.2.1⟩,face ⟨h.1,h.2.2⟩⟩

theorem onTheCarriage {meet familiar change funeral lean : Prop}
    (face : meet ∧ familiar → change) (clothes : meet → funeral)
    (honour : funeral → lean) : meet ∧ familiar → change ∧ lean :=
  fun h => ⟨face h,honour (clothes h.1)⟩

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
  obtain ⟨l,h⟩ := burialForAFriend duty offer mourn dead
  exact ⟨fun g => ⟨l,h g⟩,fun n g => n (h g).1⟩

theorem meatGivenByAFriend {Gift : Type} (bow meat honour likeOwn : Gift → Prop)
    (common : ∀ y, ¬ meat y → ¬ bow y) (ancestors : ∀ y, meat y → honour y)
    (respect : ∀ y, honour y → bow y) (same : ∀ y, honour y → likeOwn y) :
    ∀ y, bow y → meat y ∧ likeOwn y := by
  intro y h
  obtain ⟨a,b⟩ := meatFromAFriend bow meat honour common ancestors respect y
  exact ⟨a.mp h,same _ (b h)⟩

theorem warningToTheRuler {lord minister rite loyalty peace : Prop}
    (send : lord → rite) (serve : minister → loyalty) (both : lord ∧ minister → peace)
    (yin : rite → loyalty) : (lord ∨ minister → loyalty) ∧ (lord ∧ minister → peace) := by
  obtain ⟨a,b,c⟩ := theTwoOffices send serve both
  exact ⟨fun h => h.elim (fun k => yin (a k)) b,fun h => (c h).2.2⟩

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
