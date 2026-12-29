import chapters.Hume

namespace Synthesis.Hume
open Roundtrip.Hume
set_option autoImplicit false

variable {X J T : Type}

-- IV. A description judged coherent is a test for a putative demonstration.
theorem untriedEffect (conceivable like nourishes : X → Prop)
    (different : ∃ x, conceivable x ∧ like x ∧ ¬ nourishes x) :
    ¬ ∀ x, conceivable x → like x → nourishes x := by
  obtain ⟨x,possible,matchBread,change⟩ := different
  exact fun all => change (all x possible matchBread)

-- Each j is a proposed argument for using past regularity to judge an untried case.
structure Reasons (J X : Type) where
  conceivable : X → Prop
  like : X → Prop
  nourishes : X → Prop
  different : ∃ x, conceivable x ∧ like x ∧ ¬ nourishes x
  demonstrative : J → Prop
  probable : J → Prop
  causal : J → Prop
  experimental : J → Prop
  presupposes : J → Prop
  division : ∀ j, demonstrative j ∨ probable j
  entails : ∀ j, demonstrative j → ∀ x, conceivable x → like x → nourishes x
  fact : ∀ j, probable j → causal j
  origin : ∀ j, causal j → experimental j
  projection : ∀ j, experimental j → presupposes j

theorem useOfExperience (r : Reasons J X) :
    ∀ j, r.probable j → r.experimental j ∧ r.presupposes j := by
  intro j h
  have exp := r.origin j (r.fact j h)
  exact ⟨exp,r.projection j exp⟩

theorem circle (r : Reasons J X) :
    ¬ ∃ j, ¬ r.presupposes j := by
  have gap := untriedEffect r.conceivable r.like r.nourishes r.different
  rintro ⟨j,fresh⟩
  rcases r.division j with d | p
  · exact gap (r.entails j d)
  · exact fresh (useOfExperience r j p).2

-- V. One experienced conjunction, with no contrary experiments in view.
structure Habit (T : Type) where
  presented : T → Prop
  accustomed : T → Prop
  passes : T → Prop
  believes : T → Prop
  custom : ∀ t, presented t → accustomed t → passes t
  enliven : ∀ t, presented t → accustomed t → passes t → believes t

theorem experiencedBelief (h : Habit T) :
    ∀ t, h.presented t → h.accustomed t → h.passes t ∧ h.believes t := by
  intro t now disposition
  have move := h.custom t now disposition
  exact ⟨move,h.enliven t now disposition move⟩

-- IV and V. The conjunction juxtaposes two claims. The argument
-- about projection ranges over proposed justifications, whereas
-- the particular belief depends on an occasion and a prior habit.
theorem groundsAndExpectation (r : Reasons J X) (h : Habit T)
    (t : T) (now : h.presented t) (trained : h.accustomed t) :
    h.believes t ∧ ¬ ∃ j, ¬ r.presupposes j :=
  ⟨(experiencedBelief h t now trained).2,circle r⟩

-- VII. The same actual succession figures in both definitions.
theorem causeInThought (h : Habit T) (a : X) (follow : X → Prop)
    (event : follow a) (trained : ∀ t, h.presented t → h.accustomed t) :
    customary a follow h.presented h.passes :=
  ⟨event,fun t cue => (experiencedBelief h t cue (trained t cue)).1⟩

theorem circumstancesOfNecessity (h : Habit T) (a : X) (like follow : X → Prop)
    (event : follow a) (trained : ∀ t, h.presented t → h.accustomed t) :
    (regular a like follow ∧ customary a follow h.presented h.passes) ↔
      ∀ x, like x → follow x := by
  have mental := causeInThought h a follow event trained
  exact ⟨fun both => both.1.2,fun uniform =>
    (twoDefinitions a like follow h.presented h.passes event).mpr ⟨uniform,mental.2⟩⟩

-- VIII. The links below record transitions of thought, not actual executions.
inductive Train {I : Type} (link : I → I → Prop) : I → I → Prop where
  | direct {i j : I} : link i j → Train link i j
  | more {i j k : I} : Train link i j → link j k → Train link i k

-- T 1.4.6.2–4. The supposed unchanging self and the successive
-- perceptions are kept separate in the copy test.
theorem noConstantImpression (appears : X → T → Prop) (self : Prop)
    (source : self → ∃ p, ∀ t, appears p t)
    (varies : ∀ p, ∃ t, ¬appears p t) :
    ¬(∃ p, ∀ t, appears p t) ∧ ¬self := by
  have none : ¬∃ p, ∀ t, appears p t := by
    rintro ⟨p,always⟩
    obtain ⟨t,absent⟩ := varies p
    exact absent (always t)
  exact ⟨none,fun known => none (source known)⟩

-- R and C describe links in the train as surveyed in thought.
structure Recall (X : Type) where
  image : X → X → Prop
  resemblance : X → X → Prop
  cause : X → X → Prop
  easy : X → X → Prop
  attributed : X → X → Prop
  remembers : X → Prop
  resembles : ∀ i j, image i j → resemblance i j
  likeness : ∀ i j, resemblance i j → easy i j
  habit : Habit (X × X)
  traces : ∀ i j, cause i j → habit.presented (i,j) ∧ habit.accustomed (i,j)
  ease : ∀ i j, habit.passes (i,j) → easy i j
  confusion : ∀ i j, Train easy i j → attributed i j

theorem trainOfPerceptions (r : Recall X) (p q : X)
    (chain : Train (fun i j => r.image i j ∨ r.cause i j) p q) :
    Train r.easy p q ∧ r.attributed p q := by
  have induced (i j : X) (cause : r.cause i j) : r.easy i j := by
    obtain ⟨cue,trained⟩ := r.traces i j cause
    exact r.ease i j (experiencedBelief r.habit (i,j) cue trained).1
  have step (i j : X) (edge : r.image i j ∨ r.cause i j) : r.easy i j :=
    edge.elim (fun h => r.likeness i j (r.resembles i j h)) (induced i j)
  have links : Train r.easy p q := by
    induction chain with
    | direct h => exact .direct (step _ _ h)
    | more _ h ih => exact .more ih (step _ _ h)
  exact ⟨links,r.confusion p q links⟩

theorem beyondMemory (r : Recall X) (p q : X) (lost : ¬r.remembers p)
    (traced : Train r.cause p q) :
    r.attributed p q ∧ ¬(∀ i, r.attributed i q → r.remembers i) := by
  have chain : Train (fun i j => r.image i j ∨ r.cause i j) p q := by
    induction traced with
    | direct h => exact .direct (.inr h)
    | more _ h ih => exact .more ih (.inr h)
  have same := (trainOfPerceptions r p q chain).2
  exact ⟨same,fun all => lost (all p same)⟩

theorem appendixOnIdentity (r : Recall X) (p q : X) (distinct : p ≠ q)
    (chain : Train (fun i j => r.image i j ∨ r.cause i j) p q)
    (separate observes : X → X → Prop)
    (existences : ∀ i j, i ≠ j → separate i j)
    (noBond : ∀ i j, separate i j → ¬observes i j) :
    Train r.easy p q ∧ r.attributed p q ∧ separate p q ∧
      ¬(∀ i j, r.attributed i j → observes i j) := by
  obtain ⟨path,same⟩ := trainOfPerceptions r p q chain
  have diff := existences p q distinct
  exact ⟨path,same,diff,fun rule => noBond p q diff (rule p q same)⟩

-- T 1.4.6.2–6,20. The two uses of 'identity' concern the same life.
theorem attributionThroughChange (r : Recall X) (p q : X) (lost : ¬r.remembers p)
    (traced : Train r.cause p q) (appears : X → T → Prop) (self : Prop)
    (source : self → ∃ i, ∀ t, appears i t)
    (varies : ∀ i, ∃ t, ¬appears i t) :
    r.attributed p q ∧ ¬r.remembers p ∧ ¬self ∧
      ¬(∀ i, r.attributed i q → ∃ j, ∀ t, appears j t) := by
  have assigned := (beyondMemory r p q lost traced).1
  obtain ⟨none,negative⟩ := noConstantImpression appears self source varies
  exact ⟨assigned,lost,negative,fun rule => none (rule p assigned)⟩

theorem connectedReasoning {I : Type} (human natural : I → I → Prop)
    (believes : I → Prop)
    (conduct : ∀ x y, human x y → believes x → believes y)
    (motion : ∀ x y, natural x y → believes x → believes y)
    (i j : I) (chain : Train (fun x y => human x y ∨ natural x y) i j)
    (start : believes i) : believes j := by
  have step (x y : I) (edge : human x y ∨ natural x y) : believes x → believes y :=
    edge.elim (conduct x y) (motion x y)
  induction chain with
  | direct edge => exact step _ _ edge start
  | more _ edge ih => exact step _ _ edge ih

theorem prisonersExpectation {I : Type} (human natural : I → I → Prop)
    (believes : I → Prop)
    (conduct : ∀ x y, human x y → believes x → believes y)
    (motion : ∀ x y, natural x y → believes x → believes y)
    (refusal execution separation bleeding convulsions death : I)
    (h : Habit T) (now : T) (escort : h.presented now) (fidelity : h.accustomed now)
    (guards : h.believes now → believes refusal) (sentence : human refusal execution)
    (axe : natural execution separation) (wound : natural separation bleeding)
    (effect : natural bleeding convulsions) (last : natural convulsions death) :
    believes death :=
  connectedReasoning human natural believes conduct motion refusal death
    (.more (.more (.more (.more (.direct (.inl sentence)) (.inr axe)) (.inr wound))
      (.inr effect)) (.inr last)) (guards (experiencedBelief h now escort fidelity).2)

-- VIII. A class of comparable motives and circumstances, with the corresponding act.
theorem influenceOfMotives (h : Habit T) (a : X) (like follow : X → Prop)
    (event : follow a) (trained : ∀ t, h.presented t → h.accustomed t)
    (pattern : ∀ x, like x → follow x) :
    regular a like follow ∧ customary a follow h.presented h.passes :=
  (circumstancesOfNecessity h a like follow event trained).mpr pattern

-- This is the direction from imputing an act to the evidence it supplies.
structure Imputation (X : Type) where
  blamed : X → Prop
  indication : X → Prop
  rooted : X → Prop
  necessitated : X → Prop
  forced : X → Prop
  temporary : X → Prop
  evidence : ∀ x, blamed x → indication x
  character : ∀ x, indication x → rooted x
  cause : ∀ x, rooted x → necessitated x
  violence : ∀ x, forced x → ¬ rooted x
  momentary : ∀ x, temporary x → ¬ rooted x

theorem durableOrigin (r : Imputation X) (x : X) (charge : r.blamed x) :
    r.indication x ∧ r.rooted x ∧ r.necessitated x := by
  have sign := r.evidence x charge
  have source := r.character x sign
  exact ⟨sign,source,r.cause x source⟩

theorem momentOrForce (r : Imputation X) :
    ∀ x, r.temporary x ∨ r.forced x → ¬ r.blamed x := by
  intro x circumstance charge
  have root := (durableOrigin r x charge).2.1
  exact circumstance.elim (fun h => r.momentary x h root) (fun h => r.violence x h root)

-- EHU 8.23, 31. Conditional powers, with no assertion that either
-- choice was made. Necessity retains the sense of 8.27–29.
theorem libertyInImputation (r : Imputation X)
    (free canRestIfChosen canMoveIfChosen : X → Prop)
    (definition : ∀ x, free x ↔ canRestIfChosen x ∧ canMoveIfChosen x)
    (required : ∀ x, r.blamed x → free x) :
    ∀ x, r.blamed x → r.necessitated x ∧ canRestIfChosen x ∧ canMoveIfChosen x ∧ ¬r.forced x := by
  intro x blame
  obtain ⟨rest,move⟩ := (definition x).mp (required x blame)
  exact ⟨(durableOrigin r x blame).2.2,rest,move,fun v => momentOrForce r x (.inr v) blame⟩

theorem reformation (r : Imputation X) (changed : X → Prop)
    (lost : ∀ x, changed x → ¬ r.indication x) :
    ∀ x, changed x → ¬ r.blamed x :=
  fun x reform charge => lost x reform (durableOrigin r x charge).1

-- X. The two sides are weights of contrary arguments, not rates of supernatural events.
theorem survivingEvidence (testimony experience : Nat) :
    (0 < testimony - experience ↔ experience < testimony) ∧
    (0 < testimony - experience → testimony - experience + experience = testimony ∧
      experience - testimony = 0) := by
  obtain ⟨boundary,loss⟩ := residualForce testimony experience
  refine ⟨boundary,?_⟩
  intro positive
  have stronger := Nat.le_of_lt (boundary.mp positive)
  exact ⟨loss stronger,Nat.sub_eq_zero_of_le stronger⟩

theorem noExcess (f m : Nat) (against : f ≤ m) : f - m = 0 := by
  have boundary := (survivingEvidence f m).1
  exact Nat.eq_zero_of_not_pos (fun positive => Nat.not_lt_of_le against (boundary.mp positive))

-- XII. A single customary belief excludes universal and lasting suspension.
theorem returnOfBelief (r : Reasons J X) (h : Habit T) (t : T)
    (event : h.presented t) (habit : h.accustomed t) :
    (¬ ∃ j, ¬ r.presupposes j) ∧ ¬ (∀ u, ¬ h.believes u) := by
  obtain ⟨belief,limits⟩ := groundsAndExpectation r h t event habit
  exact ⟨limits,fun suspension => suspension t belief⟩

-- Treatise 2.3.3.2–4. Original influence is a capacity of a kind
-- of reasoning taken by itself, independent of any antecedent impulse.
structure Deliberation (X : Type) where
  original : X → Prop
  demonstration : X → Prop
  experience : X → Prop
  types : ∀ x, demonstration x ∨ experience x
  directs : ∀ x, demonstration x → ¬original x
  discovers : ∀ x, experience x → ¬original x

theorem independentImpulse (d : Deliberation X) : ¬∃ x, d.original x := by
  rintro ⟨x,act⟩
  exact (d.types x).elim (fun h => d.directs x h act) (fun h => d.discovers x h act)

theorem contraryImpulse (d : Deliberation X) (prevents contrary : X → Prop)
    (requires : ∀ x, prevents x → contrary x)
    (alone : ∀ x, contrary x → d.original x) : ¬∃ x, prevents x := by
  rintro ⟨x,stops⟩
  exact independentImpulse d ⟨x,alone x (requires x stops)⟩

-- EPM App. I.18–19. For the explanation of this very desire,
-- next y x means that x is desired for the sake of y.
inductive Pursues (next : X → X → Prop) : X → X → Prop
  | here (x : X) : Pursues next x x
  | via {x y z : X} : next y x → Pursues next y z → Pursues next x z

theorem ultimateEnd (next : X → X → Prop) (x : X) (finite : Acc next x) :
    ∃ z, Pursues next x z ∧ ¬∃ y, next y z := by
  induction finite with
  | intro a _ ih =>
    by_cases h : ∃ y, next y a
    · obtain ⟨y,k⟩ := h
      obtain ⟨z,path,last⟩ := ih y k
      exact ⟨z,.via k path,last⟩
    · exact ⟨a,.here a,h⟩

theorem valuedInItself (next : X → X → Prop) (x : X) (finite : Acc next x)
    (desired felt : X → Prop) (want : desired x)
    (objectOf : ∀ a b, desired a → next b a → desired b)
    (immediate : ∀ a, desired a → (¬∃ b, next b a) → felt a) :
    ∃ z, Pursues next x z ∧ desired z ∧ (¬∃ y, next y z) ∧ felt z := by
  obtain ⟨z,path,last⟩ := ultimateEnd next x finite
  have propagation : ∀ a b, Pursues next a b → desired a → desired b := by
    intro a b h
    induction h with
    | here => exact id
    | via step _ ih => exact fun w => ih (objectOf _ _ w step)
  have wants := propagation x z path want
  exact ⟨z,path,wants,last,immediate z wants last⟩

-- T 3.2.1.2–3: the failure to act was initially taken to show disregard.
theorem impededMotive (r : Imputation X) (blocked esteemed : X → Prop)
    (wrongSign : ∀ x, blocked x → ¬r.indication x)
    (regard : ∀ x, blocked x → esteemed x) :
    ∀ x, blocked x → ¬r.blamed x ∧ esteemed x :=
  fun x obstacle =>
    ⟨fun blame => wrongSign x obstacle (durableOrigin r x blame).1,regard x obstacle⟩

-- T 3.2.1.4–8. Priority is order of explanation for this kind of action.
structure Priority (M : Type) where
  initial : M → Prop
  regard : M → Prop
  before : M → M → Prop
  merit : M
  ground : ∀ m, initial m → before m merit
  requires : ∀ m, regard m → before merit m
  noCircle : ∀ a b, before a b → ¬before b a

theorem firstGround {M : Type} (r : Priority M) :
    ∀ m, r.initial m → ¬r.regard m :=
  fun m h regard => r.noCircle m r.merit (r.ground m h) (r.requires m regard)

theorem dutyInPractice {M : Type} (r : Priority M)
    (possible : M → Prop) (duty : Prop)
    (source : duty → ∃ m, r.initial m ∧ possible m) :
    duty → ∃ m, possible m ∧ ¬r.regard m := by
  intro act
  obtain ⟨m,h,p⟩ := source act
  exact ⟨m,p,firstGround r m h⟩

-- T 3.2.2.9–11,22. Fix the society, the relevant rule and the stage
-- where each member has grounds for expecting concurrence.
structure Convention (X T : Type) where
  habits : X → Habit T
  occasion : X → T
  present : ∀ x, (habits x).presented (occasion x)
  learned : ∀ x, (habits x).accustomed (occasion x)
  common : Prop
  abstains : X → Prop
  stable : X → Prop
  justice : Prop
  property : Prop
  resolution : ∀ x, common → (habits x).believes (occasion x) → abstains x
  security : common → (∀ x, abstains x) → ∀ x, stable x
  concepts : common → (∀ x, abstains x) → (∀ x, stable x) → justice ∧ property

theorem expectOthers (r : Convention X T) :
    ∀ x, (r.habits x).passes (r.occasion x) ∧ (r.habits x).believes (r.occasion x) :=
  fun x => experiencedBelief (r.habits x) (r.occasion x) (r.present x) (r.learned x)

theorem mutualRestraint (r : Convention X T) (interest : r.common) :
    ∀ x, r.abstains x :=
  fun x => r.resolution x interest (expectOthers r x).2

theorem stablePossession (r : Convention X T) (interest : r.common) :
    (∀ x, r.stable x) ∧ r.justice ∧ r.property := by
  have abstain := mutualRestraint r interest
  have secure := r.security interest abstain
  exact ⟨secure,r.concepts interest abstain secure⟩

-- T 2.2.2 experiments 1–4. A passion is selected by the object and
-- the kind of impression. The restrictions in T 2.1.6 remain explicit.
inductive Person where
  | self | companion

inductive Feeling where
  | delight | unease

inductive Passion where
  | pride | humility | love | hatred

def towards : Passion → Person
  | .pride | .humility => .self
  | .love | .hatred => .companion

def tone : Passion → Feeling
  | .pride | .love => .delight
  | .humility | .hatred => .unease

def Double (p : Passion) (x : Person) (f : Feeling) :=
  towards p = x ∧ tone p = f

theorem circuitOfPassions (p : Passion) :
    (Double p .self .delight ↔ p = .pride) ∧
    (Double p .companion .delight ↔ p = .love) ∧
    (Double p .companion .unease ↔ p = .hatred) ∧
    (Double p .self .unease ↔ p = .humility) := by
  cases p <;> simp [Double,towards,tone]

structure Association (X : Type) where
  related : X → Person → Prop
  impression : X → Feeling → Prop
  occasions : X → Passion → Prop
  suitable : X → Prop
  requires : ∀ x p, occasions x p → related x (towards p) ∧ impression x (tone p)
  transfer : ∀ x i f, suitable x → related x i → impression x f →
    ∃ p, occasions x p ∧ Double p i f

theorem prideAndItsCause (a : Association X) (x : X) (fit : a.suitable x) :
    a.occasions x .pride ↔ a.related x .self ∧ a.impression x .delight := by
  refine ⟨a.requires x .pride,?_⟩
  rintro ⟨idea,pleasant⟩
  obtain ⟨p,passion,pair⟩ := a.transfer x _ _ fit idea pleasant
  exact (circuitOfPassions p).1.mp pair ▸ passion

theorem houseAndOwner {B : Type} (r : Convention X T) (interest : r.common)
    (a : Association B) (x : X) (house : B) (owns : X → B → Prop)
    (title : r.property → r.stable x → owns x house)
    (toSelf : owns x house → a.related house .self)
    (fit : a.suitable house) :
    owns x house ∧ (a.occasions house .pride ↔ a.impression house .delight) := by
  obtain ⟨secure,_,concept⟩ := stablePossession r interest
  have his := title concept (secure x)
  exact ⟨his, (prideAndItsCause a house fit).trans
    ⟨And.right,fun h => ⟨toSelf his,h⟩⟩⟩

theorem securityOfTheColumn {B : Type} (r : Convention X T) (interest : r.common)
    (a : Association B) (x : X) (house : B) (owns : X → B → Prop)
    (title : r.property → r.stable x → owns x house)
    (toSelf : owns x house → a.related house .self)
    (fit : a.suitable house) (narrow safe : B → Prop)
    (form : narrow house) (architectural : ∀ b, narrow b → safe b)
    (pleasant : ∀ b, safe b → a.impression b .delight) :
    owns x house ∧ safe house ∧ a.occasions house .pride := by
  obtain ⟨his,criterion⟩ := houseAndOwner r interest a x house owns title toSelf fit
  have security := architectural house form
  exact ⟨his,security,criterion.mpr (pleasant house security)⟩

-- T 2.2.2.11–13. The immediate impression precedes the further transition.
theorem kinAndAffection (a : Association X) (x : X) (fit : a.suitable x)
    (kin : a.related x .companion) :
    (a.impression x .delight → a.occasions x .love) ∧
    (a.impression x .unease → a.occasions x .hatred) := by
  constructor
  · intro h
    obtain ⟨p,given,pair⟩ := a.transfer x _ _ fit kin h
    exact (circuitOfPassions p).2.1.mp pair ▸ given
  · intro h
    obtain ⟨p,given,pair⟩ := a.transfer x _ _ fit kin h
    exact (circuitOfPassions p).2.2.1.mp pair ▸ given

-- Only effective movements of thought in the specified experiments count here.
structure Passage (a : Association X) where
  turns : X → Person → Person → Prop
  passes : X → Passion → Passion → Prop
  necessary : ∀ x p q, passes x p q → turns x (towards p) (towards q)
  assisted : ∀ x p i, a.occasions x p → turns x (towards p) i →
    ∃ q, passes x p q ∧ Double q i (tone p)

theorem backToSelf (a : Association X) (r : Passage a) (x : X) (fit : a.suitable x)
    (kin : a.related x .companion) (turn : r.turns x .companion .self) :
    (a.impression x .delight → r.passes x .love .pride) ∧
    (a.impression x .unease → r.passes x .hatred .humility) := by
  obtain ⟨happy,unhappy⟩ := kinAndAffection a x fit kin
  constructor
  · intro h
    obtain ⟨q,follows,pair⟩ := r.assisted x _ _ (happy h) turn
    exact (circuitOfPassions q).1.mp pair ▸ follows
  · intro h
    obtain ⟨q,follows,pair⟩ := r.assisted x _ _ (unhappy h) turn
    exact (circuitOfPassions q).2.2.2.mp pair ▸ follows

theorem attentionOnSelf (a : Association X) (r : Passage a) (x : X)
    (fit : a.suitable x) (own : a.related x .self) (pleasure : a.impression x .delight)
    (fixed : ¬r.turns x .self .companion) :
    a.occasions x .pride ∧ ¬r.passes x .pride .love := by
  exact ⟨(prideAndItsCause a x fit).2 ⟨own,pleasure⟩,
    fun h => fixed (r.necessary _ _ _ h)⟩

-- T 2.2.2.18–26. a and b name objects ordered by importance in our eyes.
theorem unequalAffections (important stronger smallerChange easier : X → X → Prop)
    (a b : X) (order : important a b)
    (degree : ∀ i j, important i j → stronger i j)
    (united : ∀ i j, stronger i j → smallerChange i j)
    (facility : ∀ i j, smallerChange i j → easier i j) :
    stronger a b ∧ smallerChange a b ∧ easier a b := by
  have strong := degree a b order
  have change := united a b strong
  exact ⟨strong,change,facility a b change⟩

theorem nearness (important stronger smallerChange easier : X → X → Prop)
    (a b : X) (order : important a b)
    (degree : ∀ i j, important i j → stronger i j)
    (united : ∀ i j, stronger i j → smallerChange i j)
    (facility : ∀ i j, smallerChange i j → easier i j)
    (near resistance openWay : Prop) (present : near)
    (offset : near → ¬resistance) (room : easier a b → ¬resistance → openWay) :
    ¬resistance ∧ openWay := by
  have bias := (unequalAffections important stronger smallerChange easier
    a b order degree united facility).2.2
  exact ⟨offset present,room bias (offset present)⟩

theorem approbation (a : Association X) (r : Passage a) (x y : X)
    (fit : a.suitable x) (own : a.related x .self) (pleasure : a.impression x .delight)
    (fixed : ¬r.turns x .self .companion)
    (pleased : a.occasions y .pride) (returning : r.turns y .self .companion) :
    a.occasions x .pride ∧ ¬r.passes x .pride .love ∧ r.passes y .pride .love ∧ x ≠ y := by
  obtain ⟨first,stops⟩ := attentionOnSelf a r x fit own pleasure fixed
  obtain ⟨q,transfer,pair⟩ := r.assisted y _ _ pleased returning
  have proceeds : r.passes y .pride .love := (circuitOfPassions q).2.1.mp pair ▸ transfer
  exact ⟨first,stops,proceeds,fun h => stops (h.symm ▸ proceeds)⟩

-- T 2.2.6. The attending desire is indexed to a particular occasion
-- of imagining the fortune of the person already loved or hated.
structure Desire (a : Association X) (T : Type) where
  considers : X → T → Feeling → Prop
  wants : X → T → Feeling → Prop
  avoids : X → T → Feeling → Prop
  love : ∀ x t, a.occasions x .love → considers x t .delight → wants x t .delight
  kindness : ∀ x t, a.occasions x .love → considers x t .unease → avoids x t .unease
  hatred : ∀ x t, a.occasions x .hatred → considers x t .unease → wants x t .unease
  anger : ∀ x t, a.occasions x .hatred → considers x t .delight → avoids x t .delight

theorem affectionAndDesire (a : Association X) (d : Desire a T)
    (x : X) (fit : a.suitable x) (kin : a.related x .companion)
    (t : T) :
    (a.impression x .delight → (d.considers x t .delight → d.wants x t .delight) ∧
      (d.considers x t .unease → d.avoids x t .unease)) ∧
    (a.impression x .unease → (d.considers x t .unease → d.wants x t .unease) ∧
      (d.considers x t .delight → d.avoids x t .delight)) := by
  obtain ⟨love,hate⟩ := kinAndAffection a x fit kin
  exact ⟨fun h => ⟨d.love x t (love h),d.kindness x t (love h)⟩,
    fun h => ⟨d.hatred x t (hate h),d.anger x t (hate h)⟩⟩

theorem persistenceOfPassion (passion considers desires : T → Prop)
    (needs : ∀ t, desires t → considers t)
    (duration : ∃ t, passion t ∧ ¬considers t) :
    (∃ t, passion t ∧ ¬desires t) ∧ ¬∀ t, passion t → desires t := by
  obtain ⟨t,h,n⟩ := duration
  have neg := fun d => n (needs t d)
  exact ⟨⟨t,h,neg⟩,fun all => neg (all t h)⟩

theorem occasionsOfDesire (a : Association X) (d : Desire a T)
    (x : X) (fit : a.suitable x) (kin : a.related x .companion)
    (pleasant : a.impression x .delight) (continues : T → Prop)
    (needs : ∀ t, d.wants x t .delight → d.considers x t .delight)
    (persist : ∃ t, continues t ∧ ¬d.considers x t .delight) :
    (∀ t, d.considers x t .delight ↔ d.wants x t .delight) ∧
    ∃ t, continues t ∧ ¬d.wants x t .delight :=
  ⟨fun t => ⟨((affectionAndDesire a d x fit kin t).1 pleasant).1,needs t⟩,
    (persistenceOfPassion continues _ _ needs persist).1⟩

structure Communication (X : Type) where
  misery : X → Prop
  related : X → Prop
  lively : X → Prop
  feels : X → Prop
  human : ∀ x, misery x → related x
  force : ∀ x, misery x → related x → lively x
  sympathy : ∀ x, lively x → feels x

theorem sufferingBySympathy (c : Communication X) :
    ∀ x, c.misery x → c.feels x :=
  fun x h => c.sympathy x (c.force x h (c.human x h))

theorem pityOfStrangers (c : Communication X) (friend pity : X → Prop)
    (x : X) (pain : c.misery x) (stranger : ¬friend x)
    (concern : ¬friend x → c.feels x → pity x) :
    pity x ∧ ¬∀ y, pity y → friend y := by
  have p := concern stranger (sufferingBySympathy c x pain)
  exact ⟨p,fun all => stranger (all x p)⟩

theorem patience (condition usual imagines suffers felt : Prop)
    (association : condition → usual) (fancy : usual → imagines)
    (passage : imagines → felt) (unmoved : ¬suffers) (adversity : condition) :
    felt ∧ ¬suffers ∧ ¬(felt → suffers) :=
  have h := passage (fancy (association adversity))
  ⟨h,unmoved,fun rule => unmoved (rule h)⟩

theorem pleasureInComparison (misery estimate brighter pleasure : X → Prop)
    (compareSelf : ∀ x, misery x → estimate x → brighter x)
    (satisfaction : ∀ x, brighter x → pleasure x) :
    ∀ x, misery x → estimate x → pleasure x :=
  fun x h e => satisfaction x (compareSelf x h e)

theorem comparingFortunes (c : Communication X)
    (estimate brighter pleasure : X → Prop)
    (compareSelf : ∀ x, c.misery x → estimate x → brighter x)
    (satisfaction : ∀ x, brighter x → pleasure x) (x : X) (h : c.misery x) :
    c.feels x ∧ (estimate x → pleasure x) :=
  ⟨sufferingBySympathy c x h,
   pleasureInComparison c.misery estimate brighter pleasure compareSelf satisfaction x h⟩

theorem maliciousAim (misery estimate brighter pleasure purpose wrong malice : X → Prop)
    (compareSelf : ∀ x, misery x → estimate x → brighter x)
    (satisfaction : ∀ x, brighter x → pleasure x)
    (unprovoked : ∀ x, purpose x → ¬wrong x → malice x)
    (x : X) (aim : purpose x) (noInjury : ¬wrong x) :
    malice x ∧ (misery x → estimate x → pleasure x) :=
  ⟨unprovoked _ aim noInjury,
    pleasureInComparison misery estimate brighter pleasure compareSelf satisfaction x⟩

inductive Impulse where
  | pity | malice | benevolence | anger

def aimsAt : Impulse → Feeling
  | .pity | .benevolence => .delight
  | .malice | .anger => .unease

def avoidsWhat : Impulse → Feeling
  | .pity | .benevolence => .unease
  | .malice | .anger => .delight

def parallelImpulse (i j : Impulse) := aimsAt i = aimsAt j ∧ avoidsWhat i = avoidsWhat j

theorem similarDirection :
    parallelImpulse .pity .benevolence ∧ parallelImpulse .malice .anger :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem throughDirection (link : Impulse → Passion → Prop)
    (related : Impulse → Passion → Prop)
    (first : link .benevolence .love) (second : link .anger .hatred)
    (indirect : ∀ i j v, parallelImpulse i j → link j v → related i v) :
    related .pity .love ∧ related .malice .hatred :=
  ⟨indirect _ _ _ similarDirection.1 first,indirect _ _ _ similarDirection.2 second⟩

theorem extendedSympathy (prospect sharesBoth parallel : Prop) :
    (∀ {strong : Prop}, (strong → prospect) → (strong → prospect → sharesBoth) →
      (sharesBoth → parallel) → strong → sharesBoth ∧ parallel) ∧
    (∀ {weak : Prop}, (weak → ¬prospect) → (sharesBoth → prospect) →
      (parallel → sharesBoth) → weak → ¬parallel) :=
  ⟨fun transfer two sufficient h =>
    ⟨two h (transfer h),sufficient (two h (transfer h))⟩,
    fun narrow needs necessary h p => narrow h (needs (necessary p))⟩

def attends (a : Association X) (d : Desire a T) (i : Impulse) (v : Passion) :=
  ∀ x t, a.occasions x v →
    (d.considers x t (aimsAt i) → d.wants x t (aimsAt i)) ∧
    (d.considers x t (avoidsWhat i) → d.avoids x t (avoidsWhat i))

theorem revivedDirection (a : Association X) (d : Desire a T) :
    attends a d .pity .love ∧ attends a d .malice .hatred := by
  apply throughDirection (attends a d) (attends a d)
  · exact fun x t h => ⟨d.love x t h,d.kindness x t h⟩
  · exact fun x t h => ⟨d.hatred x t h,d.anger x t h⟩
  · intro i j v h link x t e
    rw [h.1,h.2]
    exact link x t e

theorem pityAndWelfare (a : Association X) (d : Desire a T)
    (x : X) (fit : a.suitable x) (kin : a.related x .companion)
    (pleasant : a.impression x .delight) (t : T)
    (happiness : d.considers x t (aimsAt .pity))
    (sorrow : d.considers x t (avoidsWhat .pity)) :
    d.wants x t (aimsAt .pity) ∧ d.avoids x t (avoidsWhat .pity) := by
  have love := (kinAndAffection a x fit kin).1 pleasant
  obtain ⟨w,e⟩ := (revivedDirection a d).1 x t love
  exact ⟨w happiness,e sorrow⟩

theorem sympathyInAdversity (c : Communication X) (x : X) (usual suffers : Prop)
    (association : c.misery x → usual) (fancy : usual → c.lively x)
    (unmoved : ¬suffers) (adversity : c.misery x)
    (strong weak prospect sharesBoth parallel : Prop)
    (transfer : c.feels x → strong → prospect) (narrow : c.feels x → weak → ¬prospect)
    (two : strong → prospect → sharesBoth) (needs : sharesBoth → prospect)
    (sufficient : sharesBoth → parallel) (necessary : parallel → sharesBoth) :
    c.feels x ∧ ¬suffers ∧ (strong → sharesBoth ∧ parallel) ∧ (weak → ¬parallel) := by
  obtain ⟨felt,n,_⟩ := patience _ _ _ _ _ association fancy (c.sympathy x) unmoved adversity
  obtain ⟨both,one⟩ := extendedSympathy prospect sharesBoth parallel
  exact ⟨felt,n,both (transfer felt) two sufficient,one (narrow felt) needs necessary⟩

theorem strongConcern (c : Communication X) (x : X)
    (strong prospect sharesBoth parallel affection : Prop)
    (transfer : strong → prospect) (two : strong → prospect → sharesBoth)
    (sufficient : sharesBoth → parallel)
    (direction : c.feels x ∧ parallel → affection)
    (adverse : c.misery x) (great : strong) :
    c.feels x ∧ sharesBoth ∧ affection := by
  have present := sufferingBySympathy c x adverse
  obtain ⟨both,p⟩ := (extendedSympathy prospect sharesBoth parallel).1 transfer two sufficient great
  exact ⟨present,both,direction ⟨present,p⟩⟩

theorem repeatedComparison (first gain smaller compares pain : Prop)
    (old : first) (rise : gain) (decline : gain → smaller)
    (compare : first → smaller → compares) (change : compares → pain) :
    smaller ∧ compares ∧ pain :=
  let less := decline rise
  let h := compare old less
  ⟨less,h,change h⟩

theorem envyAtADistance (relation compare envy : X → Prop)
    (requires : ∀ x, envy x → compare x)
    (tie : ∀ x, compare x → relation x) :
    (∀ x, envy x → relation x) ∧
    (∀ {large : X → Prop}, (∀ x, large x → ¬relation x) → ∀ x, large x → ¬envy x) :=
  ⟨fun x e => tie x (requires x e),fun far x h e => far x h (tie x (requires x e))⟩

theorem relationsOfPoets (tie compare near envy : X → Prop)
    (requires : ∀ x, envy x → compare x)
    (requiresTie : ∀ x, compare x → tie x)
    (pair : X) (merit : near pair) (different : ¬tie pair) :
    ¬envy pair ∧ ¬∀ x, near x → envy x := by
  have h := (envyAtADistance tie compare envy requires requiresTie).2
    (large := fun x => ¬tie x) (fun _ n => n) pair different
  exact ⟨h,fun general => h (general pair merit)⟩

theorem respectAndContempt (a : Association X) (i j : X)
    (other : a.suitable i) (withSelf : a.suitable j)
    (his : a.related i .companion) (mine : a.related j .self)
    (respect contempt : Prop)
    (mixed : a.occasions i .love → a.occasions j .humility → respect)
    (mixed' : a.occasions i .hatred → a.occasions j .pride → contempt) :
    (a.impression i .delight ∧ a.impression j .unease → respect) ∧
    (a.impression i .unease ∧ a.impression j .delight → contempt) := by
  obtain ⟨l,h⟩ := kinAndAffection a i other his
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨v,occ,both⟩ := a.transfer j _ _ withSelf mine q
    exact mixed (l p) ((circuitOfPassions v).2.2.2.mp both ▸ occ)
  · rintro ⟨p,q⟩
    obtain ⟨v,occ,both⟩ := a.transfer j _ _ withSelf mine q
    exact mixed' (h p) ((circuitOfPassions v).1.mp both ▸ occ)

theorem prideInTheComparison (a : Association X) (x : X)
    (humility : Prop) (comparison : humility → a.occasions x .pride) :
    humility → a.impression x .delight :=
  fun h => (a.requires x .pride (comparison h)).2

theorem pleasureBeforeEnvy (misery estimate brighter pleasure : X → Prop)
    (compareSelf : ∀ x, misery x → estimate x → brighter x)
    (satisfaction : ∀ x, brighter x → pleasure x) (x : X)
    (adverse : misery x) (look : estimate x)
    (gain smaller compares pain : Prop) (rise : gain) (decline : gain → smaller)
    (compare : pleasure x → smaller → compares) (change : compares → pain) :
    pleasure x ∧ smaller ∧ compares ∧ pain := by
  have h := pleasureInComparison misery estimate brighter pleasure compareSelf satisfaction x adverse look
  exact ⟨h,repeatedComparison (pleasure x) gain smaller compares pain h rise decline compare change⟩

theorem thePoetsConsideredDirectly (a : Association X) (x : X)
    (fit : a.suitable x) (his : a.related x .companion)
    (pleasant : a.impression x .delight)
    (tie compare near envy humility : X → Prop)
    (requires : ∀ y, envy y → compare y)
    (requiresTie : ∀ y, compare y → tie y)
    (tacit : ∀ y, humility y → compare y)
    (merit : near x) (different : ¬tie x) :
    a.occasions x .love ∧ ¬envy x ∧ ¬humility x ∧ ¬∀ y, near y → envy y := by
  obtain ⟨e,h⟩ := relationsOfPoets tie compare near envy requires requiresTie x merit different
  exact ⟨(kinAndAffection a x fit his).1 pleasant,e,fun u => different (requiresTie x (tacit x u)),h⟩

theorem whenTwoPeopleApproach {near link respect contempt felt uneasy : Prop}
    (together : near → link)
    (meet : respect → contempt → link → felt) (clash : felt → uneasy) :
    respect ∧ contempt ∧ near → felt ∧ uneasy := by
  rintro ⟨r,c,n⟩
  have h := meet r c (together n)
  exact ⟨h,clash h⟩

theorem relationOfTheObjects {link felt : Prop} (need : felt → link) :
    ¬link → ¬felt :=
  fun n h => n (need h)

theorem affectsOfTheSpectator (a : Association X) (i j k l : X)
    (fit : a.suitable i ∧ a.suitable j ∧ a.suitable k ∧ a.suitable l)
    (belongs : a.related i .companion ∧ a.related j .self ∧ a.related k .companion ∧ a.related l .self)
    (views : a.impression i .delight ∧ a.impression j .unease ∧ a.impression k .unease ∧ a.impression l .delight)
    (r c : X → X → Prop)
    (mixed : ∀ x y, a.occasions x .love → a.occasions y .humility → r x y)
    (mixed' : ∀ x y, a.occasions x .hatred → a.occasions y .pride → c x y)
    {near link felt uneasy : Prop}
    (together : near → link)
    (meet : r i j → c k l → link → felt) (clash : felt → uneasy)
    (place : near) :
    r i j ∧ c k l ∧ felt ∧ uneasy := by
  obtain ⟨fi,fj,fk,fl⟩ := fit
  obtain ⟨bi,bj,bk,bl⟩ := belongs
  obtain ⟨u,v,w,z⟩ := views
  have first := (respectAndContempt a i j fi fj bi bj _ _ (mixed i j) (mixed' i j)).1 ⟨u,v⟩
  have last := (respectAndContempt a k l fk fl bk bl _ _ (mixed k l) (mixed' k l)).2 ⟨w,z⟩
  exact ⟨first,last,whenTwoPeopleApproach together meet clash ⟨first,last,place⟩⟩

theorem signsOfDeference {superior distance bound marks : Prop}
    (inclines : superior → distance)
    (redoubles : superior → bound → marks) :
    (superior ∧ bound → distance ∧ marks) ∧ (bound ∧ ¬marks → ¬superior) :=
  ⟨fun h => ⟨inclines h.1,redoubles h.1 h.2⟩,fun h s => h.2 (redoubles s h.1)⟩

theorem feltByTheSuperior {near link respect contempt felt uneasy : Prop}
    (together : near → link)
    (meet : respect → contempt → link → felt) (clash : felt → uneasy)
    {superior bound marks more : Prop}
    (redoubles : superior → bound → marks)
    (r : respect) (c : contempt) (n : near) (b : bound) (omit : ¬marks)
    (reason : uneasy → ¬superior → more) : more :=
  reason (whenTwoPeopleApproach together meet clash ⟨r,c,n⟩).2
    (fun s => omit (redoubles s b))

theorem courtesyAndAffection (a : Association X) (x : X)
    {superior distance bound marks : Prop}
    (inclines : superior → distance) (redoubles : superior → bound → marks)
    (sense : superior) (near : bound)
    (agreeable : marks → a.impression x .delight)
    (fit : a.suitable x) (his : a.related x .companion) :
    distance ∧ a.impression x .delight ∧ a.occasions x .love := by
  obtain ⟨d,r⟩ := (signsOfDeference inclines redoubles).1 ⟨sense,near⟩
  have pleasure := agreeable r
  exact ⟨d,pleasure,(kinAndAffection a x fit his).1 pleasure⟩

theorem aSubordinateDesire (parallel secondary related : X → X → Prop)
    (byMeans : ∀ x y z, parallel x y → secondary y z → related x z)
    (u s p : X) (inclination : parallel u s) (means : secondary s p) :
    related u p :=
  byMeans u s p inclination means

theorem fromBeautyToAppetite (parallel secondary related : X → X → Prop)
    (byMeans : ∀ x y z, parallel x y → secondary y z → related x z)
    (u s p : X) (inclination : parallel u s) (means : secondary s p)
    {agreeable enjoyment alike tendency : Prop} (pleased : agreeable) (beauty : enjoyment)
    (same : agreeable → enjoyment → alike) (pair : alike → related u p → tendency) :
    alike ∧ related u p ∧ tendency := by
  have h := aSubordinateDesire parallel secondary related byMeans u s p inclination means
  exact ⟨same pleased beauty,h,pair (same pleased beauty) h⟩

theorem beautyAndGoodWill (a : Association X) (d : Desire a T) (x : X) (t : T)
    (fit : a.suitable x) (his : a.related x .companion)
    (beauty : a.impression x .delight)
    (happy : d.considers x t .delight) (sad : d.considers x t .unease)
    (parallel secondary related : X → X → Prop)
    (byMeans : ∀ i y z, parallel i y → secondary y z → related i z)
    (s p : X) (inclination : parallel x s) (means : secondary s p)
    {agreeable alike tendency : Prop} (pleased : agreeable)
    (same : agreeable → a.impression x .delight → alike) (pair : alike → related x p → tendency) :
    d.wants x t .delight ∧ d.avoids x t .unease ∧ tendency := by
  obtain ⟨h,k⟩ := (affectionAndDesire a d x fit his t).1 beauty
  have g := fromBeautyToAppetite parallel secondary related byMeans x s p inclination means pleased beauty same pair
  exact ⟨h happy,k sad,g.2.2⟩

theorem desireFirst (desire kindness beauty : X → T → Prop)
    (goodWill : ∀ x t, desire x t → kindness x t)
    (appears : ∀ x t, desire x t → beauty x t)
    (someCase : ∃ x t, desire x t) :
    ∃ x t, desire x t ∧ kindness x t ∧ beauty x t := by
  obtain ⟨x,t,h⟩ := someCase
  exact ⟨x,t,h,goodWill x t h,appears x t h⟩

theorem fromEsteem (parallel secondary related : X → X → Prop)
    (byMeans : ∀ i y z, parallel i y → secondary y z → related i z)
    (s p : X) (means : secondary s p)
    (esteem pleased alike tendency : X → Prop)
    (sequence' : ∃ x, esteem x ∧ pleased x)
    (approach : ∀ x, pleased x → parallel x s)
    (agreeable : Prop) (limited : agreeable)
    (same : ∀ x, agreeable → pleased x → alike x) (pair : ∀ x, alike x → related x p → tendency x) :
    ∃ x, esteem x ∧ related x p ∧ tendency x := by
  obtain ⟨x,e,b⟩ := sequence'
  exact ⟨x,e,(fromBeautyToAppetite parallel secondary related byMeans x s p
    (approach x b) means limited b (same x) (pair x)).2⟩

theorem sameBeloved (love : X → X → Prop)
    (link : ∀ x y, x ≠ y → ¬love x y) (x : X) (given : ∃ y, love x y) :
    love x x ∧ ∀ y, love x y → y = x := by
  have same : ∀ y, love x y → y = x :=
    fun y h => Classical.byContradiction fun n => link x y (Ne.symm n) h
  obtain ⟨y,h⟩ := given
  exact ⟨same y h ▸ h,same⟩

theorem inTheCourseOfDesire (a : Association (X × T))
    (desire kindness beauty : X → T → Prop)
    (goodWill : ∀ x t, desire x t → kindness x t)
    (appears : ∀ x t, desire x t → beauty x t)
    (someCase : ∃ x t, desire x t)
    (fit : ∀ x t, desire x t → a.suitable (x,t))
    (his : ∀ x t, beauty x t → a.related (x,t) .companion)
    (pleased : ∀ x t, desire x t → beauty x t → a.impression (x,t) .delight)
    (love : T → X → X → Prop)
    (objectOf : ∀ x t, a.occasions (x,t) .love → ∃ y, love t x y)
    (link : ∀ t x y, x ≠ y → ¬love t x y) :
    ∃ x t, desire x t ∧ kindness x t ∧ beauty x t ∧
      love t x x ∧ ∀ y, love t x y → y = x := by
  obtain ⟨x,t,d,k,b⟩ := desireFirst desire kindness beauty goodWill appears someCase
  have l := (kinAndAffection a (x,t) (fit x t d) (his x t b)).1 (pleased x t d b)
  exact ⟨x,t,d,k,b,sameBeloved (love t) (link t) x (objectOf x t l)⟩

theorem dogAndHuman (a : Association X) (x y : X)
    (fit : a.suitable x) (fit' : a.suitable y)
    (feeds : a.related x .companion) (abuses : a.related y .companion)
    {benefit injury : Prop} (care : benefit) (harm : injury)
    (pleasant : benefit → a.impression x .delight)
    (painful : injury → a.impression y .unease) :
    a.occasions x .love ∧ a.occasions y .hatred :=
  ⟨(kinAndAffection a x fit feeds).1 (pleasant care),
    (kinAndAffection a y fit' abuses).2 (painful harm)⟩

theorem acrossSpecies (a : Association X) (x : X)
    (fit : a.suitable x) (feeds : a.related x .companion)
    {benefit : Prop} (care : benefit) (pleasant : benefit → a.impression x .delight)
    (sameKind : X → Prop) (different : ¬sameKind x) :
    ¬∀ z, a.occasions z .love → sameKind z :=
  fun h => different (h x ((kinAndAffection a x fit feeds).1 (pleasant care)))

theorem amongTheDogs (passes knows : X → Prop)
    (exampleOf : ∃ x, passes x ∧ ¬knows x) :
    ¬∀ x, passes x → knows x := by
  obtain ⟨x,h,n⟩ := exampleOf
  exact fun k => n (k x h)

theorem animalEnvy (relation compare envy : X → Prop)
    (requires : ∀ x, envy x → compare x)
    (tie : ∀ x, compare x → relation x)
    (observed : ∃ x, envy x) :
    ∃ x, envy x ∧ relation x := by
  obtain ⟨x,e⟩ := observed
  exact ⟨x,e,(envyAtADistance relation compare envy requires tie).1 x e⟩

theorem animalMalice (misery estimate brighter pleasure purpose wrong malice : X → Prop)
    (compareSelf : ∀ x, misery x → estimate x → brighter x)
    (satisfaction : ∀ x, brighter x → pleasure x)
    (kind : ∀ x, malice x → purpose x ∧ ¬ wrong x)
    (observed : ∃ x, malice x) :
    ∃ x, malice x ∧ purpose x ∧ ¬ wrong x ∧ (misery x → estimate x → pleasure x) := by
  obtain ⟨x,m⟩ := observed
  obtain ⟨p,n⟩ := kind x m
  exact ⟨x,m,p,n,pleasureInComparison misery estimate brighter pleasure compareSelf satisfaction x⟩

-- T 3.2.2.24. The actions here are contemplated in the general survey.
theorem remoteInjustice (remote harmful uneasy vicious : X → Prop)
    (injury : ∀ x, remote x → harmful x)
    (sympathy : ∀ x, harmful x → uneasy x)
    (survey : ∀ x, uneasy x → vicious x) :
    ∀ x, remote x → uneasy x ∧ vicious x := by
  intro x h
  have felt := sympathy x (injury x h)
  exact ⟨felt,survey x felt⟩

theorem sympathyAndCensure (c : Communication X) (remote vicious : X → Prop)
    (harm : ∀ x, remote x → c.misery x)
    (survey : ∀ x, c.feels x → vicious x) :
    ∀ x, remote x → c.feels x ∧ vicious x :=
  remoteInjustice remote c.misery c.feels vicious harm (sufferingBySympathy c) survey

-- The uneasiness here is precisely on account of the harm to others.
theorem publicConcern (remote harmful uneasy vicious : X → Prop)
    (injury : ∀ x, remote x → harmful x)
    (sympathy : ∀ x, harmful x → uneasy x)
    (survey : ∀ x, uneasy x → vicious x)
    (indifferent : Prop) (unmoved : indifferent → ∀ x, harmful x → ¬vicious x)
    (instanceOf : ∃ x, remote x) : ¬indifferent := by
  obtain ⟨x,h⟩ := instanceOf
  have blamed := (remoteInjustice remote harmful uneasy vicious injury sympathy survey x h).2
  exact fun i => unmoved i x (injury x h) blamed

theorem judgingOurOwn (c : Communication X)
    (remote vicious own unjust : X → Prop)
    (harm : ∀ x, remote x → c.misery x) (survey : ∀ x, c.feels x → vicious x)
    (extension : (∀ x, remote x → vicious x) → ∀ y, own y → unjust y → vicious y) :
    ∀ y, own y → unjust y → vicious y :=
  extension (fun x h => (sympathyAndCensure c remote vicious harm survey x h).2)

theorem theirSentimentOfUs (response vivid participate : X → Prop)
    (acquire : ∀ x, response x → vivid x)
    (transfer : ∀ x, vivid x → participate x) :
    ∀ x, response x → participate x :=
  fun x h => transfer x (acquire x h)

theorem praiseOfMyConduct (a : Association X) (r : Passage a)
    (response vivid participate : X → Prop)
    (acquire : ∀ x, response x → vivid x) (transfer : ∀ x, vivid x → participate x)
    (y : X) (approval : response y) (fit : a.suitable y)
    (own : a.related y .self) (pleasure : participate y → a.impression y .delight)
    (returning : r.turns y .self .companion) :
    participate y ∧ a.occasions y .pride ∧ r.passes y .pride .love := by
  have h := theirSentimentOfUs response vivid participate acquire transfer y approval
  have p := (prideAndItsCause a y fit).mpr ⟨own,pleasure h⟩
  obtain ⟨q,given,pair⟩ := r.assisted y _ _ p returning
  exact ⟨h,p,(circuitOfPassions q).2.1.mp pair ▸ given⟩

theorem blameOfMyConduct (a : Association X) (r : Passage a)
    (response vivid participate : X → Prop)
    (acquire : ∀ x, response x → vivid x) (transfer : ∀ x, vivid x → participate x)
    (y : X) (blame : response y) (fit : a.suitable y)
    (own : a.related y .self) (pain : participate y → a.impression y .unease)
    (returning : r.turns y .self .companion) :
    participate y ∧ a.occasions y .humility ∧ r.passes y .humility .hatred := by
  have h := theirSentimentOfUs response vivid participate acquire transfer y blame
  obtain ⟨p,t,both⟩ := a.transfer y .self .unease fit own (pain h)
  have u : a.occasions y .humility := (circuitOfPassions p).2.2.2.mp both ▸ t
  obtain ⟨q,given,pair⟩ := r.assisted y _ _ u returning
  exact ⟨h,u,(circuitOfPassions q).2.2.1.mp pair ▸ given⟩

theorem wordsOfPraise {natural intelligible : Prop}
    (empty : ¬natural → ¬intelligible) (heard : intelligible) :
    natural :=
  Classical.byContradiction fun n => empty n heard

theorem earlyInstruction {useful stronger teach canRoot : Prop}
    (induce : useful → stronger → teach) (roots : teach → canRoot)
    (benefit : useful) (strength : stronger) :
    teach ∧ canRoot := by
  have h := induce benefit strength
  exact ⟨h,roots h⟩

-- T 3.2.2.9 and 26. The rule of abstaining from others' possessions
-- supplies a particular instance of the content of parental instruction.
theorem aRuleOfProbity (r : Convention X T) (interest : r.common)
    {Rule : Type} (preserves lesson : Rule → Prop) (abstention : Rule)
    (maintains : r.common → (∀ x, r.abstains x) → preserves abstention)
    {useful stronger canRoot : Prop}
    (induce : useful → stronger → ∀ k, preserves k → lesson k)
    (roots : (∀ k, preserves k → lesson k) → canRoot)
    (benefit : useful) (strength : stronger) :
    lesson abstention ∧ canRoot := by
  have rule := maintains interest (mutualRestraint r interest)
  obtain ⟨teach,may⟩ := earlyInstruction induce roots benefit strength
  exact ⟨teach abstention rule,may⟩

theorem whatInstructionFinds {natural intelligible beautiful publicUse affection : Prop}
    (empty : ¬natural → ¬intelligible) (heard : intelligible)
    (social : natural → beautiful)
    (appeal : beautiful → publicUse → affection) (chief : publicUse) :
    affection :=
  appeal (social (wordsOfPraise empty heard)) chief

theorem receivingInstruction {useful stronger teach canRoot accepted : Prop}
    (induce : useful → stronger → teach) (roots : teach → canRoot)
    (benefit : useful) (strength : stronger)
    {natural intelligible beautiful publicUse affection : Prop}
    (uptake : accepted) (understood : teach → accepted → intelligible)
    (empty : ¬natural → ¬intelligible) (social : natural → beautiful)
    (appeal : beautiful → publicUse → affection) (chief : publicUse) :
    intelligible ∧ canRoot ∧ affection := by
  obtain ⟨t,g⟩ := earlyInstruction induce roots benefit strength
  have l := understood t uptake
  exact ⟨l,g,whatInstructionFinds empty l social appeal chief⟩

theorem interestInOthers {natural intelligible beautiful publicUse affection : Prop}
    (empty : ¬natural → ¬intelligible) (heard : intelligible)
    (social : natural → beautiful)
    (appeal : beautiful → publicUse → affection) (chief : publicUse)
    (remote harmful uneasy vicious : X → Prop)
    (injury : ∀ x, remote x → harmful x)
    (sympathy : ∀ x, harmful x → uneasy x)
    (survey : ∀ x, uneasy x → vicious x)
    (indifferent : Prop) (unmoved : indifferent → ∀ x, harmful x → ¬vicious x)
    (instanceOf : ∃ x, remote x) {selfAlone regard : Prop}
    (possibilities : affection → selfAlone ∨ regard) (unaffected : selfAlone → indifferent) : regard :=
  (possibilities (whatInstructionFinds empty heard social appeal chief)).resolve_left
    (fun h => publicConcern remote harmful uneasy vicious injury sympathy survey indifferent unmoved
      instanceOf (unaffected h))

theorem lawForMyself {settled depends cares peace bound : Prop}
    (rule : settled → depends → cares ∨ peace → bound)
    (publicView : settled) (property : depends) :
    (cares → bound) ∧ (peace → bound) :=
  ⟨fun h => rule publicView property (.inl h),fun h => rule publicView property (.inr h)⟩

theorem myConductUnderTheRule (c : Communication X)
    (remote vicious own unjust forbidden : X → Prop)
    (harm : ∀ x, remote x → c.misery x) (survey : ∀ x, c.feels x → vicious x)
    (extension : (∀ x, remote x → vicious x) → ∀ y, own y → unjust y → vicious y)
    {settled depends cares peace bound : Prop}
    (rule : settled → depends → cares ∨ peace → bound)
    (publicView : settled) (property : depends) (regard : cares)
    (scope : ∀ x, bound → own x → unjust x → forbidden x) :
    ∀ x, own x → unjust x → vicious x ∧ forbidden x := by
  have b := (lawForMyself rule publicView property).1 regard
  intro x mine h
  exact ⟨judgingOurOwn c remote vicious own unjust harm survey extension x mine h,scope x b mine h⟩

theorem atTheSettlement {B : Type} (r : Convention X T) (interest : r.common)
    (holds owns : X → B → Prop)
    (divide : ∀ x b, r.property → r.stable x → holds x b → owns x b) :
    ∀ x b, holds x b → owns x b := by
  obtain ⟨s,_,p⟩ := stablePossession r interest
  exact fun x b => divide x b p (s x)

theorem restitution {B : Type} (holds owns : X → B → Prop)
    (returnable : ∃ x b, holds x b ∧ ¬owns x b) :
    ¬∀ x b, holds x b → owns x b := by
  obtain ⟨x,b,h,n⟩ := returnable
  exact fun all => n (all x b h)

def FirstPossession {B Time : Type} [LT Time] (holds : X → B → Time → Prop) (x : X) (b : B) (t : Time) :=
  holds x b t ∧ ∀ s, s < t → ∀ y, ¬holds y b s

theorem mistakenPossession {B : Type} (owns title : X → B → Prop)
    (x : X) (b : B) (defect : ¬title x b) (requires : owns x b → title x b) :
    ¬owns x b ∧ ∀ (holds : X → B → Prop), holds x b → ¬∀ y z, holds y z → owns y z := by
  have lack := fun h => defect (requires h)
  exact ⟨lack,fun holds has => restitution holds owns ⟨x,b,has,lack⟩⟩

theorem afterTheFirstSettlement {B : Type}
    (r : Convention X T) (interest : r.common)
    (holds owns title : X → B → Prop) (x : X) (b : B)
    (has : holds x b) (defect : ¬title x b) (requires : owns x b → title x b) :
    ¬∀ y z, r.property → r.stable y → holds y z → owns y z :=
  fun divide => (mistakenPossession owns title x b defect requires).2 holds has
    (atTheSettlement r interest holds owns divide)

theorem occupation {B Time : Type} [LT Time] (r : Convention X T) (interest : r.common)
    (holds : X → B → Time → Prop) (owns : X → B → Prop)
    (x : X) (b : B) (t : Time) {trapped priorFree intends : Prop}
    (snare : trapped) (secure : trapped → holds x b t)
    (earlier : ∀ s, s < t → ∀ y, ¬holds y b s)
    (clear : priorFree) (purpose : intends)
    (title : r.property → r.stable x → FirstPossession holds x b t →
      priorFree → intends → owns x b) : owns x b := by
  obtain ⟨safe,_,concept⟩ := stablePossession r interest
  exact title concept (safe x) ⟨secure snare,earlier⟩ clear purpose

theorem respectForTheFirstPossessor {B Time : Type} [LT Time] (r : Convention X T) (interest : r.common)
    (holds : X → B → Time → Prop) (owns : X → B → Prop)
    (x : X) (b : B) (t : Time) {trapped priorFree intends : Prop}
    (snare : trapped) (secure : trapped → holds x b t)
    (earlier : ∀ s, s < t → ∀ y, ¬holds y b s)
    (clear : priorFree) (purpose : intends)
    (title : r.property → r.stable x → FirstPossession holds x b t →
      priorFree → intends → owns x b)
    (exclusive refrain restore : X → B → Prop)
    (use : ∀ z a, owns z a → exclusive z a)
    (duty : r.justice → FirstPossession holds x b t → priorFree → intends →
      refrain x b ∧ restore x b) :
    exclusive x b ∧ refrain x b ∧ restore x b := by
  have owner := occupation r interest holds owns x b t snare secure earlier
    clear purpose title
  exact ⟨use x b owner,duty (stablePossession r interest).2.1 ⟨secure snare,earlier⟩ clear purpose⟩

theorem extentOfTheIsland {B : Type} (land owns : X → B → Prop)
    (bounded : B → Prop) (fits : X → B → Prop) (x : X) (s : B)
    (arrives : land x s) (edge : bounded s) (size : fits x s)
    (small : land x s ∧ bounded s ∧ fits x s → owns x s) :
    owns x s ∧
      (∀ (g : B) (full : X → B → Prop), land x g →
        (land x g ∧ owns x g → full x g) → ¬full x g → ¬owns x g) ∧
      (∀ (g : B) (c : X), land c g → (land c g → owns c g) → owns c g) :=
  ⟨small ⟨arrives,edge,size⟩,
    fun _ _ other limit n h => n (limit ⟨other,h⟩),
    fun _ _ many whole => whole many⟩

theorem longPossession {B : Type} (r : Convention X T) (interest : r.common)
    (holds gained : X → B → Prop) (x : X) (b : B) {obscure long uninterrupted : Prop}
    (uncertain : obscure) (present : holds x b) (duration : long) (continuity : uninterrupted)
    (title : r.property → r.stable x → obscure → holds x b →
      long → uninterrupted → gained x b) : gained x b := by
  obtain ⟨safe,_,concept⟩ := stablePossession r interest
  exact title concept (safe x) uncertain present duration continuity

theorem prescription (long byTime real : X → Prop) (p : X)
    (lasting : ∀ a, long a → byTime a) (none : ∀ a, byTime a → ¬real a)
    (title : long p) : ¬real p :=
  none p (lasting p title)

theorem wherePrescriptionTakesEffect {B : Type} (r : Convention X T) (interest : r.common)
    (holds gained : X → B → Prop) (x : X) (b : B) {obscure long uninterrupted : Prop}
    (uncertain : obscure) (present : holds x b) (duration : long) (continuity : uninterrupted)
    (title : r.property → r.stable x → obscure → holds x b →
      long → uninterrupted → gained x b)
    (byTime real : X → B → Prop)
    (lasting : ∀ a, gained x a → byTime x a)
    (none : ∀ a, byTime x a → ¬real x a) : ¬real x b :=
  prescription (gained x) (byTime x) (real x) b lasting none
    (longPossession r interest holds gained x b uncertain present duration continuity title)

theorem termsOfPrescription (u v : Nat) (sooner : u < v) :
    ∃ t, u ≤ t ∧ ¬v ≤ t :=
  ⟨u,Nat.le_refl _,Nat.not_le.mpr sooner⟩

theorem fruitOfTheGarden {B : Type} (owns : X → B → Prop)
    (x : X) (g f : B) (close smaller : B → B → Prop) (possesses : X → B → Prop)
    (garden : owns x g) (connected : close f g) (lesser : smaller f g)
    (absent : ¬possesses x f)
    (accession : ∀ b a, owns x a → close b a → smaller b a → owns x b) :
    owns x f ∧ ¬∀ b, owns x b → possesses x b := by
  have fruit := accession f g garden connected lesser
  exact ⟨fruit,fun all => absent (all f fruit)⟩

theorem prideInTheFruit {B : Type} (owns : X → B → Prop)
    (x : X) (g f : B) (close smaller : B → B → Prop) (possesses : X → B → Prop)
    (garden : owns x g) (connected : close f g) (lesser : smaller f g)
    (absent : ¬possesses x f)
    (accession : ∀ b a, owns x a → close b a → smaller b a → owns x b)
    (a : Association B) (toSelf : owns x f → a.related f .self)
    (pleasure : a.impression f .delight) (fit : a.suitable f) :
    a.occasions f .pride ∧ ¬possesses x f := by
  have his := (fruitOfTheGarden owns x g f close smaller possesses garden connected
    lesser absent accession).1
  exact ⟨(prideAndItsCause a f fit).mpr ⟨toSelf his,pleasure⟩,absent⟩

theorem priorClaimToTheFruit {B : Type} (owns : X → B → Prop)
    (x : X) (g f : B) (close smaller : B → B → Prop) (possesses : X → B → Prop)
    (garden : owns x g) (connected : close f g) (lesser : smaller f g)
    (absent : ¬possesses x f)
    (accession : ∀ b a, owns x a → close b a → smaller b a → owns x b)
    (claim clear : X → B → Prop) (right : owns x f → claim x f)
    (none : ∀ y, clear y f → ∀ z, z ≠ y → ¬claim z f) :
    ¬possesses x f ∧ ∀ y, y ≠ x → ¬clear y f := by
  have his := (fruitOfTheGarden owns x g f close smaller possesses garden connected
    lesser absent accession).1
  exact ⟨absent,fun y ne free => none y free x (Ne.symm ne) (right his)⟩

theorem soilByTheRiver (acquired united rooted : T → Prop)
    (needs : ∀ t, acquired t → united t ∧ rooted t) :
    ∀ t, ¬united t ∨ ¬rooted t → ¬acquired t :=
  fun t h a => h.elim (fun n => n (needs t a).1) (fun n => n (needs t a).2)

theorem propertyOfAParent {B : Type} (formerly : X → B → Prop) (kin : X → X → Prop)
    (connected inherited : X → B → Prop) (x y : X) (b : B)
    (old : formerly x b) (child : kin y x)
    (relation : ∀ z, formerly x z → kin y x → connected y z)
    (succeeds : ∀ z, connected y z → inherited y z) :
    inherited y b :=
  succeeds b (relation b old child)

-- EPM App. III.3,6. The scope of the judgment of utility is the scheme.
theorem inheritance {B : Type} (formerly : X → B → Prop) (kin : X → X → Prop)
    (connected inherited harms : X → B → Prop) (x y : X) (b : B)
    (old : formerly x b) (child : kin y x)
    (relation : ∀ z, formerly x z → kin y x → connected y z)
    (succeeds : ∀ z, connected y z → inherited y z)
    (advantageous : Prop) (whole : advantageous) (mischief : harms y b) :
    advantageous ∧ ¬∀ u z, inherited u z → ¬harms u z := by
  have title := propertyOfAParent formerly kin connected inherited x y b old child relation succeeds
  exact ⟨whole,fun safe => safe y b title mischief⟩

theorem generalRules {B : Type} (formerly : X → B → Prop) (kin : X → X → Prop)
    (connected inherited harms : X → B → Prop) (x y : X) (b : B)
    (old : formerly x b) (child : kin y x)
    (relation : ∀ z, formerly x z → kin y x → connected y z)
    (succeeds : ∀ z, connected y z → inherited y z)
    (advantageous : Prop) (whole : advantageous) (mischief : harms y b)
    (embraces expects considers : Prop)
    (systematic : (¬∀ u z, inherited u z → ¬harms u z) → embraces → considers ∧ expects)
    (adopted : embraces) : advantageous ∧ considers ∧ expects := by
  obtain ⟨benefit,risk⟩ := inheritance formerly kin connected inherited harms x y b old
    child relation succeeds advantageous whole mischief
  exact ⟨benefit,systematic risk adopted⟩

theorem thePlanInRestitution {B Act : Type}
    (holds owns title : X → B → Prop) (x : X) (b : B)
    (has : holds x b) (defect : ¬title x b) (requires : owns x b → title x b)
    (just hurts : Act → Prop) (e : Act)
    (restores : holds x b → ¬owns x b → just e) (loss : hurts e)
    {embraces considers expects : Prop}
    (systematic : (¬∀ a, just a → ¬hurts a) → embraces → considers ∧ expects)
    (adopted : embraces) :
    just e ∧ considers ∧ expects := by
  have wrong := (mistakenPossession owns title x b defect requires).1
  have right := restores has wrong
  exact ⟨right,systematic (fun every => every e right loss) adopted⟩

theorem rowing (coordinated convention promise : X → Prop) (boat : X)
    (common : ∀ x, coordinated x → convention x)
    (together : coordinated boat) (unpledged : ¬promise boat) :
    (∃ x, convention x ∧ ¬promise x) ∧ ¬∀ x, convention x → promise x :=
  ⟨⟨boat,common boat together,unpledged⟩,fun rule => unpledged (rule boat (common boat together))⟩

theorem consentOfTheOwner {B : Type} (r : Convention X T) (interest : r.common)
    (owns : X → B → Prop) (transfer : B → X → Prop)
    (consent expressed : X → B → X → Prop)
    (exceptional : ∀ x b y, r.stable x → owns x b → transfer b y → consent x b y)
    (signs : ∀ x b y, owns x b → transfer b y → consent x b y → expressed x b y) :
    ∀ x b y, owns x b → transfer b y → consent x b y ∧ expressed x b y := by
  have stable := (stablePossession r interest).1
  intro x b y old pass
  have yes := exceptional x b y (stable x) old pass
  exact ⟨yes,signs x b y old pass yes⟩

theorem consentAfterPrescription {B : Type} (r : Convention X T) (interest : r.common)
    (holds gained : X → B → Prop) (x : X) (b : B) {obscure long uninterrupted : Prop}
    (uncertain : obscure) (present : holds x b) (duration : long) (continuity : uninterrupted)
    (title : r.property → r.stable x → obscure → holds x b →
      long → uninterrupted → gained x b)
    (owns : X → B → Prop) (owner : gained x b → owns x b)
    (transfer : B → X → Prop) (consent expressed : X → B → X → Prop)
    (exceptional : ∀ x b y, r.stable x → owns x b → transfer b y → consent x b y)
    (signs : ∀ x b y, owns x b → transfer b y → consent x b y → expressed x b y) :
    ∀ y, transfer b y → consent x b y ∧ expressed x b y := by
  have acquired := longPossession r interest holds gained x b uncertain present duration
    continuity title
  exact fun y => consentOfTheOwner r interest owns transfer consent expressed
    exceptional signs x b y (owner acquired)

theorem atTheFirstAllocation {B : Type} (r : Convention X T) (interest : r.common)
    (land owns : X → B → Prop)
    (bounded : B → Prop) (fits : X → B → Prop) (x : X) (s : B)
    (arrives : land x s) (edge : bounded s) (size : fits x s)
    (small : land x s ∧ bounded s ∧ fits x s → owns x s)
    (transfer : B → X → Prop) (consent expressed : X → B → X → Prop)
    (exceptional : ∀ z a y, r.stable z → owns z a → transfer a y → consent z a y)
    (signs : ∀ z a y, owns z a → transfer a y → consent z a y → expressed z a y) :
    ∀ y, transfer s y → consent x s y ∧ expressed x s y := by
  have title := (extentOfTheIsland land owns bounded fits x s arrives edge size small).1
  exact fun y => consentOfTheOwner r interest owns transfer consent expressed
    exceptional signs x s y title

theorem mistakeAndAlienation {B : Type} (r : Convention X T) (interest : r.common)
    (owns title : X → B → Prop) (x : X) (b : B)
    (defect : ¬title x b) (requires : owns x b → title x b)
    (transfer : B → X → Prop) (consent expressed : X → B → X → Prop)
    (exceptional : ∀ z a y, r.stable z → owns z a → transfer a y → consent z a y)
    (signs : ∀ z a y, owns z a → transfer a y → consent z a y → expressed z a y)
    (prior : ∀ y, transfer b y → ∃ z, owns z b) :
    ∀ y, transfer b y → ∃ z, z ≠ x ∧ owns z b ∧ consent z b y ∧ expressed z b y := by
  have lack := (mistakenPossession owns title x b defect requires).1
  intro y grant
  obtain ⟨z,his⟩ := prior y grant
  have different : z ≠ x := fun same => lack (same ▸ his)
  exact ⟨z,different,his,consentOfTheOwner r interest owns transfer consent expressed
    exceptional signs z b y his grant⟩

-- T 3.2.4.2. An act may deliver the thing itself or stand for that
-- delivery under the practice in view. The observer is held fixed.
structure Handover (X B Act : Type) where
  given : Act → X → Prop
  moves : Act → B → Prop
  represents : Act → B → Prop
  present : Act → Prop
  reads : Act → B → Prop
  pictured : Act → B → X → Prop
  likeness : B → X → Prop
  vivid : Act → B → X → Prop
  fancies : Act → B → X → Prop
  direct : ∀ a b y, given a y → present a → moves a b → pictured a b y
  symbol : ∀ a b y, given a y → present a → represents a b → reads a b → pictured a b y
  enlivens : ∀ a b y, present a → pictured a b y → likeness b y → vivid a b y
  illusion : ∀ a b y, present a → pictured a b y → likeness b y → vivid a b y → fancies a b y

def PresentedAs {B Act : Type} (d : Handover X B Act) (a : Act) (b : B) (y : X) :=
  d.given a y ∧ (d.moves a b ∨ d.represents a b)

-- The likeness concerns the two supposed transitions, of possession
-- and of property. There is no premise that keys resemble corn.
def EffectOnFancy {B Act : Type} (d : Handover X B Act) (a : Act) (b : B) (y : X) :=
  d.present a → d.pictured a b y ∧ (d.likeness b y → d.vivid a b y ∧ d.fancies a b y)

theorem sensibleDelivery {B Act : Type} (d : Handover X B Act) (a : Act) (b : B) (y : X)
    (shown : PresentedAs d a b y) (route : d.moves a b ∨ d.reads a b) :
    EffectOnFancy d a b y := by
  intro p
  have direct := d.direct a b y shown.1 p
  have image := shown.2.elim direct fun z =>
    route.elim direct (d.symbol a b y shown.1 p z)
  refine ⟨image,fun similar => ?_⟩
  have vivid := d.enlivens a b y p image similar
  exact ⟨vivid,d.illusion a b y p image similar vivid⟩

theorem keysAndEarth {B Act : Type} (d : Handover X B Act)
    (keys earth : Act) (grain manor : B)
    (first : d.represents keys grain) (second : d.represents earth manor) :
    (∀ y, d.given keys y → d.reads keys grain → EffectOnFancy d keys grain y) ∧
    (∀ y, d.given earth y → d.reads earth manor → EffectOnFancy d earth manor y) :=
  ⟨fun y h u => sensibleDelivery d keys grain y ⟨h,Or.inr first⟩ (Or.inr u),
   fun y h u => sensibleDelivery d earth manor y ⟨h,Or.inr second⟩ (Or.inr u)⟩

-- T 3.2.4.1–2, M 3.38n13.1. Restrict V to voluntary transfers
-- governed by a practice requiring delivery in one of these forms.
theorem transferWithDelivery {B Act : Type} (r : Convention X T) (interest : r.common)
    (owns : X → B → Prop) (transfer : B → X → Prop)
    (consent expressed : X → B → X → Prop)
    (exceptional : ∀ x b y, r.stable x → owns x b → transfer b y → consent x b y)
    (signs : ∀ x b y, owns x b → transfer b y → consent x b y → expressed x b y)
    (d : Handover X B Act) (practicable : B → X → Prop)
    (form : ∀ b y, transfer b y → ∃ a, PresentedAs d a b y)
    (canMove : ∀ a b y, d.given a y → d.moves a b → practicable b y)
    (x : X) (b : B) (y : X) (owner : owns x b) (valid : transfer b y) :
    (consent x b y ∧ expressed x b y) ∧
    ∃ a, PresentedAs d a b y ∧ (¬practicable b y → d.represents a b) ∧
      (d.moves a b ∨ d.reads a b → EffectOnFancy d a b y) := by
  obtain ⟨a,h⟩ := form b y valid
  refine ⟨consentOfTheOwner r interest owns transfer consent expressed
    exceptional signs x b y owner valid,a,h,?_,sensibleDelivery d a b y h⟩
  exact fun no => h.2.resolve_left (fun m => no (canMove a b y h.1 m))

def TermsByLaw (u v : Nat) (statute : Prop) :=
  statute ∧ ∃ s, u ≤ s ∧ ¬v ≤ s

def AccessionByAssociation {I : Type} (acquired : I → Prop) (fancy alluvion : Prop) :=
  fancy ∧ alluvion ∧ ∃ t, ¬acquired t

theorem sentimentOfJustice {I : Type}
    (u v : Nat) (sooner : u < v) {statute : Prop} (legislated : statute)
    (acquired united rooted : I → Prop)
    (needs : ∀ t, acquired t → united t ∧ rooted t)
    (t₀ : I) (early : ¬united t₀ ∨ ¬rooted t₀)
    {fancy alluvion : Prop} (connection : fancy) (slow : alluvion)
    {reflection instinct innate : Prop}
    (sources : reflection ∨ instinct) (distinguish : instinct → innate)
    (incompatible : TermsByLaw u v statute →
      AccessionByAssociation acquired fancy alluvion → ¬innate) :
    reflection := by
  have law : TermsByLaw u v statute := ⟨legislated,termsOfPrescription u v sooner⟩
  have banks : AccessionByAssociation acquired fancy alluvion :=
    ⟨connection,slow,t₀,soilByTheRiver acquired united rooted needs t₀ early⟩
  exact sources.resolve_right (fun h => incompatible law banks (distinguish h))

theorem justiceInTheLesson {I : Type}
    (u v : Nat) (sooner : u < v) {statute : Prop} (legislated : statute)
    (acquired united rooted : I → Prop)
    (needs : ∀ t, acquired t → united t ∧ rooted t)
    (t₀ : I) (early : ¬united t₀ ∨ ¬rooted t₀)
    {fancy alluvion : Prop} (connection : fancy) (slow : alluvion)
    {reflection instinct innate : Prop}
    (sources : reflection ∨ instinct) (distinguish : instinct → innate)
    (incompatible : TermsByLaw u v statute →
      AccessionByAssociation acquired fancy alluvion → ¬innate)
    {useful stronger teach canRoot accepted : Prop}
    (induce : useful → stronger → teach) (roots : teach → canRoot)
    (benefit : useful) (strength : stronger)
    {natural intelligible beautiful chief affection : Prop}
    (weight : reflection → chief)
    (uptake : accepted) (understood : teach → accepted → intelligible)
    (empty : ¬natural → ¬intelligible) (social : natural → beautiful)
    (appeal : beautiful → chief → affection) :
    intelligible ∧ canRoot ∧ affection := by
  have publicUse := sentimentOfJustice u v sooner legislated acquired united rooted needs
    t₀ early connection slow sources distinguish incompatible
  exact receivingInstruction induce roots benefit strength uptake understood
    empty social appeal (weight publicUse)

-- Of the Standard of Taste §§15–16. The quality may be isolated
-- in an exemplar and almost lost among others in the work at hand.
structure Criticism (J X : Type) where
  marked : J → X → Prop
  present : X → Prop
  responds : J → X → Prop
  sense : J → Prop
  fine : J → Prop
  practiced : J → Prop
  compares : J → Prop
  impartial : J → Prop
  detects : ∀ j x, fine j → marked j x → present x → responds j x

def Qualified (c : Criticism J X) (j : J) :=
  c.sense j ∧ c.fine j ∧ c.practiced j ∧ c.compares j ∧ c.impartial j

theorem testOfDelicacy (c : Criticism J X) (j : J) (x : X)
    (model : c.marked j x) (occurs : c.present x) (missed : ¬c.responds j x) :
    ¬c.fine j ∧ ¬Qualified c j := by
  have fails := fun fine => missed (c.detects j x fine model occurs)
  exact ⟨fails,fun good => fails good.2.1⟩

theorem ownersTaste {B F : Type} (r : Convention X T) (interest : r.common)
    (a : Association B) (x : X) (house : B) (owns : X → B → Prop)
    (title : r.property → r.stable x → owns x house)
    (toSelf : owns x house → a.related house .self)
    (fit : a.suitable house) (c : Criticism X F) (feature : F)
    {secure : Prop} (shape : c.responds x feature → secure)
    (pleasant : secure → a.impression house .delight) :
    owns x house ∧ (c.present feature → c.marked x feature → Qualified c x →
      c.responds x feature ∧ a.occasions house .pride) := by
  obtain ⟨his,criterion⟩ := houseAndOwner r interest a x house owns title toSelf fit
  refine ⟨his,?_⟩
  intro detail model trained
  have notices : c.responds x feature := Classical.byContradiction fun no =>
    (testOfDelicacy c x feature model detail no).2 trained
  exact ⟨notices,criterion.mpr (pleasant (shape notices))⟩

def Joint (c : Criticism J X) (vote : J → Prop) :=
  (∃ j, Qualified c j) ∧ ∀ j, Qualified c j → vote j

theorem jointVerdict (c : Criticism J X) (x : X) (model : ∀ k, Qualified c k → c.marked k x)
    (occurs : c.present x) (judges : ∃ j, Qualified c j)
    (vote : J → Prop) (concur : ∀ j, Qualified c j → c.responds j x → vote j) :
    Joint c vote ∧ ∀ j, ¬vote j → ¬Qualified c j := by
  have all : ∀ j, Qualified c j → vote j := by
    intro j good
    exact concur j good (Classical.byContradiction fun missed =>
      (testOfDelicacy c j x (model j good) occurs missed).2 good)
  exact ⟨⟨judges,all⟩,fun j no good => no (all j good)⟩

theorem preferenceAndVerdict {B : Type} (c : Criticism J X) (x : X)
    (model : ∀ k, Qualified c k → c.marked k x) (occurs : c.present x)
    (vote : J → Prop) (concur : ∀ j, Qualified c j → c.responds j x → vote j)
    (choose : J → B) (p q : J) (one : Qualified c p) (two : Qualified c q)
    (different : choose p ≠ choose q) :
    Joint c vote ∧ ¬∀ i j, Qualified c i → Qualified c j →
      vote i → vote j → choose i = choose j := by
  have joint := (jointVerdict c x model occurs ⟨p,one⟩ vote concur).1
  exact ⟨joint,fun unique => different (unique p q one two (joint.2 _ one) (joint.2 _ two))⟩

-- ST 31–32. Admitting a custom and the degree to which it moves us.
theorem ancientManners (innocent admissible lessMoving : X → Prop) (x : X)
    (custom : innocent x) (distance : lessMoving x)
    (allow : ∀ y, innocent y → admissible y) :
    admissible x ∧ ¬∀ y, admissible y → ¬lessMoving y :=
  ⟨allow x custom,fun rule => rule x (allow x custom) distance⟩

inductive Play where | andria | clitia
inductive Audience where | french | english

theorem comedyAbroad (offstage : Play → Prop)
    (foreignTo enjoys sheds : Audience → Play → Prop)
    (reserve : ∀ x, offstage x) (difference : ∀ a x, offstage x → foreignTo a x)
    (custom : ∀ a x, foreignTo a x → ¬sheds a x)
    (relish : ∀ a x, foreignTo a x → enjoys a x → sheds a x) :
    ∀ a x, offstage x ∧ ¬enjoys a x :=
  fun a x => ⟨reserve x,fun h => custom a x (difference a x (reserve x)) (relish a x (difference a x (reserve x)) h)⟩

theorem allowanceAndTaste (offstage innocent admissible lessMoving : Play → Prop)
    (foreignTo enjoys sheds : Audience → Play → Prop)
    (reserve : ∀ x, offstage x) (difference : ∀ a x, offstage x → foreignTo a x)
    (custom : ∀ a x, foreignTo a x → ¬sheds a x)
    (relish : ∀ a x, foreignTo a x → enjoys a x → sheds a x)
    (reserveInnocent : ∀ x, offstage x → innocent x)
    (touchesLess : ∀ a x, ¬enjoys a x → lessMoving x)
    (allow : ∀ x, innocent x → admissible x) (a : Audience) (x : Play) :
    admissible x ∧ ¬enjoys a x ∧ ¬∀ p, admissible p → ¬lessMoving p := by
  obtain ⟨stage,neg⟩ := comedyAbroad offstage foreignTo enjoys sheds reserve difference custom relish a x
  obtain ⟨good,test⟩ :=
    ancientManners innocent admissible lessMoving x (reserveInnocent x stage)
      (touchesLess a x neg) allow
  exact ⟨good,neg,test⟩

-- ST 32. The predicates concern the very feature under consideration.
theorem unmarkedVice (vice censured blemish admissible : X → Prop)
    (disfigure : ∀ i, vice i → ¬censured i → blemish i)
    (admitted : ∀ i, admissible i → ¬blemish i)
    (x : X) (bad : vice x) (silence : ¬censured x) :
    blemish x ∧ ¬admissible x := by
  have fault := disfigure x bad silence
  exact ⟨fault,fun pardon => admitted x pardon fault⟩

theorem allowanceForManners (innocent lessMoving vice censured blemish admissible : X → Prop)
    (allow : ∀ i, innocent i → admissible i)
    (disfigure : ∀ i, vice i → ¬censured i → blemish i)
    (admitted : ∀ i, admissible i → ¬blemish i)
    (x y : X) (custom : innocent x) (distance : lessMoving x)
    (bad : vice y) (silence : ¬censured y) :
    (∃ i, lessMoving i ∧ ¬blemish i) ∧ blemish y ∧ ¬innocent y := by
  have fine := (ancientManners innocent admissible lessMoving x custom distance allow).1
  have fault := unmarkedVice vice censured blemish admissible disfigure admitted y bad silence
  exact ⟨⟨x,distance,admitted x fine⟩,fault.1,fun harmless => fault.2 (allow y harmless)⟩

theorem excuseForPoet (vice censured blemish admissible excuse : X → Prop)
    (disfigure : ∀ i, vice i → ¬censured i → blemish i)
    (admitted : ∀ i, admissible i → ¬blemish i)
    (x : X) (bad : vice x) (silence : ¬censured x) (age : excuse x) :
    blemish x ∧ ¬∀ i, excuse i → admissible i := by
  have h := unmarkedVice vice censured blemish admissible disfigure admitted x bad silence
  exact ⟨h.1,fun rule => h.2 (rule x age)⟩

theorem mereDoctrine (admissible blemish doctrine : X → Prop)
    (admitted : ∀ i, admissible i → ¬blemish i)
    (indulge : ∀ i, doctrine i → admissible i) :
    ∀ i, blemish i → ¬doctrine i :=
  fun i fault mere => admitted i (indulge i mere) fault

-- ST 34–35. When blameworthy zeal itself receives heroic praise.
theorem heroicZeal (vice censured blemish admissible doctrine hero : X → Prop)
    (disfigure : ∀ i, vice i → ¬censured i → blemish i)
    (admitted : ∀ i, admissible i → ¬blemish i)
    (indulge : ∀ i, doctrine i → admissible i)
    (praise : ∀ i, hero i → ¬censured i)
    (x : X) (bigotry : vice x) (honored : hero x) :
    blemish x ∧ ¬doctrine x := by
  have h := unmarkedVice vice censured blemish admissible disfigure admitted x bigotry
    (praise x honored)
  exact ⟨h.1,mereDoctrine admissible blemish doctrine admitted indulge x h.1⟩

-- ST 36. Intrusion is an additional ground for censure.
theorem ceremony (admissible blemish doctrine intrusive : X → Prop)
    (admitted : ∀ i, admissible i → ¬blemish i)
    (indulge : ∀ i, doctrine i → admissible i)
    (intrusion : ∀ i, intrusive i → blemish i)
    (x : X) (custom : intrusive x) :
    blemish x ∧ ¬doctrine x :=
  ⟨intrusion x custom,mereDoctrine admissible blemish doctrine admitted indulge x (intrusion x custom)⟩

end Synthesis.Hume
