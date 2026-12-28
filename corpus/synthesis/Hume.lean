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

-- T 3.2.2.24. The actions here are contemplated in the general survey.
theorem remoteInjustice (remote harmful uneasy vicious : X → Prop)
    (injury : ∀ x, remote x → harmful x)
    (sympathy : ∀ x, harmful x → uneasy x)
    (survey : ∀ x, uneasy x → vicious x) :
    ∀ x, remote x → uneasy x ∧ vicious x := by
  intro x h
  have felt := sympathy x (injury x h)
  exact ⟨felt,survey x felt⟩

-- The uneasiness here is precisely on account of the harm to others.
theorem publicConcern (remote harmful uneasy vicious : X → Prop)
    (injury : ∀ x, remote x → harmful x)
    (sympathy : ∀ x, harmful x → uneasy x)
    (survey : ∀ x, uneasy x → vicious x)
    (indifferent : Prop) (unmoved : indifferent → ∀ x, harmful x → ¬uneasy x)
    (instanceOf : ∃ x, remote x) : ¬indifferent := by
  obtain ⟨x,h⟩ := instanceOf
  have felt := (remoteInjustice remote harmful uneasy vicious injury sympathy survey x h).1
  exact fun i => unmoved i x (injury x h) felt

-- EPM App. III.3,6. The scope of the judgment of utility is the scheme.
theorem inheritance (application harms : X → Prop) (advantageous : Prop)
    (whole : advantageous) (legacy : X) (exampleOf : application legacy)
    (mischief : harms legacy) :
    advantageous ∧ ¬∀ x, application x → ¬harms x :=
  ⟨whole,fun safe => safe legacy exampleOf mischief⟩

theorem generalRules (application harms : X → Prop) (advantageous : Prop)
    (whole : advantageous) (legacy : X) (exampleOf : application legacy)
    (mischief : harms legacy) (embraces expects considers : Prop)
    (systematic : (¬∀ x, application x → ¬harms x) → embraces → considers ∧ expects)
    (adopted : embraces) :
    advantageous ∧ considers ∧ expects := by
  obtain ⟨benefit,risk⟩ := inheritance application harms advantageous whole legacy exampleOf mischief
  exact ⟨benefit,systematic risk adopted⟩

theorem rowing (coordinated convention promise : X → Prop) (boat : X)
    (common : ∀ x, coordinated x → convention x)
    (together : coordinated boat) (unpledged : ¬promise boat) :
    (∃ x, convention x ∧ ¬promise x) ∧ ¬∀ x, convention x → promise x :=
  ⟨⟨boat,common boat together,unpledged⟩,fun rule => unpledged (rule boat (common boat together))⟩

end Synthesis.Hume
