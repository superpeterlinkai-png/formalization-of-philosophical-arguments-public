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

end Synthesis.Hume
