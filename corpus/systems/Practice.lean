import PhilosophyLean.Assessment
import PhilosophyLean.Brandom
import PhilosophyLean.RelativityBooks

/- Interpretive experiments. These use the book modules' own predicates.
   Reference codes in the essays identify which choices belong to this model. -/
namespace SystemPractice

namespace Speech
open PhilosophyLean.Assessment PhilosophyLean.Assessment.Retraction

/-- The former hypothesis of retracting_disavows_commitment has no instance.
    A statement about one retracted assertion cannot quantify over all duties. -/
theorem oldRuleImpossible :
    ¬ (∀ a r : Prop, EffectsUndone a r) :=
  fun h => (h True True).1 trivial

/-- Each index names an act, even when two assertions have the same content.
    Answerability and authority here come solely from the indexed commitment. -/
structure Record (Act : Type) where
  stands : Act → Prop
  answers : Act → Prop
  authority : Act → Prop
  reliedBefore : Act → Prop
  answerFrom : ∀ i, answers i → stands i
  authorityFrom : ∀ i, authority i → stands i

variable {Act C : Type}

def withdraw (r : Record Act) (i : Act) : Record Act where
  stands j := r.stands j ∧ j ≠ i
  answers j := r.answers j ∧ j ≠ i
  authority j := r.authority j ∧ j ≠ i
  reliedBefore := r.reliedBefore
  answerFrom j h := ⟨r.answerFrom j h.1, h.2⟩
  authorityFrom j h := ⟨r.authorityFrom j h.1, h.2⟩

theorem oneAct (r : Record Act) (i : Act) :
    let s := withdraw r i
    EffectsUndone (s.answers i) (s.authority i) ∧
    s.reliedBefore = r.reliedBefore ∧
    ∀ j, j ≠ i → (s.stands j ↔ r.stands j) ∧ (s.answers j ↔ r.answers j) ∧
      (s.authority j ↔ r.authority j) := by
  let s := withdraw r i
  have gone : ¬ s.stands i := fun h => h.2 rfl
  refine ⟨retracting_disavows_commitment _ _ _ gone (s.answerFrom i) (s.authorityFrom i),
    rfl, fun j ne => ?_⟩
  exact ⟨⟨And.left, fun h => ⟨h,ne⟩⟩, ⟨And.left, fun h => ⟨h,ne⟩⟩,
    ⟨And.left, fun h => ⟨h,ne⟩⟩⟩

/-- For the same assertion, a later adverse assessment triggers the rule
    once. Its truth on the original pair of contexts remains unchanged. -/
theorem stillStanding (r : Record Act) (i : Act) (p : Claim C) (u a : C)
    (live : r.stands i) (thenTrue : p u u) (laterFalse : ¬ p u a) :
    ¬ Required p (r.stands i) u u ∧ Required p (r.stands i) u a ∧
    ¬ Required p ((withdraw r i).stands i) u a :=
  ⟨fun h => h.2 thenTrue, ⟨live, laterFalse⟩, fun h => h.1.2 rfl⟩

theorem twoLiveActs :
    ∃ (r : Record Nat) (p : Claim Nat),
      r.stands 0 ∧ p 0 0 ∧ ¬ p 0 1 ∧ (withdraw r 0).reliedBefore 0 ∧
      (withdraw r 0).answers 1 ∧ (withdraw r 0).authority 1 := by
  let r : Record Nat := ⟨fun _ => True, fun _ => True, fun _ => True,
    fun i => i = 0, fun _ => id, fun _ => id⟩
  exact ⟨r, fun _ a => a = 0, trivial, rfl, Nat.one_ne_zero,
    rfl, ⟨trivial, Nat.one_ne_zero⟩, ⟨trivial, Nat.one_ne_zero⟩⟩
end Speech

namespace Reporting
open PhilosophyLean.Brandom

/-- Pages 107–108. A daylight finding about the same tie, accepted on independent
    grounds, makes a general rule vindicating every initial green response untenable. -/
theorem correctingJohn {T L : Type} (callsGreen blue green : T → L → Prop) (tie : T) (lamp day : L)
    (first : callsGreen tie lamp) (checked : blue tie day)
    (unchanged : blue tie day → blue tie lamp) (exclusive : ∀ t l, blue t l → ¬green t l) :
    (∃ t, callsGreen t lamp ∧ blue t day ∧ ¬green t lamp) ∧
    ¬(∀ t, callsGreen t lamp → green t lamp) := by
  have h := Observation.blueTieInElectricLight T L callsGreen blue green tie lamp day first checked unchanged exclusive
  exact ⟨⟨tie,first,checked,h.2.1⟩,fun all => h.2.1 (all tie first)⟩

/-- The later utterance evinces the disposition without endorsing the initial
    color judgment or making a report about the disposition itself. -/
theorem looksAfterCorrection {U C : Type} (endorses reports evinces : U → C → Prop)
    (looks : U → Prop) (disposedTo : C → C) (green : C) (first later : U) (report : ∀ u p, reports u p → endorses u p)
    (sense : ∀ u, looks u → evinces u green ∧ ¬endorses u green ∧ ¬endorses u (disposedTo green))
    (initial : reports first green) (now : looks later) :
    first ≠ later ∧ evinces later green ∧ ¬reports later green ∧ ¬reports later (disposedTo green) := by
  have h := evincingWithoutReporting U C endorses reports evinces looks disposedTo green report sense later now
  exact ⟨fun e => h.2.1 (e ▸ initial),h⟩
end Reporting



namespace Perspective
variable {C Act : Type}

/-- Foundations, pp. 77–78. A report names a person and time. The criterion
    below asks when every predicate true there also holds at every location
    still possible for the hearer. A particular direction may need less. -/
theorem fromNamedFact (possible : C → Prop) (named : C) :
    (∀ p : C → Prop, p named → ∀ c, possible c → p c) ↔
      ∀ c, possible c → c = named := by
  constructor
  · intro transfer
    exact transfer (fun c => c = named) rfl
  · intro locate p fact c live
    exact (locate c live).symm ▸ fact

/-- Foundations, pp. 79–80. In the shelter example the author considers
    incorporating membership in the description of the act. Outside the
    group, doing anything satisfies such a conditional. A specific way of
    building would still exclude some courses of action. -/
theorem conditionalShelter (member : Prop) (build : Act → Prop)
    (outside : ¬ member) (omits : ∃ a, ¬ build a) :
    (∀ a, member → build a) ∧
    (∃ a, (member → build a) ∧ ¬ build a) ∧
    ¬ (∀ a, (member → build a) → build a) := by
  obtain ⟨a,ha⟩ := omits
  have automatic : ∀ a, member → build a :=
    fun _ h => False.elim (outside h)
  exact ⟨automatic,⟨a,automatic a,ha⟩,fun rule => ha (rule a (automatic a))⟩
end Perspective

namespace Inquiry
open PhilosophyLean.Weatherson

/-- Only the list of required questions changes. The risk table is fixed. -/
def requireOne {Q P : Type} (i : PhilosophyLean.Weatherson.Inquiry Q P) (q : Q) :=
  { i with required := fun x => i.required x ∨ x = q }

theorem extraQuestion {Q P : Type} (i : PhilosophyLean.Weatherson.Inquiry Q P)
    (p : P) (q : Q) :
    Immune (requireOne i q) p ↔ Immune i p ∧ ¬ i.risky q p := by
  constructor
  · intro h
    refine ⟨fun x live => ?_, h q (Or.inr (Or.inr rfl))⟩
    rcases live with active | due
    · exact h x (Or.inl active)
    · exact h x (Or.inr (Or.inl due))
  · rintro ⟨old, safe⟩ x (active | due | rfl)
    · exact old x (Or.inl active)
    · exact old x (Or.inr due)
    · exact safe

/-- The unanswered question matters even for someone who ignores it.
    The old live domain is nonempty. Immunity alone never grants knowledge. -/
theorem neglectedQuestion :
    ∃ i : PhilosophyLean.Weatherson.Inquiry Nat Unit, Live i 0 ∧ ¬ i.active 1 ∧
      Immune i () ∧ ¬ Immune (requireOne i 1) () := by
  let i : PhilosophyLean.Weatherson.Inquiry Nat Unit :=
    ⟨fun q => q = 0, fun _ => False, fun q _ => q = 1, fun _ _ => False⟩
  refine ⟨i, Or.inl rfl, Nat.one_ne_zero, ?_, fun h => ((extraQuestion i () 1).mp h).2 rfl⟩
  rintro q (rfl | h)
  · exact fun h => Nat.one_ne_zero (Eq.symm h)
  · exact False.elim h
end Inquiry
end SystemPractice

namespace SystemPractice.Inquiry
open PhilosophyLean.Weatherson
variable {Q W A G : Type}

/- Knowledge, pp. 66–69. An answer to a question has a result, the grounds
   that justify it and the grounds that actually led to it. The choice to
   model the latter two as sets discards order, weight and repeated use. -/
structure Report (A G : Type) where
  result : A
  justifies : G → Prop
  motivates : G → Prop

/-- The date example H/I, where p really was used in H. On the conditional
    side p is supplied by the question. This strong reading is local to
    that example. Agreement elsewhere does not require p to be relevant. -/
def SameWay (given : G) (direct conditional : Report A G) : Prop :=
  direct.result = conditional.result ∧
  (∀ g, g ≠ given → (direct.justifies g ↔ conditional.justifies g)) ∧
  (∀ g, g ≠ given → (direct.motivates g ↔ conditional.motivates g))

def UsesDate (date : G) (direct conditional : Report A G) : Prop :=
  direct.justifies date ∧ direct.motivates date ∧
    ¬ conditional.justifies date ∧ ¬ conditional.motivates date

def results (d : Dispositions Q W (Report A G)) : Dispositions Q W A :=
  ⟨d.columns, d.invokesDominance, d.interested, fun q => (d.plain q).result,
    fun p q => (d.supposing p q).result⟩

def SameAnswers (d : Dispositions Q W (Report A G)) (p : W → Prop) (given : G) : Prop :=
  ∀ q, d.interested q → SameWay given (d.plain q) (d.supposing p q)

theorem forgetReasons (d : Dispositions Q W (Report A G)) (p : W → Prop) (given : G) :
    SameAnswers d p given → RCQ (results d) p :=
  fun h q live => (h q live).1

/-- The answer and all justifications other than the supplied date agree.
    A different causal ground suffices to defeat the stronger claim. -/
theorem sameNumeral :
    ∃ (d : Dispositions Unit Unit (Report Nat Bool)) (p : Unit → Prop),
      d.interested () ∧ Given d p ∧ RCQ (results d) p ∧
      UsesDate false (d.plain ()) (d.supposing p ()) ∧
      (∀ g, g ≠ false → ((d.plain ()).justifies g ↔ (d.supposing p ()).justifies g)) ∧
      ¬ SameAnswers d p false := by
  let a : Report Nat Bool := ⟨6, fun _ => True, fun _ => True⟩
  let b : Report Nat Bool := ⟨6, fun g => g ≠ false, fun _ => False⟩
  let d : Dispositions Unit Unit (Report Nat Bool) :=
    ⟨fun _ _ => True, fun _ => True, fun _ => True, fun _ => a, fun _ _ => b⟩
  refine ⟨d, fun _ => True, trivial, ⟨(), trivial, ⟨(),trivial⟩, fun _ _ => trivial⟩,
    fun _ _ => rfl, ⟨trivial, trivial, fun h => h rfl, id⟩,
    fun _ ne => ⟨fun _ => ne, fun _ => trivial⟩, ?_⟩
  exact fun h => ((h () trivial).2.2 true (by decide)).mp trivial

/-- Requiring equality of the unedited reports would lose H/I itself. -/
theorem dateSupplied :
    ∃ (d : Dispositions Unit Unit (Report Nat Bool)) (p : Unit → Prop),
      d.interested () ∧ UsesDate false (d.plain ()) (d.supposing p ()) ∧
      SameAnswers d p false ∧ ¬ RCQ d p := by
  let a : Report Nat Bool := ⟨6, fun _ => True, fun _ => True⟩
  let b : Report Nat Bool := ⟨6, fun g => g ≠ false, fun g => g ≠ false⟩
  let d : Dispositions Unit Unit (Report Nat Bool) :=
    ⟨fun _ _ => True, fun _ => True, fun _ => True, fun _ => a, fun _ _ => b⟩
  refine ⟨d, fun _ => True, trivial, ⟨trivial, trivial, fun h => h rfl, fun h => h rfl⟩,
    fun _ _ => ⟨rfl, fun _ ne => ⟨fun _ => ne, fun _ => trivial⟩,
      fun _ ne => ⟨fun _ => ne, fun _ => trivial⟩⟩, ?_⟩
  intro eq
  have h : b.justifies false := Eq.mp (congrArg (fun t => t.justifies false) (eq () trivial)) trivial
  exact h rfl
end SystemPractice.Inquiry
