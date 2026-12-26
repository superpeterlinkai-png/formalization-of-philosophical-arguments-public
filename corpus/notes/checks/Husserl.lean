namespace Recheck.HusserlStudy

/- Erfahrung und Urteil §59, pp. 285, 288. The model retains which
   object is made the subject of a comparative judgment. The measuring
   maps are freely varied mathematical assignments to the objects.
   They are not the book's account of experiencing a relation. -/
inductive Comparison (X : Type) where
  | larger (subject reference : X)
  | smaller (subject reference : X)

namespace Comparison
variable {X : Type}

def converse : Comparison X → Comparison X
  | .larger a b => .smaller b a
  | .smaller b a => .larger a b

def ordered : Comparison X → X × X
  | .larger a b => (a,b)
  | .smaller b a => (a,b)

def holds (m : X → Nat) (j : Comparison X) : Prop :=
  m j.ordered.2 < m j.ordered.1

theorem sameTerms (p q : Comparison X) :
    p.ordered = q.ordered ↔ q = p ∨ q = p.converse := by
  cases p <;> cases q <;>
    simp [ordered,converse,eq_comm,and_comm]

end Comparison

/-- In this two-form language, agreement for every assignment of sizes
    fixes which object is compared as larger and which as smaller.
    It does not determine which one was taken as the subject. -/
theorem directionOfComparison {X : Type} [DecidableEq X] (p q : Comparison X)
    (different : p.ordered.1 ≠ p.ordered.2) :
    (p ≠ p.converse) ∧
    ((∀ m : X → Nat, Comparison.holds m p ↔ Comparison.holds m q) ↔
       q = p ∨ q = p.converse) := by
  refine ⟨by cases p <;> simp [Comparison.converse], ?_⟩
  rw [← Comparison.sameTerms]
  constructor
  · intro h
    let high : X → Nat := fun x => if x = p.ordered.1 then 1 else 0
    let low : X → Nat := fun x => if x = p.ordered.2 then 0 else 1
    have a := (h high).mp (by simp [Comparison.holds,high,Ne.symm different])
    have b := (h low).mp (by simp [Comparison.holds,low,different])
    apply Prod.ext
    · by_cases e : q.ordered.1 = p.ordered.1
      · exact e.symm
      · simp [Comparison.holds,high,e] at a
        exact (Nat.not_lt_zero _ a).elim
    · by_cases e : q.ordered.2 = p.ordered.2
      · exact e.symm
      · simp [Comparison.holds,low,e] at b
        split at b <;> omega
  · intro e m
    simp only [Comparison.holds,e]

/-- If both comparisons are self-comparisons, both can be false
    under all assignments even when they concern different things. -/
theorem selfComparisons :
    ∃ p q : Comparison Bool,
      (∀ m : Bool → Nat, Comparison.holds m p ↔ Comparison.holds m q) ∧
      q ≠ p ∧ q ≠ p.converse := by
  refine ⟨.larger true true,.larger false false,?_⟩
  simp [Comparison.holds, Comparison.ordered, Comparison.converse]

end Recheck.HusserlStudy
