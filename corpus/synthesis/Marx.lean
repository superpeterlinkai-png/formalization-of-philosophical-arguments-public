import chapters.Marx

namespace Synthesis.Marx
open Roundtrip.Marx

/- The commodity serving as the equivalent is a commodity kind.
   A display records the direction of each expression, not its magnitude. -/
variable {G : Type}

theorem commonExpression {T : Table G} {e : G} (allForms : Expanded T e) :
    General (transposeTable T) e ∧
    (∀ x, Relative (transposeTable T) x ↔ x ≠ e) ∧
    (∀ x, Equivalent (transposeTable T) x ↔ x = e) := by
  have g := (reverse_total T e).mp allForms
  exact ⟨g, excluded g⟩

theorem settledEquivalent {H : Nat → Table G} {e : G}
    (practice : ∃ n, ∀ t, n ≤ t → Expanded (H t) e) :
    Fixed (fun t => transposeTable (H t)) e ∧
    ∀ f, Fixed (fun t => transposeTable (H t)) f → f = e := by
  obtain ⟨n, hn⟩ := practice
  have fixed : Fixed (fun t => transposeTable (H t)) e :=
    ⟨n, fun t ht => (commonExpression (hn t ht)).1⟩
  exact ⟨fixed, fun _ hf => fixed_unique hf fixed⟩

/- Closed transfers after production. The second account is the rest
   of the pair; there is no assumption of an individual sale at value here. -/
theorem excessSurvivesExchange {b x y : Nat} (d : Day)
    (move : Transfers (product d) b x y) :
    x + y = advance d + b + surplus d ∧
    (Increment (advance d+b) (x+y) ↔ d.n < hours d) := by
  have kept := redistribution move
  have split := product_split d
  have original := valorization d
  rw [increment_iff] at original ⊢
  omega

theorem unpaidTime (d : Day) :
    (Increment (advance d) (product d) ↔ wage d < d.r * hours d) ∧
    surplus d * d.n = wage d * d.s := by
  have h := (excessSurvivesExchange d (Transfers.start (product d) 0)).2
  rw [Nat.add_zero, Nat.add_zero] at h
  exact ⟨h.trans ⟨fun lt => Nat.mul_lt_mul_of_pos_left lt d.ratePos,
    Nat.lt_of_mul_lt_mul_left⟩, (time_ratio d).2⟩

theorem longerDay (a b : Day) (rate : a.r = b.r) (need : a.n = b.n)
    (longer : hours a < hours b) :
    wage a = wage b ∧ surplus a < surplus b ∧
    wage b * hours a < wage a * hours b ∧ Increment (advance b) (product b) := by
  obtain ⟨eq, less, more⟩ := time_wage a b rate need longer
  have lt : wage b < b.r * hours b := by
    unfold wage
    apply Nat.mul_lt_mul_of_pos_left _ b.ratePos
    unfold hours at *
    omega
  exact ⟨eq,more,less,(unpaidTime b).1.mpr lt⟩

theorem cheaperSubsistence (a b : Day) (rate : a.r = b.r) (same : hours a = hours b)
    (shorter : b.n < a.n) :
    wage b < wage a ∧ surplus a < surplus b ∧
    wage a + surplus a = wage b + surplus b ∧ Increment (advance b) (product b) := by
  have lower : wage b < wage a := by
    unfold wage
    rw [rate]
    exact Nat.mul_lt_mul_of_pos_left shorter b.ratePos
  have add : ∀ d : Day, wage d + surplus d = d.r * hours d :=
    fun d => (Nat.mul_add d.r d.n d.s).symm
  have eq := add a
  rw [rate, same, ← add b] at eq
  have lt : wage b < b.r * hours b := by rw [← add]; omega
  exact ⟨lower,by omega,eq,(unpaidTime b).1.mpr lt⟩

/- The entire day is realized at value. This is an account in values,
   not a statement that the necessary material elements are on hand. -/
theorem retainedLabour (d : Day) {spent next : Nat} (r : Reinvest d spent next) :
    next + spent = advance d + d.r * d.s ∧
    (Increment (advance d) next ↔ spent < d.r * d.s) ∧
    (Increment (advance d) next → wage d < d.r * hours d) := by
  have split := (division_of_surplus d spent next r).2
  refine ⟨r.trans (product_split d), split, ?_⟩
  intro grows
  apply (unpaidTime d).1.mp
  rw [increment_iff] at grows ⊢
  unfold Reinvest at r
  omega

theorem originalReplaced (d : Day) (k : Nat → Nat) (start : k 0 = advance d)
    (repeatDay : ∀ i, k i = advance d → Reinvest d (surplus d) (k (i+1)))
    (long : d.n < hours d) :
    (∀ i, k i = advance d) ∧ ∃ i, k i ≤ i * surplus d := by
  have steady : ∀ i, k i = advance d := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      exact Nat.add_right_cancel (retainedLabour d (repeatDay i ih)).1
  have pos : 1 ≤ surplus d := Nat.mul_pos d.ratePos (by unfold hours at long; omega)
  refine ⟨steady, advance d, ?_⟩
  rw [steady]
  simpa using Nat.mul_le_mul_left (advance d) pos

theorem enlargedVariablePart (d : Day) {spent next v : Nat}
    (r : Reinvest d spent next) (retained : spent < surplus d)
    (ratio : v * advance d = wage d * next) :
    wage d < v ∧ wage d < d.r * hours d := by
  have h := retainedLabour d r
  have grow := h.2.1.mpr retained
  exact ⟨unchanged_composition (time_ratio d).1 grow ratio, h.2.2 grow⟩

/- I.4.3 and I.21. A new seller may occupy the position in a later period. -/
theorem renewalOfSeparation {P : Type} (free independent : Nat → P → Prop)
    (seller : P → Prop) (sold : ∃ x, seller x)
    (disposes : ∀ x, seller x → free 0 x)
    (without : ∀ x, seller x → ¬ independent 0 x)
    (renew : ∀ t x, free t x → ¬ independent t x →
      ∃ y, free (t+1) y ∧ ¬ independent (t+1) y) :
    ∀ t, Available (free t) (independent t) := by
  obtain ⟨x, hx⟩ := sold
  exact reproduced_separation free independent ⟨x,disposes x hx,without x hx⟩ renew

theorem repeatedRelation {P : Type} (free independent : Nat → P → Prop)
    (seller : P → Prop) (sold : ∃ x, seller x)
    (disposes : ∀ x, seller x → free 0 x)
    (without : ∀ x, seller x → ¬ independent 0 x)
    (renew : ∀ t x, free t x → ¬ independent t x →
      ∃ y, free (t+1) y ∧ ¬ independent (t+1) y)
    (d : Day) (k : Nat → Nat) (start : k 0 = advance d)
    (repeatDay : ∀ i, k i = advance d → Reinvest d (surplus d) (k (i+1)))
    (long : d.n < hours d) :
    ∃ i, k i = k 0 ∧ k 0 ≤ i * surplus d ∧ Available (free i) (independent i) := by
  obtain ⟨steady, i, replaced⟩ := originalReplaced d k start repeatDay long
  have again := renewalOfSeparation free independent seller sold disposes without renew i
  have same := (steady i).trans start.symm
  exact ⟨i,same,same ▸ replaced,again⟩

end Synthesis.Marx
