/-!
Reading tests for four passages. Each statement gives a local reconstruction
or tests a stronger paraphrase. The finite examples make no claim that the
domains of the historical texts are finite.
-/
namespace SystemChapters

/- Ethics IVp1, p7, p8, p14. Keep the cognition k fixed. The argument
   for excluding truth alone appeals to what bare truth could remove.
   A separate condition on successful restraint records the force required
   of an opposed affect. The type of respects may contain other elements. -/
theorem respectsOfKnowledge {F R : Type}
    (affect : F → Prop) (positive : F → Prop)
    (removes restrains : R → F → F → Prop)
    (stronger opposed : F → F → Prop) (truth force : R)
    (affirmation : ∀ f, affect f → positive f)
    (intact : ∀ k f, positive f → ¬ removes truth k f)
    (loss : ∀ k f, restrains truth k f → removes truth k f)
    (check : ∀ k f, restrains force k f → affect k ∧ opposed k f ∧ stronger k f)
    (k f : F) (target : affect f) :
    ¬ restrains truth k f ∧
    (restrains force k f → truth ≠ force ∧ affect k ∧ opposed k f ∧ stronger k f) := by
  have h : ¬ restrains truth k f :=
    fun a => intact k f (affirmation f target) (loss k f a)
  refine ⟨h, fun b => ⟨?_, check k f b⟩⟩
  intro eq
  exact h (eq.symm ▸ b)

-- One cognition can be true, itself an affect, and effective in one respect.
-- This witness tests consistency. It gives no sufficiency rule for strength.
inductive Respect where
  | truth | force
  deriving DecidableEq

theorem oneCognition :
    ∃ (k f : Nat) (correct affect positive : Nat → Prop)
      (removes restrains : Respect → Nat → Nat → Prop) (opposed : Nat → Nat → Prop),
      (∀ x, affect x → positive x) ∧
      (∀ x y, positive y → ¬ removes .truth x y) ∧
      (∀ x y, restrains .truth x y → removes .truth x y) ∧
      (∀ x y, restrains .force x y → affect x ∧ opposed x y ∧ x > y) ∧
      correct k ∧ affect k ∧ affect f ∧
      ¬ restrains .truth k f ∧ restrains .force k f := by
  refine ⟨2, 1, fun x => x = 2, fun x => x > 0, fun x => x > 0,
    fun _ _ _ => False, fun r x y => r = .force ∧ x = 2 ∧ y = 1,
    fun x y => (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2),
    fun _ h => h, fun _ _ _ h => h, ?_, ?_, rfl, by decide, by decide,
    ⟨(fun h => by cases h.1), ⟨rfl, rfl, rfl⟩⟩⟩
  · intro x y h
    cases h.1
  · rintro x y ⟨_, rfl, rfl⟩
    exact ⟨by decide, Or.inl ⟨rfl, rfl⟩, by decide⟩

/- Leibniz, Meditationes de cognitione. Having no finite list that settles
   every comparison is weaker than having a rival sharing every expressible
   mark. The marks here are all expressible, each excluding just one rival. -/
theorem finiteLists :
    ∃ has : Nat → Nat → Prop,
      (∀ y, y ≠ 0 → ∃ k, has k 0 ∧ ¬ has k y) ∧
      (∀ ks : List Nat, ∃ y, y ≠ 0 ∧ ∀ k, k ∈ ks → has k 0 → has k y) ∧
      ¬ (∃ y, y ≠ 0 ∧ ∀ k, has k 0 → has k y) := by
  have bound (ks : List Nat) : ∃ n, ∀ k, k ∈ ks → k ≤ n := by
    induction ks with
    | nil => exact ⟨0, fun k h => by cases h⟩
    | cons a xs ih =>
      obtain ⟨n, ok⟩ := ih
      refine ⟨max a n, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with h | h
      · exact h.symm ▸ Nat.le_max_left a n
      · exact Nat.le_trans (ok k h) (Nat.le_max_right a n)
  refine ⟨fun k x => x ≠ k, fun y hy => ⟨y, Ne.symm hy, fun ny => ny rfl⟩, ?_, ?_⟩
  · intro ks
    obtain ⟨n, ok⟩ := bound ks
    exact ⟨n+1, Nat.succ_ne_zero n, fun k hk _ => Ne.symm (Nat.ne_of_lt (Nat.lt_succ_of_le (ok k hk)))⟩
  · rintro ⟨y, ne, all⟩
    exact all y (Ne.symm ne) rfl

/- Ideen I §44. The present display can always be supplemented even if
   two successive displays already exhaust every feature in this model. -/
theorem localNovelty :
    ∃ shown horizon accessible : Bool → Bool → Prop,
      (∀ a s, horizon a s → ¬ shown a s) ∧
      (∀ a, ∃ b s, accessible a b ∧ horizon a s ∧ shown b s) ∧
      (∀ a b c, accessible a b → accessible b c → c = a) ∧
      (∀ a b, accessible a b → ∀ s, shown a s ∨ shown b s) := by
  refine ⟨Eq, Ne, Ne, fun _ _ h => h, ?_, ?_, ?_⟩
  · intro a
    exact ⟨!a, !a, by cases a <;> decide, by cases a <;> decide, rfl⟩
  · decide
  · decide

/- Capital I, ch. 21. MRX-038 renews the class position even when its
   occupants change. Here the person indexed by t alone lacks independent
   access at t. No claim about historical mobility is needed. -/
theorem changingSellers :
    ∃ disposal access : Nat → Nat → Prop,
      (∃ x, disposal 0 x ∧ ¬ access 0 x) ∧
      (∀ t x, disposal t x → ¬ access t x →
        ∃ y, disposal (t+1) y ∧ ¬ access (t+1) y) ∧
      (∀ t, ∃ x, disposal t x ∧ ¬ access t x) ∧
      (∀ t x, disposal t x → ¬ access t x → access (t+1) x) ∧
      ¬ (∃ x, ∀ t, disposal t x ∧ ¬ access t x) := by
  refine ⟨fun _ _ => True, fun t x => x ≠ t, ⟨0, trivial, fun h => h rfl⟩,
    fun t _ _ _ => ⟨t+1, trivial, fun h => h rfl⟩,
    fun t => ⟨t, trivial, fun h => h rfl⟩, ?_, ?_⟩
  · intro t x _ h e
    exact h (e.symm ▸ Nat.succ_ne_self t)
  · rintro ⟨x, all⟩
    exact (all (x+1)).2 (Ne.symm (Nat.succ_ne_self x))

end SystemChapters
