import PhilosophyLean.RelativityBooks

namespace Synthesis.Weatherson
open PhilosophyLean.Weatherson
open PhilosophyLean.Weatherson.Checking
variable {Q P R : Type}

theorem betterRed :
    prize blueTrue (true,true) = prize redTrue (true,true) ∧
    WeaklyBeats prize redFixed redTrue blueTrue ∧ ¬ Best prize redFixed blueTrue :=
  ⟨anisa_risk.1.trans anisa_risk.2.1.symm,anisa_risk.2.2,beaten_not_best anisa_risk.2.2⟩

theorem dateSettled {cols : Pair → Prop} (fixed : ∀ w, cols w → blueFixed w) :
    Best prize cols blueTrue :=
  fun a w hw => blue_best_assuming_date a w (fixed w hw)

theorem conditionalChoice (d : Dispositions Q Pair R) (plays : Q)
    (includes : R → Prop)
    (plain : ¬includes (d.plain plays))
    (conditional : Best prize blueFixed blueTrue → includes (d.supposing blueFixed plays)) :
    d.plain plays ≠ d.supposing blueFixed plays := by
  intro same
  apply plain
  rw [same]
  exact conditional (dateSettled fun _ h => h)

theorem relevantAnswer (d : Dispositions Q Pair R) (plays : Q)
    (includes : R → Prop) (active : d.interested plays)
    (plain : ¬includes (d.plain plays))
    (conditional : Best prize blueFixed blueTrue → includes (d.supposing blueFixed plays)) :
    ¬ BeliefConditions d blueFixed :=
  fun h => conditionalChoice d plays includes plain conditional (h.2 plays active)

def TableAllowed (ok : (Pair → Prop) → Prop) :=
  ∃ cols, ok cols ∧ (∃ w, cols w) ∧ (∀ w, cols w → blueFixed w)

theorem exclusion (ok : (Pair → Prop) → Prop) (rational : Pair → Prop)
    (licence : ∀ cols a, ok cols → Best prize cols a → rational a)
    (permitted : TableAllowed ok) : rational blueTrue := by
  obtain ⟨_,h,_,fixed⟩ := permitted
  exact licence _ _ h (dateSettled fixed)

theorem lostKnowledge (ok : (Pair → Prop) → Prop) (rational : Pair → Prop)
    (knowsDate : Prop) (kae : knowsDate → TableAllowed ok)
    (licence : ∀ cols a, ok cols → Best prize cols a → rational a)
    (avoid : ∀ a b, WeaklyBeats prize redFixed a b → ¬rational b) : ¬knowsDate :=
  fun k => avoid _ _ betterRed.2.1 (exclusion ok rational licence (kae k))

theorem noThreshold (ok : (Pair → Prop) → Prop) (rational : Pair → Prop)
    (home game : Prop) (kae : game → TableAllowed ok)
    (licence : ∀ cols a, ok cols → Best prize cols a → rational a)
    (avoid : ∀ a b, WeaklyBeats prize redFixed a b → ¬rational b)
    (atHome : home) (c₁ c₂ : Nat) (same : c₁ = c₂) :
    ¬ ∃ t, (home ↔ t ≤ c₁) ∧ (game ↔ t ≤ c₂) :=
  no_fixed_threshold atHome (lostKnowledge ok rational game kae licence avoid) same

theorem riskInOneInquiry {i : Inquiry Q P} {knows : P → Prop}
    (rule : RespectsIRT i knows) {p : P}
    (exception : ∃ q, (i.active q ∨ i.required q) ∧ i.risky q p) : ¬knows p := by
  obtain ⟨_,live,risk⟩ := exception
  exact single_objection rule live risk

theorem historyReopened (knows : Unit → Prop)
    (rule : RespectsIRT (historian true) knows) :
    ¬ (historian true).risky false () ∧ ¬knows () :=
  ⟨tori_concurrent.2.1,riskInOneInquiry rule ⟨true,.inl (.inr rfl),rfl⟩⟩

theorem natureOfObjection {i : Inquiry Q P} {knows : P → Prop}
    (rule : RespectsIRT i knows) {q : Q} {p : P} (live : Live i q) (known : knows p) :
    ¬i.risky q p ∧ (Challenge i q p ↔ i.restricted q p) :=
  ⟨fun risk => riskInOneInquiry rule ⟨q,live,risk⟩ known,
   criticismUnderKnowledge rule live known⟩

theorem rechecking :
    Live recheck () ∧ ¬recheck.risky () () ∧ Challenge recheck () () := by
  obtain ⟨irt,live,restriction⟩ := independent_check
  obtain ⟨safe,iff⟩ := natureOfObjection irt live (p := ()) trivial
  exact ⟨live,safe,iff.mpr restriction⟩

theorem oneStep (r : Nat) :
    infer r (r+1) ∧ ¬observed r (r+1) ∧ infer (r+1) (r+2) ∧ ¬infer r (r+2) := by
  obtain ⟨first,unseen,far,more⟩ := new_observation r
  exact ⟨first,unseen,more,far⟩

theorem intermediate (r : Nat) :
    Challenge (projection r) (r+2) (r+1) ∧
    ¬ (projection r).risky (r+2) (r+1) := by
  obtain ⟨first,_,next,far⟩ := oneStep r
  obtain ⟨safe,iff⟩ := natureOfObjection (no_feedback r).1 (q := r+2) (.inl trivial) first
  exact ⟨iff.mpr ⟨next,far⟩,safe⟩

theorem additionalObservations (r : Nat) :
    Challenge (projection r) (r+2) (r+1) ∧
    ¬ Challenge (projection (r+1)) (r+2) (r+1) := by
  refine ⟨(intermediate r).1,?_⟩
  have now : infer (r+1) (r+1) := Nat.le_succ _
  have iff := (natureOfObjection (no_feedback (r+1)).1 (q := r+2) (.inl trivial) now).2
  exact fun bad => (iff.mp bad).2 (oneStep r).2.2.1

end Synthesis.Weatherson
