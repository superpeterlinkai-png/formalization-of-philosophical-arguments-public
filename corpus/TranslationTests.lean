import PhilosophyLean.KantCritiques
import PhilosophyLean.HegelLogicSystem

/- Tests of the wording of two reconstructions. The objects constructed below
   belong to these tests. They are not additional examples from the texts. -/
namespace TranslationTests
open PhilosophyLean

/- A117 n. The first rendering of C01 let the chosen subject supply
   the rule. This suffices for the conclusion. The printed premise in C01
   quantifies over every subject. -/
def LocalRule {R E S : Type} (enter : R → E → Prop)
    (belongs : E → S → Prop) (own : S → R → Prop) : Prop :=
  ∃ s, (∀ e, belongs e s) ∧ (∀ r e, enter r e → belongs e s → own s r)

theorem localSuffices {R E S : Type} {enter : R → E → Prop}
    {belongs : E → S → Prop} {own : S → R → Prop}
    (possible : ∀ r, ∃ e, enter r e) (localRule : LocalRule enter belongs own) :
    ∃ s, ∀ r, own s r := by
  obtain ⟨s, all, rule⟩ := localRule
  refine ⟨s, fun r => ?_⟩
  obtain ⟨e, ok⟩ := possible r
  exact rule r e ok (all e)

/- Let the sole episode belong to both agents. One agent can own its
   representation and the other cannot. No uniqueness axiom occurs in C01. -/
theorem localDoesNotImplyGlobal :
    ∃ (enter : Unit → Unit → Prop) (belongs : Unit → Bool → Prop)
      (own : Bool → Unit → Prop),
      (∀ r, ∃ e, enter r e) ∧ LocalRule enter belongs own ∧
      ¬ (∀ r e s, enter r e → belongs e s → own s r) := by
  refine ⟨fun _ _ => True, fun _ _ => True, fun s _ => s = true,
    fun _ => ⟨(), trivial⟩, ⟨true, fun _ => trivial, fun _ _ _ _ => rfl⟩, ?_⟩
  intro h
  cases h () () false trivial trivial

/- Altering the conclusion changes its force independently of that premise. -/
theorem separateOwners :
    ∃ own : Bool → Bool → Prop, (∀ r, ∃ s, own s r) ∧ ¬ (∃ s, ∀ r, own s r) := by
  refine ⟨Eq, fun r => ⟨r, rfl⟩, ?_⟩
  rintro ⟨s, all⟩
  cases (all false).symm.trans (all true)

open HegelLogic

/- GW 11, 44–45. C24's proof chooses empty contents. Its statement
   permits inhabited contents. Require in addition that both candidate
   relations connect only positions agreeing on all their marks. -/
theorem inhabitedContent :
    ∃ v : Pole → Bool → Prop, SameContent (v .being) (v .nothing) ∧
      (∃ f, v .being f) ∧
      ∃ r t : Pole → Pole → Prop, BothWays r ∧ ¬ BothWays t ∧
        (∀ x y, r x y → SameContent (v x) (v y)) ∧
        (∀ x y, t x y → SameContent (v x) (v y)) := by
  refine ⟨fun _ b => b = true, fun _ => Iff.rfl, ⟨true, rfl⟩,
    Ne, Eq, ⟨by decide, by decide⟩, ?_, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩
  intro h
  cases h.1

end TranslationTests
