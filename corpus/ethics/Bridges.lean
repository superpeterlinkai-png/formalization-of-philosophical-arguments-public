import Ethica

/-!
Checks on the very formulae printed in the concordance.
The extra premises belong to these comparisons. They do not alter the source entries.
-/
namespace Ethica.Text
variable {D W : Type} {s : Language D W} {w : W}

-- Ip14. Infinitely many attributes in Id6 alone do not specify which ones.
-- Supply a common attribute, and state how actuality gives possibility.
example (d : Id6 s w) (p : Ip5 s w)
    (actualPossible : ∀ F : W → Prop, F w → s.Possible F w)
    (coverage : ∀ x, s.prop1 .Sub x w → ∃ a,
      s.prop2 .Attr x a w ∧ s.prop2 .Attr (s.term0 .God) a w) :
    Ip14 s w := by
  rintro x ⟨hx, _⟩
  obtain ⟨a, ha, hb⟩ := coverage x hx
  apply Classical.byContradiction
  intro different
  apply p
  apply actualPossible
  exact ⟨x, s.term0 .God, a, hx, d.1, different, ha, hb⟩

-- IIp34, IIp40. Adequacy of the starting ideas alone does not identify the conclusion.
example (closure : IIp40 s w) (truth : IIp34 s w)
    {m i : D} (hm : s.prop1 .HumanMind m w)
    (step : s.prop2 .FollowsFromAdequateIdeas i m w) : s.prop1 .TrueIdea i w :=
  truth m i ⟨hm, closure i m step⟩

-- Definitions of affects 2 and 6. Keep the transition and the accompanying idea apart.
example (joy : IIIad2 s w) (love : IIIad6 s w) (a : D) :
    s.prop1 .IsLove a w ↔ s.prop1 .TransitionToGreaterPerfection a w ∧
      s.prop1 .WithIdeaOfExternalCause a w := by
  rw [love a, joy a]

-- IIIp17, IIIp19 and IIIp20. Opposite affects can arise from the same imagined event.
example (mixed : IIIp17 s w) (preservation : IIIp19 s w) (destruction : IIIp20 s w)
    {m x y : D} (sad : s.prop2 .HabitualSadnessFrom m x w)
    (equal : s.prop3 .EquallyJoyfulAnalogue m y x w)
    (like : s.prop3 .ImaginedSimilarity m x y w)
    (gone : s.prop2 .ImaginesDestroyed m x w) :
    s.prop1 .Saddened m w ∧ s.prop1 .Rejoices m w := by
  obtain ⟨hate, love⟩ := mixed m x y ⟨sad, equal, like⟩
  exact ⟨(preservation m x love).1 gone, destruction m x ⟨hate, gone⟩⟩

-- IVp66. Make explicit that temporal distance does not reverse the two comparisons.
example (ranking : IVp65 s w)
    (good : ∀ x y, s.prop2 .GreaterFutureGoodVsPresent x y w → s.prop2 .GreaterGood x y w)
    (evil : ∀ x y, s.prop2 .LesserPresentEvilVsFuture x y w → s.prop2 .LesserEvil x y w) :
    IVp66 s w := by
  intro m x y r
  exact ⟨fun h => (ranking m x y r).1 (good x y h), fun h => (ranking m x y r).2 (evil x y h)⟩

-- Vp21 and Vp34. The bridge covers imaginative presentation in a passive affect.
example (images : Vp21 s w)
    (trace : ∀ m t, s.prop2 .SubjectToPassionsAt m t w → s.prop2 .ImaginesOrRemembersAt m t w) :
    Vp34 s w :=
  fun m t h => images m t (trace m t h)

-- Vp21 and Vp23. Eternal remainder does not carry a power of episodic recall after death.
example (images : Vp21 s w) (eternal : Vp23 s w) {m t : D}
    (human : s.prop1 .HumanMind m w)
    (ended : ¬s.prop2 .BodyEnduresAt (s.term1 .BodyOf m) t w) :
    (∃ x, s.prop2 .RemainsOf x m w ∧ s.prop1 .Eternal x w) ∧
    ¬s.prop2 .ImaginesOrRemembersAt m t w :=
  ⟨(eternal m human).2, fun h => ended (images m t h)⟩

end Ethica.Text
