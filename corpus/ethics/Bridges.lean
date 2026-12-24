import Ethica

/-!
Checks on the very formulae printed in the concordance.
The extra premises belong to these comparisons. They do not alter the source entries.
-/
namespace Ethica.Text
variable {D W : Type} {s : Language D W} {w : W}

-- @Ip6 target | Non-production of substances
-- DisjointAttrs needs an introduction rule. The two modal rules are local
-- to this inference. No accessibility relation on W is assumed.
theorem noProduction (separate : Ip2 s w) (causal : Ip3 s w) (unique : Ip5 s w)
    (apart : ∀ x y, (¬∃ a, s.prop2 .Attr x a w ∧ s.prop2 .Attr y a w) →
      s.prop2 .DisjointAttrs x y w)
    (actual : ∀ F : W → Prop, F w → s.Possible F w)
    (mono : ∀ F G : W → Prop, (∀ v, F v → G v) → s.Possible F w → s.Possible G w)
    (production : ∀ x y v, s.prop2 .Produces x y v → s.prop2 .Causes x y v) :
    Ip6 s w := by
  rintro x y ⟨hx, hy, ne⟩ made
  have dis : s.prop2 .DisjointAttrs y x w := by
    apply apart
    rintro ⟨a, ya, xa⟩
    exact unique (actual _ ⟨x, y, a, hx, hy, ne, xa, ya⟩)
  exact causal y x (separate y x ⟨hy, hx, dis⟩)
    (mono (s.prop2 .Produces y x) (s.prop2 .Causes y x) (production y x) made)

-- @Ip14 target | Uniqueness from unrestricted coverage
-- Ip14. Infinitely many attributes in Id6 alone do not specify which ones.
-- Supply a common attribute, and state how actuality gives possibility.
theorem uniqueByCoverage (d : Id6 s w) (p : Ip5 s w)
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

-- @Ip14 target | Existence and conceivability treated separately
-- Coverage now applies only to existing substances. Ip11 supplies existence
-- at w under the stated modal reading. The final step requires realization.
theorem uniqueByCases (d : Id6 s w) (p : Ip5 s w) (god : Ip11 s w)
    (atHere : ∀ F : W → Prop, s.Necessary F w → F w)
    (actual : ∀ F : W → Prop, F w → s.Possible F w)
    (realise : ∀ x, s.prop1 .Sub x w → s.prop1 .Conceivable x w → s.prop1 .Exists x w)
    (coverage : ∀ x y, s.prop1 .Sub x w → s.prop1 .Exists x w →
      s.prop1 .AbsolutelyInfinite y w → s.prop1 .Exists y w →
      ∃ a, s.prop2 .Attr x a w ∧ s.prop2 .Attr y a w) :
    Ip14 s w := by
  rintro x ⟨sub, h⟩
  have ex := Or.elim h id (realise x sub)
  obtain ⟨a, xa, ga⟩ := coverage x _ sub ex d.2.1 (atHere _ god)
  exact Classical.byContradiction fun ne =>
    p (actual _ ⟨x, s.term0 .God, a, sub, d.1, ne, xa, ga⟩)

-- @IIp7 target | From causal dependence to identity of orders
-- Read both relations on pairs (cause, effect). Reflection of dependence
-- and extensionality for the two order objects are separate hypotheses.
theorem identityOfOrders (dependence : Ia4 s w)
    (reflects : ∀ x y, s.prop2 .DependsOn (s.term1 .KnowledgeOf y)
      (s.term1 .KnowledgeOf x) w → s.prop2 .Causes x y w)
    (edge : D → D → D → Prop)
    (ideas : ∀ x y, edge (s.term1 .OrderAndConnection (s.term0 .Ideas)) x y ↔
      s.prop2 .DependsOn (s.term1 .KnowledgeOf y) (s.term1 .KnowledgeOf x) w)
    (things : ∀ x y, edge (s.term1 .OrderAndConnection (s.term0 .Things)) x y ↔
      s.prop2 .Causes x y w)
    (ext : ∀ i j, (∀ x y, edge i x y ↔ edge j x y) → i = j) :
    IIp7 s w := by
  apply ext
  intro x y
  rw [ideas, things]
  exact ⟨reflects x y, fun h => (dependence x y h).1⟩

-- @IIp32 target | Agreement of ideas referred to God and the step to truth
-- The demonstration cites IIp7's corollary for agreement. The entry for
-- Ia6 runs from truth to agreement. Its converse is needed here only
-- for the ideas considered in God.
theorem truthAsReferredToGod
    (reference : ∀ i, s.prop1 .Idea i w → s.prop1 .IdeaInGod (s.term1 .AsReferredToGod i) w)
    (agreement : ∀ i, s.prop1 .IdeaInGod i w → s.prop2 .AgreesWith i (s.term1 .ObjectOf i) w)
    (criterion : ∀ i, s.prop1 .IdeaInGod i w →
      s.prop2 .AgreesWith i (s.term1 .ObjectOf i) w → s.prop1 .TrueIdea i w) :
    IIp32 s w := by
  intro i hi
  have inGod := reference i hi
  exact criterion _ inGod (agreement _ inGod)

-- @IIp40 consequence | Truth of a consequence of adequate ideas
-- IIp34, IIp40. Adequacy of the starting ideas alone does not identify the conclusion.
theorem truthOfConsequence (closure : IIp40 s w) (truth : IIp34 s w)
    {m i : D} (hm : s.prop1 .HumanMind m w)
    (step : s.prop2 .FollowsFromAdequateIdeas i m w) : s.prop1 .TrueIdea i w :=
  truth m i ⟨hm, closure i m step⟩

-- @IIIad6 consequence | Love as transition with an idea of the cause
-- Definitions of affects 2 and 6. Keep the transition and the accompanying idea apart.
theorem loveAsTransition (joy : IIIad2 s w) (love : IIIad6 s w) (a : D) :
    s.prop1 .IsLove a w ↔ s.prop1 .TransitionToGreaterPerfection a w ∧
      s.prop1 .WithIdeaOfExternalCause a w := by
  rw [love a, joy a]

-- @IIIp17 consequence | Mixed affects on imagining destruction
-- IIIp17, IIIp19 and IIIp20. Opposite affects can arise from the same imagined event.
theorem ambivalence (mixed : IIIp17 s w) (preservation : IIIp19 s w) (destruction : IIIp20 s w)
    {m x y : D} (sad : s.prop2 .HabitualSadnessFrom m x w)
    (equal : s.prop3 .EquallyJoyfulAnalogue m y x w)
    (like : s.prop3 .ImaginedSimilarity m x y w)
    (gone : s.prop2 .ImaginesDestroyed m x w) :
    s.prop1 .Saddened m w ∧ s.prop1 .Rejoices m w := by
  obtain ⟨hate, love⟩ := mixed m x y ⟨sad, equal, like⟩
  exact ⟨(preservation m x love).1 gone, destruction m x ⟨hate, gone⟩⟩

-- @IIIp8 consequence | Duration involved in actual essence
-- A claim about what an essence involves does not assert survival at every time.
theorem durationOfEssence (eqn : IIIp7 s w) (span : IIIp8 s w)
    {x : D} (thing : s.prop1 .Thing x w) :
    s.prop1 .IndefiniteDurationInvolved (s.term1 .ActualEssence x) w ∧
    ¬s.prop1 .FiniteDurationInvolved (s.term1 .ActualEssence x) w := by
  rw [← eqn x thing]
  exact span x thing

-- @IVp14 target | Two respects in which knowledge can be considered
-- IVp1 only protects positive content in a false idea. The first bridge
-- specifies what restraint by truth alone would have to remove.
theorem restraintByAffect (positive : IVp1 s w) (strength : IVp7 s w)
    (loss : ∀ k a, s.prop1 .TrueMoralKnowledge k w → s.prop1 .Affect a w →
      s.prop2 .RestrainsAsTruth k a w → ∃ i x, s.prop1 .FalseIdea i w ∧
        s.prop2 .PositiveIn x i w ∧ s.prop1 .RemovedByTruthAsSuch x w)
    (asRestraint : ∀ k a, s.prop2 .Restrains k a w → s.prop2 .RestrainedOrRemovedBy a k w)
    (exercise : ∀ k a, s.prop2 .Restrains k a w → s.prop1 .Affect k w →
      s.prop2 .ContraryTo k a w → s.prop2 .Stronger k a w → s.prop1 .OperatesAsAffect k w) :
    IVp14 s w := by
  rintro k a ⟨hk, ha⟩
  constructor
  · intro h
    obtain ⟨i, x, hi, hx, removed⟩ := loss k a hk ha h
    exact positive i x ⟨hi, hx⟩ removed
  · intro h
    obtain ⟨aff, opp, more⟩ := strength a k ⟨ha, asRestraint k a h⟩
    exact exercise k a h aff opp more

-- @IVp66 target | Preference across times
-- IVp66. Make explicit that temporal distance does not reverse the two comparisons.
theorem temporalPreference (ranking : IVp65 s w)
    (good : ∀ x y, s.prop2 .GreaterFutureGoodVsPresent x y w → s.prop2 .GreaterGood x y w)
    (evil : ∀ x y, s.prop2 .LesserPresentEvilVsFuture x y w → s.prop2 .LesserEvil x y w) :
    IVp66 s w := by
  intro m x y r
  exact ⟨fun h => (ranking m x y r).1 (good x y h), fun h => (ranking m x y r).2 (evil x y h)⟩

-- @Vp34 target | Embodied passions
-- Vp21 and Vp34. The bridge covers imaginative presentation in a passive affect.
theorem passionsRequireBody (images : Vp21 s w)
    (trace : ∀ m t, s.prop2 .SubjectToPassionsAt m t w → s.prop2 .ImaginesOrRemembersAt m t w) :
    Vp34 s w :=
  fun m t h => images m t (trace m t h)

-- @Vp23 consequence | An eternal remainder without recall
-- Vp21 and Vp23. Eternal remainder does not carry a power of episodic recall after death.
theorem remainderWithoutRecall (images : Vp21 s w) (eternal : Vp23 s w) {m t : D}
    (human : s.prop1 .HumanMind m w)
    (ended : ¬s.prop2 .BodyEnduresAt (s.term1 .BodyOf m) t w) :
    (∃ x, s.prop2 .RemainsOf x m w ∧ s.prop1 .Eternal x w) ∧
    ¬s.prop2 .ImaginesOrRemembersAt m t w :=
  ⟨(eternal m human).2, fun h => ended (images m t h)⟩

end Ethica.Text
