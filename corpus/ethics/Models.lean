import Ethica

/-!
Small interpretations of fragments of the register. Each test names both
the preserved formulae and the failed conclusion. Unmentioned predicates
are empty. A single evaluation point makes both modal operators reflexive.
-/
namespace Ethica.Text.Tests

def point : Language Nat Unit where
  prop0 := fun _ _ => False
  prop1 := fun _ _ _ => False
  prop2 := fun _ _ _ _ => False
  prop3 := fun _ _ _ _ _ => False
  prop4 := fun _ _ _ _ _ _ => False
  term0 := fun _ => 0
  term1 := fun _ x => x
  EvenWithoutKnowingEternity := fun p w => p w
  Necessary := fun p w => p w
  Possible := fun p w => p w
  TrulyConceivable := fun p w => p w

-- 0 stands for God and 1 for another substance. The latter possesses
-- attribute 2. The attributes of 0 are 3, 4, ... . The infinite family
-- below witnesses the cardinality reading independently of the label.
def apartAttrs (x a : Nat) : Prop := (x = 0 ∧ 3 ≤ a) ∨ (x = 1 ∧ a = 2)

def separate : Language Nat Unit := { point with
  prop1 := fun p x _ => match p with
    | .Sub | .Exists | .Conceivable => x = 0 ∨ x = 1
    | .InfinitelyManyAttributes | .AbsolutelyInfinite => x = 0
    | .ExpressesEternalInfiniteEssence => 2 ≤ x
    | _ => False
  prop2 := fun p x y _ => match p with
    | .Attr => apartAttrs x y
    | _ => False }

-- @Ip14 countermodel | Infinitely many attributes with one omitted
-- This tests Id6 as encoded. Its primitive AbsolutelyInfinite has not
-- been given the force supplied by Spinoza's explanation of the definition.
theorem omittedAttribute :
    Id6 separate () ∧ Ip5 separate () ∧ Ip11 separate () ∧
    (∃ f : Nat → Nat, (∀ i j, f i = f j → i = j) ∧
      ∀ i, separate.prop2 .Attr (separate.term0 .God) (f i) ()) ∧
    (∀ x, separate.prop1 .Sub x () → ∃ a, separate.prop2 .Attr x a ()) ∧
    ¬Ip14 separate () := by
  refine ⟨?_, ?_, Or.inl rfl, ?_, ?_, ?_⟩
  · refine ⟨Or.inl rfl, rfl, rfl, ?_⟩
    intro a h
    change apartAttrs 0 a at h
    change 2 ≤ a
    unfold apartAttrs at h
    omega
  · rintro ⟨x, y, a, _, _, ne, hx, hy⟩
    change apartAttrs x a at hx
    change apartAttrs y a at hy
    unfold apartAttrs at hx hy
    omega
  · refine ⟨fun n => n + 3, fun i j eq => Nat.add_right_cancel eq, ?_⟩
    intro i
    exact Or.inl ⟨rfl, by change 3 ≤ i + 3; omega⟩
  · rintro x (h|h)
    · exact ⟨3, Or.inl ⟨h, by decide⟩⟩
    · exact ⟨2, Or.inr ⟨h, rfl⟩⟩
  · intro unique
    exact Nat.one_ne_zero (unique 1 ⟨Or.inr rfl, Or.inl (Or.inr rfl)⟩)

-- A single causal edge 0 → 1 and one additional dependence on the idea
-- side. KnowledgeOf is the identity on codes. The order objects 2 and 3
-- are distinguished by their extensions on the pair (1,2).
def extraLink : Language Nat Unit := { point with
  term0 := fun t => match t with | .Ideas => 2 | .Things => 3 | _ => 0
  prop2 := fun p x y _ => match p with
    | .Causes => x = 0 ∧ y = 1
    | .DependsOn | .Involves => (y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2)
    | _ => False }

def edges (o x y : Nat) : Prop :=
  (o = 2 ∧ extraLink.prop2 .DependsOn y x ()) ∨
  (o = 3 ∧ extraLink.prop2 .Causes x y ())

-- @IIp7 countermodel | A dependence with no corresponding causal edge
theorem excessDependence :
    Ia4 extraLink () ∧ extraLink.prop2 .Causes 0 1 () ∧
    (∀ x y, edges 2 x y ↔ extraLink.prop2 .DependsOn y x ()) ∧
    (∀ x y, edges 3 x y ↔ extraLink.prop2 .Causes x y ()) ∧
    edges 2 1 2 ∧ ¬edges 3 1 2 ∧ ¬IIp7 extraLink () := by
  refine ⟨fun _ _ h => ⟨Or.inl h, Or.inl h⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [edges]
  · intro x y
    simp [edges]
  · exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  · simp [edges, extraLink]
  · change 2 ≠ (3 : Nat)
    decide

-- Ideas 1 and 2 agree with objects 3 and 4. Referring an idea to God
-- preserves its code in this interpretation. Only idea 1 is labelled true.
def agreementAlone : Language Nat Unit := { point with
  term0 := fun t => match t with | .Ideas => 5 | .Things => 6 | _ => 0
  term1 := fun t x => match t with
    | .ObjectOf => x + 2
    | .OrderAndConnection => 7
    | _ => x
  prop1 := fun p x _ => match p with
    | .Idea | .IdeaInGod => x = 1 ∨ x = 2
    | .TrueIdea => x = 1
    | _ => False
  prop2 := fun p x y _ => match p with
    | .AgreesWith => (x = 1 ∨ x = 2) ∧ y = x + 2
    | _ => False }

-- @IIp32 countermodel | What the one-way reading of Ia6 allows
-- Keep IIp7 and the agreement attributed to its corollary, and test
-- whether agreement suffices for truth on the encoded reading of Ia6.
theorem agreementWithoutConverse :
    Ia6 agreementAlone () ∧ IIp7 agreementAlone () ∧
    (∀ i, agreementAlone.prop1 .Idea i () →
      agreementAlone.prop1 .IdeaInGod (agreementAlone.term1 .AsReferredToGod i) ()) ∧
    (∀ i, agreementAlone.prop1 .IdeaInGod i () →
      agreementAlone.prop2 .AgreesWith i (agreementAlone.term1 .ObjectOf i) ()) ∧
    (∃ i, agreementAlone.prop1 .IdeaInGod i () ∧ agreementAlone.prop1 .TrueIdea i ()) ∧
    ¬IIp32 agreementAlone () := by
  refine ⟨fun _ h => ⟨Or.inl h,rfl⟩, rfl, fun _ h => h, fun _ h => ⟨h,rfl⟩,
    ⟨1,Or.inl rfl,rfl⟩,?_⟩
  intro allTrue
  exact (by decide : (2 : Nat) ≠ 1) (allTrue 2 (Or.inr rfl))

-- 0 is a mind, 1 its body, 2 a remainder, and 3 a point after the
-- body has ceased to endure. The parameter changes only the recall claim.
def memory (recall : Prop) : Language Nat Unit := { point with
  term1 := fun t x => match t with | .BodyOf => 1 | _ => x
  prop1 := fun p x _ => match p with
    | .HumanMind => x = 0
    | .Eternal => x = 2
    | _ => False
  prop2 := fun p x y _ => match p with
    | .RemainsOf => x = 2 ∧ y = 0
    | .BodyEnduresAt => x = 1 ∧ y = 0
    | .ImaginesOrRemembersAt => x = 0 ∧ (y = 0 ∨ (y = 3 ∧ recall))
    | _ => False }

-- @Vp21 countermodel | Change recall while fixing the eternal remainder
theorem varyRecall :
    (∀ r, Vp23 (memory r) () ∧ ¬(memory r).prop2 .BodyEnduresAt 1 3 () ∧
      ((memory r).prop2 .ImaginesOrRemembersAt 0 3 () ↔ r)) ∧
    Vp21 (memory False) () ∧ ¬Vp21 (memory True) () := by
  constructor
  · intro r
    refine ⟨fun m h => ⟨id, 2, ⟨rfl, h⟩, rfl⟩, ?_, ?_⟩
    · simp [memory]
    · simp [memory]
  · constructor
    · rintro m t ⟨_, ht|⟨_, bad⟩⟩
      · exact ⟨rfl, ht⟩
      · exact False.elim bad
    · intro images
      have h := images 0 3 ⟨rfl, Or.inr ⟨rfl, trivial⟩⟩
      exact (by decide : (3 : Nat) ≠ 0) h.2

-- 0 is an affect checked by 1. The latter is true moral knowledge
-- operating as a stronger contrary affect. Keep the removal predicate
-- in IVp1 fixed while varying the attribution of restraint to truth.
def checkAffect (asTruth : Prop) : Language Nat Unit := { point with
  prop1 := fun p x _ => match p with
    | .Affect => x = 0 ∨ x = 1
    | .TrueMoralKnowledge | .OperatesAsAffect => x = 1
    | .FalseIdea => x = 2
    | _ => False
  prop2 := fun p x y _ => match p with
    | .PositiveIn => x = 0 ∧ y = 2
    | .Restrains | .Stronger | .ContraryTo => x = 1 ∧ y = 0
    | .RestrainedOrRemovedBy => x = 0 ∧ y = 1
    | .RestrainsAsTruth => x = 1 ∧ y = 0 ∧ asTruth
    | _ => False }

-- @IVp14 countermodel | Holding strength fixed while changing explanatory respect
theorem varyRespect :
    (∀ r, IVp1 (checkAffect r) () ∧ IVp7 (checkAffect r) () ∧
      IVp8 (checkAffect r) () ∧ (checkAffect r).prop2 .Restrains 1 0 ()) ∧
    IVp14 (checkAffect False) () ∧ ¬IVp14 (checkAffect True) () := by
  constructor
  · intro r
    refine ⟨fun _ _ _ => id, ?_, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩
    rintro a b ⟨_, ha, hb⟩
    exact ⟨Or.inr hb, ⟨hb, ha⟩, hb, ha⟩
  constructor
  · rintro k a ⟨hk, _⟩
    exact ⟨fun h => h.2.2, fun _ => hk⟩
  · intro rule
    exact (rule 1 0 ⟨rfl, Or.inl rfl⟩).1 ⟨rfl, rfl, trivial⟩

end Ethica.Text.Tests
