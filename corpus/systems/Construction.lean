import PhilosophyLean.FregeRussellBooks
import PhilosophyLean.LanguageConstruction

namespace SystemConstruction
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book

/- Grundlagen §6, pp. 7–8. Propagate the rule for moving the last unit
   across the addition sign to any third summand generated from it.
   The generation principle is an additional hypothesis. -/
theorem reassociatePositiveSums {A : Type} (one : A) (add : A → A → A)
    (step : ∀ a b, add a (add b one) = add (add a b) one)
    (generate : ∀ P : A → Prop, P one → (∀ b, P b → P (add b one)) → ∀ c, P c) :
    ∀ a b c, add a (add b c) = add (add a b) c := by
  intro a b; apply generate (fun c => add a (add b c) = add (add a b) c) (step a b)
  intro c ih
  calc
    add a (add b (add c one)) = add a (add (add b c) one) := congrArg (add a) (step b c)
    _ = add (add a (add b c)) one := step a _
    _ = add (add (add a b) c) one := congrArg (fun x => add x one) ih
    _ = add (add a b) (add c one) := (step _ _).symm

/- Introduction to Mathematical Philosophy, II and XVII. A fixed class
   G needs just one representative in the chosen type. This is the exact
   condition for preserving all comparisons with that class. -/
theorem numberAtOneClass {D A : Type} (sat : D → A → Prop) (G : A → Prop) :
    (∀ F : A → Prop, ClassPred sat (fun d => Equinumerous (sat d) F) G ↔
                      numberExtension G = numberExtension F) ↔
    ∃ d, Presents sat G d := by
  constructor
  · intro h
    obtain ⟨d,rep,_⟩ := (h G).mpr rfl
    exact ⟨d,rep⟩
  · rintro ⟨d,rep⟩ F
    constructor
    · rintro ⟨e,rep',h⟩
      have eq : sat e = G := funext (fun x => propext (rep' x))
      exact equalNumberExtensions (eq ▸ h : Equinumerous G F)
    · intro h
      have eq : sat d = G := funext (fun x => propext (rep x))
      refine ⟨d,rep,?_⟩
      change Equinumerous (sat d) F
      rw [eq]
      exact equinumerousOfEqualNumberExtensions h

theorem allClassComparisons {D A : Type} (sat : D → A → Prop) :
    (∀ G F : A → Prop, ClassPred sat (fun d => Equinumerous (sat d) F) G ↔
                       numberExtension G = numberExtension F) ↔ Reducible sat :=
  ⟨fun h G => (numberAtOneClass sat G).mp (h G),
   fun h G => (numberAtOneClass sat G).mpr (h G)⟩

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus
open PhilosophyLean.TractatusExponent

theorem tableUsesKeys {A : Type} [DecidableEq A] (seed : A)
    (f : (A → Bool) → Bool) (keys : List A) (u v : A → Bool)
    (agree : ∀ a ∈ keys, u a = v a) (init : A → Bool) :
    eval u (tabulate seed f keys init) = eval v (tabulate seed f keys init) := by
  induction keys generalizing init with
  | nil =>
    simp only [tabulate]
    cases f init <;> simp [both, eval] <;> cases u seed <;> cases v seed <;> rfl
  | cons a rest ih =>
    have same := ih (fun i h => agree i (List.mem_cons_of_mem a h))
    simp only [tabulate, both, eval, same, agree a (List.Mem.head _)]

/- Tractatus 5.501, 6.001. A family need not itself be finite.
   A finite binary N tree suffices exactly if a single finite list of
   atoms fixes the truth of the joint denial across every valuation.
   The seed permits a constant truth function even for an empty list.
   The existence proof uses classical truth values, not an algorithm
   deciding arbitrary quantified statements. -/
open Classical in
theorem finiteDenialCriterion {A I : Type} (seed : A) (ps : I → Formula A) :
    (∃ t : NTree A, ∀ w, Ground (readN t) w ↔ jointDenial ps w) ↔
    ∃ keys : List A, ∀ u v : A → Bool,
      (∀ i ∈ keys, u i = v i) → (jointDenial ps u ↔ jointDenial ps v) := by
  constructor
  · rintro ⟨t,spec⟩
    refine ⟨letters (readN t),fun u v same => ?_⟩
    rw [← spec u, ← spec v]
    unfold Ground
    rw [usesLetters _ u v same]
  · rintro ⟨keys,determines⟩
    let test := fun w => decide (jointDenial ps w)
    let reset := fun (w : A → Bool) (a : A) => if a ∈ keys then w a else false
    let enumerate := tabulate seed test keys (fun _ => false)
    refine ⟨toN enumerate,fun w => ?_⟩
    have outside : ∀ a, a ∉ keys → false = reset w a :=
      fun a h => (if_neg h).symm
    have inside : ∀ a ∈ keys, reset w a = w a := fun _ h => if_pos h
    have restricted : eval w enumerate = eval (reset w) enumerate :=
      tableUsesKeys seed test keys _ _ (fun a h => (inside a h).symm) _
    unfold Ground
    rw [successiveN, restricted]
    change eval (reset w) (tabulate seed test keys (fun _ => false)) = true ↔ _
    rw [tableCorrect _ _ _ _ _ outside, ← determines _ w inside]
    exact decide_eq_true_iff _

open PhilosophyLean.Carnap PhilosophyLean.Aufbau PhilosophyLean.AufbauOthers

/- Aufbau §§146–149. In each chart the first-person role selects
   one body. That role descends to intersubjective classes exactly
   when all the selected bodies represent the same physical object. -/
theorem bodyRole {I A B : Type} {base : Rel B} {branches : I → Rel A}
    (charts : ∀ i, RelationIso base (branches i)) (body : I → A) :
    (∃ F : ClassOf (ClassOf (I × A)), ∀ p : I × A,
      p.2 = body p.1 ↔ F (align charts p)) ↔
    ∀ i j, align charts (i,body i) (j,body j) := by
  rw [← classPredicate charts (fun p => p.2 = body p.1)]
  constructor
  · intro stable i j
    let y := (across (charts i) (charts j)).forward (body i)
    have correspondence : align charts (i,body i) (j,y) :=
      (oneInEach charts (i,body i) j).1
    have eq : y = body j := (stable _ _ correspondence).mp rfl
    exact eq ▸ correspondence
  · intro same p q matchPQ
    have inj (i : I) {x y : A}
        (e : (charts i).backward x = (charts i).backward y) : x = y := by
      rw [← (charts i).rightInverse x, e, (charts i).rightInverse]
    unfold align at matchPQ same
    constructor
    · intro h
      apply inj q.1
      rw [← matchPQ, h]
      exact same p.1 q.1
    · intro h
      apply inj p.1
      rw [matchPQ, h]
      exact same q.1 p.1

end SystemConstruction
