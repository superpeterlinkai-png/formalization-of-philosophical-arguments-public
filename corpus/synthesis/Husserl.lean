import chapters.Husserl

namespace Synthesis.Husserl
open Roundtrip.Husserl

variable {X I V : Type}

/-- §32. Bracketing concerns use as a ground. The constructor
description refers to how a determination is given. -/
inductive Judgment (X I V : Type)
  | affirms (x : X)
  | denies (x : X)
  | description (x : X) (i : I) (v : V)

def worldly : Judgment X I V → Prop
  | .description .. => False
  | _ => True

/-- §§41, 44, 131, 143. Sample one concordant line in the ideal
continuum. Content records determinations fulfilled so far, not the
currently visible surfaces. The sample may pause or repeat. -/
structure Line (X I V : Type) where
  pole : Nat → X
  content : Nat → I → V → Prop
  fixed : ∀ n, pole (n+1) = pole n
  definite : ∀ n i a b, content n i a → content n i b → a = b
  retains : ∀ n i v, content n i v → content (n+1) i v
  further : ∀ n, ∃ m i v, n < m ∧ content m i v ∧ ¬ content n i v

variable (r : Line X I V)

def basis (n : Nat) : Judgment X I V → Prop
  | .description x i v => x = r.pole n ∧ r.content n i v
  | _ => True

def licensed (n : Nat) := active (basis r n) worldly
def along (i : I) (v : V) := ∃ n, r.content n i v
def takes (n : Nat) (K : I → V → Prop) :=
  ∀ i v, K i v → licensed r n (.description (r.pole 0) i v)

theorem suspended (n : Nat) (x : X) :
    ¬ licensed r n (.affirms x) ∧ ¬ licensed r n (.denies x) ∧
    ∀ i v, licensed r n (.description x i v) ↔ (x = r.pole n ∧ r.content n i v) := by
  have h := limitedSuspension (basis r n) worldly (.affirms x) (.denies x) trivial trivial
  exact ⟨h.1,h.2.1,fun _ _ => ⟨fun a => a.1, fun t => ⟨t,id⟩⟩⟩

theorem samePole (n : Nat) : r.pole n = r.pole 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (r.fixed n).trans ih

theorem givenAsSuch (n : Nat) (i : I) (v : V) :
    licensed r n (.description (r.pole 0) i v) ↔ r.content n i v := by
  rw [(suspended r n _).2.2]
  exact ⟨And.right,fun h => ⟨(samePole r n).symm,h⟩⟩

theorem scopeOfIntuition (n : Nat) (K : I → V → Prop) :
    takes r n K ↔ ∀ P : I × V → Prop, (∀ i v, r.content n i v → P (i,v)) →
      ∀ i v, K i v → P (i,v) := by
  constructor
  · intro h P hp i v k
    exact hp i v ((givenAsSuch r n i v).mp (h i v k))
  · intro h i v k
    exact (givenAsSuch r n i v).mpr
      (h (fun t => r.content n t.1 t.2) (fun _ _ a => a) i v k)

theorem canReturn {n m : Nat} (le : n ≤ m) :
    ∀ i v, r.content n i v → licensed r m (.description (r.pole 0) i v) := by
  intro i v h
  apply (givenAsSuch r m i v).mpr
  induction le with
  | refl => exact h
  | step _ ih => exact r.retains _ i v ih

theorem coherent (i : I) (v u : V) (a : along r i v) (b : along r i u) : v = u := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  rcases Nat.le_total n m with le|le
  · exact r.definite m i v u ((givenAsSuch r m i v).mp (canReturn r le i v h)) k
  · exact r.definite n i v u h ((givenAsSuch r n i u).mp (canReturn r le i u k))

theorem stillOpen (n : Nat) :
    ∃ m i v, n < m ∧ r.pole m = r.pole n ∧ r.content m i v ∧ ∀ u, ¬ r.content n i u := by
  obtain ⟨m,i,v,le,showing,notYet⟩ := r.further n
  refine ⟨m,i,v,le,(samePole r m).trans (samePole r n).symm,showing,?_⟩
  intro u earlier
  have eq := coherent r i v u ⟨m,showing⟩ ⟨n,earlier⟩
  exact notYet (eq.symm ▸ earlier)

theorem noFinalDisplay (n : Nat) : ¬ takes r n (along r) := by
  intro h
  obtain ⟨m,i,v,_,_,a,b⟩ := stillOpen r n
  exact b v ((scopeOfIntuition r n _).mp h (fun t => r.content n t.1 t.2)
    (fun _ _ u => u) i v ⟨m,a⟩)

theorem adequateAsIdea :
    (∀ K : I → V → Prop, (∀ n i v, r.content n i v → K i v) ↔
      (∀ i v, along r i v → K i v)) ∧
    ¬ ∃ n, ∀ m i v, r.content m i v → r.content n i v := by
  have rule : ∀ K : I → V → Prop, (∀ n i v, r.content n i v → K i v) ↔
      (∀ i v, along r i v → K i v) :=
    fun _ => ⟨fun h i v ⟨n,k⟩ => h n i v k,fun h n i v k => h i v ⟨n,k⟩⟩
  refine ⟨rule,?_⟩
  rintro ⟨n,all⟩
  apply noFinalDisplay r n
  intro i v h
  exact (givenAsSuch r n i v).mpr ((rule _).mp all i v h)

end Synthesis.Husserl
