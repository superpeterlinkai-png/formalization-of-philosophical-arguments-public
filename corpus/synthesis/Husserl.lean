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

-- §§130–131. Only the more precise value is open. That this is a
-- determination intended in advance has to be supplied separately.
def pending (n : Nat) (i : I) :=
  ∀ v, ¬ licensed r n (.description (r.pole 0) i v)

theorem noSpecificValue (n : Nat) (i : I) :
    pending r n i ↔ ∀ v, ¬ r.content n i v := by
  constructor
  · exact fun h v hv => h v ((givenAsSuch r n i v).mpr hv)
  · exact fun h v hv => h v ((givenAsSuch r n i v).mp hv)

theorem moreDeterminate (n : Nat) :
    ∃ m i v, n < m ∧ r.pole m = r.pole n ∧ pending r n i ∧
      licensed r m (.description (r.pole 0) i v) ∧
      ∀ k, m ≤ k → licensed r k (.description (r.pole 0) i v) := by
  obtain ⟨m,i,v,l,eq,now,notYet⟩ := stillOpen r n
  exact ⟨m,i,v,l,eq,(noSpecificValue r n i).mpr notYet,
    (givenAsSuch r m i v).mpr now,fun _ le => canReturn r le i v now⟩

-- §§142–144. A family of discrete samples. The index J does not
-- assert that every possible trajectory is exhausted by the samples.
variable {J : Type}

structure FieldOfAppearance (J X I V : Type) where
  line : J → Line X I V
  center : X
  common : ∀ j, (line j).pole 0 = center
  allowed : I → V → Prop
  rule : ∀ j n i v, (line j).content n i v → allowed i v

variable (p : FieldOfAppearance J X I V)

def shows (j : J) (n : Nat) (i : I) (v : V) :=
  licensed (p.line j) n (.description p.center i v)

def fieldContent (i : I) (v : V) := ∃ j n, shows p j n i v

theorem oneCenter (j : J) (n : Nat) :
    (p.line j).pole n = p.center ∧
    ∀ i v, shows p j n i v ↔ (p.line j).content n i v := by
  refine ⟨(samePole (p.line j) n).trans (p.common j),?_⟩
  intro i v
  unfold shows
  rw [← p.common j]
  exact givenAsSuch (p.line j) n i v

theorem lawfulExtension (j : J) (n : Nat) :
    ∃ m i v, n < m ∧ p.allowed i v ∧ (∀ u, ¬ shows p j n i u) ∧
      ∀ k, m ≤ k → shows p j k i v := by
  obtain ⟨m,i,v,l,_,notYet,now,keep⟩ := moreDeterminate (p.line j) n
  have h := (givenAsSuch (p.line j) m i v).mp now
  refine ⟨m,i,v,l,p.rule j m i v h,?_,?_⟩
  · intro u
    unfold shows
    rw [← p.common j]
    exact notYet u
  · intro k le
    unfold shows
    rw [← p.common j]
    exact keep k le

-- Compatibility across lines is claimed only for segments whose
-- determinations are together exhibited on a concordant line.
theorem connectedReadings (j k u : J) (n m : Nat)
    (left : ∀ i v, shows p j n i v → along (p.line u) i v)
    (right : ∀ i v, shows p k m i v → along (p.line u) i v)
    (i : I) (v w : V) (a : (p.line j).content n i v)
    (b : (p.line k).content m i w) : v = w :=
  coherent (p.line u) i v w (left i v (((oneCenter p j n).2 i v).mpr a))
    (right i w (((oneCenter p k m).2 i w).mpr b))

theorem collectedLines (K : I → V → Prop) :
    (∀ j, ∀ i v, along (p.line j) i v → K i v) ↔
      (∀ i v, fieldContent p i v → K i v) := by
  constructor
  · rintro h i v ⟨j,n,a⟩
    exact (adequateAsIdea (p.line j)).1 K |>.mpr (h j) n i v (((oneCenter p j n).2 i v).mp a)
  · intro h j
    apply ((adequateAsIdea (p.line j)).1 K).mp
    exact fun n i v a => h i v ⟨j,n,((oneCenter p j n).2 i v).mpr a⟩

theorem fieldAndAct :
    (∀ i v, fieldContent p i v → p.allowed i v) ∧
    (∀ j n, ∃ i v, fieldContent p i v ∧ ¬ shows p j n i v) := by
  refine ⟨(collectedLines p p.allowed).mp ?_,?_⟩
  · rintro j i v ⟨n,a⟩
    exact p.rule j n i v a
  · intro j n
    obtain ⟨m,i,v,_,_,miss,keep⟩ := lawfulExtension p j n
    exact ⟨i,v,⟨j,m,keep m (Nat.le_refl _)⟩,miss v⟩

-- VI.8, 11–12, 16. Conditions on the content of a possible synthesis.
-- The fulfilment of the identifying part is given separately; it
-- cannot be inferred from equality in the type of poles.
variable {A : Type}
structure Intention (A X I V : Type) where
  obj : A → X
  means : A → I → V → Prop
  identifies : A → Nat → Prop

variable (s : Intention A X I V) (a : A)
def directed (n : Nat) :=
  s.identifies a n ∧ s.obj a = r.pole n

def accord (n : Nat) (i : I) (v : V) :=
  directed r s a n ∧ s.means a i v ∧ r.content n i v

def opposed (n : Nat) (i : I) (v : V) :=
  directed r s a n ∧ s.means a i v ∧ ∃ w, r.content n i w ∧ v ≠ w

theorem identifyingPart (n : Nat) (h : directed r s a n) :
    s.identifies a n ∧ s.obj a = r.pole 0 :=
  ⟨h.1,h.2.trans (samePole r n)⟩

theorem intendedAsGiven (n : Nat) (i : I) (v : V) (h : accord r s a n i v) :
    s.identifies a n ∧ s.means a i v ∧
    licensed r n (.description (s.obj a) i v) := by
  obtain ⟨id,eq⟩ := identifyingPart r s a n h.1
  refine ⟨id,h.2.1,?_⟩
  rw [eq]
  exact (givenAsSuch r n i v).mpr h.2.2

theorem incompatibleValue (n : Nat) (i : I) (v : V)
    (h : opposed r s a n i v) :
    s.identifies a n ∧ s.obj a = r.pole 0 ∧ s.means a i v ∧
      ∃ w, v ≠ w ∧ licensed r n (.description (s.obj a) i w) ∧
        ¬ along r i v := by
  obtain ⟨id,eq⟩ := identifyingPart r s a n h.1
  obtain ⟨mean,w,actual,diff⟩ := h.2
  refine ⟨id,eq,mean,w,diff,?_,fun present =>
    diff (coherent r i v w present ⟨n,actual⟩)⟩
  rw [eq]
  exact (givenAsSuch r n i w).mpr actual

theorem pendingAndOpposed (n : Nat) (i : I) (h : pending r n i) (v : V) :
    ¬ accord r s a n i v ∧ ¬ opposed r s a n i v := by
  have missing := (noSpecificValue r n i).mp h
  constructor
  · exact fun fit => missing v fit.2.2
  · rintro ⟨_,_,w,given,_⟩
    exact missing w given

theorem newlyShown (n : Nat) :
    ∃ m i v, n < m ∧ pending r n i ∧
      (∀ u, ¬ accord r s a n i u ∧ ¬ opposed r s a n i u) ∧
      (directed r s a m → s.means a i v → accord r s a m i v) ∧
      (∀ u, directed r s a m → s.means a i u → u ≠ v → opposed r s a m i u) := by
  obtain ⟨m,i,v,lt,_,openAt,shown,_⟩ := moreDeterminate r n
  have seen := (givenAsSuch r m i v).mp shown
  exact ⟨m,i,v,lt,openAt,pendingAndOpposed r s a n i openAt,
    fun d h => ⟨d,h,seen⟩,fun _ d h ne => ⟨d,h,v,seen,ne⟩⟩

theorem fitOfDescription (n : Nat) (id : directed r s a n) :
    takes r n (s.means a) ↔ ∀ i v, s.means a i v →
      accord r s a n i v := by
  constructor
  · intro h i v k
    exact ⟨id,k,(givenAsSuch r n i v).mp (h i v k)⟩
  · intro h i v k
    have g := (intendedAsGiven r s a n i v (h i v k)).2.2
    rw [(identifyingPart r s a n id).2] at g
    exact g

theorem partialConflict (n : Nat) (i j : I) (v w : V)
    (fit : accord r s a n i v) (miss : opposed r s a n j w) :
    licensed r n (.description (s.obj a) i v) ∧
    ¬ takes r n (s.means a) := by
  obtain ⟨_,_,meaning,_,_,_,absent⟩ := incompatibleValue r s a n j w miss
  exact ⟨(intendedAsGiven r s a n i v fit).2.2,
    fun h => absent ⟨n,((fitOfDescription r s a n fit.1).mp h j w meaning).2.2⟩⟩

-- VI.37, Ideen I §§143–144. Fit of a description at one step;
-- a determination not yet given along this line or in that description.
theorem fitAndHorizon (n : Nat) (id : directed r s a n)
    (fit : ∀ i v, s.means a i v → accord r s a n i v) :
    takes r n (s.means a) ∧ ¬ takes r n (along r) ∧
      ∃ m i v, n < m ∧ r.content m i v ∧ ¬ r.content n i v ∧ ¬ s.means a i v := by
  have covers := (fitOfDescription r s a n id).mpr fit
  obtain ⟨m,i,v,lt,_,shown,absent⟩ := stillOpen r n
  exact ⟨covers,noFinalDisplay r n,m,i,v,lt,shown,absent v,
    fun h => absent v ((givenAsSuch r n i v).mp (covers i v h))⟩


-- VI.37. A determination may be meant without being displayed
-- by this intuition. Current givenness is a separate input.
def currentFit (G K : I → V → Prop) := ∀ i v, K i v → G i v

theorem absentFromIntuition (G K : I → V → Prop) (i : I) (v : V)
    (meant : K i v) (absent : ¬ G i v) : ¬ currentFit G K :=
  fun h => absent (h i v meant)

theorem currentFitAndHorizon (n : Nat) (id : directed r s a n)
    (G : I → V → Prop) (recorded : ∀ i v, G i v → r.content n i v)
    (fit : currentFit G (s.means a)) :
    takes r n (s.means a) ∧ ¬ takes r n (along r) ∧
      ∃ m i v, n < m ∧ r.content m i v ∧ ¬ r.content n i v ∧
        ¬ G i v ∧ ¬ s.means a i v := by
  have agreement : ∀ i v, s.means a i v → accord r s a n i v :=
    fun i v h => ⟨id,h,recorded i v (fit i v h)⟩
  obtain ⟨ok,incomplete,m,i,v,lt,shown,missing,_⟩ :=
    fitAndHorizon r s a n id agreement
  have absent : ¬ G i v := fun h => missing (recorded i v h)
  exact ⟨ok,incomplete,m,i,v,lt,shown,missing,absent,
    fun h => absentFromIntuition G (s.means a) i v h absent fit⟩

end Synthesis.Husserl
