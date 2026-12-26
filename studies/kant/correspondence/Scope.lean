import Critiques
import Cuts

/- Separate checks of what each reading asks us to establish.
   The finite assignments test implications. Their truth values carry
   no anthropological or empirical claims. -/
set_option autoImplicit false
namespace KantScope
open KantActivity KantActivity.Rebuild KantTree
variable {D : Sorts} {m : Model D} {s : D.Subject}

-- GMS 4:429.10–12 includes the reader's own humanity.
theorem humanityIncludesSelf (q : Q08 m s) :
    m.respectEnd s s ∧ ∀ y, m.rationalOther s y → m.respectEnd s y :=
  ⟨q s (.inl rfl),fun y hy => q y (.inr hy)⟩

-- KU 5:185.14–22. The search needs a guiding thread. Without the
-- presupposition the search would lack that guide. The two premises
-- explain the work of J2 without requiring actual success in classifying.
theorem guidingThread (j1 : J1 m s) (guide : D.Inquiry → Prop)
    (requiresGuide : ∀ l, m.seekOrder s l → guide l)
    (withoutOrder : ∀ l, ¬ m.presuppose s l → ¬ guide l) : Q13 m s := by
  intro l h
  exact Classical.byContradiction fun no => withoutOrder l no (requiresGuide l (j1 l h))

abbrev Cases : Sorts := { Cuts.D with Inquiry := Bool, End := Bool, Taste := Bool }

-- A different reflection can leave the question of empirical laws untouched.
-- Each of the two indices in the transition test denotes a reading of the
-- final end together with the corresponding inquiry into its realization.
def casesModel : Model Cases :=
  { Cuts.v true true true with
    claimAssent := fun _ t => t = true
    pureTaste := fun _ _ => True
    correctSubsumption := fun _ t => t = true
    particularLaws := fun _ _ => True
    guidingThread := fun _ _ => True
    reflect := fun _ _ => True
    seekOrder := fun _ _ => True
    presuppose := fun _ _ => True
    finalAim := fun _ _ => True
    realize := fun _ _ => True
    needFit := fun _ _ => True
    concernsRealization := fun _ l e => l = e
    transition := fun _ l e => l = e }

def twoReflections : Model Cases :=
  { casesModel with
    guidingThread := fun _ l => l = true
    particularLaws := fun _ l => l = true
    seekOrder := fun _ l => l = true
    presuppose := fun _ l => l = true }

-- KU 5:179.19–26 and 5:180.5–16 distinguish the general account of
-- reflection from the special problem posed by the laws of nature.
theorem reflectionRange :
    let v := twoReflections
    J1 v () ∧ J2 v () ∧ A5 v () ∧ Q13 v () ∧ v.lawReflection () true ∧
    v.reflect () false ∧ ¬ v.presuppose () false :=
  ⟨fun _ h => h.2,fun _ h => h,⟨fun _ h => h.2,fun _ h => h⟩,fun _ h => h.2,⟨trivial,rfl⟩,trivial,Bool.noConfusion⟩

-- KU 5:239.24–33 and 5:290–291. The general entitlement is compatible
-- with failure to apply the shared conditions correctly in a particular case.
theorem applicationCanFail :
    let v := casesModel
    J3 v () ∧ J4 v () ∧ Q14 v () ∧ v.communicate () ∧ v.claimAssent () true ∧
    v.pureTaste () false ∧ ¬ v.correctSubsumption () false ∧ ¬ v.claimAssent () false :=
  ⟨fun _ => trivial,fun _ _ _ h => h,fun _ _ h _ => h,trivial,rfl,trivial,
    Bool.noConfusion,Bool.noConfusion⟩

def ground : Substrate Cases :=
  ⟨Bool,id,fun _ => True,fun _ => True,fun b e => b = e⟩

-- KU 5:195–196. There are two realized pairs. Each inquiry retains its
-- own reference. The hypotheses cannot authorize crossing the pairs.
theorem transitionRange :
    let v := casesModel
    Q07 v () ∧ Q13 v () ∧ Passage v () ground ∧ Q16 v () ∧
    v.transition () true true ∧ v.transition () false false ∧
    (∀ l, v.lawReflection () l) ∧ (∀ e, v.finalAim () e) ∧
    ¬ v.transition () true false ∧ ¬ v.transition () false true := by
  have q7 : Q07 casesModel () := ⟨rfl,rfl⟩
  have q13 : Q13 casesModel () := fun _ _ => trivial
  have passage : Passage casesModel () ground :=
    ⟨fun _ _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ => trivial,
     fun _ _ rel _ _ => rel,fun _ _ _ _ h => h⟩
  exact ⟨q7,q13,passage,Critiques.transition q7 q13 passage,rfl,rfl,
    fun _ => ⟨trivial,trivial⟩,fun _ => trivial,Bool.noConfusion,Bool.noConfusion⟩

-- KU §§22 and 38, AA 5:239.20–33 and 289.30–291.13.
-- Fix the subject and every field except the scope of the entitlement.
def withClaims (v : Model D) (allowed : D.Taste → Prop) : Model D :=
  { v with claimAssent := fun _ => allowed }

-- Which judgments must be covered by every extension satisfying J4?
-- With communication and J3 in force, the minimum is exactly the pure,
-- correctly subsumed cases. This quantifies over readings of one predicate.
theorem assentForced (j3 : J3 m s) (comm : m.communicate s) (t : D.Taste) :
    (∀ allowed, J4 (withClaims m allowed) s → allowed t) ↔
      m.pureTaste s t ∧ m.correctSubsumption s t := by
  constructor
  · intro every
    exact every (fun u => m.pureTaste s u ∧ m.correctSubsumption s u)
      (fun _ _ pure correct => ⟨pure,correct⟩)
  · intro applicable allowed j4
    exact j4 t (j3 comm) applicable.1 applicable.2

-- applicationCanFail above supplies the two inputs (true and false).
-- Adding the second case changes no fact about subsumption. Both readings
-- still meet J4 and Q14, so reversing J4 would add a substantive condition.
theorem assentNotCertificate (j3 : J3 m s) (comm : m.communicate s)
    (t u : D.Taste) (ok : m.pureTaste s t ∧ m.correctSubsumption s t)
    (err : m.pureTaste s u ∧ ¬ m.correctSubsumption s u) :
    let applies := fun v => m.pureTaste s v ∧ m.correctSubsumption s v
    let narrow := withClaims m applies
    let broad := withClaims m (fun v => applies v ∨ v = u)
    J4 narrow s ∧ Q14 narrow s ∧ J4 broad s ∧ Q14 broad s ∧
    narrow.claimAssent s t ∧ broad.claimAssent s t ∧
    ¬ narrow.claimAssent s u ∧ broad.claimAssent s u ∧
    broad.commonPowers s ∧ broad.pureTaste s u ∧ ¬ broad.correctSubsumption s u := by
  let applies := fun v => m.pureTaste s v ∧ m.correctSubsumption s v
  let narrow := withClaims m applies
  let broad := withClaims m (fun v => applies v ∨ v = u)
  have jn : J4 narrow s := fun _ _ pure correct => ⟨pure,correct⟩
  have jb : J4 broad s := fun _ _ pure correct => .inl ⟨pure,correct⟩
  exact ⟨jn,Critiques.taste (m := narrow) j3 jn,jb,Critiques.taste (m := broad) j3 jb,
    ok,.inl ok,fun h => err.2 h.2,.inr rfl,j3 comm,err.1,err.2⟩

-- KU §§65–66, AA 5:373.04–374.26, 375.17–376.14.
-- naturalEnd expresses a requirement on reflective judgment. Keep fixed
-- both part conditions and vary only which products receive that judgment.
def withEnds (v : Model D) (judge : D.Organism → Prop) : Model D :=
  { v with naturalEnd := fun _ => judge }

def withOrganized (v : Model D) (accepted : D.Organism → Prop) : Model D :=
  { v with organized := fun _ => accepted }

-- J5 is exactly what makes Q15 hold across every interpretation of
-- naturalEnd licensed by J6. The smallest such scope is a witness.
theorem roleOfJ5 :
    J5 m s ↔ ∀ judge, J6 (withEnds m judge) s → Q15 (withEnds m judge) s := by
  constructor
  · intro h judge j6
    exact Critiques.naturalEnd (m := withEnds m judge) h j6
  · intro all o ho
    exact all (fun x => m.wholeDepends s x ∧ m.reciprocal s x)
      (fun _ whole producing => ⟨whole,producing⟩) o ho

-- In the other direction fix the judgment and vary admission to the class
-- of organized products. The largest class consistent with J5 tests J6.
theorem roleOfJ6 :
    J6 m s ↔ ∀ accepted, J5 (withOrganized m accepted) s → Q15 (withOrganized m accepted) s := by
  constructor
  · intro h accepted j5
    exact Critiques.naturalEnd (m := withOrganized m accepted) j5 h
  · intro all o whole producing
    exact all (fun x => m.wholeDepends s x ∧ m.reciprocal s x)
      (fun _ h => h) o ⟨whole,producing⟩

-- The base Model has one product argument per predicate. This refinement
-- spells out one reading of those predicates. A contribution can be mediated
-- by other parts. No arrows from a designing mind are added to the product.
inductive Aspect where
  | existence | form

inductive Contribution where
  | motion | formation | connection

structure Parts (P : Type) where
  first : P
  second : P
  distinct : first ≠ second
  needsWhole : P → Aspect → Prop
  contributes : P → P → Contribution → Prop

def Parts.whole {P : Type} (r : Parts P) : Prop :=
  ∀ i k, r.needsWhole i k

def Parts.reciprocal {P : Type} (r : Parts P) : Prop :=
  ∀ i j, i ≠ j → r.contributes i j .formation ∧ r.contributes i j .connection

inductive Piece where
  | a | b | c

def completeParts : Parts Piece where
  first := .a
  second := .b
  distinct := by intro h; cases h
  needsWhole := fun _ _ => True
  contributes := fun i j _ => i ≠ j

-- AA 5:374.09–15. The clock is a comparison outside the domain of
-- organized natural products. Even granting a design-relative whole,
-- transmission of motion leaves the production of another wheel open.
def wheels : Parts Piece :=
  { completeParts with
    contributes := fun i j k => i = .a ∧ j = .b ∧ k = .motion }

theorem watchMotion :
    wheels.whole ∧ wheels.contributes .a .b .motion ∧
    ¬ wheels.contributes .a .b .formation ∧ ¬ wheels.reciprocal := by
  have absent : ¬ wheels.contributes .a .b .formation := by
    intro h
    cases h.2.2
  exact ⟨fun _ _ => trivial,⟨rfl,rfl,rfl⟩,absent,
    fun h => absent (h .a .b wheels.distinct).1⟩

-- The following losses are tests of the reconstruction. Neither describes
-- an observed organism. In each test the reference product remains fully
-- organized and is judged as a natural end.
inductive ProductCase where
  | reference | test

abbrev ProductSorts : Sorts := { Cuts.D with Organism := ProductCase }

def profile (other : Parts Piece) : ProductCase → Parts Piece
  | .reference => completeParts
  | .test => other

def pairedProducts (other : Parts Piece) : Model ProductSorts :=
  { Cuts.v true true true with
    organized := fun _ _ => True
    wholeDepends := fun _ o => (profile other o).whole
    reciprocal := fun _ o => (profile other o).reciprocal
    naturalEnd := fun _ o => o = .reference }

def positiveProduct (v : Model ProductSorts) : Prop :=
  v.organized () .reference ∧ v.wholeDepends () .reference ∧
  v.reciprocal () .reference ∧ v.naturalEnd () .reference

-- One missing contribution to the connection of parts. All contributions
-- to formation remain, and every part still depends on the whole.
def missingConnection : Parts Piece :=
  { completeParts with
    contributes := fun i j k =>
      i ≠ j ∧ ¬ (i = .c ∧ j = .a ∧ k = .connection) }

theorem connectionGap :
    let v := pairedProducts missingConnection
    positiveProduct v ∧ J6 v () ∧ (∀ o, v.organized () o → v.wholeDepends () o) ∧
    (∀ i j, i ≠ j → missingConnection.contributes i j .formation) ∧
    v.organized () .test ∧ ¬ v.reciprocal () .test ∧ ¬ J5 v () ∧ ¬ Q15 v () := by
  have gap : ¬ missingConnection.reciprocal := by
    intro h
    have step := h .c .a (by intro eq; cases eq)
    exact step.2.2 ⟨rfl,rfl,rfl⟩
  refine ⟨⟨trivial,fun _ _ => trivial,fun _ _ d => ⟨d,d⟩,rfl⟩,?_,
    (fun o _ _ _ => by cases o <;> trivial),?_,trivial,gap,fun j => gap (j .test trivial).2,?_⟩
  · intro o _ h
    cases o with
    | reference => rfl
    | test => exact False.elim (gap h)
  · intro i j d
    exact ⟨d,fun h => by cases h.2.2⟩
  · intro q
    have impossible : ProductCase.test = .reference := q .test trivial
    cases impossible

-- The dependence of c's form on the whole is absent. Its existence still
-- depends on the whole and all productive contributions remain in place.
def missingDependence : Parts Piece :=
  { completeParts with needsWhole := fun i k => ¬ (i = .c ∧ k = .form) }

theorem dependenceGap :
    let v := pairedProducts missingDependence
    positiveProduct v ∧ J6 v () ∧ (∀ o, v.organized () o → v.reciprocal () o) ∧
    (∀ i, missingDependence.needsWhole i .existence) ∧
    v.organized () .test ∧ ¬ v.wholeDepends () .test ∧ ¬ J5 v () ∧ ¬ Q15 v () := by
  have gap : ¬ missingDependence.whole := fun h => h .c .form ⟨rfl,rfl⟩
  refine ⟨⟨trivial,fun _ _ => trivial,fun _ _ d => ⟨d,d⟩,rfl⟩,?_,?_,
    (fun _ h => by cases h.2),trivial,gap,fun j => gap (j .test trivial).1,?_⟩
  · intro o h _
    cases o with
    | reference => rfl
    | test => exact False.elim (gap h)
  · intro o _ i j d
    cases o <;> exact ⟨d,d⟩
  · intro q
    have impossible : ProductCase.test = .reference := q .test trivial
    cases impossible

-- Leave both profiles complete. A judgment restricted to the first product
-- satisfies J5 but fails J6. Extending it to everything meeting the two
-- conditions restores Q15 without changing a single part relation.
theorem reflectiveStep :
    let v := pairedProducts completeParts
    let w := withEnds v (fun o => v.wholeDepends () o ∧ v.reciprocal () o)
    positiveProduct v ∧ J5 v () ∧ v.organized () .test ∧ ¬ J6 v () ∧ ¬ Q15 v () ∧
    J5 w () ∧ J6 w () ∧ Q15 w () ∧ w.naturalEnd () .test := by
  let v := pairedProducts completeParts
  let w := withEnds v (fun o => v.wholeDepends () o ∧ v.reciprocal () o)
  have j5 : J5 v () := by
    intro o _
    cases o <;> exact ⟨fun _ _ => trivial,fun _ _ d => ⟨d,d⟩⟩
  have missed : ¬ Q15 v () := by
    intro q
    have impossible : ProductCase.test = .reference := q .test trivial
    cases impossible
  have j6 : J6 w () := fun _ a b => ⟨a,b⟩
  have q : Q15 w () := Critiques.naturalEnd (m := w) j5 j6
  exact ⟨⟨trivial,(j5 .reference trivial).1,(j5 .reference trivial).2,rfl⟩,
    j5,trivial,fun h => missed (Critiques.naturalEnd j5 h),missed,j5,j6,q,q .test trivial⟩

end KantScope
