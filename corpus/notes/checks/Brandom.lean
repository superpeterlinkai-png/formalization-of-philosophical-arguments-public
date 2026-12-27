import PhilosophyLean.Brandom

/-!
# Belief revision and the continued use of a material inference
Brandom, From Empiricism to Expressivism, pp. 164–166 and n. 18.
The tables use changesByInference from the base proofs. The update
semantics and its six edits are a reconstruction for this passage.
-/

namespace Recheck.Brandom

open PhilosophyLean.Brandom.Updating

variable {S E : Type}

/-- The state reached after acting on the edits, in list order. -/
def run (step : S → E → S) : S → List E → S
  | s, [] => s
  | s, e :: es => run step (step s e) es

/-- Consult the list as it stands immediately before each edit. -/
def passes (step : S → E → S) (clear : S → E → Prop) : S → List E → Prop
  | _, [] => True
  | s, e :: es => clear s e ∧ passes step clear (step s e) es

/-- A reason remains available after every initial segment, including
    the empty segment and the entire sequence. -/
def throughout (step : S → E → S) (ok : S → Prop) (s : S) (es : List E) :=
  ∀ p q, es = p ++ q → ok (run step s p)

theorem throughoutCons (step : S → E → S) (ok : S → Prop)
    (s : S) (e : E) (es : List E) :
    throughout step ok s (e :: es) ↔ ok s ∧ throughout step ok (step s e) es := by
  constructor
  · intro h
    exact ⟨h [] (e :: es) rfl, fun p q eq =>
      h (e :: p) q (congrArg (List.cons e) eq)⟩
  · rintro ⟨now,later⟩ (_ | ⟨a,p⟩) q eq
    · exact now
    · change e :: es = a :: (p ++ q) at eq
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      exact later p q tail

/-- An overcautious table may ask to review a good inference.
    For preservation along all finite sequences, ruling out missed
    defeats at each individual step is necessary and sufficient. -/
theorem safePaths (step : S → E → S) (ok : S → Prop) (clear : S → E → Prop) :
    (∀ s e, ok s → clear s e → ok (step s e)) ↔
    ∀ s es, ok s → passes step clear s es → throughout step ok s es := by
  constructor
  · intro h s es
    induction es generalizing s with
    | nil =>
      intro hs _ p q eq
      cases p with
      | nil => exact hs
      | cons => cases eq
    | cons e es ih =>
      rintro hs ⟨head,tail⟩
      exact (throughoutCons ..).mpr ⟨hs, ih _ (h s e hs head) tail⟩
  · intro h s e hs clearE
    exact h s [e] hs ⟨clearE,trivial⟩ [e] [] rfl

/-- If each entry also rules out false alarms, passing the successive
    table lookups is equivalent to preserving the reason throughout. -/
theorem exactPaths (step : S → E → S) (ok : S → Prop) (clear : S → E → Prop)
    (one : ∀ s e, ok s → (clear s e ↔ ok (step s e))) (s : S) (es : List E)
    (initial : ok s) :
    passes step clear s es ↔ throughout step ok s es := by
  constructor
  · exact (safePaths step ok clear).mp (fun t e ht => (one t e ht).mp) s es initial
  · induction es generalizing s with
    | nil => exact fun _ => trivial
    | cons e es ih =>
      intro intact
      have tail := ((throughoutCons ..).mp intact).2
      have h : ok (step s e) := tail [] es rfl
      exact ⟨(one s e initial).mpr h,ih _ h tail⟩

/-- These fields record premises currently relied on. Removing an
    entry merely stops relying on it. -/
structure Background where
  field : Bool
  cage : Bool
  lowOxygen : Bool
deriving DecidableEq

inductive Edit where
  | addField | addCage | addLow
  | dropField | dropCage | dropLow
deriving DecidableEq

open Edit

def change (s : Background) : Edit → Background
  | addField => { s with field := true }
  | addCage => { s with cage := true }
  | addLow => { s with lowOxygen := true }
  | dropField => { s with field := false }
  | dropCage => { s with cage := false }
  | dropLow => { s with lowOxygen := false }

/-- The dry, well-made match has been struck. This is a rule about
    relying on an inference in the example, not a law of physics. -/
def usable (s : Background) : Prop :=
  s.lowOxygen = false ∧ (s.field = false ∨ s.cage = true)

def edits : List Edit := [addField,addCage,addLow,dropField,dropCage,dropLow]

/-- There is one inference, represented by (). The rule for listing
    it as a candidate inspects the edit and the old premises. -/
def candidates (s : Background) : Edit → List Unit
  | addField => if s.cage then [] else [()]
  | dropCage => if s.field then [()] else []
  | addLow => [()]
  | _ => []

def cleared (s : Background) (e : Edit) :=
  e ∈ retain (candidates s) edits ()

/-- For the six allowed edits the table is exact where the inference
    is in use. The proof uses the retention clause in changesByInference. -/
theorem listCriterion (s : Background) (e : Edit) (already : usable s) :
    cleared s e ↔ usable (change s e) := by
  unfold cleared
  rw [(changesByInference Unit Edit inferInstance (candidates s) edits () e).2.1]
  obtain ⟨f,c,o⟩ := s
  cases f <;> cases c <;> cases o <;> cases e <;>
    simp [usable,edits,candidates,change] at already ⊢

theorem pathCriterion (s : Background) (es : List Edit) (already : usable s) :
    passes change cleared s es ↔ throughout change usable s es :=
  exactPaths change usable cleared listCriterion s es already

def basic : Background := ⟨false,false,false⟩
def protectedNow := change basic addCage
def protectedField := change protectedNow addField

/-- The first three revisions are the order of the provisos on
    p. 164. The alternative last revision is the withdrawal on p. 165. -/
theorem sequence :
    usable basic ∧ ¬usable (change basic addField) ∧
    usable (run change basic [addField,addCage]) ∧
    ¬usable (run change basic [addField,addCage,addLow]) ∧
    ¬usable (run change basic [addField,addCage,dropCage]) := by
  simp [basic,run,change,usable]

/-- In the initial background each change on its own is harmless.
    The procedure that keeps reusing the initial list misses a loss. -/
theorem frozen :
    usable protectedNow ∧
    (∀ e ∈ [addField,dropCage], cleared protectedNow e) ∧
    ¬cleared protectedField dropCage ∧
    ¬usable (run change protectedNow [addField,dropCage]) := by
  have h : usable protectedNow := by simp [usable,protectedNow,basic,change]
  have h' : usable protectedField := by
    simp [usable,protectedField,protectedNow,basic,change]
  refine ⟨h,?_,?_,?_⟩
  · intro e he
    rw [listCriterion _ _ h]
    simp at he
    rcases he with rfl | rfl <;> simp [usable,protectedNow,basic,change]
  · rw [listCriterion _ _ h']
    simp [usable,protectedField,protectedNow,basic,change]
  · simp [run,usable,protectedNow,basic,change]

/-- Two histories reach the same beliefs. Only the history with the
    cage premise first leaves the inference available at every stage. -/
theorem order :
    run change basic [addCage,addField] = run change basic [addField,addCage] ∧
    throughout change usable basic [addCage,addField] ∧
    ¬throughout change usable basic [addField,addCage] := by
  refine ⟨rfl,?_,?_⟩
  · rw [← pathCriterion _ _ sequence.1]
    exact ⟨by unfold cleared; decide,by unfold cleared; decide,trivial⟩
  · intro h
    exact sequence.2.1 (h [addField] [addCage] rfl)

end Recheck.Brandom
