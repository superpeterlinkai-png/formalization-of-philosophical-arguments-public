/-!
# Wittgenstein, Logisch-philosophische Abhandlung 5.101–5.1311

The truth-grounds of a proposition are the possibilities at which it is true.
At 5.1311 the vertical stroke signifies neither ... nor. The same two premises
are written first with disjunction and negation, then with this one operation.
For the wording of 5.12 see notes/Tractatus.md.
-/

namespace PhilosophyLean.Wittgenstein

inductive Formula (Atom : Type) where
  | atom (name : Atom)
  | neg (p : Formula Atom)
  | disj (p q : Formula Atom)
  | nor (p q : Formula Atom)

variable {Atom : Type}

def eval (v : Atom → Bool) : Formula Atom → Bool
  | .atom a => v a
  | .neg p => !(eval v p)
  | .disj p q => eval v p || eval v q
  | .nor p q => !(eval v p || eval v q)

/-- 5.101 calls the truth-possibilities that make the proposition true its truth-grounds. -/
def Ground (p : Formula Atom) (v : Atom → Bool) : Prop :=
  eval v p = true

/-- A valuation shared by all truth-ground sets in a finite list (5.11). -/
def CommonGround : List (Formula Atom) → (Atom → Bool) → Prop
  | [], _ => True
  | p :: rest, v => Ground p v ∧ CommonGround rest v

/-- In 5.11 every ground shared by the premises also makes the conclusion true. -/
def Consequence (premises : List (Formula Atom)) (conclusion : Formula Atom) : Prop :=
  ∀ v, CommonGround premises v → Ground conclusion v

/-- 5.12, 5.11, 5.121, 1922 pp. 104–105 compared with 1921 p. 229. In the order of mention in
5.12 the second proposition is q and the first p. We follow the 1922 text. The biconditional
unpacks the definition of consequence at 5.11 for a list of length one. -/
theorem single_iff_inclusion (q p : Formula Atom) :
    Consequence [q] p ↔ ∀ v, Ground q v → Ground p v := by
  constructor
  · intro consequence v ground
    exact consequence v ⟨ground, trivial⟩
  · intro inclusion v common
    exact inclusion v common.1

/-- 5.1311, 5.13–5.131, 5.101. The centre stroke in the first rewriting at 5.1311 takes two
copies of the same expression for neither p nor q. -/
theorem nor_encodes_disjunction (p q : Formula Atom) (v : Atom → Bool) :
    eval v (.nor (.nor p q) (.nor p q)) = eval v (.disj p q) := by
  simp only [eval]
  cases eval v p <;> cases eval v q <;> rfl

/-- 5.1311, 5.101. Taking p twice gives the second premise of the example in the common
notation. -/
theorem nor_encodes_negation (p : Formula Atom) (v : Atom → Bool) :
    eval v (.nor p p) = eval v (.neg p) := by
  unfold eval
  cases eval v p <;> rfl

/-- 5.1311, 5.11. Every valuation shared by the two premises must make q true. This is the
inference stated at the beginning of 5.1311. -/
theorem disjunctive_syllogism (p q : Formula Atom) :
    Consequence [.disj p q, .neg p] q := by
  intro v common
  obtain ⟨disjunction, negation, _⟩ := common
  change (eval v p || eval v q) = true at disjunction
  change (!(eval v p)) = true at negation
  change eval v q = true
  cases hp : eval v p with
  | false =>
    rw [hp] at disjunction
    exact disjunction
  | true =>
    rw [hp] at negation
    contradiction

/-- 5.1311, 5.131. Apply 3191 and 3192 at a common ground and use the given inference. This
demonstrates the preservation of consequence through the change of notation. -/
theorem syllogism_in_nor_notation (p q : Formula Atom) :
    Consequence [.nor (.nor p q) (.nor p q), .nor p p] q := by
  intro v common
  obtain ⟨first, second, _⟩ := common
  change eval v (.nor (.nor p q) (.nor p q)) = true at first
  change eval v (.nor p p) = true at second
  rw [nor_encodes_disjunction] at first
  rw [nor_encodes_negation] at second
  exact disjunctive_syllogism p q v ⟨first, second, trivial⟩

/-- 5.1311, 5.11, 5.101. The two occurrences of p in the second premise require p to be false.
Under that restriction the first premise has the value of q. This gives both directions
directly from the stroke notation. -/
theorem grounds_in_stroke_notation :
    ∀ (A : Type) (p q : (Formula A)) (w : A → Bool), (CommonGround ((Formula.nor ((Formula.nor p
      q)) ((Formula.nor p q))) :: (Formula.nor p p) :: []) w) ↔ ¬Ground p w ∧ (Ground q w) := by
  intro A p q w
  simp only [CommonGround,Ground,eval]
  cases eval w p <;> cases eval w q <;> decide

end PhilosophyLean.Wittgenstein
