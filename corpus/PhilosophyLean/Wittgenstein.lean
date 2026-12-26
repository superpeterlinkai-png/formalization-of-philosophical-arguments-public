/-!
# Wittgenstein, Logisch-philosophische Abhandlung 5.101–5.1311

In 5.131–5.1311 the notation can conceal a relation already present in
the forms of the premises. The vertical stroke means NOR. The following
tests compare truth-grounds under shared valuations. See LANGUAGE.md.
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

/-- The 1922 text of 5.12 (pp. 104–105) puts q's grounds inside p's. See notes/Tractatus.md on 1921.
Here the equivalence follows by unfolding the finite list definition. -/
theorem single_iff_inclusion (q p : Formula Atom) :
    Consequence [q] p ↔ ∀ v, Ground q v → Ground p v := by
  constructor
  · intro consequence v ground
    exact consequence v ⟨ground, trivial⟩
  · intro inclusion v common
    exact inclusion v common.1

/-- The first rewriting in 5.1311: (p|q)|(p|q) has the truth table of p ∨ q. -/
theorem nor_encodes_disjunction (p q : Formula Atom) (v : Atom → Bool) :
    eval v (.nor (.nor p q) (.nor p q)) = eval v (.disj p q) := by
  simp only [eval]
  cases eval v p <;> cases eval v q <;> rfl

/-- The second rewriting in 5.1311: p|p has the truth table of ¬p. -/
theorem nor_encodes_negation (p : Formula Atom) (v : Atom → Bool) :
    eval v (.nor p p) = eval v (.neg p) := by
  unfold eval
  cases eval v p <;> rfl

/-- The inference explicitly used by Wittgenstein at the start of 5.1311. -/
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

/-- 5.1311 rewrites both premises to display the connection. Here we check the inference after rewriting. -/
theorem syllogism_in_nor_notation (p q : Formula Atom) :
    Consequence [.nor (.nor p q) (.nor p q), .nor p p] q := by
  intro v common
  obtain ⟨first, second, _⟩ := common
  change eval v (.nor (.nor p q) (.nor p q)) = true at first
  change eval v (.nor p p) = true at second
  rw [nor_encodes_disjunction] at first
  rw [nor_encodes_negation] at second
  exact disjunctive_syllogism p q v ⟨first, second, trivial⟩

inductive ExampleAtom where
  | p
  | q

/-- A check added by the editor: remove ¬p, take p=true and q=false. -/
theorem dropping_negation_fails :
    ¬ Consequence [.disj (.atom ExampleAtom.p) (.atom ExampleAtom.q)]
        (.atom ExampleAtom.q) := by
  intro consequence
  let v : ExampleAtom → Bool
    | .p => true
    | .q => false
  have impossible : false = true := consequence v ⟨rfl, trivial⟩
  contradiction

end PhilosophyLean.Wittgenstein
