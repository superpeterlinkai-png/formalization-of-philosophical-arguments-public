import PhilosophyLean.LanguageConstruction

namespace Synthesis.Wittgenstein
open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus PhilosophyLean.TractatusOperations

variable {S O : Type} (name : S → O)
abbrev Sentence (S : Type) := Formula (S × S)
abbrev Row (S : Type) := S × S → Bool

def project (p : Sentence S) : Sentence O :=
  plug (fun s => .atom (pairMap name s)) p

def row (w : Row O) : Row S := fun s => w (pairMap name s)
def coherent (v : Row S) :=
  ∀ s t, pairMap name s = pairMap name t → v s = v t

theorem elementary (s : S × S) (w : Row O) :
    eval w (project name (.atom s)) = row name w s := rfl

theorem comparison (s : S × S) : Bipolar (project name (.atom s)) := by
  constructor
  · exact ⟨fun _ => true,elementary name s _⟩
  · refine ⟨fun _ => false,?_⟩
    unfold Ground
    rw [elementary]
    exact Bool.false_ne_true

theorem realizable (v : Row S) :
    (∃ w, ∀ s, eval w (project name (.atom s)) = v s) ↔ coherent name v := by
  constructor
  · rintro ⟨w,h⟩ s t eq
    rw [← h s,← h t,elementary,elementary]
    exact congrArg w eq
  · intro agree
    letI := Classical.propDecidable
    let w : Row O := fun a => decide (∃ s, pairMap name s = a ∧ v s = true)
    refine ⟨w,fun s => ?_⟩
    rw [elementary]
    change decide (∃ t, pairMap name t = pairMap name s ∧ v t = true) = v s
    cases h : v s with
    | true => exact decide_eq_true ⟨s,rfl,h⟩
    | false =>
      apply decide_eq_false
      rintro ⟨t,e,k⟩
      exact Bool.false_ne_true (h.symm.trans ((agree _ _ e.symm).trans k))

theorem truthFunction (p : Sentence S) (w : Row O) :
    eval w (project name p) = eval (row name w) p := by
  unfold project
  rw [plugTruth]
  rfl

theorem commonDenial [DecidableEq (S × S)] (first : S × S)
    (items : List (S × S)) (all : ∀ i, i ∈ items) (f : Row S → Bool) :
    ∃ t : NTree (S × S), ∀ w, eval w (project name (readN t)) = f (row name w) := by
  obtain ⟨t,h⟩ := everyFiniteTruthFunction first items all f
  exact ⟨t,fun w => (truthFunction name _ _).trans (h _)⟩

theorem includedGrounds (p q : Sentence S) :
    Consequence [project name p] (project name q) ↔
    ∀ v, coherent name v → Ground p v → Ground q v := by
  rw [single_iff_inclusion]
  constructor
  · intro h v ok hp
    obtain ⟨w,hw⟩ := (realizable name v).mpr ok
    have e : row name w = v := funext (fun s => (elementary name s w).symm.trans (hw s))
    subst v
    unfold Ground at *
    rw [← truthFunction name q w]
    exact h w ((truthFunction name p w).trans hp)
  · intro h w hp
    unfold Ground at *
    rw [truthFunction] at hp ⊢
    exact h _ ((realizable name _).mp ⟨w,fun s => elementary name s w⟩) hp

theorem excludedRows (p q : Sentence S) :
    Consequence [project name p] (project name q) ↔
    ∀ v, coherent name v → ¬ Ground q v → ¬ Ground p v := by
  rw [includedGrounds]
  exact ⟨fun h v hv hq hp => hq (h v hv hp),
    fun h v hv hp => Classical.byContradiction (fun hq => h v hv hq hp)⟩

theorem showsByTautology (p q : Sentence S) :
    Valid (project name (.disj (.neg p) q)) ↔
    ∀ v, coherent name v → ¬ Ground q v → ¬ Ground p v := by
  rw [← excludedRows,consequenceAsTautology]
  rfl

theorem inferenceInTheSign (p q : Sentence S) :
    Valid (project name (.disj (.neg (both (.disj p q) (.neg p))) q)) := by
  apply (showsByTautology name _ _).mpr
  intro v _ nq hp
  have facts := (bothGround _ _ _).mp hp
  exact nq (disjunctive_syllogism p q v ⟨facts.1,facts.2,trivial⟩)

theorem drawADistinction (p : Sentence S) :
    Bipolar (project name p) ↔
    ∃ v u, coherent name v ∧ coherent name u ∧ Ground p v ∧ ¬ Ground p u := by
  have matchRow (w : Row O) : coherent name (row name w) :=
    (realizable name _).mp ⟨w,fun s => elementary name s w⟩
  constructor
  · rintro ⟨⟨w,hw⟩,⟨u,hu⟩⟩
    refine ⟨_,_,matchRow w,matchRow u,?_,?_⟩
    · exact (truthFunction name p w).symm.trans hw
    · exact fun h => hu ((truthFunction name p u).trans h)
  · rintro ⟨v,u,hv,hu,a,b⟩
    obtain ⟨w,pw⟩ := (realizable name v).mpr hv
    obtain ⟨z,pz⟩ := (realizable name u).mpr hu
    have ew : row name w = v := funext pw
    have ez : row name z = u := funext pz
    subst v
    subst u
    exact ⟨⟨w,(truthFunction name p w).trans a⟩,⟨z,fun h => b ((truthFunction name p z).symm.trans h)⟩⟩

theorem invariantCondition (H : Row S → Prop)
    (indifferent : ∀ v u, coherent name v → coherent name u → (H v ↔ H u)) :
    ¬ ∃ p, Bipolar (project name p) ∧ ∀ v, coherent name v → (Ground p v ↔ H v) := by
  rintro ⟨p,hp,states⟩
  obtain ⟨v,u,hv,hu,a,b⟩ := (drawADistinction name p).mp hp
  exact b ((states u hu).mpr ((indifferent v u hv hu).mp ((states v hv).mp a)))

end Synthesis.Wittgenstein
