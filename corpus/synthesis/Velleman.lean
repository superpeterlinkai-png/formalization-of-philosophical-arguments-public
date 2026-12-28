import systems.arguments.Velleman

namespace Synthesis.Velleman
open Read.Velleman
variable {A D M X : Type}

theorem direction (release directs represents : D → X → Prop) (d : D) (x : X)
    (toward : ∀ y, release d y → directs d y)
    (sat : release d x) (unpictured : ¬ represents d x) :
    directs d x ∧ ¬ (∀ y, directs d y → represents d y) := by
  have h := (aim release directs represents d x toward sat unpictured).1
  exact ⟨h,fun all => unpictured (all x h)⟩

-- One description of the conduct, with its end kept in view.
structure Account (A D : Type) where
  wants : D → Prop
  aware : D → Prop
  believesMeans : A → D → Prop
  frames : A → D → Prop
  accepts : A → D → Prop
  tends : A → D → Prop
  movedBy : A → D → Prop
  succeeds : A → D → Prop
  doing : A → D → Prop
  warranted : A → D → Prop

variable (r : Account A D) {a : A} {e : D}

def Candidate (a : A) (e : D) :=
  r.aware e ∧ r.believesMeans a e ∧ r.frames a e

def Realized (a : A) (e : D) :=
  r.accepts a e ∧ r.movedBy a e ∧ r.doing a e

-- The directive description and its practical use are restricted to
-- this action and end (pp. 182–185), not every pair of means and ends.
def Framing (a : A) (e : D) :=
  r.aware e ∧ r.believesMeans a e ∧
    (r.aware e → r.believesMeans a e → r.frames a e)

theorem conception (h : Framing r a e) : Candidate r a e :=
  ⟨h.1,h.2.1,h.2.2 h.1 h.2.1⟩

-- Introduction to the second edition, pp. 4–5. The agent takes an
-- interest in the doings of a particular creature and recognizes
-- that creature as herself. The tendency need not issue in action.
structure Inquiry (r : Account A D) (a : A) (e : D) (M X : Type) where
  drive : M
  understanding : X
  release : M → X → Prop
  directs : M → X → Prop
  represents : M → X → Prop
  toward : ∀ y, release drive y → directs drive y
  relief : release drive understanding
  unpictured : ¬ represents drive understanding
  interest : Prop
  selfRecognition : Prop
  seeksUnderstandingOfActs : Prop
  interested : interest
  recognizes : selfRecognition
  focus : directs drive understanding → interest → seeksUnderstandingOfActs
  shortcut : seeksUnderstandingOfActs → selfRecognition → r.frames a e → r.tends a e

theorem incentive (h : Framing r a e) (i : Inquiry r a e M X) :
    Candidate r a e ∧ r.tends a e := by
  have aimOfDrive := (direction i.release i.directs i.represents i.drive i.understanding
    i.toward i.relief i.unpictured).1
  have seeks := i.focus aimOfDrive i.interested
  have c := conception r h
  exact ⟨c,i.shortcut seeks i.recognizes c.2.2⟩

def Guidance (a : A) (e : D) :=
  r.accepts a e ∧ (r.frames a e → r.accepts a e → r.movedBy a e) ∧
    r.succeeds a e ∧ (r.movedBy a e → r.succeeds a e → r.doing a e)

theorem directive (c : Candidate r a e) (g : Guidance r a e) :
    Realized r a e := by
  have cause := g.2.1 c.2.2 g.1
  exact ⟨g.1,cause,g.2.2.2 cause g.2.2.1⟩

-- The warrant comes from the tendency to make good the conception.
-- The fact that the action occurred is not a premise of that warrant.
theorem grasp (h : Framing r a e) (i : Inquiry r a e M X) (g : Guidance r a e)
    (warrant : r.tends a e → r.accepts a e → r.warranted a e) :
    Realized r a e ∧ r.warranted a e := by
  obtain ⟨c,t⟩ := incentive r h i
  exact ⟨directive r c g,warrant t g.1⟩

theorem bodilyMatch (reflex : r.wants e ∧ r.believesMeans a e ∧ r.doing a e)
    (unnoticed : ¬ r.aware e) :
    r.doing a e ∧ ¬ Candidate r a e :=
  ⟨reflex.2.2,fun c => unnoticed c.1⟩

theorem dependence (reason : D → Prop)
    (requiresRecognition : ∀ y, reason y → ∃ x, Candidate r x y) :
    ∀ y, reason y → r.aware y ∧ ∃ x, r.frames x y := by
  intro y h
  obtain ⟨x,aware,_,frame⟩ := requiresRecognition y h
  exact ⟨aware,x,frame⟩

theorem missingRecognition (reason : D → Prop)
    (requiresRecognition : ∀ y, reason y → ∃ x, Candidate r x y)
    (reflex : r.wants e ∧ r.believesMeans a e ∧ r.doing a e)
    (unnoticed : ¬ r.aware e) :
    r.doing a e ∧ ¬ Candidate r a e ∧ ¬reason e :=
  ⟨(bodilyMatch r reflex unnoticed).1,(bodilyMatch r reflex unnoticed).2,
    fun h => unnoticed (dependence r reason requiresRecognition e h).1⟩

theorem backing (best : M → Prop) (supports : M → M → Prop)
    (wins : (M → Prop) → Prop) (m d : M)
    (reason : best m) (responds : ∀ x, best x → supports d x)
    (weak : ¬wins (fun x => x = m))
    (enough : supports d m → wins (Backed m d)) :
    d ≠ m ∧ supports d m ∧ wins (Backed m d) := by
  have h := reinforcement best supports wins m d reason responds weak enough
  exact ⟨h.1,h.2.1,enough h.2.1⟩

theorem combination (best : M → Prop) (supports : M → M → Prop)
    (wins : (M → Prop) → Prop) (m d : M)
    (reason : best m) (responds : ∀ x, best x → supports d x)
    (weak : ¬wins (fun x => x = m))
    (enough : supports d m → wins (Backed m d)) :
    ∃ g, wins g ∧ g m ∧ ∃ x, g x ∧ x ≠ m := by
  obtain ⟨distinct,_,sufficient⟩ := backing best supports wins m d reason responds weak enough
  exact ⟨Backed m d,sufficient,.inl rfl,d,.inr rfl,distinct⟩

-- The application of a reason requires susceptibility. The relevant
-- inclination toward autonomy is attributed qua agent (pp. 185–186).
variable {P R : Type}
def Shares (agents : P → Prop) (susceptible : P → R → Prop) (y : R) :=
  ∀ b, agents b → susceptible b y

theorem allAgents (agents autonomy : P → Prop) (susceptible : P → R → Prop)
    (qua : ∀ b, agents b → autonomy b) (y : R)
    (sole : ∀ b, autonomy b → susceptible b y) :
    Shares agents susceptible y :=
  fun b h => sole b (qua b h)

theorem particularTemperament (agents autonomy temperament : P → Prop)
    (susceptible : P → R → Prop) (qua : ∀ b, agents b → autonomy b) (y : R)
    (sole : ∀ b, autonomy b → susceptible b y) :
    (∀ b, agents b → susceptible b y → temperament b) ↔
      (∀ b, agents b → temperament b) :=
  ⟨fun h b hb => h b hb (allAgents agents autonomy susceptible qua y sole b hb),
   fun h b hb _ => h b hb⟩

end Synthesis.Velleman
