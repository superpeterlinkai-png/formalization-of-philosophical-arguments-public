import Article

/- Three idempotent operations, grouped according to the actual Task signature.
   States have two free bits. The third is determined by the chosen parity.
   Pair comparisons forget the distinguished initial state. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Parity
open KantActivity KantActivity.Rebuild KantTree KantTree.Root KantTree.Origin
abbrev S := Bool × Bool
inductive Axis where
  | t | p | r
  deriving DecidableEq
open Axis

def axis : Task Cuts.D → Axis
  | .rep _ _ => t
  | .incl | .decree => p
  | .start _ | .revise _ => r

def bit (q : Bool) (x : S) : Axis → Bool
  | t => x.1
  | p => x.2
  | r => (x.1 != x.2) != q

/-- If the tested bit is zero, flip it and its cyclic successor. -/
def step (q : Bool) (i : Axis) (x : S) : S :=
  if bit q x i then x else
    match i with
    | t => (!x.1,!x.2)
    | p => (x.1,!x.2)
    | r => (!x.1,x.2)

def swap (hidden : Axis) (x : S) : S :=
  match hidden with
  | t => (!x.1,x.2)
  | p => (x.1,!x.2)
  | r => x

theorem fixedBit (q : Bool) (i : Axis) (x : S) :
    step q i x = x ↔ bit q x i = true := by
  rcases x with ⟨a,b⟩
  cases q <;> cases i <;> cases a <;> cases b <;> decide

theorem idem (q : Bool) (i : Axis) (x : S) :
    step q i (step q i x) = step q i x := by
  rcases x with ⟨a,b⟩
  cases q <;> cases i <;> cases a <;> cases b <;> rfl

theorem involution (h : Axis) (x : S) : swap h (swap h x) = x := by
  rcases x with ⟨a,b⟩
  cases h <;> cases a <;> cases b <;> rfl

/-- For each omitted axis there is a bijection intertwining BOTH retained
    operations. The map depends on the omission. -/
theorem pairIso (h i : Axis) (x : S) (hi : i ≠ h) :
    bit false x i = bit true (swap h x) i ∧
    swap h (step false i x) = step true i (swap h x) := by
  rcases x with ⟨a,b⟩
  cases h <;> cases i <;> cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (hi rfl)

theorem pairWitness (q : Bool) (h : Axis) :
    ∃ x, ∀ i, i ≠ h → step q i x = x := by
  refine ⟨swap h (if q then swap h (true,true) else (true,true)), ?_⟩
  intro i hi
  cases q <;> cases h <;> cases i <;> first | rfl | exact False.elim (hi rfl)

theorem jointIff (q : Bool) : (∃ x, ∀ i, step q i x = x) ↔ q = true := by
  constructor
  · rintro ⟨⟨a,b⟩,hx⟩
    have ha : a = true := (fixedBit q t _).mp (hx t)
    have hb : b = true := (fixedBit q p _).mp (hx p)
    subst a; subst b
    have e := (fixedBit q r _).mp (hx r)
    cases q <;> exact e
  · rintro rfl
    exact ⟨(true,true),by intro i; cases i <;> rfl⟩

/-- One map cannot even preserve all three observations at one point. -/
theorem noMatch (x y : S) : ¬ (∀ i, bit false x i = bit true y i) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  intro e
  have u : a = c := e t
  have v : b = d := e p
  subst c; subst d
  have k := e r
  cases a <;> cases b <;> cases k

def world (q : Bool) : System Cuts.D S :=
  ⟨(false,false),fun i => step q (axis i),fun _ => 0,fun _ => [1]⟩

theorem pairTasks (h : Axis) (i : Task Cuts.D) (x : S) (hi : axis i ≠ h) :
    swap h ((world false).act i x) = (world true).act i (swap h x) :=
  (pairIso h (axis i) x hi).2

theorem once (q : Bool) : Once (world q).act := fun i x => idem q (axis i) x

def grounds : Grounds S := ⟨fun _ => False,fun _ => False,fun _ => True⟩
def method : Method Cuts.D S :=
  ⟨fun _ _ => False,fun _ _ => False,fun _ _ => True,fun _ _ => True⟩
abbrev M := Cuts.v true true true
abbrev Z := Cuts.sub true true

theorem context (q : Bool) :
    Context (world q) M () id (Cuts.d true) grounds method Z := by
  have h := Cuts.background true true true
  exact ⟨⟨fun _ _ _ _ => rfl,h.t.d1,h.t.d2,h.t.d3,h.t.d4⟩,h.tm,
    ⟨fun _ f => False.elim f,fun _ f => False.elim f,fun _ => Or.inr trivial,
     fun _ _ _ _ _ => rfl,h.p.universal⟩,
    ⟨fun _ _ f => False.elim f,fun _ _ f => False.elim f,fun _ _ => Or.inr trivial,
     fun _ _ => Or.inr trivial,h.r.sys,fun _ _ _ _ _ => rfl⟩,
    h.cross,h.entry,h.more⟩

theorem holdsIff (q : Bool) (y : S) :
    Holds (world q).act (panel (world q) () ()) y ↔ ∀ i, step q i y = y := by
  constructor
  · intro e i
    cases i with
    | t => exact e (.rep () 0) (by simp [panel,reps,world])
    | p => exact e .incl (by simp [panel,reps,world])
    | r => exact e (.start ()) (by simp [panel,reps,world])
  · exact fun e i _ => e (axis i)

theorem sameData (q : Bool) :
    All21 M () ∧ (Cuts.d true).reciprocal () ∧
    M.expObj () () ∧ M.lawReflection () () ∧ M.finalAim () () ∧ M.concernsRealization () () () ∧
    (SharedPass (world q) M () id grounds method Z () () () ↔ q = true) := by
  refine ⟨Alternatives.genuineSeparation.1,rfl,trivial,⟨trivial,trivial⟩,trivial,trivial,?_⟩
  constructor
  · rintro ⟨y,h,_⟩
    exact (jointIff q).mp ⟨y,(holdsIff q y).mp h⟩
  · intro h
    obtain ⟨y,e⟩ := (jointIff q).mpr h
    exact growToPassage (context q) () () () trivial ⟨trivial,trivial⟩ trivial trivial y ((holdsIff q y).mpr e)

theorem extensionIff (q : Bool) :
    Uplus (fun y i => Fixed (world q).act i y) ↔ q = true := by
  constructor
  · intro h
    obtain ⟨y,_,hy,_⟩ := Activity.finiteFrom h (panel (world q) () ()) (false,false) trivial
    exact (jointIff q).mp ⟨y,(holdsIff q y).mp hy⟩
  · intro h
    obtain ⟨y,e⟩ := (jointIff q).mpr h
    exact fun _ _ i => ⟨y,trivial,e (axis i),fun j _ => e (axis j)⟩

/-- An independently fixed procedure can still lose a previous test in the
    positive model. Updating P at 001 yields 010 and loses R. -/
theorem losesR : ¬ Keep (world true).act := by
  intro h
  have e := h (.start ()) .incl (false,false) rfl
  cases e

end Parity
