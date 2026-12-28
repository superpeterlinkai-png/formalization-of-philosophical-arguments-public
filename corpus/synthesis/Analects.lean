import chapters.Analects

namespace Synthesis.Analects
open Roundtrip.Analects

/- The two occurrences of 其餘 in 2.18 have different domains. -/
def Remainder {X : Type} (encountered setAside careful : X → Prop) :=
  ∀ x, encountered x ∧ ¬ setAside x → careful x

theorem scopeOfCare {X : Type} (encountered setAside careful : X → Prop) :
    Remainder encountered setAside careful ↔
    ¬ ∃ x, encountered x ∧ ¬ setAside x ∧ ¬ careful x := by
  constructor
  · rintro h ⟨x,u,v,w⟩
    exact w (h x ⟨u,v⟩)
  · intro h x hx
    exact Classical.byContradiction fun bad => h ⟨x,hx.1,hx.2,bad⟩

theorem zizhangInstruction {X : Type} (hear doubt speak see risk act : X → Prop)
    (heard seen blameRare regretRare emolument : Prop)
    (speech : heard → (∀ x, hear x → ¬ doubt x → speak x) → blameRare)
    (deed : seen → (∀ x, see x → ¬ risk x → act x) → regretRare)
    (together : blameRare → regretRare → emolument) (h : heard) (s : seen)
    (hs : ¬ ∃ x, hear x ∧ ¬ doubt x ∧ ¬ speak x)
    (ha : ¬ ∃ x, see x ∧ ¬ risk x ∧ ¬ act x) :
    blameRare ∧ regretRare ∧ emolument :=
  whatRemainsOfHearingAndSeeing X hear doubt speak see risk act heard seen blameRare
    regretRare emolument speech deed together h s
    ((scopeOfCare _ _ _).mpr hs) ((scopeOfCare _ _ _).mpr ha)

/- In 12.1 the injunction and acting on it are two distinct premises. -/
theorem respectingTheBan {C : Type} (offence prohibited done : C → Prop)
    (injunction : ∀ c, offence c → prohibited c)
    (kept : ∀ c, prohibited c → ¬ done c) :
    ¬ ∃ c, offence c ∧ done c := by
  rintro ⟨c,bad,did⟩
  exact kept c (injunction c bad) did

theorem fourPractices {X : Type} (against forbid act : Fin 4 → X → Prop)
    (rule : ∀ i x, against i x → forbid i x)
    (kept : ∀ i x, forbid i x → ¬ act i x) :
    ∀ i x, act i x → ¬ against i x := by
  intro i x did bad
  exact respectingTheBan (against i) (forbid i) (act i) (rule i) (kept i) ⟨x,bad,did⟩

theorem toAnother {P X : Type} (a : P) (unwanted : X → Prop) (forbid act : P → X → Prop)
    (rule : ∀ b x, b ≠ a → unwanted x → forbid b x)
    (kept : ∀ b x, forbid b x → ¬ act b x) :
    ¬ ∃ b x, b ≠ a ∧ unwanted x ∧ act b x := by
  rintro ⟨b,x,other,h,did⟩
  exact respectingTheBan unwanted (forbid b) (act b)
    (fun y => rule b y other) (kept b) ⟨x,h,did⟩

/- Analects 13.3. Each conditional is local to the reply to Zilu. -/
variable {N W A L P D : Prop}

theorem speechAndAffairs (word : ¬ N → ¬ W) (work : ¬ W → ¬ A) :
    ¬ N → ¬ W ∧ ¬ A := fun n => ⟨word n,work (word n)⟩

theorem ritesAndPenalties (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L) (penalty : ¬ L → ¬ P) :
    ¬ N → ¬ A ∧ ¬ L ∧ ¬ P := by
  intro n
  have failed := (speechAndAffairs word work n).2
  exact ⟨failed, rites failed, penalty (rites failed)⟩

theorem peopleAtALoss (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L) (penalty : ¬ L → ¬ P) (people : ¬ P → D) :
    ¬ N → D := fun n => people (ritesAndPenalties word work rites penalty n).2.2

theorem indispensableNames (word : ¬ N → ¬ W) (work : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L) (penalty : ¬ L → ¬ P) (people : ¬ P → D) :
    ¬ D → N := by
  intro ok
  exact Classical.byContradiction fun bad => ok (peopleAtALoss word work rites penalty people bad)

theorem namedAndPracticable {X : Type} (named sayable said feasible : X → Prop)
    (speak : ∀ x, named x → sayable x)
    (doable : ∀ x, said x → feasible x) :
    ∀ x, named x → sayable x ∧ (said x → feasible x) :=
  fun x h => ⟨speak x h,doable x⟩

theorem forLife {Person X T : Type} (a : Person)
    (unwanted : T → X → Prop) (forbid act : T → Person → X → Prop)
    (rule : ∀ t b x, b ≠ a → unwanted t x → forbid t b x)
    (kept : ∀ t b x, forbid t b x → ¬ act t b x) :
    ¬ ∃ t b x, b ≠ a ∧ unwanted t x ∧ act t b x := by
  rintro ⟨t,h⟩
  exact toAnother a (unwanted t) (forbid t) (act t) (rule t) (kept t) h

theorem fatherAndSon {Poetry Study Speak Stand : Prop}
    (poems : ¬ Poetry → ¬ Speak) (rites : ¬ Study → ¬ Stand) :
    (Speak → Poetry) ∧ (Stand → Study) :=
  let h := courtInstruction Poetry Study Speak Stand poems rites
  ⟨h.1,h.2.1⟩

theorem standing {Poetry Study Speak Stand Know : Prop}
    (poems : ¬ Poetry → ¬ Speak) (rites : ¬ Study → ¬ Stand)
    (knowledge : ¬ Know → ¬ Stand) :
    (Speak → Poetry) ∧ (Stand → Study ∧ Know) := by
  have h := fatherAndSon poems rites
  exact ⟨h.1,fun t => ⟨h.2 t,Classical.byContradiction fun n => knowledge n t⟩⟩

end Synthesis.Analects
