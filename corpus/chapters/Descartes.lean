/-!
Descartes. A local reconstruction of the six Meditations with parallels
from the Discourse and the Principles. Types range over candidates.
Being a term does not entail actual existence. Repeated types have local scope.
Each auxiliary condition on a comparison, cause or warrant is explicit.
-/
namespace Roundtrip.Descartes

-- The four rules. A finite rank is a reconstruction of the proposed ordering.
theorem orderedReview {Q : Type} (part solved : Q → Prop) (rank : Q → Nat)
    (step : ∀ q, part q → (∀ r, part r → rank r < rank q → solved r) → solved q)
    (n : Nat) : ∀ q, part q → rank q ≤ n → solved q := by
  induction n with
  | zero =>
    intro q hq h
    apply step q hq
    intro r _ lt
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt h))
  | succ n ih =>
    intro q hq h
    apply step q hq
    intro r hr lt
    exact ih r hr (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt h))

theorem completeReview {Q : Type} (part required solved : Q → Prop) (rank : Q → Nat)
    (cover : ∀ q, required q → part q)
    (step : ∀ q, part q → (∀ r, part r → rank r < rank q → solved r) → solved q) :
    ∀ q, required q → solved q := by
  intro q h
  exact orderedReview part solved rank step (rank q) q (cover q h) (Nat.le_refl _)

-- I. Failing a test for assent does not amount to a refutation.
theorem suspend {J : Type} (accept evident doubt : J → Prop)
    (rule : ∀ j, accept j → evident j)
    (secure : ∀ j, evident j → ¬ doubt j) :
    ∀ j, doubt j → ¬ accept j := by
  intro j hd ha
  exact secure j (rule j ha) hd

theorem suspensionCompatibleWithTruth :
    ∃ accept evident doubt right : Bool → Prop,
    (∀ j, accept j → evident j) ∧ (∀ j, evident j → ¬ doubt j) ∧
    (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧ right j := by
  have safe : ∀ j : Bool, j = true → ¬ j = false := by
    intro j t f
    exact Bool.false_ne_true (f.symm.trans t)
  have hold := suspend (fun j => j = true) (fun j => j = true)
    (fun j => j = false) (fun _ h => h) safe false rfl
  exact ⟨fun j => j = true, fun j => j = true, fun j => j = false,
    fun _ => True, (fun _ h => h), safe, ⟨true, rfl⟩, false, rfl, hold, trivial⟩

-- A diagnostic can only discriminate what the input retains.
theorem failedMark {W S : Type} (seen : W → S) (waking : W → Prop) (a b : W)
    (same : seen a = seen b) (awake : waking a) (dream : ¬ waking b) :
    ¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w := by
  rintro ⟨test, ok⟩
  have h := (ok a).mpr awake
  rw [same] at h
  exact dream ((ok b).mp h)

theorem dreamAndArithmetic {W S : Type} (seen : W → S) (waking : W → Prop) (a b : W)
    (same : seen a = seen b) (awake : waking a) (dream : ¬ waking b)
    (sum : W → Nat) (stable : ∀ w, sum w = 2 + 3) :
    (¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w) ∧
    (∃ answer : S → Nat, ∀ w, answer (seen w) = sum w ∧ sum w = 5) := by
  exact ⟨failedMark seen waking a b same awake dream,
    fun _ => 5, fun w => ⟨(stable w).symm, stable w⟩⟩

-- II. The speaking position is fixed. Events are indexed to their time,
-- without presupposing a substance that persists throughout the index.
theorem thinkingNow {A T : Type} (mine thought : A → T → Prop) (present : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (t : T) (act : ∃ a, mine a t ∧ thought a t) : present t := by
  obtain ⟨a, m, h⟩ := act
  exact Classical.byContradiction (fun absent => bearer t absent a h m)

theorem deceivedOrDoubting {A T : Type} (mine thought : A → T → Prop)
    (present fooled doubt : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (fraud : ∀ t, fooled t → ∃ a, mine a t ∧ thought a t)
    (query : ∀ t, doubt t → ∃ a, mine a t ∧ thought a t) :
    ∀ t, fooled t ∨ doubt t → present t := by
  intro t h
  exact thinkingNow mine thought present bearer t (h.elim (fraud t) (query t))

theorem attemptedDenial {A T : Type} (mine thought : A → T → Prop)
    (present deniesSelf : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (token : ∀ t, deniesSelf t → ∃ a, mine a t ∧ thought a t) :
    ¬ ∃ t, deniesSelf t ∧ ¬ present t := by
  rintro ⟨t, d, absent⟩
  exact absent (thinkingNow mine thought present bearer t (token t d))

theorem noPersistenceFromAct :
    ∃ thought present : Bool → Prop,
      (∀ t, thought t → present t) ∧ thought false ∧
      present false ∧ ¬ present true := by
  exact ⟨fun t => t = false, fun t => t = false, fun _ h => h, rfl,
    rfl, fun h => Bool.false_ne_true h.symm⟩

theorem waxProfiles {T X S : Type} (piece : T → X) (profile : T → S)
    (cold hot : T) (same : piece cold = piece hot)
    (change : profile cold ≠ profile hot) :
    ¬ ∃ fixed : X → S, ∀ t, fixed (piece t) = profile t := by
  rintro ⟨fixed, h⟩
  exact change (((h cold).symm.trans (congrArg fixed same)).trans (h hot))

theorem seemingAndBeing {A T : Type} (mine thought : A → T → Prop)
    (present seems wax : T → Prop)
    (bearer : ∀ t, ¬ present t → ∀ a, thought a t → ¬ mine a t)
    (appearance : ∀ t, seems t → ∃ a, mine a t ∧ thought a t)
    (t : T) (s : seems t) (noWax : ¬ wax t) :
    present t ∧ ¬ wax t := by
  exact ⟨thinkingNow mine thought present bearer t (appearance t s), noWax⟩

-- III. The hypothesis of an unknown faculty is still open.
theorem involuntaryWithin :
    ∃ makes wills : Bool → Prop, (∃ x, makes x) ∧
      (∀ x, makes x → ¬ wills x) ∧ ¬ ∃ x, makes x ∧ x ≠ false := by
  refine ⟨fun x => x = false, fun x => x = true, ⟨false, rfl⟩, ?_, ?_⟩
  · intro x f t
    exact Bool.false_ne_true (f.symm.trans t)
  · rintro ⟨x, f, h⟩
    exact h f

-- One idea. The index P ranges over positive perfections.
-- 'has' includes possession formally or eminently. Simultaneous
-- adequacy of a single original source is substantive.
structure Origin (C P : Type) where
  ego : C
  actual : C → Prop
  original : C → Prop
  represents : P → Prop
  has : C → P → Prop
  deceives : C → Prop

def Adequate {C P : Type} (m : Origin C P) : Prop :=
  ∀ c, m.original c → m.actual c ∧ ∀ p, m.represents p → m.has c p

def Veracious {C P : Type} (m : Origin C P) : Prop :=
  ∃ c, m.actual c ∧ (∀ p, m.has c p) ∧ ¬ m.deceives c

theorem beyondFinite {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (missing : ∃ p, m.represents p ∧ ¬ m.has m.ego p) :
    ∀ c, m.original c → c ≠ m.ego := by
  obtain ⟨p, r, h⟩ := missing
  intro c src eq
  subst c
  exact h ((adequacy m.ego src).2 p r)

theorem onePerfectSource {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p) :
    ∃ c, m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has c p := by
  obtain ⟨p, hp⟩ := finite
  obtain ⟨c, s⟩ := source
  exact ⟨c, (adequacy c s).1, beyondFinite m adequacy ⟨p, allP p, hp⟩ c s,
    fun q => (adequacy c s).2 q (allP q)⟩

theorem splitPerfections :
    ∃ has : Bool → Bool → Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p := by
  refine ⟨fun c p => c = p, fun p => ⟨p, rfl⟩, ?_⟩
  rintro ⟨c, h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

theorem nonDeception {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) : Veracious m := by
  obtain ⟨c, real, _, perfect⟩ := onePerfectSource m adequacy source allP finite
  refine ⟨c, real, perfect, ?_⟩
  intro fraud
  obtain ⟨p, lacks⟩ := defect c fraud
  exact lacks (perfect p)

-- IV. J ranges over signed contents, so either affirmation or denial
-- can be an act of assent. Attribution to the creator is an extra link.
structure Judgment (J : Type) where
  clear : J → Prop
  distinct : J → Prop
  assent : J → Prop
  right : J → Prop

def Illuminated {J : Type} (j : Judgment J) (x : J) : Prop :=
  j.clear x ∧ j.distinct x

def Guarantee {J : Type} (j : Judgment J) : Prop :=
  ∀ x, Illuminated j x → j.right x

theorem clearRule {C P J : Type} (m : Origin C P) (j : Judgment J)
    (god : Veracious m)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c) :
    Guarantee j := by
  obtain ⟨c, real, perfect, honest⟩ := god
  intro x light
  exact Classical.byContradiction (fun h => honest (link c real perfect x light h))

theorem restraint {J : Type} (j : Judgment J) (safe : Guarantee j)
    (hold : ∀ x, ¬ Illuminated j x → ¬ j.assent x) :
    ¬ ∃ x, j.assent x ∧ ¬ j.right x := by
  rintro ⟨x, a, wrong⟩
  exact hold x (fun e => wrong (safe x e)) a

theorem disciplinedAssent {C P J : Type} (m : Origin C P) (j : Judgment J)
    (adequacy : Adequate m) (source : ∃ c, m.original c)
    (allP : ∀ p, m.represents p) (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c)
    (rule : ∀ x, j.assent x → Illuminated j x) :
    ¬ ∃ x, j.assent x ∧ ¬ j.right x := by
  have god := nonDeception m adequacy source allP finite defect
  apply restraint j (clearRule m j god link)
  exact suspend j.assent (Illuminated j) (fun x => ¬ Illuminated j x)
    rule (fun _ e h => h e)

theorem luckyAssent :
    ∃ j : Judgment Bool, Guarantee j ∧ (∀ x, j.assent x → j.right x) ∧
      (∃ x, Illuminated j x) ∧ ∃ x, j.assent x ∧ ¬ Illuminated j x := by
  exact ⟨⟨fun x => x = true, fun x => x = true, fun _ => True, fun _ => True⟩,
    fun _ _ => trivial, fun _ _ => trivial, ⟨true, rfl, rfl⟩, false, trivial,
    fun h => Bool.false_ne_true h.1⟩

theorem painWithoutDistinction {J : Type} (j : Judgment J)
    (pain : J) (vivid : j.clear pain) (confusion : ¬ j.distinct pain)
    (rule : ∀ x, j.assent x → Illuminated j x) :
    (∃ x, j.clear x ∧ ¬ j.assent x) ∧ ¬ (∀ x, j.clear x → j.distinct x) := by
  exact ⟨⟨pain, vivid, fun a => confusion (rule pain a).2⟩,
    fun h => confusion (h pain vivid)⟩

-- V. Two kinds of necessity. 'there' denotes actual instantiation.
-- The special force attributed to necessary existence is a separate premise.
theorem mountainAndValley :
    ∃ peak valley real : Bool → Prop, (∀ w, peak w ↔ valley w) ∧
      (∃ w, peak w) ∧ (∃ w, real w) ∧ ¬ ∃ w, real w ∧ peak w := by
  refine ⟨fun w => w = true, fun w => w = true, fun w => w = false,
    fun _ => Iff.rfl, ⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨w, a, b⟩
  exact Bool.false_ne_true (a.symm.trans b)

theorem necessaryExistence {N P : Type} (g : N) (e : P) (perfection : P → Prop)
    (essential : N → P → Prop) (there : N → Prop)
    (supreme : ∀ p, perfection p → essential g p) (positive : perfection e)
    (force : ∀ n, essential n e → there n) : essential g e ∧ there g := by
  have h := supreme e positive
  exact ⟨h, force g h⟩

theorem withoutExistentialForce :
    ∃ essential : Bool → Unit → Prop, ∃ there : Bool → Prop,
      (∀ p, essential true p) ∧ (∃ n, there n) ∧ ¬ there true := by
  exact ⟨fun n _ => n = true, fun n => n = false, fun _ => rfl,
    ⟨false, rfl⟩, fun h => Bool.false_ne_true h.symm⟩

theorem rememberedProof {C P J : Type} (m : Origin C P) (j : Judgment J)
    (god : Veracious m)
    (link : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x, Illuminated j x → ¬ j.right x → m.deceives c)
    (recalls : J → Prop) (accurate : ∀ x, recalls x → Illuminated j x) :
    ∀ x, recalls x → j.right x := by
  intro x h
  exact clearRule m j god link x (accurate x h)

theorem ungroundedRecall :
    ∃ j : Judgment Bool, ∃ recalls : Bool → Prop, Guarantee j ∧
      (∃ x, recalls x ∧ Illuminated j x) ∧ (∃ x, recalls x ∧ ¬ j.right x) := by
  exact ⟨⟨fun x => x = true, fun x => x = true, fun _ => True, fun x => x = true⟩,
    fun _ => True, fun _ e => e.1, ⟨true, trivial, rfl, rfl⟩,
    false, trivial, Bool.false_ne_true⟩

-- VI. Real distinction concerns possible separate existence.
-- The world variable is a device for tracking the scope of possibility.
theorem separateSubstances {X W : Type} (conceiveApart : X → X → Prop)
    (present : W → X → Prop) (mind body : X)
    (power : ∀ x y, conceiveApart x y → ∃ w, present w x ∧ ¬ present w y)
    (thought : conceiveApart mind body) (extension : conceiveApart body mind) :
    mind ≠ body ∧ (∃ w, present w mind ∧ ¬ present w body) ∧
    (∃ w, present w body ∧ ¬ present w mind) := by
  have a := power mind body thought
  refine ⟨?_, a, power body mind extension⟩
  intro same
  obtain ⟨w, m, n⟩ := a
  exact n (same ▸ m)

theorem activeOther {X : Type} (ego : X) (makes : X → Prop)
    (aware joint : Prop) (receiving : ∃ x, makes x)
    (mental : makes ego → aware ∨ joint)
    (unbidden : ¬ aware ∧ ¬ joint) :
    ∃ x, makes x ∧ x ≠ ego := by
  obtain ⟨x, h⟩ := receiving
  refine ⟨x, h, ?_⟩
  intro eq
  subst x
  exact (mental h).elim unbidden.1 unbidden.2

theorem actualBodies {C P : Type} (m : Origin C P)
    (adequacy : Adequate m) (source : ∃ c, m.original c)
    (allP : ∀ p, m.represents p) (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p)
    (makes bodily : C → Prop) (aware joint inclined corrector : Prop)
    (receiving : ∃ x, makes x) (mental : makes m.ego → aware ∨ joint)
    (unbidden : ¬ aware ∧ ¬ joint) (bias : inclined) (blind : ¬ corrector)
    (origin : ∀ x, makes x → m.actual x)
    (risk : ∀ c, m.actual c → (∀ p, m.has c p) → inclined → ¬ corrector →
      (∃ x, makes x ∧ x ≠ m.ego) →
      (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) → m.deceives c) :
    ∃ x, m.actual x ∧ bodily x ∧ x ≠ m.ego := by
  obtain ⟨c, real, perfect, honest⟩ := nonDeception m adequacy source allP finite defect
  have external := activeOther m.ego makes aware joint receiving mental unbidden
  have h : ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x :=
    Classical.byContradiction (fun lack => honest (risk c real perfect bias blind external lack))
  obtain ⟨x, h, ne, b⟩ := h
  exact ⟨x, origin x h, b, ne⟩

theorem moreThanPilot {E : Type} (injury pain : E → Prop)
    (pilotOnly : Prop) (detached : pilotOnly → ∀ e, injury e → ¬ pain e)
    (felt : ∃ e, injury e ∧ pain e) : ¬ pilotOnly := by
  obtain ⟨e, i, p⟩ := felt
  exact fun h => detached h e i p

theorem misleadingPain {W B S : Type} (brain : W → B) (sensation : B → S)
    (foot : W → Prop) (a b : W) (same : brain a = brain b)
    (wound : foot a) (elsewhere : ¬ foot b) :
    ¬ ∃ test : S → Prop, ∀ w, test (sensation (brain w)) ↔ foot w := by
  exact failedMark (fun w => sensation (brain w)) foot a b
    (congrArg sensation same) wound elsewhere

theorem widerEvidence {W S : Type} (seen : W → S) (waking joined : W → Prop)
    (a b : W) (same : seen a = seen b) (continuous : joined a)
    (dream : ¬ waking b) (breaks : ∀ w, ¬ waking w → ¬ joined w) :
    waking a ∧ (¬ ∃ test : S → Prop, ∀ w, test (seen w) ↔ waking w) ∧
    (∃ test : S → Prop → Prop, test (seen a) (joined a) ∧ ¬ test (seen b) (joined b)) := by
  have awake : waking a := Classical.byContradiction (fun h => breaks a h continuous)
  exact ⟨awake, failedMark seen waking a b same awake dream,
    fun _ p => p, continuous, breaks b dream⟩

-- Principles II. Two physical commitments are tested independently.
theorem noVacuum {R X : Type} (space : R → Prop) (extended : R → Prop)
    (body : X → Prop) (fills : X → R → Prop)
    (identity : ∀ r, space r → extended r)
    (subject : ∀ r, extended r → ∃ x, body x ∧ fills x r) :
    ¬ ∃ r, space r ∧ ¬ ∃ x, body x ∧ fills x r := by
  rintro ⟨r, h, empty⟩
  exact empty (subject r (identity r h))

-- Discrete observations of a simple, undivided body.
theorem inertia {S : Type} (state : Nat → S) (impact : Nat → Prop)
    (law : ∀ t, ¬ impact t → state (t+1) = state t) (n : Nat)
    (quiet : ∀ t, t < n → ¬ impact t) : state n = state 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (law n (quiet n (Nat.lt_succ_self n))).trans
      (ih (fun t h => quiet t (Nat.lt_succ_of_lt h)))

theorem interruptedFlight {S : Type} (state : Nat → S) (impact : Nat → Prop)
    (law : ∀ t, ¬ impact t → state (t+1) = state t) (n : Nat)
    (change : state n ≠ state 0) : ∃ t, t < n ∧ impact t := by
  apply Classical.byContradiction
  intro none
  exact change (inertia state impact law n (fun t lt h => none ⟨t, lt, h⟩))

end Roundtrip.Descartes
