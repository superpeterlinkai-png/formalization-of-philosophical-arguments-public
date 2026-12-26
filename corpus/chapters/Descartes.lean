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
    (∀ j, right j) ∧ (∃ j, accept j) ∧ ∃ j, doubt j ∧ ¬ accept j ∧ right j := by
  have safe : ∀ j : Bool, j = true → ¬ j = false := by
    intro j t f
    exact Bool.false_ne_true (f.symm.trans t)
  have hold := suspend (fun j => j = true) (fun j => j = true)
    (fun j => j = false) (fun _ h => h) safe false rfl
  exact ⟨fun j => j = true, fun j => j = true, fun j => j = false,
    fun _ => True, (fun _ h => h), safe, (fun _ => trivial), ⟨true, rfl⟩, false, rfl, hold, trivial⟩

-- Meditation I describes a resemblance. The following test grants an exact match.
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
    sum a = 5 ∧ sum b = 5 := by
  exact ⟨failedMark seen waking a b same awake dream,
    stable a, stable b⟩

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

-- Med. II, pp. 26–28. What I can picture need not exhaust the possible
-- changes I understand this piece of wax to allow.
theorem waxProfiles {T X S : Type} (piece : T → X) (profile : T → S)
    (cold hot : T) (same : piece cold = piece hot)
    (change : profile cold ≠ profile hot)
    (possible pictured : S → Prop) (beyond : ∃ s, possible s ∧ ¬ pictured s) :
    (∃ x y, piece x = piece y ∧ profile x ≠ profile y) ∧
    ¬ (∀ s, possible s → pictured s) := by
  obtain ⟨s, can, gap⟩ := beyond
  exact ⟨⟨cold, hot, same, change⟩, fun all => gap (all s can)⟩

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
    ∃ c, m.original c ∧ m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has c p := by
  obtain ⟨p, hp⟩ := finite
  obtain ⟨c, s⟩ := source
  exact ⟨c, s, (adequacy c s).1, beyondFinite m adequacy ⟨p, allP p, hp⟩ c s,
    fun q => (adequacy c s).2 q (allP q)⟩

-- Med. III, pp. 55–56. Test the proposed distribution, then the reply
-- concerning the origin of the idea of unity itself.
theorem splitPerfections :
    (∃ has : Bool → Bool → Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p) ∧
    (∀ (C P : Type) (unity : C → Prop) (gives has : C → P → Prop),
      (∃ c, unity c) → (∀ c, unity c → ∀ p, gives c p) →
      (∀ c p, gives c p → has c p) → ∃ c, unity c ∧ ∀ p, has c p) := by
  constructor
  · refine ⟨fun c p => c = p, fun p => ⟨p, rfl⟩, ?_⟩
    rintro ⟨c, h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))
  · intro C P unity gives has source together adequate
    obtain ⟨c, u⟩ := source
    exact ⟨c, u, fun p => adequate c p (together c u p)⟩

theorem nonDeception {C P : Type} (m : Origin C P) (adequacy : Adequate m)
    (source : ∃ c, m.original c) (allP : ∀ p, m.represents p)
    (finite : ∃ p, ¬ m.has m.ego p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) : Veracious m := by
  obtain ⟨c, _, real, _, perfect⟩ := onePerfectSource m adequacy source allP finite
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

-- Principles I §§45–46. Take a confused apprehension of pain and
-- distinguish the obscure attribution mixed into it. A distinct
-- perception must contain only what is clear. No rule of assent enters.
theorem painWithoutDistinction {J : Type} (j : Judgment J)
    (contains : J → J → Prop)
    (clarity : ∀ x, j.distinct x → j.clear x)
    (separation : ∀ x y, j.distinct x → contains x y → j.clear y)
    (pain attribution : J) (vivid : j.clear pain)
    (mixed : contains pain attribution) (obscure : ¬ j.clear attribution) :
    pain ≠ attribution ∧ ¬ j.distinct pain ∧
    ¬ (∀ x, j.clear x → j.distinct x) ∧ (∀ x, j.distinct x → j.clear x) := by
  have confused : ¬ j.distinct pain :=
    fun h => obscure (separation pain attribution h mixed)
  exact ⟨fun eq => obscure (eq ▸ vivid), confused, fun h => confused (h pain vivid), clarity⟩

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
    (requiresIntellection cooperate : Prop) (receiving : ∃ x, makes x)
    (mental : makes ego → requiresIntellection ∨ cooperate)
    (unbidden : ¬ requiresIntellection ∧ ¬ cooperate) :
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
    (makes bodily : C → Prop) (requiresIntellection cooperate inclined corrector : Prop)
    (receiving : ∃ x, makes x) (mental : makes m.ego → requiresIntellection ∨ cooperate)
    (unbidden : ¬ requiresIntellection ∧ ¬ cooperate) (bias : inclined) (blind : ¬ corrector)
    (origin : ∀ x, makes x → m.actual x)
    (risk : ∀ c, m.actual c → (∀ p, m.has c p) → inclined → ¬ corrector →
      (∃ x, makes x ∧ x ≠ m.ego) →
      (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) → m.deceives c) :
    ∃ x, makes x ∧ m.actual x ∧ bodily x ∧ x ≠ m.ego := by
  obtain ⟨c, real, perfect, honest⟩ := nonDeception m adequacy source allP finite defect
  have external := activeOther m.ego makes requiresIntellection cooperate receiving mental unbidden
  have h : ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x :=
    Classical.byContradiction (fun lack => honest (risk c real perfect bias blind external lack))
  obtain ⟨x, h, ne, b⟩ := h
  exact ⟨x, h, origin x h, b, ne⟩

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
    joined a ∧ ¬ joined b := by
  have awake : waking a := Classical.byContradiction (fun h => breaks a h continuous)
  exact ⟨awake, failedMark seen waking a b same awake dream,
    continuous, breaks b dream⟩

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

-- The Cartesian circle. These are the inputs of the particular proof above.
-- Finitude serves to distinguish the source from the thinker. No minimality
-- of the list, or claim about every possible proof of God, is intended.
inductive Ground where
  | adequacy | origin | infinity | finitude | defect

def Holds {C P : Type} (m : Origin C P) : Ground → Prop
  | .adequacy => Adequate m
  | .origin => ∃ c, m.original c
  | .infinity => ∀ p, m.represents p
  | .finitude => ∃ p, ¬ m.has m.ego p
  | .defect => ∀ c, m.deceives c → ∃ p, ¬ m.has c p

-- At the first attempt to establish divine veracity, 'free' marks warrants
-- independent of the general rule. The disputed route would license a memory
-- by that rule, justified in turn by this very proof. Only finite derivations
-- count. We even grant the route its other conditions, including fidelity.
inductive Licensed (free memory : Ground → Prop) : Ground → Prop where
  | direct (p : Ground) (h : free p) : Licensed free memory p
  | viaRule (p : Ground) (h : memory p) (proof : ∀ q, Licensed free memory q) :
      Licensed free memory p

theorem independentInput (free memory : Ground → Prop) (p : Ground) :
    Licensed free memory p ↔ free p := by
  constructor
  · intro h
    induction h with
    | direct _ seen => exact seen
    | viaRule p _ _ ih => exact ih p
  · exact Licensed.direct p

-- One visit to each premise suffices only if the premises remain available.
-- On this schedule the causal principle drops from view in the second phase.
def focus (t : Bool) (p : Ground) : Prop :=
  match t with
  | false => p = .adequacy
  | true => p ≠ .adequacy

theorem dividedAttention :
    (∀ p, ∃ t, focus t p) ∧ (∃ p, focus true p) ∧
    ¬ ∃ t, ∀ p, Licensed (focus t) (focus false) p := by
  refine ⟨?_, ⟨.origin, by intro h; cases h⟩, ?_⟩
  · intro p
    by_cases e : p = .adequacy
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  · rintro ⟨t, proof⟩
    have h := fun p => (independentInput (focus t) (focus false) p).mp (proof p)
    cases t with
    | false => cases show Ground.origin = .adequacy from h .origin
    | true => exact h .adequacy rfl

theorem retentionThreshold (kept : Ground → Prop) :
    (∀ p, Licensed (fun q => focus true q ∨ (focus false q ∧ kept q)) (focus false) p)
    ↔ kept .adequacy := by
  constructor
  · intro h
    have a := (independentInput _ _ _).mp (h .adequacy)
    exact a.elim (fun n => False.elim (n rfl)) And.right
  · intro k p
    apply Licensed.direct
    by_cases e : p = .adequacy
    · subst p
      exact Or.inr ⟨rfl, k⟩
    · exact Or.inl e

-- A premise's availability and its truth are distinct hypotheses.
theorem groundedVeracity {C P : Type} (m : Origin C P) (free memory : Ground → Prop)
    (proof : ∀ p, Licensed free memory p)
    (sound : ∀ p, free p → Holds m p) : Veracious m := by
  have h := fun p => sound p ((independentInput free memory p).mp (proof p))
  exact nonDeception m (h .adequacy) (h .origin) (h .infinity) (h .finitude) (h .defect)

-- live ranges over alternatives left open after the proof. Each j w records
-- the earlier act of demonstration. Neither current attention to it nor a
-- general principle of reliable memory figures in the conclusion.
theorem laterWarrant {W C P J : Type} (live : W → Prop)
    (actual : W) (included : live actual) (m : W → Origin C P)
    (j : W → Judgment J) (free memory : Ground → Prop)
    (proof : ∀ p, Licensed free memory p)
    (sound : ∀ w, live w → ∀ p, free p → Holds (m w) p)
    (link : ∀ w, live w → ∀ c, (m w).actual c → (∀ p, (m w).has c p) →
      ∀ x, Illuminated (j w) x → ¬ (j w).right x → (m w).deceives c)
    (recalls : J → Prop) (accurate : ∀ w, live w → ∀ x, recalls x → Illuminated (j w) x) :
    ∀ x, recalls x → (j actual).right x ∧ ¬ ∃ w, live w ∧ ¬ (j w).right x := by
  intro x r
  have valid : ∀ w, live w → (j w).right x := by
    intro w hw
    have god := groundedVeracity (m w) free memory proof (sound w hw)
    exact rememberedProof (m w) (j w) god (link w hw) recalls (accurate w hw) x r
  refine ⟨valid actual included, ?_⟩
  rintro ⟨w, hw, wrong⟩
  exact wrong (valid w hw)

-- The alternatives agree on every input except causal adequacy. In the
-- adverse case the putative source lacks the represented perfection.
def causalCase (b : Bool) : Origin Bool Unit where
  ego := false
  actual := fun _ => True
  original := fun c => c = true
  represents := fun _ => True
  has := fun c _ => c = true ∧ b = true
  deceives := fun _ => False

theorem causalVariation (b : Bool) :
    (∀ p, p ≠ Ground.adequacy → Holds (causalCase b) p) ∧
    (Holds (causalCase b) .adequacy ↔ b = true) ∧
    (Veracious (causalCase b) ↔ b = true) := by
  have others : ∀ p, p ≠ Ground.adequacy → Holds (causalCase b) p := by
    intro p ne
    cases p with
    | adequacy => exact False.elim (ne rfl)
    | origin => exact ⟨true, rfl⟩
    | infinity => exact fun _ => trivial
    | finitude => exact ⟨(), fun h => Bool.false_ne_true h.1⟩
    | defect => exact fun _ h => False.elim h
  have key : Holds (causalCase b) .adequacy ↔ b = true :=
    ⟨fun h => ((h true rfl).2 () trivial).2, fun e _ h => ⟨trivial, fun _ _ => ⟨h, e⟩⟩⟩
  refine ⟨others, key, ?_, ?_⟩
  · rintro ⟨_, _, full, _⟩
    exact (full ()).2
  · intro e
    apply groundedVeracity (causalCase b) (fun _ => True) (fun _ => False)
      (fun p => Licensed.direct p trivial)
    intro p _
    by_cases a : p = .adequacy
    · subst p
      exact key.mpr e
    · exact others p a

-- For this pair of alternatives the proof test is exact. Without independent
-- retention, the adverse case satisfies every available input.
theorem alternativesAfterInterruption (kept : Ground → Prop) :
    (∀ p, Licensed (fun q => focus true q ∨ (focus false q ∧ kept q)) (focus false) p)
    ↔ (∀ b, (∀ p, focus true p ∨ (focus false p ∧ kept p) → Holds (causalCase b) p) →
        Veracious (causalCase b)) := by
  constructor
  · intro proof b sound
    exact groundedVeracity _ _ _ proof sound
  · intro all
    apply (retentionThreshold kept).mpr
    apply Classical.byContradiction
    intro missing
    have bad : Veracious (causalCase false) := by
      apply all false
      intro p h
      rcases h with now | ⟨past, held⟩
      · exact (causalVariation false).1 p now
      · have e : p = .adequacy := past
        exact False.elim (missing (e ▸ held))
    exact Bool.false_ne_true ((causalVariation false).2.2.mp bad)

-- The test retains irresistible assent and the attribution of error to a
-- perfect creator. It drops soundness for one attended premise.
theorem convictionWithoutWarrant :
    ∃ j : Bool → Judgment Ground,
      (∀ b p, Illuminated (j b) p ∧ (j b).assent p ∧
        ((j b).right p ↔ Holds (causalCase b) p)) ∧
      (∀ b c, (causalCase b).actual c → (∀ p, (causalCase b).has c p) →
        ∀ x, Illuminated (j b) x → ¬ (j b).right x → (causalCase b).deceives c) ∧
      Veracious (causalCase true) ∧ Guarantee (j true) ∧
      ¬ Veracious (causalCase false) ∧ ¬ (j false).right .adequacy := by
  let j : Bool → Judgment Ground := fun b =>
    ⟨fun _ => True, fun _ => True, fun _ => True, Holds (causalCase b)⟩
  have link : ∀ b c, (causalCase b).actual c → (∀ p, (causalCase b).has c p) →
      ∀ x, Illuminated (j b) x → ¬ (j b).right x → (causalCase b).deceives c := by
    intro b c _ full x _ wrong
    by_cases a : x = .adequacy
    · subst x
      exact wrong ((causalVariation b).2.1.mpr (full ()).2)
    · exact wrong ((causalVariation b).1 x a)
  have god := (causalVariation true).2.2.mpr rfl
  exact ⟨j, fun _ _ => ⟨⟨trivial, trivial⟩, trivial, Iff.rfl⟩, link, god,
    clearRule _ _ god (link true),
    fun h => Bool.false_ne_true ((causalVariation false).2.2.mp h),
    fun h => Bool.false_ne_true ((causalVariation false).2.1.mp h)⟩

end Roundtrip.Descartes
