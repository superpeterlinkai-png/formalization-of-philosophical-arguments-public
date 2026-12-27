import PhilosophyLean.KantCritiques
import PhilosophyLean.HegelSpiritRight
import PhilosophyLean.HegelLogicSystem

/-! Scope tests for the readings in Kant.md and Hegel.md.
All relations below are reconstruction choices. -/
namespace SystemTransitions

namespace Parts
open PhilosophyLean.KantCritiques
open KU

/- KU §§64–65, AA 5:371–374. Read a link as a contribution to the
   formation of another part. A path can involve intermediary parts.
   The principle about the idea of the whole is *not* a graph property. -/
variable {X : Type}

def Linked (d : Product X) : Prop :=
  ∀ x y, x ≠ y → Contributes d x y

def Outgoing (d : Product X) : Prop :=
  ∀ part : X → Prop, (∃ x, part x) → (∃ y, ¬ part y) →
    ¬ (∀ a b, part a → d.forms a b → part b)

/- The forward implication is the existing lemma. For the converse,
   start with all the parts accessible from x, including x itself.
   A genuinely distinct y requires a path of positive length. -/
theorem linkedIffOutgoing (d : Product X) : Linked d ↔ Outgoing d := by
  refine ⟨NaturalEnds.crossing d, ?_⟩
  intro out x y ne
  let reachable : X → Prop := fun z => ∃ n, KrV.Steps d.forms x n z
  have closed : ∀ a b, reachable a → d.forms a b → reachable b := by
    rintro a b ⟨n, path⟩ step
    exact ⟨n+1, .more path step⟩
  have target : reachable y := by
    apply Classical.byContradiction
    intro absent
    exact out reachable ⟨x, 0, .beginAt⟩ ⟨y, absent⟩ closed
  obtain ⟨n, path⟩ := target
  cases n with
  | zero => cases path; exact False.elim (ne rfl)
  | succ k => exact ⟨k, path⟩

/- Each part of the four-part example has a reciprocal partner, yet
   one pair remains closed under every formative contribution. -/
theorem localPartnersOnly :
    Organized NaturalEnds.pairs ∧ ¬ Outgoing NaturalEnds.pairs := by
  refine ⟨NaturalEnds.twoPairs.1, fun out => NaturalEnds.twoPairs.2 ?_⟩
  exact (linkedIffOutgoing _).mpr out _ _ (by decide)

/- In the converse direction one must still supply both membership
   in a functioning whole and the existence of another part. -/
theorem fromWhole {d : Product X} (linked : Linked d)
    (purpose : ∀ x, d.serves x) (other : ∀ x : X, ∃ y, y ≠ x) :
    Organized d := by
  refine ⟨purpose, fun x => ?_⟩
  obtain ⟨y, different⟩ := other x
  exact ⟨y, different, linked x y (Ne.symm different), linked y x different⟩

end Parts

namespace Desire
open PhilosophyLean.Spirit.SelfConsciousness
variable {O K : Type}

/- PhG IV, ¶175. Interpret repetition through objects of the same kind.
   Asking for a numerically identical surviving token is stronger.
   Even the classification by kind is an interpretive premise. -/
def Renewal (kind : O → K) (cancelled later : O → Prop) : Prop :=
  ∀ x, cancelled x → ∃ y, later y ∧ kind x = kind y

theorem renewedKind {kind : O → K} {present cancelled later : O → Prop}
    (satisfied : Satisfaction present cancelled)
    (newObject : Renewal kind cancelled later)
    (gone : ∀ x, cancelled x → ¬ later x) :
    ∃ x y, present x ∧ cancelled x ∧ later y ∧ kind x = kind y ∧ x ≠ y := by
  obtain ⟨x, here, consumed⟩ := satisfied
  obtain ⟨y, next, same⟩ := newObject x consumed
  exact ⟨x, y, here, consumed, next, same, fun eq => gone x consumed (eq.symm ▸ next)⟩

theorem renewalWithoutSurvival :
    ∃ (kind : Bool → Unit) (present cancelled later : Bool → Prop),
      Satisfaction present cancelled ∧ Renewal kind cancelled later ∧
      (∀ x, cancelled x → ¬ later x) ∧ ¬ ∃ x, present x ∧ later x := by
  refine ⟨fun _ => (), fun x => x = false, fun x => x = false, fun x => x = true,
    ⟨false, rfl, rfl⟩, fun _ _ => ⟨true, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ rfl h
    cases h
  · rintro ⟨_, rfl, h⟩
    cases h

/- ¶¶182–183, 191. Each action has a direction. Recognition would require
   the lord's treatment of the servant to recur in his own case and
   the servant's treatment of himself to recur in his treatment of the lord. -/
variable {A : Type}
def doubled (act : A → A → Prop) (lord servant : A) :=
  (act lord servant → act lord lord) ∧ (act servant servant → act servant lord)

theorem missingActs (act : A → A → Prop) (lord servant : A)
    (ls : act lord servant) (ss : act servant servant)
    (lackL : ¬ act lord lord) (lackS : ¬ act servant lord) :
    ¬ doubled act lord servant ∧ ¬ (act lord servant → act lord lord) ∧
      ¬ (act servant servant → act servant lord) :=
  ⟨fun h => lackL (h.1 ls),fun h => lackL (h ls),fun h => lackS (h ss)⟩

theorem requiredActs (act : A → A → Prop) (lord servant : A)
    (ls : act lord servant) (ss : act servant servant) :
    doubled act lord servant ↔ act lord lord ∧ act servant lord :=
  ⟨fun h => ⟨h.1 ls,h.2 ss⟩,fun h => ⟨fun _ => h.1,fun _ => h.2⟩⟩
end Desire
namespace Tools
open PhilosophyLean.HegelLogic
variable {X : Type}

/- WL, The Doctrine of the Concept, Teleology. The old 'prepare' may
   record tools selected for use or the entire stock. Quantifying over
   a suitable restriction expresses selection without assuming that
   *every* available tool realizes the end. -/
def CanChoose (stock act : X → X → Prop) (start goal : X → Prop) : Prop :=
  ∀ x, start x → ∃ y, stock x y ∧ (∃ z, act y z) ∧ ∀ z, act y z → goal z

theorem selection (stock act : X → X → Prop) (start goal : X → Prop) :
    CanChoose stock act start goal ↔
    ∃ (prepare : X → X → Prop) (tool : X → Prop),
      (∀ x y, prepare x y → stock x y) ∧ Means prepare act start tool goal := by
  constructor
  · intro h
    let fit := fun y => (∃ z, act y z) ∧ ∀ z, act y z → goal z
    refine ⟨fun x y => stock x y ∧ fit y, fit, fun _ _ h => h.1,
      ?_, fun _ _ _ h => h.2, fun _ h => h.1, fun _ z h => h.2 z⟩
    exact h
  · rintro ⟨prepare, tool, stocked, route⟩ x hx
    obtain ⟨y, candidate⟩ := route.available x hx
    have use := route.suitable x y hx candidate
    exact ⟨y, stocked x y candidate, route.effective y use, fun z => route.produces y z use⟩

/- Two tools, both capable of an effect. Only one achieves this end. -/
theorem oneSuitable :
    ∃ (stock act : Bool → Bool → Prop) (start goal : Bool → Prop),
      CanChoose stock act start goal ∧
      (∀ y, ∃ z, act y z) ∧ ¬ ∃ tool, Means stock act start tool goal := by
  refine ⟨fun _ _ => True, Eq, fun _ => True, fun z => true = z,
    fun _ _ => ⟨true, trivial, ⟨true, rfl⟩, fun _ h => h⟩, fun y => ⟨y, rfl⟩, ?_⟩
  rintro ⟨_, route⟩
  cases route.produces false false (route.suitable true false trivial trivial) rfl

end Tools
end SystemTransitions

namespace SystemTransitions.Witness

/- KpV §6, AA 5:30. We retain this speaker's judgment at the second threat
   without putting a universal principle into the type of the record. -/
variable {P T A : Type}

def PairOfThreats (duty can predict : P → T → A → Prop) (helps : T → A → Prop)
    (i : P) (first second : T) (abstain refuse : A) : Prop :=
  helps first abstain ∧ ¬ helps second refuse ∧ duty i second refuse ∧
    (duty i second refuse → can i second refuse) ∧ ¬ predict i second refuse

theorem localJudgment {duty can predict : P → T → A → Prop} {helps : T → A → Prop}
    {i : P} {first second : T} {abstain refuse : A}
    (h : PairOfThreats duty can predict helps i first second abstain refuse) :
    can i second refuse ∧ ¬ predict i second refuse ∧
    ¬ (∀ t a, can i t a → helps t a) ∧ (first, abstain) ≠ (second, refuse) := by
  obtain ⟨yes, no, aware, step, unsure⟩ := h
  refine ⟨step aware, unsure, fun all => no (all _ _ (step aware)), ?_⟩
  intro eq
  cases eq
  exact no yes

/-- A different person on the very same occasion need not make the
    judgment in this reconstruction. No claim about actual people. -/
theorem aSecondSpeaker :
    ∃ (duty can predict : Bool → Bool → Bool → Prop) (helps : Bool → Bool → Prop),
      PairOfThreats duty can predict helps false false true false true ∧
      duty true true true ∧ ¬ can true true true := by
  exact ⟨fun _ t a => t = true ∧ a = true, fun i _ _ => i = false,
    fun _ _ _ => False, fun t _ => t = false,
    ⟨rfl, by decide, ⟨rfl, rfl⟩, fun _ => rfl, id⟩, ⟨rfl, rfl⟩, by decide⟩
end SystemTransitions.Witness
