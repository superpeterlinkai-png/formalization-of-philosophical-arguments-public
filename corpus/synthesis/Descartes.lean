import chapters.Descartes

namespace Synthesis.Descartes
open Roundtrip.Descartes
set_option autoImplicit false

variable {A C P J : Type} (m : Origin C P)

-- All predicates in this first argument refer to one occasion of meditation.
def Doubting (mine doubts : A → Prop) := ∃ a, mine a ∧ doubts a

theorem thinkerPresent (mine doubts thinks : A → Prop)
    (d : Doubting mine doubts)
    (act : ∀ a, doubts a → thinks a)
    (bearer : ¬ m.actual m.ego → ∀ a, thinks a → ¬ mine a) :
    m.actual m.ego := by
  obtain ⟨a, own, question⟩ := d
  exact thinkingNow (fun x _ => mine x) (fun x _ => thinks x) (fun _ => m.actual m.ego)
    (fun _ => bearer) () ⟨a, own, act a question⟩

-- III, pp. 48–50. P ranges over what I clearly grasp as perfections.
-- Descartes expressly allows that innumerable others may be unknown to me.
def Comparison : Prop :=
  m.actual m.ego ∧ (∀ p, m.represents p) ∧ ∃ p, ¬ m.has m.ego p

theorem thoughtAndLack (mine doubts thinks : A → Prop)
    (d : Doubting mine doubts)
    (act : ∀ a, doubts a → thinks a)
    (bearer : ¬ m.actual m.ego → ∀ a, thinks a → ¬ mine a)
    (idea : ∀ p, m.represents p)
    (knowledge : P) (full : m.has m.ego knowledge → ∀ a, mine a → ¬ doubts a) :
    Comparison m := by
  refine ⟨thinkerPresent m mine doubts thinks d act bearer, idea, knowledge, ?_⟩
  obtain ⟨a, own, q⟩ := d
  exact fun perfect => full perfect a own q

def PerfectOrigin (c : C) : Prop :=
  m.original c ∧ m.actual c ∧ c ≠ m.ego ∧ ∀ p, m.has c p

theorem originalOfUnity (comparison : Comparison m)
    (origin : m.actual m.ego → (∀ p, m.represents p) → ∃ c, m.original c)
    (adequate : Adequate m) : ∃ c, PerfectOrigin m c := by
  obtain ⟨present, idea, finite⟩ := comparison
  exact onePerfectSource m adequate (origin present idea) idea finite

theorem exclusionOfDeceit (cause : ∃ c, PerfectOrigin m c)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) :
    ∃ c, PerfectOrigin m c ∧ ¬ m.deceives c := by
  obtain ⟨c,source⟩ := cause
  have perfect := source.2.2.2
  refine ⟨c,source,?_⟩
  intro fraud
  obtain ⟨p, lack⟩ := defect c fraud
  exact lack (perfect p)

-- The same cause must satisfy all these requirements. Keep their uses separate.
structure Principles : Prop where
  origin : m.actual m.ego → (∀ p, m.represents p) → ∃ c, m.original c
  adequate : Adequate m
  defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p

structure Meditation (A : Type) where
  mine : A → Prop
  doubts : A → Prop
  thinks : A → Prop
  knowledge : P
  d : Doubting mine doubts
  act : ∀ a, doubts a → thinks a
  bearer : ¬ m.actual m.ego → ∀ a, thinks a → ¬ mine a
  idea : ∀ p, m.represents p
  full : m.has m.ego knowledge → ∀ a, mine a → ¬ doubts a

theorem reliableSource (med : Meditation m A) (p : Principles m) :
    ∃ c, PerfectOrigin m c ∧ ¬ m.deceives c := by
  have comparison := thoughtAndLack m med.mine med.doubts med.thinks med.d med.act
    med.bearer med.idea med.knowledge med.full
  exact exclusionOfDeceit m (originalOfUnity m comparison p.origin p.adequate) p.defect

-- III–IV. Attribution of the faculty to its giver is separately
-- required. Possession of the idea by itself does not supply it.
structure Attribution (j : Judgment J) where
  gaveJudgment : C → Prop
  gift : ∀ c, PerfectOrigin m c → gaveJudgment c
  fault : ∀ c x, gaveJudgment c → Illuminated j x → ¬ j.right x → m.deceives c

theorem evidence (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j) : Guarantee j := by
  obtain ⟨c,source,honest⟩ := reliableSource m med p
  have giver := link.gift c source
  intro x light
  exact Classical.byContradiction (fun wrong => honest (link.fault c x giver light wrong))

theorem exerciseOfWill (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (hold : ∀ x, ¬ Illuminated j x → ¬ j.assent x) :
    ¬ ∃ x, j.assent x ∧ ¬ j.right x :=
  restraint j (evidence m med p j link) hold

theorem retainedDemonstration (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (recall : J → Prop) (faithful : ∀ x, recall x → Illuminated j x) :
    ∀ x, recall x → j.right x :=
  fun x h => evidence m med p j link x (faithful x h)

theorem realDistinction {W : Type} (comparison : Comparison m) (origin : m.actual m.ego → (∀ p, m.represents p) → ∃ c, m.original c)
    (adequate : Adequate m)
    (apart : C → C → Prop) (possible : W → C → Prop) (body : C)
    (power : ∀ c, m.actual c → (∀ r, m.has c r) →
      ∀ x y, apart x y → ∃ w, possible w x ∧ ¬ possible w y)
    (thought : apart m.ego body) (extension : apart body m.ego) :
    m.ego ≠ body ∧ (∃ w, possible w m.ego ∧ ¬ possible w body) ∧
      (∃ w, possible w body ∧ ¬ possible w m.ego) := by
  obtain ⟨c, _, real, _, perfect⟩ := originalOfUnity m comparison origin adequate
  exact separateSubstances apart possible m.ego body (power c real perfect) thought extension

theorem sensoryCause (med : Meditation m A) (p : Principles m)
    (makes bodily : C → Prop) (intellect cooperation tendency remedy : Prop)
    (received : Prop) (useOfSense : received) (production : received → ∃ x, makes x)
    (mental : makes m.ego → intellect ∨ cooperation)
    (involuntary : ¬ intellect ∧ ¬ cooperation)
    (inclined : tendency) (blind : ¬ remedy)
    (existsCause : ∀ x, makes x → m.actual x)
    (endows : C → Prop) (creator : ∀ c, PerfectOrigin m c → endows c)
    (misled : ∀ c, endows c → tendency → ¬ remedy →
      (∃ x, makes x ∧ x ≠ m.ego) →
      (¬ ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x) → m.deceives c) :
    ∃ x, makes x ∧ m.actual x ∧ bodily x ∧ x ≠ m.ego := by
  obtain ⟨c,causeOfIdea,honest⟩ := reliableSource m med p
  have active := production useOfSense
  have other := activeOther m.ego makes intellect cooperation active mental involuntary
  have source : ∃ x, makes x ∧ x ≠ m.ego ∧ bodily x :=
    Classical.byContradiction (fun no => honest (misled c (creator c causeOfIdea) inclined blind other no))
  obtain ⟨x, cause, ne, body⟩ := source
  exact ⟨x, cause, existsCause x cause, body, ne⟩

end Synthesis.Descartes
