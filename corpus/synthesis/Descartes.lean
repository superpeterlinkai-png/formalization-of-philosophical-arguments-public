import chapters.Descartes

namespace Synthesis.Descartes
open Roundtrip.Descartes
set_option autoImplicit false

variable {A C P J : Type} (m : Origin C P)

-- All predicates in this first argument refer to one occasion of meditation.
def Doubting (mine doubts : A → Prop) := ∃ a, mine a ∧ doubts a

theorem thoughtPresent (mine thinks : A → Prop)
    (bearer : ¬ m.actual m.ego → ∀ a, thinks a → ¬ mine a)
    (activity : ∃ a, mine a ∧ thinks a) : m.actual m.ego := by
  obtain ⟨a,own,act⟩ := activity
  exact Classical.byContradiction fun absent => bearer absent a act own

theorem thinkerPresent (mine doubts thinks : A → Prop)
    (d : Doubting mine doubts)
    (act : ∀ a, doubts a → thinks a)
    (bearer : ¬ m.actual m.ego → ∀ a, thinks a → ¬ mine a) :
    m.actual m.ego := by
  obtain ⟨a, own, question⟩ := d
  exact thoughtPresent m mine thinks bearer ⟨a,own,act a question⟩

theorem waxAndItsAppearances {T X S : Type} (piece : T → X) (profile : T → S)
    (cold hot : T) (same : piece cold = piece hot) (change : profile cold ≠ profile hot)
    (possible pictured : S → Prop) (beyond : ∃ s, possible s ∧ ¬ pictured s) :
    ¬ (∀ t u, piece t = piece u → profile t = profile u) ∧
    ¬ (∀ s, possible s → pictured s) := by
  obtain ⟨⟨t,u,h,diff⟩,gap⟩ := waxProfiles piece profile cold hot same change possible pictured beyond
  exact ⟨fun fixed => diff (fixed t u h),gap⟩

theorem judgmentOfWax (mine thinks judges : A → Prop)
    (bearer : ¬ m.actual m.ego → ∀ a, thinks a → ¬ mine a)
    (counts : ∀ a, judges a → thinks a) (now : ∃ a, mine a ∧ judges a) :
    m.actual m.ego ∧ ∃ a, mine a ∧ judges a ∧ thinks a := by
  obtain ⟨a,own,j⟩ := now
  exact ⟨thoughtPresent m mine thinks bearer ⟨a,own,counts a j⟩,a,own,j,counts a j⟩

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

-- Principia I.43–44. The judgment is considered at the time when
-- the supposed evidence was available, not merely while one recalls it.
theorem mistakenMemory (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (recall : J → Prop) (faithful : ∀ x, recall x → Illuminated j x)
    (assumed : J → Prop) (x : J) (presumed : assumed x) (error : ¬ j.right x) :
    assumed x ∧ ¬ recall x ∧ ¬ Illuminated j x :=
  ⟨presumed,fun h => error (retainedDemonstration m med p j link recall faithful x h),
   fun h => error (evidence m med p j link x h)⟩

theorem assentBeyondLight (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (recall : J → Prop) (faithful : ∀ x, recall x → Illuminated j x)
    (assumed : J → Prop) (x : J) (presumed : assumed x) (error : ¬ j.right x)
    (consent : j.assent x) :
    ¬ recall x ∧ ¬ (∀ y, ¬ Illuminated j y → ¬ j.assent y) := by
  have absent := (mistakenMemory m med p j link recall faithful assumed x presumed error).2.1
  exact ⟨absent,fun hold => exerciseOfWill m med p j link hold ⟨x,consent,error⟩⟩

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

theorem feltInjury {E : Type} (injury pain : E → Prop) (united : Prop)
    (detached : ¬united → ∀ e, injury e → ¬pain e)
    (felt : ∃ e, injury e ∧ pain e) : united :=
  Classical.byContradiction (moreThanPilot injury pain (¬ united) detached felt)

theorem referredPain {W B S : Type} (brain : W → B) (sensation : B → S)
    (foot : W → Prop) (a b : W) (same : brain a = brain b)
    (wound : foot a) (elsewhere : ¬ foot b) :
    sensation (brain a) = sensation (brain b) ∧
    ¬ ∃ test : S → Prop, ∀ w, test (sensation (brain w)) ↔ foot w :=
  ⟨congrArg sensation same,misleadingPain brain sensation foot a b same wound elsewhere⟩

structure Scrutiny (W : Type) where
  joined : W → Prop
  located : W → Prop
  dream : W → Prop
  consulted : W → Prop
  conflict : W → Prop
  correct : W → Prop
  broken : ∀ w, dream w → ¬ joined w

theorem wakingEpisode {W : Type} (v : Scrutiny W) :
    ∀ w, v.located w → v.joined w → v.located w ∧ ¬ v.dream w :=
  fun w whereFrom linked => ⟨whereFrom,fun asleep => v.broken w asleep linked⟩

theorem closingExamination {W : Type} (med : Meditation m A) (p : Principles m)
    (v : Scrutiny W) (gift : C → Prop)
    (given : ∀ c, PerfectOrigin m c → gift c)
    (failure : ∀ c w, gift c → v.located w → ¬ v.dream w → v.consulted w →
      ¬ v.conflict w → ¬ v.correct w → m.deceives c) :
    ∀ w, v.located w → v.joined w → v.consulted w → ¬ v.conflict w →
      ¬ v.dream w ∧ v.correct w := by
  obtain ⟨c,orig,honest⟩ := reliableSource m med p
  intro w atPlace linked all agree
  obtain ⟨loc,awake⟩ := wakingEpisode v w atPlace linked
  exact ⟨awake,Classical.byContradiction fun wrong =>
    honest (failure c w (given c orig) loc awake all agree wrong)⟩

-- Passions I.30–31. Local predominance is not an exclusive location.
theorem wholeBody {E R : Type} (injury pain : E → Prop) (united : Prop)
    (detached : ¬united → ∀ e, injury e → ¬pain e)
    (felt : ∃ e, injury e ∧ pain e) (whole : Prop) (exclusive : R → Prop)
    (assembly : united → whole)
    (together : whole → ∀ r, ¬exclusive r) :
    whole ∧ ¬∃ r, exclusive r := by
  have allBody := assembly (feltInjury injury pain united detached felt)
  exact ⟨allBody,fun ⟨r,h⟩ => together allBody r h⟩

theorem specialFunction {E R : Type} (injury pain : E → Prop) (united : Prop)
    (detached : ¬united → ∀ e, injury e → ¬pain e)
    (felt : ∃ e, injury e ∧ pain e) (whole : Prop) (exclusive special : R → Prop)
    (assembly : united → whole) (together : whole → ∀ r, ¬exclusive r)
    (gland : R) (office : special gland) :
    whole ∧ special gland ∧ ¬exclusive gland := by
  obtain ⟨w,noPart⟩ := wholeBody injury pain united detached felt whole exclusive assembly together
  exact ⟨w,office,fun h => noPart ⟨gland,h⟩⟩

-- Discours III and Passions II.146. The predicate is what reason
-- prescribes before setting out, not a prediction about the journey.
theorem roadToTake {R : Type} (prudent prescribed : R → Prop)
    (maxim : ∀ r, prudent r → prescribed r) (safer : R) (habitual : prudent safer) :
    prescribed safer :=
  maxim safer habitual

theorem endOfDesire {R : Type} (prudent prescribed : R → Prop)
    (maxim : ∀ r, prudent r → prescribed r) (safer : R) (habitual : prudent safer)
    (follows oughtToRest : R → Prop)
    (limit : ∀ r, prescribed r → follows r → oughtToRest r)
    (chosen : follows safer) : prescribed safer ∧ oughtToRest safer := by
  have right := roadToTake prudent prescribed maxim safer habitual
  exact ⟨right,limit safer right chosen⟩

-- Passions III.153–156. K includes the acknowledged grounds for praise.
def Generous {B : Type} (knows resolved : B → Prop) (x : B) := knows x ∧ resolved x

theorem noContempt {B : Type} (knows resolved : B → Prop)
    (allows contempt : B → B → Prop)
    (shared : ∀ x y, x ≠ y → knows x → resolved x → allows x y)
    (regard : ∀ x y, Generous knows resolved x → allows x y → ¬ contempt x y)
    (x : B) (g : Generous knows resolved x) :
    ∀ y, x ≠ y → allows x y ∧ ¬contempt x y := by
  intro y other
  have h := shared x y other g.1 g.2
  exact ⟨h,regard x y g h⟩

theorem conductToOthers {B : Type} (knows resolved : B → Prop)
    (allows contempt : B → B → Prop)
    (shared : ∀ x y, x ≠ y → knows x → resolved x → allows x y)
    (regard : ∀ x y, Generous knows resolved x → allows x y → ¬ contempt x y)
    (helpHighest helpful : B → Prop)
    (values : ∀ x, Generous knows resolved x → helpHighest x)
    (service : ∀ x, Generous knows resolved x → helpHighest x → helpful x)
    (x : B) (g : Generous knows resolved x) :
    helpful x ∧ ¬ ∃ y, x ≠ y ∧ contempt x y := by
  refine ⟨service x g (values x g),?_⟩
  rintro ⟨y,diff,c⟩
  exact (noContempt knows resolved allows contempt shared regard x g y diff).2 c

end Synthesis.Descartes
