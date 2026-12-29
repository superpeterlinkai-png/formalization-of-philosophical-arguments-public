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
theorem artificeInTheCause (intrinsic higher : C → P → Prop)
    (actual : ∀ c, m.original c → m.actual c)
    (source : ∀ c, m.original c → ∀ p, m.represents p → intrinsic c p ∨ higher c p)
    (has : ∀ c p, intrinsic c p ∨ higher c p → m.has c p) : Adequate m :=
  fun c o => ⟨actual c o,fun p h => has c p (source c o p h)⟩

theorem originOfTheIdea (comparison : Comparison m)
    (cause : m.actual m.ego → (∀ p, m.represents p) → ∃ c, m.original c)
    (intrinsic higher : C → P → Prop)
    (actual : ∀ c, m.original c → m.actual c)
    (source : ∀ c, m.original c → ∀ p, m.represents p → intrinsic c p ∨ higher c p)
    (has : ∀ c p, intrinsic c p ∨ higher c p → m.has c p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) :
    ∃ c, PerfectOrigin m c ∧ ¬m.deceives c :=
  exclusionOfDeceit m (originalOfUnity m comparison cause
    (artificeInTheCause m intrinsic higher actual source has)) defect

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

-- Third Meditation, pp. 53–55. R y x means that x presently depends
-- on another y, not that y is a temporal predecessor of x.
structure Conservation where
  prior : C → C → Prop
  independent : C → Prop
  thinksOfGod : C → Prop
  mine : thinksOfGod m.ego
  division : ∀ x, m.actual x → independent x ∨ ∃ y, prior y x
  carries : ∀ x y, prior y x → thinksOfGod x → m.actual y ∧ thinksOfGod y
  selfSufficient : ∀ x, independent x → thinksOfGod x → ∀ p, m.has x p

variable (chain : Conservation m)

theorem sustainedNow (med : Meditation m A) :
    m.actual m.ego ∧ ¬ chain.independent m.ego ∧
    ∃ y, chain.prior y m.ego ∧ m.actual y ∧ chain.thinksOfGod y := by
  obtain ⟨here,_,p,lack⟩ := thoughtAndLack m med.mine med.doubts med.thinks
    med.d med.act med.bearer med.idea med.knowledge med.full
  have no : ¬ chain.independent m.ego :=
    fun own => lack (chain.selfSufficient _ own chain.mine p)
  obtain ⟨y,h⟩ := (chain.division _ here).resolve_left no
  exact ⟨here,no,y,h,chain.carries _ _ h chain.mine⟩

-- Keep the link to the same present dependence throughout the induction.
inductive Upstream (r : C → C → Prop) : C → C → Prop
  | direct {y x} : r y x → Upstream r y x
  | extend {z y x} : Upstream r z y → r y x → Upstream r z x

theorem preservingSource (med : Meditation m A) (terminates : Acc chain.prior m.ego) :
    ∃ z, Upstream chain.prior z m.ego ∧ m.actual z ∧
      chain.independent z ∧ z ≠ m.ego ∧ (∀ p, m.has z p) := by
  have trace : ∀ y, Acc chain.prior y → m.actual y → chain.thinksOfGod y →
      ∃ z, (z = y ∨ Upstream chain.prior z y) ∧ m.actual z ∧
        chain.independent z ∧ (∀ p, m.has z p) := by
    intro y ac
    induction ac with
    | intro y _ ih =>
      intro real knows
      rcases chain.division y real with free|⟨w,r⟩
      · exact ⟨y,.inl rfl,real,free,chain.selfSufficient _ free knows⟩
      · obtain ⟨e,k⟩ := chain.carries _ _ r knows
        obtain ⟨z,link,h⟩ := ih w r e k
        refine ⟨z,.inr ?_,h⟩
        rcases link with rfl|step
        · exact .direct r
        · exact .extend step r
  obtain ⟨_,no,y,r,real,knows⟩ := sustainedNow m chain med
  obtain ⟨z,link,h,free,all⟩ := trace y (terminates.inv r) real knows
  refine ⟨z,?_,h,free,fun eq => no (eq ▸ free),all⟩
  rcases link with rfl|step
  · exact .direct r
  · exact .extend step r

theorem noDeceitInPreserving (med : Meditation m A) (terminates : Acc chain.prior m.ego)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) :
    ∃ z, Upstream chain.prior z m.ego ∧ m.actual z ∧
      chain.independent z ∧ z ≠ m.ego ∧ ¬ m.deceives z := by
  obtain ⟨z,h,e,f,ne,all⟩ := preservingSource m chain med terminates
  refine ⟨z,h,e,f,ne,?_⟩
  intro bad
  obtain ⟨p,absent⟩ := defect z bad
  exact absent (all p)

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

-- V. A term of C names a candidate, hence supplies no proof of actual existence.
structure Essence where
  supreme : C
  existence : P
  belongs : C → P → Prop
  immutable : C → Prop
  nature : immutable supreme
  seen : ∀ p, m.represents p → belongs supreme p
  force : ∀ x, immutable x → belongs x existence → m.actual x
  realized : ∀ x, m.actual x → ∀ p, belongs x p → m.has x p

theorem allPerfections (med : Meditation m A) (g : C) (belongs : C → P → Prop)
    (seen : ∀ p, m.represents p → belongs g p) :
    (∀ p, belongs g p) ∧ ∃ p, ¬m.has m.ego p := by
  obtain ⟨_,content,missing⟩ := thoughtAndLack m med.mine med.doubts med.thinks
    med.d med.act med.bearer med.idea med.knowledge med.full
  exact ⟨fun p => seen p (content p),missing⟩

theorem fromEssence (med : Meditation m A) (v : Essence m) :
    v.belongs v.supreme v.existence ∧ m.actual v.supreme ∧
    v.supreme ≠ m.ego ∧ ∀ p, m.has v.supreme p := by
  obtain ⟨all,p,lack⟩ := allPerfections m med v.supreme v.belongs v.seen
  have inclusion := all v.existence
  have real := v.force _ v.nature inclusion
  have complete := fun q => v.realized _ real q (all q)
  exact ⟨inclusion,real,fun eq => lack (eq ▸ complete p),complete⟩

theorem fifthAndRecall (med : Meditation m A) (v : Essence m)
    (defect : ∀ c, m.deceives c → ∃ p, ¬m.has c p)
    (j : Judgment J) (giver : C → Prop)
    (gift : ∀ c, m.actual c → (∀ p, m.has c p) → giver c)
    (fault : ∀ c x, giver c → Illuminated j x → ¬j.right x → m.deceives c)
    (recall : J → Prop) (faithful : ∀ x, recall x → Illuminated j x) :
    ¬m.deceives v.supreme ∧ ∀ x, recall x → j.right x := by
  obtain ⟨_,real,_,all⟩ := fromEssence m med v
  have honest : ¬m.deceives v.supreme := by
    intro h
    obtain ⟨p,missing⟩ := defect _ h
    exact missing (all p)
  exact ⟨honest, fun x memory => Classical.byContradiction fun bad =>
    honest (fault _ x (gift _ real all) (faithful x memory) bad)⟩

theorem retainedDemonstration (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (recall : J → Prop) (faithful : ∀ x, recall x → Illuminated j x) :
    ∀ x, recall x → j.right x :=
  fun x h => evidence m med p j link x (faithful x h)

-- Responsiones I: the existence considered possible, and the power
-- to exist of oneself, are distinct stages in the author's argument.
theorem possibleInIdea (distinct possible necessary : C → Prop) (g : C)
    (atLeast : ∀ x, distinct x → possible x)
    (only : ∀ x, necessary x → x = g) (x : C)
    (light : distinct x) (other : x ≠ g) :
    possible x ∧ ¬necessary x :=
  ⟨atLeast x light,fun req => other (only x req)⟩

theorem divisionOfIdea {I : Type} (made divides : I → Prop)
    (test : ∀ i, made i → divides i) (angle lion : I)
    (refusal : ¬divides angle) (apart : divides lion) :
    ¬made angle ∧ angle ≠ lion :=
  ⟨fun fiction => refusal (test _ fiction),fun eq => refusal (eq.symm ▸ apart)⟩

structure Power (m : Origin C P) where
  g : C
  distinct : C → Prop
  possible : C → Prop
  infinitePower : C → Prop
  ownForce : C → Prop
  always : C → Prop
  light : distinct g
  supreme : infinitePower g
  atLeast : ∀ x, distinct x → possible x
  able : ∀ x, possible x → infinitePower x → ownForce x
  naturalLight : ∀ x, ownForce x → always x
  now : ∀ x, always x → m.actual x

theorem byItsPower (q : Power m) :
    q.possible q.g ∧ q.ownForce q.g ∧ q.always q.g ∧ m.actual q.g := by
  have can := q.atLeast _ q.light
  have fromItself := q.able _ can q.supreme
  have ever := q.naturalLight _ fromItself
  exact ⟨can,fromItself,ever,q.now _ ever⟩

theorem joinedPerfections (q : Power m) (med : Meditation m A)
    (belongs : C → P → Prop)
    (seen : ∀ p, m.represents p → belongs q.g p)
    (realized : ∀ p, m.actual q.g → belongs q.g p → m.has q.g p)
    (defect : ∀ c, m.deceives c → ∃ p, ¬m.has c p) :
    q.always q.g ∧ m.actual q.g ∧ q.g ≠ m.ego ∧ ¬m.deceives q.g := by
  obtain ⟨_,_,always,actual⟩ := byItsPower m q
  obtain ⟨all,k,missing⟩ := allPerfections m med q.g belongs seen
  have full := fun p => realized p actual (all p)
  refine ⟨always,actual,fun eq => missing (eq ▸ full k),?_⟩
  intro bad
  obtain ⟨p,lack⟩ := defect _ bad
  exact lack (full p)

-- Replies I and IV. Causation in the strict sense is distinguished
-- from a reason drawn from the essence of what exists through itself.
structure Causality (C : Type) where
  produces : C → C → Prop
  other : ∀ x y, produces y x → y ≠ x
  needs : C → Prop
  nature : C → Prop
  positive : C → Prop
  finite : C → Prop
  reason : ∀ x, nature x → positive x ∧ ¬needs x
  limited : ∀ x, finite x → needs x

theorem efficientAndFormal (r : Causality C) (x : C) (own : r.nature x) :
    r.positive x ∧ ¬r.needs x ∧ ¬r.finite x ∧ ¬r.produces x x := by
  obtain ⟨p,n⟩ := r.reason x own
  exact ⟨p,n,fun h => n (r.limited _ h),fun h => r.other x x h rfl⟩

theorem natureAndExistence (r : Causality C) (q : Power m)
    (immensity : ∀ x, q.infinitePower x → q.ownForce x → r.nature x) :
    m.actual q.g ∧ q.always q.g ∧ r.positive q.g ∧ ¬r.needs q.g ∧
      ¬r.finite q.g ∧ ¬r.produces q.g q.g := by
  obtain ⟨_,own,t,e⟩ := byItsPower m q
  exact ⟨e,t,efficientAndFormal r q.g (immensity _ q.supreme own)⟩

theorem producingMe (med : Meditation m A) (r : Causality C)
    (byAnother : ∀ x y, chain.prior y x → r.produces y x) :
    ∃ y, r.produces y m.ego ∧ y ≠ m.ego ∧ m.actual y ∧ chain.thinksOfGod y := by
  obtain ⟨_,_,y,h,a,b⟩ := sustainedNow m chain med
  have eff := byAnother _ _ h
  exact ⟨y,eff,r.other _ _ eff,a,b⟩

theorem sourceAndConservation (med : Meditation m A) (terminates : Acc chain.prior m.ego)
    (r : Causality C)
    (reasonForBeing : ∀ x, chain.independent x → r.nature x)
    (defect : ∀ c, m.deceives c → ∃ p, ¬ m.has c p) :
    ∃ z, Upstream chain.prior z m.ego ∧ m.actual z ∧
      ¬ m.deceives z ∧ r.positive z ∧ ¬r.needs z ∧ ¬r.produces z z := by
  obtain ⟨z,h,e,own,_,trueTo⟩ := noDeceitInPreserving m chain med terminates defect
  obtain ⟨p,n,_,neg⟩ := efficientAndFormal r z (reasonForBeing _ own)
  exact ⟨z,h,e,trueTo,p,n,neg⟩

-- Objection IV. Strict priority concerns the justification required,
-- not clock time or the order in which two paragraphs were written.
theorem arnauldOrder {I : Type} (before : I → I → Prop)
    (strict : ∀ a b, before a b → ¬before b a)
    (god rule : I) (usesGod : before god rule) :
    ¬before rule god :=
  strict _ _ usesGod

-- Reply II. The geometrical example is conditional.
theorem geometryWithoutScience (clear doubts science : J → Prop)
    (triangle : J) (now : clear triangle) (exposed : doubts triangle)
    (stable : ∀ x, science x → ¬doubts x) :
    clear triangle ∧ ¬science triangle ∧ ¬∀ x, clear x → science x :=
  ⟨now,fun s => stable _ s exposed,fun h => stable _ (h _ now) exposed⟩

-- Reply IV. An index records what justifies assurance on each occasion.
theorem orderOfAttention {I : Type} (before : I → I → Prop)
    (strict : ∀ a b, before a b → ¬before b a)
    (attend god recall : I)
    (first : before attend god) (later : before god recall) :
    ¬before recall god ∧ attend ≠ recall := by
  have no := arnauldOrder before strict god recall later
  exact ⟨no,fun eq => no (eq ▸ first)⟩

theorem recalledAssurance (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (recall certain : J → Prop) (faithful : ∀ x, recall x → Illuminated j x)
    (knows : C → Prop)
    (attention : ∀ c, PerfectOrigin m c → ¬m.deceives c → knows c)
    (later : ∀ c, knows c → ∀ x, recall x → certain x) :
    ∃ c, PerfectOrigin m c ∧ knows c ∧ ∀ x, recall x → certain x ∧ j.right x := by
  obtain ⟨c,source,honest⟩ := reliableSource m med p
  have now := attention c source honest
  exact ⟨c,source,now,fun x h => ⟨later c now x h,
    retainedDemonstration m med p j link recall faithful x h⟩⟩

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
    ¬ recall x ∧ (∃ z, assumed z ∧ j.assent z ∧ ¬ recall z) ∧
      ¬ (∀ y, ¬ Illuminated j y → ¬ j.assent y) := by
  obtain ⟨believed,absent,_⟩ := mistakenMemory m med p j link recall faithful assumed x presumed error
  exact ⟨absent,⟨x,believed,consent,absent⟩,
    fun hold => exerciseOfWill m med p j link hold ⟨x,consent,error⟩⟩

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

-- Arnauld and Replies IV. The created knower's assurance of adequacy
-- is distinct from adequacy. Revelation is set aside explicitly.
theorem assuranceOfAdequacy (revealed knows equalPower required : Prop)
    (test : knows → revealed ∨ equalPower) (limit : ¬equalPower)
    (order : required → knows) (ordinary : ¬revealed) :
    ¬knows ∧ ¬required := by
  have no := fun h => limit ((test h).resolve_left ordinary)
  exact ⟨no,fun h => no (order h)⟩

theorem unaffirmedAttribute {F : Type} (property seen : F → Prop)
    (p : F) (has : property p) (miss : ¬seen p) :
    ¬ (∀ a, property a → seen a) :=
  fun all => miss (all p has)

theorem rightTriangle {F K : Type} (property : F → Prop) (view : K → F → Prop) (k : K) (angle squares : F)
    (right : view k angle) (equation : property squares) (overlooked : ¬view k squares)
    (reverse : ∀ j, view j squares → view j angle)
    (denial : F → Prop) (reject : ∀ p, denial p → ¬property p) :
    view k angle ∧ ¬(∀ a, property a → view k a) ∧ ¬denial squares ∧
      ¬∃ j, view j squares ∧ ¬view j angle := by
  refine ⟨right,unaffirmedAttribute property (view k) squares equation overlooked,
    fun h => reject _ h equation,?_⟩
  rintro ⟨k,h,neg⟩
  exact neg (reverse k h)

theorem completeThing {F : Type} (recognized : C → F → Prop)
    (sufficient : F → C → Prop) (whole : C → Prop)
    (criterion : ∀ x a, recognized x a → sufficient a x → whole x)
    (x : C) (a : F) (has : recognized x a) (mark : sufficient a x) :
    whole x ∧ ¬(∀ p, ¬recognized x p) :=
  ⟨criterion _ _ has mark,fun bare => bare a has⟩

theorem twoCompleteThings {F W : Type} (comparison : Comparison m)
    (origin : m.actual m.ego → (∀ p, m.represents p) → ∃ c, m.original c)
    (adequate : Adequate m) (possible : W → C → Prop)
    (recognized : C → F → Prop) (sufficient : F → C → Prop) (whole : C → Prop)
    (criterion : ∀ x a, recognized x a → sufficient a x → whole x)
    (thought extension : F) (b : C)
    (mental : recognized m.ego thought ∧ sufficient thought m.ego)
    (bodily : recognized b extension ∧ sufficient extension b)
    (without : C → C → Prop) (one : without m.ego b) (two : without b m.ego)
    (power : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x y, whole x ∧ without x y → ∃ w, possible w x ∧ ¬possible w y) :
    whole m.ego ∧ whole b ∧ m.ego ≠ b ∧
      (∃ w, possible w m.ego ∧ ¬possible w b) ∧
      (∃ w, possible w b ∧ ¬possible w m.ego) := by
  have mind := (completeThing recognized sufficient whole criterion _ _ mental.1 mental.2).1
  have body := (completeThing recognized sufficient whole criterion _ _ bodily.1 bodily.2).1
  exact ⟨mind,body,realDistinction m comparison origin adequate
    (fun x y => whole x ∧ without x y) possible b power ⟨mind,one⟩ ⟨body,two⟩⟩

theorem handAndBody (part incomplete : C → C → Prop) (complete : C → Prop)
    (relative : ∀ x y, part x y → incomplete x y)
    (hand body : C) (p : part hand body) (h : complete hand) :
    incomplete hand body ∧ ¬(∀ x y, incomplete x y → ¬complete x) :=
  ⟨relative _ _ p, fun rule => rule hand body (relative _ _ p) h⟩

theorem compositionOfMan {F : Type} (recognized : C → F → Prop)
    (sufficient : F → C → Prop) (whole : C → Prop)
    (criterion : ∀ x a, recognized x a → sufficient a x → whole x)
    (thought extension : F) (b man : C)
    (mental : recognized m.ego thought ∧ sufficient thought m.ego)
    (bodily : recognized b extension ∧ sufficient extension b)
    (part incomplete : C → C → Prop) (relative : ∀ x y, part x y → incomplete x y)
    (compose : part m.ego man ∧ part b man) :
    (whole m.ego ∧ incomplete m.ego man) ∧ (whole b ∧ incomplete b man) ∧
       ¬(∀ x y, incomplete x y → ¬whole x) := by
  have a := (completeThing recognized sufficient whole criterion _ _ mental.1 mental.2).1
  have c := (completeThing recognized sufficient whole criterion _ _ bodily.1 bodily.2).1
  obtain ⟨p,h⟩ := handAndBody part incomplete whole relative m.ego man compose.1 a
  exact ⟨⟨a,p⟩,⟨c,relative _ _ compose.2⟩,h⟩

def conceivedApart {J F : Type} (view : J → F → Prop) (x y : F) :=
  ∃ j, view j x ∧ ¬view j y

theorem genusInTheSpecies {F K : Type} (v : K → F → Prop)
    (species : F → F → Prop) (included : ∀ x y, species x y → ∀ j, v j x → v j y) :
    ∀ x y, conceivedApart v x y → ¬species x y :=
  fun x y ⟨j,h,n⟩ p => n (included x y p j h)

theorem figureAndCircle {F K : Type} (v : K → F → Prop)
    (circle figure : F) (j : K) (shape : v j figure) (omit : ¬v j circle)
    (need : ∀ u, v u circle → v u figure) :
    conceivedApart v figure circle ∧ ¬conceivedApart v circle figure :=
  ⟨⟨j,shape,omit⟩,fun ⟨u,c,n⟩ => n (need u c)⟩

theorem twoDirectionsInGeometry {F K : Type} (property : F → Prop)
    (view : K → F → Prop) (k : K) (angle squares : F)
    (right : view k angle) (equation : property squares) (overlooked : ¬view k squares)
    (reverse : ∀ j, view j squares → view j angle)
    (denial : F → Prop) (reject : ∀ p, denial p → ¬property p) :
    conceivedApart view angle squares ∧ ¬conceivedApart view squares angle ∧
      ¬denial squares ∧ ¬(∀ a, property a → view k a) := by
  obtain ⟨r,n,d,a⟩ := rightTriangle property view k angle squares right equation overlooked reverse denial reject
  exact ⟨⟨k,r,overlooked⟩,a,d,n⟩

theorem conceptOfBody {J : Type} (v : J → C → Prop) (b : C) (mental : J → Prop)
    (need : ∀ j, v j m.ego → mental j) (k : J) (body : v k b)
    (exclude : ¬mental k) : conceivedApart v b m.ego :=
  ⟨k,body,fun h => exclude (need k h)⟩

theorem neitherGenusNorSpecies {K : Type} (v : K → C → Prop)
    (species : C → C → Prop) (included : ∀ x y, species x y → ∀ j, v j x → v j y)
    (b : C) (mind : conceivedApart v m.ego b) (body : conceivedApart v b m.ego) :
    ¬species m.ego b ∧ ¬species b m.ego := by
  have test := genusInTheSpecies v species included
  exact ⟨test _ _ mind,test _ _ body⟩

theorem distinctionWithoutEnumeration {F W K : Type} (comparison : Comparison m)
    (origin : m.actual m.ego → (∀ p, m.represents p) → ∃ c, m.original c)
    (adequate : Adequate m) (possible : W → C → Prop)
    (recognized : C → F → Prop) (sufficient : F → C → Prop) (whole : C → Prop)
    (criterion : ∀ x a, recognized x a → sufficient a x → whole x)
    (thought extension : F) (b : C)
    (mental : recognized m.ego thought ∧ sufficient thought m.ego)
    (bodily : recognized b extension ∧ sufficient extension b)
    (v : K → C → Prop) (one : conceivedApart v m.ego b)
    (mark : K → Prop) (need : ∀ j, v j m.ego → mark j)
    (k : K) (corp : v k b) (exclude : ¬mark k)
    (power : ∀ c, m.actual c → (∀ p, m.has c p) →
      ∀ x y, whole x ∧ conceivedApart v x y → ∃ w, possible w x ∧ ¬possible w y) :
    m.ego ≠ b ∧
      (∃ w, possible w m.ego ∧ ¬possible w b) ∧
      (∃ w, possible w b ∧ ¬possible w m.ego) := by
  have two := conceptOfBody m v b mark need k corp exclude
  have independent := twoCompleteThings m comparison origin adequate possible recognized sufficient
    whole criterion thought extension b mental bodily (conceivedApart v) one two power
  exact independent.2.2

theorem comparisonOfTheCases {F K : Type}
    (view : K → F → Prop) (angle squares : F)
    (reverse : ∀ j, view j squares → view j angle)
    {J : Type} (v : J → C → Prop) (b : C)
    (mark : J → Prop) (need : ∀ j, v j m.ego → mark j)
    (w : J) (corp : v w b) (exclude : ¬mark w) :
    ¬ (conceivedApart v b m.ego → conceivedApart view squares angle) := by
  intro parallel
  obtain ⟨u,p,n⟩ := parallel (conceptOfBody m v b mark need w corp exclude)
  exact n (reverse u p)

theorem scopeOfTheComparison {F K T : Type} (sees : K → F → Prop)
    (circle figure : F) (j : K) (shape : sees j figure) (omit : ¬sees j circle)
    (need : ∀ u, sees u circle → sees u figure)
    (v : T → C → Prop) (b : C) (mental : T → Prop)
    (condition : ∀ u, v u m.ego → mental u) (k : T) (body : v k b)
    (exclude : ¬mental k) (species : C → C → Prop)
    (included : ∀ x y, species x y → ∀ u, v u x → v u y)
    (mind : conceivedApart v m.ego b) :
    conceivedApart sees figure circle ∧ ¬conceivedApart sees circle figure ∧
    ¬species m.ego b ∧ ¬species b m.ego ∧
    ¬(conceivedApart v m.ego b → conceivedApart sees circle figure) := by
  obtain ⟨f,c⟩ := figureAndCircle sees circle figure j shape omit need
  have apart := conceptOfBody m v b mental condition k body exclude
  obtain ⟨n,q⟩ := neitherGenusNorSpecies m v species included b mind apart
  exact ⟨f,c,n,q,fun h => c (h mind)⟩

theorem circleInExtension {F K : Type} (v : K → F → Prop)
    (circle figure ext : F) (j : K) (shape : v j figure) (omit : ¬v j circle)
    (need : ∀ u, v u circle → v u figure)
    (depends : ∀ u, v u figure → v u ext) :
    (∃ u, v u ext ∧ v u figure ∧ ¬v u circle) ∧ ¬conceivedApart v circle ext := by
  obtain ⟨⟨w,f,n⟩,requires⟩ := figureAndCircle v circle figure j shape omit need
  refine ⟨⟨w,depends w f,f,n⟩,?_⟩
  rintro ⟨k,c,h⟩
  exact requires ⟨k,c,fun g => h (depends k g)⟩

theorem extensionWithoutCircle {F K : Type} (v : K → F → Prop)
    (circle figure ext : F) (j : K) (shape : v j figure) (omit : ¬v j circle)
    (need : ∀ u, v u circle → v u figure)
    (depends : ∀ u, v u figure → v u ext)
    (motion : F) (k : K) (move : v k motion) (without : ¬v k figure)
    (space : ∀ u, v u motion → v u ext) :
    (∃ u, u ≠ k ∧ v u ext ∧ v u figure ∧ ¬v u circle) ∧
      (v k ext ∧ ¬v k circle) ∧ ¬conceivedApart v circle ext := by
  obtain ⟨⟨w,a,f,n⟩,r⟩ := circleInExtension v circle figure ext j shape omit need depends
  have different : w ≠ k := fun same => without (same ▸ f)
  exact ⟨⟨w,different,a,f,n⟩,⟨space k move,fun c => without (need k c)⟩,r⟩

theorem extensionAsTheNatureOfBody {F K : Type} (v : K → F → Prop)
    (circle figure ext : F) (j : K) (shape : v j figure) (omit : ¬v j circle)
    (need : ∀ u, v u circle → v u figure)
    (depends : ∀ u, v u figure → v u ext)
    (asNature : K → C → F → Prop) (sufficient : F → C → Prop)
    (whole : K → C → Prop)
    (criterion : ∀ u x a, (v u a ∧ asNature u x a) → sufficient a x → whole u x)
    (b : C) (mark : sufficient ext b) :
    (∃ u, v u figure ∧ ¬v u circle ∧ v u ext ∧ (asNature u b ext → whole u b)) ∧
    (∀ u, v u circle → asNature u b ext → whole u b) := by
  obtain ⟨⟨u,e,f,n⟩,contains⟩ := circleInExtension v circle figure ext j shape omit need depends
  have body (k : K) (h : v k ext) (a : asNature k b ext) :=
    (completeThing (fun x t => v k t ∧ asNature k x t)
      sufficient (whole k) (criterion k) b ext ⟨h,a⟩ mark).1
  refine ⟨⟨u,f,n,e,body u e⟩,?_⟩
  intro k c
  have incl : v k ext := Classical.byContradiction fun no => contains ⟨k,c,no⟩
  exact body k incl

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

-- VI. The same nervous transmission can be elicited in opposite conditions.
structure Thirst (W B S : Type) where
  brain : W → B
  sense : B → S
  sign : S → Prop
  benefits : W → Prop
  well : W
  ill : W
  dry : brain well = brain ill
  signal : sign (sense (brain well))
  useful : benefits well
  injurious : ¬benefits ill

theorem dropsy {W B S : Type} (t : Thirst W B S) :
    t.sign (t.sense (t.brain t.ill)) ∧ ¬t.benefits t.ill ∧
    ¬∃ test : S → Prop, ∀ w, test (t.sense (t.brain w)) ↔ t.benefits w := by
  obtain ⟨eq,limit⟩ := referredPain t.brain t.sense t.benefits t.well t.ill
    t.dry t.useful t.injurious
  exact ⟨eq ▸ t.signal,t.injurious,limit⟩

theorem ordinaryThirst {W B S : Type} (t : Thirst W B S)
    (replacement : S → Prop) (avoids : ¬replacement (t.sense (t.brain t.ill))) :
    (t.sign (t.sense (t.brain t.ill)) ∧ ¬t.benefits t.ill) ∧
    ∀ w, t.brain w = t.brain t.well → t.benefits w →
      t.sign (t.sense (t.brain w)) ∧ ¬replacement (t.sense (t.brain w)) := by
  obtain ⟨urged,wrong,_⟩ := dropsy t
  refine ⟨⟨urged,wrong⟩,?_⟩
  intro w same _
  rw [same,t.dry]
  exact ⟨urged,avoids⟩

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

theorem checkingThirst {W B S : Type} (t : Thirst W B S) (med : Meditation m A)
    (p : Principles m) (v : Scrutiny W) (gift : C → Prop)
    (given : ∀ c, PerfectOrigin m c → gift c)
    (failure : ∀ c w, gift c → v.located w → ¬ v.dream w → v.consulted w →
      ¬ v.conflict w → ¬ v.correct w → m.deceives c)
    (test : ∀ w, v.correct w → t.sign (t.sense (t.brain w)) → t.benefits w)
    (place : v.located t.ill) (link : v.joined t.ill) :
    ¬v.dream t.ill ∧ ¬(v.consulted t.ill ∧ ¬v.conflict t.ill) := by
  obtain ⟨urge,harm,_⟩ := dropsy t
  refine ⟨(wakingEpisode v _ place link).2,?_⟩
  rintro ⟨consulted,agree⟩
  have checked := closingExamination m med p v gift given failure _ place link consulted agree
  exact harm (test _ checked.2 urge)

theorem undecidedBySensation {W U : Type} (idea : W → U) (positive : W → Prop)
    (a b : W) (same : idea a = idea b) (yes : positive a) (no : ¬positive b) :
    ¬ ∃ f : U → Prop, ∀ w, f (idea w) ↔ positive w := by
  rintro ⟨f,h⟩
  exact no ((h b).mp (same ▸ (h a).mpr yes))

theorem aFeelingInMe (basis sensation mine : A → Prop)
    (ground : ∃ z, basis z) (feeling : ∀ z, basis z → sensation z)
    (within : ∀ z, basis z → mine z) :
    ∃ z, sensation z ∧ mine z := by
  obtain ⟨z,h⟩ := ground
  exact ⟨z,feeling z h,within z h⟩

theorem theOneFeelingCold (basis sensation mine thinks : A → Prop)
    (ground : ∃ z, basis z) (feeling : ∀ z, basis z → sensation z)
    (within : ∀ z, basis z → mine z)
    (thinking : ∀ z, sensation z → thinks z)
    (bearer : ¬ m.actual m.ego → ∀ z, thinks z → ¬ mine z) :
    m.actual m.ego := by
  obtain ⟨z,s,h⟩ := aFeelingInMe basis sensation mine ground feeling within
  exact thoughtPresent m mine thinks bearer ⟨z,h,thinking z s⟩

theorem feelingUnderPrivation (basis sensation mine outside : A → Prop)
    (ground : ∃ z, basis z) (feeling : ∀ z, basis z → sensation z)
    (within : ∀ z, basis z → mine z) {lack positive : Prop}
    (inner : lack → ∀ z, sensation z → ¬ outside z)
    (privative : lack → ¬positive) :
    lack → ∃ z, sensation z ∧ mine z ∧ ¬outside z ∧ ¬(mine z → positive) := by
  intro d
  obtain ⟨z,s,h⟩ := aFeelingInMe basis sensation mine ground feeling within
  exact ⟨z,s,h,inner d z s,fun f => privative d (f h)⟩

theorem occasionToJudge {obscure discern occasion material : Prop}
    (dim : obscure → ¬discern) (source : ¬discern → occasion)
    (sense : occasion → material) :
    obscure → ¬discern ∧ occasion ∧ material :=
  fun h => ⟨dim h,source (dim h),sense (source (dim h))⟩

theorem whatTheSensesLeaveOpen {W U : Type} (idea : W → U) (positive : W → Prop)
    (a b : W) (same : idea a = idea b) (yes : positive a) (no : ¬positive b)
    {occasion material : Prop}
    (source : (¬ ∃ f : U → Prop, ∀ w, f (idea w) ↔ positive w) → occasion)
    (sense : occasion → material) : material :=
  (occasionToJudge (fun h => undecidedBySensation idea positive a b h yes no) source sense same).2.2

theorem assentingInTheDark (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (fault : J → Prop) (misuse : ∀ y, ¬ Illuminated j y → j.assent y → fault y)
    (x : J) (wrong : ¬j.right x) (yes : j.assent x) :
    ¬Illuminated j x ∧ fault x ∧ ¬(∀ y, ¬ Illuminated j y → ¬j.assent y) := by
  have dim := fun h => wrong (evidence m med p j link x h)
  exact ⟨dim,misuse x dim yes,fun hold => exerciseOfWill m med p j link hold ⟨x,yes,wrong⟩⟩

theorem coldAndAssent (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (fault : J → Prop) (misuse : ∀ y, ¬ Illuminated j y → j.assent y → fault y)
    (x : J) {W U : Type} (idea : W → U) (positive : W → Prop)
    (a b : W) (same : idea a = idea b) (yes : positive a) (no : ¬positive b)
    {occasion material : Prop}
    (source : (¬ ∃ f : U → Prop, ∀ w, f (idea w) ↔ positive w) → occasion)
    (sense : occasion → material) (content : j.right x → positive b) :
    material ∧ (j.assent x → ¬j.right x ∧ ¬Illuminated j x ∧ fault x) := by
  have e := fun h => no (content h)
  refine ⟨whatTheSensesLeaveOpen idea positive a b same yes no source sense,fun consent => ?_⟩
  have g := assentingInTheDark m med p j link fault misuse x e consent
  exact ⟨e,g.1,g.2.1⟩

theorem thirstInTheReplies {W B S : Type} (t : Thirst W B S) (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (fault : J → Prop) (misuse : ∀ y, ¬ Illuminated j y → j.assent y → fault y)
    (x : J) {occasion : Prop}
    (urge : t.sign (t.sense (t.brain t.ill)) → ¬t.benefits t.ill → occasion)
    (content : j.right x → t.benefits t.ill) :
    occasion ∧ ¬j.right x ∧ (j.assent x → ¬Illuminated j x ∧ fault x) := by
  obtain ⟨drink,harm,_⟩ := dropsy t
  have e := fun h => harm (content h)
  refine ⟨urge drink harm,e,fun consent => ?_⟩
  have g := assentingInTheDark m med p j link fault misuse x e consent
  exact ⟨g.1,g.2.1⟩

theorem fabricatedGods (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (fault : J → Prop) (misuse : ∀ y, ¬ Illuminated j y → j.assent y → fault y)
    (x : J) {occasion material : Prop} (sense : occasion → material)
    (matter : occasion) (yes : j.assent x) (wrong : ¬j.right x) :
    material ∧ ¬Illuminated j x ∧ fault x := by
  have h := assentingInTheDark m med p j link fault misuse x wrong yes
  exact ⟨sense matter,h.1,h.2.1⟩

theorem relativeOccasions {I W B : Type} (thirst : Thirst W B I)
    (less atMost : I → I → Prop) (g c : I)
    {lack : Prop} (sense : lack → less g c) (empty : lack)
    (appetite : thirst.sign (thirst.sense (thirst.brain thirst.ill)) →
      ¬thirst.benefits thirst.ill → atMost c (thirst.sense (thirst.brain thirst.ill)))
    (trans : ∀ x y z, less x y → atMost y z → less x z) :
    less g (thirst.sense (thirst.brain thirst.ill)) := by
  obtain ⟨signal,harm,_⟩ := dropsy thirst
  exact trans g c _ (sense empty) (appetite signal harm)

theorem lowestDegree (le : J → J → Prop) (noGround indifferent : J → Prop)
    (a : J) (even : noGround a)
    (balanced : ∀ x, noGround x → indifferent x)
    (lowest : ∀ x, indifferent x → ∀ y, le x y) :
    ∀ y, le a y :=
  lowest a (balanced a even)

theorem theLightOfTheCogito (le : J → J → Prop) (noGround indifferent : J → Prop)
    (a : J) (even : noGround a)
    (balanced : ∀ x, noGround x → indifferent x)
    (lowest : ∀ x, indifferent x → ∀ y, le x y)
    (q : J) (clear inclination : J → Prop) (light : clear q)
    (inclines : ∀ x, clear x → inclination x)
    (gain : ∀ x, inclination x → ¬∀ y, le x y)
    (trans : ∀ x y z, le x y → le y z → le x z) :
    le a q ∧ ¬le q a := by
  have h := lowestDegree le noGround indifferent a even balanced lowest
  exact ⟨h q,fun rev => gain q (inclines q light) (fun y => trans _ _ _ rev (h y))⟩

theorem restraintWhileConsidering (med : Meditation m A) (p : Principles m)
    (j : Judgment J) (link : Attribution m j)
    (fault : J → Prop) (misuse : ∀ y, ¬ Illuminated j y → j.assent y → fault y)
    (x : J) {positiveAtB : Prop} (no : ¬ positiveAtB)
    (content : j.right x → positiveAtB) (yes : j.assent x)
    (openChoice : J → Prop) (deliberates : ∀ y, ¬Illuminated j y → openChoice y) :
    openChoice x ∧ fault x := by
  obtain ⟨unseen,f,_⟩ := assentingInTheDark m med p j link fault misuse x
    (fun h => no (content h)) yes
  exact ⟨deliberates x unseen,f⟩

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

-- Letters, 4 and 18 August 1645. Most sustained satisfaction requires
-- actual effort as well as firmness; mere absence of a good is not a fault.
theorem groundsForRegret {T : Type} (dictates done : T → Prop) (grounds : Prop)
    (obeys : ∀ t, dictates t → done t)
    (fault : grounds → ∃ t, dictates t ∧ ¬ done t) :
    ¬ (∃ t, dictates t ∧ ¬ done t) ∧ ¬grounds := by
  have none : ¬ ∃ t, dictates t ∧ ¬ done t :=
    fun ⟨t,d,n⟩ => n (obeys t d)
  exact ⟨none,fun g => none (fault g)⟩

theorem quietInConscience {T : Type} (dictates done : T → Prop)
    (grounds restless prevented : Prop)
    (obeys : ∀ t, dictates t → done t)
    (fault : grounds → ∃ t, dictates t ∧ ¬ done t)
    (limit : ¬restless) (obstacle : prevented → restless ∨ grounds) :
    ¬grounds ∧ ¬prevented := by
  have none := (groundsForRegret dictates done grounds obeys fault).2
  exact ⟨none,fun h => (obstacle h).elim limit none⟩

theorem lastingContentment {B : Type} (knows resolved sound firm effort resolve : B → Prop)
    (needed : ∀ x, sound x → firm x) (includesBoth : ∀ x, firm x → effort x ∧ resolve x)
    (allows contempt : B → B → Prop)
    (shared : ∀ x y, x ≠ y → knows x → resolved x → allows x y)
    (regard : ∀ x y, Generous knows resolved x → allows x y → ¬ contempt x y)
    (x : B) (lasting : sound x) (recognizes : knows x)
    (aware : resolve x → resolved x) :
    effort x ∧ Generous knows resolved x ∧ ∀ y, x ≠ y → ¬ contempt x y := by
  obtain ⟨work,will⟩ := includesBoth x (needed x lasting)
  have g : Generous knows resolved x := ⟨recognizes,aware will⟩
  exact ⟨work,g,fun y other => (noContempt knows resolved allows contempt
    shared regard x g y other).2⟩

end Synthesis.Descartes
