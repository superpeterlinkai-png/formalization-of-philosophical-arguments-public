import chapters.Aristotle

namespace Synthesis.Aristotle
open Roundtrip.Aristotle
set_option autoImplicit false

variable {E L V X : Type}

-- F includes indirect "for the sake of" relations among the ends considered.
structure Ends (E : Type) where
  forSake : E → E → Prop
  chosen : E → Prop
  happiness : E
  own : chosen happiness
  finality : Terminal forSake happiness
  ordered : ∀ x, Reaches forSake x happiness

def Complete (e : Ends E) (x : E) :=
  e.chosen x ∧ Terminal e.forSake x

theorem finalEnd (e : Ends E) :
    ∀ x, Complete e x ↔ x = e.happiness :=
  ultimateEnd e.forSake e.chosen e.happiness e.own e.finality e.ordered

theorem chosenAlsoForHappiness (e : Ends E) (x : E)
    (intrinsic : e.chosen x) (other : x ≠ e.happiness) :
    e.forSake x e.happiness ∧ ¬ Terminal e.forSake x :=
  ⟨(e.ordered x).resolve_left other,fun stop => other ((finalEnd e x).mp ⟨intrinsic,stop⟩)⟩

inductive LifeKind where
  | nutrition
  | perception
  | reason

theorem humanFunction (work : LifeKind) (shared : LifeKind → Prop)
    (proper : ¬ shared work) (plants : shared .nutrition) (animals : shared .perception) :
    work = .reason := by
  cases work with
  | nutrition => exact False.elim (proper plants)
  | perception => exact False.elim (proper animals)
  | reason => rfl

-- "attains" concerns the complete good. The text treats a whole life as a condition.
structure FunctionAccount (e : Ends E) (L V : Type) where
  work : LifeKind
  shared : LifeKind → Prop
  proper : ¬ shared work
  plants : shared .nutrition
  animals : shared .perception
  attains : L → E → Prop
  well : L → LifeKind → Prop
  whole : L → Prop
  acts : L → LifeKind → V → Prop
  best : V → Prop
  achievement : ∀ l x, Complete e x → attains l x → well l work
  excellence : ∀ l, well l work → ∃ v, acts l work v ∧ best v
  life : ∀ l, attains l e.happiness → whole l

theorem excellentActivity (e : Ends E) (a : FunctionAccount e L V)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ ∃ v, a.acts l .reason v ∧ a.best v := by
  have w := humanFunction a.work a.shared a.proper a.plants a.animals
  have good := a.achievement l e.happiness ((finalEnd e _).mpr rfl) happy
  have acts := a.excellence l good
  rw [w] at acts
  exact ⟨a.life l happy,acts⟩

theorem possessionAlone (e : Ends E) (a : FunctionAccount e L V)
    (l : L) (has : L → V → Prop)
    (possesses : ∃ v, has l v)
    (inactive : ¬ ∃ v, a.acts l .reason v) :
    (∃ v, has l v) ∧ ¬ a.attains l e.happiness := by
  refine ⟨possesses,?_⟩
  intro happy
  obtain ⟨v,act,_⟩ := (excellentActivity e a l happy).2
  exact inactive ⟨v,act⟩

-- X indexes actions together with their agents and occasions.
structure Choice (X : Type) where
  well : X → Prop
  knows : X → Prop
  forItself : X → Prop
  stable : X → Prop
  chooses : X → Prop
  voluntary : X → Prop
  deliberated : X → Prop
  upToUs : X → Prop
  character : ∀ x, well x → knows x ∧ chooses x ∧ forItself x ∧ stable x
  voluntaryChoice : ∀ x, chooses x → voluntary x
  desired : ∀ x, chooses x → deliberated x ∧ upToUs x

theorem doingJustly (c : Choice X) (x : X) (justly : c.well x) :
    c.knows x ∧ c.chooses x ∧ c.forItself x ∧ c.stable x ∧
    c.voluntary x ∧ c.deliberated x ∧ c.upToUs x := by
  obtain ⟨knows,chosen,own,stable⟩ := c.character x justly
  exact ⟨knows,chosen,own,stable,c.voluntaryChoice x chosen,c.desired x chosen⟩

theorem practicalSuccess (c : Choice X)
    (rightDesire trueThought sameObject : X → Prop)
    (goodChoice : ∀ x, c.well x → c.chooses x →
      rightDesire x ∧ trueThought x ∧ sameObject x)
    (x : X) (justly : c.well x) :
    c.upToUs x ∧ c.deliberated x ∧ rightDesire x ∧ trueThought x ∧ sameObject x := by
  obtain ⟨_,chosen,_,_,_,thought,power⟩ := doingJustly c x justly
  exact ⟨power,thought,goodChoice x justly chosen⟩

theorem endsAndMeans (c : Choice X)
    (rightDesire trueThought sameObject : X → Prop)
    (goodChoice : ∀ x, c.well x → c.chooses x →
      rightDesire x ∧ trueThought x ∧ sameObject x)
    (virtue prudence rightEnd rightMeans : X → Prop)
    (strict : ∀ x, c.well x → virtue x)
    (joined : ∀ x, virtue x → prudence x)
    (aim : ∀ x, c.well x → virtue x → rightEnd x)
    (means : ∀ x, c.well x → prudence x → rightMeans x)
    (x : X) (justly : c.well x) :
    virtue x ∧ prudence x ∧ rightEnd x ∧ rightMeans x ∧
      rightDesire x ∧ trueThought x ∧ sameObject x := by
  have v := strict x justly
  have p := joined x v
  exact ⟨v,p,aim x justly v,means x justly p,
    (practicalSuccess c rightDesire trueThought sameObject goodChoice x justly).2.2⟩

-- Posterior Analytics II.19, Metaphysics I.1, EN VI.7.
-- The cases are those remembered. The general judgment is an additional
-- acquisition. No universal rule is inferred by enumerating cases.
theorem oneExperience {D : Type} (remembered : D → Prop)
    (repeated experience settled art : Prop)
    (many : repeated) (retained : repeated → ∃ x, remembered x)
    (forms : repeated → experience)
    (universal : experience → settled → art) :
    (∃ x, remembered x) ∧ experience ∧ (settled → art) :=
  ⟨retained many,forms many,universal (forms many)⟩

theorem inThisCase {D : Type} (ofKind helps : D → Prop)
    (general : ∀ x, ofKind x → helps x) (x : D) (here : ofKind x) :
    ofKind x ∧ helps x := ⟨here,general x here⟩

theorem lightFood {D : Type} (light digestible healthy : D → Prop)
    (use : ∀ x, light x → digestible x ∧ healthy x) (bird : D) :
    light bird → light bird ∧ digestible bird ∧ healthy bird :=
  inThisCase light (fun x => digestible x ∧ healthy x) use bird

-- APo I.2–3. Priority below is unqualified, in one order of explanation.
structure Explanation (D : Type) where
  prior : D → D → Prop
  premise : D → D → Prop
  before : ∀ p q, premise p q → prior p q
  asymmetric : ∀ p q, prior p q → ¬ prior q p

variable {D : Type}
def initial (d : Explanation D) (p : D) := ¬ ∃ r, d.prior r p
def demonstrated (d : Explanation D) (q : D) := ∃ p, d.premise p q

theorem noExchange (d : Explanation D) (p q : D) (h : d.premise p q) :
    d.prior p q ∧ ¬ d.premise q p := by
  have e := d.before p q h
  exact ⟨e,fun back => d.asymmetric p q e (d.before q p back)⟩

theorem immediatePrinciple (d : Explanation D) (p : D) (h : initial d p) :
    ¬ demonstrated d p := by
  rintro ⟨q,pr⟩
  exact h ⟨q,(noExchange d q p pr).1⟩

-- EN VI.6. The four candidates at the end of the chapter are candidates
-- for apprehending principles as such, not a list of all human capacities.
inductive Grasp where
  | science | practical | wisdom | intellect

theorem intellectOfPrinciples (d : Explanation D) (p : D)
    (h : initial d p) (k : Grasp)
    (byProof : k = .science → demonstrated d p)
    (invariable : k ≠ .practical) (notComposite : k ≠ .wisdom) :
    k = .intellect ∧ ¬ demonstrated d p := by
  have n := immediatePrinciple d p h
  refine ⟨?_,n⟩
  cases k with
  | science => exact False.elim (n (byProof rfl))
  | practical => exact False.elim (invariable rfl)
  | wisdom => exact False.elim (notComposite rfl)
  | intellect => rfl

theorem wisdomAndKnowledge (d : Explanation D) (p q : D) (k : Grasp)
    (h : initial d p) (fromP : d.premise p q)
    (byProof : k = .science → demonstrated d p)
    (invariable : k ≠ .practical) (notComposite : k ≠ .wisdom) :
    k = .intellect ∧ ¬ demonstrated d p ∧ demonstrated d q ∧ ¬ d.premise q p := by
  obtain ⟨i,n⟩ := intellectOfPrinciples d p h k byProof invariable notComposite
  exact ⟨i,n,⟨p,fromP⟩,(noExchange d p q fromP).2⟩


-- EN III.3, De anima III.10 and De motu animalium 7.
-- The predicates record what is sought in this deliberation, not material
-- implication from being one possible means to being the only means.
structure Search (M : Type) where
  wanted : M → Prop
  considered : M → Prop
  needs : M → M → Prop
  last : M → Prop
  firstToDo : M → Prop
  start : ∀ x, wanted x → considered x
  back : ∀ x y, considered x → needs x y → considered y
  turn : ∀ y, considered y → last y → firstToDo y

variable {M : Type}
theorem orderOfInquiry (s : Search M) (z b a : M) (zGoal : s.wanted z)
    (zb : s.needs z b) (ba : s.needs b a) :
    s.considered z ∧ s.considered b ∧ s.considered a := by
  have first := s.start z zGoal
  have second := s.back z b first zb
  exact ⟨first,second,s.back b a second ba⟩

theorem firstInAction (s : Search M) (z b a : M) (h : s.wanted z)
    (zb : s.needs z b) (ba : s.needs b a) (last : s.last a) :
    s.considered a ∧ s.firstToDo a := by
  have seen := (orderOfInquiry s z b a h zb ba).2.2
  exact ⟨seen,s.turn a seen last⟩

theorem makingTheCloak (s : Search M) (cloak b a : M)
    (coverNeed cloakCovers cloakNeed : Prop)
    (need : coverNeed) (covers : cloakCovers)
    (specify : coverNeed → cloakCovers → cloakNeed)
    (makeWhatIsNeeded : cloakNeed → s.wanted cloak)
    (toB : s.needs cloak b) (toA : s.needs b a) (last : s.last a)
    (free acts : M → Prop) (possible : free a)
    (proceeds : ∀ u, s.firstToDo u → free u → acts u) :
    cloakNeed ∧ s.wanted cloak ∧ s.firstToDo a ∧ acts a := by
  have garment := specify need covers
  have endGoal := makeWhatIsNeeded garment
  have beginWith := (firstInAction s cloak b a endGoal toB toA last).2
  exact ⟨garment,endGoal,beginWith,proceeds a beginWith possible⟩

-- VIII.2–3. L indexes the lives of the persons in the argument.
structure Fellowship (L : Type) where
  friends : L → L → Prop
  excellent : L → L → Prop
  wishesGood : L → L → Prop
  onAccountOfOther : L → L → Prop
  awareOfReturn : L → L → Prop
  personal : ∀ x y, excellent x y → friends x y ∧
    onAccountOfOther x y ∧ onAccountOfOther y x
  reciprocity : ∀ x y, friends x y → wishesGood x y ∧ wishesGood y x ∧
    awareOfReturn x y ∧ awareOfReturn y x

theorem reciprocalCare (f : Fellowship L) (x y : L) (h : f.excellent x y) :
    (f.wishesGood x y ∧ f.onAccountOfOther x y ∧ f.awareOfReturn x y) ∧
    (f.wishesGood y x ∧ f.onAccountOfOther y x ∧ f.awareOfReturn y x) := by
  obtain ⟨friends,xy,yx⟩ := f.personal x y h
  obtain ⟨a,b,c,d⟩ := f.reciprocity x y friends
  exact ⟨⟨a,xy,c⟩,b,yx,d⟩

-- IX.9, 1170a. Restrict the argument about awareness to the perceptual
-- and thinking activity presently exercised, not the entirety of a life.
structure Awareness (e : Ends E) (a : FunctionAccount e L V) where
  thinksOrPerceives : L → V → Prop
  aware : L → V → Prop
  awareOfLiving : L → Prop
  fineLife : L → Prop
  enjoysLiving : L → Prop
  prizesLiving : L → Prop
  exercise : ∀ x v, a.acts x .reason v → a.best v → thinksOrPerceives x v
  reflexive : ∀ x v, thinksOrPerceives x v → aware x v
  living : ∀ x v, thinksOrPerceives x v → aware x v → awareOfLiving x
  pleasure : ∀ x, fineLife x → awareOfLiving x → enjoysLiving x
  desirable : ∀ x, fineLife x → enjoysLiving x → prizesLiving x

variable {e : Ends E} {a : FunctionAccount e L V}

theorem awareOfActivity (b : Awareness e a) (x : L) (h : a.attains x e.happiness) :
    ∃ v, a.acts x .reason v ∧ b.aware x v ∧ b.awareOfLiving x := by
  obtain ⟨_,v,act,best⟩ := excellentActivity e a x h
  have occurs := b.exercise x v act best
  have own := b.reflexive x v occurs
  exact ⟨v,act,own,b.living x v occurs own⟩

theorem ownLife (b : Awareness e a) (x : L) (h : a.attains x e.happiness)
    (good : b.fineLife x) : b.enjoysLiving x ∧ b.prizesLiving x := by
  obtain ⟨_,_,_,live⟩ := awareOfActivity b x h
  have pleasant := b.pleasure x good live
  exact ⟨pleasant,b.desirable x good pleasant⟩

-- Metaphysics H.6, De anima II.1. The two maps identify the
-- concrete bearer under descriptions in different types.
variable {Body Soul : Type}
structure Embodiment (Body Soul L : Type) where
  asMatter : Body → L
  asForm : Soul → L
  proximate : Body → Soul → Prop
  first : Body → Soul → Prop
  unity : ∀ m f, proximate m f → asMatter m = asForm f
  organized : ∀ m f, first m f → proximate m f

theorem livingWhole (u : Embodiment Body Soul L) (m : Body) (f : Soul)
    (soul : u.first m f) :
    u.asMatter m = u.asForm f ∧ ∀ Q : L → Prop, Q (u.asMatter m) ↔ Q (u.asForm f) := by
  have same := u.unity m f (u.organized m f soul)
  exact ⟨same,fun Q => by rw [same]⟩

theorem subjectOfAwareness (b : Awareness e a) (u : Embodiment Body Soul L)
    (m : Body) (f : Soul) (soul : u.first m f)
    (life : a.attains (u.asMatter m) e.happiness) :
    ∃ v, a.acts (u.asMatter m) .reason v ∧ b.aware (u.asForm f) v ∧
      b.awareOfLiving (u.asForm f) := by
  obtain ⟨v,h,k,r⟩ := awareOfActivity b _ life
  have transfer := (livingWhole u m f soul).2
  exact ⟨v,h,(transfer (fun x => b.aware x v)).mp k,(transfer _).mp r⟩

-- Physics III.1. Fix the material and one building project.
theorem actualityOfBuilding {Stage : Type}
    (working available building house moves : Stage → Prop)
    (subject : ∀ t, working t → available t)
    (eitherWay : ∀ t, working t → building t ∨ house t)
    (ends : ∀ t, house t → ¬ available t)
    (motion : ∀ t, building t → moves t)
    (t : Stage) (underway : working t) :
    building t ∧ moves t ∧ ¬ house t := by
  have n : ¬ house t := fun h => ends t h (subject t underway)
  have act := (eitherWay t underway).resolve_right n
  exact ⟨act,motion t act,n⟩

-- Phys. IV.11 and IV.12. Order is discerned in a change.
structure Reckoning (T M : Type) where
  earlier : T → T → Prop
  counted : M → T → T → Prop
  elapses : T → T → Prop
  motion : M → Prop
  marks : ∀ m i j, counted m i j → earlier i j ∧ motion m
  number : ∀ i j, elapses i j ↔ ∃ m, counted m i j

variable {T M : Type}

theorem numberedChange (r : Reckoning T M) (i j : T) (span : r.elapses i j) :
    r.earlier i j ∧ ∃ m, r.motion m ∧ r.counted m i j := by
  obtain ⟨m,h⟩ := (r.number i j).mp span
  exact ⟨(r.marks m i j h).1,m,(r.marks m i j h).2,h⟩

theorem measuredBuilding (r : Reckoning T M)
    (working available building house : M → Prop)
    (subject : ∀ t, working t → available t)
    (eitherWay : ∀ t, working t → building t ∨ house t)
    (ends : ∀ t, house t → ¬ available t)
    (motion : ∀ t, building t → r.motion t)
    (inTime : ∀ t, r.motion t → ∃ i j, r.counted t i j)
    (t : M) (underway : working t) :
    building t ∧ ¬ house t ∧ ∃ i j, r.earlier i j ∧ r.elapses i j ∧ r.counted t i j := by
  obtain ⟨act,h,n⟩ := actualityOfBuilding working available building house r.motion
    subject eitherWay ends motion t underway
  obtain ⟨i,j,count⟩ := inTime t h
  exact ⟨act,n,i,j,(r.marks t i j count).1,(r.number i j).mpr ⟨t,count⟩,count⟩

-- Physics VI.1. The putative constituents of a continuum must meet.
theorem partlessLimits (limit proper : Prop) (distinct : limit → proper)
    (partless : ¬ proper) : ¬ limit :=
  fun h => partless (distinct h)

theorem noPointSum (composed join touch limit proper whole apart : Prop)
    (meet : composed → join ∨ touch) (one : join → limit)
    (distinct : limit → proper) (partless : ¬ proper)
    (contact : touch → proper ∨ whole) (overlap : whole → ¬ apart)
    (parts : composed → apart) : ¬ composed := by
  intro h
  have no := partlessLimits limit proper distinct partless
  cases meet h with
  | inl j => exact no (one j)
  | inr t => exact (contact t).elim partless (fun a => overlap a (parts h))

-- VI.2. Each time is available to a slower mover. Re-use the
-- same pair over the shorter distance covered in the shorter time.
structure Race (r : Reckoning T M) (D : Type) where
  slow : T → T → D → Prop
  fast : T → T → D → Prop
  less : D → D → Prop
  available : ∀ i j, r.elapses i j → ∃ d, slow i j d
  comparison : ∀ i j d, slow i j d → ∃ u, fast i u d ∧ r.elapses i u ∧
    (r.elapses u j ∨ u = j ∨ r.elapses j u)
  ahead : ∀ i u d, fast i u d → ∃ e, slow i u e ∧ less e d
  excluded : ∀ i j u d e, slow i j d → slow i u e →
    (u = j ∨ r.elapses j u) → ¬ less e d

section
variable {D : Type} (r : Reckoning T M) (q : Race r D)

theorem earlierArrival (i j : T) (d : D) (run : q.slow i j d) :
    ∃ u e, r.elapses i u ∧ r.elapses u j ∧ q.fast i u d ∧ q.slow i u e ∧ q.less e d := by
  obtain ⟨u,h,time,ord⟩ := q.comparison i j d run
  obtain ⟨e,sl,lt⟩ := q.ahead i u d h
  exact ⟨u,e,time,ord.resolve_right (fun bad => q.excluded i j u d e run sl bad lt),h,sl,lt⟩

def Further (i : T) : Nat → T → D → Prop
  | 0,j,d => q.slow i j d
  | n+1,j,d => q.slow i j d ∧ ∃ u e, r.elapses i u ∧ r.elapses u j ∧
      q.fast i u d ∧ q.less e d ∧ Further i n u e

theorem alternateCuts (i j : T) (d : D) (run : q.slow i j d) (n : Nat) :
    Further r q i n j d := by
  induction n generalizing j d with
  | zero => exact run
  | succ n ih =>
    obtain ⟨u,e,a,b,h,sl,lt⟩ := earlierArrival r q i j d run
    exact ⟨run,u,e,a,b,h,lt,ih u e sl⟩

-- The two resulting durations can themselves be taken for division.
def Divisions {S : Type} (span : S → S → Prop) : Nat → S → S → Prop
  | 0,i,j => span i j
  | n+1,i,j => ∃ u, Divisions span n i u ∧ Divisions span n u j

theorem measuredParts (i j : T) (span : r.elapses i j) (q' : Race r D) :
    ∃ u, r.elapses i u ∧ r.elapses u j ∧ r.earlier i u ∧ r.earlier u j := by
  obtain ⟨d,h⟩ := q'.available _ _ span
  obtain ⟨u,_,a,b,_⟩ := earlierArrival r q' i j d h
  exact ⟨u,a,b,(numberedChange r i u a).1,(numberedChange r u j b).1⟩

theorem timeContinuous (q' : Race r D) (i j : T) (span : r.elapses i j) (n : Nat) :
    Divisions r.elapses n i j := by
  induction n generalizing i j with
  | zero => exact span
  | succ n ih =>
    obtain ⟨u,h,g,_⟩ := measuredParts r i j span q'
    exact ⟨u,ih _ _ h,ih _ _ g⟩

theorem noLeastDuration (q' : Race r D) (i j : T) (span : r.elapses i j) :
    ¬ (∀ u, r.elapses i u → ¬ r.elapses u j) := by
  obtain ⟨u,h,g⟩ : ∃ u, r.elapses i u ∧ r.elapses u j := timeContinuous r q' i j span 1
  exact fun least => least u h g

-- VI.4. A single uninterrupted motion, indexed by its bounds.
theorem motionByTime (q' : Race r D) (i j : T) (m : M) (act : r.counted m i j)
    (restrict : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      r.counted m a u ∧ r.counted m u b) (n : Nat) :
    Divisions (r.counted m) n i j := by
  induction n generalizing i j with
  | zero => exact act
  | succ n ih =>
    have time := (r.number i j).mpr ⟨m,act⟩
    obtain ⟨u,l,h,_⟩ := measuredParts r i j time q'
    obtain ⟨a,b⟩ := restrict _ _ u act l h
    exact ⟨u,ih _ _ a,ih _ _ b⟩

theorem boundedPassage (q' : Race r D) (i j : T) (d : D) (run : q'.slow i j d)
    (span : r.elapses i j) (finiteEnds : T → T → Prop) (ends : finiteEnds i j) :
    finiteEnds i j ∧ (∀ n, Further r q' i n j d) ∧
    (∀ n, Divisions r.elapses n i j) :=
  ⟨ends,alternateCuts r q' i j d run,timeContinuous r q' i j span⟩

theorem distanceByTime {X : Type} (q' : Race r D) (i j : T) (m : M)
    (act : r.counted m i j)
    (restrict : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      r.counted m a u ∧ r.counted m u b)
    (atPlace : T → X) (length : X → X → Prop)
    (cross : ∀ a b, r.counted m a b → length (atPlace a) (atPlace b))
    (n : Nat) : Divisions length n (atPlace i) (atPlace j) := by
  have transfer : ∀ k a b, Divisions (r.counted m) k a b →
      Divisions length k (atPlace a) (atPlace b) := by
    intro k
    induction k with
    | zero => exact cross
    | succ k ih =>
      intro a b h
      obtain ⟨u,l,g⟩ := h
      exact ⟨atPlace u,ih a u l,ih u b g⟩
  exact transfer n i j (motionByTime r q' i j m act restrict n)
end

-- VI.1 and the express reference to it at 232a23.
structure GapTest (cut : Prop) where
  atoms : Prop
  join : Prop
  touch : Prop
  limit : Prop
  proper : Prop
  whole : Prop
  apart : Prop
  division : cut ∨ atoms
  meet : atoms → join ∨ touch
  one : join → limit
  distinct : limit → proper
  partless : ¬ proper
  contact : touch → proper ∨ whole
  overlap : whole → ¬ apart
  parts : atoms → apart

theorem insideTheLead {D : Type} (lt : D → D → Prop) (e d : D)
    (test : GapTest (∃ h, lt e h ∧ lt h d)) : ∃ h, lt e h ∧ lt h d :=
  test.division.resolve_right
    (noPointSum _ _ _ _ _ _ _ test.meet test.one test.distinct test.partless
      test.contact test.overlap test.parts)

structure Lead (r : Reckoning T M) (D : Type) where
  slow : T → T → D → Prop
  fast : T → T → D → Prop
  less : D → D → Prop
  ahead : ∀ i j e, slow i j e → ∃ d, fast i j d ∧ less e d
  gap : ∀ e d, less e d → GapTest (∃ h, less e h ∧ less h d)
  shorter : ∀ i j d h, fast i j d → less h d →
    ∃ u, fast i u h ∧ r.elapses i u ∧ r.elapses u j
  order : ∀ a b c, r.elapses a b → r.elapses b c → r.elapses a c

variable {r : Reckoning T M}

theorem fartherInLess (p : Lead r D) (i j : T) (e : D) (run : p.slow i j e) :
    ∃ h u, p.less e h ∧ p.fast i u h ∧ r.elapses i u ∧ r.elapses u j := by
  obtain ⟨d,f,l⟩ := p.ahead i j e run
  obtain ⟨h,a,b⟩ := insideTheLead p.less e d (p.gap e d l)
  obtain ⟨u,k,t⟩ := p.shorter i j d h f b
  exact ⟨h,u,a,k,t⟩

theorem sameCourseInLess (p : Lead r D) (i j : T) (e : D) (run : p.slow i j e) :
    ∃ v, p.fast i v e ∧ r.elapses i v ∧ r.elapses v j := by
  obtain ⟨h,u,a,k,_,l⟩ := fartherInLess p i j e run
  obtain ⟨v,f,t,g⟩ := p.shorter i u h e k a
  exact ⟨v,f,t,p.order v u j g l⟩

theorem cutsFromTheLead (p : Lead r D)
    (travel : ∀ a b, r.elapses a b → ∃ d, p.slow a b d)
    (behind : ∀ a b d, p.fast a b d → ∃ e, p.slow a b e ∧ p.less e d)
    (excluded : ∀ a b u d e, p.slow a b d → p.slow a u e →
      (u = b ∨ r.elapses b u) → ¬ p.less e d)
    (i j : T) (span : r.elapses i j) (n : Nat) : Divisions r.elapses n i j := by
  let q : Race r D := ⟨p.slow,p.fast,p.less,travel,fun a b d run => by
    obtain ⟨v,f,t,g⟩ := sameCourseInLess p a b d run
    exact ⟨v,f,t,Or.inl g⟩,behind,excluded⟩
  exact timeContinuous r q i j span n

-- VI.3 and VI.8.
theorem atAnInstant (q : Race r D) (i j : T)
    (undivided : ∀ u, r.elapses i u → ¬ r.elapses u j)
    (moving still : Prop) (comparison : moving → ∃ d, q.slow i j d)
    (earlier : still → r.elapses i j) : ¬ moving ∧ ¬ still := by
  constructor
  · intro h
    obtain ⟨d,k⟩ := comparison h
    obtain ⟨u,_,a,b,_⟩ := earlierArrival r q i j d k
    exact undivided u a b
  · intro h
    exact noLeastDuration r q i j (earlier h) undivided

theorem comingToRest (q : Race r D) (m : M) (stopping still : Prop)
    (casesHere : stopping → r.motion m ∨ still) (already : still → ¬ stopping)
    (timed : r.motion m → ∃ i j, r.counted m i j) (h : stopping) :
    r.motion m ∧ ∃ i j u, r.counted m i j ∧ r.earlier i u ∧ r.earlier u j := by
  have moving := (casesHere h).resolve_right (fun s => already s h)
  obtain ⟨i,j,c⟩ := timed moving
  obtain ⟨u,_,_,a,b⟩ := measuredParts r i j ((r.number i j).mpr ⟨m,c⟩) q
  exact ⟨moving,i,j,u,c,a,b⟩

theorem noFirstStoppingTime (q : Race r D) (stop : T → T → Prop)
    (interval : ∀ i j, stop i j → r.elapses i j)
    (parts : ∀ i u j, stop i j → r.elapses i u → r.elapses u j → stop i u)
    (i j : T) (s : stop i j) : ∃ u, stop i u ∧ r.elapses u j := by
  obtain ⟨u,a,b,_⟩ := measuredParts r i j (interval i j s) q
  exact ⟨u,parts i u j s a b,b⟩

-- VI.4: the next term of the change, e.g. grey.
theorem partsInTransition {Y : Type} (here there : Y → Prop)
    (allHere allThere changing : Prop)
    (fromOnly : (¬ ∃ y, there y) → allHere)
    (toOnly : (¬ ∃ y, here y) → allThere)
    (distinct : ∀ a b, here a → there b → a ≠ b)
    (before : allHere → ¬ changing)
    (after : allThere → ¬ changing) (underway : changing) :
    ∃ a b, here a ∧ there b ∧ a ≠ b := by
  have old : ∃ a, here a := Classical.byContradiction fun n => after (toOnly n) underway
  have new : ∃ b, there b := Classical.byContradiction fun n => before (fromOnly n) underway
  obtain ⟨a,h⟩ := old
  obtain ⟨b,k⟩ := new
  exact ⟨a,b,h,k,distinct a b h k⟩

theorem motionOfTheWhole {Y : Type} (owns : M → Y → Prop) (ac ab bc : Y)
    (dz : M) (bearer : ∃ x, owns dz x)
    (options : ∀ x, owns dz x → x = ac ∨ x = ab ∨ x = bc)
    (first : ¬ owns dz ab) (last : ¬ owns dz bc) :
    owns dz ac ∧ ∀ x, owns dz x → x = ac := by
  have unique : ∀ x, owns dz x → x = ac := by
    intro x h
    rcases options x h with e|e|e
    · exact e
    · exact (first (e ▸ h)).elim
    · exact (last (e ▸ h)).elim
  obtain ⟨x,h⟩ := bearer
  exact ⟨unique x h ▸ h,unique⟩

theorem motionInItsParts {Y : Type} (owns : M → Y → Prop) (ac ab bc : Y) (dz de ez : M)
    (bearer : ∃ x, owns dz x)
    (options : ∀ x, owns dz x → x = ac ∨ x = ab ∨ x = bc)
    (first : ¬ owns dz ab) (last : ¬ owns dz bc)
    (split : owns dz ac → owns de ab ∧ owns ez bc)
    (different : ab ≠ bc) (one : ∀ x y, owns de x → owns de y → x = y)
    (q : Race r D) (i j : T) (count : r.counted dz i j)
    (restrict : ∀ a b u, r.counted dz a b → r.elapses a u → r.elapses u b →
      r.counted dz a u ∧ r.counted dz u b) (n : Nat) :
    owns de ab ∧ owns ez bc ∧ de ≠ ez ∧ Divisions (r.counted dz) n i j := by
  have whole := (motionOfTheWhole owns ac ab bc dz bearer options first last).1
  obtain ⟨a,b⟩ := split whole
  exact ⟨a,b,fun e => different (one _ _ a (e.symm ▸ b)),motionByTime r q i j dz count restrict n⟩

theorem varyingSpeed (m : M) (i u j : T) (count : r.counted m i j)
    (restrict : ∀ a b v, r.counted m a b → r.elapses a v → r.elapses v b →
      r.counted m a v ∧ r.counted m v b)
    (left : r.elapses i u) (right : r.elapses u j)
    {Speed : Type} (speed : T → T → Speed) (regular : Prop)
    (same : regular → ∀ v, r.counted m i v → r.counted m v j → speed i v = speed v j)
    (change : speed i u ≠ speed u j) :
    ¬ regular ∧ r.earlier i u ∧ r.earlier u j := by
  obtain ⟨a,b⟩ := restrict i j u count left right
  exact ⟨fun h => change (same h u a b),(numberedChange r i u left).1,
    (numberedChange r u j right).1⟩

-- VI.5. The terminus, the interval, and its divisions.
theorem atTheTerm (done left target elsewhere underway : Prop)
    (leave : done → left) (place : left → target ∨ elsewhere)
    (interval : elsewhere → underway) (endOfChange : done → ¬ underway) :
    done → left ∧ target :=
  fun h => ⟨leave h,(place (leave h)).resolve_right (fun e => endOfChange h (interval e))⟩

theorem undividedCompletion {A : Type} (whole : A) (split : A → A → A → Prop)
    (done moving : A → Prop)
    (caseOf : ∀ a b, split whole a b → (done a ∨ moving a) ∧ (done b ∨ moving b))
    (prior : ∀ a b, split whole a b → ¬ done a ∧ ¬ done b)
    (together : ∀ a b, split whole a b → moving a → moving b → moving whole)
    (complete : ¬ moving whole) : ¬ ∃ a b, split whole a b := by
  rintro ⟨a,b,h⟩
  obtain ⟨l,g⟩ := caseOf _ _ h
  obtain ⟨p,t⟩ := prior _ _ h
  exact complete (together _ _ h (l.resolve_left p) (g.resolve_left t))

theorem changeInEitherPart (m : M)
    (occurs : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      r.counted m a u ∨ r.counted m u b)
    (primary : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      (r.counted m a u ↔ r.counted m u b)) (a b u : T)
    (h : r.counted m a b) (l : r.elapses a u) (g : r.elapses u b) :
    r.counted m a u ∧ r.counted m u b := by
  have e := primary a b u h l g
  exact (occurs a b u h l g).elim (fun p => ⟨p,e.mp p⟩) (fun p => ⟨e.mpr p,p⟩)

theorem earlierPartOfChange (q' : Race r D) (m : M)
    (occurs : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      r.counted m a u ∨ r.counted m u b)
    (primary : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      (r.counted m a u ↔ r.counted m u b))
    (i j : T) (h : r.counted m i j) :
    (∃ u, r.earlier u j ∧ r.counted m i u) ∧
    ∀ n, Divisions (r.counted m) n i j := by
  have cut := changeInEitherPart (r := r) m occurs primary
  obtain ⟨u,l,g,_,before⟩ := measuredParts r i j ((r.number i j).mpr ⟨m,h⟩) q'
  exact ⟨⟨u,before,(cut i j u h l g).1⟩,motionByTime r q' i j m h cut⟩

theorem noInitialInterval (q' : Race r D) (m : M)
    (occurs : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      r.counted m a u ∨ r.counted m u b)
    (primary : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      (r.counted m a u ↔ r.counted m u b))
    (i j : T) (h : r.counted m i j) :
    ¬ (∀ u, r.earlier u j → ¬ r.counted m i u) := by
  obtain ⟨u,l,g⟩ := (earlierPartOfChange q' m occurs primary i j h).1
  exact fun least => least u l g

theorem betweenTheBounds (q' : Race r D) (i j : T) (here : T → Prop)
    (initial : here i) (done left target elsewhere underway : Prop)
    (leave : done → left) (place : left → target ∨ elsewhere)
    (interval : elsewhere → underway) (endOfChange : done → ¬ underway)
    (departure : left → ¬ here j) (completed : done)
    (order : i ≠ j → r.elapses i j) :
    target ∧ ∃ u, r.earlier i u ∧ r.earlier u j := by
  obtain ⟨l,t⟩ := atTheTerm done left target elsewhere underway leave place interval endOfChange completed
  have ne : i ≠ j := fun e => departure l (e ▸ initial)
  obtain ⟨u,_,_,a,b⟩ := measuredParts r i j (order ne) q'
  exact ⟨t,u,a,b⟩

theorem bearerDuringChange (m : M) (i j : T) (act : r.counted m i j)
    {Y : Type} (here there : Y → Prop) (allHere allThere : Prop)
    (fromOnly : (¬ ∃ y, there y) → allHere)
    (toOnly : (¬ ∃ y, here y) → allThere)
    (distinct : ∀ a b, here a → there b → a ≠ b)
    (before : allHere → ¬ r.motion m) (after : allThere → ¬ r.motion m) :
    r.earlier i j ∧ ∃ a b, here a ∧ there b ∧ a ≠ b := by
  obtain ⟨order,active⟩ := r.marks _ _ _ act
  exact ⟨order,partsInTransition here there allHere allThere (r.motion m)
    fromOnly toOnly distinct before after active⟩

-- VI.7. The finite iteration is over measuring pieces, not over instants.
theorem finiteJoining {A : Type} (bounded : A → A → Prop)
    (join : ∀ x y z, bounded x y → bounded y z → bounded x z)
    (endpoints : Nat → A) (n : Nat)
    (each : ∀ i, i < n+1 → bounded (endpoints i) (endpoints (i+1))) :
    bounded (endpoints 0) (endpoints (n+1)) := by
  induction n with
  | zero => exact each 0 (Nat.zero_lt_succ 0)
  | succ n ih =>
    exact join _ _ _ (ih (fun i h => each i (Nat.lt_trans h (Nat.lt_succ_self _))))
      (each _ (Nat.lt_succ_self _))

theorem measuringTheCourse (m : M) (t : Nat → T) (n : Nat)
    (finite : T → T → Prop)
    (join : ∀ x y z, finite x y → finite y z → finite x z)
    (parts : ∀ i, i < n+1 → r.counted m (t i) (t (i+1)))
    (limited : ∀ i, i < n+1 → r.earlier (t i) (t (i+1)) → finite (t i) (t (i+1))) :
    finite (t 0) (t (n+1)) :=
  finiteJoining finite join t n fun i h =>
    limited i h (r.marks _ _ _ (parts i h)).1

theorem measuringTheTime {A : Type} (x : Nat → A) (t : Nat → T) (n : Nat)
    (extent : A → A → Prop)
    (join : ∀ a b c, extent a b → extent b c → extent a c)
    (parts : ∀ i, i < n+1 → r.elapses (t i) (t (i+1)))
    (limited : ∀ i, i < n+1 → r.earlier (t i) (t (i+1)) → extent (x i) (x (i+1))) :
    extent (x 0) (x (n+1)) :=
  finiteJoining extent join x n fun i l =>
    limited i l (numberedChange r _ _ (parts i l)).1

-- VIII.1. Each now is a limit on both sides.
def TwoSided (r : Reckoning T M) : Prop :=
  ∀ t, (∃ i, r.elapses i t) ∧ ∃ j, r.elapses t j

def ChangeOnBothSides (r : Reckoning T M) : Prop :=
  ∀ t, ∃ i j m n, r.earlier i t ∧ r.earlier t j ∧ r.motion m ∧ r.motion n ∧
    r.counted m i t ∧ r.counted n t j

theorem bothSidesOfNow (r : Reckoning T M) (boundary : TwoSided r) :
    ChangeOnBothSides r := by
  intro t
  obtain ⟨⟨i,left⟩,j,right⟩ := boundary t
  obtain ⟨a,m,hm,hm'⟩ := numberedChange r i t left
  obtain ⟨b,n,hn,hn'⟩ := numberedChange r t j right
  exact ⟨i,j,m,n,a,b,hm,hn,hm',hn'⟩

theorem noFirstNow (r : Reckoning T M) (boundary : TwoSided r) :
    ¬∃ t, (¬∃ i, r.earlier i t) ∨ ¬∃ j, r.earlier t j := by
  rintro ⟨t,h⟩
  obtain ⟨i,j,_,_,a,b,_⟩ := bothSidesOfNow r boundary t
  exact h.elim (fun n => n ⟨i,a⟩) (fun n => n ⟨j,b⟩)

-- VIII.5. R describes the derivative mover's dependence here and now.
structure Movers (U : Type) where
  via : U → U → Prop
  drives : U → Prop
  movedByOther : U → Prop
  moved : U → Prop
  selfMoves : U → Prop
  higher : ∀ x, drives x → movedByOther x → ∃ y, via y x ∧ drives y
  division : ∀ x, drives x → moved x → ¬ movedByOther x → selfMoves x
  component : ∀ x, selfMoves x → ∃ u, drives u ∧ ¬ moved u

variable {U : Type}

theorem firstInSeries (d : Movers U) (x : U) (start : d.drives x)
    (termination : Acc d.via x) :
    ∃ y, d.drives y ∧ ¬ d.movedByOther y := by
  induction termination with
  | intro y _ ih =>
    by_cases h : d.movedByOther y
    · obtain ⟨z,before,acts⟩ := d.higher y start h
      exact ih z before acts
    · exact ⟨y,start,h⟩

theorem unmovedPrinciple (d : Movers U) (x : U) (start : d.drives x)
    (termination : Acc d.via x) :
    ∃ u, d.drives u ∧ ¬ d.moved u := by
  obtain ⟨y,acts,first⟩ := firstInSeries d x start termination
  by_cases h : d.moved y
  · exact d.component y (d.division y acts h first)
  · exact ⟨y,acts,h⟩

-- VIII.6, 259a13–20. The continuity argument is an additional step.
theorem enduringSource (r : Reckoning T M) (boundary : TwoSided r)
    (d : Movers U) (unbroken continuous successive : Prop) (constant : U → Prop)
    (together : ChangeOnBothSides r → unbroken → continuous)
    (one : continuous → ∃ x, d.drives x ∧ Acc d.via x)
    (replacement : ∀ y, d.drives y → ¬d.moved y → ¬constant y → successive)
    (apart : successive → ¬continuous) (noGap : unbroken) :
    ∃ y, d.drives y ∧ ¬ d.moved y ∧ constant y := by
  have c := together (bothSidesOfNow r boundary) noGap
  obtain ⟨x,h,a⟩ := one c
  obtain ⟨u,acts,first⟩ := unmovedPrinciple d x h a
  exact ⟨u,acts,first,Classical.byContradiction fun n =>
    apart (replacement u acts first n) c⟩

-- EN X.4. Intervals are taken within the activity in question.
theorem wholeAtEveryTime {I : Type} (wholeAt : I → Prop) (movement : Prop)
    (unfinished : movement → ∃ i, ¬wholeAt i) (all : ∀ i, wholeAt i) :
    ¬movement := by
  rintro h
  obtain ⟨i,miss⟩ := unfinished h
  exact miss (all i)

theorem incompleteWork (r : Reckoning T M)
    (working available building house : M → Prop)
    (subject : ∀ t, working t → available t)
    (eitherWay : ∀ t, working t → building t ∨ house t)
    (ends : ∀ t, house t → ¬ available t)
    (motion : ∀ t, building t → r.motion t)
    (inTime : ∀ t, r.motion t → ∃ i j, r.counted t i j)
    (t : M) (underway : working t)
    (complete : T → T → Prop)
    (parts : r.motion t → ∃ i j, r.counted t i j ∧ ¬ complete i j) :
    (∃ i j, r.elapses i j ∧ r.counted t i j) ∧
    ¬(∀ i j, r.counted t i j → complete i j) := by
  obtain ⟨act,_,i,j,_,span,c⟩ :=
    measuredBuilding r working available building house subject eitherWay ends motion inTime t underway
  refine ⟨⟨i,j,span,c⟩,fun all => ?_⟩
  apply wholeAtEveryTime (fun q : T × T => r.counted t q.1 q.2 → complete q.1 q.2)
    (r.motion t) _ (fun q => all q.1 q.2) (motion t act)
  intro h
  obtain ⟨a,b,chosen,n⟩ := parts h
  exact ⟨(a,b),fun k => n (k chosen)⟩

theorem pleasureInLiving {I : Type} (b : Awareness e a)
    (completeAt : L → I → Prop) (process : L → Prop)
    (pleasure : ∀ x, b.enjoysLiving x → ∀ i, completeAt x i)
    (parts : ∀ x, process x → ∃ i, ¬completeAt x i)
    (x : L) (life : a.attains x e.happiness) (fine : b.fineLife x) :
    b.prizesLiving x ∧ (∀ i, completeAt x i) ∧ ¬ process x := by
  obtain ⟨joy,prized⟩ := ownLife b x life fine
  have all := pleasure x joy
  exact ⟨prized,all,wholeAtEveryTime _ _ (parts x) all⟩

-- IX.9. A desirable good is specified by its kind. No friend is selected
-- or assumed to exist until the argument from lack is applied.
structure Needs (f : Fellowship L) (b : Awareness e a) (G : Type) where
  goodFriends : G
  wanted : L → G → Prop
  has : L → G → Prop
  lacks : L → G → Prop
  friendAsSelf : ∀ x, b.fineLife x → b.prizesLiving x → wanted x goodFriends
  deficiency : ∀ x g, wanted x g → ¬ has x g → lacks x g
  sufficient : ∀ x g, a.attains x e.happiness → ¬ lacks x g
  friendsPresent : ∀ x, has x goodFriends ↔ ∃ y, y ≠ x ∧ f.excellent x y

variable {f : Fellowship L} {b : Awareness e a} {G : Type}

theorem needsFriends (n : Needs f b G) (x : L)
    (h : a.attains x e.happiness) (good : b.fineLife x) :
    n.wanted x n.goodFriends ∧ ∃ y, y ≠ x ∧ f.excellent x y := by
  have wish := n.friendAsSelf x good (ownLife b x h good).2
  refine ⟨wish,(n.friendsPresent x).mp ?_⟩
  exact Classical.byContradiction fun missing =>
    n.sufficient x _ h (n.deficiency x _ wish missing)

-- IX.12 states an aim. Actual sharing is treated separately in IX.9.
theorem seekSharedLife (n : Needs f b G)
    (wantsAwareness seeksCompany : L → L → Prop)
    (asSelf : ∀ x y, f.excellent x y → b.prizesLiving x → wantsAwareness x y)
    (joint : ∀ x y, wantsAwareness x y → seeksCompany x y)
    (x : L) (h : a.attains x e.happiness) (good : b.fineLife x) :
    ∃ y, y ≠ x ∧ f.excellent x y ∧ f.onAccountOfOther x y ∧ f.onAccountOfOther y x ∧
      wantsAwareness x y ∧ seeksCompany x y := by
  obtain ⟨_,y,diff,friend⟩ := needsFriends n x h good
  obtain ⟨⟨_,xy,_⟩,_,yx,_⟩ := reciprocalCare f x y friend
  have wish := asSelf x y friend (ownLife b x h good).2
  exact ⟨y,diff,friend,xy,yx,wish,joint x y wish⟩

theorem sharingThought (f : Fellowship L)
    (livesWith sharesSpeech sharesThought : L → L → Prop)
    (human : ∀ x y, livesWith x y → sharesSpeech x y ∧ sharesThought x y)
    (x y : L) (h : f.excellent x y) (together : livesWith x y) :
    f.awareOfReturn x y ∧ f.awareOfReturn y x ∧ sharesSpeech x y ∧ sharesThought x y := by
  obtain ⟨⟨_,_,xy⟩,_,_,yx⟩ := reciprocalCare f x y h
  exact ⟨xy,yx,human x y together⟩


-- Book X. Only the reading of complete happiness invoking the highest excellence.
-- EN VI.7 and X.7. Use the same excellence that is exercised.
theorem wisdomInActivity (e : Ends E) (a : FunctionAccount e L V)
    (wisdom insight science : V → Prop)
    (highest : ∀ v, a.best v → wisdom v)
    (parts : ∀ v, wisdom v → insight v ∧ science v)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ ∃ v, a.acts l .reason v ∧ wisdom v ∧ insight v ∧ science v := by
  obtain ⟨all,v,act,top⟩ := excellentActivity e a l happy
  have w := highest v top
  exact ⟨all,v,act,w,parts v w⟩


theorem contemplation (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ contemplates l := by
  obtain ⟨whole,v,acts,excellent⟩ := excellentActivity e a l happy
  exact ⟨whole,activity l v (highest v excellent) acts⟩

theorem conditionsOfContemplation (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (health provision : L → Prop)
    (human : ∀ l, contemplates l → health l ∧ provision l)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ contemplates l ∧ health l ∧ provision l := by
  obtain ⟨whole,study⟩ := contemplation e a intellectual contemplates highest activity l happy
  exact ⟨whole,study,human l study⟩

-- Metaphysics XII.7 and the argument by taking away modes of activity in EN X.8.
theorem livingIntellect {U : Type} (intellect alive active : U → Prop)
    (asLife : ∀ u, intellect u → alive u)
    (awake : ∀ u, intellect u → active u) (u : U) (act : intellect u) :
    alive u ∧ active u := ⟨asLife u act,awake u act⟩

theorem activityOfFirstHeavenMover (r : Reckoning T M) (boundary : TwoSided r)
    (d : Movers U) (unbroken continuous successive : Prop) (constant : U → Prop)
    (together : ChangeOnBothSides r → unbroken → continuous)
    (one : continuous → ∃ x, d.drives x ∧ Acc d.via x)
    (replacement : ∀ y, d.drives y → ¬d.moved y → ¬constant y → successive)
    (apart : successive → ¬continuous) (noGap : unbroken)
    (intellect alive active : U → Prop)
    (asLife : ∀ u, intellect u → alive u) (awake : ∀ u, intellect u → active u)
    (lambda : ∀ u, d.drives u → ¬d.moved u → constant u → intellect u) :
    ∃ u, d.drives u ∧ ¬d.moved u ∧ constant u ∧ alive u ∧ active u := by
  obtain ⟨u,h,n,c⟩ := enduringSource r boundary d unbroken continuous successive constant
    together one replacement apart noGap
  exact ⟨u,h,n,c,livingIntellect intellect alive active asLife awake u (lambda u h n c)⟩

theorem divineStudy {U : Type} (intellect alive active : U → Prop)
    (asLife : ∀ u, intellect u → alive u) (awake : ∀ u, intellect u → active u)
    (acts makes studies : U → Prop)
    (remaining : ∀ u, alive u → active u → ¬ acts u → ¬ makes u → studies u)
    (u : U) (act : intellect u) (noBusiness : ¬ acts u) (noMaking : ¬ makes u) :
    alive u ∧ studies u := by
  obtain ⟨life,activity⟩ := livingIntellect intellect alive active asLife awake u act
  exact ⟨life,remaining u life activity noBusiness noMaking⟩

theorem humanKinship (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (l : L) (happy : a.attains l e.happiness)
    {U : Type} (intellect alive active : U → Prop)
    (asLife : ∀ u, intellect u → alive u) (awake : ∀ u, intellect u → active u)
    (acts makes studies : U → Prop)
    (remaining : ∀ u, alive u → active u → ¬ acts u → ¬ makes u → studies u)
    (u : U) (act : intellect u) (noBusiness : ¬ acts u) (noMaking : ¬ makes u)
    (akin : L → U → Prop)
    (likeness : ∀ l u, contemplates l → studies u → akin l u) :
    a.whole l ∧ contemplates l ∧ studies u ∧ akin l u := by
  obtain ⟨life,human⟩ := contemplation e a intellectual contemplates highest activity l happy
  have divine := (divineStudy intellect alive active asLife awake acts makes studies
    remaining u act noBusiness noMaking).2
  exact ⟨life,human,divine,likeness l u human divine⟩


-- EN V.3, Politics III.9. m and n give weights under the assessment
-- under consideration, u and v the corresponding shares.
def shares (m n u v : Nat) := m * v = n * u

theorem equalShares {m n u v : Nat} (prop : shares m n u v) (pos : 0 < m)
    (equal : m = n) : u = v := by
  subst n
  exact (Nat.eq_of_mul_eq_mul_left pos prop).symm

theorem greaterShare {m n u v : Nat} (prop : shares m n u v)
    (more : n < m) (someShare : 0 < v) : v < u := by
  have step := Nat.mul_lt_mul_of_pos_right more someShare
  rw [show m * v = n * u from prop] at step
  exact Nat.lt_of_mul_lt_mul_left step

theorem distinctAssessments {f g m n u v : Nat}
    (free : f = g) (positive : 0 < f) (differ : n < m) (given : 0 < v) :
    (shares m n u v → v < u) ∧ ¬(shares f g u v ∧ shares m n u v) := by
  have larger := fun p : shares m n u v => greaterShare p differ given
  exact ⟨larger,fun h => Nat.ne_of_lt (larger h.2) (equalShares h.1 positive free).symm⟩

-- III.6–8. The classification of correct constitutions is made only
-- once regard for common benefit has been established.
inductive Rulers where | one | few | many
inductive Constitution where | kingship | aristocracy | polity

def formOfRule : Rulers → Constitution
  | .one => .kingship
  | .few => .aristocracy
  | .many => .polity

theorem correctForms {C : Type} (common correct : C → Prop)
    (rules : C → Rulers) (kind : C → Constitution → Prop)
    (criterion : ∀ c, common c → correct c)
    (names : ∀ c, common c → kind c (formOfRule (rules c)))
    (c : C) (aim : common c) :
    correct c ∧ ((rules c = .one → kind c .kingship) ∧
      (rules c = .few → kind c .aristocracy) ∧ (rules c = .many → kind c .polity)) := by
  have h := names c aim
  refine ⟨criterion c aim,?_,?_,?_⟩ <;> intro eq <;> rw [eq] at h <;> exact h

-- III.9, 1281a4–8 gives the comparison without any numerical measure.
theorem claimOfFreedom {f g u v : Nat}
    (status : f = g) (positive : 0 < f) (contribution : v < u) :
    ¬shares f g u v :=
  fun p => Nat.ne_of_lt contribution (equalShares p positive status).symm

theorem oneMina {u v : Nat} (division : shares 99 1 u v) (positive : 0 < v) :
    v < u ∧ ¬ shares 1 1 u v := by
  have more := greaterShare division (by decide) positive
  exact ⟨more,claimOfFreedom rfl (by decide) more⟩

-- EN V.5, 1134a1–6. The allocation may be to two other people.
-- The beneficiary's claim is kept distinct from the agent's choice.
theorem justDistributor (c : Choice X) (x : X)
    {m n u v : Nat} (isDistribution : X → Prop)
    (criterion : c.well x → isDistribution x → shares m n u v)
    (acted : c.well x) (distributed : isDistribution x)
    (more : n < m) (positive : 0 < v) :
    c.chooses x ∧ c.forItself x ∧ c.deliberated x ∧ v < u ∧ ¬shares 1 1 u v := by
  obtain ⟨_,chosen,own,_,_,thought,_⟩ := doingJustly c x acted
  have larger := greaterShare (criterion acted distributed) more positive
  exact ⟨chosen,own,thought,larger,claimOfFreedom rfl (by decide) larger⟩

-- Pol. V.1. Two assessments of the very same allocation.
theorem rivalClaims {f g m n u v : Nat}
    (free : f = g) (positive : 0 < f) (wealth : n < m) (given : 0 < v)
    (equalParty wealthyParty : Prop)
    (equalClaim : ¬shares f g u v → equalParty)
    (unequalClaim : ¬shares m n u v → wealthyParty) :
    (shares m n u v → equalParty) ∧ (shares f g u v → wealthyParty) := by
  have h := (distinctAssessments (u := u) free positive wealth given).2
  exact ⟨fun w => equalClaim (fun a => h ⟨a,w⟩),
         fun a => unequalClaim (fun w => h ⟨a,w⟩)⟩

-- III.12–13, V.1. Contesting one's share in a correct constitution.
theorem disputedShare {C : Type} (common correct : C → Prop)
    (rules : C → Rulers) (kind : C → Constitution → Prop)
    (criterion : ∀ c, common c → correct c)
    (names : ∀ c, common c → kind c (formOfRule (rules c)))
    (c : C) (aim : common c) (onlyFreedom protest : Prop)
    (deviation : onlyFreedom → ¬ correct c) {f g u v : Nat}
    (status : f = g) (positive : 0 < f) (contribution : v < u)
    (challenge : ¬ shares f g u v → protest) :
    protest ∧ ¬ onlyFreedom :=
  ⟨challenge (claimOfFreedom status positive contribution),
    fun h => deviation h (correctForms common correct rules kind criterion names c aim).1⟩

-- Pol. V.7. A change in the direction of the dominant element.
theorem turnOfTheMixture {C : Type} (common correct : C → Prop)
    (rules : C → Rulers) (kind : C → Constitution → Prop)
    (criterion : ∀ c, common c → correct c)
    (names : ∀ c, common c → kind c (formOfRule (rules c)))
    (c : C) (aim : common c)
    (mixtureAtFault endangered : Prop)
    (arist : kind c .aristocracy → mixtureAtFault → endangered)
    (pol : kind c .polity → mixtureAtFault → endangered)
    (several : rules c = .few ∨ rules c = .many) (fault : mixtureAtFault) :
    correct c ∧ endangered := by
  obtain ⟨right,_,few,many⟩ := correctForms common correct rules kind criterion names c aim
  exact ⟨right,several.elim (fun f => arist (few f) fault) (fun m => pol (many m) fault)⟩

theorem constitutionalShift (inclinesPopular inclinesRich pullsBack polityReverses toDemocracy toOligarchy : Prop)
    (popular : inclinesPopular → toDemocracy)
    (wealthy : inclinesRich → toOligarchy)
    (opposite : pullsBack → toDemocracy) (other : polityReverses → toOligarchy) :
    (inclinesPopular ∨ pullsBack → toDemocracy) ∧ (inclinesRich ∨ polityReverses → toOligarchy) :=
  ⟨fun x => x.elim popular opposite,fun x => x.elim wealthy other⟩

-- V.3. Relative change in the sizes of two parts.
theorem wartimeLoss (a b c d : Nat) (relative : b * c < a * d)
    (balanced : Prop) (proportion : balanced → shares a b c d) :
    ¬ shares a b c d ∧ ¬ balanced := by
  have fail : ¬ shares a b c d := fun eq => Nat.ne_of_lt relative eq.symm
  exact ⟨fail,fun h => fail (proportion h)⟩

-- V.7, V.8. Only the property condition of an office is tested.
def admitted (threshold wealth : Nat) := threshold ≤ wealth

theorem lowerAssessment {before after : Nat} (lower : after < before) :
    (∀ w, admitted before w → admitted after w) ∧
    ∃ w, admitted after w ∧ ¬ admitted before w :=
  ⟨fun _ h => Nat.le_trans (Nat.le_of_lt lower) h,
   after,Nat.le_refl _,Nat.not_le.mpr lower⟩

theorem repeatedCommand {elapsed interval : Nat} (early : elapsed < interval)
    (permitted newLaw : Prop) (change : newLaw) (newRule : newLaw → permitted) :
    ¬ interval ≤ elapsed ∧ permitted :=
  ⟨Nat.not_le.mpr early,newRule change⟩

theorem thuriiCouncillors {elapsed : Nat} (early : elapsed < 5)
    (allowed repeal further intact : Prop) (agreed : repeal)
    (removed : repeal → allowed) (more : further) (altered : further → ¬ intact) :
    (¬ 5 ≤ elapsed ∧ allowed) ∧ ¬ (repeal → intact) :=
  ⟨repeatedCommand early allowed repeal agreed removed,fun h => altered more (h agreed)⟩

theorem repeatedExpense (unit bound : Nat) (positive : 0 < unit) (small : unit < bound) :
    unit < bound ∧ ∃ times, ¬ times * unit < bound := by
  have h := Nat.mul_le_mul_left bound (show 1 ≤ unit from positive)
  rw [Nat.mul_one] at h
  exact ⟨small,bound,Nat.not_lt.mpr h⟩

theorem assessmentRatio (old total factor : Nat) (growth : 1 < factor) :
    shares total (factor * total) old (factor * old) ∧
    (∀ w, admitted (factor * old) (factor * w) ↔ admitted old w) := by
  have positive := Nat.lt_trans Nat.zero_lt_one growth
  constructor
  · unfold shares
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  · intro w
    exact ⟨fun h => Nat.le_of_mul_le_mul_left h positive,Nat.mul_le_mul_left factor⟩

theorem unalteredAssessment (old total factor : Nat)
    (growth : 1 < factor) (threshold : 0 < old) :
    (∃ w, admitted old w ∧ ¬ admitted (factor * old) w) ∧
    (∀ w, admitted (factor * old) (factor * w) ↔ admitted old w) := by
  have larger : old < factor * old := by
    simpa using Nat.mul_lt_mul_of_pos_right growth threshold
  exact ⟨(lowerAssessment larger).2,(assessmentRatio old total factor growth).2⟩

theorem proportionalLimit (h t k : Nat) (g : 1 < k) (total : 0 < t)
    (positive : 0 < h) (x : Nat) (same : shares t (k*t) h x) :
    h < x ∧ x = k*h ∧ (∀ w, admitted x (k*w) ↔ admitted h w) := by
  obtain ⟨ratio,test⟩ := assessmentRatio h t k g
  have more : t < k*t := by simpa using Nat.mul_lt_mul_of_pos_right g total
  have size := greaterShare (show shares (k*t) t x h from Eq.symm same) more positive
  have id : x = k*h := Nat.eq_of_mul_eq_mul_left total (Eq.trans same (Eq.symm ratio))
  exact ⟨size,id,id.symm ▸ test⟩

theorem sameOrNewLimit (h t k : Nat) (g : 1 < k) (total : 0 < t)
    (positive : 0 < h) (x : Nat) (same : shares t (k*t) h x) :
    (∃ w, admitted h w ∧ ¬ admitted x w) ∧
    (∀ w, admitted x (k*w) ↔ admitted h w) := by
  obtain ⟨_,id,test⟩ := proportionalLimit h t k g total positive x same
  subst x
  exact ⟨(unalteredAssessment h t k g positive).1,test⟩

theorem lostProportion (a b c d u v : Nat) (relative : b*c < a*d)
    (equalUnit : 0 < u) (same : shares 1 1 u v) :
    ¬ shares a b (c*u) (d*v) := by
  have eq := equalShares same (by decide) rfl
  have n := (wartimeLoss a b c d relative (shares a b c d) id).1
  subst v
  intro h
  apply n
  apply Nat.eq_of_mul_eq_mul_right equalUnit
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact h

theorem turnsOfOffice {m n u v : Nat} (equal : m = n) (weight : 0 < m)
    (allotment : shares m n u v) :
    u = v ∧ 6 * u = 6 * v :=
  ⟨equalShares allotment weight equal,congrArg (6 * ·) (equalShares allotment weight equal)⟩

theorem continuedCommand (allowed : Nat → Prop) (repeal further intact : Prop)
    (agreed : repeal) (removed : repeal → ∀ e, e < 5 → allowed e)
    (more : further) (altered : further → ¬ intact) :
    (∀ e, e < 5 → ¬ 5 ≤ e ∧ allowed e) ∧ ¬ (repeal → intact) := by
  have check := fun e h => thuriiCouncillors (elapsed := e) h (allowed e) repeal
    further intact agreed (fun r => removed r e h) more altered
  exact ⟨fun e h => (check e h).1,(check 0 (by decide)).2⟩

theorem sumsOfSmallOutlays (unit bound : Nat) (positive : 0 < unit) (small : unit < bound) :
    ¬ (∀ n, (∀ i : Nat, i < n → unit < bound) → n * unit < bound) := by
  obtain ⟨p,n,f⟩ := repeatedExpense unit bound positive small
  exact fun h => f (h n (fun _ _ => p))

inductive Charge where | command | treasury | guard

theorem prioritiesOfSelection (scarceSkill scarceVirtue : Charge → Prop)
    (generals : scarceSkill .command)
    (accounts : ∀ x, x = .treasury ∨ x = .guard → scarceVirtue x)
    (preferSkill preferVirtue : Charge → Prop)
    (skill : ∀ x, scarceSkill x → preferSkill x)
    (virtue : ∀ x, scarceVirtue x → preferVirtue x) :
    preferSkill .command ∧ preferVirtue .treasury ∧ preferVirtue .guard :=
  ⟨skill _ generals,virtue _ (accounts _ (Or.inl rfl)),virtue _ (accounts _ (Or.inr rfl))⟩

theorem choosingByLot {Role : Type} (lot needs : Role → Prop)
    (arrangement : (∀ x, lot x) ∨ ∀ x, ¬ needs x → lot x) :
    ∀ x, ¬ lot x → needs x := by
  intro x n
  exact Classical.byContradiction fun h => n (arrangement.elim (fun f => f x) (fun f => f x h))

-- VI.4–5. The citizen body can elect and examine persons who meet
-- a higher threshold than some of the electors.
theorem assemblyAndOffice {Person : Type} (citizen elect audit judge : Person → Prop)
    (roles : ∀ x, citizen x → elect x ∧ audit x ∧ judge x)
    (low high : Nat) (lt : low < high) (wealth : Person → Nat)
    (senior : Person → Prop) (qualification : ∀ x, senior x → admitted high (wealth x)) :
    (∀ x, senior x → admitted low (wealth x)) ∧
    (∀ x, citizen x → wealth x = low → elect x ∧ audit x ∧ judge x ∧ ¬ senior x) := by
  have test := (lowerAssessment lt).1
  refine ⟨fun x h => test _ (qualification x h),?_⟩
  intro x c e
  obtain ⟨l,a,j⟩ := roles x c
  exact ⟨l,a,j,fun h => (Nat.not_le_of_lt lt) (e ▸ qualification x h : high ≤ low)⟩

theorem equalAndUnequalLimits (low high t k : Nat) (lt : low < high)
    (g : 1 < k) (pos : 0 < t) (small : 0 < low)
    (x : Nat) (same : shares t (k*t) low x) :
    x < k*high ∧ ∀ w, admitted x (k*w) ↔ admitted low w := by
  obtain ⟨_,e,p⟩ := proportionalLimit low t k g pos small x same
  rw [e]
  exact ⟨Nat.mul_lt_mul_of_pos_left lt (Nat.zero_lt_of_lt g),by simpa only [e] using p⟩

theorem choiceAtTarentum {R : Type} (elected lot popular better : R → Prop)
    (method : ∀ x, elected x ∨ lot x) (purpose : ∀ x, elected x → better x)
    (share : ∀ x, lot x → popular x) :
    ∀ x, (¬ lot x → elected x ∧ better x) ∧ (¬ elected x → lot x ∧ popular x) :=
  fun x =>
    ⟨fun h => have p := (method x).resolve_right h; ⟨p,purpose x p⟩,
     fun h => have p := (method x).resolve_left h; ⟨p,share x p⟩⟩

theorem outsideTheLot {R : Type} (elected lot popular better needs : R → Prop)
    (method : ∀ x, elected x ∨ lot x) (purpose : ∀ x, elected x → better x)
    (share : ∀ x, lot x → popular x)
    (arrangement : (∀ x, lot x) ∨ ∀ x, ¬ needs x → lot x) :
    ∀ x, ¬ lot x → (elected x ∧ better x) ∧ needs x :=
  fun x h => ⟨(choiceAtTarentum elected lot popular better method purpose share x).1 h,
    choosingByLot lot needs arrangement x h⟩

theorem militarySelection (military experience trust : Charge → Prop)
    (belongs : military .command)
    (requirements : ∀ x, military x → experience x ∧ trust x)
    (scarceSkill scarceVirtue preferSkill preferVirtue : Charge → Prop)
    (generals : scarceSkill .command)
    (accounts : ∀ x, x = .treasury ∨ x = .guard → scarceVirtue x)
    (skill : ∀ x, scarceSkill x → preferSkill x)
    (virtue : ∀ x, scarceVirtue x → preferVirtue x) :
    experience .command ∧ trust .command ∧ preferSkill .command := by
  have p := (prioritiesOfSelection scarceSkill scarceVirtue generals accounts
    preferSkill preferVirtue skill virtue).1
  obtain ⟨e,h⟩ := requirements _ belongs
  exact ⟨e,h,p⟩

theorem firstConcessionAtThurii (allowed : Nat → Prop) (repeal further intact dominated : Prop)
    (agreed : repeal) (removed : repeal → ∀ e, e < 5 → allowed e)
    (more : further) (altered : further → ¬ intact) (outcome : dominated) :
    allowed 0 ∧ dominated ∧ ¬ (allowed 0 → intact) := by
  obtain ⟨test,bad⟩ := continuedCommand allowed repeal further intact agreed removed more altered
  have h := (test 0 (by decide)).2
  exact ⟨h,outcome,fun unchanged => bad (fun _ => unchanged h)⟩

theorem sittingDays (unit bound : Nat) (positive : 0 < unit) (small : unit < bound) :
    ∃ n, ¬ n * unit < bound ∧ ∀ d, d < n → d * unit < n * unit := by
  obtain ⟨_,n,h⟩ := repeatedExpense unit bound positive small
  exact ⟨n,h,fun _ lt => Nat.mul_lt_mul_of_pos_right lt positive⟩

theorem courtsWithFewDays (crowded short unpaid willing costConcern hearings : Prop)
    (arranged : crowded ∧ short) (rich : unpaid)
    (participate : short → willing)
    (expense : short → unpaid → ¬ costConcern)
    (cases : crowded → willing → hearings) :
    ¬ costConcern ∧ willing ∧ hearings :=
  ⟨expense arranged.2 rich,participate arranged.2,cases arranged.1 (participate arranged.2)⟩

theorem moderateKingship {C : Type} (common correct : C → Prop)
    (rules : C → Rulers) (kind : C → Constitution → Prop)
    (criterion : ∀ c, common c → correct c)
    (names : ∀ c, common c → kind c (formOfRule (rules c)))
    (c : C) (aim : common c) (single : rules c = .one)
    (limited milder lessEnvy longer : Prop)
    (temper : kind c .kingship → limited → milder ∧ lessEnvy)
    (duration : kind c .kingship → milder → lessEnvy → longer)
    (less : limited) : kind c .kingship ∧ milder ∧ lessEnvy ∧ longer := by
  have king := (correctForms common correct rules kind criterion names c aim).2.1 single
  obtain ⟨a,b⟩ := temper king less
  exact ⟨king,a,b,duration king a b⟩

-- Politics VII.1–2 speaks of the same good. The exercise of virtue
-- is attributed to a city in its own right. The types stay distinct.
structure Civic (C P : Type) where
  happy : C → Prop
  actsWell : C → Prop
  virtuous : C → Prop
  wise : C → Prop
  citizen : C → P → Prop
  governs : C → P → Prop
  good : P → Prop
  exercise : ∀ c, happy c → actsWell c
  prerequisites : ∀ c, actsWell c → virtuous c ∧ wise c

variable {C P : Type}
theorem civicActivity (z : Civic C P) (c : C) (h : z.happy c) :
    z.actsWell c ∧ z.virtuous c ∧ z.wise c :=
  ⟨z.exercise c h,z.prerequisites c (z.exercise c h)⟩

-- VII.13. In the polity considered all citizens participate.
-- The collective attribution follows from the distributive one.
theorem eachCitizen (z : Civic C P) (c : C)
    (participants : ∀ p, z.citizen c p → z.governs c p → z.good p)
    (allShare : ∀ p, z.citizen c p → z.governs c p)
    (together : (∀ p, z.citizen c p → z.good p) → z.virtuous c) :
    (∀ p, z.citizen c p → z.good p) ∧ z.virtuous c := by
  have each := fun p h => participants p h (allShare p h)
  exact ⟨each,together each⟩

theorem formation (z : Civic C P) (c : C)
    (participants : ∀ p, z.citizen c p → z.governs c p → z.good p)
    (allShare : ∀ p, z.citizen c p → z.governs c p)
    (together : (∀ p, z.citizen c p → z.good p) → z.virtuous c)
    (inAccord habituated : P → Prop)
    (harmony : ∀ p, z.good p → inAccord p)
    (training : ∀ p, z.good p → habituated p) :
    ∀ p, z.citizen c p → inAccord p ∧ habituated p := by
  intro p member
  have good := (eachCitizen z c participants allShare together).1 p member
  exact ⟨harmony p good,training p good⟩

-- VII.13, in the case preferred by Aristotle.
theorem citizensOfHappyCity (z : Civic C P) (c : C) (life : z.happy c)
    (participants : z.virtuous c → ∀ p, z.citizen c p → z.governs c p → z.good p)
    (allShare : ∀ p, z.citizen c p → z.governs c p)
    (together : (∀ p, z.citizen c p → z.good p) → z.virtuous c)
    (inAccord habituated : P → Prop)
    (harmony : ∀ p, z.good p → inAccord p)
    (training : ∀ p, z.good p → habituated p) :
    ∀ p, z.citizen c p → inAccord p ∧ habituated p :=
  formation z c (participants (civicActivity z c life).2.1)
    allShare together inAccord habituated harmony training

-- VIII.1: normative requirements are kept in the predicates.
theorem commonEducation {C : Type}
    (oneEnd commonTraining publicCare : C → Prop)
    (common : ∀ c, oneEnd c → commonTraining c)
    (publicWork : ∀ c, oneEnd c → publicCare c)
    (c : C) (aim : oneEnd c) : commonTraining c ∧ publicCare c :=
  ⟨common c aim,publicWork c aim⟩


theorem lawsAndHabits {C : Type} (oneEnd commonTraining publicCare : C → Prop)
    (common : ∀ c, oneEnd c → commonTraining c)
    (publicWork : ∀ c, oneEnd c → publicCare c)
    (c : C) (aim : oneEnd c)
    (effective trained capable : Prop)
    (useless : ¬trained → ¬effective)
    (learning : trained → capable)
    (benefit : effective) :
    commonTraining c ∧ publicCare c ∧ trained ∧ capable := by
  obtain ⟨a,b⟩ := commonEducation oneEnd commonTraining publicCare common publicWork c aim
  have h := Classical.byContradiction fun n => useless n benefit
  exact ⟨a,b,h,learning h⟩

end Synthesis.Aristotle
