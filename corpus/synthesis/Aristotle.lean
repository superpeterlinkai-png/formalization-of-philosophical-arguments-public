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
  exact h ⟨q,d.before q p pr⟩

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
    (i j : T) (span : r.elapses i j) (n : Nat) : Divisions r.elapses n i j := by
  induction n generalizing i j with
  | zero => exact span
  | succ n ih =>
    obtain ⟨d,h⟩ := travel i j span
    obtain ⟨v,_,t,g⟩ := sameCourseInLess p i j d h
    exact ⟨v,ih _ _ t,ih _ _ g⟩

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

-- VI.5, 236a27–35. For a given change, x is the portion that
-- has changed over its proper time i..j, not an indivisible quality.
structure Portions (r : Reckoning T M) (Y : Type) where
  change : Y → M
  wholeTime : Y → T → T → Prop
  counted : ∀ x i j, wholeTime x i j → r.counted (change x) i j
  here : Y → Y → Prop
  there : Y → Y → Prop
  before : Y → Prop
  after : Y → Prop
  was : ∀ x, (¬ ∃ y, there x y) → before x
  now : ∀ x, (¬ ∃ y, here x y) → after x
  apart : ∀ x a b, here x a → there x b → a ≠ b
  atStart : ∀ x, before x → ¬ r.motion (change x)
  atEnd : ∀ x, after x → ¬ r.motion (change x)
  half : T → T → T → Prop
  bisect : ∀ i j, r.elapses i j → ∃ u, half i u j
  interval : ∀ i u j, half i u j → r.elapses i u ∧ r.elapses u j
  less : Y → Y → Prop
  -- 236a31–33: the text supplies this comparison separately.
  progress : ∀ x i j u, wholeTime x i j →
    (∃ a b, here x a ∧ there x b ∧ a ≠ b) → half i u j →
    ∃ y, less y x ∧ wholeTime y i u

theorem lessInHalf {Y : Type} (p : Portions r Y) (x : Y) (i j : T)
    (h : p.wholeTime x i j) :
    ∃ u y, r.earlier u j ∧ p.less y x ∧ p.wholeTime y i u := by
  have c := p.counted x i j h
  obtain ⟨u,b⟩ := p.bisect i j ((r.number i j).mpr ⟨_,c⟩)
  have parts := (bearerDuringChange (r := r) _ _ _ c (p.here x) (p.there x)
    _ _ (p.was x) (p.now x) (p.apart x) (p.atStart x) (p.atEnd x)).2
  obtain ⟨y,l,t⟩ := p.progress x i j u h parts b
  exact ⟨u,y,(numberedChange r u j (p.interval i u j b).2).1,l,t⟩

def DownToParts {Y : Type} (p : Portions r Y) (i : T) : Nat → Y → T → Prop
  | 0,x,j => p.wholeTime x i j
  | n+1,x,j => p.wholeTime x i j ∧
    ∃ u y, r.earlier u j ∧ p.less y x ∧ DownToParts p i n y u

theorem noFirstBearer {Y : Type} (p : Portions r Y) (x : Y) (i j : T)
    (h : p.wholeTime x i j) (n : Nat) : DownToParts p i n x j := by
  induction n generalizing x j with
  | zero => exact h
  | succ n step =>
    obtain ⟨u,y,e,l,t⟩ := lessInHalf p x i j h
    exact ⟨h,u,y,e,l,step y u t⟩

-- VI.10, 240b8–31. The exclusion concerns motion in its own right.
theorem carriedWithItsWhole {Y : Type} (p : Portions r Y) (x : Y)
    (carried moved : Prop) (ways : moved → carried ∨ r.motion (p.change x))
    (indivisible : ∀ a b, p.here x a → p.there x b → a = b) (h : moved) : carried :=
  (ways h).resolve_right (by
    intro changing
    obtain ⟨a,b,old,new,diff⟩ := partsInTransition (p.here x) (p.there x) (p.before x)
      (p.after x) _ (p.was x) (p.now x) (p.apart x) (p.atStart x) (p.atEnd x) changing
    exact diff (indivisible a b old new))

-- 236b10–18. Locomotion along a magnitude; no bisection of the quality itself.
theorem anotherPlace {Z : Type} (between : Z → Z → Prop)
    (gone : Z → Prop) (b : Z)
    (range : ∀ z, gone z → GapTest (∃ h, between b h ∧ between h z))
    (crossed : ∀ z h, gone z → between b h → between h z → gone h) :
    ¬ ∃ z, gone z ∧ ∀ h, between h z → ¬ gone h := by
  rintro ⟨z,g,first⟩
  obtain ⟨h,a,d⟩ := insideTheLead between b z (range z g)
  exact first h d (crossed z h g a d)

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
    (limited : ∀ i, i < n+1 → finite (t i) (t (i+1))) :
    (∀ i, i < n+1 → r.earlier (t i) (t (i+1))) ∧ finite (t 0) (t (n+1)) :=
  ⟨fun i h => (r.marks _ _ _ (parts i h)).1,finiteJoining finite join t n limited⟩

theorem measuringTheTime {A : Type} (x : Nat → A) (t : Nat → T) (n : Nat)
    (extent : A → A → Prop)
    (join : ∀ a b c, extent a b → extent b c → extent a c)
    (parts : ∀ i, i < n+1 → r.elapses (t i) (t (i+1)))
    (limited : ∀ i, i < n+1 → extent (x i) (x (i+1))) :
    (∀ i, i < n+1 → r.earlier (t i) (t (i+1))) ∧ extent (x 0) (x (n+1)) :=
  ⟨fun i h => (numberedChange r _ _ (parts i h)).1,finiteJoining extent join x n limited⟩

-- A duration with a positive interior split would not be the very
-- boundary at which the change is first complete (VI.3 and VI.5).
structure Finish (r : Reckoning T M) where
  done : T × T → Prop
  becoming : T × T → Prop
  w : T × T
  finished : done w
  over : done w → ¬ becoming w
  stage : ∀ u, r.elapses w.1 u → r.elapses u w.2 →
    (done (w.1,u) ∨ becoming (w.1,u)) ∧ (done (u,w.2) ∨ becoming (u,w.2))
  first : ∀ u, r.elapses w.1 u → r.elapses u w.2 → ¬done (w.1,u) ∧ ¬done (u,w.2)
  both : ∀ u, r.elapses w.1 u → r.elapses u w.2 →
    becoming (w.1,u) → becoming (u,w.2) → becoming w

theorem lastBoundary (z : Finish r) :
    ¬ ∃ u, r.elapses z.w.1 u ∧ r.elapses u z.w.2 := by
  let split := fun (_ a b : T × T) => ∃ u,
    r.elapses z.w.1 u ∧ r.elapses u z.w.2 ∧ a = (z.w.1,u) ∧ b = (u,z.w.2)
  have no := undividedCompletion z.w split z.done z.becoming
    (by rintro _ _ ⟨u,l,g,rfl,rfl⟩; exact z.stage u l g)
    (by rintro _ _ ⟨u,l,g,rfl,rfl⟩; exact z.first u l g)
    (by rintro _ _ ⟨u,l,g,rfl,rfl⟩; exact z.both u l g)
    (z.over z.finished)
  rintro ⟨u,l,g⟩
  exact no ⟨_,_,u,l,g,rfl,rfl⟩

theorem neitherProcessAtTheLimit (q : Race r D) (z : Finish r)
    (moves still : Prop)
    (compare : moves → ∃ d, q.slow z.w.1 z.w.2 d)
    (prior : still → r.elapses z.w.1 z.w.2) :
    ¬ moves ∧ ¬ still :=
  atAnInstant q z.w.1 z.w.2 (fun u a b => lastBoundary z ⟨u,a,b⟩) moves still compare prior

-- The divided stretch and the lead held during pursuit, VI.9.
theorem whileAhead {Z : Type} (slower faster : T → Z) (ahead : T → Prop)
    (distinct : ∀ t, ahead t → slower t ≠ faster t)
    (j : T) (goal : Z) (pursued : slower j = goal) (pursuer : faster j = goal) :
    ¬ ahead j ∧ ¬ ∀ t, slower t ≠ faster t := by
  have met := pursued.trans pursuer.symm
  exact ⟨fun h => distinct j h met,fun n => n j met⟩

theorem pursuitAndDivision {Z : Type} (q : Race r D) (i j : T) (d : D)
    (run : q.slow i j d)
    (slower faster : T → Z) (ahead : T → Prop)
    (distinct : ∀ t, ahead t → slower t ≠ faster t)
    (goal : Z) (pursued : slower j = goal) (pursuer : faster j = goal) :
    ¬ ((∀ n, Further r q i n j d) → ∀ t, ahead t) :=
  fun always => (whileAhead slower faster ahead distinct j goal pursued pursuer).1
    (always (alternateCuts r q i j d run) j)

-- VI.9 and VI.10 appeal to the exclusion of composition in VI.1.
theorem noSumOfNows {cut : Prop} (g : GapTest cut) (inference : Prop)
    (uses : inference → g.atoms) : ¬ inference :=
  fun h => noPointSum _ _ _ _ _ _ _ g.meet g.one g.distinct g.partless g.contact
    g.overlap g.parts (uses h)

theorem arrowAtANow (q : Race r D) (i j : T)
    (undivided : ∀ u, r.elapses i u → ¬r.elapses u j)
    (still equalSpace : Prop) (place : equalSpace) (earlier : still → r.elapses i j) :
    ¬ (equalSpace → still) := by
  have n : ¬still := fun k => noLeastDuration r q i j (earlier k) undivided
  exact fun h => n (h place)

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

-- VIII.8: a point actually used twice (as end and as start).
-- arrival.w.2 and departure bound the stay at this point.
structure Turn (r : Reckoning T M) where
  arrival : Finish r
  departure : T
  present : T → Prop
  waitAt : T → T → Prop
  atEnd : present arrival.w.2
  gone : ¬ present departure
  order : arrival.w.2 ≠ departure → r.elapses arrival.w.2 departure
  stayed : r.elapses arrival.w.2 departure → waitAt arrival.w.2 departure
  duration : ∀ a b, waitAt a b → r.elapses a b

theorem intervalAtTheTurn (v : Turn r) :
    v.waitAt v.arrival.w.2 v.departure := by
  have different : v.arrival.w.2 ≠ v.departure := fun e => v.gone (e ▸ v.atEnd)
  exact v.stayed (v.order different)

theorem pauseAtTheTurn (q : Race r D) (v : Turn r) :
    v.waitAt v.arrival.w.2 v.departure ∧ ¬ v.waitAt v.arrival.w.1 v.arrival.w.2 := by
  refine ⟨intervalAtTheTurn v,fun h => ?_⟩
  exact noLeastDuration r q _ _ (v.duration _ _ h)
    (fun u a b => lastBoundary v.arrival ⟨u,a,b⟩)

theorem actualHalves (single : Prop)
    (onPath : Turn r → Prop)
    (uninterrupted : ∀ v : Turn r, onPath v → v.waitAt v.arrival.w.2 v.departure → ¬single)
    (actual : Prop) (twoEnds : actual → ∃ v, onPath v) :
    single → ¬actual := by
  intro s h
  obtain ⟨v,onIt⟩ := twoEnds h
  exact uninterrupted v onIt (intervalAtTheTurn v) s

theorem possibleCuts (q : Race r D) (i j : T) (m : M) (h : r.counted m i j)
    (restrict : ∀ a b u, r.counted m a b → r.elapses a u → r.elapses u b →
      r.counted m a u ∧ r.counted m u b)
    (single : Prop) (one : single)
    (onPath : Turn r → Prop)
    (uninterrupted : ∀ v : Turn r, onPath v → v.waitAt v.arrival.w.2 v.departure → ¬single)
    (actual : Prop) (twoEnds : actual → ∃ v, onPath v) :
    ¬ ((∀ n, Divisions (r.counted m) n i j) → actual) :=
  fun force => actualHalves single onPath uninterrupted actual twoEnds one
    (force (motionByTime r q i j m h restrict))

-- Test of the rectilinear constituent. The type "continuous" here
-- means that a single everlasting locomotion can run along the line.
structure StraightRun (r : Reckoning T M) where
  continues : Prop
  returns : Prop
  terminates : Prop
  onPath : Turn r → Prop
  straight : returns ∨ terminates
  boundary : returns → ∃ v : Turn r, onPath v
  blocked : ∀ v, onPath v → v.waitAt v.arrival.w.2 v.departure → ¬continues
  finite : terminates → ¬continues

theorem aReturnBreaksTheCourse (k : StraightRun r) :
    k.returns → ¬ k.continues := by
  intro h
  obtain ⟨v,path⟩ := k.boundary h
  exact k.blocked v path (intervalAtTheTurn v)

theorem straightCannotGoOn (k : StraightRun r) :
    ¬ k.continues := k.straight.elim (aReturnBreaksTheCourse k) k.finite

structure Course (r : Reckoning T M) (continuous : Prop) where
  circle : Prop
  line : Prop
  mixed : Prop
  kind : circle ∨ line ∨ mixed
  straight : line → continuous → ∃ k : StraightRun r, k.continues
  component : mixed → continuous → ∃ k : StraightRun r, k.continues

theorem circleAlone {continuous : Prop} (k : Course r continuous)
    (unending : continuous) : k.circle := by
  refine k.kind.resolve_right ?_
  intro other
  obtain ⟨z,unbroken⟩ := (other.elim k.straight k.component) unending
  exact straightCannotGoOn z unbroken

theorem aroundOnePoint (contrary opposed straightBack retrace reach departing : Prop)
    (through : departing → reach)
    (straight : contrary → straightBack) (samePath : opposed → retrace)
    (arc : ¬straightBack) (continueOn : ¬retrace) :
    departing → reach ∧ ¬contrary ∧ ¬opposed :=
  fun h => ⟨through h,fun c => arc (straight c),fun a => continueOn (samePath a)⟩

theorem courseOfTheFirstHeaven (r : Reckoning T M)
    (boundary : TwoSided r) {unbroken continuous : Prop} (k : Course r continuous)
    (together : ChangeOnBothSides r → unbroken → continuous)
    (noGap : unbroken) : k.circle :=
  circleAlone k (together (bothSidesOfNow r boundary) noGap)

theorem directionOfTheHeaven (r : Reckoning T M)
    (boundary : TwoSided r) {unbroken continuous : Prop} (k : Course r continuous)
    (together : ChangeOnBothSides r → unbroken → continuous)
    (noGap : unbroken)
    (onward contrary opposed straightBack retrace reach departing : Prop)
    (through : k.circle → onward → departing → reach)
    (straight : contrary → straightBack) (samePath : opposed → retrace)
    (arc : k.circle → onward → ¬straightBack)
    (continueOn : k.circle → onward → ¬retrace) :
    onward → departing → reach ∧ ¬contrary ∧ ¬opposed := by
  intro sameDirection
  have j := courseOfTheFirstHeaven r boundary k together noGap
  exact aroundOnePoint contrary opposed straightBack retrace reach departing
    (through j sameDirection) straight samePath (arc j sameDirection)
    (continueOn j sameDirection)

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
    (t : M) (underway : working t)
    (complete : T → T → Prop)
    (parts : r.motion t → ∃ i j, r.counted t i j ∧ ¬ complete i j) :
    (∃ i j, r.elapses i j ∧ r.counted t i j) ∧
    ¬(∀ i j, r.counted t i j → complete i j) := by
  obtain ⟨_,moves,_⟩ := actualityOfBuilding working available building house r.motion
    subject eitherWay ends motion t underway
  obtain ⟨i,j,c,n⟩ := parts moves
  exact ⟨⟨i,j,(r.number i j).mpr ⟨t,c⟩,c⟩,fun all => n (all i j c)⟩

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
  obtain ⟨_,xy,yx⟩ := f.personal x y friend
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
    (d : Movers U) (unbroken continuous successive : Prop) (k : Course r continuous) (constant : U → Prop)
    (together : ChangeOnBothSides r → unbroken → continuous)
    (one : k.circle → continuous → ∃ x, d.drives x ∧ Acc d.via x)
    (replacement : ∀ y, d.drives y → ¬d.moved y → ¬constant y → successive)
    (apart : successive → ¬continuous) (noGap : unbroken)
    (intellect alive active : U → Prop)
    (asLife : ∀ u, intellect u → alive u) (awake : ∀ u, intellect u → active u)
    (lambda : ∀ u, d.drives u → ¬d.moved u → constant u → intellect u) :
    ∃ u, d.drives u ∧ ¬d.moved u ∧ constant u ∧ alive u ∧ active u := by
  obtain ⟨u,h,n,c⟩ := enduringSource r boundary d unbroken continuous successive constant
    together (one (courseOfTheFirstHeaven r boundary k together noGap)) replacement apart noGap
  exact ⟨u,h,n,c,livingIntellect intellect alive active asLife awake u (lambda u h n c)⟩

theorem divineStudy {U : Type} (alive active acts makes studies : U → Prop)
    (remaining : ∀ u, alive u → active u → ¬ acts u → ¬ makes u → studies u)
    (u : U) (life : alive u) (activity : active u) (noBusiness : ¬ acts u) (noMaking : ¬ makes u) :
    alive u ∧ studies u :=
  ⟨life,remaining u life activity noBusiness noMaking⟩

theorem humanKinship (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (l : L) (happy : a.attains l e.happiness)
    {U : Type} (studies : U → Prop) (u : U) (divine : studies u)
    (akin : L → U → Prop)
    (likeness : ∀ l u, contemplates l → studies u → akin l u) :
    a.whole l ∧ contemplates l ∧ studies u ∧ akin l u := by
  obtain ⟨life,human⟩ := contemplation e a intellectual contemplates highest activity l happy
  exact ⟨life,human,divine,likeness l u human divine⟩

-- The life and activity of one and the same mover are
-- supplied by Λ.7. The eliminations of EN X.8 retain their own grounds.
theorem contemplationOfTheMover (r : Reckoning T M)
    (boundary : TwoSided r) (d : Movers U) (unbroken continuous successive : Prop)
    (k : Course r continuous) (constant : U → Prop)
    (together : ChangeOnBothSides r → unbroken → continuous)
    (one : k.circle → continuous → ∃ x, d.drives x ∧ Acc d.via x)
    (replacement : ∀ y, d.drives y → ¬d.moved y → ¬constant y → successive)
    (apart : successive → ¬continuous) (noGap : unbroken)
    (intellect alive active : U → Prop)
    (asLife : ∀ u, intellect u → alive u) (awake : ∀ u, intellect u → active u)
    (lambda : ∀ u, d.drives u → ¬d.moved u → constant u → intellect u)
    (acts makes studies : U → Prop)
    (remaining : ∀ u, alive u → active u → ¬ acts u → ¬ makes u → studies u)
    (exclusions : ∀ u, d.drives u → ¬d.moved u → constant u → ¬acts u ∧ ¬makes u)
    (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (l : L) (happy : a.attains l e.happiness)
    (akin : L → U → Prop)
    (likeness : ∀ l u, contemplates l → studies u → akin l u) :
    ∃ u, d.drives u ∧ ¬d.moved u ∧ constant u ∧ studies u ∧ akin l u := by
  obtain ⟨u,h,n,c,life,present⟩ := activityOfFirstHeavenMover r boundary d unbroken
    continuous successive k constant together one replacement apart noGap
    intellect alive active asLife awake lambda
  obtain ⟨b,m⟩ := exclusions u h n c
  have t := (divineStudy alive active acts makes studies remaining u life present b m).2
  have rel := humanKinship e a intellectual contemplates highest activity l happy studies u t
    akin likeness
  exact ⟨u,h,n,c,rel.2.2⟩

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
    (criterion : ∀ c, common c → correct c)
    (c : C) (aim : common c) (onlyFreedom protest : Prop)
    (deviation : onlyFreedom → ¬ correct c) {f g u v : Nat}
    (status : f = g) (positive : 0 < f) (contribution : v < u)
    (challenge : ¬ shares f g u v → protest) :
    protest ∧ ¬ onlyFreedom :=
  ⟨challenge (claimOfFreedom status positive contribution),
    fun h => deviation h (criterion c aim)⟩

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
    admitted after after ∧ ¬ admitted before after :=
  ⟨fun _ h => Nat.le_trans (Nat.le_of_lt lower) h,
   Nat.le_refl _,Nat.not_le.mpr lower⟩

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
  exact ⟨⟨old,(lowerAssessment larger).2⟩,(assessmentRatio old total factor growth).2⟩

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
  obtain ⟨larger,_,test⟩ := proportionalLimit h t k g total positive x same
  exact ⟨⟨h,(lowerAssessment larger).2⟩,test⟩

theorem lostProportion (a b c d u v : Nat) (relative : b*c < a*d)
    (equalUnit : 0 < u) (same : shares 1 1 u v) :
    ¬ shares a b (c*u) (d*v) := by
  have eq := equalShares same (by decide) rfl
  have n : ¬ shares a b c d := fun e => Nat.ne_of_lt relative e.symm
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

-- Pol. V.7, 1307b6–19. EN III.3, 1112b11–24.
-- The projected vote is distinct from permission to stand again.
theorem repealAtThurii (s : Search M) (command vote repeal : M)
    (aim : s.wanted command) (route : s.needs command vote)
    (barrier : ¬ 5 ≤ (0 : Nat) → s.needs vote repeal)
    (done : M → Prop) (allowed further intact : Prop)
    (agreed : done repeal) (removed : done repeal → allowed)
    (more : further) (altered : further → ¬intact) :
    s.considered vote ∧ s.considered repeal ∧ allowed ∧ ¬(done repeal → intact) := by
  obtain ⟨⟨blocked,openNow⟩,failed⟩ := thuriiCouncillors (elapsed := 0) (by decide)
    allowed (done repeal) further intact agreed removed more altered
  obtain ⟨_,v,r⟩ := orderOfInquiry s command vote repeal aim route (barrier blocked)
  exact ⟨v,r,openNow,failed⟩

theorem sumsOfSmallOutlays (unit bound : Nat) (positive : 0 < unit) (small : unit < bound) :
    ¬ (∀ n, (∀ i : Nat, i < n → unit < bound) → n * unit < bound) := by
  obtain ⟨p,n,f⟩ := repeatedExpense unit bound positive small
  exact fun h => f (h n (fun _ _ => p))

inductive Charge where | command | treasury | guard

-- V.9. Each comparison concerns the particular charge at hand.
inductive Requisite where | practice | character

def weighFirst : Charge → Requisite
  | .command => .practice
  | .guard | .treasury => .character

def weighNext : Charge → Requisite
  | .command => .character
  | .guard | .treasury => .practice

theorem prioritiesOfSelection (x : Charge)
    (scarcer prefer : Requisite → Requisite → Prop)
    (test : ∀ u v, scarcer u v → prefer u v)
    (comparison : match x with
      | .command => scarcer .practice .character
      | .guard | .treasury => scarcer .character .practice) :
    prefer (weighFirst x) (weighNext x) := by
  apply test
  cases x <;> exact comparison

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
  obtain ⟨test,_,atLow⟩ := lowerAssessment lt
  refine ⟨fun x h => test _ (qualification x h),?_⟩
  intro x c e
  obtain ⟨l,a,j⟩ := roles x c
  exact ⟨l,a,j,fun h => atLow (e ▸ qualification x h : admitted high low)⟩

-- Pol. III.11, 1282a26–41 and V.9, 1309a33–1309b8.
theorem choosingGeneralsAndTreasurers {Person Assembly : Type}
    (citizen audit judge : Person → Prop)
    (partOf : Person → Assembly → Prop) (elects : Assembly → Prop)
    (roles : ∀ p, citizen p → (∃ a, partOf p a ∧ elects a) ∧ audit p ∧ judge p)
    (low highCommand highTreasury : Nat) (wealth : Person → Nat)
    (general treasurer : Person → Prop)
    (highG : low < highCommand) (highT : low < highTreasury)
    (officeG : ∀ p, general p → admitted highCommand (wealth p))
    (officeT : ∀ p, treasurer p → admitted highTreasury (wealth p))
    (p : Person) (participates : citizen p) (amount : wealth p = low)
    (scarcer : Charge → Requisite → Requisite → Prop)
    (prefer : Assembly → Charge → Requisite → Requisite → Prop)
    (test : ∀ a, elects a → ∀ j u v, scarcer j u v → prefer a j u v)
    (rarerG : scarcer .command .practice .character)
    (rarerT : scarcer .treasury .character .practice) :
    audit p ∧ ¬general p ∧ ¬treasurer p ∧
    ∃ a, partOf p a ∧ elects a ∧
      prefer a .command .practice .character ∧ prefer a .treasury .character .practice := by
  let vote := fun q => ∃ a, partOf q a ∧ elects a
  obtain ⟨⟨a,m,e⟩,r,_,g⟩ := (assemblyAndOffice citizen vote audit judge roles low highCommand
    highG wealth general officeG).2 p participates amount
  obtain ⟨_,_,_,t⟩ := (assemblyAndOffice citizen vote audit judge roles low highTreasury
    highT wealth treasurer officeT).2 p participates amount
  exact ⟨r,g,t,a,m,e,
    prioritiesOfSelection .command (scarcer .command) (prefer a .command) (test a e .command) rarerG,
    prioritiesOfSelection .treasury (scarcer .treasury) (prefer a .treasury) (test a e .treasury) rarerT⟩

theorem equalAndUnequalLimits (low high t k : Nat) (lt : low < high)
    (g : 1 < k) (pos : 0 < t) (small : 0 < low)
    (x : Nat) (same : shares t (k*t) low x) :
    low < x ∧ x < k*high ∧ ∀ w, admitted x (k*w) ↔ admitted low w := by
  obtain ⟨up,e,p⟩ := proportionalLimit low t k g pos small x same
  refine ⟨up,?_,p⟩
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left lt (Nat.zero_lt_of_lt g)

theorem choiceAtTarentum {R : Type} (elected lot : R → Prop)
    (method : ∀ x, elected x ∨ lot x) :
    (∀ {better : R → Prop}, (∀ x, elected x → better x) →
      ∀ x, ¬ lot x → elected x ∧ better x) ∧
    (∀ {popular : R → Prop}, (∀ x, lot x → popular x) →
      ∀ x, ¬ elected x → lot x ∧ popular x) := by
  constructor
  · intro _ purpose x h
    have p := (method x).resolve_right h
    exact ⟨p,purpose x p⟩
  · intro _ share x h
    have p := (method x).resolve_left h
    exact ⟨p,share x p⟩

theorem outsideTheLot {R : Type} (elected lot better needs : R → Prop)
    (method : ∀ x, elected x ∨ lot x) (purpose : ∀ x, elected x → better x)
    (arrangement : (∀ x, lot x) ∨ ∀ x, ¬ needs x → lot x) :
    ∀ x, ¬ lot x → (elected x ∧ better x) ∧ needs x :=
  fun x h => ⟨(choiceAtTarentum elected lot method).1 purpose x h,
    choosingByLot lot needs arrangement x h⟩

theorem militarySelection {Role : Type} (c : Role) (military experience trust : Role → Prop)
    (belongs : military c)
    (requirements : ∀ x, military x → experience x ∧ trust x)
    (scarcer prefer : Requisite → Requisite → Prop)
    (generals : scarcer .practice .character)
    (skill : ∀ u v, scarcer u v → prefer u v) :
    experience c ∧ trust c ∧ prefer .practice .character := by
  obtain ⟨e,h⟩ := requirements _ belongs
  exact ⟨e,h,prioritiesOfSelection .command scarcer prefer skill generals⟩

theorem firstConcessionAtThurii (allowed : Nat → Prop) (repeal further intact dominated : Prop)
    (agreed : repeal) (removed : repeal → ∀ e, e < 5 → allowed e)
    (more : further) (altered : further → ¬ intact) (outcome : dominated) :
    allowed 0 ∧ dominated ∧ ¬ (allowed 0 → intact) := by
  obtain ⟨test,bad⟩ := continuedCommand allowed repeal further intact agreed removed more altered
  have h := (test 0 (by decide)).2
  exact ⟨h,outcome,fun unchanged => bad (fun _ => unchanged h)⟩

theorem sittingDays (unit bound : Nat) (positive : 0 < unit) (small : unit < bound) :
    ∃ n, 1 < n ∧ ¬ n * unit < bound ∧ ∀ d, d < n → d * unit < n * unit := by
  obtain ⟨day,n,h⟩ := repeatedExpense unit bound positive small
  have more : 1 < n := Nat.lt_of_not_ge fun l =>
    h (Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right unit l) day)
  exact ⟨n,more,h,fun _ lt => Nat.mul_lt_mul_of_pos_right lt positive⟩

theorem courtsWithFewDays (crowded short unpaid willing costConcern hearings : Prop)
    (arranged : crowded ∧ short) (rich : unpaid)
    (participate : short → willing)
    (expense : short → unpaid → ¬ costConcern)
    (cases : crowded → willing → hearings) :
    ¬ costConcern ∧ willing ∧ hearings :=
  ⟨expense arranged.2 rich,participate arranged.2,cases arranged.1 (participate arranged.2)⟩

-- Pol. VI.4. Statements about populations retain the level of the class.
theorem fromFlockAndField (farm herd little busy often : Prop)
    (work : (farm ∨ herd) → little → busy) (time : busy → ¬often)
    (hardened fit outside ready : Prop) (flocks : herd → hardened ∧ fit ∧ outside)
    (service : hardened → fit → outside → ready) :
    ((farm ∨ herd) ∧ little → ¬often) ∧ (herd → ready) := by
  refine ⟨fun h => time (work h.1 h.2),?_⟩
  intro h
  obtain ⟨a,b,c⟩ := flocks h
  exact service a b c

inductive TownWork where | craft | market | hire

theorem attendingTheAssembly (near easy : TownWork → Prop)
    (crafts : near .craft) (trade : near .market) (labour : near .hire)
    (gather : ∀ x, near x → easy x)
    (rural townOnly permitted : Prop)
    (alone : townOnly → ¬rural) (requires : permitted → rural) :
    (∀ x, easy x) ∧ (townOnly → ¬ permitted) := by
  refine ⟨fun x => gather x ?_,fun t p => alone t (requires p)⟩
  cases x <;> assumption

theorem powerOfScrutiny {Person : Type} (citizen elect audit judge : Person → Prop)
    (roles : ∀ x, citizen x → elect x ∧ audit x ∧ judge x)
    (low high : Nat) (lt : low < high) (wealth : Person → Nat)
    (senior : Person → Prop) (qualification : ∀ x, senior x → admitted high (wealth x))
    (x : Person) (belongs : citizen x) (amount : wealth x = low)
    (fair : Prop)
    (effect : ((∀ y, citizen y → audit y) ∧ (∃ y, citizen y ∧ audit y ∧ ¬ senior y)) → fair) :
    ((∀ y, citizen y → audit y) ∧ (∃ y, citizen y ∧ audit y ∧ ¬ senior y)) ∧ fair := by
  obtain ⟨_,a,_,n⟩ := (assemblyAndOffice citizen elect audit judge roles low high lt wealth
    senior qualification).2 x belongs amount
  have d : (∀ y, citizen y → audit y) ∧ (∃ y, citizen y ∧ audit y ∧ ¬ senior y) :=
    ⟨fun y c => (roles y c).2.1,x,belongs,a,n⟩
  exact ⟨d,effect d⟩

-- V.3 and V.7. "Small" is not a unit shared by the laws in the two cities.
theorem abolishedMinimum (minimum : Nat) (positive : 0 < minimum) :
    ∃ w, admitted 0 w ∧ ¬ admitted minimum w :=
  ⟨0,(lowerAssessment positive).2⟩

theorem beginningAtThurii (allowed : Nat → Prop) (repeal further intact : Prop)
    (agreed : repeal) (removed : repeal → ∀ e, e < 5 → allowed e)
    (more : further) (altered : further → ¬ intact)
    (limits : Nat → Prop) (old : ∀ e, limits e ↔ 5 ≤ e) :
    ∃ e, ¬ limits e ∧ allowed e ∧ ¬intact := by
  obtain ⟨underFive,_⟩ := continuedCommand allowed repeal further intact agreed removed more altered
  have initial := underFive 0 (by decide)
  exact ⟨0,fun h => initial.1 ((old 0).mp h),initial.2,altered more⟩

-- V.7 refers back to the account in V.3. Values are assessed in
-- the units of the clause under review, never compared across cities.
inductive FirstAlteration where | property | reappointment

def admittedThen (m : Nat) (old : Nat → Prop) : FirstAlteration → Nat → Prop
  | .property => admitted m
  | .reappointment => old

def admittedNow (after : Nat → Prop) : FirstAlteration → Nat → Prop
  | .property => admitted 0
  | .reappointment => after

theorem changesFromSmallBeginnings (m : Nat) (positive : m > 0)
    (after : Nat → Prop) (repeal further intact : Prop)
    (agreed : repeal) (removed : repeal → ∀ e, e < 5 → after e)
    (more : further) (altered : further → ¬ intact)
    (old : Nat → Prop) (five : ∀ e, old e ↔ 5 ≤ e) :
    ∀ j, ∃ x, ¬ admittedThen m old j x ∧ admittedNow after j x ∧
      (j = .reappointment → ¬intact) := by
  intro j
  cases j with
  | property =>
    obtain ⟨w,a,n⟩ := abolishedMinimum m positive
    exact ⟨w,n,a,fun h => nomatch h⟩
  | reappointment =>
    obtain ⟨e,b,a,f⟩ := beginningAtThurii after repeal further intact
      agreed removed more altered old five
    exact ⟨e,b,a,fun _ => f⟩

-- VI.2. The implication is restricted to the list of offices that
-- actually remain outside the lottery.
theorem testForTheLot {Role : Type} (lot needs : Role → Prop) :
    ((∀ x, lot x) ∨ ∀ x, ¬ needs x → lot x) ↔ ∀ x, ¬ lot x → needs x :=
  ⟨choosingByLot lot needs,fun h => Or.inr (fun x n =>
    Classical.byContradiction fun a => n (h x a))⟩

-- IV.15, VI.2 and VI.4. The citizens choosing, those from whom the
-- choice is made, and the mode of choice have separate arguments.
theorem electorsAndEligibility {Person Office : Type}
    (citizen elect audit judge : Person → Prop)
    (roles : ∀ x, citizen x → elect x ∧ audit x ∧ judge x)
    (low high : Nat) (lt : low < high) (wealth : Person → Nat)
    (eligible : Person → Prop)
    (qualification : ∀ x, eligible x → admitted high (wealth x))
    (x : Person) (member : citizen x) (amount : wealth x = low)
    (elected lot needs : Office → Prop) (o : Office) (mode : elected o)
    (exclusive : ∀ j, elected j → ¬lot j) :
    (∃ p, citizen p ∧ elect p ∧ ¬eligible p) ∧
    ¬(∀ j, lot j) ∧ (((∀ j, lot j) ∨ (∀ j, ¬ needs j → lot j)) → needs o) := by
  obtain ⟨vote,_,_,outside⟩ := (assemblyAndOffice citizen elect audit judge roles
    low high lt wealth eligible qualification).2 x member amount
  have excluded := exclusive o mode
  exact ⟨⟨x,member,vote,outside⟩,fun each => excluded (each o),
    fun rule => (testForTheLot lot needs).mp rule o excluded⟩

-- Ath. Pol. 43.1, 61.1, 62.3. These predicates refer to a single
-- method of initial appointment, not to the subsequent review.
theorem electedForWar {Role : Type} (military vote lot repeatable : Role → Prop)
    (byVote : ∀ x, military x → vote x) (other : ∀ x, vote x → ¬ lot x)
    (again : ∀ x, military x → repeatable x) (x : Role) (h : military x) :
    vote x ∧ ¬ lot x ∧ repeatable x :=
  ⟨byVote x h,other x (byVote x h),again x h⟩

theorem requirementAtCommand (military vote lot repeatable needs : Charge → Prop)
    (byVote : ∀ x, military x → vote x) (other : ∀ x, vote x → ¬ lot x)
    (again : ∀ x, military x → repeatable x) (h : military .command) :
    repeatable .command ∧ ¬ (∀ x, lot x) ∧ ((∀ x, ¬needs x → lot x) → needs .command) := by
  obtain ⟨_,n,r⟩ := electedForWar military vote lot repeatable byVote other again _ h
  exact ⟨r, fun all => n (all _), fun rule => (testForTheLot lot needs).mp (Or.inr rule) _ n⟩

-- IV.15 distinguishes re-election from the gap between commands.
-- Only the clause about recurrence in Ath. Pol. 62.3 is compared.
def agreesOnReappointment (canRepeat : Prop) (interval : Nat → Prop) : Prop :=
  canRepeat ↔ ∃ e, interval e

theorem intervalOfReturn (military repeatable : Charge → Prop)
    (again : ∀ x, military x → repeatable x) (command : military .command)
    (old after : Nat → Prop) (five : ∀ e, old e ↔ 5 ≤ e)
    (repeal : Prop) (voted : repeal)
    (removed : repeal → ∀ e, e < 5 → after e) :
    agreesOnReappointment (repeatable .command) old ∧
    agreesOnReappointment (repeatable .command) after ∧ ¬old 0 ∧ after 0 := by
  have r := again _ command
  have z : 0 < 5 := by decide
  obtain ⟨before,now⟩ := repeatedCommand z (after 0) repeal voted (fun h => removed h 0 z)
  exact ⟨⟨fun _ => ⟨5,(five 5).mpr (Nat.le_refl 5)⟩,fun _ => r⟩,
    ⟨fun _ => ⟨0,now⟩,fun _ => r⟩,fun h => before ((five 0).mp h),now⟩

-- VI.2. On the reading "neither experience nor skill" no other office
-- has yet been checked by the fact that the command requires experience.
theorem experienceInCommand {Role : Type} (c : Role)
    (military experience trust craft : Role → Prop) (belongs : military c)
    (requirements : ∀ x, military x → experience x ∧ trust x)
    (scarcer prefer : Requisite → Requisite → Prop)
    (generals : scarcer .practice .character)
    (skill : ∀ u v, scarcer u v → prefer u v)
    (vote lot : Role → Prop)
    (byVote : ∀ x, military x → vote x) (other : ∀ x, vote x → ¬ lot x) :
    ¬ (∀ x, lot x) ∧ experience c ∧ trust c ∧ prefer .practice .character ∧
    ((∀ x, ¬ (experience x ∨ craft x) → lot x) ↔
      ∀ x, x ≠ c → ¬lot x → experience x ∨ craft x) := by
  obtain ⟨e,t,p⟩ := militarySelection c military experience trust belongs requirements
    scarcer prefer generals skill
  have notAll : ¬ (∀ x, lot x) := fun all => other _ (byVote _ belongs) (all _)
  have rule := testForTheLot lot (fun x => experience x ∨ craft x)
  refine ⟨notAll,e,t,p,fun h x _ => rule.mp (Or.inr h) x,fun h => ?_⟩
  apply Or.resolve_left _ notAll
  apply rule.mpr
  intro x excluded
  by_cases same : x = c
  · exact Or.inl (same.symm ▸ e)
  · exact h x same excluded

theorem officeAfterTrial {Person : Type} (votedOut trial acquitted resumes : Person → Prop)
    (refer : ∀ x, votedOut x → trial x)
    (returnToOffice : ∀ x, trial x → acquitted x → resumes x) :
    ∀ x, votedOut x → trial x ∧ (acquitted x → resumes x) :=
  fun x v => ⟨refer x v,returnToOffice x (refer x v)⟩

-- EN VII.3. A particular judgement and what actually moves the agent.
theorem tasteOfSomethingSweet {Food : Type} (sweet pleasant : Food → Prop)
    (all : ∀ x, sweet x → pleasant x) (x : Food) (thisOne : sweet x)
    (appetite taste avoid : Prop) (restrain : sweet x → avoid)
    (impulse : pleasant x → appetite → taste) (desire : appetite) :
    avoid ∧ taste := by
  obtain ⟨s,p⟩ := inThisCase sweet pleasant all x thisOne
  exact ⟨restrain s,impulse p desire⟩

-- Pol. V.9, 1309b9–14. Cases include the possibility Aristotle admits.
theorem capacityAndFriendship {Case : Type} (able friendly unrestrained serves : Case → Prop)
    (possible : ∃ x, able x ∧ friendly x ∧ unrestrained x ∧ ¬serves x) :
    ∃ x, unrestrained x ∧ ¬ (able x ∧ friendly x → serves x) := by
  obtain ⟨x,a,b,u,n⟩ := possible
  exact ⟨x,u,fun both => n (both ⟨a,b⟩)⟩

-- Pol. III.4, 1277a13–16 and V.9, 1309b9–14. EN VII.10, 1152a6–14.
-- A case concerns the same agent at the same time throughout.
theorem prudenceAndOffice {Case : Type}
    (able friendly unrestrained serves prudent goodRuler : Case → Prop)
    (possible : ∃ x, able x ∧ friendly x ∧ unrestrained x ∧ ¬serves x)
    (incompatible : ∀ x, prudent x → ¬unrestrained x)
    (judge : ∀ x, goodRuler x → prudent x) :
    ∃ x, unrestrained x ∧ ¬(able x ∧ friendly x → serves x) ∧
      ¬prudent x ∧ ¬goodRuler x := by
  obtain ⟨x,u,failure⟩ := capacityAndFriendship able friendly unrestrained serves possible
  have n : ¬prudent x := fun p => incompatible x p u
  exact ⟨x,u,failure,n,fun g => n (judge x g)⟩

-- VI.5. The branch with no regular public revenues.
theorem whenRevenuesFail (crowded short unpaid willing costConcern hearings : Prop)
    (plan : crowded ∧ short) (rich : unpaid)
    (participate : short → willing)
    (expense : short → unpaid → ¬ costConcern)
    (cases : crowded → willing → hearings)
    (unit bound days : Nat) (pos : 0 < unit) (small : unit < bound) :
    ¬ costConcern ∧ willing ∧ hearings ∧
    ∃ n, 1 < n ∧ ¬ n*unit < bound ∧ (days < n → days*unit < n*unit) := by
  obtain ⟨c,w,h⟩ := courtsWithFewDays crowded short unpaid willing costConcern hearings
    plan rich participate expense cases
  obtain ⟨n,many,l,m⟩ := sittingDays unit bound pos small
  exact ⟨c,w,h,n,many,l,m days⟩

theorem threeObols (people bound : Nat) (n : 0 < people) (small : people * 3 < bound) :
    (∀ k, (k+1) * (people * 3) = k * (people * 3) + people * 3) ∧
    ∃ d, 1 < d ∧ ¬ d * (people * 3) < bound ∧ ∀ k, k < d → k * (people * 3) < d * (people * 3) :=
  ⟨fun k => Nat.succ_mul k (people * 3),sittingDays _ _ (Nat.mul_pos n (by decide)) small⟩

-- V.8: locate the crossing rather than treating the whole sum as an
-- available disbursement. EN IV.1 and X.8: giving from this very fund.
theorem lastOutlay (unit fund : Nat) (positive : 0 < unit) (small : unit < fund) :
    ∃ k, k * unit < fund ∧ fund ≤ (k+1) * unit := by
  obtain ⟨_,n,large⟩ := repeatedExpense unit fund positive small
  induction n with
  | zero => exact False.elim (large (by simpa using Nat.lt_trans positive small))
  | succ n ih =>
    by_cases below : n * unit < fund
    · exact ⟨n,below,Nat.le_of_not_lt large⟩
    · exact ih below

theorem resourcesForGiving (unit fund : Nat) (positive : 0 < unit) (small : unit < fund)
    (giving : Nat → Prop) (requiresMoney : ∀ left, giving left → 0 < left) :
    ∃ k, 0 < fund - k * unit ∧ fund - k * unit ≤ unit ∧
      ¬ giving (fund - (k+1) * unit) := by
  obtain ⟨k,below,large⟩ := lastOutlay unit fund positive small
  refine ⟨k,Nat.sub_pos_of_lt below,?_,?_⟩
  · rw [Nat.succ_mul,Nat.add_comm] at large
    exact Nat.sub_le_iff_le_add.mpr large
  · intro g
    have left := requiresMoney _ g
    rw [Nat.sub_eq_zero_of_le large] at left
    exact Nat.lt_irrefl _ left


-- EN III.3 gives money as the example of a means one may be unable
-- to procure. Here the proposed payment is out of this fund only.
theorem deliberationOverTheBalance (unit fund : Nat) (positive : 0 < unit)
    (small : unit < fund) (giving : Nat → Prop)
    (requiresMoney : ∀ left, giving left → 0 < left)
    (s : Search M) (endSought gift draw : M)
    (aim : s.wanted endSought) (useGift : s.needs endSought gift)
    (outOfFund : s.needs gift draw) (withdraw : Nat → Prop)
    (stop : ∀ r, s.considered draw → ¬giving r → withdraw r) :
    ∃ k, 0 < fund - k * unit ∧ fund - k * unit ≤ unit ∧
      withdraw (fund - (k+1) * unit) := by
  have traced := (orderOfInquiry s endSought gift draw aim useGift outOfFund).2.2
  obtain ⟨k,p,smallRest,cannot⟩ := resourcesForGiving unit fund positive small giving requiresMoney
  exact ⟨k,p,smallRest,stop _ traced cannot⟩

-- VI.5. A chosen course of deliberation in a city with revenues.
theorem meansToAStart (s : Search M) (lasting allot collect : M)
    (aim : s.wanted lasting) (route : s.needs lasting allot)
    (first : s.needs allot collect) (last : s.last collect) :
    s.firstToDo collect :=
  (firstInAction s lasting allot collect aim route first last).2

theorem aPlotOrAStart (canBuy plot start : Prop)
    (enough : canBuy → plot) (otherwise : ¬canBuy → start) : plot ∨ start :=
  Classical.byCases (fun h => Or.inl (enough h)) (fun h => Or.inr (otherwise h))

theorem betweenAllotments (canBuy allAtOnce plot start rotate pay release : Prop)
    (enough : canBuy → plot) (otherwise : ¬canBuy → start)
    (turns : ¬ allAtOnce → rotate)
    (dues : rotate → pay) (exemption : rotate → release)
    (limited : ¬allAtOnce) :
    (plot ∨ start) ∧ pay ∧ release := by
  have r := turns limited
  exact ⟨aPlotOrAStart canBuy plot start enough otherwise,dues r,exemption r⟩

theorem wealthForWork (e : Ends E) (means land undertaking : E)
    (canBuy plot start : Prop)
    (enough : canBuy → plot) (otherwise : ¬canBuy → start)
    (purchase : plot → e.forSake means land)
    (seed : start → e.forSake means undertaking) :
    means ≠ e.happiness ∧ e.forSake means e.happiness := by
  have use : ∃ y, e.forSake means y := by
    rcases aPlotOrAStart canBuy plot start enough otherwise with a|b
    · exact ⟨land,purchase a⟩
    · exact ⟨undertaking,seed b⟩
  have ne : means ≠ e.happiness := by
    intro eq
    obtain ⟨y,h⟩ := use
    exact ((finalEnd e means).mpr eq).2 y h
  exact ⟨ne,(e.ordered means).resolve_left ne⟩

theorem moderateKingship {C : Type} (common correct : C → Prop)
    (rules : C → Rulers) (kind : C → Constitution → Prop)
    (criterion : ∀ c, common c → correct c)
    (names : ∀ c, common c → kind c (formOfRule (rules c)))
    (c : C) (aim : common c) (single : rules c = .one)
    (limited milder lessEnvy longer : Prop)
    (temper : kind c .kingship → limited → milder ∧ lessEnvy)
    (duration : kind c .kingship → milder → lessEnvy → longer)
    (less : limited) : correct c ∧ kind c .kingship ∧ milder ∧ lessEnvy ∧ longer := by
  obtain ⟨proper,one,_⟩ := correctForms common correct rules kind criterion names c aim
  have king := one single
  obtain ⟨a,b⟩ := temper king less
  exact ⟨proper,king,a,b,duration king a b⟩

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
    (each : ∀ p, z.citizen c p → z.good p)
    (inAccord habituated : P → Prop)
    (harmony : ∀ p, z.good p → inAccord p)
    (training : ∀ p, z.good p → habituated p) :
    ∀ p, z.citizen c p → inAccord p ∧ habituated p := by
  intro p member
  have good := each p member
  exact ⟨harmony p good,training p good⟩

-- VII.13, in the case preferred by Aristotle.
theorem citizensOfHappyCity (z : Civic C P) (c : C) (life : z.happy c)
    (participants : z.virtuous c → ∀ p, z.citizen c p → z.governs c p → z.good p)
    (allShare : ∀ p, z.citizen c p → z.governs c p)
    (inAccord habituated : P → Prop)
    (harmony : ∀ p, z.good p → inAccord p)
    (training : ∀ p, z.good p → habituated p) :
    ∀ p, z.citizen c p → inAccord p ∧ habituated p :=
  formation z c (fun p h => participants (civicActivity z c life).2.1 p h (allShare p h))
    inAccord habituated harmony training

-- Politics III.4 and VII.14. Learn the political rule of free people
-- from the position of one subject to it. EN VI.8 concerns knowledge of particulars.
theorem learningToGovern (served rulesWell prudent particulars experienced : P → Prop)
    (learn : ∀ p, rulesWell p → served p)
    (judge : ∀ p, rulesWell p → prudent p)
    (caseKnowledge : ∀ p, prudent p → particulars p)
    (byExperience : ∀ p, particulars p → experienced p) :
    ∀ p, rulesWell p → served p ∧ prudent p ∧ experienced p :=
  fun p w => ⟨learn p w, judge p w, byExperience p (caseKnowledge p (judge p w))⟩

theorem sharingInGovernment (z : Civic C P) (c : C) (life : z.happy c)
    (participants : z.virtuous c → ∀ p, z.citizen c p → z.governs c p → z.good p)
    (allShare : ∀ p, z.citizen c p → z.governs c p)
    (inAccord habituated : P → Prop)
    (harmony : ∀ p, z.good p → inAccord p)
    (training : ∀ p, z.good p → habituated p)
    (served rulesWell prudent particulars experienced : P → Prop)
    (learn : ∀ p, rulesWell p → served p)
    (judge : ∀ p, rulesWell p → prudent p)
    (caseKnowledge : ∀ p, prudent p → particulars p)
    (byExperience : ∀ p, particulars p → experienced p)
    (p : P) (member : z.citizen c p) (governing : rulesWell p) :
    (inAccord p ∧ habituated p) ∧ (served p ∧ prudent p ∧ experienced p) :=
  ⟨citizensOfHappyCity z c life participants allShare inAccord habituated
    harmony training p member,
    learningToGovern served rulesWell prudent particulars experienced learn
      judge caseKnowledge byExperience p governing⟩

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
