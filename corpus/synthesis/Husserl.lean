import chapters.Husserl

namespace Synthesis.Husserl
open Roundtrip.Husserl

variable {X I V : Type}

/-- §32. Bracketing concerns use as a ground. The constructor
description refers to how a determination is given. -/
inductive Judgment (X I V : Type)
  | affirms (x : X)
  | denies (x : X)
  | description (x : X) (i : I) (v : V)

def worldly : Judgment X I V → Prop
  | .description .. => False
  | _ => True

/-- §§41, 44, 131, 143. Sample one concordant line in the ideal
continuum. Content records determinations fulfilled so far, not the
currently visible surfaces. The sample may pause or repeat. -/
structure Line (X I V : Type) where
  pole : Nat → X
  content : Nat → I → V → Prop
  fixed : ∀ n, pole (n+1) = pole n
  definite : ∀ n i a b, content n i a → content n i b → a = b
  retains : ∀ n i v, content n i v → content (n+1) i v
  further : ∀ n, ∃ m i v, n < m ∧ content m i v ∧ ¬ content n i v

variable (r : Line X I V)

def basis (n : Nat) : Judgment X I V → Prop
  | .description x i v => x = r.pole n ∧ r.content n i v
  | _ => True

def licensed (n : Nat) := active (basis r n) worldly
def along (i : I) (v : V) := ∃ n, r.content n i v
def takes (n : Nat) (K : I → V → Prop) :=
  ∀ i v, K i v → licensed r n (.description (r.pole 0) i v)

theorem suspended (n : Nat) (x : X) :
    ¬ licensed r n (.affirms x) ∧ ¬ licensed r n (.denies x) ∧
    ∀ i v, licensed r n (.description x i v) ↔ (x = r.pole n ∧ r.content n i v) := by
  have h := limitedSuspension (basis r n) worldly (.affirms x) (.denies x) trivial trivial
  exact ⟨h.1,h.2.1,fun _ _ => ⟨fun a => a.1, fun t => ⟨t,id⟩⟩⟩

theorem samePole (pole : Nat → X) (fixed : ∀ k, pole (k+1) = pole k) (n : Nat) :
    pole n = pole 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (fixed n).trans ih

theorem givenAsSuch (n : Nat) (i : I) (v : V) :
    licensed r n (.description (r.pole 0) i v) ↔ r.content n i v := by
  rw [(suspended r n _).2.2]
  exact ⟨And.right,fun h => ⟨(samePole r.pole r.fixed n).symm,h⟩⟩

theorem scopeOfIntuition (n : Nat) (K : I → V → Prop) :
    takes r n K ↔ ∀ P : I × V → Prop, (∀ i v, r.content n i v → P (i,v)) →
      ∀ i v, K i v → P (i,v) := by
  constructor
  · intro h P hp i v k
    exact hp i v ((givenAsSuch r n i v).mp (h i v k))
  · intro h i v k
    exact (givenAsSuch r n i v).mpr
      (h (fun t => r.content n t.1 t.2) (fun _ _ a => a) i v k)

theorem retainedThrough {n m : Nat} (le : n ≤ m) :
    ∀ i v, r.content n i v → r.content m i v := by
  intro i v h
  induction le with
  | refl => exact h
  | step _ ih => exact r.retains _ i v ih

theorem canReturn {n m : Nat} (le : n ≤ m) :
    ∀ i v, r.content n i v → licensed r m (.description (r.pole 0) i v) :=
  fun i v h => (givenAsSuch r m i v).mpr (retainedThrough r le i v h)

theorem coherent (i : I) (v u : V) (a : along r i v) (b : along r i u) : v = u := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  rcases Nat.le_total n m with le|le
  · exact r.definite m i v u (retainedThrough r le i v h) k
  · exact r.definite n i v u h (retainedThrough r le i u k)

theorem stillOpen (n : Nat) :
    ∃ m i v, n < m ∧ r.pole m = r.pole n ∧ r.content m i v ∧ ∀ u, ¬ r.content n i u := by
  obtain ⟨m,i,v,le,showing,notYet⟩ := r.further n
  refine ⟨m,i,v,le,(samePole r.pole r.fixed m).trans (samePole r.pole r.fixed n).symm,showing,?_⟩
  intro u earlier
  have eq := coherent r i v u ⟨m,showing⟩ ⟨n,earlier⟩
  exact notYet (eq.symm ▸ earlier)

theorem noFinalDisplay (n : Nat) : ¬ takes r n (along r) := by
  intro h
  obtain ⟨m,i,v,_,a,b⟩ := r.further n
  exact b ((scopeOfIntuition r n _).mp h (fun t => r.content n t.1 t.2)
    (fun _ _ u => u) i v ⟨m,a⟩)

theorem adequateAsIdea :
    (∀ K : I → V → Prop, (∀ n i v, r.content n i v → K i v) ↔
      (∀ i v, along r i v → K i v)) ∧
    ¬ ∃ n, ∀ m i v, r.content m i v → r.content n i v := by
  have rule : ∀ K : I → V → Prop, (∀ n i v, r.content n i v → K i v) ↔
      (∀ i v, along r i v → K i v) :=
    fun _ => ⟨fun h i v ⟨n,k⟩ => h n i v k,fun h n i v k => h i v ⟨n,k⟩⟩
  refine ⟨rule,?_⟩
  rintro ⟨n,all⟩
  apply noFinalDisplay r n
  intro i v h
  exact (givenAsSuch r n i v).mpr ((rule _).mp all i v h)

-- §§130–131. Only the more precise value is open. That this is a
-- determination intended in advance has to be supplied separately.
def pending (n : Nat) (i : I) :=
  ∀ v, ¬ licensed r n (.description (r.pole 0) i v)

theorem noSpecificValue (n : Nat) (i : I) :
    pending r n i ↔ ∀ v, ¬ r.content n i v := by
  constructor
  · exact fun h v hv => h v ((givenAsSuch r n i v).mpr hv)
  · exact fun h v hv => h v ((givenAsSuch r n i v).mp hv)

theorem moreDeterminate (n : Nat) :
    ∃ m i v, n < m ∧ r.pole m = r.pole n ∧ pending r n i ∧
      licensed r m (.description (r.pole 0) i v) ∧
      ∀ k, m ≤ k → licensed r k (.description (r.pole 0) i v) := by
  obtain ⟨m,i,v,l,eq,now,notYet⟩ := stillOpen r n
  exact ⟨m,i,v,l,eq,(noSpecificValue r n i).mpr notYet,
    (givenAsSuch r m i v).mpr now,fun _ le => canReturn r le i v now⟩

-- §§142–144. A family of discrete samples. The index J does not
-- assert that every possible trajectory is exhausted by the samples.
variable {J : Type}

structure FieldOfAppearance (J X I V : Type) where
  line : J → Line X I V
  center : X
  common : ∀ j, (line j).pole 0 = center
  allowed : I → V → Prop
  rule : ∀ j n i v, (line j).content n i v → allowed i v

variable (p : FieldOfAppearance J X I V)

def shows (j : J) (n : Nat) (i : I) (v : V) :=
  licensed (p.line j) n (.description p.center i v)

def fieldContent (i : I) (v : V) := ∃ j n, shows p j n i v

theorem oneCenter (j : J) (n : Nat) :
    (p.line j).pole n = p.center ∧
    ∀ i v, shows p j n i v ↔ (p.line j).content n i v := by
  refine ⟨(samePole (p.line j).pole (p.line j).fixed n).trans (p.common j),?_⟩
  intro i v
  unfold shows
  rw [← p.common j]
  exact givenAsSuch (p.line j) n i v

theorem lawfulExtension (j : J) (n : Nat) :
    ∃ m i v, n < m ∧ p.allowed i v ∧ (∀ u, ¬ shows p j n i u) ∧
      ∀ k, m ≤ k → shows p j k i v := by
  obtain ⟨m,i,v,l,_,notYet,now,keep⟩ := moreDeterminate (p.line j) n
  have h := (givenAsSuch (p.line j) m i v).mp now
  refine ⟨m,i,v,l,p.rule j m i v h,?_,?_⟩
  · intro u
    unfold shows
    rw [← p.common j]
    exact notYet u
  · intro k le
    unfold shows
    rw [← p.common j]
    exact keep k le

-- Compatibility across lines is claimed only for segments whose
-- determinations are together exhibited on a concordant line.
theorem connectedReadings (j k u : J) (n m : Nat)
    (left : ∀ i v, shows p j n i v → along (p.line u) i v)
    (right : ∀ i v, shows p k m i v → along (p.line u) i v)
    (i : I) (v w : V) (a : (p.line j).content n i v)
    (b : (p.line k).content m i w) : v = w :=
  coherent (p.line u) i v w (left i v (((oneCenter p j n).2 i v).mpr a))
    (right i w (((oneCenter p k m).2 i w).mpr b))

theorem collectedLines (K : I → V → Prop) :
    (∀ j, ∀ i v, along (p.line j) i v → K i v) ↔
      (∀ i v, fieldContent p i v → K i v) := by
  constructor
  · rintro h i v ⟨j,n,a⟩
    exact (adequateAsIdea (p.line j)).1 K |>.mpr (h j) n i v (((oneCenter p j n).2 i v).mp a)
  · intro h j
    apply ((adequateAsIdea (p.line j)).1 K).mp
    exact fun n i v a => h i v ⟨j,n,((oneCenter p j n).2 i v).mpr a⟩

theorem fieldAndAct :
    (∀ i v, fieldContent p i v → p.allowed i v) ∧
    (∀ j n, ∃ i v, fieldContent p i v ∧ ¬ shows p j n i v) := by
  refine ⟨(collectedLines p p.allowed).mp ?_,?_⟩
  · rintro j i v ⟨n,a⟩
    exact p.rule j n i v a
  · intro j n
    obtain ⟨m,i,v,_,_,miss,keep⟩ := lawfulExtension p j n
    exact ⟨i,v,⟨j,m,keep m (Nat.le_refl _)⟩,miss v⟩

-- Lectures §§11–13, 39. A finite record of modifications of one
-- phase within a continuous passage. No unit of clock time is fixed.
inductive Trace (A : Type) where
  | impression : A → Trace A
  | retained : Trace A → Trace A

namespace Trace
variable {A : Type}

def origin : Trace A → A
  | .impression x => x
  | .retained t => t.origin

def previous : Trace A → Option (Trace A)
  | .impression _ => none
  | .retained t => some t

def modify (s : Trace A) : Nat → Trace A
  | 0 => s
  | n+1 => .retained (modify s n)

end Trace

variable {Phase : Type} (t : Trace Phase)

theorem retainedPhase :
    (Trace.retained t).origin = t.origin ∧
    (Trace.retained t).previous = some t ∧
    ∀ z, Trace.retained t ≠ Trace.impression z := by
  exact ⟨rfl,rfl,fun _ h => by cases h⟩

theorem modification (n : Nat) :
    (t.modify n).origin = t.origin ∧ (t.modify (n+1)).previous = some (t.modify n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨(retainedPhase (t.modify n)).1.trans ih.1,rfl⟩

theorem earlierImpression :
    ∃ n, t = (Trace.impression t.origin).modify n := by
  induction t with
  | impression x => exact ⟨0,rfl⟩
  | retained s ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,congrArg Trace.retained h⟩

theorem twoIntentionalities (z : Phase) (n : Nat) :
    ∃ s : Trace Phase, s.origin = z ∧ s.previous = some ((Trace.impression z).modify n) ∧
      s ≠ Trace.impression z := by
  let i := Trace.impression z
  have k := modification i (n+1)
  exact ⟨i.modify (n+1),k.1,(modification i n).2,(retainedPhase (i.modify n)).2.2 z⟩

-- The temporally identified phase belongs to one of the perceptual
-- acts. Content previously fulfilled stays available by concordance.
theorem retainedPerception (k n : Nat) (i : I) (v : V) (seen : r.content n i v) :
    let e := Trace.impression n
    (e.modify (k+1)).origin = n ∧ (e.modify (k+1)).previous = some (e.modify k) ∧
    r.pole (n+(k+1)) = r.pole n ∧
    licensed r (n+(k+1)) (.description (r.pole n) i v) := by
  intro e
  have eq := samePole r.pole r.fixed n
  refine ⟨(modification e (k+1)).1,(modification e k).2,
    (samePole r.pole r.fixed _).trans eq.symm,?_⟩
  rw [eq]
  exact canReturn r (Nat.le_add_right n (k+1)) i v seen

theorem fromRetainedRecord (s : Trace Nat) (i : I) (v : V) (seen : r.content s.origin i v) :
    ∃ k, s = (Trace.impression s.origin).modify k ∧
      ((Trace.impression s.origin).modify (k+1)).previous = some s ∧
      r.pole (s.origin+(k+1)) = r.pole s.origin ∧
      licensed r (s.origin+(k+1)) (.description (r.pole s.origin) i v) := by
  obtain ⟨k,h⟩ := earlierImpression s
  obtain ⟨_,prev,pole,desc⟩ := retainedPerception r k s.origin i v seen
  exact ⟨k,h,prev.trans (congrArg some h.symm),pole,desc⟩

-- Ideen I §§1, 29, 151. A local field for each subject. Shared
-- identification is mediated; sameness of perspective is never required.
structure Community (People J X Y I V : Type) where
  view : People → FieldOfAppearance J X I V
  identify : People → X → Y
  body : People → People → Prop
  empathy : People → People → Prop
  given : People → People → Prop
  original : People → People → Prop
  agreement : People → People → Prop
  mediated : ∀ a b, empathy a b → body a b ∧ given a b ∧ ¬ original a b
  common : ∀ a b, empathy a b → agreement a b →
    identify a (view a).center = identify b (view b).center

variable {People Y : Type} (c : Community People J X Y I V) (u w : People)

theorem experienceOfAnother (h : c.empathy u w) :
    c.body u w ∧ c.given u w ∧ ¬ c.original u w := c.mediated u w h

def objectAt (j : J) (n : Nat) :=
  c.identify u (((c.view u).line j).pole n)

theorem acrossPerspectives (h : c.empathy u w) (agree : c.agreement u w)
    (j k : J) (n m : Nat) :
    c.given u w ∧ ¬ c.original u w ∧ objectAt c u j n = objectAt c w k m := by
  obtain ⟨_,given,nonorig⟩ := experienceOfAnother c u w h
  unfold objectAt
  rw [(oneCenter (c.view u) j n).1,(oneCenter (c.view w) k m).1]
  exact ⟨given,nonorig,c.common u w h agree⟩

def throughAnother (i : I) (v : V) := ∃ b, c.empathy u b ∧ c.agreement u b ∧
    fieldContent (c.view b) i v

theorem sharedDetermination (h : c.empathy u w) (agree : c.agreement u w)
    (j k : J) (n m : Nat) (i : I) (v : V)
    (seen : ((c.view w).line k).content m i v)
    (missing : ¬ shows (c.view u) j n i v) :
    objectAt c u j n = objectAt c w k m ∧ throughAnother c u i v ∧
    (c.view w).allowed i v ∧ ¬ shows (c.view u) j n i v := by
  have f : fieldContent (c.view w) i v :=
    ⟨k,m,((oneCenter (c.view w) k m).2 i v).mpr seen⟩
  exact ⟨(acrossPerspectives c u w h agree j k n m).2.2,⟨w,h,agree,f⟩,
    (fieldAndAct (c.view w)).1 i v f,missing⟩

def incorporates (K : I → V → Prop) :=
  ∀ i v, K i v → along r i v

theorem jointConfirmation (i : I) (v z : V)
    (own : fieldContent (c.view u) i v) (other : throughAnother c u i z)
    (left : incorporates r (fieldContent (c.view u)))
    (right : incorporates r (throughAnother c u)) : v = z :=
  coherent r i v z (left i v own) (right i z other)

theorem conflictOfReadings (i : I) (v z : V)
    (own : fieldContent (c.view u) i v) (other : throughAnother c u i z) (diff : v ≠ z) :
    ¬ ∃ r : Line X I V, incorporates r (fieldContent (c.view u)) ∧
      incorporates r (throughAnother c u) := by
  rintro ⟨q,a,b⟩
  exact diff (jointConfirmation q c u i v z own other a b)

-- Fifth Meditation §§44, 47, 50–55. One encounter.
structure Pair (B : Type) where
  own : B
  there : B
  remains : B → Prop
  immediate : B → Prop
  here : remains own
  control : immediate own
  only : ∀ b, remains b → immediate b → b = own
  appears : remains there
  apart : there ≠ own
  alike : Prop
  paired : Prop
  transferred : Prop
  association : remains own → remains there → alike → paired
  awakening : immediate own → paired → transferred

variable {B : Type} (d : Pair B)

theorem distinctiveBody :
    d.remains d.own ∧ d.immediate d.own ∧ d.remains d.there ∧ ¬ d.immediate d.there :=
  ⟨d.here,d.control,d.appears,fun h => d.apart (d.only _ d.appears h)⟩

theorem pairedBodies (sim : d.alike) :
    d.paired ∧ d.transferred ∧ ¬ d.immediate d.there := by
  obtain ⟨a,b,g,h⟩ := distinctiveBody d
  have p := d.association a g sim
  exact ⟨p,d.awakening b p,h⟩

structure Signs where
  behavior : Nat → Prop
  indicates : Nat → Prop
  fits : Nat → Prop
  manifest : ∀ n, behavior n → indicates n

def consistentSigns (z : Signs) (k : Nat) := ∀ n, n ≤ k → z.indicates n ∧ z.fits n

theorem stagesOfBehavior (z : Signs) (k : Nat)
    (seen : ∀ n, n ≤ k → z.behavior n) (fits : ∀ n, n ≤ k → z.fits n) :
    consistentSigns z k :=
  fun n h => ⟨z.manifest n (seen n h),fits n h⟩

theorem breakInBehavior (z : Signs) (n k : Nat) (le : n ≤ k) (fail : ¬ z.fits n) :
    ¬ consistentSigns z k ∧ ¬ ((∀ i, i ≤ k → z.behavior i) ∧ (∀ i, i ≤ k → z.fits i)) := by
  have neg : ¬ consistentSigns z k := fun h => fail (h n le).2
  exact ⟨neg, fun h => neg (stagesOfBehavior z k h.1 h.2)⟩

variable (z : Signs) (k : Nat)

theorem verifiedAppresentation (sim : d.alike)
    (seen : ∀ n, n ≤ k → z.behavior n) (fits : ∀ n, n ≤ k → z.fits n)
    (confirm : d.transferred → consistentSigns z k → c.empathy u w) :
    c.empathy u w ∧ c.body u w ∧ c.given u w ∧ ¬ c.original u w := by
  have h := confirm (pairedBodies d sim).2.1 (stagesOfBehavior z k seen fits)
  exact ⟨h,experienceOfAnother c u w h⟩

theorem noOriginalAccess (belongs : Prop)
    (originalOwn : c.original u w → belongs) (foreign : ¬ belongs) :
    ¬ c.original u w := fun h => foreign (originalOwn h)

structure Place (L : Type) where
  here : L
  there : L
  different : here ≠ there
  canMove : L → Prop
  possibleHere : L → Prop
  shift : ∀ l, canMove l → possibleHere l
  canGo : canMove there

variable {L : Type} (p : Place L)

theorem changeOfPlace :
    p.possibleHere p.there ∧ p.there ≠ p.here :=
  ⟨p.shift _ p.canGo,Ne.symm p.different⟩

theorem otherHere (hisHere : L → Prop) (sim : d.alike)
    (overlap : d.transferred → p.possibleHere p.there → hisHere p.there) :
    hisHere p.there ∧ p.there ≠ p.here ∧ ¬ d.immediate d.there := by
  obtain ⟨_,transfer,neg⟩ := pairedBodies d sim
  obtain ⟨can,ne⟩ := changeOfPlace p
  exact ⟨overlap transfer can,ne,neg⟩

theorem sameOrganism (hisHere : L → Prop) (sim : d.alike)
    (overlap : d.transferred → p.possibleHere p.there → hisHere p.there)
    (asHis : L → B) (given : c.given u w)
    (fusion : c.given u w → hisHere p.there → d.there = asHis p.there) :
    d.there = asHis p.there ∧ ¬ d.immediate (asHis p.there) := by
  obtain ⟨h,_,neg⟩ := otherHere d p hisHere sim overlap
  have eq := fusion given h
  exact ⟨eq,eq ▸ neg⟩

structure MutualReference where
  sim : d.alike
  seen : ∀ n, n ≤ k → z.behavior n
  fits : ∀ n, n ≤ k → z.fits n
  confirm : d.transferred → consistentSigns z k → c.empathy u w
  correspond : c.agreement u w

structure Encounter extends MutualReference c u w d z k where
  hisHere : L → Prop
  overlap : d.transferred → p.possibleHere p.there → hisHere p.there
  asHis : L → B
  fusion : c.given u w → hisHere p.there → d.there = asHis p.there

theorem naturalIdentity (e : Encounter c u w d z k p) (a b : J) (m n : Nat) :
    c.empathy u w ∧ c.agreement u w ∧ ¬ c.original u w ∧ d.there = e.asHis p.there ∧
    objectAt c u a m = objectAt c w b n := by
  obtain ⟨h,_,g,no⟩ := verifiedAppresentation c u w d z k e.sim e.seen e.fits e.confirm
  have organ := (sameOrganism c u w d p e.hisHere e.sim e.overlap e.asHis g e.fusion).1
  exact ⟨h,e.correspond,no,organ,(acrossPerspectives c u w h e.correspond a b m n).2.2⟩

theorem determinateThroughAnother (e : MutualReference c u w d z k) (a b : J) (m n : Nat)
    (i : I) (v y : V) (seen : ((c.view w).line b).content n i v)
    (missing : ¬ shows (c.view u) a m i v) (own : fieldContent (c.view u) i y)
    (left : incorporates r (fieldContent (c.view u)))
    (right : incorporates r (throughAnother c u)) :
    throughAnother c u i v ∧ ¬ shows (c.view u) a m i v ∧ y = v := by
  have h := (verifiedAppresentation c u w d z k e.sim e.seen e.fits e.confirm).1
  obtain ⟨_,f,_,absent⟩ := sharedDetermination c u w h e.correspond a b m n i v seen missing
  exact ⟨f,absent,jointConfirmation r c u i y v own f left right⟩

-- Fifth Meditation §55. Availability in a given layer can differ.
theorem missingLayer (enc : MutualReference c u w d z k) (a b : J) (m n : Nat)
    (i : I) (v : V) (seen : ((c.view w).line b).content n i v)
    (lacks : ∀ y, ¬ fieldContent (c.view u) i y) :
    objectAt c u a m = objectAt c w b n ∧ throughAnother c u i v ∧
    fieldContent (c.view u) ≠ fieldContent (c.view w) := by
  have h := (verifiedAppresentation c u w d z k enc.sim enc.seen enc.fits enc.confirm).1
  have missing : ¬ shows (c.view u) a m i v := fun f => lacks v ⟨a,m,f⟩
  obtain ⟨eq,fromW,_⟩ := sharedDetermination c u w h enc.correspond a b m n i v seen missing
  have there : fieldContent (c.view w) i v :=
    ⟨b,n,((oneCenter (c.view w) b n).2 i v).mpr seen⟩
  exact ⟨eq,fromW,fun same => lacks v (same.symm ▸ there)⟩

theorem layerWithoutOpposition (i : I) (v : V) (report : throughAnother c u i v)
    (lacks : ∀ y, ¬ fieldContent (c.view u) i y) :
    throughAnother c u i v ∧ ¬ ∃ y, fieldContent (c.view u) i y ∧ y ≠ v :=
  ⟨report,fun ⟨y,h,_⟩ => lacks y h⟩

theorem normalBasis {W : Type} (unusual normal animal : W → Prop) (varies : W → W → Prop)
    (reference : ∀ x, unusual x → ∃ y, normal y ∧ varies x y)
    (asVariant : ∀ x, animal x → unusual x)
    (x : W) (experienced : animal x) :
    unusual x ∧ ∃ y, normal y ∧ varies x y :=
  ⟨asVariant x experienced,reference x (asVariant x experienced)⟩

-- Keep both records of an incompatible pair apart from a later
-- corrected, concordant content. No choice of a culprit is made.
theorem revisingConflict (i : I) (v y : V)
    (own : fieldContent (c.view u) i v) (other : throughAnother c u i y) (diff : v ≠ y)
    (a b : I → V → Prop)
    (left : incorporates r a) (right : incorporates r b) :
    (¬ ∃ l : Line X I V, incorporates l (fieldContent (c.view u)) ∧
      incorporates l (throughAnother c u)) ∧ ¬(a i v ∧ b i y) := by
  refine ⟨conflictOfReadings c u i v y own other diff,?_⟩
  exact fun h => diff (coherent r i v y (left _ _ h.1) (right _ _ h.2))

-- §56. Mutual presence in the two perceptual fields, when actual.
theorem otherForEach (ours : c.empathy u w) (theirs : c.empathy w u) :
    (c.body u w ∧ c.body w u) ∧ (c.given u w ∧ c.given w u) ∧
      (¬ c.original u w ∧ ¬ c.original w u) := by
  obtain ⟨a,b,g⟩ := experienceOfAnother c u w ours
  obtain ⟨x,y,z'⟩ := experienceOfAnother c w u theirs
  exact ⟨⟨a,x⟩,⟨b,y⟩,g,z'⟩

-- §58. A communicative act goes from an I to a Thou.
structure Social (P A : Type) where
  addresses : A → P → P → Prop
  communicates : P → P → Prop
  medium : ∀ i j, communicates i j → ∃ a, addresses a i j

variable {Acts : Type} (soc : Social People Acts)

theorem intentionalAddress
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (communicate : soc.communicates u w) :
    (∃ a, soc.addresses a u w) ∧ c.body u w ∧ c.given u w ∧ ¬ c.original u w := by
  obtain ⟨a,h⟩ := soc.medium u w communicate
  exact ⟨⟨a,h⟩,experienceOfAnother c u w (requires _ _ _ h)⟩

theorem reciprocalCommunication
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (going : soc.communicates u w) (coming : soc.communicates w u) :
    (∃ a b, soc.addresses a u w ∧ soc.addresses b w u) ∧
    (c.given u w ∧ c.given w u) ∧ (¬ c.original u w ∧ ¬ c.original w u) := by
  obtain ⟨a,h⟩ := soc.medium u w going
  obtain ⟨b,k'⟩ := soc.medium w u coming
  exact ⟨⟨a,b,h,k'⟩,(otherForEach c u w (requires _ _ _ h) (requires _ _ _ k')).2⟩

theorem higherPerson {G : Type} (group : G) (higher community spiritual : G → Prop)
    (special : ∀ g, higher g → community g)
    (objectivity : ∀ g, community g → spiritual g) (given : higher group) :
    community group ∧ spiritual group :=
  ⟨special _ given,objectivity _ (special _ given)⟩

-- §58. The same nature can underlie different cultural environments.
theorem severalCultures {Environment World : Type}
    (milieu : People → Environment) (nature : People → World)
    (works : People → Prop) (formed : People → World → Environment → Prop)
    (common : ∀ a b, nature a = nature b)
    (activity : ∀ a, works a)
    (humanValue : ∀ a, works a → formed a (nature a) (milieu a))
    (different : milieu u ≠ milieu w) :
    nature u = nature w ∧ milieu u ≠ milieu w ∧
      formed u (nature u) (milieu u) ∧ formed w (nature u) (milieu w) := by
  have same := common u w
  exact ⟨same,different,humanValue u (activity u),same.symm ▸ humanValue w (activity w)⟩

theorem historicalAccess {G : Type} (g : G)
    (member immediate canDeepen : People → G → Prop)
    (native : ∀ a, member a g → canDeepen a g)
    (specific : ∀ a, immediate a g → member a g)
    (inGroup : member u g) :
    canDeepen u g ∧ ∀ b, ¬member b g → ¬ immediate b g ∧ u ≠ b :=
  ⟨native _ inGroup,fun b outside =>
    ⟨fun h => outside (specific b h),fun eq => outside (eq ▸ inGroup)⟩⟩

theorem accessByStages (understands advance : Nat → Prop)
    (first : understands 0)
    (progress : ∀ i, understands i → advance i → understands (i+1))
    (n : Nat) (work : ∀ i, i < n → advance i) :
    understands n := by
  induction n with
  | zero => exact first
  | succ n ih =>
    exact progress n (ih (fun i h => work i (Nat.lt_trans h (Nat.lt_succ_self n))))
      (work n (Nat.lt_succ_self n))

theorem presentThroughPast (understands advance : Nat → Prop)
    (first : understands 0)
    (progress : ∀ i, understands i → advance i → understands (i+1))
    (n : Nat) (work : ∀ i, i < n → advance i)
    (past easier : Prop) (renew : understands n → past → easier) (reached : past) :
    understands n ∧ easier := by
  have h := accessByStages understands advance first progress n work
  exact ⟨h,renew h reached⟩

-- §55 and the supplementary text in Hua VI, p. 284
theorem anotherSenseLayer (enc : MutualReference c u w d z k) (a b : J) (m n : Nat)
    (i : I) (v : V) (seen : ((c.view w).line b).content n i v)
    (lacks : ∀ y, ¬ fieldContent (c.view u) i y) :
    objectAt c u a m = objectAt c w b n ∧ throughAnother c u i v ∧
    ¬ ∃ y, fieldContent (c.view u) i y ∧ y ≠ v := by
  obtain ⟨eq,h,_⟩ := missingLayer c u w d z k enc a b m n i v seen lacks
  exact ⟨eq,layerWithoutOpposition c u i v h lacks⟩

-- §§32–33. The position belongs to the act under description.
theorem firstAcquisition (pole : Nat → X) (fixed : ∀ k, pole (k+1) = pole k)
    (n : Nat) (i : I) (v : V)
    (posits : X → Prop) (explicates habit familiar : X → I → V → Prop)
    (creation : ∀ x, posits x → explicates x i v → habit x i v)
    (kept : ∀ x, habit x i v → familiar x i v)
    (act : posits (pole 0)) (part : explicates (pole n) i v) :
    habit (pole 0) i v ∧ familiar (pole 0) i v := by
  rw [samePole pole fixed n] at part
  have h := creation _ act part
  exact ⟨h,kept _ h⟩

theorem familiarAtAnotherView (n m : Nat) (i : I) (v : V)
    (posits : X → Prop) (explicates habit familiar : X → I → V → Prop)
    (creation : ∀ x, posits x → explicates x i v → habit x i v)
    (kept : ∀ x, habit x i v → familiar x i v)
    (act : posits (r.pole 0)) (part : explicates (r.pole n) i v) :
    familiar (r.pole m) i v := by
  rw [samePole r.pole r.fixed m]
  exact (firstAcquisition r.pole r.fixed n i v posits explicates habit familiar creation kept act part).2

theorem cancelledConviction {T : Type} (memory valid cancelled : T → Prop)
    (withdraw : ∀ t, cancelled t → ¬ valid t)
    (later : T) (remembers : memory later) (lost : cancelled later) :
    memory later ∧ ¬ valid later := ⟨remembers,withdraw _ lost⟩

theorem decisionWhileAsleep {T : Type} (abandoned holds asleep : T → Prop)
    (lasts : ∀ t, ¬ abandoned t → holds t)
    (t : T) (continues : ¬ abandoned t) (sleep : asleep t) :
    holds t ∧ asleep t := ⟨lasts _ continues,sleep⟩

theorem myCompletedAct {T : Type} (done fulfilled mine : T → Prop)
    (changeMode : ∀ t, done t → fulfilled t)
    (recognize : ∀ t, fulfilled t → mine t) (t : T) (achieved : done t) :
    fulfilled t ∧ mine t :=
  ⟨changeMode _ achieved,recognize _ (changeMode _ achieved)⟩

theorem personalStyle {T H S : Type} (state : T → H → Prop) (style : T → S)
    (a b : T) (stable : style a = style b)
    (variation : ∃ h, (¬ state a h ∧ state b h) ∨ (state a h ∧ ¬ state b h)) :
    style a = style b ∧ state a ≠ state b := by
  refine ⟨stable,fun e => ?_⟩
  obtain ⟨h,gained|lost⟩ := variation
  · exact gained.1 (e.symm ▸ gained.2)
  · exact lost.2 (e ▸ lost.1)

theorem changingMilieu {T H S : Type} (state : T → H → Prop) (style : T → S)
    (a b : T) (stable : style a = style b)
    (change : T → T → Prop)
    (correlate : ∀ i j, change i j → ∃ h, ¬ state i h ∧ state j h)
    (development : change a b) :
    style a = style b ∧ state a ≠ state b :=
  by
    obtain ⟨h,t⟩ := correlate _ _ development
    exact personalStyle state style a b stable ⟨h, Or.inl t⟩

-- §58. Restrict to a visitor who actually enters communication.
theorem visitingMember {G : Type} (g : G)
    (member immediate canDeepen : People → G → Prop)
    (native : ∀ a, member a g → canDeepen a g)
    (specific : ∀ a, immediate a g → member a g)
    (inGroup : member u g) (outside : ¬ member w g)
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u) :
    ∃ a, soc.addresses a w u ∧ c.given w u ∧ ¬ c.original w u ∧
      canDeepen u g ∧ ¬ immediate w g ∧ u ≠ w := by
  obtain ⟨⟨a,h⟩,_,v,t⟩ := intentionalAddress c w u soc requires contact
  obtain ⟨d,limit⟩ := historicalAccess u g member immediate canDeepen native specific inGroup
  exact ⟨a,h,v,t,d,limit w outside⟩

theorem enteringHistory {G : Type} (g : G)
    (member immediate : People → G → Prop)
    (specific : ∀ a, immediate a g → member a g)
    (inGroup : member u g) (outside : ¬ member w g)
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u)
    (understands advance : Nat → Prop)
    (initial : c.given w u → member u g → understands 0)
    (progress : ∀ i, understands i → advance i → understands (i+1))
    (n : Nat) (work : ∀ i, i < n → advance i)
    (past easier : Prop) (renew : understands n → past → easier) (reached : past) :
    ¬ immediate w g ∧ understands n ∧ easier := by
  have given := (intentionalAddress c w u soc requires contact).2.2.1
  have no : ¬ immediate w g := fun h => outside (specific w h)
  exact ⟨no,presentThroughPast understands advance (initial given inGroup)
    progress n work past easier renew reached⟩

theorem communicationAcrossMilieus {Environment World : Type}
    (milieu : People → Environment) (nature : People → World)
    (works : People → Prop) (formed : People → World → Environment → Prop)
    (common : ∀ a b, nature a = nature b)
    (activity : ∀ a, works a)
    (humanValue : ∀ a, works a → formed a (nature a) (milieu a))
    (different : milieu u ≠ milieu w)
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u) :
    c.given w u ∧ nature u = nature w ∧ milieu u ≠ milieu w ∧
    formed u (nature u) (milieu u) ∧ formed w (nature u) (milieu w) := by
  have h := intentionalAddress c w u soc requires contact
  exact ⟨h.2.2.1,severalCultures u w milieu nature works formed common activity humanValue different⟩

-- Hua VI, supplementary text, pp. 303–305
theorem regularTogether {A R : Type} (apperceptive : A → Prop)
    (implicit discoverable : A → R → Prop)
    (typical : ∀ a, apperceptive a → ∃ r, implicit a r)
    (unfold : ∀ a r, implicit a r → discoverable a r)
    (a : A) (experience : apperceptive a) :
    ∃ r, implicit a r ∧ discoverable a r := by
  obtain ⟨z',h⟩ := typical a experience
  exact ⟨z',h,unfold _ _ h⟩

theorem homeAndDistance {A R : Type} (apperceptive : A → Prop)
    (implicit discoverable : A → R → Prop)
    (typical : ∀ a, apperceptive a → ∃ r, implicit a r)
    (unfold : ∀ a r, implicit a r → discoverable a r)
    (home far : A) (here : apperceptive home) (there : apperceptive far) :
    (∃ r, implicit home r ∧ discoverable home r) ∧
    (∃ s, implicit far s ∧ discoverable far s) :=
  ⟨regularTogether apperceptive implicit discoverable typical unfold home here,
   regularTogether apperceptive implicit discoverable typical unfold far there⟩

-- Hua VI 297, 307, 470–471 and Fourth Meditation §§32–33
theorem styleThroughAcquisition (n : Nat) (i : I) (v : V)
    (posits : X → Prop) (explicates habit familiar : X → I → V → Prop)
    (creation : ∀ x, posits x → explicates x i v → habit x i v)
    (kept : ∀ x, habit x i v → familiar x i v)
    (act : posits (r.pole 0)) (part : explicates (r.pole n) i v)
    {T S : Type} (state : T → X → Prop) (style : T → S)
    (a b : T) (stable : style a = style b)
    (acquired : ∀ x, habit x i v → state b x) (first : ¬ state a (r.pole 0)) :
    familiar (r.pole 0) i v ∧ style a = style b ∧ state a ≠ state b := by
  obtain ⟨h,k'⟩ := firstAcquisition r.pole r.fixed n i v posits explicates habit familiar creation kept act part
  exact ⟨k',personalStyle state style a b stable ⟨_,Or.inl ⟨first,acquired _ h⟩⟩⟩

theorem changeOfValidity {T : Type} (memory valid cancelled held crossed : T → Prop)
    (withdraw : ∀ t, cancelled t → ¬ valid t)
    (remains : ∀ t, cancelled t → held t → crossed t)
    (later : T) (remembers : memory later) (lost : cancelled later) (kept : held later) :
    crossed later ∧ memory later ∧ ¬ valid later :=
  ⟨remains _ lost kept,cancelledConviction memory valid cancelled withdraw later remembers lost⟩

theorem resolutionToResume {T : Type} (abandoned holds asleep exercising : T → Prop)
    (lasts : ∀ t, ¬ abandoned t → holds t)
    (pause : ∀ t, asleep t → ¬ exercising t)
    (t : T) (continues : ¬ abandoned t) (sleep : asleep t) :
    holds t ∧ ¬ exercising t := by
  obtain ⟨v,sleeping⟩ := decisionWhileAsleep abandoned holds asleep lasts t continues sleep
  exact ⟨v,pause _ sleeping⟩

-- Ideas II §29, Hua IV 113–117. Returning to one judgement.
-- "now" and "once" concern its validity for this subject.
structure Conviction (Time : Type) where
  memory : Time → Prop
  valid : Time → Prop
  cancelled : Time → Prop
  holdingCancellation : Time → Prop
  crossed : Time → Prop
  once : Time → Prop
  takesPart : Time → Prop
  withdraw : ∀ t, cancelled t → ¬ valid t
  remains : ∀ t, cancelled t → holdingCancellation t → crossed t
  former : ∀ t, memory t → once t
  participates : ∀ t, memory t → (valid t ↔ takesPart t)

variable {Time : Type} (con : Conviction Time)

theorem returnToABelief (t : Time) (m : con.memory t) (present : con.valid t) :
    con.once t ∧ con.takesPart t :=
  ⟨con.former t m,(con.participates t m).mp present⟩

theorem memoryOfTheWithdrawn (t : Time) (m : con.memory t)
    (b : con.cancelled t) (h : con.holdingCancellation t) :
    con.crossed t ∧ con.once t ∧ ¬ con.valid t ∧ ¬ con.takesPart t := by
  obtain ⟨x,r,n⟩ := changeOfValidity con.memory con.valid con.cancelled
    con.holdingCancellation con.crossed con.withdraw con.remains t m b h
  exact ⟨x,con.former t r,n,fun yes => n ((con.participates t r).mpr yes)⟩

-- The enduring conviction, as habitus, may no longer be held.
theorem convictionInAHistory {Habit Style : Type}
    (state : Time → Habit → Prop) (style : Time → Style) (opinion : Habit)
    (a b : Time) (possessed : state a opinion) (earlier : con.memory a)
    (m : con.memory b) (lost : con.cancelled b) (kept : con.holdingCancellation b)
    (mine : ∀ t, state t opinion → con.valid t)
    (continuity : style a = style b) :
    con.takesPart a ∧ con.crossed b ∧ ¬ con.takesPart b ∧ style a = style b ∧ state a ≠ state b := by
  obtain ⟨x,_,v,n⟩ := memoryOfTheWithdrawn con b m lost kept
  have held := (returnToABelief con a earlier (mine a possessed)).2
  have left : ¬state b opinion := fun p => v (mine b p)
  exact ⟨held,x,n,personalStyle state style a b continuity ⟨opinion,Or.inr ⟨possessed,left⟩⟩⟩

-- Hua IV §29, 113–117. The object identified here is the
-- original act, as remembered. It is not the successive rememberings.
theorem actAcrossRecollections {Act : Type}
    (history : Act → Conviction Time)
    (recalled : Nat → Act) (same : ∀ k, recalled (k+1) = recalled k)
    (n : Nat) (b : Time) (memory : (history (recalled n)).memory b)
    (lost : (history (recalled 0)).cancelled b)
    (retained : (history (recalled 0)).holdingCancellation b) :
    recalled n = recalled 0 ∧ (history (recalled n)).once b ∧
      (history (recalled n)).crossed b ∧ ¬(history (recalled n)).valid b ∧
      ¬(history (recalled n)).takesPart b := by
  have fixed := samePole recalled same n
  rw [← fixed] at lost retained
  obtain ⟨cross,thenHeld,invalid,no⟩ :=
    memoryOfTheWithdrawn (history (recalled n)) b memory lost retained
  exact ⟨fixed,thenHeld,cross,invalid,no⟩

-- Hua IV 114. Equality of judgements in the logical sense
-- does not cancel an intervening break in one's conviction.
theorem winningItAnew {Act Acquisition Content : Type}
    (history : Act → Conviction Time) (recalled : Nat → Act)
    (same : ∀ k, recalled (k+1) = recalled k) (n : Nat) (b : Time)
    (memory : (history (recalled n)).memory b)
    (lost : (history (recalled 0)).cancelled b)
    (retained : (history (recalled 0)).holdingCancellation b)
    (conviction : Act → Acquisition) (meaning : Acquisition → Content)
    (again : Acquisition)
    (sameJudgment : meaning again = meaning (conviction (recalled 0)))
    (unbroken : again = conviction (recalled 0) → (history (recalled 0)).valid b) :
    meaning again = meaning (conviction (recalled n)) ∧
    again ≠ conviction (recalled n) ∧ (history (recalled n)).crossed b ∧
    ¬(history (recalled n)).takesPart b := by
  obtain ⟨fixed,_,cross,left,no⟩ :=
    actAcrossRecollections history recalled same n b memory lost retained
  rw [fixed] at cross left no ⊢
  exact ⟨sameJudgment,fun e => left (unbroken e),cross,no⟩

-- The motive of resuming an attitude (Hua VI 327–328) and the
-- resolve's uninterrupted validity (Fourth Meditation §32).
theorem intervalsOfWork (abandoned holds asleep exercising : Time → Prop)
    (lasts : ∀ t, ¬ abandoned t → holds t)
    (pause : ∀ t, asleep t → ¬ exercising t)
    (t : Time) (continues : ¬ abandoned t) (sleep : asleep t)
    (habitual resolve interest : Prop)
    (condition : habitual → resolve)
    (keeps : resolve → holds t → interest) (hab : habitual) :
    resolve ∧ interest ∧ ¬ exercising t := by
  obtain ⟨v,n⟩ := resolutionToResume abandoned holds asleep exercising lasts pause
    t continues sleep
  exact ⟨condition hab,keeps (condition hab) v,n⟩

theorem abidingInCompletion (done fulfilled mine abandoned valid : Time → Prop)
    (changeMode : ∀ t, done t → fulfilled t)
    (recognize : ∀ t, fulfilled t → mine t)
    (abides : ∀ t, fulfilled t → valid t)
    (kept : ∀ t, fulfilled t → ¬ abandoned t)
    (t : Time) (achieved : done t) :
    valid t ∧ ¬ abandoned t ∧ mine t := by
  obtain ⟨f,m⟩ := myCompletedAct done fulfilled mine changeMode recognize t achieved
  exact ⟨abides t f,kept t f,m⟩

-- §32. The times considered run from the resolve to the performance
-- of the action to which that very resolve was directed.
theorem decisionThroughCompletion (done fulfilled mine abandoned valid asleep exercising : Time → Prop)
    (changeMode : ∀ t, done t → fulfilled t)
    (recognize : ∀ t, fulfilled t → mine t)
    (abides : ∀ t, fulfilled t → valid t)
    (kept : ∀ t, fulfilled t → ¬ abandoned t)
    (lasts : ∀ t, ¬ abandoned t → valid t)
    (pause : ∀ t, asleep t → ¬ exercising t)
    (moment : Time) (achieved : done moment)
    (intervening : Time → Prop)
    (beforeEnd : ∀ i, intervening i → abandoned i → abandoned moment) :
    valid moment ∧ mine moment ∧ ∀ i, intervening i → asleep i → valid i ∧ ¬ exercising i := by
  obtain ⟨v,n,m⟩ := abidingInCompletion done fulfilled mine abandoned valid
    changeMode recognize abides kept moment achieved
  exact ⟨v,m,fun i b a => resolutionToResume abandoned valid asleep exercising
    lasts pause i (fun left => n (beforeEnd i b left)) a⟩

-- Ideas II §26, lectures on time, Beilage IX. The phase is
-- just past at awakening. The possibility of looking back is
-- attributed to the retention, not identified with it.
theorem onAwakening (abandoned valid asleep acting : Time → Prop)
    (lasts : ∀ t, ¬abandoned t → valid t)
    (pause : ∀ t, asleep t → ¬acting t)
    (p : Time) (continues : ¬abandoned p) (slept : asleep p)
    (available : Trace Time → Prop) (canLookBack : Time → Prop)
    (enables : ∀ r : Trace Time, available r → r.previous ≠ none → canLookBack r.origin)
    (k : Nat) (present : available ((Trace.impression p).modify (k+1))) :
    ∃ r : Trace Time, available r ∧ r.origin = p ∧ r.previous = some ((Trace.impression p).modify k) ∧
      canLookBack r.origin ∧ valid r.origin ∧ ¬acting r.origin := by
  let s := Trace.impression p
  let r := s.modify (k+1)
  have origin : r.origin = p := (modification s (k+1)).1
  have prior : r.previous = some (s.modify k) := (modification s k).2
  have view := enables r present (by rw [prior]; exact nofun)
  have atSleep := resolutionToResume abandoned valid asleep acting lasts pause p continues slept
  exact ⟨r,present,origin,prior,view,origin.symm ▸ atSleep⟩

-- Hua IV §§59–61. Motives of a free decision, acquired tendencies
-- and the apperception of one's characteristic way of acting.
structure Response (T : Type) where
  motivated : T → Prop
  resists : T → Prop
  inclination : T → Prop
  habit : T → Prop
  atWork : T → T → Prop
  again : T → T → Prop
  follows : T → Prop
  free : T → Prop
  founds : ∀ i, motivated i → resists i → inclination i
  habitual : ∀ i, inclination i → habit i
  habitualAction : ∀ i j, habit i → again i j → atWork i j
  reason : ∀ j, follows j → free j

variable (act : Response Time)

theorem habitOfResponding (i : Time) (value : act.motivated i) (resistance : act.resists i) :
    act.inclination i ∧ act.habit i := by
  have t := act.founds i value resistance
  exact ⟨t,act.habitual i t⟩

theorem renewedDecision (i j : Time) (value : act.motivated i) (resistance : act.resists i)
    (repeatAct : act.again i j) (rational : act.follows j) :
    act.atWork i j ∧ act.free j :=
  ⟨act.habitualAction i j (habitOfResponding act i value resistance).2 repeatAct,
    act.reason j rational⟩

-- Hua IV §59, p. 255 and Hua XLII, Beilage 34, p. 358.
theorem inclinationAfterActingAgain (i j : Time)
    (value : act.motivated i) (resistance : act.resists i)
    (first : act.follows i) (repeatAct : act.again i j) (rational : act.follows j)
    (abiding : Time → Prop) (stronger practice : Time → Time → Prop)
    (leaves : ∀ t, act.free t → abiding t)
    (reinforces : ∀ s t, abiding s → act.atWork s t → stronger s t ∧ practice s t) :
    (stronger i j ∧ practice i j) ∧ abiding j := by
  obtain ⟨followsHabit,freeAgain⟩ := renewedDecision act i j value resistance repeatAct rational
  exact ⟨reinforces i j (leaves i (act.reason i first)) followsHabit,leaves j freeAgain⟩

theorem memoriesInTheHabit (i : Time) (value : act.motivated i) (resistance : act.resists i)
    (oriented field : Time → Prop)
    (directedTo : ∀ t, act.habit t → oriented t)
    (similar : ∀ t, act.habit t → oriented t → field t) :
    oriented i ∧ field i := by
  have h := (habitOfResponding act i value resistance).2
  exact ⟨directedTo _ h,similar _ h (directedTo _ h)⟩

theorem apperceptionOfTheSubject (rule familiar tendency attention mayExpect
    interwoven subject : Prop)
    (known : rule → familiar) (background : familiar → tendency)
    (notice : tendency → attention → mayExpect)
    (unity : tendency → interwoven → subject)
    (r' : rule) (systematic : interwoven) :
    tendency ∧ (attention → mayExpect) ∧ subject := by
  have t := background (known r')
  exact ⟨t,notice t,unity t systematic⟩

theorem developmentOfStyle (person ground influences contributes : Prop)
    (depends : person → ground)
    (basis : person → influences)
    (share : influences → contributes)
    (p' : person) : ground ∧ contributes := by
  have h := depends p'
  exact ⟨h,share (basis p')⟩

-- Hua IV, Beilage XII II §6, pp. 349–350, §§58–61.
theorem dispositionsAndSelfApperception (a b : Time)
    (beginning disposed self : Time → Prop)
    (person ground influences contributes rule familiar tendency attention
      mayExpect interwoven : Prop)
    (start : ∀ t, beginning t → disposed t ∧ ¬ self t)
    (depends : person → ground) (basis : person → influences)
    (share : influences → contributes)
    (hasDispositions : ground → disposed b) (pattern : contributes → rule)
    (known : rule → familiar) (background : familiar → tendency)
    (notice : tendency → attention → mayExpect)
    (unity : tendency → interwoven → self b)
    (initial : beginning a) (later : person) (systematic : interwoven) :
    (disposed a ∧ ¬ self a) ∧ (disposed b ∧ (attention → mayExpect) ∧ self b) := by
  obtain ⟨g,s⟩ := developmentOfStyle person ground influences contributes depends basis share later
  have ap := apperceptionOfTheSubject rule familiar tendency attention mayExpect interwoven
    (self b) known background notice unity (pattern s) systematic
  exact ⟨start a initial,hasDispositions g,ap.2⟩

-- Hua IV §§57–58, pp. 248–253. The observed habit and the acquired
-- familiarity with oneself in this respect are different predicates.
theorem learningMyWayOfDeciding (a b i j : Time)
    (beginning disposed self : Time → Prop)
    (person ground influences contributes rule familiar tendency attention
      mayExpect interwoven : Prop)
    (start : ∀ t, beginning t → disposed t ∧ ¬ self t)
    (depends : person → ground) (basis : person → influences)
    (share : influences → contributes)
    (hasDispositions : ground → disposed b) (pattern : contributes → rule)
    (known : rule → familiar) (background : familiar → tendency)
    (notice : tendency → attention → mayExpect)
    (unity : tendency → interwoven → self b)
    (initial : beginning a) (later : person) (systematic : interwoven)
    (value : act.motivated i) (resistance : act.resists i)
    (first : act.follows i) (repeatAct : act.again i j) (rational : act.follows j)
    (abiding : Time → Prop) (stronger practice : Time → Time → Prop)
    (leaves : ∀ t, act.free t → abiding t)
    (reinforces : ∀ s t, abiding s → act.atWork s t → stronger s t ∧ practice s t)
    (pole : Nat → X) (same : ∀ k, pole (k+1) = pole k)
    (n : Nat) (d : I) (v : V) (review : Prop) (posits : X → Prop)
    (explicates : X → I → V → Prop) (habit acquainted : Time → X → I → V → Prop)
    (observes : review) (focused : self b → review → posits (pole 0))
    (discerns : practice i j → act.free j → review → explicates (pole n) d v)
    (creation : ∀ x, posits x → explicates x d v → habit b x d v)
    (kept : ∀ t x, habit t x d v → acquainted t x d v)
    (requiresSelf : ∀ t, acquainted t (pole 0) d v → self t) :
    disposed a ∧ ¬ habit a (pole 0) d v ∧ ¬ acquainted a (pole 0) d v ∧
      disposed b ∧ (attention → mayExpect) ∧ habit b (pole 0) d v ∧ acquainted b (pole 0) d v := by
  obtain ⟨⟨q,early⟩,qb,possible,now⟩ := dispositionsAndSelfApperception a b beginning disposed self
    person ground influences contributes rule familiar tendency attention mayExpect interwoven
    start depends basis share hasDispositions pattern known background notice unity initial later systematic
  have way := (inclinationAfterActingAgain act i j value resistance first repeatAct rational
    abiding stronger practice leaves reinforces).1.2
  have before : ¬ acquainted a (pole 0) d v := fun k => early (requiresSelf a k)
  exact ⟨q,fun h => before (kept a _ h),before,qb,possible,
    firstAcquisition pole same n d v posits explicates (habit b) (acquainted b) creation
      (kept b) (focused now observes) (discerns way (act.reason j rational) observes)⟩

-- Hua VI, supplementary texts pp. 369–372
theorem originalAchievement {T : Type}
    (done fulfilled mine recall renewed identical : T → Prop)
    (changeMode : ∀ t, done t → fulfilled t)
    (recognize : ∀ t, fulfilled t → mine t)
    (produce : ∀ t, recall t → renewed t)
    (coincide : ∀ t, recall t → renewed t → identical t)
    (t : T) (achieved : done t) (recalled : recall t) :
    mine t ∧ renewed t ∧ identical t := by
  have h := (myCompletedAct done fulfilled mine changeMode recognize t achieved).2
  exact ⟨h,produce _ recalled,coincide _ recalled (produce _ recalled)⟩

-- Hua VI 370 explicitly names retention before it turns to the
-- renewed act. The latter is given separately, never inferred from retention.
theorem productionRemembered (done fulfilled mine recall renewed identical : Time → Prop)
    (changeMode : ∀ t, done t → fulfilled t)
    (recognize : ∀ t, fulfilled t → mine t)
    (produce : ∀ t, recall t → renewed t)
    (coincide : ∀ t, recall t → renewed t → identical t)
    (p : Time) (achieved : done p) (recalled : recall p) (k : Nat) :
    let r := (Trace.impression p).modify (k+1)
    r.origin = p ∧ mine r.origin ∧ renewed r.origin ∧ identical r.origin := by
  let r := (Trace.impression p).modify (k+1)
  have eq : r.origin = p := (modification (Trace.impression p) (k+1)).1
  refine ⟨eq,?_⟩
  change mine r.origin ∧ renewed r.origin ∧ identical r.origin
  rw [eq]
  exact originalAchievement done fulfilled mine recall renewed identical
    changeMode recognize produce coincide p achieved recalled

theorem sharedAchievement (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u)
    (speech full coact same : Prop)
    (possibility : c.given w u → speech → full → coact)
    (identity : full → coact → same) (language : speech) (grasp : full) :
    ¬ c.original w u ∧ coact ∧ same := by
  obtain ⟨_,_,given,no⟩ := intentionalAddress c w u soc requires contact
  have h := possibility given language grasp
  exact ⟨no,h,identity grasp h⟩

theorem writtenTransmission {T : Type} (script understands passive active evidence : T → Prop)
    (legible : ∀ x, script x → understands x)
    (unrevived : ∀ x, passive x → ¬ active x)
    (needs : ∀ x, evidence x → active x)
    (x : T) (reading : script x) (receptive : passive x) :
    understands x ∧ ¬ evidence x := by
  have no := fun h => unrevived x receptive (needs x h)
  exact ⟨legible x reading,no⟩

-- Hua VI 370–371. The object is indexed by the production in which
-- it is identified. No equality between the subjects or their acts.
structure Repetition (P O : Type) where
  maker : Nat → P
  product : Nat → O
  understood : Nat → Prop
  fullGrasp : Nat → Prop
  enacted : Nat → Prop

variable {Obj : Type} (seqn : Repetition People Obj)

theorem nextProduction
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (i : Nat) (communication : soc.communicates (seqn.maker (i+1)) (seqn.maker i))
    (possibility : c.given (seqn.maker (i+1)) (seqn.maker i) →
      seqn.understood i → seqn.fullGrasp i → seqn.enacted i)
    (identity : seqn.fullGrasp i → seqn.enacted i → seqn.product (i+1) = seqn.product i)
    (language : seqn.understood i) (grasp : seqn.fullGrasp i) :
    seqn.enacted i ∧ seqn.product (i+1) = seqn.product i :=
  (sharedAchievement c (seqn.maker i) (seqn.maker (i+1)) soc requires communication
    _ _ _ _ possibility identity language grasp).2

theorem oneThroughMany
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (n : Nat)
    (communication : ∀ i, i < n → soc.communicates (seqn.maker (i+1)) (seqn.maker i))
    (possibility : ∀ i, i < n → c.given (seqn.maker (i+1)) (seqn.maker i) →
      seqn.understood i → seqn.fullGrasp i → seqn.enacted i)
    (identity : ∀ i, i < n → seqn.fullGrasp i → seqn.enacted i →
      seqn.product (i+1) = seqn.product i)
    (language : ∀ i, i < n → seqn.understood i) (grasp : ∀ i, i < n → seqn.fullGrasp i) :
    (∀ i, i < n → seqn.enacted i) ∧ ∀ j, j ≤ n → seqn.product j = seqn.product 0 := by
  have step := fun i h => nextProduction c soc seqn requires i (communication i h)
    (possibility i h) (identity i h) (language i h) (grasp i h)
  refine ⟨fun i h => (step i h).1,?_⟩
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro le
    exact (step j le).2.trans (ih (Nat.le_of_succ_le le))

-- Hua VI 371–372, 374–375. A reading and a subsequent clarification
-- of the same statement. The two predicates of evidence differ.
structure Reading (T : Type) where
  script : T → Prop
  understands : T → Prop
  receptiveOnly : T → Prop
  revives : T → Prop
  original : T → Prop
  awakens : ∀ t, script t → understands t
  passive : ∀ t, receptiveOnly t → ¬ revives t
  activity : ∀ t, original t → revives t

variable (read : Reading Time)
-- Hua VI p. 371. What is identified intersubjectively here is the
-- physical inscription. Familiarity with its sense is reader-specific.
theorem inscriptionInCommon (h : c.empathy u w) (agree : c.agreement u w)
    (j k : J) (n m : Nat) (reader : People → Y → Reading Time) (i : Time)
    (legible : (reader u (objectAt c w k m)).script i)
    (passive : (reader u (objectAt c u j n)).receptiveOnly i) :
    objectAt c u j n = objectAt c w k m ∧
      (reader u (objectAt c u j n)).understands i ∧
      ¬ (reader u (objectAt c u j n)).original i := by
  have same := (acrossPerspectives c u w h agree j k n m).2.2
  rw [← same] at legible
  let r := reader u (objectAt c u j n)
  exact ⟨same,writtenTransmission _ _ _ _ _ r.awakens r.passive r.activity i legible passive⟩


theorem receptionOfASentence (takesAsValid opinion : Time → Prop)
    (appropriation : ∀ i, read.understands i → takesAsValid i → opinion i)
    (i : Time) (legible : read.script i) (initial : read.receptiveOnly i)
    (assent : takesAsValid i) : opinion i ∧ ¬ read.original i := by
  obtain ⟨u',n⟩ := writtenTransmission _ _ _ _ _ read.awakens read.passive read.activity
    i legible initial
  exact ⟨appropriation i u' assent,n⟩

theorem clarification (takesAsValid opinion : Time → Prop)
    (appropriation : ∀ i, read.understands i → takesAsValid i → opinion i)
    (i : Time) (legible : read.script i) (initial : read.receptiveOnly i)
    (assent : takesAsValid i)
    (j : Time) (articulated enacts clarified transmissible : Time → Prop)
    (work : opinion i → articulated j → enacts j)
    (logical : enacts j → clarified j) (expressible : clarified j → transmissible j)
    (pieces : articulated j) :
    ¬read.original i ∧ enacts j ∧ clarified j ∧ transmissible j := by
  obtain ⟨o,n⟩ := receptionOfASentence read takesAsValid opinion appropriation i legible initial assent
  have e' := work o pieces
  have l := logical e'
  exact ⟨n,e',l,expressible l⟩

-- §372. This is the case explicitly described, with a failed intention
-- of unifying the members. No choice of a pair of contradictory values.
theorem failureToUnify {Part : Type} (member renewed : Part → Prop)
    (attempt fails validity : Prop) (revival : attempt → ∀ x, member x → renewed x)
    (nullity : fails → ¬ validity) (tried : attempt) (failure : fails) :
    (∀ x, member x → renewed x) ∧ ¬ validity :=
  ⟨revival tried,nullity failure⟩

-- Hua VI 373–375. A finite part of a deductive construction,
-- ordered so that the premises of a step have smaller indices.
structure Foundations where
  initial : Nat → Prop
  evidentInference : Nat → Prop
  basedOn : Nat → Nat → Prop
  recoverable : Nat → Prop
  inherits : ∀ i, evidentInference i → (∀ j, basedOn i j → recoverable j) → recoverable i

variable (building : Foundations)
theorem recoverConsequence (i : Nat)
    (earlier : ∀ j, building.basedOn i j → j < i)
    (previous : ∀ j, j < i → building.recoverable j)
    (inference : building.evidentInference i) :
    building.recoverable i :=
  building.inherits i inference (fun j h => previous j (earlier j h))

theorem recoverConstruction (n : Nat)
    (ordered : ∀ i, i ≤ n → ∀ j, building.basedOn i j → j < i)
    (parts : ∀ i, i ≤ n → building.initial i ∨ building.evidentInference i)
    (first : ∀ i, i ≤ n → building.initial i → building.recoverable i) :
    ∀ i, i ≤ n → building.recoverable i := by
  intro i
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    intro limit
    rcases parts i limit with start | next
    · exact first i limit start
    · exact recoverConsequence building i (ordered i limit)
        (fun j smaller => ih j smaller (Nat.le_trans (Nat.le_of_lt smaller) limit)) next

-- Hua VI 375–376. The historical condition is stated as necessary.
theorem traditionOfMethod (preserves recorded communicated ability : Prop)
    (required : preserves → recorded ∧ communicated)
    (meaning : communicated → ability) :
    (preserves → recorded ∧ ability) ∧ (¬ability → ¬preserves) := by
  have h := fun k => meaning (required k).2
  exact ⟨fun k => ⟨(required k).1,h k⟩,fun n k => n (h k)⟩

-- A sedimented sentence may be read while the capacity for reactivation
-- is handed on. The latter is applied only to the initial propositions here.
theorem recoverableInWriting (preserves recorded communicated : Prop)
    (required : preserves → recorded ∧ communicated)
    (n : Nat) (texts : Nat → Reading Time)
    (method : communicated → ∀ i, i ≤ n → building.initial i → building.recoverable i)
    (ordered : ∀ i, i ≤ n → ∀ j, building.basedOn i j → j < i)
    (parts : ∀ i, i ≤ n → building.initial i ∨ building.evidentInference i)
    (i : Time) (legible : (texts n).script i) (receptive : (texts n).receptiveOnly i) :
    (texts n).understands i ∧ ¬(texts n).original i ∧
      (preserves → recorded ∧ building.recoverable n) := by
  obtain ⟨u',e⟩ := writtenTransmission _ _ _ _ _
    (texts n).awakens (texts n).passive (texts n).activity i legible receptive
  refine ⟨u',e,fun h => ?_⟩
  obtain ⟨d,f⟩ := (traditionOfMethod preserves recorded communicated _ required method).1 h
  exact ⟨d,recoverConstruction building n ordered parts f n (Nat.le_refl n)⟩

-- Hua VI 262–263, 322 and the Fifth Meditation §58
theorem constitutedInActs {G A : Type} (g : G)
    (higher community spiritual : G → Prop)
    (special : ∀ h, higher h → community h)
    (objectivity : ∀ h, community h → spiritual h) (given : higher g)
    (constitutes : A → G → Prop) (intersubjective : A → Prop)
    (formed : ∀ h, higher h → ∃ a, constitutes a h ∧ intersubjective a) :
    community g ∧ spiritual g ∧ ∃ a, constitutes a g ∧ intersubjective a := by
  obtain ⟨m,s⟩ := higherPerson g higher community spiritual special objectivity given
  exact ⟨m,s,formed g given⟩

theorem culturalFormation {G : Type} (g : G)
    (higher community spiritual : G → Prop)
    (special : ∀ h, higher h → community h)
    (objectivity : ∀ h, community h → spiritual h) (given : higher g)
    (constitutes : Acts → G → Prop) (intersubjective : Acts → Prop)
    (formed : ∀ h, higher h → ∃ a, constitutes a h ∧ intersubjective a)
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j) :
    spiritual g ∧ ∃ a, constitutes a g ∧ intersubjective a ∧
      ∀ i j, soc.addresses a i j → c.body i j ∧ c.given i j ∧ ¬ c.original i j := by
  obtain ⟨_,s,a,f,t⟩ := constitutedInActs g higher community spiritual special
    objectivity given constitutes intersubjective formed
  exact ⟨s,a,f,t,fun i j h => experienceOfAnother c i j (requires _ _ _ h)⟩

theorem communityOfInquiry (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u)
    (speech full coact same sharedAim community horizon : Prop)
    (possibility : c.given w u → speech → full → coact)
    (identity : full → coact → same) (language : speech) (grasp : full)
    (life : coact → same → sharedAim → community)
    (future : community → horizon) (aim : sharedAim) :
    same ∧ community ∧ horizon := by
  obtain ⟨_,h,k'⟩ := sharedAchievement c u w soc requires contact speech full coact same
    possibility identity language grasp
  have founded := life h k' aim
  exact ⟨k',founded,future founded⟩

-- Hua VI 488, 502–503
theorem generationalInheritance {P : Type}
    (person context historical heritage : P → Prop)
    (generations : ∀ x, person x → context x)
    (history : ∀ x, context x → historical x)
    (formation : ∀ x, historical x → heritage x) :
    ∀ x, person x → context x ∧ heritage x :=
  fun x h => ⟨generations x h,formation x (history x (generations x h))⟩

theorem formingTheMilieu {T H S : Type} (state : T → H → Prop) (style : T → S)
    (a b : T) (stable : style a = style b)
    (change work : T → T → Prop)
    (correlate : ∀ i j, change i j → ∃ h, ¬ state i h ∧ state j h)
    (reshapes : ∀ i j, work i j → change i j) (practice : work a b) :
    change a b ∧ style a = style b ∧ state a ≠ state b :=
  ⟨reshapes _ _ practice,changingMilieu state style a b stable change correlate (reshapes _ _ practice)⟩

theorem transmittedPractices {G : Type} (g : G)
    (member immediate canDeepen : People → G → Prop)
    (native : ∀ a, member a g → canDeepen a g)
    (specific : ∀ a, immediate a g → member a g)
    (inGroup : member u g) (outside : ¬ member w g)
    (culture products manners : G → Prop)
    (world : ∀ i, member i g → culture g)
    (passedOn : ∀ q, culture q → products q ∧ manners q) :
    canDeepen u g ∧ ¬ immediate w g ∧ products g ∧ manners g := by
  obtain ⟨d',limit⟩ := historicalAccess u g member immediate canDeepen native specific inGroup
  exact ⟨d',(limit w outside).1,passedOn _ (world _ inGroup)⟩

-- Ideas II §51. Communication includes a reply understood as such.
-- Merely having one act in each direction would leave that open.
structure Exchange (A P : Type) where
  understands : P → A → Prop
  answers : A → A → Prop
  understanding : P → P → Prop
  united : P → P → Prop
  common : P → P → Prop
  spiritual : P → P → Prop

variable (ex : Exchange Acts People)
theorem answerToAddress
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (a b : Acts) (said : soc.addresses a u w) (reply : soc.addresses b w u)
    (received : ex.understands w a) (heard : ex.understands u b) (answer : ex.answers b a)
    (exchange : ∀ a b, soc.addresses a u w → soc.addresses b w u →
      ex.understands w a → ex.understands u b → ex.answers b a → ex.understanding u w) :
    ex.understanding u w ∧ (c.given u w ∧ c.given w u) ∧
      (¬ c.original u w ∧ ¬ c.original w u) :=
  ⟨exchange a b said reply received heard answer,
    (otherForEach c u w (requires a u w said) (requires b w u reply)).2⟩

theorem communicativeWorld
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (a b : Acts) (said : soc.addresses a u w) (reply : soc.addresses b w u)
    (received : ex.understands w a) (heard : ex.understands u b) (answer : ex.answers b a)
    (exchange : ∀ a b, soc.addresses a u w → soc.addresses b w u →
      ex.understands w a → ex.understands u b → ex.answers b a → ex.understanding u w)
    (higher : ex.understanding u w → c.given u w → c.given w u → ex.united u w)
    (objects : ex.united u w → ex.common u w)
    (sense : ex.common u w → ex.spiritual u w) :
    ex.united u w ∧ ex.common u w ∧ ex.spiritual u w := by
  obtain ⟨m,⟨i,j⟩,_⟩ := answerToAddress c u w soc ex requires a b said reply
    received heard answer exchange
  have joined := higher m i j
  have world := objects joined
  exact ⟨joined,world,sense world⟩

-- §51, Hua IV 195–196. The community can become its own object.
theorem circleOfFriends {Group : Type} (g : Group)
    (group canReflect inMilieu inOutside : Group → Prop)
    (belongs : ∀ h, group h → canReflect h → inMilieu h)
    (outside : ∀ h, group h → ¬ inOutside h)
    (formed : group g) (self : canReflect g) :
    inMilieu g ∧ ¬ inOutside g :=
  ⟨belongs g formed self,outside g formed⟩

theorem communityInItsOwnWorld {G : Type} (g : G)
    (higher community spiritual : G → Prop)
    (special : ∀ h, higher h → community h)
    (objectivity : ∀ h, community h → spiritual h) (given : higher g)
    (constitutes : Acts → G → Prop) (intersubjective : Acts → Prop)
    (formed : ∀ h, higher h → ∃ a, constitutes a h ∧ intersubjective a)
    (association canReflect inMilieu inOutside : G → Prop)
    (communication : ∀ h a, higher h → community h → constitutes a h → intersubjective a → association h)
    (belongs : ∀ h, association h → canReflect h → inMilieu h)
    (outside : ∀ h, association h → ¬ inOutside h) (self : canReflect g) :
    spiritual g ∧ inMilieu g ∧ ¬ inOutside g := by
  obtain ⟨v,k,a,ca,i⟩ := constitutedInActs g higher community spiritual special
    objectivity given constitutes intersubjective formed
  exact ⟨k,circleOfFriends g association canReflect inMilieu inOutside
    belongs outside (communication g a given v ca i) self⟩

-- §51, supplement on a municipality. "through practice" refers here to
-- a citizen explicitly attending to how the regulations work.
theorem municipalPractice (citizen statutes use function lucid full : Prop)
    (grasp : statutes → use → function → lucid)
    (living : citizen → lucid → full)
    (active : citizen) (familiar : statutes)
    (applied : use ∧ function) :
    lucid ∧ full := by
  have v := grasp familiar applied.1 applied.2
  exact ⟨v,living active v⟩

theorem familyInHistory {G : Type} (g : G)
    (family social empathy communityForm history : G → Prop)
    (among : ∀ i, family i → social i)
    (through : ∀ i, social i → empathy i)
    (special : ∀ i, family i → empathy i → communityForm i)
    (temporal : ∀ i, communityForm i → history i)
    (f : family g) : empathy g ∧ communityForm g ∧ history g := by
  have e := through g (among g f)
  have v := special g f e
  exact ⟨e,v,temporal g v⟩

theorem socialWorldOverTime {G : Type} (g : G)
    (family social empathy communityForm history : G → Prop)
    (among : ∀ i, family i → social i) (through : ∀ i, social i → empathy i)
    (special : ∀ i, family i → empathy i → communityForm i)
    (temporal : ∀ i, communityForm i → history i) (f : family g)
    (together environment shapes : G → Prop)
    (commonWork : together g)
    (concrete : ∀ i, history i → together i → environment i)
    (active : ∀ i, together i → environment i → shapes i) :
    empathy g ∧ environment g ∧ shapes g := by
  obtain ⟨e,_,past⟩ := familyInHistory g family social empathy communityForm history
    among through special temporal f
  have env := concrete g past commonWork
  exact ⟨e,env,active g commonWork env⟩

-- Hua VI 303, 482 n.2
theorem animalHorizon {W : Type} (unusual normal animal : W → Prop) (varies : W → W → Prop)
    (reference : ∀ x, unusual x → ∃ y, normal y ∧ varies x y)
    (asVariant : ∀ x, animal x → unusual x)
    (felt horizon : W → Prop) (species : ∀ x, animal x → felt x → horizon x)
    (x : W) (experienced : animal x) (empathy : felt x) :
    (∃ y, normal y ∧ varies x y) ∧ horizon x :=
  ⟨(normalBasis unusual normal animal varies reference asVariant x experienced).2,
    species x experienced empathy⟩

theorem apperceptionAcrossDistance {A R : Type} (apperceptive : A → Prop)
    (implicit discoverable : A → R → Prop)
    (typical : ∀ a, apperceptive a → ∃ r, implicit a r)
    (unfold : ∀ a r, implicit a r → discoverable a r)
    (home far : A) (here : apperceptive home) (there : apperceptive far)
    (inquiry : A → Prop) (opens : ∀ a r, discoverable a r → inquiry a) :
    inquiry home ∧ inquiry far := by
  obtain ⟨⟨p,_,h⟩,q,_,k'⟩ := homeAndDistance apperceptive implicit discoverable typical unfold
    home far here there
  exact ⟨opens _ p h,opens _ q k'⟩

-- Hua XIV no. 9 §§2–4. The request is an action directed to another.
theorem inARequest (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (a : Acts) (addresses : soc.addresses a u w)
    (wish noticed contact aimed : Prop)
    (communicates : soc.addresses a u w → wish → noticed → contact → aimed)
    (asks : wish) (hears : noticed) (met : contact) :
    c.given u w ∧ ¬c.original u w ∧ aimed := by
  obtain ⟨_,g,n⟩ := experienceOfAnother c u w (requires a u w addresses)
  exact ⟨g,n,communicates addresses asks hears met⟩

theorem decisionTogether {End : Type} (common : End) (part : People → End)
    (wills : People → End → Prop) (together : Prop)
    (joint : together → wills u common ∧ wills w common)
    (shares : together → ∀ q, q = u ∨ q = w → wills q (part u) ∧ wills q (part w))
    (agree : together) :
    ∀ q, q = u ∨ q = w → wills q common ∧ wills q (part u) ∧ wills q (part w) := by
  intro q h
  refine ⟨?_,shares agree q h⟩
  rcases h with rfl|rfl
  · exact (joint agree).1
  · exact (joint agree).2

theorem practicalSelf {End : Type} (common : End) (part : People → End)
    (wills : People → End → Prop) (together : Prop)
    (joint : together → wills u common ∧ wills w common)
    (shares : together → ∀ q, q = u ∨ q = w → wills q (part u) ∧ wills q (part w))
    (agree : together)
    (inPlan : People → Prop)
    (practical : ∀ q, wills q (part q) → inPlan q) :
    ∀ q, q = u ∨ q = w → wills q common ∧ inPlan q := by
  intro q h
  obtain ⟨e',a,b⟩ := decisionTogether u w common part wills together joint shares agree q h
  refine ⟨e',practical q ?_⟩
  rcases h with rfl|rfl
  · exact a
  · exact b

-- No. 9 §5 specifies the ideal of a community of love.
theorem idealParticipation {Project : Type}
    (strives participates : People → Project → Prop) (ideal : Prop)
    (allOfTheOther : ∀ a b, ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) →
      ideal → ∀ y, strives a y → participates b y) (h : ideal) :
    (∀ y, strives u y → participates w y) ∧ (∀ y, strives w y → participates u y) :=
  ⟨allOfTheOther u w (.inl ⟨rfl,rfl⟩) h,allOfTheOther w u (.inr ⟨rfl,rfl⟩) h⟩

theorem strivingForCommunity (christian care effort opens seekingResponse : Prop)
    (begins : christian → care) (motive : christian → care → effort)
    (approach : effort → opens ∧ seekingResponse) (h : christian) :
    care ∧ effort ∧ opens ∧ seekingResponse := by
  have c' := begins h
  have t := motive h c'
  exact ⟨c',t,approach t⟩

-- App. 24, 189–190. The possible "here" was available in §53.
theorem situationOfJudgment (judgeThere confirmable : L → Prop)
    (basis : p.possibleHere p.there → judgeThere p.there → confirmable p.there)
    (indication : judgeThere p.there) :
    p.there ≠ p.here ∧ confirmable p.there := by
  obtain ⟨m,n⟩ := changeOfPlace p
  exact ⟨n,basis m indication⟩

theorem corroboratingJudgment (e : MutualReference c u w d z k)
    (a b : J) (m n : Nat) (i : I) (v y : V)
    (seen : ((c.view w).line b).content n i v)
    (missing : ¬ shows (c.view u) a m i v)
    (judgeThere confirmable : L → Prop)
    (basis : p.possibleHere p.there → judgeThere p.there → confirmable p.there)
    (indication : judgeThere p.there)
    (own : fieldContent (c.view u) i y)
    (left : incorporates r (fieldContent (c.view u)))
    (right : incorporates r (throughAnother c u)) :
    confirmable p.there ∧ throughAnother c u i v ∧ ¬ shows (c.view u) a m i v ∧ y = v :=
  ⟨(situationOfJudgment p judgeThere confirmable basis indication).2,
    determinateThroughAnother r c u w d z k e a b m n i v y seen missing own left right⟩

-- App. 24, 190–191. Two distinct personal acquisitions can have one ideal content.
theorem distinctAcquisitions
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u)
    (speech fullGrasp coact : Prop)
    (possibility : c.given w u → speech → fullGrasp → coact)
    (product : People → Obj)
    (identity : fullGrasp → coact → product w = product u)
    (language : speech) (grasp : fullGrasp)
    (acquired : People → Acts) (subject : Acts → People)
    (personal : ∀ x, subject (acquired x) = x) (distinct : w ≠ u) :
    product w = product u ∧ acquired w ≠ acquired u := by
  obtain ⟨_,_,same⟩ := sharedAchievement c u w soc requires contact speech fullGrasp coact _
    possibility identity language grasp
  exact ⟨same, fun h => distinct ((personal w).symm.trans ((congrArg subject h).trans (personal u)))⟩

-- Hua XIV 178–182. Keep the continuing arrangements, the personal
-- unity and the fulfilment of any given task separate.
structure FamilyLife (G P End : Type) where
  family : G → Prop
  meals : G → Prop
  regular : G → Prop
  sharedAction : G → Prop
  arrangement : G → Prop
  intertwined : G → Prop
  naturalUnion : G → Prop
  higher : G → Prop
  social : G → Prop
  spiritual : G → Prop
  gathering : ∀ g, meals g → regular g → sharedAction g
  institution : ∀ g, family g → sharedAction g → regular g → arrangement g
  bond : ∀ g, family g → intertwined g → naturalUnion g
  personal : ∀ g, naturalUnion g → higher g
  community : ∀ g, higher g → social g
  objectivity : ∀ g, social g → spiritual g
  member : P → G → Prop
  purpose : G → End
  task : P → G → End
  seeks : P → End → Prop
  function : P → G → Prop
  duty : P → G → Prop
  serves : End → End → Prop
  own : ∀ g, naturalUnion g → ∀ x, member x g → seeks x (purpose g) ∧ function x g
  order : ∀ x g, function x g → serves (task x g) (purpose g)
  required : ∀ x g, function x g → duty x g

variable {House Aim : Type} (life : FamilyLife House People Aim) (f : House)

theorem recurringMeal (kin : life.family f) (meal : life.meals f) (regular : life.regular f) :
    life.sharedAction f ∧ life.arrangement f := by
  have together := life.gathering f meal regular
  exact ⟨together,life.institution f kin together regular⟩

theorem personalUnion (kin : life.family f) (relation : life.intertwined f) :
    life.naturalUnion f ∧ life.higher f ∧ life.social f ∧ life.spiritual f := by
  have g := life.bond f kin relation
  have h := life.personal f g
  exact ⟨g,h,higherPerson f _ _ _ life.community life.objectivity h⟩

theorem taskWithinTheWhole (union : life.naturalUnion f) :
    ∀ x, life.member x f → life.seeks x (life.purpose f) ∧
      life.serves (life.task x f) (life.purpose f) ∧ life.duty x f := by
  intro x m
  obtain ⟨e',r'⟩ := life.own f union x m
  exact ⟨e',life.order x f r',life.required x f r'⟩

theorem responsibilityOfMembers (kin : life.family f) (relation : life.intertwined f) :
    life.higher f ∧ ∀ x, life.member x f → life.seeks x (life.purpose f) ∧
      life.serves (life.task x f) (life.purpose f) ∧ life.duty x f := by
  obtain ⟨g,h,_⟩ := personalUnion life f kin relation
  exact ⟨h,taskWithinTheWhole life f g⟩

theorem addressedDemand (omission blame injunction accepted ought : Prop)
    (reaction : omission → blame) (personal : blame → injunction)
    (undertake : injunction → accepted → ought)
    (overlooked : omission) : blame ∧ injunction ∧ (accepted → ought) := by
  have b := reaction overlooked
  have i := personal b
  exact ⟨b,i,undertake i⟩

theorem habitualObligation {Case : Type}
    (lasting general : People → Prop) (within particular : People → Case → Prop)
    (habitual : ∀ x, life.duty x f → lasting x)
    (content : ∀ x, lasting x → general x)
    (specified : ∀ x j, general x → within x j → particular x j)
    (kin : life.family f) (relation : life.intertwined f) :
    life.higher f ∧ ∀ x, life.member x f →
      life.serves (life.task x f) (life.purpose f) ∧ lasting x ∧
      ∀ j, within x j → particular x j := by
  obtain ⟨h,all⟩ := responsibilityOfMembers life f kin relation
  refine ⟨h,?_⟩
  intro x m
  obtain ⟨_,s',d'⟩ := all x m
  have v := habitual x d'
  exact ⟨s',v,fun j => specified x j (content x v)⟩

-- Hua XIV 179, 180–181, 183; Hua VI 262–263, 327 and 502.
theorem familyTasksInHistory {Case : Type}
    (lasting general : People → Prop) (within particular : People → Case → Prop)
    (habitual : ∀ x, life.duty x f → lasting x)
    (content : ∀ x, lasting x → general x)
    (specified : ∀ x j, general x → within x j → particular x j)
    (kin : life.family f) (relation : life.intertwined f)
    (one : life.member u f) (occasion : People → Case)
    (applies : ∀ x, life.member x f → within x (occasion x))
    (achieves helps : People → Aim → Prop)
    (performs : People → Case → Prop)
    (carriedOut : ∀ x, life.member x f → performs x (occasion x))
    (performance : ∀ x, life.member x f → particular x (occasion x) →
      performs x (occasion x) → achieves x (life.task x f))
    (contribution : ∀ x, life.member x f → achieves x (life.task x f) →
      life.serves (life.task x f) (life.purpose f) → helps x (life.purpose f))
    (empathy form history together environment shapes : House → Prop)
    (cooperate : ∀ g, life.intertwined g → (∃ x, life.member x g) →
      (∀ x, life.member x g → helps x (life.purpose g)) → together g)
    (through : ∀ g, life.social g → empathy g)
    (special : ∀ g, life.family g → empathy g → form g)
    (temporal : ∀ g, form g → history g)
    (concrete : ∀ g, history g → together g → environment g)
    (active : ∀ g, together g → environment g → shapes g)
    (generative : House → Prop) (immediate deeper : People → House → Prop)
    (native : ∀ x, generative f → environment f → life.member x f → deeper x f)
    (specific : ∀ x, generative f → immediate x f → life.member x f) :
    (∀ x, life.member x f → helps x (life.purpose f)) ∧ together f ∧ environment f ∧ shapes f ∧
    (generative f → ∀ x, life.member x f → deeper x f ∧
      ∀ w, ¬life.member w f → ¬ immediate w f ∧ x ≠ w) := by
  obtain ⟨higher,roles⟩ := habitualObligation life f lasting general within particular
    habitual content specified kin relation
  have each : ∀ x, life.member x f → helps x (life.purpose f) := by
    intro x m
    obtain ⟨serves,_,caseAt⟩ := roles x m
    exact contribution x m (performance x m (caseAt _ (applies x m)) (carriedOut x m)) serves
  have work := cooperate f relation ⟨u,one⟩ each
  have result := socialWorldOverTime f (fun g => life.family g ∧ life.higher g)
    life.social empathy form history (fun g h => life.community g h.2) through
    (fun g h => special g h.1) temporal ⟨kin,higher⟩ together environment shapes work concrete active
  refine ⟨each,work,result.2.1,result.2.2,?_⟩
  intro fam x member
  exact historicalAccess x f life.member immediate deeper
    (fun y => native y fam result.2.1) (fun y => specific y fam) member

-- Hua XLII no. 37 §5, XIV app. 24.
theorem workOfHelping (helps endOfOther contributes shared : Prop)
    (will : helps → endOfOther ∧ contributes)
    (enacted : endOfOther → contributes → shared) (a : helps) :
    endOfOther ∧ contributes ∧ shared := by
  obtain ⟨w',b⟩ := will a
  exact ⟨w',b,enacted w' b⟩

theorem inTheFamilyOfLove (harmonious concern ownsMatter effort helps endOfOther contributes shared : Prop)
    (love : harmonious → concern) (own : concern → ownsMatter)
    (engage : ownsMatter → effort → helps)
    (will : helps → endOfOther ∧ contributes)
    (enacted : endOfOther → contributes → shared)
    (together : harmonious) :
    ownsMatter ∧ (effort → endOfOther ∧ contributes ∧ shared) := by
  have h := own (love together)
  exact ⟨h,fun t => workOfHelping helps endOfOther contributes shared will enacted (engage h t)⟩

-- Hua XLII no. 24 §1. There can be a different centre for each family.
theorem ourFamilyInTheVillage {Village : Type} (v : Village)
    (part : House → Village → Prop) (centre : House → House → Village → Prop)
    (oriented : ∀ g, part g v → centre g g v)
    (speaks aware : People → House → Prop)
    (conscious : ∀ x g, life.member x g → speaks x g → aware x g) :
    ∀ g, part g v → centre g g v ∧ ∀ x, life.member x g → speaks x g → aware x g :=
  fun g h => ⟨oriented g h,fun x m => conscious x g m⟩

theorem familyAsItsOwnObject {Village : Type} (v : Village)
    (part : House → Village → Prop) (centre : House → House → Village → Prop)
    (oriented : ∀ g, part g v → centre g g v) (here : part f v)
    (kin : life.family f) (relation : life.intertwined f)
    (speaks aware : People → House → Prop)
    (conscious : ∀ x g, life.member x g → speaks x g → aware x g)
    (reflects milieu external : House → Prop)
    (canReflect : ∀ x g, aware x g → reflects g)
    (encompasses : ∀ g, life.naturalUnion g → reflects g → milieu g)
    (outside : ∀ g, life.naturalUnion g → ¬ external g)
    (speaker : life.member u f) (ourFamily : speaks u f) :
    centre f f v ∧ life.higher f ∧ life.spiritual f ∧ milieu f ∧ ¬ external f := by
  obtain ⟨g,h,_,sp⟩ := personalUnion life f kin relation
  obtain ⟨central,self⟩ := ourFamilyInTheVillage life v part centre oriented speaks aware conscious f here
  have a := self u speaker ourFamily
  exact ⟨central,h,sp,circleOfFriends f _ reflects milieu external encompasses outside g (canReflect _ _ a)⟩

-- Hua XLII no. 24 §5. This section explicitly takes an ethical synthesis.
theorem actingThroughOneAnother {G : Type} (g : G)
    (ethical sharedWork jointPole higher community spiritual : G → Prop)
    (effect : ∀ x, ethical x → sharedWork x)
    (union : ∀ x, ethical x → sharedWork x → jointPole x)
    (personality : ∀ x, ethical x → jointPole x → higher x)
    (special : ∀ x, higher x → community x)
    (objectivity : ∀ x, community x → spiritual x)
    (synthesis : ethical g) :
    sharedWork g ∧ jointPole g ∧ higher g ∧ community g ∧ spiritual g := by
  have work := effect g synthesis
  have pole := union g synthesis work
  have higher' := personality g synthesis pole
  exact ⟨work,pole,higher',higherPerson g higher community spiritual special objectivity higher'⟩

-- Hua XLII 315–316. Norms concern striving for this possible form
-- of community. The individual does not create it by satisfying a norm.
theorem ethicalVocation (possible higherValue required seekUnion seekRole : Prop)
    (value : possible → higherValue) (demand : possible → higherValue → required)
    (scope : required → seekUnion ∧ seekRole) (can : possible) :
    higherValue ∧ required ∧ seekUnion ∧ seekRole := by
  have v := value can
  have h := demand can v
  exact ⟨v,h,scope h⟩

-- Hua VI 310, 488, 502 and Fifth Meditation §58.
-- The community in the existential is the one in which this person lives.
structure Generations (P G : Type) where
  person : P → Prop
  situated : P → Prop
  historical : P → Prop
  heritage : P → Prop
  member : P → G → Prop
  ownWorld : P → G → Prop
  historicalWorld : G → Prop
  deeper : P → G → Prop
  immediate : P → G → Prop
  specific : ∀ x g, immediate x g → member x g
  connection : ∀ x, person x → situated x
  continuity : ∀ x, situated x → historical x
  impress : ∀ x, historical x → heritage x
  community : ∀ x, situated x → ∃ g, member x g
  livesIn : ∀ x g, member x g → ownWorld x g
  past : ∀ x g, member x g → ownWorld x g → historicalWorld g
  access : ∀ x g, member x g → historicalWorld g → deeper x g

variable {Group : Type} (gen : Generations People Group)
theorem pastInTheMilieu (h : gen.person u) :
    gen.heritage u ∧ ∃ g, gen.member u g ∧ gen.ownWorld u g ∧ gen.historicalWorld g ∧
    gen.deeper u g ∧ ∀ w, ¬gen.member w g → ¬gen.immediate w g ∧ u ≠ w := by
  obtain ⟨sit,inheritance⟩ := generationalInheritance _ _ _ _
    gen.connection gen.continuity gen.impress u h
  obtain ⟨g,m⟩ := gen.community u sit
  have v := gen.livesIn u g m
  have t := gen.past u g m v
  have insight := historicalAccess u g gen.member gen.immediate gen.deeper
    (fun x belongs => gen.access x g belongs t) (fun x => gen.specific x g) m
  exact ⟨inheritance,g,m,v,t,insight⟩

theorem workOfTheGenerations {Habit Style : Type} (h : gen.person u)
    (state : Time → Habit → Prop) (style : Time → Style)
    (a b : Time) (stable : style a = style b)
    (change : Time → Time → Prop) (work : Group → Time → Time → Prop)
    (correlate : ∀ i j, change i j → ∃ y, ¬ state i y ∧ state j y)
    (reshapes : ∀ g, gen.ownWorld u g → ∀ i j, work g i j → change i j) :
    gen.heritage u ∧ ∃ g, gen.deeper u g ∧
      (∀ w, ¬gen.member w g → ¬gen.immediate w g) ∧ (work g a b →
      change a b ∧ style a = style b ∧ state a ≠ state b) := by
  obtain ⟨d',g,_,o,_,deeper,limit⟩ := pastInTheMilieu u gen h
  exact ⟨d',g,deeper,fun w out => (limit w out).1,fun done => formingTheMilieu state style a b stable change (work g)
    correlate (reshapes g o) done⟩

-- Hua IV §60c and Fourth Meditation §32.
theorem appropriatedFromAnother {Act : Type} (foreign appropriated stance originated onlyUrged : Act → Prop)
    (makesOwn : ∀ t, foreign t → appropriated t → stance t ∧ originated t)
    (own : ∀ t, stance t → ¬ onlyUrged t)
    (x : Act) (offered : foreign x) (takes : appropriated x) :
    originated x ∧ stance x ∧ ¬ onlyUrged x := by
  obtain ⟨s',o⟩ := makesOwn x offered takes
  exact ⟨o,s',own x s'⟩

theorem continuingDecision (tradition chooses decides : Prop)
    (active : tradition → chooses → decides)
    (abandoned holds asleep exercising : Time → Prop)
    (abides : decides → ∀ t, ¬ abandoned t → holds t)
    (pause : ∀ t, asleep t → ¬ exercising t)
    (kept : tradition) (adopted : chooses)
    (t : Time) (continued : ¬abandoned t) (night : asleep t) :
    decides ∧ holds t ∧ ¬ exercising t := by
  have d' := active kept adopted
  exact ⟨d',resolutionToResume _ _ _ _ (abides d') pause t continued night⟩

-- Hua VI 488–489. "Again" is an actual understanding of the work in
-- the context of its original production, not possession of a document.
theorem philosophicalPresent (philosopher : People → Prop)
    (thinker : philosopher u) (human : ∀ p, philosopher p → gen.person p)
    (horizon motivation : People → Prop)
    (past : ∀ p, philosopher p → horizon p)
    (active : ∀ p, philosopher p → horizon p → motivation p) :
    gen.heritage u ∧ horizon u ∧ motivation u := by
  have h := (generationalInheritance _ _ _ _ gen.connection gen.continuity gen.impress
    u (human _ thinker)).2
  have seen := past u thinker
  exact ⟨h,seen,active _ thinker seen⟩

theorem returnOfThought (documented understood revives renewal interruption bridge : Prop)
    (revival : documented → understood → revives)
    (begins : revives → renewal)
    (resumes : renewal → interruption → bridge)
    (text : documented) (reading : understood) (breakInTime : interruption) :
    revives ∧ renewal ∧ bridge := by
  have a := revival text reading
  have b := begins a
  exact ⟨a,b,resumes b breakInTime⟩

theorem readingAfterAnInterruption (i : Time)
    (legible : read.script i) (initial : read.receptiveOnly i)
    (documented later revives renewal interruption bridge : Prop)
    (revival : documented → later → revives)
    (begins : revives → renewal)
    (resumes : renewal → interruption → bridge)
    (text : documented) (understood : later) (breakInTime : interruption) :
    read.understands i ∧ ¬read.original i ∧ revives ∧ renewal ∧ bridge := by
  obtain ⟨u',n⟩ := writtenTransmission _ _ _ _ _ read.awakens read.passive read.activity
    i legible initial
  exact ⟨u',n,returnOfThought _ _ _ _ _ _ revival begins resumes text understood breakInTime⟩

-- No. 9 §2. The address may be received after the sender has died.
-- The subject of the later act is the recipient.
theorem expressionForLater (intention abiding living changed understoodAsContinuing : Prop)
    (institutes : intention → abiding)
    (ascribed : abiding → living → ¬ changed → understoodAsContinuing)
    (h : intention) :
    abiding ∧ (living → ¬changed → understoodAsContinuing) :=
  ⟨institutes h,ascribed (institutes h)⟩

theorem readingAnAddress (i : Time) (legible : read.script i)
    (initial : read.receptiveOnly i)
    (intention abiding living changed recognized continuing : Prop)
    (institutes : intention → abiding)
    (ascribed : abiding → living → ¬changed → read.understands i → recognized → continuing)
    (intended : intention) (present : living) (noMotive : ¬changed)
    (directedTo : recognized) : continuing ∧ ¬read.original i := by
  obtain ⟨sense,lacks⟩ := writtenTransmission _ _ _ _ _ read.awakens read.passive
    read.activity i legible initial
  have address := expressionForLater intention abiding living changed
    (read.understands i → recognized → continuing) institutes ascribed intended
  exact ⟨address.2 present noMotive sense directedTo,lacks⟩

theorem receivedAfterDeath (i : Time)
    (legible : read.script i) (initial : read.receptiveOnly i)
    (intended knownAsDead recognized received : Prop)
    (communication : intended → knownAsDead → read.understands i → recognized → received)
    (past : intended) (knowledge : knownAsDead) (directedTo : recognized) :
    received ∧ ¬read.original i := by
  obtain ⟨o,n⟩ := writtenTransmission _ _ _ _ _ read.awakens read.passive read.activity
    i legible initial
  exact ⟨communication past knowledge o directedTo,n⟩

theorem thoughtRenewedAfterDeath (i : Time)
    (legible : read.script i) (initial : read.receptiveOnly i)
    (intended knownAsDead recognized received : Prop)
    (communication : intended → knownAsDead → read.understands i → recognized → received)
    (past : intended) (knowledge : knownAsDead) (directedTo : recognized)
    (documented later revives renewal interruption bridge : Prop)
    (revival : documented → later → revives)
    (begins : revives → renewal)
    (resumes : renewal → interruption → bridge)
    (text : documented) (understood : later) (breakInTime : interruption) :
    received ∧ ¬read.original i ∧ revives ∧ renewal ∧ bridge := by
  obtain ⟨r',n⟩ := receivedAfterDeath read i legible initial intended knownAsDead recognized
    received communication past knowledge directedTo
  exact ⟨r',n,returnOfThought _ _ _ _ _ _ revival begins resumes text understood breakInTime⟩

-- No. 9 §9. Here the researchers knowingly address fellow researchers.
theorem fellowResearchers (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u)
    (speech fullGrasp coact same sharedAim community horizon : Prop)
    (possibility : c.given w u → speech → fullGrasp → coact)
    (identity : fullGrasp → coact → same) (language : speech) (grasp : fullGrasp)
    (work : coact → same → sharedAim → community)
    (future : community → horizon) (aim : sharedAim)
    (address bond : Prop) (turned : address)
    (nexus : community → address → bond) :
    same ∧ horizon ∧ bond := by
  obtain ⟨s',k',h⟩ := communityOfInquiry c u w soc requires contact speech fullGrasp
    coact same sharedAim community horizon possibility identity language grasp work future aim
  exact ⟨s',h,nexus k' turned⟩

-- Ideas II §§43–45. The experience (x) and the subject it presents
-- (whose x) have different types. Only actually experienced animality.
theorem animalInExperience {W Reg Subject : Type}
    (view : Community Subject J X Y I V) (observer : Subject)
    (whose : W → Subject)
    (unusual normal animal : W → Prop) (varies : W → W → Prop)
    (reference : ∀ x, unusual x → ∃ y, normal y ∧ varies x y)
    (asVariant : ∀ x, animal x → unusual x)
    (horizon : Subject → Prop)
    (species : ∀ x, animal x → view.empathy observer (whose x) → horizon (whose x))
    (x : W) (experienced : animal x) (empathy : view.empathy observer (whose x))
    (ordinary : W → Prop) (regular visible : W → Reg → Prop)
    (naive : ordinary x) (typical : ∀ a, ordinary a → ∃ r, regular a r)
    (unfold : ∀ a r, regular a r → visible a r) :
    (∃ y, normal y ∧ varies x y) ∧ horizon (whose x) ∧
    view.body observer (whose x) ∧ view.given observer (whose x) ∧
    ¬view.original observer (whose x) ∧ ∃ r, regular x r ∧ visible x r := by
  obtain ⟨v,h⟩ := animalHorizon unusual normal animal varies reference asVariant
    (fun t => view.empathy observer (whose t)) (fun t => horizon (whose t))
    species x experienced empathy
  obtain ⟨b,g,l⟩ := experienceOfAnother view observer (whose x) empathy
  exact ⟨v,h,b,g,l,regularTogether ordinary regular visible typical unfold x naive⟩

-- Hua VI 303, 309–310. The extension to an inaccessible distance
-- is a separate operation with respect to an induction from nearby.
theorem extensionBeyondExperience {A Reg : Type} (apperceptive : A → Prop)
    (implicit discoverable : A → Reg → Prop)
    (typical : ∀ a, apperceptive a → ∃ r, implicit a r)
    (unfold : ∀ a r, implicit a r → discoverable a r)
    (home : A) (here : apperceptive home)
    (induction extended : Reg → Prop) (assimilation : Prop)
    (canExtend : ∀ r, discoverable home r → induction r → assimilation → extended r) :
    ∃ r, implicit home r ∧ discoverable home r ∧ (induction r → assimilation → extended r) := by
  obtain ⟨y,h,k'⟩ := regularTogether apperceptive implicit discoverable typical unfold home here
  exact ⟨y,h,k',canExtend y k'⟩

theorem orientationInHistory {A Reg : Type} (h : gen.person u)
    (near far : Group → A) (simple inquiry : A → Prop)
    (implicit discoverable : A → Reg → Prop)
    (typical : ∀ a, simple a → ∃ r, implicit a r)
    (unfold : ∀ a r, implicit a r → discoverable a r)
    (opens : ∀ a r, discoverable a r → inquiry a) :
    gen.heritage u ∧ ∃ g, gen.ownWorld u g ∧ gen.historicalWorld g ∧ gen.deeper u g ∧
        (∀ w, ¬gen.member w g → ¬gen.immediate w g) ∧
        (simple (near g) → simple (far g) → inquiry (near g) ∧ inquiry (far g)) := by
  obtain ⟨e',g,_,o,h',a,limit⟩ := pastInTheMilieu u gen h
  exact ⟨e',g,o,h',a,fun w out => (limit w out).1,fun l k' => apperceptionAcrossDistance simple implicit discoverable
    typical unfold (near g) (far g) l k' inquiry opens⟩

-- Fifth Meditation §58, Hua VI 320. Access to a foreign culture has
-- an orientation and can proceed historically.
theorem aVisitorInTheOtherCulture (g : Group)
    (member immediate : People → Group → Prop)
    (specific : ∀ a, immediate a g → member a g)
    (inGroup : member u g) (outside : ¬ member w g)
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u)
    (understands advance : Nat → Prop)
    (initial : c.given w u → member u g → understands 0)
    (progress : ∀ i, understands i → advance i → understands (i+1))
    (n : Nat) (work : ∀ i, i < n → advance i)
    (past easier : Prop) (renew : understands n → past → easier) (reached : past)
    (home oriented : Prop) (zero : home → oriented) (own : home) :
    oriented ∧ ¬ immediate w g ∧ understands n ∧ easier :=
  ⟨zero own,enteringHistory c u w soc g member immediate specific inGroup outside
    requires contact understands advance initial progress n work past easier renew reached⟩

-- VI.8, 11–12, 16. Conditions on the content of a possible synthesis.
-- The fulfilment of the identifying part is given separately; it
-- cannot be inferred from equality in the type of poles.
variable {A : Type}
structure Intention (A X I V : Type) where
  obj : A → X
  means : A → I → V → Prop
  identifies : A → Nat → Prop

variable (s : Intention A X I V) (a : A)
def directed (n : Nat) :=
  s.identifies a n ∧ s.obj a = r.pole n

def accord (n : Nat) (i : I) (v : V) :=
  directed r s a n ∧ s.means a i v ∧ r.content n i v

def opposed (n : Nat) (i : I) (v : V) :=
  directed r s a n ∧ s.means a i v ∧ ∃ w, r.content n i w ∧ v ≠ w

theorem identifyingPart (n : Nat) (h : directed r s a n) :
    s.identifies a n ∧ s.obj a = r.pole 0 :=
  ⟨h.1,h.2.trans (samePole r.pole r.fixed n)⟩

theorem intendedAsGiven (n : Nat) (i : I) (v : V) (h : accord r s a n i v) :
    s.identifies a n ∧ s.means a i v ∧
    licensed r n (.description (s.obj a) i v) := by
  obtain ⟨id,eq⟩ := identifyingPart r s a n h.1
  refine ⟨id,h.2.1,?_⟩
  rw [eq]
  exact (givenAsSuch r n i v).mpr h.2.2

theorem incompatibleValue (n : Nat) (i : I) (v : V)
    (h : opposed r s a n i v) :
    s.identifies a n ∧ s.obj a = r.pole 0 ∧ s.means a i v ∧
      ∃ w, v ≠ w ∧ licensed r n (.description (s.obj a) i w) ∧
        ¬ along r i v := by
  obtain ⟨id,eq⟩ := identifyingPart r s a n h.1
  obtain ⟨mean,w,actual,diff⟩ := h.2
  refine ⟨id,eq,mean,w,diff,?_,fun present =>
    diff (coherent r i v w present ⟨n,actual⟩)⟩
  rw [eq]
  exact (givenAsSuch r n i w).mpr actual

theorem pendingAndOpposed (n : Nat) (i : I) (h : pending r n i) (v : V) :
    ¬ accord r s a n i v ∧ ¬ opposed r s a n i v := by
  have missing := (noSpecificValue r n i).mp h
  constructor
  · exact fun fit => missing v fit.2.2
  · rintro ⟨_,_,w,given,_⟩
    exact missing w given

theorem newlyShown (n : Nat) :
    ∃ m i v, n < m ∧ pending r n i ∧
      (∀ u, ¬ accord r s a n i u ∧ ¬ opposed r s a n i u) ∧
      (directed r s a m → s.means a i v → accord r s a m i v) ∧
      (∀ u, directed r s a m → s.means a i u → u ≠ v → opposed r s a m i u) := by
  obtain ⟨m,i,v,lt,_,openAt,shown,_⟩ := moreDeterminate r n
  have seen := (givenAsSuch r m i v).mp shown
  exact ⟨m,i,v,lt,openAt,pendingAndOpposed r s a n i openAt,
    fun d h => ⟨d,h,seen⟩,fun _ d h ne => ⟨d,h,v,seen,ne⟩⟩

theorem fitOfDescription (n : Nat) (id : directed r s a n) :
    takes r n (s.means a) ↔ ∀ i v, s.means a i v →
      accord r s a n i v := by
  constructor
  · intro h i v k
    exact ⟨id,k,(givenAsSuch r n i v).mp (h i v k)⟩
  · intro h i v k
    exact (givenAsSuch r n i v).mpr (h i v k).2.2

theorem partialConflict (n : Nat) (i j : I) (v w : V)
    (fit : accord r s a n i v) (miss : opposed r s a n j w) :
    licensed r n (.description (s.obj a) i v) ∧
    ¬ takes r n (s.means a) := by
  obtain ⟨_,_,meaning,_,_,_,absent⟩ := incompatibleValue r s a n j w miss
  exact ⟨(intendedAsGiven r s a n i v fit).2.2,
    fun h => absent ⟨n,((fitOfDescription r s a n fit.1).mp h j w meaning).2.2⟩⟩

-- VI.37, Ideen I §§143–144. Fit of a description at one step;
-- a determination not yet given along this line or in that description.
theorem fitAndHorizon (n : Nat) (id : directed r s a n)
    (fit : ∀ i v, s.means a i v → accord r s a n i v) :
    takes r n (s.means a) ∧ ¬ takes r n (along r) ∧
      ∃ m i v, n < m ∧ licensed r m (.description (s.obj a) i v) ∧ ¬ r.content n i v ∧ ¬ s.means a i v := by
  have covers := (fitOfDescription r s a n id).mpr fit
  obtain ⟨m,i,v,lt,_,shown,absent⟩ := stillOpen r n
  have later := (givenAsSuch r m i v).mpr shown
  rw [← (identifyingPart r s a n id).2] at later
  exact ⟨covers,noFinalDisplay r n,m,i,v,lt,later,absent v,
    fun h => absent v ((givenAsSuch r n i v).mp (covers i v h))⟩


-- VI.37. A determination may be meant without being displayed
-- by this intuition. Current givenness is a separate input.
def currentFit (G K : I → V → Prop) := ∀ i v, K i v → G i v

theorem absentFromIntuition (G K : I → V → Prop) (i : I) (v : V)
    (meant : K i v) (absent : ¬ G i v) : ¬ currentFit G K :=
  fun h => absent (h i v meant)

theorem currentFitAndHorizon (n : Nat) (id : directed r s a n)
    (G : I → V → Prop) (recorded : ∀ i v, G i v → r.content n i v)
    (fit : currentFit G (s.means a)) :
    takes r n (s.means a) ∧ ¬ takes r n (along r) ∧
      ∃ m i v, n < m ∧ licensed r m (.description (s.obj a) i v) ∧ ¬ r.content n i v ∧
        ¬ G i v ∧ ¬ s.means a i v := by
  have agreement : ∀ i v, s.means a i v → accord r s a n i v :=
    fun i v h => ⟨id,h,recorded i v (fit i v h)⟩
  obtain ⟨ok,incomplete,m,i,v,lt,shown,missing,notMeant⟩ :=
    fitAndHorizon r s a n id agreement
  have absent : ¬ G i v := fun h => missing (recorded i v h)
  exact ⟨ok,incomplete,m,i,v,lt,shown,missing,absent,notMeant⟩

-- VI §48. Track one moment of the whole through the coincidence
-- of the two functions. Keep direction in the type of presentation.
inductive Presentation (W M : Type) where
  | having : W → M → Presentation W M
  | within : M → W → Presentation W M

structure Explication (W M : Type) where
  implicitIn : W → M → Prop
  singledOut : M → Prop
  united : W → M → Prop
  fromWhole : W → M → Prop
  fromMoment : W → M → Prop

variable {W M : Type} (e : Explication W M) (w : W) (p : M)

def articulated := e.implicitIn w p ∧ e.singledOut p ∧ e.united w p

def displays : Presentation W M → Prop
  | .having x y => articulated e x y ∧ e.fromWhole x y
  | .within y x => articulated e x y ∧ e.fromMoment x y

theorem momentInUnity (q : M) (inWhole : e.implicitIn w p)
    (focus : e.singledOut q) (same : p = q) (joint : e.united w q) :
    articulated e w p := by
  subst q
  exact ⟨inWhole, focus, joint⟩

theorem twoDirections (h : articulated e w p) :
    (e.fromWhole w p → displays e (.having w p)) ∧
    (e.fromMoment w p → displays e (.within p w)) :=
  ⟨fun d => ⟨h,d⟩, fun d => ⟨h,d⟩⟩

-- Ideen I §124. For an expression coinciding with its basis,
-- record one thesis and the two ways of referring to it.
inductive Mode where | positional | neutral

structure Expressed (B : Type) where
  basis : B
  mode : Mode

def basisMode {B : Type} (x : Expressed B) := x.mode
def expressiveMode {B : Type} (x : Expressed B) := x.mode

theorem thesisInExpression (x : Expressed (Presentation W M))
    (about : x.basis = .having w p) (appears : displays e x.basis)
    (t : Mode) (position : basisMode x = t) :
    articulated e w p ∧ expressiveMode x = t := by
  rw [about] at appears
  exact ⟨appears.1,position⟩

-- §126. J restricts the comparison to articulated forms and matters.
-- K records the expressed part, independently of the evidence for K.
def full (J K : I → V → Prop) := currentFit J K ∧ currentFit K J
def omitted (J K : I → V → Prop) := ∃ i v, J i v ∧ ¬ K i v

theorem partUnexpressed (J K : I → V → Prop) (part : currentFit J K) :
    ¬ full J K ↔ omitted J K := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    exact h ⟨part,fun i v j => Classical.byContradiction (fun k => none ⟨i,v,j,k⟩)⟩
  · rintro ⟨i,v,j,k⟩ all
    exact k (all.2 i v j)

theorem articulatedFit (G J K : I → V → Prop)
    (part : currentFit J K) :
    (currentFit G J → currentFit G K) ∧ (full J K → currentFit G K → currentFit G J) :=
  ⟨fun given i v k => given i v (part i v k), fun all =>
    fun ok i v j => ok i v (all.2 i v j)⟩

theorem completeButOpen (n : Nat) (id : directed r s a n)
    (G J : I → V → Prop) (recorded : currentFit (r.content n) G)
    (given : currentFit G J) (all : full J (s.means a)) :
    ¬ omitted J (s.means a) ∧ takes r n (s.means a) ∧ ¬ takes r n (along r) ∧
    ∃ m i v, n < m ∧ licensed r m (.description (s.obj a) i v) ∧ ¬ J i v ∧ ¬ s.means a i v := by
  have fit := (articulatedFit G J _ all.1).1 given
  obtain ⟨ok,openLine,m,i,v,lt,h,_,miss,k⟩ :=
    currentFitAndHorizon r s a n id G recorded fit
  have no : ¬ omitted J (s.means a) := fun y => (partUnexpressed J _ all.1).mpr y all
  exact ⟨no,ok,openLine,m,i,v,lt,h,fun j => miss (given i v j),k⟩

theorem omittedAndFuture (n : Nat) (id : directed r s a n)
    (G J : I → V → Prop) (recorded : currentFit (r.content n) G)
    (given : currentFit G J) (part : currentFit J (s.means a))
    (short : ¬ full J (s.means a)) :
    ∃ i v m j u, J i v ∧ r.content n i v ∧ ¬ s.means a i v ∧
      n < m ∧ licensed r m (.description (s.obj a) j u) ∧ ¬ r.content n j u ∧ ¬ s.means a j u ∧
      (i,v) ≠ (j,u) := by
  obtain ⟨i,v,now,leftout⟩ := (partUnexpressed J _ part).mp short
  have atN := recorded i v (given i v now)
  obtain ⟨_,_,m,j,u,lt,new,notYet,_,absent⟩ :=
    currentFitAndHorizon r s a n id G recorded ((articulatedFit G J _ part).1 given)
  refine ⟨i,v,m,j,u,now,atN,leftout,lt,new,notYet,absent,?_⟩
  intro eq
  cases eq
  exact notYet atN

theorem degreeNotRecovered {B E L : Type} (words : B → E) (degree : B → L)
    (x y : B) (same : words x = words y) (different : degree x ≠ degree y) :
    ¬ ∃ read : E → L, read (words x) = degree x ∧ read (words y) = degree y := by
  rintro ⟨read,h,k⟩
  exact different (h.symm.trans ((congrArg read same).trans k))


end Synthesis.Husserl
