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

theorem samePole (n : Nat) : r.pole n = r.pole 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (r.fixed n).trans ih

theorem givenAsSuch (n : Nat) (i : I) (v : V) :
    licensed r n (.description (r.pole 0) i v) ↔ r.content n i v := by
  rw [(suspended r n _).2.2]
  exact ⟨And.right,fun h => ⟨(samePole r n).symm,h⟩⟩

theorem scopeOfIntuition (n : Nat) (K : I → V → Prop) :
    takes r n K ↔ ∀ P : I × V → Prop, (∀ i v, r.content n i v → P (i,v)) →
      ∀ i v, K i v → P (i,v) := by
  constructor
  · intro h P hp i v k
    exact hp i v ((givenAsSuch r n i v).mp (h i v k))
  · intro h i v k
    exact (givenAsSuch r n i v).mpr
      (h (fun t => r.content n t.1 t.2) (fun _ _ a => a) i v k)

theorem canReturn {n m : Nat} (le : n ≤ m) :
    ∀ i v, r.content n i v → licensed r m (.description (r.pole 0) i v) := by
  intro i v h
  apply (givenAsSuch r m i v).mpr
  induction le with
  | refl => exact h
  | step _ ih => exact r.retains _ i v ih

theorem coherent (i : I) (v u : V) (a : along r i v) (b : along r i u) : v = u := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  rcases Nat.le_total n m with le|le
  · exact r.definite m i v u ((givenAsSuch r m i v).mp (canReturn r le i v h)) k
  · exact r.definite n i v u h ((givenAsSuch r n i u).mp (canReturn r le i u k))

theorem stillOpen (n : Nat) :
    ∃ m i v, n < m ∧ r.pole m = r.pole n ∧ r.content m i v ∧ ∀ u, ¬ r.content n i u := by
  obtain ⟨m,i,v,le,showing,notYet⟩ := r.further n
  refine ⟨m,i,v,le,(samePole r m).trans (samePole r n).symm,showing,?_⟩
  intro u earlier
  have eq := coherent r i v u ⟨m,showing⟩ ⟨n,earlier⟩
  exact notYet (eq.symm ▸ earlier)

theorem noFinalDisplay (n : Nat) : ¬ takes r n (along r) := by
  intro h
  obtain ⟨m,i,v,_,_,a,b⟩ := stillOpen r n
  exact b v ((scopeOfIntuition r n _).mp h (fun t => r.content n t.1 t.2)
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
  refine ⟨(samePole (p.line j) n).trans (p.common j),?_⟩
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
  have eq := samePole r n
  refine ⟨(modification e (k+1)).1,(modification e k).2,
    (samePole r _).trans eq.symm,?_⟩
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

structure Encounter where
  sim : d.alike
  seen : ∀ n, n ≤ k → z.behavior n
  fits : ∀ n, n ≤ k → z.fits n
  confirm : d.transferred → consistentSigns z k → c.empathy u w
  hisHere : L → Prop
  overlap : d.transferred → p.possibleHere p.there → hisHere p.there
  asHis : L → B
  fusion : c.given u w → hisHere p.there → d.there = asHis p.there
  correspond : c.agreement u w

theorem naturalIdentity (e : Encounter c u w d z k p) (a b : J) (m n : Nat) :
    c.empathy u w ∧ c.agreement u w ∧ ¬ c.original u w ∧ d.there = e.asHis p.there ∧
    objectAt c u a m = objectAt c w b n := by
  obtain ⟨h,_,g,no⟩ := verifiedAppresentation c u w d z k e.sim e.seen e.fits e.confirm
  have organ := (sameOrganism c u w d p e.hisHere e.sim e.overlap e.asHis g e.fusion).1
  exact ⟨h,e.correspond,no,organ,(acrossPerspectives c u w h e.correspond a b m n).2.2⟩

theorem determinateThroughAnother (e : Encounter c u w d z k p) (a b : J) (m n : Nat)
    (i : I) (v y : V) (seen : ((c.view w).line b).content n i v)
    (missing : ¬ shows (c.view u) a m i v) (own : fieldContent (c.view u) i y)
    (left : incorporates r (fieldContent (c.view u)))
    (right : incorporates r (throughAnother c u)) :
    throughAnother c u i v ∧ ¬ shows (c.view u) a m i v ∧ y = v := by
  obtain ⟨h,g,_,_,_⟩ := naturalIdentity c u w d z k p e a b m n
  obtain ⟨_,f,_,absent⟩ := sharedDetermination c u w h g a b m n i v seen missing
  exact ⟨f,absent,jointConfirmation r c u i y v own f left right⟩

-- Fifth Meditation §55. Availability in a given layer can differ.
theorem missingLayer (enc : Encounter c u w d z k p) (a b : J) (m n : Nat)
    (i : I) (v : V) (seen : ((c.view w).line b).content n i v)
    (lacks : ∀ y, ¬ fieldContent (c.view u) i y) :
    objectAt c u a m = objectAt c w b n ∧ throughAnother c u i v ∧
    fieldContent (c.view u) ≠ fieldContent (c.view w) := by
  obtain ⟨h,g,_,_,eq⟩ := naturalIdentity c u w d z k p enc a b m n
  have missing : ¬ shows (c.view u) a m i v := fun f => lacks v ⟨a,m,f⟩
  have fromW := (sharedDetermination c u w h g a b m n i v seen missing).2.1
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
  obtain ⟨⟨a,h⟩,_⟩ := intentionalAddress c u w soc requires going
  obtain ⟨⟨b,k'⟩,_⟩ := intentionalAddress c w u soc requires coming
  exact ⟨⟨a,b,h,k'⟩,(otherForEach c u w (requires _ _ _ h) (requires _ _ _ k')).2⟩

theorem higherPerson {G : Type} (group : G) (higher community spiritual : G → Prop)
    (special : ∀ g, higher g → community g)
    (objectivity : ∀ g, community g → spiritual g) (given : higher group) :
    community group ∧ spiritual group :=
  ⟨special _ given,objectivity _ (special _ given)⟩

-- §58. The same nature can underlie different cultural environments.
theorem severalCultures {Environment World : Type}
    (milieu : People → Environment) (nature : People → World)
    (common : ∀ a b, nature a = nature b)
    (different : milieu u ≠ milieu w) :
    nature u = nature w ∧ ¬ ∃ f : World → Environment, ∀ a, f (nature a) = milieu a := by
  refine ⟨common u w,?_⟩
  rintro ⟨f,h⟩
  exact different ((h u).symm.trans ((congrArg f (common u w)).trans (h w)))

theorem historicalAccess {G : Type} (g : G)
    (member immediate canDeepen : People → G → Prop)
    (native : ∀ a, member a g → canDeepen a g)
    (specific : ∀ a, immediate a g → member a g)
    (inGroup : member u g) (outside : ¬ member w g) :
    canDeepen u g ∧ ¬ immediate w g ∧ u ≠ w :=
  ⟨native _ inGroup,fun h => outside (specific _ h),fun eq => outside (eq ▸ inGroup)⟩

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
theorem anotherSenseLayer (enc : Encounter c u w d z k p) (a b : J) (m n : Nat)
    (i : I) (v : V) (seen : ((c.view w).line b).content n i v)
    (lacks : ∀ y, ¬ fieldContent (c.view u) i y) :
    objectAt c u a m = objectAt c w b n ∧ throughAnother c u i v ∧
    ¬ ∃ y, fieldContent (c.view u) i y ∧ y ≠ v := by
  obtain ⟨eq,h,_⟩ := missingLayer c u w d z k p enc a b m n i v seen lacks
  exact ⟨eq,layerWithoutOpposition c u i v h lacks⟩

-- §§32–33. The position belongs to the act under description.
theorem firstAcquisition (n : Nat) (i : I) (v : V)
    (posits : X → Prop) (explicates habit familiar : X → I → V → Prop)
    (creation : ∀ x, posits x → explicates x i v → habit x i v)
    (kept : ∀ x, habit x i v → familiar x i v)
    (act : posits (r.pole 0)) (part : explicates (r.pole n) i v) :
    habit (r.pole 0) i v ∧ familiar (r.pole 0) i v := by
  rw [samePole r n] at part
  have h := creation _ act part
  exact ⟨h,kept _ h⟩

theorem familiarAtAnotherView (n m : Nat) (i : I) (v : V)
    (posits : X → Prop) (explicates habit familiar : X → I → V → Prop)
    (creation : ∀ x, posits x → explicates x i v → habit x i v)
    (kept : ∀ x, habit x i v → familiar x i v)
    (act : posits (r.pole 0)) (part : explicates (r.pole n) i v) :
    familiar (r.pole m) i v := by
  rw [samePole r m]
  exact (firstAcquisition r n i v posits explicates habit familiar creation kept act part).2

theorem cancelledConviction {T : Type} (memory valid cancelled : T → Prop)
    (withdraw : ∀ t, cancelled t → ¬ valid t)
    (later : T) (remembers : memory later) (lost : cancelled later) :
    ¬ valid later ∧ ¬ (∀ t, memory t → valid t) :=
  ⟨withdraw _ lost,fun h => withdraw _ lost (h _ remembers)⟩

theorem decisionWhileAsleep {T : Type} (abandoned holds asleep : T → Prop)
    (lasts : ∀ t, ¬ abandoned t → holds t)
    (t : T) (continues : ¬ abandoned t) (sleep : asleep t) :
    holds t ∧ ¬ (∀ s, holds s → ¬ asleep s) :=
  ⟨lasts _ continues,fun h => h t (lasts _ continues) sleep⟩

theorem myCompletedAct {T : Type} (done fulfilled mine : T → Prop)
    (changeMode : ∀ t, done t → fulfilled t)
    (recognize : ∀ t, fulfilled t → mine t) (t : T) (achieved : done t) :
    fulfilled t ∧ mine t :=
  ⟨changeMode _ achieved,recognize _ (changeMode _ achieved)⟩

theorem personalStyle {T H S : Type} (state : T → H → Prop) (style : T → S)
    (a b : T) (stable : style a = style b)
    (newHabit : ∃ h, ¬ state a h ∧ state b h) :
    state a ≠ state b ∧ ¬ ∃ f : S → H → Prop, ∀ t, f (style t) = state t := by
  obtain ⟨h,old,fresh⟩ := newHabit
  have diff : state a ≠ state b := fun e => old (e.symm ▸ fresh)
  refine ⟨diff,?_⟩
  rintro ⟨f,k'⟩
  exact diff ((k' a).symm.trans ((congrArg f stable).trans (k' b)))

theorem changingMilieu {T H S : Type} (state : T → H → Prop) (style : T → S)
    (a b : T) (stable : style a = style b)
    (change : T → T → Prop)
    (correlate : ∀ i j, change i j → ∃ h, ¬ state i h ∧ state j h)
    (development : change a b) :
    state a ≠ state b ∧ ¬ ∃ f : S → H → Prop, ∀ t, f (style t) = state t :=
  personalStyle state style a b stable (correlate _ _ development)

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
  exact ⟨a,h,v,t,historicalAccess u w g member immediate canDeepen native specific inGroup outside⟩

theorem enteringHistory {G : Type} (g : G)
    (member immediate canDeepen : People → G → Prop)
    (native : ∀ a, member a g → canDeepen a g)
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
  obtain ⟨_,_,given,_,_,no,_⟩ := visitingMember c u w soc g member immediate canDeepen
    native specific inGroup outside requires contact
  exact ⟨no,presentThroughPast understands advance (initial given inGroup)
    progress n work past easier renew reached⟩

theorem communicationAcrossMilieus {Environment World : Type}
    (milieu : People → Environment) (nature : People → World)
    (common : ∀ a b, nature a = nature b) (different : milieu u ≠ milieu w)
    (requires : ∀ a i j, soc.addresses a i j → c.empathy i j)
    (contact : soc.communicates w u) :
    c.given w u ∧ nature u = nature w ∧
    ¬ ∃ f : World → Environment, ∀ a, f (nature a) = milieu a := by
  have h := intentionalAddress c w u soc requires contact
  exact ⟨h.2.2.1,severalCultures u w milieu nature common different⟩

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
    familiar (r.pole 0) i v ∧ state a ≠ state b ∧
      ¬ ∃ f : S → X → Prop, ∀ t, f (style t) = state t := by
  obtain ⟨h,k'⟩ := firstAcquisition r n i v posits explicates habit familiar creation kept act part
  exact ⟨k',personalStyle state style a b stable ⟨_,first,acquired _ h⟩⟩

theorem changeOfValidity {T : Type} (memory valid cancelled held crossed : T → Prop)
    (withdraw : ∀ t, cancelled t → ¬ valid t)
    (remains : ∀ t, cancelled t → held t → crossed t)
    (later : T) (remembers : memory later) (lost : cancelled later) (kept : held later) :
    crossed later ∧ ¬ valid later ∧ ¬ (∀ t, memory t → valid t) :=
  ⟨remains _ lost kept,cancelledConviction memory valid cancelled withdraw later remembers lost⟩

theorem resolutionToResume {T : Type} (abandoned holds asleep exercising : T → Prop)
    (lasts : ∀ t, ¬ abandoned t → holds t)
    (pause : ∀ t, asleep t → ¬ exercising t)
    (t : T) (continues : ¬ abandoned t) (sleep : asleep t) :
    holds t ∧ ¬ exercising t ∧ ¬ (∀ s, holds s → exercising s) := by
  have h := (decisionWhileAsleep abandoned holds asleep lasts t continues sleep).1
  exact ⟨h,pause _ sleep,fun f => pause _ sleep (f _ h)⟩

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
    understands x ∧ ¬ evidence x ∧ ¬ (∀ y, understands y → evidence y) := by
  have no := fun h => unrevived x receptive (needs x h)
  exact ⟨legible x reading,no,fun f => no (f _ (legible x reading))⟩

-- Hua VI 262–263, 322 and the Fifth Meditation §58
theorem constitutedInActs {G A : Type} (g : G)
    (higher community spiritual : G → Prop)
    (special : ∀ h, higher h → community h)
    (objectivity : ∀ h, community h → spiritual h) (given : higher g)
    (constitutes : A → G → Prop) (intersubjective : A → Prop)
    (formed : ∀ h, higher h → ∃ a, constitutes a h ∧ intersubjective a) :
    community g ∧ spiritual g ∧ ∃ a, constitutes a g ∧ intersubjective a :=
  ⟨(higherPerson g higher community spiritual special objectivity given).1,
    (higherPerson g higher community spiritual special objectivity given).2,formed g given⟩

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
    change a b ∧ state a ≠ state b ∧ ¬ ∃ f : S → H → Prop, ∀ t, f (style t) = state t :=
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
  obtain ⟨d',n,_⟩ := historicalAccess u w g member immediate canDeepen native specific inGroup outside
  exact ⟨d',n,passedOn _ (world _ inGroup)⟩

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
  ⟨h.1,h.2.trans (samePole r n)⟩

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
    have g := (intendedAsGiven r s a n i v (h i v k)).2.2
    rw [(identifyingPart r s a n id).2] at g
    exact g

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
      ∃ m i v, n < m ∧ r.content m i v ∧ ¬ r.content n i v ∧ ¬ s.means a i v := by
  have covers := (fitOfDescription r s a n id).mpr fit
  obtain ⟨m,i,v,lt,_,shown,absent⟩ := stillOpen r n
  exact ⟨covers,noFinalDisplay r n,m,i,v,lt,shown,absent v,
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
      ∃ m i v, n < m ∧ r.content m i v ∧ ¬ r.content n i v ∧
        ¬ G i v ∧ ¬ s.means a i v := by
  have agreement : ∀ i v, s.means a i v → accord r s a n i v :=
    fun i v h => ⟨id,h,recorded i v (fit i v h)⟩
  obtain ⟨ok,incomplete,m,i,v,lt,shown,missing,_⟩ :=
    fitAndHorizon r s a n id agreement
  have absent : ¬ G i v := fun h => missing (recorded i v h)
  exact ⟨ok,incomplete,m,i,v,lt,shown,missing,absent,
    fun h => absentFromIntuition G (s.means a) i v h absent fit⟩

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

-- Ideen I §§124–125. For an expression coinciding with its basis,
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
    takes r n (s.means a) ∧ ¬ takes r n (along r) ∧
    ∃ m i v, n < m ∧ r.content m i v ∧ ¬ J i v ∧ ¬ s.means a i v := by
  have fit := (articulatedFit G J _ all.1).1 given
  obtain ⟨ok,openLine,m,i,v,lt,h,_,miss,k⟩ :=
    currentFitAndHorizon r s a n id G recorded fit
  exact ⟨ok,openLine,m,i,v,lt,h,fun j => miss (given i v j),k⟩

theorem omittedAndFuture (n : Nat) (id : directed r s a n)
    (G J : I → V → Prop) (recorded : currentFit (r.content n) G)
    (given : currentFit G J) (part : currentFit J (s.means a))
    (short : ¬ full J (s.means a)) :
    ∃ i v m j u, J i v ∧ r.content n i v ∧ ¬ s.means a i v ∧
      n < m ∧ r.content m j u ∧ ¬ r.content n j u ∧ ¬ s.means a j u ∧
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
