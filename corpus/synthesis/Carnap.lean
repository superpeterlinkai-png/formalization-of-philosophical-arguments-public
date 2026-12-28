import PhilosophyLean.LanguageConstruction

namespace Synthesis.Carnap
open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects PhilosophyLean.AufbauOthers

variable {E : Type} (mode : Threshold) (c : Census E)

/-- §109. E is already the field of the basic relation. Keep the
inventory and the reading of the overlap test fixed throughout. -/
def similar (p : Rel E) (x y : E) := p x y ∨ p y x ∨ x = y

theorem circles (p : Rel E) (k : ClassOf E) :
    Circle (Ae p) k ↔
    (∀ x y, k x → k y → similar p x y) ∧
    (∀ x, (∀ y, k y → similar p x y) → k x) :=
  (rawRing k).symm

theorem qualityClasses (p : Rel E) (k : ClassOf E) :
    (∃ q : Qry mode c p, k = q.members) ↔ rawCandidate mode c p k := by
  have ring (l : ClassOf E) : Circle (Ae p) l ↔ rawCircle p l := circles p l
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q.present, fun l h => q.test.intact l ((ring _).mpr h),?_,?_⟩
    · intro x hx
      obtain ⟨l,hl,h,t⟩ := q.test.separate x hx
      exact ⟨l,(ring _).mp hl,h,t⟩
    · obtain ⟨l,hl,t⟩ := q.covered
      exact ⟨l,(ring _).mp hl,t⟩
  · rintro ⟨n,whole,exclude,l,hl,t⟩
    refine ⟨⟨k,n,⟨fun l h => whole l ((ring _).mp h),?_⟩,
      l,(ring _).mpr hl,t⟩,rfl⟩
    intro x hx
    obtain ⟨l,h,u,v⟩ := exclude x hx
    exact ⟨l,(ring _).mpr h,u,v⟩

theorem outsideSuffices (p : Rel E) (k : ClassOf E) (member : ∃ x, k x)
    (outside : ∃ x, ¬ k x) :
    QualityTest mode c (Ae p) k ↔ rawCandidate mode c p k := by
  rw [← qualityClasses]
  constructor
  · intro h
    exact ⟨⟨k,member,h,coverOfOutsider h outside⟩,rfl⟩
  · rintro ⟨q,rfl⟩
    exact q.test

theorem sharingAQuality (p : Rel E) (x y : E) :
    Gl mode c (Ae p) x y ↔ ∃ k, rawCandidate mode c p k ∧ k x ∧ k y := by
  constructor
  · rintro ⟨q,hx,hy⟩
    exact ⟨q.members,(qualityClasses mode c p _).mp ⟨q,rfl⟩,hx,hy⟩
  · rintro ⟨k,h,hx,hy⟩
    obtain ⟨q,rfl⟩ := (qualityClasses mode c p k).mpr h
    exact ⟨q,hx,hy⟩

theorem comparisonOfQualities (p : Rel E) :
    highEdge mode c p = rawEdge mode c p := by
  funext k l
  apply propext
  unfold rawEdge
  rw [← qualityClasses,← qualityClasses]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,h⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,h⟩
    exact ⟨a,b,rfl,rfl,h⟩

theorem senses (p : Rel E) :
    senseFamily mode c p = components (rawEdge mode c p) := by
  rw [← comparisonOfQualities]
  funext k
  apply propext
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a.members,⟨a,a,rfl,rfl,qualityReflexive a⟩,?_⟩
    funext x
    apply propext
    rw [h,eraseChain]
    constructor
    · rintro ⟨b,hb,u⟩
      exact ⟨a,b,rfl,hb,u⟩
    · rintro ⟨d,b,e,hb,u⟩
      have eq := sameMembers e
      subst d
      exact ⟨b,hb,u⟩
  · rintro ⟨_,⟨a,_,rfl,_,_⟩,rfl⟩
    refine ⟨a,fun x => ?_⟩
    rw [eraseChain]
    constructor
    · rintro ⟨d,b,e,hb,u⟩
      have eq := sameMembers e
      subst d
      exact ⟨b,hb,u⟩
    · rintro ⟨b,hb,u⟩
      exact ⟨a,b,rfl,hb,u⟩

variable (five : DzFive (ClassOf E)) (dim : Homogeneous (ClassOf E))

def visual (p : Rel E) :=
  pickVision five (rawEdge mode c p) (components (rawEdge mode c p))

theorem vision (p : Rel E) :
    pickVision five (highEdge mode c p) (senseFamily mode c p) = visual mode c five p := by
  rw [senses,comparisonOfQualities]
  rfl

def visualByQuality (p : Rel E) :=
  pickVision five (highEdge mode c p) (senseFamily mode c p)

def positions (v : ClassOf (ClassOf E)) := seats (Circle (visualFre v))

theorem positionClasses (p : Rel E) :
    positions (visualByQuality mode c five p) = positions (visual mode c five p) := by
  unfold visualByQuality
  rw [vision]

theorem onePosition (p : Rel E) {x y : ClassOf (ClassOf E)}
    (hx : positions (visualByQuality mode c five p) x)
    (hy : positions (visual mode c five p) y)
    {a : ClassOf E} (xa : x a) (ya : y a) : x = y := by
  rw [positionClasses] at hx
  obtain ⟨_,k,_,rfl⟩ := hx
  obtain ⟨_,l,hl,rfl⟩ := hy
  have eq : l = k := Classical.byContradiction (fun ne => xa.2 ⟨l,hl,ne,ya.1⟩)
  rw [eq]

def nearSeats (q : Rel (ClassOf E)) (v : ClassOf (ClassOf E)) :=
  adjacency q (positions v)

theorem visualField (p : Rel E) :
    nearSeats (highEdge mode c p) (visualByQuality mode c five p) =
    nearSeats (rawEdge mode c p) (visual mode c five p) := by
  unfold nearSeats
  rw [positionClasses,comparisonOfQualities]

theorem fieldLaw (p : Rel E) :
    dim 2 (nearSeats (highEdge mode c p) (visualByQuality mode c five p)) ↔
    dim 2 (nearSeats (rawEdge mode c p) (visual mode c five p)) := by
  rw [visualField]

theorem commonNeighbour (q : Rel (ClassOf E)) (v : ClassOf (ClassOf E)) (a b : ClassOf E) :
    localByClasses q (Circle (visualFre v)) a b ↔
    ∃ x y z, nearSeats q v x y ∧ nearSeats q v x z ∧ nearSeats q v y z ∧
      x a ∧ y b ∧ ∀ d, z d → (q d a ↔ q d b) := by
  constructor
  · rintro ⟨x,y,z,s,t,u,xy,xz,yz,h,k,g⟩
    exact ⟨x,y,z,⟨s,t,xy⟩,⟨s,u,xz⟩,⟨t,u,yz⟩,h,k,g⟩
  · rintro ⟨x,y,z,⟨s,t,xy⟩,⟨_,u,xz⟩,⟨_,_,yz⟩,h,k,g⟩
    exact ⟨x,y,z,s,t,u,xy,xz,yz,h,k,g⟩

theorem localComparison (p : Rel E) :
    localByClasses (highEdge mode c p) (Circle (visualFre (visualByQuality mode c five p))) =
    localByClasses (rawEdge mode c p) (Circle (visualFre (visual mode c five p))) := by
  funext a b
  apply propext
  rw [commonNeighbour,commonNeighbour,visualField]
  unfold nearSeats
  rw [comparisonOfQualities]

def colours (q : Rel (ClassOf E)) (v : ClassOf (ClassOf E)) :=
  colourGroups v (localByClasses q (Circle (visualFre v)))

theorem colourClasses (p : Rel E) :
    colours (highEdge mode c p) (visualByQuality mode c five p) =
    colours (rawEdge mode c p) (visual mode c five p) := by
  unfold colours
  rw [localComparison]
  change colourGroups (pickVision five (highEdge mode c p) (senseFamily mode c p)) _ = _
  rw [vision]

def neighbours (q : Rel (ClassOf E)) (vis : ClassOf (ClassOf E)) :=
  adjacency q (colourGroups vis (localByClasses q (Circle (visualFre vis))))

theorem colourOrder (p : Rel E) :
    colourGraph mode c p five = neighbours (rawEdge mode c p) (visual mode c five p) := by
  change adjacency (highEdge mode c p)
    (colours (highEdge mode c p) (visualByQuality mode c five p)) = _
  rw [colourClasses,comparisonOfQualities]
  rfl

theorem translateLaw (p : Rel E) :
    dim 3 (colourGraph mode c p five) ↔ expressionFive mode c p five dim := by
  rw [colourOrder]
  constructor
  · exact fun h => ⟨_,_,h,rfl,rfl⟩
  · rintro ⟨q,v,h,rfl,rfl⟩
    exact h

theorem factorsThroughSimilarity {p q : Rel E} (same : Ae p = Ae q) :
    expressionFive mode c p five dim ↔ expressionFive mode c q five dim := by
  have edge : highEdge mode c p = highEdge mode c q := by
    unfold highEdge Qry
    rw [same]
  rw [comparisonOfQualities,comparisonOfQualities] at edge
  rw [← translateLaw,← translateLaw,colourOrder,colourOrder]
  unfold visual
  rw [edge]

theorem earlierInTime (p : Rel E) (acyclic : ∀ x, ¬ Chain p x x) :
    (∀ x y z, Chain p x y → Chain p y z → Chain p x z) ∧
      ∀ x y, Chain p x y → ¬ Chain p y x :=
  ⟨fun _ _ _ a b => Chain.join a b,(noLoop p).mp acyclic⟩

-- §120. The existence of a gap is a separate claim about Er.
def seriesOn (before : Rel E) :=
  (∀ x y z, before x y → before y z → before x z) ∧
  (∀ x, ¬ before x x) ∧
  (∀ x y, x ≠ y → before x y ∨ before y x)

theorem provisionalOrder (p : Rel E) (acyclic : ∀ x, ¬ Chain p x x)
    (gap : ∃ x y, x ≠ y ∧ ¬ Chain p x y ∧ ¬ Chain p y x) :
    (∀ x y z, Chain p x y → Chain p y z → Chain p x z) ∧
    (∀ x y, Chain p x y → ¬ Chain p y x) ∧ ¬ seriesOn (Chain p) := by
  obtain ⟨trans,asym⟩ := earlierInTime p acyclic
  refine ⟨trans,asym,?_⟩
  obtain ⟨x,y,ne,noForward,noBack⟩ := gap
  exact fun order => (order.2.2 x y ne).elim noForward noBack

theorem reversedTime (p : Rel E) {x y : E} (h : Chain p x y) :
    Chain (converse p) y x := by
  induction h with
  | one e => exact .one e
  | join _ _ l r => exact .join r l

theorem sameLawDifferentTime (p : Rel E) (acyclic : ∀ x, ¬ Chain p x x)
    {x y : E} (e : p x y) :
    (expressionFive mode c p five dim ↔ expressionFive mode c (converse p) five dim) ∧
    Chain p x y ∧ ¬ Chain (converse p) x y := by
  have link : Chain p x y := .one e
  have different := (earlierInTime p acyclic).2 x y link
  exact ⟨factorsThroughSimilarity mode c five dim (sameAeConverse p),link,
    fun h => different (reversedTime (converse p) h)⟩

def placesTime {T : Type} [LT T] (p : Rel E) (time : E → T) :=
  ∀ x y, Chain p x y → time x < time y

theorem timePlacement {T : Type} [LT T] (strict : ∀ t u : T, t < u → ¬ u < t) (p : Rel E)
    (time : E → T) (places : placesTime p time) :
    (∀ x, ¬ Chain p x x) ∧ ∀ x y, Chain p x y → ¬ Chain p y x := by
  have ac : ∀ x, ¬ Chain p x x := fun x e => strict _ _ (places x x e) (places x x e)
  exact ⟨ac,(earlierInTime p ac).2⟩

theorem fixedCoordinates {T : Type} [LT T] (strict : ∀ t u : T, t < u → ¬ u < t) (p : Rel E)
    (time : E → T) (places : placesTime p time) {x y : E} (e : p x y) :
    (expressionFive mode c p five dim ↔ expressionFive mode c (converse p) five dim) ∧
    ¬ placesTime (converse p) time := by
  obtain ⟨h,k,_⟩ := sameLawDifferentTime mode c five dim p (timePlacement strict p time places).1 e
  exact ⟨h,fun other => strict _ _ (places x y k) (other y x (reversedTime p k))⟩

theorem singleSensation (p : Rel E) {x : E} {s : ClassOf (ClassOf E)}
    (h : positions (visual mode c five p) s) {a b : ClassOf E}
    (sa : s a) (sb : s b) (ax : a x) (bx : b x) : a = b := by
  rw [← positionClasses] at h
  obtain ⟨_,_,ring,rfl⟩ := h
  rcases (ring.paired _ _ sa.1 sb.1).2.2 with eq|exclusive
  · exact eq
  · exact False.elim (exclusive x ax bx)

theorem oneSight (p : Rel E) {x : E} {s t : ClassOf (ClassOf E)}
    (hs : positions (visualByQuality mode c five p) s)
    (ht : positions (visual mode c five p) t)
    {a b : ClassOf E} (sa : s a) (ta : t a) (tb : t b) (ax : a x) (bx : b x) :
    s = t ∧ a = b :=
  ⟨onePosition mode c five p hs ht sa ta,singleSensation mode c five p ht ta tb ax bx⟩

theorem angleAtAssignedRays (p : Rel E) (X Y : ClassOf (ClassOf E))
    {Angle : Type} (small : Angle → Prop) (u v : Angle)
    (test : nearSeats (highEdge mode c p) (visualByQuality mode c five p) X Y ↔ small u)
    (constant : u = v) :
    (nearSeats (rawEdge mode c p) (visual mode c five p) X Y ↔ small v) ∧
    (small u ↔ small v) := by
  rw [visualField] at test
  subst v
  exact ⟨test,Iff.rfl⟩

theorem identifyingTheBasis (p : Rel E) (fund : ClassOf (Rel E))
    (unique : Describes (fun s => fund s ∧ expressionFive mode c s five dim) p) :
    ∀ q, fund q → Ae q = Ae p → q = p := by
  intro q h eq
  exact unique.2 q ⟨h,(factorsThroughSimilarity mode c five dim eq).mpr unique.1.2⟩

theorem reversalTest (p : Rel E) (fund : ClassOf (Rel E))
    (asym : ∃ x y, p x y ∧ ¬ p y x)
    (back : fund (converse p)) :
    ¬ Describes (fun s => fund s ∧ expressionFive mode c s five dim) p := by
  intro unique
  have eq := identifyingTheBasis mode c five dim p fund unique _
    back (sameAeConverse p).symm
  obtain ⟨x,y,h,k⟩ := asym
  exact k (Eq.mpr (congrFun (congrFun eq x) y) h)

section Reduction

variable {X T : Type}

def conditionalList (test result : T → Prop) := ∀ t, test t → result t

theorem vacantConditions {test : T → Prop} (result : T → Prop)
    (none : ∀ t, ¬ test t) : conditionalList test result :=
  fun t h => (none t h).elim

theorem burntMatch {test : T → Prop} (result : T → Prop)
    (none : ∀ t, ¬ test t) {soluble : Prop}
    (d : soluble ↔ conditionalList test result) : soluble :=
  d.mpr (vacantConditions result none)

def trial (test result : T → Prop) (property : Prop) :=
  ∀ t, test t → (property ↔ result t)

theorem opposedTests (test result : T → Prop) (property : Prop) :
    trial test result property ↔
    (∀ t, test t → result t → property) ∧
    (∀ t, test t → ¬ result t → ¬ property) := by
  constructor
  · exact fun h => ⟨fun t a => (h t a).mpr,fun t a n p => n ((h t a).mp p)⟩
  · rintro ⟨positive,negative⟩ t a
    exact ⟨fun p => Classical.byContradiction (fun n => negative t a n p),positive t a⟩

theorem undetermined {test : T → Prop} (result : T → Prop) (none : ∀ t, ¬ test t) :
    trial test result True ∧ trial test result False :=
  ⟨vacantConditions (fun t => True ↔ result t) none,
   vacantConditions (fun t => False ↔ result t) none⟩

theorem transferResult {test result : T → Prop} {sample matchSoluble : Prop}
    (h : trial test result sample) (sameSubstanceLaw : sample ↔ matchSoluble)
    {t : T} (a : test t) (n : ¬ result t) : ¬ matchSoluble :=
  fun p => ((opposedTests _ _ _).mp h).2 t a n (sameSubstanceLaw.mpr p)

def bilateral (a b p : X → Prop) := ∀ x, a x → (p x ↔ b x)

theorem twoMethods {a b c d p : X → Prop}
    (h : bilateral a b p) (k : bilateral c d p) :
    ∀ x, a x → c x → (b x ↔ d x) :=
  fun x u v => (h x u).symm.trans (k x v)

theorem commonPredicate (a b c d : X → Prop) :
    (∃ p, bilateral a b p ∧ bilateral c d p) ↔
    ∀ x, a x → c x → (b x ↔ d x) := by
  constructor
  · rintro ⟨_,h,k⟩
    exact twoMethods h k
  · intro compat
    refine ⟨fun x => (a x ∧ b x) ∨ (c x ∧ d x),?_,?_⟩
    · exact fun x u => ⟨fun t => t.elim And.right
        (fun q => (compat x u q.1).mpr q.2),fun y => Or.inl ⟨u,y⟩⟩
    · exact fun x v => ⟨fun t => t.elim
        (fun q => (compat x q.1 v).mp q.2) And.right,fun y => Or.inr ⟨v,y⟩⟩


theorem provisionalDefinitions (a b : X → Prop) :
    bilateral a b (fun x => a x ∧ b x) ∧ bilateral a b (fun x => ¬ a x ∨ b x) ∧
    ∀ x, ¬ a x → ¬ (a x ∧ b x) ∧ (¬ a x ∨ b x) :=
  ⟨fun _ h => ⟨And.right,fun k => ⟨h,k⟩⟩,fun _ h => ⟨fun e => e.resolve_left
    (fun m => m h),Or.inr⟩,fun _ h => ⟨fun t => h t.1,Or.inl h⟩⟩

def reductions (u v p : X → Prop) :=
  (∀ x, u x → p x) ∧ ∀ x, v x → ¬ p x

theorem factualContent (u v : X → Prop) :
    (∃ p, reductions u v p) ↔ ∀ x, ¬ (u x ∧ v x) := by
  constructor
  · rintro ⟨_,h,k⟩ x ⟨s,t⟩
    exact k x t (h x s)
  · exact fun h => ⟨u,fun _ s => s,fun x t s => h x ⟨s,t⟩⟩

theorem determinedRange {u v : X → Prop} (valid : ∃ p, reductions u v p) (x : X) :
    (u x ∨ v x) ↔ ∀ p q, reductions u v p → reductions u v q → (p x ↔ q x) := by
  constructor
  · intro h p q hp hq
    rcases h with a|a
    · exact ⟨fun _ => hq.1 x a,fun _ => hp.1 x a⟩
    · exact ⟨fun y => (hp.2 x a y).elim,fun y => (hq.2 x a y).elim⟩
  · intro all
    have h := (factualContent u v).mp valid
    have t := all u (fun z => ¬ v z) ⟨fun _ s => s,fun y b a => h y ⟨a,b⟩⟩
      ⟨fun y a b => h y ⟨a,b⟩,fun _ b n => n b⟩
    exact (Classical.em (v x)).elim Or.inr (fun m => Or.inl (t.mpr m))

theorem supplement {u v w z p q : X → Prop} (a : ∀ x, u x → w x)
    (b : ∀ x, v x → z x) (h : reductions u v p) (k : reductions w z q) :
    ∀ x, (u x ∨ v x) → (p x ↔ q x) :=
  fun x t => (determinedRange ⟨p,h⟩ x).mp t p q h
    ⟨fun y s => k.1 y (a y s),fun y s => k.2 y (b y s)⟩

theorem completeReduction {u v p : X → Prop} (h : reductions u v p)
    (all : ∀ x, u x ∨ v x) (context : (X → Prop) → Prop) : context p ↔ context u := by
  have t := (factualContent u v).mp ⟨p,h⟩
  have k : reductions u v u := ⟨fun _ s => s,fun x b a => t x ⟨a,b⟩⟩
  have e : p = u := funext fun x => propext
    ((determinedRange ⟨p,h⟩ x).mp (all x) p u h k)
  rw [e]

theorem unconditional {a b p : X → Prop} (h : bilateral a b p)
    (every : ∀ x, a x) : p = b :=
  funext fun x => propext (h x (every x))

theorem colourElimination (context : (Rel E → Prop) → Prop) :
    context (fun r => dim 3 (colourGraph mode c r five)) ↔
    context (fun r => expressionFive mode c r five dim) := by
  let u := fun r => expressionFive mode c r five dim
  have h : reductions u (fun r => ¬ u r)
      (fun r => dim 3 (colourGraph mode c r five)) :=
    ⟨fun r => (translateLaw mode c five dim r).mpr,
     fun r m t => m ((translateLaw mode c five dim r).mp t)⟩
  exact completeReduction h (fun r => Classical.em (u r)) context

theorem noObservers {condition : X → T → Prop} (perception : X → T → Prop)
    (vacant : ∀ x t, ¬ condition x t) {table : Prop} (empty : ¬ table) :
    (∀ x, conditionalList (condition x) (perception x)) ∧
    ¬ (table ↔ ∀ x, conditionalList (condition x) (perception x)) := by
  have h := fun x => vacantConditions (perception x) (vacant x)
  exact ⟨h,fun eq => empty (eq.mpr h)⟩

end Reduction

end Synthesis.Carnap
