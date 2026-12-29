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
  have k : Chain p x y := .one e
  exact ⟨factorsThroughSimilarity mode c five dim (sameAeConverse p),
    fun other => strict _ _ (places x y k) (other y x (reversedTime p k))⟩

theorem singleSensation (p : Rel E) {x : E} {s : ClassOf (ClassOf E)}
    (h : positions (visual mode c five p) s) {a b : ClassOf E}
    (sa : s a) (sb : s b) (ax : a x) (bx : b x) : a = b := by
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

section World
variable {T Space Ray Angle : Type} [LT T] {p : Rel E}

/-- The parameter for continuity belongs to the interpretation of §125's
coordinate space. Rays are half-lines, with origin and inclination to the
negative time direction. Only rays actually assigned figure here. -/
structure Views (p : Rel E) (T Space Ray Angle : Type) [LT T] where
  continuous : (T → Space) → Prop
  eye : T → Space
  continuousPath : continuous eye
  time : E → T
  order : placesTime p time
  unique : ∀ x y, (time x,eye (time x)) = (time y,eye (time y)) → x = y
  origin : Ray → T × Space
  angle : Ray → Angle
  gamma : Angle
  given : E → ClassOf E → Ray → Prop
  fromEye : ∀ x a r, given x a r → origin r = (time x,eye (time x))
  inclination : ∀ x a r, given x a r → angle r = gamma
  carries : Ray → (T × Space) → Prop
  spot : E → ClassOf E → Ray → (T × Space)
  onRay : ∀ x a r, given x a r → carries r (spot x a r)

variable (v : Views p T Space Ray Angle)

theorem pointsOfView (strict : ∀ t u : T, t < u → ¬ u < t) {x y : E} :
    (v.time x = v.time y ↔ x = y) ∧ (Chain p x y → v.time x ≠ v.time y ∧ ¬Chain p y x) := by
  constructor
  · exact ⟨fun h => v.unique x y (congrArg (fun t => (t,v.eye t)) h),congrArg v.time⟩
  · intro h
    have back := (timePlacement strict p v.time v.order).2 x y h
    exact ⟨fun eq => back ((v.unique x y (congrArg (fun t => (t,v.eye t)) eq)) ▸ h),back⟩

theorem assignedOrigins (strict : ∀ t u : T, t < u → ¬ u < t)
    {x y : E} {a b : ClassOf E} {r s : Ray} (first : v.given x a r)
    (second : v.given y b s) :
    v.angle r = v.angle s ∧ (v.origin r = v.origin s ↔ x = y) ∧
    (Chain p x y → r ≠ s) := by
  have orig : v.origin r = v.origin s ↔ x = y := by
    rw [v.fromEye x a r first,v.fromEye y b s second]
    exact ⟨v.unique x y,fun h => h ▸ rfl⟩
  exact ⟨(v.inclination _ _ _ first).trans (v.inclination _ _ _ second).symm,orig,
    fun h eq => ((pointsOfView v strict).2 h).1 (congrArg v.time
      (orig.mp (congrArg v.origin eq)))⟩

def seenSpot (q : T × Space) :=
  ∃ x a r, v.given x a r ∧ v.spot x a r = q

theorem seenColour {x : E} {r : Ray} {a b : ClassOf E}
    {X Y K : ClassOf (ClassOf E)} (hs : positions (visualByQuality mode c five p) X)
    (ht : positions (visual mode c five p) Y) (sa : X a) (ta : Y a) (tb : Y b)
    (ax : a x) (bx : b x) (ray : v.given x a r)
    (paint : (T × Space) → ClassOf (ClassOf E))
    (atPoint : paint (v.spot x a r) = K)
    (colour : colours (highEdge mode c p) (visualByQuality mode c five p) K) (ka : K a) :
    X = Y ∧ v.given x b r ∧ colours (rawEdge mode c p) (visual mode c five p) K ∧
    K b ∧ paint (v.spot x b r) = K ∧ v.carries r (v.spot x b r) ∧ seenSpot v (v.spot x b r) := by
  obtain ⟨eq1,eq2⟩ := oneSight mode c five p hs ht sa ta tb ax bx
  rw [colourClasses] at colour
  subst b
  exact ⟨eq1,ray,colour,ka,atPoint,v.onRay _ _ _ ray,x,a,r,ray,rfl⟩

variable (inside : (T × Space) → (T × Space) → (T × Space) → Prop)

def inFront (q : T × Space) :=
  ∃ x a r, v.given x a r ∧ inside (v.origin r) q (v.spot x a r)

def admissible (hidden : (T × Space) → Prop) :=
  ∀ q, hidden q → ¬ inFront v inside q

theorem openSegment {hidden : (T × Space) → Prop} (h : admissible v inside hidden)
    (q : T × Space) :
    admissible v inside (fun u => hidden u ∨ u = q) ↔ ¬ inFront v inside q := by
  constructor
  · exact fun a => a q (Or.inr rfl)
  · rintro free u (hu|rfl)
    · exact h u hu
    · exact free

variable {hidden : (T × Space) → Prop}

def covered (hidden : (T × Space) → Prop) (w : T → Space) :=
  ∀ t, seenSpot v (t,w t) ∨ hidden (t,w t)

theorem missingPart (w : T → Space) (all : covered v hidden w)
    (openView : admissible v inside hidden) (t : T) :
    (¬seenSpot v (t,w t) → hidden (t,w t) ∧ ¬inFront v inside (t,w t)) ∧
    (inFront v inside (t,w t) → seenSpot v (t,w t)) := by
  constructor
  · intro n
    have u := (all t).resolve_left n
    exact ⟨u,openView _ u⟩
  · exact fun h => (all t).resolve_right (fun u => openView _ u h)

theorem lineColours {F : Type} (w : T → Space) (all : covered v hidden w)
    (openView : admissible v inside hidden) (colour : T × Space → F)
    (constant : ∀ t u, colour (t,w t) = colour (u,w u)) {t u : T}
    (seen : seenSpot v (t,w t)) (miss : ¬ seenSpot v (u,w u)) :
    t ≠ u ∧ hidden (u,w u) ∧ ¬inFront v inside (u,w u) ∧
      colour (u,w u) = colour (t,w t) := by
  obtain ⟨unseen,free⟩ := (missingPart v inside w all openView u).1 miss
  exact ⟨fun e => miss (e ▸ seen),unseen,free,constant u t⟩

theorem colourAlongLine (w : T → Space) (all : covered v hidden w)
    (openView : admissible v inside hidden) (paint : T × Space → ClassOf (ClassOf E))
    (constant : ∀ t u, paint (t,w t) = paint (u,w u)) {t u : T} {x : E} {a : ClassOf E}
    {r : Ray} {K : ClassOf (ClassOf E)} (ray : v.given x a r)
    (source : v.spot x a r = (t,w t)) (atPoint : paint (v.spot x a r) = K)
    (colour : colours (highEdge mode c p) (visualByQuality mode c five p) K) (ka : K a)
    (miss : ¬ seenSpot v (u,w u)) :
    t ≠ u ∧ hidden (u,w u) ∧ ¬inFront v inside (u,w u) ∧ paint (u,w u) = K ∧
    colours (rawEdge mode c p) (visual mode c five p) K ∧ K a := by
  have seen : seenSpot v (t,w t) := ⟨x,a,r,ray,source⟩
  obtain ⟨ne,h,k,eq⟩ := lineColours v inside w all openView paint constant seen miss
  rw [source] at atPoint
  rw [colourClasses] at colour
  exact ⟨ne,h,k,eq.trans atPoint,colour,ka⟩

def traces (L : (T → Space) → Prop) (q : T × Space) :=
  ∃ w, L w ∧ w q.1 = q.2

def fill (L : (T → Space) → Prop) (q : T × Space) :=
  traces L q ∧ ¬seenSpot v q

theorem leastFill (L : (T → Space) → Prop) :
    (∀ w, L w → covered v (fill v L) w) ∧
      ∀ U, (∀ w, L w → covered v U w) → ∀ q, fill v L q → U q := by
  constructor
  · intro w hw t
    exact (Classical.em (seenSpot v (t,w t))).imp_right fun n => ⟨⟨w,hw,rfl⟩,n⟩
  · rintro U all ⟨t,x⟩ ⟨⟨w,hw,e⟩,n⟩
    change w t = x at e
    subst x
    exact (all w hw t).resolve_left n

def pointCheck (L : (T → Space) → Prop) :=
  ∀ w, L w → ∀ t, ¬seenSpot v (t,w t) →
    admissible v inside (fun q => False ∨ q = (t,w t))

theorem compatibleFill (L : (T → Space) → Prop) :
    admissible v inside (fill v L) ↔ pointCheck v inside L := by
  have single := openSegment v inside (hidden := fun _ => False) (fun _ h => h.elim)
  constructor
  · intro h w hw t m
    exact (single _).mpr ((missingPart v inside w ((leastFill v L).1 w hw) h t).1 m).2
  · rintro checks ⟨t,x⟩ ⟨⟨w,hw,e⟩,n⟩
    change w t = x at e
    subst x
    exact (single _).mp (checks w hw t n)

variable (dim : ((T × Space) → Prop) → Prop)

theorem completeLines (L : (T → Space) → Prop)
    (area : dim (fill v L)) (check : pointCheck v inside L)
    (cont : ∀ w, L w → v.continuous w) :
    dim (fill v L) ∧ admissible v inside (fill v L) ∧
      ∀ q, seenSpot v q → traces L q →
        ∃ w, L w ∧ (v.continuous w ∧ covered v (fill v L) w) ∧ w q.1 = q.2 := by
  refine ⟨area,(compatibleFill v inside L).mpr check,?_⟩
  rintro q _ ⟨w,hw,e⟩
  exact ⟨w,hw,⟨cont w hw,(leastFill v L).1 w hw⟩,e⟩

def places (s : Space) := ∃ t, seenSpot v (t,s)
def stationary (w : T → Space) := ∃ s, places v s ∧ w = fun _ => s

theorem parallelBundle (straight : ∀ s, v.continuous (fun _ => s))
    (area : dim (fill v (stationary v)))
    (free : ∀ s, places v s → ∀ t, ¬seenSpot v (t,s) → ¬inFront v inside (t,s)) :
    admissible v inside (fill v (stationary v)) ∧ dim (fill v (stationary v)) ∧
    (∀ s, places v s → v.continuous (fun _ => s) ∧ covered v (fill v (stationary v)) (fun _ => s)) ∧
    ∀ t s, (seenSpot v (t,s) ∨ fill v (stationary v) (t,s)) ↔ places v s := by
  have check : pointCheck v inside (stationary v) := by
    rintro _ ⟨s,hs,rfl⟩ t m
    exact (openSegment v inside (hidden := fun _ => False) (fun _ h => h.elim) _).mpr (free s hs t m)
  obtain ⟨d,ok,lines⟩ := completeLines v inside dim (stationary v) area check
    (by rintro _ ⟨s,_,rfl⟩; exact straight s)
  have all : ∀ s, places v s → v.continuous (fun _ => s) ∧
      covered v (fill v (stationary v)) (fun _ => s) := by
    intro s hs
    obtain ⟨t,h⟩ := hs
    obtain ⟨_,⟨x,_,rfl⟩,k,e⟩ := lines (t,s) h ⟨_,⟨s,⟨t,h⟩,rfl⟩,rfl⟩
    change x = s at e
    exact e ▸ k
  refine ⟨ok,d,all,fun t s => ⟨?_,fun hs => (all s hs).2 t⟩⟩
  rintro (h|⟨⟨_,⟨x,hx,rfl⟩,e⟩,_⟩)
  · exact ⟨t,h⟩
  · change x = s at e
    exact e ▸ hx

theorem parallelColour {F : Type} (p : T × Space → F) (f : Space → F)
    (ok : admissible v inside (fill v (stationary v)))
    {u : T} {s : Space} (hs : places v s) (miss : ¬seenSpot v (u,s))
    (fit : ∀ t, seenSpot v (t,s) → p (t,s) = f s)
    (fixed : ∀ t r, p (t,s) = p (r,s)) :
    fill v (stationary v) (u,s) ∧ ¬inFront v inside (u,s) ∧ p (u,s) = f s := by
  have c := (leastFill v (stationary v)).1 (fun _ => s) ⟨s,hs,rfl⟩
  obtain ⟨t,h⟩ := hs
  obtain ⟨_,a,b,e⟩ := lineColours v inside (fun _ => s) c ok p fixed h miss
  exact ⟨a,b,e.trans (fit t h)⟩

-- Aufbau §126(6–11). Move along the same assigned rays.
structure Choice (v : Views p T Space Ray Angle) where
  point : E → ClassOf E → Ray → T × Space
  along : ∀ x a r, v.given x a r → v.carries r (point x a r)
  curves : (T → Space) → Prop
  cont : ∀ w, curves w → v.continuous w

def placed (z : Choice v) : Views p T Space Ray Angle :=
  { v with spot := z.point, onRay := z.along }

theorem moveAlongRay (z : Choice v) (strict : ∀ t u : T, t < u → ¬ u < t)
    {x y : E} {a b : ClassOf E} {r s : Ray} (first : v.given x a r)
    (second : v.given y b s) :
    v.carries r (z.point x a r) ∧ seenSpot (placed v z) (z.point x a r) ∧
    v.angle r = v.angle s ∧ (v.origin r = v.origin s ↔ x = y) ∧ (Chain p x y → r ≠ s) :=
  ⟨z.along x a r first,⟨x,a,r,first,rfl⟩,assignedOrigins v strict first second⟩

def permits (z : Choice v) :=
  dim (fill (placed v z) z.curves) ∧ pointCheck (placed v z) inside z.curves

theorem hiddenRecomputed (z : Choice v) :
    permits v inside dim z ↔
    dim (fill (placed v z) z.curves) ∧ admissible (placed v z) inside (fill (placed v z) z.curves) :=
  and_congr Iff.rfl (compatibleFill (placed v z) inside z.curves).symm

theorem obstructedAfterMove (z : Choice v) {w : T → Space} (hw : z.curves w)
    (t : T) (miss : ¬seenSpot (placed v z) (t,w t))
    {x : E} {a : ClassOf E} {r : Ray} (assigned : v.given x a r)
    (blocks : inside (v.origin r) (t,w t) (z.point x a r)) :
    ¬permits v inside dim z := by
  intro ok
  have h := ((hiddenRecomputed v inside dim z).mp ok).2
  exact h (t,w t) ⟨⟨w,hw,rfl⟩,miss⟩ ⟨x,a,r,assigned,blocks⟩

def linkedAt (z : Choice v) (x : E) (a : ClassOf E) (r : Ray) :=
  v.given x a r ∧ traces z.curves (z.point x a r)

theorem movingPoint (z : Choice v) (ok : permits v inside dim z)
    {x : E} {a : ClassOf E} {r : Ray} (joined : linkedAt v z x a r) :
    ∃ w, z.curves w ∧ v.continuous w ∧
      (∀ t, seenSpot (placed v z) (t,w t) ∨
        fill (placed v z) z.curves (t,w t) ∧ ¬inFront (placed v z) inside (t,w t)) ∧
      w (z.point x a r).1 = (z.point x a r).2 := by
  obtain ⟨_,free,paths⟩ := completeLines (placed v z) inside dim z.curves ok.1 ok.2 z.cont
  obtain ⟨w,hw,⟨cont,cover⟩,atPoint⟩ := paths _ ⟨x,a,r,joined.1,rfl⟩ joined.2
  exact ⟨w,hw,cont,fun t => (cover t).imp_right (fun h => ⟨h,free _ h⟩),atPoint⟩

-- Inclusion of attained requirements, without a numerical utility.
inductive Aim where
  | colour | bend | inclination | proximity | parallelism

structure Survey (v : Views p T Space Ray Angle) where
  Test : Aim → Type
  meets : ∀ i, Test i → Choice v → Prop

def retains (b : Survey v) (z y : Choice v) :=
  (∀ x a r, linkedAt v z x a r → linkedAt v y x a r) ∧
    ∀ i j, b.meets i j z → b.meets i j y

def improves (b : Survey v) (y z : Choice v) :=
  retains v b z y ∧ ¬retains v b y z

theorem retentionChain (b : Survey v) {x y z : Choice v}
    (xy : retains v b x y) (yz : retains v b y z) : retains v b x z :=
  ⟨fun i j k h => yz.1 i j k (xy.1 i j k h),fun i j h => yz.2 i j (xy.2 i j h)⟩

theorem noTradeOff (b : Survey v) {x y : Choice v} (i j : Aim)
    (p : b.Test i) (q : b.Test j)
    (left : b.meets i p x) (loss : ¬b.meets i p y)
    (right : b.meets j q y) (cost : ¬b.meets j q x) :
    ¬improves v b x y ∧ ¬improves v b y x :=
  ⟨fun h => cost (h.1.2 j q right),fun h => loss (h.1.2 i p left)⟩

theorem keepImprovements (b : Survey v) (z : Choice v) (ok : permits v inside dim z)
    (ls : List (Choice v)) :
    ∃ y, y ∈ z::ls ∧ permits v inside dim y ∧ retains v b z y ∧
      ∀ x ∈ ls, permits v inside dim x → ¬improves v b x y := by
  have refl : ∀ y, retains v b y y :=
    fun _ => ⟨fun _ _ _ h => h,fun _ _ h => h⟩
  induction ls with
  | nil => exact ⟨z,by simp,ok,refl _,by simp⟩
  | cons a l ih =>
    obtain ⟨y,mem,fit,old,maximal⟩ := ih
    by_cases yes : permits v inside dim a ∧ improves v b a y
    · refine ⟨a,by simp,yes.1,retentionChain v b old yes.2.1,?_⟩
      intro x hx hx' better
      rcases List.mem_cons.mp hx with rfl|m
      · exact better.2 (refl _)
      · exact maximal x m hx' ⟨retentionChain v b yes.2.1 better.1,
          fun h => better.2 (retentionChain v b h yes.2.1)⟩
    · refine ⟨y,?_,fit,old,?_⟩
      · simp only [List.mem_cons] at mem ⊢
        exact mem.imp_right Or.inr
      intro x hx hp hi
      rcases List.mem_cons.mp hx with rfl|m
      · exact yes ⟨hp,hi⟩
      · exact maximal x m hp hi

theorem coverageAfterRevision (b : Survey v) (z : Choice v) (ok : permits v inside dim z)
    (ls : List (Choice v)) :
    ∃ y, y ∈ z::ls ∧ permits v inside dim y ∧
      (∀ x ∈ ls, permits v inside dim x → ¬improves v b x y) ∧
      ∀ x a r, linkedAt v z x a r → ∃ w, y.curves w ∧
        v.continuous w ∧ (∀ t, seenSpot (placed v y) (t,w t) ∨
          fill (placed v y) y.curves (t,w t) ∧ ¬inFront (placed v y) inside (t,w t)) ∧
        w (y.point x a r).1 = (y.point x a r).2 := by
  obtain ⟨y,mem,g,h,k⟩ := keepImprovements v inside dim b z ok ls
  exact ⟨y,mem,g,k,fun x a r j => movingPoint v inside dim y g (h.1 x a r j)⟩

-- Along a common line or through finitely many meetings of lines.
inductive Journey (L : (T → Space) → Prop) : T × Space → T × Space → Prop where
  | same (x) : Journey L x x
  | more {x y t} {w : T → Space} : Journey L x y → L w →
      w y.1 = y.2 → Journey L x (t, w t)

variable {L : (T → Space) → Prop}
theorem joinedPaths {x y z : T × Space}
    (a : Journey L x y) (b : Journey L y z) : Journey L x z := by
  induction b with
  | same => exact a
  | more _ hw atY ih => exact .more ih hw atY

theorem lineBack {x y : T × Space} (a : Journey L x y) : Journey L y x := by
  induction a with
  | same => exact .same _
  | @more y t w _ hw atY ih =>
    have back : Journey L (t,w t) (y.1,w y.1) := .more (.same _) hw rfl
    rw [atY] at back
    exact joinedPaths back ih

def steady {F : Type} (p : T × Space → F) (L : (T → Space) → Prop) :=
  ∀ w, L w → ∀ t u, p (t,w t) = p (u,w u)

theorem oneColourOnJourney {F : Type} {paint : T × Space → F}
    (fixed : steady paint L) {x y : T × Space} (walk : Journey L x y) :
    paint x = paint y := by
  induction walk with
  | same => rfl
  | @more y t w _ h atY ih =>
    have step := fixed w h y.1 t
    rw [atY] at step
    exact ih.trans step

theorem constantAssignment {F : Type} (z : Choice v) (observed : T × Space → F)
    (anchor : ∀ w, z.curves w → ∃ t, seenSpot (placed v z) (t,w t)) :
    (∃ paint, steady paint z.curves ∧
      ∀ x, seenSpot (placed v z) x → paint x = observed x) ↔
    ∀ x y, seenSpot (placed v z) x → seenSpot (placed v z) y →
      Journey z.curves x y → observed x = observed y := by
  constructor
  · rintro ⟨p,f,g⟩ x y hx hy walk
    rw [←g x hx,←g y hy]
    exact oneColourOnJourney f walk
  · intro same
    let _ := Classical.propDecidable
    let S := seenSpot (placed v z)
    let R := Journey z.curves
    let choose := fun x => if h : ∃ y, S y ∧ R x y then Classical.choose h else x
    have good : ∀ x, (∃ y, S y ∧ R x y) → S (choose x) ∧ R x (choose x) := by
      intro x h
      simp only [choose,dif_pos h]
      exact Classical.choose_spec h
    have onLine : ∀ w, z.curves w → ∀ t, S (choose (t,w t)) ∧ R (t,w t) (choose (t,w t)) := by
      intro w hw t
      obtain ⟨u,g⟩ := anchor w hw
      exact good _ ⟨(u,w u),g,Journey.more (.same _) hw rfl⟩
    refine ⟨fun x => observed (choose x),?_,?_⟩
    · intro w hw t u
      obtain ⟨a,b⟩ := onLine w hw t
      obtain ⟨c,d⟩ := onLine w hw u
      exact same _ _ a c (joinedPaths (lineBack b) (joinedPaths (.more (.same _) hw rfl) d))
    · intro x seen
      obtain ⟨a,b⟩ := good x ⟨x,seen,Journey.same x⟩
      exact same _ _ a seen (lineBack b)

def agreesAlong {F : Type} (z : Choice v) (colour : T × Space → F) :=
  ∀ x y, seenSpot (placed v z) x → seenSpot (placed v z) y →
      Journey z.curves x y → colour x = colour y

def anchored (z : Choice v) :=
  ∀ w, z.curves w → ∃ t, seenSpot (placed v z) (t,w t)

def marksEveryPoint {F : Type} (z : Choice v) (f paint : T × Space → F) :=
  steady paint z.curves ∧ (∀ x, seenSpot (placed v z) x → paint x = f x) ∧
    ∀ w, z.curves w → ∀ t u, seenSpot (placed v z) (t,w t) →
      ¬ seenSpot (placed v z) (u,w u) → fill (placed v z) z.curves (u,w u) ∧
        ¬inFront (placed v z) inside (u,w u) ∧ paint (u,w u) = f (t,w t)

theorem hiddenColour {F : Type} (z : Choice v) (ok : permits v inside dim z)
    (anchor : anchored v z) (f : T × Space → F) :
    (∃ paint, marksEveryPoint v inside z f paint) ↔ agreesAlong v z f := by
  have eq := constantAssignment v z f anchor
  constructor
  · rintro ⟨paint,steadyOn,same,_⟩
    exact eq.mp ⟨paint,steadyOn,same⟩
  · intro hits
    obtain ⟨paint,fixed,same⟩ := eq.mpr hits
    refine ⟨paint,fixed,same,?_⟩
    intro w line t u seen miss
    have cover := (leastFill (placed v z) z.curves).1 w line
    have free := ((hiddenRecomputed v inside dim z).mp ok).2
    obtain ⟨_,slot,front,c⟩ := lineColours (placed v z) inside w cover free paint
      (fixed w line) seen miss
    exact ⟨slot,front,c.trans (same _ seen)⟩

theorem fixedOnFill {F : Type} (z : Choice v) (anchor : anchored v z)
    (f a b : T × Space → F)
    (left : marksEveryPoint v inside z f a) (right : marksEveryPoint v inside z f b) :
    ∀ x, fill (placed v z) z.curves x → a x = b x := by
  rintro ⟨u,s⟩ ⟨⟨w,line,h⟩,miss⟩
  change w u = s at h
  subst s
  obtain ⟨t,seen⟩ := anchor w line
  exact (left.2.2 w line t u seen miss).2.2.trans
    (right.2.2 w line t u seen miss).2.2.symm

def colourTest (b : Survey v) {F : Type} (f : Choice v → T × Space → F)
    (test : b.Test .colour) :=
  ∀ z, b.meets .colour test z ↔ ∃ paint, marksEveryPoint v inside z (f z) paint

theorem retainSteady {F : Type} (b : Survey v) (f : Choice v → T × Space → F)
    (test : b.Test .colour) (meaning : colourTest v inside b f test)
    (z : Choice v) (ok : permits v inside dim z) (anchor : anchored v z)
    (same : agreesAlong v z (f z)) (ls : List (Choice v)) :
    ∃ y ∈ z::ls, permits v inside dim y ∧
      (∀ x ∈ ls, permits v inside dim x → ¬improves v b x y) ∧
      (∃ paint, marksEveryPoint v inside y (f y) paint) ∧
      ∀ x a r, linkedAt v z x a r → linkedAt v y x a r := by
  obtain ⟨y,m,hy,inc,best⟩ := keepImprovements v inside dim b z ok ls
  have h := (meaning z).mpr ((hiddenColour v inside dim z ok anchor (f z)).mpr same)
  exact ⟨y,m,hy,best,(meaning y).mp (inc.2 _ _ h),inc.1⟩

theorem opposedRequirements {F : Type} (b : Survey v) (f : Choice v → T × Space → F)
    (test : b.Test .colour) (meaning : colourTest v inside b f test)
    (x y : Choice v) (hx : permits v inside dim x) (hy : permits v inside dim y)
    (ax : anchored v x) (ay : anchored v y)
    (same : agreesAlong v x (f x)) (diff : ¬agreesAlong v y (f y))
    (i : Aim) (j : b.Test i) (gain : b.meets i j y) (missing : ¬b.meets i j x) :
    ¬improves v b x y ∧ ¬improves v b y x := by
  have a := (meaning x).trans (hiddenColour v inside dim x hx ax (f x))
  have c := (meaning y).trans (hiddenColour v inside dim y hy ay (f y))
  exact noTradeOff v b .colour i test j (a.mpr same) (fun h => diff (c.mp h)) gain missing

theorem bendAndDirection (b : Survey v) (x y : Choice v)
    (curve : b.Test .bend) (angle : b.Test .inclination)
    (straighter : b.meets .bend curve x) (bent : ¬b.meets .bend curve y)
    (upright : b.meets .inclination angle y) (tilted : ¬b.meets .inclination angle x) :
    (∀ z ∈ [x,y], ¬improves v b z x) ∧ (∀ z ∈ [x,y], ¬improves v b z y) := by
  obtain ⟨a,c⟩ := noTradeOff v b .bend .inclination curve angle straighter bent upright tilted
  have stop : ∀ z, ¬ improves v b z z := fun _ h => h.2 h.1
  constructor <;> intro z hz <;> simp at hz <;> rcases hz with rfl|rfl
  · exact stop _
  · exact c
  · exact a
  · exact stop _

-- §§126, 135. The constant-colour case of temporal completion.
theorem allFillValues {F : Type} (z : Choice v) (ok : permits v inside dim z)
    (anchor : anchored v z) (f : T × Space → F) :
    agreesAlong v z f ↔ ∃ a, marksEveryPoint v inside z f a ∧
      ∀ b, marksEveryPoint v inside z f b →
        ∀ x, fill (placed v z) z.curves x → a x = b x := by
  have h := hiddenColour v inside dim z ok anchor f
  constructor
  · intro eq
    obtain ⟨a,k⟩ := h.mpr eq
    exact ⟨a,k,fun b l => fixedOnFill v inside z anchor f a b k l⟩
  · rintro ⟨a,k,_⟩
    exact h.mp ⟨a,k⟩

theorem temporalCompletion {F : Type} (z : Choice v) (ok : permits v inside dim z)
    (anchor : anchored v z) (f : T × Space → F) (same : agreesAlong v z f)
    (w : T → Space) (line : z.curves w) (t : T)
    (seen : seenSpot (placed v z) (t,w t)) (rest : T → Prop)
    (missing : ∀ u, rest u → ¬seenSpot (placed v z) (u,w u)) :
    ∃ a, marksEveryPoint v inside z f a ∧
      ∀ b, marksEveryPoint v inside z f b → ∀ u, rest u → b (u,w u) = f (t,w t) := by
  obtain ⟨a,h,fixed⟩ := (allFillValues v inside dim z ok anchor f).mp same
  refine ⟨a,h,fun b k u hu => ?_⟩
  obtain ⟨slot,_,c⟩ := h.2.2 w line t u seen (missing u hu)
  exact (fixed b k _ slot).symm.trans c

def addedByAnalogy {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J) (y : F) :=
  good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z) ∧ source i y

theorem correspondingPoints {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J) :
    (∃ y, addedByAnalogy source target rest good openCase i y) ↔
    good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z) ∧ ∃ y, source i y := by
  constructor
  · rintro ⟨y,g,u,r,h,c⟩
    exact ⟨g,u,r,h,y,c⟩
  · rintro ⟨g,u,r,h,y,c⟩
    exact ⟨y,g,u,r,h,c⟩

theorem isolatedAssignment {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J)
    (unique : ∀ y z, source i y → source i z → y = z)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z) ∧ ∃ y, source i y) :
    ∃ y, addedByAnalogy source target rest good openCase i y ∧
      ∀ z, addedByAnalogy source target rest good openCase i z → z = y := by
  obtain ⟨y,k⟩ := (correspondingPoints source target rest good openCase i).mpr ready
  exact ⟨y,k,fun z hz => unique z y hz.2.2.2.2 k.2.2.2.2⟩

-- §144. Only statements already selected as reliable enter both conclusions.
theorem reportedFact {A P : Type} (says reliable acquainted : A → P → Prop)
    (fact : P → Prop) (content : ∀ a p, reliable a p → says a p → fact p)
    (news : ∀ a p, reliable a p → says a p → acquainted a p)
    (p : P) (given : ∃ a, says a p ∧ reliable a p) :
    fact p ∧ ∃ a, acquainted a p ∧ says a p ∧ reliable a p := by
  obtain ⟨a,s,r⟩ := given
  exact ⟨content a p r s,a,news a p r s,s,r⟩

theorem testimonyAtAPoint {A J F : Type} (says reliable acquainted : A → J × F → Prop)
    (source target : J → F → Prop)
    (content : ∀ a p, reliable a p → says a p → source p.1 p.2)
    (news : ∀ a p, reliable a p → says a p → acquainted a p)
    (rest : J → Prop) (good openCase : Prop) (i : J) (y : F)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z))
    (given : ∃ a, says a (i,y) ∧ reliable a (i,y)) :
    addedByAnalogy source target rest good openCase i y ∧
       ∃ a, acquainted a (i,y) ∧ says a (i,y) ∧ reliable a (i,y) := by
  obtain ⟨s,h⟩ := reportedFact says reliable acquainted (fun p => source p.1 p.2)
    content news (i,y) given
  exact ⟨⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2,s⟩,h⟩

-- §126(10–12), §135, §144. A report concerns the source.
-- The colour assigned along the other line must still fit its own seen part.
theorem onlyReportedAddition {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J) (y : F)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z))
    (entry : source i y)
    (single : ∀ d f, source i d → source i f → d = f) :
    ∀ f, addedByAnalogy source target rest good openCase i f ↔ f = y := by
  exact fun f => ⟨fun add => single f y add.2.2.2.2 entry,
    fun eq => ⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2,eq.symm ▸ entry⟩⟩

theorem alongTheOtherLine {F : Type} (z : Choice v) (ok : permits v inside dim z)
    (anchor : anchored v z) (f : T × Space → F) (same : agreesAlong v z f)
    (w : T → Space) (line : z.curves w) (t : T)
    (seen : seenSpot (placed v z) (t,w t)) (rest : T → Prop)
    (missing : ∀ u, rest u → ¬seenSpot (placed v z) (u,w u))
    (i : T) (gap : rest i) (B : F → Prop) (y : F)
    (one : ∀ k, B k ↔ k = y) :
    (∃ a, marksEveryPoint v inside z f a ∧ B (a (i,w i))) ↔ y = f (t,w t) := by
  obtain ⟨a,h,u⟩ := temporalCompletion v inside dim z ok anchor f same w line t seen rest missing
  constructor
  · rintro ⟨b,g,k⟩
    exact ((one _).mp k).symm.trans (u b g i gap)
  · exact fun eq => ⟨a,h,(one _).mpr ((u a h i gap).trans eq.symm)⟩

theorem reportOnTheOtherLine {A F : Type} (says reliable : A → T × F → Prop)
    (source target : T → F → Prop)
    (content : ∀ a p, reliable a p → says a p → source p.1 p.2)
    (rest : T → Prop) (good openCase : Prop) (i : T) (y : F)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ k, ¬ target i k))
    (given : ∃ a, says a (i,y) ∧ reliable a (i,y))
    (single : ∀ d f, source i d → source i f → d = f)
    (z : Choice v) (ok : permits v inside dim z) (anchor : anchored v z)
    (f : T × Space → F) (same : agreesAlong v z f) (w : T → Space) (line : z.curves w)
    (t : T) (seen : seenSpot (placed v z) (t,w t))
    (missing : ∀ u, rest u → ¬seenSpot (placed v z) (u,w u)) :
    (∃ a, marksEveryPoint v inside z f a ∧
      addedByAnalogy source target rest good openCase i (a (i,w i))) ↔ y = f (t,w t) := by
  obtain ⟨a,s,r⟩ := given
  have u := onlyReportedAddition source target rest good openCase i y ready
    (content a (i,y) r s) single
  exact alongTheOtherLine v inside dim z ok anchor f same w line t seen rest missing i
    ready.2.2.1 _ y u

-- §135. Test the whole remainder against one and the same colouring.
theorem everyGapOnTheLine {F : Type} (source target : T → F → Prop)
    (rest : T → Prop) (good openCase : Prop)
    (ready : ∀ i, rest i → good ∧ openCase ∧ (∀ k, ¬ target i k) ∧ ∃ y, source i y)
    (single : ∀ i, rest i → ∀ d k, source i d → source i k → d = k)
    (z : Choice v) (ok : permits v inside dim z) (anchor : anchored v z)
    (f : T × Space → F) (same : agreesAlong v z f) (w : T → Space) (line : z.curves w)
    (t : T) (seen : seenSpot (placed v z) (t,w t))
    (missing : ∀ i, rest i → ¬seenSpot (placed v z) (i,w i)) :
    (∃ a, marksEveryPoint v inside z f a ∧
      ∀ i, rest i → addedByAnalogy source target rest good openCase i (a (i,w i))) ↔
    ∀ i, rest i → ∀ y, addedByAnalogy source target rest good openCase i y → y = f (t,w t) := by
  obtain ⟨a,h,u⟩ := temporalCompletion v inside dim z ok anchor f same w line t seen rest missing
  have each (i : T) (r : rest i) := isolatedAssignment source target rest good openCase i
    (single i r) ⟨(ready i r).1,(ready i r).2.1,r,(ready i r).2.2⟩
  constructor
  · rintro ⟨b,k,all⟩ i r y hy
    obtain ⟨_,_,only⟩ := each i r
    exact ((only y hy).trans (only _ (all i r)).symm).trans (u b k i r)
  · intro fitAll
    refine ⟨a,h,fun i r => ?_⟩
    obtain ⟨y,entry,_⟩ := each i r
    rw [u a h i r,← fitAll i r y entry]
    exact entry

theorem reportsOnTheInterval {A F : Type} (says reliable acquainted : A → T × F → Prop)
    (source target : T → F → Prop)
    (content : ∀ a p, reliable a p → says a p → source p.1 p.2)
    (news : ∀ a p, reliable a p → says a p → acquainted a p)
    (rest : T → Prop) (good openCase : Prop)
    (ready : ∀ i, rest i → good ∧ openCase ∧ (∀ k, ¬ target i k))
    (reports : ∀ i, rest i → ∃ y a, says a (i,y) ∧ reliable a (i,y))
    (single : ∀ i, rest i → ∀ d k, source i d → source i k → d = k)
    (z : Choice v) (ok : permits v inside dim z) (anchor : anchored v z)
    (f : T × Space → F) (same : agreesAlong v z f) (w : T → Space) (line : z.curves w)
    (t : T) (seen : seenSpot (placed v z) (t,w t))
    (missing : ∀ i, rest i → ¬seenSpot (placed v z) (i,w i)) :
    (∃ a, marksEveryPoint v inside z f a ∧
      ∀ i, rest i → addedByAnalogy source target rest good openCase i (a (i,w i))) ↔
    ∀ i, rest i → ∃ b, acquainted b (i,f (t,w t)) ∧ says b (i,f (t,w t)) ∧
                          reliable b (i,f (t,w t)) := by
  have covered (i : T) (r : rest i) :
      good ∧ openCase ∧ (∀ k, ¬target i k) ∧ ∃ y, source i y := by
    obtain ⟨y,b,s,k⟩ := reports i r
    obtain ⟨g,o,n⟩ := ready i r
    exact ⟨g,o,n,y,content b (i,y) k s⟩
  rw [everyGapOnTheLine v inside dim source target rest good openCase covered single z ok
    anchor f same w line t seen missing]
  constructor
  · intro fixed i r
    obtain ⟨y,who⟩ := reports i r
    obtain ⟨g,o,n⟩ := ready i r
    obtain ⟨entry,known⟩ := testimonyAtAPoint says reliable acquainted source target content news
      rest good openCase i y ⟨g,o,r,n⟩ who
    rw [← fixed i r y entry]
    exact known
  · intro known i r y entry
    obtain ⟨b,_,s,k⟩ := known i r
    exact single i r _ _ entry.2.2.2.2 (content b (i,f (t,w t)) k s)

-- Samples are equally spaced in time. Only the exact straight and upright cases are tested.
abbrev Three := Fin 3 → Int
def straightSample (g : Nat → Three) :=
  ∀ k j, g (k+2) j - g (k+1) j = g (k+1) j - g k j

theorem sameDisplacement (g : Nat → Three) (h : straightSample g) (k : Nat) (j : Fin 3) :
    g (k+1) j - g k j = g 1 j - g 0 j := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h k j).trans ih

theorem parallelSamples (g : Nat → Three) :
    (straightSample g ∧ g 1 = g 0) ↔ ∀ k, g k = g 0 := by
  constructor
  · rintro ⟨h,q⟩ k
    induction k with
    | zero => rfl
    | succ k ih =>
      funext j
      have r := sameDisplacement g h k j
      rw [ih,q] at r
      omega
  · exact fun h => ⟨fun k j => by rw [h (k+2),h (k+1),h k],h 1⟩

theorem straightAfterReselection (b : Survey v) (sample : (T → Space) → Nat → Three)
    (a : b.Test .bend) (d : b.Test .inclination)
    (bend : ∀ z, b.meets .bend a z ↔ ∀ w, z.curves w → straightSample (sample w))
    (angle : ∀ z, b.meets .inclination d z ↔ ∀ w, z.curves w → sample w 1 = sample w 0)
    (z : Choice v) (ok : permits v inside dim z)
    (fixed : ∀ w, z.curves w → ∀ k, sample w k = sample w 0) (ls : List (Choice v)) :
    ∃ y ∈ z::ls, permits v inside dim y ∧
      (∀ x ∈ ls, permits v inside dim x → ¬improves v b x y) ∧
      ∀ w, y.curves w → ∀ k, sample w k = sample w 0 := by
  obtain ⟨y,m,g,k,r⟩ := keepImprovements v inside dim b z ok ls
  have h := fun w hw => (parallelSamples (sample w)).mpr (fixed w hw)
  have all := (bend y).mp (k.2 _ _ ((bend z).mpr fun w hw => (h w hw).1))
  have one := (angle y).mp (k.2 _ _ ((angle z).mpr fun w hw => (h w hw).2))
  exact ⟨y,m,g,r,fun w u => (parallelSamples _).mp ⟨all w u,one w u⟩⟩

-- §§130, 135. Keep the chosen colour points fixed. The last condition
-- concerns the pressure sense alone, including the parts of my body
-- traced by tactile world-lines without colour.
theorem pressureOnTheSurface {Q : Type}
    (L : (T → Space) → Prop) (surface : T × Space → Prop)
    (source pressure : T × Space → Q → Prop)
    (rest : T × Space → Prop) (good openCase : Prop) :
    (∀ q, surface q → (seenSpot v q ∨ fill v L q) ∨
      ∃ d, pressure q d ∨ addedByAnalogy source pressure rest good openCase q d) ↔
    (∀ q, surface q → ¬seenSpot v q → ¬traces L q → (∀ d, ¬pressure q d) →
      good ∧ openCase ∧ rest q ∧ ∃ d, source q d) := by
  apply Iff.trans (PhilosophyLean.AufbauSpace.tactileRemainder surface
    (fun q => seenSpot v q ∨ fill v L q)
    (fun q => ∃ d, pressure q d ∨ addedByAnalogy source pressure rest good openCase q d))
  constructor
  · intro all q h unseen off empty
    obtain ⟨d,present⟩ := all q ⟨h,fun h => off (h.resolve_left unseen).1⟩
    have add := present.resolve_left (empty d)
    obtain ⟨g,o,r,_,s⟩ := (correspondingPoints source pressure rest good openCase q).mp ⟨d,add⟩
    exact ⟨g,o,r,s⟩
  · rintro all ⟨t,s⟩ ⟨h,bare⟩
    by_cases has : ∃ d, pressure (t,s) d
    · obtain ⟨d,u⟩ := has
      exact ⟨d,Or.inl u⟩
    have off : ¬traces L (t,s) := by
      rintro ⟨w,line,e⟩
      change w t = s at e
      subst s
      exact bare ((leastFill v L).1 w line t)
    have empty := fun d k => has ⟨d,k⟩
    obtain ⟨g,o,r,u⟩ := all (t,s) h (fun a => bare (Or.inl a)) off empty
    obtain ⟨d,add⟩ := (correspondingPoints source pressure rest good openCase (t,s)).mpr
      ⟨g,o,r,empty,u⟩
    exact ⟨d,Or.inr add⟩

-- §145. ErM is taken on M's already constructed experiences.
theorem qualityInBranch {B : Type} (branch : Rel B → Rel E) (basic : Rel B)
    (x y : E) (same : Gl mode c (Ae (branch basic)) x y) :
    branch basic x y ∨ branch basic y x ∨ x = y := by
  obtain ⟨k,h,m,n⟩ := (sharingAQuality mode c (branch basic) x y).mp same
  obtain ⟨l,r,u⟩ := h.2.2.2
  exact r.1 x y (u x m) (u y n)

-- §§138, 140, 144–145. E is the type of indices of M's reconstructed
-- experiences. An entry (i,q) records a constituent of experience i.
-- The restriction to indices with a trace is not a recognition rule.
def bodilySign {A G P : Type} (movement : A → G → Prop)
    (says reliable : A → P → Prop) (m : A) : G ⊕ P → Prop
  | .inl g => movement m g
  | .inr p => says m p ∧ reliable m p

def tracedExperience {A G P Q : Type} (movement : A → G → Prop)
    (says reliable : A → P → Prop) (first : G ⊕ P → E × Q → Prop)
    (further : Rel (E × Q)) (m : A) (i : E) :=
  ∃ q, Ascribed (bodilySign movement says reliable) first further m (i,q)

def onTracedEntries (traced : E → Prop) (r : Rel E) : Rel E :=
  fun x y => traced x ∧ traced y ∧ r x y

theorem sourcesForSharedQuality {A G P Q : Type} (movement : A → G → Prop)
    (says reliable acquainted : A → P → Prop) (fact : P → Prop)
    (content : ∀ a p, reliable a p → says a p → fact p)
    (news : ∀ a p, reliable a p → says a p → acquainted a p)
    (first : G ⊕ P → E × Q → Prop) (further : Rel (E × Q))
    (m : A) (r : Rel E) (x y : E) (different : x ≠ y)
    (same : Gl mode c (Ae (onTracedEntries
      (tracedExperience movement says reliable first further m) r)) x y) :
    (r x y ∨ r y x) ∧ ∀ i, i = x ∨ i = y →
      ∃ q w, (w = (i,q) ∨ Chain further w (i,q)) ∧
        ((∃ g, movement m g ∧ first (.inl g) w) ∨
          ∃ p, says m p ∧ reliable m p ∧ first (.inr p) w ∧ fact p ∧ acquainted m p) := by
  let trace := tracedExperience movement says reliable first further m
  have edges := qualityInBranch mode c (onTracedEntries trace) r x y same
  have pair : (r x y ∨ r y x) ∧ trace x ∧ trace y := by
    rcases edges with ⟨a,b,e⟩|⟨b,a,e⟩|eq
    · exact ⟨.inl e,a,b⟩
    · exact ⟨.inr e,a,b⟩
    · exact (different eq).elim
  refine ⟨pair.1,?_⟩
  intro i h
  have hit : trace i := h.elim (fun e => e.symm ▸ pair.2.1) (fun e => e.symm ▸ pair.2.2)
  obtain ⟨q,hq⟩ := hit
  have origin (u : E × Q) (k : Ascribed (bodilySign movement says reliable) first further m u) :
      ∃ s w, bodilySign movement says reliable m s ∧ first s w ∧
        (w = u ∨ Chain further w u) := by
    induction k with
    | first h =>
      obtain ⟨s,h,d⟩ := h
      exact ⟨s,_,h,d,.inl rfl⟩
    | next _ e ih =>
      obtain ⟨s,w,h,d,p⟩ := ih
      exact ⟨s,w,h,d,.inr (p.elim (fun g => .one (g.symm ▸ e)) (fun g => .join g (.one e)))⟩
  obtain ⟨s,w,onM,start,path⟩ := origin _ hq
  refine ⟨q,w,path,?_⟩
  cases s with
  | inl g => exact Or.inl ⟨g,onM,start⟩
  | inr p =>
    change says m p ∧ reliable m p at onM
    obtain ⟨f,a,k,⟨e,_⟩,_⟩ := reportedFact (fun a p => a = m ∧ says a p)
      reliable acquainted fact (fun b u h j => content b u h j.2)
      (fun b u h j => news b u h j.2) p ⟨m,⟨rfl,onM.1⟩,onM.2⟩
    exact .inr ⟨p,onM.1,onM.2,start,f,e ▸ k⟩

theorem noSharedQuality {B : Type} (branch : Rel B → Rel E) (basic : Rel B)
    (x y : E) (diff : x ≠ y) (forward : ¬branch basic x y) (back : ¬branch basic y x) :
    ¬Gl mode c (Ae (branch basic)) x y := by
  intro h
  have z := qualityInBranch mode c branch basic x y h
  exact diff ((z.resolve_left forward).resolve_left back)

-- §147 explicitly refers to §135 in completing an unassigned location.
def supplemented {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J) (y : F) :=
  target i y ∨ addedByAnalogy source target rest good openCase i y

theorem atAnOccupiedPoint {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J) (filled : ∃ z, target i z) :
    ∀ y, supplemented source target rest good openCase i y ↔ target i y := by
  obtain ⟨z,g⟩ := filled
  exact fun _ => ⟨fun a => a.resolve_right fun k => k.2.2.2.1 z g,Or.inl⟩

theorem repeatedAtTheGap {A J F : Type} (says reliable acquainted : A → J × F → Prop)
    (source target : J → F → Prop)
    (content : ∀ a p, reliable a p → says a p → source p.1 p.2)
    (news : ∀ a p, reliable a p → says a p → acquainted a p)
    (rest : J → Prop) (good openCase : Prop) (i : J) (y : F)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z))
    (given : ∃ a, says a (i,y) ∧ reliable a (i,y))
    (single : ∀ d f, source i d → source i f → d = f) :
    supplemented source target rest good openCase i = source i ∧
    (∀ f, supplemented source target rest good openCase i f ↔ f = y) ∧
    (∃ a, acquainted a (i,y) ∧ says a (i,y) ∧ reliable a (i,y)) ∧ ¬target i y := by
  obtain ⟨add,h⟩ := testimonyAtAPoint says reliable acquainted source target content news
    rest good openCase i y ready given
  have eq : ∀ f, supplemented source target rest good openCase i f ↔ f = y := by
    intro f
    exact ⟨fun k => single f y (k.resolve_left (ready.2.2.2 f)).2.2.2.2 add.2.2.2.2,
      fun e => e.symm ▸ (Or.inr add : supplemented source target rest good openCase i y)⟩
  refine ⟨?_,eq,h,ready.2.2.2 y⟩
  funext z
  apply propext
  exact ⟨fun k => (k.resolve_left (ready.2.2.2 z)).2.2.2.2,
    fun c => (eq z).mpr (single z y c add.2.2.2.2)⟩

theorem propertyAcrossSystems {J F : Type} (source target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J)
    (corresponding : (∃ z, target i z) → target i = source i)
    (gaps : (∀ z, ¬target i z) → good ∧ openCase ∧ rest i)
    (claim : (F → Prop) → Prop) :
    claim (supplemented source target rest good openCase i) ↔ claim (source i) := by
  have eq : supplemented source target rest good openCase i = source i := by
    by_cases h : ∃ y, target i y
    · exact (funext fun y => propext (atAnOccupiedPoint source target rest good openCase i h y)).trans
        (corresponding h)
    have none := fun y k => h ⟨y,k⟩
    obtain ⟨g,o,r⟩ := gaps none
    exact funext fun _ => propext ⟨fun a => (a.resolve_left (none _)).2.2.2.2,
      fun p => Or.inr ⟨g,o,r,none,p⟩⟩
  rw [eq]

-- §§147–148. Transfer a statement about colour, retaining the original
-- distinction between what was assigned already and what was added.
theorem coloursAfterExchange {F : Type} (source target : T → F → Prop)
    (rest : T → Prop) (good openCase : Prop)
    (corresponding : ∀ i, rest i → (∃ y, target i y) → target i = source i)
    (gaps : ∀ i, rest i → (∀ y, ¬target i y) → good ∧ openCase)
    (z : Choice v) (ok : permits v inside dim z) (anchor : anchored v z)
    (f : T × Space → F) (same : agreesAlong v z f) (w : T → Space) (line : z.curves w)
    (t : T) (seen : seenSpot (placed v z) (t,w t))
    (missing : ∀ i, rest i → ¬seenSpot (placed v z) (i,w i)) :
    (∃ a, marksEveryPoint v inside z f a ∧
      ∀ i, rest i → supplemented source target rest good openCase i (a (i,w i))) ↔
    ∀ i, rest i → source i (f (t,w t)) := by
  obtain ⟨a,h,u⟩ := temporalCompletion v inside dim z ok anchor f same w line t seen rest missing
  have transfer (i : T) (r : rest i) := propertyAcrossSystems source target rest good openCase i
    (corresponding i r) (fun none => ⟨(gaps i r none).1,(gaps i r none).2,r⟩)
      (fun colours => colours (f (t,w t)))
  constructor
  · rintro ⟨b,k,all⟩ i r
    apply (transfer i r).mp
    rw [← u b k i r]
    exact all i r
  · intro known
    refine ⟨a,h,fun i r => ?_⟩
    rw [u a h i r]
    exact (transfer i r).mpr (known i r)

end World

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

theorem testEvidence {a b p : X → Prop} (r : bilateral a b p) (x : X) :
    ((a x ∧ b x) → p x) ∧ ((a x ∧ ¬b x) → ¬p x) ∧
    (a x ↔ ∀ f g, bilateral a b f → bilateral a b g → (f x ↔ g x)) := by
  let u := fun y => a y ∧ b y
  let v := fun y => a y ∧ ¬ b y
  have rephrase (f : X → Prop) : bilateral a b f ↔ reductions u v f := by
    constructor
    · intro h
      exact ⟨fun y t => (h y t.1).mpr t.2,fun y t s => t.2 ((h y t.1).mp s)⟩
    · exact fun h y cond => ⟨fun s => Classical.byContradiction
        (fun n => h.2 y ⟨cond,n⟩ s),fun k => h.1 y ⟨cond,k⟩⟩
  have R := (rephrase p).mp r
  refine ⟨R.1 x,R.2 x,?_⟩
  have det := determinedRange ⟨p,R⟩ x
  constructor
  · exact fun h f g hf hg => (hf x h).trans (hg x h).symm
  · intro h
    have t := det.mpr (fun f g hf hg => h f g ((rephrase f).mpr hf) ((rephrase g).mpr hg))
    exact t.elim And.left And.left

theorem degreeInTest {W D : Type} (a b p : W → X → Prop) (law : ∀ w, bilateral (a w) (b w) (p w))
    (degree : (W → Prop) → D) (atLeast : D → D → Prop)
    (bound : ∀ f g, (∀ w, f w → g w) → atLeast (degree g) (degree f)) (x : X) :
    atLeast (degree (fun w => p w x)) (degree (fun w => a w x ∧ b w x)) ∧
    atLeast (degree (fun w => ¬p w x)) (degree (fun w => a w x ∧ ¬b w x)) :=
  ⟨bound _ _ (fun w => (testEvidence (law w) x).1),
   bound _ _ (fun w => (testEvidence (law w) x).2.1)⟩

/-- A finite chain fragment with only bilateral introductions. A predicate
is a label. An extension at one point cannot replace that label here. -/
inductive Introduced {L : Type} (observe ready : L → Prop)
    (rule : L → L → L → Prop) : L → Prop where
  | base {p} : observe p → Introduced observe ready rule p
  | via {a b p} : Introduced observe ready rule a →
      Introduced observe ready rule b → rule a b p → ready a →
      Introduced observe ready rule p

theorem methodToConfirmation {L : Type} {observe ready : L → Prop} {rule : L → L → L → Prop}
    {p : L} (h : Introduced observe ready rule p) :
    Introduced observe (fun _ => True) rule p := by
  induction h with
  | base obs => exact .base obs
  | via _ _ r _ ia ib => exact .via ia ib r trivial

theorem testOutput {L : Type} {obs ready : L → Prop} {rule : L → L → L → Prop}
    (value : L → X → Prop)
    (valid : ∀ a b p, rule a b p → bilateral (value a) (value b) (value p))
    {a b p : L} (ca : Introduced obs ready rule a) (cb : Introduced obs ready rule b)
    (last : rule a b p) (can : ready a) :
    Introduced obs ready rule p ∧ Introduced obs (fun _ => True) rule p ∧
      ∀ x, (value a x ∧ value b x → value p x) ∧ (value a x ∧ ¬value b x → ¬value p x) := by
  have t := Introduced.via ca cb last can
  exact ⟨t, methodToConfirmation t, fun x =>
    ⟨(testEvidence (valid a b p last) x).1,(testEvidence (valid a b p last) x).2.1⟩⟩

theorem furtherLaw {a b p q : X → Prop} (r : bilateral a b p)
    (law : ∀ x, p x ↔ q x) : (∀ x, a x → (q x ↔ b x)) ∧ ∀ x, (q x → p x) ∧ (¬q x → ¬p x) := by
  refine ⟨fun x h => (law x).symm.trans (r x h),?_⟩
  exact fun x => ⟨(law x).mpr,fun n s => n ((law x).mp s)⟩

theorem additionalTest {a b c d p q : X → Prop} (r : bilateral a b p)
    (law : ∀ x, p x ↔ q x) (t : bilateral c d q) :
    bilateral c d p ∧ ∀ x, a x → c x → (b x ↔ d x) := by
  obtain ⟨old,transfer⟩ := furtherLaw r law
  refine ⟨fun x h => ⟨fun k => ?_,fun k => ?_⟩,twoMethods old t⟩
  · exact (t x h).mp (Classical.byContradiction fun n => (transfer x).2 n k)
  · exact (transfer x).1 ((t x h).mpr k)

theorem clauses (u v p z : X → Prop) :
    (∀ x, (p x ∨ ¬u x) ∧ (¬p x ∨ ¬v x) ∧ (p x ∨ ¬p x ∨ z x)) ↔ reductions u v p := by
  constructor
  · intro h
    exact ⟨fun x a => (h x).1.resolve_right (fun k => k a),
      fun x a => (h x).2.1.resolve_right (fun k => k a)⟩
  · intro h x
    exact ⟨(Classical.em (u x)).imp_left (h.1 x),
      (Classical.em (v x)).imp_left (h.2 x),
      (Classical.em (p x)).imp_right Or.inl⟩

theorem separateConditions {u v p : X → Prop}
    (h : reductions u v p) (x : X) :
    (u x ∨ v x) ↔ ∀ q, reductions u v q → (p x ↔ q x) := by
  have t := determinedRange ⟨p,h⟩ x
  exact ⟨fun k q r => t.mp k p q h r, fun k =>
    t.mpr fun q s i j => (k q i).symm.trans (k s j)⟩

structure Batch (L : Type) where
  previous : List L
  checks : List L

def Batch.prior {L : Type} (g : Batch L) (x : L) := x ∈ g.previous
def Batch.tests {L : Type} (g : Batch L) (x : L) := x ∈ g.checks

inductive GroupChain {L : Type} (obs ready : L → Prop) (use : Batch L → L → Prop) : L → Prop
  | base {p} : obs p → GroupChain obs ready use p
  | via {g p} : use g p → (∀ a, g.prior a → GroupChain obs ready use a) →
    (∀ a, g.tests a → ready a) → GroupChain obs ready use p

theorem groupConfirmation {L : Type} {obs ready : L → Prop} {use : Batch L → L → Prop}
    {p : L} (h : GroupChain obs ready use p) : GroupChain obs (fun _ => True) use p := by
  induction h with
  | base h => exact .base h
  | via u _ _ ih => exact .via u ih (fun _ _ => trivial)

structure TestPair (L : Type) where
  a : L
  b : L
  c : L
  d : L

def packet {L : Type} (rs : List (TestPair L)) : Batch L where
  previous := rs.bind fun i => [i.a,i.b,i.c,i.d]
  checks := rs.bind fun i => [i.a,i.c]

def posTest {L : Type} (val : L → X → Prop) (rs : List (TestPair L)) (x : X) :=
  ∃ i, i ∈ rs ∧ val i.a x ∧ val i.b x

def negTest {L : Type} (val : L → X → Prop) (rs : List (TestPair L)) (x : X) :=
  ∃ i, i ∈ rs ∧ val i.c x ∧ val i.d x

theorem groupResults {L : Type} {obs ready : L → Prop} {use : Batch L → L → Prop}
    (val : L → X → Prop) {p : L} (first : TestPair L) (rs : List (TestPair L))
    (admitStep : use (packet (first::rs)) p)
    (old : ∀ a, (packet (first::rs)).prior a → GroupChain obs ready use a)
    (can : ∀ a, (packet (first::rs)).tests a → ready a)
    (rules : ∀ i, i ∈ (first::rs) → ∀ x, (val i.a x → val i.b x → val p x) ∧
      (val i.c x → val i.d x → ¬val p x)) :
    GroupChain obs ready use p ∧ GroupChain obs (fun _ => True) use p ∧
    ∀ x, ¬ (posTest val (first::rs) x ∧ negTest val (first::rs) x) ∧
      ((posTest val (first::rs) x ∨ negTest val (first::rs) x) ↔
        ∀ q, reductions (posTest val (first::rs)) (negTest val (first::rs)) q → (val p x ↔ q x)) := by
  have m := GroupChain.via admitStep old can
  have h : reductions (posTest val (first::rs)) (negTest val (first::rs)) (val p) := by
    constructor
    · rintro x ⟨i,hi,a,b⟩
      exact (rules i hi x).1 a b
    · rintro x ⟨i,hi,c,d⟩
      exact (rules i hi x).2 c d
  have s := (factualContent _ _).mp ⟨val p,h⟩
  exact ⟨m,groupConfirmation m,fun x => ⟨s x,separateConditions h x⟩⟩

-- Testability and Meaning §§6–9, 12–14. The argument of all atoms
-- in a definition is fixed. Negation and conjunction suffice.
inductive Molecular (L : Type) where
  | atom (p : L)
  | neg (f : Molecular L)
  | both (f g : Molecular L)

variable {L : Type}

def meaning (val : L → Prop) : Molecular L → Prop
  | .atom p => val p
  | .neg f => ¬meaning val f
  | .both f g => meaning val f ∧ meaning val g

def namesIn : Molecular L → List L
  | .atom p => [p]
  | .neg f => namesIn f
  | .both f g => namesIn f ++ namesIn g

def signed (val : L → Prop) (t : Bool × L) := if t.1 then val t.2 else ¬val t.2

def succeeds (val : L → Prop) (rows : List (List (Bool × L))) :=
  ∃ row ∈ rows, ∀ x ∈ row, signed val x

def combine (u v : List (List (Bool × L))) := u.bind fun a => v.map (fun b => a ++ b)
theorem eitherRow {Y : Type} {a : Y} {u v : List Y} :
    a ∈ u ++ v ↔ a ∈ u ∨ a ∈ v := by
  induction u with
  | nil => simp
  | cons b l ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem rowPairs {Y W : Type} {l : List Y} {f : Y → List W} {x : W} :
    x ∈ l.bind f ↔ ∃ y ∈ l, x ∈ f y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change x ∈ f a ++ l.bind f ↔ _
    rw [eitherRow,ih]
    constructor
    · rintro (k|⟨b,m,z⟩)
      · exact ⟨a,.head _,k⟩
      · exact ⟨b,.tail _ m,z⟩
    · rintro ⟨b,h,z⟩
      rcases List.mem_cons.mp h with rfl|m
      · exact .inl z
      · exact .inr ⟨b,m,z⟩


theorem joinRows (val : L → Prop) (u v : List (List (Bool × L))) :
    (succeeds val (u++v) ↔ succeeds val u ∨ succeeds val v) ∧
    (succeeds val (combine u v) ↔ succeeds val u ∧ succeeds val v) := by
  constructor
  · constructor
    · rintro ⟨a,h,r⟩
      exact (eitherRow.mp h).elim (fun k => .inl ⟨a,k,r⟩) (fun k => .inr ⟨a,k,r⟩)
    · rintro (⟨a,h,r⟩|⟨a,h,r⟩)
      · exact ⟨a,eitherRow.mpr (.inl h),r⟩
      · exact ⟨a,eitherRow.mpr (.inr h),r⟩
  · constructor
    · rintro ⟨l,h,r⟩
      obtain ⟨a,ha,k⟩ := rowPairs.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp k
      exact ⟨⟨a,ha,fun i m => r i (eitherRow.mpr (.inl m))⟩,
        ⟨b,hb,fun i m => r i (eitherRow.mpr (.inr m))⟩⟩
    · rintro ⟨⟨a,ha,r⟩,⟨b,hb,s⟩⟩
      exact ⟨a++b,rowPairs.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
        fun i m => (eitherRow.mp m).elim (r i) (s i)⟩

def rowsFor : Molecular L → Bool → List (List (Bool × L))
  | .atom p, i => [[(i,p)]]
  | .neg f, i => rowsFor f (!i)
  | .both f g, true => combine (rowsFor f true) (rowsFor g true)
  | .both f g, false => rowsFor f false ++ rowsFor g false

theorem molecularForms (val : L → Prop) (f : Molecular L) :
    (succeeds val (rowsFor f true) ↔ meaning val f) ∧
    (succeeds val (rowsFor f false) ↔ ¬meaning val f) := by
  induction f with
  | atom p => simp [rowsFor,succeeds,signed,meaning]
  | neg f ih =>
    simp only [rowsFor,meaning,Bool.not_true,Bool.not_false,ih.1,ih.2]
    simp
  | both f g a b =>
    simp only [rowsFor,meaning,(joinRows _ _ _).1,(joinRows _ _ _).2,a.1,a.2,b.1,b.2]
    exact ⟨trivial,⟨fun h z => h.elim (fun n => n z.1) (fun n => n z.2),
      fun h => (Classical.em _).elim (fun x => .inr (fun y => h ⟨x,y⟩)) Or.inl⟩⟩

def definitionStep (f : Molecular L) : Batch L where
  previous := namesIn f
  checks := []

def Licensed (val : L → X → Prop) (possible : TestPair L → Prop)
    (g : Batch L) (p : L) :=
  (∃ f, g = definitionStep f ∧ ∀ x, val p x ↔ meaning (fun a => val a x) f) ∨
  ∃ (i : TestPair L) (ls : List (TestPair L)), g = packet (i::ls) ∧
    ∀ j ∈ i::ls, possible j ∧ ∀ x, (val j.a x → val j.b x → val p x) ∧
      (val j.c x → val j.d x → ¬val p x)

def eligible (models : X → Prop) (test : L → X → Prop) (i : TestPair L) :=
  ¬∀ x, models x → ¬((test i.a x ∧ test i.b x) ∨ (test i.c x ∧ test i.d x))

theorem possiblePair (models : X → Prop) (test : L → X → Prop) (i : TestPair L) :
    eligible models test i ↔
    ∃ x, models x ∧ ((test i.a x ∧ test i.b x) ∨ (test i.c x ∧ test i.d x)) := by
  constructor
  · intro h
    exact Classical.byContradiction fun n => h (fun x ok pos => n ⟨x,ok,pos⟩)
  · rintro ⟨x,k,m⟩ h
    exact h x k m

inductive InChain (obs ready : L → Prop) (permit : Batch L → L → Prop) :
    List L → Prop where
  | start : InChain obs ready permit []
  | add {p g ls} : InChain obs ready permit ls → ¬obs p → p ∉ ls →
      permit g p → (∀ a, g.prior a → obs a ∨ a ∈ ls) →
      (∀ a, g.tests a → ready a) → InChain obs ready permit (p::ls)

variable {obs ready : L → Prop} (val : L → X → Prop) (poss : TestPair L → Prop)

theorem moleculeInChain {ls : List L}
    (built : InChain obs ready (Licensed val poss) ls) :
    ∀ a, obs a ∨ a ∈ ls → GroupChain obs ready (Licensed val poss) a := by
  induction built with
  | start =>
    intro a h
    exact .base (h.resolve_right (by simp))
  | @add p g ls _ _ _ ok prior can ih =>
    rintro a (seen|later)
    · exact .base seen
    rcases List.mem_cons.mp later with rfl|inLs
    · exact .via ok (fun x h => ih x (prior x h)) can
    · exact ih a (.inr inLs)

theorem molecularConfirmation {ls : List L}
    (built : InChain obs ready (Licensed val poss) ls) (f : Molecular L)
    (all : ∀ a ∈ namesIn f, obs a ∨ a ∈ ls) (x : X) :
    (∀ a ∈ namesIn f, GroupChain obs ready (Licensed val poss) a ∧
      GroupChain obs (fun _ => True) (Licensed val poss) a) ∧
    (succeeds (fun a => val a x) (rowsFor f true) ↔ meaning (fun a => val a x) f) ∧
    (succeeds (fun a => val a x) (rowsFor f false) ↔ ¬meaning (fun a => val a x) f) := by
  refine ⟨?_,molecularForms _ _⟩
  intro a ha
  have h := moleculeInChain val poss built a (all a ha)
  exact ⟨h,groupConfirmation h⟩

theorem molecularPacket {ls : List L} (built : InChain obs ready (Licensed val poss) ls)
    (i : TestPair L) (rs : List (TestPair L)) (p : L) (fresh : ¬obs p) (new : p ∉ ls)
    (old : ∀ a, (packet (i::rs)).prior a → obs a ∨ a ∈ ls)
    (can : ∀ a, (packet (i::rs)).tests a → ready a)
    (allowed : ∀ j ∈ i::rs, poss j ∧ ∀ x, (val j.a x → val j.b x → val p x) ∧
      (val j.c x → val j.d x → ¬val p x)) :
    InChain obs ready (Licensed val poss) (p::ls) ∧
    GroupChain obs ready (Licensed val poss) p ∧
    ∀ x, ¬ (posTest val (i::rs) x ∧ negTest val (i::rs) x) ∧
      ((posTest val (i::rs) x ∨ negTest val (i::rs) x) ↔
        ∀ q, reductions (posTest val (i::rs)) (negTest val (i::rs)) q → (val p x ↔ q x)) := by
  have step : Licensed val poss (packet (i::rs)) p := .inr ⟨i,rs,rfl,allowed⟩
  have h := groupResults val i rs step
    (fun a ha => moleculeInChain val poss built a (old a ha)) can (fun j hj => (allowed j hj).2)
  exact ⟨.add built fresh new step old can,h.1,h.2.2⟩

theorem witnessInPacket (models : X → Prop)
    {ls : List L} (built : InChain obs ready (Licensed val (eligible models val)) ls)
    (i : TestPair L) (rs : List (TestPair L)) (p : L) (fresh : ¬obs p) (new : p ∉ ls)
    (old : ∀ a, (packet (i::rs)).prior a → obs a ∨ a ∈ ls)
    (can : ∀ a, (packet (i::rs)).tests a → ready a)
    (allowed : ∀ j ∈ i::rs, eligible models val j ∧ ∀ x,
      (val j.a x → val j.b x → val p x) ∧ (val j.c x → val j.d x → ¬val p x)) :
    InChain obs ready (Licensed val (eligible models val)) (p::ls) ∧
    ∃ x, models x ∧ ∀ q, reductions (posTest val (i::rs)) (negTest val (i::rs)) q →
      (val p x ↔ q x) := by
  obtain ⟨next,_,range⟩ := molecularPacket val (eligible models val) built i rs p fresh new old can allowed
  have head : i ∈ i::rs := by simp
  obtain ⟨x,m,pos⟩ := (possiblePair models val i).mp (allowed i head).1
  exact ⟨next,x,m,(range x).2.mp (pos.imp (fun h => ⟨i,head,h⟩) (fun h => ⟨i,head,h⟩))⟩

abbrev Tuple (X : Type) (n : Nat) := Fin n → X
abbrev Interpretation (X : Type) (arity : L → Nat) :=
  ∀ p, Tuple X (arity p + 1) → Prop

structure Occurrence (X : Type) (arity : L → Nat) (n : Nat) where
  name : L
  terms : Fin (arity name + 1) → X ⊕ Fin n

variable {arity : L → Nat} {n : Nat}
def atomValue (V : Interpretation X arity) (a : Tuple X n)
    (o : Occurrence X arity n) := V o.name (fun i => Sum.rec id a (o.terms i))

def fixFirst (p : L) (arity : L → Nat) (_two : arity p = 1)
    (c : X) : Occurrence X arity 1 where
  name := p
  terms i := if i.val = 0 then .inl c else .inr 0

theorem fixedFirstArgument (V : Interpretation X arity) (p : L)
    (two : arity p = 1) (c x : X) :
    atomValue V (fun _ => x) (fixFirst p arity two c) ↔
      V p (fun i => if i.val = 0 then c else x) := by
  unfold atomValue
  apply iff_of_eq
  apply congrArg (V p)
  funext i
  change Sum.rec (motive := fun _ => X) id (fun _ => x) (if i.val = 0 then .inl c else .inr (0 : Fin 1)) = _
  split <;> rfl

theorem mixedMolecule (V : Interpretation X arity) (a : Tuple X n)
    (f : Molecular (Occurrence X arity n)) :
    (succeeds (atomValue V a) (rowsFor f true) ↔ meaning (atomValue V a) f) ∧
    (succeeds (atomValue V a) (rowsFor f false) ↔ ¬meaning (atomValue V a) f) :=
  molecularForms _ _

inductive General (X : Type) (arity : L → Nat) : Nat → Type where
  | matrix {n} (f : Molecular (Occurrence X arity n)) : General X arity n
  | neg {n} (f : General X arity n) : General X arity n
  | both {n} (f g : General X arity n) : General X arity n
  | all {n} (f : General X arity (n+1)) : General X arity n
  | some {n} (f : General X arity (n+1)) : General X arity n

def readGeneral (V : Interpretation X arity) :
    {n : Nat} → Tuple X n → General X arity n → Prop
  | _, a, .matrix f => meaning (atomValue V a) f
  | _, a, .neg f => ¬readGeneral V a f
  | _, a, .both f g => readGeneral V a f ∧ readGeneral V a g
  | _, a, .all f => ∀ x, readGeneral V (Fin.cases x a) f
  | _, a, .some f => ∃ x, readGeneral V (Fin.cases x a) f

theorem quantifiedMatrix (V : Interpretation X arity) (a : Tuple X n)
    (f : Molecular (Occurrence X arity (n+1))) :
    (readGeneral V a (.some (.matrix f)) ↔
      ∃ x, succeeds (atomValue V (Fin.cases x a)) (rowsFor f true)) ∧
    (¬ readGeneral V a (.all (.matrix f)) ↔
      ∃ x, succeeds (atomValue V (Fin.cases x a)) (rowsFor f false)) := by
  simp only [readGeneral,(mixedMolecule V _ f).1,(mixedMolecule V _ f).2]
  exact ⟨trivial,Classical.not_forall⟩

def descriptive : {n : Nat} → General X arity n → List L
  | _, .matrix f => (namesIn f).map Occurrence.name
  | _, .neg f => descriptive f
  | _, .both f g => descriptive f ++ descriptive g
  | _, .all f => descriptive f
  | _, .some f => descriptive f

theorem moleculeAgreement (V W : Interpretation X arity) (a : Tuple X n)
    (f : Molecular (Occurrence X arity n))
    (same : ∀ p ∈ descriptive (.matrix f), V p = W p) :
    meaning (atomValue V a) f ↔ meaning (atomValue W a) f := by
  induction f with
  | atom x =>
    have eq := same x.name (by simp [descriptive,namesIn])
    simp only [meaning,atomValue,eq]
  | neg f ih => exact not_congr (ih same)
  | both f g i j =>
    simp only [descriptive,namesIn,List.map_append] at same
    exact and_congr (i fun p h => same p (eitherRow.mpr (.inl h)))
      (j fun p h => same p (eitherRow.mpr (.inr h)))

theorem generalAgreement (V W : Interpretation X arity) (a : Tuple X n)
    (f : General X arity n)
    (same : ∀ p ∈ descriptive f, V p = W p) :
    readGeneral V a f ↔ readGeneral W a f := by
  induction f with
  | matrix f => exact moleculeAgreement V W a f same
  | neg f ih => exact not_congr (ih a same)
  | both f g i j =>
    exact and_congr (i a (fun p h => same p (eitherRow.mpr (.inl h))))
      (j a (fun p h => same p (eitherRow.mpr (.inr h))))
  | all f ih => exact forall_congr' (fun x => ih (Fin.cases x a) same)
  | some f ih => exact exists_congr (fun x => ih (Fin.cases x a) same)

inductive DefinedIn (base : L → Prop) (V W : Interpretation X arity) : List L → Prop where
  | nil : DefinedIn base V W []
  | add {p ls} (f : General X arity (arity p + 1)) :
      DefinedIn base V W ls → p ∉ ls → ¬base p →
      (∀ q ∈ descriptive f, base q ∨ q ∈ ls) →
      (∀ a, V p a ↔ readGeneral V a f) → (∀ a, W p a ↔ readGeneral W a f) →
      DefinedIn base V W (p::ls)

theorem definitionChain {V W : Interpretation X arity} {ls : List L}
    (chain : DefinedIn obs V W ls) (agree : ∀ p, obs p → V p = W p) :
    ∀ p, obs p ∨ p ∈ ls → V p = W p := by
  induction chain with
  | nil => exact fun p h => agree p (h.resolve_right (by simp))
  | @add p ls f _ _ _ prev v w ih =>
    intro q h
    rcases h with known|more
    · exact agree q known
    rcases List.mem_cons.mp more with rfl|rest
    · exact funext fun a => propext ((v a).trans
        ((generalAgreement V W a f fun x hx => ih x (prev x hx)).trans (w a).symm))
    · exact ih q (.inr rest)

theorem fullInstances (p : X → Prop) :
    (¬ (∀ x, p x) ↔ ∃ x, ¬p x) ∧ (¬ (∀ x, ¬p x) ↔ ∃ x, p x) :=
  ⟨Classical.not_forall,by simp⟩

theorem outsideTheList (more : ∀ s : List X, ∃ x, x ∉ s) (s : List X) :
    (∃ p : X → Prop, (∀ x ∈ s, p x) ∧ ¬∀ x, p x) ∧
    (∃ q : X → Prop, (∀ x ∈ s, ¬q x) ∧ ∃ x, q x) := by
  obtain ⟨x,h⟩ := more s
  exact ⟨⟨fun a => a ∈ s,fun _ k => k,(fullInstances _).1.mpr ⟨x,h⟩⟩,
    ⟨fun a => a ∉ s,fun _ k n => n k,x,h⟩⟩

theorem noFiniteDecision (more : ∀ s : List X, ∃ x, x ∉ s) (s : List X) :
    ¬(∀ p : X → Prop, (∀ x ∈ s, p x) → ∀ x, p x) ∧
    ¬(∀ q : X → Prop, (∀ x ∈ s, ¬q x) → ¬∃ x, q x) := by
  obtain ⟨⟨p,h,n⟩,⟨q,g,y⟩⟩ := outsideTheList more s
  exact ⟨fun a => n (a p h),fun b => b q g y⟩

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

section Reduction

-- §6. The fixed first argument of an atomic formula survives quantification.
theorem fixedInARow {L X : Type} {arity : L → Nat} (V : Interpretation X arity)
    (p : L) (two : arity p = 1) (c x : X) :
    succeeds (atomValue V (fun _ => x)) (rowsFor (.atom (fixFirst p arity two c)) true) ↔
      V p (fun i => if i.val = 0 then c else x) :=
  (mixedMolecule V _ _).1.trans (fixedFirstArgument V p two c x)

theorem quantifyingTheOther {L X : Type} {arity : L → Nat} (V : Interpretation X arity)
    (p : L) (two : arity p = 1) (c : X) (a : Tuple X 0) :
    readGeneral V a (.some (.matrix (.atom (fixFirst p arity two c)))) ↔
      ∃ x, V p (fun i => if i.val = 0 then c else x) := by
  refine (quantifiedMatrix V a _).1.trans (exists_congr fun x => ?_)
  have h : Fin.cases x a = (fun _ : Fin 1 => x) := by
    funext i
    have eq : i = 0 := by omega
    rw [eq]
    rfl
  rw [h]
  exact fixedInARow V p two c x

-- Definition 8b. Closed molecules using the sole descriptive predicate P.
theorem finiteDependence {X : Type} (m : Molecular X) (p q : X → Prop)
    (same : ∀ x ∈ namesIn m, p x ↔ q x) : meaning p m ↔ meaning q m := by
  induction m with
  | atom x => exact same x (by simp [namesIn])
  | neg g h => exact not_congr (h same)
  | both f g h k =>
    exact and_congr (h (fun x e => same x (eitherRow.mpr (.inl e))))
      (k (fun x e => same x (eitherRow.mpr (.inr e))))

theorem notMolecular {X : Type} (more : ∀ s : List X, ∃ x, x ∉ s) (m : Molecular X) :
    ¬(∀ p : X → Prop, meaning p m ↔ ∀ x, p x) ∧
    ¬(∀ p : X → Prop, meaning p m ↔ ∃ x, p x) := by
  obtain ⟨a,b⟩ := noFiniteDecision more (namesIn m)
  constructor
  · intro h
    apply a
    intro p pos
    exact (h p).mp ((finiteDependence m p (fun _ => True)
      (fun x hx => ⟨fun _ => trivial,fun _ => pos x hx⟩)).mpr
      ((h _).mpr fun _ => trivial))
  · intro h
    apply b
    intro p neg yes
    obtain ⟨_,e⟩ := (h _).mp ((finiteDependence m p (fun _ => False)
      (fun x hx => ⟨neg x hx,False.elim⟩)).mp ((h _).mpr yes))
    exact e

theorem noMolecularRows {X : Type} (more : ∀ s : List X, ∃ x, x ∉ s) (m : Molecular X) :
    ¬(∀ p : X → Prop, succeeds p (rowsFor m true) ↔ ∀ x, p x) ∧
    ¬(∀ p : X → Prop, succeeds p (rowsFor m true) ↔ ∃ x, p x) := by
  obtain ⟨a,b⟩ := notMolecular more m
  exact ⟨fun h => a (fun p => (molecularForms p m).1.symm.trans (h p)),
    fun h => b (fun p => (molecularForms p m).1.symm.trans (h p))⟩

theorem reducibleDespiteQuantifier {X : Type} (p : X → Prop) (a : X) :
    (∀ x, p a ∧ (p x → p x)) ↔ meaning p (.atom a) :=
  ⟨fun h => (h a).1,fun h _ => ⟨h,id⟩⟩

-- A packet with matching arities. Work with the entire tuple as the argument.
theorem tuplePacket {L X : Type} {n : Nat} (val : L → Tuple X n → Prop) (p : L)
    (i : TestPair L) (rs : List (TestPair L))
    (rules : ∀ j ∈ i::rs, ∀ a, (val j.a a → val j.b a → val p a) ∧
      (val j.c a → val j.d a → ¬val p a)) :
    reductions (posTest val (i::rs)) (negTest val (i::rs)) (val p) := by
  constructor
  · rintro a ⟨j,m,h,k⟩
    exact (rules j m a).1 h k
  · rintro a ⟨j,m,h,k⟩
    exact (rules j m a).2 h k

theorem determinedTuple {L X : Type} {n : Nat} (val : L → Tuple X n → Prop)
    (models : Tuple X n → Prop) (p : L) (i : TestPair L) (rs : List (TestPair L))
    (rules : ∀ j ∈ i::rs, eligible models val j ∧ ∀ a,
      (val j.a a → val j.b a → val p a) ∧ (val j.c a → val j.d a → ¬val p a)) :
    ∃ a, models a ∧ ∀ q, reductions (posTest val (i::rs)) (negTest val (i::rs)) q →
      (val p a ↔ q a) := by
  have h := tuplePacket val p i rs (fun j x => (rules j x).2)
  have head : i ∈ i :: rs := List.mem_cons.mpr (.inl rfl)
  obtain ⟨a,u,g⟩ := (possiblePair models val i).mp (rules i head).1
  exact ⟨a,u,(separateConditions h a).mp (g.imp
    (fun e => ⟨i,head,e⟩) (fun e => ⟨i,head,e⟩))⟩

theorem introducingPairs {L X : Type} {n : Nat} {base ready : L → Prop}
    (val : L → Tuple X n → Prop) (models : Tuple X n → Prop)
    {ls : List L} (built : InChain base ready (Licensed val (eligible models val)) ls)
    (i : TestPair L) (rs : List (TestPair L)) (p : L) (fresh : ¬base p) (new : p ∉ ls)
    (old : ∀ a, (packet (i::rs)).prior a → base a ∨ a ∈ ls)
    (can : ∀ a, (packet (i::rs)).tests a → ready a)
    (allowed : ∀ j ∈ i::rs, eligible models val j ∧ ∀ x,
      (val j.a x → val j.b x → val p x) ∧ (val j.c x → val j.d x → ¬val p x)) :
    InChain base ready (Licensed val (eligible models val)) (p::ls) ∧
    ∃ a, models a ∧ ∀ q, reductions (posTest val (i::rs)) (negTest val (i::rs)) q →
      (val p a ↔ q a) :=
  ⟨(molecularPacket val _ built i rs p fresh new old can allowed).1,
    determinedTuple val models p i rs allowed⟩

end Reduction

theorem afterDropping {X : Type} (p : X → Prop) (a : X) :
    (∀ x, p a ∧ (p x → p x)) ↔ succeeds p (rowsFor (.atom a) true) := by
  exact (reducibleDespiteQuantifier p a).trans (molecularForms _ _).1.symm

theorem generalClauseAsDefinition {X L : Type} (val : L → X → Prop)
    {base ready : L → Prop} (poss : TestPair L → Prop)
    {ls : List L} (chain : InChain base ready (Licensed val poss) ls)
    (p q : L) (old : base p ∨ p ∈ ls) (new : ¬base q) (fresh : q ∉ ls)
    (defines : ∀ a, val q a ↔ ∀ x, val p a ∧ (val p x → val p x)) :
    InChain base ready (Licensed val poss) (q::ls) := by
  refine .add (g := definitionStep (.atom p)) chain new fresh ?_ ?_ ?_
  · refine .inl ⟨.atom p,rfl,fun a => ?_⟩
    exact (defines a).trans (reducibleDespiteQuantifier (val p) a)
  · intro k h
    have u : k = p := by simpa [Batch.prior,definitionStep,namesIn] using h
    exact u.symm ▸ old
  · simp [Batch.tests,definitionStep]

-- Different arities may occur inside the component formulas.
-- Every occurrence of the target nevertheless has one fixed tuple, as on p.460.
variable {L X : Type} {arity : L → Nat} {n : Nat}

abbrev Cond (X : Type) (arity : L → Nat) (n : Nat) := Molecular (Occurrence X arity n)
def partValue (V : Interpretation X arity) (f : Cond X arity n) (a : Tuple X n) :=
  meaning (atomValue V a) f

def bothRows (V : Interpretation X arity) (f g : Cond X arity n) (a : Tuple X n) :=
  succeeds (atomValue V a) (rowsFor (.both f g) true)

theorem twoPartsOfLaw (V : Interpretation X arity) (f g : Cond X arity n) (a : Tuple X n) :
    bothRows V f g a ↔ partValue V f a ∧ partValue V g a :=
  (mixedMolecule V a (.both f g)).1

def lawsAt (V : Interpretation X arity) (i : TestPair (Cond X arity n))
    (p : Tuple X n → Prop) (a : Tuple X n) :=
  (p a ∨ ¬ bothRows V i.a i.b a) ∧ (¬p a ∨ ¬ bothRows V i.c i.d a)

-- §14, p.460. Omit the clause that contains both signs of Q.
theorem droppingBothSigns (V : Interpretation X arity) (i : TestPair (Cond X arity n))
    (q r : Tuple X n → Prop) :
    (∀ a, lawsAt V i q a ∧ (q a ∨ ¬q a ∨ ¬r a)) ↔ ∀ a, lawsAt V i q a := by
  constructor
  · exact fun h a => (h a).1
  · exact fun h a => ⟨h a,(Classical.em (q a)).imp_right Or.inl⟩

theorem clausesAndPairs (V : Interpretation X arity) (i : TestPair (Cond X arity n))
    (p : Tuple X n → Prop) (a : Tuple X n) :
    lawsAt V i p a ↔
    (partValue V i.a a → partValue V i.b a → p a) ∧
    (partValue V i.c a → partValue V i.d a → ¬p a) := by
  rw [lawsAt,twoPartsOfLaw,twoPartsOfLaw]
  constructor
  · exact fun h => ⟨fun u v => h.1.resolve_right (fun k => k ⟨u,v⟩),
      fun u v => h.2.resolve_right (fun k => k ⟨u,v⟩)⟩
  · intro h
    exact ⟨Classical.or_iff_not_imp_left.mpr (fun no t => no (h.1 t.1 t.2)),
      Classical.or_iff_not_imp_left.mpr (fun no t => no (h.2 t.1 t.2))⟩

-- §14. Each of the clauses containing both signs can be dropped.
theorem threeClauseForms (V : Interpretation X arity) (q : Tuple X n → Prop)
    (i : TestPair (Cond X arity n)) (rs : List (TestPair (Cond X arity n)))
    (r : TestPair (Cond X arity n) → Tuple X n → Prop) :
    (∀ j ∈ i::rs, ∀ a, lawsAt V j q a ∧ (q a ∨ ¬q a ∨ ¬r j a)) ↔
    reductions (posTest (partValue V) (i::rs)) (negTest (partValue V) (i::rs)) q := by
  constructor
  · intro all
    have each (j) (m : j ∈ i::rs) (a : Tuple X n) :=
      (clausesAndPairs V j q a).mp ((droppingBothSigns V j q (r j)).mp (all j m) a)
    constructor
    · rintro a ⟨j,m,u,v⟩
      exact (each j m a).1 u v
    · rintro a ⟨j,m,u,v⟩
      exact (each j m a).2 u v
  · intro h j m
    apply (droppingBothSigns V j q (r j)).mpr
    exact fun a => (clausesAndPairs V j q a).mpr
      ⟨fun u v => h.1 a ⟨j,m,u,v⟩,fun u v => h.2 a ⟨j,m,u,v⟩⟩

def wholeTuple (p : L) : Cond X arity (arity p+1) :=
  .atom ⟨p,fun i => .inr i⟩

theorem allArguments (V : Interpretation X arity) (p : L) (a : Tuple X (arity p+1)) :
    partValue V (wholeTuple p) a ↔ V p a :=
  Iff.rfl

theorem differentArities (V : Interpretation X arity) (p : L)
    (i : TestPair (Cond X arity (arity p+1)))
    (rs : List (TestPair (Cond X arity (arity p+1))))
    (models : Tuple X (arity p+1) → Prop)
    (law : ∀ j ∈ i::rs, eligible models (partValue V) j ∧
      ∀ a, lawsAt V j (V p) a) :
    ∃ a, models a ∧ ∀ q, reductions (posTest (partValue V) (i::rs)) (negTest (partValue V) (i::rs)) q →
      (V p a ↔ q a) := by
  obtain ⟨a,h,g⟩ := determinedTuple (partValue V) models (wholeTuple p) i rs
    (fun j m => ⟨(law j m).1,fun a => (clausesAndPairs V j _ a).mp ((law j m).2 a)⟩)
  exact ⟨a,h,fun q r => (allArguments V p a).symm.trans (g q r)⟩

theorem restrictionsFromTheLaws (V : Interpretation X arity) (p : L)
    (i : TestPair (Cond X arity (arity p+1))) (rs : List (TestPair (Cond X arity (arity p+1))))
    (law : ∀ j ∈ i::rs, ∀ a, lawsAt V j (V p) a) :
    let u := posTest (partValue V) (i::rs)
    let v := negTest (partValue V) (i::rs)
    (∀ a, ¬(u a ∧ v a)) ∧
      ∀ a, (u a ∨ v a) ↔ ∀ q, reductions u v q → (V p a ↔ q a) := by
  intro u v
  have h : reductions u v (V p) := tuplePacket (partValue V) (wholeTuple p) i rs
    (fun j m a => (clausesAndPairs V j _ a).mp (law j m a))
  exact ⟨(factualContent _ _).mp ⟨_,h⟩,separateConditions h⟩

theorem namesForTheParts (V : Interpretation X arity) (p : L)
    (base ready : Cond X arity (arity p+1) → Prop)
    (models : Tuple X (arity p+1) → Prop)
    {ls : List (Cond X arity (arity p+1))}
    (built : InChain base ready (Licensed (partValue V) (eligible models (partValue V))) ls)
    (i : TestPair (Cond X arity (arity p+1))) (rs : List (TestPair (Cond X arity (arity p+1))))
    (unused : ∀ f, base f ∨ f ∈ ls → p ∉ descriptive (.matrix f))
    (old : ∀ f, (packet (i::rs)).prior f → base f ∨ f ∈ ls)
    (can : ∀ f, (packet (i::rs)).tests f → ready f)
    (law : ∀ j ∈ i::rs, eligible models (partValue V) j ∧ ∀ a, lawsAt V j (V p) a) :
    InChain base ready (Licensed (partValue V) (eligible models (partValue V))) (wholeTuple p::ls) ∧
      ∃ a, models a ∧ ∀ W : Interpretation X arity,
        (∀ q, q ≠ p → V q = W q) → (∀ j ∈ i::rs, ∀ b, lawsAt W j (W p) b) →
        (V p a ↔ W p a) := by
  have fresh : ¬(base (wholeTuple p) ∨ wholeTuple p ∈ ls) :=
    fun h => unused _ h (by simp [wholeTuple,descriptive,namesIn])
  obtain ⟨next,a,ok,determined⟩ := introducingPairs (partValue V) models built i rs (wholeTuple p)
      (fun h => fresh (.inl h)) (fun h => fresh (.inr h)) old can
      (fun j m => ⟨(law j m).1,fun b => (clausesAndPairs V j _ b).mp ((law j m).2 b)⟩)
  refine ⟨next,a,ok,?_⟩
  intro W agree alternate
  have transfer (j : TestPair (Cond X arity (arity p+1))) (m : j ∈ i::rs)
      (f : Cond X arity (arity p+1)) (hf : f ∈ [j.a,j.b,j.c,j.d]) (b : Tuple X (arity p+1)) :
      partValue V f b → partValue W f b := by
    have member : (packet (i::rs)).prior f :=
      rowPairs.mpr ⟨j,m,hf⟩
    exact (moleculeAgreement V W b f (fun q h => agree q
      (fun e => unused f (old f member) (e ▸ h)))).mp
  apply determined (W p)
  constructor
  · rintro b ⟨j,m,u,v⟩
    exact ((clausesAndPairs W j _ b).mp (alternate j m b)).1
      (transfer j m j.a (by simp) b u) (transfer j m j.b (by simp) b v)
  · rintro b ⟨j,m,u,v⟩
    exact ((clausesAndPairs W j _ b).mp (alternate j m b)).2
      (transfer j m j.c (by simp) b u) (transfer j m j.d (by simp) b v)

-- §145, "qualM, farbM". Substitute ErM before translating back.
theorem colourInTheBranch {B : Type} (branch : Rel B → Rel E)
    (context : (Rel B → Prop) → Prop) :
    context (fun r => dim 3 (colourGraph mode c (branch r) five)) ↔
    context (fun r => expressionFive mode c (branch r) five dim) :=
  colourElimination mode c five dim (fun q => context fun r => q (branch r))

-- At an indicated gap only the extension s at the corresponding source
-- position varies. Quantification over the colours does not vary i.
def atMostOneColour {F : Type} (s : F → Prop) :=
  ∀ y z, s y → s z → y = z

def oneSupplement {J F : Type} (target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J) (s : F → Prop) :=
  ∃ d, addedByAnalogy (fun _ => s) target rest good openCase i d ∧
    ∀ e, addedByAnalogy (fun _ => s) target rest good openCase i e → e = d

def readsSupplement {J F : Type} (target : J → F → Prop) (rest : J → Prop)
    (good openCase : Prop) (i : J) (f : Molecular F) :=
  ∀ s, atMostOneColour s → (meaning s f ↔ oneSupplement target rest good openCase i s)

-- Aufbau §§126(7), 135, 147. Testability and Meaning §6, definitions 7–8
-- and Theorem 2. Both the empty and all singleton extensions are tested.
theorem rowsForTheSupplement {J F : Type} (target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z)) (f : Molecular F) :
    readsSupplement target rest good openCase i f ↔
    (∀ row ∈ rowsFor f true, ∃ z, (true,z) ∈ row) ∧
    (∀ y, succeeds (fun z => z = y) (rowsFor f true)) := by
  have one (s : F → Prop) (single : atMostOneColour s) :
      oneSupplement target rest good openCase i s ↔ ∃ y, s y := by
    constructor
    · rintro ⟨y,b,_⟩
      exact ((correspondingPoints (fun _ => s) target rest good openCase i).mp
        ⟨y,b⟩).2.2.2.2
    · intro someValue
      exact isolatedAssignment (fun _ => s) target rest good openCase i single
        ⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2,someValue⟩
  constructor
  · intro rep
    constructor
    · intro row member
      apply Classical.byContradiction
      intro no
      let empty : F → Prop := fun _ => False
      have single : atMostOneColour empty := fun _ _ h => h.elim
      have success : succeeds empty (rowsFor f true) := by
        refine ⟨row,member,?_⟩
        rintro ⟨b,z⟩ h
        cases b
        · exact fun k => k
        · exact (no ⟨z,h⟩).elim
      obtain ⟨_,k⟩ := (one empty single).mp
        ((rep empty single).mp ((molecularForms empty f).1.mp success))
      exact k
    · intro y
      have single : atMostOneColour (fun z => z = y) := fun _ _ h k => h.trans k.symm
      exact (molecularForms _ f).1.mpr ((rep _ single).mpr
        ((one _ single).mpr ⟨y,rfl⟩))
  · rintro ⟨positive,each⟩ s single
    rw [one s single,← (molecularForms s f).1]
    constructor
    · rintro ⟨row,m,h⟩
      obtain ⟨z,u⟩ := positive row m
      exact ⟨z,h _ u⟩
    · rintro ⟨y,h⟩
      have eq : s = fun z => z = y :=
        funext fun z => propext ⟨fun k => single _ _ k h,fun e => e.symm ▸ h⟩
      rw [eq]
      exact each y

-- A nonempty finite disjunction in the existing vocabulary.
def listsColour {F : Type} (y : F) : List F → Molecular F
  | [] => .atom y
  | z :: zs => .neg (.both (.neg (.atom z)) (.neg (listsColour y zs)))

theorem finiteListForSupplement {J F : Type} (target : J → F → Prop)
    (rest : J → Prop) (good openCase : Prop) (i : J)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z)) (y : F) :
    (∃ f, readsSupplement target rest good openCase i f) ↔
      ∃ colours : List F, ∀ z, z ∈ colours := by
  have criterion := rowsForTheSupplement target rest good openCase i ready
  constructor
  · rintro ⟨f,rep⟩
    obtain ⟨positive,each⟩ := (criterion f).mp rep
    refine ⟨namesIn f,?_⟩
    intro z
    apply Classical.byContradiction
    intro missing
    have same := finiteDependence f (fun w => w = z) (fun _ => False)
      (fun w hw => ⟨fun e => missing (e ▸ hw),False.elim⟩)
    obtain ⟨row,m,pass⟩ :=
      (molecularForms _ f).1.mpr (same.mp ((molecularForms _ f).1.mp (each z)))
    obtain ⟨w,h⟩ := positive row m
    exact pass _ h
  · rintro ⟨colours,all⟩
    have check (s : F → Prop) (cs : List F) :
        meaning s (listsColour y cs) ↔ s y ∨ ∃ z ∈ cs, s z := by
      induction cs with
      | nil => simp [meaning,listsColour]
      | cons z zs ih =>
        simp only [listsColour,meaning,ih]
        constructor
        · intro h
          by_cases k : s z
          · exact .inr ⟨z,List.mem_cons.mpr (.inl rfl),k⟩
          have l := Classical.byContradiction (fun n => h ⟨k,n⟩)
          exact l.imp_right fun ⟨w,m,v⟩ => ⟨w,List.mem_cons.mpr (.inr m),v⟩
        · rintro (a|⟨w,m,v⟩) ⟨b,c⟩
          · exact c (.inl a)
          rcases List.mem_cons.mp m with rfl|d
          · exact b v
          · exact c (.inr ⟨_,d,v⟩)
    refine ⟨listsColour y colours,?_⟩
    intro s single
    rw [check]
    constructor
    · intro val
      have any : ∃ z, s z := val.elim (fun u => ⟨_,u⟩) (fun ⟨z,_,u⟩ => ⟨z,u⟩)
      exact isolatedAssignment (fun _ => s) target rest good openCase i single
        ⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2,any⟩
    · rintro ⟨z,u,_⟩
      exact .inr ⟨z,all z,u.2.2.2.2⟩

-- A reliable report supplies the very positive literal in every successful row.
theorem reportedColourInRows {A J F : Type} (says reliable acquainted : A → J × F → Prop)
    (source target : J → F → Prop)
    (content : ∀ a p, reliable a p → says a p → source p.1 p.2)
    (news : ∀ a p, reliable a p → says a p → acquainted a p)
    (rest : J → Prop) (good openCase : Prop) (i : J)
    (ready : good ∧ openCase ∧ rest i ∧ (∀ z, ¬ target i z))
    (single : atMostOneColour (source i)) (given : ∃ y a, says a (i,y) ∧ reliable a (i,y))
    (f : Molecular F) (rep : readsSupplement target rest good openCase i f) :
    ∃ y a, acquainted a (i,y) ∧ says a (i,y) ∧ reliable a (i,y) ∧
      addedByAnalogy source target rest good openCase i y ∧
      succeeds (source i) (rowsFor f true) ∧
      ∀ row ∈ rowsFor f true, (∀ t ∈ row, signed (source i) t) →
        ∀ z, (true,z) ∈ row ↔ z = y := by
  obtain ⟨y,witness⟩ := given
  obtain ⟨added,a,k,h,r⟩ := testimonyAtAPoint says reliable acquainted source target content news
    rest good openCase i y ready witness
  obtain ⟨positive,each⟩ :=
    (rowsForTheSupplement target rest good openCase i ready f).mp rep
  have eq (z : F) : source i z ↔ z = y :=
    ⟨fun u => single _ _ u added.2.2.2.2,fun e => e.symm ▸ added.2.2.2.2⟩
  refine ⟨y,a,k,h,r,added,?_,?_⟩
  · rw [show source i = fun z => z = y from funext fun z => propext (eq z)]
    exact each y
  · intro row m pass z
    obtain ⟨d,u⟩ := positive row m
    have e := (eq d).mp (pass _ u)
    exact ⟨fun j => (eq z).mp (pass _ j),fun v => (e.trans v.symm) ▸ u⟩

end Synthesis.Carnap
