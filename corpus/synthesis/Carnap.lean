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
    hidden (u,w u) ∧ ¬inFront v inside (u,w u) ∧ paint (u,w u) = K ∧
    colours (rawEdge mode c p) (visual mode c five p) K ∧ K a := by
  have seen : seenSpot v (t,w t) := ⟨x,a,r,ray,source⟩
  obtain ⟨_,h,k,eq⟩ := lineColours v inside w all openView paint constant seen miss
  rw [source] at atPoint
  rw [colourClasses] at colour
  exact ⟨h,k,eq.trans atPoint,colour,ka⟩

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
  prior : L → Prop
  tests : L → Prop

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
  prior x := ∃ i, i ∈ rs ∧ (x = i.a ∨ x = i.b ∨ x = i.c ∨ x = i.d)
  tests x := ∃ i, i ∈ rs ∧ (x = i.a ∨ x = i.c)

def posTest {L : Type} (val : L → X → Prop) (rs : List (TestPair L)) (x : X) :=
  ∃ i, i ∈ rs ∧ val i.a x ∧ val i.b x

def negTest {L : Type} (val : L → X → Prop) (rs : List (TestPair L)) (x : X) :=
  ∃ i, i ∈ rs ∧ val i.c x ∧ val i.d x

theorem groupResults {L : Type} {obs ready : L → Prop} {use : Batch L → L → Prop}
    (val : L → X → Prop) {p : L} (rs : List (TestPair L))
    (admitStep : use (packet rs) p)
    (old : ∀ a, (packet rs).prior a → GroupChain obs ready use a)
    (can : ∀ a, (packet rs).tests a → ready a)
    (rules : ∀ i, i ∈ rs → ∀ x, (val i.a x → val i.b x → val p x) ∧
      (val i.c x → val i.d x → ¬val p x)) :
    GroupChain obs ready use p ∧ GroupChain obs (fun _ => True) use p ∧
    ∀ x, ¬ (posTest val rs x ∧ negTest val rs x) ∧
      ((posTest val rs x ∨ negTest val rs x) ↔
        ∀ q, reductions (posTest val rs) (negTest val rs) q → (val p x ↔ q x)) := by
  have m := GroupChain.via admitStep old can
  have h : reductions (posTest val rs) (negTest val rs) (val p) := by
    apply (clauses _ _ _ (fun _ => False)).mp
    intro x
    rcases Classical.em (val p x) with y | n
    · refine ⟨.inl y,.inr ?_,.inl y⟩
      rintro ⟨i,hi,c,d⟩
      exact (rules i hi x).2 c d y
    · refine ⟨.inr ?_,.inl n,.inr (.inl n)⟩
      rintro ⟨i,hi,a,b⟩
      exact n ((rules i hi x).1 a b)
  have s := (factualContent _ _).mp ⟨val p,h⟩
  exact ⟨m,groupConfirmation m,fun x => ⟨s x,separateConditions h x⟩⟩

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
