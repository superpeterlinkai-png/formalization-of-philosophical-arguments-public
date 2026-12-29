import PhilosophyLean.FregeRussellBooks

namespace Synthesis.Frege
open PhilosophyLean.Frege PhilosophyLean.Frege.Book

variable {A : Type}

/-- §§68, 73. Only the families actually obtained by equinumerosity
are reidentified as objects. The interpretation is explicit. -/
structure Representatives (A : Type) where
  rep : {e : (A → Prop) → Prop // ∃ f, numberExtension f = e} → A
  inj : ∀ x y, rep x = rep y → x = y

variable (r : Representatives A)

def num (F : A → Prop) := r.rep ⟨numberExtension F,F,rfl⟩
def zero := num r (fun a => a ≠ a)
def step (m n : A) :=
  ∃ (F : A → Prop) (a : A), F a ∧ num r (without F a) = m ∧ num r F = n
def initial (n x : A) := Reach (step r) x n
def natural (n : A) := Reach (step r) (zero r) n

theorem numberIdentity (F G : A → Prop) :
    num r F = num r G ↔ Equinumerous F G := by
  constructor
  · intro eq
    exact equinumerousOfEqualNumberExtensions (congrArg Subtype.val (r.inj _ _ eq))
  · intro h
    exact congrArg r.rep (subEquality (equalNumberExtensions h))

theorem countZero (F : A → Prop) : num r F = zero r ↔ ∀ x, ¬ F x := by
  constructor
  · intro eq x hx
    obtain ⟨m⟩ := (numberIdentity r F (fun a => a ≠ a)).mp eq
    obtain ⟨y,_⟩ := m.hasRight ⟨x,hx⟩
    exact y.property rfl
  · intro empty
    exact congrArg (num r) (funext fun x => propext
      ⟨fun h => (empty x h).elim, fun h => (h rfl).elim⟩)

theorem startsAtZero :
    (∀ x, ¬ step r x (zero r)) ∧ step r (zero r) (num r (fun a => a = zero r)) := by
  constructor
  · rintro _ ⟨F,a,ha,_,h⟩
    exact (countZero r F).mp h a ha
  · exact ⟨fun a => a = zero r,zero r,rfl,(countZero r _).mpr (fun _ h => h.2 h.1),rfl⟩

theorem twoDirections {a b c : A} :
    (step r a b → step r a c → b = c) ∧
    (step r b a → step r c a → b = c) := by
  constructor
  · rintro ⟨F,x,hx,fx,rfl⟩ ⟨G,y,hy,gy,rfl⟩
    exact (numberIdentity r F G).mpr
      (restorePoint hx hy ((numberIdentity r _ _).mp (fx.trans gy.symm)))
  · rintro ⟨F,x,hx,rfl,fx⟩ ⟨G,y,hy,rfl,gy⟩
    exact (numberIdentity r _ _).mpr
      (cancelPoint hx hy ((numberIdentity r F G).mp (fx.trans gy.symm)))

theorem oneObject (F : A → Prop) :
    num r F = num r (fun x => x = zero r) ↔
      ∃ a, F a ∧ ∀ x, F x → x = a := by
  have one := (startsAtZero r).2
  constructor
  · intro eq
    have nonempty : ∃ a, F a := by
      apply Classical.byContradiction
      intro empty
      have h := (countZero r F).mpr (fun x hx => empty ⟨x,hx⟩)
      exact (startsAtZero r).1 _ ((eq.symm.trans h) ▸ one)
    obtain ⟨a,ha⟩ := nonempty
    have s : step r (num r (without F a)) (num r (fun x => x = zero r)) :=
      ⟨F,a,ha,rfl,eq⟩
    have h := (countZero r _).mp ((twoDirections r).2 s one)
    exact ⟨a,ha,fun x hx => Classical.byContradiction (fun ne => h x ⟨hx,ne⟩)⟩
  · rintro ⟨a,ha,only⟩
    have empty := (countZero r (without F a)).mpr (fun x h => h.2 (only x h.1))
    exact (twoDirections r).1 ⟨F,a,ha,empty,rfl⟩ one

theorem earlierNumber (F : A → Prop) :
    num r F ≠ zero r ↔ ∃ m, step r m (num r F) := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro none
    exact ne ((countZero r F).mpr (fun a h => none ⟨_,F,a,h,rfl,rfl⟩))
  · rintro ⟨m,s⟩ eq
    exact (startsAtZero r).1 m (eq ▸ s)

section Sequence

variable {R : A → A → Prop} {x y z : A}

theorem inheritsAlong {P : A → Prop} (p : P x) (h : Hereditary R P)
    (f : Follows R x y) : P y :=
  f P (fun z e => h x z p e) h

theorem firstStep (e : R x y) : Follows R x y := edge e

theorem followsHereditary (R : A → A → Prop) (x : A) :
    Hereditary R (Follows R x) :=
  fun _ _ f e => followStep f e

theorem joinPaths (p : Follows R x y) (q : Follows R y z) : Follows R x z :=
  inheritsAlong p (followsHereditary R x) q

theorem extendPath (p : Reach R x y) (e : R y z) : Follows R x z := by
  rcases p with rfl|p
  · exact firstStep e
  · exact followsHereditary R x y z p e

end Sequence

theorem transmission (P : A → Prop) {a b : A}
    (p : P a) (her : Hereditary (step r) P) (path : Reach (step r) a b) : P b := by
  rcases path with eq|f
  · exact eq ▸ p
  · exact inheritsAlong p her f

theorem fromZero (P : A → Prop) (base : P (zero r))
    (her : Hereditary (step r) P) : ∀ n, natural r n → P n :=
  fun _ path => transmission r P base her path

theorem finalLink {a b : A} :
    Follows (step r) a b ↔ ∃ d, Reach (step r) a d ∧ step r d b := by
  constructor
  · intro h
    apply h (fun y => ∃ d, Reach (step r) a d ∧ step r d y)
    · exact fun _ e => ⟨a,Or.inl rfl,e⟩
    · rintro _ _ ⟨d,p,e⟩ f
      exact ⟨_,Or.inr (extendPath p e),f⟩
  · rintro ⟨d,p,e⟩
    exact extendPath p e

theorem noReturn {a : A} (h : natural r a) : ¬ Follows (step r) a a := by
  refine fromZero r (fun x => ¬ Follows (step r) x x) ?_ ?_ a h
  · intro cycle
    obtain ⟨x,_,s⟩ := (finalLink r).mp cycle
    exact (startsAtZero r).1 x s
  · intro d t ih e cycle
    obtain ⟨k,path,s⟩ := (finalLink r).mp cycle
    have eq := (twoDirections r).2 e s
    subst k
    apply ih
    rcases path with eq|f
    · subst t
      exact firstStep e
    · exact joinPaths (firstStep e) f

theorem deleteLast {d a : A} (ha : natural r a) (e : step r d a) :
    without (initial r a) a = initial r d := by
  funext x
  apply propext
  constructor
  · rintro ⟨path,ne⟩
    obtain ⟨y,part,last⟩ := (finalLink r).mp (path.resolve_left ne)
    have eq := (twoDirections r).2 last e
    exact eq ▸ part
  · intro path
    refine ⟨Or.inr (extendPath path e),?_⟩
    intro atEnd
    subst x
    exact noReturn r ha (extendPath path e)

theorem countSegment {n : A} (hn : natural r n) :
    step r n (num r (initial r n)) := by
  suffices natural r n ∧ step r n (num r (initial r n)) from this.2
  refine fromZero r (fun a => natural r a ∧ step r a (num r (initial r a))) ?_ ?_ n hn
  · have eq : initial r (zero r) = (fun a => a = zero r) := by
      funext x
      apply propext
      refine ⟨?_,Or.inl⟩
      rintro (same|path)
      · exact same
      · obtain ⟨y,_,s⟩ := (finalLink r).mp path
        exact ((startsAtZero r).1 y s).elim
    dsimp only
    rw [eq]
    exact ⟨Or.inl rfl,(startsAtZero r).2⟩
  · intro d a ih e
    have ha : natural r a := Or.inr (extendPath ih.1 e)
    refine ⟨ha,initial r a,a,Or.inl rfl,?_,rfl⟩
    rw [deleteLast r ha e]
    exact (twoDirections r).1 ih.2 e

theorem finiteSuccessor {n : A} (h : natural r n) :
    natural r (num r (initial r n)) ∧ num r (initial r n) ≠ n ∧
    ∀ x, step r n x ↔ x = num r (initial r n) := by
  have s := countSegment r h
  refine ⟨Or.inr (extendPath h s),?_,?_⟩
  · intro eq
    rw [eq] at s
    exact noReturn r h (firstStep s)
  exact fun x => ⟨fun t => (twoDirections r).1 t s,fun eq => eq.symm ▸ s⟩

theorem moveOnePlace :
    Equinumerous (natural r) (without (natural r) (zero r)) := by
  refine ⟨{ relates := fun x y => step r x.val y.val
            hasRight := ?_
            hasLeft := ?_
            uniqueRight := fun s t => subEquality ((twoDirections r).1 s t)
            uniqueLeft := fun s t => subEquality ((twoDirections r).2 s t) }⟩
  · intro x
    obtain ⟨h,_,unique⟩ := finiteSuccessor r x.property
    have s := (unique _).mpr rfl
    exact ⟨⟨_,h,fun e =>
      (startsAtZero r).1 _ (e ▸ s)⟩,s⟩
  · intro y
    obtain ⟨d,p,s⟩ := (finalLink r).mp (y.property.1.resolve_left (Ne.symm y.property.2))
    exact ⟨⟨d,p⟩,s⟩

theorem numberOfFinite :
    step r (num r (natural r)) (num r (natural r)) ∧
    ¬ natural r (num r (natural r)) := by
  have eq := (numberIdentity r _ _).mpr (moveOnePlace r)
  have s : step r (num r (natural r)) (num r (natural r)) :=
    ⟨natural r,zero r,Or.inl rfl,eq.symm,rfl⟩
  exact ⟨s,fun h => noReturn r h (firstStep s)⟩

theorem recognizeInfinite (F : A → Prop) :
    (num r F = num r (natural r) ↔ Equinumerous F (natural r)) ∧
    (Equinumerous F (natural r) → ¬ natural r (num r F)) := by
  have e := numberIdentity r F (natural r)
  refine ⟨e,fun h => ?_⟩
  rw [e.mpr h]
  exact (numberOfFinite r).2

theorem sameArgument {x y : A} (eq : x = y) (P : A → Prop) :
    P x ↔ P y := by rw [eq]

theorem substituteNumber (F G : A → Prop) :
    Equinumerous F G ↔ ∀ P : A → Prop, P (num r F) ↔ P (num r G) := by
  constructor
  · intro h
    exact sameArgument ((numberIdentity r F G).mpr h)
  · intro h
    exact (numberIdentity r F G).mp ((h (fun x => num r F = x)).mp rfl)

theorem countAgain (F G : A → Prop) (eq : Equinumerous F G)
    (hn : natural r (num r F)) :
    natural r (num r G) ∧ step r (num r G) (num r (initial r (num r F))) ∧
      num r (initial r (num r F)) = num r (initial r (num r G)) := by
  have sub := (substituteNumber r F G).mp eq
  have hg := (sub (natural r)).mp hn
  have next := (sub (fun x => step r x (num r (initial r (num r F))))).mp
    (countSegment r hn)
  exact ⟨hg,next,(twoDirections r).1 next (countSegment r hg)⟩


theorem indirectReplacement {Clause Thought : Type} (T : Clause → Thought)
    (B : Thought → Prop) {p q : Clause} (h : T p = T q) :
    B (T p) ↔ B (T q) := sameArgument h B

theorem graspedContent {Clause Thought : Type} (T : Clause → Thought)
    (grasp judge : Thought → Prop) {p q : Clause} (same : T q = T p)
    (g : grasp (T q)) (j : judge (T p)) : grasp (T q) ∧ judge (T q) :=
  ⟨g,(indirectReplacement T judge same).mpr j⟩

-- Der Gedanke 64, 76. D fixes the other circumstances of the utterance.
theorem dayOfUtterance {T : Type} (D : Int → T) (d : Int) :
    D d = D (d+1-1) ∧ ∀ B : T → Prop, B (D d) ↔ B (D (d+1-1)) := by
  have same : D d = D (d+1-1) := congrArg D (by omega)
  exact ⟨same,fun B => indirectReplacement D B same⟩

theorem leavesInSeason {T : Type} (D : Int → T) (d t : Int) (V : T → Prop)
    (green : V (D d)) (later : ¬V (D t)) :
    V (D (d+1-1)) ∧ D t ≠ D d :=
  ⟨((dayOfUtterance D d).2 V).mp green,fun h => later (h.symm ▸ green)⟩

theorem lingens {T : Type} {p q i : T} {K R : Prop}
    (common : p = q) (understands : K) (recognize : K ∧ i = q → R) (miss : ¬R) :
    i ≠ p ∧ i ≠ q := by
  have ne : i ≠ q := fun h => miss (recognize ⟨understands,h⟩)
  exact ⟨fun h => ne (h.trans common),ne⟩

theorem lauben {T : Type} {p q i r : T} {K R : Prop}
    (common : p = q) (understands : K) (recognize : K ∧ i = q → R) (miss : ¬R)
    (grasp : T → Prop) (shared : grasp i) (own : ¬grasp r) :
    i ≠ r ∧ i ≠ p :=
  ⟨fun eq => own ((sameArgument eq grasp).mp shared),
    (lingens common understands recognize miss).1⟩

structure Composition (T : Type) where
  val : T → Prop
  pair : T → T → T
  deny : T → T
  conjunction : ∀ a b, val (pair a b) ↔ val a ∧ val b
  negative : ∀ a, val (deny a) ↔ ¬ val a

variable {T : Type} (c : Composition T)

theorem negativeAnswer (a b : T) (h : c.val a) :
    c.val (c.deny (c.pair a b)) ↔ ¬ c.val b := by
  rw [c.negative, c.conjunction]
  exact ⟨fun n hb => n ⟨h,hb⟩, fun n h' => n h'.2⟩

def hyp (a b : T) := c.deny (c.pair (c.deny a) b)

theorem hypotheticalTruth (a b : T) : c.val (hyp c a b) ↔ (c.val b → c.val a) := by
  unfold hyp
  by_cases ha : c.val a
  · exact ⟨fun _ _ => ha,fun _ => (c.negative _).mpr (fun both =>
      (c.negative _).mp ((c.conjunction _ _).mp both).1 ha)⟩
  · rw [negativeAnswer c _ _ ((c.negative a).mpr ha)]
    exact ⟨fun n hb => False.elim (n hb),fun f hb => ha (f hb)⟩

theorem hypotheticalChain {a b u : T} (first : c.val (hyp c b u))
    (second : c.val (hyp c a b)) : c.val (hyp c a u) ∧ (c.val u → c.val a) := by
  have f : c.val u → c.val a :=
    fun hu => (hypotheticalTruth c a b).mp second ((hypotheticalTruth c b u).mp first hu)
  exact ⟨(hypotheticalTruth c a u).mpr f,f⟩

theorem inheritedConditional (thought : A → T) {a b : A}
    (each : ∀ x y, step r x y → c.val (hyp c (thought y) (thought x)))
    (path : Reach (step r) a b) :
    c.val (hyp c (thought b) (thought a)) ∧ (c.val (thought a) → c.val (thought b)) := by
  have hereditary : Hereditary (step r) (fun x => c.val (thought x)) :=
    fun x y hx s => (hypotheticalTruth c _ _).mp (each x y s) hx
  have whole : c.val (thought a) → c.val (thought b) :=
    fun h => transmission r _ h hereditary path
  exact ⟨(hypotheticalTruth c _ _).mpr whole,whole⟩

theorem numberMembership {F G : A → Prop} (h : num r F = num r G) :
    ∀ H, Equinumerous H F ↔ Equinumerous H G := by
  intro H
  rw [← numberIdentity r H F, ← numberIdentity r H G, h]

variable (e : (A → Prop) → A)

def diagonal (x : A) := ∃ G, e G = x ∧ ¬ G x
def d := e (diagonal e)

theorem diagonalInstance (h : ¬ diagonal e (d e)) : diagonal e (d e) :=
  ⟨diagonal e, rfl, h⟩

theorem exceptionAtExtension :
    ∃ G, e G = d e ∧ diagonal e (d e) ∧ ¬ G (d e) := by
  have hd : diagonal e (d e) :=
    Classical.byContradiction fun h => h (diagonalInstance e h)
  obtain ⟨G,h,hn⟩ := hd
  exact ⟨G,h,⟨G,h,hn⟩,hn⟩

theorem failureOfVb :
    ¬∀ P Q, e P = e Q → ∀ x, P x ↔ Q x := by
  obtain ⟨G,h,hD,hG⟩ := exceptionAtExtension e
  exact fun vb => hG ((vb G (diagonal e) h (d e)).mpr hD)


-- Nachwort 262. Use a single pair of functions and their given courses.
def courseTest {Y : Type} (f g : A → Y) (α β : A) :=
  α = β ↔ ∀ x, x ≠ α ∧ x ≠ β → f x = g x

theorem forwardCourse {Y : Type} {f g : A → Y} {α β : A}
    (test : courseTest f g α β) (same : ∀ x, f x = g x) : α = β :=
  test.mpr (fun x _ => same x)

theorem twoReturns {Y : Type} {f g : A → Y} {α β : A}
    (test : courseTest f g α β) (same : α = β) (x : A) :
    (x ≠ α → f x = g x) ∧ (x ≠ β → f x = g x) ∧
    (f x ≠ g x → x = α ∧ x = β) := by
  have first : x ≠ α → f x = g x := fun n => test.mp same x ⟨n,same ▸ n⟩
  have second : x ≠ β → f x = g x := fun n => first (same.symm ▸ n)
  exact ⟨first,second,fun bad =>
    ⟨Classical.byContradiction (fun n => bad (first n)),
     Classical.byContradiction (fun n => bad (second n))⟩⟩

def localReturn (P Q : A → Prop) :=
  ∀ x, x ≠ e P → (P x ↔ Q x)

def diagonalReturn :=
  ∀ G, e G = d e → ¬ G (d e) → localReturn e (diagonal e) G

theorem revisedDifference (vb : diagonalReturn e) :
    ∃ G, e G = d e ∧ ¬ G (d e) ∧ G = without (diagonal e) (d e) ∧
      step r (num r G) (num r (diagonal e)) := by
  obtain ⟨G,h,hd,hg⟩ := exceptionAtExtension e
  have eq : G = without (diagonal e) (d e) := by
    funext x
    apply propext
    constructor
    · intro gx
      have ne : x ≠ d e := fun he => hg (he ▸ gx)
      exact ⟨(vb G h hg x ne).mpr gx,ne⟩
    · exact fun hx => (vb G h hg x hx.2).mp hx.1
  exact ⟨G,h,hg,eq,diagonal e,d e,hd,congrArg (num r) eq.symm,rfl⟩

def retrieved (P : A → Prop) := without P (e P)

theorem sameRetrieval {P Q : A → Prop} (vb : localReturn e P Q) (h : e P = e Q) :
    retrieved e P = retrieved e Q := by
  have eq : retrieved e P = retrieved e Q := by
    funext x
    apply propext
    exact ⟨fun hx => ⟨(vb x hx.2).mp hx.1,h ▸ hx.2⟩,
           fun hx => ⟨(vb x (h.symm ▸ hx.2)).mpr hx.1,h.symm ▸ hx.2⟩⟩
  exact eq

theorem revisedCount {P Q : A → Prop} (vb : localReturn e P Q) (h : e P = e Q) :
    retrieved e P = retrieved e Q ∧ num r (retrieved e P) = num r (retrieved e Q) ∧
    ∀ H, Equinumerous H (retrieved e P) ↔ Equinumerous H (retrieved e Q) := by
  have eq := sameRetrieval e vb h
  have equal := congrArg (num r) eq
  exact ⟨eq,equal,numberMembership r equal⟩

theorem comparisonOfRetrieved {P Q : A → Prop}
    (test : courseTest P Q (e P) (e Q)) :
    e P = e Q ↔ retrieved e P = retrieved e Q := by
  constructor
  · intro h
    have vb : localReturn e P Q := fun x n => Iff.of_eq ((twoReturns test h x).1 n)
    exact sameRetrieval e vb h
  · intro same
    apply test.mpr
    intro x ne
    have eq : retrieved e P x = retrieved e Q x := congrFun same x
    exact propext ⟨fun hp => (Iff.of_eq eq |>.mp ⟨hp,ne.1⟩).1,
      fun hq => (Iff.of_eq eq |>.mpr ⟨hq,ne.2⟩).1⟩

theorem recapturedArgument {P Q : A → Prop}
    (test : courseTest P Q (e P) (e Q)) (same : e P = e Q) :
    ¬retrieved e Q (e P) ∧ ∀ x, x ≠ e P → (retrieved e Q x ↔ P x) := by
  rw [← (comparisonOfRetrieved e test).mp same]
  exact ⟨fun h => h.2 rfl,fun _ ne => ⟨fun h => h.1,fun p => ⟨p,ne⟩⟩⟩

theorem countAtException (vb : diagonalReturn e) :
    ∃ G, e G = d e ∧ num r (retrieved e (diagonal e)) = num r G ∧
      num r (retrieved e G) = num r G ∧
      step r (num r (retrieved e (diagonal e))) (num r (diagonal e)) ∧
      (natural r (num r (retrieved e (diagonal e))) →
       num r (retrieved e (diagonal e)) ≠ num r (diagonal e)) := by
  obtain ⟨G,h,hg,g,s⟩ := revisedDifference r e vb
  have eq : num r (retrieved e (diagonal e)) = num r G := congrArg (num r) g.symm
  have both := (revisedCount r e (vb G h hg) h.symm).2.1.symm
  refine ⟨G,h,eq,both.trans eq,?_,?_⟩
  · rw [eq]
    exact s
  · rw [eq]
    intro hn same
    rw [← same] at s
    exact noReturn r hn (firstStep s)

-- GGA I §11 and the calculations of the Nachwort, 263–265.
def sole (a x : A) := a = x
def one := num r (fun x => x = zero r)
variable (det : A → A)
def sixth := ∀ a, det (e (sole a)) = a

theorem oneByDescription (six : sixth e det) :
    (∀ a b, e (sole a) = e (sole b) ↔ a = b) ∧
    ∀ t f, e (sole t) = t ∧ e (sole f) = f → det t = t ∧ det f = f := by
  have fixed := fun x (h : e (sole x) = x) => (congrArg det h.symm).trans (six x)
  refine ⟨fun a b => ⟨fun h => ?_,fun h => congrArg (fun x => e (sole x)) h⟩,
    fun t f h => ⟨fixed t h.1,fixed f h.2⟩⟩
  exact (six a).symm.trans ((congrArg det h).trans (six b))

variable (P : A → Prop)

theorem emptyDescription (empty : ∀ x, ¬P x)
    (test : courseTest P (sole (e P)) (e P) (e (sole (e P)))) :
    e P = e (sole (e P)) ∧
      (∀ det : A → A, sixth e det → det (e P) = e P ∧ ∀ a, e (sole a) = e P → a = e P) := by
  have eq := test.mpr fun x n => propext
    ⟨fun hx => (empty x hx).elim,fun h => (n.1 (Eq.symm h)).elim⟩
  exact ⟨eq,fun d six => ⟨(congrArg d eq).trans (six (e P)),
    fun a h => ((oneByDescription e d six).1 a (e P)).mp (h.trans eq)⟩⟩

theorem ownOnly (own : ∀ x, P x ↔ e P = x)
    (test : courseTest P (sole (e P)) (e P) (e (sole (e P)))) (six : sixth e det) :
    det (e P) = e P ∧ num r P = one r ∧ num r (retrieved e P) = zero r := by
  have eq := forwardCourse test (fun x => propext (own x))
  exact ⟨(congrArg det eq).trans (six (e P)),
    (oneObject r P).mpr ⟨e P,(own _).mpr rfl,fun x h => ((own x).mp h).symm⟩,
    (countZero r _).mpr fun x h => h.2 ((own x).mp h.1).symm⟩

theorem otherOnly (a : A) (ne : a ≠ e P)
    (other : ∀ x, x ≠ e P → (P x ↔ a = x))
    (test : courseTest P (sole a) (e P) (e (sole a))) (six : sixth e det) :
    e P = e (sole a) ∧ det (e P) = a ∧ num r (retrieved e P) = one r := by
  have eq := test.mpr fun x n => propext (other x n.1)
  exact ⟨eq,(congrArg det eq).trans (six a),
    (oneObject r _).mpr ⟨a,⟨(other a ne).mpr rfl,ne⟩,fun x h => ((other x h.2).mp h.1).symm⟩⟩

theorem withOrWithoutCourse (a : A) (ne : a ≠ e P)
    (other : ∀ x, x ≠ e P → (P x ↔ a = x))
    (test : courseTest P (sole a) (e P) (e (sole a))) (six : sixth e det) :
    det (e P) = a ∧ num r (retrieved e P) = one r ∧
    (P (e P) → step r (one r) (num r P)) ∧ (¬ P (e P) → num r P = one r) := by
  obtain ⟨_,w,n⟩ := otherOnly r e det P a ne other test six
  refine ⟨w,n,fun h => ⟨P,e P,h,n,rfl⟩,fun h => ?_⟩
  have all : P = retrieved e P := funext fun x => propext
    ⟨fun hx => ⟨hx,fun eq => h (eq ▸ hx)⟩,fun hx => hx.1⟩
  exact (congrArg (num r) all).trans n

theorem manyOutside {a b : A} (ne : a ≠ b) (ha : retrieved e P a) (hb : retrieved e P b)
    (test : ∀ c, courseTest P (sole c) (e P) (e (sole c)))
    (defaultVal : (¬∃ c, e (sole c) = e P) → det (e P) = e P) :
    (¬∃ c, e (sole c) = e P) ∧ det (e P) = e P ∧ num r (retrieved e P) ≠ one r := by
  have no : ¬∃ c, e (sole c) = e P := by
    rintro ⟨c,h⟩
    have same := fun x => (twoReturns (test c) h.symm x).1
    have ca : c = a := (Iff.of_eq (same a ha.2)).mp ha.1
    have cb : c = b := (Iff.of_eq (same b hb.2)).mp hb.1
    exact ne (ca.symm.trans cb)
  refine ⟨no,defaultVal no,fun eq => ?_⟩
  obtain ⟨_,_,unique⟩ := (oneObject r _).mp eq
  exact ne ((unique a ha).trans (unique b hb).symm)

theorem substitutionInReturn {x : A} (ne : x ≠ e P) :
    ∀ F : Prop → Prop, F (P x) ↔ F (retrieved e P x) := by
  have self : courseTest P P (e P) (e P) := ⟨fun _ _ _ => rfl,fun _ => rfl⟩
  have h := (recapturedArgument e self rfl).2 x ne
  exact fun F => sameArgument (propext h.symm) F

variable (read : A → A → Prop)
def opposite (x : A) := ¬read x x
def atCourse (x : A) := read x (e (opposite read))

theorem blockedSubstitution
    (ret : ∀ x, atCourse e read x ↔ retrieved e (opposite read) x) :
    let h := e (opposite read)
    opposite read h ∧ ¬atCourse e read h ∧
    ∀ x, (opposite read x ∧ ¬atCourse e read x) ↔ x = h := by
  intro h
  have neg : ¬atCourse e read h := fun r => ((ret h).mp r).2 rfl
  refine ⟨neg,neg,fun x => ⟨fun hyp => ?_,?_⟩⟩
  · apply Classical.byContradiction
    intro nx
    exact hyp.2 ((ret x).mpr ((substitutionInReturn e (opposite read) nx id).mp hyp.1))
  · rintro rfl
    exact ⟨neg,neg⟩

theorem diagonalNumber
    (ret : ∀ x, atCourse e read x ↔ retrieved e (opposite read) x) :
    step r (num r (atCourse e read)) (num r (opposite read)) ∧
    (natural r (num r (atCourse e read)) → num r (atCourse e read) ≠ num r (opposite read)) := by
  have edge : step r (num r (atCourse e read)) (num r (opposite read)) :=
    ⟨opposite read,e (opposite read),(blockedSubstitution e read ret).1,
      congrArg (num r) (show retrieved e (opposite read) = atCourse e read from
        funext fun x => propext (ret x).symm),rfl⟩
  refine ⟨edge,fun n eq => ?_⟩
  rw [← eq] at edge
  exact noReturn r n (firstStep edge)

-- Objects taken as arguments of the counting function, GGA I §§39–43.
def similarAt (χ : A → A → Prop) (u v : A) := Equinumerous (χ v) (χ u)
def counted (χ : A → A → Prop) (u : A) := e (similarAt χ u)
def testOnNumbers (χ : A → A → Prop) (u v : A) :=
  courseTest (similarAt χ u) (similarAt χ v) (counted e χ u) (counted e χ v)

variable (χ : A → A → Prop) (u v : A)

theorem equalFamilies :
    similarAt χ u = similarAt χ v ↔ Equinumerous (χ u) (χ v) := by
  constructor
  · intro same
    have self : similarAt χ u u := equinumerousOfEqualNumberExtensions rfl
    rw [same] at self
    exact self
  · intro pair
    exact funext fun w => propext (sameMembersOfNumberExtension pair (χ w))

theorem differentAtTwoArguments (diff : ¬ Equinumerous (χ u) (χ v)) :
    u ≠ v ∧ similarAt χ u u ≠ similarAt χ v u ∧ similarAt χ u v ≠ similarAt χ v v := by
  have atU : similarAt χ u u := equinumerousOfEqualNumberExtensions rfl
  have atV : similarAt χ v v := equinumerousOfEqualNumberExtensions rfl
  refine ⟨?_,fun h => diff (h ▸ atU : similarAt χ v u),?_⟩
  · exact fun eq => diff (by rw [eq]; exact equinumerousOfEqualNumberExtensions rfl)
  · intro h
    obtain ⟨m⟩ := (h.symm ▸ atV : similarAt χ u v)
    exact diff ⟨m.reverse⟩

theorem criterionOnNumbers (pair : testOnNumbers e χ u v) :
    counted e χ u = counted e χ v ↔ Equinumerous (χ u) (χ v) := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro n
    obtain ⟨ne,h,k⟩ := differentAtTwoArguments χ u v n
    have a := (twoReturns pair eq u).2.2 h
    have b := (twoReturns pair eq v).2.2 k
    exact ne (a.1.trans b.1.symm)
  · exact fun p => forwardCourse pair (congrFun ((equalFamilies χ u v).mpr p))

theorem objectsRepresentingFamilies (pair : testOnNumbers e χ u v) :
    (counted e χ u = counted e χ v ↔ num r (χ u) = num r (χ v)) ∧
    (counted e χ u = counted e χ v ↔ ∀ F : A → Prop, F (num r (χ u)) ↔ F (num r (χ v))) :=
  ⟨(criterionOnNumbers e χ u v pair).trans (numberIdentity r _ _).symm,
    (criterionOnNumbers e χ u v pair).trans (substituteNumber r _ _)⟩

theorem zeroByTheReader (empty : ∀ x, ¬ χ u x) (pair : testOnNumbers e χ u v) :
    counted e χ u = counted e χ v ↔ ∀ x, ¬ χ v x := by
  rw [(objectsRepresentingFamilies r e χ u v pair).1,(countZero r _).mpr empty,eq_comm,countZero]

theorem codedEmpty (empty : ∀ x, ¬ P x) (six : sixth e det)
    (test : courseTest P (sole (e P)) (e P) (e (sole (e P))))
    (ret : χ (e P) = retrieved e P)
    (pair : testOnNumbers e χ (e P) v) :
    det (e P) = e P ∧ (counted e χ (det (e P)) = counted e χ v ↔ ∀ x, ¬ χ v x) := by
  have nil : ∀ x, ¬ χ (e P) x := by rw [ret]; exact fun x h => empty x h.1
  have chosen := ((emptyDescription e P empty test).2 det six).1
  rw [chosen]
  exact ⟨rfl,
    zeroByTheReader r e χ (e P) v nil pair⟩

theorem soleAtTheNumber (z : A) (ret : χ (e (sole z)) = retrieved e (sole z)) :
    (num r (χ (e (sole z))) = one r ↔ z ≠ e (sole z)) ∧
    (num r (χ (e (sole z))) = zero r ↔ z = e (sole z)) := by
  rw [ret]
  constructor
  · rw [one,oneObject]
    constructor
    · rintro ⟨a,⟨eq,n⟩,_⟩
      exact fun bad => n ((show z = a from eq).symm.trans bad)
    · exact fun n => ⟨z,⟨rfl,n⟩,fun x h => (show z = x from h.1).symm⟩
  · rw [countZero]
    exact ⟨fun h => Classical.byContradiction fun n => h z ⟨rfl,n⟩,
      fun eq _ h => h.2 ((show z = _ from h.1).symm.trans eq)⟩

theorem countZeroItself (empty : ∀ x, ¬ χ u x)
    (ret : χ (e (sole (counted e χ u))) = retrieved e (sole (counted e χ u)))
    (pair : testOnNumbers e χ u (e (sole (counted e χ u)))) :
    let z := counted e χ u
    let y := e (sole z)
    (counted e χ y = z ↔ z = y) ∧ (z ≠ y → step r (zero r) (num r (χ y))) := by
  intro z y
  obtain ⟨single,nil⟩ := soleAtTheNumber r e χ z ret
  have eq := zeroByTheReader r e χ u y empty pair
  constructor
  · exact (eq_comm.trans eq).trans ((countZero r (χ y)).symm.trans nil)
  · intro ne
    rw [single.mpr ne]
    exact (startsAtZero r).2

theorem secondEmptyCode (empty : ∀ x, ¬ P x)
    (test : courseTest P (sole (e P)) (e P) (e (sole (e P))))
    (ret : χ (e P) = retrieved e P)
    (family : courseTest (similarAt χ (e P)) P (counted e χ (e P)) (e P)) :
    counted e χ (e P) ≠ e P ↔ ∃ v, v ≠ e P ∧ ∀ x, ¬ χ v x := by
  have nil : ∀ x, ¬ χ (e P) x := by rw [ret]; exact fun x h => empty x h.1
  have eq : ∀ v, similarAt χ (e P) v ↔ ∀ x, ¬ χ v x := by
    intro v
    change Equinumerous _ _ ↔ _
    rw [← numberIdentity r, (countZero r _).mpr nil,countZero]
  constructor
  · intro diff
    apply Classical.byContradiction
    intro none
    have only : similarAt χ (e P) = sole (e P) := by
      funext v
      apply propext
      exact (eq v).trans ⟨fun h => Classical.byContradiction
        (fun n => none ⟨v,Ne.symm n,h⟩),fun h => (show e P = v from h) ▸ nil⟩
    apply diff
    unfold counted
    rw [only]
    exact (emptyDescription e P empty test).1.symm
  · rintro ⟨v,n,h⟩ same
    exact empty v ((twoReturns family same v).2.1 n ▸ (eq v).mpr h : P v)

theorem distinctBeginning (empty : ∀ x, ¬ P x)
    (test : courseTest P (sole (e P)) (e P) (e (sole (e P))))
    (ret : χ (e P) = retrieved e P)
    (family : courseTest (similarAt χ (e P)) P (counted e χ (e P)) (e P))
    (atZero : courseTest P (sole (counted e χ (e P))) (e P) (e (sole (counted e χ (e P)))))
    (oneReturn : χ (e (sole (counted e χ (e P)))) = retrieved e (sole (counted e χ (e P))))
    (pair : testOnNumbers e χ (e P) (e (sole (counted e χ (e P))))) :
    let z := counted e χ (e P)
    counted e χ (e (sole z)) ≠ z ↔ ∃ v, v ≠ e P ∧ ∀ x, ¬ χ v x := by
  intro z
  have nil : ∀ x, ¬ χ (e P) x := by rw [ret]; exact fun x h => empty x h.1
  have first := (countZeroItself r e χ (e P) nil oneReturn pair).1
  have same : z = e (sole z) ↔ z = e P := by
    constructor
    · intro h
      apply Eq.symm
      exact (atZero.mpr fun x n => propext
        ⟨fun p => (empty x p).elim,fun p => (n.2 ((show z = x from p).symm.trans h)).elim⟩).trans h.symm
    · intro h
      rw [h]
      exact (emptyDescription e P empty test).1
  exact (not_congr (first.trans same)).trans (secondEmptyCode r e P χ empty test ret family)

-- GGA I §§42–44. The two bound variables in H are the course and the member removed.
def immediate (m n : A) :=
  ∃ a b, χ a b ∧ counted e χ a = n ∧ counted e χ (e (without (χ a) b)) = m

theorem deletedOnce (a b : A) (inF : χ a b) :
    step r (num r (without (χ a) b)) (num r (χ a)) :=
  ⟨χ a,b,inF,rfl,rfl⟩

theorem removeThenRead (a b : A)
    (ret : χ (e (without (χ a) b)) = retrieved e (without (χ a) b)) :
    let D := without (χ a) b
    χ (e D) = D ↔ ¬D (e D) := by
  intro D
  change χ (e D) = retrieved e D at ret
  rw [ret]
  constructor
  · intro eq inc
    have z : retrieved e D (e D) := eq.symm ▸ inc
    exact z.2 rfl
  · intro out
    funext x
    apply propext
    exact ⟨And.left,fun h => ⟨h,fun eq => out (eq ▸ h)⟩⟩

theorem projectedStep (m n : A) (h : immediate e χ m n)
    (kept : ∀ a b, χ a b → counted e χ a = n →
      let D := without (χ a) b
      counted e χ (e D) = m → χ (e D) = retrieved e D ∧ ¬D (e D)) :
    ∃ a d, counted e χ d = m ∧ counted e χ a = n ∧
      step r (num r (χ d)) (num r (χ a)) := by
  obtain ⟨a,b,k,p,q⟩ := h
  refine ⟨a,e (without (χ a) b),q,p,?_⟩
  obtain ⟨ret,safe⟩ := kept a b k p q
  rw [(removeThenRead e χ a b ret).mpr safe]
  exact deletedOnce r χ a b k

theorem selfEntry (t : A) (fixed : e (sole t) = t)
    (ret : χ (e (sole t)) = retrieved e (sole t)) :
    ∀ x, ¬ χ t x := by
  intro x
  rw [← fixed,ret]
  exact fun h => h.2 ((show t = x from h.1).symm.trans fixed.symm)

theorem twoTruthValues (t f : A) (diff : t ≠ f)
    (yes : e (sole t) = t) (no : e (sole f) = f)
    (retrT : χ (e (sole t)) = retrieved e (sole t))
    (retrF : χ (e (sole f)) = retrieved e (sole f)) :
    ∃ v, v ≠ e P ∧ ∀ x, ¬ χ v x := by
  by_cases eq : t = e P
  · exact ⟨f,fun h => diff (eq.trans h.symm),selfEntry e χ f no retrF⟩
  · exact ⟨t,eq,selfEntry e χ t yes retrT⟩

theorem distinctUsingTruth (empty : ∀ x, ¬ P x)
    (test : courseTest P (sole (e P)) (e P) (e (sole (e P))))
    (ret : χ (e P) = retrieved e P)
    (family : courseTest (similarAt χ (e P)) P (counted e χ (e P)) (e P))
    (atZero : courseTest P (sole (counted e χ (e P))) (e P) (e (sole (counted e χ (e P)))))
    (oneReturn : χ (e (sole (counted e χ (e P)))) = retrieved e (sole (counted e χ (e P))))
    (pair : testOnNumbers e χ (e P) (e (sole (counted e χ (e P)))))
    (t f : A) (diff : t ≠ f) (yes : e (sole t) = t) (no : e (sole f) = f)
    (retrT : χ (e (sole t)) = retrieved e (sole t))
    (retrF : χ (e (sole f)) = retrieved e (sole f)) :
    let z := counted e χ (e P)
    counted e χ (e (sole z)) ≠ z :=
  (distinctBeginning r e P χ empty test ret family atZero oneReturn pair).mpr
    (twoTruthValues e P χ t f diff yes no retrT retrF)

theorem meetingTheEmptyCourse (empty : ∀ x, ¬ P x) (Q : A → Prop)
    (test : courseTest P Q (e P) (e Q)) (h : ∀ x, ¬ retrieved e Q x) :
    e P = e Q :=
  test.mpr fun x n => propext
    ⟨fun hx => (empty x hx).elim,fun hx => (h x ⟨hx,n.2⟩).elim⟩

theorem fixedAndEmpty (empty : ∀ x, ¬ P x) (t : A) (yes : e (sole t) = t)
    (test : courseTest P (sole t) (e P) (e (sole t))) :
    e P = t := by
  refine (meetingTheEmptyCourse e P empty _ test ?_).trans yes
  exact fun _ h => h.2 ((show t = _ from h.1).symm.trans yes.symm)

theorem incompatibleComparisons (empty : ∀ x, ¬ P x) (t f : A) (diff : t ≠ f)
    (yes : e (sole t) = t) (no : e (sole f) = f) :
    ¬(courseTest P (sole t) (e P) (e (sole t)) ∧
      courseTest P (sole f) (e P) (e (sole f))) :=
  fun h => diff ((fixedAndEmpty e P empty t yes h.1).symm.trans
    (fixedAndEmpty e P empty f no h.2))

-- Pairwise comparison for the double courses, GGA I §43.
theorem relationAtTwoPlaces (R Q : A → A → Prop) (a b : A)
    (outer : courseTest (fun x => e (R x)) (fun x => e (Q x)) a b)
    (inner : ∀ x, x ≠ a → courseTest (R x) (Q x) (e (R x)) (e (Q x)))
    (eq : a = b) :
    ∀ x, x ≠ a → ∀ y, y ≠ e (R x) → (R x y ↔ Q x y) := by
  intro x ne y ny
  have row := (twoReturns outer eq x).1 ne
  exact Iff.of_eq ((twoReturns (inner x ne) row y).1 ny)

theorem whereRelationDiffers (R Q : A → A → Prop) (a b : A)
    (outer : courseTest (fun x => e (R x)) (fun x => e (Q x)) a b)
    (inner : ∀ x, x ≠ a → courseTest (R x) (Q x) (e (R x)) (e (Q x)))
    (eq : a = b) (x y : A) (mismatch : ¬(R x y ↔ Q x y)) :
    x = a ∨ y = e (R x) :=
  by
  by_cases h : x = a
  · exact Or.inl h
  exact Or.inr ( Classical.byContradiction fun ny =>
    mismatch (relationAtTwoPlaces e R Q a b outer inner eq x h y ny))

-- Nachwort, pp.262–264. The two comparisons that fail concern
-- fixed singleton courses, not comparisons between numerical families.
theorem missingComparison (empty : ∀ x, ¬ P x) (t f : A) (diff : t ≠ f)
    (yes : e (sole t) = t) (no : e (sole f) = f)
    (retrT : χ (e (sole t)) = retrieved e (sole t))
    (retrF : χ (e (sole f)) = retrieved e (sole f)) :
    ∃ v, (v = t ∨ v = f) ∧ v ≠ e P ∧ (∀ x, ¬ χ v x) ∧
      ¬ courseTest P (sole v) (e P) (e (sole v)) := by
  have outside : ∀ x, e (sole x) = x →
      ¬courseTest P (sole x) (e P) (e (sole x)) → x ≠ e P := by
    intro x fixed bad eq
    apply bad
    constructor
    · intro _ y h
      exact propext ⟨fun p => (empty y p).elim, fun a => (h.1 ((Eq.symm a).trans eq)).elim⟩
    · exact fun _ => eq.symm.trans fixed.symm
  by_cases k : courseTest P (sole t) (e P) (e (sole t))
  · have b := fun q => incompatibleComparisons e P empty t f diff yes no ⟨k,q⟩
    exact ⟨f,Or.inr rfl,outside f no b,selfEntry e χ f no retrF,b⟩
  · exact ⟨t,Or.inl rfl,outside t yes k,selfEntry e χ t yes retrT,k⟩

theorem outsideButZero (empty : ∀ x, ¬ P x) (t f : A) (diff : t ≠ f)
    (yes : e (sole t) = t) (no : e (sole f) = f)
    (retrT : χ (e (sole t)) = retrieved e (sole t))
    (retrF : χ (e (sole f)) = retrieved e (sole f))
    (ret : χ (e P) = retrieved e P)
    (numbers : ∀ v, (v = t ∨ v = f) → testOnNumbers e χ (e P) v) :
    ∃ v, (v = t ∨ v = f) ∧ counted e χ v = counted e χ (e P) ∧
      ¬ courseTest P (sole v) (e P) (e (sole v)) := by
  obtain ⟨v,inPair,_,nil,bad⟩ := missingComparison e P χ empty t f diff yes no retrT retrF
  have n : ∀ x, ¬ χ (e P) x := by rw [ret]; exact fun x h => empty x h.1
  exact ⟨v,inPair,((zeroByTheReader r e χ (e P) v n (numbers v inPair)).mpr nil).symm,bad⟩

-- GGA I §43 writes m ∩ (n ∩ f). α, the outside variable, is n.
-- The self-value of a course in the Nachwort is the course of
-- the all-embracing concept. Its second application excludes that course.
def wide (A : Type) (_ : A) := True

def readTwice (R : A → A → Prop) (c m n : A) :=
  (n = c ∧ m ≠ e (wide A)) ∨ (n ≠ c ∧ retrieved e (fun x => R x n) m)

theorem ordinaryRow (R : A → A → Prop) (c m n : A) (h : n ≠ c) :
    readTwice e R c m n ↔ R m n ∧ m ≠ e (fun x => R x n) :=
  ⟨fun s => (s.resolve_left fun t => h t.1).2,fun s => Or.inr ⟨h,s⟩⟩

theorem ownRow (R : A → A → Prop) (c m : A) :
    readTwice e R c m c ↔ m ≠ e (wide A) :=
  ⟨fun h => (h.resolve_right fun s => s.1 rfl).2,fun h => Or.inl ⟨rfl,h⟩⟩

theorem twoOtherObjects (u : A) :
    ∃ m n, m ≠ u ∧ n ≠ u ∧ m ≠ n := by
  let a := zero r
  let b := num r (initial r a)
  let c := num r (initial r b)
  obtain ⟨hb,ba,_⟩ := finiteSuccessor r (n := a) (Or.inl rfl)
  obtain ⟨_,cb,nxt⟩ := finiteSuccessor r hb
  have ca : c ≠ a := fun h => (startsAtZero r).1 b ((nxt a).mpr h.symm)
  by_cases ha : a = u
  · exact ⟨c,b,fun h => ca (h.trans ha.symm),fun h => ba (h.trans ha.symm),cb⟩
  by_cases hu : b = u
  · exact ⟨a,c,ha,fun h => cb (h.trans hu.symm),Ne.symm ca⟩
  · exact ⟨a,b,ha,hu,Ne.symm ba⟩

theorem twoPredecessorsAtCourse (c : A) :
    ¬∀ m p n, readTwice e (immediate e χ) c m n → readTwice e (immediate e χ) c p n → m = p := by
  obtain ⟨m,p,b,d,h⟩ := twoOtherObjects r (e (wide A))
  exact fun single => h (single m p c ((ownRow _ _ _ _).mpr b) ((ownRow _ _ _ _).mpr d))

-- GGA I §44, Grundlagen §78(6). First retain the matrix H of §43.
theorem predecessorInMatrix (empty : ∀ x, ¬χ u x)
    (checks : ∀ a, counted e χ a = counted e χ v → testOnNumbers e χ u a) :
    (∃ m, immediate e χ m (counted e χ v)) ↔ counted e χ u ≠ counted e χ v := by
  constructor
  · rintro ⟨_,a,b,k,eq,_⟩ same
    exact (zeroByTheReader r e χ u a empty (checks a eq)).mp (same.trans eq.symm) b k
  · intro ne
    have has : ∃ b, χ v b := Classical.byContradiction fun none =>
      ne ((zeroByTheReader r e χ u v empty (checks v rfl)).mpr (fun x h => none ⟨x,h⟩))
    obtain ⟨b,k⟩ := has
    exact ⟨_,v,b,k,rfl,rfl⟩

theorem lostPredecessor (empty : ∀ x, ¬χ u x)
    (checks : ∀ a, counted e χ a = counted e χ v → testOnNumbers e χ u a) (c : A)
    (nonzero : counted e χ u ≠ counted e χ v) (ordinary : counted e χ v ≠ c) :
    let row := fun m => immediate e χ m (counted e χ v)
    (¬∃ m, readTwice e (immediate e χ) c m (counted e χ v)) ↔ row = sole (e row) := by
  intro row
  have value := fun m => ordinaryRow e (immediate e χ) c m _ ordinary
  constructor
  · intro absent
    have forced (m : A) (h : row m) : m = e row :=
      Classical.byContradiction fun ne => absent ⟨m,(value m).mpr ⟨h,ne⟩⟩
    obtain ⟨j,t⟩ := (predecessorInMatrix r e χ u v empty checks).mpr nonzero
    have witness : row (e row) := (forced j t) ▸ (show row j from t)
    exact funext fun m => propext ⟨fun h => (forced m h).symm,
      fun k => (show e row = m from k) ▸ witness⟩
  · rintro eq ⟨m,h⟩
    obtain ⟨k,ne⟩ := (value m).mp h
    exact ne (Eq.mp (congrFun eq m) k).symm

theorem atTheCountOfAnEmptyConcept (empty : ∀ x, ¬χ u x)
    (checks : ∀ a, counted e χ a = counted e χ u → testOnNumbers e χ u a) (c : A) :
    (∃ m, readTwice e (immediate e χ) c m (counted e χ u)) ↔ counted e χ u = c := by
  constructor
  · rintro ⟨m,h⟩
    exact Classical.byContradiction fun ne =>
      (predecessorInMatrix r e χ u u empty checks).mp
        ⟨m,((ordinaryRow e _ _ _ _ ne).mp h).1⟩ rfl
  · rintro rfl
    obtain ⟨m,_,k,_⟩ := twoOtherObjects r (e (wide A))
    exact ⟨m,(ownRow _ _ _ _).mpr k⟩

-- §45 applied directly to the two readings, before any restriction to K.
theorem actualSeriesAtZero (empty : ∀ x, ¬χ u x)
    (checks : ∀ a, counted e χ a = counted e χ u → testOnNumbers e χ u a) (c s x : A) (ordinary : counted e χ u ≠ c) :
    readTwice e (Follows (readTwice e (immediate e χ) c)) s x (counted e χ u) ↔
      counted e χ u = s ∧ x ≠ e (wide A) := by
  have none := fun h => ordinary ((atTheCountOfAnEmptyConcept r e χ u empty checks c).mp h)
  have noPath : ¬ Follows (readTwice e (immediate e χ) c) x (counted e χ u) := by
    intro path
    exact none (path (fun y => ∃ m, readTwice e (immediate e χ) c m y)
      (fun _ h => ⟨x,h⟩) (fun m _ _ h => ⟨m,h⟩))
  exact ⟨fun h => h.resolve_right fun k => noPath k.2.1,Or.inl⟩

-- Only edges for which the deletion is preserved. All additional
-- restrictions appear in the relation, not as global axioms.
def keptLink (c m n : A) :=
  n ≠ c ∧ readTwice e (immediate e χ) c m n ∧
    ∀ a b, χ a b → counted e χ a = n →
      let D := without (χ a) b
      counted e χ (e D) = m → χ (e D) = retrieved e D ∧ ¬D (e D)

theorem keptStep (c m n : A) (h : keptLink e χ c m n) :
    ∃ a d, counted e χ d = m ∧ counted e χ a = n ∧ step r (num r (χ d)) (num r (χ a)) :=
  projectedStep r e χ m n ((ordinaryRow _ _ _ _ _ h.1).mp h.2.1).1
    h.2.2

variable (tests : ∀ x y, testOnNumbers e χ x y)

-- Check what the second deletion does to a finite count in the J-series.
theorem predecessorOfFinite {x y : A} (finite : natural r y) (link : step r x y) :
    natural r x := by
  rcases finite with eq|path
  · exact False.elim ((startsAtZero r).1 _ (eq.symm ▸ link))
  obtain ⟨z,h,k⟩ := (finalLink r).mp path
  exact ((twoDirections r).2 link k).symm ▸ h

theorem countsAfterDeletion (a b : A) (member : χ a b)
    (finite : natural r (num r (χ a)))
    (ret : χ (e (without (χ a) b)) = retrieved e (without (χ a) b)) :
    let D := without (χ a) b
    step r (num r (χ (e D))) (num r (χ a)) ↔ ¬D (e D) := by
  intro D
  have edge := deletedOnce r χ a b member
  constructor
  · intro together again
    have extra : step r (num r (χ (e D))) (num r D) := ⟨D,e D,again,congrArg (num r) ret.symm,rfl⟩
    have eq := (twoDirections r).1 extra together
    exact noReturn r (predecessorOfFinite r finite edge) (firstStep (eq.symm ▸ edge))
  · intro safe
    rw [(removeThenRead e χ a b ret).mpr safe]
    exact edge

theorem anyWitnessOfFiniteCount (x y : A)
    (finite : natural r (num r (χ y))) (given : immediate e χ (counted e χ x) (counted e χ y))
    (prior : ∀ i, counted e χ i = counted e χ x → testOnNumbers e χ i x)
    (later : ∀ j, counted e χ j = counted e χ y → testOnNumbers e χ j y)
    (ret : ∀ a b, χ a b → counted e χ a = counted e χ y →
      let D := without (χ a) b
      counted e χ (e D) = counted e χ x → χ (e D) = retrieved e D) :
    step r (num r (χ x)) (num r (χ y)) ↔
    ∀ a b, χ a b → counted e χ a = counted e χ y →
      let D := without (χ a) b
      counted e χ (e D) = counted e χ x → ¬D (e D) := by
  have left (i) (h : counted e χ i = counted e χ x) := (objectsRepresentingFamilies r e χ i x (prior i h)).1.mp h
  have right (i) (h : counted e χ i = counted e χ y) := (objectsRepresentingFamilies r e χ i y (later i h)).1.mp h
  constructor
  · intro direct a b member eq D count
    have old := right a eq
    have new := left (e D) count
    exact (countsAfterDeletion r e χ a b member (old.symm ▸ finite) (ret a b member eq count)).mp
      (by rw [new,old]; exact direct)
  · intro all
    obtain ⟨a,d,m,n,k⟩ := projectedStep r e χ _ _ given
      (fun a b h l g => ⟨ret a b h l g,all a b h l g⟩)
    rw [left d m,right a n] at k
    exact k

theorem uniqueEnds (c m n u' v' : A)
    (first : keptLink e χ c m n) (second : keptLink e χ c u' v') :
    (m = u' → n = v') ∧ (n = v' → m = u') := by
  obtain ⟨a,d,m1,n1,p⟩ := keptStep r e χ c m n first
  obtain ⟨b,f,m2,n2,q⟩ := keptStep r e χ c u' v' second
  rw [← m1,← n1,← m2,← n2,(objectsRepresentingFamilies r e χ _ _ (tests d f)).1,
    (objectsRepresentingFamilies r e χ _ _ (tests a b)).1]
  exact ⟨fun h => (twoDirections r).1 (h ▸ p) q,fun h => (twoDirections r).2 (h ▸ p) q⟩

theorem fieldOfStep (c x y : A) (edge' : keptLink e χ c (counted e χ x) y) :
    ∃ z, counted e χ z = y ∧ step r (num r (χ x)) (num r (χ z)) := by
  obtain ⟨z,d,m,n,h⟩ := keptStep r e χ _ _ _ edge'
  have k := (objectsRepresentingFamilies r e χ _ _ (tests d x)).1.mp m
  exact ⟨z,n,k ▸ h⟩

theorem fieldOfSeries (c x y : A) (path : Follows (keptLink e χ c) (counted e χ x) y) :
    ∃ z, counted e χ z = y ∧ Follows (step r) (num r (χ x)) (num r (χ z)) := by
  refine path (fun w => ∃ z, counted e χ z = w ∧ Follows (step r) (num r (χ x)) (num r (χ z))) ?_ ?_
  · intro w h
    obtain ⟨z,hz,s⟩ := fieldOfStep r e χ tests c x w h
    exact ⟨z,hz,firstStep s⟩
  · rintro w v ⟨d,rfl,p⟩ h
    obtain ⟨z,hz,s⟩ := fieldOfStep r e χ tests c d v h
    exact ⟨z,hz,followsHereditary _ _ _ _ p s⟩

theorem noReturnOfTheCounted (c x : A) (fin : natural r (num r (χ x))) :
    ¬Follows (keptLink e χ c) (counted e χ x) (counted e χ x) := by
  intro cycle
  obtain ⟨z,h,p⟩ := fieldOfSeries r e χ tests _ _ _ cycle
  have same := (objectsRepresentingFamilies r e χ _ _ (tests z x)).1.mp h
  exact noReturn r fin (same ▸ p)

theorem seriesAtItsOwnCourse (c x s : A) (fin : natural r (num r (χ x))) :
    readTwice e (Follows (keptLink e χ c)) s (counted e χ x) (counted e χ x) ↔
    counted e χ x = s ∧ counted e χ x ≠ e (wide A) := by
  constructor
  · intro h
    exact h.resolve_right (fun k => noReturnOfTheCounted r e χ tests c x fin k.2.1)
  · exact Or.inl

end Synthesis.Frege
